module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Cenzato, Francisco Olivares, Nicola
   Prezza, "Testing Suffixient Sets", arXiv:2506.08225, https://arxiv.org/abs/2506.08225.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_08225.SlprBoxes
public import Papers.arxiv_2506_08225.LinearSA
import Mathlib.Tactic.Linarith

/-!
# Algorithm 1 (`SLPR`), Linear Preprocessing, and the §4.2 Quadratic Algorithm (`arXiv:2506.08225`)

This module implements and verifies:

* **Algorithm 1** (`algSlprM`, repaired from `\label{alg:slpr}`, `main.tex:267–289`): computes the
  exact `SBPR`, `SAPR`, and `SLPR` arrays in `O(n)` time and `O(n)` words (fixing `main.tex:273`
  from `LCPr[i]` to `i` and guarding the first/last-run `else` branches at `main.tex:276, 283`).
* **Shared Linear Preprocessing** (`preprocM`, `main.tex:344–349, 412–417`): constructs `saRev`,
  `rankArray (saRev)`, `bwtRev`, `lcpRev`, `psvRev`, `nsvRev`, and `slpr` in `O(n + σ)` time and
  `O(n + σ)` words (hence `O(n)` time and `O(n)` words under `EffectiveAlphabet T`).
* **Section 4.2 Quadratic Algorithm** (`algQuadraticM`, `main.tex:308`): verifies
  `(algQuadraticM T xs).ret = true ↔ IsSuffixient T xs.toFinset` in `O(n²)` time and `O(n)` words.
-/

public section

namespace Papers.arxiv_2506_08225

open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.SuffixArray

/-! ## Recurrences for `maxArgmin`, `sbpr`, and `sapr` -/

private theorem maxArgmin_self (l : List ℕ) (k : ℕ) : maxArgmin l k k = k := by
  have ⟨h1, h2, _, _⟩ := maxArgmin_spec l (le_refl k)
  omega

private theorem maxArgmin_snoc (l : List ℕ) {lo hi : ℕ} (h : lo ≤ hi) :
    maxArgmin l lo (hi + 1) =
      if l.getD (hi + 1) 0 ≤ l.getD (maxArgmin l lo hi) 0 then hi + 1 else maxArgmin l lo hi := by
  set m := maxArgmin l lo hi
  obtain ⟨hm1, hm2, hm_min, hm_max⟩ := maxArgmin_spec l h
  split_ifs with hle
  · refine maxArgmin_unique l (by omega) (by omega) (le_refl _) (fun k hk1 hk2 ↦ ?_)
      (fun k _ hk2 _ ↦ hk2)
    rcases eq_or_lt_of_le hk2 with rfl | hlt
    · exact le_refl _
    · exact le_trans hle (hm_min k hk1 (by omega))
  · refine maxArgmin_unique l (by omega) hm1 (by omega) (fun k hk1 hk2 ↦ ?_)
      (fun k hk1 hk2 heq ↦ ?_)
    · rcases eq_or_lt_of_le hk2 with rfl | hlt
      · omega
      · exact hm_min k hk1 (by omega)
    · rcases eq_or_lt_of_le hk2 with rfl | hlt
      · omega
      · exact hm_max k hk1 (by omega) heq

private theorem maxArgmin_pred_left (l : List ℕ) {lo hi : ℕ} (h : lo + 1 ≤ hi) :
    maxArgmin l lo hi =
      if l.getD (maxArgmin l (lo + 1) hi) 0 ≤ l.getD lo 0 then maxArgmin l (lo + 1) hi else lo := by
  set m := maxArgmin l (lo + 1) hi
  obtain ⟨hm1, hm2, hm_min, hm_max⟩ := maxArgmin_spec l h
  split_ifs with hle
  · refine maxArgmin_unique l (by omega) (by omega) hm2 (fun k hk1 hk2 ↦ ?_)
      (fun k hk1 hk2 heq ↦ ?_)
    · rcases eq_or_lt_of_le hk1 with rfl | hlt
      · exact hle
      · exact hm_min k (by omega) hk2
    · rcases eq_or_lt_of_le hk1 with rfl | hlt
      · omega
      · exact hm_max k (by omega) hk2 heq
  · refine maxArgmin_unique l (by omega) (le_refl _) (by omega) (fun k hk1 hk2 ↦ ?_)
      (fun k hk1 hk2 heq ↦ ?_)
    · rcases eq_or_lt_of_le hk1 with rfl | hlt
      · exact le_refl _
      · have hmk := hm_min k (by omega) hk2; dsimp only [m] at hle; omega
    · rcases eq_or_lt_of_le hk1 with rfl | hlt
      · exact le_refl _
      · have hmk := hm_min k (by omega) hk2; dsimp only [m] at hle; omega

section SlprRecurrences

variable {α : Type*} [LinearOrder α]

private theorem sbpr_zero (T : List α) (hpos : 0 < T.length) : sbpr T 0 = 0 := by
  let x : Fin T.length := textPos T ⟨0, hpos⟩
  have hb : (bwtPos T x).val = 0 := by simp [x, bwtPos_textPos]
  have hna : ¬ ∃ a, IsABelow T x a := by
    rintro ⟨a, ha⟩; have := ha.a_add_one_le; omega
  simpa only [hb] using sbpr_eq_zero_of_not_aBelow hna

private theorem sbpr_succ_of_ne (T : List α) {i : ℕ} (hi : i + 1 < T.length)
    (hne : (bwtRev T)[i]'(by rw [length_bwtRev]; omega) ≠
      (bwtRev T)[i + 1]'(by rw [length_bwtRev]; exact hi)) :
    sbpr T (i + 1) = i + 1 := by
  let x : Fin T.length := textPos T ⟨i + 1, hi⟩
  have hb : (bwtPos T x).val = i + 1 := by simp [x, bwtPos_textPos]
  have ha : IsABelow T x 0 := by
    refine ⟨by omega, ?_, fun k hk hk1 hk2 ↦ ?_⟩
    · simp only [hb, Nat.sub_zero, Nat.add_sub_cancel]; exact hne
    · have hki : k = i + 1 := by omega
      simp only [hb, hki]
  have h := sbpr_eq_of_isABelow ha
  simp only [hb, Nat.sub_zero, maxArgmin_self] at h
  exact h

private theorem sbpr_succ_of_eq (T : List α) {i : ℕ} (hi : i + 1 < T.length)
    (heq : (bwtRev T)[i]'(by rw [length_bwtRev]; omega) =
      (bwtRev T)[i + 1]'(by rw [length_bwtRev]; exact hi)) :
    sbpr T (i + 1) =
      if sbpr T i = 0 then 0
      else if (lcpRev T).getD (i + 1) 0 ≤ (lcpRev T).getD (sbpr T i) 0 then i + 1
      else sbpr T i := by
  let x : Fin T.length := textPos T ⟨i, by omega⟩
  let y : Fin T.length := textPos T ⟨i + 1, hi⟩
  have hbx : (bwtPos T x).val = i := by simp [x, bwtPos_textPos]
  have hby : (bwtPos T y).val = i + 1 := by simp [y, bwtPos_textPos]
  by_cases ha : ∃ a, IsABelow T x a
  · obtain ⟨a, ha⟩ := ha
    have hsb_i : sbpr T i = maxArgmin (lcpRev T) (i - a) i := by
      simpa only [hbx] using sbpr_eq_of_isABelow ha
    have hpos_sb : 1 ≤ sbpr T i := by
      rw [hsb_i]
      have h1 := (maxArgmin_spec (lcpRev T) (Nat.sub_le i a)).1
      have h2 := ha.a_add_one_le
      omega
    have hay : IsABelow T y (a + 1) := by
      refine ⟨by have := ha.a_add_one_le; omega, ?_, fun k hk hk1 hk2 ↦ ?_⟩
      · have h1 : (bwtPos T y).val - (a + 1) - 1 = (bwtPos T x).val - a - 1 := by omega
        have hbr := ha.break_ne
        simp only [hbx] at hbr
        simp only [hby, show i + 1 - (a + 1) - 1 = i - a - 1 by omega, ← heq]
        exact hbr
      · simp only [hby] at hk1 hk2 ⊢
        rcases eq_or_lt_of_le hk2 with rfl | hlt
        · rfl
        · have hr := ha.run_eq k hk (by omega) (by omega)
          simp only [hbx] at hr
          exact hr.trans heq
    have hsb_y : sbpr T (i + 1) = maxArgmin (lcpRev T) (i - a) (i + 1) := by
      have hsub : i + 1 - (a + 1) = i - a := by omega
      simpa only [hby, hsub] using sbpr_eq_of_isABelow hay
    have hne0 : sbpr T i ≠ 0 := by omega
    rw [ite_eq_right hne0, hsb_y, maxArgmin_snoc (lcpRev T) (Nat.sub_le i a), ← hsb_i]
  · have hsb0 : sbpr T i = 0 := by simpa only [hbx] using sbpr_eq_zero_of_not_aBelow ha
    have hnay : ¬ ∃ a, IsABelow T y a := by
      rintro ⟨a, hay⟩
      cases a with
      | zero =>
        have hbr := hay.break_ne
        simp only [hby, Nat.sub_zero, Nat.add_sub_cancel] at hbr
        exact hbr heq
      | succ a' =>
        apply ha
        refine ⟨a', ⟨by have := hay.a_add_one_le; omega, ?_, fun k hk hk1 hk2 ↦ ?_⟩⟩
        · have hbr := hay.break_ne
          simp only [hby, show i + 1 - (a' + 1) - 1 = i - a' - 1 by omega] at hbr
          simp only [hbx, heq]
          exact hbr
        · simp only [hbx] at hk1 hk2 ⊢
          have hr := hay.run_eq k hk (by omega) (by omega)
          simp only [hby] at hr
          exact hr.trans heq.symm
    have hsb_y : sbpr T (i + 1) = 0 := by simpa only [hby] using sbpr_eq_zero_of_not_aBelow hnay
    rw [hsb0, ite_eq_left rfl, hsb_y]

private theorem sapr_last (T : List α) (hpos : 0 < T.length) : sapr T (T.length - 1) = 0 := by
  let x : Fin T.length := textPos T ⟨T.length - 1, by omega⟩
  have hb : (bwtPos T x).val = T.length - 1 := by simp [x, bwtPos_textPos]
  have hnb : ¬ ∃ b, IsBAbove T x b := by
    rintro ⟨b, hb'⟩; have := hb'.add_one_lt; omega
  simpa only [hb] using sapr_eq_zero_of_not_bAbove hnb

private theorem sapr_of_ne (T : List α) {j : ℕ} (hj : j + 1 < T.length)
    (hne : (bwtRev T)[j]'(by rw [length_bwtRev]; omega) ≠
      (bwtRev T)[j + 1]'(by rw [length_bwtRev]; exact hj)) :
    sapr T j = j + 1 := by
  let x : Fin T.length := textPos T ⟨j, by omega⟩
  have hb : (bwtPos T x).val = j := by simp [x, bwtPos_textPos]
  have hb0 : IsBAbove T x 0 := by
    refine ⟨by omega, ?_, fun k hk hk1 hk2 ↦ ?_⟩
    · simp only [hb, Nat.add_zero]; exact hne
    · have hkj : k = j := by omega
      simp only [hb, hkj]
  have h := sapr_eq_of_isBAbove hb0
  simp only [hb, Nat.add_zero, maxArgmin_self] at h
  exact h

private theorem sapr_of_eq (T : List α) {j : ℕ} (hj : j + 1 < T.length)
    (heq : (bwtRev T)[j]'(by rw [length_bwtRev]; omega) =
      (bwtRev T)[j + 1]'(by rw [length_bwtRev]; exact hj)) :
    sapr T j =
      if sapr T (j + 1) = 0 then 0
      else if (lcpRev T).getD (sapr T (j + 1)) 0 ≤ (lcpRev T).getD (j + 1) 0 then sapr T (j + 1)
      else j + 1 := by
  let x : Fin T.length := textPos T ⟨j, by omega⟩
  let y : Fin T.length := textPos T ⟨j + 1, hj⟩
  have hbx : (bwtPos T x).val = j := by simp [x, bwtPos_textPos]
  have hby : (bwtPos T y).val = j + 1 := by simp [y, bwtPos_textPos]
  by_cases hb : ∃ b, IsBAbove T y b
  · obtain ⟨b, hb⟩ := hb
    have hsa_y : sapr T (j + 1) = maxArgmin (lcpRev T) (j + 2) (j + b + 2) := by
      have h1 : j + 1 + 1 = j + 2 := by omega
      have h2 : j + 1 + b + 1 = j + b + 2 := by omega
      simpa only [hby, h1, h2] using sapr_eq_of_isBAbove hb
    have hpos_sa : 1 ≤ sapr T (j + 1) := by
      rw [hsa_y]
      have h1 := (maxArgmin_spec (lcpRev T) (by omega : j + 2 ≤ j + b + 2)).1
      omega
    have hbx' : IsBAbove T x (b + 1) := by
      refine ⟨by have := hb.add_one_lt; omega, ?_, fun k hk hk1 hk2 ↦ ?_⟩
      · have hbr := hb.break_ne
        simp only [hby] at hbr
        simp only [hbx, show j + (b + 1) + 1 = j + 1 + b + 1 by omega, heq]
        exact hbr
      · simp only [hbx] at hk1 hk2 ⊢
        rcases eq_or_lt_of_le hk1 with rfl | hlt
        · rfl
        · have hr := hb.run_eq k hk (by omega) (by omega)
          simp only [hby] at hr
          exact hr.trans heq.symm
    have hsa_x : sapr T j = maxArgmin (lcpRev T) (j + 1) (j + b + 2) := by
      have h2 : j + (b + 1) + 1 = j + b + 2 := by omega
      simpa only [hbx, h2] using sapr_eq_of_isBAbove hbx'
    have hne0 : sapr T (j + 1) ≠ 0 := by omega
    rw [ite_eq_right hne0, hsa_x,
      maxArgmin_pred_left (lcpRev T) (by omega : j + 1 + 1 ≤ j + b + 2),
      show j + 1 + 1 = j + 2 by omega, ← hsa_y]
  · have hsa0 : sapr T (j + 1) = 0 := by simpa only [hby] using sapr_eq_zero_of_not_bAbove hb
    have hnbx : ¬ ∃ b, IsBAbove T x b := by
      rintro ⟨b, hbx'⟩
      cases b with
      | zero =>
        have hbr := hbx'.break_ne
        simp only [hbx, Nat.add_zero] at hbr
        exact hbr heq
      | succ b' =>
        apply hb
        refine ⟨b', ⟨by have := hbx'.add_one_lt; omega, ?_, fun k hk hk1 hk2 ↦ ?_⟩⟩
        · have hbr := hbx'.break_ne
          simp only [hbx, show j + (b' + 1) + 1 = j + 1 + b' + 1 by omega] at hbr
          simp only [hby, ← heq]
          exact hbr
        · simp only [hby] at hk1 hk2 ⊢
          have hr := hbx'.run_eq k hk (by omega) (by omega)
          simp only [hbx] at hr
          exact hr.trans heq
    have hsa_x : sapr T j = 0 := by simpa only [hbx] using sapr_eq_zero_of_not_bAbove hnbx
    rw [hsa0, ite_eq_left rfl, hsa_x]

end SlprRecurrences

/-! ## Algorithm 1 (`algSlprM`, Repaired from `main.tex:267–289`) -/

private theorem getElem_set!_self' {α : Type*} (a : Array α) {i : ℕ} (v : α) (hi : i < a.size) :
    (a.set! i v)[i]'(by rw [Array.size_set!]; exact hi) = v := by
  simp [Array.set!_eq_setIfInBounds, Array.setIfInBounds, hi]

private theorem getElem_set!_ne' {α : Type*} (a : Array α) {i k : ℕ} (v : α)
    (hk : k < a.size) (hne : k ≠ i) :
    (a.set! i v)[k]'(by rw [Array.size_set!]; exact hk) = a[k] := by
  simp only [Array.set!_eq_setIfInBounds, Array.setIfInBounds]
  split_ifs with h
  · exact Array.getElem_set_ne h hk (by omega)
  · rfl

private theorem getD_eq_getElem' {α : Type*} (a : Array α) {i : ℕ} (d : α) (hi : i < a.size) :
    a.getD i d = a[i] := by
  simp only [Array.getD, hi, ↓reduceDIte]
  rfl

private def sbprScanM {α : Type*} [DecidableEq α] (bwt : Array α) (lcp : Array ℕ)
    (i : ℕ) (arr : Array ℕ) : TimeM ResourceCost (Array ℕ) :=
  if hi : i < bwt.size then do
    tickTime 1
    let arr' :=
      if h0 : 0 < i then
        if bwt[i - 1]'(by omega) ≠ bwt[i] then
          arr.set! i i
        else
          let prev := arr.getD (i - 1) 0
          if prev = 0 then arr
          else if lcp.getD i 0 ≤ lcp.getD prev 0 then arr.set! i i
          else arr.set! i prev
      else arr
    sbprScanM bwt lcp (i + 1) arr'
  else
    pure arr
termination_by bwt.size - i

private theorem size_sbprScanM {α : Type*} [DecidableEq α] (bwt : Array α) (lcp : Array ℕ)
    (i : ℕ) (arr : Array ℕ) : (sbprScanM bwt lcp i arr).ret.size = arr.size := by
  induction hd : bwt.size - i generalizing i arr with
  | zero =>
    rw [sbprScanM, dite_eq_right (by omega)]; rfl
  | succ d ih =>
    have hi : i < bwt.size := by omega
    rw [sbprScanM, dite_eq_left hi]
    simp only [TimeM.ret_bind]
    rw [ih (i + 1) _ (by omega)]
    split_ifs <;> simp

private theorem time_sbprScanM {α : Type*} [DecidableEq α] (bwt : Array α) (lcp : Array ℕ)
    (i : ℕ) (arr : Array ℕ) : (sbprScanM bwt lcp i arr).time.time = bwt.size - i := by
  induction hd : bwt.size - i generalizing i arr with
  | zero =>
    rw [sbprScanM, dite_eq_right (by omega)]; simp [ResourceCost.zero_time]
  | succ d ih =>
    have hi : i < bwt.size := by omega
    rw [sbprScanM, dite_eq_left hi]
    simp only [TimeM.time_bind, ResourceCost.add_time, time_tickTime]
    rw [ih (i + 1) _ (by omega)]; omega

private theorem words_sbprScanM {α : Type*} [DecidableEq α] (bwt : Array α) (lcp : Array ℕ)
    (i : ℕ) (arr : Array ℕ) : (sbprScanM bwt lcp i arr).time.words = 0 := by
  induction hd : bwt.size - i generalizing i arr with
  | zero =>
    rw [sbprScanM, dite_eq_right (by omega)]; simp [ResourceCost.zero_words]
  | succ d ih =>
    have hi : i < bwt.size := by omega
    rw [sbprScanM, dite_eq_left hi]
    simp only [TimeM.time_bind, ResourceCost.add_words, time_tickTime]
    rw [ih (i + 1) _ (by omega)]

private theorem getElem_sbprScanM_spec {α : Type*} [LinearOrder α] (T : List α)
    (i : ℕ) (arr : Array ℕ) (hi1 : 1 ≤ i) (hsz : arr.size = T.length)
    (hdone : ∀ k (hk : k < T.length), k < i → arr[k]'(by omega) = sbpr T k)
    (hzero : ∀ k (hk : k < T.length), i ≤ k → arr[k]'(by omega) = 0) :
    ∀ k (hk : k < T.length),
      (sbprScanM (bwtRev T).toArray (lcpRev T).toArray i arr).ret[k]'(by
        rw [size_sbprScanM, hsz]; exact hk) = sbpr T k := by
  induction hd : (bwtRev T).toArray.size - i generalizing i arr with
  | zero =>
    intro k hk
    have hge : ¬ i < (bwtRev T).toArray.size := by omega
    have hret : (sbprScanM (bwtRev T).toArray (lcpRev T).toArray i arr).ret = arr := by
      rw [sbprScanM, dite_eq_right hge]; rfl
    simp only [hret]
    simp only [List.size_toArray, length_bwtRev] at hge
    exact hdone k hk (by omega)
  | succ d ih =>
    have hi : i < (bwtRev T).toArray.size := by omega
    have hiT : i < T.length := by simpa only [List.size_toArray, length_bwtRev] using hi
    have h0 : 0 < i := by omega
    set arr' :=
      if (bwtRev T).toArray[i - 1]'(by omega) ≠ (bwtRev T).toArray[i]'hi then
        arr.set! i i
      else
        let prev := arr.getD (i - 1) 0
        if prev = 0 then arr
        else if (lcpRev T).toArray.getD i 0 ≤ (lcpRev T).toArray.getD prev 0 then arr.set! i i
        else arr.set! i prev
    have hret : (sbprScanM (bwtRev T).toArray (lcpRev T).toArray i arr).ret =
        (sbprScanM (bwtRev T).toArray (lcpRev T).toArray (i + 1) arr').ret := by
      rw [sbprScanM, dite_eq_left hi]
      simp only [TimeM.ret_bind, h0, ↓reduceDIte, arr']
    have hsz' : arr'.size = T.length := by
      dsimp only [arr']; split_ifs <;> simp [hsz]
    have hprev : arr.getD (i - 1) 0 = sbpr T (i - 1) := by
      rw [Array.getD, dite_eq_left (by omega)]
      exact hdone (i - 1) (by omega) (by omega)
    have hgetD_lcp : ∀ idx, (lcpRev T).toArray.getD idx 0 = (lcpRev T).getD idx 0 := by
      intro idx; simp [Array.getD, List.getD]
      split_ifs with h <;> simp [h]
    have hi_val : arr'[i]'(by omega) = sbpr T i := by
      dsimp only [arr']
      have hsucc : i = (i - 1) + 1 := by omega
      split_ifs with hne' hp0 hle
      · rw [getElem_set!_self' arr i (by omega)]
        have hne : (bwtRev T)[i - 1]'(by rw [length_bwtRev]; omega) ≠
            (bwtRev T)[i]'(by rw [length_bwtRev]; exact hiT) := by simpa using hne'
        have hsb := sbpr_succ_of_ne T (i := i - 1) (by omega) (by simpa only [← hsucc] using hne)
        simpa only [← hsucc] using hsb.symm
      · push Not at hne'
        have heq : (bwtRev T)[i - 1]'(by rw [length_bwtRev]; omega) =
            (bwtRev T)[i]'(by rw [length_bwtRev]; exact hiT) := by simpa using hne'
        have hsb := sbpr_succ_of_eq T (i := i - 1) (by omega) (by simpa only [← hsucc] using heq)
        simp only [← hsucc] at hsb
        rw [hprev] at hp0
        rw [hsb, ite_eq_left hp0]
        exact hzero i hiT (le_refl i)
      · push Not at hne'
        have heq : (bwtRev T)[i - 1]'(by rw [length_bwtRev]; omega) =
            (bwtRev T)[i]'(by rw [length_bwtRev]; exact hiT) := by simpa using hne'
        have hsb := sbpr_succ_of_eq T (i := i - 1) (by omega) (by simpa only [← hsucc] using heq)
        simp only [← hsucc] at hsb
        rw [hprev] at hp0 hle
        rw [hgetD_lcp, hgetD_lcp] at hle
        rw [hsb, ite_eq_right hp0, ite_eq_left hle, getElem_set!_self' arr i (by omega)]
      · push Not at hne'
        have heq : (bwtRev T)[i - 1]'(by rw [length_bwtRev]; omega) =
            (bwtRev T)[i]'(by rw [length_bwtRev]; exact hiT) := by simpa using hne'
        have hsb := sbpr_succ_of_eq T (i := i - 1) (by omega) (by simpa only [← hsucc] using heq)
        simp only [← hsucc] at hsb
        rw [hprev] at hp0 hle
        rw [hgetD_lcp, hgetD_lcp] at hle
        rw [hsb, ite_eq_right hp0, ite_eq_right hle, getElem_set!_self' arr _ (by omega), hprev]
    have hother : ∀ k (hk : k < T.length), k ≠ i → arr'[k]'(by omega) = arr[k]'(by omega) := by
      intro k hk hki
      dsimp only [arr']
      split_ifs
      · exact getElem_set!_ne' arr i (by omega) hki
      · rfl
      · exact getElem_set!_ne' arr i (by omega) hki
      · exact getElem_set!_ne' arr _ (by omega) hki
    intro k hk
    simp only [hret]
    refine ih (i + 1) arr' (by omega) hsz' (fun m hm hmi ↦ ?_) (fun m hm hmi ↦ ?_) (by omega) k hk
    · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hmi) with rfl | hlt
      · exact hi_val
      · rw [hother m hm (by omega)]; exact hdone m hm hlt
    · rw [hother m hm (by omega)]; exact hzero m hm (by omega)

private def saprScanM {α : Type*} [DecidableEq α] (bwt : Array α) (lcp : Array ℕ)
    (k : ℕ) (arr : Array ℕ) : TimeM ResourceCost (Array ℕ) :=
  match k with
  | 0 => pure arr
  | k' + 1 => do
    tickTime 1
    let arr' :=
      if hk : k' + 1 < bwt.size then
        if bwt[k']'(by omega) ≠ bwt[k' + 1]'hk then
          arr.set! k' (k' + 1)
        else
          let nxt := arr.getD (k' + 1) 0
          if nxt = 0 then arr
          else if lcp.getD nxt 0 ≤ lcp.getD (k' + 1) 0 then arr.set! k' nxt
          else arr.set! k' (k' + 1)
      else arr
    saprScanM bwt lcp k' arr'

private theorem size_saprScanM {α : Type*} [DecidableEq α] (bwt : Array α) (lcp : Array ℕ)
    (k : ℕ) (arr : Array ℕ) : (saprScanM bwt lcp k arr).ret.size = arr.size := by
  induction k generalizing arr with
  | zero => rfl
  | succ k' ih =>
    simp only [saprScanM, TimeM.ret_bind]
    rw [ih]
    split_ifs <;> simp

private theorem time_saprScanM {α : Type*} [DecidableEq α] (bwt : Array α) (lcp : Array ℕ)
    (k : ℕ) (arr : Array ℕ) : (saprScanM bwt lcp k arr).time.time = k := by
  induction k generalizing arr with
  | zero => simp [saprScanM, ResourceCost.zero_time]
  | succ k' ih =>
    simp only [saprScanM, TimeM.time_bind, ResourceCost.add_time, time_tickTime, ih]; omega

private theorem words_saprScanM {α : Type*} [DecidableEq α] (bwt : Array α) (lcp : Array ℕ)
    (k : ℕ) (arr : Array ℕ) : (saprScanM bwt lcp k arr).time.words = 0 := by
  induction k generalizing arr with
  | zero => simp [saprScanM, ResourceCost.zero_words]
  | succ k' ih =>
    simp only [saprScanM, TimeM.time_bind, ResourceCost.add_words, time_tickTime, ih]

private theorem getElem_saprScanM_spec {α : Type*} [LinearOrder α] (T : List α)
    (k : ℕ) (arr : Array ℕ) (hk_lt : k < T.length) (hsz : arr.size = T.length)
    (hdone : ∀ m (hm : m < T.length), k ≤ m → arr[m]'(by omega) = sapr T m)
    (hzero : ∀ m (hm : m < T.length), m < k → arr[m]'(by omega) = 0) :
    ∀ m (hm : m < T.length),
      (saprScanM (bwtRev T).toArray (lcpRev T).toArray k arr).ret[m]'(by
        rw [size_saprScanM, hsz]; exact hm) = sapr T m := by
  induction k generalizing arr with
  | zero =>
    intro m hm
    exact hdone m hm (Nat.zero_le _)
  | succ k' ih =>
    have hk_bwt : k' + 1 < (bwtRev T).toArray.size := by
      simpa only [List.size_toArray, length_bwtRev] using hk_lt
    set arr' :=
      if (bwtRev T).toArray[k']'(by omega) ≠ (bwtRev T).toArray[k' + 1]'hk_bwt then
        arr.set! k' (k' + 1)
      else
        let nxt := arr.getD (k' + 1) 0
        if nxt = 0 then arr
        else if (lcpRev T).toArray.getD nxt 0 ≤ (lcpRev T).toArray.getD (k' + 1) 0 then
          arr.set! k' nxt
        else arr.set! k' (k' + 1)
    have hret : (saprScanM (bwtRev T).toArray (lcpRev T).toArray (k' + 1) arr).ret =
        (saprScanM (bwtRev T).toArray (lcpRev T).toArray k' arr').ret := by
      simp only [saprScanM, TimeM.ret_bind, hk_bwt, ↓reduceDIte, arr']
    have hsz' : arr'.size = T.length := by
      dsimp only [arr']; split_ifs <;> simp [hsz]
    have hnxt : arr.getD (k' + 1) 0 = sapr T (k' + 1) := by
      rw [Array.getD, dite_eq_left (by omega)]
      exact hdone (k' + 1) hk_lt (le_refl _)
    have hgetD_lcp : ∀ idx, (lcpRev T).toArray.getD idx 0 = (lcpRev T).getD idx 0 := by
      intro idx; simp [Array.getD, List.getD]
      split_ifs with h <;> simp [h]
    have hk'_val : arr'[k']'(by omega) = sapr T k' := by
      dsimp only [arr']
      split_ifs with hne' hn0 hle
      · rw [getElem_set!_self' arr (k' + 1) (by omega)]
        have hne : (bwtRev T)[k']'(by rw [length_bwtRev]; omega) ≠
            (bwtRev T)[k' + 1]'(by rw [length_bwtRev]; exact hk_lt) := by simpa using hne'
        exact (sapr_of_ne T hk_lt hne).symm
      · push Not at hne'
        have heq : (bwtRev T)[k']'(by rw [length_bwtRev]; omega) =
            (bwtRev T)[k' + 1]'(by rw [length_bwtRev]; exact hk_lt) := by simpa using hne'
        rw [hnxt] at hn0
        rw [sapr_of_eq T hk_lt heq, ite_eq_left hn0]
        exact hzero k' (by omega) (by omega)
      · push Not at hne'
        have heq : (bwtRev T)[k']'(by rw [length_bwtRev]; omega) =
            (bwtRev T)[k' + 1]'(by rw [length_bwtRev]; exact hk_lt) := by simpa using hne'
        rw [hnxt] at hn0 hle
        rw [hgetD_lcp, hgetD_lcp] at hle
        rw [sapr_of_eq T hk_lt heq, ite_eq_right hn0, ite_eq_left hle,
          getElem_set!_self' arr _ (by omega), hnxt]
      · push Not at hne'
        have heq : (bwtRev T)[k']'(by rw [length_bwtRev]; omega) =
            (bwtRev T)[k' + 1]'(by rw [length_bwtRev]; exact hk_lt) := by simpa using hne'
        rw [hnxt] at hn0 hle
        rw [hgetD_lcp, hgetD_lcp] at hle
        rw [sapr_of_eq T hk_lt heq, ite_eq_right hn0, ite_eq_right hle,
          getElem_set!_self' arr (k' + 1) (by omega)]
    have hother : ∀ m (hm : m < T.length), m ≠ k' → arr'[m]'(by omega) = arr[m]'(by omega) := by
      intro m hm hmk
      dsimp only [arr']
      split_ifs
      · exact getElem_set!_ne' arr (k' + 1) (by omega) hmk
      · rfl
      · exact getElem_set!_ne' arr _ (by omega) hmk
      · exact getElem_set!_ne' arr (k' + 1) (by omega) hmk
    intro m hm
    simp only [hret]
    refine ih arr' (by omega) hsz' (fun r hr hrk ↦ ?_) (fun r hr hrk ↦ ?_) m hm
    · rcases eq_or_lt_of_le hrk with rfl | hlt
      · exact hk'_val
      · rw [hother r hr (by omega)]; exact hdone r hr (by omega)
    · rw [hother r hr (by omega)]; exact hzero r hr (by omega)

private def slprCombineM (lcp sb sa : Array ℕ) (i : ℕ) (arr : Array ℕ) :
    TimeM ResourceCost (Array ℕ) :=
  if hi : i < arr.size then do
    tickTime 1
    let p := sb.getD i 0
    let q := sa.getD i 0
    let lp := lcp.getD p 0
    let lq := lcp.getD q 0
    let v := if lp < lq then q else if lq < lp then p else max p q
    slprCombineM lcp sb sa (i + 1) (arr.set! i v)
  else
    pure arr
termination_by arr.size - i

private theorem size_slprCombineM (lcp sb sa : Array ℕ) (i : ℕ) (arr : Array ℕ) :
    (slprCombineM lcp sb sa i arr).ret.size = arr.size := by
  induction hd : arr.size - i generalizing i arr with
  | zero => rw [slprCombineM, dite_eq_right (by omega)]; rfl
  | succ d ih =>
    have hi : i < arr.size := by omega
    rw [slprCombineM, dite_eq_left hi]
    simp only [TimeM.ret_bind]
    rw [ih (i + 1) _ (by rw [Array.size_set!]; omega), Array.size_set!]

private theorem time_slprCombineM (lcp sb sa : Array ℕ) (i : ℕ) (arr : Array ℕ) :
    (slprCombineM lcp sb sa i arr).time.time = arr.size - i := by
  induction hd : arr.size - i generalizing i arr with
  | zero => rw [slprCombineM, dite_eq_right (by omega)]; simp [ResourceCost.zero_time]
  | succ d ih =>
    have hi : i < arr.size := by omega
    rw [slprCombineM, dite_eq_left hi]
    simp only [TimeM.time_bind, ResourceCost.add_time, time_tickTime]
    rw [ih (i + 1) _ (by rw [Array.size_set!]; omega)]; omega

private theorem words_slprCombineM (lcp sb sa : Array ℕ) (i : ℕ) (arr : Array ℕ) :
    (slprCombineM lcp sb sa i arr).time.words = 0 := by
  induction hd : arr.size - i generalizing i arr with
  | zero => rw [slprCombineM, dite_eq_right (by omega)]; simp [ResourceCost.zero_words]
  | succ d ih =>
    have hi : i < arr.size := by omega
    rw [slprCombineM, dite_eq_left hi]
    simp only [TimeM.time_bind, ResourceCost.add_words, time_tickTime]
    rw [ih (i + 1) _ (by rw [Array.size_set!]; omega)]

private theorem getElem_slprCombineM_spec {α : Type*} [LinearOrder α] (T : List α)
    (sb sa : Array ℕ) (i : ℕ) (arr : Array ℕ)
    (hsb_sz : sb.size = T.length) (hsa_sz : sa.size = T.length) (harr_sz : arr.size = T.length)
    (hsb : ∀ k (hk : k < T.length), sb[k]'(by omega) = sbpr T k)
    (hsa : ∀ k (hk : k < T.length), sa[k]'(by omega) = sapr T k)
    (hdone : ∀ k (hk : k < T.length), k < i → arr[k]'(by omega) = slpr T k) :
    ∀ k (hk : k < T.length),
      (slprCombineM (lcpRev T).toArray sb sa i arr).ret[k]'(by
        rw [size_slprCombineM, harr_sz]; exact hk) = slpr T k := by
  induction hd : arr.size - i generalizing i arr with
  | zero =>
    intro k hk
    have hge : ¬ i < arr.size := by omega
    have hret : (slprCombineM (lcpRev T).toArray sb sa i arr).ret = arr := by
      rw [slprCombineM, dite_eq_right hge]; rfl
    simp only [hret]
    exact hdone k hk (by omega)
  | succ d ih =>
    have hi : i < arr.size := by omega
    have hiT : i < T.length := by omega
    let p := sb.getD i 0
    let q := sa.getD i 0
    let lp := (lcpRev T).toArray.getD p 0
    let lq := (lcpRev T).toArray.getD q 0
    let v := if lp < lq then q else if lq < lp then p else max p q
    have hret : (slprCombineM (lcpRev T).toArray sb sa i arr).ret =
        (slprCombineM (lcpRev T).toArray sb sa (i + 1) (arr.set! i v)).ret := by
      rw [slprCombineM, dite_eq_left hi]; rfl
    have hp : p = sbpr T i := by
      dsimp only [p]; rw [Array.getD, dite_eq_left (by omega)]; exact hsb i hiT
    have hq : q = sapr T i := by
      dsimp only [q]; rw [Array.getD, dite_eq_left (by omega)]; exact hsa i hiT
    have hgetD_lcp : ∀ idx, (lcpRev T).toArray.getD idx 0 = (lcpRev T).getD idx 0 := by
      intro idx; simp [Array.getD, List.getD]
      split_ifs with h <;> simp [h]
    have hv : v = slpr T i := by
      rw [slpr_eq_maxArgmaxPair]
      simp only [v, lp, lq, hgetD_lcp, hp, hq]
      split_ifs with h1 h2
      · rcases maxArgmaxPair_mem (lcpRev T) (sbpr T i) (sapr T i) with hm | hm
        · exfalso
          have := le_getD_maxArgmaxPair_right (lcpRev T) (sbpr T i) (sapr T i)
          rw [hm] at this; omega
        · exact hm.symm
      · exact (maxArgmaxPair_eq_left_of_gt (lcpRev T) h2).symm
      · exact (maxArgmaxPair_eq_max_of_eq (lcpRev T) (by omega)).symm
    intro k hk
    simp only [hret]
    refine ih (i + 1) (arr.set! i v) (by rw [Array.size_set!]; exact harr_sz) hsb hsa
      (fun m hm hmi ↦ ?_) (by rw [Array.size_set!]; omega) k hk
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hmi) with rfl | hlt
    · rw [getElem_set!_self' arr v (by omega)]; exact hv
    · rw [getElem_set!_ne' arr v (by omega) (by omega)]; exact hdone m hm hlt

/-- **Algorithm 1** (`\label{alg:slpr}`, `main.tex:267–289`, with the repairs at lines 273, 276,
and 283): computes the exact `SLPR` array from `BWTr` and `LCPr` in `O(n)` time and `O(n)` words. -/
def algSlprM {α : Type*} [DecidableEq α] (bwt : Array α) (lcp : Array ℕ) :
    TimeM ResourceCost (Array ℕ) := do
  let n := bwt.size
  tickCost (n + 1) (n + 1)
  let sbInit := Array.replicate n 0
  let sb ← sbprScanM bwt lcp 1 sbInit
  tickCost (n + 1) (n + 1)
  let saInit := Array.replicate n 0
  let sa ← saprScanM bwt lcp (n - 1) saInit
  tickCost (n + 1) (n + 1)
  let slInit := Array.replicate n 0
  slprCombineM lcp sb sa 0 slInit

theorem size_algSlprM {α : Type*} [DecidableEq α] (bwt : Array α) (lcp : Array ℕ) :
    (algSlprM bwt lcp).ret.size = bwt.size := by
  simp [algSlprM, size_slprCombineM]

/-- Exact pointwise correctness of repaired Algorithm 1 (`algSlprM`): for every text `T` and
every `i < T.length`, `(algSlprM (bwtRev T).toArray (lcpRev T).toArray).ret[i] = slpr T i`. -/
theorem getElem_algSlprM {α : Type*} [LinearOrder α] (T : List α) {i : ℕ} (hi : i < T.length) :
    (algSlprM (bwtRev T).toArray (lcpRev T).toArray).ret[i]'(by
      rw [size_algSlprM, List.size_toArray, length_bwtRev]; exact hi) = slpr T i := by
  simp only [algSlprM, TimeM.ret_bind, List.size_toArray, length_bwtRev]
  have hsb : ∀ k (hk : k < T.length),
      (sbprScanM (bwtRev T).toArray (lcpRev T).toArray 1 (Array.replicate T.length 0)).ret[k]'(by
        rw [size_sbprScanM, Array.size_replicate]; exact hk) = sbpr T k :=
    getElem_sbprScanM_spec T 1 (Array.replicate T.length 0) (le_refl 1) Array.size_replicate
      (fun k hk hk1 ↦ by
        have hk0 : k = 0 := by omega
        subst hk0; simp [sbpr_zero T (by omega)])
      (fun k hk _ ↦ by simp)
  have hsa : ∀ k (hk : k < T.length),
      (saprScanM (bwtRev T).toArray (lcpRev T).toArray (T.length - 1)
        (Array.replicate T.length 0)).ret[k]'(by
          rw [size_saprScanM, Array.size_replicate]; exact hk) = sapr T k :=
    getElem_saprScanM_spec T (T.length - 1) (Array.replicate T.length 0) (by omega)
      Array.size_replicate
      (fun m hm hge ↦ by
        have hlast : m = T.length - 1 := by omega
        subst hlast; simp [sapr_last T (by omega)])
      (fun m hm _ ↦ by simp)
  exact getElem_slprCombineM_spec T _ _ 0 (Array.replicate T.length 0)
    (by rw [size_sbprScanM, Array.size_replicate])
    (by rw [size_saprScanM, Array.size_replicate])
    Array.size_replicate hsb hsa (fun _ _ h ↦ by omega) i hi

/-- Linear time bound for Algorithm 1: at most `6 * bwt.size + 3` steps. -/
theorem time_algSlprM_le {α : Type*} [DecidableEq α] (bwt : Array α) (lcp : Array ℕ) :
    (algSlprM bwt lcp).time.time ≤ 6 * bwt.size + 3 := by
  simp only [algSlprM, TimeM.time_bind, ResourceCost.add_time, time_tickCost,
    time_sbprScanM, time_saprScanM, time_slprCombineM, Array.size_replicate]
  omega

/-- Linear space bound for Algorithm 1: `3 * bwt.size + 3` words. -/
theorem words_algSlprM {α : Type*} [DecidableEq α] (bwt : Array α) (lcp : Array ℕ) :
    (algSlprM bwt lcp).time.words = 3 * bwt.size + 3 := by
  simp only [algSlprM, TimeM.time_bind, ResourceCost.add_words, time_tickCost,
    words_sbprScanM, words_saprScanM, words_slprCombineM]
  omega

/-! ## Shared Linear Preprocessing (`preprocM`) -/

/-- Preprocessed suffix-array data structures shared by Algorithms 2 and 3
(`main.tex:344–349, 412–417`). -/
@[ext]
structure PreprocData (σ : ℕ) where
  /-- Reversed suffix array `SAr`. -/
  sa : Array ℕ
  /-- Inverse reversed suffix array `SAr⁻¹`. -/
  rank : Array ℕ
  /-- Reversed Burrows–Wheeler transform `BWTr`. -/
  bwt : Array (Fin σ)
  /-- Reversed LCP array `LCPr`. -/
  lcp : Array ℕ
  /-- Previous smaller value array `PSV(LCPr)`. -/
  psv : Array ℤ
  /-- Next smaller value array `NSV(LCPr)`. -/
  nsv : Array ℤ
  /-- Suffixient-link position array `SLPR(LCPr, BWTr)`. -/
  slpr : Array ℕ

/-- Linear-time, linear-space construction of all auxiliary arrays (`SAr`, `SAr⁻¹`, `BWTr`, `LCPr`,
`PSV`, `NSV`, `SLPR`) for `T : List (Fin σ)`. -/
def preprocM {σ : ℕ} (T : List (Fin σ)) : TimeM ResourceCost (PreprocData σ) :=
  if h0 : T.length = 0 then
    pure ⟨#[], #[], #[], #[], #[], #[], #[]⟩
  else
    let : Inhabited (Fin σ) := ⟨T[0]'(Nat.pos_of_ne_zero h0)⟩
    do
      let saList ← saRevM T
      tickCost (T.length + 1) (T.length + 1)
      let sa := saList.toArray
      let rank ← rankArrayM T.length saList
      let bwt ← bwtRevM T.toArray sa
      tickCost (T.length + 1) (T.length + 1)
      let lcp ← kasaiM T.reverse.toArray sa
      let psv ← psvArrayM lcp
      let nsv ← nsvArrayM lcp
      let slpr ← algSlprM bwt lcp
      pure ⟨sa, rank, bwt, lcp, psv, nsv, slpr⟩

private theorem lcpRev_eq_lcpArray {α : Type*} [LinearOrder α] (T : List α) :
    lcpRev T = lcpArray T.reverse (saRev T) := by
  refine List.ext_getElem (by rw [length_lcpRev, length_lcpArray, length_saRev]) fun i hi1 hi2 ↦ ?_
  have hiT : i < T.length := by rwa [length_lcpRev] at hi1
  cases i with
  | zero =>
    rw [getElem_lcpRev_zero T hiT, getElem_lcpArray_zero]
  | succ i' =>
    rw [getElem_lcpRev_of_pos T hiT (Nat.succ_pos i'),
      getElem_lcpArray_of_pos _ _ _ (Nat.succ_pos i')]

private theorem preprocM_ret_fields {σ : ℕ} (T : List (Fin σ)) :
    (preprocM T).ret.sa.toList = saRev T ∧
    (preprocM T).ret.rank = rankArray T.length (saRev T) ∧
    (preprocM T).ret.bwt.toList = bwtRev T ∧
    (preprocM T).ret.lcp.toList = lcpRev T ∧
    (preprocM T).ret.psv.size = T.length ∧
    (∀ i, i < T.length → (preprocM T).ret.psv.getD i (-1) = psvRev T i) ∧
    (preprocM T).ret.nsv.size = T.length ∧
    (∀ i, i < T.length → (preprocM T).ret.nsv.getD i (-1) = nsvRev T i) ∧
    (preprocM T).ret.slpr.size = T.length ∧
    (∀ i, i < T.length → (preprocM T).ret.slpr.getD i 0 = slpr T i) := by
  by_cases h0 : T.length = 0
  · have hnil : T = [] := List.eq_nil_of_length_eq_zero h0
    subst hnil
    simp only [preprocM, List.length_nil, ↓reduceDIte, TimeM.ret_pure]
    have hsa0 : saRev ([] : List (Fin σ)) = [] :=
      List.eq_nil_of_length_eq_zero (by rw [length_saRev]; rfl)
    have hbwt0 : bwtRev ([] : List (Fin σ)) = [] :=
      List.eq_nil_of_length_eq_zero (by rw [length_bwtRev]; rfl)
    have hlcp0 : lcpRev ([] : List (Fin σ)) = [] :=
      List.eq_nil_of_length_eq_zero (by rw [length_lcpRev]; rfl)
    refine ⟨by simp [hsa0], by simp [hsa0, rankArray_nil], by simp [hbwt0], by simp [hlcp0],
      rfl, (fun _ h ↦ by omega), rfl, (fun _ h ↦ by omega), rfl, (fun _ h ↦ by omega)⟩
  · let _ : Inhabited (Fin σ) := ⟨T[0]'(Nat.pos_of_ne_zero h0)⟩
    have hret : (preprocM T).ret =
        ⟨(saRev T).toArray,
         rankArray T.length (saRev T),
         (bwtRevM T.toArray (saRev T).toArray).ret,
         (kasaiM T.reverse.toArray (saRev T).toArray).ret,
         (psvArrayM (kasaiM T.reverse.toArray (saRev T).toArray).ret).ret,
         (nsvArrayM (kasaiM T.reverse.toArray (saRev T).toArray).ret).ret,
         (algSlprM (bwtRevM T.toArray (saRev T).toArray).ret
           (kasaiM T.reverse.toArray (saRev T).toArray).ret).ret⟩ := by
      simp only [preprocM, h0, ↓reduceDIte, TimeM.ret_bind, TimeM.ret_pure,
        ret_saRevM_eq_saRev, ret_rankArrayM]
    have hbwt_eq : (bwtRevM T.toArray (saRev T).toArray).ret = (bwtRev T).toArray := by
      apply Array.ext'
      exact ret_bwtRevM T
    have hlcp_eq : (kasaiM T.reverse.toArray (saRev T).toArray).ret = (lcpRev T).toArray := by
      apply Array.ext'
      have hsa : IsSuffixArray T.reverse.toArray.toList (saRev T).toArray.toList := by
        simpa using isSuffixArray_saRev T
      simpa only [List.toList_toArray] using
        (ret_kasaiM_toList hsa).trans (lcpRev_eq_lcpArray T).symm
    simp only [hret, hbwt_eq, hlcp_eq]
    have hpsv_sz : (psvArrayM (lcpRev T).toArray).ret.size = T.length := by
      rw [size_psvArrayM, List.size_toArray, length_lcpRev]
    have hnsv_sz : (nsvArrayM (lcpRev T).toArray).ret.size = T.length := by
      rw [size_nsvArrayM, List.size_toArray, length_lcpRev]
    have hslpr_sz : (algSlprM (bwtRev T).toArray (lcpRev T).toArray).ret.size = T.length := by
      rw [size_algSlprM, List.size_toArray, length_bwtRev]
    refine ⟨by simp, trivial, by simp, by simp, hpsv_sz, ?_, hnsv_sz, ?_, hslpr_sz, ?_⟩
    · intro i hi
      rw [getD_eq_getElem' _ _ (by omega)]
      have h := getElem_psvArrayM (lcpRev T).toArray (i := i) (by simp [length_lcpRev, hi])
      simpa only [List.toList_toArray, psvRev_eq] using h
    · intro i hi
      rw [getD_eq_getElem' _ _ (by omega)]
      have h := getElem_nsvArrayM (lcpRev T).toArray (i := i) (by simp [length_lcpRev, hi])
      simpa only [List.toList_toArray, nsvRev_eq] using h
    · intro i hi
      rw [getD_eq_getElem' _ _ (by omega)]
      exact getElem_algSlprM T hi

theorem preprocM_sa {σ : ℕ} (T : List (Fin σ)) : (preprocM T).ret.sa.toList = saRev T :=
  (preprocM_ret_fields T).1

theorem preprocM_rank {σ : ℕ} (T : List (Fin σ)) :
    (preprocM T).ret.rank = rankArray T.length (saRev T) :=
  (preprocM_ret_fields T).2.1

theorem preprocM_bwt {σ : ℕ} (T : List (Fin σ)) : (preprocM T).ret.bwt.toList = bwtRev T :=
  (preprocM_ret_fields T).2.2.1

theorem size_preprocM_bwt {σ : ℕ} (T : List (Fin σ)) : (preprocM T).ret.bwt.size = T.length := by
  have h := congrArg List.length (preprocM_bwt T)
  simpa only [Array.length_toList, length_bwtRev] using h

theorem getElem_preprocM_bwt {σ : ℕ} (T : List (Fin σ)) {i : ℕ} (hi : i < T.length) :
    (preprocM T).ret.bwt[i]'(by rw [size_preprocM_bwt]; exact hi) =
      (bwtRev T)[i]'(by rw [length_bwtRev]; exact hi) := by
  have hi' : i < (preprocM T).ret.bwt.toList.length := by
    rw [Array.length_toList, size_preprocM_bwt]; exact hi
  have h1 : (preprocM T).ret.bwt.toList[i]'hi' =
      (bwtRev T)[i]'(by rw [length_bwtRev]; exact hi) := by
    simp only [preprocM_bwt]
  simpa only [Array.getElem_toList] using h1

theorem preprocM_lcp {σ : ℕ} (T : List (Fin σ)) : (preprocM T).ret.lcp.toList = lcpRev T :=
  (preprocM_ret_fields T).2.2.2.1

theorem size_preprocM_psv {σ : ℕ} (T : List (Fin σ)) : (preprocM T).ret.psv.size = T.length :=
  (preprocM_ret_fields T).2.2.2.2.1

theorem getElem_preprocM_psv {σ : ℕ} (T : List (Fin σ)) {i : ℕ} (hi : i < T.length) :
    (preprocM T).ret.psv[i]'(by rw [size_preprocM_psv]; exact hi) = psvRev T i := by
  have h := (preprocM_ret_fields T).2.2.2.2.2.1 i hi
  rw [Array.getD, dite_eq_left (by rw [size_preprocM_psv]; exact hi)] at h
  exact h

theorem size_preprocM_nsv {σ : ℕ} (T : List (Fin σ)) : (preprocM T).ret.nsv.size = T.length :=
  (preprocM_ret_fields T).2.2.2.2.2.2.1

theorem getElem_preprocM_nsv {σ : ℕ} (T : List (Fin σ)) {i : ℕ} (hi : i < T.length) :
    (preprocM T).ret.nsv[i]'(by rw [size_preprocM_nsv]; exact hi) = nsvRev T i := by
  have h := (preprocM_ret_fields T).2.2.2.2.2.2.2.1 i hi
  rw [Array.getD, dite_eq_left (by rw [size_preprocM_nsv]; exact hi)] at h
  exact h

theorem size_preprocM_slpr {σ : ℕ} (T : List (Fin σ)) : (preprocM T).ret.slpr.size = T.length :=
  (preprocM_ret_fields T).2.2.2.2.2.2.2.2.1

theorem getElem_preprocM_slpr {σ : ℕ} (T : List (Fin σ)) {i : ℕ} (hi : i < T.length) :
    (preprocM T).ret.slpr[i]'(by rw [size_preprocM_slpr]; exact hi) = slpr T i := by
  have h := (preprocM_ret_fields T).2.2.2.2.2.2.2.2.2 i hi
  rw [Array.getD, dite_eq_left (by rw [size_preprocM_slpr]; exact hi)] at h
  exact h

/-- Lookup of `bwtPos T x` via `d.rank`: for any `x : Fin T.length`,
`(rankArray T.length (saRev T)).getD (if x.val = 0 then 0 else T.length - x.val) 0 =
(bwtPos T x).val`. -/
theorem getD_rankArray_saRev {α : Type*} [LinearOrder α] (T : List α) (x : Fin T.length) :
    (rankArray T.length (saRev T)).getD
      (if x.val = 0 then 0 else T.length - x.val) 0 = (bwtPos T x).val := by
  set p := if x.val = 0 then 0 else T.length - x.val
  have hp_lt : p < T.length := by dsimp only [p]; split_ifs <;> omega
  have hsz : (rankArray T.length (saRev T)).size = T.length := size_rankArray _ _
  have hgd : (rankArray T.length (saRev T)).getD p 0 = (rankArray T.length (saRev T))[p]! := by
    have h1 : p < (rankArray T.length (saRev T)).size := by omega
    rw [Array.getD, dite_eq_left h1, getElem!_pos _ p h1]
    rfl
  rw [hgd]
  have hsa := isSuffixArray_saRev T
  have hnd : (saRev T).Nodup := hsa.perm.nodup_iff.mpr List.nodup_range
  have hlt : ∀ i ∈ saRev T, i < T.length := fun i hi ↦ by
    have := hsa.mem_iff.mp hi; simpa using this
  have hr : (bwtPos T x).val < (saRev T).length := by rw [length_saRev]; exact (bwtPos T x).isLt
  have hspec := getElem!_rankArray hnd hlt hr
  rwa [getElem_saRev_bwtPos] at hspec

/-- Time bound for `preprocM`: `O(|T| + σ)`. -/
theorem time_preprocM_le {σ : ℕ} (T : List (Fin σ)) :
    (preprocM T).time.time ≤ 145 * T.length + 8 * σ + 16 := by
  by_cases h0 : T.length = 0
  · simp [preprocM, h0, ResourceCost.zero_time]
  · let _ : Inhabited (Fin σ) := ⟨T[0]'(Nat.pos_of_ne_zero h0)⟩
    simp only [preprocM, h0, ↓reduceDIte, TimeM.time_bind, TimeM.time_pure,
      ResourceCost.add_time, ResourceCost.zero_time, time_tickCost, time_rankArrayM,
      ret_saRevM_eq_saRev, length_saRev]
    have h1 := time_saRevM_le T
    have h2 : (bwtRevM T.toArray (saRev T).toArray).time.time = T.length + 1 := by
      rw [time_bwtRevM, List.size_toArray, length_saRev]
    have h3 : (kasaiM T.reverse.toArray (saRev T).toArray).time.time ≤ 7 * T.length + 2 := by
      have hk := time_kasaiM_le T.reverse.toArray (saRev T).toArray
      simp only [List.size_toArray, List.length_reverse, length_saRev] at hk
      omega
    have hlcp_sz : (kasaiM T.reverse.toArray (saRev T).toArray).ret.size = T.length := by
      have hsa : IsSuffixArray T.reverse.toArray.toList (saRev T).toArray.toList := by
        simpa using isSuffixArray_saRev T
      have h := congrArg List.length (ret_kasaiM_toList hsa)
      simp only [Array.length_toList] at h
      rw [h, ← lcpRev_eq_lcpArray, length_lcpRev]
    have hbwt_sz : (bwtRevM T.toArray (saRev T).toArray).ret.size = T.length := by
      have h := congrArg List.length (ret_bwtRevM T)
      simpa only [Array.length_toList, length_bwtRev] using h
    have h4 : (psvArrayM (kasaiM T.reverse.toArray (saRev T).toArray).ret).time.time ≤
        4 * T.length + 1 := by
      have := time_psvArrayM_le (kasaiM T.reverse.toArray (saRev T).toArray).ret; omega
    have h5 : (nsvArrayM (kasaiM T.reverse.toArray (saRev T).toArray).ret).time.time ≤
        6 * T.length + 3 := by
      have := time_nsvArrayM_le (kasaiM T.reverse.toArray (saRev T).toArray).ret; omega
    have h6 : (algSlprM (bwtRevM T.toArray (saRev T).toArray).ret
        (kasaiM T.reverse.toArray (saRev T).toArray).ret).time.time ≤ 6 * T.length + 3 := by
      have := time_algSlprM_le (bwtRevM T.toArray (saRev T).toArray).ret
        (kasaiM T.reverse.toArray (saRev T).toArray).ret
      omega
    omega

/-- Word-space bound for `preprocM`: `O(|T| + σ)`. -/
theorem words_preprocM_le {σ : ℕ} (T : List (Fin σ)) :
    (preprocM T).time.words ≤ 107 * T.length + 4 * σ + 16 := by
  by_cases h0 : T.length = 0
  · simp [preprocM, h0, ResourceCost.zero_words]
  · let _ : Inhabited (Fin σ) := ⟨T[0]'(Nat.pos_of_ne_zero h0)⟩
    simp only [preprocM, h0, ↓reduceDIte, TimeM.time_bind, TimeM.time_pure,
      ResourceCost.add_words, ResourceCost.zero_words, time_tickCost, words_rankArrayM,
      ret_saRevM_eq_saRev]
    have h1 := words_saRevM_le T
    have h2 : (bwtRevM T.toArray (saRev T).toArray).time.words = T.length + 1 := by
      rw [words_bwtRevM, List.size_toArray, length_saRev]
    have h3 : (kasaiM T.reverse.toArray (saRev T).toArray).time.words = 2 * T.length + 2 := by
      rw [words_kasaiM, List.size_toArray, List.length_reverse]
    have hlcp_sz : (kasaiM T.reverse.toArray (saRev T).toArray).ret.size = T.length := by
      have hsa : IsSuffixArray T.reverse.toArray.toList (saRev T).toArray.toList := by
        simpa using isSuffixArray_saRev T
      have h := congrArg List.length (ret_kasaiM_toList hsa)
      simp only [Array.length_toList] at h
      rw [h, ← lcpRev_eq_lcpArray, length_lcpRev]
    have hbwt_sz : (bwtRevM T.toArray (saRev T).toArray).ret.size = T.length := by
      have h := congrArg List.length (ret_bwtRevM T)
      simpa only [Array.length_toList, length_bwtRev] using h
    have h4 : (psvArrayM (kasaiM T.reverse.toArray (saRev T).toArray).ret).time.words =
        2 * T.length + 1 := by
      rw [words_psvArrayM, hlcp_sz]
    have h5 : (nsvArrayM (kasaiM T.reverse.toArray (saRev T).toArray).ret).time.words =
        4 * T.length + 3 := by
      rw [words_nsvArrayM, hlcp_sz]
    have h6 : (algSlprM (bwtRevM T.toArray (saRev T).toArray).ret
        (kasaiM T.reverse.toArray (saRev T).toArray).ret).time.words = 3 * T.length + 3 := by
      rw [words_algSlprM, hbwt_sz]
    omega

/-! ## Section 4.2 Quadratic Algorithm (`main.tex:308`) -/

private def quadCheckSideM {σ : ℕ} (d : PreprocData σ) (n : ℕ) (c : Fin σ)
    (lo hi : ℤ) : List (Fin n) → TimeM ResourceCost Bool
  | [] => pure false
  | x :: xs => do
    tickTime 1
    let p := if x.val = 0 then 0 else n - x.val
    let bx := d.rank.getD p 0
    if hbx : bx < d.bwt.size then
      let s := (d.slpr.getD bx 0 : ℤ)
      if d.bwt[bx] = c ∧ lo < s ∧ s < hi then pure true
      else quadCheckSideM d n c lo hi xs
    else quadCheckSideM d n c lo hi xs

private theorem ret_quadCheckSideM_iff {σ : ℕ} (T : List (Fin σ))
    (c : Fin σ) (lo hi : ℤ) (xs : List (Fin T.length)) :
    (quadCheckSideM (preprocM T).ret T.length c lo hi xs).ret = true ↔
      ∃ x ∈ xs,
        (bwtRev T)[(bwtPos T x).val]'(by rw [length_bwtRev]; exact (bwtPos T x).isLt) = c ∧
        lo < (slpr T (bwtPos T x).val : ℤ) ∧
        (slpr T (bwtPos T x).val : ℤ) < hi := by
  set d := (preprocM T).ret
  induction xs with
  | nil => simp [quadCheckSideM]
  | cons x xs ih =>
    simp only [quadCheckSideM, TimeM.ret_bind]
    have hbx : d.rank.getD (if x.val = 0 then 0 else T.length - x.val) 0 = (bwtPos T x).val := by
      rw [preprocM_rank]; exact getD_rankArray_saRev T x
    have hbx_lt : d.rank.getD (if x.val = 0 then 0 else T.length - x.val) 0 < d.bwt.size := by
      rw [hbx, size_preprocM_bwt]; exact (bwtPos T x).isLt
    rw [dite_eq_left hbx_lt]
    have hslpr_bx : d.slpr.getD (bwtPos T x).val 0 = slpr T (bwtPos T x).val := by
      rw [getD_eq_getElem' _ _ (by rw [size_preprocM_slpr]; exact (bwtPos T x).isLt)]
      exact getElem_preprocM_slpr T (bwtPos T x).isLt
    have hbwt_bx : d.bwt[d.rank.getD (if x.val = 0 then 0 else T.length - x.val) 0]'hbx_lt =
        (bwtRev T)[(bwtPos T x).val]'(by rw [length_bwtRev]; exact (bwtPos T x).isLt) := by
      simpa only [hbx] using getElem_preprocM_bwt T (bwtPos T x).isLt
    rw [hbwt_bx, hbx, hslpr_bx]
    split_ifs with hcond
    · simp only [TimeM.ret_pure, true_iff]
      exact ⟨x, List.mem_cons_self, hcond⟩
    · refine ih.trans ⟨?_, ?_⟩
      · rintro ⟨y, hy, hcy⟩; exact ⟨y, List.mem_cons_of_mem _ hy, hcy⟩
      · rintro ⟨y, hy, hcy⟩
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact absurd hcy hcond
        · exact ⟨y, hy', hcy⟩

private theorem time_quadCheckSideM_le {σ : ℕ} (d : PreprocData σ) (n : ℕ) (c : Fin σ)
    (lo hi : ℤ) (xs : List (Fin n)) :
    (quadCheckSideM d n c lo hi xs).time.time ≤ xs.length := by
  induction xs with
  | nil => simp [quadCheckSideM, ResourceCost.zero_time]
  | cons x xs ih =>
    simp only [quadCheckSideM, TimeM.time_bind, ResourceCost.add_time, time_tickTime,
      List.length_cons]
    by_cases hbx : d.rank.getD (if x.val = 0 then 0 else n - x.val) 0 < d.bwt.size
    · rw [dite_eq_left hbx]
      by_cases hc : d.bwt[d.rank.getD (if x.val = 0 then 0 else n - x.val) 0]'hbx = c ∧
          lo < (d.slpr.getD (d.rank.getD (if x.val = 0 then 0 else n - x.val) 0) 0 : ℤ) ∧
          (d.slpr.getD (d.rank.getD (if x.val = 0 then 0 else n - x.val) 0) 0 : ℤ) < hi
      · rw [ite_eq_left hc]; simp only [TimeM.time_pure, ResourceCost.zero_time]; omega
      · rw [ite_eq_right hc]; omega
    · rw [dite_eq_right hbx]; omega

private theorem words_quadCheckSideM {σ : ℕ} (d : PreprocData σ) (n : ℕ) (c : Fin σ)
    (lo hi : ℤ) (xs : List (Fin n)) :
    (quadCheckSideM d n c lo hi xs).time.words = 0 := by
  induction xs with
  | nil => simp [quadCheckSideM, ResourceCost.zero_words]
  | cons x xs ih =>
    simp only [quadCheckSideM, TimeM.time_bind, ResourceCost.add_words, time_tickTime]
    by_cases hbx : d.rank.getD (if x.val = 0 then 0 else n - x.val) 0 < d.bwt.size
    · rw [dite_eq_left hbx]
      by_cases hc : d.bwt[d.rank.getD (if x.val = 0 then 0 else n - x.val) 0]'hbx = c ∧
          lo < (d.slpr.getD (d.rank.getD (if x.val = 0 then 0 else n - x.val) 0) 0 : ℤ) ∧
          (d.slpr.getD (d.rank.getD (if x.val = 0 then 0 else n - x.val) 0) 0 : ℤ) < hi
      · rw [ite_eq_left hc]; simp [ResourceCost.zero_words]
      · rw [ite_eq_right hc]; simp [ih]
    · rw [dite_eq_right hbx]; simp [ih]

private def quadLoopM {σ : ℕ} (d : PreprocData σ) (n : ℕ) (xs : List (Fin n)) (i : ℕ) :
    TimeM ResourceCost Bool :=
  if hi : i < n then do
    tickTime 1
    if h1 : 1 ≤ i ∧ i < d.bwt.size ∧ i < d.psv.size ∧ i < d.nsv.size then
      if d.bwt[i - 1]'(by omega) ≠ d.bwt[i]'h1.2.1 then
        let ok1 ← quadCheckSideM d n (d.bwt[i - 1]'(by omega)) (d.psv[i]'h1.2.2.1)
          (d.nsv[i]'h1.2.2.2) xs
        if ok1 then
          let ok2 ← quadCheckSideM d n (d.bwt[i]'h1.2.1) (d.psv[i]'h1.2.2.1)
            (d.nsv[i]'h1.2.2.2) xs
          if ok2 then quadLoopM d n xs (i + 1)
          else pure false
        else pure false
      else quadLoopM d n xs (i + 1)
    else quadLoopM d n xs (i + 1)
  else pure true
termination_by n - i

private theorem ret_quadLoopM_iff {σ : ℕ} (T : List (Fin σ)) (xs : List (Fin T.length))
    (i : ℕ) (hi1 : 1 ≤ i) :
    (quadLoopM (preprocM T).ret T.length xs i).ret = true ↔
      ∀ j, i ≤ j → IsRunBreak T j → ∀ j' : Fin T.length, (j'.val = j - 1 ∨ j'.val = j) →
        ∃ x ∈ xs,
          (bwtRev T)[(bwtPos T x).val]'(by rw [length_bwtRev]; exact (bwtPos T x).isLt) =
            (bwtRev T)[j'.val]'(by rw [length_bwtRev]; exact j'.isLt) ∧
          psvRev T j < (slpr T (bwtPos T x).val : ℤ) ∧
          (slpr T (bwtPos T x).val : ℤ) < nsvRev T j := by
  set d := (preprocM T).ret
  have hbwt_sz : d.bwt.size = T.length := size_preprocM_bwt T
  have hpsv_sz : d.psv.size = T.length := size_preprocM_psv T
  have hnsv_sz : d.nsv.size = T.length := size_preprocM_nsv T
  induction hd : T.length - i generalizing i with
  | zero =>
    rw [quadLoopM, dite_eq_right (by omega)]
    simp only [TimeM.ret_pure, true_iff]
    intro j hj hbr
    have := hbr.lt_length; omega
  | succ rem ih =>
    have hi : i < T.length := by omega
    have h1 : 1 ≤ i ∧ i < d.bwt.size ∧ i < d.psv.size ∧ i < d.nsv.size := by omega
    rw [quadLoopM, dite_eq_left hi]
    simp only [TimeM.ret_bind]
    rw [dite_eq_left h1]
    have hnext := ih (i + 1) (by omega : 1 ≤ i + 1) (by omega : T.length - (i + 1) = rem)
    by_cases hne : d.bwt[i - 1]'(by omega) ≠ d.bwt[i]'h1.2.1
    · rw [ite_eq_left hne]
      simp only [TimeM.ret_bind]
      have hbw1 : d.bwt[i - 1]'(by omega) = (bwtRev T)[i - 1]'(by rw [length_bwtRev]; omega) :=
        getElem_preprocM_bwt T (by omega)
      have hbw2 : d.bwt[i]'h1.2.1 = (bwtRev T)[i]'(by rw [length_bwtRev]; exact hi) :=
        getElem_preprocM_bwt T hi
      have hpsv_i : d.psv[i]'h1.2.2.1 = psvRev T i := getElem_preprocM_psv T hi
      have hnsv_i : d.nsv[i]'h1.2.2.2 = nsvRev T i := getElem_preprocM_nsv T hi
      have hne_bwt : (bwtRev T)[i - 1]'(by rw [length_bwtRev]; omega) ≠
          (bwtRev T)[i]'(by rw [length_bwtRev]; exact hi) := by
        rwa [← hbw1, ← hbw2]
      have hbr_i : IsRunBreak T i := ⟨hi1, hi, hne_bwt⟩
      have hchk1 := ret_quadCheckSideM_iff T (d.bwt[i - 1]'(by omega))
        (d.psv[i]'h1.2.2.1) (d.nsv[i]'h1.2.2.2) xs
      have hchk2 := ret_quadCheckSideM_iff T (d.bwt[i]'h1.2.1)
        (d.psv[i]'h1.2.2.1) (d.nsv[i]'h1.2.2.2) xs
      by_cases hok1 : (quadCheckSideM d T.length (d.bwt[i - 1]'(by omega))
          (d.psv[i]'h1.2.2.1) (d.nsv[i]'h1.2.2.2) xs).ret = true
      · rw [ite_eq_left hok1]
        simp only [TimeM.ret_bind]
        by_cases hok2 : (quadCheckSideM d T.length (d.bwt[i]'h1.2.1)
            (d.psv[i]'h1.2.2.1) (d.nsv[i]'h1.2.2.2) xs).ret = true
        · rw [ite_eq_left hok2]
          refine hnext.trans ⟨?_, ?_⟩
          · intro hall j hj hbr j' hside
            rcases eq_or_lt_of_le hj with rfl | hlt
            · rcases hside with hs | hs
              · have h := hchk1.mp hok1
                rw [hbw1, hpsv_i, hnsv_i] at h
                simpa only [hs] using h
              · have h := hchk2.mp hok2
                rw [hbw2, hpsv_i, hnsv_i] at h
                simpa only [hs] using h
            · exact hall j (by omega) hbr j' hside
          · intro hall j hj hbr j' hside
            exact hall j (by omega) hbr j' hside
        · rw [ite_eq_right hok2]
          simp only [TimeM.ret_pure, Bool.false_eq_true, false_iff]
          intro hall
          have h := hall i (le_refl i) hbr_i ⟨i, hi⟩ (Or.inr rfl)
          rw [← hbw2, ← hpsv_i, ← hnsv_i] at h
          exact hok2 (hchk2.mpr h)
      · rw [ite_eq_right hok1]
        simp only [TimeM.ret_pure, Bool.false_eq_true, false_iff]
        intro hall
        have h := hall i (le_refl i) hbr_i ⟨i - 1, by omega⟩ (Or.inl rfl)
        rw [← hbw1, ← hpsv_i, ← hnsv_i] at h
        exact hok1 (hchk1.mpr h)
    · rw [ite_eq_right hne]
      push Not at hne
      have heq_bwt : (bwtRev T)[i - 1]'(by rw [length_bwtRev]; omega) =
          (bwtRev T)[i]'(by rw [length_bwtRev]; exact hi) := by
        rwa [← getElem_preprocM_bwt T (by omega), ← getElem_preprocM_bwt T hi]
      refine hnext.trans ⟨?_, ?_⟩
      · intro hall j hj hbr j' hside
        rcases eq_or_lt_of_le hj with rfl | hlt
        · exact absurd heq_bwt hbr.ne
        · exact hall j (by omega) hbr j' hside
      · intro hall j hj hbr j' hside
        exact hall j (by omega) hbr j' hside

private theorem time_quadLoopM_le {σ : ℕ} (d : PreprocData σ) (n : ℕ) (xs : List (Fin n))
    (i : ℕ) : (quadLoopM d n xs i).time.time ≤ (n - i) * (2 * xs.length + 1) := by
  induction hd : n - i generalizing i with
  | zero => rw [quadLoopM, dite_eq_right (by omega)]; simp [ResourceCost.zero_time]
  | succ rem ih =>
    have hi : i < n := by omega
    rw [quadLoopM, dite_eq_left hi]
    simp only [TimeM.time_bind, ResourceCost.add_time, time_tickTime]
    have hrec := ih (i + 1) (by omega)
    have hmul : (rem + 1) * (2 * xs.length + 1) = rem * (2 * xs.length + 1) + (2 * xs.length + 1) :=
      Nat.succ_mul rem _
    by_cases h1 : 1 ≤ i ∧ i < d.bwt.size ∧ i < d.psv.size ∧ i < d.nsv.size
    · rw [dite_eq_left h1]
      by_cases hne : d.bwt[i - 1]'(by omega) ≠ d.bwt[i]'h1.2.1
      · rw [ite_eq_left hne]
        simp only [TimeM.time_bind, ResourceCost.add_time]
        have ht1 := time_quadCheckSideM_le d n (d.bwt[i - 1]'(by omega))
          (d.psv[i]'h1.2.2.1) (d.nsv[i]'h1.2.2.2) xs
        have ht2 := time_quadCheckSideM_le d n (d.bwt[i]'h1.2.1)
          (d.psv[i]'h1.2.2.1) (d.nsv[i]'h1.2.2.2) xs
        by_cases hok1 : (quadCheckSideM d n (d.bwt[i - 1]'(by omega))
            (d.psv[i]'h1.2.2.1) (d.nsv[i]'h1.2.2.2) xs).ret = true
        · rw [ite_eq_left hok1]
          simp only [TimeM.time_bind, ResourceCost.add_time]
          by_cases hok2 : (quadCheckSideM d n (d.bwt[i]'h1.2.1)
              (d.psv[i]'h1.2.2.1) (d.nsv[i]'h1.2.2.2) xs).ret = true
          · rw [ite_eq_left hok2]; omega
          · rw [ite_eq_right hok2]; simp only [TimeM.time_pure, ResourceCost.zero_time]; omega
        · rw [ite_eq_right hok1]; simp only [TimeM.time_pure, ResourceCost.zero_time]; omega
      · rw [ite_eq_right hne]; omega
    · rw [dite_eq_right h1]; omega

private theorem words_quadLoopM {σ : ℕ} (d : PreprocData σ) (n : ℕ) (xs : List (Fin n))
    (i : ℕ) : (quadLoopM d n xs i).time.words = 0 := by
  induction hd : n - i generalizing i with
  | zero => rw [quadLoopM, dite_eq_right (by omega)]; simp [ResourceCost.zero_words]
  | succ rem ih =>
    have hi : i < n := by omega
    rw [quadLoopM, dite_eq_left hi]
    simp only [TimeM.time_bind, ResourceCost.add_words, time_tickTime]
    have hrec := ih (i + 1) (by omega)
    by_cases h1 : 1 ≤ i ∧ i < d.bwt.size ∧ i < d.psv.size ∧ i < d.nsv.size
    · rw [dite_eq_left h1]
      by_cases hne : d.bwt[i - 1]'(by omega) ≠ d.bwt[i]'h1.2.1
      · rw [ite_eq_left hne]
        simp only [TimeM.time_bind, ResourceCost.add_words, words_quadCheckSideM]
        by_cases hok1 : (quadCheckSideM d n (d.bwt[i - 1]'(by omega))
            (d.psv[i]'h1.2.2.1) (d.nsv[i]'h1.2.2.2) xs).ret = true
        · rw [ite_eq_left hok1]
          simp only [TimeM.time_bind, ResourceCost.add_words, words_quadCheckSideM]
          by_cases hok2 : (quadCheckSideM d n (d.bwt[i]'h1.2.1)
              (d.psv[i]'h1.2.2.1) (d.nsv[i]'h1.2.2.2) xs).ret = true
          · rw [ite_eq_left hok2]; simp [hrec]
          · rw [ite_eq_right hok2]; simp [ResourceCost.zero_words]
        · rw [ite_eq_right hok1]; simp [ResourceCost.zero_words]
      · rw [ite_eq_right hne]; omega
    · rw [dite_eq_right h1]; omega

/-- **Section 4.2 Quadratic Suffixientness Test** (`main.tex:308`): checks directly whether every
`c`-run break `i` has some `x ∈ xs` with `(bwtRev T)[bwtPos x] = c` and
`slpr (bwtPos x) ∈ boxRev T i`. -/
def algQuadraticM {σ : ℕ} (T : List (Fin σ)) (xs : List (Fin T.length)) :
    TimeM ResourceCost Bool := do
  let d ← preprocM T
  quadLoopM d T.length xs 1

/-- Correctness of Section 4.2's quadratic algorithm: for any valid text `T` and list of positions
`xs`, `(algQuadraticM T xs).ret = true ↔ IsSuffixient T xs.toFinset`. -/
theorem algQuadraticM_iff {σ : ℕ} {T : List (Fin σ)} (hT : IsValidText T)
    (xs : List (Fin T.length)) :
    (algQuadraticM T xs).ret = true ↔ IsSuffixient T xs.toFinset := by
  simp only [algQuadraticM, TimeM.ret_bind]
  rw [ret_quadLoopM_iff T xs 1 (le_refl 1), isSuffixient_iff_forall_run_break_box hT]
  constructor
  · intro hall i hbr i' hside
    obtain ⟨x, hx, hcond⟩ := hall i hbr.one_le hbr i' hside
    exact ⟨x, List.mem_toFinset.mpr hx, hcond⟩
  · intro hall i _ hbr i' hside
    obtain ⟨x, hx, hcond⟩ := hall i hbr i' hside
    exact ⟨x, List.mem_toFinset.mp hx, hcond⟩

/-- Quadratic time bound for Section 4.2's algorithm under `EffectiveAlphabet T` and `xs.Nodup`:
`O(n²)`. -/
theorem time_algQuadraticM_le {σ : ℕ} {T : List (Fin σ)} (heff : EffectiveAlphabet T)
    {xs : List (Fin T.length)} (hnd : xs.Nodup) :
    (algQuadraticM T xs).time.time ≤ 2 * T.length * T.length + 154 * T.length + 16 := by
  simp only [algQuadraticM, TimeM.time_bind, ResourceCost.add_time]
  have h1 := time_preprocM_le T
  have h2 := time_quadLoopM_le (preprocM T).ret T.length xs 1
  have hσ := effectiveAlphabet_le_length heff
  have hlen : xs.length ≤ T.length := by
    have h := hnd.length_le_card
    simpa only [Fintype.card_fin] using h
  have hmul : (T.length - 1) * (2 * xs.length + 1) ≤ T.length * (2 * T.length + 1) :=
    Nat.mul_le_mul (Nat.sub_le _ _) (by omega)
  have hexp : T.length * (2 * T.length + 1) = 2 * T.length * T.length + T.length := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm, ← Nat.mul_assoc]
  omega

/-- Linear space bound for Section 4.2's algorithm under `EffectiveAlphabet T`: `O(n)` words. -/
theorem words_algQuadraticM_le {σ : ℕ} {T : List (Fin σ)} (heff : EffectiveAlphabet T)
    (xs : List (Fin T.length)) :
    (algQuadraticM T xs).time.words ≤ 111 * T.length + 16 := by
  simp only [algQuadraticM, TimeM.time_bind, ResourceCost.add_words, words_quadLoopM, Nat.add_zero]
  have h1 := words_preprocM_le T
  have hσ := effectiveAlphabet_le_length heff
  omega

end Papers.arxiv_2506_08225
