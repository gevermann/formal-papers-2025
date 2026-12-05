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

public import Papers.arxiv_2506_08225.SlprBasic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Box Lemmas, `SLPR` Monotonicity, and Minimality Characterization (`arXiv:2506.08225`, §4.2–4.4)

This module builds on `SlprBasic` to prove:

* **Lemma 2** (`lem_rm_suffixes_slpr`, `main.tex:295–297`) plus
  the sentinel boundary case (`lem_rm_suffixes_slpr_sentinel`) and the combined run-break-box
  characterization `isSuffixient_iff_forall_run_break_box`.
* **Lemma 3** (`lem_not_in_box`, `main.tex:315–317`).
* **Box laminarity** (`box_inter_nonempty_iff_mem` and `box_inter_nonempty_iff_psv_lt_nsv`) and
  **monotonicity of `slpr`** on equal-character positions (`slpr_mono_same_char`).
* **Lemma 5** (`lem_def_smallest_suffixient`,
  `main.tex:375–377`) as a full biconditional (`↔`).
-/

public section

namespace Papers.arxiv_2506_08225

open Cslib.Algorithms.Lean.SuffixArray

variable {α : Type*}

section SlprBoxes

variable [LinearOrder α]

/-- Core suffix-in-box equivalence valid for ANY index `j ∈ [1, n - 1]` and `j' ∈ {j - 1, j}` with
`(bwtRev T)[j'] ≠ T[0]` whose slice `slice T (textPos j' - lcpRev[j]) (textPos j' + 1)` is a
right-extension. Specializes directly to both **Lemma 2** (`j` a run break) and the
`slpr`-to-`slpr` step of **Lemma 5** (`j = slpr (bwtPos y)`). -/
theorem rightExt_slice_isSuffix_iff_mem_box {T : List α} (hT : IsValidText T)
    {x : Fin T.length} {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j < T.length)
    {j' : Fin T.length} (hside : j'.val = j - 1 ∨ j'.val = j)
    (hcne : (bwtRev T)[j'.val]'(by rw [length_bwtRev]; exact j'.isLt) ≠ T[0]'hT.length_pos)
    (hle : (lcpRev T)[j]'(by rw [length_lcpRev]; exact hj2) ≤ (textPos T j').val)
    (hre : IsRightExtension T
      (slice T ((textPos T j').val - (lcpRev T)[j]'(by rw [length_lcpRev]; exact hj2))
        ((textPos T j').val + 1))) :
    let i := (bwtPos T x).val
    let c := (bwtRev T)[j'.val]'(by rw [length_bwtRev]; exact j'.isLt)
    slice T ((textPos T j').val - (lcpRev T)[j]'(by rw [length_lcpRev]; exact hj2))
      ((textPos T j').val + 1) <:+ T.take (x.val + 1) ↔
      (bwtRev T)[i]'(by rw [length_bwtRev]; exact (bwtPos T x).isLt) = c ∧
        psvRev T j < (slpr T i : ℤ) ∧ (slpr T i : ℤ) < nsvRev T j := by
  dsimp only
  have hi : (bwtPos T x).val < T.length := (bwtPos T x).isLt
  set c := (bwtRev T)[j'.val]'(by rw [length_bwtRev]; exact j'.isLt)
  set lj := (lcpRev T)[j]'(by rw [length_lcpRev]; exact hj2)
  set P := slice T ((textPos T j').val - lj) ((textPos T j').val + 1)
  have hPlen : P.length = lj + 1 := by rw [length_slice T (by omega)]; omega
  have htne_j' : (textPos T j').val ≠ 0 := by
    intro h0; exact hcne ((hT.bwtRev_eq_head_iff j').mpr h0)
  have hchar_j' : T[(textPos T j').val] = c := getElem_textPos_eq_bwtRev T j'
  have hslpr_lt : slpr T (bwtPos T x).val < T.length := slpr_lt_length hT hi
  have hbox_iff : psvRev T j < (slpr T (bwtPos T x).val : ℤ) ∧
      (slpr T (bwtPos T x).val : ℤ) < nsvRev T j ↔
      ∀ k (hk : k < T.length),
        min j (slpr T (bwtPos T x).val) ≤ k → k ≤ max j (slpr T (bwtPos T x).val) →
        lj ≤ (lcpRev T)[k]'(by rw [length_lcpRev]; exact hk) := by
    have h1 := mem_box_iff (lcpRev T) j (slpr T (bwtPos T x).val)
    have h2 := mem_box_iff_forall_between (lcpRev T) (i := j) (h := slpr T (bwtPos T x).val)
      (by rw [length_lcpRev]; exact hj2)
    have hslpr_lcp : slpr T (bwtPos T x).val < (lcpRev T).length := by
      rw [length_lcpRev]; exact hslpr_lt
    have h1' : slpr T (bwtPos T x).val ∈ box (lcpRev T) j ↔
        psvRev T j < (slpr T (bwtPos T x).val : ℤ) ∧
          (slpr T (bwtPos T x).val : ℤ) < nsvRev T j := by
      rw [h1, psvRev_eq, nsvRev_eq, and_iff_right hslpr_lcp]
    rw [← h1', h2]
    simp only [hslpr_lcp, true_and]
    constructor
    · intro hall k hk hmin hmax
      have := hall k hmin hmax
      rwa [getD_lcpRev_eq_getElem T hj2, getD_lcpRev_eq_getElem T hk] at this
    · intro hall k hmin hmax
      have hk : k < T.length := by omega
      have := hall k hk hmin hmax
      rwa [getD_lcpRev_eq_getElem T hj2, getD_lcpRev_eq_getElem T hk]
  rw [hbox_iff]
  have hslpr_ge :
      (slpr T (bwtPos T x).val ≤ (bwtPos T x).val ∧
        ∀ k (hk : k < T.length), slpr T (bwtPos T x).val ≤ k → k ≤ (bwtPos T x).val →
        (lcpRev T)[slpr T (bwtPos T x).val]'(by rw [length_lcpRev]; exact hslpr_lt) ≤
          (lcpRev T)[k]'(by rw [length_lcpRev]; exact hk)) ∨
      ((bwtPos T x).val < slpr T (bwtPos T x).val ∧
        ∀ k (hk : k < T.length), (bwtPos T x).val + 1 ≤ k → k ≤ slpr T (bwtPos T x).val →
        (lcpRev T)[slpr T (bwtPos T x).val]'(by rw [length_lcpRev]; exact hslpr_lt) ≤
          (lcpRev T)[k]'(by rw [length_lcpRev]; exact hk)) := by
    rcases slpr_interval_lcp_ge hT x with ⟨hji, a, _, hia_j, hmin⟩ | ⟨hij, b, _, hj_ib, hmin⟩
    · exact Or.inl ⟨hji, fun k hk hk1 hk2 ↦ hmin k hk (by omega) hk2⟩
    · exact Or.inr ⟨hij, fun k hk hk1 hk2 ↦ hmin k hk hk1 (by omega)⟩
  constructor
  · intro hsuf
    have hchar_x : T[x.val] = c := by
      have hP_app : P = slice T ((textPos T j').val - lj) (textPos T j').val ++ [c] := by
        rw [← hchar_j', slice_append_singleton T (Nat.sub_le _ _) (textPos T j').isLt]
      obtain ⟨p, hp⟩ := hsuf
      have hlast := congrArg List.getLast? hp
      rw [hP_app, ← List.append_assoc, List.getLast?_concat, List.take_add_one,
        List.getElem?_eq_getElem x.isLt, Option.toList_some, List.getLast?_concat] at hlast
      exact (Option.some.inj hlast).symm
    have hbwti : (bwtRev T)[(bwtPos T x).val]'(by rw [length_bwtRev]; exact hi) = c := by
      rw [getElem_bwtRev_bwtPos, hchar_x]
    have hxne : x.val ≠ 0 := by
      intro h0
      have h0' : c = T[0]'hT.length_pos := by simpa only [h0] using hchar_x.symm
      exact hcne h0'
    refine ⟨hbwti, ?_⟩
    have hlj_le_slpr : lj ≤
        (lcpRev T)[slpr T (bwtPos T x).val]'(by rw [length_lcpRev]; exact hslpr_lt) := by
      have := length_le_of_isRightExtension_isSuffix hT hxne hre hsuf
      rw [hPlen] at this
      omega
    have hlcs_ge : lj + 1 ≤ lcsLen (T.take (x.val + 1)) (T.take ((textPos T j').val + 1)) := by
      rw [le_lcsLen_iff]
      have h1 : lj + 1 ≤ (T.take (x.val + 1)).length := by
        have := hsuf.length_le; rw [hPlen] at this; exact this
      have h2 : lj + 1 ≤ (T.take ((textPos T j').val + 1)).length := by
        rw [List.length_take_of_le (by omega)]; omega
      refine ⟨h1, h2, ?_⟩
      obtain ⟨p1, hp1⟩ := hsuf
      have hp1len : p1.length = (T.take (x.val + 1)).length - (lj + 1) := by
        have := congrArg List.length hp1; rw [List.length_append, hPlen] at this; omega
      obtain ⟨p2, hp2⟩ := slice_isSuffix_take T ((textPos T j').val - lj) ((textPos T j').val + 1)
      have hp2len : p2.length = (T.take ((textPos T j').val + 1)).length - (lj + 1) := by
        have := congrArg List.length hp2
        rw [List.length_append] at this
        have : (slice T ((textPos T j').val - lj) ((textPos T j').val + 1)).length = lj + 1 := hPlen
        omega
      rw [← hp1len, ← hp1, List.drop_left, ← hp2len, ← hp2, List.drop_left]
    have hlcs_eq := lcsLen_take_succ_eq_succ_lcpLen T hxne htne_j' (hchar_x.trans hchar_j'.symm)
    simp only [bwtPos_textPos] at hlcs_eq
    rw [hlcs_eq] at hlcs_ge
    have hji_ge : ∀ k (hk : k < T.length),
        (j ≤ (bwtPos T x).val ∧ j ≤ k ∧ k ≤ (bwtPos T x).val) ∨
        ((bwtPos T x).val < j ∧ (bwtPos T x).val + 1 ≤ k ∧ k ≤ j) →
        lj ≤ (lcpRev T)[k]'(by rw [length_lcpRev]; exact hk) := by
      intro k hk hcond
      rcases eq_or_ne k j with rfl | hkj
      · exact le_refl _
      · rcases hcond with ⟨hji, hjk, hki⟩ | ⟨hij, hik, hkj'⟩
        · have hj'lt : j'.val < (bwtPos T x).val := by omega
          rw [List.lcpLen_comm] at hlcs_ge
          exact (le_lcpLen_drop_saRev_iff T hj'lt hi lj).mp (by omega) k hk (by omega) hki
        · have hilt : (bwtPos T x).val < j'.val := by omega
          exact (le_lcpLen_drop_saRev_iff T hilt j'.isLt lj).mp (by omega) k hk (by omega)
            (by rcases hside with h1 | h2 <;> omega)
    intro k hk hmin hmax
    rcases hslpr_ge with ⟨hsi, hge_s⟩ | ⟨his, hge_s⟩
    · rcases le_or_gt j (bwtPos T x).val with hji | hij
      · by_cases hkj : j ≤ k
        · exact hji_ge k hk (Or.inl ⟨hji, hkj, by omega⟩)
        · exact le_trans hlj_le_slpr (hge_s k hk (by omega) (by omega))
      · by_cases hki : k ≤ (bwtPos T x).val
        · exact le_trans hlj_le_slpr (hge_s k hk (by omega) hki)
        · exact hji_ge k hk (Or.inr ⟨hij, by omega, by omega⟩)
    · rcases le_or_gt j (bwtPos T x).val with hji | hij
      · by_cases hki : k ≤ (bwtPos T x).val
        · exact hji_ge k hk (Or.inl ⟨hji, by omega, hki⟩)
        · exact le_trans hlj_le_slpr (hge_s k hk (by omega) (by omega))
      · by_cases hkj : k ≤ j
        · exact hji_ge k hk (Or.inr ⟨hij, by omega, hkj⟩)
        · exact le_trans hlj_le_slpr (hge_s k hk (by omega) (by omega))
  · rintro ⟨hbwti, hall⟩
    have hchar_x : T[x.val] = c := by rw [← getElem_bwtRev_bwtPos, hbwti]
    have hxne : x.val ≠ 0 := by
      intro h0
      have h0' : c = T[0]'hT.length_pos := by simpa only [h0] using hchar_x.symm
      exact hcne h0'
    have hlj_le_slpr : lj ≤
        (lcpRev T)[slpr T (bwtPos T x).val]'(by rw [length_lcpRev]; exact hslpr_lt) :=
      hall (slpr T (bwtPos T x).val) hslpr_lt (min_le_right _ _) (le_max_right _ _)
    have hlcp_ge : lj ≤ List.lcpLen
        (T.reverse.drop ((saRev T)[(bwtPos T x).val]'(by rw [length_saRev]; exact hi)))
        (T.reverse.drop ((saRev T)[j'.val]'(by rw [length_saRev]; exact j'.isLt))) := by
      rcases lt_trichotomy (bwtPos T x).val j'.val with hij' | heq | hj'i
      · rw [le_lcpLen_drop_saRev_iff T hij' j'.isLt]
        intro k hk hk1 hk2
        have hkj : k ≤ j := by rcases hside with h1 | h2 <;> omega
        rcases hslpr_ge with ⟨hsi, _⟩ | ⟨his, hge_s⟩
        · exact hall k hk (by omega) (by omega)
        · by_cases hks : k ≤ slpr T (bwtPos T x).val
          · exact le_trans hlj_le_slpr (hge_s k hk (by omega) hks)
          · exact hall k hk (by omega) (by omega)
      · have hdrop : T.reverse.drop ((saRev T)[(bwtPos T x).val]'(by rw [length_saRev]; exact hi)) =
            T.reverse.drop ((saRev T)[j'.val]'(by rw [length_saRev]; exact j'.isLt)) := by
          simp [heq]
        rw [hdrop, List.lcpLen_self, reverse_drop_saRev_eq_reverse_take T htne_j',
          List.length_reverse, List.length_take_of_le (le_of_lt (textPos T j').isLt)]
        exact hle
      · rw [List.lcpLen_comm, le_lcpLen_drop_saRev_iff T hj'i hi]
        intro k hk hk1 hk2
        have hjk : j ≤ k := by rcases hside with h1 | h2 <;> omega
        rcases hslpr_ge with ⟨hsi, hge_s⟩ | ⟨his, _⟩
        · by_cases hks : slpr T (bwtPos T x).val ≤ k
          · exact le_trans hlj_le_slpr (hge_s k hk hks hk2)
          · exact hall k hk (by omega) (by omega)
        · exact hall k hk (by omega) (by omega)
    have hlcs_ge : lj + 1 ≤ lcsLen (T.take (x.val + 1)) (T.take ((textPos T j').val + 1)) := by
      have hlcs_eq := lcsLen_take_succ_eq_succ_lcpLen T hxne htne_j' (hchar_x.trans hchar_j'.symm)
      simp only [bwtPos_textPos] at hlcs_eq
      rw [hlcs_eq]
      omega
    have hEq := slice_eq_of_le_lcsLen T x.isLt (textPos T j').isLt hlcs_ge
    have hx_len : lj + 1 ≤ x.val + 1 := by
      have := lcsLen_le_length_left (T.take (x.val + 1)) (T.take ((textPos T j').val + 1))
      rw [List.length_take_of_le (by omega)] at this
      omega
    have h1 : x.val + 1 - (lj + 1) = x.val - lj := by omega
    have h2 : (textPos T j').val + 1 - (lj + 1) = (textPos T j').val - lj := by omega
    rw [h1, h2] at hEq
    dsimp only [P]
    rw [← hEq]
    exact slice_isSuffix_take T _ _

/-- **Lemma 2** (`\label{lem:rm-suffixes-slpr}`, `main.tex:295–297`) for any non-sentinel `c`-run
break `j` (`c ≠ T[0]`): `P = slice T (textPos j' - lcpRev[j]) (textPos j' + 1)` suffixes
`T.take (x + 1)` iff `(bwtRev T)[bwtPos T x] = c` and
`psvRev T j < slpr T (bwtPos T x) < nsvRev T j`.
-/
theorem lem_rm_suffixes_slpr {T : List α} (hT : IsValidText T)
    (x : Fin T.length) {j : ℕ} {c : α} (hc : c ≠ T[0]'hT.length_pos)
    (hjbr : IsCRunBreak T c j) {j' : Fin T.length} (hside : j'.val = j - 1 ∨ j'.val = j)
    (hj'c : (bwtRev T)[j'.val]'(by rw [length_bwtRev]; exact j'.isLt) = c) :
    let i := (bwtPos T x).val
    slice T
      ((textPos T j').val - (lcpRev T)[j]'(by rw [length_lcpRev]; exact hjbr.isRunBreak.lt_length))
      ((textPos T j').val + 1) <:+ T.take (x.val + 1) ↔
      (bwtRev T)[i]'(by rw [length_bwtRev]; exact (bwtPos T x).isLt) = c ∧
        psvRev T j < (slpr T i : ℤ) ∧ (slpr T i : ℤ) < nsvRev T j := by
  have hcne : (bwtRev T)[j'.val]'(by rw [length_bwtRev]; exact j'.isLt) ≠ T[0]'hT.length_pos := by
    rw [hj'c]; exact hc
  have hrb := run_break_slice_isCRightExtension hT hjbr.isRunBreak hside hcne
  simpa only [hj'c] using rightExt_slice_isSuffix_iff_mem_box hT (x := x)
    hjbr.isRunBreak.one_le hjbr.isRunBreak.lt_length hside hcne hrb.1
    ((isRightExtension_iff T _).mpr ⟨_, hrb.2⟩)

/-- Sentinel companion to **Lemma 2**: for any `T[0]`-run break `j`,
`[T[0]] <:+ T.take (x + 1)` iff `(bwtRev T)[bwtPos T x] = T[0]` and
`psvRev T j < slpr T (bwtPos T x) < nsvRev T j`. -/
theorem lem_rm_suffixes_slpr_sentinel {T : List α} (hT : IsValidText T)
    (x : Fin T.length) {j : ℕ} (hjbr : IsCRunBreak T (T[0]'hT.length_pos) j) :
    let i := (bwtPos T x).val
    [T[0]'hT.length_pos] <:+ T.take (x.val + 1) ↔
      (bwtRev T)[i]'(by rw [length_bwtRev]; exact (bwtPos T x).isLt) = T[0]'hT.length_pos ∧
        psvRev T j < (slpr T i : ℤ) ∧ (slpr T i : ℤ) < nsvRev T j := by
  set i := (bwtPos T x).val
  have hi : i < T.length := (bwtPos T x).isLt
  have h0_iff : [T[0]'hT.length_pos] <:+ T.take (x.val + 1) ↔ x.val = 0 := by
    constructor
    · rintro ⟨p, hp⟩
      have hlast := congrArg List.getLast? hp
      rw [List.getLast?_concat, List.take_add_one, List.getElem?_eq_getElem x.isLt,
        Option.toList_some, List.getLast?_concat] at hlast
      exact (hT.getElem_eq_head_iff x.isLt).mp (Option.some.inj hlast).symm
    · intro hx0
      simp [hx0, List.take_one, List.head?_eq_some_head hT.ne_nil, List.head_eq_getElem_zero]
  have hbwt_iff :
      (bwtRev T)[i]'(by rw [length_bwtRev]; exact hi) = T[0]'hT.length_pos ↔ x.val = 0 := by
    rw [getElem_bwtRev_bwtPos, hT.getElem_eq_head_iff x.isLt]
  dsimp only
  dsimp only [i] at hbwt_iff
  rw [h0_iff, hbwt_iff]
  refine ⟨fun hx0 ↦ ⟨hx0, ?_⟩, fun h ↦ h.1⟩
  have huniq : ∀ r (hr : r < T.length),
      (bwtRev T)[r]'(by rw [length_bwtRev]; exact hr) = T[0]'hT.length_pos → r = i := by
    intro r hr hrc
    have ht0 : (textPos T ⟨r, hr⟩).val = 0 := (hT.bwtRev_eq_head_iff ⟨r, hr⟩).mp hrc
    have hx_eq : textPos T ⟨r, hr⟩ = x := Fin.ext (ht0.trans hx0.symm)
    have hb_eq := congrArg (fun z ↦ (bwtPos T z).val) hx_eq
    simpa only [bwtPos_textPos] using hb_eq
  have hj_eq : j = i ∨ j = i + 1 := by
    rcases hjbr.eq_left_or_right with hleft | hright
    · have := huniq (j - 1) (by have := hjbr.isRunBreak.lt_length; omega) hleft
      have := hjbr.isRunBreak.one_le
      exact Or.inr (by omega)
    · exact Or.inl (huniq j hjbr.isRunBreak.lt_length hright)
  have hsb : sbpr T i = if 1 ≤ i then i else 0 := by
    by_cases h1 : 1 ≤ i
    · have ha : IsABelow T x 0 := ⟨by omega, by
        intro heq
        have := huniq (i - 1) (by omega) (heq.trans (hbwt_iff.mpr hx0))
        omega, fun k hk hk1 hk2 ↦ by
        have hkeq : k = (bwtPos T x).val := by omega
        simp [hkeq]⟩
      rw [ite_eq_left h1, sbpr_eq_of_isABelow ha]
      exact maxArgmin_unique (lcpRev T) (by omega) (by omega) (by omega)
        (fun k hk1 hk2 ↦ by rw [show k = i by omega])
        (fun k hk1 hk2 _ ↦ by omega)
    · have hno : ¬ ∃ a, IsABelow T x a := fun ⟨a, ha⟩ ↦ by have := ha.a_add_one_le; omega
      rw [ite_eq_right h1, sbpr_eq_zero_of_not_aBelow hno]
  have hsa : sapr T i = if i + 1 < T.length then i + 1 else 0 := by
    by_cases h2 : i + 1 < T.length
    · have hb : IsBAbove T x 0 := ⟨by omega, by
        intro heq
        have := huniq (i + 1) h2 (heq.symm.trans (hbwt_iff.mpr hx0))
        omega, fun k hk hk1 hk2 ↦ by
        have hkeq : k = (bwtPos T x).val := by omega
        simp [hkeq]⟩
      rw [ite_eq_left h2, sapr_eq_of_isBAbove hb]
      exact maxArgmin_unique (lcpRev T) (by omega) (by omega) (by omega)
        (fun k hk1 hk2 ↦ by rw [show k = i + 1 by omega])
        (fun k hk1 hk2 _ ↦ by omega)
    · have hno : ¬ ∃ b, IsBAbove T x b := fun ⟨b, hb⟩ ↦ by have := hb.add_one_lt; omega
      rw [ite_eq_right h2, sapr_eq_zero_of_not_bAbove hno]
  have hslpr_lt := slpr_lt_length hT hi
  have hmem_box : slpr T i ∈ box (lcpRev T) j := by
    rw [mem_box_iff_forall_between (lcpRev T)
      (by rw [length_lcpRev]; exact hjbr.isRunBreak.lt_length)]
    refine ⟨by rw [length_lcpRev]; exact hslpr_lt, fun k hk1 hk2 ↦ ?_⟩
    have hj_le_slpr : (lcpRev T).getD j 0 ≤ (lcpRev T).getD (slpr T i) 0 := by
      rcases hj_eq with rfl | rfl
      · have h1 : 1 ≤ i := hjbr.isRunBreak.one_le
        rw [slpr_eq_maxArgmaxPair]
        simpa only [hsb, ite_eq_left h1] using
          le_getD_maxArgmaxPair_left (lcpRev T) (sbpr T i) (sapr T i)
      · have h2 : i + 1 < T.length := hjbr.isRunBreak.lt_length
        rw [slpr_eq_maxArgmaxPair]
        simpa only [hsa, ite_eq_left h2] using
          le_getD_maxArgmaxPair_right (lcpRev T) (sbpr T i) (sapr T i)
    have hslpr_in : slpr T i = i ∨ slpr T i = i + 1 := by
      have h1 := one_le_slpr hT hi
      rcases maxArgmaxPair_mem (lcpRev T) (sbpr T i) (sapr T i) with h | h
      · rw [slpr_eq_maxArgmaxPair, h, hsb] at h1 ⊢
        split_ifs at h1 ⊢ <;> [exact Or.inl rfl; omega]
      · rw [slpr_eq_maxArgmaxPair, h, hsa] at h1 ⊢
        split_ifs at h1 ⊢ <;> [exact Or.inr rfl; omega]
    have hcases : k = j ∨ k = slpr T i := by
      rcases hj_eq with rfl | rfl <;> rcases hslpr_in with hs | hs <;> omega
    rcases hcases with rfl | rfl
    · exact le_refl _
    · exact hj_le_slpr
  have hbox := (mem_box_iff (lcpRev T) j (slpr T i)).mp hmem_box
  rw [psvRev_eq, nsvRev_eq]
  exact hbox.2

/-- Combined run-break characterization of suffixient sets via `slpr`, `psvRev`, and `nsvRev`
(underpinning both Section 4.2's quadratic algorithm and Section 4.3's Algorithm 2). -/
theorem isSuffixient_iff_forall_run_break_box {T : List α} (hT : IsValidText T)
    (S : Finset (Fin T.length)) :
    IsSuffixient T S ↔
      ∀ i, IsRunBreak T i → ∀ i' : Fin T.length,
        (i'.val = i - 1 ∨ i'.val = i) →
        ∃ x ∈ S,
          (bwtRev T)[(bwtPos T x).val]'(by rw [length_bwtRev]; exact (bwtPos T x).isLt) =
            (bwtRev T)[i'.val]'(by rw [length_bwtRev]; exact i'.isLt) ∧
          psvRev T i < (slpr T (bwtPos T x).val : ℤ) ∧
          (slpr T (bwtPos T x).val : ℤ) < nsvRev T i := by
  rw [isSuffixient_iff_run_breaks hT]
  constructor
  · rintro ⟨h0S, hall⟩ i hbr i' hside
    set c := (bwtRev T)[i'.val]'(by rw [length_bwtRev]; exact i'.isLt)
    have hcrb : IsCRunBreak T c i := ⟨hbr, by
      rcases hside with h1 | h2
      · exact Or.inl (by simp only [← h1]; rfl)
      · exact Or.inr (by simp only [← h2]; rfl)⟩
    by_cases hc0 : c = T[0]'hT.length_pos
    · refine ⟨⟨0, hT.length_pos⟩, h0S, ?_⟩
      rw [hc0] at hcrb ⊢
      exact (lem_rm_suffixes_slpr_sentinel hT ⟨0, hT.length_pos⟩ hcrb).mp (by
        simp [List.take_one, List.head?_eq_some_head hT.ne_nil, List.head_eq_getElem_zero])
    · obtain ⟨x, hxS, hsuf⟩ := hall i hbr i' hside hc0
      exact ⟨x, hxS, (lem_rm_suffixes_slpr hT x hc0 hcrb hside rfl).mp hsuf⟩
  · intro hall
    refine ⟨?_, fun i hbr i' hside hcne ↦ ?_⟩
    · obtain ⟨j, hjbr⟩ := (obs_run_break_sentinel hT).2.2.2
      rcases hjbr.eq_left_or_right with hleft | hright
      · obtain ⟨x, hxS, hbx, -, -⟩ := hall j hjbr.isRunBreak
          ⟨j - 1, by have := hjbr.isRunBreak.lt_length; omega⟩ (Or.inl rfl)
        rw [hleft, getElem_bwtRev_bwtPos, hT.getElem_eq_head_iff x.isLt] at hbx
        have hx0 : x = ⟨0, hT.length_pos⟩ := Fin.ext hbx
        rwa [← hx0]
      · obtain ⟨x, hxS, hbx, -, -⟩ := hall j hjbr.isRunBreak
          ⟨j, hjbr.isRunBreak.lt_length⟩ (Or.inr rfl)
        rw [hright, getElem_bwtRev_bwtPos, hT.getElem_eq_head_iff x.isLt] at hbx
        have hx0 : x = ⟨0, hT.length_pos⟩ := Fin.ext hbx
        rwa [← hx0]
    · set c := (bwtRev T)[i'.val]'(by rw [length_bwtRev]; exact i'.isLt)
      have hcrb : IsCRunBreak T c i := ⟨hbr, by
        rcases hside with h1 | h2
        · exact Or.inl (by simp only [← h1]; rfl)
        · exact Or.inr (by simp only [← h2]; rfl)⟩
      obtain ⟨x, hxS, hbx, hp, hn⟩ := hall i hbr i' hside
      exact ⟨x, hxS, (lem_rm_suffixes_slpr hT x hcne hcrb hside rfl).mpr ⟨hbx, hp, hn⟩⟩

/-! ## Lemma 3, Box Laminarity, `slpr` Monotonicity, and Lemma 5 -/

/-- **Lemma 3** (`\label{lem:not-in-box}`, `main.tex:315–317`):
if `j ∉ box l i` with `j ≠ i`, then `j < i → ∀ k < j, k ∉ box l i` and
`i < j → ∀ g > j, g ∉ box l i`. -/
theorem lem_not_in_box (l : List ℕ) {i j : ℕ} (hi : i < l.length) (hj : j < l.length)
    (hnot : j ∉ box l i) :
    (j < i → ∀ k, k < j → k ∉ box l i) ∧ (i < j → ∀ g, j < g → g ∉ box l i) := by
  rw [mem_box_iff] at hnot
  have hor : (j : ℤ) ≤ psv l i ∨ nsv l i ≤ (j : ℤ) := by
    by_contra h
    push Not at h
    exact hnot ⟨hj, h.1, h.2⟩
  constructor
  · intro hji k hkj hkmem
    have hpsv := psv_lt_self l i
    have hnsv := self_lt_nsv l hi
    have hbox := (mem_box_iff l i k).mp hkmem
    omega
  · intro hij g hjg hgmem
    have hpsv := psv_lt_self l i
    have hnsv := self_lt_nsv l hi
    have hbox := (mem_box_iff l i g).mp hgmem
    omega

/-- **Box Laminarity (membership form)**: two boxes `box l u` and `box l v` intersect iff
`u ∈ box l v` or `v ∈ box l u`. -/
theorem box_inter_nonempty_iff_mem (l : List ℕ) {u v : ℕ} (hu : u < l.length) (hv : v < l.length) :
    (box l u ∩ box l v).Nonempty ↔ u ∈ box l v ∨ v ∈ box l u := by
  constructor
  · rintro ⟨m, hm⟩
    rw [Finset.mem_inter, mem_box_iff_forall_between l hu, mem_box_iff_forall_between l hv] at hm
    rcases le_total (l.getD u 0) (l.getD v 0) with huv | hvu
    · right
      rw [mem_box_iff_forall_between l hu]
      refine ⟨hv, fun k hk1 hk2 ↦ ?_⟩
      by_cases hkm : min u m ≤ k ∧ k ≤ max u m
      · exact hm.1.2 k hkm.1 hkm.2
      · exact le_trans huv (hm.2.2 k (by omega) (by omega))
    · left
      rw [mem_box_iff_forall_between l hv]
      refine ⟨hu, fun k hk1 hk2 ↦ ?_⟩
      by_cases hkm : min v m ≤ k ∧ k ≤ max v m
      · exact hm.2.2 k hkm.1 hkm.2
      · exact le_trans hvu (hm.1.2 k (by omega) (by omega))
  · rintro (h | h)
    · exact ⟨u, Finset.mem_inter.mpr ⟨self_mem_box l hu, h⟩⟩
    · exact ⟨v, Finset.mem_inter.mpr ⟨h, self_mem_box l hv⟩⟩

/-- **Box Laminarity (PSV/NSV inequality form, underpinning Algorithm 3 line 424)**:
for `u ≤ v < l.length`, `box l u` and `box l v` intersect iff `psv l v < nsv l u`. -/
theorem box_inter_nonempty_iff_psv_lt_nsv (l : List ℕ) {u v : ℕ} (huv : u ≤ v) (hv : v < l.length) :
    (box l u ∩ box l v).Nonempty ↔ psv l v < nsv l u := by
  have hu : u < l.length := by omega
  constructor
  · rintro ⟨m, hm⟩
    rw [Finset.mem_inter, mem_box_iff, mem_box_iff] at hm
    omega
  · intro hlt
    by_contra hemp
    have hnot : ∀ m < l.length, ¬ (psv l u < (m : ℤ) ∧ (m : ℤ) < nsv l u ∧
        psv l v < (m : ℤ) ∧ (m : ℤ) < nsv l v) := by
      intro m hm hcond
      exact hemp ⟨m, Finset.mem_inter.mpr
        ⟨(mem_box_iff l u m).mpr ⟨hm, hcond.1, hcond.2.1⟩,
         (mem_box_iff l v m).mpr ⟨hm, hcond.2.2.1, hcond.2.2.2⟩⟩⟩
    have hpu := psv_lt_self l u
    have hnu := self_lt_nsv l hu
    have hpv := psv_lt_self l v
    have hnv := self_lt_nsv l hv
    by_cases hgap : psv l v + 1 < nsv l u
    · have hnn : 0 ≤ psv l v + 1 := by have := neg_one_le_psv l v; omega
      set m := (psv l v + 1).toNat
      have hm_eq : (m : ℤ) = psv l v + 1 := Int.toNat_of_nonneg hnn
      have hmlt : m < l.length := by have := nsv_le_length l u; omega
      have hu_not := hnot u hu
      exact hnot m hmlt ⟨by omega, by omega, by omega, by omega⟩
    · have heq : nsv l u = psv l v + 1 := by omega
      have hp_nn : 0 ≤ psv l v := by omega
      lift psv l v to ℕ using hp_nn with p hp
      have hq_eq : nsv l u = ((p + 1 : ℕ) : ℤ) := by omega
      have hq_lt : p + 1 < l.length := by omega
      have ⟨hpv_lt, hlp_lt⟩ := psv_spec_of_nonneg l hp.symm
      have ⟨huq_lt, hlq_lt⟩ := nsv_spec_of_lt l hq_lt hq_eq
      have hup : u ≤ p := by omega
      have hlu_le_lp : l.getD u 0 ≤ l.getD p 0 := by
        rcases lt_or_eq_of_le hup with hlt' | rfl
        · exact getD_le_of_lt_nsv l hlt' (by omega)
        · exact le_refl _
      have hlv_le_lq : l.getD v 0 ≤ l.getD (p + 1) 0 := by
        rcases lt_or_eq_of_le (show p + 1 ≤ v by omega) with hlt' | heq'
        · exact getD_le_of_psv_lt l (by omega) hlt'
        · rw [heq']
      omega

/-- **Monotonicity of `slpr` on equal-character positions**: if `i₁ ≤ i₂ < T.length` and
`(bwtRev T)[i₁] = (bwtRev T)[i₂]`, then `slpr T i₁ ≤ slpr T i₂`. -/
theorem slpr_mono_same_char {T : List α} (hT : IsValidText T)
    {i₁ i₂ : ℕ} (h12 : i₁ ≤ i₂) (hi₂ : i₂ < T.length)
    (hchar : (bwtRev T)[i₁]'(by rw [length_bwtRev]; omega) =
      (bwtRev T)[i₂]'(by rw [length_bwtRev]; exact hi₂)) :
    slpr T i₁ ≤ slpr T i₂ := by
  rcases eq_or_lt_of_le h12 with rfl | hlt
  · exact le_refl _
  let x₁ : Fin T.length := textPos T ⟨i₁, by omega⟩
  let x₂ : Fin T.length := textPos T ⟨i₂, hi₂⟩
  have hb1 : (bwtPos T x₁).val = i₁ := by simp [x₁, bwtPos_textPos]
  have hb2 : (bwtPos T x₂).val = i₂ := by simp [x₂, bwtPos_textPos]
  have hbw1 : (bwtRev T)[(bwtPos T x₁).val]'(by rw [length_bwtRev]; exact (bwtPos T x₁).isLt) =
      (bwtRev T)[i₁]'(by rw [length_bwtRev]; omega) := by simp [hb1]
  have hbw2 : (bwtRev T)[(bwtPos T x₂).val]'(by rw [length_bwtRev]; exact (bwtPos T x₂).isLt) =
      (bwtRev T)[i₂]'(by rw [length_bwtRev]; exact hi₂) := by simp [hb2]
  by_cases hsame_run : ∀ k (hk : k < T.length), i₁ ≤ k → k ≤ i₂ →
      (bwtRev T)[k]'(by rw [length_bwtRev]; exact hk) =
        (bwtRev T)[i₂]'(by rw [length_bwtRev]; exact hi₂)
  · have hsb_mono : sbpr T i₁ ≤ sbpr T i₂ ∧
        (lcpRev T).getD (sbpr T i₂) 0 ≤ (lcpRev T).getD (sbpr T i₁) 0 := by
      by_cases ha1 : ∃ a, IsABelow T x₁ a
      · obtain ⟨a, ha⟩ := ha1
        have ha2 : IsABelow T x₂ (a + (i₂ - i₁)) := by
          refine ⟨by have := ha.a_add_one_le; omega, ?_, fun k hk hk1 hk2 ↦ ?_⟩
          · have hidx : (bwtPos T x₂).val - (a + (i₂ - i₁)) - 1 = (bwtPos T x₁).val - a - 1 := by
              omega
            rw [hbw2, ← hchar, ← hbw1]
            simpa only [hidx] using ha.break_ne
          · rw [hbw2]
            by_cases hki : k ≤ i₁
            · exact (ha.run_eq k hk (by omega) (by omega)).trans (hbw1.trans hchar)
            · exact hsame_run k hk (by omega) (by omega)
        have heq1 : sbpr T i₁ = maxArgmin (lcpRev T) (i₁ - a) i₁ := by
          simpa only [hb1] using sbpr_eq_of_isABelow ha
        have heq2 : sbpr T i₂ = maxArgmin (lcpRev T) (i₁ - a) i₂ := by
          have hidx : i₂ - (a + (i₂ - i₁)) = i₁ - a := by omega
          simpa only [hb2, hidx] using sbpr_eq_of_isABelow ha2
        rw [heq1, heq2]
        obtain ⟨h1a, h1b, h1min, _⟩ := maxArgmin_spec (lcpRev T) (Nat.sub_le i₁ a)
        obtain ⟨h2a, _, h2min, h2max⟩ := maxArgmin_spec (lcpRev T) (by omega : i₁ - a ≤ i₂)
        have hle_val := h2min _ h1a (by omega)
        refine ⟨?_, hle_val⟩
        by_cases hm2 : maxArgmin (lcpRev T) (i₁ - a) i₂ ≤ i₁
        · exact h2max _ h1a (by omega) (le_antisymm hle_val (h1min _ h2a hm2)).symm
        · omega
      · have ha2 : ¬ ∃ a, IsABelow T x₂ a := by
          rintro ⟨a, ha⟩
          apply ha1
          have hia : i₂ - a ≤ i₁ := by
            by_contra hgt
            push Not at hgt
            have h1 := hsame_run (i₂ - a - 1) (by omega) (by omega) (by omega)
            have hbr := ha.break_ne
            rw [hbw2] at hbr
            exact hbr (by simpa only [hb2] using h1)
          refine ⟨i₁ - (i₂ - a), ⟨by have := ha.a_add_one_le; omega, ?_, fun k hk hk1 hk2 ↦ ?_⟩⟩
          · have hidx : (bwtPos T x₁).val - (i₁ - (i₂ - a)) - 1 = (bwtPos T x₂).val - a - 1 := by
              omega
            rw [hbw1, hchar, ← hbw2]
            simpa only [hidx] using ha.break_ne
          · rw [hbw1]
            exact (ha.run_eq k hk (by omega) (by omega)).trans (hbw2.trans hchar.symm)
        have h01 : sbpr T i₁ = 0 := by simpa only [hb1] using sbpr_eq_zero_of_not_aBelow ha1
        have h02 : sbpr T i₂ = 0 := by simpa only [hb2] using sbpr_eq_zero_of_not_aBelow ha2
        rw [h01, h02]; exact ⟨le_refl _, le_refl _⟩
    have hsa_mono : sapr T i₁ ≤ sapr T i₂ ∧
        (lcpRev T).getD (sapr T i₁) 0 ≤ (lcpRev T).getD (sapr T i₂) 0 := by
      by_cases hb2_ex : ∃ b, IsBAbove T x₂ b
      · obtain ⟨b, hb⟩ := hb2_ex
        have hb1_ex : IsBAbove T x₁ ((i₂ - i₁) + b) := by
          refine ⟨by have := hb.add_one_lt; omega, ?_, fun k hk hk1 hk2 ↦ ?_⟩
          · have hidx : (bwtPos T x₁).val + ((i₂ - i₁) + b) + 1 = (bwtPos T x₂).val + b + 1 := by
              omega
            rw [hbw1, hchar, ← hbw2]
            simpa only [hidx] using hb.break_ne
          · rw [hbw1]
            by_cases hki : k ≤ i₂
            · exact (hsame_run k hk (by omega) hki).trans hchar.symm
            · exact (hb.run_eq k hk (by omega) (by omega)).trans (hbw2.trans hchar.symm)
        have heq1 : sapr T i₁ = maxArgmin (lcpRev T) (i₁ + 1) (i₂ + b + 1) := by
          have hidx : i₁ + ((i₂ - i₁) + b) + 1 = i₂ + b + 1 := by omega
          simpa only [hb1, hidx] using sapr_eq_of_isBAbove hb1_ex
        have heq2 : sapr T i₂ = maxArgmin (lcpRev T) (i₂ + 1) (i₂ + b + 1) := by
          simpa only [hb2] using sapr_eq_of_isBAbove hb
        rw [heq1, heq2]
        obtain ⟨_, h1b, h1min, _⟩ := maxArgmin_spec (lcpRev T) (by omega : i₁ + 1 ≤ i₂ + b + 1)
        obtain ⟨_, h2b, h2min, h2max⟩ := maxArgmin_spec (lcpRev T) (by omega : i₂ + 1 ≤ i₂ + b + 1)
        have hle_val := h1min _ (by omega) h2b
        refine ⟨?_, hle_val⟩
        by_cases hm1 : i₂ + 1 ≤ maxArgmin (lcpRev T) (i₁ + 1) (i₂ + b + 1)
        · exact h2max _ hm1 h1b (le_antisymm hle_val (h2min _ hm1 h1b))
        · omega
      · have hb1_ex : ¬ ∃ b, IsBAbove T x₁ b := by
          rintro ⟨b, hb⟩
          apply hb2_ex
          have hib : i₂ ≤ i₁ + b := by
            by_contra hgt
            push Not at hgt
            have h1 := hsame_run (i₁ + b + 1) (by have := hb.add_one_lt; omega)
              (by omega) (by omega)
            have hbr := hb.break_ne
            rw [hbw1] at hbr
            exact hbr (hchar.trans (by simpa only [hb1] using h1.symm))
          refine ⟨i₁ + b - i₂, ⟨by have := hb.add_one_lt; omega, ?_, fun k hk hk1 hk2 ↦ ?_⟩⟩
          · have hidx : (bwtPos T x₂).val + (i₁ + b - i₂) + 1 = (bwtPos T x₁).val + b + 1 := by
              omega
            rw [hbw2, ← hchar, ← hbw1]
            simpa only [hidx] using hb.break_ne
          · rw [hbw2]
            exact (hb.run_eq k hk (by omega) (by omega)).trans (hbw1.trans hchar)
        have h01 : sapr T i₁ = 0 := by simpa only [hb1] using sapr_eq_zero_of_not_bAbove hb1_ex
        have h02 : sapr T i₂ = 0 := by simpa only [hb2] using sapr_eq_zero_of_not_bAbove hb2_ex
        rw [h01, h02]; exact ⟨le_refl _, le_refl _⟩
    have hsb1_le : sbpr T i₁ ≤ i₁ := by
      by_cases ha : ∃ a, IsABelow T x₁ a
      · obtain ⟨a, ha⟩ := ha
        have h1 : sbpr T i₁ = maxArgmin (lcpRev T) (i₁ - a) i₁ := by
          simpa only [hb1] using sbpr_eq_of_isABelow ha
        rw [h1]; exact (maxArgmin_spec (lcpRev T) (Nat.sub_le i₁ a)).2.1
      · have : sbpr T i₁ = 0 := by simpa only [hb1] using sbpr_eq_zero_of_not_aBelow ha
        omega
    have hsb2_le : sbpr T i₂ ≤ i₂ := by
      by_cases ha : ∃ a, IsABelow T x₂ a
      · obtain ⟨a, ha⟩ := ha
        have h1 : sbpr T i₂ = maxArgmin (lcpRev T) (i₂ - a) i₂ := by
          simpa only [hb2] using sbpr_eq_of_isABelow ha
        rw [h1]; exact (maxArgmin_spec (lcpRev T) (Nat.sub_le i₂ a)).2.1
      · have : sbpr T i₂ = 0 := by simpa only [hb2] using sbpr_eq_zero_of_not_aBelow ha
        omega
    have hsa2_gt : sapr T i₂ = 0 ∨ i₂ < sapr T i₂ := by
      by_cases hb : ∃ b, IsBAbove T x₂ b
      · obtain ⟨b, hb⟩ := hb
        have h1 : sapr T i₂ = maxArgmin (lcpRev T) (i₂ + 1) (i₂ + b + 1) := by
          simpa only [hb2] using sapr_eq_of_isBAbove hb
        rw [h1]; right
        have := (maxArgmin_spec (lcpRev T) (by omega : i₂ + 1 ≤ i₂ + b + 1)).1; omega
      · left; simpa only [hb2] using sapr_eq_zero_of_not_bAbove hb
    rw [slpr_eq_maxArgmaxPair, slpr_eq_maxArgmaxPair]
    rcases maxArgmaxPair_mem (lcpRev T) (sbpr T i₁) (sapr T i₁) with h1 | h1
    · rw [h1]
      rcases maxArgmaxPair_mem (lcpRev T) (sbpr T i₂) (sapr T i₂) with h2 | h2
      · rw [h2]; exact hsb_mono.1
      · rw [h2]
        rcases hsa2_gt with h0 | hgt
        · exfalso; have := one_le_slpr hT hi₂; rw [slpr_eq_maxArgmaxPair, h2, h0] at this; omega
        · omega
    · rw [h1]
      have h1_val : (lcpRev T).getD (sbpr T i₁) 0 ≤ (lcpRev T).getD (sapr T i₁) 0 := by
        have := le_getD_maxArgmaxPair_left (lcpRev T) (sbpr T i₁) (sapr T i₁)
        rwa [h1] at this
      have h2_val : (lcpRev T).getD (sbpr T i₂) 0 ≤ (lcpRev T).getD (sapr T i₂) 0 :=
        le_trans hsb_mono.2 (le_trans h1_val hsa_mono.2)
      rcases hsa2_gt with h0 | hgt
      · exfalso
        have hsa1_0 : sapr T i₁ = 0 := by omega
        have := one_le_slpr hT (by omega : i₁ < T.length)
        rw [slpr_eq_maxArgmaxPair, h1, hsa1_0] at this; omega
      · rw [maxArgmaxPair_eq_right_of_ge (lcpRev T) h2_val (by omega)]
        exact hsa_mono.1
  · push Not at hsame_run
    obtain ⟨m, hm_lt, hm1, hm2, hm_ne⟩ := hsame_run
    have hm1' : i₁ < m := by
      rcases lt_or_eq_of_le hm1 with h | rfl
      · exact h
      · exact absurd hchar hm_ne
    have hm2' : m < i₂ := by
      rcases lt_or_eq_of_le hm2 with h | rfl
      · exact h
      · exact absurd rfl hm_ne
    have h1_le_m : slpr T i₁ ≤ m := by
      have hsb_le : sbpr T i₁ ≤ m := by
        by_cases ha : ∃ a, IsABelow T x₁ a
        · obtain ⟨a, ha⟩ := ha
          have h1 : sbpr T i₁ = maxArgmin (lcpRev T) (i₁ - a) i₁ := by
            simpa only [hb1] using sbpr_eq_of_isABelow ha
          rw [h1]; have := (maxArgmin_spec (lcpRev T) (Nat.sub_le i₁ a)).2.1; omega
        · have : sbpr T i₁ = 0 := by simpa only [hb1] using sbpr_eq_zero_of_not_aBelow ha
          omega
      have hsa_le : sapr T i₁ ≤ m := by
        by_cases hb : ∃ b, IsBAbove T x₁ b
        · obtain ⟨b, hb⟩ := hb
          have hle_m : i₁ + b + 1 ≤ m := by
            by_contra hgt
            push Not at hgt
            have h1 := hb.run_eq m hm_lt (by omega) (by omega)
            rw [hbw1] at h1
            exact hm_ne (h1.trans hchar)
          have h1 : sapr T i₁ = maxArgmin (lcpRev T) (i₁ + 1) (i₁ + b + 1) := by
            simpa only [hb1] using sapr_eq_of_isBAbove hb
          rw [h1]
          have := (maxArgmin_spec (lcpRev T) (by omega : i₁ + 1 ≤ i₁ + b + 1)).2.1; omega
        · have : sapr T i₁ = 0 := by simpa only [hb1] using sapr_eq_zero_of_not_bAbove hb
          omega
      rcases maxArgmaxPair_mem (lcpRev T) (sbpr T i₁) (sapr T i₁) with h | h
      · rw [slpr_eq_maxArgmaxPair, h]; exact hsb_le
      · rw [slpr_eq_maxArgmaxPair, h]; exact hsa_le
    have hm_lt_2 : m < slpr T i₂ := by
      have ha2 : ∃ a, IsABelow T x₂ a :=
        exists_isABelow_of_lt_ne (k := m) (by omega) (by rw [hbw2]; exact hm_ne)
      obtain ⟨a, ha⟩ := ha2
      have hm_lt_ia : m < i₂ - a := by
        by_contra hge
        push Not at hge
        have h1 := ha.run_eq m hm_lt (by omega) (by omega)
        rw [hbw2] at h1
        exact hm_ne h1
      have hsb_gt : m < sbpr T i₂ := by
        have h1 : sbpr T i₂ = maxArgmin (lcpRev T) (i₂ - a) i₂ := by
          simpa only [hb2] using sbpr_eq_of_isABelow ha
        rw [h1]; have := (maxArgmin_spec (lcpRev T) (Nat.sub_le i₂ a)).1; omega
      have h1_slpr := one_le_slpr hT hi₂
      rcases maxArgmaxPair_mem (lcpRev T) (sbpr T i₂) (sapr T i₂) with h | h
      · rw [slpr_eq_maxArgmaxPair, h]; exact hsb_gt
      · by_cases hb : ∃ b, IsBAbove T x₂ b
        · obtain ⟨b, hb⟩ := hb
          have h2 : sapr T i₂ = maxArgmin (lcpRev T) (i₂ + 1) (i₂ + b + 1) := by
            simpa only [hb2] using sapr_eq_of_isBAbove hb
          rw [slpr_eq_maxArgmaxPair, h, h2]
          have := (maxArgmin_spec (lcpRev T) (by omega : i₂ + 1 ≤ i₂ + b + 1)).1; omega
        · have h0 : sapr T i₂ = 0 := by simpa only [hb2] using sapr_eq_zero_of_not_bAbove hb
          rw [slpr_eq_maxArgmaxPair, h, h0] at h1_slpr
          omega
    omega

/-- Longest right-extension suffixing `T.take (x + 1)` (`[T[0]]` when `x = 0`, and
`slice T (x - lcpRev[slpr (bwt x)]) (x + 1)` when `x > 0`). -/
def maxRightExt (T : List α) (hT : IsValidText T) (x : Fin T.length) : List α :=
  if x.val = 0 then
    [T[0]'hT.length_pos]
  else
    let j := slpr T (bwtPos T x).val
    let lj := (lcpRev T)[j]'(by rw [length_lcpRev]; exact slpr_lt_length hT (bwtPos T x).isLt)
    slice T (x.val - lj) (x.val + 1)

theorem maxRightExt_spec {T : List α} (hT : IsValidText T) (x : Fin T.length) :
    IsRightExtension T (maxRightExt T hT x) ∧
      maxRightExt T hT x <:+ T.take (x.val + 1) ∧
      ∀ w, IsRightExtension T w → w <:+ T.take (x.val + 1) → w <:+ maxRightExt T hT x := by
  dsimp only [maxRightExt]
  split_ifs with hx0
  · refine ⟨(isRightExtension_iff T _).mpr ⟨_, (obs_run_break_sentinel hT).1⟩, ?_,
      fun w hre hsuf ↦ ?_⟩
    · simp [hx0, List.take_one, List.head?_eq_some_head hT.ne_nil, List.head_eq_getElem_zero]
    · obtain ⟨c, hcre⟩ := (isRightExtension_iff T w).mp hre
      obtain ⟨u, -, rfl, -⟩ := (isCRightExtension_iff T w c).mp hcre
      have hlen := hsuf.length_le
      rw [hx0, List.length_take_of_le hT.length_pos, List.length_append, List.length_singleton]
        at hlen
      have hu0 : u = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hu0
      have hc : c = T[0]'hT.length_pos := by
        obtain ⟨p, hp⟩ := hsuf
        have hlast := congrArg List.getLast? hp
        rw [List.nil_append, List.getLast?_concat, hx0, List.take_one,
          List.head?_eq_some_head hT.ne_nil, Option.toList_some, List.head_eq_getElem_zero,
          List.getLast?_singleton] at hlast
        exact Option.some.inj hlast
      rw [hc]
      exact List.suffix_refl _
  · have hcor := corollary_slpr hT hx0
    refine ⟨hcor.2.1, slice_isSuffix_take T _ _, fun w hre hsuf ↦ ?_⟩
    have hlen := length_le_of_isRightExtension_isSuffix hT hx0 hre hsuf
    obtain ⟨hlw, heqw⟩ := (isSuffix_take_iff_eq_slice (by omega)).mp hsuf
    rw [← heqw]
    exact slice_isSuffix_slice T (by omega) (by omega) (by omega)

/-- For any `x, y`, `maxRightExt T hT x <:+ maxRightExt T hT y` iff they have the same `bwtRev`
character and `slpr (bwtPos y) ∈ boxRev T (slpr (bwtPos x))`. -/
theorem maxRightExt_isSuffix_iff {T : List α} (hT : IsValidText T) (x y : Fin T.length) :
    maxRightExt T hT x <:+ maxRightExt T hT y ↔
      (bwtRev T)[(bwtPos T x).val]'(by rw [length_bwtRev]; exact (bwtPos T x).isLt) =
        (bwtRev T)[(bwtPos T y).val]'(by rw [length_bwtRev]; exact (bwtPos T y).isLt) ∧
      slpr T (bwtPos T y).val ∈ boxRev T (slpr T (bwtPos T x).val) := by
  have hsuff : maxRightExt T hT x <:+ maxRightExt T hT y ↔
      maxRightExt T hT x <:+ T.take (y.val + 1) := by
    constructor
    · intro h; exact h.trans (maxRightExt_spec hT y).2.1
    · intro h; exact (maxRightExt_spec hT y).2.2 _ (maxRightExt_spec hT x).1 h
  rw [hsuff]
  by_cases hx0 : x.val = 0
  · have hmx : maxRightExt T hT x = [T[0]'hT.length_pos] := by simp [maxRightExt, hx0]
    rw [hmx]
    have hy0_iff : [T[0]'hT.length_pos] <:+ T.take (y.val + 1) ↔ y.val = 0 := by
      constructor
      · rintro ⟨p, hp⟩
        have hlast := congrArg List.getLast? hp
        rw [List.getLast?_concat, List.take_add_one, List.getElem?_eq_getElem y.isLt,
          Option.toList_some, List.getLast?_concat] at hlast
        exact (hT.getElem_eq_head_iff y.isLt).mp (Option.some.inj hlast).symm
      · intro hy0
        simp [hy0, List.take_one, List.head?_eq_some_head hT.ne_nil, List.head_eq_getElem_zero]
    rw [hy0_iff, getElem_bwtRev_bwtPos, getElem_bwtRev_bwtPos]
    constructor
    · intro hy0
      have hxy : x = y := Fin.ext (hx0.trans hy0.symm)
      subst hxy
      refine ⟨rfl, ?_⟩
      rw [boxRev_eq]
      exact self_mem_box (lcpRev T)
        (by rw [length_lcpRev]; exact slpr_lt_length hT (bwtPos T x).isLt)
    · rintro ⟨hchar, _⟩
      have h0 : T[y.val] = T[0]'hT.length_pos := by simpa only [hx0] using hchar.symm
      exact (hT.getElem_eq_head_iff y.isLt).mp h0
  · have hcor := corollary_slpr hT hx0
    set ix := (bwtPos T x).val
    set jx := slpr T ix
    have hjx1 : 1 ≤ jx := one_le_slpr hT (bwtPos T x).isLt
    have hjx2 : jx < T.length := slpr_lt_length hT (bwtPos T x).isLt
    set dx := if jx ≤ ix then 0 else 1
    let jxd : Fin T.length := ⟨jx - dx, by omega⟩
    have hside : jxd.val = jx - 1 ∨ jxd.val = jx := by
      dsimp only [jxd, dx]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
    have hjxd_char : (bwtRev T)[jxd.val]'(by rw [length_bwtRev]; exact jxd.isLt) = T[x.val] := by
      rcases slpr_interval_lcp_ge hT x with ⟨hji, a, ha, hia_j, _⟩ | ⟨hij, b, hb, hj_ib, _⟩
      · have hjeq : jxd.val = jx := by
          dsimp only [jxd, dx, jx, ix]; rw [ite_eq_left hji]; simp
        have hrun := ha.run_eq jx hjx2 hia_j hji
        rw [getElem_bwtRev_bwtPos] at hrun
        simpa only [hjeq] using hrun
      · have hnot : ¬ jx ≤ ix := not_le.mpr hij
        have hjeq : jxd.val = jx - 1 := by
          dsimp only [jxd, dx, jx, ix]; rw [ite_eq_right hnot]
        have hrun := hb.run_eq (jx - 1) (by omega) (by dsimp only [jx, ix]; omega)
          (by dsimp only [jx, ix]; omega)
        rw [getElem_bwtRev_bwtPos] at hrun
        simpa only [hjeq] using hrun
    have hcne :
        (bwtRev T)[jxd.val]'(by rw [length_bwtRev]; exact jxd.isLt) ≠ T[0]'hT.length_pos := by
      rw [hjxd_char]
      exact fun h ↦ hx0 ((hT.getElem_eq_head_iff x.isLt).mp h)
    have hmx_eq : maxRightExt T hT x =
        slice T ((textPos T jxd).val - (lcpRev T)[jx]'(by rw [length_lcpRev]; exact hjx2))
          ((textPos T jxd).val + 1) := by
      simp only [maxRightExt, hx0, ↓reduceIte]
      exact hcor.2.2.2.2
    rw [hmx_eq]
    have hiff := rightExt_slice_isSuffix_iff_mem_box hT (x := y) hjx1 hjx2 hside hcne hcor.2.2.2.1
      (by rw [← hcor.2.2.2.2]; exact hcor.2.1)
    dsimp only at hiff
    rw [hiff, boxRev_eq, mem_box_iff, psvRev_eq, nsvRev_eq, hjxd_char]
    have hslpr_y_lt : slpr T (bwtPos T y).val < (lcpRev T).length := by
      rw [length_lcpRev]; exact slpr_lt_length hT (bwtPos T y).isLt
    simp only [getElem_bwtRev_bwtPos, hslpr_y_lt, true_and, eq_comm]

/-- **Lemma 5** (`\label{lem:def-smallest-suffixient}`, `main.tex:375–377`), proved as a full
biconditional (`↔`): a suffixient set `S` has minimum cardinality iff for all distinct `x, y ∈ S`,
either `(bwtRev T)[bwtPos T x] ≠ (bwtRev T)[bwtPos T y]` or
`boxRev T (slpr T (bwtPos T x))` and `boxRev T (slpr T (bwtPos T y))` are disjoint. -/
theorem lem_def_smallest_suffixient {T : List α} (hT : IsValidText T)
    {S : Finset (Fin T.length)} (hS : IsSuffixient T S) :
    IsMinSuffixient T S ↔
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
        (bwtRev T)[(bwtPos T x).val]'(by rw [length_bwtRev]; exact (bwtPos T x).isLt) ≠
          (bwtRev T)[(bwtPos T y).val]'(by rw [length_bwtRev]; exact (bwtPos T y).isLt) ∨
        Disjoint (boxRev T (slpr T (bwtPos T x).val)) (boxRev T (slpr T (bwtPos T y).val)) := by
  constructor
  · intro hmin x hxS y hyS hxy
    by_contra hnot
    push Not at hnot
    obtain ⟨hchar, hndisj⟩ := hnot
    rw [Finset.not_disjoint_iff] at hndisj
    have hne : (box (lcpRev T) (slpr T (bwtPos T x).val) ∩
        box (lcpRev T) (slpr T (bwtPos T y).val)).Nonempty := by
      obtain ⟨m, hm1, hm2⟩ := hndisj
      exact ⟨m, Finset.mem_inter.mpr ⟨by simpa only [boxRev_eq] using hm1,
        by simpa only [boxRev_eq] using hm2⟩⟩
    have hmem := (box_inter_nonempty_iff_mem (lcpRev T)
      (by rw [length_lcpRev]; exact slpr_lt_length hT (bwtPos T x).isLt)
      (by rw [length_lcpRev]; exact slpr_lt_length hT (bwtPos T y).isLt)).mp hne
    have hdrop : ∀ a b : Fin T.length, a ∈ S → b ∈ S → a ≠ b →
        maxRightExt T hT a <:+ maxRightExt T hT b → False := by
      intro a b haS hbS hab hsuf_ab
      have hsuf_er : IsSuffixient T (S.erase a) := by
        rw [isSuffixient_iff]
        intro w hre
        obtain ⟨z, hzS, hzw⟩ := (isSuffixient_iff T S).mp hS w hre
        by_cases hza : z = a
        · subst hza
          have hw_ma := (maxRightExt_spec hT z).2.2 w hre hzw
          exact ⟨b, Finset.mem_erase.mpr ⟨hab.symm, hbS⟩,
            (hw_ma.trans hsuf_ab).trans (maxRightExt_spec hT b).2.1⟩
        · exact ⟨z, Finset.mem_erase.mpr ⟨hza, hzS⟩, hzw⟩
      have hcard_le := ((isMinSuffixient_iff T S).mp hmin).2 (S.erase a) hsuf_er
      have hcard_lt := Finset.card_erase_lt_of_mem haS
      omega
    rcases hmem with hx_in_y | hy_in_x
    · exact hdrop y x hyS hxS hxy.symm
        ((maxRightExt_isSuffix_iff hT y x).mpr
          ⟨hchar.symm, by simpa only [boxRev_eq] using hx_in_y⟩)
    · exact hdrop x y hxS hyS hxy
        ((maxRightExt_isSuffix_iff hT x y).mpr
          ⟨hchar, by simpa only [boxRev_eq] using hy_in_x⟩)
  · intro hpair
    rw [isMinSuffixient_iff_card_eq_supermaximal]
    refine ⟨hS, ?_⟩
    have hanti : ∀ x ∈ S, ∀ y ∈ S, maxRightExt T hT x <:+ maxRightExt T hT y → x = y := by
      intro x hxS y hyS hsuf_xy
      by_contra hxy
      obtain ⟨hchar, hmem⟩ := (maxRightExt_isSuffix_iff hT x y).mp hsuf_xy
      rcases hpair x hxS y hyS hxy with hne | hdisj
      · exact hne hchar
      · have hself : slpr T (bwtPos T y).val ∈ boxRev T (slpr T (bwtPos T y).val) := by
          rw [boxRev_eq]
          exact self_mem_box (lcpRev T)
            (by rw [length_lcpRev]; exact slpr_lt_length hT (bwtPos T y).isLt)
        exact Finset.disjoint_left.mp hdisj hmem hself
    refine Finset.card_bij (fun x _ ↦ maxRightExt T hT x) ?_ ?_ ?_
    · intro x hxS
      rw [mem_supermaximalExtensions_iff, isSupermaximalExtension_iff]
      refine ⟨(maxRightExt_spec hT x).1, fun w' hre' hne hsuf' ↦ ?_⟩
      obtain ⟨y, hyS, hyw'⟩ := (isSuffixient_iff T S).mp hS w' hre'
      have hw'_my := (maxRightExt_spec hT y).2.2 w' hre' hyw'
      have hxy := hanti x hxS y hyS (hsuf'.trans hw'_my)
      subst hxy
      have hlen1 := hsuf'.length_le
      have hlen2 := hw'_my.length_le
      obtain ⟨p, hp⟩ := hsuf'
      have hp0 : p = [] := List.eq_nil_of_length_eq_zero (by
        have := congrArg List.length hp; rw [List.length_append] at this; omega)
      rw [hp0, List.nil_append] at hp
      exact hne hp.symm
    · intro x hxS y hyS heq
      exact hanti x hxS y hyS (heq ▸ List.suffix_refl _)
    · intro w hw
      have hwsm := (mem_supermaximalExtensions_iff T w).mp hw
      obtain ⟨hwre, hwmax⟩ := (isSupermaximalExtension_iff T w).mp hwsm
      obtain ⟨x, hxS, hxw⟩ := (isSuffixient_iff T S).mp hS w hwre
      refine ⟨x, hxS, ?_⟩
      have hsuf := (maxRightExt_spec hT x).2.2 w hwre hxw
      by_contra hne
      exact hwmax (maxRightExt T hT x) (maxRightExt_spec hT x).1 hne hsuf

end SlprBoxes

end Papers.arxiv_2506_08225
