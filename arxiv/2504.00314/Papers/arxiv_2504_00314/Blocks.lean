module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sungkon Chang, "The Chung-Graham Expansion",
   arXiv:2504.00314 (v1), https://arxiv.org/abs/2504.00314 (2025). Original paper copyright (c)
   2025 Sungkon Chang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2504_00314.BlockDecomp
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases

/-!
# Equivalence $\mathcal{E} = \mathcal{F}$, Examples, and Section 5 Errata

This module completes the formalization of Section 5 of Sungkon Chang,
*"The Chung-Graham Expansion"* (`arXiv:2504.00314v1`): proving Proposition 5.6 ($\mathcal{E} =
\mathcal{F}$ for positive even `d`), characterizing $\mathcal{E}_\circ$ via absence of maximal
prefixes, verifying the `d = 4` examples, and formalizing the Section 5 prose discrepancy
witnesses.

## Main declarations

* `isChungGraham_filter_lt`: prefix truncation `ε.filter (· < m)` preserves `IsChungGraham d`.
* `inE_iff_isChungGraham`: Proposition 5.6 ($\mathcal{E} = \mathcal{F}$ for positive even `d`).
* `inE0_iff_isChungGraham_and_not_startsWithMaximal`,
  `exists_startsWithMaximal_of_isChungGraham_not_inE0`: carry-over characterization of `InE0 d`.
* `example_inE0_four_valid`, `example_not_inE0_four_invalid`: `d = 4` examples from Section 5.
* `erratum_line619_paramA_eq_paramB_two`, `erratum_line621_lowerProperOrderOne_gt_paramB_sub_two`,
  `erratum_line621_restricted_breaks_prop56`: Section 5 prose discrepancy witnesses.

## Source correspondence

* `CG-Decomp-public.tex` (`arXiv:2504.00314v1`), Section 5
  (`\label{sec:cs}`, lines 619–750):
  * Examples at `d = 4` (lines 651–657) — `example_inE0_four_valid`,
    `example_not_inE0_four_invalid`.
  * Proposition 5.6 (lines 710–750) — `inE_iff_isChungGraham`.

## Formalization Notes

* Line 619 of `CG-Decomp-public.tex` (`arXiv:2504.00314v1`) states $A = K_d - 1 < B = F_{2+d} - 1$
  for all $d \ge 1$, whereas equality $A = B = 2$ holds at $d = 2$ (witnessed by
  `erratum_line619_paramA_eq_paramB_two`, showing `maximalSeq 2 3` is in `InE 2` /
  `IsChungGraham 2` while `[1, 1, 2]` is not a lower proper block).
* Line 621 states that lower proper blocks of order $1$ are $(\zeta'_1)$ with $0 \le \zeta'_1 \le
  B - 2$, whereas $m = 1$ gives $\zeta'_1 < \beta^{(1)}_1 = B$, i.e. $0 \le \zeta'_1 \le B - 1$
  (witnessed by `erratum_line621_lowerProperOrderOne_gt_paramB_sub_two` at `[6]` for $d = 4$ and
  `[1]` for $d = 2$, and `erratum_line621_restricted_breaks_prop56` showing that restricting
  order-`1` lower proper tuples to `≤ B - 2` excludes `Finsupp.single 0 (paramB d - 1)` from
  $\mathcal{E}$ while it belongs to $\mathcal{F}$, falsifying Proposition 5.6).
-/

public section

namespace Papers.arxiv_2504_00314

private theorem two_le_of_pos_of_even {d : ℕ} (hd_pos : 0 < d) (hd_even : Even d) : 2 ≤ d := by
  rcases hd_even with ⟨k, rfl⟩
  omega

/-! ### Equivalence $\mathcal{E} = \mathcal{F}$ and carry-over bridge -/

private theorem isChungGraham_of_initialBlock {d : ℕ} (hd_pos : 0 < d) (hd_even : Even d)
    {b₀ : List ℕ} (hb₀ : IsLowerProperTuple d b₀ ∨ ∃ n ≥ 1, b₀ = toTuple (maximalSeq d n)) :
    IsChungGraham d (ofTuple b₀) := by
  have hd : 2 ≤ d := two_le_of_pos_of_even hd_pos hd_even
  have hB2 : 2 ≤ paramB d := two_le_paramB hd
  have hA2 : 2 ≤ paramA d := two_le_paramA hd
  rcases hb₀ with hlow | ⟨n, hn1, rfl⟩
  · rw [isLowerProperTuple_iff hd] at hlow
    rcases hlow with ⟨c, hc, rfl⟩ | ⟨r, c, hc, rfl⟩
    · rw [ofTuple_singleton, isChungGraham_iff]
      refine ⟨⟨by simp [hc.le], fun k hk ↦ ?_⟩, fun m hm1 hm _ ↦ ?_, fun k _ hk1 _ hk _ ↦ ?_⟩
      · simp [show 0 ≠ k by omega]
      · simp only [Finsupp.single_apply, show ¬ (0 = m) by omega, ↓reduceIte] at hm
        omega
      · simp only [Finsupp.single_apply, show ¬ (0 = k) by omega, ↓reduceIte] at hk
        omega
    · rw [isChungGraham_iff]
      refine ⟨⟨?_, fun k hk ↦ ?_⟩, fun _ _ _ _ ↦ ?_, fun k j hk1 hkj hk hj ↦ ?_⟩
      · rw [ofTuple_longBlock_apply]
        simp [hc.le.trans (Nat.sub_le _ _)]
      · rw [ofTuple_longBlock_apply]
        split_ifs <;> omega
      · rw [ofTuple_longBlock_apply]
        simp only [↓reduceIte]
        omega
      · rw [ofTuple_longBlock_apply] at hk hj
        have hk_eq : k = r + 1 := by split_ifs at hk <;> omega
        have hj_eq : j = r + 1 := by split_ifs at hj <;> omega
        omega
  · rw [ofTuple_toTuple]
    exact isChungGraham_maximalSeq hd_pos hd_even hn1

private theorem upperProper_props {d : ℕ} (hd : 2 ≤ d) {b : List ℕ}
    (hb : IsUpperProperTuple d b) :
    (∀ i, ofTuple b i ≤ paramA d) ∧
      (∀ i, ofTuple b i = paramA d → 1 ≤ i ∧ i = b.length - 1 ∧ ofTuple b 0 ≤ paramA d - 2) := by
  have hA2 : 2 ≤ paramA d := two_le_paramA hd
  rw [isUpperProperTuple_iff hd] at hb
  rcases hb with ⟨c, hc, rfl⟩ | ⟨r, c, hc, rfl⟩
  · refine ⟨fun i ↦ ?_, fun i hi ↦ ?_⟩
    · rw [ofTuple_singleton, Finsupp.single_apply]
      split_ifs <;> omega
    · rw [ofTuple_singleton, Finsupp.single_apply] at hi
      split_ifs at hi <;> omega
  · refine ⟨fun i ↦ ?_, fun i hi ↦ ?_⟩
    · rw [ofTuple_longBlock_apply]
      split_ifs <;> omega
    · rw [ofTuple_longBlock_apply] at hi
      have hi_eq : i = r + 1 := by split_ifs at hi <;> omega
      refine ⟨by omega, by simp [hi_eq], ?_⟩
      rw [ofTuple_longBlock_apply]
      simp only [↓reduceIte]
      omega

private theorem isChungGraham_append_upper {d : ℕ} (hd : 2 ≤ d) {L b : List ℕ}
    (hL_ne : L ≠ []) (hL : IsChungGraham d (ofTuple L)) (hb : IsUpperProperTuple d b) :
    IsChungGraham d (ofTuple (L ++ b)) := by
  have hA2 : 2 ≤ paramA d := two_le_paramA hd
  have hL_pos : 1 ≤ L.length := List.length_pos_iff.mpr hL_ne
  have h0_eq : ofTuple (L ++ b) 0 = ofTuple L 0 := by
    rw [ofTuple_append_apply]
    simp [show 0 < L.length by omega]
  obtain ⟨hb_le, hb_last⟩ := upperProper_props hd hb
  rw [isChungGraham_iff]
  refine ⟨⟨h0_eq ▸ hL.apply_zero_le, fun k hk ↦ ?_⟩,
    fun m hm1 hm hmid ↦ ?_, fun k j hk1 hkj hk hj ↦ ?_⟩
  · rw [ofTuple_append_apply]
    split_ifs with hk_lt
    · exact hL.apply_le_paramA hk
    · exact hb_le (k - L.length)
  · rw [ofTuple_append_apply] at hm
    by_cases hm_lt : m < L.length
    · simp only [hm_lt, ↓reduceIte] at hm
      have hmidL : ∀ k, 1 ≤ k → k < m → ofTuple L k = paramA d - 1 := fun k hk1 hkm ↦ by
        have hres := hmid k hk1 hkm
        rwa [ofTuple_append_apply, ite_eq_left_iff.mpr fun h ↦ absurd (hkm.trans hm_lt) h] at hres
      exact h0_eq ▸ (isChungGraham_iff.mp hL).2.1 m hm1 hm hmidL
    · exfalso
      simp only [hm_lt, ↓reduceIte] at hm
      obtain ⟨_, _, hb0⟩ := hb_last (m - L.length) hm
      have hp_eq := hmid L.length hL_pos (by omega)
      rw [ofTuple_append_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl _),
        Nat.sub_self] at hp_eq
      omega
  · rw [ofTuple_append_apply] at hk hj
    by_cases hj_lt : j < L.length
    · have hk_lt : k < L.length := hkj.trans hj_lt
      simp only [hk_lt, ↓reduceIte] at hk
      simp only [hj_lt, ↓reduceIte] at hj
      obtain ⟨w, hkw, hwj, hw⟩ := (isChungGraham_iff.mp hL).2.2 k j hk1 hkj hk hj
      refine ⟨w, hkw, hwj, ?_⟩
      rwa [ofTuple_append_apply, ite_eq_left_iff.mpr fun h ↦ absurd (hwj.trans hj_lt) h]
    · simp only [hj_lt, ↓reduceIte] at hj
      obtain ⟨_, hj_last, hb0⟩ := hb_last (j - L.length) hj
      have hk_lt : k < L.length := by
        by_contra hk_ge
        simp only [hk_ge, ↓reduceIte] at hk
        obtain ⟨_, hk_last, _⟩ := hb_last (k - L.length) hk
        omega
      refine ⟨L.length, hk_lt, by omega, ?_⟩
      rw [ofTuple_append_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl _), Nat.sub_self]
      exact hb0

/-- Prefix truncation `ε.filter (· < m)` for `1 ≤ m` preserves `IsChungGraham d` when `2 ≤ d`. -/
theorem isChungGraham_filter_lt {d m : ℕ} (hd : 2 ≤ d) (hm : 1 ≤ m) {ε : ℕ →₀ ℕ}
    (hε : IsChungGraham d ε) : IsChungGraham d (ε.filter (· < m)) := by
  have hA2 : 2 ≤ paramA d := two_le_paramA hd
  rw [isChungGraham_iff]
  refine ⟨⟨?_, fun k hk ↦ ?_⟩, fun r hr1 hr hmid ↦ ?_, fun k j hk1 hkj hk hj ↦ ?_⟩
  · rw [Finsupp.filter_apply_pos (· < m) ε hm]
    exact hε.apply_zero_le
  · by_cases hk_lt : k < m
    · rw [Finsupp.filter_apply_pos (· < m) ε hk_lt]
      exact hε.apply_le_paramA hk
    · rw [Finsupp.filter_apply_neg (· < m) ε hk_lt]
      exact Nat.zero_le _
  · have hr_lt : r < m := by
      by_contra hr_ge
      rw [Finsupp.filter_apply_neg (· < m) ε hr_ge] at hr
      omega
    rw [Finsupp.filter_apply_pos (· < m) ε hr_lt] at hr
    have hmid' : ∀ k, 1 ≤ k → k < r → ε k = paramA d - 1 := fun k hk1 hkr ↦ by
      have hk_eq := hmid k hk1 hkr
      rwa [Finsupp.filter_apply_pos (· < m) ε (hkr.trans hr_lt)] at hk_eq
    rw [Finsupp.filter_apply_pos (· < m) ε hm]
    exact (isChungGraham_iff.mp hε).2.1 r hr1 hr hmid'
  · have hj_lt : j < m := by
      by_contra hj_ge
      rw [Finsupp.filter_apply_neg (· < m) ε hj_ge] at hj
      omega
    have hk_lt : k < m := hkj.trans hj_lt
    rw [Finsupp.filter_apply_pos (· < m) ε hk_lt] at hk
    rw [Finsupp.filter_apply_pos (· < m) ε hj_lt] at hj
    obtain ⟨c, hkc, hcj, hc⟩ := (isChungGraham_iff.mp hε).2.2 k j hk1 hkj hk hj
    exact ⟨c, hkc, hcj, by rwa [Finsupp.filter_apply_pos (· < m) ε (hcj.trans hj_lt)]⟩

private theorem replicate_zero_flatten (n : ℕ) :
    (List.replicate n ([0] : List ℕ)).flatten = List.replicate n 0 := by
  induction n <;> simp [List.replicate_succ, *]

private theorem inE_append_of_filter {d : ℕ} (hd : 2 ≤ d) {ε : ℕ →₀ ℕ} {m : ℕ}
    (hm1 : 1 ≤ m) (hcut : InE d (ε.filter (· < m)))
    {b_tail : List ℕ} (htail : IsUpperProperTuple d b_tail)
    (heq : toTuple ε = List.ofFn (fun i : Fin m ↦ ε i) ++ b_tail) :
    InE d ε := by
  let ε' := ε.filter (· < m)
  have hord' : seqOrd ε' ≤ m := seqOrd_filter_lt_le ε hm1
  have hpref : List.ofFn (fun i : Fin m ↦ ε i) =
      toTuple ε' ++ (List.replicate (m - seqOrd ε') [0]).flatten := by
    rw [replicate_zero_flatten]
    apply List.ext_getElem
    · simp [toTuple_length, hord']
    · intro i hi1 _
      have hi_m : i < m := by simpa using hi1
      rw [List.getElem_ofFn]
      by_cases hi_ord : i < seqOrd ε'
      · rw [List.getElem_append_left (by simpa [toTuple_length] using hi_ord), toTuple_getElem]
        exact (Finsupp.filter_apply_pos (· < m) ε hi_m).symm
      · rw [List.getElem_append_right (by simpa [toTuple_length] using hi_ord),
          List.getElem_replicate]
        have hzero : ε' i = 0 := apply_eq_zero_of_seqOrd_le (Nat.le_of_not_lt hi_ord)
        rwa [Finsupp.filter_apply_pos (· < m) ε hi_m] at hzero
  let zeros : List (List ℕ) := List.replicate (m - seqOrd ε') [0]
  have hmem : ∀ {bs : List (List ℕ)}, (∀ b ∈ bs, IsUpperProperTuple d b) →
      ∀ b ∈ bs ++ zeros ++ [b_tail], IsUpperProperTuple d b := by
    intro bs hbs b hb
    rcases List.mem_append.mp hb with hb1 | hb2
    · rcases List.mem_append.mp hb1 with hb11 | hb12
      · exact hbs b hb11
      · rw [(List.mem_replicate.mp hb12).2]
        exact isUpperProperTuple_zero_singleton hd
    · rw [List.mem_singleton.mp hb2]
      exact htail
  rw [inE_iff_toTuple hd] at hcut ⊢
  rcases hcut with h0 | ⟨r, hr, bs, hbs, hcut_eq⟩
  · rw [inE0_iff_toTuple hd] at h0
    rcases h0 with ⟨b₀, bs, hb₀, hbs, hcut_eq⟩
    refine Or.inl ((inE0_iff_toTuple hd).mpr ⟨b₀, bs ++ zeros ++ [b_tail], hb₀, hmem hbs, ?_⟩)
    have hcut_eq' : b₀ ++ bs.flatten = toTuple ε' := by
      simpa [List.flatten_cons] using hcut_eq
    simp only [List.flatten_cons, List.flatten_append, List.flatten_nil, List.append_nil,
      ← List.append_assoc]
    rw [hcut_eq', ← hpref, heq]
  · refine Or.inr ⟨r, hr, bs ++ zeros ++ [b_tail], hmem hbs, ?_⟩
    simp only [List.flatten_append, List.flatten_singleton, ← List.append_assoc]
    rw [hcut_eq, ← hpref, heq]

private theorem toTuple_eq_ofFn_append {ε : ℕ →₀ ℕ} {k : ℕ}
    {b : List ℕ} (hlen : k + b.length = seqOrd ε)
    (hb : ∀ i (hi : i < b.length), b[i] = ε (k + i)) :
    toTuple ε = List.ofFn (fun i : Fin k ↦ ε i) ++ b := by
  apply List.ext_getElem
  · simp [toTuple_length, hlen]
  · intro i hi1 _
    have hi_ord : i < seqOrd ε := by simpa [toTuple_length] using hi1
    rw [toTuple_getElem]
    by_cases hik : i < k
    · rw [List.getElem_append_left (by simp [hik]), List.getElem_ofFn]
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_ofFn]
      rw [hb (i - k) (by omega), show k + (i - k) = i by omega]

private theorem isChungGraham_to_inE_of_le {d : ℕ} (hd : 2 ≤ d) :
    ∀ n : ℕ, ∀ ε : ℕ →₀ ℕ, seqOrd ε ≤ n → IsChungGraham d ε → InE d ε := by
  have hA2 : 2 ≤ paramA d := two_le_paramA hd
  have hB2 : 2 ≤ paramB d := two_le_paramB hd
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro ε hord hε
    have hn1 : 1 ≤ seqOrd ε := one_le_seqOrd ε
    rcases lt_or_eq_of_le hord with hlt | rfl
    · exact ih (seqOrd ε) hlt ε le_rfl hε
    · rcases eq_or_lt_of_le hn1 with hord1 | hm2
      · have hzero : ∀ k, 1 ≤ k → ε k = 0 := seqOrd_eq_one_iff.mp hord1.symm
        rcases lt_or_eq_of_le hε.apply_zero_le with h0lt | h0eq
        · refine InE0.inE (inE0_iff.mpr
            ⟨[ε 0], [], ?_, fun _ h ↦ (List.not_mem_nil h).elim, ?_⟩)
          · exact (isLowerProperTuple_iff hd).mpr (Or.inl ⟨ε 0, h0lt, rfl⟩)
          · ext k
            cases k with
            | zero => simp [ofTuple_singleton]
            | succ k => simp [ofTuple_singleton, hzero (k + 1) (by omega)]
        · refine inE_iff.mpr (Or.inr ⟨1, le_rfl, [], fun _ h ↦ (List.not_mem_nil h).elim, ?_⟩)
          ext k
          cases k with
          | zero => simp [ofTuple_toTuple, maximalSeq_apply_zero_one, h0eq]
          | succ k =>
            simp [ofTuple_toTuple, hzero (k + 1) (by omega),
              maximalSeq_apply_of_le (by omega : 1 ≤ k + 1)]
      · set m := seqOrd ε
        have hm_last_le : ε (m - 1) ≤ paramA d := hε.apply_le_paramA (by omega)
        rcases lt_or_eq_of_le hm_last_le with hm_last_lt | hm_last_eq
        · have hcut_inE : InE d (ε.filter (· < m - 1)) := ih (m - 1) (by omega) _
            (seqOrd_filter_lt_le ε (by omega)) (isChungGraham_filter_lt hd (by omega) hε)
          have htail : IsUpperProperTuple d [ε (m - 1)] :=
            (isUpperProperTuple_iff hd).mpr (Or.inl ⟨ε (m - 1), hm_last_lt, rfl⟩)
          refine inE_append_of_filter hd (by omega) hcut_inE htail ?_
          refine toTuple_eq_ofFn_append (by simp; omega) fun i hi ↦ ?_
          have hi0 : i = 0 := by
            simp at hi
            omega
          subst hi0
          simp
        · let S : Finset ℕ := (Finset.Icc 1 (m - 1)).filter
            (fun l ↦ ∀ k, l ≤ k → k < m - 1 → ε k = paramA d - 1)
          have hS_mem : m - 1 ∈ S := by
            rw [Finset.mem_filter, Finset.mem_Icc]
            exact ⟨⟨by omega, le_rfl⟩, fun k hkl hkm ↦ by omega⟩
          let ℓ := S.min' ⟨m - 1, hS_mem⟩
          have hℓ_mem := Finset.min'_mem S ⟨m - 1, hS_mem⟩
          rw [Finset.mem_filter, Finset.mem_Icc] at hℓ_mem
          obtain ⟨⟨hℓ1, hℓ_le⟩, hℓ_mid⟩ := hℓ_mem
          rcases eq_or_lt_of_le hℓ1 with hℓ_eq1 | hℓ_ge2
          · have hmid_all : ∀ k, 1 ≤ k → k < m - 1 → ε k = paramA d - 1 := fun k hk1 hkm ↦
              hℓ_mid k (hℓ_eq1 ▸ hk1) hkm
            have h0lt : ε 0 < paramB d :=
              (isChungGraham_iff.mp hε).2.1 (m - 1) (by omega) hm_last_eq hmid_all
            rcases lt_or_eq_of_le (by omega : ε 0 ≤ paramB d - 1) with h0lt' | h0eq'
            · refine InE0.inE (inE0_iff.mpr
                ⟨ε 0 :: (List.replicate (m - 2) (paramA d - 1) ++ [paramA d]), [], ?_,
                  fun _ h ↦ (List.not_mem_nil h).elim, ?_⟩)
              · exact (isLowerProperTuple_iff hd).mpr (Or.inr ⟨m - 2, ε 0, h0lt', rfl⟩)
              · ext k
                simp only [List.flatten_cons, List.flatten_nil, List.append_nil,
                  ofTuple_longBlock_apply]
                rcases Nat.eq_zero_or_pos k with rfl | hk_pos
                · simp
                · rcases lt_trichotomy k (m - 1) with hk_lt | rfl | hk_gt
                  · simp [show k ≠ 0 by omega, show k < m - 2 + 1 by omega,
                      hmid_all k hk_pos hk_lt]
                  · rw [show m - 2 + 1 = m - 1 by omega]
                    simp [show m - 1 ≠ 0 by omega, hm_last_eq]
                  · simp [show k ≠ 0 by omega, show ¬ k < m - 2 + 1 by omega,
                      show k ≠ m - 2 + 1 by omega,
                      apply_eq_zero_of_seqOrd_le (by omega : m ≤ k)]
            · refine inE_iff.mpr (Or.inr ⟨m, by omega, [], fun _ h ↦ (List.not_mem_nil h).elim, ?_⟩)
              ext k
              simp only [List.flatten_nil, List.append_nil, ofTuple_toTuple]
              rcases Nat.eq_zero_or_pos k with rfl | hk_pos
              · rw [maximalSeq_apply_zero_of_two_le (by omega), h0eq']
              · rcases lt_trichotomy k (m - 1) with hk_lt | rfl | hk_gt
                · rw [maximalSeq_apply_of_one_le_lt hk_pos hk_lt, hmid_all k hk_pos hk_lt]
                · rw [maximalSeq_apply_pred_of_two_le (by omega), hm_last_eq]
                · rw [maximalSeq_apply_of_le (by omega : m ≤ k),
                    apply_eq_zero_of_seqOrd_le (by omega : m ≤ k)]
          · have hℓ_pred_not : ¬ (ℓ - 1 ∈ S) := fun hm ↦
              absurd (Finset.min'_le S (ℓ - 1) hm) (by omega)
            have hℓ_pred_ne : ε (ℓ - 1) ≠ paramA d - 1 := by
              intro heq
              apply hℓ_pred_not
              rw [Finset.mem_filter, Finset.mem_Icc]
              refine ⟨⟨by omega, by omega⟩, fun k hkl hkm ↦ ?_⟩
              rcases eq_or_lt_of_le hkl with rfl | hkl'
              · exact heq
              · exact hℓ_mid k (by omega) hkm
            have hℓ_pred_le : ε (ℓ - 1) ≤ paramA d := hε.apply_le_paramA (by omega)
            have hℓ_pred_neA : ε (ℓ - 1) ≠ paramA d := by
              intro heq
              obtain ⟨c, hc1, hc2, hc_le⟩ :=
                (isChungGraham_iff.mp hε).2.2 (ℓ - 1) (m - 1) (by omega) (by omega) heq hm_last_eq
              have := hℓ_mid c (by omega) hc2
              omega
            have hcut_inE : InE d (ε.filter (· < ℓ - 1)) := ih (ℓ - 1) (by omega) _
              (seqOrd_filter_lt_le ε (by omega)) (isChungGraham_filter_lt hd (by omega) hε)
            have htail : IsUpperProperTuple d
                (ε (ℓ - 1) :: (List.replicate (m - 1 - ℓ) (paramA d - 1) ++ [paramA d])) :=
              (isUpperProperTuple_iff hd).mpr (Or.inr ⟨m - 1 - ℓ, ε (ℓ - 1), by omega, rfl⟩)
            refine inE_append_of_filter hd (by omega) hcut_inE htail ?_
            refine toTuple_eq_ofFn_append (by simp; omega) fun i hi ↦ ?_
            simp at hi
            cases i with
            | zero => simp
            | succ i' =>
              rw [List.getElem_cons_succ]
              by_cases hi_mid : i' < m - 1 - ℓ
              · rw [List.getElem_append_left (by simp [hi_mid]), List.getElem_replicate]
                exact (hℓ_mid (ℓ - 1 + (i' + 1)) (by omega) (by omega)).symm
              · rw [List.getElem_append_right (by simp; omega)]
                have hz : i' - (m - 1 - ℓ) = 0 := by omega
                simp [hz, hm_last_eq, show ℓ - 1 + (i' + 1) = m - 1 by omega]

/-- For positive even `d`, a coefficient sequence belongs to `InE d` if and only if it
satisfies `IsChungGraham d`. -/
theorem inE_iff_isChungGraham {d : ℕ} (hd_pos : 0 < d) (hd_even : Even d) (ε : ℕ →₀ ℕ) :
    InE d ε ↔ IsChungGraham d ε := by
  have hd : 2 ≤ d := two_le_of_pos_of_even hd_pos hd_even
  constructor
  · intro hε
    rw [inE_iff_toTuple hd] at hε
    have hdecomp : ∃ b₀ : List ℕ, ∃ bs : List (List ℕ),
        (IsLowerProperTuple d b₀ ∨ ∃ n ≥ 1, b₀ = toTuple (maximalSeq d n)) ∧
        (∀ b ∈ bs, IsUpperProperTuple d b) ∧ (b₀ :: bs).flatten = toTuple ε := by
      rcases hε with h0 | ⟨n, hn, bs, hbs, heq⟩
      · rw [inE0_iff_toTuple hd] at h0
        rcases h0 with ⟨b₀, bs, hb₀, hbs, heq⟩
        exact ⟨b₀, bs, Or.inl hb₀, hbs, heq⟩
      · exact ⟨toTuple (maximalSeq d n), bs, Or.inr ⟨n, hn, rfl⟩, hbs, heq⟩
    rcases hdecomp with ⟨b₀, bs, hb₀, hbs, hflat⟩
    rw [← ofTuple_toTuple ε, ← hflat]
    clear hflat
    induction bs using List.reverseRecOn with
    | nil =>
      simpa only [List.flatten_cons, List.flatten_nil, List.append_nil] using
        isChungGraham_of_initialBlock hd_pos hd_even hb₀
    | append_singleton bs₁ b ih =>
      have hbs₁ : ∀ x ∈ bs₁, IsUpperProperTuple d x := fun x hx ↦ hbs x (List.mem_append_left _ hx)
      have hb := hbs b (List.mem_append_right _ List.mem_cons_self)
      have hne : (b₀ :: bs₁).flatten ≠ [] := by
        intro hnil
        have hb₀_nil := (List.append_eq_nil_iff.mp hnil).1
        rcases hb₀ with hlow | ⟨n, _, hmax⟩
        · exact (lowerProper_ne_and_last hd hlow).1 hb₀_nil
        · exact toTuple_ne_nil _ (hmax ▸ hb₀_nil)
      have hflat_eq : (b₀ :: (bs₁ ++ [b])).flatten = (b₀ :: bs₁).flatten ++ b := by
        simp [List.flatten_cons, List.flatten_append]
      rw [hflat_eq]
      exact isChungGraham_append_upper hd hne (ih hbs₁) hb
  · intro hε
    exact isChungGraham_to_inE_of_le hd (seqOrd ε) ε le_rfl hε

private theorem exists_lt_paramA_sub_one_before_paramA_in_upper {d : ℕ} (hd : 2 ≤ d) :
    ∀ {bs : List (List ℕ)}, (∀ b ∈ bs, IsUpperProperTuple d b) →
      ∀ {i : ℕ}, i < bs.flatten.length → ofTuple bs.flatten i = paramA d →
        ∃ j < i, ofTuple bs.flatten j < paramA d - 1 := by
  have hA2 : 2 ≤ paramA d := two_le_paramA hd
  intro bs hbs
  induction bs with
  | nil =>
    intro i hi _
    simp at hi
  | cons b bs' ih =>
    intro i hi_len hi_eq
    have hb := hbs b List.mem_cons_self
    have hbs' : ∀ x ∈ bs', IsUpperProperTuple d x := fun x hx ↦ hbs x (List.mem_cons_of_mem b hx)
    rw [List.flatten_cons, ofTuple_append_apply] at hi_eq
    by_cases hi_b : i < b.length
    · simp only [hi_b, ↓reduceIte] at hi_eq
      rw [isUpperProperTuple_iff hd] at hb
      rcases hb with ⟨c, hc, rfl⟩ | ⟨m, c, hc, rfl⟩
      · simp [ofTuple_singleton, Finsupp.single_apply] at hi_eq
        split_ifs at hi_eq <;> omega
      · rw [ofTuple_longBlock_apply] at hi_eq
        have hi_last : i = m + 1 := by split_ifs at hi_eq <;> omega
        refine ⟨0, by omega, ?_⟩
        rw [List.flatten_cons, ofTuple_append_apply,
          ite_eq_left_iff.mpr (fun h ↦ absurd (by simp : 0 < _) h), ofTuple_longBlock_apply]
        simp [hc]
    · simp only [hi_b, ↓reduceIte] at hi_eq
      have hi_len' : i - b.length < bs'.flatten.length := by
        simp only [List.flatten_cons, List.length_append] at hi_len
        omega
      obtain ⟨j', hj'_lt, hj'_val⟩ := ih hbs' hi_len' hi_eq
      refine ⟨b.length + j', by omega, ?_⟩
      rw [List.flatten_cons, ofTuple_append_apply,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
        show b.length + j' - b.length = j' by omega]
      exact hj'_val

/-- Carry-over characterization of `InE0 d`: for positive even `d`, `ε ∈ InE0 d` if and only
if `ε` satisfies `IsChungGraham d` and does not agree on `[0, n)` with any `maximalSeq d n`. -/
theorem inE0_iff_isChungGraham_and_not_startsWithMaximal {d : ℕ} (hd_pos : 0 < d)
    (hd_even : Even d) {ε : ℕ →₀ ℕ} :
    InE0 d ε ↔ IsChungGraham d ε ∧ ∀ n, ¬ StartsWithMaximal d n ε := by
  have hd : 2 ≤ d := two_le_of_pos_of_even hd_pos hd_even
  have hA2 : 2 ≤ paramA d := two_le_paramA hd
  have hB2 : 2 ≤ paramB d := two_le_paramB hd
  constructor
  · intro h0
    refine ⟨(inE_iff_isChungGraham hd_pos hd_even ε).mp h0.inE, fun n hstart ↦ ?_⟩
    rw [inE0_iff] at h0
    rw [startsWithMaximal_iff] at hstart
    rcases h0 with ⟨b₀, bs, hb₀, hbs, heq⟩
    rw [isLowerProperTuple_iff hd] at hb₀
    rcases eq_or_lt_of_le hstart.1 with rfl | hn2
    · have h0_eq : ε 0 = paramB d := by
        rw [hstart.2 0 (by omega), maximalSeq_apply_zero_one]
      rw [heq, List.flatten_cons, ofTuple_append_apply] at h0_eq
      rcases hb₀ with ⟨c, hc, rfl⟩ | ⟨m, c, hc, rfl⟩ <;> [simp at h0_eq; simp at h0_eq] <;> omega
    · have h0_eq : ε 0 = paramB d - 1 := by
        rw [hstart.2 0 (by omega), maximalSeq_apply_zero_of_two_le hn2]
      have hpred_eq : ε (n - 1) = paramA d := by
        rw [hstart.2 (n - 1) (by omega), maximalSeq_apply_pred_of_two_le hn2]
      rcases hb₀ with ⟨c, hc, rfl⟩ | ⟨m, c, hc, rfl⟩
      · rw [heq, List.flatten_cons, ofTuple_append_apply,
          ite_eq_right_iff.mpr (by simp; omega), List.length_singleton] at hpred_eq
        have hi_len : n - 2 < bs.flatten.length := by
          by_contra hnot
          have hn2_ge : bs.flatten.length ≤ n - 1 - 1 := Nat.le_of_not_lt (by omega)
          rw [ofTuple_apply, dite_eq_right_iff.mpr (by omega)] at hpred_eq
          omega
        obtain ⟨j, hj_lt, hj_val⟩ := exists_lt_paramA_sub_one_before_paramA_in_upper hd hbs hi_len
          (by simpa [show n - 1 - 1 = n - 2 by omega] using hpred_eq)
        have hj_mid : ε (1 + j) = paramA d - 1 := by
          rw [hstart.2 (1 + j) (by omega), maximalSeq_apply_of_one_le_lt (by omega) (by omega)]
        rw [heq, List.flatten_cons, ofTuple_append_apply, ite_eq_right_iff.mpr (by simp),
          List.length_singleton, show 1 + j - 1 = j by omega] at hj_mid
        omega
      · rw [heq, List.flatten_cons, ofTuple_append_apply,
          ite_eq_left_iff.mpr (by simp), ofTuple_longBlock_apply] at h0_eq
        simp only [↓reduceIte] at h0_eq
        omega
  · rintro ⟨hε, hnot⟩
    rcases (inE_iff_toTuple hd).mp ((inE_iff_isChungGraham hd_pos hd_even ε).mpr hε) with
      h0 | ⟨n, hn1, bs, hbs, hflat⟩
    · exact h0
    · exfalso
      apply hnot n
      rw [startsWithMaximal_iff]
      refine ⟨hn1, fun k hk ↦ ?_⟩
      have hk_max : k < (toTuple (maximalSeq d n)).length := by
        rwa [toTuple_length, seqOrd_maximalSeq hd hn1]
      have hk_eps : k < (toTuple (maximalSeq d n) ++ bs.flatten).length := by
        rw [List.length_append]
        omega
      have heq : (toTuple ε)[k]'(by rw [← hflat]; exact hk_eps) =
          (toTuple (maximalSeq d n))[k] := by
        simpa only [← hflat] using List.getElem_append_left hk_max
      simpa only [toTuple_getElem] using heq

/-- If `ε` satisfies `IsChungGraham d` for positive even `d` and does not belong to `InE0 d`,
then `ε` agrees on `[0, n)` with `maximalSeq d n` for some `n ≥ 1`. -/
theorem exists_startsWithMaximal_of_isChungGraham_not_inE0 {d : ℕ} (hd_pos : 0 < d)
    (hd_even : Even d) {ε : ℕ →₀ ℕ} (hε : IsChungGraham d ε) (hnot : ¬ InE0 d ε) :
    ∃ n, StartsWithMaximal d n ε := by
  by_contra hnone
  push Not at hnone
  exact hnot ((inE0_iff_isChungGraham_and_not_startsWithMaximal hd_pos hd_even).mpr ⟨hε, hnone⟩)

/-! ### Concrete examples and prose discrepancy witnesses -/

/-- Positive witness at `d = 4`: `(5, 5, 6, 0, 5, 6, 0, 2, 5) ∈ InE0 4`. -/
theorem example_inE0_four_valid : InE0 4 (ofTuple [5, 5, 6, 0, 5, 6, 0, 2, 5]) := by
  have hA4 : paramA 4 = 6 := paramA_four
  have hB4 : paramB 4 = 7 := paramB_four
  rw [inE0_iff]
  refine ⟨[5, 5, 6], [[0, 5, 6], [0], [2], [5]], ?_, ?_, by simp⟩
  · exact (isLowerProperTuple_iff (by decide : 2 ≤ 4)).mpr
      (Or.inr ⟨1, 5, by rw [hB4]; decide, by rw [hA4]; simp⟩)
  · intro b hb
    rw [isUpperProperTuple_iff (by decide : 2 ≤ 4)]
    rcases List.mem_cons.mp hb with rfl | hb1
    · exact Or.inr ⟨1, 0, by rw [hA4]; decide, by rw [hA4]; simp⟩
    · rcases List.mem_cons.mp hb1 with rfl | hb2
      · exact Or.inl ⟨0, by rw [hA4]; decide, rfl⟩
      · rcases List.mem_cons.mp hb2 with rfl | hb3
        · exact Or.inl ⟨2, by rw [hA4]; decide, rfl⟩
        · rw [List.mem_singleton.mp hb3]
          exact Or.inl ⟨5, by rw [hA4]; decide, rfl⟩

/-- Negative witness at `d = 4`: `(6, 4, 5, 6, 5, 5, 6) ∉ InE0 4`. -/
theorem example_not_inE0_four_invalid : ¬ InE0 4 (ofTuple [6, 4, 5, 6, 5, 5, 6]) := by
  intro h0
  have hcg := (inE_iff_isChungGraham (by decide) ⟨2, rfl⟩ _).mp h0.inE
  rw [isChungGraham_iff, paramA_four] at hcg
  obtain ⟨c, hc3, hc6, hc_le⟩ := hcg.2.2 3 6 (by decide) (by decide) (by simp) (by simp)
  interval_cases c <;> simp at hc_le

/-- Discrepancy witness for strict parameter inequality at `d = 2`: `paramA 2 = paramB 2`
(so `¬ paramA 2 < paramB 2`), and `maximalSeq 2 3` belongs to `InE 2` and `IsChungGraham 2`,
yet `[1, 1, 2]` is not a lower proper tuple and `maximalSeq 2 3` is not a lower proper block. -/
theorem erratum_line619_paramA_eq_paramB_two :
    paramA 2 = paramB 2 ∧ ¬ paramA 2 < paramB 2 ∧
      InE 2 (maximalSeq 2 3) ∧ IsChungGraham 2 (maximalSeq 2 3) ∧
      ofTuple [1, 1, 2] = maximalSeq 2 3 ∧
      ¬ IsLowerProperTuple 2 [1, 1, 2] ∧ ¬ IsLowerProperBlock 2 (maximalSeq 2 3) := by
  have hA2 : paramA 2 = 2 := paramA_two
  have hB2 : paramB 2 = 2 := paramB_two
  have hcg := isChungGraham_maximalSeq (by decide) ⟨1, rfl⟩ (by decide : 1 ≤ 3)
  have hE := (inE_iff_isChungGraham (by decide) ⟨1, rfl⟩ _).mpr hcg
  have hof : ofTuple [1, 1, 2] = maximalSeq 2 3 := by
    ext k
    rcases lt_or_ge k 3 with hk | hk
    · interval_cases k
      · simp [maximalSeq_apply_zero_of_two_le (by decide : 2 ≤ 3), hB2]
      · simp [maximalSeq_apply_of_one_le_lt (by decide : 1 ≤ 1) (by decide : 1 < 3 - 1), hA2]
      · have h2 : maximalSeq 2 3 2 = paramA 2 := by
          rw [show (2 : ℕ) = 3 - 1 by rfl, maximalSeq_apply_pred_of_two_le (by decide : 2 ≤ 3)]
        rw [ofTuple_apply]
        simp [h2, hA2]
    · simp [ofTuple_apply, show ¬ k < 3 by omega, maximalSeq_apply_of_le hk]
  have hnot_tup : ¬ IsLowerProperTuple 2 [1, 1, 2] := by
    intro hlow
    rw [isLowerProperTuple_iff le_rfl, hB2] at hlow
    rcases hlow with ⟨c, _, heq⟩ | ⟨m, c, hc, heq⟩
    · simp at heq
    · have h0 := congrArg List.head? heq
      simp at h0
      omega
  have hnot_blk : ¬ IsLowerProperBlock 2 (maximalSeq 2 3) := by
    intro hblk
    rcases isLowerProperBlock_iff.mp hblk with ⟨b, hb, heq⟩
    have hb_eq : b = [1, 1, 2] := by
      rw [← toTuple_ofTuple_eq hb.seqOrd_ofTuple, heq, ← hof,
        toTuple_ofTuple_eq (seqOrd_ofTuple_eq_of_getLast_ne_zero (by simp) (by simp))]
    exact hnot_tup (hb_eq ▸ hb)
  refine ⟨by rw [hA2, hB2], by rw [hA2, hB2]; omega, hE, hcg, hof, hnot_tup, hnot_blk⟩

/-- Discrepancy witness for the order-`1` lower proper tuple upper bound: order-`1` lower proper
tuples can have entry `B - 1 > B - 2`, witnessed by `[6]` for `d = 4` (`paramB 4 = 7`) and `[1]`
for `d = 2` (`paramB 2 = 2`). -/
theorem erratum_line621_lowerProperOrderOne_gt_paramB_sub_two :
    (IsLowerProperTuple 4 [6] ∧ paramB 4 - 2 < 6) ∧
      (IsLowerProperTuple 2 [1] ∧ paramB 2 - 2 < 1) := by
  have hB4 : paramB 4 = 7 := paramB_four
  have hB2 : paramB 2 = 2 := paramB_two
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact (isLowerProperTuple_iff (by decide : 2 ≤ 4)).mpr (Or.inl ⟨6, by rw [hB4]; decide, rfl⟩)
  · rw [hB4]; decide
  · exact (isLowerProperTuple_iff le_rfl).mpr (Or.inl ⟨1, by rw [hB2]; decide, rfl⟩)
  · rw [hB2]; decide

/-- Restricting order-`1` lower proper tuples to first entry `≤ paramB d - 2` excludes
`Finsupp.single 0 (paramB d - 1)` from the resulting block class while it satisfies
`IsChungGraham d`, breaking the equality with `InE d` for every positive even `d`. -/
theorem erratum_line621_restricted_breaks_prop56 {d : ℕ} (hd_pos : 0 < d) (hd_even : Even d) :
    let ε := Finsupp.single 0 (paramB d - 1)
    IsChungGraham d ε ∧
      (¬ ∃ b₀ : List ℕ, ∃ bs : List (List ℕ),
        IsLowerProperTuple d b₀ ∧ (∀ h : b₀ ≠ [], b₀.head h ≤ paramB d - 2) ∧
        (∀ b ∈ bs, IsUpperProperTuple d b) ∧ ε = ofTuple (b₀ :: bs).flatten) ∧
      (¬ ∃ n ≥ 1, ∃ bs : List (List ℕ),
        (∀ b ∈ bs, IsUpperProperTuple d b) ∧
        ε = ofTuple (toTuple (maximalSeq d n) ++ bs.flatten)) := by
  have hd : 2 ≤ d := two_le_of_pos_of_even hd_pos hd_even
  have hA2 : 2 ≤ paramA d := two_le_paramA hd
  have hB2 : 2 ≤ paramB d := two_le_paramB hd
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [isChungGraham_iff]
    refine ⟨⟨?_, fun k hk ↦ ?_⟩, fun m hm1 hm _ ↦ ?_, fun k _ hk1 _ hk _ ↦ ?_⟩
    · simp only [Finsupp.single_eq_same]
      omega
    · rw [Finsupp.single_eq_of_ne (by omega)]
      exact Nat.zero_le _
    · rw [Finsupp.single_eq_of_ne (by omega)] at hm
      omega
    · rw [Finsupp.single_eq_of_ne (by omega)] at hk
      omega
  · rintro ⟨b₀, bs, hb₀, hhead, _, heq⟩
    have hne : b₀ ≠ [] := (lowerProper_ne_and_last hd hb₀).1
    have h0 := congrArg (fun f : ℕ →₀ ℕ ↦ f 0) heq
    have hlen : 0 < (b₀ :: bs).flatten.length := by
      rw [List.flatten_cons, List.length_append]
      have hpos := List.length_pos_iff.mpr hne
      omega
    rw [Finsupp.single_eq_same, ofTuple_apply] at h0
    simp only [hlen, ↓reduceDIte] at h0
    have hget : (b₀ :: bs).flatten[0]'hlen = b₀.head hne := by
      cases b₀ with
      | nil => exact (hne rfl).elim
      | cons x xs => simp
    have hle := hhead hne
    omega
  · rintro ⟨n, hn1, bs, _, heq⟩
    rcases eq_or_lt_of_le hn1 with rfl | hn2
    · have h0 := congrArg (fun f : ℕ →₀ ℕ ↦ f 0) heq
      have hlen : 0 < (toTuple (maximalSeq d 1) ++ bs.flatten).length := by
        rw [List.length_append, toTuple_length, seqOrd_maximalSeq hd le_rfl]
        omega
      rw [Finsupp.single_eq_same, ofTuple_apply] at h0
      simp only [hlen, ↓reduceDIte] at h0
      have hfst : ((toTuple (maximalSeq d 1) ++ bs.flatten)[0]'hlen) =
          (toTuple (maximalSeq d 1))[0]'(by
            rw [toTuple_length, seqOrd_maximalSeq hd le_rfl]
            omega) :=
        List.getElem_append_left (by rw [toTuple_length, seqOrd_maximalSeq hd le_rfl]; omega)
      rw [hfst, toTuple_getElem, maximalSeq_apply_zero_one] at h0
      omega
    · have hk := congrArg (fun f : ℕ →₀ ℕ ↦ f (n - 1)) heq
      have hmax_len : n - 1 < (toTuple (maximalSeq d n)).length := by
        rw [toTuple_length, seqOrd_maximalSeq hd hn1]
        omega
      have hlen : n - 1 < (toTuple (maximalSeq d n) ++ bs.flatten).length := by
        rw [List.length_append]
        omega
      rw [Finsupp.single_eq_of_ne (by omega), ofTuple_apply] at hk
      simp only [hlen, ↓reduceDIte] at hk
      rw [List.getElem_append_left hmax_len, toTuple_getElem,
        maximalSeq_apply_pred_of_two_le hn2] at hk
      omega

end Papers.arxiv_2504_00314

end
