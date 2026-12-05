module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian M. Musson, "Catalan numbers and a
   conjecture on the maximum composition length of a Kac module", arXiv:2509.10868,
   https://arxiv.org/abs/2509.10868. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_10868.WeightCapDiagrams
public import Papers.arxiv_2509_10868.BoundedCaps
public import Papers.arxiv_2509_10868.TallyAndMoves
public import Papers.arxiv_2509_10868.CatalanRecursion
public import Papers.arxiv_2509_10868.LocalExtrema
public import Papers.arxiv_2509_10868.CatalanBound

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Main Results, Kostant Lower Bound, and Worked Enumeration

This module completes the main combinatorial theorems and concluding remarks/examples of
Ian M. Musson, *Catalan numbers and a conjecture on the maximum composition length of a Kac
module* (`arXiv:2509.10868`, `FinalCat.tex`):

* The Catalan upper bound and equality characterization (`Theorem 1.3`):
  `|♭ f| ≤ C_{#f + 1}`, with equality if and only if `f` is shift-equivalent to the standard
  alternating weight `p = (2, 4, ..., 2r)`.
* The Kostant lower bound and strict inequality for weights with more than one local minimum
  (`Remark 2.14`): `|♭ f| ≥ #f + 1`, with strict inequality whenever `T_f` has more than one
  local minimum, and equality if and only if `f` is shift-equivalent to `q = (1, 2, ..., r)`.
* Complete worked enumeration of `♭ (2, 3, 5, 7)` (`Example 2.15`), including its 19 matching
  weights partitioned across `♭_{1/2}`, `♭_1`, `♭_2`, and `♭_4`, and verification of the
  membership/non-membership of `0235`, `0234`, and `0134`.

## Source correspondence

* `Theorem 1.3` (`\label{T 1}`, `FinalCat.tex:379-380`, proof `FinalCat.tex:693-701`):
  `card_matchingSet_eq_catalan_iff`, `card_matchingSet_le_catalan_and_eq_iff`.
* `Lemma 2.4` bound (`\label{Lemma 1}`, `FinalCat.tex:539`): `card_matchingSetHalf_le_catalan`.
* `Remark 2.14` (`FinalCat.tex:702-706`): `potentialMoves_nonempty`,
  `card_matchingSet_kostantWeight`, `atypicality_add_one_le_card_matchingSet`,
  `atypicality_add_one_lt_card_matchingSet_of_one_lt_card_localMin`,
  `card_matchingSet_eq_atypicality_add_one_iff`.
* `Example 2.15` (`FinalCat.tex:707-724`): `example215Weight`, `example215_potentialMoves`,
  `example215_matchingSetHalf_supp_eq`, `example215_matchingSetAt_one_supp_eq`,
  `example215_matchingSetAt_two_supp_eq`, `example215_matchingSetAt_four_supp_eq`,
  `example215_matchingSet_supp_eq`, `example215_matchingSet_card`, `example215_not_mem_0235`,
  `example215_not_mem_0234`, `example215_mem_0134_via_legalMove`.

## Formalization Notes

See `Papers/arxiv_2509_10868/Errata.lean` and `README.md#formalization-notes` for the
five verified source discrepancies, including `Example 2.15` (`FinalCat.tex:709, 715, 717, 721`),
where `0134` is obtained via the legal move `1347 → 0134` (`M^7_0`) rather than `0137 → 0134`
(`M^7_4`).
-/

public section

namespace Papers.arxiv_2509_10868

open Finset

/-! ### Main Catalan bound and equality characterization (`Theorem 1.3`) -/

private theorem catalan_pos (n : ℕ) : 0 < catalan n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [catalan_succ]
      exact Finset.sum_pos' (fun _ _ => Nat.zero_le _)
        ⟨⟨0, Nat.succ_pos n⟩, Finset.mem_univ _,
          Nat.mul_pos (ih 0 (Nat.succ_pos n)) (ih n (Nat.lt_succ_self n))⟩

private theorem catalan_succ_split_main (n : ℕ) :
    catalan (n + 2) =
      catalan (n + 1) + ∑ i ∈ Finset.Icc 1 (n + 1), catalan (n + 2 - i) * catalan (i - 1) := by
  have hc := catalan_succ_one_indexed (n + 1)
  have hins : Finset.Icc 1 (n + 2) = insert (n + 2) (Finset.Icc 1 (n + 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : n + 2 ∉ Finset.Icc 1 (n + 1) := by simp [Finset.mem_Icc]
  rw [hc, hins, Finset.sum_insert hnot]
  simp only [Nat.sub_self, catalan_zero, one_mul]
  congr 1

/-- Inductive upper bound `|♭_{1/2} f| ≤ C_r` from `Lemma 2.4`. -/
theorem card_matchingSetHalf_le_catalan (f : WeightFn) (hr : 0 < f.atypicality) :
    (matchingSetHalf f hr).card ≤ catalan f.atypicality := by
  rw [card_matchingSetHalf_eq f hr]
  have h := card_matchingSet_le_catalan (barWeight f hr)
  have heq : (barWeight f hr).atypicality + 1 = f.atypicality := by
    rw [atypicality_barWeight f hr, Nat.sub_add_cancel hr]
  exact heq ▸ h

/-- Equality characterization in `Theorem 1.3`: `|♭ f| = C_{#f + 1}` holds if and only if `f`
is shift-equivalent to the standard alternating weight `p = (2, 4, ..., 2r)`. -/
theorem card_matchingSet_eq_catalan_iff (f : WeightFn) :
    (matchingSet f).card = catalan (f.atypicality + 1) ↔
      WeightFn.ShiftEq f (WeightFn.standardWeight f.atypicality) := by
  constructor
  · intro heq
    by_cases hr : 0 < f.atypicality
    · obtain ⟨n, hn⟩ : ∃ n : ℕ, f.atypicality = n + 1 := ⟨f.atypicality - 1, by omega⟩
      have hrec := card_matchingSet_recursion f hr
      have hbar_le : (matchingSet (barWeight f hr)).card ≤ catalan (n + 1) := by
        have h := card_matchingSet_le_catalan (barWeight f hr)
        have h1 : (barWeight f hr).atypicality + 1 = n + 1 := by
          rw [atypicality_barWeight f hr, hn]; omega
        exact h1 ▸ h
      have hsub : potentialMoves f hr ⊆ Finset.Icc 1 (n + 1) := by
        rw [potentialMoves_def, hn]; exact Finset.filter_subset _ _
      have hterm : ∀ i ∈ potentialMoves f hr,
          (matchingSet (leftSplitWeight f (f.maxCross hr + 1 - 2 * (i : ℤ)))).card *
          (matchingSetStrictlyBounded
            (rightSplitWeight f (f.maxCross hr + 1 - 2 * (i : ℤ)) (f.maxCross hr))
            (f.maxCross hr + 1 - 2 * (i : ℤ)) (f.maxCross hr)).card ≤
          catalan (n + 2 - i) * catalan (i - 1) := by
        intro i hi
        have hL := card_matchingSet_leftSplit_le f hr hi
        rw [hn] at hL
        exact Nat.mul_le_mul hL (card_matchingSetStrictlyBounded_rightSplit_le f hr hi)
      have hsum_le :
          (∑ i ∈ potentialMoves f hr,
            (matchingSet (leftSplitWeight f (f.maxCross hr + 1 - 2 * (i : ℤ)))).card *
            (matchingSetStrictlyBounded
              (rightSplitWeight f (f.maxCross hr + 1 - 2 * (i : ℤ)) (f.maxCross hr))
              (f.maxCross hr + 1 - 2 * (i : ℤ)) (f.maxCross hr)).card) ≤
          ∑ i ∈ potentialMoves f hr, catalan (n + 2 - i) * catalan (i - 1) :=
        Finset.sum_le_sum hterm
      have hpm_eq : potentialMoves f hr = Finset.Icc 1 (n + 1) := by
        by_contra hne
        have hss : potentialMoves f hr ⊂ Finset.Icc 1 (n + 1) :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
        obtain ⟨i₀, hi₀_mem, hi₀_not⟩ := Finset.exists_of_ssubset hss
        have hstrict :
            (∑ i ∈ potentialMoves f hr, catalan (n + 2 - i) * catalan (i - 1)) <
              ∑ i ∈ Finset.Icc 1 (n + 1), catalan (n + 2 - i) * catalan (i - 1) := by
          have hsub_ins : insert i₀ (potentialMoves f hr) ⊆ Finset.Icc 1 (n + 1) :=
            Finset.insert_subset hi₀_mem hsub
          have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub_ins
            (f := fun i => catalan (n + 2 - i) * catalan (i - 1)) (fun _ _ _ => Nat.zero_le _)
          rw [Finset.sum_insert hi₀_not] at h1
          have hpos : 0 < catalan (n + 2 - i₀) * catalan (i₀ - 1) :=
            Nat.mul_pos (catalan_pos _) (catalan_pos _)
          omega
        have hcat := catalan_succ_split_main n
        have heq' : (matchingSet f).card = catalan (n + 2) := by
          have h1 : f.atypicality + 1 = n + 2 := by omega
          exact h1 ▸ heq
        omega
      rw [← card_potentialMovesStar_eq_iff f, card_potentialMovesStar_eq f hr, hpm_eq,
        Nat.card_Icc, hn]
      omega
    · have hr0 : f.atypicality = 0 := Nat.eq_zero_of_not_pos hr
      rw [WeightFn.shiftEq_def]
      refine ⟨0, ?_⟩
      rw [WeightFn.shift_zero, hr0]
      ext x
      have hf_emp : f.supp = ∅ :=
        Finset.card_eq_zero.mp ((WeightFn.atypicality_def f).symm.trans hr0)
      change WeightFn.standardWeight 0 x = f x
      rw [Bool.eq_iff_iff, WeightFn.standardWeight_eq_true, ← WeightFn.mem_supp, hf_emp]
      simp
  · intro hsh
    rw [card_matchingSet_eq_of_shiftEq hsh, card_matchingSet_standardWeight]

/-- `Theorem 1.3`: for every weight function `f` of atypicality `r = #f`,
`|♭ f| ≤ C_{r+1}`, with equality if and only if `f` is shift-equivalent to
`p = (2, 4, ..., 2r)`. -/
theorem card_matchingSet_le_catalan_and_eq_iff (f : WeightFn) :
    (matchingSet f).card ≤ catalan (f.atypicality + 1) ∧
      ((matchingSet f).card = catalan (f.atypicality + 1) ↔
        WeightFn.ShiftEq f (WeightFn.standardWeight f.atypicality)) :=
  ⟨card_matchingSet_le_catalan f, card_matchingSet_eq_catalan_iff f⟩

/-! ### Kostant lower bound and strict inequality (`Remark 2.14`) -/

private theorem tally_left_of_minCross (f : WeightFn) (hr : 0 < f.atypicality) (k : ℕ) :
    tally f hr (f.minCross hr - 1 - (k : ℤ)) = tally f hr (f.minCross hr - 1) + (k : ℤ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := tally_pred f hr (f.minCross hr - 1 - (k : ℤ))
    have hlt : f.minCross hr - 1 - (k : ℤ) < f.minCross hr := by omega
    have hfalse : f (f.minCross hr - 1 - (k : ℤ)) = false :=
      WeightFn.eq_false_of_lt_minCross hr hlt
    rw [hfalse] at hstep
    simp only [Bool.false_eq_true, ↓reduceIte] at hstep
    rw [show f.minCross hr - 1 - ((k + 1 : ℕ) : ℤ) = f.minCross hr - 1 - (k : ℤ) - 1 by
      push_cast; ring]
    omega

/-- Every weight function of positive atypicality admits at least one potential move. -/
theorem potentialMoves_nonempty (f : WeightFn) (hr : 0 < f.atypicality) :
    (potentialMoves f hr).Nonempty := by
  set a := f.maxCross hr
  set m := f.minCross hr
  set N : ℕ := (1 - tally f hr (m - 1)).toNat + 1
  set L : ℤ := m - 1 - (N : ℤ)
  have hL_pos : 0 < tally f hr L := by
    have h1 := tally_left_of_minCross f hr N
    change tally f hr L = tally f hr (m - 1) + (N : ℤ) at h1
    omega
  have hma : m ≤ a := WeightFn.minCross_le_maxCross f hr
  let Z : Finset ℤ := (Finset.Icc L (a - 1)).filter (fun x => tally f hr x ≤ 0)
  have hZ : Z.Nonempty := ⟨a - 1, Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, by rw [tally_maxCross_sub_one]⟩⟩
  set b := Z.min' hZ
  have hb_mem : b ∈ Z := Finset.min'_mem Z hZ
  have hb_icc := (Finset.mem_filter.mp hb_mem).1
  have hb_le0 : tally f hr b ≤ 0 := (Finset.mem_filter.mp hb_mem).2
  have hb_bounds := Finset.mem_Icc.mp hb_icc
  have hb_gt_L : L < b := by
    rcases lt_or_eq_of_le hb_bounds.1 with hlt | heq
    · exact hlt
    · exfalso; rw [← heq] at hb_le0; omega
  have hb1_not : b - 1 ∉ Z := fun hmem => by
    have := Finset.min'_le Z (b - 1) hmem; omega
  have hb1_gt0 : 0 < tally f hr (b - 1) := by
    by_contra hle
    exact hb1_not (Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
  have hstep := tally_succ f hr (b - 1)
  rw [show b - 1 + 1 = b by ring] at hstep
  have hfb : f b = false := by
    cases h : f b
    · rfl
    · simp only [h, ↓reduceIte] at hstep; omega
  have htb : tally f hr b = 0 := by
    simp only [hfb, Bool.false_eq_true, ↓reduceIte] at hstep; omega
  have hpm : IsPotentialMove f b a := by
    rw [isPotentialMove_iff]
    refine ⟨by omega, hfb, WeightFn.maxCross_eq_true f hr, ?_⟩
    rw [isBalanced_iff_tally f hr (by omega), tally_maxCross_sub_one, htb]
  obtain ⟨i, _, _, hbi⟩ := exists_index_of_isPotentialMove hpm
  have hbi' : f.maxCross hr + 1 - 2 * (i : ℤ) = b := by omega
  exact ⟨i, mem_potentialMoves.mpr (hbi'.symm ▸ hpm)⟩

private theorem card_matchingSet_empty_main : (matchingSet (WeightFn.ofFinset ∅)).card = 1 := by
  have hsing : matchingSet (WeightFn.ofFinset ∅) = {⟨WeightFn.ofFinset ∅, rfl⟩} := by
    ext g
    simp only [Finset.mem_singleton]
    refine ⟨fun _ => Subtype.ext ?_, fun h => h ▸ self_mem_matchingSet _⟩
    rw [← g.1.ofFinset_supp]; congr 1
    rw [← Finset.card_eq_zero, ← WeightFn.atypicality_def, g.2, WeightFn.atypicality_ofFinset]
    decide
  rw [hsing, Finset.card_singleton]

private theorem maxCross_kostantWeight (r : ℕ)
    (hr : 0 < (WeightFn.kostantWeight r).atypicality) :
    (WeightFn.kostantWeight r).maxCross hr = (r : ℤ) := by
  rw [WeightFn.maxCross_eq_kthCross, WeightFn.kthCross_kostantWeight]
  dsimp only
  rw [WeightFn.atypicality_kostantWeight]
  have hrpos : 0 < r := by simpa using hr
  omega

private theorem barWeight_kostantWeight (r : ℕ)
    (hr : 0 < (WeightFn.kostantWeight (r + 1)).atypicality) :
    barWeight (WeightFn.kostantWeight (r + 1)) hr = WeightFn.kostantWeight r := by
  ext x
  rw [barWeight_apply, maxCross_kostantWeight (r + 1) hr, Bool.eq_iff_iff]
  split_ifs with hx
  · subst hx
    simp only [false_iff, WeightFn.kostantWeight_eq_true]
    rintro ⟨k, hk, heq⟩; omega
  · simp only [WeightFn.kostantWeight_eq_true]
    constructor
    · rintro ⟨k, hk, rfl⟩; exact ⟨k, by omega, rfl⟩
    · rintro ⟨k, hk, rfl⟩; exact ⟨k, by omega, rfl⟩

private theorem potentialMoves_kostantWeight (r : ℕ)
    (hr : 0 < (WeightFn.kostantWeight (r + 1)).atypicality) :
    potentialMoves (WeightFn.kostantWeight (r + 1)) hr = {r + 1} := by
  set q := WeightFn.kostantWeight (r + 1)
  have ha : q.maxCross hr = ((r + 1 : ℕ) : ℤ) := maxCross_kostantWeight (r + 1) hr
  have hq_iff : ∀ x : ℤ, q x = true ↔ 1 ≤ x ∧ x ≤ (r : ℤ) + 1 := by
    intro x
    rw [WeightFn.kostantWeight_eq_true]
    constructor
    · rintro ⟨k, hk, rfl⟩; omega
    · rintro ⟨h1, h2⟩; exact ⟨(x - 1).toNat, by omega, by omega⟩
  have hqf_iff : ∀ x : ℤ, q x = false ↔ ¬ (1 ≤ x ∧ x ≤ (r : ℤ) + 1) := fun x =>
    (Bool.eq_false_iff).trans (not_iff_not.mpr (hq_iff x))
  ext i
  rw [mem_potentialMoves, Finset.mem_singleton, isPotentialMove_iff, ha]
  constructor
  · rintro ⟨hlt, hqb, _, hbal⟩
    have hb_le0 : ((r + 1 : ℕ) : ℤ) + 1 - 2 * (i : ℤ) ≤ 0 := by
      by_contra hgt
      have htrue : q (((r + 1 : ℕ) : ℤ) + 1 - 2 * (i : ℤ)) = true :=
        (hq_iff _).mpr ⟨by omega, by omega⟩
      rw [hqb] at htrue; cases htrue
    have hfilt_t :
        (Finset.Ioo (((r + 1 : ℕ) : ℤ) + 1 - 2 * (i : ℤ)) ((r + 1 : ℕ) : ℤ)).filter
          (fun x => q x = true) = Finset.Icc (1 : ℤ) (r : ℤ) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_Icc, hq_iff]
      omega
    have hfilt_f :
        (Finset.Ioo (((r + 1 : ℕ) : ℤ) + 1 - 2 * (i : ℤ)) ((r + 1 : ℕ) : ℤ)).filter
          (fun x => q x = false) =
        Finset.Icc (((r + 1 : ℕ) : ℤ) + 2 - 2 * (i : ℤ)) 0 := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_Icc, hqf_iff]
      omega
    rw [isBalanced_iff, hfilt_t, hfilt_f, Int.card_Icc, Int.card_Icc] at hbal
    omega
  · rintro rfl
    refine ⟨by omega, (hqf_iff _).mpr (by omega), (hq_iff _).mpr ⟨by omega, by omega⟩, ?_⟩
    rw [isBalanced_iff]
    have hfilt_t :
        (Finset.Ioo (((r + 1 : ℕ) : ℤ) + 1 - 2 * ((r + 1 : ℕ) : ℤ))
          ((r + 1 : ℕ) : ℤ)).filter (fun x => q x = true) = Finset.Icc (1 : ℤ) (r : ℤ) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_Icc, hq_iff]; omega
    have hfilt_f :
        (Finset.Ioo (((r + 1 : ℕ) : ℤ) + 1 - 2 * ((r + 1 : ℕ) : ℤ))
          ((r + 1 : ℕ) : ℤ)).filter (fun x => q x = false) =
        Finset.Icc (1 - (r : ℤ)) 0 := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_Icc, hqf_iff]
      omega
    rw [hfilt_t, hfilt_f, Int.card_Icc, Int.card_Icc]; omega

/-- The Kostant weight `q = (1, 2, ..., r)` satisfies `|♭ q| = r + 1`. -/
theorem card_matchingSet_kostantWeight (r : ℕ) :
    (matchingSet (WeightFn.kostantWeight r)).card = r + 1 := by
  induction r with
  | zero =>
    have h0 : WeightFn.kostantWeight 0 = WeightFn.ofFinset ∅ := by
      ext x; rw [WeightFn.ofFinset_apply]; simp [Bool.eq_false_iff, WeightFn.kostantWeight_eq_true]
    rw [h0, card_matchingSet_empty_main]
  | succ r ih =>
    set q := WeightFn.kostantWeight (r + 1)
    have hr : 0 < q.atypicality := by simp [q]
    have ha : q.maxCross hr = ((r + 1 : ℕ) : ℤ) := maxCross_kostantWeight (r + 1) hr
    have hb : q.maxCross hr + 1 - 2 * ((r + 1 : ℕ) : ℤ) = -(r : ℤ) := by omega
    rw [card_matchingSet_recursion q hr, barWeight_kostantWeight r hr, ih,
      potentialMoves_kostantWeight r hr, Finset.sum_singleton, hb, ha]
    have hL : leftSplitWeight q (-(r : ℤ)) = WeightFn.ofFinset ∅ := by
      ext x
      rw [leftSplitWeight_apply, WeightFn.ofFinset_apply]
      simp only [Finset.notMem_empty, decide_false]
      split_ifs with hlt
      · change WeightFn.kostantWeight (r + 1) x = false
        rw [Bool.eq_false_iff, ne_eq, WeightFn.kostantWeight_eq_true]
        rintro ⟨k, _, hk⟩; omega
      · rfl
    have hR : rightSplitWeight q (-(r : ℤ)) ((r + 1 : ℕ) : ℤ) = WeightFn.kostantWeight r := by
      ext x
      rw [rightSplitWeight_apply, Bool.eq_iff_iff]
      split_ifs with h
      · change WeightFn.kostantWeight (r + 1) x = true ↔ WeightFn.kostantWeight r x = true
        simp only [WeightFn.kostantWeight_eq_true]
        exact ⟨fun ⟨k, hk, hx⟩ => ⟨k, by omega, hx⟩, fun ⟨k, hk, hx⟩ => ⟨k, by omega, hx⟩⟩
      · simp only [false_iff, WeightFn.kostantWeight_eq_true]
        rintro ⟨k, hk, rfl⟩; omega
    rw [hL, hR, card_matchingSet_empty_main, one_mul]
    have hle1 :
        (matchingSetStrictlyBounded (WeightFn.kostantWeight r) (-(r : ℤ))
          ((r + 1 : ℕ) : ℤ)).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun g₁ hg₁ g₂ hg₂ => ?_
      have hsupp : ∀ g ∈ matchingSetStrictlyBounded (WeightFn.kostantWeight r) (-(r : ℤ))
          ((r + 1 : ℕ) : ℤ), g.1.supp = Finset.Icc (1 - (r : ℤ)) 0 := by
        intro g hg
        obtain ⟨hgm, hstr⟩ := mem_matchingSetStrictlyBounded.mp hg
        set D := capDiagramOfWeight g.1
        have hsub : D.startSet ⊆ Finset.Icc (1 - (r : ℤ)) 0 := by
          intro x hx
          obtain ⟨c, hc, rfl⟩ := CapDiagram.mem_startSet.mp hx
          have hbe := (CapDiagram.boundedStrictly_iff.mp hstr) c hc
          have hne := (CapDiagram.matches_iff.mp (mem_matchingSet.mp hgm)) c hc
          have hlt := c.lt
          have hk_iff : ∀ y : ℤ, -(r : ℤ) < y → y < ((r + 1 : ℕ) : ℤ) →
              (WeightFn.kostantWeight r y = true ↔ 1 ≤ y) := by
            intro y h1 h2
            rw [WeightFn.kostantWeight_eq_true]
            exact ⟨fun ⟨k, _, hy⟩ => by omega, fun h1' => ⟨(y - 1).toNat, by omega, by omega⟩⟩
          have hcb_le0 : c.b ≤ 0 := by
            by_contra hgt
            have h1 := (hk_iff c.b hbe.1 (lt_trans hlt hbe.2)).mpr (by omega)
            have h2 := (hk_iff c.e (lt_trans hbe.1 hlt) hbe.2).mpr (by omega)
            exact hne (h1.trans h2.symm)
          exact Finset.mem_Icc.mpr ⟨by omega, hcb_le0⟩
        have hcard_le : (Finset.Icc (1 - (r : ℤ)) 0).card ≤ D.startSet.card := by
          rw [D.card_startSet, card_caps_capDiagramOfWeight, g.2,
            WeightFn.atypicality_kostantWeight, Int.card_Icc]
          omega
        rw [← startSet_capDiagramOfWeight g.1]
        exact Finset.eq_of_subset_of_card_le hsub hcard_le
      apply Subtype.ext
      rw [← g₁.1.ofFinset_supp, ← g₂.1.ofFinset_supp, hsupp g₁ hg₁, hsupp g₂ hg₂]
    have hpos :
        0 < (matchingSetStrictlyBounded (WeightFn.kostantWeight r) (-(r : ℤ))
          ((r + 1 : ℕ) : ℤ)).card := by
      have hmem : r + 1 ∈ potentialMoves q hr := by
        rw [potentialMoves_kostantWeight r hr]; exact Finset.mem_singleton_self _
      have hne := matchingSetAt_nonempty q hr hmem
      have hcard_at := card_matchingSetAt_eq q hr hmem
      rw [hb, ha, hL, hR, card_matchingSet_empty_main, one_mul] at hcard_at
      have hpos_at : 0 < (matchingSetAt q hr (r + 1)).card := Finset.card_pos.mpr hne
      omega
    omega

/-- Every weight function satisfies the Kostant lower bound `#f + 1 ≤ |♭ f|`. -/
theorem atypicality_add_one_le_card_matchingSet (f : WeightFn) :
    f.atypicality + 1 ≤ (matchingSet f).card := by
  suffices h : ∀ r : ℕ, ∀ f : WeightFn, f.atypicality = r → r + 1 ≤ (matchingSet f).card from
    h f.atypicality f rfl
  intro r
  induction r with
  | zero =>
    intro f hf
    have hpos : 0 < (matchingSet f).card :=
      Finset.card_pos.mpr ⟨⟨f, rfl⟩, self_mem_matchingSet f⟩
    omega
  | succ r ih =>
    intro f hf
    have hr : 0 < f.atypicality := by omega
    rw [card_matchingSet_eq_sum f hr, card_matchingSetHalf_eq f hr]
    have hbar_atyp : (barWeight f hr).atypicality = r := by
      rw [atypicality_barWeight f hr, hf]; omega
    have hbar := ih (barWeight f hr) hbar_atyp
    obtain ⟨i₀, hi₀⟩ := potentialMoves_nonempty f hr
    have hpos_at : 1 ≤ (matchingSetAt f hr i₀).card :=
      Finset.card_pos.mpr (matchingSetAt_nonempty f hr hi₀)
    have hsum_ge : (matchingSetAt f hr i₀).card ≤
        ∑ i ∈ potentialMoves f hr, (matchingSetAt f hr i).card :=
      Finset.single_le_sum (f := fun i => (matchingSetAt f hr i).card)
        (fun _ _ => Nat.zero_le _) hi₀
    omega

private theorem shiftEq_kostantWeight_of_barWeight {f : WeightFn} (hr : 0 < f.atypicality)
    (h2 : 2 ≤ f.atypicality) (hpred : f (f.maxCross hr - 1) = true)
    (hbar : WeightFn.ShiftEq (barWeight f hr) (WeightFn.kostantWeight (f.atypicality - 1))) :
    WeightFn.ShiftEq f (WeightFn.kostantWeight f.atypicality) := by
  obtain ⟨c, hc⟩ := (WeightFn.shiftEq_def _ _).mp (WeightFn.shiftEq_symm hbar)
  set a := f.maxCross hr
  have hbar_atyp : (barWeight f hr).atypicality = f.atypicality - 1 := atypicality_barWeight f hr
  have hbar_pos : 0 < (barWeight f hr).atypicality := by omega
  have hmax_bar_eq : (barWeight f hr).maxCross hbar_pos = a - 1 := by
    refine le_antisymm ?_ ?_
    · have hmem := (barWeight f hr).maxCross_mem_supp hbar_pos
      rw [supp_barWeight, Finset.mem_erase] at hmem
      have hle := WeightFn.le_maxCross_of_mem_supp hr hmem.2
      omega
    · refine WeightFn.le_maxCross_of_mem_supp hbar_pos ?_
      rw [supp_barWeight, Finset.mem_erase]
      exact ⟨by omega, WeightFn.mem_supp.mpr hpred⟩
  have hc_val : c + ((f.atypicality - 1 : ℕ) : ℤ) = a - 1 := by
    have h1 : (barWeight f hr).supp =
        ((WeightFn.kostantWeight (f.atypicality - 1)).shift c).supp := congrArg WeightFn.supp hc
    have hmem1 : a - 1 ∈ (barWeight f hr).supp :=
      hmax_bar_eq ▸ (barWeight f hr).maxCross_mem_supp hbar_pos
    rw [h1, WeightFn.supp_shift, Finset.mem_map] at hmem1
    obtain ⟨y, hy, hy_eq⟩ := hmem1
    dsimp only [Function.Embedding.coeFn_mk] at hy_eq
    obtain ⟨k, hk, rfl⟩ := (WeightFn.mem_supp_kostantWeight _ _).mp hy
    have hmem2 : ((f.atypicality - 1 : ℕ) : ℤ) + c ∈ (barWeight f hr).supp := by
      rw [h1, WeightFn.supp_shift, Finset.mem_map]
      exact ⟨((f.atypicality - 1 : ℕ) : ℤ),
        (WeightFn.mem_supp_kostantWeight _ _).mpr ⟨f.atypicality - 2, by omega, by omega⟩, rfl⟩
    have hle2 := WeightFn.le_maxCross_of_mem_supp hbar_pos hmem2
    rw [hmax_bar_eq] at hle2
    omega
  rw [WeightFn.shiftEq_def]
  refine ⟨-c, ?_⟩
  ext x
  rw [WeightFn.shift_apply, sub_neg_eq_add, Bool.eq_iff_iff, WeightFn.kostantWeight_eq_true]
  by_cases hxa : x + c = a
  · constructor
    · intro _; rw [hxa]; exact WeightFn.maxCross_eq_true f hr
    · intro _; exact ⟨f.atypicality - 1, by omega, by omega⟩
  · have hbar_eval : f (x + c) = (barWeight f hr) (x + c) := by
      rw [barWeight_apply, ite_eq_right_iff.mpr (fun h => absurd h hxa)]
    rw [hbar_eval, hc, WeightFn.shift_apply, add_sub_cancel_right, WeightFn.kostantWeight_eq_true]
    constructor
    · rintro ⟨k, hk, hx⟩; exact ⟨k, by omega, hx⟩
    · rintro ⟨k, hk, rfl⟩; exact ⟨k, by omega, rfl⟩

/-- `Remark 2.14` (strict lower bound): if `T_f` has more than one local minimum, then
`|♭ f| > #f + 1`. -/
theorem atypicality_add_one_lt_card_matchingSet_of_one_lt_card_localMin
    (f : WeightFn) (hr : 0 < f.atypicality) (hmin : 1 < (localMin f hr).card) :
    f.atypicality + 1 < (matchingSet f).card := by
  have hnot_sh : ¬ WeightFn.ShiftEq f (WeightFn.kostantWeight f.atypicality) := by
    rw [← card_localMin_eq_one_iff_shiftEq_kostantWeight f hr]; omega
  suffices h : ∀ r : ℕ, ∀ f : WeightFn, f.atypicality = r →
      ¬ WeightFn.ShiftEq f (WeightFn.kostantWeight r) → r + 1 < (matchingSet f).card from
    h f.atypicality f rfl hnot_sh
  intro r
  induction r with
  | zero =>
    intro f hf hns
    exfalso; apply hns
    rw [WeightFn.shiftEq_def]; refine ⟨0, ?_⟩; rw [WeightFn.shift_zero]
    ext x
    have hemp : f.supp = ∅ :=
      Finset.card_eq_zero.mp ((WeightFn.atypicality_def f).symm.trans hf)
    change WeightFn.kostantWeight 0 x = f x
    rw [Bool.eq_iff_iff, WeightFn.kostantWeight_eq_true, ← WeightFn.mem_supp, hemp]
    simp
  | succ r ih =>
    intro f hf hns
    cases r with
    | zero =>
      exfalso; apply hns
      obtain ⟨a, ha⟩ :=
        Finset.card_eq_one.mp ((WeightFn.atypicality_def f).symm.trans hf)
      rw [WeightFn.shiftEq_def]; refine ⟨1 - a, ?_⟩
      ext x
      change WeightFn.kostantWeight 1 x = f.shift (1 - a) x
      rw [WeightFn.shift_apply, Bool.eq_iff_iff, WeightFn.kostantWeight_eq_true,
        ← WeightFn.mem_supp, ha, Finset.mem_singleton]
      exact ⟨fun ⟨k, hk, hx⟩ => by omega, fun hx => ⟨0, Nat.one_pos, by omega⟩⟩
    | succ r =>
      have hr' : 0 < f.atypicality := by omega
      have hbar_atyp : (barWeight f hr').atypicality = r + 1 := by
        rw [atypicality_barWeight f hr', hf]; omega
      cases hpred : f (f.maxCross hr' - 1)
      · have h1_pm : 1 ∈ potentialMoves f hr' := by
          rw [mem_potentialMoves, isPotentialMove_iff]
          have hsub1 : f.maxCross hr' + 1 - 2 * ((1 : ℕ) : ℤ) = f.maxCross hr' - 1 := by
            push_cast; ring
          refine ⟨by omega, by rwa [hsub1], WeightFn.maxCross_eq_true f hr', ?_⟩
          rw [isBalanced_iff]
          have hemp : Finset.Ioo (f.maxCross hr' + 1 - 2 * ((1 : ℕ) : ℤ)) (f.maxCross hr') = ∅ := by
            ext x; simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]; omega
          rw [hemp]; simp
        have hL_eq : leftSplitWeight f (f.maxCross hr' + 1 - 2 * ((1 : ℕ) : ℤ)) =
            barWeight f hr' := by
          ext x
          rw [leftSplitWeight_apply, barWeight_apply]
          have hsub_eq : f.maxCross hr' + 1 - 2 * ((1 : ℕ) : ℤ) = f.maxCross hr' - 1 := by
            push_cast; ring
          rw [hsub_eq]
          by_cases hxa : x = f.maxCross hr'
          · subst hxa; simp
          · rw [ite_eq_right_iff.mpr (fun h => absurd h hxa)]
            by_cases hlt : x < f.maxCross hr' - 1
            · rw [ite_eq_left_iff.mpr (fun h => absurd hlt h)]
            · rw [ite_eq_right_iff.mpr (fun h => absurd h hlt)]
              by_cases hxp : x = f.maxCross hr' - 1
              · rw [hxp, hpred]
              · symm; rw [Bool.eq_false_iff, ne_eq, ← WeightFn.mem_supp]
                intro hx; have := WeightFn.le_maxCross_of_mem_supp hr' hx; omega
        have hcard_at1 : (matchingSet (barWeight f hr')).card ≤
            (matchingSetAt f hr' 1).card := by
          rw [card_matchingSetAt_eq f hr' h1_pm, hL_eq]
          have hpos_R : 0 < (matchingSetStrictlyBounded
              (rightSplitWeight f (f.maxCross hr' + 1 - 2 * ((1 : ℕ) : ℤ)) (f.maxCross hr'))
              (f.maxCross hr' + 1 - 2 * ((1 : ℕ) : ℤ)) (f.maxCross hr')).card := by
            have hne := matchingSetAt_nonempty f hr' h1_pm
            have hcard_pos : 0 < (matchingSetAt f hr' 1).card := Finset.card_pos.mpr hne
            rw [card_matchingSetAt_eq f hr' h1_pm] at hcard_pos
            exact Nat.pos_of_mul_pos_left hcard_pos
          exact Nat.le_mul_of_pos_right _ hpos_R
        have hbar_ge : r + 2 ≤ (matchingSet (barWeight f hr')).card := by
          have := atypicality_add_one_le_card_matchingSet (barWeight f hr')
          omega
        have hsum_ge : (matchingSetAt f hr' 1).card ≤
            ∑ i ∈ potentialMoves f hr', (matchingSetAt f hr' i).card :=
          Finset.single_le_sum (f := fun i => (matchingSetAt f hr' i).card)
            (fun _ _ => Nat.zero_le _) h1_pm
        rw [card_matchingSet_eq_sum f hr', card_matchingSetHalf_eq f hr']
        omega
      · have hbar_ns : ¬ WeightFn.ShiftEq (barWeight f hr') (WeightFn.kostantWeight (r + 1)) := by
          intro hsh
          apply hns
          have h1 := shiftEq_kostantWeight_of_barWeight hr' (by omega) hpred
            (by simpa [hf] using hsh)
          simpa [hf] using h1
        have hbar_gt := ih (barWeight f hr') hbar_atyp hbar_ns
        obtain ⟨i₀, hi₀⟩ := potentialMoves_nonempty f hr'
        have hpos_at : 1 ≤ (matchingSetAt f hr' i₀).card :=
          Finset.card_pos.mpr (matchingSetAt_nonempty f hr' hi₀)
        have hsum_ge : (matchingSetAt f hr' i₀).card ≤
            ∑ i ∈ potentialMoves f hr', (matchingSetAt f hr' i).card :=
          Finset.single_le_sum (f := fun i => (matchingSetAt f hr' i).card)
            (fun _ _ => Nat.zero_le _) hi₀
        rw [card_matchingSet_eq_sum f hr', card_matchingSetHalf_eq f hr']
        omega

/-- `Remark 2.14` (equality characterization): `|♭ f| = #f + 1` holds if and only if `f` is
shift-equivalent to the Kostant weight `q = (1, 2, ..., r)`. -/
theorem card_matchingSet_eq_atypicality_add_one_iff (f : WeightFn) :
    (matchingSet f).card = f.atypicality + 1 ↔
      WeightFn.ShiftEq f (WeightFn.kostantWeight f.atypicality) := by
  constructor
  · intro heq
    by_cases hr : 0 < f.atypicality
    · by_contra hns
      have h1 := one_le_card_localMin f hr
      have hne : (localMin f hr).card ≠ 1 := fun h =>
        hns ((card_localMin_eq_one_iff_shiftEq_kostantWeight f hr).mp h)
      have hgt := atypicality_add_one_lt_card_matchingSet_of_one_lt_card_localMin f hr (by omega)
      omega
    · have hr0 : f.atypicality = 0 := Nat.eq_zero_of_not_pos hr
      rw [WeightFn.shiftEq_def]; refine ⟨0, ?_⟩; rw [WeightFn.shift_zero, hr0]
      ext x
      have hemp : f.supp = ∅ :=
        Finset.card_eq_zero.mp ((WeightFn.atypicality_def f).symm.trans hr0)
      change WeightFn.kostantWeight 0 x = f x
      rw [Bool.eq_iff_iff, WeightFn.kostantWeight_eq_true, ← WeightFn.mem_supp, hemp]
      simp
  · intro hsh
    rw [card_matchingSet_eq_of_shiftEq hsh, card_matchingSet_kostantWeight]

/-! ### Worked enumeration `f = (2, 3, 5, 7)` (`Example 2.15`) -/

/-- The weight function `f = (2, 3, 5, 7)` from `Example 2.15`. -/
def example215Weight : WeightFn :=
  WeightFn.ofFinset {2, 3, 5, 7}

/-- Definitional characterization of `example215Weight`. -/
theorem example215Weight_def : example215Weight = WeightFn.ofFinset {2, 3, 5, 7} := by rfl

/-- Evaluation of `example215Weight` at an integer point. -/
@[simp]
theorem example215Weight_apply (x : ℤ) :
    example215Weight x = decide (x ∈ ({2, 3, 5, 7} : Finset ℤ)) := by
  rw [example215Weight_def, WeightFn.ofFinset_apply]

/-- The degree of atypicality of `example215Weight` is `4`. -/
theorem example215_atypicality : example215Weight.atypicality = 4 := by
  rw [example215Weight_def, WeightFn.atypicality_ofFinset]; decide

/-- The rightmost `×`-coordinate of `example215Weight` is `7`. -/
theorem example215_maxCross (hr : 0 < example215Weight.atypicality) :
    example215Weight.maxCross hr = 7 := by
  have h := WeightFn.maxCross_eq_true example215Weight hr
  rw [example215Weight_apply] at h
  refine le_antisymm (by simp at h; omega) (WeightFn.le_maxCross_of_mem_supp hr ?_)
  rw [WeightFn.mem_supp, example215Weight_apply]; decide

/-- The potential move index set of `example215Weight` is `{1, 2, 4}`. -/
theorem example215_potentialMoves (hr : 0 < example215Weight.atypicality) :
    potentialMoves example215Weight hr = {1, 2, 4} := by
  simp only [potentialMoves_def, example215_atypicality, example215_maxCross hr,
    isPotentialMove_iff, isBalanced_iff, example215Weight_apply]
  decide

/-- The left endpoints `a + 1 - 2i` for `i ∈ PM (2, 3, 5, 7)` are `{0, 4, 6}`. -/
theorem example215_potentialMoves_endpoints (hr : 0 < example215Weight.atypicality) :
    (potentialMoves example215Weight hr).image
      (fun i : ℕ => example215Weight.maxCross hr + 1 - 2 * (i : ℤ)) = {0, 4, 6} := by
  rw [example215_potentialMoves hr, example215_maxCross hr]; decide

/-! #### Private cap-diagram verifier and `f₂₃₅ = (2, 3, 5)` helper -/

private def checkCapList (cs : List (ℤ × ℤ)) : Bool :=
  cs.all (fun p => decide (p.1 < p.2)) &&
  cs.Nodup &&
  cs.all (fun p₁ => cs.all (fun p₂ =>
    decide (p₁ = p₂ ∨ (p₁.1 ≠ p₂.1 ∧ p₁.1 ≠ p₂.2 ∧ p₁.2 ≠ p₂.1 ∧ p₁.2 ≠ p₂.2)))) &&
  cs.all (fun p₁ => cs.all (fun p₂ =>
    decide (¬ (p₁.1 < p₂.1 ∧ p₂.1 < p₁.2 ∧ p₁.2 < p₂.2)))) &&
  cs.all (fun p => (List.range (p.2 - p.1 - 1).toNat).all (fun k =>
    cs.any (fun q => decide (p.1 + 1 + (k : ℤ) = q.1 ∨ p.1 + 1 + (k : ℤ) = q.2))))

private def capListToFinset (cs : List (ℤ × ℤ)) (h : ∀ p ∈ cs, p.1 < p.2) : Finset Cap :=
  (cs.attach.map fun ⟨p, hp⟩ => ⟨p.1, p.2, h p hp⟩).toFinset

private theorem mem_capListToFinset {cs : List (ℤ × ℤ)} {h : ∀ p ∈ cs, p.1 < p.2} {c : Cap} :
    c ∈ capListToFinset cs h ↔ (c.b, c.e) ∈ cs := by
  simp only [capListToFinset, List.mem_toFinset, List.mem_map, List.mem_attach, true_and,
    Subtype.exists]
  constructor
  · rintro ⟨⟨b, e⟩, hp, hc⟩; cases hc; exact hp
  · intro hp; exact ⟨(c.b, c.e), hp, rfl⟩

private def capDiagramOfList (cs : List (ℤ × ℤ)) (h : checkCapList cs = true) : CapDiagram := by
  have h1 : ∀ p ∈ cs, p.1 < p.2 := by
    intro p hp
    have := (((Bool.and_eq_true _ _).mp
      (((Bool.and_eq_true _ _).mp
        (((Bool.and_eq_true _ _).mp
          (((Bool.and_eq_true _ _).mp h).1)).1)).1)).1)
    exact of_decide_eq_true (List.all_eq_true.mp this p hp)
  have hdisj : ∀ p₁ ∈ cs, ∀ p₂ ∈ cs,
      p₁ = p₂ ∨ (p₁.1 ≠ p₂.1 ∧ p₁.1 ≠ p₂.2 ∧ p₁.2 ≠ p₂.1 ∧ p₁.2 ≠ p₂.2) := by
    intro p₁ hp₁ p₂ hp₂
    have := (((Bool.and_eq_true _ _).mp
      (((Bool.and_eq_true _ _).mp
        (((Bool.and_eq_true _ _).mp h).1)).1)).2)
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp this p₁ hp₁) p₂ hp₂)
  have hnc : ∀ p₁ ∈ cs, ∀ p₂ ∈ cs, ¬ (p₁.1 < p₂.1 ∧ p₂.1 < p₁.2 ∧ p₁.2 < p₂.2) := by
    intro p₁ hp₁ p₂ hp₂
    have := (((Bool.and_eq_true _ _).mp (((Bool.and_eq_true _ _).mp h).1)).2)
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp this p₁ hp₁) p₂ hp₂)
  have hcov : ∀ p ∈ cs, ∀ x : ℤ, p.1 < x → x < p.2 → ∃ q ∈ cs, x = q.1 ∨ x = q.2 := by
    intro p hp x h1x hx2
    have hcov_b := ((Bool.and_eq_true _ _).mp h).2
    have hall := List.all_eq_true.mp hcov_b p hp
    set k : ℕ := (x - p.1 - 1).toNat
    have hk_mem : k ∈ List.range (p.2 - p.1 - 1).toNat :=
      List.mem_range.mpr (by omega)
    have hany := List.all_eq_true.mp hall k hk_mem
    obtain ⟨q, hq, hqx⟩ := List.any_eq_true.mp hany
    have hkeq : p.1 + 1 + (k : ℤ) = x := by omega
    rw [hkeq] at hqx
    exact ⟨q, hq, of_decide_eq_true hqx⟩
  refine
    { caps := capListToFinset cs h1
      disjoint_endpoints := fun c₁ hc₁ c₂ hc₂ hne => ?_
      noncrossing := fun c₁ hc₁ c₂ hc₂ => ?_
      interior_covered := fun c hc x hbx hxe => ?_ }
  · rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [Cap.mem_endpoints] at hx₁ hx₂
    rcases hdisj _ (mem_capListToFinset.mp hc₁) _ (mem_capListToFinset.mp hc₂) with heq | hne'
    · exact hne (Cap.ext (congrArg Prod.fst heq) (congrArg Prod.snd heq))
    · rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h <;> simp [hne', h] at *
  · exact hnc _ (mem_capListToFinset.mp hc₁) _ (mem_capListToFinset.mp hc₂)
  · obtain ⟨q, hq, hqx⟩ := hcov _ (mem_capListToFinset.mp hc) x hbx hxe
    exact ⟨⟨q.1, q.2, h1 q hq⟩, mem_capListToFinset.mpr hq, hqx⟩

private theorem mem_caps_capDiagramOfList {cs : List (ℤ × ℤ)} {h : checkCapList cs = true}
    {c : Cap} : c ∈ (capDiagramOfList cs h).caps ↔ (c.b, c.e) ∈ cs :=
  mem_capListToFinset

private theorem startSet_capDiagramOfList (cs : List (ℤ × ℤ)) (h : checkCapList cs = true) :
    (capDiagramOfList cs h).startSet = (cs.map Prod.fst).toFinset := by
  ext x
  simp only [CapDiagram.mem_startSet, mem_caps_capDiagramOfList, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨c, hc, rfl⟩; exact ⟨(c.b, c.e), hc, rfl⟩
  · rintro ⟨⟨b, e⟩, hp, rfl⟩
    have hlt : b < e := by
      have h1 := (((Bool.and_eq_true _ _).mp
        (((Bool.and_eq_true _ _).mp
          (((Bool.and_eq_true _ _).mp
            (((Bool.and_eq_true _ _).mp h).1)).1)).1)).1)
      exact of_decide_eq_true (List.all_eq_true.mp h1 (b, e) hp)
    exact ⟨⟨b, e, hlt⟩, hp, rfl⟩

private theorem capDiagramOfWeight_ofFinset_eq_ofList (cs : List (ℤ × ℤ))
    (h : checkCapList cs = true) :
    capDiagramOfWeight (WeightFn.ofFinset (cs.map Prod.fst).toFinset) =
      capDiagramOfList cs h := by
  rw [← startSet_capDiagramOfList cs h, capDiagramOfWeight_ofFinset_startSet]

private theorem mem_image_supp_matchingSet_of_list {f : WeightFn} {s : Finset ℤ}
    (cs : List (ℤ × ℤ)) (hvalid : checkCapList cs = true)
    (hs : (cs.map Prod.fst).toFinset = s) (hcard : s.card = f.atypicality)
    (hmatch : cs.all (fun p => decide (f p.1 ≠ f p.2)) = true) :
    s ∈ (matchingSet f).image (fun g => g.1.supp) := by
  subst hs
  rw [Finset.mem_image]
  refine ⟨⟨WeightFn.ofFinset _, by rw [WeightFn.atypicality_ofFinset, hcard]⟩, ?_,
    WeightFn.supp_ofFinset _⟩
  rw [mem_matchingSet, capDiagramOfWeight_ofFinset_eq_ofList cs hvalid, CapDiagram.matches_iff]
  intro c hc
  exact of_decide_eq_true (List.all_eq_true.mp hmatch (c.b, c.e) (mem_caps_capDiagramOfList.mp hc))

private theorem mem_image_supp_matchingSetHalf_of_list {f : WeightFn} (hr : 0 < f.atypicality)
    {s : Finset ℤ} (cs : List (ℤ × ℤ)) (hvalid : checkCapList cs = true)
    (hs : (cs.map Prod.fst).toFinset = s) (hcard : s.card = f.atypicality)
    (hmatch : cs.all (fun p => decide (f p.1 ≠ f p.2)) = true)
    (hcap : (f.maxCross hr, f.maxCross hr + 1) ∈ cs) :
    s ∈ (matchingSetHalf f hr).image (fun g => g.1.supp) := by
  subst hs
  rw [Finset.mem_image]
  refine ⟨⟨WeightFn.ofFinset _, by rw [WeightFn.atypicality_ofFinset, hcard]⟩, ?_,
    WeightFn.supp_ofFinset _⟩
  rw [mem_matchingSetHalf, mem_matchingSet, capDiagramOfWeight_ofFinset_eq_ofList cs hvalid]
  refine ⟨CapDiagram.matches_iff.mpr fun c hc =>
    of_decide_eq_true (List.all_eq_true.mp hmatch (c.b, c.e) (mem_caps_capDiagramOfList.mp hc)),
    mem_caps_capDiagramOfList.mpr hcap⟩

private theorem mem_image_supp_matchingSetAt_of_list {f : WeightFn} (hr : 0 < f.atypicality)
    {i : ℕ} {s : Finset ℤ} (cs : List (ℤ × ℤ)) (hvalid : checkCapList cs = true)
    (hs : (cs.map Prod.fst).toFinset = s) (hcard : s.card = f.atypicality)
    (hmatch : cs.all (fun p => decide (f p.1 ≠ f p.2)) = true)
    (hcap : (f.maxCross hr + 1 - 2 * (i : ℤ), f.maxCross hr) ∈ cs) :
    s ∈ (matchingSetAt f hr i).image (fun g => g.1.supp) := by
  subst hs
  rw [Finset.mem_image]
  refine ⟨⟨WeightFn.ofFinset _, by rw [WeightFn.atypicality_ofFinset, hcard]⟩, ?_,
    WeightFn.supp_ofFinset _⟩
  rw [mem_matchingSetAt, mem_matchingSet, capDiagramOfWeight_ofFinset_eq_ofList cs hvalid]
  have h1 : ∀ p ∈ cs, p.1 < p.2 := by
    intro p hp
    have := (((Bool.and_eq_true _ _).mp
      (((Bool.and_eq_true _ _).mp
        (((Bool.and_eq_true _ _).mp
          (((Bool.and_eq_true _ _).mp hvalid).1)).1)).1)).1)
    exact of_decide_eq_true (List.all_eq_true.mp this p hp)
  refine ⟨CapDiagram.matches_iff.mpr fun c hc =>
    of_decide_eq_true (List.all_eq_true.mp hmatch (c.b, c.e) (mem_caps_capDiagramOfList.mp hc)),
    ⟨f.maxCross hr + 1 - 2 * (i : ℤ), f.maxCross hr, h1 _ hcap⟩,
    mem_caps_capDiagramOfList.mpr hcap, rfl, rfl⟩

private theorem card_eq_card_image_supp_main {r : ℕ} (S : Finset (WeightFn.OfRank r)) :
    S.card = (S.image (fun g => g.1.supp)).card := by
  symm
  refine Finset.card_image_of_injOn fun g₁ _ g₂ _ h =>
    Subtype.ext (by rw [← g₁.1.ofFinset_supp, ← g₂.1.ofFinset_supp, h])

private theorem card_matchingSetStrictlyBounded_singleton_five :
    (matchingSetStrictlyBounded (WeightFn.ofFinset {5}) 4 7).card = 1 := by
  have hle1 : (matchingSetStrictlyBounded (WeightFn.ofFinset {5}) 4 7).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun g₁ hg₁ g₂ hg₂ => ?_
    have hsupp : ∀ g ∈ matchingSetStrictlyBounded (WeightFn.ofFinset {5}) 4 7,
        g.1.supp = {5} := by
      intro g hg
      obtain ⟨_, hstr⟩ := mem_matchingSetStrictlyBounded.mp hg
      set D := capDiagramOfWeight g.1
      have hcard : D.caps.card = 1 := by
        rw [card_caps_capDiagramOfWeight, g.2, WeightFn.atypicality_ofFinset]; decide
      obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hcard
      have hbe := (CapDiagram.boundedStrictly_iff.mp hstr) c (hc ▸ Finset.mem_singleton_self c)
      have hlt := c.lt
      have hcb : c.b = 5 := by omega
      ext x
      rw [← startSet_capDiagramOfWeight g.1, CapDiagram.mem_startSet, Finset.mem_singleton]
      simp [D, hc, hcb, eq_comm]
    apply Subtype.ext
    rw [← g₁.1.ofFinset_supp, ← g₂.1.ofFinset_supp, hsupp g₁ hg₁, hsupp g₂ hg₂]
  have hmem : ({5} : Finset ℤ) ∈
      (matchingSetStrictlyBounded (WeightFn.ofFinset {5}) 4 7).image (fun g => g.1.supp) := by
    rw [Finset.mem_image]
    refine ⟨⟨WeightFn.ofFinset {5}, rfl⟩, mem_matchingSetStrictlyBounded.mpr
      ⟨self_mem_matchingSet _, ?_⟩, WeightFn.supp_ofFinset _⟩
    have hcs : checkCapList [(5, 6)] = true := by decide
    have hcap := capDiagramOfWeight_ofFinset_eq_ofList [(5, 6)] hcs
    have hs : (([(5, 6)] : List (ℤ × ℤ)).map Prod.fst).toFinset = {5} := by decide
    rw [hs] at hcap
    rw [hcap, CapDiagram.boundedStrictly_iff]
    intro c hc
    have hmem' := mem_caps_capDiagramOfList.mp hc
    simp only [List.mem_singleton, Prod.mk.injEq] at hmem'
    omega
  have hpos : 0 < (matchingSetStrictlyBounded (WeightFn.ofFinset {5}) 4 7).card := by
    rw [card_eq_card_image_supp_main]; exact Finset.card_pos.mpr ⟨{5}, hmem⟩
  omega

private def f235 : WeightFn := WeightFn.ofFinset {2, 3, 5}

private theorem f235_apply (x : ℤ) : f235 x = decide (x ∈ ({2, 3, 5} : Finset ℤ)) :=
  WeightFn.ofFinset_apply _ _

private theorem f235_atypicality : f235.atypicality = 3 := by
  change (WeightFn.ofFinset {2, 3, 5}).atypicality = 3
  rw [WeightFn.atypicality_ofFinset]; decide

private theorem f235_maxCross (hr : 0 < f235.atypicality) : f235.maxCross hr = 5 := by
  have h := WeightFn.maxCross_eq_true f235 hr
  rw [f235_apply] at h
  refine le_antisymm (by simp at h; omega) (WeightFn.le_maxCross_of_mem_supp hr ?_)
  rw [WeightFn.mem_supp, f235_apply]; decide

private theorem f235_potentialMoves (hr : 0 < f235.atypicality) :
    potentialMoves f235 hr = {1, 3} := by
  simp only [potentialMoves_def, f235_atypicality, f235_maxCross hr, isPotentialMove_iff,
    isBalanced_iff, f235_apply]
  decide

private theorem f235_matchingSet_card : (matchingSet f235).card = 7 := by
  have hr : 0 < f235.atypicality := by rw [f235_atypicality]; decide
  rw [card_matchingSet_recursion f235 hr, f235_potentialMoves hr,
    Finset.sum_pair (by decide : (1 : ℕ) ≠ 3), f235_maxCross hr]
  have hbar : barWeight f235 hr = example211Weight := by
    ext x; rw [barWeight_apply, f235_maxCross hr, f235_apply, example211Weight_apply,
      Bool.eq_iff_iff]
    split_ifs <;> simp <;> omega
  have hL1 : leftSplitWeight f235 (5 + 1 - 2 * ((1 : ℕ) : ℤ)) = example211Weight := by
    ext x; rw [leftSplitWeight_apply, f235_apply, example211Weight_apply, Bool.eq_iff_iff]
    split_ifs <;> simp <;> omega
  have hR1 : rightSplitWeight f235 (5 + 1 - 2 * ((1 : ℕ) : ℤ)) 5 = WeightFn.ofFinset ∅ := by
    ext x; rw [rightSplitWeight_apply, f235_apply, WeightFn.ofFinset_apply, Bool.eq_iff_iff]
    split_ifs <;> simp; omega
  have hL3 : leftSplitWeight f235 (5 + 1 - 2 * ((3 : ℕ) : ℤ)) = WeightFn.ofFinset ∅ := by
    ext x; rw [leftSplitWeight_apply, f235_apply, WeightFn.ofFinset_apply, Bool.eq_iff_iff]
    split_ifs <;> simp; omega
  have hR3 : rightSplitWeight f235 (5 + 1 - 2 * ((3 : ℕ) : ℤ)) 5 = example211Weight := by
    ext x; rw [rightSplitWeight_apply, f235_apply, example211Weight_apply, Bool.eq_iff_iff]
    split_ifs <;> simp <;> omega
  have hR1_card : (matchingSetStrictlyBounded (WeightFn.ofFinset ∅)
      (5 + 1 - 2 * ((1 : ℕ) : ℤ)) 5).card = 1 := by
    have hle : (matchingSetStrictlyBounded (WeightFn.ofFinset ∅)
        (5 + 1 - 2 * ((1 : ℕ) : ℤ)) 5).card ≤ (matchingSet (WeightFn.ofFinset ∅)).card :=
      Finset.card_le_card fun _ hg => (mem_matchingSetStrictlyBounded.mp hg).1
    have hmem : (⟨WeightFn.ofFinset ∅, rfl⟩ : WeightFn.OfRank _) ∈
        matchingSetStrictlyBounded (WeightFn.ofFinset ∅) (5 + 1 - 2 * ((1 : ℕ) : ℤ)) 5 := by
      rw [mem_matchingSetStrictlyBounded]
      refine ⟨self_mem_matchingSet _, CapDiagram.boundedStrictly_iff.mpr fun c hc => ?_⟩
      have h0 : (capDiagramOfWeight (WeightFn.ofFinset ∅)).caps.card = 0 := by
        rw [card_caps_capDiagramOfWeight, WeightFn.atypicality_ofFinset]; decide
      rw [Finset.card_eq_zero.mp h0] at hc; exact absurd hc (Finset.notMem_empty _)
    have hpos := Finset.card_pos.mpr ⟨_, hmem⟩
    rw [card_matchingSet_empty_main] at hle; omega
  have hR3_card : (matchingSetStrictlyBounded example211Weight
      (5 + 1 - 2 * ((3 : ℕ) : ℤ)) 5).card = 1 := by
    have himg : (matchingSetStrictlyBounded example211Weight 0 5).image (fun g => g.1.supp) =
        {{1, 3}} := by
      ext s; simp only [Finset.mem_image, Finset.mem_singleton]; constructor
      · rintro ⟨g, hg, rfl⟩
        obtain ⟨hgm, hstr⟩ := mem_matchingSetStrictlyBounded.mp hg
        have hsub : g.1.supp ∈ ({{2, 3}, {1, 3}, {0, 1}} : Finset (Finset ℤ)) :=
          example211_matchingSet_supp_eq ▸ Finset.mem_image_of_mem _ hgm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hsub
        rcases hsub with heq | heq | heq
        · exfalso
          have hcs : checkCapList [(2, 5), (3, 4)] = true := by decide
          have hcap := capDiagramOfWeight_ofFinset_eq_ofList [(2, 5), (3, 4)] hcs
          have hs : (([(2, 5), (3, 4)] : List (ℤ × ℤ)).map Prod.fst).toFinset = {2, 3} := by decide
          rw [hs, ← heq, WeightFn.ofFinset_supp] at hcap
          rw [hcap, CapDiagram.boundedStrictly_iff] at hstr
          have := (hstr ⟨2, 5, by omega⟩ (mem_caps_capDiagramOfList.mpr (by simp))).2
          dsimp at this; omega
        · exact heq
        · exfalso
          have h0 : (0 : ℤ) ∈ (capDiagramOfWeight g.1).startSet := by
            rw [startSet_capDiagramOfWeight, heq]; decide
          obtain ⟨c, hc, hcb⟩ := CapDiagram.mem_startSet.mp h0
          have := ((CapDiagram.boundedStrictly_iff.mp hstr) c hc).1; omega
      · rintro rfl
        have hcs : checkCapList [(1, 2), (3, 4)] = true := by decide
        have hs : (([(1, 2), (3, 4)] : List (ℤ × ℤ)).map Prod.fst).toFinset = {1, 3} := by decide
        have hcap := capDiagramOfWeight_ofFinset_eq_ofList [(1, 2), (3, 4)] hcs
        rw [hs] at hcap
        refine ⟨⟨WeightFn.ofFinset {1, 3}, by
            rw [WeightFn.atypicality_ofFinset, example211_atypicality]; decide⟩,
          mem_matchingSetStrictlyBounded.mpr ⟨mem_matchingSet.mpr ?_, ?_⟩,
          WeightFn.supp_ofFinset _⟩
        · rw [hcap, CapDiagram.matches_iff]; intro c hc
          have hmem' := mem_caps_capDiagramOfList.mp hc
          simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem'
          rcases hmem' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, example211Weight_apply]
        · rw [hcap, CapDiagram.boundedStrictly_iff]; intro c hc
          have hmem' := mem_caps_capDiagramOfList.mp hc
          simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem'
          rcases hmem' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    rw [show (5 : ℤ) + 1 - 2 * ((3 : ℕ) : ℤ) = 0 by norm_num, card_eq_card_image_supp_main, himg]
    decide
  rw [hbar, hL1, hR1, hL3, hR3, example211_matchingSet_card, hR1_card, hR3_card,
    card_matchingSet_empty_main]
  norm_num

private theorem f235_mem_of_list {s : Finset ℤ} (cs : List (ℤ × ℤ))
    (h1 : checkCapList cs = true) (h2 : (cs.map Prod.fst).toFinset = s)
    (h3 : s.card = 3)
    (h4 : cs.all (fun p => decide ((p.1 ∈ ({2, 3, 5} : Finset ℤ)) ≠
      (p.2 ∈ ({2, 3, 5} : Finset ℤ)))) = true) :
    s ∈ (matchingSet f235).image (fun g => g.1.supp) :=
  mem_image_supp_matchingSet_of_list cs h1 h2 (h3.trans f235_atypicality.symm)
    (by simpa [f235_apply] using h4)

private theorem f235_matchingSet_supp_eq :
    (matchingSet f235).image (fun g => g.1.supp) =
      {{2, 3, 5}, {2, 3, 4}, {1, 3, 5}, {0, 1, 5}, {0, 1, 3}, {1, 3, 4}, {0, 1, 4}} := by
  symm
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact f235_mem_of_list [(2, 7), (3, 4), (5, 6)]
        (by decide) (by decide) (by decide) (by decide)
    · exact f235_mem_of_list [(2, 7), (3, 6), (4, 5)]
        (by decide) (by decide) (by decide) (by decide)
    · exact f235_mem_of_list [(1, 2), (3, 4), (5, 6)]
        (by decide) (by decide) (by decide) (by decide)
    · exact f235_mem_of_list [(0, 3), (1, 2), (5, 6)]
        (by decide) (by decide) (by decide) (by decide)
    · exact f235_mem_of_list [(0, 5), (1, 2), (3, 4)]
        (by decide) (by decide) (by decide) (by decide)
    · exact f235_mem_of_list [(1, 2), (3, 6), (4, 5)]
        (by decide) (by decide) (by decide) (by decide)
    · exact f235_mem_of_list [(0, 3), (1, 2), (4, 5)]
        (by decide) (by decide) (by decide) (by decide)
  · rw [← card_eq_card_image_supp_main, f235_matchingSet_card]; decide

private theorem f235_matchingSetStrictlyBounded_zero_seven_card :
    (matchingSetStrictlyBounded f235 0 7).card = 2 := by
  have himg : (matchingSetStrictlyBounded f235 0 7).image (fun g => g.1.supp) =
      {{1, 3, 5}, {1, 3, 4}} := by
    ext s; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨g, hg, rfl⟩
      obtain ⟨hgm, hstr⟩ := mem_matchingSetStrictlyBounded.mp hg
      have hsub : g.1.supp ∈
          ({{2, 3, 5}, {2, 3, 4}, {1, 3, 5}, {0, 1, 5}, {0, 1, 3}, {1, 3, 4}, {0, 1, 4}} :
            Finset (Finset ℤ)) :=
        f235_matchingSet_supp_eq ▸ Finset.mem_image_of_mem _ hgm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hsub
      rcases hsub with heq | heq | heq | heq | heq | heq | heq
      · exfalso
        have hcs : checkCapList [(2, 7), (3, 4), (5, 6)] = true := by decide
        have hcap := capDiagramOfWeight_ofFinset_eq_ofList [(2, 7), (3, 4), (5, 6)] hcs
        have hs : (([(2, 7), (3, 4), (5, 6)] : List (ℤ × ℤ)).map Prod.fst).toFinset =
            {2, 3, 5} := by decide
        rw [hs, ← heq, WeightFn.ofFinset_supp] at hcap
        rw [hcap, CapDiagram.boundedStrictly_iff] at hstr
        have := (hstr ⟨2, 7, by omega⟩ (mem_caps_capDiagramOfList.mpr (by simp))).2
        dsimp at this; omega
      · exfalso
        have hcs : checkCapList [(2, 7), (3, 6), (4, 5)] = true := by decide
        have hcap := capDiagramOfWeight_ofFinset_eq_ofList [(2, 7), (3, 6), (4, 5)] hcs
        have hs : (([(2, 7), (3, 6), (4, 5)] : List (ℤ × ℤ)).map Prod.fst).toFinset =
            {2, 3, 4} := by decide
        rw [hs, ← heq, WeightFn.ofFinset_supp] at hcap
        rw [hcap, CapDiagram.boundedStrictly_iff] at hstr
        have := (hstr ⟨2, 7, by omega⟩ (mem_caps_capDiagramOfList.mpr (by simp))).2
        dsimp at this; omega
      · exact Or.inl heq
      · exfalso
        have h0 : (0 : ℤ) ∈ (capDiagramOfWeight g.1).startSet := by
          rw [startSet_capDiagramOfWeight, heq]; decide
        obtain ⟨c, hc, hcb⟩ := CapDiagram.mem_startSet.mp h0
        have := ((CapDiagram.boundedStrictly_iff.mp hstr) c hc).1; omega
      · exfalso
        have h0 : (0 : ℤ) ∈ (capDiagramOfWeight g.1).startSet := by
          rw [startSet_capDiagramOfWeight, heq]; decide
        obtain ⟨c, hc, hcb⟩ := CapDiagram.mem_startSet.mp h0
        have := ((CapDiagram.boundedStrictly_iff.mp hstr) c hc).1; omega
      · exact Or.inr heq
      · exfalso
        have h0 : (0 : ℤ) ∈ (capDiagramOfWeight g.1).startSet := by
          rw [startSet_capDiagramOfWeight, heq]; decide
        obtain ⟨c, hc, hcb⟩ := CapDiagram.mem_startSet.mp h0
        have := ((CapDiagram.boundedStrictly_iff.mp hstr) c hc).1; omega
    · rintro (rfl | rfl)
      · have hcs : checkCapList [(1, 2), (3, 4), (5, 6)] = true := by decide
        have hs : (([(1, 2), (3, 4), (5, 6)] : List (ℤ × ℤ)).map Prod.fst).toFinset =
            {1, 3, 5} := by decide
        have hcap := capDiagramOfWeight_ofFinset_eq_ofList [(1, 2), (3, 4), (5, 6)] hcs
        rw [hs] at hcap
        refine ⟨⟨WeightFn.ofFinset {1, 3, 5}, by
            rw [WeightFn.atypicality_ofFinset, f235_atypicality]; decide⟩,
          mem_matchingSetStrictlyBounded.mpr ⟨mem_matchingSet.mpr ?_, ?_⟩,
          WeightFn.supp_ofFinset _⟩
        · rw [hcap, CapDiagram.matches_iff]; intro c hc
          have hmem' := mem_caps_capDiagramOfList.mp hc
          simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem'
          rcases hmem' with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, f235_apply]
        · rw [hcap, CapDiagram.boundedStrictly_iff]; intro c hc
          have hmem' := mem_caps_capDiagramOfList.mp hc
          simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem'
          rcases hmem' with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      · have hcs : checkCapList [(1, 2), (3, 6), (4, 5)] = true := by decide
        have hs : (([(1, 2), (3, 6), (4, 5)] : List (ℤ × ℤ)).map Prod.fst).toFinset =
            {1, 3, 4} := by decide
        have hcap := capDiagramOfWeight_ofFinset_eq_ofList [(1, 2), (3, 6), (4, 5)] hcs
        rw [hs] at hcap
        refine ⟨⟨WeightFn.ofFinset {1, 3, 4}, by
            rw [WeightFn.atypicality_ofFinset, f235_atypicality]; decide⟩,
          mem_matchingSetStrictlyBounded.mpr ⟨mem_matchingSet.mpr ?_, ?_⟩,
          WeightFn.supp_ofFinset _⟩
        · rw [hcap, CapDiagram.matches_iff]; intro c hc
          have hmem' := mem_caps_capDiagramOfList.mp hc
          simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem'
          rcases hmem' with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, f235_apply]
        · rw [hcap, CapDiagram.boundedStrictly_iff]; intro c hc
          have hmem' := mem_caps_capDiagramOfList.mp hc
          simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem'
          rcases hmem' with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  rw [card_eq_card_image_supp_main, himg]; decide

/-- `|♭_{1/2} (2, 3, 5, 7)| = 7`. -/
theorem example215_matchingSetHalf_card (hr : 0 < example215Weight.atypicality) :
    (matchingSetHalf example215Weight hr).card = 7 := by
  rw [card_matchingSetHalf_eq example215Weight hr]
  have hbar : barWeight example215Weight hr = f235 := by
    ext x; rw [barWeight_apply, example215_maxCross hr, example215Weight_apply, f235_apply,
      Bool.eq_iff_iff]
    split_ifs <;> simp <;> omega
  rw [hbar, f235_matchingSet_card]

/-- `|♭_1 (2, 3, 5, 7)| = 7` (the row `M^7_6`). -/
theorem example215_matchingSetAt_one_card (hr : 0 < example215Weight.atypicality) :
    (matchingSetAt example215Weight hr 1).card = 7 := by
  have hmem : 1 ∈ potentialMoves example215Weight hr := by
    rw [example215_potentialMoves hr]; decide
  rw [card_matchingSetAt_eq example215Weight hr hmem, example215_maxCross hr]
  have hL : leftSplitWeight example215Weight (7 + 1 - 2 * ((1 : ℕ) : ℤ)) = f235 := by
    ext x; rw [leftSplitWeight_apply, example215Weight_apply, f235_apply, Bool.eq_iff_iff]
    split_ifs <;> simp <;> omega
  have hR : rightSplitWeight example215Weight (7 + 1 - 2 * ((1 : ℕ) : ℤ)) 7 =
      WeightFn.ofFinset ∅ := by
    ext x; rw [rightSplitWeight_apply, example215Weight_apply, WeightFn.ofFinset_apply,
      Bool.eq_iff_iff]
    split_ifs <;> simp; omega
  rw [hL, hR, f235_matchingSet_card]
  have hR_card : (matchingSetStrictlyBounded (WeightFn.ofFinset ∅)
      (7 + 1 - 2 * ((1 : ℕ) : ℤ)) 7).card = 1 := by
    have hle : (matchingSetStrictlyBounded (WeightFn.ofFinset ∅)
        (7 + 1 - 2 * ((1 : ℕ) : ℤ)) 7).card ≤ (matchingSet (WeightFn.ofFinset ∅)).card :=
      Finset.card_le_card fun _ hg => (mem_matchingSetStrictlyBounded.mp hg).1
    have hmem' : (⟨WeightFn.ofFinset ∅, rfl⟩ : WeightFn.OfRank _) ∈
        matchingSetStrictlyBounded (WeightFn.ofFinset ∅) (7 + 1 - 2 * ((1 : ℕ) : ℤ)) 7 := by
      rw [mem_matchingSetStrictlyBounded]
      refine ⟨self_mem_matchingSet _, CapDiagram.boundedStrictly_iff.mpr fun c hc => ?_⟩
      have h0 : (capDiagramOfWeight (WeightFn.ofFinset ∅)).caps.card = 0 := by
        rw [card_caps_capDiagramOfWeight, WeightFn.atypicality_ofFinset]; decide
      rw [Finset.card_eq_zero.mp h0] at hc; exact absurd hc (Finset.notMem_empty _)
    have hpos := Finset.card_pos.mpr ⟨_, hmem'⟩
    rw [card_matchingSet_empty_main] at hle; omega
  rw [hR_card, mul_one]

/-- `|♭_2 (2, 3, 5, 7)| = 3` (the row `M^7_4`). -/
theorem example215_matchingSetAt_two_card (hr : 0 < example215Weight.atypicality) :
    (matchingSetAt example215Weight hr 2).card = 3 := by
  have hmem : 2 ∈ potentialMoves example215Weight hr := by
    rw [example215_potentialMoves hr]; decide
  rw [card_matchingSetAt_eq example215Weight hr hmem, example215_maxCross hr]
  have hL : leftSplitWeight example215Weight (7 + 1 - 2 * ((2 : ℕ) : ℤ)) = example211Weight := by
    ext x; rw [leftSplitWeight_apply, example215Weight_apply, example211Weight_apply,
      Bool.eq_iff_iff]
    split_ifs <;> simp <;> omega
  have hR : rightSplitWeight example215Weight (7 + 1 - 2 * ((2 : ℕ) : ℤ)) 7 =
      WeightFn.ofFinset {5} := by
    ext x; rw [rightSplitWeight_apply, example215Weight_apply, WeightFn.ofFinset_apply,
      Bool.eq_iff_iff]
    split_ifs <;> simp <;> omega
  rw [hL, hR, example211_matchingSet_card, show (7 : ℤ) + 1 - 2 * ((2 : ℕ) : ℤ) = 4 by norm_num,
    card_matchingSetStrictlyBounded_singleton_five]

/-- `|♭_4 (2, 3, 5, 7)| = 2` (the row `M^7_0`). -/
theorem example215_matchingSetAt_four_card (hr : 0 < example215Weight.atypicality) :
    (matchingSetAt example215Weight hr 4).card = 2 := by
  have hmem : 4 ∈ potentialMoves example215Weight hr := by
    rw [example215_potentialMoves hr]; decide
  rw [card_matchingSetAt_eq example215Weight hr hmem, example215_maxCross hr]
  have hL : leftSplitWeight example215Weight (7 + 1 - 2 * ((4 : ℕ) : ℤ)) =
      WeightFn.ofFinset ∅ := by
    ext x; rw [leftSplitWeight_apply, example215Weight_apply, WeightFn.ofFinset_apply,
      Bool.eq_iff_iff]
    split_ifs <;> simp; omega
  have hR : rightSplitWeight example215Weight (7 + 1 - 2 * ((4 : ℕ) : ℤ)) 7 = f235 := by
    ext x; rw [rightSplitWeight_apply, example215Weight_apply, f235_apply, Bool.eq_iff_iff]
    split_ifs <;> simp <;> omega
  rw [hL, hR, card_matchingSet_empty_main, one_mul,
    show (7 : ℤ) + 1 - 2 * ((4 : ℕ) : ℤ) = 0 by norm_num,
    f235_matchingSetStrictlyBounded_zero_seven_card]

/-- `Example 2.15`: `|♭ (2, 3, 5, 7)| = 19`. -/
theorem example215_matchingSet_card : (matchingSet example215Weight).card = 19 := by
  have hr : 0 < example215Weight.atypicality := by rw [example215_atypicality]; decide
  rw [card_matchingSet_eq_sum example215Weight hr, example215_potentialMoves hr,
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 4} : Finset ℕ)),
    Finset.sum_pair (by decide : (2 : ℕ) ≠ 4),
    example215_matchingSetHalf_card hr, example215_matchingSetAt_one_card hr,
    example215_matchingSetAt_two_card hr, example215_matchingSetAt_four_card hr]
  norm_num

private theorem example215_mem_half (hr : 0 < example215Weight.atypicality) {s : Finset ℤ}
    (cs : List (ℤ × ℤ)) (h1 : checkCapList cs = true) (h2 : (cs.map Prod.fst).toFinset = s)
    (h3 : s.card = 4)
    (h4 : cs.all (fun p => decide ((p.1 ∈ ({2, 3, 5, 7} : Finset ℤ)) ≠
      (p.2 ∈ ({2, 3, 5, 7} : Finset ℤ)))) = true)
    (h5 : (7, 8) ∈ cs) :
    s ∈ (matchingSetHalf example215Weight hr).image (fun g => g.1.supp) :=
  mem_image_supp_matchingSetHalf_of_list hr cs h1 h2 (h3.trans example215_atypicality.symm)
    (by simpa [example215Weight_apply] using h4) (by rwa [example215_maxCross hr])

private theorem example215_mem_at (hr : 0 < example215Weight.atypicality) {i : ℕ} {s : Finset ℤ}
    (cs : List (ℤ × ℤ)) (h1 : checkCapList cs = true) (h2 : (cs.map Prod.fst).toFinset = s)
    (h3 : s.card = 4)
    (h4 : cs.all (fun p => decide ((p.1 ∈ ({2, 3, 5, 7} : Finset ℤ)) ≠
      (p.2 ∈ ({2, 3, 5, 7} : Finset ℤ)))) = true)
    (h5 : (8 - 2 * (i : ℤ), 7) ∈ cs) :
    s ∈ (matchingSetAt example215Weight hr i).image (fun g => g.1.supp) := by
  have heq : example215Weight.maxCross hr + 1 - 2 * (i : ℤ) = 8 - 2 * (i : ℤ) := by
    rw [example215_maxCross hr]; ring
  exact mem_image_supp_matchingSetAt_of_list hr cs h1 h2 (h3.trans example215_atypicality.symm)
    (by simpa [example215Weight_apply] using h4)
    (by rwa [heq, example215_maxCross hr])

/-- The 7 supports in `♭_{1/2} (2, 3, 5, 7)` (top row of the `Example 2.15` table). -/
theorem example215_matchingSetHalf_supp_eq (hr : 0 < example215Weight.atypicality) :
    (matchingSetHalf example215Weight hr).image (fun g => g.1.supp) =
      {{2, 3, 5, 7}, {2, 3, 4, 7}, {1, 3, 5, 7}, {0, 1, 5, 7},
        {0, 1, 3, 7}, {1, 3, 4, 7}, {0, 1, 4, 7}} := by
  symm
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact example215_mem_half hr [(2, 9), (3, 4), (5, 6), (7, 8)]
        (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact example215_mem_half hr [(2, 9), (3, 6), (4, 5), (7, 8)]
        (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact example215_mem_half hr [(1, 2), (3, 4), (5, 6), (7, 8)]
        (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact example215_mem_half hr [(0, 3), (1, 2), (5, 6), (7, 8)]
        (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact example215_mem_half hr [(0, 5), (1, 2), (3, 4), (7, 8)]
        (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact example215_mem_half hr [(1, 2), (3, 6), (4, 5), (7, 8)]
        (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact example215_mem_half hr [(0, 3), (1, 2), (4, 5), (7, 8)]
        (by decide) (by decide) (by decide) (by decide) (by decide)
  · rw [← card_eq_card_image_supp_main, example215_matchingSetHalf_card hr]; decide

/-- The 7 supports in `♭_1 (2, 3, 5, 7)` (the `M^7_6` row of the `Example 2.15` table). -/
theorem example215_matchingSetAt_one_supp_eq (hr : 0 < example215Weight.atypicality) :
    (matchingSetAt example215Weight hr 1).image (fun g => g.1.supp) =
      {{2, 3, 5, 6}, {2, 3, 4, 6}, {1, 3, 5, 6}, {0, 1, 5, 6},
        {0, 1, 3, 6}, {1, 3, 4, 6}, {0, 1, 4, 6}} := by
  symm
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact example215_mem_at hr [(2, 9), (3, 4), (5, 8), (6, 7)]
        (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact example215_mem_at hr [(2, 9), (3, 8), (4, 5), (6, 7)]
        (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact example215_mem_at hr [(1, 2), (3, 4), (5, 8), (6, 7)]
        (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact example215_mem_at hr [(0, 3), (1, 2), (5, 8), (6, 7)]
        (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact example215_mem_at hr [(0, 5), (1, 2), (3, 4), (6, 7)]
        (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact example215_mem_at hr [(1, 2), (3, 8), (4, 5), (6, 7)]
        (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact example215_mem_at hr [(0, 3), (1, 2), (4, 5), (6, 7)]
        (by decide) (by decide) (by decide) (by decide) (by decide)
  · rw [← card_eq_card_image_supp_main, example215_matchingSetAt_one_card hr]; decide

/-- The 3 supports in `♭_2 (2, 3, 5, 7)` (the `M^7_4` row of `Example 2.15`). -/
theorem example215_matchingSetAt_two_supp_eq (hr : 0 < example215Weight.atypicality) :
    (matchingSetAt example215Weight hr 2).image (fun g => g.1.supp) =
      {{2, 3, 4, 5}, {1, 3, 4, 5}, {0, 1, 4, 5}} := by
  symm
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · exact example215_mem_at hr [(2, 9), (3, 8), (4, 7), (5, 6)]
        (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact example215_mem_at hr [(1, 2), (3, 8), (4, 7), (5, 6)]
        (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact example215_mem_at hr [(0, 3), (1, 2), (4, 7), (5, 6)]
        (by decide) (by decide) (by decide) (by decide) (by decide)
  · rw [← card_eq_card_image_supp_main, example215_matchingSetAt_two_card hr]; decide

/-- The 2 supports in `♭_4 (2, 3, 5, 7)` (the `M^7_0` row of `Example 2.15`). -/
theorem example215_matchingSetAt_four_supp_eq (hr : 0 < example215Weight.atypicality) :
    (matchingSetAt example215Weight hr 4).image (fun g => g.1.supp) =
      {{0, 1, 3, 5}, {0, 1, 3, 4}} := by
  symm
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact example215_mem_at hr [(0, 7), (1, 2), (3, 4), (5, 6)]
        (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact example215_mem_at hr [(0, 7), (1, 2), (3, 6), (4, 5)]
        (by decide) (by decide) (by decide) (by decide) (by decide)
  · rw [← card_eq_card_image_supp_main, example215_matchingSetAt_four_card hr]; decide

/-- The complete list of all 19 supports in `♭ (2, 3, 5, 7)` (`Example 2.15`). -/
theorem example215_matchingSet_supp_eq :
    (matchingSet example215Weight).image (fun g => g.1.supp) =
      {{2, 3, 5, 7}, {2, 3, 4, 7}, {1, 3, 5, 7}, {0, 1, 5, 7},
        {0, 1, 3, 7}, {1, 3, 4, 7}, {0, 1, 4, 7},
       {2, 3, 5, 6}, {2, 3, 4, 6}, {1, 3, 5, 6}, {0, 1, 5, 6},
        {0, 1, 3, 6}, {1, 3, 4, 6}, {0, 1, 4, 6},
       {2, 3, 4, 5}, {1, 3, 4, 5}, {0, 1, 4, 5},
       {0, 1, 3, 5}, {0, 1, 3, 4}} := by
  classical
  have hr : 0 < example215Weight.atypicality := by rw [example215_atypicality]; decide
  rw [matchingSet_eq_union example215Weight hr, Finset.disjUnion_eq_union,
    Finset.disjiUnion_eq_biUnion, Finset.image_union,
    example215_potentialMoves hr, Finset.biUnion_insert, Finset.biUnion_insert,
    Finset.singleton_biUnion, Finset.image_union, Finset.image_union,
    example215_matchingSetHalf_supp_eq hr, example215_matchingSetAt_one_supp_eq hr,
    example215_matchingSetAt_two_supp_eq hr, example215_matchingSetAt_four_supp_eq hr]
  decide

/-- The weight `(0, 2, 3, 5)` does not belong to `♭ (2, 3, 5, 7)`. -/
theorem example215_not_mem_0235
    (hrank : (WeightFn.ofFinset {0, 2, 3, 5}).atypicality = example215Weight.atypicality) :
    (⟨WeightFn.ofFinset {0, 2, 3, 5}, hrank⟩ : WeightFn.OfRank example215Weight.atypicality) ∉
      matchingSet example215Weight := by
  intro hmem
  have hsub := Finset.mem_image_of_mem (fun g : WeightFn.OfRank _ => g.1.supp) hmem
  rw [example215_matchingSet_supp_eq, WeightFn.supp_ofFinset] at hsub
  revert hsub; decide

/-- The weight `(0, 2, 3, 4)` does not belong to `♭ (2, 3, 5, 7)`. -/
theorem example215_not_mem_0234
    (hrank : (WeightFn.ofFinset {0, 2, 3, 4}).atypicality = example215Weight.atypicality) :
    (⟨WeightFn.ofFinset {0, 2, 3, 4}, hrank⟩ : WeightFn.OfRank example215Weight.atypicality) ∉
      matchingSet example215Weight := by
  intro hmem
  have hsub := Finset.mem_image_of_mem (fun g : WeightFn.OfRank _ => g.1.supp) hmem
  rw [example215_matchingSet_supp_eq, WeightFn.supp_ofFinset] at hsub
  revert hsub; decide

/-- The weight `(0, 1, 3, 4)` belongs to `♭ (2, 3, 5, 7)` and arises via the legal move
`(1, 3, 4, 7) → (0, 1, 3, 4)` (`M^7_0`). -/
theorem example215_mem_0134_via_legalMove
    (hrank : (WeightFn.ofFinset {0, 1, 3, 4}).atypicality = example215Weight.atypicality) :
    (⟨WeightFn.ofFinset {0, 1, 3, 4}, hrank⟩ : WeightFn.OfRank example215Weight.atypicality) ∈
        matchingSet example215Weight ∧
      IsLegalMove (WeightFn.ofFinset {1, 3, 4, 7}) 0 7 ∧
      swapCross (WeightFn.ofFinset {1, 3, 4, 7}) 0 7 = WeightFn.ofFinset {0, 1, 3, 4} := by
  refine ⟨?_, ?_, ?_⟩
  · have hmem : ({0, 1, 3, 4} : Finset ℤ) ∈
        (matchingSet example215Weight).image (fun g => g.1.supp) := by
      rw [example215_matchingSet_supp_eq]; decide
    obtain ⟨g, hgm, hg_supp⟩ := Finset.mem_image.mp hmem
    have hge : g = ⟨WeightFn.ofFinset {0, 1, 3, 4}, hrank⟩ :=
      Subtype.ext (by rw [← g.1.ofFinset_supp, hg_supp])
    exact hge ▸ hgm
  · rw [isLegalMove_iff, isPotentialMove_iff, isBalanced_iff]
    simp only [WeightFn.ofFinset_apply]; decide
  · rw [swapCross_def, WeightFn.supp_ofFinset]; congr 1

end Papers.arxiv_2509_10868
