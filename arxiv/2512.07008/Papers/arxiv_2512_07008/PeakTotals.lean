module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Shattuck, "Combinatorial proofs of
   totals of some statistics on Catalan words", arXiv:2512.07008,
   https://arxiv.org/abs/2512.07008v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mark Shattuck,
"Combinatorial proofs of totals of some statistics on Catalan words",
arXiv:2512.07008 (v1), https://arxiv.org/abs/2512.07008v1.
Original paper copyright (c) 2025 Mark Shattuck, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv_2512_07008/README.md.
-/

public import Papers.arxiv_2512_07008.ValleyTotals

import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum

/-!
# Combinatorial Proofs of Peak Totals on Catalan Words (Table 1 Rows 3–4)

Formalization of Section 2.2 (Peaks: symmetric peaks and `ℓ`-peaks) of Mark Shattuck,
*"Combinatorial proofs of totals of some statistics on Catalan words"* (`arXiv:2512.07008v1`,
`Comb_proofs.tex`, lines 84–86 and 159–175), establishing Table 1 Rows 3–4:

- **Symmetric peaks (Table 1 Row 3)**: mirror-factor bijection
  `MarkedDyckPath n [U, U, D, D, U] ≃ StepPath (2 * n - 4) 2`, yielding
  `∑ w : CatalanWord n, w.symmetricLPeaks ℓ = (2 * n - 2 * ℓ - 2).choose (n - ℓ - 2)` and
  `∑ w : CatalanWord n, w.symmetricPeaks = ∑ k ∈ range (n - 2), (2 * k + 2).choose k`.
- **`ℓ`-peaks (Table 1 Row 4)**: insertion bijection for `MarkedDyckPath n [U, U, D, D]` and
  terminal-run bijection `{x : MarkedDyckPath n [U, U, D, D] // U ∉ x.right} ≃`
  `{w : StepPath (2 * n - 3) (-1) // -1 ≤ minPrefixHeight w.1}`, proving Eq. `(4)`,
  `∑ w : CatalanWord n, w.lPeaks ℓ = (2 * n - 2 * ℓ - 1).choose (n - ℓ - 2)`, and
  `∑ w : CatalanWord n, w.peaks = ∑ k ∈ Icc 1 (n - 2), (2 * k + 1).choose (k - 1)`.

## Main declarations

- `Papers.arxiv_2512_07008.markedSymmOnePeakEquivStepPath`, `card_markedDyckPath_UUDDU`,
  `sum_symmetricOnePeaks_eq`, `sum_symmetricLPeaks_eq_choose`, `sum_symmetricPeaks_eq`.
- `Papers.arxiv_2512_07008.markedUUDDEquivDyckProdFin`, `card_markedDyckPath_UUDD`,
  `terminalUUDDEquivStepPath`, `card_terminalUUDD`, `sum_onePeaks_eq`,
  `sum_lPeaks_eq_choose`, `sum_peaks_eq`.

## Source correspondence (`arXiv:2512.07008v1`, `Comb_proofs.tex`)

- Table 1 Row 3 & Section 2.2 (lines 84, 161–165): `markedSymmOnePeakEquivStepPath`,
  `card_markedDyckPath_UUDDU`, `sum_symmetricOnePeaks_eq`,
  `sum_symmetricLPeaks_eq_choose`, `sum_symmetricPeaks_eq`.
- Table 1 Row 4 & Section 2.2 (lines 86, 167–175; Eq. `(4)` `\eqref{ell-peake1}`):
  `markedUUDDEquivDyckProdFin`, `card_markedDyckPath_UUDD`, `terminalUUDDEquivStepPath`,
  `card_terminalUUDD`, `sum_onePeaks_eq`, `sum_lPeaks_eq_choose`, `sum_peaks_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset
open Combinatorics
open DyckStep (U D)

namespace Papers.arxiv_2512_07008

/-! ### Section 2.2 (Part 1): Symmetric Peaks (Table 1 Row 3) -/

/-- Mirror-factor bijection `MarkedDyckPath n [U, U, D, D, U] ≃ StepPath (2 * n - 4) 2`
(`3 ≤ n`), sending `π' u^2 d^2 u π'' ↦ r(π') u r(π'')`. -/
def markedSymmOnePeakEquivStepPath (n : ℕ) (hn : 3 ≤ n) :
    MarkedDyckPath n [U, U, D, D, U] ≃ StepPath (2 * n - 4) 2 :=
  let e1 : MarkedDyckPath n [U, U, D, D, U] ≃
      {x : MarkedDyckPath n [U, U, D, D, U] // (0 : ℤ) ≤ dyckHeight x.left} :=
    ⟨fun x ↦ ⟨x, x.dyckHeight_left_nonneg⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let e2 := markedDyckPathSubtypeEquiv n 0 [U, U, D, D, U] (by simp; omega)
  let e3 := markedFactorRightmostMinEquiv (2 * n - 5) 0 [U, U, D, D, U] (by simp)
  let e4 : {w : StepPath (2 * n - 5 + 1) (dyckHeight [U, U, D, D, U] + 1) //
      minPrefixHeight w.1 ≤ -(0 : ℤ)} ≃ StepPath (2 * n - 4) 2 :=
    ⟨fun w ↦ ⟨w.1.1, by have := w.1.2.1; omega, by have := w.1.2.2; simp at this ⊢; omega⟩,
      fun w ↦ ⟨⟨w.1, by have := w.2.1; omega, by have := w.2.2; simp; omega⟩,
        by dsimp only; exact (minPrefixHeight_le_zero w.1).trans (by decide)⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  Equiv.trans e1 (Equiv.trans e2 (Equiv.trans e3 e4))

/-- Cardinality of `MarkedDyckPath n [U, U, D, D, U]` (`3 ≤ n`). -/
theorem card_markedDyckPath_UUDDU (n : ℕ) (hn : 3 ≤ n) :
    Fintype.card (MarkedDyckPath n [U, U, D, D, U]) = (2 * n - 4).choose (n - 3) := by
  rw [Fintype.card_congr (markedSymmOnePeakEquivStepPath n hn),
    card_stepPath_eq_choose_down (abs_le.mpr ⟨by omega, by omega⟩) ⟨n - 3, by omega⟩]
  congr 1; omega

/-- Total number of symmetric `1`-peaks across `CatalanWord n` (`3 ≤ n`). -/
theorem sum_symmetricOnePeaks_eq (n : ℕ) (hn : 3 ≤ n) :
    ∑ w : CatalanWord n, w.symmetricLPeaks 1 = (2 * n - 4).choose (n - 3) := by
  simp_rw [CatalanWord.symmetricOnePeaks_eq_factorCount]
  rw [Equiv.sum_comp (catalanWordEquivDyck n)
    (fun p : {p : DyckWord // p.semilength = n} ↦ factorCount [U, U, D, D, U] p.1.toList),
    ← card_markedDyckPath_eq_sum, card_markedDyckPath_UUDDU n hn]

/-- Total number of symmetric `ℓ`-peaks across `CatalanWord n` (`1 ≤ ℓ`, `ℓ + 2 ≤ n`). -/
theorem sum_symmetricLPeaks_eq_choose (n ℓ : ℕ) (hℓ : 1 ≤ ℓ) (hn : ℓ + 2 ≤ n) :
    ∑ w : CatalanWord n, w.symmetricLPeaks ℓ = (2 * n - 2 * ℓ - 2).choose (n - ℓ - 2) := by
  rw [sum_symmetricLPeaks_eq hℓ, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : ℓ ≤ n) h),
    sum_symmetricOnePeaks_eq _ (by omega)]
  congr 1 <;> omega

/-- Total number of symmetric peaks across `CatalanWord n` equals
`∑ k ∈ range (n - 2), (2 * k + 2).choose k`. -/
theorem sum_symmetricPeaks_eq (n : ℕ) :
    ∑ w : CatalanWord n, w.symmetricPeaks =
      ∑ k ∈ Finset.range (n - 2), (2 * k + 2).choose k := by
  by_cases hn3 : 3 ≤ n
  · simp_rw [CatalanWord.symmetricPeaks_def]
    rw [Finset.sum_comm]
    have hsplit : ∑ ℓ ∈ Finset.Icc 1 n, ∑ w : CatalanWord n, w.symmetricLPeaks ℓ =
        ∑ ℓ ∈ Finset.Icc 1 (n - 2), ∑ w : CatalanWord n, w.symmetricLPeaks ℓ := by
      symm; refine Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.sub_le n 2))
        fun ℓ hmem hnot ↦ ?_
      refine Finset.sum_eq_zero fun w _ ↦ w.symmetricLPeaks_eq_zero_of_lt ?_
      simp only [Finset.mem_Icc] at hmem hnot; omega
    rw [hsplit]
    refine Finset.sum_bij (fun ℓ _ ↦ n - ℓ - 2)
      (fun ℓ hℓ ↦ Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hℓ).1; omega))
      (fun ℓ₁ hℓ₁ ℓ₂ hℓ₂ heq ↦ by simp only [Finset.mem_Icc] at hℓ₁ hℓ₂; omega)
      (fun k hk ↦ ⟨n - k - 2, Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hk; omega,
        by omega⟩, by have := Finset.mem_range.mp hk; omega⟩)
      (fun ℓ hℓ ↦ ?_)
    rcases Finset.mem_Icc.mp hℓ with ⟨hℓ1, hℓ2⟩
    rw [sum_symmetricLPeaks_eq_choose n ℓ hℓ1 (by omega)]
    congr 1; omega
  · have hzero : ∑ w : CatalanWord n, w.symmetricPeaks = 0 := by
      refine Finset.sum_eq_zero fun w _ ↦ Finset.sum_eq_zero fun ℓ hℓ ↦ ?_
      simp only [Finset.mem_Icc] at hℓ
      exact w.symmetricLPeaks_eq_zero_of_lt (by omega)
    rw [hzero, show n - 2 = 0 by omega, Finset.range_zero, Finset.sum_empty]

/-! ### Section 2.2 (Part 2): `ℓ`-Peaks (Table 1 Row 4) -/

/-- Insertion bijection `MarkedDyckPath n [U, U, D, D] ≃ D_{n-2} × Fin (2 * n - 3)` (`2 ≤ n`),
inserting `u^2 d^2` at any of the `2 * n - 3` vertices of a Dyck word of semilength `n - 2`. -/
def markedUUDDEquivDyckProdFin (n : ℕ) (hn : 2 ≤ n) :
    MarkedDyckPath n [U, U, D, D] ≃ {p : DyckWord // p.semilength = n - 2} × Fin (2 * n - 3) where
  toFun x :=
    have hx := isDyckList_middle_iff.mp x.isDyck
    have hlen := x.length_eq
    have hdy : IsDyckList (x.left ++ x.right) := by
      rw [isDyckList_iff_minPrefixHeight]
      simp only [dyckHeight_append, dyckHeight_cons_U, dyckHeight_cons_D, dyckHeight_nil,
        minPrefixHeight_append, minPrefixHeight_cons_U, minPrefixHeight_cons_D,
        minPrefixHeight_nil] at hx ⊢; omega
    let p : {p : DyckWord // p.semilength = n - 2} :=
      ⟨⟨x.left ++ x.right,
          by have h := ((isDyckList_def _).mp hdy).1; rw [dyckHeight_def] at h; omega,
          fun i ↦ by have h := ((isDyckList_def _).mp hdy).2 i; rw [dyckHeight_def] at h; omega⟩,
        by change (x.left ++ x.right).count U = n - 2
           have h1 := count_U_add_count_D (x.left ++ x.right)
           have h2 := ((isDyckList_def _).mp hdy).1; rw [dyckHeight_def] at h2
           simp only [List.length_append, List.length_cons, List.length_nil] at hlen h1; omega⟩
    have hk : x.left.length < 2 * n - 3 := by
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen; omega
    (p, ⟨x.left.length, hk⟩)
  invFun q :=
    have hp_len : q.1.1.toList.length = 2 * (n - 2) := by
      rw [← q.1.1.two_mul_semilength_eq_length, q.1.2]
    have hp := isDyckList_iff_minPrefixHeight.mp (isDyckList_toList q.1.1)
    have hsplit := List.take_append_drop q.2.1 q.1.1.toList
    ⟨q.1.1.toList.take q.2.1, q.1.1.toList.drop q.2.1,
      by rw [← hsplit] at hp
         simp only [dyckHeight_append, minPrefixHeight_append] at hp
         rw [isDyckList_middle_iff]
         simp only [dyckHeight_cons_U, dyckHeight_cons_D, dyckHeight_nil,
           minPrefixHeight_cons_U, minPrefixHeight_cons_D, minPrefixHeight_nil]
         have := minPrefixHeight_le_zero (q.1.1.toList.take q.2.1)
         have := minPrefixHeight_le_zero (q.1.1.toList.drop q.2.1); omega,
      by simp only [List.length_append, List.length_cons, List.length_nil, List.length_take,
           List.length_drop]; omega⟩
  left_inv x := by
    apply MarkedDyckPath.ext <;> [ (dsimp only; exact List.take_left);
                                   (dsimp only; exact List.drop_left) ]
  right_inv q := by
    have hp_len : q.1.1.toList.length = 2 * (n - 2) := by
      rw [← q.1.1.two_mul_semilength_eq_length, q.1.2]
    ext1
    · apply Subtype.ext; apply DyckWord.ext
      exact List.take_append_drop q.2.1 q.1.1.toList
    · exact Fin.ext (List.length_take_of_le (by omega))

/-- Cardinality of `MarkedDyckPath n [U, U, D, D]` (`2 ≤ n`). -/
theorem card_markedDyckPath_UUDD (n : ℕ) (hn : 2 ≤ n) :
    Fintype.card (MarkedDyckPath n [U, U, D, D]) = (2 * n - 3).choose (n - 2) := by
  rw [Fintype.card_congr (markedUUDDEquivDyckProdFin n hn), Fintype.card_prod,
    DyckWord.card_dyckWord_semilength_eq_catalan, Fintype.card_fin, Nat.mul_comm]
  have h1 : 2 * n - 3 = 2 * (n - 2) + 1 := by omega
  rw [h1, odd_mul_catalan_eq_choose (n - 2), ← Nat.choose_symm (by omega : n - 2 ≤ 2 * (n - 2) + 1)]
  congr 1; omega

/-- Splits a `List DyckStep` into `(leading_U_count, remaining_suffix)`. -/
def splitLeadingU : List DyckStep → ℕ × List DyckStep
  | U :: t => let p := splitLeadingU t; (p.1 + 1, p.2)
  | l => (0, l)

/-- Decomposition `l = List.replicate (splitLeadingU l).1 U ++ (splitLeadingU l).2`. -/
theorem splitLeadingU_spec (l : List DyckStep) :
    l = List.replicate (splitLeadingU l).1 U ++ (splitLeadingU l).2 ∧
      (∀ t, (splitLeadingU l).2 ≠ U :: t) := by
  induction l with
  | nil => simp [splitLeadingU]
  | cons s t ih =>
    cases s with
    | U =>
      simp only [splitLeadingU]
      refine ⟨?_, ih.2⟩
      rw [List.replicate_succ, List.cons_append]
      exact congrArg (U :: ·) ih.1
    | D => simp [splitLeadingU]

private theorem splitLeadingU_replicate_U_cons_D (j : ℕ) (r : List DyckStep) :
    splitLeadingU (List.replicate j U ++ D :: r) = (j, D :: r) := by
  induction j with | zero => rfl | succ j ih =>
    rw [List.replicate_succ, List.cons_append, splitLeadingU, ih]

/-- Any `List DyckStep` containing no `U` equals `List.replicate l.length D`. -/
theorem eq_replicate_D_of_U_not_mem {l : List DyckStep} (hU : U ∉ l) :
    l = List.replicate l.length D := by
  induction l with
  | nil => rfl
  | cons s t ih =>
    cases s with
    | U => exact absurd (List.mem_cons_self ..) hU
    | D =>
      simp only [List.mem_cons, reduceCtorEq, false_or] at hU
      rw [List.length_cons, List.replicate_succ]
      exact congrArg (D :: ·) (ih hU)

/-- Bijection (`α u^2 d^2 d^j ↦ u^j d r(α)`) between terminal marked `u^2 d^2` paths in
`MarkedDyckPath n [U, U, D, D]` and `StepPath (2 * n - 3) (-1)` staying in `{y ≥ -1}`
(`3 ≤ n`). -/
def terminalUUDDEquivStepPath (n : ℕ) (hn : 3 ≤ n) :
    {x : MarkedDyckPath n [U, U, D, D] // U ∉ x.right} ≃
      {w : StepPath (2 * n - 3) (-1) // -1 ≤ minPrefixHeight w.1} where
  toFun x :=
    have hx := isDyckList_middle_iff.mp x.1.isDyck
    have hlen := x.1.length_eq
    have hr := eq_replicate_D_of_U_not_mem x.2
    have hα_h : dyckHeight x.1.left = (x.1.right.length : ℤ) := by
      have hh := hx.1; rw [hr] at hh
      simp only [dyckHeight_cons_U, dyckHeight_cons_D, dyckHeight_nil,
        dyckHeight_replicate_D] at hh; omega
    have hα_m : minPrefixHeight x.1.left = 0 := hx.2.1
    ⟨⟨List.replicate x.1.right.length U ++ [D] ++ mirrorList x.1.left,
        by simp only [List.length_append, List.length_cons, List.length_nil,
             List.length_replicate, mirrorList_length] at hlen ⊢; omega,
        by simp [dyckHeight_replicate_U, hα_h]; omega⟩,
      by dsimp only
         simp only [minPrefixHeight_append, minPrefixHeight_replicate_U, dyckHeight_replicate_U,
           dyckHeight_append, minPrefixHeight_cons_D, minPrefixHeight_nil, dyckHeight_cons_D,
           dyckHeight_nil, minPrefixHeight_mirrorList, hα_m, hα_h]; omega⟩
  invFun w :=
    have hw_len := w.1.2.1
    have hw_h := w.1.2.2
    have hsp := splitLeadingU_spec w.1.1
    have hrem_cons : ∃ rα, (splitLeadingU w.1.1).2 = D :: rα := by
      cases hsnd : (splitLeadingU w.1.1).2 with
      | nil =>
        rw [hsnd, List.append_nil] at hsp
        have hdh := congrArg dyckHeight hsp.1
        rw [hw_h, dyckHeight_replicate_U] at hdh; omega
      | cons s rα =>
        cases s with
        | U => exact absurd hsnd (hsp.2 rα)
        | D => exact ⟨rα, rfl⟩
    let rα := (splitLeadingU w.1.1).2.tail
    let j := (splitLeadingU w.1.1).1
    have hw_eq : w.1.1 = List.replicate j U ++ [D] ++ rα := by
      rcases hrem_cons with ⟨r, hr⟩
      have hr' : rα = r := by simp only [rα, hr, List.tail_cons]
      rw [hr']; simpa only [j, hr, List.append_assoc, List.singleton_append] using hsp.1
    have hrα_h : dyckHeight rα = -(j : ℤ) := by
      have hdh := congrArg dyckHeight hw_eq
      rw [hw_h, dyckHeight_append, dyckHeight_append, dyckHeight_replicate_U] at hdh
      simp at hdh; omega
    have hrα_m : minPrefixHeight rα = -(j : ℤ) := by
      have hm := w.2; rw [hw_eq] at hm
      simp only [minPrefixHeight_append, minPrefixHeight_replicate_U, dyckHeight_replicate_U,
        dyckHeight_append, minPrefixHeight_cons_D, minPrefixHeight_nil,
        dyckHeight_cons_D, dyckHeight_nil] at hm
      have := minPrefixHeight_le_dyckHeight rα; omega
    ⟨⟨mirrorList rα, List.replicate j D,
        by rw [isDyckList_middle_iff]
           simp only [dyckHeight_mirrorList, minPrefixHeight_mirrorList, dyckHeight_cons_U,
             dyckHeight_cons_D, dyckHeight_nil, minPrefixHeight_cons_U, minPrefixHeight_cons_D,
             minPrefixHeight_nil, dyckHeight_replicate_D, minPrefixHeight_replicate_D,
             hrα_h, hrα_m]; omega,
        by have hlen_w := congrArg List.length hw_eq
           simp only [List.length_append, List.length_cons, List.length_nil,
             List.length_replicate, mirrorList_length] at hlen_w ⊢; omega⟩,
      by simp⟩
  left_inv x := by
    apply Subtype.ext; apply MarkedDyckPath.ext <;> dsimp only
    · rw [List.append_assoc, List.singleton_append, splitLeadingU_replicate_U_cons_D,
        List.tail_cons, mirrorList_mirrorList]
    · rw [List.append_assoc, List.singleton_append, splitLeadingU_replicate_U_cons_D,
        ← eq_replicate_D_of_U_not_mem x.2]
  right_inv w := by
    apply Subtype.ext; apply Subtype.ext; dsimp only
    have hsp := splitLeadingU_spec w.1.1
    cases hsnd : (splitLeadingU w.1.1).2 with
    | nil =>
      rw [hsnd, List.append_nil] at hsp
      have hdh := congrArg dyckHeight hsp.1
      rw [w.1.2.2, dyckHeight_replicate_U] at hdh; omega
    | cons s r =>
      cases s with
      | U => exact absurd hsnd (hsp.2 r)
      | D =>
        rw [List.length_replicate, mirrorList_mirrorList]
        simpa [hsnd, List.append_assoc] using hsp.1.symm

/-- Count of terminal `u^2 d^2` occurrences in Dyck paths of semilength `n` (`3 ≤ n`). -/
theorem card_terminalUUDD (n : ℕ) (hn : 3 ≤ n) :
    Fintype.card {x : MarkedDyckPath n [U, U, D, D] // U ∉ x.right} =
      (2 * n - 3).choose (n - 2) - (2 * n - 3).choose (n - 3) := by
  have hb1 : |(-1 : ℤ)| ≤ ↑(2 * n - 3) := by
    rw [abs_of_neg (by decide)]; zify [show 3 ≤ 2 * n by omega]; omega
  have hb2 : |(2 : ℤ) * (-1) - 2 - (-1)| ≤ ↑(2 * n - 3) := by
    rw [abs_of_neg (by decide)]; zify [show 3 ≤ 2 * n by omega]; omega
  have h1 := card_stepPath_eq_choose (k_down := n - 1) (k_up := n - 2) hb1
    (by zify [show 3 ≤ 2 * n by omega, show 1 ≤ n by omega]; omega)
    (by zify [show 3 ≤ 2 * n by omega, show 2 ≤ n by omega]; omega)
  have h2 := card_stepPath_eq_choose (k_down := n) (k_up := n - 3) hb2
    (by zify [show 3 ≤ 2 * n by omega]; omega)
    (by zify [show 3 ≤ 2 * n by omega, show 3 ≤ n by omega]; omega)
  rw [Fintype.card_congr (terminalUUDDEquivStepPath n hn),
    card_stepPath_le_minPrefixHeight (by decide) (by decide), h1, h2]

/-- Total number of `1`-peaks across `CatalanWord n` (`3 ≤ n`). -/
theorem sum_onePeaks_eq (n : ℕ) (hn : 3 ≤ n) :
    ∑ w : CatalanWord n, w.lPeaks 1 = (2 * n - 3).choose (n - 3) := by
  rw [onePeaks_eq_nonterminal_UUDD n]
  have hpart := Fintype.card_subtype_compl (fun x : MarkedDyckPath n [U, U, D, D] ↦ U ∈ x.right)
  change Fintype.card {x : MarkedDyckPath n [U, U, D, D] // U ∉ x.right} = _ at hpart
  have htot := card_markedDyckPath_UUDD n (by omega)
  have hterm := card_terminalUUDD n hn
  have hle : (2 * n - 3).choose (n - 3) ≤ (2 * n - 3).choose (n - 2) := by
    have hle' := card_stepPath_le_of_reflectBelow (a := 2 * n - 3) (b := -1) (c := -2)
      (by decide) (by decide)
    have hb1 : |(2 : ℤ) * (-2) - (-1)| ≤ ↑(2 * n - 3) := by
      rw [abs_of_neg (by decide)]; zify [show 3 ≤ 2 * n by omega]; omega
    have hb2 : |(-1 : ℤ)| ≤ ↑(2 * n - 3) := by
      rw [abs_of_neg (by decide)]; zify [show 3 ≤ 2 * n by omega]; omega
    have h1 := card_stepPath_eq_choose (k_down := n) (k_up := n - 3) hb1
      (by zify [show 3 ≤ 2 * n by omega]; omega)
      (by zify [show 3 ≤ 2 * n by omega, show 3 ≤ n by omega]; omega)
    have h2 := card_stepPath_eq_choose (k_down := n - 1) (k_up := n - 2) hb2
      (by zify [show 3 ≤ 2 * n by omega, show 1 ≤ n by omega]; omega)
      (by zify [show 3 ≤ 2 * n by omega, show 2 ≤ n by omega]; omega)
    rw [h1, h2] at hle'; exact hle'
  have hle2 : Fintype.card {x : MarkedDyckPath n [U, U, D, D] // U ∈ x.right} ≤
      (2 * n - 3).choose (n - 2) := htot ▸ Fintype.card_subtype_le _
  rw [htot, hterm] at hpart; omega

/-- Total number of `ℓ`-peaks across `CatalanWord n` (`1 ≤ ℓ`, `ℓ + 2 ≤ n`) equals
`(2 * n - 2 * ℓ - 1).choose (n - ℓ - 2)`. -/
theorem sum_lPeaks_eq_choose (n ℓ : ℕ) (hℓ : 1 ≤ ℓ) (hn : ℓ + 2 ≤ n) :
    ∑ w : CatalanWord n, w.lPeaks ℓ = (2 * n - 2 * ℓ - 1).choose (n - ℓ - 2) := by
  rw [sum_lPeaks_eq hℓ, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : ℓ ≤ n) h),
    sum_onePeaks_eq _ (by omega)]
  congr 1 <;> omega

/-- Total number of peaks of all positive widths across `CatalanWord n`. -/
theorem sum_peaks_eq (n : ℕ) :
    ∑ w : CatalanWord n, w.peaks =
      ∑ k ∈ Finset.Icc 1 (n - 2), (2 * k + 1).choose (k - 1) := by
  by_cases hn3 : 3 ≤ n
  · simp_rw [CatalanWord.peaks_def]
    rw [Finset.sum_comm]
    have hsplit : ∑ ℓ ∈ Finset.Icc 1 n, ∑ w : CatalanWord n, w.lPeaks ℓ =
        ∑ ℓ ∈ Finset.Icc 1 (n - 2), ∑ w : CatalanWord n, w.lPeaks ℓ := by
      symm; refine Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.sub_le n 2))
        fun ℓ hmem hnot ↦ ?_
      refine Finset.sum_eq_zero fun w _ ↦ w.lPeaks_eq_zero_of_lt ?_
      simp only [Finset.mem_Icc] at hmem hnot; omega
    rw [hsplit]
    refine Finset.sum_bij (fun ℓ _ ↦ n - ℓ - 1)
      (fun ℓ hℓ ↦ Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hℓ).2; omega,
        by have := (Finset.mem_Icc.mp hℓ).1; omega⟩)
      (fun ℓ₁ hℓ₁ ℓ₂ hℓ₂ heq ↦ by simp only [Finset.mem_Icc] at hℓ₁ hℓ₂; omega)
      (fun k hk ↦ ⟨n - k - 1, Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hk).2; omega,
        by have := (Finset.mem_Icc.mp hk).1; omega⟩, by have := (Finset.mem_Icc.mp hk).2; omega⟩)
      (fun ℓ hℓ ↦ ?_)
    rcases Finset.mem_Icc.mp hℓ with ⟨hℓ1, hℓ2⟩
    rw [sum_lPeaks_eq_choose n ℓ hℓ1 (by omega)]
    congr 1; omega
  · have hzero : ∑ w : CatalanWord n, w.peaks = 0 := by
      refine Finset.sum_eq_zero fun w _ ↦ Finset.sum_eq_zero fun ℓ hℓ ↦ ?_
      simp only [Finset.mem_Icc] at hℓ
      exact w.lPeaks_eq_zero_of_lt (by omega)
    rw [hzero, show n - 2 = 0 by omega, Finset.Icc_eq_empty (by omega), Finset.sum_empty]

end Papers.arxiv_2512_07008
