module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rogelio N. Lopez-Bonilla, Julian Allagan,
   Shawn M. Langley, Angel J. Clinton, "Golden Ratio Growth and Phase Transitions in Chromatic
   Counts of Circular Chord Graphs", arXiv:2509.05845, https://arxiv.org/abs/2509.05845.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2509_05845.BoundsAndTable
public import Papers.arxiv_2509_05845.OddClosedForm
public import Papers.arxiv_2509_05845.TransferMatrix

import PaperLib.Algebra.LinearRecurrence.Closure
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots

/-!
# Odd-Index Closed Forms, Trace Counterexamples, and Chromatic Phase Transitions

Synthesis of the transfer-matrix, spectral-factorization, and sparse dynamic-programming results for
generalized circular chord graphs $\mathcal{C}_n^{(3)}$: exact odd-$n$ `3`-coloring closed forms,
order-`7` spectral recurrences, golden-ratio asymptotics, the complete `30`-entry OEIS A383733 table
on `threeColorCount`, single-matrix power-trace counterexamples at `(k, q) = (3, 3)`, and the
unconditional chromatic phase-transition structure.

## Main declarations

- **Odd-$n$ closed form, asymptotics, recurrences, and OEIS A383733 table**:
  `Papers.arxiv_2509_05845.threeColorCount_odd_eq_closedFormSeq`,
  `Papers.arxiv_2509_05845.threeColorCount_odd_eq_closedForm`,
  `Papers.arxiv_2509_05845.threeColorCount_odd_eq_closedForm_real`,
  `Papers.arxiv_2509_05845.abs_threeColorCount_odd_sub_goldenRatio_pow_le`,
  `Papers.arxiv_2509_05845.isBigO_threeColorCount_odd_sub_goldenRatio_pow`,
  `Papers.arxiv_2509_05845.threeColorCount_odd_pos_of_nine_le`,
  `Papers.arxiv_2509_05845.abs_log_threeColorCount_odd_sub_le`,
  `Papers.arxiv_2509_05845.exists_abs_log_threeColorCount_odd_sub_le`,
  `Papers.arxiv_2509_05845.chromaticNumber_circularChordGraph_odd_of_nine_le`,
  `Papers.arxiv_2509_05845.chromaticNumber_circularChordGraph_three_trichotomy`,
  `Papers.arxiv_2509_05845.oddSpectralPoly`,
  `Papers.arxiv_2509_05845.isSolution_ofMonic_oddSpectralPoly_closedFormSeq_sub_two`,
  `Papers.arxiv_2509_05845.isSolution_ofMonic_mul_oddSpectralPoly_closedFormSeq`,
  `Papers.arxiv_2509_05845.threeColorCount_eq_oeisA383733Table`,
  `Papers.arxiv_2509_05845.threeColorCount_twenty`,
  `Papers.arxiv_2509_05845.natCard_coloring_circularChordGraph_twenty_three`.
- **Single-matrix trace counterexamples at `(k, q) = (3, 3)`**:
  `Papers.arxiv_2509_05845.not_exists_matrix_trace_pow_eq_threeColorCount_eventually`,
  `Papers.arxiv_2509_05845.not_exists_matrix_trace_pow_eq_threeColorCount`,
  `Papers.arxiv_2509_05845.not_exists_matrix_trace_pow_eq_threeColorCount_even_eventually`,
  `Papers.arxiv_2509_05845.not_exists_matrix_trace_pow_eq_threeColorCount_even`.
- **Chromatic phase transitions and unconditional Skolem–Mahler–Lech structure**:
  `Papers.arxiv_2509_05845.chromaticCount_eq_zero_iff_lt_chromaticNumber`,
  `Papers.arxiv_2509_05845.chromaticCount_pos_iff_chromaticNumber_le`,
  `Papers.arxiv_2509_05845.IsChromaticPhaseTransition`,
  `Papers.arxiv_2509_05845.isChromaticPhaseTransition_circularChordGraph_three`,
  `Papers.arxiv_2509_05845.not_isChromaticPhaseTransition_cycleGraph_three`,
  `Papers.arxiv_2509_05845.not_isChromaticPhaseTransition_cycleGraph_two`,
  `Papers.arxiv_2509_05845.not_isChromaticPhaseTransition_top`,
  `Papers.arxiv_2509_05845.threeColorZeroSet`,
  `Papers.arxiv_2509_05845.threeColorPosSet`,
  `Papers.arxiv_2509_05845.isSkolemZeroSet_threeColorZeroSet`,
  `Papers.arxiv_2509_05845.threeColorZeroSet_finite_or_contains_arithProg`,
  `Papers.arxiv_2509_05845.exists_odd_threeColorCount_pos`,
  `Papers.arxiv_2509_05845.infinite_odd_threeColorPosSet`,
  `Papers.arxiv_2509_05845.infinite_threeColorPosSet`,
  `Papers.arxiv_2509_05845.not_forall_four_dvd_threeColorCount_eq_zero`,
  `Papers.arxiv_2509_05845.exists_pos_threeColorCount_of_mod_four`,
  `Papers.arxiv_2509_05845.not_exists_mod_four_subset_threeColorZeroSet`.

## Source correspondence

Corresponds to `arXiv:2509.05845`, proved under standard Lean
axioms:
- Section 3 (`\label{thm:transfer_general}`, lines 125–231).
- Section 4 (`\label{def:phase-transition}`, lines 264–308).
- Section 5 (`\label{tab:results}`,
  lines 312–466).
- Section 6 (`\label{tab:airline-banks}`, lines 470–620).

## Formalization Notes

1. At `(k, q) = (3, 3)`, no single complex matrix $A$ satisfies
   $P(\mathcal{C}_n^{(3)}, 3) = \mathrm{tr}(A^n)$ for all $n > 6$
   (`not_exists_matrix_trace_pow_eq_threeColorCount`): odd-index golden-ratio growth forces a root
   of modulus $\ge \varphi$, whose square in $A^2$ contradicts the even-index bound
   $O(17^{m/3}) = o(\varphi^{2m})$. Similarly, no complex matrix $A$ satisfies
   $P(\mathcal{C}_{2m}^{(3)}, 3) = \mathrm{tr}(A^m)$ for all $m \ge 3$
   (`not_exists_matrix_trace_pow_eq_threeColorCount_even`), because the eigenvalue $-1$ of
   `pairedShiftMatrix 3 3` enters the twisted trace $\mathrm{tr}(J M^m)$ with net multiplicity $-1$.
2. Because `isCFinite_threeColorCount_add_six` holds unconditionally without a single-matrix power
   trace, all three conclusions of `\label{cor:phase-transition}` hold unconditionally rather than
   under a vacuous single-matrix hypothesis.
3. In `\label{tab:comparison}` (line 617), $\chi(\mathcal{C}_n^{(3)}) \in \{3, 4\}$ holds for
   $n \not\equiv 2 \pmod{4}$ (`n ≥ 6`), whereas $\chi(\mathcal{C}_n^{(3)}) = 2$ for
   $n \equiv 2 \pmod{4}$ (`chromaticNumber_circularChordGraph_three_trichotomy`).
-/

public section

namespace Papers.arxiv_2509_05845

open SimpleGraph Polynomial Asymptotics

/-! ### Odd-Index Closed Form, Order-7 Recurrence, and OEIS A383733 Table -/

section OddClosedFormAndTable

/-- For odd `n ≥ 5`, `threeColorCount n` equals `closedFormSeq n`. -/
theorem threeColorCount_odd_eq_closedFormSeq {n : ℕ} (hn : Odd n) (h5 : 5 ≤ n) :
    threeColorCount n = closedFormSeq n := by
  rw [threeColorCount_eq_chromaticCount, chromaticCount_eq_trace_of_odd hn (by omega) (by omega),
    trace_singleWindowMatrix_three_three_pow_eq_closedFormSeq]

/-- Exact integer closed form for `threeColorCount n` on all odd
`n ≥ 5`. -/
theorem threeColorCount_odd_eq_closedForm {n : ℕ} (hn : Odd n) (h5 : 5 ≤ n) :
    threeColorCount n =
      (Nat.lucas n : ℤ) + (if 3 ∣ n then 2 else -1) + 2 * cubicSeq n + 2 := by
  rw [threeColorCount_odd_eq_closedFormSeq hn h5, closedFormSeq_def]

/-- Exact real closed form
`P(C_n^{(3)}, 3) = L_n + 2 cos(2πn/3) + 2 s_n + 2` for all odd `n ≥ 5`. -/
theorem threeColorCount_odd_eq_closedForm_real {n : ℕ} (hn : Odd n) (h5 : 5 ≤ n) :
    (threeColorCount n : ℝ) =
      (Nat.lucas n : ℝ) + 2 * Real.cos (2 * Real.pi * (n : ℝ) / 3) +
        2 * (cubicSeq n : ℝ) + 2 := by
  rw [threeColorCount_eq_chromaticCount, chromaticCount_eq_trace_of_odd hn (by omega) (by omega),
    trace_singleWindowMatrix_three_three_pow_real]

/-- Quantitative golden-ratio asymptotic bound for odd `n ≥ 5`:
`|threeColorCount n - φ ^ n| ≤ 11 * ρ ^ n`. -/
theorem abs_threeColorCount_odd_sub_goldenRatio_pow_le {n : ℕ} (hn : Odd n) (h5 : 5 ≤ n) :
    |(threeColorCount n : ℝ) - Real.goldenRatio ^ n| ≤ 11 * Real.supergoldenRatio ^ n := by
  rw [threeColorCount_odd_eq_closedFormSeq hn h5]
  exact abs_closedFormSeq_sub_goldenRatio_pow_le n

/-- Along odd indices `n = 2 * k + 1`, `P(C_{2k+1}^{(3)}, 3) - φ^{2k+1} = O(ρ^{2k+1})` as
`k → ∞`. -/
theorem isBigO_threeColorCount_odd_sub_goldenRatio_pow :
    (fun k : ℕ ↦ (threeColorCount (2 * k + 1) : ℝ) - Real.goldenRatio ^ (2 * k + 1))
      =O[Filter.atTop] (fun k : ℕ ↦ Real.supergoldenRatio ^ (2 * k + 1)) := by
  refine Asymptotics.IsBigO.of_bound 11 (Filter.eventually_atTop.mpr ⟨2, fun k hk ↦ ?_⟩)
  have hpos : 0 ≤ Real.supergoldenRatio ^ (2 * k + 1) :=
    pow_nonneg Real.supergoldenRatio_pos.le _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hpos]
  exact abs_threeColorCount_odd_sub_goldenRatio_pow_le ⟨k, rfl⟩ (by omega)

/-- For every odd `n ≥ 9`, `threeColorCount n > 0`. -/
theorem threeColorCount_odd_pos_of_nine_le {n : ℕ} (hn : Odd n) (h9 : 9 ≤ n) :
    0 < threeColorCount n := by
  rw [threeColorCount_odd_eq_closedFormSeq hn (by omega)]
  exact closedFormSeq_pos_of_nine_le h9

/-- Explicit logarithmic slope bound `|log P(C_n^{(3)}, 3) - n log φ| ≤ log 12` for all odd
`n ≥ 9`. -/
theorem abs_log_threeColorCount_odd_sub_le {n : ℕ} (hn : Odd n) (h9 : 9 ≤ n) :
    |Real.log (threeColorCount n : ℝ) - (n : ℝ) * Real.log Real.goldenRatio| ≤ Real.log 12 := by
  rw [threeColorCount_odd_eq_closedFormSeq hn (by omega)]
  exact abs_log_closedFormSeq_sub_le h9

/-- Uniform `O(1)` logarithmic deviation `log P(C_n^{(3)}, 3) = n log φ + O(1)` along odd `n ≥
9`. -/
theorem exists_abs_log_threeColorCount_odd_sub_le :
    ∃ C > 0, ∀ n ≥ 9, Odd n →
      |Real.log (threeColorCount n : ℝ) - (n : ℝ) * Real.log Real.goldenRatio| ≤ C :=
  ⟨Real.log 12, Real.log_pos (by norm_num),
    fun _ h9 hn ↦ abs_log_threeColorCount_odd_sub_le hn h9⟩

/-- For every odd `n ≥ 9`, `circularChordGraph n 3` has chromatic number `3`. -/
theorem chromaticNumber_circularChordGraph_odd_of_nine_le {n : ℕ} (hn : Odd n) (h9 : 9 ≤ n) :
    (circularChordGraph n 3).chromaticNumber = 3 := by
  have hne : NeZero n := ⟨by omega⟩
  have hcol3 : (circularChordGraph n 3).Colorable 3 :=
    PaperLib.SimpleGraph.colorable_iff_eval_chromaticPolynomial_pos.mpr (by
      rw [Nat.cast_ofNat, ← threeColorCount_def]; exact threeColorCount_odd_pos_of_nine_le hn h9)
  rw [show (3 : ℕ∞) = (2 : ℕ) + 1 by norm_num, chromaticNumber_eq_iff_colorable_not_colorable]
  exact ⟨hcol3, not_colorable_two_circularChordGraph_of_odd (by omega) hn⟩

/-- Exact chromatic-number classification for `circularChordGraph n 3` on `n ≥ 6`
(resolving `\label{tab:comparison}`, line 617):
`χ = 2` iff `n ≡ 2 [MOD 4]`, `χ = 3` iff `¬ (n ≡ 2 [MOD 4])` and `threeColorCount n > 0`, and
`χ = 4` iff `threeColorCount n = 0`. -/
theorem chromaticNumber_circularChordGraph_three_trichotomy {n : ℕ} (hn : 6 ≤ n) :
    (circularChordGraph n 3).chromaticNumber =
      if n ≡ 2 [MOD 4] then 2 else if 0 < threeColorCount n then 3 else 4 := by
  have hne : NeZero n := ⟨by omega⟩
  split_ifs with hmod hpos
  · exact chromaticNumber_circularChordGraph_eq_two_of_mod_four hmod (by decide)
  · have hcol3 : (circularChordGraph n 3).Colorable 3 :=
      PaperLib.SimpleGraph.colorable_iff_eval_chromaticPolynomial_pos.mpr
        (by rw [Nat.cast_ofNat, ← threeColorCount_def]; exact hpos)
    have hnot2 : ¬ (circularChordGraph n 3).Colorable 2 := by
      by_cases hodd : Odd n
      · exact not_colorable_two_circularChordGraph_of_odd (by omega) hodd
      · have hev : Even n := Nat.not_odd_iff_even.mp hodd
        have h4 : 4 ∣ n := by
          rw [Nat.ModEq] at hmod; obtain ⟨k, rfl⟩ := hev; omega
        exact not_colorable_two_circularChordGraph_of_four_dvd (by omega) h4
    rw [show (3 : ℕ∞) = (2 : ℕ) + 1 by norm_num, chromaticNumber_eq_iff_colorable_not_colorable]
    exact ⟨hcol3, hnot2⟩
  · have hnonneg : 0 ≤ threeColorCount n := by
      rw [threeColorCount_def]; exact PaperLib.SimpleGraph.eval_chromaticPolynomial_nonneg _ 3
    have hzero : threeColorCount n = 0 := by omega
    have hnot3 : ¬ (circularChordGraph n 3).Colorable 3 :=
      PaperLib.SimpleGraph.not_colorable_iff_eval_chromaticPolynomial_eq_zero.mpr
        (by rw [Nat.cast_ofNat, ← threeColorCount_def]; exact hzero)
    rw [show (4 : ℕ∞) = (3 : ℕ) + 1 by norm_num, chromaticNumber_eq_iff_colorable_not_colorable]
    exact ⟨circularChordGraph_three_colorable_four hn, hnot3⟩

/-- Monic degree-`7` polynomial `(X^2 - X - 1)(X^2 + X + 1)(X^3 + X^2 + 1)` governing the
non-unit spectral part `L_n + 2 cos(2πn/3) + 2 s_n` of the odd-$n$ closed form. -/
noncomputable def oddSpectralPoly : ℤ[X] :=
  (X ^ 2 - X - 1) * (X ^ 2 + X + 1) * (X ^ 3 + X ^ 2 + 1)

/-- Unfolding lemma for `oddSpectralPoly`. -/
theorem oddSpectralPoly_def :
    oddSpectralPoly = (X ^ 2 - X - 1) * (X ^ 2 + X + 1) * (X ^ 3 + X ^ 2 + 1) := by rfl

private lemma monic_goldPoly : (X ^ 2 - X - 1 : ℤ[X]).Monic := by
  rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc]
  exact monic_X_pow_add (by compute_degree!)

private lemma monic_cyc3Poly : (X ^ 2 + X + 1 : ℤ[X]).Monic := by
  rw [add_assoc]; exact monic_X_pow_add (by compute_degree!)

private lemma monic_cub3Poly : (X ^ 3 + X ^ 2 + 1 : ℤ[X]).Monic := by
  rw [add_assoc]; exact monic_X_pow_add (by compute_degree!)

/-- `oddSpectralPoly` is monic over `ℤ`. -/
theorem monic_oddSpectralPoly : oddSpectralPoly.Monic :=
  (monic_goldPoly.mul monic_cyc3Poly).mul monic_cub3Poly

/-- `oddSpectralPoly` has degree `7`. -/
@[simp]
theorem natDegree_oddSpectralPoly : oddSpectralPoly.natDegree = 7 := by
  rw [oddSpectralPoly_def, (monic_goldPoly.mul monic_cyc3Poly).natDegree_mul monic_cub3Poly,
    monic_goldPoly.natDegree_mul monic_cyc3Poly]
  have d1 : (X ^ 2 - X - 1 : ℤ[X]).natDegree = 2 := by compute_degree!
  have d2 : (X ^ 2 + X + 1 : ℤ[X]).natDegree = 2 := by compute_degree!
  have d3 : (X ^ 3 + X ^ 2 + 1 : ℤ[X]).natDegree = 3 := by compute_degree!
  omega

/-- The non-unit spectral part `n ↦ closedFormSeq n - 2` satisfies the order-`7` homogeneous
linear recurrence `LinearRecurrence.ofMonic oddSpectralPoly` (`\label{tab:comparison}`, line 617).
-/
theorem isSolution_ofMonic_oddSpectralPoly_closedFormSeq_sub_two :
    (LinearRecurrence.ofMonic oddSpectralPoly).IsSolution (fun n ↦ closedFormSeq n - 2) := by
  have hluc : (LinearRecurrence.ofMonic (X ^ 2 - X - 1 : ℤ[X])).IsSolution
      (fun n ↦ (Nat.lucas n : ℤ)) := by
    rw [LinearRecurrence.isSolution_ofMonic_iff monic_goldPoly]; ext n
    simp [pow_two, Nat.lucas_add_two]
  have hcyc : (LinearRecurrence.ofMonic (X ^ 2 + X + 1 : ℤ[X])).IsSolution
      (fun n ↦ if 3 ∣ n then (2 : ℤ) else -1) := by
    rw [LinearRecurrence.isSolution_ofMonic_iff monic_cyc3Poly]; ext n
    simp only [map_add, map_pow, aeval_X, map_one, LinearMap.add_apply, Pi.add_apply,
      LinearRecurrence.funLeft_succ_pow_apply, LinearMap.funLeft_apply, one_apply_eq_self,
      Pi.zero_apply]
    rcases (show n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 by omega) with h | h | h <;>
      { have h0 : (3 ∣ n) ↔ n % 3 = 0 := Nat.dvd_iff_mod_eq_zero
        have h1 : (3 ∣ n + 1) ↔ (n + 1) % 3 = 0 := Nat.dvd_iff_mod_eq_zero
        have h2 : (3 ∣ n + 2) ↔ (n + 2) % 3 = 0 := Nat.dvd_iff_mod_eq_zero
        simp only [h0, h1, h2]; split_ifs <;> omega }
  have hcub : (LinearRecurrence.ofMonic (X ^ 3 + X ^ 2 + 1 : ℤ[X])).IsSolution
      (fun n ↦ 2 * cubicSeq n) := by
    rw [LinearRecurrence.isSolution_ofMonic_iff monic_cub3Poly]; ext n
    simp only [map_add, map_pow, aeval_X, map_one, LinearMap.add_apply, Pi.add_apply,
      LinearRecurrence.funLeft_succ_pow_apply, one_apply_eq_self, Pi.zero_apply,
      cubicSeq_add_three]
    ring
  have h12 := LinearRecurrence.isSolution_ofMonic_mul_add hluc hcyc
  rw [LinearRecurrence.charPoly_ofMonic monic_goldPoly,
    LinearRecurrence.charPoly_ofMonic monic_cyc3Poly] at h12
  have h123 := LinearRecurrence.isSolution_ofMonic_mul_add h12 hcub
  rw [LinearRecurrence.charPoly_ofMonic (monic_goldPoly.mul monic_cyc3Poly),
    LinearRecurrence.charPoly_ofMonic monic_cub3Poly, ← oddSpectralPoly_def] at h123
  convert h123 using 1; ext n; rw [closedFormSeq_def]; simp

/-- `closedFormSeq` satisfies the order-`8` homogeneous linear recurrence with characteristic
polynomial `(X - 1) * oddSpectralPoly`. -/
theorem isSolution_ofMonic_mul_oddSpectralPoly_closedFormSeq :
    (LinearRecurrence.ofMonic ((X - 1) * oddSpectralPoly)).IsSolution closedFormSeq := by
  have hX1 : (X - 1 : ℤ[X]).Monic := by simpa using monic_X_sub_C (1 : ℤ)
  have hconst : (LinearRecurrence.ofMonic (X - 1 : ℤ[X])).IsSolution (fun _ : ℕ ↦ (2 : ℤ)) := by
    rw [LinearRecurrence.isSolution_ofMonic_iff hX1]; ext n; simp
  have h := LinearRecurrence.isSolution_ofMonic_mul_add hconst
    isSolution_ofMonic_oddSpectralPoly_closedFormSeq_sub_two
  rw [LinearRecurrence.charPoly_ofMonic hX1,
    LinearRecurrence.charPoly_ofMonic monic_oddSpectralPoly] at h
  convert h using 1; ext n; simp

/-- Exact verification of all `30` entries of OEIS A383733 (`\label{tab:results}`, `6 ≤ n ≤ 35`)
directly on `threeColorCount`. -/
theorem threeColorCount_eq_oeisA383733Table (i : Fin 30) :
    threeColorCount (i.val + 6) = oeisA383733Table i := by
  rcases Nat.even_or_odd' i.val with ⟨k, hk | hk⟩
  · have hk15 : k < 15 := by omega
    have hi : i = ⟨2 * k, by omega⟩ := Fin.ext hk
    rw [hk, show 2 * k + 6 = 2 * (k + 3) by omega, threeColorCount_eq_chromaticCount,
      chromaticCount_two_mul_eq_trace (by omega) (by omega), hi]
    exact pairedWindowTrace_even_table ⟨k, hk15⟩
  · have hk15 : k < 15 := by omega
    have hi : i = ⟨2 * k + 1, by omega⟩ := Fin.ext hk
    rw [hk, show 2 * k + 1 + 6 = 2 * k + 7 by omega, threeColorCount_eq_chromaticCount,
      chromaticCount_eq_trace_of_odd ⟨k + 3, by omega⟩ (by omega) (by omega), hi]
    exact singleWindowTrace_odd_table ⟨k, hk15⟩

theorem threeColorCount_six : threeColorCount 6 = 42 := by
  rw [threeColorCount_eq_oeisA383733Table ⟨0, by omega⟩, oeisA383733Table_def]; decide

theorem threeColorCount_seven : threeColorCount 7 = 0 := by
  rw [threeColorCount_eq_oeisA383733Table ⟨1, by omega⟩, oeisA383733Table_def]; decide

theorem threeColorCount_eight : threeColorCount 8 = 0 := by
  rw [threeColorCount_eq_oeisA383733Table ⟨2, by omega⟩, oeisA383733Table_def]; decide

theorem threeColorCount_nine : threeColorCount 9 = 18 := by
  rw [threeColorCount_eq_oeisA383733Table ⟨3, by omega⟩, oeisA383733Table_def]; decide

theorem threeColorCount_eleven : threeColorCount 11 = 66 := by
  rw [threeColorCount_eq_oeisA383733Table ⟨5, by omega⟩, oeisA383733Table_def]; decide

theorem threeColorCount_twelve : threeColorCount 12 = 0 := by
  rw [threeColorCount_eq_oeisA383733Table ⟨6, by omega⟩, oeisA383733Table_def]; decide

theorem threeColorCount_sixteen : threeColorCount 16 = 0 := by
  rw [threeColorCount_eq_oeisA383733Table ⟨10, by omega⟩, oeisA383733Table_def]; decide

theorem threeColorCount_twenty : threeColorCount 20 = 120 := by
  rw [threeColorCount_eq_oeisA383733Table ⟨14, by omega⟩, oeisA383733Table_def]; decide

theorem threeColorCount_twenty_four : threeColorCount 24 = 2496 := by
  rw [threeColorCount_eq_oeisA383733Table ⟨18, by omega⟩, oeisA383733Table_def]; decide

theorem threeColorCount_twenty_eight : threeColorCount 28 = 22008 := by
  rw [threeColorCount_eq_oeisA383733Table ⟨22, by omega⟩, oeisA383733Table_def]; decide

theorem threeColorCount_thirty_two : threeColorCount 32 = 169536 := by
  rw [threeColorCount_eq_oeisA383733Table ⟨26, by omega⟩, oeisA383733Table_def]; decide

theorem threeColorCount_thirty_five : threeColorCount 35 = 19341210 := by
  rw [threeColorCount_eq_oeisA383733Table ⟨29, by omega⟩, oeisA383733Table_def]; decide

/-- There are exactly `120` conflict-free `3`-gate schedules for `circularChordGraph 20 3`
(Section 6, line 472). -/
theorem natCard_coloring_circularChordGraph_twenty_three :
    Nat.card ((circularChordGraph 20 3).Coloring (Fin 3)) = 120 := by
  have h := threeColorCount_twenty
  rw [threeColorCount_eq_chromaticCount, chromaticCount_eq_natCard] at h
  exact_mod_cast h

end OddClosedFormAndTable

/-! ### Single-Matrix Power-Trace Counterexamples at `(k, q) = (3, 3)` -/

section TraceCounterexamples

private lemma multiset_sum_map_eq_count_smul_complex {s : Multiset ℂ} {f : ℂ → ℂ} {μ : ℂ}
    (hf : ∀ ν ∈ s, ν ≠ μ → f ν = 0) :
    (s.map f).sum = s.count μ • f μ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have iht := ih fun ν hν ↦ hf ν (Multiset.mem_cons_of_mem hν)
    by_cases ha : a = μ
    · subst ha
      rw [Multiset.map_cons, Multiset.sum_cons, iht, Multiset.count_cons_self,
        add_smul, one_smul, add_comm]
    · rw [Multiset.map_cons, Multiset.sum_cons, hf a (Multiset.mem_cons_self a t) ha,
        zero_add, iht, Multiset.count_cons_of_ne (Ne.symm ha)]

private lemma sq_mem_charpoly_roots_sq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) {μ : ℂ}
    (hμ : μ ∈ A.charpoly.roots) : μ ^ 2 ∈ (A ^ 2).charpoly.roots := by
  let P : ℂ[X] := (A ^ 2).charpoly
  have hAs : A.charpoly.Splits := IsAlgClosed.splits A.charpoly
  let S : Finset ℂ := A.charpoly.roots.toFinset.erase μ
  let R : ℂ[X] := ∏ η ∈ S, (X - C η)
  have haeval : Polynomial.aeval A (R * P.comp (X ^ 2)) = 0 := by
    rw [map_mul, aeval_comp, map_pow, aeval_X, Matrix.aeval_self_charpoly, mul_zero]
  have htr : (Polynomial.aeval A (R * P.comp (X ^ 2))).trace = 0 := by
    rw [haeval, Matrix.trace_zero]
  rw [Matrix.trace_aeval_eq_sum_roots_charpoly_of_splits hAs,
    multiset_sum_map_eq_count_smul_complex (μ := μ)] at htr
  · rw [nsmul_eq_mul, eval_mul, eval_comp, eval_pow, eval_X] at htr
    have hcnt : (A.charpoly.roots.count μ : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Multiset.count_pos.mpr hμ).ne'
    have hR : R.eval μ ≠ 0 := by
      rw [eval_prod]; refine Finset.prod_ne_zero_iff.mpr fun η hη ↦ ?_
      rw [eval_sub, eval_X, eval_C, sub_ne_zero]; exact (Finset.ne_of_mem_erase hη).symm
    have hP0 : P.eval (μ ^ 2) = 0 := by
      rcases mul_eq_zero.mp htr with h | h
      · exact absurd h hcnt
      · exact (mul_eq_zero.mp h).resolve_left hR
    exact (Polynomial.mem_roots (A ^ 2).charpoly_monic.ne_zero).mpr hP0
  · intro η hη hημ
    have hηS : η ∈ S := Finset.mem_erase.mpr ⟨hημ, Multiset.mem_toFinset.mpr hη⟩
    rw [eval_mul, eval_prod, Finset.prod_eq_zero hηS (by simp), zero_mul]

private lemma goldenRatio_pow_six_gt_seventeen : (89 / 5 : ℝ) < Real.goldenRatio ^ 6 := by
  have h85 : (8 / 5 : ℝ) < Real.goldenRatio := by
    have h : (11 / 5 : ℝ) < √5 := by
      rw [show (11 / 5 : ℝ) = √((11 / 5) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rw [Real.goldenRatio]; linarith
  have hsq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  have h6 : Real.goldenRatio ^ 6 = 8 * Real.goldenRatio + 5 := by
    calc Real.goldenRatio ^ 6 = (Real.goldenRatio ^ 2) ^ 3 := by ring
      _ = (Real.goldenRatio + 1) ^ 3 := by rw [hsq]
      _ = Real.goldenRatio * Real.goldenRatio ^ 2 + 3 * Real.goldenRatio ^ 2 +
            3 * Real.goldenRatio + 1 := by ring
      _ = Real.goldenRatio * (Real.goldenRatio + 1) + 3 * (Real.goldenRatio + 1) +
            3 * Real.goldenRatio + 1 := by rw [hsq]
      _ = Real.goldenRatio ^ 2 + 7 * Real.goldenRatio + 4 := by ring
      _ = 8 * Real.goldenRatio + 5 := by rw [hsq]; ring
  linarith

private lemma pow_unbounded_contradiction {α C : ℝ} (hα : 1 < α)
    (hbound : ∀ k : ℕ, α ^ k ≤ C) : False := by
  obtain ⟨k, hk⟩ := exists_nat_gt (C / (α - 1))
  have h1 : 1 + (α - 1) * (k : ℝ) ≤ α ^ k := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ α - 1 by linarith) k
    rw [add_sub_cancel] at this
    linarith
  have h2 : C < (k : ℝ) * (α - 1) := (div_lt_iff₀ (show (0 : ℝ) < α - 1 by linarith)).mp hk
  linarith [hbound k]

private lemma norm_multiset_sum_le_card_mul (s : Multiset ℂ) (n : ℕ) {r : ℝ}
    (hroot : ∀ μ ∈ s, ‖μ‖ ≤ r) :
    ‖(s.map fun μ : ℂ ↦ μ ^ n).sum‖ ≤ (s.card : ℝ) * r ^ n := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul]
    have ha : ‖a ^ n‖ ≤ r ^ n := by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hroot a (Multiset.mem_cons_self a t)) n
    have iht := ih fun μ hμ ↦ hroot μ (Multiset.mem_cons_of_mem hμ)
    exact (norm_add_le _ _).trans (by linarith)

private lemma norm_trace_aeval_pow_mul_le {d : ℕ} (B : Matrix (Fin d) (Fin d) ℂ)
    (Q : ℂ[X]) (M₀ : ℕ)
    (hB : ∀ m ≥ M₀, ‖(B ^ m).trace‖ ≤ 486 * (17 : ℝ) ^ (m / 3)) (k : ℕ) :
    ‖(Polynomial.aeval B (X ^ (3 * k + M₀ + 3) * Q)).trace‖ ≤
      (∑ j ∈ Finset.range (Q.natDegree + 1),
        ‖Q.coeff j‖ * (486 * (17 : ℝ) ^ (M₀ + 3 + j))) * (17 : ℝ) ^ k := by
  conv_lhs => rw [Q.as_sum_range_C_mul_X_pow]
  rw [Finset.mul_sum, map_sum, Matrix.trace_sum]
  calc ‖∑ j ∈ Finset.range (Q.natDegree + 1),
          (Polynomial.aeval B (X ^ (3 * k + M₀ + 3) * (C (Q.coeff j) * X ^ j))).trace‖
      ≤ ∑ j ∈ Finset.range (Q.natDegree + 1),
          ‖(Polynomial.aeval B (X ^ (3 * k + M₀ + 3) * (C (Q.coeff j) * X ^ j))).trace‖ :=
        norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range (Q.natDegree + 1),
          ‖Q.coeff j‖ * (486 * (17 : ℝ) ^ (M₀ + 3 + j)) * (17 : ℝ) ^ k := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hterm : Polynomial.aeval B (X ^ (3 * k + M₀ + 3) * (C (Q.coeff j) * X ^ j)) =
            Q.coeff j • B ^ (3 * k + M₀ + 3 + j) := by
          rw [mul_left_comm, ← pow_add, map_mul, aeval_C, Algebra.algebraMap_eq_smul_one,
            smul_mul_assoc, one_mul, map_pow, aeval_X]
        rw [hterm, Matrix.trace_smul, norm_smul]
        have hdiv : (3 * k + M₀ + 3 + j) / 3 ≤ k + (M₀ + 3 + j) := by omega
        have hpow : (17 : ℝ) ^ ((3 * k + M₀ + 3 + j) / 3) ≤
            (17 : ℝ) ^ (M₀ + 3 + j) * (17 : ℝ) ^ k := by
          calc (17 : ℝ) ^ ((3 * k + M₀ + 3 + j) / 3)
              ≤ (17 : ℝ) ^ (k + (M₀ + 3 + j)) := pow_le_pow_right₀ (by norm_num) hdiv
            _ = (17 : ℝ) ^ (M₀ + 3 + j) * (17 : ℝ) ^ k := by rw [pow_add, mul_comm]
        calc ‖Q.coeff j‖ * ‖(B ^ (3 * k + M₀ + 3 + j)).trace‖
            ≤ ‖Q.coeff j‖ * (486 * (17 : ℝ) ^ ((3 * k + M₀ + 3 + j) / 3)) :=
              mul_le_mul_of_nonneg_left (hB _ (by omega)) (norm_nonneg _)
          _ ≤ ‖Q.coeff j‖ * (486 * ((17 : ℝ) ^ (M₀ + 3 + j) * (17 : ℝ) ^ k)) := by gcongr
          _ = ‖Q.coeff j‖ * (486 * (17 : ℝ) ^ (M₀ + 3 + j)) * (17 : ℝ) ^ k := by ring
    _ = (∑ j ∈ Finset.range (Q.natDegree + 1),
          ‖Q.coeff j‖ * (486 * (17 : ℝ) ^ (M₀ + 3 + j))) * (17 : ℝ) ^ k := by
        rw [Finset.sum_mul]

/-- No finite complex matrix `A` can satisfy `threeColorCount n = tr(A ^ n)` for all `n ≥ N₀`:
the golden-ratio odd growth rate `φ` and the smaller even growth upper bound `17 ^ (1 / 6) < φ`
cannot coexist in `tr(A ^ n)` and `tr((A ^ 2) ^ m)`. -/
theorem not_exists_matrix_trace_pow_eq_threeColorCount_eventually (N₀ : ℕ) :
    ¬ ∃ (d : ℕ) (A : Matrix (Fin d) (Fin d) ℂ),
      ∀ n ≥ N₀, (threeColorCount n : ℂ) = (A ^ n).trace := by
  rintro ⟨d, A, hA⟩
  have hAs : A.charpoly.Splits := IsAlgClosed.splits A.charpoly
  by_cases hex : ∃ μ ∈ A.charpoly.roots, Real.goldenRatio ≤ ‖μ‖
  · obtain ⟨μ, hμ, hμ_norm⟩ := hex
    let B : Matrix (Fin d) (Fin d) ℂ := A ^ 2
    have hBs : B.charpoly.Splits := IsAlgClosed.splits B.charpoly
    set ν : ℂ := μ ^ 2
    have hν : ν ∈ B.charpoly.roots := sq_mem_charpoly_roots_sq A hμ
    have hν_norm : Real.goldenRatio ^ 2 ≤ ‖ν‖ := by
      rw [norm_pow]; exact pow_le_pow_left₀ Real.goldenRatio_pos.le hμ_norm 2
    have hν_pos : 0 < ‖ν‖ := (pow_pos Real.goldenRatio_pos 2).trans_le hν_norm
    have hν3 : (89 / 5 : ℝ) ≤ ‖ν‖ ^ 3 := by
      calc (89 / 5 : ℝ) ≤ Real.goldenRatio ^ 6 := goldenRatio_pow_six_gt_seventeen.le
        _ = (Real.goldenRatio ^ 2) ^ 3 := by ring
        _ ≤ ‖ν‖ ^ 3 := pow_le_pow_left₀ (by positivity) hν_norm 3
    let S : Finset ℂ := B.charpoly.roots.toFinset.erase ν
    let Q : ℂ[X] := ∏ η ∈ S, (X - C η)
    have hQν : Q.eval ν ≠ 0 := by
      rw [eval_prod]; refine Finset.prod_ne_zero_iff.mpr fun η hη ↦ ?_
      rw [eval_sub, eval_X, eval_C, sub_ne_zero]; exact (Finset.ne_of_mem_erase hη).symm
    have hB_bound : ∀ m ≥ N₀ + 3, ‖(B ^ m).trace‖ ≤ 486 * (17 : ℝ) ^ (m / 3) := fun m hm ↦ by
      rw [← pow_mul, ← hA (2 * m) (by omega)]
      have h0 : 0 ≤ threeColorCount (2 * m) := by
        have : NeZero (2 * m) := ⟨by omega⟩
        rw [threeColorCount_def]; exact PaperLib.SimpleGraph.eval_chromaticPolynomial_nonneg _ 3
      have h0R : (0 : ℝ) ≤ (threeColorCount (2 * m) : ℝ) := by exact_mod_cast h0
      have hle := threeColorCount_two_mul_le (m := m) (by omega)
      rw [Complex.norm_intCast, abs_of_nonneg h0R]
      exact_mod_cast hle
    set c : ℝ := (B.charpoly.roots.count ν : ℝ) * (‖ν‖ ^ (N₀ + 6) * ‖Q.eval ν‖)
    have hc_pos : 0 < c := by
      have hcnt : (0 : ℝ) < (B.charpoly.roots.count ν : ℝ) :=
        Nat.cast_pos.mpr (Multiset.count_pos.mpr hν)
      have hQpos : 0 < ‖Q.eval ν‖ := norm_pos_iff.mpr hQν
      positivity
    set C_Q : ℝ := ∑ j ∈ Finset.range (Q.natDegree + 1),
      ‖Q.coeff j‖ * (486 * (17 : ℝ) ^ (N₀ + 6 + j))
    refine pow_unbounded_contradiction (α := (89 / 5) / 17) (C := C_Q / c) (by norm_num)
      fun k ↦ ?_
    have hupper := norm_trace_aeval_pow_mul_le B Q (N₀ + 3) hB_bound k
    have hId : (Polynomial.aeval B (X ^ (3 * k + (N₀ + 3) + 3) * Q)).trace =
        (B.charpoly.roots.count ν : ℂ) * (ν ^ (3 * k + (N₀ + 3) + 3) * Q.eval ν) := by
      rw [Matrix.trace_aeval_eq_sum_roots_charpoly_of_splits hBs,
        multiset_sum_map_eq_count_smul_complex (μ := ν)]
      · rw [nsmul_eq_mul, eval_mul, eval_pow, eval_X]
      · intro η hη hην
        have hηS : η ∈ S := Finset.mem_erase.mpr ⟨hην, Multiset.mem_toFinset.mpr hη⟩
        rw [eval_mul, eval_prod, Finset.prod_eq_zero hηS (by simp), mul_zero]
    rw [hId, norm_mul, norm_mul, norm_pow, Complex.norm_natCast,
      show 3 * k + (N₀ + 3) + 3 = 3 * k + (N₀ + 6) by omega, pow_add, pow_mul] at hupper
    have hlow : c * (89 / 5 : ℝ) ^ k ≤
        (B.charpoly.roots.count ν : ℝ) * (((‖ν‖ ^ 3) ^ k * ‖ν‖ ^ (N₀ + 6)) * ‖Q.eval ν‖) := by
      have hpow : (89 / 5 : ℝ) ^ k ≤ (‖ν‖ ^ 3) ^ k := pow_le_pow_left₀ (by norm_num) hν3 k
      calc c * (89 / 5 : ℝ) ^ k ≤ c * (‖ν‖ ^ 3) ^ k :=
            mul_le_mul_of_nonneg_left hpow hc_pos.le
        _ = _ := by dsimp [c]; ring
    have hineq : c * (89 / 5 : ℝ) ^ k ≤ C_Q * (17 : ℝ) ^ k := hlow.trans hupper
    rw [div_pow, le_div_iff₀ hc_pos, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  · push Not at hex
    let norms : Finset ℝ := insert Real.supergoldenRatio (A.charpoly.roots.toFinset.image norm)
    let r : ℝ := norms.max' (Finset.insert_nonempty _ _)
    have hr_ge : Real.supergoldenRatio ≤ r :=
      Finset.le_max' norms _ (Finset.mem_insert_self _ _)
    have hr_pos : 0 < r := Real.supergoldenRatio_pos.trans_le hr_ge
    have hr_lt : r < Real.goldenRatio := by
      refine (Finset.max'_lt_iff norms _).mpr fun x hx ↦ ?_
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact supergoldenRatio_lt_goldenRatio
      · obtain ⟨μ, hμ, rfl⟩ := Finset.mem_image.mp hx'
        exact hex μ (Multiset.mem_toFinset.mp hμ)
    have hroot_le : ∀ μ ∈ A.charpoly.roots, ‖μ‖ ≤ r := fun μ hμ ↦
      Finset.le_max' norms ‖μ‖ (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem norm (Multiset.mem_toFinset.mpr hμ)))
    have htr_le : ∀ n ≥ 1, ‖(A ^ n).trace‖ ≤ (A.charpoly.roots.card : ℝ) * r ^ n := by
      intro n _
      have hsum : (A ^ n).trace = (A.charpoly.roots.map fun μ : ℂ ↦ μ ^ n).sum := by
        simpa using Matrix.trace_aeval_eq_sum_roots_charpoly_of_splits hAs (X ^ n)
      rw [hsum]
      exact norm_multiset_sum_le_card_mul A.charpoly.roots n hroot_le
    refine pow_unbounded_contradiction (α := (Real.goldenRatio / r) ^ 2)
      (C := (A.charpoly.roots.card : ℝ) + 11)
      (one_lt_pow₀ ((one_lt_div hr_pos).mpr hr_lt) (by omega)) fun k ↦ ?_
    set n : ℕ := 2 * k + (2 * N₀ + 9)
    have hn_odd : Odd n := ⟨k + N₀ + 4, by omega⟩
    have hn9 : 9 ≤ n := by omega
    have hrem := abs_threeColorCount_odd_sub_goldenRatio_pow_le hn_odd (by omega)
    have hpos := (threeColorCount_odd_pos_of_nine_le hn_odd hn9).le
    have hposR : (0 : ℝ) ≤ (threeColorCount n : ℝ) := by exact_mod_cast hpos
    have hnorm_eq : ‖(A ^ n).trace‖ = (threeColorCount n : ℝ) := by
      rw [← hA n (by omega), Complex.norm_intCast, abs_of_nonneg hposR]
    have hrho_le : Real.supergoldenRatio ^ n ≤ r ^ n :=
      pow_le_pow_left₀ Real.supergoldenRatio_pos.le hr_ge n
    have hphi_le : Real.goldenRatio ^ n ≤ ((A.charpoly.roots.card : ℝ) + 11) * r ^ n := by
      have h1 := (abs_le.mp hrem).1
      have h2 := htr_le n (by omega)
      rw [hnorm_eq] at h2
      linarith
    have hdiv : (Real.goldenRatio / r) ^ n ≤ (A.charpoly.roots.card : ℝ) + 11 := by
      rw [div_pow, div_le_iff₀ (pow_pos hr_pos n)]
      exact hphi_le
    have hmon : ((Real.goldenRatio / r) ^ 2) ^ k ≤ (Real.goldenRatio / r) ^ n := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ ((one_lt_div hr_pos).mpr hr_lt).le (by omega)
    exact hmon.trans hdiv

/-- Counterexample to `\label{thm:transfer_general}` at `(k, q) = (3, 3)`: no finite complex
matrix `A` satisfies `threeColorCount n = tr(A ^ n)` for all `n > 6`. -/
theorem not_exists_matrix_trace_pow_eq_threeColorCount :
    ¬ ∃ (d : ℕ) (A : Matrix (Fin d) (Fin d) ℂ),
      ∀ n > 6, (threeColorCount n : ℂ) = (A ^ n).trace :=
  fun ⟨d, A, hA⟩ ↦ not_exists_matrix_trace_pow_eq_threeColorCount_eventually 7
    ⟨d, A, fun n hn ↦ hA n (by omega)⟩

private def evenAnnihilatorCoeffs : Fin 36 → ℤ :=
  ![1, -1, -1, -1, -5, -1, -1, -3, 28, 6, 35, 63, -64, 42, -234, -58, -41, -49,
    305, -79, 289, -65, 20, -34, -155, 11, -70, 34, 8, 6, 20, -2, 1, -5, -1, 1]

private def checkEvenAnnihilatorList : Bool :=
  let vals := pairedTracePrefix 89
  (List.finRange 55).all fun m ↦
    let s := (List.finRange 36).foldl (fun acc j ↦
      acc + evenAnnihilatorCoeffs j * vals.getD (m.val + j.val) 0) 0
    s == -270 * (-1 : ℤ) ^ m.val

private lemma checkEvenAnnihilatorList_true : checkEvenAnnihilatorList = true := by
  decide

private lemma foldl_add_eq_sum {α : Type*} (l : List α) (f : α → ℤ) (acc : ℤ) :
    l.foldl (fun a x ↦ a + f x) acc = acc + (l.map f).sum := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]
    ring

private lemma evenAnnihilator_init_check (m : Fin 55) :
    ∑ j : Fin 36, evenAnnihilatorCoeffs j * pairedTraceSeq (m.val + j.val) =
      -270 * (-1 : ℤ) ^ m.val := by
  have hall := List.all_eq_true.mp checkEvenAnnihilatorList_true m (List.mem_finRange m)
  simp only [beq_iff_eq] at hall
  rw [foldl_add_eq_sum, zero_add] at hall
  have hmap : ((List.finRange 36).map fun j : Fin 36 ↦
      evenAnnihilatorCoeffs j * (pairedTracePrefix 89).getD (m.val + j.val) 0) =
      (List.finRange 36).map fun j : Fin 36 ↦
        evenAnnihilatorCoeffs j * pairedTraceSeq (m.val + j.val) := by
    refine List.map_congr_left fun j _ ↦ ?_
    have hget : (pairedTracePrefix 89).getD (m.val + j.val) 0 = pairedTraceSeq (m.val + j.val) := by
      rw [List.getD_eq_getElem?_getD,
        getElem?_pairedTracePrefix (k := 89) (j := m.val + j.val) (by omega)]
      rfl
    rw [hget]
  rw [hmap] at hall
  rw [Fin.sum_univ_def, ← hall]

private lemma evenAnnihilator_pairedTraceSeq (m : ℕ) :
    ∑ j : Fin 36, evenAnnihilatorCoeffs j * pairedTraceSeq (m + j.val) =
      -270 * (-1 : ℤ) ^ m := by
  let E₁ := LinearRecurrence.ofMonic (pairedShiftMatrix 3 3).charpoly
  let E₂ := LinearRecurrence.ofMonic (X + 1 : ℤ[X])
  let u : ℕ → ℤ := fun n ↦ ∑ j : Fin 36, evenAnnihilatorCoeffs j * pairedTraceSeq (n + j.val)
  let v : ℕ → ℤ := fun n ↦ -270 * (-1 : ℤ) ^ n
  have hbase : E₁.IsSolution pairedTraceSeq := by
    have hEq : pairedTraceSeq = fun n ↦
        (pairedSwapMatrix 3 3 * (pairedShiftMatrix 3 3) ^ n).trace :=
      funext pairedTraceSeq_def
    rw [hEq]
    exact isSolution_ofMonic_charpoly_trace_mul_pow (pairedSwapMatrix 3 3) (pairedShiftMatrix 3 3)
  have hu : E₁.IsSolution u := by
    rw [LinearRecurrence.is_sol_iff_mem_solSpace]
    have hsum : u = ∑ j : Fin 36, evenAnnihilatorCoeffs j • fun n ↦ pairedTraceSeq (n + j.val) := by
      ext n; simp [u]
    rw [hsum]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
      (LinearRecurrence.shift_mem_solSpace
        ((LinearRecurrence.is_sol_iff_mem_solSpace E₁ _).mp hbase) j.val)
  have hX1 : (X + 1 : ℤ[X]).Monic := monic_X_add_C 1
  have hv_geom : E₂.IsSolution (fun n ↦ (-1 : ℤ) ^ n) := by
    rw [LinearRecurrence.geom_sol_iff_root_charPoly, LinearRecurrence.charPoly_ofMonic hX1]
    simp
  have hv : E₂.IsSolution v := by
    rw [LinearRecurrence.is_sol_iff_mem_solSpace]
    have hv_eq : v = (-270 : ℤ) • fun n ↦ (-1 : ℤ) ^ n := by ext n; simp [v]
    rw [hv_eq]
    exact Submodule.smul_mem _ _ ((LinearRecurrence.is_sol_iff_mem_solSpace E₂ _).mp hv_geom)
  have hord1 : E₁.order = 54 := by
    rw [LinearRecurrence.ofMonic_order, Matrix.charpoly_natDegree_eq_dim,
      card_pairedWindow_three_three]
  have hord2 : E₂.order = 1 := by
    rw [LinearRecurrence.ofMonic_order]
    compute_degree!
  have huv : u = v := by
    rw [LinearRecurrence.eq_iff_forall_lt_add_order hu hv, hord1, hord2]
    intro n hn
    exact evenAnnihilator_init_check ⟨n, hn⟩
  exact congrFun huv m

/-- No finite complex matrix `A` can satisfy `threeColorCount (2 * m) = tr(A ^ m)` for all
`m ≥ M₀`: the eigenvalue `-1` of `pairedShiftMatrix 3 3` appears with net weight `-1` in the
twisted trace `tr(J * M ^ m)`, which cannot equal any nonnegative root multiplicity of `A`. -/
theorem not_exists_matrix_trace_pow_eq_threeColorCount_even_eventually (M₀ : ℕ) :
    ¬ ∃ (d : ℕ) (A : Matrix (Fin d) (Fin d) ℂ),
      ∀ m ≥ M₀, (threeColorCount (2 * m) : ℂ) = (A ^ m).trace := by
  rintro ⟨d, A, hA⟩
  have hAs : A.charpoly.Splits := IsAlgClosed.splits A.charpoly
  set Q : ℂ[X] := ∑ j : Fin 36, C (evenAnnihilatorCoeffs j : ℂ) * X ^ j.val with hQ_def
  have hQ_eval : Q.eval (-1 : ℂ) = 270 := by
    rw [hQ_def, ← coe_evalRingHom, map_sum]
    simp only [coe_evalRingHom, eval_mul, eval_C, eval_pow, eval_X]
    have h270 : ∑ j : Fin 36, evenAnnihilatorCoeffs j * (-1 : ℤ) ^ j.val = 270 := by decide
    exact_mod_cast h270
  set K : ℕ := max 2 M₀
  have hstep : ∀ r : ℕ,
      (Polynomial.aeval A (X ^ (2 * K + r) * Q)).trace = -270 * (-1 : ℂ) ^ r := fun r ↦ by
    rw [hQ_def, Finset.mul_sum, map_sum, Matrix.trace_sum]
    have hterm : ∀ j : Fin 36,
        (Polynomial.aeval A (X ^ (2 * K + r) * (C (evenAnnihilatorCoeffs j : ℂ) * X ^ j.val))).trace
          = (evenAnnihilatorCoeffs j : ℂ) * (pairedTraceSeq (2 * K + r + j.val) : ℂ) := fun j ↦ by
      rw [mul_left_comm, ← pow_add, map_mul, aeval_C, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul, map_pow, aeval_X, Matrix.trace_smul, smul_eq_mul,
        ← hA (2 * K + r + j.val) (by omega), threeColorCount_eq_chromaticCount,
        chromaticCount_two_mul_eq_trace (by omega) (by omega), pairedTraceSeq_def]
    simp_rw [hterm]
    have hcast : (∑ j : Fin 36,
        (evenAnnihilatorCoeffs j : ℂ) * (pairedTraceSeq (2 * K + r + j.val) : ℂ)) =
        ((∑ j : Fin 36, evenAnnihilatorCoeffs j * pairedTraceSeq (2 * K + r + j.val) : ℤ) : ℂ) := by
      push_cast; rfl
    rw [hcast, evenAnnihilator_pairedTraceSeq (2 * K + r)]
    push_cast
    rw [pow_add, pow_mul, show (-1 : ℂ) ^ 2 = 1 by norm_num, one_pow, one_mul]
  let S : Finset ℂ := A.charpoly.roots.toFinset.erase (-1)
  let R : ℂ[X] := ∏ ν ∈ S, (X - C ν)
  have hR_eval : R.eval (-1 : ℂ) ≠ 0 := by
    rw [eval_prod]; refine Finset.prod_ne_zero_iff.mpr fun ν hν ↦ ?_
    rw [eval_sub, eval_X, eval_C, sub_ne_zero]; exact (Finset.ne_of_mem_erase hν).symm
  have htr1 : (Polynomial.aeval A (X ^ (2 * K) * R * Q)).trace = -270 * R.eval (-1 : ℂ) := by
    have h1 : X ^ (2 * K) * R =
        ∑ r ∈ Finset.range (R.natDegree + 1), X ^ (2 * K) * (C (R.coeff r) * X ^ r) := by
      conv_lhs => rw [R.as_sum_range_C_mul_X_pow]
      rw [Finset.mul_sum]
    have hRQ : X ^ (2 * K) * R * Q =
        ∑ r ∈ Finset.range (R.natDegree + 1), X ^ (2 * K) * (C (R.coeff r) * X ^ r) * Q := by
      rw [h1, Finset.sum_mul]
    rw [hRQ, map_sum, Matrix.trace_sum]
    have hmon : ∀ r : ℕ,
        (Polynomial.aeval A (X ^ (2 * K) * (C (R.coeff r) * X ^ r) * Q)).trace =
          R.coeff r * (-270 * (-1 : ℂ) ^ r) := fun r ↦ by
      have heq : X ^ (2 * K) * (C (R.coeff r) * X ^ r) * Q =
          C (R.coeff r) * (X ^ (2 * K + r) * Q) := by rw [pow_add]; ring
      rw [heq, map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        Matrix.trace_smul, smul_eq_mul, hstep r]
    simp_rw [hmon]
    calc ∑ r ∈ Finset.range (R.natDegree + 1), R.coeff r * (-270 * (-1 : ℂ) ^ r)
        = -270 * ∑ r ∈ Finset.range (R.natDegree + 1), R.coeff r * (-1 : ℂ) ^ r := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ by ring
      _ = -270 * R.eval (-1 : ℂ) := by rw [R.eval_eq_sum_range]
  have htr2 : (Polynomial.aeval A (X ^ (2 * K) * R * Q)).trace =
      (A.charpoly.roots.count (-1) : ℂ) * (270 * R.eval (-1 : ℂ)) := by
    rw [Matrix.trace_aeval_eq_sum_roots_charpoly_of_splits hAs,
      multiset_sum_map_eq_count_smul_complex (μ := -1)]
    · rw [nsmul_eq_mul, eval_mul, eval_mul, eval_pow, eval_X, pow_mul,
        show (-1 : ℂ) ^ 2 = 1 by norm_num, one_pow, one_mul, hQ_eval]
      ring
    · intro ν hν hν1
      have hνS : ν ∈ S := Finset.mem_erase.mpr ⟨hν1, Multiset.mem_toFinset.mpr hν⟩
      rw [eval_mul, eval_mul, eval_prod, Finset.prod_eq_zero hνS (by simp), mul_zero, zero_mul]
  have hcomb : ((A.charpoly.roots.count (-1) : ℂ) + 1) * (270 * R.eval (-1 : ℂ)) = 0 := by
    linear_combination htr2.symm.trans htr1
  have hnz : (270 : ℂ) * R.eval (-1 : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hR_eval
  have hc0 : (A.charpoly.roots.count (-1) : ℂ) + 1 = 0 := (mul_eq_zero.mp hcomb).resolve_right hnz
  have hnat : A.charpoly.roots.count (-1) + 1 = 0 := by exact_mod_cast hc0
  omega

/-- Counterexample to `\label{thm:paired-window}` without the swap involution: no finite complex
matrix `A` satisfies `P(C_{2m}^{(3)}, 3) = tr(A ^ m)` for all `m ≥ 3`. -/
theorem not_exists_matrix_trace_pow_eq_threeColorCount_even :
    ¬ ∃ (d : ℕ) (A : Matrix (Fin d) (Fin d) ℂ),
      ∀ m ≥ 3, (threeColorCount (2 * m) : ℂ) = (A ^ m).trace :=
  not_exists_matrix_trace_pow_eq_threeColorCount_even_eventually 3

end TraceCounterexamples

/-! ### Chromatic Phase Transitions and Unconditional Skolem–Mahler–Lech Structure -/

section PhaseTransitionStructure

/-- Feasibility-landscape threshold equivalence:
for `n > 0`, `chromaticCount n k q = 0` iff `q < χ(C_n^{(k)})`. -/
theorem chromaticCount_eq_zero_iff_lt_chromaticNumber (n k q : ℕ) [NeZero n] :
    chromaticCount n k q = 0 ↔ (q : ℕ∞) < (circularChordGraph n k).chromaticNumber := by
  rw [chromaticCount_def,
    PaperLib.SimpleGraph.lt_chromaticNumber_iff_eval_chromaticPolynomial_eq_zero]

/-- Feasibility-landscape threshold equivalence:
for `n > 0`, `0 < chromaticCount n k q` iff `χ(C_n^{(k)}) ≤ q`. -/
theorem chromaticCount_pos_iff_chromaticNumber_le (n k q : ℕ) [NeZero n] :
    0 < chromaticCount n k q ↔ (circularChordGraph n k).chromaticNumber ≤ (q : ℕ∞) := by
  rw [chromaticCount_def,
    PaperLib.SimpleGraph.chromaticNumber_le_iff_eval_chromaticPolynomial_pos]

/-- Parametric chromatic phase transition: a family of finite
simple graphs `(G n)_{n ≥ n₀}` at color threshold `q ≥ 2` exhibits (i) abrupt consecutive
transitions in both directions between `P(G_n, q) = 0` (`χ(G_n) > q`) and `P(G_n, q) > 0`
(`χ(G_n) ≤ q`), and (ii)–(iii) distinct residue classes modulo `m ≥ 2` governed by distinct
asymptotic exponential growth bases `1 ≤ β₂ < β₁`. -/
def IsChromaticPhaseTransition {V : ℕ → Type*} (G : ∀ n, SimpleGraph (V n)) (n₀ q : ℕ) : Prop :=
  ∃ hfin : ∀ n ≥ n₀, Finite (V n),
  2 ≤ q ∧
  (∃ (n : ℕ) (hn : n ≥ n₀),
    let _ : Finite (V n) := hfin n hn
    let _ : Finite (V (n + 1)) := hfin (n + 1) (Nat.le_succ_of_le hn)
    ((G n).chromaticPolynomial).eval (q : ℤ) = 0 ∧
    (q : ℕ∞) < (G n).chromaticNumber ∧
    0 < ((G (n + 1)).chromaticPolynomial).eval (q : ℤ) ∧
    (G (n + 1)).chromaticNumber ≤ (q : ℕ∞)) ∧
  (∃ (n : ℕ) (hn : n ≥ n₀),
    let _ : Finite (V n) := hfin n hn
    let _ : Finite (V (n + 1)) := hfin (n + 1) (Nat.le_succ_of_le hn)
    0 < ((G n).chromaticPolynomial).eval (q : ℤ) ∧
    (G n).chromaticNumber ≤ (q : ℕ∞) ∧
    ((G (n + 1)).chromaticPolynomial).eval (q : ℤ) = 0 ∧
    (q : ℕ∞) < (G (n + 1)).chromaticNumber) ∧
  (∃ m ≥ 2, ∃ r₁ r₂ : Fin m, r₁ ≠ r₂ ∧
    ∃ β₁ β₂ : ℝ, 1 ≤ β₂ ∧ β₂ < β₁ ∧
      (∃ c₁ > 0, ∃ K₁ : ℕ, ∀ k ≥ K₁, ∀ hge : n₀ ≤ m * k + r₁.val,
        let _ : Finite (V (m * k + r₁.val)) := hfin _ hge
        c₁ * β₁ ^ (m * k + r₁.val) ≤
          Int.cast (((G (m * k + r₁.val)).chromaticPolynomial).eval (q : ℤ)))
      ∧
      (∃ C₂ > 0, ∃ K₂ : ℕ, ∀ k ≥ K₂, ∀ hge : n₀ ≤ m * k + r₂.val,
        let _ : Finite (V (m * k + r₂.val)) := hfin _ hge
        Int.cast (((G (m * k + r₂.val)).chromaticPolynomial).eval (q : ℤ)) ≤
          C₂ * β₂ ^ (m * k + r₂.val)))

/-- Unfolding lemma for `IsChromaticPhaseTransition`. -/
theorem isChromaticPhaseTransition_def {V : ℕ → Type*} (G : ∀ n, SimpleGraph (V n)) (n₀ q : ℕ) :
    IsChromaticPhaseTransition G n₀ q ↔
      ∃ hfin : ∀ n ≥ n₀, Finite (V n),
      2 ≤ q ∧
      (∃ (n : ℕ) (hn : n ≥ n₀),
        let _ : Finite (V n) := hfin n hn
        let _ : Finite (V (n + 1)) := hfin (n + 1) (Nat.le_succ_of_le hn)
        ((G n).chromaticPolynomial).eval (q : ℤ) = 0 ∧
        (q : ℕ∞) < (G n).chromaticNumber ∧
        0 < ((G (n + 1)).chromaticPolynomial).eval (q : ℤ) ∧
        (G (n + 1)).chromaticNumber ≤ (q : ℕ∞)) ∧
      (∃ (n : ℕ) (hn : n ≥ n₀),
        let _ : Finite (V n) := hfin n hn
        let _ : Finite (V (n + 1)) := hfin (n + 1) (Nat.le_succ_of_le hn)
        0 < ((G n).chromaticPolynomial).eval (q : ℤ) ∧
        (G n).chromaticNumber ≤ (q : ℕ∞) ∧
        ((G (n + 1)).chromaticPolynomial).eval (q : ℤ) = 0 ∧
        (q : ℕ∞) < (G (n + 1)).chromaticNumber) ∧
      (∃ m ≥ 2, ∃ r₁ r₂ : Fin m, r₁ ≠ r₂ ∧
        ∃ β₁ β₂ : ℝ, 1 ≤ β₂ ∧ β₂ < β₁ ∧
          (∃ c₁ > 0, ∃ K₁ : ℕ, ∀ k ≥ K₁, ∀ hge : n₀ ≤ m * k + r₁.val,
            let _ : Finite (V (m * k + r₁.val)) := hfin _ hge
            c₁ * β₁ ^ (m * k + r₁.val) ≤
              Int.cast (((G (m * k + r₁.val)).chromaticPolynomial).eval (q : ℤ))) ∧
          (∃ C₂ > 0, ∃ K₂ : ℕ, ∀ k ≥ K₂, ∀ hge : n₀ ≤ m * k + r₂.val,
            let _ : Finite (V (m * k + r₂.val)) := hfin _ hge
            Int.cast (((G (m * k + r₂.val)).chromaticPolynomial).eval (q : ℤ)) ≤
              C₂ * β₂ ^ (m * k + r₂.val))) := by rfl

@[simp]
theorem isChromaticPhaseTransition_iff {V : ℕ → Type*} (G : ∀ n, SimpleGraph (V n)) (n₀ q : ℕ) :
    IsChromaticPhaseTransition G n₀ q ↔
      ∃ hfin : ∀ n ≥ n₀, Finite (V n),
      2 ≤ q ∧
      (∃ (n : ℕ) (hn : n ≥ n₀),
        let _ : Finite (V n) := hfin n hn
        let _ : Finite (V (n + 1)) := hfin (n + 1) (Nat.le_succ_of_le hn)
        ((G n).chromaticPolynomial).eval (q : ℤ) = 0 ∧
        (q : ℕ∞) < (G n).chromaticNumber ∧
        0 < ((G (n + 1)).chromaticPolynomial).eval (q : ℤ) ∧
        (G (n + 1)).chromaticNumber ≤ (q : ℕ∞)) ∧
      (∃ (n : ℕ) (hn : n ≥ n₀),
        let _ : Finite (V n) := hfin n hn
        let _ : Finite (V (n + 1)) := hfin (n + 1) (Nat.le_succ_of_le hn)
        0 < ((G n).chromaticPolynomial).eval (q : ℤ) ∧
        (G n).chromaticNumber ≤ (q : ℕ∞) ∧
        ((G (n + 1)).chromaticPolynomial).eval (q : ℤ) = 0 ∧
        (q : ℕ∞) < (G (n + 1)).chromaticNumber) ∧
      (∃ m ≥ 2, ∃ r₁ r₂ : Fin m, r₁ ≠ r₂ ∧
        ∃ β₁ β₂ : ℝ, 1 ≤ β₂ ∧ β₂ < β₁ ∧
          (∃ c₁ > 0, ∃ K₁ : ℕ, ∀ k ≥ K₁, ∀ hge : n₀ ≤ m * k + r₁.val,
            let _ : Finite (V (m * k + r₁.val)) := hfin _ hge
            c₁ * β₁ ^ (m * k + r₁.val) ≤
              Int.cast (((G (m * k + r₁.val)).chromaticPolynomial).eval (q : ℤ))) ∧
          (∃ C₂ > 0, ∃ K₂ : ℕ, ∀ k ≥ K₂, ∀ hge : n₀ ≤ m * k + r₂.val,
            let _ : Finite (V (m * k + r₂.val)) := hfin _ hge
            Int.cast (((G (m * k + r₂.val)).chromaticPolynomial).eval (q : ℤ)) ≤
              C₂ * β₂ ^ (m * k + r₂.val))) := by rfl

/-- The circular chord family `n ↦ circularChordGraph n 3` exhibits a genuine chromatic phase
transition for `n ≥ 6` at `q = 3`. -/
theorem isChromaticPhaseTransition_circularChordGraph_three :
    IsChromaticPhaseTransition (fun n ↦ circularChordGraph n 3) 6 3 := by
  rw [isChromaticPhaseTransition_iff]
  refine ⟨fun n hn ↦ by have : NeZero n := ⟨by omega⟩; infer_instance, by omega, ?_, ?_, ?_⟩
  · refine ⟨8, by omega, ?_, ?_, ?_, ?_⟩
    · rw [Nat.cast_ofNat, ← threeColorCount_def]; exact threeColorCount_eight
    · rw [chromaticNumber_circularChordGraph_eight_three]; norm_num
    · rw [Nat.cast_ofNat, ← threeColorCount_def, threeColorCount_nine]; omega
    · rw [chromaticNumber_circularChordGraph_nine_three]; norm_num
  · refine ⟨6, by omega, ?_, ?_, ?_, ?_⟩
    · rw [Nat.cast_ofNat, ← threeColorCount_def, threeColorCount_six]; omega
    · rw [chromaticNumber_circularChordGraph_six_three]; norm_num
    · rw [Nat.cast_ofNat, ← threeColorCount_def]; exact threeColorCount_seven
    · rw [chromaticNumber_circularChordGraph_seven_three]; norm_num
  · refine ⟨2, by omega, ⟨1, by omega⟩, ⟨0, by omega⟩, by decide,
      Real.goldenRatio, 21 / 13, by norm_num, ?_, ?_, ?_⟩
    · have h : (29 / 13 : ℝ) < √5 := by
        rw [show (29 / 13 : ℝ) = √((29 / 13) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      rw [Real.goldenRatio]; linarith
    · refine ⟨1 / 20, by norm_num, 25, fun k hk _ ↦ ?_⟩
      set n := 2 * k + 1
      have : NeZero n := ⟨by omega⟩
      have hn_odd : Odd n := ⟨k, rfl⟩
      have hrem := (abs_le.mp (abs_threeColorCount_odd_sub_goldenRatio_pow_le hn_odd (by omega))).1
      have h85 : (8 / 5 : ℝ) < Real.goldenRatio := by
        have h : (11 / 5 : ℝ) < √5 := by
          rw [show (11 / 5 : ℝ) = √((11 / 5) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
          exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        rw [Real.goldenRatio]; linarith
      have hratio : Real.supergoldenRatio ≤ (15 / 16 : ℝ) * Real.goldenRatio := by
        linarith [Real.supergoldenRatio_lt_three_halves, h85]
      have hpow : Real.supergoldenRatio ^ n ≤ (15 / 16 : ℝ) ^ 51 * Real.goldenRatio ^ n := by
        calc Real.supergoldenRatio ^ n
            ≤ ((15 / 16 : ℝ) * Real.goldenRatio) ^ n :=
              pow_le_pow_left₀ Real.supergoldenRatio_pos.le hratio n
          _ = (15 / 16 : ℝ) ^ n * Real.goldenRatio ^ n := mul_pow _ _ _
          _ ≤ (15 / 16 : ℝ) ^ 51 * Real.goldenRatio ^ n :=
              mul_le_mul_of_nonneg_right
                (pow_le_pow_of_le_one (by norm_num) (by norm_num) (show 51 ≤ n by omega))
                (by positivity)
      have hnum : (11 : ℝ) * (15 / 16 : ℝ) ^ 51 ≤ 19 / 20 := by norm_num
      have hphi_nn : (0 : ℝ) ≤ Real.goldenRatio ^ n := by positivity
      dsimp only
      rw [Nat.cast_ofNat, ← threeColorCount_def (n := n)]
      nlinarith
    · refine ⟨486, by norm_num, 3, fun k hk _ ↦ ?_⟩
      have : NeZero (2 * k + 0) := ⟨by omega⟩
      dsimp only
      rw [Nat.cast_ofNat, ← threeColorCount_def (n := 2 * k + 0), Nat.add_zero]
      have hle : (threeColorCount (2 * k) : ℝ) ≤ 486 * (17 : ℝ) ^ (k / 3) := by
        exact_mod_cast threeColorCount_two_mul_le hk
      have h17 : (17 : ℝ) ^ (k / 3) ≤ ((21 / 13 : ℝ) ^ 6) ^ (k / 3) :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) (k / 3)
      have hexp : ((21 / 13 : ℝ) ^ 6) ^ (k / 3) ≤ (21 / 13 : ℝ) ^ (2 * k) := by
        rw [← pow_mul]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      linarith [mul_le_mul_of_nonneg_left (h17.trans hexp) (show (0 : ℝ) ≤ 486 by norm_num)]

/-- Classical cycles `cycleGraph n` (`n ≥ 3`) do not undergo a chromatic phase transition at
`q = 3`, because `χ(C_n) ≤ 3` for all `n ≥ 3`. -/
theorem not_isChromaticPhaseTransition_cycleGraph_three :
    ¬ IsChromaticPhaseTransition cycleGraph 3 3 := by
  rintro ⟨_, _, ⟨n, hn3, _, hgt, _, _⟩, _, _⟩
  rw [chromaticNumber_cycleGraph hn3] at hgt
  split_ifs at hgt <;> norm_num at hgt

/-- Classical cycles `cycleGraph n` (`n ≥ 3`) do not undergo an exponential-regime chromatic phase
transition at `q = 2`, because `P(C_n, 2) ≤ 2` is bounded for all `n ≥ 3`. -/
theorem not_isChromaticPhaseTransition_cycleGraph_two :
    ¬ IsChromaticPhaseTransition cycleGraph 3 2 := by
  rintro ⟨_, _, _, _, m, hm2, r₁, _, _, β₁, β₂, hβ₂, hβ, ⟨c₁, hc₁, K₁, hgrow⟩, _⟩
  have hβ₁ : 1 < β₁ := hβ₂.trans_lt hβ
  refine pow_unbounded_contradiction (α := β₁ ^ m) (C := 2 / c₁) (one_lt_pow₀ hβ₁ (by omega))
    fun k ↦ ?_
  set t := k + max K₁ 3
  have ht_ge3 : 3 ≤ m * t + r₁.val := by
    have : 3 ≤ t := le_trans (le_max_right K₁ 3) (Nat.le_add_left _ k)
    nlinarith
  have hlow := hgrow t (le_trans (le_max_left K₁ 3) (Nat.le_add_left _ k)) ht_ge3
  have hup_int : ((cycleGraph (m * t + r₁.val)).chromaticPolynomial).eval (2 : ℤ) ≤ 2 := by
    rw [PaperLib.SimpleGraph.chromaticPolynomial_cycleGraph ht_ge3]
    rcases Nat.even_or_odd (m * t + r₁.val) with he | ho
    · simp [Even.neg_one_pow he]
    · simp [Odd.neg_one_pow ho]
  have hup : Int.cast (((cycleGraph (m * t + r₁.val)).chromaticPolynomial).eval (2 : ℤ)) ≤
      (2 : ℝ) := by exact_mod_cast hup_int
  have hkt : k ≤ t := Nat.le_add_right k _
  have hpow : (β₁ ^ m) ^ k ≤ β₁ ^ (m * t + r₁.val) := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hβ₁.le (by nlinarith)
  rw [le_div_iff₀ hc₁, mul_comm]
  exact (mul_le_mul_of_nonneg_left hpow hc₁.le).trans (hlow.trans hup)

/-- Complete graphs `K_n` do not undergo a chromatic phase transition for any fixed `q ≥ 2`,
because `P(K_n, q) = 0` for all `n > q`. -/
theorem not_isChromaticPhaseTransition_top (q : ℕ) :
    ¬ IsChromaticPhaseTransition (fun n ↦ (⊤ : SimpleGraph (Fin n))) 3 q := by
  rintro ⟨_, hq2, _, _, m, hm2, r₁, _, _, β₁, β₂, hβ₂, hβ, ⟨c₁, hc₁, K₁, hgrow⟩, _⟩
  set k := max K₁ (q + 3)
  have hkK : K₁ ≤ k := le_max_left _ _
  have hkq : q < m * k + r₁.val := by
    have : q + 3 ≤ k := le_max_right _ _
    nlinarith
  have hlow := hgrow k hkK (by omega)
  have hzero : ((⊤ : SimpleGraph (Fin (m * k + r₁.val))).chromaticPolynomial).eval (q : ℤ) = 0 := by
    rw [eval_chromaticPolynomial_natCast_eq_natCard, Nat.cast_eq_zero, Nat.card_eq_zero]
    refine Or.inl ⟨fun c ↦ ?_⟩
    have hinj : Function.Injective c := fun u v huv ↦ by
      by_contra hne; exact c.valid hne huv
    have hcard := Fintype.card_le_of_injective c hinj
    simp only [Fintype.card_fin] at hcard; omega
  dsimp only at hlow
  rw [hzero, Int.cast_zero] at hlow
  have hpos : 0 < c₁ * β₁ ^ (m * k + r₁.val) :=
    mul_pos hc₁ (pow_pos (by linarith) _)
  linarith

/-- Zero set `Z = {n ≥ 6 | P(C_n^{(3)}, 3) = 0}` of `threeColorCount`. -/
def threeColorZeroSet : Set ℕ :=
  {n : ℕ | 6 ≤ n ∧ threeColorCount n = 0}

/-- Unfolding lemma for `threeColorZeroSet`. -/
theorem threeColorZeroSet_def :
    threeColorZeroSet = {n : ℕ | 6 ≤ n ∧ threeColorCount n = 0} := by rfl

@[simp]
theorem mem_threeColorZeroSet (n : ℕ) :
    n ∈ threeColorZeroSet ↔ 6 ≤ n ∧ threeColorCount n = 0 := by rfl

/-- Nonzero set `N = {n ≥ 6 | P(C_n^{(3)}, 3) > 0}` of `threeColorCount`. -/
def threeColorPosSet : Set ℕ :=
  {n : ℕ | 6 ≤ n ∧ 0 < threeColorCount n}

/-- Unfolding lemma for `threeColorPosSet`. -/
theorem threeColorPosSet_def :
    threeColorPosSet = {n : ℕ | 6 ≤ n ∧ 0 < threeColorCount n} := by rfl

@[simp]
theorem mem_threeColorPosSet (n : ℕ) :
    n ∈ threeColorPosSet ↔ 6 ≤ n ∧ 0 < threeColorCount n := by rfl

private lemma isSkolemZeroSet_shift_add {S : Set ℕ} (hS : LinearRecurrence.IsSkolemZeroSet S)
    (c : ℕ) : LinearRecurrence.IsSkolemZeroSet {n : ℕ | c ≤ n ∧ n - c ∈ S} := by
  rw [LinearRecurrence.isSkolemZeroSet_iff] at hS ⊢
  obtain ⟨F, P, hP, hSeq⟩ := hS
  refine ⟨F.image (· + c), P.image (fun p ↦ (p.1 + c, p.2)), ?_, ?_⟩
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    exact hP p hp
  · ext n
    simp only [Set.mem_ofPred_eq, hSeq, Set.mem_union, Finset.mem_coe, Finset.mem_image,
      Set.mem_iUnion, LinearRecurrence.mem_arithProg_iff]
    constructor
    · rintro ⟨hcn, hF | ⟨p, hp, k, hEq⟩⟩
      · exact Or.inl ⟨n - c, hF, by omega⟩
      · exact Or.inr ⟨(p.1 + c, p.2), ⟨p, hp, rfl⟩, k, by dsimp only; omega⟩
    · rintro (⟨m, hm, rfl⟩ | ⟨q, ⟨p, hp, rfl⟩, k, rfl⟩)
      · exact ⟨by omega, Or.inl (by simpa using hm)⟩
      · dsimp only
        exact ⟨by omega, Or.inr ⟨p, hp, k, by omega⟩⟩

/-- Unconditionally, `threeColorZeroSet` is the union of a finite set and finitely many full
arithmetic progressions. -/
theorem isSkolemZeroSet_threeColorZeroSet :
    LinearRecurrence.IsSkolemZeroSet threeColorZeroSet := by
  have hQ : LinearRecurrence.IsCFinite (fun r : ℕ ↦ (threeColorCount (r + 6) : ℚ)) :=
    isCFinite_threeColorCount_add_six.map (Int.castRingHom ℚ)
  have h0 : LinearRecurrence.IsSkolemZeroSet {r : ℕ | threeColorCount (r + 6) = 0} := by
    convert skolem_mahler_lech hQ using 1
    ext r; simp
  convert isSkolemZeroSet_shift_add h0 6 using 1
  ext n; simp only [mem_threeColorZeroSet, Set.mem_ofPred_eq]
  exact ⟨fun ⟨h6, hz⟩ ↦ ⟨h6, by rwa [Nat.sub_add_cancel h6]⟩,
    fun ⟨h6, hz⟩ ↦ ⟨h6, by rwa [Nat.sub_add_cancel h6] at hz⟩⟩

/-- Either `threeColorZeroSet` is finite or it contains an infinite arithmetic progression
`LinearRecurrence.arithProg a d` with `0 < d`. -/
theorem threeColorZeroSet_finite_or_contains_arithProg :
    threeColorZeroSet.Finite ∨
      ∃ a d : ℕ, 0 < d ∧ LinearRecurrence.arithProg a d ⊆ threeColorZeroSet := by
  obtain ⟨F, P, hP, hEq⟩ :=
    (LinearRecurrence.isSkolemZeroSet_iff threeColorZeroSet).mp isSkolemZeroSet_threeColorZeroSet
  by_cases hPemp : P = ∅
  · refine Or.inl ?_
    rw [hEq, hPemp]; simp [Finset.finite_toSet]
  · obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hPemp
    refine Or.inr ⟨p.1, p.2, hP p hp, fun n hn ↦ ?_⟩
    rw [hEq]; exact Or.inr (Set.mem_biUnion hp hn)

/-- There exists `N₀ ≥ 6` such that `0 < threeColorCount n` for every odd integer `n ≥ N₀`. -/
theorem exists_odd_threeColorCount_pos :
    ∃ N₀ ≥ 6, ∀ n ≥ N₀, Odd n → 0 < threeColorCount n :=
  ⟨9, by omega, fun _ h9 hn ↦ threeColorCount_odd_pos_of_nine_le hn h9⟩

/-- Infinitely many odd indices `n ≥ 6` satisfy `0 < threeColorCount n`. -/
theorem infinite_odd_threeColorPosSet :
    {n : ℕ | n ∈ threeColorPosSet ∧ Odd n}.Infinite :=
  Set.infinite_of_injective_forall_mem
    (f := fun k : ℕ ↦ 2 * k + 9)
    (fun a b h ↦ by dsimp only at h; omega)
    (fun k ↦ ⟨⟨by omega, threeColorCount_odd_pos_of_nine_le ⟨k + 4, by omega⟩ (by omega)⟩,
      ⟨k + 4, by omega⟩⟩)

/-- The set `threeColorPosSet` of indices `n ≥ 6` with positive `3`-coloring count is infinite. -/
theorem infinite_threeColorPosSet : threeColorPosSet.Infinite :=
  infinite_odd_threeColorPosSet.mono
    (show {n : ℕ | n ∈ threeColorPosSet ∧ Odd n} ⊆ threeColorPosSet from fun _ h ↦ h.1)

/-- The residue class `n ≡ 0 [MOD 4]` (`n ≥ 6`) does not consist entirely of zeros, witnessed by
`threeColorCount 20 = 120 > 0`. -/
theorem not_forall_four_dvd_threeColorCount_eq_zero :
    ¬ ∀ n ≥ 6, n ≡ 0 [MOD 4] → threeColorCount n = 0 := by
  intro h
  have h20 := h 20 (by omega) (by decide)
  rw [threeColorCount_twenty] at h20
  omega

/-- Every residue class `r : Fin 4` modulo `4` contains an integer `n ≥ 6` with
`0 < threeColorCount n`. -/
theorem exists_pos_threeColorCount_of_mod_four (r : Fin 4) :
    ∃ n ≥ 6, n % 4 = r.val ∧ 0 < threeColorCount n := by
  fin_cases r
  · exact ⟨20, by omega, by decide, by rw [threeColorCount_twenty]; omega⟩
  · exact ⟨9, by omega, by decide, by rw [threeColorCount_nine]; omega⟩
  · exact ⟨6, by omega, by decide, by rw [threeColorCount_six]; omega⟩
  · exact ⟨11, by omega, by decide, by rw [threeColorCount_eleven]; omega⟩

/-- No full residue class modulo `4` (among `n ≥ 6`) is contained in `threeColorZeroSet`. -/
theorem not_exists_mod_four_subset_threeColorZeroSet :
    ¬ ∃ r : Fin 4, ∀ n ≥ 6, n % 4 = r.val → n ∈ threeColorZeroSet := by
  rintro ⟨r, hr⟩
  obtain ⟨n, hn6, hmod, hpos⟩ := exists_pos_threeColorCount_of_mod_four r
  have hz := (hr n hn6 hmod).2
  omega

end PhaseTransitionStructure

end Papers.arxiv_2509_05845

end
