module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gavin R. Putland, "Generalized Gregorian
   quadrature, including end-corrected weights for the midpoint rule", arXiv:2512.15806 (v1),
   https://arxiv.org/abs/2512.15806v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_15806.ExactnessAndError
public import PaperLib.NumericalAnalysis.Quadrature.CompositeMidpoint
public import PaperLib.NumericalAnalysis.TimeIntegration.Multistep.Adams

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# End-Corrected Midpoint Rules and Asymmetrical Gregorian Rules (§4.2–§4.3)

Formalization of Sections 4.2 and 4.3 of Gavin R. Putland, "Generalized Gregorian quadrature,
including end-corrected weights for the midpoint rule" (`arXiv:2512.15806v1`,
`midpoint.tex`, lines 717–891), proved under standard Lean axioms:

1. **Case `α = 1 / 2` (end-corrected midpoint rules, `midpoint.tex:717–780`)**:
   equivalence of `m = 0` with `Quadrature.compositeMidpointSum`, exact rational corrections and
   combined boundary weights for `m = 0..4`, the `n = 3` overlap coincidence between `m = 3` and
   `m = 2` (`13/12, 11/12, 11/12, 13/12`), exactness and sharpness (`≤ 1` for `m = 0, 1`;
   `≤ 3` for `m = 2, 3`; `≤ 5` for `m = 4`), quantitative `7 * t^6` error-reduction tests
   (`10` vs `20` nodes), and `O(h^{m+2})` convergence.
2. **Case `α = -1 / 2, -3 / 2, -5 / 2` (discretized corrected midpoint rule, `782–841`)**:
   corrections `(-23/24, -1/24)`, weights `(1/24, 23/24)`, difference `(1/24, -1/24)` from
   `Quadrature.compositeMidpointSum`, eq. (27) finite-difference correction identity, Simpson
   convex combination, and higher odd-`m` superconvergence (`α = -3/2, m = 3` and `-5/2, m = 5`).
3. **Asymmetrical rules `β ≠ α` (`midpoint.tex:842–891`)**:
   semi-open rules `α = 1/2, β = 0` (`m = 2, 3`), exactness and sharpness (`t^3` / `t^4`),
   quantitative `5 * t^4` tests, backward Adams–Bashforth (`α = 1, β = -2, m = n = 2`), general
   forward Adams–Bashforth (`α = -m = -n, β = 1`) wired to `LinearMultistep.adamsBashforth`,
   `ab1`–`ab4`, and `IsConsistentOfOrder`, and general forward Adams–Moulton
   (`α = 1 - m = 1 - n, β = 0`) wired to `LinearMultistep.adamsMethod`, `am2`, and
   `IsConsistentOfOrder` (plus `AM1`, `AM3`, `AM4`).

## Main declarations

* `gregorianQuad_half_zero_eq_compositeMidpointSum`, `endCorrectionRat_half_one`..`four`,
  `gregorianWeight_half_three_overlap`, `gregorianQuad_half_three_eq_two`.
* `gregorianQuad_half_one_exact_and_sharp`, `gregorianQuad_half_two_three_four_poly_exact`,
  `not_exact_half_sharpness`, `err_seven_pow_six_half_two`..`four`.
* `endCorrectionRat_neg_half_one`, `gregorianQuad_neg_half_one_eq_compositeMidpointSum_add`,
  `midpoint_end_corr_eq_27`, `gregorianQuad_neg_half_one_exact_and_sharp`,
  `simpson_weights_eq_convex_comb`, `gregorianQuad_higher_half_int_odd`.
* `gregorianWeight_semi_open_two_nonoverlap`, `gregorianWeight_semi_open_three_nonoverlap`,
  `gregorianQuad_semi_open_two_exact_and_sharp`, `gregorianQuad_semi_open_three_exact_and_sharp`,
  `err_five_pow_four_semi_open_two`..`three`.
* `gregorianQuad_backward_ab3`, `gregorianABLag`,
  `isConsistentOfOrder_adamsBashforth_gregorianABLag`,
  `adamsBashforth_gregorianABLag_zero`..`three`.
* `gregorianAMBeta`, `isConsistentOfOrder_adamsMethod_gregorianAMBeta`,
  `adamsMethod_gregorianAMBeta_one`, `gregorianAMBeta_two`, `isConsistentOfOrder_am3`,
  `gregorianAMBeta_three`, `isConsistentOfOrder_am4`.

## Formalization Notes

None in §4.2–§4.3 (`midpoint.tex` lines 717–891).
-/

public section

namespace Papers.arxiv_2512_15806

open scoped Polynomial
open PaperLib

/-! ### Private Algebraic and Rational Evaluation Helpers -/

private theorem poly_continuous (p : ℝ[X]) : Continuous (fun x : ℝ ↦ p.eval x) :=
  continuous_iff_continuousAt.mpr fun x ↦ (p.hasDerivAt x).continuousAt

private theorem ratChoose_succ (r : ℚ) (n : ℕ) :
    ratChoose r (n + 1) = ratChoose r n * (r - n) / ((n : ℚ) + 1) := by
  rw [ratChoose_def]

private theorem diffCoeffRat_zero (α : ℚ) : diffCoeffRat α 0 = α - 1 / 2 := by
  rw [diffCoeffRat_def, Fin.sum_univ_zero, ratChoose_succ, ratChoose_def]; ring

private theorem diffCoeffRat_one (α : ℚ) : diffCoeffRat α 1 = 1 / 12 - α ^ 2 / 2 := by
  rw [diffCoeffRat_def, Fin.sum_univ_one]
  simp only [Fin.val_zero, diffCoeffRat_zero, ratChoose_succ, ratChoose_def]
  norm_num; ring

private theorem diffCoeffRat_two (α : ℚ) :
    diffCoeffRat α 2 = α ^ 3 / 6 + α ^ 2 / 4 - 1 / 24 := by
  rw [diffCoeffRat_def, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, diffCoeffRat_zero, diffCoeffRat_one,
    ratChoose_succ, ratChoose_def]
  norm_num; ring

private theorem diffCoeffRat_three (α : ℚ) :
    diffCoeffRat α 3 = -α ^ 4 / 24 - α ^ 3 / 6 - α ^ 2 / 6 + 19 / 720 := by
  rw [diffCoeffRat_def, Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, diffCoeffRat_zero, diffCoeffRat_one,
    diffCoeffRat_two, ratChoose_succ, ratChoose_def]
  norm_num; ring

private theorem diffCoeffRat_four (α : ℚ) :
    diffCoeffRat α 4 =
      α ^ 5 / 120 + α ^ 4 / 16 + 11 * α ^ 3 / 72 + α ^ 2 / 8 - 3 / 160 := by
  rw [diffCoeffRat_def, Fin.sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
    diffCoeffRat_zero, diffCoeffRat_one, diffCoeffRat_two, diffCoeffRat_three,
    ratChoose_succ, ratChoose_def]
  norm_num; ring

private theorem endCorrectionRat_one_eval (α : ℚ) :
    endCorrectionRat α 1 0 = α ^ 2 / 2 + α - 7 / 12 ∧
    endCorrectionRat α 1 1 = 1 / 12 - α ^ 2 / 2 := by
  refine ⟨?_, ?_⟩
  · rw [endCorrectionRat_def]
    simp [Finset.sum_Icc_succ_top, diffCoeffRat_zero, diffCoeffRat_one]; ring
  · rw [endCorrectionRat_def]; simp [diffCoeffRat_one]

private theorem endCorrectionRat_two_eval (α : ℚ) :
    endCorrectionRat α 2 0 = α ^ 3 / 6 + 3 * α ^ 2 / 4 + α - 5 / 8 ∧
    endCorrectionRat α 2 1 = -α ^ 3 / 3 - α ^ 2 + 1 / 6 ∧
    endCorrectionRat α 2 2 = α ^ 3 / 6 + α ^ 2 / 4 - 1 / 24 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [endCorrectionRat_def]
    simp [Finset.sum_Icc_succ_top, diffCoeffRat_zero, diffCoeffRat_one, diffCoeffRat_two]; ring
  · rw [endCorrectionRat_def]
    simp [Finset.sum_Icc_succ_top, diffCoeffRat_one, diffCoeffRat_two]; ring
  · rw [endCorrectionRat_def]; simp [diffCoeffRat_two]

private theorem endCorrectionRat_three_eval (α : ℚ) :
    endCorrectionRat α 3 0 = α ^ 4 / 24 + α ^ 3 / 3 + 11 * α ^ 2 / 12 + α - 469 / 720 ∧
    endCorrectionRat α 3 1 = -α ^ 4 / 8 - 5 * α ^ 3 / 6 - 3 * α ^ 2 / 2 + 59 / 240 ∧
    endCorrectionRat α 3 2 = α ^ 4 / 8 + 2 * α ^ 3 / 3 + 3 * α ^ 2 / 4 - 29 / 240 ∧
    endCorrectionRat α 3 3 = -α ^ 4 / 24 - α ^ 3 / 6 - α ^ 2 / 6 + 19 / 720 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [endCorrectionRat_def]
    simp [Finset.sum_Icc_succ_top, diffCoeffRat_zero, diffCoeffRat_one, diffCoeffRat_two,
      diffCoeffRat_three]; ring
  · rw [endCorrectionRat_def]
    simp [Finset.sum_Icc_succ_top, diffCoeffRat_one, diffCoeffRat_two, diffCoeffRat_three]; ring
  · rw [endCorrectionRat_def]
    simp [Finset.sum_Icc_succ_top, diffCoeffRat_two, diffCoeffRat_three]; ring
  · rw [endCorrectionRat_def]; simp [diffCoeffRat_three]

private theorem endCorrectionRat_four_eval (α : ℚ) :
    endCorrectionRat α 4 0 =
      α ^ 5 / 120 + 5 * α ^ 4 / 48 + 35 * α ^ 3 / 72 + 25 * α ^ 2 / 24 + α - 193 / 288 ∧
    endCorrectionRat α 4 1 =
      -α ^ 5 / 30 - 3 * α ^ 4 / 8 - 13 * α ^ 3 / 9 - 2 * α ^ 2 + 77 / 240 ∧
    endCorrectionRat α 4 2 =
      α ^ 5 / 20 + α ^ 4 / 2 + 19 * α ^ 3 / 12 + 3 * α ^ 2 / 2 - 7 / 30 ∧
    endCorrectionRat α 4 3 =
      -α ^ 5 / 30 - 7 * α ^ 4 / 24 - 7 * α ^ 3 / 9 - 2 * α ^ 2 / 3 + 73 / 720 ∧
    endCorrectionRat α 4 4 =
      α ^ 5 / 120 + α ^ 4 / 16 + 11 * α ^ 3 / 72 + α ^ 2 / 8 - 3 / 160 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [endCorrectionRat_def]
    simp [Finset.sum_Icc_succ_top, diffCoeffRat_zero, diffCoeffRat_one, diffCoeffRat_two,
      diffCoeffRat_three, diffCoeffRat_four]; ring
  · rw [endCorrectionRat_def]
    simp [Finset.sum_Icc_succ_top, diffCoeffRat_one, diffCoeffRat_two, diffCoeffRat_three,
      diffCoeffRat_four]; ring
  · rw [endCorrectionRat_def]
    simp [Finset.sum_Icc_succ_top, diffCoeffRat_two, diffCoeffRat_three, diffCoeffRat_four,
      Nat.choose_succ_succ]; ring
  · rw [endCorrectionRat_def]
    simp [Finset.sum_Icc_succ_top, diffCoeffRat_three, diffCoeffRat_four]; ring
  · rw [endCorrectionRat_def]; simp [diffCoeffRat_four]

private theorem sum_range_pow_two (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), (i : ℝ) ^ 2 =
      (2 * (n : ℝ) ^ 3 + 3 * (n : ℝ) ^ 2 + (n : ℝ)) / 6 := by
  induction n with | zero => norm_num | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private theorem sum_range_pow_three (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), (i : ℝ) ^ 3 =
      ((n : ℝ) ^ 4 + 2 * (n : ℝ) ^ 3 + (n : ℝ) ^ 2) / 4 := by
  induction n with | zero => norm_num | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private theorem sum_range_pow_four (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), (i : ℝ) ^ 4 =
      (6 * (n : ℝ) ^ 5 + 15 * (n : ℝ) ^ 4 + 10 * (n : ℝ) ^ 3 - (n : ℝ)) / 30 := by
  induction n with | zero => norm_num | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private theorem sum_range_pow_five (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), (i : ℝ) ^ 5 =
      (2 * (n : ℝ) ^ 6 + 6 * (n : ℝ) ^ 5 + 5 * (n : ℝ) ^ 4 - (n : ℝ) ^ 2) / 12 := by
  induction n with | zero => norm_num | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private theorem sum_range_pow_six (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), (i : ℝ) ^ 6 =
      (6 * (n : ℝ) ^ 7 + 21 * (n : ℝ) ^ 6 + 21 * (n : ℝ) ^ 5 -
        7 * (n : ℝ) ^ 3 + (n : ℝ)) / 42 := by
  induction n with | zero => norm_num | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private theorem gregorianQuad_pow_scale (α β : ℝ) (n m k : ℕ) (h : ℝ) :
    gregorianQuad α β n m h (fun t ↦ t ^ k) =
      h ^ (k + 1) * gregorianQuad α β n m 1 (fun u ↦ u ^ k) := by
  simp only [gregorianQuad_def, genQuad_def, mul_one, mul_pow, ← Finset.sum_mul,
    show ∀ c : ℕ → ℝ, ∑ i ∈ Finset.range (m + 1), c i * ((i : ℝ) ^ k * h ^ k) =
      (∑ i ∈ Finset.range (m + 1), c i * (i : ℝ) ^ k) * h ^ k from fun c ↦ by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    show ∑ i ∈ Finset.range (m + 1), endCorrection β m i * (((n : ℝ) - (i : ℝ)) ^ k * h ^ k) =
      (∑ i ∈ Finset.range (m + 1), endCorrection β m i * ((n : ℝ) - (i : ℝ)) ^ k) * h ^ k from by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  rw [pow_succ']; ring

private theorem err_pow_scale (α β : ℝ) (n m k : ℕ) (h : ℝ) :
    (∫ t in (-α * h)..(((n : ℝ) + β) * h), t ^ k) -
        gregorianQuad α β n m h (fun t ↦ t ^ k) =
      h ^ (k + 1) * ((∫ u in (-α)..((n : ℝ) + β), u ^ k) -
        gregorianQuad α β n m 1 (fun u ↦ u ^ k)) := by
  by_cases hh : h = 0
  · subst hh; simp
  · have hc := intervalIntegral.integral_comp_mul_right (fun t : ℝ ↦ t ^ k) hh
      (a := -α) (b := (n : ℝ) + β)
    rw [smul_eq_mul] at hc
    have hmul : ∫ u in (-α)..((n : ℝ) + β), (u * h) ^ k =
        h ^ k * ∫ u in (-α)..((n : ℝ) + β), u ^ k := by
      simp_rw [mul_pow, intervalIntegral.integral_mul_const]; ring
    have hint : ∫ t in (-α * h)..(((n : ℝ) + β) * h), t ^ k =
        h ^ (k + 1) * ∫ u in (-α)..((n : ℝ) + β), u ^ k := by
      rw [pow_succ', mul_assoc, ← hmul, hc, mul_inv_cancel_left₀ hh]
    rw [hint, gregorianQuad_pow_scale]; ring

private theorem gregorianWeight_of_le (α β : ℝ) {n m j : ℕ} (hjn : j ≤ n) :
    gregorianWeight α β n m (j : ℤ) =
      1 + (if j ≤ m then endCorrection α m j else 0) +
        (if n - j ≤ m then endCorrection β m (n - j) else 0) := by
  rw [gregorianWeight_def, genQuadWeight_def, ← Int.ofNat_sub hjn]
  simp only [Int.natCast_nonneg, Int.ofNat_le, hjn, and_self, ↓reduceIte, true_and,
    Int.toNat_natCast]

private theorem gregorianWeight_fin (α β : ℝ) {n m : ℕ} (j : Fin (n + 1)) :
    gregorianWeight α β n m (j.1 : ℤ) =
      1 + (if j.1 ≤ m then endCorrection α m j.1 else 0) +
        (if n - j.1 ≤ m then endCorrection β m (n - j.1) else 0) :=
  gregorianWeight_of_le α β (Nat.lt_succ_iff.mp j.isLt)

private theorem gregorianWeight_nonoverlap_left (α β : ℝ) {n m i : ℕ}
    (hnm : 2 * m + 1 ≤ n) (him : i ≤ m) :
    gregorianWeight α β n m (i : ℤ) = 1 + endCorrection α m i := by
  rw [gregorianWeight_of_le α β (by omega), ite_eq_left_iff.mpr (fun h ↦ absurd him h),
    ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), add_zero]

private theorem gregorianWeight_nonoverlap_interior (α β : ℝ) {n m i : ℕ}
    (hlo : m < i) (hhi : i < n - m) :
    gregorianWeight α β n m (i : ℤ) = 1 := by
  rw [gregorianWeight_of_le α β (by omega), ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
    ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), add_zero, add_zero]

private theorem gregorianWeight_nonoverlap_right (α β : ℝ) {n m i : ℕ}
    (hnm : 2 * m + 1 ≤ n) (him : i ≤ m) :
    gregorianWeight α β n m (((n - i : ℕ) : ℤ)) = 1 + endCorrection β m i := by
  rw [gregorianWeight_of_le α β (by omega), ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
    show n - (n - i) = i by omega, ite_eq_left_iff.mpr (fun h ↦ absurd him h), add_zero]

private theorem integral_zero_one_eq_shifted (f : ℝ → ℝ) (α β : ℝ) (n : ℕ) (h : ℝ)
    (hh : ((n : ℝ) + α + β) * h = 1) :
    ∫ t in (0 : ℝ)..1, f t = ∫ t in (-α * h)..(((n : ℝ) + β) * h), f (t + α * h) := by
  have hc := intervalIntegral.integral_comp_add_right f (α * h) (a := -α * h)
    (b := ((n : ℝ) + β) * h)
  rw [show -α * h + α * h = 0 by ring, show ((n : ℝ) + β) * h + α * h = 1 by linarith] at hc
  exact hc.symm

private noncomputable def coeffPoly (c : ℕ → ℝ) (d : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range (d + 1), Polynomial.C (c k) * Polynomial.X ^ k

private theorem coeffPoly_natDegree_le (c : ℕ → ℝ) (d : ℕ) :
    (coeffPoly c d).natDegree ≤ d :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦
    (Polynomial.natDegree_C_mul_le _ _).trans
      ((Polynomial.natDegree_X_pow_le k).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))

private theorem coeffPoly_eval (c : ℕ → ℝ) (d : ℕ) (t : ℝ) :
    (coeffPoly c d).eval t = ∑ k ∈ Finset.range (d + 1), c k * t ^ k := by
  rw [coeffPoly, Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]

private theorem err_add_poly_eq {α β : ℝ} {n m : ℕ} (h : ℝ) {g : ℝ → ℝ} (hg : Continuous g)
    (p : ℝ[X])
    (hp : gregorianQuad α β n m h (fun t ↦ p.eval t) =
      ∫ t in (-α * h)..(((n : ℝ) + β) * h), p.eval t) :
    (∫ t in (-α * h)..(((n : ℝ) + β) * h), g t + p.eval t) -
        gregorianQuad α β n m h (fun t ↦ g t + p.eval t) =
      (∫ t in (-α * h)..(((n : ℝ) + β) * h), g t) - gregorianQuad α β n m h g := by
  rw [intervalIntegral.integral_add (hg.intervalIntegrable _ _)
      ((poly_continuous _).intervalIntegrable _ _),
    gregorianQuad_add, hp]
  ring

private theorem err_shifted_half_step {β : ℝ} {n m : ℕ} {h : ℝ}
    (hh : ((n : ℝ) + 1 / 2 + β) * h = 1) (f g : ℝ → ℝ) (hg : Continuous g) (p : ℝ[X])
    (hsplit : (fun t : ℝ ↦ f (t + (1 / 2 : ℝ) * h)) = fun t ↦ g t + p.eval t)
    (hp : gregorianQuad (1 / 2) β n m h (fun t ↦ p.eval t) =
      ∫ t in (-(1 / 2 : ℝ) * h)..(((n : ℝ) + β) * h), p.eval t) :
    (∫ t in (0 : ℝ)..1, f t) - gregorianQuad (1 / 2) β n m h (fun t ↦ f (t + h / 2)) =
      (∫ t in (-(1 / 2 : ℝ) * h)..(((n : ℝ) + β) * h), g t) -
        gregorianQuad (1 / 2) β n m h g := by
  rw [show h / 2 = (1 / 2 : ℝ) * h by ring,
    integral_zero_one_eq_shifted f (1 / 2) β n h hh, hsplit, err_add_poly_eq h hg p hp]

/-! ### Section 1: Case `α = 1 / 2` (End-Corrected Midpoint Rules) -/

/-- For `α = 1 / 2` and `m = 0`, the sole rational correction is `0`. -/
theorem endCorrectionRat_half_zero : endCorrectionRat (1 / 2) 0 0 = 0 := by
  rw [endCorrectionRat_def]; simp [diffCoeffRat_zero]

/-- For `α = 1 / 2` and `m = 0`, the sole endpoint correction is `0`. -/
theorem endCorrection_half_zero : endCorrection (1 / 2) 0 0 = 0 := by
  rw [show (1 / 2 : ℝ) = ((1 / 2 : ℚ) : ℝ) by norm_num, endCorrection_ratCast,
    endCorrectionRat_half_zero, Rat.cast_zero]

/-- For `α = β = 1 / 2` and `m = 0`, all weights on `0 ≤ j ≤ n` equal `1` and vanish outside. -/
theorem gregorianWeight_half_zero (n : ℕ) (j : ℤ) :
    gregorianWeight (1 / 2) (1 / 2) n 0 j = if 0 ≤ j ∧ j ≤ n then 1 else 0 := by
  rw [gregorianWeight_def, genQuadWeight_def]
  have h1 : (if 0 ≤ j ∧ j ≤ ((0 : ℕ) : ℤ) then endCorrection (1 / 2) 0 j.toNat else 0) = 0 := by
    split_ifs with h
    · rw [show j.toNat = 0 by omega, endCorrection_half_zero]
    · rfl
  have h2 : (if 0 ≤ (n : ℤ) - j ∧ (n : ℤ) - j ≤ ((0 : ℕ) : ℤ) then
      endCorrection (1 / 2) 0 ((n : ℤ) - j).toNat else 0) = 0 := by
    split_ifs with h
    · rw [show ((n : ℤ) - j).toNat = 0 by omega, endCorrection_half_zero]
    · rfl
  rw [h1, h2]; ring

/-- For `α = β = 1 / 2` and `m = 0`, the Gregorian rule coincides with the `(n + 1)`-panel
composite midpoint rule on `[-h / 2, (n + 1 / 2) * h]` (`Quadrature.compositeMidpointSum`). -/
theorem gregorianQuad_half_zero_eq_compositeMidpointSum (n : ℕ) (h : ℝ) (f : ℝ → ℝ) :
    gregorianQuad (1 / 2) (1 / 2) n 0 h f =
      Quadrature.compositeMidpointSum f (-h / 2) (((n : ℝ) + 1 / 2) * h) (n + 1) := by
  rw [gregorianQuad_def, genQuad_def, Finset.range_one, Finset.sum_singleton, Finset.sum_singleton,
    endCorrection_half_zero, zero_mul, zero_mul, mul_zero, add_zero, add_zero,
    Quadrature.compositeMidpointSum_def]
  have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  rw [show (((n : ℝ) + 1 / 2) * h - -h / 2) / ((n + 1 : ℕ) : ℝ) = h by
    push_cast; field_simp [hn1]; ring]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by congr 1; ring

/-- For `α = β = 1 / 2` and `m = 0`, the rule is exact for polynomials of degree `≤ 1` and fails
on `t ^ 2` for every `n : ℕ` and `h ≠ 0`. -/
theorem gregorianQuad_half_zero_exact_and_sharp (n : ℕ) :
    (∀ (h : ℝ) (p : ℝ[X]), p.natDegree ≤ 1 →
      gregorianQuad (1 / 2) (1 / 2) n 0 h (fun t ↦ p.eval t) =
        ∫ t in (-(1 / 2 : ℝ) * h)..(((n : ℝ) + 1 / 2) * h), p.eval t) ∧
    (∀ {h : ℝ}, h ≠ 0 → gregorianQuad (1 / 2) (1 / 2) n 0 h (fun t ↦ t ^ 2) ≠
        ∫ t in (-(1 / 2 : ℝ) * h)..(((n : ℝ) + 1 / 2) * h), t ^ 2) := by
  refine ⟨fun h _ hp ↦ gregorianQuad_symm_even_poly_exact (1 / 2) n Even.zero h hp, ?_⟩
  intro h hh heq
  have herr : (∫ t in (-(1 / 2 : ℝ) * h)..(((n : ℝ) + 1 / 2) * h), t ^ 2) -
      gregorianQuad (1 / 2) (1 / 2) n 0 h (fun t ↦ t ^ 2) = (((n : ℝ) + 1) / 12) * h ^ 3 := by
    rw [err_pow_scale, integral_pow, gregorianQuad_def, genQuad_def, Finset.range_one,
      Finset.sum_singleton, Finset.sum_singleton, endCorrection_half_zero, zero_mul, zero_mul,
      mul_zero, add_zero, add_zero]
    simp_rw [mul_one, sum_range_pow_two]; ring
  rw [heq, sub_self] at herr
  exact mul_ne_zero (by positivity) (pow_ne_zero 3 hh) herr.symm

/-- Exact rational corrections at `α = 1 / 2` for `m = 1`: `1 / 24, -1 / 24`. -/
theorem endCorrectionRat_half_one :
    (fun i : Fin 2 ↦ endCorrectionRat (1 / 2) 1 i.1) = ![1 / 24, -1 / 24] := by
  obtain ⟨h0, h1⟩ := endCorrectionRat_one_eval (1 / 2)
  ext i; fin_cases i <;> dsimp <;> simp only [h0, h1] <;> norm_num

/-- Exact rational corrections at `α = 1 / 2` for `m = 2`: `1 / 12, -1 / 8, 1 / 24`. -/
theorem endCorrectionRat_half_two :
    (fun i : Fin 3 ↦ endCorrectionRat (1 / 2) 2 i.1) = ![1 / 12, -1 / 8, 1 / 24] := by
  obtain ⟨h0, h1, h2⟩ := endCorrectionRat_two_eval (1 / 2)
  ext i; fin_cases i <;> dsimp <;> simp only [h0, h1, h2] <;> norm_num

/-- Exact rational corrections at `α = 1 / 2` for `m = 3`:
`703 / 5760, -1389 / 5760, 909 / 5760, -223 / 5760`. -/
theorem endCorrectionRat_half_three :
    (fun i : Fin 4 ↦ endCorrectionRat (1 / 2) 3 i.1) =
      ![703 / 5760, -1389 / 5760, 909 / 5760, -223 / 5760] := by
  obtain ⟨h0, h1, h2, h3⟩ := endCorrectionRat_three_eval (1 / 2)
  ext i; fin_cases i <;> dsimp <;> simp only [h0, h1, h2, h3] <;> norm_num

/-- Exact rational corrections at `α = 1 / 2` for `m = 4`:
`909 / 5760, -2213 / 5760, 2145 / 5760, -1047 / 5760, 206 / 5760`. -/
theorem endCorrectionRat_half_four :
    (fun i : Fin 5 ↦ endCorrectionRat (1 / 2) 4 i.1) =
      ![909 / 5760, -2213 / 5760, 2145 / 5760, -1047 / 5760, 206 / 5760] := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := endCorrectionRat_four_eval (1 / 2)
  ext i; fin_cases i <;> dsimp <;> simp only [h0, h1, h2, h3, h4] <;> norm_num

/-- Combined boundary weights `1 + c_i` at `α = 1 / 2` for `m = 1`: `25 / 24, 23 / 24`. -/
theorem combined_boundary_half_one :
    (fun i : Fin 2 ↦ 1 + endCorrection (1 / 2) 1 i.1) = ![25 / 24, 23 / 24] := by
  rw [show (1 / 2 : ℝ) = ((1 / 2 : ℚ) : ℝ) by norm_num]
  obtain ⟨h0, h1⟩ := endCorrectionRat_one_eval (1 / 2)
  ext i; fin_cases i <;> dsimp <;> rw [endCorrection_ratCast] <;>
    simp only [h0, h1] <;> norm_num

/-- Combined boundary weights `1 + c_i` at `α = 1 / 2` for `m = 2`: `13 / 12, 7 / 8, 25 / 24`. -/
theorem combined_boundary_half_two :
    (fun i : Fin 3 ↦ 1 + endCorrection (1 / 2) 2 i.1) = ![13 / 12, 7 / 8, 25 / 24] := by
  rw [show (1 / 2 : ℝ) = ((1 / 2 : ℚ) : ℝ) by norm_num]
  obtain ⟨h0, h1, h2⟩ := endCorrectionRat_two_eval (1 / 2)
  ext i; fin_cases i <;> dsimp <;> rw [endCorrection_ratCast] <;>
    simp only [h0, h1, h2] <;> norm_num

/-- Combined boundary weights `1 + c_i` at `α = 1 / 2` for `m = 3`:
`6463 / 5760, 4371 / 5760, 6669 / 5760, 5537 / 5760`. -/
theorem combined_boundary_half_three :
    (fun i : Fin 4 ↦ 1 + endCorrection (1 / 2) 3 i.1) =
      ![6463 / 5760, 4371 / 5760, 6669 / 5760, 5537 / 5760] := by
  rw [show (1 / 2 : ℝ) = ((1 / 2 : ℚ) : ℝ) by norm_num]
  obtain ⟨h0, h1, h2, h3⟩ := endCorrectionRat_three_eval (1 / 2)
  ext i; fin_cases i <;> dsimp <;> rw [endCorrection_ratCast] <;>
    simp only [h0, h1, h2, h3] <;> norm_num

/-- Combined boundary weights `1 + c_i` at `α = 1 / 2` for `m = 4`:
`6669 / 5760, 3547 / 5760, 7905 / 5760, 4713 / 5760, 5966 / 5760`. -/
theorem combined_boundary_half_four :
    (fun i : Fin 5 ↦ 1 + endCorrection (1 / 2) 4 i.1) =
      ![6669 / 5760, 3547 / 5760, 7905 / 5760, 4713 / 5760, 5966 / 5760] := by
  rw [show (1 / 2 : ℝ) = ((1 / 2 : ℚ) : ℝ) by norm_num]
  obtain ⟨h0, h1, h2, h3, h4⟩ := endCorrectionRat_four_eval (1 / 2)
  ext i; fin_cases i <;> dsimp <;> rw [endCorrection_ratCast] <;>
    simp only [h0, h1, h2, h3, h4] <;> norm_num

/-- Non-overlapping end-corrected midpoint weights for `m = 1` (`3 ≤ n`), `m = 2` (`5 ≤ n`),
`m = 3` (`7 ≤ n`), and `m = 4` (`9 ≤ n`): left boundary, unit interior, and mirrored right end. -/
theorem gregorianWeight_half_nonoverlap :
    (∀ n, 3 ≤ n →
      (fun i : Fin 2 ↦ gregorianWeight (1 / 2) (1 / 2) n 1 i.1) = ![25 / 24, 23 / 24] ∧
      (∀ i, 1 < i → i < n - 1 → gregorianWeight (1 / 2) (1 / 2) n 1 i = 1) ∧
      (fun i : Fin 2 ↦ gregorianWeight (1 / 2) (1 / 2) n 1 ((n - i.1 : ℕ) : ℤ)) =
        ![25 / 24, 23 / 24]) ∧
    (∀ n, 5 ≤ n →
      (fun i : Fin 3 ↦ gregorianWeight (1 / 2) (1 / 2) n 2 i.1) = ![13 / 12, 7 / 8, 25 / 24] ∧
      (∀ i, 2 < i → i < n - 2 → gregorianWeight (1 / 2) (1 / 2) n 2 i = 1) ∧
      (fun i : Fin 3 ↦ gregorianWeight (1 / 2) (1 / 2) n 2 ((n - i.1 : ℕ) : ℤ)) =
        ![13 / 12, 7 / 8, 25 / 24]) ∧
    (∀ n, 7 ≤ n →
      (fun i : Fin 4 ↦ gregorianWeight (1 / 2) (1 / 2) n 3 i.1) =
        ![6463 / 5760, 4371 / 5760, 6669 / 5760, 5537 / 5760] ∧
      (∀ i, 3 < i → i < n - 3 → gregorianWeight (1 / 2) (1 / 2) n 3 i = 1) ∧
      (fun i : Fin 4 ↦ gregorianWeight (1 / 2) (1 / 2) n 3 ((n - i.1 : ℕ) : ℤ)) =
        ![6463 / 5760, 4371 / 5760, 6669 / 5760, 5537 / 5760]) ∧
    (∀ n, 9 ≤ n →
      (fun i : Fin 5 ↦ gregorianWeight (1 / 2) (1 / 2) n 4 i.1) =
        ![6669 / 5760, 3547 / 5760, 7905 / 5760, 4713 / 5760, 5966 / 5760] ∧
      (∀ i, 4 < i → i < n - 4 → gregorianWeight (1 / 2) (1 / 2) n 4 i = 1) ∧
      (fun i : Fin 5 ↦ gregorianWeight (1 / 2) (1 / 2) n 4 ((n - i.1 : ℕ) : ℤ)) =
        ![6669 / 5760, 3547 / 5760, 7905 / 5760, 4713 / 5760, 5966 / 5760]) := by
  refine ⟨fun n hn ↦ ⟨?_, fun _ h1 h2 ↦ gregorianWeight_nonoverlap_interior _ _ h1 h2, ?_⟩,
    fun n hn ↦ ⟨?_, fun _ h1 h2 ↦ gregorianWeight_nonoverlap_interior _ _ h1 h2, ?_⟩,
    fun n hn ↦ ⟨?_, fun _ h1 h2 ↦ gregorianWeight_nonoverlap_interior _ _ h1 h2, ?_⟩,
    fun n hn ↦ ⟨?_, fun _ h1 h2 ↦ gregorianWeight_nonoverlap_interior _ _ h1 h2, ?_⟩⟩
  · ext i; rw [gregorianWeight_nonoverlap_left _ _ hn (by omega : i.1 ≤ 1)]
    exact congrFun combined_boundary_half_one i
  · ext i; rw [gregorianWeight_nonoverlap_right _ _ hn (by omega : i.1 ≤ 1)]
    exact congrFun combined_boundary_half_one i
  · ext i; rw [gregorianWeight_nonoverlap_left _ _ hn (by omega : i.1 ≤ 2)]
    exact congrFun combined_boundary_half_two i
  · ext i; rw [gregorianWeight_nonoverlap_right _ _ hn (by omega : i.1 ≤ 2)]
    exact congrFun combined_boundary_half_two i
  · ext i; rw [gregorianWeight_nonoverlap_left _ _ hn (by omega : i.1 ≤ 3)]
    exact congrFun combined_boundary_half_three i
  · ext i; rw [gregorianWeight_nonoverlap_right _ _ hn (by omega : i.1 ≤ 3)]
    exact congrFun combined_boundary_half_three i
  · ext i; rw [gregorianWeight_nonoverlap_left _ _ hn (by omega : i.1 ≤ 4)]
    exact congrFun combined_boundary_half_four i
  · ext i; rw [gregorianWeight_nonoverlap_right _ _ hn (by omega : i.1 ≤ 4)]
    exact congrFun combined_boundary_half_four i

/-- At `n = 3` and `α = β = 1 / 2`, the `m = 3` and `m = 2` weights both equal
`![13 / 12, 11 / 12, 11 / 12, 13 / 12]`. -/
theorem gregorianWeight_half_three_eq_vec :
    (fun j : Fin 4 ↦ gregorianWeight (1 / 2) (1 / 2) 3 3 j.1) =
      ![13 / 12, 11 / 12, 11 / 12, 13 / 12] ∧
    (fun j : Fin 4 ↦ gregorianWeight (1 / 2) (1 / 2) 3 2 j.1) =
      ![13 / 12, 11 / 12, 11 / 12, 13 / 12] := by
  rw [show (1 / 2 : ℝ) = ((1 / 2 : ℚ) : ℝ) by norm_num]
  obtain ⟨a0, a1, a2, a3⟩ := endCorrectionRat_three_eval (1 / 2)
  obtain ⟨b0, b1, b2⟩ := endCorrectionRat_two_eval (1 / 2)
  refine ⟨?_, ?_⟩
  · ext j; rw [gregorianWeight_fin]; fin_cases j <;> dsimp <;>
      simp only [endCorrection_ratCast, a0, a1, a2, a3] <;> norm_num
  · ext j; rw [gregorianWeight_fin]; fin_cases j <;> dsimp <;>
      simp only [endCorrection_ratCast, b0, b1, b2] <;> norm_num

/-- At `n = 3`, the overlapping `m = 3` and `m = 2` weights at `α = β = 1 / 2` coincide at every
integer index `j : ℤ`. -/
theorem gregorianWeight_half_three_overlap (j : ℤ) :
    gregorianWeight (1 / 2) (1 / 2) 3 3 j = gregorianWeight (1 / 2) (1 / 2) 3 2 j := by
  by_cases hj : 0 ≤ j ∧ j ≤ 3
  · obtain ⟨k, hkj⟩ : ∃ k : Fin 4, (k.1 : ℤ) = j :=
      ⟨⟨j.toNat, by omega⟩, Int.toNat_of_nonneg hj.1⟩
    rw [← hkj]
    exact (congrFun gregorianWeight_half_three_eq_vec.1 k).trans
      (congrFun gregorianWeight_half_three_eq_vec.2 k).symm
  · rw [gregorianWeight_def, gregorianWeight_def,
      genQuadWeight_eq_zero_of_not_mem _ _ 3 3 (by simp only [Finset.mem_Icc]; omega),
      genQuadWeight_eq_zero_of_not_mem _ _ 3 2 (by simp only [Finset.mem_Icc]; omega)]

/-- At `n = 3` and `α = β = 1 / 2`, the `m = 3` and `m = 2` quadrature rules coincide for every
step size `h` and integrand `f`. -/
theorem gregorianQuad_half_three_eq_two (h : ℝ) (f : ℝ → ℝ) :
    gregorianQuad (1 / 2) (1 / 2) 3 3 h f = gregorianQuad (1 / 2) (1 / 2) 3 2 h f := by
  rw [gregorianQuad_eq_sum_gregorianWeight, gregorianQuad_eq_sum_gregorianWeight]
  rw [show min (0 : ℤ) (((3 : ℕ) : ℤ) - (3 : ℕ)) = 0 by decide,
    show max ((3 : ℕ) : ℤ) (3 : ℕ) = 3 by decide,
    show min (0 : ℤ) (((3 : ℕ) : ℤ) - (2 : ℕ)) = 0 by decide,
    show max ((3 : ℕ) : ℤ) (2 : ℕ) = 3 by decide]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [gregorianWeight_half_three_overlap]

/-- Exactness and `O(h ^ 3)` convergence for `α = β = 1 / 2, m = 1` (exact for degree `≤ 1`,
not exact on `t ^ 2`). -/
theorem gregorianQuad_half_one_exact_and_sharp (n : ℕ) :
    (∀ (h : ℝ) (p : ℝ[X]), p.natDegree ≤ 1 →
      gregorianQuad (1 / 2) (1 / 2) n 1 h (fun t ↦ p.eval t) =
        ∫ t in (-(1 / 2 : ℝ) * h)..(((n : ℝ) + 1 / 2) * h), p.eval t) ∧
    (∀ {h : ℝ}, h ≠ 0 → gregorianQuad (1 / 2) (1 / 2) n 1 h (fun t ↦ t ^ 2) ≠
        ∫ t in (-(1 / 2 : ℝ) * h)..(((n : ℝ) + 1 / 2) * h), t ^ 2) ∧
    (∀ {f : ℝ → ℝ}, ContDiff ℝ 2 f → Asymptotics.IsBigO (nhds (0 : ℝ))
      (fun h ↦ (∫ t in (-(1 / 2 : ℝ) * h)..(((n : ℝ) + 1 / 2) * h), f t) -
        gregorianQuad (1 / 2) (1 / 2) n 1 h f) (fun h ↦ h ^ 3)) := by
  refine ⟨fun h _ hp ↦ gregorianQuad_poly_exact (1 / 2) (1 / 2) n 1 h hp, ?_,
    fun hf ↦ integral_sub_gregorianQuad_isBigO (1 / 2) (1 / 2) n 1 hf⟩
  intro h hh heq
  obtain ⟨h0, h1⟩ := endCorrectionRat_one_eval (1 / 2)
  have herr : (∫ t in (-(1 / 2 : ℝ) * h)..(((n : ℝ) + 1 / 2) * h), t ^ 2) -
      gregorianQuad (1 / 2) (1 / 2) n 1 h (fun t ↦ t ^ 2) = (1 / 6 : ℝ) * h ^ 3 := by
    rw [err_pow_scale, integral_pow, gregorianQuad_def, genQuad_def,
      show (1 / 2 : ℝ) = ((1 / 2 : ℚ) : ℝ) by norm_num]
    simp_rw [mul_one]
    rw [sum_range_pow_two]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero,
      Nat.cast_one, endCorrection_ratCast, h0, h1]
    push_cast; ring
  rw [heq, sub_self] at herr
  exact mul_ne_zero (by norm_num) (pow_ne_zero 3 hh) herr.symm

/-- For `α = β = 1 / 2`, `m = 2` and `m = 3` are exact for degree `≤ 3`, and `m = 4` is exact
for degree `≤ 5`. -/
theorem gregorianQuad_half_two_three_four_poly_exact (n : ℕ) (h : ℝ) :
    (∀ p : ℝ[X], p.natDegree ≤ 3 → gregorianQuad (1 / 2) (1 / 2) n 2 h (fun t ↦ p.eval t) =
      ∫ t in (-(1 / 2 : ℝ) * h)..(((n : ℝ) + 1 / 2) * h), p.eval t) ∧
    (∀ p : ℝ[X], p.natDegree ≤ 3 → gregorianQuad (1 / 2) (1 / 2) n 3 h (fun t ↦ p.eval t) =
      ∫ t in (-(1 / 2 : ℝ) * h)..(((n : ℝ) + 1 / 2) * h), p.eval t) ∧
    (∀ p : ℝ[X], p.natDegree ≤ 5 → gregorianQuad (1 / 2) (1 / 2) n 4 h (fun t ↦ p.eval t) =
      ∫ t in (-(1 / 2 : ℝ) * h)..(((n : ℝ) + 1 / 2) * h), p.eval t) :=
  ⟨fun _ hp ↦ gregorianQuad_symm_even_poly_exact (1 / 2) n even_two h hp,
    fun _ hp ↦ gregorianQuad_poly_exact (1 / 2) (1 / 2) n 3 h hp,
    fun _ hp ↦ gregorianQuad_symm_even_poly_exact (1 / 2) n (by decide : Even 4) h hp⟩

private theorem err_half_two_pows (n : ℕ) (h : ℝ) :
    ((∫ t in (-(1 / 2 : ℝ) * h)..(((n : ℝ) + 1 / 2) * h), t ^ 4) -
        gregorianQuad (1 / 2) (1 / 2) n 2 h (fun t ↦ t ^ 4) =
      ((223 * (n : ℝ) - 257) / 240) * h ^ 5) ∧
    ((∫ t in (-(1 / 2 : ℝ) * h)..(((n : ℝ) + 1 / 2) * h), t ^ 5) -
        gregorianQuad (1 / 2) (1 / 2) n 2 h (fun t ↦ t ^ 5) =
      ((5 / 2 : ℝ) * (n : ℝ) * ((223 * (n : ℝ) - 257) / 240)) * h ^ 6) ∧
    ((∫ t in (-(1 / 2 : ℝ) * h)..(((n : ℝ) + 1 / 2) * h), t ^ 6) -
        gregorianQuad (1 / 2) (1 / 2) n 2 h (fun t ↦ t ^ 6) =
      (223 * (n : ℝ) ^ 3 / 48 - 257 * (n : ℝ) ^ 2 / 32 +
        9733 * (n : ℝ) / 1344 - 6829 / 1344) * h ^ 7) := by
  obtain ⟨h0, h1, h2⟩ := endCorrectionRat_two_eval (1 / 2)
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [err_pow_scale, integral_pow, gregorianQuad_def, genQuad_def,
      show (1 / 2 : ℝ) = ((1 / 2 : ℚ) : ℝ) by norm_num]
    simp_rw [mul_one]
    try rw [sum_range_pow_four]
    try rw [sum_range_pow_five]
    try rw [sum_range_pow_six]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero,
      Nat.cast_one, Nat.cast_ofNat, endCorrection_ratCast, h0, h1, h2]
    push_cast; ring

private theorem err_half_three_pows (n : ℕ) (h : ℝ) :
    ((∫ t in (-(1 / 2 : ℝ) * h)..(((n : ℝ) + 1 / 2) * h), t ^ 4) -
        gregorianQuad (1 / 2) (1 / 2) n 3 h (fun t ↦ t ^ 4) =
      (103 / 60 : ℝ) * h ^ 5) ∧
    ((∫ t in (-(1 / 2 : ℝ) * h)..(((n : ℝ) + 1 / 2) * h), t ^ 5) -
        gregorianQuad (1 / 2) (1 / 2) n 3 h (fun t ↦ t ^ 5) =
      ((5 / 2 : ℝ) * (n : ℝ) * (103 / 60)) * h ^ 6) ∧
    ((∫ t in (-(1 / 2 : ℝ) * h)..(((n : ℝ) + 1 / 2) * h), t ^ 6) -
        gregorianQuad (1 / 2) (1 / 2) n 3 h (fun t ↦ t ^ 6) =
      (103 * (n : ℝ) ^ 2 / 8 - 37097 * (n : ℝ) / 1344 + 49367 / 1344) * h ^ 7) := by
  obtain ⟨h0, h1, h2, h3⟩ := endCorrectionRat_three_eval (1 / 2)
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [err_pow_scale, integral_pow, gregorianQuad_def, genQuad_def,
      show (1 / 2 : ℝ) = ((1 / 2 : ℚ) : ℝ) by norm_num]
    simp_rw [mul_one]
    try rw [sum_range_pow_four]
    try rw [sum_range_pow_five]
    try rw [sum_range_pow_six]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero,
      Nat.cast_one, Nat.cast_ofNat, endCorrection_ratCast, h0, h1, h2, h3]
    push_cast; ring

private theorem err_half_four_pow_six (n : ℕ) (h : ℝ) :
    (∫ t in (-(1 / 2 : ℝ) * h)..(((n : ℝ) + 1 / 2) * h), t ^ 6) -
        gregorianQuad (1 / 2) (1 / 2) n 4 h (fun t ↦ t ^ 6) =
      ((32119 * (n : ℝ) - 100601) / 1344) * h ^ 7 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := endCorrectionRat_four_eval (1 / 2)
  rw [err_pow_scale, integral_pow, gregorianQuad_def, genQuad_def,
    show (1 / 2 : ℝ) = ((1 / 2 : ℚ) : ℝ) by norm_num]
  simp_rw [mul_one]
  rw [sum_range_pow_six]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero,
    Nat.cast_one, Nat.cast_ofNat, endCorrection_ratCast, h0, h1, h2, h3, h4]
  push_cast; ring

/-- For `α = β = 1 / 2`, `m = 2` and `m = 3` are not exact on `t ^ 4`, and `m = 4` is not exact
on `t ^ 6` for every `n : ℕ` and `h ≠ 0`. -/
theorem not_exact_half_sharpness (n : ℕ) {h : ℝ} (hh : h ≠ 0) :
    gregorianQuad (1 / 2) (1 / 2) n 2 h (fun t ↦ t ^ 4) ≠
      ∫ t in (-(1 / 2 : ℝ) * h)..(((n : ℝ) + 1 / 2) * h), t ^ 4 ∧
    gregorianQuad (1 / 2) (1 / 2) n 3 h (fun t ↦ t ^ 4) ≠
      ∫ t in (-(1 / 2 : ℝ) * h)..(((n : ℝ) + 1 / 2) * h), t ^ 4 ∧
    gregorianQuad (1 / 2) (1 / 2) n 4 h (fun t ↦ t ^ 6) ≠
      ∫ t in (-(1 / 2 : ℝ) * h)..(((n : ℝ) + 1 / 2) * h), t ^ 6 := by
  refine ⟨fun heq ↦ ?_, fun heq ↦ ?_, fun heq ↦ ?_⟩
  · have herr := (err_half_two_pows n h).1
    rw [heq, sub_self] at herr
    have hlin : (223 * (n : ℝ) - 257) / 240 = 0 :=
      (mul_eq_zero.mp herr.symm).resolve_right (pow_ne_zero 5 hh)
    have hnat : 223 * n = 257 := by exact_mod_cast (by linarith : (223 : ℝ) * n = 257)
    omega
  · have herr := (err_half_three_pows n h).1
    rw [heq, sub_self] at herr
    exact mul_ne_zero (by norm_num) (pow_ne_zero 5 hh) herr.symm
  · have herr := err_half_four_pow_six n h
    rw [heq, sub_self] at herr
    have hlin : (32119 * (n : ℝ) - 100601) / 1344 = 0 :=
      (mul_eq_zero.mp herr.symm).resolve_right (pow_ne_zero 7 hh)
    have hnat : 32119 * n = 100601 := by exact_mod_cast (by linarith : (32119 : ℝ) * n = 100601)
    omega

private theorem err_seven_shift_deg3 {m : ℕ} (hm : m = 2 ∨ m = 3) (n : ℕ) {h : ℝ}
    (hh : ((n : ℝ) + 1) * h = 1) :
    (∫ t in (0 : ℝ)..1, 7 * t ^ 6) -
        gregorianQuad (1 / 2) (1 / 2) n m h (fun t ↦ 7 * (t + h / 2) ^ 6) =
      7 * ((∫ t in (-(1 / 2 : ℝ) * h)..(((n : ℝ) + 1 / 2) * h), t ^ 6) -
          gregorianQuad (1 / 2) (1 / 2) n m h (fun t ↦ t ^ 6)) +
        42 * (h / 2) * ((∫ t in (-(1 / 2 : ℝ) * h)..(((n : ℝ) + 1 / 2) * h), t ^ 5) -
          gregorianQuad (1 / 2) (1 / 2) n m h (fun t ↦ t ^ 5)) +
        105 * (h / 2) ^ 2 * ((∫ t in (-(1 / 2 : ℝ) * h)..(((n : ℝ) + 1 / 2) * h), t ^ 4) -
          gregorianQuad (1 / 2) (1 / 2) n m h (fun t ↦ t ^ 4)) := by
  let a := h / 2
  let c : ℕ → ℝ := fun k ↦
    if k = 0 then 7 * a ^ 6 else if k = 1 then 42 * a ^ 5
    else if k = 2 then 105 * a ^ 4 else if k = 3 then 140 * a ^ 3 else 0
  have hsplit : (fun t : ℝ ↦ 7 * (t + (1 / 2 : ℝ) * h) ^ 6) =
      fun t ↦ (7 * t ^ 6 + 42 * a * t ^ 5 + 105 * a ^ 2 * t ^ 4) + (coeffPoly c 3).eval t :=
    funext fun t ↦ by rw [coeffPoly_eval]; simp [Finset.sum_range_succ, a, c]; ring
  have hpoly : gregorianQuad (1 / 2) (1 / 2) n m h (fun t ↦ (coeffPoly c 3).eval t) =
      ∫ t in (-(1 / 2 : ℝ) * h)..(((n : ℝ) + 1 / 2) * h), (coeffPoly c 3).eval t := by
    rcases hm with rfl | rfl
    · exact gregorianQuad_symm_even_poly_exact (1 / 2) n even_two h (coeffPoly_natDegree_le c 3)
    · exact gregorianQuad_poly_exact (1 / 2) (1 / 2) n 3 h (coeffPoly_natDegree_le c 3)
  rw [err_shifted_half_step (by linarith) (fun t ↦ 7 * t ^ 6) _ (by fun_prop) _ hsplit hpoly,
    intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, gregorianQuad_add, gregorianQuad_add,
    gregorianQuad_smul, gregorianQuad_smul, gregorianQuad_smul]
  dsimp [a]; ring

/-- Quantitative `7 * t ^ 6` test over `[0, 1]` at `α = β = 1 / 2, m = 2`: exact 10-node and
20-node errors and reduction factor `|E_10 / E_20| ∈ (13.4, 13.6)`. -/
theorem err_seven_pow_six_half_two :
    let e10 := (∫ t in (0 : ℝ)..1, 7 * t ^ 6) -
      gregorianQuad (1 / 2) (1 / 2) 9 2 (1 / 10) (fun t ↦ 7 * (t + 1 / 20) ^ 6)
    let e20 := (∫ t in (0 : ℝ)..1, 7 * t ^ 6) -
      gregorianQuad (1 / 2) (1 / 2) 19 2 (1 / 20) (fun t ↦ 7 * (t + 1 / 40) ^ 6)
    e10 = 222829 / 96000000 ∧ e20 = 1059217 / 6144000000 ∧
      13.4 < |e10 / e20| ∧ |e10 / e20| < 13.6 := by
  have he10 : (∫ t in (0 : ℝ)..1, 7 * t ^ 6) -
      gregorianQuad (1 / 2) (1 / 2) 9 2 (1 / 10) (fun t ↦ 7 * (t + 1 / 20) ^ 6) =
      222829 / 96000000 := by
    rw [show (1 / 20 : ℝ) = (1 / 10 : ℝ) / 2 by norm_num,
      err_seven_shift_deg3 (Or.inl rfl) 9 (by norm_num),
      (err_half_two_pows 9 _).1, (err_half_two_pows 9 _).2.1, (err_half_two_pows 9 _).2.2]
    norm_num
  have he20 : (∫ t in (0 : ℝ)..1, 7 * t ^ 6) -
      gregorianQuad (1 / 2) (1 / 2) 19 2 (1 / 20) (fun t ↦ 7 * (t + 1 / 40) ^ 6) =
      1059217 / 6144000000 := by
    rw [show (1 / 40 : ℝ) = (1 / 20 : ℝ) / 2 by norm_num,
      err_seven_shift_deg3 (Or.inl rfl) 19 (by norm_num),
      (err_half_two_pows 19 _).1, (err_half_two_pows 19 _).2.1, (err_half_two_pows 19 _).2.2]
    norm_num
  refine ⟨he10, he20, ?_, ?_⟩ <;> rw [he10, he20] <;> norm_num

/-- Quantitative `7 * t ^ 6` test over `[0, 1]` at `α = β = 1 / 2, m = 3`: exact 10-node and
20-node errors and reduction factor `|E_10 / E_20| ∈ (27.6, 27.8)`. -/
theorem err_seven_pow_six_half_three :
    let e10 := (∫ t in (0 : ℝ)..1, 7 * t ^ 6) -
      gregorianQuad (1 / 2) (1 / 2) 9 3 (1 / 10) (fun t ↦ 7 * (t + 1 / 20) ^ 6)
    let e20 := (∫ t in (0 : ℝ)..1, 7 * t ^ 6) -
      gregorianQuad (1 / 2) (1 / 2) 19 3 (1 / 20) (fun t ↦ 7 * (t + 1 / 40) ^ 6)
    e10 = 640753 / 960000000 ∧ e20 = 247029 / 10240000000 ∧
      27.6 < |e10 / e20| ∧ |e10 / e20| < 27.8 := by
  have he10 : (∫ t in (0 : ℝ)..1, 7 * t ^ 6) -
      gregorianQuad (1 / 2) (1 / 2) 9 3 (1 / 10) (fun t ↦ 7 * (t + 1 / 20) ^ 6) =
      640753 / 960000000 := by
    rw [show (1 / 20 : ℝ) = (1 / 10 : ℝ) / 2 by norm_num,
      err_seven_shift_deg3 (Or.inr rfl) 9 (by norm_num),
      (err_half_three_pows 9 _).1, (err_half_three_pows 9 _).2.1, (err_half_three_pows 9 _).2.2]
    norm_num
  have he20 : (∫ t in (0 : ℝ)..1, 7 * t ^ 6) -
      gregorianQuad (1 / 2) (1 / 2) 19 3 (1 / 20) (fun t ↦ 7 * (t + 1 / 40) ^ 6) =
      247029 / 10240000000 := by
    rw [show (1 / 40 : ℝ) = (1 / 20 : ℝ) / 2 by norm_num,
      err_seven_shift_deg3 (Or.inr rfl) 19 (by norm_num),
      (err_half_three_pows 19 _).1, (err_half_three_pows 19 _).2.1, (err_half_three_pows 19 _).2.2]
    norm_num
  refine ⟨he10, he20, ?_, ?_⟩ <;> rw [he10, he20] <;> norm_num

/-- Quantitative `7 * t ^ 6` test over `[0, 1]` at `α = β = 1 / 2, m = 4`: exact 10-node and
20-node errors and reduction factor `|E_10 / E_20| ∈ (47.2, 47.4)`. -/
theorem err_seven_pow_six_half_four :
    let e10 := (∫ t in (0 : ℝ)..1, 7 * t ^ 6) -
      gregorianQuad (1 / 2) (1 / 2) 9 4 (1 / 10) (fun t ↦ 7 * (t + 1 / 20) ^ 6)
    let e20 := (∫ t in (0 : ℝ)..1, 7 * t ^ 6) -
      gregorianQuad (1 / 2) (1 / 2) 19 4 (1 / 20) (fun t ↦ 7 * (t + 1 / 40) ^ 6)
    e10 = 18847 / 192000000 ∧ e20 = 25483 / 12288000000 ∧
      47.2 < |e10 / e20| ∧ |e10 / e20| < 47.4 := by
  have herr_shift (n : ℕ) {h : ℝ} (hh : ((n : ℝ) + 1) * h = 1) :
      (∫ t in (0 : ℝ)..1, 7 * t ^ 6) -
          gregorianQuad (1 / 2) (1 / 2) n 4 h (fun t ↦ 7 * (t + h / 2) ^ 6) =
        7 * ((∫ t in (-(1 / 2 : ℝ) * h)..(((n : ℝ) + 1 / 2) * h), t ^ 6) -
          gregorianQuad (1 / 2) (1 / 2) n 4 h (fun t ↦ t ^ 6)) := by
    let a := h / 2
    let c : ℕ → ℝ := fun k ↦
      if k = 0 then 7 * a ^ 6 else if k = 1 then 42 * a ^ 5
      else if k = 2 then 105 * a ^ 4 else if k = 3 then 140 * a ^ 3
      else if k = 4 then 105 * a ^ 2 else if k = 5 then 42 * a else 0
    have hsplit : (fun t : ℝ ↦ 7 * (t + (1 / 2 : ℝ) * h) ^ 6) =
        fun t ↦ 7 * t ^ 6 + (coeffPoly c 5).eval t := funext fun t ↦ by
      rw [coeffPoly_eval]; simp [Finset.sum_range_succ, a, c]; ring
    rw [err_shifted_half_step (by linarith) (fun t ↦ 7 * t ^ 6) _ (by fun_prop) _ hsplit
        (gregorianQuad_symm_even_poly_exact (1 / 2) n (by decide : Even 4) h
          (coeffPoly_natDegree_le c 5)),
      intervalIntegral.integral_const_mul, gregorianQuad_smul]
    ring
  have he10 : (∫ t in (0 : ℝ)..1, 7 * t ^ 6) -
      gregorianQuad (1 / 2) (1 / 2) 9 4 (1 / 10) (fun t ↦ 7 * (t + 1 / 20) ^ 6) =
      18847 / 192000000 := by
    rw [show (1 / 20 : ℝ) = (1 / 10 : ℝ) / 2 by norm_num, herr_shift 9 (by norm_num),
      err_half_four_pow_six]
    norm_num
  have he20 : (∫ t in (0 : ℝ)..1, 7 * t ^ 6) -
      gregorianQuad (1 / 2) (1 / 2) 19 4 (1 / 20) (fun t ↦ 7 * (t + 1 / 40) ^ 6) =
      25483 / 12288000000 := by
    rw [show (1 / 40 : ℝ) = (1 / 20 : ℝ) / 2 by norm_num, herr_shift 19 (by norm_num),
      err_half_four_pow_six]
    norm_num
  refine ⟨he10, he20, ?_, ?_⟩ <;> rw [he10, he20] <;> norm_num

/-- Asymptotic convergence `O(h ^ (m + 2))` on `[0, L]` as `n → ∞` for the end-corrected midpoint
rules (`α = β = 1 / 2`, giving `O(h^4), O(h^5), O(h^6)` for `m = 2, 3, 4`). -/
theorem integral_fixed_sub_gregorianQuad_half_isBigO (m : ℕ) {L : ℝ} (hL : 0 < L)
    {f : ℝ → ℝ} (hf : ContDiff ℝ (m + 2) f) :
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ ↦ (∫ t in (0 : ℝ)..L, f t) -
        gregorianQuad (1 / 2) (1 / 2) n m (L / ((n : ℝ) + 1))
          (fun t ↦ f (t + (1 / 2 : ℝ) * (L / ((n : ℝ) + 1)))))
      (fun n : ℕ ↦ (L / ((n : ℝ) + 1)) ^ (m + 2)) := by
  simp_rw [show ∀ n : ℕ, (n : ℝ) + 1 = (n : ℝ) + (1 / 2 : ℝ) + 1 / 2 from fun _ ↦ by ring]
  exact integral_fixed_sub_gregorianQuad_isBigO_atTop (1 / 2) (1 / 2) m hL hf

/-! ### Section 2: Case `α = -1 / 2, -3 / 2, -5 / 2` (Discretized Corrected Midpoint Rule) -/

/-- Exact rational corrections at `α = -1 / 2` and `m = 1`: `-23 / 24, -1 / 24`. -/
theorem endCorrectionRat_neg_half_one :
    (fun i : Fin 2 ↦ endCorrectionRat (-1 / 2) 1 i.1) = ![-23 / 24, -1 / 24] := by
  obtain ⟨h0, h1⟩ := endCorrectionRat_one_eval (-1 / 2)
  ext i; fin_cases i <;> dsimp <;> simp only [h0, h1] <;> norm_num

/-- Combined boundary weights `1 + c_i` at `α = -1 / 2, m = 1` (`1 / 24, 23 / 24`), and their
difference `(1 / 24, -1 / 24)` from the composite midpoint weights `(0, 1)`. -/
theorem combined_boundary_neg_half_one :
    (fun i : Fin 2 ↦ 1 + endCorrection (-1 / 2) 1 i.1) = ![1 / 24, 23 / 24] ∧
    (fun i : Fin 2 ↦ (1 + endCorrection (-1 / 2) 1 i.1) - (![0, 1] : Fin 2 → ℝ) i) =
      ![1 / 24, -1 / 24] := by
  rw [show (-1 / 2 : ℝ) = ((-1 / 2 : ℚ) : ℝ) by norm_num]
  obtain ⟨h0, h1⟩ := endCorrectionRat_one_eval (-1 / 2)
  refine ⟨?_, ?_⟩ <;> ext i <;> fin_cases i <;> dsimp <;> rw [endCorrection_ratCast] <;>
    simp only [h0, h1] <;> norm_num

/-- For `2 ≤ n`, `gregorianQuad (-1 / 2) (-1 / 2) n 1 h f` decomposes as the `(n - 1)`-panel
composite midpoint rule on `[h / 2, (n - 1 / 2) * h]` plus the discrete endpoint corrections. -/
theorem gregorianQuad_neg_half_one_eq_compositeMidpointSum_add {n : ℕ} (hn : 2 ≤ n) (h : ℝ)
    (f : ℝ → ℝ) :
    gregorianQuad (-1 / 2) (-1 / 2) n 1 h f =
      Quadrature.compositeMidpointSum f (h / 2) (((n : ℝ) - 1 / 2) * h) (n - 1) +
        h * ((1 / 24 : ℝ) * f 0 - (1 / 24 : ℝ) * f h) +
        h * (-(1 / 24 : ℝ) * f (((n - 1 : ℕ) : ℝ) * h) + (1 / 24 : ℝ) * f ((n : ℝ) * h)) := by
  rw [Quadrature.compositeMidpointSum_def]
  have hn1 : (n : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : n ≠ 1))
  rw [show (((n : ℝ) - 1 / 2) * h - h / 2) / ((n - 1 : ℕ) : ℝ) = h by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; field_simp [hn1]; ring]
  have hshift : ∑ j ∈ Finset.range (n - 1), f (h / 2 + ((j : ℝ) + 1 / 2) * h) =
      ∑ j ∈ Finset.Icc 1 (n - 1), f ((j : ℝ) * h) :=
    Finset.sum_bij (fun j _ ↦ j + 1)
      (fun j hj ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩)
      (fun _ _ _ _ heq ↦ by omega)
      (fun j hj ↦ ⟨j - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega), by
        have := (Finset.mem_Icc.mp hj).1; omega⟩)
      (fun j _ ↦ by push_cast; congr 1; ring)
  have hsum_split : ∑ i ∈ Finset.range (n + 1), f ((i : ℝ) * h) =
      f 0 + (∑ i ∈ Finset.Icc 1 (n - 1), f ((i : ℝ) * h)) + f ((n : ℝ) * h) := by
    have hsplit : Finset.range (n + 1) = insert 0 (insert n (Finset.Icc 1 (n - 1))) := by
      ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega)]
    simp only [Nat.cast_zero, zero_mul]; ring
  obtain ⟨c0, c1⟩ := endCorrectionRat_one_eval (-1 / 2)
  rw [hshift, gregorianQuad_def, genQuad_def, hsum_split,
    show (-1 / 2 : ℝ) = ((-1 / 2 : ℚ) : ℝ) by norm_num]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero, Nat.cast_one,
    zero_mul, one_mul, sub_zero, endCorrection_ratCast, c0, c1, Nat.cast_sub (by omega : 1 ≤ n)]
  push_cast; ring

/-- Algebraic finite-difference correction identity:
`h * ((1 / 24) * f 0 - (1 / 24) * f h) = -(1 / 24) * h ^ 2 * ((f h - f 0) / h)` for `h ≠ 0`. -/
theorem midpoint_end_corr_eq_27 {h : ℝ} (hh : h ≠ 0) (f : ℝ → ℝ) :
    h * ((1 / 24 : ℝ) * f 0 - (1 / 24 : ℝ) * f h) =
      -(1 / 24 : ℝ) * h ^ 2 * ((f h - f 0) / h) := by
  field_simp [hh]; ring

/-- For `α = β = -1 / 2` and `m = 1`, the rule is exact for degree `≤ 3`, fails on `t ^ 4` for
`n ≠ 1` and `h ≠ 0`, and has `O(h ^ 4)` error for `C^3` integrands. -/
theorem gregorianQuad_neg_half_one_exact_and_sharp (n : ℕ) :
    (∀ (h : ℝ) (p : ℝ[X]), p.natDegree ≤ 3 →
      gregorianQuad (-1 / 2) (-1 / 2) n 1 h (fun t ↦ p.eval t) =
        ∫ t in ((1 / 2 : ℝ) * h)..(((n : ℝ) - 1 / 2) * h), p.eval t) ∧
    (n ≠ 1 → ∀ {h : ℝ}, h ≠ 0 →
      gregorianQuad (-1 / 2) (-1 / 2) n 1 h (fun t ↦ t ^ 4) ≠
        ∫ t in ((1 / 2 : ℝ) * h)..(((n : ℝ) - 1 / 2) * h), t ^ 4) ∧
    (∀ {f : ℝ → ℝ}, ContDiff ℝ 3 f → Asymptotics.IsBigO (nhds (0 : ℝ))
      (fun h ↦ (∫ t in ((1 / 2 : ℝ) * h)..(((n : ℝ) - 1 / 2) * h), f t) -
        gregorianQuad (-1 / 2) (-1 / 2) n 1 h f) (fun h ↦ h ^ 4)) := by
  refine ⟨fun h _ hp ↦ ?_, fun hn h hh heq ↦ ?_, fun {f} hf ↦ ?_⟩
  · have hex := gregorianQuad_half_int_odd_poly_exact 0 n h hp
    rwa [show -((0 : ℕ) : ℝ) - 1 / 2 = -1 / 2 by norm_num, show (2 * 0 + 1 : ℕ) = 1 from rfl,
      show -(-1 / 2 : ℝ) * h = (1 / 2 : ℝ) * h by ring,
      show ((n : ℝ) + (-1 / 2 : ℝ)) * h = ((n : ℝ) - 1 / 2) * h by ring] at hex
  · obtain ⟨c0, c1⟩ := endCorrectionRat_one_eval (-1 / 2)
    have herr : (∫ t in ((1 / 2 : ℝ) * h)..(((n : ℝ) - 1 / 2) * h), t ^ 4) -
        gregorianQuad (-1 / 2) (-1 / 2) n 1 h (fun t ↦ t ^ 4) =
        (-17 * ((n : ℝ) - 1) / 240) * h ^ 5 := by
      rw [show (1 / 2 : ℝ) * h = -(-1 / 2 : ℝ) * h by ring,
        show ((n : ℝ) - 1 / 2) * h = ((n : ℝ) + (-1 / 2 : ℝ)) * h by ring,
        err_pow_scale, integral_pow, gregorianQuad_def, genQuad_def,
        show (-1 / 2 : ℝ) = ((-1 / 2 : ℚ) : ℝ) by norm_num]
      simp_rw [mul_one]
      rw [sum_range_pow_four]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero,
        Nat.cast_one, endCorrection_ratCast, c0, c1]
      push_cast; ring
    rw [heq, sub_self] at herr
    have hlin : -17 * ((n : ℝ) - 1) / 240 = 0 :=
      (mul_eq_zero.mp herr.symm).resolve_right (pow_ne_zero 5 hh)
    exact hn (by exact_mod_cast (by linarith : (n : ℝ) = 1))
  · have ho := integral_sub_gregorianQuad_half_int_odd_isBigO 0 n hf
    refine ho.congr' (Filter.EventuallyEq.of_eq (funext fun h ↦ ?_)) Filter.EventuallyEq.rfl
    rw [show -((0 : ℕ) : ℝ) - 1 / 2 = -1 / 2 by norm_num, show (2 * 0 + 1 : ℕ) = 1 from rfl,
      show -(-1 / 2 : ℝ) * h = (1 / 2 : ℝ) * h by ring,
      show ((n : ℝ) + (-1 / 2 : ℝ)) * h = ((n : ℝ) - 1 / 2) * h by ring]

/-- Simpson's weights `(1/3, 4/3, 1/3)` lie `2 / 3` of the way from trapezoidal weights `(1, 0, 1)`
to midpoint weights `(0, 2, 0)`. -/
theorem simpson_weights_eq_convex_comb :
    (![1 / 3, 4 / 3, 1 / 3] : Fin 3 → ℝ) =
      (1 / 3 : ℝ) • ![1, 0, 1] + (2 / 3 : ℝ) • ![0, 2, 0] := by
  ext i; fin_cases i <;> (dsimp; norm_num)

/-- Higher half-integer odd-`m` rules (`α = -3 / 2, m = 3` and `α = -5 / 2, m = 5`):
vanishing `diffCoeff (-3 / 2) 4 = 0` and `diffCoeff (-5 / 2) 6 = 0`, exactness up to degree `5`
and `7`, and `O(h ^ 6)` / `O(h ^ 8)` convergence. -/
theorem gregorianQuad_higher_half_int_odd :
    diffCoeff (-3 / 2) 4 = 0 ∧ diffCoeff (-5 / 2) 6 = 0 ∧
    (∀ (n : ℕ) (h : ℝ) (p : ℝ[X]), p.natDegree ≤ 5 →
      gregorianQuad (-3 / 2) (-3 / 2) n 3 h (fun t ↦ p.eval t) =
        ∫ t in ((3 / 2 : ℝ) * h)..(((n : ℝ) - 3 / 2) * h), p.eval t) ∧
    (∀ (n : ℕ) (h : ℝ) (p : ℝ[X]), p.natDegree ≤ 7 →
      gregorianQuad (-5 / 2) (-5 / 2) n 5 h (fun t ↦ p.eval t) =
        ∫ t in ((5 / 2 : ℝ) * h)..(((n : ℝ) - 5 / 2) * h), p.eval t) ∧
    (∀ (n : ℕ) {f : ℝ → ℝ}, ContDiff ℝ 5 f → Asymptotics.IsBigO (nhds (0 : ℝ))
      (fun h ↦ (∫ t in ((3 / 2 : ℝ) * h)..(((n : ℝ) - 3 / 2) * h), f t) -
        gregorianQuad (-3 / 2) (-3 / 2) n 3 h f) (fun h ↦ h ^ 6)) ∧
    (∀ (n : ℕ) {f : ℝ → ℝ}, ContDiff ℝ 7 f → Asymptotics.IsBigO (nhds (0 : ℝ))
      (fun h ↦ (∫ t in ((5 / 2 : ℝ) * h)..(((n : ℝ) - 5 / 2) * h), f t) -
        gregorianQuad (-5 / 2) (-5 / 2) n 5 h f) (fun h ↦ h ^ 8)) := by
  refine ⟨?_, ?_, fun n h _ hp ↦ ?_, fun n h _ hp ↦ ?_, fun n {f} hf ↦ ?_, fun n {f} hf ↦ ?_⟩
  · rw [show (-3 / 2 : ℝ) = -((1 : ℕ) : ℝ) - 1 / 2 by norm_num]
    exact diffCoeff_half_int_vanish 1
  · rw [show (-5 / 2 : ℝ) = -((2 : ℕ) : ℝ) - 1 / 2 by norm_num]
    exact diffCoeff_half_int_vanish 2
  · have hex := gregorianQuad_half_int_odd_poly_exact 1 n h hp
    rwa [show -((1 : ℕ) : ℝ) - 1 / 2 = -3 / 2 by norm_num, show (2 * 1 + 1 : ℕ) = 3 from rfl,
      show -(-3 / 2 : ℝ) * h = (3 / 2 : ℝ) * h by ring,
      show ((n : ℝ) + (-3 / 2 : ℝ)) * h = ((n : ℝ) - 3 / 2) * h by ring] at hex
  · have hex := gregorianQuad_half_int_odd_poly_exact 2 n h hp
    rwa [show -((2 : ℕ) : ℝ) - 1 / 2 = -5 / 2 by norm_num, show (2 * 2 + 1 : ℕ) = 5 from rfl,
      show -(-5 / 2 : ℝ) * h = (5 / 2 : ℝ) * h by ring,
      show ((n : ℝ) + (-5 / 2 : ℝ)) * h = ((n : ℝ) - 5 / 2) * h by ring] at hex
  · have ho := integral_sub_gregorianQuad_half_int_odd_isBigO 1 n hf
    refine ho.congr' (Filter.EventuallyEq.of_eq (funext fun h ↦ ?_)) Filter.EventuallyEq.rfl
    rw [show -((1 : ℕ) : ℝ) - 1 / 2 = -3 / 2 by norm_num, show (2 * 1 + 1 : ℕ) = 3 from rfl,
      show -(-3 / 2 : ℝ) * h = (3 / 2 : ℝ) * h by ring,
      show ((n : ℝ) + (-3 / 2 : ℝ)) * h = ((n : ℝ) - 3 / 2) * h by ring]
  · have ho := integral_sub_gregorianQuad_half_int_odd_isBigO 2 n hf
    refine ho.congr' (Filter.EventuallyEq.of_eq (funext fun h ↦ ?_)) Filter.EventuallyEq.rfl
    rw [show -((2 : ℕ) : ℝ) - 1 / 2 = -5 / 2 by norm_num, show (2 * 2 + 1 : ℕ) = 5 from rfl,
      show -(-5 / 2 : ℝ) * h = (5 / 2 : ℝ) * h by ring,
      show ((n : ℝ) + (-5 / 2 : ℝ)) * h = ((n : ℝ) - 5 / 2) * h by ring]

/-! ### Section 3: Asymmetrical Rules (`β ≠ α`, `midpoint.tex` lines 842–891) -/

/-- Non-overlapping semi-open weights for `α = 1 / 2, β = 0, m = 2` (`5 ≤ n`): left
`13/12, 7/8, 25/24`, interior `1`, right (`n-2, n-1, n`) `23/24, 7/6, 3/8`. -/
theorem gregorianWeight_semi_open_two_nonoverlap {n : ℕ} (hn : 5 ≤ n) :
    (fun i : Fin 3 ↦ gregorianWeight (1 / 2) 0 n 2 i.1) = ![13 / 12, 7 / 8, 25 / 24] ∧
    (∀ i : ℕ, 2 < i → i < n - 2 → gregorianWeight (1 / 2) 0 n 2 i = 1) ∧
    (fun i : Fin 3 ↦ gregorianWeight (1 / 2) 0 n 2 (((n - 2 + i.1 : ℕ) : ℤ))) =
      ![23 / 24, 7 / 6, 3 / 8] := by
  obtain ⟨d0, d1, d2⟩ := endCorrectionRat_two_eval 0
  refine ⟨?_, fun i hlo hhi ↦ gregorianWeight_nonoverlap_interior _ _ hlo hhi, ?_⟩
  · ext i; rw [gregorianWeight_nonoverlap_left _ _ hn (by omega : i.1 ≤ 2)]
    exact congrFun combined_boundary_half_two i
  · ext i
    rw [show ((n - 2 + i.1 : ℕ) : ℤ) = ((n - (2 - i.1) : ℕ) : ℤ) by omega,
      gregorianWeight_nonoverlap_right _ _ hn (by omega : 2 - i.1 ≤ 2),
      show (0 : ℝ) = ((0 : ℚ) : ℝ) by norm_num]
    fin_cases i <;> dsimp <;> rw [endCorrection_ratCast] <;> simp only [d0, d1, d2] <;> norm_num

/-- Non-overlapping semi-open weights for `α = 1 / 2, β = 0, m = 3` (`7 ≤ n`): left
`6463/5760, 4371/5760, 6669/5760, 5537/5760`, interior `1`, right (`n-3..n`)
`739/720, 211/240, 299/240, 251/720`. -/
theorem gregorianWeight_semi_open_three_nonoverlap {n : ℕ} (hn : 7 ≤ n) :
    (fun i : Fin 4 ↦ gregorianWeight (1 / 2) 0 n 3 i.1) =
      ![6463 / 5760, 4371 / 5760, 6669 / 5760, 5537 / 5760] ∧
    (∀ i : ℕ, 3 < i → i < n - 3 → gregorianWeight (1 / 2) 0 n 3 i = 1) ∧
    (fun i : Fin 4 ↦ gregorianWeight (1 / 2) 0 n 3 (((n - 3 + i.1 : ℕ) : ℤ))) =
      ![739 / 720, 211 / 240, 299 / 240, 251 / 720] := by
  obtain ⟨d0, d1, d2, d3⟩ := endCorrectionRat_three_eval 0
  refine ⟨?_, fun i hlo hhi ↦ gregorianWeight_nonoverlap_interior _ _ hlo hhi, ?_⟩
  · ext i; rw [gregorianWeight_nonoverlap_left _ _ hn (by omega : i.1 ≤ 3)]
    exact congrFun combined_boundary_half_three i
  · ext i
    rw [show ((n - 3 + i.1 : ℕ) : ℤ) = ((n - (3 - i.1) : ℕ) : ℤ) by omega,
      gregorianWeight_nonoverlap_right _ _ hn (by omega : 3 - i.1 ≤ 3),
      show (0 : ℝ) = ((0 : ℚ) : ℝ) by norm_num]
    fin_cases i <;> dsimp <;> rw [endCorrection_ratCast] <;>
      simp only [d0, d1, d2, d3] <;> norm_num

/-- Exactness and sharpness for semi-open `α = 1 / 2, β = 0, m = 2`: exact up to degree `2`,
fails on `t ^ 3` whenever `h ≠ 0`. -/
theorem gregorianQuad_semi_open_two_exact_and_sharp (n : ℕ) :
    (∀ (h : ℝ) (p : ℝ[X]), p.natDegree ≤ 2 →
      gregorianQuad (1 / 2) 0 n 2 h (fun t ↦ p.eval t) =
        ∫ t in (-(1 / 2 : ℝ) * h)..((n : ℝ) * h), p.eval t) ∧
    (∀ {h : ℝ}, h ≠ 0 →
      gregorianQuad (1 / 2) 0 n 2 h (fun t ↦ t ^ 3) ≠
        ∫ t in (-(1 / 2 : ℝ) * h)..((n : ℝ) * h), t ^ 3) :=
  ⟨fun h _ hp ↦ by simpa [add_zero] using gregorianQuad_poly_exact (1 / 2) 0 n 2 h hp,
    fun hh ↦ by simpa [add_zero] using not_exact_asym_succ n hh⟩

private theorem err_semi_open_two_pows (n : ℕ) (h : ℝ) :
    ((∫ t in (-(1 / 2 : ℝ) * h)..(((n : ℝ) + 0) * h), t ^ 3) -
        gregorianQuad (1 / 2) 0 n 2 h (fun t ↦ t ^ 3) = (-25 / 64 : ℝ) * h ^ 4) ∧
    ((∫ t in (-(1 / 2 : ℝ) * h)..(((n : ℝ) + 0) * h), t ^ 4) -
        gregorianQuad (1 / 2) 0 n 2 h (fun t ↦ t ^ 4) =
      (-(304 * (n : ℝ) + 17) / 480) * h ^ 5) := by
  obtain ⟨c0, c1, c2⟩ := endCorrectionRat_two_eval (1 / 2)
  obtain ⟨d0, d1, d2⟩ := endCorrectionRat_two_eval 0
  refine ⟨?_, ?_⟩ <;>
  · rw [err_pow_scale, integral_pow, gregorianQuad_def, genQuad_def,
      show (1 / 2 : ℝ) = ((1 / 2 : ℚ) : ℝ) by norm_num,
      show (0 : ℝ) = ((0 : ℚ) : ℝ) by norm_num]
    simp_rw [mul_one]
    try rw [sum_range_pow_three]
    try rw [sum_range_pow_four]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero,
      Nat.cast_one, Nat.cast_ofNat, endCorrection_ratCast, c0, c1, c2, d0, d1, d2]
    push_cast; ring

private theorem err_semi_open_three_pow_four (n : ℕ) (h : ℝ) :
    (∫ t in (-(1 / 2 : ℝ) * h)..(((n : ℝ) + 0) * h), t ^ 4) -
        gregorianQuad (1 / 2) 0 n 3 h (fun t ↦ t ^ 4) = (49 / 120 : ℝ) * h ^ 5 := by
  obtain ⟨c0, c1, c2, c3⟩ := endCorrectionRat_three_eval (1 / 2)
  obtain ⟨d0, d1, d2, d3⟩ := endCorrectionRat_three_eval 0
  rw [err_pow_scale, integral_pow, gregorianQuad_def, genQuad_def,
    show (1 / 2 : ℝ) = ((1 / 2 : ℚ) : ℝ) by norm_num,
    show (0 : ℝ) = ((0 : ℚ) : ℝ) by norm_num]
  simp_rw [mul_one]
  rw [sum_range_pow_four]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero,
    Nat.cast_one, Nat.cast_ofNat, endCorrection_ratCast, c0, c1, c2, c3, d0, d1, d2, d3]
  push_cast; ring

/-- Exactness and sharpness for semi-open `α = 1 / 2, β = 0, m = 3`: exact up to degree `3`,
fails on `t ^ 4` for every `n : ℕ` and `h ≠ 0`. -/
theorem gregorianQuad_semi_open_three_exact_and_sharp (n : ℕ) :
    (∀ (h : ℝ) (p : ℝ[X]), p.natDegree ≤ 3 →
      gregorianQuad (1 / 2) 0 n 3 h (fun t ↦ p.eval t) =
        ∫ t in (-(1 / 2 : ℝ) * h)..((n : ℝ) * h), p.eval t) ∧
    (∀ {h : ℝ}, h ≠ 0 →
      gregorianQuad (1 / 2) 0 n 3 h (fun t ↦ t ^ 4) ≠
        ∫ t in (-(1 / 2 : ℝ) * h)..((n : ℝ) * h), t ^ 4) := by
  refine ⟨fun h _ hp ↦ by simpa [add_zero] using gregorianQuad_poly_exact (1 / 2) 0 n 3 h hp, ?_⟩
  intro h hh heq
  have herr := err_semi_open_three_pow_four n h
  simp only [add_zero] at herr; rw [heq, sub_self] at herr
  exact mul_ne_zero (by norm_num) (pow_ne_zero 5 hh) herr.symm

/-- Quantitative `5 * t ^ 4` test over `[0, 1]` for semi-open `α = 1 / 2, β = 0, m = 2`:
exact 10-node and 20-node errors and reduction factor `|E_10 / E_20| ∈ (18.4, 18.6)`. -/
theorem err_five_pow_four_semi_open_two :
    let e10 := (∫ t in (0 : ℝ)..1, 5 * t ^ 4) -
      gregorianQuad (1 / 2) 0 9 2 (2 / 19) (fun t ↦ 5 * (t + 1 / 19) ^ 4)
    let e20 := (∫ t in (0 : ℝ)..1, 5 * t ^ 4) -
      gregorianQuad (1 / 2) 0 19 2 (2 / 39) (fun t ↦ 5 * (t + 1 / 39) ^ 4)
    e10 = -3128 / 7428297 ∧ e20 = -2056 / 90224199 ∧
      18.4 < |e10 / e20| ∧ |e10 / e20| < 18.6 := by
  have herr_shift (n : ℕ) {h : ℝ} (hh : ((n : ℝ) + 1 / 2) * h = 1) :
      (∫ t in (0 : ℝ)..1, 5 * t ^ 4) -
          gregorianQuad (1 / 2) 0 n 2 h (fun t ↦ 5 * (t + h / 2) ^ 4) =
        5 * ((∫ t in (-(1 / 2 : ℝ) * h)..(((n : ℝ) + 0) * h), t ^ 4) -
            gregorianQuad (1 / 2) 0 n 2 h (fun t ↦ t ^ 4)) +
          20 * (h / 2) * ((∫ t in (-(1 / 2 : ℝ) * h)..(((n : ℝ) + 0) * h), t ^ 3) -
            gregorianQuad (1 / 2) 0 n 2 h (fun t ↦ t ^ 3)) := by
    let a := h / 2
    let c : ℕ → ℝ := fun k ↦
      if k = 0 then 5 * a ^ 4 else if k = 1 then 20 * a ^ 3 else if k = 2 then 30 * a ^ 2 else 0
    have hsplit : (fun t : ℝ ↦ 5 * (t + (1 / 2 : ℝ) * h) ^ 4) =
        fun t ↦ (5 * t ^ 4 + 20 * a * t ^ 3) + (coeffPoly c 2).eval t := funext fun t ↦ by
      rw [coeffPoly_eval]; simp [Finset.sum_range_succ, a, c]; ring
    rw [err_shifted_half_step (by linarith) (fun t ↦ 5 * t ^ 4) _ (by fun_prop) _ hsplit
        (gregorianQuad_poly_exact (1 / 2) 0 n 2 h (coeffPoly_natDegree_le c 2)),
      intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      gregorianQuad_add, gregorianQuad_smul, gregorianQuad_smul]
    dsimp [a]; ring
  have he10 : (∫ t in (0 : ℝ)..1, 5 * t ^ 4) -
      gregorianQuad (1 / 2) 0 9 2 (2 / 19) (fun t ↦ 5 * (t + 1 / 19) ^ 4) =
      -3128 / 7428297 := by
    rw [show (1 / 19 : ℝ) = (2 / 19 : ℝ) / 2 by norm_num, herr_shift 9 (by norm_num),
      (err_semi_open_two_pows 9 _).2, (err_semi_open_two_pows 9 _).1]; norm_num
  have he20 : (∫ t in (0 : ℝ)..1, 5 * t ^ 4) -
      gregorianQuad (1 / 2) 0 19 2 (2 / 39) (fun t ↦ 5 * (t + 1 / 39) ^ 4) =
      -2056 / 90224199 := by
    rw [show (1 / 39 : ℝ) = (2 / 39 : ℝ) / 2 by norm_num, herr_shift 19 (by norm_num),
      (err_semi_open_two_pows 19 _).2, (err_semi_open_two_pows 19 _).1]; norm_num
  refine ⟨he10, he20, ?_, ?_⟩ <;> rw [he10, he20] <;> norm_num

/-- Quantitative `5 * t ^ 4` test over `[0, 1]` for semi-open `α = 1 / 2, β = 0, m = 3`:
exact 10-node and 20-node errors and reduction factor `|E_10 / E_20| ∈ (36.3, 36.5)`. -/
theorem err_five_pow_four_semi_open_three :
    let e10 := (∫ t in (0 : ℝ)..1, 5 * t ^ 4) -
      gregorianQuad (1 / 2) 0 9 3 (2 / 19) (fun t ↦ 5 * (t + 1 / 19) ^ 4)
    let e20 := (∫ t in (0 : ℝ)..1, 5 * t ^ 4) -
      gregorianQuad (1 / 2) 0 19 3 (2 / 39) (fun t ↦ 5 * (t + 1 / 39) ^ 4)
    e10 = 196 / 7428297 ∧ e20 = 196 / 270672597 ∧
      36.3 < |e10 / e20| ∧ |e10 / e20| < 36.5 := by
  have herr_shift (n : ℕ) {h : ℝ} (hh : ((n : ℝ) + 1 / 2) * h = 1) :
      (∫ t in (0 : ℝ)..1, 5 * t ^ 4) -
          gregorianQuad (1 / 2) 0 n 3 h (fun t ↦ 5 * (t + h / 2) ^ 4) =
        5 * ((∫ t in (-(1 / 2 : ℝ) * h)..(((n : ℝ) + 0) * h), t ^ 4) -
          gregorianQuad (1 / 2) 0 n 3 h (fun t ↦ t ^ 4)) := by
    let a := h / 2
    let c : ℕ → ℝ := fun k ↦
      if k = 0 then 5 * a ^ 4 else if k = 1 then 20 * a ^ 3
      else if k = 2 then 30 * a ^ 2 else if k = 3 then 20 * a else 0
    have hsplit : (fun t : ℝ ↦ 5 * (t + (1 / 2 : ℝ) * h) ^ 4) =
        fun t ↦ 5 * t ^ 4 + (coeffPoly c 3).eval t := funext fun t ↦ by
      rw [coeffPoly_eval]; simp [Finset.sum_range_succ, a, c]; ring
    rw [err_shifted_half_step (by linarith) (fun t ↦ 5 * t ^ 4) _ (by fun_prop) _ hsplit
        (gregorianQuad_poly_exact (1 / 2) 0 n 3 h (coeffPoly_natDegree_le c 3)),
      intervalIntegral.integral_const_mul, gregorianQuad_smul]
    ring
  have he10 : (∫ t in (0 : ℝ)..1, 5 * t ^ 4) -
      gregorianQuad (1 / 2) 0 9 3 (2 / 19) (fun t ↦ 5 * (t + 1 / 19) ^ 4) = 196 / 7428297 := by
    rw [show (1 / 19 : ℝ) = (2 / 19 : ℝ) / 2 by norm_num, herr_shift 9 (by norm_num),
      err_semi_open_three_pow_four]; norm_num
  have he20 : (∫ t in (0 : ℝ)..1, 5 * t ^ 4) -
      gregorianQuad (1 / 2) 0 19 3 (2 / 39) (fun t ↦ 5 * (t + 1 / 39) ^ 4) =
      196 / 270672597 := by
    rw [show (1 / 39 : ℝ) = (2 / 39 : ℝ) / 2 by norm_num, herr_shift 19 (by norm_num),
      err_semi_open_three_pow_four]; norm_num
  refine ⟨he10, he20, ?_, ?_⟩ <;> rw [he10, he20] <;> norm_num

/-- Asymptotic convergence `O(h ^ (m + 2))` on `[0, L]` for semi-open `α = 1 / 2, β = 0`
(`O(h^4)` at `m = 2`, `O(h^5)` at `m = 3`). -/
theorem integral_fixed_sub_gregorianQuad_semi_open_isBigO (m : ℕ) {L : ℝ} (hL : 0 < L)
    {f : ℝ → ℝ} (hf : ContDiff ℝ (m + 2) f) :
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ ↦ (∫ t in (0 : ℝ)..L, f t) -
        gregorianQuad (1 / 2) 0 n m (L / ((n : ℝ) + 1 / 2))
          (fun t ↦ f (t + (1 / 2 : ℝ) * (L / ((n : ℝ) + 1 / 2)))))
      (fun n : ℕ ↦ (L / ((n : ℝ) + 1 / 2)) ^ (m + 2)) := by
  simpa [add_zero] using integral_fixed_sub_gregorianQuad_isBigO_atTop (1 / 2) 0 m hL hf

/-! #### Backward Adams–Bashforth (`α = 1, β = -2, m = n = 2`) -/

/-- Weights and extrapolation formula for backward 3-step Adams–Bashforth
(`α = 1, β = -2, m = n = 2`) on `[-h, 0]`, exact for polynomials of degree `≤ 2`. -/
theorem gregorianQuad_backward_ab3 (h : ℝ) (f : ℝ → ℝ) :
    (fun j : Fin 3 ↦ gregorianWeight 1 (-2) 2 2 j.1) = ![23 / 12, -4 / 3, 5 / 12] ∧
    gregorianQuad 1 (-2) 2 2 h f =
      h * ((23 / 12) * f 0 - (4 / 3) * f h + (5 / 12) * f (2 * h)) ∧
    (∀ p : ℝ[X], p.natDegree ≤ 2 →
      gregorianQuad 1 (-2) 2 2 h (fun t ↦ p.eval t) = ∫ t in (-h)..0, p.eval t) := by
  obtain ⟨c0, c1, c2⟩ := endCorrectionRat_two_eval 1
  obtain ⟨d0, d1, d2⟩ := endCorrectionRat_two_eval (-2)
  refine ⟨?_, ?_, fun _ hp ↦ ?_⟩
  · rw [show (1 : ℝ) = ((1 : ℚ) : ℝ) by norm_num,
      show (-2 : ℝ) = ((-2 : ℚ) : ℝ) by norm_num]
    ext j; rw [gregorianWeight_fin]; fin_cases j <;> dsimp <;>
      simp only [endCorrection_ratCast, c0, c1, c2, d0, d1, d2] <;> norm_num
  · rw [gregorianQuad_def, genQuad_def, show (1 : ℝ) = ((1 : ℚ) : ℝ) by norm_num,
      show (-2 : ℝ) = ((-2 : ℚ) : ℝ) by norm_num]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero,
      Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, endCorrection_ratCast, c0, c1, c2,
      d0, d1, d2]
    push_cast; ring
  · simpa [show -((1 : ℝ)) * h = -h by ring, show ((2 : ℝ) + -2) * h = 0 by ring] using
      gregorianQuad_poly_exact 1 (-2) 2 2 h hp

/-! #### General Forward Adams–Bashforth Correspondence (`α = -m = -n, β = 1`) -/

/-- Quadrature sum formula for the forward Adams–Bashforth configuration `α = -m = -n, β = 1`. -/
theorem gregorianQuad_forward_ab (m : ℕ) (h : ℝ) (f : ℝ → ℝ) :
    gregorianQuad (-(m : ℝ)) 1 m m h f =
      h * ∑ j ∈ Finset.range (m + 1),
        gregorianWeight (-(m : ℝ)) 1 m m (j : ℤ) * f ((j : ℝ) * h) := by
  rw [gregorianQuad_eq_sum_gregorianWeight, show min 0 ((m : ℤ) - m) = 0 by omega,
    show max (m : ℤ) m = m by omega]
  congr 1
  rw [show Finset.Icc (0 : ℤ) m = (Finset.range (m + 1)).map ⟨Nat.cast, Nat.cast_injective⟩ from by
      ext j; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range,
        Function.Embedding.coeFn_mk]
      exact ⟨fun hj ↦ ⟨j.toNat, by omega, by omega⟩, fun ⟨k, hk, hkj⟩ ↦ by omega⟩,
    Finset.sum_map]
  exact Finset.sum_congr rfl fun _ _ ↦ rfl

/-- Polynomial exactness of the forward Adams–Bashforth Gregorian rule (`α = -m = -n, β = 1`) for
all polynomials of degree `≤ m` over `[m * h, (m + 1) * h]`. -/
theorem gregorianQuad_forward_ab_poly_exact (m : ℕ) (h : ℝ) {p : ℝ[X]} (hp : p.natDegree ≤ m) :
    gregorianQuad (-(m : ℝ)) 1 m m h (fun t ↦ p.eval t) =
      ∫ t in ((m : ℝ) * h)..(((m + 1 : ℕ) : ℝ) * h), p.eval t := by
  simpa [neg_neg, Nat.cast_add, Nat.cast_one] using
    gregorianQuad_poly_exact (-(m : ℝ)) 1 m m h hp

/-- Lag-indexed forward Adams–Bashforth weights induced by the generalized Gregorian rule with
`α = -m = -n` and `β = 1`: `gregorianABLag m ℓ = gregorianWeight (-m) 1 m m (m - ℓ)`. -/
@[expose] noncomputable def gregorianABLag (m : ℕ) : Fin (m + 1) → ℝ :=
  fun ℓ ↦ gregorianWeight (-(m : ℝ)) 1 m m ((m - ℓ.1 : ℕ) : ℤ)

/-- Definitional unfolding of `gregorianABLag`. -/
theorem gregorianABLag_def (m : ℕ) :
    gregorianABLag m = fun ℓ ↦ gregorianWeight (-(m : ℝ)) 1 m m ((m - ℓ.1 : ℕ) : ℤ) := rfl

/-- Evaluation formula for `gregorianABLag`. -/
@[simp]
theorem gregorianABLag_apply (m : ℕ) (ℓ : Fin (m + 1)) :
    gregorianABLag m ℓ = gregorianWeight (-(m : ℝ)) 1 m m ((m - ℓ.1 : ℕ) : ℤ) := rfl

private theorem sum_adamsAlpha_mul_eval {k : ℕ} (hk : 1 ≤ k) (f : ℝ → ℝ) :
    ∑ j : Fin (k + 1), LinearMultistep.adamsAlpha k j * f (j : ℝ) =
      f (k : ℝ) - f ((k - 1 : ℕ) : ℝ) := by
  rw [Fin.sum_univ_castSucc, LinearMultistep.adamsAlpha_last, Fin.val_last, one_mul]
  have hinit : (∑ j : Fin k, LinearMultistep.adamsAlpha k (Fin.castSucc j) *
      f ((Fin.castSucc j : Fin (k + 1)) : ℕ)) = -f ((k - 1 : ℕ) : ℝ) := by
    rw [Finset.sum_eq_single ⟨k - 1, by omega⟩]
    · have hpred : Fin.castSucc (⟨k - 1, by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ := rfl
      rw [hpred, LinearMultistep.adamsAlpha_pred hk]; dsimp; ring
    · intro j _ hj
      have hjlt : (j : ℕ) + 1 < k := by
        have hne : (j : ℕ) ≠ k - 1 := fun h ↦ hj (Fin.ext h)
        have := j.isLt; omega
      rw [LinearMultistep.adamsAlpha_of_lt_pred hjlt, zero_mul]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  simp only [Fin.val_castSucc] at hinit ⊢
  rw [hinit]; ring

/-- **General Forward Adams–Bashforth Order Theorem**: for every `m : ℕ`, the `(m + 1)`-step
explicit Adams–Bashforth method `LinearMultistep.adamsBashforth (m + 1) (gregorianABLag m)` is
consistent of order `m + 1`. -/
theorem isConsistentOfOrder_adamsBashforth_gregorianABLag (m : ℕ) :
    (LinearMultistep.adamsBashforth (m + 1) (gregorianABLag m)).IsConsistentOfOrder (m + 1) := by
  rw [LinearMultistep.isConsistentOfOrder_iff_polynomial_defect_eq_zero]
  intro P hPdeg
  have hP'_deg : P.derivative.natDegree ≤ m := by
    have hnat : P.natDegree ≤ m + 1 := Polynomial.natDegree_le_iff_degree_le.mpr hPdeg
    exact (Polynomial.natDegree_derivative_le P).trans (by omega)
  rw [LinearMultistep.multistepDefect_apply]
  simp only [zero_add, mul_one, one_mul, smul_eq_mul, Finset.sum_sub_distrib,
    LinearMultistep.adamsBashforth_alpha, LinearMultistep.adamsBashforth_beta]
  rw [sum_adamsAlpha_mul_eval (by omega : 1 ≤ m + 1) (fun t ↦ P.eval t),
    show ((m + 1 - 1 : ℕ) : ℝ) = (m : ℝ) by simp]
  have hftc : P.eval ((m + 1 : ℕ) : ℝ) - P.eval (m : ℝ) =
      ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), P.derivative.eval t :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ P.hasDerivAt x)
      ((poly_continuous P.derivative).intervalIntegrable _ _)).symm
  have hquad_eq :
      (∑ j : Fin (m + 2), LinearMultistep.adamsBashforthBeta (gregorianABLag m) j *
        P.derivative.eval (j : ℝ)) =
      gregorianQuad (-(m : ℝ)) 1 m m 1 (fun t ↦ P.derivative.eval t) := by
    rw [Fin.sum_univ_castSucc, LinearMultistep.adamsBashforthBeta_last, zero_mul, add_zero]
    simp only [Fin.val_castSucc, LinearMultistep.adamsBashforthBeta_castSucc, gregorianABLag_apply]
    rw [gregorianQuad_forward_ab, one_mul, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hjle : j.1 ≤ m := Nat.lt_succ_iff.mp j.isLt
    rw [show m + 1 - 1 - j.1 = m - j.1 by omega, show m - (m - j.1) = j.1 by omega, mul_one]
  rw [hftc, hquad_eq, gregorianQuad_forward_ab_poly_exact m 1 hP'_deg, mul_one, mul_one, sub_self]

/-- Universal zero-stability of `LinearMultistep.adamsBashforth (m + 1) (gregorianABLag m)`. -/
theorem isZeroStable_adamsBashforth_gregorianABLag (m : ℕ) :
    (LinearMultistep.adamsBashforth (m + 1) (gregorianABLag m)).IsZeroStable :=
  LinearMultistep.isZeroStable_adamsBashforth (by omega) (gregorianABLag m)

/-- Forward `m = 0` Gregorian Adams–Bashforth rule agrees with `LinearMultistep.ab1`. -/
theorem adamsBashforth_gregorianABLag_zero :
    LinearMultistep.adamsBashforth 1 (gregorianABLag 0) = LinearMultistep.ab1 := by
  rw [LinearMultistep.ab1_def]
  congr 1; ext ℓ
  rw [gregorianABLag_apply, gregorianWeight_of_le _ _ (by omega)]
  fin_cases ℓ; dsimp
  rw [Nat.cast_zero, neg_zero, endCorrection_zero_zero, endCorrection_zero_zero]; norm_num

/-- Forward `m = 1` Gregorian Adams–Bashforth rule agrees with `LinearMultistep.ab2`. -/
theorem adamsBashforth_gregorianABLag_one :
    LinearMultistep.adamsBashforth 2 (gregorianABLag 1) = LinearMultistep.ab2 := by
  obtain ⟨c0, c1⟩ := endCorrectionRat_one_eval (-1)
  obtain ⟨d0, d1⟩ := endCorrectionRat_one_eval 1
  rw [LinearMultistep.ab2_def]
  congr 1; ext ℓ
  rw [gregorianABLag_apply, show -(1 : ℕ) = ((-1 : ℚ) : ℝ) by norm_num,
    show (1 : ℝ) = ((1 : ℚ) : ℝ) by norm_num, gregorianWeight_of_le _ _ (by omega)]
  fin_cases ℓ <;> dsimp <;> simp only [endCorrection_ratCast, c0, c1, d0, d1] <;> norm_num

/-- Forward `m = 2` Gregorian Adams–Bashforth rule agrees with `LinearMultistep.ab3`. -/
theorem adamsBashforth_gregorianABLag_two :
    LinearMultistep.adamsBashforth 3 (gregorianABLag 2) = LinearMultistep.ab3 := by
  obtain ⟨c0, c1, c2⟩ := endCorrectionRat_two_eval (-2)
  obtain ⟨d0, d1, d2⟩ := endCorrectionRat_two_eval 1
  rw [LinearMultistep.ab3_def]
  congr 1; ext ℓ
  rw [gregorianABLag_apply, show -((2 : ℕ) : ℝ) = ((-2 : ℚ) : ℝ) by norm_num,
    show (1 : ℝ) = ((1 : ℚ) : ℝ) by norm_num, gregorianWeight_of_le _ _ (by omega)]
  fin_cases ℓ <;> dsimp <;> simp only [endCorrection_ratCast, c0, c1, c2, d0, d1, d2] <;> norm_num

/-- Forward `m = 3` Gregorian Adams–Bashforth rule agrees with `LinearMultistep.ab4`. -/
theorem adamsBashforth_gregorianABLag_three :
    LinearMultistep.adamsBashforth 4 (gregorianABLag 3) = LinearMultistep.ab4 := by
  obtain ⟨c0, c1, c2, c3⟩ := endCorrectionRat_three_eval (-3)
  obtain ⟨d0, d1, d2, d3⟩ := endCorrectionRat_three_eval 1
  rw [LinearMultistep.ab4_def]
  congr 1; ext ℓ
  rw [gregorianABLag_apply, show -((3 : ℕ) : ℝ) = ((-3 : ℚ) : ℝ) by norm_num,
    show (1 : ℝ) = ((1 : ℚ) : ℝ) by norm_num, gregorianWeight_of_le _ _ (by omega)]
  fin_cases ℓ <;> dsimp <;>
    simp only [endCorrection_ratCast, c0, c1, c2, c3, d0, d1, d2, d3] <;> norm_num

/-! #### General Forward Adams–Moulton Correspondence (`α = 1 - m = 1 - n, β = 0`) -/

/-- Quadrature sum formula for the forward Adams–Moulton configuration `α = 1 - m = 1 - n, β = 0`.
-/
theorem gregorianQuad_forward_am (m : ℕ) (h : ℝ) (f : ℝ → ℝ) :
    gregorianQuad (1 - (m : ℝ)) 0 m m h f =
      h * ∑ j ∈ Finset.range (m + 1),
        gregorianWeight (1 - (m : ℝ)) 0 m m (j : ℤ) * f ((j : ℝ) * h) := by
  rw [gregorianQuad_eq_sum_gregorianWeight, show min 0 ((m : ℤ) - m) = 0 by omega,
    show max (m : ℤ) m = m by omega]
  congr 1
  rw [show Finset.Icc (0 : ℤ) m = (Finset.range (m + 1)).map ⟨Nat.cast, Nat.cast_injective⟩ from by
      ext j; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range,
        Function.Embedding.coeFn_mk]
      exact ⟨fun hj ↦ ⟨j.toNat, by omega, by omega⟩, fun ⟨k, hk, hkj⟩ ↦ by omega⟩,
    Finset.sum_map]
  exact Finset.sum_congr rfl fun _ _ ↦ rfl

/-- Polynomial exactness of the forward Adams–Moulton Gregorian rule (`α = 1 - m = 1 - n, β = 0`)
for all polynomials of degree `≤ m` over `[(m - 1) * h, m * h]`. -/
theorem gregorianQuad_forward_am_poly_exact (m : ℕ) (h : ℝ) {p : ℝ[X]} (hp : p.natDegree ≤ m) :
    gregorianQuad (1 - (m : ℝ)) 0 m m h (fun t ↦ p.eval t) =
      ∫ t in (((m : ℝ) - 1) * h)..((m : ℝ) * h), p.eval t := by
  simpa [neg_sub, add_zero] using gregorianQuad_poly_exact (1 - (m : ℝ)) 0 m m h hp

/-- Forward-indexed derivative weights induced by the generalized Gregorian rule with
`α = 1 - m = 1 - n` and `β = 0`. -/
@[expose] noncomputable def gregorianAMBeta (m : ℕ) : Fin (m + 1) → ℝ :=
  fun j ↦ gregorianWeight (1 - (m : ℝ)) 0 m m (j.1 : ℤ)

/-- Definitional unfolding of `gregorianAMBeta`. -/
theorem gregorianAMBeta_def (m : ℕ) :
    gregorianAMBeta m = fun j ↦ gregorianWeight (1 - (m : ℝ)) 0 m m (j.1 : ℤ) := rfl

/-- Evaluation formula for `gregorianAMBeta`. -/
@[simp]
theorem gregorianAMBeta_apply (m : ℕ) (j : Fin (m + 1)) :
    gregorianAMBeta m j = gregorianWeight (1 - (m : ℝ)) 0 m m (j.1 : ℤ) := rfl

/-- **General Forward Adams–Moulton Order Theorem**: for every `m ≥ 1`, the `m`-step implicit
Adams–Moulton method `LinearMultistep.adamsMethod m (gregorianAMBeta m)` is consistent of order
`m + 1`. -/
theorem isConsistentOfOrder_adamsMethod_gregorianAMBeta {m : ℕ} (hm : 1 ≤ m) :
    (LinearMultistep.adamsMethod m (gregorianAMBeta m)).IsConsistentOfOrder (m + 1) := by
  rw [LinearMultistep.isConsistentOfOrder_iff_polynomial_defect_eq_zero]
  intro P hPdeg
  have hP'_deg : P.derivative.natDegree ≤ m := by
    have hnat : P.natDegree ≤ m + 1 := Polynomial.natDegree_le_iff_degree_le.mpr hPdeg
    exact (Polynomial.natDegree_derivative_le P).trans (by omega)
  rw [LinearMultistep.multistepDefect_apply]
  simp only [zero_add, mul_one, one_mul, smul_eq_mul, Finset.sum_sub_distrib,
    LinearMultistep.adamsMethod_alpha, LinearMultistep.adamsMethod_beta]
  rw [sum_adamsAlpha_mul_eval hm (fun t ↦ P.eval t)]
  have hftc : P.eval (m : ℝ) - P.eval ((m - 1 : ℕ) : ℝ) =
      ∫ t in ((m - 1 : ℕ) : ℝ)..(m : ℝ), P.derivative.eval t :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ P.hasDerivAt x)
      ((poly_continuous P.derivative).intervalIntegrable _ _)).symm
  have hquad_eq :
      (∑ j : Fin (m + 1), gregorianAMBeta m j * P.derivative.eval (j : ℝ)) =
      gregorianQuad (1 - (m : ℝ)) 0 m m 1 (fun t ↦ P.derivative.eval t) := by
    simp only [gregorianAMBeta_apply]
    rw [gregorianQuad_forward_am, one_mul, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun _ _ ↦ by rw [mul_one]
  rw [hftc, hquad_eq, gregorianQuad_forward_am_poly_exact m 1 hP'_deg, mul_one, mul_one,
    Nat.cast_sub hm, Nat.cast_one, sub_self]

/-- Universal zero-stability of `LinearMultistep.adamsMethod m (gregorianAMBeta m)` (`1 ≤ m`). -/
theorem isZeroStable_adamsMethod_gregorianAMBeta {m : ℕ} (hm : 1 ≤ m) :
    (LinearMultistep.adamsMethod m (gregorianAMBeta m)).IsZeroStable :=
  LinearMultistep.isZeroStable_adamsMethod hm (gregorianAMBeta m)

/-- For `m = 0` (`α = 1, β = 0`), the single-node Gregorian rule gives Backward Euler (`AM1`):
`gregorianAMBeta 0 = ![1]`, `gregorianQuad 1 0 0 0 h f = h * f 0` approximating `∫ (-h)..0, f`,
and `LinearMultistep.adamsMethod 1 ![0, 1]` is consistent of order `1`. -/
theorem gregorianAM_backward_euler :
    gregorianAMBeta 0 = ![1] ∧
    (∀ (h : ℝ) (f : ℝ → ℝ), gregorianQuad 1 0 0 0 h f = h * f 0) ∧
    (LinearMultistep.adamsMethod 1 ![0, 1]).IsConsistentOfOrder 1 := by
  refine ⟨?_, fun h f ↦ ?_, ?_⟩
  · ext j; rw [gregorianAMBeta_apply, gregorianWeight_fin]
    fin_cases j; dsimp
    rw [Nat.cast_zero, sub_zero, endCorrection_zero_zero, endCorrection_zero_zero]; norm_num
  · rw [gregorianQuad_def, genQuad_def, Finset.range_one, Finset.sum_singleton,
      Finset.sum_singleton, Finset.sum_singleton]
    simp only [Nat.cast_zero, zero_mul, sub_zero, endCorrection_zero_zero]; ring
  · rw [LinearMultistep.isConsistentOfOrder_iff]; intro q hq
    interval_cases q
    · exact LinearMultistep.errorConstant_zero_adamsMethod (by decide) ![0, 1]
    · rw [LinearMultistep.errorConstant_one_adamsMethod (by decide) ![0, 1]]
      simp [Fin.sum_univ_two]

/-- Forward `m = 1` Gregorian Adams–Moulton rule (`α = 0, β = 0, n = m = 1`) agrees with
`LinearMultistep.am2` (`![1 / 2, 1 / 2]`). -/
theorem adamsMethod_gregorianAMBeta_one :
    gregorianAMBeta 1 = ![1 / 2, 1 / 2] ∧
    LinearMultistep.adamsMethod 1 (gregorianAMBeta 1) = LinearMultistep.am2 := by
  obtain ⟨c0, c1⟩ := endCorrectionRat_one_eval 0
  have hb : gregorianAMBeta 1 = ![1 / 2, 1 / 2] := by
    ext j
    rw [gregorianAMBeta_apply, gregorianWeight_fin,
      show (1 - ((1 : ℕ) : ℝ)) = ((0 : ℚ) : ℝ) by norm_num,
      show (0 : ℝ) = ((0 : ℚ) : ℝ) by norm_num]
    fin_cases j <;> dsimp <;> simp only [endCorrection_ratCast, c0, c1] <;> norm_num
  exact ⟨hb, by rw [hb, ← LinearMultistep.am2_def]⟩

/-- Forward `m = 2` Gregorian Adams–Moulton weights (`α = -1, β = 0, n = m = 2`) equal
`![-1 / 12, 8 / 12, 5 / 12]` (`AM3`). -/
theorem gregorianAMBeta_two : gregorianAMBeta 2 = ![-1 / 12, 8 / 12, 5 / 12] := by
  obtain ⟨c0, c1, c2⟩ := endCorrectionRat_two_eval (-1)
  obtain ⟨d0, d1, d2⟩ := endCorrectionRat_two_eval 0
  ext j
  rw [gregorianAMBeta_apply, gregorianWeight_fin,
    show (1 - ((2 : ℕ) : ℝ)) = ((-1 : ℚ) : ℝ) by norm_num,
    show (0 : ℝ) = ((0 : ℚ) : ℝ) by norm_num]
  fin_cases j <;> dsimp <;> simp only [endCorrection_ratCast, c0, c1, c2, d0, d1, d2] <;> norm_num

/-- Order-3 consistency of the 2-step implicit Adams–Moulton method (`AM3`). -/
theorem isConsistentOfOrder_am3 :
    (LinearMultistep.adamsMethod 2 ![-1 / 12, 8 / 12, 5 / 12]).IsConsistentOfOrder 3 := by
  rw [← gregorianAMBeta_two]
  exact isConsistentOfOrder_adamsMethod_gregorianAMBeta (m := 2) (by decide)

/-- Forward `m = 3` Gregorian Adams–Moulton weights (`α = -2, β = 0, n = m = 3`) equal
`![1 / 24, -5 / 24, 19 / 24, 9 / 24]` (`AM4`). -/
theorem gregorianAMBeta_three :
    gregorianAMBeta 3 = ![1 / 24, -5 / 24, 19 / 24, 9 / 24] := by
  obtain ⟨c0, c1, c2, c3⟩ := endCorrectionRat_three_eval (-2)
  obtain ⟨d0, d1, d2, d3⟩ := endCorrectionRat_three_eval 0
  ext j
  rw [gregorianAMBeta_apply, gregorianWeight_fin,
    show (1 - ((3 : ℕ) : ℝ)) = ((-2 : ℚ) : ℝ) by norm_num,
    show (0 : ℝ) = ((0 : ℚ) : ℝ) by norm_num]
  fin_cases j <;> dsimp <;>
    simp only [endCorrection_ratCast, c0, c1, c2, c3, d0, d1, d2, d3] <;> norm_num

/-- Order-4 consistency of the 3-step implicit Adams–Moulton method (`AM4`). -/
theorem isConsistentOfOrder_am4 :
    (LinearMultistep.adamsMethod 3 ![1 / 24, -5 / 24, 19 / 24, 9 / 24]).IsConsistentOfOrder 4 := by
  rw [← gregorianAMBeta_three]
  exact isConsistentOfOrder_adamsMethod_gregorianAMBeta (m := 3) (by decide)

end Papers.arxiv_2512_15806
