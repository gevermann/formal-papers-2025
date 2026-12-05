module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maryam Jalili, "A Novel Homotopy
   Perturbation Sumudu Transform Method for Nonlinear Fractional PDEs: Applications and
   Comparative Analysis", arXiv:2506.20457, https://arxiv.org/abs/2506.20457. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_20457.Applications
public import Papers.arxiv_2506_20457.HPSTMConvergence

/-!
# Compiling Discrepancy Witnesses for `arXiv:2506.20457v2`

This module records concrete compiling witnesses corresponding to the three typographical
discrepancies documented in `README.md#formalization-notes`:

1. `hpstm_signless_recurrence_mismatch`: omitting the minus sign in the component-matching
   display of Section 2.1 produces `u₁ = +J(R u₀ + N u₀)` instead of `-J(R u₀ + N u₀)`, breaking
   the partial-sum Volterra identity `u₀ + u₁ = G - J(R u₀ + N u₀)` even for the scalar linear
   equation `u' + u = 0` with `u(0) = 1`.
2. `porousMedium_unDifferentiated_H0_mismatch`: the undifferentiated quadratic flux `u₀ u₀ₓ = x`
   displayed in Section 3, Example 1 has Riemann–Liouville fractional integral `x t^α / Γ(α + 1)`,
   whereas the differentiated flux `(u₀ u₀ₓ)ₓ = 1` yields `t^α / Γ(α + 1)`.
3. `heatTransfer_alphaOne_coeff_mismatch` and `fisher_alphaOne_coeff_mismatch`: at `α = 1`,
   `x = 0`, and `t = 1`, the exact four-term HPSTM/ADM series sums
   `heatTransferApprox3 1 0 1 = -185` and `fisherApprox3 1 0 1 = 11 / 24` differ from the printed
   polynomials in Section 3, Examples 2–3 (`-1013` and `-13 / 8`) where the
   `Γ(2α + 1) / Γ(α + 1)^2` and `1 / Γ(k α + 1)` factors were omitted.

## Main declarations

* `Papers.arxiv_2506_20457.hpstm_signless_recurrence_mismatch`
* `Papers.arxiv_2506_20457.porousMedium_unDifferentiated_H0_mismatch`
* `Papers.arxiv_2506_20457.heatTransfer_alphaOne_coeff_mismatch`
* `Papers.arxiv_2506_20457.fisher_alphaOne_coeff_mismatch`

## Source correspondence

* `README.md#formalization-notes`, Items 1–3 (`arXiv:2506.20457v2`, Section 2.1 and Section 3).
-/

public section

namespace Papers.arxiv_2506_20457

/-- Concrete witness for Item 1 of `README.md#formalization-notes`: for the scalar identity operator
`J = id`,
`R = id`, `N = 0`, and `G = (1 : ℝ)`, the signed HPSTM recurrence `hpstmRecurrenceSeq` gives
`u 1 = -1` so `u 0 + u 1 = 0 = G - J (R (u 0) + N (u 0))`, whereas the signless recurrence of
Section 2.1 gives `u 0 + (+J (R (u 0) + N (u 0))) = 2 ≠ 0`. -/
theorem hpstm_signless_recurrence_mismatch :
    let G : ℝ := 1
    let J : ℝ → ℝ := id
    let R : ℝ → ℝ := id
    let N : ℝ → ℝ := fun _ ↦ 0
    let u := hpstmRecurrenceSeq G J R N
    u 0 + u 1 = G - J (R (u 0) + N (u 0)) ∧
      u 0 + J (R (u 0) + N (u 0)) ≠ G - J (R (u 0) + N (u 0)) := by
  dsimp only [id_eq]
  rw [hpstmRecurrenceSeq_zero, hpstmRecurrenceSeq_succ, hpstmRecurrenceSeq_zero, adomianPoly_zero]
  norm_num

/-- Concrete witness for Item 2 of `README.md#formalization-notes`: at `α = 1`, `x = 2`, and
`t = 1`, the
Riemann–Liouville integral of the undifferentiated flux `u₀ u₀ₓ = x` equals `2`, whereas the
Riemann–Liouville integral of the differentiated porous-medium flux `(u₀ u₀ₓ)ₓ = 1` equals `1`. -/
theorem porousMedium_unDifferentiated_H0_mismatch :
    MeasureTheory.riemannLiouvilleIntegral 1 0
        (fun _ : ℝ ↦ porousMediumInit 2 * deriv porousMediumInit 2) 1 = 2 ∧
      MeasureTheory.riemannLiouvilleIntegral 1 0
        (fun _ : ℝ ↦ deriv (fun y ↦ porousMediumInit y * deriv porousMediumInit y) 2) 1 = 1 := by
  have hderiv : deriv porousMediumInit = fun _ : ℝ ↦ (1 : ℝ) := by
    ext y
    exact deriv_id y
  have hprod : (fun y : ℝ ↦ porousMediumInit y * deriv porousMediumInit y) = fun y : ℝ ↦ y := by
    ext y
    simp [porousMediumInit_def, hderiv]
  have hg2 : Real.Gamma ((1 : ℝ) + 1) = 1 := by
    rw [show (1 : ℝ) + 1 = (1 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  refine ⟨?_, ?_⟩
  · simp only [porousMediumInit_def, hderiv, mul_one]
    rw [MeasureTheory.riemannLiouvilleIntegral_const zero_lt_one zero_le_one, hg2]
    norm_num
  · rw [hprod]
    rw [MeasureTheory.riemannLiouvilleIntegral_const zero_lt_one zero_le_one, hg2]
    norm_num

/-- Concrete witness for Item 3 of `README.md#formalization-notes` (Example 2): at `α = 1`, `x = 0`,
and `t = 1`, the
exact four-term HPSTM/ADM sum `heatTransferApprox3 1 0 1` equals `-185`, whereas the printed
polynomial in Section 3, Example 2 evaluates to `-1013`. -/
theorem heatTransfer_alphaOne_coeff_mismatch :
    heatTransferApprox3 1 0 1 = -185 ∧
      ((1 + 2 * (0 : ℝ)) / heatTransferDenom 0 -
        6 * (1 + 2 * (0 : ℝ)) / heatTransferDenom 0 ^ 2 * 1 +
        72 * (1 + 2 * (0 : ℝ)) / heatTransferDenom 0 ^ 3 * (1 : ℝ) ^ 2 -
        216 * (1 + 2 * (0 : ℝ)) * (5 + 2 * (0 : ℝ) * (1 + 0)) /
          heatTransferDenom 0 ^ 5 * (1 : ℝ) ^ 3 : ℝ) = -1013 := by
  have hd : heatTransferDenom 0 = 1 := by
    change (0 : ℝ) ^ 2 + 0 + 1 = 1
    norm_num
  refine ⟨?_, ?_⟩
  · rw [heatTransferApprox3_one, hd]
    norm_num
  · rw [hd]
    norm_num

/-- Concrete witness for Item 3 of `README.md#formalization-notes` (Example 3): at `α = 1`, `x = 0`,
and `t = 1`, the
exact four-term HPSTM/ADM sum `fisherApprox3 1 0 1` equals `11 / 24`, whereas the printed
polynomial in Section 3, Example 3 evaluates to `-13 / 8`. -/
theorem fisher_alphaOne_coeff_mismatch :
    fisherApprox3 1 0 1 = 11 / 24 ∧
      (1 / (Real.exp 0 + 1) ^ 2 +
        10 * Real.exp 0 / (Real.exp 0 + 1) ^ 3 * 1 +
        50 * Real.exp 0 * (-1 + 2 * Real.exp 0) / (1 + Real.exp 0) ^ 4 * (1 : ℝ) ^ 2 +
        50 * Real.exp 0 *
          (5 + Real.exp 0 * (-18 + 5 * Real.exp 0 * (-3 + 4 * Real.exp 0))) /
          (1 + Real.exp 0) ^ 6 * (1 : ℝ) ^ 3 : ℝ) = -13 / 8 := by
  refine ⟨?_, ?_⟩
  · rw [fisherApprox3_one, Real.exp_zero]
    ring_nf
  · rw [Real.exp_zero]
    ring_nf

end Papers.arxiv_2506_20457
