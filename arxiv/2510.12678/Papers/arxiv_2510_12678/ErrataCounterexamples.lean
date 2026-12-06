module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herbert Spohn, "The Popkov-Schütz two-lane
   lattice gas: Universality for general jump rates", arXiv:2510.12678 (v2),
   https://arxiv.org/abs/2510.12678. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2510_12678.Model

/-!
# Counterexamples for Typographical Discrepancies in `arXiv:2510.12678v2`

Formalizes concrete counterexamples on the stationary cyclic TASEP parameter point
`tasepCyclicRates 3` (`q = 3`, `\nu = \log 4`) for the two typographical discrepancies in
`PSgeneralLongRiv.tex` (`arXiv:2510.12678v2`), verified under standard Lean axioms:

1. **Equation `(9)` missing trailing `\Omega`**: The printed expression omits the factor `\Omega`
   in its third term `c(1 - u - v + \Omega)`, whereas the author immediately uses the true
   expression `c(1 - u - v + \Omega)\Omega` in equation `(12)` (`currentEta`).
2. **Equation `(14)` sign error in the `\epsilon\kappa` coefficient**: The printed second-order
   expansion of `(u - \Omega)(v - \Omega)` at `(u, v) = (1/2 + \epsilon, 1/2 + \kappa)` writes
   `+\frac{1}{2}\sqrt{1+q}` instead of `-\frac{1}{2}\sqrt{1+q}` inside the `\epsilon\kappa`
   coefficient, whereas equation `(16)` immediately uses the corrected sign.

## Main declarations

- `Papers.arxiv_2510_12678.printedEq9CurrentEta`: The literal printed right-hand side of `(9)`.
- `Papers.arxiv_2510_12678.printedEq9CurrentEta_sub_currentEta`: Exact discrepancy
  `c (1 - u - v + \Omega)(1 - \Omega)` between `(9)` as printed and `currentEta`.
- `Papers.arxiv_2510_12678.printedEq9CurrentEta_counterexample`: Witness at `q = 3`,
  `u = v = 1/2` (`8/9 ≠ 1/3`).
- `Papers.arxiv_2510_12678.printedEq14Term1Quad`,
  `Papers.arxiv_2510_12678.correctedEq14Term1Quad`: Printed and true second-order Taylor
  polynomials of `(u - \Omega)(v - \Omega)` around `(1/2, 1/2)`.
- `Papers.arxiv_2510_12678.printedEq14Term1Quad_sub_corrected`: Exact discrepancy
  `\sqrt{1 + q}\,\epsilon\kappa`.
- `Papers.arxiv_2510_12678.printedEq14Term1Quad_counterexample`: Witness at `q = 3`,
  `\epsilon = \kappa = 1` (`7/9 ≠ -11/9`).

## Source correspondence

- Equation `(9)` vs. equation `(12)`: `printedEq9CurrentEta`,
  `printedEq9CurrentEta_sub_currentEta`, `printedEq9CurrentEta_counterexample`.
- Equation `(14)` vs. equation `(16)`: `printedEq14Term1Quad`, `correctedEq14Term1Quad`,
  `printedEq14Term1Quad_sub_corrected`, `printedEq14Term1Quad_counterexample`.
-/

namespace Papers.arxiv_2510_12678

public section

private lemma sqrt_four_eq_two : Real.sqrt (1 + 3) = 2 := by
  have h : (1 + 3 : ℝ) = 2 ^ 2 := by norm_num
  rw [h, Real.sqrt_sq (by norm_num)]

/-! ### Discrepancy 1: Printed equation `(9)` missing trailing `\Omega` -/

/-- Literal printed expression for the lane-1 steady-state current in equation `(9)` of
`PSgeneralLongRiv.tex`, omitting the trailing `\Omega` factor in `c(1 - u - v + \Omega)\Omega`. -/
@[nolint defsWithUnderscore]
noncomputable def printedEq9CurrentEta (r : JumpRates) (q u v : ℝ) : ℝ :=
  aRate r * (1 - u - v + omega q u v) * (u - omega q u v) +
    aRate r * (v - omega q u v) * omega q u v +
    cRate r * (1 - u - v + omega q u v) +
    dRate r * (u - omega q u v) * (v - omega q u v)

lemma printedEq9CurrentEta_def (r : JumpRates) (q u v : ℝ) :
    printedEq9CurrentEta r q u v =
      aRate r * (1 - u - v + omega q u v) * (u - omega q u v) +
        aRate r * (v - omega q u v) * omega q u v +
        cRate r * (1 - u - v + omega q u v) +
        dRate r * (u - omega q u v) * (v - omega q u v) := by
  unfold printedEq9CurrentEta; rfl

/-- Exact algebraic difference between the literal printed equation `(9)` and the true steady-state
lane-1 current `currentEta` (`(12)`). -/
theorem printedEq9CurrentEta_sub_currentEta (r : JumpRates) (q u v : ℝ) :
    printedEq9CurrentEta r q u v - currentEta r q u v =
      cRate r * (1 - u - v + omega q u v) * (1 - omega q u v) := by
  simp only [printedEq9CurrentEta_def, currentEta_def]
  ring

/-- Counterexample on the stationary cyclic TASEP family `tasepCyclicRates 3` (`q = 3`,
`\nu = \log 4`) at half-filling `(u, v) = (1/2, 1/2)`: the literal printed equation `(9)` evaluates
to `8/9`, whereas both `currentEta` and the microscopic expectation `expectedBondCurrentEta`
evaluate to `1/3`. -/
theorem printedEq9CurrentEta_counterexample :
    let r := tasepCyclicRates 3 (by norm_num)
    IsStationary r (Real.log 4) ∧
      qParam (Real.log 4) = 3 ∧
      printedEq9CurrentEta r 3 (1 / 2) (1 / 2) = 8 / 9 ∧
      currentEta r 3 (1 / 2) (1 / 2) = 1 / 3 ∧
      expectedBondCurrentEta r 3 (1 / 2) (1 / 2) = 1 / 3 ∧
      printedEq9CurrentEta r 3 (1 / 2) (1 / 2) ≠ currentEta r 3 (1 / 2) (1 / 2) := by
  intro r
  have hstat : IsStationary r (Real.log 4) := by
    simpa [r, show (1 + 3 : ℝ) = 4 by norm_num] using
      tasepCyclicRates_isStationary 3 (by norm_num)
  have hq : qParam (Real.log 4) = 3 := by
    rw [qParam_def, Real.exp_log (by norm_num)]
    norm_num
  have hOm : omega 3 (1 / 2) (1 / 2) = 1 / 6 := by
    rw [omega_half_half (by norm_num), sqrt_four_eq_two]
    norm_num
  have ha : aRate r = 1 := tasepCyclicRates_aRate 3 (by norm_num)
  have hc : cRate r = 4 := by
    rw [tasepCyclicRates_cRate 3 (by norm_num)]
    norm_num
  have hd : dRate r = 1 := tasepCyclicRates_dRate 3 (by norm_num)
  have hprint : printedEq9CurrentEta r 3 (1 / 2) (1 / 2) = 8 / 9 := by
    rw [printedEq9CurrentEta_def, ha, hc, hd, hOm]
    norm_num
  have htrue : currentEta r 3 (1 / 2) (1 / 2) = 1 / 3 := by
    rw [currentEta_def, ha, hc, hd, hOm]
    norm_num
  have hexp : expectedBondCurrentEta r 3 (1 / 2) (1 / 2) = 1 / 3 := by
    have hab : aRate r = bRate r := ((isStationary_def r (Real.log 4)).mp hstat).1
    rw [expectedBondCurrentEta_eq_currentEta r hab, htrue]
  refine ⟨hstat, hq, hprint, htrue, hexp, ?_⟩
  rw [hprint, htrue]
  norm_num

/-! ### Discrepancy 2: Printed equation `(14)` sign error in the `\epsilon\kappa` coefficient -/

/-- Literal printed second-order Taylor polynomial of `(u - \Omega)(v - \Omega)` around
`(u, v) = (1/2 + \epsilon, 1/2 + \kappa)` in equation `(14)` of `PSgeneralLongRiv.tex`, with
`+(1/2)\sqrt{1+q}` in the `\epsilon\kappa` coefficient. -/
@[nolint defsWithUnderscore]
noncomputable def printedEq14Term1Quad (q ε κ : ℝ) : ℝ :=
  ((1 + q - Real.sqrt (1 + q)) ^ 2) / (4 * q ^ 2) -
    (1 / 4) * Real.sqrt (1 + q) * (ε ^ 2 + κ ^ 2) +
    ε * κ * (1 + q⁻¹ + (1 / 2) * Real.sqrt (1 + q) - q⁻¹ * Real.sqrt (1 + q))

lemma printedEq14Term1Quad_def (q ε κ : ℝ) :
    printedEq14Term1Quad q ε κ =
      ((1 + q - Real.sqrt (1 + q)) ^ 2) / (4 * q ^ 2) -
        (1 / 4) * Real.sqrt (1 + q) * (ε ^ 2 + κ ^ 2) +
        ε * κ * (1 + q⁻¹ + (1 / 2) * Real.sqrt (1 + q) - q⁻¹ * Real.sqrt (1 + q)) := by
  unfold printedEq14Term1Quad; rfl

/-- True second-order Taylor polynomial of `(u - \Omega)(v - \Omega)` around
`(u, v) = (1/2 + \epsilon, 1/2 + \kappa)`, with `-(1/2)\sqrt{1+q}` in the `\epsilon\kappa`
coefficient as used in equation `(16)`. -/
@[nolint defsWithUnderscore]
noncomputable def correctedEq14Term1Quad (q ε κ : ℝ) : ℝ :=
  ((1 + q - Real.sqrt (1 + q)) ^ 2) / (4 * q ^ 2) -
    (1 / 4) * Real.sqrt (1 + q) * (ε ^ 2 + κ ^ 2) +
    ε * κ * (1 + q⁻¹ - (1 / 2) * Real.sqrt (1 + q) - q⁻¹ * Real.sqrt (1 + q))

lemma correctedEq14Term1Quad_def (q ε κ : ℝ) :
    correctedEq14Term1Quad q ε κ =
      ((1 + q - Real.sqrt (1 + q)) ^ 2) / (4 * q ^ 2) -
        (1 / 4) * Real.sqrt (1 + q) * (ε ^ 2 + κ ^ 2) +
        ε * κ * (1 + q⁻¹ - (1 / 2) * Real.sqrt (1 + q) - q⁻¹ * Real.sqrt (1 + q)) := by
  unfold correctedEq14Term1Quad; rfl

/-- Exact algebraic difference between the printed and corrected equation `(14)` quadratic
expansions. -/
theorem printedEq14Term1Quad_sub_corrected (q ε κ : ℝ) :
    printedEq14Term1Quad q ε κ - correctedEq14Term1Quad q ε κ =
      Real.sqrt (1 + q) * ε * κ := by
  simp only [printedEq14Term1Quad_def, correctedEq14Term1Quad_def]
  ring

/-- Counterexample at `q = 3` (`tasepCyclicRates 3`, stationary at `\nu = \log 4`) and
`\epsilon = 1, \kappa = 1`: the printed equation `(14)` polynomial evaluates to `7/9`, whereas the
true Taylor polynomial evaluates to `-11/9` (differing by `2 ≠ 0`). -/
theorem printedEq14Term1Quad_counterexample :
    let r := tasepCyclicRates 3 (by norm_num)
    IsStationary r (Real.log 4) ∧
      qParam (Real.log 4) = 3 ∧
      printedEq14Term1Quad 3 1 1 = 7 / 9 ∧
      correctedEq14Term1Quad 3 1 1 = -11 / 9 ∧
      printedEq14Term1Quad 3 1 1 - correctedEq14Term1Quad 3 1 1 = 2 ∧
      printedEq14Term1Quad 3 1 1 ≠ correctedEq14Term1Quad 3 1 1 := by
  intro r
  have hstat : IsStationary r (Real.log 4) := by
    simpa [r, show (1 + 3 : ℝ) = 4 by norm_num] using
      tasepCyclicRates_isStationary 3 (by norm_num)
  have hq : qParam (Real.log 4) = 3 := by
    rw [qParam_def, Real.exp_log (by norm_num)]
    norm_num
  have hprint : printedEq14Term1Quad 3 1 1 = 7 / 9 := by
    rw [printedEq14Term1Quad_def, sqrt_four_eq_two]
    norm_num
  have hcorr : correctedEq14Term1Quad 3 1 1 = -11 / 9 := by
    rw [correctedEq14Term1Quad_def, sqrt_four_eq_two]
    norm_num
  have hdiff : printedEq14Term1Quad 3 1 1 - correctedEq14Term1Quad 3 1 1 = 2 := by
    rw [hprint, hcorr]
    norm_num
  refine ⟨hstat, hq, hprint, hcorr, hdiff, ?_⟩
  rw [hprint, hcorr]
  norm_num

end

end Papers.arxiv_2510_12678
