module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xingyu Cheng, Reese Lance, Nikhil
   Nagabandi, Andrey Smirnov, "Quantum Difference Equations for Grassmannians", arXiv:2510.21653
   (v1), https://arxiv.org/abs/2510.21653. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_21653.CohomologicalBethe
public import Papers.arxiv_2510_21653.KTheoreticBethe
public import Papers.arxiv_2510_21653.KTheoreticBetheVectors
public import Papers.arxiv_2510_21653.QuantumCohomology
public import Papers.arxiv_2510_21653.QuantumKTheory

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Source Discrepancies and Joint Non-Vacuity Witnesses (`arXiv:2510.21653v1`)

Machine-checked counterexamples for the three source discrepancies in Xingyu Cheng, Reese Lance,
Nikhil Nagabandi, and Andrey Smirnov, *Quantum Difference Equations for Grassmannians*
(`arXiv:2510.21653v1`), together with joint non-vacuity witnesses for the cohomological QDE,
K-theoretic QDE, cohomological Bethe ansatz, and K-theoretic Bethe ansatz theorems, proved under
standard Lean axioms.

## Main declarations

- **Item 1 (`Theorem \ref{qhtknthm}`, `maindraft.tex`, eq. `(\ref{psiCeq})`, lines 597–599, 682,
  and 684)**: `printedCohNormFactor`, `printedCohNormFactor_two_half`, `cohNormFactor_two_half`,
  `cohNormFactor_ne_printedCohNormFactor`, `printed_qhtknthm_satake_counterexample`,
  `printed_psiCeq_summand_counterexample`.
- **Item 2 (`Lemma \ref{pochsplit}`, `maindraft.tex` lines 904 and 924)**:
  `printedQPochhammerInf`, `printed_pochsplit_counterexample`.
- **Item 3 (`Lemma 4.8`, `maindraft.tex` line 1185)**:
  `printed_kLogDerivQPoch_remainder_counterexample`.
- **Joint non-vacuity witnesses on `Gr(2, 4)`**:
  `cohSolGrSeries_solves_qde_gr24`, `qkSolSeries_solves_qde_gr24`, `cohBethe_eigenvector_gr24`,
  `kBethe_eigenvector_gr24`.

## Source correspondence

- `maindraft.tex`:
  - Section 3.4 (`Theorem \ref{qhtknthm}`, eq. `(\ref{psiCeq})`, lines 597–599, 633, 680, 682,
    684): `printedCohNormFactor`, `cohNormFactor_ne_printedCohNormFactor`,
    `printed_qhtknthm_satake_counterexample`, `printed_psiCeq_summand_counterexample`.
  - Section 4.3 (`Lemma \ref{pochsplit}`, lines 904, 924): `printedQPochhammerInf`,
    `printed_pochsplit_counterexample`.
  - Section 4.4 (`Lemma 4.8`, line 1185): `printed_kLogDerivQPoch_remainder_counterexample`.
  - Section 3.4, Section 3.5, and Section 4.4: `cohSolGrSeries_solves_qde_gr24`,
    `qkSolSeries_solves_qde_gr24`, `cohBethe_eigenvector_gr24`, `kBethe_eigenvector_gr24`.

## Formalization notes

- See `Papers/arxiv_2510_21653/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2510_21653

open scoped Matrix

/-! ### Item 1: Omitted `\Gamma` in `Theorem \ref{qhtknthm}` (`maindraft.tex`, lines 597–599,
682, 684) -/

/-- The normalizing product `\prod_{b,c=1}^k (x_c / \epsilon - x_b / \epsilon + 1)^{-1}`
as printed without `\Gamma` in `Theorem \ref{qhtknthm}` (`maindraft.tex`, line 599). -/
noncomputable def printedCohNormFactor (k : ℕ) (x : Fin k → ℂ) (ε : ℂ) : ℂ :=
  ∏ b : Fin k, ∏ c : Fin k, (x c / ε - x b / ε + 1)⁻¹

/-- At `k = 2`, `x = (0, 1/2)`, and `\epsilon = 1`, the rational product printed without
`\Gamma` evaluates to `4 / 3`. -/
theorem printedCohNormFactor_two_half :
    printedCohNormFactor 2 ![0, 1 / 2] 1 = 4 / 3 := by
  simp only [printedCohNormFactor, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, div_one]
  norm_num

/-- At `k = 2`, `x = (0, 1/2)`, and `\epsilon = 1`, the Gamma-product normalizing factor
`cohNormFactor` evaluates to `2 / \pi`. -/
theorem cohNormFactor_two_half :
    cohNormFactor 2 ![0, 1 / 2] 1 = 2 / (Real.pi : ℂ) := by
  have hhalf : Complex.Gamma (1 / 2 : ℂ) = Real.sqrt Real.pi := by
    rw [Complex.Gamma_one_half_eq, Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_nonneg]
    norm_num
  have hthree_halves : Complex.Gamma (3 / 2 : ℂ) = (1 / 2 : ℂ) * Real.sqrt Real.pi := by
    have h1 : (3 / 2 : ℂ) = (1 / 2 : ℂ) + 1 := by norm_num
    rw [h1, Complex.Gamma_add_one (1 / 2 : ℂ) (by norm_num), hhalf]
  have hsq : ((Real.sqrt Real.pi : ℝ) : ℂ) ^ 2 = (Real.pi : ℂ) := by
    exact_mod_cast Real.sq_sqrt Real.pi_nonneg
  simp only [cohNormFactor_def, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, div_one, sub_self, zero_add, Complex.Gamma_one, inv_one, one_mul,
    sub_zero]
  have hsub : (0 : ℂ) - 1 / 2 + 1 = 1 / 2 := by norm_num
  have hadd : (1 / 2 : ℂ) + 1 = 3 / 2 := by norm_num
  rw [hsub, hadd, hhalf, hthree_halves]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsqrt : ((Real.sqrt Real.pi : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos)
  field_simp [hpi, hsqrt]
  rw [hsq]

private lemma complex_pi_ne_three_halves : (Real.pi : ℂ) ≠ 3 / 2 := by
  intro h
  have hreal : Real.pi = 3 / 2 := Complex.ofReal_inj.mp (by simpa using h)
  linarith [Real.pi_gt_three]

/-- Counterexample showing that the normalizing factor `printedCohNormFactor` printed without
`\Gamma` in `Theorem \ref{qhtknthm}` (`maindraft.tex`, line 599) differs from `cohNormFactor`
at `k = 2`, `x = (0, 1/2)`, `\epsilon = 1` (since `2 / \pi ≠ 4 / 3`). -/
theorem cohNormFactor_ne_printedCohNormFactor :
    cohNormFactor 2 ![0, 1 / 2] 1 ≠ printedCohNormFactor 2 ![0, 1 / 2] 1 := by
  rw [cohNormFactor_two_half, printedCohNormFactor_two_half]
  intro h
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  apply complex_pi_ne_three_halves
  have h' : (2 : ℂ) * 3 = 4 * (Real.pi : ℂ) := by
    have := congrArg (fun z : ℂ ↦ z * (3 * (Real.pi : ℂ))) h
    field_simp [hpi] at this
    linear_combination this
  linear_combination -h' / 4

private lemma x_two_half_reg :
    let x : Fin 2 → ℂ := ![0, 1 / 2]
    ∀ i j : Fin 2, i ≠ j → ∀ m : ℤ, (x i - x j) / 1 + (m : ℂ) ≠ 0 := by
  dsimp only
  set x : Fin 2 → ℂ := ![0, 1 / 2]
  intro i j hij m h
  have hre := congrArg Complex.re h
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · simp only [x, div_one, Complex.add_re, Complex.intCast_re] at hre
    norm_num at hre
    have hint : (2 : ℤ) * m = 1 := by exact_mod_cast (by linarith : (2 : ℝ) * (m : ℝ) = 1)
    omega
  · simp only [x, div_one, Complex.add_re, Complex.intCast_re] at hre
    norm_num at hre
    have hint : (2 : ℤ) * m = -1 := by exact_mod_cast (by linarith : (2 : ℝ) * (m : ℝ) = -1)
    omega
  · exact absurd rfl hij

/-- Full Satake determinant counterexample for `Theorem \ref{qhtknthm}` (`maindraft.tex`, eq.
`(\ref{psiCeq})`, lines 597–599, 682, and 684): note that BOTH the summand numerator (`line 597`:
`\prod_{b,c=1}^k ((x_c - x_b)/\epsilon + d_c - d_b + 1)`) AND the normalizing factor `C`
(`line 599`) omit `\Gamma`, whereas `line 684` includes `\Gamma` in the numerator while `line 682`
still omits `\Gamma` in `C`. At `k = 2, n = 2`, `x = ![(0 : ℂ), 1 / 2]`, `ε = 1`, `u = 0`,
`lam = ⊥`, all regularity hypotheses of `cohSatakeDet_eq_cohSolGr` hold, the Satake ratio equals
`cohSolGrSeries 2 2 x 1 0 ⊥` with normalizing prefactor `cohNormFactor 2 x 1 = 2 / \pi`, whereas
substituting `printedCohNormFactor 2 x 1 = 4 / 3` rescales the series prefactor by
`2 \pi / 3 ≠ 1`. -/
theorem printed_qhtknthm_satake_counterexample :
    let x : Fin 2 → ℂ := ![0, 1 / 2]
    Function.Injective x ∧
    (1 : ℂ) ≠ 0 ∧
    (∀ i j : Fin 2, i ≠ j → ∀ m : ℤ, (x i - x j) / 1 + (m : ℂ) ≠ 0) ∧
    (vandermondeDesc 2 x)⁻¹ • (cohSatakeMat 2 2 x 1 0 ⊥).det =
      cohSolGrSeries 2 2 x 1 0 ⊥ ∧
    cohNormFactor 2 x 1 = 2 / (Real.pi : ℂ) ∧
    printedCohNormFactor 2 x 1 = 4 / 3 ∧
    printedCohNormFactor 2 x 1 / cohNormFactor 2 x 1 = 2 * (Real.pi : ℂ) / 3 ∧
    printedCohNormFactor 2 x 1 / cohNormFactor 2 x 1 ≠ 1 := by
  dsimp only
  set x : Fin 2 → ℂ := ![0, 1 / 2]
  have hx : Function.Injective x := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [x]
  have hε : (1 : ℂ) ≠ 0 := one_ne_zero
  have hreg : ∀ i j : Fin 2, i ≠ j → ∀ m : ℤ, (x i - x j) / 1 + (m : ℂ) ≠ 0 := x_two_half_reg
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hratio : printedCohNormFactor 2 x 1 / cohNormFactor 2 x 1 = 2 * (Real.pi : ℂ) / 3 := by
    rw [printedCohNormFactor_two_half, cohNormFactor_two_half]
    field_simp [hpi]
    ring
  refine ⟨hx, hε, hreg, cohSatakeDet_eq_cohSolGr 2 2 hx 1 0 ⊥ hε hreg,
    cohNormFactor_two_half, printedCohNormFactor_two_half, hratio, ?_⟩
  rw [hratio]
  intro h
  apply complex_pi_ne_three_halves
  have h' : 2 * (Real.pi : ℂ) = 3 := by
    have := congrArg (fun z : ℂ ↦ z * 3) h
    field_simp at this
    linear_combination this
  linear_combination h' / 2

/-- Summand counterexample for `Theorem \ref{qhtknthm}` (`maindraft.tex`, eq. `(\ref{psiCeq})`,
lines 597–599, vs. lines 682 and 684): in eq. `(\ref{psiCeq})`, BOTH the numerator of the summand
(`line 597`: `\prod_{b,c=1}^k ((x_c - x_b)/\epsilon + d_c - d_b + 1)`) AND the normalizing factor
`C` (`line 599`) omit `\Gamma` (whereas `line 684` includes `\Gamma` in the numerator while
`line 682` still omits `\Gamma` in `C`). Even after cancelling the `d = 0` prefactor ratio in
`(\ref{psiCeq})`, at `k = 2`, `x = ![0, 1 / 2]`, `ε = 1`, `d = ![2, 0]`, the printed summand
ratio without `\Gamma` equals `-5 / 3`, whereas the true `\Gamma`-ratio equals `-3 ≠ -5 / 3`. -/
theorem printed_psiCeq_summand_counterexample :
    let x : Fin 2 → ℂ := ![0, 1 / 2]
    let d : Fin 2 → ℕ := ![2, 0]
    (printedCohNormFactor 2 x 1 *
      ∏ b : Fin 2, ∏ c : Fin 2, ((x c - x b) / 1 + (d c : ℂ) - (d b : ℂ) + 1)) = -5 / 3 ∧
    (∏ b : Fin 2, ∏ c : Fin 2,
      (((x c - x b) / 1 + (d c : ℂ) - (d b : ℂ) + 1) / ((x c - x b) / 1 + 1))) = -5 / 3 ∧
    (cohNormFactor 2 x 1 *
      ∏ b : Fin 2, ∏ c : Fin 2,
        Complex.Gamma ((x c / 1 + (d c : ℂ)) - (x b / 1 + (d b : ℂ)) + 1)) = -3 ∧
    (∏ b : Fin 2, ∏ c : Fin 2,
      (Complex.Gamma ((x c / 1 + (d c : ℂ)) - (x b / 1 + (d b : ℂ)) + 1) /
        Complex.Gamma (x c / 1 - x b / 1 + 1))) = -3 ∧
    (-3 : ℂ) ≠ -5 / 3 := by
  dsimp only
  set x : Fin 2 → ℂ := ![0, 1 / 2]
  set d : Fin 2 → ℕ := ![2, 0]
  have hprinted_prod :
      (∏ b : Fin 2, ∏ c : Fin 2, ((x c - x b) / 1 + (d c : ℂ) - (d b : ℂ) + 1)) = -5 / 4 := by
    simp only [Fin.prod_univ_two, x, d, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, div_one]
    norm_num
  have hprinted_mul :
      (printedCohNormFactor 2 x 1 *
        ∏ b : Fin 2, ∏ c : Fin 2, ((x c - x b) / 1 + (d c : ℂ) - (d b : ℂ) + 1)) = -5 / 3 := by
    rw [printedCohNormFactor_two_half, hprinted_prod]
    norm_num
  have hprinted_ratio :
      (∏ b : Fin 2, ∏ c : Fin 2,
        (((x c - x b) / 1 + (d c : ℂ) - (d b : ℂ) + 1) / ((x c - x b) / 1 + 1))) = -5 / 3 := by
    simp only [Fin.prod_univ_two, x, d, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, div_one]
    norm_num
  have hgamma_ratio :
      (∏ b : Fin 2, ∏ c : Fin 2,
        (Complex.Gamma ((x c / 1 + (d c : ℂ)) - (x b / 1 + (d b : ℂ)) + 1) /
          Complex.Gamma (x c / 1 - x b / 1 + 1))) = -3 := by
    rw [gamma_double_prod_ratio 2 x d x_two_half_reg]
    have hIoi0 : Finset.univ.filter (fun j : Fin 2 ↦ (0 : Fin 2) < j) = {1} := by
      ext j; fin_cases j <;> simp
    have hIoi1 : Finset.univ.filter (fun j : Fin 2 ↦ (1 : Fin 2) < j) = ∅ := by
      ext j; fin_cases j <;> simp
    simp only [Fin.prod_univ_two, Fin.sum_univ_two, hIoi0, hIoi1, Finset.prod_singleton,
      Finset.prod_empty, mul_one, x, d, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, div_one]
    norm_num
  have hgamma_mul :
      (cohNormFactor 2 x 1 *
        ∏ b : Fin 2, ∏ c : Fin 2,
          Complex.Gamma ((x c / 1 + (d c : ℂ)) - (x b / 1 + (d b : ℂ)) + 1)) = -3 := by
    rw [cohNormFactor_def, ← Finset.prod_mul_distrib]
    have hcongr :
        (∏ b : Fin 2,
          (∏ c : Fin 2, (Complex.Gamma (x c / 1 - x b / 1 + 1))⁻¹) *
            ∏ c : Fin 2, Complex.Gamma ((x c / 1 + (d c : ℂ)) - (x b / 1 + (d b : ℂ)) + 1)) =
        ∏ b : Fin 2, ∏ c : Fin 2,
          (Complex.Gamma ((x c / 1 + (d c : ℂ)) - (x b / 1 + (d b : ℂ)) + 1) /
            Complex.Gamma (x c / 1 - x b / 1 + 1)) := by
      refine Finset.prod_congr rfl fun b _ ↦ ?_
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun c _ ↦ ?_
      rw [inv_mul_eq_div]
    rw [hcongr, hgamma_ratio]
  refine ⟨hprinted_mul, hprinted_ratio, hgamma_mul, hgamma_ratio, by norm_num⟩

/-! ### Item 2: `q`-Pochhammer indexing convention in `Lemma \ref{pochsplit}` (`maindraft.tex`,
lines 904, 924) -/

/-- The infinite `q`-Pochhammer symbol `(x, q)_\infty = \prod_{a = 1}^\infty (1 - x q^a)` as
defined in `maindraft.tex` line 904 (which equals `qPochhammerInf x q`, the standard
`(x q, q)_\infty` convention). -/
noncomputable def printedQPochhammerInf (x q : ℂ) : ℂ :=
  ∏' a : ℕ, (1 - x * q ^ (a + 1))

private lemma printedQPochhammerInf_eq (y q : ℂ) :
    printedQPochhammerInf y q = qPochhammerInf y q :=
  (qPochhammerInf_eq_tprod y q).symm

private lemma qPochhammerInf_half_ne_zero : qPochhammerInf (1 / 2 : ℂ) (1 / 2 : ℂ) ≠ 0 := by
  refine qPochhammerInf_ne_zero (by norm_num) fun a h ↦ ?_
  have hnorm := congrArg norm h
  rw [norm_mul, norm_pow, norm_one] at hnorm
  have h12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [h12] at hnorm
  linarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) (n :=
    a + 1)]

/-- Counterexample showing that literally substituting the `maindraft.tex` line 904 definition
`(x, q)_\infty = \prod_{a=1}^\infty (1 - x q^a)` (`printedQPochhammerInf`) into the right-hand
side of `Lemma \ref{pochsplit}` (`maindraft.tex`, line 924) fails at `k = 2`, `x = (1, 2)`,
`q = 1 / 2`, `d = (0, 1)`: the LHS equals `0`, whereas the printed RHS equals `-1 / 3 ≠ 0`. -/
theorem printed_pochsplit_counterexample :
    let x : Fin 2 → ℂ := ![1, 2]
    let q : ℂ := 1 / 2
    let d : Fin 2 → ℕ := ![0, 1]
    (∏ i : Fin 2, ∏ j ∈ Finset.Ioi i, (x j * q ^ d j - x i * q ^ d i)) = 0 ∧
    ((weightW 2 x q d)⁻¹ *
      ∏ b : Fin 2, ∏ c : Fin 2,
        printedQPochhammerInf ((x b / x c) * q) q /
          printedQPochhammerInf (((x b * q ^ d b) / (x c * q ^ d c)) * q) q) = -1 / 3 ∧
    (∏ i : Fin 2, ∏ j ∈ Finset.Ioi i, (x j * q ^ d j - x i * q ^ d i)) ≠
      ((weightW 2 x q d)⁻¹ *
        ∏ b : Fin 2, ∏ c : Fin 2,
          printedQPochhammerInf ((x b / x c) * q) q /
            printedQPochhammerInf (((x b * q ^ d b) / (x c * q ^ d c)) * q) q) := by
  dsimp only
  set x : Fin 2 → ℂ := ![1, 2]
  set q : ℂ := 1 / 2
  set d : Fin 2 → ℕ := ![0, 1]
  have hq : ‖q‖ < 1 := by dsimp only [q]; norm_num
  have hne : qPochhammerInf (1 / 2 : ℂ) (1 / 2 : ℂ) ≠ 0 := qPochhammerInf_half_ne_zero
  have hquarter :
      qPochhammerInf (1 / 4 : ℂ) (1 / 2 : ℂ) =
        (4 / 3 : ℂ) * qPochhammerInf (1 / 2 : ℂ) (1 / 2 : ℂ) := by
    have h1 := qPochhammerInf_mul_one_sub (1 / 2 : ℂ) hq
    dsimp only [q] at h1
    norm_num at h1
    linear_combination (4 / 3 : ℂ) * h1
  have hone :
      qPochhammerInf (1 : ℂ) (1 / 2 : ℂ) =
        (1 / 2 : ℂ) * qPochhammerInf (1 / 2 : ℂ) (1 / 2 : ℂ) := by
    have h1 := qPochhammerInf_mul_one_sub (1 : ℂ) hq
    dsimp only [q] at h1
    norm_num at h1
    exact h1.symm
  have hIoi0 : Finset.Ioi (0 : Fin 2) = {1} := by ext j; fin_cases j <;> simp
  have hIoi1 : Finset.Ioi (1 : Fin 2) = ∅ := by ext j; fin_cases j <;> simp
  have hlhs : (∏ i : Fin 2, ∏ j ∈ Finset.Ioi i, (x j * q ^ d j - x i * q ^ d i)) = 0 := by
    simp only [Fin.prod_univ_two, hIoi0, hIoi1, Finset.prod_singleton, Finset.prod_empty, mul_one,
      x, q, d, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have hW : weightW 2 x q d = -2 := by
    change (∏ i : Fin 2, ∏ j ∈ Finset.Ioi i,
      (x j - x i)⁻¹ * (-x j / x i) ^ ((d j : ℤ) - (d i : ℤ)) *
        q ^ (((d j : ℤ) - (d i : ℤ)) * ((d j : ℤ) - (d i : ℤ) - 1) / 2 - (d i : ℤ))) = -2
    simp only [Fin.prod_univ_two, hIoi0, hIoi1, Finset.prod_singleton, Finset.prod_empty, mul_one,
      x, q, d, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have hrhs :
      ((weightW 2 x q d)⁻¹ *
        ∏ b : Fin 2, ∏ c : Fin 2,
          printedQPochhammerInf ((x b / x c) * q) q /
            printedQPochhammerInf (((x b * q ^ d b) / (x c * q ^ d c)) * q) q) = -1 / 3 := by
    have hp00 : printedQPochhammerInf ((x 0 / x 0) * q) q = qPochhammerInf (1 / 2) (1 / 2) := by
      rw [printedQPochhammerInf_eq]
      simp [x, q]
    have hp11 : printedQPochhammerInf ((x 1 / x 1) * q) q = qPochhammerInf (1 / 2) (1 / 2) := by
      rw [printedQPochhammerInf_eq]
      simp [x, q]
    have hp01 : printedQPochhammerInf ((x 0 / x 1) * q) q = qPochhammerInf (1 / 4) (1 / 2) := by
      rw [printedQPochhammerInf_eq]
      congr 1
      simp only [x, q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      norm_num
    have hp10 : printedQPochhammerInf ((x 1 / x 0) * q) q = qPochhammerInf 1 (1 / 2) := by
      rw [printedQPochhammerInf_eq]
      congr 1
      simp only [x, q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      norm_num
    have hq00 : printedQPochhammerInf (((x 0 * q ^ d 0) / (x 0 * q ^ d 0)) * q) q =
        qPochhammerInf (1 / 2) (1 / 2) := by
      rw [printedQPochhammerInf_eq]
      simp [x, q]
    have hq01 : printedQPochhammerInf (((x 0 * q ^ d 0) / (x 1 * q ^ d 1)) * q) q =
        qPochhammerInf (1 / 2) (1 / 2) := by
      rw [printedQPochhammerInf_eq]
      congr 1
      simp only [x, q, d, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      norm_num
    have hq10 : printedQPochhammerInf (((x 1 * q ^ d 1) / (x 0 * q ^ d 0)) * q) q =
        qPochhammerInf (1 / 2) (1 / 2) := by
      rw [printedQPochhammerInf_eq]
      congr 1
      simp only [x, q, d, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      norm_num
    have hq11 : printedQPochhammerInf (((x 1 * q ^ d 1) / (x 1 * q ^ d 1)) * q) q =
        qPochhammerInf (1 / 2) (1 / 2) := by
      rw [printedQPochhammerInf_eq]
      simp [x, q]
    rw [hW]
    simp only [Fin.prod_univ_two]
    rw [hp00, hp01, hp10, hp11, hq00, hq01, hq10, hq11, hquarter, hone]
    field_simp [hne]
    norm_num
  refine ⟨hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]
  norm_num

/-! ### Item 3: Remainder bound in `Lemma 4.8` (`maindraft.tex`, line 1185) -/

private noncomputable def kLogDerivIntegrand (x u : ℝ) : ℝ :=
  x * Real.exp (-u) / (1 - x * Real.exp (-u))

private lemma one_sub_mul_exp_neg_pos {x u : ℝ} (hx1 : x < 1) (hu : 0 ≤ u) :
    0 < 1 - x * Real.exp (-u) := by
  have hexp1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hexp0 : 0 < Real.exp (-u) := Real.exp_pos (-u)
  rcases le_or_gt 0 x with hx0 | hx0 <;> nlinarith

private lemma hasDerivAt_log_one_sub_mul_exp_neg {x u : ℝ} (hx1 : x < 1) (hu : 0 ≤ u) :
    HasDerivAt (fun s : ℝ ↦ Real.log (1 - x * Real.exp (-s))) (kLogDerivIntegrand x u) u := by
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-u)) u := by
    simpa using (hasDerivAt_id u).neg.exp
  have hsub : HasDerivAt (fun s : ℝ ↦ 1 - x * Real.exp (-s)) (x * Real.exp (-u)) u := by
    simpa [sub_eq_add_neg] using (hexp.const_mul x).const_sub (1 : ℝ)
  exact hsub.log (one_sub_mul_exp_neg_pos hx1 hu).ne'

private lemma continuousOn_kLogDerivIntegrand {x a b : ℝ} (hx1 : x < 1) (ha : 0 ≤ a)
    (hab : a ≤ b) :
    ContinuousOn (kLogDerivIntegrand x) (Set.uIcc a b) := by
  rw [Set.uIcc_of_le hab]
  exact (continuous_const.mul (Real.continuous_exp.comp continuous_neg)).continuousOn.div
    (continuous_const.sub
      (continuous_const.mul (Real.continuous_exp.comp continuous_neg))).continuousOn
    fun _ hu ↦ (one_sub_mul_exp_neg_pos hx1 (ha.trans hu.1)).ne'

private lemma integral_kLogDerivIntegrand_step {x q : ℝ} (hx1 : x < 1) (hq0 : 0 < q) (hq1 : q < 1)
    (a : ℕ) :
    (∫ u in ((a : ℝ) * (-Real.log q))..(((a + 1 : ℕ) : ℝ) * (-Real.log q)),
        kLogDerivIntegrand x u) =
      Real.log (1 - x * q ^ (a + 1)) - Real.log (1 - x * q ^ a) := by
  set t : ℝ := -Real.log q
  have ht0 : 0 < t := neg_pos.mpr (Real.log_neg hq0 hq1)
  have hle : (a : ℝ) * t ≤ ((a + 1 : ℕ) : ℝ) * t := by push_cast; nlinarith
  have hderiv : ∀ u ∈ Set.uIcc ((a : ℝ) * t) (((a + 1 : ℕ) : ℝ) * t),
      HasDerivAt (fun s : ℝ ↦ Real.log (1 - x * Real.exp (-s))) (kLogDerivIntegrand x u) u := by
    intro u hu
    rw [Set.uIcc_of_le hle] at hu
    exact hasDerivAt_log_one_sub_mul_exp_neg hx1
      ((mul_nonneg (Nat.cast_nonneg a) ht0.le).trans hu.1)
  have hint : IntervalIntegrable (kLogDerivIntegrand x) MeasureTheory.volume
      ((a : ℝ) * t) (((a + 1 : ℕ) : ℝ) * t) :=
    (continuousOn_kLogDerivIntegrand hx1
      (mul_nonneg (Nat.cast_nonneg a) ht0.le) hle).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
    show -(((a + 1 : ℕ) : ℝ) * t) = ((a + 1 : ℕ) : ℝ) * Real.log q by dsimp only [t]; ring,
    show -((a : ℝ) * t) = (a : ℝ) * Real.log q by dsimp only [t]; ring,
    Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hq0]

private lemma kLogDerivIntegrand_lower_step {x q : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hq0 : 0 < q) (hq1 : q < 1) (a : ℕ) :
    let t : ℝ := -Real.log q
    (t + t ^ 2 / 2) * (x * q ^ (a + 1) / (1 - x * q ^ (a + 1))) ≤
      Real.log (1 - x * q ^ (a + 1)) - Real.log (1 - x * q ^ a) := by
  dsimp only
  set t : ℝ := -Real.log q
  have ht0 : 0 < t := neg_pos.mpr (Real.log_neg hq0 hq1)
  set w : ℝ := (a : ℝ) * t
  set v : ℝ := ((a + 1 : ℕ) : ℝ) * t
  have hvw : v - w = t := by dsimp only [v, w]; push_cast; ring
  have hw0 : 0 ≤ w := mul_nonneg (Nat.cast_nonneg a) ht0.le
  have hwv : w ≤ v := by linarith
  have hexp_v : Real.exp (-v) = q ^ (a + 1) := by
    rw [show -v = ((a + 1 : ℕ) : ℝ) * Real.log q by dsimp only [v, t]; ring,
      Real.exp_nat_mul, Real.exp_log hq0]
  have hmono : ∀ u ∈ Set.Icc w v,
      kLogDerivIntegrand x v + kLogDerivIntegrand x v * (v - u) ≤ kLogDerivIntegrand x u := by
    intro u hu
    set A : ℝ := x * Real.exp (-v)
    set E : ℝ := Real.exp (v - u)
    have hA0 : 0 < A := mul_pos hx0 (Real.exp_pos _)
    have h1A : 0 < 1 - A := one_sub_mul_exp_neg_pos hx1 (hw0.trans hwv)
    have hAE_eq : x * Real.exp (-u) = A * E := by
      dsimp only [A, E]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have h1AE : 0 < 1 - A * E := by
      rw [← hAE_eq]; exact one_sub_mul_exp_neg_pos hx1 (hw0.trans hu.1)
    have h1AE_le : 1 - A * E ≤ 1 := by linarith [mul_pos hA0 (Real.exp_pos (v - u) : 0 < E)]
    have hE_ge : 1 + (v - u) ≤ E := by simpa [add_comm] using Real.add_one_le_exp (v - u)
    have hdiff : kLogDerivIntegrand x u - kLogDerivIntegrand x v =
        A * (E - 1) / ((1 - A * E) * (1 - A)) := by
      dsimp only [kLogDerivIntegrand]; rw [hAE_eq]
      change A * E / (1 - A * E) - A / (1 - A) = _
      field_simp [h1AE.ne', h1A.ne']; ring
    have hquot1 : A * (E - 1) / (1 - A) ≤ A * (E - 1) / ((1 - A * E) * (1 - A)) :=
      div_le_div_of_nonneg_left (mul_nonneg hA0.le (by linarith [hu.2]))
        (mul_pos h1AE h1A) (by nlinarith)
    have hquot2 : (A / (1 - A)) * (v - u) ≤ A * (E - 1) / (1 - A) := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hA0.le) h1A.le
    have hhv_eq : kLogDerivIntegrand x v = A / (1 - A) := rfl
    rw [← hhv_eq] at hquot2
    linarith
  have hint_sub : IntervalIntegrable (fun u : ℝ ↦ v - u) MeasureTheory.volume w v :=
    (continuous_const.sub continuous_id).intervalIntegrable w v
  have hint_c : IntervalIntegrable (fun _ : ℝ ↦ kLogDerivIntegrand x v)
      MeasureTheory.volume w v :=
    continuous_const.intervalIntegrable w v
  have hint_m : IntervalIntegrable (fun u : ℝ ↦ kLogDerivIntegrand x v * (v - u))
      MeasureTheory.volume w v :=
    (continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable w v
  have hmono_int := intervalIntegral.integral_mono_on hwv (hint_c.add hint_m)
    (continuousOn_kLogDerivIntegrand hx1 hw0 hwv).intervalIntegrable hmono
  have hsub_int : (∫ u in w..v, (v - u)) = t ^ 2 / 2 := by
    have hd : ∀ u ∈ Set.uIcc w v,
        HasDerivAt (fun s : ℝ ↦ -(v - s) ^ 2 / 2) (v - u) u := fun u _ ↦ by
      have h2 := ((hasDerivAt_id u).const_sub v).pow 2
      simpa [pow_one, neg_div] using (h2.neg.div_const (2 : ℝ))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_sub, hvw]; ring
  rw [intervalIntegral.integral_add hint_c hint_m,
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
    hsub_int, hvw, integral_kLogDerivIntegrand_step hx1 hq0 hq1 a] at hmono_int
  have h_v : kLogDerivIntegrand x v = x * q ^ (a + 1) / (1 - x * q ^ (a + 1)) := by
    dsimp only [kLogDerivIntegrand]; rw [hexp_v]
  rw [h_v] at hmono_int; linarith

private lemma kLogDerivIntegrand_upper_step {x q : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hq0 : 0 < q) (hq1 : q < 1) (a : ℕ) :
    let t : ℝ := -Real.log q
    Real.log (1 - x * q ^ (a + 1)) - Real.log (1 - x * q ^ a) ≤
      (t - q * t ^ 2 / 2) * (x * q ^ a / (1 - x * q ^ a)) := by
  dsimp only
  set t : ℝ := -Real.log q
  have ht0 : 0 < t := neg_pos.mpr (Real.log_neg hq0 hq1)
  set w : ℝ := (a : ℝ) * t
  set v : ℝ := ((a + 1 : ℕ) : ℝ) * t
  have hvw : v - w = t := by dsimp only [v, w]; push_cast; ring
  have hw0 : 0 ≤ w := mul_nonneg (Nat.cast_nonneg a) ht0.le
  have hwv : w ≤ v := by linarith
  have hexp_w : Real.exp (-w) = q ^ a := by
    rw [show -w = (a : ℝ) * Real.log q by dsimp only [w, t]; ring,
      Real.exp_nat_mul, Real.exp_log hq0]
  have hmono : ∀ u ∈ Set.Icc w v,
      kLogDerivIntegrand x u ≤ kLogDerivIntegrand x w - q * kLogDerivIntegrand x w * (u - w) := by
    intro u hu
    set s : ℝ := u - w
    have hs0 : 0 ≤ s := sub_nonneg.mpr hu.1
    set B : ℝ := x * Real.exp (-w)
    set F : ℝ := Real.exp (-s)
    have hB0 : 0 < B := mul_pos hx0 (Real.exp_pos _)
    have h1B : 0 < 1 - B := one_sub_mul_exp_neg_pos hx1 hw0
    have hBF_eq : x * Real.exp (-u) = B * F := by
      dsimp only [B, F, s]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have h1BF : 0 < 1 - B * F := by
      rw [← hBF_eq]; exact one_sub_mul_exp_neg_pos hx1 (hw0.trans hu.1)
    have h1BF_le : 1 - B * F ≤ 1 := by linarith [mul_pos hB0 (Real.exp_pos (-s) : 0 < F)]
    have hF_ge_q : q ≤ F := by
      rw [show q = Real.exp (-t) by rw [show -t =
        Real.log q by dsimp only [t]; ring, Real.exp_log hq0]]
      exact Real.exp_le_exp.mpr (by dsimp only [s]; linarith [hu.2])
    have h1F_ge : q * s ≤ 1 - F := by
      have hexp_s : 1 + s ≤ Real.exp s := by simpa [add_comm] using Real.add_one_le_exp s
      have hmul := mul_le_mul_of_nonneg_left hexp_s (Real.exp_pos (-s)).le
      rw [mul_add, mul_one, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
      have hqs : q * s ≤ F * s := mul_le_mul_of_nonneg_right hF_ge_q hs0
      dsimp only [F]; linarith
    have hdiff : kLogDerivIntegrand x w - kLogDerivIntegrand x u =
        B * (1 - F) / ((1 - B) * (1 - B * F)) := by
      dsimp only [kLogDerivIntegrand]; rw [hBF_eq]
      change B / (1 - B) - B * F / (1 - B * F) = _
      field_simp [h1B.ne', h1BF.ne']; ring
    have hquot1 : B * (1 - F) / (1 - B) ≤ B * (1 - F) / ((1 - B) * (1 - B * F)) :=
      div_le_div_of_nonneg_left (mul_nonneg hB0.le (by linarith [mul_nonneg hq0.le hs0]))
        (mul_pos h1B h1BF) (by nlinarith)
    have hquot2 : (B / (1 - B)) * (q * s) ≤ B * (1 - F) / (1 - B) := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1F_ge hB0.le) h1B.le
    have hhw_eq : kLogDerivIntegrand x w = B / (1 - B) := rfl
    have hq_prod : q * kLogDerivIntegrand x w * s = (B / (1 - B)) * (q * s) := by
      rw [hhw_eq]; ring
    dsimp only [s] at hq_prod hquot2 ⊢
    linarith
  have hint_sub : IntervalIntegrable (fun u : ℝ ↦ u - w) MeasureTheory.volume w v :=
    (continuous_id.sub continuous_const).intervalIntegrable w v
  have hint_c : IntervalIntegrable (fun _ : ℝ ↦ kLogDerivIntegrand x w)
      MeasureTheory.volume w v :=
    continuous_const.intervalIntegrable w v
  have hint_m : IntervalIntegrable (fun u : ℝ ↦ q * kLogDerivIntegrand x w * (u - w))
      MeasureTheory.volume w v :=
    (continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable w v
  have hmono_int := intervalIntegral.integral_mono_on hwv
    (continuousOn_kLogDerivIntegrand hx1 hw0 hwv).intervalIntegrable (hint_c.sub hint_m) hmono
  have hsub_int : (∫ u in w..v, (u - w)) = t ^ 2 / 2 := by
    have hd : ∀ u ∈ Set.uIcc w v,
        HasDerivAt (fun s : ℝ ↦ (s - w) ^ 2 / 2) (u - w) u := fun u _ ↦ by
      have h2 := ((hasDerivAt_id u).sub_const w).pow 2
      simpa [pow_one] using h2.div_const (2 : ℝ)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_sub, hvw]; ring
  rw [intervalIntegral.integral_sub hint_c hint_m,
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
    hsub_int, hvw, integral_kLogDerivIntegrand_step hx1 hq0 hq1 a] at hmono_int
  have h_w : kLogDerivIntegrand x w = x * q ^ a / (1 - x * q ^ a) := by
    dsimp only [kLogDerivIntegrand]; rw [hexp_w]
  rw [h_w] at hmono_int; linarith

private lemma summable_kLogDeriv_geom {x q : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hq0 : 0 < q) (hq1 : q < 1) :
    Summable (fun a : ℕ ↦ x * q ^ a / (1 - x * q ^ a)) := by
  refine Summable.of_nonneg_of_le
    (fun a ↦ div_nonneg (mul_nonneg hx0.le (pow_nonneg hq0.le a))
      (by have := pow_le_one₀ hq0.le hq1.le (n := a); nlinarith))
    (fun a ↦ ?_)
    ((summable_geometric_of_lt_one hq0.le hq1).mul_left (x / (1 - x)))
  have hqa0 : 0 ≤ q ^ a := pow_nonneg hq0.le a
  have hqa1 : q ^ a ≤ 1 := pow_le_one₀ hq0.le hq1.le
  calc x * q ^ a / (1 - x * q ^ a)
      ≤ x * q ^ a / (1 - x) :=
        div_le_div_of_nonneg_left (mul_nonneg hx0.le hqa0) (by linarith) (by nlinarith)
    _ = (x / (1 - x)) * q ^ a := by ring

private lemma neg_log_lt_one_of_half_lt {q : ℝ} (hq_half : 1 / 2 < q) (hq1 : q < 1) :
    -Real.log q < 1 := by
  have hq0 : 0 < q := by linarith
  have hlog := Real.one_sub_inv_le_log_of_pos hq0
  have hqinv : q⁻¹ < 2 := by rw [inv_lt_comm₀ hq0 (by norm_num)]; linarith
  linarith

private lemma neg_log_one_sub_half : -Real.log (1 - (1 / 2 : ℝ)) = Real.log 2 := by
  have hhalf : (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ := by norm_num
  rw [hhalf, Real.log_inv, neg_neg]

private lemma tendsto_log_one_sub_half_pow {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Filter.Tendsto
      (fun N : ℕ ↦ Real.log (1 - (1 / 2 : ℝ) * q ^ N) - Real.log (1 - 1 / 2))
      Filter.atTop (nhds (-Real.log (1 - 1 / 2))) := by
  have hpow : Filter.Tendsto (fun N : ℕ ↦ 1 - (1 / 2 : ℝ) * q ^ N) Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub
      (tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1))
  simpa [Real.log_one] using ((Real.continuousAt_log one_ne_zero).tendsto.comp hpow).sub
    tendsto_const_nhds

private lemma kLogDerivQPoch_lower_bound {q : ℝ} (hq_half : 1 / 2 < q) (hq1 : q < 1) :
    Real.log 2 / 4 ≤ kLogDerivQPoch (1 / 2) q - (-Real.log (1 - 1 / 2)) / Real.log q := by
  have hq0 : 0 < q := by linarith
  set t : ℝ := -Real.log q
  have ht0 : 0 < t := neg_pos.mpr (Real.log_neg hq0 hq1)
  have ht1 : t < 1 := neg_log_lt_one_of_half_lt hq_half hq1
  have hsum1 : Summable (fun a : ℕ ↦ (1 / 2 : ℝ) * q ^ (a + 1) / (1 - (1 / 2 : ℝ) * q ^ (a + 1))) :=
    (summable_nat_add_iff 1).mpr
      (summable_kLogDeriv_geom (by norm_num) (by norm_num) hq0 hq1)
  have hpartial : ∀ N : ℕ,
      (t + t ^ 2 / 2) *
          (∑ a ∈ Finset.range N, (1 / 2 : ℝ) * q ^ (a + 1) / (1 - (1 / 2 : ℝ) * q ^ (a + 1))) ≤
        Real.log (1 - (1 / 2 : ℝ) * q ^ N) - Real.log (1 - 1 / 2) := by
    intro N
    rw [Finset.mul_sum]
    calc
      ∑ a ∈ Finset.range N,
          (t + t ^ 2 / 2) * ((1 / 2 : ℝ) * q ^ (a + 1) / (1 - (1 / 2 : ℝ) * q ^ (a + 1)))
        ≤ ∑ a ∈ Finset.range N,
            (Real.log (1 - (1 / 2 : ℝ) * q ^ (a + 1)) - Real.log (1 - (1 / 2 : ℝ) * q ^ a)) :=
          Finset.sum_le_sum fun a _ ↦
            kLogDerivIntegrand_lower_step (by norm_num) (by norm_num) hq0 hq1 a
      _ = Real.log (1 - (1 / 2 : ℝ) * q ^ N) - Real.log (1 - 1 / 2) := by
          simpa using Finset.sum_range_sub (fun a : ℕ ↦ Real.log (1 - (1 / 2 : ℝ) * q ^ a)) N
  have hlim_lhs : Filter.Tendsto
      (fun N : ℕ ↦ (t + t ^ 2 / 2) *
        (∑ a ∈ Finset.range N, (1 / 2 : ℝ) * q ^ (a + 1) / (1 - (1 / 2 : ℝ) * q ^ (a + 1))))
      Filter.atTop (nhds ((t + t ^ 2 / 2) * (-kLogDerivQPoch (1 / 2) q))) := by
    rw [show -kLogDerivQPoch (1 / 2) q =
      ∑' a : ℕ, (1 / 2 : ℝ) * q ^ (a + 1) / (1 - (1 / 2 : ℝ) * q ^ (a + 1)) by
      rw [kLogDerivQPoch_def, neg_neg]]
    exact tendsto_const_nhds.mul hsum1.hasSum.tendsto_sum_nat
  have htsum_le : (t + t ^ 2 / 2) * (-kLogDerivQPoch (1 / 2) q) ≤ -Real.log (1 - 1 / 2) :=
    le_of_tendsto_of_tendsto hlim_lhs (tendsto_log_one_sub_half_pow hq0 hq1)
      (Filter.Eventually.of_forall hpartial)
  rw [neg_log_one_sub_half] at htsum_le ⊢
  rw [show Real.log q = -t by dsimp only [t]; ring, div_neg, sub_neg_eq_add]
  have ht2_pos : 0 < t + t ^ 2 / 2 := by positivity
  have hdiv1 : -kLogDerivQPoch (1 / 2) q ≤ Real.log 2 / (t + t ^ 2 / 2) :=
    (le_div_iff₀' ht2_pos).mpr htsum_le
  have hdiff_id : Real.log 2 / t - Real.log 2 / (t + t ^ 2 / 2) = Real.log 2 / (2 + t) := by
    field_simp [ht0.ne', (by linarith : 2 + t ≠ 0), ht2_pos.ne']; ring
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hstep : Real.log 2 / 4 ≤ Real.log 2 / (2 + t) :=
    div_le_div_of_nonneg_left hlog2_pos.le (by linarith) (by linarith)
  linarith

private lemma kLogDerivQPoch₀_upper_bound {q : ℝ} (hq_half : 1 / 2 < q) (hq1 : q < 1) :
    kLogDerivQPoch₀ (1 / 2) q - (-Real.log (1 - 1 / 2)) / Real.log q ≤ -(Real.log 2 / 8) := by
  have hq0 : 0 < q := by linarith
  set t : ℝ := -Real.log q
  have ht0 : 0 < t := neg_pos.mpr (Real.log_neg hq0 hq1)
  have ht1 : t < 1 := neg_log_lt_one_of_half_lt hq_half hq1
  have hsum0 := summable_kLogDeriv_geom (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) hq0 hq1
  have hpartial : ∀ N : ℕ,
      Real.log (1 - (1 / 2 : ℝ) * q ^ N) - Real.log (1 - 1 / 2) ≤
        (t - q * t ^ 2 / 2) *
          (∑ a ∈ Finset.range N, (1 / 2 : ℝ) * q ^ a / (1 - (1 / 2 : ℝ) * q ^ a)) := by
    intro N
    rw [Finset.mul_sum]
    calc
      Real.log (1 - (1 / 2 : ℝ) * q ^ N) - Real.log (1 - 1 / 2)
        = ∑ a ∈ Finset.range N,
            (Real.log (1 - (1 / 2 : ℝ) * q ^ (a + 1)) - Real.log (1 - (1 / 2 : ℝ) * q ^ a)) := by
          simpa using
            (Finset.sum_range_sub (fun a : ℕ ↦ Real.log (1 - (1 / 2 : ℝ) * q ^ a)) N).symm
      _ ≤ ∑ a ∈ Finset.range N,
            (t - q * t ^ 2 / 2) * ((1 / 2 : ℝ) * q ^ a / (1 - (1 / 2 : ℝ) * q ^ a)) :=
          Finset.sum_le_sum fun a _ ↦
            kLogDerivIntegrand_upper_step (by norm_num) (by norm_num) hq0 hq1 a
  have hlim_rhs : Filter.Tendsto
      (fun N : ℕ ↦ (t - q * t ^ 2 / 2) *
        (∑ a ∈ Finset.range N, (1 / 2 : ℝ) * q ^ a / (1 - (1 / 2 : ℝ) * q ^ a)))
      Filter.atTop (nhds ((t - q * t ^ 2 / 2) * (-kLogDerivQPoch₀ (1 / 2) q))) := by
    rw [show -kLogDerivQPoch₀ (1 / 2) q =
      ∑' a : ℕ, (1 / 2 : ℝ) * q ^ a / (1 - (1 / 2 : ℝ) * q ^ a) by
      rw [kLogDerivQPoch₀_def, neg_neg]]
    exact tendsto_const_nhds.mul hsum0.hasSum.tendsto_sum_nat
  have htsum_ge : -Real.log (1 - 1 / 2) ≤ (t - q * t ^ 2 / 2) * (-kLogDerivQPoch₀ (1 / 2) q) :=
    le_of_tendsto_of_tendsto (tendsto_log_one_sub_half_pow hq0 hq1) hlim_rhs
      (Filter.Eventually.of_forall hpartial)
  rw [neg_log_one_sub_half] at htsum_ge ⊢
  rw [show Real.log q = -t by dsimp only [t]; ring, div_neg, sub_neg_eq_add]
  have ht2_pos : 0 < t - q * t ^ 2 / 2 := by nlinarith
  have hdiv1 : Real.log 2 / (t - q * t ^ 2 / 2) ≤ -kLogDerivQPoch₀ (1 / 2) q :=
    (div_le_iff₀' ht2_pos).mpr htsum_ge
  have h2qt_pos : 0 < 2 - q * t := by nlinarith
  have hdiff_id :
      Real.log 2 / (t - q * t ^ 2 / 2) - Real.log 2 / t = q * Real.log 2 / (2 - q * t) := by
    field_simp [ht0.ne', (by nlinarith : 2 - t * q ≠ 0), ht2_pos.ne']
    ring
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hstep1 : Real.log 2 / 4 ≤ q * Real.log 2 / 2 := by nlinarith
  have hstep2 : q * Real.log 2 / 2 ≤ q * Real.log 2 / (2 - q * t) :=
    div_le_div_of_nonneg_left (mul_nonneg hq0.le hlog2_pos.le) h2qt_pos (by nlinarith)
  linarith

private lemma not_isLittleO_log_of_bound {f : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hf : ∀ q : ℝ, 1 / 2 < q → q < 1 → c ≤ |f q|) :
    ¬ Asymptotics.IsLittleO (nhdsWithin (1 : ℝ) (Set.Iio 1)) f Real.log := by
  intro ho
  have hev1 : ∀ᶠ q : ℝ in nhdsWithin (1 : ℝ) (Set.Iio 1), |f q| ≤ 1 * |Real.log q| := by
    simpa [Real.norm_eq_abs] using (Asymptotics.isLittleO_iff.mp ho) zero_lt_one
  have hev2 : ∀ᶠ q : ℝ in nhdsWithin (1 : ℝ) (Set.Iio 1), q ∈ Set.Ioo (1 / 2 : ℝ) 1 :=
    Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)
  have hlog_tend : Filter.Tendsto (fun q : ℝ ↦ |Real.log q|)
      (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds 0) := by
    have hcont : ContinuousAt (fun q : ℝ ↦ |Real.log q|) 1 :=
      continuous_abs.continuousAt.comp (Real.continuousAt_log one_ne_zero)
    simpa [Real.log_one] using tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Iio 1) hcont.tendsto
  have hev3 : ∀ᶠ q : ℝ in nhdsWithin (1 : ℝ) (Set.Iio 1), |Real.log q| < c :=
    hlog_tend (gt_mem_nhds hc)
  have hne : Filter.NeBot (nhdsWithin (1 : ℝ) (Set.Iio 1)) :=
    mem_closure_iff_nhdsWithin_neBot.mp (by simp)
  obtain ⟨q, hq1, hq2, hq3⟩ := (hev1.and (hev2.and hev3)).exists
  linarith [hf q hq2.1 hq2.2]

/-- Counterexample refuting the `o(\ln q)` remainder claim in `Lemma 4.8` (`maindraft.tex`, line
1185) at `x = 1 / 2` under both the `a \ge 1` (`kLogDerivQPoch`) and `m \ge 0` (`kLogDerivQPoch₀`)
indexing conventions. -/
theorem printed_kLogDerivQPoch_remainder_counterexample :
    (∀ q : ℝ, 1 / 2 < q → q < 1 →
      Real.log 2 / 4 ≤ kLogDerivQPoch (1 / 2) q - (-Real.log (1 - 1 / 2)) / Real.log q) ∧
    ¬ Asymptotics.IsLittleO (nhdsWithin (1 : ℝ) (Set.Iio 1))
      (fun q : ℝ ↦ kLogDerivQPoch (1 / 2) q - (-Real.log (1 - 1 / 2)) / Real.log q) Real.log ∧
    (∀ q : ℝ, 1 / 2 < q → q < 1 →
      kLogDerivQPoch₀ (1 / 2) q - (-Real.log (1 - 1 / 2)) / Real.log q ≤ -(Real.log 2 / 8)) ∧
    ¬ Asymptotics.IsLittleO (nhdsWithin (1 : ℝ) (Set.Iio 1))
      (fun q : ℝ ↦ kLogDerivQPoch₀ (1 / 2) q - (-Real.log (1 - 1 / 2)) / Real.log q) Real.log := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨@kLogDerivQPoch_lower_bound, ?_, @kLogDerivQPoch₀_upper_bound, ?_⟩
  · refine not_isLittleO_log_of_bound (c := Real.log 2 / 4) (div_pos hlog2 (by norm_num))
      fun q hq1 hq2 ↦ (kLogDerivQPoch_lower_bound hq1 hq2).trans (le_abs_self _)
  · refine not_isLittleO_log_of_bound (c := Real.log 2 / 8) (div_pos hlog2 (by norm_num))
      fun q hq1 hq2 ↦ ?_
    have hb := kLogDerivQPoch₀_upper_bound hq1 hq2
    have habs : -(kLogDerivQPoch₀ (1 / 2) q - (-Real.log (1 - 1 / 2)) / Real.log q) ≤
        |kLogDerivQPoch₀ (1 / 2) q - (-Real.log (1 - 1 / 2)) / Real.log q| := neg_le_abs _
    linarith

/-! ### Joint Non-Vacuity Witnesses on `Gr(2, 4)` -/

/-- Intended-domain joint non-vacuity check for `cohSolGrSeries_solves_qde`: on `Gr(2, 4)` with
torus weights `u_l = l`, shift parameter `\epsilon = i`, and fixed-point `2`-subset `r = {0, 2}`,
all regularity hypotheses (`hr`, `hε`, `hreg_fp`, `hreg_pair`) hold simultaneously. -/
theorem cohSolGrSeries_solves_qde_gr24 (lam : YoungDiagram.BoxDiagram 2 (4 - 2)) :
    eulerTwistDeriv (∑ j : Fin 2, ((![0, 2] j : ℕ) : ℂ)) Complex.I
        (cohSolGrSeries 2 4 (fun j ↦ ((![0, 2] j : ℕ) : ℂ)) Complex.I
          (fun l ↦ (l : ℂ)) lam) =
      mcOperatorSeries 2 4 (by omega) (fun l ↦ (l : ℂ))
        (fun μ ↦ cohSolGrSeries 2 4 (fun j ↦ ((![0, 2] j : ℕ) : ℂ)) Complex.I
          (fun l ↦ (l : ℂ)) μ) lam := by
  refine cohSolGrSeries_solves_qde (by omega) (by omega) lam
    (fun j ↦ by fin_cases j <;> simp) Complex.I_ne_zero (fun l ↦ (l : ℂ)) ?_ ?_
  · intro j d hd l _ hzero
    have hmul := congrArg (· * Complex.I) hzero
    simp only [sub_mul, add_mul, div_mul_cancel₀ _ Complex.I_ne_zero, zero_mul] at hmul
    have him := congrArg Complex.im hmul
    simp only [Complex.sub_im, Complex.add_im, Complex.natCast_im, Complex.mul_im,
      Complex.natCast_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, sub_zero,
      Complex.zero_im] at him
    have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    linarith
  · intro i j hij m hzero
    have hmul := congrArg (· * Complex.I) hzero
    simp only [add_mul, div_mul_cancel₀ _ Complex.I_ne_zero, zero_mul] at hmul
    have hre := congrArg Complex.re hmul
    simp only [Complex.add_re, Complex.sub_re, Complex.natCast_re, Complex.mul_re,
      Complex.intCast_re, Complex.I_re, mul_zero, Complex.intCast_im, Complex.I_im, mul_one,
      sub_self, add_zero, Complex.zero_re] at hre
    fin_cases i <;> fin_cases j <;> simp at hij hre

private lemma two_pow_ne_three (k : ℕ) : 2 ^ k ≠ 3 := by
  rcases Nat.lt_or_ge k 2 with hk | hk
  · interval_cases k <;> decide
  · have hle : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    omega

private lemma one_ne_three_mul_half_zpow (m : ℤ) :
    (1 : ℂ) ≠ 3 * (1 / 2 : ℂ) ^ m ∧ (3 : ℂ) ≠ 1 * (1 / 2 : ℂ) ^ m := by
  rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
  · simp only [zpow_natCast, one_mul]
    have hcancel : (2 : ℂ) ^ k * (1 / 2 : ℂ) ^ k = 1 := by rw [← mul_pow]; norm_num
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hmul : ((2 ^ k : ℕ) : ℂ) = ((3 : ℕ) : ℂ) := by
        calc ((2 ^ k : ℕ) : ℂ) = (2 : ℂ) ^ k * 1 := by push_cast; ring
          _ = (2 : ℂ) ^ k * (3 * (1 / 2 : ℂ) ^ k) := by rw [← h]
          _ = 3 * ((2 : ℂ) ^ k * (1 / 2 : ℂ) ^ k) := by ring
          _ = ((3 : ℕ) : ℂ) := by rw [hcancel]; norm_num
      exact two_pow_ne_three k (Nat.cast_injective hmul)
    · have hmul : ((3 * 2 ^ k : ℕ) : ℂ) = ((1 : ℕ) : ℂ) := by
        calc ((3 * 2 ^ k : ℕ) : ℂ) = (2 : ℂ) ^ k * 3 := by push_cast; ring
          _ = (2 : ℂ) ^ k * (1 / 2 : ℂ) ^ k := by rw [h]
          _ = ((1 : ℕ) : ℂ) := by rw [hcancel]; norm_num
      have hint : 3 * 2 ^ k = 1 := Nat.cast_injective hmul
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      omega
  · simp only [zpow_neg, zpow_natCast, ← inv_pow, one_mul]
    have hinv : ((1 / 2 : ℂ)⁻¹) ^ k = (2 : ℂ) ^ k := by norm_num
    rw [hinv]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hmul : ((3 * 2 ^ k : ℕ) : ℂ) = ((1 : ℕ) : ℂ) := by push_cast; exact h.symm
      have hint : 3 * 2 ^ k = 1 := Nat.cast_injective hmul
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      omega
    · have hmul : ((2 ^ k : ℕ) : ℂ) = ((3 : ℕ) : ℂ) := by push_cast; exact h.symm
      exact two_pow_ne_three k (Nat.cast_injective hmul)

/-- Intended-domain joint non-vacuity check for `qkSolSeries_solves_qde`: on `Gr(2, 4)` with
`q = 1 / 2`, torus weights `u_l = l + 1`, and fixed point `x = (1, 3)` (`r = {0, 2}`), all six
hypotheses (`hq`, `hq0`, `hx0`, `hu0`, `hx_nonres`, `hx_fp`) hold simultaneously and the
K-theoretic QDE holds for every `lam : BoxDiagram 2 (4 - 2)`. -/
theorem qkSolSeries_solves_qde_gr24 (lam : YoungDiagram.BoxDiagram 2 (4 - 2)) :
    (∏ b : Fin 2, (![(1 : ℂ), 3] b)) •
        qShiftSeries (1 / 2 : ℂ)
          (qkSolSeries 2 4 ![(1 : ℂ), 3] (fun l : ℕ ↦ ((l + 1 : ℕ) : ℂ)) (1 / 2 : ℂ) lam.1) =
      qkMOperatorSeries 2 4 (by omega) (fun l : ℕ ↦ ((l + 1 : ℕ) : ℂ))
        (qkSolSeries 2 4 ![(1 : ℂ), 3] (fun l : ℕ ↦ ((l + 1 : ℕ) : ℂ)) (1 / 2 : ℂ)) lam := by
  refine qkSolSeries_solves_qde (by omega) (by omega)
    ![(1 : ℂ), 3] (fun l : ℕ ↦ ((l + 1 : ℕ) : ℂ)) (1 / 2 : ℂ)
    (by norm_num) (by norm_num)
    (fun b ↦ by fin_cases b <;> norm_num)
    (fun l ↦ by fin_cases l <;> norm_num)
    ?_ ?_ lam
  · intro b c hbc m hm
    fin_cases b <;> fin_cases c
    · exact absurd rfl hbc
    · exact (one_ne_three_mul_half_zpow m).1 hm
    · exact (one_ne_three_mul_half_zpow m).2 hm
    · exact absurd rfl hbc
  · intro b
    fin_cases b
    · exact ⟨0, by norm_num⟩
    · exact ⟨2, by norm_num⟩

private lemma gr24Part00_val : gr24Part00.1 = ⊥ := by
  let botBox : YoungDiagram.BoxDiagram 2 (4 - 2) := ⟨⊥, YoungDiagram.fitsInBox_bot 2 (4 - 2)⟩
  have hsub : subsetFinset (by omega : 2 ≤ 4) botBox = {0, 1} := by
    ext x
    simp only [mem_subsetFinset_iff, Fin.ext_iff, coe_subsetEmb_apply, botBox,
      YoungDiagram.rowLen_bot, zero_add, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, hi⟩; fin_cases i <;> simp [← hi]
    · rintro (h | h)
      · exact ⟨0, by simp [h]⟩
      · exact ⟨1, by simp [h]⟩
  have heq : gr24Part00 = botBox :=
    subsetFinset_injective (by omega : 2 ≤ 4) (subsetFinset_gr24Part00.trans hsub.symm)
  exact congrArg Subtype.val heq

private lemma log_two_mul_I_sub_neg :
    Complex.log (2 * Complex.I) - Complex.log (-2 * Complex.I) = (Real.pi : ℂ) * Complex.I := by
  have h1 : Complex.log (2 * Complex.I) = (Real.log 2 : ℂ) + (Real.pi / 2 : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [Complex.log_re]
    · have harg : (2 * Complex.I).arg = Real.pi / 2 := by
        simpa using Complex.arg_real_mul Complex.I (by norm_num : (0 : ℝ) < 2)
      simp [Complex.log_im, harg]
  have h2 : Complex.log (-2 * Complex.I) = (Real.log 2 : ℂ) - (Real.pi / 2 : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [Complex.log_re]
    · have harg : (-(2 * Complex.I)).arg = -(Real.pi / 2) := by
        have hrew : -(2 * Complex.I) = ((2 : ℝ) : ℂ) * (-Complex.I) := by push_cast; ring
        rw [hrew, Complex.arg_real_mul (-Complex.I) (by norm_num : (0 : ℝ) < 2), Complex.arg_neg_I]
      simp [Complex.log_im, harg]
  rw [h1, h2]; ring

private lemma four_mul_log_one_add_signed_I {s : ℝ} (hs : s = 1 ∨ s = -1) :
    4 * Complex.log ((1 : ℂ) + (s : ℂ) * Complex.I) =
      2 * (Real.log 2 : ℂ) + (s : ℂ) * (Real.pi : ℂ) * Complex.I := by
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hnorm : ‖(1 : ℂ) + (s : ℂ) * Complex.I‖ = Real.sqrt 2 := by
    rw [← Complex.ofReal_one, Complex.norm_add_mul_I]
    norm_num [hs2]
  have harg : ((1 : ℂ) + (s : ℂ) * Complex.I).arg = s * (Real.pi / 4) := by
    have hcos : Real.cos (s * (Real.pi / 4)) = Real.sqrt 2 / 2 := by
      rcases hs with rfl | rfl <;> simp [Real.cos_pi_div_four]
    have hsin : Real.sin (s * (Real.pi / 4)) = s * (Real.sqrt 2 / 2) := by
      rcases hs with rfl | rfl <;> simp [Real.sin_pi_div_four]
    have hsq : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
      exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hrew : (1 : ℂ) + (s : ℂ) * Complex.I =
        ((Real.sqrt 2 : ℝ) : ℂ) *
          (Complex.cos ((s * (Real.pi / 4) : ℝ) : ℂ) +
            Complex.sin ((s * (Real.pi / 4) : ℝ) : ℂ) * Complex.I) := by
      calc (1 : ℂ) + (s : ℂ) * Complex.I
          = (((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)) / 2 *
              ((1 : ℂ) + (s : ℂ) * Complex.I) := by rw [hsq]; ring
        _ = ((Real.sqrt 2 : ℝ) : ℂ) *
              (((Real.sqrt 2 : ℝ) : ℂ) / 2 +
                (s : ℂ) * (((Real.sqrt 2 : ℝ) : ℂ) / 2) * Complex.I) := by ring
        _ = ((Real.sqrt 2 : ℝ) : ℂ) *
              (Complex.cos ((s * (Real.pi / 4) : ℝ) : ℂ) +
                Complex.sin ((s * (Real.pi / 4) : ℝ) : ℂ) * Complex.I) := by
            rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]; push_cast; ring
    have hbd : s * (Real.pi / 4) ∈ Set.Ioc (-Real.pi) Real.pi := by
      rcases hs with rfl | rfl <;> constructor <;> linarith [Real.pi_pos]
    rw [hrew, Complex.arg_real_mul _ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)),
      Complex.arg_cos_add_sin_mul_I hbd]
  have hlog : Complex.log ((1 : ℂ) + (s : ℂ) * Complex.I) =
      (Real.log 2 / 2 : ℂ) + (s : ℂ) * (Real.pi / 4 : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [Complex.log_re, hnorm, Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    · simp [Complex.log_im, harg]
  rw [hlog]; ring

private lemma four_mul_log_one_add_I :
    4 * Complex.log (1 + Complex.I) = 2 * (Real.log 2 : ℂ) + (Real.pi : ℂ) * Complex.I := by
  simpa using four_mul_log_one_add_signed_I (Or.inl rfl)

private lemma four_mul_log_one_sub_I :
    4 * Complex.log (1 - Complex.I) = 2 * (Real.log 2 : ℂ) - (Real.pi : ℂ) * Complex.I := by
  have h := four_mul_log_one_add_signed_I (Or.inr rfl)
  push_cast at h
  simpa [sub_eq_add_neg] using h

/-- Joint non-vacuity witness for the cohomological saddle-point asymptotics and Bethe
eigenvector theorems (`Proposition 3.6`, `Subsection 3.5`): on `Gr(2, 4)` with
`x = ![2 + Complex.I, 2 - Complex.I]`, `u = fun _ ↦ 1`, `z = 4`, and `d = fun _ ↦ 0`, all
slit-plane regularity hypotheses hold, the complex saddle-point expression converges to `0`,
`CohBetheEq 2 4 x u z` holds, `cohOffShellBetheVector 2 4 x u` is nonzero (`= 1` at `(0, 0)`),
and `cohOffShellBetheVector 2 4 x u` is an eigenvector of `(cohQuantumMultMat 2 4 _ u z)ᵀ` and
`(mcOperator 2 4 _ u z)ᵀ` with eigenvalue `x 0 + x 1 = 4`. -/
theorem cohBethe_eigenvector_gr24 :
    let x : Fin 2 → ℂ := ![2 + Complex.I, 2 - Complex.I]
    let u : ℕ → ℂ := fun _ ↦ 1
    let z : ℂ := 4
    let d : Fin 2 → ℕ := fun _ ↦ 0
    (∀ b c : Fin 2, b ≠ c → (x b - x c) ∈ Complex.slitPlane) ∧
    (∀ j : Fin 2, ∀ l ∈ Finset.range 4, (x j - u l) ∈ Complex.slitPlane) ∧
    (∀ j : Fin 2,
      Filter.Tendsto (cohComplexSaddlePointExpr 2 4 x u z d j)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) ∧
    CohBetheEq 2 4 x u z ∧
    cohOffShellBetheVector 2 4 x u gr24Part00 = 1 ∧
    cohOffShellBetheVector 2 4 x u gr24Part00 ≠ 0 ∧
    (cohQuantumMultMat 2 4 (by omega) u z)ᵀ.mulVec (cohOffShellBetheVector 2 4 x u) =
      (∑ j : Fin 2, x j) • cohOffShellBetheVector 2 4 x u ∧
    ∀ μ : YoungDiagram.BoxDiagram 2 (4 - 2),
      ∑ lam : YoungDiagram.BoxDiagram 2 (4 - 2),
        mcOperator 2 4 (by omega) u z (basisVec μ) lam * cohOffShellBetheVector 2 4 x u lam =
      (∑ j : Fin 2, x j) * cohOffShellBetheVector 2 4 x u μ := by
  dsimp only
  set x : Fin 2 → ℂ := ![2 + Complex.I, 2 - Complex.I]
  set u : ℕ → ℂ := fun _ ↦ 1
  set z : ℂ := 4
  set d : Fin 2 → ℕ := fun _ ↦ 0
  have hx_slit : ∀ b c : Fin 2, b ≠ c → (x b - x c) ∈ Complex.slitPlane := by
    intro b c hbc
    rw [Complex.mem_slitPlane_iff]
    fin_cases b <;> fin_cases c
    · exact absurd rfl hbc
    · right; simp [x]
    · right; simp [x]; norm_num
    · exact absurd rfl hbc
  have hx_inj : Function.Injective x := fun b c h ↦ by
    by_contra hne
    exact Complex.slitPlane_ne_zero (hx_slit b c hne) (sub_eq_zero.mpr h)
  have hu_slit : ∀ j : Fin 2, ∀ l ∈ Finset.range 4, (x j - u l) ∈ Complex.slitPlane := by
    intro j l _
    rw [Complex.mem_slitPlane_iff]
    fin_cases j
    · left; simp [x, u]
    · left; simp [x, u]
  have hz : z ≠ 0 := by dsimp only [z]; norm_num
  have hlog4 : Complex.log z = 2 * (Real.log 2 : ℂ) := by
    have h4 : z = ((2 : ℝ) ^ 2 : ℝ) := by dsimp only [z]; norm_num
    rw [h4, ← Complex.ofReal_log (by positivity), Real.log_pow]; push_cast; ring
  have hsaddle : ∀ j : Fin 2,
      Filter.Tendsto (cohComplexSaddlePointExpr 2 4 x u z d j)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    intro j
    have hzero :
        (∑ b ∈ Finset.univ.filter (· ≠ j), Complex.log (x j - x b) -
          ∑ c ∈ Finset.univ.filter (· ≠ j), Complex.log (x c - x j) -
          ∑ l ∈ Finset.range 4, Complex.log (x j - u l) + Complex.log z) = 0 := by
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
      · have hf : Finset.univ.filter (· ≠ (0 : Fin 2)) = {1} := by ext i; fin_cases i <;> simp
        rw [hf, Finset.sum_singleton, Finset.sum_singleton]
        have hx01 : x 0 - x 1 = 2 * Complex.I := by
          simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
        have hx10 : x 1 - x 0 = -2 * Complex.I := by
          simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
        have hxu : ∀ l : ℕ, x 0 - u l = 1 + Complex.I := fun _ ↦ by
          simp only [x, u, Matrix.cons_val_zero]; ring
        simp_rw [hxu]
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_ofNat]
        rw [hx01, hx10, log_two_mul_I_sub_neg, four_mul_log_one_add_I, hlog4]; ring
      · have hf : Finset.univ.filter (· ≠ (1 : Fin 2)) = {0} := by ext i; fin_cases i <;> simp
        rw [hf, Finset.sum_singleton, Finset.sum_singleton]
        have hx10 : x 1 - x 0 = -2 * Complex.I := by
          simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
        have hx01 : x 0 - x 1 = 2 * Complex.I := by
          simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
        have hxu : ∀ l : ℕ, x 1 - u l = 1 - Complex.I := fun _ ↦ by
          simp only [x, u, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
        simp_rw [hxu]
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_ofNat]
        rw [hx10, hx01, ← neg_sub (Complex.log (2 * Complex.I)), log_two_mul_I_sub_neg,
          four_mul_log_one_sub_I, hlog4]; ring
    simpa only [hzero] using tendsto_cohComplexSaddlePointExpr hx_slit hu_slit z d j
  have hbethe : CohBetheEq 2 4 x u z :=
    cohBetheEq_of_saddlePoint_limit hx_slit hu_slit hz hsaddle
  have hvec_bot : cohOffShellBetheVector 2 4 x u gr24Part00 = 1 := by
    rw [cohOffShellBetheVector_apply, gr24Part00_val, evalFactSchur_two_bot]
  refine ⟨hx_slit, hu_slit, hsaddle, hbethe, hvec_bot, ?_,
    cohQuantumMultMat_transpose_mulVec_betheVector (by omega) (by omega) hx_inj u z hbethe,
    mcOperator_transpose_betheVector (by omega) (by omega) hx_inj u z hbethe⟩
  rw [hvec_bot]
  exact one_ne_zero

/-- Joint non-vacuity witness for the K-theoretic saddle-point asymptotics and Bethe eigenvector
theorems (`Proposition 4.7`, `Subsection 4.4`): on `Gr(2, 4)` with `x = ![1, -1]`,
`u = fun l ↦ if Even l then 2 else -2`, and `z = 9 / 16`, all slit-plane regularity hypotheses
hold, the complex saddle-point expression converges to `0` as `q → 1⁻`, `KBetheEq 2 4 x u z`
holds, `kOffShellBetheVector 2 4 x u` is nonzero (`= 1` at `(0, 0)`), and
`kOffShellBetheVector 2 4 x u` is an eigenvector of `(kQuantumMultMat 2 4 _ u z)ᵀ` and
`(qkMOperator 2 4 _ u z)ᵀ` with eigenvalue `x 0 * x 1 = -1`. -/
theorem kBethe_eigenvector_gr24 :
    let x : Fin 2 → ℂ := ![1, -1]
    let u : ℕ → ℂ := fun l ↦ if Even l then 2 else -2
    let z : ℂ := 9 / 16
    Function.Injective x ∧
    (∀ j : Fin 2, x j ≠ 0) ∧
    (∀ b c : Fin 2, b ≠ c → x b / x c ∉ Complex.ofReal '' Set.Ici (1 : ℝ)) ∧
    (∀ j : Fin 2, ∀ l ∈ Finset.range 4, x j / u l ∉ Complex.ofReal '' Set.Ici (1 : ℝ)) ∧
    (∀ l : ℕ, u l ≠ 0) ∧
    z ≠ 0 ∧
    (∀ j : Fin 2,
      Filter.Tendsto (kComplexSaddlePointExpr 2 4 x u z j)
        (nhdsWithin 1 (Set.Iio 1)) (nhds 0)) ∧
    KBetheEq 2 4 x u z ∧
    kOffShellBetheVector 2 4 x u gr24Part00 = 1 ∧
    kOffShellBetheVector 2 4 x u gr24Part00 ≠ 0 ∧
    (kQuantumMultMat 2 4 (by omega) u z)ᵀ.mulVec (kOffShellBetheVector 2 4 x u) =
      (∏ j : Fin 2, x j) • kOffShellBetheVector 2 4 x u ∧
    ∀ lam : YoungDiagram.BoxDiagram 2 (4 - 2),
      ∑ η : YoungDiagram.BoxDiagram 2 (4 - 2),
        qkMOperator 2 4 (by omega) u z (basisVec lam) η * kOffShellBetheVector 2 4 x u η =
      (∏ j : Fin 2, x j) * kOffShellBetheVector 2 4 x u lam := by
  dsimp only
  set x : Fin 2 → ℂ := ![1, -1]
  set u : ℕ → ℂ := fun l ↦ if Even l then 2 else -2
  set z : ℂ := 9 / 16
  have hx_inj : Function.Injective x := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all [x] <;> norm_num at hab
  have hx0 : ∀ j : Fin 2, x j ≠ 0 := fun j ↦ by fin_cases j <;> simp [x]
  have hx_pair : ∀ b c : Fin 2, b ≠ c → x b / x c ∉ Complex.ofReal '' Set.Ici (1 : ℝ) := by
    intro b c hbc
    rintro ⟨r, hr, hrc⟩
    rw [Set.mem_Ici] at hr
    have hre := congrArg Complex.re hrc
    simp only [Complex.ofReal_re] at hre
    fin_cases b <;> fin_cases c <;> simp_all [x] <;> linarith
  have hu : ∀ j : Fin 2, ∀ l ∈ Finset.range 4,
      x j / u l ∉ Complex.ofReal '' Set.Ici (1 : ℝ) := by
    intro j l hl
    rw [Finset.mem_range] at hl
    rintro ⟨r, hr, hrc⟩
    rw [Set.mem_Ici] at hr
    have hre := congrArg Complex.re hrc
    simp only [Complex.ofReal_re] at hre
    fin_cases j <;> interval_cases l <;>
      simp [x, u, show ¬ Even (3 : ℕ) by decide] at hre <;> norm_num at hre <;> linarith
  have hu0 : ∀ l : ℕ, u l ≠ 0 := fun l ↦ by dsimp only [u]; split_ifs <;> norm_num
  have hz : z ≠ 0 := by dsimp only [z]; norm_num
  have hlog_id : (Complex.log (1 / 2 : ℂ) + Complex.log (3 / 2 : ℂ) +
      Complex.log (1 / 2 : ℂ) + Complex.log (3 / 2 : ℂ)) - Complex.log (9 / 16 : ℂ) = 0 := by
    have h12 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    have h32 : (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) := by push_cast; rfl
    have h916 : (9 / 16 : ℂ) = ((9 / 16 : ℝ) : ℂ) := by push_cast; rfl
    rw [h12, h32, h916, ← Complex.ofReal_log (by norm_num), ← Complex.ofReal_log (by norm_num),
      ← Complex.ofReal_log (by norm_num)]
    norm_cast
    rw [one_div, Real.log_inv, Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num),
      show (9 : ℝ) = 3 ^ 2 by norm_num, show (16 : ℝ) = 2 ^ 4 by norm_num,
      Real.log_pow, Real.log_pow, Nat.cast_ofNat, Nat.cast_ofNat]
    ring
  have hvanish : ∀ j : Fin 2,
      ∑ c ∈ Finset.univ.filter (· ≠ j), (-Complex.log (1 - x j / x c)) +
        ∑ b ∈ Finset.univ.filter (· ≠ j), Complex.log (1 - x b / x j) +
        ∑ l ∈ Finset.range 4, Complex.log (1 - x j / u l) - Complex.log z = 0 := by
    intro j
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
    · have hf0 : (Finset.univ.filter (· ≠ (0 : Fin 2))) = {1} := by
        ext i; fin_cases i <;> simp
      rw [hf0, Finset.sum_singleton, Finset.sum_singleton, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [x, u, z, Matrix.cons_val_zero, Matrix.cons_val_one, Even.zero, ↓reduceIte,
        Nat.not_even_one, show Even (2 : ℕ) by decide, show ¬ Even (3 : ℕ) by decide]
      have hsub1 : (1 : ℂ) - 1 / (-1) = 2 := by norm_num
      have hsub2 : (1 : ℂ) - (-1) / 1 = 2 := by norm_num
      have hsub3 : (1 : ℂ) - 1 / 2 = 1 / 2 := by norm_num
      have hsub4 : (1 : ℂ) - 1 / (-2) = 3 / 2 := by norm_num
      rw [hsub1, hsub2, hsub3, hsub4, neg_add_cancel, zero_add]
      exact hlog_id
    · have hf1 : (Finset.univ.filter (· ≠ (1 : Fin 2))) = {0} := by
        ext i; fin_cases i <;> simp
      rw [hf1, Finset.sum_singleton, Finset.sum_singleton, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [x, u, z, Matrix.cons_val_zero, Matrix.cons_val_one, Even.zero, ↓reduceIte,
        Nat.not_even_one, show Even (2 : ℕ) by decide, show ¬ Even (3 : ℕ) by decide]
      have hsub1 : (1 : ℂ) - (-1) / 1 = 2 := by norm_num
      have hsub2 : (1 : ℂ) - 1 / (-1) = 2 := by norm_num
      have hsub3 : (1 : ℂ) - (-1) / 2 = 3 / 2 := by norm_num
      have hsub4 : (1 : ℂ) - (-1) / (-2) = 1 / 2 := by norm_num
      rw [hsub1, hsub2, hsub3, hsub4, neg_add_cancel, zero_add]
      calc Complex.log (3 / 2 : ℂ) + Complex.log (1 / 2 : ℂ) +
            Complex.log (3 / 2 : ℂ) + Complex.log (1 / 2 : ℂ) - Complex.log (9 / 16 : ℂ)
          = (Complex.log (1 / 2 : ℂ) + Complex.log (3 / 2 : ℂ) +
              Complex.log (1 / 2 : ℂ) + Complex.log (3 / 2 : ℂ)) - Complex.log (9 / 16 : ℂ) := by
            ring
        _ = 0 := hlog_id
  have hsaddle : ∀ j : Fin 2,
      Filter.Tendsto (kComplexSaddlePointExpr 2 4 x u z j)
        (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
    intro j
    simpa only [hvanish j] using tendsto_kComplexSaddlePointExpr hx_pair hu z j
  have hbethe : KBetheEq 2 4 x u z :=
    kBetheEq_of_complex_saddlePoint_limit hx0 hx_pair hu hz hsaddle
  have hvec_bot : kOffShellBetheVector 2 4 x u gr24Part00 = 1 := by
    rw [kOffShellBetheVector_apply, gr24Part00_val, evalDoubleGrothendieck_two_bot]
  refine ⟨hx_inj, hx0, hx_pair, hu, hu0, hz, hsaddle, hbethe, hvec_bot, ?_,
    kQuantumMultMat_transpose_mulVec_betheVector (by omega) (by omega) hx_inj hx0 hu0 z hbethe,
    fun lam ↦ qkMOperator_transpose_betheVector (by omega) (by omega) hx_inj hx0 hu0 z hbethe lam⟩
  rw [hvec_bot]
  exact one_ne_zero

end Papers.arxiv_2510_21653
