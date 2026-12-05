module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdelmoumene Boulahia, Soheir Belaloui,
   "Reliability of three-state k-out-of-n:G system with non-homogeneous Markov dependent
   components", arXiv:2501.09105 (v1), https://arxiv.org/abs/2501.09105v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_09105.Decreasing

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Numerical Examples and Source Discrepancies Verification (Section 3)

This module formalizes Section 3 (Examples 1 and 2) of Boulahia and Belaloui
(`arXiv:2501.09105v1`), evaluates the exact generating polynomials and state distributions for
the three-component non-homogeneous Markov system on canonical `Matrix.rowStochastic ℝ≥0 (Fin 3)`
carriers, and formally documents the initial-distribution discrepancies in Section 3:

1. **Transition matrices (`ex1StepMatrix1`, `ex1StepMatrix2`, `ex1StepMatrix3`, `ex1TransSeq`)**:
   the three $3 \times 3$ row-stochastic transition matrices for components `c = 1, 2, 3` (`0, 1, 2`
   in 0-indexed Lean).
2. **Example 1 (increasing system `n = 3, k₁ = 2, k₂ = 3`)**:
   - `ex1_stdCountPgf_one`, `ex1_stdCountPgf_two`: exact univariate PGFs $\Psi_{3,1}(X)$ and
     $\Psi_{3,2}(X)$ under the standing initial condition $\Pr\{X_0 = 0\} = 1$ (`stdChainLaw`).
   - `ex1_stdSystemAboveProb_one`, `ex1_stdSystemAboveProb_two`, `ex1_stdSystemStateProb_two`,
     `ex1_stdSystemStateProb_one`, `ex1_stdSystemStateProb_zero`: exact system reliabilities
     $R^1(3) = 3459/4000$, $R^2(3) = 363/4000$, and state distribution
     $(r^0(3), r^1(3), r^2(3)) = (541/4000, 387/500, 363/4000)$.
   - `ex1_printed_psi1_false`, `ex1_init2_countPgf_one`: formal disproof of the paper's printed
     values under $\Pr\{X_0 = 0\} = 1$ and proof that the printed polynomial instead evaluates
     $\mu_0 = \delta_2$ ($\Pr\{X_0 = 2\} = 1$).
3. **Example 2 (decreasing system `n = 3, k₁ = 3, k₂ = 1`)**:
   - `ex2_stdJointCountPgf_eq`, `ex2_stdSystemStateProb_two`, `ex2_stdSystemStateProb_one`,
     `ex2_stdSystemStateProb_zero`: exact bivariate PGF $\Gamma(T_1, T_2)$ and state distribution
     $(r^0(3), r^1(3), r^2(3)) = (209/800, 11/100, 503/800)$ under $\Pr\{X_0 = 0\} = 1$.
   - `ex2_printed_gamma_const_false`, `ex2_init2_jointCountPgf_eq`: proof that the paper's
     printed $\Gamma(t_1, t_2)$ evaluates $\mu_0 = \delta_2$ ($\Pr\{X_0 = 2\} = 1$) and that its
     printed $r^2(3), r^1(3)$ sum over $k_2 = 2$ rather than the stated $k_2 = 1$.
4. **Non-vacuity (`nonvacuity_increasing_and_decreasing`)**: simultaneous satisfaction of all
   standing hypotheses for both increasing and decreasing regimes on `ex1TransSeq`.

## Main declarations

* `ex1StepMatrix1`, `ex1StepMatrix2`, `ex1StepMatrix3`, `ex1TransSeq`, `ex1TransSeq_nonhomogeneous`.
* `ex1_stdCountPgf_one`, `ex1_stdCountPgf_two`, `ex1_stdSystemAboveProb_one`,
  `ex1_stdSystemAboveProb_two`, `ex1_stdSystemStateProb_two`, `ex1_stdSystemStateProb_one`,
  `ex1_stdSystemStateProb_zero`, `ex1_printed_psi1_false`, `ex1_init2_countPgf_one`.
* `ex2_stdJointCountPgf_eq`, `ex2_stdSystemStateProb_two`, `ex2_stdSystemStateProb_one`,
  `ex2_stdSystemStateProb_zero`, `ex2_printed_gamma_const_false`, `ex2_init2_jointCountPgf_eq`.
* `nonvacuity_increasing_and_decreasing`.

## Source correspondence

* `arXiv:2501.09105v1`, Section 3, Example 1 and Example 2.
-/

@[expose] public section

namespace Papers.arxiv_2501_09105

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Matrix Polynomial

/-! ### 1. Transition Matrices for Examples 1 and 2 (Section 3) -/

/-- Transition matrix `P_1` for component `1` (`c = 0` in 0-indexed Lean) in Examples 1 & 2:
rows `(0.3, 0.4, 0.3)`, `(0.2, 0.5, 0.3)`, `(0.1, 0.3, 0.6)`. -/
noncomputable def ex1StepMatrix1 : Matrix.rowStochastic ℝ≥0 (Fin 3) :=
  ⟨(!![3 / 10, 4 / 10, 3 / 10;
       2 / 10, 5 / 10, 3 / 10;
       1 / 10, 3 / 10, 6 / 10] : Matrix (Fin 3) (Fin 3) ℝ≥0),
    ⟨fun _ _ ↦ zero_le, funext fun i ↦ by
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num⟩⟩

/-- Transition matrix `P_2` for component `2` (`c = 1` in 0-indexed Lean) in Examples 1 & 2:
rows `(0.2, 0.45, 0.35)`, `(0.25, 0.5, 0.25)`, `(0.1, 0.35, 0.55)`. -/
noncomputable def ex1StepMatrix2 : Matrix.rowStochastic ℝ≥0 (Fin 3) :=
  ⟨(!![20 / 100, 45 / 100, 35 / 100;
       25 / 100, 50 / 100, 25 / 100;
       10 / 100, 35 / 100, 55 / 100] : Matrix (Fin 3) (Fin 3) ℝ≥0),
    ⟨fun _ _ ↦ zero_le, funext fun i ↦ by
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num⟩⟩

/-- Transition matrix `P_3` for component `3` (`c = 2` in 0-indexed Lean) in Examples 1 & 2:
rows `(0.25, 0.5, 0.25)`, `(0.2, 0.55, 0.25)`, `(0.15, 0.3, 0.55)`. -/
noncomputable def ex1StepMatrix3 : Matrix.rowStochastic ℝ≥0 (Fin 3) :=
  ⟨(!![25 / 100, 50 / 100, 25 / 100;
       20 / 100, 55 / 100, 25 / 100;
       15 / 100, 30 / 100, 55 / 100] : Matrix (Fin 3) (Fin 3) ℝ≥0),
    ⟨fun _ _ ↦ zero_le, funext fun i ↦ by
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num⟩⟩

/-- Non-homogeneous transition matrix sequence `P : ℕ → Matrix.rowStochastic ℝ≥0 (Fin 3)`
for Examples 1 and 2 (`P 0 = P_1`, `P 1 = P_2`, `P c = P_3` for `c ≥ 2`). -/
noncomputable def ex1TransSeq : ℕ → Matrix.rowStochastic ℝ≥0 (Fin 3)
  | 0 => ex1StepMatrix1
  | 1 => ex1StepMatrix2
  | _ + 2 => ex1StepMatrix3

/-- The transition sequence `ex1TransSeq` is genuinely non-homogeneous (`P_1 ≠ P_2`). -/
theorem ex1TransSeq_nonhomogeneous : ex1TransSeq 0 ≠ ex1TransSeq 1 := by
  intro h
  have hentry : ((ex1TransSeq 0).val 0 0 : ℝ) = ((ex1TransSeq 1).val 0 0 : ℝ) := by
    rw [h]
  simp [ex1TransSeq, ex1StepMatrix1, ex1StepMatrix2] at hentry
  norm_num at hentry

private lemma ex1StepMatrix1_val (a b : Fin 3) :
    ((ex1StepMatrix1.val a b : ℝ≥0) : ℝ) =
      match a, b with
      | 0, 0 => 3 / 10 | 0, 1 => 4 / 10 | 0, 2 => 3 / 10
      | 1, 0 => 2 / 10 | 1, 1 => 5 / 10 | 1, 2 => 3 / 10
      | 2, 0 => 1 / 10 | 2, 1 => 3 / 10 | 2, 2 => 6 / 10 := by
  fin_cases a <;> fin_cases b <;> rfl

private lemma ex1StepMatrix2_val (a b : Fin 3) :
    ((ex1StepMatrix2.val a b : ℝ≥0) : ℝ) =
      match a, b with
      | 0, 0 => 20 / 100 | 0, 1 => 45 / 100 | 0, 2 => 35 / 100
      | 1, 0 => 25 / 100 | 1, 1 => 50 / 100 | 1, 2 => 25 / 100
      | 2, 0 => 10 / 100 | 2, 1 => 35 / 100 | 2, 2 => 55 / 100 := by
  fin_cases a <;> fin_cases b <;> rfl

private lemma ex1StepMatrix3_val (a b : Fin 3) :
    ((ex1StepMatrix3.val a b : ℝ≥0) : ℝ) =
      match a, b with
      | 0, 0 => 25 / 100 | 0, 1 => 50 / 100 | 0, 2 => 25 / 100
      | 1, 0 => 20 / 100 | 1, 1 => 55 / 100 | 1, 2 => 25 / 100
      | 2, 0 => 15 / 100 | 2, 1 => 30 / 100 | 2, 2 => 55 / 100 := by
  fin_cases a <;> fin_cases b <;> rfl

private lemma ex1TransSeq_zero : ex1TransSeq 0 = ex1StepMatrix1 := rfl
private lemma ex1TransSeq_one : ex1TransSeq 1 = ex1StepMatrix2 := rfl
private lemma ex1TransSeq_two : ex1TransSeq 2 = ex1StepMatrix3 := rfl

private lemma countPgf_three_eq {R : Type*} [CommRing R] (v : Fin 3 → R)
    (M₀ M₁ M₂ : Matrix (Fin 3) (Fin 3) R) :
    ((v ᵥ* (((1 * M₀) * M₁) * M₂)) ⬝ᵥ (fun _ ↦ 1)) =
      ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
        v a * M₀ a b * M₁ b c * M₂ c d := by
  simp only [dotProduct, Matrix.vecMul, Matrix.mul_apply, Matrix.one_mul, Fin.sum_univ_three]
  ring

/-! ### 2. Example 1: Increasing System `n = 3, k₁ = 2, k₂ = 3` -/

/-- **Example 1 (PGF `\Psi_{3,1}(X)` under `Pr{X₀ = 0} = 1`)**:
`\Psi_{3,1}(X) = 0.015 + 0.12025 X + 0.3955 X^2 + 0.46925 X^3`. -/
theorem ex1_stdCountPgf_one :
    stdCountPgf ex1TransSeq 3 1 =
      Polynomial.C (3 / 200) + Polynomial.C (481 / 4000) * Polynomial.X +
        Polynomial.C (791 / 2000) * Polynomial.X ^ 2 +
        Polynomial.C (1877 / 4000) * Polynomial.X ^ 3 := by
  have hC : ∀ r : ℝ, Polynomial.C r = r • (1 : Polynomial ℝ) := fun r ↦ by
    simp [Algebra.smul_def]
  rw [stdCountPgf_eq_matrix_prod, matProd_succ, matProd_succ, matProd_succ, matProd_zero,
    countPgf_three_eq]
  simp only [Fin.sum_univ_three, stdInitRowVec_zero, stdInitRowVec_one, stdInitRowVec_two,
    ex1TransSeq_zero, ex1TransSeq_one, ex1TransSeq_two, incStepMatrix_apply,
    ex1StepMatrix1_val, ex1StepMatrix2_val, ex1StepMatrix3_val, Fin.val_zero, Fin.val_one,
    Fin.val_two, levelIndicator_of_le (by omega : 1 ≤ 1),
    levelIndicator_of_le (by omega : 1 ≤ 2), levelIndicator_of_gt (by omega : 0 < 1),
    pow_zero, pow_one, mul_one, map_zero, zero_mul, add_zero]
  simp only [hC, smul_mul_assoc, mul_smul_comm, smul_smul, mul_one, one_mul]
  ring_nf
  ext n
  simp only [mul_two, Polynomial.coeff_add, Algebra.smul_def, Polynomial.algebraMap_eq,
    Polynomial.coeff_C_mul]
  ring

/-- **Example 1 (PGF `\Psi_{3,2}(X)` under `Pr{X₀ = 0} = 1`)**:
`\Psi_{3,2}(X) = 0.37125 + 0.31725 X + 0.22075 X^2 + 0.09075 X^3`. -/
theorem ex1_stdCountPgf_two :
    stdCountPgf ex1TransSeq 3 2 =
      Polynomial.C (297 / 800) + Polynomial.C (1269 / 4000) * Polynomial.X +
        Polynomial.C (883 / 4000) * Polynomial.X ^ 2 +
        Polynomial.C (363 / 4000) * Polynomial.X ^ 3 := by
  have hC : ∀ r : ℝ, Polynomial.C r = r • (1 : Polynomial ℝ) := fun r ↦ by
    simp [Algebra.smul_def]
  rw [stdCountPgf_eq_matrix_prod, matProd_succ, matProd_succ, matProd_succ, matProd_zero,
    countPgf_three_eq]
  simp only [Fin.sum_univ_three, stdInitRowVec_zero, stdInitRowVec_one, stdInitRowVec_two,
    ex1TransSeq_zero, ex1TransSeq_one, ex1TransSeq_two, incStepMatrix_apply,
    ex1StepMatrix1_val, ex1StepMatrix2_val, ex1StepMatrix3_val, Fin.val_zero, Fin.val_one,
    Fin.val_two, levelIndicator_of_le (by omega : 2 ≤ 2),
    levelIndicator_of_gt (by omega : 0 < 2), levelIndicator_of_gt (by omega : 1 < 2),
    pow_zero, pow_one, mul_one, map_zero, zero_mul, add_zero]
  simp only [hC, smul_mul_assoc, mul_smul_comm, smul_smul, mul_one, one_mul]
  ring_nf
  ext n
  simp only [Polynomial.coeff_mul_ofNat, Polynomial.coeff_add, Algebra.smul_def,
    Polynomial.algebraMap_eq, Polynomial.coeff_C_mul]
  ring

private lemma ex1_stdCountPgf_one_coeff (x : ℕ) (hx : x ≤ 3) :
    (stdChainLaw ex1TransSeq).real {ω | aboveStateCount ω 3 1 = x} =
      match x with
      | 0 => 3 / 200
      | 1 => 481 / 4000
      | 2 => 791 / 2000
      | 3 => 1877 / 4000
      | _ + 4 => 0 := by
  have hc := coeff_countPgf (Measure.dirac 0) ex1TransSeq 3 1 x
  simp only [hx, ↓reduceIte] at hc
  change (stdCountPgf ex1TransSeq 3 1).coeff x =
    (stdChainLaw ex1TransSeq).real {ω | aboveStateCount ω 3 1 = x} at hc
  rw [← hc, ex1_stdCountPgf_one]
  rcases x with _ | _ | _ | _ | x
  · simp [Polynomial.coeff_X_pow]
  · simp [Polynomial.coeff_X_pow]
  · simp [Polynomial.coeff_X_pow]
  · simp [Polynomial.coeff_X_pow]
  · omega

private lemma ex1_stdCountPgf_two_coeff (y : ℕ) (hy : y ≤ 3) :
    (stdChainLaw ex1TransSeq).real {ω | aboveStateCount ω 3 2 = y} =
      match y with
      | 0 => 297 / 800
      | 1 => 1269 / 4000
      | 2 => 883 / 4000
      | 3 => 363 / 4000
      | _ + 4 => 0 := by
  have hc := coeff_countPgf (Measure.dirac 0) ex1TransSeq 3 2 y
  simp only [hy, ↓reduceIte] at hc
  change (stdCountPgf ex1TransSeq 3 2).coeff y =
    (stdChainLaw ex1TransSeq).real {ω | aboveStateCount ω 3 2 = y} at hc
  rw [← hc, ex1_stdCountPgf_two]
  rcases y with _ | _ | _ | _ | y
  · simp [Polynomial.coeff_X_pow]
  · simp [Polynomial.coeff_X_pow]
  · simp [Polynomial.coeff_X_pow]
  · simp [Polynomial.coeff_X_pow]
  · omega

/-- **Example 1 (`R¹(3)` under `Pr{X₀ = 0} = 1`)**:
`R¹(3) = 791/2000 + 1877/4000 = 3459/4000` (`0.86475`). -/
theorem ex1_stdSystemAboveProb_one :
    systemAboveProb (Measure.dirac 0) ex1TransSeq 2 3 3 1 = 3459 / 4000 := by
  rw [systemAboveProb_one_eq_of_le (Measure.dirac 0) ex1TransSeq (by omega : 2 ≤ 3) 3]
  have h1 := ex1_stdCountPgf_one_coeff 2 (by omega)
  have h2 := ex1_stdCountPgf_one_coeff 3 (by omega)
  have hunion : {ω : ℕ → Fin 3 | 2 ≤ aboveStateCount ω 3 1} =
      {ω | aboveStateCount ω 3 1 = 2} ∪ {ω | aboveStateCount ω 3 1 = 3} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    have hle := aboveStateCount_le ω 3 1
    omega
  have hdisj : Disjoint {ω : ℕ → Fin 3 | aboveStateCount ω 3 1 = 2}
      {ω : ℕ → Fin 3 | aboveStateCount ω 3 1 = 3} :=
    Set.disjoint_left.mpr fun ω h2' h3' ↦ by
      simp only [Set.mem_ofPred_eq] at h2' h3'
      omega
  have hm3 : MeasurableSet {ω : ℕ → Fin 3 | aboveStateCount ω 3 1 = 3} := by
    have hm : Measurable (fun ω : ℕ → Fin 3 ↦ aboveStateCount ω 3 1) := by
      have hcomp : (fun ω : ℕ → Fin 3 ↦ aboveStateCount ω 3 1) =
          (fun v : Fin 4 → Fin 3 ↦ #(Finset.univ.filter fun c : Fin 3 ↦ 1 ≤ (v c.succ).1)) ∘
            (fun ω (i : Fin 4) ↦ ω i.1) := by
        funext ω
        simp only [Function.comp_apply, aboveStateCount_def]
        symm
        refine Finset.card_bij (fun (c : Fin 3) _ ↦ c.1)
          (fun c hc ↦ ?_) (fun c₁ _ c₂ _ h ↦ Fin.ext h) (fun c hc ↦ ?_)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
          simp only [Finset.mem_filter, Finset.mem_range]
          exact ⟨c.isLt, hc⟩
        · simp only [Finset.mem_filter, Finset.mem_range] at hc
          refine ⟨⟨c, hc.1⟩, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hc.2
      rw [hcomp]
      exact Measurable.of_discrete.comp (measurable_pi_iff.2 fun i ↦ measurable_pi_apply i.1)
    exact hm (measurableSet_singleton 3)
  change (stdChainLaw ex1TransSeq).real {ω | 2 ≤ aboveStateCount ω 3 1} = 3459 / 4000
  rw [hunion, MeasureTheory.measureReal_union hdisj hm3, h1, h2]
  norm_num

/-- **Example 1 (`R²(3)` and `r²(3)` under `Pr{X₀ = 0} = 1`)**:
`R²(3) = r²(3) = 363/4000` (`0.09075`). -/
theorem ex1_stdSystemAboveProb_two :
    systemAboveProb (Measure.dirac 0) ex1TransSeq 2 3 3 2 = 363 / 4000 := by
  rw [systemAboveProb_two_eq]
  have heq : {ω : ℕ → Fin 3 | 3 ≤ aboveStateCount ω 3 2} =
      {ω | aboveStateCount ω 3 2 = 3} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    have hle := aboveStateCount_le ω 3 2
    omega
  change (stdChainLaw ex1TransSeq).real {ω | 3 ≤ aboveStateCount ω 3 2} = 363 / 4000
  rw [heq, ex1_stdCountPgf_two_coeff 3 (by omega)]

/-- **Example 1 (`r²(3)` under `Pr{X₀ = 0} = 1`)**: `r²(3) = 363/4000`. -/
theorem ex1_stdSystemStateProb_two :
    systemStateProb (Measure.dirac 0) ex1TransSeq 2 3 3 2 = 363 / 4000 := by
  rw [systemStateProb_two_eq, ← systemAboveProb_two_eq]
  exact ex1_stdSystemAboveProb_two

/-- **Example 1 (`r¹(3)` under `Pr{X₀ = 0} = 1`)**:
`r¹(3) = R¹(3) - R²(3) = 3459/4000 - 363/4000 = 387/500` (`0.774`). -/
theorem ex1_stdSystemStateProb_one :
    systemStateProb (Measure.dirac 0) ex1TransSeq 2 3 3 1 = 387 / 500 := by
  rw [systemStateProb_one_eq_sub_of_le (Measure.dirac 0) ex1TransSeq (by omega : 2 ≤ 3) 3,
    ex1_stdSystemAboveProb_one, ex1_stdSystemAboveProb_two]
  norm_num

/-- **Example 1 (`r⁰(3)` under `Pr{X₀ = 0} = 1`)**:
`r⁰(3) = 1 - R¹(3) = 541/4000` (`0.13525`). -/
theorem ex1_stdSystemStateProb_zero :
    systemStateProb (Measure.dirac 0) ex1TransSeq 2 3 3 0 = 541 / 4000 := by
  have hsum := systemStateProb_zero_add_one_add_two (Measure.dirac 0) ex1TransSeq 2 3 3
  rw [ex1_stdSystemStateProb_one, ex1_stdSystemStateProb_two] at hsum
  linarith

/-- **Erratum 1 counterexample (Section 3, Example 1)**: under the paper's standing initial
condition `Pr{X₀ = 0} = 1`, `R¹(3) = 3459/4000 ≠ 233/250` (`0.86475 ≠ 0.93200`) and
`\Psi_{3,1}(0) = 3/200 ≠ 1/200` (`0.015 ≠ 0.0050`). -/
theorem ex1_printed_psi1_false :
    systemAboveProb (Measure.dirac 0) ex1TransSeq 2 3 3 1 ≠ 233 / 250 ∧
      Polynomial.eval 0 (stdCountPgf ex1TransSeq 3 1) ≠ 1 / 200 := by
  constructor
  · rw [ex1_stdSystemAboveProb_one]
    norm_num
  · rw [ex1_stdCountPgf_one]
    simp
    norm_num

/-- **Erratum 1 diagnosis (`\mu_0 = \delta_2`)**: when the initial state is `X₀ = 2`
(`\bm{\bar{1}} = (0, 0, 1)`), `\Psi_{3,1}(X)` equals the paper's printed polynomial
`0.0050 + 0.06300 X + 0.29975 X^2 + 0.63225 X^3`. -/
theorem ex1_init2_countPgf_one :
    countPgf (Measure.dirac 2) ex1TransSeq 3 1 =
      Polynomial.C (1 / 200) + Polynomial.C (63 / 1000) * Polynomial.X +
        Polynomial.C (1199 / 4000) * Polynomial.X ^ 2 +
        Polynomial.C (2529 / 4000) * Polynomial.X ^ 3 := by
  have hC : ∀ r : ℝ, Polynomial.C r = r • (1 : Polynomial ℝ) := fun r ↦ by
    simp [Algebra.smul_def]
  have hinit : ∀ i : Fin 3, initDistVec (Measure.dirac (2 : Fin 3)) i =
      match i with | 0 => 0 | 1 => 0 | 2 => 1 := by
    intro i
    fin_cases i <;> simp [initDistVec_apply]
  rw [countPgf_eq_matrix_prod, matProd_succ, matProd_succ, matProd_succ, matProd_zero,
    countPgf_three_eq]
  simp only [Fin.sum_univ_three, hinit, ex1TransSeq_zero, ex1TransSeq_one, ex1TransSeq_two,
    incStepMatrix_apply, ex1StepMatrix1_val, ex1StepMatrix2_val, ex1StepMatrix3_val,
    Fin.val_zero, Fin.val_one, Fin.val_two,
    levelIndicator_of_le (by omega : 1 ≤ 1), levelIndicator_of_le (by omega : 1 ≤ 2),
    levelIndicator_of_gt (by omega : 0 < 1), pow_zero, pow_one, mul_one, map_zero, zero_mul,
    zero_add, add_zero]
  simp only [hC, smul_mul_assoc, mul_smul_comm, smul_smul, mul_one, one_mul]
  ring_nf
  ext n
  simp only [mul_two, Polynomial.coeff_add, Algebra.smul_def, Polynomial.algebraMap_eq,
    Polynomial.coeff_C_mul]
  ring

/-! ### 3. Example 2: Decreasing System `n = 3, k₁ = 3, k₂ = 1` (Section 3) -/

/-- **Example 2 (joint bivariate PGF `\Gamma(T_1, T_2)` under `Pr{X₀ = 0} = 1`)**:
exact expansion of `stdJointCountPgf ex1TransSeq 3` in `MvPolynomial (Fin 2) ℝ`. -/
theorem ex2_stdJointCountPgf_eq :
    stdJointCountPgf ex1TransSeq 3 =
      MvPolynomial.C (3 / 200) +
        MvPolynomial.C (41 / 500) * MvPolynomial.X 0 +
        MvPolynomial.C (153 / 4000) * MvPolynomial.X 0 * MvPolynomial.X 1 +
        MvPolynomial.C (657 / 4000) * MvPolynomial.X 0 ^ 2 +
        MvPolynomial.C (113 / 800) * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 +
        MvPolynomial.C (9 / 100) * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 +
        MvPolynomial.C (11 / 100) * MvPolynomial.X 0 ^ 3 +
        MvPolynomial.C (551 / 4000) * MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 +
        MvPolynomial.C (523 / 4000) * MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 ^ 2 +
        MvPolynomial.C (363 / 4000) * MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 ^ 3 := by
  have hC : ∀ r : ℝ, MvPolynomial.C r = r • (1 : MvPolynomial (Fin 2) ℝ) := fun r ↦ by
    simp [Algebra.smul_def]
  rw [stdJointCountPgf_eq_matrix_prod, matProd_succ, matProd_succ, matProd_succ, matProd_zero,
    countPgf_three_eq]
  simp only [Fin.sum_univ_three, stdInitRowVec_zero, stdInitRowVec_one, stdInitRowVec_two,
    ex1TransSeq_zero, ex1TransSeq_one, ex1TransSeq_two, decStepMatrix_apply,
    ex1StepMatrix1_val, ex1StepMatrix2_val, ex1StepMatrix3_val, Fin.val_zero, Fin.val_one,
    Fin.val_two, levelIndicator_of_le (by omega : 1 ≤ 1),
    levelIndicator_of_le (by omega : 1 ≤ 2), levelIndicator_of_le (by omega : 2 ≤ 2),
    levelIndicator_of_gt (by omega : 0 < 1), levelIndicator_of_gt (by omega : 0 < 2),
    levelIndicator_of_gt (by omega : 1 < 2), pow_zero, pow_one, mul_one, map_zero, zero_mul,
    add_zero]
  simp only [hC, smul_mul_assoc, mul_smul_comm, smul_smul, mul_one, one_mul]
  ring_nf
  ext m
  simp only [mul_two, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_smul,
    smul_eq_mul]
  ring

private lemma ex2_joint_coeff_eval (x y : ℕ) :
    (MvPolynomial.C (3 / 200 : ℝ) +
      MvPolynomial.C (41 / 500) * MvPolynomial.X (0 : Fin 2) +
      MvPolynomial.C (153 / 4000) * MvPolynomial.X 0 * MvPolynomial.X 1 +
      MvPolynomial.C (657 / 4000) * MvPolynomial.X 0 ^ 2 +
      MvPolynomial.C (113 / 800) * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 +
      MvPolynomial.C (9 / 100) * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 +
      MvPolynomial.C (11 / 100) * MvPolynomial.X 0 ^ 3 +
      MvPolynomial.C (551 / 4000) * MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 +
      MvPolynomial.C (523 / 4000) * MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 ^ 2 +
      MvPolynomial.C (363 / 4000) * MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 ^ 3).coeff
        (Finsupp.single (0 : Fin 2) x + Finsupp.single (1 : Fin 2) y) =
      match x, y with
      | 0, 0 => 3 / 200
      | 1, 0 => 41 / 500
      | 1, 1 => 153 / 4000
      | 2, 0 => 657 / 4000
      | 2, 1 => 113 / 800
      | 2, 2 => 9 / 100
      | 3, 0 => 11 / 100
      | 3, 1 => 551 / 4000
      | 3, 2 => 523 / 4000
      | 3, 3 => 363 / 4000
      | _, _ => 0 := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hmon : ∀ (c : ℝ) (a b : ℕ),
      (MvPolynomial.C c * MvPolynomial.X (0 : Fin 2) ^ a * MvPolynomial.X 1 ^ b).coeff
        (Finsupp.single (0 : Fin 2) x + Finsupp.single (1 : Fin 2) y) =
        if a = x ∧ b = y then c else 0 := by
    intro c a b
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, mul_assoc,
      MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.C_mul_monomial, mul_one,
      MvPolynomial.coeff_monomial]
    split_ifs with heq hpair hpair
    · rfl
    · exfalso
      have h0 := DFunLike.congr_fun heq (0 : Fin 2)
      have h1 := DFunLike.congr_fun heq (1 : Fin 2)
      simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne h01,
        Finsupp.single_eq_of_ne h10, add_zero, zero_add] at h0 h1
      exact hpair ⟨h0, h1⟩
    · exfalso
      obtain ⟨rfl, rfl⟩ := hpair
      exact heq rfl
    · rfl
  have h00 : (MvPolynomial.C (3 / 200 : ℝ)).coeff
      (Finsupp.single (0 : Fin 2) x + Finsupp.single (1 : Fin 2) y) =
      if 0 = x ∧ 0 = y then 3 / 200 else 0 := by simpa using hmon (3 / 200) 0 0
  have h10' : (MvPolynomial.C (41 / 500 : ℝ) * MvPolynomial.X (0 : Fin 2)).coeff
      (Finsupp.single (0 : Fin 2) x + Finsupp.single (1 : Fin 2) y) =
      if 1 = x ∧ 0 = y then 41 / 500 else 0 := by simpa using hmon (41 / 500) 1 0
  have h11 : (MvPolynomial.C (153 / 4000 : ℝ) * MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1).coeff
      (Finsupp.single (0 : Fin 2) x + Finsupp.single (1 : Fin 2) y) =
      if 1 = x ∧ 1 = y then 153 / 4000 else 0 := by simpa using hmon (153 / 4000) 1 1
  have h20 : (MvPolynomial.C (657 / 4000 : ℝ) * MvPolynomial.X (0 : Fin 2) ^ 2).coeff
      (Finsupp.single (0 : Fin 2) x + Finsupp.single (1 : Fin 2) y) =
      if 2 = x ∧ 0 = y then 657 / 4000 else 0 := by simpa using hmon (657 / 4000) 2 0
  have h21 : (MvPolynomial.C (113 / 800 : ℝ) * MvPolynomial.X (0 : Fin 2) ^ 2 *
      MvPolynomial.X 1).coeff
      (Finsupp.single (0 : Fin 2) x + Finsupp.single (1 : Fin 2) y) =
      if 2 = x ∧ 1 = y then 113 / 800 else 0 := by simpa using hmon (113 / 800) 2 1
  have h22 := hmon (9 / 100) 2 2
  have h30 : (MvPolynomial.C (11 / 100 : ℝ) * MvPolynomial.X (0 : Fin 2) ^ 3).coeff
      (Finsupp.single (0 : Fin 2) x + Finsupp.single (1 : Fin 2) y) =
      if 3 = x ∧ 0 = y then 11 / 100 else 0 := by simpa using hmon (11 / 100) 3 0
  have h31 : (MvPolynomial.C (551 / 4000 : ℝ) * MvPolynomial.X (0 : Fin 2) ^ 3 *
      MvPolynomial.X 1).coeff
      (Finsupp.single (0 : Fin 2) x + Finsupp.single (1 : Fin 2) y) =
      if 3 = x ∧ 1 = y then 551 / 4000 else 0 := by simpa using hmon (551 / 4000) 3 1
  have h32 := hmon (523 / 4000) 3 2
  have h33 := hmon (363 / 4000) 3 3
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h00, h10', h11, h20, h21, h22, h30,
    h31, h32, h33]
  rcases x with _ | _ | _ | _ | x <;> rcases y with _ | _ | _ | _ | y <;> norm_num

private lemma ex2_std_joint_prob (x y : ℕ) (hx : x ≤ 3) (hy : y ≤ 3) :
    (stdChainLaw ex1TransSeq).real
      {ω | aboveStateCount ω 3 1 = x ∧ aboveStateCount ω 3 2 = y} =
      (match x, y with
      | 0, 0 => 3 / 200
      | 1, 0 => 41 / 500
      | 1, 1 => 153 / 4000
      | 2, 0 => 657 / 4000
      | 2, 1 => 113 / 800
      | 2, 2 => 9 / 100
      | 3, 0 => 11 / 100
      | 3, 1 => 551 / 4000
      | 3, 2 => 523 / 4000
      | 3, 3 => 363 / 4000
      | _, _ => 0 : ℝ) := by
  have hc := coeff_jointCountPgf (Measure.dirac 0) ex1TransSeq 3 x y
  simp only [hx, hy, and_self, ↓reduceIte] at hc
  change (stdJointCountPgf ex1TransSeq 3).coeff
    (Finsupp.single (0 : Fin 2) x + Finsupp.single (1 : Fin 2) y) =
    (stdChainLaw ex1TransSeq).real
      {ω | aboveStateCount ω 3 1 = x ∧ aboveStateCount ω 3 2 = y} at hc
  rw [← hc, ex2_stdJointCountPgf_eq, ex2_joint_coeff_eval]
  rcases x with _ | _ | _ | _ | x <;> rcases y with _ | _ | _ | _ | y <;> rfl

/-- **Example 2 (`r²(3)` under `Pr{X₀ = 0} = 1` for `k₁ = 3, k₂ = 1`)**:
`r²(3) = Pr{N_{3,2} ≥ 1} = 1 - Pr{N_{3,2} = 0} = 503/800` (`0.62875`). -/
theorem ex2_stdSystemStateProb_two :
    systemStateProb (Measure.dirac 0) ex1TransSeq 3 1 3 2 = 503 / 800 := by
  rw [systemStateProb_two_eq]
  have hcompl : (stdChainLaw ex1TransSeq).real {ω | 1 ≤ aboveStateCount ω 3 2} =
      1 - (stdChainLaw ex1TransSeq).real {ω | aboveStateCount ω 3 2 = 0} := by
    have huniv : {ω : ℕ → Fin 3 | aboveStateCount ω 3 2 = 0} ∪
        {ω : ℕ → Fin 3 | 1 ≤ aboveStateCount ω 3 2} = Set.univ := by
      ext ω
      simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      omega
    have hdisj : Disjoint {ω : ℕ → Fin 3 | aboveStateCount ω 3 2 = 0}
        {ω : ℕ → Fin 3 | 1 ≤ aboveStateCount ω 3 2} :=
      Set.disjoint_left.mpr fun ω h0 h1 ↦ by
        simp only [Set.mem_ofPred_eq] at h0 h1
        omega
    have hm1 : MeasurableSet {ω : ℕ → Fin 3 | 1 ≤ aboveStateCount ω 3 2} := by
      have hm : Measurable (fun ω : ℕ → Fin 3 ↦ aboveStateCount ω 3 2) := by
        have hcomp : (fun ω : ℕ → Fin 3 ↦ aboveStateCount ω 3 2) =
            (fun v : Fin 4 → Fin 3 ↦ #(Finset.univ.filter fun c : Fin 3 ↦ 2 ≤ (v c.succ).1)) ∘
              (fun ω (i : Fin 4) ↦ ω i.1) := by
          funext ω
          simp only [Function.comp_apply, aboveStateCount_def]
          symm
          refine Finset.card_bij (fun (c : Fin 3) _ ↦ c.1)
            (fun c hc ↦ ?_) (fun c₁ _ c₂ _ h ↦ Fin.ext h) (fun c hc ↦ ?_)
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
            simp only [Finset.mem_filter, Finset.mem_range]
            exact ⟨c.isLt, hc⟩
          · simp only [Finset.mem_filter, Finset.mem_range] at hc
            refine ⟨⟨c, hc.1⟩, ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact hc.2
        rw [hcomp]
        exact Measurable.of_discrete.comp (measurable_pi_iff.2 fun i ↦ measurable_pi_apply i.1)
      exact hm measurableSet_Ici
    have htot := MeasureTheory.measureReal_union (μ := stdChainLaw ex1TransSeq) hdisj hm1
    rw [huniv] at htot
    simp only [MeasureTheory.measureReal_def, MeasureTheory.measure_univ,
      ENNReal.toReal_one] at htot ⊢
    linarith
  have hzero : (stdChainLaw ex1TransSeq).real {ω | aboveStateCount ω 3 2 = 0} = 297 / 800 :=
    ex1_stdCountPgf_two_coeff 0 (by omega)
  change (stdChainLaw ex1TransSeq).real {ω | 1 ≤ aboveStateCount ω 3 2} = 503 / 800
  rw [hcompl, hzero]
  norm_num

/-- **Example 2 (`r¹(3)` under `Pr{X₀ = 0} = 1` for `k₁ = 3, k₂ = 1`)**:
`r¹(3) = Pr{N_{3,1} ≥ 3, N_{3,2} < 1} = Pr{N_{3,1} = 3, N_{3,2} = 0} = 11/100` (`0.11`). -/
theorem ex2_stdSystemStateProb_one :
    systemStateProb (Measure.dirac 0) ex1TransSeq 3 1 3 1 = 11 / 100 := by
  rw [systemStateProb_one_eq]
  have heq : {ω : ℕ → Fin 3 | 3 ≤ aboveStateCount ω 3 1 ∧ aboveStateCount ω 3 2 < 1} =
      {ω | aboveStateCount ω 3 1 = 3 ∧ aboveStateCount ω 3 2 = 0} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    have hle := aboveStateCount_le ω 3 1
    omega
  change (stdChainLaw ex1TransSeq).real
    {ω | 3 ≤ aboveStateCount ω 3 1 ∧ aboveStateCount ω 3 2 < 1} = 11 / 100
  rw [heq, ex2_std_joint_prob 3 0 (by omega) (by omega)]
  rfl

/-- **Example 2 (`r⁰(3)` under `Pr{X₀ = 0} = 1` for `k₁ = 3, k₂ = 1`)**:
`r⁰(3) = 1 - (r¹(3) + r²(3)) = 209/800` (`0.26125`). -/
theorem ex2_stdSystemStateProb_zero :
    systemStateProb (Measure.dirac 0) ex1TransSeq 3 1 3 0 = 209 / 800 := by
  have hsum := systemStateProb_zero_add_one_add_two (Measure.dirac 0) ex1TransSeq 3 1 3
  rw [ex2_stdSystemStateProb_one, ex2_stdSystemStateProb_two] at hsum
  linarith

/-- **Erratum 2 counterexample (Section 3, Example 2)**: under the standing initial condition
`Pr{X₀ = 0} = 1`, `\Gamma(0, 0) = 3/200 ≠ 1/200` (`0.015 ≠ 0.0050`), and for `(k₁, k₂) = (3, 1)`,
`r²(3) = 503/800 ≠ 45795/100000` (`0.62875 ≠ 0.45795`) and `r¹(3) = 11/100 ≠ 258/1000`
(`0.11 ≠ 0.258`). -/
theorem ex2_printed_gamma_const_false :
    (stdJointCountPgf ex1TransSeq 3).coeff 0 ≠ 1 / 200 ∧
      systemStateProb (Measure.dirac 0) ex1TransSeq 3 1 3 2 ≠ 45795 / 100000 ∧
      systemStateProb (Measure.dirac 0) ex1TransSeq 3 1 3 1 ≠ 258 / 1000 := by
  refine ⟨?_, ?_, ?_⟩
  · have hc := ex2_joint_coeff_eval 0 0
    simp only [Finsupp.single_zero, add_zero] at hc
    rw [ex2_stdJointCountPgf_eq, hc]
    norm_num
  · rw [ex2_stdSystemStateProb_two]
    norm_num
  · rw [ex2_stdSystemStateProb_one]
    norm_num

/-- **Erratum 2 diagnosis (`\mu_0 = \delta_2`)**: when the initial state is `X₀ = 2`
(`\bm{\bar{1}} = (0, 0, 1)`), `jointCountPgf (Measure.dirac 2) ex1TransSeq 3` matches the
paper's printed bivariate polynomial `\Gamma(t_1, t_2)` verbatim. -/
theorem ex2_init2_jointCountPgf_eq :
    jointCountPgf (Measure.dirac 2) ex1TransSeq 3 =
      MvPolynomial.C (1 / 200) +
        MvPolynomial.C (363 / 2000) * MvPolynomial.X 1 ^ 3 * MvPolynomial.X 0 ^ 3 +
        MvPolynomial.C (771 / 4000) * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 0 ^ 3 +
        MvPolynomial.C (351 / 2000) * MvPolynomial.X 1 * MvPolynomial.X 0 ^ 3 +
        MvPolynomial.C (33 / 400) * MvPolynomial.X 0 ^ 3 +
        MvPolynomial.C (67 / 800) * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 +
        MvPolynomial.C (99 / 800) * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 +
        MvPolynomial.C (369 / 4000) * MvPolynomial.X 0 ^ 2 +
        MvPolynomial.C (151 / 4000) * MvPolynomial.X 0 +
        MvPolynomial.C (101 / 4000) * MvPolynomial.X 0 * MvPolynomial.X 1 := by
  have hC : ∀ r : ℝ, MvPolynomial.C r = r • (1 : MvPolynomial (Fin 2) ℝ) := fun r ↦ by
    simp [Algebra.smul_def]
  have hinit : ∀ i : Fin 3, initDistVec (Measure.dirac (2 : Fin 3)) i =
      match i with | 0 => 0 | 1 => 0 | 2 => 1 := by
    intro i
    fin_cases i <;> simp [initDistVec_apply]
  rw [jointCountPgf_eq_matrix_prod, matProd_succ, matProd_succ, matProd_succ, matProd_zero,
    countPgf_three_eq]
  simp only [Fin.sum_univ_three, hinit, ex1TransSeq_zero, ex1TransSeq_one, ex1TransSeq_two,
    decStepMatrix_apply, ex1StepMatrix1_val, ex1StepMatrix2_val, ex1StepMatrix3_val,
    Fin.val_zero, Fin.val_one, Fin.val_two,
    levelIndicator_of_le (by omega : 1 ≤ 1), levelIndicator_of_le (by omega : 1 ≤ 2),
    levelIndicator_of_le (by omega : 2 ≤ 2), levelIndicator_of_gt (by omega : 0 < 1),
    levelIndicator_of_gt (by omega : 0 < 2), levelIndicator_of_gt (by omega : 1 < 2),
    pow_zero, pow_one, mul_one, map_zero, zero_mul, zero_add, add_zero]
  simp only [hC, smul_mul_assoc, mul_smul_comm, smul_smul, mul_one, one_mul]
  ring_nf
  ext m
  simp only [mul_two, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_smul,
    smul_eq_mul]
  ring

/-! ### 4. Joint Non-Vacuity Witness -/

/-- **Non-vacuity**: on the genuine non-homogeneous Markov chain `ex1TransSeq` (`P_1 ≠ P_2`),
both the increasing (`k₁ = 2 ≤ k₂ = 3`) and decreasing (`k₁ = 3 ≥ k₂ = 1`) hypotheses hold
jointly with strictly positive state probabilities `r⁰(3), r¹(3), r²(3) > 0` summing to `1`. -/
theorem nonvacuity_increasing_and_decreasing :
    ex1TransSeq 0 ≠ ex1TransSeq 1 ∧
      (∀ j : Fin 3, 0 < systemStateProb (Measure.dirac 0) ex1TransSeq 2 3 3 j) ∧
      (∀ j : Fin 3, 0 < systemStateProb (Measure.dirac 0) ex1TransSeq 3 1 3 j) := by
  refine ⟨ex1TransSeq_nonhomogeneous, fun j ↦ ?_, fun j ↦ ?_⟩
  · fin_cases j
    · change 0 < systemStateProb (Measure.dirac 0) ex1TransSeq 2 3 3 0
      rw [ex1_stdSystemStateProb_zero]; norm_num
    · change 0 < systemStateProb (Measure.dirac 0) ex1TransSeq 2 3 3 1
      rw [ex1_stdSystemStateProb_one]; norm_num
    · change 0 < systemStateProb (Measure.dirac 0) ex1TransSeq 2 3 3 2
      rw [ex1_stdSystemStateProb_two]; norm_num
  · fin_cases j
    · change 0 < systemStateProb (Measure.dirac 0) ex1TransSeq 3 1 3 0
      rw [ex2_stdSystemStateProb_zero]; norm_num
    · change 0 < systemStateProb (Measure.dirac 0) ex1TransSeq 3 1 3 1
      rw [ex2_stdSystemStateProb_one]; norm_num
    · change 0 < systemStateProb (Measure.dirac 0) ex1TransSeq 3 1 3 2
      rw [ex2_stdSystemStateProb_two]; norm_num

end Papers.arxiv_2501_09105
