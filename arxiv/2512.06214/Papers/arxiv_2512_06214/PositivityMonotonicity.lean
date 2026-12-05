module

/- Source paper attribution (adapted work):
   Title: A Front Fixing Crank-Nicolson Finite Deference for the American Put Options Model
   Creators: Z. I. Ali, M. A. Abebe
   Source: arXiv:2512.06214 (2025-12-05), https://arxiv.org/abs/2512.06214
   Copyright: Copyright © 2025 Z. I. Ali, M. A. Abebe
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
            https://creativecommons.org/licenses/by/4.0/
            (https://creativecommons.org/licenses/by/4.0/legalcode)
   Warranty disclaimer: Adapted and provided without warranties (CC BY 4.0 Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: The original authors do not endorse this adapted work. -/

public import PaperLib.LinearAlgebra.Matrix.MMatrixInverse
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2512_06214.Consistency
public import Papers.arxiv_2512_06214.CrankNicolsonScheme

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Positivity, Monotonicity, and $M$-Matrix Structure (Section 3)

Formalization of Section 3 of Z. I. Ali and M. A. Abebe
(`arXiv:2512.06214`, `cranck_Minyahil_30_07_2023_Final.tex`, lines 553–570):
1. **Lemma 3.1**: `coeffB_neg`, `lemma1_step_ineqs_inconsistent`,
   `lemma1_benchmark_counterexample`, `lemma1_equalDrift_decreasingXf_counterexample`,
   `coeffA_nonneg_and_coeffC_nonneg_iff`.
2. **$M$-matrix structure**: `implicitStepMatrix_lMatrix_props`, `implicitStepMatrix_isZMatrix`,
   `implicitStepMatrix_isStrictlyRowDiagDominant`, `implicitStepMatrix_isNonsingularMMatrix`,
   `implicitStepMatrix_inv_nonneg`, `lMatrix_nonneg_of_mulVec_nonneg`,
   `lMatrix_eq_zero_of_mulVec_eq_zero`.
3. **Theorem 3.2 (decoupled $M$-matrix properties and coupled `n = 0` disproofs)**:
   `printedScheme13b_positivity_counterexample`, `correctedCN_nonneg`,
   `correctedCN_pos_interior`, `correctedCN_antitone_space`, `correctedCN_witness`,
   `coupledBdry_n0_no_pos_solution`, `ghostElimination_n0_no_pos_solution`,
   `printedAx1_n0_no_pos_solution`, and `theorem32_coupled_n0_disproof_witness`.

## Formalization Notes
See `Papers/arxiv_2512_06214/README.md` (`## Formalization Notes`) for sign and time-index
discrepancies in printed Lemma 3.1 and Theorem 3.2 (`\eqref{13b}`), and for the concrete `n = 0`
coupled boundary non-existence refutations (`coupledBdry_n0_no_pos_solution`,
`ghostElimination_n0_no_pos_solution`, `printedAx1_n0_no_pos_solution`) at small `Δy`.
-/

public section

namespace Papers.arxiv_2512_06214

noncomputable section

/-! ### 1. Disproofs and Sharp Repair of Lemma 3.1 -/

/-- The diagonal coefficient `coeffB p α Δy Δτ` is strictly negative for valid parameters. -/
theorem coeffB_neg (p : BlackScholesParams) {α Δy Δτ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hΔy : 0 < Δy) (hΔτ : 0 < Δτ) : coeffB p α Δy Δτ < 0 := by
  rw [coeffB_def]
  have hw := schemeWeight_pos hα0 hα1 hΔτ
  have hpos := add_pos_of_pos_of_nonneg (div_pos (sq_pos_of_pos p.hσ) (sq_pos_of_pos hΔy)) p.hr
  nlinarith

/-- Whenever `p.r ≠ p.σ ^ 2 / 2` and `0 < Δy < |p.r - p.σ ^ 2 / 2|`, the two step-size
inequalities in printed Lemma 3.1 (lines 558–559) are mutually contradictory. -/
theorem lemma1_step_ineqs_inconsistent (p : BlackScholesParams)
    (hr_ne : p.r ≠ p.σ ^ 2 / 2) {Δy : ℝ} (hΔy0 : 0 < Δy) (hΔy_lt : Δy < |p.r - p.σ ^ 2 / 2|) :
    ¬ ∃ Δτ : ℝ, 0 < Δτ ∧
      Δy ≤ p.σ ^ 2 * Δτ / |p.r - p.σ ^ 2 / 2| ∧
      Δτ ≤ Δy ^ 2 / (p.r * Δy ^ 2 + p.σ ^ 2) := by
  rintro ⟨Δτ, _, h1, h2⟩
  have hdiff_pos : 0 < |p.r - p.σ ^ 2 / 2| := abs_pos.mpr (sub_ne_zero.mpr hr_ne)
  have hden_ge : p.σ ^ 2 ≤ p.r * Δy ^ 2 + p.σ ^ 2 := by nlinarith [mul_nonneg p.hr (sq_nonneg Δy)]
  have hτ_le := h2.trans (div_le_div_of_nonneg_left (sq_nonneg Δy) (sq_pos_of_pos p.hσ) hden_ge)
  have hmul : p.σ ^ 2 * Δτ ≤ Δy ^ 2 :=
    (mul_le_mul_of_nonneg_left hτ_le (sq_nonneg p.σ)).trans_eq (by field_simp [p.hσ.ne'])
  have hcontr : |p.r - p.σ ^ 2 / 2| ≤ Δy := by
    nlinarith [((le_div_iff₀ hdiff_pos).mp h1).trans hmul, sq_nonneg Δy]
  linarith

/-- Counterexample on `paperBenchmarkParams` (`r = 0.1`, `σ = 0.2`) and `Δy = 1 / 20`. -/
theorem lemma1_benchmark_counterexample :
    coeffB paperBenchmarkParams (1 / 2) (1 / 20) (1 / 100) < 0 ∧
      ¬ ∃ Δτ : ℝ, 0 < Δτ ∧
        (1 / 20 : ℝ) ≤ paperBenchmarkParams.σ ^ 2 * Δτ /
          |paperBenchmarkParams.r - paperBenchmarkParams.σ ^ 2 / 2| ∧
        Δτ ≤ (1 / 20 : ℝ) ^ 2 /
          (paperBenchmarkParams.r * (1 / 20 : ℝ) ^ 2 + paperBenchmarkParams.σ ^ 2) := by
  refine ⟨coeffB_neg paperBenchmarkParams (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    lemma1_step_ineqs_inconsistent paperBenchmarkParams ?_ (by norm_num) ?_⟩ <;>
    · simp only [paperBenchmarkParams_r, paperBenchmarkParams_σ]; norm_num

/-- Counterexample on `equalDriftParams` (`r = σ ^ 2 / 2`) showing that even when `\eqref{post}`
holds, a sharp decrease `xfNext < xfPrev` forces `coeffA < 0`. -/
theorem lemma1_equalDrift_decreasingXf_counterexample :
    let α : ℝ := 1 / 2; let dy : ℝ := 1 / 10; let dt : ℝ := 1 / 10
    let xfPrev : ℝ := 1; let xfNext : ℝ := 1 / 2
    equalDriftParams.r = equalDriftParams.σ ^ 2 / 2 ∧
      dt ≤ dy ^ 2 / (equalDriftParams.r * dy ^ 2 + equalDriftParams.σ ^ 2) ∧
      0 < xfNext ∧ xfNext < xfPrev ∧
      coeffA equalDriftParams α dy dt xfPrev xfNext < 0 := by
  intro α dy dt xfPrev xfNext
  refine ⟨by simp [equalDriftParams_r, equalDriftParams_σ]; norm_num,
    by dsimp only [dt, dy]; simp only [equalDriftParams_r, equalDriftParams_σ]; norm_num,
    by norm_num [xfNext], by norm_num [xfNext, xfPrev], ?_⟩
  rw [coeffA_def]
  refine mul_neg_of_pos_of_neg
    (schemeWeight_pos (by norm_num [α]) (by norm_num [α]) (by norm_num [dt])) ?_
  dsimp only [dy, dt, xfPrev, xfNext]; simp only [equalDriftParams_r, equalDriftParams_σ]; norm_num

/-- **Sharp off-diagonal non-negativity criterion (repaired Lemma 3.1)**: for `α ∈ (0, 1)`,
`Δy > 0`, `Δτ > 0`, and `xfPrev > 0`, both `coeffA` and `coeffC` are non-negative iff
`Δy * |p.r - p.σ ^ 2 / 2 + (xfNext - xfPrev) / (Δτ * xfPrev)| ≤ p.σ ^ 2`. -/
theorem coeffA_nonneg_and_coeffC_nonneg_iff (p : BlackScholesParams) {α Δy Δτ xfPrev xfNext : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hΔy : 0 < Δy) (hΔτ : 0 < Δτ) (hxf : 0 < xfPrev) :
    0 ≤ coeffA p α Δy Δτ xfPrev xfNext ∧ 0 ≤ coeffC p α Δy Δτ xfPrev xfNext ↔
      Δy * |p.r - p.σ ^ 2 / 2 + (xfNext - xfPrev) / (Δτ * xfPrev)| ≤ p.σ ^ 2 := by
  set d := p.r - p.σ ^ 2 / 2 + (xfNext - xfPrev) / (Δτ * xfPrev)
  have hA_eq : coeffA p α Δy Δτ xfPrev xfNext =
      (schemeWeight α Δτ / (4 * Δy ^ 2)) * (p.σ ^ 2 + Δy * d) := by
    rw [coeffA_def]; dsimp only [d]; field_simp [hΔy.ne', hΔτ.ne', hxf.ne']; ring
  have hC_eq : coeffC p α Δy Δτ xfPrev xfNext =
      (schemeWeight α Δτ / (4 * Δy ^ 2)) * (p.σ ^ 2 - Δy * d) := by
    rw [coeffC_def]; dsimp only [d]; field_simp [hΔy.ne', hΔτ.ne', hxf.ne']; ring
  have hfac : 0 < schemeWeight α Δτ / (4 * Δy ^ 2) :=
    div_pos (schemeWeight_pos hα0 hα1 hΔτ) (mul_pos (by norm_num) (sq_pos_of_pos hΔy))
  rw [hA_eq, hC_eq, mul_nonneg_iff_of_pos_left hfac, mul_nonneg_iff_of_pos_left hfac]
  constructor
  · rintro ⟨hA, hC⟩
    simpa [abs_mul, abs_of_pos hΔy] using (abs_le.mpr ⟨by linarith, by linarith⟩ : |Δy * d| ≤ _)
  · intro h
    obtain ⟨hl, hr⟩ := abs_le.mp (by simpa [abs_mul, abs_of_pos hΔy] using h : |Δy * d| ≤ p.σ ^ 2)
    exact ⟨by linarith, by linarith⟩

/-! ### 2. Strictly Diagonally Dominant $M$-Matrix Structure and Inverse Positivity -/

private lemma lMatrix_sdd_and_diag_pos {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ)
    (hoff : ∀ i j : Fin K, i ≠ j → A i j ≤ 0) (hrow : ∀ i : Fin K, 0 < ∑ j : Fin K, A i j) :
    A.IsStrictlyRowDiagDominant ∧ ∀ i : Fin K, 0 < A i i := by
  have hdiag : ∀ i : Fin K, 0 < A i i := fun i ↦ by
    have hsplit := Finset.add_sum_erase Finset.univ (fun j ↦ A i j) (Finset.mem_univ i)
    have hoff_sum : ∑ j ∈ Finset.univ.erase i, A i j ≤ 0 :=
      Finset.sum_nonpos fun j hj ↦ hoff i j (Finset.mem_erase.mp hj).1.symm
    linarith [hrow i]
  refine ⟨Matrix.isStrictlyRowDiagDominant_iff.mpr fun i ↦ ?_, hdiag⟩
  have hsplit := Finset.add_sum_erase Finset.univ (fun j ↦ A i j) (Finset.mem_univ i)
  have hoff_abs : A.offDiagRowSum i = -∑ j ∈ Finset.univ.erase i, A i j := by
    rw [Matrix.offDiagRowSum_def, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j hj ↦ by
      rw [Real.norm_eq_abs, abs_of_nonpos (hoff i j (Finset.mem_erase.mp hj).1.symm)]
  rw [hoff_abs, Real.norm_eq_abs, abs_of_pos (hdiag i)]; linarith [hrow i]

private lemma lMatrix_isNonsingularMMatrix {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ)
    (hoff : ∀ i j : Fin K, i ≠ j → A i j ≤ 0) (hrow : ∀ i : Fin K, 0 < ∑ j : Fin K, A i j) :
    A.IsNonsingularMMatrix :=
  let ⟨hdom, hdiag⟩ := lMatrix_sdd_and_diag_pos A hoff hrow
  Matrix.isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr
    ⟨Matrix.isZMatrix_iff.mpr hoff,
      Matrix.isPMatrix_of_isStrictlyRowDiagDominant_of_diag_pos hdom hdiag⟩

/-- **Inverse-positivity of strictly diagonally dominant $L$-matrices**: if
`A : Matrix (Fin K) (Fin K) ℝ` has non-positive off-diagonal entries and strictly positive row
sums, then `0 ≤ Matrix.mulVec A x` implies `0 ≤ x`. -/
theorem lMatrix_nonneg_of_mulVec_nonneg {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ)
    (hoff : ∀ i j : Fin K, i ≠ j → A i j ≤ 0) (hrow : ∀ i : Fin K, 0 < ∑ j : Fin K, A i j)
    {x : Fin K → ℝ} (hx : ∀ i : Fin K, 0 ≤ (Matrix.mulVec A x) i) : ∀ i : Fin K, 0 ≤ x i :=
  (lMatrix_isNonsingularMMatrix A hoff hrow).vec_nonneg_of_mulVec_nonneg hx

/-- Injectivity (nonsingularity) of strictly diagonally dominant $L$-matrices. -/
theorem lMatrix_eq_zero_of_mulVec_eq_zero {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ)
    (hoff : ∀ i j : Fin K, i ≠ j → A i j ≤ 0) (hrow : ∀ i : Fin K, 0 < ∑ j : Fin K, A i j)
    {x : Fin K → ℝ} (hx : Matrix.mulVec A x = 0) : x = 0 :=
  (lMatrix_isNonsingularMMatrix A hoff hrow).isPMatrix.mulVec_injective
    (hx.trans (Matrix.mulVec_zero A).symm)

/-- Implicit tridiagonal matrix `q I - W_n` at step `n` for the $t_{n+1}$-shifted scheme. -/
def implicitStepMatrix (p : BlackScholesParams) (α Δy Δτ xfPrev xfNext : ℝ) (K : ℕ) :
    Matrix (Fin K) (Fin K) ℝ :=
  let q := Real.exp (-(α / (1 - α)) * Δτ)
  tridiagMatrix K (-coeffC p α Δy Δτ xfPrev xfNext) (q - coeffB p α Δy Δτ)
    (-coeffA p α Δy Δτ xfPrev xfNext)

lemma implicitStepMatrix_def (p : BlackScholesParams) (α Δy Δτ xfPrev xfNext : ℝ) (K : ℕ) :
    implicitStepMatrix p α Δy Δτ xfPrev xfNext K =
      let q := Real.exp (-(α / (1 - α)) * Δτ)
      tridiagMatrix K (-coeffC p α Δy Δτ xfPrev xfNext) (q - coeffB p α Δy Δτ)
        (-coeffA p α Δy Δτ xfPrev xfNext) := by rw [implicitStepMatrix]

@[simp]
lemma implicitStepMatrix_apply (p : BlackScholesParams) (α Δy Δτ xfPrev xfNext : ℝ)
    {K : ℕ} (i j : Fin K) :
    implicitStepMatrix p α Δy Δτ xfPrev xfNext K i j =
      if i.1 = j.1 then Real.exp (-(α / (1 - α)) * Δτ) - coeffB p α Δy Δτ
      else if i.1 + 1 = j.1 then -coeffA p α Δy Δτ xfPrev xfNext
      else if j.1 + 1 = i.1 then -coeffC p α Δy Δτ xfPrev xfNext else 0 := by
  rw [implicitStepMatrix_def, tridiagMatrix_apply]

/-- Under the sharp off-diagonal condition, `implicitStepMatrix` is an $L$-matrix with strictly
positive row sums (`≥ q`). -/
theorem implicitStepMatrix_lMatrix_props (p : BlackScholesParams) {α Δy Δτ xfPrev xfNext : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hΔy : 0 < Δy) (hΔτ : 0 < Δτ) (hxf : 0 < xfPrev)
    (hstep : Δy * |p.r - p.σ ^ 2 / 2 + (xfNext - xfPrev) / (Δτ * xfPrev)| ≤ p.σ ^ 2) (K : ℕ) :
    let M := implicitStepMatrix p α Δy Δτ xfPrev xfNext K
    (∀ i j : Fin K, i ≠ j → M i j ≤ 0) ∧ (∀ i : Fin K, 0 < ∑ j : Fin K, M i j) := by
  obtain ⟨hA, hC⟩ := (coeffA_nonneg_and_coeffC_nonneg_iff p hα0 hα1 hΔy hΔτ hxf).mpr hstep
  set q := Real.exp (-(α / (1 - α)) * Δτ); have hq_pos : 0 < q := Real.exp_pos _
  set A := coeffA p α Δy Δτ xfPrev xfNext; set B := coeffB p α Δy Δτ
  set C := coeffC p α Δy Δτ xfPrev xfNext
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
    simp only [implicitStepMatrix_apply]; split_ifs
    · exact absurd ‹_› hne
    · exact neg_nonpos.mpr hA
    · exact neg_nonpos.mpr hC
    · exact le_rfl
  · have h_split : ∀ j : Fin K, implicitStepMatrix p α Δy Δτ xfPrev xfNext K i j =
        (if j = i then q - B else 0) + (if j.1 = i.1 + 1 then -A else 0) +
          (if j.1 + 1 = i.1 then -C else 0) := fun j ↦ by
      by_cases hji : j = i
      · subst hji; simp [q, B]
      · have hne : i.1 ≠ j.1 := fun h ↦ hji (Fin.ext h.symm)
        simp only [implicitStepMatrix_apply, hne, ite_false,
          hji]; split_ifs <;> first | omega | ring
    simp_rw [h_split, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have s2 : (∑ j : Fin K, if j.1 = i.1 + 1 then -A else 0) = if i.1 + 1 < K then -A else 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ if k = i.1 + 1 then -A else 0), Finset.sum_ite_eq']
      simp [Finset.mem_range]
    have s3 : (∑ j : Fin K, if j.1 + 1 = i.1 then -C else 0) = if 0 < i.1 then -C else 0 := by
      simp_rw [show ∀ j : Fin K, (if j.1 + 1 = i.1 then -C else 0) =
        if 0 < i.1 then (if j.1 = i.1 - 1 then -C else 0) else 0 from fun j ↦ by
        split_ifs <;> first | rfl | omega]
      by_cases hi0 : 0 < i.1
      · simp only [hi0, ite_true]
        rw [Fin.sum_univ_eq_sum_range (fun k ↦ if k = i.1 - 1 then -C else 0), Finset.sum_ite_eq']
        simp [Finset.mem_range, show i.1 - 1 < K by have := i.2; omega]
      · simp [hi0]
    rw [s2, s3]
    have hABC := coeffA_add_coeffC_add_coeffB p α Δy Δτ xfPrev xfNext
    have hA_le : -A ≤ (if i.1 + 1 < K then -A else 0) := by split_ifs <;> linarith
    have hC_le : -C ≤ (if 0 < i.1 then -C else 0) := by split_ifs <;> linarith
    have hwr : 0 ≤ (schemeWeight α Δτ / 2) * p.r :=
      mul_nonneg (div_nonneg (schemeWeight_pos hα0 hα1 hΔτ).le (by norm_num)) p.hr
    dsimp only [A, B, C] at *; linarith

/-- Under the sharp off-diagonal condition, `implicitStepMatrix` is a `Matrix.IsZMatrix`. -/
theorem implicitStepMatrix_isZMatrix (p : BlackScholesParams) {α Δy Δτ xfPrev xfNext : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hΔy : 0 < Δy) (hΔτ : 0 < Δτ) (hxf : 0 < xfPrev)
    (hstep : Δy * |p.r - p.σ ^ 2 / 2 + (xfNext - xfPrev) / (Δτ * xfPrev)| ≤ p.σ ^ 2) (K : ℕ) :
    (implicitStepMatrix p α Δy Δτ xfPrev xfNext K).IsZMatrix :=
  Matrix.isZMatrix_iff.mpr (implicitStepMatrix_lMatrix_props p hα0 hα1 hΔy hΔτ hxf hstep K).1

/-- Under the sharp off-diagonal condition, `implicitStepMatrix` is strictly row diagonally
dominant (`Matrix.IsStrictlyRowDiagDominant`). -/
theorem implicitStepMatrix_isStrictlyRowDiagDominant (p : BlackScholesParams)
    {α Δy Δτ xfPrev xfNext : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hΔy : 0 < Δy) (hΔτ : 0 < Δτ)
    (hxf : 0 < xfPrev)
    (hstep : Δy * |p.r - p.σ ^ 2 / 2 + (xfNext - xfPrev) / (Δτ * xfPrev)| ≤ p.σ ^ 2) (K : ℕ) :
    (implicitStepMatrix p α Δy Δτ xfPrev xfNext K).IsStrictlyRowDiagDominant :=
  let h := implicitStepMatrix_lMatrix_props p hα0 hα1 hΔy hΔτ hxf hstep K
  (lMatrix_sdd_and_diag_pos _ h.1 h.2).1

/-- Under the sharp off-diagonal condition, `implicitStepMatrix` is a nonsingular $M$-matrix. -/
theorem implicitStepMatrix_isNonsingularMMatrix (p : BlackScholesParams)
    {α Δy Δτ xfPrev xfNext : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hΔy : 0 < Δy) (hΔτ : 0 < Δτ)
    (hxf : 0 < xfPrev)
    (hstep : Δy * |p.r - p.σ ^ 2 / 2 + (xfNext - xfPrev) / (Δτ * xfPrev)| ≤ p.σ ^ 2) (K : ℕ) :
    (implicitStepMatrix p α Δy Δτ xfPrev xfNext K).IsNonsingularMMatrix :=
  let h := implicitStepMatrix_lMatrix_props p hα0 hα1 hΔy hΔτ hxf hstep K
  lMatrix_isNonsingularMMatrix _ h.1 h.2

/-- Under the sharp off-diagonal condition, `(implicitStepMatrix ...)⁻¹` is entrywise nonnegative.
-/
theorem implicitStepMatrix_inv_nonneg (p : BlackScholesParams) {α Δy Δτ xfPrev xfNext : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hΔy : 0 < Δy) (hΔτ : 0 < Δτ) (hxf : 0 < xfPrev)
    (hstep : Δy * |p.r - p.σ ^ 2 / 2 + (xfNext - xfPrev) / (Δτ * xfPrev)| ≤ p.σ ^ 2) (K : ℕ) :
    (implicitStepMatrix p α Δy Δτ xfPrev xfNext K)⁻¹.IsEntrywiseNonneg :=
  (implicitStepMatrix_isNonsingularMMatrix p hα0 hα1 hΔy hΔτ hxf hstep K).isEntrywiseNonneg_inv

/-! ### 3. Disproof and Sharp Repair of Theorem 3.2 -/

/-- **Disproof of printed Theorem 3.2**: even when `r = σ ^ 2 / 2` (`equalDriftParams`) and
`\eqref{post}` holds, the printed scheme `\eqref{13b}` reverses sign (`v_2^1 < -1 < 0`). -/
theorem printedScheme13b_positivity_counterexample {α Δy Δτ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hΔy : 0 < Δy) (hΔτ : 0 < Δτ)
    (v : ℕ → ℕ → ℝ) (hv01 : v 0 1 = 0) (hv11 : v 1 1 = 1)
    (hv10 : v 1 0 = 0) (hv12 : v 1 2 = 0) (hv20 : v 2 0 = 0) (hv22 : v 2 2 = 0)
    (h13b : cnWeightedLHS α Δτ v 1 1 =
      cnWeightedRHS equalDriftParams α Δy Δτ 1 1 v 1 1) : v 2 1 < -1 := by
  have hB := coeffB_neg equalDriftParams hα0 hα1 hΔy hΔτ
  have hlhs : cnWeightedLHS α Δτ v 1 1 = Real.exp (-(α / (1 - α)) * Δτ) := by
    rw [cnWeightedLHS_def]; simp [hv11, hv01]
  have hrhs : cnWeightedRHS equalDriftParams α Δy Δτ 1 1 v 1 1 =
      coeffB equalDriftParams α Δy Δτ * (v 2 1 + 1) := by
    rw [cnWeightedRHS_def, hv22, hv20, hv12, hv10, hv11]; ring
  rw [hlhs, hrhs] at h13b; nlinarith [Real.exp_pos (-(α / (1 - α)) * Δτ)]

private lemma correctedCN_mulVec_eq (p : BlackScholesParams) (g : CNGrid) (α : ℝ)
    (xf : ℕ → ℝ) (v : ℕ → ℕ → ℝ) (hv_bdry0 : ∀ n, v n 0 = 1 - xf n) (hv_bdryM : ∀ n, v n g.M = 0)
    (hscheme : ∀ n m, 1 ≤ m → m ≤ g.M - 1 →
      correctedCNWeightedLHS α g.Δτ v n m =
        cnWeightedRHS p α g.Δy g.Δτ (xf n) (xf (n + 1)) v n m) (n : ℕ) (i : Fin (g.M - 1)) :
    let q := Real.exp (-(α / (1 - α)) * g.Δτ)
    let A := coeffA p α g.Δy g.Δτ (xf n) (xf (n + 1)); let B := coeffB p α g.Δy g.Δτ
    let C := coeffC p α g.Δy g.Δτ (xf n) (xf (n + 1))
    (Matrix.mulVec (implicitStepMatrix p α g.Δy g.Δτ (xf n) (xf (n + 1)) (g.M - 1))
        (fun j : Fin (g.M - 1) ↦ v (n + 1) (j.1 + 1))) i =
      ((∑ j ∈ Finset.Icc 1 n, q ^ j * (1 - q) * v (n + 1 - j) (i.1 + 1)) +
          q ^ (n + 1) * v 0 (i.1 + 1) + A * v n (i.1 + 2) + B * v n (i.1 + 1) + C * v n i.1) +
        (if i.1 = 0 then C * (1 - xf (n + 1)) else 0) := by
  intro q A B C
  have h_mv := mulVec_tridiagMatrix_add_boundary g.hM (-C) (q - B) (-A) (v (n + 1)) i
  have h_sch := hscheme n (i.1 + 1) (by omega) (by have := i.2; omega)
  rw [correctedCNWeightedLHS_eq_sub_history, cnWeightedRHS_def,
    show i.1 + 1 + 1 = i.1 + 2 by omega, show i.1 + 1 - 1 = i.1 by omega] at h_sch
  have h_bdry : -boundaryVec (g.M - 1) (-C) (-A) (v (n + 1) 0) (v (n + 1) g.M) i =
      if i.1 = 0 then C * (1 - xf (n + 1)) else 0 := by
    simp only [boundaryVec_apply, hv_bdry0, hv_bdryM]; split_ifs <;> ring
  rw [implicitStepMatrix_def]; dsimp only [q, A, B, C] at *; linarith

private lemma correctedCN_rhs_split (p : BlackScholesParams) (g : CNGrid) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (xf : ℕ → ℝ) (w : ℕ → ℕ → ℝ)
    (hcfl : 0 ≤ Real.exp (-(α / (1 - α)) * g.Δτ) *
        (1 - Real.exp (-(α / (1 - α)) * g.Δτ)) + coeffB p α g.Δy g.Δτ)
    (n m : ℕ) (hA : 0 ≤ coeffA p α g.Δy g.Δτ (xf n) (xf (n + 1)))
    (hC : 0 ≤ coeffC p α g.Δy g.Δτ (xf n) (xf (n + 1)))
    (hw1 : ∀ k ≤ n, 0 ≤ w k (m + 1)) (hw2 : 0 ≤ w n (m + 2)) (hw0 : 0 ≤ w n m) :
    let q := Real.exp (-(α / (1 - α)) * g.Δτ)
    let A := coeffA p α g.Δy g.Δτ (xf n) (xf (n + 1)); let B := coeffB p α g.Δy g.Δτ
    let C := coeffC p α g.Δy g.Δτ (xf n) (xf (n + 1))
    let rhs := (∑ j ∈ Finset.Icc 1 n, q ^ j * (1 - q) * w (n + 1 - j) (m + 1)) +
      q ^ (n + 1) * w 0 (m + 1) + A * w n (m + 2) + B * w n (m + 1) + C * w n m
    0 ≤ rhs ∧ A * w n (m + 2) ≤ rhs ∧ C * w n m ≤ rhs := by
  intro q A B C rhs; have hq_pos : 0 < q := Real.exp_pos _
  have h1q : 0 ≤ 1 - q := sub_nonneg.mpr (Real.exp_lt_one_iff.mpr
    (mul_neg_of_neg_of_pos (neg_lt_zero.mpr (div_pos hα0 (sub_pos.mpr hα1))) g.Δτ_pos)).le
  cases n with
  | zero =>
    have hrhs : rhs = A * w 0 (m + 2) + (q + B) * w 0 (m + 1) + C * w 0 m := by
      dsimp only [rhs]; simp [Finset.Icc_eq_empty_of_lt]; ring
    have hqB : 0 ≤ q + B := by nlinarith [hcfl, sq_nonneg q]
    have h1 := mul_nonneg hA hw2; have h2 := mul_nonneg hqB (hw1 0 le_rfl)
    have h3 := mul_nonneg hC hw0; exact ⟨by linarith, by linarith, by linarith⟩
  | succ k =>
    have hsplit : Finset.Icc 1 (k + 1) = insert 1 (Finset.Icc 2 (k + 1)) := by
      ext j; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hrhs : rhs = (∑ j ∈ Finset.Icc 2 (k + 1),
        q ^ j * (1 - q) * w (k + 1 + 1 - j) (m + 1)) + q ^ (k + 2) * w 0 (m + 1) +
        A * w (k + 1) (m + 2) + (q * (1 - q) + B) * w (k + 1) (m + 1) + C * w (k + 1) m := by
      dsimp only [rhs]
      rw [hsplit, Finset.sum_insert (by simp), show k + 1 + 1 - 1 = k + 1 by omega, pow_one]; ring
    have htail : 0 ≤ ∑ j ∈ Finset.Icc 2 (k + 1), q ^ j * (1 - q) * w (k + 1 + 1 - j) (m + 1) :=
      Finset.sum_nonneg fun j hj ↦ mul_nonneg
        (mul_nonneg (pow_nonneg hq_pos.le j) h1q) (hw1 _ (by rw [Finset.mem_Icc] at hj; omega))
    have hv0 := mul_nonneg (pow_nonneg hq_pos.le (k + 2)) (hw1 0 (by omega))
    have h2 := mul_nonneg hA hw2; have h0 := mul_nonneg hC hw0
    have h1 := mul_nonneg hcfl (hw1 (k + 1) le_rfl); exact ⟨by linarith, by linarith, by linarith⟩

/-- **Sharp non-negativity theorem for the $t_{n+1}$-shifted implicit Crank–Nicolson scheme
(repaired Theorem 3.2, component positivity)**: every computed solution `v n m` (`0 ≤ m ≤ g.M`)
satisfies `0 ≤ v n m`. -/
theorem correctedCN_nonneg (p : BlackScholesParams) (g : CNGrid) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (xf : ℕ → ℝ) (hxf_pos : ∀ n, 0 < xf n) (hxf_le : ∀ n, xf n ≤ 1)
    (v : ℕ → ℕ → ℝ) (hv_init : ∀ m ≤ g.M, 0 ≤ v 0 m) (hv_bdry0 : ∀ n, v n 0 = 1 - xf n)
    (hv_bdryM : ∀ n, v n g.M = 0)
    (hstep : ∀ n,
      g.Δy * |p.r - p.σ ^ 2 / 2 + (xf (n + 1) - xf n) / (g.Δτ * xf n)| ≤ p.σ ^ 2)
    (hcfl : 0 ≤ Real.exp (-(α / (1 - α)) * g.Δτ) *
        (1 - Real.exp (-(α / (1 - α)) * g.Δτ)) + coeffB p α g.Δy g.Δτ)
    (hscheme : ∀ n m, 1 ≤ m → m ≤ g.M - 1 →
      correctedCNWeightedLHS α g.Δτ v n m =
        cnWeightedRHS p α g.Δy g.Δτ (xf n) (xf (n + 1)) v n m) :
    ∀ n m, m ≤ g.M → 0 ≤ v n m := by
  have hM2 : 2 ≤ g.M := g.hM
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => exact hv_init
    | succ n =>
      intro m hm
      by_cases hm0 : m = 0
      · subst hm0; rw [hv_bdry0]; exact sub_nonneg.mpr (hxf_le (n + 1))
      by_cases hmM : m = g.M
      · subst hmM; rw [hv_bdryM]
      have ih_prev : ∀ k ≤ n, ∀ m' ≤ g.M, 0 ≤ v k m' :=
        fun k hk m' hm' ↦ ih k (Nat.lt_succ_of_le hk) m' hm'
      obtain ⟨hA, hC⟩ := (coeffA_nonneg_and_coeffC_nonneg_iff p hα0 hα1
        g.Δy_pos g.Δτ_pos (hxf_pos n)).mpr (hstep n)
      have hM_ns := implicitStepMatrix_isNonsingularMMatrix p hα0 hα1
        g.Δy_pos g.Δτ_pos (hxf_pos n) (hstep n) (g.M - 1)
      let x : Fin (g.M - 1) → ℝ := fun j ↦ v (n + 1) (j.1 + 1)
      have hmul_nonneg : ∀ i : Fin (g.M - 1),
          0 ≤ (Matrix.mulVec (implicitStepMatrix p α g.Δy g.Δτ (xf n) (xf (n + 1)) (g.M - 1)) x)
            i := fun i ↦ by
        rw [correctedCN_mulVec_eq p g α xf v hv_bdry0 hv_bdryM hscheme n i]
        have hrhs := (correctedCN_rhs_split p g hα0 hα1 xf v hcfl n i.1 hA hC
          (fun k hk ↦ ih_prev k hk (i.1 + 1) (by have := i.2; omega))
          (ih_prev n le_rfl (i.1 + 2) (by have := i.2; omega))
          (ih_prev n le_rfl i.1 (by have := i.2; omega))).1
        have hbdry : 0 ≤ if i.1 = 0 then
            coeffC p α g.Δy g.Δτ (xf n) (xf (n + 1)) * (1 - xf (n + 1)) else 0 := by
          split_ifs <;> first | exact le_rfl |
            exact mul_nonneg hC (sub_nonneg.mpr (hxf_le (n + 1)))
        exact add_nonneg hrhs hbdry
      have hx_nonneg := hM_ns.vec_nonneg_of_mulVec_nonneg hmul_nonneg
      let i : Fin (g.M - 1) := ⟨m - 1, by omega⟩
      simpa [x, show i.1 + 1 = m by dsimp [i]; omega] using hx_nonneg i

private lemma tridiagMatrix_isBlockIrreducible {K : ℕ} (hK : 1 ≤ K) {sub diag sup : ℝ}
    (hsub : sub ≠ 0) (hsup : sup ≠ 0) : (tridiagMatrix K sub diag sup).IsBlockIrreducible := by
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  refine ⟨‹Nonempty (Fin K)›, fun ⟨s, hs, hsu, hzero⟩ ↦ ?_⟩
  by_cases h0 : (⟨0, hK⟩ : Fin K) ∈ s
  · have hne : (Finset.univ \ s).Nonempty := by
      by_contra hem; rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hem
      exact hsu (Finset.Subset.antisymm (Finset.subset_univ s) hem)
    let k := (Finset.univ \ s).min' hne
    have hk_not : k ∉ s := (Finset.mem_sdiff.mp (Finset.min'_mem _ hne)).2
    have hk_pos : 0 < k.1 := Nat.pos_of_ne_zero fun hk0 ↦
      hk_not ((Fin.ext hk0 : k = ⟨0, hK⟩) ▸ h0)
    let km : Fin K := ⟨k.1 - 1, by omega⟩; have hkm_val : km.1 = k.1 - 1 := rfl
    have hkm_in : km ∈ s := by
      by_contra hkm_not; exact (not_le_of_gt (Fin.mk_lt_mk.mpr (by omega : km.1 < k.1)))
        (Finset.min'_le _ km (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hkm_not⟩))
    have hk_eq := hzero k hk_not km hkm_in; rw [tridiagMatrix_apply] at hk_eq
    simp only [show ¬k.1 = km.1 by omega, ite_false, show ¬k.1 + 1 = km.1 by omega,
      show km.1 + 1 = k.1 by omega, ite_true] at hk_eq
    exact hsub hk_eq
  · let k := s.min' hs; have hk_in := Finset.min'_mem s hs
    have hk_pos : 0 < k.1 := Nat.pos_of_ne_zero fun hk0 ↦ h0 ((Fin.ext hk0 : k = ⟨0, hK⟩) ▸ hk_in)
    let km : Fin K := ⟨k.1 - 1, by omega⟩; have hkm_val : km.1 = k.1 - 1 := rfl
    have hkm_not : km ∉ s := fun hkm_in ↦
      (not_le_of_gt (Fin.mk_lt_mk.mpr (by omega : km.1 < k.1))) (Finset.min'_le s km hkm_in)
    have hk_eq := hzero km hkm_not k hk_in; rw [tridiagMatrix_apply] at hk_eq
    simp only [show ¬km.1 = k.1 by omega, ite_false, show km.1 + 1 =
      k.1 by omega, ite_true] at hk_eq
    exact hsup hk_eq

private lemma correctedCN_g2_pos_step (p : BlackScholesParams) (g : CNGrid) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hM_eq : g.M = 2)
    (xf : ℕ → ℝ) (hxf_le : ∀ n, xf n ≤ 1) (hxf_anti : ∀ n, xf (n + 1) ≤ xf n)
    (v : ℕ → ℕ → ℝ) (hv_nn : ∀ n m, m ≤ g.M → 0 ≤ v n m)
    (hv_bdry0 : ∀ n, v n 0 = 1 - xf n) (hv_bdryM : ∀ n, v n g.M = 0)
    (hcfl : 0 ≤ Real.exp (-(α / (1 - α)) * g.Δτ) *
        (1 - Real.exp (-(α / (1 - α)) * g.Δτ)) + coeffB p α g.Δy g.Δτ)
    (hscheme : ∀ n m, 1 ≤ m → m ≤ g.M - 1 →
      correctedCNWeightedLHS α g.Δτ v n m =
        cnWeightedRHS p α g.Δy g.Δτ (xf n) (xf (n + 1)) v n m)
    (n : ℕ) (hA : 0 ≤ coeffA p α g.Δy g.Δτ (xf n) (xf (n + 1)))
    (hC : 0 < coeffC p α g.Δy g.Δτ (xf n) (xf (n + 1))) (hv_pos : 0 < v n 1) :
    let q := Real.exp (-(α / (1 - α)) * g.Δτ)
    0 < (∑ j ∈ Finset.Icc 1 n, q ^ j * (1 - q) * v (n + 1 - j) 1) + q ^ (n + 1) * v 0 1 +
      coeffA p α g.Δy g.Δτ (xf n) (xf (n + 1)) * v n 2 + coeffB p α g.Δy g.Δτ * v n 1 +
      coeffC p α g.Δy g.Δτ (xf n) (xf (n + 1)) * v n 0 := by
  intro q; have hq_pos : 0 < q := Real.exp_pos _
  have hq_lt1 : q < 1 := Real.exp_lt_one_iff.mpr
    (mul_neg_of_neg_of_pos (neg_lt_zero.mpr (div_pos hα0 (sub_pos.mpr hα1))) g.Δτ_pos)
  by_contra hle; push Not at hle
  have hr0 : _ = (0 : ℝ) := le_antisymm hle (correctedCN_rhs_split p g hα0 hα1 xf v hcfl n 0 hA
    hC.le (fun k _ ↦ hv_nn k 1 (by omega)) (hv_nn n 2 (by omega)) (hv_nn n 0 (by omega))).1
  cases n with
  | zero =>
    simp only [Finset.Icc_eq_empty_of_lt (by omega : 1 > 0), Finset.sum_empty, zero_add,
      pow_one] at hr0
    have hqB : 0 < q + coeffB p α g.Δy g.Δτ := by nlinarith [hcfl, sq_pos_of_pos hq_pos]
    linarith [mul_nonneg hA (hv_nn 0 2 (by omega)), mul_pos hqB hv_pos,
      mul_nonneg hC.le (hv_nn 0 0 (by omega))]
  | succ k =>
    have hsplit : Finset.Icc 1 (k + 1) = insert 1 (Finset.Icc 2 (k + 1)) := by
      ext j; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp), show k + 1 + 1 - 1 = k + 1 by omega, pow_one] at hr0
    have htail_nn : 0 ≤ ∑ j ∈ Finset.Icc 2 (k + 1), q ^ j * (1 - q) * v (k + 1 + 1 - j) 1 :=
      Finset.sum_nonneg fun j hj ↦ mul_nonneg (mul_nonneg (pow_nonneg hq_pos.le j)
        (sub_nonneg.mpr hq_lt1.le)) (hv_nn _ 1 (by rw [Finset.mem_Icc] at hj; omega))
    have hv0_nn := mul_nonneg (pow_nonneg hq_pos.le (k + 2)) (hv_nn 0 1 (by omega))
    have hk2_nn := mul_nonneg hA (hv_nn (k + 1) 2 (by omega))
    have hk0_nn := mul_nonneg hC.le (hv_nn (k + 1) 0 (by omega))
    have hk1_nn := mul_nonneg hcfl hv_pos.le
    have hv_k1_0 : v (k + 1) 0 = 0 := (mul_eq_zero.mp (by linarith :
      coeffC p α g.Δy g.Δτ (xf (k + 1)) (xf (k + 2)) * v (k + 1) 0 = 0)).resolve_left hC.ne'
    have hxf_k1 : xf (k + 1) = 1 := by linarith [hv_bdry0 (k + 1)]
    have hxf_anti_le : ∀ d j, xf (j + d) ≤ xf j := fun d ↦ by
      induction d with | zero => simp | succ d ihd => exact fun j ↦ (hxf_anti _).trans (ihd j)
    have hv_0_all : ∀ j ≤ k + 1, v j 0 = 0 := fun j hj ↦ by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hj
      have hle' := hd ▸ hxf_anti_le d j
      rw [hv_bdry0 j, show xf j = 1 by linarith [hxf_le j], sub_self]
    have hv01_eq : v 0 1 = 0 := (mul_eq_zero.mp (by linarith :
      q ^ (k + 2) * v 0 1 = 0)).resolve_left (pow_pos hq_pos _).ne'
    have htail0 : ∑ j ∈ Finset.Icc 2 (k + 1), q ^ j * (1 - q) * v (k + 1 + 1 - j) 1 = 0 := by
      linarith
    have hv_mid_0 : ∀ m', 1 ≤ m' → m' ≤ k → v m' 1 = 0 := fun m' hm1 hmk ↦ by
      let j := k + 2 - m'
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ mul_nonneg (mul_nonneg
        (pow_nonneg hq_pos.le r) (sub_nonneg.mpr hq_lt1.le)) (hv_nn _ 1 (by omega))).mp
        htail0 j (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      rw [show k + 1 + 1 - j = m' by dsimp [j]; omega] at hterm0
      exact (mul_eq_zero.mp hterm0).resolve_left (mul_pos (pow_pos hq_pos j)
        (sub_pos.mpr hq_lt1)).ne'
    have h_sch := hscheme k 1 (by omega) (by omega)
    rw [correctedCNWeightedLHS_eq_sub_history, cnWeightedRHS_def] at h_sch
    have hsum_k : ∑ j ∈ Finset.Icc 1 k, q ^ j * (1 - q) * v (k + 1 - j) 1 = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [Finset.mem_Icc] at hj; rw [hv_mid_0 (k + 1 - j) (by omega) (by omega), mul_zero]
    have hv_k_1 : v k 1 = 0 := by
      cases k with | zero => exact hv01_eq | succ k' => exact hv_mid_0 (k' + 1) (by omega) le_rfl
    have hvk2 : v (k + 1) 2 = 0 := by rw [← hM_eq, hv_bdryM]
    have hvk02 : v k 2 = 0 := by rw [← hM_eq, hv_bdryM]
    rw [hsum_k, hv01_eq, hvk2, hvk02, hv_k_1, hv_0_all k (by omega),
      hv_0_all (k + 1) le_rfl] at h_sch
    have hB_neg := coeffB_neg p hα0 hα1 g.Δy_pos g.Δτ_pos
    have hv1_zero := (mul_eq_zero.mp (by linarith :
      (q - coeffB p α g.Δy g.Δτ) * v (k + 1) 1 = 0)).resolve_left (by dsimp only [q]; linarith)
    linarith

/-- **Strict interior positivity for the $t_{n+1}$-shifted implicit Crank–Nicolson scheme**:
under `0 < coeffA`, `0 < coeffC`, non-increasing `xf` in `(0, 1]`, and
`xf (n + 1) < 1 ∨ ∃ m₀ ≤ g.M, 0 < v n m₀`, every interior component at time level `n + 1` is
strictly positive (`0 < v (n + 1) m` for `1 ≤ m ≤ g.M - 1`), via
`Matrix.IsNonsingularMMatrix.pos_of_mulVec_nonneg_ne_zero`. -/
theorem correctedCN_pos_interior (p : BlackScholesParams) (g : CNGrid) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (xf : ℕ → ℝ) (hxf_pos : ∀ n, 0 < xf n) (hxf_le : ∀ n, xf n ≤ 1)
    (hxf_anti : ∀ n, xf (n + 1) ≤ xf n) (v : ℕ → ℕ → ℝ)
    (hv_init : ∀ m ≤ g.M, 0 ≤ v 0 m) (hv_bdry0 : ∀ n, v n 0 = 1 - xf n)
    (hv_bdryM : ∀ n, v n g.M = 0)
    (hstep : ∀ n,
      g.Δy * |p.r - p.σ ^ 2 / 2 + (xf (n + 1) - xf n) / (g.Δτ * xf n)| ≤ p.σ ^ 2)
    (hcfl : 0 ≤ Real.exp (-(α / (1 - α)) * g.Δτ) *
        (1 - Real.exp (-(α / (1 - α)) * g.Δτ)) + coeffB p α g.Δy g.Δτ)
    (hscheme : ∀ n m, 1 ≤ m → m ≤ g.M - 1 →
      correctedCNWeightedLHS α g.Δτ v n m =
        cnWeightedRHS p α g.Δy g.Δτ (xf n) (xf (n + 1)) v n m)
    (n : ℕ) (hA : 0 < coeffA p α g.Δy g.Δτ (xf n) (xf (n + 1)))
    (hC : 0 < coeffC p α g.Δy g.Δτ (xf n) (xf (n + 1)))
    (hpos : xf (n + 1) < 1 ∨ ∃ m₀ ≤ g.M, 0 < v n m₀) :
    ∀ m, 1 ≤ m → m ≤ g.M - 1 → 0 < v (n + 1) m := by
  have hM2 : 2 ≤ g.M := g.hM
  have hv_nn := correctedCN_nonneg p g hα0 hα1 xf hxf_pos hxf_le v
    hv_init hv_bdry0 hv_bdryM hstep hcfl hscheme
  have hM_ns := implicitStepMatrix_isNonsingularMMatrix p hα0 hα1
    g.Δy_pos g.Δτ_pos (hxf_pos n) (hstep n) (g.M - 1)
  have hirr : (implicitStepMatrix p α g.Δy g.Δτ (xf n) (xf (n + 1))
      (g.M - 1)).IsBlockIrreducible := by
    rw [implicitStepMatrix_def]
    exact tridiagMatrix_isBlockIrreducible (by omega : 1 ≤ g.M - 1)
      (neg_ne_zero.mpr hC.ne') (neg_ne_zero.mpr hA.ne')
  let x : Fin (g.M - 1) → ℝ := fun j ↦ v (n + 1) (j.1 + 1)
  have hrhs_sp : ∀ i : Fin (g.M - 1), _ := fun i ↦
    correctedCN_rhs_split p g hα0 hα1 xf v hcfl n i.1 hA.le hC.le
      (fun k _ ↦ hv_nn k (i.1 + 1) (by have := i.2; omega))
      (hv_nn n (i.1 + 2) (by have := i.2; omega)) (hv_nn n i.1 (by have := i.2; omega))
  have h_bdry_nn : ∀ i : Fin (g.M - 1), 0 ≤ if i.1 = 0 then
      coeffC p α g.Δy g.Δτ (xf n) (xf (n + 1)) * (1 - xf (n + 1)) else 0 := fun i ↦ by
    split_ifs <;> first | exact le_rfl | exact mul_nonneg hC.le (sub_nonneg.mpr (hxf_le (n + 1)))
  have hmul_nn : ∀ i : Fin (g.M - 1),
      0 ≤ (Matrix.mulVec (implicitStepMatrix p α g.Δy g.Δτ (xf n) (xf (n + 1)) (g.M - 1)) x)
        i := fun i ↦ by
    rw [correctedCN_mulVec_eq p g α xf v hv_bdry0 hv_bdryM hscheme n i]
    exact add_nonneg (hrhs_sp i).1 (h_bdry_nn i)
  have hmul_ne :
      Matrix.mulVec (implicitStepMatrix p α g.Δy g.Δτ (xf n) (xf (n + 1)) (g.M - 1)) x ≠ 0 := by
    intro hzero
    have h_pos_row : ∀ i : Fin (g.M - 1),
        0 < (Matrix.mulVec (implicitStepMatrix p α g.Δy g.Δτ (xf n) (xf (n + 1)) (g.M - 1)) x) i →
          False := fun i hi ↦ by rw [hzero] at hi; exact lt_irrefl 0 hi
    rcases hpos with hxf1 | ⟨m₀, hm₀_le, hm₀_pos⟩
    · refine h_pos_row ⟨0, by omega⟩ ?_
      rw [correctedCN_mulVec_eq p g α xf v hv_bdry0 hv_bdryM hscheme n ⟨0, by omega⟩]
      simp only [ite_true]; linarith [(hrhs_sp ⟨0, by omega⟩).1, mul_pos hC (sub_pos.mpr hxf1)]
    · have hm₀_lt : m₀ < g.M := by
        rcases eq_or_lt_of_le hm₀_le with rfl | hlt
        · rw [hv_bdryM n] at hm₀_pos; exact absurd hm₀_pos (lt_irrefl 0)
        · exact hlt
      by_cases hm₀0 : m₀ = 0
      · subst hm₀0; refine h_pos_row ⟨0, by omega⟩ ?_
        rw [correctedCN_mulVec_eq p g α xf v hv_bdry0 hv_bdryM hscheme n ⟨0, by omega⟩]
        have hb := h_bdry_nn ⟨0, by omega⟩; simp only [ite_true] at hb ⊢
        linarith [mul_pos hC hm₀_pos, (hrhs_sp ⟨0, by omega⟩).2.2]
      by_cases hm₀2 : 2 ≤ m₀
      · let i0 : Fin (g.M - 1) := ⟨m₀ - 2, by omega⟩; refine h_pos_row i0 ?_
        rw [correctedCN_mulVec_eq p g α xf v hv_bdry0 hv_bdryM hscheme n i0]
        have hAp : 0 < coeffA p α g.Δy g.Δτ (xf n) (xf (n + 1)) * v n (i0.1 + 2) := by
          rw [show i0.1 + 2 = m₀ by dsimp [i0]; omega]; exact mul_pos hA hm₀_pos
        linarith [(hrhs_sp i0).2.1, h_bdry_nn i0]
      have hm₀1 : m₀ = 1 := by omega
      subst hm₀1
      by_cases hM3 : 3 ≤ g.M
      · refine h_pos_row ⟨1, by omega⟩ ?_
        rw [correctedCN_mulVec_eq p g α xf v hv_bdry0 hv_bdryM hscheme n ⟨1, by omega⟩]
        have hb := h_bdry_nn ⟨1, by omega⟩; simp only [one_ne_zero, ite_false] at hb ⊢
        linarith [mul_pos hC hm₀_pos, (hrhs_sp ⟨1, by omega⟩).2.2]
      · refine h_pos_row ⟨0, by omega⟩ ?_
        rw [correctedCN_mulVec_eq p g α xf v hv_bdry0 hv_bdryM hscheme n ⟨0, by omega⟩]
        have hsp := correctedCN_g2_pos_step p g hα0 hα1 (by omega) xf hxf_le hxf_anti
          v hv_nn hv_bdry0 hv_bdryM hcfl hscheme n hA.le hC hm₀_pos
        have hb := h_bdry_nn ⟨0, by omega⟩; simp only [ite_true] at hb ⊢; linarith
  intro m hm1 hmM; let i : Fin (g.M - 1) := ⟨m - 1, by omega⟩
  simpa [x, show i.1 + 1 = m by dsimp [i]; omega] using
    hM_ns.pos_of_mulVec_nonneg_ne_zero hirr hmul_nn hmul_ne i

private lemma mulVec_tridiagMatrix_add_boundary_pred {M : ℕ} (hM : 3 ≤ M)
    (sub diag sup : ℝ) (v : ℕ → ℝ) (i : Fin (M - 2)) :
    (Matrix.mulVec (tridiagMatrix (M - 2) sub diag sup) (fun j : Fin (M - 2) ↦ v (j.1 + 1))) i +
        boundaryVec (M - 2) sub sup (v 0) (v (M - 1)) i =
      sup * v (i.1 + 2) + diag * v (i.1 + 1) + sub * v i.1 := by
  obtain ⟨K, hK⟩ : ∃ K, M = K + 2 := ⟨M - 2, by omega⟩
  subst hK; exact mulVec_tridiagMatrix_add_boundary (by omega : 2 ≤ K + 1) sub diag sup v i

/-- **Spatial monotonicity theorem for the $t_{n+1}$-shifted implicit Crank–Nicolson scheme
(repaired Theorem 3.2, spatial non-increasing property)**: `v n (m + 1) ≤ v n m` whenever
`m + 1 ≤ g.M`. -/
theorem correctedCN_antitone_space (p : BlackScholesParams) (g : CNGrid) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (xf : ℕ → ℝ) (hxf_pos : ∀ n, 0 < xf n) (hxf_le : ∀ n, xf n ≤ 1)
    (v : ℕ → ℕ → ℝ) (hv_init : ∀ m ≤ g.M, 0 ≤ v 0 m)
    (hv_init_anti : ∀ m, m + 1 ≤ g.M → v 0 (m + 1) ≤ v 0 m)
    (hv_bdry0 : ∀ n, v n 0 = 1 - xf n) (hv_bdry1 : ∀ n, v (n + 1) 1 ≤ v (n + 1) 0)
    (hv_bdryM : ∀ n, v n g.M = 0)
    (hstep : ∀ n,
      g.Δy * |p.r - p.σ ^ 2 / 2 + (xf (n + 1) - xf n) / (g.Δτ * xf n)| ≤ p.σ ^ 2)
    (hcfl : 0 ≤ Real.exp (-(α / (1 - α)) * g.Δτ) *
        (1 - Real.exp (-(α / (1 - α)) * g.Δτ)) + coeffB p α g.Δy g.Δτ)
    (hscheme : ∀ n m, 1 ≤ m → m ≤ g.M - 1 →
      correctedCNWeightedLHS α g.Δτ v n m =
        cnWeightedRHS p α g.Δy g.Δτ (xf n) (xf (n + 1)) v n m) :
    ∀ n m, m + 1 ≤ g.M → v n (m + 1) ≤ v n m := by
  have hv_nonneg := correctedCN_nonneg p g hα0 hα1 xf hxf_pos hxf_le v
    hv_init hv_bdry0 hv_bdryM hstep hcfl hscheme
  set q := Real.exp (-(α / (1 - α)) * g.Δτ)
  let d : ℕ → ℕ → ℝ := fun n m ↦ v n m - v n (m + 1)
  suffices hd_nonneg : ∀ n m, m + 1 ≤ g.M → 0 ≤ d n m from
    fun n m hm ↦ sub_nonneg.mp (hd_nonneg n m hm)
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => exact fun m hm ↦ sub_nonneg.mpr (hv_init_anti m hm)
    | succ n =>
      intro m hm
      by_cases hm0 : m = 0
      · subst hm0; exact sub_nonneg.mpr (hv_bdry1 n)
      by_cases hm_last : m = g.M - 1
      · subst hm_last; dsimp only [d]; rw [show g.M - 1 + 1 = g.M by omega, hv_bdryM, sub_zero]
        exact hv_nonneg (n + 1) (g.M - 1) (by omega)
      have hM3 : 3 ≤ g.M := by omega
      have ih_prev : ∀ k ≤ n, ∀ m', m' + 1 ≤ g.M → 0 ≤ d k m' :=
        fun k hk m' hm' ↦ ih k (Nat.lt_succ_of_le hk) m' hm'
      obtain ⟨hA, hC⟩ := (coeffA_nonneg_and_coeffC_nonneg_iff p hα0 hα1
        g.Δy_pos g.Δτ_pos (hxf_pos n)).mpr (hstep n)
      have hM_ns := implicitStepMatrix_isNonsingularMMatrix p hα0 hα1
        g.Δy_pos g.Δτ_pos (hxf_pos n) (hstep n) (g.M - 2)
      let x : Fin (g.M - 2) → ℝ := fun j ↦ d (n + 1) (j.1 + 1)
      have hmul_nonneg : ∀ i : Fin (g.M - 2),
          0 ≤ (Matrix.mulVec (implicitStepMatrix p α g.Δy g.Δτ (xf n) (xf (n + 1)) (g.M - 2)) x)
            i := fun i ↦ by
        set A := coeffA p α g.Δy g.Δτ (xf n) (xf (n + 1)); set B := coeffB p α g.Δy g.Δτ
        set C := coeffC p α g.Δy g.Δτ (xf n) (xf (n + 1))
        have h_mv := mulVec_tridiagMatrix_add_boundary_pred hM3 (-C) (q - B) (-A) (d (n + 1)) i
        have h_sch1 := hscheme n (i.1 + 1) (by omega) (by have := i.2; omega)
        have h_sch2 := hscheme n (i.1 + 2) (by omega) (by have := i.2; omega)
        rw [correctedCNWeightedLHS_eq_sub_history, cnWeightedRHS_def,
          show i.1 + 1 + 1 = i.1 + 2 by omega, show i.1 + 1 - 1 = i.1 by omega] at h_sch1
        rw [correctedCNWeightedLHS_eq_sub_history, cnWeightedRHS_def,
          show i.1 + 2 + 1 = i.1 + 3 by omega, show i.1 + 2 - 1 = i.1 + 1 by omega] at h_sch2
        have h_sum_d : (∑ j ∈ Finset.Icc 1 n, q ^ j * (1 - q) * d (n + 1 - j) (i.1 + 1)) =
            (∑ j ∈ Finset.Icc 1 n, q ^ j * (1 - q) * v (n + 1 - j) (i.1 + 1)) -
              (∑ j ∈ Finset.Icc 1 n, q ^ j * (1 - q) * v (n + 1 - j) (i.1 + 2)) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [d]; ring
        have h_mv_eq :
            (Matrix.mulVec (implicitStepMatrix p α g.Δy g.Δτ (xf n) (xf (n + 1)) (g.M - 2)) x) i =
              ((∑ j ∈ Finset.Icc 1 n, q ^ j * (1 - q) * d (n + 1 - j) (i.1 + 1)) +
                q ^ (n + 1) * d 0 (i.1 + 1) + A * d n (i.1 + 2) + B * d n (i.1 + 1) +
                C * d n i.1) -
                boundaryVec (g.M - 2) (-C) (-A) (d (n + 1) 0) (d (n + 1) (g.M - 1)) i := by
          rw [implicitStepMatrix_def, eq_sub_of_add_eq h_mv]; dsimp only [x, d, A, B, C, q] at *
          linarith
        have h_rhs := (correctedCN_rhs_split p g hα0 hα1 xf d hcfl n i.1 hA hC
          (fun k hk ↦ ih_prev k hk (i.1 + 1) (by have := i.2; omega))
          (ih_prev n le_rfl (i.1 + 2) (by have := i.2; omega))
          (ih_prev n le_rfl i.1 (by have := i.2; omega))).1
        have h_bdry_nonneg :
            0 ≤ -boundaryVec (g.M - 2) (-C) (-A) (d (n + 1) 0) (d (n + 1) (g.M - 1)) i := by
          simp only [boundaryVec_apply]
          have hd0 : 0 ≤ d (n + 1) 0 := sub_nonneg.mpr (hv_bdry1 n)
          have hdM : 0 ≤ d (n + 1) (g.M - 1) := by
            dsimp only [d]; rw [show g.M - 1 + 1 = g.M by omega, hv_bdryM, sub_zero]
            exact hv_nonneg (n + 1) (g.M - 1) (by omega)
          split_ifs <;> simp only [neg_mul, neg_neg, neg_add, zero_add, add_zero, neg_zero] <;>
            first | exact le_rfl | exact mul_nonneg hC hd0 | exact mul_nonneg hA hdM |
              exact add_nonneg (mul_nonneg hC hd0) (mul_nonneg hA hdM)
        rw [h_mv_eq]; dsimp only [A, B, C, q] at *; linarith
      have hx_nonneg := hM_ns.vec_nonneg_of_mulVec_nonneg hmul_nonneg
      let i : Fin (g.M - 2) := ⟨m - 1, by omega⟩
      simpa [x, show i.1 + 1 = m by dsimp [i]; omega] using hx_nonneg i

private def witnessGrid : CNGrid := ⟨2, 2, 1 / 2, by norm_num, le_rfl, by norm_num⟩
private noncomputable def witnessXf (n : ℕ) : ℝ := (99 / 100 : ℝ) ^ n
private noncomputable def witnessQ : ℝ := Real.exp (-((1 / 2 : ℝ) / (1 - 1 / 2)) * (1 / 2))

private noncomputable def witnessV1 : ℕ → ℝ
  | 0 => 0
  | n + 1 =>
    let B := coeffB equalDriftParams (1 / 2) 1 (1 / 2)
    let C := coeffC equalDriftParams (1 / 2) 1 (1 / 2) (witnessXf n) (witnessXf (n + 1))
    ((Finset.Icc 1 n).attach.sum (fun x ↦
        witnessQ ^ x.1 * (1 - witnessQ) * witnessV1 (n + 1 - x.1)) +
      B * witnessV1 n + C * ((1 - witnessXf (n + 1)) + (1 - witnessXf n))) / (witnessQ - B)
termination_by n => n
decreasing_by all_goals first | exact Nat.lt_succ_self _ |
  (have hj := Finset.mem_Icc.mp x.2; omega)

private lemma witnessV1_zero : witnessV1 0 = 0 := by rw [witnessV1]
private lemma witnessGrid_Δy : witnessGrid.Δy = 1 := by rw [CNGrid.Δy_def]; norm_num [witnessGrid]
private lemma witnessGrid_Δτ : witnessGrid.Δτ = 1 / 2 := by
  rw [CNGrid.Δτ_def, witnessGrid_Δy]; norm_num [witnessGrid]

private lemma witnessXf_antitone_le {k n : ℕ} (h : k ≤ n) : witnessXf n ≤ witnessXf k := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih =>
    have h1 : witnessXf (m + 1) ≤ witnessXf m := by
      dsimp only [witnessXf]; rw [pow_succ]
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 99 / 100) m]
    exact h1.trans ih

private lemma witnessQ_bounds : (1 / 2 : ℝ) < witnessQ ∧ witnessQ < 2 / 3 := by
  have harg : witnessQ = Real.exp (-(1 / 2 : ℝ)) := by rw [witnessQ]; congr 1; norm_num
  rw [harg]
  refine ⟨by linarith [Real.add_one_lt_exp (show (-(1 / 2 : ℝ)) ≠ 0 by norm_num)], ?_⟩
  rw [Real.exp_neg]
  exact (inv_lt_iff_one_lt_mul₀ (Real.exp_pos _)).mpr
    (by linarith [Real.add_one_lt_exp (show (1 / 2 : ℝ) ≠ 0 by norm_num)])

private lemma witness_cfl_and_qB :
    0 ≤ witnessQ * (1 - witnessQ) + coeffB equalDriftParams (1 / 2) 1 (1 / 2) ∧
      0 < witnessQ - coeffB equalDriftParams (1 / 2) 1 (1 / 2) := by
  have hq := witnessQ_bounds
  have hw_lt : schemeWeight (1 / 2) (1 / 2) < 1 / 2 := by
    rw [schemeWeight_def]
    have hexp := Real.add_one_lt_exp (show ((1 / 2 : ℝ) / (1 - 1 / 2) * (1 / 2) : ℝ) ≠
      0 by norm_num)
    exact (div_lt_iff₀ (by linarith)).mpr (by linarith)
  have hB_gt : -(3 / 200 : ℝ) < coeffB equalDriftParams (1 / 2) 1 (1 / 2) := by
    rw [coeffB_def]; simp only [equalDriftParams_σ, equalDriftParams_r]; linarith
  have hB_neg : coeffB equalDriftParams (1 / 2) 1 (1 / 2) < 0 :=
    coeffB_neg equalDriftParams (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨by nlinarith [hq.1, hq.2], by linarith [hq.1]⟩

private lemma geom_tail_sum_eq (q : ℝ) (k : ℕ) :
    (∑ j ∈ Finset.Icc 2 (k + 1), q ^ j * (1 - q)) + q ^ (k + 2) = q ^ 2 := by
  induction k with
  | zero => simp [Finset.Icc_eq_empty_of_lt]
  | succ k ih =>
    have hsplit : Finset.Icc 2 (k + 2) = insert (k + 2) (Finset.Icc 2 (k + 1)) := by
      ext j; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    calc q ^ (k + 2) * (1 - q) + ∑ j ∈ Finset.Icc 2 (k + 1), q ^ j * (1 - q) + q ^ (k + 3)
        = (∑ j ∈ Finset.Icc 2 (k + 1), q ^ j * (1 - q)) + q ^ (k + 2) := by
          rw [pow_succ q (k + 2)]; ring
      _ = q ^ 2 := ih

private lemma witnessV1_le (hstep : ∀ n, witnessGrid.Δy * |equalDriftParams.r -
      equalDriftParams.σ ^ 2 / 2 + (witnessXf (n + 1) - witnessXf n) /
        (witnessGrid.Δτ * witnessXf n)| ≤ equalDriftParams.σ ^ 2) :
    ∀ n, witnessV1 n ≤ 1 - witnessXf n := by
  have hq_bds := witnessQ_bounds; obtain ⟨hcfl, hqB⟩ := witness_cfl_and_qB
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [witnessV1_zero, witnessXf]
    | succ n =>
      set B := coeffB equalDriftParams (1 / 2) 1 (1 / 2)
      set C := coeffC equalDriftParams (1 / 2) 1 (1 / 2) (witnessXf n) (witnessXf (n + 1))
      have hsn := hstep n; rw [witnessGrid_Δy, witnessGrid_Δτ] at hsn
      have hC : 0 ≤ C := (coeffA_nonneg_and_coeffC_nonneg_iff equalDriftParams (α := 1 / 2)
        (Δy := 1) (Δτ := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (pow_pos (by norm_num) n)).mpr hsn |>.2
      have hCB : C ≤ -B := by
        have hA : 0 ≤ coeffA equalDriftParams (1 / 2) 1 (1 / 2) (witnessXf n) (witnessXf (n + 1)) :=
          (coeffA_nonneg_and_coeffC_nonneg_iff equalDriftParams (α := 1 / 2)
            (Δy := 1) (Δτ := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (pow_pos (by norm_num) n)).mpr hsn |>.1
        have hABC := coeffA_add_coeffC_add_coeffB equalDriftParams (1 / 2) 1 (1 / 2)
          (witnessXf n) (witnessXf (n + 1))
        have hwr : 0 ≤ (schemeWeight (1 / 2) (1 / 2) / 2) * equalDriftParams.r :=
          mul_nonneg (div_nonneg (schemeWeight_pos (α := 1 / 2) (Δτ := 1 / 2)
            (by norm_num) (by norm_num) (by norm_num)).le (by norm_num)) equalDriftParams.hr
        dsimp only [B, C] at hC ⊢; linarith
      have h_bd_k : ∀ k ≤ n, witnessV1 k ≤ 1 - witnessXf (n + 1) := fun k hk ↦
        (ih k (Nat.lt_succ_of_le hk)).trans
          (sub_le_sub_left (witnessXf_antitone_le (Nat.le_succ_of_le hk)) 1)
      have hw_def : witnessV1 (n + 1) =
          ((Finset.Icc 1 n).attach.sum (fun x ↦
              witnessQ ^ x.1 * (1 - witnessQ) * witnessV1 (n + 1 - x.1)) +
            B * witnessV1 n + C * ((1 - witnessXf (n + 1)) + (1 - witnessXf n))) /
            (witnessQ - B) :=
        witnessV1.eq_2 n
      rw [hw_def]; refine (div_le_iff₀ hqB).mpr ?_
      rw [Finset.sum_attach (Finset.Icc 1 n) fun j ↦
        witnessQ ^ j * (1 - witnessQ) * witnessV1 (n + 1 - j)]
      have hC_mul : C * ((1 - witnessXf (n + 1)) + (1 - witnessXf n)) ≤
          2 * C * (1 - witnessXf (n + 1)) := by nlinarith [witnessXf_antitone_le (Nat.le_succ n)]
      have hxf1 : witnessXf (n + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hB_gt : -(3 / 200 : ℝ) < B := by
        have hw_lt : schemeWeight (1 / 2) (1 / 2) < 1 / 2 := by
          rw [schemeWeight_def]
          have hexp := Real.add_one_lt_exp
            (show ((1 / 2 : ℝ) / (1 - 1 / 2) * (1 / 2) : ℝ) ≠ 0 by norm_num)
          exact (div_lt_iff₀ (by linarith)).mpr (by linarith)
        dsimp only [B]; rw [coeffB_def]
        simp only [equalDriftParams_σ, equalDriftParams_r]; linarith
      have hB_neg : B < 0 := coeffB_neg equalDriftParams (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      cases n with
      | zero =>
        simp only [Finset.Icc_eq_empty_of_lt (by omega : 1 > 0), Finset.sum_empty, zero_add,
          witnessV1_zero, mul_zero]
        have h2C : 2 * C ≤ witnessQ - B := by linarith [hq_bds.1]
        rw [mul_comm (1 - witnessXf 1) (witnessQ - B)]
        exact hC_mul.trans (mul_le_mul_of_nonneg_right h2C (sub_nonneg.mpr hxf1))
      | succ k =>
        have hsplit : Finset.Icc 1 (k + 1) = insert 1 (Finset.Icc 2 (k + 1)) := by
          ext j; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hsplit, Finset.sum_insert (by simp), show k + 1 + 1 - 1 = k + 1 by omega, pow_one]
        have hq_pos : 0 < witnessQ := by linarith [hq_bds.1]
        have h1q : 0 ≤ 1 - witnessQ := by linarith [hq_bds.2]
        have h_tail : ∑ j ∈ Finset.Icc 2 (k + 1),
            witnessQ ^ j * (1 - witnessQ) * witnessV1 (k + 1 + 1 - j) ≤
            (∑ j ∈ Finset.Icc 2 (k + 1), witnessQ ^ j * (1 - witnessQ)) *
              (1 - witnessXf (k + 2)) := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
            (h_bd_k _ (by rw [Finset.mem_Icc] at hj; omega))
              (mul_nonneg (pow_nonneg hq_pos.le j) h1q)
        have h_vk := mul_le_mul_of_nonneg_left (h_bd_k (k + 1) le_rfl) hcfl
        have hsum_q := geom_tail_sum_eq witnessQ k
        have hq_tail : ∑ j ∈ Finset.Icc 2 (k + 1), witnessQ ^ j * (1 - witnessQ) ≤
            witnessQ ^ 2 := by linarith [pow_nonneg hq_pos.le (k + 2)]
        have hk2 : k + 1 + 1 = k + 2 := by omega
        rw [hk2] at hC_mul ⊢
        nlinarith [sub_nonneg.mpr hxf1, hCB, hB_neg]

/-- **Unconditional all-time-steps joint-hypothesis witness** instantiating `correctedCN_nonneg`,
`correctedCN_pos_interior`, and `correctedCN_antitone_space` on `equalDriftParams` with `M = 2`,
strictly decaying positive free boundary `xf n = (99 / 100) ^ n`, and recursively solved
`v : ℕ → ℕ → ℝ`. -/
theorem correctedCN_witness :
    ∃ (g : CNGrid) (α : ℝ) (xf : ℕ → ℝ) (v : ℕ → ℕ → ℝ),
      g.M = 2 ∧ 0 < α ∧ α < 1 ∧ (∀ n, 0 < xf n) ∧ (∀ n, xf n ≤ 1) ∧
      (∀ n, 1 ≤ n → xf n < 1) ∧ (∀ n, xf (n + 1) ≤ xf n) ∧
      (∀ m ≤ g.M, 0 ≤ v 0 m) ∧ (∀ m, m + 1 ≤ g.M → v 0 (m + 1) ≤ v 0 m) ∧
      (∀ n, v n 0 = 1 - xf n) ∧ (∀ n, v (n + 1) 1 ≤ v (n + 1) 0) ∧ (∀ n, v n g.M = 0) ∧
      (∀ n, g.Δy * |equalDriftParams.r - equalDriftParams.σ ^ 2 / 2 +
        (xf (n + 1) - xf n) / (g.Δτ * xf n)| ≤ equalDriftParams.σ ^ 2) ∧
      (0 ≤ Real.exp (-(α / (1 - α)) * g.Δτ) *
        (1 - Real.exp (-(α / (1 - α)) * g.Δτ)) + coeffB equalDriftParams α g.Δy g.Δτ) ∧
      (∀ n m, 1 ≤ m → m ≤ g.M - 1 →
        correctedCNWeightedLHS α g.Δτ v n m =
          cnWeightedRHS equalDriftParams α g.Δy g.Δτ (xf n) (xf (n + 1)) v n m) ∧
      (∀ n m, m ≤ g.M → 0 ≤ v n m) ∧ (∀ n m, m + 1 ≤ g.M → v n (m + 1) ≤ v n m) ∧
      (∀ n m, 1 ≤ m → m ≤ g.M - 1 → 0 < v (n + 1) m) := by
  let g := witnessGrid; let α : ℝ := 1 / 2; let xf := witnessXf
  let v : ℕ → ℕ → ℝ := fun n m ↦ if m = 0 then 1 - xf n else if m = 1 then witnessV1 n else 0
  have hα0 : 0 < α := by norm_num [α]
  have hα1 : α < 1 := by norm_num [α]
  have hxf_pos : ∀ n, 0 < xf n := fun n ↦ pow_pos (by norm_num) n
  have hxf_le : ∀ n, xf n ≤ 1 := fun n ↦ pow_le_one₀ (by norm_num) (by norm_num)
  have hxf_lt : ∀ n, 1 ≤ n → xf n < 1 :=
    fun n hn ↦ pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have hxf_anti : ∀ n, xf (n + 1) ≤ xf n := fun n ↦ witnessXf_antitone_le (Nat.le_succ n)
  have hv_init : ∀ m ≤ g.M, 0 ≤ v 0 m := fun m _ ↦ by
    dsimp only [v, xf, witnessXf]; rw [witnessV1_zero]; split_ifs <;> norm_num
  have hv_init_anti : ∀ m, m + 1 ≤ g.M → v 0 (m + 1) ≤ v 0 m := fun m _ ↦ by
    dsimp only [v, xf, witnessXf]; rw [witnessV1_zero]; split_ifs <;> norm_num
  have hv_bdry0 : ∀ n, v n 0 = 1 - xf n := fun n ↦ by simp [v]
  have hv_bdryM : ∀ n, v n g.M = 0 := fun n ↦ by simp [v, g, witnessGrid]
  have hrat : ∀ n, (xf (n + 1) - xf n) / ((1 / 2) * xf n) = -(1 / 50 : ℝ) := fun n ↦ by
    dsimp only [xf, witnessXf]; rw [pow_succ]; field_simp [(hxf_pos n).ne']; norm_num
  have hstep : ∀ n, g.Δy * |equalDriftParams.r - equalDriftParams.σ ^ 2 / 2 +
      (xf (n + 1) - xf n) / (g.Δτ * xf n)| ≤ equalDriftParams.σ ^ 2 := fun n ↦ by
    rw [witnessGrid_Δy, witnessGrid_Δτ, hrat n]
    simp only [equalDriftParams_r, equalDriftParams_σ]; norm_num
  obtain ⟨hcfl_w, hqB_pos⟩ := witness_cfl_and_qB
  have hcfl : 0 ≤ Real.exp (-(α / (1 - α)) * g.Δτ) *
      (1 - Real.exp (-(α / (1 - α)) * g.Δτ)) + coeffB equalDriftParams α g.Δy g.Δτ := by
    rw [witnessGrid_Δy, witnessGrid_Δτ]; exact hcfl_w
  have hscheme : ∀ n m, 1 ≤ m → m ≤ g.M - 1 →
      correctedCNWeightedLHS α g.Δτ v n m =
        cnWeightedRHS equalDriftParams α g.Δy g.Δτ (xf n) (xf (n + 1)) v n m := by
    intro n m _ _; obtain rfl : m = 1 := by have : g.M = 2 := rfl; omega
    rw [correctedCNWeightedLHS_eq_sub_history, cnWeightedRHS_def]
    have hsum_eq : ∑ j ∈ Finset.Icc 1 n,
        Real.exp (-(α / (1 - α)) * g.Δτ) ^ j *
          (1 - Real.exp (-(α / (1 - α)) * g.Δτ)) * v (n + 1 - j) 1 =
        (Finset.Icc 1 n).attach.sum (fun x ↦
          witnessQ ^ x.1 * (1 - witnessQ) * witnessV1 (n + 1 - x.1)) := by
      rw [Finset.sum_attach (Finset.Icc 1 n) fun j ↦
        witnessQ ^ j * (1 - witnessQ) * witnessV1 (n + 1 - j)]
      rw [witnessGrid_Δτ]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [v, α, witnessQ]
    set rhs := (∑ x ∈ (Finset.Icc 1 n).attach,
        witnessQ ^ x.1 * (1 - witnessQ) * witnessV1 (n + 1 - x.1) +
      coeffB equalDriftParams (1 / 2) 1 (1 / 2) * witnessV1 n +
      coeffC equalDriftParams (1 / 2) 1 (1 / 2) (witnessXf n) (witnessXf (n + 1)) *
        ((1 - witnessXf (n + 1)) + (1 - witnessXf n))) /
      (witnessQ - coeffB equalDriftParams (1 / 2) 1 (1 / 2))
    have hw_def : witnessV1 (n + 1) = rhs := witnessV1.eq_2 n
    have hq_eq : Real.exp (-(α / (1 - α)) * (1 / 2)) = witnessQ := rfl
    simp only [v] at hsum_eq ⊢
    rw [hsum_eq, hw_def, witnessV1_zero, witnessGrid_Δy, witnessGrid_Δτ, hq_eq]
    simp only [one_ne_zero, ↓reduceIte, Nat.reduceAdd, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
    dsimp only [rhs, α, xf]
    field_simp [hqB_pos.ne']
    ring
  have hv_nn := correctedCN_nonneg equalDriftParams g hα0 hα1 xf hxf_pos hxf_le v
    hv_init hv_bdry0 hv_bdryM hstep hcfl hscheme
  have hv_bdry1 : ∀ n, v (n + 1) 1 ≤ v (n + 1) 0 := fun n ↦ by
    simpa [v] using witnessV1_le hstep (n + 1)
  have hrat4 : ∀ n, (xf (n + 1) - xf n) / (4 * 1 * (1 / 2) * xf n) = -(1 / 200 : ℝ) :=
      fun n ↦ by
    have h := hrat n
    rw [div_eq_iff (mul_ne_zero (by norm_num) (hxf_pos n).ne')] at h
    rw [div_eq_iff (mul_ne_zero (by norm_num) (hxf_pos n).ne')]
    linarith
  have hA : ∀ n, 0 < coeffA equalDriftParams α g.Δy g.Δτ (xf n) (xf (n + 1)) := fun n ↦ by
    rw [coeffA_def, witnessGrid_Δy, witnessGrid_Δτ]
    refine mul_pos (schemeWeight_pos hα0 hα1 (by norm_num)) ?_
    rw [hrat4 n]; simp only [equalDriftParams_σ, equalDriftParams_r]; norm_num
  have hC : ∀ n, 0 < coeffC equalDriftParams α g.Δy g.Δτ (xf n) (xf (n + 1)) := fun n ↦ by
    rw [coeffC_def, witnessGrid_Δy, witnessGrid_Δτ]
    refine mul_pos (schemeWeight_pos hα0 hα1 (by norm_num)) ?_
    rw [hrat4 n]; simp only [equalDriftParams_σ, equalDriftParams_r]; norm_num
  have hv_pos_int : ∀ n m, 1 ≤ m → m ≤ g.M - 1 → 0 < v (n + 1) m := fun n ↦
    correctedCN_pos_interior equalDriftParams g hα0 hα1 xf hxf_pos hxf_le hxf_anti v
      hv_init hv_bdry0 hv_bdryM hstep hcfl hscheme n (hA n) (hC n)
      (Or.inl (hxf_lt (n + 1) (by omega)))
  exact ⟨g, α, xf, v, rfl, hα0, hα1, hxf_pos, hxf_le, hxf_lt, hxf_anti,
    hv_init, hv_init_anti, hv_bdry0, hv_bdry1, hv_bdryM, hstep, hcfl, hscheme, hv_nn,
    correctedCN_antitone_space equalDriftParams g hα0 hα1 xf hxf_pos hxf_le v
      hv_init hv_init_anti hv_bdry0 hv_bdry1 hv_bdryM hstep hcfl hscheme,
    hv_pos_int⟩

/-! ### 4. Coupled `n = 0` Boundary Disproofs for Theorem 3.2 at Small `Δy` -/

/-- **Coupled `n = 0` disproof of Theorem 3.2 (consistent CF boundary operator)**:
for any `p : BlackScholesParams`, fractional order `α ∈ (0, 1)`, and small step sizes satisfying
`2 * p.r * Δy < p.σ ^ 2`, `2 * Δτ ≤ 1 - α`, and `Δτ * p.σ ^ 2 ≤ Δy ^ 2`, there exists NO pair
`(v, Xf)` starting from `v Δy 0 = 0`, `Xf 0 = 1` with `0 < Xf Δτ ≤ 1`, `0 ≤ v Δy Δτ`, and
`boundarySchemeResidual p α Δy Δτ v Xf 0 = 0`. -/
theorem coupledBdry_n0_no_pos_solution (p : BlackScholesParams) {α Δy Δτ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hΔy : 0 < Δy) (hΔτ : 0 < Δτ)
    (hr_dy : 2 * p.r * Δy < p.σ ^ 2) (hdt_alpha : 2 * Δτ ≤ 1 - α)
    (hdt_dy : Δτ * p.σ ^ 2 ≤ Δy ^ 2) :
    ¬ ∃ (v : ℝ → ℝ → ℝ) (Xf : ℝ → ℝ),
      v Δy 0 = 0 ∧ Xf 0 = 1 ∧ 0 < Xf Δτ ∧ Xf Δτ ≤ 1 ∧ 0 ≤ v Δy Δτ ∧
        boundarySchemeResidual p α Δy Δτ v Xf 0 = 0 := by
  rintro ⟨v, Xf, hv0, hxf0, hxf_pos, hxf_le, hv1_nn, hres⟩
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hexp_neg_eq : -(α / (1 - α)) * Δτ = -((α / (1 - α)) * Δτ) := by ring
  have hexp_ne : Real.exp ((α / (1 - α)) * Δτ) ≠ 0 := (Real.exp_pos _).ne'
  have hcf_eval : cfQuadrature α Δτ (fun s ↦ 1 - Xf s) 1 =
      ((1 - Real.exp (-(α / (1 - α)) * Δτ)) / (Δτ * α)) * (1 - Xf Δτ) := by
    rw [cfQuadrature_def]
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self,
      Nat.cast_one, Nat.cast_zero, zero_mul, hxf0, sub_self, sub_zero, mul_one]
    have h11 : ((1 + 1 - 1 : ℕ) : ℝ) * Δτ = Δτ := by norm_num
    rw [h11, hexp_neg_eq, Real.exp_neg]
    field_simp [hΔτ.ne', hα0.ne', hexp_ne]
  have hker_le : (1 - Real.exp (-(α / (1 - α)) * Δτ)) / (Δτ * α) ≤ 1 / (1 - α) := by
    have h1 : 1 - Real.exp (-(α / (1 - α)) * Δτ) ≤ (α / (1 - α)) * Δτ := by
      rw [hexp_neg_eq]
      linarith [Real.add_one_le_exp (-((α / (1 - α)) * Δτ))]
    calc (1 - Real.exp (-(α / (1 - α)) * Δτ)) / (Δτ * α)
        ≤ ((α / (1 - α)) * Δτ) / (Δτ * α) :=
          div_le_div_of_nonneg_right h1 (mul_pos hΔτ hα0).le
      _ = 1 / (1 - α) := by field_simp [hΔτ.ne', hα0.ne', h1α.ne']
  have hcf_le : cfQuadrature α Δτ (fun s ↦ 1 - Xf s) 1 ≤ (1 - Xf Δτ) / (1 - α) := by
    rw [hcf_eval]
    calc ((1 - Real.exp (-(α / (1 - α)) * Δτ)) / (Δτ * α)) * (1 - Xf Δτ)
        ≤ (1 / (1 - α)) * (1 - Xf Δτ) :=
          mul_le_mul_of_nonneg_right hker_le (sub_nonneg.mpr hxf_le)
      _ = (1 - Xf Δτ) / (1 - α) := by ring
  have hdiff_le : -(1 / 2) * p.σ ^ 2 *
      (((v Δy Δτ - (1 - Xf Δτ) + Δy * Xf Δτ) / Δy ^ 2) + (Δy / Δy ^ 2)) ≤
      (p.σ ^ 2 / (2 * Δy ^ 2)) * (1 - Xf Δτ) -
        (p.σ ^ 2 / (2 * Δy)) * (Xf Δτ + 1) := by
    have hv_drop : (0 : ℝ) ≤ (p.σ ^ 2 / (2 * Δy ^ 2)) * v Δy Δτ :=
      mul_nonneg (div_nonneg (sq_nonneg p.σ) (by positivity)) hv1_nn
    have hid : -(1 / 2 : ℝ) * p.σ ^ 2 *
          ((v Δy Δτ - (1 - Xf Δτ) + Δy * Xf Δτ) / Δy ^ 2 + Δy / Δy ^ 2) =
        (p.σ ^ 2 / (2 * Δy ^ 2)) * (1 - Xf Δτ) - (p.σ ^ 2 / (2 * Δy)) * (Xf Δτ + 1) -
          (p.σ ^ 2 / (2 * Δy ^ 2)) * v Δy Δτ := by
      field_simp [hΔy.ne']; ring
    linarith
  have hcoeff_nonpos : 1 / (1 - α) + p.σ ^ 2 / (2 * Δy ^ 2) - 1 / Δτ ≤ 0 := by
    have h1 : 1 / (1 - α) ≤ 1 / (2 * Δτ) := one_div_le_one_div_of_le (by positivity) hdt_alpha
    have h2 : p.σ ^ 2 / (2 * Δy ^ 2) ≤ 1 / (2 * Δτ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith [show (1 / (2 * Δτ) + 1 / (2 * Δτ) - 1 / Δτ : ℝ) = 0 by field_simp [hΔτ.ne']; ring]
  have h1xf_term : (1 - Xf Δτ) / (1 - α) + (p.σ ^ 2 / (2 * Δy ^ 2)) * (1 - Xf Δτ) -
      (1 / Δτ) * (1 - Xf Δτ) ≤ 0 := by
    have hfac := mul_nonpos_of_nonpos_of_nonneg hcoeff_nonpos (sub_nonneg.mpr hxf_le)
    linarith [show (1 - Xf Δτ) / (1 - α) + (p.σ ^ 2 / (2 * Δy ^ 2)) * (1 - Xf Δτ) -
        (1 / Δτ) * (1 - Xf Δτ) =
        (1 / (1 - α) + p.σ ^ 2 / (2 * Δy ^ 2) - 1 / Δτ) * (1 - Xf Δτ) by ring]
  have hdrift_neg : -(p.σ ^ 2 / (2 * Δy)) * (Xf Δτ + 1) + p.r < 0 := by
    have h1 : p.σ ^ 2 / (2 * Δy) < (p.σ ^ 2 / (2 * Δy)) * (Xf Δτ + 1) := by
      nlinarith [div_pos (sq_pos_of_pos p.hσ) (mul_pos two_pos hΔy)]
    have h2 : p.r < p.σ ^ 2 / (2 * Δy) := by
      rw [lt_div_iff₀ (mul_pos two_pos hΔy)]
      linarith
    linarith
  have hmid_neg : -(p.σ ^ 2 / 2) * ((Xf Δτ + 1) / 2) < 0 := by
    nlinarith [sq_pos_of_pos p.hσ]
  have hres_neg : boundarySchemeResidual p α Δy Δτ v Xf 0 < 0 := by
    rw [boundarySchemeResidual_def]
    simp only [Nat.cast_one, one_mul, Nat.cast_zero, zero_mul, hv0, hxf0, sub_self, zero_add,
      mul_one]
    have h_diff_xf : (Xf Δτ - 1) / Δτ = -(1 / Δτ) * (1 - Xf Δτ) := by
      field_simp [hΔτ.ne']; ring
    rw [h_diff_xf]
    linarith [hcf_le, hdiff_le, h1xf_term, hdrift_neg, hmid_neg]
  linarith

/-- **Coupled `n = 0` disproof of Theorem 3.2 (consistent ghost-eliminated update)**:
for any `p : BlackScholesParams` and step sizes `Δy, Δτ > 0` satisfying
`Δy * (p.r - p.σ ^ 2 / 2) < p.σ ^ 2` and `Δτ * p.σ ^ 2 * (Δy + 1) < 2 * Δy ^ 2`, there exists NO
solution `(v11, xf1)` with `0 ≤ v11` and `xf1 ≤ 1` to the `n = 0` consistent ghost-elimination
equation with `v(Δy, 0) = 0` and `X_f(0) = 1`. -/
theorem ghostElimination_n0_no_pos_solution (p : BlackScholesParams) {Δy Δτ : ℝ}
    (hΔy : 0 < Δy) (hΔτ : 0 < Δτ)
    (hsmall : Δy * (p.r - p.σ ^ 2 / 2) < p.σ ^ 2)
    (hcfl_den : Δτ * p.σ ^ 2 * (Δy + 1) < 2 * Δy ^ 2) :
    ¬ ∃ (v11 xf1 : ℝ), 0 ≤ v11 ∧ xf1 ≤ 1 ∧
      v11 = (2 * Δy ^ 2 / p.σ ^ 2) * (-(p.σ ^ 2 / 2) + (xf1 - 1) / Δτ + p.r) -
        (Δy + 1) * (xf1 + 1) + 2 := by
  rintro ⟨v11, xf1, hv11, hxf1, heq⟩
  have hσ2 : 0 < p.σ ^ 2 := sq_pos_of_pos p.hσ
  have hid :
      (2 * Δy ^ 2 / p.σ ^ 2) * (-(p.σ ^ 2 / 2) + (xf1 - 1) / Δτ + p.r) -
          (Δy + 1) * (xf1 + 1) + 2 =
        (2 * Δy ^ 2 / (p.σ ^ 2 * Δτ) - (Δy + 1)) * (xf1 - 1) +
          Δy * (2 * Δy * (p.r - p.σ ^ 2 / 2) / p.σ ^ 2 - 2) := by
    field_simp [hσ2.ne', hΔτ.ne']; ring
  have hcoef_pos : 0 < 2 * Δy ^ 2 / (p.σ ^ 2 * Δτ) - (Δy + 1) := by
    rw [sub_pos, lt_div_iff₀ (mul_pos hσ2 hΔτ)]
    linarith
  have hterm1 : (2 * Δy ^ 2 / (p.σ ^ 2 * Δτ) - (Δy + 1)) * (xf1 - 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hcoef_pos.le (sub_nonpos.mpr hxf1)
  have hterm2_fac : 2 * Δy * (p.r - p.σ ^ 2 / 2) / p.σ ^ 2 - 2 < 0 := by
    rw [sub_neg, div_lt_iff₀ hσ2]
    linarith
  have hterm2 : Δy * (2 * Δy * (p.r - p.σ ^ 2 / 2) / p.σ ^ 2 - 2) < 0 :=
    mul_neg_of_pos_of_neg hΔy hterm2_fac
  linarith

/-- **Coupled `n = 0` disproof of Theorem 3.2 (printed `\eqref{ax1}`, line 456)**:
for any `p : BlackScholesParams` and step sizes `Δy, Δτ > 0` satisfying
`Δy * (p.σ ^ 2 / 2 - p.r) < p.σ ^ 2` and `Δτ * p.σ ^ 2 * (Δy + 1) < 2 * Δy ^ 2`, there exists NO
solution `(v11, xf1)` with `0 ≤ v11` and `xf1 ≤ 1` to printed `\eqref{ax1}` with `v(Δy, 0) = 0`
and `X_f(0) = 1`. -/
theorem printedAx1_n0_no_pos_solution (p : BlackScholesParams) {Δy Δτ : ℝ}
    (hΔy : 0 < Δy) (hΔτ : 0 < Δτ)
    (hsmall : Δy * (p.σ ^ 2 / 2 - p.r) < p.σ ^ 2)
    (hcfl_den : Δτ * p.σ ^ 2 * (Δy + 1) < 2 * Δy ^ 2) :
    ¬ ∃ (v11 xf1 : ℝ), 0 ≤ v11 ∧ xf1 ≤ 1 ∧
      v11 = (2 * Δy ^ 2 / p.σ ^ 2) * (p.σ ^ 2 / 2 + (xf1 - 1) / Δτ - p.r) -
        (Δy + 1) * (xf1 + 1) + 2 := by
  rintro ⟨v11, xf1, hv11, hxf1, heq⟩
  have hσ2 : 0 < p.σ ^ 2 := sq_pos_of_pos p.hσ
  have hid :
      (2 * Δy ^ 2 / p.σ ^ 2) * (p.σ ^ 2 / 2 + (xf1 - 1) / Δτ - p.r) -
          (Δy + 1) * (xf1 + 1) + 2 =
        (2 * Δy ^ 2 / (p.σ ^ 2 * Δτ) - (Δy + 1)) * (xf1 - 1) +
          Δy * (2 * Δy * (p.σ ^ 2 / 2 - p.r) / p.σ ^ 2 - 2) := by
    field_simp [hσ2.ne', hΔτ.ne']; ring
  have hcoef_pos : 0 < 2 * Δy ^ 2 / (p.σ ^ 2 * Δτ) - (Δy + 1) := by
    rw [sub_pos, lt_div_iff₀ (mul_pos hσ2 hΔτ)]
    linarith
  have hterm1 : (2 * Δy ^ 2 / (p.σ ^ 2 * Δτ) - (Δy + 1)) * (xf1 - 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hcoef_pos.le (sub_nonpos.mpr hxf1)
  have hterm2_fac : 2 * Δy * (p.σ ^ 2 / 2 - p.r) / p.σ ^ 2 - 2 < 0 := by
    rw [sub_neg, div_lt_iff₀ hσ2]
    linarith
  have hterm2 : Δy * (2 * Δy * (p.σ ^ 2 / 2 - p.r) / p.σ ^ 2 - 2) < 0 :=
    mul_neg_of_pos_of_neg hΔy hterm2_fac
  linarith

private lemma coupled_n0_hcfl_of_19_20_1_10_1_50 (p : BlackScholesParams)
    (hB_bound : p.σ ^ 2 / (1 / 10 : ℝ) ^ 2 + p.r ≤ 41 / 10) :
    0 ≤ Real.exp (-((19 / 20 : ℝ) / (1 - 19 / 20)) * (1 / 50)) *
        (1 - Real.exp (-((19 / 20 : ℝ) / (1 - 19 / 20)) * (1 / 50))) +
      coeffB p (19 / 20) (1 / 10) (1 / 50) := by
  have harg : ((19 / 20 : ℝ) / (1 - 19 / 20)) * (1 / 50) = 19 / 50 := by norm_num
  have hexp_pos : Real.exp ((19 / 50 : ℝ)) ≥ 69 / 50 := by
    linarith [Real.add_one_le_exp (19 / 50 : ℝ)]
  have hexp_neg_ge : Real.exp (-(19 / 50 : ℝ)) ≥ 31 / 50 := by
    linarith [Real.add_one_le_exp (-(19 / 50 : ℝ))]
  have hexp_neg_le : Real.exp (-(19 / 50 : ℝ)) ≤ 50 / 69 := by
    rw [Real.exp_neg]
    exact (inv_le_iff_one_le_mul₀ (by positivity)).mpr (by linarith)
  have hq_prod :
      (589 / 3450 : ℝ) ≤ Real.exp (-(19 / 50 : ℝ)) * (1 - Real.exp (-(19 / 50 : ℝ))) := by
    have h1 : (19 / 69 : ℝ) ≤ 1 - Real.exp (-(19 / 50 : ℝ)) := by linarith
    nlinarith
  have hsw_le : schemeWeight (19 / 20) (1 / 50) ≤ 1 / 20 := by
    rw [schemeWeight_def, harg]
    have hexp_sub : (19 / 50 : ℝ) ≤ Real.exp (19 / 50) - 1 := by linarith
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hsw_pos : 0 < schemeWeight (19 / 20) (1 / 50) :=
    schemeWeight_pos (by norm_num) (by norm_num) (by norm_num)
  have hB_ge : -(41 / 400 : ℝ) ≤ coeffB p (19 / 20) (1 / 10) (1 / 50) := by
    rw [coeffB_def]
    have hprod : (schemeWeight (19 / 20) (1 / 50) / 2) * (p.σ ^ 2 / (1 / 10 : ℝ) ^ 2 + p.r) ≤
        ((1 / 20 : ℝ) / 2) * (41 / 10) :=
      mul_le_mul (by linarith) hB_bound
        (add_nonneg (div_nonneg (sq_nonneg p.σ) (by norm_num)) p.hr) (by norm_num)
    linarith
  have hq_eq : -((19 / 20 : ℝ) / (1 - 19 / 20)) * (1 / 50) = -(19 / 50 : ℝ) := by norm_num
  rw [hq_eq]
  linarith

/-- **Standing-hypothesis non-vacuity and joint coupled `n = 0` disproof witness** instantiating
Lemma 3.1 (`\eqref{post}`), `hcfl_den`, `hcfl` (`0 ≤ q * (1 - q) + coeffB`), and all three
coupled `n = 0` non-existence disproofs (`coupledBdry_n0_no_pos_solution`,
`ghostElimination_n0_no_pos_solution`, `printedAx1_n0_no_pos_solution`) on BOTH `equalDriftParams`
(where `r = σ ^ 2 / 2` also holds) and `paperBenchmarkParams`, both at `Δy = 1 / 10`,
`(α, Δτ) = (19 / 20, 1 / 50)` (where `hcfl` holds simultaneously) and at
`(α, Δτ) = (1 / 2, 1 / 200)` (satisfying `\eqref{post}` and `hcfl_den` along with all three
`n = 0` refutations). -/
theorem theorem32_coupled_n0_disproof_witness :
    let α1 : ℝ := 19 / 20
    let α2 : ℝ := 1 / 2
    let dy : ℝ := 1 / 10
    let dt1 : ℝ := 1 / 50
    let dt2 : ℝ := 1 / 200
    (equalDriftParams.r = equalDriftParams.σ ^ 2 / 2) ∧
      (∀ p : BlackScholesParams, p = equalDriftParams ∨ p = paperBenchmarkParams →
        dt1 ≤ dy ^ 2 / (p.r * dy ^ 2 + p.σ ^ 2) ∧
        dt1 * p.σ ^ 2 * (dy + 1) < 2 * dy ^ 2 ∧
        0 ≤ Real.exp (-(α1 / (1 - α1)) * dt1) * (1 - Real.exp (-(α1 / (1 - α1)) * dt1)) +
          coeffB p α1 dy dt1 ∧
        (¬ ∃ (v : ℝ → ℝ → ℝ) (Xf : ℝ → ℝ),
          v dy 0 = 0 ∧ Xf 0 = 1 ∧ 0 < Xf dt1 ∧ Xf dt1 ≤ 1 ∧ 0 ≤ v dy dt1 ∧
            boundarySchemeResidual p α1 dy dt1 v Xf 0 = 0) ∧
        (¬ ∃ (v11 xf1 : ℝ), 0 ≤ v11 ∧ xf1 ≤ 1 ∧
          v11 = (2 * dy ^ 2 / p.σ ^ 2) * (-(p.σ ^ 2 / 2) + (xf1 - 1) / dt1 + p.r) -
            (dy + 1) * (xf1 + 1) + 2) ∧
        (¬ ∃ (v11 xf1 : ℝ), 0 ≤ v11 ∧ xf1 ≤ 1 ∧
          v11 = (2 * dy ^ 2 / p.σ ^ 2) * (p.σ ^ 2 / 2 + (xf1 - 1) / dt1 - p.r) -
            (dy + 1) * (xf1 + 1) + 2)) ∧
      (∀ p : BlackScholesParams, p = equalDriftParams ∨ p = paperBenchmarkParams →
        dt2 ≤ dy ^ 2 / (p.r * dy ^ 2 + p.σ ^ 2) ∧
        dt2 * p.σ ^ 2 * (dy + 1) < 2 * dy ^ 2 ∧
        (¬ ∃ (v : ℝ → ℝ → ℝ) (Xf : ℝ → ℝ),
          v dy 0 = 0 ∧ Xf 0 = 1 ∧ 0 < Xf dt2 ∧ Xf dt2 ≤ 1 ∧ 0 ≤ v dy dt2 ∧
            boundarySchemeResidual p α2 dy dt2 v Xf 0 = 0) ∧
        (¬ ∃ (v11 xf1 : ℝ), 0 ≤ v11 ∧ xf1 ≤ 1 ∧
          v11 = (2 * dy ^ 2 / p.σ ^ 2) * (-(p.σ ^ 2 / 2) + (xf1 - 1) / dt2 + p.r) -
            (dy + 1) * (xf1 + 1) + 2) ∧
        (¬ ∃ (v11 xf1 : ℝ), 0 ≤ v11 ∧ xf1 ≤ 1 ∧
          v11 = (2 * dy ^ 2 / p.σ ^ 2) * (p.σ ^ 2 / 2 + (xf1 - 1) / dt2 - p.r) -
            (dy + 1) * (xf1 + 1) + 2)) := by
  intro α1 α2 dy dt1 dt2
  refine ⟨by simp only [equalDriftParams_r, equalDriftParams_σ]; norm_num, ?_, ?_⟩
  · rintro p (rfl | rfl)
    · refine ⟨by simp only [dt1, dy, equalDriftParams_r, equalDriftParams_σ]; norm_num,
        by simp only [dt1, dy, equalDriftParams_σ]; norm_num,
        coupled_n0_hcfl_of_19_20_1_10_1_50 equalDriftParams
          (by simp only [equalDriftParams_σ, equalDriftParams_r]; norm_num),
        coupledBdry_n0_no_pos_solution equalDriftParams (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by simp only [dy, equalDriftParams_r, equalDriftParams_σ]; norm_num)
          (by norm_num) (by simp only [dt1, dy, equalDriftParams_σ]; norm_num),
        ghostElimination_n0_no_pos_solution equalDriftParams (by norm_num) (by norm_num)
          (by simp only [dy, equalDriftParams_r, equalDriftParams_σ]; norm_num)
          (by simp only [dt1, dy, equalDriftParams_σ]; norm_num),
        printedAx1_n0_no_pos_solution equalDriftParams (by norm_num) (by norm_num)
          (by simp only [dy, equalDriftParams_r, equalDriftParams_σ]; norm_num)
          (by simp only [dt1, dy, equalDriftParams_σ]; norm_num)⟩
    · refine ⟨by simp only [dt1, dy, paperBenchmarkParams_r, paperBenchmarkParams_σ]; norm_num,
        by simp only [dt1, dy, paperBenchmarkParams_σ]; norm_num,
        coupled_n0_hcfl_of_19_20_1_10_1_50 paperBenchmarkParams
          (by simp only [paperBenchmarkParams_σ, paperBenchmarkParams_r]; norm_num),
        coupledBdry_n0_no_pos_solution paperBenchmarkParams (by norm_num) (by norm_num)
          (by norm_num) (by norm_num)
          (by simp only [dy, paperBenchmarkParams_r, paperBenchmarkParams_σ]; norm_num)
          (by norm_num) (by simp only [dt1, dy, paperBenchmarkParams_σ]; norm_num),
        ghostElimination_n0_no_pos_solution paperBenchmarkParams (by norm_num) (by norm_num)
          (by simp only [dy, paperBenchmarkParams_r, paperBenchmarkParams_σ]; norm_num)
          (by simp only [dt1, dy, paperBenchmarkParams_σ]; norm_num),
        printedAx1_n0_no_pos_solution paperBenchmarkParams (by norm_num) (by norm_num)
          (by simp only [dy, paperBenchmarkParams_r, paperBenchmarkParams_σ]; norm_num)
          (by simp only [dt1, dy, paperBenchmarkParams_σ]; norm_num)⟩
  · rintro p (rfl | rfl)
    · refine ⟨by simp only [dt2, dy, equalDriftParams_r, equalDriftParams_σ]; norm_num,
        by simp only [dt2, dy, equalDriftParams_σ]; norm_num,
        coupledBdry_n0_no_pos_solution equalDriftParams (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by simp only [dy, equalDriftParams_r, equalDriftParams_σ]; norm_num)
          (by norm_num) (by simp only [dt2, dy, equalDriftParams_σ]; norm_num),
        ghostElimination_n0_no_pos_solution equalDriftParams (by norm_num) (by norm_num)
          (by simp only [dy, equalDriftParams_r, equalDriftParams_σ]; norm_num)
          (by simp only [dt2, dy, equalDriftParams_σ]; norm_num),
        printedAx1_n0_no_pos_solution equalDriftParams (by norm_num) (by norm_num)
          (by simp only [dy, equalDriftParams_r, equalDriftParams_σ]; norm_num)
          (by simp only [dt2, dy, equalDriftParams_σ]; norm_num)⟩
    · refine ⟨by simp only [dt2, dy, paperBenchmarkParams_r, paperBenchmarkParams_σ]; norm_num,
        by simp only [dt2, dy, paperBenchmarkParams_σ]; norm_num,
        coupledBdry_n0_no_pos_solution paperBenchmarkParams (by norm_num) (by norm_num)
          (by norm_num) (by norm_num)
          (by simp only [dy, paperBenchmarkParams_r, paperBenchmarkParams_σ]; norm_num)
          (by norm_num) (by simp only [dt2, dy, paperBenchmarkParams_σ]; norm_num),
        ghostElimination_n0_no_pos_solution paperBenchmarkParams (by norm_num) (by norm_num)
          (by simp only [dy, paperBenchmarkParams_r, paperBenchmarkParams_σ]; norm_num)
          (by simp only [dt2, dy, paperBenchmarkParams_σ]; norm_num),
        printedAx1_n0_no_pos_solution paperBenchmarkParams (by norm_num) (by norm_num)
          (by simp only [dy, paperBenchmarkParams_r, paperBenchmarkParams_σ]; norm_num)
          (by simp only [dt2, dy, paperBenchmarkParams_σ]; norm_num)⟩

end

end Papers.arxiv_2512_06214
