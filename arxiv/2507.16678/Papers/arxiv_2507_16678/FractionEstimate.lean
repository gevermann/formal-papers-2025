/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni S. Alberti, Damiana Lazzaro,
   Serena Morigi, Luca Ratti, Matteo Santacesaria, "Deep Unfolding Network for Nonlinear
   Multi-Frequency Electrical Impedance Tomography", arXiv:2507.16678v1,
   https://arxiv.org/abs/2507.16678, DOI: https://doi.org/10.1016/j.jcp.2026.115293. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2507_16678.EntropyDuality
public import Papers.arxiv_2507_16678.FractionModel

/-!
# Linear Regularized Fraction Estimate (F-EST)

Formalization of Section 3.2 (Eqs. (27)–(28), lines 509–534) of Alberti, Lazzaro, Morigi,
Ratti, and Santacesaria, *Deep Unfolding Network for Nonlinear Multi-Frequency Electrical
Impedance Tomography* (`arXiv:2507.16678v1`, `arxiv_submission.tex`) under standard Lean axioms.

## Main declarations

* `festAssemble`, `festReducedSpectra`, `festDiffSpectra`, `festShiftedSigma`: reduced fraction
  matrix assembly `[1_N - ∑_{j≥2} f_j, F_bar]`, simplex feasibility characterizations, and
  background-subtracted tissue spectra.
* `festFunctional`, `festFunctional_eq_trace`, `festUntracedMatrix`,
  `festUntracedMatrix_overlap_ne_smul_one`: regularized F-EST quadratic functional, trace-repaired
  matrix expansion, and concrete counterexample on `overlapSpectraMatrix`.
* `festCoeffMatrix`, `posDef_festCoeffMatrix`, `isUnit_festCoeffMatrix`, `festGrad`,
  `hasFDerivAt_festFunctional`, `festSolution`, `festGrad_eq_zero_iff_eq_festSolution`,
  `festGrad_eq_zero_iff_col_mulVec`, `isLeast_festFunctional_festSolution`,
  `existsUnique_isMinOn_festFunctional`, `festAssemble_overlap_solution_mem_fracSetInterior`:
  first-order optimality system, closed-form unique global minimizer, and interior feasibility
  witness.

## Source correspondence

Formalization of `arxiv_submission.tex` (`arXiv:2507.16678v1`), Section 3.2 (Eqs. (27)–(28),
lines 509–534). See `README.md` (`## Formalization Notes`) for notes on the omitted matrix trace
in the quadratic expansion and the tissue-indexing / background-subtraction convention for
`\bar{\mathbf{E}}`.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2507_16678

open Matrix Set
open scoped BigOperators Matrix

/-! ### 4. Section 3.2 Fraction Estimate (F-EST) and Trace Erratum Witness -/

section FractionEstimate

/-- Reconstruct full `N × (T_red + 1)` fraction matrix `[1_N - ∑_{j≥1} f_j, F_bar]` from reduced
inclusion fractions `F_bar : Matrix (Fin N) (Fin T_red) ℝ`. -/
def festAssemble {N T_red : ℕ} (F_bar : Matrix (Fin N) (Fin T_red) ℝ) :
    Matrix (Fin N) (Fin (T_red + 1)) ℝ :=
  Matrix.of fun n k ↦ Fin.cases (1 - ∑ j, F_bar n j) (fun j ↦ F_bar n j) k

lemma festAssemble_def {N T_red : ℕ} (F_bar : Matrix (Fin N) (Fin T_red) ℝ) :
    festAssemble F_bar =
      Matrix.of fun n k ↦ Fin.cases (1 - ∑ j, F_bar n j) (fun j ↦ F_bar n j) k := rfl

@[simp, grind =]
lemma festAssemble_zero {N T_red : ℕ} (F_bar : Matrix (Fin N) (Fin T_red) ℝ) (n : Fin N) :
    festAssemble F_bar n 0 = 1 - ∑ j, F_bar n j := rfl

@[simp, grind =]
lemma festAssemble_succ {N T_red : ℕ} (F_bar : Matrix (Fin N) (Fin T_red) ℝ)
    (n : Fin N) (j : Fin T_red) :
    festAssemble F_bar n j.succ = F_bar n j := rfl

/-- Every row of `festAssemble F_bar` unconditionally sums to `1`. -/
theorem sum_festAssemble_row {N T_red : ℕ} (F_bar : Matrix (Fin N) (Fin T_red) ℝ) (n : Fin N) :
    ∑ k : Fin (T_red + 1), festAssemble F_bar n k = 1 := by
  rw [Fin.sum_univ_succ]
  simp [festAssemble_zero, festAssemble_succ]

/-- Characterization of `festAssemble F_bar ∈ fracSet N (T_red + 1)` in terms of `F_bar`. -/
theorem festAssemble_mem_fracSet_iff {N T_red : ℕ} (F_bar : Matrix (Fin N) (Fin T_red) ℝ) :
    festAssemble F_bar ∈ fracSet N (T_red + 1) ↔
      (∀ n j, 0 ≤ F_bar n j) ∧ ∀ n, ∑ j, F_bar n j ≤ 1 := by
  simp only [mem_fracSet_iff, sum_festAssemble_row, implies_true, and_true]
  constructor
  · intro h
    exact ⟨fun n j ↦ by simpa using h n j.succ, fun n ↦ sub_nonneg.mp (h n 0)⟩
  · rintro ⟨hnonneg, hle⟩ n k
    refine Fin.cases ?_ ?_ k
    · exact sub_nonneg.mpr (hle n)
    · intro j
      exact hnonneg n j

/-- Characterization of `festAssemble F_bar ∈ fracSetInterior N (T_red + 1)` in terms of `F_bar`.
-/
theorem festAssemble_mem_fracSetInterior_iff {N T_red : ℕ}
    (F_bar : Matrix (Fin N) (Fin T_red) ℝ) :
    festAssemble F_bar ∈ fracSetInterior N (T_red + 1) ↔
      (∀ n j, 0 < F_bar n j) ∧ ∀ n, ∑ j, F_bar n j < 1 := by
  simp only [mem_fracSetInterior_iff, sum_festAssemble_row, implies_true, and_true]
  constructor
  · intro h
    exact ⟨fun n j ↦ by simpa using h n j.succ, fun n ↦ sub_pos.mp (h n 0)⟩
  · rintro ⟨hpos, hlt⟩ n k
    refine Fin.cases ?_ ?_ k
    · exact sub_pos.mpr (hlt n)
    · intro j
      exact hpos n j

/-- Submatrix of inclusion tissue spectra `E_{j.succ, i}` (`j = 1, ..., T_red`, `i = 1, ..., M`).
-/
def festReducedSpectra {T_red M : ℕ} (E : Matrix (Fin (T_red + 1)) (Fin M) ℝ) :
    Matrix (Fin T_red) (Fin M) ℝ :=
  Matrix.of fun j i ↦ E j.succ i

@[simp, grind =]
lemma festReducedSpectra_apply {T_red M : ℕ} (E : Matrix (Fin (T_red + 1)) (Fin M) ℝ)
    (j : Fin T_red) (i : Fin M) : festReducedSpectra E j i = E j.succ i := rfl

/-- Background-subtracted spectra matrix `E_bar_{j, i} = E_{j.succ, i} - E_{0, i}`. -/
def festDiffSpectra {T_red M : ℕ} (E : Matrix (Fin (T_red + 1)) (Fin M) ℝ) :
    Matrix (Fin T_red) (Fin M) ℝ :=
  Matrix.of fun j i ↦ E j.succ i - E 0 i

@[simp, grind =]
lemma festDiffSpectra_apply {T_red M : ℕ} (E : Matrix (Fin (T_red + 1)) (Fin M) ℝ)
    (j : Fin T_red) (i : Fin M) : festDiffSpectra E j i = E j.succ i - E 0 i := rfl

/-- Background-shifted NOSER conductivity matrix `Σ_{n, i} = σ_{n, i} - ε_{bg, i}`. -/
def festShiftedSigma {N M : ℕ} (sigma : Matrix (Fin N) (Fin M) ℝ) (ε_bg : Fin M → ℝ) :
    Matrix (Fin N) (Fin M) ℝ :=
  Matrix.of fun n i ↦ sigma n i - ε_bg i

@[simp, grind =]
lemma festShiftedSigma_apply {N M : ℕ} (sigma : Matrix (Fin N) (Fin M) ℝ) (ε_bg : Fin M → ℝ)
    (n : Fin N) (i : Fin M) : festShiftedSigma sigma ε_bg n i = sigma n i - ε_bg i := rfl

/-- Exact elimination of the background tissue fraction:
`(festAssemble F_bar * E) n i - E 0 i = (F_bar * festDiffSpectra E) n i`. -/
theorem festAssemble_mul_spectra_sub_bg {N T_red M : ℕ}
    (F_bar : Matrix (Fin N) (Fin T_red) ℝ) (E : Matrix (Fin (T_red + 1)) (Fin M) ℝ)
    (n : Fin N) (i : Fin M) :
    (festAssemble F_bar * E) n i - E 0 i = (F_bar * festDiffSpectra E) n i := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, festAssemble_zero, festAssemble_succ,
    festDiffSpectra_apply, sub_mul, one_mul, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
  ring

/-- Regularized F-EST quadratic functional
`𝒥_{F_bar}(F_bar) = (1 / 2) ‖F_bar E_bar - Σ‖_F² + (λ / 2) ‖F_bar‖_F²`. -/
def festFunctional {N T_red M : ℕ} (E_bar : Matrix (Fin T_red) (Fin M) ℝ)
    (Sigma_mat : Matrix (Fin N) (Fin M) ℝ) (lam : ℝ)
    (F_bar : Matrix (Fin N) (Fin T_red) ℝ) : ℝ :=
  (1 / 2 : ℝ) * matInner (F_bar * E_bar - Sigma_mat) (F_bar * E_bar - Sigma_mat) +
    (lam / 2) * matInner F_bar F_bar

lemma festFunctional_def {N T_red M : ℕ} (E_bar : Matrix (Fin T_red) (Fin M) ℝ)
    (Sigma_mat : Matrix (Fin N) (Fin M) ℝ) (lam : ℝ)
    (F_bar : Matrix (Fin N) (Fin T_red) ℝ) :
    festFunctional E_bar Sigma_mat lam F_bar =
      (1 / 2 : ℝ) * matInner (F_bar * E_bar - Sigma_mat) (F_bar * E_bar - Sigma_mat) +
        (lam / 2) * matInner F_bar F_bar := rfl

@[simp, grind =]
lemma festFunctional_apply {N T_red M : ℕ} (E_bar : Matrix (Fin T_red) (Fin M) ℝ)
    (Sigma_mat : Matrix (Fin N) (Fin M) ℝ) (lam : ℝ)
    (F_bar : Matrix (Fin N) (Fin T_red) ℝ) :
    festFunctional E_bar Sigma_mat lam F_bar =
      (1 / 2 : ℝ) * matInner (F_bar * E_bar - Sigma_mat) (F_bar * E_bar - Sigma_mat) +
        (lam / 2) * matInner F_bar F_bar := rfl

private lemma matInner_eq_trace_transpose_mul {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    matInner A B = Matrix.trace (Aᵀ * B) := by
  simp only [matInner_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]

/-- **Trace-repaired quadratic expansion of `festFunctional`**:
`𝒥_{F_bar}(F_bar) = (1 / 2) tr(E_barᵀ F_barᵀ F_bar E_bar - 2 Σᵀ F_bar E_bar + Σᵀ Σ)`
`+ (λ / 2) tr(F_barᵀ F_bar)`. -/
theorem festFunctional_eq_trace {N T_red M : ℕ} (E_bar : Matrix (Fin T_red) (Fin M) ℝ)
    (Sigma_mat : Matrix (Fin N) (Fin M) ℝ) (lam : ℝ)
    (F_bar : Matrix (Fin N) (Fin T_red) ℝ) :
    festFunctional E_bar Sigma_mat lam F_bar =
      (1 / 2 : ℝ) *
          Matrix.trace
            (E_barᵀ * F_barᵀ * F_bar * E_bar - (2 : ℝ) • (Sigma_matᵀ * F_bar * E_bar) +
              Sigma_matᵀ * Sigma_mat) +
        (lam / 2) * Matrix.trace (F_barᵀ * F_bar) := by
  rw [festFunctional_apply, matInner_eq_trace_transpose_mul, matInner_eq_trace_transpose_mul]
  congr 2
  have hmat :
      (F_bar * E_bar - Sigma_mat)ᵀ * (F_bar * E_bar - Sigma_mat) =
        E_barᵀ * F_barᵀ * F_bar * E_bar - Sigma_matᵀ * (F_bar * E_bar) -
          (F_bar * E_bar)ᵀ * Sigma_mat + Sigma_matᵀ * Sigma_mat := by
    simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_assoc]
    abel
  have htr_sym :
      Matrix.trace ((F_bar * E_bar)ᵀ * Sigma_mat) =
        Matrix.trace (Sigma_matᵀ * (F_bar * E_bar)) := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [hmat]
  simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, htr_sym,
    Matrix.mul_assoc]
  ring

/-- The un-traced matrix expression written in the paper's display for `T_red = M`:
`(1 / 2) • (E_barᵀ F_barᵀ F_bar E_bar - 2 • (Σᵀ F_bar E_bar) + Σᵀ Σ) + (λ / 2) • (F_barᵀ F_bar)`.
-/
def festUntracedMatrix {N M : ℕ} (E_bar : Matrix (Fin M) (Fin M) ℝ)
    (Sigma_mat : Matrix (Fin N) (Fin M) ℝ) (lam : ℝ)
    (F_bar : Matrix (Fin N) (Fin M) ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  (1 / 2 : ℝ) •
      (E_barᵀ * F_barᵀ * F_bar * E_bar - (2 : ℝ) • (Sigma_matᵀ * F_bar * E_bar) +
        Sigma_matᵀ * Sigma_mat) +
    (lam / 2) • (F_barᵀ * F_bar)

/-- **Concrete erratum counterexample on `overlapSpectraMatrix`**: even when `T - 1 = M = 2`, the
un-traced matrix expression in the paper has nonzero `(0, 1)` off-diagonal entry (`-1 / 2 ≠ 0`),
so it is neither a scalar nor equal to `festFunctional ... • 1`. -/
theorem festUntracedMatrix_overlap_ne_smul_one :
    let E_bar := festDiffSpectra overlapSpectraMatrix
    let F_bar : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 1]
    let Sigma_mat : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 1]
    festUntracedMatrix E_bar Sigma_mat 1 F_bar ≠
      festFunctional E_bar Sigma_mat 1 F_bar • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  intro E_bar F_bar Sigma_mat heq
  have h01 := congrFun (congrFun heq 0) 1
  simp only [festUntracedMatrix, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.sum_univ_two, smul_eq_mul,
    mul_zero, zero_ne_one, ↓reduceIte, E_bar, F_bar, Sigma_mat, festDiffSpectra_apply,
    overlapSpectraMatrix_def] at h01
  norm_num at h01

/-- F-EST normal-equation coefficient matrix `E_bar * E_barᵀ + λ • 1`. -/
def festCoeffMatrix {T_red M : ℕ} (E_bar : Matrix (Fin T_red) (Fin M) ℝ) (lam : ℝ) :
    Matrix (Fin T_red) (Fin T_red) ℝ :=
  E_bar * E_barᵀ + lam • 1

lemma festCoeffMatrix_def {T_red M : ℕ} (E_bar : Matrix (Fin T_red) (Fin M) ℝ) (lam : ℝ) :
    festCoeffMatrix E_bar lam = E_bar * E_barᵀ + lam • 1 := rfl

@[simp, grind =]
lemma festCoeffMatrix_apply {T_red M : ℕ} (E_bar : Matrix (Fin T_red) (Fin M) ℝ) (lam : ℝ)
    (j₁ j₂ : Fin T_red) :
    festCoeffMatrix E_bar lam j₁ j₂ =
      (E_bar * E_barᵀ) j₁ j₂ + (lam • (1 : Matrix (Fin T_red) (Fin T_red) ℝ)) j₁ j₂ := rfl

/-- For every `λ > 0`, `festCoeffMatrix E_bar lam = E_bar * E_barᵀ + λ • 1` is strictly
positive definite. -/
theorem posDef_festCoeffMatrix {T_red M : ℕ} (E_bar : Matrix (Fin T_red) (Fin M) ℝ)
    {lam : ℝ} (hlam : 0 < lam) : (festCoeffMatrix E_bar lam).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext j₁ j₂
    simp [Matrix.conjTranspose_apply, Matrix.mul_apply, Matrix.one_apply, mul_comm, eq_comm]
  · obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hx
    have hquad :
        star x ⬝ᵥ (festCoeffMatrix E_bar lam *ᵥ x) =
          (∑ i : Fin M, (E_barᵀ *ᵥ x) i * (E_barᵀ *ᵥ x) i) + lam * ∑ j : Fin T_red, x j * x j := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, festCoeffMatrix_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, add_mul, mul_add,
        Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, mul_ite, ite_mul, mul_one, mul_zero]
      congr 1
      · refine (Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_comm).trans ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j₁ _ ↦
          Finset.sum_congr rfl fun j₂ _ ↦ by ring
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [Finset.sum_ite_eq, mul_comm, mul_left_comm]
    rw [hquad]
    have h1 : 0 ≤ ∑ i : Fin M, (E_barᵀ *ᵥ x) i * (E_barᵀ *ᵥ x) i :=
      Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
    have h2 : 0 < ∑ j : Fin T_red, x j * x j :=
      Finset.sum_pos' (fun j _ ↦ mul_self_nonneg _)
        ⟨j₀, Finset.mem_univ j₀, mul_self_pos.mpr hj₀⟩
    linarith [mul_pos hlam h2]

/-- For every `λ > 0`, `festCoeffMatrix E_bar lam` is invertible (`IsUnit`). -/
theorem isUnit_festCoeffMatrix {T_red M : ℕ} (E_bar : Matrix (Fin T_red) (Fin M) ℝ)
    {lam : ℝ} (hlam : 0 < lam) : IsUnit (festCoeffMatrix E_bar lam) :=
  (posDef_festCoeffMatrix E_bar hlam).isUnit

/-- Symmetry of `festCoeffMatrix E_bar lam` for all `lam : ℝ`. -/
theorem festCoeffMatrix_isSymm {T_red M : ℕ} (E_bar : Matrix (Fin T_red) (Fin M) ℝ) (lam : ℝ) :
    (festCoeffMatrix E_bar lam).IsSymm := by
  ext j₁ j₂
  simp [festCoeffMatrix_def, Matrix.mul_apply, Matrix.one_apply, mul_comm, eq_comm]

/-- Gradient matrix `∇𝒥_{F_bar}(F_bar) = F_bar (E_bar E_barᵀ + λ I) - Σ E_barᵀ`. -/
def festGrad {N T_red M : ℕ} (E_bar : Matrix (Fin T_red) (Fin M) ℝ)
    (Sigma_mat : Matrix (Fin N) (Fin M) ℝ) (lam : ℝ)
    (F_bar : Matrix (Fin N) (Fin T_red) ℝ) : Matrix (Fin N) (Fin T_red) ℝ :=
  F_bar * festCoeffMatrix E_bar lam - Sigma_mat * E_barᵀ

lemma festGrad_def {N T_red M : ℕ} (E_bar : Matrix (Fin T_red) (Fin M) ℝ)
    (Sigma_mat : Matrix (Fin N) (Fin M) ℝ) (lam : ℝ)
    (F_bar : Matrix (Fin N) (Fin T_red) ℝ) :
    festGrad E_bar Sigma_mat lam F_bar =
      F_bar * festCoeffMatrix E_bar lam - Sigma_mat * E_barᵀ := rfl

@[simp, grind =]
lemma festGrad_apply {N T_red M : ℕ} (E_bar : Matrix (Fin T_red) (Fin M) ℝ)
    (Sigma_mat : Matrix (Fin N) (Fin M) ℝ) (lam : ℝ)
    (F_bar : Matrix (Fin N) (Fin T_red) ℝ) :
    festGrad E_bar Sigma_mat lam F_bar =
      F_bar * festCoeffMatrix E_bar lam - Sigma_mat * E_barᵀ := rfl

/-- Exact second-order Taylor expansion of `festFunctional` around any `F_bar`:
`𝒥(F_bar + D) = 𝒥(F_bar) + ⟨∇𝒥(F_bar), D⟩ + (1 / 2) ‖D E_bar‖_F² + (λ / 2) ‖D‖_F²`. -/
theorem festFunctional_add_eq {N T_red M : ℕ} (E_bar : Matrix (Fin T_red) (Fin M) ℝ)
    (Sigma_mat : Matrix (Fin N) (Fin M) ℝ) (lam : ℝ)
    (F_bar D : Matrix (Fin N) (Fin T_red) ℝ) :
    festFunctional E_bar Sigma_mat lam (F_bar + D) =
      festFunctional E_bar Sigma_mat lam F_bar +
        matInner (festGrad E_bar Sigma_mat lam F_bar) D +
        (1 / 2 : ℝ) * matInner (D * E_bar) (D * E_bar) +
        (lam / 2) * matInner D D := by
  have h1 :
      matInner ((F_bar + D) * E_bar - Sigma_mat) ((F_bar + D) * E_bar - Sigma_mat) =
        matInner (F_bar * E_bar - Sigma_mat) (F_bar * E_bar - Sigma_mat) +
          2 * matInner (F_bar * E_bar - Sigma_mat) (D * E_bar) +
          matInner (D * E_bar) (D * E_bar) := by
    have hrew : (F_bar + D) * E_bar - Sigma_mat = (F_bar * E_bar - Sigma_mat) + D * E_bar := by
      rw [Matrix.add_mul]
      abel
    rw [hrew, matInner_add_left, matInner_add_right, matInner_add_right,
      matInner_comm (D * E_bar) (F_bar * E_bar - Sigma_mat)]
    ring
  have h2 : matInner (F_bar + D) (F_bar + D) =
      matInner F_bar F_bar + 2 * matInner F_bar D + matInner D D := by
    rw [matInner_add_left, matInner_add_right, matInner_add_right, matInner_comm D F_bar]
    ring
  have hadj :
      matInner (F_bar * E_bar - Sigma_mat) (D * E_bar) + lam * matInner F_bar D =
        matInner (festGrad E_bar Sigma_mat lam F_bar) D := by
    have hadj_mul :
        matInner (F_bar * E_bar - Sigma_mat) (D * E_bar) =
          matInner ((F_bar * E_bar - Sigma_mat) * E_barᵀ) D := by
      simp only [matInner_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hadj_mul]
    have hgrad :
        festGrad E_bar Sigma_mat lam F_bar =
          (F_bar * E_bar - Sigma_mat) * E_barᵀ + lam • F_bar := by
      simp only [festGrad_apply, festCoeffMatrix_def, Matrix.mul_add, Matrix.sub_mul,
        Matrix.mul_smul, Matrix.mul_one, Matrix.mul_assoc]
      abel
    rw [hgrad, matInner_add_left, matInner_smul_left]
  simp only [festFunctional_apply, h1, h2]
  linarith

section FDerivFEST
open scoped Matrix.Norms.Elementwise

private def festProjCLM {N T_red : ℕ} (n : Fin N) (j : Fin T_red) :=
  let mk : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (toFun : E → ℝ) (hadd : ∀ x y, toFun (x + y) = toFun x + toFun y)
      (hsmul : ∀ (c : ℝ) (x : E), toFun (c • x) = c * toFun x)
      (C : ℝ) (hbound : ∀ x, |toFun x| ≤ C * ‖x‖), E →L[ℝ] ℝ :=
    fun toFun hadd hsmul C hbound ↦
      LinearMap.mkContinuous { toFun := toFun, map_add' := hadd, map_smul' := hsmul }
        C fun x ↦ by simpa [Real.norm_eq_abs] using hbound x
  mk (E := Matrix (Fin N) (Fin T_red) ℝ) (fun G ↦ G n j) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) 1
    fun G ↦ by simpa [one_mul, Real.norm_eq_abs] using Matrix.norm_apply_le_norm G

private lemma festProjCLM_apply {N T_red : ℕ} (n : Fin N) (j : Fin T_red)
    (G : Matrix (Fin N) (Fin T_red) ℝ) : festProjCLM n j G = G n j := rfl

private lemma hasFDerivAt_festProjCLM {N T_red : ℕ} (n : Fin N) (j : Fin T_red)
    (F : Matrix (Fin N) (Fin T_red) ℝ) :
    HasFDerivAt (fun G : Matrix (Fin N) (Fin T_red) ℝ ↦ G n j) (festProjCLM n j) F :=
  (festProjCLM n j).hasFDerivAt

private lemma hasDerivAt_mul_self_real (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t * t) (2 * x) x := by
  simpa [two_mul] using (hasDerivAt_id x).fun_mul (hasDerivAt_id x)

/-- **Fréchet derivative of `festFunctional`**: at every `F_bar`,
`festFunctional E_bar Sigma_mat lam` has Fréchet derivative
`D ↦ matInner (festGrad E_bar Sigma_mat lam F_bar) D`. -/
theorem hasFDerivAt_festFunctional {N T_red M : ℕ} (E_bar : Matrix (Fin T_red) (Fin M) ℝ)
    (Sigma_mat : Matrix (Fin N) (Fin M) ℝ) (lam : ℝ)
    (F_bar : Matrix (Fin N) (Fin T_red) ℝ) :
    HasFDerivAt (festFunctional E_bar Sigma_mat lam)
      (matInnerCLM (festGrad E_bar Sigma_mat lam F_bar)) F_bar := by
  have hd_pen' : HasFDerivAt
      (fun G : Matrix (Fin N) (Fin T_red) ℝ ↦ (lam / 2) * matInner G G)
      (matInnerCLM (lam • F_bar)) F_bar := by
    have hsq : ∀ n j,
        HasFDerivAt (fun G : Matrix (Fin N) (Fin T_red) ℝ ↦ G n j * G n j)
          ((2 * F_bar n j) • festProjCLM n j) F_bar :=
      fun n j ↦ (hasDerivAt_mul_self_real (F_bar n j)).comp_hasFDerivAt
        (f := fun G : Matrix (Fin N) (Fin T_red) ℝ ↦ G n j) F_bar
        (hasFDerivAt_festProjCLM n j F_bar)
    have hs := (HasFDerivAt.fun_sum (u := Finset.univ) fun n _ ↦
      HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hsq n j).const_mul (lam / 2)
    have hfun :
        (fun G : Matrix (Fin N) (Fin T_red) ℝ ↦ (lam / 2) * ∑ n, ∑ j, G n j * G n j) =
        fun G ↦ (lam / 2) * matInner G G := by
      ext G
      simp [matInner_apply]
    have hclm :
        ((lam / 2) • ∑ n : Fin N, ∑ j : Fin T_red, (2 * F_bar n j) • festProjCLM n j) =
        matInnerCLM (lam • F_bar) := by
      ext D
      simp only [smul_apply, sum_apply, festProjCLM_apply, matInnerCLM_apply, matInner_apply,
        Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rwa [hfun, hclm] at hs
  have hterm : ∀ n i,
      HasFDerivAt
        (fun G : Matrix (Fin N) (Fin T_red) ℝ ↦
          ((G * E_bar - Sigma_mat) n i) * ((G * E_bar - Sigma_mat) n i))
        ((2 * (F_bar * E_bar - Sigma_mat) n i) •
          ∑ j : Fin T_red, E_bar j i • festProjCLM n j) F_bar := fun n i ↦ by
    have hrow : HasFDerivAt (fun G : Matrix (Fin N) (Fin T_red) ℝ ↦ (G * E_bar - Sigma_mat) n i)
        (∑ j : Fin T_red, E_bar j i • festProjCLM n j) F_bar := by
      have hs := (HasFDerivAt.fun_sum (u := Finset.univ) fun j (_ : j ∈ Finset.univ) ↦
        (hasFDerivAt_festProjCLM n j F_bar).mul_const (E_bar j i)).sub_const (Sigma_mat n i)
      have hfun_r :
          (fun G : Matrix (Fin N) (Fin T_red) ℝ ↦
            ∑ j : Fin T_red, G n j * E_bar j i - Sigma_mat n i) =
          fun G ↦ (G * E_bar - Sigma_mat) n i := by
        ext G
        simp [Matrix.mul_apply]
      rwa [hfun_r] at hs
    exact (hasDerivAt_mul_self_real ((F_bar * E_bar - Sigma_mat) n i)).comp_hasFDerivAt
      (f := fun G : Matrix (Fin N) (Fin T_red) ℝ ↦ (G * E_bar - Sigma_mat) n i) F_bar hrow
  have hd_fit := (HasFDerivAt.fun_sum (u := Finset.univ) fun n _ ↦
    HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hterm n i).const_mul (1 / 2 : ℝ)
  have htot := hd_fit.add hd_pen'
  have hclm_tot :
      ((1 / 2 : ℝ) • ∑ n : Fin N, ∑ i : Fin M, (2 * (F_bar * E_bar - Sigma_mat) n i) •
          ∑ j : Fin T_red, E_bar j i • festProjCLM n j) +
        matInnerCLM (lam • F_bar) =
      matInnerCLM (festGrad E_bar Sigma_mat lam F_bar) := by
    ext D
    simp only [add_apply, smul_apply, sum_apply, festProjCLM_apply, matInnerCLM_apply,
      matInner_apply, smul_eq_mul]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [festGrad_apply, festCoeffMatrix_apply, Matrix.sub_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_add, sub_mul,
      add_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hlhs :
        (∑ x : Fin M,
            1 / 2 * (2 * (∑ k : Fin T_red, F_bar n k * E_bar k x - Sigma_mat n x) *
              (E_bar j x * D n j))) =
          (∑ k : Fin T_red, ∑ x : Fin M, F_bar n k * (E_bar k x * E_bar j x) * D n j) -
            ∑ x : Fin M, Sigma_mat n x * E_bar j x * D n j := by
      calc (∑ x : Fin M,
              1 / 2 * (2 * (∑ k : Fin T_red, F_bar n k * E_bar k x - Sigma_mat n x) *
                (E_bar j x * D n j)))
          = ∑ x : Fin M,
              ((∑ k : Fin T_red, F_bar n k * (E_bar k x * E_bar j x) * D n j) -
                Sigma_mat n x * E_bar j x * D n j) := by
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              simp only [Finset.sum_mul, Finset.mul_sum, sub_mul, mul_sub]
              refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun k _ ↦ by ring) (by ring)
        _ = (∑ k : Fin T_red, ∑ x : Fin M, F_bar n k * (E_bar k x * E_bar j x) * D n j) -
              ∑ x : Fin M, Sigma_mat n x * E_bar j x * D n j := by
              rw [Finset.sum_sub_distrib, Finset.sum_comm]
    rw [hlhs]
    ring
  have hfun_tot :
      (fun G : Matrix (Fin N) (Fin T_red) ℝ ↦
        (1 / 2 : ℝ) * ∑ n : Fin N, ∑ i : Fin M,
          ((G * E_bar - Sigma_mat) n i) * ((G * E_bar - Sigma_mat) n i)) +
      (fun G : Matrix (Fin N) (Fin T_red) ℝ ↦ (lam / 2) * matInner G G) =
      festFunctional E_bar Sigma_mat lam := by
    ext G
    simp [festFunctional_apply, matInner_apply]
  rw [hfun_tot, hclm_tot] at htot
  exact htot

end FDerivFEST

/-- Closed-form F-EST optimal fraction matrix
`F_bar* = Σ E_barᵀ (E_bar E_barᵀ + λ I)⁻¹`. -/
def festSolution {N T_red M : ℕ} (E_bar : Matrix (Fin T_red) (Fin M) ℝ)
    (Sigma_mat : Matrix (Fin N) (Fin M) ℝ) (lam : ℝ) : Matrix (Fin N) (Fin T_red) ℝ :=
  Sigma_mat * E_barᵀ * (festCoeffMatrix E_bar lam)⁻¹

lemma festSolution_def {N T_red M : ℕ} (E_bar : Matrix (Fin T_red) (Fin M) ℝ)
    (Sigma_mat : Matrix (Fin N) (Fin M) ℝ) (lam : ℝ) :
    festSolution E_bar Sigma_mat lam =
      Sigma_mat * E_barᵀ * (festCoeffMatrix E_bar lam)⁻¹ := rfl

@[simp, grind =]
lemma festSolution_apply {N T_red M : ℕ} (E_bar : Matrix (Fin T_red) (Fin M) ℝ)
    (Sigma_mat : Matrix (Fin N) (Fin M) ℝ) (lam : ℝ) :
    festSolution E_bar Sigma_mat lam =
      Sigma_mat * E_barᵀ * (festCoeffMatrix E_bar lam)⁻¹ := rfl

/-- First-order optimality condition: for `0 < lam`, `festGrad E_bar Sigma_mat lam F_bar = 0` if
and only if `F_bar = festSolution E_bar Sigma_mat lam`. -/
theorem festGrad_eq_zero_iff_eq_festSolution {N T_red M : ℕ}
    (E_bar : Matrix (Fin T_red) (Fin M) ℝ) (Sigma_mat : Matrix (Fin N) (Fin M) ℝ)
    {lam : ℝ} (hlam : 0 < lam) (F_bar : Matrix (Fin N) (Fin T_red) ℝ) :
    festGrad E_bar Sigma_mat lam F_bar = 0 ↔ F_bar = festSolution E_bar Sigma_mat lam := by
  have hdet : IsUnit (festCoeffMatrix E_bar lam).det :=
    (festCoeffMatrix E_bar lam).isUnit_iff_isUnit_det.mp (isUnit_festCoeffMatrix E_bar hlam)
  simp only [festGrad_apply, festSolution_apply, sub_eq_zero]
  constructor
  · intro heq
    calc F_bar = F_bar * (festCoeffMatrix E_bar lam * (festCoeffMatrix E_bar lam)⁻¹) := by
          rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
      _ = (F_bar * festCoeffMatrix E_bar lam) * (festCoeffMatrix E_bar lam)⁻¹ := by
          rw [Matrix.mul_assoc]
      _ = Sigma_mat * E_barᵀ * (festCoeffMatrix E_bar lam)⁻¹ := by rw [heq]
  · rintro rfl
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]

/-- Row-wise linear systems characterization (`\eqref{eq:oc}`):
`festGrad E_bar Sigma_mat lam F_bar = 0` if and only if for each spatial cell `n`,
`(E_bar E_barᵀ + λ I) *ᵥ (F_barᵀ col n) = (E_bar Σᵀ) col n`. -/
theorem festGrad_eq_zero_iff_col_mulVec {N T_red M : ℕ}
    (E_bar : Matrix (Fin T_red) (Fin M) ℝ) (Sigma_mat : Matrix (Fin N) (Fin M) ℝ)
    (lam : ℝ) (F_bar : Matrix (Fin N) (Fin T_red) ℝ) :
    festGrad E_bar Sigma_mat lam F_bar = 0 ↔
      ∀ n : Fin N,
        festCoeffMatrix E_bar lam *ᵥ (fun j ↦ F_barᵀ j n) = fun j ↦ (E_bar * Sigma_matᵀ) j n := by
  have hsymm : ∀ j k, festCoeffMatrix E_bar lam j k = festCoeffMatrix E_bar lam k j := by
    intro j k
    simp [Matrix.mul_apply, Matrix.one_apply, mul_comm, eq_comm]
  simp only [festGrad_apply, sub_eq_zero]
  constructor
  · intro heq n
    ext j
    have hnj := congrFun (congrFun heq n) j
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply] at hnj ⊢
    calc ∑ k : Fin T_red, festCoeffMatrix E_bar lam j k * F_bar n k
        = ∑ k : Fin T_red, F_bar n k * festCoeffMatrix E_bar lam k j :=
          Finset.sum_congr rfl fun k _ ↦ by rw [hsymm j k, mul_comm]
      _ = ∑ i : Fin M, Sigma_mat n i * E_bar j i := hnj
      _ = ∑ i : Fin M, E_bar j i * Sigma_mat n i :=
          Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  · intro hcol
    ext n j
    have hj := congrFun (hcol n) j
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply] at hj ⊢
    calc ∑ k : Fin T_red, F_bar n k * festCoeffMatrix E_bar lam k j
        = ∑ k : Fin T_red, festCoeffMatrix E_bar lam j k * F_bar n k :=
          Finset.sum_congr rfl fun k _ ↦ by rw [hsymm k j, mul_comm]
      _ = ∑ i : Fin M, E_bar j i * Sigma_mat n i := hj
      _ = ∑ i : Fin M, Sigma_mat n i * E_bar j i :=
          Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Exact quadratic excess identity around `festSolution E_bar Sigma_mat lam` for `0 < lam`. -/
theorem festFunctional_sub_festSolution {N T_red M : ℕ}
    (E_bar : Matrix (Fin T_red) (Fin M) ℝ) (Sigma_mat : Matrix (Fin N) (Fin M) ℝ)
    {lam : ℝ} (hlam : 0 < lam) (F_bar : Matrix (Fin N) (Fin T_red) ℝ) :
    festFunctional E_bar Sigma_mat lam F_bar -
        festFunctional E_bar Sigma_mat lam (festSolution E_bar Sigma_mat lam) =
      (1 / 2 : ℝ) *
          matInner ((F_bar - festSolution E_bar Sigma_mat lam) * E_bar)
            ((F_bar - festSolution E_bar Sigma_mat lam) * E_bar) +
        (lam / 2) *
          matInner (F_bar - festSolution E_bar Sigma_mat lam)
            (F_bar - festSolution E_bar Sigma_mat lam) := by
  let F_sol := festSolution E_bar Sigma_mat lam
  have hgrad0 : festGrad E_bar Sigma_mat lam F_sol = 0 :=
    (festGrad_eq_zero_iff_eq_festSolution E_bar Sigma_mat hlam F_sol).mpr rfl
  have hexp := festFunctional_add_eq E_bar Sigma_mat lam F_sol (F_bar - F_sol)
  rw [add_sub_cancel, hgrad0] at hexp
  simp only [matInner_apply, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
    at hexp ⊢
  linarith

/-- **Global optimality of `festSolution`**: for `0 < lam`, `festSolution E_bar Sigma_mat lam`
achieves the global minimum of `festFunctional E_bar Sigma_mat lam` over all
`Matrix (Fin N) (Fin T_red) ℝ`. -/
theorem isLeast_festFunctional_festSolution {N T_red M : ℕ}
    (E_bar : Matrix (Fin T_red) (Fin M) ℝ) (Sigma_mat : Matrix (Fin N) (Fin M) ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    IsLeast (Set.range (festFunctional E_bar Sigma_mat lam))
      (festFunctional E_bar Sigma_mat lam (festSolution E_bar Sigma_mat lam)) := by
  refine ⟨⟨festSolution E_bar Sigma_mat lam, rfl⟩, ?_⟩
  rintro _ ⟨F_bar, rfl⟩
  have hdiff := festFunctional_sub_festSolution E_bar Sigma_mat hlam F_bar
  have h1 : 0 ≤ matInner ((F_bar - festSolution E_bar Sigma_mat lam) * E_bar)
      ((F_bar - festSolution E_bar Sigma_mat lam) * E_bar) :=
    Finset.sum_nonneg fun n _ ↦ Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  have h2 : 0 ≤ matInner (F_bar - festSolution E_bar Sigma_mat lam)
      (F_bar - festSolution E_bar Sigma_mat lam) :=
    Finset.sum_nonneg fun n _ ↦ Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _
  nlinarith

/-- Uniqueness of the global minimizer of `festFunctional E_bar Sigma_mat lam` for `0 < lam`. -/
theorem festFunctional_eq_iff_eq_festSolution {N T_red M : ℕ}
    (E_bar : Matrix (Fin T_red) (Fin M) ℝ) (Sigma_mat : Matrix (Fin N) (Fin M) ℝ)
    {lam : ℝ} (hlam : 0 < lam) (F_bar : Matrix (Fin N) (Fin T_red) ℝ) :
    festFunctional E_bar Sigma_mat lam F_bar =
        festFunctional E_bar Sigma_mat lam (festSolution E_bar Sigma_mat lam) ↔
      F_bar = festSolution E_bar Sigma_mat lam := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  have hdiff := festFunctional_sub_festSolution E_bar Sigma_mat hlam F_bar
  rw [heq, sub_self] at hdiff
  have h1 : 0 ≤ matInner ((F_bar - festSolution E_bar Sigma_mat lam) * E_bar)
      ((F_bar - festSolution E_bar Sigma_mat lam) * E_bar) :=
    Finset.sum_nonneg fun n _ ↦ Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  have h2 : 0 ≤ matInner (F_bar - festSolution E_bar Sigma_mat lam)
      (F_bar - festSolution E_bar Sigma_mat lam) :=
    Finset.sum_nonneg fun n _ ↦ Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _
  have h2_zero : matInner (F_bar - festSolution E_bar Sigma_mat lam)
      (F_bar - festSolution E_bar Sigma_mat lam) = 0 := by
    nlinarith
  ext n j
  rw [sub_eq_zero.symm]
  have hterm0 : ((F_bar - festSolution E_bar Sigma_mat lam) n j) *
      ((F_bar - festSolution E_bar Sigma_mat lam) n j) = 0 := by
    have hrow0 := (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦
      Finset.sum_nonneg fun k _ ↦ mul_self_nonneg _).mp h2_zero n (Finset.mem_univ n)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ mul_self_nonneg _).mp hrow0 j
      (Finset.mem_univ j)
  exact mul_self_eq_zero.mp hterm0

/-- Unique global minimizer existence (`∃!`) for `festFunctional E_bar Sigma_mat lam` over
`Matrix (Fin N) (Fin T_red) ℝ` when `0 < lam`. -/
theorem existsUnique_isMinOn_festFunctional {N T_red M : ℕ}
    (E_bar : Matrix (Fin T_red) (Fin M) ℝ) (Sigma_mat : Matrix (Fin N) (Fin M) ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    ∃! F_bar : Matrix (Fin N) (Fin T_red) ℝ,
      IsMinOn (festFunctional E_bar Sigma_mat lam) Set.univ F_bar := by
  have hleast := isLeast_festFunctional_festSolution E_bar Sigma_mat hlam
  refine ⟨festSolution E_bar Sigma_mat lam, fun F _ ↦ hleast.2 ⟨F, rfl⟩, fun F hmin ↦ ?_⟩
  exact (festFunctional_eq_iff_eq_festSolution E_bar Sigma_mat hlam F).mp
    (le_antisymm (hmin (Set.mem_univ _)) (hleast.2 ⟨F, rfl⟩))

end FractionEstimate

section ConcreteFESTWitness

/-- **Concrete F-EST interior feasibility witness** on `overlapSpectraMatrix`: for `λ = 1` and
shifted conductivities `Sigma_mat = !![-3, 3; -4, 4]`, the closed-form F-EST minimizer
`festSolution E_bar Sigma_mat 1` is strictly positive and assembles into a strictly interior
fraction matrix in `fracSetInterior 2 3`. -/
theorem festAssemble_overlap_solution_mem_fracSetInterior :
    let E_bar := festDiffSpectra overlapSpectraMatrix
    let Sigma_mat : Matrix (Fin 2) (Fin 2) ℝ := !![-3, 3; -4, 4]
    festAssemble (festSolution E_bar Sigma_mat 1) ∈ fracSetInterior 2 3 := by
  intro E_bar Sigma_mat
  let C := festCoeffMatrix E_bar 1
  have hC_pos : (0 : ℝ) < C.det := (posDef_festCoeffMatrix E_bar zero_lt_one).det_pos
  let F_sol : Matrix (Fin 2) (Fin 2) ℝ := (C.det)⁻¹ • ((Sigma_mat * E_barᵀ) * adjugate C)
  have hsol : festSolution E_bar Sigma_mat 1 = F_sol := by
    refine ((festGrad_eq_zero_iff_eq_festSolution E_bar Sigma_mat zero_lt_one F_sol).mp ?_).symm
    simp only [festGrad_apply, sub_eq_zero, F_sol, C]
    rw [Matrix.smul_mul, Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.mul_smul, Matrix.mul_one,
      smul_smul, inv_mul_cancel₀ hC_pos.ne', one_smul]
  rw [hsol, festAssemble_mem_fracSetInterior_iff]
  have hdet_gt : (1 : ℝ) < C.det := by
    simp only [C, Matrix.det_fin_two, festCoeffMatrix_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply, Fin.sum_univ_two, zero_ne_one,
      one_ne_zero, ↓reduceIte, smul_eq_mul, E_bar, festDiffSpectra_apply, overlapSpectraMatrix_def]
    norm_num
  have hnum_pos : ∀ n j : Fin 2, 0 < ((Sigma_mat * E_barᵀ) * adjugate C) n j := by
    intro n j
    fin_cases n <;> fin_cases j <;>
      · simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.adjugate_fin_two, C,
          festCoeffMatrix_apply, Matrix.smul_apply, Matrix.one_apply, Fin.zero_eta, Fin.mk_one,
          Fin.sum_univ_two, zero_ne_one, one_ne_zero, ↓reduceIte, smul_eq_mul, E_bar, Sigma_mat,
          festDiffSpectra_apply, overlapSpectraMatrix_def, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_fin_one]
        norm_num
  have hrow_lt : ∀ n : Fin 2, ∑ j : Fin 2, ((Sigma_mat * E_barᵀ) * adjugate C) n j < C.det := by
    intro n
    fin_cases n <;>
      · simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.adjugate_fin_two,
          Matrix.det_fin_two, C, festCoeffMatrix_apply, Matrix.smul_apply, Matrix.one_apply,
          Fin.zero_eta, Fin.mk_one, Fin.sum_univ_two, zero_ne_one, one_ne_zero, ↓reduceIte,
          smul_eq_mul, E_bar, Sigma_mat, festDiffSpectra_apply, overlapSpectraMatrix_def,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one]
        norm_num
  refine ⟨fun n j ↦ ?_, fun n ↦ ?_⟩
  · simp only [F_sol, Matrix.smul_apply, smul_eq_mul]
    exact mul_pos (inv_pos.mpr hC_pos) (hnum_pos n j)
  · simp only [F_sol, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    rw [inv_mul_lt_iff₀ hC_pos, mul_one]
    exact hrow_lt n


end ConcreteFESTWitness

end Papers.arxiv_2507_16678
end
