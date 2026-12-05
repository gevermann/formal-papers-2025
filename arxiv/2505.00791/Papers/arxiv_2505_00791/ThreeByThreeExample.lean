module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miloslav Znojil, "Mutual
   compatibility/incompatibility of quasi-Hermitian quantum observables", arXiv:2505.00791 (v1),
   https://arxiv.org/abs/2505.00791v1, DOI: https://doi.org/10.3390/sym17050708. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00791.Compatibility

/-!
# Three-by-Three Non-Compatible Model and Joint Non-Vacuity Benchmarks

Formalization of Section 5 of Miloslav Znojil, *Mutual compatibility/incompatibility of
quasi-Hermitian quantum observables*, `arXiv:2505.00791v1` (`Symmetry` 17 (2025) 708).

## Main declarations

* `Papers.arxiv_2505_00791.exampleA₁`, `Papers.arxiv_2505_00791.exampleA₂`: the one-parameter
  families of $3 \times 3$ non-Hermitian observables with real spectra for $|s| \le 1$, $|a| \le 1$.
* `Papers.arxiv_2505_00791.exampleOmega₁`,
  `Papers.arxiv_2505_00791.exampleA₁_conjTranspose_mul_conjTranspose`,
  `Papers.arxiv_2505_00791.exampleA₁_isDysonDiagonalization`: closed-form parametric Dyson
  diagonalizer $\Omega_1(s)$ and verification of $A_1(s)^\dagger \Omega_1(s)^\dagger =
  \Omega_1(s)^\dagger \mathbf{a}_1(s)$.
* `Papers.arxiv_2505_00791.exampleA₁Half`, `Papers.arxiv_2505_00791.exampleA₂Half`,
  `Papers.arxiv_2505_00791.exampleOmega₁Half`, `Papers.arxiv_2505_00791.exampleOmega₂Half`:
  specialization at $s = 1/2$, $a = 1/2$.
* `Papers.arxiv_2505_00791.example_paper_formula_not_solution`: disproof of the displayed
  one-parameter $\varrho$-ansatz for the metric-matching linear system at $s = a = 1/2$.
* `Papers.arxiv_2505_00791.example_half_linear_system_eq_zero`,
  `Papers.arxiv_2505_00791.example_half_not_exists_pos_diag`,
  `Papers.arxiv_2505_00791.example_half_not_mutuallyCompatible`: proof that the linear system
  has only the zero solution and that `exampleA₁Half` and `exampleA₂Half` share no positive-definite
  quasi-Hermiticity metric.
* `Papers.arxiv_2505_00791.compatibleBenchmarkA₁`,
  `Papers.arxiv_2505_00791.compatibleBenchmarkA₂_is_compatible`: non-degenerate non-Hermitian
  compatible benchmark verifying joint satisfiability of the compatibility criteria.

## Source correspondence

* `main.tex` (`arXiv:2505.00791v1`, Section 5):
  * `\label{asyre}`, `\label{cosy}`: `exampleA₁`, `exampleA₂`.
  * `\label{asyredi}`, `\label{cosydi}`: `exampleEig₁`, `exampleEig₂`.
  * `\label{asyreQ}`: `exampleOmega₁`, `exampleA₁_conjTranspose_mul_conjTranspose`,
    `exampleA₁_isDysonDiagonalization`.
  * `\label{asyreQb}`, `\label{cosyQ}`: `exampleOmega₁Half`, `exampleOmega₂Half`,
    `exampleA₁Half_isDysonDiagonalization`, `exampleA₂Half_isDysonDiagonalization`.
  * Linear system and incompatibility conclusion (lines 1261–1293):
    `example_paper_formula_not_solution`, `example_half_linear_system_eq_zero`,
    `example_half_not_exists_pos_diag`, `example_half_not_mutuallyCompatible`.

## Formalization Notes

* In Section 5 (lines 1270–1287 of `main.tex`), the displayed one-parameter formulas for
  $(x_1, x_2, x_3, y_1, y_2, y_3)$ in terms of $\varrho$ do not satisfy
  $\Omega_1^\dagger \mathrm{diag}(x_1, x_2, x_3) \Omega_1 =
  \Omega_2^\dagger \mathrm{diag}(y_1, y_2, y_3) \Omega_2$ for $\varrho \neq 0$
  (`example_paper_formula_not_solution`).
  In fact, the homogeneous linear system has full rank $6$ and admits only the trivial solution
  $x_1 = x_2 = x_3 = y_1 = y_2 = y_3 = 0$ (`example_half_linear_system_eq_zero`), so the
  section's main conclusion (`example_half_not_mutuallyCompatible`) holds unconditionally.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder

namespace Papers.arxiv_2505_00791

/-! ### Parametric $3 \times 3$ Non-Hermitian Models -/

section ParametricThreeByThree

/-- First one-parameter $3 \times 3$ real asymmetric observable $A_1(s)$, whose adjoint is
$\begin{pmatrix} -2 & \sqrt{2-2s^2} & 0 \\ -\sqrt{2-2s^2} & 0 & \sqrt{2-2s^2} \\
0 & -\sqrt{2-2s^2} & 2 \end{pmatrix}$. -/
noncomputable def exampleA₁ (s : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let r : ℂ := (Real.sqrt (2 - 2 * s ^ 2) : ℂ)
  Matrix.of fun
    | 0, 0 => -2
    | 0, 1 => -r
    | 0, 2 => 0
    | 1, 0 => r
    | 1, 1 => 0
    | 1, 2 => -r
    | 2, 0 => 0
    | 2, 1 => r
    | 2, 2 => 2

/-- Adjoint matrix $A_1(s)^\dagger$ matching Eq. `(20)` of the source. -/
theorem exampleA₁_conjTranspose (s : ℝ) :
    (exampleA₁ s)ᴴ =
      let r : ℂ := (Real.sqrt (2 - 2 * s ^ 2) : ℂ)
      Matrix.of fun
        | 0, 0 => -2
        | 0, 1 => r
        | 0, 2 => 0
        | 1, 0 => -r
        | 1, 1 => 0
        | 1, 2 => r
        | 2, 0 => 0
        | 2, 1 => -r
        | 2, 2 => 2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [exampleA₁, conjTranspose_apply]

/-- Second one-parameter $3 \times 3$ complex symmetric observable $A_2(a)$, whose adjoint is
$\begin{pmatrix} -2ia & \sqrt{2} & 0 \\ \sqrt{2} & 0 & \sqrt{2} \\
0 & \sqrt{2} & 2ia \end{pmatrix}$. -/
noncomputable def exampleA₂ (a : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let s2 : ℂ := (Real.sqrt 2 : ℂ)
  Matrix.of fun
    | 0, 0 => 2 * Complex.I * (a : ℂ)
    | 0, 1 => s2
    | 0, 2 => 0
    | 1, 0 => s2
    | 1, 1 => 0
    | 1, 2 => s2
    | 2, 0 => 0
    | 2, 1 => s2
    | 2, 2 => -2 * Complex.I * (a : ℂ)

/-- Adjoint matrix $A_2(a)^\dagger$ matching Eq. `(21)` of the source. -/
theorem exampleA₂_conjTranspose (a : ℝ) :
    (exampleA₂ a)ᴴ =
      let s2 : ℂ := (Real.sqrt 2 : ℂ)
      Matrix.of fun
        | 0, 0 => -2 * Complex.I * (a : ℂ)
        | 0, 1 => s2
        | 0, 2 => 0
        | 1, 0 => s2
        | 1, 1 => 0
        | 1, 2 => s2
        | 2, 0 => 0
        | 2, 1 => s2
        | 2, 2 => 2 * Complex.I * (a : ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [exampleA₂, conjTranspose_apply]

/-- Real eigenvalues $(0, -2s, 2s)$ of $A_1(s)$. -/
def exampleEig₁ (s : ℝ) : Fin 3 → ℝ :=
  ![0, -2 * s, 2 * s]

/-- Real eigenvalues $(0, -2\sqrt{1 - a^2}, 2\sqrt{1 - a^2})$ of $A_2(a)$ for $|a| \le 1$. -/
noncomputable def exampleEig₂ (a : ℝ) : Fin 3 → ℝ :=
  ![0, -2 * Real.sqrt (-a ^ 2 + 1), 2 * Real.sqrt (-a ^ 2 + 1)]

/-- Parametric Dyson diagonalizer $\Omega_1(s)$ whose adjoint $\Omega_1(s)^\dagger$ has the
closed-form eigenvectors of $A_1(s)^\dagger$. -/
noncomputable def exampleOmega₁ (s : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let r : ℂ := (Real.sqrt (2 - 2 * s ^ 2) : ℂ)
  let sc : ℂ := (s : ℂ)
  Matrix.of fun
    | 0, 0 => -2 + 2 * sc ^ 2
    | 0, 1 => -2 * r
    | 0, 2 => -2 + 2 * sc ^ 2
    | 1, 0 => 2 * sc + 1 + sc ^ 2
    | 1, 1 => r * (sc + 1)
    | 1, 2 => 1 - sc ^ 2
    | 2, 0 => -2 * sc + 1 + sc ^ 2
    | 2, 1 => -r * (-1 + sc)
    | 2, 2 => 1 - sc ^ 2

/-- Adjoint matrix $\Omega_1(s)^\dagger$ matching Eq. `(24)` of the source. -/
theorem exampleOmega₁_conjTranspose (s : ℝ) :
    (exampleOmega₁ s)ᴴ =
      let r : ℂ := (Real.sqrt (2 - 2 * s ^ 2) : ℂ)
      let sc : ℂ := (s : ℂ)
      Matrix.of fun
        | 0, 0 => -2 + 2 * sc ^ 2
        | 0, 1 => 2 * sc + 1 + sc ^ 2
        | 0, 2 => -2 * sc + 1 + sc ^ 2
        | 1, 0 => -2 * r
        | 1, 1 => r * (sc + 1)
        | 1, 2 => -r * (-1 + sc)
        | 2, 0 => -2 + 2 * sc ^ 2
        | 2, 1 => 1 - sc ^ 2
        | 2, 2 => 1 - sc ^ 2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [exampleOmega₁, conjTranspose_apply]

/-- Verification of $A_1(s)^\dagger \Omega_1(s)^\dagger = \Omega_1(s)^\dagger \mathrm{diag}(0,
-2s, 2s)$ for all $s \in [-1, 1]$. -/
theorem exampleA₁_conjTranspose_mul_conjTranspose {s : ℝ} (hs : s ^ 2 ≤ 1) :
    (exampleA₁ s)ᴴ * (exampleOmega₁ s)ᴴ =
      (exampleOmega₁ s)ᴴ * realDiag (exampleEig₁ s) := by
  have hr2 : ((Real.sqrt (2 - 2 * s ^ 2) : ℂ)) ^ 2 = 2 - 2 * (s : ℂ) ^ 2 := by
    have h : Real.sqrt (2 - 2 * s ^ 2) ^ 2 = 2 - 2 * s ^ 2 := Real.sq_sqrt (by nlinarith)
    exact_mod_cast h
  rw [exampleA₁_conjTranspose, exampleOmega₁_conjTranspose]
  generalize (Real.sqrt (2 - 2 * s ^ 2) : ℂ) = r at hr2 ⊢
  ring_nf at hr2
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_three, realDiag_apply, exampleEig₁,
      Matrix.of_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.reduceEq, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Fin.succ_zero_eq_one, Complex.ofReal_zero, Complex.ofReal_neg, Complex.ofReal_mul,
      Complex.ofReal_ofNat]
  · linear_combination -2 * hr2
  · linear_combination ((s : ℂ) + 1) * hr2
  · linear_combination (-(s : ℂ) + 1) * hr2
  · ring
  · ring
  · ring
  · linear_combination 2 * hr2
  · linear_combination (-(s : ℂ) - 1) * hr2
  · linear_combination ((s : ℂ) - 1) * hr2

/-- Determinant of $\Omega_1(s)$: $\det \Omega_1(s) = 8 s^3 (1 - s^2) \sqrt{2 - 2 s^2}$. -/
theorem exampleOmega₁_det (s : ℝ) :
    (exampleOmega₁ s).det =
      8 * (s : ℂ) ^ 3 * (1 - (s : ℂ) ^ 2) * (Real.sqrt (2 - 2 * s ^ 2) : ℂ) := by
  rw [Matrix.det_fin_three]
  simp only [exampleOmega₁, Matrix.of_apply]
  ring

/-- For $0 < |s| < 1$, $\Omega_1(s)$ is a Dyson diagonalizer of $A_1(s)$ with distinct real
eigenvalues $(0, -2s, 2s)$. -/
theorem exampleA₁_isDysonDiagonalization {s : ℝ} (hs0 : s ≠ 0) (hs1 : s ^ 2 < 1) :
    IsDysonDiagonalization (exampleA₁ s) (exampleOmega₁ s) (exampleEig₁ s) := by
  rw [isDysonDiagonalization_iff_conjTranspose_mul]
  refine ⟨?_, exampleA₁_conjTranspose_mul_conjTranspose (le_of_lt hs1)⟩
  rw [Matrix.isUnit_iff_isUnit_det, exampleOmega₁_det, isUnit_iff_ne_zero]
  have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0
  have h1s : 1 - (s : ℂ) ^ 2 ≠ 0 := by
    intro h
    have h' : 1 - s ^ 2 = 0 := by exact_mod_cast h
    nlinarith
  have hr : (Real.sqrt (2 - 2 * s ^ 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by nlinarith)))
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hsc)) h1s) hr

end ParametricThreeByThree

/-! ### Specialization at $s = 1/2, a = 1/2$ and Incompatibility Proof -/

section HalfSpecialization

/-- $A_1(1/2)$ in Eq. `(20)` at $s = 1/2$. -/
noncomputable def exampleA₁Half : Matrix (Fin 3) (Fin 3) ℂ :=
  exampleA₁ (1 / 2)

/-- $A_2(1/2)$ in Eq. `(21)` at $a = 1/2$. -/
noncomputable def exampleA₂Half : Matrix (Fin 3) (Fin 3) ℂ :=
  exampleA₂ (1 / 2)

/-- Explicit matrix $\Omega_1(1/2)$ whose adjoint is $\begin{pmatrix} -3/2 & 9/4 & 1/4 \\
-\sqrt{6} & \frac{3}{4}\sqrt{6} & \frac{1}{4}\sqrt{6} \\ -3/2 & 3/4 & 3/4 \end{pmatrix}$. -/
noncomputable def exampleOmega₁Half : Matrix (Fin 3) (Fin 3) ℂ :=
  let s6 : ℂ := (Real.sqrt 6 : ℂ)
  Matrix.of fun
    | 0, 0 => -(3 / 2 : ℂ)
    | 0, 1 => -s6
    | 0, 2 => -(3 / 2 : ℂ)
    | 1, 0 => (9 / 4 : ℂ)
    | 1, 1 => (3 / 4 : ℂ) * s6
    | 1, 2 => (3 / 4 : ℂ)
    | 2, 0 => (1 / 4 : ℂ)
    | 2, 1 => (1 / 4 : ℂ) * s6
    | 2, 2 => (3 / 4 : ℂ)

/-- Equivalence between `exampleOmega₁Half` and `exampleOmega₁ (1 / 2)`. -/
theorem exampleOmega₁Half_eq : exampleOmega₁Half = exampleOmega₁ (1 / 2) := by
  have h2 : (2 - 2 * (1 / 2 : ℝ) ^ 2 : ℝ) = 6 / 4 := by norm_num
  have hsq : Real.sqrt (2 - 2 * (1 / 2 : ℝ) ^ 2) = Real.sqrt 6 / 2 := by
    rw [h2, Real.sqrt_div (by norm_num), show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hsqC : (Real.sqrt (2 - 2 * (1 / 2 : ℝ) ^ 2) : ℂ) = (Real.sqrt 6 : ℂ) / 2 := by
    exact_mod_cast hsq
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [exampleOmega₁Half, exampleOmega₁, hsqC, Matrix.of_apply,
      Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_one] <;>
    ring

/-- Explicit matrix $\Omega_2(1/2)$ whose adjoint is given in Eq. `(26)` of the source. -/
noncomputable def exampleOmega₂Half : Matrix (Fin 3) (Fin 3) ℂ :=
  let s2 : ℂ := (Real.sqrt 2 : ℂ)
  let s3 : ℂ := (Real.sqrt 3 : ℂ)
  Matrix.of fun
    | 0, 0 => (3 / 2 : ℂ)
    | 0, 1 => -(3 / 4 : ℂ) * Complex.I * s2
    | 0, 2 => -(3 / 2 : ℂ)
    | 1, 0 => (3 / 8 : ℂ) - (3 / 8 : ℂ) * Complex.I * s3
    | 1, 1 => -(3 / 8 : ℂ) * s2 * s3 + (3 / 8 : ℂ) * Complex.I * s2
    | 1, 2 => (3 / 4 : ℂ)
    | 2, 0 => (3 / 8 : ℂ) + (3 / 8 : ℂ) * Complex.I * s3
    | 2, 1 => (3 / 8 : ℂ) * s2 * s3 + (3 / 8 : ℂ) * Complex.I * s2
    | 2, 2 => (3 / 4 : ℂ)

/-- `exampleOmega₁Half` is a Dyson diagonalizer of `exampleA₁Half` with eigenvalues
$(0, -1, 1)$. -/
theorem exampleA₁Half_isDysonDiagonalization :
    IsDysonDiagonalization exampleA₁Half exampleOmega₁Half (exampleEig₁ (1 / 2)) := by
  rw [exampleA₁Half, exampleOmega₁Half_eq]
  exact exampleA₁_isDysonDiagonalization (by norm_num) (by norm_num)

/-- `exampleOmega₂Half` is a Dyson diagonalizer of `exampleA₂Half` with eigenvalues
$(0, -\sqrt{3}, \sqrt{3})$. -/
theorem exampleA₂Half_isDysonDiagonalization :
    IsDysonDiagonalization exampleA₂Half exampleOmega₂Half (exampleEig₂ (1 / 2)) := by
  have hs2 : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs3 : ((Real.sqrt 3 : ℂ)) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have heig2 : Real.sqrt (-(1 / 2 : ℝ) ^ 2 + 1) = Real.sqrt 3 / 2 := by
    rw [show -(1 / 2 : ℝ) ^ 2 + 1 = 3 / 4 by norm_num, Real.sqrt_div (by norm_num),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have heig2C : (Real.sqrt (-(1 / 2 : ℝ) ^ 2 + 1) : ℂ) = (Real.sqrt 3 : ℂ) / 2 := by
    exact_mod_cast heig2
  have hsqrt4 : (Real.sqrt 4 : ℂ) = 2 := by
    exact_mod_cast (show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
  rw [isDysonDiagonalization_iff_conjTranspose_mul]
  refine ⟨?_, ?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    have hdet : exampleOmega₂Half.det =
        -(81 / 64 : ℂ) * (Real.sqrt 2 : ℂ) * (Real.sqrt 3 : ℂ) := by
      rw [Matrix.det_fin_three]
      simp only [exampleOmega₂Half, Matrix.of_apply]
      ring_nf
    rw [hdet]
    have h2ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
    have h3ne : (Real.sqrt 3 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
    exact mul_ne_zero (mul_ne_zero (by norm_num) h2ne) h3ne
  · rw [exampleA₂Half, exampleA₂_conjTranspose]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [exampleOmega₂Half, conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_three,
        realDiag_apply, exampleEig₂, Matrix.of_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one,
        Fin.reduceEq, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Complex.ofReal_zero, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat,
        Complex.ofReal_div, heig2C] <;>
      norm_num <;>
      first
        | (rw [hsqrt4]; ring_nf; simp only [hs2, hs3, Complex.I_sq]; ring)
        | (ring_nf; simp only [hs2, hs3, Complex.I_sq]; ring)

/-- The eigenvalues $(0, -1, 1)$ of `exampleA₁Half` are pairwise distinct. -/
theorem exampleEig₁Half_injective : Function.Injective (exampleEig₁ (1 / 2)) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [exampleEig₁] at hij ⊢ <;> norm_num at hij

/-- The eigenvalues $(0, -\sqrt{3}, \sqrt{3})$ of `exampleA₂Half` are pairwise distinct. -/
theorem exampleEig₂Half_injective : Function.Injective (exampleEig₂ (1 / 2)) := by
  have hs3 : 0 < Real.sqrt (-(1 / 2 : ℝ) ^ 2 + 1) := Real.sqrt_pos.mpr (by norm_num)
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [exampleEig₂] at hij ⊢ <;> linarith

/-- The displayed $\varrho$-ansatz for $(x_1, x_2, x_3)$ in Section 5 of `main.tex`. -/
noncomputable def paperAnsatzX (ϱ : ℂ) : Fin 3 → ℂ :=
  ![(-(1 / 12 : ℂ) + (1 / 12 : ℂ) * Complex.I * (Real.sqrt 3 : ℂ)) * ϱ,
    (1 / 9 : ℂ) * ϱ,
    ϱ]

/-- The displayed $\varrho$-ansatz for $(y_1, y_2, y_3)$ in Section 5 of `main.tex`. -/
noncomputable def paperAnsatzY (ϱ : ℂ) : Fin 3 → ℂ :=
  ![((15 / 16 : ℂ) - (3 / 16 : ℂ) * Complex.I * (Real.sqrt 3 : ℂ)) * ϱ,
    (-(3 / 16 : ℂ) - (9 / 16 : ℂ) * Complex.I * (Real.sqrt 3 : ℂ)) * ϱ,
    ((3 / 8 : ℂ) + 3 * Complex.I * (Real.sqrt 3 : ℂ)) * ϱ]

/-- **Errata disproof**: at $\varrho = 1$, the displayed formulas `paperAnsatzX` and `paperAnsatzY`
do not satisfy $\Omega_1^\dagger \mathrm{diag}(x) \Omega_1 = \Omega_2^\dagger \mathrm{diag}(y)
\Omega_2$. -/
theorem example_paper_formula_not_solution :
    exampleOmega₁Halfᴴ * Matrix.diagonal (paperAnsatzX 1) * exampleOmega₁Half ≠
      exampleOmega₂Halfᴴ * Matrix.diagonal (paperAnsatzY 1) * exampleOmega₂Half := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  have hs6C : (Real.sqrt 6 : ℂ) = (Real.sqrt 2 : ℂ) * (Real.sqrt 3 : ℂ) := by
    exact_mod_cast (show Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 by
      rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.sqrt_mul (by norm_num)])
  have hs3 : ((Real.sqrt 3 : ℂ)) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  simp only [Matrix.mul_apply, Fin.sum_univ_three, exampleOmega₁Half, exampleOmega₂Half,
    conjTranspose_apply, Matrix.diagonal_apply, paperAnsatzX, paperAnsatzY,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Fin.isValue, Fin.reduceEq, ↓reduceIte, hs6C] at h01
  ring_nf at h01
  simp only [hs3, Complex.I_sq] at h01
  ring_nf at h01
  have hre := congrArg Complex.re h01
  simp at hre
  have hs2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs3pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  nlinarith

/-- **Sharp linear-system uniqueness**: over $\mathbb{C}^6$, the only solution to
$\Omega_1(1/2)^\dagger \mathrm{diag}(x_1, x_2, x_3) \Omega_1(1/2) =
\Omega_2(1/2)^\dagger \mathrm{diag}(y_1, y_2, y_3) \Omega_2(1/2)$ is $x_1 = x_2 = x_3 = y_1 =
y_2 = y_3 = 0$. -/
theorem example_half_linear_system_eq_zero (x y : Fin 3 → ℂ)
    (h : exampleOmega₁Halfᴴ * Matrix.diagonal x * exampleOmega₁Half =
      exampleOmega₂Halfᴴ * Matrix.diagonal y * exampleOmega₂Half) :
    x = 0 ∧ y = 0 := by
  have hs6C : (Real.sqrt 6 : ℂ) = (Real.sqrt 2 : ℂ) * (Real.sqrt 3 : ℂ) := by
    exact_mod_cast (show Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 by
      rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.sqrt_mul (by norm_num)])
  have hs2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs3pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs2ne : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs2pos)
  have hs3ne : (Real.sqrt 3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs3pos)
  let s2 : ℂ := (Real.sqrt 2 : ℂ)
  let s3 : ℂ := (Real.sqrt 3 : ℂ)
  have hs2 : s2 ^ 2 = 2 := by
    dsimp only [s2]
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs3 : s3 ^ 2 = 3 := by
    dsimp only [s3]
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have entry_eq : ∀ i j : Fin 3,
      (exampleOmega₁Halfᴴ * Matrix.diagonal x * exampleOmega₁Half) i j =
        (exampleOmega₂Halfᴴ * Matrix.diagonal y * exampleOmega₂Half) i j :=
    fun i j ↦ congrFun (congrFun h i) j
  have e00 : (9 / 4 : ℂ) * x 0 + (81 / 16 : ℂ) * x 1 + (1 / 16 : ℂ) * x 2 =
      (9 / 4 : ℂ) * y 0 + (9 / 16 : ℂ) * y 1 + (9 / 16 : ℂ) * y 2 := by
    have h0 := entry_eq 0 0
    simp only [Matrix.mul_apply, Fin.sum_univ_three, exampleOmega₁Half, exampleOmega₂Half,
      conjTranspose_apply, Matrix.diagonal_apply, Matrix.of_apply, Fin.isValue, Fin.reduceEq,
      ↓reduceIte, hs6C] at h0
    norm_num at h0
    linear_combination h0 - (9 / 64 : ℂ) * (y 1 + y 2) * (s3 ^ 2 * Complex.I_sq - hs3)
  have e01 : s2 * s3 * ((3 / 2 : ℂ) * x 0 + (27 / 16 : ℂ) * x 1 + (1 / 16 : ℂ) * x 2) =
      s2 * (-(9 / 8 : ℂ) * Complex.I * y 0 +
        (-(9 / 32 : ℂ) * s3 - (9 / 32 : ℂ) * Complex.I) * y 1 +
        ((9 / 32 : ℂ) * s3 - (9 / 32 : ℂ) * Complex.I) * y 2) := by
    have h0 := entry_eq 0 1
    simp only [Matrix.mul_apply, Fin.sum_univ_three, exampleOmega₁Half, exampleOmega₂Half,
      conjTranspose_apply, Matrix.diagonal_apply, Matrix.of_apply, Fin.isValue, Fin.reduceEq,
      ↓reduceIte, hs6C] at h0
    norm_num at h0
    linear_combination h0 + (9 / 64 : ℂ) * s2 * s3 * (y 1 - y 2) * Complex.I_sq -
      (9 / 64 : ℂ) * s2 * Complex.I * (y 1 + y 2) * hs3
  have e10 : s2 * s3 * ((3 / 2 : ℂ) * x 0 + (27 / 16 : ℂ) * x 1 + (1 / 16 : ℂ) * x 2) =
      s2 * ((9 / 8 : ℂ) * Complex.I * y 0 +
        (-(9 / 32 : ℂ) * s3 + (9 / 32 : ℂ) * Complex.I) * y 1 +
        ((9 / 32 : ℂ) * s3 + (9 / 32 : ℂ) * Complex.I) * y 2) := by
    have h0 := entry_eq 1 0
    simp only [Matrix.mul_apply, Fin.sum_univ_three, exampleOmega₁Half, exampleOmega₂Half,
      conjTranspose_apply, Matrix.diagonal_apply, Matrix.of_apply, Fin.isValue, Fin.reduceEq,
      ↓reduceIte, hs6C] at h0
    norm_num at h0
    linear_combination h0 + (9 / 64 : ℂ) * s2 * s3 * (y 1 - y 2) * Complex.I_sq +
      (9 / 64 : ℂ) * s2 * Complex.I * (y 1 + y 2) * hs3
  have e02 : (9 / 4 : ℂ) * x 0 + (27 / 16 : ℂ) * x 1 + (3 / 16 : ℂ) * x 2 =
      -(9 / 4 : ℂ) * y 0 + ((9 / 32 : ℂ) + (9 / 32 : ℂ) * Complex.I * s3) * y 1 +
      ((9 / 32 : ℂ) - (9 / 32 : ℂ) * Complex.I * s3) * y 2 := by
    have h0 := entry_eq 0 2
    simp only [Matrix.mul_apply, Fin.sum_univ_three, exampleOmega₁Half, exampleOmega₂Half,
      conjTranspose_apply, Matrix.diagonal_apply, Matrix.of_apply, Fin.isValue, Fin.reduceEq,
      ↓reduceIte, hs6C] at h0
    norm_num at h0
    linear_combination h0
  have e20 : (9 / 4 : ℂ) * x 0 + (27 / 16 : ℂ) * x 1 + (3 / 16 : ℂ) * x 2 =
      -(9 / 4 : ℂ) * y 0 + ((9 / 32 : ℂ) - (9 / 32 : ℂ) * Complex.I * s3) * y 1 +
      ((9 / 32 : ℂ) + (9 / 32 : ℂ) * Complex.I * s3) * y 2 := by
    have h0 := entry_eq 2 0
    simp only [Matrix.mul_apply, Fin.sum_univ_three, exampleOmega₁Half, exampleOmega₂Half,
      conjTranspose_apply, Matrix.diagonal_apply, Matrix.of_apply, Fin.isValue, Fin.reduceEq,
      ↓reduceIte, hs6C] at h0
    norm_num at h0
    linear_combination h0
  have e11 : 6 * x 0 + (27 / 8 : ℂ) * x 1 + (3 / 8 : ℂ) * x 2 =
      (9 / 8 : ℂ) * y 0 + (9 / 8 : ℂ) * y 1 + (9 / 8 : ℂ) * y 2 := by
    have h0 := entry_eq 1 1
    simp only [Matrix.mul_apply, Fin.sum_univ_three, exampleOmega₁Half, exampleOmega₂Half,
      conjTranspose_apply, Matrix.diagonal_apply, Matrix.of_apply, Fin.isValue, Fin.reduceEq,
      ↓reduceIte, hs6C] at h0
    norm_num at h0
    linear_combination h0 - (x 0 + (9 / 16 : ℂ) * x 1 + (1 / 16 : ℂ) * x 2) *
      (s3 ^ 2 * hs2 + 2 * hs3) -
      (9 / 16 : ℂ) * (y 0 + (1 / 4 : ℂ) * y 1 + (1 / 4 : ℂ) * y 2) *
        (s2 ^ 2 * Complex.I_sq - hs2) +
      (9 / 64 : ℂ) * (y 1 + y 2) * (s2 ^ 2 * hs3 + 3 * hs2)
  have e22 : (9 / 4 : ℂ) * x 0 + (9 / 16 : ℂ) * x 1 + (9 / 16 : ℂ) * x 2 =
      (9 / 4 : ℂ) * y 0 + (9 / 16 : ℂ) * y 1 + (9 / 16 : ℂ) * y 2 := by
    have h0 := entry_eq 2 2
    simp only [Matrix.mul_apply, Fin.sum_univ_three, exampleOmega₁Half, exampleOmega₂Half,
      conjTranspose_apply, Matrix.diagonal_apply, Matrix.of_apply, Fin.isValue, Fin.reduceEq,
      ↓reduceIte] at h0
    norm_num at h0
    linear_combination h0
  -- Step 1: (0,0) - (2,2) gives x₂ = 9 x₁.
  have hx2 : x 2 = 9 * x 1 := by
    linear_combination -(2 : ℂ) * (e00 - e22)
  -- Step 2: (0,2) - (2,0) gives y₁ = y₂.
  have hy2 : y 2 = y 1 := by
    have hdiff : (9 / 16 : ℂ) * Complex.I * s3 * (y 1 - y 2) = 0 := by
      linear_combination -(e02 - e20)
    have hne : (9 / 16 : ℂ) * Complex.I * s3 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hs3ne
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hne)).symm
  -- Step 3: Cancel √2 from e01 and e10, then add and subtract to get x₀ = -3/2 x₁ and y₁ = -2 y₀.
  have e01' : s3 * ((3 / 2 : ℂ) * x 0 + (27 / 16 : ℂ) * x 1 + (1 / 16 : ℂ) * x 2) =
      -(9 / 8 : ℂ) * Complex.I * y 0 +
      (-(9 / 32 : ℂ) * s3 - (9 / 32 : ℂ) * Complex.I) * y 1 +
      ((9 / 32 : ℂ) * s3 - (9 / 32 : ℂ) * Complex.I) * y 2 := by
    apply (mul_eq_mul_left_iff.mp _).resolve_right hs2ne
    linear_combination e01
  have e10' : s3 * ((3 / 2 : ℂ) * x 0 + (27 / 16 : ℂ) * x 1 + (1 / 16 : ℂ) * x 2) =
      (9 / 8 : ℂ) * Complex.I * y 0 +
      (-(9 / 32 : ℂ) * s3 + (9 / 32 : ℂ) * Complex.I) * y 1 +
      ((9 / 32 : ℂ) * s3 + (9 / 32 : ℂ) * Complex.I) * y 2 := by
    apply (mul_eq_mul_left_iff.mp _).resolve_right hs2ne
    linear_combination e10
  have hx0 : x 0 = -(3 / 2 : ℂ) * x 1 := by
    have hsum : (3 : ℂ) * s3 * (x 0 + (3 / 2 : ℂ) * x 1) = 0 := by
      linear_combination e01' + e10' - (1 / 8 : ℂ) * s3 * hx2 + (9 / 16 : ℂ) * s3 * hy2
    have hne : (3 : ℂ) * s3 ≠ 0 := mul_ne_zero (by norm_num) hs3ne
    linear_combination (mul_eq_zero.mp hsum).resolve_left hne
  have hy1 : y 1 = -2 * y 0 := by
    have hdiff : (9 / 8 : ℂ) * Complex.I * (2 * y 0 + y 1) = 0 := by
      linear_combination -(e10' - e01') - (9 / 16 : ℂ) * Complex.I * hy2
    have hne : (9 / 8 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
    linear_combination (mul_eq_zero.mp hdiff).resolve_left hne
  -- Step 4: Substitute hx0, hx2, hy1, hy2 into e22 and e11 to force x₁ = 0 and y₀ = 0.
  have hx1_zero : x 1 = 0 := by
    linear_combination (4 / 9 : ℂ) * e22 - hx0 - (1 / 4 : ℂ) * hx2 + (1 / 2 : ℂ) * hy1 +
      (1 / 4 : ℂ) * hy2
  have hy0_zero : y 0 = 0 := by
    linear_combination (8 / 27 : ℂ) * e11 - (16 / 9 : ℂ) * hx0 - (1 / 9 : ℂ) * hx2 +
      (2 / 3 : ℂ) * hx1_zero + (2 / 3 : ℂ) * hy1 + (1 / 3 : ℂ) * hy2
  have hx0_zero : x 0 = 0 := by linear_combination hx0 - (3 / 2 : ℂ) * hx1_zero
  have hx2_zero : x 2 = 0 := by linear_combination hx2 + 9 * hx1_zero
  have hy1_zero : y 1 = 0 := by linear_combination hy1 - 2 * hy0_zero
  have hy2_zero : y 2 = 0 := by linear_combination hy2 + hy1_zero
  refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩
  · fin_cases i <;> assumption
  · fin_cases i <;> assumption

/-- No positive diagonal weights $\mathfrak{c}_1, \mathfrak{c}_2$ satisfy
$\Theta_1(\mathfrak{c}_1) = \Theta_2(\mathfrak{c}_2)$ for `exampleA₁Half` and `exampleA₂Half`. -/
theorem example_half_not_exists_pos_diag :
    ¬ ∃ c₁ c₂ : Fin 3 → ℝ, (∀ i, 0 < c₁ i) ∧ (∀ i, 0 < c₂ i) ∧
      dysonMetric exampleOmega₁Half c₁ = dysonMetric exampleOmega₂Half c₂ := by
  rintro ⟨c₁, c₂, hc₁, _, heq⟩
  have hdiagEq :
      exampleOmega₁Halfᴴ * Matrix.diagonal (fun i ↦ ((c₁ i ^ 2 : ℝ) : ℂ)) * exampleOmega₁Half =
        exampleOmega₂Halfᴴ * Matrix.diagonal (fun i ↦ ((c₂ i ^ 2 : ℝ) : ℂ)) *
          exampleOmega₂Half :=
    heq
  obtain ⟨hx0, _⟩ := example_half_linear_system_eq_zero _ _ hdiagEq
  have h0 := congrArg Complex.re (congrFun hx0 0)
  simp only [Pi.zero_apply, Complex.zero_re, Complex.ofReal_re] at h0
  nlinarith [hc₁ 0]

/-- **Main incompatibility theorem (Section 5)**: there exists no positive-definite metric
$\Theta$ making both `exampleA₁Half` and `exampleA₂Half` quasi-Hermitian. -/
theorem example_half_not_mutuallyCompatible :
    ¬ MutuallyCompatible exampleA₁Half exampleA₂Half := by
  rw [mutuallyCompatible_iff_exists_dysonMetric_eq
    exampleA₁Half_isDysonDiagonalization exampleA₂Half_isDysonDiagonalization
    exampleEig₁Half_injective exampleEig₂Half_injective]
  exact example_half_not_exists_pos_diag

end HalfSpecialization

/-! ### Non-Vacuity Benchmark: Genuinely Non-Hermitian Compatible Observables -/

section NonVacuityBenchmark

/-- Lower-triangular unipotent Dyson map $\Omega_{\mathrm{bench}} = \begin{pmatrix} 1 & 0 \\ 1 & 1
\end{pmatrix}$. -/
def compatibleBenchmarkOmega : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => 1 | 1, 1 => 1

/-- First non-Hermitian benchmark observable
$A_1 = \Omega_{\mathrm{bench}}^{-1} \mathrm{diag}(1, 3) \Omega_{\mathrm{bench}} =
\begin{pmatrix} 1 & 0 \\ 2 & 3 \end{pmatrix}$. -/
def compatibleBenchmarkA₁ : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => 2 | 1, 1 => 3

/-- Second non-Hermitian benchmark observable
$A_2 = \Omega_{\mathrm{bench}}^{-1} \mathrm{diag}(2, 5) \Omega_{\mathrm{bench}} =
\begin{pmatrix} 2 & 0 \\ 3 & 5 \end{pmatrix}$. -/
def compatibleBenchmarkA₂ : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun | 0, 0 => 2 | 0, 1 => 0 | 1, 0 => 3 | 1, 1 => 5

/-- `compatibleBenchmarkA₁` is not Hermitian. -/
theorem not_isHermitian_compatibleBenchmarkA₁ : ¬ compatibleBenchmarkA₁.IsHermitian := by
  intro h
  have h10 := congrFun (congrFun h.eq 1) 0
  norm_num [compatibleBenchmarkA₁] at h10

/-- `compatibleBenchmarkA₂` is not Hermitian. -/
theorem not_isHermitian_compatibleBenchmarkA₂ : ¬ compatibleBenchmarkA₂.IsHermitian := by
  intro h
  have h10 := congrFun (congrFun h.eq 1) 0
  norm_num [compatibleBenchmarkA₂] at h10

/-- `compatibleBenchmarkA₁` and `compatibleBenchmarkA₂` are mutually compatible non-Hermitian
observables with distinct real eigenvalues, witnessing joint non-vacuity of the compatibility
criteria. -/
theorem compatibleBenchmarkA₂_is_compatible :
    MutuallyCompatible compatibleBenchmarkA₁ compatibleBenchmarkA₂ := by
  have hΩunit : IsUnit compatibleBenchmarkOmega := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
    simp [compatibleBenchmarkOmega]
  have hΩinv : compatibleBenchmarkOmega⁻¹ =
      Matrix.of fun | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => -1 | 1, 1 => 1 := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [compatibleBenchmarkOmega, Matrix.mul_apply, Fin.sum_univ_two]
  have hdiag₁ : IsDysonDiagonalization compatibleBenchmarkA₁ compatibleBenchmarkOmega ![1, 3] := by
    refine ⟨hΩunit, ?_⟩
    rw [hΩinv]
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [compatibleBenchmarkOmega, compatibleBenchmarkA₁, realDiag_apply,
        Matrix.mul_apply, Fin.sum_univ_two]
  have hdiag₂ : IsDysonDiagonalization compatibleBenchmarkA₂ compatibleBenchmarkOmega ![2, 5] := by
    refine ⟨hΩunit, ?_⟩
    rw [hΩinv]
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [compatibleBenchmarkOmega, compatibleBenchmarkA₂, realDiag_apply,
        Matrix.mul_apply, Fin.sum_univ_two]
  exact mutuallyCompatible_of_dysonMetric_eq hdiag₁ hdiag₂
    (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one) rfl

end NonVacuityBenchmark

end Papers.arxiv_2505_00791
