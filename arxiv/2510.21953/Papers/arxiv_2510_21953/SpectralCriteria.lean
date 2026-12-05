module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrián P. Bustamante, Alessandra Celletti,
   Christoph Lhotka, "The dynamics of the spin-spin problem in Celestial Mechanics",
   arXiv:2510.21953, https://arxiv.org/abs/2510.21953, DOI:
   https://doi.org/10.1016/j.cnsns.2024.108548. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Observability
public import PaperLib.Analysis.ODE.PlanarStability
public import PaperLib.Dynamics.Hamiltonian.ResonantTorus
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Conservative Block-Hamiltonian and Dissipative Spin-Spin Linearization Spectra

Reusable $4 \times 4$ spectral theory for the linearized Keplerian spin-orbit and spin-spin
equations of motion around resonant equilibria (`arXiv:2510.21953`, Sections 5 and 6):

1. **Conservative $4 \times 4$ block-Hamiltonian linearization**:
   `Papers.arxiv_2510_21953.conservativeSpinSpinMatrix`, trace/determinant biquadratic
   coefficients
   `Papers.arxiv_2510_21953.alphaCoeff` and `Papers.arxiv_2510_21953.betaCoeff`, reduction of
   the characteristic
   polynomial via `Dynamics.isRoot_charpoly_blockHamiltonianMatrix_iff` to the biquadratic
   $\mu^4 + \alpha \mu^2 + \beta = 0$, uncoupled spin-orbit factorization, and the discriminant
   identity $\alpha^2 - 4\beta = 4(a_1/C_1 - b_2/C_2)^2 + 16 a_2 b_1 / (C_1 C_2)$.
2. **Biquadratic stability and instability criteria**:
   exact purely imaginary root characterization (`0 ≤ α`, `0 ≤ β`, `0 ≤ α^2 - 4*β`), strict
   nonvanishing imaginary part when `0 < α` and `0 < β`, positive-real-part instability witnesses
   for negative discriminant (`α^2 - 4*β < 0`, Krein collision) and negative `β` (`β < 0`, saddle),
   and coupled/uncoupled corollaries on `conservativeSpinSpinMatrix`.
3. **Dissipative $4 \times 4$ linearization**:
   `Papers.arxiv_2510_21953.dissipativeSpinSpinMatrix`, coincidence with
   `conservativeSpinSpinMatrix` at
   zero damping (`γ₁ = 0`, `γ₂ = 0`), exact quartic/coupled characteristic polynomial formula,
   Hurwitz stability of the uncoupled dissipative spin-orbit system via
   `ODE.forall_re_neg_of_quadratic_iff` and `Matrix.isHurwitzStable_iff`, underdamped complex
   conjugate roots with negative real part, `γ₂ = 0` boundary purely imaginary eigenvalues, and
   overdamped real negative eigenvalues for `γ₁ ≥ √(-8 * a₁ * C₁)`.

## Main declarations

- `Papers.arxiv_2510_21953.conservativeSpinSpinMatrix`, `Papers.arxiv_2510_21953.alphaCoeff`,
  `Papers.arxiv_2510_21953.betaCoeff`,
  `Papers.arxiv_2510_21953.alphaCoeff_sq_sub_four_mul_betaCoeff`,
  `Papers.arxiv_2510_21953.isRoot_charpoly_conservativeSpinSpinMatrix_iff`,
  `Papers.arxiv_2510_21953.isRoot_charpoly_conservativeSpinSpinMatrix_uncoupled_iff`.
- `Papers.arxiv_2510_21953.re_eq_zero_of_biquadratic_eq_zero`,
  `Papers.arxiv_2510_21953.re_eq_zero_and_im_ne_zero_of_biquadratic_eq_zero`,
  `Papers.arxiv_2510_21953.exists_re_pos_of_biquadratic_disc_neg`,
  `Papers.arxiv_2510_21953.exists_re_pos_of_biquadratic_beta_neg`.
- `Papers.arxiv_2510_21953.re_eq_zero_of_isRoot_conservativeSpinSpinMatrix`,
  `Papers.arxiv_2510_21953.re_eq_zero_and_im_ne_zero_of_isRoot_conservativeSpinSpinMatrix`,
  `Papers.arxiv_2510_21953.exists_re_pos_of_conservativeSpinSpinMatrix_disc_neg`,
  `Papers.arxiv_2510_21953.exists_re_pos_of_conservativeSpinSpinMatrix_beta_neg`.
- `Papers.arxiv_2510_21953.dissipativeSpinSpinMatrix`,
  `Papers.arxiv_2510_21953.dissipativeSpinSpinMatrix_zero_damping`,
  `Papers.arxiv_2510_21953.eval_charpoly_dissipativeSpinSpinMatrix`,
  `Papers.arxiv_2510_21953.isHurwitzStable_dissipativeSpinSpinMatrix_uncoupled`,
  `Papers.arxiv_2510_21953.re_neg_and_im_ne_zero_of_isRoot_dissipativeSpinSpinMatrix_uncoupled`.

## Source correspondence

Read against `CNSNS_2024.tex` (`arXiv:2510.21953`):
- Section 5.1.1 (`\eqref{EMlin}`, `\eqref{ab12}`, `\eqref{ab2}`, `\eqref{seceq}`,
  `\eqref{511bis}`) and Section 6 (`\eqref{eq2}`).
- Section 5.2 (`\eqref{eqdiss}`, `\eqref{g12}`, Remark `lines 656–666`).

## Formalization Notes

None.
-/

@[expose] public section

open Matrix Polynomial PaperLib

namespace Papers.arxiv_2510_21953

/-! ### 1. Conservative $4 \times 4$ Block-Hamiltonian Linearization -/

section Conservative

/-- The $4 \times 4$ conservative linearized spin-spin matrix in $(\xi_1, \xi_2, J_1, J_2)$
coordinates, expressed as `Dynamics.blockHamiltonianMatrix` with kinetic block
`Matrix.diagonal ![2 / C₁, 2 / C₂]` and restoring block `Matrix.of ![![-a₁, -b₁], ![-a₂, -b₂]]`. -/
noncomputable def conservativeSpinSpinMatrix (C₁ C₂ a₁ b₁ a₂ b₂ : ℝ) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  Dynamics.blockHamiltonianMatrix (Matrix.diagonal ![2 / C₁, 2 / C₂])
    (Matrix.of ![![-a₁, -b₁], ![-a₂, -b₂]])

/-- Defining formula for `conservativeSpinSpinMatrix`. -/
theorem conservativeSpinSpinMatrix_def (C₁ C₂ a₁ b₁ a₂ b₂ : ℝ) :
    conservativeSpinSpinMatrix C₁ C₂ a₁ b₁ a₂ b₂ =
      Dynamics.blockHamiltonianMatrix (Matrix.diagonal ![2 / C₁, 2 / C₂])
        (Matrix.of ![![-a₁, -b₁], ![-a₂, -b₂]]) := rfl

/-- Trace-type biquadratic coefficient $\alpha = -2 (a_1 / C_1 + b_2 / C_2)$ in the conservative
secular equation $\mu^4 + \alpha \mu^2 + \beta = 0$. -/
noncomputable def alphaCoeff (C₁ C₂ a₁ b₂ : ℝ) : ℝ := -2 * (a₁ / C₁ + b₂ / C₂)

/-- Defining formula for `alphaCoeff`. -/
theorem alphaCoeff_def (C₁ C₂ a₁ b₂ : ℝ) :
    alphaCoeff C₁ C₂ a₁ b₂ = -2 * (a₁ / C₁ + b₂ / C₂) := rfl

/-- Determinant-type biquadratic coefficient $\beta = \frac{4}{C_1 C_2} (a_1 b_2 - a_2 b_1)$ in the
conservative secular equation $\mu^4 + \alpha \mu^2 + \beta = 0$. -/
noncomputable def betaCoeff (C₁ C₂ a₁ b₁ a₂ b₂ : ℝ) : ℝ := 4 / (C₁ * C₂) * (a₁ * b₂ - a₂ * b₁)

/-- Defining formula for `betaCoeff`. -/
theorem betaCoeff_def (C₁ C₂ a₁ b₁ a₂ b₂ : ℝ) :
    betaCoeff C₁ C₂ a₁ b₁ a₂ b₂ = 4 / (C₁ * C₂) * (a₁ * b₂ - a₂ * b₁) := rfl

/-- Discriminant identity
$\alpha^2 - 4\beta = 4(a_1/C_1 - b_2/C_2)^2 + 16 a_2 b_1 / (C_1 C_2)$ (`\eqref{511bis}`). -/
theorem alphaCoeff_sq_sub_four_mul_betaCoeff {C₁ C₂ : ℝ} (hC₁ : C₁ ≠ 0) (hC₂ : C₂ ≠ 0)
    (a₁ b₁ a₂ b₂ : ℝ) :
    alphaCoeff C₁ C₂ a₁ b₂ ^ 2 - 4 * betaCoeff C₁ C₂ a₁ b₁ a₂ b₂ =
      4 * (a₁ / C₁ - b₂ / C₂) ^ 2 + 16 * (a₂ * b₁) / (C₁ * C₂) := by
  rw [alphaCoeff_def, betaCoeff_def]
  field_simp [hC₁, hC₂]
  ring

/-- Nonnegativity of `alphaCoeff` when `C₁, C₂ > 0` and `a₁, b₂ ≤ 0`. -/
theorem alphaCoeff_nonneg_of_nonpos {C₁ C₂ a₁ b₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (ha₁ : a₁ ≤ 0) (hb₂ : b₂ ≤ 0) : 0 ≤ alphaCoeff C₁ C₂ a₁ b₂ := by
  rw [alphaCoeff_def]
  have h₁ : a₁ / C₁ ≤ 0 := div_nonpos_of_nonpos_of_nonneg ha₁ hC₁.le
  have h₂ : b₂ / C₂ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hb₂ hC₂.le
  linarith

/-- Strict positivity of `alphaCoeff` when `C₁, C₂ > 0` and `a₁, b₂ < 0`. -/
theorem alphaCoeff_pos_of_neg {C₁ C₂ a₁ b₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (ha₁ : a₁ < 0) (hb₂ : b₂ < 0) : 0 < alphaCoeff C₁ C₂ a₁ b₂ := by
  rw [alphaCoeff_def]
  have h₁ : a₁ / C₁ < 0 := div_neg_of_neg_of_pos ha₁ hC₁
  have h₂ : b₂ / C₂ < 0 := div_neg_of_neg_of_pos hb₂ hC₂
  linarith

/-- Nonnegativity of `betaCoeff` when `C₁, C₂ > 0` and `a₁ * b₂ - a₂ * b₁ ≥ 0`. -/
theorem betaCoeff_nonneg_of_nonneg {C₁ C₂ a₁ b₁ a₂ b₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hdet : 0 ≤ a₁ * b₂ - a₂ * b₁) : 0 ≤ betaCoeff C₁ C₂ a₁ b₁ a₂ b₂ := by
  rw [betaCoeff_def]
  exact mul_nonneg (div_nonneg (by norm_num) (mul_pos hC₁ hC₂).le) hdet

/-- Strict positivity of `betaCoeff` when `C₁, C₂ > 0` and `a₁ * b₂ - a₂ * b₁ > 0`. -/
theorem betaCoeff_pos_of_pos {C₁ C₂ a₁ b₁ a₂ b₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hdet : 0 < a₁ * b₂ - a₂ * b₁) : 0 < betaCoeff C₁ C₂ a₁ b₁ a₂ b₂ := by
  rw [betaCoeff_def]
  exact mul_pos (div_pos (by norm_num) (mul_pos hC₁ hC₂)) hdet

/-- Negativity of `betaCoeff` when `C₁, C₂ > 0` and `a₁ * b₂ - a₂ * b₁ < 0`. -/
theorem betaCoeff_neg_of_neg {C₁ C₂ a₁ b₁ a₂ b₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hdet : a₁ * b₂ - a₂ * b₁ < 0) : betaCoeff C₁ C₂ a₁ b₁ a₂ b₂ < 0 := by
  rw [betaCoeff_def]
  exact mul_neg_of_pos_of_neg (div_pos (by norm_num) (mul_pos hC₁ hC₂)) hdet

/-- **Conservative $4 \times 4$ biquadratic secular equation**: for `C₁ ≠ 0` and `C₂ ≠ 0`,
$\mu \in \mathbb{C}$ is an eigenvalue of `conservativeSpinSpinMatrix C₁ C₂ a₁ b₁ a₂ b₂` if and
only if $\mu^4 + \alpha \mu^2 + \beta = 0$. -/
theorem isRoot_charpoly_conservativeSpinSpinMatrix_iff
    {C₁ C₂ a₁ b₁ a₂ b₂ : ℝ} (hC₁ : C₁ ≠ 0) (hC₂ : C₂ ≠ 0) (μ : ℂ) :
    ((conservativeSpinSpinMatrix C₁ C₂ a₁ b₁ a₂ b₂).map (algebraMap ℝ ℂ)).charpoly.IsRoot μ ↔
      μ ^ 4 + (alphaCoeff C₁ C₂ a₁ b₂ : ℂ) * μ ^ 2 +
        (betaCoeff C₁ C₂ a₁ b₁ a₂ b₂ : ℂ) = 0 := by
  rw [conservativeSpinSpinMatrix_def, Dynamics.isRoot_charpoly_blockHamiltonianMatrix_iff,
    Polynomial.IsRoot]
  set M : Matrix (Fin 2) (Fin 2) ℝ :=
    -(Matrix.diagonal ![2 / C₁, 2 / C₂] * Matrix.of ![![-a₁, -b₁], ![-a₂, -b₂]])
  have hM : (M.map (algebraMap ℝ ℂ)).charpoly.eval (μ ^ 2) = 0 ↔
      ODE.IsPlanarCharRoot (M 0 0) (M 0 1) (M 1 0) (M 1 1) (μ ^ 2) := by
    have hmap : M.map (algebraMap ℝ ℂ) = M.map Complex.ofReal := rfl
    rw [hmap]
    exact ODE.isPlanarCharRoot_iff_charpoly M (μ ^ 2)
  rw [hM, ODE.isPlanarCharRoot_iff]
  have h00 : M 0 0 = 2 * a₁ / C₁ := by
    simp [M, Matrix.mul_apply, Fin.sum_univ_two, div_mul_eq_mul_div]
  have h01 : M 0 1 = 2 * b₁ / C₁ := by
    simp [M, Matrix.mul_apply, Fin.sum_univ_two, div_mul_eq_mul_div]
  have h10 : M 1 0 = 2 * a₂ / C₂ := by
    simp [M, Matrix.mul_apply, Fin.sum_univ_two, div_mul_eq_mul_div]
  have h11 : M 1 1 = 2 * b₂ / C₂ := by
    simp [M, Matrix.mul_apply, Fin.sum_univ_two, div_mul_eq_mul_div]
  rw [h00, h01, h10, h11]
  have hC₁C : (C₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hC₁
  have hC₂C : (C₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hC₂
  have hid :
      (μ ^ 2) ^ 2 -
          (((2 * a₁ / C₁ + 2 * b₂ / C₂ : ℝ) : ℂ)) * μ ^ 2 +
          (((2 * a₁ / C₁) * (2 * b₂ / C₂) - (2 * b₁ / C₁) * (2 * a₂ / C₂) : ℝ) : ℂ) =
        μ ^ 4 + (alphaCoeff C₁ C₂ a₁ b₂ : ℂ) * μ ^ 2 +
          (betaCoeff C₁ C₂ a₁ b₁ a₂ b₂ : ℂ) := by
    rw [alphaCoeff_def, betaCoeff_def]
    push_cast
    field_simp [hC₁C, hC₂C]
    ring
  rw [hid]

/-- **Uncoupled conservative spin-orbit factorization**: when `a₂ = 0` and `b₁ = 0` (with
`C₁ ≠ 0` and `C₂ ≠ 0`), $\mu \in \mathbb{C}$ is an eigenvalue of
`conservativeSpinSpinMatrix C₁ C₂ a₁ 0 0 b₂` if and only if
$(\mu^2 - 2 a_1 / C_1)(\mu^2 - 2 b_2 / C_2) = 0$. -/
theorem isRoot_charpoly_conservativeSpinSpinMatrix_uncoupled_iff
    {C₁ C₂ a₁ b₂ : ℝ} (hC₁ : C₁ ≠ 0) (hC₂ : C₂ ≠ 0) (μ : ℂ) :
    ((conservativeSpinSpinMatrix C₁ C₂ a₁ 0 0 b₂).map (algebraMap ℝ ℂ)).charpoly.IsRoot μ ↔
      (μ ^ 2 - (2 * a₁ / C₁ : ℂ)) * (μ ^ 2 - (2 * b₂ / C₂ : ℂ)) = 0 := by
  rw [isRoot_charpoly_conservativeSpinSpinMatrix_iff hC₁ hC₂]
  have hC₁C : (C₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hC₁
  have hC₂C : (C₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hC₂
  have hid :
      μ ^ 4 + (alphaCoeff C₁ C₂ a₁ b₂ : ℂ) * μ ^ 2 +
          (betaCoeff C₁ C₂ a₁ 0 0 b₂ : ℂ) =
        (μ ^ 2 - (2 * a₁ / C₁ : ℂ)) * (μ ^ 2 - (2 * b₂ / C₂ : ℂ)) := by
    rw [alphaCoeff_def, betaCoeff_def]
    push_cast
    field_simp [hC₁C, hC₂C]
    ring
  rw [hid]

end Conservative

/-! ### 2. Biquadratic Spectral Stability and Instability Criteria -/

section Biquadratic

private lemma re_eq_zero_of_sq_eq_nonpos {r : ℝ} (hr : r ≤ 0) {μ : ℂ} (hμ : μ ^ 2 = (r : ℂ)) :
    μ.re = 0 := by
  have him : 2 * μ.re * μ.im = 0 := by
    have h0 := congrArg Complex.im hμ
    simp only [sq, Complex.mul_im, Complex.ofReal_im] at h0
    linarith
  have hre : μ.re ^ 2 - μ.im ^ 2 = r := by
    simpa [sq, Complex.mul_re, Complex.ofReal_re] using congrArg Complex.re hμ
  rcases mul_eq_zero.mp him with h2re | him0
  · exact mul_eq_zero.mp h2re |>.resolve_left two_ne_zero
  · rw [him0] at hre
    have hsq0 : μ.re ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg μ.re)
    exact sq_eq_zero_iff.mp hsq0

/-- **Biquadratic elliptic stability criterion**: if `0 ≤ α`, `0 ≤ β`, and `0 ≤ α ^ 2 - 4 * β`,
then every complex root `μ` of $\mu^4 + \alpha \mu^2 + \beta = 0$ satisfies `μ.re = 0`. -/
theorem re_eq_zero_of_biquadratic_eq_zero {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hdisc : 0 ≤ α ^ 2 - 4 * β) {μ : ℂ}
    (hμ : μ ^ 4 + (α : ℂ) * μ ^ 2 + (β : ℂ) = 0) : μ.re = 0 := by
  set s : ℝ := Real.sqrt (α ^ 2 - 4 * β)
  have hs_sq : s ^ 2 = α ^ 2 - 4 * β := Real.sq_sqrt hdisc
  have hs_le : s ≤ α := by
    rw [← Real.sqrt_sq hα]
    exact Real.sqrt_le_sqrt (by linarith)
  set r₁ : ℝ := (-α + s) / 2
  set r₂ : ℝ := (-α - s) / 2
  have hfac :
      (μ ^ 2 - (r₁ : ℂ)) * (μ ^ 2 - (r₂ : ℂ)) = μ ^ 4 + (α : ℂ) * μ ^ 2 + (β : ℂ) := by
    have hs_sqC : (s : ℂ) ^ 2 = (α : ℂ) ^ 2 - 4 * (β : ℂ) := by exact_mod_cast hs_sq
    dsimp [r₁, r₂]
    push_cast
    linear_combination -(1 / 4 : ℂ) * hs_sqC
  rw [← hfac, mul_eq_zero] at hμ
  rcases hμ with h1 | h2
  · exact re_eq_zero_of_sq_eq_nonpos (by dsimp [r₁]; linarith) (sub_eq_zero.mp h1)
  · have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
    exact re_eq_zero_of_sq_eq_nonpos (by dsimp [r₂]; linarith) (sub_eq_zero.mp h2)

/-- **Strict biquadratic elliptic stability criterion**: if `0 < α`, `0 < β`, and
`0 ≤ α ^ 2 - 4 * β`, then every complex root `μ` of $\mu^4 + \alpha \mu^2 + \beta = 0$ is purely
imaginary and nonzero (`μ.re = 0 ∧ μ.im ≠ 0`). -/
theorem re_eq_zero_and_im_ne_zero_of_biquadratic_eq_zero {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hdisc : 0 ≤ α ^ 2 - 4 * β) {μ : ℂ}
    (hμ : μ ^ 4 + (α : ℂ) * μ ^ 2 + (β : ℂ) = 0) : μ.re = 0 ∧ μ.im ≠ 0 := by
  have hre : μ.re = 0 := re_eq_zero_of_biquadratic_eq_zero hα.le hβ.le hdisc hμ
  refine ⟨hre, fun him ↦ ?_⟩
  have hμ0 : μ = 0 := Complex.ext hre him
  rw [hμ0] at hμ
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
    zero_add, Complex.ofReal_eq_zero] at hμ
  exact hβ.ne' hμ

/-- **Krein-collision biquadratic instability**: if `α ^ 2 - 4 * β < 0`, then
$\mu^4 + \alpha \mu^2 + \beta = 0$ admits a root $\mu \in \mathbb{C}$ with `0 < μ.re`. -/
theorem exists_re_pos_of_biquadratic_disc_neg {α β : ℝ} (hdisc : α ^ 2 - 4 * β < 0) :
    ∃ μ : ℂ, 0 < μ.re ∧ μ ^ 4 + (α : ℂ) * μ ^ 2 + (β : ℂ) = 0 := by
  have hβ_pos : 0 < β := by nlinarith [sq_nonneg α]
  set r : ℝ := Real.sqrt β
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hβ_pos
  have hr_sq : r ^ 2 = β := Real.sq_sqrt hβ_pos.le
  have hα_lt : α ^ 2 < (2 * r) ^ 2 := by nlinarith [hr_sq]
  have hα_abs : |α| < 2 * r := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (by linarith : 0 ≤ 2 * r)]
    exact Real.sqrt_lt_sqrt (sq_nonneg α) hα_lt
  have hsub_pos : 0 < 2 * r - α := by linarith [(abs_lt.mp hα_abs).2]
  have hadd_pos : 0 < 2 * r + α := by linarith [(abs_lt.mp hα_abs).1]
  set u : ℝ := Real.sqrt (2 * r - α) / 2
  set v : ℝ := Real.sqrt (2 * r + α) / 2
  have hu_pos : 0 < u := div_pos (Real.sqrt_pos.mpr hsub_pos) two_pos
  have hu_sq : u ^ 2 = (2 * r - α) / 4 := by
    dsimp [u]
    rw [div_pow, Real.sq_sqrt hsub_pos.le]
    norm_num
  have hv_sq : v ^ 2 = (2 * r + α) / 4 := by
    dsimp [v]
    rw [div_pow, Real.sq_sqrt hadd_pos.le]
    norm_num
  have huv : 2 * u * v = Real.sqrt (4 * β - α ^ 2) / 2 := by
    dsimp [u, v]
    rw [show 2 * (Real.sqrt (2 * r - α) / 2) * (Real.sqrt (2 * r + α) / 2) =
        (Real.sqrt (2 * r - α) * Real.sqrt (2 * r + α)) / 2 by ring,
      ← Real.sqrt_mul hsub_pos.le]
    congr 2
    nlinarith [hr_sq]
  set μ : ℂ := ⟨u, v⟩
  refine ⟨μ, hu_pos, ?_⟩
  have hμ_sq : μ ^ 2 = ⟨-α / 2, Real.sqrt (4 * β - α ^ 2) / 2⟩ := by
    apply Complex.ext
    · dsimp [μ]
      rw [sq, Complex.mul_re]
      linarith [show u * u = u ^ 2 by ring, show v * v = v ^ 2 by ring, hu_sq, hv_sq]
    · dsimp [μ]
      rw [sq, Complex.mul_im]
      linarith [show u * v + v * u = 2 * u * v by ring, huv]
  have hsqrt_sq : Real.sqrt (4 * β - α ^ 2) ^ 2 = 4 * β - α ^ 2 :=
    Real.sq_sqrt (by linarith)
  rw [show μ ^ 4 = (μ ^ 2) ^ 2 by ring, hμ_sq]
  apply Complex.ext
  · rw [sq, Complex.add_re, Complex.add_re, Complex.mul_re]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.zero_re]
    linear_combination -(1 / 4 : ℝ) * hsqrt_sq
  · rw [sq, Complex.add_im, Complex.add_im, Complex.mul_im]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.zero_im]
    ring

/-- **Saddle biquadratic instability**: if `β < 0`, then $\mu^4 + \alpha \mu^2 + \beta = 0$ admits
a positive real (hence `0 < μ.re`) root $\mu \in \mathbb{C}$. -/
theorem exists_re_pos_of_biquadratic_beta_neg (α : ℝ) {β : ℝ} (hβ : β < 0) :
    ∃ μ : ℂ, 0 < μ.re ∧ μ ^ 4 + (α : ℂ) * μ ^ 2 + (β : ℂ) = 0 := by
  obtain ⟨r, hr_pos, hr_root⟩ :=
    ODE.exists_pos_of_isPlanarCharRoot_of_det_neg (a := (0 : ℝ)) (b := 1) (c := -β) (d := -α)
      (by linarith)
  rw [ODE.isPlanarCharRoot_iff] at hr_root
  have hr_real : r ^ 2 + α * r + β = 0 := by
    have hrC : ((r ^ 2 + α * r + β : ℝ) : ℂ) = 0 := by
      simpa [zero_add, neg_mul, sub_eq_add_neg] using hr_root
    exact Complex.ofReal_eq_zero.mp hrC
  set μ0 : ℝ := Real.sqrt r
  have hμ0_pos : 0 < μ0 := Real.sqrt_pos.mpr hr_pos
  have hμ0_sq : μ0 ^ 2 = r := Real.sq_sqrt hr_pos.le
  refine ⟨(μ0 : ℂ), by simpa using hμ0_pos, ?_⟩
  have hreal : μ0 ^ 4 + α * μ0 ^ 2 + β = 0 := by
    rw [show μ0 ^ 4 = (μ0 ^ 2) ^ 2 by ring, hμ0_sq]
    exact hr_real
  exact_mod_cast hreal

end Biquadratic

/-! ### 3. Spectral Criteria for `conservativeSpinSpinMatrix` -/

section ConservativeCriteria

/-- If `C₁ ≠ 0`, `C₂ ≠ 0`, `0 ≤ alphaCoeff`, `0 ≤ betaCoeff`, and `0 ≤ alphaCoeff^2 - 4*betaCoeff`,
then every eigenvalue of `conservativeSpinSpinMatrix C₁ C₂ a₁ b₁ a₂ b₂` has zero real part. -/
theorem re_eq_zero_of_isRoot_conservativeSpinSpinMatrix
    {C₁ C₂ a₁ b₁ a₂ b₂ : ℝ} (hC₁ : C₁ ≠ 0) (hC₂ : C₂ ≠ 0)
    (hα : 0 ≤ alphaCoeff C₁ C₂ a₁ b₂)
    (hβ : 0 ≤ betaCoeff C₁ C₂ a₁ b₁ a₂ b₂)
    (hdisc : 0 ≤ alphaCoeff C₁ C₂ a₁ b₂ ^ 2 - 4 * betaCoeff C₁ C₂ a₁ b₁ a₂ b₂)
    {μ : ℂ}
    (hμ : ((conservativeSpinSpinMatrix C₁ C₂ a₁ b₁ a₂ b₂).map (algebraMap ℝ ℂ)).charpoly.IsRoot μ) :
    μ.re = 0 :=
  re_eq_zero_of_biquadratic_eq_zero hα hβ hdisc
    ((isRoot_charpoly_conservativeSpinSpinMatrix_iff hC₁ hC₂ μ).mp hμ)

/-- If `C₁ ≠ 0`, `C₂ ≠ 0`, `0 < alphaCoeff`, `0 < betaCoeff`, and `0 ≤ alphaCoeff^2 - 4*betaCoeff`,
then every eigenvalue of `conservativeSpinSpinMatrix C₁ C₂ a₁ b₁ a₂ b₂` is purely imaginary and
nonzero (`μ.re = 0 ∧ μ.im ≠ 0`). -/
theorem re_eq_zero_and_im_ne_zero_of_isRoot_conservativeSpinSpinMatrix
    {C₁ C₂ a₁ b₁ a₂ b₂ : ℝ} (hC₁ : C₁ ≠ 0) (hC₂ : C₂ ≠ 0)
    (hα : 0 < alphaCoeff C₁ C₂ a₁ b₂)
    (hβ : 0 < betaCoeff C₁ C₂ a₁ b₁ a₂ b₂)
    (hdisc : 0 ≤ alphaCoeff C₁ C₂ a₁ b₂ ^ 2 - 4 * betaCoeff C₁ C₂ a₁ b₁ a₂ b₂)
    {μ : ℂ}
    (hμ : ((conservativeSpinSpinMatrix C₁ C₂ a₁ b₁ a₂ b₂).map (algebraMap ℝ ℂ)).charpoly.IsRoot μ) :
    μ.re = 0 ∧ μ.im ≠ 0 :=
  re_eq_zero_and_im_ne_zero_of_biquadratic_eq_zero hα hβ hdisc
    ((isRoot_charpoly_conservativeSpinSpinMatrix_iff hC₁ hC₂ μ).mp hμ)

/-- If `C₁ ≠ 0`, `C₂ ≠ 0`, and `alphaCoeff ^ 2 - 4 * betaCoeff < 0`, then
`conservativeSpinSpinMatrix C₁ C₂ a₁ b₁ a₂ b₂` has a complex eigenvalue with `0 < μ.re`. -/
theorem exists_re_pos_of_conservativeSpinSpinMatrix_disc_neg
    {C₁ C₂ a₁ b₁ a₂ b₂ : ℝ} (hC₁ : C₁ ≠ 0) (hC₂ : C₂ ≠ 0)
    (hdisc : alphaCoeff C₁ C₂ a₁ b₂ ^ 2 - 4 * betaCoeff C₁ C₂ a₁ b₁ a₂ b₂ < 0) :
    ∃ μ : ℂ, 0 < μ.re ∧
      ((conservativeSpinSpinMatrix C₁ C₂ a₁ b₁ a₂ b₂).map (algebraMap ℝ ℂ)).charpoly.IsRoot μ := by
  obtain ⟨μ, hre, hroot⟩ := exists_re_pos_of_biquadratic_disc_neg hdisc
  exact ⟨μ, hre, (isRoot_charpoly_conservativeSpinSpinMatrix_iff hC₁ hC₂ μ).mpr hroot⟩

/-- If `C₁ ≠ 0`, `C₂ ≠ 0`, and `betaCoeff < 0`, then `conservativeSpinSpinMatrix C₁ C₂ a₁ b₁ a₂ b₂`
has a complex eigenvalue with `0 < μ.re`. -/
theorem exists_re_pos_of_conservativeSpinSpinMatrix_beta_neg
    {C₁ C₂ a₁ b₁ a₂ b₂ : ℝ} (hC₁ : C₁ ≠ 0) (hC₂ : C₂ ≠ 0)
    (hβ : betaCoeff C₁ C₂ a₁ b₁ a₂ b₂ < 0) :
    ∃ μ : ℂ, 0 < μ.re ∧
      ((conservativeSpinSpinMatrix C₁ C₂ a₁ b₁ a₂ b₂).map (algebraMap ℝ ℂ)).charpoly.IsRoot μ := by
  obtain ⟨μ, hre, hroot⟩ := exists_re_pos_of_biquadratic_beta_neg (alphaCoeff C₁ C₂ a₁ b₂) hβ
  exact ⟨μ, hre, (isRoot_charpoly_conservativeSpinSpinMatrix_iff hC₁ hC₂ μ).mpr hroot⟩

/-- Parameter-sign version of `re_eq_zero_of_isRoot_conservativeSpinSpinMatrix`: if `0 < C₁`,
`0 < C₂`, `a₁ ≤ 0`, `b₂ ≤ 0`, `0 ≤ a₁ * b₂ - a₂ * b₁`, and `0 ≤ a₂ * b₁`, then every eigenvalue
of `conservativeSpinSpinMatrix C₁ C₂ a₁ b₁ a₂ b₂` has `μ.re = 0`. -/
theorem re_eq_zero_of_isRoot_conservativeSpinSpinMatrix_of_nonpos
    {C₁ C₂ a₁ b₁ a₂ b₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (ha₁ : a₁ ≤ 0) (hb₂ : b₂ ≤ 0)
    (hdet : 0 ≤ a₁ * b₂ - a₂ * b₁) (hcoup : 0 ≤ a₂ * b₁)
    {μ : ℂ}
    (hμ : ((conservativeSpinSpinMatrix C₁ C₂ a₁ b₁ a₂ b₂).map (algebraMap ℝ ℂ)).charpoly.IsRoot μ) :
    μ.re = 0 := by
  refine re_eq_zero_of_isRoot_conservativeSpinSpinMatrix hC₁.ne' hC₂.ne'
    (alphaCoeff_nonneg_of_nonpos hC₁ hC₂ ha₁ hb₂)
    (betaCoeff_nonneg_of_nonneg hC₁ hC₂ hdet) ?_ hμ
  rw [alphaCoeff_sq_sub_four_mul_betaCoeff hC₁.ne' hC₂.ne']
  exact add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
    (div_nonneg (mul_nonneg (by norm_num) hcoup) (mul_pos hC₁ hC₂).le)

/-- Parameter-sign version of `re_eq_zero_and_im_ne_zero_of_isRoot_conservativeSpinSpinMatrix`:
if `0 < C₁`, `0 < C₂`, `a₁ < 0`, `b₂ < 0`, `0 < a₁ * b₂ - a₂ * b₁`, and `0 ≤ a₂ * b₁`, then every
eigenvalue of `conservativeSpinSpinMatrix C₁ C₂ a₁ b₁ a₂ b₂` satisfies `μ.re = 0 ∧ μ.im ≠ 0`. -/
theorem re_eq_zero_and_im_ne_zero_of_isRoot_conservativeSpinSpinMatrix_of_neg
    {C₁ C₂ a₁ b₁ a₂ b₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (ha₁ : a₁ < 0) (hb₂ : b₂ < 0)
    (hdet : 0 < a₁ * b₂ - a₂ * b₁) (hcoup : 0 ≤ a₂ * b₁)
    {μ : ℂ}
    (hμ : ((conservativeSpinSpinMatrix C₁ C₂ a₁ b₁ a₂ b₂).map (algebraMap ℝ ℂ)).charpoly.IsRoot μ) :
    μ.re = 0 ∧ μ.im ≠ 0 := by
  refine re_eq_zero_and_im_ne_zero_of_isRoot_conservativeSpinSpinMatrix hC₁.ne' hC₂.ne'
    (alphaCoeff_pos_of_neg hC₁ hC₂ ha₁ hb₂)
    (betaCoeff_pos_of_pos hC₁ hC₂ hdet) ?_ hμ
  rw [alphaCoeff_sq_sub_four_mul_betaCoeff hC₁.ne' hC₂.ne']
  exact add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
    (div_nonneg (mul_nonneg (by norm_num) hcoup) (mul_pos hC₁ hC₂).le)

/-- Parameter-sign instability when `a₁ * b₂ - a₂ * b₁ < 0` and `0 < C₁, 0 < C₂`. -/
theorem exists_re_pos_of_conservativeSpinSpinMatrix_of_det_neg
    {C₁ C₂ a₁ b₁ a₂ b₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hdet : a₁ * b₂ - a₂ * b₁ < 0) :
    ∃ μ : ℂ, 0 < μ.re ∧
      ((conservativeSpinSpinMatrix C₁ C₂ a₁ b₁ a₂ b₂).map (algebraMap ℝ ℂ)).charpoly.IsRoot μ :=
  exists_re_pos_of_conservativeSpinSpinMatrix_beta_neg hC₁.ne' hC₂.ne'
    (betaCoeff_neg_of_neg hC₁ hC₂ hdet)

/-- Parameter-sign Krein-collision instability when
`(a₁ / C₁ - b₂ / C₂) ^ 2 + 4 * (a₂ * b₁) / (C₁ * C₂) < 0` and `0 < C₁, 0 < C₂`. -/
theorem exists_re_pos_of_conservativeSpinSpinMatrix_of_disc_neg
    {C₁ C₂ a₁ b₁ a₂ b₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hdisc : (a₁ / C₁ - b₂ / C₂) ^ 2 + 4 * (a₂ * b₁) / (C₁ * C₂) < 0) :
    ∃ μ : ℂ, 0 < μ.re ∧
      ((conservativeSpinSpinMatrix C₁ C₂ a₁ b₁ a₂ b₂).map (algebraMap ℝ ℂ)).charpoly.IsRoot μ := by
  refine exists_re_pos_of_conservativeSpinSpinMatrix_disc_neg hC₁.ne' hC₂.ne' ?_
  rw [alphaCoeff_sq_sub_four_mul_betaCoeff hC₁.ne' hC₂.ne',
    show 4 * (a₁ / C₁ - b₂ / C₂) ^ 2 + 16 * (a₂ * b₁) / (C₁ * C₂) =
      4 * ((a₁ / C₁ - b₂ / C₂) ^ 2 + 4 * (a₂ * b₁) / (C₁ * C₂)) by ring]
  linarith

/-- **Uncoupled conservative spin-orbit stability (weak)**: when `a₂ = 0`, `b₁ = 0`, `0 < C₁`,
`0 < C₂`, `a₁ ≤ 0`, and `b₂ ≤ 0`, every eigenvalue of `conservativeSpinSpinMatrix C₁ C₂ a₁ 0 0 b₂`
has `μ.re = 0`. -/
theorem re_eq_zero_of_isRoot_conservativeSpinSpinMatrix_uncoupled
    {C₁ C₂ a₁ b₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (ha₁ : a₁ ≤ 0) (hb₂ : b₂ ≤ 0) {μ : ℂ}
    (hμ : ((conservativeSpinSpinMatrix C₁ C₂ a₁ 0 0 b₂).map (algebraMap ℝ ℂ)).charpoly.IsRoot μ) :
    μ.re = 0 := by
  rw [isRoot_charpoly_conservativeSpinSpinMatrix_uncoupled_iff hC₁.ne' hC₂.ne', mul_eq_zero] at hμ
  rcases hμ with h1 | h2
  · have hsq : μ ^ 2 = ((2 * a₁ / C₁ : ℝ) : ℂ) := by
      simpa using sub_eq_zero.mp h1
    exact re_eq_zero_of_sq_eq_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hC₁.le) hsq
  · have hsq : μ ^ 2 = ((2 * b₂ / C₂ : ℝ) : ℂ) := by
      simpa using sub_eq_zero.mp h2
    exact re_eq_zero_of_sq_eq_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hC₂.le) hsq

/-- **Uncoupled conservative spin-orbit stability (strict)**: when `a₂ = 0`, `b₁ = 0`, `0 < C₁`,
`0 < C₂`, `a₁ < 0`, and `b₂ < 0`, every eigenvalue of `conservativeSpinSpinMatrix C₁ C₂ a₁ 0 0 b₂`
is purely imaginary and nonzero (`μ.re = 0 ∧ μ.im ≠ 0`). -/
theorem re_eq_zero_and_im_ne_zero_of_isRoot_conservativeSpinSpinMatrix_uncoupled
    {C₁ C₂ a₁ b₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (ha₁ : a₁ < 0) (hb₂ : b₂ < 0) {μ : ℂ}
    (hμ : ((conservativeSpinSpinMatrix C₁ C₂ a₁ 0 0 b₂).map (algebraMap ℝ ℂ)).charpoly.IsRoot μ) :
    μ.re = 0 ∧ μ.im ≠ 0 := by
  refine re_eq_zero_and_im_ne_zero_of_isRoot_conservativeSpinSpinMatrix_of_neg hC₁ hC₂ ha₁ hb₂
    ?_ (by norm_num) hμ
  simpa using mul_pos_of_neg_of_neg ha₁ hb₂

/-- **Uncoupled conservative spin-orbit instability**: when `a₂ = 0`, `b₁ = 0`, `0 < C₁`, `0 < C₂`,
and `0 < a₁ ∨ 0 < b₂`, `conservativeSpinSpinMatrix C₁ C₂ a₁ 0 0 b₂` admits an eigenvalue with
`0 < μ.re`. -/
theorem exists_re_pos_of_conservativeSpinSpinMatrix_uncoupled_pos
    {C₁ C₂ a₁ b₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hpos : 0 < a₁ ∨ 0 < b₂) :
    ∃ μ : ℂ, 0 < μ.re ∧
      ((conservativeSpinSpinMatrix C₁ C₂ a₁ 0 0 b₂).map (algebraMap ℝ ℂ)).charpoly.IsRoot μ := by
  rcases hpos with ha₁ | hb₂
  · set r : ℝ := 2 * a₁ / C₁
    have hr : 0 < r := div_pos (by linarith) hC₁
    refine ⟨(Real.sqrt r : ℂ), by simpa using Real.sqrt_pos.mpr hr, ?_⟩
    rw [isRoot_charpoly_conservativeSpinSpinMatrix_uncoupled_iff hC₁.ne' hC₂.ne', mul_eq_zero]
    left
    have hsq : ((Real.sqrt r : ℂ)) ^ 2 = (2 * a₁ / C₁ : ℂ) := by
      have : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr.le
      have hC : ((Real.sqrt r ^ 2 : ℝ) : ℂ) = ((2 * a₁ / C₁ : ℝ) : ℂ) := by exact_mod_cast this
      simpa using hC
    exact sub_eq_zero.mpr hsq
  · set r : ℝ := 2 * b₂ / C₂
    have hr : 0 < r := div_pos (by linarith) hC₂
    refine ⟨(Real.sqrt r : ℂ), by simpa using Real.sqrt_pos.mpr hr, ?_⟩
    rw [isRoot_charpoly_conservativeSpinSpinMatrix_uncoupled_iff hC₁.ne' hC₂.ne', mul_eq_zero]
    right
    have hsq : ((Real.sqrt r : ℂ)) ^ 2 = (2 * b₂ / C₂ : ℂ) := by
      have : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr.le
      have hC : ((Real.sqrt r ^ 2 : ℝ) : ℂ) = ((2 * b₂ / C₂ : ℝ) : ℂ) := by exact_mod_cast this
      simpa using hC
    exact sub_eq_zero.mpr hsq

end ConservativeCriteria

/-! ### 4. Dissipative $4 \times 4$ Spin-Spin Linearization -/

section Dissipative

/-- The $4 \times 4$ dissipative linearized spin-spin matrix (`\eqref{eqdiss}`) in
$(\xi_1, \xi_2, J_1, J_2)$ coordinates:
`Matrix.fromBlocks 0 (diagonal ![2 / C₁, 2 / C₂]) (of ![![a₁, b₁], ![a₂, b₂]])` with bottom-right
block `diagonal ![-γ₁ / C₁, -γ₂ / C₂]`. -/
noncomputable def dissipativeSpinSpinMatrix (C₁ C₂ γ₁ γ₂ a₁ b₁ a₂ b₂ : ℝ) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  Matrix.fromBlocks 0 (Matrix.diagonal ![2 / C₁, 2 / C₂])
    (Matrix.of ![![a₁, b₁], ![a₂, b₂]]) (Matrix.diagonal ![-γ₁ / C₁, -γ₂ / C₂])

/-- Defining formula for `dissipativeSpinSpinMatrix`. -/
theorem dissipativeSpinSpinMatrix_def (C₁ C₂ γ₁ γ₂ a₁ b₁ a₂ b₂ : ℝ) :
    dissipativeSpinSpinMatrix C₁ C₂ γ₁ γ₂ a₁ b₁ a₂ b₂ =
      Matrix.fromBlocks 0 (Matrix.diagonal ![2 / C₁, 2 / C₂])
        (Matrix.of ![![a₁, b₁], ![a₂, b₂]]) (Matrix.diagonal ![-γ₁ / C₁, -γ₂ / C₂]) := rfl

/-- At zero damping `γ₁ = 0` and `γ₂ = 0`, `dissipativeSpinSpinMatrix` coincides identically with
`conservativeSpinSpinMatrix`. -/
@[simp]
theorem dissipativeSpinSpinMatrix_zero_damping (C₁ C₂ a₁ b₁ a₂ b₂ : ℝ) :
    dissipativeSpinSpinMatrix C₁ C₂ 0 0 a₁ b₁ a₂ b₂ =
      conservativeSpinSpinMatrix C₁ C₂ a₁ b₁ a₂ b₂ := by
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [dissipativeSpinSpinMatrix_def, conservativeSpinSpinMatrix_def,
      Dynamics.blockHamiltonianMatrix_def]

/-- **Dissipative $4 \times 4$ characteristic polynomial identity** (Remark `lines 656–666`):
evaluating the complexified characteristic polynomial of `dissipativeSpinSpinMatrix` at `μ : ℂ`
equals `(μ^2 + (γ₁/C₁)*μ - 2*a₁/C₁) * (μ^2 + (γ₂/C₂)*μ - 2*b₂/C₂) - 4*a₂*b₁/(C₁*C₂)`. -/
theorem eval_charpoly_dissipativeSpinSpinMatrix (C₁ C₂ γ₁ γ₂ a₁ b₁ a₂ b₂ : ℝ) (μ : ℂ) :
    ((dissipativeSpinSpinMatrix C₁ C₂ γ₁ γ₂ a₁ b₁ a₂ b₂).map (algebraMap ℝ ℂ)).charpoly.eval μ =
      (μ ^ 2 + (γ₁ / C₁ : ℂ) * μ - (2 * a₁ / C₁ : ℂ)) *
        (μ ^ 2 + (γ₂ / C₂ : ℂ) * μ - (2 * b₂ / C₂ : ℂ)) -
      (4 / (C₁ * C₂) * a₂ * b₁ : ℂ) := by
  set AC : Matrix (Fin 2) (Fin 2) ℂ :=
    (Matrix.diagonal ![2 / C₁, 2 / C₂]).map (algebraMap ℝ ℂ)
  set BC : Matrix (Fin 2) (Fin 2) ℂ :=
    (Matrix.of ![![a₁, b₁], ![a₂, b₂]]).map (algebraMap ℝ ℂ)
  set DC : Matrix (Fin 2) (Fin 2) ℂ :=
    (Matrix.diagonal ![-γ₁ / C₁, -γ₂ / C₂]).map (algebraMap ℝ ℂ)
  have hchar :
      ((dissipativeSpinSpinMatrix C₁ C₂ γ₁ γ₂ a₁ b₁ a₂ b₂).map (algebraMap ℝ ℂ)).charpoly.eval μ =
        (Matrix.fromBlocks (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) (-AC) (-BC) (μ • 1 - DC)).det := by
    rw [Matrix.eval_charpoly]
    congr 1
    ext (i | i) (j | j) <;> by_cases hij : i = j <;>
      simp [dissipativeSpinSpinMatrix_def, AC, BC, DC, hij]
  rw [hchar]
  by_cases hμ : μ = 0
  · subst hμ
    simp only [zero_smul, zero_sub]
    let JK : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
      Matrix.fromBlocks 0 (1 : Matrix (Fin 2) (Fin 2) ℂ) (-1) 0
    have hJdet : JK.det = 1 := by
      rw [show JK = -Matrix.J (Fin 2) ℂ by dsimp [JK]; rw [Matrix.J, Matrix.fromBlocks_neg]; simp]
      exact SymplecticGroup.det_eq_one (SymplecticGroup.neg_mem (SymplecticGroup.J_mem (Fin 2) ℂ))
    have hmul :
        Matrix.fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℂ) (-AC) (-BC) (-DC) * JK =
          Matrix.fromBlocks AC 0 DC (-BC) := by
      dsimp [JK]
      rw [Matrix.fromBlocks_multiply]
      simp
    have hdet0 :
        (Matrix.fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℂ) (-AC) (-BC) (-DC)).det =
          AC.det * (-BC).det := by
      calc (Matrix.fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℂ) (-AC) (-BC) (-DC)).det
          = (Matrix.fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℂ) (-AC) (-BC) (-DC) * JK).det := by
            rw [Matrix.det_mul, hJdet, mul_one]
        _ = (Matrix.fromBlocks AC 0 DC (-BC)).det := by rw [hmul]
        _ = AC.det * (-BC).det := Matrix.det_fromBlocks_zero₁₂ AC DC (-BC)
    rw [hdet0, Matrix.det_fin_two, Matrix.det_fin_two]
    simp only [AC, BC, Matrix.map_apply, Matrix.diagonal_apply, Matrix.of_apply,
      Matrix.neg_apply, Complex.coe_algebraMap, Fin.isValue, ite_true, zero_ne_one, one_ne_zero,
      ite_false, mul_zero]
    push_cast
    ring
  · have hlinv : (μ⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (μ • 1) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hμ, one_smul, Matrix.mul_one]
    let : Invertible (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := invertibleOfLeftInverse _ _ hlinv
    rw [Matrix.det_fromBlocks₁₁, ← Matrix.det_mul, invOf_eq_left_inv hlinv]
    have hprod : (-BC) * (μ⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (-AC) = μ⁻¹ • (BC * AC) := by
      simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        smul_neg, neg_neg]
    have hschur :
        (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
            ((μ • 1 - DC) - (-BC) * (μ⁻¹ • 1) * (-AC)) =
          μ ^ 2 • 1 - μ • DC - BC * AC := by
      rw [hprod]
      simp only [Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
        inv_mul_cancel₀ hμ, one_smul, sq]
    rw [hschur, Matrix.det_fin_two]
    simp only [AC, BC, DC, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply, Matrix.diagonal_apply, Matrix.of_apply,
      Complex.coe_algebraMap, Fin.isValue, zero_ne_one, one_ne_zero, ite_true, ite_false,
      smul_eq_mul, mul_one, mul_zero]
    push_cast
    ring

/-- Bridge from `Matrix.IsHurwitzStable` / root predicate to `ODE.IsPlanarCharRoot` for the
uncoupled dissipative $4 \times 4$ matrix (`a₂ = 0`, `b₁ = 0`). -/
theorem isRoot_charpoly_dissipativeSpinSpinMatrix_uncoupled_iff
    (C₁ C₂ γ₁ γ₂ a₁ b₂ : ℝ) (μ : ℂ) :
    ((dissipativeSpinSpinMatrix C₁ C₂ γ₁ γ₂ a₁ 0 0 b₂).map (algebraMap ℝ ℂ)).charpoly.IsRoot μ ↔
      ODE.IsPlanarCharRoot 0 (2 / C₁) a₁ (-γ₁ / C₁) μ ∨
        ODE.IsPlanarCharRoot 0 (2 / C₂) b₂ (-γ₂ / C₂) μ := by
  rw [Polynomial.IsRoot, eval_charpoly_dissipativeSpinSpinMatrix]
  have hid :
      (μ ^ 2 + (γ₁ / C₁ : ℂ) * μ - (2 * a₁ / C₁ : ℂ)) *
          (μ ^ 2 + (γ₂ / C₂ : ℂ) * μ - (2 * b₂ / C₂ : ℂ)) -
        ((4 / (C₁ * C₂) * 0 * 0 : ℝ) : ℂ) =
      (μ ^ 2 - ((0 + (-γ₁ / C₁) : ℝ) : ℂ) * μ + ((0 * (-γ₁ / C₁) - (2 / C₁) * a₁ : ℝ) : ℂ)) *
        (μ ^ 2 - ((0 + (-γ₂ / C₂) : ℝ) : ℂ) * μ + ((0 * (-γ₂ / C₂) - (2 / C₂) * b₂ : ℝ) : ℂ)) := by
    push_cast
    ring
  rw [show (4 / (C₁ * C₂) * (0 : ℝ) * (0 : ℝ) : ℂ) = ((4 / (C₁ * C₂) * 0 * 0 : ℝ) : ℂ) by
    push_cast; rfl]
  rw [hid, mul_eq_zero, ODE.isPlanarCharRoot_iff, ODE.isPlanarCharRoot_iff]

/-- Exact Hurwitz equivalence for the uncoupled dissipative $4 \times 4$ matrix (`0 < C₁`,
`0 < C₂`): `IsHurwitzStable` holds iff `0 < γ₁`, `0 < γ₂`, `a₁ < 0`, and `b₂ < 0`. -/
theorem isHurwitzStable_dissipativeSpinSpinMatrix_uncoupled_iff
    {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (γ₁ γ₂ a₁ b₂ : ℝ) :
    (dissipativeSpinSpinMatrix C₁ C₂ γ₁ γ₂ a₁ 0 0 b₂).IsHurwitzStable ↔
      0 < γ₁ ∧ 0 < γ₂ ∧ a₁ < 0 ∧ b₂ < 0 := by
  rw [Matrix.isHurwitzStable_iff]
  have hconv :
      (∀ z : ℂ, aeval z (dissipativeSpinSpinMatrix C₁ C₂ γ₁ γ₂ a₁ 0 0 b₂).charpoly = 0 → z.re < 0) ↔
        (∀ μ : ℂ, μ ^ 2 + ((γ₁ / C₁ : ℝ) : ℂ) * μ + ((-2 * a₁ / C₁ : ℝ) : ℂ) = 0 → μ.re < 0) ∧
        (∀ μ : ℂ, μ ^ 2 + ((γ₂ / C₂ : ℝ) : ℂ) * μ + ((-2 * b₂ / C₂ : ℝ) : ℂ) = 0 → μ.re < 0) := by
    have hfactor : ∀ μ : ℂ,
        aeval μ (dissipativeSpinSpinMatrix C₁ C₂ γ₁ γ₂ a₁ 0 0 b₂).charpoly = 0 ↔
          μ ^ 2 + ((γ₁ / C₁ : ℝ) : ℂ) * μ + ((-2 * a₁ / C₁ : ℝ) : ℂ) = 0 ∨
          μ ^ 2 + ((γ₂ / C₂ : ℝ) : ℂ) * μ + ((-2 * b₂ / C₂ : ℝ) : ℂ) = 0 := by
      intro μ
      rw [← Polynomial.eval_map_algebraMap, ← Matrix.charpoly_map,
        eval_charpoly_dissipativeSpinSpinMatrix]
      have hmul :
          (μ ^ 2 + (γ₁ / C₁ : ℂ) * μ - (2 * a₁ / C₁ : ℂ)) *
              (μ ^ 2 + (γ₂ / C₂ : ℂ) * μ - (2 * b₂ / C₂ : ℂ)) -
            ((4 / (C₁ * C₂) * 0 * 0 : ℝ) : ℂ) =
          (μ ^ 2 + ((γ₁ / C₁ : ℝ) : ℂ) * μ + ((-2 * a₁ / C₁ : ℝ) : ℂ)) *
            (μ ^ 2 + ((γ₂ / C₂ : ℝ) : ℂ) * μ + ((-2 * b₂ / C₂ : ℝ) : ℂ)) := by
        push_cast
        ring
      rw [show (4 / (C₁ * C₂) * (0 : ℝ) * (0 : ℝ) : ℂ) = ((4 / (C₁ * C₂) * 0 * 0 : ℝ) : ℂ) by
        push_cast; rfl]
      rw [hmul, mul_eq_zero]
    simp_rw [hfactor]
    exact ⟨fun h ↦ ⟨fun μ h1 ↦ h μ (Or.inl h1), fun μ h2 ↦ h μ (Or.inr h2)⟩,
      fun ⟨h1, h2⟩ μ hμ ↦ hμ.elim (h1 μ) (h2 μ)⟩
  rw [hconv, ODE.forall_re_neg_of_quadratic_iff, ODE.forall_re_neg_of_quadratic_iff]
  constructor
  · rintro ⟨⟨hp₁, hq₁⟩, ⟨hp₂, hq₂⟩⟩
    exact ⟨by exact (div_pos_iff_of_pos_right hC₁).mp hp₁,
      by exact (div_pos_iff_of_pos_right hC₂).mp hp₂,
      by nlinarith [div_pos_iff_of_pos_right hC₁ |>.mp hq₁],
      by nlinarith [div_pos_iff_of_pos_right hC₂ |>.mp hq₂]⟩
  · rintro ⟨hγ₁, hγ₂, ha₁, hb₂⟩
    exact ⟨⟨div_pos hγ₁ hC₁, div_pos (by linarith) hC₁⟩,
      ⟨div_pos hγ₂ hC₂, div_pos (by linarith) hC₂⟩⟩

/-- **Hurwitz stability of the uncoupled dissipative spin-orbit system** (Proposition 3): for `0
< C₁`, `0 < C₂`, `a₁ < 0`, `b₂ < 0`, `0 < γ₁`, and `0 < γ₂` (in
particular across the underdamped regime `0 < γ₁ < √(-8 * a₁ * C₁)`, `0 < γ₂ < √(-8 * b₂ * C₂)`),
the matrix `dissipativeSpinSpinMatrix C₁ C₂ γ₁ γ₂ a₁ 0 0 b₂` is Hurwitz stable. -/
theorem isHurwitzStable_dissipativeSpinSpinMatrix_uncoupled
    {C₁ C₂ γ₁ γ₂ a₁ b₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (ha₁ : a₁ < 0) (hb₂ : b₂ < 0) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) :
    (dissipativeSpinSpinMatrix C₁ C₂ γ₁ γ₂ a₁ 0 0 b₂).IsHurwitzStable :=
  (isHurwitzStable_dissipativeSpinSpinMatrix_uncoupled_iff hC₁ hC₂ γ₁ γ₂ a₁ b₂).mpr
    ⟨hγ₁, hγ₂, ha₁, hb₂⟩

private lemma re_eq_and_im_ne_zero_of_quadratic_disc_neg {p q : ℝ} (hdisc : p ^ 2 - 4 * q < 0)
    {μ : ℂ} (hμ : μ ^ 2 + (p : ℂ) * μ + (q : ℂ) = 0) : μ.re = -p / 2 ∧ μ.im ≠ 0 := by
  have hre : μ.re ^ 2 - μ.im ^ 2 + p * μ.re + q = 0 := by
    simpa [sq, Complex.add_re, Complex.mul_re] using congrArg Complex.re hμ
  have him : (2 * μ.re + p) * μ.im = 0 := by
    have h0 := congrArg Complex.im hμ
    simp only [sq, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.zero_im, zero_mul, add_zero] at h0
    linarith
  have him_ne : μ.im ≠ 0 := by
    intro him0
    rw [him0] at hre
    have hsq : (μ.re + p / 2) ^ 2 + (q - p ^ 2 / 4) = 0 := by linarith
    have hpos : 0 < (μ.re + p / 2) ^ 2 + (q - p ^ 2 / 4) := by nlinarith [sq_nonneg (μ.re + p / 2)]
    linarith
  have hlin : 2 * μ.re + p = 0 := (mul_eq_zero.mp him).resolve_right him_ne
  exact ⟨by linarith, him_ne⟩

private lemma disc_neg_of_underdamped {C γ a : ℝ} (hC : 0 < C) (ha : a < 0) (hγ_nonneg : 0 ≤ γ)
    (hγ_lt : γ < Real.sqrt (-8 * a * C)) :
    (γ / C) ^ 2 - 4 * (-2 * a / C) < 0 := by
  have hsq : γ ^ 2 < -8 * a * C := by
    have h1 := sq_lt_sq' (by linarith [Real.sqrt_nonneg (-8 * a * C)]) hγ_lt
    rwa [Real.sq_sqrt (by nlinarith)] at h1
  have hnum : γ ^ 2 + 8 * a * C < 0 := by linarith
  have hC2 : 0 < C ^ 2 := sq_pos_of_pos hC
  have hid : (γ / C) ^ 2 - 4 * (-2 * a / C) = (γ ^ 2 + 8 * a * C) / C ^ 2 := by
    field_simp [hC.ne']
    ring
  rw [hid]
  exact div_neg_of_neg_of_pos hnum hC2

/-- **Underdamped complex-conjugate dissipative eigenvalues** (Proposition 3,
`\eqref{g12}`): when `0 < C₁`, `0 < C₂`, `a₁ < 0`, `b₂ < 0`, `0 < γ₁ < √(-8 * a₁ * C₁)`, and
`0 < γ₂ < √(-8 * b₂ * C₂)`, every eigenvalue `μ : ℂ` of
`dissipativeSpinSpinMatrix C₁ C₂ γ₁ γ₂ a₁ 0 0 b₂` satisfies `μ.re < 0 ∧ μ.im ≠ 0`, and its
complex conjugate `starRingEnd ℂ μ` is also an eigenvalue. -/
theorem re_neg_and_im_ne_zero_of_isRoot_dissipativeSpinSpinMatrix_uncoupled
    {C₁ C₂ γ₁ γ₂ a₁ b₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (ha₁ : a₁ < 0) (hb₂ : b₂ < 0)
    (hγ₁ : 0 < γ₁) (hγ₁_lt : γ₁ < Real.sqrt (-8 * a₁ * C₁))
    (hγ₂ : 0 < γ₂) (hγ₂_lt : γ₂ < Real.sqrt (-8 * b₂ * C₂))
    {μ : ℂ}
    (hμ : ((dissipativeSpinSpinMatrix C₁ C₂ γ₁ γ₂ a₁ 0 0 b₂).map
      (algebraMap ℝ ℂ)).charpoly.IsRoot μ) :
    μ.re < 0 ∧ μ.im ≠ 0 ∧
      ((dissipativeSpinSpinMatrix C₁ C₂ γ₁ γ₂ a₁ 0 0 b₂).map
        (algebraMap ℝ ℂ)).charpoly.IsRoot (starRingEnd ℂ μ) := by
  have hμ' := (isRoot_charpoly_dissipativeSpinSpinMatrix_uncoupled_iff C₁ C₂ γ₁ γ₂ a₁ b₂ μ).mp hμ
  have hconj :
      ((dissipativeSpinSpinMatrix C₁ C₂ γ₁ γ₂ a₁ 0 0 b₂).map
        (algebraMap ℝ ℂ)).charpoly.IsRoot (starRingEnd ℂ μ) := by
    rw [isRoot_charpoly_dissipativeSpinSpinMatrix_uncoupled_iff]
    simpa only [ODE.isPlanarCharRoot_conj] using hμ'
  refine ⟨?_, ?_, hconj⟩
  · exact (Matrix.isHurwitzStable_iff.mp
      (isHurwitzStable_dissipativeSpinSpinMatrix_uncoupled hC₁ hC₂ ha₁ hb₂ hγ₁ hγ₂)) μ (by
      rwa [← Polynomial.eval_map_algebraMap, ← Matrix.charpoly_map])
  · rcases hμ' with h1 | h2
    · rw [ODE.isPlanarCharRoot_iff] at h1
      have hq1 : μ ^ 2 + ((γ₁ / C₁ : ℝ) : ℂ) * μ + ((-2 * a₁ / C₁ : ℝ) : ℂ) = 0 := by
        convert h1 using 1
        push_cast
        ring
      exact (re_eq_and_im_ne_zero_of_quadratic_disc_neg
        (disc_neg_of_underdamped hC₁ ha₁ hγ₁.le hγ₁_lt) hq1).2
    · rw [ODE.isPlanarCharRoot_iff] at h2
      have hq2 : μ ^ 2 + ((γ₂ / C₂ : ℝ) : ℂ) * μ + ((-2 * b₂ / C₂ : ℝ) : ℂ) = 0 := by
        convert h2 using 1
        push_cast
        ring
      exact (re_eq_and_im_ne_zero_of_quadratic_disc_neg
        (disc_neg_of_underdamped hC₂ hb₂ hγ₂.le hγ₂_lt) hq2).2

/-- **Zero-damping boundary lemma (`γ₂ = 0`)**: every root `μ : ℂ` of the second uncoupled factor
`μ ^ 2 + (0 / C₂ : ℂ) * μ - (2 * b₂ / C₂ : ℂ) = 0` with `0 < C₂` and `b₂ ≤ 0` satisfies
`μ.re = 0`. -/
theorem re_eq_zero_of_isRoot_secondFactor_zero_damping
    {C₂ b₂ : ℝ} (hC₂ : 0 < C₂) (hb₂ : b₂ ≤ 0) {μ : ℂ}
    (hμ : μ ^ 2 + ((0 : ℝ) / C₂ : ℂ) * μ - (2 * b₂ / C₂ : ℂ) = 0) : μ.re = 0 := by
  have hsq : μ ^ 2 = ((2 * b₂ / C₂ : ℝ) : ℂ) := by
    have h1 : μ ^ 2 - ((2 * b₂ / C₂ : ℝ) : ℂ) = 0 := by
      simpa [zero_div, Complex.ofReal_zero, zero_mul, add_zero] using hμ
    exact sub_eq_zero.mp h1
  exact re_eq_zero_of_sq_eq_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hC₂.le) hsq

/-- **Strict zero-damping boundary lemma (`γ₂ = 0`)**: when `0 < C₂` and `b₂ < 0`, every root
`μ : ℂ` of `μ ^ 2 + (0 / C₂ : ℂ) * μ - (2 * b₂ / C₂ : ℂ) = 0` satisfies
`μ.re = 0 ∧ μ.im ≠ 0`. -/
theorem re_eq_zero_and_im_ne_zero_of_isRoot_secondFactor_zero_damping
    {C₂ b₂ : ℝ} (hC₂ : 0 < C₂) (hb₂ : b₂ < 0) {μ : ℂ}
    (hμ : μ ^ 2 + ((0 : ℝ) / C₂ : ℂ) * μ - (2 * b₂ / C₂ : ℂ) = 0) :
    μ.re = 0 ∧ μ.im ≠ 0 := by
  have hre : μ.re = 0 := re_eq_zero_of_isRoot_secondFactor_zero_damping hC₂ hb₂.le hμ
  refine ⟨hre, fun him ↦ ?_⟩
  have hμ0 : μ = 0 := Complex.ext hre him
  rw [hμ0] at hμ
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    Complex.ofReal_zero, mul_zero, add_zero, zero_sub, neg_eq_zero] at hμ
  have hdiv : 2 * b₂ / C₂ ≠ 0 := div_ne_zero (by linarith) hC₂.ne'
  have hμ' : (2 : ℂ) * (b₂ : ℂ) / (C₂ : ℂ) = 0 := hμ
  have hC : ((2 * b₂ / C₂ : ℝ) : ℂ) = 0 := by push_cast; exact hμ'
  exact hdiv (Complex.ofReal_eq_zero.mp hC)

/-- **Single-dissipative boundary witness (`γ₂ = 0`)**: when `0 < C₂` and `b₂ < 0`, the uncoupled
system with `γ₂ = 0` possesses a nonzero purely imaginary eigenvalue (`μ.re = 0 ∧ μ.im ≠ 0`) on the
second factor and fails Hurwitz stability. -/
theorem exists_re_eq_zero_isRoot_dissipativeSpinSpinMatrix_uncoupled_right_zero
    (C₁ : ℝ) {C₂ : ℝ} (hC₂ : 0 < C₂) (γ₁ a₁ : ℝ) {b₂ : ℝ} (hb₂ : b₂ < 0) :
    (∃ μ : ℂ, μ.re = 0 ∧ μ.im ≠ 0 ∧
      ((dissipativeSpinSpinMatrix C₁ C₂ γ₁ 0 a₁ 0 0 b₂).map
        (algebraMap ℝ ℂ)).charpoly.IsRoot μ) ∧
      ¬ (dissipativeSpinSpinMatrix C₁ C₂ γ₁ 0 a₁ 0 0 b₂).IsHurwitzStable := by
  set ω : ℝ := Real.sqrt (-2 * b₂ / C₂)
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr (div_pos (by linarith) hC₂)
  have hω_sq : ω ^ 2 = -2 * b₂ / C₂ := Real.sq_sqrt (div_nonneg (by linarith) hC₂.le)
  set μ₀ : ℂ := Complex.I * (ω : ℂ)
  have hμ₀_re : μ₀.re = 0 := by simp [μ₀]
  have hμ₀_im : μ₀.im ≠ 0 := by simpa [μ₀] using hω_pos.ne'
  have hroot : ((dissipativeSpinSpinMatrix C₁ C₂ γ₁ 0 a₁ 0 0 b₂).map
      (algebraMap ℝ ℂ)).charpoly.IsRoot μ₀ := by
    rw [isRoot_charpoly_dissipativeSpinSpinMatrix_uncoupled_iff]
    right
    rw [ODE.isPlanarCharRoot_iff]
    have hμ₀_sq : μ₀ ^ 2 = ((2 * b₂ / C₂ : ℝ) : ℂ) := by
      have hsqC : ((ω ^ 2 : ℝ) : ℂ) = ((-2 * b₂ / C₂ : ℝ) : ℂ) := by exact_mod_cast hω_sq
      calc μ₀ ^ 2 = Complex.I ^ 2 * (ω : ℂ) ^ 2 := by dsimp [μ₀]; ring
        _ = -((ω ^ 2 : ℝ) : ℂ) := by rw [Complex.I_sq]; push_cast; ring
        _ = ((2 * b₂ / C₂ : ℝ) : ℂ) := by rw [hsqC]; push_cast; ring
    simp only [zero_add, neg_zero, zero_div, Complex.ofReal_zero, zero_mul, sub_zero, zero_sub]
    rw [hμ₀_sq]
    push_cast
    ring
  refine ⟨⟨μ₀, hμ₀_re, hμ₀_im, hroot⟩, fun hH ↦ ?_⟩
  have hlt : μ₀.re < 0 := (Matrix.isHurwitzStable_iff.mp hH) μ₀ (by
    rwa [← Polynomial.eval_map_algebraMap, ← Matrix.charpoly_map])
  linarith

private lemma disc_nonneg_of_overdamped {C γ a : ℝ} (hC : 0 < C) (ha : a < 0)
    (hγ : Real.sqrt (-8 * a * C) ≤ γ) :
    0 < γ / C ∧ 0 < -2 * a / C ∧ 0 ≤ (γ / C) ^ 2 - 4 * (-2 * a / C) := by
  have hγ_pos : 0 < γ := lt_of_lt_of_le (Real.sqrt_pos.mpr (by nlinarith)) hγ
  have hsq : -8 * a * C ≤ γ ^ 2 := by
    have h1 : Real.sqrt (-8 * a * C) ^ 2 ≤ γ ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hγ 2
    rwa [Real.sq_sqrt (by nlinarith)] at h1
  have hid : (γ / C) ^ 2 - 4 * (-2 * a / C) = (γ ^ 2 + 8 * a * C) / C ^ 2 := by
    field_simp [hC.ne']
    ring
  refine ⟨div_pos hγ_pos hC, div_pos (by linarith) hC, ?_⟩
  rw [hid]
  exact div_nonneg (by linarith) (sq_nonneg C)

/-- **Overdamped first-factor root characterization**: when `0 < C₁`, `a₁ < 0`, and
`Real.sqrt (-8 * a₁ * C₁) ≤ γ₁`, every root `μ : ℂ` of
`μ ^ 2 + (γ₁ / C₁ : ℂ) * μ - (2 * a₁ / C₁ : ℂ) = 0` is real and strictly negative
(`μ.im = 0 ∧ μ.re < 0`). -/
theorem im_eq_zero_and_re_neg_of_isRoot_firstFactor_overdamped
    {C₁ γ₁ a₁ : ℝ} (hC₁ : 0 < C₁) (ha₁ : a₁ < 0)
    (hγ₁ : Real.sqrt (-8 * a₁ * C₁) ≤ γ₁) {μ : ℂ}
    (hμ : μ ^ 2 + (γ₁ / C₁ : ℂ) * μ - (2 * a₁ / C₁ : ℂ) = 0) :
    μ.im = 0 ∧ μ.re < 0 := by
  obtain ⟨hp, hq, hdisc⟩ := disc_nonneg_of_overdamped hC₁ ha₁ hγ₁
  set p : ℝ := γ₁ / C₁
  set q : ℝ := -2 * a₁ / C₁
  have hqμ : μ ^ 2 + (p : ℂ) * μ + (q : ℂ) = 0 := by
    convert hμ using 1
    dsimp [p, q]
    push_cast
    ring
  have hre_eq : μ.re ^ 2 - μ.im ^ 2 + p * μ.re + q = 0 := by
    simpa [sq, Complex.add_re, Complex.mul_re] using congrArg Complex.re hqμ
  have him_eq : (2 * μ.re + p) * μ.im = 0 := by
    have h0 := congrArg Complex.im hqμ
    simp only [sq, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.zero_im, zero_mul, add_zero] at h0
    linarith
  have him0 : μ.im = 0 := by
    by_contra him_ne
    have hlin : 2 * μ.re + p = 0 := (mul_eq_zero.mp him_eq).resolve_right him_ne
    have hre_val : μ.re = -p / 2 := by linarith
    rw [hre_val] at hre_eq
    have him_sq : μ.im ^ 2 = -(p ^ 2 - 4 * q) / 4 := by linarith
    have him_sq_pos : 0 < μ.im ^ 2 := sq_pos_of_ne_zero him_ne
    linarith
  have hre_neg : μ.re < 0 := by
    rw [him0] at hre_eq
    by_contra hge
    push Not at hge
    nlinarith
  exact ⟨him0, hre_neg⟩

/-- **Overdamped real negative eigenvalue existence**: when `0 < C₁`, `a₁ < 0`, and
`Real.sqrt (-8 * a₁ * C₁) ≤ γ₁`, `dissipativeSpinSpinMatrix C₁ C₂ γ₁ γ₂ a₁ 0 0 b₂` admits a real
strictly negative eigenvalue (`μ.im = 0 ∧ μ.re < 0`) coming from the first factor. -/
theorem exists_im_eq_zero_and_re_neg_isRoot_dissipativeSpinSpinMatrix_overdamped
    {C₁ γ₁ a₁ : ℝ} (C₂ γ₂ b₂ : ℝ) (hC₁ : 0 < C₁) (ha₁ : a₁ < 0)
    (hγ₁ : Real.sqrt (-8 * a₁ * C₁) ≤ γ₁) :
    ∃ μ : ℂ, μ.im = 0 ∧ μ.re < 0 ∧
      ((dissipativeSpinSpinMatrix C₁ C₂ γ₁ γ₂ a₁ 0 0 b₂).map
        (algebraMap ℝ ℂ)).charpoly.IsRoot μ := by
  obtain ⟨hp, hq, hdisc⟩ := disc_nonneg_of_overdamped hC₁ ha₁ hγ₁
  set p : ℝ := γ₁ / C₁
  set q : ℝ := -2 * a₁ / C₁
  set s : ℝ := Real.sqrt (p ^ 2 - 4 * q)
  have hs_sq : s ^ 2 = p ^ 2 - 4 * q := Real.sq_sqrt hdisc
  have hs_lt : s < p := by
    rw [← Real.sqrt_sq hp.le]
    exact Real.sqrt_lt_sqrt hdisc (by linarith)
  set r : ℝ := (-p + s) / 2
  have hr_neg : r < 0 := by dsimp [r]; linarith
  have hr_root : r ^ 2 + p * r + q = 0 := by
    dsimp [r]
    linear_combination (1 / 4 : ℝ) * hs_sq
  refine ⟨(r : ℂ), by simp, by simpa using hr_neg, ?_⟩
  rw [isRoot_charpoly_dissipativeSpinSpinMatrix_uncoupled_iff]
  left
  rw [ODE.isPlanarCharRoot_iff]
  have hC : ((r ^ 2 + p * r + q : ℝ) : ℂ) = 0 := by exact_mod_cast hr_root
  convert hC using 1
  dsimp [p, q]
  push_cast
  ring

/-- **Doubly overdamped spectral characterization**: when both channels are overdamped
(`0 < C₁`, `0 < C₂`, `a₁ < 0`, `b₂ < 0`, `Real.sqrt (-8 * a₁ * C₁) ≤ γ₁`, and
`Real.sqrt (-8 * b₂ * C₂) ≤ γ₂`), every eigenvalue of
`dissipativeSpinSpinMatrix C₁ C₂ γ₁ γ₂ a₁ 0 0 b₂` is real and strictly negative
(`μ.im = 0 ∧ μ.re < 0`). -/
theorem im_eq_zero_and_re_neg_of_isRoot_dissipativeSpinSpinMatrix_overdamped
    {C₁ C₂ γ₁ γ₂ a₁ b₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (ha₁ : a₁ < 0) (hb₂ : b₂ < 0)
    (hγ₁ : Real.sqrt (-8 * a₁ * C₁) ≤ γ₁) (hγ₂ : Real.sqrt (-8 * b₂ * C₂) ≤ γ₂)
    {μ : ℂ}
    (hμ : ((dissipativeSpinSpinMatrix C₁ C₂ γ₁ γ₂ a₁ 0 0 b₂).map
      (algebraMap ℝ ℂ)).charpoly.IsRoot μ) :
    μ.im = 0 ∧ μ.re < 0 := by
  rw [isRoot_charpoly_dissipativeSpinSpinMatrix_uncoupled_iff] at hμ
  rcases hμ with h1 | h2
  · rw [ODE.isPlanarCharRoot_iff] at h1
    refine im_eq_zero_and_re_neg_of_isRoot_firstFactor_overdamped hC₁ ha₁ hγ₁ ?_
    convert h1 using 1
    push_cast
    ring
  · rw [ODE.isPlanarCharRoot_iff] at h2
    refine im_eq_zero_and_re_neg_of_isRoot_firstFactor_overdamped hC₂ hb₂ hγ₂ ?_
    convert h2 using 1
    push_cast
    ring

end Dissipative

/-! ### 5. Intended-Domain Non-Vacuity Witnesses -/

section Witnesses

/-- Non-vacuity and regime-separation witnesses on physical normalized moments of inertia
`(C₁, C₂) = (3 / 5, 2 / 5)`: (1) conservative elliptic coupled equilibrium with purely imaginary
nonzero eigenvalues; (2) conservative saddle instability; (3) conservative Krein-collision
instability; (4) underdamped uncoupled dissipative Hurwitz stability with conjugate negative real
part eigenvalues; (5) single-dissipative `γ₂ = 0` boundary failure of Hurwitz stability; and
(6) overdamped dissipative real negative eigenvalue existence. -/
theorem exists_spinSpin_spectral_witnesses :
    (∀ μ : ℂ, ((conservativeSpinSpinMatrix (3 / 5) (2 / 5) (-1) (-1 / 10) (-1 / 10) (-1)).map
        (algebraMap ℝ ℂ)).charpoly.IsRoot μ → μ.re = 0 ∧ μ.im ≠ 0) ∧
    (∃ μ : ℂ, 0 < μ.re ∧
      ((conservativeSpinSpinMatrix (3 / 5) (2 / 5) (-1) 0 0 1).map
        (algebraMap ℝ ℂ)).charpoly.IsRoot μ) ∧
    (∃ μ : ℂ, 0 < μ.re ∧
      ((conservativeSpinSpinMatrix (3 / 5) (2 / 5) (-3 / 5) (-1) 1 (-2 / 5)).map
        (algebraMap ℝ ℂ)).charpoly.IsRoot μ) ∧
    ((dissipativeSpinSpinMatrix (3 / 5) (2 / 5) (1 / 10) (1 / 10) (-1) 0 0 (-1)).IsHurwitzStable ∧
      ∀ μ : ℂ,
        ((dissipativeSpinSpinMatrix (3 / 5) (2 / 5) (1 / 10) (1 / 10) (-1) 0 0 (-1)).map
          (algebraMap ℝ ℂ)).charpoly.IsRoot μ → μ.re < 0 ∧ μ.im ≠ 0) ∧
    (¬ (dissipativeSpinSpinMatrix (3 / 5) (2 / 5) (1 / 10) 0 (-1) 0 0 (-1)).IsHurwitzStable) ∧
    (∃ μ : ℂ, μ.im = 0 ∧ μ.re < 0 ∧
      ((dissipativeSpinSpinMatrix (3 / 5) (2 / 5) 5 (1 / 10) (-1) 0 0 (-1)).map
        (algebraMap ℝ ℂ)).charpoly.IsRoot μ) := by
  have hC₁ : (0 : ℝ) < 3 / 5 := by norm_num
  have hC₂ : (0 : ℝ) < 2 / 5 := by norm_num
  have hγ₁_lt : (1 / 10 : ℝ) < Real.sqrt (-8 * (-1) * (3 / 5)) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 10)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hγ₂_lt : (1 / 10 : ℝ) < Real.sqrt (-8 * (-1) * (2 / 5)) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 10)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hγ₁_ge : Real.sqrt (-8 * (-1) * (3 / 5)) ≤ (5 : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro μ hμ
    exact re_eq_zero_and_im_ne_zero_of_isRoot_conservativeSpinSpinMatrix_of_neg
      hC₁ hC₂ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hμ
  · exact exists_re_pos_of_conservativeSpinSpinMatrix_of_det_neg hC₁ hC₂ (by norm_num)
  · exact exists_re_pos_of_conservativeSpinSpinMatrix_of_disc_neg hC₁ hC₂ (by norm_num)
  · refine ⟨isHurwitzStable_dissipativeSpinSpinMatrix_uncoupled hC₁ hC₂
        (by norm_num) (by norm_num) (by norm_num) (by norm_num), fun μ hμ ↦ ?_⟩
    have h := re_neg_and_im_ne_zero_of_isRoot_dissipativeSpinSpinMatrix_uncoupled
      hC₁ hC₂ (by norm_num) (by norm_num) (by norm_num) hγ₁_lt (by norm_num) hγ₂_lt hμ
    exact ⟨h.1, h.2.1⟩
  · exact (exists_re_eq_zero_isRoot_dissipativeSpinSpinMatrix_uncoupled_right_zero
      (3 / 5) hC₂ (1 / 10) (-1) (by norm_num)).2
  · exact exists_im_eq_zero_and_re_neg_isRoot_dissipativeSpinSpinMatrix_overdamped
      (2 / 5) (1 / 10) (-1) hC₁ (by norm_num) hγ₁_ge

end Witnesses

end Papers.arxiv_2510_21953

end
