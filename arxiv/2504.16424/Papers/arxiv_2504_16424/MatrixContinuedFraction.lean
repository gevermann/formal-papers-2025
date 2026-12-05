module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miloslav Znojil, "Complex tridiagonal
   quantum Hamiltonians and matrix continued fractions", arXiv:2504.16424,
   https://arxiv.org/abs/2504.16424, DOI: https://doi.org/10.1016/j.physleta.2025.130604.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian

import Mathlib.Tactic.LinearCombination

/-!
# Matrix Continued Fractions and Quartic Fixed-Point Reduction

This module formalizes the `2 × 2` Hermitian matrix-continued-fraction (MCF) parameterization,
the coupled scalar recurrence maps, the linear invariant, and the Gröbner-basis reduction of
real MCF fixed points to a closed-form quartic polynomial in `u` and linear relations for `x`
and `y`, for complex symmetric tridiagonal quantum Hamiltonians (`arXiv:2504.16424`,
Subsections 4.1 and 4.2).

## Main declarations

- `Papers.arxiv_2504_16424.hermitianMat2`, `Papers.arxiv_2504_16424.hermitianMat2_isHermitian`,
  `Papers.arxiv_2504_16424.hermitianMat2_inj`,
  `Papers.arxiv_2504_16424.isHermitian_fin_two_iff`: real four-parameter representation of
  `2 × 2` complex Hermitian matrices and exact characterization of `Matrix.IsHermitian` on
  `Fin 2`.
- `Papers.arxiv_2504_16424.mcfDet4`, `Papers.arxiv_2504_16424.det_hermitianMat2`,
  `Papers.arxiv_2504_16424.inv_hermitianMat2`, `Papers.arxiv_2504_16424.hermitianMat2_mul_inv`,
  `Papers.arxiv_2504_16424.inv_mul_hermitianMat2`: real determinant `u * v - x ^ 2 - y ^ 2` and
  explicit `2 × 2` inverse formula.
- `Papers.arxiv_2504_16424.mcfStep4`, `Papers.arxiv_2504_16424.hermitianMat2_step4`,
  `Papers.arxiv_2504_16424.hermitianMat2_init_step`, `Papers.arxiv_2504_16424.mcfStep4_diag`:
  four-component scalar MCF recurrence, exact `2 × 2` matrix-step identity, and diagonal
  reduction `v = u`.
- `Papers.arxiv_2504_16424.mcfDet`, `Papers.arxiv_2504_16424.mcfStep`,
  `Papers.arxiv_2504_16424.mcfInit`, `Papers.arxiv_2504_16424.mcfStep4_diag_eq_mcfStep`,
  `Papers.arxiv_2504_16424.hermitianMat2_diag_step`: reduced three-component MCF recurrence and
  its `2 × 2` Hermitian matrix-step identity.
- `Papers.arxiv_2504_16424.IsMcfFixedPoint`, `Papers.arxiv_2504_16424.IsValidMcfOrbit`,
  `Papers.arxiv_2504_16424.mcfInit_linear_invariant`,
  `Papers.arxiv_2504_16424.mcfStep_linear_invariant`,
  `Papers.arxiv_2504_16424.IsValidMcfOrbit.linear_invariant`,
  `Papers.arxiv_2504_16424.IsMcfFixedPoint.linear_invariant`,
  `Papers.arxiv_2504_16424.IsMcfFixedPoint.snd_snd_eq`: guarded fixed-point and orbit predicates
  together with the linear invariant `γ * u = -σ * y` at initialization, across iterations, and
  unconditionally at every fixed point.
- `Papers.arxiv_2504_16424.fixedPointQuartic`, `Papers.arxiv_2504_16424.eval_fixedPointQuartic`,
  `Papers.arxiv_2504_16424.natDegree_fixedPointQuartic`,
  `Papers.arxiv_2504_16424.fixedPointLinearX`,
  `Papers.arxiv_2504_16424.eval_fixedPointQuartic_factored`,
  `Papers.arxiv_2504_16424.eval_fixedPointQuartic_biquadratic`,
  `Papers.arxiv_2504_16424.fixedPointLinearX_syzygy`: the 13-term fixed-point quartic `P(u)`, the
  10-term linear `x`-relation, factored and shifted-biquadratic decompositions, and the
  Gröbner syzygy linking `fixedPointLinearX` and `fixedPointQuartic`.
- `Papers.arxiv_2504_16424.isMcfFixedPoint_one_imp`,
  `Papers.arxiv_2504_16424.isMcfFixedPoint_one_iff`,
  `Papers.arxiv_2504_16424.root_nonvanishing_of_eval_fixedPointQuartic_eq_zero`,
  `Papers.arxiv_2504_16424.mcfDet_of_eval_fixedPointQuartic_eq_zero`,
  `Papers.arxiv_2504_16424.isMcfFixedPoint_of_eval_fixedPointQuartic_eq_zero`,
  `Papers.arxiv_2504_16424.hermitianMat2_fixedPoint_iff_isMcfFixedPoint`,
  `Papers.arxiv_2504_16424.hermitianMat2_fixedPoint_one_iff`,
  `Papers.arxiv_2504_16424.isMcfFixedPoint_iff_one_div_abs`,
  `Papers.arxiv_2504_16424.isMcfFixedPoint_iff_quartic_of_ne_zero`: unconditional fixed-point
  necessity, exact Gröbner equivalence when `σ ≠ 0` and `β ≠ 0`, explicit fixed-point
  reconstruction from any real root of `P(u)`, `2 × 2` Hermitian matrix fixed-point
  equivalence, and general-`α` rescaling.

## Source correspondence

Corresponds to `main.tex` (Subsections 4.1–4.2, lines 896–1100):
- `\label{rMcf}` (lines 932–948): `hermitianMat2`, `hermitianMat2_isHermitian`,
  `hermitianMat2_inj`, `isHermitian_fin_two_iff`, `mcfDet4`, `det_hermitianMat2`,
  `inv_hermitianMat2`, `hermitianMat2_mul_inv`, `inv_mul_hermitianMat2`.
- `\label{[19]}` (lines 952–962): `mcfStep4`, `hermitianMat2_step4`,
  `hermitianMat2_init_step`, `hermitianMat2_init_step_zero`, `mcfStep4_diag`.
- `\label{iterr}` (lines 975–983): `mcfDet`, `mcfStep`, `mcfInit`, `mcfStep4_diag_eq_mcfStep`,
  `hermitianMat2_diag_step`, `IsMcfFixedPoint`, `IsValidMcfOrbit`.
- `\label{lire}` (lines 985–993): `mcfStep_linear_combination`, `mcfInit_linear_invariant`,
  `mcfStep_linear_invariant`, `IsValidMcfOrbit.linear_invariant`,
  `IsMcfFixedPoint.linear_invariant`, `IsMcfFixedPoint.snd_snd_eq`.
- `\label{FPrMcf}` and `\label{[24]}` (Lemma 2, lines 1039–1099): `fixedPointQuartic`,
  `eval_fixedPointQuartic`, `natDegree_fixedPointQuartic`, `degree_fixedPointQuartic`,
  `fixedPointLinearX`, `eval_fixedPointQuartic_factored`,
  `eval_fixedPointQuartic_biquadratic`, `fixedPointLinearX_syzygy`, `isMcfFixedPoint_one_imp`,
  `isMcfFixedPoint_one_iff`, `root_nonvanishing_of_eval_fixedPointQuartic_eq_zero`,
  `mcfDet_of_eval_fixedPointQuartic_eq_zero`,
  `mcfDet_ne_zero_of_eval_fixedPointQuartic_eq_zero`,
  `isMcfFixedPoint_of_eval_fixedPointQuartic_eq_zero`,
  `hermitianMat2_fixedPoint_iff_isMcfFixedPoint`, `hermitianMat2_fixedPoint_one_iff`,
  `isMcfFixedPoint_iff_one_div_abs`, `isMcfFixedPoint_iff_quartic_of_ne_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_16424

/-! ### 1. Real 4-Parameter `2 × 2` Hermitian Parametrization and Inverse -/

/-- Real four-parameter representation of a `2 × 2` complex Hermitian matrix with diagonal
entries `u`, `v` and off-diagonal entries `x ± i y`. -/
def hermitianMat2 (u v x y : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => (u : ℂ)
    | 0, 1 => (x : ℂ) + Complex.I * (y : ℂ)
    | 1, 0 => (x : ℂ) - Complex.I * (y : ℂ)
    | 1, 1 => (v : ℂ)

/-- Unfolded definition of `hermitianMat2`. -/
theorem hermitianMat2_def (u v x y : ℝ) :
    hermitianMat2 u v x y =
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => (u : ℂ)
        | 0, 1 => (x : ℂ) + Complex.I * (y : ℂ)
        | 1, 0 => (x : ℂ) - Complex.I * (y : ℂ)
        | 1, 1 => (v : ℂ) := by
  rfl

@[simp, grind =]
theorem hermitianMat2_apply_zero_zero (u v x y : ℝ) :
    hermitianMat2 u v x y 0 0 = (u : ℂ) := by rfl

@[simp, grind =]
theorem hermitianMat2_apply_zero_one (u v x y : ℝ) :
    hermitianMat2 u v x y 0 1 = (x : ℂ) + Complex.I * (y : ℂ) := by rfl

@[simp, grind =]
theorem hermitianMat2_apply_one_zero (u v x y : ℝ) :
    hermitianMat2 u v x y 1 0 = (x : ℂ) - Complex.I * (y : ℂ) := by rfl

@[simp, grind =]
theorem hermitianMat2_apply_one_one (u v x y : ℝ) :
    hermitianMat2 u v x y 1 1 = (v : ℂ) := by rfl

@[simp]
theorem hermitianMat2_zero : hermitianMat2 0 0 0 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Every matrix `hermitianMat2 u v x y` with real parameters `u, v, x, y` is Hermitian. -/
@[simp]
theorem hermitianMat2_isHermitian (u v x y : ℝ) : (hermitianMat2 u v x y).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [sub_eq_add_neg]

/-- Two `2 × 2` Hermitian matrices `hermitianMat2 u₁ v₁ x₁ y₁` and `hermitianMat2 u₂ v₂ x₂ y₂`
are equal if and only if all four real parameters agree. -/
@[simp]
theorem hermitianMat2_inj {u₁ v₁ x₁ y₁ u₂ v₂ x₂ y₂ : ℝ} :
    hermitianMat2 u₁ v₁ x₁ y₁ = hermitianMat2 u₂ v₂ x₂ y₂ ↔
      u₁ = u₂ ∧ v₁ = v₂ ∧ x₁ = x₂ ∧ y₁ = y₂ := by
  constructor
  · intro h
    have h00 : (u₁ : ℂ) = (u₂ : ℂ) := by simpa using congr_arg (fun M ↦ M 0 0) h
    have h11 : (v₁ : ℂ) = (v₂ : ℂ) := by simpa using congr_arg (fun M ↦ M 1 1) h
    have h01 : (x₁ : ℂ) + Complex.I * (y₁ : ℂ) = (x₂ : ℂ) + Complex.I * (y₂ : ℂ) := by
      simpa using congr_arg (fun M ↦ M 0 1) h
    refine ⟨Complex.ofReal_injective h00, Complex.ofReal_injective h11, ?_, ?_⟩
    · simpa using congr_arg Complex.re h01
    · simpa using congr_arg Complex.im h01
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    rfl

/-- A `2 × 2` complex matrix is Hermitian if and only if it is of the form
`hermitianMat2 u v x y` for real parameters `u, v, x, y`. -/
theorem isHermitian_fin_two_iff (M : Matrix (Fin 2) (Fin 2) ℂ) :
    M.IsHermitian ↔ ∃ u v x y : ℝ, M = hermitianMat2 u v x y := by
  constructor
  · intro hM
    refine ⟨(M 0 0).re, (M 1 1).re, (M 0 1).re, (M 0 1).im, ?_⟩
    have h00_im : (M 0 0).im = 0 := by
      have h00 := congr_arg Complex.im (hM.apply 0 0)
      simp only [Complex.star_def, Complex.conj_im] at h00
      linarith
    have h11_im : (M 1 1).im = 0 := by
      have h11 := congr_arg Complex.im (hM.apply 1 1)
      simp only [Complex.star_def, Complex.conj_im] at h11
      linarith
    have h10 : M 1 0 = star (M 0 1) := (hM.apply 1 0).symm
    ext i j
    fin_cases i <;> fin_cases j
    · apply Complex.ext <;> simp [h00_im]
    · apply Complex.ext <;> simp
    · rw [Fin.mk_one, Fin.zero_eta, h10]
      apply Complex.ext <;> simp
    · apply Complex.ext <;> simp [h11_im]
  · rintro ⟨u, v, x, y, rfl⟩
    exact hermitianMat2_isHermitian u v x y

/-- Real determinant polynomial `u * v - x ^ 2 - y ^ 2` of `hermitianMat2 u v x y`. -/
def mcfDet4 (u v x y : ℝ) : ℝ :=
  u * v - x ^ 2 - y ^ 2

/-- Unfolded definition of `mcfDet4`. -/
theorem mcfDet4_def (u v x y : ℝ) : mcfDet4 u v x y = u * v - x ^ 2 - y ^ 2 := by rfl

/-- The determinant of `hermitianMat2 u v x y` is `(mcfDet4 u v x y : ℂ)`. -/
@[simp, grind =]
theorem det_hermitianMat2 (u v x y : ℝ) :
    (hermitianMat2 u v x y).det = (mcfDet4 u v x y : ℂ) := by
  rw [Matrix.det_fin_two, mcfDet4_def]
  simp only [hermitianMat2_apply_zero_zero, hermitianMat2_apply_one_one,
    hermitianMat2_apply_zero_one, hermitianMat2_apply_one_zero, Complex.ofReal_sub,
    Complex.ofReal_mul, Complex.ofReal_pow]
  linear_combination (y : ℂ) ^ 2 * Complex.I_sq

/-- Product of `hermitianMat2 u v x y` with its Hermitian adjugate `hermitianMat2 v u (-x) (-y)`. -/
theorem hermitianMat2_mul_adj (u v x y : ℝ) :
    hermitianMat2 u v x y * hermitianMat2 v u (-x) (-y) =
      (mcfDet4 u v x y : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
      hermitianMat2_apply_zero_zero, hermitianMat2_apply_zero_one, hermitianMat2_apply_one_zero,
      Complex.ofReal_neg, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, mcfDet4_def,
      Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow]
    linear_combination (y : ℂ) ^ 2 * Complex.I_sq
  · simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
      hermitianMat2_apply_zero_zero, hermitianMat2_apply_zero_one, hermitianMat2_apply_one_one,
      Complex.ofReal_neg, Matrix.smul_apply, ne_eq, zero_ne_one, not_false_eq_true,
      Matrix.one_apply_ne, smul_eq_mul, mul_zero]
    ring
  · simp only [Fin.mk_one, Fin.zero_eta, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
      hermitianMat2_apply_one_zero, hermitianMat2_apply_zero_zero, hermitianMat2_apply_one_one,
      Complex.ofReal_neg, Matrix.smul_apply, ne_eq, one_ne_zero, not_false_eq_true,
      Matrix.one_apply_ne, smul_eq_mul, mul_zero]
    ring
  · simp only [Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
      hermitianMat2_apply_one_zero, hermitianMat2_apply_zero_one, hermitianMat2_apply_one_one,
      Complex.ofReal_neg, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, mcfDet4_def,
      Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow]
    linear_combination (y : ℂ) ^ 2 * Complex.I_sq

/-- Explicit inverse formula for `hermitianMat2 u v x y` when `mcfDet4 u v x y ≠ 0`. -/
theorem inv_hermitianMat2 (u v x y : ℝ) (hd : mcfDet4 u v x y ≠ 0) :
    (hermitianMat2 u v x y)⁻¹ =
      ((1 / mcfDet4 u v x y : ℝ) : ℂ) • hermitianMat2 v u (-x) (-y) := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.mul_smul, hermitianMat2_mul_adj, smul_smul, ← Complex.ofReal_mul,
    one_div_mul_cancel hd, Complex.ofReal_one, one_smul]

/-- Right-inverse identity for `hermitianMat2 u v x y` when `mcfDet4 u v x y ≠ 0`. -/
theorem hermitianMat2_mul_inv (u v x y : ℝ) (hd : mcfDet4 u v x y ≠ 0) :
    hermitianMat2 u v x y * (hermitianMat2 u v x y)⁻¹ = 1 := by
  refine Matrix.mul_nonsing_inv _ ?_
  rw [det_hermitianMat2]
  exact (Complex.ofReal_ne_zero.mpr hd).isUnit

/-- Left-inverse identity for `hermitianMat2 u v x y` when `mcfDet4 u v x y ≠ 0`. -/
theorem inv_mul_hermitianMat2 (u v x y : ℝ) (hd : mcfDet4 u v x y ≠ 0) :
    (hermitianMat2 u v x y)⁻¹ * hermitianMat2 u v x y = 1 := by
  refine Matrix.nonsing_inv_mul _ ?_
  rw [det_hermitianMat2]
  exact (Complex.ofReal_ne_zero.mpr hd).isUnit

/-! ### 2. Four-Variable and Three-Variable MCF Scalar Maps and Linear Invariant -/

/-- Four-component scalar matrix-continued-fraction recurrence map `(u, v, x, y) ↦ (u', v', x', y')`
associated with block entries `A = hermitianMat2 0 0 β γ` and `B = C = hermitianMat2 0 0 α 0`. -/
noncomputable def mcfStep4 (α σ β γ : ℝ) (q : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  let (u, v, x, y) := q
  let d := mcfDet4 u v x y
  (-σ - α ^ 2 * (u / d), -σ - α ^ 2 * (v / d), β + α ^ 2 * (x / d), γ - α ^ 2 * (y / d))

/-- Unfolded definition of `mcfStep4`. -/
theorem mcfStep4_def (α σ β γ : ℝ) (q : ℝ × ℝ × ℝ × ℝ) :
    mcfStep4 α σ β γ q =
      let (u, v, x, y) := q
      let d := mcfDet4 u v x y
      (-σ - α ^ 2 * (u / d), -σ - α ^ 2 * (v / d), β + α ^ 2 * (x / d), γ - α ^ 2 * (y / d)) := by
  rfl

@[simp, grind =]
theorem mcfStep4_fst (α σ β γ : ℝ) (q : ℝ × ℝ × ℝ × ℝ) :
    (mcfStep4 α σ β γ q).1 = -σ - α ^ 2 * (q.1 / mcfDet4 q.1 q.2.1 q.2.2.1 q.2.2.2) := by rfl

@[simp, grind =]
theorem mcfStep4_snd_fst (α σ β γ : ℝ) (q : ℝ × ℝ × ℝ × ℝ) :
    (mcfStep4 α σ β γ q).2.1 = -σ - α ^ 2 * (q.2.1 / mcfDet4 q.1 q.2.1 q.2.2.1 q.2.2.2) := by rfl

@[simp, grind =]
theorem mcfStep4_snd_snd_fst (α σ β γ : ℝ) (q : ℝ × ℝ × ℝ × ℝ) :
    (mcfStep4 α σ β γ q).2.2.1 = β + α ^ 2 * (q.2.2.1 / mcfDet4 q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  rfl

@[simp, grind =]
theorem mcfStep4_snd_snd_snd (α σ β γ : ℝ) (q : ℝ × ℝ × ℝ × ℝ) :
    (mcfStep4 α σ β γ q).2.2.2 = γ - α ^ 2 * (q.2.2.2 / mcfDet4 q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  rfl

/-- Exact `2 × 2` Hermitian matrix-step identity expressing
`A - σ • 1 - B * (hermitianMat2 u v x y)⁻¹ * B` in terms of `mcfStep4`. -/
theorem hermitianMat2_step4 (α σ β γ u v x y : ℝ) (hd : mcfDet4 u v x y ≠ 0) :
    hermitianMat2 0 0 β γ - (σ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        hermitianMat2 0 0 α 0 * (hermitianMat2 u v x y)⁻¹ * hermitianMat2 0 0 α 0 =
      let (u', v', x', y') := mcfStep4 α σ β γ (u, v, x, y)
      hermitianMat2 u' v' x' y' := by
  rw [inv_hermitianMat2 u v x y hd]
  ext i j
  fin_cases i <;> fin_cases j <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.mul_apply, Fin.sum_univ_two, hermitianMat2_apply_zero_zero,
        hermitianMat2_apply_zero_one, hermitianMat2_apply_one_zero, hermitianMat2_apply_one_one,
        Matrix.one_apply_eq, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true,
        Matrix.one_apply_ne, mcfStep4_def, Complex.ofReal_sub, Complex.ofReal_add,
        Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow,
        Complex.ofReal_one, Complex.ofReal_zero, smul_eq_mul]
      ring

/-- Initial `2 × 2` matrix `A - σ • 1` at the terminal step `F_{N+1} = 0`, exhibiting equal
diagonal entries `u = v = -σ`. -/
theorem hermitianMat2_init_step (σ β γ : ℝ) :
    hermitianMat2 0 0 β γ - (σ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      hermitianMat2 (-σ) (-σ) β γ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Initial `2 × 2` MCF step from the zero matrix `F_{N+1} = 0`, producing
`hermitianMat2 (-σ) (-σ) β γ` with `v = u = -σ`. -/
theorem hermitianMat2_init_step_zero (α σ β γ : ℝ) :
    hermitianMat2 0 0 β γ - (σ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        hermitianMat2 0 0 α 0 * (0 : Matrix (Fin 2) (Fin 2) ℂ) * hermitianMat2 0 0 α 0 =
      hermitianMat2 (-σ) (-σ) β γ := by
  simp [hermitianMat2_init_step]

/-- The four-component recurrence `mcfStep4` preserves the diagonal symmetry `v = u` for arbitrary
real parameters `(α, σ, β, γ)`. -/
theorem mcfStep4_diag (α σ β γ : ℝ) {q : ℝ × ℝ × ℝ × ℝ} (hq : q.2.1 = q.1) :
    (mcfStep4 α σ β γ q).2.1 = (mcfStep4 α σ β γ q).1 := by
  simp only [mcfStep4_snd_fst, mcfStep4_fst, hq]

/-- Reduced three-variable determinant polynomial `u ^ 2 - x ^ 2 - y ^ 2` on the diagonal locus
`v = u`. -/
def mcfDet (p : ℝ × ℝ × ℝ) : ℝ :=
  p.1 ^ 2 - p.2.1 ^ 2 - p.2.2 ^ 2

/-- Unfolded definition of `mcfDet`. -/
theorem mcfDet_def (p : ℝ × ℝ × ℝ) : mcfDet p = p.1 ^ 2 - p.2.1 ^ 2 - p.2.2 ^ 2 := by rfl

@[simp, grind =]
theorem mcfDet_mk (u x y : ℝ) : mcfDet (u, x, y) = u ^ 2 - x ^ 2 - y ^ 2 := by rfl

@[simp, grind =]
theorem mcfDet4_diag (u x y : ℝ) : mcfDet4 u u x y = mcfDet (u, x, y) := by
  rw [mcfDet4_def, mcfDet_mk]
  ring

/-- Reduced three-component scalar MCF recurrence `(u, x, y) ↦ (u', x', y')` on the invariant
locus `v = u`. -/
noncomputable def mcfStep (α σ β γ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let (u, x, y) := p
  let d := mcfDet p
  (-σ - α ^ 2 * (u / d), β + α ^ 2 * (x / d), γ - α ^ 2 * (y / d))

/-- Unfolded definition of `mcfStep`. -/
theorem mcfStep_def (α σ β γ : ℝ) (p : ℝ × ℝ × ℝ) :
    mcfStep α σ β γ p =
      let (u, x, y) := p
      let d := mcfDet p
      (-σ - α ^ 2 * (u / d), β + α ^ 2 * (x / d), γ - α ^ 2 * (y / d)) := by
  rfl

@[simp, grind =]
theorem mcfStep_fst (α σ β γ : ℝ) (p : ℝ × ℝ × ℝ) :
    (mcfStep α σ β γ p).1 = -σ - α ^ 2 * (p.1 / mcfDet p) := by rfl

@[simp, grind =]
theorem mcfStep_snd_fst (α σ β γ : ℝ) (p : ℝ × ℝ × ℝ) :
    (mcfStep α σ β γ p).2.1 = β + α ^ 2 * (p.2.1 / mcfDet p) := by rfl

@[simp, grind =]
theorem mcfStep_snd_snd (α σ β γ : ℝ) (p : ℝ × ℝ × ℝ) :
    (mcfStep α σ β γ p).2.2 = γ - α ^ 2 * (p.2.2 / mcfDet p) := by rfl

/-- Initial state `(-σ, β, γ)` of the reduced three-component MCF recurrence corresponding to
`F_{N+1} = 0`. -/
def mcfInit (σ β γ : ℝ) : ℝ × ℝ × ℝ :=
  (-σ, β, γ)

/-- Unfolded definition of `mcfInit`. -/
theorem mcfInit_def (σ β γ : ℝ) : mcfInit σ β γ = (-σ, β, γ) := by rfl

@[simp, grind =]
theorem mcfInit_fst (σ β γ : ℝ) : (mcfInit σ β γ).1 = -σ := by rfl

@[simp, grind =]
theorem mcfInit_snd_fst (σ β γ : ℝ) : (mcfInit σ β γ).2.1 = β := by rfl

@[simp, grind =]
theorem mcfInit_snd_snd (σ β γ : ℝ) : (mcfInit σ β γ).2.2 = γ := by rfl

/-- On the diagonal locus `v = u`, `mcfStep4` coincides with `mcfStep` duplicated in the first two
components. -/
theorem mcfStep4_diag_eq_mcfStep (α σ β γ u x y : ℝ) :
    mcfStep4 α σ β γ (u, u, x, y) =
      let (u', x', y') := mcfStep α σ β γ (u, x, y)
      (u', u', x', y') := by
  simp [mcfStep4_def, mcfStep_def]

/-- Exact `2 × 2` Hermitian matrix-step identity on the reduced parameterization
`hermitianMat2 u u x y` when `mcfDet (u, x, y) ≠ 0`. -/
theorem hermitianMat2_diag_step (α σ β γ u x y : ℝ) (hd : mcfDet (u, x, y) ≠ 0) :
    hermitianMat2 0 0 β γ - (σ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        hermitianMat2 0 0 α 0 * (hermitianMat2 u u x y)⁻¹ * hermitianMat2 0 0 α 0 =
      let (u', x', y') := mcfStep α σ β γ (u, x, y)
      hermitianMat2 u' u' x' y' := by
  have hd4 : mcfDet4 u u x y ≠ 0 := by simpa using hd
  rw [hermitianMat2_step4 α σ β γ u u x y hd4, mcfStep4_diag_eq_mcfStep]

/-- Nonsingular fixed point of the three-component MCF recurrence `mcfStep α σ β γ`, guarded by
`mcfDet p ≠ 0`. -/
def IsMcfFixedPoint (α σ β γ : ℝ) (p : ℝ × ℝ × ℝ) : Prop :=
  mcfDet p ≠ 0 ∧ mcfStep α σ β γ p = p

/-- Unfolded definition of `IsMcfFixedPoint`. -/
theorem isMcfFixedPoint_def (α σ β γ : ℝ) (p : ℝ × ℝ × ℝ) :
    IsMcfFixedPoint α σ β γ p = (mcfDet p ≠ 0 ∧ mcfStep α σ β γ p = p) := by rfl

@[grind =]
theorem isMcfFixedPoint_iff {α σ β γ : ℝ} {p : ℝ × ℝ × ℝ} :
    IsMcfFixedPoint α σ β γ p ↔ mcfDet p ≠ 0 ∧ mcfStep α σ β γ p = p := by rfl

/-- Nonsingular forward orbit of `mcfStep α σ β γ`, requiring `mcfDet (z n) ≠ 0` at every step. -/
def IsValidMcfOrbit (α σ β γ : ℝ) (z : ℕ → ℝ × ℝ × ℝ) : Prop :=
  ∀ n, mcfDet (z n) ≠ 0 ∧ z (n + 1) = mcfStep α σ β γ (z n)

/-- Unfolded definition of `IsValidMcfOrbit`. -/
theorem isValidMcfOrbit_def (α σ β γ : ℝ) (z : ℕ → ℝ × ℝ × ℝ) :
    IsValidMcfOrbit α σ β γ z = ∀ n, mcfDet (z n) ≠ 0 ∧ z (n + 1) = mcfStep α σ β γ (z n) := by
  rfl

@[grind =]
theorem isValidMcfOrbit_iff {α σ β γ : ℝ} {z : ℕ → ℝ × ℝ × ℝ} :
    IsValidMcfOrbit α σ β γ z ↔ ∀ n, mcfDet (z n) ≠ 0 ∧ z (n + 1) = mcfStep α σ β γ (z n) := by
  rfl

/-- One step of `mcfStep` scales the linear combination `γ * u + σ * y` by `-(α ^ 2 / mcfDet p)`. -/
theorem mcfStep_linear_combination (α σ β γ : ℝ) (p : ℝ × ℝ × ℝ) :
    γ * (mcfStep α σ β γ p).1 + σ * (mcfStep α σ β γ p).2.2 =
      -(α ^ 2 / mcfDet p) * (γ * p.1 + σ * p.2.2) := by
  simp only [mcfStep_fst, mcfStep_snd_snd]
  ring

/-- The linear invariant `γ * u = -σ * y` holds at the initial state `mcfInit σ β γ`. -/
theorem mcfInit_linear_invariant (σ β γ : ℝ) :
    γ * (mcfInit σ β γ).1 = -σ * (mcfInit σ β γ).2.2 := by
  simp only [mcfInit_fst, mcfInit_snd_snd]
  ring

/-- The linear relation `γ * u = -σ * y` is preserved by `mcfStep α σ β γ` for any real
parameters `α` and `β`. -/
theorem mcfStep_linear_invariant (α σ β γ : ℝ) {p : ℝ × ℝ × ℝ} (h : γ * p.1 = -σ * p.2.2) :
    γ * (mcfStep α σ β γ p).1 = -σ * (mcfStep α σ β γ p).2.2 := by
  have hsum : γ * p.1 + σ * p.2.2 = 0 := by linarith
  have hstep := mcfStep_linear_combination α σ β γ p
  rw [hsum, mul_zero] at hstep
  linarith

/-- Every valid MCF orbit starting at `mcfInit σ β γ` satisfies `γ * u_n = -σ * y_n` for all `n`. -/
theorem IsValidMcfOrbit.linear_invariant {α σ β γ : ℝ} {z : ℕ → ℝ × ℝ × ℝ}
    (hz : IsValidMcfOrbit α σ β γ z) (h0 : z 0 = mcfInit σ β γ) (n : ℕ) :
    γ * (z n).1 = -σ * (z n).2.2 := by
  induction n with
  | zero => rw [h0]; exact mcfInit_linear_invariant σ β γ
  | succ k ih => rw [(hz k).2]; exact mcfStep_linear_invariant α σ β γ ih

private lemma isMcfFixedPoint_cleared_eqs {α σ β γ u x y : ℝ}
    (h : IsMcfFixedPoint α σ β γ (u, x, y)) :
    let d := mcfDet (u, x, y)
    (u + σ) * d + α ^ 2 * u = 0 ∧
      (x - β) * d - α ^ 2 * x = 0 ∧
      (y - γ) * d + α ^ 2 * y = 0 := by
  rcases h with ⟨hd, hfp⟩
  have hu : -σ - α ^ 2 * (u / mcfDet (u, x, y)) = u := congr_arg Prod.fst hfp
  have hx : β + α ^ 2 * (x / mcfDet (u, x, y)) = x := congr_arg (fun p ↦ p.2.1) hfp
  have hy : γ - α ^ 2 * (y / mcfDet (u, x, y)) = y := congr_arg (fun p ↦ p.2.2) hfp
  have hdu : α ^ 2 * (u / mcfDet (u, x, y)) * mcfDet (u, x, y) = α ^ 2 * u := by
    rw [mul_assoc, div_mul_cancel₀ _ hd]
  have hdx : α ^ 2 * (x / mcfDet (u, x, y)) * mcfDet (u, x, y) = α ^ 2 * x := by
    rw [mul_assoc, div_mul_cancel₀ _ hd]
  have hdy : α ^ 2 * (y / mcfDet (u, x, y)) * mcfDet (u, x, y) = α ^ 2 * y := by
    rw [mul_assoc, div_mul_cancel₀ _ hd]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination -mcfDet (u, x, y) * hu - hdu
  · linear_combination -mcfDet (u, x, y) * hx + hdx
  · linear_combination -mcfDet (u, x, y) * hy - hdy

/-- The linear invariant `γ * u = -σ * y` holds unconditionally at every fixed point of
`mcfStep`. -/
theorem IsMcfFixedPoint.linear_invariant {α σ β γ u x y : ℝ}
    (h : IsMcfFixedPoint α σ β γ (u, x, y)) :
    γ * u = -σ * y := by
  obtain ⟨hu, -, hy⟩ := isMcfFixedPoint_cleared_eqs h
  set d := mcfDet (u, x, y)
  have hd : d ≠ 0 := h.1
  have hprod : (γ * u + σ * y) * (d + α ^ 2) = 0 := by linear_combination γ * hu + σ * hy
  rcases mul_eq_zero.mp hprod with hlin | hdα
  · linarith
  · have hd_eq : d = -α ^ 2 := by linarith
    have hα2 : α ^ 2 ≠ 0 := fun h0 ↦ hd (by linarith)
    have hσ0 : σ * α ^ 2 = 0 := by rw [hd_eq] at hu; linear_combination -hu
    have hγ0 : γ * α ^ 2 = 0 := by rw [hd_eq] at hy; linear_combination hy
    simp [(mul_eq_zero.mp hσ0).resolve_right hα2, (mul_eq_zero.mp hγ0).resolve_right hα2]

/-- At any fixed point of `mcfStep` with `σ ≠ 0`, the imaginary off-diagonal component satisfies
`y = -(γ / σ) * u`. -/
theorem IsMcfFixedPoint.snd_snd_eq {α σ β γ u x y : ℝ}
    (h : IsMcfFixedPoint α σ β γ (u, x, y)) (hσ : σ ≠ 0) :
    y = -(γ / σ) * u := by
  have hlin := h.linear_invariant
  field_simp [hσ]
  linarith

/-! ### 3. Quartic Fixed-Point Polynomial `P(u)`, Linear `x`-Relation, and Gröbner Equivalence -/

/-- Quartic fixed-point polynomial `P(u)` governing the real diagonal component `u` of fixed points
of the rescaled (`α = 1`) matrix continued fraction. -/
noncomputable def fixedPointQuartic (σ β γ : ℝ) : Polynomial ℝ :=
  open Polynomial in
  -4 * X ^ 4 * C (σ ^ 2) + 4 * X ^ 4 * C (γ ^ 2) - 8 * C (σ ^ 3) * X ^ 3 +
    8 * C σ * X ^ 3 * C (γ ^ 2) + C (σ ^ 2) * X ^ 2 * C (β ^ 2) -
    5 * C (σ ^ 4) * X ^ 2 + 5 * X ^ 2 * C (γ ^ 2) * C (σ ^ 2) -
    4 * C (σ ^ 2) * X ^ 2 + C (σ ^ 3) * X * C (β ^ 2) -
    4 * X * C (σ ^ 3) - C (σ ^ 5) * X + X * C (γ ^ 2) * C (σ ^ 3) - C (σ ^ 4)

/-- Unfolded definition of `fixedPointQuartic`. -/
theorem fixedPointQuartic_def (σ β γ : ℝ) :
    fixedPointQuartic σ β γ =
      open Polynomial in
      -4 * X ^ 4 * C (σ ^ 2) + 4 * X ^ 4 * C (γ ^ 2) - 8 * C (σ ^ 3) * X ^ 3 +
        8 * C σ * X ^ 3 * C (γ ^ 2) + C (σ ^ 2) * X ^ 2 * C (β ^ 2) -
        5 * C (σ ^ 4) * X ^ 2 + 5 * X ^ 2 * C (γ ^ 2) * C (σ ^ 2) -
        4 * C (σ ^ 2) * X ^ 2 + C (σ ^ 3) * X * C (β ^ 2) -
        4 * X * C (σ ^ 3) - C (σ ^ 5) * X + X * C (γ ^ 2) * C (σ ^ 3) - C (σ ^ 4) := by
  rfl

/-- Evaluation of `fixedPointQuartic σ β γ` at `u` reproduces the 13-term quartic polynomial in
`u, σ, β, γ`. -/
@[simp, grind =]
theorem eval_fixedPointQuartic (σ β γ u : ℝ) :
    (fixedPointQuartic σ β γ).eval u =
      -4 * u ^ 4 * σ ^ 2 + 4 * u ^ 4 * γ ^ 2 - 8 * σ ^ 3 * u ^ 3 + 8 * σ * u ^ 3 * γ ^ 2 +
        σ ^ 2 * u ^ 2 * β ^ 2 - 5 * σ ^ 4 * u ^ 2 + 5 * u ^ 2 * γ ^ 2 * σ ^ 2 -
        4 * σ ^ 2 * u ^ 2 + σ ^ 3 * u * β ^ 2 - 4 * u * σ ^ 3 - σ ^ 5 * u +
        u * γ ^ 2 * σ ^ 3 - σ ^ 4 := by
  simp [fixedPointQuartic_def]

private lemma fixedPointQuartic_eq_monomial_sum (σ β γ : ℝ) :
    fixedPointQuartic σ β γ =
      open Polynomial in
      C (-4 * (σ ^ 2 - γ ^ 2)) * X ^ 4 +
        C (-8 * σ * (σ ^ 2 - γ ^ 2)) * X ^ 3 +
        C (σ ^ 2 * β ^ 2 - 5 * σ ^ 4 + 5 * γ ^ 2 * σ ^ 2 - 4 * σ ^ 2) * X ^ 2 +
        C (σ ^ 3 * β ^ 2 - 4 * σ ^ 3 - σ ^ 5 + γ ^ 2 * σ ^ 3) * X +
        C (-σ ^ 4) := by
  rw [fixedPointQuartic_def]
  simp only [map_sub, map_add, map_neg, map_mul, map_pow, map_ofNat]
  ring

/-- When `σ ^ 2 ≠ γ ^ 2`, `fixedPointQuartic σ β γ` has degree `4` in `WithBot ℕ`. -/
theorem degree_fixedPointQuartic {σ : ℝ} (β : ℝ) {γ : ℝ} (hσγ : σ ^ 2 ≠ γ ^ 2) :
    (fixedPointQuartic σ β γ).degree = 4 := by
  have hlead : σ ^ 2 - γ ^ 2 ≠ 0 := sub_ne_zero.mpr hσγ
  rw [fixedPointQuartic_eq_monomial_sum]
  compute_degree!

/-- When `σ ^ 2 ≠ γ ^ 2`, `fixedPointQuartic σ β γ` is nonzero. -/
theorem fixedPointQuartic_ne_zero {σ : ℝ} (β : ℝ) {γ : ℝ} (hσγ : σ ^ 2 ≠ γ ^ 2) :
    fixedPointQuartic σ β γ ≠ 0 := by
  intro h0
  have hdeg := degree_fixedPointQuartic β hσγ
  rw [h0, Polynomial.degree_zero] at hdeg
  exact absurd hdeg (by decide)

/-- When `σ ^ 2 ≠ γ ^ 2`, `fixedPointQuartic σ β γ` has natural degree `4`. -/
theorem natDegree_fixedPointQuartic {σ : ℝ} (β : ℝ) {γ : ℝ} (hσγ : σ ^ 2 ≠ γ ^ 2) :
    (fixedPointQuartic σ β γ).natDegree = 4 := by
  have hlead : σ ^ 2 - γ ^ 2 ≠ 0 := sub_ne_zero.mpr hσγ
  rw [fixedPointQuartic_eq_monomial_sum]
  compute_degree!

/-- Closed-form linear relation in `x` satisfied at real MCF fixed points at scale `α = 1`. -/
def fixedPointLinearX (σ β γ u x : ℝ) : ℝ :=
  β * σ ^ 3 * x - 4 * u ^ 3 * σ ^ 2 + 4 * u ^ 3 * γ ^ 2 - 6 * σ ^ 3 * u ^ 2 +
    6 * u ^ 2 * γ ^ 2 * σ - 4 * u * σ ^ 2 + σ ^ 2 * u * β ^ 2 - 2 * u * σ ^ 4 +
    2 * u * σ ^ 2 * γ ^ 2 - 2 * σ ^ 3

/-- Unfolded definition of `fixedPointLinearX`. -/
theorem fixedPointLinearX_def (σ β γ u x : ℝ) :
    fixedPointLinearX σ β γ u x =
      β * σ ^ 3 * x - 4 * u ^ 3 * σ ^ 2 + 4 * u ^ 3 * γ ^ 2 - 6 * σ ^ 3 * u ^ 2 +
        6 * u ^ 2 * γ ^ 2 * σ - 4 * u * σ ^ 2 + σ ^ 2 * u * β ^ 2 - 2 * u * σ ^ 4 +
        2 * u * σ ^ 2 * γ ^ 2 - 2 * σ ^ 3 := by
  rfl

/-- Factored decomposition of `(fixedPointQuartic σ β γ).eval u` in terms of `u`, `u + σ`, and
`2 * u + σ`. -/
theorem eval_fixedPointQuartic_factored (σ β γ u : ℝ) :
    (fixedPointQuartic σ β γ).eval u =
      -(u * (σ ^ 2 - γ ^ 2) * (2 * u + σ) ^ 2 * (u + σ) -
        β ^ 2 * σ ^ 2 * u * (u + σ) + σ ^ 2 * (2 * u + σ) ^ 2) := by
  rw [eval_fixedPointQuartic]
  ring

/-- Shifted-biquadratic decomposition of `(fixedPointQuartic σ β γ).eval u` in the centered
variable `w = u + σ / 2`. -/
theorem eval_fixedPointQuartic_biquadratic (σ β γ u : ℝ) :
    (fixedPointQuartic σ β γ).eval u =
      -4 * (σ ^ 2 - γ ^ 2) * (u + σ / 2) ^ 4 +
        σ ^ 2 * (σ ^ 2 - γ ^ 2 + β ^ 2 - 4) * (u + σ / 2) ^ 2 -
        (1 / 4) * β ^ 2 * σ ^ 4 := by
  rw [eval_fixedPointQuartic]
  ring

/-- Polynomial syzygy expressing `(2 * u + σ) * fixedPointLinearX σ β γ u x - 2 * P(u)` as
`β * σ ^ 3 * ((2 * u + σ) * x - β * u)`. -/
theorem fixedPointLinearX_syzygy (σ β γ u x : ℝ) :
    (2 * u + σ) * fixedPointLinearX σ β γ u x - 2 * (fixedPointQuartic σ β γ).eval u =
      β * σ ^ 3 * ((2 * u + σ) * x - β * u) := by
  rw [fixedPointLinearX_def, eval_fixedPointQuartic]
  ring

private lemma quartic_elimination_syzygy (σ β γ u x y : ℝ) :
    σ ^ 2 * (2 * u + σ) ^ 2 * ((u + σ) * mcfDet (u, x, y) + u) +
        (u + σ) * σ ^ 2 * (((2 * u + σ) * x + β * u) * ((2 * u + σ) * x - β * u)) +
        (u + σ) * (2 * u + σ) ^ 2 * ((σ * y - γ * u) * (σ * y + γ * u)) =
      -u * (fixedPointQuartic σ β γ).eval u := by
  rw [mcfDet_mk, eval_fixedPointQuartic]
  ring

/-- At every fixed point of `mcfStep 1 σ β γ`, `(2 * u + σ) * x = β * u` holds unconditionally. -/
theorem IsMcfFixedPoint.two_mul_add_mul_snd_fst {σ β γ u x y : ℝ}
    (h : IsMcfFixedPoint 1 σ β γ (u, x, y)) :
    (2 * u + σ) * x = β * u := by
  obtain ⟨hu, hx, -⟩ := isMcfFixedPoint_cleared_eqs h
  have hd : mcfDet (u, x, y) ≠ 0 := h.1
  have hprod : ((2 * u + σ) * x - β * u) * mcfDet (u, x, y) = 0 := by
    linear_combination x * hu + u * hx
  linarith [(mul_eq_zero.mp hprod).resolve_right hd]

/-- Unconditional fixed-point necessity: for all real parameters `σ, β, γ` and coordinates
`u, x, y`, every fixed point of `mcfStep 1 σ β γ` satisfies `P(u) = 0`, `γ * u = -σ * y`, and
`fixedPointLinearX σ β γ u x = 0`. -/
theorem isMcfFixedPoint_one_imp {σ β γ u x y : ℝ}
    (h : IsMcfFixedPoint 1 σ β γ (u, x, y)) :
    (fixedPointQuartic σ β γ).eval u = 0 ∧
      γ * u = -σ * y ∧
      fixedPointLinearX σ β γ u x = 0 := by
  obtain ⟨hu_raw, -, -⟩ := isMcfFixedPoint_cleared_eqs h
  have hu : (u + σ) * mcfDet (u, x, y) + u = 0 := by linear_combination hu_raw
  have hd : mcfDet (u, x, y) ≠ 0 := h.1
  have hlin_y : γ * u = -σ * y := h.linear_invariant
  have hrel_x : (2 * u + σ) * x - β * u = 0 := sub_eq_zero.mpr h.two_mul_add_mul_snd_fst
  have hrel_y : σ * y + γ * u = 0 := by linarith
  have hP : (fixedPointQuartic σ β γ).eval u = 0 := by
    by_cases hu0 : u = 0
    · subst hu0
      have hσd : σ * mcfDet (0, x, y) = 0 := by linear_combination hu
      simp [(mul_eq_zero.mp hσd).resolve_right hd]
    · have hsyz := quartic_elimination_syzygy σ β γ u x y
      simp only [hu, hrel_x, hrel_y, mul_zero, add_zero] at hsyz
      have hprod : u * (fixedPointQuartic σ β γ).eval u = 0 := by linarith
      exact (mul_eq_zero.mp hprod).resolve_left hu0
  refine ⟨hP, hlin_y, ?_⟩
  by_cases h2u : 2 * u + σ = 0
  · have hσ_eq : σ = -2 * u := by linarith
    have hβu : β * u = 0 := by linear_combination -hrel_x + x * h2u
    rcases mul_eq_zero.mp hβu with hβ0 | hu0
    · rw [fixedPointLinearX_def, hσ_eq, hβ0]; ring
    · rw [fixedPointLinearX_def, hσ_eq, hu0]; ring
  · have hsyz_x := fixedPointLinearX_syzygy σ β γ u x
    simp only [hP, hrel_x, mul_zero, sub_zero] at hsyz_x
    exact (mul_eq_zero.mp hsyz_x).resolve_left h2u

/-- Whenever `σ ≠ 0` and `(fixedPointQuartic σ β γ).eval u = 0`, we have `u ≠ 0`. -/
theorem u_ne_zero_of_eval_fixedPointQuartic_eq_zero {σ β γ u : ℝ} (hσ : σ ≠ 0)
    (hu : (fixedPointQuartic σ β γ).eval u = 0) : u ≠ 0 := by
  rintro rfl
  rw [eval_fixedPointQuartic_factored] at hu
  exact pow_ne_zero 4 hσ (by linear_combination -hu)

/-- Whenever `σ ≠ 0` and `(fixedPointQuartic σ β γ).eval u = 0`, we have `u + σ ≠ 0`. -/
theorem add_ne_zero_of_eval_fixedPointQuartic_eq_zero {σ β γ u : ℝ} (hσ : σ ≠ 0)
    (hu : (fixedPointQuartic σ β γ).eval u = 0) : u + σ ≠ 0 := by
  intro huσ
  have hu_eq : u = -σ := by linarith
  rw [eval_fixedPointQuartic_factored, hu_eq] at hu
  exact pow_ne_zero 4 hσ (by linear_combination -hu)

/-- Whenever `σ ≠ 0`, `β ≠ 0`, and `(fixedPointQuartic σ β γ).eval u = 0`, we have
`2 * u + σ ≠ 0`. -/
theorem two_mul_add_ne_zero_of_eval_fixedPointQuartic_eq_zero {σ β γ u : ℝ}
    (hσ : σ ≠ 0) (hβ : β ≠ 0) (hu : (fixedPointQuartic σ β γ).eval u = 0) :
    2 * u + σ ≠ 0 := by
  intro h2u
  have hw : u + σ / 2 = 0 := by linarith
  rw [eval_fixedPointQuartic_biquadratic, hw] at hu
  exact mul_ne_zero (pow_ne_zero 2 hβ) (pow_ne_zero 4 hσ) (by linear_combination -4 * hu)

/-- Nonvanishing of `u`, `u + σ`, and `2 * u + σ` at any root `u` of `fixedPointQuartic σ β γ`
when `σ ≠ 0` and `β ≠ 0`. -/
theorem root_nonvanishing_of_eval_fixedPointQuartic_eq_zero {σ β γ u : ℝ}
    (hσ : σ ≠ 0) (hβ : β ≠ 0) (hu : (fixedPointQuartic σ β γ).eval u = 0) :
    u ≠ 0 ∧ u + σ ≠ 0 ∧ 2 * u + σ ≠ 0 :=
  ⟨u_ne_zero_of_eval_fixedPointQuartic_eq_zero hσ hu,
    add_ne_zero_of_eval_fixedPointQuartic_eq_zero hσ hu,
    two_mul_add_ne_zero_of_eval_fixedPointQuartic_eq_zero hσ hβ hu⟩

/-- At any root `u` of `fixedPointQuartic σ β γ` with `σ ≠ 0` and `β ≠ 0`, setting
`x = β * u / (2 * u + σ)` and `y = -(γ * u) / σ` yields `mcfDet (u, x, y) = -u / (u + σ)`. -/
theorem mcfDet_of_eval_fixedPointQuartic_eq_zero {σ β γ u : ℝ}
    (hσ : σ ≠ 0) (hβ : β ≠ 0) (hu : (fixedPointQuartic σ β γ).eval u = 0) :
    mcfDet (u, β * u / (2 * u + σ), -(γ * u) / σ) = -u / (u + σ) := by
  obtain ⟨_, huσ, h2u⟩ := root_nonvanishing_of_eval_fixedPointQuartic_eq_zero hσ hβ hu
  set x := β * u / (2 * u + σ)
  set y := -(γ * u) / σ
  have hx : (2 * u + σ) * x - β * u = 0 := by
    dsimp only [x]; rw [mul_div_cancel₀ _ h2u, sub_self]
  have hy : σ * y + γ * u = 0 := by
    dsimp only [y]; rw [mul_div_cancel₀ _ hσ]; ring
  have hsyz := quartic_elimination_syzygy σ β γ u x y
  simp only [hx, hy, hu, mul_zero, add_zero] at hsyz
  have hcoeff : σ ^ 2 * (2 * u + σ) ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hσ) (pow_ne_zero 2 h2u)
  have hd_rel : (u + σ) * mcfDet (u, x, y) + u = 0 := (mul_eq_zero.mp hsyz).resolve_left hcoeff
  rw [eq_div_iff huσ]
  linear_combination hd_rel

/-- At any root `u` of `fixedPointQuartic σ β γ` with `σ ≠ 0` and `β ≠ 0`, the reconstructed
determinant `mcfDet (u, β * u / (2 * u + σ), -(γ * u) / σ)` is nonzero. -/
theorem mcfDet_ne_zero_of_eval_fixedPointQuartic_eq_zero {σ β γ u : ℝ}
    (hσ : σ ≠ 0) (hβ : β ≠ 0) (hu : (fixedPointQuartic σ β γ).eval u = 0) :
    mcfDet (u, β * u / (2 * u + σ), -(γ * u) / σ) ≠ 0 := by
  rw [mcfDet_of_eval_fixedPointQuartic_eq_zero hσ hβ hu]
  exact div_ne_zero (neg_ne_zero.mpr (u_ne_zero_of_eval_fixedPointQuartic_eq_zero hσ hu))
    (add_ne_zero_of_eval_fixedPointQuartic_eq_zero hσ hu)

/-- Explicit reconstruction of a nonsingular MCF fixed point at `α = 1` from any real root `u` of
`fixedPointQuartic σ β γ` when `σ ≠ 0` and `β ≠ 0`. -/
theorem isMcfFixedPoint_of_eval_fixedPointQuartic_eq_zero {σ β γ u : ℝ}
    (hσ : σ ≠ 0) (hβ : β ≠ 0) (hu : (fixedPointQuartic σ β γ).eval u = 0) :
    IsMcfFixedPoint 1 σ β γ (u, β * u / (2 * u + σ), -(γ * u) / σ) := by
  obtain ⟨hu0, huσ, h2u⟩ := root_nonvanishing_of_eval_fixedPointQuartic_eq_zero hσ hβ hu
  refine ⟨mcfDet_ne_zero_of_eval_fixedPointQuartic_eq_zero hσ hβ hu, ?_⟩
  rw [mcfStep_def]
  dsimp only
  rw [mcfDet_of_eval_fixedPointQuartic_eq_zero hσ hβ hu]
  have h2u' : u * 2 + σ ≠ 0 := by rwa [mul_comm]
  ext
  · dsimp only; field_simp [hu0, huσ]; ring
  · dsimp only; field_simp [hu0, huσ, h2u, h2u']; ring
  · dsimp only; field_simp [hu0, huσ, hσ]; ring

/-- Exact Gröbner-basis characterization of real MCF fixed points at `α = 1` when `σ ≠ 0` and
`β ≠ 0`: `(u, x, y)` is a nonsingular fixed point of `mcfStep 1 σ β γ` if and only if
`(fixedPointQuartic σ β γ).eval u = 0`, `γ * u = -σ * y`, and `fixedPointLinearX σ β γ u x = 0`. -/
theorem isMcfFixedPoint_one_iff {σ β γ u x y : ℝ} (hσ : σ ≠ 0) (hβ : β ≠ 0) :
    IsMcfFixedPoint 1 σ β γ (u, x, y) ↔
      (fixedPointQuartic σ β γ).eval u = 0 ∧
        γ * u = -σ * y ∧
        fixedPointLinearX σ β γ u x = 0 := by
  constructor
  · exact isMcfFixedPoint_one_imp
  · rintro ⟨hu, hy, hx⟩
    have h2u : 2 * u + σ ≠ 0 := two_mul_add_ne_zero_of_eval_fixedPointQuartic_eq_zero hσ hβ hu
    have hsyz := fixedPointLinearX_syzygy σ β γ u x
    simp only [hx, hu, mul_zero, sub_zero] at hsyz
    have hcoeff : β * σ ^ 3 ≠ 0 := mul_ne_zero hβ (pow_ne_zero 3 hσ)
    have hx_rel : (2 * u + σ) * x - β * u = 0 :=
      (mul_eq_zero.mp hsyz.symm).resolve_left hcoeff
    have hx_eq : x = β * u / (2 * u + σ) := by rw [eq_div_iff h2u]; linarith
    have hy_eq : y = -(γ * u) / σ := by rw [eq_div_iff hσ]; linarith
    rw [hx_eq, hy_eq]
    exact isMcfFixedPoint_of_eval_fixedPointQuartic_eq_zero hσ hβ hu

/-- Equivalence between a nonsingular `2 × 2` Hermitian matrix fixed point `hermitianMat2 u u x y`
of the continued-fraction step and `IsMcfFixedPoint α σ β γ (u, x, y)`. -/
theorem hermitianMat2_fixedPoint_iff_isMcfFixedPoint (α σ β γ u x y : ℝ) :
    ((hermitianMat2 u u x y).det ≠ 0 ∧
        hermitianMat2 0 0 β γ - (σ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
            hermitianMat2 0 0 α 0 * (hermitianMat2 u u x y)⁻¹ * hermitianMat2 0 0 α 0 =
          hermitianMat2 u u x y) ↔
      IsMcfFixedPoint α σ β γ (u, x, y) := by
  have hdet : (hermitianMat2 u u x y).det ≠ 0 ↔ mcfDet (u, x, y) ≠ 0 := by
    rw [det_hermitianMat2, mcfDet4_diag]
    exact Complex.ofReal_ne_zero
  constructor
  · rintro ⟨hd_mat, hmat⟩
    have hd : mcfDet (u, x, y) ≠ 0 := hdet.mp hd_mat
    rw [hermitianMat2_diag_step α σ β γ u x y hd] at hmat
    rcases hermitianMat2_inj.mp hmat with ⟨hu, -, hx, hy⟩
    exact ⟨hd, Prod.ext hu (Prod.ext hx hy)⟩
  · rintro ⟨hd, hfp⟩
    refine ⟨hdet.mpr hd, ?_⟩
    rw [hermitianMat2_diag_step α σ β γ u x y hd, hfp]

/-- Exact `2 × 2` Hermitian matrix fixed-point characterization at scale `α = 1` via the quartic
`fixedPointQuartic` and linear relations when `σ ≠ 0` and `β ≠ 0`. -/
theorem hermitianMat2_fixedPoint_one_iff {σ β γ u x y : ℝ} (hσ : σ ≠ 0) (hβ : β ≠ 0) :
    ((hermitianMat2 u u x y).det ≠ 0 ∧
        hermitianMat2 0 0 β γ - (σ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
            hermitianMat2 0 0 1 0 * (hermitianMat2 u u x y)⁻¹ * hermitianMat2 0 0 1 0 =
          hermitianMat2 u u x y) ↔
      (fixedPointQuartic σ β γ).eval u = 0 ∧
        γ * u = -σ * y ∧
        fixedPointLinearX σ β γ u x = 0 :=
  (hermitianMat2_fixedPoint_iff_isMcfFixedPoint 1 σ β γ u x y).trans
    (isMcfFixedPoint_one_iff hσ hβ)

/-! ### 4. General-`α` Scale Invariance -/

/-- Rescaling `(u, x, y)` by `1 / |α|` divides `mcfDet` by `α ^ 2`. -/
theorem mcfDet_div_abs (α u x y : ℝ) :
    mcfDet (u / |α|, x / |α|, y / |α|) = mcfDet (u, x, y) / α ^ 2 := by
  rw [mcfDet_mk, mcfDet_mk, div_pow, div_pow, div_pow, sq_abs, sub_div, sub_div]

/-- Recovering `mcfStep α σ β γ` from the unit-scale recurrence `mcfStep 1` via rescaling by `|α|`
when `α ≠ 0`. -/
theorem mcfStep_eq_mul_abs_mcfStep_one {α : ℝ} (hα : α ≠ 0) (σ β γ u x y : ℝ) :
    mcfStep α σ β γ (u, x, y) =
      let (u₁, x₁, y₁) := mcfStep 1 (σ / |α|) (β / |α|) (γ / |α|) (u / |α|, x / |α|, y / |α|)
      (|α| * u₁, |α| * x₁, |α| * y₁) := by
  have habs : |α| ≠ 0 := abs_ne_zero.mpr hα
  rw [mcfStep_def, mcfStep_def]
  dsimp only
  rw [mcfDet_div_abs, ← sq_abs]
  ext
  · dsimp only; field_simp [habs]
  · dsimp only; field_simp [habs]
  · dsimp only; field_simp [habs]

/-- General-`α` fixed-point rescaling: for `α ≠ 0`, `(u, x, y)` is a nonsingular fixed point of
`mcfStep α σ β γ` if and only if `(u / |α|, x / |α|, y / |α|)` is a nonsingular fixed point of
`mcfStep 1 (σ / |α|) (β / |α|) (γ / |α|)`. -/
theorem isMcfFixedPoint_iff_one_div_abs {α : ℝ} (hα : α ≠ 0) {σ β γ u x y : ℝ} :
    IsMcfFixedPoint α σ β γ (u, x, y) ↔
      IsMcfFixedPoint 1 (σ / |α|) (β / |α|) (γ / |α|) (u / |α|, x / |α|, y / |α|) := by
  have habs : |α| ≠ 0 := abs_ne_zero.mpr hα
  have hα2 : α ^ 2 ≠ 0 := pow_ne_zero 2 hα
  have hdet_iff : mcfDet (u, x, y) ≠ 0 ↔ mcfDet (u / |α|, x / |α|, y / |α|) ≠ 0 := by
    rw [mcfDet_div_abs]
    refine ⟨fun hd ↦ div_ne_zero hd hα2, fun hd h0 ↦ hd ?_⟩
    rw [h0, zero_div]
  constructor
  · rintro ⟨hd, hfp⟩
    refine ⟨hdet_iff.mp hd, ?_⟩
    have hstep := mcfStep_eq_mul_abs_mcfStep_one hα σ β γ u x y
    rw [hfp] at hstep
    set q := mcfStep 1 (σ / |α|) (β / |α|) (γ / |α|) (u / |α|, x / |α|, y / |α|)
    have h1 : u = |α| * q.1 := congr_arg Prod.fst hstep
    have h2 : x = |α| * q.2.1 := congr_arg (fun p ↦ p.2.1) hstep
    have h3 : y = |α| * q.2.2 := congr_arg (fun p ↦ p.2.2) hstep
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · rw [h1, mul_div_cancel_left₀ _ habs]
    · rw [h2, mul_div_cancel_left₀ _ habs]
    · rw [h3, mul_div_cancel_left₀ _ habs]
  · rintro ⟨hd1, hfp1⟩
    refine ⟨hdet_iff.mpr hd1, ?_⟩
    rw [mcfStep_eq_mul_abs_mcfStep_one hα σ β γ u x y, hfp1]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> exact mul_div_cancel₀ _ habs

/-- Gröbner fixed-point characterization for general nonzero hopping scale `α ≠ 0`, `σ ≠ 0`, and
`β ≠ 0`. -/
theorem isMcfFixedPoint_iff_quartic_of_ne_zero {α σ β γ u x y : ℝ}
    (hα : α ≠ 0) (hσ : σ ≠ 0) (hβ : β ≠ 0) :
    IsMcfFixedPoint α σ β γ (u, x, y) ↔
      (fixedPointQuartic (σ / |α|) (β / |α|) (γ / |α|)).eval (u / |α|) = 0 ∧
        γ * u = -σ * y ∧
        fixedPointLinearX (σ / |α|) (β / |α|) (γ / |α|) (u / |α|) (x / |α|) = 0 := by
  have habs : |α| ≠ 0 := abs_ne_zero.mpr hα
  rw [isMcfFixedPoint_iff_one_div_abs hα,
    isMcfFixedPoint_one_iff (div_ne_zero hσ habs) (div_ne_zero hβ habs)]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  constructor <;> intro h <;> field_simp [habs] at h ⊢ <;> linarith

/-- Explicit non-degenerate rational fixed-point witness with `α = 1`, `σ = 15 / 4`, `β = 3 / 2`,
`γ = 5 / 4`, `σ ^ 2 ≠ γ ^ 2`, and `(u, x, y) = (-3, 2, 1)` (`mcfDet (-3, 2, 1) = 4 ≠ 0`). -/
theorem isMcfFixedPoint_rational_witness :
    IsMcfFixedPoint 1 (15 / 4) (3 / 2) (5 / 4) (-3, 2, 1) ∧
      IsValidMcfOrbit 1 (15 / 4) (3 / 2) (5 / 4) (fun _ ↦ (-3, 2, 1)) := by
  have hfp : IsMcfFixedPoint 1 (15 / 4) (3 / 2) (5 / 4) (-3, 2, 1) := by
    rw [isMcfFixedPoint_iff, mcfStep_def]
    norm_num
  exact ⟨hfp, fun _ ↦ ⟨hfp.1, hfp.2.symm⟩⟩

end Papers.arxiv_2504_16424

end
