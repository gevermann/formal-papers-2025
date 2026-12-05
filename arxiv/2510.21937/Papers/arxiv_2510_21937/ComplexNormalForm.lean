module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandra Celletti, Christoph Lhotka,
   Giuseppe Pucacco, "The dynamics around the collinear points of the elliptic three-body
   problem: A normal form approach", arXiv:2510.21937, https://arxiv.org/abs/2510.21937v1, DOI:
   https://doi.org/10.1016/j.physd.2024.134302. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_21937.QuadraticHamiltonian
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-!
# Canonical Complexification and Eccentric Quadratic Hamiltonian Expansion

This module formalizes the canonical `Sp(6, ℂ)` complexification reducing the zero-order quadratic
Hamiltonian to diagonal form `λ_x q₁ p₁ + i ω_y q₂ p₂ + i ω_z q₃ p₃ + F`, its synchronous `1:1`
resonant split, and the convergent `(-e)^n cos^n f` expansion of the full eccentric quadratic
Hamiltonian `ℋ_{quadr}` from Celletti, Lhotka, and Pucacco (`arXiv:2510.21937v1`), under standard
Lean axioms.

## Main declarations

- `complexifyVec`, `uncomplexifyVec`, `complexifyEquiv`, `stdComplexSymplecticForm`,
  `stdComplexSymplecticForm_complexifyVec`, `complexifyMatrix`,
  `complexifyMatrix_mem_symplecticGroup`, `complexifyMatrix_det`: canonical `Sp(6, ℂ)`
  complexification `(q₁, q₂, q₃, p₁, p₂, p₃) ↦ (x̃, ỹ, z̃, p̃_x, p̃_y, p̃_z)`.
- `diagQuadHamiltonianComplex`, `diagQuadHamiltonianComplex_complexifyVec`,
  `extendedQuadHamiltonian0_complexifyVec`, `diagQuadHamiltonianComplex_resonant_split`: diagonal
  zero-order normal form `ℋ_0` and decomposition into `H_0^{(res)} + i δ q₂ p₂`.
- `legendreT₂`, `legendreT₂_def`, `eccentricQuadHamiltonian`,
  `eccentricQuadHamiltonian_eq_quadHamiltonian0_sub_tsum`, `fullDiagComplexMatrix`,
  `fullDiagComplexMatrix_mem_symplecticGroup`, `complexToLocalPhase`,
  `eccentricQuadHamiltonianComplex`, `hasSum_eccentricQuadHamiltonianComplex_perturbation`,
  `eccentricQuadHamiltonianComplex_complexToLocalPhase`: full `f`-dependent eccentric quadratic
  Hamiltonian `ℋ_{quadr}` and its convergent geometric series in `(-e)^n cos^n f`.

## Source correspondence

- `\label{H0D}`, `\label{Hc}` (`E_HALO_v15_C.tex`, lines 514–540): canonical complexification,
  eccentric quadratic expansion `ℋ_{quadr}` (with extended action `F = -J_4` matching `\label{ham2}`
  and `\label{H0D}`), and diagonal zero-order Hamiltonian `ℋ_0`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_21937

open Matrix

/-- Canonical complexification mapping `(q₁, q₂, q₃, p₁, p₂, p₃)` to
`(x̃, ỹ, z̃, p̃_x, p̃_y, p̃_z)`. -/
noncomputable def complexifyVec (w : Fin 6 → ℂ) : Fin 6 → ℂ
  | 0 => w 0
  | 1 => (w 1 + Complex.I * w 4) / (Real.sqrt 2 : ℂ)
  | 2 => (w 2 + Complex.I * w 5) / (Real.sqrt 2 : ℂ)
  | 3 => w 3
  | 4 => (Complex.I * w 1 + w 4) / (Real.sqrt 2 : ℂ)
  | 5 => (Complex.I * w 2 + w 5) / (Real.sqrt 2 : ℂ)

theorem complexifyVec_def :
    complexifyVec = fun w : Fin 6 → ℂ ↦ fun i : Fin 6 ↦
      match i with
      | 0 => w 0 | 1 => (w 1 + Complex.I * w 4) / (Real.sqrt 2 : ℂ)
      | 2 => (w 2 + Complex.I * w 5) / (Real.sqrt 2 : ℂ) | 3 => w 3
      | 4 => (Complex.I * w 1 + w 4) / (Real.sqrt 2 : ℂ)
      | 5 => (Complex.I * w 2 + w 5) / (Real.sqrt 2 : ℂ) := by
  ext w i; fin_cases i <;> rfl

@[simp]
theorem complexifyVec_apply (w : Fin 6 → ℂ) (i : Fin 6) :
    complexifyVec w i =
      match i with
      | 0 => w 0 | 1 => (w 1 + Complex.I * w 4) / (Real.sqrt 2 : ℂ)
      | 2 => (w 2 + Complex.I * w 5) / (Real.sqrt 2 : ℂ) | 3 => w 3
      | 4 => (Complex.I * w 1 + w 4) / (Real.sqrt 2 : ℂ)
      | 5 => (Complex.I * w 2 + w 5) / (Real.sqrt 2 : ℂ) := by
  fin_cases i <;> rfl

/-- Inverse complexification mapping `(x̃, ỹ, z̃, p̃_x, p̃_y, p̃_z)` back to
`(q₁, q₂, q₃, p₁, p₂, p₃)`. -/
noncomputable def uncomplexifyVec (z : Fin 6 → ℂ) : Fin 6 → ℂ
  | 0 => z 0
  | 1 => (z 1 - Complex.I * z 4) / (Real.sqrt 2 : ℂ)
  | 2 => (z 2 - Complex.I * z 5) / (Real.sqrt 2 : ℂ)
  | 3 => z 3
  | 4 => (-Complex.I * z 1 + z 4) / (Real.sqrt 2 : ℂ)
  | 5 => (-Complex.I * z 2 + z 5) / (Real.sqrt 2 : ℂ)

theorem uncomplexifyVec_def :
    uncomplexifyVec = fun z : Fin 6 → ℂ ↦ fun i : Fin 6 ↦
      match i with
      | 0 => z 0 | 1 => (z 1 - Complex.I * z 4) / (Real.sqrt 2 : ℂ)
      | 2 => (z 2 - Complex.I * z 5) / (Real.sqrt 2 : ℂ) | 3 => z 3
      | 4 => (-Complex.I * z 1 + z 4) / (Real.sqrt 2 : ℂ)
      | 5 => (-Complex.I * z 2 + z 5) / (Real.sqrt 2 : ℂ) := by
  ext z i; fin_cases i <;> rfl

@[simp]
theorem uncomplexifyVec_apply (z : Fin 6 → ℂ) (i : Fin 6) :
    uncomplexifyVec z i =
      match i with
      | 0 => z 0 | 1 => (z 1 - Complex.I * z 4) / (Real.sqrt 2 : ℂ)
      | 2 => (z 2 - Complex.I * z 5) / (Real.sqrt 2 : ℂ) | 3 => z 3
      | 4 => (-Complex.I * z 1 + z 4) / (Real.sqrt 2 : ℂ)
      | 5 => (-Complex.I * z 2 + z 5) / (Real.sqrt 2 : ℂ) := by
  fin_cases i <;> rfl

private theorem sqrt_two_complex_sq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

private theorem sqrt_two_complex_ne_zero : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'

@[simp]
theorem uncomplexifyVec_complexifyVec (w : Fin 6 → ℂ) :
    uncomplexifyVec (complexifyVec w) = w := by
  have h2 := sqrt_two_complex_sq; have hne := sqrt_two_complex_ne_zero
  have hfin : (⟨2, by decide⟩ : Fin 6) = 2 ∧ (⟨3, by decide⟩ : Fin 6) = 3 ∧
      (⟨4, by decide⟩ : Fin 6) = 4 ∧ (⟨5, by decide⟩ : Fin 6) = 5 := ⟨rfl, rfl, rfl, rfl⟩
  ext i; fin_cases i <;>
    simp only [uncomplexifyVec_apply, complexifyVec_apply, Fin.zero_eta, Fin.mk_one, hfin.1,
      hfin.2.1, hfin.2.2.1, hfin.2.2.2, Fin.isValue]
  · field_simp [hne]; rw [h2]; linear_combination -w 1 * Complex.I_sq
  · field_simp [hne]; rw [h2]; linear_combination -w 2 * Complex.I_sq
  · field_simp [hne]; rw [h2]; linear_combination -w 4 * Complex.I_sq
  · field_simp [hne]; rw [h2]; linear_combination -w 5 * Complex.I_sq

@[simp]
theorem complexifyVec_uncomplexifyVec (z : Fin 6 → ℂ) :
    complexifyVec (uncomplexifyVec z) = z := by
  have h2 := sqrt_two_complex_sq; have hne := sqrt_two_complex_ne_zero
  have hfin : (⟨2, by decide⟩ : Fin 6) = 2 ∧ (⟨3, by decide⟩ : Fin 6) = 3 ∧
      (⟨4, by decide⟩ : Fin 6) = 4 ∧ (⟨5, by decide⟩ : Fin 6) = 5 := ⟨rfl, rfl, rfl, rfl⟩
  ext i; fin_cases i <;>
    simp only [complexifyVec_apply, uncomplexifyVec_apply, Fin.zero_eta, Fin.mk_one, hfin.1,
      hfin.2.1, hfin.2.2.1, hfin.2.2.2, Fin.isValue]
  · field_simp [hne]; rw [h2]; linear_combination -z 1 * Complex.I_sq
  · field_simp [hne]; rw [h2]; linear_combination -z 2 * Complex.I_sq
  · field_simp [hne]; rw [h2]; linear_combination -z 4 * Complex.I_sq
  · field_simp [hne]; rw [h2]; linear_combination -z 5 * Complex.I_sq

/-- `ℂ`-linear equivalence `(Fin 6 → ℂ) ≃ₗ[ℂ] (Fin 6 → ℂ)` given by `complexifyVec` and
`uncomplexifyVec`. -/
noncomputable def complexifyEquiv : (Fin 6 → ℂ) ≃ₗ[ℂ] (Fin 6 → ℂ) where
  toFun := complexifyVec
  invFun := uncomplexifyVec
  left_inv := uncomplexifyVec_complexifyVec
  right_inv := complexifyVec_uncomplexifyVec
  map_add' u v := by
    ext i; fin_cases i <;> simp only [complexifyVec_apply, Pi.add_apply, Fin.isValue] <;> ring
  map_smul' a u := by
    ext i; fin_cases i <;>
      simp only [complexifyVec_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Fin.isValue] <;>
      ring

theorem complexifyEquiv_def (w : Fin 6 → ℂ) : complexifyEquiv w = complexifyVec w := by rfl

@[simp]
theorem complexifyEquiv_apply (w : Fin 6 → ℂ) : complexifyEquiv w = complexifyVec w := by rfl

@[simp]
theorem complexifyEquiv_symm_apply (z : Fin 6 → ℂ) :
    complexifyEquiv.symm z = uncomplexifyVec z := by rfl

/-- Standard complex symplectic form on `ℂ⁶` ordered as `(q₁, q₂, q₃, p₁, p₂, p₃)`. -/
def stdComplexSymplecticForm (u v : Fin 6 → ℂ) : ℂ :=
  (u 0 * v 3 - u 3 * v 0) + (u 1 * v 4 - u 4 * v 1) + (u 2 * v 5 - u 5 * v 2)

theorem stdComplexSymplecticForm_def :
    stdComplexSymplecticForm = fun u v : Fin 6 → ℂ ↦
      (u 0 * v 3 - u 3 * v 0) + (u 1 * v 4 - u 4 * v 1) + (u 2 * v 5 - u 5 * v 2) := by rfl

@[simp]
theorem stdComplexSymplecticForm_apply (u v : Fin 6 → ℂ) :
    stdComplexSymplecticForm u v =
      (u 0 * v 3 - u 3 * v 0) + (u 1 * v 4 - u 4 * v 1) + (u 2 * v 5 - u 5 * v 2) := by rfl

/-- `complexifyVec` preserves `stdComplexSymplecticForm`. -/
theorem stdComplexSymplecticForm_complexifyVec (u v : Fin 6 → ℂ) :
    stdComplexSymplecticForm (complexifyVec u) (complexifyVec v) =
      stdComplexSymplecticForm u v := by
  have h2 := sqrt_two_complex_sq; have hne := sqrt_two_complex_ne_zero
  simp only [stdComplexSymplecticForm_apply, complexifyVec_apply, Fin.isValue]
  field_simp [hne]
  rw [h2]
  linear_combination (u 4 * v 1 - u 1 * v 4 + u 5 * v 2 - u 2 * v 5) * Complex.I_sq

/-- Matrix representation of `complexifyVec` on `Fin 3 ⊕ Fin 3 → ℂ`. -/
noncomputable def complexifyMatrix : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ :=
  let c : ℂ := (Real.sqrt 2 : ℂ)⁻¹; let ic : ℂ := Complex.I * c
  let diag3 : ℂ → ℂ → ℂ → Matrix (Fin 3) (Fin 3) ℂ := fun a b d ↦ Matrix.diagonal ![a, b, d]
  Matrix.fromBlocks (diag3 1 c c) (diag3 0 ic ic) (diag3 0 ic ic) (diag3 1 c c)

theorem complexifyMatrix_def :
    complexifyMatrix =
      (let c : ℂ := (Real.sqrt 2 : ℂ)⁻¹; let ic : ℂ := Complex.I * c
      let diag3 : ℂ → ℂ → ℂ → Matrix (Fin 3) (Fin 3) ℂ := fun a b d ↦ Matrix.diagonal ![a, b, d]
      Matrix.fromBlocks (diag3 1 c c) (diag3 0 ic ic) (diag3 0 ic ic) (diag3 1 c c)) := by rfl

@[simp]
theorem complexifyMatrix_apply (i j : Fin 3 ⊕ Fin 3) :
    complexifyMatrix i j =
      (let c : ℂ := (Real.sqrt 2 : ℂ)⁻¹; let ic : ℂ := Complex.I * c
      let diag3 : ℂ → ℂ → ℂ → Matrix (Fin 3) (Fin 3) ℂ := fun a b d ↦ Matrix.diagonal ![a, b, d]
      Matrix.fromBlocks (diag3 1 c c) (diag3 0 ic ic) (diag3 0 ic ic) (diag3 1 c c)) i j := by rfl

/-- `complexifyMatrix` belongs to `Sp(6, ℂ)`. -/
theorem complexifyMatrix_mem_symplecticGroup :
    complexifyMatrix ∈ Matrix.symplecticGroup (Fin 3) ℂ := by
  have h2 := sqrt_two_complex_sq; have hne := sqrt_two_complex_ne_zero
  have hc : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = 1 / 2 := by
    field_simp [hne]; rw [h2]
  have hic : (Complex.I * (Real.sqrt 2 : ℂ)⁻¹) * (Complex.I * (Real.sqrt 2 : ℂ)⁻¹) = -1 / 2 := by
    field_simp [hne]; rw [h2, Complex.I_sq]; norm_num
  rw [complexifyMatrix_def]; dsimp only
  rw [SymplecticGroup.fromBlocks_mem_iff]
  refine ⟨?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal_transpose] <;> ring
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal_transpose] <;> ring
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.diagonal_transpose, hc, hic] <;> norm_num

/-- `complexifyMatrix` is unimodular (`det = 1`). -/
theorem complexifyMatrix_det : complexifyMatrix.det = 1 :=
  SymplecticGroup.det_eq_one complexifyMatrix_mem_symplecticGroup

/-- Complexified diagonalized quadratic Hamiltonian `H̃_0^{(q)}` on `ℂ⁶`. -/
noncomputable def diagQuadHamiltonianComplex (lamx omegay omegaz : ℂ) (z : Fin 6 → ℂ) : ℂ :=
  lamx * z 0 * z 3 + (omegay / 2) * (z 1 ^ 2 + z 4 ^ 2) + (omegaz / 2) * (z 2 ^ 2 + z 5 ^ 2)

theorem diagQuadHamiltonianComplex_def :
    diagQuadHamiltonianComplex = fun lamx omegay omegaz : ℂ ↦ fun z : Fin 6 → ℂ ↦
      lamx * z 0 * z 3 + (omegay / 2) * (z 1 ^ 2 + z 4 ^ 2) +
        (omegaz / 2) * (z 2 ^ 2 + z 5 ^ 2) := by rfl

@[simp]
theorem diagQuadHamiltonianComplex_apply (lamx omegay omegaz : ℂ) (z : Fin 6 → ℂ) :
    diagQuadHamiltonianComplex lamx omegay omegaz z =
      lamx * z 0 * z 3 + (omegay / 2) * (z 1 ^ 2 + z 4 ^ 2) +
        (omegaz / 2) * (z 2 ^ 2 + z 5 ^ 2) := by rfl

/-- Diagonal complex normal form: `diagQuadHamiltonianComplex` in complex coordinates `(q, p)`
equals `λ_x q₁ p₁ + i ω_y q₂ p₂ + i ω_z q₃ p₃`. -/
theorem diagQuadHamiltonianComplex_complexifyVec (lamx omegay omegaz : ℂ) (w : Fin 6 → ℂ) :
    diagQuadHamiltonianComplex lamx omegay omegaz (complexifyVec w) =
      lamx * w 0 * w 3 + Complex.I * omegay * w 1 * w 4 + Complex.I * omegaz * w 2 * w 5 := by
  have h2 := sqrt_two_complex_sq; have hne := sqrt_two_complex_ne_zero
  simp only [diagQuadHamiltonianComplex_apply, complexifyVec_apply, Fin.isValue]
  field_simp [hne]
  rw [h2]
  linear_combination (omegay * (w 1 ^ 2 + w 4 ^ 2) + omegaz * (w 2 ^ 2 + w 5 ^ 2)) * Complex.I_sq

/-- Extended phase-space zero-order normal form `ℋ_0(p, q) = λ_x q₁ p₁ + i ω_y q₂ p₂ + i ω_z q₃ p₃
+ F`. -/
theorem extendedQuadHamiltonian0_complexifyVec (c₂ : ℝ) (F : ℂ) (w : Fin 6 → ℂ) :
    diagQuadHamiltonianComplex (lambdaX c₂) (omegaY c₂) (omegaZ c₂) (complexifyVec w) + F =
      (lambdaX c₂ : ℂ) * w 0 * w 3 + Complex.I * (omegaY c₂ : ℂ) * w 1 * w 4 +
        Complex.I * (omegaZ c₂ : ℂ) * w 2 * w 5 + F := by
  rw [diagQuadHamiltonianComplex_complexifyVec]

/-- Decomposition of the complex normal form into the synchronous `1:1` resonant part
`λ_x q₁ p₁ + i ω_z (q₂ p₂ + q₃ p₃)` and the detuning term `i δ q₂ p₂`. -/
theorem diagQuadHamiltonianComplex_resonant_split (c₂ : ℝ) (w : Fin 6 → ℂ) :
    diagQuadHamiltonianComplex (lambdaX c₂) (omegaY c₂) (omegaZ c₂) (complexifyVec w) =
      (lambdaX c₂ : ℂ) * w 0 * w 3 +
        Complex.I * (omegaZ c₂ : ℂ) * (w 1 * w 4 + w 2 * w 5) +
        Complex.I * (detuning c₂ : ℂ) * w 1 * w 4 := by
  rw [diagQuadHamiltonianComplex_complexifyVec, detuning_apply, Complex.ofReal_sub]
  ring

/-! ### Eccentric quadratic Hamiltonian expansion -/

/-- Second-degree homogeneous Legendre polynomial `T₂(x, y, z) = (2 x² - y² - z²) / 2` over any
division ring `R`. -/
def legendreT₂ {R : Type*} [DivisionRing R] (x : Fin 3 → R) : R :=
  (2 * x 0 ^ 2 - x 1 ^ 2 - x 2 ^ 2) / 2

/-- Unapplied unfolding of `legendreT₂`. -/
theorem legendreT₂_def {R : Type*} [DivisionRing R] :
    legendreT₂ (R := R) = fun x : Fin 3 → R ↦ (2 * x 0 ^ 2 - x 1 ^ 2 - x 2 ^ 2) / 2 := by
  rfl

@[simp]
theorem legendreT₂_apply {R : Type*} [DivisionRing R] (x : Fin 3 → R) :
    legendreT₂ x = (2 * x 0 ^ 2 - x 1 ^ 2 - x 2 ^ 2) / 2 := by rfl

/-- Three-term Legendre recurrence identity `T₂(q) = (3 / 2) x² - (1 / 2) ‖q‖²` at `n = 2`. -/
theorem legendreT₂_eq_recurrence (q : EuclideanSpace ℝ (Fin 3)) :
    legendreT₂ q.ofLp = (3 / 2 : ℝ) * q 0 ^ 2 - (1 / 2 : ℝ) * ‖q‖ ^ 2 := by
  simp only [legendreT₂_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  ring

/-- Full `f`-dependent quadratic part of the local collinear ERTBP Hamiltonian in real local
coordinates `(q, p) ∈ ℝ³ × ℝ³`. -/
noncomputable def eccentricQuadHamiltonian (c₂ e f : ℝ)
    (q p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / 2) * ‖p‖ ^ 2 + q 1 * p 0 - q 0 * p 1 +
    (1 / 2) * (1 - 1 / (1 + e * Real.cos f)) * ‖q‖ ^ 2 -
    (1 / (1 + e * Real.cos f)) * c₂ * legendreT₂ q.ofLp

theorem eccentricQuadHamiltonian_def (c₂ e f : ℝ) :
    eccentricQuadHamiltonian c₂ e f = fun q p : EuclideanSpace ℝ (Fin 3) ↦
      (1 / 2) * ‖p‖ ^ 2 + q 1 * p 0 - q 0 * p 1 +
        (1 / 2) * (1 - 1 / (1 + e * Real.cos f)) * ‖q‖ ^ 2 -
        (1 / (1 + e * Real.cos f)) * c₂ * legendreT₂ q.ofLp := by rfl

@[simp]
theorem eccentricQuadHamiltonian_apply (c₂ e f : ℝ) (q p : EuclideanSpace ℝ (Fin 3)) :
    eccentricQuadHamiltonian c₂ e f q p =
      (1 / 2) * ‖p‖ ^ 2 + q 1 * p 0 - q 0 * p 1 +
        (1 / 2) * (1 - 1 / (1 + e * Real.cos f)) * ‖q‖ ^ 2 -
        (1 / (1 + e * Real.cos f)) * c₂ * legendreT₂ q.ofLp := by rfl

/-- At zero eccentricity `e = 0`, `eccentricQuadHamiltonian` reduces to `quadHamiltonian0`. -/
theorem eccentricQuadHamiltonian_zero_ecc (c₂ f : ℝ) (q p : EuclideanSpace ℝ (Fin 3)) :
    eccentricQuadHamiltonian c₂ 0 f q p = quadHamiltonian0 c₂ q p := by
  simp only [eccentricQuadHamiltonian_apply, quadHamiltonian0_apply, legendreT₂_apply, zero_mul,
    add_zero, div_one, sub_self]
  ring

/-- Exact `HasSum` expansion of the `f`-dependent quadratic perturbation in powers of
`-e * cos f` for `|e| < 1`. -/
theorem hasSum_eccentricQuadHamiltonian_perturbation {e : ℝ} (he : |e| < 1) (c₂ f : ℝ)
    (q p : EuclideanSpace ℝ (Fin 3)) :
    HasSum
      (fun n : ℕ ↦
        (-e) ^ (n + 1) * Real.cos f ^ (n + 1) * ((1 / 2) * ‖q‖ ^ 2 + c₂ * legendreT₂ q.ofLp))
      (quadHamiltonian0 c₂ q p - eccentricQuadHamiltonian c₂ e f q p) := by
  have h := (hasSum_succ_inv_one_add_mul_cos he f).mul_right
    ((1 / 2) * ‖q‖ ^ 2 + c₂ * legendreT₂ q.ofLp)
  have hval :
      (1 / (1 + e * Real.cos f) - 1) * ((1 / 2) * ‖q‖ ^ 2 + c₂ * legendreT₂ q.ofLp) =
        quadHamiltonian0 c₂ q p - eccentricQuadHamiltonian c₂ e f q p := by
    simp only [quadHamiltonian0_apply, eccentricQuadHamiltonian_apply, legendreT₂_apply,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    ring
  simpa only [hval] using h

/-- Series identity expressing `eccentricQuadHamiltonian` as `quadHamiltonian0` minus the `n ≥ 1`
eccentricity series `∑_{n=1}^∞ (-e)^n cos^n f [(1/2)(x² + y² + z²) + c₂ T₂(x, y, z)]`. -/
theorem eccentricQuadHamiltonian_eq_quadHamiltonian0_sub_tsum {e : ℝ} (he : |e| < 1) (c₂ f : ℝ)
    (q p : EuclideanSpace ℝ (Fin 3)) :
    eccentricQuadHamiltonian c₂ e f q p =
      quadHamiltonian0 c₂ q p -
        ∑' n : ℕ, (-e) ^ (n + 1) * Real.cos f ^ (n + 1) *
          ((1 / 2) * ‖q‖ ^ 2 + c₂ * legendreT₂ q.ofLp) := by
  rw [(hasSum_eccentricQuadHamiltonian_perturbation he c₂ f q p).tsum_eq]
  ring

/-- Full `6 × 6` complex symplectic matrix `(spatialDiagMatrix c₂).map ofReal * complexifyMatrix`
mapping complex normal-form coordinates `(q, p)` directly to `(x, y, z, p_x, p_y, p_z)`. -/
noncomputable def fullDiagComplexMatrix (c₂ : ℝ) : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ :=
  (spatialDiagMatrix c₂).map Complex.ofRealHom * complexifyMatrix

theorem fullDiagComplexMatrix_def (c₂ : ℝ) :
    fullDiagComplexMatrix c₂ =
      (spatialDiagMatrix c₂).map Complex.ofRealHom * complexifyMatrix := by rfl

@[simp]
theorem fullDiagComplexMatrix_apply (c₂ : ℝ) (i j : Fin 3 ⊕ Fin 3) :
    fullDiagComplexMatrix c₂ i j =
      ((spatialDiagMatrix c₂).map Complex.ofRealHom * complexifyMatrix) i j := by rfl

/-- For `1 < c₂`, `fullDiagComplexMatrix c₂` belongs to `Sp(6, ℂ)`. -/
theorem fullDiagComplexMatrix_mem_symplecticGroup {c₂ : ℝ} (hc₂ : 1 < c₂) :
    fullDiagComplexMatrix c₂ ∈ Matrix.symplecticGroup (Fin 3) ℂ := by
  have hreal : (spatialDiagMatrix c₂).map Complex.ofRealHom ∈ Matrix.symplecticGroup (Fin 3) ℂ := by
    rw [SymplecticGroup.mem_iff']
    have hS := SymplecticGroup.mem_iff'.mp (spatialDiagMatrix_mem_symplecticGroup hc₂)
    have hJ : (Matrix.J (Fin 3) ℝ).map Complex.ofRealHom = Matrix.J (Fin 3) ℂ := by
      ext i j; rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.J]
    have htr : ((spatialDiagMatrix c₂).map Complex.ofRealHom)ᵀ =
        (spatialDiagMatrix c₂)ᵀ.map Complex.ofRealHom := by
      ext i j; rfl
    calc ((spatialDiagMatrix c₂).map Complex.ofRealHom)ᵀ * Matrix.J (Fin 3) ℂ *
            (spatialDiagMatrix c₂).map Complex.ofRealHom
        = ((spatialDiagMatrix c₂)ᵀ * Matrix.J (Fin 3) ℝ * spatialDiagMatrix c₂).map
            Complex.ofRealHom := by
          rw [htr, ← hJ, ← Matrix.map_mul, ← Matrix.map_mul]
      _ = Matrix.J (Fin 3) ℂ := by rw [hS, hJ]
  rw [fullDiagComplexMatrix_def]
  exact Submonoid.mul_mem _ hreal complexifyMatrix_mem_symplecticGroup

/-- Composite coordinate map sending complexified coordinates `w = (q₁, q₂, q₃, p₁, p₂, p₃) ∈ ℂ⁶`
first to `ztilde = complexifyVec w` and then via `spatialDiagMatrix c₂` to
`(x, y, z, p_x, p_y, p_z)`. -/
noncomputable def complexToLocalPhase (c₂ : ℝ) (w : Fin 6 → ℂ) : Fin 3 ⊕ Fin 3 → ℂ :=
  let ztilde := complexifyVec w
  (spatialDiagMatrix c₂).map Complex.ofRealHom *ᵥ
    Sum.elim ![ztilde 0, ztilde 1, ztilde 2] ![ztilde 3, ztilde 4, ztilde 5]

theorem complexToLocalPhase_def (c₂ : ℝ) :
    complexToLocalPhase c₂ = fun w : Fin 6 → ℂ ↦
      let ztilde := complexifyVec w
      (spatialDiagMatrix c₂).map Complex.ofRealHom *ᵥ
        Sum.elim ![ztilde 0, ztilde 1, ztilde 2] ![ztilde 3, ztilde 4, ztilde 5] := by rfl

@[simp]
theorem complexToLocalPhase_apply (c₂ : ℝ) (w : Fin 6 → ℂ) :
    complexToLocalPhase c₂ w =
      (spatialDiagMatrix c₂).map Complex.ofRealHom *ᵥ
        Sum.elim ![complexifyVec w 0, complexifyVec w 1, complexifyVec w 2]
          ![complexifyVec w 3, complexifyVec w 4, complexifyVec w 5] := by rfl

/-- Matrix-vector form `complexToLocalPhase c₂ w = fullDiagComplexMatrix c₂ *ᵥ ...`. -/
theorem complexToLocalPhase_eq_fullDiagComplexMatrix_mulVec (c₂ : ℝ) (w : Fin 6 → ℂ) :
    complexToLocalPhase c₂ w =
      fullDiagComplexMatrix c₂ *ᵥ Sum.elim ![w 0, w 1, w 2] ![w 3, w 4, w 5] := by
  have hcw :
      Sum.elim ![complexifyVec w 0, complexifyVec w 1, complexifyVec w 2]
          ![complexifyVec w 3, complexifyVec w 4, complexifyVec w 5] =
        complexifyMatrix *ᵥ Sum.elim ![w 0, w 1, w 2] ![w 3, w 4, w 5] := by
    ext i; rcases i with i | i <;> fin_cases i <;>
      simp [complexifyMatrix_apply, complexifyVec_apply, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, Fin.sum_univ_three, div_eq_mul_inv] <;> ring
  rw [complexToLocalPhase_apply, hcw, Matrix.mulVec_mulVec, fullDiagComplexMatrix_def]

/-- Complexified `f`-dependent quadratic local ERTBP Hamiltonian on `Fin 3 ⊕ Fin 3 → ℂ`. -/
noncomputable def eccentricQuadHamiltonianComplex (c₂ e f : ℝ)
    (ξ : Fin 3 ⊕ Fin 3 → ℂ) : ℂ :=
  let x := ξ ∘ Sum.inl; let p := ξ ∘ Sum.inr
  (1 / 2 : ℂ) * (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) + x 1 * p 0 - x 0 * p 1 +
    (1 / 2 : ℂ) * (1 - 1 / (1 + (e : ℂ) * (Real.cos f : ℂ))) *
      (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) -
    (1 / (1 + (e : ℂ) * (Real.cos f : ℂ))) * (c₂ : ℂ) * legendreT₂ x

theorem eccentricQuadHamiltonianComplex_def (c₂ e f : ℝ) :
    eccentricQuadHamiltonianComplex c₂ e f = fun ξ : Fin 3 ⊕ Fin 3 → ℂ ↦
      let x := ξ ∘ Sum.inl; let p := ξ ∘ Sum.inr
      (1 / 2 : ℂ) * (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) + x 1 * p 0 - x 0 * p 1 +
        (1 / 2 : ℂ) * (1 - 1 / (1 + (e : ℂ) * (Real.cos f : ℂ))) *
          (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) -
        (1 / (1 + (e : ℂ) * (Real.cos f : ℂ))) * (c₂ : ℂ) * legendreT₂ x := by rfl

@[simp]
theorem eccentricQuadHamiltonianComplex_apply (c₂ e f : ℝ) (ξ : Fin 3 ⊕ Fin 3 → ℂ) :
    eccentricQuadHamiltonianComplex c₂ e f ξ =
      (let x := ξ ∘ Sum.inl; let p := ξ ∘ Sum.inr
      (1 / 2 : ℂ) * (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) + x 1 * p 0 - x 0 * p 1 +
        (1 / 2 : ℂ) * (1 - 1 / (1 + (e : ℂ) * (Real.cos f : ℂ))) *
          (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) -
        (1 / (1 + (e : ℂ) * (Real.cos f : ℂ))) * (c₂ : ℂ) * legendreT₂ x) := by rfl

/-- Compatibility of `eccentricQuadHamiltonianComplex` with the real `eccentricQuadHamiltonian` on
real phase-space points. -/
theorem eccentricQuadHamiltonianComplex_ofReal (c₂ e f : ℝ)
    (q p : EuclideanSpace ℝ (Fin 3)) :
    eccentricQuadHamiltonianComplex c₂ e f
        (Sum.elim (fun i ↦ (q i : ℂ)) (fun i ↦ (p i : ℂ))) =
      (eccentricQuadHamiltonian c₂ e f q p : ℂ) := by
  simp only [eccentricQuadHamiltonianComplex_apply, eccentricQuadHamiltonian_apply,
    legendreT₂_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Function.comp_apply,
    Sum.elim_inl, Sum.elim_inr]
  push_cast
  ring

private theorem zeroEccQuadComplex_comp_spatialDiagMatrix {c₂ : ℝ} (hc₂ : 1 < c₂)
    (f : ℝ) (ztilde : Fin 6 → ℂ) :
    eccentricQuadHamiltonianComplex c₂ 0 f
        ((spatialDiagMatrix c₂).map Complex.ofRealHom *ᵥ
          Sum.elim ![ztilde 0, ztilde 1, ztilde 2] ![ztilde 3, ztilde 4, ztilde 5]) =
      diagQuadHamiltonianComplex (lambdaX c₂) (omegaY c₂) (omegaZ c₂) ztilde := by
  set S₂ := (sympDiagMatrix c₂).map Complex.ofRealHom
  set M₂ := (planarQuadMatrix c₂).map Complex.ofRealHom
  set D₂ := (planarDiagMatrix (lambdaX c₂) (omegaY c₂)).map Complex.ofRealHom
  have hJ₂ : (Matrix.J (Fin 2) ℝ).map Complex.ofRealHom = Matrix.J (Fin 2) ℂ := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.J]
  have hS₂ : S₂ᵀ * Matrix.J (Fin 2) ℂ * S₂ = Matrix.J (Fin 2) ℂ := by
    have h := SymplecticGroup.mem_iff'.mp (sympDiagMatrix_mem_symplecticGroup hc₂)
    have htr : S₂ᵀ = (sympDiagMatrix c₂)ᵀ.map Complex.ofRealHom := by ext i j; rfl
    calc S₂ᵀ * Matrix.J (Fin 2) ℂ * S₂
        = ((sympDiagMatrix c₂)ᵀ * Matrix.J (Fin 2) ℝ * sympDiagMatrix c₂).map
            Complex.ofRealHom := by rw [htr, ← hJ₂, ← Matrix.map_mul, ← Matrix.map_mul]
      _ = Matrix.J (Fin 2) ℂ := by rw [h, hJ₂]
  have hM₂ : M₂ * S₂ = S₂ * D₂ := by
    simp only [M₂, S₂, D₂, ← Matrix.map_mul, planarQuadMatrix_mul_sympDiagMatrix hc₂]
  let ztilde₂ : Fin 2 ⊕ Fin 2 → ℂ := Sum.elim ![ztilde 0, ztilde 1] ![ztilde 3, ztilde 4]
  set ξ := (spatialDiagMatrix c₂).map Complex.ofRealHom *ᵥ
    Sum.elim ![ztilde 0, ztilde 1, ztilde 2] ![ztilde 3, ztilde 4, ztilde 5]
  have hsplit :
      eccentricQuadHamiltonianComplex c₂ 0 f ξ =
        (1 / 2 : ℂ) * ((S₂ *ᵥ ztilde₂) ⬝ᵥ ((Matrix.J (Fin 2) ℂ * M₂) *ᵥ (S₂ *ᵥ ztilde₂))) +
          (1 / 2 : ℂ) * (ξ (Sum.inr 2) ^ 2 + (c₂ : ℂ) * ξ (Sum.inl 2) ^ 2) := by
    have hξ₂ : S₂ *ᵥ ztilde₂ =
        Sum.elim ![ξ (Sum.inl 0), ξ (Sum.inl 1)] ![ξ (Sum.inr 0), ξ (Sum.inr 1)] := by
      ext k; rcases k with k | k <;> fin_cases k <;>
        simp [ξ, S₂, ztilde₂, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three,
          Fin.sum_univ_two, spatialDiagMatrix_apply]
    rw [hξ₂]
    simp [eccentricQuadHamiltonianComplex_apply, legendreT₂_apply, M₂, planarQuadMatrix_def,
      Matrix.J, dotProduct, Matrix.mulVec, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
    ring
  have hplanar :
      (1 / 2 : ℂ) * ((S₂ *ᵥ ztilde₂) ⬝ᵥ ((Matrix.J (Fin 2) ℂ * M₂) *ᵥ (S₂ *ᵥ ztilde₂))) =
        (lambdaX c₂ : ℂ) * ztilde 0 * ztilde 3 +
          ((omegaY c₂ : ℂ) / 2) * (ztilde 1 ^ 2 + ztilde 4 ^ 2) := by
    have hq :
        (S₂ *ᵥ ztilde₂) ⬝ᵥ ((Matrix.J (Fin 2) ℂ * M₂) *ᵥ (S₂ *ᵥ ztilde₂)) =
          ztilde₂ ⬝ᵥ ((S₂ᵀ * Matrix.J (Fin 2) ℂ * S₂ * D₂) *ᵥ ztilde₂) := by
      calc (S₂ *ᵥ ztilde₂) ⬝ᵥ ((Matrix.J (Fin 2) ℂ * M₂) *ᵥ (S₂ *ᵥ ztilde₂))
          = (S₂ *ᵥ ztilde₂) ⬝ᵥ ((Matrix.J (Fin 2) ℂ * (M₂ * S₂)) *ᵥ ztilde₂) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = (S₂ *ᵥ ztilde₂) ⬝ᵥ ((Matrix.J (Fin 2) ℂ * S₂ * D₂) *ᵥ ztilde₂) := by
            rw [hM₂, ← Matrix.mul_assoc]
        _ = ztilde₂ ⬝ᵥ ((S₂ᵀ * Matrix.J (Fin 2) ℂ * S₂ * D₂) *ᵥ ztilde₂) := by
            rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.dotProduct_mulVec]
            simp only [Matrix.mul_assoc]
    rw [hq, hS₂]
    simp [D₂, planarDiagMatrix_def, ztilde₂, Matrix.J, dotProduct, Matrix.mulVec, Matrix.mul_apply,
      Fintype.sum_sum_type, Fin.sum_univ_two]
    ring
  have hvert :
      (1 / 2 : ℂ) * (ξ (Sum.inr 2) ^ 2 + (c₂ : ℂ) * ξ (Sum.inl 2) ^ 2) =
        ((omegaZ c₂ : ℂ) / 2) * (ztilde 2 ^ 2 + ztilde 5 ^ 2) := by
    have hx2 : ξ (Sum.inl 2) = ((Real.sqrt (omegaZ c₂) : ℂ))⁻¹ * ztilde 2 := by
      simp [ξ, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three,
        spatialDiagMatrix_apply]
    have hp2 : ξ (Sum.inr 2) = (Real.sqrt (omegaZ c₂) : ℂ) * ztilde 5 := by
      simp [ξ, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three,
        spatialDiagMatrix_apply]
    have hoz_pos := omegaZ_pos_of_one_lt hc₂
    have hoz_ne : (omegaZ c₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hoz_pos.ne'
    have hsq_rt : ((Real.sqrt (omegaZ c₂) : ℝ) : ℂ) ^ 2 = (omegaZ c₂ : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hoz_pos.le]
    have hsq_oz : (c₂ : ℂ) = (omegaZ c₂ : ℂ) ^ 2 := by
      rw [← Complex.ofReal_pow, omegaZ_sq_of_one_lt hc₂]
    rw [hx2, hp2, mul_pow, mul_pow, inv_pow, hsq_rt, hsq_oz]
    field_simp [hoz_ne]; ring
  rw [hsplit, hplanar, hvert, diagQuadHamiltonianComplex_apply]

/-- Convergent `HasSum` expansion of the `f`-dependent quadratic perturbation in complexified
normal-form coordinates `w = (q, p)` for `1 < c₂` and `|e| < 1`. -/
theorem hasSum_eccentricQuadHamiltonianComplex_perturbation {c₂ e : ℝ} (hc₂ : 1 < c₂)
    (he : |e| < 1) (f : ℝ) (w : Fin 6 → ℂ) :
    let x : Fin 3 → ℂ := complexToLocalPhase c₂ w ∘ Sum.inl
    HasSum
      (fun n : ℕ ↦
        (-e : ℂ) ^ (n + 1) * (Real.cos f : ℂ) ^ (n + 1) *
          ((1 / 2 : ℂ) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) + (c₂ : ℂ) * legendreT₂ x))
      ((lambdaX c₂ : ℂ) * w 0 * w 3 + Complex.I * (omegaY c₂ : ℂ) * w 1 * w 4 +
        Complex.I * (omegaZ c₂ : ℂ) * w 2 * w 5 -
        eccentricQuadHamiltonianComplex c₂ e f (complexToLocalPhase c₂ w)) := by
  dsimp only
  set ξ := complexToLocalPhase c₂ w
  set x : Fin 3 → ℂ := ξ ∘ Sum.inl
  have h0 : eccentricQuadHamiltonianComplex c₂ 0 f ξ =
      (lambdaX c₂ : ℂ) * w 0 * w 3 + Complex.I * (omegaY c₂ : ℂ) * w 1 * w 4 +
        Complex.I * (omegaZ c₂ : ℂ) * w 2 * w 5 := by
    rw [show ξ = _ from complexToLocalPhase_apply c₂ w,
      zeroEccQuadComplex_comp_spatialDiagMatrix hc₂ f (complexifyVec w),
      diagQuadHamiltonianComplex_complexifyVec]
  have hreal := Complex.hasSum_ofReal.mpr (hasSum_succ_inv_one_add_mul_cos he f)
  have hmul := hreal.mul_right
    ((1 / 2 : ℂ) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) + (c₂ : ℂ) * legendreT₂ x)
  have hfun :
      (fun n : ℕ ↦ (((-e) ^ (n + 1) * Real.cos f ^ (n + 1) : ℝ) : ℂ) *
          ((1 / 2 : ℂ) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) + (c₂ : ℂ) * legendreT₂ x)) =
        fun n : ℕ ↦ (-e : ℂ) ^ (n + 1) * (Real.cos f : ℂ) ^ (n + 1) *
          ((1 / 2 : ℂ) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) + (c₂ : ℂ) * legendreT₂ x) := by
    ext n; push_cast; rfl
  have hval :
      ((1 / (1 + e * Real.cos f) - 1 : ℝ) : ℂ) *
          ((1 / 2 : ℂ) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) + (c₂ : ℂ) * legendreT₂ x) =
        eccentricQuadHamiltonianComplex c₂ 0 f ξ - eccentricQuadHamiltonianComplex c₂ e f ξ := by
    simp only [eccentricQuadHamiltonianComplex_apply, legendreT₂_apply, x]
    push_cast; ring
  rw [← h0]
  simpa only [hfun, hval] using hmul

/-- Full eccentric quadratic Hamiltonian expansion `ℋ_{quadr}(p, q)` in the extended phase space
for `1 < c₂` and `|e| < 1`, expressing the `f`-dependent quadratic part in complexified
normal-form coordinates `w = (q, p)` and action `F = -J₄`. -/
theorem eccentricQuadHamiltonianComplex_complexToLocalPhase {c₂ e : ℝ} (hc₂ : 1 < c₂)
    (he : |e| < 1) (f : ℝ) (F : ℂ) (w : Fin 6 → ℂ) :
    let x : Fin 3 → ℂ := complexToLocalPhase c₂ w ∘ Sum.inl
    eccentricQuadHamiltonianComplex c₂ e f (complexToLocalPhase c₂ w) + F =
      (lambdaX c₂ : ℂ) * w 0 * w 3 + Complex.I * (omegaY c₂ : ℂ) * w 1 * w 4 +
        Complex.I * (omegaZ c₂ : ℂ) * w 2 * w 5 + F -
        ∑' n : ℕ, (-e : ℂ) ^ (n + 1) * (Real.cos f : ℂ) ^ (n + 1) *
          ((1 / 2 : ℂ) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) + (c₂ : ℂ) * legendreT₂ x) := by
  dsimp only
  rw [(hasSum_eccentricQuadHamiltonianComplex_perturbation hc₂ he f w).tsum_eq]
  ring

end Papers.arxiv_2510_21937
