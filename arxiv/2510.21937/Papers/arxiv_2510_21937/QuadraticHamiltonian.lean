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

public import TauCeti.LinearAlgebra.SymplecticGroup
public import TauCeti.Geometry.Symplectic.Hamiltonian.Standard
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-!
# Zero-Order Quadratic Hamiltonian, Linear Spectrum, and Real Symplectic Diagonalization

This module formalizes the eccentricity geometric series expansion, the zero-order quadratic
Hamiltonian around a collinear equilibrium point of the elliptic restricted three-body problem, the
linear stability spectrum (`saddle × center × center`), and the explicit `Sp(4, ℝ)` and `Sp(6, ℝ)`
real symplectic diagonalizations from Celletti, Lhotka, and Pucacco (`arXiv:2510.21937v1`), under
standard Lean axioms.

## Main declarations

- `one_add_mul_cos_pos`, `one_add_mul_cos_ne_zero`, `hasSum_inv_one_add_mul_cos`,
  `tsum_inv_one_add_mul_cos`, `hasSum_bookkeeping_inv_one_add_mul_cos`,
  `hasSum_succ_inv_one_add_mul_cos`: positivity of `1 + e cos f` and convergent geometric series
  expansions of `1 / (1 + e cos f)` and its `n ≥ 1` tail for `|e| < 1`.
- `twoByTwo`, `quadHamiltonian0`, `quadHamiltonian0Planar`, `phaseToVec`, `vecToPhase`,
  `planarQuadMatrix`, `paperJ`, `quadPlanarGrad`, `hasFDerivAt_quadHamiltonian0Planar`,
  `phaseToVec_hamiltonianVectorField_quadHamiltonian0Planar`, `paperJ_mulVec_quadPlanarGrad`,
  `transpose_J_mul_planarQuadMatrix`, `quadHamiltonian0Planar_eq_quadraticForm`: zero-order
  quadratic Hamiltonian `H_0^{(q)}`, planar matrix `M`, `TauCeti.stdSymplecticForm` Hamiltonian
  vector field, and `sp(4, ℝ)` infinitesimal symplectic symmetry `(J * M)ᵀ = J * M`.
- `eta₁`, `eta₁_def`, `eta₂`, `eta₂_def`, `eta₁_add_eta₂`, `eta₁_mul_eta₂_of_one_lt`, `lambdaX`,
  `omegaY`, `omegaZ`, `detuning`, `omegaZ_lt_omegaY_of_one_lt`, `detuning_pos_of_one_lt`,
  `charpoly_planarQuadMatrix_expanded`, `charpoly_planarQuadMatrix`: biquadratic roots `η₁ < 0 < η₂`
  for `1 < c₂`, characteristic rate `λ_x`, elliptic frequencies `ω_y > ω_z > 0`, positive detuning
  `δ = ω_y - ω_z`, and characteristic polynomial factorization `(X² - η₁)(X² - η₂)`.
- `planarDiagMatrix`, `sympSigma`, `sympKappa`, `sympScale₁`, `sympScale₁_pos_of_one_lt`,
  `sympScale₂`, `sympScale₂_pos_of_one_lt`, `sympDiagMatrix`, `planarQuadMatrix_mul_sympDiagMatrix`,
  `sympDiagMatrix_mem_symplecticGroup`, `sympDiagMatrix_inv_mem_symplecticGroup`,
  `quadHamiltonian0Planar_comp_sympDiagMatrix`, `spatialDiagMatrix`,
  `spatialDiagMatrix_mem_symplecticGroup`, `quadHamiltonian0_comp_spatialDiagMatrix`: explicit real
  `Sp(4, ℝ)` and `Sp(6, ℝ)` symplectic diagonalization to
  `λ_x x̃ p̃_x + (ω_y / 2)(ỹ² + p̃_y²) + (ω_z / 2)(z̃² + p̃_z²)`.

## Source correspondence

- `\label{sec:quadratic}`, `\label{mpsereps}` (`E_HALO_v15_C.tex`,
  lines 412–437): book-keeping parameter `ε` and eccentricity series `1 / (1 + e cos f)`.
- `\label{ham2rq}` (`E_HALO_v15_C.tex`, lines 448–490): zero-order quadratic Hamiltonian
  `H_0^{(q)}`, linear Hamiltonian system `ξ' = J ∇H_0^{(q)} = M ξ`, and similarity `M̃ = C M C⁻¹`.
- `\label{zfr}` (`E_HALO_v15_C.tex`, lines 491–513, 570–572): eigenvalues `η₁, η₂`, frequencies
  `ω_y, ω_z`, hyperbolic rate `λ_x`, detuning `δ = ω_y - ω_z`, and real normal form `H̃_0^{(q)}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_21937

open Matrix Polynomial
open scoped InnerProductSpace Gradient

/-- Explicit `2 × 2` matrix over `R` indexed by `Fin 2` with rows `(a₀₀, a₀₁)` and `(a₁₀, a₁₁)`. -/
def twoByTwo {R : Type*} (a₀₀ a₀₁ a₁₀ a₁₁ : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then a₀₀ else a₀₁) else (if j = 0 then a₁₀ else a₁₁)

theorem twoByTwo_def {R : Type*} (a₀₀ a₀₁ a₁₀ a₁₁ : R) :
    twoByTwo a₀₀ a₀₁ a₁₀ a₁₁ =
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then a₀₀ else a₀₁) else (if j = 0 then a₁₀ else a₁₁) := by rfl

@[simp]
theorem twoByTwo_apply {R : Type*} (a₀₀ a₀₁ a₁₀ a₁₁ : R) (i j : Fin 2) :
    twoByTwo a₀₀ a₀₁ a₁₀ a₁₁ i j =
      if i = 0 then (if j = 0 then a₀₀ else a₀₁) else (if j = 0 then a₁₀ else a₁₁) := by rfl

private theorem twoByTwo_transpose {R : Type*} (a b c d : R) :
    (twoByTwo a b c d)ᵀ = twoByTwo a c b d := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private theorem twoByTwo_mul {R : Type*} [CommRing R] (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : R) :
    twoByTwo a₁ b₁ c₁ d₁ * twoByTwo a₂ b₂ c₂ d₂ =
      twoByTwo (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
        (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem twoByTwo_det {R : Type*} [CommRing R] (a b c d : R) :
    (twoByTwo a b c d).det = a * d - b * c := by
  simp [Matrix.det_fin_two]

private theorem twoByTwo_one {R : Type*} [Zero R] [One R] : twoByTwo (1 : R) 0 0 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-! ### Part 1: Eccentricity geometric series -/

/-- For `|e| < 1` and any true anomaly `f : ℝ`, `0 < 1 + e * Real.cos f`. -/
theorem one_add_mul_cos_pos {e : ℝ} (he : |e| < 1) (f : ℝ) : 0 < 1 + e * Real.cos f := by
  have hbound : |e * Real.cos f| < 1 := by
    rw [abs_mul]
    calc |e| * |Real.cos f| ≤ |e| * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one f) (abs_nonneg e)
      _ = |e| := mul_one _
      _ < 1 := he
  linarith [(abs_lt.mp hbound).1]

/-- For `|e| < 1` and any true anomaly `f : ℝ`, `1 + e * Real.cos f ≠ 0`. -/
theorem one_add_mul_cos_ne_zero {e : ℝ} (he : |e| < 1) (f : ℝ) :
    1 + e * Real.cos f ≠ 0 :=
  (one_add_mul_cos_pos he f).ne'

/-- Convergent geometric series `∑_{n=0}^∞ (-e)^n cos^n f = 1 / (1 + e * cos f)` for `|e| < 1`. -/
theorem hasSum_inv_one_add_mul_cos {e : ℝ} (he : |e| < 1) (f : ℝ) :
    HasSum (fun n : ℕ ↦ (-e) ^ n * Real.cos f ^ n) (1 / (1 + e * Real.cos f)) := by
  have hnorm : |(-e * Real.cos f)| < 1 := by
    rw [abs_mul, abs_neg]
    calc |e| * |Real.cos f| ≤ |e| * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one f) (abs_nonneg e)
      _ = |e| := mul_one _
      _ < 1 := he
  have hfun : (fun n : ℕ ↦ (-e * Real.cos f) ^ n) =
      fun n : ℕ ↦ (-e) ^ n * Real.cos f ^ n := funext fun n ↦ mul_pow (-e) (Real.cos f) n
  have hsum : (1 - (-e * Real.cos f))⁻¹ = 1 / (1 + e * Real.cos f) := by ring
  simpa only [hfun, hsum] using hasSum_geometric_of_abs_lt_one hnorm

/-- Topological sum `(∑' n, (-e)^n cos^n f) = 1 / (1 + e * cos f)` for `|e| < 1`. -/
theorem tsum_inv_one_add_mul_cos {e : ℝ} (he : |e| < 1) (f : ℝ) :
    (∑' n : ℕ, (-e) ^ n * Real.cos f ^ n) = 1 / (1 + e * Real.cos f) :=
  (hasSum_inv_one_add_mul_cos he f).tsum_eq

/-- Book-keeping geometric series `∑_{n=0}^∞ ε^n (-e)^n cos^n f = 1 / (1 + ε * e * cos f)` when
`|ε * e| < 1`. -/
theorem hasSum_bookkeeping_inv_one_add_mul_cos {ε e : ℝ} (hεe : |ε * e| < 1) (f : ℝ) :
    HasSum (fun n : ℕ ↦ ε ^ n * (-e) ^ n * Real.cos f ^ n) (1 / (1 + ε * e * Real.cos f)) := by
  have hfun : (fun n : ℕ ↦ (-(ε * e)) ^ n * Real.cos f ^ n) =
      fun n : ℕ ↦ ε ^ n * (-e) ^ n * Real.cos f ^ n := by
    ext n; rw [show -(ε * e) = ε * (-e) by ring, mul_pow, mul_assoc]
  simpa only [hfun] using hasSum_inv_one_add_mul_cos hεe f

/-- Positive-order tail geometric series `∑_{n=0}^∞ (-e)^(n+1) cos^(n+1) f = 1/(1 + e cos f) - 1`
for `|e| < 1`. -/
theorem hasSum_succ_inv_one_add_mul_cos {e : ℝ} (he : |e| < 1) (f : ℝ) :
    HasSum (fun n : ℕ ↦ (-e) ^ (n + 1) * Real.cos f ^ (n + 1))
      (1 / (1 + e * Real.cos f) - 1) := by
  have h0 := (hasSum_inv_one_add_mul_cos he f).mul_left (-e * Real.cos f)
  have hne := one_add_mul_cos_ne_zero he f
  have hfun : (fun n : ℕ ↦ -e * Real.cos f * ((-e) ^ n * Real.cos f ^ n)) =
      fun n : ℕ ↦ (-e) ^ (n + 1) * Real.cos f ^ (n + 1) := by ext n; ring
  have hval : -e * Real.cos f * (1 / (1 + e * Real.cos f)) = 1 / (1 + e * Real.cos f) - 1 := by
    field_simp [hne]; ring
  simpa only [hfun, hval] using h0

/-! ### Part 2: Zero-order quadratic Hamiltonian -/

/-- Zero-order quadratic Hamiltonian `H_0^{(q)}` in local coordinates `(q, p) ∈ ℝ³ × ℝ³`. -/
noncomputable def quadHamiltonian0 (c₂ : ℝ) (q p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / 2) * ‖p‖ ^ 2 + q 1 * p 0 - q 0 * p 1 - c₂ * q 0 ^ 2 + (1 / 2) * c₂ * q 1 ^ 2 +
    (1 / 2) * c₂ * q 2 ^ 2

theorem quadHamiltonian0_def (c₂ : ℝ) :
    quadHamiltonian0 c₂ = fun q p : EuclideanSpace ℝ (Fin 3) ↦
      (1 / 2) * ‖p‖ ^ 2 + q 1 * p 0 - q 0 * p 1 - c₂ * q 0 ^ 2 + (1 / 2) * c₂ * q 1 ^ 2 +
        (1 / 2) * c₂ * q 2 ^ 2 := by rfl

@[simp]
theorem quadHamiltonian0_apply (c₂ : ℝ) (q p : EuclideanSpace ℝ (Fin 3)) :
    quadHamiltonian0 c₂ q p = (1 / 2) * ‖p‖ ^ 2 + q 1 * p 0 - q 0 * p 1 - c₂ * q 0 ^ 2 +
      (1 / 2) * c₂ * q 1 ^ 2 + (1 / 2) * c₂ * q 2 ^ 2 := by rfl

/-- Planar `(x, y, p_x, p_y)` part of `quadHamiltonian0`. -/
noncomputable def quadHamiltonian0Planar (c₂ : ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2) * ‖z.2‖ ^ 2 + z.1 1 * z.2 0 - z.1 0 * z.2 1 - c₂ * z.1 0 ^ 2 +
    (1 / 2) * c₂ * z.1 1 ^ 2

theorem quadHamiltonian0Planar_def (c₂ : ℝ) :
    quadHamiltonian0Planar c₂ = fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      (1 / 2) * ‖z.2‖ ^ 2 + z.1 1 * z.2 0 - z.1 0 * z.2 1 - c₂ * z.1 0 ^ 2 +
        (1 / 2) * c₂ * z.1 1 ^ 2 := by rfl

@[simp]
theorem quadHamiltonian0Planar_apply (c₂ : ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    quadHamiltonian0Planar c₂ z = (1 / 2) * ‖z.2‖ ^ 2 + z.1 1 * z.2 0 - z.1 0 * z.2 1 -
      c₂ * z.1 0 ^ 2 + (1 / 2) * c₂ * z.1 1 ^ 2 := by rfl

/-- Decomposition of `quadHamiltonian0` into its planar `(x, y, p_x, p_y)` part and decoupled
vertical harmonic oscillator `(1 / 2) * (p_z² + c₂ z²)`. -/
theorem quadHamiltonian0_eq_planar_add_vertical (c₂ : ℝ) (q p : EuclideanSpace ℝ (Fin 3)) :
    quadHamiltonian0 c₂ q p =
      quadHamiltonian0Planar c₂ (WithLp.toLp 2 ![q 0, q 1], WithLp.toLp 2 ![p 0, p 1]) +
        (1 / 2) * (p 2 ^ 2 + c₂ * q 2 ^ 2) := by
  simp only [quadHamiltonian0_apply, quadHamiltonian0Planar_apply, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_three, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Convert a planar phase point `(q, p)` to `(x, y, p_x, p_y) : Fin 2 ⊕ Fin 2 → ℝ`. -/
def phaseToVec (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) : Fin 2 ⊕ Fin 2 → ℝ :=
  Sum.elim z.1.ofLp z.2.ofLp

theorem phaseToVec_def :
    phaseToVec = fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      Sum.elim z.1.ofLp z.2.ofLp := by rfl

@[simp]
theorem phaseToVec_apply (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    phaseToVec z = Sum.elim z.1.ofLp z.2.ofLp := by rfl

/-- Inverse of `phaseToVec`, assembling `Fin 2 ⊕ Fin 2 → ℝ` into `ℝ² × ℝ²`. -/
def vecToPhase (ξ : Fin 2 ⊕ Fin 2 → ℝ) :
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  (WithLp.toLp 2 (ξ ∘ Sum.inl), WithLp.toLp 2 (ξ ∘ Sum.inr))

theorem vecToPhase_def :
    vecToPhase = fun ξ : Fin 2 ⊕ Fin 2 → ℝ ↦
      (WithLp.toLp 2 (ξ ∘ Sum.inl), WithLp.toLp 2 (ξ ∘ Sum.inr)) := by rfl

@[simp]
theorem vecToPhase_apply (ξ : Fin 2 ⊕ Fin 2 → ℝ) :
    vecToPhase ξ = (WithLp.toLp 2 (ξ ∘ Sum.inl), WithLp.toLp 2 (ξ ∘ Sum.inr)) := by rfl

theorem phaseToVec_vecToPhase (ξ : Fin 2 ⊕ Fin 2 → ℝ) : phaseToVec (vecToPhase ξ) = ξ := by
  ext i; rcases i with i | i <;> rfl

theorem vecToPhase_phaseToVec (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    vecToPhase (phaseToVec z) = z := by
  ext i <;> rfl

/-- The `4 × 4` planar linear Hamiltonian matrix `M` associated with `quadHamiltonian0Planar`. -/
def planarQuadMatrix (c₂ : ℝ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  Matrix.fromBlocks (twoByTwo 0 1 (-1) 0) (twoByTwo 1 0 0 1) (twoByTwo (2 * c₂) 0 0 (-c₂))
    (twoByTwo 0 1 (-1) 0)

theorem planarQuadMatrix_def :
    planarQuadMatrix = fun c₂ : ℝ ↦
      Matrix.fromBlocks (twoByTwo 0 1 (-1) 0) (twoByTwo 1 0 0 1) (twoByTwo (2 * c₂) 0 0 (-c₂))
        (twoByTwo 0 1 (-1) 0) := by rfl

@[simp]
theorem planarQuadMatrix_apply (c₂ : ℝ) (i j : Fin 2 ⊕ Fin 2) :
    planarQuadMatrix c₂ i j =
      Matrix.fromBlocks (twoByTwo 0 1 (-1) 0) (twoByTwo 1 0 0 1) (twoByTwo (2 * c₂) 0 0 (-c₂))
        (twoByTwo 0 1 (-1) 0) i j := by rfl

/-- Standard Poisson matrix `[[0, I], [-I, 0]] = -Matrix.J (Fin 2) ℝ` on `(x, y, p_x, p_y)`. -/
def paperJ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := -Matrix.J (Fin 2) ℝ

theorem paperJ_def : paperJ = -Matrix.J (Fin 2) ℝ := by rfl

@[simp]
theorem paperJ_apply (i j : Fin 2 ⊕ Fin 2) : paperJ i j = (-Matrix.J (Fin 2) ℝ) i j := by rfl

/-- Block form `paperJ = [[0, 1], [-1, 0]]`. -/
theorem paperJ_eq_fromBlocks :
    paperJ = Matrix.fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℝ) 1 (-1) 0 := by
  rw [paperJ_def, Matrix.J, Matrix.fromBlocks_neg, neg_zero, neg_neg]

/-- Partial gradients `(∇_q H_0, ∇_p H_0)` of `quadHamiltonian0Planar c₂`. -/
noncomputable def quadPlanarGrad (c₂ : ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  (WithLp.toLp 2 ![-z.2 1 - 2 * c₂ * z.1 0, z.2 0 + c₂ * z.1 1],
    WithLp.toLp 2 ![z.2 0 + z.1 1, z.2 1 - z.1 0])

theorem quadPlanarGrad_def (c₂ : ℝ) :
    quadPlanarGrad c₂ = fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      (WithLp.toLp 2 ![-z.2 1 - 2 * c₂ * z.1 0, z.2 0 + c₂ * z.1 1],
        WithLp.toLp 2 ![z.2 0 + z.1 1, z.2 1 - z.1 0]) := by rfl

@[simp]
theorem quadPlanarGrad_apply (c₂ : ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    quadPlanarGrad c₂ z =
      (WithLp.toLp 2 ![-z.2 1 - 2 * c₂ * z.1 0, z.2 0 + c₂ * z.1 1],
        WithLp.toLp 2 ![z.2 0 + z.1 1, z.2 1 - z.1 0]) := by rfl

/-- Fréchet derivative of `quadHamiltonian0Planar c₂` in terms of `quadPlanarGrad`. -/
theorem hasFDerivAt_quadHamiltonian0Planar (c₂ : ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (quadHamiltonian0Planar c₂)
      ((innerSL ℝ (quadPlanarGrad c₂ z).1).coprod
        (innerSL ℝ (quadPlanarGrad c₂ z).2)) z := by
  let E2 := EuclideanSpace ℝ (Fin 2)
  let π0 : E2 →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0
  let π1 : E2 →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hnorm : HasFDerivAt (fun w : E2 × E2 ↦ (1 / 2 : ℝ) * ‖w.2‖ ^ 2)
      ((innerSL ℝ z.2).comp (ContinuousLinearMap.snd ℝ E2 E2)) z := by
    refine (((ContinuousLinearMap.snd ℝ E2 E2).hasFDerivAt (x := z)).norm_sq.const_smul
      (1 / 2 : ℝ)).congr_of_eventuallyEq (.of_forall fun w ↦ by simp)
      |>.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    rintro ⟨dq, dp⟩
    simp
  have hq0 : HasFDerivAt (fun w : E2 × E2 ↦ w.1 0)
      (π0.comp (ContinuousLinearMap.fst ℝ E2 E2)) z :=
    (π0.comp (ContinuousLinearMap.fst ℝ E2 E2)).hasFDerivAt
  have hq1 : HasFDerivAt (fun w : E2 × E2 ↦ w.1 1)
      (π1.comp (ContinuousLinearMap.fst ℝ E2 E2)) z :=
    (π1.comp (ContinuousLinearMap.fst ℝ E2 E2)).hasFDerivAt
  have hp0 : HasFDerivAt (fun w : E2 × E2 ↦ w.2 0)
      (π0.comp (ContinuousLinearMap.snd ℝ E2 E2)) z :=
    (π0.comp (ContinuousLinearMap.snd ℝ E2 E2)).hasFDerivAt
  have hp1 : HasFDerivAt (fun w : E2 × E2 ↦ w.2 1)
      (π1.comp (ContinuousLinearMap.snd ℝ E2 E2)) z :=
    (π1.comp (ContinuousLinearMap.snd ℝ E2 E2)).hasFDerivAt
  have htot := (((hnorm.add (hq1.mul hp0)).sub (hq0.mul hp1)).sub
    ((hq0.pow 2).const_mul c₂)).add ((hq1.pow 2).const_mul ((1 / 2 : ℝ) * c₂))
  refine htot.congr_of_eventuallyEq (.of_forall fun w ↦ by simp [quadHamiltonian0Planar_apply])
    |>.congr_fderiv ?_
  have hpj (i : Fin 2) (v : E2) : (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) i) v = v i := rfl
  apply ContinuousLinearMap.ext
  rintro ⟨dq, dp⟩
  simp [π0, π1, hpj, PiLp.inner_apply, Fin.sum_univ_two, quadPlanarGrad_apply]
  ring

/-- The Hamiltonian vector field of `quadHamiltonian0Planar c₂` under `TauCeti.stdSymplecticForm`
matches `planarQuadMatrix c₂ *ᵥ ξ`. -/
theorem phaseToVec_hamiltonianVectorField_quadHamiltonian0Planar (c₂ : ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    phaseToVec
        ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).hamiltonianVectorField
          (quadHamiltonian0Planar c₂) z) =
      planarQuadMatrix c₂ *ᵥ phaseToVec z := by
  rw [TauCeti.stdSymplecticForm_hamiltonianVectorField (hasFDerivAt_quadHamiltonian0Planar c₂ z)]
  ext i
  rcases i with i | i <;> fin_cases i <;>
    simp [planarQuadMatrix_apply, phaseToVec_apply, quadPlanarGrad_apply, Matrix.mulVec,
      dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two] <;> ring

/-- Matrix form `paperJ *ᵥ ∇H_0^{(q)} = M *ᵥ ξ` of the planar linear Hamiltonian equations. -/
theorem paperJ_mulVec_quadPlanarGrad (c₂ : ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    paperJ *ᵥ phaseToVec (quadPlanarGrad c₂ z) = planarQuadMatrix c₂ *ᵥ phaseToVec z := by
  ext i
  rcases i with i | i <;> fin_cases i <;>
    simp [paperJ_eq_fromBlocks, planarQuadMatrix_apply, phaseToVec_apply, quadPlanarGrad_apply,
      Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two] <;> ring

/-- Infinitesimal symplectic symmetry of `planarQuadMatrix c₂` in `sp(4, ℝ)`:
`(J * M)ᵀ = J * M`. -/
theorem transpose_J_mul_planarQuadMatrix (c₂ : ℝ) :
    (Matrix.J (Fin 2) ℝ * planarQuadMatrix c₂)ᵀ = Matrix.J (Fin 2) ℝ * planarQuadMatrix c₂ := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.J, planarQuadMatrix_apply, Matrix.mul_apply, Fintype.sum_sum_type,
      Fin.sum_univ_two]

/-- Equivalent symmetry using `paperJ`: `(paperJ * M)ᵀ = paperJ * M`. -/
theorem transpose_paperJ_mul_planarQuadMatrix (c₂ : ℝ) :
    (paperJ * planarQuadMatrix c₂)ᵀ = paperJ * planarQuadMatrix c₂ := by
  rw [paperJ_def, Matrix.neg_mul, Matrix.transpose_neg, transpose_J_mul_planarQuadMatrix]

/-- Quadratic form representation `H_0^{(q)}(q, p) = (1 / 2) ξᵀ (J * M) ξ`. -/
theorem quadHamiltonian0Planar_eq_quadraticForm (c₂ : ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    quadHamiltonian0Planar c₂ z =
      (1 / 2 : ℝ) *
        (phaseToVec z ⬝ᵥ ((Matrix.J (Fin 2) ℝ * planarQuadMatrix c₂) *ᵥ phaseToVec z)) := by
  rw [planarQuadMatrix_def]; dsimp only
  simp [quadHamiltonian0Planar_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
    Matrix.J, Matrix.fromBlocks_multiply, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
    phaseToVec_apply]
  ring

/-! ### Part 3: Eigenvalues, saddle × center × center spectrum, and detuning -/

/-- Smaller root `η₁ = (c₂ - 2 - √(9 c₂² - 8 c₂)) / 2` of the planar biquadratic equation. -/
noncomputable def eta₁ (c₂ : ℝ) : ℝ := (c₂ - 2 - Real.sqrt (9 * c₂ ^ 2 - 8 * c₂)) / 2

/-- Unapplied unfolding of `eta₁`. -/
theorem eta₁_def : eta₁ = fun c₂ : ℝ ↦ (c₂ - 2 - Real.sqrt (9 * c₂ ^ 2 - 8 * c₂)) / 2 := by
  rfl

@[simp]
theorem eta₁_apply (c₂ : ℝ) : eta₁ c₂ = (c₂ - 2 - Real.sqrt (9 * c₂ ^ 2 - 8 * c₂)) / 2 := by rfl

/-- Larger root `η₂ = (c₂ - 2 + √(9 c₂² - 8 c₂)) / 2` of the planar biquadratic equation. -/
noncomputable def eta₂ (c₂ : ℝ) : ℝ := (c₂ - 2 + Real.sqrt (9 * c₂ ^ 2 - 8 * c₂)) / 2

/-- Unapplied unfolding of `eta₂`. -/
theorem eta₂_def : eta₂ = fun c₂ : ℝ ↦ (c₂ - 2 + Real.sqrt (9 * c₂ ^ 2 - 8 * c₂)) / 2 := by
  rfl

@[simp]
theorem eta₂_apply (c₂ : ℝ) : eta₂ c₂ = (c₂ - 2 + Real.sqrt (9 * c₂ ^ 2 - 8 * c₂)) / 2 := by rfl

/-- Hyperbolic characteristic exponent `λ_x = √η₂`. -/
noncomputable def lambdaX (c₂ : ℝ) : ℝ := Real.sqrt (eta₂ c₂)

theorem lambdaX_def : lambdaX = fun c₂ : ℝ ↦ Real.sqrt (eta₂ c₂) := by rfl

@[simp]
theorem lambdaX_apply (c₂ : ℝ) : lambdaX c₂ = Real.sqrt (eta₂ c₂) := by rfl

/-- Planar elliptic frequency `ω_y = √(-η₁)`. -/
noncomputable def omegaY (c₂ : ℝ) : ℝ := Real.sqrt (-eta₁ c₂)

theorem omegaY_def : omegaY = fun c₂ : ℝ ↦ Real.sqrt (-eta₁ c₂) := by rfl

@[simp]
theorem omegaY_apply (c₂ : ℝ) : omegaY c₂ = Real.sqrt (-eta₁ c₂) := by rfl

/-- Vertical elliptic frequency `ω_z = √c₂`. -/
noncomputable def omegaZ (c₂ : ℝ) : ℝ := Real.sqrt c₂

theorem omegaZ_def : omegaZ = fun c₂ : ℝ ↦ Real.sqrt c₂ := by rfl

@[simp]
theorem omegaZ_apply (c₂ : ℝ) : omegaZ c₂ = Real.sqrt c₂ := by rfl

/-- Linear frequency detuning `δ = ω_y - ω_z`. -/
noncomputable def detuning (c₂ : ℝ) : ℝ := omegaY c₂ - omegaZ c₂

theorem detuning_def : detuning = fun c₂ : ℝ ↦ omegaY c₂ - omegaZ c₂ := by rfl

@[simp]
theorem detuning_apply (c₂ : ℝ) : detuning c₂ = omegaY c₂ - omegaZ c₂ := by rfl

private theorem disc_pos_of_one_lt {c₂ : ℝ} (hc₂ : 1 < c₂) : 0 < 9 * c₂ ^ 2 - 8 * c₂ := by
  nlinarith

private theorem sq_sub_two_lt_disc_of_one_lt {c₂ : ℝ} (hc₂ : 1 < c₂) :
    (c₂ - 2) ^ 2 < 9 * c₂ ^ 2 - 8 * c₂ := by
  nlinarith

/-- Vieta sum `η₁ + η₂ = c₂ - 2` of the biquadratic roots. -/
theorem eta₁_add_eta₂ (c₂ : ℝ) : eta₁ c₂ + eta₂ c₂ = c₂ - 2 := by
  simp only [eta₁_apply, eta₂_apply]; ring

/-- Vieta product `η₁ * η₂ = (1 - c₂) * (1 + 2 c₂)` of the biquadratic roots for `1 < c₂`. -/
theorem eta₁_mul_eta₂_of_one_lt {c₂ : ℝ} (hc₂ : 1 < c₂) :
    eta₁ c₂ * eta₂ c₂ = (1 - c₂) * (1 + 2 * c₂) := by
  have hsq := Real.sq_sqrt (disc_pos_of_one_lt hc₂).le
  simp only [eta₁_apply, eta₂_apply]
  linear_combination -hsq / 4

/-- For `1 < c₂`, `η₁ c₂ < 0` (planar elliptic center mode). -/
theorem eta₁_lt_zero_of_one_lt {c₂ : ℝ} (hc₂ : 1 < c₂) : eta₁ c₂ < 0 := by
  have hlt := Real.lt_sqrt_of_sq_lt (sq_sub_two_lt_disc_of_one_lt hc₂)
  simp only [eta₁_apply]; linarith

/-- For `1 < c₂`, `0 < η₂ c₂` (planar hyperbolic saddle mode). -/
theorem eta₂_pos_of_one_lt {c₂ : ℝ} (hc₂ : 1 < c₂) : 0 < eta₂ c₂ := by
  have hlt := Real.lt_sqrt_of_sq_lt (by nlinarith : (2 - c₂) ^ 2 < 9 * c₂ ^ 2 - 8 * c₂)
  simp only [eta₂_apply]; linarith

/-- Positivity `0 < λ_x` for `1 < c₂`. -/
theorem lambdaX_pos_of_one_lt {c₂ : ℝ} (hc₂ : 1 < c₂) : 0 < lambdaX c₂ :=
  Real.sqrt_pos.mpr (eta₂_pos_of_one_lt hc₂)

/-- Positivity `0 < ω_y` for `1 < c₂`. -/
theorem omegaY_pos_of_one_lt {c₂ : ℝ} (hc₂ : 1 < c₂) : 0 < omegaY c₂ :=
  Real.sqrt_pos.mpr (neg_pos.mpr (eta₁_lt_zero_of_one_lt hc₂))

/-- Positivity `0 < ω_z` for `1 < c₂`. -/
theorem omegaZ_pos_of_one_lt {c₂ : ℝ} (hc₂ : 1 < c₂) : 0 < omegaZ c₂ :=
  Real.sqrt_pos.mpr (zero_lt_one.trans hc₂)

/-- Square identity `λ_x² = η₂` for `1 < c₂`. -/
theorem lambdaX_sq_of_one_lt {c₂ : ℝ} (hc₂ : 1 < c₂) : lambdaX c₂ ^ 2 = eta₂ c₂ :=
  Real.sq_sqrt (eta₂_pos_of_one_lt hc₂).le

/-- Square identity `ω_y² = -η₁` for `1 < c₂`. -/
theorem omegaY_sq_of_one_lt {c₂ : ℝ} (hc₂ : 1 < c₂) : omegaY c₂ ^ 2 = -eta₁ c₂ :=
  Real.sq_sqrt (neg_pos.mpr (eta₁_lt_zero_of_one_lt hc₂)).le

/-- Square identity `ω_z² = c₂` for `1 < c₂`. -/
theorem omegaZ_sq_of_one_lt {c₂ : ℝ} (hc₂ : 1 < c₂) : omegaZ c₂ ^ 2 = c₂ :=
  Real.sq_sqrt (zero_lt_one.trans hc₂).le

/-- Strict inequality `c₂ < -η₁ c₂` for `1 < c₂`. -/
theorem c₂_lt_neg_eta₁_of_one_lt {c₂ : ℝ} (hc₂ : 1 < c₂) : c₂ < -eta₁ c₂ := by
  have hlt := Real.lt_sqrt_of_sq_lt (by nlinarith : (3 * c₂ - 2) ^ 2 < 9 * c₂ ^ 2 - 8 * c₂)
  simp only [eta₁_apply]; linarith

/-- Frequency ordering `ω_z < ω_y` for `1 < c₂`. -/
theorem omegaZ_lt_omegaY_of_one_lt {c₂ : ℝ} (hc₂ : 1 < c₂) : omegaZ c₂ < omegaY c₂ :=
  Real.sqrt_lt_sqrt (zero_lt_one.trans hc₂).le (c₂_lt_neg_eta₁_of_one_lt hc₂)

/-- Strict positivity `0 < δ` of `ω_y - ω_z` for `1 < c₂`. -/
theorem detuning_pos_of_one_lt {c₂ : ℝ} (hc₂ : 1 < c₂) : 0 < detuning c₂ :=
  sub_pos.mpr (omegaZ_lt_omegaY_of_one_lt hc₂)

/-- Expanded biquadratic characteristic polynomial
`charpoly (planarQuadMatrix c₂) = X⁴ + (2 - c₂) X² + (1 - c₂)(1 + 2 c₂)`. -/
theorem charpoly_planarQuadMatrix_expanded (c₂ : ℝ) :
    (planarQuadMatrix c₂).charpoly =
      X ^ 4 + C (2 - c₂) * X ^ 2 + C ((1 - c₂) * (1 + 2 * c₂)) := by
  let K : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ[X] := -Matrix.J (Fin 2) ℝ[X]
  have hK_det : K.det = 1 := by
    simp only [K, Matrix.det_neg, Fintype.card_sum, Fintype.card_fin, Matrix.det_J]; norm_num
  have hchar_mul :
      (planarQuadMatrix c₂).charmatrix * K =
        Matrix.fromBlocks 1 (twoByTwo X (-1) 1 X) (-(twoByTwo X (-1) 1 X))
          (-(twoByTwo (C (2 * c₂)) 0 0 (C (-c₂)))) := by
    have hA : (twoByTwo (0 : ℝ) 1 (-1) 0).charmatrix = twoByTwo X (-1) 1 X := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne]
    have hB : -((twoByTwo (1 : ℝ) 0 0 1).map C) = -1 := by
      rw [twoByTwo_one, Matrix.map_one C (map_zero C) (map_one C)]
    have hC : -((twoByTwo (2 * c₂) 0 0 (-c₂)).map C) =
        -(twoByTwo (C (2 * c₂)) 0 0 (C (-c₂))) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [planarQuadMatrix_def]; dsimp only
    rw [Matrix.charmatrix_fromBlocks, hA, hB, hC]
    simp only [K, Matrix.J, Matrix.fromBlocks_neg, neg_zero, neg_neg, Matrix.fromBlocks_multiply,
      Matrix.mul_zero, zero_add, add_zero, Matrix.mul_neg, Matrix.mul_one]
  have hdet : (planarQuadMatrix c₂).charpoly =
      (twoByTwo X (-1) 1 X * twoByTwo X (-1) 1 X - twoByTwo (C (2 * c₂)) 0 0 (C (-c₂))).det := by
    calc (planarQuadMatrix c₂).charpoly = (planarQuadMatrix c₂).charpoly * K.det := by
          rw [hK_det, mul_one]
      _ = ((planarQuadMatrix c₂).charmatrix * K).det := by rw [Matrix.charpoly, Matrix.det_mul]
      _ = (-(twoByTwo (C (2 * c₂)) 0 0 (C (-c₂))) -
            (-(twoByTwo X (-1) 1 X)) * twoByTwo X (-1) 1 X).det := by
          rw [hchar_mul, Matrix.det_fromBlocks_one₁₁]
      _ = _ := by congr 1; rw [Matrix.neg_mul, sub_neg_eq_add, add_comm, sub_eq_add_neg]
  rw [hdet, twoByTwo_mul]
  have hsub :
      twoByTwo (X * X + -1 * 1) (X * -1 + -1 * X) (1 * X + X * 1) (1 * -1 + X * X) -
          twoByTwo (C (2 * c₂)) 0 0 (C (-c₂)) =
        twoByTwo (X ^ 2 - 1 - C (2 * c₂)) (-2 * X) (2 * X) (X ^ 2 - 1 + C c₂) := by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp <;> ring
  rw [hsub, twoByTwo_det]
  simp only [map_sub, map_add, map_mul, map_one, map_ofNat]; ring

/-- Factorization `charpoly (planarQuadMatrix c₂) = (X² - η₁)(X² - η₂)` for `1 < c₂`. -/
theorem charpoly_planarQuadMatrix {c₂ : ℝ} (hc₂ : 1 < c₂) :
    (planarQuadMatrix c₂).charpoly =
      (X ^ 2 - C (eta₁ c₂)) * (X ^ 2 - C (eta₂ c₂)) := by
  rw [charpoly_planarQuadMatrix_expanded]
  have hsum : C (2 - c₂) = -(C (eta₁ c₂) + C (eta₂ c₂)) := by
    rw [← map_add, eta₁_add_eta₂, ← map_neg]; ring_nf
  have hprod : C ((1 - c₂) * (1 + 2 * c₂)) = C (eta₁ c₂) * C (eta₂ c₂) := by
    rw [← map_mul, eta₁_mul_eta₂_of_one_lt hc₂]
  rw [hsum, hprod]; ring

/-! ### Part 4: Explicit 4 × 4 and 6 × 6 symplectic diagonalization -/

/-- Diagonalized `4 × 4` planar Hamiltonian matrix `M̃`. -/
def planarDiagMatrix (lamx omegay : ℝ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  Matrix.fromBlocks (twoByTwo lamx 0 0 0) (twoByTwo 0 0 0 omegay) (twoByTwo 0 0 0 (-omegay))
    (twoByTwo (-lamx) 0 0 0)

theorem planarDiagMatrix_def :
    planarDiagMatrix = fun lamx omegay : ℝ ↦
      Matrix.fromBlocks (twoByTwo lamx 0 0 0) (twoByTwo 0 0 0 omegay) (twoByTwo 0 0 0 (-omegay))
        (twoByTwo (-lamx) 0 0 0) := by rfl

@[simp]
theorem planarDiagMatrix_apply (lamx omegay : ℝ) (i j : Fin 2 ⊕ Fin 2) :
    planarDiagMatrix lamx omegay i j =
      Matrix.fromBlocks (twoByTwo lamx 0 0 0) (twoByTwo 0 0 0 omegay) (twoByTwo 0 0 0 (-omegay))
        (twoByTwo (-lamx) 0 0 0) i j := by rfl

/-- Hyperbolic eigenvector ratio `σ = (η₂ - 2 c₂ - 1) / (2 λ_x)`. -/
noncomputable def sympSigma (c₂ : ℝ) : ℝ := (eta₂ c₂ - 2 * c₂ - 1) / (2 * lambdaX c₂)

theorem sympSigma_def :
    sympSigma = fun c₂ : ℝ ↦ (eta₂ c₂ - 2 * c₂ - 1) / (2 * lambdaX c₂) := by rfl

@[simp]
theorem sympSigma_apply (c₂ : ℝ) :
    sympSigma c₂ = (eta₂ c₂ - 2 * c₂ - 1) / (2 * lambdaX c₂) := by rfl

/-- Elliptic eigenvector ratio `κ = (ω_y² + 2 c₂ + 1) / (2 ω_y)`. -/
noncomputable def sympKappa (c₂ : ℝ) : ℝ := (omegaY c₂ ^ 2 + 2 * c₂ + 1) / (2 * omegaY c₂)

theorem sympKappa_def :
    sympKappa = fun c₂ : ℝ ↦ (omegaY c₂ ^ 2 + 2 * c₂ + 1) / (2 * omegaY c₂) := by rfl

@[simp]
theorem sympKappa_apply (c₂ : ℝ) :
    sympKappa c₂ = (omegaY c₂ ^ 2 + 2 * c₂ + 1) / (2 * omegaY c₂) := by rfl

/-- Symplectic normalization factor `s₁` for the hyperbolic mode pair. -/
noncomputable def sympScale₁ (c₂ : ℝ) : ℝ :=
  Real.sqrt
    (Real.sqrt (9 * c₂ ^ 2 - 8 * c₂) * (3 * c₂ + 4 - Real.sqrt (9 * c₂ ^ 2 - 8 * c₂)) /
      (4 * lambdaX c₂))

theorem sympScale₁_def :
    sympScale₁ = fun c₂ : ℝ ↦
      Real.sqrt
        (Real.sqrt (9 * c₂ ^ 2 - 8 * c₂) * (3 * c₂ + 4 - Real.sqrt (9 * c₂ ^ 2 - 8 * c₂)) /
          (4 * lambdaX c₂)) := by rfl

@[simp]
theorem sympScale₁_apply (c₂ : ℝ) :
    sympScale₁ c₂ =
      Real.sqrt
        (Real.sqrt (9 * c₂ ^ 2 - 8 * c₂) * (3 * c₂ + 4 - Real.sqrt (9 * c₂ ^ 2 - 8 * c₂)) /
          (4 * lambdaX c₂)) := by rfl

/-- Symplectic normalization factor `s₂` for the planar elliptic mode pair. -/
noncomputable def sympScale₂ (c₂ : ℝ) : ℝ :=
  Real.sqrt
    (Real.sqrt (9 * c₂ ^ 2 - 8 * c₂) * (Real.sqrt (9 * c₂ ^ 2 - 8 * c₂) + 3 * c₂ + 4) /
      (8 * omegaY c₂))

theorem sympScale₂_def :
    sympScale₂ = fun c₂ : ℝ ↦
      Real.sqrt
        (Real.sqrt (9 * c₂ ^ 2 - 8 * c₂) * (Real.sqrt (9 * c₂ ^ 2 - 8 * c₂) + 3 * c₂ + 4) /
          (8 * omegaY c₂)) := by rfl

@[simp]
theorem sympScale₂_apply (c₂ : ℝ) :
    sympScale₂ c₂ =
      Real.sqrt
        (Real.sqrt (9 * c₂ ^ 2 - 8 * c₂) * (Real.sqrt (9 * c₂ ^ 2 - 8 * c₂) + 3 * c₂ + 4) /
          (8 * omegaY c₂)) := by rfl

/-- Explicit `4 × 4` symplectic diagonalizing matrix `S` (`ξ = S ξ̃`, `C = S⁻¹`). -/
noncomputable def sympDiagMatrix (c₂ : ℝ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  let s₁ := sympScale₁ c₂; let s₂ := sympScale₂ c₂
  let sig := sympSigma c₂; let kap := sympKappa c₂
  let lam := lambdaX c₂; let om := omegaY c₂
  Matrix.fromBlocks
    (twoByTwo (1 / s₁) (1 / s₂) (sig / s₁) 0)
    (twoByTwo (-1 / s₁) 0 (sig / s₁) (kap / s₂))
    (twoByTwo ((lam - sig) / s₁) 0 ((1 + lam * sig) / s₁) ((1 - om * kap) / s₂))
    (twoByTwo ((lam - sig) / s₁) ((om - kap) / s₂) (-(1 + lam * sig) / s₁) 0)

theorem sympDiagMatrix_def :
    sympDiagMatrix = fun c₂ : ℝ ↦
      let s₁ := sympScale₁ c₂; let s₂ := sympScale₂ c₂
      let sig := sympSigma c₂; let kap := sympKappa c₂
      let lam := lambdaX c₂; let om := omegaY c₂
      Matrix.fromBlocks
        (twoByTwo (1 / s₁) (1 / s₂) (sig / s₁) 0)
        (twoByTwo (-1 / s₁) 0 (sig / s₁) (kap / s₂))
        (twoByTwo ((lam - sig) / s₁) 0 ((1 + lam * sig) / s₁) ((1 - om * kap) / s₂))
        (twoByTwo ((lam - sig) / s₁) ((om - kap) / s₂) (-(1 + lam * sig) / s₁) 0) := by rfl

@[simp]
theorem sympDiagMatrix_apply (c₂ : ℝ) (i j : Fin 2 ⊕ Fin 2) :
    sympDiagMatrix c₂ i j =
      (let s₁ := sympScale₁ c₂; let s₂ := sympScale₂ c₂
      let sig := sympSigma c₂; let kap := sympKappa c₂
      let lam := lambdaX c₂; let om := omegaY c₂
      Matrix.fromBlocks
        (twoByTwo (1 / s₁) (1 / s₂) (sig / s₁) 0)
        (twoByTwo (-1 / s₁) 0 (sig / s₁) (kap / s₂))
        (twoByTwo ((lam - sig) / s₁) 0 ((1 + lam * sig) / s₁) ((1 - om * kap) / s₂))
        (twoByTwo ((lam - sig) / s₁) ((om - kap) / s₂) (-(1 + lam * sig) / s₁) 0)) i j := by rfl

private theorem lambdaX_pow_four {c₂ : ℝ} (hc₂ : 1 < c₂) :
    lambdaX c₂ ^ 4 = (c₂ - 2) * lambdaX c₂ ^ 2 - (1 - c₂) * (1 + 2 * c₂) := by
  have hs := Real.sq_sqrt (disc_pos_of_one_lt hc₂).le
  rw [show lambdaX c₂ ^ 4 = (lambdaX c₂ ^ 2) ^ 2 by ring, lambdaX_sq_of_one_lt hc₂]
  simp only [eta₂_apply]; linear_combination hs / 4

private theorem omegaY_pow_four {c₂ : ℝ} (hc₂ : 1 < c₂) :
    omegaY c₂ ^ 4 = -(c₂ - 2) * omegaY c₂ ^ 2 - (1 - c₂) * (1 + 2 * c₂) := by
  have hs := Real.sq_sqrt (disc_pos_of_one_lt hc₂).le
  rw [show omegaY c₂ ^ 4 = (omegaY c₂ ^ 2) ^ 2 by ring, omegaY_sq_of_one_lt hc₂]
  simp only [eta₁_apply]; linear_combination hs / 4

private theorem sympScale₁_radicand_pos {c₂ : ℝ} (hc₂ : 1 < c₂) :
    0 < Real.sqrt (9 * c₂ ^ 2 - 8 * c₂) * (3 * c₂ + 4 - Real.sqrt (9 * c₂ ^ 2 - 8 * c₂)) /
      (4 * lambdaX c₂) := by
  have hs_pos := Real.sqrt_pos.mpr (disc_pos_of_one_lt hc₂)
  have hs_lt := (Real.sqrt_lt' (by linarith)).mpr
    (by nlinarith : 9 * c₂ ^ 2 - 8 * c₂ < (3 * c₂ + 4) ^ 2)
  have hlam := lambdaX_pos_of_one_lt hc₂
  positivity

private theorem sympScale₂_radicand_pos {c₂ : ℝ} (hc₂ : 1 < c₂) :
    0 < Real.sqrt (9 * c₂ ^ 2 - 8 * c₂) * (Real.sqrt (9 * c₂ ^ 2 - 8 * c₂) + 3 * c₂ + 4) /
      (8 * omegaY c₂) := by
  have hs_pos := Real.sqrt_pos.mpr (disc_pos_of_one_lt hc₂)
  have hom := omegaY_pos_of_one_lt hc₂
  positivity

/-- Strict positivity `0 < s₁` of the hyperbolic normalization scale for `1 < c₂`. -/
theorem sympScale₁_pos_of_one_lt {c₂ : ℝ} (hc₂ : 1 < c₂) : 0 < sympScale₁ c₂ :=
  Real.sqrt_pos.mpr (sympScale₁_radicand_pos hc₂)

/-- Strict positivity `0 < s₂` of the elliptic normalization scale for `1 < c₂`. -/
theorem sympScale₂_pos_of_one_lt {c₂ : ℝ} (hc₂ : 1 < c₂) : 0 < sympScale₂ c₂ :=
  Real.sqrt_pos.mpr (sympScale₂_radicand_pos hc₂)

private theorem sympScale₁_sq {c₂ : ℝ} (hc₂ : 1 < c₂) :
    sympScale₁ c₂ ^ 2 =
      Real.sqrt (9 * c₂ ^ 2 - 8 * c₂) * (3 * c₂ + 4 - Real.sqrt (9 * c₂ ^ 2 - 8 * c₂)) /
        (4 * lambdaX c₂) :=
  Real.sq_sqrt (sympScale₁_radicand_pos hc₂).le

private theorem sympScale₂_sq {c₂ : ℝ} (hc₂ : 1 < c₂) :
    sympScale₂ c₂ ^ 2 =
      Real.sqrt (9 * c₂ ^ 2 - 8 * c₂) * (Real.sqrt (9 * c₂ ^ 2 - 8 * c₂) + 3 * c₂ + 4) /
        (8 * omegaY c₂) :=
  Real.sq_sqrt (sympScale₂_radicand_pos hc₂).le

/-- Matrix intertwining `M * S = S * M̃` for `1 < c₂`. -/
theorem planarQuadMatrix_mul_sympDiagMatrix {c₂ : ℝ} (hc₂ : 1 < c₂) :
    planarQuadMatrix c₂ * sympDiagMatrix c₂ =
      sympDiagMatrix c₂ * planarDiagMatrix (lambdaX c₂) (omegaY c₂) := by
  have hlam_ne := (lambdaX_pos_of_one_lt hc₂).ne'
  have hom_ne := (omegaY_pos_of_one_lt hc₂).ne'
  have hs1 := (sympScale₁_pos_of_one_lt hc₂).ne'
  have hs2 := (sympScale₂_pos_of_one_lt hc₂).ne'
  have heta2 : eta₂ c₂ = lambdaX c₂ ^ 2 := (lambdaX_sq_of_one_lt hc₂).symm
  have hlam4 := lambdaX_pow_four hc₂
  have hom4 := omegaY_pow_four hc₂
  rw [planarQuadMatrix_def, sympDiagMatrix_def, planarDiagMatrix_def]; dsimp only
  simp only [Matrix.fromBlocks_multiply, twoByTwo_mul, Matrix.fromBlocks_inj, sympSigma_apply,
    sympKappa_apply, heta2]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp only [Matrix.add_apply, twoByTwo_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add]
  all_goals
    first
    | (field_simp [hs1, hs2, hlam_ne, hom_ne]; linear_combination)
    | (field_simp [hs1, hlam_ne]; linear_combination -hlam4)
    | (field_simp [hs2, hom_ne]; linear_combination hom4)

/-- The explicit diagonalizing matrix `sympDiagMatrix c₂` belongs to `Sp(4, ℝ)` for `1 < c₂`. -/
theorem sympDiagMatrix_mem_symplecticGroup {c₂ : ℝ} (hc₂ : 1 < c₂) :
    sympDiagMatrix c₂ ∈ Matrix.symplecticGroup (Fin 2) ℝ := by
  have hlam_ne := (lambdaX_pos_of_one_lt hc₂).ne'
  have hom_ne := (omegaY_pos_of_one_lt hc₂).ne'
  have hs1_ne := (sympScale₁_pos_of_one_lt hc₂).ne'
  have hs2_ne := (sympScale₂_pos_of_one_lt hc₂).ne'
  have hs1_raw := sympScale₁_sq hc₂
  have hs2_raw := sympScale₂_sq hc₂
  have heta2_raw := eta₂_apply c₂
  have hlam2_raw := (lambdaX_sq_of_one_lt hc₂).trans heta2_raw
  have hom2_raw : omegaY c₂ ^ 2 = (2 - c₂ + Real.sqrt (9 * c₂ ^ 2 - 8 * c₂)) / 2 := by
    rw [omegaY_sq_of_one_lt hc₂, eta₁_apply]; ring
  have hd_raw := Real.sq_sqrt (disc_pos_of_one_lt hc₂).le
  rw [sympDiagMatrix_def]; dsimp only
  rw [SymplecticGroup.fromBlocks_mem_iff, ← twoByTwo_one]
  simp only [twoByTwo_transpose, twoByTwo_mul, sympSigma_apply, sympKappa_apply, heta2_raw]
  set d := Real.sqrt (9 * c₂ ^ 2 - 8 * c₂)
  have hd : d ^ 2 = 9 * c₂ ^ 2 - 8 * c₂ := hd_raw
  have hs1 : sympScale₁ c₂ ^ 2 = d * (3 * c₂ + 4 - d) / (4 * lambdaX c₂) := hs1_raw
  have hs2 : sympScale₂ c₂ ^ 2 = d * (d + 3 * c₂ + 4) / (8 * omegaY c₂) := hs2_raw
  have hlam2 : lambdaX c₂ ^ 2 = (c₂ - 2 + d) / 2 := hlam2_raw
  have hom2 : omegaY c₂ ^ 2 = (2 - c₂ + d) / 2 := hom2_raw
  refine ⟨?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp only [twoByTwo_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceEq, ite_true,
        ite_false, zero_mul, mul_zero, add_zero, zero_add]
    · ring
    · field_simp [hs1_ne, hs2_ne, hlam_ne, hom_ne]; rw [hlam2, hom2]; linear_combination -hd / 2
    · field_simp [hs1_ne, hs2_ne, hlam_ne, hom_ne]; rw [hlam2, hom2]; linear_combination hd / 2
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp only [twoByTwo_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceEq, ite_true,
        ite_false, zero_mul, mul_zero, add_zero, zero_add]
    · ring
    · field_simp [hs1_ne, hs2_ne, hom_ne]; rw [hom2]; linear_combination hd / 2
    · field_simp [hs1_ne, hs2_ne, hom_ne]; rw [hom2]; linear_combination -hd / 2
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Matrix.sub_apply, twoByTwo_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue,
        Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add]
    · rw [sub_eq_iff_eq_add]; field_simp [hs1_ne, hlam_ne]; rw [hs1]; field_simp [hlam_ne]
      rw [hlam2]; linear_combination 8 * hd
    · field_simp [hs1_ne, hs2_ne, hom_ne]; rw [hom2]; linear_combination -hd / 2
    · field_simp [hs1_ne, hs2_ne, hlam_ne, hom_ne]; rw [hlam2, hom2]; linear_combination hd / 2
    · rw [sub_eq_iff_eq_add]; field_simp [hs2_ne, hom_ne]; rw [hs2]; field_simp [hom_ne]
      rw [hom2]; linear_combination -2 * hd

/-- The inverse coordinate-change matrix `C = (sympDiagMatrix c₂)⁻¹` belongs to `Sp(4, ℝ)` for
`1 < c₂`. -/
theorem sympDiagMatrix_inv_mem_symplecticGroup {c₂ : ℝ} (hc₂ : 1 < c₂) :
    (sympDiagMatrix c₂)⁻¹ ∈ Matrix.symplecticGroup (Fin 2) ℝ := by
  let g : Matrix.symplecticGroup (Fin 2) ℝ :=
    ⟨sympDiagMatrix c₂, sympDiagMatrix_mem_symplecticGroup hc₂⟩
  rw [← SymplecticGroup.coe_inv' g]
  exact g⁻¹.2

/-- Exact similarity `S⁻¹ * M * S = planarDiagMatrix λ_x ω_y` for `1 < c₂`. -/
theorem sympDiagMatrix_inv_mul_planarQuadMatrix_mul_sympDiagMatrix {c₂ : ℝ} (hc₂ : 1 < c₂) :
    (sympDiagMatrix c₂)⁻¹ * planarQuadMatrix c₂ * sympDiagMatrix c₂ =
      planarDiagMatrix (lambdaX c₂) (omegaY c₂) := by
  have hu := SymplecticGroup.symplectic_det (sympDiagMatrix_mem_symplecticGroup hc₂)
  rw [Matrix.mul_assoc, planarQuadMatrix_mul_sympDiagMatrix hc₂, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]

/-- Diagonalization of `quadHamiltonian0Planar c₂` in real normal-form coordinates
`(qtilde, ptilde)` for `1 < c₂`. -/
theorem quadHamiltonian0Planar_comp_sympDiagMatrix {c₂ : ℝ} (hc₂ : 1 < c₂)
    (qtilde ptilde : EuclideanSpace ℝ (Fin 2)) :
    quadHamiltonian0Planar c₂ (vecToPhase (sympDiagMatrix c₂ *ᵥ phaseToVec (qtilde, ptilde))) =
      lambdaX c₂ * qtilde 0 * ptilde 0 + (omegaY c₂ / 2) * (qtilde 1 ^ 2 + ptilde 1 ^ 2) := by
  have hS := SymplecticGroup.mem_iff'.mp (sympDiagMatrix_mem_symplecticGroup hc₂)
  have hM := planarQuadMatrix_mul_sympDiagMatrix hc₂
  set xitilde := phaseToVec (qtilde, ptilde)
  have hquad :
      quadHamiltonian0Planar c₂ (vecToPhase (sympDiagMatrix c₂ *ᵥ xitilde)) =
        (1 / 2 : ℝ) *
          (xitilde ⬝ᵥ (((sympDiagMatrix c₂)ᵀ * Matrix.J (Fin 2) ℝ * sympDiagMatrix c₂ *
            planarDiagMatrix (lambdaX c₂) (omegaY c₂)) *ᵥ xitilde)) := by
    rw [quadHamiltonian0Planar_eq_quadraticForm, phaseToVec_vecToPhase]
    congr 1
    calc (sympDiagMatrix c₂ *ᵥ xitilde) ⬝ᵥ
            ((Matrix.J (Fin 2) ℝ * planarQuadMatrix c₂) *ᵥ (sympDiagMatrix c₂ *ᵥ xitilde))
        = (sympDiagMatrix c₂ *ᵥ xitilde) ⬝ᵥ
            ((Matrix.J (Fin 2) ℝ * (planarQuadMatrix c₂ * sympDiagMatrix c₂)) *ᵥ xitilde) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = (sympDiagMatrix c₂ *ᵥ xitilde) ⬝ᵥ
            ((Matrix.J (Fin 2) ℝ * sympDiagMatrix c₂ *
              planarDiagMatrix (lambdaX c₂) (omegaY c₂)) *ᵥ xitilde) := by
          rw [hM, ← Matrix.mul_assoc]
      _ = xitilde ⬝ᵥ (((sympDiagMatrix c₂)ᵀ * Matrix.J (Fin 2) ℝ * sympDiagMatrix c₂ *
            planarDiagMatrix (lambdaX c₂) (omegaY c₂)) *ᵥ xitilde) := by
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.dotProduct_mulVec]
          simp only [Matrix.mul_assoc]
  rw [hquad, hS, planarDiagMatrix_def]; dsimp only
  simp [Matrix.J, Matrix.fromBlocks_multiply, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
    Fin.sum_univ_two, xitilde, phaseToVec_apply]
  ring

/-- Full `6 × 6` real symplectic diagonalizing matrix extending `sympDiagMatrix c₂` by the
canonical vertical rescaling `(z, p_z) = (ω_z^{-1/2} z̃, ω_z^{1/2} p̃_z)`. -/
noncomputable def spatialDiagMatrix (c₂ : ℝ) : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ :=
  let lift : Fin 3 ⊕ Fin 3 → Option (Fin 2 ⊕ Fin 2) :=
    Sum.elim
      (fun k ↦ if k = 0 then some (Sum.inl 0) else if k = 1 then some (Sum.inl 1) else none)
      (fun k ↦ if k = 0 then some (Sum.inr 0) else if k = 1 then some (Sum.inr 1) else none)
  Matrix.of fun i j ↦
    match lift i, lift j with
    | some i', some j' => sympDiagMatrix c₂ i' j'
    | none, none =>
      if i = Sum.inl 2 ∧ j = Sum.inl 2 then (Real.sqrt (omegaZ c₂))⁻¹
      else if i = Sum.inr 2 ∧ j = Sum.inr 2 then Real.sqrt (omegaZ c₂)
      else 0
    | _, _ => 0

theorem spatialDiagMatrix_def :
    spatialDiagMatrix = fun c₂ : ℝ ↦
      let lift : Fin 3 ⊕ Fin 3 → Option (Fin 2 ⊕ Fin 2) :=
        Sum.elim
          (fun k ↦ if k = 0 then some (Sum.inl 0) else if k = 1 then some (Sum.inl 1) else none)
          (fun k ↦ if k = 0 then some (Sum.inr 0) else if k = 1 then some (Sum.inr 1) else none)
      Matrix.of fun i j ↦
        match lift i, lift j with
        | some i', some j' => sympDiagMatrix c₂ i' j'
        | none, none =>
          if i = Sum.inl 2 ∧ j = Sum.inl 2 then (Real.sqrt (omegaZ c₂))⁻¹
          else if i = Sum.inr 2 ∧ j = Sum.inr 2 then Real.sqrt (omegaZ c₂)
          else 0
        | _, _ => 0 := by rfl

@[simp]
theorem spatialDiagMatrix_apply (c₂ : ℝ) (i j : Fin 3 ⊕ Fin 3) :
    spatialDiagMatrix c₂ i j =
      (let lift : Fin 3 ⊕ Fin 3 → Option (Fin 2 ⊕ Fin 2) :=
        Sum.elim
          (fun k ↦ if k = 0 then some (Sum.inl 0) else if k = 1 then some (Sum.inl 1) else none)
          (fun k ↦ if k = 0 then some (Sum.inr 0) else if k = 1 then some (Sum.inr 1) else none)
      match lift i, lift j with
      | some i', some j' => sympDiagMatrix c₂ i' j'
      | none, none =>
        if i = Sum.inl 2 ∧ j = Sum.inl 2 then (Real.sqrt (omegaZ c₂))⁻¹
        else if i = Sum.inr 2 ∧ j = Sum.inr 2 then Real.sqrt (omegaZ c₂)
        else 0
      | _, _ => 0) := by rfl

private theorem spatialDiag_symp_sub {c₂ : ℝ} (hc₂ : 1 < c₂) (a b : Fin 2 ⊕ Fin 2) :
    sympDiagMatrix c₂ (Sum.inr 0) a * sympDiagMatrix c₂ (Sum.inl 0) b +
        sympDiagMatrix c₂ (Sum.inr 1) a * sympDiagMatrix c₂ (Sum.inl 1) b -
        sympDiagMatrix c₂ (Sum.inl 0) a * sympDiagMatrix c₂ (Sum.inr 0) b -
        sympDiagMatrix c₂ (Sum.inl 1) a * sympDiagMatrix c₂ (Sum.inr 1) b =
      Matrix.fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℝ) (-1) 1 0 a b := by
  have h := congrFun (congrFun (SymplecticGroup.mem_iff'.mp
    (sympDiagMatrix_mem_symplecticGroup hc₂)) a) b
  rw [Matrix.J] at h
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.neg_apply, Matrix.one_apply, Fin.isValue,
    Fin.reduceEq, ite_true, ite_false] at h ⊢
  linarith

/-- The `6 × 6` spatial diagonalizing matrix `spatialDiagMatrix c₂` lies in `Sp(6, ℝ)` for
`1 < c₂`. -/
theorem spatialDiagMatrix_mem_symplecticGroup {c₂ : ℝ} (hc₂ : 1 < c₂) :
    spatialDiagMatrix c₂ ∈ Matrix.symplecticGroup (Fin 3) ℝ := by
  have hoz : Real.sqrt (omegaZ c₂) ≠ 0 := (Real.sqrt_pos.mpr (omegaZ_pos_of_one_lt hc₂)).ne'
  have hs := spatialDiag_symp_sub hc₂
  have h00 := hs (Sum.inl 0) (Sum.inl 0); have h01 := hs (Sum.inl 0) (Sum.inl 1)
  have h02 := hs (Sum.inl 0) (Sum.inr 0); have h03 := hs (Sum.inl 0) (Sum.inr 1)
  have h10 := hs (Sum.inl 1) (Sum.inl 0); have h11 := hs (Sum.inl 1) (Sum.inl 1)
  have h12 := hs (Sum.inl 1) (Sum.inr 0); have h13 := hs (Sum.inl 1) (Sum.inr 1)
  have h20 := hs (Sum.inr 0) (Sum.inl 0); have h21 := hs (Sum.inr 0) (Sum.inl 1)
  have h22 := hs (Sum.inr 0) (Sum.inr 0); have h23 := hs (Sum.inr 0) (Sum.inr 1)
  have h30 := hs (Sum.inr 1) (Sum.inl 0); have h31 := hs (Sum.inr 1) (Sum.inl 1)
  have h32 := hs (Sum.inr 1) (Sum.inr 0); have h33 := hs (Sum.inr 1) (Sum.inr 1)
  simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.neg_apply, Matrix.one_apply,
    Fin.isValue, Fin.reduceEq, ite_true, ite_false]
    at h00 h01 h02 h03 h10 h11 h12 h13 h20 h21 h22 h23 h30 h31 h32 h33
  have h2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
  rw [SymplecticGroup.mem_iff']
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type, Fin.sum_univ_three,
    Matrix.J]
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp only [spatialDiagMatrix_apply, Sum.elim_inl, Sum.elim_inr, Fin.zero_eta, Fin.mk_one, h2,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.neg_apply, Matrix.one_apply,
      Fin.isValue, Fin.reduceEq, reduceCtorEq, and_self, and_false, false_and, ite_true, ite_false]
  all_goals
    field_simp [hoz]
    linarith

/-- Full 3-DOF real symplectic diagonalization of `quadHamiltonian0 c₂` for `1 < c₂`. -/
theorem quadHamiltonian0_comp_spatialDiagMatrix {c₂ : ℝ} (hc₂ : 1 < c₂)
    (qtilde ptilde : EuclideanSpace ℝ (Fin 3)) :
    let ξ : Fin 3 ⊕ Fin 3 → ℝ := spatialDiagMatrix c₂ *ᵥ Sum.elim qtilde.ofLp ptilde.ofLp
    quadHamiltonian0 c₂ (WithLp.toLp 2 (ξ ∘ Sum.inl)) (WithLp.toLp 2 (ξ ∘ Sum.inr)) =
      lambdaX c₂ * qtilde 0 * ptilde 0 + (omegaY c₂ / 2) * (qtilde 1 ^ 2 + ptilde 1 ^ 2) +
        (omegaZ c₂ / 2) * (qtilde 2 ^ 2 + ptilde 2 ^ 2) := by
  dsimp only
  set ξ : Fin 3 ⊕ Fin 3 → ℝ := spatialDiagMatrix c₂ *ᵥ Sum.elim qtilde.ofLp ptilde.ofLp
  set q := WithLp.toLp 2 (ξ ∘ Sum.inl)
  set p := WithLp.toLp 2 (ξ ∘ Sum.inr)
  let qtilde₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![qtilde 0, qtilde 1]
  let ptilde₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![ptilde 0, ptilde 1]
  have hplanar_vec :
      WithLp.toLp 2 ![q 0, q 1] =
          (vecToPhase (sympDiagMatrix c₂ *ᵥ phaseToVec (qtilde₂, ptilde₂))).1 ∧
        WithLp.toLp 2 ![p 0, p 1] =
          (vecToPhase (sympDiagMatrix c₂ *ᵥ phaseToVec (qtilde₂, ptilde₂))).2 := by
    constructor <;>
    · ext k
      fin_cases k <;>
        simp [q, p, ξ, qtilde₂, ptilde₂, vecToPhase_apply, phaseToVec_apply, Matrix.mulVec,
          dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_two,
          spatialDiagMatrix_apply]
  have hq2 : q 2 = (Real.sqrt (omegaZ c₂))⁻¹ * qtilde 2 := by
    simp [q, ξ, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three,
      spatialDiagMatrix_apply]
  have hp2 : p 2 = Real.sqrt (omegaZ c₂) * ptilde 2 := by
    simp [p, ξ, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three,
      spatialDiagMatrix_apply]
  have hoz_pos := omegaZ_pos_of_one_lt hc₂
  have hsq_rt := Real.sq_sqrt hoz_pos.le
  have hsq_oz := omegaZ_sq_of_one_lt hc₂
  have hvert :
      1 / 2 * ((Real.sqrt (omegaZ c₂) * ptilde 2) ^ 2 +
          c₂ * ((Real.sqrt (omegaZ c₂))⁻¹ * qtilde 2) ^ 2) =
        omegaZ c₂ / 2 * (qtilde 2 ^ 2 + ptilde 2 ^ 2) := by
    have hc2_eq : c₂ * (omegaZ c₂)⁻¹ = omegaZ c₂ := by
      calc c₂ * (omegaZ c₂)⁻¹ = omegaZ c₂ ^ 2 * (omegaZ c₂)⁻¹ := by rw [hsq_oz]
        _ = omegaZ c₂ := by field_simp [hoz_pos.ne']
    rw [mul_pow, mul_pow, inv_pow, hsq_rt, ← mul_assoc c₂, hc2_eq]
    ring
  rw [quadHamiltonian0_eq_planar_add_vertical, hplanar_vec.1, hplanar_vec.2, Prod.mk.eta,
    quadHamiltonian0Planar_comp_sympDiagMatrix hc₂ qtilde₂ ptilde₂, hq2, hp2]
  change lambdaX c₂ * qtilde 0 * ptilde 0 + omegaY c₂ / 2 * (qtilde 1 ^ 2 + ptilde 1 ^ 2) +
      1 / 2 * ((Real.sqrt (omegaZ c₂) * ptilde 2) ^ 2 +
        c₂ * ((Real.sqrt (omegaZ c₂))⁻¹ * qtilde 2) ^ 2) =
    lambdaX c₂ * qtilde 0 * ptilde 0 + omegaY c₂ / 2 * (qtilde 1 ^ 2 + ptilde 1 ^ 2) +
      omegaZ c₂ / 2 * (qtilde 2 ^ 2 + ptilde 2 ^ 2)
  rw [hvert]

end Papers.arxiv_2510_21937
