module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xavier Mestre, Adrian Agustin,
   "Beamfocusing Capabilities of a Uniform Linear Array in the Holographic Regime",
   arXiv:2502.07318 (v1), https://arxiv.org/abs/2502.07318. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform Linear Array Dyadic Green's Channel Model and Directional Derivatives

This module formalizes the physical scenario, radiative dyadic Green's channel model, received
signal-to-noise ratio (SNR), optimal transmit spatial filter, array distance moments, nice
polynomials, and first-order directional derivative identities for a uniform linear array (ULA)
in the holographic near-field setting.

The transmit ULA consists of $2M + 1$ elements positioned along the $y$-axis at coordinates
$\mathbf{p}_m = [0, m\Delta_T, 0]^T$ for $m \in \{-M, \dots, M\}$, where each element employs
$t_{\mathrm{pol}} \in \{1, 2, 3\}$ orthogonal infinitesimal dipoles aligned with the Cartesian
axes. For a receiver at $\mathbf{r} \in \mathbb{R}^3$ with three orthogonal dipoles, the
elementwise radiative dyadic Green's channel matrix is
$$\mathbf{H}_m(\mathbf{r}) = h_m(\mathbf{r}) \mathbf{P}_m^\perp(\mathbf{r}),$$
where $h_m(\mathbf{r}) = \frac{\xi}{\lambda \|\mathbf{r} - \mathbf{p}_m\|}
\exp(-\mathrm{j} \frac{2\pi}{\lambda} \|\mathbf{r} - \mathbf{p}_m\|)$ and
$\mathbf{P}_m^\perp(\mathbf{r}) = \mathbf{I}_3 - \frac{(\mathbf{r} - \mathbf{p}_m)
(\mathbf{r} - \mathbf{p}_m)^T}{\|\mathbf{r} - \mathbf{p}_m\|^2}$.

## Main declarations

* Array setup: `UniformLinearArray`, `UniformLinearArray.Admissible`,
  `UniformLinearArray.halfLength`, `benchmarkULA`, `benchmarkULA_admissible`.
* Green's channel and projectors: `ulaElementPos`, `greenScalar`, `norm_greenScalar`,
  `radialProjector`, `perpProjector`, `radialProjector_isSymm`, `perpProjector_isSymm`,
  `radialProjector_mul_self`, `perpProjector_mul_self`, `radialProjector_mul_perpProjector`,
  `perpProjector_mul_radialProjector`, `radialProjector_mulVec_sub`,
  `radialProjector_toEuclideanLin_sub`, `perpProjector_mulVec_sub`,
  `perpProjector_toEuclideanLin_sub`, `radialProjector_mulVec_single_zero`,
  `radialProjector_toEuclideanLin_single_zero`, `perpProjector_mulVec_single_zero`,
  `perpProjector_toEuclideanLin_single_zero`, `elementChannel`, `polSelector`, `polChannel`,
  `polChannel_mul_conjTranspose`.
* SNR and optimal transmit filter: `receivedSNR`, `receivedSNR_eq_norm_sq`,
  `receivedSNR_eq_inner`, `norm_eq_one_of_eigvec`, `receivedSNR_eq_of_eigvec`,
  `receivedSNR_at_target`.
* Moments and nice polynomials: `arrayInvDistSum`, `arraySignedOffsetSum`, `IsNicePolynomial`,
  `isNicePolynomial_add`, `isNicePolynomial_mul`, `isNicePolynomial_smul`,
  `eval_nonneg_of_isNicePolynomial`, `eval_mono_of_isNicePolynomial`.
* Directional derivatives: `hasDerivAt_norm_sub_line`, `hasDerivAt_inv_sq_smul_sub_line`,
  `hasDerivAt_perpProjector_line`, `hasDerivAt_greenScalar_line`.

## Source correspondence

Formalizes Section II (Eqs. (1)–(3), (11), Remark 1), Section IV benchmark array parameters,
and Appendix A (Lemma 1, Eqs. (26)–(29)) of `main.tex` (`arXiv:2502.07318v1`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2502_07318

open Matrix
open scoped Matrix ComplexConjugate RealInnerProductSpace

/-! ### Uniform Linear Array Configuration and Benchmark Instance -/

/-- Physical parameters of a uniform linear array (ULA) placed along the $y$-axis:
`halfElements` ($M$, giving $2M + 1$ elements), inter-element `spacing` ($\Delta_T$ in meters),
carrier `wavelength` ($\lambda$ in meters), complex medium factor `mediumConst` ($\xi$), and
number of active transmit polarizations `txPol` ($t_{\mathrm{pol}} \in \{1, 2, 3\}$). -/
@[ext]
structure UniformLinearArray where
  /-- Half the number of off-center elements ($M$, yielding $2M + 1$ array elements). -/
  halfElements : ℕ
  /-- Inter-element spacing $\Delta_T$ in meters. -/
  spacing : ℝ
  /-- Carrier transmission wavelength $\lambda$ in meters. -/
  wavelength : ℝ
  /-- Complex electromagnetic medium constant $\xi$. -/
  mediumConst : ℂ
  /-- Number of orthogonal transmit polarizations $t_{\mathrm{pol}} \in \{1, 2, 3\}$. -/
  txPol : ℕ

/-- Physical admissibility predicate for a `UniformLinearArray`: strictly positive element spacing
and wavelength, nonzero medium constant, and $1 \le t_{\mathrm{pol}} \le 3$ transmit dipole
polarizations. -/
def UniformLinearArray.Admissible (A : UniformLinearArray) : Prop :=
  0 < A.spacing ∧ 0 < A.wavelength ∧ A.mediumConst ≠ 0 ∧ 1 ≤ A.txPol ∧ A.txPol ≤ 3

theorem UniformLinearArray.admissible_def (A : UniformLinearArray) : A.Admissible ↔
    0 < A.spacing ∧ 0 < A.wavelength ∧ A.mediumConst ≠ 0 ∧ 1 ≤ A.txPol ∧ A.txPol ≤ 3 := Iff.rfl

@[simp] theorem UniformLinearArray.admissible_iff (A : UniformLinearArray) : A.Admissible ↔
    0 < A.spacing ∧ 0 < A.wavelength ∧ A.mediumConst ≠ 0 ∧ 1 ≤ A.txPol ∧ A.txPol ≤ 3 := Iff.rfl

/-- One-sided array aperture half-length $L = M \Delta_T$ in meters. -/
def UniformLinearArray.halfLength (A : UniformLinearArray) : ℝ :=
  (A.halfElements : ℝ) * A.spacing

theorem UniformLinearArray.halfLength_def (A : UniformLinearArray) :
    A.halfLength = (A.halfElements : ℝ) * A.spacing := rfl

@[simp] theorem UniformLinearArray.halfLength_mk (M : ℕ) (Δ_T lam : ℝ) (ξ : ℂ) (tpol : ℕ) :
    (UniformLinearArray.mk M Δ_T lam ξ tpol).halfLength = (M : ℝ) * Δ_T := rfl

/-- Benchmark $101$-element tri-polarized ULA operating at $3\,\mathrm{GHz}$
($\lambda = 0.1\,\mathrm{m}$, $\Delta_T = \lambda/2 = 0.05\,\mathrm{m}$, $M = 50$). -/
def benchmarkULA : UniformLinearArray := ⟨50, 0.05, 0.1, 1, 3⟩

theorem benchmarkULA_def : benchmarkULA = ⟨50, 0.05, 0.1, 1, 3⟩ := rfl
@[simp] theorem benchmarkULA_halfElements : benchmarkULA.halfElements = 50 := rfl
@[simp] theorem benchmarkULA_spacing : benchmarkULA.spacing = 0.05 := rfl
@[simp] theorem benchmarkULA_wavelength : benchmarkULA.wavelength = 0.1 := rfl
@[simp] theorem benchmarkULA_mediumConst : benchmarkULA.mediumConst = 1 := rfl
@[simp] theorem benchmarkULA_txPol : benchmarkULA.txPol = 3 := rfl

@[simp] theorem benchmarkULA_halfLength : benchmarkULA.halfLength = 2.5 := by
  rw [UniformLinearArray.halfLength_def]; norm_num

/-- The benchmark ULA satisfies all physical admissibility conditions. -/
theorem benchmarkULA_admissible : benchmarkULA.Admissible := by
  simp only [UniformLinearArray.admissible_iff, benchmarkULA_spacing, benchmarkULA_wavelength,
    benchmarkULA_mediumConst, benchmarkULA_txPol]; norm_num

/-! ### Element Positions, Scalar Green's Function, and Orthogonal Projectors -/

/-- Three-dimensional Cartesian position $\mathbf{p}_m = [0, (m - M)\Delta_T, 0]^T$ of the
$m$-th element ($m \in \{0, \dots, 2M\}$) of a ULA aligned along the $y$-axis. -/
def ulaElementPos (M : ℕ) (Δ_T : ℝ) (m : Fin (2 * M + 1)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[0, (((m.1 : ℤ) - (M : ℤ) : ℤ) : ℝ) * Δ_T, 0]

theorem ulaElementPos_def (M : ℕ) (Δ_T : ℝ) (m : Fin (2 * M + 1)) :
    ulaElementPos M Δ_T m = !₂[0, (((m.1 : ℤ) - (M : ℤ) : ℤ) : ℝ) * Δ_T, 0] := rfl

@[simp] theorem ulaElementPos_apply (M : ℕ) (Δ_T : ℝ) (m : Fin (2 * M + 1)) (i : Fin 3) :
    ulaElementPos M Δ_T m i = if i = 1 then (((m.1 : ℤ) - (M : ℤ) : ℤ) : ℝ) * Δ_T else 0 := by
  fin_cases i <;> rfl

theorem ulaElementPos_zero (M : ℕ) (Δ_T : ℝ) (m : Fin (2 * M + 1)) :
    ulaElementPos M Δ_T m 0 = 0 := rfl

/-- Scalar radiative Green's kernel
$h(\mathbf{r}) = \frac{\xi}{\lambda \|\mathbf{r} - \mathbf{p}\|}
\exp\!\left(-\mathrm{j} \frac{2\pi}{\lambda} \|\mathbf{r} - \mathbf{p}\|\right)$
between source point $\mathbf{p}$ and observation point $\mathbf{r}$. -/
def greenScalar (ξ : ℂ) (lam : ℝ) (p r : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  (ξ / (lam : ℂ)) * (1 / (‖r - p‖ : ℂ)) *
    Complex.exp (-Complex.I * ((2 * Real.pi / lam : ℝ) : ℂ) * (‖r - p‖ : ℂ))

theorem greenScalar_def (ξ : ℂ) (lam : ℝ) (p r : EuclideanSpace ℝ (Fin 3)) :
    greenScalar ξ lam p r =
      (ξ / (lam : ℂ)) * (1 / (‖r - p‖ : ℂ)) *
        Complex.exp (-Complex.I * ((2 * Real.pi / lam : ℝ) : ℂ) * (‖r - p‖ : ℂ)) := rfl

@[simp] theorem greenScalar_zero_medium (lam : ℝ) (p r : EuclideanSpace ℝ (Fin 3)) :
    greenScalar 0 lam p r = 0 := by simp [greenScalar_def]

@[simp] theorem greenScalar_zero_wavelength (ξ : ℂ) (p r : EuclideanSpace ℝ (Fin 3)) :
    greenScalar ξ 0 p r = 0 := by simp [greenScalar_def]

@[simp] theorem greenScalar_self (ξ : ℂ) (lam : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    greenScalar ξ lam p p = 0 := by simp [greenScalar_def]

/-- Modulus of the scalar Green's function:
$\|h(\mathbf{r})\| = \frac{\|\xi\|}{\lambda \|\mathbf{r} - \mathbf{p}\|}$ for $\lambda \ge 0$. -/
theorem norm_greenScalar (ξ : ℂ) {lam : ℝ} (hlam : 0 ≤ lam) (p r : EuclideanSpace ℝ (Fin 3)) :
    ‖greenScalar ξ lam p r‖ = ‖ξ‖ / (lam * ‖r - p‖) := by
  rw [greenScalar_def, norm_mul, norm_mul, norm_div, one_div, norm_inv, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg hlam, Real.norm_of_nonneg (norm_nonneg _)]
  have hexp : ‖Complex.exp (-Complex.I * ((2 * Real.pi / lam : ℝ) : ℂ) * (‖r - p‖ : ℂ))‖ = 1 := by
    have harg : -Complex.I * ((2 * Real.pi / lam : ℝ) : ℂ) * (‖r - p‖ : ℂ) =
        ((-(2 * Real.pi / lam * ‖r - p‖) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  rw [hexp, mul_one]; ring

/-- Rank-one radial projection matrix
$\mathbf{P}(\mathbf{r}) = \frac{(\mathbf{r} - \mathbf{p})(\mathbf{r} - \mathbf{p})^T}
{\|\mathbf{r} - \mathbf{p}\|^2}$ onto the line joining $\mathbf{p}$ and $\mathbf{r}$. -/
def radialProjector (p r : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ ((r - p) i * (r - p) j) / ‖r - p‖ ^ 2

theorem radialProjector_def (p r : EuclideanSpace ℝ (Fin 3)) :
    radialProjector p r = Matrix.of fun i j ↦ ((r - p) i * (r - p) j) / ‖r - p‖ ^ 2 := rfl

@[simp] theorem radialProjector_apply (p r : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    radialProjector p r i j = ((r - p) i * (r - p) j) / ‖r - p‖ ^ 2 := rfl

@[simp] theorem radialProjector_self (p : EuclideanSpace ℝ (Fin 3)) :
    radialProjector p p = 0 := by ext i j; simp

theorem radialProjector_eq_smul_vecMulVec (p r : EuclideanSpace ℝ (Fin 3)) :
    radialProjector p r =
      (‖r - p‖ ^ 2)⁻¹ • Matrix.vecMulVec (WithLp.ofLp (r - p)) (WithLp.ofLp (r - p)) := by
  ext i j; simp [Matrix.vecMulVec_apply, inv_mul_eq_div]

/-- Orthogonal complement projector
$\mathbf{P}^\perp(\mathbf{r}) = \mathbf{I}_3 - \mathbf{P}(\mathbf{r})$ onto the plane
transverse to $\mathbf{r} - \mathbf{p}$. -/
def perpProjector (p r : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  1 - radialProjector p r

theorem perpProjector_def (p r : EuclideanSpace ℝ (Fin 3)) :
    perpProjector p r = 1 - radialProjector p r := rfl

@[simp] theorem perpProjector_apply (p r : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    perpProjector p r i j =
      (if i = j then 1 else 0) - ((r - p) i * (r - p) j) / ‖r - p‖ ^ 2 := by
  simp [perpProjector_def, Matrix.one_apply]

@[simp] theorem perpProjector_self (p : EuclideanSpace ℝ (Fin 3)) :
    perpProjector p p = 1 := by simp [perpProjector_def]

private lemma inner_euclideanSpace_real (u v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ u v = ∑ i : Fin 3, u i * v i := by simp [PiLp.inner_apply, mul_comm]

private lemma norm_sq_euclideanSpace_real (v : EuclideanSpace ℝ (Fin 3)) :
    ‖v‖ ^ 2 = ∑ i : Fin 3, v i * v i := by
  rw [← real_inner_self_eq_norm_sq, inner_euclideanSpace_real]

/-- The radial projection matrix `radialProjector p r` is symmetric. -/
theorem radialProjector_isSymm (p r : EuclideanSpace ℝ (Fin 3)) :
    (radialProjector p r).IsSymm := by ext i j; simp [mul_comm]

/-- The orthogonal complement projector `perpProjector p r` is symmetric. -/
theorem perpProjector_isSymm (p r : EuclideanSpace ℝ (Fin 3)) :
    (perpProjector p r).IsSymm := by ext i j; simp [eq_comm, mul_comm]

/-- The radial projection matrix `radialProjector p r` is idempotent. -/
theorem radialProjector_mul_self (p r : EuclideanSpace ℝ (Fin 3)) :
    radialProjector p r * radialProjector p r = radialProjector p r := by
  ext i j
  simp only [Matrix.mul_apply, radialProjector_apply]
  have hsum : (∑ k : Fin 3, ((r - p) i * (r - p) k / ‖r - p‖ ^ 2) *
      ((r - p) k * (r - p) j / ‖r - p‖ ^ 2)) =
      ((r - p) i * (r - p) j * ‖r - p‖ ^ 2) / (‖r - p‖ ^ 2 * ‖r - p‖ ^ 2) := by
    rw [norm_sq_euclideanSpace_real, Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum]
  by_cases hn : ‖r - p‖ ^ 2 = 0
  · simp [hn]
  · rw [mul_div_mul_right _ _ hn]

/-- The orthogonal complement projector `perpProjector p r` is idempotent. -/
theorem perpProjector_mul_self (p r : EuclideanSpace ℝ (Fin 3)) :
    perpProjector p r * perpProjector p r = perpProjector p r := by
  rw [perpProjector_def, mul_sub, sub_mul, sub_mul, one_mul, one_mul, mul_one,
    radialProjector_mul_self, sub_self, sub_zero]

/-- `radialProjector p r` and `perpProjector p r` are mutually orthogonal: $P P^\perp = 0$. -/
theorem radialProjector_mul_perpProjector (p r : EuclideanSpace ℝ (Fin 3)) :
    radialProjector p r * perpProjector p r = 0 := by
  rw [perpProjector_def, mul_sub, mul_one, radialProjector_mul_self, sub_self]

/-- `perpProjector p r` and `radialProjector p r` are mutually orthogonal: $P^\perp P = 0$. -/
theorem perpProjector_mul_radialProjector (p r : EuclideanSpace ℝ (Fin 3)) :
    perpProjector p r * radialProjector p r = 0 := by
  rw [perpProjector_def, sub_mul, one_mul, radialProjector_mul_self, sub_self]

/-- The radial projector fixes the displacement vector $\mathbf{r} - \mathbf{p}$. -/
theorem radialProjector_mulVec_sub (p r : EuclideanSpace ℝ (Fin 3)) :
    radialProjector p r *ᵥ (r - p) = WithLp.ofLp (r - p) := by
  ext i
  change (∑ j : Fin 3, ((r - p) i * (r - p) j / ‖r - p‖ ^ 2) * (r - p) j) = (r - p) i
  have hsum : (∑ j : Fin 3, ((r - p) i * (r - p) j / ‖r - p‖ ^ 2) * (r - p) j) =
      (r - p) i * ‖r - p‖ ^ 2 / ‖r - p‖ ^ 2 := by
    rw [norm_sq_euclideanSpace_real, Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum]
  by_cases hn : ‖r - p‖ ^ 2 = 0
  · simp [norm_eq_zero.mp (sq_eq_zero_iff.mp hn)]
  · exact mul_div_cancel_right₀ _ hn

/-- The radial projector fixes $\mathbf{r} - \mathbf{p}$ on `EuclideanSpace`. -/
theorem radialProjector_toEuclideanLin_sub (p r : EuclideanSpace ℝ (Fin 3)) :
    (radialProjector p r).toEuclideanLin (r - p) = r - p :=
  congrArg (WithLp.toLp 2) (radialProjector_mulVec_sub p r)

/-- The orthogonal complement projector annihilates $\mathbf{r} - \mathbf{p}$. -/
theorem perpProjector_mulVec_sub (p r : EuclideanSpace ℝ (Fin 3)) :
    perpProjector p r *ᵥ (r - p) = 0 := by
  rw [perpProjector_def, Matrix.sub_mulVec, Matrix.one_mulVec, radialProjector_mulVec_sub]
  ext i; simp

/-- The orthogonal complement projector annihilates $\mathbf{r} - \mathbf{p}$ on $L^2$. -/
theorem perpProjector_toEuclideanLin_sub (p r : EuclideanSpace ℝ (Fin 3)) :
    (perpProjector p r).toEuclideanLin (r - p) = 0 :=
  congrArg (WithLp.toLp 2) (perpProjector_mulVec_sub p r)

/-- When $\mathbf{r}_0 = \mathbf{p}_0 = 0$, the radial projector annihilates $\mathbf{e}_0$. -/
theorem radialProjector_mulVec_single_zero {p r : EuclideanSpace ℝ (Fin 3)}
    (hp : p 0 = 0) (hr : r 0 = 0) :
    radialProjector p r *ᵥ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) = 0 := by
  ext i; simp [Matrix.mulVec, dotProduct, hp, hr]

/-- When $\mathbf{r}_0 = \mathbf{p}_0 = 0$, the radial projector annihilates $\mathbf{e}_0$
on `EuclideanSpace`. -/
theorem radialProjector_toEuclideanLin_single_zero {p r : EuclideanSpace ℝ (Fin 3)}
    (hp : p 0 = 0) (hr : r 0 = 0) :
    (radialProjector p r).toEuclideanLin (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) = 0 :=
  congrArg (WithLp.toLp 2) (radialProjector_mulVec_single_zero hp hr)

/-- When $\mathbf{r}_0 = \mathbf{p}_0 = 0$, the orthogonal projector fixes $\mathbf{e}_0$. -/
theorem perpProjector_mulVec_single_zero {p r : EuclideanSpace ℝ (Fin 3)}
    (hp : p 0 = 0) (hr : r 0 = 0) :
    perpProjector p r *ᵥ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) =
      WithLp.ofLp (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) := by
  rw [perpProjector_def, Matrix.sub_mulVec, Matrix.one_mulVec,
    radialProjector_mulVec_single_zero hp hr, sub_zero]

/-- When $\mathbf{r}_0 = \mathbf{p}_0 = 0$, the orthogonal projector fixes $\mathbf{e}_0$
on `EuclideanSpace`. -/
theorem perpProjector_toEuclideanLin_single_zero {p r : EuclideanSpace ℝ (Fin 3)}
    (hp : p 0 = 0) (hr : r 0 = 0) :
    (perpProjector p r).toEuclideanLin (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) =
      EuclideanSpace.single (0 : Fin 3) (1 : ℝ) :=
  congrArg (WithLp.toLp 2) (perpProjector_mulVec_single_zero hp hr)

/-! ### Elementwise and Polarized Array Channel Matrices -/

/-- Full $3 \times 3$ dyadic Green's channel matrix
$\mathbf{H}_m(\mathbf{r}) = h_m(\mathbf{r}) \mathbf{P}_m^\perp(\mathbf{r})$ between three
orthogonal dipoles at source $\mathbf{p}$ and three orthogonal dipoles at receiver $\mathbf{r}$. -/
def elementChannel (ξ : ℂ) (lam : ℝ) (p r : EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  greenScalar ξ lam p r • (perpProjector p r).map Complex.ofReal

theorem elementChannel_def (ξ : ℂ) (lam : ℝ) (p r : EuclideanSpace ℝ (Fin 3)) :
    elementChannel ξ lam p r =
      greenScalar ξ lam p r • (perpProjector p r).map Complex.ofReal := rfl

@[simp] theorem elementChannel_apply (ξ : ℂ) (lam : ℝ) (p r : EuclideanSpace ℝ (Fin 3))
    (i j : Fin 3) :
    elementChannel ξ lam p r i j =
      greenScalar ξ lam p r * ((perpProjector p r i j : ℝ) : ℂ) := rfl

@[simp] theorem elementChannel_zero_medium (lam : ℝ) (p r : EuclideanSpace ℝ (Fin 3)) :
    elementChannel 0 lam p r = 0 := by simp [elementChannel_def]

@[simp] theorem elementChannel_self (ξ : ℂ) (lam : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    elementChannel ξ lam p p = 0 := by simp [elementChannel_def]

/-- Conjugate transpose of the symmetric dyadic channel matrix $\mathbf{H}_m(\mathbf{r})$. -/
theorem elementChannel_conjTranspose (ξ : ℂ) (lam : ℝ) (p r : EuclideanSpace ℝ (Fin 3)) :
    (elementChannel ξ lam p r)ᴴ =
      star (greenScalar ξ lam p r) • (perpProjector p r).map Complex.ofReal := by
  ext i j
  simp only [Matrix.conjTranspose_apply, elementChannel_apply, Matrix.smul_apply,
    Matrix.map_apply, smul_eq_mul, star_mul, Complex.star_def, Complex.conj_ofReal]
  rw [mul_comm, (perpProjector_isSymm p r).apply j i]

/-- Diagonal polarization selection matrix $\mathbf{E}_{\mathrm{pol}} \in \mathbb{R}^{3 \times 3}$
retaining the first $t_{\mathrm{pol}}$ Cartesian dipole polarizations. -/
def polSelector (tpol : ℕ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal fun i : Fin 3 ↦ if i.1 < tpol then 1 else 0

theorem polSelector_def (tpol : ℕ) :
    polSelector tpol = Matrix.diagonal fun i : Fin 3 ↦ if i.1 < tpol then 1 else 0 := rfl

@[simp] theorem polSelector_apply (tpol : ℕ) (i j : Fin 3) :
    polSelector tpol i j = if i = j then (if i.1 < tpol then 1 else 0) else 0 := by
  simp [polSelector_def, Matrix.diagonal_apply]

@[simp] theorem polSelector_zero : polSelector 0 = 0 := by ext i j; simp

@[simp] theorem polSelector_three : polSelector 3 = 1 := by
  ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

/-- The polarization selector `polSelector tpol` is symmetric. -/
theorem polSelector_isSymm (tpol : ℕ) : (polSelector tpol).IsSymm := by
  ext i j; by_cases hij : i = j <;> simp [hij, eq_comm]

/-- The polarization selector `polSelector tpol` is idempotent. -/
theorem polSelector_mul_self (tpol : ℕ) :
    polSelector tpol * polSelector tpol = polSelector tpol := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- Polarized multi-element ULA channel matrix
$\mathbf{H}_{\mathrm{pol}}(\mathbf{r}) \in \mathbb{C}^{3 \times (2M + 1) t_{\mathrm{pol}}}$
concatenating the $3 \times t_{\mathrm{pol}}$ sub-blocks of each element's dyadic channel. -/
def polChannel (M : ℕ) (Δ_T lam : ℝ) (ξ : ℂ) (tpol : ℕ) (r : EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin 3) (Fin (2 * M + 1) × Fin tpol) ℂ :=
  Matrix.of fun i mk ↦
    if hk : mk.2.1 < 3 then
      elementChannel ξ lam (ulaElementPos M Δ_T mk.1) r i ⟨mk.2.1, hk⟩
    else 0

theorem polChannel_def (M : ℕ) (Δ_T lam : ℝ) (ξ : ℂ) (tpol : ℕ) (r : EuclideanSpace ℝ (Fin 3)) :
    polChannel M Δ_T lam ξ tpol r = Matrix.of fun i mk ↦
      if hk : mk.2.1 < 3 then
        elementChannel ξ lam (ulaElementPos M Δ_T mk.1) r i ⟨mk.2.1, hk⟩
      else 0 := rfl

@[simp] theorem polChannel_apply (M : ℕ) (Δ_T lam : ℝ) (ξ : ℂ) (tpol : ℕ)
    (r : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) (m : Fin (2 * M + 1)) (k : Fin tpol) :
    polChannel M Δ_T lam ξ tpol r i (m, k) =
      if hk : k.1 < 3 then elementChannel ξ lam (ulaElementPos M Δ_T m) r i ⟨k.1, hk⟩ else 0 := rfl

@[simp] theorem polChannel_zero_pol (M : ℕ) (Δ_T lam : ℝ) (ξ : ℂ) (r : EuclideanSpace ℝ (Fin 3)) :
    polChannel M Δ_T lam ξ 0 r = 0 := by ext i mk; exact Fin.elim0 mk.2

/-- Entrywise evaluation of `polChannel` when $t_{\mathrm{pol}} \le 3$. -/
theorem polChannel_apply_of_le (M : ℕ) (Δ_T lam : ℝ) (ξ : ℂ) {tpol : ℕ} (htpol : tpol ≤ 3)
    (r : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) (m : Fin (2 * M + 1)) (k : Fin tpol) :
    polChannel M Δ_T lam ξ tpol r i (m, k) =
      elementChannel ξ lam (ulaElementPos M Δ_T m) r i ⟨k.1, Nat.lt_of_lt_of_le k.2 htpol⟩ := by
  rw [polChannel_apply, dite_eq_left]

/-- Gram matrix factorization of the polarized channel matrix across array elements:
$\mathbf{H}_{\mathrm{pol}}(\mathbf{r}) \mathbf{H}_{\mathrm{pol}}^H(\mathbf{r}) =
\sum_{m} \mathbf{H}_m(\mathbf{r}) \mathbf{E}_{\mathrm{pol}} \mathbf{H}_m^H(\mathbf{r})$
for $t_{\mathrm{pol}} \le 3$. -/
theorem polChannel_mul_conjTranspose (M : ℕ) (Δ_T lam : ℝ) (ξ : ℂ) {tpol : ℕ}
    (htpol : tpol ≤ 3) (r : EuclideanSpace ℝ (Fin 3)) :
    polChannel M Δ_T lam ξ tpol r * (polChannel M Δ_T lam ξ tpol r)ᴴ =
      ∑ m : Fin (2 * M + 1), elementChannel ξ lam (ulaElementPos M Δ_T m) r *
        (polSelector tpol).map Complex.ofReal *
        (elementChannel ξ lam (ulaElementPos M Δ_T m) r)ᴴ := by
  ext i j
  rw [Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  set Hm := elementChannel ξ lam (ulaElementPos M Δ_T m) r
  have hterm : (Hm * (polSelector tpol).map Complex.ofReal * Hmᴴ) i j =
      ∑ a : Fin 3, if a.1 < tpol then Hm i a * star (Hm j a) else 0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases a <;> simp [Matrix.conjTranspose_apply] <;> split_ifs <;> simp
  have hsum_k :
      (∑ k : Fin tpol, polChannel M Δ_T lam ξ tpol r i (m, k) *
        (polChannel M Δ_T lam ξ tpol r)ᴴ (m, k) j) =
        ∑ k : Fin tpol, Hm i ⟨k.1, Nat.lt_of_lt_of_le k.2 htpol⟩ *
          star (Hm j ⟨k.1, Nat.lt_of_lt_of_le k.2 htpol⟩) :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [Matrix.conjTranspose_apply, polChannel_apply_of_le M Δ_T lam ξ htpol,
        polChannel_apply_of_le M Δ_T lam ξ htpol]
  rw [hterm, hsum_k]
  interval_cases tpol <;> simp [Fin.sum_univ_two, Fin.sum_univ_three, add_assoc]

/-! ### Received SNR and Optimal Transmit Spatial Filter -/

private lemma norm_sq_toEuclideanLin {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) (x : EuclideanSpace ℂ n) :
    ‖A.toEuclideanLin x‖ ^ 2 = (star (WithLp.ofLp x) ⬝ᵥ ((Aᴴ * A) *ᵥ x)).re := by
  rw [Matrix.toLpLin_apply, PiLp.norm_sq_eq_of_L2]
  have hcomplex : ((∑ i : m, ‖(A *ᵥ x) i‖ ^ 2 : ℝ) : ℂ) =
      star (WithLp.ofLp x) ⬝ᵥ ((Aᴴ * A) *ᵥ x) := by
    rw [Complex.ofReal_sum]
    have hmul_conj : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := fun z ↦ by
      rw [mul_comm (star z), Complex.star_def, Complex.mul_conj']; push_cast; rfl
    simp_rw [hmul_conj]
    have hlhs : (∑ i : m, star ((A *ᵥ x) i) * (A *ᵥ x) i) =
        ∑ i : m, ∑ j : n, ∑ k : n, star (A i j) * star (x j) * (A i k * x k) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Matrix.mulVec, dotProduct, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    have hrhs : star (WithLp.ofLp x) ⬝ᵥ ((Aᴴ * A) *ᵥ x) =
        ∑ j : n, ∑ k : n, ∑ i : m, star (A i j) * star (x j) * (A i k * x k) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
        Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hlhs, hrhs, Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
  rw [← hcomplex, Complex.ofReal_re]

/-- Received signal-to-noise ratio $\mathsf{SNR}(\mathbf{r})$ at location $\mathbf{r}$
for average transmit power $\bar{P}$, noise power $\sigma^2$, and transmit spatial filter
$\mathbf{w} \in \mathbb{C}^{(2M+1)t_{\mathrm{pol}}}$. -/
def receivedSNR (M : ℕ) (Δ_T lam Pbar sigmaSq : ℝ) (ξ : ℂ) (tpol : ℕ)
    (w : EuclideanSpace ℂ (Fin (2 * M + 1) × Fin tpol)) (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Pbar * (star (WithLp.ofLp w) ⬝ᵥ
    (((polChannel M Δ_T lam ξ tpol r)ᴴ * polChannel M Δ_T lam ξ tpol r) *ᵥ w)).re /
    (sigmaSq * ((2 * M + 1 : ℕ) : ℝ))

theorem receivedSNR_def (M : ℕ) (Δ_T lam Pbar sigmaSq : ℝ) (ξ : ℂ) (tpol : ℕ)
    (w : EuclideanSpace ℂ (Fin (2 * M + 1) × Fin tpol)) (r : EuclideanSpace ℝ (Fin 3)) :
    receivedSNR M Δ_T lam Pbar sigmaSq ξ tpol w r =
      Pbar * (star (WithLp.ofLp w) ⬝ᵥ
        (((polChannel M Δ_T lam ξ tpol r)ᴴ * polChannel M Δ_T lam ξ tpol r) *ᵥ w)).re /
        (sigmaSq * ((2 * M + 1 : ℕ) : ℝ)) := rfl

@[simp] theorem receivedSNR_zero_power (M : ℕ) (Δ_T lam sigmaSq : ℝ) (ξ : ℂ) (tpol : ℕ)
    (w : EuclideanSpace ℂ (Fin (2 * M + 1) × Fin tpol)) (r : EuclideanSpace ℝ (Fin 3)) :
    receivedSNR M Δ_T lam 0 sigmaSq ξ tpol w r = 0 := by simp [receivedSNR_def]

@[simp] theorem receivedSNR_zero_noise (M : ℕ) (Δ_T lam Pbar : ℝ) (ξ : ℂ) (tpol : ℕ)
    (w : EuclideanSpace ℂ (Fin (2 * M + 1) × Fin tpol)) (r : EuclideanSpace ℝ (Fin 3)) :
    receivedSNR M Δ_T lam Pbar 0 ξ tpol w r = 0 := by simp [receivedSNR_def]

@[simp] theorem receivedSNR_zero_vec (M : ℕ) (Δ_T lam Pbar sigmaSq : ℝ) (ξ : ℂ) (tpol : ℕ)
    (r : EuclideanSpace ℝ (Fin 3)) :
    receivedSNR M Δ_T lam Pbar sigmaSq ξ tpol 0 r = 0 := by simp [receivedSNR_def]

/-- Norm-squared formulation of the received SNR:
$\mathsf{SNR}(\mathbf{r}) = \frac{\bar{P} \|\mathbf{H}_{\mathrm{pol}}(\mathbf{r}) \mathbf{w}\|^2}
{\sigma^2 (2M + 1)}$. -/
theorem receivedSNR_eq_norm_sq (M : ℕ) (Δ_T lam Pbar sigmaSq : ℝ) (ξ : ℂ) (tpol : ℕ)
    (w : EuclideanSpace ℂ (Fin (2 * M + 1) × Fin tpol)) (r : EuclideanSpace ℝ (Fin 3)) :
    receivedSNR M Δ_T lam Pbar sigmaSq ξ tpol w r =
      Pbar * ‖(polChannel M Δ_T lam ξ tpol r).toEuclideanLin w‖ ^ 2 /
        (sigmaSq * ((2 * M + 1 : ℕ) : ℝ)) := by rw [receivedSNR_def, norm_sq_toEuclideanLin]

/-- Inner-product formulation of the received SNR:
$\mathsf{SNR}(\mathbf{r}) = \frac{\bar{P} \mathrm{Re}\langle \mathbf{w},
\mathbf{H}_{\mathrm{pol}}^H(\mathbf{r}) \mathbf{H}_{\mathrm{pol}}(\mathbf{r}) \mathbf{w} \rangle}
{\sigma^2 (2M + 1)}$. -/
theorem receivedSNR_eq_inner (M : ℕ) (Δ_T lam Pbar sigmaSq : ℝ) (ξ : ℂ) (tpol : ℕ)
    (w : EuclideanSpace ℂ (Fin (2 * M + 1) × Fin tpol)) (r : EuclideanSpace ℝ (Fin 3)) :
    receivedSNR M Δ_T lam Pbar sigmaSq ξ tpol w r =
      Pbar * (inner ℂ w (((polChannel M Δ_T lam ξ tpol r)ᴴ *
        polChannel M Δ_T lam ξ tpol r).toEuclideanLin w)).re /
        (sigmaSq * ((2 * M + 1 : ℕ) : ℝ)) := by
  rw [receivedSNR_def]; congr 2; simp [PiLp.inner_apply, dotProduct, mul_comm]

private lemma sqrt_prod_sq (M : ℕ) {lamMax : ℝ} (hlamMax : 0 < lamMax) :
    (Real.sqrt (2 * M + 1) * Real.sqrt lamMax) ^ 2 = ((2 * M + 1 : ℕ) : ℝ) * lamMax := by
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hlamMax.le]; push_cast; rfl

private lemma gram_eigvec_scale (M : ℕ) (Δ_T lam lamMax : ℝ) (ξ : ℂ) (tpol : ℕ)
    (r₀ : EuclideanSpace ℝ (Fin 3)) (u : EuclideanSpace ℂ (Fin 3))
    (heig : (1 / ((2 * M + 1 : ℕ) : ℂ)) • (polChannel M Δ_T lam ξ tpol r₀ *
      (polChannel M Δ_T lam ξ tpol r₀)ᴴ).toEuclideanLin u = (lamMax : ℂ) • u) :
    (polChannel M Δ_T lam ξ tpol r₀ * (polChannel M Δ_T lam ξ tpol r₀)ᴴ).toEuclideanLin u =
      (((2 * M + 1 : ℕ) : ℂ) * (lamMax : ℂ)) • u := by
  have hMne : ((2 * M + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have hsmul := congrArg (fun v : EuclideanSpace ℂ (Fin 3) ↦ ((2 * M + 1 : ℕ) : ℂ) • v) heig
  rw [smul_smul, one_div, mul_inv_cancel₀ hMne, one_smul, smul_smul] at hsmul; exact hsmul

private lemma norm_sq_conjTranspose_eigvec (M : ℕ) (Δ_T lam lamMax : ℝ) (ξ : ℂ) (tpol : ℕ)
    (r₀ : EuclideanSpace ℝ (Fin 3)) (u : EuclideanSpace ℂ (Fin 3)) (hu : ‖u‖ = 1)
    (heig : (1 / ((2 * M + 1 : ℕ) : ℂ)) • (polChannel M Δ_T lam ξ tpol r₀ *
      (polChannel M Δ_T lam ξ tpol r₀)ᴴ).toEuclideanLin u = (lamMax : ℂ) • u) :
    ‖(polChannel M Δ_T lam ξ tpol r₀)ᴴ.toEuclideanLin u‖ ^ 2 = ((2 * M + 1 : ℕ) : ℝ) * lamMax := by
  set H₀ := polChannel M Δ_T lam ξ tpol r₀
  rw [norm_sq_toEuclideanLin, Matrix.conjTranspose_conjTranspose]
  have hmulvec : (H₀ * H₀ᴴ) *ᵥ u = (((2 * M + 1 : ℕ) : ℂ) * (lamMax : ℂ)) • WithLp.ofLp u := by
    simpa [Matrix.toLpLin_apply] using
      congrArg WithLp.ofLp (gram_eigvec_scale M Δ_T lam lamMax ξ tpol r₀ u heig)
  have hu_norm : star (WithLp.ofLp u) ⬝ᵥ WithLp.ofLp u = (1 : ℂ) := by
    have hsq : ‖(1 : Matrix (Fin 3) (Fin 3) ℂ).toEuclideanLin u‖ ^ 2 = 1 := by simp [hu]
    rw [norm_sq_toEuclideanLin] at hsq
    simp only [Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mulVec] at hsq
    have hre : star (WithLp.ofLp u) ⬝ᵥ WithLp.ofLp u =
        ((∑ i : Fin 3, ‖u.ofLp i‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Pi.star_apply, mul_comm, Complex.star_def, Complex.mul_conj']; push_cast; rfl
    exact Complex.ext hsq (by rw [hre, Complex.ofReal_im, Complex.one_im])
  rw [hmulvec, dotProduct_smul, smul_eq_mul, hu_norm, mul_one]; simp

/-- The optimal transmit spatial filter
$\mathbf{w} = \frac{1}{\sqrt{(2M + 1)\lambda_{\max}}} \mathbf{H}_{\mathrm{pol}}^H(\mathbf{r}_0)
\mathbf{u}$ associated with a unit eigenvector $\mathbf{u}$ of
$\frac{1}{2M + 1}\mathbf{H}_{\mathrm{pol}}(\mathbf{r}_0)\mathbf{H}_{\mathrm{pol}}^H(\mathbf{r}_0)$
has unit norm $\|\mathbf{w}\| = 1$. -/
theorem norm_eq_one_of_eigvec (M : ℕ) (Δ_T lam lamMax : ℝ) (ξ : ℂ) (tpol : ℕ)
    (r₀ : EuclideanSpace ℝ (Fin 3)) (u : EuclideanSpace ℂ (Fin 3))
    (w : EuclideanSpace ℂ (Fin (2 * M + 1) × Fin tpol)) (hu : ‖u‖ = 1) (hlamMax : 0 < lamMax)
    (heig : (1 / ((2 * M + 1 : ℕ) : ℂ)) • (polChannel M Δ_T lam ξ tpol r₀ *
      (polChannel M Δ_T lam ξ tpol r₀)ᴴ).toEuclideanLin u = (lamMax : ℂ) • u)
    (hw : w = (1 / ((Real.sqrt (2 * M + 1) * Real.sqrt lamMax : ℝ) : ℂ)) •
      (polChannel M Δ_T lam ξ tpol r₀)ᴴ.toEuclideanLin u) : ‖w‖ = 1 := by
  have hcpos : 0 < Real.sqrt (2 * M + 1) * Real.sqrt lamMax := by positivity
  have hwsq : ‖w‖ ^ 2 = 1 := by
    rw [hw, norm_smul, mul_pow, one_div, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hcpos.le, inv_pow, sqrt_prod_sq M hlamMax,
      norm_sq_conjTranspose_eigvec M Δ_T lam lamMax ξ tpol r₀ u hu heig]
    exact inv_mul_cancel₀ (by positivity)
  nlinarith [norm_nonneg w]

/-- Received SNR at an arbitrary evaluation point $\mathbf{r}$ when transmitting with the
beamfocusing filter $\mathbf{w}$ matched to target point $\mathbf{r}_0$. -/
theorem receivedSNR_eq_of_eigvec (M : ℕ) (Δ_T lam Pbar sigmaSq lamMax : ℝ)
    (ξ : ℂ) (tpol : ℕ) (r₀ r : EuclideanSpace ℝ (Fin 3)) (u : EuclideanSpace ℂ (Fin 3))
    (w : EuclideanSpace ℂ (Fin (2 * M + 1) × Fin tpol)) (hlamMax : 0 < lamMax)
    (hw : w = (1 / ((Real.sqrt (2 * M + 1) * Real.sqrt lamMax : ℝ) : ℂ)) •
      (polChannel M Δ_T lam ξ tpol r₀)ᴴ.toEuclideanLin u) :
    receivedSNR M Δ_T lam Pbar sigmaSq ξ tpol w r =
      (Pbar / sigmaSq) * (star (WithLp.ofLp u) ⬝ᵥ
        ((polChannel M Δ_T lam ξ tpol r₀ * (polChannel M Δ_T lam ξ tpol r)ᴴ *
          polChannel M Δ_T lam ξ tpol r * (polChannel M Δ_T lam ξ tpol r₀)ᴴ) *ᵥ u)).re /
        (((2 * M + 1 : ℕ) : ℝ) ^ 2 * lamMax) := by
  set H := polChannel M Δ_T lam ξ tpol r
  set H₀ := polChannel M Δ_T lam ξ tpol r₀
  have hcpos : 0 < Real.sqrt (2 * M + 1) * Real.sqrt lamMax := by positivity
  rw [receivedSNR_eq_norm_sq, hw, map_smul, norm_smul, mul_pow, one_div, norm_inv,
    Complex.norm_real, Real.norm_of_nonneg hcpos.le, inv_pow, sqrt_prod_sq M hlamMax]
  have hlin : H.toEuclideanLin (H₀ᴴ.toEuclideanLin u) = (H * H₀ᴴ).toEuclideanLin u := by
    rw [Matrix.toLpLin_mul_same]; rfl
  rw [hlin, norm_sq_toEuclideanLin, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    ← Matrix.mul_assoc]; ring

/-- At the intended target location $\mathbf{r} = \mathbf{r}_0$, the optimal transmit spatial
filter achieves $\mathsf{SNR}(\mathbf{r}_0) = \frac{\bar{P} \lambda_{\max}}{\sigma^2}$. -/
theorem receivedSNR_at_target (M : ℕ) (Δ_T lam Pbar sigmaSq lamMax : ℝ)
    (ξ : ℂ) (tpol : ℕ) (r₀ : EuclideanSpace ℝ (Fin 3)) (u : EuclideanSpace ℂ (Fin 3))
    (w : EuclideanSpace ℂ (Fin (2 * M + 1) × Fin tpol)) (hu : ‖u‖ = 1) (hlamMax : 0 < lamMax)
    (heig : (1 / ((2 * M + 1 : ℕ) : ℂ)) • (polChannel M Δ_T lam ξ tpol r₀ *
      (polChannel M Δ_T lam ξ tpol r₀)ᴴ).toEuclideanLin u = (lamMax : ℂ) • u)
    (hw : w = (1 / ((Real.sqrt (2 * M + 1) * Real.sqrt lamMax : ℝ) : ℂ)) •
      (polChannel M Δ_T lam ξ tpol r₀)ᴴ.toEuclideanLin u) :
    receivedSNR M Δ_T lam Pbar sigmaSq ξ tpol w r₀ = Pbar * lamMax / sigmaSq := by
  set H₀ := polChannel M Δ_T lam ξ tpol r₀
  rw [receivedSNR_eq_of_eigvec M Δ_T lam Pbar sigmaSq lamMax ξ tpol r₀ r₀ u w hlamMax hw]
  have hprod : H₀ * H₀ᴴ * H₀ * H₀ᴴ = (H₀ * H₀ᴴ)ᴴ * (H₀ * H₀ᴴ) := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [hprod, ← norm_sq_toEuclideanLin, gram_eigvec_scale M Δ_T lam lamMax ξ tpol r₀ u heig,
    norm_smul, mul_pow, hu, one_pow, mul_one, norm_mul, Complex.norm_natCast, Complex.norm_real,
    Real.norm_of_nonneg hlamMax.le]
  have hMneR : ((2 * M + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have hlamNe : lamMax ≠ 0 := hlamMax.ne'
  field_simp

/-! ### Array Moments and Nice Polynomials -/

/-- Inverse-distance array moment
$s_M^{(k)} = \frac{1}{2M + 1} \sum_{m} \frac{1}{\|\mathbf{r}_0 - \mathbf{p}_m\|^k}$. -/
def arrayInvDistSum (M : ℕ) (Δ_T : ℝ) (r₀ : EuclideanSpace ℝ (Fin 3)) (k : ℕ) : ℝ :=
  (1 / ((2 * M + 1 : ℕ) : ℝ)) * ∑ m : Fin (2 * M + 1), 1 / ‖r₀ - ulaElementPos M Δ_T m‖ ^ k

theorem arrayInvDistSum_def (M : ℕ) (Δ_T : ℝ) (r₀ : EuclideanSpace ℝ (Fin 3)) (k : ℕ) :
    arrayInvDistSum M Δ_T r₀ k =
      (1 / ((2 * M + 1 : ℕ) : ℝ)) *
        ∑ m : Fin (2 * M + 1), 1 / ‖r₀ - ulaElementPos M Δ_T m‖ ^ k := rfl

@[simp] theorem arrayInvDistSum_zero (M : ℕ) (Δ_T : ℝ) (r₀ : EuclideanSpace ℝ (Fin 3)) :
    arrayInvDistSum M Δ_T r₀ 0 = 1 := by
  rw [arrayInvDistSum_def]
  simp only [pow_zero, div_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, one_div]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))

/-- Nonnegativity of `arrayInvDistSum`. -/
theorem arrayInvDistSum_nonneg (M : ℕ) (Δ_T : ℝ) (r₀ : EuclideanSpace ℝ (Fin 3)) (k : ℕ) :
    0 ≤ arrayInvDistSum M Δ_T r₀ k := by rw [arrayInvDistSum_def]; positivity

/-- Signed-offset array moment
$\bar{s}_M^{(k)} = \frac{1}{2M + 1} \sum_{m} \frac{y_m - y_0}
{\|\mathbf{r}_0 - \mathbf{p}_m\|^{k + 1}}$. -/
def arraySignedOffsetSum (M : ℕ) (Δ_T : ℝ) (r₀ : EuclideanSpace ℝ (Fin 3)) (k : ℕ) : ℝ :=
  (1 / ((2 * M + 1 : ℕ) : ℝ)) * ∑ m : Fin (2 * M + 1),
    (ulaElementPos M Δ_T m 1 - r₀ 1) / ‖r₀ - ulaElementPos M Δ_T m‖ ^ (k + 1)

theorem arraySignedOffsetSum_def (M : ℕ) (Δ_T : ℝ) (r₀ : EuclideanSpace ℝ (Fin 3)) (k : ℕ) :
    arraySignedOffsetSum M Δ_T r₀ k =
      (1 / ((2 * M + 1 : ℕ) : ℝ)) * ∑ m : Fin (2 * M + 1),
        (ulaElementPos M Δ_T m 1 - r₀ 1) / ‖r₀ - ulaElementPos M Δ_T m‖ ^ (k + 1) := rfl

@[simp] theorem arraySignedOffsetSum_zero_spacing_broadside (M : ℕ)
    {r₀ : EuclideanSpace ℝ (Fin 3)} (hr₀ : r₀ 1 = 0) (k : ℕ) :
    arraySignedOffsetSum M 0 r₀ k = 0 := by simp [arraySignedOffsetSum_def, hr₀]

/-- Predicate characterizing polynomials with all nonnegative real coefficients. -/
def IsNicePolynomial (P : Polynomial ℝ) : Prop := ∀ n : ℕ, 0 ≤ P.coeff n

theorem isNicePolynomial_def (P : Polynomial ℝ) :
    IsNicePolynomial P ↔ ∀ n : ℕ, 0 ≤ P.coeff n := Iff.rfl

@[simp] theorem isNicePolynomial_iff (P : Polynomial ℝ) :
    IsNicePolynomial P ↔ ∀ n : ℕ, 0 ≤ P.coeff n := Iff.rfl

/-- The zero polynomial has nonnegative coefficients. -/
theorem isNicePolynomial_zero : IsNicePolynomial 0 := fun n ↦ by simp

/-- The constant polynomial $1$ has nonnegative coefficients. -/
theorem isNicePolynomial_one : IsNicePolynomial 1 := fun n ↦ by
  rw [Polynomial.coeff_one]; split_ifs <;> norm_num

/-- A constant polynomial $C(c)$ with $c \ge 0$ has nonnegative coefficients. -/
theorem isNicePolynomial_C {c : ℝ} (hc : 0 ≤ c) : IsNicePolynomial (Polynomial.C c) := fun n ↦ by
  rw [Polynomial.coeff_C]; split_ifs <;> linarith

/-- The indeterminate polynomial $X$ has nonnegative coefficients. -/
theorem isNicePolynomial_X : IsNicePolynomial Polynomial.X := fun n ↦ by
  rw [Polynomial.coeff_X]; split_ifs <;> norm_num

/-- Sum of two polynomials with nonnegative coefficients. -/
theorem isNicePolynomial_add {P Q : Polynomial ℝ} (hP : IsNicePolynomial P)
    (hQ : IsNicePolynomial Q) : IsNicePolynomial (P + Q) := fun n ↦ by
  rw [Polynomial.coeff_add]; exact add_nonneg (hP n) (hQ n)

/-- Product of two polynomials with nonnegative coefficients. -/
theorem isNicePolynomial_mul {P Q : Polynomial ℝ} (hP : IsNicePolynomial P)
    (hQ : IsNicePolynomial Q) : IsNicePolynomial (P * Q) := fun n ↦ by
  rw [Polynomial.coeff_mul]; exact Finset.sum_nonneg fun ij _ ↦ mul_nonneg (hP ij.1) (hQ ij.2)

/-- Nonnegative scalar multiple of a polynomial with nonnegative coefficients. -/
theorem isNicePolynomial_smul {c : ℝ} (hc : 0 ≤ c) {P : Polynomial ℝ} (hP : IsNicePolynomial P) :
    IsNicePolynomial (c • P) := fun n ↦ by
  rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]; exact mul_nonneg hc (hP n)

/-- Natural-number power of a polynomial with nonnegative coefficients. -/
theorem isNicePolynomial_pow {P : Polynomial ℝ} (hP : IsNicePolynomial P) (k : ℕ) :
    IsNicePolynomial (P ^ k) := by
  induction k with
  | zero => exact isNicePolynomial_one
  | succ k ih => exact isNicePolynomial_mul ih hP

/-- Evaluation of a polynomial with nonnegative coefficients on $[0, \infty)$ is nonnegative. -/
theorem eval_nonneg_of_isNicePolynomial {P : Polynomial ℝ} (hP : IsNicePolynomial P)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ P.eval x := by
  rw [Polynomial.eval_eq_sum_range]
  exact Finset.sum_nonneg fun n _ ↦ mul_nonneg (hP n) (pow_nonneg hx n)

/-- Evaluation of a polynomial with nonnegative coefficients is monotone on $[0, \infty)$. -/
theorem eval_mono_of_isNicePolynomial {P : Polynomial ℝ} (hP : IsNicePolynomial P)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : P.eval x ≤ P.eval y := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy n) (hP n)

/-! ### Directional Derivatives Along a Line -/

private lemma norm_sq_add_smul (v a : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    ‖v + t • a‖ ^ 2 = ‖v‖ ^ 2 + 2 * t * inner ℝ a v + t ^ 2 * ‖a‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm v a, conj_trivial]; ring

private lemma hasDerivAt_norm_sq_add_smul (v a : EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt (fun t : ℝ ↦ ‖v + t • a‖ ^ 2) (2 * inner ℝ a v) 0 := by
  have hlin : HasDerivAt (fun t : ℝ ↦ 2 * inner ℝ a v * t) (2 * inner ℝ a v) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * inner ℝ a v)
  have hquad : HasDerivAt (fun t : ℝ ↦ ‖a‖ ^ 2 * t ^ 2) 0 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℝ)).const_mul (‖a‖ ^ 2)
  convert ((hasDerivAt_const (0 : ℝ) (‖v‖ ^ 2)).add hlin).add hquad using 1
  · ext t; rw [norm_sq_add_smul, Pi.add_apply, Pi.add_apply]; ring
  · ring

private lemma hasDerivAt_affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (c v : E) :
    HasDerivAt (fun t : ℝ ↦ c + t • v) v 0 := by
  simpa [Pi.add_def] using (hasDerivAt_const (0 : ℝ) c).add ((hasDerivAt_id (0 : ℝ)).smul_const v)

private lemma hasDerivAt_real_affine (c v : ℝ) : HasDerivAt (fun t : ℝ ↦ c + t * v) v 0 := by
  simpa [Pi.add_def, mul_comm] using
    (hasDerivAt_const (0 : ℝ) c).add ((hasDerivAt_id (0 : ℝ)).const_mul v)

private lemma hasDerivAt_matrix {f : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {f' : Matrix (Fin 3) (Fin 3) ℝ} {t₀ : ℝ}
    (h : ∀ i j : Fin 3, HasDerivAt (fun t ↦ f t i j) (f' i j) t₀) : HasDerivAt f f' t₀ := by
  have hpi : ContinuousLinearMap.toSpanSingleton ℝ (f' : Fin 3 → Fin 3 → ℝ) =
      ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun j ↦
        ContinuousLinearMap.toSpanSingleton ℝ (f' i j) := by ext i j; rfl
  change HasDerivAt (fun t : ℝ ↦ (f t : Fin 3 → Fin 3 → ℝ)) (f' : Fin 3 → Fin 3 → ℝ) t₀
  rw [hasDerivAt_iff_hasFDerivAt, hpi]
  exact hasFDerivAt_pi.mpr fun i ↦ hasFDerivAt_pi.mpr fun j ↦ (h i j).hasFDerivAt

/-- Directional derivative of the Euclidean distance $\|\mathbf{r} - \mathbf{p}\|$ along line
$\mathbf{r} + t\mathbf{a}$ at $t = 0$ for $\mathbf{r} \neq \mathbf{p}$. -/
theorem hasDerivAt_norm_sub_line (p r a : EuclideanSpace ℝ (Fin 3)) (hrp : r ≠ p) :
    HasDerivAt (fun t : ℝ ↦ ‖(r + t • a) - p‖) (inner ℝ a (r - p) / ‖r - p‖) 0 := by
  have hnorm : (fun t : ℝ ↦ ‖(r + t • a) - p‖) = fun t : ℝ ↦ Real.sqrt (‖(r - p) + t • a‖ ^ 2) := by
    ext t; rw [show (r + t • a) - p = (r - p) + t • a by abel, Real.sqrt_sq (norm_nonneg _)]
  rw [hnorm]
  have hne : ‖(r - p) + (0 : ℝ) • a‖ ^ 2 ≠ 0 := by simpa [sub_eq_zero] using hrp
  convert (hasDerivAt_norm_sq_add_smul (r - p) a).sqrt hne using 1
  simp only [zero_smul, add_zero, Real.sqrt_sq (norm_nonneg _)]; ring

/-- Directional derivative of the inverse-square normalized displacement
$\frac{\mathbf{r} - \mathbf{p}}{\|\mathbf{r} - \mathbf{p}\|^2}$ along $\mathbf{r} + t\mathbf{a}$
at $t = 0$ for $\mathbf{r} \neq \mathbf{p}$. -/
theorem hasDerivAt_inv_sq_smul_sub_line (p r a : EuclideanSpace ℝ (Fin 3)) (hrp : r ≠ p) :
    HasDerivAt (fun t : ℝ ↦ (‖(r + t • a) - p‖ ^ 2)⁻¹ • ((r + t • a) - p))
      ((‖r - p‖ ^ 2)⁻¹ • (1 - 2 • radialProjector p r).toEuclideanLin a) 0 := by
  have hsub : ∀ t : ℝ, (r + t • a) - p = (r - p) + t • a := fun t ↦ by abel
  simp_rw [hsub]
  have hne : ‖(r - p) + (0 : ℝ) • a‖ ^ 2 ≠ 0 := by simpa [sub_eq_zero] using hrp
  convert ((hasDerivAt_norm_sq_add_smul (r - p) a).inv hne).smul
    (hasDerivAt_affine (r - p) a) using 1
  ext i; fin_cases i <;>
    simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, Pi.inv_apply, zero_smul, add_zero,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply,
      Matrix.smul_apply, radialProjector_apply, inner_euclideanSpace_real,
      Fin.sum_univ_three] <;> norm_num <;> ring

/-- Directional derivative of the orthogonal complement projector $\mathbf{P}^\perp(\mathbf{r})$
along $\mathbf{r} + t\mathbf{a}$ at $t = 0$ for $\mathbf{r} \neq \mathbf{p}$. -/
theorem hasDerivAt_perpProjector_line (p r a : EuclideanSpace ℝ (Fin 3)) (hrp : r ≠ p) :
    HasDerivAt (fun t : ℝ ↦ perpProjector p (r + t • a))
      (-((‖r - p‖ ^ 2)⁻¹ •
        (Matrix.vecMulVec (WithLp.ofLp (r - p)) (WithLp.ofLp a) * perpProjector p r +
          perpProjector p r * Matrix.vecMulVec (WithLp.ofLp a) (WithLp.ofLp (r - p))))) 0 := by
  refine hasDerivAt_matrix fun i j ↦ ?_
  have hsub : ∀ t : ℝ, (r + t • a) - p = (r - p) + t • a := fun t ↦ by abel
  have hnum : HasDerivAt (fun t : ℝ ↦ ((r - p) i + t * a i) * ((r - p) j + t * a j))
      (a i * (r - p) j + (r - p) i * a j) 0 := by
    convert (hasDerivAt_real_affine ((r - p) i) (a i)).mul
      (hasDerivAt_real_affine ((r - p) j) (a j)) using 1; ring
  have hne : ‖(r - p) + (0 : ℝ) • a‖ ^ 2 ≠ 0 := by simpa [sub_eq_zero] using hrp
  have hd0 : ‖r - p‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hrp)
  convert ((hnum.div (hasDerivAt_norm_sq_add_smul (r - p) a) hne).const_sub
    (if i = j then (1 : ℝ) else 0)) using 1
  · ext t; simp only [Pi.div_apply, perpProjector_apply, hsub, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]
  · fin_cases i <;> fin_cases j <;>
      simp only [Matrix.neg_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply,
        Matrix.vecMulVec_apply, perpProjector_apply, smul_eq_mul, zero_smul, add_zero,
        inner_euclideanSpace_real, Fin.sum_univ_three] <;> norm_num <;> field_simp <;> ring

/-- Directional derivative of the scalar Green's function $h(\mathbf{r})$ along line
$\mathbf{r} + t\mathbf{a}$ at $t = 0$ for $\mathbf{r} \neq \mathbf{p}$. -/
theorem hasDerivAt_greenScalar_line (ξ : ℂ) (lam : ℝ) (p r a : EuclideanSpace ℝ (Fin 3))
    (hrp : r ≠ p) :
    HasDerivAt (fun t : ℝ ↦ greenScalar ξ lam p (r + t • a))
      (-(1 + Complex.I * ((2 * Real.pi / lam * ‖r - p‖ : ℝ) : ℂ)) *
        ((inner ℝ a (r - p) / ‖r - p‖ ^ 2 : ℝ) : ℂ) * greenScalar ξ lam p r) 0 := by
  have hd : HasDerivAt (fun t : ℝ ↦ (‖(r + t • a) - p‖ : ℂ))
      ((inner ℝ a (r - p) / ‖r - p‖ : ℝ) : ℂ) 0 := (hasDerivAt_norm_sub_line p r a hrp).ofReal_comp
  have hne : ((‖(r + (0 : ℝ) • a) - p‖ : ℝ) : ℂ) ≠ 0 := by simp [sub_eq_zero, hrp]
  have hprod := ((hd.inv hne).mul
    (hd.const_mul (-Complex.I * ((2 * Real.pi / lam : ℝ) : ℂ))).cexp).const_mul (ξ / (lam : ℂ))
  convert hprod using 1
  · ext t; simp only [Pi.mul_apply, Pi.inv_apply, greenScalar_def, one_div]; ring
  · have hnorm : ((‖r - p‖ : ℝ) : ℂ) ≠ 0 := by simp [sub_eq_zero, hrp]
    simp only [Pi.inv_apply, zero_smul, add_zero, greenScalar_def]; push_cast; field_simp; ring

end Papers.arxiv_2502_07318
