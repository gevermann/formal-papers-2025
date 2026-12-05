module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nan Qi, Haoxuan Liu, Theodoros A. Tsiftsis, Alexandros-Apostolos A. Boulogeorgos, Fuhui Zhou,
Shi Jin, and Qihui Wu, "Coalition Formation for Heterogeneous Federated Learning Enabled Channel
Estimation in RIS-assisted Cell-free MIMO", arXiv:2502.05538 (v1),
https://arxiv.org/abs/2502.05538. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.InformationTheory.ChannelCapacity.ArrayChannel.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# RIS-Assisted Cell-Free MIMO Channel Model and Cascaded Signal Factorization

This module formalizes Section II and Section II-A (Equations (1)–(4)) of Nan Qi, Haoxuan Liu,
Theodoros A. Tsiftsis, Alexandros-Apostolos A. Boulogeorgos, Fuhui Zhou, Shi Jin, and Qihui Wu,
*Coalition Formation for Heterogeneous Federated Learning Enabled Channel Estimation in
RIS-assisted Cell-free MIMO* (`arXiv:2502.05538v1`), built on the canonical RIS and UPA array
carriers in `PaperLib.InformationTheory.ArrayChannel.Defs`.

## Main declarations

- **RIS phase-shift carriers (recalled from `InformationTheory.phaseShiftDiag`)**: `risPhase`,
  `risPhaseVec`, `risPhaseMatrix`, together with unit-modulus, diagonal, and unitarity lemmas
  (`norm_risPhase`, `norm_risPhaseVec`, `conjTranspose_risPhaseMatrix`,
  `conjTranspose_mul_risPhaseMatrix`, `risPhaseMatrix_mul_conjTranspose`).
- **Uniform planar array (UPA) steering vector (Eq. (2), built on
  `InformationTheory.steeringVector` / `upaResponse`)**: `upaPhaseFactor1`, `upaPhaseFactor2`,
  `upaSteeringVec`, `upaSteeringVec_eq_upaResponse`, half-wavelength antenna spacing
  specializations (`upaPhaseFactor1_half_wavelength`, `upaPhaseFactor2_half_wavelength`), and
  exact $L^2$ normalization (`norm_upaSteeringVec`, `sum_norm_sq_upaSteeringVec`,
  `sum_star_mul_upaSteeringVec`).
- **Saleh–Valenzuela channel models (Eqs. (1) & (3))**: `svBsRisChannel`, `svRisUeChannel`,
  and entrywise/linearity lemmas.
- **Cascaded channel and downlink received signal factorization (Eq. (4))**:
  `stackedBeamforming`, `stackedBsRisChannel`, `cascadedChannelBs`, `cascadedChannel`,
  `receivedSignalDirect`, `receivedSignalCascaded`, `bsSignal_eq_cascaded`, and
  `receivedSignalDirect_eq_receivedSignalCascaded`.
- **Table II intended-domain instantiations**: `sum_norm_sq_upaSteeringVec_table2` and
  `table2_sv_receivedSignal_eq_cascaded` ($B = 4$ BSs, $N_t = 4 \times 4 = 16$ BS antennas,
  $N = 8 \times 8 = 64$ RIS elements, $d = \lambda / 2$).

## Source correspondence

- `single_col.tex` (`arXiv:2502.05538v1`):
  Section II (`\mathbf{F}_k`, `\boldsymbol{\Phi}`, line 200), Section II-A, Equations (1)–(4)
  (`\mathbf{G}_b`, `\mathbf{a}(\vartheta, \psi)`, `\mathbf{v}_k^H`, `y_k`,
  `\label{received signal}`, lines 201–246), and Section IV, Table II (`\label{NNparameters}`,
  lines 503–537).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_05538

open Complex Matrix PaperLib
open scoped BigOperators

/-! ### 1. RIS Phase-Shift Vector and Diagonal Unitary Matrix -/

/-- Complex unit-modulus phase shift $e^{j\theta}$ of a single RIS reflecting element. -/
def risPhase (θ : ℝ) : ℂ :=
  Complex.exp (Complex.I * ↑θ)

/-- Definitional expansion of `risPhase`. -/
lemma risPhase_def (θ : ℝ) : risPhase θ = Complex.exp (Complex.I * ↑θ) := by rfl

/-- Row/diagonal vector $\boldsymbol{\phi} = [e^{j\theta_1}, \dots, e^{j\theta_N}]$ of RIS phase
shifts (Section II, line 200 & line 245). -/
def risPhaseVec {n : Type*} (θ : n → ℝ) : n → ℂ :=
  fun i ↦ risPhase (θ i)

/-- Definitional expansion of `risPhaseVec`. -/
lemma risPhaseVec_def {n : Type*} (θ : n → ℝ) :
    risPhaseVec θ = fun i ↦ risPhase (θ i) := by rfl

@[simp, grind =]
lemma risPhaseVec_apply {n : Type*} (θ : n → ℝ) (i : n) :
    risPhaseVec θ i = risPhase (θ i) := by rfl

/-- Diagonal RIS phase-shift matrix
$\boldsymbol{\Phi} = \mathrm{diag}(e^{j\theta_1}, \dots, e^{j\theta_N}) \in \mathbb{C}^{N \times N}$
(Section II, line 200), recalling the canonical `InformationTheory.phaseShiftDiag`. -/
abbrev risPhaseMatrix {n : Type*} [DecidableEq n] (θ : n → ℝ) : Matrix n n ℂ :=
  InformationTheory.phaseShiftDiag θ

/-- Definitional expansion of `risPhaseMatrix` as a diagonal matrix of `risPhaseVec`. -/
lemma risPhaseMatrix_def {n : Type*} [DecidableEq n] (θ : n → ℝ) :
    risPhaseMatrix θ = Matrix.diagonal (risPhaseVec θ) := by
  rw [risPhaseMatrix, InformationTheory.phaseShiftDiag_def]
  rfl

/-- Diagonal entry of `risPhaseMatrix`
(recalled from `InformationTheory.phaseShiftDiag_apply_self`). -/
lemma risPhaseMatrix_apply_same {n : Type*} [DecidableEq n] (θ : n → ℝ) (i : n) :
    risPhaseMatrix θ i i = risPhase (θ i) :=
  InformationTheory.phaseShiftDiag_apply_self θ i

@[simp, grind =]
lemma diag_risPhaseMatrix {n : Type*} [DecidableEq n] (θ : n → ℝ) :
    Matrix.diag (risPhaseMatrix θ) = risPhaseVec θ := by
  ext i
  exact InformationTheory.phaseShiftDiag_apply_self θ i

/-- Every RIS element phase shift $e^{j\theta}$ has unit complex modulus. -/
@[simp, grind =]
lemma norm_risPhase (θ : ℝ) : ‖risPhase θ‖ = 1 := by
  rw [risPhase_def, mul_comm]
  exact Complex.norm_exp_ofReal_mul_I θ

/-- Every entry of the RIS phase vector $\boldsymbol{\phi}$ has unit modulus. -/
lemma norm_risPhaseVec {n : Type*} (θ : n → ℝ) (i : n) :
    ‖risPhaseVec θ i‖ = 1 :=
  norm_risPhase (θ i)

/-- Every RIS phase shift $e^{j\theta}$ is nonzero. -/
lemma risPhase_ne_zero (θ : ℝ) : risPhase θ ≠ 0 :=
  Complex.exp_ne_zero _

/-- The complex conjugate of $e^{j\theta}$ is $e^{-j\theta}$. -/
lemma star_risPhase (θ : ℝ) : star (risPhase θ) = risPhase (-θ) := by
  simp [risPhase, ← Complex.exp_conj]

/-- Pointwise unitarity $e^{-j\theta} e^{j\theta} = 1$ of an RIS phase shift. -/
lemma star_mul_risPhase (θ : ℝ) : star (risPhase θ) * risPhase θ = 1 := by
  rw [star_risPhase, risPhase, risPhase, ← Complex.exp_add]
  have h : Complex.I * (↑(-θ) : ℂ) + Complex.I * (↑θ : ℂ) = 0 := by
    push_cast
    ring
  rw [h, Complex.exp_zero]

/-- Pointwise unitarity $e^{j\theta} e^{-j\theta} = 1$ of an RIS phase shift. -/
lemma risPhase_mul_star (θ : ℝ) : risPhase θ * star (risPhase θ) = 1 := by
  rw [mul_comm, star_mul_risPhase]

/-- The RIS phase-shift matrix $\boldsymbol{\Phi}$ is symmetric
($\boldsymbol{\Phi}^T = \boldsymbol{\Phi}$). -/
@[simp, grind =]
lemma transpose_risPhaseMatrix {n : Type*} [DecidableEq n] (θ : n → ℝ) :
    (risPhaseMatrix θ).transpose = risPhaseMatrix θ := by
  rw [risPhaseMatrix_def, Matrix.diagonal_transpose]

/-- The conjugate transpose of $\boldsymbol{\Phi}(\theta)$ is $\boldsymbol{\Phi}(-\theta)$
(recalled from `InformationTheory.phaseShiftDiag_conjTranspose`). -/
lemma conjTranspose_risPhaseMatrix {n : Type*} [DecidableEq n] (θ : n → ℝ) :
    (risPhaseMatrix θ).conjTranspose = risPhaseMatrix (-θ) :=
  InformationTheory.phaseShiftDiag_conjTranspose θ

/-- Unitarity of the RIS phase-shift matrix:
$\boldsymbol{\Phi}^H \boldsymbol{\Phi} = \mathbf{I}_N$
(recalled from `InformationTheory.IsUnimodularDiag.conjTranspose_mul`). -/
@[simp, grind =]
theorem conjTranspose_mul_risPhaseMatrix {n : Type*} [Fintype n] [DecidableEq n] (θ : n → ℝ) :
    (risPhaseMatrix θ).conjTranspose * risPhaseMatrix θ = 1 :=
  (InformationTheory.isUnimodularDiag_phaseShiftDiag θ).conjTranspose_mul

/-- Unitarity of the RIS phase-shift matrix:
$\boldsymbol{\Phi} \boldsymbol{\Phi}^H = \mathbf{I}_N$
(recalled from `InformationTheory.IsUnimodularDiag.mul_conjTranspose`). -/
@[simp, grind =]
theorem risPhaseMatrix_mul_conjTranspose {n : Type*} [Fintype n] [DecidableEq n] (θ : n → ℝ) :
    risPhaseMatrix θ * (risPhaseMatrix θ).conjTranspose = 1 :=
  (InformationTheory.isUnimodularDiag_phaseShiftDiag θ).mul_conjTranspose

/-! ### 2. Uniform Planar Array (UPA) Normalized Steering Vector (Equation (2)) -/

/-- First 1D Kronecker factor $e^{-j 2\pi d \cos(\psi) n_1 / \lambda}$ of the UPA array steering
vector in Equation (2) (Section II-A, line 214), defined via the canonical
`InformationTheory.steeringVector`. -/
def upaPhaseFactor1 (N₁ : ℕ) (d wavelength ψ : ℝ) : Fin N₁ → ℂ :=
  InformationTheory.steeringVector (2 * d / wavelength * Real.cos ψ) N₁

/-- Definitional expansion of `upaPhaseFactor1` in terms of `InformationTheory.steeringVector`. -/
lemma upaPhaseFactor1_def (N₁ : ℕ) (d wavelength ψ : ℝ) :
    upaPhaseFactor1 N₁ d wavelength ψ =
      InformationTheory.steeringVector (2 * d / wavelength * Real.cos ψ) N₁ := by rfl

/-- Explicit exponential formula for `upaPhaseFactor1` matching Equation (2) (line 214). -/
lemma upaPhaseFactor1_apply (N₁ : ℕ) (d wavelength ψ : ℝ) (i₁ : Fin N₁) :
    upaPhaseFactor1 N₁ d wavelength ψ i₁ =
      Complex.exp (↑(-2 * Real.pi * d * Real.cos ψ * (i₁.val : ℝ) / wavelength) * Complex.I) := by
  rw [upaPhaseFactor1_def, InformationTheory.steeringVector_apply]
  congr 1
  push_cast
  ring

/-- Second 1D Kronecker factor $e^{-j 2\pi d \sin(\psi) \cos(\vartheta) n_2 / \lambda}$ of the UPA
array steering vector in Equation (2) (Section II-A, line 214), defined via the canonical
`InformationTheory.steeringVector`. -/
def upaPhaseFactor2 (N₂ : ℕ) (d wavelength θ ψ : ℝ) : Fin N₂ → ℂ :=
  InformationTheory.steeringVector (2 * d / wavelength * Real.cos θ * Real.sin ψ) N₂

/-- Definitional expansion of `upaPhaseFactor2` in terms of `InformationTheory.steeringVector`. -/
lemma upaPhaseFactor2_def (N₂ : ℕ) (d wavelength θ ψ : ℝ) :
    upaPhaseFactor2 N₂ d wavelength θ ψ =
      InformationTheory.steeringVector (2 * d / wavelength * Real.cos θ * Real.sin ψ) N₂ := by rfl

/-- Explicit exponential formula for `upaPhaseFactor2` matching Equation (2) (line 214). -/
lemma upaPhaseFactor2_apply (N₂ : ℕ) (d wavelength θ ψ : ℝ) (i₂ : Fin N₂) :
    upaPhaseFactor2 N₂ d wavelength θ ψ i₂ =
      Complex.exp
        (↑(-2 * Real.pi * d * Real.sin ψ * Real.cos θ * (i₂.val : ℝ) / wavelength) *
          Complex.I) := by
  rw [upaPhaseFactor2_def, InformationTheory.steeringVector_apply]
  congr 1
  push_cast
  ring

/-- Normalized uniform planar array (UPA) steering vector $\mathbf{a}(\vartheta, \psi)$ for an
$N_1 \times N_2$ array ($N = N_1 N_2$) from Equation (2) (Section II-A, lines 211–217):
$$\mathbf{a}(\vartheta, \psi) = \frac{1}{\sqrt{N}}
  \left[e^{-j 2\pi d \cos(\psi) \mathbf{n}_1 / \lambda}\right] \otimes
  \left[e^{-j 2\pi d \sin(\psi) \cos(\vartheta) \mathbf{n}_2 / \lambda}\right],$$
built directly from the canonical `InformationTheory.steeringVector` factors. -/
def upaSteeringVec (N₁ N₂ : ℕ) (d wavelength θ ψ : ℝ) (p : Fin N₁ × Fin N₂) : ℂ :=
  ((1 / Real.sqrt ((N₁ : ℝ) * (N₂ : ℝ)) : ℝ) : ℂ) *
    (upaPhaseFactor1 N₁ d wavelength ψ p.1 * upaPhaseFactor2 N₂ d wavelength θ ψ p.2)

/-- Definitional expansion of `upaSteeringVec`. -/
lemma upaSteeringVec_def (N₁ N₂ : ℕ) (d wavelength θ ψ : ℝ) (p : Fin N₁ × Fin N₂) :
    upaSteeringVec N₁ N₂ d wavelength θ ψ p =
      ((1 / Real.sqrt ((N₁ : ℝ) * (N₂ : ℝ)) : ℝ) : ℂ) *
        (upaPhaseFactor1 N₁ d wavelength ψ p.1 * upaPhaseFactor2 N₂ d wavelength θ ψ p.2) := by
  rfl

/-- Equivalence between `upaSteeringVec` (Equation (2)) and the $1/\sqrt{N_1 N_2}$-normalized
canonical `InformationTheory.upaResponse` (with axis order `(p.2, p.1)`). -/
lemma upaSteeringVec_eq_upaResponse (N₁ N₂ : ℕ) (d wavelength θ ψ : ℝ) (p : Fin N₁ × Fin N₂) :
    upaSteeringVec N₁ N₂ d wavelength θ ψ p =
      ((1 / Real.sqrt ((N₁ : ℝ) * (N₂ : ℝ)) : ℝ) : ℂ) *
        InformationTheory.upaResponse d wavelength θ ψ N₂ N₁ (p.2, p.1) := by
  rw [upaSteeringVec_def, upaPhaseFactor1_def, upaPhaseFactor2_def,
    InformationTheory.upaResponse_apply, mul_comm (InformationTheory.steeringVector _ N₁ p.1)]

@[simp, grind =]
lemma norm_upaPhaseFactor1 (N₁ : ℕ) (d wavelength ψ : ℝ) (i₁ : Fin N₁) :
    ‖upaPhaseFactor1 N₁ d wavelength ψ i₁‖ = 1 :=
  InformationTheory.norm_steeringVector _ N₁ i₁

@[simp, grind =]
lemma norm_upaPhaseFactor2 (N₂ : ℕ) (d wavelength θ ψ : ℝ) (i₂ : Fin N₂) :
    ‖upaPhaseFactor2 N₂ d wavelength θ ψ i₂‖ = 1 :=
  InformationTheory.norm_steeringVector _ N₂ i₂

@[simp, grind =]
lemma upaPhaseFactor1_zero {N₁ : ℕ} [NeZero N₁] (d wavelength ψ : ℝ) :
    upaPhaseFactor1 N₁ d wavelength ψ 0 = 1 :=
  InformationTheory.steeringVector_apply_zero _ N₁

@[simp, grind =]
lemma upaPhaseFactor2_zero {N₂ : ℕ} [NeZero N₂] (d wavelength θ ψ : ℝ) :
    upaPhaseFactor2 N₂ d wavelength θ ψ 0 = 1 :=
  InformationTheory.steeringVector_apply_zero _ N₂

/-- At the origin element $(0, 0)$ of the planar array, the steering vector entry equals
$1 / \sqrt{N_1 N_2}$. -/
@[simp, grind =]
lemma upaSteeringVec_zero_zero {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (d wavelength θ ψ : ℝ) :
    upaSteeringVec N₁ N₂ d wavelength θ ψ (0, 0) =
      ((1 / Real.sqrt ((N₁ : ℝ) * (N₂ : ℝ)) : ℝ) : ℂ) := by
  simp [upaSteeringVec]

/-- Product of the two 1D UPA Kronecker phase factors as a single complex exponential. -/
lemma upaPhaseFactor1_mul_upaPhaseFactor2 {N₁ N₂ : ℕ} (d wavelength θ ψ : ℝ)
    (i₁ : Fin N₁) (i₂ : Fin N₂) :
    upaPhaseFactor1 N₁ d wavelength ψ i₁ * upaPhaseFactor2 N₂ d wavelength θ ψ i₂ =
      Complex.exp
        (↑(-2 * Real.pi * d *
            (Real.cos ψ * (i₁.val : ℝ) + Real.sin ψ * Real.cos θ * (i₂.val : ℝ)) / wavelength) *
          Complex.I) := by
  rw [upaPhaseFactor1_apply, upaPhaseFactor2_apply, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Specialization of `upaPhaseFactor1` to standard half-wavelength spacing $d = \lambda / 2$
(Section II-A, line 217). -/
lemma upaPhaseFactor1_half_wavelength {N₁ : ℕ} {wavelength : ℝ} (hw : wavelength ≠ 0)
    (ψ : ℝ) (i₁ : Fin N₁) :
    upaPhaseFactor1 N₁ (wavelength / 2) wavelength ψ i₁ =
      Complex.exp (↑(-Real.pi * Real.cos ψ * (i₁.val : ℝ)) * Complex.I) := by
  rw [upaPhaseFactor1_apply]
  congr 2
  have h : -2 * Real.pi * (wavelength / 2) * Real.cos ψ * (i₁.val : ℝ) / wavelength =
      -Real.pi * Real.cos ψ * (i₁.val : ℝ) := by
    field_simp [hw]
  exact congrArg Complex.ofReal h

/-- Specialization of `upaPhaseFactor2` to standard half-wavelength spacing $d = \lambda / 2$
(Section II-A, line 217). -/
lemma upaPhaseFactor2_half_wavelength {N₂ : ℕ} {wavelength : ℝ} (hw : wavelength ≠ 0)
    (θ ψ : ℝ) (i₂ : Fin N₂) :
    upaPhaseFactor2 N₂ (wavelength / 2) wavelength θ ψ i₂ =
      Complex.exp (↑(-Real.pi * Real.sin ψ * Real.cos θ * (i₂.val : ℝ)) * Complex.I) := by
  rw [upaPhaseFactor2_apply]
  congr 2
  have h : -2 * Real.pi * (wavelength / 2) * Real.sin ψ * Real.cos θ * (i₂.val : ℝ) / wavelength =
      -Real.pi * Real.sin ψ * Real.cos θ * (i₂.val : ℝ) := by
    field_simp [hw]
  exact congrArg Complex.ofReal h

/-- Every coordinate of the UPA steering vector $\mathbf{a}(\vartheta, \psi)$ has modulus
$1 / \sqrt{N_1 N_2}$. -/
@[simp, grind =]
lemma norm_upaSteeringVec (N₁ N₂ : ℕ) (d wavelength θ ψ : ℝ) (p : Fin N₁ × Fin N₂) :
    ‖upaSteeringVec N₁ N₂ d wavelength θ ψ p‖ = 1 / Real.sqrt ((N₁ : ℝ) * (N₂ : ℝ)) := by
  rw [upaSteeringVec_eq_upaResponse, norm_mul, InformationTheory.norm_upaResponse, mul_one,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- The UPA steering vector $\mathbf{a}(\vartheta, \psi)$ in Equation (2) is unit-normalized in
$L^2$: $\sum_{p \in \mathrm{Fin}\,N_1 \times \mathrm{Fin}\,N_2} |a_p(\vartheta, \psi)|^2 = 1$
whenever $N_1, N_2 > 0$. -/
theorem sum_norm_sq_upaSteeringVec {N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (d wavelength θ ψ : ℝ) :
    ∑ p : Fin N₁ × Fin N₂, ‖upaSteeringVec N₁ N₂ d wavelength θ ψ p‖ ^ 2 = 1 := by
  have hprod_pos : (0 : ℝ) < (N₁ : ℝ) * (N₂ : ℝ) := by positivity
  simp only [norm_upaSteeringVec, one_div, inv_pow, Real.sq_sqrt hprod_pos.le,
    Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_mul]
  exact mul_inv_cancel₀ hprod_pos.ne'

/-- Hermitian inner-product normalization
$\mathbf{a}(\vartheta, \psi)^H \mathbf{a}(\vartheta, \psi) = 1$
of the UPA steering vector in Equation (2). -/
theorem sum_star_mul_upaSteeringVec {N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (d wavelength θ ψ : ℝ) :
    ∑ p : Fin N₁ × Fin N₂,
      star (upaSteeringVec N₁ N₂ d wavelength θ ψ p) *
        upaSteeringVec N₁ N₂ d wavelength θ ψ p = 1 := by
  have hterm : ∀ p : Fin N₁ × Fin N₂,
      star (upaSteeringVec N₁ N₂ d wavelength θ ψ p) *
        upaSteeringVec N₁ N₂ d wavelength θ ψ p =
      ((‖upaSteeringVec N₁ N₂ d wavelength θ ψ p‖ ^ 2 : ℝ) : ℂ) := by
    intro p
    rw [mul_comm, RCLike.star_def, Complex.mul_conj']
    norm_cast
  simp_rw [hterm, ← Complex.ofReal_sum, sum_norm_sq_upaSteeringVec hN₁ hN₂, Complex.ofReal_one]

/-! ### 3. Saleh–Valenzuela BS-to-RIS and RIS-to-UE Channel Matrices (Equations (1) and (3)) -/

/-- Saleh–Valenzuela BS-to-RIS channel matrix $\mathbf{G}_b \in \mathbb{C}^{N \times N_t}$
(Equation (1), Section II-A, lines 203–209):
$$\mathbf{G}_b = \sqrt{\frac{N_t N}{L_G}} \sum_{l_1=1}^{L_G}
  \alpha_{l_1}^G \mathbf{a}(\vartheta_{l_1}^{G_{\mathrm{r}}}, \psi_{l_1}^{G_{\mathrm{r}}})
  \mathbf{u}_b(\vartheta_{l_1}^{G_{\mathrm{t}}}, \psi_{l_1}^{G_{\mathrm{t}}})^T.$$ -/
def svBsRisChannel {n nt lg : Type*} [Fintype n] [Fintype nt] [Fintype lg]
    (α : lg → ℂ) (a : lg → n → ℂ) (u : lg → nt → ℂ) : Matrix n nt ℂ :=
  ((Real.sqrt
      (((Fintype.card nt : ℝ) * (Fintype.card n : ℝ)) / (Fintype.card lg : ℝ)) : ℝ) : ℂ) •
    ∑ l : lg, α l • Matrix.vecMulVec (a l) (u l)

/-- Definitional expansion of `svBsRisChannel`. -/
lemma svBsRisChannel_def {n nt lg : Type*} [Fintype n] [Fintype nt] [Fintype lg]
    (α : lg → ℂ) (a : lg → n → ℂ) (u : lg → nt → ℂ) :
    svBsRisChannel α a u =
      ((Real.sqrt
          (((Fintype.card nt : ℝ) * (Fintype.card n : ℝ)) / (Fintype.card lg : ℝ)) : ℝ) : ℂ) •
        ∑ l : lg, α l • Matrix.vecMulVec (a l) (u l) := by rfl

/-- Entrywise formula for the Saleh–Valenzuela BS-to-RIS channel matrix $\mathbf{G}_b$. -/
@[simp, grind =]
lemma svBsRisChannel_apply {n nt lg : Type*} [Fintype n] [Fintype nt] [Fintype lg]
    (α : lg → ℂ) (a : lg → n → ℂ) (u : lg → nt → ℂ) (i : n) (j : nt) :
    svBsRisChannel α a u i j =
      ((Real.sqrt
          (((Fintype.card nt : ℝ) * (Fintype.card n : ℝ)) / (Fintype.card lg : ℝ)) : ℝ) : ℂ) *
        ∑ l : lg, α l * (a l i * u l j) := by
  simp [svBsRisChannel, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- Saleh–Valenzuela RIS-to-UE channel vector $\mathbf{v}_k^H \in \mathbb{C}^{1 \times N}$
(Equation (3), Section II-A, lines 221–227):
$$\mathbf{v}_k^H = \sqrt{\frac{N}{L_k}} \sum_{l_2=1}^{L_k}
  \alpha_{l_2}^k \mathbf{a}(\vartheta_{l_2}^k, \psi_{l_2}^k)^T.$$ -/
def svRisUeChannel {n lk : Type*} [Fintype n] [Fintype lk]
    (α : lk → ℂ) (a : lk → n → ℂ) : n → ℂ :=
  fun i ↦
    ((Real.sqrt ((Fintype.card n : ℝ) / (Fintype.card lk : ℝ)) : ℝ) : ℂ) *
      ∑ l : lk, α l * a l i

/-- Definitional expansion of `svRisUeChannel`. -/
lemma svRisUeChannel_def {n lk : Type*} [Fintype n] [Fintype lk]
    (α : lk → ℂ) (a : lk → n → ℂ) :
    svRisUeChannel α a =
      fun i ↦
        ((Real.sqrt ((Fintype.card n : ℝ) / (Fintype.card lk : ℝ)) : ℝ) : ℂ) *
          ∑ l : lk, α l * a l i := by rfl

@[simp, grind =]
lemma svRisUeChannel_apply {n lk : Type*} [Fintype n] [Fintype lk]
    (α : lk → ℂ) (a : lk → n → ℂ) (i : n) :
    svRisUeChannel α a i =
      ((Real.sqrt ((Fintype.card n : ℝ) / (Fintype.card lk : ℝ)) : ℝ) : ℂ) *
        ∑ l : lk, α l * a l i := by rfl

/-! ### 4. Cascaded Channel Matrix and Downlink Received Signal Factorization (Equation (4)) -/

/-- Stacked cell-free beamforming vector
$\mathbf{F}_k = [\mathbf{f}_{1,k}, \dots, \mathbf{f}_{B,k}]^T \in
\mathbb{C}^{(N_t \times B) \times 1}$ serving UE $k$ across all $B$ base stations (Section II,
line 200). -/
def stackedBeamforming {B nt : Type*} (f : B → nt → ℂ) : B × nt → ℂ :=
  fun bj ↦ f bj.1 bj.2

/-- Definitional expansion of `stackedBeamforming`. -/
lemma stackedBeamforming_def {B nt : Type*} (f : B → nt → ℂ) :
    stackedBeamforming f = fun bj ↦ f bj.1 bj.2 := by rfl

@[simp, grind =]
lemma stackedBeamforming_apply {B nt : Type*} (f : B → nt → ℂ) (b : B) (j : nt) :
    stackedBeamforming f (b, j) = f b j := by rfl

/-- Horizontally concatenated BS-to-RIS channel matrix
$\mathbf{G} = [\mathbf{G}_1, \dots, \mathbf{G}_B] \in \mathbb{C}^{N \times (N_t \times B)}$
(Section II-A, line 245). -/
def stackedBsRisChannel {B n nt : Type*} (G : B → Matrix n nt ℂ) : Matrix n (B × nt) ℂ :=
  fun i bj ↦ G bj.1 i bj.2

/-- Definitional expansion of `stackedBsRisChannel`. -/
lemma stackedBsRisChannel_def {B n nt : Type*} (G : B → Matrix n nt ℂ) :
    stackedBsRisChannel G = fun i bj ↦ G bj.1 i bj.2 := by rfl

@[simp, grind =]
lemma stackedBsRisChannel_apply {B n nt : Type*} (G : B → Matrix n nt ℂ)
    (i : n) (b : B) (j : nt) :
    stackedBsRisChannel G i (b, j) = G b i j := by rfl

/-- Per-BS cascaded channel matrix
$\mathbf{h}_{b,k} = \mathrm{diag}(\mathbf{v}_k^H) \mathbf{G}_b \in \mathbb{C}^{N \times N_t}$
between BS $b$ and UE $k$ via the RIS (Sections II-A, II-B, III-A, lines 245, 253, 260, 319). -/
def cascadedChannelBs {n nt : Type*} [Fintype n] [DecidableEq n]
    (vH : n → ℂ) (Gb : Matrix n nt ℂ) : Matrix n nt ℂ :=
  Matrix.diagonal vH * Gb

/-- Definitional expansion of `cascadedChannelBs`. -/
lemma cascadedChannelBs_def {n nt : Type*} [Fintype n] [DecidableEq n]
    (vH : n → ℂ) (Gb : Matrix n nt ℂ) :
    cascadedChannelBs vH Gb = Matrix.diagonal vH * Gb := by rfl

@[simp, grind =]
lemma cascadedChannelBs_apply {n nt : Type*} [Fintype n] [DecidableEq n]
    (vH : n → ℂ) (Gb : Matrix n nt ℂ) (i : n) (j : nt) :
    cascadedChannelBs vH Gb i j = vH i * Gb i j := by
  simp [cascadedChannelBs]

/-- Stacked cell-free cascaded channel matrix
$\mathbf{h}_k = \mathrm{diag}(\mathbf{v}_k^H) \mathbf{G} \in \mathbb{C}^{N \times (N_t \times B)}$
between all $B$ BSs and UE $k$ (Section II-A, Equation (4), line 245). -/
def cascadedChannel {B n nt : Type*} [Fintype n] [DecidableEq n]
    (vH : n → ℂ) (G : B → Matrix n nt ℂ) : Matrix n (B × nt) ℂ :=
  Matrix.diagonal vH * stackedBsRisChannel G

/-- Definitional expansion of `cascadedChannel`. -/
lemma cascadedChannel_def {B n nt : Type*} [Fintype n] [DecidableEq n]
    (vH : n → ℂ) (G : B → Matrix n nt ℂ) :
    cascadedChannel vH G = Matrix.diagonal vH * stackedBsRisChannel G := by rfl

@[simp, grind =]
lemma cascadedChannel_apply {B n nt : Type*} [Fintype n] [DecidableEq n]
    (vH : n → ℂ) (G : B → Matrix n nt ℂ) (i : n) (b : B) (j : nt) :
    cascadedChannel vH G i (b, j) = vH i * G b i j := by
  simp [cascadedChannel]

/-- Each BS block of the stacked cascaded channel $\mathbf{h}_k$ coincides with the per-BS
cascaded channel $\mathbf{h}_{b,k}$. -/
lemma cascadedChannel_eq_cascadedChannelBs {B n nt : Type*} [Fintype n] [DecidableEq n]
    (vH : n → ℂ) (G : B → Matrix n nt ℂ) (i : n) (b : B) (j : nt) :
    cascadedChannel vH G i (b, j) = cascadedChannelBs vH (G b) i j := by
  simp

/-- Diagonal-vector interchange identity:
$\mathbf{v}_k^H \mathrm{diag}(\boldsymbol{\phi}) =
  \boldsymbol{\phi} \mathrm{diag}(\mathbf{v}_k^H)$. -/
theorem vecMul_diagonal_comm {n : Type*} [Fintype n] [DecidableEq n] (vH φ : n → ℂ) :
    Matrix.vecMul vH (Matrix.diagonal φ) = Matrix.vecMul φ (Matrix.diagonal vH) := by
  ext i
  simp [Matrix.vecMul_diagonal, mul_comm]

/-- Per-BS effective channel factorization:
$\mathbf{v}_k^H \boldsymbol{\Phi} \mathbf{G}_b \mathbf{f}_{b,k} =
  \boldsymbol{\phi} \mathbf{h}_{b,k} \mathbf{f}_{b,k}$
where $\boldsymbol{\Phi} = \mathrm{diag}(\boldsymbol{\phi})$ and
$\mathbf{h}_{b,k} = \mathrm{diag}(\mathbf{v}_k^H) \mathbf{G}_b$. -/
theorem bsSignal_eq_cascaded {n nt : Type*} [Fintype n] [Fintype nt] [DecidableEq n]
    (vH φ : n → ℂ) (Gb : Matrix n nt ℂ) (fb : nt → ℂ) :
    dotProduct (Matrix.vecMul vH (Matrix.diagonal φ * Gb)) fb =
      dotProduct (Matrix.vecMul φ (cascadedChannelBs vH Gb)) fb := by
  rw [cascadedChannelBs, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, vecMul_diagonal_comm]

/-- Downlink signal received by UE $k$ written as the sum over base stations $b \in B$
(LHS of Equation (4), `\label{received signal}`, Section II-A, line 241):
$$y_k = \left(\sum_{b=1}^B \mathbf{v}_k^H \boldsymbol{\Phi} \mathbf{G}_b \mathbf{f}_{b,k}\right)
  s_k + n_k.$$ -/
def receivedSignalDirect {B n nt : Type*} [Fintype B] [Fintype n] [Fintype nt]
    (vH : n → ℂ) (Φ : Matrix n n ℂ) (G : B → Matrix n nt ℂ) (f : B → nt → ℂ)
    (s n_noise : ℂ) : ℂ :=
  (∑ b : B, dotProduct (Matrix.vecMul vH (Φ * G b)) (f b)) * s + n_noise

/-- Definitional expansion of `receivedSignalDirect`. -/
lemma receivedSignalDirect_def {B n nt : Type*} [Fintype B] [Fintype n] [Fintype nt]
    (vH : n → ℂ) (Φ : Matrix n n ℂ) (G : B → Matrix n nt ℂ) (f : B → nt → ℂ)
    (s n_noise : ℂ) :
    receivedSignalDirect vH Φ G f s n_noise =
      (∑ b : B, dotProduct (Matrix.vecMul vH (Φ * G b)) (f b)) * s + n_noise := by rfl

/-- Downlink signal received by UE $k$ written in factored cascaded-channel form
(RHS of Equation (4), `\label{received signal}`, Section II-A, line 241):
$$y_k = \left(\boldsymbol{\phi} \mathbf{h}_k \mathbf{F}_k\right) s_k + n_k.$$ -/
def receivedSignalCascaded {B n nt : Type*} [Fintype B] [Fintype n] [Fintype nt]
    (φ : n → ℂ) (hk : Matrix n (B × nt) ℂ) (Fk : B × nt → ℂ) (s n_noise : ℂ) : ℂ :=
  dotProduct (Matrix.vecMul φ hk) Fk * s + n_noise

/-- Definitional expansion of `receivedSignalCascaded`. -/
lemma receivedSignalCascaded_def {B n nt : Type*} [Fintype B] [Fintype n] [Fintype nt]
    (φ : n → ℂ) (hk : Matrix n (B × nt) ℂ) (Fk : B × nt → ℂ) (s n_noise : ℂ) :
    receivedSignalCascaded φ hk Fk s n_noise =
      dotProduct (Matrix.vecMul φ hk) Fk * s + n_noise := by rfl

/-- Sum over base stations $b \in B$ of per-BS cascaded inner products equals the single
stacked cascaded inner product $\boldsymbol{\phi} \mathbf{h}_k \mathbf{F}_k$. -/
theorem sum_bs_cascaded_eq_stacked {B n nt : Type*} [Fintype B] [Fintype n] [Fintype nt]
    [DecidableEq n] (vH φ : n → ℂ) (G : B → Matrix n nt ℂ) (f : B → nt → ℂ) :
    (∑ b : B, dotProduct (Matrix.vecMul φ (cascadedChannelBs vH (G b))) (f b)) =
      dotProduct (Matrix.vecMul φ (cascadedChannel vH G)) (stackedBeamforming f) := by
  simp only [dotProduct, Matrix.vecMul, Fintype.sum_prod_type]
  rfl

/-- **Equation (4) (`\label{received signal}`, Section II-A, line 241)**:
For any diagonal RIS matrix $\boldsymbol{\Phi} = \mathrm{diag}(\boldsymbol{\phi})$, BS-to-RIS
channels $\mathbf{G}_b$, RIS-to-UE channel $\mathbf{v}_k^H$, and BS beamforming vectors
$\mathbf{f}_{b,k}$, the downlink signal received by UE $k$ satisfies
$$\sum_{b=1}^B \left\{\mathbf{v}_k^H \boldsymbol{\Phi} \mathbf{G}_b \mathbf{f}_{b,k}\right\} s_k
  + n_k = \boldsymbol{\phi} \mathbf{h}_k \mathbf{F}_k s_k + n_k.$$ -/
theorem receivedSignalDirect_eq_receivedSignalCascaded
    {B n nt : Type*} [Fintype B] [Fintype n] [Fintype nt] [DecidableEq n]
    (vH φ : n → ℂ) (G : B → Matrix n nt ℂ) (f : B → nt → ℂ) (s n_noise : ℂ) :
    receivedSignalDirect vH (Matrix.diagonal φ) G f s n_noise =
      receivedSignalCascaded φ (cascadedChannel vH G) (stackedBeamforming f) s n_noise := by
  unfold receivedSignalDirect receivedSignalCascaded
  congr 2
  rw [← sum_bs_cascaded_eq_stacked]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  exact bsSignal_eq_cascaded vH φ (G b) (f b)

/-- Specialization of Equation (4) to the physical RIS phase-shift matrix
$\boldsymbol{\Phi} = \mathrm{risPhaseMatrix}\,\theta$ and
$\boldsymbol{\phi} = \mathrm{risPhaseVec}\,\theta$. -/
theorem receivedSignalDirect_risPhaseMatrix_eq_cascaded
    {B n nt : Type*} [Fintype B] [Fintype n] [Fintype nt] [DecidableEq n]
    (vH : n → ℂ) (θ : n → ℝ) (G : B → Matrix n nt ℂ) (f : B → nt → ℂ) (s n_noise : ℂ) :
    receivedSignalDirect vH (risPhaseMatrix θ) G f s n_noise =
      receivedSignalCascaded (risPhaseVec θ) (cascadedChannel vH G)
        (stackedBeamforming f) s n_noise := by
  rw [risPhaseMatrix_def]
  exact receivedSignalDirect_eq_receivedSignalCascaded vH (risPhaseVec θ) G f s n_noise

/-! ### 5. Intended-Domain Instantiation (Table II Parameters) -/

/-- Intended-domain instantiation of UPA $L^2$-normalization for the $8 \times 8$ ($N = 64$) RIS
planar array with half-wavelength element spacing $d = \lambda / 2$ (Table II). -/
theorem sum_norm_sq_upaSteeringVec_table2 (wavelength θ ψ : ℝ) :
    ∑ p : Fin 8 × Fin 8,
      ‖upaSteeringVec 8 8 (wavelength / 2) wavelength θ ψ p‖ ^ 2 = 1 :=
  sum_norm_sq_upaSteeringVec (by decide) (by decide) (wavelength / 2) wavelength θ ψ

/-- Intended-domain instantiation of Equation (4) on the Table II system geometry ($B = 4$ base
stations, $N_t = 4 \times 4 = 16$ BS antennas via `Fin 4 × Fin 4`, $N = 8 \times 8 = 64$ RIS
elements via `Fin 8 × Fin 8`, half-wavelength spacing $d = \lambda / 2$) with Saleh–Valenzuela
BS-to-RIS and RIS-to-UE channels and physical unit-modulus RIS phase shifts. -/
theorem table2_sv_receivedSignal_eq_cascaded
    (LG Lk : ℕ) (wavelength : ℝ)
    (αG : Fin 4 → Fin LG → ℂ)
    (θGr ψGr θGt ψGt : Fin 4 → Fin LG → ℝ)
    (αk : Fin Lk → ℂ) (θk ψk : Fin Lk → ℝ)
    (θ : Fin 8 × Fin 8 → ℝ)
    (f : Fin 4 → Fin 4 × Fin 4 → ℂ) (s n_noise : ℂ) :
    let G : Fin 4 → Matrix (Fin 8 × Fin 8) (Fin 4 × Fin 4) ℂ :=
      fun b ↦ svBsRisChannel (αG b)
        (fun l ↦ upaSteeringVec 8 8 (wavelength / 2) wavelength (θGr b l) (ψGr b l))
        (fun l ↦ upaSteeringVec 4 4 (wavelength / 2) wavelength (θGt b l) (ψGt b l))
    let vH : Fin 8 × Fin 8 → ℂ :=
      svRisUeChannel αk
        (fun l ↦ upaSteeringVec 8 8 (wavelength / 2) wavelength (θk l) (ψk l))
    receivedSignalDirect vH (risPhaseMatrix θ) G f s n_noise =
      receivedSignalCascaded (risPhaseVec θ) (cascadedChannel vH G)
        (stackedBeamforming f) s n_noise :=
  receivedSignalDirect_risPhaseMatrix_eq_cascaded _ θ _ f s n_noise

end Papers.arxiv_2502_05538
