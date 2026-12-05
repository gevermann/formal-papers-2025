module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mukul Chauhan, Waseem Z. Lone, Amit K.
   Verma, "A Novel Two-Dimensional Wigner Distribution Framework via the Quadratic Phase Fourier
   Transform with a Non-Separable Kernel", arXiv:2509.19310 (v1),
   https://arxiv.org/abs/2509.19310. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_19310.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Tactic.Ring

/-!
# Special Cases of the 2D-NSQPWD

This module formalizes Remark 2.2 (`\label{S2R1}`, parts (i)–(v)) of `arXiv:2509.19310v1`,
showing how the Two-Dimensional Non-Separable Quadratic Phase Wigner Distribution (2D-NSQPWD)
reduces to the classical 2D cross-Wigner and Wigner distributions, the 2D separable quadratic-phase
Fourier transform (2D-SQPFT), the Gyrator Wigner distribution (and classical 2D-WD at
$\theta = \pi / 2$), and the fractional Fourier transform (FrFT) Wigner distribution.

## Main declarations

- `Papers.arxiv_2509_19310.negCouplingMul`,
  `Papers.arxiv_2509_19310.nsqpwd_eq_classicalCrossWigner`,
  `Papers.arxiv_2509_19310.nsqpwd_eq_classicalCrossWigner_of_B_eq_neg_one`,
  `Papers.arxiv_2509_19310.nsqpwd_eq_classicalCrossWigner_of_B_eq_one`: Reduction of
  $\mathcal{W}_f^\Omega$ to the classical cross-Wigner distribution at frequency
  $-B\boldsymbol{\omega}$ (`\eqref{S2E8}`).
- `Papers.arxiv_2509_19310.classicalKernelMatrices`,
  `Papers.arxiv_2509_19310.classicalDirectKernelMatrices`,
  `Papers.arxiv_2509_19310.nsqpwd_classicalKernelMatrices`,
  `Papers.arxiv_2509_19310.nsqpwd_classicalDirectKernelMatrices`: Reduction to the classical 2D
  Wigner distribution (`\eqref{S1E4}`).
- `Papers.arxiv_2509_19310.separableKernelMatrices`, `Papers.arxiv_2509_19310.qpftKernel1D`,
  `Papers.arxiv_2509_19310.nsqpftKernel_separable`: Diagonal parameter family (`\eqref{S2E9}`)
  and factorization of the 2D-NSQPFT kernel into 1D quadratic-phase Fourier kernels.
- `Papers.arxiv_2509_19310.gyratorKernelMatrices`,
  `Papers.arxiv_2509_19310.nsqpwd_gyrator`,
  `Papers.arxiv_2509_19310.nsqpwd_gyrator_pi_div_two`: Gyrator transform reduction
  (`\eqref{S2E10}`, `\eqref{S2E11}`) and its $\theta = \pi / 2$ specialization.
- `Papers.arxiv_2509_19310.frftKernelMatrices`,
  `Papers.arxiv_2509_19310.nsqpwd_frft`,
  `Papers.arxiv_2509_19310.nsqpwd_frft_pi_div_two`: Fractional Fourier transform reduction
  (`\eqref{S2E13}`).

## Source correspondence

- `arXiv:2509.19310v1`, Section 2, Remark 2.2, equations `\eqref{S2E8}`,
  `\eqref{S2E9}`, `\eqref{S2E10}`, `\eqref{S2E11}`, and `\eqref{S2E13}`.
-/

public section

namespace Papers.arxiv_2509_19310

open MeasureTheory Complex

/-! ### Remark 2.2 (i): Cross-Wigner representation at frequency $-B\boldsymbol{\omega}$ -/

/-- Negative bilinear-coupling frequency map $-B\boldsymbol{\omega} \in \mathbb{R}^2$. -/
noncomputable def negCouplingMul (Ω : KernelMatrices) (ω : Vec2) : Vec2 :=
  mkVec2 (-(Ω.B 0 0 * ω 0 + Ω.B 0 1 * ω 1)) (-(Ω.B 1 0 * ω 0 + Ω.B 1 1 * ω 1))

theorem negCouplingMul_def (Ω : KernelMatrices) (ω : Vec2) :
    negCouplingMul Ω ω =
      mkVec2 (-(Ω.B 0 0 * ω 0 + Ω.B 0 1 * ω 1)) (-(Ω.B 1 0 * ω 0 + Ω.B 1 1 * ω 1)) := by
  unfold negCouplingMul
  rfl

@[simp]
theorem negCouplingMul_zero (Ω : KernelMatrices) (ω : Vec2) :
    negCouplingMul Ω ω 0 = -(Ω.B 0 0 * ω 0 + Ω.B 0 1 * ω 1) := by
  unfold negCouplingMul
  exact mkVec2_zero_coord _ _

@[simp]
theorem negCouplingMul_one (Ω : KernelMatrices) (ω : Vec2) :
    negCouplingMul Ω ω 1 = -(Ω.B 1 0 * ω 0 + Ω.B 1 1 * ω 1) := by
  unfold negCouplingMul
  exact mkVec2_one_coord _ _

/-- When $B = -I$, the negative coupling map $-B\boldsymbol{\omega}$ is the identity. -/
theorem negCouplingMul_of_B_eq_neg_one (Ω : KernelMatrices) (hB : Ω.B = -1) (ω : Vec2) :
    negCouplingMul Ω ω = ω := by
  apply vec2_ext
  · simp [negCouplingMul_zero, hB]
  · simp [negCouplingMul_one, hB]

/-- When $B = I$, the negative coupling map $-B\boldsymbol{\omega}$ is frequency inversion
$-\boldsymbol{\omega}$. -/
theorem negCouplingMul_of_B_eq_one (Ω : KernelMatrices) (hB : Ω.B = 1) (ω : Vec2) :
    negCouplingMul Ω ω = -ω := by
  apply vec2_ext
  · simp [negCouplingMul_zero, hB]
  · simp [negCouplingMul_one, hB]

private theorem classicalCrossWigner2D_eq (f g : Vec2 → ℂ) (x ω : Vec2) :
    classicalCrossWigner2D f g x ω =
      ∫ ξ : Vec2, f (x + (1 / 2 : ℝ) • ξ) * star (g (x - (1 / 2 : ℝ) • ξ)) *
        Complex.exp (-Complex.I * ((ω 0 * ξ 0 + ω 1 * ξ 1 : ℝ) : ℂ)) :=
  rfl

private theorem classicalWigner2D_eq (f : Vec2 → ℂ) (x ω : Vec2) :
    classicalWigner2D f x ω =
      ∫ ξ : Vec2, f (x + (1 / 2 : ℝ) • ξ) * star (f (x - (1 / 2 : ℝ) • ξ)) *
        Complex.exp (-Complex.I * ((ω 0 * ξ 0 + ω 1 * ξ 1 : ℝ) : ℂ)) :=
  rfl

/-- Rewriting $\mathcal{W}_f^\Omega(\mathbf{x}, \boldsymbol{\omega})$ as a scalar multiple of the
classical 2D cross-Wigner distribution of $(f_{\mathbf{m}}, f_{\mathbf{k}})$ at the transformed
frequency $-B\boldsymbol{\omega}$. -/
theorem nsqpwd_eq_classicalCrossWigner (Ω : KernelMatrices) (f : Vec2 → ℂ) (x ω : Vec2) :
    nsqpwd Ω f x ω =
      (((|Ω.B.det| : ℝ) : ℂ) * chirpC (Ω.chirpK - Ω.chirpM) ω / ((2 * Real.pi : ℂ) ^ 2)) *
        classicalCrossWigner2D (chirpModM Ω f) (chirpModK Ω f) x (negCouplingMul Ω ω) := by
  rw [nsqpwd_def, classicalCrossWigner2D_eq]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  dsimp only
  have h10 : Ω.B 1 0 = Ω.B 0 1 := by
    have := congr_fun (congr_fun Ω.B_symm 0) 1
    simpa using this
  congr 2
  simp only [bilinForm_def, negCouplingMul_zero, negCouplingMul_one, h10]
  push_cast
  ring

/-- When $B = -I$, $\mathcal{W}_f^\Omega(\mathbf{x}, \boldsymbol{\omega})$ is directly proportional
to the classical cross-Wigner distribution at the same frequency $\boldsymbol{\omega}$. -/
theorem nsqpwd_eq_classicalCrossWigner_of_B_eq_neg_one (Ω : KernelMatrices)
    (hB : Ω.B = -1) (f : Vec2 → ℂ) (x ω : Vec2) :
    nsqpwd Ω f x ω =
      (chirpC (Ω.chirpK - Ω.chirpM) ω / ((2 * Real.pi : ℂ) ^ 2)) *
        classicalCrossWigner2D (chirpModM Ω f) (chirpModK Ω f) x ω := by
  rw [nsqpwd_eq_classicalCrossWigner, negCouplingMul_of_B_eq_neg_one Ω hB, hB]
  have hdet : (-1 : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by simp [Matrix.det_fin_two]
  rw [hdet, abs_one, Complex.ofReal_one, one_mul]

/-- When $B = I$, $\mathcal{W}_f^\Omega(\mathbf{x}, \boldsymbol{\omega})$ is proportional to the
classical cross-Wigner distribution at the inverted frequency $-\boldsymbol{\omega}$. -/
theorem nsqpwd_eq_classicalCrossWigner_of_B_eq_one (Ω : KernelMatrices)
    (hB : Ω.B = 1) (f : Vec2 → ℂ) (x ω : Vec2) :
    nsqpwd Ω f x ω =
      (chirpC (Ω.chirpK - Ω.chirpM) ω / ((2 * Real.pi : ℂ) ^ 2)) *
        classicalCrossWigner2D (chirpModM Ω f) (chirpModK Ω f) x (-ω) := by
  rw [nsqpwd_eq_classicalCrossWigner, negCouplingMul_of_B_eq_one Ω hB, hB]
  rw [Matrix.det_one, abs_one, Complex.ofReal_one, one_mul]

/-! ### Classical 2D Wigner distribution reduction -/

/-- Parameter tuple $(A, B, C, D, E) = (0, I, 0, 0, 0)$ for the classical 2D Wigner distribution
reduction with identity coupling matrix. -/
def classicalKernelMatrices : KernelMatrices where
  A := 0
  B := 1
  C := 0
  D := 0
  E := 0
  B_symm := Matrix.isSymm_one
  B_det_ne_zero := by simp

/-- Parameter tuple $(A, B, C, D, E) = (0, -I, 0, 0, 0)$ yielding the classical 2D Wigner
distribution directly without frequency sign inversion. -/
def classicalDirectKernelMatrices : KernelMatrices where
  A := 0
  B := -1
  C := 0
  D := 0
  E := 0
  B_symm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  B_det_ne_zero := by simp [Matrix.det_fin_two]

private theorem classicalKernelMatrices_chirpK : classicalKernelMatrices.chirpK = 0 := by
  ext i; fin_cases i <;> simp [KernelMatrices.chirpK_def, classicalKernelMatrices]

private theorem classicalKernelMatrices_chirpM : classicalKernelMatrices.chirpM = 0 := by
  ext i; fin_cases i <;> simp [KernelMatrices.chirpM_def, classicalKernelMatrices]

private theorem classicalDirectKernelMatrices_chirpK :
    classicalDirectKernelMatrices.chirpK = 0 := by
  ext i; fin_cases i <;> simp [KernelMatrices.chirpK_def, classicalDirectKernelMatrices]

private theorem classicalDirectKernelMatrices_chirpM :
    classicalDirectKernelMatrices.chirpM = 0 := by
  ext i; fin_cases i <;> simp [KernelMatrices.chirpM_def, classicalDirectKernelMatrices]

private theorem two_pi_sq_ne_zero : ((2 * Real.pi : ℂ) ^ 2) ≠ 0 :=
  pow_ne_zero 2 (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))

/-- Setting $A = C = D = E = 0$, $B = I$ and scaling by $(2\pi)^2 = 4\pi^2$ recovers the classical
2D Wigner distribution at inverted frequency $-\boldsymbol{\omega}$. -/
theorem nsqpwd_classicalKernelMatrices (f : Vec2 → ℂ) (x ω : Vec2) :
    ((2 * Real.pi : ℂ) ^ 2) * nsqpwd classicalKernelMatrices f x ω =
      classicalWigner2D f x (-ω) := by
  have hm : chirpModM classicalKernelMatrices f = f := by
    ext t; simp [chirpModM_apply, classicalKernelMatrices_chirpM]
  have hk : chirpModK classicalKernelMatrices f = f := by
    ext t; simp [chirpModK_apply, classicalKernelMatrices_chirpK]
  rw [nsqpwd_eq_classicalCrossWigner_of_B_eq_one classicalKernelMatrices rfl,
    classicalKernelMatrices_chirpK, classicalKernelMatrices_chirpM, sub_self,
    chirpC_zero_param, hm, hk, classicalCrossWigner2D_self,
    ← mul_assoc, mul_div_cancel₀ _ two_pi_sq_ne_zero, one_mul]

/-- Setting $A = C = D = E = 0$, $B = -I$ and scaling by $(2\pi)^2 = 4\pi^2$ recovers
$\mathcal{W}_f(\mathbf{x}, \boldsymbol{\omega})$ directly at $\boldsymbol{\omega}$. -/
theorem nsqpwd_classicalDirectKernelMatrices (f : Vec2 → ℂ) (x ω : Vec2) :
    ((2 * Real.pi : ℂ) ^ 2) * nsqpwd classicalDirectKernelMatrices f x ω =
      classicalWigner2D f x ω := by
  have hm : chirpModM classicalDirectKernelMatrices f = f := by
    ext t; simp [chirpModM_apply, classicalDirectKernelMatrices_chirpM]
  have hk : chirpModK classicalDirectKernelMatrices f = f := by
    ext t; simp [chirpModK_apply, classicalDirectKernelMatrices_chirpK]
  rw [nsqpwd_eq_classicalCrossWigner_of_B_eq_neg_one classicalDirectKernelMatrices rfl,
    classicalDirectKernelMatrices_chirpK, classicalDirectKernelMatrices_chirpM, sub_self,
    chirpC_zero_param, hm, hk, classicalCrossWigner2D_self,
    ← mul_assoc, mul_div_cancel₀ _ two_pi_sq_ne_zero, one_mul]

/-! ### Diagonal (separable 2D-SQPFT) parameter family -/

/-- Diagonal matrix parameter tuple for the 2D separable quadratic-phase Fourier transform
(2D-SQPFT), built using `Matrix.of`. -/
def separableKernelMatrices (a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ e₁ e₂ : ℝ)
    (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) : KernelMatrices where
  A := Matrix.of ![![a₁, 0], ![0, a₂]]
  B := Matrix.of ![![b₁, 0], ![0, b₂]]
  C := Matrix.of ![![c₁, 0], ![0, c₂]]
  D := Matrix.of ![![d₁, 0], ![0, d₂]]
  E := Matrix.of ![![e₁, 0], ![0, e₂]]
  B_symm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  B_det_ne_zero := by simp [Matrix.det_fin_two, mul_ne_zero hb₁ hb₂]

/-- One-dimensional quadratic-phase Fourier kernel factor
$(2\pi)^{-1/2} \exp(i(a u^2 + b u t + c t^2 + d u + e t))$. -/
noncomputable def qpftKernel1D (a b c d e t u : ℝ) : ℂ :=
  ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((a * u ^ 2 + b * u * t + c * t ^ 2 + d * u + e * t : ℝ) : ℂ))

theorem qpftKernel1D_def (a b c d e t u : ℝ) :
    qpftKernel1D a b c d e t u =
      ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
        Complex.exp (Complex.I *
          ((a * u ^ 2 + b * u * t + c * t ^ 2 + d * u + e * t : ℝ) : ℂ)) := by
  unfold qpftKernel1D
  rfl

/-- For diagonal parameter matrices, the 2D-NSQPFT kernel factors into the product of two 1D
quadratic-phase Fourier kernels along the two coordinate axes. -/
theorem nsqpftKernel_separable (a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ e₁ e₂ : ℝ)
    (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) (x ω : Vec2) :
    nsqpftKernel (separableKernelMatrices a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ e₁ e₂ hb₁ hb₂) x ω =
      (Complex.I * sqrtDetC
        (separableKernelMatrices a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ e₁ e₂ hb₁ hb₂).B) *
        qpftKernel1D a₁ b₁ c₁ d₁ e₁ (x 0) (ω 0) *
        qpftKernel1D a₂ b₂ c₂ d₂ e₂ (x 1) (ω 1) := by
  rw [nsqpftKernel_eq_chirp, chirpC_def, chirpC_def, quadPhase_def, quadPhase_def,
    KernelMatrices.chirpK_def, KernelMatrices.chirpM_def, qpftKernel1D_def, qpftKernel1D_def]
  have hpi : ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) =
      1 / (2 * Real.pi : ℂ) := by
    rw [← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt (by positivity)]
    push_cast
    rfl
  have hexp :
      Complex.exp (Complex.I * ((a₁ * ω 0 ^ 2 + (0 + 0) * ω 0 * ω 1 + a₂ * ω 1 ^ 2 +
        (d₁ + 0) * ω 0 + (0 + d₂) * ω 1 : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((c₁ * x 0 ^ 2 + (0 + 0) * x 0 * x 1 + c₂ * x 1 ^ 2 +
        (e₁ + 0) * x 0 + (0 + e₂) * x 1 : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((x 0 * (ω 0 * b₁ + ω 1 * 0) +
        x 1 * (ω 0 * 0 + ω 1 * b₂) : ℝ) : ℂ)) =
      Complex.exp (Complex.I *
        ((a₁ * ω 0 ^ 2 + b₁ * ω 0 * x 0 + c₁ * x 0 ^ 2 + d₁ * ω 0 + e₁ * x 0 : ℝ) : ℂ)) *
      Complex.exp (Complex.I *
        ((a₂ * ω 1 ^ 2 + b₂ * ω 1 * x 1 + c₂ * x 1 ^ 2 + d₂ * ω 1 + e₂ * x 1 : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  simp only [separableKernelMatrices, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  calc
    (Complex.I * sqrtDetC (Matrix.of ![![b₁, 0], ![0, b₂]]) / (2 * Real.pi : ℂ)) *
        Complex.exp (Complex.I * ((a₁ * ω 0 ^ 2 + (0 + 0) * ω 0 * ω 1 + a₂ * ω 1 ^ 2 +
          (d₁ + 0) * ω 0 + (0 + d₂) * ω 1 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((c₁ * x 0 ^ 2 + (0 + 0) * x 0 * x 1 + c₂ * x 1 ^ 2 +
          (e₁ + 0) * x 0 + (0 + e₂) * x 1 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((x 0 * (ω 0 * b₁ + ω 1 * 0) +
          x 1 * (ω 0 * 0 + ω 1 * b₂) : ℝ) : ℂ))
      = (Complex.I * sqrtDetC (Matrix.of ![![b₁, 0], ![0, b₂]])) * (1 / (2 * Real.pi : ℂ)) *
          (Complex.exp (Complex.I * ((a₁ * ω 0 ^ 2 + (0 + 0) * ω 0 * ω 1 + a₂ * ω 1 ^ 2 +
            (d₁ + 0) * ω 0 + (0 + d₂) * ω 1 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((c₁ * x 0 ^ 2 + (0 + 0) * x 0 * x 1 + c₂ * x 1 ^ 2 +
            (e₁ + 0) * x 0 + (0 + e₂) * x 1 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((x 0 * (ω 0 * b₁ + ω 1 * 0) +
            x 1 * (ω 0 * 0 + ω 1 * b₂) : ℝ) : ℂ))) := by ring
    _ = Complex.I * sqrtDetC (Matrix.of ![![b₁, 0], ![0, b₂]]) *
          (((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((a₁ * ω 0 ^ 2 + b₁ * ω 0 * x 0 + c₁ * x 0 ^ 2 +
              d₁ * ω 0 + e₁ * x 0 : ℝ) : ℂ))) *
          (((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((a₂ * ω 1 ^ 2 + b₂ * ω 1 * x 1 + c₂ * x 1 ^ 2 +
              d₂ * ω 1 + e₂ * x 1 : ℝ) : ℂ))) := by
        rw [← hpi, hexp]; ring

/-- For diagonal parameter matrices, the bilinear phase coupling splits into independent
coordinate terms $b_1 \omega_1 \xi_1 + b_2 \omega_2 \xi_2$. -/
theorem bilinForm_separable (a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ e₁ e₂ : ℝ)
    (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) (ω ξ : Vec2) :
    bilinForm (separableKernelMatrices a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ e₁ e₂ hb₁ hb₂).B ω ξ =
      b₁ * ω 0 * ξ 0 + b₂ * ω 1 * ξ 1 := by
  simp only [bilinForm_def, separableKernelMatrices, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

/-! ### Gyrator transform reduction -/

/-- Gyrator transform matrix parameter tuple $\Omega_\theta$ for rotation angle $\theta$ with
$\sin\theta \neq 0$. -/
noncomputable def gyratorKernelMatrices (θ : ℝ) (hθ : Real.sin θ ≠ 0) : KernelMatrices where
  A := Matrix.of ![![0, (1 / 2) * (Real.cos θ / Real.sin θ)],
                   ![(1 / 2) * (Real.cos θ / Real.sin θ), 0]]
  B := Matrix.of ![![0, -(Real.sin θ)⁻¹], ![-(Real.sin θ)⁻¹, 0]]
  C := Matrix.of ![![0, (1 / 2) * (Real.cos θ / Real.sin θ)],
                   ![(1 / 2) * (Real.cos θ / Real.sin θ), 0]]
  D := 0
  E := 0
  B_symm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  B_det_ne_zero := by simp [Matrix.det_fin_two, inv_ne_zero hθ]

private theorem gyratorKernelMatrices_chirpK_eq_chirpM (θ : ℝ) (hθ : Real.sin θ ≠ 0) :
    (gyratorKernelMatrices θ hθ).chirpK = (gyratorKernelMatrices θ hθ).chirpM := by
  ext i; fin_cases i <;> simp [KernelMatrices.chirpK_def, KernelMatrices.chirpM_def,
    gyratorKernelMatrices]

/-- Gyrator-domain 2D Wigner distribution obtained by specializing $\mathcal{W}_f^\Omega$ to the
gyrator parameter tuple $\Omega_\theta$. -/
theorem nsqpwd_gyrator (θ : ℝ) (hθ : Real.sin θ ≠ 0) (f : Vec2 → ℂ) (x ω : Vec2) :
    nsqpwd (gyratorKernelMatrices θ hθ) f x ω =
      (((|((Real.sin θ)⁻¹ ^ 2)| : ℝ) : ℂ) / ((2 * Real.pi : ℂ) ^ 2)) *
        ∫ ξ : Vec2, f (x + (1 / 2 : ℝ) • ξ) * star (f (x - (1 / 2 : ℝ) • ξ)) *
          Complex.exp (Complex.I * (((x 0 * ξ 1 + x 1 * ξ 0) * (Real.cos θ / Real.sin θ) -
            (ω 0 * ξ 1 + ω 1 * ξ 0) * (Real.sin θ)⁻¹ : ℝ) : ℂ)) := by
  rw [nsqpwd_def, gyratorKernelMatrices_chirpK_eq_chirpM, sub_self, chirpC_zero_param, mul_one]
  have hdet : |(gyratorKernelMatrices θ hθ).B.det| = |((Real.sin θ)⁻¹ ^ 2)| := by
    have hB : (gyratorKernelMatrices θ hθ).B.det = -((Real.sin θ)⁻¹ ^ 2) := by
      simp [gyratorKernelMatrices, Matrix.det_fin_two]; ring
    rw [hB, abs_neg]
  rw [hdet]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [chirpModM_apply, chirpModK_apply, star_mul', star_chirpC,
    gyratorKernelMatrices_chirpK_eq_chirpM]
  have hexp :
      chirpC (gyratorKernelMatrices θ hθ).chirpM (x + (1 / 2 : ℝ) • ξ) *
        chirpC (-(gyratorKernelMatrices θ hθ).chirpM) (x - (1 / 2 : ℝ) • ξ) *
        Complex.exp (Complex.I * (bilinForm (gyratorKernelMatrices θ hθ).B ω ξ : ℂ)) =
      Complex.exp (Complex.I * (((x 0 * ξ 1 + x 1 * ξ 0) * (Real.cos θ / Real.sin θ) -
        (ω 0 * ξ 1 + ω 1 * ξ 0) * (Real.sin θ)⁻¹ : ℝ) : ℂ)) := by
    rw [chirpC_def, chirpC_def, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [quadPhase_def, Pi.neg_apply, bilinForm_def, KernelMatrices.chirpM_def,
      gyratorKernelMatrices, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.zero_apply]
    push_cast; ring
  calc
    f (x + (1 / 2 : ℝ) • ξ) * chirpC (gyratorKernelMatrices θ hθ).chirpM (x + (1 / 2 : ℝ) • ξ) *
        (star (f (x - (1 / 2 : ℝ) • ξ)) *
          chirpC (-(gyratorKernelMatrices θ hθ).chirpM) (x - (1 / 2 : ℝ) • ξ)) *
        Complex.exp (Complex.I * (bilinForm (gyratorKernelMatrices θ hθ).B ω ξ : ℂ))
      = f (x + (1 / 2 : ℝ) • ξ) * star (f (x - (1 / 2 : ℝ) • ξ)) *
          (chirpC (gyratorKernelMatrices θ hθ).chirpM (x + (1 / 2 : ℝ) • ξ) *
            chirpC (-(gyratorKernelMatrices θ hθ).chirpM) (x - (1 / 2 : ℝ) • ξ) *
            Complex.exp (Complex.I * (bilinForm (gyratorKernelMatrices θ hθ).B ω ξ : ℂ))) := by
        ring
    _ = f (x + (1 / 2 : ℝ) • ξ) * star (f (x - (1 / 2 : ℝ) • ξ)) *
          Complex.exp (Complex.I * (((x 0 * ξ 1 + x 1 * ξ 0) * (Real.cos θ / Real.sin θ) -
            (ω 0 * ξ 1 + ω 1 * ξ 0) * (Real.sin θ)⁻¹ : ℝ) : ℂ)) := by rw [hexp]

/-- At rotation angle $\theta = \pi / 2$, the Gyrator Wigner distribution scaled by $(2\pi)^2$
equals the classical 2D Wigner distribution evaluated at the swapped frequency
$J\boldsymbol{\omega} = (\omega_2, \omega_1)$. -/
theorem nsqpwd_gyrator_pi_div_two
    (hθ : Real.sin (Real.pi / 2) ≠ 0 := by simp) (f : Vec2 → ℂ) (x ω : Vec2) :
    ((2 * Real.pi : ℂ) ^ 2) * nsqpwd (gyratorKernelMatrices (Real.pi / 2) hθ) f x ω =
      classicalWigner2D f x (mkVec2 (ω 1) (ω 0)) := by
  rw [nsqpwd_gyrator, classicalWigner2D_eq, Real.sin_pi_div_two, Real.cos_pi_div_two]
  norm_num
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  dsimp only
  congr 2; ring

/-! ### Fractional Fourier transform (FrFT) reduction -/

/-- Fractional Fourier transform matrix parameter tuple $\Omega_\theta$ for angles
$(\theta_1, \theta_2)$ with $\sin\theta_1 \neq 0$ and $\sin\theta_2 \neq 0$. -/
noncomputable def frftKernelMatrices (θ₁ θ₂ : ℝ)
    (h₁ : Real.sin θ₁ ≠ 0) (h₂ : Real.sin θ₂ ≠ 0) : KernelMatrices where
  A := Matrix.of ![![(1 / 2) * (Real.cos θ₁ / Real.sin θ₁), 0],
                   ![0, (1 / 2) * (Real.cos θ₂ / Real.sin θ₂)]]
  B := Matrix.of ![![-(Real.sin θ₁)⁻¹, 0], ![0, -(Real.sin θ₂)⁻¹]]
  C := Matrix.of ![![(1 / 2) * (Real.cos θ₁ / Real.sin θ₁), 0],
                   ![0, (1 / 2) * (Real.cos θ₂ / Real.sin θ₂)]]
  D := 0
  E := 0
  B_symm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  B_det_ne_zero := by simp [Matrix.det_fin_two, inv_ne_zero h₁, inv_ne_zero h₂]

private theorem frftKernelMatrices_chirpK_eq_chirpM (θ₁ θ₂ : ℝ)
    (h₁ : Real.sin θ₁ ≠ 0) (h₂ : Real.sin θ₂ ≠ 0) :
    (frftKernelMatrices θ₁ θ₂ h₁ h₂).chirpK = (frftKernelMatrices θ₁ θ₂ h₁ h₂).chirpM := by
  ext i; fin_cases i <;> simp [KernelMatrices.chirpK_def, KernelMatrices.chirpM_def,
    frftKernelMatrices]

/-- Two-dimensional Wigner distribution associated with the fractional Fourier transform for
rotation angles $(\theta_1, \theta_2)$ with $\sin\theta_1 \neq 0$ and $\sin\theta_2 \neq 0$. -/
theorem nsqpwd_frft (θ₁ θ₂ : ℝ) (h₁ : Real.sin θ₁ ≠ 0) (h₂ : Real.sin θ₂ ≠ 0)
    (f : Vec2 → ℂ) (x ω : Vec2) :
    nsqpwd (frftKernelMatrices θ₁ θ₂ h₁ h₂) f x ω =
      (((|(Real.sin θ₁)⁻¹ * (Real.sin θ₂)⁻¹| : ℝ) : ℂ) / ((2 * Real.pi : ℂ) ^ 2)) *
        ∫ ξ : Vec2, f (x + (1 / 2 : ℝ) • ξ) * star (f (x - (1 / 2 : ℝ) • ξ)) *
          Complex.exp (Complex.I * (((x 0 * ξ 0 * (Real.cos θ₁ / Real.sin θ₁) +
            x 1 * ξ 1 * (Real.cos θ₂ / Real.sin θ₂)) -
            (ω 0 * ξ 0 * (Real.sin θ₁)⁻¹ + ω 1 * ξ 1 * (Real.sin θ₂)⁻¹) : ℝ) : ℂ)) := by
  rw [nsqpwd_def, frftKernelMatrices_chirpK_eq_chirpM, sub_self, chirpC_zero_param, mul_one]
  have hdet :
      |(frftKernelMatrices θ₁ θ₂ h₁ h₂).B.det| = |(Real.sin θ₁)⁻¹ * (Real.sin θ₂)⁻¹| := by
    have hB :
        (frftKernelMatrices θ₁ θ₂ h₁ h₂).B.det = (Real.sin θ₁)⁻¹ * (Real.sin θ₂)⁻¹ := by
      simp [frftKernelMatrices, Matrix.det_fin_two]
    rw [hB]
  rw [hdet]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [chirpModM_apply, chirpModK_apply, star_mul', star_chirpC,
    frftKernelMatrices_chirpK_eq_chirpM]
  have hexp :
      chirpC (frftKernelMatrices θ₁ θ₂ h₁ h₂).chirpM (x + (1 / 2 : ℝ) • ξ) *
        chirpC (-(frftKernelMatrices θ₁ θ₂ h₁ h₂).chirpM) (x - (1 / 2 : ℝ) • ξ) *
        Complex.exp (Complex.I * (bilinForm (frftKernelMatrices θ₁ θ₂ h₁ h₂).B ω ξ : ℂ)) =
      Complex.exp (Complex.I * (((x 0 * ξ 0 * (Real.cos θ₁ / Real.sin θ₁) +
        x 1 * ξ 1 * (Real.cos θ₂ / Real.sin θ₂)) -
        (ω 0 * ξ 0 * (Real.sin θ₁)⁻¹ + ω 1 * ξ 1 * (Real.sin θ₂)⁻¹) : ℝ) : ℂ)) := by
    rw [chirpC_def, chirpC_def, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [quadPhase_def, Pi.neg_apply, bilinForm_def, KernelMatrices.chirpM_def,
      frftKernelMatrices, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.zero_apply]
    push_cast; ring
  calc
    f (x + (1 / 2 : ℝ) • ξ) *
        chirpC (frftKernelMatrices θ₁ θ₂ h₁ h₂).chirpM (x + (1 / 2 : ℝ) • ξ) *
        (star (f (x - (1 / 2 : ℝ) • ξ)) *
          chirpC (-(frftKernelMatrices θ₁ θ₂ h₁ h₂).chirpM) (x - (1 / 2 : ℝ) • ξ)) *
        Complex.exp (Complex.I * (bilinForm (frftKernelMatrices θ₁ θ₂ h₁ h₂).B ω ξ : ℂ))
      = f (x + (1 / 2 : ℝ) • ξ) * star (f (x - (1 / 2 : ℝ) • ξ)) *
          (chirpC (frftKernelMatrices θ₁ θ₂ h₁ h₂).chirpM (x + (1 / 2 : ℝ) • ξ) *
            chirpC (-(frftKernelMatrices θ₁ θ₂ h₁ h₂).chirpM) (x - (1 / 2 : ℝ) • ξ) *
            Complex.exp (Complex.I * (bilinForm (frftKernelMatrices θ₁ θ₂ h₁ h₂).B ω ξ : ℂ))) := by
        ring
    _ = f (x + (1 / 2 : ℝ) • ξ) * star (f (x - (1 / 2 : ℝ) • ξ)) *
          Complex.exp (Complex.I * (((x 0 * ξ 0 * (Real.cos θ₁ / Real.sin θ₁) +
            x 1 * ξ 1 * (Real.cos θ₂ / Real.sin θ₂)) -
            (ω 0 * ξ 0 * (Real.sin θ₁)⁻¹ + ω 1 * ξ 1 * (Real.sin θ₂)⁻¹) : ℝ) : ℂ)) := by rw [hexp]

/-- Specialization of the FrFT Wigner distribution at $(\theta_1, \theta_2) = (\pi/2, \pi/2)$,
recovering the classical 2D Wigner distribution. -/
theorem nsqpwd_frft_pi_div_two
    (h₁ : Real.sin (Real.pi / 2) ≠ 0 := by simp)
    (h₂ : Real.sin (Real.pi / 2) ≠ 0 := by simp)
    (f : Vec2 → ℂ) (x ω : Vec2) :
    ((2 * Real.pi : ℂ) ^ 2) *
        nsqpwd (frftKernelMatrices (Real.pi / 2) (Real.pi / 2) h₁ h₂) f x ω =
      classicalWigner2D f x ω := by
  rw [nsqpwd_frft, classicalWigner2D_eq, Real.sin_pi_div_two, Real.cos_pi_div_two]
  norm_num
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  dsimp only
  congr 2; ring

end Papers.arxiv_2509_19310
