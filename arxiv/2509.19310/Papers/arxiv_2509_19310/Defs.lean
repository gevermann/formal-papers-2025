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

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

/-!
# Definitions for the Two-Dimensional Non-Separable Quadratic Phase Wigner Distribution

This module defines the parameter tuple `KernelMatrices` ($\Omega = (A, B, C, D, E)$), the
five-component quadratic chirp functions $\mathcal{C}_{\mathbf{k}}$ and $\mathcal{C}_{\mathbf{m}}$,
the 2D-NSQPFT kernel $\mathcal{K}_\Omega$ and forward/inverse transforms $\mathcal{Q}_\Omega$,
$\mathcal{Q}_\Omega^{-1}$, the 2D-NSQPWD $\mathcal{W}_f^\Omega$ and cross-distribution
$\mathcal{W}_{f,g}^\Omega$, the classical 2D Wigner distribution, the 2D Short-Time Fourier
Transform (STFT), and concrete parameter witnesses $\Omega_0$ and $\Omega_1$.

## Main declarations

- `Papers.arxiv_2509_19310.KernelMatrices`: Quintuple $(A, B, C, D, E)$ of $2 \times 2$ real
  matrices with $B$ symmetric and $\det(B) \neq 0$.
- `Papers.arxiv_2509_19310.quadPhase`, `Papers.arxiv_2509_19310.chirpC`: Five-parameter
  quadratic phase form and unit-modulus complex chirp $\mathcal{C}_{\mathbf{p}}$.
- `Papers.arxiv_2509_19310.nsqpftKernel`, `Papers.arxiv_2509_19310.nsqpft`,
  `Papers.arxiv_2509_19310.invNsqpft`: The 2D-NSQPFT kernel and forward/inverse integral
  operators.
- `Papers.arxiv_2509_19310.nsqpwd`, `Papers.arxiv_2509_19310.crossNsqpwd`: The 2D-NSQPWD
  $\mathcal{W}_f^\Omega$ and cross-distribution $\mathcal{W}_{f,g}^\Omega$.
- `Papers.arxiv_2509_19310.classicalWigner2D`, `Papers.arxiv_2509_19310.stft2D`: Classical
  2D Wigner distribution and 2D Short-Time Fourier Transform.
- `Papers.arxiv_2509_19310.concreteOmega0`, `Papers.arxiv_2509_19310.concreteOmega1`: Concrete
  matrix parameter tuples from the single-, bi-, and tri-component signal examples.

## Source correspondence

- `arXiv:2509.19310v1`, Section 1,
  Section 2, Section 3, and Section 4 concrete matrix
  tuples $\Omega_0, \Omega_1$.

## Formalization notes

- No statement adjustments are needed in the foundational definitions; notes on seven statements
  in Sections 2 and 3 (Remark 2.2(iv) and Properties 2, 3, 7, 8, and 9) are documented in
  `Papers/arxiv_2509_19310/README.md`.
-/

@[expose] public section

namespace Papers.arxiv_2509_19310

open MeasureTheory Complex

/-- Two-dimensional Euclidean plane $\mathbb{R}^2$ carrying Lebesgue volume measure. -/
abbrev Vec2 := EuclideanSpace ℝ (Fin 2)

/-- Construct a vector in `Vec2` from its two Cartesian coordinates $(x_1, x_2)$. -/
noncomputable def mkVec2 (x₁ x₂ : ℝ) : Vec2 :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x₁, x₂]

@[simp]
theorem mkVec2_zero_coord (x₁ x₂ : ℝ) : mkVec2 x₁ x₂ 0 = x₁ := rfl

@[simp]
theorem mkVec2_one_coord (x₁ x₂ : ℝ) : mkVec2 x₁ x₂ 1 = x₂ := rfl

@[ext]
theorem vec2_ext {x y : Vec2} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- Quintuple $\Omega = (A, B, C, D, E)$ of real $2 \times 2$ matrices governing the 2D-NSQPFT
and 2D-NSQPWD, where $B$ is symmetric and invertible. -/
@[ext]
structure KernelMatrices where
  /-- Quadratic frequency matrix $A$. -/
  A : Matrix (Fin 2) (Fin 2) ℝ
  /-- Bilinear time-frequency coupling matrix $B$. -/
  B : Matrix (Fin 2) (Fin 2) ℝ
  /-- Quadratic time matrix $C$. -/
  C : Matrix (Fin 2) (Fin 2) ℝ
  /-- Linear frequency matrix $D$. -/
  D : Matrix (Fin 2) (Fin 2) ℝ
  /-- Linear time matrix $E$. -/
  E : Matrix (Fin 2) (Fin 2) ℝ
  /-- Symmetry condition $B^T = B$. -/
  B_symm : B.IsSymm
  /-- Non-degeneracy condition $\det(B) \neq 0$. -/
  B_det_ne_zero : B.det ≠ 0

/-- Five-parameter frequency chirp vector $\mathbf{k} = (k_1, k_2, k_3, k_4, k_5)$ extracted
from $(A, D)$. -/
def KernelMatrices.chirpK (Ω : KernelMatrices) : Fin 5 → ℝ :=
  ![Ω.A 0 0, Ω.A 0 1 + Ω.A 1 0, Ω.A 1 1, Ω.D 0 0 + Ω.D 1 0, Ω.D 0 1 + Ω.D 1 1]

/-- Five-parameter spatial chirp vector $\mathbf{m} = (m_1, m_2, m_3, m_4, m_5)$ extracted
from $(C, E)$. -/
def KernelMatrices.chirpM (Ω : KernelMatrices) : Fin 5 → ℝ :=
  ![Ω.C 0 0, Ω.C 0 1 + Ω.C 1 0, Ω.C 1 1, Ω.E 0 0 + Ω.E 1 0, Ω.E 0 1 + Ω.E 1 1]

theorem KernelMatrices.chirpK_def (Ω : KernelMatrices) :
    Ω.chirpK = ![Ω.A 0 0, Ω.A 0 1 + Ω.A 1 0, Ω.A 1 1, Ω.D 0 0 + Ω.D 1 0, Ω.D 0 1 + Ω.D 1 1] :=
  rfl

theorem KernelMatrices.chirpM_def (Ω : KernelMatrices) :
    Ω.chirpM = ![Ω.C 0 0, Ω.C 0 1 + Ω.C 1 0, Ω.C 1 1, Ω.E 0 0 + Ω.E 1 0, Ω.E 0 1 + Ω.E 1 1] :=
  rfl

/-- Real quadratic-plus-linear phase polynomial
$p_1 x_1^2 + p_2 x_1 x_2 + p_3 x_2^2 + p_4 x_1 + p_5 x_2$ on $\mathbb{R}^2$. -/
def quadPhase (p : Fin 5 → ℝ) (x : Vec2) : ℝ :=
  p 0 * (x 0) ^ 2 + p 1 * x 0 * x 1 + p 2 * (x 1) ^ 2 + p 3 * x 0 + p 4 * x 1

theorem quadPhase_def (p : Fin 5 → ℝ) (x : Vec2) :
    quadPhase p x =
      p 0 * (x 0) ^ 2 + p 1 * x 0 * x 1 + p 2 * (x 1) ^ 2 + p 3 * x 0 + p 4 * x 1 :=
  rfl

@[simp]
theorem quadPhase_zero_param (x : Vec2) : quadPhase 0 x = 0 := by
  simp [quadPhase]

@[simp]
theorem quadPhase_zero_vec (p : Fin 5 → ℝ) : quadPhase p 0 = 0 := by
  simp [quadPhase]

theorem quadPhase_add_param (p q : Fin 5 → ℝ) (x : Vec2) :
    quadPhase (p + q) x = quadPhase p x + quadPhase q x := by
  simp only [quadPhase, Pi.add_apply]
  ring

theorem quadPhase_sub_param (p q : Fin 5 → ℝ) (x : Vec2) :
    quadPhase (p - q) x = quadPhase p x - quadPhase q x := by
  simp only [quadPhase, Pi.sub_apply]
  ring

theorem quadPhase_neg_param (p : Fin 5 → ℝ) (x : Vec2) :
    quadPhase (-p) x = -quadPhase p x := by
  simp only [quadPhase, Pi.neg_apply]
  ring

/-- Unit-modulus two-dimensional quadratic chirp
$\mathcal{C}_{\mathbf{p}}(x_1, x_2) = \exp(i\,\mathrm{quadPhase}(\mathbf{p}, \mathbf{x}))$. -/
noncomputable def chirpC (p : Fin 5 → ℝ) (x : Vec2) : ℂ :=
  Complex.exp (Complex.I * (quadPhase p x : ℂ))

theorem chirpC_def (p : Fin 5 → ℝ) (x : Vec2) :
    chirpC p x = Complex.exp (Complex.I * (quadPhase p x : ℂ)) :=
  rfl

theorem chirpC_apply (p : Fin 5 → ℝ) (x : Vec2) :
    chirpC p x = Complex.exp (Complex.I * (quadPhase p x : ℂ)) :=
  rfl

@[simp]
theorem chirpC_zero_param (x : Vec2) : chirpC 0 x = 1 := by
  simp [chirpC]

@[simp]
theorem chirpC_zero_vec (p : Fin 5 → ℝ) : chirpC p 0 = 1 := by
  simp [chirpC]

theorem chirpC_add_param (p q : Fin 5 → ℝ) (x : Vec2) :
    chirpC (p + q) x = chirpC p x * chirpC q x := by
  simp only [chirpC, quadPhase_add_param, Complex.ofReal_add, mul_add, Complex.exp_add]

theorem chirpC_sub_param (p q : Fin 5 → ℝ) (x : Vec2) :
    chirpC (p - q) x = chirpC p x * chirpC (-q) x := by
  rw [sub_eq_add_neg, chirpC_add_param]

theorem star_chirpC (p : Fin 5 → ℝ) (x : Vec2) :
    star (chirpC p x) = chirpC (-p) x := by
  simp only [chirpC, quadPhase_neg_param, Complex.ofReal_neg, RCLike.star_def,
    ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring_nf

theorem chirpC_mul_star_chirpC (p q : Fin 5 → ℝ) (x : Vec2) :
    chirpC p x * star (chirpC q x) = chirpC (p - q) x := by
  rw [star_chirpC, ← chirpC_add_param, sub_eq_add_neg]

@[simp]
theorem norm_chirpC (p : Fin 5 → ℝ) (x : Vec2) : ‖chirpC p x‖ = 1 := by
  rw [chirpC, mul_comm, Complex.norm_exp_ofReal_mul_I]

theorem continuous_chirpC (p : Fin 5 → ℝ) : Continuous (chirpC p) := by
  unfold chirpC quadPhase
  fun_prop

theorem aestronglyMeasurable_chirpC (p : Fin 5 → ℝ) : AEStronglyMeasurable (chirpC p) volume :=
  (continuous_chirpC p).aestronglyMeasurable

/-- Complex square root factor $\sqrt{\det B}$ matching the paper's kernel prefactor
(real positive root when $\det B > 0$, imaginary root $i\sqrt{|\det B|}$ when $\det B < 0$,
so that $|\sqrt{\det B}|^2 = |\det B|$ for every invertible $B$). -/
noncomputable def sqrtDetC (B : Matrix (Fin 2) (Fin 2) ℝ) : ℂ :=
  if 0 ≤ B.det then (Real.sqrt B.det : ℂ) else Complex.I * (Real.sqrt (-B.det) : ℂ)

theorem normSq_sqrtDetC (B : Matrix (Fin 2) (Fin 2) ℝ) :
    sqrtDetC B * star (sqrtDetC B) = ((|B.det| : ℝ) : ℂ) := by
  unfold sqrtDetC
  split_ifs with h
  · rw [RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt h,
      abs_of_nonneg h]
  · push Not at h
    have hneg : 0 ≤ -B.det := by linarith
    rw [RCLike.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal, abs_of_neg h]
    calc
      Complex.I * (Real.sqrt (-B.det) : ℂ) * (-Complex.I * (Real.sqrt (-B.det) : ℂ))
        = (-(Complex.I ^ 2)) * ((Real.sqrt (-B.det) : ℂ) * (Real.sqrt (-B.det) : ℂ)) := by ring
      _ = 1 * ((Real.sqrt (-B.det) * Real.sqrt (-B.det) : ℝ) : ℂ) := by
          rw [Complex.I_sq, Complex.ofReal_mul]; ring
      _ = ((-B.det : ℝ) : ℂ) := by
          rw [one_mul, Real.mul_self_sqrt hneg, Complex.ofReal_neg]

/-- Bilinear form $\boldsymbol{\omega}^T B \mathbf{x}$ for $2 \times 2$ real matrix $B$. -/
def bilinForm (B : Matrix (Fin 2) (Fin 2) ℝ) (ω x : Vec2) : ℝ :=
  ω 0 * (B 0 0 * x 0 + B 0 1 * x 1) + ω 1 * (B 1 0 * x 0 + B 1 1 * x 1)

theorem bilinForm_def (B : Matrix (Fin 2) (Fin 2) ℝ) (ω x : Vec2) :
    bilinForm B ω x = ω 0 * (B 0 0 * x 0 + B 0 1 * x 1) + ω 1 * (B 1 0 * x 0 + B 1 1 * x 1) :=
  rfl

theorem bilinForm_symm {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.IsSymm) (ω x : Vec2) :
    bilinForm B ω x = bilinForm B x ω := by
  have h01 : B 1 0 = B 0 1 := by
    have := congr_fun (congr_fun hB 0) 1
    simpa using this
  simp only [bilinForm, h01]
  ring

/-- Quadratic form $\mathbf{v}^T M \mathbf{v}$ for a $2 \times 2$ real matrix $M$. -/
def quadForm (M : Matrix (Fin 2) (Fin 2) ℝ) (v : Vec2) : ℝ :=
  bilinForm M v v

theorem quadForm_def (M : Matrix (Fin 2) (Fin 2) ℝ) (v : Vec2) :
    quadForm M v = bilinForm M v v :=
  rfl

/-- Linear form $\vec{1}^T M \mathbf{v}$ where $\vec{1} = (1, 1)^T$. -/
def onesLinForm (M : Matrix (Fin 2) (Fin 2) ℝ) (v : Vec2) : ℝ :=
  (M 0 0 + M 1 0) * v 0 + (M 0 1 + M 1 1) * v 1

theorem onesLinForm_def (M : Matrix (Fin 2) (Fin 2) ℝ) (v : Vec2) :
    onesLinForm M v = (M 0 0 + M 1 0) * v 0 + (M 0 1 + M 1 1) * v 1 :=
  rfl

/-- Kernel $\mathcal{K}_\Omega(\mathbf{x}, \boldsymbol{\omega})$ of the 2D-NSQPFT. -/
noncomputable def nsqpftKernel (Ω : KernelMatrices) (x ω : Vec2) : ℂ :=
  (Complex.I * sqrtDetC Ω.B / (2 * Real.pi : ℂ)) *
    Complex.exp (Complex.I * ((quadForm Ω.A ω + bilinForm Ω.B ω x + quadForm Ω.C x +
      onesLinForm Ω.D ω + onesLinForm Ω.E x : ℝ) : ℂ))

theorem nsqpftKernel_def (Ω : KernelMatrices) (x ω : Vec2) :
    nsqpftKernel Ω x ω =
      (Complex.I * sqrtDetC Ω.B / (2 * Real.pi : ℂ)) *
        Complex.exp (Complex.I * ((quadForm Ω.A ω + bilinForm Ω.B ω x + quadForm Ω.C x +
          onesLinForm Ω.D ω + onesLinForm Ω.E x : ℝ) : ℂ)) :=
  rfl

/-- Component-wise factorization of $\mathcal{K}_\Omega(\mathbf{x}, \boldsymbol{\omega})$ in terms
of the quadratic chirps $\mathcal{C}_{\mathbf{k}}(\boldsymbol{\omega})$ and
$\mathcal{C}_{\mathbf{m}}(\mathbf{x})$. -/
theorem nsqpftKernel_eq_chirp (Ω : KernelMatrices) (x ω : Vec2) :
    nsqpftKernel Ω x ω =
      (Complex.I * sqrtDetC Ω.B / (2 * Real.pi : ℂ)) *
        chirpC Ω.chirpK ω * chirpC Ω.chirpM x *
        Complex.exp (Complex.I * ((x 0 * (ω 0 * Ω.B 0 0 + ω 1 * Ω.B 0 1) +
          x 1 * (ω 0 * Ω.B 0 1 + ω 1 * Ω.B 1 1) : ℝ) : ℂ)) := by
  have h10 : Ω.B 1 0 = Ω.B 0 1 := by
    have := congr_fun (congr_fun Ω.B_symm 0) 1
    simpa using this
  simp only [nsqpftKernel, chirpC, quadPhase, KernelMatrices.chirpK, KernelMatrices.chirpM,
    quadForm, bilinForm, onesLinForm, Matrix.cons_val_zero, Matrix.cons_val_one, h10]
  have hphase :
      (ω 0 * (Ω.A 0 0 * ω 0 + Ω.A 0 1 * ω 1) + ω 1 * (Ω.A 1 0 * ω 0 + Ω.A 1 1 * ω 1) +
        (ω 0 * (Ω.B 0 0 * x 0 + Ω.B 0 1 * x 1) + ω 1 * (Ω.B 0 1 * x 0 + Ω.B 1 1 * x 1)) +
        (x 0 * (Ω.C 0 0 * x 0 + Ω.C 0 1 * x 1) + x 1 * (Ω.C 1 0 * x 0 + Ω.C 1 1 * x 1)) +
        ((Ω.D 0 0 + Ω.D 1 0) * ω 0 + (Ω.D 0 1 + Ω.D 1 1) * ω 1) +
        ((Ω.E 0 0 + Ω.E 1 0) * x 0 + (Ω.E 0 1 + Ω.E 1 1) * x 1)) =
      (Ω.A 0 0 * ω 0 ^ 2 + (Ω.A 0 1 + Ω.A 1 0) * ω 0 * ω 1 + Ω.A 1 1 * ω 1 ^ 2 +
        (Ω.D 0 0 + Ω.D 1 0) * ω 0 + (Ω.D 0 1 + Ω.D 1 1) * ω 1) +
      (Ω.C 0 0 * x 0 ^ 2 + (Ω.C 0 1 + Ω.C 1 0) * x 0 * x 1 + Ω.C 1 1 * x 1 ^ 2 +
        (Ω.E 0 0 + Ω.E 1 0) * x 0 + (Ω.E 0 1 + Ω.E 1 1) * x 1) +
      (x 0 * (ω 0 * Ω.B 0 0 + ω 1 * Ω.B 0 1) + x 1 * (ω 0 * Ω.B 0 1 + ω 1 * Ω.B 1 1)) := by
    ring
  rw [hphase]
  push_cast
  simp only [mul_add, Complex.exp_add]
  ring

/-- Forward 2D-NSQPFT $\mathcal{Q}_\Omega[f](\boldsymbol{\omega})$. -/
noncomputable def nsqpft (Ω : KernelMatrices) (f : Vec2 → ℂ) (ω : Vec2) : ℂ :=
  ∫ x : Vec2, f x * nsqpftKernel Ω x ω

theorem nsqpft_def (Ω : KernelMatrices) (f : Vec2 → ℂ) (ω : Vec2) :
    nsqpft Ω f ω = ∫ x : Vec2, f x * nsqpftKernel Ω x ω :=
  rfl

/-- Inverse-kernel 2D-NSQPFT integral $\int_{\mathbb{R}^2} g(\boldsymbol{\omega})
\overline{\mathcal{K}_\Omega(\boldsymbol{\omega}, \mathbf{x})}\,d\boldsymbol{\omega}$
(to be multiplied by $\overline{\Lambda(B, 2)} = \frac{-i\overline{\sqrt{\det B}}}{2\pi}$). -/
noncomputable def invNsqpftRaw (Ω : KernelMatrices) (g : Vec2 → ℂ) (x : Vec2) : ℂ :=
  ∫ ω : Vec2, g ω * star (nsqpftKernel Ω ω x)

theorem invNsqpftRaw_def (Ω : KernelMatrices) (g : Vec2 → ℂ) (x : Vec2) :
    invNsqpftRaw Ω g x = ∫ ω : Vec2, g ω * star (nsqpftKernel Ω ω x) :=
  rfl

/-- Inverse 2D-NSQPFT operator $\mathcal{Q}_\Omega^{-1}[g](\mathbf{x}) =
\frac{-i\overline{\sqrt{\det B}}}{2\pi} \int_{\mathbb{R}^2} g(\boldsymbol{\omega})
\overline{\mathcal{K}_\Omega(\boldsymbol{\omega}, \mathbf{x})}\,d\boldsymbol{\omega}$. -/
noncomputable def invNsqpft (Ω : KernelMatrices) (g : Vec2 → ℂ) (x : Vec2) : ℂ :=
  (-Complex.I * star (sqrtDetC Ω.B) / (2 * Real.pi : ℂ)) * invNsqpftRaw Ω g x

theorem invNsqpft_def (Ω : KernelMatrices) (g : Vec2 → ℂ) (x : Vec2) :
    invNsqpft Ω g x =
      (-Complex.I * star (sqrtDetC Ω.B) / (2 * Real.pi : ℂ)) * invNsqpftRaw Ω g x :=
  rfl

/-- Spatial chirp-modulated signal $f_{\mathbf{m}}(\mathbf{t}) = f(\mathbf{t})
\mathcal{C}_{\mathbf{m}}(\mathbf{t})$. -/
noncomputable def chirpModM (Ω : KernelMatrices) (f : Vec2 → ℂ) (t : Vec2) : ℂ :=
  f t * chirpC Ω.chirpM t

/-- Frequency chirp-modulated signal $f_{\mathbf{k}}(\mathbf{t}) = f(\mathbf{t})
\mathcal{C}_{\mathbf{k}}(\mathbf{t})$. -/
noncomputable def chirpModK (Ω : KernelMatrices) (f : Vec2 → ℂ) (t : Vec2) : ℂ :=
  f t * chirpC Ω.chirpK t

@[simp]
theorem chirpModM_apply (Ω : KernelMatrices) (f : Vec2 → ℂ) (t : Vec2) :
    chirpModM Ω f t = f t * chirpC Ω.chirpM t :=
  rfl

@[simp]
theorem chirpModK_apply (Ω : KernelMatrices) (f : Vec2 → ℂ) (t : Vec2) :
    chirpModK Ω f t = f t * chirpC Ω.chirpK t :=
  rfl

/-- Two-Dimensional Non-Separable Quadratic Phase Wigner Distribution (2D-NSQPWD)
$\mathcal{W}_f^\Omega(\mathbf{x}, \boldsymbol{\omega})$ of a signal
$f : \mathbb{R}^2 \to \mathbb{C}$ with respect to matrix tuple $\Omega$. -/
noncomputable def nsqpwd (Ω : KernelMatrices) (f : Vec2 → ℂ) (x ω : Vec2) : ℂ :=
  (((|Ω.B.det| : ℝ) : ℂ) * chirpC (Ω.chirpK - Ω.chirpM) ω /
      ((2 * Real.pi : ℂ) ^ 2)) *
    ∫ ξ : Vec2, chirpModM Ω f (x + (1 / 2 : ℝ) • ξ) *
      star (chirpModK Ω f (x - (1 / 2 : ℝ) • ξ)) *
      Complex.exp (Complex.I * (bilinForm Ω.B ω ξ : ℂ))

theorem nsqpwd_def (Ω : KernelMatrices) (f : Vec2 → ℂ) (x ω : Vec2) :
    nsqpwd Ω f x ω =
      (((|Ω.B.det| : ℝ) : ℂ) * chirpC (Ω.chirpK - Ω.chirpM) ω /
          ((2 * Real.pi : ℂ) ^ 2)) *
        ∫ ξ : Vec2, chirpModM Ω f (x + (1 / 2 : ℝ) • ξ) *
          star (chirpModK Ω f (x - (1 / 2 : ℝ) • ξ)) *
          Complex.exp (Complex.I * (bilinForm Ω.B ω ξ : ℂ)) :=
  rfl

/-- Cross 2D-NSQPWD $\mathcal{W}_{f,g}^\Omega(\mathbf{x}, \boldsymbol{\omega})$ of two signals
$f, g : \mathbb{R}^2 \to \mathbb{C}$. -/
noncomputable def crossNsqpwd (Ω : KernelMatrices) (f g : Vec2 → ℂ) (x ω : Vec2) : ℂ :=
  (((|Ω.B.det| : ℝ) : ℂ) * chirpC (Ω.chirpK - Ω.chirpM) ω /
      ((2 * Real.pi : ℂ) ^ 2)) *
    ∫ ξ : Vec2, chirpModM Ω f (x + (1 / 2 : ℝ) • ξ) *
      star (chirpModK Ω g (x - (1 / 2 : ℝ) • ξ)) *
      Complex.exp (Complex.I * (bilinForm Ω.B ω ξ : ℂ))

theorem crossNsqpwd_def (Ω : KernelMatrices) (f g : Vec2 → ℂ) (x ω : Vec2) :
    crossNsqpwd Ω f g x ω =
      (((|Ω.B.det| : ℝ) : ℂ) * chirpC (Ω.chirpK - Ω.chirpM) ω /
          ((2 * Real.pi : ℂ) ^ 2)) *
        ∫ ξ : Vec2, chirpModM Ω f (x + (1 / 2 : ℝ) • ξ) *
          star (chirpModK Ω g (x - (1 / 2 : ℝ) • ξ)) *
          Complex.exp (Complex.I * (bilinForm Ω.B ω ξ : ℂ)) :=
  rfl

@[simp]
theorem crossNsqpwd_self (Ω : KernelMatrices) (f : Vec2 → ℂ) (x ω : Vec2) :
    crossNsqpwd Ω f f x ω = nsqpwd Ω f x ω :=
  rfl

/-- Classical two-dimensional Wigner distribution
$\mathcal{W}_f(\mathbf{x}, \boldsymbol{\omega}) = \int_{\mathbb{R}^2}
f(\mathbf{x} + \tfrac{1}{2}\boldsymbol{\xi})\overline{f(\mathbf{x} - \tfrac{1}{2}\boldsymbol{\xi})}
e^{-i(\omega_1 \tau + \omega_2 \eta)}\,d\boldsymbol{\xi}$. -/
noncomputable def classicalWigner2D (f : Vec2 → ℂ) (x ω : Vec2) : ℂ :=
  ∫ ξ : Vec2, f (x + (1 / 2 : ℝ) • ξ) * star (f (x - (1 / 2 : ℝ) • ξ)) *
    Complex.exp (-Complex.I * ((ω 0 * ξ 0 + ω 1 * ξ 1 : ℝ) : ℂ))

theorem classicalWigner2D_def (f : Vec2 → ℂ) (x ω : Vec2) :
    classicalWigner2D f x ω =
      ∫ ξ : Vec2, f (x + (1 / 2 : ℝ) • ξ) * star (f (x - (1 / 2 : ℝ) • ξ)) *
        Complex.exp (-Complex.I * ((ω 0 * ξ 0 + ω 1 * ξ 1 : ℝ) : ℂ)) :=
  rfl

/-- Classical two-dimensional cross-Wigner distribution
$\mathcal{W}_{f,g}(\mathbf{x}, \boldsymbol{\omega})$. -/
noncomputable def classicalCrossWigner2D (f g : Vec2 → ℂ) (x ω : Vec2) : ℂ :=
  ∫ ξ : Vec2, f (x + (1 / 2 : ℝ) • ξ) * star (g (x - (1 / 2 : ℝ) • ξ)) *
    Complex.exp (-Complex.I * ((ω 0 * ξ 0 + ω 1 * ξ 1 : ℝ) : ℂ))

theorem classicalCrossWigner2D_def (f g : Vec2 → ℂ) (x ω : Vec2) :
    classicalCrossWigner2D f g x ω =
      ∫ ξ : Vec2, f (x + (1 / 2 : ℝ) • ξ) * star (g (x - (1 / 2 : ℝ) • ξ)) *
        Complex.exp (-Complex.I * ((ω 0 * ξ 0 + ω 1 * ξ 1 : ℝ) : ℂ)) :=
  rfl

theorem classicalCrossWigner2D_self (f : Vec2 → ℂ) (x ω : Vec2) :
    classicalCrossWigner2D f f x ω = classicalWigner2D f x ω :=
  rfl

/-- Two-dimensional Short-Time Fourier Transform (STFT)
$S_{f,g}(\mathbf{x}, \boldsymbol{\omega}) = \int_{\mathbb{R}^2}
f(\boldsymbol{\xi})\,g(\boldsymbol{\xi} - \mathbf{x})\,e^{-i\boldsymbol{\omega}^T\boldsymbol{\xi}}\,
d\boldsymbol{\xi}$. -/
noncomputable def stft2D (f g : Vec2 → ℂ) (x ω : Vec2) : ℂ :=
  ∫ ξ : Vec2, f ξ * g (ξ - x) * Complex.exp (-Complex.I * ((ω 0 * ξ 0 + ω 1 * ξ 1 : ℝ) : ℂ))

theorem stft2D_def (f g : Vec2 → ℂ) (x ω : Vec2) :
    stft2D f g x ω =
      ∫ ξ : Vec2, f ξ * g (ξ - x) * Complex.exp (-Complex.I * ((ω 0 * ξ 0 + ω 1 * ξ 1 : ℝ) : ℂ)) :=
  rfl

/-- Kernel-product identity connecting the direct kernel integral formulation of the 2D-NSQPWD
with its chirp-modulated representation. -/
theorem nsqpftKernel_prod_eq (Ω : KernelMatrices) (x ξ ω : Vec2) :
    nsqpftKernel Ω (x + (1 / 2 : ℝ) • ξ) ω *
        star (nsqpftKernel Ω ω (x - (1 / 2 : ℝ) • ξ)) =
      (((|Ω.B.det| : ℝ) : ℂ) * chirpC (Ω.chirpK - Ω.chirpM) ω / ((2 * Real.pi : ℂ) ^ 2)) *
        chirpC Ω.chirpM (x + (1 / 2 : ℝ) • ξ) *
        star (chirpC Ω.chirpK (x - (1 / 2 : ℝ) • ξ)) *
        Complex.exp (Complex.I * (bilinForm Ω.B ω ξ : ℂ)) := by
  rw [nsqpftKernel_eq_chirp Ω (x + (1 / 2 : ℝ) • ξ) ω,
    nsqpftKernel_eq_chirp Ω ω (x - (1 / 2 : ℝ) • ξ)]
  have h10 : Ω.B 1 0 = Ω.B 0 1 := by
    have := congr_fun (congr_fun Ω.B_symm 0) 1
    simpa using this
  have hpref :
      (Complex.I * sqrtDetC Ω.B / (2 * Real.pi : ℂ)) *
        star (Complex.I * sqrtDetC Ω.B / (2 * Real.pi : ℂ)) =
      ((|Ω.B.det| : ℝ) : ℂ) / ((2 * Real.pi : ℂ) ^ 2) := by
    have hdet : sqrtDetC Ω.B * star (sqrtDetC Ω.B) = ((|Ω.B.det| : ℝ) : ℂ) := normSq_sqrtDetC Ω.B
    rw [RCLike.star_def, map_div₀, map_mul, Complex.conj_I]
    rw [RCLike.star_def] at hdet
    have hpi : (starRingEnd ℂ) (2 * (Real.pi : ℂ)) = 2 * (Real.pi : ℂ) := by
      simp [map_ofNat]
    calc
      (Complex.I * sqrtDetC Ω.B / (2 * Real.pi : ℂ)) *
          (-Complex.I * (starRingEnd ℂ) (sqrtDetC Ω.B) / (starRingEnd ℂ) (2 * Real.pi : ℂ))
        = (-(Complex.I ^ 2)) * (sqrtDetC Ω.B * (starRingEnd ℂ) (sqrtDetC Ω.B)) /
            ((2 * Real.pi : ℂ) * (starRingEnd ℂ) (2 * Real.pi : ℂ)) := by ring
      _ = 1 * ((|Ω.B.det| : ℝ) : ℂ) / ((2 * Real.pi : ℂ) ^ 2) := by
          rw [Complex.I_sq, hdet, hpi]; ring
      _ = ((|Ω.B.det| : ℝ) : ℂ) / ((2 * Real.pi : ℂ) ^ 2) := by ring
  have hexp :
      Complex.exp (Complex.I * (((x + (1 / 2 : ℝ) • ξ) 0 * (ω 0 * Ω.B 0 0 + ω 1 * Ω.B 0 1) +
        (x + (1 / 2 : ℝ) • ξ) 1 * (ω 0 * Ω.B 0 1 + ω 1 * Ω.B 1 1) : ℝ) : ℂ)) *
      star (Complex.exp (Complex.I * ((ω 0 * ((x - (1 / 2 : ℝ) • ξ) 0 * Ω.B 0 0 +
        (x - (1 / 2 : ℝ) • ξ) 1 * Ω.B 0 1) + ω 1 * ((x - (1 / 2 : ℝ) • ξ) 0 * Ω.B 0 1 +
        (x - (1 / 2 : ℝ) • ξ) 1 * Ω.B 1 1) : ℝ) : ℂ))) =
      Complex.exp (Complex.I * (bilinForm Ω.B ω ξ : ℂ)) := by
    rw [RCLike.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
      ← Complex.exp_add]
    congr 1
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, bilinForm, h10]
    push_cast
    ring
  have hchirp :
      chirpC Ω.chirpK ω * star (chirpC Ω.chirpM ω) = chirpC (Ω.chirpK - Ω.chirpM) ω :=
    chirpC_mul_star_chirpC _ _ _
  calc
    (Complex.I * sqrtDetC Ω.B / (2 * Real.pi : ℂ)) * chirpC Ω.chirpK ω *
        chirpC Ω.chirpM (x + (1 / 2 : ℝ) • ξ) *
        Complex.exp (Complex.I * (((x + (1 / 2 : ℝ) • ξ) 0 * (ω 0 * Ω.B 0 0 + ω 1 * Ω.B 0 1) +
          (x + (1 / 2 : ℝ) • ξ) 1 * (ω 0 * Ω.B 0 1 + ω 1 * Ω.B 1 1) : ℝ) : ℂ)) *
        star ((Complex.I * sqrtDetC Ω.B / (2 * Real.pi : ℂ)) *
          chirpC Ω.chirpK (x - (1 / 2 : ℝ) • ξ) * chirpC Ω.chirpM ω *
          Complex.exp (Complex.I * ((ω 0 * ((x - (1 / 2 : ℝ) • ξ) 0 * Ω.B 0 0 +
            (x - (1 / 2 : ℝ) • ξ) 1 * Ω.B 0 1) + ω 1 * ((x - (1 / 2 : ℝ) • ξ) 0 * Ω.B 0 1 +
            (x - (1 / 2 : ℝ) • ξ) 1 * Ω.B 1 1) : ℝ) : ℂ)))
      = ((Complex.I * sqrtDetC Ω.B / (2 * Real.pi : ℂ)) *
          star (Complex.I * sqrtDetC Ω.B / (2 * Real.pi : ℂ))) *
        (chirpC Ω.chirpK ω * star (chirpC Ω.chirpM ω)) *
        chirpC Ω.chirpM (x + (1 / 2 : ℝ) • ξ) *
        star (chirpC Ω.chirpK (x - (1 / 2 : ℝ) • ξ)) *
        (Complex.exp (Complex.I * (((x + (1 / 2 : ℝ) • ξ) 0 * (ω 0 * Ω.B 0 0 + ω 1 * Ω.B 0 1) +
          (x + (1 / 2 : ℝ) • ξ) 1 * (ω 0 * Ω.B 0 1 + ω 1 * Ω.B 1 1) : ℝ) : ℂ)) *
        star (Complex.exp (Complex.I * ((ω 0 * ((x - (1 / 2 : ℝ) • ξ) 0 * Ω.B 0 0 +
          (x - (1 / 2 : ℝ) • ξ) 1 * Ω.B 0 1) + ω 1 * ((x - (1 / 2 : ℝ) • ξ) 0 * Ω.B 0 1 +
          (x - (1 / 2 : ℝ) • ξ) 1 * Ω.B 1 1) : ℝ) : ℂ)))) := by
          simp only [star_mul']; ring
    _ = (((|Ω.B.det| : ℝ) : ℂ) * chirpC (Ω.chirpK - Ω.chirpM) ω / ((2 * Real.pi : ℂ) ^ 2)) *
        chirpC Ω.chirpM (x + (1 / 2 : ℝ) • ξ) *
        star (chirpC Ω.chirpK (x - (1 / 2 : ℝ) • ξ)) *
        Complex.exp (Complex.I * (bilinForm Ω.B ω ξ : ℂ)) := by
      rw [hpref, hchirp, hexp]
      ring

/-- Equivalence between the direct kernel-product integral formulation and the chirp-modulated
representation of `nsqpwd`. -/
theorem nsqpwd_eq_kernel_integral (Ω : KernelMatrices) (f : Vec2 → ℂ) (x ω : Vec2) :
    nsqpwd Ω f x ω =
      ∫ ξ : Vec2, f (x + (1 / 2 : ℝ) • ξ) * star (f (x - (1 / 2 : ℝ) • ξ)) *
        nsqpftKernel Ω (x + (1 / 2 : ℝ) • ξ) ω *
        star (nsqpftKernel Ω ω (x - (1 / 2 : ℝ) • ξ)) := by
  rw [nsqpwd_def, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [mul_assoc (f _ * star (f _)), nsqpftKernel_prod_eq, chirpModM_apply, chirpModK_apply,
    star_mul']
  ring

/-- Concrete matrix parameter tuple $\Omega_0$ used in the single- and bi-component 2D-LFM
signal examples. -/
noncomputable def concreteOmega0 : KernelMatrices where
  A := Matrix.of ![![1, -5], ![5, 1]]
  B := Matrix.of ![![2, 1], ![1, 4]]
  C := Matrix.of ![![1, -(13 / 7)], ![13 / 7, 1]]
  D := Matrix.of ![![2, 1], ![2, 5]]
  E := Matrix.of ![![1, 2], ![3, 4]]
  B_symm := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  B_det_ne_zero := by
    norm_num [Matrix.det_fin_two]

/-- Concrete matrix parameter tuple $\Omega_1$ used in the tri-component 2D-LFM signal
example. -/
noncomputable def concreteOmega1 : KernelMatrices where
  A := Matrix.of ![![1, -(1 / 7)], ![1 / 7, 1]]
  B := Matrix.of ![![2, 1], ![1, 4]]
  C := Matrix.of ![![1, -(19 / 5)], ![19 / 5, 1]]
  D := Matrix.of ![![4, 5], ![0, 7]]
  E := Matrix.of ![![2, 7], ![2, 5]]
  B_symm := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  B_det_ne_zero := by
    norm_num [Matrix.det_fin_two]

theorem concreteOmega0_A : concreteOmega0.A = Matrix.of ![![1, -5], ![5, 1]] := rfl
theorem concreteOmega0_B : concreteOmega0.B = Matrix.of ![![2, 1], ![1, 4]] := rfl
theorem concreteOmega0_C : concreteOmega0.C = Matrix.of ![![1, -(13 / 7)], ![13 / 7, 1]] := rfl
theorem concreteOmega0_D : concreteOmega0.D = Matrix.of ![![2, 1], ![2, 5]] := rfl
theorem concreteOmega0_E : concreteOmega0.E = Matrix.of ![![1, 2], ![3, 4]] := rfl

theorem concreteOmega1_A : concreteOmega1.A = Matrix.of ![![1, -(1 / 7)], ![1 / 7, 1]] := rfl
theorem concreteOmega1_B : concreteOmega1.B = Matrix.of ![![2, 1], ![1, 4]] := rfl
theorem concreteOmega1_C : concreteOmega1.C = Matrix.of ![![1, -(19 / 5)], ![19 / 5, 1]] := rfl
theorem concreteOmega1_D : concreteOmega1.D = Matrix.of ![![4, 5], ![0, 7]] := rfl
theorem concreteOmega1_E : concreteOmega1.E = Matrix.of ![![2, 7], ![2, 5]] := rfl

end Papers.arxiv_2509_19310
