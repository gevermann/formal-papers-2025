module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Baki Keskin, "Inverse nodal problems for Dirac differential operators with jump condition",
arXiv:2503.01403 (v1), https://arxiv.org/abs/2503.01403. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Discontinuous Dirac Differential Boundary Value Problem

Formalizes the discontinuous Dirac boundary value problem $L$ on $(0, \pi)$ with an interior
jump condition at $x = \pi / 2$ (equations (1)–(4) of arXiv:2503.01403v1), together with its
matrix formulation, jump parameters $\sigma^\pm$, integrated potential $\rho(x)$, and the
definitions of Dirac solutions, eigenfunctions, and eigenvalues.

## Main declarations

- `Papers.«arxiv-2503.01403».diracMatrixB`, `Papers.«arxiv-2503.01403».potentialMatrix`: the
  $2 \times 2$ Dirac matrix $B$ and diagonal potential matrix $\Omega(x)$ in equation (1).
- `Papers.«arxiv-2503.01403».sigmaPlus`, `Papers.«arxiv-2503.01403».sigmaMinus`: jump parameters
  $\sigma^\pm = \frac{1}{2}(\sigma \pm \sigma^{-1})$.
- `Papers.«arxiv-2503.01403».rho`: integrated potential $\rho(x) = \int_0^x V(t)\,dt$.
- `Papers.«arxiv-2503.01403».DiscontinuousDiracProblem`: boundary value problem $L$ on $(0, \pi)$
  with $\theta, \beta \in [0, \pi)$, $\sigma > 0$, $m \in \mathbb{R}$, and $V \in W_2^1(0, \pi)$
  satisfying $\int_0^\pi V(t)\,dt = 0$.
- `Papers.«arxiv-2503.01403».IsDiracSolution`, `Papers.«arxiv-2503.01403».IsEigenfunction`,
  `Papers.«arxiv-2503.01403».IsEigenvalue`: solutions of (1) with jump condition (4) and
  eigenfunctions/eigenvalues under boundary conditions (2)–(3).

## Source correspondence

- Equations (1)–(4), parameters, and potential decomposition $p = V + m, q = V - m$:
  `main.tex`, lines 71–108 and 192–207.

## Formalization notes

None in Section 1 definitions.
-/

@[expose] public section

open Complex MeasureTheory Set Filter intervalIntegral
open scoped Matrix Topology NNReal

namespace Papers.arxiv_2503_01403

/-! ### Matrices, Jump Parameters, and Integrated Potential -/

/-- The skew-symmetric $2 \times 2$ Dirac matrix $B = \begin{pmatrix} 0 & 1 \\ -1 & 0
\end{pmatrix}$ in equation (1). -/
def diracMatrixB : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0

@[simp]
lemma diracMatrixB_zero_zero : diracMatrixB 0 0 = 0 := rfl

@[simp]
lemma diracMatrixB_zero_one : diracMatrixB 0 1 = 1 := rfl

@[simp]
lemma diracMatrixB_one_zero : diracMatrixB 1 0 = -1 := rfl

@[simp]
lemma diracMatrixB_one_one : diracMatrixB 1 1 = 0 := rfl

/-- The diagonal $2 \times 2$ potential matrix $\Omega(x) = \mathrm{diag}(p(x), q(x))$ in
equation (1). -/
def potentialMatrix (p q : ℝ → ℝ) (x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then p x else if i = 1 ∧ j = 1 then q x else 0

@[simp]
lemma potentialMatrix_zero_zero (p q : ℝ → ℝ) (x : ℝ) : potentialMatrix p q x 0 0 = p x := rfl

@[simp]
lemma potentialMatrix_zero_one (p q : ℝ → ℝ) (x : ℝ) : potentialMatrix p q x 0 1 = 0 := rfl

@[simp]
lemma potentialMatrix_one_zero (p q : ℝ → ℝ) (x : ℝ) : potentialMatrix p q x 1 0 = 0 := rfl

@[simp]
lemma potentialMatrix_one_one (p q : ℝ → ℝ) (x : ℝ) : potentialMatrix p q x 1 1 = q x := rfl

/-- The transmission combination $\sigma^+ = \frac{1}{2}(\sigma + \sigma^{-1})$. -/
noncomputable def sigmaPlus (σ : ℝ) : ℝ := (σ + σ⁻¹) / 2

/-- The reflection combination $\sigma^- = \frac{1}{2}(\sigma - \sigma^{-1})$. -/
noncomputable def sigmaMinus (σ : ℝ) : ℝ := (σ - σ⁻¹) / 2

lemma sigmaPlus_def (σ : ℝ) : sigmaPlus σ = (σ + σ⁻¹) / 2 := rfl

lemma sigmaMinus_def (σ : ℝ) : sigmaMinus σ = (σ - σ⁻¹) / 2 := rfl

lemma sigmaPlus_add_sigmaMinus (σ : ℝ) : sigmaPlus σ + sigmaMinus σ = σ := by
  simp only [sigmaPlus, sigmaMinus]; ring

lemma sigmaPlus_sub_sigmaMinus (σ : ℝ) : sigmaPlus σ - sigmaMinus σ = σ⁻¹ := by
  simp only [sigmaPlus, sigmaMinus]; ring

lemma one_le_sigmaPlus {σ : ℝ} (hσ : 0 < σ) : 1 ≤ sigmaPlus σ := by
  have hsq : 0 ≤ (σ - 1) ^ 2 := sq_nonneg _
  rw [sigmaPlus, le_div_iff₀ two_pos, one_mul]
  have hmul : 2 * σ ≤ (σ + σ⁻¹) * σ := by
    calc 2 * σ ≤ σ ^ 2 + 1 := by nlinarith
      _ = (σ + σ⁻¹) * σ := by field_simp [hσ.ne']
  exact le_of_mul_le_mul_right hmul hσ

lemma sigmaPlus_pos {σ : ℝ} (hσ : 0 < σ) : 0 < sigmaPlus σ :=
  lt_of_lt_of_le zero_lt_one (one_le_sigmaPlus hσ)

lemma sigmaPlus_ne_zero {σ : ℝ} (hσ : 0 < σ) : sigmaPlus σ ≠ 0 :=
  (sigmaPlus_pos hσ).ne'

lemma abs_sigmaMinus_lt_sigmaPlus {σ : ℝ} (hσ : 0 < σ) : |sigmaMinus σ| < sigmaPlus σ := by
  rw [abs_lt]
  refine ⟨?_, ?_⟩
  · simp only [sigmaPlus, sigmaMinus]; linarith
  · have : 0 < σ⁻¹ := inv_pos.mpr hσ
    simp only [sigmaPlus, sigmaMinus]; linarith

/-- The integrated potential $\rho(x) = \int_0^x V(t)\,dt$. -/
noncomputable def rho (V : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, V t

lemma rho_def (V : ℝ → ℝ) (x : ℝ) : rho V x = ∫ t in (0 : ℝ)..x, V t := rfl

@[simp]
lemma rho_zero (V : ℝ → ℝ) : rho V 0 = 0 := by
  simp [rho]

lemma hasDerivAt_rho {V : ℝ → ℝ} (hV : Continuous V) (x : ℝ) :
    HasDerivAt (rho V) (V x) x :=
  integral_hasDerivAt_right (hV.intervalIntegrable 0 x)
    (hV.stronglyMeasurableAtFilter _ _) hV.continuousAt

lemma continuous_rho {V : ℝ → ℝ} (hV : Continuous V) : Continuous (rho V) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_rho hV x).continuousAt

/-! ### Boundary Value Problem $L$ and Eigenvalue Definition -/

/-- A discontinuous Dirac boundary value problem $L$ on $(0, \pi)$ with jump condition at
$x = \pi / 2$ (equations (1)–(4)):
$$B Y'(x) + \Omega(x) Y(x) = \mu Y(x), \qquad \Omega(x) = \mathrm{diag}(V(x) + m, V(x) - m),$$
with boundary angles $\theta, \beta \in [0, \pi)$, jump parameter $\sigma > 0$, particle mass
$m \in \mathbb{R}$, and potential $V \in W_2^1(0, \pi)$ normalized by $\int_0^\pi V(t)\,dt = 0$. -/
@[ext]
structure DiscontinuousDiracProblem where
  /-- Boundary angle $\theta \in [0, \pi)$ at $x = 0$ in equation (2). -/
  θ : ℝ
  /-- Boundary angle $\beta \in [0, \pi)$ at $x = \pi$ in equation (3). -/
  β : ℝ
  /-- Interior jump parameter $\sigma > 0$ at $x = \pi / 2$ in equation (4). -/
  σ : ℝ
  /-- Particle mass $m \in \mathbb{R}$ in $\Omega(x) = \mathrm{diag}(V(x) + m, V(x) - m)$. -/
  m : ℝ
  /-- Potential function $V : \mathbb{R} \to \mathbb{R}$. -/
  V : ℝ → ℝ
  /-- Assumption $0 \le \theta < \pi$. -/
  hθ : 0 ≤ θ ∧ θ < Real.pi
  /-- Assumption $0 \le \beta < \pi$. -/
  hβ : 0 ≤ β ∧ β < Real.pi
  /-- Assumption $\sigma \in \mathbb{R}^+$. -/
  hσ : 0 < σ
  /-- Continuity of $V$ (Sobolev embedding $W_2^1(0, \pi) \hookrightarrow C([0, \pi])$). -/
  hV_cont : Continuous V
  /-- Existence of weak derivative $V' \in L^2(0, \pi)$ with fundamental theorem relation on
  $[0, \pi]$, characterizing $V \in W_2^1(0, \pi)$. -/
  hV_sobolev : ∃ V' : ℝ → ℝ,
    MemLp V' 2 (volume.restrict (Ioc (0 : ℝ) Real.pi)) ∧
      ∀ x ∈ Icc (0 : ℝ) Real.pi, V x - V 0 = ∫ t in (0 : ℝ)..x, V' t
  /-- Mean-zero normalization $\int_0^\pi V(t)\,dt = 0$. -/
  hV_mean : ∫ t in (0 : ℝ)..Real.pi, V t = 0

namespace DiscontinuousDiracProblem

/-- Diagonal potential matrix $\Omega(x) = \mathrm{diag}(V(x) + m, V(x) - m)$ of $L$. -/
def potential (L : DiscontinuousDiracProblem) (x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  potentialMatrix (fun t ↦ L.V t + L.m) (fun t ↦ L.V t - L.m) x

@[simp]
lemma rho_pi (L : DiscontinuousDiracProblem) : rho L.V Real.pi = 0 :=
  L.hV_mean

lemma hasDerivAt_rho (L : DiscontinuousDiracProblem) (x : ℝ) :
    HasDerivAt (rho L.V) (L.V x) x :=
  Papers.arxiv_2503_01403.hasDerivAt_rho L.hV_cont x

lemma continuous_rho (L : DiscontinuousDiracProblem) : Continuous (rho L.V) :=
  Papers.arxiv_2503_01403.continuous_rho L.hV_cont

end DiscontinuousDiracProblem

/-- A piecewise-$C^1$ pair $(y_{1,L}, y_{2,L})$ on $[0, \pi / 2]$ and $(y_{1,R}, y_{2,R})$ on
$[\pi / 2, \pi]$ is a solution of the discontinuous Dirac system (1) with jump condition (4)
at spectral parameter $\mu \in \mathbb{C}$. -/
def IsDiracSolution (L : DiscontinuousDiracProblem) (μ : ℂ)
    (y₁L y₂L y₁R y₂R : ℝ → ℂ) : Prop :=
  ContinuousOn y₁L (Icc 0 (Real.pi / 2)) ∧
  ContinuousOn y₂L (Icc 0 (Real.pi / 2)) ∧
  ContinuousOn y₁R (Icc (Real.pi / 2) Real.pi) ∧
  ContinuousOn y₂R (Icc (Real.pi / 2) Real.pi) ∧
  (∀ x ∈ Icc (0 : ℝ) (Real.pi / 2),
    HasDerivWithinAt y₁L ((L.V x - L.m : ℝ) * y₂L x - μ * y₂L x) (Icc 0 (Real.pi / 2)) x ∧
    HasDerivWithinAt y₂L (μ * y₁L x - (L.V x + L.m : ℝ) * y₁L x) (Icc 0 (Real.pi / 2)) x) ∧
  (∀ x ∈ Icc (Real.pi / 2) Real.pi,
    HasDerivWithinAt y₁R ((L.V x - L.m : ℝ) * y₂R x - μ * y₂R x) (Icc (Real.pi / 2) Real.pi) x ∧
    HasDerivWithinAt y₂R (μ * y₁R x - (L.V x + L.m : ℝ) * y₁R x) (Icc (Real.pi / 2) Real.pi) x) ∧
  y₁R (Real.pi / 2) = (L.σ : ℂ) * y₁L (Real.pi / 2) ∧
  y₂R (Real.pi / 2) = (L.σ⁻¹ : ℂ) * y₂L (Real.pi / 2)

/-- Verify that `IsDiracSolution` is equivalent to the matrix differential equation
$B Y'(x) + \Omega(x) Y(x) = \mu Y(x)$ (equation (1)) plus the jump condition (4). -/
lemma isDiracSolution_matrix_iff (L : DiscontinuousDiracProblem) (μ : ℂ)
    {y₁L y₂L y₁R y₂R dy₁L dy₂L dy₁R dy₂R : ℝ → ℂ}
    (hc₁L : ContinuousOn y₁L (Icc 0 (Real.pi / 2)))
    (hc₂L : ContinuousOn y₂L (Icc 0 (Real.pi / 2)))
    (hc₁R : ContinuousOn y₁R (Icc (Real.pi / 2) Real.pi))
    (hc₂R : ContinuousOn y₂R (Icc (Real.pi / 2) Real.pi))
    (hd₁L : ∀ x ∈ Icc (0 : ℝ) (Real.pi / 2),
      HasDerivWithinAt y₁L (dy₁L x) (Icc 0 (Real.pi / 2)) x)
    (hd₂L : ∀ x ∈ Icc (0 : ℝ) (Real.pi / 2),
      HasDerivWithinAt y₂L (dy₂L x) (Icc 0 (Real.pi / 2)) x)
    (hd₁R : ∀ x ∈ Icc (Real.pi / 2) Real.pi,
      HasDerivWithinAt y₁R (dy₁R x) (Icc (Real.pi / 2) Real.pi) x)
    (hd₂R : ∀ x ∈ Icc (Real.pi / 2) Real.pi,
      HasDerivWithinAt y₂R (dy₂R x) (Icc (Real.pi / 2) Real.pi) x)
    (hj₁ : y₁R (Real.pi / 2) = (L.σ : ℂ) * y₁L (Real.pi / 2))
    (hj₂ : y₂R (Real.pi / 2) = (L.σ⁻¹ : ℂ) * y₂L (Real.pi / 2)) :
    IsDiracSolution L μ y₁L y₂L y₁R y₂R ↔
      (∀ x ∈ Icc (0 : ℝ) (Real.pi / 2),
        (diracMatrixB.map Complex.ofReal) *ᵥ ![dy₁L x, dy₂L x] +
          ((L.potential x).map Complex.ofReal) *ᵥ ![y₁L x, y₂L x] =
            μ • ![y₁L x, y₂L x]) ∧
      (∀ x ∈ Icc (Real.pi / 2) Real.pi,
        (diracMatrixB.map Complex.ofReal) *ᵥ ![dy₁R x, dy₂R x] +
          ((L.potential x).map Complex.ofReal) *ᵥ ![y₁R x, y₂R x] =
            μ • ![y₁R x, y₂R x]) := by
  have huniqueL : ∀ x ∈ Icc (0 : ℝ) (Real.pi / 2),
      UniqueDiffWithinAt ℝ (Icc 0 (Real.pi / 2)) x := fun x hx ↦
    uniqueDiffOn_Icc (by linarith [Real.pi_pos]) x hx
  have huniqueR : ∀ x ∈ Icc (Real.pi / 2) Real.pi,
      UniqueDiffWithinAt ℝ (Icc (Real.pi / 2) Real.pi) x := fun x hx ↦
    uniqueDiffOn_Icc (by linarith [Real.pi_pos]) x hx
  constructor
  · rintro ⟨_, _, _, _, hodeL, hodeR, _, _⟩
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · obtain ⟨h1, h2⟩ := hodeL x hx
      have e1 : dy₁L x = (L.V x - L.m : ℝ) * y₂L x - μ * y₂L x :=
        (huniqueL x hx).eq_deriv _ (hd₁L x hx) h1
      have e2 : dy₂L x = μ * y₁L x - (L.V x + L.m : ℝ) * y₁L x :=
        (huniqueL x hx).eq_deriv _ (hd₂L x hx) h2
      ext i; fin_cases i
      · simp [diracMatrixB, DiscontinuousDiracProblem.potential, potentialMatrix,
          Matrix.mulVec, dotProduct, Fin.sum_univ_two, e2]
      · simp [diracMatrixB, DiscontinuousDiracProblem.potential, potentialMatrix,
          Matrix.mulVec, dotProduct, Fin.sum_univ_two, e1]
    · obtain ⟨h1, h2⟩ := hodeR x hx
      have e1 : dy₁R x = (L.V x - L.m : ℝ) * y₂R x - μ * y₂R x :=
        (huniqueR x hx).eq_deriv _ (hd₁R x hx) h1
      have e2 : dy₂R x = μ * y₁R x - (L.V x + L.m : ℝ) * y₁R x :=
        (huniqueR x hx).eq_deriv _ (hd₂R x hx) h2
      ext i; fin_cases i
      · simp [diracMatrixB, DiscontinuousDiracProblem.potential, potentialMatrix,
          Matrix.mulVec, dotProduct, Fin.sum_univ_two, e2]
      · simp [diracMatrixB, DiscontinuousDiracProblem.potential, potentialMatrix,
          Matrix.mulVec, dotProduct, Fin.sum_univ_two, e1]
  · rintro ⟨hmL, hmR⟩
    refine ⟨hc₁L, hc₂L, hc₁R, hc₂R, fun x hx ↦ ?_, fun x hx ↦ ?_, hj₁, hj₂⟩
    · have row0 := congr_fun (hmL x hx) 0
      have row1 := congr_fun (hmL x hx) 1
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
        diracMatrixB_zero_zero, diracMatrixB_zero_one, diracMatrixB_one_zero,
        diracMatrixB_one_one, DiscontinuousDiracProblem.potential, potentialMatrix_zero_zero,
        potentialMatrix_zero_one, potentialMatrix_one_zero, potentialMatrix_one_one,
        Complex.ofReal_zero, Complex.ofReal_one, Complex.ofReal_neg, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, zero_mul, one_mul, neg_one_mul, add_zero, zero_add] at row0 row1
      refine ⟨?_, ?_⟩
      · convert hd₁L x hx using 1
        linear_combination row1
      · convert hd₂L x hx using 1
        linear_combination -row0
    · have row0 := congr_fun (hmR x hx) 0
      have row1 := congr_fun (hmR x hx) 1
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
        diracMatrixB_zero_zero, diracMatrixB_zero_one, diracMatrixB_one_zero,
        diracMatrixB_one_one, DiscontinuousDiracProblem.potential, potentialMatrix_zero_zero,
        potentialMatrix_zero_one, potentialMatrix_one_zero, potentialMatrix_one_one,
        Complex.ofReal_zero, Complex.ofReal_one, Complex.ofReal_neg, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, zero_mul, one_mul, neg_one_mul, add_zero, zero_add] at row0 row1
      refine ⟨?_, ?_⟩
      · convert hd₁R x hx using 1
        linear_combination row1
      · convert hd₂R x hx using 1
        linear_combination -row0

/-- An eigenfunction of $L$ at spectral parameter $\mu \in \mathbb{C}$ is a nontrivial solution
of (1) and (4) satisfying the boundary conditions (2) at $x = 0$ and (3) at $x = \pi$. -/
def IsEigenfunction (L : DiscontinuousDiracProblem) (μ : ℂ)
    (y₁L y₂L y₁R y₂R : ℝ → ℂ) : Prop :=
  IsDiracSolution L μ y₁L y₂L y₁R y₂R ∧
  y₁L 0 * (Real.sin L.θ : ℂ) + y₂L 0 * (Real.cos L.θ : ℂ) = 0 ∧
  y₁R Real.pi * (Real.sin L.β : ℂ) + y₂R Real.pi * (Real.cos L.β : ℂ) = 0 ∧
  (y₁L 0 ≠ 0 ∨ y₂L 0 ≠ 0)

/-- $\mu \in \mathbb{C}$ is an eigenvalue of $L$ if it admits an eigenfunction. -/
def IsEigenvalue (L : DiscontinuousDiracProblem) (μ : ℂ) : Prop :=
  ∃ y₁L y₂L y₁R y₂R : ℝ → ℂ, IsEigenfunction L μ y₁L y₂L y₁R y₂R

end Papers.arxiv_2503_01403
