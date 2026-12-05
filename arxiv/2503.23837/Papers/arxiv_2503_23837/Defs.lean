module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuriy Golovaty, Rostyslav Hryniv, Stanislav
   Lavrynenko, "Transmission resonances in scattering by $\delta'$-like combs", arXiv:2503.23837
   (v1), https://arxiv.org/abs/2503.23837, DOI: https://doi.org/10.1088/1751-8121/ade7da.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Setting of the Scattering Problem and Transfer Matrices for $\delta'_\theta$-Combs

Core definitions and basic transfer-matrix identities for the one-dimensional Schrödinger
operator with a $\delta'_\theta$-comb potential (`arXiv:2503.23837v1`, Sections 2–3).

## Main declarations

- `HasDeltaPrimeInterface`, `InDeltaPrimeCombDomain`: point-interaction interface conditions
  $\psi(a+0) = \theta \psi(a-0)$ and $\psi'(a+0) = \theta^{-1}\psi'(a-0)$ on
  $\mathbb{R} \setminus X_h$.
- `HasLeftScatteringAsymptotics`, `HasRightScatteringAsymptotics`: incoming/outgoing plane-wave
  asymptotics for left and right scattering solutions.
- `singleTransferMatrix`, `combTransferMatrix`: single-site transfer matrix $M(\theta, z)$ and
  $n$-site comb transfer matrix $M_n(\theta, k) = M(\theta, (n-1)k)\cdots M(\theta, 0)$.
- `InSU11`: membership of a $2\times 2$ complex matrix in $SU(1,1)$.
- `invTransmissionAmp`, `reflOverTransAmp`, `transmissionAmp`, `reflectionAmp`, `transmissionProb`:
  scattering amplitudes $t_n(\theta, k)$, $r_n(\theta, k)$ and transmission probability
  $T_n(\theta, k) = |t_n(\theta, k)|^2$.

## Source correspondence

- `main.tex`, Section 2 (`\label{sec:setting}`,
  eqs. `(2.1)`–`(2.11)`), and Section 3 (`\label{sec:transfer-matrix}`, eqs. `(3.1)`–`(3.5)`).

## Formalization notes

- In eq. `(2.10)` (`main.tex:269`), the right asymptotic region after setting $h = 1$ is written
  $x > (n-1)h$ instead of $x > n - 1$; we formalize eq. `(2.10)` at $h = 1$ with $x > n - 1$.
-/

public section

namespace Papers.arxiv_2503_23837

open Complex Filter Topology

/-! ### Point-interaction interface conditions and scattering asymptotics (Section 2) -/

/-- Point-interaction interface condition of $\delta'_\theta$-type at $x = a$:
$\psi(a+0) = \theta \psi(a-0)$ and $\psi'(a+0) = \theta^{-1} \psi'(a-0)$
(`main.tex`, eqs. `(1.2)`, `(2.5)`, `(2.9)`). -/
def HasDeltaPrimeInterface (θ : ℝ) (ψ ψ' : ℝ → ℂ) (a : ℝ) : Prop :=
  ∃ ψL ψR dψL dψR : ℂ,
    Tendsto ψ (nhdsWithin a (Set.Iio a)) (nhds ψL) ∧
    Tendsto ψ (nhdsWithin a (Set.Ioi a)) (nhds ψR) ∧
    Tendsto ψ' (nhdsWithin a (Set.Iio a)) (nhds dψL) ∧
    Tendsto ψ' (nhdsWithin a (Set.Ioi a)) (nhds dψR) ∧
    ψR = (θ : ℂ) * ψL ∧
    dψR = ((θ⁻¹ : ℝ) : ℂ) * dψL

/-- Domain condition for the $\delta'_\theta$-comb Hamiltonian with $n$ interaction centers
$X_h = \{jh : 0 \le j < n\}$ (`main.tex`, eqs. `(2.4)`–`(2.5)`). -/
def InDeltaPrimeCombDomain (θ h : ℝ) (n : ℕ) (ψ ψ' : ℝ → ℂ) : Prop :=
  ∀ j : ℕ, j < n → HasDeltaPrimeInterface θ ψ ψ' ((j : ℝ) * h)

/-- Left scattering asymptotics on $\mathbb{R} \setminus X_h$:
$\psi_-(x) = e^{ikx} + r e^{-ikx}$ for $x < 0$ and $\psi_-(x) = t e^{ikx}$ for $x > (n-1)h$
(`main.tex`, eqs. `(2.6)`, `(2.10)`). -/
def HasLeftScatteringAsymptotics (h k : ℝ) (n : ℕ) (r t : ℂ) (ψ : ℝ → ℂ) : Prop :=
  (∀ x : ℝ, x < 0 →
      ψ x = Complex.exp (Complex.I * k * x) + r * Complex.exp (-Complex.I * k * x)) ∧
  (∀ x : ℝ, ((n : ℝ) - 1) * h < x →
      ψ x = t * Complex.exp (Complex.I * k * x))

/-- Right scattering asymptotics on $\mathbb{R} \setminus X_h$:
$\psi_+(x) = t e^{ikx}$ for $x < 0$ and $\psi_+(x) = e^{ikx} + r e^{-ikx}$ for $x > (n-1)h$
(`main.tex`, eq. `(2.7)`). -/
def HasRightScatteringAsymptotics (h k : ℝ) (n : ℕ) (r t : ℂ) (ψ : ℝ → ℂ) : Prop :=
  (∀ x : ℝ, x < 0 →
      ψ x = t * Complex.exp (Complex.I * k * x)) ∧
  (∀ x : ℝ, ((n : ℝ) - 1) * h < x →
      ψ x = Complex.exp (Complex.I * k * x) + r * Complex.exp (-Complex.I * k * x))

theorem hasDeltaPrimeInterface_iff (θ : ℝ) (ψ ψ' : ℝ → ℂ) (a : ℝ) :
    HasDeltaPrimeInterface θ ψ ψ' a ↔
      ∃ ψL ψR dψL dψR : ℂ,
        Tendsto ψ (nhdsWithin a (Set.Iio a)) (nhds ψL) ∧
        Tendsto ψ (nhdsWithin a (Set.Ioi a)) (nhds ψR) ∧
        Tendsto ψ' (nhdsWithin a (Set.Iio a)) (nhds dψL) ∧
        Tendsto ψ' (nhdsWithin a (Set.Ioi a)) (nhds dψR) ∧
        ψR = (θ : ℂ) * ψL ∧
        dψR = ((θ⁻¹ : ℝ) : ℂ) * dψL :=
  Iff.rfl

theorem inDeltaPrimeCombDomain_iff (θ h : ℝ) (n : ℕ) (ψ ψ' : ℝ → ℂ) :
    InDeltaPrimeCombDomain θ h n ψ ψ' ↔
      ∀ j : ℕ, j < n → HasDeltaPrimeInterface θ ψ ψ' ((j : ℝ) * h) :=
  Iff.rfl

theorem hasLeftScatteringAsymptotics_iff (h k : ℝ) (n : ℕ) (r t : ℂ) (ψ : ℝ → ℂ) :
    HasLeftScatteringAsymptotics h k n r t ψ ↔
      (∀ x : ℝ, x < 0 →
          ψ x = Complex.exp (Complex.I * k * x) + r * Complex.exp (-Complex.I * k * x)) ∧
      (∀ x : ℝ, ((n : ℝ) - 1) * h < x →
          ψ x = t * Complex.exp (Complex.I * k * x)) :=
  Iff.rfl

theorem hasRightScatteringAsymptotics_iff (h k : ℝ) (n : ℕ) (r t : ℂ) (ψ : ℝ → ℂ) :
    HasRightScatteringAsymptotics h k n r t ψ ↔
      (∀ x : ℝ, x < 0 →
          ψ x = t * Complex.exp (Complex.I * k * x)) ∧
      (∀ x : ℝ, ((n : ℝ) - 1) * h < x →
          ψ x = Complex.exp (Complex.I * k * x) + r * Complex.exp (-Complex.I * k * x)) :=
  Iff.rfl

/-! ### Single-site and $n$-site transfer matrices (Section 3) -/

/-- Single-site $\delta'_\theta$ transfer matrix $M(\theta, z)$ (`main.tex`, eq. `(3.1)`):
$$M(\theta, z) = \frac{1}{2\theta}
\begin{bmatrix}
\theta^2 + 1 & (\theta^2 - 1)e^{-2iz} \\
(\theta^2 - 1)e^{2iz} & \theta^2 + 1
\end{bmatrix}.$$ -/
@[expose] noncomputable def singleTransferMatrix (θ z : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j =>
    let c : ℂ := ((1 / (2 * θ) : ℝ) : ℂ)
    match i, j with
    | 0, 0 => c * (((θ ^ 2 + 1 : ℝ) : ℂ))
    | 0, 1 => c * (((θ ^ 2 - 1 : ℝ) : ℂ)) * Complex.exp (-2 * Complex.I * (z : ℂ))
    | 1, 0 => c * (((θ ^ 2 - 1 : ℝ) : ℂ)) * Complex.exp (2 * Complex.I * (z : ℂ))
    | 1, 1 => c * (((θ ^ 2 + 1 : ℝ) : ℂ))

theorem singleTransferMatrix_def (θ z : ℝ) :
    singleTransferMatrix θ z =
      Matrix.of fun i j =>
        let c : ℂ := ((1 / (2 * θ) : ℝ) : ℂ)
        match i, j with
        | 0, 0 => c * (((θ ^ 2 + 1 : ℝ) : ℂ))
        | 0, 1 => c * (((θ ^ 2 - 1 : ℝ) : ℂ)) * Complex.exp (-2 * Complex.I * (z : ℂ))
        | 1, 0 => c * (((θ ^ 2 - 1 : ℝ) : ℂ)) * Complex.exp (2 * Complex.I * (z : ℂ))
        | 1, 1 => c * (((θ ^ 2 + 1 : ℝ) : ℂ)) :=
  rfl

@[simp]
theorem singleTransferMatrix_apply_00 (θ z : ℝ) :
    singleTransferMatrix θ z 0 0 =
      ((1 / (2 * θ) : ℝ) : ℂ) * (((θ ^ 2 + 1 : ℝ) : ℂ)) :=
  rfl

@[simp]
theorem singleTransferMatrix_apply_01 (θ z : ℝ) :
    singleTransferMatrix θ z 0 1 =
      ((1 / (2 * θ) : ℝ) : ℂ) * (((θ ^ 2 - 1 : ℝ) : ℂ)) *
        Complex.exp (-2 * Complex.I * (z : ℂ)) :=
  rfl

@[simp]
theorem singleTransferMatrix_apply_10 (θ z : ℝ) :
    singleTransferMatrix θ z 1 0 =
      ((1 / (2 * θ) : ℝ) : ℂ) * (((θ ^ 2 - 1 : ℝ) : ℂ)) *
        Complex.exp (2 * Complex.I * (z : ℂ)) :=
  rfl

@[simp]
theorem singleTransferMatrix_apply_11 (θ z : ℝ) :
    singleTransferMatrix θ z 1 1 =
      ((1 / (2 * θ) : ℝ) : ℂ) * (((θ ^ 2 + 1 : ℝ) : ℂ)) :=
  rfl

/-- Plane-wave matching across a single $\delta'_\theta$ interaction at $x = a$
(`main.tex:289-306`): if $\psi(x) = \alpha_1 e^{ikx} + \alpha_2 e^{-ikx}$ for $x < a$ and
$\psi(x) = \beta_1 e^{ikx} + \beta_2 e^{-ikx}$ for $x > a$ with $k \neq 0$ and $\theta \neq 0$,
then the interface condition at $x = a$ holds if and only if
$\vec{\beta} = M(\theta, a k) \vec{\alpha}$. -/
theorem planeWave_interface_iff_singleTransferMatrix
    {θ a k : ℝ} (hθ : θ ≠ 0) (hk : k ≠ 0) (α₁ α₂ β₁ β₂ : ℂ) :
    (β₁ * Complex.exp (Complex.I * k * a) + β₂ * Complex.exp (-Complex.I * k * a) =
        (θ : ℂ) *
          (α₁ * Complex.exp (Complex.I * k * a) + α₂ * Complex.exp (-Complex.I * k * a)) ∧
      Complex.I * k *
          (β₁ * Complex.exp (Complex.I * k * a) - β₂ * Complex.exp (-Complex.I * k * a)) =
        ((θ⁻¹ : ℝ) : ℂ) *
          (Complex.I * k *
            (α₁ * Complex.exp (Complex.I * k * a) - α₂ * Complex.exp (-Complex.I * k * a)))) ↔
      (β₁ = singleTransferMatrix θ (a * k) 0 0 * α₁ +
            singleTransferMatrix θ (a * k) 0 1 * α₂ ∧
        β₂ = singleTransferMatrix θ (a * k) 1 0 * α₁ +
            singleTransferMatrix θ (a * k) 1 1 * α₂) := by
  have hθC : (θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ
  have hik : (Complex.I * (k : ℂ)) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hk)
  have hexp_p : Complex.exp (Complex.I * (k : ℂ) * (a : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have hexp_m : Complex.exp (-Complex.I * (k : ℂ) * (a : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have hexp_rel1 :
      Complex.exp (-2 * Complex.I * ((a : ℂ) * (k : ℂ))) *
        Complex.exp (Complex.I * (k : ℂ) * (a : ℂ)) =
      Complex.exp (-Complex.I * (k : ℂ) * (a : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  have hexp_rel2 :
      Complex.exp (2 * Complex.I * ((a : ℂ) * (k : ℂ))) *
        Complex.exp (-Complex.I * (k : ℂ) * (a : ℂ)) =
      Complex.exp (Complex.I * (k : ℂ) * (a : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  simp only [singleTransferMatrix_apply_00, singleTransferMatrix_apply_01,
    singleTransferMatrix_apply_10, singleTransferMatrix_apply_11, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_add,
    Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_inv]
  constructor
  · rintro ⟨h1, h2⟩
    have h2' :
        β₁ * Complex.exp (Complex.I * k * a) - β₂ * Complex.exp (-Complex.I * k * a) =
          (θ : ℂ)⁻¹ *
            (α₁ * Complex.exp (Complex.I * k * a) - α₂ * Complex.exp (-Complex.I * k * a)) := by
      have : Complex.I * (k : ℂ) *
            (β₁ * Complex.exp (Complex.I * k * a) - β₂ * Complex.exp (-Complex.I * k * a)) =
          Complex.I * (k : ℂ) * ((θ : ℂ)⁻¹ *
            (α₁ * Complex.exp (Complex.I * k * a) - α₂ * Complex.exp (-Complex.I * k * a))) := by
        linear_combination h2
      exact mul_left_cancel₀ hik this
    have hsum :
        2 * (β₁ * Complex.exp (Complex.I * k * a)) =
          ((θ : ℂ) + (θ : ℂ)⁻¹) * (α₁ * Complex.exp (Complex.I * k * a)) +
            ((θ : ℂ) - (θ : ℂ)⁻¹) * (α₂ * Complex.exp (-Complex.I * k * a)) := by
      linear_combination h1 + h2'
    have hdiff :
        2 * (β₂ * Complex.exp (-Complex.I * k * a)) =
          ((θ : ℂ) - (θ : ℂ)⁻¹) * (α₁ * Complex.exp (Complex.I * k * a)) +
            ((θ : ℂ) + (θ : ℂ)⁻¹) * (α₂ * Complex.exp (-Complex.I * k * a)) := by
      linear_combination h1 - h2'
    refine ⟨?_, ?_⟩
    · apply mul_right_cancel₀ (mul_ne_zero (two_ne_zero' ℂ) hexp_p)
      calc
        β₁ * (2 * Complex.exp (Complex.I * k * a))
            = 2 * (β₁ * Complex.exp (Complex.I * k * a)) := by ring
        _ = ((θ : ℂ) + (θ : ℂ)⁻¹) * (α₁ * Complex.exp (Complex.I * k * a)) +
              ((θ : ℂ) - (θ : ℂ)⁻¹) * (α₂ * Complex.exp (-Complex.I * k * a)) := hsum
        _ = ((θ : ℂ) + (θ : ℂ)⁻¹) * (α₁ * Complex.exp (Complex.I * k * a)) +
              ((θ : ℂ) - (θ : ℂ)⁻¹) *
                (α₂ * (Complex.exp (-2 * Complex.I * ((a : ℂ) * (k : ℂ))) *
                  Complex.exp (Complex.I * k * a))) := by
              rw [hexp_rel1]
        _ = (1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 + 1) * α₁ +
              1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 - 1) *
                Complex.exp (-2 * Complex.I * ((a : ℂ) * (k : ℂ))) * α₂) *
              (2 * Complex.exp (Complex.I * k * a)) := by
              field_simp [hθC]
    · apply mul_right_cancel₀ (mul_ne_zero (two_ne_zero' ℂ) hexp_m)
      calc
        β₂ * (2 * Complex.exp (-Complex.I * k * a))
            = 2 * (β₂ * Complex.exp (-Complex.I * k * a)) := by ring
        _ = ((θ : ℂ) - (θ : ℂ)⁻¹) * (α₁ * Complex.exp (Complex.I * k * a)) +
              ((θ : ℂ) + (θ : ℂ)⁻¹) * (α₂ * Complex.exp (-Complex.I * k * a)) := hdiff
        _ = ((θ : ℂ) - (θ : ℂ)⁻¹) *
              (α₁ * (Complex.exp (2 * Complex.I * ((a : ℂ) * (k : ℂ))) *
                Complex.exp (-Complex.I * k * a))) +
              ((θ : ℂ) + (θ : ℂ)⁻¹) * (α₂ * Complex.exp (-Complex.I * k * a)) := by
              rw [hexp_rel2]
        _ = (1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 - 1) *
                Complex.exp (2 * Complex.I * ((a : ℂ) * (k : ℂ))) * α₁ +
              1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 + 1) * α₂) *
              (2 * Complex.exp (-Complex.I * k * a)) := by
              field_simp [hθC]
  · rintro ⟨hβ1, hβ2⟩
    rw [hβ1, hβ2]
    refine ⟨?_, ?_⟩
    · calc
        (1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 + 1) * α₁ +
            1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 - 1) *
              Complex.exp (-2 * Complex.I * ((a : ℂ) * (k : ℂ))) * α₂) *
            Complex.exp (Complex.I * k * a) +
          (1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 - 1) *
              Complex.exp (2 * Complex.I * ((a : ℂ) * (k : ℂ))) * α₁ +
            1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 + 1) * α₂) *
            Complex.exp (-Complex.I * k * a)
          = 1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 + 1) * α₁ *
              Complex.exp (Complex.I * k * a) +
            1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 - 1) * α₂ *
              (Complex.exp (-2 * Complex.I * ((a : ℂ) * (k : ℂ))) *
                Complex.exp (Complex.I * k * a)) +
            1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 - 1) * α₁ *
              (Complex.exp (2 * Complex.I * ((a : ℂ) * (k : ℂ))) *
                Complex.exp (-Complex.I * k * a)) +
            1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 + 1) * α₂ *
              Complex.exp (-Complex.I * k * a) := by ring
        _ = 1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 + 1) * α₁ *
              Complex.exp (Complex.I * k * a) +
            1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 - 1) * α₂ *
              Complex.exp (-Complex.I * k * a) +
            1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 - 1) * α₁ *
              Complex.exp (Complex.I * k * a) +
            1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 + 1) * α₂ *
              Complex.exp (-Complex.I * k * a) := by rw [hexp_rel1, hexp_rel2]
        _ = (θ : ℂ) *
              (α₁ * Complex.exp (Complex.I * k * a) +
                α₂ * Complex.exp (-Complex.I * k * a)) := by
              field_simp [hθC]
              ring
    · calc
        Complex.I * (k : ℂ) *
          ((1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 + 1) * α₁ +
              1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 - 1) *
                Complex.exp (-2 * Complex.I * ((a : ℂ) * (k : ℂ))) * α₂) *
              Complex.exp (Complex.I * k * a) -
            (1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 - 1) *
                Complex.exp (2 * Complex.I * ((a : ℂ) * (k : ℂ))) * α₁ +
              1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 + 1) * α₂) *
              Complex.exp (-Complex.I * k * a))
          = Complex.I * (k : ℂ) *
              (1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 + 1) * α₁ *
                Complex.exp (Complex.I * k * a) +
              1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 - 1) * α₂ *
                (Complex.exp (-2 * Complex.I * ((a : ℂ) * (k : ℂ))) *
                  Complex.exp (Complex.I * k * a)) -
              1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 - 1) * α₁ *
                (Complex.exp (2 * Complex.I * ((a : ℂ) * (k : ℂ))) *
                  Complex.exp (-Complex.I * k * a)) -
              1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 + 1) * α₂ *
                Complex.exp (-Complex.I * k * a)) := by ring
        _ = Complex.I * (k : ℂ) *
              (1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 + 1) * α₁ *
                Complex.exp (Complex.I * k * a) +
              1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 - 1) * α₂ *
                Complex.exp (-Complex.I * k * a) -
              1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 - 1) * α₁ *
                Complex.exp (Complex.I * k * a) -
              1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 + 1) * α₂ *
                Complex.exp (-Complex.I * k * a)) := by rw [hexp_rel1, hexp_rel2]
        _ = (θ : ℂ)⁻¹ *
              (Complex.I * (k : ℂ) *
                (α₁ * Complex.exp (Complex.I * k * a) -
                  α₂ * Complex.exp (-Complex.I * k * a))) := by
              field_simp [hθC]
              ring

/-- $n$-site transfer matrix $M_n(\theta, k) = M(\theta, (n-1)k)\cdots M(\theta, k) M(\theta, 0)$
for the unit-spacing $\delta'_\theta$-comb (`main.tex`, eq. `(3.3)`). -/
@[expose] noncomputable def combTransferMatrix (θ k : ℝ) : ℕ → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => 1
  | n + 1 => singleTransferMatrix θ ((n : ℝ) * k) * combTransferMatrix θ k n

@[simp]
theorem combTransferMatrix_zero (θ k : ℝ) :
    combTransferMatrix θ k 0 = 1 :=
  rfl

@[simp]
theorem combTransferMatrix_succ (θ k : ℝ) (n : ℕ) :
    combTransferMatrix θ k (n + 1) =
      singleTransferMatrix θ ((n : ℝ) * k) * combTransferMatrix θ k n :=
  rfl

theorem combTransferMatrix_one (θ k : ℝ) :
    combTransferMatrix θ k 1 = singleTransferMatrix θ 0 := by
  simp

/-! ### $SU(1,1)$ structure and scattering amplitudes (Section 3) -/

/-- Membership of a $2 \times 2$ complex matrix in $SU(1,1)$ (`main.tex:320-326`):
$$M = \begin{bmatrix} z_1 & \bar{z}_2 \\ z_2 & \bar{z}_1 \end{bmatrix},
\qquad |z_1|^2 - |z_2|^2 = 1.$$ -/
def InSU11 (M : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  M 1 1 = star (M 0 0) ∧
  M 0 1 = star (M 1 0) ∧
  Complex.normSq (M 0 0) - Complex.normSq (M 1 0) = 1

theorem inSU11_iff {M : Matrix (Fin 2) (Fin 2) ℂ} :
    InSU11 M ↔
      M 1 1 = star (M 0 0) ∧
      M 0 1 = star (M 1 0) ∧
      Complex.normSq (M 0 0) - Complex.normSq (M 1 0) = 1 :=
  Iff.rfl

private lemma star_mul_self_eq_normSq (z : ℂ) :
    star z * z = (Complex.normSq z : ℂ) := by
  rw [Complex.star_def, Complex.conj_mul', Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

theorem inSU11_one : InSU11 (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  refine ⟨by simp, by simp, ?_⟩
  simp

theorem InSU11.det_eq_one {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : InSU11 M) :
    M.det = 1 := by
  rcases hM with ⟨h11, h01, hnorm⟩
  rw [Matrix.det_fin_two, h11, h01, mul_comm (M 0 0),
    star_mul_self_eq_normSq, star_mul_self_eq_normSq]
  exact_mod_cast hnorm

theorem InSU11.mul {A B : Matrix (Fin 2) (Fin 2) ℂ} (hA : InSU11 A) (hB : InSU11 B) :
    InSU11 (A * B) := by
  rcases hA with ⟨hA11, hA01, hAnorm⟩
  rcases hB with ⟨hB11, hB01, hBnorm⟩
  refine ⟨?_, ?_, ?_⟩
  · simp [Matrix.mul_apply, Fin.sum_univ_two, hA11, hA01, hB11, hB01, add_comm]
  · simp [Matrix.mul_apply, Fin.sum_univ_two, hA11, hA01, hB11, hB01, add_comm]
  · have h00 : (A * B) 0 0 = A 0 0 * B 0 0 + star (A 1 0) * B 1 0 := by
      simp [Matrix.mul_apply, Fin.sum_univ_two, hA01]
    have h10 : (A * B) 1 0 = A 1 0 * B 0 0 + star (A 0 0) * B 1 0 := by
      simp [Matrix.mul_apply, Fin.sum_univ_two, hA11]
    rw [h00, h10]
    simp only [Complex.normSq_add, Complex.normSq_mul, Complex.star_def, Complex.normSq_conj]
    have hcross :
        (A 0 0 * B 0 0 * starRingEnd ℂ (starRingEnd ℂ (A 1 0) * B 1 0)).re =
          (A 1 0 * B 0 0 * starRingEnd ℂ (starRingEnd ℂ (A 0 0) * B 1 0)).re := by
      congr 1
      simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
      ring
    have hprod :
        (Complex.normSq (A 0 0) - Complex.normSq (A 1 0)) *
          (Complex.normSq (B 0 0) - Complex.normSq (B 1 0)) = 1 := by
      rw [hAnorm, hBnorm, mul_one]
    linarith [hcross, hprod]

theorem InSU11.entry11_ne_zero {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : InSU11 M) :
    M 1 1 ≠ 0 := by
  intro h0
  rcases hM with ⟨h11, _, hnorm⟩
  have h00 : M 0 0 = 0 := by
    apply star_injective
    rw [← h11, h0, star_zero]
  rw [h00] at hnorm
  simp only [Complex.normSq_zero, zero_sub] at hnorm
  have hnonneg : 0 ≤ Complex.normSq (M 1 0) := Complex.normSq_nonneg _
  linarith

theorem singleTransferMatrix_inSU11 {θ : ℝ} (hθ : θ ≠ 0) (z : ℝ) :
    InSU11 (singleTransferMatrix θ z) := by
  refine ⟨?_, ?_, ?_⟩
  · simp
  · simp only [singleTransferMatrix_apply_01, singleTransferMatrix_apply_10, Complex.star_def,
      map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_ofNat, Complex.conj_I]
    ring_nf
  · simp only [singleTransferMatrix_apply_00, singleTransferMatrix_apply_10, Complex.normSq_mul,
      Complex.normSq_ofReal]
    have hexp : Complex.normSq (Complex.exp (2 * Complex.I * (z : ℂ))) = 1 := by
      have : 2 * Complex.I * (z : ℂ) = ((2 * z : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [this, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]
    rw [hexp, mul_one]
    field_simp [hθ]
    ring

theorem combTransferMatrix_inSU11 {θ : ℝ} (hθ : θ ≠ 0) (k : ℝ) (n : ℕ) :
    InSU11 (combTransferMatrix θ k n) := by
  induction n with
  | zero => exact inSU11_one
  | succ n ih => exact (singleTransferMatrix_inSU11 hθ ((n : ℝ) * k)).mul ih

/-- Reciprocal transmission amplitude $1 / t_n(\theta, k) = (M_n(\theta, k))_{1,1}$
(`main.tex`, eq. `(3.4)`). -/
@[expose] noncomputable def invTransmissionAmp (θ k : ℝ) (n : ℕ) : ℂ :=
  combTransferMatrix θ k n 1 1

/-- Ratio $r_n(\theta, k) / t_n(\theta, k) = -(M_n(\theta, k))_{1,0}$
(`main.tex`, eq. `(3.4)`). -/
@[expose] noncomputable def reflOverTransAmp (θ k : ℝ) (n : ℕ) : ℂ :=
  -combTransferMatrix θ k n 1 0

/-- Left transmission amplitude $t_n(\theta, k)$ (`main.tex`, eqs. `(3.2)`, `(3.4)`). -/
@[expose] noncomputable def transmissionAmp (θ k : ℝ) (n : ℕ) : ℂ :=
  (invTransmissionAmp θ k n)⁻¹

/-- Left reflection amplitude $r_n(\theta, k)$ (`main.tex`, eqs. `(3.2)`, `(3.4)`). -/
@[expose] noncomputable def reflectionAmp (θ k : ℝ) (n : ℕ) : ℂ :=
  reflOverTransAmp θ k n * transmissionAmp θ k n

/-- Transmission probability $T_n(\theta, k) = |t_n(\theta, k)|^2$ (`main.tex`, eq. `(2.11)`). -/
@[expose] noncomputable def transmissionProb (θ k : ℝ) (n : ℕ) : ℝ :=
  Complex.normSq (transmissionAmp θ k n)

theorem invTransmissionAmp_def (θ k : ℝ) (n : ℕ) :
    invTransmissionAmp θ k n = combTransferMatrix θ k n 1 1 :=
  rfl

theorem reflOverTransAmp_def (θ k : ℝ) (n : ℕ) :
    reflOverTransAmp θ k n = -combTransferMatrix θ k n 1 0 :=
  rfl

theorem transmissionAmp_def (θ k : ℝ) (n : ℕ) :
    transmissionAmp θ k n = (invTransmissionAmp θ k n)⁻¹ :=
  rfl

theorem reflectionAmp_def (θ k : ℝ) (n : ℕ) :
    reflectionAmp θ k n = reflOverTransAmp θ k n * transmissionAmp θ k n :=
  rfl

theorem transmissionProb_def (θ k : ℝ) (n : ℕ) :
    transmissionProb θ k n = Complex.normSq (transmissionAmp θ k n) :=
  rfl

theorem invTransmissionAmp_ne_zero {θ : ℝ} (hθ : θ ≠ 0) (k : ℝ) (n : ℕ) :
    invTransmissionAmp θ k n ≠ 0 :=
  (combTransferMatrix_inSU11 hθ k n).entry11_ne_zero

theorem transmissionAmp_ne_zero {θ : ℝ} (hθ : θ ≠ 0) (k : ℝ) (n : ℕ) :
    transmissionAmp θ k n ≠ 0 :=
  inv_ne_zero (invTransmissionAmp_ne_zero hθ k n)

theorem inv_transmissionAmp_eq (θ k : ℝ) (n : ℕ) :
    (transmissionAmp θ k n)⁻¹ = invTransmissionAmp θ k n :=
  inv_inv _

theorem reflectionAmp_div_transmissionAmp {θ : ℝ} (hθ : θ ≠ 0) (k : ℝ) (n : ℕ) :
    reflectionAmp θ k n / transmissionAmp θ k n = reflOverTransAmp θ k n := by
  rw [reflectionAmp_def, mul_div_cancel_right₀ _ (transmissionAmp_ne_zero hθ k n)]

theorem transmissionProb_eq_inv_normSq (θ k : ℝ) (n : ℕ) :
    transmissionProb θ k n = (Complex.normSq (invTransmissionAmp θ k n))⁻¹ := by
  rw [transmissionProb_def, transmissionAmp_def, Complex.normSq_inv]

theorem transmissionProb_eq_inv_one_add_normSq {θ : ℝ} (hθ : θ ≠ 0) (k : ℝ) (n : ℕ) :
    transmissionProb θ k n = (1 + Complex.normSq (reflOverTransAmp θ k n))⁻¹ := by
  have hSU := combTransferMatrix_inSU11 hθ k n
  rcases hSU with ⟨h11, _, hnorm⟩
  rw [transmissionProb_eq_inv_normSq θ k n, invTransmissionAmp_def, reflOverTransAmp_def,
    h11, Complex.star_def, Complex.normSq_conj, Complex.normSq_neg]
  congr 1
  linarith

/-- Transfer-matrix representation in terms of $t_n(\theta, k)$ and $r_n(\theta, k)$
(`main.tex`, eq. `(3.4)`). -/
theorem combTransferMatrix_eq_scattering_repr {θ : ℝ} (hθ : θ ≠ 0) (k : ℝ) (n : ℕ) :
    combTransferMatrix θ k n =
      Matrix.of fun i j =>
        match i, j with
        | 0, 0 => (star (transmissionAmp θ k n))⁻¹
        | 0, 1 => -(star (reflectionAmp θ k n)) / (star (transmissionAmp θ k n))
        | 1, 0 => -(reflectionAmp θ k n) / (transmissionAmp θ k n)
        | 1, 1 => (transmissionAmp θ k n)⁻¹ := by
  have hSU := combTransferMatrix_inSU11 hθ k n
  rcases hSU with ⟨h11, h01, _⟩
  have ht : transmissionAmp θ k n ≠ 0 := transmissionAmp_ne_zero hθ k n
  have hstar_t : star (transmissionAmp θ k n) ≠ 0 := star_ne_zero.mpr ht
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [Matrix.of_apply, inv_transmissionAmp_eq θ k n, invTransmissionAmp_def, ← star_inv₀]
    exact star_injective (by simpa using h11.symm)
  · simp only [Matrix.of_apply, reflectionAmp_def, reflOverTransAmp_def, star_mul,
      div_eq_mul_inv, star_neg]
    calc
      combTransferMatrix θ k n 0 1 = star (combTransferMatrix θ k n 1 0) := h01
      _ = -(star (transmissionAmp θ k n) * -star (combTransferMatrix θ k n 1 0)) *
            (star (transmissionAmp θ k n))⁻¹ := by
          field_simp [hstar_t]
  · simp only [Matrix.of_apply, reflectionAmp_def, reflOverTransAmp_def, div_eq_mul_inv]
    field_simp [ht]
    rfl
  · simp [inv_transmissionAmp_eq θ k n, invTransmissionAmp_def]

/-- Transfer-matrix scattering relation (`main.tex`, eq. `(3.2)`):
$M_n(\theta, k) [1, r_n(\theta, k)]^\top = [t_n(\theta, k), 0]^\top$. -/
theorem combTransferMatrix_mul_scattering_vec {θ : ℝ} (hθ : θ ≠ 0) (k : ℝ) (n : ℕ) :
    (combTransferMatrix θ k n 0 0 * 1 + combTransferMatrix θ k n 0 1 * reflectionAmp θ k n =
        transmissionAmp θ k n) ∧
      (combTransferMatrix θ k n 1 0 * 1 + combTransferMatrix θ k n 1 1 * reflectionAmp θ k n =
        0) := by
  have hrepr := combTransferMatrix_eq_scattering_repr hθ k n
  have ht : transmissionAmp θ k n ≠ 0 := transmissionAmp_ne_zero hθ k n
  have hstar_t : star (transmissionAmp θ k n) ≠ 0 := star_ne_zero.mpr ht
  have hSU := combTransferMatrix_inSU11 hθ k n
  rcases hSU with ⟨h11, _, hnorm⟩
  have hnorm_t : Complex.normSq (transmissionAmp θ k n) +
      Complex.normSq (reflectionAmp θ k n) = 1 := by
    rw [reflectionAmp_def, Complex.normSq_mul, reflOverTransAmp_def, Complex.normSq_neg]
    have h1 : Complex.normSq (combTransferMatrix θ k n 1 1) =
        Complex.normSq (combTransferMatrix θ k n 0 0) := by
      rw [h11, Complex.star_def, Complex.normSq_conj]
    have hpos : Complex.normSq (combTransferMatrix θ k n 1 1) ≠ 0 :=
      ne_of_gt (Complex.normSq_pos.mpr (invTransmissionAmp_ne_zero hθ k n))
    rw [transmissionAmp_def, invTransmissionAmp_def, Complex.normSq_inv]
    field_simp [hpos]
    linarith
  refine ⟨?_, ?_⟩
  · rw [hrepr]
    simp only [Matrix.of_apply, mul_one]
    have hstar_mul :
        star (reflectionAmp θ k n) * reflectionAmp θ k n =
          (Complex.normSq (reflectionAmp θ k n) : ℂ) :=
      star_mul_self_eq_normSq _
    have hstar_t_mul :
        star (transmissionAmp θ k n) * transmissionAmp θ k n =
          (Complex.normSq (transmissionAmp θ k n) : ℂ) :=
      star_mul_self_eq_normSq _
    have hnormC :
        (Complex.normSq (transmissionAmp θ k n) : ℂ) +
          (Complex.normSq (reflectionAmp θ k n) : ℂ) = 1 := by
      exact_mod_cast hnorm_t
    calc
      (star (transmissionAmp θ k n))⁻¹ +
          -star (reflectionAmp θ k n) / star (transmissionAmp θ k n) * reflectionAmp θ k n
        = (1 - star (reflectionAmp θ k n) * reflectionAmp θ k n) /
            star (transmissionAmp θ k n) := by
            field_simp [hstar_t]
            ring
      _ = (1 - (Complex.normSq (reflectionAmp θ k n) : ℂ)) /
            star (transmissionAmp θ k n) := by rw [hstar_mul]
      _ = (Complex.normSq (transmissionAmp θ k n) : ℂ) /
            star (transmissionAmp θ k n) := by
            congr 1
            linear_combination -hnormC
      _ = (star (transmissionAmp θ k n) * transmissionAmp θ k n) /
            star (transmissionAmp θ k n) := by rw [hstar_t_mul]
      _ = transmissionAmp θ k n := mul_div_cancel_left₀ _ hstar_t
  · rw [hrepr]
    simp only [Matrix.of_apply, mul_one, div_eq_mul_inv]
    ring

/-- Flux-conservation / unitarity identity $|r_n(\theta, k)|^2 + |t_n(\theta, k)|^2 = 1$
(`main.tex`, eq. `(3.5)`). -/
theorem normSq_reflection_add_transmission {θ : ℝ} (hθ : θ ≠ 0) (k : ℝ) (n : ℕ) :
    Complex.normSq (reflectionAmp θ k n) + transmissionProb θ k n = 1 := by
  have hprob := transmissionProb_eq_inv_one_add_normSq hθ k n
  have hpos : 0 < 1 + Complex.normSq (reflOverTransAmp θ k n) := by
    linarith [Complex.normSq_nonneg (reflOverTransAmp θ k n)]
  rw [transmissionProb_def] at hprob
  rw [transmissionProb_def, reflectionAmp_def, Complex.normSq_mul, hprob]
  field_simp [ne_of_gt hpos]
  ring

theorem transmissionProb_pos {θ : ℝ} (hθ : θ ≠ 0) (k : ℝ) (n : ℕ) :
    0 < transmissionProb θ k n := by
  rw [transmissionProb_def]
  exact Complex.normSq_pos.mpr (transmissionAmp_ne_zero hθ k n)

theorem transmissionProb_le_one {θ : ℝ} (hθ : θ ≠ 0) (k : ℝ) (n : ℕ) :
    transmissionProb θ k n ≤ 1 := by
  linarith [normSq_reflection_add_transmission hθ k n,
    Complex.normSq_nonneg (reflectionAmp θ k n)]

theorem transmissionProb_eq_one_iff_reflectionAmp_eq_zero
    {θ : ℝ} (hθ : θ ≠ 0) (k : ℝ) (n : ℕ) :
    transmissionProb θ k n = 1 ↔ reflectionAmp θ k n = 0 := by
  have hsum := normSq_reflection_add_transmission hθ k n
  constructor
  · intro h1
    have h0 : Complex.normSq (reflectionAmp θ k n) = 0 := by linarith
    exact Complex.normSq_eq_zero.mp h0
  · intro hr
    rw [hr, Complex.normSq_zero, zero_add] at hsum
    exact hsum

theorem transmissionProb_eq_one_iff_reflOverTransAmp_eq_zero
    {θ : ℝ} (hθ : θ ≠ 0) (k : ℝ) (n : ℕ) :
    transmissionProb θ k n = 1 ↔ reflOverTransAmp θ k n = 0 := by
  rw [transmissionProb_eq_one_iff_reflectionAmp_eq_zero hθ k n, reflectionAmp_def,
    mul_eq_zero, or_iff_left (transmissionAmp_ne_zero hθ k n)]

/-- Single-site transmission probability $T_1(\theta, k) = \frac{4\theta^2}{(\theta^2 + 1)^2}$
(`main.tex`, eq. `(1.6)` and line 277). -/
theorem transmissionProb_one {θ : ℝ} (hθ : θ ≠ 0) (k : ℝ) :
    transmissionProb θ k 1 = 4 * θ ^ 2 / (θ ^ 2 + 1) ^ 2 := by
  rw [transmissionProb_eq_inv_normSq θ k 1, invTransmissionAmp_def, combTransferMatrix_one,
    singleTransferMatrix_apply_11, Complex.normSq_mul, Complex.normSq_ofReal,
    Complex.normSq_ofReal]
  have hpos : θ ^ 2 + 1 ≠ 0 := by positivity
  field_simp [hθ, hpos]
  ring

/-- Trivial transmission at $\theta = 1$: $T_n(1, k) = 1$ (`main.tex:277`). -/
theorem transmissionProb_theta_one (k : ℝ) (n : ℕ) :
    transmissionProb 1 k n = 1 := by
  have hM : ∀ m : ℕ, combTransferMatrix 1 k m = 1 := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [combTransferMatrix_succ, ih, mul_one]
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> norm_num
  rw [transmissionProb_def, transmissionAmp_def, invTransmissionAmp_def, hM]
  simp

/-- Right-scattering reciprocity (`main.tex:254`): if $M_n(\theta, k) [t_+, 0]^\top = [1, r_+]^\top$
for an incoming wave from the right, then $|t_+| = |t_n(\theta, k)|$, $|r_+| = |r_n(\theta, k)|$,
and $|t_+|^2 + |r_+|^2 = 1$. -/
theorem combTransferMatrix_right_scattering
    {θ : ℝ} (hθ : θ ≠ 0) (k : ℝ) (n : ℕ) {tR rR : ℂ}
    (hR : combTransferMatrix θ k n 0 0 * tR + combTransferMatrix θ k n 0 1 * 0 = 1 ∧
      combTransferMatrix θ k n 1 0 * tR + combTransferMatrix θ k n 1 1 * 0 = rR) :
    Complex.normSq tR = transmissionProb θ k n ∧
      Complex.normSq rR = Complex.normSq (reflectionAmp θ k n) ∧
      Complex.normSq tR + Complex.normSq rR = 1 := by
  have hSU := combTransferMatrix_inSU11 hθ k n
  rcases hSU with ⟨h11, _, _⟩
  simp only [mul_zero, add_zero] at hR
  rcases hR with ⟨htR, hrR⟩
  have h00_ne : combTransferMatrix θ k n 0 0 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at htR
    exact zero_ne_one htR
  have htR_eq : tR = (combTransferMatrix θ k n 0 0)⁻¹ :=
    mul_left_cancel₀ h00_ne (htR.trans (mul_inv_cancel₀ h00_ne).symm)
  have ht_norm : Complex.normSq tR = transmissionProb θ k n := by
    rw [htR_eq, Complex.normSq_inv, transmissionProb_eq_inv_normSq, invTransmissionAmp_def,
      h11, Complex.star_def, Complex.normSq_conj]
  have hr_norm : Complex.normSq rR = Complex.normSq (reflectionAmp θ k n) := by
    rw [← hrR, Complex.normSq_mul, ht_norm, transmissionProb_def, reflectionAmp_def,
      reflOverTransAmp_def, Complex.normSq_mul, Complex.normSq_neg, mul_comm]
  refine ⟨ht_norm, hr_norm, ?_⟩
  rw [ht_norm, hr_norm, add_comm]
  exact normSq_reflection_add_transmission hθ k n

end Papers.arxiv_2503_23837
