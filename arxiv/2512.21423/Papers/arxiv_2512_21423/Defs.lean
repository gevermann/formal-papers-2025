module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kabir Narayanan, Abigail Perryman, A. Shadi
   Tahvildar-Zadeh, "Asymptotic Momentum of Dirac Particles in One Space Dimension",
   arXiv:2512.21423 (v2), https://arxiv.org/abs/2512.21423v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.BesselIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Core Definitions for 1D Free Dirac Wave Packets and Bohmian Trajectories

Shared definitions and algebraic evaluation lemmas for `arXiv:2512.21423v2`:
1. **Nonrelativistic free Schrödinger wave packet** (§1.1): initial Gaussian packet `schrodInit`,
   evolving complex-variance Gaussian wave function `schrodWave`, probability density
   `schrodDensity`, Bohmian velocity field `schrodVelocity`, and trajectory `schrodTrajectory`.
2. **Massive 1D Dirac equation, current, Bloch sphere, and expectations** (§2): Dirac matrices
   `gamma0`, `gamma1`, `alphaMat`, `betaMat`; classical Dirac solutions `IsDiracSolution` and
   macroscopic solutions `IsMacroDiracSolution`; Dirac density `diracDensity`, spatial current
   `diracCurrent`, and Bohmian velocity `bohmVelocity`; Cayley–Klein spinors `cayleyKleinSpinor`,
   Bloch vector `blochVector`, and Bohmian/classical momentum and energy fields; momentum and Dirac
   Hamiltonian operators and $L^2(\mathbb{R}, \mathbb{C}^2)$ pairing; Gaussian amplitude
   `gaussianAmp`, general complex spinor Gaussian packets `gaussianComplexPacket` and
   `psiComplexInit`, plane-wave eigenspinors, and macroscopic rescaling.
3. **Bessel integral solutions, stationary phase approximations, and ODE barriers** (§3 & App. A):
   exact Bessel retarded integral solution `diracBesselSol`, truncated transport-cancelled
   approximation `tildePsiPlus`, first positive zero `besselFirstZero` of $J_0$, stationary phase
   wave packets `phiMinusPacket`, `phiPlusPacket`, `spaU1Minus`, `spaU1Plus`, `spaU2Minus`,
   `spaU2Plus`, `spaUComplex`, `spaUMixed`, `spaUPos`, energy-eigenbasis projections
   `eigenAmpMinus`, `eigenAmpPlus`, rescaled ODE vector fields `rescaledFieldGen`/`rescaledFieldF`,
   zero locus `zeroCurveY0`, hyperbola barriers `barrierBMinus`, `barrierBPlus`,
   `genBarrierCMinus`, `genBarrierCPlus`, and quantum equilibrium measure
   `quantumEquilibriumMeasure`.

## Main declarations

- `Papers.arxiv_2512_21423.schrodInit`, `Papers.arxiv_2512_21423.schrodWave`,
  `Papers.arxiv_2512_21423.schrodVelocity`, `Papers.arxiv_2512_21423.schrodTrajectory`
- `Papers.arxiv_2512_21423.gamma0`, `Papers.arxiv_2512_21423.gamma1`,
  `Papers.arxiv_2512_21423.alphaMat`, `Papers.arxiv_2512_21423.betaMat`,
  `Papers.arxiv_2512_21423.IsDiracSolution`, `Papers.arxiv_2512_21423.IsMacroDiracSolution`
- `Papers.arxiv_2512_21423.diracDensity`, `Papers.arxiv_2512_21423.diracCurrent`,
  `Papers.arxiv_2512_21423.bohmVelocity`, `Papers.arxiv_2512_21423.cayleyKleinSpinor`,
  `Papers.arxiv_2512_21423.blochVector`, `Papers.arxiv_2512_21423.bohmMomentumSpinor`,
  `Papers.arxiv_2512_21423.bohmEnergySpinor`
- `Papers.arxiv_2512_21423.gaussianAmp`, `Papers.arxiv_2512_21423.gaussianSpinorPacket`,
  `Papers.arxiv_2512_21423.gaussianComplexPacket`, `Papers.arxiv_2512_21423.psiComplexInit`,
  `Papers.arxiv_2512_21423.energyPlaneWavePos`, `Papers.arxiv_2512_21423.energyPlaneWaveNeg`,
  `Papers.arxiv_2512_21423.diracBesselSol`, `Papers.arxiv_2512_21423.tildePsiPlus`
- `Papers.arxiv_2512_21423.spaU1Minus`, `Papers.arxiv_2512_21423.spaU1Plus`,
  `Papers.arxiv_2512_21423.spaUComplex`, `Papers.arxiv_2512_21423.spaUMixed`,
  `Papers.arxiv_2512_21423.spaUPos`, `Papers.arxiv_2512_21423.eigenAmpMinus`,
  `Papers.arxiv_2512_21423.eigenAmpPlus`, `Papers.arxiv_2512_21423.rescaledFieldF`,
  `Papers.arxiv_2512_21423.barrierBMinus`, `Papers.arxiv_2512_21423.barrierBPlus`,
  `Papers.arxiv_2512_21423.quantumEquilibriumMeasure`

## Source correspondence

- `nptz_arxiv.tex` (`arXiv:2512.21423v2`):
  - §1.1 `\label{schrod}`, `\label{initSchrodmom}` (lines 58–96)
  - §2 `\label{eq:DirEl}`, `\label{init}` (lines 97–296)
  - §3 `\label{eq:DirElnat}`, Definition 3.3 (lines 297–664)

## Source notes

See `Papers/arxiv_2512_21423/README.md` (`## Formalization Notes`) regarding the branch choice for
`\label{def:Thetak}` (`thetaPos` vs `thetaPosLiteral` at `nptz_arxiv.tex:240–243`).
-/

public noncomputable section

namespace Papers.arxiv_2512_21423

open Complex MeasureTheory Real Set
open scoped ContDiff Matrix NNReal Real Topology

/-! ### 1. Nonrelativistic Free Schrödinger Wave Packets (§1.1) -/

/-- Initial Gaussian wave packet $\psi_0(s) = (2/\pi)^{1/4} \exp(-s^2 + i k_0 s)$ for the
1D free Schrödinger equation. -/
@[expose] def schrodInit (k₀ s : ℝ) : ℂ :=
  (((2 / Real.pi) ^ ((1 : ℝ) / 4) : ℝ) : ℂ) *
    Complex.exp (-((s : ℂ) ^ 2) + I * (k₀ : ℂ) * (s : ℂ))

lemma schrodInit_def (k₀ s : ℝ) :
    schrodInit k₀ s =
      (((2 / Real.pi) ^ ((1 : ℝ) / 4) : ℝ) : ℂ) *
        Complex.exp (-((s : ℂ) ^ 2) + I * (k₀ : ℂ) * (s : ℂ)) := rfl

/-- Momentum-space Gaussian profile $\hat{\psi}_0(k) = (2\pi)^{-1/4} \exp(-(k - k_0)^2 / 4)$. -/
@[expose] def schrodInitFourier (k₀ k : ℝ) : ℂ :=
  (((2 * Real.pi) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) *
    Complex.exp (-(((k - k₀ : ℝ) : ℂ) ^ 2) / 4)

lemma schrodInitFourier_def (k₀ k : ℝ) :
    schrodInitFourier k₀ k =
      (((2 * Real.pi) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) *
        Complex.exp (-(((k - k₀ : ℝ) : ℂ) ^ 2) / 4) := rfl

/-- Evolving complex-variance Gaussian solution of
$i \partial_t \psi = -\frac{1}{2}\partial_s^2\psi$ with initial data `schrodInit k₀`:
$\psi(t, s) = (2/\pi)^{1/4} (1 + 2 i t)^{-1/2}
  \exp\bigl(\frac{-(s - k_0 t)^2}{1 + 2 i t} + i (k_0 s - \frac{1}{2} k_0^2 t)\bigr)$. -/
@[expose] def schrodWave (k₀ t s : ℝ) : ℂ :=
  (((2 / Real.pi) ^ ((1 : ℝ) / 4) : ℝ) : ℂ) * ((1 + 2 * I * (t : ℂ)) ^ (-(1 / 2 : ℂ))) *
    Complex.exp (-(((s - k₀ * t : ℝ) : ℂ) ^ 2) / (1 + 2 * I * (t : ℂ)) +
      I * ((k₀ * s - k₀ ^ 2 * t / 2 : ℝ) : ℂ))

lemma schrodWave_def (k₀ t s : ℝ) :
    schrodWave k₀ t s =
      (((2 / Real.pi) ^ ((1 : ℝ) / 4) : ℝ) : ℂ) * ((1 + 2 * I * (t : ℂ)) ^ (-(1 / 2 : ℂ))) *
        Complex.exp (-(((s - k₀ * t : ℝ) : ℂ) ^ 2) / (1 + 2 * I * (t : ℂ)) +
          I * ((k₀ * s - k₀ ^ 2 * t / 2 : ℝ) : ℂ)) := rfl

/-- Evolving Schrödinger probability density
$\rho(t, s) = \frac{\sqrt{2/\pi}}{\sqrt{1 + 4 t^2}}
  \exp\bigl(\frac{-2(s - k_0 t)^2}{1 + 4 t^2}\bigr)$. -/
@[expose] def schrodDensity (k₀ t s : ℝ) : ℝ :=
  Real.sqrt (2 / Real.pi) / Real.sqrt (1 + 4 * t ^ 2) *
    Real.exp (-2 * (s - k₀ * t) ^ 2 / (1 + 4 * t ^ 2))

lemma schrodDensity_def (k₀ t s : ℝ) :
    schrodDensity k₀ t s =
      Real.sqrt (2 / Real.pi) / Real.sqrt (1 + 4 * t ^ 2) *
        Real.exp (-2 * (s - k₀ * t) ^ 2 / (1 + 4 * t ^ 2)) := rfl

/-- Nonrelativistic Bohmian velocity field $\mathrm{Im}(\psi^* \partial_s \psi) / |\psi|^2$. -/
@[expose] def nonrelBohmVelocity (ψ : ℝ → ℂ) (s : ℝ) : ℝ :=
  (starRingEnd ℂ (ψ s) * deriv ψ s).im / ‖ψ s‖ ^ 2

lemma nonrelBohmVelocity_def (ψ : ℝ → ℂ) (s : ℝ) :
    nonrelBohmVelocity ψ s = (starRingEnd ℂ (ψ s) * deriv ψ s).im / ‖ψ s‖ ^ 2 := rfl

/-- Explicit Schrödinger Bohmian velocity formula $k_0 + \frac{4 t (s - k_0 t)}{1 + 4 t^2}$. -/
@[expose] def schrodVelocity (k₀ t s : ℝ) : ℝ :=
  k₀ + 4 * t * (s - k₀ * t) / (1 + 4 * t ^ 2)

lemma schrodVelocity_def (k₀ t s : ℝ) :
    schrodVelocity k₀ t s = k₀ + 4 * t * (s - k₀ * t) / (1 + 4 * t ^ 2) := rfl

/-- Exact Bohmian trajectory $q(t) = k_0 t + q_0 \sqrt{1 + 4 t^2}$ for `schrodWave`. -/
@[expose] def schrodTrajectory (k₀ q₀ t : ℝ) : ℝ :=
  k₀ * t + q₀ * Real.sqrt (1 + 4 * t ^ 2)

lemma schrodTrajectory_def (k₀ q₀ t : ℝ) :
    schrodTrajectory k₀ q₀ t = k₀ * t + q₀ * Real.sqrt (1 + 4 * t ^ 2) := rfl

@[simp, grind =]
lemma schrodTrajectory_zero (k₀ q₀ : ℝ) : schrodTrajectory k₀ q₀ 0 = q₀ := by
  simp [schrodTrajectory]

/-! ### 2. Dirac Matrices, PDE Solutions, Current, and Bloch Representation (§2) -/

/-- Dirac matrix $\gamma^0 = \begin{bmatrix} 0 & 1 \\ 1 & 0 \end{bmatrix}$ on $\mathbb{C}^2$
ordered as $(\psi_-, \psi_+)^T$. -/
@[expose] def gamma0 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

/-- Dirac matrix $\gamma^1 = \begin{bmatrix} 0 & -1 \\ 1 & 0 \end{bmatrix}$ on $\mathbb{C}^2$. -/
@[expose] def gamma1 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 1 => -1
    | 1, 0 => 1
    | _, _ => 0

/-- Dirac velocity matrix $\alpha = \gamma^0 \gamma^1 = \mathrm{diag}(1, -1)$. -/
@[expose] def alphaMat : Matrix (Fin 2) (Fin 2) ℂ := gamma0 * gamma1

/-- Dirac mass matrix $\beta = \gamma^0$. -/
@[expose] def betaMat : Matrix (Fin 2) (Fin 2) ℂ := gamma0

@[simp, grind =] lemma gamma0_00 : gamma0 0 0 = 0 := rfl
@[simp, grind =] lemma gamma0_01 : gamma0 0 1 = 1 := rfl
@[simp, grind =] lemma gamma0_10 : gamma0 1 0 = 1 := rfl
@[simp, grind =] lemma gamma0_11 : gamma0 1 1 = 0 := rfl

@[simp, grind =] lemma gamma1_00 : gamma1 0 0 = 0 := rfl
@[simp, grind =] lemma gamma1_01 : gamma1 0 1 = -1 := rfl
@[simp, grind =] lemma gamma1_10 : gamma1 1 0 = 1 := rfl
@[simp, grind =] lemma gamma1_11 : gamma1 1 1 = 0 := rfl

@[simp, grind =] lemma alphaMat_00 : alphaMat 0 0 = 1 := by
  simp [alphaMat, Matrix.mul_apply, Fin.sum_univ_two]
@[simp, grind =] lemma alphaMat_01 : alphaMat 0 1 = 0 := by
  simp [alphaMat, Matrix.mul_apply, Fin.sum_univ_two]
@[simp, grind =] lemma alphaMat_10 : alphaMat 1 0 = 0 := by
  simp [alphaMat, Matrix.mul_apply, Fin.sum_univ_two]
@[simp, grind =] lemma alphaMat_11 : alphaMat 1 1 = -1 := by
  simp [alphaMat, Matrix.mul_apply, Fin.sum_univ_two]

@[simp, grind =] lemma betaMat_eq_gamma0 : betaMat = gamma0 := rfl

/-- A $C^1$ spinor wave function $\psi$ on $\mathbb{R}_t \times \mathbb{R}_s$ is a classical
solution of the massive 1D Dirac equation
$-i\hbar (\gamma^0 \partial_t \psi + \gamma^1 \partial_s \psi) + m \psi = 0$. -/
@[expose] def IsDiracSolution (hbar m : ℝ) (ψ : ℝ → ℝ → Fin 2 → ℂ) : Prop :=
  ContDiff ℝ 1 (Function.uncurry ψ) ∧
    ∀ t s : ℝ,
      (-I * (hbar : ℂ)) •
          (gamma0.mulVec (fun i ↦ deriv (fun t' ↦ ψ t' s i) t) +
            gamma1.mulVec (fun i ↦ deriv (fun s' ↦ ψ t s' i) s)) +
        (m : ℂ) • ψ t s = 0

/-- A $C^1$ spinor wave function satisfies the macroscopic/Hamiltonian 1D Dirac equation
$i \partial_t \psi = -i \alpha \partial_s \psi + \omega \beta \psi$. -/
@[expose] def IsMacroDiracSolution (w : ℝ) (ψ : ℝ → ℝ → Fin 2 → ℂ) : Prop :=
  ContDiff ℝ 1 (Function.uncurry ψ) ∧
    ∀ t s : ℝ,
      I • (fun i ↦ deriv (fun t' ↦ ψ t' s i) t) =
        (-I) • alphaMat.mulVec (fun i ↦ deriv (fun s' ↦ ψ t s' i) s) +
          (w : ℂ) • betaMat.mulVec (ψ t s)

/-- Dirac probability density $\rho = |\psi_-|^2 + |\psi_+|^2$. -/
@[expose] def diracDensity (v : Fin 2 → ℂ) : ℝ := ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2

lemma diracDensity_def (v : Fin 2 → ℂ) : diracDensity v = ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 := rfl

/-- Dirac spatial current $J = |\psi_-|^2 - |\psi_+|^2$. -/
@[expose] def diracCurrent (v : Fin 2 → ℂ) : ℝ := ‖v 0‖ ^ 2 - ‖v 1‖ ^ 2

lemma diracCurrent_def (v : Fin 2 → ℂ) : diracCurrent v = ‖v 0‖ ^ 2 - ‖v 1‖ ^ 2 := rfl

/-- Relativistic Bohmian velocity $v^{(\psi)} = J / \rho =
(|\psi_-|^2 - |\psi_+|^2) / (|\psi_-|^2 + |\psi_+|^2)$. -/
@[expose] def bohmVelocity (v : Fin 2 → ℂ) : ℝ := diracCurrent v / diracDensity v

lemma bohmVelocity_def (v : Fin 2 → ℂ) :
    bohmVelocity v = (‖v 0‖ ^ 2 - ‖v 1‖ ^ 2) / (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) := rfl

/-- Cayley–Klein spinor parametrization
$R e^{i\Phi/2} (\cos(\Theta/2) e^{i\Omega/2},\, \sin(\Theta/2) e^{-i\Omega/2})^T$. -/
@[expose] def cayleyKleinSpinor (R Θ Ω Φ : ℝ) : Fin 2 → ℂ
  | 0 => (R : ℂ) * Complex.exp (I * (Φ : ℂ) / 2) *
      (Real.cos (Θ / 2) : ℂ) * Complex.exp (I * (Ω : ℂ) / 2)
  | 1 => (R : ℂ) * Complex.exp (I * (Φ : ℂ) / 2) *
      (Real.sin (Θ / 2) : ℂ) * Complex.exp (-I * (Ω : ℂ) / 2)

@[simp, grind =]
lemma cayleyKleinSpinor_zero (R Θ Ω Φ : ℝ) :
    cayleyKleinSpinor R Θ Ω Φ 0 =
      (R : ℂ) * Complex.exp (I * (Φ : ℂ) / 2) *
        (Real.cos (Θ / 2) : ℂ) * Complex.exp (I * (Ω : ℂ) / 2) := rfl

@[simp, grind =]
lemma cayleyKleinSpinor_one (R Θ Ω Φ : ℝ) :
    cayleyKleinSpinor R Θ Ω Φ 1 =
      (R : ℂ) * Complex.exp (I * (Φ : ℂ) / 2) *
        (Real.sin (Θ / 2) : ℂ) * Complex.exp (-I * (Ω : ℂ) / 2) := rfl

/-- Bloch unit vector $\vec{n}(\psi) = \rho^{-1} (2\,\mathrm{Re}(\psi_- \psi_+^*),\,
2\,\mathrm{Im}(\psi_- \psi_+^*),\, |\psi_-|^2 - |\psi_+|^2)^T \in \mathbb{R}^3$. -/
@[expose] def blochVector (v : Fin 2 → ℂ) : Fin 3 → ℝ
  | 0 => 2 * (v 0 * starRingEnd ℂ (v 1)).re / diracDensity v
  | 1 => 2 * (v 0 * starRingEnd ℂ (v 1)).im / diracDensity v
  | 2 => diracCurrent v / diracDensity v

@[simp, grind =]
lemma blochVector_zero (v : Fin 2 → ℂ) :
    blochVector v 0 = 2 * (v 0 * starRingEnd ℂ (v 1)).re / diracDensity v := rfl

@[simp, grind =]
lemma blochVector_one (v : Fin 2 → ℂ) :
    blochVector v 1 = 2 * (v 0 * starRingEnd ℂ (v 1)).im / diracDensity v := rfl

@[simp, grind =]
lemma blochVector_two (v : Fin 2 → ℂ) :
    blochVector v 2 = bohmVelocity v := rfl

/-- Local Bohmian momentum in Cayley–Klein angles: $p^{(\psi)} = m \cot\Theta \sec\Omega$. -/
@[expose] def bohmMomentumAngle (m Θ Ω : ℝ) : ℝ :=
  m * (Real.cos Θ / Real.sin Θ) * (Real.cos Ω)⁻¹

lemma bohmMomentumAngle_def (m Θ Ω : ℝ) :
    bohmMomentumAngle m Θ Ω = m * (Real.cos Θ / Real.sin Θ) * (Real.cos Ω)⁻¹ := rfl

/-- Local Bohmian energy in Cayley–Klein angles: $E^{(\psi)} = m \csc\Theta \sec\Omega$. -/
@[expose] def bohmEnergyAngle (m Θ Ω : ℝ) : ℝ :=
  m * (Real.sin Θ)⁻¹ * (Real.cos Ω)⁻¹

lemma bohmEnergyAngle_def (m Θ Ω : ℝ) :
    bohmEnergyAngle m Θ Ω = m * (Real.sin Θ)⁻¹ * (Real.cos Ω)⁻¹ := rfl

/-- Local Bohmian momentum expressed directly on a spinor $v \in \mathbb{C}^2$:
$p^{(\psi)} = m \frac{|v_-|^2 - |v_+|^2}{2\,\mathrm{Re}(v_- v_+^*)}$. -/
@[expose] def bohmMomentumSpinor (m : ℝ) (v : Fin 2 → ℂ) : ℝ :=
  m * diracCurrent v / (2 * (v 0 * starRingEnd ℂ (v 1)).re)

lemma bohmMomentumSpinor_def (m : ℝ) (v : Fin 2 → ℂ) :
    bohmMomentumSpinor m v = m * diracCurrent v / (2 * (v 0 * starRingEnd ℂ (v 1)).re) := rfl

/-- Local Bohmian energy expressed directly on a spinor $v \in \mathbb{C}^2$:
$E^{(\psi)} = m \frac{|v_-|^2 + |v_+|^2}{2\,\mathrm{Re}(v_- v_+^*)}$. -/
@[expose] def bohmEnergySpinor (m : ℝ) (v : Fin 2 → ℂ) : ℝ :=
  m * diracDensity v / (2 * (v 0 * starRingEnd ℂ (v 1)).re)

lemma bohmEnergySpinor_def (m : ℝ) (v : Fin 2 → ℂ) :
    bohmEnergySpinor m v = m * diracDensity v / (2 * (v 0 * starRingEnd ℂ (v 1)).re) := rfl

/-- Classical relativistic Lorentz factor $\gamma(v) = (1 - v^2)^{-1/2}$. -/
@[expose] def lorentzGamma (vel : ℝ) : ℝ := (Real.sqrt (1 - vel ^ 2))⁻¹

/-- Classical relativistic momentum $p = \gamma(v) m v$. -/
@[expose] def relMomentum (m vel : ℝ) : ℝ := lorentzGamma vel * m * vel

/-- Classical relativistic energy $E = \gamma(v) m$. -/
@[expose] def relEnergy (m vel : ℝ) : ℝ := lorentzGamma vel * m

/-- 1D quantum momentum differential operator $P \varphi(s) = -i\hbar \varphi'(s)$. -/
@[expose] def momentumOp (hbar : ℝ) (φ : ℝ → ℂ) (s : ℝ) : ℂ :=
  -I * (hbar : ℂ) * deriv φ s

lemma momentumOp_def (hbar : ℝ) (φ : ℝ → ℂ) (s : ℝ) :
    momentumOp hbar φ s = -I * (hbar : ℂ) * deriv φ s := rfl

/-- Componentwise 1D momentum operator on two-component spinors. -/
@[expose] def momentumOpSpinor (hbar : ℝ) (ψ : ℝ → Fin 2 → ℂ) (s : ℝ) : Fin 2 → ℂ :=
  fun i ↦ momentumOp hbar (fun x ↦ ψ x i) s

lemma momentumOpSpinor_apply (hbar : ℝ) (ψ : ℝ → Fin 2 → ℂ) (s : ℝ) (i : Fin 2) :
    momentumOpSpinor hbar ψ s i = momentumOp hbar (fun x ↦ ψ x i) s := rfl

/-- 1D free Dirac Hamiltonian operator
$H_{\mathrm{el}} = \begin{pmatrix} P & m \\ m & -P \end{pmatrix}$ acting on smooth spinors
(eq. (32)). -/
@[expose] def diracHamiltonianOp (hbar m : ℝ) (ψ : ℝ → Fin 2 → ℂ) (s : ℝ) : Fin 2 → ℂ
  | 0 => momentumOp hbar (fun x ↦ ψ x 0) s + (m : ℂ) * ψ s 1
  | 1 => (m : ℂ) * ψ s 0 - momentumOp hbar (fun x ↦ ψ x 1) s

lemma diracHamiltonianOp_zero (hbar m : ℝ) (ψ : ℝ → Fin 2 → ℂ) (s : ℝ) :
    diracHamiltonianOp hbar m ψ s 0 =
      momentumOp hbar (fun x ↦ ψ x 0) s + (m : ℂ) * ψ s 1 := rfl

lemma diracHamiltonianOp_one (hbar m : ℝ) (ψ : ℝ → Fin 2 → ℂ) (s : ℝ) :
    diracHamiltonianOp hbar m ψ s 1 =
      (m : ℂ) * ψ s 0 - momentumOp hbar (fun x ↦ ψ x 1) s := rfl

/-- $L^2(\mathbb{R}, \mathbb{C}^2)$ sesquilinear inner product
$\langle \psi, \varphi \rangle = \int_{\mathbb{R}} (\overline{\psi_-(s)}\varphi_-(s) +
\overline{\psi_+(s)}\varphi_+(s))\,ds$. -/
@[expose] def spinorL2Inner (ψ φ : ℝ → Fin 2 → ℂ) : ℂ :=
  ∫ s : ℝ, (starRingEnd ℂ (ψ s 0) * φ s 0 + starRingEnd ℂ (ψ s 1) * φ s 1)

lemma spinorL2Inner_def (ψ φ : ℝ → Fin 2 → ℂ) :
    spinorL2Inner ψ φ =
      ∫ s : ℝ, (starRingEnd ℂ (ψ s 0) * φ s 0 + starRingEnd ℂ (ψ s 1) * φ s 1) := rfl

/-! ### 3. Gaussian Spinor Wave Packets, Plane Waves, and Macroscopic Rescaling (§2.3–§3.1) -/

/-- Normalized real Gaussian amplitude
$f_\sigma(x) = (2\pi\sigma^2)^{-1/4} \exp(-x^2 / (4\sigma^2))$. -/
@[expose] def gaussianAmp (σ x : ℝ) : ℝ :=
  (2 * Real.pi * σ ^ 2) ^ (-(1 : ℝ) / 4) * Real.exp (-x ^ 2 / (4 * σ ^ 2))

lemma gaussianAmp_def (σ x : ℝ) :
    gaussianAmp σ x =
      (2 * Real.pi * σ ^ 2) ^ (-(1 : ℝ) / 4) * Real.exp (-x ^ 2 / (4 * σ ^ 2)) := rfl

@[simp, grind =]
lemma gaussianAmp_neg (σ x : ℝ) : gaussianAmp σ (-x) = gaussianAmp σ x := by
  simp [gaussianAmp]

/-- Gaussian spinor wave packet initial data. -/
@[expose] def gaussianSpinorPacket (Θ₀ Ω₀ σ k₀ s : ℝ) : Fin 2 → ℂ
  | 0 => (Real.cos (Θ₀ / 2) : ℂ) * Complex.exp (I * (Ω₀ : ℂ) / 2) *
      (gaussianAmp σ s : ℂ) * Complex.exp (I * (k₀ : ℂ) * (s : ℂ))
  | 1 => (Real.sin (Θ₀ / 2) : ℂ) * Complex.exp (-I * (Ω₀ : ℂ) / 2) *
      (gaussianAmp σ s : ℂ) * Complex.exp (I * (k₀ : ℂ) * (s : ℂ))

lemma gaussianSpinorPacket_zero (Θ₀ Ω₀ σ k₀ s : ℝ) :
    gaussianSpinorPacket Θ₀ Ω₀ σ k₀ s 0 =
      (Real.cos (Θ₀ / 2) : ℂ) * Complex.exp (I * (Ω₀ : ℂ) / 2) *
        (gaussianAmp σ s : ℂ) * Complex.exp (I * (k₀ : ℂ) * (s : ℂ)) := rfl

lemma gaussianSpinorPacket_one (Θ₀ Ω₀ σ k₀ s : ℝ) :
    gaussianSpinorPacket Θ₀ Ω₀ σ k₀ s 1 =
      (Real.sin (Θ₀ / 2) : ℂ) * Complex.exp (-I * (Ω₀ : ℂ) / 2) *
        (gaussianAmp σ s : ℂ) * Complex.exp (I * (k₀ : ℂ) * (s : ℂ)) := rfl

/-- Positive-energy Bloch polar angle $\Theta_{+,k} = \arccos(k / \sqrt{k^2 + m^2}) \in [0, \pi]$
valid for all $k \in \mathbb{R}$ and $m > 0$ (repaired `\label{def:Thetak}`). -/
@[expose] def thetaPos (m k : ℝ) : ℝ := Real.arccos (k / Real.sqrt (k ^ 2 + m ^ 2))

lemma thetaPos_def (m k : ℝ) :
    thetaPos m k = Real.arccos (k / Real.sqrt (k ^ 2 + m ^ 2)) := rfl

/-- Literal principal-branch $\arctan(m / k)$ formula from `\label{def:Thetak}`. -/
@[expose] def thetaPosLiteral (m k : ℝ) : ℝ := Real.arctan (m / k)

lemma thetaPosLiteral_def (m k : ℝ) : thetaPosLiteral m k = Real.arctan (m / k) := rfl

/-- Negative-energy Bloch polar angle $\Theta_{-,k} = \pi - \Theta_{+,k}$. -/
@[expose] def thetaNeg (m k : ℝ) : ℝ := Real.pi - thetaPos m k

lemma thetaNeg_def (m k : ℝ) : thetaNeg m k = Real.pi - thetaPos m k := rfl

/-- Positive-energy plane-wave eigenspinor $\Phi^+_k(s)$ using `thetaPos`. -/
@[expose] def energyPlaneWavePos (m k s : ℝ) : Fin 2 → ℂ
  | 0 => Complex.exp (I * (k : ℂ) * (s : ℂ)) * (Real.cos (thetaPos m k / 2) : ℂ)
  | 1 => Complex.exp (I * (k : ℂ) * (s : ℂ)) * (Real.sin (thetaPos m k / 2) : ℂ)

lemma energyPlaneWavePos_zero (m k s : ℝ) :
    energyPlaneWavePos m k s 0 =
      Complex.exp (I * (k : ℂ) * (s : ℂ)) * (Real.cos (thetaPos m k / 2) : ℂ) := rfl

lemma energyPlaneWavePos_one (m k s : ℝ) :
    energyPlaneWavePos m k s 1 =
      Complex.exp (I * (k : ℂ) * (s : ℂ)) * (Real.sin (thetaPos m k / 2) : ℂ) := rfl

/-- Negative-energy plane-wave eigenspinor $\Phi^-_k(s)$ (`\label{def:Phik}`, $\Omega_- = \pi$). -/
@[expose] def energyPlaneWaveNeg (m k s : ℝ) : Fin 2 → ℂ
  | 0 => Complex.exp (I * (k : ℂ) * (s : ℂ)) *
      ((Real.cos (thetaNeg m k / 2) : ℂ) * I)
  | 1 => Complex.exp (I * (k : ℂ) * (s : ℂ)) *
      ((Real.sin (thetaNeg m k / 2) : ℂ) * (-I))

lemma energyPlaneWaveNeg_zero (m k s : ℝ) :
    energyPlaneWaveNeg m k s 0 =
      Complex.exp (I * (k : ℂ) * (s : ℂ)) * ((Real.cos (thetaNeg m k / 2) : ℂ) * I) := rfl

lemma energyPlaneWaveNeg_one (m k s : ℝ) :
    energyPlaneWaveNeg m k s 1 =
      Complex.exp (I * (k : ℂ) * (s : ℂ)) * ((Real.sin (thetaNeg m k / 2) : ℂ) * (-I)) := rfl

/-- Plane-wave spinor built with the literal $\arctan(m / k)$ angle of `\label{def:Thetak}`. -/
@[expose] def energyPlaneWavePosLiteral (m k s : ℝ) : Fin 2 → ℂ
  | 0 => Complex.exp (I * (k : ℂ) * (s : ℂ)) * (Real.cos (thetaPosLiteral m k / 2) : ℂ)
  | 1 => Complex.exp (I * (k : ℂ) * (s : ℂ)) * (Real.sin (thetaPosLiteral m k / 2) : ℂ)

lemma energyPlaneWavePosLiteral_zero (m k s : ℝ) :
    energyPlaneWavePosLiteral m k s 0 =
      Complex.exp (I * (k : ℂ) * (s : ℂ)) * (Real.cos (thetaPosLiteral m k / 2) : ℂ) := rfl

lemma energyPlaneWavePosLiteral_one (m k s : ℝ) :
    energyPlaneWavePosLiteral m k s 1 =
      Complex.exp (I * (k : ℂ) * (s : ℂ)) * (Real.sin (thetaPosLiteral m k / 2) : ℂ) := rfl

/-- Positive-energy Gaussian wave packet $\mathring{\Psi}^+_E(s) = \Phi^+_k(s) f_\sigma(s)$
(eq. (34)). -/
@[expose] def energyPacketPos (m k σ s : ℝ) : Fin 2 → ℂ :=
  fun i ↦ energyPlaneWavePos m k s i * (gaussianAmp σ s : ℂ)

lemma energyPacketPos_apply (m k σ s : ℝ) (i : Fin 2) :
    energyPacketPos m k σ s i = energyPlaneWavePos m k s i * (gaussianAmp σ s : ℂ) := rfl

/-- Negative-energy Gaussian wave packet $\mathring{\Psi}^-_E(s) = \Phi^-_k(s) f_\sigma(s)$
(eq. (34)). -/
@[expose] def energyPacketNeg (m k σ s : ℝ) : Fin 2 → ℂ :=
  fun i ↦ energyPlaneWaveNeg m k s i * (gaussianAmp σ s : ℂ)

lemma energyPacketNeg_apply (m k σ s : ℝ) (i : Fin 2) :
    energyPacketNeg m k σ s i = energyPlaneWaveNeg m k s i * (gaussianAmp σ s : ℂ) := rfl

/-- General complex spinor Gaussian wave packet initial data
$\mathring{\psi}(s) =
  f_\sigma(s) e^{i k_0 s} (a_-, a_+)^T$ (`\label{init}`, `nptz_arxiv.tex:290`). -/
@[expose] def gaussianComplexPacket (aMinus aPlus : ℂ) (σ k₀ s : ℝ) : Fin 2 → ℂ
  | 0 => aMinus * (gaussianAmp σ s : ℂ) * Complex.exp (I * (k₀ : ℂ) * (s : ℂ))
  | 1 => aPlus * (gaussianAmp σ s : ℂ) * Complex.exp (I * (k₀ : ℂ) * (s : ℂ))

lemma gaussianComplexPacket_zero (aMinus aPlus : ℂ) (σ k₀ s : ℝ) :
    gaussianComplexPacket aMinus aPlus σ k₀ s 0 =
      aMinus * (gaussianAmp σ s : ℂ) * Complex.exp (I * (k₀ : ℂ) * (s : ℂ)) := rfl

lemma gaussianComplexPacket_one (aMinus aPlus : ℂ) (σ k₀ s : ℝ) :
    gaussianComplexPacket aMinus aPlus σ k₀ s 1 =
      aPlus * (gaussianAmp σ s : ℂ) * Complex.exp (I * (k₀ : ℂ) * (s : ℂ)) := rfl

/-- Macroscopic complex spinor Gaussian wave packet initial data (`\label{initmixed}`,
`nptz_arxiv.tex:351`). -/
@[expose] def psiComplexInit (aMinus aPlus : ℂ) (w p₀ σ s : ℝ) : Fin 2 → ℂ :=
  gaussianComplexPacket aMinus aPlus σ (w * p₀) s

@[simp, grind =]
lemma psiComplexInit_zero (aMinus aPlus : ℂ) (w p₀ σ s : ℝ) :
    psiComplexInit aMinus aPlus w p₀ σ s 0 =
      aMinus * (gaussianAmp σ s : ℂ) * Complex.exp (I * (w : ℂ) * (p₀ : ℂ) * (s : ℂ)) := by
  simp [psiComplexInit, gaussianComplexPacket, mul_assoc]

@[simp, grind =]
lemma psiComplexInit_one (aMinus aPlus : ℂ) (w p₀ σ s : ℝ) :
    psiComplexInit aMinus aPlus w p₀ σ s 1 =
      aPlus * (gaussianAmp σ s : ℂ) * Complex.exp (I * (w : ℂ) * (p₀ : ℂ) * (s : ℂ)) := by
  simp [psiComplexInit, gaussianComplexPacket, mul_assoc]

/-- Macroscopically rescaled spinor wave function $\psi^L(t', s') = \sqrt{L}\, \psi(L t', L s')$
(§3, `nptz_arxiv.tex:314`). -/
@[expose] def macroRescaleWave (L : ℝ) (ψ : ℝ → ℝ → Fin 2 → ℂ) (t' s' : ℝ) : Fin 2 → ℂ :=
  fun i ↦ (Real.sqrt L : ℂ) * ψ (L * t') (L * s') i

/-! ### 4. Bessel Integral Solutions and Transport Cancellation (§2 & §3.1) -/

/-- Smallest positive zero $j_0 \approx 2.404825$ of the Bessel function $J_0$, defined canonically
as `Real.besselJZero 1`. -/
@[expose] def besselFirstZero : ℝ := Real.besselJZero 1

lemma besselFirstZero_def : besselFirstZero = Real.besselJZero 1 := rfl

/-- Exact Bessel retarded integral solution of the 1D Dirac equation (`\label{psipmsol}`,
`nptz_arxiv.tex:130, 345`). -/
@[expose] def diracBesselSol (w : ℝ) (ψ₀ : ℝ → Fin 2 → ℂ) (t s : ℝ) : Fin 2 → ℂ
  | 0 => ψ₀ (s - t) 0 -
      ((w / 2 : ℝ) : ℂ) *
        (∫ σ in (s - t)..(s + t),
          ((Real.besselJ 1 (w * Real.sqrt (t ^ 2 - (s - σ) ^ 2)) /
              Real.sqrt (t ^ 2 - (s - σ) ^ 2) * (t + (s - σ)) : ℝ) : ℂ) * ψ₀ σ 0) -
      (I * (w : ℂ) / 2) *
        (∫ σ in (s - t)..(s + t),
          (Real.besselJ 0 (w * Real.sqrt (t ^ 2 - (s - σ) ^ 2)) : ℂ) * ψ₀ σ 1)
  | 1 => ψ₀ (s + t) 1 -
      ((w / 2 : ℝ) : ℂ) *
        (∫ σ in (s - t)..(s + t),
          ((Real.besselJ 1 (w * Real.sqrt (t ^ 2 - (s - σ) ^ 2)) /
              Real.sqrt (t ^ 2 - (s - σ) ^ 2) * (t - (s - σ)) : ℝ) : ℂ) * ψ₀ σ 1) -
      (I * (w : ℂ) / 2) *
        (∫ σ in (s - t)..(s + t),
          (Real.besselJ 0 (w * Real.sqrt (t ^ 2 - (s - σ) ^ 2)) : ℂ) * ψ₀ σ 0)

/-- Chiral single-component Gaussian initial data
$\mathring{\psi}(s) = f_\sigma(s) e^{i\omega p_0 s} (0, 1)^T$ used in `\label{sol:psiplus}`, and
Theorem 3.2. -/
@[expose] def psiSingleInit (w p₀ σ s : ℝ) : Fin 2 → ℂ
  | 0 => 0
  | 1 => (gaussianAmp σ s : ℂ) * Complex.exp (I * (w : ℂ) * (p₀ : ℂ) * (s : ℂ))

@[simp, grind =]
lemma psiSingleInit_zero (w p₀ σ s : ℝ) : psiSingleInit w p₀ σ s 0 = 0 := rfl

@[simp, grind =]
lemma psiSingleInit_one (w p₀ σ s : ℝ) :
    psiSingleInit w p₀ σ s 1 =
      (gaussianAmp σ s : ℂ) * Complex.exp (I * (w : ℂ) * (p₀ : ℂ) * (s : ℂ)) := rfl

/-- Chiral-angle superposed Gaussian initial data
$\mathring{\Psi}(s) = (\cos(\vartheta/2),\, \sin(\vartheta/2))^T f_\sigma(s) e^{i\omega p_0 s}$
(real-angle specialization of `\label{initmixed}`). -/
@[expose] def psiMixedInit (ϑ w p₀ σ s : ℝ) : Fin 2 → ℂ
  | 0 => (Real.cos (ϑ / 2) : ℂ) * (gaussianAmp σ s : ℂ) *
      Complex.exp (I * (w : ℂ) * (p₀ : ℂ) * (s : ℂ))
  | 1 => (Real.sin (ϑ / 2) : ℂ) * (gaussianAmp σ s : ℂ) *
      Complex.exp (I * (w : ℂ) * (p₀ : ℂ) * (s : ℂ))

@[simp, grind =]
lemma psiMixedInit_zero (ϑ w p₀ σ s : ℝ) :
    psiMixedInit ϑ w p₀ σ s 0 =
      (Real.cos (ϑ / 2) : ℂ) * (gaussianAmp σ s : ℂ) *
        Complex.exp (I * (w : ℂ) * (p₀ : ℂ) * (s : ℂ)) := rfl

@[simp, grind =]
lemma psiMixedInit_one (ϑ w p₀ σ s : ℝ) :
    psiMixedInit ϑ w p₀ σ s 1 =
      (Real.sin (ϑ / 2) : ℂ) * (gaussianAmp σ s : ℂ) *
        Complex.exp (I * (w : ℂ) * (p₀ : ℂ) * (s : ℂ)) := rfl

/-- Top component $\psi_-(t, s)$ for `psiSingleInit` (`\label{sol:psiminus}`,
`nptz_arxiv.tex:385`). -/
@[expose] def psiMinus (w p₀ σ t s : ℝ) : ℂ :=
  -(I * (w : ℂ) / 2) *
    ∫ σ' in (s - t)..(s + t),
      (Real.besselJ 0 (w * Real.sqrt (t ^ 2 - (s - σ') ^ 2)) : ℂ) *
        (gaussianAmp σ σ' : ℂ) * Complex.exp (I * (p₀ : ℂ) * (w : ℂ) * (σ' : ℂ))

/-- Bottom component $\psi_+(t, s)$ for `psiSingleInit` (`\label{sol:psiplus}`,
`nptz_arxiv.tex:381`). -/
@[expose] def psiPlus (w p₀ σ t s : ℝ) : ℂ :=
  Complex.exp (I * (p₀ : ℂ) * (w : ℂ) * ((s + t : ℝ) : ℂ)) * (gaussianAmp σ (s + t) : ℂ) -
    ((w / 2 : ℝ) : ℂ) *
      ∫ σ' in (s - t)..(s + t),
        ((Real.besselJ 1 (w * Real.sqrt (t ^ 2 - (s - σ') ^ 2)) /
            Real.sqrt (t ^ 2 - (s - σ') ^ 2) * (t - (s - σ')) : ℝ) : ℂ) *
          (gaussianAmp σ σ' : ℂ) * Complex.exp (I * (p₀ : ℂ) * (w : ℂ) * (σ' : ℂ))

/-- Transport-cancelled approximation $\tilde{\psi}_+(t, s)$ in Lemma 3.1. -/
@[expose] def tildePsiPlus (α β w p₀ σ t s : ℝ) : ℂ :=
  ((1 - α : ℝ) : ℂ) * Complex.exp (I * (p₀ : ℂ) * (w : ℂ) * ((t + s : ℝ) : ℂ)) *
      (gaussianAmp σ (t + s) : ℂ) -
    ((w / 2 : ℝ) : ℂ) *
      ∫ σ' in (s - t)..(s + t - 2 * t * β),
        ((Real.besselJ 1 (w * Real.sqrt (t ^ 2 - (s - σ') ^ 2)) /
            Real.sqrt (t ^ 2 - (s - σ') ^ 2) * (t - (s - σ')) : ℝ) : ℂ) *
          (gaussianAmp σ σ' : ℂ) * Complex.exp (I * (p₀ : ℂ) * (w : ℂ) * (σ' : ℂ))

/-! ### 5. Stationary Phase Wave Packets and Trajectory Barriers (§3.2–§3.3) -/

/-- Dimensionless energy $E_0(p_0) = \sqrt{1 + p_0^2}$ (Theorem 3.2, `nptz_arxiv.tex:464`). -/
@[expose] def energy0 (p₀ : ℝ) : ℝ := Real.sqrt (1 + p₀ ^ 2)

/-- Dimensionless group velocity $v_0(p_0) = p_0 / \sqrt{1 + p_0^2}$
(Theorem 3.2, `nptz_arxiv.tex:464`). -/
@[expose] def vel0 (p₀ : ℝ) : ℝ := p₀ / Real.sqrt (1 + p₀ ^ 2)

/-- Negative-energy left-moving packet
$\phi_+(t, s) = f_\sigma(s + v_0 t) e^{i\omega(p_0 s + E_0 t)}$. -/
@[expose] def phiPlusPacket (w p₀ σ t s : ℝ) : ℂ :=
  (gaussianAmp σ (s + vel0 p₀ * t) : ℂ) *
    Complex.exp (I * (w : ℂ) * ((p₀ * s + energy0 p₀ * t : ℝ) : ℂ))

/-- Positive-energy right-moving packet
$\phi_-(t, s) = f_\sigma(s - v_0 t) e^{i\omega(p_0 s - E_0 t)}$. -/
@[expose] def phiMinusPacket (w p₀ σ t s : ℝ) : ℂ :=
  (gaussianAmp σ (s - vel0 p₀ * t) : ℂ) *
    Complex.exp (I * (w : ℂ) * ((p₀ * s - energy0 p₀ * t : ℝ) : ℂ))

/-- Stationary phase approximation $U_1^-(t, s)$ to $\psi_-(t, s)$. -/
@[expose] def spaU1Minus (w p₀ σ t s : ℝ) : ℂ :=
  (1 / (2 * (energy0 p₀ : ℂ))) *
    (phiMinusPacket w p₀ σ t s - phiPlusPacket w p₀ σ t s)

/-- Stationary phase approximation $U_1^+(t, s)$ to $\psi_+(t, s)$. -/
@[expose] def spaU1Plus (w p₀ σ t s : ℝ) : ℂ :=
  (1 / (2 * (energy0 p₀ : ℂ))) *
    (phiMinusPacket w p₀ σ t s * ((energy0 p₀ - p₀ : ℝ) : ℂ) +
      phiPlusPacket w p₀ σ t s * ((energy0 p₀ + p₀ : ℝ) : ℂ))

/-- Parity-partner stationary phase approximation $U_2^-(t, s)$. -/
@[expose] def spaU2Minus (w p₀ σ t s : ℝ) : ℂ :=
  (1 / (2 * (energy0 p₀ : ℂ))) *
    (phiPlusPacket w p₀ σ t s * ((energy0 p₀ - p₀ : ℝ) : ℂ) +
      phiMinusPacket w p₀ σ t s * ((energy0 p₀ + p₀ : ℝ) : ℂ))

/-- Parity-partner stationary phase approximation $U_2^+(t, s)$. -/
@[expose] def spaU2Plus (w p₀ σ t s : ℝ) : ℂ :=
  (1 / (2 * (energy0 p₀ : ℂ))) *
    (-phiPlusPacket w p₀ σ t s + phiMinusPacket w p₀ σ t s)

/-- Full two-component stationary phase approximation $U = a_+ U_1 + a_- U_2$ for general
complex coefficients $(a_-, a_+) \in \mathbb{C}^2$. -/
@[expose] def spaUComplex (aMinus aPlus : ℂ) (w p₀ σ t s : ℝ) : Fin 2 → ℂ
  | 0 => aPlus * spaU1Minus w p₀ σ t s + aMinus * spaU2Minus w p₀ σ t s
  | 1 => aPlus * spaU1Plus w p₀ σ t s + aMinus * spaU2Plus w p₀ σ t s

@[simp, grind =]
lemma spaUComplex_zero (aMinus aPlus : ℂ) (w p₀ σ t s : ℝ) :
    spaUComplex aMinus aPlus w p₀ σ t s 0 =
      aPlus * spaU1Minus w p₀ σ t s + aMinus * spaU2Minus w p₀ σ t s := rfl

@[simp, grind =]
lemma spaUComplex_one (aMinus aPlus : ℂ) (w p₀ σ t s : ℝ) :
    spaUComplex aMinus aPlus w p₀ σ t s 1 =
      aPlus * spaU1Plus w p₀ σ t s + aMinus * spaU2Plus w p₀ σ t s := rfl

/-- Full two-component stationary phase approximation $U(t, s)$ for mixed real angle $\vartheta$
(real-angle specialization of `\label{Ufull}`). -/
@[expose] def spaUMixed (ϑ w p₀ σ t s : ℝ) : Fin 2 → ℂ
  | 0 => (Real.sin (ϑ / 2) : ℂ) * spaU1Minus w p₀ σ t s +
      (Real.cos (ϑ / 2) : ℂ) * spaU2Minus w p₀ σ t s
  | 1 => (Real.sin (ϑ / 2) : ℂ) * spaU1Plus w p₀ σ t s +
      (Real.cos (ϑ / 2) : ℂ) * spaU2Plus w p₀ σ t s

/-- Stationary phase spinor $U(t, s)$ at $a_- = 1, a_+ = 0$ ($\vartheta = 0$) analyzed in §3.3. -/
@[expose] def spaUPos (w p₀ σ t s : ℝ) : Fin 2 → ℂ := spaUMixed 0 w p₀ σ t s

/-- Stationary phase guiding velocity $v^{(U)}(t, s) = J(U) / \rho(U)$ for general complex
coefficients $(a_-, a_+)$. -/
@[expose] def spaVelocityComplex (aMinus aPlus : ℂ) (w p₀ σ t s : ℝ) : ℝ :=
  bohmVelocity (spaUComplex aMinus aPlus w p₀ σ t s)

/-- Stationary phase guiding velocity $v^{(U)}(t, s) = J(U) / \rho(U)$ at $\vartheta = 0$. -/
@[expose] def spaVelocity (w p₀ σ t s : ℝ) : ℝ := bohmVelocity (spaUPos w p₀ σ t s)

/-- Positive-energy spectral projection $c_- = \cos(\Theta_{+,p_0}/2)\, a_- +
\sin(\Theta_{+,p_0}/2)\, a_+$ onto the $\phi_-$ eigenspinor mode. -/
@[expose] def eigenAmpMinus (aMinus aPlus : ℂ) (p₀ : ℝ) : ℂ :=
  (Real.cos (thetaPos 1 p₀ / 2) : ℂ) * aMinus + (Real.sin (thetaPos 1 p₀ / 2) : ℂ) * aPlus

/-- Negative-energy spectral projection $c_+ = \sin(\Theta_{+,p_0}/2)\, a_- -
\cos(\Theta_{+,p_0}/2)\, a_+$ onto the $\phi_+$ eigenspinor mode. -/
@[expose] def eigenAmpPlus (aMinus aPlus : ℂ) (p₀ : ℝ) : ℂ :=
  (Real.sin (thetaPos 1 p₀ / 2) : ℂ) * aMinus - (Real.cos (thetaPos 1 p₀ / 2) : ℂ) * aPlus

/-- Complex coefficient of the right-moving asymptotic packet ($f_\sigma(s - |v_0| t)$). -/
@[expose] def rightPacketAmp (aMinus aPlus : ℂ) (p₀ : ℝ) : ℂ :=
  if 0 < p₀ then eigenAmpMinus aMinus aPlus p₀ else eigenAmpPlus aMinus aPlus p₀

/-- Complex coefficient of the left-moving asymptotic packet ($f_\sigma(s + |v_0| t)$). -/
@[expose] def leftPacketAmp (aMinus aPlus : ℂ) (p₀ : ℝ) : ℂ :=
  if 0 < p₀ then eigenAmpPlus aMinus aPlus p₀ else eigenAmpMinus aMinus aPlus p₀

/-- Generalized rescaled guiding ODE right-hand side $F(x, y)$ with mode amplitude ratio
$r > 0$ and relative phase offset $\varphi \in \mathbb{R}$. -/
@[expose] def rescaledFieldGen (Θ₀ r a w φ x y : ℝ) : ℝ :=
  Real.cos Θ₀ * (Real.exp (2 * x * y) - r ^ 2) / (Real.exp (2 * x * y) + r ^ 2) +
    Real.sin Θ₀ * (2 * r * Real.exp (x * y)) / (Real.exp (2 * x * y) + r ^ 2) *
      Real.cos (a * w * x + φ)

/-- Rescaled guiding ODE right-hand side $F(x, y)$ (`\label{xyODE}`, `nptz_arxiv.tex:550`), where
$\eta = \tan(\Theta_0 / 2)$. -/
@[expose] def rescaledFieldF (Θ₀ a w x y : ℝ) : ℝ :=
  rescaledFieldGen Θ₀ (Real.tan (Θ₀ / 2)) a w 0 x y

/-- Generalized zero-locus curve $y_0(x)$ for `rescaledFieldGen Θ₀ r a w φ x`. -/
@[expose] def zeroCurveY0Gen (Θ₀ r a w φ x : ℝ) : ℝ :=
  (1 / x) * Real.log (r /
    (Real.tan Θ₀ * Real.cos (a * w * x + φ) +
      Real.sqrt (1 + Real.tan Θ₀ ^ 2 * Real.cos (a * w * x + φ) ^ 2)))

/-- Zero-locus curve $y_0(x)$ of `rescaledFieldF` (§3.3, `nptz_arxiv.tex:569`). -/
@[expose] def zeroCurveY0 (Θ₀ a w x : ℝ) : ℝ := zeroCurveY0Gen Θ₀ (Real.tan (Θ₀ / 2)) a w 0 x

/-- Unclamped logarithmic upper hyperbola constant
$\ln\frac{\tan(\Theta_0/2)}{\sqrt{1+\tan^2\Theta_0}-\tan\Theta_0}$. -/
@[expose] def unclampedBarrierCPlus (Θ₀ : ℝ) : ℝ :=
  Real.log (Real.tan (Θ₀ / 2) / (Real.sqrt (1 + Real.tan Θ₀ ^ 2) - Real.tan Θ₀))

/-- Lower hyperbola constant
$C_-(\Theta_0) = \ln\frac{\tan(\Theta_0/2)}{\sqrt{1+\tan^2\Theta_0}+\tan\Theta_0}$
(`nptz_arxiv.tex:577`). -/
@[expose] def barrierCMinus (Θ₀ : ℝ) : ℝ :=
  Real.log (Real.tan (Θ₀ / 2) / (Real.sqrt (1 + Real.tan Θ₀ ^ 2) + Real.tan Θ₀))

/-- Upper hyperbola constant
$C_+(\Theta_0) = \max\bigl\{0,\,
\ln\frac{\tan(\Theta_0/2)}{\sqrt{1+\tan^2\Theta_0}-\tan\Theta_0}\bigr\}$
(`nptz_arxiv.tex:578`). -/
@[expose] def barrierCPlus (Θ₀ : ℝ) : ℝ := max 0 (unclampedBarrierCPlus Θ₀)

/-- Generalized lower hyperbola constant
$\min\bigl\{0,\, \ln\frac{r}{\sqrt{1+\tan^2\Theta_0}+\tan\Theta_0}\bigr\}$ for general mode ratio
$r > 0$. -/
@[expose] def genBarrierCMinus (Θ₀ r : ℝ) : ℝ :=
  min 0 (Real.log (r / (Real.sqrt (1 + Real.tan Θ₀ ^ 2) + Real.tan Θ₀)))

/-- Generalized upper hyperbola constant
$\max\bigl\{0,\, \ln\frac{r}{\sqrt{1+\tan^2\Theta_0}-\tan\Theta_0}\bigr\}$ for general mode ratio
$r > 0$. -/
@[expose] def genBarrierCPlus (Θ₀ r : ℝ) : ℝ :=
  max 0 (Real.log (r / (Real.sqrt (1 + Real.tan Θ₀ ^ 2) - Real.tan Θ₀)))

/-- Unclamped logarithmic upper curve $\ln(\dots) / x$ (used only to illustrate why the
`max 0` clamp in `barrierCPlus` at `nptz_arxiv.tex:578` is required for $\Theta_0 < \pi/4$). -/
@[expose] def unclampedBarrierBPlus (Θ₀ x : ℝ) : ℝ := unclampedBarrierCPlus Θ₀ / x

/-- Lower hyperbola curve $B_-(x) = C_-(\Theta_0) / x$ (`nptz_arxiv.tex:575`, `fig1a.png`). -/
@[expose] def barrierBMinus (Θ₀ x : ℝ) : ℝ := barrierCMinus Θ₀ / x

/-- Upper hyperbola curve $B_+(x) = C_+(\Theta_0) / x$ (`nptz_arxiv.tex:575, 578`, `fig1a.png`,
`fig1b.png`). -/
@[expose] def barrierBPlus (Θ₀ x : ℝ) : ℝ := barrierCPlus Θ₀ / x

/-- Generalized lower hyperbola curve `genBarrierCMinus Θ₀ r / x`. -/
@[expose] def genBarrierBMinus (Θ₀ r x : ℝ) : ℝ := genBarrierCMinus Θ₀ r / x

/-- Generalized upper hyperbola curve `genBarrierCPlus Θ₀ r / x`. -/
@[expose] def genBarrierBPlus (Θ₀ r x : ℝ) : ℝ := genBarrierCPlus Θ₀ r / x

/-- Lower spacetime hyperbola $s_-(t) = \sigma^2 C_-(\Theta_0) / (v_0 t)$ (`nptz_arxiv.tex:594`). -/
@[expose] def hyperbolaSMinus (Θ₀ σ v₀ t : ℝ) : ℝ := σ ^ 2 * barrierCMinus Θ₀ / (v₀ * t)

/-- Upper spacetime hyperbola $s_+(t) = \sigma^2 C_+(\Theta_0) / (v_0 t)$ (`nptz_arxiv.tex:594`). -/
@[expose] def hyperbolaSPlus (Θ₀ σ v₀ t : ℝ) : ℝ := σ ^ 2 * barrierCPlus Θ₀ / (v₀ * t)

/-- Generalized lower spacetime hyperbola $\sigma^2 C_-(r) / (v_0 t)$. -/
@[expose] def genHyperbolaSMinus (Θ₀ r σ v₀ t : ℝ) : ℝ := σ ^ 2 * genBarrierCMinus Θ₀ r / (v₀ * t)

/-- Generalized upper spacetime hyperbola $\sigma^2 C_+(r) / (v_0 t)$. -/
@[expose] def genHyperbolaSPlus (Θ₀ r σ v₀ t : ℝ) : ℝ := σ ^ 2 * genBarrierCPlus Θ₀ r / (v₀ * t)

/-- Quantum equilibrium measure $\mathbf{P}^{\Psi_0}(ds) = |\Psi_0(s)|^2\,ds$ associated with an
initial spinor wave function $\Psi_0$ (Definition 3.3, `nptz_arxiv.tex:614`). -/
@[expose] def quantumEquilibriumMeasure (ψ₀ : ℝ → Fin 2 → ℂ) : Measure ℝ :=
  MeasureTheory.volume.withDensity fun s ↦ ENNReal.ofReal (diracDensity (ψ₀ s))

/-- Quantitative $\varepsilon$-typicality of a property $P : \mathbb{R} \to \mathrm{Prop}$ of
initial particle positions with respect to the quantum equilibrium distribution
$\mathbf{P}^{\Psi_0}$ (Definition 3.3, `nptz_arxiv.tex:613–615`): the exceptional set
$\{q_0 \mid \neg P(q_0)\}$ has $\mathbf{P}^{\Psi_0}$-measure strictly less than $\varepsilon$. -/
@[expose] def IsQuantumTypicalWithin (ψ₀ : ℝ → Fin 2 → ℂ) (ε : ℝ) (P : ℝ → Prop) : Prop :=
  quantumEquilibriumMeasure ψ₀ {q₀ : ℝ | ¬ P q₀} < ENNReal.ofReal ε

end Papers.arxiv_2512_21423
