module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Lapo, Samuele Mosso,
   J. Nathan Kutz, "Phasor notation of Dynamic Mode Decomposition",
   arXiv:2509.03183 (v1), https://arxiv.org/abs/2509.03183v1.
   Original paper copyright (c) 2025 Karl Lapo, Samuele Mosso, J. Nathan Kutz,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode,
   Section 5). Modifications: mathematical statements and proofs translated and
   formalized in Lean 4; no endorsement by the original authors is implied.
   See README.md. -/

public import PaperLib.Geometry.Euclidean.AnnularSector
public import Mathlib.GroupTheory.Perm.Basic

/-!
# Core Definitions for Phasor-Notation Dynamic Mode Decomposition (`arXiv:2509.03183v1`)

Core data structures and definitions for the Dynamic Mode Decomposition (DMD) model, complex
conjugate pairs, phasor notation ($\boldsymbol{\varphi}$, $\boldsymbol{\mathcal{W}}$, $\mathbf{S}$),
time-delay shifts, and amplitude rescaling from Sections 1, 2, and 4 of Karl Lapo, Samuele Mosso,
and J. Nathan Kutz, *Phasor notation of Dynamic Mode Decomposition* (`arXiv:2509.03183v1`), built
on canonical `Real.arctan2` from `PaperLib.Geometry.Euclidean.AnnularSector`.
-/

public section

namespace Papers.arxiv_2509_03183

/-- A single Dynamic Mode Decomposition (DMD) mode over spatial domain `X`, consisting of a
complex-valued spatial mode $\boldsymbol{\phi}$, a complex continuous-time eigenvalue $\lambda$,
and a real scalar amplitude $b$. -/
@[ext]
structure DmdMode (X : Type*) where
  /-- The complex-valued spatial mode $\boldsymbol{\phi} : X \to \mathbb{C}$. -/
  spatialMode : X → ℂ
  /-- The complex continuous-time eigenvalue $\lambda = \mu + i \omega \in \mathbb{C}$. -/
  eigenvalue : ℂ
  /-- The real scalar mode amplitude $b \in \mathbb{R}$. -/
  amplitude : ℝ

section DmdCore

variable {X : Type*}

/-- Real part $\boldsymbol{\phi}^R(x) = \mathrm{Re}(\boldsymbol{\phi}(x))$ of a DMD spatial mode. -/
def DmdMode.modeRe (m : DmdMode X) (x : X) : ℝ :=
  (m.spatialMode x).re

/-- Unfolding identity for `DmdMode.modeRe`. -/
theorem DmdMode.modeRe_def (m : DmdMode X) (x : X) : m.modeRe x = (m.spatialMode x).re := by rfl

@[simp, grind =]
theorem DmdMode.modeRe_mk (φ : X → ℂ) (lam : ℂ) (b : ℝ) (x : X) :
    (DmdMode.mk φ lam b).modeRe x = (φ x).re := by rfl

/-- Imaginary part $\boldsymbol{\phi}^I(x) = \mathrm{Im}(\boldsymbol{\phi}(x))$ of a DMD spatial
mode. -/
def DmdMode.modeIm (m : DmdMode X) (x : X) : ℝ :=
  (m.spatialMode x).im

/-- Unfolding identity for `DmdMode.modeIm`. -/
theorem DmdMode.modeIm_def (m : DmdMode X) (x : X) : m.modeIm x = (m.spatialMode x).im := by rfl

@[simp, grind =]
theorem DmdMode.modeIm_mk (φ : X → ℂ) (lam : ℂ) (b : ℝ) (x : X) :
    (DmdMode.mk φ lam b).modeIm x = (φ x).im := by rfl

/-- Exponential growth or decay rate $\mu = \mathrm{Re}(\lambda)$ of a DMD mode. -/
def DmdMode.growthRate (m : DmdMode X) : ℝ :=
  m.eigenvalue.re

/-- Unfolding identity for `DmdMode.growthRate`. -/
theorem DmdMode.growthRate_def (m : DmdMode X) : m.growthRate = m.eigenvalue.re := by rfl

@[simp, grind =]
theorem DmdMode.growthRate_mk (φ : X → ℂ) (lam : ℂ) (b : ℝ) :
    (DmdMode.mk φ lam b).growthRate = lam.re := by rfl

/-- Angular oscillation frequency $\omega = \mathrm{Im}(\lambda)$ of a DMD mode. -/
def DmdMode.angularFreq (m : DmdMode X) : ℝ :=
  m.eigenvalue.im

/-- Unfolding identity for `DmdMode.angularFreq`. -/
theorem DmdMode.angularFreq_def (m : DmdMode X) : m.angularFreq = m.eigenvalue.im := by rfl

@[simp, grind =]
theorem DmdMode.angularFreq_mk (φ : X → ℂ) (lam : ℂ) (b : ℝ) :
    (DmdMode.mk φ lam b).angularFreq = lam.im := by rfl

/-- Spatiotemporal evaluation $\boldsymbol{\phi}(x) e^{\lambda t} b$ of a single DMD mode at time
$t$ and spatial point $x$. -/
noncomputable def DmdMode.eval (m : DmdMode X) (t : ℝ) (x : X) : ℂ :=
  m.spatialMode x * Complex.exp (m.eigenvalue * t) * m.amplitude

/-- Unfolding identity for `DmdMode.eval`. -/
theorem DmdMode.eval_def (m : DmdMode X) (t : ℝ) (x : X) :
    m.eval t x = m.spatialMode x * Complex.exp (m.eigenvalue * t) * m.amplitude := by rfl

@[simp, grind =]
theorem DmdMode.eval_mk (φ : X → ℂ) (lam : ℂ) (b : ℝ) (t : ℝ) (x : X) :
    (DmdMode.mk φ lam b).eval t x = φ x * Complex.exp (lam * t) * b := by rfl

/-- Rank-$r$ DMD superposition $\tilde{\mathbf{x}}(t, x) = \sum_{j=1}^r \boldsymbol{\phi}_j(x)
e^{\lambda_j t} b_j$. -/
noncomputable def dmdEval {r : ℕ} (modes : Fin r → DmdMode X) (t : ℝ) (x : X) : ℂ :=
  ∑ j, (modes j).eval t x

/-- Unfolding identity for `dmdEval`. -/
theorem dmdEval_def {r : ℕ} (modes : Fin r → DmdMode X) (t : ℝ) (x : X) :
    dmdEval modes t x = ∑ j, (modes j).eval t x := by rfl

/-- Complex conjugate partner $\boldsymbol{\phi}^*, \lambda^*$ of a DMD mode with shared real
amplitude $b$. -/
def DmdMode.conj (m : DmdMode X) : DmdMode X where
  spatialMode := fun x ↦ starRingEnd ℂ (m.spatialMode x)
  eigenvalue := starRingEnd ℂ m.eigenvalue
  amplitude := m.amplitude

/-- Unfolding identity for `DmdMode.conj`. -/
theorem DmdMode.conj_def (m : DmdMode X) :
    m.conj =
      ⟨fun x ↦ starRingEnd ℂ (m.spatialMode x), starRingEnd ℂ m.eigenvalue, m.amplitude⟩ := by
  rfl

@[simp, grind =]
theorem DmdMode.conj_spatialMode (m : DmdMode X) (x : X) :
    m.conj.spatialMode x = starRingEnd ℂ (m.spatialMode x) := by rfl

@[simp, grind =]
theorem DmdMode.conj_eigenvalue (m : DmdMode X) :
    m.conj.eigenvalue = starRingEnd ℂ m.eigenvalue := by rfl

@[simp, grind =]
theorem DmdMode.conj_amplitude (m : DmdMode X) :
    m.conj.amplitude = m.amplitude := by rfl

@[simp, grind =]
theorem DmdMode.conj_modeRe (m : DmdMode X) (x : X) : m.conj.modeRe x = m.modeRe x := by rfl

@[simp, grind =]
theorem DmdMode.conj_modeIm (m : DmdMode X) (x : X) : m.conj.modeIm x = -m.modeIm x := by rfl

@[simp, grind =]
theorem DmdMode.conj_growthRate (m : DmdMode X) : m.conj.growthRate = m.growthRate := by rfl

@[simp, grind =]
theorem DmdMode.conj_angularFreq (m : DmdMode X) : m.conj.angularFreq = -m.angularFreq := by rfl

/-- A rank-$r$ DMD mode family is conjugate-paired if there is an involutive permutation of the
mode indices sending each mode to its complex conjugate (allowing self-conjugate real/DC modes as
fixed points). -/
def IsConjugatePaired {r : ℕ} (modes : Fin r → DmdMode X) : Prop :=
  ∃ σ : Equiv.Perm (Fin r), (∀ j, σ (σ j) = j) ∧ ∀ j, modes (σ j) = (modes j).conj

/-- Unfolding identity for `IsConjugatePaired`. -/
theorem isConjugatePaired_def {r : ℕ} (modes : Fin r → DmdMode X) :
    IsConjugatePaired modes =
      ∃ σ : Equiv.Perm (Fin r), (∀ j, σ (σ j) = j) ∧ ∀ j, modes (σ j) = (modes j).conj := by
  rfl

@[simp, grind =]
theorem isConjugatePaired_iff {r : ℕ} {modes : Fin r → DmdMode X} :
    IsConjugatePaired modes ↔
      ∃ σ : Equiv.Perm (Fin r), (∀ j, σ (σ j) = j) ∧ ∀ j, modes (σ j) = (modes j).conj := by
  exact Iff.rfl

/-- Real trigonometric DMD sum $\sum_{j=1}^r b_j e^{\mu_j t} (\phi^R_j(x) \cos(\omega_j t) -
\phi^I_j(x) \sin(\omega_j t))$. -/
noncomputable def dmdRealSum {r : ℕ} (modes : Fin r → DmdMode X) (t : ℝ) (x : X) : ℝ :=
  ∑ j, (modes j).amplitude * Real.exp ((modes j).growthRate * t) *
    ((modes j).modeRe x * Real.cos ((modes j).angularFreq * t) -
      (modes j).modeIm x * Real.sin ((modes j).angularFreq * t))

/-- Unfolding identity for `dmdRealSum`. -/
theorem dmdRealSum_def {r : ℕ} (modes : Fin r → DmdMode X) (t : ℝ) (x : X) :
    dmdRealSum modes t x =
      ∑ j, (modes j).amplitude * Real.exp ((modes j).growthRate * t) *
        ((modes j).modeRe x * Real.cos ((modes j).angularFreq * t) -
          (modes j).modeIm x * Real.sin ((modes j).angularFreq * t)) := by rfl

/-- Spatially-varying phase shift $\boldsymbol{\varphi}(x) = \mathrm{atan2}(\boldsymbol{\phi}^I(x),
\boldsymbol{\phi}^R(x))$ of a DMD mode via canonical `Real.arctan2`. -/
noncomputable def DmdMode.phaseShift (m : DmdMode X) (x : X) : ℝ :=
  Real.arctan2 (m.modeIm x) (m.modeRe x)

/-- Unfolding identity for `DmdMode.phaseShift`. -/
theorem DmdMode.phaseShift_def (m : DmdMode X) (x : X) :
    m.phaseShift x = Real.arctan2 (m.modeIm x) (m.modeRe x) := by rfl

/-- Spatiotemporal waveform
$\boldsymbol{\mathcal{W}}(t, x) = \cos(\omega t + \boldsymbol{\varphi}(x))$ of a DMD mode. -/
noncomputable def DmdMode.waveform (m : DmdMode X) (t : ℝ) (x : X) : ℝ :=
  Real.cos (m.angularFreq * t + m.phaseShift x)

/-- Unfolding identity for `DmdMode.waveform`. -/
theorem DmdMode.waveform_def (m : DmdMode X) (t : ℝ) (x : X) :
    m.waveform t x = Real.cos (m.angularFreq * t + m.phaseShift x) := by rfl

/-- Nonnegative spatial pattern $\mathbf{S}(x) = \sqrt{\phi^R(x)^2 + \phi^I(x)^2}$ of a DMD mode. -/
noncomputable def DmdMode.spatialPattern (m : DmdMode X) (x : X) : ℝ :=
  √(m.modeRe x ^ 2 + m.modeIm x ^ 2)

/-- Unfolding identity for `DmdMode.spatialPattern`. -/
theorem DmdMode.spatialPattern_def (m : DmdMode X) (x : X) :
    m.spatialPattern x = √(m.modeRe x ^ 2 + m.modeIm x ^ 2) := by rfl

/-- Single-mode phasor evaluation
$b \, \mathbf{S}(x) \, \boldsymbol{\mathcal{W}}(t, x) \, e^{\mu t}$. -/
noncomputable def DmdMode.phasorEval (m : DmdMode X) (t : ℝ) (x : X) : ℝ :=
  m.amplitude * m.spatialPattern x * m.waveform t x * Real.exp (m.growthRate * t)

/-- Unfolding identity for `DmdMode.phasorEval`. -/
theorem DmdMode.phasorEval_def (m : DmdMode X) (t : ℝ) (x : X) :
    m.phasorEval t x =
      m.amplitude * m.spatialPattern x * m.waveform t x * Real.exp (m.growthRate * t) := by rfl

/-- Rank-$r$ DMD phasor superposition $\sum_{j=1}^r b_j \mathbf{S}_j(x)
\boldsymbol{\mathcal{W}}_j(t, x) e^{\mu_j t}$. -/
noncomputable def dmdPhasorEval {r : ℕ} (modes : Fin r → DmdMode X) (t : ℝ) (x : X) : ℝ :=
  ∑ j, (modes j).phasorEval t x

/-- Unfolding identity for `dmdPhasorEval`. -/
theorem dmdPhasorEval_def {r : ℕ} (modes : Fin r → DmdMode X) (t : ℝ) (x : X) :
    dmdPhasorEval modes t x = ∑ j, (modes j).phasorEval t x := by rfl

/-- Time-delayed view of a DMD mode shifted by delay $\tau$, multiplying the spatial mode by
$e^{\lambda \tau}$ while preserving the eigenvalue $\lambda$ and amplitude $b$. -/
noncomputable def DmdMode.timeDelay (m : DmdMode X) (τ : ℝ) : DmdMode X where
  spatialMode := fun x ↦ m.spatialMode x * Complex.exp (m.eigenvalue * τ)
  eigenvalue := m.eigenvalue
  amplitude := m.amplitude

/-- Unfolding identity for `DmdMode.timeDelay`. -/
theorem DmdMode.timeDelay_def (m : DmdMode X) (τ : ℝ) :
    m.timeDelay τ =
      ⟨fun x ↦ m.spatialMode x * Complex.exp (m.eigenvalue * τ),
        m.eigenvalue, m.amplitude⟩ := by
  rfl

@[simp, grind =]
theorem DmdMode.timeDelay_spatialMode (m : DmdMode X) (τ : ℝ) (x : X) :
    (m.timeDelay τ).spatialMode x = m.spatialMode x * Complex.exp (m.eigenvalue * τ) := by rfl

@[simp, grind =]
theorem DmdMode.timeDelay_eigenvalue (m : DmdMode X) (τ : ℝ) :
    (m.timeDelay τ).eigenvalue = m.eigenvalue := by rfl

@[simp, grind =]
theorem DmdMode.timeDelay_amplitude (m : DmdMode X) (τ : ℝ) :
    (m.timeDelay τ).amplitude = m.amplitude := by rfl

@[simp, grind =]
theorem DmdMode.timeDelay_growthRate (m : DmdMode X) (τ : ℝ) :
    (m.timeDelay τ).growthRate = m.growthRate := by rfl

@[simp, grind =]
theorem DmdMode.timeDelay_angularFreq (m : DmdMode X) (τ : ℝ) :
    (m.timeDelay τ).angularFreq = m.angularFreq := by rfl

/-- Rescaling of the scalar amplitude of a DMD mode by a real factor $c$, leaving the complex
spatial mode and eigenvalue unchanged. -/
def DmdMode.scaleAmplitude (c : ℝ) (m : DmdMode X) : DmdMode X where
  spatialMode := m.spatialMode
  eigenvalue := m.eigenvalue
  amplitude := c * m.amplitude

/-- Unfolding identity for `DmdMode.scaleAmplitude`. -/
theorem DmdMode.scaleAmplitude_def (c : ℝ) (m : DmdMode X) :
    DmdMode.scaleAmplitude c m = ⟨m.spatialMode, m.eigenvalue, c * m.amplitude⟩ := by rfl

@[simp, grind =]
theorem DmdMode.scaleAmplitude_spatialMode (c : ℝ) (m : DmdMode X) :
    (DmdMode.scaleAmplitude c m).spatialMode = m.spatialMode := by rfl

@[simp, grind =]
theorem DmdMode.scaleAmplitude_eigenvalue (c : ℝ) (m : DmdMode X) :
    (DmdMode.scaleAmplitude c m).eigenvalue = m.eigenvalue := by rfl

@[simp, grind =]
theorem DmdMode.scaleAmplitude_amplitude (c : ℝ) (m : DmdMode X) :
    (DmdMode.scaleAmplitude c m).amplitude = c * m.amplitude := by rfl

end DmdCore

end Papers.arxiv_2509_03183
