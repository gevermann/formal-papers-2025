module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruyin Wan, George Em Karniadakis, Panos
   Stinis, "From LIF to QIF: Toward Differentiable Spiking Neurons for Scientific Machine
   Learning", arXiv:2511.06614 (v1), https://arxiv.org/abs/2511.06614. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Oscillatory QIF Neuron Dynamics and Phase Representation

Formalizes the quadratic integrate-and-fire (QIF) subthreshold membrane dynamics, equilibrium
structure, exact phase transformation to the $\Theta$-neuron representation, constant-velocity
free phase evolution, and smooth phase transition curve (PTC) under instantaneous delta-coupled
synaptic inputs.

## Main declarations

- `qifRhs`: subthreshold QIF membrane potential drift $V(V - 1) + I_0$.
- `qifOmega`, `phiTheta`: natural oscillation frequency $\sqrt{I_0 - 1/4}$ and threshold phase
  $\phi_\Theta = \tau_m \pi / \sqrt{I_0 - 1/4}$ for suprathreshold drive $I_0 > 1/4$.
- `qifPhase`, `qifPhaseInv`: smooth diffeomorphism $\Phi : \mathbb{R} \to (0, \phi_\Theta)$ and
  its inverse $\Phi^{-1} : (0, \phi_\Theta) \to \mathbb{R}$.
- `hasDerivAt_qifPhase_comp_ode`, `qifPhase_comp_ode_eq`: any solution of
  $\tau_m \dot{V}(t) = V(t)(V(t) - 1) + I_0$ evolves at unit phase speed $\dot{\phi}(t) = 1$.
- `qifPTC`, `qifPTCPhiDeriv`, `qifPTCWeightDeriv`: phase transition curve
  $H(\phi, w) = \Phi(\Phi^{-1}(\phi) + w)$ and its exact partial derivatives.

## Source correspondence

- `manuscript.tex` (`arXiv:2511.06614v1`), Section 3.1
  (`\label{eq:qif_v}`) and Section 3.3.1 (`\label{eq:oqif_v}` through `\label{eq:oqif_ptc}`).
-/

public section

namespace Papers.arxiv_2511_06614

open Set Filter
open scoped Topology

/-! ### Subthreshold QIF Dynamics and Equilibria -/

/-- Right-hand side `V * (V - 1) + I₀` of the quadratic integrate-and-fire membrane equation. -/
noncomputable def qifRhs (I₀ V : ℝ) : ℝ :=
  V * (V - 1) + I₀

theorem qifRhs_def (I₀ V : ℝ) : qifRhs I₀ V = V * (V - 1) + I₀ := by
  unfold qifRhs; rfl

/-- Zero-input resting equilibrium `V = 0` of the QIF dynamics. -/
theorem qifRhs_zero_rest : qifRhs 0 0 = 0 := by
  simp [qifRhs]

/-- Zero-input unstable separatrix equilibrium `V = 1` of the QIF dynamics. -/
theorem qifRhs_zero_sep : qifRhs 0 1 = 0 := by
  simp [qifRhs]

/-- Between the resting potential `0` and separatrix `1`, zero-input QIF drift is negative. -/
theorem qifRhs_zero_neg_of_mem_Ioo {V : ℝ} (h0 : 0 < V) (h1 : V < 1) :
    qifRhs 0 V < 0 := by
  rw [qifRhs_def, add_zero]
  nlinarith

/-- Above the separatrix `V > 1`, zero-input QIF drift is strictly positive. -/
theorem qifRhs_zero_pos_of_one_lt {V : ℝ} (h1 : 1 < V) :
    0 < qifRhs 0 V := by
  rw [qifRhs_def, add_zero]
  nlinarith

/-- Completing the square: `V * (V - 1) + I₀ = (I₀ - 1 / 4) + (V - 1 / 2) ^ 2`. -/
theorem qifRhs_eq_sq_add (I₀ V : ℝ) :
    qifRhs I₀ V = (I₀ - 1 / 4) + (V - 1 / 2) ^ 2 := by
  rw [qifRhs_def]
  ring

/-- For suprathreshold drive `I₀ > 1 / 4`, the QIF drift is strictly positive everywhere. -/
theorem qifRhs_pos {I₀ : ℝ} (hI : 1 / 4 < I₀) (V : ℝ) :
    0 < qifRhs I₀ V := by
  rw [qifRhs_eq_sq_add]
  have h1 : 0 < I₀ - 1 / 4 := by linarith
  have h2 : 0 ≤ (V - 1 / 2) ^ 2 := sq_nonneg _
  linarith

/-- Right-hand side `-λ * (V - V_rest) + I` of the leaky integrate-and-fire (LIF) membrane
equation `τₘ * V'(t) = -λ * (V(t) - V_rest) + I(t)`. -/
noncomputable def lifRhs (lam Vrest I V : ℝ) : ℝ :=
  -lam * (V - Vrest) + I

theorem lifRhs_def (lam Vrest I V : ℝ) :
    lifRhs lam Vrest I V = -lam * (V - Vrest) + I := by
  unfold lifRhs; rfl

/-- Resting equilibrium `lifRhs lam Vrest 0 Vrest = 0` of the zero-input LIF neuron. -/
theorem lifRhs_zero_rest (lam Vrest : ℝ) :
    lifRhs lam Vrest 0 Vrest = 0 := by
  simp [lifRhs]

/-- Exact constant-current trajectory of the linear LIF subthreshold equation
`τₘ * V'(t) = -lam * (V(t) - Vrest) + I₀`. -/
noncomputable def lifConstCurrentSol (τₘ lam Vrest I₀ V₀ t : ℝ) : ℝ :=
  Vrest + I₀ / lam + (V₀ - Vrest - I₀ / lam) * Real.exp (-(lam / τₘ) * t)

theorem lifConstCurrentSol_def (τₘ lam Vrest I₀ V₀ t : ℝ) :
    lifConstCurrentSol τₘ lam Vrest I₀ V₀ t =
      Vrest + I₀ / lam + (V₀ - Vrest - I₀ / lam) * Real.exp (-(lam / τₘ) * t) := by
  unfold lifConstCurrentSol; rfl

/-- Initial value `V(0) = V₀` of the constant-current LIF trajectory. -/
theorem lifConstCurrentSol_zero (τₘ lam Vrest I₀ V₀ : ℝ) :
    lifConstCurrentSol τₘ lam Vrest I₀ V₀ 0 = V₀ := by
  rw [lifConstCurrentSol_def]
  simp

/-- `lifConstCurrentSol` satisfies the LIF subthreshold ODE `τₘ * V'(t) = lifRhs lam Vrest I₀ (V t)`
for `τₘ ≠ 0` and `lam ≠ 0`. -/
theorem hasDerivAt_lifConstCurrentSol {τₘ lam Vrest I₀ V₀ : ℝ} (hτ : τₘ ≠ 0) (hlam : lam ≠ 0)
    (t : ℝ) :
    HasDerivAt (lifConstCurrentSol τₘ lam Vrest I₀ V₀)
      (lifRhs lam Vrest I₀ (lifConstCurrentSol τₘ lam Vrest I₀ V₀ t) / τₘ) t := by
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-(lam / τₘ) * s))
      (Real.exp (-(lam / τₘ) * t) * (-(lam / τₘ))) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ -(lam / τₘ) * s) (-(lam / τₘ)) t := by
      simpa using (hasDerivAt_id t).const_mul (-(lam / τₘ))
    exact Real.hasDerivAt_exp (-(lam / τₘ) * t) |>.comp t hlin
  have hmul := (hexp.const_mul (V₀ - Vrest - I₀ / lam)).const_add (Vrest + I₀ / lam)
  have hval :
      (V₀ - Vrest - I₀ / lam) * (Real.exp (-(lam / τₘ) * t) * -(lam / τₘ)) =
      lifRhs lam Vrest I₀ (lifConstCurrentSol τₘ lam Vrest I₀ V₀ t) / τₘ := by
    rw [lifRhs_def, lifConstCurrentSol_def]
    field_simp [hτ, hlam]
    ring
  unfold lifConstCurrentSol
  rwa [hval] at hmul

/-! ### Phase Transformation Parameters and Maps -/

/-- Natural frequency scale `sqrt (I₀ - 1 / 4)` for suprathreshold oscillatory QIF neurons. -/
noncomputable def qifOmega (I₀ : ℝ) : ℝ :=
  Real.sqrt (I₀ - 1 / 4)

theorem qifOmega_def (I₀ : ℝ) : qifOmega I₀ = Real.sqrt (I₀ - 1 / 4) := by
  unfold qifOmega; rfl

/-- Positivity of `qifOmega I₀` for suprathreshold current `I₀ > 1 / 4`. -/
theorem qifOmega_pos {I₀ : ℝ} (hI : 1 / 4 < I₀) : 0 < qifOmega I₀ :=
  Real.sqrt_pos.2 (by linarith)

/-- Squaring `qifOmega I₀` recovers `I₀ - 1 / 4` when `1 / 4 ≤ I₀`. -/
theorem qifOmega_sq {I₀ : ℝ} (hI : 1 / 4 ≤ I₀) : (qifOmega I₀) ^ 2 = I₀ - 1 / 4 :=
  Real.sq_sqrt (by linarith)

/-- Threshold phase `phiTheta = τₘ * π / sqrt (I₀ - 1 / 4)` corresponding to `V = +∞`. -/
noncomputable def phiTheta (τₘ I₀ : ℝ) : ℝ :=
  τₘ * Real.pi / qifOmega I₀

theorem phiTheta_def (τₘ I₀ : ℝ) : phiTheta τₘ I₀ = τₘ * Real.pi / qifOmega I₀ := by
  unfold phiTheta; rfl

/-- Positivity of the threshold phase `phiTheta τₘ I₀` for `τₘ > 0` and `I₀ > 1 / 4`. -/
theorem phiTheta_pos {τₘ I₀ : ℝ} (hτ : 0 < τₘ) (hI : 1 / 4 < I₀) : 0 < phiTheta τₘ I₀ :=
  div_pos (mul_pos hτ Real.pi_pos) (qifOmega_pos hI)

/-- Phase map `Φ(V)` transforming the QIF membrane potential `V ∈ ℝ` into `(0, phiTheta)`. -/
noncomputable def qifPhase (τₘ I₀ V : ℝ) : ℝ :=
  (τₘ / qifOmega I₀) * (Real.arctan ((V - 1 / 2) / qifOmega I₀) + Real.pi / 2)

theorem qifPhase_def (τₘ I₀ V : ℝ) :
    qifPhase τₘ I₀ V =
      (τₘ / qifOmega I₀) * (Real.arctan ((V - 1 / 2) / qifOmega I₀) + Real.pi / 2) := by
  unfold qifPhase; rfl

/-- Inverse phase map `Φ⁻¹(φ)` mapping `(0, phiTheta)` back onto `ℝ`. -/
noncomputable def qifPhaseInv (τₘ I₀ φ : ℝ) : ℝ :=
  1 / 2 + qifOmega I₀ * Real.tan ((qifOmega I₀ / τₘ) * φ - Real.pi / 2)

theorem qifPhaseInv_def (τₘ I₀ φ : ℝ) :
    qifPhaseInv τₘ I₀ φ =
      1 / 2 + qifOmega I₀ * Real.tan ((qifOmega I₀ / τₘ) * φ - Real.pi / 2) := by
  unfold qifPhaseInv; rfl

/-- Every voltage `V ∈ ℝ` maps strictly inside the phase interval `(0, phiTheta τₘ I₀)`. -/
theorem qifPhase_mem_Ioo {τₘ I₀ : ℝ} (hτ : 0 < τₘ) (hI : 1 / 4 < I₀) (V : ℝ) :
    qifPhase τₘ I₀ V ∈ Ioo 0 (phiTheta τₘ I₀) := by
  have hω : 0 < qifOmega I₀ := qifOmega_pos hI
  have hc : 0 < τₘ / qifOmega I₀ := div_pos hτ hω
  obtain ⟨ha1, ha2⟩ := Real.arctan_mem_Ioo ((V - 1 / 2) / qifOmega I₀)
  rw [qifPhase_def, phiTheta_def]
  constructor
  · exact mul_pos hc (by linarith)
  · have hsum : Real.arctan ((V - 1 / 2) / qifOmega I₀) + Real.pi / 2 < Real.pi := by linarith
    calc (τₘ / qifOmega I₀) * (Real.arctan ((V - 1 / 2) / qifOmega I₀) + Real.pi / 2)
        < (τₘ / qifOmega I₀) * Real.pi := mul_lt_mul_of_pos_left hsum hc
      _ = τₘ * Real.pi / qifOmega I₀ := div_mul_eq_mul_div _ _ _

/-- `qifPhase τₘ I₀` is strictly increasing on `ℝ` for `τₘ > 0` and `I₀ > 1 / 4`. -/
theorem qifPhase_strictMono {τₘ I₀ : ℝ} (hτ : 0 < τₘ) (hI : 1 / 4 < I₀) :
    StrictMono (qifPhase τₘ I₀) := by
  intro V₁ V₂ hV
  have hω : 0 < qifOmega I₀ := qifOmega_pos hI
  have hc : 0 < τₘ / qifOmega I₀ := div_pos hτ hω
  rw [qifPhase_def, qifPhase_def]
  refine mul_lt_mul_of_pos_left ?_ hc
  have harg : (V₁ - 1 / 2) / qifOmega I₀ < (V₂ - 1 / 2) / qifOmega I₀ :=
    div_lt_div_of_pos_right (sub_lt_sub_right hV _) hω
  linarith [Real.arctan_strictMono harg]

/-- Left inverse identity `Φ⁻¹(Φ(V)) = V` for all `V ∈ ℝ`. -/
theorem qifPhase_left_inv {τₘ I₀ : ℝ} (hτ : 0 < τₘ) (hI : 1 / 4 < I₀) (V : ℝ) :
    qifPhaseInv τₘ I₀ (qifPhase τₘ I₀ V) = V := by
  have hω : qifOmega I₀ ≠ 0 := (qifOmega_pos hI).ne'
  have hτ' : τₘ ≠ 0 := hτ.ne'
  rw [qifPhaseInv_def, qifPhase_def]
  have harg :
      (qifOmega I₀ / τₘ) *
        ((τₘ / qifOmega I₀) * (Real.arctan ((V - 1 / 2) / qifOmega I₀) + Real.pi / 2)) -
        Real.pi / 2 =
      Real.arctan ((V - 1 / 2) / qifOmega I₀) := by
    field_simp
    ring
  rw [harg, Real.tan_arctan]
  field_simp
  ring

/-- Right inverse identity `Φ(Φ⁻¹(φ)) = φ` for all `φ ∈ (0, phiTheta τₘ I₀)`. -/
theorem qifPhase_right_inv {τₘ I₀ φ : ℝ} (hτ : 0 < τₘ) (hI : 1 / 4 < I₀)
    (hφ : φ ∈ Ioo 0 (phiTheta τₘ I₀)) :
    qifPhase τₘ I₀ (qifPhaseInv τₘ I₀ φ) = φ := by
  have hω : 0 < qifOmega I₀ := qifOmega_pos hI
  have hω' : qifOmega I₀ ≠ 0 := hω.ne'
  have hτ' : τₘ ≠ 0 := hτ.ne'
  rw [qifPhase_def, qifPhaseInv_def]
  have harg1 :
      (1 / 2 + qifOmega I₀ * Real.tan ((qifOmega I₀ / τₘ) * φ - Real.pi / 2) - 1 / 2) /
        qifOmega I₀ =
      Real.tan ((qifOmega I₀ / τₘ) * φ - Real.pi / 2) := by
    field_simp
    ring
  have hθ1 : -(Real.pi / 2) < (qifOmega I₀ / τₘ) * φ - Real.pi / 2 := by
    have : 0 < (qifOmega I₀ / τₘ) * φ := mul_pos (div_pos hω hτ) hφ.1
    linarith
  have hθ2 : (qifOmega I₀ / τₘ) * φ - Real.pi / 2 < Real.pi / 2 := by
    have hlt : φ < τₘ * Real.pi / qifOmega I₀ := by simpa [phiTheta_def] using hφ.2
    have hmul : (qifOmega I₀ / τₘ) * φ < Real.pi := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hτ]
      have hmul2 : φ * qifOmega I₀ < τₘ * Real.pi := (lt_div_iff₀ hω).1 hlt
      linarith
    linarith
  rw [harg1, Real.arctan_tan hθ1 hθ2]
  field_simp
  ring

/-! ### Asymptotic Boundary Limits of `Φ` -/

/-- Upper threshold limit: `lim_{V → +∞} Φ(V) = phiTheta τₘ I₀`. -/
theorem tendsto_qifPhase_atTop (τₘ : ℝ) {I₀ : ℝ} (hI : 1 / 4 < I₀) :
    Tendsto (qifPhase τₘ I₀) atTop (𝓝 (phiTheta τₘ I₀)) := by
  have hω : 0 < qifOmega I₀ := qifOmega_pos hI
  have hlin : Tendsto (fun V : ℝ ↦ (V - 1 / 2) / qifOmega I₀) atTop atTop :=
    (tendsto_id.atTop_add (tendsto_const_nhds (x := -(1 / 2 : ℝ)))).atTop_div_const hω
  have harc : Tendsto (fun V : ℝ ↦ Real.arctan ((V - 1 / 2) / qifOmega I₀))
      atTop (𝓝 (Real.pi / 2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hlin
  have hsum : Tendsto (fun V : ℝ ↦ Real.arctan ((V - 1 / 2) / qifOmega I₀) + Real.pi / 2)
      atTop (𝓝 Real.pi) := by
    simpa [add_halves] using harc.add (tendsto_const_nhds (x := Real.pi / 2))
  have hmul : Tendsto (fun V : ℝ ↦
      (τₘ / qifOmega I₀) * (Real.arctan ((V - 1 / 2) / qifOmega I₀) + Real.pi / 2))
      atTop (𝓝 ((τₘ / qifOmega I₀) * Real.pi)) :=
    hsum.const_mul (τₘ / qifOmega I₀)
  unfold qifPhase
  simpa [phiTheta_def, div_mul_eq_mul_div] using hmul

/-- Lower reset limit: `lim_{V → -∞} Φ(V) = 0`. -/
theorem tendsto_qifPhase_atBot (τₘ : ℝ) {I₀ : ℝ} (hI : 1 / 4 < I₀) :
    Tendsto (qifPhase τₘ I₀) atBot (𝓝 0) := by
  have hω : 0 < qifOmega I₀ := qifOmega_pos hI
  have hlin : Tendsto (fun V : ℝ ↦ (V - 1 / 2) / qifOmega I₀) atBot atBot :=
    (tendsto_id.atBot_add (tendsto_const_nhds (x := -(1 / 2 : ℝ)))).atBot_div_const hω
  have harc : Tendsto (fun V : ℝ ↦ Real.arctan ((V - 1 / 2) / qifOmega I₀))
      atBot (𝓝 (-(Real.pi / 2))) :=
    (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp hlin
  have hsum : Tendsto (fun V : ℝ ↦ Real.arctan ((V - 1 / 2) / qifOmega I₀) + Real.pi / 2)
      atBot (𝓝 0) := by
    simpa using harc.add (tendsto_const_nhds (x := Real.pi / 2))
  have hmul : Tendsto (fun V : ℝ ↦
      (τₘ / qifOmega I₀) * (Real.arctan ((V - 1 / 2) / qifOmega I₀) + Real.pi / 2))
      atBot (𝓝 0) := by
    simpa using hsum.const_mul (τₘ / qifOmega I₀)
  unfold qifPhase
  exact hmul

/-! ### Derivatives, Smoothness, and ODE Constant-Velocity Flow -/

/-- Closed-form derivative `Φ'(V) = τₘ / ((I₀ - 1 / 4) + (V - 1 / 2) ^ 2)`. -/
noncomputable def qifPhaseDeriv (τₘ I₀ V : ℝ) : ℝ :=
  τₘ / ((I₀ - 1 / 4) + (V - 1 / 2) ^ 2)

theorem qifPhaseDeriv_def (τₘ I₀ V : ℝ) :
    qifPhaseDeriv τₘ I₀ V = τₘ / ((I₀ - 1 / 4) + (V - 1 / 2) ^ 2) := by
  unfold qifPhaseDeriv; rfl

/-- Equivalent expression `Φ'(V) = τₘ / (V * (V - 1) + I₀)` via completing the square. -/
theorem qifPhaseDeriv_eq_div_qifRhs (τₘ I₀ V : ℝ) :
    qifPhaseDeriv τₘ I₀ V = τₘ / qifRhs I₀ V := by
  rw [qifPhaseDeriv_def, qifRhs_eq_sq_add]

/-- Strict positivity of `Φ'(V)` for `τₘ > 0` and `I₀ > 1 / 4`. -/
theorem qifPhaseDeriv_pos {τₘ I₀ : ℝ} (hτ : 0 < τₘ) (hI : 1 / 4 < I₀) (V : ℝ) :
    0 < qifPhaseDeriv τₘ I₀ V := by
  rw [qifPhaseDeriv_eq_div_qifRhs]
  exact div_pos hτ (qifRhs_pos hI V)

/-- Exact derivative of `qifPhase τₘ I₀` at any `V ∈ ℝ`. -/
theorem hasDerivAt_qifPhase (τₘ : ℝ) {I₀ : ℝ} (hI : 1 / 4 < I₀) (V : ℝ) :
    HasDerivAt (qifPhase τₘ I₀) (qifPhaseDeriv τₘ I₀ V) V := by
  have hω : 0 < qifOmega I₀ := qifOmega_pos hI
  have hω' : qifOmega I₀ ≠ 0 := hω.ne'
  have hωsq : (qifOmega I₀) ^ 2 = I₀ - 1 / 4 := qifOmega_sq hI.le
  have h1 : HasDerivAt (fun x : ℝ ↦ (x - 1 / 2) / qifOmega I₀) (1 / qifOmega I₀) V := by
    simpa using ((hasDerivAt_id V).sub_const (1 / 2 : ℝ)).div_const (qifOmega I₀)
  have h2 := (h1.arctan.add_const (Real.pi / 2)).const_mul (τₘ / qifOmega I₀)
  have hval :
      (τₘ / qifOmega I₀) * (1 / (1 + ((V - 1 / 2) / qifOmega I₀) ^ 2) * (1 / qifOmega I₀)) =
      qifPhaseDeriv τₘ I₀ V := by
    rw [qifPhaseDeriv_def]
    have hden : (I₀ - 1 / 4) + (V - 1 / 2) ^ 2 ≠ 0 :=
      (qifRhs_eq_sq_add I₀ V ▸ qifRhs_pos hI V).ne'
    have hsum_eq : (qifOmega I₀) ^ 2 + (V - 1 / 2) ^ 2 = (I₀ - 1 / 4) + (V - 1 / 2) ^ 2 := by
      rw [hωsq]
    have h1add : 1 + ((V - 1 / 2) / qifOmega I₀) ^ 2 =
        ((I₀ - 1 / 4) + (V - 1 / 2) ^ 2) / (qifOmega I₀) ^ 2 := by
      rw [div_pow, one_add_div (pow_ne_zero 2 hω'), hsum_eq]
    rw [h1add]
    field_simp [hω', hden]
  unfold qifPhase
  rwa [hval] at h2

/-- `qifPhase τₘ I₀` is `C^n` smooth on `ℝ` for every `n : ℕ∞`. -/
theorem contDiff_qifPhase {n : ℕ∞} (τₘ I₀ : ℝ) :
    ContDiff ℝ n (qifPhase τₘ I₀) := by
  unfold qifPhase
  refine contDiff_const.mul (ContDiff.add ?_ contDiff_const)
  exact ((contDiff_id.sub contDiff_const).div_const _).arctan

/-- `qifPhaseInv τₘ I₀` is `C^n` smooth on `(0, phiTheta τₘ I₀)` for every `n : ℕ∞`. -/
theorem contDiffOn_qifPhaseInv {n : ℕ∞} {τₘ I₀ : ℝ} (hτ : 0 < τₘ) (hI : 1 / 4 < I₀) :
    ContDiffOn ℝ n (qifPhaseInv τₘ I₀) (Ioo 0 (phiTheta τₘ I₀)) := by
  have hω : 0 < qifOmega I₀ := qifOmega_pos hI
  intro φ hφ
  have hcos : Real.cos ((qifOmega I₀ / τₘ) * φ - Real.pi / 2) ≠ 0 := by
    refine (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩).ne'
    · have : 0 < (qifOmega I₀ / τₘ) * φ := mul_pos (div_pos hω hτ) hφ.1
      linarith
    · have hlt : φ < τₘ * Real.pi / qifOmega I₀ := by simpa [phiTheta_def] using hφ.2
      have hmul : (qifOmega I₀ / τₘ) * φ < Real.pi := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hτ]
        have hmul2 : φ * qifOmega I₀ < τₘ * Real.pi := (lt_div_iff₀ hω).1 hlt
        linarith
      linarith
  have hlin : ContDiffAt ℝ n (fun x : ℝ ↦ (qifOmega I₀ / τₘ) * x - Real.pi / 2) φ :=
    ((contDiff_const.mul contDiff_id).sub contDiff_const).contDiffAt
  have htan0 : ContDiffAt ℝ n Real.tan ((qifOmega I₀ / τₘ) * φ - Real.pi / 2) :=
    Real.contDiffAt_tan.2 hcos
  have htan : ContDiffAt ℝ n (Real.tan ∘ fun x : ℝ ↦ (qifOmega I₀ / τₘ) * x - Real.pi / 2) φ :=
    ContDiffAt.comp φ htan0 hlin
  unfold qifPhaseInv
  exact (contDiff_const.contDiffAt.add (contDiff_const.contDiffAt.mul htan)).contDiffWithinAt

/-- Exact derivative of `qifPhaseInv τₘ I₀` at any `φ ∈ (0, phiTheta τₘ I₀)`. -/
theorem hasDerivAt_qifPhaseInv {τₘ I₀ φ : ℝ} (hτ : 0 < τₘ) (hI : 1 / 4 < I₀)
    (hφ : φ ∈ Ioo 0 (phiTheta τₘ I₀)) :
    HasDerivAt (qifPhaseInv τₘ I₀) (1 / qifPhaseDeriv τₘ I₀ (qifPhaseInv τₘ I₀ φ)) φ := by
  have hcont : ContinuousAt (qifPhaseInv τₘ I₀) φ :=
    (contDiffOn_qifPhaseInv (n := 1) hτ hI φ hφ).continuousWithinAt.continuousAt
      (isOpen_Ioo.mem_nhds hφ)
  have hderiv := hasDerivAt_qifPhase τₘ hI (qifPhaseInv τₘ I₀ φ)
  have hne : qifPhaseDeriv τₘ I₀ (qifPhaseInv τₘ I₀ φ) ≠ 0 :=
    (qifPhaseDeriv_pos hτ hI _).ne'
  have hev : ∀ᶠ x in 𝓝 φ, qifPhase τₘ I₀ (qifPhaseInv τₘ I₀ x) = x := by
    filter_upwards [isOpen_Ioo.mem_nhds hφ] with x hx
    exact qifPhase_right_inv hτ hI hx
  simpa only [one_div] using hderiv.of_local_left_inverse hcont hne hev

/-- Unit phase velocity (`d/dt Φ(V(t)) = 1`) along any subthreshold QIF trajectory
solving `τₘ * V'(t) = V(t) * (V(t) - 1) + I₀`. -/
theorem hasDerivAt_qifPhase_comp_ode {τₘ I₀ : ℝ} (hτ : 0 < τₘ) (hI : 1 / 4 < I₀)
    {V : ℝ → ℝ} {t dV : ℝ}
    (hV : HasDerivAt V dV t)
    (hode : τₘ * dV = qifRhs I₀ (V t)) :
    HasDerivAt (fun s ↦ qifPhase τₘ I₀ (V s)) 1 t := by
  have hcomp : HasDerivAt (qifPhase τₘ I₀ ∘ V)
      (qifPhaseDeriv τₘ I₀ (V t) * dV) t :=
    HasDerivAt.comp t (hasDerivAt_qifPhase τₘ hI (V t)) hV
  have hne : qifRhs I₀ (V t) ≠ 0 := (qifRhs_pos hI (V t)).ne'
  have hτ' : τₘ ≠ 0 := hτ.ne'
  have hval : qifPhaseDeriv τₘ I₀ (V t) * dV = 1 := by
    rw [qifPhaseDeriv_eq_div_qifRhs]
    have hdV : dV = qifRhs I₀ (V t) / τₘ := by
      rw [← hode]
      field_simp [hτ']
    rw [hdV]
    field_simp [hne, hτ']
  rwa [hval] at hcomp

/-- Free phase evolution on a convex interval `s`: if `V` solves `τₘ * V'(t) = qifRhs I₀ (V t)`
on `s` and `t₀ ∈ s`, then `Φ(V(t)) = Φ(V(t₀)) + (t - t₀)` for all `t ∈ s`. -/
theorem qifPhase_comp_ode_eq {τₘ I₀ : ℝ} (hτ : 0 < τₘ) (hI : 1 / 4 < I₀)
    {s : Set ℝ} (hs : Convex ℝ s) {V : ℝ → ℝ} {dV : ℝ → ℝ}
    (hV : ∀ t ∈ s, HasDerivAt V (dV t) t)
    (hode : ∀ t ∈ s, τₘ * dV t = qifRhs I₀ (V t))
    {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    qifPhase τₘ I₀ (V t) = qifPhase τₘ I₀ (V t₀) + (t - t₀) := by
  let g : ℝ → ℝ := fun r ↦ qifPhase τₘ I₀ (V r) - r
  have hg : ∀ r ∈ s, HasDerivWithinAt g 0 s r := by
    intro r hr
    have h1 := hasDerivAt_qifPhase_comp_ode hτ hI (hV r hr) (hode r hr)
    have h2 : HasDerivAt g (1 - 1) r := h1.sub (hasDerivAt_id r)
    rw [sub_self] at h2
    exact h2.hasDerivWithinAt
  have hnorm : ‖g t - g t₀‖ ≤ (0 : ℝ) * ‖t - t₀‖ :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (C := (0 : ℝ)) (f' := fun _ ↦ (0 : ℝ)) hg (fun _ _ ↦ by simp) hs ht₀ ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hnorm
  dsimp [g] at hnorm
  linarith

/-! ### Phase Transition Curve (PTC) -/

/-- Phase transition curve `H(φ, w) = Φ(Φ⁻¹(φ) + w)` governing instantaneous phase jumps
caused by a delta-coupled synaptic input of weight `w`. -/
noncomputable def qifPTC (τₘ I₀ φ w : ℝ) : ℝ :=
  qifPhase τₘ I₀ (qifPhaseInv τₘ I₀ φ + w)

theorem qifPTC_def (τₘ I₀ φ w : ℝ) :
    qifPTC τₘ I₀ φ w = qifPhase τₘ I₀ (qifPhaseInv τₘ I₀ φ + w) := by
  unfold qifPTC; rfl

/-- `qifPTC` maps `(0, phiTheta) × ℝ` into `(0, phiTheta)`. -/
theorem qifPTC_mem_Ioo {τₘ I₀ : ℝ} (hτ : 0 < τₘ) (hI : 1 / 4 < I₀) (φ w : ℝ) :
    qifPTC τₘ I₀ φ w ∈ Ioo 0 (phiTheta τₘ I₀) := by
  rw [qifPTC_def]
  exact qifPhase_mem_Ioo hτ hI _

/-- Zero synaptic weight leaves phase unchanged on `(0, phiTheta)`. -/
theorem qifPTC_zero_weight {τₘ I₀ φ : ℝ} (hτ : 0 < τₘ) (hI : 1 / 4 < I₀)
    (hφ : φ ∈ Ioo 0 (phiTheta τₘ I₀)) :
    qifPTC τₘ I₀ φ 0 = φ := by
  rw [qifPTC_def, add_zero]
  exact qifPhase_right_inv hτ hI hφ

/-- Additive weight composition law `H(H(φ, w₁), w₂) = H(φ, w₁ + w₂)` for all `φ, w₁, w₂`. -/
theorem qifPTC_add_weight {τₘ I₀ : ℝ} (hτ : 0 < τₘ) (hI : 1 / 4 < I₀)
    (φ w₁ w₂ : ℝ) :
    qifPTC τₘ I₀ (qifPTC τₘ I₀ φ w₁) w₂ = qifPTC τₘ I₀ φ (w₁ + w₂) := by
  rw [qifPTC_def, qifPTC_def, qifPhase_left_inv hτ hI, add_assoc, qifPTC_def]

/-- `qifPTC τₘ I₀` is jointly `C^n` smooth on `(0, phiTheta) × ℝ` for every `n : ℕ∞`. -/
theorem contDiffOn_qifPTC {n : ℕ∞} {τₘ I₀ : ℝ} (hτ : 0 < τₘ) (hI : 1 / 4 < I₀) :
    ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ qifPTC τₘ I₀ p.1 p.2) (Ioo 0 (phiTheta τₘ I₀) ×ˢ univ) := by
  have hinv : ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ qifPhaseInv τₘ I₀ p.1)
      (Ioo 0 (phiTheta τₘ I₀) ×ˢ univ) :=
    (contDiffOn_qifPhaseInv hτ hI).comp contDiff_fst.contDiffOn (fun p hp ↦ hp.1)
  have hsum : ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ qifPhaseInv τₘ I₀ p.1 + p.2)
      (Ioo 0 (phiTheta τₘ I₀) ×ˢ univ) :=
    hinv.add contDiff_snd.contDiffOn
  unfold qifPTC
  exact (contDiff_qifPhase τₘ I₀).comp_contDiffOn hsum

/-- Partial derivative `H_φ(φ, w) = Φ'(Φ⁻¹(φ) + w) / Φ'(Φ⁻¹(φ))` of the PTC with respect to `φ`. -/
noncomputable def qifPTCPhiDeriv (τₘ I₀ φ w : ℝ) : ℝ :=
  qifPhaseDeriv τₘ I₀ (qifPhaseInv τₘ I₀ φ + w) / qifPhaseDeriv τₘ I₀ (qifPhaseInv τₘ I₀ φ)

theorem qifPTCPhiDeriv_def (τₘ I₀ φ w : ℝ) :
    qifPTCPhiDeriv τₘ I₀ φ w =
      qifPhaseDeriv τₘ I₀ (qifPhaseInv τₘ I₀ φ + w) /
        qifPhaseDeriv τₘ I₀ (qifPhaseInv τₘ I₀ φ) := by
  unfold qifPTCPhiDeriv; rfl

/-- Partial derivative `H_w(φ, w) = Φ'(Φ⁻¹(φ) + w)` of the PTC with respect to weight `w`. -/
noncomputable def qifPTCWeightDeriv (τₘ I₀ φ w : ℝ) : ℝ :=
  qifPhaseDeriv τₘ I₀ (qifPhaseInv τₘ I₀ φ + w)

theorem qifPTCWeightDeriv_def (τₘ I₀ φ w : ℝ) :
    qifPTCWeightDeriv τₘ I₀ φ w = qifPhaseDeriv τₘ I₀ (qifPhaseInv τₘ I₀ φ + w) := by
  unfold qifPTCWeightDeriv; rfl

/-- Rational expression for `H_φ(Φ(V), w)` in terms of `V`, `w`, and `I₀`. -/
theorem qifPTCPhiDeriv_qifPhase {τₘ I₀ : ℝ} (hτ : 0 < τₘ) (hI : 1 / 4 < I₀) (V w : ℝ) :
    qifPTCPhiDeriv τₘ I₀ (qifPhase τₘ I₀ V) w =
      ((I₀ - 1 / 4) + (V - 1 / 2) ^ 2) / ((I₀ - 1 / 4) + (V + w - 1 / 2) ^ 2) := by
  have hτ' : τₘ ≠ 0 := hτ.ne'
  rw [qifPTCPhiDeriv_def, qifPhase_left_inv hτ hI, qifPhaseDeriv_def, qifPhaseDeriv_def]
  have hd1 : (I₀ - 1 / 4) + (V - 1 / 2) ^ 2 ≠ 0 :=
    (qifRhs_eq_sq_add I₀ V ▸ qifRhs_pos hI V).ne'
  have hd2 : (I₀ - 1 / 4) + (V + w - 1 / 2) ^ 2 ≠ 0 :=
    (qifRhs_eq_sq_add I₀ (V + w) ▸ qifRhs_pos hI (V + w)).ne'
  field_simp [hτ', hd1, hd2]

/-- Positivity of `H_φ(φ, w)` for `τₘ > 0` and `I₀ > 1 / 4`. -/
theorem qifPTCPhiDeriv_pos {τₘ I₀ : ℝ} (hτ : 0 < τₘ) (hI : 1 / 4 < I₀) (φ w : ℝ) :
    0 < qifPTCPhiDeriv τₘ I₀ φ w := by
  rw [qifPTCPhiDeriv_def]
  exact div_pos (qifPhaseDeriv_pos hτ hI _) (qifPhaseDeriv_pos hτ hI _)

/-- Exact partial derivative of `φ ↦ qifPTC τₘ I₀ x w` for `φ ∈ (0, phiTheta τₘ I₀)`. -/
theorem hasDerivAt_qifPTC_phi {τₘ I₀ φ : ℝ} (hτ : 0 < τₘ) (hI : 1 / 4 < I₀)
    (hφ : φ ∈ Ioo 0 (phiTheta τₘ I₀)) (w : ℝ) :
    HasDerivAt (fun x ↦ qifPTC τₘ I₀ x w) (qifPTCPhiDeriv τₘ I₀ φ w) φ := by
  have h1 : HasDerivAt (fun x ↦ qifPhaseInv τₘ I₀ x + w)
      (1 / qifPhaseDeriv τₘ I₀ (qifPhaseInv τₘ I₀ φ)) φ :=
    (hasDerivAt_qifPhaseInv hτ hI hφ).add_const w
  have h2 : HasDerivAt (qifPhase τₘ I₀ ∘ fun x ↦ qifPhaseInv τₘ I₀ x + w)
      (qifPhaseDeriv τₘ I₀ (qifPhaseInv τₘ I₀ φ + w) *
        (1 / qifPhaseDeriv τₘ I₀ (qifPhaseInv τₘ I₀ φ))) φ :=
    HasDerivAt.comp φ (hasDerivAt_qifPhase τₘ hI (qifPhaseInv τₘ I₀ φ + w)) h1
  unfold qifPTC
  rw [qifPTCPhiDeriv_def]
  have hmul :
      qifPhaseDeriv τₘ I₀ (qifPhaseInv τₘ I₀ φ + w) *
        (1 / qifPhaseDeriv τₘ I₀ (qifPhaseInv τₘ I₀ φ)) =
      qifPhaseDeriv τₘ I₀ (qifPhaseInv τₘ I₀ φ + w) /
        qifPhaseDeriv τₘ I₀ (qifPhaseInv τₘ I₀ φ) := by ring
  rw [hmul] at h2
  exact h2

/-- Exact partial derivative of `w ↦ qifPTC τₘ I₀ φ w` for any `φ, w ∈ ℝ`. -/
theorem hasDerivAt_qifPTC_weight (τₘ : ℝ) {I₀ : ℝ} (hI : 1 / 4 < I₀) (φ w : ℝ) :
    HasDerivAt (fun u ↦ qifPTC τₘ I₀ φ u) (qifPTCWeightDeriv τₘ I₀ φ w) w := by
  have h1 : HasDerivAt (fun u ↦ qifPhaseInv τₘ I₀ φ + u) 1 w :=
    (hasDerivAt_id w).const_add (qifPhaseInv τₘ I₀ φ)
  have h2 : HasDerivAt (qifPhase τₘ I₀ ∘ fun u ↦ qifPhaseInv τₘ I₀ φ + u)
      (qifPhaseDeriv τₘ I₀ (qifPhaseInv τₘ I₀ φ + w) * 1) w :=
    HasDerivAt.comp w (hasDerivAt_qifPhase τₘ hI (qifPhaseInv τₘ I₀ φ + w)) h1
  unfold qifPTC
  rw [mul_one] at h2
  rw [qifPTCWeightDeriv_def]
  exact h2

end Papers.arxiv_2511_06614
