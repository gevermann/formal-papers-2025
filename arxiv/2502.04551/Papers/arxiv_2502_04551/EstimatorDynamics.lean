module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avneet Kaur, Ruikun Zhou, Jun Liu, Kirsten
   Morris, "Stability of Jordan Recurrent Neural Network Estimator", arXiv:2502.04551,
   https://arxiv.org/abs/2502.04551. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.StateRollout
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Discrete-Time State-Space Systems, Jordan RNN Estimators, and Error Dynamics

This module formalizes the discrete-time nonlinear state-space model, the bias-free Jordan
recurrent neural network (JRN) state estimator, and the exact nonlinear error recurrence from
Sections 2 and 3 of Kaur, Zhou, Liu, and Morris (`arXiv:2502.04551`):

1. **Noisy and noiseless discrete-time state-space systems**: `noisyStateTraj`, `noisyMeasTraj`,
   `noiselessStateTraj`, and `noiselessMeasTraj` on canonical Euclidean spaces
   `EuclideanSpace ℝ (Fin n)` and `EuclideanSpace ℝ (Fin m)` via `Dynamics.stateRollout`.
2. **Bias-free Jordan recurrent neural network (JRN) estimator**: componentwise activation
   `componentwiseAct` (with `id` and `Real.tanh` specializations), one-step hidden/output updates
   `jrnHiddenStep` and `jrnStateStep`, rolled-out trajectories `jrnHiddenTraj` and
   `jrnEstimateTraj`, and comparison with Elman recurrent neural network updates `ernHiddenStep`.
3. **Exact estimation error dynamics and cascade rollout**: error transition map `jrnErrorMap`,
   error rollout `jrnErrorTraj`, the algebraic identity `jrn_estimation_error_eq_jrnErrorTraj`
   showing $e^{(t+1)} = g(e^{(t)}, x^{(t)})$, and the coupled state-error trajectory `cascadeTraj`
   with its Markov time-shift identity `cascadeTraj_add`.

## Main declarations

- `noisyStateTraj`, `noisyMeasTraj`, `noiselessStateTraj`, `noiselessMeasTraj`,
  `noiselessStateTraj_eq_noisyStateTraj`, `noiselessStateTraj_eq_iterate`.
- `componentwiseAct`, `jrnHiddenStep`, `jrnStateStep`, `jrnHiddenTraj`, `jrnEstimateTraj`,
  `ernHiddenStep`, `ernStateStep`.
- `jrnErrorMap`, `jrnErrorTraj`, `jrn_estimation_error_step`,
  `jrn_estimation_error_eq_jrnErrorTraj`.
- `cascadeTraj`, `cascadeTraj_add`.

## Source correspondence

In `root.tex` (`arXiv:2502.04551`):
- `\label{sec:prelim}`, `\label{eqn:noisy_disc_state_space_sys}` (Eq. (1)): `noisyStateTraj`,
  `noisyMeasTraj`, `noisyStateTraj_zero`, `noisyStateTraj_succ`, `noisyMeasTraj_succ`.
- `\label{eqn:proposed_jrn}` (Eq. (2)): `componentwiseAct`, `jrnHiddenStep`, `jrnStateStep`,
  `jrnHiddenTraj`, `jrnEstimateTraj`, `ernHiddenStep`, `ernStateStep`.
- `\label{sec:stability}`, `\label{eqn:disc_state_space_sys}` (Eq. (3)): `noiselessStateTraj`,
  `noiselessMeasTraj`, `noiselessStateTraj_eq_noisyStateTraj`, `noiselessStateTraj_eq_iterate`.
- `\label{eqn:error_dynamics}` (Eqs. (4)–(5)): `jrnErrorMap`, `jrnErrorTraj`,
  `jrn_estimation_error_step`, `jrn_estimation_error_eq_jrnErrorTraj`.
- `\label{thm:stable}` (cascade state $s^{(t)} = (x^{(t)}, e^{(t)})$): `cascadeTraj`,
  `cascadeTraj_add`.
-/

@[expose] public section

open Dynamics Matrix

namespace Papers.arxiv_2502_04551

/-! ### 1. Noisy and noiseless discrete-time state-space systems -/

section StateSpaceSystems

variable {n m : ℕ}

/-- State trajectory $x^{(t)}$ of the discrete-time noisy nonlinear system
$x^{(t+1)} = f(x^{(t)}) + w^{(t+1)}$ starting from $x^{(0)} = x^0 + \bar{x}^0$, built on
`Dynamics.stateRollout`. -/
def noisyStateTraj (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ x₀Noise : EuclideanSpace ℝ (Fin n))
    (w : ℕ → EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin n) :=
  stateRollout (fun _ x u ↦ f x + u) (x₀ + x₀Noise) (fun t ↦ w (t + 1))

/-- Definitional characterization of `noisyStateTraj`. -/
theorem noisyStateTraj_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ x₀Noise : EuclideanSpace ℝ (Fin n)) (w : ℕ → EuclideanSpace ℝ (Fin n)) :
    noisyStateTraj f x₀ x₀Noise w =
      stateRollout (fun _ x u ↦ f x + u) (x₀ + x₀Noise) (fun t ↦ w (t + 1)) := rfl

/-- Initial condition $x^{(0)} = x^0 + \bar{x}^0$ of `noisyStateTraj`. -/
@[simp, grind =]
lemma noisyStateTraj_zero (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ x₀Noise : EuclideanSpace ℝ (Fin n)) (w : ℕ → EuclideanSpace ℝ (Fin n)) :
    noisyStateTraj f x₀ x₀Noise w 0 = x₀ + x₀Noise := rfl

/-- One-step state recurrence $x^{(t+1)} = f(x^{(t)}) + w^{(t+1)}$ of `noisyStateTraj`. -/
@[simp, grind =]
lemma noisyStateTraj_succ (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ x₀Noise : EuclideanSpace ℝ (Fin n)) (w : ℕ → EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    noisyStateTraj f x₀ x₀Noise w (t + 1) =
      f (noisyStateTraj f x₀ x₀Noise w t) + w (t + 1) := rfl

/-- Measurement sequence $y^{(t)} = h(x^{(t)}) + v^{(t)}$ associated with `noisyStateTraj`. -/
def noisyMeasTraj (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x₀ x₀Noise : EuclideanSpace ℝ (Fin n))
    (w : ℕ → EuclideanSpace ℝ (Fin n))
    (v : ℕ → EuclideanSpace ℝ (Fin m)) (t : ℕ) : EuclideanSpace ℝ (Fin m) :=
  h (noisyStateTraj f x₀ x₀Noise w t) + v t

/-- Definitional characterization of `noisyMeasTraj`. -/
theorem noisyMeasTraj_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x₀ x₀Noise : EuclideanSpace ℝ (Fin n)) (w : ℕ → EuclideanSpace ℝ (Fin n))
    (v : ℕ → EuclideanSpace ℝ (Fin m)) :
    noisyMeasTraj f h x₀ x₀Noise w v =
      fun t ↦ h (noisyStateTraj f x₀ x₀Noise w t) + v t := rfl

/-- Measurement equation $y^{(t+1)} = h(x^{(t+1)}) + v^{(t+1)}$ at step $t + 1$. -/
@[simp, grind =]
lemma noisyMeasTraj_succ (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x₀ x₀Noise : EuclideanSpace ℝ (Fin n)) (w : ℕ → EuclideanSpace ℝ (Fin n))
    (v : ℕ → EuclideanSpace ℝ (Fin m)) (t : ℕ) :
    noisyMeasTraj f h x₀ x₀Noise w v (t + 1) =
      h (noisyStateTraj f x₀ x₀Noise w (t + 1)) + v (t + 1) := rfl

/-- Noiseless discrete-time state trajectory $x^{(t)}(\xi)$ starting from $x^{(0)} = \xi$
under $x^{(t+1)} = f(x^{(t)})$. -/
def noiselessStateTraj (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ξ : EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin n) :=
  stateRollout (fun _ x _ ↦ f x) ξ (fun _ ↦ ())

/-- Definitional characterization of `noiselessStateTraj`. -/
theorem noiselessStateTraj_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ξ : EuclideanSpace ℝ (Fin n)) :
    noiselessStateTraj f ξ = stateRollout (fun _ x _ ↦ f x) ξ (fun _ ↦ ()) := rfl

/-- Initial condition $x^{(0)}(\xi) = \xi$ of `noiselessStateTraj`. -/
@[simp, grind =]
lemma noiselessStateTraj_zero (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ξ : EuclideanSpace ℝ (Fin n)) :
    noiselessStateTraj f ξ 0 = ξ := rfl

/-- One-step transition $x^{(t+1)}(\xi) = f(x^{(t)}(\xi))$ of `noiselessStateTraj`. -/
@[simp, grind =]
lemma noiselessStateTraj_succ (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ξ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    noiselessStateTraj f ξ (t + 1) = f (noiselessStateTraj f ξ t) := rfl

/-- Noiseless measurement sequence $y^{(t)} = h(x^{(t)}(\xi))$. -/
def noiselessMeasTraj (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ξ : EuclideanSpace ℝ (Fin n)) (t : ℕ) : EuclideanSpace ℝ (Fin m) :=
  h (noiselessStateTraj f ξ t)

/-- Definitional characterization of `noiselessMeasTraj`. -/
theorem noiselessMeasTraj_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ξ : EuclideanSpace ℝ (Fin n)) :
    noiselessMeasTraj f h ξ = fun t ↦ h (noiselessStateTraj f ξ t) := rfl

/-- Evaluation of `noiselessMeasTraj` at step `t`. -/
@[simp, grind =]
lemma noiselessMeasTraj_apply (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ξ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    noiselessMeasTraj f h ξ t = h (noiselessStateTraj f ξ t) := rfl

/-- Setting $w = 0$, $v = 0$, and $\bar{x}^0 = 0$ in `noisyStateTraj` recovers
`noiselessStateTraj`. -/
theorem noiselessStateTraj_eq_noisyStateTraj
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ξ : EuclideanSpace ℝ (Fin n)) :
    noiselessStateTraj f ξ = noisyStateTraj f ξ 0 0 := by
  funext t
  induction t with
  | zero => simp
  | succ t ih => simp [ih]

/-- Setting $w = 0$, $v = 0$, and $\bar{x}^0 = 0$ in `noisyMeasTraj` recovers
`noiselessMeasTraj`. -/
theorem noiselessMeasTraj_eq_noisyMeasTraj
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ξ : EuclideanSpace ℝ (Fin n)) :
    noiselessMeasTraj f h ξ = noisyMeasTraj f h ξ 0 0 0 := by
  funext t
  simp [noiselessStateTraj_eq_noisyStateTraj, noisyMeasTraj]

/-- `noiselessStateTraj f ξ t` equals the `t`-fold function iterate `f^[t] ξ`. -/
theorem noiselessStateTraj_eq_iterate
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ξ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    noiselessStateTraj f ξ t = f^[t] ξ := by
  induction t with
  | zero => rfl
  | succ t ih => rw [noiselessStateTraj_succ, ih, Function.iterate_succ_apply']

/-- Semigroup time-shift identity for `noiselessStateTraj`:
$x^{(s + t)}(\xi) = x^{(t)}(x^{(s)}(\xi))$. -/
theorem noiselessStateTraj_add
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ξ : EuclideanSpace ℝ (Fin n)) (s t : ℕ) :
    noiselessStateTraj f ξ (s + t) = noiselessStateTraj f (noiselessStateTraj f ξ s) t := by
  simpa [noiselessStateTraj] using
    stateRollout_add (fun _ x _ ↦ f x) ξ (fun _ ↦ ()) s t

end StateSpaceSystems

/-! ### 2. Bias-free Jordan recurrent neural network (JRN) state estimator -/

section JordanRNN

variable {n m p : ℕ}

/-- Coordinatewise activation function on `EuclideanSpace ℝ (Fin p)` induced by a scalar
activation `σ : ℝ → ℝ`. -/
def componentwiseAct (σ : ℝ → ℝ) (z : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 fun i ↦ σ (z.ofLp i)

/-- Definitional characterization of `componentwiseAct`. -/
theorem componentwiseAct_def (σ : ℝ → ℝ) :
    componentwiseAct (p := p) σ = fun z ↦ WithLp.toLp 2 fun i ↦ σ (z.ofLp i) := rfl

/-- Coordinatewise evaluation of `componentwiseAct`. -/
@[simp, grind =]
lemma componentwiseAct_apply (σ : ℝ → ℝ) (z : EuclideanSpace ℝ (Fin p)) (i : Fin p) :
    (componentwiseAct σ z).ofLp i = σ (z.ofLp i) := rfl

/-- Coordinatewise identity activation equals `id`. -/
@[simp]
lemma componentwiseAct_id : componentwiseAct (p := p) id = id := by
  funext z
  ext i
  rfl

/-- Coordinatewise hyperbolic tangent activation used for nonlinear JRN estimators. -/
noncomputable def tanhAct (z : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  componentwiseAct Real.tanh z

/-- Definitional characterization of `tanhAct`. -/
theorem tanhAct_def : tanhAct (p := p) = componentwiseAct Real.tanh := rfl

/-- Coordinatewise evaluation of `tanhAct`. -/
@[simp, grind =]
lemma tanhAct_apply (z : EuclideanSpace ℝ (Fin p)) (i : Fin p) :
    (tanhAct z).ofLp i = Real.tanh (z.ofLp i) := rfl

/-- One-step hidden layer update $a^{(t+1)} = \sigma(W_{ay} y^{(t+1)} + W_{ax} \hat{x}^{(t)})$
of a bias-free Jordan recurrent neural network (JRN) state estimator. -/
def jrnHiddenStep (W_ay : Matrix (Fin p) (Fin m) ℝ) (W_ax : Matrix (Fin p) (Fin n) ℝ)
    (σ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (xHat : EuclideanSpace ℝ (Fin n)) (yNext : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin p) :=
  σ (WithLp.toLp 2 (W_ay *ᵥ yNext.ofLp + W_ax *ᵥ xHat.ofLp))

/-- Definitional characterization of `jrnHiddenStep`. -/
theorem jrnHiddenStep_def (W_ay : Matrix (Fin p) (Fin m) ℝ) (W_ax : Matrix (Fin p) (Fin n) ℝ)
    (σ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) :
    jrnHiddenStep W_ay W_ax σ =
      fun xHat yNext ↦ σ (WithLp.toLp 2 (W_ay *ᵥ yNext.ofLp + W_ax *ᵥ xHat.ofLp)) := rfl

/-- One-step state estimate update
$\hat{x}^{(t+1)} = W_{xa} \sigma(W_{ay} y^{(t+1)} + W_{ax} \hat{x}^{(t)})$ of a bias-free JRN
state estimator. -/
def jrnStateStep (W_ay : Matrix (Fin p) (Fin m) ℝ) (W_ax : Matrix (Fin p) (Fin n) ℝ)
    (W_xa : Matrix (Fin n) (Fin p) ℝ)
    (σ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (xHat : EuclideanSpace ℝ (Fin n)) (yNext : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (W_xa *ᵥ (jrnHiddenStep W_ay W_ax σ xHat yNext).ofLp)

/-- Definitional characterization of `jrnStateStep`. -/
theorem jrnStateStep_def (W_ay : Matrix (Fin p) (Fin m) ℝ) (W_ax : Matrix (Fin p) (Fin n) ℝ)
    (W_xa : Matrix (Fin n) (Fin p) ℝ)
    (σ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) :
    jrnStateStep W_ay W_ax W_xa σ =
      fun xHat yNext ↦ WithLp.toLp 2 (W_xa *ᵥ (jrnHiddenStep W_ay W_ax σ xHat yNext).ofLp) := rfl

/-- Rolled-out JRN state estimate trajectory $\hat{x}^{(t)}$ starting from
$\hat{x}^{(0)} = \hat{x}_0$ driven by measurements $y : \mathbb{N} \to \mathbb{R}^m$. -/
def jrnEstimateTraj (W_ay : Matrix (Fin p) (Fin m) ℝ) (W_ax : Matrix (Fin p) (Fin n) ℝ)
    (W_xa : Matrix (Fin n) (Fin p) ℝ)
    (σ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (xHat₀ : EuclideanSpace ℝ (Fin n))
    (y : ℕ → EuclideanSpace ℝ (Fin m)) : ℕ → EuclideanSpace ℝ (Fin n) :=
  stateRollout (fun _ xHat u ↦ jrnStateStep W_ay W_ax W_xa σ xHat u) xHat₀ (fun t ↦ y (t + 1))

/-- Definitional characterization of `jrnEstimateTraj`. -/
theorem jrnEstimateTraj_def (W_ay : Matrix (Fin p) (Fin m) ℝ) (W_ax : Matrix (Fin p) (Fin n) ℝ)
    (W_xa : Matrix (Fin n) (Fin p) ℝ)
    (σ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (xHat₀ : EuclideanSpace ℝ (Fin n)) (y : ℕ → EuclideanSpace ℝ (Fin m)) :
    jrnEstimateTraj W_ay W_ax W_xa σ xHat₀ y =
      stateRollout (fun _ xHat u ↦ jrnStateStep W_ay W_ax W_xa σ xHat u)
        xHat₀ (fun t ↦ y (t + 1)) := rfl

/-- Initial state estimate $\hat{x}^{(0)} = \hat{x}_0$ of `jrnEstimateTraj`. -/
@[simp, grind =]
lemma jrnEstimateTraj_zero (W_ay : Matrix (Fin p) (Fin m) ℝ) (W_ax : Matrix (Fin p) (Fin n) ℝ)
    (W_xa : Matrix (Fin n) (Fin p) ℝ)
    (σ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (xHat₀ : EuclideanSpace ℝ (Fin n)) (y : ℕ → EuclideanSpace ℝ (Fin m)) :
    jrnEstimateTraj W_ay W_ax W_xa σ xHat₀ y 0 = xHat₀ := rfl

/-- One-step recurrence $\hat{x}^{(t+1)} = W_{xa} a^{(t+1)}$ of `jrnEstimateTraj`. -/
@[simp, grind =]
lemma jrnEstimateTraj_succ (W_ay : Matrix (Fin p) (Fin m) ℝ) (W_ax : Matrix (Fin p) (Fin n) ℝ)
    (W_xa : Matrix (Fin n) (Fin p) ℝ)
    (σ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (xHat₀ : EuclideanSpace ℝ (Fin n)) (y : ℕ → EuclideanSpace ℝ (Fin m)) (t : ℕ) :
    jrnEstimateTraj W_ay W_ax W_xa σ xHat₀ y (t + 1) =
      jrnStateStep W_ay W_ax W_xa σ (jrnEstimateTraj W_ay W_ax W_xa σ xHat₀ y t) (y (t + 1)) :=
  rfl

/-- Hidden-layer vector $a^{(t+1)} = \sigma(W_{ay} y^{(t+1)} + W_{ax} \hat{x}^{(t)})$ at step
$t + 1$ along `jrnEstimateTraj`. -/
def jrnHiddenTraj (W_ay : Matrix (Fin p) (Fin m) ℝ) (W_ax : Matrix (Fin p) (Fin n) ℝ)
    (W_xa : Matrix (Fin n) (Fin p) ℝ)
    (σ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (xHat₀ : EuclideanSpace ℝ (Fin n))
    (y : ℕ → EuclideanSpace ℝ (Fin m)) (t : ℕ) : EuclideanSpace ℝ (Fin p) :=
  jrnHiddenStep W_ay W_ax σ (jrnEstimateTraj W_ay W_ax W_xa σ xHat₀ y t) (y (t + 1))

/-- Definitional characterization of `jrnHiddenTraj`. -/
theorem jrnHiddenTraj_def (W_ay : Matrix (Fin p) (Fin m) ℝ) (W_ax : Matrix (Fin p) (Fin n) ℝ)
    (W_xa : Matrix (Fin n) (Fin p) ℝ)
    (σ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (xHat₀ : EuclideanSpace ℝ (Fin n)) (y : ℕ → EuclideanSpace ℝ (Fin m)) :
    jrnHiddenTraj W_ay W_ax W_xa σ xHat₀ y =
      fun t ↦ jrnHiddenStep W_ay W_ax σ
        (jrnEstimateTraj W_ay W_ax W_xa σ xHat₀ y t) (y (t + 1)) := rfl

/-- Readout identity $\hat{x}^{(t+1)} = W_{xa} a^{(t+1)}$ relating `jrnEstimateTraj` and
`jrnHiddenTraj`. -/
theorem jrnEstimateTraj_succ_eq_mulVec_jrnHiddenTraj
    (W_ay : Matrix (Fin p) (Fin m) ℝ) (W_ax : Matrix (Fin p) (Fin n) ℝ)
    (W_xa : Matrix (Fin n) (Fin p) ℝ)
    (σ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (xHat₀ : EuclideanSpace ℝ (Fin n)) (y : ℕ → EuclideanSpace ℝ (Fin m)) (t : ℕ) :
    jrnEstimateTraj W_ay W_ax W_xa σ xHat₀ y (t + 1) =
      WithLp.toLp 2 (W_xa *ᵥ (jrnHiddenTraj W_ay W_ax W_xa σ xHat₀ y t).ofLp) := rfl

/-- One-step hidden update $a^{(t+1)} = \sigma(W_{ay} y^{(t+1)} + W_{aa} a^{(t)})$ of an Elman
recurrent neural network (ERN), which feeds back $a^{(t)}$ rather than $\hat{x}^{(t)}$. -/
def ernHiddenStep (W_ay : Matrix (Fin p) (Fin m) ℝ) (W_aa : Matrix (Fin p) (Fin p) ℝ)
    (σ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (aPrev : EuclideanSpace ℝ (Fin p)) (yNext : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin p) :=
  σ (WithLp.toLp 2 (W_ay *ᵥ yNext.ofLp + W_aa *ᵥ aPrev.ofLp))

/-- One-step state readout $\hat{x}^{(t+1)} = W_{xa} a^{(t+1)}$ of an Elman RNN. -/
def ernStateStep (W_ay : Matrix (Fin p) (Fin m) ℝ) (W_aa : Matrix (Fin p) (Fin p) ℝ)
    (W_xa : Matrix (Fin n) (Fin p) ℝ)
    (σ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (aPrev : EuclideanSpace ℝ (Fin p)) (yNext : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (W_xa *ᵥ (ernHiddenStep W_ay W_aa σ aPrev yNext).ofLp)

/-- When $W_{aa} = W_{ax} W_{xa}$ and the previous output satisfies
$\hat{x}^{(t)} = W_{xa} a^{(t)}$, a single ERN step coincides with a single JRN step. -/
theorem ernStateStep_eq_jrnStateStep_of_factor
    (W_ay : Matrix (Fin p) (Fin m) ℝ) (W_ax : Matrix (Fin p) (Fin n) ℝ)
    (W_xa : Matrix (Fin n) (Fin p) ℝ)
    (σ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (aPrev : EuclideanSpace ℝ (Fin p)) (yNext : EuclideanSpace ℝ (Fin m)) :
    ernStateStep W_ay (W_ax * W_xa) W_xa σ aPrev yNext =
      jrnStateStep W_ay W_ax W_xa σ (WithLp.toLp 2 (W_xa *ᵥ aPrev.ofLp)) yNext := by
  simp [ernStateStep, ernHiddenStep, jrnStateStep, jrnHiddenStep, Matrix.mulVec_mulVec]

end JordanRNN

/-! ### 3. Estimation error dynamics and cascade trajectory -/

section ErrorDynamics

variable {n m p : ℕ}

/-- Nonlinear error transition map
$g(e, x) = f(x) - W_{xa} \sigma(W_{ay} h(f(x)) + W_{ax} x - W_{ax} e)$ governing
$e^{(t+1)} = g(e^{(t)}, x^{(t)})$. -/
def jrnErrorMap (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (W_ay : Matrix (Fin p) (Fin m) ℝ) (W_ax : Matrix (Fin p) (Fin n) ℝ)
    (W_xa : Matrix (Fin n) (Fin p) ℝ)
    (σ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (e x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  f x - WithLp.toLp 2
    (W_xa *ᵥ (σ (WithLp.toLp 2 (W_ay *ᵥ (h (f x)).ofLp + W_ax *ᵥ x.ofLp - W_ax *ᵥ e.ofLp))).ofLp)

/-- Definitional characterization of `jrnErrorMap`. -/
theorem jrnErrorMap_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (W_ay : Matrix (Fin p) (Fin m) ℝ) (W_ax : Matrix (Fin p) (Fin n) ℝ)
    (W_xa : Matrix (Fin n) (Fin p) ℝ)
    (σ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) :
    jrnErrorMap f h W_ay W_ax W_xa σ = fun e x ↦
      f x - WithLp.toLp 2 (W_xa *ᵥ
        (σ (WithLp.toLp 2 (W_ay *ᵥ (h (f x)).ofLp + W_ax *ᵥ x.ofLp - W_ax *ᵥ e.ofLp))).ofLp) :=
  rfl

/-- Solution $e^{(t)}(\eta, u)$ of the error dynamics $e^{(t+1)} = g(e^{(t)}, u^{(t)})$ starting
from $e^{(0)} = \eta$ driven by an input sequence $u : \mathbb{N} \to \mathbb{R}^n$. -/
def jrnErrorTraj (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (W_ay : Matrix (Fin p) (Fin m) ℝ) (W_ax : Matrix (Fin p) (Fin n) ℝ)
    (W_xa : Matrix (Fin n) (Fin p) ℝ)
    (σ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (η : EuclideanSpace ℝ (Fin n))
    (u : ℕ → EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin n) :=
  stateRollout (fun _ e v ↦ jrnErrorMap f h W_ay W_ax W_xa σ e v) η u

/-- Definitional characterization of `jrnErrorTraj`. -/
theorem jrnErrorTraj_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (W_ay : Matrix (Fin p) (Fin m) ℝ) (W_ax : Matrix (Fin p) (Fin n) ℝ)
    (W_xa : Matrix (Fin n) (Fin p) ℝ)
    (σ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (η : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin n)) :
    jrnErrorTraj f h W_ay W_ax W_xa σ η u =
      stateRollout (fun _ e v ↦ jrnErrorMap f h W_ay W_ax W_xa σ e v) η u := rfl

/-- Initial condition $e^{(0)}(\eta, u) = \eta$ of `jrnErrorTraj`. -/
@[simp, grind =]
lemma jrnErrorTraj_zero (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (W_ay : Matrix (Fin p) (Fin m) ℝ) (W_ax : Matrix (Fin p) (Fin n) ℝ)
    (W_xa : Matrix (Fin n) (Fin p) ℝ)
    (σ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (η : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin n)) :
    jrnErrorTraj f h W_ay W_ax W_xa σ η u 0 = η := rfl

/-- One-step error transition $e^{(t+1)}(\eta, u) = g(e^{(t)}(\eta, u), u^{(t)})$ of
`jrnErrorTraj`. -/
@[simp, grind =]
lemma jrnErrorTraj_succ (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (W_ay : Matrix (Fin p) (Fin m) ℝ) (W_ax : Matrix (Fin p) (Fin n) ℝ)
    (W_xa : Matrix (Fin n) (Fin p) ℝ)
    (σ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (η : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    jrnErrorTraj f h W_ay W_ax W_xa σ η u (t + 1) =
      jrnErrorMap f h W_ay W_ax W_xa σ (jrnErrorTraj f h W_ay W_ax W_xa σ η u t) (u t) := rfl

/-- One-step algebraic derivation of the error dynamics: if $x_+ = f(x)$, $y_+ = h(x_+)$,
and $\hat{x}_+ = W_{xa} \sigma(W_{ay} y_+ + W_{ax} \hat{x})$, then
$x_+ - \hat{x}_+ = g(x - \hat{x}, x)$. -/
theorem jrn_estimation_error_step
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (W_ay : Matrix (Fin p) (Fin m) ℝ) (W_ax : Matrix (Fin p) (Fin n) ℝ)
    (W_xa : Matrix (Fin n) (Fin p) ℝ)
    (σ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (x xHat : EuclideanSpace ℝ (Fin n)) :
    f x - jrnStateStep W_ay W_ax W_xa σ xHat (h (f x)) =
      jrnErrorMap f h W_ay W_ax W_xa σ (x - xHat) x := by
  simp only [jrnStateStep, jrnHiddenStep, jrnErrorMap]
  congr 3
  ext i
  have hxHat : xHat.ofLp = x.ofLp - (x - xHat).ofLp := by
    ext j
    simp [sub_sub_cancel]
  rw [hxHat, Matrix.mulVec_sub, ← add_sub_assoc]

/-- Full trajectory derivation of the error dynamics: along any noiseless trajectory
$x^{(t)}(\xi)$ with measurements $y^{(t)} = h(x^{(t)}(\xi))$ and JRN estimates $\hat{x}^{(t)}$
starting from $\hat{x}^{(0)} = \xi - \eta$, the estimation error $x^{(t)}(\xi) - \hat{x}^{(t)}$
equals `jrnErrorTraj f h W_ay W_ax W_xa σ η (noiselessStateTraj f ξ) t` for all
$t \in \mathbb{N}$. -/
theorem jrn_estimation_error_eq_jrnErrorTraj
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (W_ay : Matrix (Fin p) (Fin m) ℝ) (W_ax : Matrix (Fin p) (Fin n) ℝ)
    (W_xa : Matrix (Fin n) (Fin p) ℝ)
    (σ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (ξ η : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    noiselessStateTraj f ξ t -
        jrnEstimateTraj W_ay W_ax W_xa σ (ξ - η) (noiselessMeasTraj f h ξ) t =
      jrnErrorTraj f h W_ay W_ax W_xa σ η (noiselessStateTraj f ξ) t := by
  induction t with
  | zero =>
    simp
  | succ t ih =>
    rw [noiselessStateTraj_succ, jrnEstimateTraj_succ, noiselessMeasTraj_apply,
      noiselessStateTraj_succ, jrn_estimation_error_step, ih, jrnErrorTraj_succ]

/-- Combined cascade state trajectory $s^{(t)}(\xi, \eta) = (x^{(t)}(\xi), e^{(t)}(\eta, x(\xi)))$
in `EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)`. -/
def cascadeTraj (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ζ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  stateRollout (fun _ s _ ↦ (f s.1, g s.2 s.1)) ζ (fun _ ↦ ())

/-- Definitional characterization of `cascadeTraj`. -/
theorem cascadeTraj_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ζ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    cascadeTraj f g ζ = stateRollout (fun _ s _ ↦ (f s.1, g s.2 s.1)) ζ (fun _ ↦ ()) := rfl

/-- Initial state $s^{(0)}(\zeta) = \zeta$ of `cascadeTraj`. -/
@[simp, grind =]
lemma cascadeTraj_zero (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ζ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    cascadeTraj f g ζ 0 = ζ := rfl

/-- One-step cascade transition $s^{(t+1)} = (f(x^{(t)}), g(e^{(t)}, x^{(t)}))$. -/
@[simp, grind =]
lemma cascadeTraj_succ (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ζ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    cascadeTraj f g ζ (t + 1) =
      (f (cascadeTraj f g ζ t).1, g (cascadeTraj f g ζ t).2 (cascadeTraj f g ζ t).1) :=
  rfl

/-- First component of `cascadeTraj f g (ξ, η) t` is `noiselessStateTraj f ξ t`. -/
@[simp]
lemma cascadeTraj_fst (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ξ η : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    (cascadeTraj f g (ξ, η) t).1 = noiselessStateTraj f ξ t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [ih]

/-- Second component of `cascadeTraj f g (ξ, η) t` is the error rollout driven by
`noiselessStateTraj f ξ`. -/
@[simp]
lemma cascadeTraj_snd (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ξ η : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    (cascadeTraj f g (ξ, η) t).2 =
      stateRollout (fun _ e v ↦ g e v) η (noiselessStateTraj f ξ) t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [ih]

/-- Markov semigroup time-shift property for `cascadeTraj`:
$s^{(k + m)}(\zeta) = s^{(m)}(s^{(k)}(\zeta))$. -/
theorem cascadeTraj_add (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ζ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (k m : ℕ) :
    cascadeTraj f g ζ (k + m) = cascadeTraj f g (cascadeTraj f g ζ k) m := by
  simpa [cascadeTraj] using
    stateRollout_add (fun _ s _ ↦ (f s.1, g s.2 s.1)) ζ (fun _ ↦ ()) k m

end ErrorDynamics

end Papers.arxiv_2502_04551
