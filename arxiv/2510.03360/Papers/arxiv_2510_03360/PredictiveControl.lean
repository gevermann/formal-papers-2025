module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zelin Zhao, Zongyi Li, Kimia Hassibi,
   Kamyar Azizzadenesheli, Junchi Yan, H. Jane Bae, Di Zhou, Anima Anandkumar, "Physics-informed
   Neural-operator Predictive Control for Drag Reduction in Turbulent Flows", arXiv:2510.03360
   (v1), https://arxiv.org/abs/2510.03360. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Papers.arxiv_2510_03360.ChannelFlow
public import Papers.arxiv_2510_03360.NeuralOperators
public import Papers.arxiv_2510_03360.PolicyGradientTheorem

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# PINO-PC Training Loop, Observer Losses, and Full-Channel Policy Gradient Instantiation

This module formalizes the wall-torus Haar measure and Fourier basis, Algorithm 1 of
Physics-informed Neural-operator Predictive Control (PINO-PC), the
combined observer objective $L_{\mathrm{data}} + L_{\mathrm{pde}}$, the frozen-observer policy
update invariant, and the end-to-end instantiation (together with a non-degenerate full-channel
joint witness) of the function-space Deterministic Policy Gradient Theorem from Z. Zhao et al.,
*Physics-informed Neural-operator Predictive Control for Drag Reduction in Turbulent Flows*,
`arXiv:2510.03360v1`, under standard Lean axioms.

## Main Declarations

* `Papers.arxiv_2510_03360.wallHaarMeasure`, `Papers.arxiv_2510_03360.wallFourierModes`, and
  `Papers.arxiv_2510_03360.paramSinPolicyOperator_zero`.
* `Papers.arxiv_2510_03360.ReplayObservation`, `Papers.arxiv_2510_03360.ObserverWeights`,
  `Papers.arxiv_2510_03360.evalObserver`, `Papers.arxiv_2510_03360.PinoPcIterate`, and
  `Papers.arxiv_2510_03360.initPinoPcIterate`.
* `Papers.arxiv_2510_03360.rolloutStep`, `Papers.arxiv_2510_03360.rolloutEpisode`,
  `Papers.arxiv_2510_03360.observerCombinedLoss`,
  `Papers.arxiv_2510_03360.episodeStepPolicyLoss_const_in_time`,
  `Papers.arxiv_2510_03360.observerUpdateStep`, `Papers.arxiv_2510_03360.policyUpdateStep`,
  `Papers.arxiv_2510_03360.epochUpdate`, and `Papers.arxiv_2510_03360.runEpisode`.
* `Papers.arxiv_2510_03360.pinoPc_policyOperator_deterministic_policy_gradient` and
  `Papers.arxiv_2510_03360.exists_pinoPc_deterministic_policy_gradient_fullChannel_witness`.

## Source Correspondence

* Specification file: `texts/3_method.tex` (`arXiv:2510.03360v1`).
* Training algorithm (`\label{algorithm}`, lines 101–119): `ReplayObservation`, `ObserverWeights`,
  `PinoPcIterate`, `initPinoPcIterate`, `rolloutStep`, `rolloutEpisode`, `observerCombinedLoss`,
  `observerUpdateStep`, `policyUpdateStep`, `epochUpdate`, `runEpisode`.
* End-to-end DPG theorem on `paramSinPolicyOperator`:
  `pinoPc_policyOperator_deterministic_policy_gradient` and
  `exists_pinoPc_deterministic_policy_gradient_fullChannel_witness`.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_03360

open MeasureTheory Filter
open scoped Topology ENNReal Gradient

/-! ### 1. Wall Torus Haar Measure, Fourier Basis, and Zero-Weight Policy Vanishing -/

/-- Normalized product Haar probability measure on the 2D wall torus `WallTorus Lx Lz`. -/
def wallHaarMeasure (Lx Lz : ℝ) [Fact (0 < Lx)] [Fact (0 < Lz)] :
    Measure (WallTorus Lx Lz) :=
  (AddCircle.haarAddCircle : Measure (AddCircle Lx)).prod
    (AddCircle.haarAddCircle : Measure (AddCircle Lz))

theorem wallHaarMeasure_def (Lx Lz : ℝ) [Fact (0 < Lx)] [Fact (0 < Lz)] :
    wallHaarMeasure Lx Lz =
      (AddCircle.haarAddCircle : Measure (AddCircle Lx)).prod
        (AddCircle.haarAddCircle : Measure (AddCircle Lz)) := by rfl

@[simp, grind =]
theorem wallHaarMeasure_apply (Lx Lz : ℝ) [Fact (0 < Lx)] [Fact (0 < Lz)]
    (s : Set (WallTorus Lx Lz)) :
    wallHaarMeasure Lx Lz s =
      ((AddCircle.haarAddCircle : Measure (AddCircle Lx)).prod
        (AddCircle.haarAddCircle : Measure (AddCircle Lz))) s := by rfl

instance isProbabilityMeasure_wallHaarMeasure (Lx Lz : ℝ) [Fact (0 < Lx)] [Fact (0 < Lz)] :
    IsProbabilityMeasure (wallHaarMeasure Lx Lz) := by
  rw [wallHaarMeasure_def]
  infer_instance

/-- The total measure of `WallTorus Lx Lz` under `wallHaarMeasure` is nonzero. -/
theorem wallHaarMeasure_univ_ne_zero (Lx Lz : ℝ) [Fact (0 < Lx)] [Fact (0 < Lz)] :
    wallHaarMeasure Lx Lz Set.univ ≠ 0 := by
  simp [IsProbabilityMeasure.measure_univ]

/-- Canonical 4-mode real Fourier basis on `WallTorus Lx Lz` using `wallFourierCos` and
`wallFourierSin` at wavevectors `(0, 0)`, `(1, 0)`, and `(0, 1)`. -/
def wallFourierModes (Lx Lz : ℝ) : Fin 4 → C(WallTorus Lx Lz, ℝ) :=
  ![wallFourierCos Lx Lz 0 0, wallFourierCos Lx Lz 1 0,
    wallFourierSin Lx Lz 1 0, wallFourierCos Lx Lz 0 1]

theorem wallFourierModes_def :
    wallFourierModes = fun Lx Lz ↦
      ![wallFourierCos Lx Lz 0 0, wallFourierCos Lx Lz 1 0,
        wallFourierSin Lx Lz 1 0, wallFourierCos Lx Lz 0 1] := by rfl

@[simp, grind =]
theorem wallFourierModes_apply (Lx Lz : ℝ) (i : Fin 4) :
    wallFourierModes Lx Lz i =
      ![wallFourierCos Lx Lz 0 0, wallFourierCos Lx Lz 1 0,
        wallFourierSin Lx Lz 1 0, wallFourierCos Lx Lz 0 1] i := by rfl

/-- At zero trainable policy weights `θ = 0`, `paramSinPolicyOperator` vanishes identically for
every boundary pressure field `pw`. -/
theorem paramSinPolicyOperator_zero {Γ : Type*} [TopologicalSpace Γ] [MeasurableSpace Γ]
    {M d : ℕ} (μΓ : Measure Γ) (modes : Fin M → C(Γ, ℝ)) (enc : FourierLayer M 1 d)
    (Re : ℝ) (pw : C(Γ, ℝ)) :
    paramSinPolicyOperator μΓ modes enc Re 0 pw = 0 := by
  let θ₀ : EuclideanSpace ℝ (PolicyWeightIndex M d) := 0
  have hdec : ∀ hid : C(Γ, Fin d → ℝ), fnoLayer μΓ modes id continuous_id
      (policyDecoderLayer θ₀).localWeight (policyDecoderLayer θ₀).spectralWeight
      (policyDecoderLayer θ₀).bias hid = 0 := by
    intro hid; ext x i
    rw [fnoLayer_apply, fnoPreActivation_apply]; simp [θ₀, Matrix.mulVec, dotProduct]
  change paramSinPolicyOperator μΓ modes enc Re θ₀ pw = 0
  ext s
  rw [paramSinPolicyOperator_apply, policyOperator_apply, zeroMeanSub_apply,
    projScalarChannel_apply, hdec]
  simp [wallMean_apply]

/-! ### 2. PINO-PC Training Loop (Algorithm 1), Replay Memory, and Loss Invariants -/

/-- Replay-buffer transition tuple `(p_w, u, -dP/dx_1)` collected during simulation rollout
(Algorithm 1, Line 4 & Line 9). -/
@[ext]
structure ReplayObservation (Lx δ Lz : ℝ) where
  /-- Boundary wall pressure $p_w$ on `WallTorus Lx Lz`. -/
  wallPressure : C(WallTorus Lx Lz, ℝ)
  /-- Full-domain interior velocity field $\boldsymbol{u}$ on `ChannelDomain Lx δ Lz`. -/
  velocity : C(ChannelDomain Lx δ Lz, Vec3)
  /-- Mean driving pressure drop $-\mathrm{d}P/\mathrm{d}x_1$. -/
  meanPressureDrop : ℝ

/-- Trainable parameters of the 3D FNO observer model $M_O$. -/
@[ext]
structure ObserverWeights (M2 M3 d0 d1 np : ℕ) where
  /-- 2D boundary FNO encoder layer mapping scalar wall actuation to `d0` channels. -/
  enc2D : FourierLayer M2 1 d0
  /-- Hidden multiplicative-filter layers conditioning on the Reynolds number. -/
  steps : List (MfnStep d0)
  /-- Output MFN linear projection $W^{(L)} \in \mathbb{R}^{d_1 \times d_0}$. -/
  mfnWeight : Matrix (Fin d1) (Fin d0) ℝ
  /-- Output MFN bias $b^{(L)} \in \mathbb{R}^{d_1}$. -/
  mfnBias : Fin d1 → ℝ
  /-- Three 3D FNO decoder heads predicting $(u, v, w)$ from the inflated feature field. -/
  heads3D : Fin 3 → FourierLayer M3 (d1 + np) 1

instance (M2 M3 d0 d1 np : ℕ) : Zero (ObserverWeights M2 M3 d0 d1 np) where
  zero :=
    { enc2D := ⟨0, 0, 0⟩, steps := [], mfnWeight := 0, mfnBias := 0,
      heads3D := fun _ ↦ ⟨0, 0, 0⟩ }

/-- Evaluation of the observer $M_O$ at bundled parameter struct `w : ObserverWeights`. -/
def evalObserver {Lx δ Lz : ℝ} {M2 M3 d0 d1 np : ℕ}
    (μΓ : Measure (WallTorus Lx Lz)) (modes2D : Fin M2 → C(WallTorus Lx Lz, ℝ))
    (μΩ : Measure (ChannelDomain Lx δ Lz)) (modes3D : Fin M3 → C(ChannelDomain Lx δ Lz, ℝ))
    (σ_enc : ℝ → ℝ) (hσ_enc : Continuous σ_enc) (σ_dec : ℝ → ℝ) (hσ_dec : Continuous σ_dec)
    (w : ObserverWeights M2 M3 d0 d1 np) (Re : ℝ) (φ : C(WallTorus Lx Lz, ℝ)) :
    C(ChannelDomain Lx δ Lz, Vec3) :=
  observerOperator μΓ modes2D μΩ modes3D σ_enc hσ_enc w.enc2D w.steps w.mfnWeight w.mfnBias
    σ_dec hσ_dec w.heads3D Re φ

theorem evalObserver_def {Lx δ Lz : ℝ} {M2 M3 d0 d1 np : ℕ} :
    evalObserver (Lx := Lx) (δ := δ) (Lz := Lz) (M2 := M2) (M3 := M3) (d0 := d0) (d1 := d1)
      (np := np) = fun μΓ modes2D μΩ modes3D σ_enc hσ_enc σ_dec hσ_dec w Re φ ↦
        observerOperator μΓ modes2D μΩ modes3D σ_enc hσ_enc w.enc2D w.steps w.mfnWeight
          w.mfnBias σ_dec hσ_dec w.heads3D Re φ := by rfl

@[simp, grind =]
theorem evalObserver_apply {Lx δ Lz : ℝ} {M2 M3 d0 d1 np : ℕ}
    (μΓ : Measure (WallTorus Lx Lz)) (modes2D : Fin M2 → C(WallTorus Lx Lz, ℝ))
    (μΩ : Measure (ChannelDomain Lx δ Lz)) (modes3D : Fin M3 → C(ChannelDomain Lx δ Lz, ℝ))
    (σ_enc : ℝ → ℝ) (hσ_enc : Continuous σ_enc) (σ_dec : ℝ → ℝ) (hσ_dec : Continuous σ_dec)
    (w : ObserverWeights M2 M3 d0 d1 np) (Re : ℝ) (φ : C(WallTorus Lx Lz, ℝ)) :
    evalObserver μΓ modes2D μΩ modes3D σ_enc hσ_enc σ_dec hσ_dec w Re φ =
      observerOperator μΓ modes2D μΩ modes3D σ_enc hσ_enc w.enc2D w.steps w.mfnWeight
        w.mfnBias σ_dec hσ_dec w.heads3D Re φ := by rfl

/-- Mutable training iterate of Algorithm 1 holding policy weights, observer weights, and the
replay memory buffer. -/
@[ext]
structure PinoPcIterate (Lx δ Lz : ℝ) (M d M2 M3 d0 d1 np : ℕ) where
  /-- Policy parameters $\theta \in \mathbb{R}^{|\mathrm{PolicyWeightIndex}|}$. -/
  policyWeights : EuclideanSpace ℝ (PolicyWeightIndex M d)
  /-- Observer parameters $w$. -/
  observerWeights : ObserverWeights M2 M3 d0 d1 np
  /-- Replay memory buffer of `(p_w, u, -dP/dx_1)` tuples. -/
  replayBuffer : List (ReplayObservation Lx δ Lz)

/-- Initialization step (Algorithm 1, Line 1): zero policy weights, zero observer weights, and
empty replay memory. -/
def initPinoPcIterate (Lx δ Lz : ℝ) (M d M2 M3 d0 d1 np : ℕ) :
    PinoPcIterate Lx δ Lz M d M2 M3 d0 d1 np where
  policyWeights := 0
  observerWeights := 0
  replayBuffer := []

theorem initPinoPcIterate_def (Lx δ Lz : ℝ) (M d M2 M3 d0 d1 np : ℕ) :
    initPinoPcIterate Lx δ Lz M d M2 M3 d0 d1 np = ⟨0, 0, []⟩ := by rfl

@[simp, grind =]
theorem initPinoPcIterate_apply (Lx δ Lz : ℝ) (M d M2 M3 d0 d1 np : ℕ) :
    initPinoPcIterate Lx δ Lz M d M2 M3 d0 d1 np = ⟨0, 0, []⟩ := by rfl

/-- Single rollout timestep (Algorithm 1, Lines 4–6): records `(p_w, u, -dP/dx_1)` into the
replay buffer, computes the zero-mean control $\phi = M_p(p_w)$, and advances the solver. -/
def rolloutStep {Lx δ Lz : ℝ} {M d M2 M3 d0 d1 np : ℕ} {S : Type*}
    (μΓ : Measure (WallTorus Lx Lz)) (modes : Fin M → C(WallTorus Lx Lz, ℝ))
    (enc : FourierLayer M 1 d) (Re : ℝ) (obs : S → ReplayObservation Lx δ Lz)
    (envStep : S → C(WallTorus Lx Lz, ℝ) → S)
    (st : PinoPcIterate Lx δ Lz M d M2 M3 d0 d1 np) (s : S) :
    PinoPcIterate Lx δ Lz M d M2 M3 d0 d1 np × S × C(WallTorus Lx Lz, ℝ) :=
  let entry := obs s
  let φ := paramSinPolicyOperator μΓ modes enc Re st.policyWeights entry.wallPressure
  ({ st with replayBuffer := st.replayBuffer ++ [entry] }, envStep s φ, φ)

theorem rolloutStep_def {Lx δ Lz : ℝ} {M d M2 M3 d0 d1 np : ℕ} {S : Type*} :
    rolloutStep (Lx := Lx) (δ := δ) (Lz := Lz) (M := M) (d := d) (M2 := M2) (M3 := M3)
      (d0 := d0) (d1 := d1) (np := np) (S := S) =
      fun μΓ modes enc Re obs envStep st s ↦
        let entry := obs s
        let φ := paramSinPolicyOperator μΓ modes enc Re st.policyWeights entry.wallPressure
        ({ st with replayBuffer := st.replayBuffer ++ [entry] }, envStep s φ, φ) := by rfl

@[simp, grind =]
theorem rolloutStep_apply {Lx δ Lz : ℝ} {M d M2 M3 d0 d1 np : ℕ} {S : Type*}
    (μΓ : Measure (WallTorus Lx Lz)) (modes : Fin M → C(WallTorus Lx Lz, ℝ))
    (enc : FourierLayer M 1 d) (Re : ℝ) (obs : S → ReplayObservation Lx δ Lz)
    (envStep : S → C(WallTorus Lx Lz, ℝ) → S)
    (st : PinoPcIterate Lx δ Lz M d M2 M3 d0 d1 np) (s : S) :
    rolloutStep μΓ modes enc Re obs envStep st s =
      ({ st with replayBuffer := st.replayBuffer ++ [obs s] },
        envStep s (paramSinPolicyOperator μΓ modes enc Re st.policyWeights (obs s).wallPressure),
        paramSinPolicyOperator μΓ modes enc Re st.policyWeights (obs s).wallPressure) := by rfl

/-- Multi-step episode rollout (Algorithm 1, Lines 3–7), returning the updated training iterate,
terminal solver state, and list of applied wall actuations. -/
def rolloutEpisode {Lx δ Lz : ℝ} {M d M2 M3 d0 d1 np : ℕ} {S : Type*}
    (μΓ : Measure (WallTorus Lx Lz)) (modes : Fin M → C(WallTorus Lx Lz, ℝ))
    (enc : FourierLayer M 1 d) (Re : ℝ) (obs : S → ReplayObservation Lx δ Lz)
    (envStep : S → C(WallTorus Lx Lz, ℝ) → S) :
    ℕ → PinoPcIterate Lx δ Lz M d M2 M3 d0 d1 np → S →
      PinoPcIterate Lx δ Lz M d M2 M3 d0 d1 np × S × List (C(WallTorus Lx Lz, ℝ))
  | 0, st, s => (st, s, [])
  | n + 1, st, s =>
      let r1 := rolloutStep μΓ modes enc Re obs envStep st s
      let r2 := rolloutEpisode μΓ modes enc Re obs envStep n r1.1 r1.2.1
      (r2.1, r2.2.1, r1.2.2 :: r2.2.2)

theorem rolloutEpisode_def {Lx δ Lz : ℝ} {M d M2 M3 d0 d1 np : ℕ} {S : Type*}
    (μΓ : Measure (WallTorus Lx Lz)) (modes : Fin M → C(WallTorus Lx Lz, ℝ))
    (enc : FourierLayer M 1 d) (Re : ℝ) (obs : S → ReplayObservation Lx δ Lz)
    (envStep : S → C(WallTorus Lx Lz, ℝ) → S)
    (n : ℕ) (st : PinoPcIterate Lx δ Lz M d M2 M3 d0 d1 np) (s : S) :
    rolloutEpisode μΓ modes enc Re obs envStep n st s =
      match n with
      | 0 => (st, s, [])
      | n + 1 =>
          let r1 := rolloutStep μΓ modes enc Re obs envStep st s
          let r2 := rolloutEpisode μΓ modes enc Re obs envStep n r1.1 r1.2.1
          (r2.1, r2.2.1, r1.2.2 :: r2.2.2) := by cases n <;> rfl

@[simp, grind =]
theorem rolloutEpisode_zero {Lx δ Lz : ℝ} {M d M2 M3 d0 d1 np : ℕ} {S : Type*}
    (μΓ : Measure (WallTorus Lx Lz)) (modes : Fin M → C(WallTorus Lx Lz, ℝ))
    (enc : FourierLayer M 1 d) (Re : ℝ) (obs : S → ReplayObservation Lx δ Lz)
    (envStep : S → C(WallTorus Lx Lz, ℝ) → S)
    (st : PinoPcIterate Lx δ Lz M d M2 M3 d0 d1 np) (s : S) :
    rolloutEpisode μΓ modes enc Re obs envStep 0 st s = (st, s, []) := by rfl

@[simp, grind =]
theorem rolloutEpisode_succ {Lx δ Lz : ℝ} {M d M2 M3 d0 d1 np : ℕ} {S : Type*}
    (μΓ : Measure (WallTorus Lx Lz)) (modes : Fin M → C(WallTorus Lx Lz, ℝ))
    (enc : FourierLayer M 1 d) (Re : ℝ) (obs : S → ReplayObservation Lx δ Lz)
    (envStep : S → C(WallTorus Lx Lz, ℝ) → S)
    (n : ℕ) (st : PinoPcIterate Lx δ Lz M d M2 M3 d0 d1 np) (s : S) :
    rolloutEpisode μΓ modes enc Re obs envStep (n + 1) st s =
      let r1 := rolloutStep μΓ modes enc Re obs envStep st s
      let r2 := rolloutEpisode μΓ modes enc Re obs envStep n r1.1 r1.2.1
      (r2.1, r2.2.1, r1.2.2 :: r2.2.2) := by rfl

/-- Appending `n` rollout observations increases the replay buffer length by `n`. -/
theorem rolloutEpisode_replayBuffer_length {Lx δ Lz : ℝ} {M d M2 M3 d0 d1 np : ℕ} {S : Type*}
    (μΓ : Measure (WallTorus Lx Lz)) (modes : Fin M → C(WallTorus Lx Lz, ℝ))
    (enc : FourierLayer M 1 d) (Re : ℝ) (obs : S → ReplayObservation Lx δ Lz)
    (envStep : S → C(WallTorus Lx Lz, ℝ) → S)
    (n : ℕ) (st : PinoPcIterate Lx δ Lz M d M2 M3 d0 d1 np) (s : S) :
    (rolloutEpisode μΓ modes enc Re obs envStep n st s).1.replayBuffer.length =
      st.replayBuffer.length + n := by
  induction n generalizing st s with
  | zero => simp
  | succ n ih =>
    simp only [rolloutEpisode_succ, ih, rolloutStep_apply, List.length_append,
      List.length_singleton]
    ring

/-- The prior replay buffer is preserved as a prefix after any episode rollout. -/
theorem rolloutEpisode_replayBuffer_prefix {Lx δ Lz : ℝ} {M d M2 M3 d0 d1 np : ℕ} {S : Type*}
    (μΓ : Measure (WallTorus Lx Lz)) (modes : Fin M → C(WallTorus Lx Lz, ℝ))
    (enc : FourierLayer M 1 d) (Re : ℝ) (obs : S → ReplayObservation Lx δ Lz)
    (envStep : S → C(WallTorus Lx Lz, ℝ) → S)
    (n : ℕ) (st : PinoPcIterate Lx δ Lz M d M2 M3 d0 d1 np) (s : S) :
    st.replayBuffer <+: (rolloutEpisode μΓ modes enc Re obs envStep n st s).1.replayBuffer := by
  induction n generalizing st s with
  | zero => simp
  | succ n ih =>
    simp only [rolloutEpisode_succ]
    have hih := ih (rolloutStep μΓ modes enc Re obs envStep st s).1
      (rolloutStep μΓ modes enc Re obs envStep st s).2.1
    rw [rolloutStep_apply] at hih
    exact List.IsPrefix.trans (List.prefix_append st.replayBuffer [obs s]) hih

/-- Policy weights remain unchanged throughout the data-collection rollout. -/
theorem rolloutEpisode_policyWeights_eq {Lx δ Lz : ℝ} {M d M2 M3 d0 d1 np : ℕ} {S : Type*}
    (μΓ : Measure (WallTorus Lx Lz)) (modes : Fin M → C(WallTorus Lx Lz, ℝ))
    (enc : FourierLayer M 1 d) (Re : ℝ) (obs : S → ReplayObservation Lx δ Lz)
    (envStep : S → C(WallTorus Lx Lz, ℝ) → S)
    (n : ℕ) (st : PinoPcIterate Lx δ Lz M d M2 M3 d0 d1 np) (s : S) :
    (rolloutEpisode μΓ modes enc Re obs envStep n st s).1.policyWeights = st.policyWeights := by
  induction n generalizing st s with
  | zero => rfl
  | succ n ih => simp only [rolloutEpisode_succ, ih, rolloutStep_apply]

/-- Observer weights remain unchanged throughout the data-collection rollout. -/
theorem rolloutEpisode_observerWeights_eq {Lx δ Lz : ℝ} {M d M2 M3 d0 d1 np : ℕ} {S : Type*}
    (μΓ : Measure (WallTorus Lx Lz)) (modes : Fin M → C(WallTorus Lx Lz, ℝ))
    (enc : FourierLayer M 1 d) (Re : ℝ) (obs : S → ReplayObservation Lx δ Lz)
    (envStep : S → C(WallTorus Lx Lz, ℝ) → S)
    (n : ℕ) (st : PinoPcIterate Lx δ Lz M d M2 M3 d0 d1 np) (s : S) :
    (rolloutEpisode μΓ modes enc Re obs envStep n st s).1.observerWeights =
      st.observerWeights := by
  induction n generalizing st s with
  | zero => rfl
  | succ n ih => simp only [rolloutEpisode_succ, ih, rolloutStep_apply]

/-- Every wall actuation predicted during `rolloutEpisode` satisfies zero net mass flux. -/
theorem rolloutEpisode_actuation_zeroMean {Lx δ Lz : ℝ} [Fact (0 < Lx)] [Fact (0 < Lz)]
    {M d M2 M3 d0 d1 np : ℕ} {S : Type*}
    (μΓ : Measure (WallTorus Lx Lz)) [IsFiniteMeasure μΓ] (hμ : μΓ Set.univ ≠ 0)
    (modes : Fin M → C(WallTorus Lx Lz, ℝ)) (enc : FourierLayer M 1 d) (Re : ℝ)
    (obs : S → ReplayObservation Lx δ Lz) (envStep : S → C(WallTorus Lx Lz, ℝ) → S)
    (n : ℕ) (st : PinoPcIterate Lx δ Lz M d M2 M3 d0 d1 np) (s : S) :
    ∀ φ ∈ (rolloutEpisode μΓ modes enc Re obs envStep n st s).2.2, ∫ p, φ p ∂μΓ = 0 := by
  induction n generalizing st s with
  | zero => simp
  | succ n ih =>
    intro φ hφ
    simp only [rolloutEpisode_succ, rolloutStep_apply, List.mem_cons] at hφ
    rcases hφ with rfl | hmem
    · exact integral_paramSinPolicyOperator_eq_zero hμ modes enc Re st.policyWeights _
    · exact ih _ _ φ hmem

/-- Starting from `initPinoPcIterate`, every wall actuation during the first rollout vanishes
identically (zero blowing/suction). -/
theorem initPinoPcIterate_rollout_actuation_eq_zero {Lx δ Lz : ℝ} {M d M2 M3 d0 d1 np : ℕ}
    {S : Type*} (μΓ : Measure (WallTorus Lx Lz)) (modes : Fin M → C(WallTorus Lx Lz, ℝ))
    (enc : FourierLayer M 1 d) (Re : ℝ) (obs : S → ReplayObservation Lx δ Lz)
    (envStep : S → C(WallTorus Lx Lz, ℝ) → S) (n : ℕ) (s : S) :
    ∀ φ ∈ (rolloutEpisode μΓ modes enc Re obs envStep n
      (initPinoPcIterate Lx δ Lz M d M2 M3 d0 d1 np) s).2.2, φ = 0 := by
  have hgen : ∀ (m : ℕ) (st : PinoPcIterate Lx δ Lz M d M2 M3 d0 d1 np) (s₀ : S),
      st.policyWeights = 0 →
      ∀ φ ∈ (rolloutEpisode μΓ modes enc Re obs envStep m st s₀).2.2, φ = 0 := by
    intro m
    induction m with
    | zero => intro _ _ _ φ hφ; simp at hφ
    | succ m ih =>
      intro st s₀ h0 φ hφ
      simp only [rolloutEpisode_succ, rolloutStep_apply, List.mem_cons] at hφ
      rcases hφ with rfl | hmem
      · rw [h0]; exact paramSinPolicyOperator_zero μΓ modes enc Re _
      · exact ih { st with replayBuffer := st.replayBuffer ++ [obs s₀] } _ h0 φ hmem
  exact hgen n _ s rfl

/-- Combined observer training objective $L_{\mathrm{data}} + L_{\mathrm{pde}}$ (Algorithm 1,
Line 10), summing componentwise RMS-normalized $L^2$ data losses over `Fin 3` and the integrated
Navier–Stokes PDE residual loss. -/
def observerCombinedLoss (μ : Measure Vec3) (dPdx1 Re_tau : ℝ)
    (u_gt u_pred u_rms du_dt : Vec3 → Vec3) (p : Vec3 → ℝ) : ℝ :=
  (∑ i : Fin 3, dataLoss μ (fun x ↦ u_gt x i) (fun x ↦ u_pred x i) (fun x ↦ u_rms x i)) +
    integratedPdeLoss μ dPdx1 Re_tau du_dt u_pred p

theorem observerCombinedLoss_def :
    observerCombinedLoss = fun μ dPdx1 Re_tau u_gt u_pred u_rms du_dt p ↦
      (∑ i : Fin 3, dataLoss μ (fun x ↦ u_gt x i) (fun x ↦ u_pred x i) (fun x ↦ u_rms x i)) +
        integratedPdeLoss μ dPdx1 Re_tau du_dt u_pred p := by rfl

@[simp, grind =]
theorem observerCombinedLoss_apply (μ : Measure Vec3) (dPdx1 Re_tau : ℝ)
    (u_gt u_pred u_rms du_dt : Vec3 → Vec3) (p : Vec3 → ℝ) :
    observerCombinedLoss μ dPdx1 Re_tau u_gt u_pred u_rms du_dt p =
      (∑ i : Fin 3, dataLoss μ (fun x ↦ u_gt x i) (fun x ↦ u_pred x i) (fun x ↦ u_rms x i)) +
        integratedPdeLoss μ dPdx1 Re_tau du_dt u_pred p := by rfl

/-- Nonnegativity of `observerCombinedLoss`. -/
theorem observerCombinedLoss_nonneg (μ : Measure Vec3) (dPdx1 Re_tau : ℝ)
    (u_gt u_pred u_rms du_dt : Vec3 → Vec3) (p : Vec3 → ℝ) :
    0 ≤ observerCombinedLoss μ dPdx1 Re_tau u_gt u_pred u_rms du_dt p :=
  add_nonneg (Finset.sum_nonneg fun _ _ ↦ dataLoss_nonneg _ _ _ _)
    (integratedPdeLoss_nonneg _ _ _ _ _ _)

/-- Under integrability and $\mu$-a.e. positive normalization `u_rms`, `observerCombinedLoss`
vanishes iff `u_pred =ᵐ[μ] u_gt` and the Navier–Stokes residual vanishes $\mu$-a.e. -/
theorem observerCombinedLoss_eq_zero_iff {μ : Measure Vec3} {dPdx1 Re_tau : ℝ}
    {u_gt u_pred u_rms du_dt : Vec3 → Vec3} {p : Vec3 → ℝ}
    (hdata_int : ∀ i : Fin 3, Integrable (fun x ↦ ((u_gt x i - u_pred x i) / u_rms x i) ^ 2) μ)
    (hrms : ∀ᵐ x ∂μ, ∀ i : Fin 3, 0 < u_rms x i)
    (hpde_int : Integrable (pointwisePdeLoss dPdx1 Re_tau du_dt u_pred p) μ) :
    observerCombinedLoss μ dPdx1 Re_tau u_gt u_pred u_rms du_dt p = 0 ↔
      u_pred =ᵐ[μ] u_gt ∧ ∀ᵐ x ∂μ, du_dt x = pdeResidualR dPdx1 Re_tau u_pred p x := by
  rw [observerCombinedLoss_apply,
    add_eq_zero_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ dataLoss_nonneg _ _ _ _)
      (integratedPdeLoss_nonneg _ _ _ _ _ _),
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ dataLoss_nonneg _ _ _ _]
  have h1 : (∀ i ∈ (Finset.univ : Finset (Fin 3)),
      dataLoss μ (fun x ↦ u_gt x i) (fun x ↦ u_pred x i) (fun x ↦ u_rms x i) = 0) ↔
      u_pred =ᵐ[μ] u_gt := by
    have hcomp : ∀ i : Fin 3,
        dataLoss μ (fun x ↦ u_gt x i) (fun x ↦ u_pred x i) (fun x ↦ u_rms x i) = 0 ↔
          (fun x ↦ u_pred x i) =ᵐ[μ] (fun x ↦ u_gt x i) := fun i ↦
      dataLoss_eq_zero_iff_ae_eq (hdata_int i) (by filter_upwards [hrms] with x hx using hx i)
    simp only [Finset.mem_univ, forall_true_left, hcomp]
    refine ⟨fun h ↦ ?_, fun h i ↦ ?_⟩
    · filter_upwards [ae_all_iff.2 h] with x hx; ext i; exact hx i
    · filter_upwards [h] with x hx; exact congrArg (fun v : Vec3 ↦ v i) hx
  have h2 : integratedPdeLoss μ dPdx1 Re_tau du_dt u_pred p = 0 ↔
      ∀ᵐ x ∂μ, du_dt x = pdeResidualR dPdx1 Re_tau u_pred p x := by
    rw [integratedPdeLoss_apply, integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall (pointwisePdeLoss_nonneg dPdx1 Re_tau du_dt u_pred p)) hpde_int]
    exact ⟨fun h ↦ h.mono fun _ hx ↦ pointwisePdeLoss_eq_zero_iff.mp hx,
      fun h ↦ h.mono fun _ hx ↦ pointwisePdeLoss_eq_zero_iff.mpr hx⟩
  exact and_congr h1 h2

/-- Any exact solution of `IsDrivenChannelNavierStokesOn 1 Re_tau⁻¹ dPdx1 I Ω u p` achieves
zero combined observer loss when `u_pred = u (t, ·)` and `u_gt = u (t, ·)`. -/
theorem observerCombinedLoss_eq_zero_of_navierStokes {dPdx1 Re_tau : ℝ}
    {I : Set ℝ} {Ω : Set Vec3} {u : ℝ × Vec3 → Vec3} {p : ℝ × Vec3 → ℝ}
    (μ : Measure Vec3) (hΩ : ∀ᵐ x ∂μ, x ∈ Ω)
    (hns : IsDrivenChannelNavierStokesOn 1 Re_tau⁻¹ dPdx1 I Ω u p)
    {t : ℝ} (ht : t ∈ I) (u_rms : Vec3 → Vec3) :
    observerCombinedLoss μ dPdx1 Re_tau (fun x ↦ u (t, x)) (fun x ↦ u (t, x)) u_rms
      (fun x ↦ deriv (fun s ↦ u (s, x)) t) (fun x ↦ p (t, x)) = 0 := by
  rw [observerCombinedLoss_apply,
    Finset.sum_eq_zero (fun i _ ↦ dataLoss_self μ (fun x ↦ u (t, x) i) (fun x ↦ u_rms x i)),
    zero_add, integratedPdeLoss_apply]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hΩ] with x hx
  exact isDrivenChannelNavierStokesOn_imp_pointwisePdeLoss_eq_zero hns ht hx

/-- Simplification of `episodeStepPolicyLoss` for a time-constant wall actuation `φ` over the
window `[t, t + Δt]` (`0 < Δt`). -/
theorem episodeStepPolicyLoss_const_in_time {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
    (μΩ : Measure Ω) (μΓ : Measure Γ) (lam : ℝ) {Δt : ℝ} (hΔt : 0 < Δt) (t : ℝ)
    (u_pred : ℝ → Ω → Vec3) (φ : Γ → ℝ) :
    episodeStepPolicyLoss μΩ μΓ lam Δt t u_pred (fun _ s ↦ φ s) =
      (∫ x, ‖u_pred (t + Δt) x‖ ^ 2 ∂μΩ) + lam * ∫ s, (φ s) ^ 2 ∂μΓ := by
  rw [episodeStepPolicyLoss_apply]
  simp only [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left,
    integral_const_mul]
  have hne : Δt ≠ 0 := hΔt.ne'
  field_simp [hne]

/-- Projection of a `ChannelDomain Lx δ Lz`-valued velocity field (`0 ≤ δ`) onto `Vec3` via
periodic wrapping in $(x, z)$ and wall-normal clamping onto $[0, 2\delta]$. -/
def channelVec3Field {Lx δ Lz : ℝ} (hδ : 0 ≤ δ) (u : C(ChannelDomain Lx δ Lz, Vec3))
    (x : Vec3) : Vec3 :=
  u ((x 0 : AddCircle Lx), Set.projIcc 0 (2 * δ) (by linarith) (x 1), (x 2 : AddCircle Lz))

theorem channelVec3Field_def {Lx δ Lz : ℝ} (hδ : 0 ≤ δ) :
    channelVec3Field (Lx := Lx) (Lz := Lz) hδ = fun u x ↦
      u ((x 0 : AddCircle Lx), Set.projIcc 0 (2 * δ) (by linarith) (x 1),
        (x 2 : AddCircle Lz)) := by rfl

@[simp, grind =]
theorem channelVec3Field_apply {Lx δ Lz : ℝ} (hδ : 0 ≤ δ) (u : C(ChannelDomain Lx δ Lz, Vec3))
    (x : Vec3) :
    channelVec3Field hδ u x =
      u ((x 0 : AddCircle Lx), Set.projIcc 0 (2 * δ) (by linarith) (x 1),
        (x 2 : AddCircle Lz)) := by rfl

/-- Observer model update step (Algorithm 1, Line 10): applies `obsOpt` to the combined observer
objective `L_data + L_pde` while leaving `policyWeights` and `replayBuffer` unchanged. -/
def observerUpdateStep {Lx δ Lz : ℝ} {M d M2 M3 d0 d1 np : ℕ}
    (μΓ : Measure (WallTorus Lx Lz)) (modes2D : Fin M2 → C(WallTorus Lx Lz, ℝ))
    (μΩ : Measure (ChannelDomain Lx δ Lz)) (modes3D : Fin M3 → C(ChannelDomain Lx δ Lz, ℝ))
    (σ_enc : ℝ → ℝ) (hσ_enc : Continuous σ_enc) (σ_dec : ℝ → ℝ) (hσ_dec : Continuous σ_dec)
    (μVec : Measure Vec3) (hδ : 0 ≤ δ) (Re Re_tau : ℝ) (u_rms : Vec3 → Vec3)
    (du_dt : ObserverWeights M2 M3 d0 d1 np → Vec3 → Vec3) (p_fluc : Vec3 → ℝ)
    (φ : C(WallTorus Lx Lz, ℝ)) (entry : ReplayObservation Lx δ Lz)
    (obsOpt : (ObserverWeights M2 M3 d0 d1 np → ℝ) →
      ObserverWeights M2 M3 d0 d1 np → ObserverWeights M2 M3 d0 d1 np)
    (st : PinoPcIterate Lx δ Lz M d M2 M3 d0 d1 np) :
    PinoPcIterate Lx δ Lz M d M2 M3 d0 d1 np :=
  let loss : ObserverWeights M2 M3 d0 d1 np → ℝ := fun w ↦
    observerCombinedLoss μVec (-entry.meanPressureDrop) Re_tau (channelVec3Field hδ entry.velocity)
      (channelVec3Field hδ (evalObserver μΓ modes2D μΩ modes3D σ_enc hσ_enc σ_dec hσ_dec w Re φ))
      u_rms (du_dt w) p_fluc
  { st with observerWeights := obsOpt loss st.observerWeights }

theorem observerUpdateStep_def {Lx δ Lz : ℝ} {M d M2 M3 d0 d1 np : ℕ} :
    observerUpdateStep (Lx := Lx) (δ := δ) (Lz := Lz) (M := M) (d := d) (M2 := M2) (M3 := M3)
      (d0 := d0) (d1 := d1) (np := np) =
      fun μΓ modes2D μΩ modes3D σ_enc hσ_enc σ_dec hσ_dec μVec hδ Re Re_tau u_rms du_dt p_fluc
          φ entry obsOpt st ↦
        { st with
          observerWeights := obsOpt (fun w ↦
            observerCombinedLoss μVec (-entry.meanPressureDrop) Re_tau
              (channelVec3Field hδ entry.velocity) (channelVec3Field hδ (evalObserver μΓ modes2D μΩ
                modes3D σ_enc hσ_enc σ_dec hσ_dec w Re φ)) u_rms (du_dt w) p_fluc)
            st.observerWeights } := by rfl

@[simp, grind =]
theorem observerUpdateStep_apply {Lx δ Lz : ℝ} {M d M2 M3 d0 d1 np : ℕ}
    (μΓ : Measure (WallTorus Lx Lz)) (modes2D : Fin M2 → C(WallTorus Lx Lz, ℝ))
    (μΩ : Measure (ChannelDomain Lx δ Lz)) (modes3D : Fin M3 → C(ChannelDomain Lx δ Lz, ℝ))
    (σ_enc : ℝ → ℝ) (hσ_enc : Continuous σ_enc) (σ_dec : ℝ → ℝ) (hσ_dec : Continuous σ_dec)
    (μVec : Measure Vec3) (hδ : 0 ≤ δ) (Re Re_tau : ℝ) (u_rms : Vec3 → Vec3)
    (du_dt : ObserverWeights M2 M3 d0 d1 np → Vec3 → Vec3) (p_fluc : Vec3 → ℝ)
    (φ : C(WallTorus Lx Lz, ℝ)) (entry : ReplayObservation Lx δ Lz)
    (obsOpt : (ObserverWeights M2 M3 d0 d1 np → ℝ) →
      ObserverWeights M2 M3 d0 d1 np → ObserverWeights M2 M3 d0 d1 np)
    (st : PinoPcIterate Lx δ Lz M d M2 M3 d0 d1 np) :
    observerUpdateStep μΓ modes2D μΩ modes3D σ_enc hσ_enc σ_dec hσ_dec μVec hδ Re Re_tau u_rms
      du_dt p_fluc φ entry obsOpt st =
      { st with
        observerWeights := obsOpt (fun w ↦
          observerCombinedLoss μVec (-entry.meanPressureDrop) Re_tau
            (channelVec3Field hδ entry.velocity) (channelVec3Field hδ (evalObserver μΓ modes2D μΩ
              modes3D σ_enc hσ_enc σ_dec hσ_dec w Re φ)) u_rms (du_dt w) p_fluc)
          st.observerWeights } := by rfl

/-- `observerUpdateStep` preserves the replay buffer. -/
theorem observerUpdateStep_replayBuffer_eq {Lx δ Lz : ℝ} {M d M2 M3 d0 d1 np : ℕ}
    (μΓ : Measure (WallTorus Lx Lz)) (modes2D : Fin M2 → C(WallTorus Lx Lz, ℝ))
    (μΩ : Measure (ChannelDomain Lx δ Lz)) (modes3D : Fin M3 → C(ChannelDomain Lx δ Lz, ℝ))
    (σ_enc : ℝ → ℝ) (hσ_enc : Continuous σ_enc) (σ_dec : ℝ → ℝ) (hσ_dec : Continuous σ_dec)
    (μVec : Measure Vec3) (hδ : 0 ≤ δ) (Re Re_tau : ℝ) (u_rms : Vec3 → Vec3)
    (du_dt : ObserverWeights M2 M3 d0 d1 np → Vec3 → Vec3) (p_fluc : Vec3 → ℝ)
    (φ : C(WallTorus Lx Lz, ℝ)) (entry : ReplayObservation Lx δ Lz)
    (obsOpt : (ObserverWeights M2 M3 d0 d1 np → ℝ) →
      ObserverWeights M2 M3 d0 d1 np → ObserverWeights M2 M3 d0 d1 np)
    (st : PinoPcIterate Lx δ Lz M d M2 M3 d0 d1 np) :
    (observerUpdateStep μΓ modes2D μΩ modes3D σ_enc hσ_enc σ_dec hσ_dec μVec hδ Re Re_tau u_rms
      du_dt p_fluc φ entry obsOpt st).replayBuffer = st.replayBuffer := by rfl

/-- Policy model update step (Algorithm 1, Line 11): holds the observer fixed at
`st.observerWeights` and updates `policyWeights` by gradient descent on `episodeStepPolicyLoss`.
-/
def policyUpdateStep {Lx δ Lz : ℝ} {M d M2 M3 d0 d1 np : ℕ}
    (μΓ : Measure (WallTorus Lx Lz)) (modes : Fin M → C(WallTorus Lx Lz, ℝ))
    (enc : FourierLayer M 1 d) (modes2D : Fin M2 → C(WallTorus Lx Lz, ℝ))
    (μΩ : Measure (ChannelDomain Lx δ Lz)) (modes3D : Fin M3 → C(ChannelDomain Lx δ Lz, ℝ))
    (σ_enc : ℝ → ℝ) (hσ_enc : Continuous σ_enc) (σ_dec : ℝ → ℝ) (hσ_dec : Continuous σ_dec)
    (Re lam Δt t lr : ℝ) (entry : ReplayObservation Lx δ Lz)
    (st : PinoPcIterate Lx δ Lz M d M2 M3 d0 d1 np) :
    PinoPcIterate Lx δ Lz M d M2 M3 d0 d1 np :=
  let obj : EuclideanSpace ℝ (PolicyWeightIndex M d) → ℝ := fun θ ↦
    let φ := paramSinPolicyOperator μΓ modes enc Re θ entry.wallPressure
    let u_pred := evalObserver μΓ modes2D μΩ modes3D σ_enc hσ_enc σ_dec hσ_dec
      st.observerWeights Re φ
    episodeStepPolicyLoss μΩ μΓ lam Δt t (fun _ ↦ u_pred) (fun _ ↦ φ)
  { st with policyWeights := st.policyWeights - lr • ∇ obj st.policyWeights }

theorem policyUpdateStep_def {Lx δ Lz : ℝ} {M d M2 M3 d0 d1 np : ℕ} :
    policyUpdateStep (Lx := Lx) (δ := δ) (Lz := Lz) (M := M) (d := d) (M2 := M2) (M3 := M3)
      (d0 := d0) (d1 := d1) (np := np) =
      fun μΓ modes enc modes2D μΩ modes3D σ_enc hσ_enc σ_dec hσ_dec Re lam Δt t lr entry st ↦
        let obj : EuclideanSpace ℝ (PolicyWeightIndex M d) → ℝ := fun θ ↦
          let φ := paramSinPolicyOperator μΓ modes enc Re θ entry.wallPressure
          let u_pred := evalObserver μΓ modes2D μΩ modes3D σ_enc hσ_enc σ_dec hσ_dec
            st.observerWeights Re φ
          episodeStepPolicyLoss μΩ μΓ lam Δt t (fun _ ↦ u_pred) (fun _ ↦ φ)
        { st with policyWeights := st.policyWeights - lr • ∇ obj st.policyWeights } := by rfl

@[simp, grind =]
theorem policyUpdateStep_apply {Lx δ Lz : ℝ} {M d M2 M3 d0 d1 np : ℕ}
    (μΓ : Measure (WallTorus Lx Lz)) (modes : Fin M → C(WallTorus Lx Lz, ℝ))
    (enc : FourierLayer M 1 d) (modes2D : Fin M2 → C(WallTorus Lx Lz, ℝ))
    (μΩ : Measure (ChannelDomain Lx δ Lz)) (modes3D : Fin M3 → C(ChannelDomain Lx δ Lz, ℝ))
    (σ_enc : ℝ → ℝ) (hσ_enc : Continuous σ_enc) (σ_dec : ℝ → ℝ) (hσ_dec : Continuous σ_dec)
    (Re lam Δt t lr : ℝ) (entry : ReplayObservation Lx δ Lz)
    (st : PinoPcIterate Lx δ Lz M d M2 M3 d0 d1 np) :
    policyUpdateStep μΓ modes enc modes2D μΩ modes3D σ_enc hσ_enc σ_dec hσ_dec Re lam Δt t lr
      entry st =
      { st with policyWeights := st.policyWeights - lr • (gradient (fun θ ↦
          episodeStepPolicyLoss μΩ μΓ lam Δt t
            (fun _ ↦ evalObserver μΓ modes2D μΩ modes3D σ_enc hσ_enc σ_dec hσ_dec
              st.observerWeights Re (paramSinPolicyOperator μΓ modes enc Re θ entry.wallPressure))
            (fun _ ↦ paramSinPolicyOperator μΓ modes enc Re θ entry.wallPressure))
          st.policyWeights) } := by rfl

/-- **Frozen-observer invariant (Algorithm 1, Line 11):** `policyUpdateStep` leaves
`observerWeights` strictly unchanged. -/
theorem policyUpdateStep_observerWeights_eq {Lx δ Lz : ℝ} {M d M2 M3 d0 d1 np : ℕ}
    (μΓ : Measure (WallTorus Lx Lz)) (modes : Fin M → C(WallTorus Lx Lz, ℝ))
    (enc : FourierLayer M 1 d) (modes2D : Fin M2 → C(WallTorus Lx Lz, ℝ))
    (μΩ : Measure (ChannelDomain Lx δ Lz)) (modes3D : Fin M3 → C(ChannelDomain Lx δ Lz, ℝ))
    (σ_enc : ℝ → ℝ) (hσ_enc : Continuous σ_enc) (σ_dec : ℝ → ℝ) (hσ_dec : Continuous σ_dec)
    (Re lam Δt t lr : ℝ) (entry : ReplayObservation Lx δ Lz)
    (st : PinoPcIterate Lx δ Lz M d M2 M3 d0 d1 np) :
    (policyUpdateStep μΓ modes enc modes2D μΩ modes3D σ_enc hσ_enc σ_dec hσ_dec Re lam Δt t lr
      entry st).observerWeights = st.observerWeights := by rfl

/-- Because `policyUpdateStep` freezes `observerWeights`, the evaluated observer prediction
operator is invariant across policy updates. -/
theorem policyUpdateStep_evalObserver_eq {Lx δ Lz : ℝ} {M d M2 M3 d0 d1 np : ℕ}
    (μΓ : Measure (WallTorus Lx Lz)) (modes : Fin M → C(WallTorus Lx Lz, ℝ))
    (enc : FourierLayer M 1 d) (modes2D : Fin M2 → C(WallTorus Lx Lz, ℝ))
    (μΩ : Measure (ChannelDomain Lx δ Lz)) (modes3D : Fin M3 → C(ChannelDomain Lx δ Lz, ℝ))
    (σ_enc : ℝ → ℝ) (hσ_enc : Continuous σ_enc) (σ_dec : ℝ → ℝ) (hσ_dec : Continuous σ_dec)
    (Re lam Δt t lr : ℝ) (entry : ReplayObservation Lx δ Lz)
    (st : PinoPcIterate Lx δ Lz M d M2 M3 d0 d1 np) (φ : C(WallTorus Lx Lz, ℝ)) :
    evalObserver μΓ modes2D μΩ modes3D σ_enc hσ_enc σ_dec hσ_dec
      (policyUpdateStep μΓ modes enc modes2D μΩ modes3D σ_enc hσ_enc σ_dec hσ_dec Re lam Δt t
        lr entry st).observerWeights Re φ =
      evalObserver μΓ modes2D μΩ modes3D σ_enc hσ_enc σ_dec hσ_dec st.observerWeights Re φ := by
  rfl

/-- `policyUpdateStep` preserves the replay buffer. -/
theorem policyUpdateStep_replayBuffer_eq {Lx δ Lz : ℝ} {M d M2 M3 d0 d1 np : ℕ}
    (μΓ : Measure (WallTorus Lx Lz)) (modes : Fin M → C(WallTorus Lx Lz, ℝ))
    (enc : FourierLayer M 1 d) (modes2D : Fin M2 → C(WallTorus Lx Lz, ℝ))
    (μΩ : Measure (ChannelDomain Lx δ Lz)) (modes3D : Fin M3 → C(ChannelDomain Lx δ Lz, ℝ))
    (σ_enc : ℝ → ℝ) (hσ_enc : Continuous σ_enc) (σ_dec : ℝ → ℝ) (hσ_dec : Continuous σ_dec)
    (Re lam Δt t lr : ℝ) (entry : ReplayObservation Lx δ Lz)
    (st : PinoPcIterate Lx δ Lz M d M2 M3 d0 d1 np) :
    (policyUpdateStep μΓ modes enc modes2D μΩ modes3D σ_enc hσ_enc σ_dec hσ_dec Re lam Δt t lr
      entry st).replayBuffer = st.replayBuffer := by rfl

/-- Single training epoch (Algorithm 1, Lines 9–11): samples a tuple from replay memory, updates
the observer weights on $L_{\mathrm{data}} + L_{\mathrm{pde}}$, and updates the policy weights
against the frozen observer. -/
def epochUpdate {Lx δ Lz : ℝ} {M d M2 M3 d0 d1 np : ℕ}
    (μΓ : Measure (WallTorus Lx Lz)) (modes : Fin M → C(WallTorus Lx Lz, ℝ))
    (enc : FourierLayer M 1 d) (modes2D : Fin M2 → C(WallTorus Lx Lz, ℝ))
    (μΩ : Measure (ChannelDomain Lx δ Lz)) (modes3D : Fin M3 → C(ChannelDomain Lx δ Lz, ℝ))
    (σ_enc : ℝ → ℝ) (hσ_enc : Continuous σ_enc) (σ_dec : ℝ → ℝ) (hσ_dec : Continuous σ_dec)
    (μVec : Measure Vec3) (hδ : 0 ≤ δ) (Re Re_tau lam Δt t lr : ℝ) (u_rms : Vec3 → Vec3)
    (du_dt : ObserverWeights M2 M3 d0 d1 np → Vec3 → Vec3) (p_fluc : Vec3 → ℝ)
    (sample : List (ReplayObservation Lx δ Lz) → ReplayObservation Lx δ Lz)
    (obsOpt : (ObserverWeights M2 M3 d0 d1 np → ℝ) →
      ObserverWeights M2 M3 d0 d1 np → ObserverWeights M2 M3 d0 d1 np)
    (st : PinoPcIterate Lx δ Lz M d M2 M3 d0 d1 np) :
    PinoPcIterate Lx δ Lz M d M2 M3 d0 d1 np :=
  let entry := sample st.replayBuffer
  let φ := paramSinPolicyOperator μΓ modes enc Re st.policyWeights entry.wallPressure
  let st₁ := observerUpdateStep μΓ modes2D μΩ modes3D σ_enc hσ_enc σ_dec hσ_dec μVec hδ Re
    Re_tau u_rms du_dt p_fluc φ entry obsOpt st
  policyUpdateStep μΓ modes enc modes2D μΩ modes3D σ_enc hσ_enc σ_dec hσ_dec Re lam Δt t lr
    entry st₁

theorem epochUpdate_def {Lx δ Lz : ℝ} {M d M2 M3 d0 d1 np : ℕ} :
    epochUpdate (Lx := Lx) (δ := δ) (Lz := Lz) (M := M) (d := d) (M2 := M2) (M3 := M3)
      (d0 := d0) (d1 := d1) (np := np) =
      fun μΓ modes enc modes2D μΩ modes3D σ_enc hσ_enc σ_dec hσ_dec μVec hδ Re Re_tau lam Δt t
          lr u_rms du_dt p_fluc sample obsOpt st ↦
        let entry := sample st.replayBuffer
        let φ := paramSinPolicyOperator μΓ modes enc Re st.policyWeights entry.wallPressure
        let st₁ := observerUpdateStep μΓ modes2D μΩ modes3D σ_enc hσ_enc σ_dec hσ_dec μVec hδ Re
          Re_tau u_rms du_dt p_fluc φ entry obsOpt st
        policyUpdateStep μΓ modes enc modes2D μΩ modes3D σ_enc hσ_enc σ_dec hσ_dec Re lam Δt t
          lr entry st₁ := by rfl

@[simp, grind =]
theorem epochUpdate_apply {Lx δ Lz : ℝ} {M d M2 M3 d0 d1 np : ℕ}
    (μΓ : Measure (WallTorus Lx Lz)) (modes : Fin M → C(WallTorus Lx Lz, ℝ))
    (enc : FourierLayer M 1 d) (modes2D : Fin M2 → C(WallTorus Lx Lz, ℝ))
    (μΩ : Measure (ChannelDomain Lx δ Lz)) (modes3D : Fin M3 → C(ChannelDomain Lx δ Lz, ℝ))
    (σ_enc : ℝ → ℝ) (hσ_enc : Continuous σ_enc) (σ_dec : ℝ → ℝ) (hσ_dec : Continuous σ_dec)
    (μVec : Measure Vec3) (hδ : 0 ≤ δ) (Re Re_tau lam Δt t lr : ℝ) (u_rms : Vec3 → Vec3)
    (du_dt : ObserverWeights M2 M3 d0 d1 np → Vec3 → Vec3) (p_fluc : Vec3 → ℝ)
    (sample : List (ReplayObservation Lx δ Lz) → ReplayObservation Lx δ Lz)
    (obsOpt : (ObserverWeights M2 M3 d0 d1 np → ℝ) →
      ObserverWeights M2 M3 d0 d1 np → ObserverWeights M2 M3 d0 d1 np)
    (st : PinoPcIterate Lx δ Lz M d M2 M3 d0 d1 np) :
    epochUpdate μΓ modes enc modes2D μΩ modes3D σ_enc hσ_enc σ_dec hσ_dec μVec hδ Re Re_tau lam
      Δt t lr u_rms du_dt p_fluc sample obsOpt st =
      policyUpdateStep μΓ modes enc modes2D μΩ modes3D σ_enc hσ_enc σ_dec hσ_dec Re lam Δt t lr
        (sample st.replayBuffer)
        (observerUpdateStep μΓ modes2D μΩ modes3D σ_enc hσ_enc σ_dec hσ_dec μVec hδ Re Re_tau
          u_rms du_dt p_fluc (paramSinPolicyOperator μΓ modes enc Re st.policyWeights
            (sample st.replayBuffer).wallPressure) (sample st.replayBuffer) obsOpt st) := by rfl

/-- `epochUpdate` preserves the replay buffer. -/
theorem epochUpdate_replayBuffer_eq {Lx δ Lz : ℝ} {M d M2 M3 d0 d1 np : ℕ}
    (μΓ : Measure (WallTorus Lx Lz)) (modes : Fin M → C(WallTorus Lx Lz, ℝ))
    (enc : FourierLayer M 1 d) (modes2D : Fin M2 → C(WallTorus Lx Lz, ℝ))
    (μΩ : Measure (ChannelDomain Lx δ Lz)) (modes3D : Fin M3 → C(ChannelDomain Lx δ Lz, ℝ))
    (σ_enc : ℝ → ℝ) (hσ_enc : Continuous σ_enc) (σ_dec : ℝ → ℝ) (hσ_dec : Continuous σ_dec)
    (μVec : Measure Vec3) (hδ : 0 ≤ δ) (Re Re_tau lam Δt t lr : ℝ) (u_rms : Vec3 → Vec3)
    (du_dt : ObserverWeights M2 M3 d0 d1 np → Vec3 → Vec3) (p_fluc : Vec3 → ℝ)
    (sample : List (ReplayObservation Lx δ Lz) → ReplayObservation Lx δ Lz)
    (obsOpt : (ObserverWeights M2 M3 d0 d1 np → ℝ) →
      ObserverWeights M2 M3 d0 d1 np → ObserverWeights M2 M3 d0 d1 np)
    (st : PinoPcIterate Lx δ Lz M d M2 M3 d0 d1 np) :
    (epochUpdate μΓ modes enc modes2D μΩ modes3D σ_enc hσ_enc σ_dec hσ_dec μVec hδ Re Re_tau lam
      Δt t lr u_rms du_dt p_fluc sample obsOpt st).replayBuffer = st.replayBuffer := by rfl

/-- Full PINO-PC episode (Algorithm 1, Lines 3–12): rolls out `numSteps` simulation steps and
then runs `numEpochs` observer-then-policy optimization epochs on the updated replay buffer. -/
def runEpisode {Lx δ Lz : ℝ} {M d M2 M3 d0 d1 np : ℕ} {S : Type*}
    (μΓ : Measure (WallTorus Lx Lz)) (modes : Fin M → C(WallTorus Lx Lz, ℝ))
    (enc : FourierLayer M 1 d) (modes2D : Fin M2 → C(WallTorus Lx Lz, ℝ))
    (μΩ : Measure (ChannelDomain Lx δ Lz)) (modes3D : Fin M3 → C(ChannelDomain Lx δ Lz, ℝ))
    (σ_enc : ℝ → ℝ) (hσ_enc : Continuous σ_enc) (σ_dec : ℝ → ℝ) (hσ_dec : Continuous σ_dec)
    (μVec : Measure Vec3) (hδ : 0 ≤ δ) (Re Re_tau lam Δt t lr : ℝ) (u_rms : Vec3 → Vec3)
    (du_dt : ObserverWeights M2 M3 d0 d1 np → Vec3 → Vec3) (p_fluc : Vec3 → ℝ)
    (obs : S → ReplayObservation Lx δ Lz) (envStep : S → C(WallTorus Lx Lz, ℝ) → S)
    (sample : ℕ → List (ReplayObservation Lx δ Lz) → ReplayObservation Lx δ Lz)
    (obsOpt : (ObserverWeights M2 M3 d0 d1 np → ℝ) →
      ObserverWeights M2 M3 d0 d1 np → ObserverWeights M2 M3 d0 d1 np)
    (numSteps numEpochs : ℕ) (st : PinoPcIterate Lx δ Lz M d M2 M3 d0 d1 np) (s : S) :
    PinoPcIterate Lx δ Lz M d M2 M3 d0 d1 np × S × List (C(WallTorus Lx Lz, ℝ)) :=
  let rollout := rolloutEpisode μΓ modes enc Re obs envStep numSteps st s
  let stFinal := (List.range numEpochs).foldl
    (fun cur k ↦ epochUpdate μΓ modes enc modes2D μΩ modes3D σ_enc hσ_enc σ_dec hσ_dec μVec hδ
      Re Re_tau lam Δt t lr u_rms du_dt p_fluc (sample k) obsOpt cur)
    rollout.1
  (stFinal, rollout.2.1, rollout.2.2)

theorem runEpisode_def {Lx δ Lz : ℝ} {M d M2 M3 d0 d1 np : ℕ} {S : Type*} :
    runEpisode (Lx := Lx) (δ := δ) (Lz := Lz) (M := M) (d := d) (M2 := M2) (M3 := M3)
      (d0 := d0) (d1 := d1) (np := np) (S := S) =
      fun μΓ modes enc modes2D μΩ modes3D σ_enc hσ_enc σ_dec hσ_dec μVec hδ Re Re_tau lam Δt t
          lr u_rms du_dt p_fluc obs envStep sample obsOpt numSteps numEpochs st s ↦
        let rollout := rolloutEpisode μΓ modes enc Re obs envStep numSteps st s
        let stFinal := (List.range numEpochs).foldl
          (fun cur k ↦ epochUpdate μΓ modes enc modes2D μΩ modes3D σ_enc hσ_enc σ_dec hσ_dec
            μVec hδ Re Re_tau lam Δt t lr u_rms du_dt p_fluc (sample k) obsOpt cur)
          rollout.1
        (stFinal, rollout.2.1, rollout.2.2) := by rfl

@[simp, grind =]
theorem runEpisode_apply {Lx δ Lz : ℝ} {M d M2 M3 d0 d1 np : ℕ} {S : Type*}
    (μΓ : Measure (WallTorus Lx Lz)) (modes : Fin M → C(WallTorus Lx Lz, ℝ))
    (enc : FourierLayer M 1 d) (modes2D : Fin M2 → C(WallTorus Lx Lz, ℝ))
    (μΩ : Measure (ChannelDomain Lx δ Lz)) (modes3D : Fin M3 → C(ChannelDomain Lx δ Lz, ℝ))
    (σ_enc : ℝ → ℝ) (hσ_enc : Continuous σ_enc) (σ_dec : ℝ → ℝ) (hσ_dec : Continuous σ_dec)
    (μVec : Measure Vec3) (hδ : 0 ≤ δ) (Re Re_tau lam Δt t lr : ℝ) (u_rms : Vec3 → Vec3)
    (du_dt : ObserverWeights M2 M3 d0 d1 np → Vec3 → Vec3) (p_fluc : Vec3 → ℝ)
    (obs : S → ReplayObservation Lx δ Lz) (envStep : S → C(WallTorus Lx Lz, ℝ) → S)
    (sample : ℕ → List (ReplayObservation Lx δ Lz) → ReplayObservation Lx δ Lz)
    (obsOpt : (ObserverWeights M2 M3 d0 d1 np → ℝ) →
      ObserverWeights M2 M3 d0 d1 np → ObserverWeights M2 M3 d0 d1 np)
    (numSteps numEpochs : ℕ) (st : PinoPcIterate Lx δ Lz M d M2 M3 d0 d1 np) (s : S) :
    runEpisode μΓ modes enc modes2D μΩ modes3D σ_enc hσ_enc σ_dec hσ_dec μVec hδ Re Re_tau lam
      Δt t lr u_rms du_dt p_fluc obs envStep sample obsOpt numSteps numEpochs st s =
      ((List.range numEpochs).foldl
        (fun cur k ↦ epochUpdate μΓ modes enc modes2D μΩ modes3D σ_enc hσ_enc σ_dec hσ_dec μVec
          hδ Re Re_tau lam Δt t lr u_rms du_dt p_fluc (sample k) obsOpt cur)
        (rolloutEpisode μΓ modes enc Re obs envStep numSteps st s).1,
        (rolloutEpisode μΓ modes enc Re obs envStep numSteps st s).2.1,
        (rolloutEpisode μΓ modes enc Re obs envStep numSteps st s).2.2) := by rfl

/-- Across an entire `runEpisode`, the initial replay buffer is preserved as a prefix. -/
theorem runEpisode_replayBuffer_prefix {Lx δ Lz : ℝ} {M d M2 M3 d0 d1 np : ℕ} {S : Type*}
    (μΓ : Measure (WallTorus Lx Lz)) (modes : Fin M → C(WallTorus Lx Lz, ℝ))
    (enc : FourierLayer M 1 d) (modes2D : Fin M2 → C(WallTorus Lx Lz, ℝ))
    (μΩ : Measure (ChannelDomain Lx δ Lz)) (modes3D : Fin M3 → C(ChannelDomain Lx δ Lz, ℝ))
    (σ_enc : ℝ → ℝ) (hσ_enc : Continuous σ_enc) (σ_dec : ℝ → ℝ) (hσ_dec : Continuous σ_dec)
    (μVec : Measure Vec3) (hδ : 0 ≤ δ) (Re Re_tau lam Δt t lr : ℝ) (u_rms : Vec3 → Vec3)
    (du_dt : ObserverWeights M2 M3 d0 d1 np → Vec3 → Vec3) (p_fluc : Vec3 → ℝ)
    (obs : S → ReplayObservation Lx δ Lz) (envStep : S → C(WallTorus Lx Lz, ℝ) → S)
    (sample : ℕ → List (ReplayObservation Lx δ Lz) → ReplayObservation Lx δ Lz)
    (obsOpt : (ObserverWeights M2 M3 d0 d1 np → ℝ) →
      ObserverWeights M2 M3 d0 d1 np → ObserverWeights M2 M3 d0 d1 np)
    (numSteps numEpochs : ℕ) (st : PinoPcIterate Lx δ Lz M d M2 M3 d0 d1 np) (s : S) :
    st.replayBuffer <+:
      (runEpisode μΓ modes enc modes2D μΩ modes3D σ_enc hσ_enc σ_dec hσ_dec μVec hδ Re Re_tau
        lam Δt t lr u_rms du_dt p_fluc obs envStep sample obsOpt numSteps numEpochs st
        s).1.replayBuffer := by
  rw [runEpisode_apply]
  have hfold : ∀ (ks : List ℕ) (cur : PinoPcIterate Lx δ Lz M d M2 M3 d0 d1 np),
      (ks.foldl (fun acc k ↦ epochUpdate μΓ modes enc modes2D μΩ modes3D σ_enc hσ_enc σ_dec
        hσ_dec μVec hδ Re Re_tau lam Δt t lr u_rms du_dt p_fluc (sample k) obsOpt acc)
        cur).replayBuffer = cur.replayBuffer := by
    intro ks
    induction ks with
    | nil => intro _; rfl
    | cons k ks ih => intro cur; simp only [List.foldl_cons, ih, epochUpdate_replayBuffer_eq]
  rw [hfold]
  exact rolloutEpisode_replayBuffer_prefix μΓ modes enc Re obs envStep numSteps st s

/-! ### 3. End-to-End Deterministic Policy Gradient & Full-Channel Joint Witness -/

/-- **End-to-end Deterministic Policy Gradient Theorem for the PINO-PC Policy Operator.**
Instantiates the Banach-space and Hilbert-space Deterministic Policy Gradient Theorems on the
state and action Banach space `C(WallTorus Lx Lz, ℝ)` and parameter Hilbert space
`EuclideanSpace ℝ (PolicyWeightIndex M d)` for `μ = paramSinPolicyOperator μΓ modes enc Re`,
plus the zero-net-mass-flux guarantee for every parameter vector and boundary pressure. -/
theorem pinoPc_policyOperator_deterministic_policy_gradient {Lx Lz : ℝ}
    [Fact (0 < Lx)] [Fact (0 < Lz)] {M d : ℕ}
    (μΓ : Measure (WallTorus Lx Lz)) [IsFiniteMeasure μΓ] (hμΓ : μΓ Set.univ ≠ 0)
    (modes : Fin M → C(WallTorus Lx Lz, ℝ)) (enc : FourierLayer M 1 d) (Re : ℝ)
    (ν : Measure (C(WallTorus Lx Lz, ℝ))) [IsFiniteMeasure ν]
    {p₁ : C(WallTorus Lx Lz, ℝ) → ℝ}
    {p : C(WallTorus Lx Lz, ℝ) → C(WallTorus Lx Lz, ℝ) → C(WallTorus Lx Lz, ℝ) → ℝ}
    {r : C(WallTorus Lx Lz, ℝ) → C(WallTorus Lx Lz, ℝ) → ℝ}
    {γ b L : ℝ} {θ₀ : EuclideanSpace ℝ (PolicyWeightIndex M d)}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁_nonneg : ∀ x, 0 ≤ p₁ x) (hp₁_mass : ∫ x, p₁ x ∂ν = 1)
    (hp_nonneg : ∀ x' x a, 0 ≤ p x' x a) (hp_mass : ∀ x a, ∫ x', p x' x a ∂ν = 1)
    (hp_cont : Continuous (fun q : C(WallTorus Lx Lz, ℝ) × C(WallTorus Lx Lz, ℝ) ×
      C(WallTorus Lx Lz, ℝ) ↦ p q.1 q.2.1 q.2.2))
    (hr_cont : Continuous (Function.uncurry r))
    (hr_fderiv_cont : Continuous (fun q : C(WallTorus Lx Lz, ℝ) × C(WallTorus Lx Lz, ℝ) ↦
      fderiv ℝ (r q.1) q.2))
    (hp₁_cont : Continuous p₁) (hp_diff : ∀ x' x, Differentiable ℝ (p x' x))
    (hp_fderiv_cont : Continuous (fun q : C(WallTorus Lx Lz, ℝ) × C(WallTorus Lx Lz, ℝ) ×
      C(WallTorus Lx Lz, ℝ) ↦ fderiv ℝ (p q.1 q.2.1) q.2.2))
    (hr_diff : ∀ x, Differentiable ℝ (r x))
    (hp₁_bdd : ∀ x, p₁ x < b) (hp_bdd : ∀ x' x a, p x' x a < b) (hr_bdd : ∀ x a, ‖r x a‖ < b)
    (hp_fderiv_bdd : ∀ x' x a, ‖fderiv ℝ (p x' x) a‖ < L)
    (hr_fderiv_bdd : ∀ x a, ‖fderiv ℝ (r x) a‖ < L) :
    let μ := paramSinPolicyOperator μΓ modes enc Re
    (∀ pw, DifferentiableAt ℝ (fun θ ↦ μ θ pw) θ₀) ∧
      (∀ pw a, DifferentiableAt ℝ (actionValue ν p r γ (μ θ₀) pw) a) ∧
      HasFDerivAt (fun θ ↦ performanceObjective ν p₁ p r γ (μ θ))
        (∫ pw, discountedOccupancyDensity ν p₁ p γ (μ θ₀) pw •
          ((fderiv ℝ (actionValue ν p r γ (μ θ₀) pw) (μ θ₀ pw)).comp
            (fderiv ℝ (fun θ ↦ μ θ pw) θ₀)) ∂ν) θ₀ ∧
      fderiv ℝ (fun θ ↦ performanceObjective ν p₁ p r γ (μ θ)) θ₀ =
        ∫ pw, (fderiv ℝ (actionValue ν p r γ (μ θ₀) pw) (μ θ₀ pw)).comp
          (fderiv ℝ (fun θ ↦ μ θ pw) θ₀) ∂(occupancyMeasure ν p₁ p γ (μ θ₀)) ∧
      ∇ (fun θ ↦ performanceObjective ν p₁ p r γ (μ θ)) θ₀ =
        ∫ pw, (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (PolicyWeightIndex M d))).symm
          ((fderiv ℝ (actionValue ν p r γ (μ θ₀) pw) (μ θ₀ pw)).comp
            (fderiv ℝ (fun θ ↦ μ θ pw) θ₀)) ∂(occupancyMeasure ν p₁ p γ (μ θ₀)) ∧
      (∀ θ pw, ∫ s, μ θ pw s ∂μΓ = 0) := by
  obtain ⟨M_ub, _, hM_ub⟩ :=
    exists_norm_fderiv_paramSinPolicyOperator_le_on_ball μΓ modes enc Re θ₀ 1
  have h_dpg := deterministic_policy_gradient_neural_operator ν hγ₀ hγ₁ hp₁_nonneg hp₁_mass
    hp_nonneg hp_mass hp_cont (continuous_paramSinPolicyOperator μΓ modes enc Re) hr_cont
    hr_fderiv_cont hp₁_cont hp_diff hp_fderiv_cont hr_diff
    (differentiable_paramSinPolicyOperator μΓ modes enc Re)
    (continuous_fderiv_paramSinPolicyOperator μΓ modes enc Re)
    hp₁_bdd hp_bdd hr_bdd hp_fderiv_bdd hr_fderiv_bdd zero_lt_one hM_ub
  have h_grad := gradient_performanceObjective_eq ν hγ₀ hγ₁ hp₁_nonneg hp₁_mass
    hp_nonneg hp_mass hp_cont (continuous_paramSinPolicyOperator μΓ modes enc Re) hr_cont
    hr_fderiv_cont hp₁_cont hp_diff hp_fderiv_cont hr_diff
    (differentiable_paramSinPolicyOperator μΓ modes enc Re)
    (continuous_fderiv_paramSinPolicyOperator μΓ modes enc Re)
    hp₁_bdd hp_bdd hr_bdd hp_fderiv_bdd hr_fderiv_bdd zero_lt_one hM_ub
  exact ⟨h_dpg.1, h_dpg.2.1, h_dpg.2.2.1, h_dpg.2.2.2, h_grad,
    fun θ pw ↦ integral_paramSinPolicyOperator_eq_zero hμΓ modes enc Re θ pw⟩

private lemma abs_sin_sub_sin_sub_cos_mul_le (x y : ℝ) :
    |Real.sin (x + y) - Real.sin x - Real.cos x * y| ≤ y ^ 2 := by
  let g : ℝ → ℝ := fun t ↦ Real.sin (x + t) - Real.sin x - Real.cos x * t
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (Real.cos (x + t) - Real.cos x) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.sin (x + s)) (Real.cos (x + t) * 1) t := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_sin (x + t)).comp t ((hasDerivAt_id t).const_add x)
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.cos x * s) (Real.cos x * 1) t :=
      (hasDerivAt_id t).const_mul (Real.cos x)
    convert (h1.sub (hasDerivAt_const t (Real.sin x))).sub h2 using 1
    ring
  have h_le : ‖g y - g 0‖ ≤ |y| * ‖y - 0‖ := by
    refine Convex.norm_image_sub_le_of_norm_deriv_le (fun t _ ↦ (hg_deriv t).differentiableAt)
      (fun t ht ↦ ?_) (convex_segment (0 : ℝ) y) (left_mem_segment ℝ 0 y)
      (right_mem_segment ℝ 0 y)
    rw [(hg_deriv t).deriv, Real.norm_eq_abs]
    have hcos : |Real.cos (x + t) - Real.cos x| ≤ |(x + t) - x| := by
      have hmv := Convex.norm_image_sub_le_of_norm_deriv_le
        (fun s _ ↦ (Real.hasDerivAt_cos s).differentiableAt)
        (fun s _ ↦ by
          rw [(Real.hasDerivAt_cos s).deriv, Real.norm_eq_abs, abs_neg]
          exact Real.abs_sin_le_one s)
        (convex_segment x (x + t)) (left_mem_segment ℝ x (x + t))
        (right_mem_segment ℝ x (x + t))
      simpa [Real.norm_eq_abs] using hmv
    calc |Real.cos (x + t) - Real.cos x| ≤ |(x + t) - x| := hcos
      _ = |t| := by ring_nf
      _ ≤ |y| := by
        rw [segment_eq_image] at ht
        rcases ht with ⟨θ, hθ0, hθ1, rfl⟩
        dsimp only
        rw [smul_eq_mul, mul_zero, zero_add, smul_eq_mul, abs_mul, abs_of_nonneg hθ0.1]
        exact mul_le_of_le_one_left (abs_nonneg _) hθ0.2
  simpa [g, Real.norm_eq_abs, sq] using h_le

private def evalWallCLM {Γ : Type*} [TopologicalSpace Γ] [CompactSpace Γ] (pt : Γ) :
    C(Γ, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f pt, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 (fun f ↦ by simpa using f.norm_coe_le_norm pt)

private def postSinC (Γ : Type*) [TopologicalSpace Γ] : C(Γ, ℝ) → C(Γ, ℝ) :=
  fun f ↦ ⟨fun s ↦ Real.sin (f s), Real.continuous_sin.comp f.continuous⟩

private def postCosC (Γ : Type*) [TopologicalSpace Γ] : C(Γ, ℝ) → C(Γ, ℝ) :=
  fun f ↦ ⟨fun s ↦ Real.cos (f s), Real.continuous_cos.comp f.continuous⟩

private def multCMapCLM {Γ : Type*} [TopologicalSpace Γ] [CompactSpace Γ] :
    C(Γ, ℝ) →L[ℝ] (C(Γ, ℝ) →L[ℝ] C(Γ, ℝ)) :=
  LinearMap.mkContinuous
    { toFun := fun h ↦ LinearMap.mkContinuous
        { toFun := fun d ↦ h * d
          map_add' := fun d₁ d₂ ↦ mul_add h d₁ d₂
          map_smul' := fun c d ↦ mul_smul_comm c h d }
        ‖h‖ (fun d ↦ norm_mul_le h d)
      map_add' := fun h₁ h₂ ↦ by ext d s; simp [add_mul]
      map_smul' := fun c h ↦ by ext d s; simp }
    1 (fun h ↦ by
      rw [one_mul]; exact LinearMap.mkContinuous_norm_le _ (norm_nonneg h) (norm_mul_le h))

private lemma hasFDerivAt_postSinC {Γ : Type*} [TopologicalSpace Γ] [CompactSpace Γ]
    (f : C(Γ, ℝ)) : HasFDerivAt (postSinC Γ) (multCMapCLM (postCosC Γ f)) f := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]; refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
  filter_upwards [Metric.ball_mem_nhds (0 : C(Γ, ℝ)) hc] with d hd
  rw [mem_ball_zero_iff] at hd
  have hnorm : ‖postSinC Γ (f + d) - postSinC Γ f - multCMapCLM (postCosC Γ f) d‖ ≤ ‖d‖ ^ 2 := by
    refine ((postSinC Γ (f + d) - postSinC Γ f - multCMapCLM (postCosC Γ f) d).norm_le
      (sq_nonneg ‖d‖)).mpr fun s ↦ ?_
    change |Real.sin (f s + d s) - Real.sin (f s) - Real.cos (f s) * d s| ≤ ‖d‖ ^ 2
    exact (abs_sin_sub_sin_sub_cos_mul_le (f s) (d s)).trans (sq_le_sq'
      (neg_le_of_abs_le (by simpa [Real.norm_eq_abs] using d.norm_coe_le_norm s))
      (le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs] using d.norm_coe_le_norm s)))
  calc ‖postSinC Γ (f + d) - postSinC Γ f - multCMapCLM (postCosC Γ f) d‖ ≤ ‖d‖ ^ 2 := hnorm
    _ = ‖d‖ * ‖d‖ := sq ‖d‖
    _ ≤ c * ‖d‖ := mul_le_mul_of_nonneg_right hd.le (norm_nonneg d)

private lemma smooth_postSinC {Γ : Type*} [TopologicalSpace Γ] [CompactSpace Γ] :
    Differentiable ℝ (postSinC Γ) ∧ Continuous (fderiv ℝ (postSinC Γ)) ∧
      ∀ f : C(Γ, ℝ), ‖fderiv ℝ (postSinC Γ) f‖ ≤ 1 := by
  have hfd : ∀ f : C(Γ, ℝ), fderiv ℝ (postSinC Γ) f = multCMapCLM (postCosC Γ f) :=
    fun f ↦ (hasFDerivAt_postSinC f).fderiv
  refine ⟨fun f ↦ (hasFDerivAt_postSinC f).differentiableAt, ?_, fun f ↦ ?_⟩
  · rw [show fderiv ℝ (postSinC Γ) = fun f ↦ multCMapCLM (postCosC Γ f) from funext hfd]
    exact multCMapCLM.continuous.comp
      (ContinuousMap.continuous_postcomp ⟨Real.cos, Real.continuous_cos⟩)
  · rw [hfd f]
    have h0 : ‖(multCMapCLM (Γ := Γ))‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
    have h1 := (multCMapCLM (Γ := Γ)).le_opNorm (postCosC Γ f)
    have h2 : ‖postCosC Γ f‖ ≤ 1 := ((postCosC Γ f).norm_le zero_le_one).mpr fun s ↦ by
      simpa [postCosC, Real.norm_eq_abs] using Real.abs_cos_le_one (f s)
    exact h1.trans (by simpa using mul_le_mul h0 h2 (norm_nonneg _) zero_le_one)

private lemma integrable_c_compact {D : Type*} [TopologicalSpace D] [CompactSpace D]
    [MeasurableSpace D] [OpensMeasurableSpace D] (μD : Measure D) [IsFiniteMeasure μD]
    (f : C(D, ℝ)) : Integrable f μD :=
  (integrable_const ‖f‖).mono' f.continuous.measurable.aestronglyMeasurable
    (Filter.Eventually.of_forall fun s ↦ f.norm_coe_le_norm s)

private def modalIntegralCLM {D : Type*} [TopologicalSpace D] [CompactSpace D]
    [MeasurableSpace D] [OpensMeasurableSpace D] (μD : Measure D) [IsFiniteMeasure μD]
    (ψ : C(D, ℝ)) : C(D, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ s, ψ s * f s ∂μD
      map_add' := fun f₁ f₂ ↦ by
        simp only [ContinuousMap.add_apply, mul_add]
        exact integral_add (integrable_c_compact μD (ψ * f₁)) (integrable_c_compact μD (ψ * f₂))
      map_smul' := fun c f ↦ by
        simp only [ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply]
        have h_eq : (fun s ↦ ψ s * (c * f s)) = fun s ↦ c * (ψ s * f s) := by ext s; ring
        rw [h_eq, integral_const_mul] }
    (‖ψ‖ * μD.real Set.univ) (fun f ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hle : ‖∫ s, ψ s * f s ∂μD‖ ≤ (‖ψ‖ * ‖f‖) * μD.real Set.univ :=
        norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun s ↦ by
          rw [norm_mul]; exact mul_le_mul (ψ.norm_coe_le_norm s) (f.norm_coe_le_norm s)
            (norm_nonneg _) (norm_nonneg _))
      linarith)

private def chLiftC {D : Type*} [TopologicalSpace D] [CompactSpace D] {n : ℕ} (k : Fin n) :
    C(D, ℝ) →L[ℝ] C(D, Fin n → ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨fun s j ↦ if j = k then u s else 0, continuous_pi fun j ↦ by
        by_cases hj : j = k <;> simp [hj, u.continuous, continuous_const]⟩
      map_add' := fun u₁ u₂ ↦ by ext s j; by_cases hj : j = k <;> simp [hj]
      map_smul' := fun c u ↦ by ext s j; by_cases hj : j = k <;> simp [hj] }
    1 (fun u ↦ (((⟨fun s j ↦ if j = k then u s else 0, continuous_pi fun j ↦ by
        by_cases hj : j = k <;> simp [hj, u.continuous, continuous_const]⟩ :
          C(D, Fin n → ℝ)).norm_le (mul_nonneg zero_le_one (norm_nonneg _))).mpr fun s ↦
        (pi_norm_le_iff_of_nonneg (mul_nonneg zero_le_one (norm_nonneg _))).mpr fun j ↦ by
          by_cases hj : j = k
          · simpa [hj] using u.norm_coe_le_norm s
          · simp [hj]))

private def chProjC {D : Type*} [TopologicalSpace D] [CompactSpace D] {n : ℕ} (k : Fin n) :
    C(D, Fin n → ℝ) →L[ℝ] C(D, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ ⟨fun s ↦ v s k, (continuous_apply k).comp v.continuous⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun v ↦ (((⟨fun s ↦ v s k, (continuous_apply k).comp v.continuous⟩ : C(D, ℝ)).norm_le
      (mul_nonneg zero_le_one (norm_nonneg _))).mpr fun s ↦ by
        simpa using (norm_le_pi_norm (v s) k).trans (v.norm_coe_le_norm s)))

private lemma continuous_finset_sum'' {ι X M : Type*} [TopologicalSpace X] [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] (s : Finset ι) {f : ι → X → M}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private def mfnStepSplit {d : ℕ} (Re : ℝ) (step : MfnStep d) :
    ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) × (Fin d → ℝ) :=
  (LinearMap.toContinuousLinearMap
    { toFun := fun z j ↦ step.weight.mulVec z j *
        sinusoidalReynoldsFilter step.freq step.phase Re j
      map_add' := fun z₁ z₂ ↦ by ext j; simp [Matrix.mulVec_add, add_mul]
      map_smul' := fun c z ↦ by ext j; simp [Matrix.mulVec_smul]; ring },
    fun j ↦ step.bias j * sinusoidalReynoldsFilter step.freq step.phase Re j)

private def mfnSplit {d : ℕ} (Re : ℝ) :
    List (MfnStep d) → ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) × (Fin d → ℝ)
  | [] => (ContinuousLinearMap.id ℝ (Fin d → ℝ), 0)
  | step :: rest =>
      let p1 := mfnStepSplit Re step; let p2 := mfnSplit Re rest
      (p2.1.comp p1.1, p2.1 p1.2 + p2.2)

private lemma mfnHiddenRecursion_eq_mfnSplit {d : ℕ} (Re : ℝ) (steps : List (MfnStep d))
    (z : Fin d → ℝ) :
    mfnHiddenRecursion steps Re z = (mfnSplit Re steps).1 z + (mfnSplit Re steps).2 := by
  induction steps generalizing z with
  | nil => simp [mfnSplit]
  | cons step rest ih =>
    have hstep :
        mfnStepEval step Re z = (mfnStepSplit Re step).1 z + (mfnStepSplit Re step).2 := by
      ext j; simp [mfnStepEval_apply, mfnStepSplit, add_mul]
    simp only [mfnHiddenRecursion_cons, ih, hstep, mfnSplit, ContinuousLinearMap.comp_apply,
      map_add, add_assoc]

private lemma observer_sin_id_smooth_bounded {Lx δ Lz : ℝ} [Fact (0 < Lx)] [Fact (0 < Lz)]
    {M2 M3 d0 d1 np : ℕ}
    (μΓ : Measure (WallTorus Lx Lz)) [IsFiniteMeasure μΓ]
    (modes2D : Fin M2 → C(WallTorus Lx Lz, ℝ))
    (μΩ : Measure (ChannelDomain Lx δ Lz)) [IsFiniteMeasure μΩ]
    (modes3D : Fin M3 → C(ChannelDomain Lx δ Lz, ℝ))
    (w : ObserverWeights M2 M3 d0 d1 np) (Re : ℝ) (pt : ChannelDomain Lx δ Lz) :
    let G : C(WallTorus Lx Lz, ℝ) → ℝ := fun φ ↦
      Real.sin ((evalObserver μΓ modes2D μΩ modes3D Real.sin Real.continuous_sin
        id continuous_id w Re φ pt) 0)
    Continuous G ∧ Differentiable ℝ G ∧ Continuous (fderiv ℝ G) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ φ : C(WallTorus Lx Lz, ℝ), ‖fderiv ℝ G φ‖ ≤ B := by
  let Γ := WallTorus Lx Lz
  let Ω := ChannelDomain Lx δ Lz
  let preCoordCLM (k : Fin d0) : C(Γ, ℝ) →L[ℝ] C(Γ, ℝ) :=
    w.enc2D.localWeight k 0 • ContinuousLinearMap.id ℝ C(Γ, ℝ) +
      ∑ m : Fin M2,
        (w.enc2D.spectralWeight m k 0 • modalIntegralCLM μΓ (modes2D m)).smulRight (modes2D m)
  let encCoord (k : Fin d0) (φ : C(Γ, ℝ)) : C(Γ, ℝ) :=
    postSinC Γ (preCoordCLM k φ + ContinuousMap.const Γ (w.enc2D.bias k))
  let dEncCoord (k : Fin d0) (φ : C(Γ, ℝ)) : C(Γ, ℝ) →L[ℝ] C(Γ, ℝ) :=
    (fderiv ℝ (postSinC Γ) (preCoordCLM k φ + ContinuousMap.const Γ (w.enc2D.bias k))).comp
      (preCoordCLM k)
  let hEnc (φ : C(Γ, ℝ)) : C(Γ, Fin d0 → ℝ) := ∑ k : Fin d0, chLiftC k (encCoord k φ)
  have hEnc_eq : ∀ φ, hEnc φ = fnoLayer μΓ modes2D Real.sin Real.continuous_sin
      w.enc2D.localWeight w.enc2D.spectralWeight w.enc2D.bias (liftScalarChannel φ) := by
    intro φ; ext s k
    simp only [hEnc, ContinuousMap.sum_apply, Finset.sum_apply, chLiftC,
      LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk]
    rw [Finset.sum_eq_single k (fun c _ hc ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hc)
      (fun h ↦ absurd (Finset.mem_univ k) h), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    simp only [encCoord, postSinC, ContinuousMap.coe_mk, fnoLayer_apply, fnoPreActivation_apply,
      liftScalarChannel_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one]
    congr 1
    simp only [preCoordCLM, ContinuousMap.add_apply, ContinuousMap.const_apply,
      ContinuousMap.sum_apply, ContinuousMap.smul_apply, add_apply, smul_apply,
      ContinuousLinearMap.coe_id', id_eq, sum_apply, ContinuousLinearMap.smulRight_apply,
      modalIntegralCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
      smul_eq_mul, fnoModalCoeff_apply, liftScalarChannel_apply]
    rw [show (∑ m : Fin M2,
        (w.enc2D.spectralWeight m k 0 * ∫ s, modes2D m s * φ s ∂μΓ) * modes2D m s) =
      ∑ m : Fin M2, modes2D m s * (w.enc2D.spectralWeight m k 0 * ∫ s, modes2D m s * φ s ∂μΓ)
      from Finset.sum_congr rfl fun _ _ ↦ by ring]
  have hSin := smooth_postSinC (Γ := Γ)
  have henc_coord_hfd : ∀ k φ, HasFDerivAt (encCoord k) (dEncCoord k φ) φ := fun k φ ↦
    ((hSin.1 _).hasFDerivAt).comp φ
      ((preCoordCLM k).hasFDerivAt.add_const (ContinuousMap.const Γ (w.enc2D.bias k)))
  have henc_hfd : ∀ φ, HasFDerivAt hEnc
      (∑ k : Fin d0, (chLiftC k).comp (dEncCoord k φ)) φ := fun φ ↦ by
    simpa [hEnc] using HasFDerivAt.fun_sum fun k _ ↦
      (chLiftC k).hasFDerivAt.comp φ (henc_coord_hfd k φ)
  have henc_diff : Differentiable ℝ hEnc := fun φ ↦ (henc_hfd φ).differentiableAt
  have henc_fd_cont : Continuous (fderiv ℝ hEnc) := by
    rw [show fderiv ℝ hEnc = fun φ ↦ ∑ k : Fin d0, (chLiftC k).comp (dEncCoord k φ) from
      funext fun φ ↦ (henc_hfd φ).fderiv]
    refine continuous_finset_sum'' _ fun k _ ↦ ?_
    refine (ContinuousLinearMap.compL ℝ C(Γ, ℝ) C(Γ, ℝ) C(Γ, Fin d0 → ℝ)
      (chLiftC k)).continuous.comp ?_
    exact ((ContinuousLinearMap.compL ℝ C(Γ, ℝ) C(Γ, ℝ) C(Γ, ℝ)).flip
      (preCoordCLM k)).continuous.comp
        (hSin.2.1.comp ((preCoordCLM k).continuous.add continuous_const))
  let mfnOutL : (Fin d0 → ℝ) →L[ℝ] (Fin d1 → ℝ) :=
    (LinearMap.toContinuousLinearMap w.mfnWeight.mulVecLin).comp (mfnSplit Re w.steps).1
  let mfnOutC : Fin d1 → ℝ := w.mfnWeight.mulVec (mfnSplit Re w.steps).2 + w.mfnBias
  have hmfnEval_eq : ∀ (hc : C(Γ, Fin d0 → ℝ)) (s : Γ),
      mfnEval w.steps w.mfnWeight w.mfnBias Re hc s = mfnOutL (hc s) + mfnOutC := by
    intro hc s
    simp only [mfnEval_apply, mfnHiddenRecursion_eq_mfnSplit, Matrix.mulVec_add, mfnOutL, mfnOutC,
      ContinuousLinearMap.comp_apply]
    change w.mfnWeight.mulVec _ + w.mfnWeight.mulVec _ + w.mfnBias =
      w.mfnWeight.mulVec _ + (w.mfnWeight.mulVec _ + w.mfnBias)
    rw [add_assoc]
  let mkLift (hc : C(Γ, Fin d0 → ℝ)) : C(Ω, Fin (d1 + np) → ℝ) :=
    ⟨fun q ↦ Fin.append (mfnOutL (hc (q.1, q.2.2))) (0 : Fin np → ℝ),
      (Fin.appendHomeomorph d1 np).continuous.comp
        ((mfnOutL.continuous.comp (hc.continuous.comp
          (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))).prodMk
            (continuous_const (y := (0 : Fin np → ℝ))))⟩
  let lift2D3D : C(Γ, Fin d0 → ℝ) →L[ℝ] C(Ω, Fin (d1 + np) → ℝ) :=
    LinearMap.mkContinuous
      { toFun := mkLift
        map_add' := fun hc₁ hc₂ ↦ by
          ext q j
          change Fin.append (mfnOutL ((hc₁ + hc₂) (q.1, q.2.2))) (0 : Fin np → ℝ) j =
            Fin.append (mfnOutL (hc₁ (q.1, q.2.2))) (0 : Fin np → ℝ) j +
            Fin.append (mfnOutL (hc₂ (q.1, q.2.2))) (0 : Fin np → ℝ) j
          simp only [ContinuousMap.add_apply, map_add]
          induction j using Fin.addCases <;> simp
        map_smul' := fun c hc ↦ by
          ext q j
          change Fin.append (mfnOutL ((c • hc) (q.1, q.2.2))) (0 : Fin np → ℝ) j =
            c * Fin.append (mfnOutL (hc (q.1, q.2.2))) (0 : Fin np → ℝ) j
          simp only [ContinuousMap.smul_apply, map_smul]
          induction j using Fin.addCases <;> simp }
      ‖mfnOutL‖ (fun hc ↦ ((mkLift hc).norm_le
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr fun q ↦
          (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr fun j ↦ by
            change ‖Fin.append (mfnOutL (hc (q.1, q.2.2))) (0 : Fin np → ℝ) j‖ ≤ ‖mfnOutL‖ * ‖hc‖
            induction j using Fin.addCases with
            | left a =>
              rw [Fin.append_left]
              calc ‖mfnOutL (hc (q.1, q.2.2)) a‖
                  ≤ ‖mfnOutL (hc (q.1, q.2.2))‖ := norm_le_pi_norm _ _
                _ ≤ ‖mfnOutL‖ * ‖hc (q.1, q.2.2)‖ := mfnOutL.le_opNorm _
                _ ≤ ‖mfnOutL‖ * ‖hc‖ :=
                  mul_le_mul_of_nonneg_left (hc.norm_coe_le_norm _) (norm_nonneg _)
            | right _ =>
              rw [Fin.append_right, Pi.zero_apply, norm_zero]
              exact mul_nonneg (norm_nonneg _) (norm_nonneg _))
  let hinConst : C(Ω, Fin (d1 + np) → ℝ) :=
    ⟨fun q ↦ Fin.append mfnOutC (posEmb np (q.2.1 : ℝ)),
      (Fin.appendHomeomorph d1 np).continuous.comp
        (continuous_const.prodMk ((continuous_posEmb np).comp
          (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))))⟩
  have hInf_eq : ∀ hc : C(Γ, Fin d0 → ℝ),
      inflateFeature (np := np) (mfnEval w.steps w.mfnWeight w.mfnBias Re hc) =
        lift2D3D hc + hinConst := by
    intro hc; ext q j
    simp only [inflateFeature_apply, hmfnEval_eq]
    change Fin.append (mfnOutL (hc (q.1, q.2.2)) + mfnOutC) (posEmb np (q.2.1 : ℝ)) j =
      Fin.append (mfnOutL (hc (q.1, q.2.2))) (0 : Fin np → ℝ) j +
      Fin.append mfnOutC (posEmb np (q.2.1 : ℝ)) j
    induction j using Fin.addCases <;> simp
  let headL : C(Ω, Fin (d1 + np) → ℝ) →L[ℝ] ℝ :=
    ∑ j : Fin (d1 + np),
      (w.heads3D 0).localWeight 0 j • ((evalWallCLM pt).comp (chProjC j)) +
    ∑ m : Fin M3, ∑ j : Fin (d1 + np),
      (modes3D m pt * (w.heads3D 0).spectralWeight m 0 j) •
        ((modalIntegralCLM μΩ (modes3D m)).comp (chProjC j))
  let L_obs : C(Γ, Fin d0 → ℝ) →L[ℝ] ℝ := headL.comp lift2D3D
  let c_obs : ℝ := headL hinConst + (w.heads3D 0).bias 0
  have hObs_eq : ∀ φ : C(Γ, ℝ),
      evalObserver μΓ modes2D μΩ modes3D Real.sin Real.continuous_sin id continuous_id w Re φ pt 0 =
        L_obs (hEnc φ) + c_obs := by
    intro φ
    rw [evalObserver_apply, observerOperator_apply, fnoLayer_apply, id_eq, fnoPreActivation_apply,
      ← hEnc_eq φ, hInf_eq (hEnc φ)]
    have hhead : ∀ hin : C(Ω, Fin (d1 + np) → ℝ),
        ((w.heads3D 0).localWeight.mulVec (hin pt)) 0 + (∑ m : Fin M3, modes3D m pt *
          ((w.heads3D 0).spectralWeight m).mulVec (fnoModalCoeff μΩ modes3D hin m) 0) =
          headL hin := by
      intro hin
      simp only [headL, add_apply, sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
        evalWallCLM, modalIntegralCLM, chProjC, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
        AddHom.coe_mk, ContinuousMap.coe_mk, smul_eq_mul, Matrix.mulVec, dotProduct,
        fnoModalCoeff_apply]
      congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hhead (lift2D3D (hEnc φ) + hinConst), map_add headL]
    change headL (lift2D3D (hEnc φ)) + headL hinConst + (w.heads3D 0).bias 0 = _
    simp [L_obs, c_obs, add_assoc]
  have hG_eq : (fun φ ↦ Real.sin ((evalObserver μΓ modes2D μΩ modes3D Real.sin
      Real.continuous_sin id continuous_id w Re φ pt) 0)) =
      fun φ ↦ Real.sin (L_obs (hEnc φ) + c_obs) := funext fun φ ↦ by rw [hObs_eq φ]
  have hG_hfd : ∀ φ, HasFDerivAt (fun φ' ↦ Real.sin (L_obs (hEnc φ') + c_obs))
      (Real.cos (L_obs (hEnc φ) + c_obs) • (L_obs.comp (fderiv ℝ hEnc φ))) φ := fun φ ↦ by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_sin (L_obs (hEnc φ) + c_obs)).comp_hasFDerivAt φ
        ((L_obs.hasFDerivAt.comp φ (henc_diff φ).hasFDerivAt).add_const c_obs)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hG_eq]; exact Real.continuous_sin.comp
      ((L_obs.continuous.comp henc_diff.continuous).add continuous_const)
  · rw [hG_eq]; exact fun φ ↦ (hG_hfd φ).differentiableAt
  · rw [hG_eq]
    have hfd_eq : fderiv ℝ (fun φ' ↦ Real.sin (L_obs (hEnc φ') + c_obs)) =
        fun φ ↦ Real.cos (L_obs (hEnc φ) + c_obs) • (L_obs.comp (fderiv ℝ hEnc φ)) :=
      funext fun φ ↦ (hG_hfd φ).fderiv
    rw [hfd_eq]
    exact (Real.continuous_cos.comp
      ((L_obs.continuous.comp henc_diff.continuous).add continuous_const)).smul
      ((ContinuousLinearMap.compL ℝ C(Γ, ℝ) C(Γ, Fin d0 → ℝ) ℝ L_obs).continuous.comp
        henc_fd_cont)
  · refine ⟨‖L_obs‖ * ∑ k : Fin d0, ‖chLiftC (D := Γ) k‖ * ‖preCoordCLM k‖, by positivity,
        fun φ ↦ ?_⟩
    rw [hG_eq, (hG_hfd φ).fderiv, norm_smul, Real.norm_eq_abs]
    have h_enc_bd :
        ‖fderiv ℝ hEnc φ‖ ≤ ∑ k : Fin d0, ‖chLiftC (D := Γ) k‖ * ‖preCoordCLM k‖ := by
      rw [(henc_hfd φ).fderiv]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦
        ((chLiftC (D := Γ) k).opNorm_comp_le (dEncCoord k φ)).trans ?_)
      refine mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_)
        (norm_nonneg _)
      exact (mul_le_mul_of_nonneg_right (hSin.2.2 _) (norm_nonneg _)).trans_eq (one_mul _)
    calc |Real.cos (L_obs (hEnc φ) + c_obs)| * ‖L_obs.comp (fderiv ℝ hEnc φ)‖
        ≤ 1 * (‖L_obs‖ * ‖fderiv ℝ hEnc φ‖) :=
          mul_le_mul (Real.abs_cos_le_one _) (L_obs.opNorm_comp_le _) (norm_nonneg _) zero_le_one
      _ = ‖L_obs‖ * ‖fderiv ℝ hEnc φ‖ := one_mul _
      _ ≤ ‖L_obs‖ * ∑ k : Fin d0, ‖chLiftC (D := Γ) k‖ * ‖preCoordCLM k‖ :=
          mul_le_mul_of_nonneg_left h_enc_bd (norm_nonneg _)

/-- **Non-degenerate full-channel joint witness for PINO-PC Deterministic Policy Gradient.**
Constructs concrete nonzero FNO/MFN policy weights `enc`, `θ₀`, nonzero observer weights
`wObs`, a non-atomic probability measure `ν` on `C(WallTorus (2 * Real.pi) Real.pi, ℝ)` pushed
forward from uniform Lebesgue measure on `[0, 1]`, an action-dependent smooth transition density
`p`, and an observer-coupled smooth bounded reward `r`, proving that every hypothesis and
conclusion of `pinoPc_policyOperator_deterministic_policy_gradient` holds simultaneously. -/
theorem exists_pinoPc_deterministic_policy_gradient_fullChannel_witness :
    ∃ (d M2 M3 d0 d1 np : ℕ)
      (_hLx : Fact (0 < 2 * Real.pi)) (_hLz : Fact (0 < Real.pi))
      (enc : FourierLayer 4 1 d) (wObs : ObserverWeights M2 M3 d0 d1 np)
      (μΩ : Measure (ChannelDomain (2 * Real.pi) 1 Real.pi))
      (modes2D : Fin M2 → C(WallTorus (2 * Real.pi) Real.pi, ℝ))
      (modes3D : Fin M3 → C(ChannelDomain (2 * Real.pi) 1 Real.pi, ℝ))
      (pt : ChannelDomain (2 * Real.pi) 1 Real.pi) (Re γ b L : ℝ)
      (θ₀ : EuclideanSpace ℝ (PolicyWeightIndex 4 d))
      (ν : Measure (C(WallTorus (2 * Real.pi) Real.pi, ℝ)))
      (p₁ : C(WallTorus (2 * Real.pi) Real.pi, ℝ) → ℝ)
      (p : C(WallTorus (2 * Real.pi) Real.pi, ℝ) → C(WallTorus (2 * Real.pi) Real.pi, ℝ) →
        C(WallTorus (2 * Real.pi) Real.pi, ℝ) → ℝ)
      (r : C(WallTorus (2 * Real.pi) Real.pi, ℝ) →
        C(WallTorus (2 * Real.pi) Real.pi, ℝ) → ℝ),
      let μΓ := wallHaarMeasure (2 * Real.pi) Real.pi
      let modes := wallFourierModes (2 * Real.pi) Real.pi
      let μ := paramSinPolicyOperator μΓ modes enc Re
      (enc.bias ≠ 0 ∧ θ₀ ≠ 0 ∧ wObs ≠ 0) ∧
      (IsProbabilityMeasure ν ∧ NullSingletonClass ν) ∧
      (IsFiniteMeasure μΩ ∧ μΩ Set.univ ≠ 0) ∧
      (∃ x' x a₁ a₂, p x' x a₁ ≠ p x' x a₂) ∧
      (∀ pw φ, r pw φ = Real.sin ((evalObserver μΓ modes2D μΩ modes3D Real.sin
        Real.continuous_sin id continuous_id wObs Re φ pt) 0)) ∧
      (∃ pw φ₁ φ₂, r pw φ₁ ≠ r pw φ₂) ∧
      (0 ≤ γ ∧ γ < 1 ∧ (∀ x, 0 ≤ p₁ x) ∧ (∫ x, p₁ x ∂ν = 1) ∧
        (∀ x' x a, 0 ≤ p x' x a) ∧ (∀ x a, ∫ x', p x' x a ∂ν = 1) ∧
        (∀ x, p₁ x < b) ∧ (∀ x' x a, p x' x a < b) ∧ (∀ x a, ‖r x a‖ < b) ∧
        (∀ x' x a, ‖fderiv ℝ (p x' x) a‖ < L) ∧ (∀ x a, ‖fderiv ℝ (r x) a‖ < L)) ∧
      (∀ pw, DifferentiableAt ℝ (fun θ ↦ μ θ pw) θ₀) ∧
      (∀ pw a, DifferentiableAt ℝ (actionValue ν p r γ (μ θ₀) pw) a) ∧
      HasFDerivAt (fun θ ↦ performanceObjective ν p₁ p r γ (μ θ))
        (∫ pw, discountedOccupancyDensity ν p₁ p γ (μ θ₀) pw •
          ((fderiv ℝ (actionValue ν p r γ (μ θ₀) pw) (μ θ₀ pw)).comp
            (fderiv ℝ (fun θ ↦ μ θ pw) θ₀)) ∂ν) θ₀ ∧
      fderiv ℝ (fun θ ↦ performanceObjective ν p₁ p r γ (μ θ)) θ₀ =
        ∫ pw, (fderiv ℝ (actionValue ν p r γ (μ θ₀) pw) (μ θ₀ pw)).comp
          (fderiv ℝ (fun θ ↦ μ θ pw) θ₀) ∂(occupancyMeasure ν p₁ p γ (μ θ₀)) ∧
      ∇ (fun θ ↦ performanceObjective ν p₁ p r γ (μ θ)) θ₀ =
        ∫ pw, (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (PolicyWeightIndex 4 d))).symm
          ((fderiv ℝ (actionValue ν p r γ (μ θ₀) pw) (μ θ₀ pw)).comp
            (fderiv ℝ (fun θ ↦ μ θ pw) θ₀)) ∂(occupancyMeasure ν p₁ p γ (μ θ₀)) ∧
      (∀ θ pw, ∫ s, μ θ pw s ∂μΓ = 0) := by
  have hLx : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have hLz : Fact (0 < Real.pi) := ⟨by positivity⟩
  let Γ := WallTorus (2 * Real.pi) Real.pi
  let Ω := ChannelDomain (2 * Real.pi) 1 Real.pi
  let μΓ := wallHaarMeasure (2 * Real.pi) Real.pi
  let modes := wallFourierModes (2 * Real.pi) Real.pi
  let enc : FourierLayer 4 1 1 := ⟨1, 0, fun _ ↦ 1⟩
  let wObs : ObserverWeights 4 1 1 1 2 :=
    { enc2D := ⟨1, 0, 0⟩, steps := [⟨1, 0, 0, fun _ ↦ Real.pi / 2⟩], mfnWeight := 1,
      mfnBias := 0, heads3D := fun _ ↦ ⟨Matrix.of ![![1, 0, 0]], 0, 0⟩ }
  let μy : Measure (Set.Icc (0 : ℝ) (2 * 1)) :=
    ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) (2 * 1))).map
      (Set.projIcc 0 (2 * 1) (by norm_num))
  have hμy_fin : IsFiniteMeasure μy := by
    have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) (2 * 1))) :=
      ⟨by rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]
          exact ENNReal.ofReal_lt_top⟩
    exact Measure.isFiniteMeasure_map _ _
  let μΩ : Measure Ω :=
    (AddCircle.haarAddCircle : Measure (AddCircle (2 * Real.pi))).prod
      (μy.prod (AddCircle.haarAddCircle : Measure (AddCircle Real.pi)))
  have hμΩ_fin : IsFiniteMeasure μΩ := inferInstance
  have hμΩ_univ : μΩ Set.univ ≠ 0 := by
    rw [show (Set.univ : Set Ω) = Set.univ ×ˢ (Set.univ ×ˢ Set.univ) by ext; simp,
      Measure.prod_prod, Measure.prod_prod]
    have h1 : (AddCircle.haarAddCircle : Measure (AddCircle (2 * Real.pi))) Set.univ = 1 :=
      IsProbabilityMeasure.measure_univ
    have h2 : (AddCircle.haarAddCircle : Measure (AddCircle Real.pi)) Set.univ = 1 :=
      IsProbabilityMeasure.measure_univ
    have h3 : μy Set.univ ≠ 0 := by
      rw [Measure.map_apply continuous_projIcc.measurable MeasurableSet.univ, Set.preimage_univ,
        Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]; norm_num
    simp [h1, h2, h3]
  let modes2D : Fin 4 → C(Γ, ℝ) := modes
  let modes3D : Fin 1 → C(Ω, ℝ) := fun _ ↦ 1
  let pt : Ω := ((0 : AddCircle (2 * Real.pi)), ⟨1, by norm_num⟩, (0 : AddCircle Real.pi))
  let pt0 : Γ := ((0 : AddCircle (2 * Real.pi)), (0 : AddCircle Real.pi))
  let θ₀ : EuclideanSpace ℝ (PolicyWeightIndex 4 1) :=
    EuclideanSpace.single (Sum.inr (Sum.inr none)) (1 : ℝ)
  let constWall : ℝ → C(Γ, ℝ) := fun t ↦ ContinuousMap.const Γ t
  have hconst_cont : Continuous constWall := ContinuousMap.continuous_const'
  let νBase : Measure ℝ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)
  have hνBase_prob : IsProbabilityMeasure νBase := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]; norm_num⟩
  let ν : Measure C(Γ, ℝ) := νBase.map constWall
  have hν_prob : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.map_apply hconst_cont.measurable MeasurableSet.univ, Set.preimage_univ,
      IsProbabilityMeasure.measure_univ]⟩
  have hν_null : NullSingletonClass ν := ⟨fun f ↦ by
    rw [Measure.map_apply hconst_cont.measurable (measurableSet_singleton f)]
    have hsub : constWall ⁻¹' {f} ⊆ {f pt0} := fun t ht ↦ by
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at ht ⊢
      simpa [constWall] using congrArg (fun g : C(Γ, ℝ) ↦ g pt0) ht
    exact measure_mono_null hsub
      (nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans_eq (measure_singleton _)))⟩
  let p₁ : C(Γ, ℝ) → ℝ := fun _ ↦ 1
  let p : C(Γ, ℝ) → C(Γ, ℝ) → C(Γ, ℝ) → ℝ := fun x' _ a ↦
    1 + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * x' pt0) * Real.sin (a pt0)
  let r : C(Γ, ℝ) → C(Γ, ℝ) → ℝ := fun _ φ ↦
    Real.sin ((evalObserver μΓ modes2D μΩ modes3D Real.sin Real.continuous_sin
      id continuous_id wObs 3000 φ pt) 0)
  obtain ⟨hr_cont0, hr_diff0, hr_fd_cont0, B_r, _, hB_r⟩ :=
    observer_sin_id_smooth_bounded μΓ modes2D μΩ modes3D wObs 3000 pt
  let L : ℝ := max 1 (B_r + 1)
  refine ⟨1, 4, 1, 1, 1, 2, hLx, hLz, enc, wObs, μΩ, modes2D, modes3D, pt, 3000, 1 / 2, 2, L,
    θ₀, ν, p₁, p, r, ?_⟩
  have h_enc_ne : enc.bias ≠ 0 := fun h ↦ by
    have := congrArg (fun f : Fin 1 → ℝ ↦ f 0) h; simp [enc] at this
  have h_θ₀_ne : θ₀ ≠ 0 := fun h ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (PolicyWeightIndex 4 1) ↦
      v (Sum.inr (Sum.inr none))) h; simp [θ₀] at this
  have h_wObs_ne : wObs ≠ 0 := fun h ↦ by
    have := congrArg (fun w : ObserverWeights 4 1 1 1 2 ↦ w.steps) h; simp [wObs] at this
  have hp_act : ∃ x' x a₁ a₂, p x' x a₁ ≠ p x' x a₂ := by
    refine ⟨0, 0, 0, constWall (Real.pi / 2), ?_⟩; simp [p, constWall]
  have hr_eval : ∀ pw φ, r pw φ = Real.sin ((evalObserver μΓ modes2D μΩ modes3D Real.sin
      Real.continuous_sin id continuous_id wObs 3000 φ pt) 0) := fun _ _ ↦ rfl
  have hr_nontriv : ∃ pw φ₁ φ₂, r pw φ₁ ≠ r pw φ₂ := by
    refine ⟨0, 0, constWall 1, ?_⟩
    have hmfn : ∀ (hc : C(Γ, Fin 1 → ℝ)) (s : Γ),
        mfnEval wObs.steps wObs.mfnWeight wObs.mfnBias 3000 hc s 0 = hc s 0 := fun hc s ↦ by
      simp [wObs, mfnEval_apply, mfnHiddenRecursion_cons, mfnHiddenRecursion_nil,
        mfnStepEval_apply, sinusoidalReynoldsFilter_apply, Real.sin_pi_div_two]
    have hdot : ∀ (v : Fin 1 → ℝ) (y : Fin 2 → ℝ),
        (Matrix.of ![![(1 : ℝ), 0, 0]]).mulVec (Fin.append v y) 0 = v 0 := fun v y ↦ by
      simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Matrix.cons_mulVec,
        Matrix.cons_dotProduct, one_mul, zero_mul, Matrix.dotProduct_of_isEmpty, add_zero,
        Matrix.empty_mulVec, Matrix.cons_val_fin_one]
      exact Fin.append_left v y 0
    have hr_const : ∀ c : ℝ, r 0 (constWall c) = Real.sin (Real.sin c) := fun c ↦ by
      simp only [r, evalObserver_apply, observerOperator_apply, fnoLayer_apply, id_eq,
        fnoPreActivation_apply, inflateFeature_apply]
      rw [show (wObs.heads3D 0).localWeight = Matrix.of ![![(1 : ℝ), 0, 0]] from rfl, hdot,
        hmfn _ (pt.1, pt.2.2)]
      simp [wObs, liftScalarChannel_apply, constWall]
    rw [show r 0 0 = 0 by simpa [constWall] using hr_const 0, hr_const 1]
    have hs1 : 0 < Real.sin 1 :=
      Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])
    exact ne_of_lt (Real.sin_pos_of_pos_of_lt_pi hs1
      ((Real.sin_le_one 1).trans_lt (by linarith [Real.two_le_pi])))
  have hp₁_nn : ∀ x, 0 ≤ p₁ x := fun _ ↦ zero_le_one
  have hp₁_mass : ∫ x, p₁ x ∂ν = 1 := by simp [p₁]
  have hp₁_bdd : ∀ x, p₁ x < 2 := fun _ ↦ by norm_num [p₁]
  have hp_cos_sin_bd : ∀ (x' a : C(Γ, ℝ)),
      |(1 / 2 : ℝ) * Real.cos (2 * Real.pi * x' pt0) * Real.sin (a pt0)| ≤ 1 / 2 := fun x' a ↦ by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num)]
    calc (1 / 2 : ℝ) * |Real.cos (2 * Real.pi * x' pt0)| * |Real.sin (a pt0)|
        ≤ (1 / 2 : ℝ) * 1 * 1 := mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _)
          (by norm_num)) (Real.abs_sin_le_one _) (abs_nonneg _) (by norm_num)
      _ = 1 / 2 := by ring
  have hp_nn : ∀ x' x a, 0 ≤ p x' x a := fun x' x a ↦ by
    change 0 ≤ 1 + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * x' pt0) * Real.sin (a pt0)
    linarith [neg_le_of_abs_le (hp_cos_sin_bd x' a)]
  have hp_bdd : ∀ x' x a, p x' x a < 2 := fun x' x a ↦ by
    change 1 + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * x' pt0) * Real.sin (a pt0) < 2
    linarith [le_trans (le_abs_self _) (hp_cos_sin_bd x' a)]
  have hp_cont : Continuous (fun q : C(Γ, ℝ) × C(Γ, ℝ) × C(Γ, ℝ) ↦ p q.1 q.2.1 q.2.2) :=
    (continuous_const (y := (1 : ℝ))).add
      (((continuous_const (y := (1 / 2 : ℝ))).mul (Real.continuous_cos.comp
        ((continuous_const (y := (2 * Real.pi : ℝ))).mul
          ((evalWallCLM pt0).continuous.comp continuous_fst)))).mul
        (Real.continuous_sin.comp
          ((evalWallCLM pt0).continuous.comp (continuous_snd.comp continuous_snd))))
  have hp_mass : ∀ x a, ∫ x', p x' x a ∂ν = 1 := fun x a ↦ by
    have hsm : StronglyMeasurable (fun x' : C(Γ, ℝ) ↦ p x' x a) := (hp_cont.comp
      (continuous_id.prodMk ((continuous_const (y := x)).prodMk (continuous_const (y := a))))
      ).stronglyMeasurable
    rw [integral_map hconst_cont.aemeasurable hsm.aestronglyMeasurable]
    simp only [νBase, p, constWall, ContinuousMap.const_apply]
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ s + (1 / 2 : ℝ) *
        ((2 * Real.pi)⁻¹ * Real.sin (2 * Real.pi * s)) * Real.sin (a pt0))
        (1 + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * t) * Real.sin (a pt0)) t := fun t _ ↦ by
      have hs : HasDerivAt (fun s : ℝ ↦ (2 * Real.pi)⁻¹ * Real.sin (2 * Real.pi * s))
          (Real.cos (2 * Real.pi * t)) t := by
        have h : HasDerivAt (fun s : ℝ ↦ Real.sin (2 * Real.pi * s))
            (Real.cos (2 * Real.pi * t) * (2 * Real.pi)) t := by
          simpa [Function.comp_def] using (Real.hasDerivAt_sin (2 * Real.pi * t)).comp t
            ((hasDerivAt_id t).const_mul (2 * Real.pi))
        refine (h.const_mul (2 * Real.pi)⁻¹).congr_deriv ?_
        have hpi : (2 * Real.pi) ≠ 0 := by positivity
        field_simp [hpi]
      simpa only [Pi.add_def, id_eq] using
        (hasDerivAt_id t).add ((hs.const_mul (1 / 2 : ℝ)).mul_const (Real.sin (a pt0)))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((continuous_const.add
      ((continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).mul
        continuous_const)).intervalIntegrable 0 1)]
    simp [Real.sin_two_pi]
  have hp_hfd : ∀ x' x a, HasFDerivAt (p x' x)
      (((1 / 2 : ℝ) * Real.cos (2 * Real.pi * x' pt0) * Real.cos (a pt0)) • evalWallCLM pt0) a :=
    fun x' x a ↦ by
      have h1 : HasFDerivAt (fun a' : C(Γ, ℝ) ↦ Real.sin (evalWallCLM pt0 a'))
          (Real.cos (a pt0) • evalWallCLM pt0) a := by
        simpa [Function.comp_def] using
          (Real.hasDerivAt_sin (a pt0)).comp_hasFDerivAt a (evalWallCLM pt0).hasFDerivAt
      have h2 := h1.const_mul ((1 / 2 : ℝ) * Real.cos (2 * Real.pi * x' pt0))
      simpa [p, evalWallCLM, mul_assoc, smul_smul] using h2.const_add (1 : ℝ)
  have hp_diff : ∀ x' x, Differentiable ℝ (p x' x) :=
    fun x' x a ↦ (hp_hfd x' x a).differentiableAt
  have hp_fd_cont : Continuous (fun q : C(Γ, ℝ) × C(Γ, ℝ) × C(Γ, ℝ) ↦
      fderiv ℝ (p q.1 q.2.1) q.2.2) := by
    rw [show (fun q : C(Γ, ℝ) × C(Γ, ℝ) × C(Γ, ℝ) ↦ fderiv ℝ (p q.1 q.2.1) q.2.2) =
        fun q ↦ ((1 / 2 : ℝ) * Real.cos (2 * Real.pi * q.1 pt0) * Real.cos (q.2.2 pt0)) •
          evalWallCLM pt0 from funext fun q ↦ (hp_hfd q.1 q.2.1 q.2.2).fderiv]
    exact (((continuous_const (y := (1 / 2 : ℝ))).mul (Real.continuous_cos.comp
      ((continuous_const (y := (2 * Real.pi : ℝ))).mul
        ((evalWallCLM pt0).continuous.comp continuous_fst)))).mul
      (Real.continuous_cos.comp
        ((evalWallCLM pt0).continuous.comp (continuous_snd.comp continuous_snd)))).smul
      continuous_const
  have hp_fd_bdd : ∀ x' x a, ‖fderiv ℝ (p x' x) a‖ < L := fun x' x a ↦ by
    rw [(hp_hfd x' x a).fderiv, norm_smul, Real.norm_eq_abs]
    have hnorm : ‖evalWallCLM pt0‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
    have hcs : |(1 / 2 : ℝ) * Real.cos (2 * Real.pi * x' pt0) * Real.cos (a pt0)| ≤ 1 / 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num)]
      calc (1 / 2 : ℝ) * |Real.cos (2 * Real.pi * x' pt0)| * |Real.cos (a pt0)|
          ≤ (1 / 2 : ℝ) * 1 * 1 := mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _)
            (by norm_num)) (Real.abs_cos_le_one _) (abs_nonneg _) (by norm_num)
        _ = 1 / 2 := by ring
    have hlt1 : |(1 / 2 : ℝ) * Real.cos (2 * Real.pi * x' pt0) * Real.cos (a pt0)| *
        ‖evalWallCLM pt0‖ < 1 := by
      have := mul_le_mul hcs hnorm (norm_nonneg _) (by norm_num); linarith
    exact hlt1.trans_le (le_max_left 1 (B_r + 1))
  have hr_cont : Continuous (Function.uncurry r) := hr_cont0.comp continuous_snd
  have hr_diff : ∀ x, Differentiable ℝ (r x) := fun _ ↦ hr_diff0
  have hr_fd_cont : Continuous (fun q : C(Γ, ℝ) × C(Γ, ℝ) ↦ fderiv ℝ (r q.1) q.2) :=
    hr_fd_cont0.comp continuous_snd
  have hr_bdd : ∀ x a, ‖r x a‖ < 2 := fun x a ↦ by
    rw [Real.norm_eq_abs]; exact (Real.abs_sin_le_one _).trans_lt (by norm_num)
  have hr_fd_bdd : ∀ x a, ‖fderiv ℝ (r x) a‖ < L := fun x a ↦
    ((hB_r a).trans_lt (lt_add_one B_r)).trans_le (le_max_right 1 (B_r + 1))
  have h_dpg := pinoPc_policyOperator_deterministic_policy_gradient μΓ
    (wallHaarMeasure_univ_ne_zero (2 * Real.pi) Real.pi) modes enc 3000 ν
    (γ := (1 / 2 : ℝ)) (b := (2 : ℝ)) (L := L) (θ₀ := θ₀) (by norm_num) (by norm_num) hp₁_nn
    hp₁_mass hp_nn hp_mass hp_cont hr_cont hr_fd_cont continuous_const hp_diff hp_fd_cont hr_diff
    hp₁_bdd hp_bdd hr_bdd hp_fd_bdd hr_fd_bdd
  exact ⟨⟨h_enc_ne, h_θ₀_ne, h_wObs_ne⟩, ⟨hν_prob, hν_null⟩, ⟨hμΩ_fin, hμΩ_univ⟩, hp_act,
    hr_eval, hr_nontriv, ⟨by norm_num, by norm_num, hp₁_nn, hp₁_mass, hp_nn, hp_mass, hp₁_bdd,
      hp_bdd, hr_bdd, hp_fd_bdd, hr_fd_bdd⟩,
    h_dpg.1, h_dpg.2.1, h_dpg.2.2.1, h_dpg.2.2.2.1, h_dpg.2.2.2.2.1, h_dpg.2.2.2.2.2⟩

end Papers.arxiv_2510_03360

end
