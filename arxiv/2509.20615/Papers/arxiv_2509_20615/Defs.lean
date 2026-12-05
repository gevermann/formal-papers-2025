module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Matthias Chung, Deepanshu Verma, Max Collins, Amit N. Subrahmanya, Varuni Katti Sastry, and
Vishwas Rao, "Latent Twins", arXiv:2509.20615 (v1), https://arxiv.org/abs/2509.20615. Original
paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import PaperLib.Dynamics.KoopmanOperator.Basic
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Latent Twins: Core Definitions, Dynamical Systems Formulation, and Risk Objectives

This module formalizes the foundational mathematical structures of the Latent Twin framework from
Sections 1–3 and Section 4.1 of Chung et al., *"Latent Twins"* (`arXiv:2509.20615v1`), under
standard Lean axioms:

1. **General Latent Twins (`LatentTwin`)**: paired encoders, decoders, and latent mappings
   between normed spaces `X` and `Y` via latent spaces `Zx` and `Zy`, inducing the forward and
   inverse surrogate operators `f^→ = d_y ∘ m^→ ∘ e_x` and `f^← = d_x ∘ m^← ∘ e_y`, exact
   recovery identities, and Lipschitz error decompositions.
2. **Dynamical Systems Latent Twins (`DynamicalLatentTwin`)**: single-space specialization
   (`Y = X`, `Zx = Zy = Z`) with autoencoder `Λ = d ∘ e`, time-dependent latent evolution
   `m : Z → 𝒯 → 𝒯 → Z`, surrogate flow `Ψ^{(t₁, x₁)}(t₂) = (d ∘ m(·, t₁, t₂) ∘ e)(x₁)`, exact
   latent flow `m^*(z₁, t₁, t₂) = e(Φ(t₂, t₁, d(z₁)))`, identity-autoencoder specialization, and
   two-time cocycle preservation.
3. **Recursive Rollout (`DynamicalLatentTwin.rollout`)**: discrete time-stepping
   `x_{k+1} = Ψ^{(t_k, x_k)}(t_k + h)`, exact agreement with single-shot evaluation under latent
   cocycle laws, and geometric step-error accumulation `δ ∑_{j < k} L^j`.
4. **Koopman Operator Connection (`koopmanPullback`)**: composition action `𝒦 g = g ∘ Φ` on
   scalar observables, contravariant functoriality, Koopman-autoencoder intertwining, and
   identification with `MeasureTheory.koopmanL2`.
5. **Bayes and Empirical Training Objectives (`bayesRisk`, `empiricalRisk`)**: population and
   empirical autoencoder-plus-prediction risk functionals, nonnegativity, exact global optimality,
   and exact integration against `TauCeti.Probability.empiricalFiniteMeasure` and
   `TauCeti.Probability.empiricalMeasureOfFintype`.

## Main declarations

- `Papers.arxiv_2509_20615.LatentTwin`, `LatentTwin.autoencoderX`, `LatentTwin.autoencoderY`,
  `LatentTwin.forwardSurrogate`, `LatentTwin.inverseSurrogate`,
  `LatentTwin.forwardSurrogate_eq_of_exact`, `LatentTwin.inverseSurrogate_eq_of_exact`,
  `LatentTwin.norm_forwardSurrogate_sub_le`, `LatentTwin.norm_inverseSurrogate_sub_le`.
- `Papers.arxiv_2509_20615.DynamicalLatentTwin`, `DynamicalLatentTwin.toLatentTwin`,
  `DynamicalLatentTwin.autoencoder`, `DynamicalLatentTwin.eval`,
  `DynamicalLatentTwin.exactLatentFlow`, `DynamicalLatentTwin.idAutoencoder`,
  `DynamicalLatentTwin.eval_of_latentMap_eq_exactLatentFlow`,
  `DynamicalLatentTwin.eval_eq_of_exact`, `DynamicalLatentTwin.exactLatentFlow_trans`,
  `DynamicalLatentTwin.eval_trans_of_cocycle`.
- `DynamicalLatentTwin.rollout`, `DynamicalLatentTwin.rollout_eq_eval_of_cocycle`,
  `DynamicalLatentTwin.norm_rollout_sub_flow_le`.
- `Papers.arxiv_2509_20615.koopmanPullback`, `koopmanPullback_comp`,
  `koopmanPullback_comp_encode_eq_of_intertwine`, `coeFn_koopmanL2_eq_koopmanPullback`.
- `Papers.arxiv_2509_20615.empiricalRisk`, `Papers.arxiv_2509_20615.bayesRisk`,
  `empiricalRisk_nonneg`, `empiricalRisk_le`, `bayesRisk_nonneg`, `bayesRisk_le`,
  `empiricalRisk_eq_zero_of_exact`, `bayesRisk_eq_zero_of_exact`,
  `bayesRisk_empiricalFiniteMeasure`, `bayesRisk_empiricalMeasureOfFintype`.
- `Papers.arxiv_2509_20615.cosProjectionLatentTwin`: concrete non-vacuity witness on
  `EuclideanSpace ℝ (Fin 2)` with 1D latent space `EuclideanSpace ℝ (Fin 1)`.

## Source correspondence

- `main.tex` (`arXiv:2509.20615v1`):
  - Section 1, `\label{def:latenttwin}` (lines 172–190) and `\label{fig:latentTwin}`
    (lines 196–244): `LatentTwin`, `autoencoderX`, `autoencoderY`, `forwardSurrogate`,
    `inverseSurrogate`, `norm_forwardSurrogate_sub_le`.
  - Section 2, Koopman operators (lines 272–275): `koopmanPullback`,
    `koopmanPullback_comp_encode_eq_of_intertwine`, `coeFn_koopmanL2_eq_koopmanPullback`.
  - Section 3, `\label{eq:latenttwin}` (lines 289–349) and `\label{fig:latenttwinDS}`
    (lines 292–334): `DynamicalLatentTwin`, `autoencoder`, `eval`, `exactLatentFlow`,
    `idAutoencoder`, `eval_trans_of_cocycle`.
  - Section 3, `\label{eq:bayesrisk}` and `\label{eq:empirical}` (lines 354–364):
    `bayesRisk`, `empiricalRisk`, `bayesRisk_empiricalFiniteMeasure`,
    `bayesRisk_empiricalMeasureOfFintype`.
  - Section 4.1, recursive evaluation (line 748) and Remark 2 (lines 571–578):
    `DynamicalLatentTwin.rollout`, `rollout_eq_eval_of_cocycle`, `norm_rollout_sub_flow_le`.
-/

public section

namespace Papers.arxiv_2509_20615

open Filter Function MeasureTheory Set
open scoped BigOperators ENNReal NNReal

/-! ### 1. General Latent Twins (`def:latenttwin`) -/

/-- A **Latent Twin** architecture pairing normed spaces `X` and `Y` through latent spaces `Zx`
and `Zy`, consisting of encoders `e_x, e_y`, decoders `d_x, d_y`, and forward/inverse latent
mappings `m^→, m^←`. -/
@[ext]
structure LatentTwin (X Y Zx Zy : Type*) where
  /-- Encoder `e_x : X → Zx` into the `X`-latent space. -/
  encodeX : X → Zx
  /-- Decoder `d_x : Zx → X` from the `X`-latent space. -/
  decodeX : Zx → X
  /-- Encoder `e_y : Y → Zy` into the `Y`-latent space. -/
  encodeY : Y → Zy
  /-- Decoder `d_y : Zy → Y` from the `Y`-latent space. -/
  decodeY : Zy → Y
  /-- Forward latent mapping `m^→ : Zx → Zy`. -/
  latentFwd : Zx → Zy
  /-- Inverse latent mapping `m^← : Zy → Zx`. -/
  latentInv : Zy → Zx

namespace LatentTwin

variable {X Y Zx Zy : Type*}

/-- The `X`-space autoencoder `d_x ∘ e_x`. -/
def autoencoderX (lt : LatentTwin X Y Zx Zy) : X → X :=
  lt.decodeX ∘ lt.encodeX

/-- Definitional unfolding of `LatentTwin.autoencoderX`. -/
theorem autoencoderX_def (lt : LatentTwin X Y Zx Zy) :
    lt.autoencoderX = lt.decodeX ∘ lt.encodeX := by rfl

/-- Pointwise evaluation of `LatentTwin.autoencoderX`. -/
@[simp, grind =]
theorem autoencoderX_apply (lt : LatentTwin X Y Zx Zy) (x : X) :
    lt.autoencoderX x = lt.decodeX (lt.encodeX x) := by rfl

/-- The `Y`-space autoencoder `d_y ∘ e_y`. -/
def autoencoderY (lt : LatentTwin X Y Zx Zy) : Y → Y :=
  lt.decodeY ∘ lt.encodeY

/-- Definitional unfolding of `LatentTwin.autoencoderY`. -/
theorem autoencoderY_def (lt : LatentTwin X Y Zx Zy) :
    lt.autoencoderY = lt.decodeY ∘ lt.encodeY := by rfl

/-- Pointwise evaluation of `LatentTwin.autoencoderY`. -/
@[simp, grind =]
theorem autoencoderY_apply (lt : LatentTwin X Y Zx Zy) (y : Y) :
    lt.autoencoderY y = lt.decodeY (lt.encodeY y) := by rfl

/-- The forward Latent Twin surrogate `f^→ := d_y ∘ m^→ ∘ e_x : X → Y`. -/
def forwardSurrogate (lt : LatentTwin X Y Zx Zy) : X → Y :=
  lt.decodeY ∘ lt.latentFwd ∘ lt.encodeX

/-- Definitional unfolding of `LatentTwin.forwardSurrogate`. -/
theorem forwardSurrogate_def (lt : LatentTwin X Y Zx Zy) :
    lt.forwardSurrogate = lt.decodeY ∘ lt.latentFwd ∘ lt.encodeX := by rfl

/-- Pointwise evaluation of `LatentTwin.forwardSurrogate`. -/
@[simp, grind =]
theorem forwardSurrogate_apply (lt : LatentTwin X Y Zx Zy) (x : X) :
    lt.forwardSurrogate x = lt.decodeY (lt.latentFwd (lt.encodeX x)) := by rfl

/-- The inverse Latent Twin surrogate `f^← := d_x ∘ m^← ∘ e_y : Y → X`. -/
def inverseSurrogate (lt : LatentTwin X Y Zx Zy) : Y → X :=
  lt.decodeX ∘ lt.latentInv ∘ lt.encodeY

/-- Definitional unfolding of `LatentTwin.inverseSurrogate`. -/
theorem inverseSurrogate_def (lt : LatentTwin X Y Zx Zy) :
    lt.inverseSurrogate = lt.decodeX ∘ lt.latentInv ∘ lt.encodeY := by rfl

/-- Pointwise evaluation of `LatentTwin.inverseSurrogate`. -/
@[simp, grind =]
theorem inverseSurrogate_apply (lt : LatentTwin X Y Zx Zy) (y : Y) :
    lt.inverseSurrogate y = lt.decodeX (lt.latentInv (lt.encodeY y)) := by rfl

/-- Exact recovery of `F^→` when the `Y`-autoencoder is the identity and `m^→` intertwines
`e_x` and `e_y` with `F^→`. -/
theorem forwardSurrogate_eq_of_exact (lt : LatentTwin X Y Zx Zy) (F_fwd : X → Y)
    (hAE : lt.autoencoderY = id) (hComm : lt.latentFwd ∘ lt.encodeX = lt.encodeY ∘ F_fwd) :
    lt.forwardSurrogate = F_fwd := by
  ext x
  calc
    lt.forwardSurrogate x = lt.decodeY (lt.latentFwd (lt.encodeX x)) := rfl
    _ = lt.decodeY (lt.encodeY (F_fwd x)) := congrArg lt.decodeY (congrFun hComm x)
    _ = F_fwd x := congrFun hAE (F_fwd x)

/-- Exact recovery of `F^←` when the `X`-autoencoder is the identity and `m^←` intertwines
`e_y` and `e_x` with `F^←`. -/
theorem inverseSurrogate_eq_of_exact (lt : LatentTwin X Y Zx Zy) (F_inv : Y → X)
    (hAE : lt.autoencoderX = id) (hComm : lt.latentInv ∘ lt.encodeY = lt.encodeX ∘ F_inv) :
    lt.inverseSurrogate = F_inv := by
  ext y
  calc
    lt.inverseSurrogate y = lt.decodeX (lt.latentInv (lt.encodeY y)) := rfl
    _ = lt.decodeX (lt.encodeX (F_inv y)) := congrArg lt.decodeX (congrFun hComm y)
    _ = F_inv y := congrFun hAE (F_inv y)

/-- Pointwise three-term approximation bound for the forward Latent Twin `f^→` against an
`L_F`-Lipschitz forward operator `F^→` when `d_y` is `L_dy`-Lipschitz. -/
theorem norm_forwardSurrogate_sub_le [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedAddCommGroup Zy] (lt : LatentTwin X Y Zx Zy) (F_fwd : X → Y)
    {L_dy L_F : ℝ≥0} (hd : LipschitzWith L_dy lt.decodeY) (hF : LipschitzWith L_F F_fwd)
    (x : X) :
    ‖lt.forwardSurrogate x - F_fwd x‖ ≤
      L_dy * ‖lt.latentFwd (lt.encodeX x) - lt.encodeY (F_fwd (lt.autoencoderX x))‖ +
        ‖lt.autoencoderY (F_fwd (lt.autoencoderX x)) - F_fwd (lt.autoencoderX x)‖ +
        L_F * ‖lt.autoencoderX x - x‖ := by
  let x_ae := lt.autoencoderX x
  let y_mid := F_fwd x_ae
  have h1 : ‖lt.decodeY (lt.latentFwd (lt.encodeX x)) - lt.decodeY (lt.encodeY y_mid)‖ ≤
      L_dy * ‖lt.latentFwd (lt.encodeX x) - lt.encodeY y_mid‖ := by
    simpa only [dist_eq_norm] using hd.dist_le_mul (lt.latentFwd (lt.encodeX x)) (lt.encodeY y_mid)
  have h2 : ‖F_fwd x_ae - F_fwd x‖ ≤ L_F * ‖x_ae - x‖ := by
    simpa only [dist_eq_norm] using hF.dist_le_mul x_ae x
  have htri1 : ‖lt.forwardSurrogate x - F_fwd x‖ ≤
      ‖lt.forwardSurrogate x - lt.decodeY (lt.encodeY y_mid)‖ +
        ‖lt.decodeY (lt.encodeY y_mid) - F_fwd x‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
  have htri2 : ‖lt.decodeY (lt.encodeY y_mid) - F_fwd x‖ ≤
      ‖lt.decodeY (lt.encodeY y_mid) - y_mid‖ + ‖y_mid - F_fwd x‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
  have hsum : ‖lt.forwardSurrogate x - F_fwd x‖ ≤
      ‖lt.forwardSurrogate x - lt.decodeY (lt.encodeY y_mid)‖ +
        ‖lt.decodeY (lt.encodeY y_mid) - y_mid‖ + ‖y_mid - F_fwd x‖ := by linarith
  have h1' : ‖lt.forwardSurrogate x - lt.decodeY (lt.encodeY y_mid)‖ ≤
      L_dy * ‖lt.latentFwd (lt.encodeX x) - lt.encodeY y_mid‖ := by
    simpa only [forwardSurrogate_apply] using h1
  calc
    ‖lt.forwardSurrogate x - F_fwd x‖ ≤
        ‖lt.forwardSurrogate x - lt.decodeY (lt.encodeY y_mid)‖ +
          ‖lt.decodeY (lt.encodeY y_mid) - y_mid‖ + ‖y_mid - F_fwd x‖ := hsum
    _ = ‖lt.forwardSurrogate x - lt.decodeY (lt.encodeY y_mid)‖ +
          ‖lt.autoencoderY y_mid - y_mid‖ + ‖y_mid - F_fwd x‖ := by rw [← autoencoderY_apply]
    _ ≤ L_dy * ‖lt.latentFwd (lt.encodeX x) - lt.encodeY y_mid‖ +
          ‖lt.autoencoderY y_mid - y_mid‖ + L_F * ‖x_ae - x‖ := by gcongr

/-- Pointwise three-term approximation bound for the inverse Latent Twin `f^←` against an
`L_F`-Lipschitz inverse operator `F^←` when `d_x` is `L_dx`-Lipschitz. -/
theorem norm_inverseSurrogate_sub_le [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedAddCommGroup Zx] (lt : LatentTwin X Y Zx Zy) (F_inv : Y → X)
    {L_dx L_F : ℝ≥0} (hd : LipschitzWith L_dx lt.decodeX) (hF : LipschitzWith L_F F_inv)
    (y : Y) :
    ‖lt.inverseSurrogate y - F_inv y‖ ≤
      L_dx * ‖lt.latentInv (lt.encodeY y) - lt.encodeX (F_inv (lt.autoencoderY y))‖ +
        ‖lt.autoencoderX (F_inv (lt.autoencoderY y)) - F_inv (lt.autoencoderY y)‖ +
        L_F * ‖lt.autoencoderY y - y‖ := by
  let lt_swap : LatentTwin Y X Zy Zx :=
    ⟨lt.encodeY, lt.decodeY, lt.encodeX, lt.decodeX, lt.latentInv, lt.latentFwd⟩
  exact lt_swap.norm_forwardSurrogate_sub_le F_inv hd hF y

end LatentTwin

/-! ### 2. Dynamical Systems Latent Twins (`eq:latenttwin`) -/

/-- A **Dynamical Systems Latent Twin** on state space `X`, latent space `Z`, and time index type
`𝒯`, consisting of an encoder `e : X → Z`, decoder `d : Z → X`, and bidirectional latent evolution
`m : Z → 𝒯 → 𝒯 → Z`. -/
@[ext]
structure DynamicalLatentTwin (X Z 𝒯 : Type*) where
  /-- Encoder `e : X → Z` mapping physical states to latent codes. -/
  encode : X → Z
  /-- Decoder `d : Z → X` reconstructing physical states from latent codes. -/
  decode : Z → X
  /-- Latent evolution map `m(z₁, t₁, t₂)` advancing latent state `z₁` from time `t₁` to `t₂`. -/
  latentMap : Z → 𝒯 → 𝒯 → Z

namespace DynamicalLatentTwin

variable {X Z 𝒯 : Type*}

/-- View a dynamical Latent Twin at fixed times `(t₁, t₂)` as a general `LatentTwin` on `X`. -/
def toLatentTwin (dlt : DynamicalLatentTwin X Z 𝒯) (t₁ t₂ : 𝒯) : LatentTwin X X Z Z where
  encodeX := dlt.encode
  decodeX := dlt.decode
  encodeY := dlt.encode
  decodeY := dlt.decode
  latentFwd z := dlt.latentMap z t₁ t₂
  latentInv z := dlt.latentMap z t₂ t₁

/-- Definitional unfolding of `DynamicalLatentTwin.toLatentTwin`. -/
theorem toLatentTwin_def (dlt : DynamicalLatentTwin X Z 𝒯) (t₁ t₂ : 𝒯) :
    dlt.toLatentTwin t₁ t₂ =
      { encodeX := dlt.encode
        decodeX := dlt.decode
        encodeY := dlt.encode
        decodeY := dlt.decode
        latentFwd := fun z ↦ dlt.latentMap z t₁ t₂
        latentInv := fun z ↦ dlt.latentMap z t₂ t₁ } := by rfl

/-- The single-space autoencoder `Λ_θ := d ∘ e : X → X`. -/
def autoencoder (dlt : DynamicalLatentTwin X Z 𝒯) : X → X :=
  dlt.decode ∘ dlt.encode

/-- Definitional unfolding of `DynamicalLatentTwin.autoencoder`. -/
theorem autoencoder_def (dlt : DynamicalLatentTwin X Z 𝒯) :
    dlt.autoencoder = dlt.decode ∘ dlt.encode := by rfl

/-- Pointwise evaluation of `DynamicalLatentTwin.autoencoder`. -/
@[simp, grind =]
theorem autoencoder_apply (dlt : DynamicalLatentTwin X Z 𝒯) (x : X) :
    dlt.autoencoder x = dlt.decode (dlt.encode x) := by rfl

/-- Surrogate flow evaluation `Ψ_θ^{(t₁, x₁)}(t₂) := (d ∘ m(·, t₁, t₂) ∘ e)(x₁)`. -/
def eval (dlt : DynamicalLatentTwin X Z 𝒯) (t₁ : 𝒯) (x₁ : X) (t₂ : 𝒯) : X :=
  dlt.decode (dlt.latentMap (dlt.encode x₁) t₁ t₂)

/-- Definitional unfolding of `DynamicalLatentTwin.eval`. -/
theorem eval_def (dlt : DynamicalLatentTwin X Z 𝒯) (t₁ : 𝒯) (x₁ : X) (t₂ : 𝒯) :
    dlt.eval t₁ x₁ t₂ = dlt.decode (dlt.latentMap (dlt.encode x₁) t₁ t₂) := by rfl

/-- Pointwise evaluation of `DynamicalLatentTwin.eval`. -/
@[simp, grind =]
theorem eval_apply (dlt : DynamicalLatentTwin X Z 𝒯) (t₁ : 𝒯) (x₁ : X) (t₂ : 𝒯) :
    dlt.eval t₁ x₁ t₂ = dlt.decode (dlt.latentMap (dlt.encode x₁) t₁ t₂) := by rfl

/-- Agreement between `DynamicalLatentTwin.eval` and `LatentTwin.forwardSurrogate`. -/
theorem eval_eq_forwardSurrogate (dlt : DynamicalLatentTwin X Z 𝒯) (t₁ : 𝒯) (x₁ : X) (t₂ : 𝒯) :
    dlt.eval t₁ x₁ t₂ = (dlt.toLatentTwin t₁ t₂).forwardSurrogate x₁ := by rfl

/-- Backward-time evaluation agrees with `LatentTwin.inverseSurrogate`. -/
theorem eval_symm_eq_inverseSurrogate (dlt : DynamicalLatentTwin X Z 𝒯) (t₁ : 𝒯) (x₂ : X) (t₂ : 𝒯) :
    dlt.eval t₂ x₂ t₁ = (dlt.toLatentTwin t₁ t₂).inverseSurrogate x₂ := by rfl

/-- The exact latent evolution `m^*(z₁, t₁, t₂) := e(Φ(t₂, t₁, d(z₁)))` induced by a flow `Φ`. -/
def exactLatentFlow (dlt : DynamicalLatentTwin X Z 𝒯) (Φ : 𝒯 → 𝒯 → X → X)
    (z₁ : Z) (t₁ t₂ : 𝒯) : Z :=
  dlt.encode (Φ t₂ t₁ (dlt.decode z₁))

/-- Definitional unfolding of `DynamicalLatentTwin.exactLatentFlow`. -/
theorem exactLatentFlow_def (dlt : DynamicalLatentTwin X Z 𝒯) (Φ : 𝒯 → 𝒯 → X → X)
    (z₁ : Z) (t₁ t₂ : 𝒯) :
    dlt.exactLatentFlow Φ z₁ t₁ t₂ = dlt.encode (Φ t₂ t₁ (dlt.decode z₁)) := by rfl

/-- Pointwise evaluation of `DynamicalLatentTwin.exactLatentFlow`. -/
@[simp, grind =]
theorem exactLatentFlow_apply (dlt : DynamicalLatentTwin X Z 𝒯) (Φ : 𝒯 → 𝒯 → X → X)
    (z₁ : Z) (t₁ t₂ : 𝒯) :
    dlt.exactLatentFlow Φ z₁ t₁ t₂ = dlt.encode (Φ t₂ t₁ (dlt.decode z₁)) := by rfl

/-- Full-state specialization `Z = X`, `e = id`, `d = id` with latent map `m`. -/
def idAutoencoder (m : X → 𝒯 → 𝒯 → X) : DynamicalLatentTwin X X 𝒯 where
  encode := id
  decode := id
  latentMap := m

/-- Definitional unfolding of `DynamicalLatentTwin.idAutoencoder`. -/
theorem idAutoencoder_def (m : X → 𝒯 → 𝒯 → X) :
    idAutoencoder m = { encode := id, decode := id, latentMap := m } := by rfl

/-- The encoder of `idAutoencoder m` is the identity. -/
@[simp, grind =]
theorem idAutoencoder_encode (m : X → 𝒯 → 𝒯 → X) (x : X) :
    (idAutoencoder m).encode x = x := by rfl

/-- The decoder of `idAutoencoder m` is the identity. -/
@[simp, grind =]
theorem idAutoencoder_decode (m : X → 𝒯 → 𝒯 → X) (x : X) :
    (idAutoencoder m).decode x = x := by rfl

/-- The latent map of `idAutoencoder m` is `m`. -/
@[simp, grind =]
theorem idAutoencoder_latentMap (m : X → 𝒯 → 𝒯 → X) (x : X) (t₁ t₂ : 𝒯) :
    (idAutoencoder m).latentMap x t₁ t₂ = m x t₁ t₂ := by rfl

/-- The autoencoder of `idAutoencoder m` is the identity. -/
theorem autoencoder_idAutoencoder (m : X → 𝒯 → 𝒯 → X) (x : X) :
    (idAutoencoder m).autoencoder x = x := by rfl

/-- Evaluating `idAutoencoder m` reduces directly to `m`. -/
theorem eval_idAutoencoder (m : X → 𝒯 → 𝒯 → X) (t₁ : 𝒯) (x₁ : X) (t₂ : 𝒯) :
    (idAutoencoder m).eval t₁ x₁ t₂ = m x₁ t₁ t₂ := by rfl

/-- The exact latent flow for `idAutoencoder m` is `Φ` itself. -/
theorem exactLatentFlow_idAutoencoder (m : X → 𝒯 → 𝒯 → X) (Φ : 𝒯 → 𝒯 → X → X)
    (x₁ : X) (t₁ t₂ : 𝒯) :
    (idAutoencoder m).exactLatentFlow Φ x₁ t₁ t₂ = Φ t₂ t₁ x₁ := by rfl

/-- When `m = m^*`, the Latent Twin acts as `Λ ∘ Φ(t₂, t₁, ·) ∘ Λ`. -/
theorem eval_of_latentMap_eq_exactLatentFlow (dlt : DynamicalLatentTwin X Z 𝒯)
    (Φ : 𝒯 → 𝒯 → X → X) (hm : dlt.latentMap = dlt.exactLatentFlow Φ)
    (t₁ : 𝒯) (x₁ : X) (t₂ : 𝒯) :
    dlt.eval t₁ x₁ t₂ = dlt.autoencoder (Φ t₂ t₁ (dlt.autoencoder x₁)) := by
  rw [eval_apply, hm, exactLatentFlow_apply, autoencoder_apply, autoencoder_apply]

/-- When `d ∘ e = id` and `m = m^*`, the Latent Twin reproduces the true flow `Φ` identically. -/
theorem eval_eq_of_exact (dlt : DynamicalLatentTwin X Z 𝒯) (Φ : 𝒯 → 𝒯 → X → X)
    (hAE : ∀ x : X, dlt.autoencoder x = x)
    (hm : dlt.latentMap = dlt.exactLatentFlow Φ) (t₁ : 𝒯) (x₁ : X) (t₂ : 𝒯) :
    dlt.eval t₁ x₁ t₂ = Φ t₂ t₁ x₁ := by
  rw [dlt.eval_of_latentMap_eq_exactLatentFlow Φ hm t₁ x₁ t₂, hAE, hAE]

/-- At equal times `t₁ = t₁`, the exact latent flow equals `e ∘ d`. -/
theorem exactLatentFlow_self (dlt : DynamicalLatentTwin X Z 𝒯) (Φ : 𝒯 → 𝒯 → X → X)
    (hself : ∀ (t : 𝒯) (x : X), Φ t t x = x) (z₁ : Z) (t₁ : 𝒯) :
    dlt.exactLatentFlow Φ z₁ t₁ t₁ = dlt.encode (dlt.decode z₁) := by
  rw [exactLatentFlow_apply, hself]

/-- When `d ∘ e = id` and `Φ` satisfies the two-time cocycle identity, the exact latent flow `m^*`
also satisfies the two-time cocycle identity. -/
theorem exactLatentFlow_trans (dlt : DynamicalLatentTwin X Z 𝒯) (Φ : 𝒯 → 𝒯 → X → X)
    (hAE : ∀ x : X, dlt.autoencoder x = x)
    (htrans : ∀ (t₁ t₂ t₃ : 𝒯) (x : X), Φ t₃ t₂ (Φ t₂ t₁ x) = Φ t₃ t₁ x)
    (z₁ : Z) (t₁ t₂ t₃ : 𝒯) :
    dlt.exactLatentFlow Φ (dlt.exactLatentFlow Φ z₁ t₁ t₂) t₂ t₃ =
      dlt.exactLatentFlow Φ z₁ t₁ t₃ := by
  rw [exactLatentFlow_apply, exactLatentFlow_apply, ← autoencoder_apply, hAE, htrans]
  rfl

/-- When `e ∘ d = id` and `m` satisfies the latent two-time cocycle identity, the Latent Twin
surrogate flow `Ψ` satisfies the two-time cocycle identity. -/
theorem eval_trans_of_cocycle (dlt : DynamicalLatentTwin X Z 𝒯)
    (hLatentId : ∀ z : Z, dlt.encode (dlt.decode z) = z)
    (hm : ∀ (z : Z) (t₁ t₂ t₃ : 𝒯), dlt.latentMap (dlt.latentMap z t₁ t₂) t₂ t₃ =
      dlt.latentMap z t₁ t₃)
    (t₁ t₂ t₃ : 𝒯) (x₁ : X) :
    dlt.eval t₂ (dlt.eval t₁ x₁ t₂) t₃ = dlt.eval t₁ x₁ t₃ := by
  rw [eval_apply, eval_apply, hLatentId, hm]
  rfl

/-! ### 3. Recursive Rollout and Stepwise Error Accumulation -/

/-- Recursive multi-step rollout `x_{k+1} = Ψ^{(t_k, x_k)}(t_k + h)` with `t_k = t₀ + k h`. -/
noncomputable def rollout (dlt : DynamicalLatentTwin X Z ℝ) (t₀ h : ℝ) (x₀ : X) : ℕ → X
  | 0 => x₀
  | k + 1 => dlt.eval (t₀ + (k : ℝ) * h) (rollout dlt t₀ h x₀ k) (t₀ + ((k + 1 : ℕ) : ℝ) * h)

/-- Definitional unfolding of `DynamicalLatentTwin.rollout`. -/
theorem rollout_def (dlt : DynamicalLatentTwin X Z ℝ) (t₀ h : ℝ) (x₀ : X) :
    dlt.rollout t₀ h x₀ =
      Nat.rec x₀ fun k xk ↦
        dlt.eval (t₀ + (k : ℝ) * h) xk (t₀ + ((k + 1 : ℕ) : ℝ) * h) := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih =>
    change dlt.eval (t₀ + (k : ℝ) * h) (dlt.rollout t₀ h x₀ k) (t₀ + ((k + 1 : ℕ) : ℝ) * h) =
      dlt.eval (t₀ + (k : ℝ) * h)
        (Nat.rec x₀ (fun k xk ↦ dlt.eval (t₀ + (k : ℝ) * h) xk (t₀ + ((k + 1 : ℕ) : ℝ) * h)) k)
        (t₀ + ((k + 1 : ℕ) : ℝ) * h)
    rw [ih]

/-- At step `0`, recursive rollout returns the initial state `x₀`. -/
@[simp, grind =]
theorem rollout_zero (dlt : DynamicalLatentTwin X Z ℝ) (t₀ h : ℝ) (x₀ : X) :
    dlt.rollout t₀ h x₀ 0 = x₀ := by
  rfl

/-- One-step recurrence for `DynamicalLatentTwin.rollout`. -/
@[simp, grind =]
theorem rollout_succ (dlt : DynamicalLatentTwin X Z ℝ) (t₀ h : ℝ) (x₀ : X) (k : ℕ) :
    dlt.rollout t₀ h x₀ (k + 1) =
      dlt.eval (t₀ + (k : ℝ) * h) (dlt.rollout t₀ h x₀ k) (t₀ + ((k + 1 : ℕ) : ℝ) * h) := by
  rfl

/-- Under `e ∘ d = id` and a latent cocycle law, `k`-step recursive rollout coincides with
single-shot Latent Twin evaluation at `t₀ + k h` for every `k ≥ 1`. -/
theorem rollout_eq_eval_of_cocycle (dlt : DynamicalLatentTwin X Z ℝ)
    (hLatentId : ∀ z : Z, dlt.encode (dlt.decode z) = z)
    (hm : ∀ (z : Z) (t₁ t₂ t₃ : ℝ), dlt.latentMap (dlt.latentMap z t₁ t₂) t₂ t₃ =
      dlt.latentMap z t₁ t₃)
    (t₀ h : ℝ) (x₀ : X) (k : ℕ) :
    dlt.rollout t₀ h x₀ (k + 1) = dlt.eval t₀ x₀ (t₀ + ((k + 1 : ℕ) : ℝ) * h) := by
  induction k with
  | zero =>
    simp [rollout_succ]
  | succ k ih =>
    rw [rollout_succ, ih]
    exact dlt.eval_trans_of_cocycle hLatentId hm t₀ (t₀ + ((k + 1 : ℕ) : ℝ) * h)
      (t₀ + ((k + 2 : ℕ) : ℝ) * h) x₀

/-- Geometric stepwise error accumulation for recursive rollout: if each one-step Latent Twin map
is `L`-Lipschitz (`0 ≤ L`) and incurs local error at most `δ` along the exact trajectory
of `Φ`, then after `k` steps the error is at most `δ ∑_{j < k} L^j`. -/
theorem norm_rollout_sub_flow_le [NormedAddCommGroup X]
    (dlt : DynamicalLatentTwin X Z ℝ) (Φ : ℝ → ℝ → X → X) (t₀ h : ℝ) (x₀ : X)
    {L δ : ℝ} (hL : 0 ≤ L)
    (hFlowInit : Φ t₀ t₀ x₀ = x₀)
    (hFlowStep : ∀ k : ℕ,
      Φ (t₀ + ((k + 1 : ℕ) : ℝ) * h) (t₀ + (k : ℝ) * h) (Φ (t₀ + (k : ℝ) * h) t₀ x₀) =
        Φ (t₀ + ((k + 1 : ℕ) : ℝ) * h) t₀ x₀)
    (hLip : ∀ (k : ℕ) (x y : X),
      ‖dlt.eval (t₀ + (k : ℝ) * h) x (t₀ + ((k + 1 : ℕ) : ℝ) * h) -
        dlt.eval (t₀ + (k : ℝ) * h) y (t₀ + ((k + 1 : ℕ) : ℝ) * h)‖ ≤ L * ‖x - y‖)
    (hLocal : ∀ k : ℕ,
      ‖dlt.eval (t₀ + (k : ℝ) * h) (Φ (t₀ + (k : ℝ) * h) t₀ x₀) (t₀ + ((k + 1 : ℕ) : ℝ) * h) -
        Φ (t₀ + ((k + 1 : ℕ) : ℝ) * h) (t₀ + (k : ℝ) * h) (Φ (t₀ + (k : ℝ) * h) t₀ x₀)‖ ≤ δ)
    (k : ℕ) :
    ‖dlt.rollout t₀ h x₀ k - Φ (t₀ + (k : ℝ) * h) t₀ x₀‖ ≤
      δ * ∑ j ∈ Finset.range k, L ^ j := by
  induction k with
  | zero =>
    simp [hFlowInit]
  | succ k ih =>
    let tk := t₀ + (k : ℝ) * h
    let tk1 := t₀ + ((k + 1 : ℕ) : ℝ) * h
    let xk_true := Φ tk t₀ x₀
    let xk1_true := Φ tk1 t₀ x₀
    have hstep_eq : Φ tk1 tk xk_true = xk1_true := hFlowStep k
    have htri : ‖dlt.eval tk (dlt.rollout t₀ h x₀ k) tk1 - xk1_true‖ ≤
        ‖dlt.eval tk (dlt.rollout t₀ h x₀ k) tk1 - dlt.eval tk xk_true tk1‖ +
          ‖dlt.eval tk xk_true tk1 - Φ tk1 tk xk_true‖ := by
      rw [hstep_eq]
      exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    have h1 : ‖dlt.eval tk (dlt.rollout t₀ h x₀ k) tk1 - dlt.eval tk xk_true tk1‖ ≤
        L * ‖dlt.rollout t₀ h x₀ k - xk_true‖ :=
      hLip k (dlt.rollout t₀ h x₀ k) xk_true
    have h2 : ‖dlt.eval tk xk_true tk1 - Φ tk1 tk xk_true‖ ≤ δ := hLocal k
    have hsum_range : ∑ j ∈ Finset.range (k + 1), L ^ j =
        1 + L * ∑ j ∈ Finset.range k, L ^ j := by
      rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum]
      simp [pow_succ', add_comm]
    rw [rollout_succ]
    change ‖dlt.eval tk (dlt.rollout t₀ h x₀ k) tk1 - xk1_true‖ ≤
      δ * ∑ j ∈ Finset.range (k + 1), L ^ j
    calc
      ‖dlt.eval tk (dlt.rollout t₀ h x₀ k) tk1 - xk1_true‖ ≤
          ‖dlt.eval tk (dlt.rollout t₀ h x₀ k) tk1 - dlt.eval tk xk_true tk1‖ +
            ‖dlt.eval tk xk_true tk1 - Φ tk1 tk xk_true‖ := htri
      _ ≤ L * ‖dlt.rollout t₀ h x₀ k - xk_true‖ + δ := add_le_add h1 h2
      _ ≤ L * (δ * ∑ j ∈ Finset.range k, L ^ j) + δ := by
        gcongr
      _ = δ * (1 + L * ∑ j ∈ Finset.range k, L ^ j) := by ring
      _ = δ * ∑ j ∈ Finset.range (k + 1), L ^ j := by rw [hsum_range]

/-- When the one-step Lipschitz constant satisfies `L ≤ 1`, recursive rollout error grows at most
linearly in the number of steps `k`. -/
theorem norm_rollout_sub_flow_le_mul_of_le_one [NormedAddCommGroup X]
    (dlt : DynamicalLatentTwin X Z ℝ) (Φ : ℝ → ℝ → X → X) (t₀ h : ℝ) (x₀ : X)
    {L δ : ℝ} (hL0 : 0 ≤ L) (hL1 : L ≤ 1) (hδ : 0 ≤ δ)
    (hFlowInit : Φ t₀ t₀ x₀ = x₀)
    (hFlowStep : ∀ k : ℕ,
      Φ (t₀ + ((k + 1 : ℕ) : ℝ) * h) (t₀ + (k : ℝ) * h) (Φ (t₀ + (k : ℝ) * h) t₀ x₀) =
        Φ (t₀ + ((k + 1 : ℕ) : ℝ) * h) t₀ x₀)
    (hLip : ∀ (k : ℕ) (x y : X),
      ‖dlt.eval (t₀ + (k : ℝ) * h) x (t₀ + ((k + 1 : ℕ) : ℝ) * h) -
        dlt.eval (t₀ + (k : ℝ) * h) y (t₀ + ((k + 1 : ℕ) : ℝ) * h)‖ ≤ L * ‖x - y‖)
    (hLocal : ∀ k : ℕ,
      ‖dlt.eval (t₀ + (k : ℝ) * h) (Φ (t₀ + (k : ℝ) * h) t₀ x₀) (t₀ + ((k + 1 : ℕ) : ℝ) * h) -
        Φ (t₀ + ((k + 1 : ℕ) : ℝ) * h) (t₀ + (k : ℝ) * h) (Φ (t₀ + (k : ℝ) * h) t₀ x₀)‖ ≤ δ)
    (k : ℕ) :
    ‖dlt.rollout t₀ h x₀ k - Φ (t₀ + (k : ℝ) * h) t₀ x₀‖ ≤ (k : ℝ) * δ := by
  have hsum : ∑ j ∈ Finset.range k, L ^ j ≤ (k : ℝ) := by
    calc
      ∑ j ∈ Finset.range k, L ^ j ≤ ∑ _j ∈ Finset.range k, (1 : ℝ) :=
        Finset.sum_le_sum fun j _ ↦ pow_le_one₀ hL0 hL1
      _ = (k : ℝ) := by simp
  calc
    ‖dlt.rollout t₀ h x₀ k - Φ (t₀ + (k : ℝ) * h) t₀ x₀‖ ≤
        δ * ∑ j ∈ Finset.range k, L ^ j :=
      dlt.norm_rollout_sub_flow_le Φ t₀ h x₀ hL0 hFlowInit hFlowStep hLip hLocal k
    _ ≤ δ * (k : ℝ) := mul_le_mul_of_nonneg_left hsum hδ
    _ = (k : ℝ) * δ := mul_comm _ _

end DynamicalLatentTwin

/-! ### 4. Koopman Operator and Koopman Autoencoder Connection -/

/-- The pointwise **Koopman composition operator** `(𝒦 g)(x) := g(Φ(x))` acting on complex
observables `g : X → ℂ`. -/
def koopmanPullback {X : Type*} (Φ : X → X) (g : X → ℂ) : X → ℂ :=
  g ∘ Φ

/-- Definitional unfolding of `koopmanPullback`. -/
theorem koopmanPullback_def {X : Type*} (Φ : X → X) (g : X → ℂ) :
    koopmanPullback Φ g = g ∘ Φ := by
  rfl

/-- Pointwise evaluation of `koopmanPullback`. -/
@[simp, grind =]
theorem koopmanPullback_apply {X : Type*} (Φ : X → X) (g : X → ℂ) (x : X) :
    koopmanPullback Φ g x = g (Φ x) := by
  rfl

/-- Linearity of `koopmanPullback` with respect to addition of observables. -/
theorem koopmanPullback_add {X : Type*} (Φ : X → X) (g₁ g₂ : X → ℂ) :
    koopmanPullback Φ (g₁ + g₂) = koopmanPullback Φ g₁ + koopmanPullback Φ g₂ := by
  rfl

/-- Linearity of `koopmanPullback` with respect to scalar multiplication of observables. -/
theorem koopmanPullback_smul {X : Type*} (Φ : X → X) (c : ℂ) (g : X → ℂ) :
    koopmanPullback Φ (c • g) = c • koopmanPullback Φ g := by
  rfl

/-- The Koopman operator of the identity map is the identity on observables. -/
@[simp, grind =]
theorem koopmanPullback_id {X : Type*} (g : X → ℂ) :
    koopmanPullback (id : X → X) g = g := by
  rfl

/-- Contravariant compositionality `𝒦_{Φ₂ ∘ Φ₁} = 𝒦_{Φ₁} ∘ 𝒦_{Φ₂}`. -/
theorem koopmanPullback_comp {X : Type*} (Φ₁ Φ₂ : X → X) (g : X → ℂ) :
    koopmanPullback (Φ₂ ∘ Φ₁) g = koopmanPullback Φ₁ (koopmanPullback Φ₂ g) := by
  rfl

/-- **Koopman autoencoder intertwining**: if an encoder `e : X → Z` intertwines the state-space
dynamics `Φ : X → X` with a latent evolution `K : Z → Z` (`e ∘ Φ = K ∘ e`), then the state-space
Koopman operator `koopmanPullback Φ` acts on encoded observables `h ∘ e` via `koopmanPullback K`. -/
theorem koopmanPullback_comp_encode_eq_of_intertwine {X Z : Type*}
    (Φ : X → X) (K : Z → Z) (e : X → Z) (hInter : e ∘ Φ = K ∘ e) (h : Z → ℂ) :
    koopmanPullback Φ (h ∘ e) = koopmanPullback K h ∘ e := by
  ext x
  exact congrArg h (congrFun hInter x)

/-- Almost-everywhere agreement between `MeasureTheory.koopmanL2` on `Lp ℂ 2 μ` and
`koopmanPullback` on representatives for a measure-preserving map `Φ : X → X`. -/
theorem coeFn_koopmanL2_eq_koopmanPullback {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (Φ : X → X) (hΦ : MeasurePreserving Φ μ μ) (φ : Lp ℂ 2 μ) :
    ⇑(MeasureTheory.koopmanL2 Φ hΦ φ) =ᵐ[μ] koopmanPullback Φ ⇑φ :=
  MeasureTheory.coeFn_koopmanL2 Φ hΦ φ

/-! ### 5. Bayes and Empirical Training Objectives -/

section TrainingObjectives

variable {X Z 𝒯 : Type*}

/-- Empirical risk objective over `J` paired time-state samples
`{(t_1^j, x_1^j), (t_2^j, x_2^j)}_{j=1}^J`:
`J⁻¹ ∑_j (ℒ(Λ(x_1^j), x_1^j) + ℒ(Ψ^{(t_1^j, x_1^j)}(t_2^j), x_2^j))`. -/
noncomputable def empiricalRisk (loss : X → X → ℝ) (dlt : DynamicalLatentTwin X Z 𝒯) {J : ℕ}
    (samples : Fin J → (𝒯 × X) × (𝒯 × X)) : ℝ :=
  (J : ℝ)⁻¹ * ∑ j : Fin J,
    (loss (dlt.autoencoder (samples j).1.2) (samples j).1.2 +
      loss (dlt.eval (samples j).1.1 (samples j).1.2 (samples j).2.1) (samples j).2.2)

/-- Definitional unfolding of `empiricalRisk`. -/
theorem empiricalRisk_def (loss : X → X → ℝ) (dlt : DynamicalLatentTwin X Z 𝒯) {J : ℕ}
    (samples : Fin J → (𝒯 × X) × (𝒯 × X)) :
    empiricalRisk loss dlt samples =
      (J : ℝ)⁻¹ * ∑ j : Fin J,
        (loss (dlt.autoencoder (samples j).1.2) (samples j).1.2 +
          loss (dlt.eval (samples j).1.1 (samples j).1.2 (samples j).2.1) (samples j).2.2) := by rfl

/-- Nonnegativity of `empiricalRisk` whenever the loss function `loss` is nonnegative. -/
theorem empiricalRisk_nonneg {loss : X → X → ℝ} (hloss : ∀ u v, 0 ≤ loss u v)
    (dlt : DynamicalLatentTwin X Z 𝒯) {J : ℕ}
    (samples : Fin J → (𝒯 × X) × (𝒯 × X)) :
    0 ≤ empiricalRisk loss dlt samples := by
  rw [empiricalRisk_def]
  exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg J))
    (Finset.sum_nonneg fun j _ ↦ add_nonneg (hloss _ _) (hloss _ _))

/-- Sample-wise reconstruction and prediction loss bounds `C_AE` and `C_pred` over a nonempty
sample (`J ≥ 1`, `[NeZero J]`) imply `empiricalRisk loss dlt samples ≤ C_AE + C_pred`. -/
theorem empiricalRisk_le {loss : X → X → ℝ} (dlt : DynamicalLatentTwin X Z 𝒯) {J : ℕ} [NeZero J]
    (samples : Fin J → (𝒯 × X) × (𝒯 × X)) {C_AE C_pred : ℝ}
    (hbnd : ∀ j : Fin J,
      loss (dlt.autoencoder (samples j).1.2) (samples j).1.2 +
        loss (dlt.eval (samples j).1.1 (samples j).1.2 (samples j).2.1) (samples j).2.2 ≤
          C_AE + C_pred) :
    empiricalRisk loss dlt samples ≤ C_AE + C_pred := by
  rw [empiricalRisk_def]
  have hsum : ∑ j : Fin J,
      (loss (dlt.autoencoder (samples j).1.2) (samples j).1.2 +
        loss (dlt.eval (samples j).1.1 (samples j).1.2 (samples j).2.1) (samples j).2.2) ≤
      (J : ℝ) * (C_AE + C_pred) := by
    calc
      ∑ j : Fin J,
          (loss (dlt.autoencoder (samples j).1.2) (samples j).1.2 +
            loss (dlt.eval (samples j).1.1 (samples j).1.2 (samples j).2.1) (samples j).2.2) ≤
          ∑ _j : Fin J, (C_AE + C_pred) := Finset.sum_le_sum fun j _ ↦ hbnd j
      _ = (J : ℝ) * (C_AE + C_pred) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc
    (J : ℝ)⁻¹ * ∑ j : Fin J,
        (loss (dlt.autoencoder (samples j).1.2) (samples j).1.2 +
          loss (dlt.eval (samples j).1.1 (samples j).1.2 (samples j).2.1) (samples j).2.2) ≤
        (J : ℝ)⁻¹ * ((J : ℝ) * (C_AE + C_pred)) :=
      mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 (Nat.cast_nonneg J))
    _ = ((J : ℝ)⁻¹ * (J : ℝ)) * (C_AE + C_pred) := by ring
    _ = C_AE + C_pred := by
      rw [inv_mul_cancel₀ (Nat.cast_ne_zero.2 (NeZero.ne J)), one_mul]

/-- Zero-loss global optimality of `empiricalRisk` on exact flow pairs
`x_2^j = Φ(t_2^j, t_1^j, x_1^j)` when `d ∘ e = id`, `m = m^*`, and `loss u u = 0`. -/
theorem empiricalRisk_eq_zero_of_exact {loss : X → X → ℝ} (hzero : ∀ u, loss u u = 0)
    (dlt : DynamicalLatentTwin X Z 𝒯) (Φ : 𝒯 → 𝒯 → X → X)
    (hAE : ∀ x : X, dlt.autoencoder x = x)
    (hm : dlt.latentMap = dlt.exactLatentFlow Φ) {J : ℕ}
    (samples : Fin J → (𝒯 × X) × (𝒯 × X))
    (hData : ∀ j : Fin J, (samples j).2.2 = Φ (samples j).2.1 (samples j).1.1 (samples j).1.2) :
    empiricalRisk loss dlt samples = 0 := by
  rw [empiricalRisk_def]
  have hsum : ∑ j : Fin J,
      (loss (dlt.autoencoder (samples j).1.2) (samples j).1.2 +
        loss (dlt.eval (samples j).1.1 (samples j).1.2 (samples j).2.1) (samples j).2.2) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [hAE, hzero, dlt.eval_eq_of_exact Φ hAE hm, ← hData j, hzero, add_zero]
  rw [hsum, mul_zero]

/-- Population Bayes risk objective with respect to a joint measure `μ` over time-state pairs
`((t₁, x₁), (t₂, x₂))`: `∫ (ℒ(Λ(x₁), x₁) + ℒ(Ψ^{(t₁, x₁)}(t₂), x₂)) dμ`. -/
noncomputable def bayesRisk [MeasurableSpace 𝒯] [MeasurableSpace X]
    (loss : X → X → ℝ) (dlt : DynamicalLatentTwin X Z 𝒯)
    (μ : Measure ((𝒯 × X) × (𝒯 × X))) : ℝ :=
  ∫ p, (loss (dlt.autoencoder p.1.2) p.1.2 +
    loss (dlt.eval p.1.1 p.1.2 p.2.1) p.2.2) ∂μ

/-- Definitional unfolding of `bayesRisk`. -/
theorem bayesRisk_def [MeasurableSpace 𝒯] [MeasurableSpace X]
    (loss : X → X → ℝ) (dlt : DynamicalLatentTwin X Z 𝒯)
    (μ : Measure ((𝒯 × X) × (𝒯 × X))) :
    bayesRisk loss dlt μ =
      ∫ p, (loss (dlt.autoencoder p.1.2) p.1.2 +
        loss (dlt.eval p.1.1 p.1.2 p.2.1) p.2.2) ∂μ := by rfl

/-- Nonnegativity of `bayesRisk` whenever the loss function `loss` is nonnegative. -/
theorem bayesRisk_nonneg [MeasurableSpace 𝒯] [MeasurableSpace X]
    {loss : X → X → ℝ} (hloss : ∀ u v, 0 ≤ loss u v)
    (dlt : DynamicalLatentTwin X Z 𝒯) (μ : Measure ((𝒯 × X) × (𝒯 × X))) :
    0 ≤ bayesRisk loss dlt μ := by
  rw [bayesRisk_def]
  exact integral_nonneg fun p ↦ add_nonneg (hloss _ _) (hloss _ _)

/-- Under integrability of the combined loss with respect to a probability measure `μ`, almost-sure
pointwise reconstruction and prediction loss bounds `C_AE` and `C_pred` imply
`bayesRisk loss dlt μ ≤ C_AE + C_pred`. -/
theorem bayesRisk_le [MeasurableSpace 𝒯] [MeasurableSpace X]
    {loss : X → X → ℝ} (dlt : DynamicalLatentTwin X Z 𝒯)
    (μ : Measure ((𝒯 × X) × (𝒯 × X))) [IsProbabilityMeasure μ] {C_AE C_pred : ℝ}
    (hint : Integrable
      (fun p : (𝒯 × X) × (𝒯 × X) ↦
        loss (dlt.autoencoder p.1.2) p.1.2 + loss (dlt.eval p.1.1 p.1.2 p.2.1) p.2.2) μ)
    (hbnd : ∀ᵐ p ∂μ,
      loss (dlt.autoencoder p.1.2) p.1.2 + loss (dlt.eval p.1.1 p.1.2 p.2.1) p.2.2 ≤
        C_AE + C_pred) :
    bayesRisk loss dlt μ ≤ C_AE + C_pred := by
  rw [bayesRisk_def]
  simpa [measureReal_def] using integral_mono_ae hint (integrable_const (C_AE + C_pred)) hbnd

/-- Zero-loss global optimality of `bayesRisk` when `μ` is supported on exact flow pairs,
`d ∘ e = id`, `m = m^*`, and `loss u u = 0`. -/
theorem bayesRisk_eq_zero_of_exact [MeasurableSpace 𝒯] [MeasurableSpace X]
    {loss : X → X → ℝ} (hzero : ∀ u, loss u u = 0)
    (dlt : DynamicalLatentTwin X Z 𝒯) (Φ : 𝒯 → 𝒯 → X → X)
    (hAE : ∀ x : X, dlt.autoencoder x = x)
    (hm : dlt.latentMap = dlt.exactLatentFlow Φ)
    (μ : Measure ((𝒯 × X) × (𝒯 × X)))
    (hSupp : ∀ᵐ p ∂μ, p.2.2 = Φ p.2.1 p.1.1 p.1.2) :
    bayesRisk loss dlt μ = 0 := by
  rw [bayesRisk_def]
  have hae : (fun p : (𝒯 × X) × (𝒯 × X) ↦
      loss (dlt.autoencoder p.1.2) p.1.2 + loss (dlt.eval p.1.1 p.1.2 p.2.1) p.2.2) =ᵐ[μ] 0 := by
    filter_upwards [hSupp] with p hp
    simp only [Pi.zero_apply]
    rw [hAE, hzero, dlt.eval_eq_of_exact Φ hAE hm, ← hp, hzero, add_zero]
  rw [integral_congr_ae hae]
  simp only [Pi.zero_apply, integral_zero]

/-- `bayesRisk` integrated against the canonical `TauCeti.Probability.empiricalFiniteMeasure`
of a sample equals `empiricalRisk`. -/
theorem bayesRisk_empiricalFiniteMeasure [MeasurableSpace 𝒯] [MeasurableSpace X]
    [MeasurableSingletonClass 𝒯] [MeasurableSingletonClass X]
    (loss : X → X → ℝ) (dlt : DynamicalLatentTwin X Z 𝒯) {J : ℕ}
    (samples : Fin J → (𝒯 × X) × (𝒯 × X)) :
    bayesRisk loss dlt
      (TauCeti.Probability.empiricalFiniteMeasure samples : Measure ((𝒯 × X) × (𝒯 × X))) =
      empiricalRisk loss dlt samples := by
  rw [bayesRisk_def, empiricalRisk_def,
    TauCeti.Probability.integral_empiricalFiniteMeasure_of_measurableSingletonClass]
  simp [Fintype.card_fin]

/-- For a nonempty dataset (`[NeZero J]`), `bayesRisk` integrated against the canonical empirical
probability measure `TauCeti.Probability.empiricalMeasureOfFintype samples` equals
`empiricalRisk`. -/
theorem bayesRisk_empiricalMeasureOfFintype [MeasurableSpace 𝒯] [MeasurableSpace X]
    [MeasurableSingletonClass 𝒯] [MeasurableSingletonClass X]
    (loss : X → X → ℝ) (dlt : DynamicalLatentTwin X Z 𝒯) {J : ℕ} [NeZero J]
    (samples : Fin J → (𝒯 × X) × (𝒯 × X)) :
    bayesRisk loss dlt
      (TauCeti.Probability.empiricalMeasureOfFintype samples : Measure ((𝒯 × X) × (𝒯 × X))) =
      empiricalRisk loss dlt samples := by
  have hcoe :
      (TauCeti.Probability.empiricalMeasureOfFintype samples : Measure ((𝒯 × X) × (𝒯 × X))) =
      (TauCeti.Probability.empiricalFiniteMeasure samples : Measure ((𝒯 × X) × (𝒯 × X))) := by
    rw [TauCeti.Probability.empiricalMeasureOfFintype_toMeasure,
      TauCeti.Probability.empiricalFiniteMeasure_toMeasure]
  rw [hcoe, bayesRisk_empiricalFiniteMeasure]

end TrainingObjectives

/-! ### 6. Intended-Domain Non-Vacuity Witness -/

/-- Concrete nontrivial `DynamicalLatentTwin` on `EuclideanSpace ℝ (Fin 2)` with 1D latent space
`EuclideanSpace ℝ (Fin 1)`, encoding the first coordinate, evolving via cosine phase flow
`z ↦ cos(t₂ - t₁) z`, and decoding back to the first coordinate axis. -/
noncomputable def cosProjectionLatentTwin :
    DynamicalLatentTwin (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 1)) ℝ where
  encode x := WithLp.toLp 2 fun _ : Fin 1 ↦ x.ofLp 0
  decode z := WithLp.toLp 2 ![z.ofLp 0, 0]
  latentMap z t₁ t₂ := WithLp.toLp 2 fun _ : Fin 1 ↦ Real.cos (t₂ - t₁) * z.ofLp 0

/-- `cosProjectionLatentTwin` satisfies `e ∘ d = id` on the 1D latent space and acts nontrivially on
`(1, 0) ∈ EuclideanSpace ℝ (Fin 2)`. -/
theorem cosProjectionLatentTwin_witness :
    (∀ z : EuclideanSpace ℝ (Fin 1),
      cosProjectionLatentTwin.encode (cosProjectionLatentTwin.decode z) = z) ∧
    (∀ x : EuclideanSpace ℝ (Fin 2),
      cosProjectionLatentTwin.autoencoder x = WithLp.toLp 2 ![x.ofLp 0, 0]) ∧
    cosProjectionLatentTwin.eval 0 (WithLp.toLp 2 ![1, 0]) Real.pi =
      WithLp.toLp 2 ![-1, 0] := by
  refine ⟨fun z ↦ ?_, fun x ↦ ?_, ?_⟩
  · ext i
    fin_cases i
    rfl
  · ext i
    fin_cases i <;> rfl
  · ext i
    fin_cases i
    · simp [cosProjectionLatentTwin]
    · simp [cosProjectionLatentTwin]

end Papers.arxiv_2509_20615
