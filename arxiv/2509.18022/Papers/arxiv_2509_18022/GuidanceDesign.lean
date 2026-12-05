module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sabyasachi Mondal, Bhaskar Biswas, and Venkatraman Renganathan, "Cooperative missile guidance
design using Distributed Nonlinear Dynamic Inversion", arXiv:2509.18022 (v1),
https://arxiv.org/abs/2509.18022v1. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2509_18022/README.md. -/

public import Papers.arxiv_2509_18022.ConsensusConvergence
public import Papers.arxiv_2509_18022.OutputGeometry

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Cooperative Missile Guidance Design and Salvo Synchronization

Formalization of the virtual-leader time-to-go and zero-line-of-sight-rate reference profile,
the cooperative Distributed Nonlinear Dynamic Inversion (DNDI) missile guidance law in rotated
engagement and body tangential/normal acceleration coordinates, fleet-wide guidance solvability,
closed-loop multi-missile error dynamics and quantitative salvo synchronization bounds, and
collision-course simultaneous interception geometry from Sabyasachi Mondal, Bhaskar Biswas, and
Venkatraman Renganathan, *Cooperative missile guidance design using Distributed Nonlinear Dynamic
Inversion* (`arXiv:2509.18022v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2509_18022.initialMeanTimeToGo`,
  `Papers.arxiv_2509_18022.initialMeanTimeToGo_pos`,
  `Papers.arxiv_2509_18022.sum_engagementTimeToGo_sub_initialMeanTimeToGo`,
  `Papers.arxiv_2509_18022.virtualLeaderOutputGeneral`,
  `Papers.arxiv_2509_18022.virtualLeaderOutput`,
  `Papers.arxiv_2509_18022.virtualLeaderOutput_eq_general`,
  `Papers.arxiv_2509_18022.virtualLeaderOutputDeriv`,
  `Papers.arxiv_2509_18022.hasDerivAt_virtualLeaderOutput`,
  `Papers.arxiv_2509_18022.nominalInterceptTime`,
  `Papers.arxiv_2509_18022.nominalInterceptTime_pos`,
  `Papers.arxiv_2509_18022.virtualLeaderOutput_at_nominalInterceptTime`,
  `Papers.arxiv_2509_18022.virtualLeaderOutput_zero_pos_iff`,
  `Papers.arxiv_2509_18022.strictAnti_virtualLeaderOutput_zero`:
  initial fleet-mean time-to-go, general and affine virtual-leader output profiles, leader output
  derivative, and nominal interception time characterization.
- `Papers.arxiv_2509_18022.missileDndiRotatedControl`,
  `Papers.arxiv_2509_18022.missileDndiRotatedControl_zero`,
  `Papers.arxiv_2509_18022.missileDndiRotatedControl_one`,
  `Papers.arxiv_2509_18022.missileDndiBodyAccel`,
  `Papers.arxiv_2509_18022.engagementControlRot_mulVec_missileDndiBodyAccel`,
  `Papers.arxiv_2509_18022.missileDndiBodyAccel_zero`,
  `Papers.arxiv_2509_18022.missileDndiBodyAccel_one`,
  `Papers.arxiv_2509_18022.fleetMissileDndiOutputDeriv`,
  `Papers.arxiv_2509_18022.fleetMissileDndiRotatedControl`,
  `Papers.arxiv_2509_18022.fleetMissileDndiControl_spec`,
  `Papers.arxiv_2509_18022.existsUnique_fleet_missileDndiControl`:
  cooperative missile DNDI guidance commands in rotated and body acceleration coordinates, explicit
  component formulas, and fleet-wide existence and uniqueness of simultaneous output rates and
  guidance inputs.
- `Papers.arxiv_2509_18022.hasDerivAt_missile_consensusTrackingError`,
  `Papers.arxiv_2509_18022.missile_consensusTrackingError_eq_exp_on_Icc`,
  `Papers.arxiv_2509_18022.missile_consensusTrackingError_dotProduct_le_exp_on_Icc`,
  `Papers.arxiv_2509_18022.abs_engagementOutput_sub_virtualLeaderOutput_le_on_Icc`,
  `Papers.arxiv_2509_18022.abs_engagementTimeToGo_sub_le_on_Icc`,
  `Papers.arxiv_2509_18022.abs_losRate_le_on_Icc`,
  `Papers.arxiv_2509_18022.missile_salvo_synchronization_bounds_on_Icc`:
  closed-loop multi-missile consensus error ODE, matrix-exponential representation, quadratic
  exponential decay, and quantitative exponential bounds on time-to-go tracking error and
  line-of-sight rate via the inverse pinned Laplacian.
- `Papers.arxiv_2509_18022.salvo_interception_of_affine_timeToGo_and_zero_losRate`,
  `Papers.arxiv_2509_18022.salvo_interception_of_nominal_timeToGo_and_zero_losRate`:
  constant-bearing collision-course geometry, power-law and affine range decay, and simultaneous
  multi-missile impact at `(xT, zT)` at terminal time `tf`.

## Source correspondence

- Section 3 (`\eqref{yi}`, `\eqref{y}`, and salvo guidance Objectives 1–2) and Section 5 (affine
  virtual-leader schedule):
  `Papers.arxiv_2509_18022.initialMeanTimeToGo`,
  `Papers.arxiv_2509_18022.virtualLeaderOutputGeneral`,
  `Papers.arxiv_2509_18022.virtualLeaderOutput`,
  `Papers.arxiv_2509_18022.virtualLeaderOutputDeriv`,
  `Papers.arxiv_2509_18022.hasDerivAt_virtualLeaderOutput`,
  `Papers.arxiv_2509_18022.nominalInterceptTime`.
- Sections 3, 4, and 5 (`\eqref{cont_cons_di}` specialized to `\eqref{ss1}`–`\eqref{ss4}`,
  `\eqref{tgo}`, `\eqref{tgod}`, and inverse lead-angle rotation):
  `Papers.arxiv_2509_18022.missileDndiRotatedControl`,
  `Papers.arxiv_2509_18022.missileDndiRotatedControl_zero`,
  `Papers.arxiv_2509_18022.missileDndiRotatedControl_one`,
  `Papers.arxiv_2509_18022.missileDndiBodyAccel`,
  `Papers.arxiv_2509_18022.engagementControlRot_mulVec_missileDndiBodyAccel`,
  `Papers.arxiv_2509_18022.fleetMissileDndiOutputDeriv`,
  `Papers.arxiv_2509_18022.fleetMissileDndiRotatedControl`,
  `Papers.arxiv_2509_18022.existsUnique_fleet_missileDndiControl`.
- Sections 4, 5, and 6 (`\eqref{ly4}` closed-loop salvo synchronization of `t_{go,i}` and
  `\dot{\lambda}_i`):
  `Papers.arxiv_2509_18022.hasDerivAt_missile_consensusTrackingError`,
  `Papers.arxiv_2509_18022.missile_consensusTrackingError_eq_exp_on_Icc`,
  `Papers.arxiv_2509_18022.missile_consensusTrackingError_dotProduct_le_exp_on_Icc`,
  `Papers.arxiv_2509_18022.abs_engagementTimeToGo_sub_le_on_Icc`,
  `Papers.arxiv_2509_18022.abs_losRate_le_on_Icc`,
  `Papers.arxiv_2509_18022.missile_salvo_synchronization_bounds_on_Icc`.
- Section 3 (Objectives 1–2) and Section 5 (general-slope and unit-slope simultaneous stationary
  target interception):
  `Papers.arxiv_2509_18022.salvo_interception_of_affine_timeToGo_and_zero_losRate`,
  `Papers.arxiv_2509_18022.salvo_interception_of_nominal_timeToGo_and_zero_losRate`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_18022

open Matrix
open scoped Matrix

/-! ### 1. Virtual-Leader Output Profile and Nominal Interception Time -/

section VirtualLeader

/-- Initial fleet-mean estimated time-to-go
`t_{go,0} = (∑_i t_{go}(X_0(i))) / N` across a finite missile fleet `ι`. -/
def initialMeanTimeToGo {ι : Type*} [Fintype ι] (X0 : ι → Fin 4 → ℝ) : ℝ :=
  (∑ i, engagementTimeToGo (X0 i)) / (Fintype.card ι : ℝ)

theorem initialMeanTimeToGo_def {ι : Type*} [Fintype ι] (X0 : ι → Fin 4 → ℝ) :
    initialMeanTimeToGo X0 =
      (∑ i, engagementTimeToGo (X0 i)) / (Fintype.card ι : ℝ) := by
  rfl

/-- When a nonempty finite missile fleet starts at positive ranges `0 < X0 i 0` with negative
closing range rates `X0 i 1 < 0`, the initial fleet-mean time-to-go is strictly positive. -/
theorem initialMeanTimeToGo_pos {ι : Type*} [Fintype ι] [Nonempty ι]
    {X0 : ι → Fin 4 → ℝ} (hr : ∀ i, 0 < X0 i 0) (hr' : ∀ i, X0 i 1 < 0) :
    0 < initialMeanTimeToGo X0 := by
  rw [initialMeanTimeToGo_def]
  refine div_pos (Finset.sum_pos (fun i _ ↦ ?_) Finset.univ_nonempty)
    (Nat.cast_pos.mpr Fintype.card_pos)
  rw [engagementTimeToGo_def, neg_pos]
  exact div_neg_of_pos_of_neg (hr i) (hr' i)

/-- The initial individual times-to-go have zero total deviation from `initialMeanTimeToGo` on any
nonempty finite fleet. -/
theorem sum_engagementTimeToGo_sub_initialMeanTimeToGo {ι : Type*} [Fintype ι] [Nonempty ι]
    (X0 : ι → Fin 4 → ℝ) :
    ∑ i, (engagementTimeToGo (X0 i) - initialMeanTimeToGo X0) = 0 := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    initialMeanTimeToGo_def, mul_div_cancel₀ _ hcard, sub_self]

/-- General virtual-leader output profile `Y_L(t) = (φ(t, t_{go,0}), 0)` pairing a scalar
time-to-go reference schedule `φ` with zero reference line-of-sight rate. -/
def virtualLeaderOutputGeneral (φ : ℝ → ℝ → ℝ) (tgo0 t : ℝ) : Fin 2 → ℝ :=
  ![φ t tgo0, 0]

theorem virtualLeaderOutputGeneral_def (φ : ℝ → ℝ → ℝ) (tgo0 t : ℝ) :
    virtualLeaderOutputGeneral φ tgo0 t = ![φ t tgo0, 0] := by
  rfl

@[simp, grind =]
theorem virtualLeaderOutputGeneral_zero (φ : ℝ → ℝ → ℝ) (tgo0 t : ℝ) :
    virtualLeaderOutputGeneral φ tgo0 t 0 = φ t tgo0 := by
  rfl

@[simp, grind =]
theorem virtualLeaderOutputGeneral_one (φ : ℝ → ℝ → ℝ) (tgo0 t : ℝ) :
    virtualLeaderOutputGeneral φ tgo0 t 1 = 0 := by
  rfl

/-- Affine virtual-leader output profile `Y_L(t) = (δ t + t_{go,0}, 0)` with constant time-to-go
slope `δ` and initial reference time-to-go `tgo0`. -/
def virtualLeaderOutput (δ tgo0 t : ℝ) : Fin 2 → ℝ :=
  ![δ * t + tgo0, 0]

theorem virtualLeaderOutput_def (δ tgo0 t : ℝ) :
    virtualLeaderOutput δ tgo0 t = ![δ * t + tgo0, 0] := by
  rfl

@[simp, grind =]
theorem virtualLeaderOutput_zero (δ tgo0 t : ℝ) :
    virtualLeaderOutput δ tgo0 t 0 = δ * t + tgo0 := by
  rfl

@[simp, grind =]
theorem virtualLeaderOutput_one (δ tgo0 t : ℝ) :
    virtualLeaderOutput δ tgo0 t 1 = 0 := by
  rfl

/-- `virtualLeaderOutput` specializes `virtualLeaderOutputGeneral` to the affine schedule
`φ(t, t_{go,0}) = δ t + t_{go,0}`. -/
theorem virtualLeaderOutput_eq_general (δ tgo0 t : ℝ) :
    virtualLeaderOutput δ tgo0 t =
      virtualLeaderOutputGeneral (fun s c ↦ δ * s + c) tgo0 t := by
  rfl

/-- Constant time derivative `Y_L'(t) = (δ, 0)` of the affine virtual-leader output profile. -/
def virtualLeaderOutputDeriv (δ : ℝ) : Fin 2 → ℝ :=
  ![δ, 0]

theorem virtualLeaderOutputDeriv_def (δ : ℝ) :
    virtualLeaderOutputDeriv δ = ![δ, 0] := by
  rfl

@[simp, grind =]
theorem virtualLeaderOutputDeriv_zero (δ : ℝ) :
    virtualLeaderOutputDeriv δ 0 = δ := by
  rfl

@[simp, grind =]
theorem virtualLeaderOutputDeriv_one (δ : ℝ) :
    virtualLeaderOutputDeriv δ 1 = 0 := by
  rfl

/-- Time derivative of `virtualLeaderOutput δ tgo0` at any instant `t : ℝ`. -/
theorem hasDerivAt_virtualLeaderOutput (δ tgo0 t : ℝ) :
    HasDerivAt (virtualLeaderOutput δ tgo0) (virtualLeaderOutputDeriv δ) t := by
  rw [hasDerivAt_pi, Fin.forall_fin_two]
  constructor
  · simp only [virtualLeaderOutput_zero, virtualLeaderOutputDeriv_zero]
    simpa using ((hasDerivAt_id t).const_mul δ).add_const tgo0
  · simp only [virtualLeaderOutput_one, virtualLeaderOutputDeriv_one]
    exact hasDerivAt_const t (0 : ℝ)

/-- Nominal interception time `t_f = -(tgo0 / δ)` at which the affine virtual-leader time-to-go
schedule `δ t + tgo0` reaches zero. -/
def nominalInterceptTime (δ tgo0 : ℝ) : ℝ :=
  -(tgo0 / δ)

theorem nominalInterceptTime_def (δ tgo0 : ℝ) :
    nominalInterceptTime δ tgo0 = -(tgo0 / δ) := by
  rfl

@[simp, grind =]
theorem nominalInterceptTime_neg_one (tgo0 : ℝ) :
    nominalInterceptTime (-1) tgo0 = tgo0 := by
  rw [nominalInterceptTime_def]
  ring

/-- For negative slope `δ < 0` and positive initial reference time-to-go `0 < tgo0`, the nominal
interception time is strictly positive. -/
theorem nominalInterceptTime_pos {δ tgo0 : ℝ} (hδ : δ < 0) (htgo0 : 0 < tgo0) :
    0 < nominalInterceptTime δ tgo0 := by
  rw [nominalInterceptTime_def, neg_pos]
  exact div_neg_of_pos_of_neg htgo0 hδ

/-- For any nonzero slope `δ ≠ 0`, the affine virtual-leader output vanishes at
`nominalInterceptTime δ tgo0`. -/
theorem virtualLeaderOutput_at_nominalInterceptTime {δ : ℝ} (hδ : δ ≠ 0) (tgo0 : ℝ) :
    virtualLeaderOutput δ tgo0 (nominalInterceptTime δ tgo0) = 0 := by
  rw [funext_iff, Fin.forall_fin_two]
  simp only [virtualLeaderOutput_zero, virtualLeaderOutput_one, nominalInterceptTime_def,
    Pi.zero_apply, and_true]
  field_simp [hδ]
  ring

/-- For negative slope `δ < 0`, the virtual-leader time-to-go `δ t + tgo0` is strictly positive if
and only if `t < nominalInterceptTime δ tgo0`. -/
theorem virtualLeaderOutput_zero_pos_iff {δ : ℝ} (hδ : δ < 0) (tgo0 t : ℝ) :
    0 < virtualLeaderOutput δ tgo0 t 0 ↔ t < nominalInterceptTime δ tgo0 := by
  rw [virtualLeaderOutput_zero, nominalInterceptTime_def]
  have hpos : 0 < -δ := neg_pos.mpr hδ
  have hmul : (-δ) * (-(tgo0 / δ)) = tgo0 := by field_simp [hδ.ne]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

/-- For negative slope `δ < 0`, the virtual-leader time-to-go trajectory `t ↦ δ t + tgo0` is
strictly antitone on `ℝ`. -/
theorem strictAnti_virtualLeaderOutput_zero {δ : ℝ} (hδ : δ < 0) (tgo0 : ℝ) :
    StrictAnti fun t ↦ virtualLeaderOutput δ tgo0 t 0 := by
  intro t₁ t₂ ht
  simp only [virtualLeaderOutput_zero]
  nlinarith

end VirtualLeader

/-! ### 2. Cooperative Missile DNDI Guidance Law and Fleet Solvability -/

section MissileDndiGuidance

private lemma inv_kroneckerScalarId_add_mulVec {κ : Type*} [Fintype κ] [DecidableEq κ]
    {c₁ c₂ : ℝ} (hc : c₁ + c₂ ≠ 0) (v : κ → ℝ) :
    (kroneckerScalarId κ c₁ + kroneckerScalarId κ c₂)⁻¹ *ᵥ v = (c₁ + c₂)⁻¹ • v := by
  have hinv : (kroneckerScalarId κ c₁ + kroneckerScalarId κ c₂)⁻¹ =
      (c₁ + c₂)⁻¹ • (1 : Matrix κ κ ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [kroneckerScalarId_eq_smul_one, kroneckerScalarId_eq_smul_one, ← add_smul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hc, one_smul]
  rw [hinv, Matrix.smul_mulVec, Matrix.one_mulVec]

/-- Cooperative missile DNDI guidance command `U_i = (u_{i,1}, u_{i,2})` in rotated engagement
coordinates, specializing `dndiControl` to `engagementOutputDrift`,
`engagementOutputInputMatrix`, and `engagementOutput`. -/
def missileDndiRotatedControl {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) (β : ι → ℝ) (K : ι → Matrix (Fin 2) (Fin 2) ℝ)
    (X : ι → Fin 4 → ℝ) (dY : ι → Fin 2 → ℝ) (YL dYL : Fin 2 → ℝ) (i : ι) : Fin 2 → ℝ :=
  dndiControl A β K
    (fun j ↦ engagementOutputDrift (X j))
    (fun j ↦ engagementOutputInputMatrix (X j))
    (fun j ↦ engagementOutput (X j)) dY YL dYL i

theorem missileDndiRotatedControl_def {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) (β : ι → ℝ) (K : ι → Matrix (Fin 2) (Fin 2) ℝ)
    (X : ι → Fin 4 → ℝ) (dY : ι → Fin 2 → ℝ) (YL dYL : Fin 2 → ℝ) (i : ι) :
    missileDndiRotatedControl A β K X dY YL dYL i =
      dndiControl A β K
        (fun j ↦ engagementOutputDrift (X j))
        (fun j ↦ engagementOutputInputMatrix (X j))
        (fun j ↦ engagementOutput (X j)) dY YL dYL i := by
  rfl

/-- Closed-form range-channel rotated DNDI guidance command `u_{i,1}` when `X i 0 ≠ 0`,
`X i 1 ≠ 0`, and `weightedDegree A i + β i ≠ 0`. -/
theorem missileDndiRotatedControl_zero {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} {β : ι → ℝ} {K : ι → Matrix (Fin 2) (Fin 2) ℝ}
    {X : ι → Fin 4 → ℝ} {dY : ι → Fin 2 → ℝ} {YL dYL : Fin 2 → ℝ} {i : ι}
    (hX0 : X i 0 ≠ 0) (hX1 : X i 1 ≠ 0) (hc : weightedDegree A i + β i ≠ 0) :
    missileDndiRotatedControl A β K X dY YL dYL i 0 =
      -((X i 1) ^ 2 / X i 0) *
        (1 - (X i 0) ^ 2 * (X i 3) ^ 2 / (X i 1) ^ 2 +
          ((∑ j, A i j * dY j 0) + β i * dYL 0 -
            (K i *ᵥ consensusTrackingError A β (fun j ↦ engagementOutput (X j)) YL i) 0) /
            (weightedDegree A i + β i)) := by
  rw [missileDndiRotatedControl_def, dndiControl_def, inv_kroneckerScalarId_add_mulVec hc,
    engagementOutputInputMatrix_inv_mulVec hX0 hX1]
  simp only [kroneckerRowId_mulVec_stackVec, kroneckerScalarId_eq_smul_one, Matrix.smul_mulVec,
    Matrix.one_mulVec, Matrix.cons_val_zero, Pi.add_apply, Pi.sub_apply, Pi.neg_apply,
    Pi.smul_apply, Finset.sum_apply, smul_eq_mul, engagementOutputDrift_zero]
  ring

/-- Closed-form line-of-sight-channel rotated DNDI guidance command `u_{i,2}` when `X i 0 ≠ 0`,
`X i 1 ≠ 0`, and `weightedDegree A i + β i ≠ 0`. -/
theorem missileDndiRotatedControl_one {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} {β : ι → ℝ} {K : ι → Matrix (Fin 2) (Fin 2) ℝ}
    {X : ι → Fin 4 → ℝ} {dY : ι → Fin 2 → ℝ} {YL dYL : Fin 2 → ℝ} {i : ι}
    (hX0 : X i 0 ≠ 0) (hX1 : X i 1 ≠ 0) (hc : weightedDegree A i + β i ≠ 0) :
    missileDndiRotatedControl A β K X dY YL dYL i 1 =
      -(X i 0) *
        (2 * X i 1 * X i 3 / X i 0 +
          ((∑ j, A i j * dY j 1) + β i * dYL 1 -
            (K i *ᵥ consensusTrackingError A β (fun j ↦ engagementOutput (X j)) YL i) 1) /
            (weightedDegree A i + β i)) := by
  rw [missileDndiRotatedControl_def, dndiControl_def, inv_kroneckerScalarId_add_mulVec hc,
    engagementOutputInputMatrix_inv_mulVec hX0 hX1]
  simp only [kroneckerRowId_mulVec_stackVec, kroneckerScalarId_eq_smul_one, Matrix.smul_mulVec,
    Matrix.one_mulVec, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.add_apply, Pi.sub_apply,
    Pi.neg_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, engagementOutputDrift_one]
  ring

/-- Cooperative missile DNDI guidance command `(a_{t,i}, a_{n,i})` in physical body tangential and
normal acceleration coordinates, recovered from `missileDndiRotatedControl` via inverse rotation by
the lead angle `γ i - X i 2`. -/
def missileDndiBodyAccel {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) (β : ι → ℝ) (K : ι → Matrix (Fin 2) (Fin 2) ℝ)
    (γ : ι → ℝ) (X : ι → Fin 4 → ℝ) (dY : ι → Fin 2 → ℝ) (YL dYL : Fin 2 → ℝ)
    (i : ι) : Fin 2 → ℝ :=
  (engagementControlRot (γ i - X i 2))⁻¹ *ᵥ missileDndiRotatedControl A β K X dY YL dYL i

theorem missileDndiBodyAccel_def {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) (β : ι → ℝ) (K : ι → Matrix (Fin 2) (Fin 2) ℝ)
    (γ : ι → ℝ) (X : ι → Fin 4 → ℝ) (dY : ι → Fin 2 → ℝ) (YL dYL : Fin 2 → ℝ)
    (i : ι) :
    missileDndiBodyAccel A β K γ X dY YL dYL i =
      (engagementControlRot (γ i - X i 2))⁻¹ *ᵥ
        missileDndiRotatedControl A β K X dY YL dYL i := by
  rfl

/-- Rotating `missileDndiBodyAccel` forward by `engagementControlRot (γ i - X i 2)` recovers
`missileDndiRotatedControl`. -/
@[simp, grind =]
theorem engagementControlRot_mulVec_missileDndiBodyAccel {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) (β : ι → ℝ) (K : ι → Matrix (Fin 2) (Fin 2) ℝ)
    (γ : ι → ℝ) (X : ι → Fin 4 → ℝ) (dY : ι → Fin 2 → ℝ) (YL dYL : Fin 2 → ℝ)
    (i : ι) :
    engagementControlRot (γ i - X i 2) *ᵥ missileDndiBodyAccel A β K γ X dY YL dYL i =
      missileDndiRotatedControl A β K X dY YL dYL i := by
  rw [missileDndiBodyAccel_def, engagementControlRot_inv, Matrix.mulVec_mulVec,
    engagementControlRot_mul_neg, Matrix.one_mulVec]

/-- Explicit tangential acceleration component `a_{t,i}` of `missileDndiBodyAccel`. -/
theorem missileDndiBodyAccel_zero {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) (β : ι → ℝ) (K : ι → Matrix (Fin 2) (Fin 2) ℝ)
    (γ : ι → ℝ) (X : ι → Fin 4 → ℝ) (dY : ι → Fin 2 → ℝ) (YL dYL : Fin 2 → ℝ)
    (i : ι) :
    missileDndiBodyAccel A β K γ X dY YL dYL i 0 =
      Real.cos (γ i - X i 2) * missileDndiRotatedControl A β K X dY YL dYL i 0 +
        Real.sin (γ i - X i 2) * missileDndiRotatedControl A β K X dY YL dYL i 1 := by
  let U := missileDndiRotatedControl A β K X dY YL dYL i
  have hU : U = ![U 0, U 1] := by
    rw [funext_iff, Fin.forall_fin_two]
    exact ⟨rfl, rfl⟩
  rw [missileDndiBodyAccel_def]
  change ((engagementControlRot (γ i - X i 2))⁻¹ *ᵥ U) 0 = _
  rw [hU, engagementControlRot_inv_mulVec]
  rfl

/-- Explicit normal acceleration component `a_{n,i}` of `missileDndiBodyAccel`. -/
theorem missileDndiBodyAccel_one {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) (β : ι → ℝ) (K : ι → Matrix (Fin 2) (Fin 2) ℝ)
    (γ : ι → ℝ) (X : ι → Fin 4 → ℝ) (dY : ι → Fin 2 → ℝ) (YL dYL : Fin 2 → ℝ)
    (i : ι) :
    missileDndiBodyAccel A β K γ X dY YL dYL i 1 =
      -Real.sin (γ i - X i 2) * missileDndiRotatedControl A β K X dY YL dYL i 0 +
        Real.cos (γ i - X i 2) * missileDndiRotatedControl A β K X dY YL dYL i 1 := by
  let U := missileDndiRotatedControl A β K X dY YL dYL i
  have hU : U = ![U 0, U 1] := by
    rw [funext_iff, Fin.forall_fin_two]
    exact ⟨rfl, rfl⟩
  rw [missileDndiBodyAccel_def]
  change ((engagementControlRot (γ i - X i 2))⁻¹ *ᵥ U) 1 = _
  rw [hU, engagementControlRot_inv_mulVec]
  rfl

/-- Closed-form fleet output derivative `dY` induced simultaneously across all missiles by the
coupled cooperative DNDI algebraic loop. -/
def fleetMissileDndiOutputDeriv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (β : ι → ℝ) (K : ι → Matrix (Fin 2) (Fin 2) ℝ)
    (X : ι → Fin 4 → ℝ) (YL dYL : Fin 2 → ℝ) (i : ι) : Fin 2 → ℝ :=
  networkDndiOutputDeriv A β K (fun j ↦ engagementOutput (X j)) YL dYL i

theorem fleetMissileDndiOutputDeriv_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (β : ι → ℝ) (K : ι → Matrix (Fin 2) (Fin 2) ℝ)
    (X : ι → Fin 4 → ℝ) (YL dYL : Fin 2 → ℝ) (i : ι) :
    fleetMissileDndiOutputDeriv A β K X YL dYL i =
      networkDndiOutputDeriv A β K (fun j ↦ engagementOutput (X j)) YL dYL i := by
  rfl

/-- Closed-form decoupled fleet rotated DNDI guidance command `U` across all missiles. -/
def fleetMissileDndiRotatedControl {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (β : ι → ℝ) (K : ι → Matrix (Fin 2) (Fin 2) ℝ)
    (X : ι → Fin 4 → ℝ) (YL dYL : Fin 2 → ℝ) (i : ι) : Fin 2 → ℝ :=
  networkDndiControl A β K
    (fun j ↦ engagementOutputDrift (X j))
    (fun j ↦ engagementOutputInputMatrix (X j))
    (fun j ↦ engagementOutput (X j)) YL dYL i

theorem fleetMissileDndiRotatedControl_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (β : ι → ℝ) (K : ι → Matrix (Fin 2) (Fin 2) ℝ)
    (X : ι → Fin 4 → ℝ) (YL dYL : Fin 2 → ℝ) (i : ι) :
    fleetMissileDndiRotatedControl A β K X YL dYL i =
      networkDndiControl A β K
        (fun j ↦ engagementOutputDrift (X j))
        (fun j ↦ engagementOutputInputMatrix (X j))
        (fun j ↦ engagementOutput (X j)) YL dYL i := by
  rfl

/-- Under connected pinned graph hypotheses and nondegenerate engagement states
`∀ j, X j 0 ≠ 0 ∧ X j 1 ≠ 0`, the explicit fleet pair
`(fleetMissileDndiOutputDeriv, fleetMissileDndiRotatedControl)` satisfies both the missile output
dynamics and the cooperative DNDI guidance law at every missile `i`. -/
theorem fleetMissileDndiControl_spec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {β : ι → ℝ} {K : ι → Matrix (Fin 2) (Fin 2) ℝ}
    {X : ι → Fin 4 → ℝ}
    (hA : IsUndirectedWeightedAdj A) (hconn : (supportGraph A).Connected)
    (hβ_nonneg : ∀ j, 0 ≤ β j) (hβ_pos : ∃ i₀, 0 < β i₀)
    (hX : ∀ j, X j 0 ≠ 0 ∧ X j 1 ≠ 0)
    (YL dYL : Fin 2 → ℝ) (i : ι) :
    fleetMissileDndiOutputDeriv A β K X YL dYL i =
        engagementOutputDrift (X i) +
          engagementOutputInputMatrix (X i) *ᵥ fleetMissileDndiRotatedControl A β K X YL dYL i ∧
      fleetMissileDndiRotatedControl A β K X YL dYL i =
        missileDndiRotatedControl A β K X
          (fleetMissileDndiOutputDeriv A β K X YL dYL) YL dYL i := by
  have hg : ∀ j, IsUnit (engagementOutputInputMatrix (X j)) := fun j ↦
    isUnit_engagementOutputInputMatrix (hX j).1 (hX j).2
  rw [fleetMissileDndiOutputDeriv_def, fleetMissileDndiRotatedControl_def,
    missileDndiRotatedControl_def]
  exact networkDndiControl_spec (K := K) (fY := fun j ↦ engagementOutputDrift (X j))
    hA hconn hβ_nonneg hβ_pos hg (fun j ↦ engagementOutput (X j)) YL dYL i

/-- **Fleet-wide well-posedness of cooperative missile DNDI guidance**: on a connected undirected
weighted communication graph with nonnegative pinning weights and at least one positively pinned
missile, whenever every missile has nonzero range `X i 0 ≠ 0` and nonzero range rate `X i 1 ≠ 0`,
there exists a unique fleet pair `(dY, U)` simultaneously satisfying the missile output dynamics
`dY i = f_Y(X i) + g_Y(X i) U i` and the cooperative DNDI guidance law at every missile `i`. -/
theorem existsUnique_fleet_missileDndiControl {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} {β : ι → ℝ} {K : ι → Matrix (Fin 2) (Fin 2) ℝ}
    {X : ι → Fin 4 → ℝ}
    (hA : IsUndirectedWeightedAdj A) (hconn : (supportGraph A).Connected)
    (hβ_nonneg : ∀ i, 0 ≤ β i) (hβ_pos : ∃ i₀, 0 < β i₀)
    (hX : ∀ i, X i 0 ≠ 0 ∧ X i 1 ≠ 0)
    (YL dYL : Fin 2 → ℝ) :
    ∃! p : (ι → Fin 2 → ℝ) × (ι → Fin 2 → ℝ),
      ∀ i, p.1 i = engagementOutputDrift (X i) + engagementOutputInputMatrix (X i) *ᵥ p.2 i ∧
        p.2 i = missileDndiRotatedControl A β K X p.1 YL dYL i := by
  have hg : ∀ i, IsUnit (engagementOutputInputMatrix (X i)) := fun i ↦
    isUnit_engagementOutputInputMatrix (hX i).1 (hX i).2
  exact existsUnique_network_dndiControl hA hconn hβ_nonneg hβ_pos hg
    (fun i ↦ engagementOutput (X i)) YL dYL

end MissileDndiGuidance

/-! ### 3. Closed-Loop Error Dynamics and Quantitative Salvo Synchronization -/

section ClosedLoopSynchronization

/-- **Closed-loop multi-missile consensus error ODE**: along any fleet engagement trajectory `X`
and rotated control trajectory `U` at time `t` on a connected pinned graph with nondegenerate
states `X j t 0 ≠ 0 ∧ X j t 1 ≠ 0`, if missile `i` applies `missileDndiRotatedControl` against
`virtualLeaderOutput δ tgo0`, then its local output consensus tracking error `E_i` satisfies
`E_i'(t) = -K_i E_i(t)`. -/
theorem hasDerivAt_missile_consensusTrackingError {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} {β : ι → ℝ} {K : ι → Matrix (Fin 2) (Fin 2) ℝ}
    {X : ι → ℝ → Fin 4 → ℝ} {U : ι → ℝ → Fin 2 → ℝ}
    {δ tgo0 t : ℝ} {i : ι}
    (hA : IsUndirectedWeightedAdj A) (hconn : (supportGraph A).Connected)
    (hβ_nonneg : ∀ j, 0 ≤ β j) (hβ_pos : ∃ i₀, 0 < β i₀)
    (hX_ne : ∀ j, X j t 0 ≠ 0 ∧ X j t 1 ≠ 0)
    (hX_deriv : ∀ j, HasDerivAt (X j)
      (engagementDrift (X j t) + engagementInputMatrix (X j t) *ᵥ U j t) t)
    (hU : U i t = missileDndiRotatedControl A β K (fun j ↦ X j t)
      (fun j ↦ engagementOutputDrift (X j t) + engagementOutputInputMatrix (X j t) *ᵥ U j t)
      (virtualLeaderOutput δ tgo0 t) (virtualLeaderOutputDeriv δ) i) :
    HasDerivAt
      (fun s ↦ consensusTrackingError A β
        (fun j ↦ engagementOutput (X j s)) (virtualLeaderOutput δ tgo0 s) i)
      (-(K i *ᵥ consensusTrackingError A β
        (fun j ↦ engagementOutput (X j t)) (virtualLeaderOutput δ tgo0 t) i)) t := by
  have hY : ∀ j, HasDerivAt (fun s ↦ engagementOutput (X j s))
      (engagementOutputDrift (X j t) + engagementOutputInputMatrix (X j t) *ᵥ U j t) t :=
    fun j ↦ hasDerivAt_engagementOutput (hX_deriv j) (hX_ne j).2
  have hYL : HasDerivAt (virtualLeaderOutput δ tgo0) (virtualLeaderOutputDeriv δ) t :=
    hasDerivAt_virtualLeaderOutput δ tgo0 t
  have hg : IsUnit (engagementOutputInputMatrix (X i t)) :=
    isUnit_engagementOutputInputMatrix (hX_ne i).1 (hX_ne i).2
  have hc : weightedDegree A i + β i ≠ 0 :=
    (weightedDegree_add_pinning_pos hA hconn hβ_nonneg hβ_pos i).ne'
  rw [missileDndiRotatedControl_def] at hU
  exact hasDerivAt_consensusTrackingError_of_dndiControl
    (fY := fun j ↦ engagementOutputDrift (X j t))
    (gY := fun j ↦ engagementOutputInputMatrix (X j t))
    (U := fun j ↦ U j t) hY hYL rfl hU hg hc

/-- **Matrix-exponential closed-loop error formula on `[0, T]`**: along any multi-missile
engagement trajectory governed by `missileDndiRotatedControl` on `Set.Icc 0 T` (`0 ≤ T`),
`E_i(t) = exp(-t • K_i) *ᵥ E_i(0)` for all `t ∈ Set.Icc 0 T`. -/
theorem missile_consensusTrackingError_eq_exp_on_Icc {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} {β : ι → ℝ} {K : ι → Matrix (Fin 2) (Fin 2) ℝ}
    {X : ι → ℝ → Fin 4 → ℝ} {U : ι → ℝ → Fin 2 → ℝ}
    {δ tgo0 T : ℝ} {i : ι}
    (hT : 0 ≤ T)
    (hA : IsUndirectedWeightedAdj A) (hconn : (supportGraph A).Connected)
    (hβ_nonneg : ∀ j, 0 ≤ β j) (hβ_pos : ∃ i₀, 0 < β i₀)
    (hX_ne : ∀ t ∈ Set.Icc 0 T, ∀ j, X j t 0 ≠ 0 ∧ X j t 1 ≠ 0)
    (hX_deriv : ∀ t ∈ Set.Icc 0 T, ∀ j, HasDerivAt (X j)
      (engagementDrift (X j t) + engagementInputMatrix (X j t) *ᵥ U j t) t)
    (hU : ∀ t ∈ Set.Icc 0 T, U i t = missileDndiRotatedControl A β K (fun j ↦ X j t)
      (fun j ↦ engagementOutputDrift (X j t) + engagementOutputInputMatrix (X j t) *ᵥ U j t)
      (virtualLeaderOutput δ tgo0 t) (virtualLeaderOutputDeriv δ) i) :
    ∀ t ∈ Set.Icc 0 T,
      consensusTrackingError A β
          (fun j ↦ engagementOutput (X j t)) (virtualLeaderOutput δ tgo0 t) i =
        NormedSpace.exp (-t • K i) *ᵥ
          consensusTrackingError A β
            (fun j ↦ engagementOutput (X j 0)) (virtualLeaderOutput δ tgo0 0) i :=
  eq_exp_neg_smul_mulVec_of_hasDerivAt_on_Icc hT fun t ht ↦
    hasDerivAt_missile_consensusTrackingError hA hconn hβ_nonneg hβ_pos
      (hX_ne t ht) (hX_deriv t ht) (hU t ht)

/-- **Quadratic exponential decay of missile consensus error on `[0, T]`**: if `K i` satisfies the
quadratic lower bound `∀ v, μ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (K i *ᵥ v)`, then along any closed-loop DNDI
engagement on `Set.Icc 0 T` (`0 ≤ T`),
`E_i(t) ⬝ᵥ E_i(t) ≤ exp(-2 μ t) * (E_i(0) ⬝ᵥ E_i(0))` for all `t ∈ Set.Icc 0 T`. -/
theorem missile_consensusTrackingError_dotProduct_le_exp_on_Icc {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} {β : ι → ℝ} {K : ι → Matrix (Fin 2) (Fin 2) ℝ}
    {X : ι → ℝ → Fin 4 → ℝ} {U : ι → ℝ → Fin 2 → ℝ}
    {δ tgo0 μ T : ℝ} {i : ι}
    (hT : 0 ≤ T)
    (hA : IsUndirectedWeightedAdj A) (hconn : (supportGraph A).Connected)
    (hβ_nonneg : ∀ j, 0 ≤ β j) (hβ_pos : ∃ i₀, 0 < β i₀)
    (hK : ∀ v : Fin 2 → ℝ, μ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (K i *ᵥ v))
    (hX_ne : ∀ t ∈ Set.Icc 0 T, ∀ j, X j t 0 ≠ 0 ∧ X j t 1 ≠ 0)
    (hX_deriv : ∀ t ∈ Set.Icc 0 T, ∀ j, HasDerivAt (X j)
      (engagementDrift (X j t) + engagementInputMatrix (X j t) *ᵥ U j t) t)
    (hU : ∀ t ∈ Set.Icc 0 T, U i t = missileDndiRotatedControl A β K (fun j ↦ X j t)
      (fun j ↦ engagementOutputDrift (X j t) + engagementOutputInputMatrix (X j t) *ᵥ U j t)
      (virtualLeaderOutput δ tgo0 t) (virtualLeaderOutputDeriv δ) i) :
    ∀ t ∈ Set.Icc 0 T,
      consensusTrackingError A β
          (fun j ↦ engagementOutput (X j t)) (virtualLeaderOutput δ tgo0 t) i ⬝ᵥ
        consensusTrackingError A β
          (fun j ↦ engagementOutput (X j t)) (virtualLeaderOutput δ tgo0 t) i ≤
        Real.exp (-(2 * μ * t)) *
          (consensusTrackingError A β
              (fun j ↦ engagementOutput (X j 0)) (virtualLeaderOutput δ tgo0 0) i ⬝ᵥ
            consensusTrackingError A β
              (fun j ↦ engagementOutput (X j 0)) (virtualLeaderOutput δ tgo0 0) i) :=
  dotProduct_self_le_exp_of_hasDerivAt_on_Icc hT hK fun t ht ↦
    hasDerivAt_missile_consensusTrackingError hA hconn hβ_nonneg hβ_pos
      (hX_ne t ht) (hX_deriv t ht) (hU t ht)

/-- **Quantitative coordinatewise output tracking bound via `(pinnedLaplacian A β)⁻¹`**: under
uniform gain coercivity `∀ j v, μ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (K j *ᵥ v)` on a connected pinned graph,
every output channel `r : Fin 2` of missile `i` decays toward `virtualLeaderOutput δ tgo0` at rate
`exp(-μ t)` on `Set.Icc 0 T`. -/
theorem abs_engagementOutput_sub_virtualLeaderOutput_le_on_Icc
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {β : ι → ℝ} {K : ι → Matrix (Fin 2) (Fin 2) ℝ}
    {X : ι → ℝ → Fin 4 → ℝ} {U : ι → ℝ → Fin 2 → ℝ}
    {δ tgo0 μ T : ℝ}
    (hT : 0 ≤ T)
    (hA : IsUndirectedWeightedAdj A) (hconn : (supportGraph A).Connected)
    (hβ_nonneg : ∀ j, 0 ≤ β j) (hβ_pos : ∃ i₀, 0 < β i₀)
    (hK : ∀ j (v : Fin 2 → ℝ), μ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (K j *ᵥ v))
    (hX_ne : ∀ t ∈ Set.Icc 0 T, ∀ j, X j t 0 ≠ 0 ∧ X j t 1 ≠ 0)
    (hX_deriv : ∀ t ∈ Set.Icc 0 T, ∀ j, HasDerivAt (X j)
      (engagementDrift (X j t) + engagementInputMatrix (X j t) *ᵥ U j t) t)
    (hU : ∀ t ∈ Set.Icc 0 T, ∀ j, U j t = missileDndiRotatedControl A β K (fun l ↦ X l t)
      (fun l ↦ engagementOutputDrift (X l t) + engagementOutputInputMatrix (X l t) *ᵥ U l t)
      (virtualLeaderOutput δ tgo0 t) (virtualLeaderOutputDeriv δ) j)
    (i : ι) (r : Fin 2) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    |engagementOutput (X i t) r - virtualLeaderOutput δ tgo0 t r| ≤
      ∑ j, |(pinnedLaplacian A β)⁻¹ i j| * Real.exp (-(μ * t)) *
        Real.sqrt
          (consensusTrackingError A β
              (fun l ↦ engagementOutput (X l 0)) (virtualLeaderOutput δ tgo0 0) j ⬝ᵥ
            consensusTrackingError A β
              (fun l ↦ engagementOutput (X l 0)) (virtualLeaderOutput δ tgo0 0) j) := by
  let E : ι → ℝ → Fin 2 → ℝ := fun j s ↦
    consensusTrackingError A β (fun l ↦ engagementOutput (X l s)) (virtualLeaderOutput δ tgo0 s) j
  have hP : IsUnit (pinnedLaplacian A β) := isUnit_pinnedLaplacian hA hconn hβ_nonneg hβ_pos
  have habs : ∀ j, |E j t r| ≤ Real.exp (-(μ * t)) * Real.sqrt (E j 0 ⬝ᵥ E j 0) := fun j ↦ by
    have hdot : E j t ⬝ᵥ E j t ≤ Real.exp (-(2 * μ * t)) * (E j 0 ⬝ᵥ E j 0) :=
      missile_consensusTrackingError_dotProduct_le_exp_on_Icc hT hA hconn hβ_nonneg hβ_pos
        (hK j) hX_ne hX_deriv (fun s hs ↦ hU s hs j) t ht
    have hcoord : (E j t r) ^ 2 ≤ E j t ⬝ᵥ E j t := by
      fin_cases r <;>
        simp only [dotProduct, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
        nlinarith
    have hsqrt := Real.sqrt_le_sqrt (hcoord.trans hdot)
    have hexp_sq : Real.exp (-(2 * μ * t)) = (Real.exp (-(μ * t))) ^ 2 := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (Real.exp_nonneg _), hexp_sq,
      Real.sqrt_sq (Real.exp_nonneg _)] at hsqrt
    exact hsqrt
  have hsub := congrFun
    (sub_leader_eq_inv_pinnedLaplacian_smul hP
      (fun l ↦ engagementOutput (X l t)) (virtualLeaderOutput δ tgo0 t) i) r
  simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hsub
  calc |engagementOutput (X i t) r - virtualLeaderOutput δ tgo0 t r|
      = |∑ j, (pinnedLaplacian A β)⁻¹ i j * E j t r| := by rw [hsub]
    _ ≤ ∑ j, |(pinnedLaplacian A β)⁻¹ i j * E j t r| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, |(pinnedLaplacian A β)⁻¹ i j| * |E j t r| :=
        Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
    _ ≤ ∑ j, |(pinnedLaplacian A β)⁻¹ i j| * Real.exp (-(μ * t)) *
          Real.sqrt (E j 0 ⬝ᵥ E j 0) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (habs j) (abs_nonneg _)

/-- **Quantitative exponential time-to-go tracking bound on `[0, T]`**: under closed-loop DNDI
guidance with uniform gain coercivity `μ`, each missile's time-to-go error
`|engagementTimeToGo (X i t) - (δ * t + tgo0)|` is bounded by the inverse-pinned-Laplacian sum of
initial consensus errors scaled by `exp(-μ t)`. -/
theorem abs_engagementTimeToGo_sub_le_on_Icc
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {β : ι → ℝ} {K : ι → Matrix (Fin 2) (Fin 2) ℝ}
    {X : ι → ℝ → Fin 4 → ℝ} {U : ι → ℝ → Fin 2 → ℝ}
    {δ tgo0 μ T : ℝ}
    (hT : 0 ≤ T)
    (hA : IsUndirectedWeightedAdj A) (hconn : (supportGraph A).Connected)
    (hβ_nonneg : ∀ j, 0 ≤ β j) (hβ_pos : ∃ i₀, 0 < β i₀)
    (hK : ∀ j (v : Fin 2 → ℝ), μ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (K j *ᵥ v))
    (hX_ne : ∀ t ∈ Set.Icc 0 T, ∀ j, X j t 0 ≠ 0 ∧ X j t 1 ≠ 0)
    (hX_deriv : ∀ t ∈ Set.Icc 0 T, ∀ j, HasDerivAt (X j)
      (engagementDrift (X j t) + engagementInputMatrix (X j t) *ᵥ U j t) t)
    (hU : ∀ t ∈ Set.Icc 0 T, ∀ j, U j t = missileDndiRotatedControl A β K (fun l ↦ X l t)
      (fun l ↦ engagementOutputDrift (X l t) + engagementOutputInputMatrix (X l t) *ᵥ U l t)
      (virtualLeaderOutput δ tgo0 t) (virtualLeaderOutputDeriv δ) j)
    (i : ι) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    |engagementTimeToGo (X i t) - (δ * t + tgo0)| ≤
      ∑ j, |(pinnedLaplacian A β)⁻¹ i j| * Real.exp (-(μ * t)) *
        Real.sqrt
          (consensusTrackingError A β
              (fun l ↦ engagementOutput (X l 0)) (virtualLeaderOutput δ tgo0 0) j ⬝ᵥ
            consensusTrackingError A β
              (fun l ↦ engagementOutput (X l 0)) (virtualLeaderOutput δ tgo0 0) j) := by
  simpa only [engagementOutput_zero, virtualLeaderOutput_zero] using
    abs_engagementOutput_sub_virtualLeaderOutput_le_on_Icc hT hA hconn hβ_nonneg hβ_pos hK
      hX_ne hX_deriv hU i 0 ht

/-- **Quantitative exponential line-of-sight-rate bound on `[0, T]`**: under closed-loop DNDI
guidance with uniform gain coercivity `μ`, each missile's line-of-sight rate `|X i t 3|` is bounded
by the inverse-pinned-Laplacian sum of initial consensus errors scaled by `exp(-μ t)`. -/
theorem abs_losRate_le_on_Icc
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {β : ι → ℝ} {K : ι → Matrix (Fin 2) (Fin 2) ℝ}
    {X : ι → ℝ → Fin 4 → ℝ} {U : ι → ℝ → Fin 2 → ℝ}
    {δ tgo0 μ T : ℝ}
    (hT : 0 ≤ T)
    (hA : IsUndirectedWeightedAdj A) (hconn : (supportGraph A).Connected)
    (hβ_nonneg : ∀ j, 0 ≤ β j) (hβ_pos : ∃ i₀, 0 < β i₀)
    (hK : ∀ j (v : Fin 2 → ℝ), μ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (K j *ᵥ v))
    (hX_ne : ∀ t ∈ Set.Icc 0 T, ∀ j, X j t 0 ≠ 0 ∧ X j t 1 ≠ 0)
    (hX_deriv : ∀ t ∈ Set.Icc 0 T, ∀ j, HasDerivAt (X j)
      (engagementDrift (X j t) + engagementInputMatrix (X j t) *ᵥ U j t) t)
    (hU : ∀ t ∈ Set.Icc 0 T, ∀ j, U j t = missileDndiRotatedControl A β K (fun l ↦ X l t)
      (fun l ↦ engagementOutputDrift (X l t) + engagementOutputInputMatrix (X l t) *ᵥ U l t)
      (virtualLeaderOutput δ tgo0 t) (virtualLeaderOutputDeriv δ) j)
    (i : ι) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    |X i t 3| ≤
      ∑ j, |(pinnedLaplacian A β)⁻¹ i j| * Real.exp (-(μ * t)) *
        Real.sqrt
          (consensusTrackingError A β
              (fun l ↦ engagementOutput (X l 0)) (virtualLeaderOutput δ tgo0 0) j ⬝ᵥ
            consensusTrackingError A β
              (fun l ↦ engagementOutput (X l 0)) (virtualLeaderOutput δ tgo0 0) j) := by
  simpa only [engagementOutput_one, virtualLeaderOutput_one, sub_zero] using
    abs_engagementOutput_sub_virtualLeaderOutput_le_on_Icc hT hA hconn hβ_nonneg hβ_pos hK
      hX_ne hX_deriv hU i 1 ht

/-- **Joint quantitative salvo synchronization bounds on `[0, T]`**: simultaneous exponential
bounds on both `|engagementTimeToGo (X i t) - (δ * t + tgo0)|` and `|X i t 3|` for every missile
`i` along a closed-loop DNDI engagement. -/
theorem missile_salvo_synchronization_bounds_on_Icc
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {β : ι → ℝ} {K : ι → Matrix (Fin 2) (Fin 2) ℝ}
    {X : ι → ℝ → Fin 4 → ℝ} {U : ι → ℝ → Fin 2 → ℝ}
    {δ tgo0 μ T : ℝ}
    (hT : 0 ≤ T)
    (hA : IsUndirectedWeightedAdj A) (hconn : (supportGraph A).Connected)
    (hβ_nonneg : ∀ j, 0 ≤ β j) (hβ_pos : ∃ i₀, 0 < β i₀)
    (hK : ∀ j (v : Fin 2 → ℝ), μ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (K j *ᵥ v))
    (hX_ne : ∀ t ∈ Set.Icc 0 T, ∀ j, X j t 0 ≠ 0 ∧ X j t 1 ≠ 0)
    (hX_deriv : ∀ t ∈ Set.Icc 0 T, ∀ j, HasDerivAt (X j)
      (engagementDrift (X j t) + engagementInputMatrix (X j t) *ᵥ U j t) t)
    (hU : ∀ t ∈ Set.Icc 0 T, ∀ j, U j t = missileDndiRotatedControl A β K (fun l ↦ X l t)
      (fun l ↦ engagementOutputDrift (X l t) + engagementOutputInputMatrix (X l t) *ᵥ U l t)
      (virtualLeaderOutput δ tgo0 t) (virtualLeaderOutputDeriv δ) j)
    (i : ι) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    |engagementTimeToGo (X i t) - (δ * t + tgo0)| ≤
        ∑ j, |(pinnedLaplacian A β)⁻¹ i j| * Real.exp (-(μ * t)) *
          Real.sqrt
            (consensusTrackingError A β
                (fun l ↦ engagementOutput (X l 0)) (virtualLeaderOutput δ tgo0 0) j ⬝ᵥ
              consensusTrackingError A β
                (fun l ↦ engagementOutput (X l 0)) (virtualLeaderOutput δ tgo0 0) j) ∧
      |X i t 3| ≤
        ∑ j, |(pinnedLaplacian A β)⁻¹ i j| * Real.exp (-(μ * t)) *
          Real.sqrt
            (consensusTrackingError A β
                (fun l ↦ engagementOutput (X l 0)) (virtualLeaderOutput δ tgo0 0) j ⬝ᵥ
              consensusTrackingError A β
                (fun l ↦ engagementOutput (X l 0)) (virtualLeaderOutput δ tgo0 0) j) :=
  ⟨abs_engagementTimeToGo_sub_le_on_Icc hT hA hconn hβ_nonneg hβ_pos hK hX_ne hX_deriv hU i ht,
    abs_losRate_le_on_Icc hT hA hconn hβ_nonneg hβ_pos hK hX_ne hX_deriv hU i ht⟩

end ClosedLoopSynchronization

/-! ### 4. Collision-Course Geometry and Simultaneous Salvo Interception -/

section SalvoInterception

/-- **General-slope salvo collision-course interception theorem**: if a fleet of missiles engaging
a stationary target `(xT, zT)` against the affine virtual-leader schedule `(δ t + tgo0, 0)` with
negative slope `δ < 0` and positive initial reference time-to-go `0 < tgo0` on
`Set.Icc 0 (nominalInterceptTime δ tgo0)` has continuous range `r i`, polar engagement geometry
`IsPolarEngagementAt`, zero line-of-sight rate `HasDerivAt (lam i) 0 t` on `[0, tf]`, and on
`[0, tf)` satisfies `0 < r i t`, `r' i t < 0`, `HasDerivAt (r i) (r' i t) t`, and synchronized
time-to-go `engagementTimeToGo ![r i t, r' i t, lam i t, 0] = δ * t + tgo0`, then every missile
flies a constant-bearing collision course `lam i t = lam i 0` with power-law range profile
`r i t = r i 0 * ((tf - t) / tf) ^ (-(1 / δ))` and achieves simultaneous impact
`(x i tf, z i tf) = (xT, zT)` at `tf = nominalInterceptTime δ tgo0`. -/
theorem salvo_interception_of_affine_timeToGo_and_zero_losRate {ι : Type*}
    {xT zT δ tgo0 : ℝ} {x z r r' lam : ι → ℝ → ℝ}
    (hδ : δ < 0) (htgo0 : 0 < tgo0)
    (hr_cont : ∀ i, ContinuousOn (r i) (Set.Icc 0 (nominalInterceptTime δ tgo0)))
    (hpol : ∀ i, ∀ t ∈ Set.Icc 0 (nominalInterceptTime δ tgo0),
      IsPolarEngagementAt xT zT (x i) (z i) (r i) (lam i) t)
    (hIco : ∀ i, ∀ t ∈ Set.Ico 0 (nominalInterceptTime δ tgo0),
      0 < r i t ∧ r' i t < 0 ∧ HasDerivAt (r i) (r' i t) t ∧
        engagementTimeToGo ![r i t, r' i t, lam i t, 0] = δ * t + tgo0)
    (hlam : ∀ i, ∀ t ∈ Set.Icc 0 (nominalInterceptTime δ tgo0), HasDerivAt (lam i) 0 t)
    (i : ι) :
    (∀ t ∈ Set.Icc 0 (nominalInterceptTime δ tgo0), lam i t = lam i 0) ∧
      (∀ t ∈ Set.Icc 0 (nominalInterceptTime δ tgo0),
        r i t = r i 0 * ((nominalInterceptTime δ tgo0 -
          t) / nominalInterceptTime δ tgo0) ^ (-(1 / δ))) ∧
      (r i (nominalInterceptTime δ tgo0) = 0 ∧
        x i (nominalInterceptTime δ tgo0) = xT ∧
        z i (nominalInterceptTime δ tgo0) = zT) := by
  let tf : ℝ := nominalInterceptTime δ tgo0
  have htf : 0 < tf := nominalInterceptTime_pos hδ htgo0
  have hδ_ne : δ ≠ 0 := hδ.ne
  have hexp_pos : 0 < -(1 / δ) :=
    neg_pos.mpr (div_neg_of_pos_of_neg zero_lt_one hδ)
  have h0_Icc : (0 : ℝ) ∈ Set.Icc 0 tf := ⟨le_rfl, htf.le⟩
  have htf_Icc : tf ∈ Set.Icc 0 tf := ⟨htf.le, le_rfl⟩
  have h0_Ico : (0 : ℝ) ∈ Set.Ico 0 tf := ⟨le_rfl, htf⟩
  have hlam_const : ∀ t ∈ Set.Icc 0 tf, lam i t = lam i 0 := fun t ht ↦ by
    have hnorm : ‖lam i t - lam i 0‖ ≤ 0 * ‖t - 0‖ :=
      (convex_Icc 0 tf).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun s hs ↦ (hlam i s hs).hasDerivWithinAt)
        (fun _ _ ↦ by rw [norm_zero]) h0_Icc ht
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hnorm
    exact hnorm
  have hr_eq_Ico : Set.EqOn (r i) (fun t ↦ r i 0 * ((tf - t) / tf) ^ (-(1 / δ)))
      (Set.Ico 0 tf) := by
    let q : ℝ → ℝ := fun s ↦ r i s * (tf - s) ^ (1 / δ)
    have hq_deriv : ∀ s ∈ Set.Ico 0 tf, HasDerivAt q 0 s := fun s hs ↦ by
      obtain ⟨_, hr'_neg, hr_d, htgo⟩ := hIco i s hs
      have hsub_pos : 0 < tf - s := sub_pos.mpr hs.2
      have hsub_ne : tf - s ≠ 0 := hsub_pos.ne'
      have hr'_ne : r' i s ≠ 0 := hr'_neg.ne
      rw [engagementTimeToGo_def, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_zero] at htgo
      have htgo_eq : -(r i s / r' i s) = -δ * (tf - s) := by
        have hlin : δ * s + tgo0 = -δ * (tf - s) := by
          dsimp [tf]
          rw [nominalInterceptTime_def]
          field_simp [hδ_ne]
          ring
        linarith
      have hrel : r' i s * (tf - s) - (1 / δ) * r i s = 0 := by
        have hmul : -(r i s) = (-δ * (tf - s)) * r' i s := by
          field_simp [hr'_ne] at htgo_eq
          linarith
        field_simp [hδ_ne]
        linarith
      have htf_sub : HasDerivAt (fun τ ↦ tf - τ) (-1) s := by
        simpa using (hasDerivAt_const s tf).fun_sub (hasDerivAt_id s)
      have hpow : HasDerivAt (fun τ ↦ (tf - τ) ^ (1 / δ))
          ((1 / δ) * (tf - s) ^ (1 / δ - 1) * (-1)) s :=
        (Real.hasDerivAt_rpow_const (Or.inl hsub_ne)).comp s htf_sub
      refine (hr_d.mul hpow).congr_deriv ?_
      have hrpow_eq : (tf - s) ^ (1 / δ) = (tf - s) * (tf - s) ^ (1 / δ - 1) := by
        have hadd : (1 : ℝ) + (1 / δ - 1) = 1 / δ := by ring
        conv_lhs => rw [← hadd, Real.rpow_add hsub_pos, Real.rpow_one]
      calc r' i s * (tf - s) ^ (1 / δ) +
              r i s * ((1 / δ) * (tf - s) ^ (1 / δ - 1) * (-1))
          = (r' i s * (tf - s) - (1 / δ) * r i s) * (tf - s) ^ (1 / δ - 1) := by
              rw [hrpow_eq]
              ring
        _ = 0 := by rw [hrel, zero_mul]
    intro t ht
    have hq_norm : ‖q t - q 0‖ ≤ 0 * ‖t - 0‖ :=
      (convex_Ico 0 tf).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun s hs ↦ (hq_deriv s hs).hasDerivWithinAt)
        (fun _ _ ↦ by rw [norm_zero]) h0_Ico ht
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hq_norm
    have hsub_pos : 0 < tf - t := sub_pos.mpr ht.2
    have hpow_ne : (tf - t) ^ (1 / δ) ≠ 0 := (Real.rpow_pos_of_pos hsub_pos _).ne'
    dsimp only [q] at hq_norm
    rw [sub_zero] at hq_norm
    have hr_t : r i t = r i 0 * (tf ^ (1 / δ) * ((tf - t) ^ (1 / δ))⁻¹) := by
      calc r i t = (r i t * (tf - t) ^ (1 / δ)) * ((tf - t) ^ (1 / δ))⁻¹ := by
            rw [mul_assoc, mul_inv_cancel₀ hpow_ne, mul_one]
        _ = (r i 0 * tf ^ (1 / δ)) * ((tf - t) ^ (1 / δ))⁻¹ := by rw [hq_norm]
        _ = r i 0 * (tf ^ (1 / δ) * ((tf - t) ^ (1 / δ))⁻¹) := by ring
    have hpow_div : ((tf - t) / tf) ^ (-(1 / δ)) =
        tf ^ (1 / δ) * ((tf - t) ^ (1 / δ))⁻¹ := by
      rw [Real.rpow_neg (div_nonneg hsub_pos.le htf.le),
        Real.div_rpow hsub_pos.le htf.le, inv_div, div_eq_mul_inv]
    dsimp only
    rw [hr_t, ← hpow_div]
  have hr_eq_Icc : Set.EqOn (r i) (fun t ↦ r i 0 * ((tf - t) / tf) ^ (-(1 / δ)))
      (Set.Icc 0 tf) := by
    have hdiv_cont : ContinuousOn (fun t ↦ (tf - t) / tf) (Set.Icc 0 tf) :=
      ((continuous_const.sub continuous_id).div_const tf).continuousOn
    have hrpow_cont : ContinuousOn (fun t ↦ r i 0 * ((tf - t) / tf) ^ (-(1 / δ)))
        (Set.Icc 0 tf) :=
      continuousOn_const.mul (hdiv_cont.rpow_const fun _ _ ↦ Or.inr hexp_pos.le)
    refine hr_eq_Ico.of_subset_closure (hr_cont i) hrpow_cont Set.Ico_subset_Icc_self ?_
    rw [closure_Ico htf.ne]
  have hrtf : r i tf = 0 := by
    have hval := hr_eq_Icc htf_Icc
    dsimp only at hval
    rw [sub_self, zero_div, Real.zero_rpow hexp_pos.ne', mul_zero] at hval
    exact hval
  obtain ⟨hx_pol, hz_pol⟩ := (isPolarEngagementAt_iff xT zT (x i) (z i) (r i) (lam i) tf).mp
    (hpol i tf htf_Icc)
  rw [hrtf, zero_mul] at hx_pol hz_pol
  exact ⟨hlam_const, fun t ht ↦ hr_eq_Icc ht, hrtf, by linarith, by linarith⟩

/-- **Salvo collision-course interception theorem**: if a fleet of missiles engaging a stationary
target `(xT, zT)` on `Set.Icc 0 tf` (`0 < tf`) has continuous range `r i`, polar engagement
geometry `IsPolarEngagementAt`, zero line-of-sight rate `HasDerivAt (lam i) 0 t` on `[0, tf]`, and
on `[0, tf)` satisfies `0 < r i t`, `r' i t < 0`, `HasDerivAt (r i) (r' i t) t`, and synchronized
remaining time-to-go `engagementTimeToGo ![r i t, r' i t, lam i t, 0] = tf - t`, then every missile
flies a constant-bearing collision course `lam i t = lam i 0` with linear range profile
`r i t = (r i 0 / tf) * (tf - t)` and achieves simultaneous impact `(x i tf, z i tf) = (xT, zT)` at
time `tf`. -/
theorem salvo_interception_of_nominal_timeToGo_and_zero_losRate {ι : Type*}
    {xT zT tf : ℝ} {x z r r' lam : ι → ℝ → ℝ}
    (htf : 0 < tf)
    (hr_cont : ∀ i, ContinuousOn (r i) (Set.Icc 0 tf))
    (hpol : ∀ i, ∀ t ∈ Set.Icc 0 tf, IsPolarEngagementAt xT zT (x i) (z i) (r i) (lam i) t)
    (hIco : ∀ i, ∀ t ∈ Set.Ico 0 tf,
      0 < r i t ∧ r' i t < 0 ∧ HasDerivAt (r i) (r' i t) t ∧
        engagementTimeToGo ![r i t, r' i t, lam i t, 0] = tf - t)
    (hlam : ∀ i, ∀ t ∈ Set.Icc 0 tf, HasDerivAt (lam i) 0 t)
    (i : ι) :
    (∀ t ∈ Set.Icc 0 tf, lam i t = lam i 0) ∧
      (∀ t ∈ Set.Icc 0 tf, r i t = (r i 0 / tf) * (tf - t)) ∧
      (r i tf = 0 ∧ x i tf = xT ∧ z i tf = zT) := by
  have htf_eq : nominalInterceptTime (-1) tf = tf := nominalInterceptTime_neg_one tf
  have hr_cont' : ∀ j, ContinuousOn (r j) (Set.Icc 0 (nominalInterceptTime (-1) tf)) := by
    simpa only [htf_eq] using hr_cont
  have hpol' : ∀ j, ∀ t ∈ Set.Icc 0 (nominalInterceptTime (-1) tf),
      IsPolarEngagementAt xT zT (x j) (z j) (r j) (lam j) t := by
    simpa only [htf_eq] using hpol
  have hIco' : ∀ j, ∀ t ∈ Set.Ico 0 (nominalInterceptTime (-1) tf),
      0 < r j t ∧ r' j t < 0 ∧ HasDerivAt (r j) (r' j t) t ∧
        engagementTimeToGo ![r j t, r' j t, lam j t, 0] = (-1) * t + tf := by
    rw [htf_eq]
    intro j t ht
    obtain ⟨h1, h2, h3, h4⟩ := hIco j t ht
    exact ⟨h1, h2, h3, by linarith⟩
  have hlam' : ∀ j, ∀ t ∈ Set.Icc 0 (nominalInterceptTime (-1) tf),
      HasDerivAt (lam j) 0 t := by
    simpa only [htf_eq] using hlam
  obtain ⟨hlam_c, hr_pow, htf_impact⟩ :=
    salvo_interception_of_affine_timeToGo_and_zero_losRate
      (x := x) (z := z) (r := r) (r' := r') (lam := lam)
      (by norm_num : (-1 : ℝ) < 0) htf hr_cont' hpol' hIco' hlam' i
  rw [htf_eq] at hlam_c hr_pow htf_impact
  refine ⟨hlam_c, fun t ht ↦ ?_, htf_impact⟩
  have hr_t := hr_pow t ht
  have hexp : -(1 / (-1 : ℝ)) = 1 := by norm_num
  rw [hexp, Real.rpow_one] at hr_t
  rw [hr_t]
  ring

end SalvoInterception

end Papers.arxiv_2509_18022

end
