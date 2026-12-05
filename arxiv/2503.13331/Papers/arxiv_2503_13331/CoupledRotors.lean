module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jin Yan, "Bifurcations and Intermittency in
   Coupled Dissipative Kicked Rotors", arXiv:2503.13331 (v2), https://arxiv.org/abs/2503.13331,
   DOI: https://doi.org/10.1063/5.0271877. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_13331.SingleRotor
public import Mathlib.Data.ZMod.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Coupled Dissipative Kicked Rotors and Alternating Period-2 Bifurcations

This module formalizes Section 3 (Coupled dissipative kicked rotors) and Section 3.1
(Simple regular states and their bifurcations) of Jin Yan, *Bifurcations and Intermittency in
Coupled Dissipative Kicked Rotors* (`arXiv:2503.13331v2`), covering:
- The nearest-neighbor sine-coupled system of `N` identical dissipative kicked rotors with
  periodic boundary conditions (`\label{eq-ckr}`) on both `(ZMod N → ℝ) × (ZMod N → ℝ)` and
  `(ZMod N → ℝ) × (ZMod N → Real.Angle)`, together with its projection semiconjugacy.
- Homogeneous configurations `(p₀, …, p₀)` and `(θ₀, …, θ₀)`, where the nearest-neighbor
  coupling vanishes identically and the dynamics reduces to `zaslavskyMap`.
- The linear stability curve `C₁` given by `K₀* = -4 J + 2 (γ + 1)` (`\label{eq-ckr-K0crit}`)
  and the exact characterization of spatially and temporally alternating period-2 orbits on
  even-length chains (`p_j = (-1)^j p₀`, `θ_j = (-1)^j θ₀`) via `p₀ = 2 θ₀` and the residual
  equation `R(θ₀) = (1 + γ) (2 θ₀) - K₀ sin θ₀ - 2 J sin (2 θ₀) = 0`.
- First, second, and third derivatives of `R` at `0`, the fifth-order Taylor remainder bound
  around the cubic truncation `(2 + 2 γ - K₀ - 4 J) θ + ((K₀ + 16 J) / 6) θ^3`, uniqueness of
  the trivial root `θ = 0` for `R'(0) ≥ 0` (`K₀ ≤ K₀*`), existence of a symmetric pair of
  nonzero roots `±θ` (`θ > 0`) for `R'(0) < 0` (`K₀* < K₀`), and the supercriticality
  (`R'''(0) > 0` for `K₀ > 0`, `J ≥ 0`) versus subcriticality (`R'''(0) < 0` for `K₀ < 0`,
  `J < 0`) criterion.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2503.13331».neighborCoupling`,
  `Papers.«arxiv-2503.13331».neighborCouplingLift`,
  `Papers.«arxiv-2503.13331».coupledRotorMap`,
  `Papers.«arxiv-2503.13331».coupledRotorMapLift`,
  `Papers.«arxiv-2503.13331».coupledRotorMap_semiconj`: nearest-neighbor sine coupling, coupled
  rotor maps on cylinder and lifted phase spaces, and projection semiconjugacy.
- `Papers.«arxiv-2503.13331».neighborCoupling_const`,
  `Papers.«arxiv-2503.13331».coupledRotorMap_homogeneous`: vanishing coupling and reduction to
  `zaslavskyMap` on spatially homogeneous states.
- `Papers.«arxiv-2503.13331».criticalCouplingK0`, `Papers.«arxiv-2503.13331».alternatingSign`,
  `Papers.«arxiv-2503.13331».alternatingSign_step`,
  `Papers.«arxiv-2503.13331».alternatingResidual`,
  `Papers.«arxiv-2503.13331».alternatingState_periodTwo_iff`: critical curve `C₁` and exact
  period-2 characterization of alternating states on even-length periodic chains.
- `Papers.«arxiv-2503.13331».deriv_alternatingResidual_zero`,
  `Papers.«arxiv-2503.13331».second_deriv_alternatingResidual_zero`,
  `Papers.«arxiv-2503.13331».third_deriv_alternatingResidual_zero`,
  `Papers.«arxiv-2503.13331».alternatingResidual_taylor_cubed`,
  `Papers.«arxiv-2503.13331».alternatingResidual_bifurcation_iff`,
  `Papers.«arxiv-2503.13331».alternatingResidual_unique_root_of_nonneg_deriv`,
  `Papers.«arxiv-2503.13331».alternatingResidual_exists_pos_root_of_neg_deriv`,
  `Papers.«arxiv-2503.13331».alternatingResidual_supercritical`,
  `Papers.«arxiv-2503.13331».alternatingResidual_subcritical`: derivative hierarchy, cubic
  Taylor approximation, pitchfork bifurcation of `R`, and criticality sign conditions.

## Source correspondence

From `mainArxiv2.tex` (Section 3, Coupled dissipative kicked rotors, and
Section 3.1, Simple regular states and their bifurcations):
- `\label{eq-ckr}`: `neighborCoupling`, `neighborCouplingLift`, `coupledRotorMap`,
  `coupledRotorMapLift`, `coupledRotorMap_semiconj`.
- Section 3.1, homogeneous states: `neighborCoupling_const`, `coupledRotorMap_homogeneous`.
- `\label{eq-ckr-K0crit}` and alternating period-2 state equations: `criticalCouplingK0`,
  `alternatingSign`, `alternatingSign_step`, `alternatingResidual`,
  `alternatingState_periodTwo_iff`.
- Section 3.1, Taylor expansion and pitchfork bifurcation of `R(θ*)`:
  `alternatingResidual_zero`, `alternatingResidual_neg`, `hasDerivAt_alternatingResidual`,
  `deriv_alternatingResidual_zero`, `second_deriv_alternatingResidual_zero`,
  `third_deriv_alternatingResidual_zero`, `alternatingResidual_taylor_cubed`,
  `alternatingResidual_bifurcation_iff`, `alternatingResidual_unique_root_of_nonneg_deriv`,
  `alternatingResidual_exists_pos_root_of_neg_deriv`, `alternatingResidual_supercritical`,
  `alternatingResidual_subcritical`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2503_13331

open Filter Topology

/-! ### Nearest-neighbor coupled dissipative kicked rotor dynamics -/

section CoupledDynamics

/-- Nearest-neighbor sine coupling `Δ_j = sin(θ_{j-1} - θ_j) + sin(θ_{j+1} - θ_j)` on the
periodic ring `ZMod N` with angles in `Real.Angle`. -/
@[expose]
noncomputable def neighborCoupling {N : ℕ} (θ : ZMod N → Real.Angle) (j : ZMod N) :
    ℝ :=
  Real.Angle.sin (θ (j - 1) - θ j) + Real.Angle.sin (θ (j + 1) - θ j)

/-- Definitional equality for `neighborCoupling`. -/
theorem neighborCoupling_def {N : ℕ} (θ : ZMod N → Real.Angle) (j : ZMod N) :
    neighborCoupling θ j =
      Real.Angle.sin (θ (j - 1) - θ j) + Real.Angle.sin (θ (j + 1) - θ j) :=
  rfl

/-- Pointwise evaluation of `neighborCoupling`. -/
@[simp, grind =]
theorem neighborCoupling_apply {N : ℕ} (θ : ZMod N → Real.Angle) (j : ZMod N) :
    neighborCoupling θ j =
      Real.Angle.sin (θ (j - 1) - θ j) + Real.Angle.sin (θ (j + 1) - θ j) :=
  rfl

/-- Lifted nearest-neighbor sine coupling `Δ_j = sin(θ_{j-1} - θ_j) + sin(θ_{j+1} - θ_j)` on
real-valued angle profiles `ZMod N → ℝ`. -/
@[expose]
noncomputable def neighborCouplingLift {N : ℕ} (θ : ZMod N → ℝ) (j : ZMod N) : ℝ :=
  Real.sin (θ (j - 1) - θ j) + Real.sin (θ (j + 1) - θ j)

/-- Definitional equality for `neighborCouplingLift`. -/
theorem neighborCouplingLift_def {N : ℕ} (θ : ZMod N → ℝ) (j : ZMod N) :
    neighborCouplingLift θ j = Real.sin (θ (j - 1) - θ j) + Real.sin (θ (j + 1) - θ j) :=
  rfl

/-- Pointwise evaluation of `neighborCouplingLift`. -/
@[simp, grind =]
theorem neighborCouplingLift_apply {N : ℕ} (θ : ZMod N → ℝ) (j : ZMod N) :
    neighborCouplingLift θ j = Real.sin (θ (j - 1) - θ j) + Real.sin (θ (j + 1) - θ j) :=
  rfl

/-- Projecting real angles to `Real.Angle` preserves the nearest-neighbor sine coupling. -/
theorem neighborCoupling_coe {N : ℕ} (θ : ZMod N → ℝ) (j : ZMod N) :
    neighborCoupling (fun i ↦ (θ i : Real.Angle)) j = neighborCouplingLift θ j := by
  rw [neighborCoupling_def, neighborCouplingLift_def, ← Real.Angle.coe_sub,
    ← Real.Angle.coe_sub, Real.Angle.sin_coe, Real.Angle.sin_coe]

/-- Time-one evolution map of `N` nearest-neighbor coupled dissipative kicked rotors on the
cylinder phase space `(ZMod N → ℝ) × (ZMod N → Real.Angle)`. -/
@[expose]
noncomputable def coupledRotorMap {N : ℕ} (γ K₀ J : ℝ)
    (s : (ZMod N → ℝ) × (ZMod N → Real.Angle)) :
    (ZMod N → ℝ) × (ZMod N → Real.Angle) :=
  let p' : ZMod N → ℝ := fun j ↦
    γ * s.1 j - K₀ * Real.Angle.sin (s.2 j) + J * neighborCoupling s.2 j
  (p', fun j ↦ s.2 j + (p' j : Real.Angle))

/-- Definitional equality for `coupledRotorMap`. -/
theorem coupledRotorMap_def {N : ℕ} (γ K₀ J : ℝ)
    (s : (ZMod N → ℝ) × (ZMod N → Real.Angle)) :
    coupledRotorMap γ K₀ J s =
      (fun j ↦ γ * s.1 j - K₀ * Real.Angle.sin (s.2 j) + J * neighborCoupling s.2 j,
        fun j ↦ s.2 j + ((γ * s.1 j - K₀ * Real.Angle.sin (s.2 j) +
          J * neighborCoupling s.2 j : ℝ) : Real.Angle)) :=
  rfl

/-- First (momentum) coordinate of `coupledRotorMap`. -/
@[simp, grind =]
theorem coupledRotorMap_fst {N : ℕ} (γ K₀ J : ℝ)
    (s : (ZMod N → ℝ) × (ZMod N → Real.Angle)) :
    (coupledRotorMap γ K₀ J s).1 =
      fun j ↦ γ * s.1 j - K₀ * Real.Angle.sin (s.2 j) + J * neighborCoupling s.2 j :=
  rfl

/-- Second (angular) coordinate of `coupledRotorMap`. -/
@[simp, grind =]
theorem coupledRotorMap_snd {N : ℕ} (γ K₀ J : ℝ)
    (s : (ZMod N → ℝ) × (ZMod N → Real.Angle)) :
    (coupledRotorMap γ K₀ J s).2 =
      fun j ↦ s.2 j + ((γ * s.1 j - K₀ * Real.Angle.sin (s.2 j) +
        J * neighborCoupling s.2 j : ℝ) : Real.Angle) :=
  rfl

/-- Lifted time-one evolution map of `N` nearest-neighbor coupled dissipative kicked rotors on
`(ZMod N → ℝ) × (ZMod N → ℝ)`. -/
@[expose]
noncomputable def coupledRotorMapLift {N : ℕ} (γ K₀ J : ℝ)
    (s : (ZMod N → ℝ) × (ZMod N → ℝ)) :
    (ZMod N → ℝ) × (ZMod N → ℝ) :=
  let p' : ZMod N → ℝ := fun j ↦
    γ * s.1 j - K₀ * Real.sin (s.2 j) + J * neighborCouplingLift s.2 j
  (p', fun j ↦ s.2 j + p' j)

/-- Definitional equality for `coupledRotorMapLift`. -/
theorem coupledRotorMapLift_def {N : ℕ} (γ K₀ J : ℝ)
    (s : (ZMod N → ℝ) × (ZMod N → ℝ)) :
    coupledRotorMapLift γ K₀ J s =
      (fun j ↦ γ * s.1 j - K₀ * Real.sin (s.2 j) + J * neighborCouplingLift s.2 j,
        fun j ↦ s.2 j + (γ * s.1 j - K₀ * Real.sin (s.2 j) +
          J * neighborCouplingLift s.2 j)) :=
  rfl

/-- First (momentum) coordinate of `coupledRotorMapLift`. -/
@[simp, grind =]
theorem coupledRotorMapLift_fst {N : ℕ} (γ K₀ J : ℝ)
    (s : (ZMod N → ℝ) × (ZMod N → ℝ)) :
    (coupledRotorMapLift γ K₀ J s).1 =
      fun j ↦ γ * s.1 j - K₀ * Real.sin (s.2 j) + J * neighborCouplingLift s.2 j :=
  rfl

/-- Second (lifted angular) coordinate of `coupledRotorMapLift`. -/
@[simp, grind =]
theorem coupledRotorMapLift_snd {N : ℕ} (γ K₀ J : ℝ)
    (s : (ZMod N → ℝ) × (ZMod N → ℝ)) :
    (coupledRotorMapLift γ K₀ J s).2 =
      fun j ↦ s.2 j + (γ * s.1 j - K₀ * Real.sin (s.2 j) +
        J * neighborCouplingLift s.2 j) :=
  rfl

/-- Componentwise projection `(p, θ) ↦ (p, fun j ↦ (θ j : Real.Angle))` semiconjugates
`coupledRotorMapLift` to `coupledRotorMap`. -/
theorem coupledRotorMap_semiconj {N : ℕ} (γ K₀ J : ℝ) (p θ : ZMod N → ℝ) :
    coupledRotorMap γ K₀ J (p, fun j ↦ (θ j : Real.Angle)) =
      ((coupledRotorMapLift γ K₀ J (p, θ)).1,
        fun j ↦ ((coupledRotorMapLift γ K₀ J (p, θ)).2 j : Real.Angle)) := by
  ext j
  · simp only [coupledRotorMap_fst, coupledRotorMapLift_fst, neighborCoupling_coe,
      Real.Angle.sin_coe]
  · simp only [coupledRotorMap_snd, coupledRotorMapLift_snd, neighborCoupling_coe,
      Real.Angle.sin_coe, Real.Angle.coe_add]

end CoupledDynamics

/-! ### Homogeneous states and reduction to a single rotor -/

section HomogeneousStates

/-- On a spatially homogeneous angle configuration `θ_j = θ₀`, all nearest-neighbor coupling
terms `Δ_j` vanish identically. -/
theorem neighborCoupling_const {N : ℕ} (θ₀ : Real.Angle) (j : ZMod N) :
    neighborCoupling (fun _ : ZMod N ↦ θ₀) j = 0 := by
  simp

/-- On a spatially homogeneous lifted angle configuration `θ_j = θ₀`, all lifted coupling
terms vanish identically. -/
theorem neighborCouplingLift_const {N : ℕ} (θ₀ : ℝ) (j : ZMod N) :
    neighborCouplingLift (fun _ : ZMod N ↦ θ₀) j = 0 := by
  simp

/-- On a spatially homogeneous state `(fun _ ↦ p₀, fun _ ↦ θ₀)`, the `N`-rotor dynamics
reduces coordinatewise to the single-rotor map `zaslavskyMap γ K₀`. -/
theorem coupledRotorMap_homogeneous {N : ℕ} (γ K₀ J p₀ : ℝ) (θ₀ : Real.Angle) :
    coupledRotorMap (N := N) γ K₀ J (fun _ ↦ p₀, fun _ ↦ θ₀) =
      (fun _ ↦ (zaslavskyMap γ K₀ (p₀, θ₀)).1,
        fun _ ↦ (zaslavskyMap γ K₀ (p₀, θ₀)).2) := by
  ext j
  · simp [coupledRotorMap_fst, zaslavskyMap_fst]
  · simp [coupledRotorMap_snd, zaslavskyMap_snd]

end HomogeneousStates

/-! ### Critical boundary `C₁` and alternating period-2 states -/

section AlternatingStates

/-- Critical kick parameter `K₀* = -4 J + 2 (γ + 1)` defining the linear stability boundary
`C₁` of the synchronized zero state. -/
@[expose]
def criticalCouplingK0 (γ J : ℝ) : ℝ :=
  -4 * J + 2 * (γ + 1)

/-- Definitional equality for `criticalCouplingK0`. -/
theorem criticalCouplingK0_def (γ J : ℝ) :
    criticalCouplingK0 γ J = -4 * J + 2 * (γ + 1) :=
  rfl

/-- Pointwise evaluation of `criticalCouplingK0`. -/
@[simp, grind =]
theorem criticalCouplingK0_apply (γ J : ℝ) :
    criticalCouplingK0 γ J = -4 * J + 2 * (γ + 1) :=
  rfl

/-- Spatial alternation sign `(-1 : ℝ) ^ j.val` along the chain `ZMod N`. -/
@[expose]
def alternatingSign {N : ℕ} (j : ZMod N) : ℝ :=
  (-1 : ℝ) ^ j.val

/-- Definitional equality for `alternatingSign`. -/
theorem alternatingSign_def {N : ℕ} (j : ZMod N) :
    alternatingSign j = (-1 : ℝ) ^ j.val :=
  rfl

/-- Pointwise evaluation of `alternatingSign`. -/
@[simp, grind =]
theorem alternatingSign_apply {N : ℕ} (j : ZMod N) :
    alternatingSign j = (-1 : ℝ) ^ j.val :=
  rfl

private theorem sin_alternatingSign_mul {N : ℕ} (j : ZMod N) (x : ℝ) :
    Real.sin (alternatingSign j * x) = alternatingSign j * Real.sin x := by
  rw [alternatingSign_def]
  rcases Nat.even_or_odd j.val with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hpow : (-1 : ℝ) ^ j.val = 1 := by
      rw [hk, ← two_mul, pow_mul]
      norm_num
    simp [hpow]
  · have hpow : (-1 : ℝ) ^ j.val = -1 := by
      rw [hk, pow_add, pow_mul]
      norm_num
    simp [hpow, Real.sin_neg]

/-- On an even-length periodic chain (`Even N`, `[NeZero N]`), `alternatingSign` flips sign
at both nearest neighbors `j + 1` and `j - 1`. -/
theorem alternatingSign_step {N : ℕ} [NeZero N] (hN : Even N) (j : ZMod N) :
    alternatingSign (j + 1) = -alternatingSign j ∧
      alternatingSign (j - 1) = -alternatingSign j := by
  have hN_ne : N ≠ 0 := NeZero.ne N
  have hN_dvd : 2 ∣ N := even_iff_two_dvd.mp hN
  have hN_gt : 1 < N := by omega
  have hstep : ∀ i : ZMod N, alternatingSign (i + 1) = -alternatingSign i := by
    intro i
    rw [alternatingSign_def, alternatingSign_def, ZMod.val_add]
    have hone : (1 : ZMod N).val = 1 := by
      rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt hN_gt]
    rw [hone]
    have hmod : (i.val + 1) % N % 2 = (i.val + 1) % 2 := Nat.mod_mod_of_dvd _ hN_dvd
    have hpow : ∀ m : ℕ, (-1 : ℝ) ^ m = (-1 : ℝ) ^ (m % 2) := by
      intro m
      conv_lhs => rw [← Nat.div_add_mod m 2, pow_add, pow_mul]
      norm_num
    rw [hpow ((i.val + 1) % N), hmod, ← hpow (i.val + 1), pow_succ]
    ring
  refine ⟨hstep j, ?_⟩
  have hsub := hstep (j - 1)
  rw [sub_add_cancel] at hsub
  linarith

/-- Bifurcation residual function `R(θ) = (1 + γ) (2 θ) - K₀ sin θ - 2 J sin (2 θ)` governing
alternating period-2 solutions. -/
@[expose]
noncomputable def alternatingResidual (γ K₀ J θ : ℝ) : ℝ :=
  (1 + γ) * (2 * θ) - K₀ * Real.sin θ - 2 * J * Real.sin (2 * θ)

/-- Definitional equality for `alternatingResidual`. -/
theorem alternatingResidual_def (γ K₀ J θ : ℝ) :
    alternatingResidual γ K₀ J θ =
      (1 + γ) * (2 * θ) - K₀ * Real.sin θ - 2 * J * Real.sin (2 * θ) :=
  rfl

/-- Pointwise evaluation of `alternatingResidual`. -/
@[simp, grind =]
theorem alternatingResidual_apply (γ K₀ J θ : ℝ) :
    alternatingResidual γ K₀ J θ =
      (1 + γ) * (2 * θ) - K₀ * Real.sin θ - 2 * J * Real.sin (2 * θ) :=
  rfl

private theorem neighborCouplingLift_alternating {N : ℕ} [NeZero N] (hN : Even N)
    (θ₀ : ℝ) (j : ZMod N) :
    neighborCouplingLift (fun i ↦ alternatingSign i * θ₀) j =
      -2 * (alternatingSign j * Real.sin (2 * θ₀)) := by
  obtain ⟨hplus, hminus⟩ := alternatingSign_step hN j
  rw [neighborCouplingLift_def, hminus, hplus]
  have h1 : -alternatingSign j * θ₀ - alternatingSign j * θ₀ =
      -(alternatingSign j * (2 * θ₀)) := by ring
  rw [h1, Real.sin_neg, sin_alternatingSign_mul]
  ring

/-- On an even-length chain (`Even N`, `[NeZero N]`), a spatially alternating state
`(p*, θ*)` with `p*_j = (-1)^j p₀` and `θ*_j = (-1)^j θ₀` oscillates as a period-2 orbit
`F(p*, θ*) = (-p*, -θ*)` and `F(-p*, -θ*) = (p*, θ*)` if and only if `p₀ = 2 θ₀` and
`alternatingResidual γ K₀ J θ₀ = 0`. -/
theorem alternatingState_periodTwo_iff {N : ℕ} [NeZero N] (hN : Even N)
    (γ K₀ J p₀ θ₀ : ℝ) :
    coupledRotorMapLift (N := N) γ K₀ J
        (fun j ↦ alternatingSign j * p₀, fun j ↦ alternatingSign j * θ₀) =
      (fun j ↦ -(alternatingSign j * p₀), fun j ↦ -(alternatingSign j * θ₀)) ∧
      coupledRotorMapLift (N := N) γ K₀ J
        (fun j ↦ -(alternatingSign j * p₀), fun j ↦ -(alternatingSign j * θ₀)) =
      (fun j ↦ alternatingSign j * p₀, fun j ↦ alternatingSign j * θ₀) ↔
      p₀ = 2 * θ₀ ∧ alternatingResidual γ K₀ J θ₀ = 0 := by
  let c : ℝ := γ * p₀ - K₀ * Real.sin θ₀ - 2 * J * Real.sin (2 * θ₀)
  have hstep1_fst : ∀ j : ZMod N,
      (coupledRotorMapLift γ K₀ J
        (fun i ↦ alternatingSign i * p₀, fun i ↦ alternatingSign i * θ₀)).1 j =
      alternatingSign j * c := by
    intro j
    simp only [coupledRotorMapLift_fst, sin_alternatingSign_mul,
      neighborCouplingLift_alternating hN]
    dsimp [c]
    ring
  have hstep1_snd : ∀ j : ZMod N,
      (coupledRotorMapLift γ K₀ J
        (fun i ↦ alternatingSign i * p₀, fun i ↦ alternatingSign i * θ₀)).2 j =
      alternatingSign j * (θ₀ + c) := by
    intro j
    simp only [coupledRotorMapLift_snd, sin_alternatingSign_mul,
      neighborCouplingLift_alternating hN]
    dsimp [c]
    ring
  have hneg_eq : (fun i : ZMod N ↦ -(alternatingSign i * θ₀)) =
      fun i : ZMod N ↦ alternatingSign i * (-θ₀) := by
    ext i
    ring
  have hstep2_fst : ∀ j : ZMod N,
      (coupledRotorMapLift γ K₀ J
        (fun i ↦ -(alternatingSign i * p₀), fun i ↦ -(alternatingSign i * θ₀))).1 j =
      -(alternatingSign j * c) := by
    intro j
    simp only [coupledRotorMapLift_fst, hneg_eq, sin_alternatingSign_mul,
      neighborCouplingLift_alternating hN, show 2 * -θ₀ = -(2 * θ₀) by ring, Real.sin_neg]
    dsimp [c]
    ring
  have hstep2_snd : ∀ j : ZMod N,
      (coupledRotorMapLift γ K₀ J
        (fun i ↦ -(alternatingSign i * p₀), fun i ↦ -(alternatingSign i * θ₀))).2 j =
      -(alternatingSign j * (θ₀ + c)) := by
    intro j
    simp only [coupledRotorMapLift_snd, hneg_eq, sin_alternatingSign_mul,
      neighborCouplingLift_alternating hN, show 2 * -θ₀ = -(2 * θ₀) by ring, Real.sin_neg]
    dsimp [c]
    ring
  constructor
  · rintro ⟨h1, _h2⟩
    have hf1 := congrFun (congrArg Prod.fst h1) (0 : ZMod N)
    have hf2 := congrFun (congrArg Prod.snd h1) (0 : ZMod N)
    rw [hstep1_fst] at hf1
    rw [hstep1_snd] at hf2
    dsimp only at hf1 hf2
    have h0 : alternatingSign (0 : ZMod N) = 1 := by
      rw [alternatingSign_def, ZMod.val_zero, pow_zero]
    rw [h0] at hf1 hf2
    have hc : c = -p₀ := by linarith
    have hp : p₀ = 2 * θ₀ := by linarith
    refine ⟨hp, ?_⟩
    rw [alternatingResidual_def]
    dsimp [c] at hc
    rw [hp] at hc
    linarith
  · rintro ⟨hp, hres⟩
    have hc : c = -p₀ := by
      rw [alternatingResidual_def] at hres
      dsimp [c]
      rw [hp]
      linarith
    have hθc : θ₀ + c = -θ₀ := by linarith
    refine ⟨?_, ?_⟩
    · ext j
      · rw [hstep1_fst, hc]
        ring
      · rw [hstep1_snd, hθc]
        ring
    · ext j
      · rw [hstep2_fst, hc]
        ring
      · rw [hstep2_snd, hθc]
        ring

end AlternatingStates

/-! ### Bifurcation analysis and Taylor expansion of `R(θ*)` -/

section BifurcationAnalysis

/-- The alternating residual vanishes at the synchronized state `θ = 0`. -/
theorem alternatingResidual_zero (γ K₀ J : ℝ) :
    alternatingResidual γ K₀ J 0 = 0 := by
  simp

/-- The alternating residual `R(θ)` is an odd function of `θ`. -/
theorem alternatingResidual_neg (γ K₀ J θ : ℝ) :
    alternatingResidual γ K₀ J (-θ) = -alternatingResidual γ K₀ J θ := by
  simp only [alternatingResidual_def, mul_neg, Real.sin_neg]
  ring

/-- First derivative of `alternatingResidual γ K₀ J` at `θ`. -/
theorem hasDerivAt_alternatingResidual (γ K₀ J θ : ℝ) :
    HasDerivAt (alternatingResidual γ K₀ J)
      (2 * (1 + γ) - K₀ * Real.cos θ - 4 * J * Real.cos (2 * θ)) θ := by
  have h2x : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 θ := by
    simpa using (hasDerivAt_id θ).const_mul 2
  have h1 : HasDerivAt (fun x : ℝ ↦ (1 + γ) * (2 * x)) ((1 + γ) * 2) θ :=
    h2x.const_mul (1 + γ)
  have h2 : HasDerivAt (fun x : ℝ ↦ K₀ * Real.sin x) (K₀ * Real.cos θ) θ :=
    (Real.hasDerivAt_sin θ).const_mul K₀
  have h3 : HasDerivAt (fun x : ℝ ↦ 2 * J * Real.sin (2 * x))
      (2 * J * (Real.cos (2 * θ) * 2)) θ :=
    ((Real.hasDerivAt_sin (2 * θ)).comp θ h2x).const_mul (2 * J)
  convert (h1.sub h2).sub h3 using 1
  · ext x
    simp
  · ring

/-- First derivative of `alternatingResidual γ K₀ J` at `0`. -/
@[simp]
theorem deriv_alternatingResidual_zero (γ K₀ J : ℝ) :
    deriv (alternatingResidual γ K₀ J) 0 = 2 * (1 + γ) - K₀ - 4 * J := by
  rw [(hasDerivAt_alternatingResidual γ K₀ J 0).deriv]
  simp

private theorem hasDerivAt_deriv_alternatingResidual (γ K₀ J θ : ℝ) :
    HasDerivAt (deriv (alternatingResidual γ K₀ J))
      (K₀ * Real.sin θ + 8 * J * Real.sin (2 * θ)) θ := by
  have hfn : deriv (alternatingResidual γ K₀ J) =
      fun x : ℝ ↦ 2 * (1 + γ) - K₀ * Real.cos x - 4 * J * Real.cos (2 * x) := by
    ext x
    exact (hasDerivAt_alternatingResidual γ K₀ J x).deriv
  rw [hfn]
  have h1 : HasDerivAt (fun _ : ℝ ↦ 2 * (1 + γ)) 0 θ := hasDerivAt_const θ _
  have h2 : HasDerivAt (fun x : ℝ ↦ K₀ * Real.cos x) (K₀ * (-Real.sin θ)) θ :=
    (Real.hasDerivAt_cos θ).const_mul K₀
  have h2x : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 θ := by
    simpa using (hasDerivAt_id θ).const_mul 2
  have h3 : HasDerivAt (fun x : ℝ ↦ 4 * J * Real.cos (2 * x))
      (4 * J * (-Real.sin (2 * θ) * 2)) θ :=
    ((Real.hasDerivAt_cos (2 * θ)).comp θ h2x).const_mul (4 * J)
  convert (h1.sub h2).sub h3 using 1
  ring

/-- Second derivative of `alternatingResidual γ K₀ J` at `0` vanishes by oddness. -/
@[simp]
theorem second_deriv_alternatingResidual_zero (γ K₀ J : ℝ) :
    deriv (deriv (alternatingResidual γ K₀ J)) 0 = 0 := by
  rw [(hasDerivAt_deriv_alternatingResidual γ K₀ J 0).deriv]
  simp

private theorem hasDerivAt_second_deriv_alternatingResidual (γ K₀ J θ : ℝ) :
    HasDerivAt (deriv (deriv (alternatingResidual γ K₀ J)))
      (K₀ * Real.cos θ + 16 * J * Real.cos (2 * θ)) θ := by
  have hfn : deriv (deriv (alternatingResidual γ K₀ J)) =
      fun x : ℝ ↦ K₀ * Real.sin x + 8 * J * Real.sin (2 * x) := by
    ext x
    exact (hasDerivAt_deriv_alternatingResidual γ K₀ J x).deriv
  rw [hfn]
  have h1 : HasDerivAt (fun x : ℝ ↦ K₀ * Real.sin x) (K₀ * Real.cos θ) θ :=
    (Real.hasDerivAt_sin θ).const_mul K₀
  have h2x : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 θ := by
    simpa using (hasDerivAt_id θ).const_mul 2
  have h2 : HasDerivAt (fun x : ℝ ↦ 8 * J * Real.sin (2 * x))
      (8 * J * (Real.cos (2 * θ) * 2)) θ :=
    ((Real.hasDerivAt_sin (2 * θ)).comp θ h2x).const_mul (8 * J)
  convert h1.add h2 using 1
  ring

/-- Third derivative of `alternatingResidual γ K₀ J` at `0` equals `K₀ + 16 J`. -/
@[simp]
theorem third_deriv_alternatingResidual_zero (γ K₀ J : ℝ) :
    deriv (deriv (deriv (alternatingResidual γ K₀ J))) 0 = K₀ + 16 * J := by
  rw [(hasDerivAt_second_deriv_alternatingResidual γ K₀ J 0).deriv]
  simp

private theorem sin_taylor_bounds_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ Real.sin x - (x - x ^ 3 / 6) ∧
      Real.sin x - (x - x ^ 3 / 6) ≤ x ^ 5 / 120 := by
  have hconv : Convex ℝ (Set.Ici (0 : ℝ)) := convex_Ici 0
  have h0 : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.self_mem_Ici
  have hstep1 : ∀ y ∈ Set.Ici (0 : ℝ), 0 ≤ y - Real.sin y := by
    have hd : ∀ y : ℝ, HasDerivAt (fun t ↦ t - Real.sin t) (1 - Real.cos y) y :=
      fun y ↦ (hasDerivAt_id y).sub (Real.hasDerivAt_sin y)
    have hmono : MonotoneOn (fun t ↦ t - Real.sin t) (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg hconv (fun y _ ↦ (hd y).continuousAt.continuousWithinAt)
        (fun y _ ↦ (hd y).differentiableAt.differentiableWithinAt) ?_
      intro y _
      rw [(hd y).deriv]
      linarith [Real.cos_le_one y]
    intro y hy
    simpa using hmono h0 hy hy
  have hstep2 : ∀ y ∈ Set.Ici (0 : ℝ), 0 ≤ Real.cos y - (1 - y ^ 2 / 2) := by
    have hd : ∀ y : ℝ, HasDerivAt (fun t ↦ Real.cos t - (1 - t ^ 2 / 2)) (y - Real.sin y) y := by
      intro y
      have hsq : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2 / 2) (-y) y := by
        convert (hasDerivAt_const y (1 : ℝ)).sub ((hasDerivAt_pow 2 y).div_const 2) using 1
        ring
      convert (Real.hasDerivAt_cos y).sub hsq using 1
      ring
    have hmono : MonotoneOn (fun t ↦ Real.cos t - (1 - t ^ 2 / 2)) (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg hconv (fun y _ ↦ (hd y).continuousAt.continuousWithinAt)
        (fun y _ ↦ (hd y).differentiableAt.differentiableWithinAt) ?_
      intro y hy
      rw [(hd y).deriv]
      exact hstep1 y (interior_subset hy)
    intro y hy
    simpa using hmono h0 hy hy
  have hstep3 : ∀ y ∈ Set.Ici (0 : ℝ), 0 ≤ Real.sin y - (y - y ^ 3 / 6) := by
    have hd : ∀ y : ℝ, HasDerivAt (fun t ↦ Real.sin t - (t - t ^ 3 / 6))
        (Real.cos y - (1 - y ^ 2 / 2)) y := by
      intro y
      have h3 : HasDerivAt (fun t : ℝ ↦ t ^ 3 / 6) (y ^ 2 / 2) y := by
        convert (hasDerivAt_pow 3 y).div_const 6 using 1
        ring
      exact (Real.hasDerivAt_sin y).sub ((hasDerivAt_id y).sub h3)
    have hmono : MonotoneOn (fun t ↦ Real.sin t - (t - t ^ 3 / 6)) (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg hconv (fun y _ ↦ (hd y).continuousAt.continuousWithinAt)
        (fun y _ ↦ (hd y).differentiableAt.differentiableWithinAt) ?_
      intro y hy
      rw [(hd y).deriv]
      exact hstep2 y (interior_subset hy)
    intro y hy
    simpa using hmono h0 hy hy
  have hstep4 : ∀ y ∈ Set.Ici (0 : ℝ), 0 ≤ (1 - y ^ 2 / 2 + y ^ 4 / 24) - Real.cos y := by
    have hd : ∀ y : ℝ, HasDerivAt (fun t ↦ (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t)
        (Real.sin y - (y - y ^ 3 / 6)) y := by
      intro y
      have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2 / 2) (-y) y := by
        convert (hasDerivAt_const y (1 : ℝ)).sub ((hasDerivAt_pow 2 y).div_const 2) using 1
        ring
      have hq : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2 / 2 + t ^ 4 / 24) (-y + y ^ 3 / 6) y := by
        convert h1.add ((hasDerivAt_pow 4 y).div_const 24) using 1
        ring
      convert hq.sub (Real.hasDerivAt_cos y) using 1
      ring
    have hmono : MonotoneOn (fun t ↦ (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t) (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg hconv (fun y _ ↦ (hd y).continuousAt.continuousWithinAt)
        (fun y _ ↦ (hd y).differentiableAt.differentiableWithinAt) ?_
      intro y hy
      rw [(hd y).deriv]
      exact hstep3 y (interior_subset hy)
    intro y hy
    simpa using hmono h0 hy hy
  have hstep5 : ∀ y ∈ Set.Ici (0 : ℝ), 0 ≤ (y - y ^ 3 / 6 + y ^ 5 / 120) - Real.sin y := by
    have hd : ∀ y : ℝ, HasDerivAt (fun t ↦ (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t)
        ((1 - y ^ 2 / 2 + y ^ 4 / 24) - Real.cos y) y := by
      intro y
      have h3 : HasDerivAt (fun t : ℝ ↦ t ^ 3 / 6) (y ^ 2 / 2) y := by
        convert (hasDerivAt_pow 3 y).div_const 6 using 1
        ring
      have h5 : HasDerivAt (fun t : ℝ ↦ t ^ 5 / 120) (y ^ 4 / 24) y := by
        convert (hasDerivAt_pow 5 y).div_const 120 using 1
        ring
      exact (((hasDerivAt_id y).sub h3).add h5).sub (Real.hasDerivAt_sin y)
    have hmono : MonotoneOn (fun t ↦ (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t) (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg hconv (fun y _ ↦ (hd y).continuousAt.continuousWithinAt)
        (fun y _ ↦ (hd y).differentiableAt.differentiableWithinAt) ?_
      intro y hy
      rw [(hd y).deriv]
      exact hstep4 y (interior_subset hy)
    intro y hy
    simpa using hmono h0 hy hy
  refine ⟨hstep3 x hx, ?_⟩
  have h5 := hstep5 x hx
  linarith

private theorem abs_sin_sub_cubic_le (x : ℝ) :
    |Real.sin x - (x - x ^ 3 / 6)| ≤ |x| ^ 5 / 120 := by
  rcases le_total 0 x with hx | hx
  · obtain ⟨hlo, hhi⟩ := sin_taylor_bounds_nonneg hx
    rw [abs_of_nonneg hlo, abs_of_nonneg hx]
    exact hhi
  · have hnx : 0 ≤ -x := neg_nonneg.mpr hx
    obtain ⟨hlo, hhi⟩ := sin_taylor_bounds_nonneg hnx
    have hodd : Real.sin x - (x - x ^ 3 / 6) = -(Real.sin (-x) - (-x - (-x) ^ 3 / 6)) := by
      rw [Real.sin_neg]
      ring
    rw [hodd, abs_neg, abs_of_nonneg hlo, abs_of_nonpos hx]
    exact hhi

/-- Fifth-order Taylor remainder bound for the cubic approximation
`(2 + 2 γ - K₀ - 4 J) θ + ((K₀ + 16 J) / 6) θ^3` of `alternatingResidual γ K₀ J θ`.
Since `|2 θ|^5 = 32 |θ|^5`, the `2 J sin(2 θ)` term contributes
`2 |J| (32 |θ|^5 / 120) = 64 |J| |θ|^5 / 120`. -/
theorem alternatingResidual_taylor_cubed (γ K₀ J θ : ℝ) :
    |alternatingResidual γ K₀ J θ -
        ((2 + 2 * γ - K₀ - 4 * J) * θ + (K₀ + 16 * J) / 6 * θ ^ 3)| ≤
      (|K₀| + 64 * |J|) / 120 * |θ| ^ 5 := by
  have hid : alternatingResidual γ K₀ J θ -
      ((2 + 2 * γ - K₀ - 4 * J) * θ + (K₀ + 16 * J) / 6 * θ ^ 3) =
      (-K₀) * (Real.sin θ - (θ - θ ^ 3 / 6)) +
        (-2 * J) * (Real.sin (2 * θ) - (2 * θ - (2 * θ) ^ 3 / 6)) := by
    rw [alternatingResidual_def]
    ring
  rw [hid]
  have h1 : |(-K₀) * (Real.sin θ - (θ - θ ^ 3 / 6))| ≤ |K₀| * (|θ| ^ 5 / 120) := by
    rw [abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_left (abs_sin_sub_cubic_le θ) (abs_nonneg K₀)
  have h2 : |(-2 * J) * (Real.sin (2 * θ) - (2 * θ - (2 * θ) ^ 3 / 6))| ≤
      (2 * |J|) * (|2 * θ| ^ 5 / 120) := by
    rw [abs_mul, show |-2 * J| = 2 * |J| by rw [abs_mul]; norm_num]
    exact mul_le_mul_of_nonneg_left (abs_sin_sub_cubic_le (2 * θ)) (by positivity)
  have h2θ : |2 * θ| ^ 5 = 32 * |θ| ^ 5 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_pow]
    norm_num
  have htri := abs_add_le ((-K₀) * (Real.sin θ - (θ - θ ^ 3 / 6)))
    ((-2 * J) * (Real.sin (2 * θ) - (2 * θ - (2 * θ) ^ 3 / 6)))
  calc |(-K₀) * (Real.sin θ - (θ - θ ^ 3 / 6)) +
          (-2 * J) * (Real.sin (2 * θ) - (2 * θ - (2 * θ) ^ 3 / 6))|
      ≤ |K₀| * (|θ| ^ 5 / 120) + (2 * |J|) * (|2 * θ| ^ 5 / 120) := by linarith
    _ = (|K₀| + 64 * |J|) / 120 * |θ| ^ 5 := by
      rw [h2θ]
      ring

/-- The bifurcation condition `R'(0) = 0` recovers the critical curve
`K₀ = criticalCouplingK0 γ J`. -/
theorem alternatingResidual_bifurcation_iff (γ K₀ J : ℝ) :
    deriv (alternatingResidual γ K₀ J) 0 = 0 ↔ K₀ = criticalCouplingK0 γ J := by
  rw [deriv_alternatingResidual_zero, criticalCouplingK0_def]
  constructor <;> intro h <;> linarith

/-- When `0 < K₀`, `0 ≤ J`, and `0 ≤ deriv (alternatingResidual γ K₀ J) 0` (i.e.,
`K₀ ≤ criticalCouplingK0 γ J`), `θ = 0` is the unique real root of
`alternatingResidual γ K₀ J`. -/
theorem alternatingResidual_unique_root_of_nonneg_deriv {γ K₀ J : ℝ}
    (hK₀ : 0 < K₀) (hJ : 0 ≤ J)
    (hderiv : 0 ≤ deriv (alternatingResidual γ K₀ J) 0) (θ : ℝ) :
    alternatingResidual γ K₀ J θ = 0 ↔ θ = 0 := by
  refine ⟨fun hroot ↦ ?_, fun h0 ↦ h0 ▸ alternatingResidual_zero γ K₀ J⟩
  have hpos_imp : ∀ x : ℝ, 0 < x → 0 < alternatingResidual γ K₀ J x := by
    intro x hx
    rw [deriv_alternatingResidual_zero] at hderiv
    have hsin1 : K₀ * Real.sin x < K₀ * x := mul_lt_mul_of_pos_left (Real.sin_lt hx) hK₀
    have hsin2 : 2 * J * Real.sin (2 * x) ≤ 2 * J * (2 * x) :=
      mul_le_mul_of_nonneg_left (le_of_lt (Real.sin_lt (by linarith))) (by positivity)
    have hlin : (K₀ + 4 * J) * x ≤ (1 + γ) * (2 * x) := by
      nlinarith
    rw [alternatingResidual_def]
    linarith
  rcases lt_trichotomy θ 0 with hlt | heq | hgt
  · have hpos := hpos_imp (-θ) (neg_pos.mpr hlt)
    rw [alternatingResidual_neg] at hpos
    linarith
  · exact heq
  · linarith [hpos_imp θ hgt]

/-- When `0 < K₀`, `0 ≤ J`, `-1 < γ`, and `deriv (alternatingResidual γ K₀ J) 0 < 0` (i.e.,
`criticalCouplingK0 γ J < K₀`), `alternatingResidual γ K₀ J` possesses a symmetric pair of
nonzero roots `±θ` with `θ > 0`. -/
theorem alternatingResidual_exists_pos_root_of_neg_deriv {γ K₀ J : ℝ}
    (hK₀ : 0 < K₀) (hJ : 0 ≤ J) (hγ : -1 < γ)
    (hderiv : deriv (alternatingResidual γ K₀ J) 0 < 0) :
    ∃ θ > 0, alternatingResidual γ K₀ J θ = 0 ∧ alternatingResidual γ K₀ J (-θ) = 0 := by
  have h1γ : 0 < 1 + γ := by linarith
  let b : ℝ := (K₀ + 2 * J) / (2 * (1 + γ)) + 1
  have hb_pos : 0 < b := by
    dsimp [b]
    positivity
  have hRb_pos : 0 < alternatingResidual γ K₀ J b := by
    have hs1 : K₀ * Real.sin b ≤ K₀ := by
      simpa using mul_le_mul_of_nonneg_left (Real.sin_le_one b) (le_of_lt hK₀)
    have hs2 : 2 * J * Real.sin (2 * b) ≤ 2 * J := by
      simpa using mul_le_mul_of_nonneg_left (Real.sin_le_one (2 * b)) (by positivity)
    have hlin : (1 + γ) * (2 * b) = K₀ + 2 * J + 2 * (1 + γ) := by
      dsimp [b]
      have h2 : 2 * (1 + γ) ≠ 0 := by linarith
      field_simp [h2]
    rw [alternatingResidual_def]
    linarith
  have hd0 := (hasDerivAt_alternatingResidual γ K₀ J 0).tendsto_slope_zero
  have hd0_nhds : Tendsto (fun t : ℝ ↦ t⁻¹ • (alternatingResidual γ K₀ J (0 + t) -
      alternatingResidual γ K₀ J 0)) (𝓝[>] 0)
      (𝓝 (2 * (1 + γ) - K₀ * Real.cos 0 - 4 * J * Real.cos (2 * 0))) :=
    hd0.mono_left (nhdsWithin_mono 0 (fun _ ht ↦ ne_of_gt ht))
  have hderiv_val : 2 * (1 + γ) - K₀ * Real.cos 0 - 4 * J * Real.cos (2 * 0) < 0 := by
    simpa [deriv_alternatingResidual_zero] using hderiv
  have hev_neg : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ * alternatingResidual γ K₀ J t < 0 := by
    filter_upwards [hd0_nhds (gt_mem_nhds hderiv_val)] with t ht
    simpa [smul_eq_mul, alternatingResidual_zero] using ht
  have hev_lt_b : ∀ᶠ t : ℝ in 𝓝[>] 0, t < b :=
    nhdsWithin_le_nhds (Iio_mem_nhds hb_pos)
  have hev_pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨a, ha_pos, ha_lt_b, ha_slope⟩ :=
    (hev_pos.and (hev_lt_b.and hev_neg)).exists
  have hRa_neg : alternatingResidual γ K₀ J a < 0 := by
    have hmul := mul_lt_mul_of_pos_left ha_slope ha_pos
    rw [mul_zero, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt ha_pos), one_mul] at hmul
    exact hmul
  have hcont : Continuous (alternatingResidual γ K₀ J) := by
    unfold alternatingResidual
    exact (continuous_const.mul (continuous_const.mul continuous_id)).sub
      (continuous_const.mul Real.continuous_sin) |>.sub
      (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
  obtain ⟨θ, hθ_mem, hθ_root⟩ :=
    intermediate_value_Icc (le_of_lt ha_lt_b) hcont.continuousOn
      ⟨le_of_lt hRa_neg, le_of_lt hRb_pos⟩
  refine ⟨θ, lt_of_lt_of_le ha_pos hθ_mem.1, hθ_root, ?_⟩
  rw [alternatingResidual_neg, hθ_root, neg_zero]

/-- For `K₀ > 0` and `J ≥ 0`, `R'''(0) = K₀ + 16 J > 0`, so the period-doubling / pitchfork
bifurcation of the alternating state is supercritical. -/
theorem alternatingResidual_supercritical {γ K₀ J : ℝ} (hK₀ : 0 < K₀) (hJ : 0 ≤ J) :
    0 < deriv (deriv (deriv (alternatingResidual γ K₀ J))) 0 := by
  rw [third_deriv_alternatingResidual_zero]
  linarith

/-- For `K₀ < 0` and `J < 0`, `R'''(0) = K₀ + 16 J < 0`, so the bifurcation becomes
subcritical. -/
theorem alternatingResidual_subcritical {γ K₀ J : ℝ} (hK₀ : K₀ < 0) (hJ : J < 0) :
    deriv (deriv (deriv (alternatingResidual γ K₀ J))) 0 < 0 := by
  rw [third_deriv_alternatingResidual_zero]
  linarith

end BifurcationAnalysis

end Papers.arxiv_2503_13331
