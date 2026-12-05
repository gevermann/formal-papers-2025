module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher J. Lustri, Inês Aniceto,
   Panayotis G. Kevrekidis, "Borel-Padé exponential asymptotics for the discrete nonlinear
   Schrödinger model with next-to-nearest neighbour interactions", arXiv:2506.21120 (v1),
   https://arxiv.org/abs/2506.21120v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Discrete Nonlinear Schrödinger Model with Next-to-Nearest-Neighbour Interactions

This module formalizes the dynamical model, standing-wave reduction, phase/gauge invariance,
fourth-order finite-difference rescaling at `μ = -1 / 16`, and formal Taylor expansion from
Sections 2 and 3 of Lustri, Aniceto, and Kevrekidis (`arXiv:2506.21120v1`).

## Main declarations

- `discreteLaplacian`: second-order discrete Laplacian `(q (n - 1) - 2 * q n + q (n + 1)) / ε ^ 2`.
- `nnnOperator`: combined nearest-neighbour and next-to-nearest-neighbour spatial difference
  operator `(μ / ε ^ 2) * (q (n + 2) - 2 * q n + q (n - 2)) + discreteLaplacian ε q n`.
- `IsDNLSSolution`: time-dependent 1D DNLS equation with NNN coupling (`\eqref{e:Qn}`).
- `IsStationaryDNLS`: stationary lattice equation (`\eqref{e:Qn}` under `Q_n(t) = e^{i t} q_n`).
- `isDNLSSolution_standingWave_iff`: equivalence between time-dependent standing waves and the
  stationary lattice equation for `ε ≠ 0`.
- `isDNLSSolution_fourthOrder_of_mu_eq`: reduction at `μ = -1 / 16` under `F_n = (2 / √3) Q_n`
  and `τ = (3 / 4) t` to the fourth-order central-difference nonlinear Schrödinger equation.
- `taylorEvenSum`, `nnnOperator_ofReal_taylorEvenSum_isBigO`, `taylorEvenSum_neg_one_sixteenth_two`,
  `fourthOrderStencil_ofReal_isBigO`: truncated even Taylor expansion reproducing
  `\eqref{eq:infode}` at order `M` from `nnnOperator` and `O(ε⁴)` consistency of
  `fourthOrderStencil`.
- `fourthOrder_printed_rescaling_counterexample`: concrete staggered-wave counterexample showing
  the printed rescaling `F_n = √3 Q_n / 2`, `τ = 4 t / 3` fails at `μ = -1 / 16`.

## Source correspondence

- `Main_ArXiv.tex`, Section 2 (`\eqref{e:Qn}`, `\eqref{e:Delta2}`,
  lines 175–197) and Section 3 (`\eqref{eq:infode}`, lines 198–218).

## Formalization notes

- In `Main_ArXiv.tex` lines 192–194, the rescaling at `μ = -1 / 16` is written with inverted
  constants `F_n = √3 Q_n / 2`, `τ = 4 t / 3` and repeated `F_n` terms in the five-point stencil.
  Theorem `isDNLSSolution_fourthOrder_of_mu_eq` formalizes the exact rescaling `F_n = (2 / √3) Q_n`
  and `τ = (3 / 4) t` with the five-point fourth-order central-difference stencil, and
  `fourthOrder_printed_rescaling_counterexample` disproves the printed rescaling on a concrete
  solution of `IsDNLSSolution (-1 / 16) 1`.
-/

namespace Papers.arxiv_2506_21120

open Complex

public section

/-- Second-order discrete Laplacian `Δ₂ q_n = (q_{n-1} - 2 q_n + q_{n+1}) / ε^2` with lattice
spacing `ε` (`\eqref{e:Delta2}`). -/
noncomputable def discreteLaplacian (ε : ℝ) (q : ℤ → ℂ) (n : ℤ) : ℂ :=
  (q (n - 1) - 2 * q n + q (n + 1)) / (ε : ℂ) ^ 2

/-- Combined nearest-neighbour and next-to-nearest-neighbour spatial difference operator
`(μ / ε^2) (q_{n+2} - 2 q_n + q_{n-2}) + Δ₂ q_n` (`\eqref{e:Qn}`). -/
noncomputable def nnnOperator (μ ε : ℝ) (q : ℤ → ℂ) (n : ℤ) : ℂ :=
  (μ : ℂ) / (ε : ℂ) ^ 2 * (q (n + 2) - 2 * q n + q (n - 2)) + discreteLaplacian ε q n

/-- Five-point fourth-order central-difference spatial operator
`(-F_{n-2} + 16 F_{n-1} - 30 F_n + 16 F_{n+1} - F_{n+2}) / (12 ε^2)`. -/
noncomputable def fourthOrderStencil (ε : ℝ) (F : ℤ → ℂ) (n : ℤ) : ℂ :=
  (-(1 / 12 : ℂ) * F (n - 2) + (4 / 3 : ℂ) * F (n - 1) - (5 / 2 : ℂ) * F n +
    (4 / 3 : ℂ) * F (n + 1) - (1 / 12 : ℂ) * F (n + 2)) / (ε : ℂ) ^ 2

/-- Time-dependent 1D discrete nonlinear Schrödinger equation with next-to-nearest-neighbour
interactions (`\eqref{e:Qn}`). -/
@[expose] def IsDNLSSolution (μ ε : ℝ) (Q : ℤ → ℝ → ℂ) : Prop :=
  ∀ (n : ℤ) (t : ℝ),
    DifferentiableAt ℝ (Q n) t ∧
      nnnOperator μ ε (fun k ↦ Q k t) n + Complex.I * deriv (Q n) t +
        ((‖Q n t‖ : ℂ) ^ 2) * Q n t = 0

/-- Stationary 1D discrete nonlinear Schrödinger equation with next-to-nearest-neighbour
interactions (line 201). -/
@[expose] def IsStationaryDNLS (μ ε : ℝ) (q : ℤ → ℂ) : Prop :=
  ∀ n : ℤ, nnnOperator μ ε q n + (((‖q n‖ : ℂ) ^ 2) - 1) * q n = 0

/-- Standing-wave ansatz `Q_n(t) = e^{i t} q_n` (line 199). -/
noncomputable def standingWave (q : ℤ → ℂ) (n : ℤ) (t : ℝ) : ℂ :=
  Complex.exp (Complex.I * (t : ℂ)) * q n

/-- Rescaled field `F_n(τ) = (2 / √3) Q_n((4 / 3) τ)` for the fourth-order central-difference
reduction at `μ = -1 / 16` (lines 192–196, corrected rescaling). -/
noncomputable def fourthOrderRescaled (Q : ℤ → ℝ → ℂ) (n : ℤ) (τ : ℝ) : ℂ :=
  ((2 / Real.sqrt 3 : ℝ) : ℂ) * Q n ((4 / 3 : ℝ) * τ)

/-- Truncated continuum Taylor operator of order `M` corresponding to `\eqref{eq:infode}`:
`2 ∑_{m=1}^M ((1 + 2^{2m} μ) ε^{2m-2} / (2m)!) d^{2m}q / dz^{2m}`. -/
noncomputable def taylorEvenSum (μ ε : ℝ) (M : ℕ) (q : ℝ → ℝ) (z : ℝ) : ℝ :=
  2 * ∑ m ∈ Finset.Icc 1 M,
    ((1 + (2 : ℝ) ^ (2 * m) * μ) * ε ^ (2 * m - 2) / ((2 * m).factorial : ℝ)) *
      iteratedDeriv (2 * m) q z

theorem discreteLaplacian_def (ε : ℝ) (q : ℤ → ℂ) (n : ℤ) :
    discreteLaplacian ε q n = (q (n - 1) - 2 * q n + q (n + 1)) / (ε : ℂ) ^ 2 := by
  rfl

theorem nnnOperator_def (μ ε : ℝ) (q : ℤ → ℂ) (n : ℤ) :
    nnnOperator μ ε q n =
      (μ : ℂ) / (ε : ℂ) ^ 2 * (q (n + 2) - 2 * q n + q (n - 2)) + discreteLaplacian ε q n := by
  rfl

theorem fourthOrderStencil_def (ε : ℝ) (F : ℤ → ℂ) (n : ℤ) :
    fourthOrderStencil ε F n =
      (-(1 / 12 : ℂ) * F (n - 2) + (4 / 3 : ℂ) * F (n - 1) - (5 / 2 : ℂ) * F n +
        (4 / 3 : ℂ) * F (n + 1) - (1 / 12 : ℂ) * F (n + 2)) / (ε : ℂ) ^ 2 := by
  rfl

theorem standingWave_apply (q : ℤ → ℂ) (n : ℤ) (t : ℝ) :
    standingWave q n t = Complex.exp (Complex.I * (t : ℂ)) * q n := by
  rfl

theorem fourthOrderRescaled_apply (Q : ℤ → ℝ → ℂ) (n : ℤ) (τ : ℝ) :
    fourthOrderRescaled Q n τ = ((2 / Real.sqrt 3 : ℝ) : ℂ) * Q n ((4 / 3 : ℝ) * τ) := by
  rfl

theorem taylorEvenSum_def (μ ε : ℝ) (M : ℕ) (q : ℝ → ℝ) (z : ℝ) :
    taylorEvenSum μ ε M q z =
      2 * ∑ m ∈ Finset.Icc 1 M,
        ((1 + (2 : ℝ) ^ (2 * m) * μ) * ε ^ (2 * m - 2) / ((2 * m).factorial : ℝ)) *
          iteratedDeriv (2 * m) q z := by
  rfl

/-- Linearity of `discreteLaplacian` under scalar multiplication. -/
@[simp]
theorem discreteLaplacian_const_mul (ε : ℝ) (c : ℂ) (q : ℤ → ℂ) (n : ℤ) :
    discreteLaplacian ε (fun k ↦ c * q k) n = c * discreteLaplacian ε q n := by
  simp only [discreteLaplacian_def]
  ring

/-- Linearity of `nnnOperator` under scalar multiplication. -/
@[simp]
theorem nnnOperator_const_mul (μ ε : ℝ) (c : ℂ) (q : ℤ → ℂ) (n : ℤ) :
    nnnOperator μ ε (fun k ↦ c * q k) n = c * nnnOperator μ ε q n := by
  simp only [nnnOperator_def, discreteLaplacian_def]
  ring

/-- Phase/gauge invariance of the stationary NNN DNLS equation (`q_n ↦ e^{i θ} q_n`, line 218). -/
theorem isStationaryDNLS_phase_mul {μ ε : ℝ} {q : ℤ → ℂ} (θ : ℝ)
    (hq : IsStationaryDNLS μ ε q) :
    IsStationaryDNLS μ ε (fun n ↦ Complex.exp (Complex.I * (θ : ℂ)) * q n) := by
  intro n
  have hnorm : ‖Complex.exp (Complex.I * (θ : ℂ)) * q n‖ = ‖q n‖ := by
    rw [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  rw [nnnOperator_const_mul, hnorm]
  have h1 : Complex.exp (Complex.I * (θ : ℂ)) * nnnOperator μ ε q n +
      (((‖q n‖ : ℂ) ^ 2) - 1) * (Complex.exp (Complex.I * (θ : ℂ)) * q n) =
      Complex.exp (Complex.I * (θ : ℂ)) *
        (nnnOperator μ ε q n + (((‖q n‖ : ℂ) ^ 2) - 1) * q n) := by
    ring
  rw [h1, hq n, mul_zero]

private lemma hasDerivAt_standingWave (q : ℤ → ℂ) (n : ℤ) (t : ℝ) :
    HasDerivAt (standingWave q n) (Complex.I * standingWave q n t) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ)) Complex.I t := by
    simpa using ((hasDerivAt_id t).ofReal_comp).const_mul Complex.I
  have h2 : HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ)))
      (Complex.exp (Complex.I * (t : ℂ)) * Complex.I) t :=
    h1.cexp
  have h3 : HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ)) * q n)
      ((Complex.exp (Complex.I * (t : ℂ)) * Complex.I) * q n) t :=
    h2.mul_const (q n)
  convert h3 using 1
  · ext s; rfl
  · simp only [standingWave_apply]; ring

/-- Standing-wave reduction (`Q_n(t) = e^{i t} q_n`): a standing wave solves the time-dependent
NNN DNLS equation (`\eqref{e:Qn}`) if and only if its spatial profile `q_n` solves the stationary
NNN DNLS equation (`IsStationaryDNLS`, line 201). -/
theorem isDNLSSolution_standingWave_iff (μ ε : ℝ) (q : ℤ → ℂ) :
    IsDNLSSolution μ ε (standingWave q) ↔ IsStationaryDNLS μ ε q := by
  constructor
  · intro hQ n
    have h0 := (hQ n 0).2
    have hderiv : deriv (standingWave q n) 0 = Complex.I * q n := by
      rw [(hasDerivAt_standingWave q n 0).deriv]
      simp [standingWave_apply]
    have hsw0 : (fun k ↦ standingWave q k 0) = q := by
      ext k
      simp [standingWave_apply]
    rw [hsw0, hderiv] at h0
    simp only [standingWave_apply, ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at h0
    convert h0 using 1
    have hI2 : Complex.I * (Complex.I * q n) = -q n := by
      calc
        Complex.I * (Complex.I * q n) = (Complex.I * Complex.I) * q n := by ring
        _ = (-1) * q n := by rw [Complex.I_mul_I]
        _ = -q n := by ring
    rw [hI2]
    ring
  · intro hq n t
    refine ⟨(hasDerivAt_standingWave q n t).differentiableAt, ?_⟩
    rw [(hasDerivAt_standingWave q n t).deriv]
    have hsw : (fun k ↦ standingWave q k t) =
        fun k ↦ Complex.exp (Complex.I * (t : ℂ)) * q k := rfl
    rw [hsw, nnnOperator_const_mul]
    have hnorm : ‖standingWave q n t‖ = ‖q n‖ := by
      simp only [standingWave_apply, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
    rw [hnorm]
    have hI2 : Complex.I * (Complex.I * standingWave q n t) = -standingWave q n t := by
      calc
        Complex.I * (Complex.I * standingWave q n t) =
            (Complex.I * Complex.I) * standingWave q n t := by ring
        _ = (-1) * standingWave q n t := by rw [Complex.I_mul_I]
        _ = -standingWave q n t := by ring
    rw [hI2]
    have hfactor : Complex.exp (Complex.I * (t : ℂ)) * nnnOperator μ ε q n +
        -standingWave q n t + ((‖q n‖ : ℂ) ^ 2) * standingWave q n t =
        Complex.exp (Complex.I * (t : ℂ)) *
          (nnnOperator μ ε q n + (((‖q n‖ : ℂ) ^ 2) - 1) * q n) := by
      simp only [standingWave_apply]
      ring
    rw [hfactor, hq n, mul_zero]

/-- Unconditional non-degenerate staggered real lattice profile witnessing `IsStationaryDNLS` for
any `μ : ℝ` and `ε ≠ 0`: `q_n = (-1)^n √(1 + 4 / ε^2)`. -/
theorem isStationaryDNLS_staggered_witness {μ ε : ℝ} (hε : ε ≠ 0) :
    let a : ℝ := Real.sqrt (1 + 4 / ε ^ 2)
    let q : ℤ → ℂ := fun n ↦ ((-1 : ℂ) ^ n) * (a : ℂ)
    IsStationaryDNLS μ ε q ∧ q 0 ≠ q 1 ∧ q 0 ≠ 0 := by
  intro a q
  have ha_pos : 0 < 1 + 4 / ε ^ 2 := by positivity
  have ha_sq : (a : ℂ) ^ 2 = ((1 + 4 / ε ^ 2 : ℝ) : ℂ) := by
    have hr : a ^ 2 = 1 + 4 / ε ^ 2 := Real.sq_sqrt ha_pos.le
    exact_mod_cast hr
  have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ha_pos).ne'
  refine ⟨?_, ?_, ?_⟩
  · intro n
    have hnn : nnnOperator μ ε q n = -((4 / ε ^ 2 : ℝ) : ℂ) * q n := by
      simp only [nnnOperator_def, discreteLaplacian_def, q]
      have hz2 : (-1 : ℂ) ^ (n + 2) = (-1 : ℂ) ^ n := by
        rw [zpow_add₀ (by norm_num), show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, mul_one]
      have hzm2 : (-1 : ℂ) ^ (n - 2) = (-1 : ℂ) ^ n := by
        rw [zpow_sub₀ (by norm_num), show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, div_one]
      have hzp1 : (-1 : ℂ) ^ (n + 1) = -((-1 : ℂ) ^ n) := by
        rw [zpow_add₀ (by norm_num), zpow_one]; ring
      have hzm1 : (-1 : ℂ) ^ (n - 1) = -((-1 : ℂ) ^ n) := by
        rw [zpow_sub₀ (by norm_num), zpow_one]; ring
      rw [hz2, hzm2, hzp1, hzm1]
      have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε
      push_cast
      field_simp
      ring
    have hnorm : ‖q n‖ = a := by
      rw [show q n = ((-1 : ℂ) ^ n) * (a : ℂ) by rfl, norm_mul, norm_zpow, norm_neg, norm_one,
        one_zpow, one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    rw [hnn, hnorm, ha_sq]
    push_cast
    ring
  · simp only [q, zpow_zero, zpow_one, one_mul, neg_mul, ne_eq]
    intro h
    have h2 : (2 : ℂ) * (a : ℂ) = 0 := by linear_combination h
    exact ha_ne ((mul_eq_zero.mp h2).resolve_left (by norm_num))
  · simp only [q, zpow_zero, one_mul, ne_eq]
    exact ha_ne

/-- Algebraic identity relating the NNN spatial operator at `μ = -1 / 16` to the five-point
fourth-order central-difference stencil: `(4 / 3) * nnnOperator (-1 / 16) ε q n =
fourthOrderStencil ε q n`. -/
theorem four_thirds_nnnOperator_neg_one_sixteenth (ε : ℝ) (q : ℤ → ℂ) (n : ℤ) :
    (4 / 3 : ℂ) * nnnOperator (-1 / 16) ε q n = fourthOrderStencil ε q n := by
  simp only [nnnOperator_def, discreteLaplacian_def, fourthOrderStencil_def,
    Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  ring

/-- At `μ = -1 / 16`, rescaling `F_n(τ) = (2 / √3) Q_n((4 / 3) τ)` transforms any solution `Q` of
the NNN DNLS equation (`\eqref{e:Qn}`) into a solution of the fourth-order central-difference
nonlinear Schrödinger equation (lines 192–196). -/
theorem isDNLSSolution_fourthOrder_of_mu_eq {ε : ℝ} {Q : ℤ → ℝ → ℂ}
    (hQ : IsDNLSSolution (-1 / 16) ε Q) (n : ℤ) (τ : ℝ) :
    DifferentiableAt ℝ (fourthOrderRescaled Q n) τ ∧
      Complex.I * deriv (fourthOrderRescaled Q n) τ +
        fourthOrderStencil ε (fun k ↦ fourthOrderRescaled Q k τ) n +
        ((‖fourthOrderRescaled Q n τ‖ : ℂ) ^ 2) * fourthOrderRescaled Q n τ = 0 := by
  let t : ℝ := (4 / 3 : ℝ) * τ
  let c : ℂ := ((2 / Real.sqrt 3 : ℝ) : ℂ)
  have hc_real : (2 / Real.sqrt 3 : ℝ) ^ 2 = 4 / 3 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hc_sq : c ^ 2 = (4 / 3 : ℂ) := by
    have : ((2 / Real.sqrt 3 : ℝ) ^ 2 : ℂ) = ((4 / 3 : ℝ) : ℂ) := by exact_mod_cast hc_real
    simpa [c] using this
  have hQt := hQ n t
  have hscale : HasDerivAt (fun s : ℝ ↦ (4 / 3 : ℝ) * s) (4 / 3 : ℝ) τ := by
    simpa using (hasDerivAt_id τ).const_mul (4 / 3 : ℝ)
  have hcomp : HasDerivAt (fun s : ℝ ↦ Q n ((4 / 3 : ℝ) * s))
      (deriv (Q n) t * ((4 / 3 : ℝ) : ℂ)) τ := by
    have h1 := HasDerivAt.scomp τ hQt.1.hasDerivAt hscale
    rw [Complex.real_smul] at h1
    convert h1 using 1
    · ext s; rfl
    · push_cast; ring
  have hF : HasDerivAt (fourthOrderRescaled Q n)
      (c * (deriv (Q n) t * ((4 / 3 : ℝ) : ℂ))) τ := by
    have h1 := hcomp.const_mul c
    have hfun : (fun s : ℝ ↦ c * Q n ((4 / 3 : ℝ) * s)) = fourthOrderRescaled Q n := rfl
    rwa [hfun] at h1
  refine ⟨hF.differentiableAt, ?_⟩
  rw [hF.deriv]
  have hFval : fourthOrderRescaled Q n τ = c * Q n t := rfl
  have hFslice : (fun k ↦ fourthOrderRescaled Q k τ) = fun k ↦ c * Q k t := rfl
  rw [hFslice, hFval]
  have hstencil : fourthOrderStencil ε (fun k ↦ c * Q k t) n =
      c * fourthOrderStencil ε (fun k ↦ Q k t) n := by
    simp only [fourthOrderStencil_def]
    ring
  rw [hstencil, ← four_thirds_nnnOperator_neg_one_sixteenth]
  have hnorm : ((‖c * Q n t‖ : ℂ) ^ 2) = (4 / 3 : ℂ) * ((‖Q n t‖ : ℂ) ^ 2) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    push_cast
    calc
      ((2 / (Real.sqrt 3 : ℂ)) * (‖Q n t‖ : ℂ)) ^ 2 =
          c ^ 2 * ((‖Q n t‖ : ℂ) ^ 2) := by
        simp only [c]
        push_cast
        ring
      _ = (4 / 3 : ℂ) * ((‖Q n t‖ : ℂ) ^ 2) := by rw [hc_sq]
  rw [hnorm]
  have hfactor : Complex.I * (c * (deriv (Q n) t * ((4 / 3 : ℝ) : ℂ))) +
      c * ((4 / 3 : ℂ) * nnnOperator (-1 / 16) ε (fun k ↦ Q k t) n) +
      (4 / 3 : ℂ) * ((‖Q n t‖ : ℂ) ^ 2) * (c * Q n t) =
      c * (4 / 3 : ℂ) *
        (nnnOperator (-1 / 16) ε (fun k ↦ Q k t) n + Complex.I * deriv (Q n) t +
          ((‖Q n t‖ : ℂ) ^ 2) * Q n t) := by
    push_cast
    ring
  rw [hfactor, hQt.2, mul_zero]

private lemma taylorWithinEval_univ_eq_sum (q : ℝ → ℝ) (z x : ℝ) :
    ∀ n : ℕ, taylorWithinEval q n Set.univ z x =
      ∑ i ∈ Finset.range (n + 1), (x - z) ^ i * (i.factorial : ℝ)⁻¹ * iteratedDeriv i q z
  | 0 => by
    simp
  | n + 1 => by
    rw [taylorWithinEval_succ, taylorWithinEval_univ_eq_sum q z x n,
      Finset.sum_range_succ _ (n + 1), iteratedDerivWithin_univ, smul_eq_mul,
      Nat.factorial_succ, Nat.cast_mul, mul_inv]
    have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast at hn1 ⊢
    field_simp

/-- Even-order finite-difference Taylor polynomial identity for real-valued smooth functions:
for any `q : ℝ → ℝ` with `ContDiff ℝ (2 * M + 1) q`, the symmetric combination
`q (z + h) - 2 * q z + q (z - h)` equals `2 ∑_{m=1}^M (h^{2m} / (2m)!) q^{(2m)}(z) + O(h^{2M+1})`
as `h → 0` (`\eqref{eq:infode}`). -/
theorem symmetric_second_diff_isBigO {M : ℕ} {q : ℝ → ℝ}
    (hq : ContDiff ℝ (2 * M + 1) q) (z : ℝ) :
    (fun h : ℝ ↦ (q (z + h) - 2 * q z + q (z - h)) -
      2 * ∑ m ∈ Finset.Icc 1 M, (h ^ (2 * m) / ((2 * m).factorial : ℝ)) *
        iteratedDeriv (2 * m) q z) =O[nhds 0] fun h : ℝ ↦ h ^ (2 * M + 1) := by
  have hplus0 := taylor_isLittleO_univ (n := 2 * M + 1) (x₀ := z) hq
  have hshift : Filter.Tendsto (fun h : ℝ ↦ z + h) (nhds 0) (nhds z) := by
    convert (tendsto_const_nhds (x := z)).add (Filter.tendsto_id (x := nhds (0 : ℝ))) using 1
    · ext h; simp
    · rw [add_zero]
  have hplus : (fun h : ℝ ↦ q (z + h) - taylorWithinEval q (2 * M + 1) Set.univ z (z + h))
      =o[nhds 0] fun h : ℝ ↦ h ^ (2 * M + 1) := by
    simpa [Function.comp_def] using hplus0.comp_tendsto hshift
  have hneg : Filter.Tendsto (fun h : ℝ ↦ -h) (nhds 0) (nhds 0) := by
    simpa using (continuous_neg.tendsto (0 : ℝ))
  have hshift_neg : Filter.Tendsto (fun h : ℝ ↦ z - h) (nhds 0) (nhds z) := by
    convert (tendsto_const_nhds (x := z)).add hneg using 1
    ext h; simp
  have hminus0 := hplus0.comp_tendsto hshift_neg
  have hminus : (fun h : ℝ ↦ q (z - h) - taylorWithinEval q (2 * M + 1) Set.univ z (z - h))
      =o[nhds 0] fun h : ℝ ↦ h ^ (2 * M + 1) := by
    have h1 : (fun h : ℝ ↦ q (z - h) - taylorWithinEval q (2 * M + 1) Set.univ z (z - h))
        =o[nhds 0] fun h : ℝ ↦ (-h) ^ (2 * M + 1) := by
      simpa [Function.comp_def] using hminus0
    have h2 : (fun h : ℝ ↦ (-h) ^ (2 * M + 1)) =O[nhds 0] fun h : ℝ ↦ h ^ (2 * M + 1) := by
      have : ∀ h : ℝ, (-h) ^ (2 * M + 1) = -(h ^ (2 * M + 1)) := fun h ↦ by
        rw [neg_pow, Odd.neg_one_pow ⟨M, rfl⟩, neg_mul, one_mul]
      simp_rw [this]
      exact (Asymptotics.isBigO_refl (fun h : ℝ ↦ h ^ (2 * M + 1)) (nhds 0)).neg_left
    exact h1.trans_isBigO h2
  have hsum := hplus.add hminus
  have heven : ∀ h : ℝ,
      (taylorWithinEval q (2 * M + 1) Set.univ z (z + h) - q z) +
        (taylorWithinEval q (2 * M + 1) Set.univ z (z - h) - q z) =
      2 * ∑ m ∈ Finset.Icc 1 M,
        (h ^ (2 * m) / ((2 * m).factorial : ℝ)) * iteratedDeriv (2 * m) q z := by
    intro h
    rw [taylorWithinEval_univ_eq_sum, taylorWithinEval_univ_eq_sum]
    have hsplit : ∀ k ∈ Finset.range (2 * M + 2),
        ((z + h - z) ^ k * (↑k.factorial)⁻¹ * iteratedDeriv k q z -
            q z * (if k = 0 then 1 else 0)) +
          ((z - h - z) ^ k * (↑k.factorial)⁻¹ * iteratedDeriv k q z -
            q z * (if k = 0 then 1 else 0)) =
        if Even k then
          if k = 0 then 0
          else 2 * (h ^ k / (k.factorial : ℝ)) * iteratedDeriv k q z
        else 0 := by
      intro k _
      rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
      · rcases m with _ | m
        · simp
        · have hne : 2 * (m + 1) ≠ 0 := by omega
          have hev : Even (2 * (m + 1)) := ⟨m + 1, by omega⟩
          simp only [hne, ↓reduceIte, hev, add_sub_cancel_left, sub_sub_cancel_left, neg_pow,
            hev.neg_one_pow, one_mul, div_eq_mul_inv]
          ring
      · have hne : 2 * m + 1 ≠ 0 := by omega
        have hodd : ¬ Even (2 * m + 1) := by
          rw [Nat.not_even_iff_odd]
          exact ⟨m, rfl⟩
        simp only [hne, ↓reduceIte, hodd, add_sub_cancel_left, sub_sub_cancel_left, neg_pow,
          Odd.neg_one_pow ⟨m, rfl⟩, neg_mul, one_mul]
        ring
    have h0mem : (0 : ℕ) ∈ Finset.range (2 * M + 2) := Finset.mem_range.mpr (by omega)
    have hrew : (∑ i ∈ Finset.range (2 * M + 2),
        (z + h - z) ^ i * (↑i.factorial)⁻¹ * iteratedDeriv i q z) - q z +
        ((∑ i ∈ Finset.range (2 * M + 2),
          (z - h - z) ^ i * (↑i.factorial)⁻¹ * iteratedDeriv i q z) - q z) =
        ∑ i ∈ Finset.range (2 * M + 2),
          (((z + h - z) ^ i * (↑i.factorial)⁻¹ * iteratedDeriv i q z -
              q z * (if i = 0 then 1 else 0)) +
            ((z - h - z) ^ i * (↑i.factorial)⁻¹ * iteratedDeriv i q z -
              q z * (if i = 0 then 1 else 0))) := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', h0mem, ↓reduceIte]
    rw [hrew, Finset.sum_congr rfl hsplit, Finset.mul_sum]
    have hbij : ∀ K : ℕ, ∑ i ∈ Finset.range (2 * K + 2),
          (if Even i then if i = 0 then (0 : ℝ)
            else 2 * (h ^ i / (i.factorial : ℝ)) * iteratedDeriv i q z else 0) =
        ∑ m ∈ Finset.Icc 1 K,
          2 * (h ^ (2 * m) / ((2 * m).factorial : ℝ)) * iteratedDeriv (2 * m) q z := by
      intro K
      induction K with
      | zero => simp [Finset.sum_range_succ]
      | succ K ih =>
        have h1 : 2 * (K + 1) + 2 = (2 * K + 2) + 2 := by omega
        rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, ih]
        have hodd : ¬ Even (2 * K + 3) := by
          rw [Nat.not_even_iff_odd]; exact ⟨K + 1, by omega⟩
        have hev : Even (2 * K + 2) := ⟨K + 1, by omega⟩
        have hne : 2 * K + 2 ≠ 0 := by omega
        have hIcc : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp)]
        have h2k : 2 * (K + 1) = 2 * K + 2 := by omega
        simp only [hodd, ↓reduceIte, hev, hne, add_zero, h2k]
        ring
    convert hbij M using 1
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  have hfinal : (fun h : ℝ ↦ (q (z + h) - 2 * q z + q (z - h)) -
      2 * ∑ m ∈ Finset.Icc 1 M, (h ^ (2 * m) / ((2 * m).factorial : ℝ)) *
        iteratedDeriv (2 * m) q z) =
      fun h : ℝ ↦ (q (z + h) - taylorWithinEval q (2 * M + 1) Set.univ z (z + h)) +
        (q (z - h) - taylorWithinEval q (2 * M + 1) Set.univ z (z - h)) := by
    ext h
    have := heven h
    linarith
  rw [hfinal]
  exact hsum.isBigO

/-- Continuum Taylor expansion of `nnnOperator` (`\eqref{eq:infode}`, line 205): for any smooth
real profile `q : ℝ → ℝ` (`ContDiff ℝ (2 * M + 3) q`), sampling `q(z + ε n)` on the lattice
satisfies `nnnOperator μ ε (fun n ↦ (q (z + ε * n) : ℂ)) 0 = taylorEvenSum μ ε (M + 1) q z +
O(ε^{2M+1})` as `ε → 0` (`ε ≠ 0`). -/
theorem nnnOperator_ofReal_taylorEvenSum_isBigO (μ : ℝ) {M : ℕ} {q : ℝ → ℝ}
    (hq : ContDiff ℝ (2 * M + 3) q) (z : ℝ) :
    (fun ε : ℝ ↦ nnnOperator μ ε (fun n : ℤ ↦ (q (z + ε * (n : ℝ)) : ℂ)) 0 -
      (taylorEvenSum μ ε (M + 1) q z : ℂ)) =O[nhdsWithin 0 {(0 : ℝ)}ᶜ]
      fun ε : ℝ ↦ ε ^ (2 * M + 1) := by
  have hq' : ContDiff ℝ (2 * (M + 1) + 1) q := by
    have heq : (2 * ((M : WithTop ℕ∞) + 1) + 1) = 2 * (M : WithTop ℕ∞) + 3 := by
      rw [mul_add, mul_one, add_assoc]
      rfl
    rwa [heq]
  have h1 : (fun ε : ℝ ↦ (q (z + ε) - 2 * q z + q (z - ε)) -
      2 * ∑ m ∈ Finset.Icc 1 (M + 1), (ε ^ (2 * m) / ((2 * m).factorial : ℝ)) *
        iteratedDeriv (2 * m) q z) =O[nhds 0] fun ε : ℝ ↦ ε ^ (2 * M + 3) := by
    simpa [show 2 * (M + 1) + 1 = 2 * M + 3 by omega] using symmetric_second_diff_isBigO hq' z
  have h2_comp : Filter.Tendsto (fun ε : ℝ ↦ 2 * ε) (nhds (0 : ℝ)) (nhds 0) := by
    simpa using (Filter.tendsto_id (x := nhds (0 : ℝ))).const_mul (2 : ℝ)
  have h2_scale : (fun ε : ℝ ↦ ((2 * ε) ^ (2 * M + 3))) =O[nhds 0] fun ε : ℝ ↦ ε ^ (2 * M + 3) := by
    have hconst : (fun ε : ℝ ↦ (2 * ε) ^ (2 * M + 3)) =
        fun ε : ℝ ↦ (2 : ℝ) ^ (2 * M + 3) * ε ^ (2 * M + 3) := by
      ext ε
      ring
    rw [hconst]
    exact (Asymptotics.isBigO_refl _ _).const_mul_left _
  have h2 : (fun ε : ℝ ↦ (q (z + 2 * ε) - 2 * q z + q (z - 2 * ε)) -
      2 * ∑ m ∈ Finset.Icc 1 (M + 1), ((2 * ε) ^ (2 * m) / ((2 * m).factorial : ℝ)) *
        iteratedDeriv (2 * m) q z) =O[nhds 0] fun ε : ℝ ↦ ε ^ (2 * M + 3) :=
    (h1.comp_tendsto h2_comp).trans h2_scale
  have hcomb : (fun ε : ℝ ↦
      μ * ((q (z + 2 * ε) - 2 * q z + q (z - 2 * ε)) -
        2 * ∑ m ∈ Finset.Icc 1 (M + 1),
          ((2 * ε) ^ (2 * m) / ((2 * m).factorial : ℝ)) * iteratedDeriv (2 * m) q z) +
      ((q (z + ε) - 2 * q z + q (z - ε)) -
        2 * ∑ m ∈ Finset.Icc 1 (M + 1),
          (ε ^ (2 * m) / ((2 * m).factorial : ℝ)) * iteratedDeriv (2 * m) q z)) =O[nhds 0]
      fun ε : ℝ ↦ ε ^ (2 * M + 3) :=
    (h2.const_mul_left μ).add h1
  have hcomb_within := hcomb.mono (inf_le_left (b := Filter.principal {(0 : ℝ)}ᶜ))
  have hdiv : (fun ε : ℝ ↦ (ε ^ 2)⁻¹ *
      (μ * ((q (z + 2 * ε) - 2 * q z + q (z - 2 * ε)) -
        2 * ∑ m ∈ Finset.Icc 1 (M + 1),
          ((2 * ε) ^ (2 * m) / ((2 * m).factorial : ℝ)) * iteratedDeriv (2 * m) q z) +
      ((q (z + ε) - 2 * q z + q (z - ε)) -
        2 * ∑ m ∈ Finset.Icc 1 (M + 1),
          (ε ^ (2 * m) / ((2 * m).factorial : ℝ)) * iteratedDeriv (2 * m) q z)))
      =O[nhdsWithin 0 {(0 : ℝ)}ᶜ]
      fun ε : ℝ ↦ (ε ^ 2)⁻¹ * ε ^ (2 * M + 3) :=
    (Asymptotics.isBigO_refl (fun ε : ℝ ↦ (ε ^ 2)⁻¹) _).mul hcomb_within
  have hreal_eq : ∀ ε ∈ ({(0 : ℝ)}ᶜ : Set ℝ),
      (ε ^ 2)⁻¹ *
        (μ * ((q (z + 2 * ε) - 2 * q z + q (z - 2 * ε)) -
          2 * ∑ m ∈ Finset.Icc 1 (M + 1),
            ((2 * ε) ^ (2 * m) / ((2 * m).factorial : ℝ)) * iteratedDeriv (2 * m) q z) +
        ((q (z + ε) - 2 * q z + q (z - ε)) -
          2 * ∑ m ∈ Finset.Icc 1 (M + 1),
            (ε ^ (2 * m) / ((2 * m).factorial : ℝ)) * iteratedDeriv (2 * m) q z)) =
        (μ / ε ^ 2 * (q (z + 2 * ε) - 2 * q z + q (z - 2 * ε)) +
          (q (z - ε) - 2 * q z + q (z + ε)) / ε ^ 2) - taylorEvenSum μ ε (M + 1) q z := by
    intro ε hε
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hε
    have hsum : μ * (2 * ∑ m ∈ Finset.Icc 1 (M + 1),
          ((2 * ε) ^ (2 * m) / ((2 * m).factorial : ℝ)) * iteratedDeriv (2 * m) q z) +
        2 * ∑ m ∈ Finset.Icc 1 (M + 1),
          (ε ^ (2 * m) / ((2 * m).factorial : ℝ)) * iteratedDeriv (2 * m) q z =
        ε ^ 2 * taylorEvenSum μ ε (M + 1) q z := by
      rw [taylorEvenSum_def, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.mem_Icc] at hm
      have hpow : ε ^ (2 * m) = ε ^ 2 * ε ^ (2 * m - 2) := by
        rw [← pow_add, show 2 + (2 * m - 2) = 2 * m by omega]
      rw [mul_pow, hpow]
      ring
    have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε
    calc
      (ε ^ 2)⁻¹ *
          (μ * ((q (z + 2 * ε) - 2 * q z + q (z - 2 * ε)) -
            2 * ∑ m ∈ Finset.Icc 1 (M + 1),
              ((2 * ε) ^ (2 * m) / ((2 * m).factorial : ℝ)) * iteratedDeriv (2 * m) q z) +
          ((q (z + ε) - 2 * q z + q (z - ε)) -
            2 * ∑ m ∈ Finset.Icc 1 (M + 1),
              (ε ^ (2 * m) / ((2 * m).factorial : ℝ)) * iteratedDeriv (2 * m) q z)) =
          (ε ^ 2)⁻¹ * ((μ * (q (z + 2 * ε) - 2 * q z + q (z - 2 * ε)) +
            (q (z - ε) - 2 * q z + q (z + ε))) -
            (μ * (2 * ∑ m ∈ Finset.Icc 1 (M + 1),
              ((2 * ε) ^ (2 * m) / ((2 * m).factorial : ℝ)) * iteratedDeriv (2 * m) q z) +
            2 * ∑ m ∈ Finset.Icc 1 (M + 1),
              (ε ^ (2 * m) / ((2 * m).factorial : ℝ)) * iteratedDeriv (2 * m) q z)) := by ring
      _ = (ε ^ 2)⁻¹ * ((μ * (q (z + 2 * ε) - 2 * q z + q (z - 2 * ε)) +
            (q (z - ε) - 2 * q z + q (z + ε))) - ε ^ 2 * taylorEvenSum μ ε (M + 1) q z) := by
        rw [hsum]
      _ = (μ / ε ^ 2 * (q (z + 2 * ε) - 2 * q z + q (z - 2 * ε)) +
            (q (z - ε) - 2 * q z + q (z + ε)) / ε ^ 2) - taylorEvenSum μ ε (M + 1) q z := by
        field_simp
  have hcomplex : (fun ε : ℝ ↦ nnnOperator μ ε (fun n : ℤ ↦ (q (z + ε * (n : ℝ)) : ℂ)) 0 -
      (taylorEvenSum μ ε (M + 1) q z : ℂ)) =ᶠ[nhdsWithin 0 {(0 : ℝ)}ᶜ]
      fun ε : ℝ ↦ (((ε ^ 2)⁻¹ *
        (μ * ((q (z + 2 * ε) - 2 * q z + q (z - 2 * ε)) -
          2 * ∑ m ∈ Finset.Icc 1 (M + 1),
            ((2 * ε) ^ (2 * m) / ((2 * m).factorial : ℝ)) * iteratedDeriv (2 * m) q z) +
        ((q (z + ε) - 2 * q z + q (z - ε)) -
          2 * ∑ m ∈ Finset.Icc 1 (M + 1),
            (ε ^ (2 * m) / ((2 * m).factorial : ℝ)) * iteratedDeriv (2 * m) q z)) : ℝ) : ℂ) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [hreal_eq ε hε]
    simp only [nnnOperator_def, discreteLaplacian_def, Int.cast_zero, zero_add, zero_sub,
      Int.cast_ofNat, Int.cast_neg, Int.cast_one, mul_neg_one, mul_one, mul_zero, add_zero,
      ← sub_eq_add_neg, show z + ε * 2 = z + 2 * ε by ring, show z + ε * -2 = z - 2 * ε by ring]
    push_cast
    ring
  have hrhs : (fun ε : ℝ ↦ (ε ^ 2)⁻¹ * ε ^ (2 * M + 3)) =ᶠ[nhdsWithin 0 {(0 : ℝ)}ᶜ]
      fun ε : ℝ ↦ ε ^ (2 * M + 1) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hε
    rw [show 2 * M + 3 = 2 + (2 * M + 1) by omega, pow_add]
    field_simp
  rw [Asymptotics.isBigO_iff] at hdiv ⊢
  rcases hdiv with ⟨C, hC⟩
  refine ⟨C, ?_⟩
  filter_upwards [hC, hcomplex, hrhs] with ε hεC hεeq hεr
  rw [hεeq, Complex.norm_real, ← hεr]
  exact hεC

/-- Concrete counterexample for the printed rescaling at `μ = -1 / 16` (`Main_ArXiv.tex` lines
192–194): the staggered plane wave `Q_n(t) = (-1)^n e^{-3 i t}` solves `IsDNLSSolution (-1/16) 1 Q`,
whereas `F_n(τ) = (√3 / 2) Q_n((3 / 4) τ)` (corresponding to `F_n = √3 Q_n / 2`, `τ = 4 t / 3`)
and `G_n(τ) = (√3 / 2) Q_n((4 / 3) τ)` both fail to satisfy the fourth-order central-difference
nonlinear Schrödinger equation. -/
theorem fourthOrder_printed_rescaling_counterexample :
    let Q : ℤ → ℝ → ℂ := fun n t ↦ ((-1 : ℂ) ^ n) * Complex.exp (-3 * Complex.I * (t : ℂ))
    let Fprinted : ℤ → ℝ → ℂ := fun n τ ↦ ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Q n ((3 / 4 : ℝ) * τ)
    let Gprinted : ℤ → ℝ → ℂ := fun n τ ↦ ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Q n ((4 / 3 : ℝ) * τ)
    IsDNLSSolution (-1 / 16) 1 Q ∧
      (Complex.I * deriv (Fprinted 0) 0 +
        fourthOrderStencil 1 (fun k ↦ Fprinted k 0) 0 +
        ((‖Fprinted 0 0‖ : ℂ) ^ 2) * Fprinted 0 0 ≠ 0) ∧
      (Complex.I * deriv (Gprinted 0) 0 +
        fourthOrderStencil 1 (fun k ↦ Gprinted k 0) 0 +
        ((‖Gprinted 0 0‖ : ℂ) ^ 2) * Gprinted 0 0 ≠ 0) := by
  intro Q Fprinted Gprinted
  let c : ℂ := ((Real.sqrt 3 / 2 : ℝ) : ℂ)
  have hc_ne : c ≠ 0 := by
    have hpos : (0 : ℝ) < Real.sqrt 3 / 2 := by positivity
    exact Complex.ofReal_ne_zero.mpr hpos.ne'
  have hc_sq : c ^ 2 = (3 / 4 : ℂ) := by
    have hr : (Real.sqrt 3 / 2 : ℝ) ^ 2 = 3 / 4 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hrc : ((Real.sqrt 3 / 2 : ℝ) ^ 2 : ℂ) = ((3 / 4 : ℝ) : ℂ) := by exact_mod_cast hr
    simpa [c] using hrc
  have hQ_deriv : ∀ (n : ℤ) (t : ℝ),
      HasDerivAt (Q n) (-3 * Complex.I * Q n t) t := by
    intro n t
    have h1 : HasDerivAt (fun s : ℝ ↦ -3 * Complex.I * (s : ℂ)) (-3 * Complex.I) t := by
      simpa using ((hasDerivAt_id t).ofReal_comp).const_mul (-3 * Complex.I)
    have h2 := (h1.cexp).const_mul ((-1 : ℂ) ^ n)
    have hfn : (fun s : ℝ ↦ (-1 : ℂ) ^ n * Complex.exp (-3 * Complex.I * (s : ℂ))) = Q n := rfl
    rw [hfn] at h2
    convert h2 using 1
    simp only [Q]
    ring
  have hQ_norm : ∀ (n : ℤ) (t : ℝ), ‖Q n t‖ = 1 := by
    intro n t
    have he : ‖Complex.exp (-3 * Complex.I * (t : ℂ))‖ = 1 := by
      rw [show -3 * Complex.I * (t : ℂ) = Complex.I * ((-3 * t : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_exp_I_mul_ofReal]
    rw [show Q n t = ((-1 : ℂ) ^ n) * Complex.exp (-3 * Complex.I * (t : ℂ)) by rfl,
      norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, he]
  have hQ_sol : IsDNLSSolution (-1 / 16) 1 Q := by
    intro n t
    refine ⟨(hQ_deriv n t).differentiableAt, ?_⟩
    rw [(hQ_deriv n t).deriv, hQ_norm n t]
    have hnn : nnnOperator (-1 / 16) 1 (fun k ↦ Q k t) n = -4 * Q n t := by
      simp only [nnnOperator_def, discreteLaplacian_def, Q]
      have hz2 : (-1 : ℂ) ^ (n + 2) = (-1 : ℂ) ^ n := by
        rw [zpow_add₀ (by norm_num), show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, mul_one]
      have hzm2 : (-1 : ℂ) ^ (n - 2) = (-1 : ℂ) ^ n := by
        rw [zpow_sub₀ (by norm_num), show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, div_one]
      have hzp1 : (-1 : ℂ) ^ (n + 1) = -((-1 : ℂ) ^ n) := by
        rw [zpow_add₀ (by norm_num), zpow_one]; ring
      have hzm1 : (-1 : ℂ) ^ (n - 1) = -((-1 : ℂ) ^ n) := by
        rw [zpow_sub₀ (by norm_num), zpow_one]; ring
      rw [hz2, hzm2, hzp1, hzm1]
      push_cast
      ring
    rw [hnn]
    have hI2 : Complex.I * (-3 * Complex.I * Q n t) = 3 * Q n t := by
      calc
        Complex.I * (-3 * Complex.I * Q n t) = -3 * (Complex.I * Complex.I) * Q n t := by ring
        _ = -3 * (-1) * Q n t := by rw [Complex.I_mul_I]
        _ = 3 * Q n t := by ring
    rw [hI2]
    push_cast
    ring
  have hstencil0 : fourthOrderStencil 1 (fun k : ℤ ↦ c * Q k 0) 0 = -(16 / 3 : ℂ) * c := by
    simp only [fourthOrderStencil_def, Q]
    have hm2 : (-1 : ℂ) ^ (-2 : ℤ) = 1 := by norm_num
    have hm1 : (-1 : ℂ) ^ (-1 : ℤ) = -1 := by norm_num
    have h0 : (-1 : ℂ) ^ (0 : ℤ) = 1 := by norm_num
    have hp1 : (-1 : ℂ) ^ (1 : ℤ) = -1 := by norm_num
    have hp2 : (-1 : ℂ) ^ (2 : ℤ) = 1 := by norm_num
    simp only [zero_sub, zero_add, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
      Complex.ofReal_one, one_pow, div_one, hm2, hm1, h0, hp1, hp2]
    ring
  have hnorm0 : ∀ (a : ℝ), ((‖c * Q 0 (a * 0)‖ : ℂ) ^ 2) * (c * Q 0 (a * 0)) = (3 / 4 : ℂ) * c := by
    intro a
    have hn : ‖c * Q 0 (a * 0)‖ = Real.sqrt 3 / 2 := by
      rw [norm_mul, hQ_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [hn]
    have hsq3 : ((Real.sqrt 3 / 2 : ℝ) : ℂ) ^ 2 = (3 / 4 : ℂ) := hc_sq
    simp only [Q, mul_zero, zpow_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one]
    rw [hsq3]
  have hderiv_at0 : ∀ a : ℝ, deriv (fun τ : ℝ ↦ c * Q 0 (a * τ)) 0 =
      c * (-3 * Complex.I * (a : ℂ)) := by
    intro a
    have hs : HasDerivAt (fun τ : ℝ ↦ a * τ) a 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul a
    have hq := HasDerivAt.scomp (0 : ℝ) (hQ_deriv 0 (a * 0)) hs
    rw [Complex.real_smul] at hq
    have hmul := hq.const_mul c
    have hfn : (fun τ : ℝ ↦ c * Q 0 (a * τ)) = fun y ↦ c * (Q 0 ∘ fun x : ℝ ↦ a * x) y := rfl
    rw [hfn, hmul.deriv]
    simp only [Q, mul_zero, zpow_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one]
    ring
  refine ⟨hQ_sol, ?_, ?_⟩
  · have hF0 : (fun k ↦ Fprinted k 0) = fun k ↦ c * Q k 0 := by ext k; simp [Fprinted, c]
    rw [hF0, hstencil0]
    have hd : deriv (Fprinted 0) 0 = c * (-3 * Complex.I * ((3 / 4 : ℝ) : ℂ)) :=
      hderiv_at0 (3 / 4)
    have hnf : ((‖Fprinted 0 0‖ : ℂ) ^ 2) * Fprinted 0 0 = (3 / 4 : ℂ) * c := by
      simpa [Fprinted, c] using hnorm0 (3 / 4)
    rw [hd, hnf]
    have hval : Complex.I * (c * (-3 * Complex.I * ((3 / 4 : ℝ) : ℂ))) +
        -(16 / 3 : ℂ) * c + (3 / 4 : ℂ) * c = -(7 / 3 : ℂ) * c := by
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      push_cast
      calc
        Complex.I * (c * (-3 * Complex.I * (3 / 4 : ℂ))) + -(16 / 3 : ℂ) * c + (3 / 4 : ℂ) * c =
            (-9 / 4 : ℂ) * (Complex.I ^ 2) * c + -(16 / 3 : ℂ) * c + (3 / 4 : ℂ) * c := by ring
        _ = (-9 / 4 : ℂ) * (-1) * c + -(16 / 3 : ℂ) * c + (3 / 4 : ℂ) * c := by rw [hI2]
        _ = -(7 / 3 : ℂ) * c := by ring
    rw [hval]
    exact mul_ne_zero (by norm_num) hc_ne
  · have hG0 : (fun k ↦ Gprinted k 0) = fun k ↦ c * Q k 0 := by ext k; simp [Gprinted, c]
    rw [hG0, hstencil0]
    have hd : deriv (Gprinted 0) 0 = c * (-3 * Complex.I * ((4 / 3 : ℝ) : ℂ)) :=
      hderiv_at0 (4 / 3)
    have hng : ((‖Gprinted 0 0‖ : ℂ) ^ 2) * Gprinted 0 0 = (3 / 4 : ℂ) * c := by
      simpa [Gprinted, c] using hnorm0 (4 / 3)
    rw [hd, hng]
    have hval : Complex.I * (c * (-3 * Complex.I * ((4 / 3 : ℝ) : ℂ))) +
        -(16 / 3 : ℂ) * c + (3 / 4 : ℂ) * c = -(7 / 12 : ℂ) * c := by
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      push_cast
      calc
        Complex.I * (c * (-3 * Complex.I * (4 / 3 : ℂ))) + -(16 / 3 : ℂ) * c + (3 / 4 : ℂ) * c =
            (-4 : ℂ) * (Complex.I ^ 2) * c + -(16 / 3 : ℂ) * c + (3 / 4 : ℂ) * c := by ring
        _ = (-4 : ℂ) * (-1) * c + -(16 / 3 : ℂ) * c + (3 / 4 : ℂ) * c := by rw [hI2]
        _ = -(7 / 12 : ℂ) * c := by ring
    rw [hval]
    exact mul_ne_zero (by norm_num) hc_ne

/-- At `μ = -1 / 16`, the `m = 2` term vanishes (`1 + 16 μ = 0`), collapsing the two-term even
Taylor sum to `(3 / 4) q''(z)` (lines 192–196). -/
theorem taylorEvenSum_neg_one_sixteenth_two (ε : ℝ) (q : ℝ → ℝ) (z : ℝ) :
    taylorEvenSum (-1 / 16) ε 2 q z = (3 / 4 : ℝ) * iteratedDeriv 2 q z := by
  have hIcc : (Finset.Icc 1 2 : Finset ℕ) = {1, 2} := by decide
  rw [taylorEvenSum_def, hIcc, Finset.sum_pair (by decide)]
  norm_num [Nat.factorial]
  ring

/-- Five-point central-difference stencil `fourthOrderStencil` is fourth-order consistent with
`q''(z)`, with truncation error `O(ε⁴)` as `ε → 0` (`ε ≠ 0`) (lines 194–196). -/
theorem fourthOrderStencil_ofReal_isBigO {q : ℝ → ℝ} (hq : ContDiff ℝ 7 q) (z : ℝ) :
    (fun ε : ℝ ↦ fourthOrderStencil ε (fun n : ℤ ↦ (q (z + ε * (n : ℝ)) : ℂ)) 0 -
      ((iteratedDeriv 2 q z : ℝ) : ℂ)) =O[nhdsWithin 0 {(0 : ℝ)}ᶜ] fun ε : ℝ ↦ ε ^ 4 := by
  have h3 := nnnOperator_ofReal_taylorEvenSum_isBigO (-1 / 16) (M := 2)
    (hq.of_le (by norm_num)) z
  have h3_scaled := h3.const_mul_left (4 / 3 : ℂ)
  have h54 : (fun ε : ℝ ↦ ε ^ 5) =O[nhdsWithin 0 {(0 : ℝ)}ᶜ] fun ε : ℝ ↦ ε ^ 4 := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, ?_⟩
    have hball : Metric.ball (0 : ℝ) 1 ∈ nhds (0 : ℝ) := Metric.ball_mem_nhds 0 one_pos
    filter_upwards [inf_le_left (b := Filter.principal {(0 : ℝ)}ᶜ) hball] with ε hε
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hε
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_pow, abs_pow,
      show (5 : ℕ) = 4 + 1 by rfl, pow_add, pow_one]
    exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg ε) 4) hε.le
  have h3_ord4 := h3_scaled.trans h54
  have htay3 : ∀ ε : ℝ, (4 / 3 : ℝ) * taylorEvenSum (-1 / 16) ε 3 q z - iteratedDeriv 2 q z =
      -(1 / 90 : ℝ) * iteratedDeriv 6 q z * ε ^ 4 := by
    intro ε
    have hIcc : (Finset.Icc 1 3 : Finset ℕ) = {1, 2, 3} := by decide
    rw [taylorEvenSum_def, hIcc]
    simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
      or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
    norm_num [Nat.factorial]
    ring
  have htail_ord4 : (fun ε : ℝ ↦ ((4 / 3 : ℂ) * (taylorEvenSum (-1 / 16) ε 3 q z : ℂ) -
      ((iteratedDeriv 2 q z : ℝ) : ℂ))) =O[nhdsWithin 0 {(0 : ℝ)}ᶜ] fun ε : ℝ ↦ ε ^ 4 := by
    have heq : (fun ε : ℝ ↦ (4 / 3 : ℂ) * (taylorEvenSum (-1 / 16) ε 3 q z : ℂ) -
        ((iteratedDeriv 2 q z : ℝ) : ℂ)) =
        fun ε : ℝ ↦ ((-(1 / 90 : ℝ) * iteratedDeriv 6 q z : ℝ) : ℂ) * (ε : ℂ) ^ 4 := by
      ext ε
      have := congrArg ((↑) : ℝ → ℂ) (htay3 ε)
      push_cast at this ⊢
      exact this
    rw [heq]
    have hpow : (fun ε : ℝ ↦ (ε : ℂ) ^ 4) =O[nhdsWithin 0 {(0 : ℝ)}ᶜ] fun ε : ℝ ↦ ε ^ 4 := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨1, Filter.Eventually.of_forall fun ε ↦ ?_⟩
      simp [norm_pow]
    exact hpow.const_mul_left _
  have hsum := h3_ord4.add htail_ord4
  refine hsum.congr' (Filter.Eventually.of_forall fun ε ↦ ?_) Filter.EventuallyEq.rfl
  dsimp only
  rw [← four_thirds_nnnOperator_neg_one_sixteenth]
  ring

end

end Papers.arxiv_2506_21120
