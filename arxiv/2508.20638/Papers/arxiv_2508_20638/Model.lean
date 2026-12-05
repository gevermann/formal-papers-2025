module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ernesto Pimentel-García, Lucas O. Müller, Carlos Parés, "High-order fully well-balanced numerical
methods for one-dimensional blood flow with discontinuous properties, friction and gravity",
arXiv:2508.20638 (v1), https://arxiv.org/abs/2508.20638. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One-Dimensional Blood Flow Model with Discontinuous Properties, Friction, and Gravity

Formalization of the 1D blood flow PDE model, tube law and potentials, and hyperbolic balance-law
and quasilinear system forms from Section 2 (`\label{section--2}`) of Ernesto Pimentel-García,
Lucas O. Müller, and Carlos Parés, *High-order fully well-balanced numerical methods for
one-dimensional blood flow with discontinuous properties, friction and gravity*
(`arXiv:2508.20638v1`), in Lean with standard axioms. Eigenstructure, genuine nonlinearity, and
flow regimes are formalized in `Papers.«arxiv-2508.20638».Hyperbolicity`.

## Main declarations

- **State & parameter helpers**: `extendState`, `stateU`, `stateSigma`, `IsPhysicalState`.
- **Tube law & potentials**: `tubeLaw`, `tubeLawDeriv`, `tubeLawSecondDeriv`, `tubeLawDeriv_pos`,
  `three_mul_tubeLawDeriv_add_mul_tubeLawSecondDeriv`, `tubeLawNonlinearity_pos`,
  `tubePotentialPhi`, `tubePotentialTildePhi`, `hasDerivAt_tubePotentialPhi`,
  `hasDerivAt_tubePotentialTildePhi`, `tubePotentialPhi_add_tildePhi`, `integral_tubeLaw`,
  `integral_Ioc_tubeLaw`, `integral_mul_tubeLawDeriv`, `not_intervalIntegrable_tubeLaw_vein`.
- **PDE & balance-law forms**: `bloodVelocity`, `internalPressure`, `frictionForce`,
  `bloodFlowFlux`, `nonconsMatrix`, `bloodFlowSource`, `fluxJacobianU`, `fluxJacobianSigma`,
  `quasilinearMatrix`, `extendedSource`, `hasDerivAt_sq_div`, `hasDerivAt_internalPressure_comp`,
  `hasDerivAt_bloodFlowFlux_comp`, `nonconsMatrix_add_fluxJacobianSigma`,
  `quasilinearMatrix_mulVec_extendState`, `model_eq_iff_compform`,
  `compform_iff_quasilinear_system`, `model_eq_iff_quasilinear_system`,
  `model_eq_iff_quasilinear_system_witness`.

## Source correspondence

- `arXiv:2508.20638v1`, Section 2 (`\label{section--2}`): `\label{eq:model}`–`\label{relacion}`,
  `\label{compform}`–`\label{eq:R}`.
-/

public section

namespace Papers.arxiv_2508_20638

open Real Matrix

/-! ### 1. State and Parameter Vector Helpers -/

/-- Concatenate conservative state `U = ![A, q]` and parameters `σ = ![K, A₀, pₑ]`. -/
@[expose] def extendState (U : Fin 2 → ℝ) (σ : Fin 3 → ℝ) : Fin 5 → ℝ := Fin.append U σ
theorem extendState_def (U : Fin 2 → ℝ) (σ : Fin 3 → ℝ) : extendState U σ = Fin.append U σ := rfl

/-- Extract the conservative state `U = ![A, q]` from `W = ![A, q, K, A₀, pₑ]`. -/
@[expose] def stateU (W : Fin 5 → ℝ) : Fin 2 → ℝ := fun i ↦ W (Fin.castAdd 3 i)
theorem stateU_def (W : Fin 5 → ℝ) : stateU W = fun i ↦ W (Fin.castAdd 3 i) := rfl

/-- Extract the vessel parameter vector `σ = ![K, A₀, pₑ]` from `W = ![A, q, K, A₀, pₑ]`. -/
@[expose] def stateSigma (W : Fin 5 → ℝ) : Fin 3 → ℝ := fun i ↦ W (Fin.natAdd 2 i)
theorem stateSigma_def (W : Fin 5 → ℝ) : stateSigma W = fun i ↦ W (Fin.natAdd 2 i) := rfl

/-- Physical admissibility of `W = ![A, q, K, A₀, pₑ]`: `A > 0`, `K > 0`, and `A₀ > 0`. -/
@[expose] def IsPhysicalState (W : Fin 5 → ℝ) : Prop := 0 < W 0 ∧ 0 < W 2 ∧ 0 < W 3
theorem isPhysicalState_def (W : Fin 5 → ℝ) :
    IsPhysicalState W ↔ 0 < W 0 ∧ 0 < W 2 ∧ 0 < W 3 := Iff.rfl

@[simp, grind =] theorem extendState_zero (U : Fin 2 → ℝ) (σ : Fin 3 → ℝ) :
    extendState U σ 0 = U 0 := Fin.append_left U σ 0
@[simp, grind =] theorem extendState_one (U : Fin 2 → ℝ) (σ : Fin 3 → ℝ) :
    extendState U σ 1 = U 1 := Fin.append_left U σ 1
@[simp, grind =] theorem extendState_two (U : Fin 2 → ℝ) (σ : Fin 3 → ℝ) :
    extendState U σ 2 = σ 0 := Fin.append_right U σ 0
@[simp, grind =] theorem extendState_three (U : Fin 2 → ℝ) (σ : Fin 3 → ℝ) :
    extendState U σ 3 = σ 1 := Fin.append_right U σ 1
@[simp, grind =] theorem extendState_four (U : Fin 2 → ℝ) (σ : Fin 3 → ℝ) :
    extendState U σ 4 = σ 2 := Fin.append_right U σ 2
@[simp, grind =] theorem stateU_zero (W : Fin 5 → ℝ) : stateU W 0 = W 0 := rfl
@[simp, grind =] theorem stateU_one (W : Fin 5 → ℝ) : stateU W 1 = W 1 := rfl
@[simp, grind =] theorem stateSigma_zero (W : Fin 5 → ℝ) : stateSigma W 0 = W 2 := rfl
@[simp, grind =] theorem stateSigma_one (W : Fin 5 → ℝ) : stateSigma W 1 = W 3 := rfl
@[simp, grind =] theorem stateSigma_two (W : Fin 5 → ℝ) : stateSigma W 2 = W 4 := rfl
@[simp, grind =] theorem stateU_extendState (U : Fin 2 → ℝ) (σ : Fin 3 → ℝ) :
    stateU (extendState U σ) = U := by ext i; exact Fin.append_left U σ i
@[simp, grind =] theorem stateSigma_extendState (U : Fin 2 → ℝ) (σ : Fin 3 → ℝ) :
    stateSigma (extendState U σ) = σ := by ext i; exact Fin.append_right U σ i
@[simp, grind =] theorem extendState_stateU_stateSigma (W : Fin 5 → ℝ) :
    extendState (stateU W) (stateSigma W) = W := Fin.append_castAdd_natAdd
@[simp, grind =] theorem isPhysicalState_iff (W : Fin 5 → ℝ) :
    IsPhysicalState W ↔ 0 < W 0 ∧ 0 < W 2 ∧ 0 < W 3 := Iff.rfl
@[grind =] theorem isPhysicalState_extendState (U : Fin 2 → ℝ) (σ : Fin 3 → ℝ) :
    IsPhysicalState (extendState U σ) ↔ 0 < U 0 ∧ 0 < σ 0 ∧ 0 < σ 1 := by simp

/-! ### 2. Tube Law and Potentials -/

/-- Dimensionless vessel-wall tube law `φ(a) = a ^ m - a ^ n` for normalized area `a = A / A₀`. -/
noncomputable def tubeLaw (m n a : ℝ) : ℝ := a ^ m - a ^ n
theorem tubeLaw_def (m n a : ℝ) : tubeLaw m n a = a ^ m - a ^ n := by unfold tubeLaw; rfl

/-- Derivative `φ'(a) = m * a ^ (m - 1) - n * a ^ (n - 1)` of the tube law for `a > 0`. -/
noncomputable def tubeLawDeriv (m n a : ℝ) : ℝ := m * a ^ (m - 1) - n * a ^ (n - 1)
theorem tubeLawDeriv_def (m n a : ℝ) :
    tubeLawDeriv m n a = m * a ^ (m - 1) - n * a ^ (n - 1) := by unfold tubeLawDeriv; rfl

/-- Second derivative `φ''(a)` of the tube law for `a > 0`. -/
noncomputable def tubeLawSecondDeriv (m n a : ℝ) : ℝ :=
  m * (m - 1) * a ^ (m - 2) - n * (n - 1) * a ^ (n - 2)
theorem tubeLawSecondDeriv_def (m n a : ℝ) :
    tubeLawSecondDeriv m n a = m * (m - 1) * a ^ (m - 2) - n * (n - 1) * a ^ (n - 2) := by
  unfold tubeLawSecondDeriv; rfl

/-- At the unloaded normalized area `a = 1`, the tube law vanishes: `φ(1) = 0`. -/
@[simp, grind =] theorem tubeLaw_one (m n : ℝ) : tubeLaw m n 1 = 0 := by simp [tubeLaw]

/-- Exact derivative of `tubeLaw m n` at any positive normalized area `a > 0`. -/
theorem hasDerivAt_tubeLaw {m n a : ℝ} (ha : 0 < a) :
    HasDerivAt (tubeLaw m n) (tubeLawDeriv m n a) a :=
  (Real.hasDerivAt_rpow_const (Or.inl ha.ne')).fun_sub (Real.hasDerivAt_rpow_const (Or.inl ha.ne'))

/-- Exact derivative of `tubeLawDeriv m n` at any positive normalized area `a > 0`. -/
theorem hasDerivAt_tubeLawDeriv {m n a : ℝ} (ha : 0 < a) :
    HasDerivAt (tubeLawDeriv m n) (tubeLawSecondDeriv m n a) a := by
  have hm := (Real.hasDerivAt_rpow_const (p := m - 1) (Or.inl ha.ne')).const_mul m
  have hn := (Real.hasDerivAt_rpow_const (p := n - 1) (Or.inl ha.ne')).const_mul n
  have hsub : m * ((m - 1) * a ^ (m - 1 - 1)) - n * ((n - 1) * a ^ (n - 1 - 1)) =
      tubeLawSecondDeriv m n a := by rw [tubeLawSecondDeriv_def]; ring_nf
  exact hsub ▸ hm.fun_sub hn

/-- Strict monotonicity of the tube law (`φ'(a) > 0`) for `m > 0`, `n ≤ 0`, and `a > 0`. -/
theorem tubeLawDeriv_pos {m n a : ℝ} (hm : 0 < m) (hn : n ≤ 0) (ha : 0 < a) :
    0 < tubeLawDeriv m n a := by
  have h1 : 0 < m * a ^ (m - 1) := mul_pos hm (Real.rpow_pos_of_pos ha _)
  have h2 : n * a ^ (n - 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hn (Real.rpow_nonneg ha.le _)
  rw [tubeLawDeriv]; linarith

/-- Closed form for the genuine-nonlinearity combination `3 * φ'(a) + a * φ''(a)` for `a > 0`. -/
theorem three_mul_tubeLawDeriv_add_mul_tubeLawSecondDeriv {m n a : ℝ} (ha : 0 < a) :
    3 * tubeLawDeriv m n a + a * tubeLawSecondDeriv m n a =
      m * (m + 2) * a ^ (m - 1) - n * (n + 2) * a ^ (n - 1) := by
  have hmul : ∀ p : ℝ, a * a ^ (p - 2) = a ^ (p - 1) := fun p ↦ by
    calc a * a ^ (p - 2) = a ^ (1 : ℝ) * a ^ (p - 2) := by rw [Real.rpow_one]
      _ = a ^ (1 + (p - 2)) := (Real.rpow_add ha _ _).symm
      _ = a ^ (p - 1) := by ring_nf
  rw [tubeLawDeriv, tubeLawSecondDeriv]
  calc 3 * (m * a ^ (m - 1) - n * a ^ (n - 1)) +
        a * (m * (m - 1) * a ^ (m - 2) - n * (n - 1) * a ^ (n - 2))
      = 3 * (m * a ^ (m - 1) - n * a ^ (n - 1)) +
          (m * (m - 1) * (a * a ^ (m - 2)) - n * (n - 1) * (a * a ^ (n - 2))) := by ring
    _ = 3 * (m * a ^ (m - 1) - n * a ^ (n - 1)) +
          (m * (m - 1) * a ^ (m - 1) - n * (n - 1) * a ^ (n - 1)) := by rw [hmul m, hmul n]
    _ = m * (m + 2) * a ^ (m - 1) - n * (n + 2) * a ^ (n - 1) := by ring

/-- Positivity of `3 * φ'(a) + a * φ''(a) > 0` for `m > 0`, `-2 < n ≤ 0`, and `a > 0`. -/
theorem tubeLawNonlinearity_pos {m n a : ℝ} (hm : 0 < m) (hn_lo : -2 < n) (hn_hi : n ≤ 0)
    (ha : 0 < a) : 0 < 3 * tubeLawDeriv m n a + a * tubeLawSecondDeriv m n a := by
  rw [three_mul_tubeLawDeriv_add_mul_tubeLawSecondDeriv ha]
  have h1 : 0 < m * (m + 2) * a ^ (m - 1) :=
    mul_pos (mul_pos hm (by linarith)) (Real.rpow_pos_of_pos ha _)
  have h2 : n * (n + 2) * a ^ (n - 1) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hn_hi (by linarith))
      (Real.rpow_nonneg ha.le _)
  linarith

/-- Potential `Φ(a)` with derivative `φ(a)`, using the logarithmic branch at `n = -1`. -/
noncomputable def tubePotentialPhi (m n a : ℝ) : ℝ :=
  if n = -1 then a ^ (m + 1) / (m + 1) - Real.log a
  else a ^ (m + 1) / (m + 1) - a ^ (n + 1) / (n + 1)
theorem tubePotentialPhi_def (m n a : ℝ) :
    tubePotentialPhi m n a =
      if n = -1 then a ^ (m + 1) / (m + 1) - Real.log a
      else a ^ (m + 1) / (m + 1) - a ^ (n + 1) / (n + 1) := by unfold tubePotentialPhi; rfl

/-- Potential `Φ̃(a)` with derivative `a * φ'(a)`, using `log a - 1` at `n = -1`. -/
noncomputable def tubePotentialTildePhi (m n a : ℝ) : ℝ :=
  if n = -1 then m / (m + 1) * a ^ (m + 1) + Real.log a - 1
  else m / (m + 1) * a ^ (m + 1) - n / (n + 1) * a ^ (n + 1)
theorem tubePotentialTildePhi_def (m n a : ℝ) :
    tubePotentialTildePhi m n a =
      if n = -1 then m / (m + 1) * a ^ (m + 1) + Real.log a - 1
      else m / (m + 1) * a ^ (m + 1) - n / (n + 1) * a ^ (n + 1) := by
  unfold tubePotentialTildePhi; rfl

private lemma rpow_div_hasDerivAt {p a : ℝ} (hp : p ≠ -1) (ha : 0 < a) :
    HasDerivAt (fun x ↦ x ^ (p + 1) / (p + 1)) (a ^ p) a := by
  have hp1 : p + 1 ≠ 0 := by intro h; apply hp; linarith
  convert (Real.hasDerivAt_rpow_const (p := p + 1) (Or.inl ha.ne')).div_const (p + 1) using 1
  field_simp [hp1]; simp

private lemma mul_rpow_div_hasDerivAt {p a : ℝ} (hp : p ≠ -1) (ha : 0 < a) :
    HasDerivAt (fun x ↦ p / (p + 1) * x ^ (p + 1)) (p * a ^ p) a := by
  have hp1 : p + 1 ≠ 0 := by intro h; apply hp; linarith
  convert (Real.hasDerivAt_rpow_const (p := p + 1) (Or.inl ha.ne')).const_mul (p / (p + 1)) using 1
  field_simp [hp1]; simp

private lemma mul_rpow_sub_one {a : ℝ} (ha : 0 < a) (p : ℝ) : a * a ^ (p - 1) = a ^ p := by
  simpa [Real.rpow_one] using (Real.rpow_add ha 1 (p - 1)).symm

/-- Derivative of `tubePotentialPhi m n` equals `tubeLaw m n a` for `m ≠ -1` and `a > 0`. -/
theorem hasDerivAt_tubePotentialPhi {m n a : ℝ} (hm : m ≠ -1) (ha : 0 < a) :
    HasDerivAt (tubePotentialPhi m n) (tubeLaw m n a) a := by
  by_cases hn : n = -1
  · subst hn
    rw [show tubePotentialPhi m (-1) = fun x ↦ x ^ (m + 1) / (m + 1) - Real.log x from
      funext fun x ↦ by simp [tubePotentialPhi]]
    convert (rpow_div_hasDerivAt hm ha).fun_sub (Real.hasDerivAt_log ha.ne') using 1
    rw [tubeLaw, Real.rpow_neg_one]
  · rw [show tubePotentialPhi m n = fun x ↦ x ^ (m + 1) / (m + 1) - x ^ (n + 1) / (n + 1) from
      funext fun x ↦ by simp [tubePotentialPhi, hn]]
    exact (rpow_div_hasDerivAt hm ha).fun_sub (rpow_div_hasDerivAt hn ha)

/-- Derivative of `tubePotentialTildePhi m n` equals `a * tubeLawDeriv m n a` for `m ≠ -1`,
`a > 0`. -/
theorem hasDerivAt_tubePotentialTildePhi {m n a : ℝ} (hm : m ≠ -1) (ha : 0 < a) :
    HasDerivAt (tubePotentialTildePhi m n) (a * tubeLawDeriv m n a) a := by
  rw [show a * tubeLawDeriv m n a = m * a ^ m - n * a ^ n from by
    rw [tubeLawDeriv, mul_sub, ← mul_assoc, mul_comm a m, mul_assoc, mul_rpow_sub_one ha m,
      ← mul_assoc, mul_comm a n, mul_assoc, mul_rpow_sub_one ha n]]
  by_cases hn : n = -1
  · subst hn
    rw [show tubePotentialTildePhi m (-1) = fun x ↦ m / (m + 1) * x ^ (m + 1) + Real.log x - 1 from
      funext fun x ↦ by simp [tubePotentialTildePhi]]
    convert ((mul_rpow_div_hasDerivAt hm ha).fun_add (Real.hasDerivAt_log ha.ne')).sub_const 1
      using 1
    rw [Real.rpow_neg_one]; ring
  · rw [show tubePotentialTildePhi m n =
      fun x ↦ m / (m + 1) * x ^ (m + 1) - n / (n + 1) * x ^ (n + 1) from
      funext fun x ↦ by simp [tubePotentialTildePhi, hn]]
    exact (mul_rpow_div_hasDerivAt hm ha).fun_sub (mul_rpow_div_hasDerivAt hn ha)

/-- Potential identity `Φ(a) + Φ̃(a) = a * φ(a)` for `m ≠ -1` and `a > 0`. -/
theorem tubePotentialPhi_add_tildePhi {m n a : ℝ} (hm : m ≠ -1) (ha : 0 < a) :
    tubePotentialPhi m n a + tubePotentialTildePhi m n a = a * tubeLaw m n a := by
  have hm1 : m + 1 ≠ 0 := by intro h; apply hm; linarith
  have hpow : ∀ p : ℝ, a * a ^ p = a ^ (p + 1) := fun p ↦ by
    simpa [Real.rpow_one, add_comm] using (Real.rpow_add ha 1 p).symm
  by_cases hn : n = -1
  · subst hn; simp only [tubePotentialPhi, tubePotentialTildePhi, ↓reduceIte, tubeLaw]
    rw [mul_sub, hpow m, Real.rpow_neg_one, mul_inv_cancel₀ ha.ne']; field_simp [hm1]; ring
  · have hn1 : n + 1 ≠ 0 := by intro h; apply hn; linarith
    simp only [tubePotentialPhi, tubePotentialTildePhi, hn, ↓reduceIte, tubeLaw, mul_sub, hpow]
    field_simp [hm1, hn1]; ring

/-- Definite-integral representation of `tubePotentialPhi` on `0..a` for `m > 0` and `n > -1`. -/
theorem integral_tubeLaw {m n a : ℝ} (hm : 0 < m) (hn : -1 < n) :
    (∫ τ in (0 : ℝ)..a, tubeLaw m n τ) = tubePotentialPhi m n a := by
  have hm_gt : -1 < m := by linarith
  have hsub : (∫ τ in (0 : ℝ)..a, tubeLaw m n τ) =
      (∫ τ in (0 : ℝ)..a, τ ^ m) - ∫ τ in (0 : ℝ)..a, τ ^ n := by
    simpa [tubeLaw] using intervalIntegral.integral_sub
      (intervalIntegral.intervalIntegrable_rpow' hm_gt)
      (intervalIntegral.intervalIntegrable_rpow' hn)
  rw [hsub, integral_rpow (Or.inl hm_gt), integral_rpow (Or.inl hn),
    Real.zero_rpow (by linarith), Real.zero_rpow (by linarith), sub_zero, sub_zero]
  simp [tubePotentialPhi, hn.ne']

/-- Set-integral representation of `tubePotentialPhi` on `Set.Ioc 0 a` for `m > 0`, `n > -1`,
and `a ≥ 0`. -/
theorem integral_Ioc_tubeLaw {m n a : ℝ} (hm : 0 < m) (hn : -1 < n) (ha : 0 ≤ a) :
    (∫ τ in Set.Ioc (0 : ℝ) a, tubeLaw m n τ) = tubePotentialPhi m n a := by
  rw [← intervalIntegral.integral_of_le ha]; exact integral_tubeLaw hm hn

/-- Definite-integral representation of `tubePotentialTildePhi` on `[0, a]` for `m > 0`, `n > -1`,
and `a ≥ 0`. -/
theorem integral_mul_tubeLawDeriv {m n a : ℝ} (hm : 0 < m) (hn : -1 < n) (ha : 0 ≤ a) :
    (∫ τ in (0 : ℝ)..a, τ * tubeLawDeriv m n τ) = tubePotentialTildePhi m n a := by
  have hm_gt : -1 < m := by linarith
  have hmul_nn : ∀ {p τ : ℝ}, 0 ≤ τ → τ * (p * τ ^ (p - 1)) = p * τ ^ p := fun {p τ} hτ ↦ by
    rcases eq_or_lt_of_le hτ with rfl | hpos
    · by_cases hp : p = 0 <;> simp [hp, Real.zero_rpow]
    · rw [← mul_assoc, mul_comm τ p, mul_assoc, mul_rpow_sub_one hpos p]
  have hcongr : (∫ τ in (0 : ℝ)..a, τ * tubeLawDeriv m n τ) =
      ∫ τ in (0 : ℝ)..a, (m * τ ^ m - n * τ ^ n) := by
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [Set.uIcc_of_le ha] at hτ; rw [tubeLawDeriv, mul_sub, hmul_nn hτ.1, hmul_nn hτ.1]
  rw [hcongr, intervalIntegral.integral_sub
    ((intervalIntegral.intervalIntegrable_rpow' hm_gt).const_mul m)
    ((intervalIntegral.intervalIntegrable_rpow' hn).const_mul n)]
  simp only [intervalIntegral.integral_const_mul]
  rw [integral_rpow (Or.inl hm_gt), integral_rpow (Or.inl hn),
    Real.zero_rpow (by linarith), Real.zero_rpow (by linarith), sub_zero, sub_zero]
  simp only [tubePotentialTildePhi, hn.ne', ↓reduceIte]; ring

/-- Counterexample showing non-integrability of `tubeLaw 10 (-3 / 2)` on `[0, 1]` for the
paper's canonical vein parameters `m = 10`, `n = -3 / 2`. -/
theorem not_intervalIntegrable_tubeLaw_vein :
    ¬ IntervalIntegrable (tubeLaw 10 (-3 / 2)) MeasureTheory.volume 0 1 := by
  intro h
  have hm : IntervalIntegrable (fun τ : ℝ ↦ τ ^ (10 : ℝ)) MeasureTheory.volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hneg : IntervalIntegrable (fun τ : ℝ ↦ τ ^ (-3 / 2 : ℝ)) MeasureTheory.volume 0 1 := by
    have hsub : (fun τ : ℝ ↦ τ ^ (-3 / 2 : ℝ)) =
        (fun τ : ℝ ↦ τ ^ (10 : ℝ)) - tubeLaw 10 (-3 / 2) := by funext τ; simp [tubeLaw]
    exact hsub ▸ hm.sub h
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one,
    intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one] at hneg
  linarith

/-! ### 3. PDE Model, Balance-Law Form, Jacobians, and Quasilinear System -/

/-- Cross-sectionally averaged blood velocity `u = q / A`. -/
noncomputable def bloodVelocity (A q : ℝ) : ℝ := q / A
theorem bloodVelocity_def (A q : ℝ) : bloodVelocity A q = q / A := by unfold bloodVelocity; rfl

/-- Internal pressure `p = K * φ(A / A₀) + pₑ`. -/
noncomputable def internalPressure (m n A K A₀ pₑ : ℝ) : ℝ :=
  K * tubeLaw m n (A / A₀) + pₑ
theorem internalPressure_def (m n A K A₀ pₑ : ℝ) :
    internalPressure m n A K A₀ pₑ = K * tubeLaw m n (A / A₀) + pₑ := by
      unfold internalPressure; rfl

/-- Friction force per unit length `f = γ * π * μ * (q / A)`. -/
noncomputable def frictionForce (γ μ A q : ℝ) : ℝ := γ * Real.pi * μ * (q / A)
theorem frictionForce_def (γ μ A q : ℝ) :
    frictionForce γ μ A q = γ * Real.pi * μ * (q / A) := by unfold frictionForce; rfl

/-- Conservative flux vector `F(W) = ![q, q ^ 2 / A + K * A₀ / ρ * Φ̃(A / A₀)]`. -/
noncomputable def bloodFlowFlux (m n ρ : ℝ) (W : Fin 5 → ℝ) : Fin 2 → ℝ :=
  ![W 1, W 1 ^ 2 / W 0 + W 2 * W 3 / ρ * tubePotentialTildePhi m n (W 0 / W 3)]
theorem bloodFlowFlux_def (m n ρ : ℝ) (W : Fin 5 → ℝ) :
    bloodFlowFlux m n ρ W =
      ![W 1, W 1 ^ 2 / W 0 + W 2 * W 3 / ρ * tubePotentialTildePhi m n (W 0 / W 3)] := by
  unfold bloodFlowFlux; rfl
@[simp, grind =] theorem bloodFlowFlux_zero (m n ρ : ℝ) (W : Fin 5 → ℝ) :
    bloodFlowFlux m n ρ W 0 = W 1 := by unfold bloodFlowFlux; rfl
@[simp, grind =] theorem bloodFlowFlux_one (m n ρ : ℝ) (W : Fin 5 → ℝ) :
    bloodFlowFlux m n ρ W 1 =
      W 1 ^ 2 / W 0 + W 2 * W 3 / ρ * tubePotentialTildePhi m n (W 0 / W 3) := by
  unfold bloodFlowFlux; rfl

/-- Nonconservative coupling matrix `S(W)` acting on `∂_x σ = ∂_x ![K, A₀, pₑ]`. -/
noncomputable def nonconsMatrix (m n ρ : ℝ) (W : Fin 5 → ℝ) : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 1, 0 => W 3 / ρ * tubePotentialPhi m n (W 0 / W 3)
    | 1, 1 => -(W 2 / ρ * tubePotentialTildePhi m n (W 0 / W 3))
    | 1, 2 => W 0 / ρ
    | _, _ => 0
theorem nonconsMatrix_def (m n ρ : ℝ) (W : Fin 5 → ℝ) :
    nonconsMatrix m n ρ W = Matrix.of fun i j ↦ match i.1, j.1 with
      | 1, 0 => W 3 / ρ * tubePotentialPhi m n (W 0 / W 3)
      | 1, 1 => -(W 2 / ρ * tubePotentialTildePhi m n (W 0 / W 3))
      | 1, 2 => W 0 / ρ
      | _, _ => 0 := by unfold nonconsMatrix; rfl
@[simp, grind =] theorem nonconsMatrix_zero (m n ρ : ℝ) (W : Fin 5 → ℝ) (j : Fin 3) :
    nonconsMatrix m n ρ W 0 j = 0 := by unfold nonconsMatrix; fin_cases j <;> rfl
@[simp, grind =] theorem nonconsMatrix_one_zero (m n ρ : ℝ) (W : Fin 5 → ℝ) :
    nonconsMatrix m n ρ W 1 0 = W 3 / ρ * tubePotentialPhi m n (W 0 / W 3) := by
  unfold nonconsMatrix; rfl
@[simp, grind =] theorem nonconsMatrix_one_one (m n ρ : ℝ) (W : Fin 5 → ℝ) :
    nonconsMatrix m n ρ W 1 1 = -(W 2 / ρ * tubePotentialTildePhi m n (W 0 / W 3)) := by
  unfold nonconsMatrix; rfl
@[simp, grind =] theorem nonconsMatrix_one_two (m n ρ : ℝ) (W : Fin 5 → ℝ) :
    nonconsMatrix m n ρ W 1 2 = W 0 / ρ := by unfold nonconsMatrix; rfl

/-- Algebraic source term `R(W) = ![0, -(γ * π * μ / ρ) * (q / A) + g * A]`. -/
noncomputable def bloodFlowSource (ρ γ μ g : ℝ) (W : Fin 5 → ℝ) : Fin 2 → ℝ :=
  ![0, -(γ * Real.pi * μ / ρ) * (W 1 / W 0) + g * W 0]
theorem bloodFlowSource_def (ρ γ μ g : ℝ) (W : Fin 5 → ℝ) :
    bloodFlowSource ρ γ μ g W = ![0, -(γ * Real.pi * μ / ρ) * (W 1 / W 0) + g * W 0] := by
  unfold bloodFlowSource; rfl
@[simp, grind =] theorem bloodFlowSource_zero (ρ γ μ g : ℝ) (W : Fin 5 → ℝ) :
    bloodFlowSource ρ γ μ g W 0 = 0 := by unfold bloodFlowSource; rfl
@[simp, grind =] theorem bloodFlowSource_one (ρ γ μ g : ℝ) (W : Fin 5 → ℝ) :
    bloodFlowSource ρ γ μ g W 1 = -(γ * Real.pi * μ / ρ) * (W 1 / W 0) + g * W 0 := by
  unfold bloodFlowSource; rfl

/-- Jacobian `JF_U(W)` of the conservative flux with respect to `U = ![A, q]`. -/
noncomputable def fluxJacobianU (m n ρ : ℝ) (W : Fin 5 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 1 => 1
    | 1, 0 => -(W 1 / W 0) ^ 2 + W 2 / ρ * (W 0 / W 3) * tubeLawDeriv m n (W 0 / W 3)
    | 1, 1 => 2 * (W 1 / W 0)
    | _, _ => 0
theorem fluxJacobianU_def (m n ρ : ℝ) (W : Fin 5 → ℝ) :
    fluxJacobianU m n ρ W = Matrix.of fun i j ↦ match i.1, j.1 with
      | 0, 1 => 1
      | 1, 0 => -(W 1 / W 0) ^ 2 + W 2 / ρ * (W 0 / W 3) * tubeLawDeriv m n (W 0 / W 3)
      | 1, 1 => 2 * (W 1 / W 0)
      | _, _ => 0 := by unfold fluxJacobianU; rfl
@[simp, grind =] theorem fluxJacobianU_zero_zero (m n ρ : ℝ) (W : Fin 5 → ℝ) :
    fluxJacobianU m n ρ W 0 0 = 0 := by unfold fluxJacobianU; rfl
@[simp, grind =] theorem fluxJacobianU_zero_one (m n ρ : ℝ) (W : Fin 5 → ℝ) :
    fluxJacobianU m n ρ W 0 1 = 1 := by unfold fluxJacobianU; rfl
@[simp, grind =] theorem fluxJacobianU_one_zero (m n ρ : ℝ) (W : Fin 5 → ℝ) :
    fluxJacobianU m n ρ W 1 0 =
      -(W 1 / W 0) ^ 2 + W 2 / ρ * (W 0 / W 3) * tubeLawDeriv m n (W 0 / W 3) := by
  unfold fluxJacobianU; rfl
@[simp, grind =] theorem fluxJacobianU_one_one (m n ρ : ℝ) (W : Fin 5 → ℝ) :
    fluxJacobianU m n ρ W 1 1 = 2 * (W 1 / W 0) := by unfold fluxJacobianU; rfl

/-- Jacobian `JF_σ(W)` of the conservative flux with respect to `σ = ![K, A₀, pₑ]`. -/
noncomputable def fluxJacobianSigma (m n ρ : ℝ) (W : Fin 5 → ℝ) : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 1, 0 => W 3 / ρ * tubePotentialTildePhi m n (W 0 / W 3)
    | 1, 1 => W 2 / ρ * (tubePotentialTildePhi m n (W 0 / W 3) -
        (W 0 / W 3) ^ 2 * tubeLawDeriv m n (W 0 / W 3))
    | _, _ => 0
theorem fluxJacobianSigma_def (m n ρ : ℝ) (W : Fin 5 → ℝ) :
    fluxJacobianSigma m n ρ W = Matrix.of fun i j ↦ match i.1, j.1 with
      | 1, 0 => W 3 / ρ * tubePotentialTildePhi m n (W 0 / W 3)
      | 1, 1 => W 2 / ρ * (tubePotentialTildePhi m n (W 0 / W 3) -
          (W 0 / W 3) ^ 2 * tubeLawDeriv m n (W 0 / W 3))
      | _, _ => 0 := by unfold fluxJacobianSigma; rfl
@[simp, grind =] theorem fluxJacobianSigma_zero (m n ρ : ℝ) (W : Fin 5 → ℝ) (j : Fin 3) :
    fluxJacobianSigma m n ρ W 0 j = 0 := by unfold fluxJacobianSigma; fin_cases j <;> rfl
@[simp, grind =] theorem fluxJacobianSigma_one_zero (m n ρ : ℝ) (W : Fin 5 → ℝ) :
    fluxJacobianSigma m n ρ W 1 0 = W 3 / ρ * tubePotentialTildePhi m n (W 0 / W 3) := by
  unfold fluxJacobianSigma; rfl
@[simp, grind =] theorem fluxJacobianSigma_one_one (m n ρ : ℝ) (W : Fin 5 → ℝ) :
    fluxJacobianSigma m n ρ W 1 1 = W 2 / ρ * (tubePotentialTildePhi m n (W 0 / W 3) -
      (W 0 / W 3) ^ 2 * tubeLawDeriv m n (W 0 / W 3)) := by unfold fluxJacobianSigma; rfl
@[simp, grind =] theorem fluxJacobianSigma_one_two (m n ρ : ℝ) (W : Fin 5 → ℝ) :
    fluxJacobianSigma m n ρ W 1 2 = 0 := by unfold fluxJacobianSigma; rfl

/-- Extended 5-by-5 quasilinear system matrix `A(W)` in `∂_t W + A(W) ∂_x W = R̃(W)`. -/
noncomputable def quasilinearMatrix (m n ρ : ℝ) (W : Fin 5 → ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 1 => 1
    | 1, 0 => -(W 1 / W 0) ^ 2 + W 2 / ρ * (W 0 / W 3) * tubeLawDeriv m n (W 0 / W 3)
    | 1, 1 => 2 * (W 1 / W 0)
    | 1, 2 => W 0 / ρ * tubeLaw m n (W 0 / W 3)
    | 1, 3 => -(W 0 / W 3) ^ 2 * (W 2 / ρ) * tubeLawDeriv m n (W 0 / W 3)
    | 1, 4 => W 0 / ρ
    | _, _ => 0
theorem quasilinearMatrix_def (m n ρ : ℝ) (W : Fin 5 → ℝ) :
    quasilinearMatrix m n ρ W = Matrix.of fun i j ↦ match i.1, j.1 with
      | 0, 1 => 1
      | 1, 0 => -(W 1 / W 0) ^ 2 + W 2 / ρ * (W 0 / W 3) * tubeLawDeriv m n (W 0 / W 3)
      | 1, 1 => 2 * (W 1 / W 0)
      | 1, 2 => W 0 / ρ * tubeLaw m n (W 0 / W 3)
      | 1, 3 => -(W 0 / W 3) ^ 2 * (W 2 / ρ) * tubeLawDeriv m n (W 0 / W 3)
      | 1, 4 => W 0 / ρ
      | _, _ => 0 := by unfold quasilinearMatrix; rfl
@[simp, grind =] theorem quasilinearMatrix_zero_one (m n ρ : ℝ) (W : Fin 5 → ℝ) :
    quasilinearMatrix m n ρ W 0 1 = 1 := by unfold quasilinearMatrix; rfl
@[simp, grind =] theorem quasilinearMatrix_zero_ne_one (m n ρ : ℝ) (W : Fin 5 → ℝ)
    {j : Fin 5} (hj : j ≠ 1) : quasilinearMatrix m n ρ W 0 j = 0 := by
  unfold quasilinearMatrix; fin_cases j <;> simp at hj ⊢
@[simp, grind =] theorem quasilinearMatrix_one_zero (m n ρ : ℝ) (W : Fin 5 → ℝ) :
    quasilinearMatrix m n ρ W 1 0 =
      -(W 1 / W 0) ^ 2 + W 2 / ρ * (W 0 / W 3) * tubeLawDeriv m n (W 0 / W 3) := by
  unfold quasilinearMatrix; rfl
@[simp, grind =] theorem quasilinearMatrix_one_one (m n ρ : ℝ) (W : Fin 5 → ℝ) :
    quasilinearMatrix m n ρ W 1 1 = 2 * (W 1 / W 0) := by unfold quasilinearMatrix; rfl
@[simp, grind =] theorem quasilinearMatrix_one_two (m n ρ : ℝ) (W : Fin 5 → ℝ) :
    quasilinearMatrix m n ρ W 1 2 = W 0 / ρ * tubeLaw m n (W 0 / W 3) := by
  unfold quasilinearMatrix; rfl
@[simp, grind =] theorem quasilinearMatrix_one_three (m n ρ : ℝ) (W : Fin 5 → ℝ) :
    quasilinearMatrix m n ρ W 1 3 =
      -(W 0 / W 3) ^ 2 * (W 2 / ρ) * tubeLawDeriv m n (W 0 / W 3) := by
  unfold quasilinearMatrix; rfl
@[simp, grind =] theorem quasilinearMatrix_one_four (m n ρ : ℝ) (W : Fin 5 → ℝ) :
    quasilinearMatrix m n ρ W 1 4 = W 0 / ρ := by unfold quasilinearMatrix; rfl
@[simp, grind =] theorem quasilinearMatrix_two_le (m n ρ : ℝ) (W : Fin 5 → ℝ)
    {i j : Fin 5} (hi : 2 ≤ i.1) : quasilinearMatrix m n ρ W i j = 0 := by
  unfold quasilinearMatrix; fin_cases i <;> fin_cases j <;> simp at hi ⊢

/-- Extended 5-component source vector `R̃(W) = Fin.append (bloodFlowSource ρ γ μ g W) 0`. -/
noncomputable def extendedSource (ρ γ μ g : ℝ) (W : Fin 5 → ℝ) : Fin 5 → ℝ :=
  Fin.append (bloodFlowSource ρ γ μ g W) (0 : Fin 3 → ℝ)
theorem extendedSource_def (ρ γ μ g : ℝ) (W : Fin 5 → ℝ) :
    extendedSource ρ γ μ g W = Fin.append (bloodFlowSource ρ γ μ g W) (0 : Fin 3 → ℝ) := by
  unfold extendedSource; rfl
@[simp, grind =] theorem stateU_extendedSource (ρ γ μ g : ℝ) (W : Fin 5 → ℝ) :
    stateU (extendedSource ρ γ μ g W) = bloodFlowSource ρ γ μ g W := by
  unfold extendedSource; ext i; exact Fin.append_left (bloodFlowSource ρ γ μ g W) (0 : Fin 3 → ℝ) i
@[simp, grind =] theorem stateSigma_extendedSource (ρ γ μ g : ℝ) (W : Fin 5 → ℝ) :
    stateSigma (extendedSource ρ γ μ g W) = 0 := by
  unfold extendedSource; ext i; exact Fin.append_right (bloodFlowSource ρ γ μ g W) (0 : Fin 3 → ℝ) i

private lemma hasDerivAt_extendState {U : ℝ → Fin 2 → ℝ} {σ : ℝ → Fin 3 → ℝ}
    {U' : Fin 2 → ℝ} {σ' : Fin 3 → ℝ} {x : ℝ}
    (hU : HasDerivAt U U' x) (hσ : HasDerivAt σ σ' x) :
    HasDerivAt (fun s ↦ extendState (U s) (σ s)) (extendState U' σ') x := by
  rw [hasDerivAt_pi]; intro i; fin_cases i
  exacts [(hasDerivAt_pi.mp hU) 0, (hasDerivAt_pi.mp hU) 1,
    (hasDerivAt_pi.mp hσ) 0, (hasDerivAt_pi.mp hσ) 1, (hasDerivAt_pi.mp hσ) 2]

/-- Quotient-rule derivative of the convective momentum flux `q(x)^2 / A(x)` for `A(x) ≠ 0`. -/
theorem hasDerivAt_sq_div {A q : ℝ → ℝ} {A' q' x : ℝ}
    (hA : HasDerivAt A A' x) (hq : HasDerivAt q q' x) (hA0 : A x ≠ 0) :
    HasDerivAt (fun s ↦ q s ^ 2 / A s)
      (-(q x / A x) ^ 2 * A' + 2 * (q x / A x) * q') x := by
  convert (hq.fun_pow 2).fun_div hA hA0 using 1
  simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]
  field_simp [hA0]; ring

/-- Chain-rule derivative of the internal pressure `p(x) = K(x) * φ(A(x) / A₀(x)) + pₑ(x)` for
`A(x) > 0` and `A₀(x) > 0`. -/
theorem hasDerivAt_internalPressure_comp {m n x : ℝ} {A K A₀ pₑ : ℝ → ℝ}
    {A' K' A₀' pₑ' : ℝ} (hA : HasDerivAt A A' x) (hK : HasDerivAt K K' x)
    (hA₀ : HasDerivAt A₀ A₀' x) (hpₑ : HasDerivAt pₑ pₑ' x)
    (hA_pos : 0 < A x) (hA₀_pos : 0 < A₀ x) :
    HasDerivAt (fun s ↦ internalPressure m n (A s) (K s) (A₀ s) (pₑ s))
      (K' * tubeLaw m n (A x / A₀ x) +
        K x * tubeLawDeriv m n (A x / A₀ x) * (A' / A₀ x - A x / A₀ x ^ 2 * A₀') + pₑ') x := by
  have hr := hA.fun_div hA₀ hA₀_pos.ne'
  have hφ : HasDerivAt (fun s ↦ tubeLaw m n (A s / A₀ s))
      (tubeLawDeriv m n (A x / A₀ x) * ((A' * A₀ x - A x * A₀') / A₀ x ^ 2)) x := by
    simpa [Function.comp_def] using (hasDerivAt_tubeLaw (div_pos hA_pos hA₀_pos)).comp x hr
  have hprod := (hK.fun_mul hφ).fun_add hpₑ
  have heq : K' * tubeLaw m n (A x / A₀ x) +
      K x * tubeLawDeriv m n (A x / A₀ x) * (A' / A₀ x - A x / A₀ x ^ 2 * A₀') + pₑ' =
      K' * tubeLaw m n (A x / A₀ x) +
        K x * (tubeLawDeriv m n (A x / A₀ x) * ((A' * A₀ x - A x * A₀') / A₀ x ^ 2)) + pₑ' := by
    field_simp [hA₀_pos.ne']
  rw [heq]
  exact hprod

/-- Spatial chain-rule identity for the conservative flux:
`∂_x F(U(x), σ(x)) = JF_U(W) U'(x) + JF_σ(W) σ'(x)` for `m ≠ -1`, `A > 0`, `A₀ > 0`. -/
theorem hasDerivAt_bloodFlowFlux_comp {m n ρ x : ℝ} {U : ℝ → Fin 2 → ℝ}
    {σ : ℝ → Fin 3 → ℝ} {U' : Fin 2 → ℝ} {σ' : Fin 3 → ℝ}
    (hm : m ≠ -1) (hA : 0 < U x 0) (hA₀ : 0 < σ x 1)
    (hU : HasDerivAt U U' x) (hσ : HasDerivAt σ σ' x) :
    HasDerivAt (fun s ↦ bloodFlowFlux m n ρ (extendState (U s) (σ s)))
      (fluxJacobianU m n ρ (extendState (U x) (σ x)) *ᵥ U' +
        fluxJacobianSigma m n ρ (extendState (U x) (σ x)) *ᵥ σ') x := by
  have hU0 := (hasDerivAt_pi.mp hU) 0
  have hU1 := (hasDerivAt_pi.mp hU) 1
  have hσ0 := (hasDerivAt_pi.mp hσ) 0
  have hσ1 := (hasDerivAt_pi.mp hσ) 1
  have hq2 := hasDerivAt_sq_div hU0 hU1 hA.ne'
  have ha := hU0.fun_div hσ1 hA₀.ne'
  have htilde : HasDerivAt (fun s ↦ tubePotentialTildePhi m n (U s 0 / σ s 1))
      ((U x 0 / σ x 1 * tubeLawDeriv m n (U x 0 / σ x 1)) *
        ((U' 0 * σ x 1 - U x 0 * σ' 1) / σ x 1 ^ 2)) x := by
    simpa [Function.comp_def] using
      (hasDerivAt_tubePotentialTildePhi hm (div_pos hA hA₀)).comp x ha
  have hterm2 := ((hσ0.fun_mul hσ1).div_const ρ).fun_mul htilde
  have h1 := hq2.fun_add hterm2
  rw [hasDerivAt_pi, Fin.forall_fin_two]
  refine ⟨?_, ?_⟩
  · have heq0 : (fluxJacobianU m n ρ (extendState (U x) (σ x)) *ᵥ U' +
        fluxJacobianSigma m n ρ (extendState (U x) (σ x)) *ᵥ σ') 0 = U' 1 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [heq0]; exact hU1
  · have heq1 : (fluxJacobianU m n ρ (extendState (U x) (σ x)) *ᵥ U' +
        fluxJacobianSigma m n ρ (extendState (U x) (σ x)) *ᵥ σ') 1 =
        -(U x 1 / U x 0) ^ 2 * U' 0 + 2 * (U x 1 / U x 0) * U' 1 +
          ((σ' 0 * σ x 1 + σ x 0 * σ' 1) / ρ * tubePotentialTildePhi m n (U x 0 / σ x 1) +
            σ x 0 * σ x 1 / ρ * (U x 0 / σ x 1 * tubeLawDeriv m n (U x 0 / σ x 1) *
              ((U' 0 * σ x 1 - U x 0 * σ' 1) / σ x 1 ^ 2))) := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three]
      field_simp [hA.ne', hA₀.ne']; ring
    rw [heq1]; exact h1

private lemma noncons_add_jf_one_zero {m n ρ : ℝ} {W : Fin 5 → ℝ}
    (hm : m ≠ -1) (hA : 0 < W 0) (hA₀ : 0 < W 3) :
    nonconsMatrix m n ρ W 1 0 + fluxJacobianSigma m n ρ W 1 0 =
      W 0 / ρ * tubeLaw m n (W 0 / W 3) := by
  have hrel := tubePotentialPhi_add_tildePhi (n := n) hm (div_pos hA hA₀)
  simp only [nonconsMatrix_one_zero, fluxJacobianSigma_one_zero, ← mul_add, hrel]
  field_simp [hA₀.ne']

/-- Sum `S(W) + JF_σ(W)` yields the parameter columns of `A(W)` for `m ≠ -1`, `A > 0`, `A₀ > 0`. -/
theorem nonconsMatrix_add_fluxJacobianSigma {m n ρ : ℝ} {W : Fin 5 → ℝ}
    (hm : m ≠ -1) (hA : 0 < W 0) (hA₀ : 0 < W 3) :
    nonconsMatrix m n ρ W + fluxJacobianSigma m n ρ W =
      Matrix.of fun i j ↦ match i.1, j.1 with
        | 1, 0 => W 0 / ρ * tubeLaw m n (W 0 / W 3)
        | 1, 1 => -(W 0 / W 3) ^ 2 * (W 2 / ρ) * tubeLawDeriv m n (W 0 / W 3)
        | 1, 2 => W 0 / ρ
        | _, _ => 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [nonconsMatrix, fluxJacobianSigma]
  · simpa [nonconsMatrix, fluxJacobianSigma] using noncons_add_jf_one_zero hm hA hA₀
  · ring

private lemma add_noncons_jf_mulVec {m n ρ : ℝ} {W : Fin 5 → ℝ}
    (hm : m ≠ -1) (hA : 0 < W 0) (hA₀ : 0 < W 3) (σ' : Fin 3 → ℝ) :
    ((nonconsMatrix m n ρ W + fluxJacobianSigma m n ρ W) *ᵥ σ') 0 = 0 ∧
    ((nonconsMatrix m n ρ W + fluxJacobianSigma m n ρ W) *ᵥ σ') 1 =
      W 0 / ρ * tubeLaw m n (W 0 / W 3) * σ' 0 -
        (W 0 / W 3) ^ 2 * (W 2 / ρ) * tubeLawDeriv m n (W 0 / W 3) * σ' 1 +
        W 0 / ρ * σ' 2 := by
  refine ⟨by simp [Matrix.mulVec, dotProduct], ?_⟩
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.add_apply,
    noncons_add_jf_one_zero hm hA hA₀, nonconsMatrix_one_one, fluxJacobianSigma_one_one,
    nonconsMatrix_one_two, fluxJacobianSigma_one_two, add_zero]
  ring

private lemma forall_fin_five {P : Fin 5 → Prop} :
    (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3, h 4⟩, fun ⟨h0, h1, h2, h3, h4⟩ i ↦ by fin_cases i <;> assumption⟩

/-- Block action of the 5-by-5 quasilinear matrix `A(W)` on a tangent vector `extendState U' σ'`. -/
theorem quasilinearMatrix_mulVec_extendState {m n ρ : ℝ} {W : Fin 5 → ℝ}
    (hm : m ≠ -1) (hA : 0 < W 0) (hA₀ : 0 < W 3) (U' : Fin 2 → ℝ) (σ' : Fin 3 → ℝ) :
    quasilinearMatrix m n ρ W *ᵥ extendState U' σ' =
      extendState (fluxJacobianU m n ρ W *ᵥ U' +
        (nonconsMatrix m n ρ W + fluxJacobianSigma m n ρ W) *ᵥ σ') 0 := by
  have hσ := (add_noncons_jf_mulVec (n := n) (ρ := ρ) hm hA hA₀ σ').2
  rw [funext_iff, forall_fin_five]
  refine ⟨by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five], ?_,
    by simp [Matrix.mulVec, dotProduct], by simp [Matrix.mulVec, dotProduct],
    by simp [Matrix.mulVec, dotProduct]⟩
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, Pi.add_apply, extendState_zero,
    extendState_one, extendState_two, extendState_three, extendState_four,
    quasilinearMatrix_one_zero, quasilinearMatrix_one_one, quasilinearMatrix_one_two,
    quasilinearMatrix_one_three, quasilinearMatrix_one_four, Fin.sum_univ_two,
    fluxJacobianU_one_zero, fluxJacobianU_one_one]
  change _ = _ + ((nonconsMatrix m n ρ W + fluxJacobianSigma m n ρ W) *ᵥ σ') 1
  rw [hσ]; ring

/-- Pointwise equivalence between `\eqref{eq:model}` and `\eqref{compform}` at `(x, t)` for
`m ≠ -1` and physical states. -/
theorem model_eq_iff_compform {m n ρ γ μ x t : ℝ} {U : ℝ → ℝ → Fin 2 → ℝ}
    {σ : ℝ → Fin 3 → ℝ} {g : ℝ → ℝ} {U_t U_x : Fin 2 → ℝ} {σ_x : Fin 3 → ℝ}
    (hm : m ≠ -1) (hphys : IsPhysicalState (extendState (U x t) (σ x)))
    (hUt : HasDerivAt (fun τ ↦ U x τ) U_t t)
    (hUx : HasDerivAt (fun s ↦ U s t) U_x x)
    (hσx : HasDerivAt σ σ_x x) :
    (deriv (fun τ ↦ U x τ 0) t + deriv (fun s ↦ U s t 1) x = 0 ∧
      deriv (fun τ ↦ U x τ 1) t + deriv (fun s ↦ U s t 1 ^ 2 / U s t 0) x +
        U x t 0 / ρ *
          deriv (fun s ↦ internalPressure m n (U s t 0) (σ s 0) (σ s 1) (σ s 2)) x =
          -frictionForce γ μ (U x t 0) (U x t 1) / ρ + g x * U x t 0)
    ↔
    (deriv (fun τ ↦ U x τ) t +
        deriv (fun s ↦ bloodFlowFlux m n ρ (extendState (U s t) (σ s))) x +
        nonconsMatrix m n ρ (extendState (U x t) (σ x)) *ᵥ deriv σ x =
      bloodFlowSource ρ γ μ (g x) (extendState (U x t) (σ x))) := by
  have hA : 0 < U x t 0 := hphys.1
  have hA₀ : 0 < σ x 1 := hphys.2.2
  have hdUx0 := (hasDerivAt_pi.mp hUx) 0
  have hdUx1 := (hasDerivAt_pi.mp hUx) 1
  have hq2 := (hasDerivAt_sq_div hdUx0 hdUx1 hA.ne').deriv
  have hp := (hasDerivAt_internalPressure_comp (m := m) (n := n) hdUx0 ((hasDerivAt_pi.mp hσx) 0)
    ((hasDerivAt_pi.mp hσx) 1) ((hasDerivAt_pi.mp hσx) 2) hA hA₀).deriv
  have hF := (hasDerivAt_bloodFlowFlux_comp (m := m) (n := n) (ρ := ρ)
    (U := fun s ↦ U s t) hm hA hA₀ hUx hσx).deriv
  have hmulσ := add_noncons_jf_mulVec (m := m) (n := n) (ρ := ρ) hm hphys.1 hphys.2.2 σ_x
  rw [((hasDerivAt_pi.mp hUt) 0).deriv, ((hasDerivAt_pi.mp hUt) 1).deriv, hdUx1.deriv, hq2, hp,
    hUt.deriv, hF, hσx.deriv, add_assoc U_t, add_assoc (fluxJacobianU _ _ _ _ *ᵥ _),
    ← Matrix.add_mulVec, add_comm (fluxJacobianSigma _ _ _ _), funext_iff, Fin.forall_fin_two]
  simp only [Pi.add_apply]
  rw [hmulσ.1, hmulσ.2]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, fluxJacobianU_zero_zero,
    fluxJacobianU_zero_one, fluxJacobianU_one_zero, fluxJacobianU_one_one, bloodFlowSource_zero,
    bloodFlowSource_one, extendState_zero, extendState_one, extendState_two, extendState_three,
    frictionForce_def]
  constructor <;> rintro ⟨h0, h1⟩ <;> refine ⟨by linarith, ?_⟩
  · convert h1 using 1
    · field_simp [hA.ne', hA₀.ne']; ring
    · ring
  · convert h1 using 1
    · field_simp [hA.ne', hA₀.ne']; ring
    · ring

/-- Pointwise equivalence between `\eqref{compform}` and `\eqref{eq:systemextended}` at `(x, t)`
for `m ≠ -1` and physical states. -/
theorem compform_iff_quasilinear_system {m n ρ γ μ x t : ℝ} {U : ℝ → ℝ → Fin 2 → ℝ}
    {σ : ℝ → Fin 3 → ℝ} {g : ℝ → ℝ} {U_t U_x : Fin 2 → ℝ} {σ_x : Fin 3 → ℝ}
    (hm : m ≠ -1) (hphys : IsPhysicalState (extendState (U x t) (σ x)))
    (hUt : HasDerivAt (fun τ ↦ U x τ) U_t t)
    (hUx : HasDerivAt (fun s ↦ U s t) U_x x)
    (hσx : HasDerivAt σ σ_x x) :
    (deriv (fun τ ↦ U x τ) t +
        deriv (fun s ↦ bloodFlowFlux m n ρ (extendState (U s t) (σ s))) x +
        nonconsMatrix m n ρ (extendState (U x t) (σ x)) *ᵥ deriv σ x =
      bloodFlowSource ρ γ μ (g x) (extendState (U x t) (σ x)))
    ↔
    (deriv (fun τ ↦ extendState (U x τ) (σ x)) t +
        quasilinearMatrix m n ρ (extendState (U x t) (σ x)) *ᵥ
          deriv (fun s ↦ extendState (U s t) (σ s)) x =
      extendedSource ρ γ μ (g x) (extendState (U x t) (σ x))) := by
  have hF := (hasDerivAt_bloodFlowFlux_comp (m := m) (n := n) (ρ := ρ)
    (U := fun s ↦ U s t) hm hphys.1 hphys.2.2 hUx hσx).deriv
  have hWt := (hasDerivAt_extendState hUt (hasDerivAt_const t (σ x))).deriv
  have hWx := (hasDerivAt_extendState hUx hσx).deriv
  have hAW := quasilinearMatrix_mulVec_extendState (m := m) (n := n) (ρ := ρ)
    hm hphys.1 hphys.2.2 U_x σ_x
  rw [hUt.deriv, hF, hσx.deriv, hWt, hWx, hAW]
  simp only [add_assoc, ← Matrix.add_mulVec]
  rw [show extendState U_t (0 : Fin 3 → ℝ) + extendState
      (fluxJacobianU m n ρ (extendState (U x t) (σ x)) *ᵥ U_x +
        (nonconsMatrix m n ρ (extendState (U x t) (σ x)) +
          fluxJacobianSigma m n ρ (extendState (U x t) (σ x))) *ᵥ σ_x) 0 =
      extendState
        (U_t + (fluxJacobianU m n ρ (extendState (U x t) (σ x)) *ᵥ U_x +
          (fluxJacobianSigma m n ρ (extendState (U x t) (σ x)) +
            nonconsMatrix m n ρ (extendState (U x t) (σ x))) *ᵥ σ_x)) 0 from by
      ext i; fin_cases i <;> simp [add_comm (fluxJacobianSigma _ _ _ _)]]
  rw [extendedSource_def, ← extendState_def]
  exact ⟨fun h ↦ by rw [h], fun h ↦ by simpa [stateU_extendState] using congrArg stateU h⟩

/-- Pointwise equivalence between `\eqref{eq:model}` and `\eqref{eq:systemextended}` at `(x, t)`
for `m ≠ -1` and physical states. -/
theorem model_eq_iff_quasilinear_system {m n ρ γ μ x t : ℝ} {U : ℝ → ℝ → Fin 2 → ℝ}
    {σ : ℝ → Fin 3 → ℝ} {g : ℝ → ℝ} {U_t U_x : Fin 2 → ℝ} {σ_x : Fin 3 → ℝ}
    (hm : m ≠ -1) (hphys : IsPhysicalState (extendState (U x t) (σ x)))
    (hUt : HasDerivAt (fun τ ↦ U x τ) U_t t)
    (hUx : HasDerivAt (fun s ↦ U s t) U_x x)
    (hσx : HasDerivAt σ σ_x x) :
    (deriv (fun τ ↦ U x τ 0) t + deriv (fun s ↦ U s t 1) x = 0 ∧
      deriv (fun τ ↦ U x τ 1) t + deriv (fun s ↦ U s t 1 ^ 2 / U s t 0) x +
        U x t 0 / ρ *
          deriv (fun s ↦ internalPressure m n (U s t 0) (σ s 0) (σ s 1) (σ s 2)) x =
          -frictionForce γ μ (U x t 0) (U x t 1) / ρ + g x * U x t 0)
    ↔
    (deriv (fun τ ↦ extendState (U x τ) (σ x)) t +
        quasilinearMatrix m n ρ (extendState (U x t) (σ x)) *ᵥ
          deriv (fun s ↦ extendState (U s t) (σ s)) x =
      extendedSource ρ γ μ (g x) (extendState (U x t) (σ x))) :=
  (model_eq_iff_compform hm hphys hUt hUx hσx).trans
    (compform_iff_quasilinear_system hm hphys hUt hUx hσx)

/-- Non-degenerate joint-hypothesis witness for `model_eq_iff_quasilinear_system` on arterial
parameters (`m = 1 / 2`, `n = 0`, `ρ = 1050`, `γ = 8`, `μ = 0.0045`, `g = 9.81`): exhibits a
smooth local state and vessel profile satisfying `IsPhysicalState`, all derivative hypotheses, and
both sides of `model_eq_iff_quasilinear_system`. -/
theorem model_eq_iff_quasilinear_system_witness :
    let m : ℝ := 1 / 2
    let n : ℝ := 0
    let ρ : ℝ := 1050
    let γ : ℝ := 8
    let μ : ℝ := 0.0045
    let x : ℝ := 0
    let t : ℝ := 0
    let p_e' : ℝ := 1050 * (9.81 - 4) - 8 * Real.pi * 0.0045 * 2 - 50
    let U : ℝ → ℝ → Fin 2 → ℝ := fun s τ ↦ ![1 + s - 2 * τ, 2 + 2 * s]
    let σ : ℝ → Fin 3 → ℝ := fun s ↦ ![100 + s, 1, p_e' * s]
    let g : ℝ → ℝ := fun _ ↦ 9.81
    let U_t : Fin 2 → ℝ := ![-2, 0]
    let U_x : Fin 2 → ℝ := ![1, 2]
    let σ_x : Fin 3 → ℝ := ![1, 0, p_e']
    m ≠ -1 ∧
      IsPhysicalState (extendState (U x t) (σ x)) ∧
      HasDerivAt (fun τ ↦ U x τ) U_t t ∧
      HasDerivAt (fun s ↦ U s t) U_x x ∧
      HasDerivAt σ σ_x x ∧
      (deriv (fun τ ↦ U x τ 0) t + deriv (fun s ↦ U s t 1) x = 0 ∧
        deriv (fun τ ↦ U x τ 1) t + deriv (fun s ↦ U s t 1 ^ 2 / U s t 0) x +
          U x t 0 / ρ *
            deriv (fun s ↦ internalPressure m n (U s t 0) (σ s 0) (σ s 1) (σ s 2)) x =
            -frictionForce γ μ (U x t 0) (U x t 1) / ρ + g x * U x t 0) ∧
      (deriv (fun τ ↦ extendState (U x τ) (σ x)) t +
          quasilinearMatrix m n ρ (extendState (U x t) (σ x)) *ᵥ
            deriv (fun s ↦ extendState (U s t) (σ s)) x =
        extendedSource ρ γ μ (g x) (extendState (U x t) (σ x))) := by
  intro m n ρ γ μ x t p_e' U σ g U_t U_x σ_x
  have hm : m ≠ -1 := by norm_num [m]
  have hphys : IsPhysicalState (extendState (U x t) (σ x)) := by
    rw [isPhysicalState_extendState]; norm_num [U, σ, x, t]
  have hUt : HasDerivAt (fun τ ↦ U x τ) U_t t := by
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · simpa [U, U_t] using (hasDerivAt_const t (1 + x)).fun_sub ((hasDerivAt_id t).const_mul 2)
    · simpa [U, U_t] using hasDerivAt_const t (2 + 2 * x)
  have hUx : HasDerivAt (fun s ↦ U s t) U_x x := by
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · simpa [U, U_x] using
        ((hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_id x)).fun_sub
          (hasDerivAt_const x (2 * t))
    · simpa [U, U_x] using (hasDerivAt_const x (2 : ℝ)).fun_add ((hasDerivAt_id x).const_mul 2)
  have hσx : HasDerivAt σ σ_x x := by
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · simpa [σ, σ_x] using (hasDerivAt_const x (100 : ℝ)).fun_add (hasDerivAt_id x)
    · simpa [σ, σ_x] using hasDerivAt_const x (1 : ℝ)
    · simpa [σ, σ_x] using (hasDerivAt_id x).const_mul p_e'
  have hq2 := (hasDerivAt_sq_div ((hasDerivAt_pi.mp hUx) 0) ((hasDerivAt_pi.mp hUx) 1)
    hphys.1.ne').deriv
  have hp := (hasDerivAt_internalPressure_comp (m := m) (n := n) ((hasDerivAt_pi.mp hUx) 0)
    ((hasDerivAt_pi.mp hσx) 0) ((hasDerivAt_pi.mp hσx) 1) ((hasDerivAt_pi.mp hσx) 2)
    hphys.1 hphys.2.2).deriv
  have hlhs : deriv (fun τ ↦ U x τ 0) t + deriv (fun s ↦ U s t 1) x = 0 ∧
      deriv (fun τ ↦ U x τ 1) t + deriv (fun s ↦ U s t 1 ^ 2 / U s t 0) x +
        U x t 0 / ρ *
          deriv (fun s ↦ internalPressure m n (U s t 0) (σ s 0) (σ s 1) (σ s 2)) x =
          -frictionForce γ μ (U x t 0) (U x t 1) / ρ + g x * U x t 0 := by
    rw [((hasDerivAt_pi.mp hUt) 0).deriv, ((hasDerivAt_pi.mp hUx) 1).deriv,
      ((hasDerivAt_pi.mp hUt) 1).deriv, hq2, hp]
    simp only [U, σ, U_t, U_x, σ_x, x, t, Matrix.cons_val_zero, Matrix.cons_val_one,
      tubeLaw_def, tubeLawDeriv_def, frictionForce_def]
    norm_num [m, n, ρ, γ, μ, g, p_e']; ring
  exact ⟨hm, hphys, hUt, hUx, hσx, hlhs,
    (model_eq_iff_quasilinear_system hm hphys hUt hUx hσx).mp hlhs⟩

end Papers.arxiv_2508_20638
