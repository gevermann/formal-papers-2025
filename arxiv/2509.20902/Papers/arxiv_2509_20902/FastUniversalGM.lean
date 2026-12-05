module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurii Nesterov, "Universal Complexity
   Bounds for Universal Gradient Methods in Nonlinear Optimization", arXiv:2509.20902,
   https://arxiv.org/abs/2509.20902. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_20902.UniversalOracle

import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Convex.Strong

/-!
# Universal Fast Gradient Method (UFGM)

Formalization of Section 6 Part 1 (`\label{sc-UFast}`) of Nesterov's paper: the Step-2 quadratic
equation $a_L(A)^2 = (A + a_L(A)) / L$ and ratio $\tau_L(A) = a_L(A) / (A + a_L(A))$, the
adaptive Universal Fast Gradient Method (`\label{met-UFGM}`) via pure `ℕ` recursion, and Theorem
`\label{th-UFGM}` establishing finite line-search termination, `\label{eq-AUBound}`,
`\label{eq-RTau}`, and `\label{eq-UFGM}`.

## Main declarations

- **Step-2 quadratic equation**: `ufgmStepCoeff`, `ufgmStepCoeff_pos`, `ufgmStepCoeff_sq_eq`,
  `ufgmStepCoeff_eq_of_sq_eq`, `ufgmStepCoeff_antitone`, `ufgmStepCoeff_tendsto_zero`,
  `ufgmStepRatio`, `ufgmStepRatio_pos`, `ufgmStepRatio_le_one`, `ufgmStepRatio_sq_div_one_sub`,
  `ufgmStepRatio_antitone`.
- **Method (`met-UFGM`)**: `ufgmTrialA`, `ufgmTrialANext`, `ufgmTrialTau`, `ufgmTrialX`,
  `ufgmTrialXHat`, `ufgmTrialY`, `ufgmLineSearchCond`, `ufgmStepIndex`, `ufgmState`, `ufgmY`,
  `ufgmL`, `ufgmA`, `ufgmLin`, `ufgmConst`, `ufgmV`, `ufgmIdx`, `ufgmStepWeight`, `ufgmANext`,
  `ufgmTau`, `ufgmXNext`, `ufgmXHat`, `ufgmPhi`, `ufgmPhiStar`.
- **Main theorem (`th-UFGM`)**: `ufgmLineSearch_exists`, `ufgmIdx_spec`,
  `ufgmA_mul_sub_le_ufgmPhiStar`, `ufgmL_succ_le_curvatureScaleBound`, `ufgmTau_antitone_step`,
  `ufgmTau_le_div`, `th_UFGM`.

## Source correspondence

Read against `SelfGMArXiv.tex` (`arXiv:2509.20902v1`):
- Section 6 (`\label{sc-UFast}`, lines 1274–1484): `\label{met-UFGM}`, `\label{th-UFGM}`,
  `\label{eq-AUBound}`, `\label{eq-RTau}`, `\label{eq-UFGM}`, `\label{eq-LKBound}`.

## Formalization notes

- Minor LaTeX typo in `SelfGMArXiv.tex:1302`: prints `\la \nabla f(x_{k+1,i_k}), y + \Psi(y)]`
  for `\la \nabla f(x_{k+1,i_k}), y \ra + \Psi(y)` (confirmed by `SelfGMArXiv.tex:1388`).
- Minor index typo in `SelfGMArXiv.tex:1349`: prints `t_{k+1,i+1} \leq t_{k+1,i}` for
  `t_{k,i+1} \leq t_{k,i}`.
-/

public section

noncomputable section

open Filter Optimization Set
open scoped Topology

namespace Papers.arxiv_2509_20902

section StepQuadratic

/-- Positive root $a_L(A) = \frac{1 + \sqrt{1 + 4LA}}{2L}$ of $a^2 = \frac{1}{L}(A + a)$. -/
def ufgmStepCoeff (L A : ℝ) : ℝ := (1 + Real.sqrt (1 + 4 * L * A)) / (2 * L)

/-- Definitional unfolding of `Papers.«arxiv-2509.20902».ufgmStepCoeff`. -/
theorem ufgmStepCoeff_def (L A : ℝ) :
    ufgmStepCoeff L A = (1 + Real.sqrt (1 + 4 * L * A)) / (2 * L) := by rfl

@[simp, grind =]
theorem ufgmStepCoeff_zero (L : ℝ) : ufgmStepCoeff L 0 = 1 / L := by
  rw [ufgmStepCoeff_def, mul_zero, add_zero, Real.sqrt_one]; ring

/-- Lower bound `1 / L ≤ ufgmStepCoeff L A` for `0 < L` and `0 ≤ A`. -/
theorem one_div_le_ufgmStepCoeff {L A : ℝ} (hL : 0 < L) (hA : 0 ≤ A) :
    1 / L ≤ ufgmStepCoeff L A := by
  rw [ufgmStepCoeff_def, le_div_iff₀ (mul_pos zero_lt_two hL)]
  have h1 : (1 : ℝ) ≤ Real.sqrt (1 + 4 * L * A) := by
    simpa using Real.sqrt_le_sqrt (by nlinarith : (1 : ℝ) ≤ 1 + 4 * L * A)
  rw [show 1 / L * (2 * L) = 2 by field_simp [hL.ne']]; linarith

/-- Strict positivity of `ufgmStepCoeff L A` for `0 < L` and `0 ≤ A`. -/
theorem ufgmStepCoeff_pos {L A : ℝ} (hL : 0 < L) (hA : 0 ≤ A) : 0 < ufgmStepCoeff L A :=
  lt_of_lt_of_le (one_div_pos.mpr hL) (one_div_le_ufgmStepCoeff hL hA)

/-- Defining quadratic equation `a ^ 2 = (A + a) / L` satisfied by `ufgmStepCoeff L A`. -/
theorem ufgmStepCoeff_sq_eq {L A : ℝ} (hL : 0 < L) (hA : 0 ≤ A) :
    ufgmStepCoeff L A ^ 2 = (A + ufgmStepCoeff L A) / L := by
  rw [ufgmStepCoeff_def]
  have hsq : Real.sqrt (1 + 4 * L * A) ^ 2 = 1 + 4 * L * A := Real.sq_sqrt (by nlinarith)
  field_simp [hL.ne']; nlinarith [hsq]

/-- Uniqueness of the positive root of `a ^ 2 = (A + a) / L`. -/
theorem ufgmStepCoeff_eq_of_sq_eq {L A a : ℝ} (hL : 0 < L) (hA : 0 ≤ A) (ha : 0 < a)
    (hsq : a ^ 2 = (A + a) / L) : a = ufgmStepCoeff L A := by
  set c := ufgmStepCoeff L A
  have hc_sq := ufgmStepCoeff_sq_eq hL hA
  have h1 : L * a ^ 2 - a = A := by field_simp [hL.ne'] at hsq; linarith
  have h2 : L * c ^ 2 - c = A := by field_simp [hL.ne'] at hc_sq; linarith
  have hLc : 1 ≤ L * c := by
    have h := mul_le_mul_of_nonneg_left (one_div_le_ufgmStepCoeff hL hA) hL.le
    rwa [mul_one_div_cancel hL.ne'] at h
  have hpos : 0 < L * (a + c) - 1 := by nlinarith
  have hfac : (a - c) * (L * (a + c) - 1) = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hpos.ne')

/-- Antitonicity of `ufgmStepCoeff L A` in `L > 0`. -/
theorem ufgmStepCoeff_antitone {L₁ L₂ A : ℝ} (hL₁ : 0 < L₁) (hL₁₂ : L₁ ≤ L₂) (hA : 0 ≤ A) :
    ufgmStepCoeff L₂ A ≤ ufgmStepCoeff L₁ A := by
  have hL₂ : 0 < L₂ := hL₁.trans_le hL₁₂
  set a₁ := ufgmStepCoeff L₁ A; set a₂ := ufgmStepCoeff L₂ A
  have ha₁_pos := ufgmStepCoeff_pos hL₁ hA
  have hsq₁ := ufgmStepCoeff_sq_eq hL₁ hA; have hsq₂ := ufgmStepCoeff_sq_eq hL₂ hA
  have h1 : L₁ * a₁ ^ 2 - a₁ = A := by field_simp [hL₁.ne'] at hsq₁; linarith
  have h2 : L₂ * a₂ ^ 2 - a₂ = A := by field_simp [hL₂.ne'] at hsq₂; linarith
  have hle : L₂ * a₂ ^ 2 - a₂ ≤ L₂ * a₁ ^ 2 - a₁ := by
    nlinarith [mul_le_mul_of_nonneg_right hL₁₂ (sq_nonneg a₁)]
  have hLc : 1 ≤ L₂ * a₂ := by
    have h := mul_le_mul_of_nonneg_left (one_div_le_ufgmStepCoeff hL₂ hA) hL₂.le
    rwa [mul_one_div_cancel hL₂.ne'] at h
  linarith [nonneg_of_mul_nonneg_left (by linarith : 0 ≤ (a₁ - a₂) * (L₂ * (a₁ + a₂) - 1))
    (by nlinarith : 0 < L₂ * (a₁ + a₂) - 1)]

/-- Decay `a_{k+1, i} → 0` as `i → ∞` for fixed `L > 0` and `A ≥ 0`. -/
theorem ufgmStepCoeff_tendsto_zero {L A : ℝ} (hL : 0 < L) (hA : 0 ≤ A) :
    Tendsto (fun i : ℕ ↦ ufgmStepCoeff ((2 : ℝ) ^ i * L) A) atTop (𝓝 0) := by
  have hbound : ∀ i : ℕ, ufgmStepCoeff ((2 : ℝ) ^ i * L) A ≤
      (1 / 2 : ℝ) ^ i / L + Real.sqrt (A / L) * Real.sqrt ((1 / 2 : ℝ) ^ i) := by
    intro i; set M : ℝ := (2 : ℝ) ^ i * L; have hM : 0 < M := mul_pos (pow_pos zero_lt_two i) hL
    have hsqrt_le : Real.sqrt (1 + 4 * M * A) ≤ 1 + 2 * Real.sqrt (M * A) := by
      rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
      nlinarith [Real.sq_sqrt (mul_nonneg hM.le hA), Real.sqrt_nonneg (M * A)]
    have hdiv : ufgmStepCoeff M A ≤ (2 + 2 * Real.sqrt (M * A)) / (2 * M) := by
      rw [ufgmStepCoeff_def]; exact div_le_div_of_nonneg_right (by linarith) (by linarith)
    have h2i : (2 : ℝ) ^ i ≠ 0 := pow_ne_zero i two_ne_zero
    have hinv : 1 / M = (1 / 2 : ℝ) ^ i / L := by
      dsimp only [M]; rw [one_div, mul_inv, ← inv_pow]; ring
    have hsqrt_eq : Real.sqrt (M * A) / M =
        Real.sqrt (A / L) * Real.sqrt ((1 / 2 : ℝ) ^ i) := by
      have harg : M * A / M ^ 2 = (A / L) * (1 / 2 : ℝ) ^ i := by
        dsimp only [M]
        rw [one_div, inv_pow]
        field_simp [h2i, hL.ne']
      calc Real.sqrt (M * A) / M
          = Real.sqrt (M * A) / Real.sqrt (M ^ 2) := by rw [Real.sqrt_sq hM.le]
        _ = Real.sqrt (M * A / M ^ 2) := (Real.sqrt_div (mul_nonneg hM.le hA) _).symm
        _ = Real.sqrt ((A / L) * (1 / 2 : ℝ) ^ i) := by rw [harg]
        _ = Real.sqrt (A / L) * Real.sqrt ((1 / 2 : ℝ) ^ i) :=
            Real.sqrt_mul (div_nonneg hA hL.le) _
    have hsplit : (2 + 2 * Real.sqrt (M * A)) / (2 * M) = 1 / M + Real.sqrt (M * A) / M := by
      field_simp [hM.ne']
    linarith [hdiv, hsplit, hinv, hsqrt_eq]
  have hhalf : Tendsto (fun i : ℕ ↦ (1 / 2 : ℝ) ^ i) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h1 : Tendsto (fun i : ℕ ↦ (1 / 2 : ℝ) ^ i / L) atTop (𝓝 0) := by
    simpa using hhalf.div_const L
  have hs : Tendsto (fun i : ℕ ↦ Real.sqrt ((1 / 2 : ℝ) ^ i)) atTop (𝓝 0) := by
    have h := Real.continuous_sqrt.continuousAt.tendsto.comp hhalf
    rwa [Real.sqrt_zero] at h
  have h2 : Tendsto (fun i : ℕ ↦ Real.sqrt (A / L) * Real.sqrt ((1 / 2 : ℝ) ^ i))
      atTop (𝓝 0) := by
    have h := hs.const_mul (Real.sqrt (A / L)); rwa [mul_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using h1.add h2)
    (fun i ↦ (ufgmStepCoeff_pos (mul_pos (pow_pos zero_lt_two i) hL) hA).le) hbound

/-- Step ratio $\tau_L(A) = \frac{a_L(A)}{A + a_L(A)}$. -/
def ufgmStepRatio (L A : ℝ) : ℝ := ufgmStepCoeff L A / (A + ufgmStepCoeff L A)

/-- Definitional unfolding of `Papers.«arxiv-2509.20902».ufgmStepRatio`. -/
theorem ufgmStepRatio_def (L A : ℝ) :
    ufgmStepRatio L A = ufgmStepCoeff L A / (A + ufgmStepCoeff L A) := by rfl

@[simp, grind =]
theorem ufgmStepRatio_zero {L : ℝ} (hL : 0 < L) : ufgmStepRatio L 0 = 1 := by
  rw [ufgmStepRatio_def, zero_add]; exact div_self (ufgmStepCoeff_pos hL le_rfl).ne'

/-- Strict positivity of `ufgmStepRatio L A` for `0 < L` and `0 ≤ A`. -/
theorem ufgmStepRatio_pos {L A : ℝ} (hL : 0 < L) (hA : 0 ≤ A) : 0 < ufgmStepRatio L A :=
  div_pos (ufgmStepCoeff_pos hL hA) (add_pos_of_nonneg_of_pos hA (ufgmStepCoeff_pos hL hA))

/-- Upper bound `ufgmStepRatio L A ≤ 1` for `0 < L` and `0 ≤ A`. -/
theorem ufgmStepRatio_le_one {L A : ℝ} (hL : 0 < L) (hA : 0 ≤ A) : ufgmStepRatio L A ≤ 1 := by
  rw [ufgmStepRatio_def, div_le_one (add_pos_of_nonneg_of_pos hA (ufgmStepCoeff_pos hL hA))]
  linarith

/-- Strict upper bound `ufgmStepRatio L A < 1` for `0 < L` and `0 < A`. -/
theorem ufgmStepRatio_lt_one {L A : ℝ} (hL : 0 < L) (hA : 0 < A) : ufgmStepRatio L A < 1 := by
  rw [ufgmStepRatio_def, div_lt_one (add_pos hA (ufgmStepCoeff_pos hL hA.le))]; linarith

/-- Quadratic relation `L * (A + a_L(A)) * τ_L(A) ^ 2 = 1` for `0 < L` and `0 ≤ A`. -/
theorem mul_ufgmStepRatio_sq {L A : ℝ} (hL : 0 < L) (hA : 0 ≤ A) :
    L * (A + ufgmStepCoeff L A) * ufgmStepRatio L A ^ 2 = 1 := by
  rw [ufgmStepRatio_def]
  have hden : A + ufgmStepCoeff L A ≠ 0 :=
    (add_pos_of_nonneg_of_pos hA (ufgmStepCoeff_pos hL hA)).ne'
  field_simp [hL.ne', hden]; rw [ufgmStepCoeff_sq_eq hL hA]; field_simp [hL.ne']

/-- Identity `τ_L(A) ^ 2 / (1 - τ_L(A)) = 1 / (L * A)` for `0 < L` and `0 < A`. -/
theorem ufgmStepRatio_sq_div_one_sub {L A : ℝ} (hL : 0 < L) (hA : 0 < A) :
    ufgmStepRatio L A ^ 2 / (1 - ufgmStepRatio L A) = 1 / (L * A) := by
  have hden : A + ufgmStepCoeff L A ≠ 0 := (add_pos hA (ufgmStepCoeff_pos hL hA.le)).ne'
  have h1m : 1 - ufgmStepRatio L A = A / (A + ufgmStepCoeff L A) := by
    rw [ufgmStepRatio_def]; field_simp [hden]; ring
  rw [h1m, ufgmStepRatio_def]; field_simp [hL.ne', hA.ne', hden]
  rw [ufgmStepCoeff_sq_eq hL hA.le]; field_simp [hL.ne']

/-- Joint antitonicity of `ufgmStepRatio L A` in `0 < L₁ ≤ L₂` and `0 ≤ A₁ ≤ A₂`. -/
theorem ufgmStepRatio_antitone {L₁ L₂ A₁ A₂ : ℝ} (hL₁ : 0 < L₁) (hL₁₂ : L₁ ≤ L₂)
    (hA₁ : 0 ≤ A₁) (hA₁₂ : A₁ ≤ A₂) : ufgmStepRatio L₂ A₂ ≤ ufgmStepRatio L₁ A₁ := by
  have hL₂ := hL₁.trans_le hL₁₂; have hA₂ := hA₁.trans hA₁₂
  rcases hA₁.eq_or_lt with rfl | hA₁_pos
  · rw [ufgmStepRatio_zero hL₁]; exact ufgmStepRatio_le_one hL₂ hA₂
  · have hA₂_pos := hA₁_pos.trans_le hA₁₂
    set τ₁ := ufgmStepRatio L₁ A₁; set τ₂ := ufgmStepRatio L₂ A₂
    have hτ₁_pos := ufgmStepRatio_pos hL₁ hA₁; have hτ₂_pos := ufgmStepRatio_pos hL₂ hA₂
    have h1m₁ : 0 < 1 - τ₁ := sub_pos.mpr (ufgmStepRatio_lt_one hL₁ hA₁_pos)
    have h1m₂ : 0 < 1 - τ₂ := sub_pos.mpr (ufgmStepRatio_lt_one hL₂ hA₂_pos)
    have hfrac : τ₂ ^ 2 / (1 - τ₂) ≤ τ₁ ^ 2 / (1 - τ₁) := by
      rw [ufgmStepRatio_sq_div_one_sub hL₁ hA₁_pos, ufgmStepRatio_sq_div_one_sub hL₂ hA₂_pos]
      exact one_div_le_one_div_of_le (mul_pos hL₁ hA₁_pos) (mul_le_mul hL₁₂ hA₁₂ hA₁ hL₂.le)
    rw [div_le_div_iff₀ h1m₂ h1m₁] at hfrac
    linarith [nonpos_of_mul_nonpos_left (by linarith : (τ₂ - τ₁) * (τ₁ + τ₂ * (1 - τ₁)) ≤ 0)
      (by positivity : 0 < τ₁ + τ₂ * (1 - τ₁))]

end StepQuadratic

section UFGMMethod

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Trial step weight $a_{k+1,i} = a_{2^i L}(A)$. -/
def ufgmTrialA (L A : ℝ) (i : ℕ) : ℝ := ufgmStepCoeff ((2 : ℝ) ^ i * L) A

theorem ufgmTrialA_def (L A : ℝ) (i : ℕ) :
    ufgmTrialA L A i = ufgmStepCoeff ((2 : ℝ) ^ i * L) A := by rfl

/-- Trial cumulative weight $A_{k+1,i} = A + a_{k+1,i}$. -/
def ufgmTrialANext (L A : ℝ) (i : ℕ) : ℝ := A + ufgmTrialA L A i

theorem ufgmTrialANext_def (L A : ℝ) (i : ℕ) :
    ufgmTrialANext L A i = A + ufgmTrialA L A i := by rfl

/-- Trial step ratio $\tau_{k,i} = \tau_{2^i L}(A)$. -/
def ufgmTrialTau (L A : ℝ) (i : ℕ) : ℝ := ufgmStepRatio ((2 : ℝ) ^ i * L) A

theorem ufgmTrialTau_def (L A : ℝ) (i : ℕ) :
    ufgmTrialTau L A i = ufgmStepRatio ((2 : ℝ) ^ i * L) A := by rfl

/-- Trial extrapolated point $x_{k+1,i} = \tau_{k,i} v + (1 - \tau_{k,i}) y$. -/
def ufgmTrialX (y : E) (L A : ℝ) (v : E) (i : ℕ) : E :=
  ufgmTrialTau L A i • v + (1 - ufgmTrialTau L A i) • y

theorem ufgmTrialX_def (y : E) (L A : ℝ) (v : E) (i : ℕ) :
    ufgmTrialX y L A v i = ufgmTrialTau L A i • v + (1 - ufgmTrialTau L A i) • y := by rfl

/-- Trial auxiliary proximal point $\hat{x}_{k+1,i}$. -/
def ufgmTrialXHat (Q : Set E) (f d Ψ : E → ℝ) (y : E) (L A : ℝ) (v : E) (i : ℕ) : E :=
  closedStrongConvexArgmin Q d Ψ
    (ufgmTrialA L A i • fderiv ℝ f (ufgmTrialX y L A v i) - fderiv ℝ d v)
    (ufgmTrialA L A i) 1

theorem ufgmTrialXHat_def (Q : Set E) (f d Ψ : E → ℝ) (y : E) (L A : ℝ) (v : E) (i : ℕ) :
    ufgmTrialXHat Q f d Ψ y L A v i =
      closedStrongConvexArgmin Q d Ψ
        (ufgmTrialA L A i • fderiv ℝ f (ufgmTrialX y L A v i) - fderiv ℝ d v)
        (ufgmTrialA L A i) 1 := by rfl

/-- Trial averaged iterate $y_{k+1,i} = \tau_{k,i} \hat{x}_{k+1,i} + (1 - \tau_{k,i}) y$. -/
def ufgmTrialY (Q : Set E) (f d Ψ : E → ℝ) (y : E) (L A : ℝ) (v : E) (i : ℕ) : E :=
  ufgmTrialTau L A i • ufgmTrialXHat Q f d Ψ y L A v i + (1 - ufgmTrialTau L A i) • y

theorem ufgmTrialY_def (Q : Set E) (f d Ψ : E → ℝ) (y : E) (L A : ℝ) (v : E) (i : ℕ) :
    ufgmTrialY Q f d Ψ y L A v i =
      ufgmTrialTau L A i • ufgmTrialXHat Q f d Ψ y L A v i + (1 - ufgmTrialTau L A i) • y := by
  rfl

/-- Step-2 line-search acceptance condition for `met-UFGM` at trial index `i : ℕ`. -/
def ufgmLineSearchCond (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (y : E) (L A : ℝ) (v : E)
    (i : ℕ) : Prop :=
  f (ufgmTrialY Q f d Ψ y L A v i) ≤
    f (ufgmTrialX y L A v i) +
      fderiv ℝ f (ufgmTrialX y L A v i) (ufgmTrialY Q f d Ψ y L A v i - ufgmTrialX y L A v i) +
      (1 / 2 : ℝ) * ((2 : ℝ) ^ i * L) *
        ‖ufgmTrialY Q f d Ψ y L A v i - ufgmTrialX y L A v i‖ ^ 2 +
      (ε / 2) * ufgmTrialTau L A i

theorem ufgmLineSearchCond_def (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (y : E) (L A : ℝ) (v : E)
    (i : ℕ) :
    ufgmLineSearchCond Q f d Ψ ε y L A v i =
      (f (ufgmTrialY Q f d Ψ y L A v i) ≤
        f (ufgmTrialX y L A v i) +
          fderiv ℝ f (ufgmTrialX y L A v i)
            (ufgmTrialY Q f d Ψ y L A v i - ufgmTrialX y L A v i) +
          (1 / 2 : ℝ) * ((2 : ℝ) ^ i * L) *
            ‖ufgmTrialY Q f d Ψ y L A v i - ufgmTrialX y L A v i‖ ^ 2 +
          (ε / 2) * ufgmTrialTau L A i) := by rfl

@[simp, grind =]
theorem ufgmLineSearchCond_iff (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (y : E) (L A : ℝ) (v : E)
    (i : ℕ) :
    ufgmLineSearchCond Q f d Ψ ε y L A v i ↔
      f (ufgmTrialY Q f d Ψ y L A v i) ≤
        f (ufgmTrialX y L A v i) +
          fderiv ℝ f (ufgmTrialX y L A v i)
            (ufgmTrialY Q f d Ψ y L A v i - ufgmTrialX y L A v i) +
          (1 / 2 : ℝ) * ((2 : ℝ) ^ i * L) *
            ‖ufgmTrialY Q f d Ψ y L A v i - ufgmTrialX y L A v i‖ ^ 2 +
          (ε / 2) * ufgmTrialTau L A i := Iff.rfl

/-- Smallest trial index `i : ℕ` satisfying `ufgmLineSearchCond`, defaulting to `0`. -/
def ufgmStepIndex (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (y : E) (L A : ℝ) (v : E) : ℕ :=
  @dite ℕ (∃ i : ℕ, ufgmLineSearchCond Q f d Ψ ε y L A v i) (Classical.propDecidable _)
    (fun h ↦ @Nat.find _ (Classical.decPred _) h) (fun _ ↦ 0)

theorem ufgmStepIndex_def (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (y : E) (L A : ℝ) (v : E) :
    ufgmStepIndex Q f d Ψ ε y L A v =
      @dite ℕ (∃ i : ℕ, ufgmLineSearchCond Q f d Ψ ε y L A v i) (Classical.propDecidable _)
        (fun h ↦ @Nat.find _ (Classical.decPred _) h) (fun _ ↦ 0) := by rfl

/-- Acceptance of `ufgmStepIndex` whenever a valid trial index exists. -/
theorem ufgmStepIndex_spec {Q : Set E} {f d Ψ : E → ℝ} {ε : ℝ} {y : E} {L A : ℝ} {v : E}
    (h : ∃ i : ℕ, ufgmLineSearchCond Q f d Ψ ε y L A v i) :
    ufgmLineSearchCond Q f d Ψ ε y L A v (ufgmStepIndex Q f d Ψ ε y L A v) := by
  rw [ufgmStepIndex_def, dite_eq_left h]; exact @Nat.find_spec _ (Classical.decPred _) h

/-- Minimality of `ufgmStepIndex`: every strictly smaller index fails the line search. -/
theorem not_ufgmLineSearchCond_of_lt {Q : Set E} {f d Ψ : E → ℝ} {ε : ℝ} {y : E} {L A : ℝ}
    {v : E} {j : ℕ} (hj : j < ufgmStepIndex Q f d Ψ ε y L A v) :
    ¬ ufgmLineSearchCond Q f d Ψ ε y L A v j := by
  by_cases h : ∃ i : ℕ, ufgmLineSearchCond Q f d Ψ ε y L A v i
  · rw [ufgmStepIndex_def, dite_eq_left h] at hj; exact @Nat.find_min _ (Classical.decPred _) h j hj
  · exact fun hc ↦ h ⟨j, hc⟩

/-- Recursive state `(y_k, L_k, A_k, ℓ_k, c_k)` of `met-UFGM` defined by pure `ℕ` recursion. -/
def ufgmState (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) :
    ℕ → E × ℝ × ℝ × StrongDual ℝ E × ℝ
  | 0 => (x₀, L₀, 0, -fderiv ℝ d x₀, -d x₀ + fderiv ℝ d x₀ x₀)
  | k + 1 =>
      let s := ufgmState Q f d Ψ ε x₀ L₀ k
      let v := closedStrongConvexArgmin Q d Ψ s.2.2.2.1 s.2.2.1 1
      let i := ufgmStepIndex Q f d Ψ ε s.1 s.2.1 s.2.2.1 v
      let a := ufgmTrialA s.2.1 s.2.2.1 i
      let xNext := ufgmTrialX s.1 s.2.1 s.2.2.1 v i
      let yNext := ufgmTrialY Q f d Ψ s.1 s.2.1 s.2.2.1 v i
      (yNext, (2 : ℝ) ^ i * s.2.1, s.2.2.1 + a, s.2.2.2.1 + a • fderiv ℝ f xNext,
        s.2.2.2.2 + a * (f xNext - fderiv ℝ f xNext xNext))

/-- Iterate $y_k$ of `met-UFGM`. -/
def ufgmY (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) (k : ℕ) : E :=
  (ufgmState Q f d Ψ ε x₀ L₀ k).1

/-- Adaptive curvature estimate $L_k$ of `met-UFGM`. -/
def ufgmL (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) (k : ℕ) : ℝ :=
  (ufgmState Q f d Ψ ε x₀ L₀ k).2.1

/-- Cumulative weight $A_k$ of `met-UFGM`. -/
def ufgmA (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) (k : ℕ) : ℝ :=
  (ufgmState Q f d Ψ ε x₀ L₀ k).2.2.1

/-- Linear part $\ell_k$ of the estimate function $\phi_k$. -/
def ufgmLin (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) (k : ℕ) :
    StrongDual ℝ E :=
  (ufgmState Q f d Ψ ε x₀ L₀ k).2.2.2.1

/-- Constant offset $c_k$ of the estimate function $\phi_k$. -/
def ufgmConst (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) (k : ℕ) : ℝ :=
  (ufgmState Q f d Ψ ε x₀ L₀ k).2.2.2.2

/-- Estimate-sequence minimizer $v_k = \arg\min_{x \in Q} \phi_k(x)$. -/
def ufgmV (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) (k : ℕ) : E :=
  closedStrongConvexArgmin Q d Ψ (ufgmLin Q f d Ψ ε x₀ L₀ k) (ufgmA Q f d Ψ ε x₀ L₀ k) 1

/-- Selected line-search exponent $i_k$ at iteration `k`. -/
def ufgmIdx (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) (k : ℕ) : ℕ :=
  ufgmStepIndex Q f d Ψ ε (ufgmY Q f d Ψ ε x₀ L₀ k) (ufgmL Q f d Ψ ε x₀ L₀ k)
    (ufgmA Q f d Ψ ε x₀ L₀ k) (ufgmV Q f d Ψ ε x₀ L₀ k)

/-- Step weight $a_{k+1}$ selected at iteration `k`. -/
def ufgmStepWeight (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) (k : ℕ) : ℝ :=
  ufgmTrialA (ufgmL Q f d Ψ ε x₀ L₀ k) (ufgmA Q f d Ψ ε x₀ L₀ k) (ufgmIdx Q f d Ψ ε x₀ L₀ k)

/-- Updated cumulative weight $A_{k+1} = A_k + a_{k+1}$. -/
def ufgmANext (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) (k : ℕ) : ℝ :=
  ufgmA Q f d Ψ ε x₀ L₀ k + ufgmStepWeight Q f d Ψ ε x₀ L₀ k

/-- Step ratio $\tau_k = a_{k+1} / A_{k+1}$. -/
def ufgmTau (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) (k : ℕ) : ℝ :=
  ufgmTrialTau (ufgmL Q f d Ψ ε x₀ L₀ k) (ufgmA Q f d Ψ ε x₀ L₀ k) (ufgmIdx Q f d Ψ ε x₀ L₀ k)

/-- Extrapolated query point $x_{k+1}$ at iteration `k`. -/
def ufgmXNext (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) (k : ℕ) : E :=
  ufgmTrialX (ufgmY Q f d Ψ ε x₀ L₀ k) (ufgmL Q f d Ψ ε x₀ L₀ k)
    (ufgmA Q f d Ψ ε x₀ L₀ k) (ufgmV Q f d Ψ ε x₀ L₀ k) (ufgmIdx Q f d Ψ ε x₀ L₀ k)

/-- Auxiliary proximal point $\hat{x}_{k+1}$ at iteration `k`. -/
def ufgmXHat (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) (k : ℕ) : E :=
  ufgmTrialXHat Q f d Ψ (ufgmY Q f d Ψ ε x₀ L₀ k) (ufgmL Q f d Ψ ε x₀ L₀ k)
    (ufgmA Q f d Ψ ε x₀ L₀ k) (ufgmV Q f d Ψ ε x₀ L₀ k) (ufgmIdx Q f d Ψ ε x₀ L₀ k)

/-- Estimate function $\phi_k(x)$ of `met-UFGM`. -/
def ufgmPhi (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) (k : ℕ) (x : E) : ℝ :=
  bregmanDivergence d x x₀ +
    ∑ j ∈ Finset.range k, ufgmStepWeight Q f d Ψ ε x₀ L₀ j *
      (f (ufgmXNext Q f d Ψ ε x₀ L₀ j) +
        fderiv ℝ f (ufgmXNext Q f d Ψ ε x₀ L₀ j) (x - ufgmXNext Q f d Ψ ε x₀ L₀ j) + Ψ x)

/-- Optimal estimate value $\phi^*_k = \phi_k(v_k)$. -/
def ufgmPhiStar (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) (k : ℕ) : ℝ :=
  ufgmPhi Q f d Ψ ε x₀ L₀ k (ufgmV Q f d Ψ ε x₀ L₀ k)

theorem ufgmY_def (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) (k : ℕ) :
    ufgmY Q f d Ψ ε x₀ L₀ k = (ufgmState Q f d Ψ ε x₀ L₀ k).1 := by rfl

theorem ufgmL_def (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) (k : ℕ) :
    ufgmL Q f d Ψ ε x₀ L₀ k = (ufgmState Q f d Ψ ε x₀ L₀ k).2.1 := by rfl

theorem ufgmA_def (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) (k : ℕ) :
    ufgmA Q f d Ψ ε x₀ L₀ k = (ufgmState Q f d Ψ ε x₀ L₀ k).2.2.1 := by rfl

theorem ufgmLin_def (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) (k : ℕ) :
    ufgmLin Q f d Ψ ε x₀ L₀ k = (ufgmState Q f d Ψ ε x₀ L₀ k).2.2.2.1 := by rfl

theorem ufgmConst_def (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) (k : ℕ) :
    ufgmConst Q f d Ψ ε x₀ L₀ k = (ufgmState Q f d Ψ ε x₀ L₀ k).2.2.2.2 := by rfl

theorem ufgmV_def (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) (k : ℕ) :
    ufgmV Q f d Ψ ε x₀ L₀ k =
      closedStrongConvexArgmin Q d Ψ (ufgmLin Q f d Ψ ε x₀ L₀ k)
        (ufgmA Q f d Ψ ε x₀ L₀ k) 1 := by rfl

theorem ufgmIdx_def (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) (k : ℕ) :
    ufgmIdx Q f d Ψ ε x₀ L₀ k =
      ufgmStepIndex Q f d Ψ ε (ufgmY Q f d Ψ ε x₀ L₀ k) (ufgmL Q f d Ψ ε x₀ L₀ k)
        (ufgmA Q f d Ψ ε x₀ L₀ k) (ufgmV Q f d Ψ ε x₀ L₀ k) := by rfl

theorem ufgmStepWeight_def (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) (k : ℕ) :
    ufgmStepWeight Q f d Ψ ε x₀ L₀ k =
      ufgmTrialA (ufgmL Q f d Ψ ε x₀ L₀ k) (ufgmA Q f d Ψ ε x₀ L₀ k)
        (ufgmIdx Q f d Ψ ε x₀ L₀ k) := by rfl

theorem ufgmANext_def (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) (k : ℕ) :
    ufgmANext Q f d Ψ ε x₀ L₀ k =
      ufgmA Q f d Ψ ε x₀ L₀ k + ufgmStepWeight Q f d Ψ ε x₀ L₀ k := by rfl

theorem ufgmTau_def (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) (k : ℕ) :
    ufgmTau Q f d Ψ ε x₀ L₀ k =
      ufgmTrialTau (ufgmL Q f d Ψ ε x₀ L₀ k) (ufgmA Q f d Ψ ε x₀ L₀ k)
        (ufgmIdx Q f d Ψ ε x₀ L₀ k) := by rfl

theorem ufgmXNext_def (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) (k : ℕ) :
    ufgmXNext Q f d Ψ ε x₀ L₀ k =
      ufgmTrialX (ufgmY Q f d Ψ ε x₀ L₀ k) (ufgmL Q f d Ψ ε x₀ L₀ k)
        (ufgmA Q f d Ψ ε x₀ L₀ k) (ufgmV Q f d Ψ ε x₀ L₀ k)
        (ufgmIdx Q f d Ψ ε x₀ L₀ k) := by rfl

theorem ufgmXHat_def (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) (k : ℕ) :
    ufgmXHat Q f d Ψ ε x₀ L₀ k =
      ufgmTrialXHat Q f d Ψ (ufgmY Q f d Ψ ε x₀ L₀ k) (ufgmL Q f d Ψ ε x₀ L₀ k)
        (ufgmA Q f d Ψ ε x₀ L₀ k) (ufgmV Q f d Ψ ε x₀ L₀ k)
        (ufgmIdx Q f d Ψ ε x₀ L₀ k) := by rfl

theorem ufgmPhi_def (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) (k : ℕ) (x : E) :
    ufgmPhi Q f d Ψ ε x₀ L₀ k x = bregmanDivergence d x x₀ +
      ∑ j ∈ Finset.range k, ufgmStepWeight Q f d Ψ ε x₀ L₀ j *
        (f (ufgmXNext Q f d Ψ ε x₀ L₀ j) +
          fderiv ℝ f (ufgmXNext Q f d Ψ ε x₀ L₀ j) (x - ufgmXNext Q f d Ψ ε x₀ L₀ j) +
          Ψ x) := by rfl

theorem ufgmPhiStar_def (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) (k : ℕ) :
    ufgmPhiStar Q f d Ψ ε x₀ L₀ k =
      ufgmPhi Q f d Ψ ε x₀ L₀ k (ufgmV Q f d Ψ ε x₀ L₀ k) := by rfl

@[simp, grind =]
theorem ufgmY_zero (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) :
    ufgmY Q f d Ψ ε x₀ L₀ 0 = x₀ := by rfl

@[simp, grind =]
theorem ufgmL_zero (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) :
    ufgmL Q f d Ψ ε x₀ L₀ 0 = L₀ := by rfl

@[simp, grind =]
theorem ufgmA_zero (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) :
    ufgmA Q f d Ψ ε x₀ L₀ 0 = 0 := by rfl

@[simp, grind =]
theorem ufgmLin_zero (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) :
    ufgmLin Q f d Ψ ε x₀ L₀ 0 = -fderiv ℝ d x₀ := by rfl

@[simp, grind =]
theorem ufgmConst_zero (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) :
    ufgmConst Q f d Ψ ε x₀ L₀ 0 = -d x₀ + fderiv ℝ d x₀ x₀ := by rfl

theorem ufgmY_succ (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) (k : ℕ) :
    ufgmY Q f d Ψ ε x₀ L₀ (k + 1) =
      ufgmTau Q f d Ψ ε x₀ L₀ k • ufgmXHat Q f d Ψ ε x₀ L₀ k +
        (1 - ufgmTau Q f d Ψ ε x₀ L₀ k) • ufgmY Q f d Ψ ε x₀ L₀ k := by rfl

theorem ufgmL_succ (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) (k : ℕ) :
    ufgmL Q f d Ψ ε x₀ L₀ (k + 1) =
      (2 : ℝ) ^ ufgmIdx Q f d Ψ ε x₀ L₀ k * ufgmL Q f d Ψ ε x₀ L₀ k := by rfl

theorem ufgmA_succ (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) (k : ℕ) :
    ufgmA Q f d Ψ ε x₀ L₀ (k + 1) =
      ufgmA Q f d Ψ ε x₀ L₀ k + ufgmStepWeight Q f d Ψ ε x₀ L₀ k := by rfl

theorem ufgmANext_eq_ufgmA_succ (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) (k : ℕ) :
    ufgmANext Q f d Ψ ε x₀ L₀ k = ufgmA Q f d Ψ ε x₀ L₀ (k + 1) := by rfl

theorem ufgmLin_succ (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) (k : ℕ) :
    ufgmLin Q f d Ψ ε x₀ L₀ (k + 1) = ufgmLin Q f d Ψ ε x₀ L₀ k +
      ufgmStepWeight Q f d Ψ ε x₀ L₀ k • fderiv ℝ f (ufgmXNext Q f d Ψ ε x₀ L₀ k) := by rfl

theorem ufgmConst_succ (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) (k : ℕ) :
    ufgmConst Q f d Ψ ε x₀ L₀ (k + 1) = ufgmConst Q f d Ψ ε x₀ L₀ k +
      ufgmStepWeight Q f d Ψ ε x₀ L₀ k * (f (ufgmXNext Q f d Ψ ε x₀ L₀ k) -
        fderiv ℝ f (ufgmXNext Q f d Ψ ε x₀ L₀ k) (ufgmXNext Q f d Ψ ε x₀ L₀ k)) := by rfl

theorem ufgmPhi_succ (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) (k : ℕ) (x : E) :
    ufgmPhi Q f d Ψ ε x₀ L₀ (k + 1) x = ufgmPhi Q f d Ψ ε x₀ L₀ k x +
      ufgmStepWeight Q f d Ψ ε x₀ L₀ k * (f (ufgmXNext Q f d Ψ ε x₀ L₀ k) +
        fderiv ℝ f (ufgmXNext Q f d Ψ ε x₀ L₀ k) (x - ufgmXNext Q f d Ψ ε x₀ L₀ k) + Ψ x) := by
  rw [ufgmPhi_def, ufgmPhi_def, Finset.sum_range_succ]; ring

theorem ufgmStepWeight_eq_stepCoeff (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ)
    (k : ℕ) :
    ufgmStepWeight Q f d Ψ ε x₀ L₀ k =
      ufgmStepCoeff (ufgmL Q f d Ψ ε x₀ L₀ (k + 1)) (ufgmA Q f d Ψ ε x₀ L₀ k) := by rfl

theorem ufgmTau_eq_stepRatio (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) (k : ℕ) :
    ufgmTau Q f d Ψ ε x₀ L₀ k =
      ufgmStepRatio (ufgmL Q f d Ψ ε x₀ L₀ (k + 1)) (ufgmA Q f d Ψ ε x₀ L₀ k) := by rfl

theorem ufgmTau_eq_div (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ) (k : ℕ) :
    ufgmTau Q f d Ψ ε x₀ L₀ k =
      ufgmStepWeight Q f d Ψ ε x₀ L₀ k / ufgmA Q f d Ψ ε x₀ L₀ (k + 1) := by rfl

/-- Linear representation of $\phi_k(x) = \ell_k(x) + d(x) + A_k \Psi(x) + c_k$. -/
theorem ufgmPhi_eq_linear (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ)
    (k : ℕ) (x : E) :
    ufgmPhi Q f d Ψ ε x₀ L₀ k x = ufgmLin Q f d Ψ ε x₀ L₀ k x + d x +
      ufgmA Q f d Ψ ε x₀ L₀ k * Ψ x + ufgmConst Q f d Ψ ε x₀ L₀ k := by
  induction k with
  | zero =>
    rw [ufgmPhi_def, Finset.range_zero, Finset.sum_empty, add_zero, bregmanDivergence_def,
      ufgmLin_zero, ufgmA_zero, ufgmConst_zero]
    simp only [neg_apply, map_sub, zero_mul, add_zero]; ring
  | succ k ih =>
    rw [ufgmPhi_succ, ih, ufgmLin_succ, ufgmA_succ, ufgmConst_succ]
    simp only [add_apply, smul_apply, smul_eq_mul, map_sub]; ring

/-- Sum of step weights equals `ufgmA`: $\sum_{j < k} a_{j+1} = A_k$. -/
theorem sum_ufgmStepWeight_eq_ufgmA (Q : Set E) (f d Ψ : E → ℝ) (ε : ℝ) (x₀ : E) (L₀ : ℝ)
    (k : ℕ) :
    ∑ j ∈ Finset.range k, ufgmStepWeight Q f d Ψ ε x₀ L₀ j = ufgmA Q f d Ψ ε x₀ L₀ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih, ufgmA_succ]

/-- Positivity of `ufgmL ... k` when `0 < L₀`. -/
theorem ufgmL_pos {Q : Set E} {f d Ψ : E → ℝ} {ε : ℝ} {x₀ : E} {L₀ : ℝ}
    (hL₀ : 0 < L₀) (k : ℕ) : 0 < ufgmL Q f d Ψ ε x₀ L₀ k := by
  induction k with
  | zero => simpa using hL₀
  | succ k ih => rw [ufgmL_succ]; exact mul_pos (pow_pos zero_lt_two _) ih

/-- One-step monotonicity `ufgmL ... k ≤ ufgmL ... (k + 1)` when `0 < L₀`. -/
theorem ufgmL_le_succ {Q : Set E} {f d Ψ : E → ℝ} {ε : ℝ} {x₀ : E} {L₀ : ℝ}
    (hL₀ : 0 < L₀) (k : ℕ) :
    ufgmL Q f d Ψ ε x₀ L₀ k ≤ ufgmL Q f d Ψ ε x₀ L₀ (k + 1) := by
  rw [ufgmL_succ]
  exact le_mul_of_one_le_left (ufgmL_pos hL₀ k).le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))

/-- Monotonicity of `ufgmL` in the iteration index when `0 < L₀`. -/
theorem ufgmL_mono {Q : Set E} {f d Ψ : E → ℝ} {ε : ℝ} {x₀ : E} {L₀ : ℝ}
    (hL₀ : 0 < L₀) : Monotone (ufgmL Q f d Ψ ε x₀ L₀) :=
  monotone_nat_of_le_succ (ufgmL_le_succ hL₀)

/-- Nonnegativity of `ufgmA` when `0 < L₀`. -/
theorem ufgmA_nonneg {Q : Set E} {f d Ψ : E → ℝ} {ε : ℝ} {x₀ : E} {L₀ : ℝ}
    (hL₀ : 0 < L₀) (k : ℕ) : 0 ≤ ufgmA Q f d Ψ ε x₀ L₀ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ufgmA_succ, ufgmStepWeight_eq_stepCoeff]
    exact add_nonneg ih (ufgmStepCoeff_pos (ufgmL_pos hL₀ (k + 1)) ih).le

/-- Positivity of `ufgmStepWeight` when `0 < L₀`. -/
theorem ufgmStepWeight_pos {Q : Set E} {f d Ψ : E → ℝ} {ε : ℝ} {x₀ : E} {L₀ : ℝ}
    (hL₀ : 0 < L₀) (k : ℕ) : 0 < ufgmStepWeight Q f d Ψ ε x₀ L₀ k := by
  rw [ufgmStepWeight_eq_stepCoeff]
  exact ufgmStepCoeff_pos (ufgmL_pos hL₀ (k + 1)) (ufgmA_nonneg hL₀ k)

/-- Monotonicity `ufgmA ... k ≤ ufgmA ... (k + 1)` when `0 < L₀`. -/
theorem ufgmA_le_succ {Q : Set E} {f d Ψ : E → ℝ} {ε : ℝ} {x₀ : E} {L₀ : ℝ}
    (hL₀ : 0 < L₀) (k : ℕ) : ufgmA Q f d Ψ ε x₀ L₀ k ≤ ufgmA Q f d Ψ ε x₀ L₀ (k + 1) := by
  rw [ufgmA_succ]; linarith [ufgmStepWeight_pos (Q := Q) (f := f) (d := d) (Ψ := Ψ) (ε := ε)
    (x₀ := x₀) hL₀ k]

/-- Strict positivity of `ufgmA ... (k + 1)` when `0 < L₀`. -/
theorem ufgmA_pos_succ {Q : Set E} {f d Ψ : E → ℝ} {ε : ℝ} {x₀ : E} {L₀ : ℝ}
    (hL₀ : 0 < L₀) (k : ℕ) : 0 < ufgmA Q f d Ψ ε x₀ L₀ (k + 1) := by
  rw [ufgmA_succ]
  exact add_pos_of_nonneg_of_pos (ufgmA_nonneg hL₀ k) (ufgmStepWeight_pos hL₀ k)

/-- Strict positivity of `ufgmTau ... k` when `0 < L₀`. -/
theorem ufgmTau_pos {Q : Set E} {f d Ψ : E → ℝ} {ε : ℝ} {x₀ : E} {L₀ : ℝ}
    (hL₀ : 0 < L₀) (k : ℕ) : 0 < ufgmTau Q f d Ψ ε x₀ L₀ k := by
  rw [ufgmTau_eq_stepRatio]
  exact ufgmStepRatio_pos (ufgmL_pos hL₀ (k + 1)) (ufgmA_nonneg hL₀ k)

/-- Upper bound `ufgmTau ... k ≤ 1` when `0 < L₀`. -/
theorem ufgmTau_le_one {Q : Set E} {f d Ψ : E → ℝ} {ε : ℝ} {x₀ : E} {L₀ : ℝ}
    (hL₀ : 0 < L₀) (k : ℕ) : ufgmTau Q f d Ψ ε x₀ L₀ k ≤ 1 := by
  rw [ufgmTau_eq_stepRatio]
  exact ufgmStepRatio_le_one (ufgmL_pos hL₀ (k + 1)) (ufgmA_nonneg hL₀ k)

/-- Initial step ratio `ufgmTau ... 0 = 1` when `0 < L₀`. -/
@[simp]
theorem ufgmTau_zero {Q : Set E} {f d Ψ : E → ℝ} {ε : ℝ} {x₀ : E} {L₀ : ℝ}
    (hL₀ : 0 < L₀) : ufgmTau Q f d Ψ ε x₀ L₀ 0 = 1 := by
  rw [ufgmTau_eq_stepRatio, ufgmA_zero, ufgmStepRatio_zero (ufgmL_pos hL₀ 1)]

/-- Identity `ufgmL ... (k + 1) * ufgmA ... (k + 1) * ufgmTau ... k ^ 2 = 1`. -/
theorem ufgmL_mul_ufgmA_mul_ufgmTau_sq {Q : Set E} {f d Ψ : E → ℝ} {ε : ℝ} {x₀ : E}
    {L₀ : ℝ} (hL₀ : 0 < L₀) (k : ℕ) :
    ufgmL Q f d Ψ ε x₀ L₀ (k + 1) * ufgmA Q f d Ψ ε x₀ L₀ (k + 1) *
      ufgmTau Q f d Ψ ε x₀ L₀ k ^ 2 = 1 := by
  rw [ufgmTau_eq_stepRatio, ufgmA_succ, ufgmStepWeight_eq_stepCoeff]
  exact mul_ufgmStepRatio_sq (ufgmL_pos hL₀ (k + 1)) (ufgmA_nonneg hL₀ k)

/-- Identity `ufgmA ... (k + 1) * ufgmTau ... k ^ 2 = 1 / ufgmL ... (k + 1)`. -/
theorem ufgmA_mul_ufgmTau_sq {Q : Set E} {f d Ψ : E → ℝ} {ε : ℝ} {x₀ : E} {L₀ : ℝ}
    (hL₀ : 0 < L₀) (k : ℕ) :
    ufgmA Q f d Ψ ε x₀ L₀ (k + 1) * ufgmTau Q f d Ψ ε x₀ L₀ k ^ 2 =
      1 / ufgmL Q f d Ψ ε x₀ L₀ (k + 1) := by
  have hL : ufgmL Q f d Ψ ε x₀ L₀ (k + 1) ≠ 0 := (ufgmL_pos hL₀ (k + 1)).ne'
  rw [eq_div_iff hL]
  linarith [ufgmL_mul_ufgmA_mul_ufgmTau_sq (Q := Q) (f := f) (d := d) (Ψ := Ψ) (ε := ε)
    (x₀ := x₀) hL₀ k]

/-- Antitonicity `τ_{k+1} ≤ τ_k` (`eq-RTau` first inequality). -/
theorem ufgmTau_antitone_step {Q : Set E} {f d Ψ : E → ℝ} {ε : ℝ} {x₀ : E} {L₀ : ℝ}
    (hL₀ : 0 < L₀) (k : ℕ) : ufgmTau Q f d Ψ ε x₀ L₀ (k + 1) ≤ ufgmTau Q f d Ψ ε x₀ L₀ k := by
  rw [ufgmTau_eq_stepRatio, ufgmTau_eq_stepRatio]
  exact ufgmStepRatio_antitone (ufgmL_pos hL₀ (k + 1)) (ufgmL_le_succ hL₀ (k + 1))
    (ufgmA_nonneg hL₀ k) (ufgmA_le_succ hL₀ k)

/-- Telescoping square-root growth `√A_{i+1} - √A_i ≥ 1 / (2 √L_{i+1})`. -/
theorem sqrt_ufgmA_succ_sub_ge {Q : Set E} {f d Ψ : E → ℝ} {ε : ℝ} {x₀ : E} {L₀ : ℝ}
    (hL₀ : 0 < L₀) (i : ℕ) :
    1 / (2 * Real.sqrt (ufgmL Q f d Ψ ε x₀ L₀ (i + 1))) ≤
      Real.sqrt (ufgmA Q f d Ψ ε x₀ L₀ (i + 1)) - Real.sqrt (ufgmA Q f d Ψ ε x₀ L₀ i) := by
  set A₀ := ufgmA Q f d Ψ ε x₀ L₀ i; set A₁ := ufgmA Q f d Ψ ε x₀ L₀ (i + 1)
  set a := ufgmStepWeight Q f d Ψ ε x₀ L₀ i; set L := ufgmL Q f d Ψ ε x₀ L₀ (i + 1)
  have hA₀ := ufgmA_nonneg (Q := Q) (f := f) (d := d) (Ψ := Ψ) (ε := ε) (x₀ := x₀) hL₀ i
  have hA₁ := ufgmA_pos_succ (Q := Q) (f := f) (d := d) (Ψ := Ψ) (ε := ε) (x₀ := x₀) hL₀ i
  have ha := ufgmStepWeight_pos (Q := Q) (f := f) (d := d) (Ψ := Ψ) (ε := ε) (x₀ := x₀) hL₀ i
  have hL_pos := ufgmL_pos (Q := Q) (f := f) (d := d) (Ψ := Ψ) (ε := ε) (x₀ := x₀) hL₀ (i + 1)
  have hA₁_eq : A₁ = A₀ + a := ufgmA_succ Q f d Ψ ε x₀ L₀ i
  have hsq_diff : (Real.sqrt A₁ - Real.sqrt A₀) * (Real.sqrt A₁ + Real.sqrt A₀) = a := by
    calc (Real.sqrt A₁ - Real.sqrt A₀) * (Real.sqrt A₁ + Real.sqrt A₀)
        = Real.sqrt A₁ ^ 2 - Real.sqrt A₀ ^ 2 := by ring
      _ = A₁ - A₀ := by rw [Real.sq_sqrt hA₁.le, Real.sq_sqrt hA₀]
      _ = a := by linarith
  have hsum_pos : 0 < Real.sqrt A₁ + Real.sqrt A₀ := by positivity
  have hsum_le : Real.sqrt A₁ + Real.sqrt A₀ ≤ 2 * Real.sqrt A₁ := by
    linarith [Real.sqrt_le_sqrt
      (ufgmA_le_succ (Q := Q) (f := f) (d := d) (Ψ := Ψ) (ε := ε) (x₀ := x₀) hL₀ i)]
  have hdiv_ge : a / (2 * Real.sqrt A₁) ≤ Real.sqrt A₁ - Real.sqrt A₀ := by
    rw [eq_div_of_mul_eq hsum_pos.ne' hsq_diff]
    exact div_le_div_of_nonneg_left ha.le hsum_pos hsum_le
  have hL_eq : a ^ 2 = A₁ / L := by
    have ha_sq : a ^ 2 = (A₀ + a) / L := by
      dsimp only [a, A₀, L]
      rw [ufgmStepWeight_eq_stepCoeff]
      exact ufgmStepCoeff_sq_eq hL_pos hA₀
    rw [ha_sq, hA₁_eq]
  have hratio_eq : a / Real.sqrt A₁ = 1 / Real.sqrt L := by
    refine (sq_eq_sq₀ (div_nonneg ha.le (Real.sqrt_nonneg A₁))
      (div_nonneg zero_le_one (Real.sqrt_nonneg L))).mp ?_
    rw [div_pow, div_pow, one_pow, Real.sq_sqrt hA₁.le, Real.sq_sqrt hL_pos.le, hL_eq]
    dsimp only [A₁, L]; field_simp [hA₁.ne', hL_pos.ne']
  have hhalf_eq : 1 / (2 * Real.sqrt L) = a / (2 * Real.sqrt A₁) := by
    calc 1 / (2 * Real.sqrt L) = (1 / Real.sqrt L) / 2 := by ring
      _ = (a / Real.sqrt A₁) / 2 := by rw [hratio_eq]
      _ = a / (2 * Real.sqrt A₁) := by ring
  rw [hhalf_eq]; exact hdiv_ge

/-- Step-ratio decay `ufgmTau ... k ≤ 2 / (k + 1 : ℝ)` (`eq-RTau` second inequality). -/
theorem ufgmTau_le_div {Q : Set E} {f d Ψ : E → ℝ} {ε : ℝ} {x₀ : E} {L₀ : ℝ}
    (hL₀ : 0 < L₀) (k : ℕ) : ufgmTau Q f d Ψ ε x₀ L₀ k ≤ 2 / (k + 1 : ℝ) := by
  have htele :
      ∑ i ∈ Finset.range (k + 1),
          (Real.sqrt (ufgmA Q f d Ψ ε x₀ L₀ (i + 1)) -
            Real.sqrt (ufgmA Q f d Ψ ε x₀ L₀ i)) =
        Real.sqrt (ufgmA Q f d Ψ ε x₀ L₀ (k + 1)) := by
    rw [Finset.sum_range_sub (fun i ↦ Real.sqrt (ufgmA Q f d Ψ ε x₀ L₀ i)) (k + 1),
      ufgmA_zero, Real.sqrt_zero, sub_zero]
  have hsum : ∑ i ∈ Finset.range (k + 1),
      (1 / (2 * Real.sqrt (ufgmL Q f d Ψ ε x₀ L₀ (i + 1)))) ≤
      Real.sqrt (ufgmA Q f d Ψ ε x₀ L₀ (k + 1)) := by
    rw [← htele]; exact Finset.sum_le_sum fun i _ ↦ sqrt_ufgmA_succ_sub_ge hL₀ i
  have hconst : (k + 1 : ℝ) / (2 * Real.sqrt (ufgmL Q f d Ψ ε x₀ L₀ (k + 1))) =
      ∑ _i ∈ Finset.range (k + 1), (1 / (2 * Real.sqrt (ufgmL Q f d Ψ ε x₀ L₀ (k + 1)))) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have hlower : (k + 1 : ℝ) / (2 * Real.sqrt (ufgmL Q f d Ψ ε x₀ L₀ (k + 1))) ≤
      Real.sqrt (ufgmA Q f d Ψ ε x₀ L₀ (k + 1)) := by
    refine le_trans ?_ hsum
    rw [hconst]
    refine Finset.sum_le_sum fun i hi ↦ one_div_le_one_div_of_le
      (mul_pos zero_lt_two (Real.sqrt_pos.mpr (ufgmL_pos hL₀ (i + 1))))
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
        (ufgmL_mono hL₀ (Finset.mem_range.mp hi))) zero_le_two)
  have hsL_pos : 0 < Real.sqrt (ufgmL Q f d Ψ ε x₀ L₀ (k + 1)) :=
    Real.sqrt_pos.mpr (ufgmL_pos hL₀ (k + 1))
  have hsqrt_ge : (k + 1 : ℝ) / 2 ≤ Real.sqrt (ufgmL Q f d Ψ ε x₀ L₀ (k + 1)) *
      Real.sqrt (ufgmA Q f d Ψ ε x₀ L₀ (k + 1)) := by
    have hmul := mul_le_mul_of_nonneg_left hlower hsL_pos.le
    have heq : Real.sqrt (ufgmL Q f d Ψ ε x₀ L₀ (k + 1)) *
        ((k + 1 : ℝ) / (2 * Real.sqrt (ufgmL Q f d Ψ ε x₀ L₀ (k + 1)))) = (k + 1 : ℝ) / 2 := by
      field_simp [hsL_pos.ne']
    linarith
  have hτ := ufgmTau_pos (Q := Q) (f := f) (d := d) (Ψ := Ψ) (ε := ε) (x₀ := x₀) hL₀ k
  have hL := ufgmL_pos (Q := Q) (f := f) (d := d) (Ψ := Ψ) (ε := ε) (x₀ := x₀) hL₀ (k + 1)
  have hA := ufgmA_pos_succ (Q := Q) (f := f) (d := d) (Ψ := Ψ) (ε := ε) (x₀ := x₀) hL₀ k
  have hprod_eq : Real.sqrt (ufgmL Q f d Ψ ε x₀ L₀ (k + 1)) *
      Real.sqrt (ufgmA Q f d Ψ ε x₀ L₀ (k + 1)) = (ufgmTau Q f d Ψ ε x₀ L₀ k)⁻¹ := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow, Real.sq_sqrt hL.le, Real.sq_sqrt hA.le, inv_pow]
    have hmul := ufgmL_mul_ufgmA_mul_ufgmTau_sq (Q := Q) (f := f) (d := d) (Ψ := Ψ) (ε := ε)
      (x₀ := x₀) hL₀ k
    field_simp [hτ.ne']; linarith
  rw [hprod_eq] at hsqrt_ge
  calc ufgmTau Q f d Ψ ε x₀ L₀ k = ((ufgmTau Q f d Ψ ε x₀ L₀ k)⁻¹)⁻¹ := (inv_inv _).symm
    _ ≤ ((k + 1 : ℝ) / 2)⁻¹ := inv_anti₀ (by positivity) hsqrt_ge
    _ = 2 / (k + 1 : ℝ) := by rw [inv_div]

end UFGMMethod

section EstimateSequence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- At `k = 0`, `ufgmV ... 0 = x₀`. -/
theorem ufgmV_zero {Q : Set E} {f d Ψ : E → ℝ} {ε : ℝ} {x₀ : E} {L₀ : ℝ}
    (hd_sc : StrongConvexOn Q 1 d) (hd_diff : ∀ z ∈ Q, DifferentiableAt ℝ d z)
    (hΨ_conv : ConvexOn ℝ Q Ψ) (hx₀ : x₀ ∈ Q) : ufgmV Q f d Ψ ε x₀ L₀ 0 = x₀ := by
  rw [ufgmV_def, ufgmLin_zero, ufgmA_zero]
  refine closedStrongConvexArgmin_eq_of_isMinOn hd_sc zero_lt_one hΨ_conv le_rfl zero_lt_one
    hx₀ fun y hy ↦ ?_
  change (-fderiv ℝ d x₀) x₀ + 1 * d x₀ + 0 * Ψ x₀ ≤ (-fderiv ℝ d x₀) y + 1 * d y + 0 * Ψ y
  have hnn : 0 ≤ bregmanDivergence d y x₀ :=
    le_trans (by positivity) (bregmanDivergence_ge_half_mul_norm_sq hd_sc hy hx₀ (hd_diff x₀ hx₀))
  rw [bregmanDivergence_def] at hnn
  simp only [neg_apply, one_mul, zero_mul, add_zero, map_sub] at hnn ⊢; linarith

/-- At `k = 0`, `ufgmPhiStar ... 0 = 0`. -/
@[simp]
theorem ufgmPhiStar_zero {Q : Set E} {f d Ψ : E → ℝ} {ε : ℝ} {x₀ : E} {L₀ : ℝ}
    (hd_sc : StrongConvexOn Q 1 d) (hd_diff : ∀ z ∈ Q, DifferentiableAt ℝ d z)
    (hΨ_conv : ConvexOn ℝ Q Ψ) (hx₀ : x₀ ∈ Q) : ufgmPhiStar Q f d Ψ ε x₀ L₀ 0 = 0 := by
  rw [ufgmPhiStar_def, ufgmV_zero hd_sc hd_diff hΨ_conv hx₀, ufgmPhi_def, Finset.range_zero,
    Finset.sum_empty, add_zero, bregmanDivergence_self]

section FiniteDim

variable [FiniteDimensional ℝ E]

/-- Upper estimate $\phi_k(y) \le \beta(x_0, y) + A_k (f(y) + \Psi(y))$
(`SelfGMArXiv.tex:1487`). -/
theorem ufgmPhi_le_bregman_add {Q : Set E} {f d Ψ : E → ℝ} {ε : ℝ} {x₀ : E} {L₀ : ℝ}
    (hdom : HasGlobalCurvatureDom f univ) (hconv : ConvexOn ℝ univ f) (hL₀ : 0 < L₀)
    (k : ℕ) (y : E) :
    ufgmPhi Q f d Ψ ε x₀ L₀ k y ≤
      bregmanDivergence d y x₀ + ufgmA Q f d Ψ ε x₀ L₀ k * (f y + Ψ y) := by
  have hf_diff := differentiable_of_convexOn_of_hasGlobalCurvatureDom hconv hdom
  rw [ufgmPhi_def, ← sum_ufgmStepWeight_eq_ufgmA Q f d Ψ ε x₀ L₀ k, Finset.sum_mul]
  refine add_le_add_right (Finset.sum_le_sum fun j _ ↦ ?_) _
  have ha := (ufgmStepWeight_pos (Q := Q) (f := f) (d := d) (Ψ := Ψ) (ε := ε) (x₀ := x₀) hL₀ j).le
  have htan := StrongConvexOn.add_add_le_of_hasFDerivWithinAt (strongConvexOn_zero.mpr hconv)
    (mem_univ (ufgmXNext Q f d Ψ ε x₀ L₀ j)) (mem_univ y)
    (hf_diff _).hasFDerivAt.hasFDerivWithinAt
  simp only [zero_div, zero_mul, add_zero] at htan
  exact mul_le_mul_of_nonneg_left (by linarith) ha

/-- Feasibility `ufgmV ... k ∈ Q` of the estimate-sequence minimizer. -/
theorem ufgmV_mem {Q : Set E} {f d Ψ : E → ℝ} {ε : ℝ} {x₀ : E} {L₀ : ℝ}
    (hQ_closed : IsClosed Q) (hd_sc : StrongConvexOn Q 1 d)
    (hd_diff : ∀ z ∈ Q, DifferentiableAt ℝ d z) (hΨ_conv : ConvexOn ℝ Q Ψ)
    (hΨ_lsc : LowerSemicontinuousOn Ψ Q) (hL₀ : 0 < L₀) (hx₀ : x₀ ∈ Q) (k : ℕ) :
    ufgmV Q f d Ψ ε x₀ L₀ k ∈ Q :=
  closedStrongConvexArgmin_mem hQ_closed ⟨x₀, hx₀⟩ hd_sc zero_lt_one hd_diff hΨ_conv
    hΨ_lsc (ufgmLin Q f d Ψ ε x₀ L₀ k) (ufgmA_nonneg hL₀ k) zero_lt_one

/-- Optimality `IsMinOn (ufgmPhi ... k) Q (ufgmV ... k)` of the estimate-sequence minimizer. -/
theorem isMinOn_ufgmV {Q : Set E} {f d Ψ : E → ℝ} {ε : ℝ} {x₀ : E} {L₀ : ℝ}
    (hQ_closed : IsClosed Q) (hd_sc : StrongConvexOn Q 1 d)
    (hd_diff : ∀ z ∈ Q, DifferentiableAt ℝ d z) (hΨ_conv : ConvexOn ℝ Q Ψ)
    (hΨ_lsc : LowerSemicontinuousOn Ψ Q) (hL₀ : 0 < L₀) (hx₀ : x₀ ∈ Q) (k : ℕ) :
    IsMinOn (ufgmPhi Q f d Ψ ε x₀ L₀ k) Q (ufgmV Q f d Ψ ε x₀ L₀ k) := by
  have hmin := isMinOn_closedStrongConvexArgmin hQ_closed ⟨x₀, hx₀⟩ hd_sc zero_lt_one hd_diff
    hΨ_conv hΨ_lsc (ufgmLin Q f d Ψ ε x₀ L₀ k)
    (ufgmA_nonneg (Q := Q) (f := f) (d := d) (Ψ := Ψ) (ε := ε) (x₀ := x₀) hL₀ k) zero_lt_one
  rw [← ufgmV_def] at hmin
  intro y hy
  change ufgmPhi Q f d Ψ ε x₀ L₀ k (ufgmV Q f d Ψ ε x₀ L₀ k) ≤ ufgmPhi Q f d Ψ ε x₀ L₀ k y
  rw [ufgmPhi_eq_linear, ufgmPhi_eq_linear]
  linarith [show ufgmLin Q f d Ψ ε x₀ L₀ k (ufgmV Q f d Ψ ε x₀ L₀ k) +
      1 * d (ufgmV Q f d Ψ ε x₀ L₀ k) + ufgmA Q f d Ψ ε x₀ L₀ k * Ψ (ufgmV Q f d Ψ ε x₀ L₀ k) ≤
      ufgmLin Q f d Ψ ε x₀ L₀ k y + 1 * d y + ufgmA Q f d Ψ ε x₀ L₀ k * Ψ y from hmin hy]

/-- Bregman lower bound $\phi^*_k + \beta(v_k, y) \le \phi_k(y)$ (`SelfGMArXiv.tex:1367`). -/
theorem ufgmPhi_ge_bregman {Q : Set E} {f d Ψ : E → ℝ} {ε : ℝ} {x₀ : E} {L₀ : ℝ}
    (hQ_closed : IsClosed Q) (hd_sc : StrongConvexOn Q 1 d)
    (hd_diff : ∀ z ∈ Q, DifferentiableAt ℝ d z) (hΨ_conv : ConvexOn ℝ Q Ψ)
    (hΨ_lsc : LowerSemicontinuousOn Ψ Q) (hL₀ : 0 < L₀) (hx₀ : x₀ ∈ Q) (k : ℕ) :
    ∀ y ∈ Q, ufgmPhiStar Q f d Ψ ε x₀ L₀ k + bregmanDivergence d y (ufgmV Q f d Ψ ε x₀ L₀ k) ≤
      ufgmPhi Q f d Ψ ε x₀ L₀ k y := by
  intro y hy
  have hmin := isMinOn_closedStrongConvexArgmin hQ_closed ⟨x₀, hx₀⟩ hd_sc zero_lt_one hd_diff
    hΨ_conv hΨ_lsc (ufgmLin Q f d Ψ ε x₀ L₀ k)
    (ufgmA_nonneg (Q := Q) (f := f) (d := d) (Ψ := Ψ) (ε := ε) (x₀ := x₀) hL₀ k) zero_lt_one
  rw [← ufgmV_def] at hmin
  have hmin' : IsMinOn (fun z ↦ ufgmLin Q f d Ψ ε x₀ L₀ k z + d z +
      ufgmA Q f d Ψ ε x₀ L₀ k * Ψ z) Q (ufgmV Q f d Ψ ε x₀ L₀ k) := fun z hz ↦ by
    simpa only [one_mul] using hmin hz
  have hv := ufgmV_mem (f := f) (ε := ε) (L₀ := L₀) hQ_closed hd_sc hd_diff hΨ_conv hΨ_lsc hL₀
    hx₀ k
  have hbound := add_bregmanDivergence_le_of_isMinOn_add
    (ufgmA_nonneg (Q := Q) (f := f) (d := d) (Ψ := Ψ) (ε := ε) (x₀ := x₀) hL₀ k) hΨ_conv
    (hd_diff _ hv) hv hmin' y hy
  rw [ufgmPhiStar_def, ufgmPhi_eq_linear, ufgmPhi_eq_linear]; linarith

/-- Feasibility of `ufgmXHat ... k ∈ Q`. -/
theorem ufgmXHat_mem {Q : Set E} {f d Ψ : E → ℝ} {ε : ℝ} {x₀ : E} {L₀ : ℝ}
    (hQ_closed : IsClosed Q) (hd_sc : StrongConvexOn Q 1 d)
    (hd_diff : ∀ z ∈ Q, DifferentiableAt ℝ d z) (hΨ_conv : ConvexOn ℝ Q Ψ)
    (hΨ_lsc : LowerSemicontinuousOn Ψ Q) (hL₀ : 0 < L₀) (hx₀ : x₀ ∈ Q) (k : ℕ) :
    ufgmXHat Q f d Ψ ε x₀ L₀ k ∈ Q :=
  closedStrongConvexArgmin_mem hQ_closed ⟨x₀, hx₀⟩ hd_sc zero_lt_one hd_diff hΨ_conv hΨ_lsc _
    (ufgmStepWeight_pos (Q := Q) (f := f) (d := d) (Ψ := Ψ) (ε := ε) (x₀ := x₀) hL₀ k).le
    zero_lt_one

/-- Feasibility `ufgmY ... k ∈ Q` for all `k : ℕ`. -/
theorem ufgmY_mem {Q : Set E} {f d Ψ : E → ℝ} {ε : ℝ} {x₀ : E} {L₀ : ℝ}
    (hQ_closed : IsClosed Q) (hd_sc : StrongConvexOn Q 1 d)
    (hd_diff : ∀ z ∈ Q, DifferentiableAt ℝ d z) (hΨ_conv : ConvexOn ℝ Q Ψ)
    (hΨ_lsc : LowerSemicontinuousOn Ψ Q) (hL₀ : 0 < L₀) (hx₀ : x₀ ∈ Q) (k : ℕ) :
    ufgmY Q f d Ψ ε x₀ L₀ k ∈ Q := by
  induction k with
  | zero => simpa using hx₀
  | succ k ih =>
    rw [ufgmY_succ]
    have hτ₀ := (ufgmTau_pos (Q := Q) (f := f) (d := d) (Ψ := Ψ) (ε := ε) (x₀ := x₀) hL₀ k).le
    have hτ₁ := ufgmTau_le_one (Q := Q) (f := f) (d := d) (Ψ := Ψ) (ε := ε) (x₀ := x₀) hL₀ k
    exact hd_sc.1 (ufgmXHat_mem hQ_closed hd_sc hd_diff hΨ_conv hΨ_lsc hL₀ hx₀ k) ih hτ₀
      (sub_nonneg.mpr hτ₁) (add_sub_cancel _ _)

end FiniteDim

end EstimateSequence

section MainTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Finite line-search termination**: at any trial state `(y, L, A, v)` with `L > 0` and
`A ≥ 0`, there exists `i : ℕ` satisfying `ufgmLineSearchCond`. -/
theorem ufgmLineSearch_exists {Q : Set E} {f d Ψ : E → ℝ} {ε L A : ℝ}
    (hdom : HasGlobalCurvatureDom f univ) (hconv : ConvexOn ℝ univ f)
    (hne : ∃ t₀ : ℝ, 0 < globalCurvatureBound f univ t₀) (hε : 0 < ε) (hL : 0 < L)
    (hA : 0 ≤ A) (y v : E) : ∃ i : ℕ, ufgmLineSearchCond Q f d Ψ ε y L A v i := by
  set τ₀ : ℝ := ufgmTrialTau L A 0
  have hτ₀_pos : 0 < τ₀ := by
    dsimp only [τ₀]; rw [ufgmTrialTau_def]; exact ufgmStepRatio_pos (by simpa using hL) hA
  set t₀ : ℝ := ε * τ₀; have ht₀_pos : 0 < t₀ := mul_pos hε hτ₀_pos
  set s₀ : ℝ := complexityGauge f (t₀ / 2)
  have hs₀_pos : 0 < s₀ := complexityGauge_pos hdom hconv hne (half_pos ht₀_pos)
  set C : ℝ := t₀ ^ 2 / s₀ ^ 2
  have hC_pos : 0 < C := div_pos (sq_pos_of_pos ht₀_pos) (sq_pos_of_pos hs₀_pos)
  obtain ⟨i, hi⟩ :=
    ((ufgmStepCoeff_tendsto_zero hL hA).eventually (Iic_mem_nhds (div_pos hε hC_pos))).exists
  refine ⟨i, ?_⟩
  set M : ℝ := (2 : ℝ) ^ i * L; have hM_pos : 0 < M := mul_pos (pow_pos zero_lt_two i) hL
  set a : ℝ := ufgmTrialA L A i; set τ : ℝ := ufgmTrialTau L A i
  have ha_pos : 0 < a := ufgmStepCoeff_pos hM_pos hA
  have hτ_pos : 0 < τ := ufgmStepRatio_pos hM_pos hA
  have hτ_le : τ ≤ τ₀ := by
    dsimp only [τ, τ₀]; rw [ufgmTrialTau_def, ufgmTrialTau_def]
    refine ufgmStepRatio_antitone (by simpa using hL) ?_ hA le_rfl
    simpa using le_mul_of_one_le_left hL.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := i))
  set t : ℝ := ε * τ; have ht_pos : 0 < t := mul_pos hε hτ_pos
  have hs_le := mul_complexityGauge_le hdom hconv hne (half_pos ht₀_pos).le
    (div_nonneg ht_pos.le ht₀_pos.le) ((div_le_one ht₀_pos).mpr (mul_le_mul_of_nonneg_left hτ_le
      hε.le))
  rw [show (t / t₀) * (t₀ / 2) = t / 2 by field_simp [ht₀_pos.ne']] at hs_le
  set s : ℝ := complexityGauge f (t / 2)
  have hs_pos : 0 < s := complexityGauge_pos hdom hconv hne (half_pos ht_pos)
  have hsq : (t / t₀) ^ 2 * s₀ ^ 2 ≤ s ^ 2 := by
    calc (t / t₀) ^ 2 * s₀ ^ 2 = (t / t₀ * s₀) ^ 2 := by ring
      _ ≤ s ^ 2 := (sq_le_sq₀ (mul_nonneg (div_nonneg ht_pos.le ht₀_pos.le) hs₀_pos.le)
          hs_pos.le).mpr hs_le
  have hγ_bound : curvatureScaleBound f t ≤ C / t := by
    rw [curvatureScaleBound_def, div_le_div_iff₀ (sq_pos_of_pos hs_pos) ht_pos]
    have hmul := mul_le_mul_of_nonneg_left hsq
      (div_nonneg (sq_pos_of_pos ht₀_pos).le (sq_pos_of_pos hs₀_pos).le)
    have hlhs : t₀ ^ 2 / s₀ ^ 2 * ((t / t₀) ^ 2 * s₀ ^ 2) = t * t := by
      field_simp [ht₀_pos.ne', hs₀_pos.ne']
    rw [hlhs] at hmul; linarith [mul_comm C (s ^ 2)]
  have hMτ : M * τ = 1 / a := by
    have hden : A + a ≠ 0 := (add_pos_of_nonneg_of_pos hA ha_pos).ne'
    have hτ_eq : τ = a / (A + a) := by
      dsimp only [τ, a]; rw [ufgmTrialTau_def, ufgmStepRatio_def, ufgmTrialA_def]
    have ha_sq : a ^ 2 = (A + a) / M := ufgmStepCoeff_sq_eq hM_pos hA
    rw [hτ_eq, ← mul_div_assoc, div_eq_div_iff hden ha_pos.ne']
    calc M * a * a = M * a ^ 2 := by ring
      _ = M * ((A + a) / M) := by rw [ha_sq]
      _ = 1 * (A + a) := by field_simp [hM_pos.ne']
  have hC_le : C / t ≤ M := by
    have hCa : C * a ≤ ε := (le_div_iff₀' hC_pos).mp hi
    rw [div_le_iff₀ ht_pos]
    calc C = (C * a) * (1 / a) := by field_simp [ha_pos.ne']
      _ ≤ ε * (1 / a) := mul_le_mul_of_nonneg_right hCa (one_div_nonneg.mpr ha_pos.le)
      _ = ε * (M * τ) := by rw [hMτ]
      _ = M * t := by dsimp only [t]; ring
  have horacle := apply_le_add_fderiv_curvatureScaleBound hdom hconv ht_pos
    (hγ_bound.trans hC_le) (ufgmTrialX y L A v i) (ufgmTrialY Q f d Ψ y L A v i)
  rw [ufgmLineSearchCond_iff]; dsimp only [M, τ, t] at horacle; linarith

/-- Line-search acceptance at `ufgmIdx ... k` under `0 < L₀ ≤ 2 * curvatureScaleBound f ε`. -/
theorem ufgmIdx_spec {Q : Set E} {f d Ψ : E → ℝ} {ε : ℝ} {x₀ : E} {L₀ : ℝ}
    (hdom : HasGlobalCurvatureDom f univ) (hconv : ConvexOn ℝ univ f)
    (hL₀ : 0 < L₀) (hε : 0 < ε) (hL₀_le : L₀ ≤ 2 * curvatureScaleBound f ε) (k : ℕ) :
    ufgmLineSearchCond Q f d Ψ ε (ufgmY Q f d Ψ ε x₀ L₀ k) (ufgmL Q f d Ψ ε x₀ L₀ k)
      (ufgmA Q f d Ψ ε x₀ L₀ k) (ufgmV Q f d Ψ ε x₀ L₀ k) (ufgmIdx Q f d Ψ ε x₀ L₀ k) := by
  have hne := exists_pos_globalCurvatureBound_of_pos_curvatureScaleBound hε (by linarith)
  rw [ufgmIdx_def]
  exact ufgmStepIndex_spec (ufgmLineSearch_exists hdom hconv hne hε (ufgmL_pos hL₀ k)
    (ufgmA_nonneg hL₀ k) _ _)

/-- **Estimate-sequence guarantee (`eq-UFGM`)**:
$A_k (\tilde{f}(y_k) - \frac{\varepsilon}{2}) \le \phi^*_k$ for all $k \ge 0$. -/
theorem ufgmA_mul_sub_le_ufgmPhiStar {Q : Set E} {f d Ψ : E → ℝ} {ε : ℝ} {x₀ : E} {L₀ : ℝ}
    (hQ_closed : IsClosed Q) (hd_sc : StrongConvexOn Q 1 d)
    (hd_diff : ∀ z ∈ Q, DifferentiableAt ℝ d z) (hΨ_conv : ConvexOn ℝ Q Ψ)
    (hΨ_lsc : LowerSemicontinuousOn Ψ Q) (hdom : HasGlobalCurvatureDom f univ)
    (hconv : ConvexOn ℝ univ f) (hL₀ : 0 < L₀) (hε : 0 < ε)
    (hL₀_le : L₀ ≤ 2 * curvatureScaleBound f ε) (hx₀ : x₀ ∈ Q) (k : ℕ) :
    ufgmA Q f d Ψ ε x₀ L₀ k *
        (f (ufgmY Q f d Ψ ε x₀ L₀ k) + Ψ (ufgmY Q f d Ψ ε x₀ L₀ k) - ε / 2) ≤
      ufgmPhiStar Q f d Ψ ε x₀ L₀ k := by
  have hf_diff := differentiable_of_convexOn_of_hasGlobalCurvatureDom hconv hdom
  induction k with
  | zero => rw [ufgmA_zero, zero_mul, ufgmPhiStar_zero hd_sc hd_diff hΨ_conv hx₀]
  | succ k ih =>
    set y_k := ufgmY Q f d Ψ ε x₀ L₀ k; set y_next := ufgmY Q f d Ψ ε x₀ L₀ (k + 1)
    set v_k := ufgmV Q f d Ψ ε x₀ L₀ k; set v_next := ufgmV Q f d Ψ ε x₀ L₀ (k + 1)
    set x_next := ufgmXNext Q f d Ψ ε x₀ L₀ k; set xHat := ufgmXHat Q f d Ψ ε x₀ L₀ k
    set A_k := ufgmA Q f d Ψ ε x₀ L₀ k; set A_next := ufgmA Q f d Ψ ε x₀ L₀ (k + 1)
    set a := ufgmStepWeight Q f d Ψ ε x₀ L₀ k; set τ := ufgmTau Q f d Ψ ε x₀ L₀ k
    set L_next := ufgmL Q f d Ψ ε x₀ L₀ (k + 1)
    have hy_k_mem := ufgmY_mem (f := f) (ε := ε) (L₀ := L₀) hQ_closed hd_sc hd_diff hΨ_conv
      hΨ_lsc hL₀ hx₀ k
    have hv_k_mem := ufgmV_mem (f := f) (ε := ε) (L₀ := L₀) hQ_closed hd_sc hd_diff hΨ_conv
      hΨ_lsc hL₀ hx₀ k
    have hv_next_mem := ufgmV_mem (f := f) (ε := ε) (L₀ := L₀) hQ_closed hd_sc hd_diff hΨ_conv
      hΨ_lsc hL₀ hx₀ (k + 1)
    have hxHat_mem := ufgmXHat_mem (f := f) (ε := ε) (L₀ := L₀) hQ_closed hd_sc hd_diff hΨ_conv
      hΨ_lsc hL₀ hx₀ k
    have hA_k := ufgmA_nonneg (Q := Q) (f := f) (d := d) (Ψ := Ψ) (ε := ε) (x₀ := x₀) hL₀ k
    have hA_next := ufgmA_pos_succ (Q := Q) (f := f) (d := d) (Ψ := Ψ) (ε := ε) (x₀ := x₀) hL₀ k
    have ha_pos := ufgmStepWeight_pos (Q := Q) (f := f) (d := d) (Ψ := Ψ) (ε := ε) (x₀ := x₀) hL₀ k
    have hτ_pos := ufgmTau_pos (Q := Q) (f := f) (d := d) (Ψ := Ψ) (ε := ε) (x₀ := x₀) hL₀ k
    have hτ_le := ufgmTau_le_one (Q := Q) (f := f) (d := d) (Ψ := Ψ) (ε := ε) (x₀ := x₀) hL₀ k
    have hA_eq : A_next = A_k + a := ufgmA_succ Q f d Ψ ε x₀ L₀ k
    have hτ_eq : τ = a / A_next := ufgmTau_eq_div Q f d Ψ ε x₀ L₀ k
    have hτA : A_next * τ = a := by rw [hτ_eq, mul_div_cancel₀ _ hA_next.ne']
    have h1mτA : A_next * (1 - τ) = A_k := by
      calc A_next * (1 - τ) = A_next - A_next * τ := by ring
        _ = A_next - a := by rw [hτA]
        _ = A_k := by linarith [hA_eq]
    have hphi_breg := ufgmPhi_ge_bregman (f := f) (ε := ε) (L₀ := L₀) hQ_closed hd_sc hd_diff
      hΨ_conv hΨ_lsc hL₀ hx₀ k v_next hv_next_mem
    have hphi_succ : ufgmPhiStar Q f d Ψ ε x₀ L₀ (k + 1) = ufgmPhi Q f d Ψ ε x₀ L₀ k v_next +
        a * (f x_next + fderiv ℝ f x_next (v_next - x_next) + Ψ v_next) :=
      ufgmPhi_succ Q f d Ψ ε x₀ L₀ k v_next
    have htan : f x_next + fderiv ℝ f x_next (y_k - x_next) ≤ f y_k := by
      have h := StrongConvexOn.add_add_le_of_hasFDerivWithinAt (strongConvexOn_zero.mpr hconv)
        (mem_univ x_next) (mem_univ y_k) (hf_diff x_next).hasFDerivAt.hasFDerivWithinAt
      simpa only [zero_div, zero_mul, add_zero] using h
    have hvec_comb : A_k • (y_k - x_next) + a • (v_next - x_next) = a • (v_next - v_k) := by
      have hx_eq : x_next = τ • v_k + (1 - τ) • y_k := rfl
      calc A_k • (y_k - x_next) + a • (v_next - x_next)
          = A_k • y_k + a • v_next - (A_k + a) • x_next := by module
        _ = A_k • y_k + a • v_next - ((A_next * τ) • v_k + (A_next * (1 - τ)) • y_k) := by
            rw [← hA_eq, hx_eq]; module
        _ = a • (v_next - v_k) := by rw [hτA, h1mτA]; module
    have hfderiv_comb : A_k * fderiv ℝ f x_next (y_k - x_next) +
        a * fderiv ℝ f x_next (v_next - x_next) = a * fderiv ℝ f x_next (v_next - v_k) := by
      calc A_k * fderiv ℝ f x_next (y_k - x_next) + a * fderiv ℝ f x_next (v_next - x_next)
          = fderiv ℝ f x_next (A_k • (y_k - x_next) + a • (v_next - x_next)) := by
              simp only [map_add, map_smul, smul_eq_mul]
        _ = a * fderiv ℝ f x_next (v_next - v_k) := by rw [hvec_comb, map_smul, smul_eq_mul]
    have hxHat_min : bregmanDivergence d xHat v_k +
        a * (fderiv ℝ f x_next (xHat - v_k) + Ψ xHat) ≤
        bregmanDivergence d v_next v_k + a * (fderiv ℝ f x_next (v_next - v_k) + Ψ v_next) := by
      have hmin : IsMinOn
          (fun y ↦ (a • fderiv ℝ f x_next - fderiv ℝ d v_k) y + 1 * d y + a * Ψ y) Q xHat :=
        isMinOn_closedStrongConvexArgmin hQ_closed ⟨x₀, hx₀⟩ hd_sc zero_lt_one hd_diff
          hΨ_conv hΨ_lsc (a • fderiv ℝ f x_next - fderiv ℝ d v_k) ha_pos.le zero_lt_one
      have hle := hmin hv_next_mem
      change (a • fderiv ℝ f x_next - fderiv ℝ d v_k) xHat + 1 * d xHat + a * Ψ xHat ≤
        (a • fderiv ℝ f x_next - fderiv ℝ d v_k) v_next + 1 * d v_next + a * Ψ v_next at hle
      rw [bregmanDivergence_def, bregmanDivergence_def]
      simp only [sub_apply, smul_apply, smul_eq_mul, one_mul, map_sub] at hle ⊢; linarith
    have hbreg_quad : (1 / 2 : ℝ) * ‖xHat - v_k‖ ^ 2 ≤ bregmanDivergence d xHat v_k := by
      simpa only [one_div] using
        bregmanDivergence_ge_half_mul_norm_sq hd_sc hxHat_mem hv_k_mem (hd_diff v_k hv_k_mem)
    have hy_sub_x : y_next - x_next = τ • (xHat - v_k) := by
      have hy_eq : y_next = τ • xHat + (1 - τ) • y_k := ufgmY_succ Q f d Ψ ε x₀ L₀ k
      have hx_eq : x_next = τ • v_k + (1 - τ) • y_k := rfl
      rw [hy_eq, hx_eq]; module
    have hnorm_rel : (1 / 2 : ℝ) * ‖xHat - v_k‖ ^ 2 =
        A_next * ((1 / 2 : ℝ) * L_next * ‖y_next - x_next‖ ^ 2) := by
      have hny : ‖y_next - x_next‖ ^ 2 = τ ^ 2 * ‖xHat - v_k‖ ^ 2 := by
        rw [hy_sub_x, norm_smul, Real.norm_of_nonneg hτ_pos.le, mul_pow]
      have hquad_id := ufgmL_mul_ufgmA_mul_ufgmTau_sq (Q := Q) (f := f) (d := d) (Ψ := Ψ) (ε := ε)
        (x₀ := x₀) hL₀ k
      rw [hny]
      calc (1 / 2 : ℝ) * ‖xHat - v_k‖ ^ 2
          = (1 / 2 : ℝ) * (L_next * A_next * τ ^ 2) * ‖xHat - v_k‖ ^ 2 := by rw [hquad_id, mul_one]
        _ = A_next * ((1 / 2 : ℝ) * L_next * (τ ^ 2 * ‖xHat - v_k‖ ^ 2)) := by ring
    have hfderiv_rel : a * fderiv ℝ f x_next (xHat - v_k) =
        A_next * fderiv ℝ f x_next (y_next - x_next) := by
      rw [hy_sub_x, map_smul, smul_eq_mul, ← hτA]; ring
    have hΨ_conv_step : A_next * Ψ y_next ≤ a * Ψ xHat + A_k * Ψ y_k := by
      have hy_eq : y_next = τ • xHat + (1 - τ) • y_k := ufgmY_succ Q f d Ψ ε x₀ L₀ k
      have hcv := hΨ_conv.2 hxHat_mem hy_k_mem hτ_pos.le (sub_nonneg.mpr hτ_le)
        (add_sub_cancel _ _)
      simp only [smul_eq_mul] at hcv; rw [← hy_eq] at hcv
      have hmul := mul_le_mul_of_nonneg_left hcv hA_next.le
      rw [mul_add, ← mul_assoc, ← mul_assoc, hτA, h1mτA] at hmul; exact hmul
    have hls := ufgmIdx_spec (Q := Q) (f := f) (d := d) (Ψ := Ψ) (ε := ε) (x₀ := x₀)
      (L₀ := L₀) hdom hconv hL₀ hε hL₀_le k
    rw [ufgmLineSearchCond_iff] at hls
    have hls_mul : A_next * f y_next ≤ A_next * (f x_next + fderiv ℝ f x_next (y_next - x_next) +
        (1 / 2 : ℝ) * L_next * ‖y_next - x_next‖ ^ 2) + (ε / 2) * a := by
      have hmul := mul_le_mul_of_nonneg_left hls hA_next.le
      change A_next * f y_next ≤ A_next * (f x_next + fderiv ℝ f x_next (y_next - x_next) +
        (1 / 2 : ℝ) * L_next * ‖y_next - x_next‖ ^ 2 + (ε / 2) * τ) at hmul
      linarith [show A_next * ((ε / 2) * τ) = (ε / 2) * a by rw [← hτA]; ring]
    have hA_fy : A_k * (f x_next + fderiv ℝ f x_next (y_k - x_next)) ≤ A_k * f y_k :=
      mul_le_mul_of_nonneg_left htan hA_k
    have hAx : A_next * f x_next = A_k * f x_next + a * f x_next := by rw [hA_eq]; ring
    have hAeps : A_next * (ε / 2) = A_k * (ε / 2) + a * (ε / 2) := by rw [hA_eq]; ring
    have hA_next_y : A_next * (f y_next + Ψ y_next - ε / 2) =
        A_next * f y_next + A_next * Ψ y_next - A_next * (ε / 2) := by ring
    have hA_k_y : A_k * (f y_k + Ψ y_k - ε / 2) =
        A_k * f y_k + A_k * Ψ y_k - A_k * (ε / 2) := by ring
    linarith [hphi_breg, hphi_succ, ih, hA_fy, hfderiv_comb, hxHat_min, hbreg_quad, hnorm_rel,
      hfderiv_rel, hΨ_conv_step, hls_mul, hAx, hAeps, hA_next_y, hA_k_y]

/-- **Adaptive curvature upper bound (`eq-AUBound`)**:
$L_{k+1} \le 2 \gamma_f(\varepsilon \tau_k)$ for all $k \ge 0$. -/
theorem ufgmL_succ_le_curvatureScaleBound {Q : Set E} {f d Ψ : E → ℝ} {ε : ℝ} {x₀ : E}
    {L₀ : ℝ} (hdom : HasGlobalCurvatureDom f univ) (hconv : ConvexOn ℝ univ f)
    (hL₀ : 0 < L₀) (hε : 0 < ε) (hL₀_le : L₀ ≤ 2 * curvatureScaleBound f ε) (k : ℕ) :
    ufgmL Q f d Ψ ε x₀ L₀ (k + 1) ≤
      2 * curvatureScaleBound f (ε * ufgmTau Q f d Ψ ε x₀ L₀ k) := by
  have hne := exists_pos_globalCurvatureBound_of_pos_curvatureScaleBound hε (by linarith)
  induction k with
  | zero =>
    rw [ufgmTau_zero hL₀, mul_one, ufgmL_succ]
    cases hi : ufgmIdx Q f d Ψ ε x₀ L₀ 0 with
    | zero => simpa using hL₀_le
    | succ j =>
      have hj_lt : j < ufgmStepIndex Q f d Ψ ε (ufgmY Q f d Ψ ε x₀ L₀ 0)
          (ufgmL Q f d Ψ ε x₀ L₀ 0) (ufgmA Q f d Ψ ε x₀ L₀ 0) (ufgmV Q f d Ψ ε x₀ L₀ 0) := by
        rw [← ufgmIdx_def, hi]; exact Nat.lt_succ_self j
      have hτj : ufgmTrialTau (ufgmL Q f d Ψ ε x₀ L₀ 0) (ufgmA Q f d Ψ ε x₀ L₀ 0) j = 1 := by
        rw [ufgmTrialTau_def, ufgmA_zero]
        exact ufgmStepRatio_zero (mul_pos (pow_pos zero_lt_two j) hL₀)
      have hlt_γ : (2 : ℝ) ^ j * ufgmL Q f d Ψ ε x₀ L₀ 0 < curvatureScaleBound f ε := by
        by_contra hge; push Not at hge
        have hls := apply_le_add_fderiv_curvatureScaleBound hdom hconv hε hge
          (ufgmTrialX (ufgmY Q f d Ψ ε x₀ L₀ 0) (ufgmL Q f d Ψ ε x₀ L₀ 0)
            (ufgmA Q f d Ψ ε x₀ L₀ 0) (ufgmV Q f d Ψ ε x₀ L₀ 0) j)
          (ufgmTrialY Q f d Ψ (ufgmY Q f d Ψ ε x₀ L₀ 0) (ufgmL Q f d Ψ ε x₀ L₀ 0)
            (ufgmA Q f d Ψ ε x₀ L₀ 0) (ufgmV Q f d Ψ ε x₀ L₀ 0) j)
        exact not_ufgmLineSearchCond_of_lt hj_lt (by rw [ufgmLineSearchCond_iff, hτj]; linarith)
      rw [pow_succ', mul_assoc]; linarith
  | succ k ih =>
    rw [ufgmL_succ]
    cases hi : ufgmIdx Q f d Ψ ε x₀ L₀ (k + 1) with
    | zero =>
      rw [pow_zero, one_mul]
      have hanti := curvatureScaleBound_antitone hdom hconv hne
        (mul_pos hε (ufgmTau_pos (Q := Q) (f := f) (d := d) (Ψ := Ψ) (ε := ε) (x₀ := x₀) hL₀
          (k + 1)))
        (mul_pos hε (ufgmTau_pos (Q := Q) (f := f) (d := d) (Ψ := Ψ) (ε := ε) (x₀ := x₀) hL₀ k))
        (mul_le_mul_of_nonneg_left (ufgmTau_antitone_step hL₀ k) hε.le)
      linarith
    | succ j =>
      have hj_lt : j < ufgmStepIndex Q f d Ψ ε (ufgmY Q f d Ψ ε x₀ L₀ (k + 1))
          (ufgmL Q f d Ψ ε x₀ L₀ (k + 1)) (ufgmA Q f d Ψ ε x₀ L₀ (k + 1))
          (ufgmV Q f d Ψ ε x₀ L₀ (k + 1)) := by
        rw [← ufgmIdx_def, hi]; exact Nat.lt_succ_self j
      set τ_j := ufgmTrialTau (ufgmL Q f d Ψ ε x₀ L₀ (k + 1)) (ufgmA Q f d Ψ ε x₀ L₀ (k + 1)) j
      have hτj_pos : 0 < τ_j := by
        dsimp only [τ_j]; rw [ufgmTrialTau_def]
        exact ufgmStepRatio_pos (mul_pos (pow_pos zero_lt_two j) (ufgmL_pos hL₀ (k + 1)))
          (ufgmA_nonneg hL₀ (k + 1))
      have hlt_γ : (2 : ℝ) ^ j * ufgmL Q f d Ψ ε x₀ L₀ (k + 1) <
          curvatureScaleBound f (ε * τ_j) := by
        by_contra hge; push Not at hge
        have hls := apply_le_add_fderiv_curvatureScaleBound hdom hconv (mul_pos hε hτj_pos) hge
          (ufgmTrialX (ufgmY Q f d Ψ ε x₀ L₀ (k + 1)) (ufgmL Q f d Ψ ε x₀ L₀ (k + 1))
            (ufgmA Q f d Ψ ε x₀ L₀ (k + 1)) (ufgmV Q f d Ψ ε x₀ L₀ (k + 1)) j)
          (ufgmTrialY Q f d Ψ (ufgmY Q f d Ψ ε x₀ L₀ (k + 1))
            (ufgmL Q f d Ψ ε x₀ L₀ (k + 1)) (ufgmA Q f d Ψ ε x₀ L₀ (k + 1))
            (ufgmV Q f d Ψ ε x₀ L₀ (k + 1)) j)
        exact not_ufgmLineSearchCond_of_lt hj_lt (by
          rw [ufgmLineSearchCond_iff]; change _ ≤ _ + _ + _ + (ε / 2) * τ_j; linarith)
      have hτ_le : ufgmTau Q f d Ψ ε x₀ L₀ (k + 1) ≤ τ_j := by
        dsimp only [τ_j]; rw [ufgmTau_def, hi, ufgmTrialTau_def]
        exact ufgmStepRatio_antitone (mul_pos (pow_pos zero_lt_two j) (ufgmL_pos hL₀ (k + 1)))
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_succ j))
            (ufgmL_pos hL₀ (k + 1)).le) (ufgmA_nonneg hL₀ (k + 1)) le_rfl
      have hanti := curvatureScaleBound_antitone hdom hconv hne
        (mul_pos hε (ufgmTau_pos (Q := Q) (f := f) (d := d) (Ψ := Ψ) (ε := ε) (x₀ := x₀) hL₀
          (k + 1)))
        (mul_pos hε hτj_pos)
        (mul_le_mul_of_nonneg_left hτ_le hε.le)
      rw [pow_succ', mul_assoc]; linarith

/-- **Theorem (`th-UFGM`)**: bundled convergence and complexity guarantees for `met-UFGM`,
establishing finite line search, `eq-AUBound`, `eq-RTau`, and `eq-UFGM` for all `k ≥ 0`. -/
theorem th_UFGM {Q : Set E} {f d Ψ : E → ℝ} {ε : ℝ} {x₀ : E} {L₀ : ℝ}
    (hQ_closed : IsClosed Q) (hd_sc : StrongConvexOn Q 1 d)
    (hd_diff : ∀ z ∈ Q, DifferentiableAt ℝ d z) (hΨ_conv : ConvexOn ℝ Q Ψ)
    (hΨ_lsc : LowerSemicontinuousOn Ψ Q) (hdom : HasGlobalCurvatureDom f univ)
    (hconv : ConvexOn ℝ univ f) (hL₀ : 0 < L₀) (hε : 0 < ε)
    (hL₀_le : L₀ ≤ 2 * curvatureScaleBound f ε) (hx₀ : x₀ ∈ Q) (k : ℕ) :
    ufgmLineSearchCond Q f d Ψ ε (ufgmY Q f d Ψ ε x₀ L₀ k) (ufgmL Q f d Ψ ε x₀ L₀ k)
        (ufgmA Q f d Ψ ε x₀ L₀ k) (ufgmV Q f d Ψ ε x₀ L₀ k) (ufgmIdx Q f d Ψ ε x₀ L₀ k) ∧
      ufgmY Q f d Ψ ε x₀ L₀ k ∈ Q ∧
      ufgmL Q f d Ψ ε x₀ L₀ (k + 1) ≤
        2 * curvatureScaleBound f (ε * ufgmTau Q f d Ψ ε x₀ L₀ k) ∧
      (ufgmTau Q f d Ψ ε x₀ L₀ (k + 1) ≤ ufgmTau Q f d Ψ ε x₀ L₀ k ∧
        ufgmTau Q f d Ψ ε x₀ L₀ k ≤ 2 / (k + 1 : ℝ)) ∧
      ufgmA Q f d Ψ ε x₀ L₀ k *
          (f (ufgmY Q f d Ψ ε x₀ L₀ k) + Ψ (ufgmY Q f d Ψ ε x₀ L₀ k) - ε / 2) ≤
        ufgmPhiStar Q f d Ψ ε x₀ L₀ k :=
  ⟨ufgmIdx_spec hdom hconv hL₀ hε hL₀_le k,
    ufgmY_mem hQ_closed hd_sc hd_diff hΨ_conv hΨ_lsc hL₀ hx₀ k,
    ufgmL_succ_le_curvatureScaleBound hdom hconv hL₀ hε hL₀_le k,
    ⟨ufgmTau_antitone_step hL₀ k, ufgmTau_le_div hL₀ k⟩,
    ufgmA_mul_sub_le_ufgmPhiStar hQ_closed hd_sc hd_diff hΨ_conv hΨ_lsc hdom hconv hL₀ hε
      hL₀_le hx₀ k⟩

end MainTheorem

end Papers.arxiv_2509_20902

end
