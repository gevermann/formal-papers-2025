module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudia Ceci, Luca Semerari, "Explicit
   Solution to a government debt reduction problem: a stochastic control approach",
   arXiv:2512.15296 (v1), https://arxiv.org/abs/2512.15296. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Linear-Impact GDP Growth and Hamilton–Jacobi–Bellman ODE Solutions

This module formalizes the linear GDP growth specification `g(u) = g₀ - α * u` and the explicit
ordinary differential equation solutions of Section 3 and Appendix A of Ceci and Semerari
(`arXiv:2512.15296v1`):

1. **Linear GDP growth rate (`linearGdpGrowth`)**: bounds `g₀ - α * U₂ ≤ g(u) ≤ g₀ + α * U₁` on
   `[-U₁, U₂]`.
2. **Characteristic exponents and particular coefficients (`charRootNeg`, `charRootPos`,
   `particularCoeff`)**: roots of the Euler–Cauchy characteristic polynomial
   `½ σ² γ (γ - 1) + μ γ - λ = 0` and the particular solution coefficient
   `ζ = -(½ σ² m (m - 1) + μ m - λ)⁻¹`.
3. **Explicit ODE solutions (`particularSol`, `generalHjbSol`)**: verification that `particularSol`
   and `generalHjbSol` solve the supercritical (`α > 1`) and subcritical (`0 < α < 1`) HJB ODEs on
   `(0, ∞)`, together with a compiling counterexample showing that the printed denominator
   `½ σ² (m - 1) m + μ (m - 1) - λ` in Lemma 3.4 / Eq. `\eqref{gamma}` (`main.tex:710`) of
   `arXiv:2512.15296v1` fails to solve the ODE whenever `μ ≠ 0` and `C ≠ 0`.
4. **Root separation (`charRootNeg_lt_zero`, `charRootPos_gt_of_quad_neg`,
   `subcritical_roots_properties`)**: proof that `γ₁ < 0`, `bar_γ₁ < 0`, `γ₂ > m`, and
   `bar_γ₂ > m` under `0 < α < 1` and `λ > λ_m`.

## Main declarations

* `Papers.arxiv_2512_15296.linearGdpGrowth`
* `Papers.arxiv_2512_15296.charRootNeg`, `Papers.arxiv_2512_15296.charRootPos`,
  `Papers.arxiv_2512_15296.particularCoeff`
* `Papers.arxiv_2512_15296.particularSol`, `Papers.arxiv_2512_15296.generalHjbSol`
* `Papers.arxiv_2512_15296.particularSol_solves_ode`,
  `Papers.arxiv_2512_15296.generalHjbSol_solves_ode`
* `Papers.arxiv_2512_15296.printed_particularCoeff_fails_ode`
* `Papers.arxiv_2512_15296.charRootNeg_lt_zero`, `Papers.arxiv_2512_15296.charRootPos_pos`,
  `Papers.arxiv_2512_15296.subcritical_roots_properties`

## Source correspondence

* `main.tex` (`arXiv:2512.15296v1`):
  * Eq. `\eqref{linearimp}` (line 546): `linearGdpGrowth`.
  * Lemma 3.2 (`\label{lemma1,zeta2.0}`, lines 592–603; Appendix A, lines 1438–1483):
    `particularCoeff`, `particularSol`, `particularSol_solves_ode`.
  * Lemma 3.4 (`\label{lemma2}`, lines 666–688; Appendix A, lines 1485–1547):
    `charRootNeg`, `charRootPos`, `generalHjbSol`, `generalHjbSol_solves_ode`.
  * Lemma 3.5 (`\label{lemma3}`, lines 716–717; Appendix A, lines 1548–1571):
    `charRootNeg_lt_zero`, `charRootPos_pos`, `subcritical_roots_properties`.

## Formalization notes

* In `arXiv:2512.15296v1`, Lemma 3.4 (line 684), Eq. `\eqref{gamma}` (line 710), and Appendix A
  (line 1532) print the denominator of `ζ` as `½ σ² (m - 1) m + μ (m - 1) - λ` with `μ (m - 1)`
  instead of `μ m` (whereas Lemma 3.2, line 600, prints the correct `μ m`). With `μ (m - 1)`,
  the function fails to solve the HJB ODE whenever `μ ≠ 0` and `C ≠ 0`
  (`printed_particularCoeff_fails_ode`). We use the repaired denominator
  `½ σ² (m - 1) m + μ m - λ`.
-/

public section

noncomputable section

open Real Set

namespace Papers.arxiv_2512_15296

/-! ### 1. Linear GDP growth rate -/

/-- Linear GDP growth rate `g(u) = g₀ - α * u` modeling fiscal policy impact on output growth. -/
@[expose] def linearGdpGrowth (g₀ α u : ℝ) : ℝ :=
  g₀ - α * u

/-- Unfolding lemma for `linearGdpGrowth`. -/
theorem linearGdpGrowth_def (g₀ α u : ℝ) :
    linearGdpGrowth g₀ α u = g₀ - α * u :=
  rfl

/-- Evaluation lemma for `linearGdpGrowth`. -/
@[simp]
theorem linearGdpGrowth_apply (g₀ α u : ℝ) :
    linearGdpGrowth g₀ α u = g₀ - α * u :=
  rfl

/-- `linearGdpGrowth g₀ α` is measurable. -/
theorem measurable_linearGdpGrowth (g₀ α : ℝ) :
    Measurable (linearGdpGrowth g₀ α) := by
  unfold linearGdpGrowth
  fun_prop

/-- For `α > 0` and `u ∈ [-U₁, U₂]`, `linearGdpGrowth g₀ α u` lies in `[g₀ - α U₂, g₀ + α U₁]`. -/
theorem linearGdpGrowth_mem_Icc {g₀ α U₁ U₂ u : ℝ} (hα : 0 < α) (hu : u ∈ Icc (-U₁) U₂) :
    linearGdpGrowth g₀ α u ∈ Icc (g₀ - α * U₂) (g₀ + α * U₁) := by
  rw [linearGdpGrowth_def, mem_Icc]
  constructor
  · nlinarith [hu.2]
  · nlinarith [hu.1]

/-! ### 2. Characteristic exponents and particular coefficients -/

/-- Negative root `γ₁ = (-(μ - ½ σ²) - √((μ - ½ σ²)² + 2 σ² λ)) / σ²` of the characteristic
Euler–Cauchy equation `½ σ² γ (γ - 1) + μ γ - λ = 0`. -/
@[expose] def charRootNeg (μ σ lam : ℝ) : ℝ :=
  let muTilde := μ - (1 / 2) * σ ^ 2
  (-muTilde - Real.sqrt (muTilde ^ 2 + 2 * σ ^ 2 * lam)) / σ ^ 2

/-- Positive root `γ₂ = (-(μ - ½ σ²) + √((μ - ½ σ²)² + 2 σ² λ)) / σ²` of the characteristic
Euler–Cauchy equation `½ σ² γ (γ - 1) + μ γ - λ = 0`. -/
@[expose] def charRootPos (μ σ lam : ℝ) : ℝ :=
  let muTilde := μ - (1 / 2) * σ ^ 2
  (-muTilde + Real.sqrt (muTilde ^ 2 + 2 * σ ^ 2 * lam)) / σ ^ 2

/-- Particular solution coefficient `ζ = -(½ σ² (m - 1) m + μ m - λ)⁻¹` for the forcing
term `C x^m`. -/
@[expose] def particularCoeff (μ σ lam m : ℝ) : ℝ :=
  -(1 / ((1 / 2) * σ ^ 2 * (m - 1) * m + μ * m - lam))

/-- Unfolding lemma for `charRootNeg`. -/
theorem charRootNeg_def (μ σ lam : ℝ) :
    charRootNeg μ σ lam =
      (-(μ - (1 / 2) * σ ^ 2) - Real.sqrt ((μ - (1 / 2) * σ ^ 2) ^ 2 + 2 * σ ^ 2 * lam)) /
        σ ^ 2 :=
  rfl

/-- Unfolding lemma for `charRootPos`. -/
theorem charRootPos_def (μ σ lam : ℝ) :
    charRootPos μ σ lam =
      (-(μ - (1 / 2) * σ ^ 2) + Real.sqrt ((μ - (1 / 2) * σ ^ 2) ^ 2 + 2 * σ ^ 2 * lam)) /
        σ ^ 2 :=
  rfl

/-- Unfolding lemma for `particularCoeff`. -/
theorem particularCoeff_def (μ σ lam m : ℝ) :
    particularCoeff μ σ lam m =
      -(1 / ((1 / 2) * σ ^ 2 * (m - 1) * m + μ * m - lam)) :=
  rfl

private lemma charRoot_sq_sub {μ σ lam : ℝ} (hlam : 0 ≤ lam) :
    (Real.sqrt ((μ - (1 / 2) * σ ^ 2) ^ 2 + 2 * σ ^ 2 * lam)) ^ 2 =
      (μ - (1 / 2) * σ ^ 2) ^ 2 + 2 * σ ^ 2 * lam :=
  Real.sq_sqrt (by positivity)

/-- `charRootNeg μ σ lam` solves `½ σ² γ (γ - 1) + μ γ - λ = 0` when `σ ≠ 0` and `lam ≥ 0`. -/
theorem charRootNeg_quad_eq {μ σ lam : ℝ} (hσ : σ ≠ 0) (hlam : 0 ≤ lam) :
    (1 / 2) * σ ^ 2 * charRootNeg μ σ lam * (charRootNeg μ σ lam - 1) +
      μ * charRootNeg μ σ lam - lam = 0 := by
  rw [charRootNeg_def]
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  have hid : (1 / 2) * σ ^ 2 *
      ((-(μ - (1 / 2) * σ ^ 2) - Real.sqrt ((μ - (1 / 2) * σ ^ 2) ^ 2 + 2 * σ ^ 2 * lam)) /
        σ ^ 2) *
      ((-(μ - (1 / 2) * σ ^ 2) - Real.sqrt ((μ - (1 / 2) * σ ^ 2) ^ 2 + 2 * σ ^ 2 * lam)) /
        σ ^ 2 - 1) +
      μ * ((-(μ - (1 / 2) * σ ^ 2) -
        Real.sqrt ((μ - (1 / 2) * σ ^ 2) ^ 2 + 2 * σ ^ 2 * lam)) / σ ^ 2) - lam =
      ((Real.sqrt ((μ - (1 / 2) * σ ^ 2) ^ 2 + 2 * σ ^ 2 * lam)) ^ 2 -
        ((μ - (1 / 2) * σ ^ 2) ^ 2 + 2 * σ ^ 2 * lam)) / (2 * σ ^ 2) := by
    field_simp
    ring
  rw [hid, charRoot_sq_sub hlam, sub_self, zero_div]

/-- `charRootPos μ σ lam` solves `½ σ² γ (γ - 1) + μ γ - λ = 0` when `σ ≠ 0` and `lam ≥ 0`. -/
theorem charRootPos_quad_eq {μ σ lam : ℝ} (hσ : σ ≠ 0) (hlam : 0 ≤ lam) :
    (1 / 2) * σ ^ 2 * charRootPos μ σ lam * (charRootPos μ σ lam - 1) +
      μ * charRootPos μ σ lam - lam = 0 := by
  rw [charRootPos_def]
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  have hid : (1 / 2) * σ ^ 2 *
      ((-(μ - (1 / 2) * σ ^ 2) + Real.sqrt ((μ - (1 / 2) * σ ^ 2) ^ 2 + 2 * σ ^ 2 * lam)) /
        σ ^ 2) *
      ((-(μ - (1 / 2) * σ ^ 2) + Real.sqrt ((μ - (1 / 2) * σ ^ 2) ^ 2 + 2 * σ ^ 2 * lam)) /
        σ ^ 2 - 1) +
      μ * ((-(μ - (1 / 2) * σ ^ 2) +
        Real.sqrt ((μ - (1 / 2) * σ ^ 2) ^ 2 + 2 * σ ^ 2 * lam)) / σ ^ 2) - lam =
      ((Real.sqrt ((μ - (1 / 2) * σ ^ 2) ^ 2 + 2 * σ ^ 2 * lam)) ^ 2 -
        ((μ - (1 / 2) * σ ^ 2) ^ 2 + 2 * σ ^ 2 * lam)) / (2 * σ ^ 2) := by
    field_simp
    ring
  rw [hid, charRoot_sq_sub hlam, sub_self, zero_div]

/-- Vieta sum of characteristic roots: `γ₁ + γ₂ = 1 - 2 μ / σ²`. -/
theorem charRootNeg_add_charRootPos {μ σ lam : ℝ} (hσ : σ ≠ 0) :
    charRootNeg μ σ lam + charRootPos μ σ lam = 1 - 2 * μ / σ ^ 2 := by
  rw [charRootNeg_def, charRootPos_def]
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  field_simp
  ring

/-- Vieta product of characteristic roots: `γ₁ * γ₂ = -2 λ / σ²`. -/
theorem charRootNeg_mul_charRootPos {μ σ lam : ℝ} (hσ : σ ≠ 0) (hlam : 0 ≤ lam) :
    charRootNeg μ σ lam * charRootPos μ σ lam = -(2 * lam / σ ^ 2) := by
  rw [charRootNeg_def, charRootPos_def]
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  have hid : ((-(μ - (1 / 2) * σ ^ 2) -
        Real.sqrt ((μ - (1 / 2) * σ ^ 2) ^ 2 + 2 * σ ^ 2 * lam)) / σ ^ 2) *
      ((-(μ - (1 / 2) * σ ^ 2) +
        Real.sqrt ((μ - (1 / 2) * σ ^ 2) ^ 2 + 2 * σ ^ 2 * lam)) / σ ^ 2) =
      ((μ - (1 / 2) * σ ^ 2) ^ 2 -
        (Real.sqrt ((μ - (1 / 2) * σ ^ 2) ^ 2 + 2 * σ ^ 2 * lam)) ^ 2) / σ ^ 4 := by
    field_simp
    ring
  rw [hid, charRoot_sq_sub hlam]
  field_simp
  ring

/-- For `σ ≠ 0` and `lam > 0`, `charRootNeg μ σ lam < 0`. -/
theorem charRootNeg_lt_zero (μ : ℝ) {σ lam : ℝ} (hσ : σ ≠ 0) (hlam : 0 < lam) :
    charRootNeg μ σ lam < 0 := by
  rw [charRootNeg_def]
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  refine div_neg_of_neg_of_pos ?_ hσ2
  set a := μ - (1 / 2) * σ ^ 2
  have ha : |a| < Real.sqrt (a ^ 2 + 2 * σ ^ 2 * lam) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg a) (by linarith [mul_pos (mul_pos two_pos hσ2) hlam])
  linarith [neg_abs_le a]

/-- For `σ ≠ 0` and `lam > 0`, `charRootPos μ σ lam > 0`. -/
theorem charRootPos_pos (μ : ℝ) {σ lam : ℝ} (hσ : σ ≠ 0) (hlam : 0 < lam) :
    0 < charRootPos μ σ lam := by
  rw [charRootPos_def]
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  refine div_pos ?_ hσ2
  set a := μ - (1 / 2) * σ ^ 2
  have ha : |a| < Real.sqrt (a ^ 2 + 2 * σ ^ 2 * lam) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg a) (by linarith [mul_pos (mul_pos two_pos hσ2) hlam])
  linarith [le_abs_self a]

/-- If `½ σ² m (m - 1) + μ m - λ < 0` with `σ ≠ 0`, then `charRootPos μ σ lam > m`. -/
theorem charRootPos_gt_of_quad_neg {μ σ lam m : ℝ} (hσ : σ ≠ 0)
    (hquad : (1 / 2) * σ ^ 2 * m * (m - 1) + μ * m - lam < 0) :
    m < charRootPos μ σ lam := by
  rw [charRootPos_def]
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  rw [lt_div_iff₀ hσ2]
  set a := μ - (1 / 2) * σ ^ 2
  have h1 : m * σ ^ 2 + a < Real.sqrt (a ^ 2 + 2 * σ ^ 2 * lam) := by
    by_cases hnonneg : 0 ≤ m * σ ^ 2 + a
    · rw [← Real.sqrt_sq hnonneg]
      refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
      have hdiff : (a ^ 2 + 2 * σ ^ 2 * lam) - (m * σ ^ 2 + a) ^ 2 =
          -2 * σ ^ 2 * ((1 / 2) * σ ^ 2 * m * (m - 1) + μ * m - lam) := by
        dsimp [a]
        ring
      nlinarith
    · push Not at hnonneg
      exact hnonneg.trans_le (Real.sqrt_nonneg _)
  linarith

/-- Whenever `½ σ² (m - 1) m + μ m - λ < 0`, `particularCoeff μ σ lam m > 0`. -/
theorem particularCoeff_pos {μ σ lam m : ℝ}
    (hden : (1 / 2) * σ ^ 2 * (m - 1) * m + μ * m - lam < 0) :
    0 < particularCoeff μ σ lam m := by
  rw [particularCoeff_def]
  have hinv : 1 / ((1 / 2) * σ ^ 2 * (m - 1) * m + μ * m - lam) < 0 :=
    div_neg_of_pos_of_neg zero_lt_one hden
  linarith

/-! ### 3. Explicit ODE solutions (Lemmas 3.2 and 3.4) -/

/-- Candidate value function `V(x) = C * ζ * x^m - k * U₁ / λ` for the supercritical case `α > 1`
(Lemma 3.2). -/
@[expose] def particularSol (μ σ U₁ C k lam m x : ℝ) : ℝ :=
  C * particularCoeff μ σ lam m * x ^ m - k * U₁ / lam

/-- Unfolding lemma for `particularSol`. -/
theorem particularSol_def (μ σ U₁ C k lam m x : ℝ) :
    particularSol μ σ U₁ C k lam m x =
      C * particularCoeff μ σ lam m * x ^ m - k * U₁ / lam :=
  rfl

/-- General explicit solution `V(x) = A₁ x^{γ₁} + A₂ x^{γ₂} + C ζ x^m + Ū / λ` to the linear
Euler–Cauchy HJB ODE `½ σ² x² V''(x) + μ x V'(x) - λ V(x) + C x^m + Ū = 0` (Lemma 3.4). -/
@[expose] def generalHjbSol (μ σ Ubar C lam m A₁ A₂ x : ℝ) : ℝ :=
  A₁ * x ^ charRootNeg μ σ lam + A₂ * x ^ charRootPos μ σ lam +
    C * particularCoeff μ σ lam m * x ^ m + Ubar / lam

/-- Unfolding lemma for `generalHjbSol`. -/
theorem generalHjbSol_def (μ σ Ubar C lam m A₁ A₂ x : ℝ) :
    generalHjbSol μ σ Ubar C lam m A₁ A₂ x =
      A₁ * x ^ charRootNeg μ σ lam + A₂ * x ^ charRootPos μ σ lam +
        C * particularCoeff μ σ lam m * x ^ m + Ubar / lam :=
  rfl

/-- Derivative formula for a power function `x ↦ a * x ^ p` at `x > 0`. -/
theorem hasDerivAt_const_mul_rpow {a p x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ ↦ a * y ^ p) (a * p * x ^ (p - 1)) x := by
  have hd : HasDerivAt (fun y : ℝ ↦ a * y ^ p) (a * (p * x ^ (p - 1))) x :=
    (Real.hasDerivAt_rpow_const (p := p) (Or.inl hx.ne')).const_mul a
  convert hd using 1
  ring

/-- Second derivative formula for `x ↦ a * x ^ p` at `x > 0`. -/
theorem deriv_deriv_const_mul_rpow {a p x : ℝ} (hx : 0 < x) :
    deriv (deriv (fun y : ℝ ↦ a * y ^ p)) x = a * p * (p - 1) * x ^ (p - 2) := by
  have h1 : ∀ᶠ y in nhds x, deriv (fun z : ℝ ↦ a * z ^ p) y = a * p * y ^ (p - 1) := by
    filter_upwards [eventually_gt_nhds hx] with y hy
    exact (hasDerivAt_const_mul_rpow hy).deriv
  rw [Filter.EventuallyEq.deriv_eq h1]
  have hd2 := (hasDerivAt_const_mul_rpow (a := a * p) (p := p - 1) hx).deriv
  convert hd2 using 2
  ring_nf

/-- `generalHjbSol` is `C^∞` (and in particular `C^2`) on `(0, ∞)`. -/
theorem contDiffOn_generalHjbSol (μ σ Ubar C lam m A₁ A₂ : ℝ) :
    ContDiffOn ℝ 2 (generalHjbSol μ σ Ubar C lam m A₁ A₂) (Ioi 0) := by
  have hrpow (p : ℝ) : ContDiffOn ℝ 2 (fun x : ℝ ↦ x ^ p) (Ioi 0) :=
    fun x hx ↦ (Real.contDiffAt_rpow_const (Or.inl hx.ne')).contDiffWithinAt
  have h_eq : generalHjbSol μ σ Ubar C lam m A₁ A₂ = fun x : ℝ ↦
      A₁ * x ^ charRootNeg μ σ lam + A₂ * x ^ charRootPos μ σ lam +
        C * particularCoeff μ σ lam m * x ^ m + Ubar / lam := rfl
  rw [h_eq]
  exact (((contDiffOn_const.mul (hrpow _)).add (contDiffOn_const.mul (hrpow _))).add
    (contDiffOn_const.mul (hrpow _))).add contDiffOn_const

/-- **Lemma 3.4** (`\label{lemma2}`, repaired): For every `x > 0`, `generalHjbSol` solves the
non-homogeneous Euler–Cauchy HJB ODE
`½ σ² x² V''(x) + μ x V'(x) - λ V(x) + C x^m + Ū = 0`. -/
theorem generalHjbSol_solves_ode {μ σ Ubar C lam m A₁ A₂ x : ℝ}
    (hσ : σ ≠ 0) (hlam : 0 < lam) (hx : 0 < x)
    (hden : (1 / 2) * σ ^ 2 * (m - 1) * m + μ * m - lam ≠ 0) :
    let V := generalHjbSol μ σ Ubar C lam m A₁ A₂
    (1 / 2) * σ ^ 2 * x ^ 2 * deriv (deriv V) x + μ * x * deriv V x -
      lam * V x + C * x ^ m + Ubar = 0 := by
  intro V
  set γ₁ := charRootNeg μ σ lam
  set γ₂ := charRootPos μ σ lam
  set ζ := particularCoeff μ σ lam m
  have hV_eq : V = fun y : ℝ ↦
      (A₁ * y ^ γ₁ + A₂ * y ^ γ₂) + (C * ζ * y ^ m + Ubar / lam) := by
    ext y
    dsimp [V]
    rw [generalHjbSol_def]
    ring
  have hd1 (y : ℝ) (hy : 0 < y) :
      deriv V y = A₁ * γ₁ * y ^ (γ₁ - 1) + A₂ * γ₂ * y ^ (γ₂ - 1) + C * ζ * m * y ^ (m - 1) := by
    rw [hV_eq]
    have hd := (((hasDerivAt_const_mul_rpow (a := A₁) (p := γ₁) hy).fun_add
      (hasDerivAt_const_mul_rpow (a := A₂) (p := γ₂) hy)).fun_add
      ((hasDerivAt_const_mul_rpow (a := C * ζ) (p := m) hy).add_const (Ubar / lam))).deriv
    simpa [add_assoc] using hd
  have hd2 : deriv (deriv V) x =
      A₁ * γ₁ * (γ₁ - 1) * x ^ (γ₁ - 2) + A₂ * γ₂ * (γ₂ - 1) * x ^ (γ₂ - 2) +
        C * ζ * m * (m - 1) * x ^ (m - 2) := by
    have hev : ∀ᶠ y in nhds x, deriv V y =
        (A₁ * γ₁ * y ^ (γ₁ - 1) + A₂ * γ₂ * y ^ (γ₂ - 1)) + C * ζ * m * y ^ (m - 1) := by
      filter_upwards [eventually_gt_nhds hx] with y hy
      rw [hd1 y hy]
    rw [Filter.EventuallyEq.deriv_eq hev]
    have hd := (((hasDerivAt_const_mul_rpow (a := A₁ * γ₁) (p := γ₁ - 1) hx).fun_add
      (hasDerivAt_const_mul_rpow (a := A₂ * γ₂) (p := γ₂ - 1) hx)).fun_add
      (hasDerivAt_const_mul_rpow (a := C * ζ * m) (p := m - 1) hx)).deriv
    convert hd using 2 <;> ring_nf
  have hpow1 : x * x ^ (γ₁ - 1) = x ^ γ₁ := by
    calc x * x ^ (γ₁ - 1) = x ^ (1 : ℝ) * x ^ (γ₁ - 1) := by rw [Real.rpow_one]
      _ = x ^ (1 + (γ₁ - 1)) := (Real.rpow_add hx 1 (γ₁ - 1)).symm
      _ = x ^ γ₁ := by ring_nf
  have hpow2 : x * x ^ (γ₂ - 1) = x ^ γ₂ := by
    calc x * x ^ (γ₂ - 1) = x ^ (1 : ℝ) * x ^ (γ₂ - 1) := by rw [Real.rpow_one]
      _ = x ^ (1 + (γ₂ - 1)) := (Real.rpow_add hx 1 (γ₂ - 1)).symm
      _ = x ^ γ₂ := by ring_nf
  have hpowm : x * x ^ (m - 1) = x ^ m := by
    calc x * x ^ (m - 1) = x ^ (1 : ℝ) * x ^ (m - 1) := by rw [Real.rpow_one]
      _ = x ^ (1 + (m - 1)) := (Real.rpow_add hx 1 (m - 1)).symm
      _ = x ^ m := by ring_nf
  have hpow1_2 : x ^ 2 * x ^ (γ₁ - 2) = x ^ γ₁ := by
    rw [← Real.rpow_natCast x 2, ← Real.rpow_add hx]
    norm_num
  have hpow2_2 : x ^ 2 * x ^ (γ₂ - 2) = x ^ γ₂ := by
    rw [← Real.rpow_natCast x 2, ← Real.rpow_add hx]
    norm_num
  have hpowm_2 : x ^ 2 * x ^ (m - 2) = x ^ m := by
    rw [← Real.rpow_natCast x 2, ← Real.rpow_add hx]
    norm_num
  have hq1 := charRootNeg_quad_eq (μ := μ) hσ hlam.le
  have hq2 := charRootPos_quad_eq (μ := μ) hσ hlam.le
  have hζ : ζ * ((1 / 2) * σ ^ 2 * (m - 1) * m + μ * m - lam) + 1 = 0 := by
    dsimp [ζ]
    rw [particularCoeff_def]
    calc -(1 / ((1 / 2) * σ ^ 2 * (m - 1) * m + μ * m - lam)) *
          ((1 / 2) * σ ^ 2 * (m - 1) * m + μ * m - lam) + 1
        = -1 + 1 := by rw [neg_mul, one_div_mul_cancel hden]
      _ = 0 := neg_add_cancel 1
  have hlam0 : lam ≠ 0 := hlam.ne'
  rw [hd2, hd1 x hx]
  dsimp [V]
  rw [generalHjbSol_def]
  calc
    (1 / 2) * σ ^ 2 * x ^ 2 *
        (A₁ * γ₁ * (γ₁ - 1) * x ^ (γ₁ - 2) + A₂ * γ₂ * (γ₂ - 1) * x ^ (γ₂ - 2) +
          C * ζ * m * (m - 1) * x ^ (m - 2)) +
      μ * x * (A₁ * γ₁ * x ^ (γ₁ - 1) + A₂ * γ₂ * x ^ (γ₂ - 1) + C * ζ * m * x ^ (m - 1)) -
      lam * (A₁ * x ^ γ₁ + A₂ * x ^ γ₂ + C * ζ * x ^ m + Ubar / lam) + C * x ^ m + Ubar
      = A₁ * ((1 / 2) * σ ^ 2 * γ₁ * (γ₁ - 1)) * (x ^ 2 * x ^ (γ₁ - 2)) +
        A₂ * ((1 / 2) * σ ^ 2 * γ₂ * (γ₂ - 1)) * (x ^ 2 * x ^ (γ₂ - 2)) +
        C * ζ * ((1 / 2) * σ ^ 2 * (m - 1) * m) * (x ^ 2 * x ^ (m - 2)) +
        A₁ * (μ * γ₁) * (x * x ^ (γ₁ - 1)) +
        A₂ * (μ * γ₂) * (x * x ^ (γ₂ - 1)) +
        C * ζ * (μ * m) * (x * x ^ (m - 1)) -
        lam * (A₁ * x ^ γ₁ + A₂ * x ^ γ₂ + C * ζ * x ^ m + Ubar / lam) + C * x ^ m + Ubar := by
          ring
    _ = A₁ * ((1 / 2) * σ ^ 2 * γ₁ * (γ₁ - 1) + μ * γ₁ - lam) * x ^ γ₁ +
        A₂ * ((1 / 2) * σ ^ 2 * γ₂ * (γ₂ - 1) + μ * γ₂ - lam) * x ^ γ₂ +
        C * (ζ * ((1 / 2) * σ ^ 2 * (m - 1) * m + μ * m - lam) + 1) * x ^ m +
        (Ubar - lam * (Ubar / lam)) := by
          rw [hpow1_2, hpow2_2, hpowm_2, hpow1, hpow2, hpowm]
          ring
    _ = 0 := by
          rw [hq1, hq2, hζ]
          have hu : Ubar - lam * (Ubar / lam) = 0 := by field_simp; ring
          linarith

/-- **Lemma 3.2**: For every `x > 0`, `particularSol` solves
`½ σ² x² V''(x) + μ x V'(x) - λ V(x) + C x^m - k U₁ = 0`. -/
theorem particularSol_solves_ode {μ σ U₁ C k lam m x : ℝ}
    (hσ : σ ≠ 0) (hlam : 0 < lam) (hx : 0 < x)
    (hden : (1 / 2) * σ ^ 2 * (m - 1) * m + μ * m - lam ≠ 0) :
    let V := particularSol μ σ U₁ C k lam m
    (1 / 2) * σ ^ 2 * x ^ 2 * deriv (deriv V) x + μ * x * deriv V x -
      lam * V x + C * x ^ m - k * U₁ = 0 := by
  have hgen := generalHjbSol_solves_ode (μ := μ) (σ := σ) (Ubar := -k * U₁) (C := C) (lam := lam)
    (m := m) (A₁ := 0) (A₂ := 0) hσ hlam hx hden
  have heq : generalHjbSol μ σ (-k * U₁) C lam m 0 0 = particularSol μ σ U₁ C k lam m := by
    ext y
    rw [generalHjbSol_def, particularSol_def]
    ring
  dsimp only
  rw [← heq]
  linarith

/-- **Counterexample for printed denominator** in Lemma 3.4 (`\label{lemma2}`, `main.tex:684`),
Eq. `\eqref{gamma}` (`main.tex:710`), and Appendix A (`main.tex:1532`) of `arXiv:2512.15296v1`:
with the printed denominator `½ σ² (m - 1) m + μ (m - 1) - λ` (containing `μ (m - 1)` instead of
`μ m`), at `μ = 1, σ = 1, λ = 4, m = 2, C = 1, Ū = 0` (where the repaired denominator
`½ σ² (m - 1) m + μ m - λ = -1 < 0` satisfies Assumption 2.3(ii) and `generalHjbSol` solves the
ODE), the printed candidate function fails to satisfy the HJB ODE at `x = 1`. -/
theorem printed_particularCoeff_fails_ode :
    let μ : ℝ := 1
    let σ : ℝ := 1
    let lam : ℝ := 4
    let m : ℝ := 2
    let C : ℝ := 1
    let Ubar : ℝ := 0
    let ζ_printed := -(1 / ((1 / 2) * σ ^ 2 * (m - 1) * m + μ * (m - 1) - lam))
    let V_printed : ℝ → ℝ := fun x ↦ C * ζ_printed * x ^ m + Ubar / lam
    (1 / 2) * σ ^ 2 * (m - 1) * m + μ * m - lam < 0 ∧
      (1 / 2) * σ ^ 2 * (1 : ℝ) ^ 2 * deriv (deriv V_printed) 1 + μ * 1 * deriv V_printed 1 -
        lam * V_printed 1 + C * (1 : ℝ) ^ m + Ubar ≠ 0 := by
  dsimp only
  refine ⟨by norm_num, ?_⟩
  have hV : (fun x : ℝ ↦
      1 * -(1 / (1 / 2 * 1 ^ 2 * (2 - 1) * 2 + 1 * (2 - 1) - 4)) * x ^ (2 : ℝ) + 0 / 4) =
      fun x : ℝ ↦ (1 / 2 : ℝ) * (x * x) := by
    ext x
    rw [show (x : ℝ) ^ (2 : ℝ) = x ^ (2 : ℕ) by norm_cast, sq]
    ring
  rw [hV]
  have hd1 : deriv (fun x : ℝ ↦ (1 / 2 : ℝ) * (x * x)) = fun x : ℝ ↦ x := by
    ext x
    have h : HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * (y * y)) ((1 / 2 : ℝ) * (1 * x + x * 1)) x :=
      ((hasDerivAt_id x).mul (hasDerivAt_id x)).const_mul (1 / 2 : ℝ)
    rw [h.deriv]
    ring
  rw [hd1]
  have hd2 : deriv (fun x : ℝ ↦ x) 1 = 1 := by simp
  rw [hd2]
  norm_num

/-! ### 4. Subcritical root ordering (Lemma 3.5) -/

/-- **Lemma 3.5**: Under `0 < α < 1`, `m ≥ 2`, and `λ > λ_m` with
`ḡ₁ = g₀ - α U₂`, both positive characteristic roots satisfy `γ₂ > m` and `bar_γ₂ > m`,
both negative roots satisfy `γ₁ < 0` and `bar_γ₁ < 0`, `ζ₁ > ζ₂ > 0`, and
`(bar_γ₁ - m) * (γ₂ - m) < 0`. -/
theorem subcritical_roots_properties {r g₀ σ U₁ U₂ α lam m : ℝ}
    (hr : 0 ≤ r) (hσ : 0 < σ) (hU₁ : 0 < U₁) (hU₂ : 0 < U₂) (hα0 : 0 < α) (hα1 : α < 1)
    (hgBar₁ : g₀ - α * U₂ < 0) (hm : 2 ≤ m)
    (hlam : m * (r - (g₀ - α * U₂) + U₁) + (1 / 2) * m * (m - 1) * σ ^ 2 < lam) :
    let μ₁ := r - g₀ + (1 - α) * U₁
    let μ₂ := r - g₀ - (1 - α) * U₂
    charRootNeg μ₁ σ lam < 0 ∧
    charRootNeg μ₂ σ lam < 0 ∧
    m < charRootPos μ₁ σ lam ∧
    m < charRootPos μ₂ σ lam ∧
    0 < particularCoeff μ₂ σ lam m ∧
    particularCoeff μ₂ σ lam m < particularCoeff μ₁ σ lam m ∧
    (charRootNeg μ₂ σ lam - m) * (charRootPos μ₁ σ lam - m) < 0 := by
  intro μ₁ μ₂
  have hm0 : 0 < m := by linarith
  have hlam_pos : 0 < lam := by
    have h1 : 0 < m * (r - (g₀ - α * U₂) + U₁) + (1 / 2) * m * (m - 1) * σ ^ 2 := by
      have ht1 : 0 < m * (r - (g₀ - α * U₂) + U₁) := mul_pos hm0 (by linarith)
      have ht2 : 0 ≤ (1 / 2) * m * (m - 1) * σ ^ 2 :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hm0.le) (by linarith)) (sq_nonneg σ)
      linarith
    linarith
  have hμ₁_lt : μ₁ < r - (g₀ - α * U₂) + U₁ := by
    dsimp [μ₁]
    nlinarith
  have hμ₂_lt : μ₂ < r - (g₀ - α * U₂) + U₁ := by
    dsimp [μ₂]
    linarith
  have hμ₂_lt_μ₁ : μ₂ < μ₁ := by
    dsimp [μ₁, μ₂]
    nlinarith
  have hquad₁ : (1 / 2) * σ ^ 2 * m * (m - 1) + μ₁ * m - lam < 0 := by
    nlinarith
  have hquad₂ : (1 / 2) * σ ^ 2 * m * (m - 1) + μ₂ * m - lam < 0 := by
    nlinarith
  have hneg₁ : charRootNeg μ₁ σ lam < 0 := charRootNeg_lt_zero μ₁ hσ.ne' hlam_pos
  have hneg₂ : charRootNeg μ₂ σ lam < 0 := charRootNeg_lt_zero μ₂ hσ.ne' hlam_pos
  have hpos₁ : m < charRootPos μ₁ σ lam := charRootPos_gt_of_quad_neg hσ.ne' hquad₁
  have hpos₂ : m < charRootPos μ₂ σ lam := charRootPos_gt_of_quad_neg hσ.ne' hquad₂
  have hden₂ : (1 / 2) * σ ^ 2 * (m - 1) * m + μ₂ * m - lam < 0 := by linarith
  have hden₁ : (1 / 2) * σ ^ 2 * (m - 1) * m + μ₁ * m - lam < 0 := by linarith
  have hζ₂_pos : 0 < particularCoeff μ₂ σ lam m := particularCoeff_pos hden₂
  have hζ_lt : particularCoeff μ₂ σ lam m < particularCoeff μ₁ σ lam m := by
    rw [particularCoeff_def, particularCoeff_def]
    set d₁ := (1 / 2) * σ ^ 2 * (m - 1) * m + μ₁ * m - lam
    set d₂ := (1 / 2) * σ ^ 2 * (m - 1) * m + μ₂ * m - lam
    have hd₂₁ : d₂ < d₁ := by
      dsimp [d₁, d₂]
      nlinarith
    have hinv : 1 / (-d₂) < 1 / (-d₁) :=
      one_div_lt_one_div_of_lt (by linarith) (by linarith)
    calc -(1 / d₂) = 1 / (-d₂) := by ring_nf
      _ < 1 / (-d₁) := hinv
      _ = -(1 / d₁) := by ring_nf
  refine ⟨hneg₁, hneg₂, hpos₁, hpos₂, hζ₂_pos, hζ_lt, ?_⟩
  exact mul_neg_of_neg_of_pos (by linarith) (by linarith)

end Papers.arxiv_2512_15296
