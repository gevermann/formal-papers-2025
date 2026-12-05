module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ronald Mickens and Talitha Washington, "Microscopic limits of PDEs modeling macroscopic heat
conduction", arXiv:2503.21299, https://arxiv.org/abs/2503.21299. Original paper copyright (c)
2025 Ronald Mickens and Talitha Washington, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.NumericalAnalysis.FiniteDifference.CenteredExpansion.Basic
public import PaperLib.Probability.RandomWalk.SymmetricLazyWalk
public import Papers.arxiv_2503_21299.Basic

import Mathlib.Analysis.Calculus.Taylor

/-!
# Positivity Preservation, Markov Bridge, and Diffusive Continuum Limit

Markov kernel expectation representation, nonnegativity and strict positivity preservation with
sharp parameter interval bounds `0 ≤ p ≤ 1 / 2` and `0 < p ≤ 1 / 2`, finite-difference Taylor
limits, and the diffusive continuum limit `u_t = D u_{xx}` for Mickens and Washington,
*Microscopic limits of PDEs modeling macroscopic heat conduction* (`arXiv:2503.21299`, Section 2).

## Main declarations

- **Markov bridge and positivity preservation**:
  `Papers.arxiv_2503_21299.isProbabilityMeasure_lazyWalkStepMeasure_two_mul`,
  `Papers.arxiv_2503_21299.integral_lazyWalkStepMeasure_two_mul`,
  `Papers.arxiv_2503_21299.modifiedRandomWalkStep_nonneg`,
  `Papers.arxiv_2503_21299.modifiedRandomWalkStep_nonneg_of_pos`,
  `Papers.arxiv_2503_21299.modifiedRandomWalkStep_pos`,
  `Papers.arxiv_2503_21299.modifiedRandomWalkStep_pos_of_pos`,
  `Papers.arxiv_2503_21299.IsModifiedRandomWalk.nonneg`,
  `Papers.arxiv_2503_21299.IsModifiedRandomWalk.nonneg_of_pos`,
  `Papers.arxiv_2503_21299.IsModifiedRandomWalk.pos`,
  `Papers.arxiv_2503_21299.exists_modifiedRandomWalkStep_lt_zero_of_lt_zero`,
  `Papers.arxiv_2503_21299.exists_modifiedRandomWalkStep_lt_zero_of_one_half_lt`,
  `Papers.arxiv_2503_21299.forall_modifiedRandomWalkStep_nonneg_iff`.
- **Finite-difference limits and diffusive continuum limit**:
  `Papers.arxiv_2503_21299.evenCenteredDiff_one_real`,
  `Papers.arxiv_2503_21299.tendsto_centralSecondDiff_div_sq`,
  `Papers.arxiv_2503_21299.tendsto_evenCenteredDiff_one_div_sq`,
  `Papers.arxiv_2503_21299.tendsto_forwardDiff_div`,
  `Papers.arxiv_2503_21299.continuumRandomWalk_iff_diffQuotient`,
  `Papers.arxiv_2503_21299.tendsto_diffusiveHeatResidual`,
  `Papers.arxiv_2503_21299.partialT_eq_mul_partialXX_of_continuumLimit`,
  `Papers.arxiv_2503_21299.exists_continuumLimit_standardHeat_witness`.

## Source correspondence

`maina.tex`:
- Eqs. `\label{2pt3}`, `\label{2pt4}`: `continuumRandomWalk_iff_diffQuotient`,
  `evenCenteredDiff_one_real`.
- Eqs. `\label{2pt5}`, `\label{2pt6}`: `tendsto_centralSecondDiff_div_sq`,
  `tendsto_forwardDiff_div`, `tendsto_diffusiveHeatResidual`,
  `partialT_eq_mul_partialXX_of_continuumLimit`, `exists_continuumLimit_standardHeat_witness`.
- Eqs. `\label{2pt8}`, `\label{2pt10}` and Section 2.1 Comments (i)–(ii):
  `isProbabilityMeasure_lazyWalkStepMeasure_two_mul`, `integral_lazyWalkStepMeasure_two_mul`,
  `modifiedRandomWalkStep_nonneg`, `modifiedRandomWalkStep_nonneg_of_pos`,
  `modifiedRandomWalkStep_pos`, `IsModifiedRandomWalk.nonneg`, `IsModifiedRandomWalk.pos`,
  `forall_modifiedRandomWalkStep_nonneg_iff`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory NumericalAnalysis ProbabilityTheory
open scoped ENNReal Topology

namespace Papers.arxiv_2503_21299

/-! ### 1. Markov Kernel Representation and Positivity Preservation -/

section PositivityAndMarkov

/-- For `0 ≤ p ≤ 1 / 2`, the symmetric lazy walk increment law with activity parameter `q = 2 p`
is a bona fide probability measure on `ℤ`. -/
theorem isProbabilityMeasure_lazyWalkStepMeasure_two_mul {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    IsProbabilityMeasure (lazyWalkStepMeasure (2 * p)) :=
  isProbabilityMeasure_lazyWalkStepMeasure (by linarith) (by linarith)

/-- Markov expectation representation: for `0 ≤ p ≤ 1 / 2`, integrating the shifted profile
`ξ ↦ w(m + ξ)` against `lazyWalkStepMeasure (2 * p)` yields `modifiedRandomWalkStep p w m` for
every `w : ℤ → ℝ` without extra integrability hypotheses. -/
theorem integral_lazyWalkStepMeasure_two_mul {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    (w : ℤ → ℝ) (m : ℤ) :
    (∫ ξ : ℤ, w (m + ξ) ∂lazyWalkStepMeasure (2 * p)) = modifiedRandomWalkStep p w m := by
  set f : ℤ → ℝ := fun ξ ↦ w (m + ξ)
  have hint_neg : Integrable f (ENNReal.ofReal (2 * p / 2) • Measure.dirac (-1 : ℤ)) :=
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  have hint_zero : Integrable f (ENNReal.ofReal (1 - 2 * p) • Measure.dirac (0 : ℤ)) :=
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  have hint_pos : Integrable f (ENNReal.ofReal (2 * p / 2) • Measure.dirac (1 : ℤ)) :=
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  rw [lazyWalkStepMeasure_def]
  change (∫ ξ : ℤ, f ξ ∂_) = _
  rw [integral_add_measure (hint_neg.add_measure hint_zero) hint_pos,
    integral_add_measure hint_neg hint_zero,
    integral_smul_measure, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, integral_dirac]
  simp only [f, smul_eq_mul, show 2 * p / 2 = p by ring,
    ENNReal.toReal_ofReal hp0, ENNReal.toReal_ofReal (show 0 ≤ 1 - 2 * p by linarith),
    add_zero, ← sub_eq_add_neg, modifiedRandomWalkStep_apply]
  ring

/-- One-step nonnegativity preservation for `modifiedRandomWalkStep` when `0 ≤ p ≤ 1 / 2`. -/
theorem modifiedRandomWalkStep_nonneg {p : ℝ} {w : ℤ → ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) (hw : ∀ m, 0 ≤ w m) (m : ℤ) :
    0 ≤ modifiedRandomWalkStep p w m := by
  rw [modifiedRandomWalkStep_apply]
  have h1 : 0 ≤ w (m + 1) := hw (m + 1)
  have h2 : 0 ≤ w (m - 1) := hw (m - 1)
  have h0 : 0 ≤ w m := hw m
  nlinarith

/-- One-step nonnegativity preservation on the half-open parameter interval `0 < p ≤ 1 / 2`. -/
theorem modifiedRandomWalkStep_nonneg_of_pos {p : ℝ} {w : ℤ → ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) (hw : ∀ m, 0 ≤ w m) (m : ℤ) :
    0 ≤ modifiedRandomWalkStep p w m :=
  modifiedRandomWalkStep_nonneg hp0.le hp1 hw m

/-- One-step strict positivity preservation for `modifiedRandomWalkStep` when `0 ≤ p ≤ 1 / 2`. -/
theorem modifiedRandomWalkStep_pos {p : ℝ} {w : ℤ → ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) (hw : ∀ m, 0 < w m) (m : ℤ) :
    0 < modifiedRandomWalkStep p w m := by
  rw [modifiedRandomWalkStep_apply]
  have h1 : 0 < w (m + 1) := hw (m + 1)
  have h2 : 0 < w (m - 1) := hw (m - 1)
  have h0 : 0 < w m := hw m
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · linarith
  · have hstep : 0 < p * (w (m + 1) + w (m - 1)) := mul_pos hp_pos (by linarith)
    have hstay : 0 ≤ (1 - 2 * p) * w m := mul_nonneg (by linarith) h0.le
    linarith

/-- One-step strict positivity preservation on `0 < p ≤ 1 / 2`. -/
theorem modifiedRandomWalkStep_pos_of_pos {p : ℝ} {w : ℤ → ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) (hw : ∀ m, 0 < w m) (m : ℤ) :
    0 < modifiedRandomWalkStep p w m :=
  modifiedRandomWalkStep_pos hp0.le hp1 hw m

/-- All-time nonnegativity preservation for solutions of `IsModifiedRandomWalk p u` when
`0 ≤ p ≤ 1 / 2` and the initial profile `u 0` is nonnegative. -/
theorem IsModifiedRandomWalk.nonneg {p : ℝ} {u : ℕ → ℤ → ℝ}
    (hu : IsModifiedRandomWalk p u) (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    (hu0 : ∀ m, 0 ≤ u 0 m) (k : ℕ) : ∀ m, 0 ≤ u k m := by
  induction k with
  | zero => exact hu0
  | succ k ih =>
    intro m
    rw [(isModifiedRandomWalk_iff p u).mp hu k m]
    exact modifiedRandomWalkStep_nonneg hp0 hp1 ih m

/-- All-time nonnegativity preservation on `0 < p ≤ 1 / 2`. -/
theorem IsModifiedRandomWalk.nonneg_of_pos {p : ℝ} {u : ℕ → ℤ → ℝ}
    (hu : IsModifiedRandomWalk p u) (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (hu0 : ∀ m, 0 ≤ u 0 m) (k : ℕ) : ∀ m, 0 ≤ u k m :=
  hu.nonneg hp0.le hp1 hu0 k

/-- All-time strict positivity preservation for solutions of `IsModifiedRandomWalk p u` when
`0 ≤ p ≤ 1 / 2` and the initial profile `u 0` is strictly positive everywhere. -/
theorem IsModifiedRandomWalk.pos {p : ℝ} {u : ℕ → ℤ → ℝ}
    (hu : IsModifiedRandomWalk p u) (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    (hu0 : ∀ m, 0 < u 0 m) (k : ℕ) : ∀ m, 0 < u k m := by
  induction k with
  | zero => exact hu0
  | succ k ih =>
    intro m
    rw [(isModifiedRandomWalk_iff p u).mp hu k m]
    exact modifiedRandomWalkStep_pos hp0 hp1 ih m

/-- Sharpness below `0`: when `p < 0`, a nonnegative unit-impulse profile produces a strictly
negative value after one modified random walk step. -/
theorem exists_modifiedRandomWalkStep_lt_zero_of_lt_zero {p : ℝ} (hp : p < 0) :
    ∃ w : ℤ → ℝ, (∀ m, 0 ≤ w m) ∧ modifiedRandomWalkStep p w 0 < 0 := by
  refine ⟨fun m ↦ if m = 1 then 1 else 0, fun m ↦ ?_, ?_⟩
  · dsimp only; split_ifs <;> norm_num
  · simp [modifiedRandomWalkStep_apply, hp]

/-- Sharpness above `1 / 2`: when `1 / 2 < p`, a nonnegative unit-impulse profile at the origin
produces a strictly negative value after one modified random walk step. -/
theorem exists_modifiedRandomWalkStep_lt_zero_of_one_half_lt {p : ℝ} (hp : 1 / 2 < p) :
    ∃ w : ℤ → ℝ, (∀ m, 0 ≤ w m) ∧ modifiedRandomWalkStep p w 0 < 0 := by
  refine ⟨fun m ↦ if m = 0 then 1 else 0, fun m ↦ ?_, ?_⟩
  · dsimp only; split_ifs <;> norm_num
  · simp only [modifiedRandomWalkStep_apply, zero_add, zero_sub, one_ne_zero,
      neg_eq_zero, ↓reduceIte, add_zero, mul_zero, mul_one]
    linarith

/-- Necessary and sufficient condition for `modifiedRandomWalkStep p` to preserve nonnegativity
across all profiles `w : ℤ → ℝ`: `0 ≤ p` and `p ≤ 1 / 2`. -/
theorem forall_modifiedRandomWalkStep_nonneg_iff (p : ℝ) :
    (∀ w : ℤ → ℝ, (∀ m, 0 ≤ w m) → ∀ m, 0 ≤ modifiedRandomWalkStep p w m) ↔
      0 ≤ p ∧ p ≤ 1 / 2 := by
  constructor
  · intro h
    constructor
    · by_contra hp0
      obtain ⟨w, hw, hlt⟩ := exists_modifiedRandomWalkStep_lt_zero_of_lt_zero (lt_of_not_ge hp0)
      exact (not_lt_of_ge (h w hw 0)) hlt
    · by_contra hp1
      obtain ⟨w, hw, hlt⟩ :=
        exists_modifiedRandomWalkStep_lt_zero_of_one_half_lt (lt_of_not_ge hp1)
      exact (not_lt_of_ge (h w hw 0)) hlt
  · rintro ⟨hp0, hp1⟩ w hw m
    exact modifiedRandomWalkStep_nonneg hp0 hp1 hw m

end PositivityAndMarkov

/-! ### 2. Reusable Finite-Difference Limits and Diffusive Continuum Limit -/

section ContinuumLimit

/-- Real-valued specialization of the first even centered difference `evenCenteredDiff 1`:
`evenCenteredDiff 1 a f x = f(x + a) - 2 f(x) + f(x - a)`. -/
theorem evenCenteredDiff_one_real (a : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    evenCenteredDiff 1 a f x = f (x + a) - 2 * f x + f (x - a) := by
  rw [evenCenteredDiff_one, two_nsmul]
  ring

/-- Second-order Taylor/Peano central difference limit: for `f : ℝ → ℝ` of class `C^2`,
`(f(x + a) - 2 f(x) + f(x - a)) / a^2 → f''(x)` as `a → 0` with `a ≠ 0`. -/
theorem tendsto_centralSecondDiff_div_sq {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (x : ℝ) :
    Tendsto (fun a : ℝ ↦ (f (x + a) - 2 * f x + f (x - a)) / a ^ 2)
      (nhdsWithin 0 {0}ᶜ) (nhds (iteratedDeriv 2 f x)) := by
  set R : ℝ → ℝ := fun y ↦ f y - taylorWithinEval f 2 Set.univ x y
  have hpeano : R =o[nhds x] fun y ↦ (y - x) ^ 2 :=
    taylor_isLittleO_univ (x₀ := x) (n := 2) hf
  have hplus_lim : Tendsto (fun a : ℝ ↦ x + a) (nhds 0) (nhds x) := by
    have hc : Continuous (fun a : ℝ ↦ x + a) := by fun_prop
    simpa using hc.tendsto 0
  have hminus_lim : Tendsto (fun a : ℝ ↦ x - a) (nhds 0) (nhds x) := by
    have hc : Continuous (fun a : ℝ ↦ x - a) := by fun_prop
    simpa using hc.tendsto 0
  have ho_plus : (fun a : ℝ ↦ R (x + a)) =o[nhds 0] fun a : ℝ ↦ a ^ 2 := by
    simpa [Function.comp_def] using hpeano.comp_tendsto hplus_lim
  have ho_minus : (fun a : ℝ ↦ R (x - a)) =o[nhds 0] fun a : ℝ ↦ a ^ 2 := by
    simpa [Function.comp_def, sub_eq_add_neg] using hpeano.comp_tendsto hminus_lim
  have hrem_zero : Tendsto (fun a : ℝ ↦ (R (x + a) + R (x - a)) / a ^ 2)
      (nhdsWithin 0 {0}ᶜ) (nhds 0) :=
    ((ho_plus.add ho_minus).tendsto_div_nhds_zero).mono_left nhdsWithin_le_nhds
  have htaylor_eval : ∀ y : ℝ, taylorWithinEval f 2 Set.univ x y =
      f x + (y - x) * iteratedDeriv 1 f x + (1 / 2 : ℝ) * (y - x) ^ 2 * iteratedDeriv 2 f x := by
    intro y
    rw [taylorWithinEval_succ f 1, taylorWithinEval_succ f 0, taylor_within_zero_eval]
    simp only [Nat.cast_zero, zero_add, Nat.factorial_zero, Nat.cast_one, mul_one, inv_one,
      pow_one, one_mul, iteratedDerivWithin_univ, smul_eq_mul, Nat.factorial_one]
    ring
  have hsum : ∀ a : ℝ, R (x + a) + R (x - a) =
      (f (x + a) - 2 * f x + f (x - a)) - a ^ 2 * iteratedDeriv 2 f x := by
    intro a
    dsimp [R]
    rw [htaylor_eval (x + a), htaylor_eval (x - a)]
    ring
  have hlim : Tendsto (fun a : ℝ ↦ iteratedDeriv 2 f x + (R (x + a) + R (x - a)) / a ^ 2)
      (nhdsWithin 0 {0}ᶜ) (nhds (iteratedDeriv 2 f x)) := by
    simpa using tendsto_const_nhds.add hrem_zero
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 (Set.mem_compl_singleton_iff.mp ha)
  rw [hsum a, sub_div, mul_div_cancel_left₀ _ ha2]
  ring

/-- Centered-difference operator form of `tendsto_centralSecondDiff_div_sq`: for `C^2` functions
`f : ℝ → ℝ`, `evenCenteredDiff 1 a f x / a^2 → iteratedDeriv 2 f x` as `a → 0` (`a ≠ 0`). -/
theorem tendsto_evenCenteredDiff_one_div_sq {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (x : ℝ) :
    Tendsto (fun a : ℝ ↦ evenCenteredDiff 1 a f x / a ^ 2)
      (nhdsWithin 0 {0}ᶜ) (nhds (iteratedDeriv 2 f x)) := by
  simpa only [evenCenteredDiff_one_real] using tendsto_centralSecondDiff_div_sq hf x

/-- First-order forward difference limit: if `g : ℝ → ℝ` is differentiable at `t`, then
`(g(t + τ) - g(t)) / τ → g'(t)` as `τ → 0` with `τ ≠ 0`. -/
theorem tendsto_forwardDiff_div {g : ℝ → ℝ} {t : ℝ} (hg : DifferentiableAt ℝ g t) :
    Tendsto (fun τ : ℝ ↦ (g (t + τ) - g t) / τ)
      (nhdsWithin 0 {0}ᶜ) (nhds (deriv g t)) := by
  simpa [div_eq_inv_mul] using hg.hasDerivAt.tendsto_slope_zero

/-- Algebraic equivalence between the continuum random walk relation
`u(x, t + τ) = (1 / 2) u(x + a, t) + (1 / 2) u(x - a, t)` and the forward-time / central-space
difference-quotient equation for nonzero step sizes `τ ≠ 0` and `a ≠ 0`. -/
theorem continuumRandomWalk_iff_diffQuotient (u : ℝ × ℝ → ℝ) (x t a τ : ℝ)
    (hτ : τ ≠ 0) (ha : a ≠ 0) :
    u (x, t + τ) = (1 / 2 : ℝ) * u (x + a, t) + (1 / 2 : ℝ) * u (x - a, t) ↔
      (u (x, t + τ) - u (x, t)) / τ =
        (a ^ 2 / (2 * τ)) * ((u (x + a, t) - 2 * u (x, t) + u (x - a, t)) / a ^ 2) := by
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
  have h2τ : 2 * τ ≠ 0 := mul_ne_zero two_ne_zero hτ
  have hrhs : (a ^ 2 / (2 * τ)) * ((u (x + a, t) - 2 * u (x, t) + u (x - a, t)) / a ^ 2) =
      ((1 / 2 : ℝ) * u (x + a, t) + (1 / 2 : ℝ) * u (x - a, t) - u (x, t)) / τ := by
    field_simp [hτ, ha2, h2τ]
    ring
  rw [hrhs, div_left_inj₀ hτ, sub_left_inj]

/-- Diffusive continuum-limit operator consistency: along the parabolic scaling
`τ = a^2 / (2 D)` with `D ≠ 0`, the discrete random-walk difference-quotient residual converges
to `u_t(x, t) - D u_{xx}(x, t)` as `a → 0` (`a ≠ 0`). -/
theorem tendsto_diffusiveHeatResidual {u : ℝ × ℝ → ℝ} {D x t : ℝ} (hD : D ≠ 0)
    (ht : DifferentiableAt ℝ (fun s ↦ u (x, s)) t)
    (hx : ContDiff ℝ 2 (fun y ↦ u (y, t))) :
    Tendsto
      (fun a : ℝ ↦
        (u (x, t + a ^ 2 / (2 * D)) - u (x, t)) / (a ^ 2 / (2 * D)) -
          D * ((u (x + a, t) - 2 * u (x, t) + u (x - a, t)) / a ^ 2))
      (nhdsWithin 0 {0}ᶜ)
      (nhds (partialT u x t - D * partialXX u x t)) := by
  have hτ_tendsto : Tendsto (fun a : ℝ ↦ a ^ 2 / (2 * D))
      (nhdsWithin 0 {0}ᶜ) (nhdsWithin 0 {0}ᶜ) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : Continuous (fun a : ℝ ↦ a ^ 2 / (2 * D)) := by fun_prop
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with a ha
      exact Set.mem_compl_singleton_iff.mpr
        (div_ne_zero (pow_ne_zero 2 (Set.mem_compl_singleton_iff.mp ha))
          (mul_ne_zero two_ne_zero hD))
  have ht_lim : Tendsto
      (fun a : ℝ ↦ (u (x, t + a ^ 2 / (2 * D)) - u (x, t)) / (a ^ 2 / (2 * D)))
      (nhdsWithin 0 {0}ᶜ) (nhds (partialT u x t)) := by
    rw [partialT_def]
    exact (tendsto_forwardDiff_div ht).comp hτ_tendsto
  have hx_lim : Tendsto
      (fun a : ℝ ↦ D * ((u (x + a, t) - 2 * u (x, t) + u (x - a, t)) / a ^ 2))
      (nhdsWithin 0 {0}ᶜ) (nhds (D * partialXX u x t)) := by
    rw [partialXX_def]
    exact (tendsto_centralSecondDiff_div_sq hx x).const_mul D
  exact ht_lim.sub hx_lim

/-- Sequential diffusive continuum limit: if `u` satisfies the continuum random walk relation
along nonzero step sequences `aSeq, τSeq → 0` obeying `(aSeq n)^2 / (2 τSeq n) = D`, and `u` is
differentiable in time at `(x, t)` and `C^2` in space at `t`, then `u_t(x, t) = D u_{xx}(x, t)`. -/
theorem partialT_eq_mul_partialXX_of_continuumLimit {u : ℝ × ℝ → ℝ} {D x t : ℝ}
    {aSeq τSeq : ℕ → ℝ}
    (ha_lim : Tendsto aSeq atTop (nhds 0))
    (hτ_lim : Tendsto τSeq atTop (nhds 0))
    (ha_ne : ∀ n, aSeq n ≠ 0)
    (hτ_ne : ∀ n, τSeq n ≠ 0)
    (hscale : ∀ n, (aSeq n) ^ 2 / (2 * τSeq n) = D)
    (hrw : ∀ n, u (x, t + τSeq n) = (1 / 2 : ℝ) * u (x + aSeq n, t) +
      (1 / 2 : ℝ) * u (x - aSeq n, t))
    (ht : DifferentiableAt ℝ (fun s ↦ u (x, s)) t)
    (hx : ContDiff ℝ 2 (fun y ↦ u (y, t))) :
    partialT u x t = D * partialXX u x t := by
  have ha_nhds : Tendsto aSeq atTop (nhdsWithin 0 {0}ᶜ) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha_lim, Eventually.of_forall fun n ↦ ha_ne n⟩
  have hτ_nhds : Tendsto τSeq atTop (nhdsWithin 0 {0}ᶜ) :=
    tendsto_nhdsWithin_iff.mpr ⟨hτ_lim, Eventually.of_forall fun n ↦ hτ_ne n⟩
  have h_lhs : Tendsto (fun n ↦ (u (x, t + τSeq n) - u (x, t)) / τSeq n)
      atTop (nhds (partialT u x t)) := by
    rw [partialT_def]
    exact (tendsto_forwardDiff_div ht).comp hτ_nhds
  have h_rhs : Tendsto
      (fun n ↦ D * ((u (x + aSeq n, t) - 2 * u (x, t) + u (x - aSeq n, t)) / (aSeq n) ^ 2))
      atTop (nhds (D * partialXX u x t)) := by
    rw [partialXX_def]
    exact ((tendsto_centralSecondDiff_div_sq hx x).const_mul D).comp ha_nhds
  have h_eq : (fun n ↦ (u (x, t + τSeq n) - u (x, t)) / τSeq n) =
      fun n ↦ D * ((u (x + aSeq n, t) - 2 * u (x, t) + u (x - aSeq n, t)) / (aSeq n) ^ 2) := by
    ext n
    rw [(continuumRandomWalk_iff_diffQuotient u x t (aSeq n) (τSeq n) (hτ_ne n) (ha_ne n)).mp
      (hrw n), hscale n]
  exact tendsto_nhds_unique h_lhs (h_eq ▸ h_rhs)

/-- Joint intended-domain non-vacuity witness for `partialT_eq_mul_partialXX_of_continuumLimit`:
for every `0 < D`, there exist a smooth strictly positive (for `t ≥ 0`), non-constant solution `u`
of the standard heat equation (`u_{xx}(0, 0) = 2`) and nonzero step sequences `aSeq, τSeq → 0`
with `(aSeq n)^2 / (2 τSeq n) = D` satisfying the continuum random walk equation at every
`(x, t)` and `n`. -/
theorem exists_continuumLimit_standardHeat_witness {D : ℝ} (hD : 0 < D) :
    ∃ (u : ℝ × ℝ → ℝ) (aSeq τSeq : ℕ → ℝ),
      IsStandardHeatSolution D u ∧
      (∀ x t, 0 ≤ t → 0 < u (x, t)) ∧
      partialXX u 0 0 = 2 ∧
      Tendsto aSeq atTop (nhds 0) ∧
      Tendsto τSeq atTop (nhds 0) ∧
      (∀ n, aSeq n ≠ 0) ∧
      (∀ n, τSeq n ≠ 0) ∧
      (∀ n, (aSeq n) ^ 2 / (2 * τSeq n) = D) ∧
      ∀ x t n, u (x, t + τSeq n) =
        (1 / 2 : ℝ) * u (x + aSeq n, t) + (1 / 2 : ℝ) * u (x - aSeq n, t) := by
  obtain ⟨hsol, hpos, hxx, hrw_quad⟩ := isStandardHeatSolution_quadratic hD
  refine ⟨fun p ↦ 1 + p.1 ^ 2 + 2 * D * p.2,
    fun n ↦ 1 / ((n : ℝ) + 1),
    fun n ↦ 1 / (2 * D * ((n : ℝ) + 1) ^ 2),
    hsol, hpos, hxx 0 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact tendsto_one_div_add_atTop_nhds_zero_nat
  · have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hsq : Tendsto (fun n : ℕ ↦ (1 / (2 * D)) * (1 / ((n : ℝ) + 1)) ^ 2) atTop (nhds 0) := by
      simpa using (h1.pow 2).const_mul (1 / (2 * D))
    refine hsq.congr fun n ↦ ?_
    field_simp [hD.ne']
  · intro n; exact one_div_ne_zero (by positivity)
  · intro n; exact one_div_ne_zero (by positivity)
  · intro n
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hD.ne', hn]
  · intro x t n
    refine hrw_quad x t _ _ ?_
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hD.ne', hn]

end ContinuumLimit

end Papers.arxiv_2503_21299
