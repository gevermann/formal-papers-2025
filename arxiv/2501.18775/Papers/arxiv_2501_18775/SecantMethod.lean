module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deborah Hendrych, Sebastian Pokutta,
   Mathieu Besançon, and David Martínez-Rubio, "Secant Line Search for Frank-Wolfe Algorithms",
   arXiv:2501.18775, https://arxiv.org/abs/2501.18775. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.SecantConvergence

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The Secant Method: Global Monotone and Local Superlinear Convergence

Formalization of Section 2 (*The Secant Method*) of Deborah Hendrych, Sebastian Pokutta,
Mathieu Besançon, and David Martínez-Rubio, *Secant Line Search for Frank-Wolfe Algorithms*
(`arXiv:2501.18775`), building directly on `Optimization.secantStep`, `Optimization.secantIter`,
`Optimization.dividedDiff`, `Optimization.newtonStep1D`, `Optimization.secantPowerRate`, and the
reusable scalar convergence theory in `PaperLib.Optimization.FirstOrder.SecantConvergence`.

## Main declarations

* `Papers.«arxiv_2501_18775».secantStep_eq_sub_div_dividedDiff_symm`: symmetry of the divided
  difference `dividedDiff` and both divided-difference representations of `secantStep`.
* `Papers.«arxiv_2501_18775».lem_secant_convergence_global_step`: root uniqueness, strict
  monotonicity of `φ`, invariance in `U`, and one-step contraction under one-sided strict
  monotonicity of `|φ'|`.
* `Papers.«arxiv_2501_18775».lem_secant_convergence_global_iter`: global monotone convergence
  of `secantIter` under one-sided strict monotonicity of `|φ'|`, including bounded divided
  differences and vanishing consecutive steps and residuals.
* `Papers.«arxiv_2501_18775».secant_contraction_of_nonsmooth_chord_ratio`: nonsmooth
  chord-ratio relaxation of one-step secant contraction.
* `Papers.«arxiv_2501_18775».secant_convergence_of_second_deriv_mul_pos`: global monotone
  convergence of `secantIter` under the second-derivative sufficient condition `0 < φ'' x * φ x`.
* `Papers.«arxiv_2501_18775».rem_power_root_satisfies_global_assumptions`,
  `Papers.«arxiv_2501_18775».rem_power_root_linear_rate`: power-root example `φ(x) = x ^ m`
  (`m ≥ 2`), verifying the global one-sided assumptions and exact linear convergence at the unique
  root `secantPowerRate m ∈ (0, 1)` of `λ ^ m + λ ^ (m - 1) = 1`.
* `Papers.«arxiv_2501_18775».secant_error_recursion_eq`,
  `Papers.«arxiv_2501_18775».goldenRatio_sub_one_eq`,
  `Papers.«arxiv_2501_18775».secant_local_asymptotic_const`,
  `Papers.«arxiv_2501_18775».secant_local_golden_ratio_convergence`: exact shifted error
  recursion, golden-ratio exponent identities, asymptotic error constant `φ'' a / (2 * φ' a)`, and
  local superlinear convergence of order `Real.goldenRatio = (1 + √5) / 2`.
* `Papers.«arxiv_2501_18775».rem_newton_global_convergence`,
  `Papers.«arxiv_2501_18775».rem_effective_order_comparison`: analogous one-sided global
  monotone convergence of one-dimensional Newton iteration and comparison of effective convergence
  orders (`Real.goldenRatio ^ 2 = (3 + √5) / 2 > 2.61 > 2`).

## Source correspondence

Read against `secant_linesearch.tex` (`arXiv:2501.18775`),
Section 2 (*The Secant Method*, lines 298–406):

* Divided-difference notation and symmetry (lines 326–332):
  `Papers.«arxiv_2501_18775».secantStep_eq_sub_div_dividedDiff_symm`.
* Lemma 2.1 (lines 334–358):
  `Papers.«arxiv_2501_18775».lem_secant_convergence_global_step`,
  `Papers.«arxiv_2501_18775».lem_secant_convergence_global_iter`.
* Second-derivative sufficient condition `φ'' φ > 0` and nonsmooth chord-ratio relaxation
  (lines 316, 360–361):
  `Papers.«arxiv_2501_18775».secant_contraction_of_nonsmooth_chord_ratio`,
  `Papers.«arxiv_2501_18775».secant_convergence_of_second_deriv_mul_pos`.
* Remark 2.2 (power-root rate and order of convergence, lines 362–365, 387):
  `Papers.«arxiv_2501_18775».rem_power_root_satisfies_global_assumptions`,
  `Papers.«arxiv_2501_18775».rem_power_root_linear_rate`.
* Section 2.2 and Equation (2.6) (lines 367–388):
  `Papers.«arxiv_2501_18775».secant_error_recursion_eq`,
  `Papers.«arxiv_2501_18775».goldenRatio_sub_one_eq`,
  `Papers.«arxiv_2501_18775».secant_local_asymptotic_const`,
  `Papers.«arxiv_2501_18775».secant_local_golden_ratio_convergence`.
* Remark 2.3 (Secant vs. Newton comparison, lines 389–405):
  `Papers.«arxiv_2501_18775».rem_newton_global_convergence`,
  `Papers.«arxiv_2501_18775».rem_effective_order_comparison`.

## Formalization notes

* In Lemma 2.1 (line 339), the proof immediately specifies that
  `x, y, a` are all distinct (line 340), which we make explicit as `x ≠ y` in
  `lem_secant_convergence_global_step` and `x₀ ≠ x₁` in `lem_secant_convergence_global_iter` and
  `secant_local_golden_ratio_convergence`.
* In Remark 2.2, line 364 states `m > 2` whereas line 387 states `m ≥ 2`; both
  `rem_power_root_satisfies_global_assumptions` and `rem_power_root_linear_rate` are formalized at
  full generality `m ≥ 2` (with `m = 2` yielding `secantPowerRate 2 = Real.goldenRatio⁻¹`).
* See `README.md` (`## Formalization Notes`) for details on the decreasing-`φ` chord counterexample
  (`lem_secant_convergence_global_decreasing_chord_counterexample`).
-/

@[expose] public section

open Filter Set Optimization
open scoped Topology

namespace Papers.«arxiv_2501_18775»

section DividedDifferenceSymmetry

/-! ### Divided difference and secant-step symmetry -/

/-- Symmetry of the divided difference `dividedDiff φ x y` and both divided-difference
representations of `secantStep φ x y` whenever `x ≠ y` and `φ x ≠ φ y`. -/
theorem secantStep_eq_sub_div_dividedDiff_symm {φ : ℝ → ℝ} {x y : ℝ}
    (hxy : x ≠ y) (hφ : φ x ≠ φ y) :
    dividedDiff φ x y = dividedDiff φ y x ∧
      secantStep φ x y = x - φ x / dividedDiff φ x y ∧
      secantStep φ x y = y - φ y / dividedDiff φ x y ∧
      secantStep φ x y = secantStep φ y x := by
  have hsymm : secantStep φ x y = secantStep φ y x := secantStep_symm hφ.symm
  refine ⟨dividedDiff_symm φ x y, ?_, ?_, hsymm⟩
  · rw [hsymm]
    exact secantStep_eq_sub_div_dividedDiff hxy hφ
  · rw [dividedDiff_symm φ x y]
    exact secantStep_eq_sub_div_dividedDiff hxy.symm hφ.symm

end DividedDifferenceSymmetry

section GlobalConvergence

/-! ### Global one-sided monotone convergence -/

/-- One-step secant contraction on a convex one-sided neighborhood `U` of a root `a` of `φ` when
`|φ'|` is strictly increasing in `|z - a|`: `a` is the unique root of `φ` on `U`, `φ` is strictly
monotone on `U`, and every pair of distinct points `x, y ∈ U \ {a}` produces a secant step
strictly contracting toward `a` while remaining on the same side inside `U`. -/
theorem lem_secant_convergence_global_step
    {U : Set ℝ} {φ φ' : ℝ → ℝ} {a : ℝ}
    (hU : Convex ℝ U) (haU : a ∈ U) (hside : (∀ z ∈ U, a ≤ z) ∨ (∀ z ∈ U, z ≤ a))
    (hφa : φ a = 0) (hderiv : ∀ z ∈ U, HasDerivAt φ (φ' z) z)
    (hmono : ∀ z ∈ U, ∀ w ∈ U, |z - a| < |w - a| → |φ' z| < |φ' w|) :
    (∀ z ∈ U, φ z = 0 → z = a) ∧
      (StrictMonoOn φ U ∨ StrictAntiOn φ U) ∧
      ∀ x ∈ U, ∀ y ∈ U, x ≠ a → y ≠ a → x ≠ y →
        (0 < (secantStep φ y x - a) / (x - a) ∧ (secantStep φ y x - a) / (x - a) < 1) ∧
          secantStep φ y x ∈ U ∧ |secantStep φ y x - a| < |x - a| := by
  refine ⟨fun z hzU hφz ↦
      eq_root_of_oneSided_abs_deriv_strictMono hU haU hside hφa hderiv hmono hzU hφz,
    strictMonoOn_or_strictAntiOn_of_oneSided_abs_deriv_strictMono hU haU hside hderiv hmono,
    fun x hxU y hyU hxa hya hxy ↦ ?_⟩
  obtain ⟨hratio, ⟨hmem, _⟩, hdist⟩ :=
    secantStep_contraction_of_oneSided_abs_deriv_strictMono hU haU hside hφa hderiv hmono
      hxU hyU hxa hya hxy
  exact ⟨hratio, hmem, lt_of_lt_of_le hdist (min_le_left _ _)⟩

/-- Global monotone convergence of the secant iteration `secantIter φ x₀ x₁` on a convex one-sided
neighborhood `U` of a root `a` of `φ` under strict monotonicity of `|φ'|` away from `a`: for
distinct initial points `x₀, x₁ ∈ U \ {a}`, all iterates remain in `U \ {a}`, consecutive
differences tend to `0`, consecutive divided differences stay strictly below
`max |φ' x₀| |φ' x₁|`, function values tend to `0`, and the iterates converge to `a`. -/
theorem lem_secant_convergence_global_iter
    {U : Set ℝ} {φ φ' : ℝ → ℝ} {a x₀ x₁ : ℝ}
    (hU : Convex ℝ U) (haU : a ∈ U) (hside : (∀ z ∈ U, a ≤ z) ∨ (∀ z ∈ U, z ≤ a))
    (hφa : φ a = 0) (hderiv : ∀ z ∈ U, HasDerivAt φ (φ' z) z)
    (hmono : ∀ z ∈ U, ∀ w ∈ U, |z - a| < |w - a| → |φ' z| < |φ' w|)
    (hx₀U : x₀ ∈ U) (hx₁U : x₁ ∈ U) (hx₀a : x₀ ≠ a) (hx₁a : x₁ ≠ a) (hx₀₁ : x₀ ≠ x₁) :
    (∀ n, secantIter φ x₀ x₁ n ∈ U ∧ secantIter φ x₀ x₁ n ≠ a) ∧
      Tendsto (fun n ↦ secantIter φ x₀ x₁ (n + 1) - secantIter φ x₀ x₁ n) atTop (𝓝 0) ∧
      (∀ n, |dividedDiff φ (secantIter φ x₀ x₁ (n + 1)) (secantIter φ x₀ x₁ n)| <
        max |φ' x₀| |φ' x₁|) ∧
      Tendsto (fun n ↦ φ (secantIter φ x₀ x₁ n)) atTop (𝓝 0) ∧
      Tendsto (secantIter φ x₀ x₁) atTop (𝓝 a) := by
  obtain ⟨hmem, _, hdd, hstep, hφ0, htend⟩ :=
    secantIter_global_convergence_of_oneSided_abs_deriv_strictMono hU haU hside hφa hderiv hmono
      hx₀U hx₁U hx₀a hx₁a hx₀₁
  exact ⟨hmem, hstep, hdd, hφ0, htend⟩

/-- Nonsmooth chord-ratio relaxation of one-step secant contraction: without assuming
differentiability of `φ`, if every ordered pair `z, w ∈ U` with `0 < |z - a| < |w - a|` satisfies
`0 < dividedDiff φ a z / dividedDiff φ z w < 1` (same sign and strictly increasing chord
magnitude away from `a`), then `secantStep φ y x` contracts strictly toward `a` inside `U \ {a}`
for all distinct `x, y ∈ U \ {a}`. -/
theorem secant_contraction_of_nonsmooth_chord_ratio
    {U : Set ℝ} {φ : ℝ → ℝ} {a x y : ℝ}
    (hU : Convex ℝ U) (haU : a ∈ U) (hside : (∀ t ∈ U, a ≤ t) ∨ (∀ t ∈ U, t ≤ a))
    (hφa : φ a = 0) (hxU : x ∈ U) (hyU : y ∈ U) (hxa : x ≠ a) (hya : y ≠ a) (hxy : x ≠ y)
    (hchord : ∀ z ∈ U, ∀ w ∈ U, 0 < |z - a| → |z - a| < |w - a| →
      0 < dividedDiff φ a z / dividedDiff φ z w ∧ dividedDiff φ a z / dividedDiff φ z w < 1) :
    (0 < (secantStep φ y x - a) / (x - a) ∧ (secantStep φ y x - a) / (x - a) < 1) ∧
      (secantStep φ y x ∈ U ∧ secantStep φ y x ≠ a) ∧
      |secantStep φ y x - a| < min |x - a| |y - a| :=
  secantStep_contraction_of_chord_ratio hU haU hside hφa hxU hyU hxa hya hxy hchord

/-- Global monotone convergence of `secantIter φ x₀ x₁` under the second-derivative sufficient
condition `0 < φ'' z * φ z` on `U \ {a}` for a convex one-sided neighborhood `U` of a root `a`
of `φ`. -/
theorem secant_convergence_of_second_deriv_mul_pos
    {U : Set ℝ} {φ φ' φ'' : ℝ → ℝ} {a x₀ x₁ : ℝ}
    (hU : Convex ℝ U) (haU : a ∈ U) (hside : (∀ z ∈ U, a ≤ z) ∨ (∀ z ∈ U, z ≤ a))
    (hφa : φ a = 0) (hderiv1 : ∀ z ∈ U, HasDerivAt φ (φ' z) z)
    (hderiv2 : ∀ z ∈ U, HasDerivAt φ' (φ'' z) z) (hpos : ∀ z ∈ U, z ≠ a → 0 < φ'' z * φ z)
    (hx₀U : x₀ ∈ U) (hx₁U : x₁ ∈ U) (hx₀a : x₀ ≠ a) (hx₁a : x₁ ≠ a) (hx₀₁ : x₀ ≠ x₁) :
    (∀ n, secantIter φ x₀ x₁ n ∈ U ∧ secantIter φ x₀ x₁ n ≠ a) ∧
      (∀ n, |secantIter φ x₀ x₁ (n + 2) - a| <
        min |secantIter φ x₀ x₁ (n + 1) - a| |secantIter φ x₀ x₁ n - a|) ∧
      (∀ n, |dividedDiff φ (secantIter φ x₀ x₁ (n + 1)) (secantIter φ x₀ x₁ n)| <
        max |φ' x₀| |φ' x₁|) ∧
      Tendsto (fun n ↦ secantIter φ x₀ x₁ (n + 1) - secantIter φ x₀ x₁ n) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ φ (secantIter φ x₀ x₁ n)) atTop (𝓝 0) ∧
      Tendsto (secantIter φ x₀ x₁) atTop (𝓝 a) :=
  secantIter_global_convergence_of_second_deriv_mul_pos hU haU hside hφa hderiv1 hderiv2 hpos
    hx₀U hx₁U hx₀a hx₁a hx₀₁

end GlobalConvergence

section PowerRootLinearRate

/-! ### Higher-order power roots `φ(x) = x ^ m` (`m ≥ 2`) -/

/-- For every integer `m ≥ 2`, the power function `φ(x) = x ^ m` on `U = [0, ∞)` satisfies all
one-sided global convergence hypotheses at its root `a = 0`: `U` is convex and one-sided,
`φ 0 = 0`, `φ` has derivative `m * x ^ (m - 1)` on `U`, and `|m * x ^ (m - 1)|` is strictly
increasing in `|x - 0|` on `U`. -/
theorem rem_power_root_satisfies_global_assumptions {m : ℕ} (hm : 2 ≤ m) :
    Convex ℝ (Ici (0 : ℝ)) ∧ (0 : ℝ) ∈ Ici (0 : ℝ) ∧
      ((∀ z ∈ Ici (0 : ℝ), (0 : ℝ) ≤ z) ∨ (∀ z ∈ Ici (0 : ℝ), z ≤ (0 : ℝ))) ∧
      (fun x : ℝ ↦ x ^ m) 0 = 0 ∧
      (∀ z ∈ Ici (0 : ℝ), HasDerivAt (fun x : ℝ ↦ x ^ m) ((m : ℝ) * z ^ (m - 1)) z) ∧
      (∀ z ∈ Ici (0 : ℝ), ∀ w ∈ Ici (0 : ℝ), |z - 0| < |w - 0| →
        |(m : ℝ) * z ^ (m - 1)| < |(m : ℝ) * w ^ (m - 1)|) := by
  refine ⟨convex_Ici 0, self_mem_Ici, Or.inl fun _ hz ↦ hz, zero_pow (by omega : m ≠ 0),
    fun z _ ↦ hasDerivAt_pow m z, fun z hz w hw hzw ↦ ?_⟩
  have hlt : z < w := by rwa [sub_zero, sub_zero, abs_of_nonneg hz, abs_of_nonneg hw] at hzw
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  rw [abs_of_nonneg (mul_nonneg hm_pos.le (pow_nonneg hz _)),
    abs_of_nonneg (mul_nonneg hm_pos.le (pow_nonneg hw _))]
  exact mul_lt_mul_of_pos_left (pow_left_strictMonoOn₀ (by omega : m - 1 ≠ 0) hz hw hlt) hm_pos

/-- Linear convergence rate for the higher-order power root `φ(x) = x ^ m` (`m ≥ 2`): for any
distinct positive initial points `x₀, x₁ > 0`, the secant iterates remain positive, decrease
monotonically to `0`, and converge linearly with exact asymptotic ratio
`λ = secantPowerRate m ∈ (0, 1)`, the unique nonnegative root of `λ ^ m + λ ^ (m - 1) = 1`. -/
theorem rem_power_root_linear_rate {m : ℕ} (hm : 2 ≤ m) {x₀ x₁ : ℝ}
    (hx₀ : 0 < x₀) (hx₁ : 0 < x₁) (hx₀₁ : x₀ ≠ x₁) :
    secantPowerRate m ∈ Ioo (0 : ℝ) 1 ∧
      secantPowerRate m ^ m + secantPowerRate m ^ (m - 1) = 1 ∧
      (∀ r : ℝ, 0 ≤ r → r ^ m + r ^ (m - 1) = 1 → r = secantPowerRate m) ∧
      (∀ n, 0 < secantIter (fun x : ℝ ↦ x ^ m) x₀ x₁ n) ∧
      (∀ n, secantIter (fun x : ℝ ↦ x ^ m) x₀ x₁ (n + 2) <
        min (secantIter (fun x : ℝ ↦ x ^ m) x₀ x₁ (n + 1))
          (secantIter (fun x : ℝ ↦ x ^ m) x₀ x₁ n)) ∧
      Tendsto (secantIter (fun x : ℝ ↦ x ^ m) x₀ x₁) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ secantIter (fun x : ℝ ↦ x ^ m) x₀ x₁ (n + 1) /
        secantIter (fun x : ℝ ↦ x ^ m) x₀ x₁ n) atTop (𝓝 (secantPowerRate m)) := by
  obtain ⟨hpos, hdec, htend, hratio⟩ := secantIter_pow_linear_convergence hm hx₀ hx₁ hx₀₁
  exact ⟨secantPowerRate_mem_Ioo hm, secantPowerRate_spec hm,
    fun r hr heq ↦ secantPowerRate_unique hm hr heq, hpos, hdec, htend, hratio⟩

end PowerRootLinearRate

section LocalConvergence

/-! ### Local `C²` superlinear convergence of golden-ratio order -/

/-- Exact shifted error recursion for `ε n = secantIter φ x₀ x₁ n - a` around a point `a`. -/
theorem secant_error_recursion_eq (φ : ℝ → ℝ) (a x₀ x₁ : ℝ) (n : ℕ) :
    secantIter φ x₀ x₁ (n + 2) - a =
      (secantIter φ x₀ x₁ (n + 1) - a) -
        φ (a + (secantIter φ x₀ x₁ (n + 1) - a)) *
          ((secantIter φ x₀ x₁ (n + 1) - a) - (secantIter φ x₀ x₁ n - a)) /
          (φ (a + (secantIter φ x₀ x₁ (n + 1) - a)) - φ (a + (secantIter φ x₀ x₁ n - a))) := by
  have h0 : a + (secantIter φ x₀ x₁ n - a) = secantIter φ x₀ x₁ n := by ring
  have h1 : a + (secantIter φ x₀ x₁ (n + 1) - a) = secantIter φ x₀ x₁ (n + 1) := by ring
  rw [secantIter_add_two, ← h0, ← h1]
  simpa only [add_sub_cancel_left] using
    secantStep_add_sub φ a (secantIter φ x₀ x₁ n - a) (secantIter φ x₀ x₁ (n + 1) - a)

/-- Explicit radical expressions `Real.goldenRatio = (1 + √5) / 2` and
`Real.goldenRatio - 1 = (√5 - 1) / 2` appearing in the local secant error estimate. -/
theorem goldenRatio_sub_one_eq :
    Real.goldenRatio = (1 + Real.sqrt 5) / 2 ∧
      Real.goldenRatio - 1 = (Real.sqrt 5 - 1) / 2 := by
  refine ⟨rfl, ?_⟩
  rw [Real.goldenRatio]
  ring

/-- Asymptotic error constant for any convergent non-terminating secant trajectory at a simple
root `φ a = 0`, `φ' a ≠ 0` with `HasDerivAt φ' (φ'' a) a`:
`(x_{n+2} - a) / ((x_{n+1} - a) * (x_n - a)) → φ'' a / (2 * φ' a)`. -/
theorem secant_local_asymptotic_const {φ φ' φ'' : ℝ → ℝ} {a x₀ x₁ : ℝ}
    (hφa : φ a = 0) (hφ'a : φ' a ≠ 0) (hderiv1 : ∀ᶠ x in 𝓝 a, HasDerivAt φ (φ' x) x)
    (hderiv2 : HasDerivAt φ' (φ'' a) a) (htend : Tendsto (secantIter φ x₀ x₁) atTop (𝓝 a))
    (hne_a : ∀ n, secantIter φ x₀ x₁ n ≠ a)
    (hne_step : ∀ n, secantIter φ x₀ x₁ (n + 1) ≠ secantIter φ x₀ x₁ n) :
    Tendsto (fun n ↦ (secantIter φ x₀ x₁ (n + 2) - a) /
      ((secantIter φ x₀ x₁ (n + 1) - a) * (secantIter φ x₀ x₁ n - a)))
      atTop (𝓝 (φ'' a / (2 * φ' a))) :=
  (tendsto_secantIter_goldenRatio_of_tendsto hφa hφ'a hderiv1 hderiv2 htend hne_a hne_step).1

/-- Local convergence and golden-ratio superlinear convergence rate at a simple root `φ a = 0`
with `φ' a ≠ 0`, `φ'' a ≠ 0`, `∀ᶠ x in 𝓝 a, HasDerivAt φ (φ' x) x`, and `HasDerivAt φ' (φ'' a) a`:
there exists `δ > 0` such that for all distinct `x₀, x₁ ∈ Metric.ball a δ`, `secantIter φ x₀ x₁`
stays in `Metric.ball a δ` and converges to `a`, and for any non-terminating trajectory
(`∀ n, secantIter φ x₀ x₁ n ≠ a`, which automatically keeps consecutive iterates distinct) the
product quotient converges to `φ'' a / (2 * φ' a)` while
`|x_{n+1} - a| / |x_n - a| ^ Real.goldenRatio → |φ'' a / (2 * φ' a)| ^ (Real.goldenRatio - 1)`. -/
theorem secant_local_golden_ratio_convergence {φ φ' φ'' : ℝ → ℝ} {a : ℝ}
    (hφa : φ a = 0) (hφ'a : φ' a ≠ 0) (hφ''a : φ'' a ≠ 0)
    (hderiv1 : ∀ᶠ x in 𝓝 a, HasDerivAt φ (φ' x) x) (hderiv2 : HasDerivAt φ' (φ'' a) a) :
    ∃ δ > 0, ∀ x₀ ∈ Metric.ball a δ, ∀ x₁ ∈ Metric.ball a δ, x₀ ≠ x₁ →
      (∀ n, secantIter φ x₀ x₁ n ∈ Metric.ball a δ) ∧
      Tendsto (secantIter φ x₀ x₁) atTop (𝓝 a) ∧
      ((∀ n, secantIter φ x₀ x₁ n ≠ a) →
        Tendsto (fun n ↦ (secantIter φ x₀ x₁ (n + 2) - a) /
          ((secantIter φ x₀ x₁ (n + 1) - a) * (secantIter φ x₀ x₁ n - a)))
          atTop (𝓝 (φ'' a / (2 * φ' a))) ∧
        Tendsto (fun n ↦ |secantIter φ x₀ x₁ (n + 1) - a| /
          |secantIter φ x₀ x₁ n - a| ^ Real.goldenRatio)
          atTop (𝓝 (|φ'' a / (2 * φ' a)| ^ (Real.goldenRatio - 1)))) := by
  obtain ⟨δ, hδ, hball⟩ :=
    exists_ball_secantIter_tendsto_and_goldenRatio hφa hφ'a hderiv1 hderiv2
  refine ⟨δ, hδ, fun x₀ hx₀ x₁ hx₁ hx₀₁ ↦ ?_⟩
  obtain ⟨hmem, htend, hgold⟩ := hball x₀ hx₀ x₁ hx₁ hx₀₁
  refine ⟨hmem, htend, fun hne_a ↦ ?_⟩
  obtain ⟨hconst, hrate⟩ := hgold hne_a
  exact ⟨hconst, hrate hφ''a⟩

end LocalConvergence

section SecantVsNewton

/-! ### Comparison with one-dimensional Newton's method -/

/-- Global monotone convergence of one-dimensional Newton's method `(newtonStep1D φ φ')^[n] x₀`
under the exact same one-sided strict monotonicity assumptions on `|φ'|` as the secant method:
every non-root point `x ∈ U \ {a}` contracts strictly toward `a` inside `U` with
`0 < (newtonStep1D φ φ' x - a) / (x - a) < 1`, and for every `x₀ ∈ U` the iterates remain in `U`,
their distances to `a` are antitone (strictly decreasing when `x₀ ≠ a`), and they converge to
`a`. -/
theorem rem_newton_global_convergence
    {U : Set ℝ} {φ φ' : ℝ → ℝ} {a : ℝ}
    (hU : Convex ℝ U) (haU : a ∈ U) (hside : (∀ z ∈ U, a ≤ z) ∨ (∀ z ∈ U, z ≤ a))
    (hφa : φ a = 0) (hderiv : ∀ z ∈ U, HasDerivAt φ (φ' z) z)
    (hmono : ∀ z ∈ U, ∀ w ∈ U, |z - a| < |w - a| → |φ' z| < |φ' w|) :
    (∀ x ∈ U, x ≠ a →
      (0 < (newtonStep1D φ φ' x - a) / (x - a) ∧ (newtonStep1D φ φ' x - a) / (x - a) < 1) ∧
        newtonStep1D φ φ' x ∈ U ∧ |newtonStep1D φ φ' x - a| < |x - a|) ∧
    (∀ x₀ ∈ U,
      (∀ n, (newtonStep1D φ φ')^[n] x₀ ∈ U) ∧
      Antitone (fun n ↦ |(newtonStep1D φ φ')^[n] x₀ - a|) ∧
      (x₀ ≠ a → StrictAnti (fun n ↦ |(newtonStep1D φ φ')^[n] x₀ - a|)) ∧
      Tendsto (fun n ↦ (newtonStep1D φ φ')^[n] x₀) atTop (𝓝 a)) := by
  have hstep : ∀ x ∈ U, x ≠ a →
      (0 < (newtonStep1D φ φ' x - a) / (x - a) ∧ (newtonStep1D φ φ' x - a) / (x - a) < 1) ∧
        (newtonStep1D φ φ' x ∈ U ∧ newtonStep1D φ φ' x ≠ a) ∧
        |newtonStep1D φ φ' x - a| < |x - a| := fun x hxU hxa ↦
    newtonStep1D_contraction_of_oneSided_abs_deriv_strictMono hU haU hside hφa hderiv hmono
      hxU hxa
  refine ⟨fun x hxU hxa ↦ ?_, fun x₀ hx₀U ↦ ?_⟩
  · obtain ⟨hratio, ⟨hmem, _⟩, hdist⟩ := hstep x hxU hxa
    exact ⟨hratio, hmem, hdist⟩
  · have htend := newtonIter_global_convergence_of_oneSided_abs_deriv_strictMono
      hU haU hside hφa hderiv hmono hx₀U
    by_cases hx₀a : x₀ = a
    · subst hx₀a
      have hfix : ∀ n, (newtonStep1D φ φ')^[n] x₀ = x₀ := fun n ↦
        Function.iterate_fixed (newtonStep1D_of_eq_zero hφa) n
      refine ⟨fun n ↦ by simpa [hfix n] using hx₀U,
        fun m n _ ↦ by simp [hfix m, hfix n], fun hne ↦ absurd rfl hne, htend⟩
    · have hinv : ∀ n, (newtonStep1D φ φ')^[n] x₀ ∈ U ∧ (newtonStep1D φ φ')^[n] x₀ ≠ a :=
        fun n ↦ by
          induction n with
          | zero => exact ⟨hx₀U, hx₀a⟩
          | succ n ih =>
              simpa [Function.iterate_succ_apply'] using (hstep _ ih.1 ih.2).2.1
      have hstrict : StrictAnti (fun n ↦ |(newtonStep1D φ φ')^[n] x₀ - a|) :=
        strictAnti_nat_of_succ_lt fun n ↦ by
          simpa [Function.iterate_succ_apply'] using (hstep _ (hinv n).1 (hinv n).2).2.2
      exact ⟨fun n ↦ (hinv n).1, hstrict.antitone, fun _ ↦ hstrict, htend⟩

/-- Effective convergence order comparison between two secant steps and one Newton step:
`Real.goldenRatio ^ 2 = (3 + √5) / 2 > 2.61 > 2`. -/
theorem rem_effective_order_comparison :
    Real.goldenRatio ^ 2 = (3 + Real.sqrt 5) / 2 ∧
      (2.61 : ℝ) < Real.goldenRatio ^ 2 ∧
      (2 : ℝ) < Real.goldenRatio ^ 2 := by
  have hsq : Real.goldenRatio ^ 2 = (3 + Real.sqrt 5) / 2 := by
    rw [Real.goldenRatio_sq, Real.goldenRatio]
    ring
  have hsqrt5 : (2.22 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hgt : (2.61 : ℝ) < Real.goldenRatio ^ 2 := by linarith
  exact ⟨hsq, hgt, by linarith⟩

end SecantVsNewton

section ChordErratumCounterexample

/-- **Counterexample to the unguarded signed chord inequality for decreasing `φ`.**
The smooth decreasing function `φ(t) = -t^3` on `U = [0, ∞)` with root `a = 0` satisfies every
hypothesis of `lem_secant_convergence_global_step` (`|φ'(t)| = 3 t^2` is strictly increasing away
from `0`), yet at `x = 1 / 2`, `y = 1` we have `0 < |x - 0| < |y - 0|` and
`0 < Δ(0, x) / Δ(x, y) < 1`, whereas the printed inequality `Δ(x, 0) < Δ(x, y)` fails (`-1 / 4 >
-7 / 4`). -/
theorem lem_secant_convergence_global_decreasing_chord_counterexample :
    let φ : ℝ → ℝ := fun t ↦ -t ^ 3
    let φ' : ℝ → ℝ := fun t ↦ -3 * t ^ 2
    Convex ℝ (Ici (0 : ℝ)) ∧ (0 : ℝ) ∈ Ici (0 : ℝ) ∧
      ((∀ z ∈ Ici (0 : ℝ), (0 : ℝ) ≤ z) ∨ (∀ z ∈ Ici (0 : ℝ), z ≤ (0 : ℝ))) ∧
      φ 0 = 0 ∧ (∀ z ∈ Ici (0 : ℝ), HasDerivAt φ (φ' z) z) ∧
      (∀ z ∈ Ici (0 : ℝ), ∀ w ∈ Ici (0 : ℝ), |z - 0| < |w - 0| → |φ' z| < |φ' w|) ∧
      (0 < |(1 / 2 : ℝ) - 0| ∧ |(1 / 2 : ℝ) - 0| < |(1 : ℝ) - 0|) ∧
      (0 < Optimization.dividedDiff φ 0 (1 / 2) / Optimization.dividedDiff φ (1 / 2) 1 ∧
        Optimization.dividedDiff φ 0 (1 / 2) / Optimization.dividedDiff φ (1 / 2) 1 < 1) ∧
      ¬ (Optimization.dividedDiff φ (1 / 2) 0 < Optimization.dividedDiff φ (1 / 2) 1) := by
  intro φ φ'
  refine ⟨convex_Ici 0, self_mem_Ici, Or.inl fun _ hz ↦ hz, by simp [φ],
    fun z _ ↦ ?_, fun z hz w hw hzw ↦ ?_, by norm_num, ?_, ?_⟩
  · simpa [φ, φ', neg_mul] using (hasDerivAt_pow 3 z).fun_neg
  · have hz0 : 0 ≤ z := hz
    have hw0 : 0 ≤ w := hw
    have hlt : z < w := by rwa [sub_zero, sub_zero, abs_of_nonneg hz0, abs_of_nonneg hw0] at hzw
    rw [show |φ' z| = 3 * z ^ 2 by dsimp [φ']; rw [abs_of_nonpos (by nlinarith)]; ring,
      show |φ' w| = 3 * w ^ 2 by dsimp [φ']; rw [abs_of_nonpos (by nlinarith)]; ring]
    nlinarith [hz0, hw0]
  · simp only [Optimization.dividedDiff_def, φ]; norm_num
  · simp only [Optimization.dividedDiff_def, φ]; norm_num

end ChordErratumCounterexample

end Papers.«arxiv_2501_18775»
