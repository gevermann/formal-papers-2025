module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuji Watanabe, "The BCS-Bogoliubov gap
   equation with external magnetic field and the first-order phase transition",
   arXiv:2501.12609, https://arxiv.org/abs/2501.12609, DOI:
   https://doi.org/10.1088/1751-8121/ada743. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Even Hyperbolic Power Series and Kernel Bounds

Smooth entire even hyperbolic functions `sinhDivSqrt` ($\sinh(\sqrt{w}) / \sqrt{w}$),
`coshSqrt` ($\cosh(\sqrt{w})$), and the derivative `sinhDivSqrtDeriv` of `sinhDivSqrt`, together
with sharp hyperbolic inequalities up to $1.245$ and monotonicity/sign estimates for the BCS gap
equation kernel with an external magnetic field.

## Main declarations

- `sinhDivSqrt`, `coshSqrt`, `sinhDivSqrtDeriv`:
  the entire power series $\sum_{n=0}^{\infty} w^n / (2n+1)!$,
  $\sum_{n=0}^{\infty} w^n / (2n)!$, and $\sum_{n=0}^{\infty} (n+1) w^n / (2n+3)!$ (with `_def`
  equations and summability lemmas).
- `hasFPowerSeriesOnBall_sinhDivSqrt`,
  `hasFPowerSeriesOnBall_coshSqrt`,
  `hasFPowerSeriesOnBall_sinhDivSqrtDeriv`,
  `contDiff_sinhDivSqrt`, `contDiff_coshSqrt`,
  `contDiff_sinhDivSqrtDeriv`:
  global analyticity and $C^\infty$ smoothness on all of $\mathbb{R}$.
- `coshSqrt_sq`, `mul_sinhDivSqrt_sq`,
  `sinh_div_eq_sinhDivSqrt_sq`, `tanh_half_div_eq_sinhDivSqrt`:
  identifications with `Real.cosh`, `Real.sinh`, and `Real.tanh`.
- `hasDerivAt_coshSqrt`, `hasDerivAt_sinhDivSqrt`,
  `two_mul_mul_sinhDivSqrtDeriv_add`,
  `coshSqrt_sq_sub_mul_sinhDivSqrt_sq`:
  global derivatives and the hyperbolic identity $\coshSqrt(w)^2 - w \sinhDivSqrt(w)^2 = 1$.
- `cosh_lt_two_of_abs_le_1245`, `mul_sinh_lt_two_of_le_1245`:
  sharp hyperbolic bounds for $|x| \le 1.245$.
- `hyperbolic_denom_deriv_pos_of_pos`,
  `hyperbolic_denom_deriv_nonneg`,
  `hasDerivAt_sinhDivSqrt_div_coshSqrt_add`,
  `deriv_sinhDivSqrt_div_coshSqrt_add_neg`,
  `strictAntiOn_sinhDivSqrt_div_coshSqrt_add`,
  `one_add_cosh_sub_two_sinhDivSqrt_nonneg`,
  `tempFactor_pos`,
  `tendsto_sinhDivSqrt_div_coshSqrt_add_atTop`:
  kernel derivative signs, strict monotonicity on $[0, \infty)$, temperature-derivative positivity,
  and decay at infinity.

## Source correspondence

* `shuji-watanabe.TEX` (`arXiv:2501.12609`):
  - Eq. `\label{eqn:tau-one}`: `tanh_half_div_eq_sinhDivSqrt`.
  - Remark `\label{rmk:domaind}` & Lemma `\label{lm:properties of F}`(2):
    `cosh_lt_two_of_abs_le_1245`,
    `hyperbolic_denom_deriv_pos_of_pos`,
    `hyperbolic_denom_deriv_nonneg`,
    `deriv_sinhDivSqrt_div_coshSqrt_add_neg`,
    `strictAntiOn_sinhDivSqrt_div_coshSqrt_add`.
  - Proposition `\label{prp:f}`(3): `mul_sinh_lt_two_of_le_1245`,
    `one_add_cosh_sub_two_sinhDivSqrt_nonneg`,
    `tempFactor_pos`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_12609

open scoped Nat

/-! ### Smooth entire even hyperbolic functions -/

/-- The smooth even extension of $u \mapsto \sinh u / u$ evaluated at $w = u^2$, given by the
entire power series $\sum_{n=0}^{\infty} w^n / (2n + 1)!$. -/
noncomputable def sinhDivSqrt (w : ℝ) : ℝ :=
  ∑' n : ℕ, w ^ n / ((2 * n + 1)! : ℝ)

/-- Definitional expansion of `sinhDivSqrt` as a power series. -/
theorem sinhDivSqrt_def (w : ℝ) :
    sinhDivSqrt w = ∑' n : ℕ, w ^ n / ((2 * n + 1)! : ℝ) :=
  (rfl)

/-- The smooth even extension of $u \mapsto \cosh u$ evaluated at $w = u^2$, given by the entire
power series $\sum_{n=0}^{\infty} w^n / (2n)!$. -/
noncomputable def coshSqrt (w : ℝ) : ℝ :=
  ∑' n : ℕ, w ^ n / ((2 * n)! : ℝ)

/-- Definitional expansion of `coshSqrt` as a power series. -/
theorem coshSqrt_def (w : ℝ) :
    coshSqrt w = ∑' n : ℕ, w ^ n / ((2 * n)! : ℝ) :=
  (rfl)

/-- The derivative of `sinhDivSqrt`, given by the entire power series
$\sum_{n=0}^{\infty} (n + 1) w^n / (2n + 3)!$. -/
noncomputable def sinhDivSqrtDeriv (w : ℝ) : ℝ :=
  ∑' n : ℕ, ((n + 1 : ℝ) * w ^ n) / ((2 * n + 3)! : ℝ)

/-- Definitional expansion of `sinhDivSqrtDeriv` as a power series. -/
theorem sinhDivSqrtDeriv_def (w : ℝ) :
    sinhDivSqrtDeriv w = ∑' n : ℕ, ((n + 1 : ℝ) * w ^ n) / ((2 * n + 3)! : ℝ) :=
  (rfl)

private lemma inv_two_mul_add_one_factorial_le (n : ℕ) :
    |((2 * n + 1)! : ℝ)⁻¹| ≤ (n ! : ℝ)⁻¹ := by
  rw [abs_of_nonneg (by positivity)]
  have hle : (n ! : ℝ) ≤ ((2 * n + 1)! : ℝ) := by exact_mod_cast Nat.factorial_le (by omega)
  exact inv_anti₀ (by positivity) hle

private lemma inv_two_mul_factorial_le (n : ℕ) :
    |((2 * n)! : ℝ)⁻¹| ≤ (n ! : ℝ)⁻¹ := by
  rw [abs_of_nonneg (by positivity)]
  have hle : (n ! : ℝ) ≤ ((2 * n)! : ℝ) := by exact_mod_cast Nat.factorial_le (by omega)
  exact inv_anti₀ (by positivity) hle

private lemma succ_div_two_mul_add_three_factorial_le (n : ℕ) :
    |(n + 1 : ℝ) / ((2 * n + 3)! : ℝ)| ≤ (n ! : ℝ)⁻¹ := by
  rw [abs_of_nonneg (by positivity)]
  have h1 : (n + 1) * n ! ≤ (2 * n + 3)! := by
    rw [← Nat.factorial_succ]
    exact Nat.factorial_le (by omega)
  have h1r : ((n + 1 : ℝ) * (n ! : ℝ)) ≤ ((2 * n + 3)! : ℝ) := by
    exact_mod_cast h1
  rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
  exact h1r

private lemma summable_scalarSeries_of_abs_le (c : ℕ → ℝ) (hc : ∀ n, |c n| ≤ (n ! : ℝ)⁻¹)
    (w : ℝ) : Summable fun n : ℕ ↦ c n * w ^ n := by
  refine Summable.of_norm_bounded (Real.summable_pow_div_factorial |w|) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right (hc n) (pow_nonneg (abs_nonneg w) n)

private lemma radius_ofScalars_eq_top_of_abs_le (c : ℕ → ℝ) (hc : ∀ n, |c n| ≤ (n ! : ℝ)⁻¹) :
    (FormalMultilinearSeries.ofScalars ℝ c).radius = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
  refine FormalMultilinearSeries.le_radius_of_summable _ ?_
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    (Real.summable_pow_div_factorial (r : ℝ))
  rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right (hc n) (pow_nonneg r.coe_nonneg n)

private lemma hasFPowerSeriesOnBall_of_abs_le {f : ℝ → ℝ} (c : ℕ → ℝ)
    (hc : ∀ n, |c n| ≤ (n ! : ℝ)⁻¹) (hf : ∀ w, f w = ∑' n : ℕ, c n * w ^ n) :
    HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℝ c) 0 ⊤ := by
  set p := FormalMultilinearSeries.ofScalars ℝ c
  have hrad : p.radius = ⊤ := radius_ofScalars_eq_top_of_abs_le c hc
  have hsum_eq : p.sum = f := by
    ext w
    rw [hf w]
    change (∑' n : ℕ, p n fun _ ↦ w) = ∑' n : ℕ, c n * w ^ n
    refine tsum_congr fun n ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  have hp := p.hasFPowerSeriesOnBall (by rw [hrad]; exact WithTop.top_pos)
  rwa [hsum_eq, hrad] at hp

private lemma hasDerivAt_ofScalars_of_abs_le {f f' : ℝ → ℝ} (c : ℕ → ℝ)
    (hc : ∀ n, |c n| ≤ (n ! : ℝ)⁻¹) (hf : ∀ w, f w = ∑' n : ℕ, c n * w ^ n)
    (hf' : ∀ w, f' w = ∑' n : ℕ, ((n + 1 : ℝ) * c (n + 1)) * w ^ n) (w : ℝ) :
    HasDerivAt f (f' w) w := by
  set p := FormalMultilinearSeries.ofScalars ℝ c
  have hrad : p.radius = ⊤ := radius_ofScalars_eq_top_of_abs_le c hc
  have hsum_eq : p.sum = f := by
    ext u
    rw [hf u]
    change (∑' n : ℕ, p n fun _ ↦ u) = ∑' n : ℕ, c n * u ^ n
    refine tsum_congr fun n ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  have hfd : HasFDerivAt f (p.derivSeries.sum w) w := by
    rw [← hsum_eq]
    exact p.hasFDerivAt_sum (by rw [hrad]; exact eNorm_lt_top)
  have hderiv : HasDerivAt f ((p.derivSeries.sum w) 1) w := hfd.hasDerivAt
  have heval : (p.derivSeries.sum w) 1 = f' w := by
    have hmem : w ∈ Metric.eball (0 : ℝ) p.derivSeries.radius := by
      rw [Metric.mem_eball, edist_zero_right]
      exact lt_of_lt_of_le eNorm_lt_top (hrad ▸ p.radius_le_radius_derivSeries)
    have hs := (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).hasSum (p.derivSeries.hasSum hmem)
    rw [hf' w]
    refine hs.tsum_eq.symm.trans ?_
    refine tsum_congr fun n ↦ ?_
    dsimp only [p]
    simp only [ContinuousLinearMap.apply_apply, FormalMultilinearSeries.apply_eq_pow_smul_coeff,
      smul_apply, FormalMultilinearSeries.derivSeries_coeff_one,
      FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, nsmul_eq_mul]
    push_cast
    ring
  rwa [heval] at hderiv

/-- The power series defining `sinhDivSqrt` is summable at every real number. -/
theorem summable_sinhDivSqrt (w : ℝ) : Summable fun n : ℕ ↦ w ^ n / ((2 * n + 1)! : ℝ) := by
  simpa [div_eq_inv_mul] using
    summable_scalarSeries_of_abs_le _ inv_two_mul_add_one_factorial_le w

/-- The power series defining `coshSqrt` is summable at every real number. -/
theorem summable_coshSqrt (w : ℝ) : Summable fun n : ℕ ↦ w ^ n / ((2 * n)! : ℝ) := by
  simpa [div_eq_inv_mul] using
    summable_scalarSeries_of_abs_le _ inv_two_mul_factorial_le w

/-- The power series defining `sinhDivSqrtDeriv` is summable at every real number. -/
theorem summable_sinhDivSqrtDeriv (w : ℝ) :
    Summable fun n : ℕ ↦ ((n + 1 : ℝ) * w ^ n) / ((2 * n + 3)! : ℝ) := by
  simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
    summable_scalarSeries_of_abs_le _ succ_div_two_mul_add_three_factorial_le w

/-- `sinhDivSqrt` has a global power series expansion about `0` with infinite radius. -/
theorem hasFPowerSeriesOnBall_sinhDivSqrt :
    HasFPowerSeriesOnBall sinhDivSqrt
      (FormalMultilinearSeries.ofScalars ℝ fun n : ℕ ↦ ((2 * n + 1)! : ℝ)⁻¹) 0 ⊤ :=
  hasFPowerSeriesOnBall_of_abs_le _ inv_two_mul_add_one_factorial_le fun w ↦ by
    simp [sinhDivSqrt_def, div_eq_inv_mul]

/-- `coshSqrt` has a global power series expansion about `0` with infinite radius. -/
theorem hasFPowerSeriesOnBall_coshSqrt :
    HasFPowerSeriesOnBall coshSqrt
      (FormalMultilinearSeries.ofScalars ℝ fun n : ℕ ↦ ((2 * n)! : ℝ)⁻¹) 0 ⊤ :=
  hasFPowerSeriesOnBall_of_abs_le _ inv_two_mul_factorial_le fun w ↦ by
    simp [coshSqrt_def, div_eq_inv_mul]

/-- `sinhDivSqrtDeriv` has a global power series expansion about `0` with infinite radius. -/
theorem hasFPowerSeriesOnBall_sinhDivSqrtDeriv :
    HasFPowerSeriesOnBall sinhDivSqrtDeriv
      (FormalMultilinearSeries.ofScalars ℝ fun n : ℕ ↦ (n + 1 : ℝ) / ((2 * n + 3)! : ℝ)) 0 ⊤ :=
  hasFPowerSeriesOnBall_of_abs_le _ succ_div_two_mul_add_three_factorial_le fun w ↦ by
    rw [sinhDivSqrtDeriv_def]
    refine tsum_congr fun n ↦ ?_
    ring

/-- `sinhDivSqrt` is real-analytic everywhere on `ℝ`. -/
@[fun_prop]
theorem analyticOnNhd_sinhDivSqrt : AnalyticOnNhd ℝ sinhDivSqrt Set.univ := by
  simpa using hasFPowerSeriesOnBall_sinhDivSqrt.analyticOnNhd

/-- `coshSqrt` is real-analytic everywhere on `ℝ`. -/
@[fun_prop]
theorem analyticOnNhd_coshSqrt : AnalyticOnNhd ℝ coshSqrt Set.univ := by
  simpa using hasFPowerSeriesOnBall_coshSqrt.analyticOnNhd

/-- `sinhDivSqrtDeriv` is real-analytic everywhere on `ℝ`. -/
@[fun_prop]
theorem analyticOnNhd_sinhDivSqrtDeriv : AnalyticOnNhd ℝ sinhDivSqrtDeriv Set.univ := by
  simpa using hasFPowerSeriesOnBall_sinhDivSqrtDeriv.analyticOnNhd

/-- `sinhDivSqrt` is smooth (`C^n` for every `n : WithTop ℕ∞`, including `∞` and `ω`) on `ℝ`. -/
@[fun_prop]
theorem contDiff_sinhDivSqrt {n : WithTop ℕ∞} : ContDiff ℝ n sinhDivSqrt :=
  analyticOnNhd_sinhDivSqrt.contDiff

/-- `coshSqrt` is smooth (`C^n` for every `n : WithTop ℕ∞`, including `∞` and `ω`) on `ℝ`. -/
@[fun_prop]
theorem contDiff_coshSqrt {n : WithTop ℕ∞} : ContDiff ℝ n coshSqrt :=
  analyticOnNhd_coshSqrt.contDiff

/-- `sinhDivSqrtDeriv` is smooth (`C^n` for every `n : WithTop ℕ∞`, including `∞` and `ω`) on
`ℝ`. -/
@[fun_prop]
theorem contDiff_sinhDivSqrtDeriv {n : WithTop ℕ∞} : ContDiff ℝ n sinhDivSqrtDeriv :=
  analyticOnNhd_sinhDivSqrtDeriv.contDiff

/-- `sinhDivSqrt` is continuous on `ℝ`. -/
@[continuity, fun_prop]
theorem continuous_sinhDivSqrt : Continuous sinhDivSqrt :=
  analyticOnNhd_sinhDivSqrt.continuous

/-- `coshSqrt` is continuous on `ℝ`. -/
@[continuity, fun_prop]
theorem continuous_coshSqrt : Continuous coshSqrt :=
  analyticOnNhd_coshSqrt.continuous

/-- `sinhDivSqrtDeriv` is continuous on `ℝ`. -/
@[continuity, fun_prop]
theorem continuous_sinhDivSqrtDeriv : Continuous sinhDivSqrtDeriv :=
  analyticOnNhd_sinhDivSqrtDeriv.continuous

/-- `sinhDivSqrt` is differentiable everywhere on `ℝ`. -/
@[fun_prop]
theorem differentiable_sinhDivSqrt : Differentiable ℝ sinhDivSqrt :=
  fun w ↦ (analyticOnNhd_sinhDivSqrt w (Set.mem_univ w)).differentiableAt

/-- `coshSqrt` is differentiable everywhere on `ℝ`. -/
@[fun_prop]
theorem differentiable_coshSqrt : Differentiable ℝ coshSqrt :=
  fun w ↦ (analyticOnNhd_coshSqrt w (Set.mem_univ w)).differentiableAt

/-- `sinhDivSqrtDeriv` is differentiable everywhere on `ℝ`. -/
@[fun_prop]
theorem differentiable_sinhDivSqrtDeriv : Differentiable ℝ sinhDivSqrtDeriv :=
  fun w ↦ (analyticOnNhd_sinhDivSqrtDeriv w (Set.mem_univ w)).differentiableAt

/-! ### Values and relations with `Real.sinh` and `Real.cosh` -/

/-- At `0`, `sinhDivSqrt` evaluates to `1`. -/
@[simp]
theorem sinhDivSqrt_zero : sinhDivSqrt 0 = 1 := by
  rw [sinhDivSqrt_def, tsum_eq_single 0]
  · simp
  · intro n hn
    simp [zero_pow hn]

/-- At `0`, `coshSqrt` evaluates to `1`. -/
@[simp]
theorem coshSqrt_zero : coshSqrt 0 = 1 := by
  rw [coshSqrt_def, tsum_eq_single 0]
  · simp
  · intro n hn
    simp [zero_pow hn]

/-- At `0`, `sinhDivSqrtDeriv` evaluates to `1 / 6`. -/
@[simp]
theorem sinhDivSqrtDeriv_zero : sinhDivSqrtDeriv 0 = 1 / 6 := by
  rw [sinhDivSqrtDeriv_def, tsum_eq_single 0]
  · norm_num [Nat.factorial_succ]
  · intro n hn
    simp [zero_pow hn]

/-- For every `u : ℝ`, `coshSqrt (u ^ 2) = Real.cosh u`. -/
theorem coshSqrt_sq (u : ℝ) : coshSqrt (u ^ 2) = Real.cosh u := by
  rw [coshSqrt_def, Real.cosh_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  rw [← pow_mul]

/-- For every `u : ℝ`, `u * sinhDivSqrt (u ^ 2) = Real.sinh u`. -/
theorem mul_sinhDivSqrt_sq (u : ℝ) : u * sinhDivSqrt (u ^ 2) = Real.sinh u := by
  rw [sinhDivSqrt_def, Real.sinh_eq_tsum, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [mul_div_assoc', ← pow_mul, ← pow_succ']

/-- For `u ≠ 0`, `Real.sinh u / u = sinhDivSqrt (u ^ 2)`. -/
theorem sinh_div_eq_sinhDivSqrt_sq {u : ℝ} (hu : u ≠ 0) :
    Real.sinh u / u = sinhDivSqrt (u ^ 2) := by
  rw [← mul_sinhDivSqrt_sq u, mul_div_cancel_left₀ _ hu]

private lemma coshSqrt_neg_sq (u : ℝ) : coshSqrt (-(u ^ 2)) = Real.cos u := by
  rw [coshSqrt_def, Real.cos_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  rw [neg_eq_neg_one_mul, mul_pow, pow_mul, mul_div_assoc]

/-! ### Exact global derivatives and fundamental identity -/

/-- Globally on `ℝ`, the derivative of `coshSqrt` at `w` is `sinhDivSqrt w / 2`. -/
theorem hasDerivAt_coshSqrt (w : ℝ) : HasDerivAt coshSqrt (sinhDivSqrt w / 2) w := by
  refine hasDerivAt_ofScalars_of_abs_le (f := coshSqrt) (f' := fun u ↦ sinhDivSqrt u / 2)
    (fun n : ℕ ↦ ((2 * n)! : ℝ)⁻¹) inv_two_mul_factorial_le (fun u ↦ ?_) (fun u ↦ ?_) w
  · rw [coshSqrt_def]
    refine tsum_congr fun n ↦ ?_
    rw [div_eq_inv_mul]
  · rw [sinhDivSqrt_def, ← tsum_div_const]
    refine tsum_congr fun n ↦ ?_
    have hfac : ((2 * (n + 1))! : ℝ) = (2 * (n + 1 : ℝ)) * ((2 * n + 1)! : ℝ) := by
      have hnat : (2 * (n + 1))! = (2 * n + 2) * (2 * n + 1)! := by
        rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Nat.factorial_succ]
      rw [hnat]
      push_cast
      ring
    rw [hfac]
    have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
    field_simp [hn1]

/-- The derivative function of `coshSqrt` is `w ↦ sinhDivSqrt w / 2`. -/
@[simp]
theorem deriv_coshSqrt (w : ℝ) : deriv coshSqrt w = sinhDivSqrt w / 2 :=
  (hasDerivAt_coshSqrt w).deriv

/-- Globally on `ℝ`, the derivative of `sinhDivSqrt` at `w` is `sinhDivSqrtDeriv w`. -/
theorem hasDerivAt_sinhDivSqrt (w : ℝ) : HasDerivAt sinhDivSqrt (sinhDivSqrtDeriv w) w := by
  refine hasDerivAt_ofScalars_of_abs_le (f := sinhDivSqrt) (f' := sinhDivSqrtDeriv)
    (fun n : ℕ ↦ ((2 * n + 1)! : ℝ)⁻¹) inv_two_mul_add_one_factorial_le (fun u ↦ ?_) (fun u ↦ ?_) w
  · rw [sinhDivSqrt_def]
    refine tsum_congr fun n ↦ ?_
    rw [div_eq_inv_mul]
  · rw [sinhDivSqrtDeriv_def]
    refine tsum_congr fun n ↦ ?_
    rw [show 2 * (n + 1) + 1 = 2 * n + 3 by omega]
    ring

/-- The derivative function of `sinhDivSqrt` is `sinhDivSqrtDeriv`. -/
@[simp]
theorem deriv_sinhDivSqrt (w : ℝ) : deriv sinhDivSqrt w = sinhDivSqrtDeriv w :=
  (hasDerivAt_sinhDivSqrt w).deriv

/-- Global differential identity `2 * w * sinhDivSqrtDeriv w + sinhDivSqrt w = coshSqrt w` for
every `w : ℝ`. -/
theorem two_mul_mul_sinhDivSqrtDeriv_add (w : ℝ) :
    2 * w * sinhDivSqrtDeriv w + sinhDivSqrt w = coshSqrt w := by
  have hsub : coshSqrt w - sinhDivSqrt w = 2 * w * sinhDivSqrtDeriv w := by
    rw [coshSqrt_def, sinhDivSqrt_def,
      ← (summable_coshSqrt w).tsum_sub (summable_sinhDivSqrt w),
      ((summable_coshSqrt w).sub (summable_sinhDivSqrt w)).tsum_eq_zero_add]
    have h0 : w ^ 0 / ((2 * 0)! : ℝ) - w ^ 0 / ((2 * 0 + 1)! : ℝ) = 0 := by norm_num
    rw [h0, zero_add, sinhDivSqrtDeriv_def, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have h23 : 2 * (n + 1) + 1 = 2 * n + 3 := by omega
    have hfac : ((2 * n + 3)! : ℝ) = (2 * n + 3 : ℝ) * ((2 * (n + 1))! : ℝ) := by
      have hnat : (2 * n + 3)! = (2 * n + 3) * (2 * (n + 1))! := by
        rw [← h23]
        exact Nat.factorial_succ _
      rw [hnat]
      push_cast
      ring
    rw [h23, hfac, pow_succ]
    field_simp
    ring
  linarith

/-- Fundamental hyperbolic identity `coshSqrt w ^ 2 - w * sinhDivSqrt w ^ 2 = 1` for every
`w : ℝ`. -/
theorem coshSqrt_sq_sub_mul_sinhDivSqrt_sq (w : ℝ) :
    coshSqrt w ^ 2 - w * sinhDivSqrt w ^ 2 = 1 := by
  let g : ℝ → ℝ := fun u ↦ coshSqrt u ^ 2 - u * sinhDivSqrt u ^ 2
  have hg : ∀ u, HasDerivAt g 0 u := fun u ↦ by
    have hc := (hasDerivAt_coshSqrt u).pow 2
    have hs := (hasDerivAt_id' u).mul ((hasDerivAt_sinhDivSqrt u).pow 2)
    convert hc.sub hs using 1
    have hid := two_mul_mul_sinhDivSqrtDeriv_add u
    simp only [Pi.pow_apply]
    linear_combination sinhDivSqrt u * hid
  have hdiff : Differentiable ℝ g := fun u ↦ (hg u).differentiableAt
  have hzero : ∀ u, deriv g u = 0 := fun u ↦ (hg u).deriv
  have hconst := is_const_of_deriv_eq_zero hdiff hzero w 0
  have hg0 : g 0 = 1 := by simp [g]
  rw [← hg0]
  exact hconst

/-! ### Positivity -/

/-- For `0 ≤ w`, `1 ≤ sinhDivSqrt w`. -/
theorem one_le_sinhDivSqrt_of_nonneg {w : ℝ} (hw : 0 ≤ w) : 1 ≤ sinhDivSqrt w := by
  rw [sinhDivSqrt_def]
  have h0 : w ^ 0 / ((2 * 0 + 1)! : ℝ) = 1 := by norm_num
  rw [← h0]
  exact (summable_sinhDivSqrt w).le_tsum 0 fun n _ ↦ by positivity

/-- For `0 < w`, `1 < sinhDivSqrt w`. -/
theorem one_lt_sinhDivSqrt_of_pos {w : ℝ} (hw : 0 < w) : 1 < sinhDivSqrt w := by
  rw [sinhDivSqrt_def]
  have hsum : ∑ i ∈ Finset.range 2, w ^ i / ((2 * i + 1)! : ℝ) ≤
      ∑' n : ℕ, w ^ n / ((2 * n + 1)! : ℝ) :=
    (summable_sinhDivSqrt w).sum_le_tsum (Finset.range 2) fun n _ ↦ by
      have hw0 : 0 ≤ w := hw.le
      positivity
  have h2 : ∑ i ∈ Finset.range 2, w ^ i / ((2 * i + 1)! : ℝ) = 1 + w / 6 := by
    norm_num [Finset.sum_range_succ, Nat.factorial_succ]
  linarith

/-- For `0 ≤ w`, `0 < sinhDivSqrt w`. -/
theorem sinhDivSqrt_pos_of_nonneg {w : ℝ} (hw : 0 ≤ w) : 0 < sinhDivSqrt w :=
  zero_lt_one.trans_le (one_le_sinhDivSqrt_of_nonneg hw)

/-- For `0 ≤ w`, `0 < sinhDivSqrtDeriv w`. -/
theorem sinhDivSqrtDeriv_pos_of_nonneg {w : ℝ} (hw : 0 ≤ w) : 0 < sinhDivSqrtDeriv w := by
  rw [sinhDivSqrtDeriv_def]
  have h0 : ((0 + 1 : ℝ) * w ^ 0) / ((2 * 0 + 3)! : ℝ) = 1 / 6 := by
    norm_num [Nat.factorial_succ]
  have hle := (summable_sinhDivSqrtDeriv w).le_tsum 0 fun n _ ↦ by positivity
  linarith

/-- For `0 ≤ w`, `1 ≤ coshSqrt w`. -/
theorem one_le_coshSqrt_of_nonneg {w : ℝ} (hw : 0 ≤ w) : 1 ≤ coshSqrt w := by
  rw [coshSqrt_def]
  have h0 : w ^ 0 / ((2 * 0)! : ℝ) = 1 := by norm_num
  rw [← h0]
  exact (summable_coshSqrt w).le_tsum 0 fun n _ ↦ by positivity

/-- For `-1 < w`, `0 < coshSqrt w`. -/
theorem coshSqrt_pos_of_gt_neg_one {w : ℝ} (hw : -1 < w) : 0 < coshSqrt w := by
  rcases le_or_gt 0 w with hw0 | hw0
  · exact zero_lt_one.trans_le (one_le_coshSqrt_of_nonneg hw0)
  · have hnw : 0 < -w := neg_pos.mpr hw0
    have hnw1 : -w < 1 := by linarith
    have hsqrt_sq : (Real.sqrt (-w)) ^ 2 = -w := Real.sq_sqrt hnw.le
    have hcos : coshSqrt w = Real.cos (Real.sqrt (-w)) := by
      have hw_eq : w = -((Real.sqrt (-w)) ^ 2) := by rw [hsqrt_sq, neg_neg]
      conv_lhs => rw [hw_eq, coshSqrt_neg_sq]
    rw [hcos]
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
    · have hpi := Real.pi_gt_three
      have h0 : 0 ≤ Real.sqrt (-w) := Real.sqrt_nonneg _
      linarith
    · have hlt1 : Real.sqrt (-w) < 1 := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_lt_sqrt hnw.le hnw1
      linarith [Real.pi_gt_three]

/-- For `-1 < w` and `0 ≤ c`, `0 < coshSqrt w + c`. -/
theorem coshSqrt_add_pos {w c : ℝ} (hw : -1 < w) (hc : 0 ≤ c) : 0 < coshSqrt w + c :=
  add_pos_of_pos_of_nonneg (coshSqrt_pos_of_gt_neg_one hw) hc

/-! ### Sharp `1.245` hyperbolic bounds -/

private lemma exp_1245_lt : Real.exp 1.245 < 3.475 := by
  have hexp0245 : Real.exp 0.245 ≤
      (∑ m ∈ Finset.range 3, (0.245 : ℝ) ^ m / m !) +
        (0.245 : ℝ) ^ 3 * (3 + 1) / (3 ! * 3) :=
    Real.exp_bound' (by norm_num) (by norm_num) (by norm_num)
  have hexp0245_num : Real.exp 0.245 ≤ 1.2783 := by
    refine hexp0245.trans ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    norm_num
  have hexp1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have h1245 : (1.245 : ℝ) = 1 + 0.245 := by norm_num
  rw [h1245, Real.exp_add]
  calc Real.exp 1 * Real.exp 0.245
      ≤ Real.exp 1 * 1.2783 := by gcongr
    _ < 2.7182818286 * 1.2783 := by gcongr
    _ < 3.475 := by norm_num

/-- For `|x| ≤ 1.245`, `Real.cosh x < 2`. -/
theorem cosh_lt_two_of_abs_le_1245 {x : ℝ} (hx : |x| ≤ 1.245) : Real.cosh x < 2 := by
  have hcosh_le : Real.cosh x ≤ Real.cosh 1.245 := by
    rw [Real.cosh_le_cosh]
    simpa [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1.245)] using hx
  have hexp_neg : Real.exp (-1.245) < 1 / 2 := by
    have hle : Real.exp (-1.245) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by norm_num)
    exact hle.trans_lt Real.exp_neg_one_lt_half
  have hcosh_1245 : Real.cosh 1.245 < 2 := by
    rw [Real.cosh_eq]
    linarith [exp_1245_lt]
  exact hcosh_le.trans_lt hcosh_1245

/-- For `0 ≤ x ≤ 1.245`, `x * Real.sinh x < 2`. -/
theorem mul_sinh_lt_two_of_le_1245 {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1.245) :
    x * Real.sinh x < 2 := by
  have hsinh_nonneg : 0 ≤ Real.sinh x := Real.sinh_nonneg_iff.mpr hx0
  have hsinh_le : Real.sinh x ≤ Real.sinh 1.245 := Real.sinh_le_sinh.mpr hx
  have hmul_le : x * Real.sinh x ≤ 1.245 * Real.sinh 1.245 :=
    mul_le_mul hx hsinh_le hsinh_nonneg (by norm_num)
  have hexp_pos : 0 < Real.exp 1.245 := Real.exp_pos 1.245
  have hexp_neg_gt : (3.475 : ℝ)⁻¹ < Real.exp (-1.245) := by
    rw [Real.exp_neg]
    exact inv_strictAnti₀ hexp_pos exp_1245_lt
  have hsinh_1245 : 1.245 * Real.sinh 1.245 < 2 := by
    rw [Real.sinh_eq]
    linarith [exp_1245_lt]
  exact hmul_le.trans_lt hsinh_1245

/-! ### Kernel derivative sign, Remark `rmk:domaind`, and Proposition `prp:f`(3) -/

private lemma sinh_sub_mul_cosh_lt_zero {z : ℝ} (hz : 0 < z) :
    Real.sinh z - z * Real.cosh z < 0 := by
  let fn : ℝ → ℝ := fun t ↦ Real.sinh t - t * Real.cosh t
  have hfn : ∀ t, HasDerivAt fn (-t * Real.sinh t) t := fun t ↦ by
    convert (Real.hasDerivAt_sinh t).sub
      ((hasDerivAt_id' t).mul (Real.hasDerivAt_cosh t)) using 1
    ring
  have hanti : StrictAntiOn fn (Set.Ici 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici 0)
      (fun t _ ↦ (hfn t).continuousAt.continuousWithinAt) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    rw [(hfn t).deriv]
    have hs : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
    nlinarith [Set.mem_Ioi.mp ht]
  have h0 : fn 0 = 0 := by simp [fn]
  simpa [fn, h0] using hanti (Set.mem_Ici.mpr le_rfl) hz.le hz

/-- For `0 < z` and `c ≤ 2`,
`0 < c * (Real.sinh z - z * Real.cosh z) + Real.cosh z * Real.sinh z - z`. -/
theorem hyperbolic_denom_deriv_pos_of_pos {z c : ℝ} (hz : 0 < z) (hc : c ≤ 2) :
    0 < c * (Real.sinh z - z * Real.cosh z) + Real.cosh z * Real.sinh z - z := by
  let g : ℝ → ℝ := fun t ↦ 2 * (Real.sinh t - t * Real.cosh t) + Real.cosh t * Real.sinh t - t
  have hg : ∀ t, HasDerivAt g (2 * Real.sinh t * (Real.sinh t - t)) t := fun t ↦ by
    have h1 := ((Real.hasDerivAt_sinh t).sub
      ((hasDerivAt_id' t).mul (Real.hasDerivAt_cosh t))).const_mul 2
    have h2 := (Real.hasDerivAt_cosh t).mul (Real.hasDerivAt_sinh t)
    convert (h1.add h2).sub (hasDerivAt_id' t) using 1
    have hid := Real.cosh_sq_sub_sinh_sq t
    linear_combination -hid
  have hmono : StrictMonoOn g (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun t _ ↦ (hg t).continuousAt.continuousWithinAt) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    rw [(hg t).deriv]
    have ht0 : 0 < t := Set.mem_Ioi.mp ht
    have hsin : t < Real.sinh t := by
      have h1 := one_lt_sinhDivSqrt_of_pos (sq_pos_of_pos ht0)
      simpa [mul_sinhDivSqrt_sq t] using mul_lt_mul_of_pos_left h1 ht0
    have hsin_pos : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht0
    nlinarith
  have hg0 : g 0 = 0 := by simp [g]
  have hgz : 0 < g z := by
    simpa [g, hg0] using hmono (Set.mem_Ici.mpr le_rfl) hz.le hz
  have hneg := (sinh_sub_mul_cosh_lt_zero hz).le
  have hmul := mul_le_mul_of_nonpos_right hc hneg
  linarith [hgz, hmul]

/-- For `0 ≤ z` and `|z₁| ≤ 1.245`,
`0 ≤ Real.cosh z₁ * (Real.sinh z - z * Real.cosh z) + Real.cosh z * Real.sinh z - z`. -/
theorem hyperbolic_denom_deriv_nonneg {z z₁ : ℝ} (hz : 0 ≤ z) (hz₁ : |z₁| ≤ 1.245) :
    0 ≤ Real.cosh z₁ * (Real.sinh z - z * Real.cosh z) + Real.cosh z * Real.sinh z - z := by
  rcases hz.eq_or_lt with rfl | hz_pos
  · simp
  · exact (hyperbolic_denom_deriv_pos_of_pos hz_pos
      (cosh_lt_two_of_abs_le_1245 hz₁).le).le

/-- Derivative of `u ↦ sinhDivSqrt u / (coshSqrt u + c)` on `(-1, ∞)` for `c ≥ 0`. -/
theorem hasDerivAt_sinhDivSqrt_div_coshSqrt_add (w c : ℝ) (hw : -1 < w) (hc : 0 ≤ c) :
    HasDerivAt (fun u ↦ sinhDivSqrt u / (coshSqrt u + c))
      (((coshSqrt w + c) * sinhDivSqrtDeriv w - sinhDivSqrt w * (sinhDivSqrt w / 2)) /
        (coshSqrt w + c) ^ 2) w := by
  have hden : coshSqrt w + c ≠ 0 := (coshSqrt_add_pos hw hc).ne'
  convert (hasDerivAt_sinhDivSqrt w).div ((hasDerivAt_coshSqrt w).add_const c) hden using 1
  ring

/-- For `0 ≤ w` and `0 ≤ c < 2`, the derivative of `u ↦ sinhDivSqrt u / (coshSqrt u + c)` at `w`
is strictly negative. -/
theorem deriv_sinhDivSqrt_div_coshSqrt_add_neg {w c : ℝ} (hw : 0 ≤ w) (hc0 : 0 ≤ c) (hc2 : c < 2) :
    deriv (fun u ↦ sinhDivSqrt u / (coshSqrt u + c)) w < 0 := by
  have hderiv := hasDerivAt_sinhDivSqrt_div_coshSqrt_add w c (by linarith) hc0
  rw [hderiv.deriv]
  have hden_pos : 0 < (coshSqrt w + c) ^ 2 := sq_pos_of_pos (coshSqrt_add_pos (by linarith) hc0)
  refine div_neg_of_neg_of_pos ?_ hden_pos
  rcases hw.eq_or_lt with rfl | hw_pos
  · simp
    linarith
  · set z := Real.sqrt w
    have hz : 0 < z := Real.sqrt_pos.mpr hw_pos
    have hzw : z ^ 2 = w := Real.sq_sqrt hw_pos.le
    have h2w : 2 * w * sinhDivSqrtDeriv w = coshSqrt w - sinhDivSqrt w := by
      linarith [two_mul_mul_sinhDivSqrtDeriv_add w]
    have hsq : coshSqrt w ^ 2 - w * sinhDivSqrt w ^ 2 = 1 :=
      coshSqrt_sq_sub_mul_sinhDivSqrt_sq w
    have hnum_eq : 2 * w * z *
        ((coshSqrt w + c) * sinhDivSqrtDeriv w - sinhDivSqrt w * (sinhDivSqrt w / 2)) =
        -(c * (Real.sinh z - z * Real.cosh z) + Real.cosh z * Real.sinh z - z) := by
      have hcosh : coshSqrt w = Real.cosh z := by rw [← hzw, coshSqrt_sq]
      have hsinh : z * sinhDivSqrt w = Real.sinh z := by rw [← hzw, mul_sinhDivSqrt_sq]
      calc 2 * w * z *
            ((coshSqrt w + c) * sinhDivSqrtDeriv w - sinhDivSqrt w * (sinhDivSqrt w / 2))
          = z * ((coshSqrt w + c) * (2 * w * sinhDivSqrtDeriv w) - w * sinhDivSqrt w ^ 2) := by
              ring
        _ = z * ((coshSqrt w + c) * (coshSqrt w - sinhDivSqrt w) - w * sinhDivSqrt w ^ 2) := by
              rw [h2w]
        _ = z * ((coshSqrt w ^ 2 - w * sinhDivSqrt w ^ 2) - coshSqrt w * sinhDivSqrt w +
              c * (coshSqrt w - sinhDivSqrt w)) := by ring
        _ = z * (1 - coshSqrt w * sinhDivSqrt w + c * (coshSqrt w - sinhDivSqrt w)) := by
              rw [hsq]
        _ = z - coshSqrt w * (z * sinhDivSqrt w) + c * (z * coshSqrt w - z * sinhDivSqrt w) := by
              ring
        _ = -(c * (Real.sinh z - z * Real.cosh z) + Real.cosh z * Real.sinh z - z) := by
              rw [hcosh, hsinh]
              ring
    have hpos := hyperbolic_denom_deriv_pos_of_pos hz hc2.le
    nlinarith [mul_pos (mul_pos two_pos hw_pos) hz]

/-- For `0 ≤ c < 2`, `u ↦ sinhDivSqrt u / (coshSqrt u + c)` is strictly antitone on `[0, ∞)`. -/
theorem strictAntiOn_sinhDivSqrt_div_coshSqrt_add {c : ℝ} (hc0 : 0 ≤ c) (hc2 : c < 2) :
    StrictAntiOn (fun u ↦ sinhDivSqrt u / (coshSqrt u + c)) (Set.Ici 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 0) ?_ fun w hw ↦ ?_
  · refine continuous_sinhDivSqrt.continuousOn.div
      (continuous_coshSqrt.add continuous_const).continuousOn
      fun u hu ↦ (coshSqrt_add_pos (by linarith [Set.mem_Ici.mp hu]) hc0).ne'
  · rw [interior_Ici] at hw
    exact deriv_sinhDivSqrt_div_coshSqrt_add_neg (Set.mem_Ioi.mp hw).le hc0 hc2

/-- For every `z : ℝ`, `0 ≤ 1 + Real.cosh z - 2 * sinhDivSqrt (z ^ 2)`. -/
theorem one_add_cosh_sub_two_sinhDivSqrt_nonneg (z : ℝ) :
    0 ≤ 1 + Real.cosh z - 2 * sinhDivSqrt (z ^ 2) := by
  rw [← coshSqrt_sq z, coshSqrt_def, sinhDivSqrt_def]
  have hc := (summable_coshSqrt (z ^ 2)).tsum_eq_zero_add
  have hs := (summable_sinhDivSqrt (z ^ 2)).tsum_eq_zero_add
  have hdiff : 1 + coshSqrt (z ^ 2) - 2 * sinhDivSqrt (z ^ 2) =
      (∑' n : ℕ, (z ^ 2) ^ (n + 1) / ((2 * (n + 1))! : ℝ)) -
        ∑' n : ℕ, 2 * ((z ^ 2) ^ (n + 1) / ((2 * (n + 1) + 1)! : ℝ)) := by
    rw [coshSqrt_def, sinhDivSqrt_def, hc, hs, tsum_mul_left]
    norm_num
    ring
  rw [coshSqrt_def, sinhDivSqrt_def] at hdiff
  rw [hdiff]
  have hs1 : Summable fun n : ℕ ↦ (z ^ 2) ^ (n + 1) / ((2 * (n + 1))! : ℝ) :=
    (summable_nat_add_iff 1).mpr (summable_coshSqrt (z ^ 2))
  have hs2 : Summable fun n : ℕ ↦ 2 * ((z ^ 2) ^ (n + 1) / ((2 * (n + 1) + 1)! : ℝ)) :=
    ((summable_nat_add_iff 1).mpr (summable_sinhDivSqrt (z ^ 2))).mul_left 2
  rw [← hs1.tsum_sub hs2]
  refine tsum_nonneg fun n ↦ ?_
  have hfac : ((2 * (n + 1) + 1)! : ℝ) = (2 * n + 3 : ℝ) * ((2 * (n + 1))! : ℝ) := by
    have hnat : (2 * (n + 1) + 1)! = (2 * (n + 1) + 1) * (2 * (n + 1))! := Nat.factorial_succ _
    rw [hnat]
    push_cast
    ring
  have hterm : (z ^ 2) ^ (n + 1) / ((2 * (n + 1))! : ℝ) -
      2 * ((z ^ 2) ^ (n + 1) / ((2 * (n + 1) + 1)! : ℝ)) =
      (2 * n + 1 : ℝ) * (z ^ 2) ^ (n + 1) / ((2 * (n + 1) + 1)! : ℝ) := by
    rw [hfac]
    field_simp
    ring
  rw [hterm]
  positivity

/-- Positivity of the temperature-derivative kernel factor: for `0 ≤ w` and `0 ≤ z₁ ≤ 1.245`,
`0 < 1 + coshSqrt w * Real.cosh z₁ - z₁ * Real.sinh z₁ * sinhDivSqrt w`. -/
theorem tempFactor_pos {w z₁ : ℝ} (hw : 0 ≤ w) (hz₁0 : 0 ≤ z₁) (hz₁ : z₁ ≤ 1.245) :
    0 < 1 + coshSqrt w * Real.cosh z₁ - z₁ * Real.sinh z₁ * sinhDivSqrt w := by
  have hcosh_ge : coshSqrt w ≤ coshSqrt w * Real.cosh z₁ :=
    le_mul_of_one_le_right (by linarith [one_le_coshSqrt_of_nonneg hw]) (Real.one_le_cosh z₁)
  have hmul_sinh : z₁ * Real.sinh z₁ * sinhDivSqrt w < 2 * sinhDivSqrt w :=
    mul_lt_mul_of_pos_right (mul_sinh_lt_two_of_le_1245 hz₁0 hz₁)
      (sinhDivSqrt_pos_of_nonneg hw)
  have hnonneg : 0 ≤ 1 + coshSqrt w - 2 * sinhDivSqrt w := by
    have hsq : (Real.sqrt w) ^ 2 = w := Real.sq_sqrt hw
    have h1 := one_add_cosh_sub_two_sinhDivSqrt_nonneg (Real.sqrt w)
    rw [← coshSqrt_sq (Real.sqrt w), hsq] at h1
    exact h1
  linarith

/-- For `0 ≤ c`, `sinhDivSqrt w / (coshSqrt w + c)` tends to `0` as `w → +∞`. -/
theorem tendsto_sinhDivSqrt_div_coshSqrt_add_atTop {c : ℝ} (hc : 0 ≤ c) :
    Filter.Tendsto (fun w ↦ sinhDivSqrt w / (coshSqrt w + c)) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨(ε⁻¹ + 1) ^ 2, fun w hw ↦ ?_⟩
  have hw_pos : 0 < w := lt_of_lt_of_le (by positivity) hw
  set z := Real.sqrt w
  have hz_ge : ε⁻¹ + 1 ≤ z := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ ε⁻¹ + 1)]
    exact Real.sqrt_le_sqrt hw
  have hz_gt : ε⁻¹ < z := by linarith
  have hz_pos : 0 < z := lt_trans (inv_pos.mpr hε) hz_gt
  have hzw : z ^ 2 = w := Real.sq_sqrt hw_pos.le
  have hcosh_eq : coshSqrt w = Real.cosh z := by rw [← hzw, coshSqrt_sq]
  have hsinh_eq : sinhDivSqrt w = Real.sinh z / z := by
    rw [← hzw, sinh_div_eq_sinhDivSqrt_sq hz_pos.ne']
  have hsinh_nonneg : 0 ≤ Real.sinh z := Real.sinh_nonneg_iff.mpr hz_pos.le
  have hsinh_le_cosh : Real.sinh z ≤ Real.cosh z := by
    rw [Real.sinh_eq, Real.cosh_eq]
    linarith [Real.exp_pos (-z)]
  have hden_pos : 0 < Real.cosh z + c := by linarith [Real.cosh_pos z]
  have hratio_nonneg : 0 ≤ sinhDivSqrt w / (coshSqrt w + c) := by
    rw [hcosh_eq, hsinh_eq]
    positivity
  have hratio_le : sinhDivSqrt w / (coshSqrt w + c) ≤ z⁻¹ := by
    rw [hcosh_eq, hsinh_eq, div_div, mul_comm z, ← div_div, div_le_iff₀ hz_pos,
      inv_mul_cancel₀ hz_pos.ne']
    exact div_le_one_of_le₀ (hsinh_le_cosh.trans (le_add_of_nonneg_right hc)) hden_pos.le
  have hz_inv_lt : z⁻¹ < ε := by
    rw [inv_lt_comm₀ hz_pos hε]
    exact hz_gt
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hratio_nonneg]
  exact hratio_le.trans_lt hz_inv_lt

/-- For `x ≠ 0`, `Real.tanh (x / 2) / x = sinhDivSqrt (x ^ 2) / (coshSqrt (x ^ 2) + 1)`. -/
theorem tanh_half_div_eq_sinhDivSqrt {x : ℝ} (hx : x ≠ 0) :
    Real.tanh (x / 2) / x = sinhDivSqrt (x ^ 2) / (coshSqrt (x ^ 2) + 1) := by
  rw [← sinh_div_eq_sinhDivSqrt_sq hx, coshSqrt_sq]
  have hcosh_half : Real.cosh (x / 2) ≠ 0 := (Real.cosh_pos (x / 2)).ne'
  have hsinh_x : Real.sinh x = 2 * Real.sinh (x / 2) * Real.cosh (x / 2) := by
    simpa [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using Real.sinh_two_mul (x / 2)
  have hcosh_x : Real.cosh x + 1 = 2 * Real.cosh (x / 2) ^ 2 := by
    have h1 : Real.cosh x = Real.cosh (x / 2) ^ 2 + Real.sinh (x / 2) ^ 2 := by
      simpa [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using Real.cosh_two_mul (x / 2)
    have h2 := Real.cosh_sq_sub_sinh_sq (x / 2)
    linarith
  have hden : Real.cosh x + 1 ≠ 0 := by linarith [Real.cosh_pos x]
  rw [Real.tanh_eq_sinh_div_cosh, hsinh_x, hcosh_x]
  field_simp

end Papers.arxiv_2501_12609
