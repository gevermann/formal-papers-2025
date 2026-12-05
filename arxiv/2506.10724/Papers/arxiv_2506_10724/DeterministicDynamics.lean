module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haiyan Wang, Ying Wang, "Detecting transitions from steady states to chaos with gamma distribution",
arXiv:2506.10724, https://arxiv.org/abs/2506.10724. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Dynamics.DifferenceEquation.Stability
public import PaperLib.Dynamics.Interval.Horseshoe.LiYorke
public import PaperLib.Dynamics.IntervalMap.Sharkovskii
public import PaperLib.Dynamics.IntervalMap.TentLogistic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Deterministic Logistic and Ricker Dynamics: Stability, Instability, and Chaos

This module formalizes the deterministic discrete-time logistic and Ricker population models,
together with one-dimensional derivative criteria for discrete-time asymptotic stability and
Lyapunov instability, equilibrium stability and instability across growth-rate regimes, invariance
of the absorbing interval $[0, R_r(1 / r)]$, and period-$3$ forcing and Li--Yorke chaos for the
Ricker map at $r \ge 7 / 2$.

## Main declarations

- `Papers.arxiv_2506_10724.isDiscreteLocallyAsymptoticallyStable_of_abs_deriv_lt_one`,
  `Papers.arxiv_2506_10724.not_isDiscreteLyapunovStable_of_one_lt_abs_deriv`: general 1D
  linearization criteria on $\mathbb{R}$ showing local asymptotic stability when $|f'(x^*)| < 1$
  and failure of Lyapunov stability when $|f'(x^*)| > 1$.
- `Papers.arxiv_2506_10724.logisticMap_fixedPt`,
  `Papers.arxiv_2506_10724.hasDerivAt_logisticMap`,
  `Papers.arxiv_2506_10724.isDiscreteLocallyAsymptoticallyStable_logisticMap`,
  `Papers.arxiv_2506_10724.not_isDiscreteLyapunovStable_logisticMap`: fixed point
  $x^* = 1 - 1 / r$, derivative, local asymptotic stability for $1 < r < 3$, and instability for
  $r > 3$ of the logistic map $L_r(x) = r x (1 - x)$.
- `Papers.arxiv_2506_10724.rickerMap`, `Papers.arxiv_2506_10724.rickerMap_def`,
  `Papers.arxiv_2506_10724.rickerMap_apply`, `Papers.arxiv_2506_10724.continuous_rickerMap`,
  `Papers.arxiv_2506_10724.measurable_rickerMap`, `Papers.arxiv_2506_10724.rickerMap_zero`,
  `Papers.arxiv_2506_10724.rickerMap_one`, `Papers.arxiv_2506_10724.rickerMap_nonneg`,
  `Papers.arxiv_2506_10724.rickerMap_pos`: definition and basic analytic, measurability, and
  positivity API for $R_r(x) = x e^{r(1 - x)}$.
- `Papers.arxiv_2506_10724.hasDerivAt_rickerMap`,
  `Papers.arxiv_2506_10724.isDiscreteLocallyAsymptoticallyStable_rickerMap`,
  `Papers.arxiv_2506_10724.not_isDiscreteLyapunovStable_rickerMap`,
  `Papers.arxiv_2506_10724.not_isDiscreteLyapunovStable_rickerMap_of_neg`: derivative of $R_r$,
  local asymptotic stability of $x^* = 1$ for $0 < r < 2$, and Lyapunov instability of $x^* = 1$
  for $r > 2$ (and $r < 0$).
- `Papers.arxiv_2506_10724.rickerMap_le_rickerMap_inv`,
  `Papers.arxiv_2506_10724.mapsTo_rickerMap_Icc`: global upper bound at $1 / r$ and forward
  invariance of $[0, R_r(1 / r)]$ for $r > 0$.
- `Papers.arxiv_2506_10724.exists_minimalPeriod_three_rickerMap`,
  `Papers.arxiv_2506_10724.exists_mem_Icc_minimalPeriod_rickerMap`,
  `Papers.arxiv_2506_10724.forall_minimalPeriod_rickerMap`,
  `Papers.arxiv_2506_10724.isLiYorkeChaoticOn_rickerMap`: existence of a minimal period-$3$
  orbit, all positive minimal periods, topological entropy lower bound $(\log 2) / 3$, and
  Li--Yorke chaos on $[0, R_r(1 / r)]$ for $r \ge 7 / 2$.

## Source correspondence

Corresponds to `chaos4-15.tex`:
- Deterministic logistic map (1) (Section 1, lines 45--47) and stability for
  $1 < r < 3$ (Section 3.1, line 216): `Papers.arxiv_2506_10724.logisticMap_fixedPt`,
  `Papers.arxiv_2506_10724.hasDerivAt_logisticMap`,
  `Papers.arxiv_2506_10724.isDiscreteLocallyAsymptoticallyStable_logisticMap`,
  `Papers.arxiv_2506_10724.not_isDiscreteLyapunovStable_logisticMap`.
- Deterministic Ricker map (2) (Section 1, lines 49--52), instability for $r > 2$
  (Section 3.2.1, lines 316--318), and chaotic regime beyond $r > 2$ (lines 316--318, 365--370):
  `Papers.arxiv_2506_10724.rickerMap`, `Papers.arxiv_2506_10724.rickerMap_def`,
  `Papers.arxiv_2506_10724.rickerMap_apply`, `Papers.arxiv_2506_10724.continuous_rickerMap`,
  `Papers.arxiv_2506_10724.measurable_rickerMap`, `Papers.arxiv_2506_10724.rickerMap_zero`,
  `Papers.arxiv_2506_10724.rickerMap_one`, `Papers.arxiv_2506_10724.rickerMap_nonneg`,
  `Papers.arxiv_2506_10724.rickerMap_pos`, `Papers.arxiv_2506_10724.hasDerivAt_rickerMap`,
  `Papers.arxiv_2506_10724.isDiscreteLocallyAsymptoticallyStable_rickerMap`,
  `Papers.arxiv_2506_10724.not_isDiscreteLyapunovStable_rickerMap`,
  `Papers.arxiv_2506_10724.not_isDiscreteLyapunovStable_rickerMap_of_neg`,
  `Papers.arxiv_2506_10724.rickerMap_le_rickerMap_inv`,
  `Papers.arxiv_2506_10724.mapsTo_rickerMap_Icc`,
  `Papers.arxiv_2506_10724.exists_minimalPeriod_three_rickerMap`,
  `Papers.arxiv_2506_10724.exists_mem_Icc_minimalPeriod_rickerMap`,
  `Papers.arxiv_2506_10724.forall_minimalPeriod_rickerMap`,
  `Papers.arxiv_2506_10724.isLiYorkeChaoticOn_rickerMap`.
-/

public section

namespace Papers.arxiv_2506_10724

open Dynamics Filter Set Function
open scoped Topology

section DerivativeCriteria

/-- **One-dimensional discrete-time linearization stability criterion**: if $f(x^*) = x^*$ and
$f : \mathbb{R} \to \mathbb{R}$ is differentiable at $x^*$ with $|f'(x^*)| < 1$, then $x^*$ is
discrete-time locally asymptotically stable under $f$. -/
theorem isDiscreteLocallyAsymptoticallyStable_of_abs_deriv_lt_one
    {f : ℝ → ℝ} {xstar d : ℝ} (hfix : f xstar = xstar)
    (hf : HasDerivAt f d xstar) (hd : |d| < 1) :
    IsDiscreteLocallyAsymptoticallyStable f xstar := by
  let q : ℝ := (|d| + 1) / 2
  have hq_gt : |d| < q := by dsimp only [q]; linarith
  have hq_lt : q < 1 := by dsimp only [q]; linarith
  have hq_pos : 0 < q := (abs_nonneg d).trans_lt hq_gt
  let η : ℝ := q - |d|
  have hη_pos : 0 < η := sub_pos.mpr hq_gt
  obtain ⟨δ, hδ_pos, hbound⟩ := Metric.eventually_nhds_iff.mp (hf.isLittleO.bound hη_pos)
  have hstep : ∀ x : ℝ, ‖x - xstar‖ < δ → ‖f x - xstar‖ ≤ q * ‖x - xstar‖ := by
    intro x hx
    have hrem := hbound (by rwa [dist_eq_norm])
    simp only [smul_eq_mul, Real.norm_eq_abs, hfix] at hrem ⊢
    calc |f x - xstar|
        = |(f x - xstar - (x - xstar) * d) + (x - xstar) * d| := by ring_nf
      _ ≤ |f x - xstar - (x - xstar) * d| + |(x - xstar) * d| := abs_add_le _ _
      _ ≤ η * |x - xstar| + |x - xstar| * |d| := by
          rw [abs_mul]
          exact add_le_add hrem le_rfl
      _ = q * |x - xstar| := by dsimp only [η]; ring
  have horbit : ∀ x : ℝ, ‖x - xstar‖ < δ → ∀ n : ℕ, ‖f^[n] x - xstar‖ ≤ q ^ n * ‖x - xstar‖ := by
    intro x hx n
    induction n with
    | zero => simp
    | succ n ih =>
      have hqn_le : q ^ n ≤ 1 := pow_le_one₀ hq_pos.le hq_lt.le
      have hfn_lt : ‖f^[n] x - xstar‖ < δ := by
        calc ‖f^[n] x - xstar‖
            ≤ q ^ n * ‖x - xstar‖ := ih
          _ ≤ 1 * ‖x - xstar‖ := mul_le_mul_of_nonneg_right hqn_le (norm_nonneg _)
          _ = ‖x - xstar‖ := one_mul _
          _ < δ := hx
      rw [Function.iterate_succ_apply', pow_succ']
      exact (hstep (f^[n] x) hfn_lt).trans
        ((mul_le_mul_of_nonneg_left ih hq_pos.le).trans_eq (mul_assoc _ _ _).symm)
  rw [isDiscreteLocallyAsymptoticallyStable_iff_norm]
  refine ⟨fun ε hε ↦ ⟨min δ ε, lt_min hδ_pos hε, fun x hx n ↦ ?_⟩,
    ⟨δ, hδ_pos, fun x hx ↦ ?_⟩⟩
  · have hqn_le : q ^ n ≤ 1 := pow_le_one₀ hq_pos.le hq_lt.le
    calc ‖f^[n] x - xstar‖
        ≤ q ^ n * ‖x - xstar‖ := horbit x (hx.trans_le (min_le_left _ _)) n
      _ ≤ 1 * ‖x - xstar‖ := mul_le_mul_of_nonneg_right hqn_le (norm_nonneg _)
      _ = ‖x - xstar‖ := one_mul _
      _ < ε := hx.trans_le (min_le_right _ _)
  · have hlim : Tendsto (fun n : ℕ ↦ q ^ n * ‖x - xstar‖) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_pos.le hq_lt).mul_const ‖x - xstar‖
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (horbit x hx) hlim

/-- **One-dimensional discrete-time linearization instability criterion**: if $f(x^*) = x^*$ and
$f : \mathbb{R} \to \mathbb{R}$ is differentiable at $x^*$ with $|f'(x^*)| > 1$, then $x^*$ is not
discrete-time Lyapunov stable under $f$. -/
theorem not_isDiscreteLyapunovStable_of_one_lt_abs_deriv
    {f : ℝ → ℝ} {xstar d : ℝ} (hfix : f xstar = xstar)
    (hf : HasDerivAt f d xstar) (hd : 1 < |d|) :
    ¬ IsDiscreteLyapunovStable f xstar := by
  intro hstab
  let q : ℝ := (1 + |d|) / 2
  have hq_gt : 1 < q := by dsimp only [q]; linarith
  have hq_lt : q < |d| := by dsimp only [q]; linarith
  have hq_pos : 0 < q := zero_lt_one.trans hq_gt
  let η : ℝ := |d| - q
  have hη_pos : 0 < η := sub_pos.mpr hq_lt
  obtain ⟨ε₀, hε₀_pos, hbound⟩ := Metric.eventually_nhds_iff.mp (hf.isLittleO.bound hη_pos)
  have hstep : ∀ x : ℝ, ‖x - xstar‖ < ε₀ → q * ‖x - xstar‖ ≤ ‖f x - xstar‖ := by
    intro x hx
    have hrem := hbound (by rwa [dist_eq_norm])
    simp only [smul_eq_mul, Real.norm_eq_abs, hfix] at hrem ⊢
    have hrev : |(x - xstar) * d| - |f x - xstar| ≤ |f x - xstar - (x - xstar) * d| := by
      rw [abs_sub_comm (f x - xstar)]
      exact abs_sub_abs_le_abs_sub _ _
    rw [abs_mul] at hrev
    have hle : |x - xstar| * |d| - η * |x - xstar| ≤ |f x - xstar| := by linarith
    have heq : q * |x - xstar| = |x - xstar| * |d| - η * |x - xstar| := by
      dsimp only [η]; ring
    exact heq ▸ hle
  obtain ⟨δ, hδ_pos, hδ⟩ := (isDiscreteLyapunovStable_iff_norm.mp hstab) ε₀ hε₀_pos
  let x₀ : ℝ := xstar + min δ ε₀ / 2
  have hx₀_norm : ‖x₀ - xstar‖ = min δ ε₀ / 2 := by
    have heq : x₀ - xstar = min δ ε₀ / 2 := by dsimp only [x₀]; ring
    rw [heq, Real.norm_of_nonneg (by positivity)]
  have hx₀_pos : 0 < ‖x₀ - xstar‖ := by
    rw [hx₀_norm]
    exact half_pos (lt_min hδ_pos hε₀_pos)
  have hx₀_lt : ‖x₀ - xstar‖ < δ := by
    rw [hx₀_norm]
    linarith [min_le_left δ ε₀, lt_min hδ_pos hε₀_pos]
  have horbit_lt : ∀ n : ℕ, ‖f^[n] x₀ - xstar‖ < ε₀ := hδ x₀ hx₀_lt
  have horbit_ge : ∀ n : ℕ, q ^ n * ‖x₀ - xstar‖ ≤ ‖f^[n] x₀ - xstar‖ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ']
      calc q * q ^ n * ‖x₀ - xstar‖
          = q * (q ^ n * ‖x₀ - xstar‖) := by ring
        _ ≤ q * ‖f^[n] x₀ - xstar‖ := mul_le_mul_of_nonneg_left ih hq_pos.le
        _ ≤ ‖f (f^[n] x₀) - xstar‖ := hstep (f^[n] x₀) (horbit_lt n)
  obtain ⟨N, hN⟩ :=
    ((tendsto_pow_atTop_atTop_of_one_lt hq_gt).eventually_gt_atTop (ε₀ / ‖x₀ - xstar‖)).exists
  have hgt : ε₀ < ‖f^[N] x₀ - xstar‖ :=
    ((div_lt_iff₀ hx₀_pos).mp hN).trans_le (horbit_ge N)
  linarith [horbit_lt N]

end DerivativeCriteria

section LogisticStability

/-- Positive equilibrium fixed point of the deterministic logistic map: for $r \ne 0$,
$L_r(1 - 1 / r) = 1 - 1 / r$. -/
theorem logisticMap_fixedPt {r : ℝ} (hr : r ≠ 0) :
    logisticMap r (1 - 1 / r) = 1 - 1 / r := by
  rw [logisticMap_apply]
  field_simp [hr]
  ring

/-- Derivative of the logistic map $L_r(x) = r x (1 - x)$: for all $r, x \in \mathbb{R}$,
$L_r'(x) = r (1 - 2 x)$. -/
theorem hasDerivAt_logisticMap (r x : ℝ) :
    HasDerivAt (logisticMap r) (r * (1 - 2 * x)) x := by
  rw [logisticMap_def]
  have hd := ((hasDerivAt_id x).const_mul r).mul
    ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x))
  exact hd.congr_deriv (by dsimp only [Pi.sub_apply, id_eq]; ring)

private lemma logisticMap_deriv_at_fixedPt {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (logisticMap r) (2 - r) (1 - 1 / r) := by
  have heq : r * (1 - 2 * (1 - 1 / r)) = 2 - r := by
    field_simp [hr]
    ring
  exact heq ▸ hasDerivAt_logisticMap r (1 - 1 / r)

/-- **Steady-state stability of the deterministic logistic map**: when $1 < r < 3$, the positive
equilibrium $x^* = 1 - 1 / r$ is discrete-time locally asymptotically stable under $L_r$. -/
theorem isDiscreteLocallyAsymptoticallyStable_logisticMap
    {r : ℝ} (hr₁ : 1 < r) (hr₃ : r < 3) :
    IsDiscreteLocallyAsymptoticallyStable (logisticMap r) (1 - 1 / r) := by
  have hr₀ : r ≠ 0 := by linarith
  have habs : |2 - r| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  exact isDiscreteLocallyAsymptoticallyStable_of_abs_deriv_lt_one
    (logisticMap_fixedPt hr₀) (logisticMap_deriv_at_fixedPt hr₀) habs

/-- **Instability of the deterministic logistic map past $r = 3$**: when $3 < r$, the positive
equilibrium $x^* = 1 - 1 / r$ is not discrete-time Lyapunov stable under $L_r$. -/
theorem not_isDiscreteLyapunovStable_logisticMap {r : ℝ} (hr : 3 < r) :
    ¬ IsDiscreteLyapunovStable (logisticMap r) (1 - 1 / r) := by
  have hr₀ : r ≠ 0 := by linarith
  have habs : 1 < |2 - r| := lt_abs.mpr (Or.inr (by linarith))
  exact not_isDiscreteLyapunovStable_of_one_lt_abs_deriv
    (logisticMap_fixedPt hr₀) (logisticMap_deriv_at_fixedPt hr₀) habs

end LogisticStability

section RickerDefinition

/-- The deterministic **Ricker map** $R_r : \mathbb{R} \to \mathbb{R}$ with intrinsic growth rate
$r \in \mathbb{R}$, defined by $R_r(x) = x e^{r (1 - x)}$. -/
noncomputable def rickerMap (r x : ℝ) : ℝ :=
  x * Real.exp (r * (1 - x))

/-- Definitional equality for `Papers.arxiv_2506_10724.rickerMap`. -/
theorem rickerMap_def (r : ℝ) :
    rickerMap r = fun x ↦ x * Real.exp (r * (1 - x)) := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2506_10724.rickerMap`. -/
@[simp, grind =]
theorem rickerMap_apply (r x : ℝ) :
    rickerMap r x = x * Real.exp (r * (1 - x)) := by rfl

/-- For every parameter $r \in \mathbb{R}$, the Ricker map $R_r$ is continuous on $\mathbb{R}$. -/
theorem continuous_rickerMap (r : ℝ) : Continuous (rickerMap r) := by
  rw [rickerMap_def]
  fun_prop

/-- For every parameter $r \in \mathbb{R}$, the Ricker map $R_r$ is Borel measurable. -/
theorem measurable_rickerMap (r : ℝ) : Measurable (rickerMap r) := by
  rw [rickerMap_def]
  fun_prop

/-- The Ricker map $R_r$ fixes $0$: $R_r(0) = 0$. -/
theorem rickerMap_zero (r : ℝ) : rickerMap r 0 = 0 := by
  rw [rickerMap_apply, zero_mul]

/-- The Ricker map $R_r$ fixes $1$: $R_r(1) = 1$. -/
theorem rickerMap_one (r : ℝ) : rickerMap r 1 = 1 := by
  rw [rickerMap_apply, sub_self, mul_zero, Real.exp_zero, mul_one]

/-- Nonnegativity of `Papers.arxiv_2506_10724.rickerMap`: if $0 \le x$, then $0 \le R_r(x)$. -/
theorem rickerMap_nonneg (r : ℝ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ rickerMap r x := by
  rw [rickerMap_apply]
  exact mul_nonneg hx (Real.exp_pos _).le

/-- Strict positivity of `Papers.arxiv_2506_10724.rickerMap`: if $0 < x$, then
$0 < R_r(x)$. -/
theorem rickerMap_pos (r : ℝ) {x : ℝ} (hx : 0 < x) : 0 < rickerMap r x := by
  rw [rickerMap_apply]
  exact mul_pos hx (Real.exp_pos _)

end RickerDefinition

section RickerStabilityAndInvariance

/-- Derivative of the Ricker map $R_r(x) = x e^{r(1 - x)}$: for all $r, x \in \mathbb{R}$,
$R_r'(x) = (1 - r x) e^{r (1 - x)}$. -/
theorem hasDerivAt_rickerMap (r x : ℝ) :
    HasDerivAt (rickerMap r) ((1 - r * x) * Real.exp (r * (1 - x))) x := by
  rw [rickerMap_def]
  have hexp : HasDerivAt (fun t ↦ Real.exp (r * (1 - t))) (Real.exp (r * (1 - x)) * (-r)) x := by
    have hlin : HasDerivAt (fun t ↦ r * (1 - t)) (-r) x := by
      have h := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).const_mul r
      exact h.congr_deriv (by ring)
    exact hlin.exp
  have hprod := (hasDerivAt_id x).mul hexp
  exact hprod.congr_deriv (by dsimp only [id_eq]; ring)

private lemma rickerMap_deriv_at_one (r : ℝ) :
    HasDerivAt (rickerMap r) (1 - r) 1 := by
  have heq : (1 - r * 1) * Real.exp (r * (1 - 1)) = 1 - r := by simp
  exact heq ▸ hasDerivAt_rickerMap r 1

/-- **Steady-state stability of the deterministic Ricker map**: when $0 < r < 2$, the carrying
capacity equilibrium $x^* = 1$ is discrete-time locally asymptotically stable under $R_r$. -/
theorem isDiscreteLocallyAsymptoticallyStable_rickerMap
    {r : ℝ} (hr₀ : 0 < r) (hr₂ : r < 2) :
    IsDiscreteLocallyAsymptoticallyStable (rickerMap r) 1 :=
  isDiscreteLocallyAsymptoticallyStable_of_abs_deriv_lt_one
    (rickerMap_one r) (rickerMap_deriv_at_one r) (abs_lt.mpr ⟨by linarith, by linarith⟩)

/-- **Instability of the deterministic Ricker map for $r > 2$**: when $2 < r$, the equilibrium
$x^* = 1$ is not discrete-time Lyapunov stable under $R_r$. -/
theorem not_isDiscreteLyapunovStable_rickerMap {r : ℝ} (hr : 2 < r) :
    ¬ IsDiscreteLyapunovStable (rickerMap r) 1 :=
  not_isDiscreteLyapunovStable_of_one_lt_abs_deriv
    (rickerMap_one r) (rickerMap_deriv_at_one r) (lt_abs.mpr (Or.inr (by linarith)))

/-- **Instability of the deterministic Ricker map for $r < 0$**: when $r < 0$, the equilibrium
$x^* = 1$ is not discrete-time Lyapunov stable under $R_r$. -/
theorem not_isDiscreteLyapunovStable_rickerMap_of_neg {r : ℝ} (hr : r < 0) :
    ¬ IsDiscreteLyapunovStable (rickerMap r) 1 :=
  not_isDiscreteLyapunovStable_of_one_lt_abs_deriv
    (rickerMap_one r) (rickerMap_deriv_at_one r) (lt_abs.mpr (Or.inl (by linarith)))

/-- **Global maximum of the Ricker map**: for $0 < r$ and every $x \in \mathbb{R}$,
$R_r(x) \le R_r(1 / r)$. -/
theorem rickerMap_le_rickerMap_inv {r : ℝ} (hr : 0 < r) (x : ℝ) :
    rickerMap r x ≤ rickerMap r (1 / r) := by
  have hu_le : r * x * Real.exp (1 - r * x) ≤ 1 := by
    have hexp_le : r * x ≤ Real.exp (r * x - 1) := by
      simpa using Real.add_one_le_exp (r * x - 1)
    calc r * x * Real.exp (1 - r * x)
        ≤ Real.exp (r * x - 1) * Real.exp (1 - r * x) :=
          mul_le_mul_of_nonneg_right hexp_le (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hM_nonneg : 0 ≤ rickerMap r (1 / r) := rickerMap_nonneg r (one_div_pos.mpr hr).le
  have hid : rickerMap r x = r * x * Real.exp (1 - r * x) * rickerMap r (1 / r) := by
    rw [rickerMap_apply, rickerMap_apply]
    have hmul : Real.exp (1 - r * x) * Real.exp (r * (1 - 1 / r)) = Real.exp (r * (1 - x)) := by
      rw [← Real.exp_add]
      congr 1
      field_simp [hr.ne']
      ring
    calc x * Real.exp (r * (1 - x))
        = (r * x) * (1 / r) * Real.exp (r * (1 - x)) := by
          field_simp [hr.ne']
      _ = r * x * (1 / r) * (Real.exp (1 - r * x) * Real.exp (r * (1 - 1 / r))) := by
          rw [hmul]
      _ = r * x * Real.exp (1 - r * x) * ((1 / r) * Real.exp (r * (1 - 1 / r))) := by ring
  rw [hid]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hu_le hM_nonneg

/-- **Forward invariance of the absorbing interval**: for $0 < r$, the Ricker map $R_r$ maps
$[0, R_r(1 / r)]$ into itself. -/
theorem mapsTo_rickerMap_Icc {r : ℝ} (hr : 0 < r) :
    MapsTo (rickerMap r) (Icc 0 (rickerMap r (1 / r))) (Icc 0 (rickerMap r (1 / r))) :=
  fun x hx ↦ ⟨rickerMap_nonneg r hx.1, rickerMap_le_rickerMap_inv hr x⟩

end RickerStabilityAndInvariance

section RickerPeriodThreeAndChaos

private lemma three_mul_sub_one_lt_exp_sub_one {r : ℝ} (hr : 7 / 2 ≤ r) :
    3 * r - 1 < Real.exp (r - 1) := by
  have hexp_half : (10 : ℝ) < Real.exp (5 / 2) := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 2) 5
    have hval : ∑ i ∈ Finset.range 5, (5 / 2 : ℝ) ^ i / (i.factorial : ℝ) = 4169 / 384 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
      norm_num [Nat.factorial]
    rw [hval] at hsum
    linarith
  have ht_nonneg : 0 ≤ r - 7 / 2 := sub_nonneg.mpr hr
  have hexp_t : 1 + (r - 7 / 2) ≤ Real.exp (r - 7 / 2) := by
    linarith [Real.add_one_le_exp (r - 7 / 2)]
  have hexp_split : Real.exp (r - 1) = Real.exp (5 / 2) * Real.exp (r - 7 / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp_split]
  have h1 : 3 * r - 1 < 10 * (1 + (r - 7 / 2)) := by linarith
  have h2 : 10 * (1 + (r - 7 / 2)) ≤ Real.exp (5 / 2) * Real.exp (r - 7 / 2) :=
    mul_le_mul hexp_half.le hexp_t (by positivity) (by positivity)
  exact h1.trans_le h2

private lemma rickerMap_inv_eq {r : ℝ} (hr : 0 < r) :
    rickerMap r (1 / r) = Real.exp (r - 1) / r := by
  rw [rickerMap_apply]
  have harg : r * (1 - 1 / r) = r - 1 := by
    field_simp [hr.ne']
  rw [harg]
  ring

private lemma one_lt_rickerMap_inv {r : ℝ} (hr : 7 / 2 ≤ r) :
    1 < rickerMap r (1 / r) := by
  have hr_pos : 0 < r := by linarith
  rw [rickerMap_inv_eq hr_pos, one_lt_div hr_pos]
  have hlt := three_mul_sub_one_lt_exp_sub_one hr
  linarith

private lemma rickerMap_iterate_two_inv_eq {r : ℝ} (hr : 0 < r) :
    (rickerMap r)^[2] (1 / r) = Real.exp (2 * r - 1 - Real.exp (r - 1)) / r := by
  change rickerMap r (rickerMap r (1 / r)) = _
  rw [rickerMap_inv_eq hr, rickerMap_apply]
  have harg : r * (1 - Real.exp (r - 1) / r) = r - Real.exp (r - 1) := by
    field_simp [hr.ne']
  rw [harg, div_mul_eq_mul_div, ← Real.exp_add]
  congr 2
  ring

private lemma rickerMap_iterate_two_lt_inv {r : ℝ} (hr : 7 / 2 ≤ r) :
    (rickerMap r)^[2] (1 / r) < 1 / r := by
  have hr_pos : 0 < r := by linarith
  rw [rickerMap_iterate_two_inv_eq hr_pos]
  refine div_lt_div_of_pos_right ?_ hr_pos
  rw [Real.exp_lt_one_iff]
  have hlt := three_mul_sub_one_lt_exp_sub_one hr
  linarith

private lemma rickerMap_iterate_three_lt_inv {r : ℝ} (hr : 7 / 2 ≤ r) :
    (rickerMap r)^[3] (1 / r) < 1 / r := by
  have hr_pos : 0 < r := by linarith
  have hx₂_pos : 0 < (rickerMap r)^[2] (1 / r) := by
    change 0 < rickerMap r (rickerMap r (1 / r))
    exact rickerMap_pos r (rickerMap_pos r (one_div_pos.mpr hr_pos))
  have hlt1 : (rickerMap r)^[3] (1 / r) < (rickerMap r)^[2] (1 / r) * Real.exp r := by
    change rickerMap r ((rickerMap r)^[2] (1 / r)) < _
    rw [rickerMap_apply]
    refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) hx₂_pos
    have hrx₂ : 0 < r * (rickerMap r)^[2] (1 / r) := mul_pos hr_pos hx₂_pos
    linarith
  have heq : (rickerMap r)^[2] (1 / r) * Real.exp r =
      Real.exp (3 * r - 1 - Real.exp (r - 1)) / r := by
    rw [rickerMap_iterate_two_inv_eq hr_pos, div_mul_eq_mul_div, ← Real.exp_add]
    congr 2
    ring
  have hlt2 : Real.exp (3 * r - 1 - Real.exp (r - 1)) / r < 1 / r := by
    refine div_lt_div_of_pos_right ?_ hr_pos
    rw [Real.exp_lt_one_iff]
    linarith [three_mul_sub_one_lt_exp_sub_one hr]
  exact hlt1.trans (heq ▸ hlt2)

/-- **Existence of a period-3 orbit for the Ricker map**: for $r \ge 7 / 2$, there exists a point
$p \in [0, R_r(1 / r)]$ of minimal dynamical period $3$ under $R_r$. -/
theorem exists_minimalPeriod_three_rickerMap {r : ℝ} (hr : 7 / 2 ≤ r) :
    ∃ p ∈ Icc 0 (rickerMap r (1 / r)), minimalPeriod (rickerMap r) p = 3 := by
  have hr_pos : 0 < r := by linarith
  have hc_pos : 0 < 1 / r := one_div_pos.mpr hr_pos
  have hc_lt_one : 1 / r < 1 := (div_lt_one hr_pos).mpr (by linarith)
  have hM_gt_one : 1 < rickerMap r (1 / r) := one_lt_rickerMap_inv hr
  have hfM_lt_c : rickerMap r (rickerMap r (1 / r)) < 1 / r := by
    simpa [Function.iterate_succ_apply'] using rickerMap_iterate_two_lt_inv hr
  have hc_mem1 : (1 / r) ∈ Icc (rickerMap r (rickerMap r (1 / r))) (rickerMap r 1) :=
    ⟨hfM_lt_c.le, by rw [rickerMap_one]; exact hc_lt_one.le⟩
  obtain ⟨u, hu_mem, hfu⟩ :=
    intermediate_value_Icc' hM_gt_one.le (continuous_rickerMap r).continuousOn hc_mem1
  have hu_gt_one : 1 < u := hu_mem.1.lt_of_ne fun h ↦ by
    rw [← h, rickerMap_one] at hfu
    exact hc_lt_one.ne hfu.symm
  have hu_lt_M : u < rickerMap r (1 / r) := hu_mem.2.lt_of_ne fun h ↦ by
    rw [h] at hfu
    exact hfM_lt_c.ne hfu
  have hu_mem2 : u ∈ Icc (rickerMap r 1) (rickerMap r (1 / r)) :=
    ⟨by rw [rickerMap_one]; exact hu_gt_one.le, hu_lt_M.le⟩
  obtain ⟨w, hw_mem, hfw⟩ :=
    intermediate_value_Icc' hc_lt_one.le (continuous_rickerMap r).continuousOn hu_mem2
  have hc_lt_w : 1 / r < w := hw_mem.1.lt_of_ne fun h ↦ by
    rw [← h] at hfw
    exact hu_lt_M.ne hfw.symm
  have hw_lt_one : w < 1 := hw_mem.2.lt_of_ne fun h ↦ by
    rw [h, rickerMap_one] at hfw
    exact hu_gt_one.ne hfw
  let g : ℝ → ℝ := (rickerMap r)^[3]
  have hg_cont : ContinuousOn g (Icc (1 / r) w) :=
    ((continuous_rickerMap r).iterate 3).continuousOn
  have hgc_lt : g (1 / r) < 1 / r := rickerMap_iterate_three_lt_inv hr
  have hgw_eq : g w = rickerMap r (1 / r) := by
    change rickerMap r (rickerMap r (rickerMap r w)) = rickerMap r (1 / r)
    rw [hfw, hfu]
  have hw_lt_gw : w < g w := by
    rw [hgw_eq]
    exact hw_lt_one.trans hM_gt_one
  have hself : IsSelfCovering g (Icc (1 / r) w) :=
    coversInterval_Icc_of_le_of_le hc_lt_w.le hg_cont hgc_lt.le hw_lt_gw.le
  obtain ⟨p, hp_mem, hfp⟩ :=
    exists_mem_Icc_isFixedPt_of_isSelfCovering hc_lt_w.le hg_cont hself
  have hp_pos : 0 < p := hc_pos.trans_le hp_mem.1
  have hp_lt_one : p < 1 := hp_mem.2.trans_lt hw_lt_one
  have hp_in_Icc : p ∈ Icc 0 (rickerMap r (1 / r)) :=
    ⟨hp_pos.le, hp_lt_one.le.trans hM_gt_one.le⟩
  have hper3 : IsPeriodicPt (rickerMap r) 3 p := hfp
  have hnot1 : ¬ IsFixedPt (rickerMap r) p := by
    intro hfix
    have hgt : p < rickerMap r p := by
      rw [rickerMap_apply]
      have hexp_gt : 1 < Real.exp (r * (1 - p)) :=
        Real.one_lt_exp_iff.mpr (mul_pos hr_pos (sub_pos.mpr hp_lt_one))
      simpa only [mul_one] using mul_lt_mul_of_pos_left hexp_gt hp_pos
    exact hgt.ne hfix.eq.symm
  have hdvd : minimalPeriod (rickerMap r) p ∣ 3 := hper3.minimalPeriod_dvd
  have hpos : 0 < minimalPeriod (rickerMap r) p := hper3.minimalPeriod_pos (by decide)
  have hle : minimalPeriod (rickerMap r) p ≤ 3 := hper3.minimalPeriod_le (by decide)
  have hne1 : minimalPeriod (rickerMap r) p ≠ 1 := by
    rwa [Ne, minimalPeriod_eq_one_iff_isFixedPt]
  have hne2 : minimalPeriod (rickerMap r) p ≠ 2 := fun h2 ↦ by
    rw [h2] at hdvd
    omega
  exact ⟨p, hp_in_Icc, by omega⟩

/-- **All positive minimal periods in the invariant interval for the Ricker map**: for $r \ge 7 / 2$
and every integer $n \ge 1$, there exists $z \in [0, R_r(1 / r)]$ of minimal period $n$ under $R_r$.
-/
theorem exists_mem_Icc_minimalPeriod_rickerMap {r : ℝ} (hr : 7 / 2 ≤ r) {n : ℕ} (hn : 1 ≤ n) :
    ∃ z ∈ Icc 0 (rickerMap r (1 / r)), minimalPeriod (rickerMap r) z = n := by
  have hr_pos : 0 < r := by linarith
  obtain ⟨p, hp_mem, hp_per⟩ := exists_minimalPeriod_three_rickerMap hr
  obtain ⟨z, hz_mem, hz_per⟩ :=
    exists_mem_Icc_minimalPeriod_of_minimalPeriod_three (continuous_rickerMap r) hp_per hn
  have hmaps := mapsTo_rickerMap_Icc hr_pos
  have hp1 : rickerMap r p ∈ Icc 0 (rickerMap r (1 / r)) := hmaps hp_mem
  have hp2 : (rickerMap r)^[2] p ∈ Icc 0 (rickerMap r (1 / r)) := (hmaps.iterate 2) hp_mem
  have hsub :
      Icc (min p (min (rickerMap r p) ((rickerMap r)^[2] p)))
          (max p (max (rickerMap r p) ((rickerMap r)^[2] p))) ⊆
        Icc 0 (rickerMap r (1 / r)) :=
    Icc_subset_Icc (le_min hp_mem.1 (le_min hp1.1 hp2.1))
      (max_le hp_mem.2 (max_le hp1.2 hp2.2))
  exact ⟨z, hsub hz_mem, hz_per⟩

/-- **All positive minimal periods for the Ricker map**: for $r \ge 7 / 2$ and every integer
$n \ge 1$, there exists $z \in \mathbb{R}$ of minimal period $n$ under $R_r$. -/
theorem forall_minimalPeriod_rickerMap {r : ℝ} (hr : 7 / 2 ≤ r) {n : ℕ} (hn : 1 ≤ n) :
    ∃ z : ℝ, minimalPeriod (rickerMap r) z = n :=
  let ⟨p, _, hp_per⟩ := exists_minimalPeriod_three_rickerMap hr
  exists_minimalPeriod_of_minimalPeriod_three (continuous_rickerMap r) ⟨p, hp_per⟩ hn

/-- **Li--Yorke chaos and positive topological entropy for the Ricker map**: for $r \ge 7 / 2$,
the Ricker map $R_r$ on $[0, R_r(1 / r)]$ has cover entropy at least $(\log 2) / 3$ and is
Li--Yorke chaotic on $[0, R_r(1 / r)]$. -/
theorem isLiYorkeChaoticOn_rickerMap {r : ℝ} (hr : 7 / 2 ≤ r) :
    ((Real.log 2 / 3 : ℝ) : EReal) ≤ coverEntropy (rickerMap r) (Icc 0 (rickerMap r (1 / r))) ∧
      IsLiYorkeChaoticOn (rickerMap r) (Icc 0 (rickerMap r (1 / r))) := by
  have hr_pos : 0 < r := by linarith
  obtain ⟨p, hp_mem, hp_per⟩ := exists_minimalPeriod_three_rickerMap hr
  have hres := le_coverEntropy_and_isLiYorkeChaoticOn_of_minimalPeriod_three_of_mapsTo
    (continuous_rickerMap r).continuousOn (mapsTo_rickerMap_Icc hr_pos) hp_mem hp_per
  exact ⟨hres.1, hres.2.2⟩

end RickerPeriodThreeAndChaos

end Papers.arxiv_2506_10724
