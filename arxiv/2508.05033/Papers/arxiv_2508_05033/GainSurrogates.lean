module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingze Ding, Zijian Zhou, Yuping Zhao,
   Bingli Jiao, "Energy Efficiency Optimization for Movable Antenna-Aided Communication
   Systems", arXiv:2508.05033 (v1), https://arxiv.org/abs/2508.05033v1, DOI:
   https://doi.org/10.1109/iWRFAT65352.2025.11103250. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2508_05033.ChannelModel

import PaperLib.Optimization.Fractional.DinkelbachFractional
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Closed-Form MRC Gain Power, Derivatives, Curvature Bound, and Quadratic Surrogates

This module formalizes the closed-form Maximum Ratio Combining (MRC) received signal power, its
first and second derivatives with respect to movable antenna position, the uniform curvature bound,
and the concave/convex quadratic Taylor surrogates from Section III-B and Appendix B of
`arXiv:2508.05033v1` ("Energy Efficiency Optimization for Movable Antenna-Aided Communication
Systems" by Jingze Ding, Zijian Zhou, Yuping Zhao, and Bingli Jiao) under standard Lean axioms.

## Main declarations

- **Closed-form MRC gain power, derivatives, and curvature bound**:
  - `Papers.arxiv_2508_05033.DownlinkConfig.gainPower`,
    `Papers.arxiv_2508_05033.DownlinkConfig.gainPower_def`,
    `Papers.arxiv_2508_05033.DownlinkConfig.gainPower_nonneg`, and
    `Papers.arxiv_2508_05033.DownlinkConfig.gainPower_eq_closedForm`: MRC received signal power
    $h(x) = P_{\mathrm{t}} \|\mathbf{h}(x)\|_2^2$ and its closed-form harmonic expansion.
  - `Papers.arxiv_2508_05033.DownlinkConfig.gainPowerDeriv`,
    `Papers.arxiv_2508_05033.DownlinkConfig.gainPowerDeriv_def`,
    `Papers.arxiv_2508_05033.DownlinkConfig.hasDerivAt_gainPower`,
    `Papers.arxiv_2508_05033.DownlinkConfig.gainPowerSecondDeriv`,
    `Papers.arxiv_2508_05033.DownlinkConfig.gainPowerSecondDeriv_def`, and
    `Papers.arxiv_2508_05033.DownlinkConfig.hasDerivAt_gainPowerDeriv`: exact first and second
    derivatives of $h(x)$ with respect to movable antenna position $x$.
  - `Papers.arxiv_2508_05033.DownlinkConfig.gainPowerCurvatureBound`,
    `Papers.arxiv_2508_05033.DownlinkConfig.gainPowerCurvatureBound_def`,
    `Papers.arxiv_2508_05033.DownlinkConfig.gainPowerCurvatureBound_nonneg`, and
    `Papers.arxiv_2508_05033.DownlinkConfig.abs_gainPowerSecondDeriv_le`: global uniform bound
    $\varepsilon \ge |h''(x)|$.
- **Quadratic Taylor surrogates**:
  - `Papers.arxiv_2508_05033.DownlinkConfig.gainPowerLowerSurrogate`,
    `Papers.arxiv_2508_05033.DownlinkConfig.gainPowerLowerSurrogate_def`,
    `Papers.arxiv_2508_05033.DownlinkConfig.gainPowerUpperSurrogate`, and
    `Papers.arxiv_2508_05033.DownlinkConfig.gainPowerUpperSurrogate_def`: quadratic minorant
    $h_{\mathrm{lb}}^i(x)$ and majorant $h_{\mathrm{ub}}^i(x)$.
  - `Papers.arxiv_2508_05033.DownlinkConfig.gainPowerLowerSurrogate_self`,
    `Papers.arxiv_2508_05033.DownlinkConfig.gainPowerUpperSurrogate_self`,
    `Papers.arxiv_2508_05033.DownlinkConfig.gainPowerLowerSurrogate_le`,
    `Papers.arxiv_2508_05033.DownlinkConfig.le_gainPowerUpperSurrogate`,
    `Papers.arxiv_2508_05033.DownlinkConfig.concaveOn_gainPowerLowerSurrogate`, and
    `Papers.arxiv_2508_05033.DownlinkConfig.convexOn_gainPowerUpperSurrogate`: exact tangency,
    global minorization/majorization, and concavity/convexity.

## Source correspondence

Formalizes the closed-form MRC gain power expansion, first and second position derivatives,
uniform curvature bound $\varepsilon$, and quadratic surrogates in Section III-B and Appendix B of
`MA_EE.tex` (`arXiv:2508.05033v1`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2508_05033

namespace DownlinkConfig

/-! ### Closed-Form Gain Power, Derivatives, and Curvature Bound -/

/-- Effective MRC received signal power
$h(x) = P_{\mathrm{t}} \|\mathbf{h}(x)\|_2^2$ at movable antenna position $x$. -/
noncomputable def gainPower (cfg : DownlinkConfig) (x : ℝ) : ℝ :=
  cfg.Pt * ‖channelVec cfg.G cfg.lam cfg.vartheta x‖ ^ 2

/-- Definitional unfolding lemma for `DownlinkConfig.gainPower`. -/
lemma gainPower_def (cfg : DownlinkConfig) (x : ℝ) :
    cfg.gainPower x = cfg.Pt * ‖channelVec cfg.G cfg.lam cfg.vartheta x‖ ^ 2 :=
  rfl

/-- Effective MRC received signal power is nonnegative whenever $P_{\mathrm{t}} \ge 0$. -/
lemma gainPower_nonneg (cfg : DownlinkConfig) (hPt : 0 ≤ cfg.Pt) (x : ℝ) :
    0 ≤ cfg.gainPower x :=
  mul_nonneg hPt (sq_nonneg _)

/-- Exact closed-form trigonometric expansion of $h(x) = P_{\mathrm{t}} \|\mathbf{h}(x)\|_2^2$
into total path gain energy $P_{\mathrm{t}} X$ plus pairwise path cross-correlation harmonics. -/
theorem gainPower_eq_closedForm (cfg : DownlinkConfig) (x : ℝ) :
    cfg.gainPower x =
      cfg.Pt * totalChannelEnergy cfg.G +
        ∑ a : Fin cfg.L, ∑ b ∈ Finset.Ioi a,
          2 * cfg.Pt * ‖pathCrossCorr cfg.G a b‖ *
            Real.cos (2 * Real.pi / cfg.lam * x * (cfg.vartheta b - cfg.vartheta a) +
              Complex.arg (pathCrossCorr cfg.G a b)) := by
  rw [gainPower_def, normSq_channelVec_eq_closedForm, channelGainClosedForm_def, mul_add]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

/-- First derivative $\frac{\mathrm{d}h(x)}{\mathrm{d}x}$ of the effective MRC received signal
power with respect to movable antenna position $x$. -/
noncomputable def gainPowerDeriv (cfg : DownlinkConfig) (x : ℝ) : ℝ :=
  ∑ a : Fin cfg.L, ∑ b ∈ Finset.Ioi a,
    -(4 * Real.pi * cfg.Pt * ‖pathCrossCorr cfg.G a b‖ * (cfg.vartheta b - cfg.vartheta a) /
      cfg.lam) *
      Real.sin (2 * Real.pi / cfg.lam * x * (cfg.vartheta b - cfg.vartheta a) +
        Complex.arg (pathCrossCorr cfg.G a b))

/-- Definitional unfolding lemma for `DownlinkConfig.gainPowerDeriv`. -/
lemma gainPowerDeriv_def (cfg : DownlinkConfig) (x : ℝ) :
    cfg.gainPowerDeriv x =
      ∑ a : Fin cfg.L, ∑ b ∈ Finset.Ioi a,
        -(4 * Real.pi * cfg.Pt * ‖pathCrossCorr cfg.G a b‖ * (cfg.vartheta b - cfg.vartheta a) /
          cfg.lam) *
          Real.sin (2 * Real.pi / cfg.lam * x * (cfg.vartheta b - cfg.vartheta a) +
            Complex.arg (pathCrossCorr cfg.G a b)) :=
  rfl

private lemma hasDerivAt_const_mul_cos_affine (c ω φ x : ℝ) :
    HasDerivAt (fun y => c * Real.cos (ω * y + φ))
      (-(c * ω) * Real.sin (ω * x + φ)) x := by
  have h1 : HasDerivAt (fun y => ω * y + φ) (ω * 1) x :=
    ((hasDerivAt_id x).const_mul ω).add_const φ
  have h2 := HasDerivAt.comp x (Real.hasDerivAt_cos (ω * x + φ)) h1
  convert h2.const_mul c using 1
  · rfl
  · ring

private lemma hasDerivAt_const_mul_sin_affine (c ω φ x : ℝ) :
    HasDerivAt (fun y => c * Real.sin (ω * y + φ))
      ((c * ω) * Real.cos (ω * x + φ)) x := by
  have h1 : HasDerivAt (fun y => ω * y + φ) (ω * 1) x :=
    ((hasDerivAt_id x).const_mul ω).add_const φ
  have h2 := HasDerivAt.comp x (Real.hasDerivAt_sin (ω * x + φ)) h1
  convert h2.const_mul c using 1
  · rfl
  · ring

/-- Exact derivative relation `HasDerivAt cfg.gainPower (cfg.gainPowerDeriv x) x`. -/
theorem hasDerivAt_gainPower (cfg : DownlinkConfig) (x : ℝ) :
    HasDerivAt cfg.gainPower (cfg.gainPowerDeriv x) x := by
  have hfun :
      cfg.gainPower = fun y =>
        cfg.Pt * totalChannelEnergy cfg.G +
          ∑ a : Fin cfg.L, ∑ b ∈ Finset.Ioi a,
            2 * cfg.Pt * ‖pathCrossCorr cfg.G a b‖ *
              Real.cos (2 * Real.pi / cfg.lam * (cfg.vartheta b - cfg.vartheta a) * y +
                Complex.arg (pathCrossCorr cfg.G a b)) := by
    ext y
    rw [cfg.gainPower_eq_closedForm]
    congr 1
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [show 2 * Real.pi / cfg.lam * y * (cfg.vartheta b - cfg.vartheta a) =
      2 * Real.pi / cfg.lam * (cfg.vartheta b - cfg.vartheta a) * y by ring]
  rw [hfun]
  have hsum :
      HasDerivAt
        (fun y => ∑ a : Fin cfg.L, ∑ b ∈ Finset.Ioi a,
          2 * cfg.Pt * ‖pathCrossCorr cfg.G a b‖ *
            Real.cos (2 * Real.pi / cfg.lam * (cfg.vartheta b - cfg.vartheta a) * y +
              Complex.arg (pathCrossCorr cfg.G a b)))
        (cfg.gainPowerDeriv x) x := by
    have hderiv_fun :
        cfg.gainPowerDeriv x =
          ∑ a : Fin cfg.L, ∑ b ∈ Finset.Ioi a,
            -(4 * Real.pi * cfg.Pt * ‖pathCrossCorr cfg.G a b‖ *
              (cfg.vartheta b - cfg.vartheta a) / cfg.lam) *
              Real.sin (2 * Real.pi / cfg.lam * (cfg.vartheta b - cfg.vartheta a) * x +
                Complex.arg (pathCrossCorr cfg.G a b)) := by
      rw [gainPowerDeriv_def]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [show 2 * Real.pi / cfg.lam * x * (cfg.vartheta b - cfg.vartheta a) =
        2 * Real.pi / cfg.lam * (cfg.vartheta b - cfg.vartheta a) * x by ring]
    rw [hderiv_fun]
    refine HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ => ?_
    have hterm := hasDerivAt_const_mul_cos_affine
      (2 * cfg.Pt * ‖pathCrossCorr cfg.G a b‖)
      (2 * Real.pi / cfg.lam * (cfg.vartheta b - cfg.vartheta a))
      (Complex.arg (pathCrossCorr cfg.G a b)) x
    have hring :
        -(2 * cfg.Pt * ‖pathCrossCorr cfg.G a b‖ *
            (2 * Real.pi / cfg.lam * (cfg.vartheta b - cfg.vartheta a))) =
          -(4 * Real.pi * cfg.Pt * ‖pathCrossCorr cfg.G a b‖ *
            (cfg.vartheta b - cfg.vartheta a) / cfg.lam) := by
      ring
    rw [hring] at hterm
    exact hterm
  have hadd := (hasDerivAt_const x (cfg.Pt * totalChannelEnergy cfg.G)).add hsum
  convert hadd using 1
  simp

/-- Second derivative $\frac{\mathrm{d}^2 h(x)}{\mathrm{d}x^2}$ of the effective MRC received
signal power with respect to movable antenna position $x$. -/
noncomputable def gainPowerSecondDeriv (cfg : DownlinkConfig) (x : ℝ) : ℝ :=
  ∑ a : Fin cfg.L, ∑ b ∈ Finset.Ioi a,
    -(8 * Real.pi ^ 2 * cfg.Pt * ‖pathCrossCorr cfg.G a b‖ *
      (cfg.vartheta b - cfg.vartheta a) ^ 2 / cfg.lam ^ 2) *
      Real.cos (2 * Real.pi / cfg.lam * x * (cfg.vartheta b - cfg.vartheta a) +
        Complex.arg (pathCrossCorr cfg.G a b))

/-- Definitional unfolding lemma for `DownlinkConfig.gainPowerSecondDeriv`. -/
lemma gainPowerSecondDeriv_def (cfg : DownlinkConfig) (x : ℝ) :
    cfg.gainPowerSecondDeriv x =
      ∑ a : Fin cfg.L, ∑ b ∈ Finset.Ioi a,
        -(8 * Real.pi ^ 2 * cfg.Pt * ‖pathCrossCorr cfg.G a b‖ *
          (cfg.vartheta b - cfg.vartheta a) ^ 2 / cfg.lam ^ 2) *
          Real.cos (2 * Real.pi / cfg.lam * x * (cfg.vartheta b - cfg.vartheta a) +
            Complex.arg (pathCrossCorr cfg.G a b)) :=
  rfl

/-- Exact second-derivative relation `HasDerivAt cfg.gainPowerDeriv (cfg.gainPowerSecondDeriv x) x`.
-/
theorem hasDerivAt_gainPowerDeriv (cfg : DownlinkConfig) (x : ℝ) :
    HasDerivAt cfg.gainPowerDeriv (cfg.gainPowerSecondDeriv x) x := by
  have hfun :
      cfg.gainPowerDeriv = fun y =>
        ∑ a : Fin cfg.L, ∑ b ∈ Finset.Ioi a,
          -(4 * Real.pi * cfg.Pt * ‖pathCrossCorr cfg.G a b‖ *
            (cfg.vartheta b - cfg.vartheta a) / cfg.lam) *
            Real.sin (2 * Real.pi / cfg.lam * (cfg.vartheta b - cfg.vartheta a) * y +
              Complex.arg (pathCrossCorr cfg.G a b)) := by
    ext y
    rw [gainPowerDeriv_def]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [show 2 * Real.pi / cfg.lam * y * (cfg.vartheta b - cfg.vartheta a) =
      2 * Real.pi / cfg.lam * (cfg.vartheta b - cfg.vartheta a) * y by ring]
  have hderiv_fun :
      cfg.gainPowerSecondDeriv x =
        ∑ a : Fin cfg.L, ∑ b ∈ Finset.Ioi a,
          -(8 * Real.pi ^ 2 * cfg.Pt * ‖pathCrossCorr cfg.G a b‖ *
            (cfg.vartheta b - cfg.vartheta a) ^ 2 / cfg.lam ^ 2) *
            Real.cos (2 * Real.pi / cfg.lam * (cfg.vartheta b - cfg.vartheta a) * x +
              Complex.arg (pathCrossCorr cfg.G a b)) := by
    rw [gainPowerSecondDeriv_def]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [show 2 * Real.pi / cfg.lam * x * (cfg.vartheta b - cfg.vartheta a) =
      2 * Real.pi / cfg.lam * (cfg.vartheta b - cfg.vartheta a) * x by ring]
  rw [hfun, hderiv_fun]
  refine HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ => ?_
  have hterm := hasDerivAt_const_mul_sin_affine
    (-(4 * Real.pi * cfg.Pt * ‖pathCrossCorr cfg.G a b‖ *
      (cfg.vartheta b - cfg.vartheta a) / cfg.lam))
    (2 * Real.pi / cfg.lam * (cfg.vartheta b - cfg.vartheta a))
    (Complex.arg (pathCrossCorr cfg.G a b)) x
  have hring :
      -(4 * Real.pi * cfg.Pt * ‖pathCrossCorr cfg.G a b‖ *
          (cfg.vartheta b - cfg.vartheta a) / cfg.lam) *
          (2 * Real.pi / cfg.lam * (cfg.vartheta b - cfg.vartheta a)) =
        -(8 * Real.pi ^ 2 * cfg.Pt * ‖pathCrossCorr cfg.G a b‖ *
          (cfg.vartheta b - cfg.vartheta a) ^ 2 / cfg.lam ^ 2) := by
    ring
  rw [hring] at hterm
  exact hterm

/-- Closed-form global curvature bound
$\varepsilon = \sum_{a < b} \frac{8 \pi^2 P_{\mathrm{t}} |Y_{ab}| \vartheta_{ab}^2}{\lambda^2}$
for $|h''(x)|$. -/
noncomputable def gainPowerCurvatureBound (cfg : DownlinkConfig) : ℝ :=
  ∑ a : Fin cfg.L, ∑ b ∈ Finset.Ioi a,
    8 * Real.pi ^ 2 * cfg.Pt * ‖pathCrossCorr cfg.G a b‖ *
      (cfg.vartheta b - cfg.vartheta a) ^ 2 / cfg.lam ^ 2

/-- Definitional unfolding lemma for `DownlinkConfig.gainPowerCurvatureBound`. -/
lemma gainPowerCurvatureBound_def (cfg : DownlinkConfig) :
    cfg.gainPowerCurvatureBound =
      ∑ a : Fin cfg.L, ∑ b ∈ Finset.Ioi a,
        8 * Real.pi ^ 2 * cfg.Pt * ‖pathCrossCorr cfg.G a b‖ *
          (cfg.vartheta b - cfg.vartheta a) ^ 2 / cfg.lam ^ 2 :=
  rfl

/-- The curvature bound `gainPowerCurvatureBound` is nonnegative whenever $P_{\mathrm{t}} \ge 0$. -/
lemma gainPowerCurvatureBound_nonneg (cfg : DownlinkConfig) (hPt : 0 ≤ cfg.Pt) :
    0 ≤ cfg.gainPowerCurvatureBound := by
  rw [gainPowerCurvatureBound_def]
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_
  positivity

/-- Uniform bound $|h''(x)| \le \varepsilon$ on the second derivative of the MRC gain power
whenever $P_{\mathrm{t}} \ge 0$. -/
theorem abs_gainPowerSecondDeriv_le (cfg : DownlinkConfig) (hPt : 0 ≤ cfg.Pt) (x : ℝ) :
    |cfg.gainPowerSecondDeriv x| ≤ cfg.gainPowerCurvatureBound := by
  rw [gainPowerSecondDeriv_def, gainPowerCurvatureBound_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun a _ => ?_
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun b _ => ?_
  set c : ℝ :=
    8 * Real.pi ^ 2 * cfg.Pt * ‖pathCrossCorr cfg.G a b‖ *
      (cfg.vartheta b - cfg.vartheta a) ^ 2 / cfg.lam ^ 2
  have hc : 0 ≤ c := by positivity
  rw [abs_mul, abs_neg, abs_of_nonneg hc]
  exact mul_le_of_le_one_right hc (Real.abs_cos_le_one _)

/-! ### Quadratic Taylor Surrogates for Gain Power -/

/-- Concave quadratic lower surrogate
$h_{\mathrm{lb}}(x) = h(x^0) + h'(x^0)(x - x^0) - \frac{\varepsilon}{2}(x - x^0)^2$. -/
noncomputable def gainPowerLowerSurrogate (cfg : DownlinkConfig) (eps x0 x : ℝ) : ℝ :=
  cfg.gainPower x0 + cfg.gainPowerDeriv x0 * (x - x0) - (eps / 2) * (x - x0) ^ 2

/-- Definitional unfolding lemma for `DownlinkConfig.gainPowerLowerSurrogate`. -/
lemma gainPowerLowerSurrogate_def (cfg : DownlinkConfig) (eps x0 x : ℝ) :
    cfg.gainPowerLowerSurrogate eps x0 x =
      cfg.gainPower x0 + cfg.gainPowerDeriv x0 * (x - x0) - (eps / 2) * (x - x0) ^ 2 :=
  rfl

/-- Convex quadratic upper surrogate
$h_{\mathrm{ub}}(x) = h(x^0) + h'(x^0)(x - x^0) + \frac{\varepsilon}{2}(x - x^0)^2$. -/
noncomputable def gainPowerUpperSurrogate (cfg : DownlinkConfig) (eps x0 x : ℝ) : ℝ :=
  cfg.gainPower x0 + cfg.gainPowerDeriv x0 * (x - x0) + (eps / 2) * (x - x0) ^ 2

/-- Definitional unfolding lemma for `DownlinkConfig.gainPowerUpperSurrogate`. -/
lemma gainPowerUpperSurrogate_def (cfg : DownlinkConfig) (eps x0 x : ℝ) :
    cfg.gainPowerUpperSurrogate eps x0 x =
      cfg.gainPower x0 + cfg.gainPowerDeriv x0 * (x - x0) + (eps / 2) * (x - x0) ^ 2 :=
  rfl

/-- Exact tangency of `gainPowerLowerSurrogate` at the expansion center $x^0$. -/
@[simp]
lemma gainPowerLowerSurrogate_self (cfg : DownlinkConfig) (eps x0 : ℝ) :
    cfg.gainPowerLowerSurrogate eps x0 x0 = cfg.gainPower x0 := by
  simp [gainPowerLowerSurrogate_def]

/-- Exact tangency of `gainPowerUpperSurrogate` at the expansion center $x^0$. -/
@[simp]
lemma gainPowerUpperSurrogate_self (cfg : DownlinkConfig) (eps x0 : ℝ) :
    cfg.gainPowerUpperSurrogate eps x0 x0 = cfg.gainPower x0 := by
  simp [gainPowerUpperSurrogate_def]

private lemma cos_surrogate_pair (c ω φ x0 x : ℝ) (hc : 0 ≤ c) :
    c * Real.cos (ω * x0 + φ) - (c * ω) * Real.sin (ω * x0 + φ) * (x - x0) -
        (1 / 2) * (c * ω ^ 2) * (x - x0) ^ 2 ≤
      c * Real.cos (ω * x + φ) ∧
    c * Real.cos (ω * x + φ) ≤
      c * Real.cos (ω * x0 + φ) - (c * ω) * Real.sin (ω * x0 + φ) * (x - x0) +
        (1 / 2) * (c * ω ^ 2) * (x - x0) ^ 2 := by
  have hlo := mul_le_mul_of_nonneg_left
    (PaperLib.Optimization.Dinkelbach.cos_quadratic_lower_bound (ω * x + φ) (ω * x0 + φ)) hc
  have hhi := mul_le_mul_of_nonneg_left
    (PaperLib.Optimization.Dinkelbach.cos_quadratic_upper_bound (ω * x + φ) (ω * x0 + φ)) hc
  have hdiff : ω * x + φ - (ω * x0 + φ) = ω * (x - x0) := by ring
  rw [hdiff] at hlo hhi
  refine ⟨?_, ?_⟩ <;> linarith

private lemma gainPower_term_bounds (cfg : DownlinkConfig) (hPt : 0 ≤ cfg.Pt) (x0 x : ℝ)
    (a b : Fin cfg.L) :
    2 * cfg.Pt * ‖pathCrossCorr cfg.G a b‖ *
        Real.cos (2 * Real.pi / cfg.lam * x0 * (cfg.vartheta b - cfg.vartheta a) +
          Complex.arg (pathCrossCorr cfg.G a b)) -
      (4 * Real.pi * cfg.Pt * ‖pathCrossCorr cfg.G a b‖ *
        (cfg.vartheta b - cfg.vartheta a) / cfg.lam) *
        Real.sin (2 * Real.pi / cfg.lam * x0 * (cfg.vartheta b - cfg.vartheta a) +
          Complex.arg (pathCrossCorr cfg.G a b)) * (x - x0) -
      (1 / 2) * (8 * Real.pi ^ 2 * cfg.Pt * ‖pathCrossCorr cfg.G a b‖ *
        (cfg.vartheta b - cfg.vartheta a) ^ 2 / cfg.lam ^ 2) * (x - x0) ^ 2 ≤
      2 * cfg.Pt * ‖pathCrossCorr cfg.G a b‖ *
        Real.cos (2 * Real.pi / cfg.lam * x * (cfg.vartheta b - cfg.vartheta a) +
          Complex.arg (pathCrossCorr cfg.G a b)) ∧
    2 * cfg.Pt * ‖pathCrossCorr cfg.G a b‖ *
        Real.cos (2 * Real.pi / cfg.lam * x * (cfg.vartheta b - cfg.vartheta a) +
          Complex.arg (pathCrossCorr cfg.G a b)) ≤
      2 * cfg.Pt * ‖pathCrossCorr cfg.G a b‖ *
        Real.cos (2 * Real.pi / cfg.lam * x0 * (cfg.vartheta b - cfg.vartheta a) +
          Complex.arg (pathCrossCorr cfg.G a b)) -
      (4 * Real.pi * cfg.Pt * ‖pathCrossCorr cfg.G a b‖ *
        (cfg.vartheta b - cfg.vartheta a) / cfg.lam) *
        Real.sin (2 * Real.pi / cfg.lam * x0 * (cfg.vartheta b - cfg.vartheta a) +
          Complex.arg (pathCrossCorr cfg.G a b)) * (x - x0) +
      (1 / 2) * (8 * Real.pi ^ 2 * cfg.Pt * ‖pathCrossCorr cfg.G a b‖ *
        (cfg.vartheta b - cfg.vartheta a) ^ 2 / cfg.lam ^ 2) * (x - x0) ^ 2 := by
  set c : ℝ := 2 * cfg.Pt * ‖pathCrossCorr cfg.G a b‖
  set ω : ℝ := 2 * Real.pi / cfg.lam * (cfg.vartheta b - cfg.vartheta a)
  set φ : ℝ := Complex.arg (pathCrossCorr cfg.G a b)
  have hpair := cos_surrogate_pair c ω φ x0 x (by positivity)
  have hθ0 : ω * x0 + φ =
      2 * Real.pi / cfg.lam * x0 * (cfg.vartheta b - cfg.vartheta a) +
        Complex.arg (pathCrossCorr cfg.G a b) := by dsimp only [ω, φ]; ring
  have hθ : ω * x + φ =
      2 * Real.pi / cfg.lam * x * (cfg.vartheta b - cfg.vartheta a) +
        Complex.arg (pathCrossCorr cfg.G a b) := by dsimp only [ω, φ]; ring
  have hcω : c * ω =
      4 * Real.pi * cfg.Pt * ‖pathCrossCorr cfg.G a b‖ *
        (cfg.vartheta b - cfg.vartheta a) / cfg.lam := by dsimp only [c, ω]; ring
  have hcω2 : c * ω ^ 2 =
      8 * Real.pi ^ 2 * cfg.Pt * ‖pathCrossCorr cfg.G a b‖ *
        (cfg.vartheta b - cfg.vartheta a) ^ 2 / cfg.lam ^ 2 := by dsimp only [c, ω]; ring
  rwa [hθ0, hθ, hcω, hcω2] at hpair

private lemma gainPower_curvature_pair (cfg : DownlinkConfig) (hPt : 0 ≤ cfg.Pt) (x0 x : ℝ) :
    cfg.gainPowerLowerSurrogate cfg.gainPowerCurvatureBound x0 x ≤ cfg.gainPower x ∧
      cfg.gainPower x ≤ cfg.gainPowerUpperSurrogate cfg.gainPowerCurvatureBound x0 x := by
  rw [gainPowerLowerSurrogate_def, gainPowerUpperSurrogate_def,
    cfg.gainPower_eq_closedForm x0, cfg.gainPower_eq_closedForm x,
    gainPowerDeriv_def, gainPowerCurvatureBound_def]
  refine ⟨?_, ?_⟩
  · have hlo := Finset.sum_le_sum (s := Finset.univ) fun a _ =>
      Finset.sum_le_sum (s := Finset.Ioi a) fun b _ => (gainPower_term_bounds cfg hPt x0 x a b).1
    rw [add_sub_assoc, add_assoc]
    simp only [Finset.sum_mul, Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    have hcongr :
        ∑ a : Fin cfg.L, ∑ b ∈ Finset.Ioi a,
          (2 * cfg.Pt * ‖pathCrossCorr cfg.G a b‖ *
              Real.cos (2 * Real.pi / cfg.lam * x0 * (cfg.vartheta b - cfg.vartheta a) +
                Complex.arg (pathCrossCorr cfg.G a b)) +
            (-(4 * Real.pi * cfg.Pt * ‖pathCrossCorr cfg.G a b‖ *
              (cfg.vartheta b - cfg.vartheta a) / cfg.lam) *
              Real.sin (2 * Real.pi / cfg.lam * x0 * (cfg.vartheta b - cfg.vartheta a) +
                Complex.arg (pathCrossCorr cfg.G a b)) * (x - x0) -
            8 * Real.pi ^ 2 * cfg.Pt * ‖pathCrossCorr cfg.G a b‖ *
              (cfg.vartheta b - cfg.vartheta a) ^ 2 / cfg.lam ^ 2 / 2 * (x - x0) ^ 2)) =
          ∑ a : Fin cfg.L, ∑ b ∈ Finset.Ioi a,
            (2 * cfg.Pt * ‖pathCrossCorr cfg.G a b‖ *
                Real.cos (2 * Real.pi / cfg.lam * x0 * (cfg.vartheta b - cfg.vartheta a) +
                  Complex.arg (pathCrossCorr cfg.G a b)) -
              (4 * Real.pi * cfg.Pt * ‖pathCrossCorr cfg.G a b‖ *
                (cfg.vartheta b - cfg.vartheta a) / cfg.lam) *
                Real.sin (2 * Real.pi / cfg.lam * x0 * (cfg.vartheta b - cfg.vartheta a) +
                  Complex.arg (pathCrossCorr cfg.G a b)) * (x - x0) -
              (1 / 2) * (8 * Real.pi ^ 2 * cfg.Pt * ‖pathCrossCorr cfg.G a b‖ *
                (cfg.vartheta b - cfg.vartheta a) ^ 2 / cfg.lam ^ 2) * (x - x0) ^ 2) := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      ring
    rw [hcongr]
    linarith
  · have hhi := Finset.sum_le_sum (s := Finset.univ) fun a _ =>
      Finset.sum_le_sum (s := Finset.Ioi a) fun b _ => (gainPower_term_bounds cfg hPt x0 x a b).2
    rw [add_assoc, add_assoc]
    simp only [Finset.sum_mul, Finset.sum_div, ← Finset.sum_add_distrib]
    have hcongr :
        ∑ a : Fin cfg.L, ∑ b ∈ Finset.Ioi a,
          (2 * cfg.Pt * ‖pathCrossCorr cfg.G a b‖ *
              Real.cos (2 * Real.pi / cfg.lam * x0 * (cfg.vartheta b - cfg.vartheta a) +
                Complex.arg (pathCrossCorr cfg.G a b)) +
            (-(4 * Real.pi * cfg.Pt * ‖pathCrossCorr cfg.G a b‖ *
              (cfg.vartheta b - cfg.vartheta a) / cfg.lam) *
              Real.sin (2 * Real.pi / cfg.lam * x0 * (cfg.vartheta b - cfg.vartheta a) +
                Complex.arg (pathCrossCorr cfg.G a b)) * (x - x0) +
            8 * Real.pi ^ 2 * cfg.Pt * ‖pathCrossCorr cfg.G a b‖ *
              (cfg.vartheta b - cfg.vartheta a) ^ 2 / cfg.lam ^ 2 / 2 * (x - x0) ^ 2)) =
          ∑ a : Fin cfg.L, ∑ b ∈ Finset.Ioi a,
            (2 * cfg.Pt * ‖pathCrossCorr cfg.G a b‖ *
                Real.cos (2 * Real.pi / cfg.lam * x0 * (cfg.vartheta b - cfg.vartheta a) +
                  Complex.arg (pathCrossCorr cfg.G a b)) -
              (4 * Real.pi * cfg.Pt * ‖pathCrossCorr cfg.G a b‖ *
                (cfg.vartheta b - cfg.vartheta a) / cfg.lam) *
                Real.sin (2 * Real.pi / cfg.lam * x0 * (cfg.vartheta b - cfg.vartheta a) +
                  Complex.arg (pathCrossCorr cfg.G a b)) * (x - x0) +
              (1 / 2) * (8 * Real.pi ^ 2 * cfg.Pt * ‖pathCrossCorr cfg.G a b‖ *
                (cfg.vartheta b - cfg.vartheta a) ^ 2 / cfg.lam ^ 2) * (x - x0) ^ 2) := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      ring
    rw [hcongr]
    linarith

/-- Global quadratic minorization $h_{\mathrm{lb}}(x) \le h(x)$ whenever $P_{\mathrm{t}} \ge 0$
and $\varepsilon$ upper-bounds `cfg.gainPowerCurvatureBound`. -/
theorem gainPowerLowerSurrogate_le (cfg : DownlinkConfig) (hPt : 0 ≤ cfg.Pt)
    {eps : ℝ} (heps : cfg.gainPowerCurvatureBound ≤ eps) (x0 x : ℝ) :
    cfg.gainPowerLowerSurrogate eps x0 x ≤ cfg.gainPower x := by
  have hcurv := (gainPower_curvature_pair cfg hPt x0 x).1
  have hmono :
      cfg.gainPowerLowerSurrogate eps x0 x ≤
        cfg.gainPowerLowerSurrogate cfg.gainPowerCurvatureBound x0 x := by
    rw [gainPowerLowerSurrogate_def, gainPowerLowerSurrogate_def]
    have hsq : 0 ≤ (x - x0) ^ 2 := sq_nonneg _
    nlinarith
  exact hmono.trans hcurv

/-- Global quadratic majorization $h(x) \le h_{\mathrm{ub}}(x)$ whenever $P_{\mathrm{t}} \ge 0$
and $\varepsilon$ upper-bounds `cfg.gainPowerCurvatureBound`. -/
theorem le_gainPowerUpperSurrogate (cfg : DownlinkConfig) (hPt : 0 ≤ cfg.Pt)
    {eps : ℝ} (heps : cfg.gainPowerCurvatureBound ≤ eps) (x0 x : ℝ) :
    cfg.gainPower x ≤ cfg.gainPowerUpperSurrogate eps x0 x := by
  have hcurv := (gainPower_curvature_pair cfg hPt x0 x).2
  have hmono :
      cfg.gainPowerUpperSurrogate cfg.gainPowerCurvatureBound x0 x ≤
        cfg.gainPowerUpperSurrogate eps x0 x := by
    rw [gainPowerUpperSurrogate_def, gainPowerUpperSurrogate_def]
    have hsq : 0 ≤ (x - x0) ^ 2 := sq_nonneg _
    nlinarith
  exact hcurv.trans hmono

private lemma sq_convex_comb_le {x y u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1) :
    (u * x + v * y) ^ 2 ≤ u * x ^ 2 + v * y ^ 2 := by
  have hdiff : u * x ^ 2 + v * y ^ 2 - (u * x + v * y) ^ 2 = u * v * (x - y) ^ 2 := by
    calc
      u * x ^ 2 + v * y ^ 2 - (u * x + v * y) ^ 2
          = u * (1 - u) * x ^ 2 + v * (1 - v) * y ^ 2 - 2 * u * v * x * y := by ring
      _ = u * v * x ^ 2 + v * u * y ^ 2 - 2 * u * v * x * y := by
            rw [show 1 - u = v by linarith, show 1 - v = u by linarith]
      _ = u * v * (x - y) ^ 2 := by ring
  have hnn : 0 ≤ u * v * (x - y) ^ 2 := by positivity
  linarith

/-- Concavity of the quadratic lower surrogate `gainPowerLowerSurrogate eps x0` on `ℝ` whenever
$\varepsilon \ge 0$. -/
theorem concaveOn_gainPowerLowerSurrogate (cfg : DownlinkConfig) {eps : ℝ} (heps : 0 ≤ eps)
    (x0 : ℝ) :
    ConcaveOn ℝ Set.univ (cfg.gainPowerLowerSurrogate eps x0) := by
  refine ⟨convex_univ, fun x _ y _ u v hu hv huv => ?_⟩
  simp only [smul_eq_mul, gainPowerLowerSurrogate_def]
  have hdx : u * x + v * y - x0 = u * (x - x0) + v * (y - x0) := by
    calc
      u * x + v * y - x0 = u * x + v * y - (u + v) * x0 := by rw [huv, one_mul]
      _ = u * (x - x0) + v * (y - x0) := by ring
  have hsq :
      (eps / 2) * (u * x + v * y - x0) ^ 2 ≤
        u * ((eps / 2) * (x - x0) ^ 2) + v * ((eps / 2) * (y - x0) ^ 2) := by
    rw [hdx]
    have hcomb := sq_convex_comb_le (x := x - x0) (y := y - x0) hu hv huv
    have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ eps / 2)
    linarith
  have hconst : u * cfg.gainPower x0 + v * cfg.gainPower x0 = cfg.gainPower x0 := by
    rw [← add_mul, huv, one_mul]
  have hlin :
      u * (cfg.gainPowerDeriv x0 * (x - x0)) + v * (cfg.gainPowerDeriv x0 * (y - x0)) =
        cfg.gainPowerDeriv x0 * (u * x + v * y - x0) := by
    rw [hdx]
    ring
  linarith

/-- Convexity of the quadratic upper surrogate `gainPowerUpperSurrogate eps x0` on `ℝ` whenever
$\varepsilon \ge 0$. -/
theorem convexOn_gainPowerUpperSurrogate (cfg : DownlinkConfig) {eps : ℝ} (heps : 0 ≤ eps)
    (x0 : ℝ) :
    ConvexOn ℝ Set.univ (cfg.gainPowerUpperSurrogate eps x0) := by
  refine ⟨convex_univ, fun x _ y _ u v hu hv huv => ?_⟩
  simp only [smul_eq_mul, gainPowerUpperSurrogate_def]
  have hdx : u * x + v * y - x0 = u * (x - x0) + v * (y - x0) := by
    calc
      u * x + v * y - x0 = u * x + v * y - (u + v) * x0 := by rw [huv, one_mul]
      _ = u * (x - x0) + v * (y - x0) := by ring
  have hsq :
      (eps / 2) * (u * x + v * y - x0) ^ 2 ≤
        u * ((eps / 2) * (x - x0) ^ 2) + v * ((eps / 2) * (y - x0) ^ 2) := by
    rw [hdx]
    have hcomb := sq_convex_comb_le (x := x - x0) (y := y - x0) hu hv huv
    have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ eps / 2)
    linarith
  have hconst : u * cfg.gainPower x0 + v * cfg.gainPower x0 = cfg.gainPower x0 := by
    rw [← add_mul, huv, one_mul]
  have hlin :
      u * (cfg.gainPowerDeriv x0 * (x - x0)) + v * (cfg.gainPowerDeriv x0 * (y - x0)) =
        cfg.gainPowerDeriv x0 * (u * x + v * y - x0) := by
    rw [hdx]
    ring
  linarith

end DownlinkConfig

end Papers.arxiv_2508_05033
