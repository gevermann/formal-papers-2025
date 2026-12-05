module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent E. Coll, Jr. and Lee B. Whitt,
   "Self-Generated Measures and the Centroid Rigidity of Power Laws", arXiv:2510.22428,
   https://arxiv.org/abs/2510.22428. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2510_22428/README.md.
-/

public import Papers.arxiv_2510_22428.PowerLawsAndRigidity

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Oscillatory Perturbation, Log-Periodic Non-Existence, and Sharp Rigidity

Formalization of the Section 4 oscillatory perturbation non-example (`main.tex` lines 252–254),
non-existence of log-periodic Hopf bifurcations around any power law, and sharp repaired rigidity
theorems under constant scale-free moments or convexity/concavity at $\lambda = 1/2$
(`arXiv:2510.22428`).

## Main declarations
- `oscillatoryPerturbation`, `oscillatoryPerturbation_elasticity_sub_le`,
  `oscillatoryPerturbation_variance_pos`: the Section 4 oscillatory perturbation non-example.
- `weightedMean_derivation_counterexample`: explicit test function $f(x) = x + x^2$ (not assumed
  to satisfy GSP) refuting the unconditional algebraic identity claimed in `main.tex` line 381
  between the derivative of $\frac{1}{2} C/A = \lambda g_a(\theta)$ and the weighted-mean ratio
  in Eq. (4.6) (`eq:WM`) / Eq. (4.8) (`eq:WM-sup`).
- `logPeriodic_charModulusSq_gt`, `no_logPeriodic_characteristic_root`: impossibility of
  log-periodic Hopf bifurcations from any power law $x^p$ ($p \ge 0, \omega \ne 0$).
- `rigidity_of_constant_theta`, `rigidity_of_constant_normMomentA`,
  `rigidity_of_constant_normMomentB`, `rigidity_of_constant_normMomentC`,
  `rigidity_of_convex_half_scaling`: sharp repaired rigidity theorems.
-/

@[expose] public section

namespace Papers.arxiv_2510_22428

open Filter MeasureTheory Set
open scoped Topology

section OscillatoryNonExample

private lemma continuousOn_elasticity_of_c1' {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Ioi 0))
    (hf_pos : ∀ x > 0, 0 < f x) :
    ContinuousOn (elasticity f) (Ioi 0) := by
  have hdc : ContinuousOn (deriv f) (Ioi 0) :=
    ((contDiffOn_succ_iff_deriv_of_isOpen (n := 0) isOpen_Ioi).mp hf).2.2.continuousOn
  rw [show elasticity f = fun x ↦ x * deriv f x / f x from funext (elasticity_def f)]
  exact (continuousOn_id.mul hdc).div hf.continuousOn (fun x hx ↦ (hf_pos x hx).ne')

private lemma eqOn_Icc_of_intervalIntegral_nonneg_eq_zero' {h : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hc : ContinuousOn h (Icc a b))
    (h_nn : ∀ x ∈ Icc a b, 0 ≤ h x)
    (h_int : ∫ x in a..b, h x = 0) :
    EqOn h 0 (Icc a b) := by
  intro x hx
  by_contra hx_ne
  have hx_pos : 0 < h x := lt_of_le_of_ne (h_nn x hx) (Ne.symm hx_ne)
  have h_pos := intervalIntegral.integral_pos hab hc
    (fun y hy ↦ h_nn y (Ioc_subset_Icc_self hy)) ⟨x, hx, hx_pos⟩
  linarith

/-- Log-oscillatory perturbation $f_{p, \varepsilon}(x) = x^p (1 + \varepsilon \sin(\log x))$ of
a power law on $(0, \infty)$. -/
noncomputable def oscillatoryPerturbation (p ε x : ℝ) : ℝ :=
  x ^ p * (1 + ε * Real.sin (Real.log x))

theorem oscillatoryPerturbation_def (p ε x : ℝ) :
    oscillatoryPerturbation p ε x = x ^ p * (1 + ε * Real.sin (Real.log x)) := rfl

/-- Strict positivity of $x^p (1 + \varepsilon \sin(\log x))$ on $(0, \infty)$ whenever
$|\varepsilon| < 1$. -/
theorem oscillatoryPerturbation_pos {p ε x : ℝ} (hε : |ε| < 1) (hx : 0 < x) :
    0 < oscillatoryPerturbation p ε x := by
  rw [oscillatoryPerturbation_def]
  refine mul_pos (Real.rpow_pos_of_pos hx p) ?_
  have habs : |ε * Real.sin (Real.log x)| ≤ |ε| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg ε) (Real.abs_sin_le_one _)
  linarith [neg_abs_le (ε * Real.sin (Real.log x))]

/-- Smoothness ($C^\infty$) of $x^p (1 + \varepsilon \sin(\log x))$ on $(0, \infty)$. -/
theorem contDiffOn_oscillatoryPerturbation (p ε : ℝ) (n : ℕ∞) :
    ContDiffOn ℝ n (oscillatoryPerturbation p ε) (Ioi 0) := by
  rw [show oscillatoryPerturbation p ε =
      fun x : ℝ ↦ x ^ p * (1 + ε * Real.sin (Real.log x)) from
      funext (oscillatoryPerturbation_def p ε)]
  refine (contDiffOn_id.rpow_const_of_ne (fun _ hx ↦ ne_of_gt hx)).mul ?_
  refine contDiffOn_const.add (contDiffOn_const.mul ?_)
  exact Real.contDiff_sin.comp_contDiffOn (contDiffOn_id.log (fun _ hx ↦ ne_of_gt hx))

/-- Right-hand limit $\lim_{x \to 0^+} x^p (1 + \varepsilon \sin(\log x)) = 0$ for $p > 0$
and $|\varepsilon| < 1$. -/
theorem tendsto_oscillatoryPerturbation_zero {p ε : ℝ} (hp : 0 < p) (hε : |ε| < 1) :
    Tendsto (oscillatoryPerturbation p ε) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ 2 * x ^ p) (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
    tendsto_powerLaw_zero 2 hp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    exact (oscillatoryPerturbation_pos hε hx).le
  · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    rw [oscillatoryPerturbation_def]
    have hbd : 1 + ε * Real.sin (Real.log x) ≤ 2 := by
      have habs : |ε * Real.sin (Real.log x)| ≤ 1 := by
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg ε) (Real.abs_sin_le_one _)).trans hε.le
      linarith [le_abs_self (ε * Real.sin (Real.log x))]
    nlinarith [Real.rpow_pos_of_pos hx p]

/-- Exact elasticity of the log-oscillatory perturbation:
$$E\big(x^p (1 + \varepsilon \sin(\log x))\big) =
p + \frac{\varepsilon \cos(\log x)}{1 + \varepsilon \sin(\log x)}.$$ -/
theorem elasticity_oscillatoryPerturbation {p ε x : ℝ} (hε : |ε| < 1) (hx : 0 < x) :
    elasticity (oscillatoryPerturbation p ε) x =
      p + ε * Real.cos (Real.log x) / (1 + ε * Real.sin (Real.log x)) := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ p) (p * x ^ (p - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have h2 : HasDerivAt (fun t : ℝ ↦ 1 + ε * Real.sin (Real.log t))
      (ε * Real.cos (Real.log x) * x⁻¹) x := by
    have hsin := (Real.hasDerivAt_sin (Real.log x)).comp x (Real.hasDerivAt_log hx.ne')
    simpa [mul_assoc] using (hsin.const_mul ε).const_add 1
  have hmul : HasDerivAt (oscillatoryPerturbation p ε)
      (p * x ^ (p - 1) * (1 + ε * Real.sin (Real.log x)) +
        x ^ p * (ε * Real.cos (Real.log x) * x⁻¹)) x := by
    rw [show oscillatoryPerturbation p ε =
        fun t : ℝ ↦ t ^ p * (1 + ε * Real.sin (Real.log t)) from
        funext (oscillatoryPerturbation_def p ε)]
    exact h1.mul h2
  rw [elasticity_def, hmul.deriv, oscillatoryPerturbation_def]
  have hxp_ne : x ^ p ≠ 0 := (Real.rpow_pos_of_pos hx p).ne'
  have hx_ne : x ≠ 0 := hx.ne'
  have hden_ne : 1 + ε * Real.sin (Real.log x) ≠ 0 := by
    have habs : |ε * Real.sin (Real.log x)| ≤ |ε| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg ε) (Real.abs_sin_le_one _)
    linarith [neg_abs_le (ε * Real.sin (Real.log x))]
  have hx_pow : x * x ^ (p - 1) = x ^ p := by
    calc
      x * x ^ (p - 1) = x ^ (1 : ℝ) * x ^ (p - 1) := by rw [Real.rpow_one]
      _ = x ^ (1 + (p - 1)) := (Real.rpow_add hx 1 (p - 1)).symm
      _ = x ^ p := by ring_nf
  calc
    x * (p * x ^ (p - 1) * (1 + ε * Real.sin (Real.log x)) +
        x ^ p * (ε * Real.cos (Real.log x) * x⁻¹)) /
        (x ^ p * (1 + ε * Real.sin (Real.log x)))
      = ((x * x ^ (p - 1)) * p * (1 + ε * Real.sin (Real.log x)) +
          x ^ p * (ε * Real.cos (Real.log x)) * (x * x⁻¹)) /
          (x ^ p * (1 + ε * Real.sin (Real.log x))) := by ring
    _ = (x ^ p * p * (1 + ε * Real.sin (Real.log x)) +
          x ^ p * (ε * Real.cos (Real.log x)) * 1) /
          (x ^ p * (1 + ε * Real.sin (Real.log x))) := by rw [hx_pow, mul_inv_cancel₀ hx_ne]
    _ = p + ε * Real.cos (Real.log x) / (1 + ε * Real.sin (Real.log x)) := by field_simp

/-- Quantitative $O(\varepsilon^2)$ bound on the deviation of the elasticity of
$x^p (1 + \varepsilon \sin(\log x))$ from $p + \varepsilon \cos(\log x)$ for $|\varepsilon| < 1$
and $x > 0$. -/
theorem oscillatoryPerturbation_elasticity_sub_le {p ε x : ℝ} (hε : |ε| < 1) (hx : 0 < x) :
    |elasticity (oscillatoryPerturbation p ε) x - (p + ε * Real.cos (Real.log x))| ≤
      ε ^ 2 / (1 - |ε|) := by
  rw [elasticity_oscillatoryPerturbation hε hx]
  set s := Real.sin (Real.log x)
  set c := Real.cos (Real.log x)
  have hden_pos : 0 < 1 - |ε| := sub_pos.mpr hε
  have hden_le : 1 - |ε| ≤ |1 + ε * s| := by
    have habs : |ε * s| ≤ |ε| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg ε) (Real.abs_sin_le_one _)
    have hge : 1 - |ε| ≤ 1 + ε * s := by linarith [neg_abs_le (ε * s)]
    exact hge.trans (le_abs_self _)
  have h_eq : (p + ε * c / (1 + ε * s)) - (p + ε * c) =
      -(ε ^ 2 * s * c) / (1 + ε * s) := by
    have hden_ne : 1 + ε * s ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at hden_le
      linarith
    field_simp
    ring
  rw [h_eq, abs_div, abs_neg]
  have hnum : |ε ^ 2 * s * c| ≤ ε ^ 2 := by
    rw [abs_mul, abs_mul, abs_sq]
    have hsc : |s| * |c| ≤ 1 := by
      nlinarith [abs_nonneg s, abs_nonneg c, Real.abs_sin_le_one (Real.log x),
        Real.abs_cos_le_one (Real.log x)]
    nlinarith [sq_nonneg |ε|]
  exact div_le_div₀ (sq_nonneg ε) hnum hden_pos hden_le

/-- Non-constancy of elasticity for $f_{p, \varepsilon}(x) = x^p (1 + \varepsilon \sin(\log x))$
for any $\varepsilon \ne 0$ ($|\varepsilon| < 1$). -/
theorem oscillatoryPerturbation_not_const_elasticity {p ε : ℝ} (hε : |ε| < 1) (hε_ne : ε ≠ 0) :
    ¬ ∃ c : ℝ, ∀ x > 0, elasticity (oscillatoryPerturbation p ε) x = c := by
  rintro ⟨c, hc⟩
  have h1 := hc 1 zero_lt_one
  have h2 := hc (Real.exp (Real.pi / 2)) (Real.exp_pos _)
  rw [elasticity_oscillatoryPerturbation hε zero_lt_one, Real.log_one, Real.cos_zero,
    Real.sin_zero, mul_one, mul_zero, add_zero, div_one] at h1
  rw [elasticity_oscillatoryPerturbation hε (Real.exp_pos _), Real.log_exp,
    Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero, zero_div, add_zero] at h2
  exact hε_ne (by linarith)

private lemma abs_mul_sin_le {ε x : ℝ} : |ε * Real.sin x| ≤ |ε| := by
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg ε) (Real.abs_sin_le_one _)

private lemma one_sub_abs_le_one_add_mul_sin {ε x : ℝ} :
    1 - |ε| ≤ 1 + ε * Real.sin x := by
  linarith [neg_abs_le (ε * Real.sin x), abs_mul_sin_le (ε := ε) (x := x)]

/-- Strict positivity of the weighted elasticity variance at every truncation scale $a > 0$ for
the log-oscillatory perturbation $x^p (1 + \varepsilon \sin(\log x))$ ($p > 0$, $|\varepsilon| < 1$,
$\varepsilon \ne 0$). -/
theorem oscillatoryPerturbation_variance_pos {p ε a : ℝ} (hp : 0 < p) (hε : |ε| < 1)
    (hε_ne : ε ≠ 0) (ha : 0 < a) :
    0 < ∫ s in (0 : ℝ)..1,
      (s - theta (oscillatoryPerturbation p ε) a) ^ 2 *
        rescaledShape (oscillatoryPerturbation p ε) a s *
        (elasticity (oscillatoryPerturbation p ε) (a * s) -
          elasticity (oscillatoryPerturbation p ε)
            (a * theta (oscillatoryPerturbation p ε) a)) ^ 2 := by
  let f := oscillatoryPerturbation p ε
  have hf := contDiffOn_oscillatoryPerturbation p ε 1
  have h0 := tendsto_oscillatoryPerturbation_zero hp hε
  have hf_pos : ∀ x > 0, 0 < f x := fun _ hx ↦ oscillatoryPerturbation_pos hε hx
  have hc : ContinuousOn f (Ioi 0) := hf.continuousOn
  have hE_cont : ContinuousOn (elasticity f) (Ioi 0) := continuousOn_elasticity_of_c1' hf hf_pos
  let H : ℝ → ℝ := fun s ↦
    (s - theta f a) ^ 2 * rescaledShape f a s *
      (elasticity f (a * s) - elasticity f (a * theta f a)) ^ 2
  have hH_nn : ∀ s > 0, 0 ≤ H s := fun s hs ↦ by
    dsimp [H]
    rw [rescaledShape_def]
    exact mul_nonneg (mul_nonneg (sq_nonneg _)
      (div_pos (hf_pos (a * s) (mul_pos ha hs)) (hf_pos a ha)).le) (sq_nonneg _)
  have hi : IntervalIntegrable H volume 0 1 := by
    have hE_bd : ∀ s > 0, |elasticity f (a * s)| ≤ |p| + |ε| / (1 - |ε|) := by
      intro s hs
      have has : 0 < a * s := mul_pos ha hs
      rw [elasticity_oscillatoryPerturbation hε has]
      have hden_pos : 0 < 1 - |ε| := sub_pos.mpr hε
      have hden_le : 1 - |ε| ≤ |1 + ε * Real.sin (Real.log (a * s))| :=
        (one_sub_abs_le_one_add_mul_sin).trans (le_abs_self _)
      have hdiv : |ε * Real.cos (Real.log (a * s)) / (1 + ε * Real.sin (Real.log (a * s)))| ≤
          |ε| / (1 - |ε|) := by
        rw [abs_div, abs_mul]
        exact div_le_div₀ (abs_nonneg ε)
          (mul_le_of_le_one_right (abs_nonneg ε) (Real.abs_cos_le_one _)) hden_pos hden_le
      exact (abs_add_le _ _).trans (add_le_add_right hdiv |p|)
    let M : ℝ :=
      1 * (2 / (1 - |ε|)) * (2 * (|p| + |ε| / (1 - |ε|) + |elasticity f (a * theta f a)|)) ^ 2
    have h_meas : AEStronglyMeasurable H (volume.restrict (Ioc 0 1)) := by
      have h_mul : ContinuousOn (fun s ↦ a * s) (Ioc 0 1) := continuousOn_const.mul continuousOn_id
      have hg_cont : ContinuousOn (rescaledShape f a) (Ioc 0 1) :=
        (hc.comp h_mul (fun s hs ↦ mul_pos ha hs.1)).div_const (f a)
      have hE_comp : ContinuousOn (fun s ↦ elasticity f (a * s)) (Ioc 0 1) :=
        hE_cont.comp h_mul (fun s hs ↦ mul_pos ha hs.1)
      exact ((((continuousOn_id.sub continuousOn_const).pow 2).mul hg_cont).mul
        ((hE_comp.sub continuousOn_const).pow 2)).aestronglyMeasurable measurableSet_Ioc
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine IntegrableOn.of_bound (measure_Ioc_lt_top) h_meas M ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine ae_of_all _ fun s hs ↦ ?_
    have hs_pos : 0 < s := hs.1
    have hs_le : s ≤ 1 := hs.2
    have hsub : |(s - theta f a) ^ 2| ≤ 1 := by
      rw [abs_sq]
      have hth_pos := theta_pos hc h0 hf_pos ha
      have hth_lt := theta_lt_one hc h0 hf_pos ha
      have h1 : |s - theta f a| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      nlinarith [sq_nonneg (s - theta f a), abs_nonneg (s - theta f a)]
    have hg_bd : |rescaledShape f a s| ≤ 2 / (1 - |ε|) := by
      have has : 0 < a * s := mul_pos ha hs_pos
      have hg_pos : 0 < rescaledShape f a s := div_pos (hf_pos (a * s) has) (hf_pos a ha)
      rw [abs_of_pos hg_pos, rescaledShape_def]
      dsimp [f]
      rw [oscillatoryPerturbation_def, oscillatoryPerturbation_def, Real.mul_rpow ha.le hs_pos.le]
      have hsp_le : s ^ p ≤ 1 := Real.rpow_le_one hs_pos.le hs_le hp.le
      have habs_as : |ε * Real.sin (Real.log (a * s))| ≤ 1 :=
        (abs_mul_sin_le).trans hε.le
      have hnum_nn : 0 ≤ 1 + ε * Real.sin (Real.log (a * s)) := by
        linarith [neg_abs_le (ε * Real.sin (Real.log (a * s)))]
      have hnum_le : 1 + ε * Real.sin (Real.log (a * s)) ≤ 2 := by
        linarith [le_abs_self (ε * Real.sin (Real.log (a * s)))]
      have hden_lb : 1 - |ε| ≤ 1 + ε * Real.sin (Real.log a) :=
        one_sub_abs_le_one_add_mul_sin
      have hap_pos : 0 < a ^ p := Real.rpow_pos_of_pos ha p
      have hden_pos : 0 < 1 - |ε| := sub_pos.mpr hε
      calc
        a ^ p * s ^ p * (1 + ε * Real.sin (Real.log (a * s))) /
            (a ^ p * (1 + ε * Real.sin (Real.log a)))
          = s ^ p * (1 + ε * Real.sin (Real.log (a * s))) / (1 + ε * Real.sin (Real.log a)) := by
              have : a ^ p ≠ 0 := hap_pos.ne'
              field_simp
        _ ≤ 1 * 2 / (1 - |ε|) :=
              div_le_div₀ (by norm_num) (mul_le_mul hsp_le hnum_le hnum_nn zero_le_one)
                hden_pos hden_lb
        _ = 2 / (1 - |ε|) := by ring
    have hE_s : |elasticity f (a * s)| ≤ |p| + |ε| / (1 - |ε|) := hE_bd s hs_pos
    have hsub_e : |elasticity f (a * s) - elasticity f (a * theta f a)| ≤
        2 * (|p| + |ε| / (1 - |ε|) + |elasticity f (a * theta f a)|) := by
      have htri := abs_sub (elasticity f (a * s)) (elasticity f (a * theta f a))
      linarith [abs_nonneg p, div_nonneg (abs_nonneg ε) (sub_pos.mpr hε).le,
        abs_nonneg (elasticity f (a * theta f a))]
    simp only [H, Real.norm_eq_abs, abs_mul]
    have hB_nn : 0 ≤ 2 * (|p| + |ε| / (1 - |ε|) + |elasticity f (a * theta f a)|) := by
      positivity
    refine mul_le_mul (mul_le_mul hsub hg_bd (abs_nonneg _) zero_le_one)
      (by
        rw [abs_sq, sq_le_sq, abs_of_nonneg hB_nn]
        exact hsub_e)
      (abs_nonneg _) (by positivity)
  have h_nn : 0 ≤ ∫ s in (0 : ℝ)..1, H s := by
    refine intervalIntegral.integral_nonneg_of_ae_restrict zero_le_one ?_
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm, EventuallyLE,
      ae_restrict_iff' measurableSet_Ioc]
    filter_upwards with s hs
    exact hH_nn s hs.1
  by_contra h_le
  rw [not_lt] at h_le
  have h_eq : ∫ s in (0 : ℝ)..1, H s = 0 := le_antisymm h_le h_nn
  have h_const := eqOn_elasticity_of_vanishing_variance_at hf h0 hf_pos ha hi h_eq
  have hx2_mem : a * Real.exp (-Real.pi / 2) ∈ Ioc 0 a := by
    refine ⟨mul_pos ha (Real.exp_pos _), ?_⟩
    have h1 : Real.exp (-Real.pi / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [Real.pi_pos])
    nlinarith
  have hx3_mem : a * Real.exp (-Real.pi) ∈ Ioc 0 a := by
    refine ⟨mul_pos ha (Real.exp_pos _), ?_⟩
    have h1 : Real.exp (-Real.pi) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [Real.pi_pos])
    nlinarith
  have ha_mem : a ∈ Ioc 0 a := ⟨ha, le_rfl⟩
  have e0 := h_const a ha_mem
  have e1 := h_const (a * Real.exp (-Real.pi)) hx3_mem
  rw [elasticity_oscillatoryPerturbation hε ha] at e0
  have hrw1 : Real.log a + -Real.pi = Real.log a - Real.pi := by ring
  rw [elasticity_oscillatoryPerturbation hε hx3_mem.1, Real.log_mul ha.ne' (Real.exp_pos _).ne',
    Real.log_exp, hrw1, Real.cos_sub_pi, Real.sin_sub_pi] at e1
  set s0 := Real.sin (Real.log a)
  set c0 := Real.cos (Real.log a)
  set d := elasticity f (a * theta f a) - p
  have hd0 : ε * c0 = d * (1 + ε * s0) := by
    have hden_ne : 1 + ε * s0 ≠ 0 := by
      linarith [one_sub_abs_le_one_add_mul_sin (ε := ε) (x := Real.log a)]
    have hdiv : ε * c0 / (1 + ε * s0) = d := by dsimp [d]; linarith
    exact (div_eq_iff hden_ne).mp hdiv
  have hd1 : ε * (-c0) = d * (1 + ε * (-s0)) := by
    have hden_ne : 1 + ε * (-s0) ≠ 0 := by
      have h1 : 1 - |ε| ≤ 1 + ε * Real.sin (Real.log a - Real.pi) :=
        one_sub_abs_le_one_add_mul_sin
      rw [Real.sin_sub_pi] at h1
      linarith
    have hdiv : ε * (-c0) / (1 + ε * (-s0)) = d := by dsimp [d]; linarith
    exact (div_eq_iff hden_ne).mp hdiv
  have hd_eq : d = 0 := by linarith
  have hc0_eq : c0 = 0 := by
    have : ε * c0 = 0 := by rw [hd0, hd_eq, zero_mul]
    exact (mul_eq_zero.mp this).resolve_left hε_ne
  have e2 := h_const (a * Real.exp (-Real.pi / 2)) hx2_mem
  have hrw2 : Real.log a + -Real.pi / 2 = Real.log a - Real.pi / 2 := by ring
  rw [elasticity_oscillatoryPerturbation hε hx2_mem.1, Real.log_mul ha.ne' (Real.exp_pos _).ne',
    Real.log_exp, hrw2, Real.cos_sub_pi_div_two] at e2
  have hs0_eq : s0 = 0 := by
    have hden_ne : 1 + ε * Real.sin (Real.log a - Real.pi / 2) ≠ 0 := by
      linarith [one_sub_abs_le_one_add_mul_sin (ε := ε) (x := Real.log a - Real.pi / 2)]
    have hdiv : ε * s0 / (1 + ε * Real.sin (Real.log a - Real.pi / 2)) = d := by
      dsimp [d, s0]; linarith
    have hd2 : ε * s0 = d * (1 + ε * Real.sin (Real.log a - Real.pi / 2)) :=
      (div_eq_iff hden_ne).mp hdiv
    rw [hd_eq, zero_mul] at hd2
    exact (mul_eq_zero.mp hd2).resolve_left hε_ne
  have htrig := Real.sin_sq_add_cos_sq (Real.log a)
  change s0 ^ 2 + c0 ^ 2 = 1 at htrig
  rw [hs0_eq, hc0_eq] at htrig
  norm_num at htrig

end OscillatoryNonExample

section LogPeriodicNonExistence

/-- Exact algebraic characteristic modulus inequality ruling out log-periodic Hopf bifurcations
around any power law $x^p$: for all $p, \omega \in \mathbb{R}$,
$$\big((p+1)^2 + \omega^2\big)\big((p+2)^2 + \omega^2\big)\big((2p+1)^2 + \omega^2\big) -
\left[\big((p+1)(p+2)(2p+1) - (2p+1)\omega^2\big)^2 + \omega^2 (3p^2 + 9p + 3)^2\right]$$
$$= \omega^2 \Big((8p^4 + 16p^3 + 2p^2 + 6p + 4) + (2p^2 + 6p + 5)\omega^2 + \omega^4\Big),$$
which is strictly positive whenever $p \ge 0$ and $\omega \ne 0$. -/
theorem logPeriodic_charModulusSq_gt {p ω : ℝ} (hp : 0 ≤ p) (hω : ω ≠ 0) :
    ((p + 1) ^ 2 + ω ^ 2) * ((p + 2) ^ 2 + ω ^ 2) * ((2 * p + 1) ^ 2 + ω ^ 2) >
      ((p + 1) * (p + 2) * (2 * p + 1) - (2 * p + 1) * ω ^ 2) ^ 2 +
        ω ^ 2 * (3 * p ^ 2 + 9 * p + 3) ^ 2 := by
  have h_id :
      ((p + 1) ^ 2 + ω ^ 2) * ((p + 2) ^ 2 + ω ^ 2) * ((2 * p + 1) ^ 2 + ω ^ 2) -
        (((p + 1) * (p + 2) * (2 * p + 1) - (2 * p + 1) * ω ^ 2) ^ 2 +
          ω ^ 2 * (3 * p ^ 2 + 9 * p + 3) ^ 2) =
        ω ^ 2 * ((8 * p ^ 4 + 16 * p ^ 3 + 2 * p ^ 2 + 6 * p + 4) +
          (2 * p ^ 2 + 6 * p + 5) * ω ^ 2 + ω ^ 4) := by ring
  have hω_sq : 0 < ω ^ 2 := sq_pos_of_ne_zero hω
  have h_pos : 0 < (8 * p ^ 4 + 16 * p ^ 3 + 2 * p ^ 2 + 6 * p + 4) +
      (2 * p ^ 2 + 6 * p + 5) * ω ^ 2 + ω ^ 4 := by positivity
  linarith [mul_pos hω_sq h_pos]

/-- Non-existence of purely imaginary characteristic roots $z = i\omega$ ($\omega \ne 0$) for
the linearized GSP operator around any power law $x^p$ ($p \ge 0$): no complex log-periodic
perturbation $x^{p + i\omega}$ can satisfy the linearized GSP characteristic equation. -/
theorem no_logPeriodic_characteristic_root {p ω : ℝ} (hp : 0 ≤ p) (hω : ω ≠ 0) :
    ((p + 1 : ℂ) + ω * Complex.I) * ((p + 2 : ℂ) + ω * Complex.I) *
        ((2 * p + 1 : ℂ) + ω * Complex.I) *
        (((p + 1 : ℝ) / (p + 2 : ℝ) : ℂ) ^ (ω * Complex.I)) ≠
      ((p + 1 : ℂ) * (p + 2 : ℂ) * (2 * p + 1 : ℂ) +
        3 * ((p : ℂ) ^ 2 + 3 * (p : ℂ) + 1) * (ω * Complex.I) +
        (2 * p + 1 : ℂ) * (ω * Complex.I) ^ 2) := by
  intro heq
  apply_fun (fun z : ℂ ↦ Complex.normSq z) at heq
  have h_th_pos : (0 : ℝ) < (p + 1) / (p + 2) := by positivity
  have h_base_ne : (((p + 1 : ℝ) / (p + 2 : ℝ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr h_th_pos.ne'
  have h_cpow : (((p + 1 : ℝ) / (p + 2 : ℝ) : ℝ) : ℂ) ^ ((ω : ℂ) * Complex.I) =
      Complex.exp (((Real.log ((p + 1) / (p + 2)) * ω : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero h_base_ne, ← Complex.ofReal_log h_th_pos.le]
    congr 1
    push_cast
    ring
  have h_normSq_cpow :
      Complex.normSq ((((p + 1 : ℝ) / (p + 2 : ℝ) : ℝ) : ℂ) ^ ((ω : ℂ) * Complex.I)) = 1 := by
    rw [h_cpow, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.normSq_add_mul_I, Real.cos_sq_add_sin_sq]
  have hns : ∀ a b : ℝ, Complex.normSq ((a : ℂ) + (b : ℂ) * Complex.I) = a ^ 2 + b ^ 2 :=
    fun a b ↦ Complex.normSq_add_mul_I a b
  have h_lhs : Complex.normSq
      (((p + 1 : ℂ) + ω * Complex.I) * ((p + 2 : ℂ) + ω * Complex.I) *
        ((2 * p + 1 : ℂ) + ω * Complex.I) *
        (((p + 1 : ℝ) / (p + 2 : ℝ) : ℂ) ^ (ω * Complex.I))) =
      ((p + 1) ^ 2 + ω ^ 2) * ((p + 2) ^ 2 + ω ^ 2) * ((2 * p + 1) ^ 2 + ω ^ 2) := by
    have hrew_cpow : (((p + 1 : ℝ) / (p + 2 : ℝ) : ℂ) ^ ((ω : ℂ) * Complex.I)) =
        ((((p + 1 : ℝ) / (p + 2 : ℝ) : ℝ) : ℂ) ^ ((ω : ℂ) * Complex.I)) := by
      push_cast; rfl
    have hns1 : Complex.normSq ((p + 1 : ℂ) + ω * Complex.I) = (p + 1) ^ 2 + ω ^ 2 := by
      simpa using hns (p + 1) ω
    have hns2 : Complex.normSq ((p + 2 : ℂ) + ω * Complex.I) = (p + 2) ^ 2 + ω ^ 2 := by
      simpa using hns (p + 2) ω
    have hns3 : Complex.normSq ((2 * p + 1 : ℂ) + ω * Complex.I) =
        (2 * p + 1) ^ 2 + ω ^ 2 := by
      simpa using hns (2 * p + 1) ω
    rw [map_mul, map_mul, map_mul, hrew_cpow, h_normSq_cpow, mul_one, hns1, hns2, hns3]
  have h_rhs : Complex.normSq
      ((p + 1 : ℂ) * (p + 2 : ℂ) * (2 * p + 1 : ℂ) +
        3 * ((p : ℂ) ^ 2 + 3 * (p : ℂ) + 1) * (ω * Complex.I) +
        (2 * p + 1 : ℂ) * (ω * Complex.I) ^ 2) =
      ((p + 1) * (p + 2) * (2 * p + 1) - (2 * p + 1) * ω ^ 2) ^ 2 +
        ω ^ 2 * (3 * p ^ 2 + 9 * p + 3) ^ 2 := by
    have hrew :
        (p + 1 : ℂ) * (p + 2 : ℂ) * (2 * p + 1 : ℂ) +
          3 * ((p : ℂ) ^ 2 + 3 * (p : ℂ) + 1) * (ω * Complex.I) +
          (2 * p + 1 : ℂ) * (ω * Complex.I) ^ 2 =
        (((p + 1) * (p + 2) * (2 * p + 1) - (2 * p + 1) * ω ^ 2 : ℝ) : ℂ) +
          ((ω * (3 * p ^ 2 + 9 * p + 3) : ℝ) : ℂ) * Complex.I := by
      push_cast
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      calc
        ((p : ℂ) + 1) * ((p : ℂ) + 2) * (2 * (p : ℂ) + 1) +
            3 * ((p : ℂ) ^ 2 + 3 * (p : ℂ) + 1) * ((ω : ℂ) * Complex.I) +
            (2 * (p : ℂ) + 1) * ((ω : ℂ) * Complex.I) ^ 2
          = ((p : ℂ) + 1) * ((p : ℂ) + 2) * (2 * (p : ℂ) + 1) +
              (2 * (p : ℂ) + 1) * (ω : ℂ) ^ 2 * Complex.I ^ 2 +
              ((ω : ℂ) * (3 * (p : ℂ) ^ 2 + 9 * (p : ℂ) + 3)) * Complex.I := by ring
        _ = ((p : ℂ) + 1) * ((p : ℂ) + 2) * (2 * (p : ℂ) + 1) +
              (2 * (p : ℂ) + 1) * (ω : ℂ) ^ 2 * (-1) +
              ((ω : ℂ) * (3 * (p : ℂ) ^ 2 + 9 * (p : ℂ) + 3)) * Complex.I := by rw [hI2]
        _ = ((p : ℂ) + 1) * ((p : ℂ) + 2) * (2 * (p : ℂ) + 1) -
              (2 * (p : ℂ) + 1) * (ω : ℂ) ^ 2 +
              ((ω : ℂ) * (3 * (p : ℂ) ^ 2 + 9 * (p : ℂ) + 3)) * Complex.I := by ring
    rw [hrew, Complex.normSq_add_mul_I]
    ring
  rw [h_lhs, h_rhs] at heq
  exact (logPeriodic_charModulusSq_gt hp hω).ne heq.symm

end LogPeriodicNonExistence

section SharpRigidityTheorems

/-- Power-law rigidity from constant scale-free centroid abscissa: if $f \in C^1(0, \infty)$ is
positive with $f(0^+) = 0$ and has constant scale-free centroid abscissa $\theta(a) = \theta_0$
for all $a > 0$, then $f(x) = A x^p$ for some $A > 0, p > 0$. -/
theorem rigidity_of_constant_theta {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Ioi 0))
    (h0 : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0))
    (hf_pos : ∀ x > 0, 0 < f x) {θ₀ : ℝ}
    (hθ : ∀ a > 0, theta f a = θ₀) :
    ∃ A > 0, ∃ p : ℝ, 0 < p ∧ ∀ x > 0, f x = A * x ^ p := by
  have hc : ContinuousOn f (Ioi 0) := hf.continuousOn
  have hd : DifferentiableOn ℝ f (Ioi 0) := hf.differentiableOn one_ne_zero
  have hθ₀_pos : 0 < θ₀ := hθ 1 zero_lt_one ▸ theta_pos hc h0 hf_pos zero_lt_one
  have hθ₀_lt : θ₀ < 1 := hθ 1 zero_lt_one ▸ theta_lt_one hc h0 hf_pos zero_lt_one
  have hθ' : ∀ a > 0, HasDerivAt (theta f) 0 a := fun a ha ↦ by
    refine (hasDerivAt_const a θ₀).congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds ha] with x hx
    exact hθ x hx
  have hA_const : ∀ a > 0, normMomentA f a = (1 - θ₀) / θ₀ := by
    intro a ha
    have h1 := hasDerivAt_theta_eq hd h0 hf_pos ha
    have h2 := hθ' a ha
    have hnum : (normMomentA f a - normMomentA f a * normMomentB f a - normMomentB f a) /
        (a * normMomentA f a ^ 2) = 0 := h1.unique h2
    have hA_ne : normMomentA f a ≠ 0 := (normMomentA_pos hc h0 hf_pos ha).ne'
    have hden_ne : a * normMomentA f a ^ 2 ≠ 0 := mul_ne_zero ha.ne' (pow_ne_zero 2 hA_ne)
    have hB_eq : normMomentB f a = θ₀ * normMomentA f a := by
      rw [← hθ a ha, theta_def, div_mul_cancel₀ _ hA_ne]
    rw [div_eq_zero_iff] at hnum
    have hnum0 : normMomentA f a - normMomentA f a * normMomentB f a - normMomentB f a = 0 :=
      hnum.resolve_right hden_ne
    rw [hB_eq] at hnum0
    have hfac : normMomentA f a * (1 - θ₀ * (1 + normMomentA f a)) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0' | h1'
    · exact absurd h0' hA_ne
    · have hθ₀_ne : θ₀ ≠ 0 := hθ₀_pos.ne'
      have hmul : θ₀ * (1 + normMomentA f a) = 1 := by linarith
      have hdiv : 1 + normMomentA f a = 1 / θ₀ := (eq_div_iff_mul_eq hθ₀_ne).mpr (by linarith)
      have hsub : normMomentA f a = 1 / θ₀ - 1 := by linarith
      have hrw : 1 / θ₀ - 1 = (1 - θ₀) / θ₀ := by field_simp
      linarith
  have hE_const : ∀ a > 0, elasticity f a = (1 - ((1 - θ₀) / θ₀)) / ((1 - θ₀) / θ₀) := by
    intro a ha
    have h1 := hasDerivAt_normMomentA hd h0 hf_pos ha
    have h2 : HasDerivAt (normMomentA f) 0 a := by
      refine (hasDerivAt_const a ((1 - θ₀) / θ₀)).congr_of_eventuallyEq ?_
      filter_upwards [eventually_gt_nhds ha] with x hx
      exact hA_const x hx
    have hnum : (1 - (1 + elasticity f a) * normMomentA f a) / a = 0 := h1.unique h2
    have hnum0 : 1 - (1 + elasticity f a) * normMomentA f a = 0 :=
      (div_eq_zero_iff.mp hnum).resolve_right ha.ne'
    rw [hA_const a ha] at hnum0
    have hA_ne : (1 - θ₀) / θ₀ ≠ 0 := (div_pos (sub_pos.mpr hθ₀_lt) hθ₀_pos).ne'
    have hmul : (1 + elasticity f a) * ((1 - θ₀) / θ₀) = 1 := by linarith
    have hdiv : 1 + elasticity f a = 1 / ((1 - θ₀) / θ₀) :=
      (eq_div_iff_mul_eq hA_ne).mpr hmul
    have hsub : elasticity f a = 1 / ((1 - θ₀) / θ₀) - 1 := by linarith
    have hrw : 1 / ((1 - θ₀) / θ₀) - 1 = (1 - ((1 - θ₀) / θ₀)) / ((1 - θ₀) / θ₀) := by
      field_simp
    linarith
  obtain ⟨A, hA_pos, hp_pos, hf_eq⟩ := eq_mul_rpow_of_elasticity_const hd h0 hf_pos hE_const
  exact ⟨A, hA_pos, _, hp_pos, hf_eq⟩

/-- Power-law rigidity from constant normalized zeroth moment: if $f \in C^1(0, \infty)$ is
positive with $f(0^+) = 0$ and $A(a) = A_0$ for all $a > 0$, then $f(x) = A_1 x^p$ for some
$A_1 > 0, p > 0$. -/
theorem rigidity_of_constant_normMomentA {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Ioi 0))
    (h0 : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0))
    (hf_pos : ∀ x > 0, 0 < f x) {A₀ : ℝ}
    (hA : ∀ a > 0, normMomentA f a = A₀) :
    ∃ A₁ > 0, ∃ p : ℝ, 0 < p ∧ ∀ x > 0, f x = A₁ * x ^ p := by
  have hd : DifferentiableOn ℝ f (Ioi 0) := hf.differentiableOn one_ne_zero
  have hA₀_pos : 0 < A₀ := hA 1 zero_lt_one ▸ normMomentA_pos hf.continuousOn h0 hf_pos zero_lt_one
  have hE : ∀ a > 0, elasticity f a = (1 - A₀) / A₀ := by
    intro a ha
    have h1 := hasDerivAt_normMomentA hd h0 hf_pos ha
    have h2 : HasDerivAt (normMomentA f) 0 a := by
      refine (hasDerivAt_const a A₀).congr_of_eventuallyEq ?_
      filter_upwards [eventually_gt_nhds ha] with x hx
      exact hA x hx
    have hnum : (1 - (1 + elasticity f a) * normMomentA f a) / a = 0 := h1.unique h2
    have hnum0 : 1 - (1 + elasticity f a) * normMomentA f a = 0 :=
      (div_eq_zero_iff.mp hnum).resolve_right ha.ne'
    rw [hA a ha] at hnum0
    have hA₀_ne : A₀ ≠ 0 := hA₀_pos.ne'
    have hmul : (1 + elasticity f a) * A₀ = 1 := by linarith
    have hdiv : 1 + elasticity f a = 1 / A₀ := (eq_div_iff_mul_eq hA₀_ne).mpr hmul
    have hsub : elasticity f a = 1 / A₀ - 1 := by linarith
    have hrw : 1 / A₀ - 1 = (1 - A₀) / A₀ := by field_simp
    linarith
  obtain ⟨A₁, hA₁_pos, hp_pos, hf_eq⟩ := eq_mul_rpow_of_elasticity_const hd h0 hf_pos hE
  exact ⟨A₁, hA₁_pos, _, hp_pos, hf_eq⟩

/-- Power-law rigidity from constant normalized first moment: if $f \in C^1(0, \infty)$ is
positive with $f(0^+) = 0$ and $B(a) = B_0$ for all $a > 0$, then $f(x) = A_1 x^p$ for some
$A_1 > 0, p > 0$. -/
theorem rigidity_of_constant_normMomentB {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Ioi 0))
    (h0 : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0))
    (hf_pos : ∀ x > 0, 0 < f x) {B₀ : ℝ}
    (hB : ∀ a > 0, normMomentB f a = B₀) :
    ∃ A₁ > 0, ∃ p : ℝ, 0 < p ∧ ∀ x > 0, f x = A₁ * x ^ p := by
  have hd : DifferentiableOn ℝ f (Ioi 0) := hf.differentiableOn one_ne_zero
  have hB₀_pos : 0 < B₀ := hB 1 zero_lt_one ▸ normMomentB_pos hf.continuousOn h0 hf_pos zero_lt_one
  have hE : ∀ a > 0, elasticity f a = (1 - 2 * B₀) / B₀ := by
    intro a ha
    have h1 := hasDerivAt_normMomentB hd h0 hf_pos ha
    have h2 : HasDerivAt (normMomentB f) 0 a := by
      refine (hasDerivAt_const a B₀).congr_of_eventuallyEq ?_
      filter_upwards [eventually_gt_nhds ha] with x hx
      exact hB x hx
    have hnum : (1 - (2 + elasticity f a) * normMomentB f a) / a = 0 := h1.unique h2
    have hnum0 : 1 - (2 + elasticity f a) * normMomentB f a = 0 :=
      (div_eq_zero_iff.mp hnum).resolve_right ha.ne'
    rw [hB a ha] at hnum0
    have hB₀_ne : B₀ ≠ 0 := hB₀_pos.ne'
    have hmul : (2 + elasticity f a) * B₀ = 1 := by linarith
    have hdiv : 2 + elasticity f a = 1 / B₀ := (eq_div_iff_mul_eq hB₀_ne).mpr hmul
    have hsub : elasticity f a = 1 / B₀ - 2 := by linarith
    have hrw : 1 / B₀ - 2 = (1 - 2 * B₀) / B₀ := by field_simp
    linarith
  obtain ⟨A₁, hA₁_pos, hp_pos, hf_eq⟩ := eq_mul_rpow_of_elasticity_const hd h0 hf_pos hE
  exact ⟨A₁, hA₁_pos, _, hp_pos, hf_eq⟩

/-- Power-law rigidity from constant normalized second moment: if $f \in C^1(0, \infty)$ is
positive with $f(0^+) = 0$ and $C(a) = C_0$ for all $a > 0$, then $f(x) = A_1 x^p$ for some
$A_1 > 0, p > 0$. -/
theorem rigidity_of_constant_normMomentC {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Ioi 0))
    (h0 : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0))
    (hf_pos : ∀ x > 0, 0 < f x) {C₀ : ℝ}
    (hC : ∀ a > 0, normMomentC f a = C₀) :
    ∃ A₁ > 0, ∃ p : ℝ, 0 < p ∧ ∀ x > 0, f x = A₁ * x ^ p := by
  have hd : DifferentiableOn ℝ f (Ioi 0) := hf.differentiableOn one_ne_zero
  have hC₀_pos : 0 < C₀ := hC 1 zero_lt_one ▸ normMomentC_pos hf.continuousOn h0 hf_pos zero_lt_one
  have hE : ∀ a > 0, elasticity f a = (1 - C₀) / (2 * C₀) := by
    intro a ha
    have h1 := hasDerivAt_normMomentC hd h0 hf_pos ha
    have h2 : HasDerivAt (normMomentC f) 0 a := by
      refine (hasDerivAt_const a C₀).congr_of_eventuallyEq ?_
      filter_upwards [eventually_gt_nhds ha] with x hx
      exact hC x hx
    have hnum : (1 - (1 + 2 * elasticity f a) * normMomentC f a) / a = 0 := h1.unique h2
    have hnum0 : 1 - (1 + 2 * elasticity f a) * normMomentC f a = 0 :=
      (div_eq_zero_iff.mp hnum).resolve_right ha.ne'
    rw [hC a ha] at hnum0
    have hC₀_ne : C₀ ≠ 0 := hC₀_pos.ne'
    have h2C₀_ne : 2 * C₀ ≠ 0 := mul_ne_zero two_pos.ne' hC₀_ne
    have hmul : (1 + 2 * elasticity f a) * C₀ = 1 := by linarith
    have h2mul : elasticity f a * (2 * C₀) = 1 - C₀ := by linarith
    exact (eq_div_iff_mul_eq h2C₀_ne).mpr h2mul
  obtain ⟨A₁, hA₁_pos, hp_pos, hf_eq⟩ := eq_mul_rpow_of_elasticity_const hd h0 hf_pos hE
  exact ⟨A₁, hA₁_pos, _, hp_pos, hf_eq⟩

private lemma integral_sub_eq_of_hasDerivAt_Ioo'' {g g' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hc : ContinuousOn g (Icc a b))
    (hderiv : ∀ x ∈ Ioo a b, HasDerivAt g (g' x) x)
    (hg' : ContinuousOn g' (Icc a b)) :
    ∫ x in a..b, g' x = g b - g a := by
  have ha_mem : Icc a b ∈ nhdsWithin a (Ioi a) :=
    mem_nhdsWithin.mpr ⟨Iio b, isOpen_Iio, hab, fun x hx ↦ ⟨hx.2.le, hx.1.le⟩⟩
  have hb_mem : Icc a b ∈ nhdsWithin b (Iio b) :=
    mem_nhdsWithin.mpr ⟨Ioi a, isOpen_Ioi, hab, fun x hx ↦ ⟨hx.1.le, hx.2.le⟩⟩
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hab hderiv
    (hg'.mono (uIcc_of_le hab.le ▸ Subset.rfl)).intervalIntegrable
    ((hc a (left_mem_Icc.mpr hab.le)).mono_left (nhdsWithin_le_of_mem ha_mem))
    ((hc b (right_mem_Icc.mpr hab.le)).mono_left (nhdsWithin_le_of_mem hb_mem))

private lemma is_const_of_deriv_eq_zero_Ioi' {g : ℝ → ℝ}
    (hd : DifferentiableOn ℝ g (Ioi 0))
    (hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt g 0 x)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : g x = g y := by
  wlog hxy : x ≤ y with H_wlog
  · exact (H_wlog hd hderiv hy hx (le_of_not_ge hxy)).symm
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · rfl
  · obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) hlt
      (hd.continuousOn.mono (fun z hz ↦ hx.trans_le hz.1))
      (fun z hz ↦ hderiv z (hx.trans hz.1))
    rw [eq_comm, div_eq_zero_iff] at hslope
    linarith [hslope.resolve_right (sub_ne_zero.mpr hlt.ne')]

/-- Global convex/concave rigidity at the linear threshold $\lambda = 1/2$: if
$f \in C^2(0, \infty)$ is positive with $f(0^+) = 0$, satisfies the Geometric Scaling Property at
$\lambda = 1/2$, and has non-negative second derivative $f'' \ge 0$ or non-positive second
derivative $f'' \le 0$ on $(0, \infty)$, then $f(x) = A x$ for some $A > 0$. -/
theorem rigidity_of_convex_half_scaling {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Ioi 0))
    (h0 : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0))
    (hf_pos : ∀ x > 0, 0 < f x)
    (hgsp : HasGeometricScaling f (1 / 2))
    (h_sign : (∀ x > 0, 0 ≤ deriv (deriv f) x) ∨ (∀ x > 0, deriv (deriv f) x ≤ 0)) :
    ∃ A > 0, ∀ x > 0, f x = A * x := by
  have hf1 : ContDiffOn ℝ 1 f (Ioi 0) := hf.of_le (by norm_num)
  have hc : ContinuousOn f (Ioi 0) := hf1.continuousOn
  have hd1 : DifferentiableOn ℝ f (Ioi 0) := hf1.differentiableOn one_ne_zero
  have hf'_c1 : ContDiffOn ℝ 1 (deriv f) (Ioi 0) :=
    ((contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_Ioi).mp hf).2.2
  have hd2 : DifferentiableOn ℝ (deriv f) (Ioi 0) := hf'_c1.differentiableOn one_ne_zero
  have hf'_cont : ContinuousOn (deriv f) (Ioi 0) := hf'_c1.continuousOn
  have hf''_cont : ContinuousOn (deriv (deriv f)) (Ioi 0) :=
    ((contDiffOn_succ_iff_deriv_of_isOpen (n := 0) isOpen_Ioi).mp hf'_c1).2.2.continuousOn
  have h_ode := (hasGeometricScaling_iff_delayODE hf1 h0 hf_pos (1 / 2)).mp hgsp
  have hf''_zero : ∀ t > 0, deriv (deriv f) t = 0 := by
    intro t ht
    set a := xBar f t
    have ha_pos : 0 < a := xBar_pos hc h0 hf_pos ht
    have hat : a < t := xBar_lt hc h0 hf_pos ht
    let P : ℝ → ℝ := fun s ↦ (t - s) * deriv f s + f s
    have hsub : Icc a t ⊆ Ioi 0 := fun s hs ↦ ha_pos.trans_le hs.1
    have hP_cont : ContinuousOn P (Icc a t) :=
      ((continuousOn_const.sub continuousOn_id).mul (hf'_cont.mono hsub)).add (hc.mono hsub)
    have hP_deriv : ∀ s ∈ Ioo a t, HasDerivAt P ((t - s) * deriv (deriv f) s) s := by
      intro s hs
      have hs_pos : 0 < s := ha_pos.trans hs.1
      have hsub_s : HasDerivAt (fun u : ℝ ↦ t - u) (-1) s :=
        (hasDerivAt_id s).const_sub t
      have hf's : HasDerivAt (deriv f) (deriv (deriv f) s) s :=
        (hd2.differentiableAt (isOpen_Ioi.mem_nhds hs_pos)).hasDerivAt
      have hfs : HasDerivAt f (deriv f s) s :=
        (hd1.differentiableAt (isOpen_Ioi.mem_nhds hs_pos)).hasDerivAt
      exact ((hsub_s.mul hf's).add hfs).congr_deriv (by ring)
    have hP'_cont : ContinuousOn (fun s ↦ (t - s) * deriv (deriv f) s) (Icc a t) :=
      (continuousOn_const.sub continuousOn_id).mul (hf''_cont.mono hsub)
    have h_int : ∫ s in a..t, (t - s) * deriv (deriv f) s = 0 := by
      rw [integral_sub_eq_of_hasDerivAt_Ioo'' hat hP_cont hP_deriv hP'_cont]
      have h_tangent : f t = f a + (t - a) * deriv f a := by
        have := h_ode t ht
        linarith
      dsimp [P]
      linarith
    have h_zero_on : ∀ s ∈ Ico a t, deriv (deriv f) s = 0 := by
      rcases h_sign with h_nonneg | h_nonpos
      · have h_eq := eqOn_Icc_of_intervalIntegral_nonneg_eq_zero' hat hP'_cont
          (fun s hs ↦ mul_nonneg (sub_nonneg.mpr hs.2) (h_nonneg s (ha_pos.trans_le hs.1))) h_int
        intro s hs
        have h0' := h_eq ⟨hs.1, hs.2.le⟩
        exact (mul_eq_zero.mp h0').resolve_left (sub_pos.mpr hs.2).ne'
      · have h_int_neg : ∫ s in a..t, -((t - s) * deriv (deriv f) s) = 0 := by
          rw [intervalIntegral.integral_neg, h_int, neg_zero]
        have h_eq := eqOn_Icc_of_intervalIntegral_nonneg_eq_zero' hat hP'_cont.neg
          (fun s hs ↦ show 0 ≤ -((t - s) * deriv (deriv f) s) from
            neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs.2)
              (h_nonpos s (ha_pos.trans_le hs.1)))) h_int_neg
        intro s hs
        have h0' : -((t - s) * deriv (deriv f) s) = 0 := h_eq ⟨hs.1, hs.2.le⟩
        exact (mul_eq_zero.mp (neg_eq_zero.mp h0')).resolve_left (sub_pos.mpr hs.2).ne'
    have h_lim_zero : Tendsto (deriv (deriv f)) (nhdsWithin t (Iio t)) (nhds 0) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_gt_nhds hat)]
          with s (hs_lt : s < t) (hs_gt : a < s)
        exact (h_zero_on s ⟨hs_gt.le, hs_lt⟩).symm)
    have h_lim_val : Tendsto (deriv (deriv f)) (nhdsWithin t (Iio t))
        (nhds (deriv (deriv f) t)) :=
      (hf''_cont.continuousAt (isOpen_Ioi.mem_nhds ht)).continuousWithinAt
    exact tendsto_nhds_unique h_lim_val h_lim_zero
  have hf'_const : ∀ x ∈ Ioi (0 : ℝ), ∀ y ∈ Ioi (0 : ℝ), deriv f x = deriv f y :=
    fun x hx y hy ↦ is_const_of_deriv_eq_zero_Ioi' hd2
      (fun z hz ↦ by
        have h1 := (hd2.differentiableAt (isOpen_Ioi.mem_nhds hz)).hasDerivAt
        simpa [hf''_zero z hz] using h1) hx hy
  set A := deriv f 1
  have hf'_eq : ∀ x > 0, deriv f x = A := fun x hx ↦ hf'_const x hx 1 zero_lt_one
  have hg_const : ∀ x ∈ Ioi (0 : ℝ), ∀ y ∈ Ioi (0 : ℝ), (fun u ↦ f u - A * u) x =
      (fun u ↦ f u - A * u) y :=
    fun x hx y hy ↦ is_const_of_deriv_eq_zero_Ioi' (hd1.sub (differentiableOn_id.const_mul A))
      (fun z hz ↦ by
        have h1 := (hd1.differentiableAt (isOpen_Ioi.mem_nhds hz)).hasDerivAt
        have h2 : HasDerivAt (fun u : ℝ ↦ A * u) A z := by
          simpa using (hasDerivAt_id z).const_mul A
        simpa [hf'_eq z hz] using h1.sub h2) hx hy
  have h_diff_zero : f 1 - A * 1 = 0 := by
    have h_ev : (fun _ : ℝ ↦ f 1 - A * 1) =ᶠ[nhdsWithin 0 (Ioi 0)] fun u ↦ f u - A * u := by
      filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
      exact (hg_const u hu 1 zero_lt_one).symm
    have h_lim : Tendsto (fun u ↦ f u - A * u) (nhdsWithin 0 (Ioi 0)) (nhds (0 - A * 0)) :=
      h0.sub ((tendsto_const_nhds (x := A)).mul (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id))
    simpa using tendsto_nhds_unique (tendsto_const_nhds.congr' h_ev) h_lim
  have hf_eq : ∀ x > 0, f x = A * x := by
    intro x hx
    have := hg_const x hx 1 zero_lt_one
    linarith
  have hA_pos : 0 < A := by
    have := hf_pos 1 zero_lt_one
    linarith [hf_eq 1 zero_lt_one]
  exact ⟨A, hA_pos, hf_eq⟩

end SharpRigidityTheorems

section WeightedMeanCounterexample

private lemma integral_const_mul_pow_unit (c : ℝ) (n : ℕ) :
    ∫ x in (0 : ℝ)..1, c * x ^ n = c / ((n : ℝ) + 1) := by
  have hd : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ (c / ((n : ℝ) + 1)) * t ^ (n + 1)) (c * x ^ n) x := by
    intro x _
    refine ((hasDerivAt_pow (n + 1) x).const_mul (c / ((n : ℝ) + 1))).congr_deriv ?_
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  simp

/-- Explicit counterexample $f(x) = x + x^2$ (not assumed to satisfy GSP) refuting the
unconditional algebraic identity used to derive the weighted-mean elasticity formula from
differentiating $\frac{1}{2}\frac{C(a)}{A(a)} = \lambda g_a(\theta(a))$: for
$f(x) = x + x^2 \in C^2(0, \infty)$ ($f > 0$ on $(0, \infty)$, $f(0^+) = 0$) at $a = 1$,
$\frac{\theta(1)}{1 - \theta(1)} \left(\frac{A(1)}{C(1)} - 1\right) = \frac{133}{93}$ and
$E(1 \cdot \theta(1)) = \frac{24}{17}$ both differ from the weighted-mean ratio
$\frac{1}{D(1)}\int_0^1 (s - \theta(1))^2 g_1(s) E(1 \cdot s)\,ds = \frac{33}{25}$. -/
theorem weightedMean_derivation_counterexample :
    ∃ f : ℝ → ℝ, ContDiffOn ℝ 2 f (Ioi 0) ∧
      Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0) ∧
      (∀ x > 0, 0 < f x) ∧
      (theta f 1 / (1 - theta f 1)) * (normMomentA f 1 / normMomentC f 1 - 1) ≠
        (∫ s in (0 : ℝ)..1,
          (s - theta f 1) ^ 2 * rescaledShape f 1 s * elasticity f (1 * s)) /
          quadNormalizerD f 1 ∧
      elasticity f (1 * theta f 1) ≠
        (∫ s in (0 : ℝ)..1,
          (s - theta f 1) ^ 2 * rescaledShape f 1 s * elasticity f (1 * s)) /
          quadNormalizerD f 1 := by
  let f : ℝ → ℝ := fun x ↦ x + x ^ 2
  have hf : ContDiffOn ℝ 2 f (Ioi 0) := contDiffOn_id.add (contDiffOn_id.pow 2)
  have hf1 : ContDiffOn ℝ 1 f (Ioi 0) := hf.of_le (by norm_num)
  have h0 : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have hc0 : Continuous f := by dsimp [f]; fun_prop
    simpa [f] using (hc0.tendsto 0).mono_left nhdsWithin_le_nhds
  have hf_pos : ∀ x > 0, 0 < f x := fun x hx ↦ by dsimp [f]; positivity
  have hF1 : fnF f 1 = 5 / 6 := by
    rw [fnF_def]
    have h_eq : (∫ x in (0 : ℝ)..1, f x) = ∫ x in (0 : ℝ)..1, (1 * x ^ 1 + 1 * x ^ 2) :=
      intervalIntegral.integral_congr fun x _ ↦ by dsimp [f]; ring
    rw [h_eq, intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1),
      integral_const_mul_pow_unit, integral_const_mul_pow_unit]
    norm_num
  have hH1 : fnH f 1 = 7 / 12 := by
    rw [fnH_def]
    have h_eq : (∫ x in (0 : ℝ)..1, x * f x) = ∫ x in (0 : ℝ)..1, (1 * x ^ 2 + 1 * x ^ 3) :=
      intervalIntegral.integral_congr fun x _ ↦ by dsimp [f]; ring
    rw [h_eq, intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1),
      integral_const_mul_pow_unit, integral_const_mul_pow_unit]
    norm_num
  have hG1 : fnG f 1 = 31 / 30 := by
    rw [fnG_def]
    have h_eq : (∫ x in (0 : ℝ)..1, f x ^ 2) =
        ∫ x in (0 : ℝ)..1, (1 * x ^ 2 + (2 * x ^ 3 + 1 * x ^ 4)) :=
      intervalIntegral.integral_congr fun x _ ↦ by dsimp [f]; ring
    rw [h_eq, intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1),
      intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop) 0 1)
        (Continuous.intervalIntegrable (by fun_prop) 0 1),
      integral_const_mul_pow_unit, integral_const_mul_pow_unit, integral_const_mul_pow_unit]
    norm_num
  have hf1_val : f 1 = 2 := by dsimp [f]; norm_num
  have hA1 : normMomentA f 1 = 5 / 12 := by
    rw [normMomentA_eq_div one_ne_zero, hF1, hf1_val]; norm_num
  have hB1 : normMomentB f 1 = 7 / 24 := by
    rw [normMomentB_eq_div one_ne_zero, hH1, hf1_val]; norm_num
  have hC1 : normMomentC f 1 = 31 / 120 := by
    rw [normMomentC_eq_div one_ne_zero, hG1, hf1_val]; norm_num
  have hth1 : theta f 1 = 7 / 10 := by
    rw [theta_def, hA1, hB1]; norm_num
  have hD1 : quadNormalizerD f 1 = 1 / 48 := by
    rw [quadNormalizerD_def, hth1]
    have h_eq : (∫ s in (0 : ℝ)..1, (s - 7 / 10) ^ 2 * rescaledShape f 1 s) =
        ∫ s in (0 : ℝ)..1,
          ((1 / 2 : ℝ) * s ^ 4 + (-(1 / 5 : ℝ) * s ^ 3 +
            (-(91 / 200 : ℝ) * s ^ 2 + (49 / 200 : ℝ) * s ^ 1))) := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [rescaledShape_def, hf1_val]
      dsimp [f]; ring
    rw [h_eq,
      intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop) 0 1)
        (Continuous.intervalIntegrable (by fun_prop) 0 1),
      intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop) 0 1)
        (Continuous.intervalIntegrable (by fun_prop) 0 1),
      intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop) 0 1)
        (Continuous.intervalIntegrable (by fun_prop) 0 1),
      integral_const_mul_pow_unit, integral_const_mul_pow_unit,
      integral_const_mul_pow_unit, integral_const_mul_pow_unit]
    norm_num
  have hE_th : elasticity f (1 * theta f 1) = 24 / 17 := by
    rw [hth1, one_mul, elasticity_def]
    have hd : HasDerivAt f (1 + 2 * (7 / 10 : ℝ)) (7 / 10) := by
      simpa [f] using (hasDerivAt_id (7 / 10 : ℝ)).fun_add (hasDerivAt_pow 2 (7 / 10 : ℝ))
    rw [hd.deriv]
    dsimp [f]; norm_num
  have hi_wm : IntervalIntegrable
      (fun u ↦ u * (u - 1 * theta f 1) ^ 2 * deriv f u) volume 0 1 := by
    have hdc : ContinuousOn (deriv f) (Ioi 0) :=
      ((contDiffOn_succ_iff_deriv_of_isOpen (n := 0) isOpen_Ioi).mp hf1).2.2.continuousOn
    have hc_u : ContinuousOn (fun u ↦ u * (u - 1 * theta f 1) ^ 2 * deriv f u) (Ioi 0) :=
      (continuousOn_id.mul ((continuousOn_id.sub continuousOn_const).pow 2)).mul hdc
    have h0_u : Tendsto (fun u ↦ u * (u - 1 * theta f 1) ^ 2 * deriv f u)
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      have hd_eq : ∀ u > 0, deriv f u = 1 + 2 * u := fun u _ ↦ by
        have hdu : HasDerivAt f (1 + 2 * u) u := by
          simpa [f] using (hasDerivAt_id u).fun_add (hasDerivAt_pow 2 u)
        exact hdu.deriv
      have h_ev : (fun u ↦ u * (u - 1 * theta f 1) ^ 2 * (1 + 2 * u)) =ᶠ[nhdsWithin 0 (Ioi 0)]
          fun u ↦ u * (u - 1 * theta f 1) ^ 2 * deriv f u := by
        filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
        rw [hd_eq u hu]
      have h_cont_poly : Continuous (fun u : ℝ ↦ u * (u - 1 * theta f 1) ^ 2 * (1 + 2 * u)) := by
        fun_prop
      have h_lim' : Tendsto (fun u : ℝ ↦ u * (u - 1 * theta f 1) ^ 2 * (1 + 2 * u))
          (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
        simpa using (h_cont_poly.tendsto 0).mono_left nhdsWithin_le_nhds
      exact h_lim'.congr' h_ev
    exact intervalIntegrable_of_continuousOn_Ioi hc_u h0_u zero_le_one
  have hWM := weighted_elasticity_mean_eq hf1 h0 hf_pos zero_lt_one hi_wm
  rw [hth1, hD1] at hWM
  refine ⟨f, hf, h0, hf_pos, ?_, ?_⟩
  · rw [hth1, hA1, hC1, hD1, hWM]; norm_num
  · rw [hE_th, hth1, hD1, hWM]; norm_num

end WeightedMeanCounterexample

end Papers.arxiv_2510_22428
