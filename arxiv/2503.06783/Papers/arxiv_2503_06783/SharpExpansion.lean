module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernard Bercu, Stefano Favaro, "A new look
   on large deviations and concentration inequalities for the Ewens-Pitman model",
   arXiv:2503.06783, https://arxiv.org/abs/2503.06783. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_06783.GeneratingFunction
public import Papers.arxiv_2503_06783.MittagLefflerBranchCut
public import Papers.arxiv_2503_06783.RateFunction

import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Sharp Asymptotic Expansion and Non-Asymptotic MGF Bounds for $\theta = 0$

Formalizes Lemma `\label{L-DEVMNT}` (`\eqref{MNT}`, `\eqref{RNT}`, `\eqref{SHARPMNT2}`,
`\eqref{SHARPMNT3}`, `\eqref{SHARPMNT4}`), the remainder positivity and upper bounds
(`\eqref{RNTNUB}` via Wendel's inequality), and the two-sided sharp moment-generating function
bounds (`\eqref{ULBMNT}`) of
*A new look on large deviations and concentration inequalities for the Ewens-Pitman model*
(`arXiv:2503.06783`):
$$m_n(t) = \frac{1}{\alpha} d(t)^{-n} - R_n(t), \qquad
d(t) = 1 - \left(\frac{e^t - 1}{e^t}\right)^{1/\alpha},$$
together with
$$\frac{1}{\alpha} d(t)^{-n} \left(1 - \frac{n^{1 - \alpha} \Gamma(1 + \alpha) d(t)^n}
{(n - \alpha)\pi \sin(\pi\alpha)(1 - e^{-t})}\right) < m_n(t) < \frac{1}{\alpha} d(t)^{-n}.$$

## Main declarations

- `epMGFRest`, `epMGFRest_def`: integral remainder term $R_n(t)$ (`\eqref{RNT}`).
- `epMGF_theta_zero_eq_integral_mittagLefflerOne`: one-parameter Mittag-Leffler integral formula
  for $m_n(t)$ at $\theta = 0$ (`\eqref{SHARPMNT2}`).
- `integrableOn_epMGFRest_integrand`: half-line integrability of the outer remainder integrand.
- `epMGF_theta_zero_eq_sub_rest`, `epMGF_theta_zero_eq_sub_rest_npow`: sharp decomposition
  $m_n(t) = \alpha^{-1} d(t)^{-n} - R_n(t)$ (Lemma `\label{L-DEVMNT}`, `\eqref{MNT}`).
- `epMGFRest_pos`, `epMGFRest_le_gamma`, `epMGFRest_lt_gamma`: positivity and Gamma ratio bound
  for $R_n(t)$ (`\eqref{RNTNUB}`).
- `gamma_add_le_rpow_mul_gamma`: Wendel's inequality $\Gamma(x + s) \le x^s \Gamma(x)$ for
  $x > 0$ and $s \in [0, 1]$.
- `epMGFRest_le`, `epMGFRest_lt`: explicit upper bound on $R_n(t)$ (`\eqref{RNTNUB}`).
- `epMGF_theta_zero_lt_upper`, `epMGF_theta_zero_gt_lower`: two-sided sharp bounds on $m_n(t)$
  (`\eqref{ULBMNT}`).
- `epMGFGeneratingFunction_summable`, `epMGFGeneratingFunction_not_summable`,
  `epMGFGeneratingFunction_summable_iff`: exact disk of convergence
  $\|z\| < \mathrm{epMGFRadius}(\alpha, t)$ of the generating series $F(t, z)$ (repaired Lemma
  `\label{L-GF}`, `\eqref{RF}`).

## Source correspondence

Corresponds to `main.tex` (arXiv:2503.06783):
- Section 2.1 (lines 388–392, 525–572, Lemma `\label{L-GF}`, `\eqref{RF}`, Lemma `\label{L-DEVMNT}`,
  `\eqref{MNT}`, `\eqref{RNT}`, `\eqref{SHARPMNT2}`, `\eqref{SHARPMNT3}`, `\eqref{SHARPMNT4}`):
  `epMGFRest`, `epMGFRest_def`, `epMGF_theta_zero_eq_integral_mittagLefflerOne`,
  `integrableOn_epMGFRest_integrand`, `epMGF_theta_zero_eq_sub_rest`,
  `epMGF_theta_zero_eq_sub_rest_npow`, `epMGFGeneratingFunction_summable`,
  `epMGFGeneratingFunction_not_summable`, `epMGFGeneratingFunction_summable_iff`.
- Section 3 (lines 629–648, `\eqref{RNTNUB}`, `\eqref{ULBMNT}`):
  `epMGFRest_pos`, `epMGFRest_le_gamma`, `epMGFRest_lt_gamma`, `gamma_add_le_rpow_mul_gamma`,
  `epMGFRest_le`, `epMGFRest_lt`, `epMGF_theta_zero_lt_upper`, `epMGF_theta_zero_gt_lower`.

## Formalization Notes

- Display `\eqref{RF}` in Lemma `\label{L-GF}` (`main.tex`, line 391) is repaired to the exact
  radius $\mathrm{epMGFRadius}(\alpha, t)$, characterized by
  `epMGFGeneratingFunction_summable_iff` (see `GeneratingFunction.lean` and
  `README.md#formalization-notes` §1).
-/

public section

namespace Papers.arxiv_2503_06783

open Filter MeasureTheory Set Topology
open scoped ENNReal Nat Real

/-! ### Remainder Definition and Mittag-Leffler Integral Representation -/

/-- Remainder term $R_n(t) = \frac{1}{(n-1)!} \int_0^\infty y^{n-1} e^{-y}
\int_0^\infty G_\alpha(x, (1 - e^{-t}) y^\alpha)\,dx\,dy$ in the sharp expansion of $m_n(t)$
when $\theta = 0$ (`\eqref{RNT}`). -/
noncomputable def epMGFRest (α : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  (1 / ((n - 1).factorial : ℝ)) *
    ∫ y in Set.Ioi (0 : ℝ), y ^ ((n : ℝ) - 1) * Real.exp (-y) *
      ∫ x in Set.Ioi (0 : ℝ), mlBranchKernel α x ((1 - Real.exp (-t)) * y ^ α)

/-- Definitional unfolding of `epMGFRest`. -/
theorem epMGFRest_def (α : ℝ) (n : ℕ) (t : ℝ) :
    epMGFRest α n t =
      (1 / ((n - 1).factorial : ℝ)) *
        ∫ y in Set.Ioi (0 : ℝ), y ^ ((n : ℝ) - 1) * Real.exp (-y) *
          ∫ x in Set.Ioi (0 : ℝ), mlBranchKernel α x ((1 - Real.exp (-t)) * y ^ α) := by
  unfold epMGFRest
  rfl

private lemma gamma_natCast_eq_pred_factorial {n : ℕ} (hn : 1 ≤ n) :
    Real.Gamma (n : ℝ) = ((n - 1).factorial : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  rw [Nat.succ_sub_one, Nat.cast_succ, Real.Gamma_nat_eq_factorial]

/-- Integral representation (`\eqref{SHARPMNT2}`) of $m_n(t)$ at $\theta = 0$ in terms of the
one-parameter Mittag-Leffler function $E_\alpha$:
$$m_n(t) = \frac{1}{(n - 1)!} \int_0^\infty y^{n - 1} e^{-y}
E_\alpha\bigl((1 - e^{-t}) y^\alpha\bigr)\,dy.$$ -/
theorem epMGF_theta_zero_eq_integral_mittagLefflerOne {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) :
    epMGF α 0 n t =
      (1 / ((n - 1).factorial : ℝ)) *
        ∫ y in Set.Ioi (0 : ℝ), y ^ ((n : ℝ) - 1) * Real.exp (-y) *
          Real.mittagLefflerOne α ((1 - Real.exp (-t)) * y ^ α) := by
  have hprab := epMGF_eq_integral_prabhakar hα0 hα1 (neg_lt_zero.mpr hα0) hn ht
  rw [hprab]
  simp only [zero_add, zero_div, mul_zero, Real.Gamma_one, Real.exp_zero, mul_one, add_zero,
    gamma_natCast_eq_pred_factorial hn]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
  rw [Real.prabhakar_one_gamma, Real.mittagLefflerOne_def]

/-! ### Elementary Helpers, Integrability, and Lemma `L-DEVMNT` -/

private lemma one_sub_exp_neg_pos {t : ℝ} (ht : 0 < t) : 0 < 1 - Real.exp (-t) :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))

private lemma sin_pi_mul_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    0 < Real.sin (Real.pi * α) :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])

private lemma contractionFactor_eq_one_sub_exp_neg (α t : ℝ) :
    contractionFactor α t = 1 - (1 - Real.exp (-t)) ^ (1 / α) := by
  rw [contractionFactor_def, sub_div, div_self (Real.exp_pos t).ne', one_div, Real.exp_neg]

private lemma rpow_arg_inv_eq {α t y : ℝ} (hα0 : 0 < α) (ht : 0 < t) (hy : 0 < y) :
    ((1 - Real.exp (-t)) * y ^ α) ^ (1 / α) = (1 - Real.exp (-t)) ^ (1 / α) * y := by
  rw [Real.mul_rpow (one_sub_exp_neg_pos ht).le (Real.rpow_nonneg hy.le α),
    ← Real.rpow_mul hy.le, mul_one_div_cancel hα0.ne', Real.rpow_one]

private lemma exp_neg_mul_exp_rpow_arg {α t y : ℝ} (hα0 : 0 < α) (ht : 0 < t) (hy : 0 < y) :
    Real.exp (-y) * Real.exp (((1 - Real.exp (-t)) * y ^ α) ^ (1 / α)) =
      Real.exp (-(contractionFactor α t * y)) := by
  rw [← Real.exp_add, rpow_arg_inv_eq hα0 ht hy, contractionFactor_eq_one_sub_exp_neg]
  congr 1
  ring

private lemma integrableOn_rpow_mul_exp_neg_mul_Ioi {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * Real.exp (-(r * t))) (Set.Ioi 0) := by
  rw [← integrable_indicator_iff measurableSet_Ioi]
  have h1 : Integrable (fun u : ℝ ↦ (Set.Ioi (0 : ℝ)).indicator
      (fun x : ℝ ↦ Real.exp (-x) * x ^ (a - 1)) (r * u)) :=
    ((integrable_indicator_iff measurableSet_Ioi).mpr
      (Real.GammaIntegral_convergent ha)).comp_mul_left' hr.ne'
  refine (h1.const_mul (r ^ (-(a - 1)))).congr (ae_of_all _ fun u ↦ ?_)
  by_cases hu : 0 < u
  · have hru : 0 < r * u := mul_pos hr hu
    simp only [Set.mem_Ioi, hu, hru, Set.indicator_of_mem]
    rw [Real.mul_rpow hr.le hu.le, ← mul_assoc, ← mul_assoc, mul_comm (r ^ (-(a - 1))),
      mul_assoc _ (r ^ (-(a - 1))), ← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero, mul_one]
    ring
  · have hru : ¬ 0 < r * u := fun h ↦ hu ((mul_pos_iff_of_pos_left hr).mp h)
    simp [Set.mem_Ioi, hu, hru]

private lemma negBranchDenom_pos_of_pos {α x z : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (_hx : 0 < x) (hz : 0 < z) :
    0 < x ^ 2 - 2 * x * z * Real.cos (Real.pi * α) + z ^ 2 := by
  have hsin := sin_pi_mul_pos hα0 hα1
  have hsc : Real.sin (Real.pi * α) ^ 2 + Real.cos (Real.pi * α) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq _
  have hid : x ^ 2 - 2 * x * z * Real.cos (Real.pi * α) + z ^ 2 =
      (x - z * Real.cos (Real.pi * α)) ^ 2 + (z * Real.sin (Real.pi * α)) ^ 2 +
        z ^ 2 * (1 - (Real.sin (Real.pi * α) ^ 2 + Real.cos (Real.pi * α) ^ 2)) := by ring
  rw [hsc, sub_self, mul_zero, add_zero] at hid
  nlinarith [sq_nonneg (x - z * Real.cos (Real.pi * α)), sq_pos_of_pos (mul_pos hz hsin)]

private lemma aestronglyMeasurable_inner_mlBranchKernel {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ht : 0 < t) :
    AEStronglyMeasurable
      (fun y : ℝ ↦ ∫ x in Set.Ioi (0 : ℝ), mlBranchKernel α x ((1 - Real.exp (-t)) * y ^ α))
      (volume.restrict (Set.Ioi 0)) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioi 0)
  have hcont : ContinuousOn
      (fun p : ℝ × ℝ ↦ mlBranchKernel α p.2 ((1 - Real.exp (-t)) * p.1 ^ α))
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) := by
    simp_rw [mlBranchKernel_def]
    have hz : ContinuousOn (fun p : ℝ × ℝ ↦ (1 - Real.exp (-t)) * p.1 ^ α)
        (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) :=
      continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_fst
        fun (p : ℝ × ℝ) hp ↦ Or.inl (Set.mem_Ioi.mp hp.1).ne')
    refine (continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
      (ContinuousOn.rpow_const continuousOn_snd
        fun (p : ℝ × ℝ) (hp : p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) ↦
          Or.inl (Set.mem_Ioi.mp (Set.mem_prod.mp hp).2).ne').neg)).mul ?_
    refine (hz.mul continuousOn_const).div ?_ fun (p : ℝ × ℝ) hp ↦ ?_
    · exact ((continuousOn_snd.pow 2).sub
        (((continuousOn_const.mul continuousOn_snd).mul hz).mul continuousOn_const)).add
        (hz.pow 2)
    · have hz0 : 0 < (1 - Real.exp (-t)) * p.1 ^ α :=
        mul_pos (one_sub_exp_neg_pos ht) (Real.rpow_pos_of_pos (Set.mem_Ioi.mp hp.1) α)
      exact (negBranchDenom_pos_of_pos hα0 hα1 (Set.mem_Ioi.mp hp.2) hz0).ne'
  have hmeas_prod : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ mlBranchKernel α p.2 ((1 - Real.exp (-t)) * p.1 ^ α))
      (μ.prod μ) := by
    dsimp only [μ]
    rw [Measure.prod_restrict]
    exact hcont.aestronglyMeasurable (measurableSet_Ioi.prod measurableSet_Ioi)
  exact hmeas_prod.integral_prod_right'

/-- Half-line integrability of the outer remainder integrand
$y \mapsto y^{n-1} e^{-y} \int_0^\infty G_\alpha(x, (1 - e^{-t}) y^\alpha)\,dx$ on $(0, \infty)$
for $\alpha \in (0, 1)$, $n \ge 1$, and $t > 0$. -/
theorem integrableOn_epMGFRest_integrand {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) :
    IntegrableOn
      (fun y : ℝ ↦ y ^ ((n : ℝ) - 1) * Real.exp (-y) *
        ∫ x in Set.Ioi (0 : ℝ), mlBranchKernel α x ((1 - Real.exp (-t)) * y ^ α))
      (Set.Ioi 0) := by
  have hsin := sin_pi_mul_pos hα0 hα1
  have het := one_sub_exp_neg_pos ht
  have hnα : 0 < (n : ℝ) - α := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  let C : ℝ := Real.Gamma α / (Real.pi * Real.sin (Real.pi * α) * (1 - Real.exp (-t)))
  have hdom : IntegrableOn (fun y : ℝ ↦ C * (y ^ ((n : ℝ) - α - 1) * Real.exp (-y)))
      (Set.Ioi 0) := by
    refine ((Real.GammaIntegral_convergent hnα).congr (ae_of_all _ fun y ↦ ?_)).const_mul C
    dsimp only
    ring
  have hmeas : AEStronglyMeasurable
      (fun y : ℝ ↦ y ^ ((n : ℝ) - 1) * Real.exp (-y) *
        ∫ x in Set.Ioi (0 : ℝ), mlBranchKernel α x ((1 - Real.exp (-t)) * y ^ α))
      (volume.restrict (Set.Ioi 0)) := by
    have hpow : AEStronglyMeasurable (fun y : ℝ ↦ y ^ ((n : ℝ) - 1) * Real.exp (-y))
        (volume.restrict (Set.Ioi 0)) :=
      ((measurable_id.pow_const ((n : ℝ) - 1)).mul
        (Real.measurable_exp.comp measurable_neg)).aestronglyMeasurable
    exact hpow.mul (aestronglyMeasurable_inner_mlBranchKernel hα0 hα1 ht)
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hy0 : 0 < y := Set.mem_Ioi.mp hy
  have hz0 : 0 < (1 - Real.exp (-t)) * y ^ α :=
    mul_pos het (Real.rpow_pos_of_pos hy0 α)
  have hint_nonneg :
      0 ≤ ∫ x in Set.Ioi (0 : ℝ), mlBranchKernel α x ((1 - Real.exp (-t)) * y ^ α) :=
    setIntegral_nonneg measurableSet_Ioi fun x hx ↦
      mlBranchKernel_nonneg hα0 hα1 (Set.mem_Ioi.mp hx) hz0
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hy0.le _) (Real.exp_nonneg _))
    hint_nonneg)]
  have hint_le := integral_mlBranchKernel_le hα0 hα1 hz0
  have hpow_div : y ^ ((n : ℝ) - 1) / y ^ α = y ^ ((n : ℝ) - α - 1) := by
    rw [← Real.rpow_sub hy0]
    congr 1
    ring
  calc y ^ ((n : ℝ) - 1) * Real.exp (-y) *
          ∫ x in Set.Ioi (0 : ℝ), mlBranchKernel α x ((1 - Real.exp (-t)) * y ^ α)
      ≤ y ^ ((n : ℝ) - 1) * Real.exp (-y) *
          (Real.Gamma α / (Real.pi * Real.sin (Real.pi * α) * ((1 - Real.exp (-t)) * y ^ α))) :=
        mul_le_mul_of_nonneg_left hint_le
          (mul_nonneg (Real.rpow_nonneg hy0.le _) (Real.exp_nonneg _))
    _ = C * ((y ^ ((n : ℝ) - 1) / y ^ α) * Real.exp (-y)) := by
        dsimp only [C]
        have hyα : y ^ α ≠ 0 := (Real.rpow_pos_of_pos hy0 α).ne'
        field_simp [Real.pi_ne_zero, hsin.ne', het.ne', hyα]
    _ = C * (y ^ ((n : ℝ) - α - 1) * Real.exp (-y)) := by rw [hpow_div]

/-- Sharp asymptotic expansion of $m_n(t)$ at $\theta = 0$ (Lemma `\label{L-DEVMNT}`,
`\eqref{MNT}`, `\eqref{SHARPMNT3}`, `\eqref{SHARPMNT4}`): for $\alpha \in (0, 1)$, $n \ge 1$,
and $t > 0$,
$$m_n(t) = \frac{1}{\alpha} d(t)^{-n} - R_n(t).$$ -/
theorem epMGF_theta_zero_eq_sub_rest {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) :
    epMGF α 0 n t = (1 / α) * (contractionFactor α t) ^ (-(n : ℝ)) - epMGFRest α n t := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hd_pos : 0 < contractionFactor α t := contractionFactor_pos hα0 ht
  have het := one_sub_exp_neg_pos ht
  have hmain_int :
      IntegrableOn (fun y : ℝ ↦ (1 / α) * (y ^ ((n : ℝ) - 1) *
        Real.exp (-(contractionFactor α t * y)))) (Set.Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_Ioi hn_pos hd_pos).const_mul (1 / α)
  have hrest_int := integrableOn_epMGFRest_integrand hα0 hα1 hn ht
  have hsplit :
      (∫ y in Set.Ioi (0 : ℝ), y ^ ((n : ℝ) - 1) * Real.exp (-y) *
        Real.mittagLefflerOne α ((1 - Real.exp (-t)) * y ^ α)) =
      (1 / α) * (∫ y in Set.Ioi (0 : ℝ),
        y ^ ((n : ℝ) - 1) * Real.exp (-(contractionFactor α t * y))) -
      ∫ y in Set.Ioi (0 : ℝ), y ^ ((n : ℝ) - 1) * Real.exp (-y) *
        ∫ x in Set.Ioi (0 : ℝ), mlBranchKernel α x ((1 - Real.exp (-t)) * y ^ α) := by
    have hcongr :
        (∫ y in Set.Ioi (0 : ℝ), y ^ ((n : ℝ) - 1) * Real.exp (-y) *
          Real.mittagLefflerOne α ((1 - Real.exp (-t)) * y ^ α)) =
        ∫ y in Set.Ioi (0 : ℝ),
          ((1 / α) * (y ^ ((n : ℝ) - 1) * Real.exp (-(contractionFactor α t * y))) -
            y ^ ((n : ℝ) - 1) * Real.exp (-y) *
              ∫ x in Set.Ioi (0 : ℝ), mlBranchKernel α x ((1 - Real.exp (-t)) * y ^ α)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
      have hy0 : 0 < y := Set.mem_Ioi.mp hy
      have hz0 : 0 < (1 - Real.exp (-t)) * y ^ α :=
        mul_pos het (Real.rpow_pos_of_pos hy0 α)
      rw [mittagLefflerOne_pos_eq_sub_integral hα0 hα1 hz0, mul_sub]
      congr 1
      calc y ^ ((n : ℝ) - 1) * Real.exp (-y) *
              ((1 / α) * Real.exp (((1 - Real.exp (-t)) * y ^ α) ^ (1 / α)))
          = (1 / α) * (y ^ ((n : ℝ) - 1) *
              (Real.exp (-y) * Real.exp (((1 - Real.exp (-t)) * y ^ α) ^ (1 / α)))) := by ring
        _ = (1 / α) * (y ^ ((n : ℝ) - 1) * Real.exp (-(contractionFactor α t * y))) := by
              rw [exp_neg_mul_exp_rpow_arg hα0 ht hy0]
    rw [hcongr, integral_sub hmain_int hrest_int, integral_const_mul]
  have hgamma :
      (∫ y in Set.Ioi (0 : ℝ), y ^ ((n : ℝ) - 1) * Real.exp (-(contractionFactor α t * y))) =
        ((n - 1).factorial : ℝ) * (contractionFactor α t) ^ (-(n : ℝ)) := by
    rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hn_pos hd_pos,
      gamma_natCast_eq_pred_factorial hn, one_div, Real.inv_rpow hd_pos.le,
      ← Real.rpow_neg hd_pos.le, mul_comm]
  rw [epMGF_theta_zero_eq_integral_mittagLefflerOne hα0 hα1 hn ht, hsplit, hgamma,
    mul_sub, epMGFRest_def]
  congr 1
  have hfac_ne : ((n - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hα0.ne', hfac_ne]

/-- Natural-power form of `epMGF_theta_zero_eq_sub_rest` (`\eqref{MNT}`):
$$m_n(t) = \frac{1}{\alpha} \bigl(d(t)^n\bigr)^{-1} - R_n(t).$$ -/
theorem epMGF_theta_zero_eq_sub_rest_npow {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) :
    epMGF α 0 n t = (1 / α) * ((contractionFactor α t) ^ n)⁻¹ - epMGFRest α n t := by
  have hd_pos : 0 < contractionFactor α t := contractionFactor_pos hα0 ht
  rw [epMGF_theta_zero_eq_sub_rest hα0 hα1 hn ht, Real.rpow_neg hd_pos.le, Real.rpow_natCast]

/-! ### Remainder Positivity, Wendel's Inequality, and Two-Sided MGF Bounds -/

private lemma integral_mlBranchKernel_pos {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) :
    0 < ∫ x in Set.Ioi (0 : ℝ), mlBranchKernel α x z := by
  have hsin := sin_pi_mul_pos hα0 hα1
  have hpos : ∀ x ∈ Set.Ioi (0 : ℝ), 0 < mlBranchKernel α x z := by
    intro x hx
    have hx0 : 0 < x := Set.mem_Ioi.mp hx
    have hden := negBranchDenom_pos_of_pos hα0 hα1 hx0 hz
    rw [mlBranchKernel_def]
    positivity
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ (hpos x hx).le)
    (integrableOn_mlBranchKernel_Ioi hα0 hα1 hz)]
  have hsub : Set.Ioi (0 : ℝ) ⊆ Function.support (fun x ↦ mlBranchKernel α x z) ∩ Set.Ioi 0 :=
    fun x hx ↦ ⟨Function.mem_support.mpr (hpos x hx).ne', hx⟩
  exact lt_of_lt_of_le (by simp) (measure_mono hsub)

/-- Strict positivity $0 < R_n(t)$ of the expansion remainder (`\eqref{RNTNUB}`) for
$\alpha \in (0, 1)$, $n \ge 1$, and $t > 0$. -/
theorem epMGFRest_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {n : ℕ} (hn : 1 ≤ n) {t : ℝ}
    (ht : 0 < t) :
    0 < epMGFRest α n t := by
  have het := one_sub_exp_neg_pos ht
  have hpos : ∀ y ∈ Set.Ioi (0 : ℝ),
      0 < y ^ ((n : ℝ) - 1) * Real.exp (-y) *
        ∫ x in Set.Ioi (0 : ℝ), mlBranchKernel α x ((1 - Real.exp (-t)) * y ^ α) := by
    intro y hy
    have hy0 : 0 < y := Set.mem_Ioi.mp hy
    have hz0 : 0 < (1 - Real.exp (-t)) * y ^ α :=
      mul_pos het (Real.rpow_pos_of_pos hy0 α)
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos hy0 _) (Real.exp_pos _))
      (integral_mlBranchKernel_pos hα0 hα1 hz0)
  have hint_pos :
      0 < ∫ y in Set.Ioi (0 : ℝ), y ^ ((n : ℝ) - 1) * Real.exp (-y) *
        ∫ x in Set.Ioi (0 : ℝ), mlBranchKernel α x ((1 - Real.exp (-t)) * y ^ α) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦ (hpos y hy).le)
      (integrableOn_epMGFRest_integrand hα0 hα1 hn ht)]
    have hsub : Set.Ioi (0 : ℝ) ⊆
        Function.support (fun y : ℝ ↦ y ^ ((n : ℝ) - 1) * Real.exp (-y) *
          ∫ x in Set.Ioi (0 : ℝ), mlBranchKernel α x ((1 - Real.exp (-t)) * y ^ α)) ∩
          Set.Ioi 0 :=
      fun y hy ↦ ⟨Function.mem_support.mpr (hpos y hy).ne', hy⟩
    exact lt_of_lt_of_le (by simp) (measure_mono hsub)
  rw [epMGFRest_def]
  positivity

private lemma exp_neg_rpow_inv_integral {α : ℝ} (hα0 : 0 < α) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-x ^ (1 / α))) (Set.Ioi 0) ∧
      (∫ x in Set.Ioi (0 : ℝ), Real.exp (-x ^ (1 / α))) = α * Real.Gamma α := by
  have himg : (fun u : ℝ ↦ u ^ α) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext x
    simp only [Set.mem_image, Set.mem_Ioi]
    refine ⟨fun ⟨u, hu, hux⟩ ↦ hux ▸ Real.rpow_pos_of_pos hu α,
      fun hx ↦ ⟨x ^ (1 / α), Real.rpow_pos_of_pos hx _, ?_⟩⟩
    rw [← Real.rpow_mul hx.le, one_div_mul_cancel hα0.ne', Real.rpow_one]
  have hinj : Set.InjOn (fun u : ℝ ↦ u ^ α) (Set.Ioi (0 : ℝ)) := by
    intro u₁ hu₁ u₂ hu₂ h
    dsimp only at h
    have h1 : (u₁ ^ α) ^ (1 / α) = u₁ := by
      rw [← Real.rpow_mul (Set.mem_Ioi.mp hu₁).le, mul_one_div_cancel hα0.ne', Real.rpow_one]
    have h2 : (u₂ ^ α) ^ (1 / α) = u₂ := by
      rw [← Real.rpow_mul (Set.mem_Ioi.mp hu₂).le, mul_one_div_cancel hα0.ne', Real.rpow_one]
    exact h1.symm.trans ((congrArg (fun w : ℝ ↦ w ^ (1 / α)) h).trans h2)
  have hderiv : ∀ u ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (fun u : ℝ ↦ u ^ α) (α * u ^ (α - 1)) (Set.Ioi 0) u :=
    fun u hu ↦ (Real.hasDerivAt_rpow_const (Or.inl (Set.mem_Ioi.mp hu).ne')).hasDerivWithinAt
  have heq : Set.EqOn (fun u : ℝ ↦ |α * u ^ (α - 1)| • Real.exp (-(u ^ α) ^ (1 / α)))
      (fun u : ℝ ↦ α * (Real.exp (-u) * u ^ (α - 1))) (Set.Ioi 0) := by
    intro u hu
    have hu0 : 0 < u := Set.mem_Ioi.mp hu
    have hpow : (u ^ α) ^ (1 / α) = u := by
      rw [← Real.rpow_mul hu0.le, mul_one_div_cancel hα0.ne', Real.rpow_one]
    dsimp only
    rw [smul_eq_mul, abs_of_pos (mul_pos hα0 (Real.rpow_pos_of_pos hu0 _)), hpow]
    ring
  refine ⟨?_, ?_⟩
  · rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hderiv hinj]
    exact IntegrableOn.congr_fun ((Real.GammaIntegral_convergent hα0).const_mul α) heq.symm
      measurableSet_Ioi
  · conv_lhs => rw [← himg]
    rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj,
      setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul, ← Real.Gamma_eq_integral hα0]

private lemma integral_mlBranchKernel_lt {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) :
    (∫ x in Set.Ioi (0 : ℝ), mlBranchKernel α x z) <
      Real.Gamma α / (Real.pi * Real.sin (Real.pi * α) * z) := by
  have hsin := sin_pi_mul_pos hα0 hα1
  let c : ℝ := 1 / (Real.pi * α * Real.sin (Real.pi * α) * z)
  have hc : 0 < c := by positivity
  let g : ℝ → ℝ := fun x ↦ c * Real.exp (-x ^ (1 / α))
  let f : ℝ → ℝ := fun x ↦ mlBranchKernel α x z
  have hg_int : IntegrableOn g (Set.Ioi 0) := (exp_neg_rpow_inv_integral hα0).1.const_mul c
  have hf_int : IntegrableOn f (Set.Ioi 0) := integrableOn_mlBranchKernel_Ioi hα0 hα1 hz
  have hle : ∀ x ∈ Set.Ioi (0 : ℝ), f x ≤ g x := fun x hx ↦
    (mlBranchKernel_le hα0 hα1 (Set.mem_Ioi.mp hx) hz).trans_eq (by dsimp only [g, c]; ring)
  let x₀ : ℝ := z * |Real.cos (Real.pi * α)| + 1
  have hx₀ : x₀ ∈ Set.Ioi (0 : ℝ) := by
    rw [Set.mem_Ioi]
    dsimp only [x₀]
    positivity
  have hstrict_x₀ : f x₀ < g x₀ := by
    have hsc : Real.sin (Real.pi * α) ^ 2 + Real.cos (Real.pi * α) ^ 2 = 1 :=
      Real.sin_sq_add_cos_sq _
    have hdiff_ge : (1 : ℝ) ≤ x₀ - z * Real.cos (Real.pi * α) := by
      dsimp only [x₀]
      have habs : z * Real.cos (Real.pi * α) ≤ z * |Real.cos (Real.pi * α)| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) hz.le
      linarith
    have hden_gt : (z * Real.sin (Real.pi * α)) ^ 2 <
        x₀ ^ 2 - 2 * x₀ * z * Real.cos (Real.pi * α) + z ^ 2 := by
      have hid : x₀ ^ 2 - 2 * x₀ * z * Real.cos (Real.pi * α) + z ^ 2 =
          (x₀ - z * Real.cos (Real.pi * α)) ^ 2 + (z * Real.sin (Real.pi * α)) ^ 2 +
            z ^ 2 * (1 - (Real.sin (Real.pi * α) ^ 2 + Real.cos (Real.pi * α) ^ 2)) := by ring
      rw [hsc, sub_self, mul_zero, add_zero] at hid
      nlinarith
    dsimp only [f, g, c]
    rw [mlBranchKernel_def]
    have hquot : z * Real.sin (Real.pi * α) /
        (x₀ ^ 2 - 2 * x₀ * z * Real.cos (Real.pi * α) + z ^ 2) <
        z * Real.sin (Real.pi * α) / (z * Real.sin (Real.pi * α)) ^ 2 :=
      div_lt_div_of_pos_left (mul_pos hz hsin) (sq_pos_of_pos (mul_pos hz hsin)) hden_gt
    calc (1 / (Real.pi * α)) * Real.exp (-x₀ ^ (1 / α)) *
            (z * Real.sin (Real.pi * α) /
              (x₀ ^ 2 - 2 * x₀ * z * Real.cos (Real.pi * α) + z ^ 2))
        < (1 / (Real.pi * α)) * Real.exp (-x₀ ^ (1 / α)) *
            (z * Real.sin (Real.pi * α) / (z * Real.sin (Real.pi * α)) ^ 2) :=
          mul_lt_mul_of_pos_left hquot (by positivity)
      _ = (1 / (Real.pi * α * Real.sin (Real.pi * α) * z)) * Real.exp (-x₀ ^ (1 / α)) := by
          field_simp [Real.pi_ne_zero, hα0.ne', hsin.ne', hz.ne']
  have hdiff_cont : ContinuousOn (fun x ↦ g x - f x) (Set.Ioi 0) := by
    have hg_cont : ContinuousOn g (Set.Ioi 0) :=
      continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
        (ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl (Set.mem_Ioi.mp hx).ne').neg)
    have hf_cont : ContinuousOn f (Set.Ioi 0) := by
      dsimp only [f]
      simp_rw [mlBranchKernel_def]
      refine (continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
        (ContinuousOn.rpow_const continuousOn_id
          fun x hx ↦ Or.inl (Set.mem_Ioi.mp hx).ne').neg)).mul ?_
      exact continuousOn_const.div (by fun_prop) fun x hx ↦
        (negBranchDenom_pos_of_pos hα0 hα1 (Set.mem_Ioi.mp hx) hz).ne'
    exact hg_cont.sub hf_cont
  have hdiff_pos : 0 < ∫ x in Set.Ioi (0 : ℝ), (g x - f x) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ sub_nonneg.mpr (hle x hx))
      (hg_int.sub hf_int)]
    have hopen : IsOpen {x ∈ Set.Ioi (0 : ℝ) | 0 < g x - f x} :=
      hdiff_cont.isOpen_inter_preimage isOpen_Ioi isOpen_Ioi
    have hsub : {x ∈ Set.Ioi (0 : ℝ) | 0 < g x - f x} ⊆
        Function.support (fun x ↦ g x - f x) ∩ Set.Ioi 0 :=
      fun x hx ↦ ⟨Function.mem_support.mpr hx.2.ne', hx.1⟩
    exact lt_of_lt_of_le (hopen.measure_pos volume ⟨x₀, hx₀, sub_pos.mpr hstrict_x₀⟩)
      (measure_mono hsub)
  rw [integral_sub hg_int hf_int, sub_pos] at hdiff_pos
  refine hdiff_pos.trans_eq ?_
  dsimp only [g, c]
  rw [integral_const_mul, (exp_neg_rpow_inv_integral hα0).2]
  field_simp [Real.pi_ne_zero, hα0.ne', hsin.ne', hz.ne']

/-- Strict Gamma ratio upper bound on $R_n(t)$ (`\eqref{RNTNUB}`):
$$R_n(t) < \frac{\Gamma(\alpha) \Gamma(n - \alpha)}{\Gamma(n) \pi \sin(\pi\alpha)(1 - e^{-t})}.$$ -/
theorem epMGFRest_lt_gamma {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {n : ℕ} (hn : 1 ≤ n)
    {t : ℝ} (ht : 0 < t) :
    epMGFRest α n t <
      Real.Gamma α * Real.Gamma ((n : ℝ) - α) /
        (Real.Gamma n * Real.pi * Real.sin (Real.pi * α) * (1 - Real.exp (-t))) := by
  have hsin := sin_pi_mul_pos hα0 hα1
  have het := one_sub_exp_neg_pos ht
  have hnα : 0 < (n : ℝ) - α := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  let C : ℝ := Real.Gamma α / (Real.pi * Real.sin (Real.pi * α) * (1 - Real.exp (-t)))
  let F : ℝ → ℝ := fun y ↦ y ^ ((n : ℝ) - 1) * Real.exp (-y) *
    ∫ x in Set.Ioi (0 : ℝ), mlBranchKernel α x ((1 - Real.exp (-t)) * y ^ α)
  let G : ℝ → ℝ := fun y ↦ C * (y ^ ((n : ℝ) - α - 1) * Real.exp (-y))
  have hG_int : IntegrableOn G (Set.Ioi 0) := by
    refine ((Real.GammaIntegral_convergent hnα).congr (ae_of_all _ fun y ↦ ?_)).const_mul C
    dsimp only
    ring
  have hF_int : IntegrableOn F (Set.Ioi 0) := integrableOn_epMGFRest_integrand hα0 hα1 hn ht
  have hlt_on : ∀ y ∈ Set.Ioi (0 : ℝ), F y < G y := by
    intro y hy
    have hy0 : 0 < y := Set.mem_Ioi.mp hy
    have hz0 : 0 < (1 - Real.exp (-t)) * y ^ α :=
      mul_pos het (Real.rpow_pos_of_pos hy0 α)
    have hpow_div : y ^ ((n : ℝ) - 1) / y ^ α = y ^ ((n : ℝ) - α - 1) := by
      rw [← Real.rpow_sub hy0]
      congr 1
      ring
    dsimp only [F, G]
    calc y ^ ((n : ℝ) - 1) * Real.exp (-y) *
            ∫ x in Set.Ioi (0 : ℝ), mlBranchKernel α x ((1 - Real.exp (-t)) * y ^ α)
        < y ^ ((n : ℝ) - 1) * Real.exp (-y) *
            (Real.Gamma α / (Real.pi * Real.sin (Real.pi * α) * ((1 - Real.exp (-t)) * y ^ α))) :=
          mul_lt_mul_of_pos_left (integral_mlBranchKernel_lt hα0 hα1 hz0)
            (mul_pos (Real.rpow_pos_of_pos hy0 _) (Real.exp_pos _))
      _ = C * ((y ^ ((n : ℝ) - 1) / y ^ α) * Real.exp (-y)) := by
          dsimp only [C]
          have hyα : y ^ α ≠ 0 := (Real.rpow_pos_of_pos hy0 α).ne'
          field_simp [Real.pi_ne_zero, hsin.ne', het.ne', hyα]
      _ = C * (y ^ ((n : ℝ) - α - 1) * Real.exp (-y)) := by rw [hpow_div]
  have hint_lt : (∫ y in Set.Ioi (0 : ℝ), F y) < ∫ y in Set.Ioi (0 : ℝ), G y := by
    have hdiff_pos : 0 < ∫ y in Set.Ioi (0 : ℝ), (G y - F y) := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae
        (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦ sub_nonneg.mpr (hlt_on y hy).le)
        (hG_int.sub hF_int)]
      have hsub : Set.Ioi (0 : ℝ) ⊆ Function.support (fun y ↦ G y - F y) ∩ Set.Ioi 0 :=
        fun y hy ↦ ⟨Function.mem_support.mpr (sub_pos.mpr (hlt_on y hy)).ne', hy⟩
      exact lt_of_lt_of_le (by simp) (measure_mono hsub)
    rw [integral_sub hG_int hF_int, sub_pos] at hdiff_pos
    exact hdiff_pos
  have hG_eval : (∫ y in Set.Ioi (0 : ℝ), G y) = C * Real.Gamma ((n : ℝ) - α) := by
    dsimp only [G]
    have hGamma1 := Real.integral_rpow_mul_exp_neg_mul_Ioi hnα zero_lt_one
    simp only [one_mul, div_one, Real.one_rpow] at hGamma1
    rw [integral_const_mul, hGamma1]
  rw [epMGFRest_def, ← gamma_natCast_eq_pred_factorial hn]
  have hfac_pos : 0 < 1 / Real.Gamma (n : ℝ) :=
    one_div_pos.mpr (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr hn))
  calc (1 / Real.Gamma (n : ℝ)) * ∫ y in Set.Ioi (0 : ℝ), F y
      < (1 / Real.Gamma (n : ℝ)) * ∫ y in Set.Ioi (0 : ℝ), G y :=
        mul_lt_mul_of_pos_left hint_lt hfac_pos
    _ = (1 / Real.Gamma (n : ℝ)) * (C * Real.Gamma ((n : ℝ) - α)) := by rw [hG_eval]
    _ = Real.Gamma α * Real.Gamma ((n : ℝ) - α) /
          (Real.Gamma n * Real.pi * Real.sin (Real.pi * α) * (1 - Real.exp (-t))) := by
        dsimp only [C]
        field_simp

/-- Non-strict Gamma ratio upper bound on $R_n(t)$ (`\eqref{RNTNUB}`). -/
theorem epMGFRest_le_gamma {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {n : ℕ} (hn : 1 ≤ n)
    {t : ℝ} (ht : 0 < t) :
    epMGFRest α n t ≤
      Real.Gamma α * Real.Gamma ((n : ℝ) - α) /
        (Real.Gamma n * Real.pi * Real.sin (Real.pi * α) * (1 - Real.exp (-t))) :=
  (epMGFRest_lt_gamma hα0 hα1 hn ht).le

/-- Wendel's inequality: for $x > 0$ and $s \in [0, 1]$,
$$\Gamma(x + s) \le x^s \Gamma(x).$$ -/
theorem gamma_add_le_rpow_mul_gamma {x s : ℝ} (hx : 0 < x) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    Real.Gamma (x + s) ≤ x ^ s * Real.Gamma x := by
  rcases eq_or_lt_of_le hs0 with rfl | hs_pos
  · simp
  rcases eq_or_lt_of_le hs1 with rfl | hs_lt
  · rw [Real.Gamma_add_one hx.ne', Real.rpow_one]
  have hconv := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma
    hx (by linarith : 0 < x + 1) (by linarith : 0 < 1 - s) hs_pos (by ring)
  have harg : (1 - s) * x + s * (x + 1) = x + s := by ring
  rw [harg, Real.Gamma_add_one hx.ne',
    Real.mul_rpow hx.le (Real.Gamma_pos_of_pos hx).le] at hconv
  calc Real.Gamma (x + s)
      ≤ Real.Gamma x ^ (1 - s) * (x ^ s * Real.Gamma x ^ s) := hconv
    _ = x ^ s * (Real.Gamma x ^ (1 - s) * Real.Gamma x ^ s) := by ring
    _ = x ^ s * Real.Gamma x ^ (1 - s + s) := by
        rw [← Real.rpow_add (Real.Gamma_pos_of_pos hx)]
    _ = x ^ s * Real.Gamma x := by simp

private lemma gamma_sub_div_gamma_le_rpow {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {n : ℕ}
    (hn : 2 ≤ n) :
    Real.Gamma ((n : ℝ) - α) / Real.Gamma (n : ℝ) ≤ (n : ℝ) ^ (1 - α) / ((n : ℝ) - α) := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnα : 0 < (n : ℝ) - α := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hw := gamma_add_le_rpow_mul_gamma hn_pos (by linarith : 0 ≤ 1 - α) (by linarith : 1 - α ≤ 1)
  have hrec : Real.Gamma ((n : ℝ) + (1 - α)) = ((n : ℝ) - α) * Real.Gamma ((n : ℝ) - α) := by
    rw [show (n : ℝ) + (1 - α) = ((n : ℝ) - α) + 1 by ring, Real.Gamma_add_one hnα.ne']
  rw [hrec] at hw
  rw [div_le_div_iff₀ (Real.Gamma_pos_of_pos hn_pos) hnα]
  nlinarith

/-- Strict upper bound on $R_n(t)$ via Wendel's inequality (`\eqref{RNTNUB}`):
$$R_n(t) < \frac{n^{1 - \alpha} \Gamma(\alpha)}{(n - \alpha)\pi \sin(\pi\alpha)(1 - e^{-t})}.$$ -/
theorem epMGFRest_lt {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {n : ℕ} (hn : 2 ≤ n)
    {t : ℝ} (ht : 0 < t) :
    epMGFRest α n t <
      (n : ℝ) ^ (1 - α) * Real.Gamma α /
        (((n : ℝ) - α) * Real.pi * Real.sin (Real.pi * α) * (1 - Real.exp (-t))) := by
  have hsin := sin_pi_mul_pos hα0 hα1
  have het := one_sub_exp_neg_pos ht
  have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  have hlt1 := epMGFRest_lt_gamma hα0 hα1 (by omega : 1 ≤ n) ht
  have hrat := gamma_sub_div_gamma_le_rpow hα0 hα1 hn
  refine hlt1.trans_le ?_
  have hrew1 : Real.Gamma α * Real.Gamma ((n : ℝ) - α) /
      (Real.Gamma n * Real.pi * Real.sin (Real.pi * α) * (1 - Real.exp (-t))) =
      (Real.Gamma α / (Real.pi * Real.sin (Real.pi * α) * (1 - Real.exp (-t)))) *
        (Real.Gamma ((n : ℝ) - α) / Real.Gamma (n : ℝ)) := by field_simp
  have hrew2 : (n : ℝ) ^ (1 - α) * Real.Gamma α /
      (((n : ℝ) - α) * Real.pi * Real.sin (Real.pi * α) * (1 - Real.exp (-t))) =
      (Real.Gamma α / (Real.pi * Real.sin (Real.pi * α) * (1 - Real.exp (-t)))) *
        ((n : ℝ) ^ (1 - α) / ((n : ℝ) - α)) := by field_simp
  rw [hrew1, hrew2]
  exact mul_le_mul_of_nonneg_left hrat (by positivity)

/-- Upper bound on $R_n(t)$ via Wendel's inequality (`\eqref{RNTNUB}`):
$$R_n(t) \le \frac{n^{1 - \alpha} \Gamma(\alpha)}{(n - \alpha)\pi \sin(\pi\alpha)(1 - e^{-t})}.$$ -/
theorem epMGFRest_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {n : ℕ} (hn : 2 ≤ n)
    {t : ℝ} (ht : 0 < t) :
    epMGFRest α n t ≤
      (n : ℝ) ^ (1 - α) * Real.Gamma α /
        (((n : ℝ) - α) * Real.pi * Real.sin (Real.pi * α) * (1 - Real.exp (-t))) :=
  (epMGFRest_lt hα0 hα1 hn ht).le

/-- Sharp upper bound on $m_n(t)$ at $\theta = 0$ (`\eqref{ULBMNT}`):
$$m_n(t) < \frac{1}{\alpha} \bigl(d(t)^n\bigr)^{-1}.$$ -/
theorem epMGF_theta_zero_lt_upper {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {n : ℕ} (hn : 1 ≤ n)
    {t : ℝ} (ht : 0 < t) :
    epMGF α 0 n t < (1 / α) * ((contractionFactor α t) ^ n)⁻¹ := by
  rw [epMGF_theta_zero_eq_sub_rest_npow hα0 hα1 hn ht]
  exact sub_lt_self _ (epMGFRest_pos hα0 hα1 hn ht)

/-- Sharp lower bound on $m_n(t)$ at $\theta = 0$ (`\eqref{ULBMNT}`):
$$\frac{1}{\alpha} \bigl(d(t)^n\bigr)^{-1} \left(1 - \frac{n^{1 - \alpha} \Gamma(1 + \alpha)
d(t)^n}{(n - \alpha)\pi \sin(\pi\alpha)(1 - e^{-t})}\right) < m_n(t).$$ -/
theorem epMGF_theta_zero_gt_lower {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {n : ℕ} (hn : 2 ≤ n)
    {t : ℝ} (ht : 0 < t) :
    (1 / α) * ((contractionFactor α t) ^ n)⁻¹ *
      (1 - (n : ℝ) ^ (1 - α) * Real.Gamma (1 + α) * (contractionFactor α t) ^ n /
        (((n : ℝ) - α) * Real.pi * Real.sin (Real.pi * α) * (1 - Real.exp (-t)))) <
      epMGF α 0 n t := by
  have hd_pos : 0 < contractionFactor α t := contractionFactor_pos hα0 ht
  have hdn_ne : (contractionFactor α t) ^ n ≠ 0 := (pow_pos hd_pos n).ne'
  have hG1α : Real.Gamma (1 + α) = α * Real.Gamma α := by
    rw [add_comm, Real.Gamma_add_one hα0.ne']
  have hrew : (1 / α) * ((contractionFactor α t) ^ n)⁻¹ *
      (1 - (n : ℝ) ^ (1 - α) * Real.Gamma (1 + α) * (contractionFactor α t) ^ n /
        (((n : ℝ) - α) * Real.pi * Real.sin (Real.pi * α) * (1 - Real.exp (-t)))) =
      (1 / α) * ((contractionFactor α t) ^ n)⁻¹ -
        (n : ℝ) ^ (1 - α) * Real.Gamma α /
          (((n : ℝ) - α) * Real.pi * Real.sin (Real.pi * α) * (1 - Real.exp (-t))) := by
    rw [hG1α, mul_sub, mul_one]
    congr 1
    field_simp [hα0.ne', hdn_ne]
  rw [hrew, epMGF_theta_zero_eq_sub_rest_npow hα0 hα1 (by omega : 1 ≤ n) ht]
  exact sub_lt_sub_left (epMGFRest_lt hα0 hα1 hn ht) _

/-! ### Sharp Radius of Convergence of the MGF Generating Series -/

/-- Sharp summability of the generating series $F(t, z) = \sum_{n=1}^\infty m_n(t) z^{n-1}$ on the
full open disk $\|z\| < \mathrm{epMGFRadius}(\alpha, t)$ (repaired Lemma `\label{L-GF}`). -/
theorem epMGFGeneratingFunction_summable {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (t : ℝ)
    {z : ℂ} (hz : ‖z‖ < epMGFRadius α t) :
    Summable (fun n : ℕ ↦ (epMGF α 0 (n + 1) t : ℂ) * z ^ n) := by
  rcases le_or_gt t 0 with ht | ht
  · rw [epMGFRadius_of_nonpos α ht] at hz
    refine Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg z) hz) fun n ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (epMGF_nonneg α 0 (n + 1) t), norm_pow]
    have hm := epMGF_le_exp_mul α 0 (n + 1) t
    rw [max_eq_right ht, mul_zero, Real.exp_zero] at hm
    exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg z) n) hm
  · rw [epMGFRadius_of_pos α ht] at hz
    set d : ℝ := contractionFactor α t
    have hd0 : 0 < d := contractionFactor_pos hα0 ht
    let r : ℝ := ‖z‖ / d
    have hr0 : 0 ≤ r := div_nonneg (norm_nonneg z) hd0.le
    have hr1 : r < 1 := (div_lt_one hd0).mpr hz
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one hr0 hr1).mul_left ((1 / α) * d⁻¹)) fun n ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (epMGF_nonneg α 0 (n + 1) t), norm_pow]
    have hm := (epMGF_theta_zero_lt_upper hα0 hα1 (Nat.succ_pos n) ht).le
    calc epMGF α 0 (n + 1) t * ‖z‖ ^ n
        ≤ ((1 / α) * (d ^ (n + 1))⁻¹) * ‖z‖ ^ n :=
          mul_le_mul_of_nonneg_right hm (pow_nonneg (norm_nonneg z) n)
      _ = ((1 / α) * d⁻¹) * r ^ n := by
          dsimp only [r]; rw [div_pow, pow_succ, mul_inv]; ring

/-- Sharp divergence of the generating series $F(t, z) = \sum_{n=1}^\infty m_n(t) z^{n-1}$ outside
the open disk, i.e., whenever $\mathrm{epMGFRadius}(\alpha, t) \le \|z\|$ (repaired Lemma
`\label{L-GF}`). -/
theorem epMGFGeneratingFunction_not_summable {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (t : ℝ)
    {z : ℂ} (hz : epMGFRadius α t ≤ ‖z‖) :
    ¬ Summable (fun n : ℕ ↦ (epMGF α 0 (n + 1) t : ℂ) * z ^ n) := by
  rcases le_or_gt t 0 with ht | ht
  · rw [epMGFRadius_of_nonpos α ht] at hz
    exact epMGFGeneratingFunction_not_summable_of_one_le_norm hα0 hα1 t hz
  · rw [epMGFRadius_of_pos α ht] at hz
    intro hsum
    have hzero : Tendsto (fun n : ℕ ↦ epMGF α 0 (n + 1) t * ‖z‖ ^ n) atTop (𝓝 0) := by
      refine hsum.norm.tendsto_atTop_zero.congr fun n ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (epMGF_nonneg α 0 (n + 1) t), norm_pow]
    set d : ℝ := contractionFactor α t
    have hd0 : 0 < d := contractionFactor_pos hα0 ht
    have hd1 : d < 1 := contractionFactor_lt_one hα0 ht
    have hsin := sin_pi_mul_pos hα0 hα1
    have het := one_sub_exp_neg_pos ht
    let C : ℝ := Real.Gamma (1 + α) / (Real.pi * Real.sin (Real.pi * α) * (1 - Real.exp (-t)))
    have hC_pos : 0 < C := by
      have hG : 0 < Real.Gamma (1 + α) := Real.Gamma_pos_of_pos (by linarith)
      positivity
    have hpow0 : Tendsto (fun n : ℕ ↦ 2 * C * d ^ (n + 1)) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hd0.le hd1).comp
        (tendsto_add_atTop_nat 1)).const_mul (2 * C)
    have hlb_pos : 0 < (1 / α) * (1 / 2) * d⁻¹ := by positivity
    obtain ⟨n, ⟨_hn1, herr_lt⟩, hsmall⟩ := (((eventually_ge_atTop 1).and
      ((tendsto_order.mp hpow0).2 (1 / 2) (by norm_num))).and
      ((tendsto_order.mp hzero).2 ((1 / α) * (1 / 2) * d⁻¹) hlb_pos)).exists
    have hk2 : 2 ≤ n + 1 := by omega
    have hkR2 : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hk2
    have hkR1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by linarith
    have hkα_pos : 0 < ((n + 1 : ℕ) : ℝ) - α := by linarith
    have hrpow_le : ((n + 1 : ℕ) : ℝ) ^ (1 - α) ≤ ((n + 1 : ℕ) : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hkR1 (by linarith : 1 - α ≤ 1)
    have hrat_le : ((n + 1 : ℕ) : ℝ) ^ (1 - α) / (((n + 1 : ℕ) : ℝ) - α) ≤ 2 := by
      rw [div_le_iff₀ hkα_pos]; linarith
    have herr_le : ((n + 1 : ℕ) : ℝ) ^ (1 - α) * Real.Gamma (1 + α) * d ^ (n + 1) /
        ((((n + 1 : ℕ) : ℝ) - α) * Real.pi * Real.sin (Real.pi * α) * (1 - Real.exp (-t))) ≤
        2 * C * d ^ (n + 1) := by
      have hrew : ((n + 1 : ℕ) : ℝ) ^ (1 - α) * Real.Gamma (1 + α) * d ^ (n + 1) /
          ((((n + 1 : ℕ) : ℝ) - α) * Real.pi * Real.sin (Real.pi * α) * (1 - Real.exp (-t))) =
          (((n + 1 : ℕ) : ℝ) ^ (1 - α) / (((n + 1 : ℕ) : ℝ) - α)) * C * d ^ (n + 1) := by
        dsimp only [C]
        field_simp [Real.pi_ne_zero, hsin.ne', het.ne', hkα_pos.ne']
      rw [hrew]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrat_le hC_pos.le)
        (pow_nonneg hd0.le (n + 1))
    have hmgf_gt := epMGF_theta_zero_gt_lower hα0 hα1 hk2 ht
    have hmgf_ge : ((1 / α) * (1 / 2) * d⁻¹) * (d ^ n)⁻¹ ≤ epMGF α 0 (n + 1) t := by
      calc ((1 / α) * (1 / 2) * d⁻¹) * (d ^ n)⁻¹
          = (1 / α) * (d ^ (n + 1))⁻¹ * (1 / 2) := by rw [pow_succ, mul_inv]; ring
        _ ≤ (1 / α) * (d ^ (n + 1))⁻¹ *
              (1 - ((n + 1 : ℕ) : ℝ) ^ (1 - α) * Real.Gamma (1 + α) * d ^ (n + 1) /
                ((((n + 1 : ℕ) : ℝ) - α) * Real.pi * Real.sin (Real.pi * α) *
                  (1 - Real.exp (-t)))) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ ≤ epMGF α 0 (n + 1) t := hmgf_gt.le
    have hzn_ge : d ^ n ≤ ‖z‖ ^ n := pow_le_pow_left₀ hd0.le hz n
    have hprod_ge : (1 / α) * (1 / 2) * d⁻¹ ≤ epMGF α 0 (n + 1) t * ‖z‖ ^ n := by
      calc (1 / α) * (1 / 2) * d⁻¹
          = (((1 / α) * (1 / 2) * d⁻¹) * (d ^ n)⁻¹) * d ^ n := by
              field_simp [(pow_pos hd0 n).ne']
        _ ≤ (((1 / α) * (1 / 2) * d⁻¹) * (d ^ n)⁻¹) * ‖z‖ ^ n :=
            mul_le_mul_of_nonneg_left hzn_ge (by positivity)
        _ ≤ epMGF α 0 (n + 1) t * ‖z‖ ^ n :=
            mul_le_mul_of_nonneg_right hmgf_ge (pow_nonneg (norm_nonneg z) n)
    linarith

/-- Exact disk of convergence of the generating series $F(t, z) = \sum_{n=1}^\infty m_n(t) z^{n-1}$
for $\alpha \in (0, 1)$ and $t \in \mathbb{R}$ (repaired Lemma `\label{L-GF}`, `\eqref{RF}`):
the series is summable if and only if $\|z\| < \mathrm{epMGFRadius}(\alpha, t)$. -/
theorem epMGFGeneratingFunction_summable_iff {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (t : ℝ)
    (z : ℂ) :
    Summable (fun n : ℕ ↦ (epMGF α 0 (n + 1) t : ℂ) * z ^ n) ↔ ‖z‖ < epMGFRadius α t :=
  ⟨fun h ↦ lt_of_not_ge fun hge ↦ epMGFGeneratingFunction_not_summable hα0 hα1 t hge h,
    epMGFGeneratingFunction_summable hα0 hα1 t⟩

end Papers.arxiv_2503_06783
