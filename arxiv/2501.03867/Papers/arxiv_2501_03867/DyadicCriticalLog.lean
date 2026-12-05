module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Fournier,
   "On gelation for the Smoluchowski equation", arXiv:2501.03867 (v1),
   https://arxiv.org/abs/2501.03867. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2501_03867.Gelation
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Dyadic-Ratio Logarithmic Kernel: Sharp Gelation vs. Non-Gelation Threshold

This module formalizes Proposition `log1` of Nicolas Fournier, *On gelation for the Smoluchowski
equation* (`arXiv:2501.03867v1`), establishing the sharp gelation threshold at $\alpha = 2$ for
the dyadic-ratio logarithmic coagulation kernel
$$K_\alpha(x, y) = (x \wedge y) \Bigl(\frac{x \wedge y}{x \lor y} - \frac{1}{2}\Bigr)_+
\log^\alpha(e + x \wedge y).$$

## Main declarations

* `Papers.«arxiv-2501.03867».dyadicCriticalKernel`: the dyadic-ratio logarithmic kernel
  $K_\alpha(x, y)$, with measurability/symmetry (`isMeasurableSymmKernel_dyadicCriticalKernel`),
  off-band vanishing (`dyadicCriticalKernel_eq_zero_of_le_half_left`,
  `dyadicCriticalKernel_eq_zero_of_le_half_right`), and diagonal evaluation
  (`dyadicCriticalKernel_pow_two_self`).
* `Papers.«arxiv-2501.03867».hasGelationSlabCondition_dyadicCriticalKernel`,
  `Papers.«arxiv-2501.03867».isGelling_dyadicCriticalKernel_of_two_lt`: Proposition `log1` (i) —
  for $\alpha > 2$, $H(a) = \frac{1}{6} a^2 \log^\alpha(e + a)$ for $r = 3/2$ satisfies the
  slab integrability condition $\int_{x_0}^\infty [H(a)]^{-1/2}\,da < \infty$ at every scale
  $x_0 > 0$, so every weak solution with $M_1(f_0) \in (0, \infty)$ is gelling.
* `Papers.«arxiv-2501.03867».dyadicCritical_support_dyadic`,
  `Papers.«arxiv-2501.03867».dyadicMass`,
  `Papers.«arxiv-2501.03867».dyadicCritical_dyadic_ode`,
  `Papers.«arxiv-2501.03867».dyadicCritical_dyadicMass_le`,
  `Papers.«arxiv-2501.03867».dyadicCritical_integral_mul_log_le`,
  `Papers.«arxiv-2501.03867».not_isGelling_dyadicCriticalKernel_of_le_two`,
  `Papers.«arxiv-2501.03867».not_isGelling_dyadicCriticalKernel_of_mem_Ioc`: Proposition `log1`
  (ii) — for $\alpha \in [0, 2]$ (and in particular $\alpha \in (0, 2]$), every weak solution
  starting from $f_0 = \delta_1$ stays supported on $\{2^n : n \in \mathbb{N}\}$, satisfies the
  dyadic mass ODEs with $f_t(\{2^n\}) \le \log^{\alpha/2}(e + 1) / (2^n \log^{\alpha/2}(e + 2^n))$,
  obeys $\int_{(0, \infty)} x \log(e + x)\,f_t(dx) \le A e^{Bt}$, and is non-gelling.

## Source correspondence

* `main.tex` (`arXiv:2501.03867v1`):
  * Proposition `\label{log1}` (lines 326–508): `dyadicCriticalKernel`,
    `hasGelationSlabCondition_dyadicCriticalKernel`, `isGelling_dyadicCriticalKernel_of_two_lt`,
    `dyadicCritical_support_dyadic`, `dyadicMass`, `dyadicCritical_dyadic_ode`,
    `dyadicCritical_dyadicMass_le`, `dyadicCritical_integral_mul_log_le`,
    `not_isGelling_dyadicCriticalKernel_of_le_two`,
    `not_isGelling_dyadicCriticalKernel_of_mem_Ioc`.
-/

@[expose] public section

namespace Papers.arxiv_2501_03867

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

/-! ### Section 1: Dyadic-Ratio Logarithmic Kernel -/

section KernelDefinition

/-- The dyadic-ratio logarithmic coagulation kernel
$K_\alpha(x, y) = (x \wedge y) \bigl(\frac{x \wedge y}{x \lor y} - \frac{1}{2}\bigr)_+
\log^\alpha(e + x \wedge y)$. -/
noncomputable def dyadicCriticalKernel (α x y : ℝ) : ℝ :=
  min x y * max (min x y / max x y - 1 / 2) 0 * (Real.log (Real.exp 1 + min x y)) ^ α

/-- Definitional unfolding of `dyadicCriticalKernel`. -/
lemma dyadicCriticalKernel_def (α x y : ℝ) :
    dyadicCriticalKernel α x y =
      min x y * max (min x y / max x y - 1 / 2) 0 *
        (Real.log (Real.exp 1 + min x y)) ^ α := rfl

@[simp, grind =]
lemma dyadicCriticalKernel_apply (α x y : ℝ) :
    dyadicCriticalKernel α x y =
      min x y * max (min x y / max x y - 1 / 2) 0 *
        (Real.log (Real.exp 1 + min x y)) ^ α := rfl

private lemma one_lt_exp_one_add_of_nonneg {u : ℝ} (hu : 0 ≤ u) : 1 < Real.exp 1 + u := by
  have he : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  linarith

private lemma log_exp_one_add_pos_of_nonneg {u : ℝ} (hu : 0 ≤ u) :
    0 < Real.log (Real.exp 1 + u) :=
  Real.log_pos (one_lt_exp_one_add_of_nonneg hu)

private lemma one_le_log_exp_one_add_of_nonneg {u : ℝ} (hu : 0 ≤ u) :
    1 ≤ Real.log (Real.exp 1 + u) := by
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (Real.exp 1 + u) := Real.log_le_log (Real.exp_pos 1) (le_add_of_nonneg_right hu)

/-- For every $\alpha \in \mathbb{R}$, `dyadicCriticalKernel α` is a Borel-measurable,
nonnegative, symmetric kernel on $(0, \infty)^2$. -/
theorem isMeasurableSymmKernel_dyadicCriticalKernel (α : ℝ) :
    IsMeasurableSymmKernel (dyadicCriticalKernel α) := by
  refine ⟨?_, fun x y hx hy ↦ ?_, fun x y _ _ ↦ ?_⟩
  · have hx_cont : Continuous (fun p : Ioi (0 : ℝ) × Ioi (0 : ℝ) ↦ (p.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hy_cont : Continuous (fun p : Ioi (0 : ℝ) × Ioi (0 : ℝ) ↦ (p.2 : ℝ)) :=
      continuous_subtype_val.comp continuous_snd
    have hmin_cont := hx_cont.min hy_cont
    have hmax_cont := hx_cont.max hy_cont
    have hband_cont : Continuous (fun p : Ioi (0 : ℝ) × Ioi (0 : ℝ) ↦
        max (min (p.1 : ℝ) (p.2 : ℝ) / max (p.1 : ℝ) (p.2 : ℝ) - 1 / 2) 0) :=
      ((hmin_cont.div hmax_cont fun p ↦ (lt_of_lt_of_le p.1.2 (le_max_left _ _)).ne').sub
        continuous_const).max continuous_const
    have hpow_cont : Continuous (fun p : Ioi (0 : ℝ) × Ioi (0 : ℝ) ↦
        (Real.log (Real.exp 1 + min (p.1 : ℝ) (p.2 : ℝ))) ^ α) :=
      ((continuous_const.add hmin_cont).log fun p ↦
        (zero_lt_one.trans
          (one_lt_exp_one_add_of_nonneg (le_min p.1.2.le p.2.2.le))).ne').rpow_const
        fun p ↦ Or.inl (log_exp_one_add_pos_of_nonneg (le_min p.1.2.le p.2.2.le)).ne'
    exact ((hmin_cont.mul hband_cont).mul hpow_cont).measurable
  · have hmin_nn : 0 ≤ min x y := le_min hx.le hy.le
    exact mul_nonneg (mul_nonneg hmin_nn (le_max_right _ _))
      (Real.rpow_nonneg (log_exp_one_add_pos_of_nonneg hmin_nn).le α)
  · simp only [dyadicCriticalKernel_apply, min_comm, max_comm]

/-- Left off-band vanishing: $K_\alpha(x, y) = 0$ whenever $0 < x \le y / 2$. -/
theorem dyadicCriticalKernel_eq_zero_of_le_half_left (α : ℝ) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hxy : x ≤ y / 2) :
    dyadicCriticalKernel α x y = 0 := by
  have hle : x ≤ y := by linarith
  have hdiv : x / y ≤ 1 / 2 := (div_le_div_iff₀ hy two_pos).mpr (by linarith)
  rw [dyadicCriticalKernel_apply, min_eq_left hle, max_eq_right hle,
    max_eq_right (sub_nonpos.mpr hdiv)]
  ring

/-- Right off-band vanishing: $K_\alpha(x, y) = 0$ whenever $0 < y \le x / 2$. -/
theorem dyadicCriticalKernel_eq_zero_of_le_half_right (α : ℝ) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hyx : y ≤ x / 2) :
    dyadicCriticalKernel α x y = 0 := by
  rw [(isMeasurableSymmKernel_dyadicCriticalKernel α).symm hx hy]
  exact dyadicCriticalKernel_eq_zero_of_le_half_left α hy hx hyx

/-- Distinct dyadic powers have zero interaction: $K_\alpha(2^k, 2^\ell) = 0$ for $k \ne \ell$. -/
theorem dyadicCriticalKernel_pow_two_eq_zero (α : ℝ) {k l : ℕ} (hkl : k ≠ l) :
    dyadicCriticalKernel α ((2 : ℝ) ^ k) ((2 : ℝ) ^ l) = 0 := by
  rcases lt_or_gt_of_ne hkl with hlt | hgt
  · refine dyadicCriticalKernel_eq_zero_of_le_half_left α (by positivity) (by positivity) ?_
    have hpow : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ l :=
      pow_le_pow_right₀ one_le_two (Nat.succ_le_of_lt hlt)
    rw [pow_succ] at hpow; linarith
  · refine dyadicCriticalKernel_eq_zero_of_le_half_right α (by positivity) (by positivity) ?_
    have hpow : (2 : ℝ) ^ (l + 1) ≤ (2 : ℝ) ^ k :=
      pow_le_pow_right₀ one_le_two (Nat.succ_le_of_lt hgt)
    rw [pow_succ] at hpow; linarith

/-- Diagonal evaluation $K_\alpha(x, x) = \frac{1}{2} x \log^\alpha(e + x)$ for $x > 0$. -/
theorem dyadicCriticalKernel_self (α : ℝ) {x : ℝ} (hx : 0 < x) :
    dyadicCriticalKernel α x x = (1 / 2) * x * (Real.log (Real.exp 1 + x)) ^ α := by
  rw [dyadicCriticalKernel_apply, min_self, max_self, div_self hx.ne',
    max_eq_left (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2)]
  ring

/-- Dyadic diagonal evaluation
$K_\alpha(2^n, 2^n) = \frac{1}{2} 2^n \log^\alpha(e + 2^n)$. -/
theorem dyadicCriticalKernel_pow_two_self (α : ℝ) (n : ℕ) :
    dyadicCriticalKernel α ((2 : ℝ) ^ n) ((2 : ℝ) ^ n) =
      (1 / 2) * (2 : ℝ) ^ n * (Real.log (Real.exp 1 + (2 : ℝ) ^ n)) ^ α :=
  dyadicCriticalKernel_self α (by positivity)

end KernelDefinition

/-! ### Section 2: Proposition `log1` (i) — Finite-Time Gelation for $\alpha > 2$ -/

section GelationSupercritical

/-- Explicit slab lower bound identity for `dyadicCriticalKernel α` with $r = 3 / 2$: for all
$\alpha \ge 0$ and $a > 0$, $H(a) = \frac{1}{6} a^2 \log^\alpha(e + a)$. -/
theorem slabLowerBound_dyadicCriticalKernel_eq {α a : ℝ} (hα : 0 ≤ α) (ha : 0 < a) :
    slabLowerBound (dyadicCriticalKernel α) (3 / 2) a =
      (1 / 6) * a ^ 2 * (Real.log (Real.exp 1 + a)) ^ α := by
  have har : a ≤ (3 / 2 : ℝ) * a := by linarith
  let S : Set ℝ := {z : ℝ | ∃ x ∈ Icc a ((3 / 2 : ℝ) * a),
    ∃ y ∈ Icc a ((3 / 2 : ℝ) * a), z = dyadicCriticalKernel α x y}
  have hne : S.Nonempty := ⟨_, a, left_mem_Icc.mpr har, a, left_mem_Icc.mpr har, rfl⟩
  rw [slabLowerBound_def]
  suffices hinf : sInf S = (1 / 6) * a * (Real.log (Real.exp 1 + a)) ^ α by rw [hinf]; ring
  refine le_antisymm ?_ ?_
  · have hmem : dyadicCriticalKernel α a ((3 / 2 : ℝ) * a) ∈ S :=
      ⟨a, left_mem_Icc.mpr har, (3 / 2 : ℝ) * a, right_mem_Icc.mpr har, rfl⟩
    have hbdd : BddBelow S := ⟨0, by
      rintro z ⟨x, hx, y, hy, rfl⟩
      exact (isMeasurableSymmKernel_dyadicCriticalKernel α).nonneg
        (ha.trans_le hx.1) (ha.trans_le hy.1)⟩
    have hval : dyadicCriticalKernel α a ((3 / 2 : ℝ) * a) =
        (1 / 6) * a * (Real.log (Real.exp 1 + a)) ^ α := by
      rw [dyadicCriticalKernel_apply, min_eq_left har, max_eq_right har,
        show a / ((3 / 2 : ℝ) * a) = 2 / 3 by field_simp [ha.ne'],
        max_eq_left (by norm_num : (0 : ℝ) ≤ 2 / 3 - 1 / 2)]
      ring
    exact hval ▸ csInf_le hbdd hmem
  · refine le_csInf hne ?_
    rintro z ⟨x, hx, y, hy, rfl⟩
    have hmin_ge : a ≤ min x y := le_min hx.1 hy.1
    have hmax_le : max x y ≤ (3 / 2 : ℝ) * a := max_le hx.2 hy.2
    have hmax_pos : 0 < max x y := ha.trans_le (hx.1.trans (le_max_left x y))
    have hdiv_ge : 2 / 3 ≤ min x y / max x y := by rw [le_div_iff₀ hmax_pos]; nlinarith
    have hband_ge : 1 / 6 ≤ max (min x y / max x y - 1 / 2) 0 :=
      le_max_of_le_left (by linarith)
    have hlog_a_pos : 0 < Real.log (Real.exp 1 + a) := log_exp_one_add_pos_of_nonneg ha.le
    have hpow_ge : (Real.log (Real.exp 1 + a)) ^ α ≤ (Real.log (Real.exp 1 + min x y)) ^ α :=
      Real.rpow_le_rpow hlog_a_pos.le
        (Real.log_le_log (zero_lt_one.trans (one_lt_exp_one_add_of_nonneg ha.le)) (by linarith))
        hα
    rw [dyadicCriticalKernel_apply]
    calc (1 / 6) * a * (Real.log (Real.exp 1 + a)) ^ α
        = a * (1 / 6) * (Real.log (Real.exp 1 + a)) ^ α := by ring
      _ ≤ min x y * max (min x y / max x y - 1 / 2) 0 *
            (Real.log (Real.exp 1 + min x y)) ^ α :=
          mul_le_mul (mul_le_mul hmin_ge hband_ge (by positivity) (ha.le.trans hmin_ge))
            hpow_ge (Real.rpow_nonneg hlog_a_pos.le α)
            (mul_nonneg (ha.le.trans hmin_ge) (le_max_right _ _))

/-- Slab lower bound inequality
$H(a) \ge \frac{1}{6} a^2 \log^\alpha(e + a)$ for $\alpha > 2$, $r = 3 / 2$, and $a > 0$. -/
theorem slabLowerBound_dyadicCriticalKernel_ge {α a : ℝ} (hα : 2 < α) (ha : 0 < a) :
    (1 / 6) * a ^ 2 * (Real.log (Real.exp 1 + a)) ^ α ≤
      slabLowerBound (dyadicCriticalKernel α) (3 / 2) a :=
  (slabLowerBound_dyadicCriticalKernel_eq (by linarith) ha).ge

private lemma rpow_neg_half_slab_formula {α a : ℝ} (ha : 0 < a) :
    ((1 / 6) * a ^ 2 * (Real.log (Real.exp 1 + a)) ^ α) ^ (-(1 / 2 : ℝ)) =
      Real.sqrt 6 * (a ^ (-1 : ℝ) / (Real.log (Real.exp 1 + a)) ^ (α / 2)) := by
  have hlog : 0 < Real.log (Real.exp 1 + a) := log_exp_one_add_pos_of_nonneg ha.le
  rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hlog.le α),
    Real.mul_rpow (by positivity) (sq_nonneg a)]
  have h6 : ((1 / 6 : ℝ)) ^ (-(1 / 2 : ℝ)) = Real.sqrt 6 := by
    rw [one_div, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv,
      Real.sqrt_eq_rpow]
  have ha2 : (a ^ 2) ^ (-(1 / 2 : ℝ)) = a ^ (-1 : ℝ) := by
    rw [← Real.rpow_natCast a 2, ← Real.rpow_mul ha.le]; norm_num
  have hL : ((Real.log (Real.exp 1 + a)) ^ α) ^ (-(1 / 2 : ℝ)) =
      ((Real.log (Real.exp 1 + a)) ^ (α / 2))⁻¹ := by
    rw [← Real.rpow_mul hlog.le, show α * -(1 / 2 : ℝ) = -(α / 2) by ring, Real.rpow_neg hlog.le]
  rw [h6, ha2, hL, div_eq_mul_inv, mul_assoc]; ring

private lemma integrableOn_inv_div_log_rpow_Ioi {c p : ℝ} (hc : 1 < c) (hp : 1 < p) :
    IntegrableOn (fun t : ℝ ↦ t⁻¹ / (Real.log t) ^ p) (Ioi c) volume := by
  have hp0 : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
  refine integrableOn_Ioi_deriv_of_nonneg'
    (g := fun t : ℝ ↦ -((p - 1)⁻¹ * (Real.log t) ^ (1 - p))) (l := 0) ?_ ?_ ?_
  · intro t ht
    have ht_pos : 0 < t := (zero_lt_one.trans hc).trans_le ht
    have hlog_pos : 0 < Real.log t := Real.log_pos (hc.trans_le ht)
    have hd1 : HasDerivAt (fun u : ℝ ↦ (Real.log u) ^ (1 - p))
        ((1 - p) * (Real.log t) ^ (1 - p - 1) * t⁻¹) t :=
      (Real.hasDerivAt_rpow_const (Or.inl hlog_pos.ne')).comp t (Real.hasDerivAt_log ht_pos.ne')
    convert (hd1.const_mul ((p - 1)⁻¹)).neg using 1
    rw [show 1 - p - 1 = -p by ring, Real.rpow_neg hlog_pos.le, show 1 - p = -(p - 1) by ring]
    field_simp [hp0]
  · intro t ht
    have ht_pos : 0 < t := (zero_lt_one.trans hc).trans_le ht.le
    have hlog_pos : 0 < Real.log t := Real.log_pos (hc.trans_le ht.le)
    positivity
  · have ht1 : Tendsto (fun t : ℝ ↦ (Real.log t) ^ (1 - p)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun t : ℝ ↦ (Real.log t) ^ (-(p - 1))) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by linarith : 0 < p - 1)).comp Real.tendsto_log_atTop
      convert h0 using 2 with t
      ring_nf
    convert (ht1.const_mul ((p - 1)⁻¹)).neg using 1
    ring_nf

/-- For every $\alpha > 2$ and every scale $x_0 > 0$, `dyadicCriticalKernel α` satisfies
Fournier's slab integrability condition
`HasGelationSlabCondition (dyadicCriticalKernel α) x₀ (3 / 2)`. -/
theorem hasGelationSlabCondition_dyadicCriticalKernel {α x₀ : ℝ}
    (hα : 2 < α) (hx₀ : 0 < x₀) :
    HasGelationSlabCondition (dyadicCriticalKernel α) x₀ (3 / 2) := by
  let H₀ : ℝ → ℝ := fun a ↦ (1 / 6) * a ^ 2 * (Real.log (Real.exp 1 + a)) ^ α
  have hH₀_cont : ContinuousOn H₀ (Ioi 0) :=
    ((continuousOn_const.mul (continuousOn_id.pow 2)).mul
      (((continuousOn_const.add continuousOn_id).log fun a ha ↦
        (zero_lt_one.trans (one_lt_exp_one_add_of_nonneg (mem_Ioi.mp ha).le)).ne').rpow_const
        fun a ha ↦ Or.inl (log_exp_one_add_pos_of_nonneg (mem_Ioi.mp ha).le).ne'))
  have hH_eq : ∀ a ∈ Ioi x₀, slabLowerBound (dyadicCriticalKernel α) (3 / 2) a = H₀ a :=
    fun a ha ↦ slabLowerBound_dyadicCriticalKernel_eq (by linarith) (hx₀.trans ha)
  have hH_meas : AEMeasurable (slabLowerBound (dyadicCriticalKernel α) (3 / 2))
      (volume.restrict (Ioi x₀)) := by
    refine ((hH₀_cont.mono (Ioi_subset_Ioi hx₀.le)).aemeasurable measurableSet_Ioi).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha; exact (hH_eq a ha).symm
  refine ⟨hx₀, by norm_num, hH_meas, ?_⟩
  let g : ℝ → ℝ := fun a ↦ (H₀ a) ^ (-(1 / 2 : ℝ))
  have hg_cont : ContinuousOn g (Ioi 0) := hH₀_cont.rpow_const fun a ha ↦ Or.inl (by
    have ha0 : 0 < a := mem_Ioi.mp ha
    have hlog := log_exp_one_add_pos_of_nonneg ha0.le; positivity)
  let c : ℝ := max x₀ 2
  have hc1 : 1 < c := lt_of_lt_of_le one_lt_two (le_max_right x₀ 2)
  have hint_Ioc : IntegrableOn g (Ioc x₀ c) volume :=
    (hg_cont.mono fun a ha ↦ hx₀.trans_le (mem_Icc.mp ha).1).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hint_Ioi : IntegrableOn g (Ioi c) volume := by
    have hdom : IntegrableOn (fun a : ℝ ↦ Real.sqrt 6 * (a ^ (-1 : ℝ) / (Real.log a) ^ (α / 2)))
        (Ioi c) volume :=
      IntegrableOn.congr_fun
        ((integrableOn_inv_div_log_rpow_Ioi hc1 (by linarith : 1 < α / 2)).const_mul (Real.sqrt 6))
        (fun a _ ↦ by rw [Real.rpow_neg_one]) measurableSet_Ioi
    refine hdom.mono'
      ((hg_cont.mono (Ioi_subset_Ioi (zero_lt_one.trans hc1).le)).aestronglyMeasurable
        measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
    have ha_pos : 0 < a := (zero_lt_one.trans hc1).trans ha
    have hlog_a : 0 < Real.log a := Real.log_pos (hc1.trans ha)
    have hpow_le : (Real.log a) ^ (α / 2) ≤ (Real.log (Real.exp 1 + a)) ^ (α / 2) :=
      Real.rpow_le_rpow hlog_a.le
        (Real.log_le_log ha_pos (by linarith [Real.exp_pos 1])) (by linarith)
    have hg_nn : 0 ≤ g a := Real.rpow_nonneg (by
      have hlog := log_exp_one_add_pos_of_nonneg ha_pos.le; positivity) _
    rw [Real.norm_of_nonneg hg_nn, show g a = (H₀ a) ^ (-(1 / 2 : ℝ)) from rfl,
      rpow_neg_half_slab_formula ha_pos]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (Real.rpow_nonneg ha_pos.le _)
      (Real.rpow_pos_of_pos hlog_a _) hpow_le) (Real.sqrt_nonneg 6)
  have hint : IntegrableOn g (Ioi x₀) volume :=
    (hint_Ioc.union hint_Ioi).mono_set fun a ha ↦
      (le_or_gt a c).elim (fun h ↦ Or.inl ⟨ha, h⟩) Or.inr
  rw [invSqrtSlabIntegral_def]
  have hcongr : ∫⁻ a in Ioi x₀,
      (ENNReal.ofReal (slabLowerBound (dyadicCriticalKernel α) (3 / 2) a)) ^ (-(1 / 2 : ℝ)) =
      ∫⁻ a in Ioi x₀, ‖g a‖ₑ := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun a ha ↦ ?_
    have ha_pos : 0 < a := hx₀.trans ha
    have hH_pos : 0 < H₀ a := by have hlog := log_exp_one_add_pos_of_nonneg ha_pos.le; positivity
    rw [hH_eq a ha, ENNReal.ofReal_rpow_of_pos hH_pos,
      Real.eNorm_eq_ofReal (Real.rpow_nonneg hH_pos.le _)]
  rw [hcongr]; exact hint.2

/-- Proposition `log1` (i): if $\alpha > 2$, any weak solution $(f_t)_{t \ge 0}$ with kernel
`dyadicCriticalKernel α` and $M_1(f_0) \in (0, \infty)$ is gelling (`IsGelling f`). -/
theorem isGelling_dyadicCriticalKernel_of_two_lt {α : ℝ} {f : ℝ → Measure ℝ}
    (hα : 2 < α) (hf : IsWeakSolution (dyadicCriticalKernel α) f)
    (hm_pos : 0 < moment 1 (f 0)) (hm : moment 1 (f 0) < ⊤) :
    IsGelling f :=
  hf.isGelling_of_minorant_slabCondition
    (isMeasurableSymmKernel_dyadicCriticalKernel α)
    (isMeasurableSymmKernel_dyadicCriticalKernel α)
    (fun _ _ _ _ ↦ le_rfl)
    (fun _ hx₀ ↦ ⟨3 / 2, by norm_num, hasGelationSlabCondition_dyadicCriticalKernel hα hx₀⟩)
    hm_pos hm

end GelationSupercritical

/-! ### Section 3: Proposition `log1` (ii) — Step 1: Dyadic Support Preservation -/

section DyadicSupport

private lemma moment_one_dirac_one : moment 1 (Measure.dirac (1 : ℝ)) = 1 := by
  rw [moment_one_eq, setLIntegral_dirac,
    ite_eq_left_iff.mpr fun h ↦ absurd (mem_Ioi.mpr zero_lt_one) h]; simp

private lemma setLIntegral_indicator_one_eq_measure (μ : Measure ℝ) {s : Set ℝ}
    (hs : MeasurableSet s) (hsub : s ⊆ Ioi 0) :
    ∫⁻ x in Ioi 0, ENNReal.ofReal (s.indicator (1 : ℝ → ℝ) x) ∂μ = μ s := by
  have heq : (fun x ↦ ENNReal.ofReal (s.indicator (1 : ℝ → ℝ) x)) = s.indicator 1 := by
    ext x; by_cases hx : x ∈ s <;> simp [hx]
  rw [heq, lintegral_indicator hs]
  simp only [Pi.one_apply]
  rw [setLIntegral_const, one_mul, Measure.restrict_apply' measurableSet_Ioi,
    inter_eq_left.mpr hsub]

private lemma setIntegral_indicator_one_eq_toReal (μ : Measure ℝ) {s : Set ℝ}
    (hs : MeasurableSet s) (hsub : s ⊆ Ioi 0) :
    ∫ x in Ioi 0, s.indicator (1 : ℝ → ℝ) x ∂μ = (μ s).toReal := by
  have hψ := isBoundedNonnegTestFun_indicator_one hs
  rw [integral_eq_lintegral_of_nonneg_ae
      ((ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ hψ.nonneg hx)
      (hψ.measurable_indicator.stronglyMeasurable.aestronglyMeasurable.congr
        (indicator_ae_eq_restrict measurableSet_Ioi.nullMeasurableSet)),
    setLIntegral_indicator_one_eq_measure μ hs hsub]

private lemma dyadic_pow_injective : Function.Injective (fun n : ℕ ↦ (2 : ℝ) ^ n) :=
  pow_right_injective₀ two_pos (by norm_num)

private lemma dyadic_pow_mem_Ioi (n : ℕ) : (2 : ℝ) ^ n ∈ Ioi (0 : ℝ) := mem_Ioi.mpr (by positivity)

private noncomputable def dyadicGap : ℕ → Set ℝ
  | 0 => Ioo 0 1
  | n + 1 => dyadicGap n ∪ Ioo ((2 : ℝ) ^ n) ((2 : ℝ) ^ (n + 1))

private noncomputable def dyadicPartialSupport (n : ℕ) : Set ℝ :=
  (⋃ k ∈ Finset.range (n + 1), {(2 : ℝ) ^ k}) ∪ Ici ((2 : ℝ) ^ n)

private lemma Ioi_diff_dyadicPartialSupport_subset (n : ℕ) :
    Ioi (0 : ℝ) \ dyadicPartialSupport n ⊆ dyadicGap n := by
  induction n with
  | zero =>
    intro x ⟨hx0, hnot⟩
    simp only [dyadicPartialSupport, mem_union, mem_iUnion, Finset.mem_range, mem_singleton_iff,
      mem_Ici, not_or, not_exists, not_le] at hnot
    exact ⟨hx0, hnot.2⟩
  | succ n ih =>
    intro x ⟨hx0, hnot⟩
    simp only [dyadicPartialSupport, mem_union, mem_iUnion, Finset.mem_range, mem_singleton_iff,
      mem_Ici, not_or, not_exists, not_le] at hnot
    rcases le_or_gt ((2 : ℝ) ^ n) x with hge | hlt
    · exact Or.inr ⟨lt_of_le_of_ne hge (Ne.symm (hnot.1 n (by omega))), hnot.2⟩
    · refine Or.inl (ih ⟨hx0, ?_⟩)
      simp only [dyadicPartialSupport, mem_union, mem_iUnion, Finset.mem_range, mem_singleton_iff,
        mem_Ici, not_or, not_exists, not_le]
      exact ⟨fun k hk ↦ hnot.1 k (by omega), hlt⟩

private lemma testDiff_indicator_Ioo_zero_one_nonpos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    testDiff ((Ioo (0 : ℝ) 1).indicator 1) x y ≤ 0 := by
  rw [testDiff_apply]
  by_cases hsum : x + y ∈ Ioo (0 : ℝ) 1
  · simp [hsum, show x ∈ Ioo (0 : ℝ) 1 from ⟨hx, by linarith [hsum.2]⟩,
      show y ∈ Ioo (0 : ℝ) 1 from ⟨hy, by linarith [hsum.2]⟩]
  · have hnn1 : 0 ≤ (Ioo (0 : ℝ) 1).indicator (1 : ℝ → ℝ) x :=
      indicator_nonneg (fun _ _ ↦ zero_le_one) x
    have hnn2 : 0 ≤ (Ioo (0 : ℝ) 1).indicator (1 : ℝ → ℝ) y :=
      indicator_nonneg (fun _ _ ↦ zero_le_one) y
    simp only [indicator_of_notMem hsum]; linarith

private lemma indicator_Ioo_pow_two_mul_kernel_eq_zero {α : ℝ} {n : ℕ} {x y : ℝ}
    (hx : x ∈ dyadicPartialSupport n) (hy : y ∈ dyadicPartialSupport n) :
    (Ioo ((2 : ℝ) ^ n) ((2 : ℝ) ^ (n + 1))).indicator (1 : ℝ → ℝ) (x + y) *
      dyadicCriticalKernel α x y = 0 := by
  let In := Ioo ((2 : ℝ) ^ n) ((2 : ℝ) ^ (n + 1))
  change In.indicator (1 : ℝ → ℝ) (x + y) * dyadicCriticalKernel α x y = 0
  simp only [dyadicPartialSupport, mem_union, mem_iUnion, Finset.mem_range,
    mem_singleton_iff] at hx hy
  rcases hx with ⟨k, _, rfl⟩ | hx_ge
  · rcases hy with ⟨l, _, rfl⟩ | hy_ge
    · by_cases hkl : k = l
      · subst hkl
        have hnot : (2 : ℝ) ^ k + (2 : ℝ) ^ k ∉ In := by
          simp only [In, mem_Ioo, not_and_or, not_lt,
            show (2 : ℝ) ^ k + (2 : ℝ) ^ k = (2 : ℝ) ^ (k + 1) by ring]
          rcases Nat.lt_or_ge k n with hkn | hkn
          · exact Or.inl (pow_le_pow_right₀ one_le_two hkn)
          · have hkn' : k = n := by omega
            subst hkn'
            exact Or.inr le_rfl
        rw [indicator_of_notMem hnot, zero_mul]
      · rw [dyadicCriticalKernel_pow_two_eq_zero α hkl, mul_zero]
    · by_cases hsum : (2 : ℝ) ^ k + y ∈ In
      · have hlt : (2 : ℝ) ^ k + y < (2 : ℝ) ^ (n + 1) := hsum.2
        have hy_ge' : (2 : ℝ) ^ n ≤ y := hy_ge
        rw [pow_succ] at hlt
        have hkn : k < n := by
          by_contra! hge
          have hpow : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ one_le_two hge; linarith
        have hhalf : (2 : ℝ) ^ k ≤ y / 2 := by
          have hpow : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ one_le_two hkn
          rw [pow_succ] at hpow; linarith
        rw [dyadicCriticalKernel_eq_zero_of_le_half_left α (by positivity)
          ((by positivity : (0 : ℝ) < (2 : ℝ) ^ n).trans_le hy_ge') hhalf, mul_zero]
      · rw [indicator_of_notMem hsum, zero_mul]
  · rcases hy with ⟨l, _, rfl⟩ | hy_ge
    · by_cases hsum : x + (2 : ℝ) ^ l ∈ In
      · have hlt : x + (2 : ℝ) ^ l < (2 : ℝ) ^ (n + 1) := hsum.2
        have hx_ge' : (2 : ℝ) ^ n ≤ x := hx_ge
        rw [pow_succ] at hlt
        have hln : l < n := by
          by_contra! hge
          have hpow : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ l := pow_le_pow_right₀ one_le_two hge; linarith
        have hhalf : (2 : ℝ) ^ l ≤ x / 2 := by
          have hpow : (2 : ℝ) ^ (l + 1) ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ one_le_two hln
          rw [pow_succ] at hpow; linarith
        rw [dyadicCriticalKernel_eq_zero_of_le_half_right α
          ((by positivity : (0 : ℝ) < (2 : ℝ) ^ n).trans_le hx_ge') (by positivity) hhalf, mul_zero]
      · rw [indicator_of_notMem hsum, zero_mul]
    · have hx_ge' : (2 : ℝ) ^ n ≤ x := hx_ge
      have hy_ge' : (2 : ℝ) ^ n ≤ y := hy_ge
      have hnot : x + y ∉ In := by
        simp only [In, mem_Ioo, not_and_or, not_lt, pow_succ]; exact Or.inr (by linarith)
      rw [indicator_of_notMem hnot, zero_mul]

private lemma measure_eq_zero_of_setIntegral_indicator_nonpos
    {α : ℝ} {f : ℝ → Measure ℝ} (hf : IsWeakSolution (dyadicCriticalKernel α) f)
    {s : Set ℝ} (hs : MeasurableSet s) (hsub : s ⊆ Ioi 0)
    (hs0 : f 0 s = 0) {t : ℝ} (ht : 0 ≤ t)
    (h_int : ∫ r in Ioc 0 t, ∫ x in Ioi 0, ∫ y in Ioi 0,
      testDiff (s.indicator 1) x y * dyadicCriticalKernel α x y ∂(f r) ∂(f r) ≤ 0) :
    f t s = 0 := by
  let ψ : ℝ → ℝ := s.indicator 1
  have hψ := isBoundedNonnegTestFun_indicator_one hs
  have hψ0 : ∫⁻ x in Ioi 0, ENNReal.ofReal (ψ x) ∂(f 0) < ⊤ := by
    rw [setLIntegral_indicator_one_eq_measure (f 0) hs hsub, hs0]; exact ENNReal.zero_lt_top
  have h0_eq : ∫ x in Ioi 0, ψ x ∂(f 0) = 0 := by
    rw [setIntegral_indicator_one_eq_toReal (f 0) hs hsub, hs0, ENNReal.toReal_zero]
  have hwe := hf.integral_eq hψ hψ0 ht
  rw [h0_eq, zero_add] at hwe
  have ht_le : ∫ x in Ioi 0, ψ x ∂(f t) ≤ 0 := by
    rw [hwe]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) h_int
  rw [setIntegral_indicator_one_eq_toReal (f t) hs hsub] at ht_le
  have hfin : f t s < ⊤ := by
    have hlt := hf.lintegral_lt_top hψ hψ0 ht
    rwa [setLIntegral_indicator_one_eq_measure (f t) hs hsub] at hlt
  have h0 : (f t s).toReal = 0 := le_antisymm ht_le ENNReal.toReal_nonneg
  exact ((ENNReal.toReal_eq_zero_iff (x := f t s)).mp h0).resolve_right hfin.ne

private lemma measure_dyadicGap_eq_zero {α : ℝ} {f : ℝ → Measure ℝ}
    (hf : IsWeakSolution (dyadicCriticalKernel α) f) (hf0 : f 0 = Measure.dirac 1) :
    ∀ (n : ℕ) {t : ℝ}, 0 ≤ t → f t (dyadicGap n) = 0 := by
  have hK := isMeasurableSymmKernel_dyadicCriticalKernel α
  intro n; induction n with
  | zero =>
    intro t ht
    refine measure_eq_zero_of_setIntegral_indicator_nonpos hf measurableSet_Ioo
      Ioo_subset_Ioi_self (by rw [hf0, Measure.dirac_apply' _ measurableSet_Ioo]; simp) ht ?_
    refine setIntegral_nonpos measurableSet_Ioc fun s _ ↦
      setIntegral_nonpos measurableSet_Ioi fun x hx ↦
        setIntegral_nonpos measurableSet_Ioi fun y hy ↦
          mul_nonpos_of_nonpos_of_nonneg (testDiff_indicator_Ioo_zero_one_nonpos hx hy)
            (hK.nonneg hx hy)
  | succ n ih =>
    intro t ht; rw [dyadicGap]
    refine le_antisymm ((measure_union_le _ _).trans (le_of_eq ?_)) bot_le
    rw [ih ht, zero_add]
    let In := Ioo ((2 : ℝ) ^ n) ((2 : ℝ) ^ (n + 1))
    have h1_notMem : (1 : ℝ) ∉ Ioo ((2 : ℝ) ^ n) ((2 : ℝ) ^ (n + 1)) := by
      simp only [mem_Ioo, not_and_or, not_lt]; exact Or.inl (one_le_pow₀ one_le_two)
    refine measure_eq_zero_of_setIntegral_indicator_nonpos hf measurableSet_Ioo
      (fun x hx ↦ lt_trans (by positivity : (0 : ℝ) < (2 : ℝ) ^ n) hx.1)
      (by rw [hf0, Measure.dirac_apply' _ measurableSet_Ioo]; exact indicator_of_notMem h1_notMem _)
      ht ?_
    refine setIntegral_nonpos measurableSet_Ioc fun s hs ↦ ?_
    have hsupp_s : ∀ᵐ z ∂(f s).restrict (Ioi 0), z ∈ dyadicPartialSupport n := by
      rw [ae_iff, Measure.restrict_apply' measurableSet_Ioi]
      exact measure_mono_null (fun z hz ↦ Ioi_diff_dyadicPartialSupport_subset n ⟨hz.2, hz.1⟩)
        (ih hs.1.le)
    have hae_x : (fun x ↦ ∫ y in Ioi 0, testDiff (In.indicator 1) x y *
        dyadicCriticalKernel α x y ∂(f s)) =ᵐ[(f s).restrict (Ioi 0)] fun x ↦
        min (∫ y in Ioi 0, testDiff (In.indicator 1) x y *
          dyadicCriticalKernel α x y ∂(f s)) 0 := by
      filter_upwards [hsupp_s, ae_restrict_mem measurableSet_Ioi] with x hx_supp hx_pos
      symm; refine min_eq_left ?_
      have hae_y : (fun y ↦ testDiff (In.indicator 1) x y * dyadicCriticalKernel α x y)
          =ᵐ[(f s).restrict (Ioi 0)] fun y ↦
          min (testDiff (In.indicator 1) x y * dyadicCriticalKernel α x y) 0 := by
        filter_upwards [hsupp_s, ae_restrict_mem measurableSet_Ioi] with y hy_supp hy_pos
        symm; refine min_eq_left ?_
        have hdiff_le :
            testDiff (In.indicator (1 : ℝ → ℝ)) x y ≤ In.indicator (1 : ℝ → ℝ) (x + y) := by
          rw [testDiff_apply]
          have h1 : 0 ≤ In.indicator (1 : ℝ → ℝ) x := indicator_nonneg (fun _ _ ↦ zero_le_one) x
          have h2 : 0 ≤ In.indicator (1 : ℝ → ℝ) y := indicator_nonneg (fun _ _ ↦ zero_le_one) y
          linarith
        exact (mul_le_mul_of_nonneg_right hdiff_le (hK.nonneg hx_pos hy_pos)).trans_eq
          (indicator_Ioo_pow_two_mul_kernel_eq_zero hx_supp hy_supp)
      rw [integral_congr_ae hae_y]; exact integral_nonpos fun _ ↦ min_le_right _ _
    rw [integral_congr_ae hae_x]; exact integral_nonpos fun _ ↦ min_le_right _ _

/-- Proposition `log1` (ii), Step 1: for any weak solution $(f_t)_{t \ge 0}$ with kernel
`dyadicCriticalKernel α` starting from $f_0 = \delta_1$, every $f_t$ ($t \ge 0$) is supported on
$\{2^n : n \in \mathbb{N}\}$, i.e., $f_t((0, \infty) \setminus \{2^n : n \in \mathbb{N}\}) = 0$.
-/
theorem dyadicCritical_support_dyadic {α : ℝ} {f : ℝ → Measure ℝ}
    (hf : IsWeakSolution (dyadicCriticalKernel α) f) (hf0 : f 0 = Measure.dirac 1)
    {t : ℝ} (ht : 0 ≤ t) :
    f t (Ioi 0 \ Set.range (fun n : ℕ ↦ (2 : ℝ) ^ n)) = 0 := by
  have hsub : Ioi (0 : ℝ) \ Set.range (fun n : ℕ ↦ (2 : ℝ) ^ n) ⊆ ⋃ n : ℕ, dyadicGap n := by
    intro x ⟨hx0, hnot⟩
    let N := Nat.ceil x
    have hxN : x < (2 : ℝ) ^ N := by
      have hceil : x ≤ (N : ℝ) := Nat.le_ceil x
      have hpow : (N : ℝ) < (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self (n := N)
      linarith
    have hnot_part : x ∉ dyadicPartialSupport N := by
      simp only [dyadicPartialSupport, mem_union, mem_iUnion, Finset.mem_range,
        mem_singleton_iff, mem_Ici, not_or, not_exists, not_le]
      exact ⟨fun k _ hxk ↦ hnot ⟨k, hxk.symm⟩, hxN⟩
    exact mem_iUnion.mpr ⟨N, Ioi_diff_dyadicPartialSupport_subset N ⟨hx0, hnot_part⟩⟩
  exact measure_mono_null hsub (measure_iUnion_null fun n ↦ measure_dyadicGap_eq_zero hf hf0 n ht)

private lemma ae_mem_range_dyadic_of_weakSolution {α : ℝ} {f : ℝ → Measure ℝ}
    (hf : IsWeakSolution (dyadicCriticalKernel α) f) (hf0 : f 0 = Measure.dirac 1)
    {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ x ∂(f t).restrict (Ioi 0), x ∈ Set.range (fun n : ℕ ↦ (2 : ℝ) ^ n) := by
  rw [ae_iff, Measure.restrict_apply' measurableSet_Ioi,
    show {a : ℝ | a ∉ Set.range (fun n : ℕ ↦ (2 : ℝ) ^ n)} ∩ Ioi 0 =
      Ioi 0 \ Set.range (fun n : ℕ ↦ (2 : ℝ) ^ n) by ext x; simp [and_comm]]
  exact dyadicCritical_support_dyadic hf hf0 ht

end DyadicSupport

/-! ### Section 4: Proposition `log1` (ii) — Step 2: Dyadic Mass ODEs -/

section DyadicODE

/-- The dyadic cluster mass $m_n(t) = f_t(\{2^n\}) \in [0, \infty)$ at level $n \in \mathbb{N}$
and time $t \ge 0$. -/
noncomputable def dyadicMass (f : ℝ → Measure ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  (f t {(2 : ℝ) ^ n}).toReal

/-- Definitional unfolding of `dyadicMass`. -/
lemma dyadicMass_def (f : ℝ → Measure ℝ) (n : ℕ) (t : ℝ) :
    dyadicMass f n t = (f t {(2 : ℝ) ^ n}).toReal := rfl

@[simp, grind =]
lemma dyadicMass_apply (f : ℝ → Measure ℝ) (n : ℕ) (t : ℝ) :
    dyadicMass f n t = (f t {(2 : ℝ) ^ n}).toReal := rfl

lemma dyadicMass_nonneg (f : ℝ → Measure ℝ) (n : ℕ) (t : ℝ) :
    0 ≤ dyadicMass f n t := ENNReal.toReal_nonneg

private lemma dyadicMass_zero_of_dirac_one {f : ℝ → Measure ℝ}
    (hf0 : f 0 = Measure.dirac 1) (n : ℕ) :
    dyadicMass f n 0 = if n = 0 then 1 else 0 := by
  rw [dyadicMass_apply, hf0, Measure.dirac_apply' _ (measurableSet_singleton _)]
  split_ifs with hn
  · subst hn; simp
  · have hne : (1 : ℝ) ≠ (2 : ℝ) ^ n := fun h ↦
      hn (dyadic_pow_injective (show (2 : ℝ) ^ 0 = (2 : ℝ) ^ n by simpa using h)).symm
    simp [hne]

private lemma ofReal_pow_two_mul_measure_singleton_le_moment_one (μ : Measure ℝ) (n : ℕ) :
    ENNReal.ofReal ((2 : ℝ) ^ n) * μ {(2 : ℝ) ^ n} ≤ moment 1 μ := by
  rw [moment_one_eq, ← setLIntegral_univ]
  calc ENNReal.ofReal ((2 : ℝ) ^ n) * μ {(2 : ℝ) ^ n}
      = ∫⁻ _ in {(2 : ℝ) ^ n}, ENNReal.ofReal ((2 : ℝ) ^ n) ∂(μ.restrict (Ioi 0)) := by
        rw [setLIntegral_const, Measure.restrict_apply' measurableSet_Ioi,
          singleton_inter_of_mem (dyadic_pow_mem_Ioi n)]
    _ ≤ ∫⁻ x in {(2 : ℝ) ^ n}, ENNReal.ofReal x ∂(μ.restrict (Ioi 0)) :=
        setLIntegral_mono' (measurableSet_singleton _) fun x hx ↦ by rw [mem_singleton_iff.mp hx]
    _ ≤ ∫⁻ x in univ, ENNReal.ofReal x ∂(μ.restrict (Ioi 0)) := lintegral_mono_set (subset_univ _)

private lemma measure_singleton_pow_two_lt_top {α : ℝ} {f : ℝ → Measure ℝ}
    (hf : IsWeakSolution (dyadicCriticalKernel α) f) (hf0 : f 0 = Measure.dirac 1)
    (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    f t {(2 : ℝ) ^ n} < ⊤ := by
  have hm0 : moment 1 (f 0) < ⊤ := by rw [hf0, moment_one_dirac_one]; exact ENNReal.one_lt_top
  have hmt : moment 1 (f t) < ⊤ :=
    (hf.moment_one_le (isMeasurableSymmKernel_dyadicCriticalKernel α) ht).trans_lt hm0
  have hle := ofReal_pow_two_mul_measure_singleton_le_moment_one (f t) n
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal ((2 : ℝ) ^ n) := ENNReal.ofReal_pos.mpr (by positivity)
  by_contra! htop
  rw [top_le_iff.mp htop, ENNReal.mul_top hpos.ne'] at hle
  exact hmt.ne (top_le_iff.mp hle)

private noncomputable def dyadicUnitTest (n : ℕ) : ℝ → ℝ := Set.indicator {(2 : ℝ) ^ n} 1

private lemma isBoundedNonnegTestFun_dyadicUnitTest (n : ℕ) :
    IsBoundedNonnegTestFun (dyadicUnitTest n) :=
  isBoundedNonnegTestFun_indicator_one (measurableSet_singleton _)

private lemma lintegral_dyadicUnitTest_lt_top {α : ℝ} {f : ℝ → Measure ℝ}
    (hf : IsWeakSolution (dyadicCriticalKernel α) f) (hf0 : f 0 = Measure.dirac 1)
    (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∫⁻ x in Ioi 0, ENNReal.ofReal (dyadicUnitTest n x) ∂(f t) < ⊤ := by
  rw [dyadicUnitTest, setLIntegral_indicator_one_eq_measure (f t) (measurableSet_singleton _)
    (singleton_subset_iff.mpr (dyadic_pow_mem_Ioi n))]
  exact measure_singleton_pow_two_lt_top hf hf0 n ht

private lemma setIntegral_dyadic_singleton {α : ℝ} {f : ℝ → Measure ℝ}
    (hf : IsWeakSolution (dyadicCriticalKernel α) f) (hf0 : f 0 = Measure.dirac 1)
    (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x in Ioi 0, dyadicUnitTest n x ∂(f t) = dyadicMass f n t := by
  have _ := hf; have _ := hf0; have _ := ht
  rw [dyadicUnitTest, setIntegral_indicator_one_eq_toReal (f t) (measurableSet_singleton _)
    (singleton_subset_iff.mpr (dyadic_pow_mem_Ioi n)), dyadicMass_apply]

private lemma setIntegral_singleton_indicator (μ : Measure ℝ) {a : ℝ}
    (ha : a ∈ Ioi (0 : ℝ)) (c : ℝ) :
    ∫ x in Ioi 0, Set.indicator {a} (fun _ ↦ c) x ∂μ = c * (μ {a}).toReal := by
  rw [integral_indicator (measurableSet_singleton _),
    Measure.restrict_restrict (measurableSet_singleton _),
    singleton_inter_of_mem ha, integral_singleton, smul_eq_mul, Measure.real_def, mul_comm]

private lemma integrableOn_singleton_indicator (μ : Measure ℝ) {a : ℝ}
    (ha : a ∈ Ioi (0 : ℝ)) (hμ : μ {a} < ⊤) (c : ℝ) :
    IntegrableOn (Set.indicator {a} (fun _ ↦ c)) (Ioi 0) μ :=
  (integrableOn_const (by
    rw [Measure.restrict_apply' measurableSet_Ioi, singleton_inter_of_mem ha]
    exact hμ.ne)).integrable_indicator (measurableSet_singleton a)

private lemma inner_dyadic_collision_integral {α : ℝ} {f : ℝ → Measure ℝ}
    (hf : IsWeakSolution (dyadicCriticalKernel α) f) (hf0 : f 0 = Measure.dirac 1)
    (ψ : ℝ → ℝ) (k : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    ∫ y in Ioi 0, testDiff ψ ((2 : ℝ) ^ k) y * dyadicCriticalKernel α ((2 : ℝ) ^ k) y ∂(f s) =
      testDiff ψ ((2 : ℝ) ^ k) ((2 : ℝ) ^ k) *
        dyadicCriticalKernel α ((2 : ℝ) ^ k) ((2 : ℝ) ^ k) * dyadicMass f k s := by
  let c := testDiff ψ ((2 : ℝ) ^ k) ((2 : ℝ) ^ k) *
    dyadicCriticalKernel α ((2 : ℝ) ^ k) ((2 : ℝ) ^ k)
  let g : ℝ → ℝ := Set.indicator {(2 : ℝ) ^ k} (fun _ ↦ c)
  have hae : (fun y ↦ testDiff ψ ((2 : ℝ) ^ k) y * dyadicCriticalKernel α ((2 : ℝ) ^ k) y)
      =ᵐ[(f s).restrict (Ioi 0)] g := by
    filter_upwards [ae_mem_range_dyadic_of_weakSolution hf hf0 hs] with y hy
    rcases hy with ⟨l, rfl⟩
    by_cases hlk : l = k
    · subst hlk; simp only [g, c, indicator_of_mem (mem_singleton _)]
    · have hne : (2 : ℝ) ^ l ≠ (2 : ℝ) ^ k := fun h ↦ hlk (dyadic_pow_injective h)
      simp only [g, indicator_of_notMem (mem_singleton_iff.not.mpr hne),
        dyadicCriticalKernel_pow_two_eq_zero α (Ne.symm hlk), mul_zero]
  rw [integral_congr_ae hae,
    setIntegral_singleton_indicator (f s) (dyadic_pow_mem_Ioi k) c, dyadicMass_apply]

private noncomputable def dyadicMassRhs (α : ℝ) (f : ℝ → Measure ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  if n = 0 then -dyadicCriticalKernel α 1 1 * (dyadicMass f 0 t) ^ 2
  else (1 / 2) * dyadicCriticalKernel α ((2 : ℝ) ^ (n - 1)) ((2 : ℝ) ^ (n - 1)) *
      (dyadicMass f (n - 1) t) ^ 2 -
    dyadicCriticalKernel α ((2 : ℝ) ^ n) ((2 : ℝ) ^ n) * (dyadicMass f n t) ^ 2

private lemma dyadicMass_integral_eq {α : ℝ} {f : ℝ → Measure ℝ}
    (hf : IsWeakSolution (dyadicCriticalKernel α) f) (hf0 : f 0 = Measure.dirac 1)
    (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    dyadicMass f n t = dyadicMass f n 0 + ∫ s in Ioc 0 t, dyadicMassRhs α f n s := by
  let ψ : ℝ → ℝ := dyadicUnitTest n
  have hwe := hf.integral_eq (isBoundedNonnegTestFun_dyadicUnitTest n)
    (lintegral_dyadicUnitTest_lt_top hf hf0 n le_rfl) ht
  rw [setIntegral_dyadic_singleton hf hf0 n ht, setIntegral_dyadic_singleton hf hf0 n le_rfl] at hwe
  rw [hwe]; congr 1; rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
  have hs0 : 0 ≤ s := hs.1.le
  cases n with
  | zero =>
    let c := testDiff ψ 1 1 * dyadicCriticalKernel α 1 1 * dyadicMass f 0 s
    let g : ℝ → ℝ := Set.indicator {1} (fun _ ↦ c)
    have hae : (fun x ↦ ∫ y in Ioi 0, testDiff ψ x y * dyadicCriticalKernel α x y ∂(f s))
        =ᵐ[(f s).restrict (Ioi 0)] g := by
      filter_upwards [ae_mem_range_dyadic_of_weakSolution hf hf0 hs0] with x hx
      rcases hx with ⟨k, rfl⟩; rw [inner_dyadic_collision_integral hf hf0 ψ k hs0]
      cases k with
      | zero => simp only [pow_zero, g, c, indicator_of_mem (mem_singleton _)]
      | succ m =>
        have hne : (2 : ℝ) ^ (m + 1) ≠ 1 := fun h ↦ Nat.succ_ne_zero m
          (dyadic_pow_injective (show (2 : ℝ) ^ (m + 1) = (2 : ℝ) ^ 0 by simpa using h))
        have hne2 : (2 : ℝ) ^ (m + 1) + (2 : ℝ) ^ (m + 1) ≠ 1 := by
          have hpow : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (m + 1) := pow_le_pow_right₀ one_le_two (by omega)
          norm_num at hpow; linarith
        simp only [g, ψ, dyadicUnitTest, testDiff_apply, pow_zero,
          indicator_of_notMem (mem_singleton_iff.not.mpr hne),
          indicator_of_notMem (mem_singleton_iff.not.mpr hne2), sub_self, zero_mul]
    have hdiff_val : testDiff ψ 1 1 = -2 := by
      simp only [ψ, dyadicUnitTest, testDiff_apply, pow_zero,
        indicator_of_mem (mem_singleton (1 : ℝ)),
        indicator_of_notMem (mem_singleton_iff.not.mpr (by norm_num : (1 : ℝ) + 1 ≠ 1))]; norm_num
    rw [integral_congr_ae hae, setIntegral_singleton_indicator (f s) (mem_Ioi.mpr zero_lt_one) c,
      show (1 : ℝ) = (2 : ℝ) ^ 0 by norm_num, ← dyadicMass_apply f 0 s]
    simp only [c, hdiff_val, dyadicMassRhs, ↓reduceIte]; ring
  | succ m =>
    let x₁ : ℝ := (2 : ℝ) ^ m
    let x₂ : ℝ := (2 : ℝ) ^ (m + 1)
    let c₁ := testDiff ψ x₁ x₁ * dyadicCriticalKernel α x₁ x₁ * dyadicMass f m s
    let c₂ := testDiff ψ x₂ x₂ * dyadicCriticalKernel α x₂ x₂ * dyadicMass f (m + 1) s
    have hx₁_ne_x₂ : x₁ ≠ x₂ := fun h ↦ Nat.ne_of_lt (Nat.lt_succ_self m) (dyadic_pow_injective h)
    let g : ℝ → ℝ := fun x ↦
      Set.indicator {x₁} (fun _ ↦ c₁) x + Set.indicator {x₂} (fun _ ↦ c₂) x
    have hae : (fun x ↦ ∫ y in Ioi 0, testDiff ψ x y * dyadicCriticalKernel α x y ∂(f s))
        =ᵐ[(f s).restrict (Ioi 0)] g := by
      filter_upwards [ae_mem_range_dyadic_of_weakSolution hf hf0 hs0] with x hx
      rcases hx with ⟨k, rfl⟩; rw [inner_dyadic_collision_integral hf hf0 ψ k hs0]
      by_cases hkm : k = m
      · subst hkm; simp only [g, c₁, x₁, x₂, indicator_of_mem (mem_singleton _),
          indicator_of_notMem (mem_singleton_iff.not.mpr hx₁_ne_x₂), add_zero]
      · by_cases hkm1 : k = m + 1
        · subst hkm1; simp only [g, c₂, x₁, x₂, indicator_of_mem (mem_singleton _),
            indicator_of_notMem (mem_singleton_iff.not.mpr hx₁_ne_x₂.symm), zero_add]
        · have hne1 : (2 : ℝ) ^ k ≠ x₁ := fun h ↦ hkm (dyadic_pow_injective h)
          have hne2 : (2 : ℝ) ^ k ≠ x₂ := fun h ↦ hkm1 (dyadic_pow_injective h)
          have hne_sum : (2 : ℝ) ^ k + (2 : ℝ) ^ k ≠ x₂ := by
            rw [show (2 : ℝ) ^ k + (2 : ℝ) ^ k = (2 : ℝ) ^ (k + 1) by ring]
            exact fun h ↦ hkm (Nat.succ.inj (dyadic_pow_injective h))
          simp only [g, ψ, dyadicUnitTest, testDiff_apply, x₂,
            indicator_of_notMem (mem_singleton_iff.not.mpr hne1),
            indicator_of_notMem (mem_singleton_iff.not.mpr hne2),
            indicator_of_notMem (mem_singleton_iff.not.mpr hne_sum), sub_self, zero_mul, add_zero]
    have hdiff1 : testDiff ψ x₁ x₁ = 1 := by
      have hsum : x₁ + x₁ = x₂ := by simp only [x₁, x₂, pow_succ]; ring
      simp only [ψ, dyadicUnitTest, testDiff_apply, hsum, x₂, indicator_of_mem (mem_singleton _),
        indicator_of_notMem (mem_singleton_iff.not.mpr hx₁_ne_x₂)]; norm_num
    have hdiff2 : testDiff ψ x₂ x₂ = -2 := by
      have hx₂_pos : (0 : ℝ) < x₂ := by positivity
      have hsum : x₂ + x₂ ≠ x₂ := by linarith
      simp only [ψ, dyadicUnitTest, testDiff_apply, x₂, indicator_of_mem (mem_singleton _),
        indicator_of_notMem (mem_singleton_iff.not.mpr hsum)]; norm_num
    rw [integral_congr_ae hae,
      integral_add
        (integrableOn_singleton_indicator (f s) (dyadic_pow_mem_Ioi m)
          (measure_singleton_pow_two_lt_top hf hf0 m hs0) c₁)
        (integrableOn_singleton_indicator (f s) (dyadic_pow_mem_Ioi (m + 1))
          (measure_singleton_pow_two_lt_top hf hf0 (m + 1) hs0) c₂),
      setIntegral_singleton_indicator (f s) (dyadic_pow_mem_Ioi m) c₁,
      setIntegral_singleton_indicator (f s) (dyadic_pow_mem_Ioi (m + 1)) c₂,
      ← dyadicMass_apply f m s, ← dyadicMass_apply f (m + 1) s]
    simp only [c₁, c₂, x₁, x₂, hdiff1, hdiff2, dyadicMassRhs, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, ↓reduceIte, Nat.add_sub_cancel]; ring

/-- Continuity of the dyadic cluster masses $t \mapsto f_t(\{2^n\})$ on $[0, \infty)$. -/
theorem dyadicCritical_continuousOn_dyadicMass {α : ℝ} {f : ℝ → Measure ℝ}
    (hf : IsWeakSolution (dyadicCriticalKernel α) f) (hf0 : f 0 = Measure.dirac 1) (n : ℕ) :
    ContinuousOn (dyadicMass f n) (Ici 0) := by
  have hm0 : moment 1 (f 0) < ⊤ := by rw [hf0, moment_one_dirac_one]; exact ENNReal.one_lt_top
  exact (hf.continuousOn_integral_of_moment_one_lt_top
    (isMeasurableSymmKernel_dyadicCriticalKernel α) hm0
    (isBoundedNonnegTestFun_dyadicUnitTest n)
    (lintegral_dyadicUnitTest_lt_top hf hf0 n le_rfl)).congr fun t ht ↦
      (setIntegral_dyadic_singleton hf hf0 n ht).symm

private lemma hasDerivWithinAt_dyadicMass {α : ℝ} {f : ℝ → Measure ℝ}
    (hf : IsWeakSolution (dyadicCriticalKernel α) f) (hf0 : f 0 = Measure.dirac 1) (n : ℕ) :
    ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (dyadicMass f n) (dyadicMassRhs α f n t) (Ici 0) t := by
  let g : ℝ → ℝ := fun s ↦ dyadicMassRhs α f n (max s 0)
  have hg_cont : Continuous g := by
    have hcont_on : ContinuousOn (dyadicMassRhs α f n) (Ici 0) := by
      by_cases hn : n = 0
      · subst hn; change ContinuousOn (fun t ↦ dyadicMassRhs α f 0 t) (Ici 0)
        simp only [dyadicMassRhs, ↓reduceIte]
        exact continuousOn_const.mul ((dyadicCritical_continuousOn_dyadicMass hf hf0 0).pow 2)
      · change ContinuousOn (fun t ↦ dyadicMassRhs α f n t) (Ici 0)
        simp only [dyadicMassRhs, hn, ↓reduceIte]
        exact (continuousOn_const.mul
          ((dyadicCritical_continuousOn_dyadicMass hf hf0 (n - 1)).pow 2)).sub
          (continuousOn_const.mul ((dyadicCritical_continuousOn_dyadicMass hf hf0 n).pow 2))
    exact hcont_on.comp_continuous (continuous_id.max continuous_const) fun s ↦ le_max_right s 0
  have hprim : ∀ t : ℝ, HasDerivAt (fun u ↦ dyadicMass f n 0 + ∫ s in (0 : ℝ)..u, g s) (g t) t :=
    fun t ↦ (hg_cont.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add (dyadicMass f n 0)
  intro t ht
  have heq : EqOn (dyadicMass f n) (fun u ↦ dyadicMass f n 0 + ∫ s in (0 : ℝ)..u, g s) (Ici 0) := by
    intro u hu; dsimp only
    rw [dyadicMass_integral_eq hf hf0 n hu, intervalIntegral.integral_of_le hu]; congr 1
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by simp [g, max_eq_left hs.1.le]
  rw [← show g t = dyadicMassRhs α f n t by simp [g, max_eq_left ht]]
  exact ((hprim t).hasDerivWithinAt).congr heq (heq ht)

/-- Proposition `log1` (ii), Step 2: differentiability and ODE system for the dyadic cluster
masses $t \mapsto f_t(\{2^n\})$ on $(0, \infty)$:
- $\frac{d}{dt} f_t(\{1\}) = -K_\alpha(1, 1) f_t(\{1\})^2$,
- $\frac{d}{dt} f_t(\{2^n\}) = \frac{1}{2} K_\alpha(2^{n-1}, 2^{n-1}) f_t(\{2^{n-1}\})^2 -
  K_\alpha(2^n, 2^n) f_t(\{2^n\})^2$ for $n \ge 1$. -/
theorem dyadicCritical_dyadic_ode {α : ℝ} {f : ℝ → Measure ℝ}
    (hf : IsWeakSolution (dyadicCriticalKernel α) f) (hf0 : f 0 = Measure.dirac 1) :
    (∀ ⦃t : ℝ⦄, 0 < t →
      HasDerivAt (dyadicMass f 0)
        (-dyadicCriticalKernel α 1 1 * (dyadicMass f 0 t) ^ 2) t ∧
      deriv (dyadicMass f 0) t =
        -dyadicCriticalKernel α 1 1 * (dyadicMass f 0 t) ^ 2) ∧
    (∀ {n : ℕ}, 1 ≤ n → ∀ ⦃t : ℝ⦄, 0 < t →
      HasDerivAt (dyadicMass f n)
        ((1 / 2) * dyadicCriticalKernel α ((2 : ℝ) ^ (n - 1)) ((2 : ℝ) ^ (n - 1)) *
            (dyadicMass f (n - 1) t) ^ 2 -
          dyadicCriticalKernel α ((2 : ℝ) ^ n) ((2 : ℝ) ^ n) * (dyadicMass f n t) ^ 2) t ∧
      deriv (dyadicMass f n) t =
        (1 / 2) * dyadicCriticalKernel α ((2 : ℝ) ^ (n - 1)) ((2 : ℝ) ^ (n - 1)) *
            (dyadicMass f (n - 1) t) ^ 2 -
          dyadicCriticalKernel α ((2 : ℝ) ^ n) ((2 : ℝ) ^ n) * (dyadicMass f n t) ^ 2) := by
  refine ⟨fun t ht ↦ ?_, fun {n} hn t ht ↦ ?_⟩
  · have hd := (hasDerivWithinAt_dyadicMass hf hf0 0 t ht.le).hasDerivAt (Ici_mem_nhds ht)
    simp only [dyadicMassRhs, ↓reduceIte] at hd; exact ⟨hd, hd.deriv⟩
  · have hd := (hasDerivWithinAt_dyadicMass hf hf0 n t ht.le).hasDerivAt (Ici_mem_nhds ht)
    have hne : n ≠ 0 := by omega
    simp only [dyadicMassRhs, hne, ↓reduceIte] at hd; exact ⟨hd, hd.deriv⟩

end DyadicODE

/-! ### Section 5: Proposition `log1` (ii) — Step 3: Uniform Dyadic Mass Bounds -/

section DyadicMassBounds

private lemma dyadic_upper_bound_step {α : ℝ} (n : ℕ) :
    Real.sqrt ((1 / 2) * dyadicCriticalKernel α ((2 : ℝ) ^ n) ((2 : ℝ) ^ n) /
      dyadicCriticalKernel α ((2 : ℝ) ^ (n + 1)) ((2 : ℝ) ^ (n + 1))) *
      ((Real.log (Real.exp 1 + 1)) ^ (α / 2) /
        ((2 : ℝ) ^ n * (Real.log (Real.exp 1 + (2 : ℝ) ^ n)) ^ (α / 2))) =
      (Real.log (Real.exp 1 + 1)) ^ (α / 2) /
        ((2 : ℝ) ^ (n + 1) * (Real.log (Real.exp 1 + (2 : ℝ) ^ (n + 1))) ^ (α / 2)) := by
  rw [dyadicCriticalKernel_pow_two_self α n, dyadicCriticalKernel_pow_two_self α (n + 1)]
  have hlog_n : 0 < Real.log (Real.exp 1 + (2 : ℝ) ^ n) :=
    log_exp_one_add_pos_of_nonneg (by positivity)
  have hlog_n1 : 0 < Real.log (Real.exp 1 + (2 : ℝ) ^ (n + 1)) :=
    log_exp_one_add_pos_of_nonneg (by positivity)
  have hpow_ne : ((2 : ℝ) ^ n) ≠ 0 := by positivity
  have hlog_n1_ne : (Real.log (Real.exp 1 + (2 : ℝ) ^ (n + 1))) ^ α ≠ 0 :=
    (Real.rpow_pos_of_pos hlog_n1 α).ne'
  have hratio : (1 / 2) * ((1 / 2) * (2 : ℝ) ^ n * (Real.log (Real.exp 1 + (2 : ℝ) ^ n)) ^ α) /
      ((1 / 2) * (2 : ℝ) ^ (n + 1) * (Real.log (Real.exp 1 + (2 : ℝ) ^ (n + 1))) ^ α) =
      (1 / 4) * ((Real.log (Real.exp 1 + (2 : ℝ) ^ n)) ^ α /
        (Real.log (Real.exp 1 + (2 : ℝ) ^ (n + 1))) ^ α) := by
    rw [pow_succ']; field_simp [hpow_ne, hlog_n1_ne]; norm_num
  have hsqrt_quarter : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hratio, Real.sqrt_mul (by positivity), hsqrt_quarter,
    Real.sqrt_div (Real.rpow_nonneg hlog_n.le α), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
    ← Real.rpow_mul hlog_n.le, ← Real.rpow_mul hlog_n1.le, show α * (1 / 2 : ℝ) = α / 2 by ring]
  have hlog_n_half_ne : (Real.log (Real.exp 1 + (2 : ℝ) ^ n)) ^ (α / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos hlog_n (α / 2)).ne'
  have hlog_n1_half_ne : (Real.log (Real.exp 1 + (2 : ℝ) ^ (n + 1))) ^ (α / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos hlog_n1 (α / 2)).ne'
  rw [pow_succ']; field_simp [hpow_ne, hlog_n_half_ne, hlog_n1_half_ne]

private lemma logistic_absorption_le {K C : ℝ} {y : ℝ → ℝ}
    (hK : 0 < K) (hC : 0 ≤ C) (hy0 : y 0 = 0)
    (hy_cont : ContinuousOn y (Ici 0))
    (hy_deriv : ∀ t ∈ Ici (0 : ℝ), ∃ d : ℝ,
      HasDerivWithinAt y d (Ici 0) t ∧ d ≤ K * C ^ 2 - K * (y t) ^ 2) :
    ∀ {t : ℝ}, 0 ≤ t → y t ≤ C := by
  intro T hT; by_contra! hgt
  let S : Set ℝ := {s ∈ Icc 0 T | y s ≤ C}
  have hS_ne : S.Nonempty := ⟨0, ⟨le_rfl, hT⟩, by rw [hy0]; exact hC⟩
  have hS_bdd : BddAbove S := ⟨T, fun s hs ↦ hs.1.2⟩
  let t₀ := sSup S
  have ht₀_mem : t₀ ∈ Icc 0 T :=
    ⟨le_csSup hS_bdd ⟨⟨le_rfl, hT⟩, by rw [hy0]; exact hC⟩, csSup_le hS_ne fun s hs ↦ hs.1.2⟩
  have hS_closed : IsClosed S :=
    isClosed_Icc.isClosed_le (hy_cont.mono Icc_subset_Ici_self) continuousOn_const
  have hyt₀_le : y t₀ ≤ C := (hS_closed.closure_eq ▸ csSup_mem_closure hS_ne hS_bdd).2
  have ht₀_lt_T : t₀ < T := lt_of_le_of_ne ht₀_mem.2 fun heq ↦ by rw [heq] at hyt₀_le; linarith
  have hgt_on : ∀ s ∈ Ioc t₀ T, C < y s := by
    intro s hs; by_contra! hle
    exact not_lt_of_ge (le_csSup hS_bdd ⟨⟨ht₀_mem.1.trans hs.1.le, hs.2⟩, hle⟩) hs.1
  have hyt₀_eq : y t₀ = C := by
    refine le_antisymm hyt₀_le ?_; by_contra! hlt
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp (hy_cont t₀ ht₀_mem.1)
      (C - y t₀) (sub_pos.mpr hlt)
    let s := min T (t₀ + δ / 2)
    have hs_gt : t₀ < s := lt_min ht₀_lt_T (by linarith)
    have hys_dist := hδ (ht₀_mem.1.trans hs_gt.le) (by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs_gt)]; linarith [min_le_right T (t₀ + δ / 2)])
    rw [Real.dist_eq] at hys_dist
    have hys_lt : y s < C := by linarith [(abs_lt.mp hys_dist).2]
    exact not_lt_of_ge hys_lt.le (hgt_on s ⟨hs_gt, min_le_left _ _⟩)
  have hy_anti : AntitoneOn y (Icc t₀ T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc t₀ T)
      (hy_cont.mono fun x hx ↦ ht₀_mem.1.trans hx.1) ?_ ?_
    · intro s hs; rw [interior_Icc] at hs
      obtain ⟨d, hd, _⟩ := hy_deriv s (ht₀_mem.1.trans hs.1.le)
      exact (hd.hasDerivAt
        (Ici_mem_nhds (ht₀_mem.1.trans_lt hs.1))).differentiableAt.differentiableWithinAt
    · intro s hs; rw [interior_Icc] at hs
      obtain ⟨d, hd, hd_le⟩ := hy_deriv s (ht₀_mem.1.trans hs.1.le)
      rw [(hd.hasDerivAt (Ici_mem_nhds (ht₀_mem.1.trans_lt hs.1))).deriv]
      have hsq : C ^ 2 ≤ (y s) ^ 2 := sq_le_sq' (by linarith [hgt_on s ⟨hs.1, hs.2.le⟩])
        (hgt_on s ⟨hs.1, hs.2.le⟩).le
      nlinarith
  have hYT_le : y T ≤ y t₀ := hy_anti ⟨le_rfl, ht₀_lt_T.le⟩ ⟨ht₀_lt_T.le, le_rfl⟩ ht₀_lt_T.le
  linarith

/-- Proposition `log1` (ii), Step 3: for every $n \in \mathbb{N}$ and $t \ge 0$, the dyadic
cluster mass satisfies
$$f_t(\{2^n\}) \le \frac{\log^{\alpha/2}(e + 1)}{2^n \log^{\alpha/2}(e + 2^n)}.$$ -/
theorem dyadicCritical_dyadicMass_le {α : ℝ} {f : ℝ → Measure ℝ}
    (hf : IsWeakSolution (dyadicCriticalKernel α) f) (hf0 : f 0 = Measure.dirac 1)
    (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    dyadicMass f n t ≤ (Real.log (Real.exp 1 + 1)) ^ (α / 2) /
      ((2 : ℝ) ^ n * (Real.log (Real.exp 1 + (2 : ℝ) ^ n)) ^ (α / 2)) := by
  have hK := isMeasurableSymmKernel_dyadicCriticalKernel α
  have hm0 : moment 1 (f 0) = 1 := by rw [hf0, moment_one_dirac_one]
  induction n generalizing t with
  | zero =>
    have hlog1 : 0 < Real.log (Real.exp 1 + 1) := log_exp_one_add_pos_of_nonneg zero_le_one
    have hpow_ne : (Real.log (Real.exp 1 + 1)) ^ (α / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos hlog1 (α / 2)).ne'
    simp only [pow_zero, one_mul, div_self hpow_ne]
    have hle1 : f t {1} ≤ moment 1 (f t) := by
      simpa using ofReal_pow_two_mul_measure_singleton_le_moment_one (f t) 0
    have hle2 : moment 1 (f t) ≤ 1 := hm0 ▸ hf.moment_one_le hK ht
    rw [dyadicMass_apply, pow_zero]
    exact (ENNReal.toReal_mono ENNReal.one_ne_top (hle1.trans hle2)).trans_eq ENNReal.toReal_one
  | succ n ih =>
    let Bn : ℝ := (Real.log (Real.exp 1 + 1)) ^ (α / 2) /
      ((2 : ℝ) ^ n * (Real.log (Real.exp 1 + (2 : ℝ) ^ n)) ^ (α / 2))
    let Kn : ℝ := dyadicCriticalKernel α ((2 : ℝ) ^ n) ((2 : ℝ) ^ n)
    let Kn1 : ℝ := dyadicCriticalKernel α ((2 : ℝ) ^ (n + 1)) ((2 : ℝ) ^ (n + 1))
    have hKn_nn : 0 ≤ Kn := by
      simp only [Kn, dyadicCriticalKernel_pow_two_self]
      have hlog := log_exp_one_add_pos_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n); positivity
    have hKn1_pos : 0 < Kn1 := by
      simp only [Kn1, dyadicCriticalKernel_pow_two_self]
      have hlog := log_exp_one_add_pos_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (n + 1))
      positivity
    have hBn_nn : 0 ≤ Bn := by
      have hlog1 := log_exp_one_add_pos_of_nonneg zero_le_one
      have hlogn := log_exp_one_add_pos_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)
      positivity
    let C : ℝ := Real.sqrt ((1 / 2) * Kn / Kn1) * Bn
    have hC_sq : Kn1 * C ^ 2 = (1 / 2) * Kn * Bn ^ 2 := by
      rw [show C ^ 2 = Real.sqrt ((1 / 2) * Kn / Kn1) ^ 2 * Bn ^ 2 by simp only [C]; ring,
        Real.sq_sqrt (by positivity)]; field_simp [hKn1_pos.ne']
    have hy0 : dyadicMass f (n + 1) 0 = 0 := by
      rw [dyadicMass_zero_of_dirac_one hf0 (n + 1)]; simp
    have hle_C : dyadicMass f (n + 1) t ≤ C := by
      refine logistic_absorption_le hKn1_pos (mul_nonneg (Real.sqrt_nonneg _) hBn_nn) hy0
        (dyadicCritical_continuousOn_dyadicMass hf hf0 (n + 1)) (fun s hs ↦ ?_) ht
      refine ⟨dyadicMassRhs α f (n + 1) s, hasDerivWithinAt_dyadicMass hf hf0 (n + 1) s hs, ?_⟩
      simp only [dyadicMassRhs, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel]
      have hsq : (dyadicMass f n s) ^ 2 ≤ Bn ^ 2 :=
        sq_le_sq' (by linarith [dyadicMass_nonneg f n s]) (ih hs)
      exact (sub_le_sub_right
        (mul_le_mul_of_nonneg_left hsq (by positivity)) _).trans_eq (by rw [hC_sq])
    exact hle_C.trans_eq (dyadic_upper_bound_step n)

end DyadicMassBounds

/-! ### Section 6: Proposition `log1` (ii) — Step 4: Exponential $x \log(e + x)$ Moment Bound -/

section LogMomentBound

private lemma rpow_half_mul_rpow_half_le {α u v : ℝ}
    (hα : α ≤ 2) (hu1 : 1 ≤ u) (huv : u ≤ v) :
    u ^ (α / 2) * v ^ (α / 2) ≤ u ^ (α - 1) * v := by
  have hu_pos : 0 < u := zero_lt_one.trans_le hu1
  have hv_pos : 0 < v := hu_pos.trans_le huv
  calc u ^ (α / 2) * v ^ (α / 2)
      = u ^ (α - 1) * (u ^ (1 - α / 2) * v ^ (α / 2)) := by
        rw [show u ^ (α / 2) = u ^ (α - 1) * u ^ (1 - α / 2) by
          rw [← Real.rpow_add hu_pos]; congr 1; ring]; ring
    _ ≤ u ^ (α - 1) * (v ^ (1 - α / 2) * v ^ (α / 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow hu_pos.le huv (by linarith)) (Real.rpow_nonneg hv_pos.le _))
          (Real.rpow_nonneg hu_pos.le _)
    _ = u ^ (α - 1) * v := by
        rw [← Real.rpow_add hv_pos, show (1 - α / 2) + α / 2 = 1 by ring, Real.rpow_one]

private noncomputable def truncLogTest (N : ℕ) : ℝ → ℝ :=
  (Ioc 0 ((N : ℝ) + 1)).indicator (fun x ↦ x * Real.log (Real.exp 1 + x))

private lemma isBoundedNonnegTestFun_truncLogTest (N : ℕ) :
    IsBoundedNonnegTestFun (truncLogTest N) := by
  let a : ℝ := (N : ℝ) + 1
  have ha_pos : 0 < a := by positivity
  refine isBoundedNonnegTestFun_indicator measurableSet_Ioc ?_
    (fun x hx _ ↦ mul_nonneg hx.le (log_exp_one_add_pos_of_nonneg hx.le).le)
    (a * Real.log (Real.exp 1 + a))
    (mul_nonneg ha_pos.le (log_exp_one_add_pos_of_nonneg ha_pos.le).le)
    (fun x hx hxs ↦ mul_le_mul hxs.2
      (Real.log_le_log (zero_lt_one.trans (one_lt_exp_one_add_of_nonneg hx.le))
        (by linarith [hxs.2]))
      (log_exp_one_add_pos_of_nonneg hx.le).le ha_pos.le)
  exact (continuous_subtype_val.mul ((continuous_const.add continuous_subtype_val).log fun x ↦
    (zero_lt_one.trans (one_lt_exp_one_add_of_nonneg x.2.le)).ne')).measurable

private lemma testDiff_truncLogTest_self_le (N : ℕ) {x : ℝ} (hx : 0 < x) :
    testDiff (truncLogTest N) x x ≤
      (Ioc 0 ((N : ℝ) + 1)).indicator (fun u ↦ 2 * u * Real.log 2) x := by
  let a : ℝ := (N : ℝ) + 1
  change testDiff (truncLogTest N) x x ≤ (Ioc 0 a).indicator (fun u ↦ 2 * u * Real.log 2) x
  rw [testDiff_apply]
  rcases lt_or_ge a x with hgt_a | hle_a
  · simp [truncLogTest, a, show x ∉ Ioc 0 a from fun h ↦ not_lt_of_ge h.2 hgt_a,
      show x + x ∉ Ioc 0 a from fun h ↦ not_lt_of_ge h.2 (by linarith)]
  · have hx_mem : x ∈ Ioc 0 a := ⟨hx, hle_a⟩
    rcases lt_or_ge (a / 2) x with hgt_half | hle_half
    · have hlog_nn : 0 ≤ x * Real.log (Real.exp 1 + x) :=
        mul_nonneg hx.le (log_exp_one_add_pos_of_nonneg hx.le).le
      have hlog2_nn : 0 ≤ 2 * x * Real.log 2 :=
        mul_nonneg (by linarith) (Real.log_nonneg one_le_two)
      simp only [truncLogTest, a,
        indicator_of_notMem (show x + x ∉ Ioc 0 a from fun h ↦ not_lt_of_ge h.2 (by linarith)),
        indicator_of_mem hx_mem]; linarith
    · simp only [truncLogTest, a, indicator_of_mem hx_mem,
        indicator_of_mem (show x + x ∈ Ioc 0 a from ⟨by linarith, by linarith⟩)]
      have harg1 : 0 < Real.exp 1 + x := zero_lt_one.trans (one_lt_exp_one_add_of_nonneg hx.le)
      have harg2 : 0 < Real.exp 1 + (x + x) :=
        zero_lt_one.trans (one_lt_exp_one_add_of_nonneg (by linarith))
      have hlog_sub : Real.log (Real.exp 1 + (x + x)) - Real.log (Real.exp 1 + x) ≤ Real.log 2 := by
        rw [← Real.log_div harg2.ne' harg1.ne']
        exact Real.log_le_log (div_pos harg2 harg1)
          ((div_le_iff₀ harg1).mpr (by linarith [Real.exp_pos 1]))
      calc (x + x) * Real.log (Real.exp 1 + (x + x)) -
              x * Real.log (Real.exp 1 + x) - x * Real.log (Real.exp 1 + x)
          = 2 * x * (Real.log (Real.exp 1 + (x + x)) - Real.log (Real.exp 1 + x)) := by ring
        _ ≤ 2 * x * Real.log 2 := mul_le_mul_of_nonneg_left hlog_sub (by linarith)

private lemma linear_gronwall_le {A B T : ℝ} (hB : 0 ≤ B) (hT : 0 ≤ T)
    {φ : ℝ → ℝ} (hφ_cont : ContinuousOn φ (Ici 0))
    (hφ_le : ∀ t ∈ Icc 0 T, φ t ≤ A + B * ∫ s in Ioc 0 t, φ s) :
    φ T ≤ A * Real.exp (B * T) := by
  let g : ℝ → ℝ := fun s ↦ φ (max s 0)
  have hg_cont : Continuous g :=
    hφ_cont.comp_continuous (continuous_id.max continuous_const) fun s ↦ le_max_right s 0
  let G : ℝ → ℝ := fun t ↦ A + B * ∫ s in (0 : ℝ)..t, g s
  have hG_cont : Continuous G := continuous_const.add (continuous_const.mul
    (intervalIntegral.continuous_primitive (fun a b ↦ hg_cont.intervalIntegrable a b) 0))
  have hG_deriv : ∀ t : ℝ, HasDerivAt G (B * g t) t := fun t ↦
    ((hg_cont.integral_hasStrictDerivAt 0 t).hasDerivAt.const_mul B).const_add A
  have hφ_le_G : ∀ t ∈ Icc 0 T, φ t ≤ G t := by
    intro t ht; refine (hφ_le t ht).trans_eq ?_
    simp only [G, intervalIntegral.integral_of_le ht.1]; congr 2
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by simp [g, max_eq_left hs.1.le]
  have hG_le : G T ≤ gronwallBound A B 0 (T - 0) := by
    refine le_gronwallBound_of_liminf_deriv_right_le hG_cont.continuousOn
      (f' := fun x ↦ B * g x) ?_ (by simp [G]) ?_ T ⟨hT, le_rfl⟩
    · intro x _ r hr
      have hlim := hasDerivWithinAt_iff_tendsto_slope.mp
        ((hG_deriv x).hasDerivWithinAt (s := Ioi x))
      rw [Set.sdiff_singleton_eq_self (lt_irrefl x)] at hlim
      exact (hlim.eventually (gt_mem_nhds hr)).frequently
    · intro x hx; rw [show g x = φ x by simp [g, max_eq_left hx.1], add_zero]
      exact mul_le_mul_of_nonneg_left (hφ_le_G x ⟨hx.1, hx.2.le⟩) hB
  rw [sub_zero, gronwallBound_ε0] at hG_le
  exact (hφ_le_G T ⟨hT, le_rfl⟩).trans hG_le

private lemma setIntegral_Ioi_eq_finset_sum_dyadic {α : ℝ} {f : ℝ → Measure ℝ}
    (hf : IsWeakSolution (dyadicCriticalKernel α) f) (hf0 : f 0 = Measure.dirac 1)
    {s : ℝ} (hs : 0 ≤ s) (N : ℕ) {H : ℝ → ℝ}
    (hH_zero : ∀ k : ℕ, N + 1 ≤ k → H ((2 : ℝ) ^ k) = 0) :
    ∫ x in Ioi 0, H x ∂(f s) =
      ∑ k ∈ Finset.range (N + 1), H ((2 : ℝ) ^ k) * dyadicMass f k s := by
  let g : ℝ → ℝ := fun x ↦ ∑ k ∈ Finset.range (N + 1),
    Set.indicator {(2 : ℝ) ^ k} (fun _ ↦ H ((2 : ℝ) ^ k)) x
  have hae : H =ᵐ[(f s).restrict (Ioi 0)] g := by
    filter_upwards [ae_mem_range_dyadic_of_weakSolution hf hf0 hs] with x hx
    rcases hx with ⟨k, rfl⟩
    by_cases hk : k ∈ Finset.range (N + 1)
    · symm; simp only [g]; rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk
        simp [show (2 : ℝ) ^ k ≠ (2 : ℝ) ^ j from fun h ↦ hjk (dyadic_pow_injective h.symm)]
      · intro hk'; exact absurd hk hk'
    · rw [hH_zero k (Nat.not_lt.mp (Finset.mem_range.not.mp hk))]
      symm; simp only [g]; refine Finset.sum_eq_zero fun j hj ↦ ?_
      simp [show (2 : ℝ) ^ k ≠ (2 : ℝ) ^ j from fun h ↦ hk (dyadic_pow_injective h ▸ hj)]
  rw [integral_congr_ae hae]
  have hsum_int : ∀ S : Finset ℕ,
      IntegrableOn (fun x ↦ ∑ k ∈ S, Set.indicator {(2 : ℝ) ^ k} (fun _ ↦ H ((2 : ℝ) ^ k)) x)
        (Ioi 0) (f s) ∧
      ∫ x in Ioi 0, (∑ k ∈ S, Set.indicator {(2 : ℝ) ^ k} (fun _ ↦ H ((2 : ℝ) ^ k)) x) ∂(f s) =
        ∑ k ∈ S, H ((2 : ℝ) ^ k) * dyadicMass f k s := by
    intro S; induction S using Finset.induction_on with
    | empty => refine ⟨?_, by simp⟩; simp
    | insert a S ha ih =>
      have ha_int : IntegrableOn
          (Set.indicator {(2 : ℝ) ^ a} (fun _ ↦ H ((2 : ℝ) ^ a))) (Ioi 0) (f s) :=
        integrableOn_singleton_indicator (f s) (dyadic_pow_mem_Ioi a)
          (measure_singleton_pow_two_lt_top hf hf0 a hs) _
      refine ⟨?_, ?_⟩
      · simp only [Finset.sum_insert ha]; exact ha_int.add ih.1
      · simp only [Finset.sum_insert ha]
        rw [integral_add ha_int ih.1,
          setIntegral_singleton_indicator (f s) (dyadic_pow_mem_Ioi a) _, dyadicMass_apply, ih.2]
  exact (hsum_int (Finset.range (N + 1))).2

/-- Proposition `log1` (ii), Step 4: for $\alpha \in [0, 2]$, any weak solution $(f_t)_{t \ge 0}$
with kernel `dyadicCriticalKernel α` starting from $f_0 = \delta_1$ satisfies
$$\int_{(0, \infty)} x \log(e + x)\,f_t(dx) \le A e^{B t} \qquad \text{for all } t \ge 0,$$
with $A = \log(e + 1)$ and $B = (\log 2)\,\log^{\alpha - 1}(e + 1)$. -/
theorem dyadicCritical_integral_mul_log_le {α : ℝ} {f : ℝ → Measure ℝ}
    (hα0 : 0 ≤ α) (hα2 : α ≤ 2)
    (hf : IsWeakSolution (dyadicCriticalKernel α) f) (hf0 : f 0 = Measure.dirac 1)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫⁻ x in Ioi 0, ENNReal.ofReal (x * Real.log (Real.exp 1 + x)) ∂(f t) ≤
      ENNReal.ofReal (Real.log (Real.exp 1 + 1) *
        Real.exp (Real.log 2 * (Real.log (Real.exp 1 + 1)) ^ (α - 1) * t)) := by
  have _ := hα0
  have hK := isMeasurableSymmKernel_dyadicCriticalKernel α
  have hm0 : moment 1 (f 0) < ⊤ := by rw [hf0, moment_one_dirac_one]; exact ENNReal.one_lt_top
  let A : ℝ := Real.log (Real.exp 1 + 1)
  let B : ℝ := Real.log 2 * (Real.log (Real.exp 1 + 1)) ^ (α - 1)
  have hA_pos : 0 < A := log_exp_one_add_pos_of_nonneg zero_le_one
  have hA_ge1 : 1 ≤ A := one_le_log_exp_one_add_of_nonneg zero_le_one
  have hB_nn : 0 ≤ B := mul_nonneg (Real.log_nonneg one_le_two) (Real.rpow_nonneg hA_pos.le _)
  have htrunc_le : ∀ (N : ℕ) {u : ℝ}, 0 ≤ u →
      ∫⁻ x in Ioi 0, ENNReal.ofReal (truncLogTest N x) ∂(f u) ≤
        ENNReal.ofReal (A * Real.exp (B * u)) := by
    intro N u hu
    let a : ℝ := (N : ℝ) + 1
    let ψ : ℝ → ℝ := truncLogTest N
    have hψ := isBoundedNonnegTestFun_truncLogTest N
    have h1_mem : (1 : ℝ) ∈ Ioc 0 a := ⟨zero_lt_one, by simp [a]⟩
    have h1_not_notMem : ¬ (1 : ℝ) ∉ Ioi (0 : ℝ) := not_not.mpr (mem_Ioi.mpr zero_lt_one)
    have hψ0_lint : ∫⁻ x in Ioi 0, ENNReal.ofReal (ψ x) ∂(f 0) = ENNReal.ofReal A := by
      rw [hf0, setLIntegral_dirac, ite_eq_left_iff.mpr fun h ↦ absurd h h1_not_notMem]
      simp [ψ, truncLogTest, a, h1_mem, A]
    have hψ0_fin : ∫⁻ x in Ioi 0, ENNReal.ofReal (ψ x) ∂(f 0) < ⊤ := by
      rw [hψ0_lint]; exact ENNReal.ofReal_lt_top
    have hψ0_int : ∫ x in Ioi 0, ψ x ∂(f 0) = A := by
      rw [hf0, setIntegral_dirac, ite_eq_left_iff.mpr fun h ↦ absurd h h1_not_notMem]
      simp [ψ, truncLogTest, a, h1_mem, A]
    have hgt_a_of_ge : ∀ k : ℕ, N + 1 ≤ k → a < (2 : ℝ) ^ k := fun k hk ↦
      (by have : (N + 1 : ℝ) < (2 : ℝ) ^ (N + 1) := by exact_mod_cast Nat.lt_two_pow_self
          simpa [a] using this : a < (2 : ℝ) ^ (N + 1)).trans_le (pow_le_pow_right₀ one_le_two hk)
    let Φ : ℝ → ℝ := fun s ↦ ∫ x in Ioi 0, ψ x ∂(f s)
    have hΦ_cont : ContinuousOn Φ (Ici 0) :=
      hf.continuousOn_integral_of_moment_one_lt_top hK hm0 hψ hψ0_fin
    have hΦ_eval :
        ∀ s ≥ 0, Φ s = ∑ k ∈ Finset.range (N + 1), ψ ((2 : ℝ) ^ k) * dyadicMass f k s := by
      intro s hs; refine setIntegral_Ioi_eq_finset_sum_dyadic hf hf0 hs N fun k hk ↦ ?_
      simp [ψ, truncLogTest, a,
        show (2 : ℝ) ^ k ∉ Ioc 0 a from fun h ↦ not_lt_of_ge h.2 (hgt_a_of_ge k hk)]
    have hΦ_gronwall : ∀ r ∈ Icc 0 u, Φ r ≤ A + B * ∫ s in Ioc 0 r, Φ s := by
      intro r hr
      have hwe := hf.integral_eq hψ hψ0_fin hr.1
      change Φ r = Φ 0 + (1 / 2 : ℝ) * ∫ s in Ioc 0 r,
        ∫ x in Ioi 0, ∫ y in Ioi 0, testDiff ψ x y * dyadicCriticalKernel α x y ∂(f s) ∂(f s) at hwe
      rw [hwe, show Φ 0 = A from hψ0_int]; refine add_le_add_right ?_ A
      rw [← integral_const_mul, ← integral_const_mul]
      refine setIntegral_mono_on
        ((hf.integrableOn_collision_of_moment_one_lt_top hK hm0 hψ hr.1).const_mul (1 / 2))
        (((hΦ_cont.mono fun x hx ↦ (mem_Icc.mp hx).1).integrableOn_Icc.mono_set
          Ioc_subset_Icc_self).const_mul B)
        measurableSet_Ioc fun s hs ↦ ?_
      have hs0 : 0 ≤ s := hs.1.le
      have hdouble_eq : ∫ x in Ioi 0, ∫ y in Ioi 0,
          testDiff ψ x y * dyadicCriticalKernel α x y ∂(f s) ∂(f s) =
          ∑ k ∈ Finset.range (N + 1),
            testDiff ψ ((2 : ℝ) ^ k) ((2 : ℝ) ^ k) *
              dyadicCriticalKernel α ((2 : ℝ) ^ k) ((2 : ℝ) ^ k) * (dyadicMass f k s) ^ 2 := by
        rw [setIntegral_Ioi_eq_finset_sum_dyadic hf hf0 hs0 N
          (H := fun x ↦ ∫ y in Ioi 0, testDiff ψ x y * dyadicCriticalKernel α x y ∂(f s))
          fun k hk ↦ by
            rw [inner_dyadic_collision_integral hf hf0 ψ k hs0]
            have hgt := hgt_a_of_ge k hk; have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
            have hnot1 : (2 : ℝ) ^ k ∉ Ioc 0 a := fun h ↦ not_lt_of_ge (mem_Ioc.mp h).2 hgt
            have hnot2 : (2 : ℝ) ^ k + (2 : ℝ) ^ k ∉ Ioc 0 a := fun h ↦
              not_lt_of_ge (mem_Ioc.mp h).2 (by linarith)
            simp only [ψ, truncLogTest, a, testDiff_apply,
              indicator_of_notMem hnot1, indicator_of_notMem hnot2, sub_self, zero_mul]]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [inner_dyadic_collision_integral hf hf0 ψ k hs0]; ring
      rw [hdouble_eq, hΦ_eval s hs0, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hx_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have hm_nn : 0 ≤ dyadicMass f k s := dyadicMass_nonneg f k s
      have hK_mul_m : dyadicCriticalKernel α ((2 : ℝ) ^ k) ((2 : ℝ) ^ k) * dyadicMass f k s ≤
          (Real.log (Real.exp 1 + 1)) ^ (α - 1) * Real.log (Real.exp 1 + (2 : ℝ) ^ k) := by
        have hlogk := log_exp_one_add_pos_of_nonneg hx_pos.le
        have hlog1_le_k : A ≤ Real.log (Real.exp 1 + (2 : ℝ) ^ k) :=
          Real.log_le_log (zero_lt_one.trans (one_lt_exp_one_add_of_nonneg zero_le_one))
            (by linarith [one_le_pow₀ (one_le_two : (1 : ℝ) ≤ 2) (n := k)])
        have hK_le : dyadicCriticalKernel α ((2 : ℝ) ^ k) ((2 : ℝ) ^ k) ≤
            (2 : ℝ) ^ k * (Real.log (Real.exp 1 + (2 : ℝ) ^ k)) ^ α := by
          rw [dyadicCriticalKernel_pow_two_self]
          have := mul_nonneg hx_pos.le (Real.rpow_nonneg hlogk.le α); linarith
        have hpow_ne : ((2 : ℝ) ^ k * (Real.log (Real.exp 1 + (2 : ℝ) ^ k)) ^ (α / 2)) ≠ 0 := by
          have := Real.rpow_pos_of_pos hlogk (α / 2); positivity
        calc dyadicCriticalKernel α ((2 : ℝ) ^ k) ((2 : ℝ) ^ k) * dyadicMass f k s
            ≤ ((2 : ℝ) ^ k * (Real.log (Real.exp 1 + (2 : ℝ) ^ k)) ^ α) *
                ((Real.log (Real.exp 1 + 1)) ^ (α / 2) /
                  ((2 : ℝ) ^ k * (Real.log (Real.exp 1 + (2 : ℝ) ^ k)) ^ (α / 2))) :=
              mul_le_mul hK_le (dyadicCritical_dyadicMass_le hf hf0 k hs0) hm_nn
                (mul_nonneg hx_pos.le (Real.rpow_nonneg hlogk.le α))
          _ = A ^ (α / 2) * (Real.log (Real.exp 1 + (2 : ℝ) ^ k)) ^ (α / 2) := by
              rw [show (Real.log (Real.exp 1 + (2 : ℝ) ^ k)) ^ α =
                (Real.log (Real.exp 1 + (2 : ℝ) ^ k)) ^ (α / 2) *
                  (Real.log (Real.exp 1 + (2 : ℝ) ^ k)) ^ (α / 2) by
                rw [← Real.rpow_add hlogk]; congr 1; ring]; simp only [A]; field_simp [hpow_ne]
          _ ≤ A ^ (α - 1) * Real.log (Real.exp 1 + (2 : ℝ) ^ k) :=
              rpow_half_mul_rpow_half_le hα2 hA_ge1 hlog1_le_k
      have hind_eq : (Ioc 0 a).indicator (fun u ↦ u * Real.log 2) ((2 : ℝ) ^ k) *
          Real.log (Real.exp 1 + (2 : ℝ) ^ k) = Real.log 2 * ψ ((2 : ℝ) ^ k) := by
        by_cases hmem : (2 : ℝ) ^ k ∈ Ioc 0 a <;> simp [ψ, truncLogTest, a, hmem]; ring
      have hhalf : (1 / 2 : ℝ) * (Ioc 0 a).indicator (fun u ↦ 2 * u * Real.log 2) ((2 : ℝ) ^ k) =
          (Ioc 0 a).indicator (fun u ↦ u * Real.log 2) ((2 : ℝ) ^ k) := by
        by_cases hmem : (2 : ℝ) ^ k ∈ Ioc 0 a <;> simp [hmem]; ring
      calc (1 / 2) * (testDiff ψ ((2 : ℝ) ^ k) ((2 : ℝ) ^ k) *
              dyadicCriticalKernel α ((2 : ℝ) ^ k) ((2 : ℝ) ^ k) * (dyadicMass f k s) ^ 2)
          ≤ (1 / 2) * ((Ioc 0 a).indicator (fun u ↦ 2 * u * Real.log 2) ((2 : ℝ) ^ k) *
              dyadicCriticalKernel α ((2 : ℝ) ^ k) ((2 : ℝ) ^ k) * (dyadicMass f k s) ^ 2) := by
            have := testDiff_truncLogTest_self_le N hx_pos
            have := hK.nonneg hx_pos hx_pos; gcongr
        _ = ((Ioc 0 a).indicator (fun u ↦ u * Real.log 2) ((2 : ℝ) ^ k) *
              (dyadicCriticalKernel α ((2 : ℝ) ^ k) ((2 : ℝ) ^ k) * dyadicMass f k s)) *
              dyadicMass f k s := by
            rw [show (1 / 2) * ((Ioc 0 a).indicator (fun u ↦ 2 * u * Real.log 2) ((2 : ℝ) ^ k) *
              dyadicCriticalKernel α ((2 : ℝ) ^ k) ((2 : ℝ) ^ k) * (dyadicMass f k s) ^ 2) =
              ((1 / 2) * (Ioc 0 a).indicator (fun u ↦ 2 * u * Real.log 2) ((2 : ℝ) ^ k)) *
              (dyadicCriticalKernel α ((2 : ℝ) ^ k) ((2 : ℝ) ^ k) * dyadicMass f k s) *
              dyadicMass f k s by ring, hhalf]
        _ ≤ ((Ioc 0 a).indicator (fun u ↦ u * Real.log 2) ((2 : ℝ) ^ k) *
              ((Real.log (Real.exp 1 + 1)) ^ (α - 1) * Real.log (Real.exp 1 + (2 : ℝ) ^ k))) *
              dyadicMass f k s :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK_mul_m (indicator_nonneg
              (fun y hy ↦ mul_nonneg (mem_Ioc.mp hy).1.le (Real.log_nonneg one_le_two)) _)) hm_nn
        _ = B * (ψ ((2 : ℝ) ^ k) * dyadicMass f k s) := by
            rw [show (Ioc 0 a).indicator (fun u ↦ u * Real.log 2) ((2 : ℝ) ^ k) *
              ((Real.log (Real.exp 1 + 1)) ^ (α - 1) * Real.log (Real.exp 1 + (2 : ℝ) ^ k)) =
              (Real.log (Real.exp 1 + 1)) ^ (α - 1) *
                ((Ioc 0 a).indicator (fun u ↦ u * Real.log 2) ((2 : ℝ) ^ k) *
                  Real.log (Real.exp 1 + (2 : ℝ) ^ k)) by ring, hind_eq]; simp only [B]; ring
    rw [show ∫⁻ x in Ioi 0, ENNReal.ofReal (ψ x) ∂(f u) = ENNReal.ofReal (Φ u) by
      rw [show Φ u = ∫ x in Ioi 0, ψ x ∂(f u) from rfl,
        integral_eq_lintegral_of_nonneg_ae
          ((ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ hψ.nonneg hx)
          (hψ.measurable_indicator.stronglyMeasurable.aestronglyMeasurable.congr
            (indicator_ae_eq_restrict measurableSet_Ioi.nullMeasurableSet)),
        ENNReal.ofReal_toReal (hf.lintegral_lt_top hψ hψ0_fin hu).ne]]
    exact ENNReal.ofReal_le_ofReal (linear_gronwall_le hB_nn hu hΦ_cont hΦ_gronwall)
  have hsup : ∫⁻ x in Ioi 0, ENNReal.ofReal (x * Real.log (Real.exp 1 + x)) ∂(f t) =
      ⨆ N : ℕ, ∫⁻ x in Ioi 0, ENNReal.ofReal (truncLogTest N x) ∂(f t) := by
    rw [← lintegral_iSup]
    · refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      refine le_antisymm ?_ (iSup_le fun N ↦ ENNReal.ofReal_le_ofReal ?_)
      · obtain ⟨N, hN⟩ := exists_nat_ge x
        have hmem : x ∈ Ioc 0 ((N : ℝ) + 1) := ⟨hx, by linarith⟩
        exact (indicator_of_mem hmem _ : truncLogTest N x = _) ▸
          le_iSup (fun M : ℕ ↦ ENNReal.ofReal (truncLogTest M x)) N
      · by_cases hmem : x ∈ Ioc 0 ((N : ℝ) + 1)
        · simp [truncLogTest, hmem]
        · simp [truncLogTest, hmem, mul_nonneg hx.le (log_exp_one_add_pos_of_nonneg hx.le).le]
    · exact fun N ↦ ((measurable_id.mul (measurable_const.add measurable_id).log).indicator
        measurableSet_Ioc).ennreal_ofReal
    · intro i j hij x; refine ENNReal.ofReal_le_ofReal ?_
      by_cases hmem : x ∈ Ioc 0 ((i : ℝ) + 1)
      · have hmem' : x ∈ Ioc 0 ((j : ℝ) + 1) :=
          ⟨hmem.1, by linarith [hmem.2, show (i : ℝ) ≤ j from Nat.cast_le.mpr hij]⟩
        simp [truncLogTest, hmem, hmem']
      · simp only [truncLogTest, indicator_of_notMem hmem]
        by_cases hmem' : x ∈ Ioc 0 ((j : ℝ) + 1)
        · simp [hmem', mul_nonneg hmem'.1.le (log_exp_one_add_pos_of_nonneg hmem'.1.le).le]
        · simp [hmem']
  rw [hsup]; exact iSup_le fun N ↦ htrunc_le N ht

end LogMomentBound

/-! ### Section 7: Proposition `log1` (ii) — Step 5: Non-Gelation for $\alpha \in [0, 2]$ -/

section NonGelationSubcritical

private lemma min_mul_dyadicCriticalKernel_le {α x y : ℝ}
    (hα2 : α ≤ 2) (hx : 0 < x) (hy : 0 < y) :
    min x y * dyadicCriticalKernel α x y ≤
      (x * Real.log (Real.exp 1 + x)) * (y * Real.log (Real.exp 1 + y)) := by
  let m := min x y
  have hm_pos : 0 < m := lt_min hx hy
  have hdiv_le : m / max x y ≤ 1 := (div_le_one (hx.trans_le (le_max_left x y))).mpr min_le_max
  have hband_le : max (m / max x y - 1 / 2) 0 ≤ 1 := max_le (by linarith) zero_le_one
  have hlog_m_pos : 0 < Real.log (Real.exp 1 + m) := log_exp_one_add_pos_of_nonneg hm_pos.le
  have hK_le : dyadicCriticalKernel α x y ≤ m * (Real.log (Real.exp 1 + m)) ^ α := by
    rw [dyadicCriticalKernel_apply]
    simpa [m] using mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hband_le hm_pos.le)
      (Real.rpow_nonneg hlog_m_pos.le α)
  have hpow_le : (Real.log (Real.exp 1 + m)) ^ α ≤ (Real.log (Real.exp 1 + m)) ^ 2 :=
    (Real.rpow_le_rpow_of_exponent_le (one_le_log_exp_one_add_of_nonneg hm_pos.le) hα2).trans_eq
      (Real.rpow_two _)
  have hlog_mx : m * Real.log (Real.exp 1 + m) ≤ x * Real.log (Real.exp 1 + x) :=
    mul_le_mul (min_le_left x y) (Real.log_le_log
      (zero_lt_one.trans (one_lt_exp_one_add_of_nonneg hm_pos.le)) (by linarith [min_le_left x y]))
      hlog_m_pos.le hx.le
  have hlog_my : m * Real.log (Real.exp 1 + m) ≤ y * Real.log (Real.exp 1 + y) :=
    mul_le_mul (min_le_right x y) (Real.log_le_log
      (zero_lt_one.trans (one_lt_exp_one_add_of_nonneg hm_pos.le)) (by linarith [min_le_right x y]))
      hlog_m_pos.le hy.le
  calc m * dyadicCriticalKernel α x y
      ≤ m * (m * (Real.log (Real.exp 1 + m)) ^ α) := mul_le_mul_of_nonneg_left hK_le hm_pos.le
    _ = m ^ 2 * (Real.log (Real.exp 1 + m)) ^ α := by ring
    _ ≤ m ^ 2 * (Real.log (Real.exp 1 + m)) ^ 2 := mul_le_mul_of_nonneg_left hpow_le (sq_nonneg m)
    _ = (m * Real.log (Real.exp 1 + m)) * (m * Real.log (Real.exp 1 + m)) := by ring
    _ ≤ (x * Real.log (Real.exp 1 + x)) * (y * Real.log (Real.exp 1 + y)) :=
        mul_le_mul hlog_mx hlog_my (mul_nonneg hm_pos.le hlog_m_pos.le)
          (mul_nonneg hx.le (log_exp_one_add_pos_of_nonneg hx.le).le)

/-- Proposition `log1` (ii) on $[0, 2]$: if $0 \le \alpha \le 2$, then any weak solution
$(f_t)_{t \ge 0}$ with kernel `dyadicCriticalKernel α` starting from $f_0 = \delta_1$ is
non-gelling (`¬ IsGelling f`). -/
theorem not_isGelling_dyadicCriticalKernel_of_le_two {α : ℝ} {f : ℝ → Measure ℝ}
    (hα0 : 0 ≤ α) (hα2 : α ≤ 2)
    (hf : IsWeakSolution (dyadicCriticalKernel α) f) (hf0 : f 0 = Measure.dirac 1) :
    ¬ IsGelling f := by
  have hm0 : moment 1 (f 0) < ⊤ := by rw [hf0, moment_one_dirac_one]; exact ENNReal.one_lt_top
  refine hf.not_isGelling_of_forall_lintegral_min_mul_lt_top
    (isMeasurableSymmKernel_dyadicCriticalKernel α) hm0 fun t ht ↦ ?_
  let A : ℝ := Real.log (Real.exp 1 + 1)
  let B : ℝ := Real.log 2 * (Real.log (Real.exp 1 + 1)) ^ (α - 1)
  have hA_pos : 0 < A := log_exp_one_add_pos_of_nonneg zero_le_one
  have hB_nn : 0 ≤ B := mul_nonneg (Real.log_nonneg one_le_two) (Real.rpow_nonneg hA_pos.le _)
  let C : ℝ≥0∞ := (ENNReal.ofReal (A * Real.exp (B * t))) ^ 2
  calc ∫⁻ s in Ioc 0 t, ∫⁻ x in Ioi 0, ∫⁻ y in Ioi 0,
        ENNReal.ofReal (min x y * dyadicCriticalKernel α x y) ∂(f s) ∂(f s)
      ≤ ∫⁻ s in Ioc 0 t, C := by
        refine setLIntegral_mono' measurableSet_Ioc fun s hs ↦ ?_
        have hstep4 : ∫⁻ x in Ioi 0, ENNReal.ofReal (x * Real.log (Real.exp 1 + x)) ∂(f s) ≤
            ENNReal.ofReal (A * Real.exp (B * t)) :=
          (dyadicCritical_integral_mul_log_le hα0 hα2 hf hf0 hs.1.le).trans
            (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hB_nn)) hA_pos.le))
        calc ∫⁻ x in Ioi 0, ∫⁻ y in Ioi 0,
              ENNReal.ofReal (min x y * dyadicCriticalKernel α x y) ∂(f s) ∂(f s)
            ≤ ∫⁻ x in Ioi 0, ∫⁻ y in Ioi 0,
                ENNReal.ofReal (x * Real.log (Real.exp 1 + x)) *
                  ENNReal.ofReal (y * Real.log (Real.exp 1 + y)) ∂(f s) ∂(f s) := by
              refine setLIntegral_mono' measurableSet_Ioi fun x hx ↦ ?_
              refine setLIntegral_mono' measurableSet_Ioi fun y hy ↦ ?_
              rw [← ENNReal.ofReal_mul (mul_nonneg hx.le (log_exp_one_add_pos_of_nonneg hx.le).le)]
              exact ENNReal.ofReal_le_ofReal (min_mul_dyadicCriticalKernel_le hα2 hx hy)
          _ = (∫⁻ x in Ioi 0, ENNReal.ofReal (x * Real.log (Real.exp 1 + x)) ∂(f s)) *
                (∫⁻ y in Ioi 0, ENNReal.ofReal (y * Real.log (Real.exp 1 + y)) ∂(f s)) := by
              simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              rw [lintegral_mul_const' _ _ (hstep4.trans_lt ENNReal.ofReal_lt_top).ne]
          _ ≤ ENNReal.ofReal (A * Real.exp (B * t)) * ENNReal.ofReal (A * Real.exp (B * t)) :=
              mul_le_mul' hstep4 hstep4
          _ = C := by simp [C, sq]
    _ = C * volume (Ioc (0 : ℝ) t) := setLIntegral_const (Ioc 0 t) C
    _ < ⊤ :=
        ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) (by simp [Real.volume_Ioc])

/-- Proposition `log1` (ii): if $\alpha \in (0, 2]$, then any weak solution $(f_t)_{t \ge 0}$
with kernel `dyadicCriticalKernel α` starting from $f_0 = \delta_1$ is non-gelling
(`¬ IsGelling f`). -/
theorem not_isGelling_dyadicCriticalKernel_of_mem_Ioc {α : ℝ} {f : ℝ → Measure ℝ}
    (hα : α ∈ Ioc 0 2)
    (hf : IsWeakSolution (dyadicCriticalKernel α) f) (hf0 : f 0 = Measure.dirac 1) :
    ¬ IsGelling f :=
  not_isGelling_dyadicCriticalKernel_of_le_two hα.1.le hα.2 hf hf0

end NonGelationSubcritical

end Papers.arxiv_2501_03867
