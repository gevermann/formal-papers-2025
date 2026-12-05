module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Franco, J. J. L. Velázquez, "Critical
   lack of equilibrium in stochastic kinetic proofreading", arXiv:2508.19983,
   https://arxiv.org/abs/2508.19983. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_19983.HalfLineContourShift

import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Exact Evaluation of the Particular Component $\ell_k(t)$

This module evaluates the Bromwich inversion integral $\ell_k(t)$ of the rational component
`halfLaplaceEll` across all three regimes of $\Delta$ relative to $\Delta_c$: subcritical
($z_A \ne z_S$ and resonant $z_A = z_S$), critical ($\Delta = \Delta_c$, double pole $z_A = 0$),
and supercritical ($\Delta > \Delta_c$ with $0 < \delta < z_A$).

## Main declarations

- `Papers.arxiv_2508_19983.bromwichHalfPlaneReal_halfLaplaceEll_subcrit_ne`: $\Delta < \Delta_c$,
  $z_A \ne z_S$.
- `Papers.arxiv_2508_19983.bromwichHalfPlaneReal_halfLaplaceEll_subcrit_eq`: $\Delta < \Delta_c$,
  resonant double pole $z_A = z_S$.
- `Papers.arxiv_2508_19983.bromwichHalfPlaneReal_halfLaplaceEll_crit`: $\Delta = \Delta_c$,
  double pole $z_A = 0$ giving linear growth $e^{-k E} \overline{n}_S t$.
- `Papers.arxiv_2508_19983.bromwichHalfPlaneReal_halfLaplaceEll_supercrit`: $\Delta > \Delta_c$,
  $0 < \delta < z_A$, picking up only the poles at $0$ and $z_S$.

## Source correspondence

In `main.tex` (`arXiv:2508.19983`), Section 5 (lines 1344–1354,
1508–1518, 1662–1670).

## Formalization Notes

In `main.tex` (line 1348 and `\eqref{lk}` at line 1513), the $e^{z_S t}$ term of $\ell_k(t)$
omits the factor $(z_S + e^\sigma)$ in the residue $\mathrm{Res}_{z=z_S} \hat{n}_S(z) =
\frac{z_S + e^\sigma}{z_S}$ and omits the $z_A = z_S$ double-pole case (when $\Delta < 0$), and
line 1664 omits the linear $t$-growth of $\ell_k(t)$ at the double pole $z_A = 0$ when
$\Delta = \Delta_c$; the exact formulas proved here cover all cases cleanly.
-/

public section

open Complex Filter MeasureTheory Set Topology

namespace Papers.arxiv_2508_19983

section EllEvaluation

private lemma integrableOn_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-a * t)) (Ioi 0) :=
  exp_neg_integrableOn_Ioi 0 ha

private lemma integral_Ioi_exp_neg_mul_eq {a : ℝ} (ha : 0 < a) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-a * t)) = a⁻¹ := by
  have hint := integrableOn_exp_neg_mul_Ioi ha
  have hlim := MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id
  have hderiv : ∀ t : ℝ, HasDerivAt (fun u : ℝ ↦ (-a)⁻¹ * Real.exp (-a * u))
      (Real.exp (-a * t)) t := fun t ↦ by
    have h1 := ((hasDerivAt_id t).const_mul (-a)).exp
    have h2 := h1.const_mul (-a)⁻¹
    dsimp only [id_eq] at h2
    have hring : (-a)⁻¹ * (Real.exp (-a * t) * (-a * 1)) = Real.exp (-a * t) := by
      field_simp [ha.ne']
    rwa [hring] at h2
  have hftc : ∀ T : ℝ, (∫ t in (0 : ℝ)..T, Real.exp (-a * t)) =
      (-a)⁻¹ * Real.exp (-a * T) - (-a)⁻¹ := fun T ↦ by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
    simp
  simp_rw [hftc] at hlim
  have htend : Tendsto (fun T : ℝ ↦ (-a)⁻¹ * Real.exp (-a * T) - (-a)⁻¹) atTop (𝓝 (a⁻¹)) := by
    have hexp0 : Tendsto (fun T : ℝ ↦ Real.exp (-a * T)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr ha) tendsto_id)
    simpa [sub_eq_add_neg] using (hexp0.const_mul (-a)⁻¹).sub_const (-a)⁻¹
  exact tendsto_nhds_unique hlim htend

private lemma integrableOn_t_mul_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ ↦ t * Real.exp (-a * t)) (Ioi 0) := by
  have hcont : Continuous fun t : ℝ ↦ t * Real.exp (-a * t) :=
    continuous_id.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have ha2 : 0 < a / 2 := half_pos ha
  have hbd : ∃ M : ℝ, 0 ≤ M ∧
      ∀ t ≥ (0 : ℝ), t * Real.exp (-a * t) ≤ M * Real.exp (-(a / 2) * t) := by
    refine ⟨(a / 2)⁻¹, by positivity, fun t ht ↦ ?_⟩
    have h1 : (a / 2) * t ≤ Real.exp ((a / 2) * t) := by
      linarith [Real.add_one_le_exp ((a / 2) * t)]
    have h2 : t ≤ (a / 2)⁻¹ * Real.exp ((a / 2) * t) := (le_inv_mul_iff₀ ha2).mpr h1
    calc t * Real.exp (-a * t)
        ≤ ((a / 2)⁻¹ * Real.exp ((a / 2) * t)) * Real.exp (-a * t) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = (a / 2)⁻¹ * (Real.exp ((a / 2) * t) * Real.exp (-a * t)) := by ring
      _ = (a / 2)⁻¹ * Real.exp (-(a / 2) * t) := by
          rw [← Real.exp_add]; congr 2; ring
  obtain ⟨M, _, hM⟩ := hbd
  refine ((integrableOn_exp_neg_mul_Ioi ha2).const_mul M).mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 ≤ t := (mem_Ioi.mp ht).le
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht0 (Real.exp_pos _).le)]
  exact hM t ht0

private lemma integral_Ioi_t_mul_exp_neg_mul_eq {a : ℝ} (ha : 0 < a) :
    (∫ t in Ioi (0 : ℝ), t * Real.exp (-a * t)) = a⁻¹ ^ 2 := by
  have hint := integrableOn_t_mul_exp_neg_mul_Ioi ha
  have hlim := MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id
  have hderiv : ∀ t : ℝ, HasDerivAt
      (fun u : ℝ ↦ (-(u / a) - a⁻¹ ^ 2) * Real.exp (-a * u))
      (t * Real.exp (-a * t)) t := fun t ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ -(u / a) - a⁻¹ ^ 2) (-a⁻¹) t := by
      simpa using (((hasDerivAt_id t).div_const a).neg).sub_const (a⁻¹ ^ 2)
    have h2 : HasDerivAt (fun u : ℝ ↦ Real.exp (-a * u)) (-a * Real.exp (-a * t)) t := by
      have := ((hasDerivAt_id t).const_mul (-a)).exp
      simpa [mul_comm] using this
    have h3 := h1.mul h2
    have hring : -a⁻¹ * Real.exp (-a * t) + (-(t / a) - a⁻¹ ^ 2) * (-a * Real.exp (-a * t)) =
        t * Real.exp (-a * t) := by
      field_simp [ha.ne']; ring
    rwa [hring] at h3
  have hftc : ∀ T : ℝ, (∫ t in (0 : ℝ)..T, t * Real.exp (-a * t)) =
      (-(T / a) - a⁻¹ ^ 2) * Real.exp (-a * T) + a⁻¹ ^ 2 := fun T ↦ by
    have hcont : Continuous fun t : ℝ ↦ t * Real.exp (-a * t) :=
      continuous_id.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
      (hcont.intervalIntegrable _ _)]
    simp [sub_eq_add_neg]
  simp_rw [hftc] at hlim
  have htend_zero : Tendsto (fun T : ℝ ↦ (-(T / a) - a⁻¹ ^ 2) * Real.exp (-a * T)) atTop (𝓝 0) := by
    have hlin : Tendsto (fun T : ℝ ↦ Real.exp (-a * T)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr ha) tendsto_id)
    have hT : Tendsto (fun T : ℝ ↦ T * Real.exp (-a * T)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun T : ℝ ↦ ((a / 2)⁻¹) * Real.exp (-(a / 2) * T)) atTop (𝓝 0) := by
        have h' := Real.tendsto_exp_atBot.comp
          (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr (half_pos ha)) tendsto_id)
        simpa using h'.const_mul ((a / 2)⁻¹)
      refine squeeze_zero' ?_ ?_ h0
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
        exact mul_nonneg hT (Real.exp_pos _).le
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
        have h1 : (a / 2) * T ≤ Real.exp ((a / 2) * T) := by
          linarith [Real.add_one_le_exp ((a / 2) * T)]
        have h2 : T ≤ (a / 2)⁻¹ * Real.exp ((a / 2) * T) := (le_inv_mul_iff₀ (half_pos ha)).mpr h1
        calc T * Real.exp (-a * T)
            ≤ ((a / 2)⁻¹ * Real.exp ((a / 2) * T)) * Real.exp (-a * T) :=
              mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
          _ = (a / 2)⁻¹ * Real.exp (-(a / 2) * T) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have heq : (fun T : ℝ ↦ (-(T / a) - a⁻¹ ^ 2) * Real.exp (-a * T)) =
        fun T : ℝ ↦ (-a⁻¹) * (T * Real.exp (-a * T)) - a⁻¹ ^ 2 * Real.exp (-a * T) := by
      ext T; ring
    rw [heq]
    have hsub : Tendsto (fun T : ℝ ↦ (-a⁻¹) * (T * Real.exp (-a * T)) -
        a⁻¹ ^ 2 * Real.exp (-a * T)) atTop (𝓝 (-a⁻¹ * 0 - a⁻¹ ^ 2 * 0)) :=
      (hT.const_mul (-a⁻¹)).sub (hlin.const_mul (a⁻¹ ^ 2))
    simpa only [mul_zero, sub_zero] using hsub
  have htend : Tendsto (fun T : ℝ ↦ (-(T / a) - a⁻¹ ^ 2) * Real.exp (-a * T) + a⁻¹ ^ 2)
      atTop (𝓝 (a⁻¹ ^ 2)) := by
    have hadd := htend_zero.add_const (a⁻¹ ^ 2)
    simpa only [zero_add] using hadd
  exact tendsto_nhds_unique hlim htend

private lemma halfLaplaceEll_ofReal (α E Δ σ : ℝ) (k : ℕ) (r : ℝ) :
    (halfLaplaceEll α E Δ σ k (r : ℂ)).re =
      Real.exp (-(k : ℝ) * E) * (r - halfPoleA α E Δ σ)⁻¹ *
        ((r + Real.exp σ) / (r * (r - halfPoleS E σ))) := by
  rw [halfLaplaceEll_def, halfCoeffA_def, halfLaplaceSFormula_def]
  have heq : Complex.exp (-((k : ℕ) : ℂ) * (E : ℂ)) * ((r : ℂ) - (halfPoleA α E Δ σ : ℂ))⁻¹ *
        (((r : ℂ) + Complex.exp (σ : ℂ)) / ((r : ℂ) * ((r : ℂ) - (halfPoleS E σ : ℂ)))) =
      ((Real.exp (-(k : ℝ) * E) * (r - halfPoleA α E Δ σ)⁻¹ *
        ((r + Real.exp σ) / (r * (r - halfPoleS E σ))) : ℝ) : ℂ) := by
    push_cast [Complex.ofReal_exp]; simp
  rw [heq, Complex.ofReal_re]

private lemma bromwichHalfPlaneReal_eq_of_laplace {F : ℂ → ℂ} {δ : ℝ} {g : ℝ → ℝ}
    (hdec : HasHalfPlaneDecay 0 0 F) (hδ : 0 < δ) (hg_cont : Continuous g)
    (hg_int : IntegrableOn (fun s : ℝ ↦ Real.exp (-(1 * s)) * g s) (Ioi 0))
    (hlap : ∀ r ≥ (1 : ℝ),
      (∫ s in Ioi (0 : ℝ), Real.exp (-(r * s)) * bromwichHalfPlaneReal δ F s) =
        ∫ s in Ioi (0 : ℝ), Real.exp (-(r * s)) * g s)
    {t : ℝ} (ht_pos : 0 < t) :
    bromwichHalfPlaneReal δ F t = g t :=
  eq_of_laplace_eq_of_continuousOn (continuous_bromwichHalfPlaneReal hdec hδ).continuousOn
    hg_cont.continuousOn
    (by simpa using integrableOn_exp_neg_mul_bromwichHalfPlaneReal hdec hδ zero_lt_one)
    hg_int hlap (mem_Ioi.mpr ht_pos)

/-- Exact subcritical evaluation of $\ell_k(t)$ when $z_A \ne z_S$ (all parameters
$\Delta < \Delta_c$, $\delta > 0$, $t \ge 0$). -/
theorem bromwichHalfPlaneReal_halfLaplaceEll_subcrit_ne {α E Δ σ δ t : ℝ} (hα : 0 < α)
    (hE : 0 < E) (hΔ : Δ < critDelta α E σ) (hAS : halfPoleA α E Δ σ ≠ halfPoleS E σ)
    (hδ : 0 < δ) (ht : 0 ≤ t) (k : ℕ) :
    bromwichHalfPlaneReal δ (halfLaplaceEll α E Δ σ k) t =
      Real.exp (-(k : ℝ) * E) * (coeffAZero α E Δ σ * steadySignalFrac E σ +
        Real.exp (halfPoleS E σ * t) *
          ((halfPoleS E σ - halfPoleA α E Δ σ)⁻¹ * ((halfPoleS E σ + Real.exp σ) / halfPoleS E σ)) +
        Real.exp (halfPoleA α E Δ σ * t) *
          ((halfPoleA α E Δ σ + Real.exp σ) /
            (halfPoleA α E Δ σ * (halfPoleA α E Δ σ - halfPoleS E σ)))) := by
  have hzA_neg : halfPoleA α E Δ σ < 0 := (halfPoleA_lt_zero_iff hα hE Δ σ).mpr hΔ
  have hzS_neg : halfPoleS E σ < 0 := halfPoleS_neg hE σ
  have hmax : max 0 (halfPoleA α E Δ σ) = 0 := max_eq_left hzA_neg.le
  have hdec : HasHalfPlaneDecay 0 0 (halfLaplaceEll α E Δ σ k) := by
    simpa [hmax] using hasHalfPlaneDecay_halfLaplaceEll (α := α) hE Δ σ k
  set zA : ℝ := halfPoleA α E Δ σ
  set zS : ℝ := halfPoleS E σ
  set c₀ : ℝ := coeffAZero α E Δ σ * steadySignalFrac E σ
  set cS : ℝ := (zS - zA)⁻¹ * ((zS + Real.exp σ) / zS)
  set cA : ℝ := (zA + Real.exp σ) / (zA * (zA - zS))
  have hss : steadySignalFrac E σ = -Real.exp σ / zS := (neg_exp_div_halfPoleS hE σ).symm
  have hzA_eq : Real.exp σ - α * (Real.exp Δ - 1) * (Real.exp E - 1) = -zA := by
    simp only [zA, halfPoleA_def]; ring
  have hzA0 : zA ≠ 0 := hzA_neg.ne
  have hzS0 : zS ≠ 0 := hzS_neg.ne
  have hc_sum : c₀ + cS + cA = 0 := by
    simp only [c₀, cS, cA, coeffAZero_def]
    rw [hss, hzA_eq]
    have hdiff : zS - zA ≠ 0 := sub_ne_zero.mpr hAS.symm
    have hdiff' : zA - zS ≠ 0 := sub_ne_zero.mpr hAS
    field_simp [hzA0, hzS0, hdiff, hdiff']; ring
  set g : ℝ → ℝ := fun s ↦ Real.exp (-(k : ℝ) * E) *
    (c₀ + Real.exp (zS * s) * cS + Real.exp (zA * s) * cA)
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [bromwichHalfPlaneReal_eq_zero_of_nonpos hdec hδ le_rfl]
    simp only [mul_zero, Real.exp_zero, one_mul]
    have hsum' : c₀ + cS + cA = 0 := hc_sum
    calc (0 : ℝ) = Real.exp (-(k : ℝ) * E) * (c₀ + cS + cA) := by rw [hsum', mul_zero]
      _ = _ := by ring
  · refine bromwichHalfPlaneReal_eq_of_laplace (g := g) hdec hδ (by fun_prop) ?_
      (fun r hr ↦ ?_) ht_pos
    · have h0 : IntegrableOn (fun s : ℝ ↦ (Real.exp (-(k : ℝ) * E) * c₀) * Real.exp (-1 * s))
          (Ioi 0) := (integrableOn_exp_neg_mul_Ioi zero_lt_one).const_mul _
      have hS : IntegrableOn
          (fun s : ℝ ↦ (Real.exp (-(k : ℝ) * E) * cS) * Real.exp (-(1 - zS) * s)) (Ioi 0) :=
        (integrableOn_exp_neg_mul_Ioi (by linarith)).const_mul _
      have hA : IntegrableOn
          (fun s : ℝ ↦ (Real.exp (-(k : ℝ) * E) * cA) * Real.exp (-(1 - zA) * s)) (Ioi 0) :=
        (integrableOn_exp_neg_mul_Ioi (by linarith)).const_mul _
      refine ((h0.add hS).add hA).congr_fun (fun s _ ↦ ?_) measurableSet_Ioi
      dsimp only [Pi.add_apply, g]
      have h0_exp : Real.exp (-(1 * s)) = Real.exp (-1 * s) := by congr 1; ring
      have hs : Real.exp (-1 * s) * Real.exp (zS * s) = Real.exp (-(1 - zS) * s) := by
        rw [← Real.exp_add]; congr 1; ring
      have ha : Real.exp (-1 * s) * Real.exp (zA * s) = Real.exp (-(1 - zA) * s) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [h0_exp, ← hs, ← ha]; ring
    · have hr_pos : 0 < r := zero_lt_one.trans_le hr
      have hrS_pos : 0 < r - zS := by linarith
      have hrA_pos : 0 < r - zA := by linarith
      simp_rw [← neg_mul]
      rw [integral_Ioi_exp_neg_mul_bromwichHalfPlaneReal_eq hdec hδ hr_pos]
      have h0 : IntegrableOn (fun s : ℝ ↦ (Real.exp (-(k : ℝ) * E) * c₀) * Real.exp (-r * s))
          (Ioi 0) := (integrableOn_exp_neg_mul_Ioi hr_pos).const_mul _
      have hS : IntegrableOn
          (fun s : ℝ ↦ (Real.exp (-(k : ℝ) * E) * cS) * Real.exp (-(r - zS) * s)) (Ioi 0) :=
        (integrableOn_exp_neg_mul_Ioi hrS_pos).const_mul _
      have hA : IntegrableOn
          (fun s : ℝ ↦ (Real.exp (-(k : ℝ) * E) * cA) * Real.exp (-(r - zA) * s)) (Ioi 0) :=
        (integrableOn_exp_neg_mul_Ioi hrA_pos).const_mul _
      have hcongr : (fun s : ℝ ↦ Real.exp (-r * s) * g s) = fun s : ℝ ↦
          ((Real.exp (-(k : ℝ) * E) * c₀) * Real.exp (-r * s) +
            (Real.exp (-(k : ℝ) * E) * cS) * Real.exp (-(r - zS) * s)) +
            (Real.exp (-(k : ℝ) * E) * cA) * Real.exp (-(r - zA) * s) := by
        ext s; dsimp only [g]
        have hs : Real.exp (-r * s) * Real.exp (zS * s) = Real.exp (-(r - zS) * s) := by
          rw [← Real.exp_add]; congr 1; ring
        have ha : Real.exp (-r * s) * Real.exp (zA * s) = Real.exp (-(r - zA) * s) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [← hs, ← ha]; ring
      have hint_add1 := integral_add (h0.add hS) hA
      have hint_add2 := integral_add h0 hS
      dsimp only [Pi.add_apply] at hint_add1 hint_add2
      rw [hcongr, hint_add1, hint_add2, integral_const_mul,
        integral_const_mul, integral_const_mul, integral_Ioi_exp_neg_mul_eq hr_pos,
        integral_Ioi_exp_neg_mul_eq hrS_pos, integral_Ioi_exp_neg_mul_eq hrA_pos,
        halfLaplaceEll_ofReal]
      have hAlg : Real.exp (-(k : ℝ) * E) * c₀ * r⁻¹ +
            Real.exp (-(k : ℝ) * E) * cS * (r - zS)⁻¹ +
            Real.exp (-(k : ℝ) * E) * cA * (r - zA)⁻¹ =
          Real.exp (-(k : ℝ) * E) * (r - zA)⁻¹ * ((r + Real.exp σ) / (r * (r - zS))) := by
        simp only [c₀, cS, cA, coeffAZero_def]
        rw [hss, hzA_eq]
        have hdiff : zS - zA ≠ 0 := sub_ne_zero.mpr hAS.symm
        have hdiff' : zA - zS ≠ 0 := sub_ne_zero.mpr hAS
        field_simp [hr_pos.ne', hrS_pos.ne', hrA_pos.ne', hzA0, hzS0, hdiff, hdiff']
        ring
      exact hAlg.symm

/-- Exact subcritical evaluation of $\ell_k(t)$ in the resonant case $z_A = z_S$
($\Delta < \Delta_c$, $\delta > 0$, $t \ge 0$). -/
theorem bromwichHalfPlaneReal_halfLaplaceEll_subcrit_eq {α E Δ σ δ t : ℝ} (hα : 0 < α)
    (hE : 0 < E) (hΔ : Δ < critDelta α E σ) (hAS : halfPoleA α E Δ σ = halfPoleS E σ)
    (hδ : 0 < δ) (ht : 0 ≤ t) (k : ℕ) :
    bromwichHalfPlaneReal δ (halfLaplaceEll α E Δ σ k) t =
      Real.exp (-(k : ℝ) * E) * (coeffAZero α E Δ σ * steadySignalFrac E σ *
          (1 - Real.exp (halfPoleS E σ * t)) +
        ((halfPoleS E σ + Real.exp σ) / halfPoleS E σ) * (t * Real.exp (halfPoleS E σ * t))) := by
  have hzA_neg : halfPoleA α E Δ σ < 0 := (halfPoleA_lt_zero_iff hα hE Δ σ).mpr hΔ
  have hzS_neg : halfPoleS E σ < 0 := halfPoleS_neg hE σ
  have hmax : max 0 (halfPoleA α E Δ σ) = 0 := max_eq_left hzA_neg.le
  have hdec : HasHalfPlaneDecay 0 0 (halfLaplaceEll α E Δ σ k) := by
    simpa [hmax] using hasHalfPlaneDecay_halfLaplaceEll (α := α) hE Δ σ k
  set zS : ℝ := halfPoleS E σ
  have hzS0 : zS ≠ 0 := hzS_neg.ne
  set c₀ : ℝ := coeffAZero α E Δ σ * steadySignalFrac E σ
  set c₁ : ℝ := (zS + Real.exp σ) / zS
  set g : ℝ → ℝ := fun s ↦ Real.exp (-(k : ℝ) * E) *
    (c₀ * (1 - Real.exp (zS * s)) + c₁ * (s * Real.exp (zS * s)))
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [bromwichHalfPlaneReal_eq_zero_of_nonpos hdec hδ le_rfl]
    simp [c₀, c₁, zS]
  · refine bromwichHalfPlaneReal_eq_of_laplace (g := g) hdec hδ (by fun_prop) ?_
      (fun r hr ↦ ?_) ht_pos
    · have h0 : IntegrableOn (fun s : ℝ ↦ (Real.exp (-(k : ℝ) * E) * c₀) * Real.exp (-1 * s))
          (Ioi 0) := (integrableOn_exp_neg_mul_Ioi zero_lt_one).const_mul _
      have hS : IntegrableOn
          (fun s : ℝ ↦ (Real.exp (-(k : ℝ) * E) * (-c₀)) * Real.exp (-(1 - zS) * s)) (Ioi 0) :=
        (integrableOn_exp_neg_mul_Ioi (by linarith)).const_mul _
      have htS : IntegrableOn
          (fun s : ℝ ↦ (Real.exp (-(k : ℝ) * E) * c₁) * (s * Real.exp (-(1 - zS) * s)))
          (Ioi 0) := (integrableOn_t_mul_exp_neg_mul_Ioi (by linarith)).const_mul _
      refine ((h0.add hS).add htS).congr_fun (fun s _ ↦ ?_) measurableSet_Ioi
      dsimp only [Pi.add_apply, g]
      have h0_exp : Real.exp (-(1 * s)) = Real.exp (-1 * s) := by congr 1; ring
      have hs : Real.exp (-1 * s) * Real.exp (zS * s) = Real.exp (-(1 - zS) * s) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [h0_exp, ← hs]; ring
    · have hr_pos : 0 < r := zero_lt_one.trans_le hr
      have hrS_pos : 0 < r - zS := by linarith
      simp_rw [← neg_mul]
      rw [integral_Ioi_exp_neg_mul_bromwichHalfPlaneReal_eq hdec hδ hr_pos]
      have h0 : IntegrableOn (fun s : ℝ ↦ (Real.exp (-(k : ℝ) * E) * c₀) * Real.exp (-r * s))
          (Ioi 0) := (integrableOn_exp_neg_mul_Ioi hr_pos).const_mul _
      have hS : IntegrableOn
          (fun s : ℝ ↦ (Real.exp (-(k : ℝ) * E) * (-c₀)) * Real.exp (-(r - zS) * s)) (Ioi 0) :=
        (integrableOn_exp_neg_mul_Ioi hrS_pos).const_mul _
      have htS : IntegrableOn
          (fun s : ℝ ↦ (Real.exp (-(k : ℝ) * E) * c₁) * (s * Real.exp (-(r - zS) * s)))
          (Ioi 0) := (integrableOn_t_mul_exp_neg_mul_Ioi hrS_pos).const_mul _
      have hcongr : (fun s : ℝ ↦ Real.exp (-r * s) * g s) = fun s : ℝ ↦
          ((Real.exp (-(k : ℝ) * E) * c₀) * Real.exp (-r * s) +
            (Real.exp (-(k : ℝ) * E) * (-c₀)) * Real.exp (-(r - zS) * s)) +
            (Real.exp (-(k : ℝ) * E) * c₁) * (s * Real.exp (-(r - zS) * s)) := by
        ext s; dsimp only [g]
        have hs : Real.exp (-r * s) * Real.exp (zS * s) = Real.exp (-(r - zS) * s) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [← hs]; ring
      have hint_add1 := integral_add (h0.add hS) htS
      have hint_add2 := integral_add h0 hS
      dsimp only [Pi.add_apply] at hint_add1 hint_add2
      rw [hcongr, hint_add1, hint_add2, integral_const_mul,
        integral_const_mul, integral_const_mul, integral_Ioi_exp_neg_mul_eq hr_pos,
        integral_Ioi_exp_neg_mul_eq hrS_pos, integral_Ioi_t_mul_exp_neg_mul_eq hrS_pos,
        halfLaplaceEll_ofReal]
      have hss : steadySignalFrac E σ = -Real.exp σ / zS := (neg_exp_div_halfPoleS hE σ).symm
      have hzS_eq : Real.exp σ - α * (Real.exp Δ - 1) * (Real.exp E - 1) = -zS := by
        have hneg : -(halfPoleA α E Δ σ) = -zS := congrArg Neg.neg hAS
        rw [← hneg, halfPoleA_def]; ring
      have hAlg : Real.exp (-(k : ℝ) * E) * c₀ * r⁻¹ +
            Real.exp (-(k : ℝ) * E) * (-c₀) * (r - zS)⁻¹ +
            Real.exp (-(k : ℝ) * E) * c₁ * (r - zS)⁻¹ ^ 2 =
          Real.exp (-(k : ℝ) * E) * (r - halfPoleA α E Δ σ)⁻¹ *
            ((r + Real.exp σ) / (r * (r - zS))) := by
        rw [hAS]
        simp only [c₀, c₁, coeffAZero_def]
        rw [hss, hzS_eq]
        field_simp [hr_pos.ne', hrS_pos.ne', hzS0]; ring
      exact hAlg.symm

/-- Exact critical evaluation of $\ell_k(t)$ at $\Delta = \Delta_c$ ($z_A = 0$), showing the
double-pole linear growth $e^{-k E} \overline{n}_S t$ ($\delta > 0$, $t \ge 0$). -/
theorem bromwichHalfPlaneReal_halfLaplaceEll_crit {α E Δ σ δ t : ℝ} (hα : 0 < α) (hE : 0 < E)
    (hΔ : Δ = critDelta α E σ) (hδ : 0 < δ) (ht : 0 ≤ t) (k : ℕ) :
    bromwichHalfPlaneReal δ (halfLaplaceEll α E Δ σ k) t =
      Real.exp (-(k : ℝ) * E) * (steadySignalFrac E σ * t +
        ((halfPoleS E σ + Real.exp σ) / halfPoleS E σ ^ 2) *
          (Real.exp (halfPoleS E σ * t) - 1)) := by
  have hzA0 : halfPoleA α E Δ σ = 0 := (halfPoleA_eq_zero_iff hα hE Δ σ).mpr hΔ
  have hzS_neg : halfPoleS E σ < 0 := halfPoleS_neg hE σ
  have hmax : max 0 (halfPoleA α E Δ σ) = 0 := by rw [hzA0, max_self]
  have hdec : HasHalfPlaneDecay 0 0 (halfLaplaceEll α E Δ σ k) := by
    simpa [hmax] using hasHalfPlaneDecay_halfLaplaceEll (α := α) hE Δ σ k
  set zS : ℝ := halfPoleS E σ
  have hzS0 : zS ≠ 0 := hzS_neg.ne
  set c₂ : ℝ := steadySignalFrac E σ
  set cS : ℝ := (zS + Real.exp σ) / zS ^ 2
  set g : ℝ → ℝ := fun s ↦ Real.exp (-(k : ℝ) * E) * (c₂ * s + cS * (Real.exp (zS * s) - 1))
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [bromwichHalfPlaneReal_eq_zero_of_nonpos hdec hδ le_rfl]
    simp [c₂, cS, zS]
  · refine bromwichHalfPlaneReal_eq_of_laplace (g := g) hdec hδ (by fun_prop) ?_
      (fun r hr ↦ ?_) ht_pos
    · have ht0 : IntegrableOn (fun s : ℝ ↦ (Real.exp (-(k : ℝ) * E) * c₂) * (s * Real.exp (-1 * s)))
          (Ioi 0) := (integrableOn_t_mul_exp_neg_mul_Ioi zero_lt_one).const_mul _
      have hS : IntegrableOn
          (fun s : ℝ ↦ (Real.exp (-(k : ℝ) * E) * cS) * Real.exp (-(1 - zS) * s)) (Ioi 0) :=
        (integrableOn_exp_neg_mul_Ioi (by linarith)).const_mul _
      have h1 : IntegrableOn
          (fun s : ℝ ↦ (Real.exp (-(k : ℝ) * E) * (-cS)) * Real.exp (-1 * s)) (Ioi 0) :=
        (integrableOn_exp_neg_mul_Ioi zero_lt_one).const_mul _
      refine ((ht0.add hS).add h1).congr_fun (fun s _ ↦ ?_) measurableSet_Ioi
      dsimp only [Pi.add_apply, g]
      have h0_exp : Real.exp (-(1 * s)) = Real.exp (-1 * s) := by congr 1; ring
      have hs : Real.exp (-1 * s) * Real.exp (zS * s) = Real.exp (-(1 - zS) * s) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [h0_exp, ← hs]; ring
    · have hr_pos : 0 < r := zero_lt_one.trans_le hr
      have hrS_pos : 0 < r - zS := by linarith
      simp_rw [← neg_mul]
      rw [integral_Ioi_exp_neg_mul_bromwichHalfPlaneReal_eq hdec hδ hr_pos]
      have ht0 : IntegrableOn (fun s : ℝ ↦ (Real.exp (-(k : ℝ) * E) * c₂) * (s * Real.exp (-r * s)))
          (Ioi 0) := (integrableOn_t_mul_exp_neg_mul_Ioi hr_pos).const_mul _
      have hS : IntegrableOn
          (fun s : ℝ ↦ (Real.exp (-(k : ℝ) * E) * cS) * Real.exp (-(r - zS) * s)) (Ioi 0) :=
        (integrableOn_exp_neg_mul_Ioi hrS_pos).const_mul _
      have h1 : IntegrableOn
          (fun s : ℝ ↦ (Real.exp (-(k : ℝ) * E) * (-cS)) * Real.exp (-r * s)) (Ioi 0) :=
        (integrableOn_exp_neg_mul_Ioi hr_pos).const_mul _
      have hcongr : (fun s : ℝ ↦ Real.exp (-r * s) * g s) = fun s : ℝ ↦
          ((Real.exp (-(k : ℝ) * E) * c₂) * (s * Real.exp (-r * s)) +
            (Real.exp (-(k : ℝ) * E) * cS) * Real.exp (-(r - zS) * s)) +
            (Real.exp (-(k : ℝ) * E) * (-cS)) * Real.exp (-r * s) := by
        ext s; dsimp only [g]
        have hs : Real.exp (-r * s) * Real.exp (zS * s) = Real.exp (-(r - zS) * s) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [← hs]; ring
      have hint_add1 := integral_add (ht0.add hS) h1
      have hint_add2 := integral_add ht0 hS
      dsimp only [Pi.add_apply] at hint_add1 hint_add2
      rw [hcongr, hint_add1, hint_add2, integral_const_mul,
        integral_const_mul, integral_const_mul, integral_Ioi_t_mul_exp_neg_mul_eq hr_pos,
        integral_Ioi_exp_neg_mul_eq hrS_pos, integral_Ioi_exp_neg_mul_eq hr_pos,
        halfLaplaceEll_ofReal, hzA0, sub_zero]
      have hss : steadySignalFrac E σ = -Real.exp σ / zS := (neg_exp_div_halfPoleS hE σ).symm
      have hAlg : Real.exp (-(k : ℝ) * E) * c₂ * r⁻¹ ^ 2 +
            Real.exp (-(k : ℝ) * E) * cS * (r - zS)⁻¹ +
            Real.exp (-(k : ℝ) * E) * (-cS) * r⁻¹ =
          Real.exp (-(k : ℝ) * E) * r⁻¹ * ((r + Real.exp σ) / (r * (r - zS))) := by
        simp only [c₂, cS]; rw [hss]
        field_simp [hr_pos.ne', hrS_pos.ne', hzS0]; ring
      exact hAlg.symm

private lemma hasHalfPlaneDecay_const_mul_z_sub_inv (C : ℝ) {a : ℝ} (ha : a < 0) :
    HasHalfPlaneDecay 0 0 (fun z : ℂ ↦ (C : ℂ) * (z * (z - (a : ℂ)))⁻¹) := by
  rw [hasHalfPlaneDecay_iff]
  refine ⟨fun z hz ↦ ?_, fun σ₁ hσ₁ ↦ ?_⟩
  · have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
    have hza : z ≠ (a : ℂ) := fun h ↦ by
      have := congrArg Complex.re h; simp at this; linarith [Set.mem_ofPred_eq.mp hz]
    have hne : z * (z - (a : ℂ)) ≠ 0 := mul_ne_zero hz0 (sub_ne_zero.mpr hza)
    exact ((differentiableAt_id.mul (differentiableAt_id.sub (differentiableAt_const _))).inv
      hne).const_mul _ |>.differentiableWithinAt
  · refine ⟨|C| * (1 + σ₁⁻¹) ^ 2, by positivity, fun z hz ↦ ?_⟩
    have hz_pos : 0 < z.re := hσ₁.trans_le hz
    have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz_pos
    have hza : z ≠ (a : ℂ) := fun h ↦ by
      have := congrArg Complex.re h; simp at this; linarith
    have hnorm_a : ‖z‖ ≤ ‖z - (a : ℂ)‖ := by
      have hre : z.re ^ 2 ≤ (z.re - a) ^ 2 := pow_le_pow_left₀ hz_pos.le (by linarith) 2
      have hns : Complex.normSq z ≤ Complex.normSq (z - (a : ℂ)) := by
        simp only [Complex.normSq_apply, sub_re, sub_im, Complex.ofReal_re, Complex.ofReal_im,
          sub_zero]
        linarith
      calc ‖z‖ = Real.sqrt (Complex.normSq z) := Complex.norm_def z
        _ ≤ Real.sqrt (Complex.normSq (z - (a : ℂ))) := Real.sqrt_le_sqrt hns
        _ = ‖z - (a : ℂ)‖ := (Complex.norm_def _).symm
    have h1z : 1 + ‖z‖ ≤ (1 + σ₁⁻¹) * ‖z‖ := by
      have hσz : σ₁ ≤ ‖z‖ := hz.trans (Complex.re_le_norm z)
      have h1 : 1 ≤ σ₁⁻¹ * ‖z‖ := (le_inv_mul_iff₀ hσ₁).mpr (by rw [mul_one]; exact hσz)
      nlinarith [norm_nonneg z]
    have hden_ge : (1 + ‖z‖) ^ 2 ≤ (1 + σ₁⁻¹) ^ 2 * ‖z * (z - (a : ℂ))‖ := by
      calc (1 + ‖z‖) ^ 2 ≤ ((1 + σ₁⁻¹) * ‖z‖) ^ 2 := pow_le_pow_left₀ (by positivity) h1z 2
        _ = (1 + σ₁⁻¹) ^ 2 * (‖z‖ * ‖z‖) := by ring
        _ ≤ (1 + σ₁⁻¹) ^ 2 * (‖z‖ * ‖z - (a : ℂ)‖) := by gcongr
        _ = (1 + σ₁⁻¹) ^ 2 * ‖z * (z - (a : ℂ))‖ := by rw [norm_mul]
    have hden_pos : 0 < ‖z * (z - (a : ℂ))‖ :=
      norm_pos_iff.mpr (mul_ne_zero hz0 (sub_ne_zero.mpr hza))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_inv]
    have hinv : ‖z * (z - (a : ℂ))‖⁻¹ ≤ (1 + σ₁⁻¹) ^ 2 / (1 + ‖z‖) ^ 2 := by
      rw [le_div_iff₀ (by positivity), inv_mul_le_iff₀ hden_pos]
      linarith [hden_ge]
    calc |C| * ‖z * (z - (a : ℂ))‖⁻¹ ≤ |C| * ((1 + σ₁⁻¹) ^ 2 / (1 + ‖z‖) ^ 2) := by gcongr
      _ = |C| * (1 + σ₁⁻¹) ^ 2 / (1 + ‖z‖) ^ 2 := by ring

private lemma bromwichHalfPlaneReal_const_mul_z_sub_inv (C : ℝ) {a : ℝ} (ha : a < 0)
    {δ t : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t) :
    bromwichHalfPlaneReal δ (fun z : ℂ ↦ (C : ℂ) * (z * (z - (a : ℂ)))⁻¹) t =
      (C / a) * (Real.exp (a * t) - 1) := by
  have hdec := hasHalfPlaneDecay_const_mul_z_sub_inv C ha
  set g : ℝ → ℝ := fun s ↦ (C / a) * (Real.exp (a * s) - 1)
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [bromwichHalfPlaneReal_eq_zero_of_nonpos hdec hδ le_rfl]; simp
  · refine bromwichHalfPlaneReal_eq_of_laplace (g := g) hdec hδ (by fun_prop) ?_
      (fun r hr ↦ ?_) ht_pos
    · have ha_int := (integrableOn_exp_neg_mul_Ioi (a := 1 - a) (by linarith)).const_mul (C / a)
      have h1_int := (integrableOn_exp_neg_mul_Ioi zero_lt_one).const_mul (-(C / a))
      refine IntegrableOn.congr_fun (ha_int.add h1_int) (fun s _ ↦ ?_) measurableSet_Ioi
      dsimp only [Pi.add_apply, g]
      have h0_exp : Real.exp (-(1 * s)) = Real.exp (-1 * s) := by congr 1; ring
      have hs : Real.exp (-1 * s) * Real.exp (a * s) = Real.exp (-(1 - a) * s) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [h0_exp, ← hs]; ring
    · have hr_pos : 0 < r := zero_lt_one.trans_le hr
      have hra_pos : 0 < r - a := by linarith
      simp_rw [← neg_mul]
      rw [integral_Ioi_exp_neg_mul_bromwichHalfPlaneReal_eq hdec hδ hr_pos]
      have ha_int := (integrableOn_exp_neg_mul_Ioi hra_pos).const_mul (C / a)
      have h1_int := (integrableOn_exp_neg_mul_Ioi hr_pos).const_mul (-(C / a))
      have hcongr : (fun s : ℝ ↦ Real.exp (-r * s) * g s) = fun s : ℝ ↦
          (C / a) * Real.exp (-(r - a) * s) + (-(C / a)) * Real.exp (-r * s) := by
        ext s; dsimp only [g]
        have hs : Real.exp (-r * s) * Real.exp (a * s) = Real.exp (-(r - a) * s) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [← hs]; ring
      have hint_add := integral_add ha_int h1_int
      rw [hcongr, hint_add, integral_const_mul, integral_const_mul,
        integral_Ioi_exp_neg_mul_eq hra_pos, integral_Ioi_exp_neg_mul_eq hr_pos]
      have hre : (((C : ℂ) * ((r : ℂ) * ((r : ℂ) - (a : ℂ)))⁻¹)).re = C * (r * (r - a))⁻¹ := by
        have : (C : ℂ) * ((r : ℂ) * ((r : ℂ) - (a : ℂ)))⁻¹ =
            ((C * (r * (r - a))⁻¹ : ℝ) : ℂ) := by push_cast; rfl
        rw [this, Complex.ofReal_re]
      rw [hre]
      field_simp [ha.ne, hr_pos.ne', hra_pos.ne']; ring

private lemma verticalIntegrable_cexp_z_sub_inv {r zA t : ℝ} (hr0 : r ≠ 0) (hrA : r ≠ zA) :
    Complex.VerticalIntegrable
      (fun z : ℂ ↦ z⁻¹ * (Complex.exp (z * (t : ℂ)) * (z - (zA : ℂ))⁻¹)) r := by
  have hline : Continuous fun y : ℝ ↦ (r : ℂ) + (y : ℂ) * I := by fun_prop
  have hcont : Continuous fun y : ℝ ↦
      ((r : ℂ) + (y : ℂ) * I)⁻¹ * (Complex.exp (((r : ℂ) + (y : ℂ) * I) * (t : ℂ)) *
        (((r : ℂ) + (y : ℂ) * I) - (zA : ℂ))⁻¹) := by
    refine Continuous.mul ?_ (Continuous.mul ((hline.mul continuous_const).cexp) ?_)
    · refine continuous_iff_continuousAt.mpr fun y ↦ hline.continuousAt.inv₀ fun h ↦ ?_
      have this := congrArg Complex.re h
      have hre : ((r : ℂ) + (y : ℂ) * I).re = r := by simp
      exact hr0 (hre ▸ this)
    · refine continuous_iff_continuousAt.mpr fun y ↦
        (hline.continuousAt.sub continuousAt_const).inv₀ fun h ↦ ?_
      have this := congrArg Complex.re h
      have hre : ((r : ℂ) + (y : ℂ) * I - (zA : ℂ)).re = r - zA := by simp
      exact hrA (sub_eq_zero.mp (hre ▸ this))
  set m : ℝ := min |r| |r - zA|
  have hm_pos : 0 < m := lt_min (abs_pos.mpr hr0) (abs_pos.mpr (sub_ne_zero.mpr hrA))
  set C : ℝ := Real.exp (r * t) * (1 + m⁻¹ ^ 2)
  refine verticalIntegrable_of_continuous_norm_le_div_one_add_sq hcont (C := C) fun y ↦ ?_
  set z : ℂ := (r : ℂ) + (y : ℂ) * I
  have hz_re : z.re = r := by simp [z]
  have hz_im : z.im = y := by simp [z]
  have hnorm_z : m ^ 2 + y ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hz_re, hz_im, sq, sq]
    have hm1 : m ^ 2 ≤ r ^ 2 := by
      rw [← sq_abs r]; exact pow_le_pow_left₀ hm_pos.le (min_le_left _ _) 2
    linarith
  have hnorm_zA : m ^ 2 + y ^ 2 ≤ ‖z - (zA : ℂ)‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, sub_re, sub_im, Complex.ofReal_re,
      Complex.ofReal_im, sub_zero, hz_re, hz_im, sq, sq]
    have hm2 : m ^ 2 ≤ (r - zA) ^ 2 := by
      rw [← sq_abs (r - zA)]; exact pow_le_pow_left₀ hm_pos.le (min_le_right _ _) 2
    linarith
  have hprod : m ^ 2 + y ^ 2 ≤ ‖z‖ * ‖z - (zA : ℂ)‖ := by
    have hsq : (m ^ 2 + y ^ 2) ^ 2 ≤ (‖z‖ * ‖z - (zA : ℂ)‖) ^ 2 := by
      calc (m ^ 2 + y ^ 2) ^ 2 = (m ^ 2 + y ^ 2) * (m ^ 2 + y ^ 2) := sq _
        _ ≤ ‖z‖ ^ 2 * ‖z - (zA : ℂ)‖ ^ 2 :=
            mul_le_mul hnorm_z hnorm_zA (by positivity) (by positivity)
        _ = (‖z‖ * ‖z - (zA : ℂ)‖) ^ 2 := by ring
    exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hden_ge : 1 + y ^ 2 ≤ (1 + m⁻¹ ^ 2) * (‖z‖ * ‖z - (zA : ℂ)‖) := by
    have h1 : 1 + y ^ 2 ≤ (1 + m⁻¹ ^ 2) * (m ^ 2 + y ^ 2) := by
      have hm_eq : m⁻¹ ^ 2 * m ^ 2 = 1 := by field_simp [hm_pos.ne']
      nlinarith [sq_nonneg y, sq_nonneg m⁻¹]
    exact h1.trans (mul_le_mul_of_nonneg_left hprod (by positivity))
  have hpos_prod : 0 < ‖z‖ * ‖z - (zA : ℂ)‖ := lt_of_lt_of_le (by positivity) hprod
  have hexp : ‖Complex.exp (z * (t : ℂ))‖ = Real.exp (r * t) := by
    rw [Complex.norm_exp]; simp [z]
  rw [norm_mul, norm_mul, norm_inv, norm_inv, hexp]
  calc ‖z‖⁻¹ * (Real.exp (r * t) * ‖z - (zA : ℂ)‖⁻¹)
      = Real.exp (r * t) * (‖z‖ * ‖z - (zA : ℂ)‖)⁻¹ := by rw [mul_inv]; ring
    _ ≤ Real.exp (r * t) * ((1 + m⁻¹ ^ 2) / (1 + y ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        rw [le_div_iff₀ (by positivity), inv_mul_le_iff₀ hpos_prod]
        linarith [hden_ge]
    _ = C / (1 + y ^ 2) := by simp only [C]; ring

/-- Exact supercritical evaluation of $\ell_k(t)$ along a Bromwich line $0 < \delta < z_A$
($\Delta > \Delta_c$, $t \ge 0$), picking up only the poles at $0$ and $z_S$. -/
theorem bromwichHalfPlaneReal_halfLaplaceEll_supercrit {α E Δ σ δ t : ℝ} (hα : 0 < α)
    (hE : 0 < E) (hΔ : critDelta α E σ < Δ) (hδ0 : 0 < δ) (hδA : δ < halfPoleA α E Δ σ)
    (ht : 0 ≤ t) (k : ℕ) :
    bromwichHalfPlaneReal δ (halfLaplaceEll α E Δ σ k) t =
      Real.exp (-(k : ℝ) * E) * (coeffAZero α E Δ σ * steadySignalFrac E σ +
        Real.exp (halfPoleS E σ * t) *
          ((halfPoleS E σ - halfPoleA α E Δ σ)⁻¹ *
            ((halfPoleS E σ + Real.exp σ) / halfPoleS E σ))) := by
  have hzA_pos : 0 < halfPoleA α E Δ σ := (halfPoleA_pos_iff hα hE Δ σ).mpr hΔ
  have hzS_neg : halfPoleS E σ < 0 := halfPoleS_neg hE σ
  have hAS : halfPoleA α E Δ σ ≠ halfPoleS E σ := by linarith
  set zA : ℝ := halfPoleA α E Δ σ
  set zS : ℝ := halfPoleS E σ
  have hzA0 : zA ≠ 0 := hzA_pos.ne'
  have hzS0 : zS ≠ 0 := hzS_neg.ne
  set c₀ : ℝ := coeffAZero α E Δ σ * steadySignalFrac E σ
  set cS : ℝ := (zS - zA)⁻¹ * ((zS + Real.exp σ) / zS)
  set cA : ℝ := (zA + Real.exp σ) / (zA * (zA - zS))
  have hss : steadySignalFrac E σ = -Real.exp σ / zS := (neg_exp_div_halfPoleS hE σ).symm
  have hzA_eq : Real.exp σ - α * (Real.exp Δ - 1) * (Real.exp E - 1) = -zA := by
    simp only [zA, halfPoleA_def]; ring
  have hc_sum : c₀ + cS + cA = 0 := by
    simp only [c₀, cS, cA, coeffAZero_def]
    rw [hss, hzA_eq]
    have hdiff : zS - zA ≠ 0 := sub_ne_zero.mpr hAS.symm
    have hdiff' : zA - zS ≠ 0 := sub_ne_zero.mpr hAS
    field_simp [hzA0, hzS0, hdiff, hdiff']; ring
  set E_k : ℝ := Real.exp (-(k : ℝ) * E)
  set F_left : ℂ → ℂ := fun z ↦ (E_k * (cS * zS) : ℂ) * (z * (z - (zS : ℂ)))⁻¹
  set F_right : ℂ → ℂ := fun z ↦ (E_k * (cA * zA) : ℂ) * (z * (z - (zA : ℂ)))⁻¹
  have hlin_c : cS * zS + cA * zA = 1 := by
    simp only [cS, cA]
    have hdiff : zS - zA ≠ 0 := sub_ne_zero.mpr hAS.symm
    have hdiff' : zA - zS ≠ 0 := sub_ne_zero.mpr hAS
    field_simp [hzA0, hzS0, hdiff, hdiff']; ring
  have hconst_c : -(cS + cA) * (zS * zA) = Real.exp σ := by
    have hsub : -(cS + cA) = c₀ := by linarith [hc_sum]
    rw [hsub]
    simp only [c₀, coeffAZero_def]
    rw [hss, hzA_eq]
    field_simp [hzA0, hzS0]
  have hsplit : ∀ z : ℂ, z ≠ 0 → z ≠ (zS : ℂ) → z ≠ (zA : ℂ) →
      halfLaplaceEll α E Δ σ k z = F_left z + F_right z := fun z hz0 hzS hzA ↦ by
    rw [halfLaplaceEll_def, halfCoeffA_def, halfLaplaceSFormula_def]
    have hEk : Complex.exp (-((k : ℕ) : ℂ) * (E : ℂ)) = (E_k : ℂ) := by
      simp [E_k, Complex.ofReal_exp]
    rw [hEk]
    dsimp only [F_left, F_right]
    have hlinC : ((cS : ℂ) * (zS : ℂ)) + ((cA : ℂ) * (zA : ℂ)) = 1 := by exact_mod_cast hlin_c
    have hconstC : -((cS : ℂ) + (cA : ℂ)) * ((zS : ℂ) * (zA : ℂ)) = Complex.exp (σ : ℂ) := by
      rw [← Complex.ofReal_exp]; exact_mod_cast hconst_c
    have hzS_sub : z - (zS : ℂ) ≠ 0 := sub_ne_zero.mpr hzS
    have hzA_sub : z - (zA : ℂ) ≠ 0 := sub_ne_zero.mpr hzA
    have hD : z * (z - (zS : ℂ)) * (z - (zA : ℂ)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hz0 hzS_sub) hzA_sub
    refine mul_right_cancel₀ hD ?_
    have h1 : (E_k : ℂ) * (z - (zA : ℂ))⁻¹ * ((z + Complex.exp (σ : ℂ)) / (z * (z - (zS : ℂ)))) *
        (z * (z - (zS : ℂ)) * (z - (zA : ℂ))) = (E_k : ℂ) * (z + Complex.exp (σ : ℂ)) := by
      have hmul : z * (z - (zS : ℂ)) ≠ 0 := mul_ne_zero hz0 hzS_sub
      calc _ = (E_k : ℂ) * ((z - (zA : ℂ))⁻¹ * (z - (zA : ℂ))) *
            (((z + Complex.exp (σ : ℂ)) / (z * (z - (zS : ℂ)))) *
              (z * (z - (zS : ℂ)))) := by ring
        _ = (E_k : ℂ) * (z + Complex.exp (σ : ℂ)) := by
              rw [inv_mul_cancel₀ hzA_sub, div_mul_cancel₀ _ hmul, mul_one]
    have h2 : ((E_k : ℂ) * ((cS : ℂ) * (zS : ℂ)) * (z * (z - (zS : ℂ)))⁻¹ +
          (E_k : ℂ) * ((cA : ℂ) * (zA : ℂ)) * (z * (z - (zA : ℂ)))⁻¹) *
        (z * (z - (zS : ℂ)) * (z - (zA : ℂ))) =
        (E_k : ℂ) * ((cS : ℂ) * (zS : ℂ) * (z - (zA : ℂ)) +
          (cA : ℂ) * (zA : ℂ) * (z - (zS : ℂ))) := by
      have hmulS : z * (z - (zS : ℂ)) ≠ 0 := mul_ne_zero hz0 hzS_sub
      have hmulA : z * (z - (zA : ℂ)) ≠ 0 := mul_ne_zero hz0 hzA_sub
      calc _ = (E_k : ℂ) * (cS : ℂ) * (zS : ℂ) *
              ((z * (z - (zS : ℂ)))⁻¹ * (z * (z - (zS : ℂ)))) * (z - (zA : ℂ)) +
            (E_k : ℂ) * (cA : ℂ) * (zA : ℂ) *
              ((z * (z - (zA : ℂ)))⁻¹ * (z * (z - (zA : ℂ)))) * (z - (zS : ℂ)) := by ring
        _ = _ := by rw [inv_mul_cancel₀ hmulS, inv_mul_cancel₀ hmulA]; ring
    rw [h1, h2]
    linear_combination (E_k : ℂ) * (z * (-hlinC) + (-hconstC))
  have hdecL := hasHalfPlaneDecay_const_mul_z_sub_inv (E_k * (cS * zS)) hzS_neg
  have hF_L_eq : F_left = fun z ↦ ((E_k * (cS * zS) : ℝ) : ℂ) * (z * (z - (zS : ℂ)))⁻¹ := by
    ext z; dsimp only [F_left]; push_cast; ring
  have hIntL : Complex.VerticalIntegrable
      (fun z : ℂ ↦ Complex.exp (z * (t : ℂ)) * F_left z) δ := by
    rw [hF_L_eq]
    exact hdecL.verticalIntegrable_cexp_mul hδ0 t
  have hIntR : Complex.VerticalIntegrable
      (fun z : ℂ ↦ Complex.exp (z * (t : ℂ)) * F_right z) δ := by
    have h0 := verticalIntegrable_cexp_z_sub_inv (r := δ) (zA := zA) (t := t) hδ0.ne' hδA.ne
    refine (h0.const_mul (E_k * (cA * zA) : ℂ)).congr (Eventually.of_forall fun y ↦ ?_)
    dsimp only [F_right]; rw [mul_inv]; ring
  have hbr_add : bromwichHalfPlaneReal δ (halfLaplaceEll α E Δ σ k) t =
      bromwichHalfPlaneReal δ F_left t + bromwichHalfPlaneReal δ F_right t := by
    rw [bromwichHalfPlaneReal_def, bromwichHalfPlaneReal_def, bromwichHalfPlaneReal_def,
      bromwichHalfPlane_def, bromwichHalfPlane_def, bromwichHalfPlane_def]
    have hcongr : verticalLineIntegral δ
          (fun z : ℂ ↦ Complex.exp (z * (t : ℂ)) * halfLaplaceEll α E Δ σ k z) =
        verticalLineIntegral δ (fun z ↦ Complex.exp (z * (t : ℂ)) * F_left z) +
        verticalLineIntegral δ (fun z ↦ Complex.exp (z * (t : ℂ)) * F_right z) := by
      rw [← verticalLineIntegral_add hIntL hIntR]
      refine verticalLineIntegral_congr fun y ↦ ?_
      have hz0 : (δ : ℂ) + (y : ℂ) * I ≠ 0 := fun h ↦ by
        have hre := congrArg Complex.re h
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, Complex.zero_re] at hre
        linarith
      have hzS : (δ : ℂ) + (y : ℂ) * I ≠ (zS : ℂ) := fun h ↦ by
        have hre := congrArg Complex.re h
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im] at hre
        linarith
      have hzA : (δ : ℂ) + (y : ℂ) * I ≠ (zA : ℂ) := fun h ↦ by
        have hre := congrArg Complex.re h
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im] at hre
        linarith
      rw [hsplit _ hz0 hzS hzA]; ring
    rw [hcongr, Complex.add_re]
  have hbrL : bromwichHalfPlaneReal δ F_left t = E_k * (-cS + Real.exp (zS * t) * cS) := by
    rw [hF_L_eq, bromwichHalfPlaneReal_const_mul_z_sub_inv (E_k * (cS * zS)) hzS_neg hδ0 ht]
    field_simp [hzS0]; ring
  set H : ℂ → ℂ := fun z ↦ Complex.exp (z * (t : ℂ)) * (z - (zA : ℂ))⁻¹
  have hshift : ∀ M : ℝ, 1 ≤ M →
      verticalLineIntegral δ (fun z ↦ (z - 0)⁻¹ * H z) -
        verticalLineIntegral (-M) (fun z ↦ (z - 0)⁻¹ * H z) = -(zA : ℂ)⁻¹ := fun M hM1 ↦ by
    have hM_pos : 0 < M := zero_lt_one.trans_le hM1
    have hM_neg : -M < (0 : ℂ).re := by simp [hM_pos]
    have h0_lt : (0 : ℂ).re < δ := by simp [hδ0]
    have hH : ∀ z : ℂ, -M ≤ z.re → z.re ≤ δ → DifferentiableAt ℂ H z := fun z _ hzb ↦ by
      have hzA : z ≠ (zA : ℂ) := fun h ↦ by
        have hre := congrArg Complex.re h
        rw [Complex.ofReal_re] at hre
        linarith
      exact ((differentiableAt_id.mul (differentiableAt_const _)).cexp).mul
        ((differentiableAt_id.sub (differentiableAt_const _)).inv (sub_ne_zero.mpr hzA))
    have hdecay : ∃ C : ℝ, 0 ≤ C ∧ ∃ Y : ℝ, 1 ≤ Y ∧
        ∀ z : ℂ, -M ≤ z.re → z.re ≤ δ → Y ≤ |z.im| → ‖(z - 0)⁻¹ * H z‖ ≤ C / |z.im| ^ 2 := by
      refine ⟨Real.exp (δ * t), (Real.exp_pos _).le, 1, le_rfl, fun z _ hzb him ↦ ?_⟩
      have him_pos : 0 < |z.im| ^ 2 := sq_pos_of_pos (zero_lt_one.trans_le him)
      have hexp : ‖Complex.exp (z * (t : ℂ))‖ ≤ Real.exp (δ * t) := by
        rw [Complex.norm_exp]; simp only [mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
          sub_zero]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hzb ht)
      have hden : |z.im| ^ 2 ≤ ‖z‖ * ‖z - (zA : ℂ)‖ := by
        have h1 : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
        have h2 : |z.im| ≤ ‖z - (zA : ℂ)‖ := by
          have : (z - (zA : ℂ)).im = z.im := by simp
          exact this ▸ Complex.abs_im_le_norm _
        rw [sq]; exact mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)
      have hz_pos : 0 < ‖z‖ * ‖z - (zA : ℂ)‖ := lt_of_lt_of_le him_pos hden
      rw [sub_zero, norm_mul, norm_inv, norm_mul, norm_inv]
      calc ‖z‖⁻¹ * (‖Complex.exp (z * (t : ℂ))‖ * ‖z - (zA : ℂ)‖⁻¹)
          = ‖Complex.exp (z * (t : ℂ))‖ * (‖z‖ * ‖z - (zA : ℂ)‖)⁻¹ := by rw [mul_inv]; ring
        _ ≤ Real.exp (δ * t) * (|z.im| ^ 2)⁻¹ :=
            mul_le_mul hexp (inv_anti₀ him_pos hden) (by positivity) (Real.exp_pos _).le
        _ = Real.exp (δ * t) / |z.im| ^ 2 := (div_eq_mul_inv _ _).symm
    have hint_a := verticalIntegrable_cexp_z_sub_inv (r := -M) (zA := zA) (t := t)
      (neg_ne_zero.mpr hM_pos.ne') (by linarith)
    have hint_b := verticalIntegrable_cexp_z_sub_inv (r := δ) (zA := zA) (t := t) hδ0.ne' hδA.ne
    simpa [H] using verticalLineIntegral_shift_one_pole hM_neg h0_lt hH hdecay
      (by simpa [sub_zero] using hint_a) (by simpa [sub_zero] using hint_b)
  have hleft_tend : Tendsto (fun M : ℝ ↦ verticalLineIntegral (-M) (fun z ↦ (z - 0)⁻¹ * H z))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    set I₀ : ℝ := ∫ u : ℝ, (1 + u ^ 2)⁻¹
    have h0 : Tendsto (fun M : ℝ ↦ (1 / (2 * Real.pi)) * (M⁻¹ * I₀)) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.mul_const I₀).const_mul (1 / (2 * Real.pi))
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h0
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with M hM1
    have hM_pos : 0 < M := zero_lt_one.trans_le hM1
    rw [verticalLineIntegral_def, norm_mul, norm_div, norm_one, Complex.norm_mul,
      Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hnorm_le : ‖∫ y : ℝ, (((-M : ℝ) : ℂ) + (y : ℂ) * I - 0)⁻¹ *
          H (((-M : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤
        ∫ y : ℝ, (M ^ 2 + y ^ 2)⁻¹ := by
      have hint_sq : Integrable (fun y : ℝ ↦ (M ^ 2 + y ^ 2)⁻¹) := by
        have h1 : (fun y : ℝ ↦ (M ^ 2 + y ^ 2)⁻¹) =
            fun y : ℝ ↦ (M⁻¹ ^ 2) * (1 + (M⁻¹ * y) ^ 2)⁻¹ := by
          ext y; field_simp [hM_pos.ne']
        rw [h1]
        exact (integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hM_pos.ne')).const_mul _
      refine norm_integral_le_of_norm_le hint_sq (Eventually.of_forall fun y ↦ ?_)
      set z : ℂ := ((-M : ℝ) : ℂ) + (y : ℂ) * I
      have hz_re : z.re = -M := by simp [z]
      have hz_im : z.im = y := by simp [z]
      have hz_sq : ‖z‖ ^ 2 = M ^ 2 + y ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, hz_re, hz_im, sq, sq]; ring
      have hzA_ge : M ^ 2 + y ^ 2 ≤ ‖z - (zA : ℂ)‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, sub_re, sub_im, Complex.ofReal_re,
          Complex.ofReal_im, sub_zero, hz_re, hz_im, sq, sq]
        nlinarith [hzA_pos, hM_pos]
      have hprod : M ^ 2 + y ^ 2 ≤ ‖z‖ * ‖z - (zA : ℂ)‖ := by
        have hsq : (M ^ 2 + y ^ 2) ^ 2 ≤ (‖z‖ * ‖z - (zA : ℂ)‖) ^ 2 := by
          calc (M ^ 2 + y ^ 2) ^ 2 = (M ^ 2 + y ^ 2) * (M ^ 2 + y ^ 2) := sq _
            _ ≤ ‖z‖ ^ 2 * ‖z - (zA : ℂ)‖ ^ 2 := by rw [hz_sq]; gcongr
            _ = (‖z‖ * ‖z - (zA : ℂ)‖) ^ 2 := by ring
        exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      have hexp : ‖Complex.exp (z * (t : ℂ))‖ ≤ 1 := by
        rw [Complex.norm_exp]; simp only [mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
          sub_zero, hz_re, Real.exp_le_one_iff]
        nlinarith [hM_pos, ht]
      dsimp only [H]
      rw [sub_zero, norm_mul, norm_inv, norm_mul, norm_inv]
      calc ‖z‖⁻¹ * (‖Complex.exp (z * (t : ℂ))‖ * ‖z - (zA : ℂ)‖⁻¹)
          = ‖Complex.exp (z * (t : ℂ))‖ * (‖z‖ * ‖z - (zA : ℂ)‖)⁻¹ := by rw [mul_inv]; ring
        _ ≤ 1 * (M ^ 2 + y ^ 2)⁻¹ :=
            mul_le_mul hexp (inv_anti₀ (by positivity) hprod) (by positivity) zero_le_one
        _ = (M ^ 2 + y ^ 2)⁻¹ := one_mul _
    have hcomp : (∫ y : ℝ, (M ^ 2 + y ^ 2)⁻¹) = M⁻¹ * I₀ := by
      have hsc := MeasureTheory.Measure.integral_comp_mul_left (fun y : ℝ ↦ (M ^ 2 + y ^ 2)⁻¹) M
      have hl : (fun u : ℝ ↦ (M ^ 2 + (M * u) ^ 2)⁻¹) =
          fun u : ℝ ↦ (M⁻¹ ^ 2) * (1 + u ^ 2)⁻¹ := by
        ext u; field_simp [hM_pos.ne']
      rw [hl, integral_const_mul, abs_of_pos (inv_pos.mpr hM_pos), smul_eq_mul] at hsc
      have : I₀ = ∫ u : ℝ, (1 + u ^ 2)⁻¹ := rfl
      calc (∫ y : ℝ, (M ^ 2 + y ^ 2)⁻¹)
          = M * (M⁻¹ * ∫ y : ℝ, (M ^ 2 + y ^ 2)⁻¹) := by field_simp [hM_pos.ne']
        _ = M * (M⁻¹ ^ 2 * I₀) := by rw [← hsc, ← this]
        _ = M⁻¹ * I₀ := by field_simp [hM_pos.ne']
    exact hnorm_le.trans_eq hcomp
  have hval_H : verticalLineIntegral δ (fun z ↦ (z - 0)⁻¹ * H z) = -(zA : ℂ)⁻¹ := by
    have hconst : Tendsto (fun M : ℝ ↦ verticalLineIntegral (-M) (fun z ↦ (z - 0)⁻¹ * H z))
        atTop (𝓝 (verticalLineIntegral δ (fun z ↦ (z - 0)⁻¹ * H z) + (zA : ℂ)⁻¹)) := by
      refine tendsto_const_nhds.congr' ((eventually_ge_atTop (1 : ℝ)).mono fun M hM1 ↦ ?_)
      have h := hshift M hM1
      linear_combination h
    have heq := tendsto_nhds_unique hconst hleft_tend
    linear_combination heq
  have hbrR : bromwichHalfPlaneReal δ F_right t = -(E_k * cA) := by
    rw [bromwichHalfPlaneReal_def, bromwichHalfPlane_def]
    have hcongr : verticalLineIntegral δ (fun z : ℂ ↦ Complex.exp (z * (t : ℂ)) * F_right z) =
        (E_k * (cA * zA) : ℂ) * verticalLineIntegral δ (fun z ↦ (z - 0)⁻¹ * H z) := by
      rw [← verticalLineIntegral_const_mul]
      refine verticalLineIntegral_congr fun y ↦ ?_
      dsimp only [F_right, H]; rw [sub_zero, mul_inv]; ring
    rw [hcongr, hval_H]
    have hreal : ((E_k * (cA * zA) : ℂ) * -(zA : ℂ)⁻¹) = ((-(E_k * cA) : ℝ) : ℂ) := by
      push_cast; field_simp [hzA_pos.ne']
    rw [hreal, Complex.ofReal_re]
  rw [hbr_add, hbrL, hbrR]
  have heq_csum : -cS - cA = c₀ := by linarith [hc_sum]
  calc E_k * (-cS + Real.exp (zS * t) * cS) + -(E_k * cA)
      = E_k * ((-cS - cA) + Real.exp (zS * t) * cS) := by ring
    _ = E_k * (c₀ + Real.exp (zS * t) * cS) := by rw [heq_csum]
    _ = Real.exp (-(k : ℝ) * E) * (coeffAZero α E Δ σ * steadySignalFrac E σ +
          Real.exp (halfPoleS E σ * t) *
            ((halfPoleS E σ - halfPoleA α E Δ σ)⁻¹ *
              ((halfPoleS E σ + Real.exp σ) / halfPoleS E σ))) := by
        simp only [E_k, c₀, cS, zS, zA]

end EllEvaluation

end Papers.arxiv_2508_19983
