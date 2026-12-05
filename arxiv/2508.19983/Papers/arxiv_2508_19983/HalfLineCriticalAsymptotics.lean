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

public import Papers.arxiv_2508_19983.HalfLineSubSuperAsymptotics

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Critical Half-Line Asymptotics and Refutations (Section 5)

This module proves the Section 5 critical half-line asymptotics ($\Delta = \Delta_c$) for
$n_k(t)$ along $k = \lfloor \theta \tau \rfloor$, together with local repairs and universal
standard-Lean-axioms refutations of Items 1 and 2 of Theorem
`theo:half line asymptotics delta crit` (`main.tex:1642-1656`).

## Main declarations

- `Papers.arxiv_2508_19983.tendsto_halfC_crit_zero`,
  `Papers.arxiv_2508_19983.tendsto_halfC_crit_small`,
  `Papers.arxiv_2508_19983.tendsto_halfC_crit_large`: critical half-line asymptotics for
  $\theta = 0$, $0 < \theta$ with $w_\theta < w_0$ (linear growth in $k$), and $0 \le \theta$
  with $w_0 < w_\theta$ (linear growth in $t$).
- `Papers.arxiv_2508_19983.critDelta_rescaledWZero_eq`,
  `Papers.arxiv_2508_19983.critDelta_rescaledWZero_ne_cosh_E_erratum`,
  `Papers.arxiv_2508_19983.halfLine_crit_theta_zero_erratum`: critical $w_0$ identity
  and $\theta = 0$ counterexamples.
- `Papers.arxiv_2508_19983.halfLine_crit_item1_refuted`,
  `Papers.arxiv_2508_19983.halfLine_crit_item1_hypotheses_nonvacuous`,
  `Papers.arxiv_2508_19983.halfLine_crit_item2_refuted`: universal refutations of
  `\eqref{asympt half crit thetha small}` and `\eqref{asympt half crit thetha large}`.
- `Papers.arxiv_2508_19983.halfLine_standing_hypotheses_nonvacuous`: simultaneous rational
  parameter witnesses across all six half-line asymptotic regimes.

## Source correspondence

In `main.tex` (`arXiv:2508.19983`), Section 5:
- Theorem `theo:half line asymptotics delta crit` (lines 1642–1709): `tendsto_halfC_crit_zero`,
  `tendsto_halfC_crit_small`, `tendsto_halfC_crit_large`, `halfLine_crit_item1_refuted`,
  `halfLine_crit_item2_refuted`.

## Formalization notes

In `main.tex`:
- Line 1660 asserts $w_0 = w_A = \cosh(E)$ at $\Delta = \Delta_c$; the true value is
  $w_0 = w_A = \cosh((E + \Delta_c)/2)$ (`critDelta_rescaledWZero_eq`), which differs from
  $\cosh(E)$ whenever $\Delta_c \ne E$ (`critDelta_rescaledWZero_ne_cosh_E_erratum`).
- Line 1696 substitutes $\Delta = E$ into $C(\alpha, E, \Delta)$, producing the wrong constant
  $\overline{n}_S (1 - 1/(2\alpha e^E))$ even at $\theta = 0$ (`halfLine_crit_theta_zero_erratum`),
  and line 1674 misses the double-pole residue at $z = z_A = 0$. Consequently, for every
  $\theta > 0$ with $w_\theta < w_S$, $n_k(t) / e^{-k E} \to +\infty$
  (`halfLine_crit_item1_refuted`), and for large $\theta$ with $w_\theta > w_S$,
  $n_k(t) / \exp(k(\log \varphi_{\text{reading}} - E)) \to +\infty$ under all three readings of
  $\varphi(w_\theta)$ (`halfLine_crit_item2_refuted`).
-/

public section

open Complex Filter MeasureTheory Set Topology

namespace Papers.arxiv_2508_19983

section CriticalHelpers

private lemma tendsto_zero_of_norm_le_const_exp_neg_crit {f : ℝ → ℝ} {C c : ℝ} (hc : 0 < c)
    (hf : ∀ᶠ t in atTop, ‖f t‖ ≤ C * Real.exp (-c * t)) : Tendsto f atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hf ?_
  simpa using tendsto_add_mul_exp_neg_mul_zero 0 C hc

private lemma tendsto_div_step_exp_zero_of_bound {α E Δ σ θ y C : ℝ} {g : ℕ → ℝ → ℂ}
    (hα : 0 < α) (hE : 0 < E) (hΔ : Δ = critDelta α E σ) (hθ : 0 < θ)
    (hy_z2 : halfBranchZ2 α E Δ σ < y) (hy0 : y < 0)
    (hΦ : halfPhasePhi θ (halfRescaledWReal α E Δ σ y) <
      halfPhasePhi θ (halfRescaledWZero α E Δ σ))
    (hC : 0 ≤ C)
    (hg : ∀ (k : ℕ) (t : ℝ), 0 ≤ t →
      ‖g k t‖ ≤ C * Real.exp (y * t - (k : ℝ) * E) *
        (1 + ((k : ℝ) + 1) * halfPhiReal α E Δ σ y ^ k)) :
    Tendsto (fun t : ℝ ↦
        ‖g (halfStepIndex α E Δ θ t) t‖ /
          ((halfStepIndex α E Δ θ t : ℝ) * Real.exp (-(halfStepIndex α E Δ θ t : ℝ) * E)))
      atTop (𝓝 0) := by
  have hΔ0 : 0 < Δ := hΔ ▸ critDelta_pos hα hE σ
  have hED : 0 < E + Δ := add_pos hE hΔ0
  have hzA0 : halfPoleA α E Δ σ = 0 := (halfPoleA_eq_zero_iff hα hE Δ σ).mpr hΔ
  have hφ_rate : phiRate α E Δ σ = 1 := (phiRate_eq_one_iff hα hE Δ σ).mpr hΔ
  have hφ_ge1 : 1 ≤ halfPhiReal α E Δ σ y := by
    by_contra! hlt
    have hlt' := (halfPhiReal_lt_one_iff hα hED.le σ hy_z2.le).mp hlt
    linarith [hzA0, hy0, hlt']
  set M : ℝ := max (phiRate α E Δ σ / halfPhiReal α E Δ σ y) 1
  set c : ℝ := 2 * α * Real.exp ((E + Δ) / 2) *
    (halfPhasePhi θ (halfRescaledWZero α E Δ σ) - halfPhasePhi θ (halfRescaledWReal α E Δ σ y))
  have hc : 0 < c := mul_pos (by positivity) (sub_pos.mpr hΦ)
  refine tendsto_zero_of_norm_le_const_exp_neg_crit (C := 3 * C * M) hc ?_
  have hk_ev : ∀ᶠ t : ℝ in atTop, 1 ≤ halfStepIndex α E Δ θ t :=
    (tendsto_halfStepIndex_atTop hα hθ E Δ).eventually (eventually_ge_atTop 1)
  filter_upwards [hk_ev, eventually_ge_atTop (0 : ℝ)] with t hk1 ht
  set k : ℕ := halfStepIndex α E Δ θ t
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hk1)
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hφ_pow_ge1 : 1 ≤ halfPhiReal α E Δ σ y ^ k := one_le_pow₀ hφ_ge1
  have hpoly : 1 + ((k : ℝ) + 1) * halfPhiReal α E Δ σ y ^ k ≤
      (3 * (k : ℝ)) * halfPhiReal α E Δ σ y ^ k := by
    nlinarith
  have hEk_pos : 0 < Real.exp (-(k : ℝ) * E) := Real.exp_pos _
  have hden_pos : 0 < (k : ℝ) * Real.exp (-(k : ℝ) * E) := mul_pos hk_pos hEk_pos
  have hden_eq : Real.exp (-(k : ℝ) * E) =
      Real.exp ((k : ℝ) * (Real.log (phiRate α E Δ σ) - E)) := by
    rw [hφ_rate, Real.log_one, zero_sub]; congr 1; ring
  have hbd_phase := exp_mul_halfPhiReal_pow_div_phiRate_le hα E Δ σ θ y t hθ.le ht hy_z2.le
  rw [← hden_eq] at hbd_phase
  have hexp_eq : halfTau α E Δ t *
      (halfPhasePhi θ (halfRescaledWReal α E Δ σ y) -
        halfPhasePhi θ (halfRescaledWZero α E Δ σ)) = -c * t := by
    rw [halfTau_def]; dsimp only [c]; ring
  rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) hden_pos.le)]
  calc ‖g k t‖ / ((k : ℝ) * Real.exp (-(k : ℝ) * E))
      ≤ (C * Real.exp (y * t - (k : ℝ) * E) *
          (1 + ((k : ℝ) + 1) * halfPhiReal α E Δ σ y ^ k)) / ((k : ℝ) * Real.exp (-(k : ℝ) * E)) :=
        div_le_div_of_nonneg_right (hg k t ht) hden_pos.le
    _ ≤ (C * Real.exp (y * t - (k : ℝ) * E) * ((3 * (k : ℝ)) * halfPhiReal α E Δ σ y ^ k)) /
          ((k : ℝ) * Real.exp (-(k : ℝ) * E)) := by gcongr
    _ = 3 * C * (Real.exp (y * t - (k : ℝ) * E) * halfPhiReal α E Δ σ y ^ k /
          Real.exp (-(k : ℝ) * E)) := by
        have hk0 : (k : ℝ) ≠ 0 := hk_pos.ne'
        field_simp [hk0, hEk_pos.ne']
    _ ≤ 3 * C * (M * Real.exp (halfTau α E Δ t *
          (halfPhasePhi θ (halfRescaledWReal α E Δ σ y) -
            halfPhasePhi θ (halfRescaledWZero α E Δ σ)))) := by gcongr
    _ = 3 * C * M * Real.exp (-c * t) := by rw [hexp_eq]; ring

private lemma not_tendsto_nhds_const_of_tendsto_atTop {f : ℝ → ℝ} (c : ℝ)
    (hf : Tendsto f atTop atTop) : ¬ Tendsto f atTop (𝓝 c) := fun h ↦ by
  obtain ⟨M1, hM1⟩ := eventually_atTop.mp (hf.eventually (eventually_gt_atTop (c + 1)))
  obtain ⟨M2, hM2⟩ := eventually_atTop.mp (h.eventually (Metric.ball_mem_nhds c zero_lt_one))
  have hmem := hM2 (max M1 M2) (le_max_right _ _)
  rw [Real.dist_eq] at hmem
  linarith [hM1 (max M1 M2) (le_max_left _ _), (abs_lt.mp hmem).2]

end CriticalHelpers

section CriticalAsymptotics

/-- Critical $\theta = 0$ asymptotics ($\Delta = \Delta_c$): $n_0(t)$ converges to the exact
residue of `halfLaplaceCExt` at the double pole $z = 0$:
$$\lim_{t \to \infty} n_0(t) =
  \overline{n}_S \frac{e^{-\sigma + \Delta_c}(e^E - 1)}{e^{E + \Delta_c} - 1}.$$ -/
theorem tendsto_halfC_crit_zero {α E Δ σ : ℝ} (hα : 0 < α) (hE : 0 < E)
    (hΔ : Δ = critDelta α E σ) :
    Tendsto (fun t : ℝ ↦ halfC (halfLineSol α E Δ σ t) 0) atTop
      (𝓝 (steadySignalFrac E σ *
        (Real.exp (-σ) * Real.exp Δ * (Real.exp E - 1) / (Real.exp (E + Δ) - 1)))) := by
  have hΔ0 : 0 < Δ := hΔ ▸ critDelta_pos hα hE σ
  have hED : 0 < E + Δ := add_pos hE hΔ0
  have hzA0 : halfPoleA α E Δ σ = 0 := (halfPoleA_eq_zero_iff hα hE Δ σ).mpr hΔ
  have hzS_neg : halfPoleS E σ < 0 := halfPoleS_neg hE σ
  set m : ℝ := max (halfBranchZ2 α E Δ σ) (halfPoleS E σ)
  have hm_neg : m < 0 := max_lt (halfBranchZ2_neg hα.le E Δ σ) hzS_neg
  set a : ℝ := m / 2
  have hma : m < a := by dsimp only [a]; linarith
  have ha0 : a < 0 := by dsimp only [a]; linarith
  have haz2 : halfBranchZ2 α E Δ σ < a := (le_max_left _ _).trans_lt hma
  have haS : halfPoleS E σ < a := (le_max_right _ _).trans_lt hma
  have hS_not : halfPoleS E σ ∉ Icc a 1 := fun h ↦ absurd h.1 (not_le.mpr haS)
  obtain ⟨C, _, hC⟩ := exists_norm_verticalLineIntegral_cexp_halfLaplaceCExt_le hα hED σ a haz2
    ha0.ne haS.ne' (hzA0 ▸ ha0.le)
  have hVa0 : Tendsto (fun t : ℝ ↦ (verticalLineIntegral a (fun z : ℂ ↦
      Complex.exp (z * (t : ℂ)) * halfLaplaceCExt α E Δ σ 0 z)).re) atTop (𝓝 0) := by
    refine tendsto_zero_of_norm_le_const_exp_neg_crit (C := 2 * C) (neg_pos.mpr ha0) ?_
    refine eventually_atTop.mpr ⟨0, fun t ht ↦ ?_⟩
    calc |(verticalLineIntegral a (fun z : ℂ ↦ Complex.exp (z * (t : ℂ)) *
              halfLaplaceCExt α E Δ σ 0 z)).re|
        ≤ ‖verticalLineIntegral a (fun z : ℂ ↦ Complex.exp (z * (t : ℂ)) *
              halfLaplaceCExt α E Δ σ 0 z)‖ := Complex.abs_re_le_norm _
      _ ≤ C * Real.exp (a * t - (0 : ℕ) * E) * (1 + ((0 : ℕ) + 1) * halfPhiReal α E Δ σ a ^ 0) :=
          hC 0 t ht
      _ = (2 * C) * Real.exp (-(-a) * t) := by simp; ring
  set L : ℝ := steadySignalFrac E σ *
    (Real.exp (-σ) * Real.exp Δ * (Real.exp E - 1) / (Real.exp (E + Δ) - 1))
  have hcongr : ∀ᶠ t in atTop, halfC (halfLineSol α E Δ σ t) 0 =
      (verticalLineIntegral a (fun z : ℂ ↦
        Complex.exp (z * (t : ℂ)) * halfLaplaceCExt α E Δ σ 0 z)).re + L := by
    refine eventually_atTop.mpr ⟨0, fun t ht ↦ ?_⟩
    rw [halfC_halfLineSol_eq_bromwichHalfPlaneReal hα hE hED zero_lt_one ht 0,
      bromwichHalfPlaneReal_def, bromwichHalfPlane_def,
      verticalLineIntegral_cexp_halfLaplaceCExt_shift_zero_crit hα hE hΔ haz2 ha0 zero_lt_one
        hS_not 0]
    simp [L]
  have hadd : Tendsto (fun t : ℝ ↦ (verticalLineIntegral a (fun z : ℂ ↦
      Complex.exp (z * (t : ℂ)) * halfLaplaceCExt α E Δ σ 0 z)).re + L) atTop (𝓝 L) := by
    simpa using hVa0.add_const L
  exact hadd.congr' (hcongr.mono fun _ h ↦ h.symm)

/-- Critical small-speed asymptotics ($\Delta = \Delta_c$, $0 < \theta$, $w_\theta < w_0$):
because $z_A = 0$ is a double pole of $\hat{n}_k(z)$, $n_k(t)$ grows linearly in $k$:
$$\lim_{t \to \infty} \frac{n_{\lfloor \theta \tau \rfloor}(t)}{k e^{-k E}} =
  \frac{\overline{n}_S}{\alpha (e^{E + \Delta_c} - 1)}.$$ -/
theorem tendsto_halfC_crit_small {α E Δ σ θ : ℝ} (hα : 0 < α) (hE : 0 < E)
    (hΔ : Δ = critDelta α E σ) (hθ : 0 < θ) (hwθ0 : halfSaddleW θ < halfRescaledWZero α E Δ σ) :
    Tendsto (fun t : ℝ ↦
        halfC (halfLineSol α E Δ σ t) (halfStepIndex α E Δ θ t) /
          ((halfStepIndex α E Δ θ t : ℝ) * Real.exp (-(halfStepIndex α E Δ θ t : ℝ) * E)))
      atTop (𝓝 (steadySignalFrac E σ / (α * (Real.exp (E + Δ) - 1)))) := by
  have hΔ0 : 0 < Δ := hΔ ▸ critDelta_pos hα hE σ
  have hED : 0 < E + Δ := add_pos hE hΔ0
  have hzA0 : halfPoleA α E Δ σ = 0 := (halfPoleA_eq_zero_iff hα hE Δ σ).mpr hΔ
  have hzS_neg : halfPoleS E σ < 0 := halfPoleS_neg hE σ
  set xθ : ℝ := halfSaddleX α E Δ σ θ
  have hxθ_z2 : halfBranchZ2 α E Δ σ < xθ := halfBranchZ2_lt_halfSaddleX hα E Δ σ hθ.ne'
  have hxθ0 : xθ < 0 :=
    (halfSaddleX_lt_iff hα E Δ σ θ 0).mpr (by simpa [halfRescaledWZero_def] using hwθ0)
  set C0 : ℝ := Real.exp (-σ) * Real.exp Δ * (Real.exp E - 1) / (Real.exp (E + Δ) - 1)
  set L : ℝ := steadySignalFrac E σ / (α * (Real.exp (E + Δ) - 1))
  have hrem_tend : Tendsto (fun t : ℝ ↦
      halfC (halfLineSol α E Δ σ t) (halfStepIndex α E Δ θ t) /
        ((halfStepIndex α E Δ θ t : ℝ) * Real.exp (-(halfStepIndex α E Δ θ t : ℝ) * E)) -
      (steadySignalFrac E σ * C0 / (halfStepIndex α E Δ θ t : ℝ) + L)) atTop (𝓝 0) := by
    by_cases hSx : halfPoleS E σ ≤ xθ
    · set x : ℝ := if halfPoleS E σ < xθ then xθ else
        halfUnscaledX α E Δ σ ((halfRescaledWS α E Δ σ + halfRescaledWZero α E Δ σ) / 2)
      have hwS0 : halfRescaledWS α E Δ σ < halfRescaledWZero α E Δ σ :=
        halfRescaledWS_lt_w0 hα hE Δ σ
      have hx_S : halfPoleS E σ < x := by
        by_cases hlt : halfPoleS E σ < xθ
        · simp [x, hlt]
        · simp only [x, hlt, ↓reduceIte]
          rw [← halfUnscaledX_halfRescaledWReal hα.ne' E Δ σ (halfPoleS E σ), ← halfRescaledWS_def]
          exact halfUnscaledX_strictMono hα E Δ σ (by linarith)
      have hx0 : x < 0 := by
        by_cases hlt : halfPoleS E σ < xθ
        · simpa [x, hlt] using hxθ0
        · simp only [x, hlt, ↓reduceIte]
          rw [← halfUnscaledX_halfRescaledWReal hα.ne' E Δ σ 0, ← halfRescaledWZero_def]
          exact halfUnscaledX_strictMono hα E Δ σ (by linarith)
      have hxθ_le_x : xθ ≤ x := by
        by_cases hlt : halfPoleS E σ < xθ
        · simp [x, hlt]
        · exact (not_lt.mp hlt).trans hx_S.le
      have hxz2 : halfBranchZ2 α E Δ σ < x := hxθ_z2.trans_le hxθ_le_x
      have hw_le : halfSaddleW θ ≤ halfRescaledWReal α E Δ σ x := by
        rw [← halfRescaledWReal_halfSaddleX hα.ne' E Δ σ θ]
        exact (halfRescaledWReal_strictMono hα E Δ σ).monotone hxθ_le_x
      have hw_lt0 : halfRescaledWReal α E Δ σ x < halfRescaledWZero α E Δ σ := by
        simpa [halfRescaledWZero_def] using halfRescaledWReal_strictMono hα E Δ σ hx0
      have hΦ : halfPhasePhi θ (halfRescaledWReal α E Δ σ x) <
          halfPhasePhi θ (halfRescaledWZero α E Δ σ) :=
        halfPhasePhi_strictMonoOn hθ.le hw_le (hw_le.trans hw_lt0.le) hw_lt0
      have hS_not : halfPoleS E σ ∉ Icc x 1 := fun h ↦ absurd h.1 (not_le.mpr hx_S)
      obtain ⟨C, hC0, hC⟩ := exists_norm_verticalLineIntegral_cexp_halfLaplaceCExt_le hα hED σ x
        hxz2 hx0.ne hx_S.ne' (hzA0 ▸ hx0.le)
      have hVx := tendsto_div_step_exp_zero_of_bound hα hE hΔ hθ hxz2 hx0 hΦ hC0 hC
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hVx
      have hk_ev : ∀ᶠ t : ℝ in atTop, 1 ≤ halfStepIndex α E Δ θ t :=
        (tendsto_halfStepIndex_atTop hα hθ E Δ).eventually (eventually_ge_atTop 1)
      filter_upwards [hk_ev, eventually_ge_atTop (0 : ℝ)] with t hk1 ht
      set k : ℕ := halfStepIndex α E Δ θ t
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hk1)
      have hEk_pos : 0 < Real.exp (-(k : ℝ) * E) := Real.exp_pos _
      have hden_pos : 0 < (k : ℝ) * Real.exp (-(k : ℝ) * E) := mul_pos hk_pos hEk_pos
      have hshift := verticalLineIntegral_cexp_halfLaplaceCExt_shift_zero_crit hα hE hΔ hxz2 hx0
        zero_lt_one hS_not k (t := t)
      have hC_eq : halfC (halfLineSol α E Δ σ t) k =
          (verticalLineIntegral 1 (fun z : ℂ ↦
            Complex.exp (z * (t : ℂ)) * halfLaplaceCExt α E Δ σ k z)).re := by
        rw [halfC_halfLineSol_eq_bromwichHalfPlaneReal hα hE hED zero_lt_one ht k,
          bromwichHalfPlaneReal_def, bromwichHalfPlane_def]
      set V := (verticalLineIntegral x (fun z : ℂ ↦
        Complex.exp (z * (t : ℂ)) * halfLaplaceCExt α E Δ σ k z)).re
      set E_k : ℝ := Real.exp (-(k : ℝ) * E)
      have hres_eq : Real.exp (-(k : ℝ) * E) * steadySignalFrac E σ *
            (C0 + (k : ℝ) / (α * (Real.exp (E + Δ) - 1))) =
          (steadySignalFrac E σ * C0 / (k : ℝ) + L) * ((k : ℝ) * E_k) := by
        dsimp only [E_k, L]
        have hk0 : (k : ℝ) ≠ 0 := hk_pos.ne'
        field_simp [hk0]
      have hdiff_eq : halfC (halfLineSol α E Δ σ t) k / ((k : ℝ) * E_k) -
            (steadySignalFrac E σ * C0 / (k : ℝ) + L) = V / ((k : ℝ) * E_k) := by
        rw [hC_eq, hshift]
        change (V + Real.exp (-(k : ℝ) * E) * steadySignalFrac E σ *
            (C0 + (k : ℝ) / (α * (Real.exp (E + Δ) - 1)))) / ((k : ℝ) * E_k) -
          (steadySignalFrac E σ * C0 / (k : ℝ) + L) = V / ((k : ℝ) * E_k)
        rw [hres_eq, add_div, mul_div_cancel_right₀ _ hden_pos.ne', add_sub_cancel_right]
      rw [Real.norm_eq_abs, hdiff_eq, abs_div, abs_of_pos hden_pos]
      exact div_le_div_of_nonneg_right (Complex.abs_re_le_norm _) hden_pos.le
    · push Not at hSx
      set b : ℝ := halfPoleS E σ / 2
      have hSb : halfPoleS E σ < b := by dsimp only [b]; linarith
      have hb0 : b < 0 := by dsimp only [b]; linarith
      have hbz2 : halfBranchZ2 α E Δ σ < b := (hxθ_z2.trans hSx).trans hSb
      have hSb_not : halfPoleS E σ ∉ Icc b 1 := fun h ↦ absurd h.1 (not_le.mpr hSb)
      have hΦx : halfPhasePhi θ (halfRescaledWReal α E Δ σ xθ) <
          halfPhasePhi θ (halfRescaledWZero α E Δ σ) := by
        rw [halfRescaledWReal_halfSaddleX hα.ne']
        exact halfPhasePhi_strictMonoOn hθ.le le_rfl hwθ0.le hwθ0
      have hwS_ge : halfSaddleW θ < halfRescaledWS α E Δ σ := by
        rw [← halfRescaledWReal_halfSaddleX hα.ne' E Δ σ θ, halfRescaledWS_def]
        exact halfRescaledWReal_strictMono hα E Δ σ hSx
      have hwS0 : halfRescaledWS α E Δ σ < halfRescaledWZero α E Δ σ :=
        halfRescaledWS_lt_w0 hα hE Δ σ
      have hΦS : halfPhasePhi θ (halfRescaledWReal α E Δ σ (halfPoleS E σ)) <
          halfPhasePhi θ (halfRescaledWZero α E Δ σ) := by
        rw [← halfRescaledWS_def]
        exact halfPhasePhi_strictMonoOn hθ.le hwS_ge.le (hwS_ge.trans hwS0).le hwS0
      obtain ⟨C_x, hCx0, hCx⟩ := exists_norm_verticalLineIntegral_cexp_halfLaplaceCExt_le hα hED σ
        xθ hxθ_z2 hxθ0.ne hSx.ne (hzA0 ▸ hxθ0.le)
      obtain ⟨C_S, hCS0, hCS⟩ := verticalLineIntegral_cexp_halfLaplaceCExt_shift_poleS_norm hα hED σ
        xθ b hxθ_z2 hSx hSb hb0 (hzA0 ▸ hzS_neg.le)
      have hVx := tendsto_div_step_exp_zero_of_bound hα hE hΔ hθ hxθ_z2 hxθ0 hΦx hCx0 hCx
      have hVS := tendsto_div_step_exp_zero_of_bound hα hE hΔ hθ (hxθ_z2.trans hSx) hzS_neg hΦS
        hCS0 hCS
      have hsum_tend : Tendsto (fun t : ℝ ↦
          ‖verticalLineIntegral xθ (fun z : ℂ ↦ Complex.exp (z * (t : ℂ)) *
              halfLaplaceCExt α E Δ σ (halfStepIndex α E Δ θ t) z)‖ /
            ((halfStepIndex α E Δ θ t : ℝ) * Real.exp (-(halfStepIndex α E Δ θ t : ℝ) * E)) +
          ‖verticalLineIntegral b (fun z : ℂ ↦ Complex.exp (z * (t : ℂ)) *
              halfLaplaceCExt α E Δ σ (halfStepIndex α E Δ θ t) z) -
            verticalLineIntegral xθ (fun z : ℂ ↦ Complex.exp (z * (t : ℂ)) *
              halfLaplaceCExt α E Δ σ (halfStepIndex α E Δ θ t) z)‖ /
            ((halfStepIndex α E Δ θ t : ℝ) * Real.exp (-(halfStepIndex α E Δ θ t : ℝ) * E)))
          atTop (𝓝 0) := by
        simpa using hVx.add hVS
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hsum_tend
      have hk_ev : ∀ᶠ t : ℝ in atTop, 1 ≤ halfStepIndex α E Δ θ t :=
        (tendsto_halfStepIndex_atTop hα hθ E Δ).eventually (eventually_ge_atTop 1)
      filter_upwards [hk_ev, eventually_ge_atTop (0 : ℝ)] with t hk1 ht
      set k : ℕ := halfStepIndex α E Δ θ t
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hk1)
      have hEk_pos : 0 < Real.exp (-(k : ℝ) * E) := Real.exp_pos _
      have hden_pos : 0 < (k : ℝ) * Real.exp (-(k : ℝ) * E) := mul_pos hk_pos hEk_pos
      have hshift := verticalLineIntegral_cexp_halfLaplaceCExt_shift_zero_crit hα hE hΔ hbz2 hb0
        zero_lt_one hSb_not k (t := t)
      have hC_eq : halfC (halfLineSol α E Δ σ t) k =
          (verticalLineIntegral 1 (fun z : ℂ ↦
            Complex.exp (z * (t : ℂ)) * halfLaplaceCExt α E Δ σ k z)).re := by
        rw [halfC_halfLineSol_eq_bromwichHalfPlaneReal hα hE hED zero_lt_one ht k,
          bromwichHalfPlaneReal_def, bromwichHalfPlane_def]
      set Vb := verticalLineIntegral b (fun z : ℂ ↦
        Complex.exp (z * (t : ℂ)) * halfLaplaceCExt α E Δ σ k z)
      set Vx := verticalLineIntegral xθ (fun z : ℂ ↦
        Complex.exp (z * (t : ℂ)) * halfLaplaceCExt α E Δ σ k z)
      set E_k : ℝ := Real.exp (-(k : ℝ) * E)
      have hres_eq : Real.exp (-(k : ℝ) * E) * steadySignalFrac E σ *
            (C0 + (k : ℝ) / (α * (Real.exp (E + Δ) - 1))) =
          (steadySignalFrac E σ * C0 / (k : ℝ) + L) * ((k : ℝ) * E_k) := by
        dsimp only [E_k, L]
        have hk0 : (k : ℝ) ≠ 0 := hk_pos.ne'
        field_simp [hk0]
      have hdiff_eq : halfC (halfLineSol α E Δ σ t) k / ((k : ℝ) * E_k) -
            (steadySignalFrac E σ * C0 / (k : ℝ) + L) = Vb.re / ((k : ℝ) * E_k) := by
        rw [hC_eq, hshift]
        change (Vb.re + Real.exp (-(k : ℝ) * E) * steadySignalFrac E σ *
            (C0 + (k : ℝ) / (α * (Real.exp (E + Δ) - 1)))) / ((k : ℝ) * E_k) -
          (steadySignalFrac E σ * C0 / (k : ℝ) + L) = Vb.re / ((k : ℝ) * E_k)
        rw [hres_eq, add_div, mul_div_cancel_right₀ _ hden_pos.ne', add_sub_cancel_right]
      have hre_le : |Vb.re| ≤ ‖Vx‖ + ‖Vb - Vx‖ := by
        have h1 : Vb.re = Vx.re + (Vb - Vx).re := by simp [Complex.sub_re]
        calc |Vb.re| = |Vx.re + (Vb - Vx).re| := by rw [h1]
          _ ≤ |Vx.re| + |(Vb - Vx).re| := abs_add_le _ _
          _ ≤ ‖Vx‖ + ‖Vb - Vx‖ := add_le_add (Complex.abs_re_le_norm _) (Complex.abs_re_le_norm _)
      rw [Real.norm_eq_abs, hdiff_eq, abs_div, abs_of_pos hden_pos, ← add_div]
      exact div_le_div_of_nonneg_right hre_le hden_pos.le
  have hk_cast : Tendsto (fun t : ℝ ↦ (halfStepIndex α E Δ θ t : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_halfStepIndex_atTop hα hθ E Δ)
  have hmain_tend : Tendsto (fun t : ℝ ↦
      steadySignalFrac E σ * C0 / (halfStepIndex α E Δ θ t : ℝ) + L) atTop (𝓝 L) := by
    have h0 : Tendsto (fun t : ℝ ↦ steadySignalFrac E σ * C0 / (halfStepIndex α E Δ θ t : ℝ))
        atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hk_cast
    simpa using h0.add_const L
  have hsum := hrem_tend.add hmain_tend
  simpa only [zero_add, sub_add_cancel] using hsum

/-- Critical large-speed asymptotics ($\Delta = \Delta_c$, $0 \le \theta$, $w_0 < w_\theta$):
because $z_A = 0$ is a double pole of $\ell_k$, $n_k(t)$ grows linearly in $t$:
$$\lim_{t \to \infty} \frac{n_{\lfloor \theta \tau \rfloor}(t)}{t e^{-k E}} = \overline{n}_S.$$ -/
theorem tendsto_halfC_crit_large {α E Δ σ θ : ℝ} (hα : 0 < α) (hE : 0 < E)
    (hΔ : Δ = critDelta α E σ) (hθ : 0 ≤ θ) (hw0θ : halfRescaledWZero α E Δ σ < halfSaddleW θ) :
    Tendsto (fun t : ℝ ↦
        halfC (halfLineSol α E Δ σ t) (halfStepIndex α E Δ θ t) /
          (t * Real.exp (-(halfStepIndex α E Δ θ t : ℝ) * E)))
      atTop (𝓝 (steadySignalFrac E σ)) := by
  have hΔ0 : 0 < Δ := hΔ ▸ critDelta_pos hα hE σ
  have hED : 0 < E + Δ := add_pos hE hΔ0
  have hzA0 : halfPoleA α E Δ σ = 0 := (halfPoleA_eq_zero_iff hα hE Δ σ).mpr hΔ
  have hzS_neg : halfPoleS E σ < 0 := halfPoleS_neg hE σ
  have hwAθ : halfRescaledWA α E Δ σ < halfSaddleW θ := by
    rwa [(halfRescaledWA_eq_w0_iff hα hE Δ σ).mpr hΔ]
  set δ : ℝ := halfSaddleX α E Δ σ θ
  have hAδ : halfPoleA α E Δ σ < δ :=
    (lt_halfSaddleX_iff hα E Δ σ θ (halfPoleA α E Δ σ)).mpr
      (by simpa [halfRescaledWA_def] using hwAθ)
  have hδ0 : 0 < δ := hzA0 ▸ hAδ
  have hδ_z2 : halfBranchZ2 α E Δ σ < δ := (halfBranchZ2_neg hα.le E Δ σ).trans hδ0
  have hδS : δ ≠ halfPoleS E σ := (hzS_neg.trans hδ0).ne'
  have hθM : θ ≠ halfThetaM E Δ := fun h ↦ by
    rw [h, halfSaddleW_halfThetaM hα.ne' E Δ σ] at hwAθ
    exact hwAθ.false
  have hΦ : halfPhasePhi θ (halfRescaledWReal α E Δ σ δ) + θ * ((E + Δ) / 2) <
      halfRescaledWA α E Δ σ := by
    rw [halfRescaledWReal_halfSaddleX hα.ne' E Δ σ θ, ← halfPhaseMax_def]
    exact halfPhaseMax_lt_wA_of_ne hα.ne' hED.le σ hθ hθM
  have hhA := tendsto_re_verticalLineIntegral_halfLaplaceHExt_div_poleA_zero hα hED.le σ θ δ hθ
    hδ_z2 hδ0.ne' hδS hAδ.ne' hΦ
  simp only [hzA0, zero_mul, zero_sub] at hhA
  have hh : Tendsto (fun t : ℝ ↦
      (verticalLineIntegral δ (fun z : ℂ ↦ Complex.exp (z * (t : ℂ)) *
        halfLaplaceHExt α E Δ σ (halfStepIndex α E Δ θ t) z)).re /
      (t * Real.exp (-(halfStepIndex α E Δ θ t : ℝ) * E))) atTop (𝓝 0) := by
    have hprod := tendsto_inv_atTop_zero.mul hhA
    rw [zero_mul] at hprod
    refine hprod.congr' (eventually_atTop.mpr ⟨1, fun t _ ↦ ?_⟩)
    dsimp only
    simp_rw [← neg_mul]
    set V := (verticalLineIntegral δ (fun z : ℂ ↦ Complex.exp (z * (t : ℂ)) *
      halfLaplaceHExt α E Δ σ (halfStepIndex α E Δ θ t) z)).re
    set E_k := Real.exp (-(halfStepIndex α E Δ θ t : ℝ) * E)
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_left_comm]
  set cS : ℝ := (halfPoleS E σ + Real.exp σ) / halfPoleS E σ ^ 2
  have hell : Tendsto (fun t : ℝ ↦
      bromwichHalfPlaneReal δ (halfLaplaceEll α E Δ σ (halfStepIndex α E Δ θ t)) t /
        (t * Real.exp (-(halfStepIndex α E Δ θ t : ℝ) * E)))
      atTop (𝓝 (steadySignalFrac E σ)) := by
    have hexp_lim : Tendsto (fun t : ℝ ↦ cS * ((Real.exp (halfPoleS E σ * t) - 1) * t⁻¹))
        atTop (𝓝 0) := by
      have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (halfPoleS E σ * t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          (Tendsto.const_mul_atTop_of_neg (by simpa using hzS_neg) tendsto_id)
      have hsub := (hexp0.sub_const 1).mul tendsto_inv_atTop_zero
      simpa using hsub.const_mul cS
    have hsum : Tendsto (fun t : ℝ ↦
        steadySignalFrac E σ + cS * ((Real.exp (halfPoleS E σ * t) - 1) * t⁻¹))
        atTop (𝓝 (steadySignalFrac E σ)) := by
      simpa using tendsto_const_nhds.add hexp_lim
    refine hsum.congr' (eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩)
    have ht0 : 0 < t := by linarith
    dsimp only
    rw [bromwichHalfPlaneReal_halfLaplaceEll_crit hα hE hΔ hδ0 ht0.le]
    set E_k : ℝ := Real.exp (-(halfStepIndex α E Δ θ t : ℝ) * E)
    have hEk0 : E_k ≠ 0 := Real.exp_ne_zero _
    have ht_ne : t ≠ 0 := ht0.ne'
    dsimp only [cS]
    field_simp [hEk0, ht_ne]
  have hcongr : ∀ᶠ t in atTop,
      halfC (halfLineSol α E Δ σ t) (halfStepIndex α E Δ θ t) /
          (t * Real.exp (-(halfStepIndex α E Δ θ t : ℝ) * E)) =
        bromwichHalfPlaneReal δ (halfLaplaceEll α E Δ σ (halfStepIndex α E Δ θ t)) t /
          (t * Real.exp (-(halfStepIndex α E Δ θ t : ℝ) * E)) +
        (verticalLineIntegral δ (fun z : ℂ ↦ Complex.exp (z * (t : ℂ)) *
          halfLaplaceHExt α E Δ σ (halfStepIndex α E Δ θ t) z)).re /
          (t * Real.exp (-(halfStepIndex α E Δ θ t : ℝ) * E)) := by
    refine eventually_atTop.mpr ⟨0, fun t ht ↦ ?_⟩
    rw [halfC_halfLineSol_eq_bromwichHalfPlaneReal hα hE hED hδ0 ht,
      bromwichHalfPlaneReal_halfLaplaceCExt_eq_add hα hE hED hδ0 hAδ.ne',
      bromwichHalfPlaneReal_halfLaplaceH_eq_HExt hα hδ0 hAδ.ne' hE, add_div]
  simpa using (hell.add hh).congr' (hcongr.mono fun _ h ↦ h.symm)

end CriticalAsymptotics

section CriticalErrataAndRefutations

/-- Exact critical value $w_0 = w_A = \cosh((E + \Delta_c)/2)$ (correcting line 1660 of
`main.tex`, which asserts $w_0 = \cosh(E)$). -/
theorem critDelta_rescaledWZero_eq {α E Δ σ : ℝ} (hα : 0 < α) (hE : 0 < E)
    (hΔ : Δ = critDelta α E σ) :
    halfRescaledWZero α E Δ σ = Real.cosh ((E + Δ) / 2) := by
  rw [← (halfRescaledWA_eq_w0_iff hα hE Δ σ).mpr hΔ, halfRescaledWA_eq hα.ne']

private lemma cosh_strictMonoOn_nonneg_crit : StrictMonoOn Real.cosh (Ici 0) := by
  intro a ha b hb hab
  rw [Real.cosh_eq, Real.cosh_eq]
  have h1 : Real.exp (-a) = (Real.exp a)⁻¹ := Real.exp_neg a
  have h2 : Real.exp (-b) = (Real.exp b)⁻¹ := Real.exp_neg b
  have ha1 : 1 ≤ Real.exp a := Real.one_le_exp ha
  have hlt : Real.exp a < Real.exp b := Real.exp_lt_exp.mpr hab
  have ha0 : 0 < Real.exp a := Real.exp_pos a
  have hb0 : 0 < Real.exp b := Real.exp_pos b
  have hdiff : (Real.exp b + (Real.exp b)⁻¹) - (Real.exp a + (Real.exp a)⁻¹) =
      (Real.exp b - Real.exp a) * (1 - (Real.exp a * Real.exp b)⁻¹) := by
    field_simp [ha0.ne', hb0.ne']; ring
  have hprod_gt1 : 1 < Real.exp a * Real.exp b := by nlinarith
  have hpos : 0 < (Real.exp b - Real.exp a) * (1 - (Real.exp a * Real.exp b)⁻¹) :=
    mul_pos (sub_pos.mpr hlt) (sub_pos.mpr (inv_lt_one_of_one_lt₀ hprod_gt1))
  rw [h1, h2]; linarith

/-- Counterexample to $w_0 = \cosh(E)$ at `main.tex:1660`: at $(\alpha, E, \sigma) = (1, 1, 0)$,
$0 < \Delta_c < 1$, so $w_0 = \cosh((1 + \Delta_c)/2) < \cosh(1)$. -/
theorem critDelta_rescaledWZero_ne_cosh_E_erratum :
    let Δ := critDelta 1 1 0
    halfRescaledWZero 1 1 Δ 0 < Real.cosh 1 ∧ halfRescaledWZero 1 1 Δ 0 ≠ Real.cosh 1 := by
  set Δ := critDelta 1 1 0
  have hΔ0 : 0 < Δ := critDelta_pos zero_lt_one zero_lt_one 0
  have he_gt2 : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero (α := ℝ))]
  have hΔ_lt1 : Δ < 1 := by
    have hE1 : 0 < Real.exp 1 - 1 := by linarith
    dsimp only [Δ]; rw [critDelta_def, Real.exp_zero, one_mul]
    rw [Real.log_lt_iff_lt_exp (by positivity)]
    rw [add_div' _ _ _ hE1.ne', div_lt_iff₀ hE1]
    nlinarith
  have hlt : (1 + Δ) / 2 < 1 := by linarith
  have hnn : 0 ≤ (1 + Δ) / 2 := by linarith
  have hcosh_lt : Real.cosh ((1 + Δ) / 2) < Real.cosh 1 :=
    cosh_strictMonoOn_nonneg_crit hnn zero_le_one hlt
  have hw0 : halfRescaledWZero 1 1 Δ 0 = Real.cosh ((1 + Δ) / 2) :=
    critDelta_rescaledWZero_eq zero_lt_one zero_lt_one rfl
  rw [← hw0] at hcosh_lt
  exact ⟨hcosh_lt, hcosh_lt.ne⟩

/-- Counterexample for Theorem `theo:half line asymptotics delta crit` at $\theta = 0$
(`main.tex:1649`): at $(\alpha, E, \sigma) = (1, 1, 0)$ with $\Delta = \Delta_c$, $n_0(t)$ converges
to $\overline{n}_S \frac{e^{\Delta_c}(e - 1)}{e^{1 + \Delta_c} - 1} \ne
\overline{n}_S (1 - \frac{1}{2 e})$. -/
theorem halfLine_crit_theta_zero_erratum :
    let Δ := critDelta 1 1 0
    let L := steadySignalFrac 1 0 *
      (Real.exp (-0) * Real.exp Δ * (Real.exp 1 - 1) / (Real.exp (1 + Δ) - 1))
    L ≠ steadySignalFrac 1 0 * (1 - 1 / (2 * 1 * Real.exp 1)) ∧
      Tendsto (fun t : ℝ ↦ halfC (halfLineSol 1 1 Δ 0 t) 0) atTop (𝓝 L) := by
  set Δ := critDelta 1 1 0
  set L := steadySignalFrac 1 0 *
    (Real.exp (-0) * Real.exp Δ * (Real.exp 1 - 1) / (Real.exp (1 + Δ) - 1))
  have hΔ0 : 0 < Δ := critDelta_pos zero_lt_one zero_lt_one 0
  have he_gt : (27 : ℝ) / 10 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hE1 : Real.exp 1 - 1 ≠ 0 := by linarith
  have hED1 : 0 < Real.exp (1 + Δ) - 1 := by
    linarith [Real.one_lt_exp_iff.mpr (by linarith : (0 : ℝ) < 1 + Δ)]
  have hexpΔ : Real.exp Δ = Real.exp 1 / (Real.exp 1 - 1) := by
    have h := exp_critDelta zero_lt_one zero_lt_one (0 : ℝ)
    rw [Real.exp_zero, one_mul] at h
    dsimp only [Δ]; rw [h]
    field_simp [hE1]; ring
  have hexp1Δ : Real.exp (1 + Δ) = Real.exp 1 ^ 2 / (Real.exp 1 - 1) := by
    rw [Real.exp_add, hexpΔ]; ring
  have hS0 : steadySignalFrac 1 0 ≠ 0 := (steadySignalFrac_pos zero_lt_one 0).ne'
  have hquad_pos : 0 < Real.exp 1 ^ 2 - 3 * Real.exp 1 + 1 := by
    have h1 : (12 : ℝ) / 10 < Real.exp 1 - 3 / 2 := by linarith
    nlinarith [sq_nonneg (Real.exp 1 - 3 / 2 - 12 / 10)]
  have hne : L ≠ steadySignalFrac 1 0 * (1 - 1 / (2 * 1 * Real.exp 1)) := by
    intro heq
    have hfrac : Real.exp (-0) * Real.exp Δ * (Real.exp 1 - 1) / (Real.exp (1 + Δ) - 1) =
        1 - 1 / (2 * 1 * Real.exp 1) := mul_left_cancel₀ hS0 heq
    rw [neg_zero, Real.exp_zero, one_mul, hexpΔ, hexp1Δ] at hfrac
    have he_ne : Real.exp 1 ≠ 0 := Real.exp_ne_zero 1
    have hden_ne : Real.exp 1 ^ 2 / (Real.exp 1 - 1) - 1 ≠ 0 := by
      rw [← hexp1Δ]; exact hED1.ne'
    have hquad2_ne : Real.exp 1 ^ 2 - (Real.exp 1 - 1) ≠ 0 := by nlinarith
    have hpoly : Real.exp 1 ^ 2 - 3 * Real.exp 1 + 1 = 0 := by
      have h' := hfrac
      field_simp [hE1, he_ne, hden_ne, hquad2_ne] at h'
      linear_combination h'
    linarith
  exact ⟨hne, tendsto_halfC_crit_zero zero_lt_one zero_lt_one rfl⟩

/-- Universal standard-Lean-axioms refutation of Theorem
`theo:half line asymptotics delta crit`, Item 1 (`\eqref{asympt half crit thetha small}`,
`main.tex:1647-1650`, `arXiv:2508.19983`): for ALL $\alpha, E > 0$, $\sigma \in \mathbb{R}$,
$\Delta = \Delta_c$, and $\theta > 0$ satisfying $w_\theta < w_S$, the ratio
$n_{\lfloor \theta \tau \rfloor}(t) / e^{-k E}$ diverges to $+\infty$ (due to the linear $k$-growth
from the double pole at $z = 0$), refuting the claimed finite limit
$\overline{n}_S (1 - 1 / (2\alpha e^E))$. -/
theorem halfLine_crit_item1_refuted {α E Δ σ θ : ℝ} (hα : 0 < α) (hE : 0 < E)
    (hΔ : Δ = critDelta α E σ) (hθ : 0 < θ) (hwθS : halfSaddleW θ < halfRescaledWS α E Δ σ) :
    Tendsto (fun t : ℝ ↦
        halfC (halfLineSol α E Δ σ t) (halfStepIndex α E Δ θ t) /
          Real.exp (-(halfStepIndex α E Δ θ t : ℝ) * E))
      atTop atTop ∧
    ¬ Tendsto (fun t : ℝ ↦
        halfC (halfLineSol α E Δ σ t) (halfStepIndex α E Δ θ t) /
          Real.exp (-(halfStepIndex α E Δ θ t : ℝ) * E))
      atTop (𝓝 (steadySignalFrac E σ * (1 - 1 / (2 * α * Real.exp E)))) := by
  have hΔ0 : 0 < Δ := hΔ ▸ critDelta_pos hα hE σ
  have hED : 0 < E + Δ := add_pos hE hΔ0
  have hwθ0 : halfSaddleW θ < halfRescaledWZero α E Δ σ :=
    hwθS.trans (halfRescaledWS_lt_w0 hα hE Δ σ)
  have hmain := tendsto_halfC_crit_small hα hE hΔ hθ hwθ0
  set L : ℝ := steadySignalFrac E σ / (α * (Real.exp (E + Δ) - 1))
  have hL_pos : 0 < L :=
    div_pos (steadySignalFrac_pos hE σ)
      (mul_pos hα (sub_pos.mpr (Real.one_lt_exp_iff.mpr hED)))
  have hk_cast : Tendsto (fun t : ℝ ↦ (halfStepIndex α E Δ θ t : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_halfStepIndex_atTop hα hθ E Δ)
  have hprod : Tendsto (fun t : ℝ ↦
      (halfC (halfLineSol α E Δ σ t) (halfStepIndex α E Δ θ t) /
        ((halfStepIndex α E Δ θ t : ℝ) * Real.exp (-(halfStepIndex α E Δ θ t : ℝ) * E))) *
      (halfStepIndex α E Δ θ t : ℝ)) atTop atTop :=
    Tendsto.pos_mul_atTop hL_pos hmain hk_cast
  have htop : Tendsto (fun t : ℝ ↦
      halfC (halfLineSol α E Δ σ t) (halfStepIndex α E Δ θ t) /
        Real.exp (-(halfStepIndex α E Δ θ t : ℝ) * E)) atTop atTop := by
    refine hprod.congr' ?_
    have hk_ev : ∀ᶠ t : ℝ in atTop, 1 ≤ halfStepIndex α E Δ θ t :=
      (tendsto_halfStepIndex_atTop hα hθ E Δ).eventually (eventually_ge_atTop 1)
    filter_upwards [hk_ev] with t hk1
    have hk0 : (halfStepIndex α E Δ θ t : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hk1)).ne'
    have hEk0 : Real.exp (-(halfStepIndex α E Δ θ t : ℝ) * E) ≠ 0 := Real.exp_ne_zero _
    field_simp [hk0, hEk0]
  exact ⟨htop, not_tendsto_nhds_const_of_tendsto_atTop _ htop⟩

/-- Non-vacuity of the standing hypotheses of `halfLine_crit_item1_refuted`: at
$(\alpha, E, \sigma, \theta) = (10, 2, 0, 1/10)$, $w_\theta < w_S$. -/
theorem halfLine_crit_item1_hypotheses_nonvacuous :
    let Δ := critDelta 10 2 0
    (0 : ℝ) < 10 ∧ (0 : ℝ) < 2 ∧ (0 : ℝ) < 1 / 10 ∧
      halfSaddleW (1 / 10) < halfRescaledWS 10 2 Δ 0 := by
  set Δ := critDelta 10 2 0
  have he_gt : (27 : ℝ) / 10 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he2_gt : (7 : ℝ) < Real.exp 2 := by
    have hsq : Real.exp 2 = Real.exp 1 ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
    nlinarith
  have hΔ_pos : 0 < Δ := critDelta_pos (by norm_num) (by norm_num) 0
  have hΔ_lt : Δ < 1 / 10 := by
    have hE2 : 0 < Real.exp 2 - 1 := by linarith
    have harg_pos : 0 < 1 + 1 / (10 * (Real.exp 2 - 1)) := by positivity
    have harg_lt : 1 + 1 / (10 * (Real.exp 2 - 1)) < 61 / 60 := by
      have h60 : (60 : ℝ) < 10 * (Real.exp 2 - 1) := by linarith
      have hinv : 1 / (10 * (Real.exp 2 - 1)) < 1 / 60 :=
        one_div_lt_one_div_of_lt (by norm_num) h60
      linarith
    have hexp_gt : (61 : ℝ) / 60 < Real.exp (1 / 10) := by
      linarith [Real.add_one_lt_exp (by norm_num : (1 / 10 : ℝ) ≠ 0)]
    dsimp only [Δ]; rw [critDelta_def, Real.exp_zero]
    rw [Real.log_lt_iff_lt_exp harg_pos]
    linarith
  have hcosh_gt : (120 : ℝ) / 100 < Real.cosh ((2 - Δ) / 2) := by
    have hm19 : (19 : ℝ) / 20 < (2 - Δ) / 2 := by linarith
    have hexp_m : (19 : ℝ) / 20 ≤ Real.exp (-1 / 20) := by
      linarith [Real.add_one_le_exp (-1 / 20 : ℝ)]
    have hexp_19 : (25 : ℝ) / 10 < Real.exp (19 / 20) := by
      have hsplit : Real.exp (19 / 20) = Real.exp 1 * Real.exp (-1 / 20) := by
        rw [← Real.exp_add]; congr 1; norm_num
      rw [hsplit]
      nlinarith
    have hexp_gt_19 : (25 : ℝ) / 10 < Real.exp ((2 - Δ) / 2) :=
      hexp_19.trans (Real.exp_lt_exp.mpr hm19)
    have hexp_neg_pos : 0 < Real.exp (-((2 - Δ) / 2)) := Real.exp_pos _
    rw [Real.cosh_eq]
    linarith
  have hneg_lt : Real.exp (-((2 + Δ) / 2)) / (2 * 10 * (1 - Real.exp (-2))) < 7 / 100 := by
    have he_inv2 : Real.exp (-2) < 1 / 7 := by
      rw [Real.exp_neg, inv_lt_iff_one_lt_mul₀ (by linarith)]
      linarith
    have hden_gt : (15 : ℝ) < 2 * 10 * (1 - Real.exp (-2)) := by linarith
    have hnum_lt : Real.exp (-((2 + Δ) / 2)) < 1 := by
      rw [Real.exp_lt_one_iff]; linarith
    have h1 : Real.exp (-((2 + Δ) / 2)) / (2 * 10 * (1 - Real.exp (-2))) <
        1 / (2 * 10 * (1 - Real.exp (-2))) :=
      div_lt_div_of_pos_right hnum_lt (by linarith)
    have h2 : 1 / (2 * 10 * (1 - Real.exp (-2))) < 1 / 15 :=
      one_div_lt_one_div_of_lt (by norm_num) hden_gt
    linarith
  have hwθ_lt : halfSaddleW (1 / 10) < 11 / 10 := by
    rw [halfSaddleW_def, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 11 / 10)]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  have hwS_eq := halfRescaledWS_eq (by norm_num : (10 : ℝ) ≠ 0) 2 Δ 0
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  linarith [hwθ_lt, hwS_eq, hcosh_gt, hneg_lt]

/-- Universal standard-Lean-axioms refutation of Theorem
`theo:half line asymptotics delta crit`, Item 2 (`\eqref{asympt half crit thetha large}`,
`main.tex:1651-1654`, `arXiv:2508.19983`): for ALL $\alpha, E > 0$, $\sigma \in \mathbb{R}$,
and $\Delta = \Delta_c$, there exists $\theta > 0$ with $w_\theta > w_S$ such that under ALL
three mathematical readings of $\varphi(\sqrt{1 + \theta^2})$,
$n_{\lfloor \theta \tau \rfloor}(t) / \exp(k(\log \varphi_{\text{reading}} - E)) \to +\infty$,
refuting the claimed limit $0$. -/
theorem halfLine_crit_item2_refuted {α E Δ σ : ℝ} (hα : 0 < α) (hE : 0 < E)
    (hΔ : Δ = critDelta α E σ) :
    ∃ θ : ℝ, 0 < θ ∧ halfRescaledWS α E Δ σ < halfSaddleW θ ∧
      (∀ φθ : ℝ,
        φθ = phiRate α E Δ (halfSaddleW θ) ∨
        φθ = halfPhiReal α E Δ σ (halfSaddleW θ) ∨
        φθ = halfPhiReal α E Δ σ (halfSaddleX α E Δ σ θ) →
        Tendsto (fun t : ℝ ↦
          halfC (halfLineSol α E Δ σ t) (halfStepIndex α E Δ θ t) /
            Real.exp ((halfStepIndex α E Δ θ t : ℝ) * (Real.log φθ - E)))
          atTop atTop ∧
        ¬ Tendsto (fun t : ℝ ↦
          halfC (halfLineSol α E Δ σ t) (halfStepIndex α E Δ θ t) /
            Real.exp ((halfStepIndex α E Δ θ t : ℝ) * (Real.log φθ - E)))
          atTop (𝓝 0)) := by
  have hΔ0 : 0 < Δ := hΔ ▸ critDelta_pos hα hE σ
  have hED : 0 < E + Δ := add_pos hE hΔ0
  have hzA0 : halfPoleA α E Δ σ = 0 := (halfPoleA_eq_zero_iff hα hE Δ σ).mpr hΔ
  set B : ℝ := max (halfRescaledWZero α E Δ σ) σ
  set θ : ℝ := max (halfThetaM E Δ) (max 0 B) + 1
  have hθ : 0 < θ := by
    have h0 : 0 ≤ max (halfThetaM E Δ) (max 0 B) := (le_max_left 0 B).trans (le_max_right _ _)
    dsimp only [θ]; linarith
  have hθ_gt_B : B < θ := lt_of_le_of_lt ((le_max_right 0 B).trans (le_max_right _ _))
    (by dsimp only [θ]; linarith)
  have hwθ_gt_θ : θ < halfSaddleW θ := by
    rw [halfSaddleW_def]
    nth_rw 1 [← Real.sqrt_sq hθ.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  have hw0θ : halfRescaledWZero α E Δ σ < halfSaddleW θ :=
    ((le_max_left _ _).trans_lt hθ_gt_B).trans hwθ_gt_θ
  have hσ_lt : σ < halfSaddleW θ := ((le_max_right _ _).trans_lt hθ_gt_B).trans hwθ_gt_θ
  have hwSθ : halfRescaledWS α E Δ σ < halfSaddleW θ :=
    (halfRescaledWS_lt_w0 hα hE Δ σ).trans hw0θ
  have hwAθ : halfRescaledWA α E Δ σ < halfSaddleW θ := by
    rwa [(halfRescaledWA_eq_w0_iff hα hE Δ σ).mpr hΔ]
  have hmain := tendsto_halfC_crit_large hα hE hΔ hθ.le hw0θ
  have hss_pos : 0 < steadySignalFrac E σ := steadySignalFrac_pos hE σ
  refine ⟨θ, hθ, hwSθ, fun φθ hφ_cases ↦ ?_⟩
  have hφ_bounds : 0 < φθ ∧ φθ < 1 := by
    rcases hφ_cases with rfl | rfl | rfl
    · refine ⟨phiRate_pos hα E Δ _, (phiRate_lt_one_iff hα hE Δ _).mpr ?_⟩
      have hexp : Real.exp σ < Real.exp (halfSaddleW θ) := Real.exp_lt_exp.mpr hσ_lt
      have hE1 : 0 < Real.exp E - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hE)
      have hdiv : Real.exp σ / (α * (Real.exp E - 1)) <
          Real.exp (halfSaddleW θ) / (α * (Real.exp E - 1)) :=
        div_lt_div_of_pos_right hexp (mul_pos hα hE1)
      rw [hΔ, critDelta_def, critDelta_def]
      exact Real.log_lt_log (by positivity) (by linarith)
    · have hz2_lt : halfBranchZ2 α E Δ σ < halfSaddleW θ :=
        (halfBranchZ2_neg hα.le E Δ σ).trans (zero_lt_one.trans_le (one_le_halfSaddleW θ))
      have hA_lt : halfPoleA α E Δ σ < halfSaddleW θ := by
        rw [hzA0]; exact zero_lt_one.trans_le (one_le_halfSaddleW θ)
      exact ⟨halfPhiReal_pos_of_le hα E Δ σ hz2_lt.le,
        (halfPhiReal_lt_one_iff hα hED.le σ hz2_lt.le).mpr hA_lt⟩
    · have hz2_lt : halfBranchZ2 α E Δ σ < halfSaddleX α E Δ σ θ :=
        halfBranchZ2_lt_halfSaddleX hα E Δ σ hθ.ne'
      have hA_lt : halfPoleA α E Δ σ < halfSaddleX α E Δ σ θ :=
        (lt_halfSaddleX_iff hα E Δ σ θ (halfPoleA α E Δ σ)).mpr
          (by simpa [halfRescaledWA_def] using hwAθ)
      exact ⟨halfPhiReal_pos_of_le hα E Δ σ hz2_lt.le,
        (halfPhiReal_lt_one_iff hα hED.le σ hz2_lt.le).mpr hA_lt⟩
  have hlog_neg : Real.log φθ < 0 := Real.log_neg hφ_bounds.1 hφ_bounds.2
  have hfactor : Tendsto (fun t : ℝ ↦
      (t * Real.exp (-(halfStepIndex α E Δ θ t : ℝ) * E)) /
        Real.exp ((halfStepIndex α E Δ θ t : ℝ) * (Real.log φθ - E))) atTop atTop := by
    refine tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨0, fun t ht ↦ ?_⟩) tendsto_id
    have hmul : (t * Real.exp (-(halfStepIndex α E Δ θ t : ℝ) * E)) /
          Real.exp ((halfStepIndex α E Δ θ t : ℝ) * (Real.log φθ - E)) =
        t * Real.exp ((halfStepIndex α E Δ θ t : ℝ) * (-Real.log φθ)) := by
      rw [mul_div_assoc, ← Real.exp_sub]; congr 2; ring
    have hexp1 : 1 ≤ Real.exp ((halfStepIndex α E Δ θ t : ℝ) * (-Real.log φθ)) :=
      Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) (neg_nonneg.mpr hlog_neg.le))
    dsimp only [id_eq]
    rw [hmul]
    exact le_mul_of_one_le_right ht hexp1
  have htop : Tendsto (fun t : ℝ ↦
      halfC (halfLineSol α E Δ σ t) (halfStepIndex α E Δ θ t) /
        Real.exp ((halfStepIndex α E Δ θ t : ℝ) * (Real.log φθ - E))) atTop atTop := by
    have hprod := Tendsto.pos_mul_atTop hss_pos hmain hfactor
    refine hprod.congr' (eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩)
    dsimp only
    have ht0 : t ≠ 0 := by linarith
    have hEk0 : Real.exp (-(halfStepIndex α E Δ θ t : ℝ) * E) ≠ 0 := Real.exp_ne_zero _
    rw [div_mul_div_cancel₀ (mul_ne_zero ht0 hEk0)]
  exact ⟨htop, not_tendsto_nhds_const_of_tendsto_atTop _ htop⟩

/-- Simultaneous concrete rational-parameter non-vacuity witness showing that the standing
hypotheses across all six half-line asymptotic regimes (`subcrit`, `subcrit_zero`,
`supercrit_small`, `supercrit_large`, `crit_small`, `crit_large`) are simultaneously
inhabited. -/
theorem halfLine_standing_hypotheses_nonvacuous :
    ((0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 + 1 / 2 ∧
      (1 : ℝ) / 2 < critDelta 1 1 1 ∧ (0 : ℝ) < 1) ∧
    (critDelta 1 1 0 < 1 ∧ halfRescaledWS 1 1 1 0 < halfSaddleW (1 / 2) ∧
      halfSaddleW (1 / 2) < halfRescaledWZero 1 1 1 0) ∧
    (critDelta 1 1 0 < 2 ∧ halfRescaledWA 1 1 2 0 < halfSaddleW 10) ∧
    (halfSaddleW (1 / 10) < halfRescaledWS 10 2 (critDelta 10 2 0) 0) ∧
    (halfRescaledWZero 1 1 (critDelta 1 1 0) 0 < halfSaddleW 10) := by
  have he_lt3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have he_gt2 : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero (α := ℝ))]
  have hsub : (1 : ℝ) / 2 < critDelta 1 1 1 := by
    have hE1 : 0 < Real.exp 1 - 1 := by linarith
    have hexp_half : Real.exp (1 / 2) < 2 := by
      have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
        rw [sq, ← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have harg_gt : 2 < 1 + Real.exp 1 / (Real.exp 1 - 1) := by
      have : 1 < Real.exp 1 / (Real.exp 1 - 1) := (one_lt_div hE1).mpr (by linarith)
      linarith
    rw [critDelta_def, one_mul, Real.lt_log_iff_exp_lt (by linarith)]
    exact hexp_half.trans harg_gt
  have hmid := halfLine_supercrit_mid_nonzero_erratum
  have hsuper_lt : critDelta 1 1 0 < 2 := hmid.1.trans (by norm_num)
  have hwA_large : halfRescaledWA 1 1 2 0 < halfSaddleW 10 := by
    rw [halfRescaledWA_eq one_ne_zero, Real.cosh_eq]
    have h12 : (1 + 2 : ℝ) / 2 = 1 + 1 / 2 := by norm_num
    have hexp_half : Real.exp (1 / 2) < 2 := by
      have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
        rw [sq, ← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hexp_32 : Real.exp ((1 + 2 : ℝ) / 2) < 6 := by
      rw [h12, Real.exp_add]
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hexp_neg : Real.exp (-((1 + 2 : ℝ) / 2)) < 1 := by
      rw [Real.exp_lt_one_iff]; norm_num
    have hcosh_lt : (Real.exp ((1 + 2 : ℝ) / 2) + Real.exp (-((1 + 2 : ℝ) / 2))) / 2 < 10 := by
      linarith
    have hw_gt10 : 10 < halfSaddleW 10 := by
      rw [halfSaddleW_def, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10)]
      exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
    exact hcosh_lt.trans hw_gt10
  have hcrit_small := halfLine_crit_item1_hypotheses_nonvacuous
  have hcrit_large : halfRescaledWZero 1 1 (critDelta 1 1 0) 0 < halfSaddleW 10 := by
    have hcosh1 : Real.cosh 1 < 10 := by
      rw [Real.cosh_eq]
      have hexp_neg : Real.exp (-1) < 1 := by rw [Real.exp_lt_one_iff]; norm_num
      linarith
    have hw_gt10 : 10 < halfSaddleW 10 := by
      rw [halfSaddleW_def, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10)]
      exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
    exact (critDelta_rescaledWZero_ne_cosh_E_erratum.1.trans hcosh1).trans hw_gt10
  exact ⟨⟨by norm_num, by norm_num, by norm_num, hsub, by norm_num⟩,
    ⟨hmid.1, hmid.2.1, hmid.2.2.1⟩, ⟨hsuper_lt, hwA_large⟩, hcrit_small.2.2.2, hcrit_large⟩

end CriticalErrataAndRefutations

end Papers.arxiv_2508_19983
