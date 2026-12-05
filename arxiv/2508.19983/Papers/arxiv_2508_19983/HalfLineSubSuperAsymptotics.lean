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

public import Papers.arxiv_2508_19983.HalfLineShiftBounds

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Subcritical and Supercritical Half-Line Asymptotics (Section 5)

This module proves the Section 5 subcritical (`theo:half line asymptotics delta subcrit`,
`main.tex:1319-1326`) and supercritical (`theo:half line asymptotics delta supercrit`,
`main.tex:1491-1504`) half-line asymptotics for $n_k(t)$ along $k = \lfloor \theta \tau \rfloor$,
together with local repairs and the standard-Lean-axioms refutation
`halfLine_supercrit_item2_refuted`.

## Main declarations

- `Papers.arxiv_2508_19983.tendsto_halfStepIndex_atTop`,
  `Papers.arxiv_2508_19983.tendsto_add_mul_exp_neg_mul_zero`,
  `Papers.arxiv_2508_19983.exp_mul_halfPhiReal_pow_div_phiRate_le`,
  `Papers.arxiv_2508_19983.exp_mul_halfPhiReal_pow_div_poleA_le`: shared step-index and
  steepest-descent phase comparison lemmas.
- `Papers.arxiv_2508_19983.tendsto_halfC_subcrit`,
  `Papers.arxiv_2508_19983.tendsto_halfC_subcrit_zero`,
  `Papers.arxiv_2508_19983.halfLine_subcrit_theta_zero_erratum`: subcritical asymptotics
  ($\theta > 0$), $\theta = 0$ repair, and counterexample at $\theta = 0$.
- `Papers.arxiv_2508_19983.tendsto_halfC_supercrit_zero`,
  `Papers.arxiv_2508_19983.halfLine_supercrit_theta_zero_erratum`,
  `Papers.arxiv_2508_19983.tendsto_halfC_supercrit_small`,
  `Papers.arxiv_2508_19983.tendsto_halfC_supercrit_mid`,
  `Papers.arxiv_2508_19983.tendsto_halfC_supercrit_large`: supercritical asymptotics across all
  speed regimes ($\theta = 0$, $0 < \theta$ with $w_\theta < w_0$, $w_0 < w_\theta$, and
  $w_A < w_\theta$).
- `Papers.arxiv_2508_19983.halfLine_supercrit_mid_nonzero_erratum`,
  `Papers.arxiv_2508_19983.halfLine_supercrit_item2_refuted`: threshold correction
  ($w_S \mapsto w_0$) and universal refutation of Item 2 of Theorem
  `theo:half line asymptotics delta supercrit` (`main.tex:1499-1502`).

## Source correspondence

In `main.tex` (`arXiv:2508.19983`), Section 5:
- Theorem `theo:half line asymptotics delta subcrit` (`\eqref{asympt half subc}`, lines
  1319–1326): `tendsto_halfC_subcrit`, `tendsto_halfC_subcrit_zero`.
- Theorem `theo:half line asymptotics delta supercrit` (`\eqref{asympt half superc thetha small}`,
  `\eqref{asympt half superc thetha large}`, lines 1491–1504): `tendsto_halfC_supercrit_small`,
  `tendsto_halfC_supercrit_mid`, `tendsto_halfC_supercrit_large`,
  `halfLine_supercrit_item2_refuted`.

## Formalization notes

In `main.tex`:
- Theorem `theo:half line asymptotics delta subcrit` (line 1320): for $\Delta \ne 0$ and
  $\theta = 0$, $n_0(t) \to A(0)(1 + B(0))\overline{n}_S \ne A(0)\overline{n}_S$
  (`tendsto_halfC_subcrit_zero`, `halfLine_subcrit_theta_zero_erratum`).
- Theorem `theo:half line asymptotics delta supercrit` (lines 1491–1504): at $\theta = 0$,
  $n_0(t) \to A(0)(1 + B(0))\overline{n}_S \ne A(0)B(0)\overline{n}_S$
  (`halfLine_supercrit_theta_zero_erratum`); the threshold separating the two regimes is
  $w_\theta \lessgtr w_0$ rather than $w_S$ (`halfLine_supercrit_mid_nonzero_erratum`); and Item 2
  divides by $\exp(k(\log \varphi(\sqrt{1+\theta^2}) - E))$, which diverges to $+\infty$ for
  large $\theta$ under all three readings of $\varphi(\sqrt{1+\theta^2})$
  (`halfLine_supercrit_item2_refuted`).
-/

public section

open Complex Filter MeasureTheory Set Topology

namespace Papers.arxiv_2508_19983

/-! ### Reusable Step-Index, Exponential-Decay, and Phase-Comparison Bounds -/

section AsymptoticHelpers

theorem tendsto_halfStepIndex_atTop {α θ : ℝ} (hα : 0 < α) (hθ : 0 < θ) (E Δ : ℝ) :
    Tendsto (halfStepIndex α E Δ θ) atTop atTop := by
  have hc : 0 < θ * (2 * α * Real.exp ((E + Δ) / 2)) := by positivity
  rw [Filter.tendsto_atTop]
  intro N
  refine Filter.eventually_atTop.mpr ⟨(N : ℝ) / (θ * (2 * α * Real.exp ((E + Δ) / 2))), ?_⟩
  intro t ht
  rw [halfStepIndex_def, halfTau_def]
  exact Nat.le_floor (by nlinarith [(div_le_iff₀ hc).mp ht])

theorem halfStepIndex_le_mul_tau {α θ : ℝ} (hα : 0 < α) (hθ : 0 ≤ θ) (E Δ : ℝ) {t : ℝ}
    (ht : 0 ≤ t) : (halfStepIndex α E Δ θ t : ℝ) ≤ θ * halfTau α E Δ t := by
  rw [halfStepIndex_def, halfTau_def]
  exact Nat.floor_le (mul_nonneg hθ (mul_nonneg (by positivity) ht))

theorem mul_tau_sub_one_lt_halfStepIndex (α E Δ θ t : ℝ) :
    θ * halfTau α E Δ t - 1 < (halfStepIndex α E Δ θ t : ℝ) := by
  rw [halfStepIndex_def]
  linarith [Nat.lt_floor_add_one (θ * halfTau α E Δ t)]

theorem tendsto_add_mul_exp_neg_mul_zero (a b : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ (a * t + b) * Real.exp (-c * t)) atTop (𝓝 0) := by
  have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-c * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc) tendsto_id)
  have ht0 : Tendsto (fun t : ℝ ↦ t * Real.exp (-c * t)) atTop (𝓝 0) := by
    have hc2 : 0 < c / 2 := half_pos hc
    have hdom : Tendsto (fun t : ℝ ↦ (c / 2)⁻¹ * Real.exp (-(c / 2) * t)) atTop (𝓝 0) := by
      have h' := Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc2) tendsto_id)
      simpa using h'.const_mul ((c / 2)⁻¹)
    refine squeeze_zero' ?_ ?_ hdom
    · exact eventually_atTop.mpr ⟨0, fun t ht ↦ mul_nonneg ht (Real.exp_pos _).le⟩
    · refine eventually_atTop.mpr ⟨0, fun t _ ↦ ?_⟩
      have h1 : (c / 2) * t ≤ Real.exp ((c / 2) * t) := by
        linarith [Real.add_one_le_exp ((c / 2) * t)]
      have h2 : t ≤ (c / 2)⁻¹ * Real.exp ((c / 2) * t) := (le_inv_mul_iff₀ hc2).mpr h1
      calc t * Real.exp (-c * t)
          ≤ ((c / 2)⁻¹ * Real.exp ((c / 2) * t)) * Real.exp (-c * t) :=
            mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
        _ = (c / 2)⁻¹ * Real.exp (-(c / 2) * t) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have heq : (fun t : ℝ ↦ (a * t + b) * Real.exp (-c * t)) =
      fun t : ℝ ↦ a * (t * Real.exp (-c * t)) + b * Real.exp (-c * t) := by ext t; ring
  rw [heq]
  simpa using (ht0.const_mul a).add (hexp0.const_mul b)

private lemma tendsto_zero_of_norm_le_const_exp_neg {f : ℝ → ℝ} {C c : ℝ} (hc : 0 < c)
    (hf : ∀ᶠ t in atTop, ‖f t‖ ≤ C * Real.exp (-c * t)) : Tendsto f atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hf ?_
  simpa using tendsto_add_mul_exp_neg_mul_zero 0 C hc

theorem exp_mul_halfPhiReal_pow_div_base_le {α : ℝ} (hα : 0 < α) (E Δ σ θ x y t : ℝ)
    (hθ : 0 ≤ θ) (ht : 0 ≤ t) (hx : halfBranchZ2 α E Δ σ ≤ x)
    (hy : halfBranchZ2 α E Δ σ ≤ y) :
    Real.exp (x * t - (halfStepIndex α E Δ θ t : ℝ) * E) *
        halfPhiReal α E Δ σ x ^ halfStepIndex α E Δ θ t /
      (Real.exp (y * t - (halfStepIndex α E Δ θ t : ℝ) * E) *
        halfPhiReal α E Δ σ y ^ halfStepIndex α E Δ θ t) ≤
      max (halfPhiReal α E Δ σ y / halfPhiReal α E Δ σ x) 1 *
        Real.exp (halfTau α E Δ t *
          (halfPhasePhi θ (halfRescaledWReal α E Δ σ x) -
            halfPhasePhi θ (halfRescaledWReal α E Δ σ y))) := by
  set k : ℕ := halfStepIndex α E Δ θ t
  set τ : ℝ := halfTau α E Δ t
  set φx : ℝ := halfPhiReal α E Δ σ x
  set φy : ℝ := halfPhiReal α E Δ σ y
  have hφx : 0 < φx := halfPhiReal_pos_of_le hα E Δ σ hx
  have hφy : 0 < φy := halfPhiReal_pos_of_le hα E Δ σ hy
  set r : ℝ := θ * τ - (k : ℝ)
  have hr0 : 0 ≤ r := sub_nonneg.mpr (halfStepIndex_le_mul_tau hα hθ E Δ ht)
  have hr1 : r ≤ 1 := by
    have hlt := mul_tau_sub_one_lt_halfStepIndex α E Δ θ t
    dsimp [r, τ, k] at hlt ⊢; linarith
  have hmx := mul_add_log_halfPhiReal_eq hα E Δ σ θ t hx
  have hmy := mul_add_log_halfPhiReal_eq hα E Δ σ θ t hy
  have hlhs : Real.exp (x * t - (k : ℝ) * E) * φx ^ k /
      (Real.exp (y * t - (k : ℝ) * E) * φy ^ k) =
      Real.exp (τ * (halfPhasePhi θ (halfRescaledWReal α E Δ σ x) -
        halfPhasePhi θ (halfRescaledWReal α E Δ σ y)) + r * Real.log (φy / φx)) := by
    have hpow_x : φx ^ k = Real.exp ((k : ℝ) * Real.log φx) := by
      rw [Real.exp_nat_mul, Real.exp_log hφx]
    have hpow_y : φy ^ k = Real.exp ((k : ℝ) * Real.log φy) := by
      rw [Real.exp_nat_mul, Real.exp_log hφy]
    rw [hpow_x, hpow_y, ← Real.exp_add, ← Real.exp_add, ← Real.exp_sub]
    congr 1
    have hlog_div : Real.log (φy / φx) = Real.log φy - Real.log φx :=
      Real.log_div hφy.ne' hφx.ne'
    have hsub : (x * t + θ * τ * Real.log φx) - (y * t + θ * τ * Real.log φy) =
        τ * (halfPhasePhi θ (halfRescaledWReal α E Δ σ x) -
          halfPhasePhi θ (halfRescaledWReal α E Δ σ y)) := by
      rw [hmx, hmy]; ring
    dsimp only [r] at hlog_div ⊢
    linear_combination hsub + r * (-hlog_div)
  have hr_bd : r * Real.log (φy / φx) ≤ max (Real.log (φy / φx)) 0 := by
    rcases le_total (Real.log (φy / φx)) 0 with hlog | hlog
    · exact (mul_nonpos_of_nonneg_of_nonpos hr0 hlog).trans (le_max_right _ _)
    · exact (mul_le_of_le_one_left hlog hr1).trans (le_max_left _ _)
  have hexp_max : Real.exp (max (Real.log (φy / φx)) 0) = max (φy / φx) 1 := by
    rw [Real.exp_strictMono.monotone.map_max, Real.exp_log (div_pos hφy hφx), Real.exp_zero]
  rw [hlhs, Real.exp_add, mul_comm (Real.exp _)]
  exact mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr hr_bd).trans_eq hexp_max)
    (Real.exp_pos _).le

theorem exp_mul_halfPhiReal_pow_div_phiRate_le {α : ℝ} (hα : 0 < α) (E Δ σ θ x t : ℝ)
    (hθ : 0 ≤ θ) (ht : 0 ≤ t) (hx : halfBranchZ2 α E Δ σ ≤ x) :
    Real.exp (x * t - (halfStepIndex α E Δ θ t : ℝ) * E) *
        halfPhiReal α E Δ σ x ^ halfStepIndex α E Δ θ t /
      Real.exp ((halfStepIndex α E Δ θ t : ℝ) * (Real.log (phiRate α E Δ σ) - E)) ≤
      max (phiRate α E Δ σ / halfPhiReal α E Δ σ x) 1 *
        Real.exp (halfTau α E Δ t *
          (halfPhasePhi θ (halfRescaledWReal α E Δ σ x) -
            halfPhasePhi θ (halfRescaledWZero α E Δ σ))) := by
  have hz2 : halfBranchZ2 α E Δ σ ≤ 0 := (halfBranchZ2_neg hα.le E Δ σ).le
  have h := exp_mul_halfPhiReal_pow_div_base_le hα E Δ σ θ x 0 t hθ ht hx hz2
  rw [halfPhiReal_zero, ← halfRescaledWZero_def] at h
  have hden : Real.exp (0 * t - (halfStepIndex α E Δ θ t : ℝ) * E) *
      phiRate α E Δ σ ^ halfStepIndex α E Δ θ t =
      Real.exp ((halfStepIndex α E Δ θ t : ℝ) * (Real.log (phiRate α E Δ σ) - E)) := by
    conv_lhs =>
      rw [← Real.exp_log (phiRate_pos hα E Δ σ), ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; ring
  rwa [hden] at h

theorem exp_mul_halfPhiReal_pow_div_poleA_le {α : ℝ} (hα : 0 < α) {E Δ : ℝ} (hED : 0 ≤ E + Δ)
    (σ θ x t : ℝ) (hθ : 0 ≤ θ) (ht : 0 ≤ t) (hx : halfBranchZ2 α E Δ σ ≤ x) :
    Real.exp (x * t - (halfStepIndex α E Δ θ t : ℝ) * E) *
        halfPhiReal α E Δ σ x ^ halfStepIndex α E Δ θ t /
      Real.exp (halfPoleA α E Δ σ * t - (halfStepIndex α E Δ θ t : ℝ) * E) ≤
      max (1 / halfPhiReal α E Δ σ x) 1 *
        Real.exp (halfTau α E Δ t *
          (halfPhasePhi θ (halfRescaledWReal α E Δ σ x) + θ * ((E + Δ) / 2) -
            halfRescaledWA α E Δ σ)) := by
  have hz2A : halfBranchZ2 α E Δ σ ≤ halfPoleA α E Δ σ := by
    rw [← one_le_halfRescaledWReal_iff hα E Δ σ, ← halfRescaledWA_def]
    exact one_le_halfRescaledWA hα E Δ σ
  have h := exp_mul_halfPhiReal_pow_div_base_le hα E Δ σ θ x (halfPoleA α E Δ σ) t hθ ht hx hz2A
  rw [halfPhiReal_halfPoleA hα hED σ, one_pow, mul_one, ← halfRescaledWA_def] at h
  have hwA := halfPhasePhi_wA_eq hα hED σ θ
  have hdiff : halfPhasePhi θ (halfRescaledWReal α E Δ σ x) -
      halfPhasePhi θ (halfRescaledWA α E Δ σ) =
      halfPhasePhi θ (halfRescaledWReal α E Δ σ x) + θ * ((E + Δ) / 2) -
        halfRescaledWA α E Δ σ := by
    linarith
  rwa [hdiff] at h

theorem tendsto_re_verticalLineIntegral_halfLaplaceHExt_div_phiRate_zero {α : ℝ} (hα : 0 < α)
    (E Δ σ θ x : ℝ) (hθ : 0 ≤ θ) (hx : halfBranchZ2 α E Δ σ < x) (hx0 : x ≠ 0)
    (hxS : x ≠ halfPoleS E σ) (hxA : x ≠ halfPoleA α E Δ σ)
    (hΦ : halfPhasePhi θ (halfRescaledWReal α E Δ σ x) <
      halfPhasePhi θ (halfRescaledWZero α E Δ σ)) :
    Tendsto (fun t : ℝ ↦
        (verticalLineIntegral x (fun z : ℂ ↦
          Complex.exp (z * (t : ℂ)) *
            halfLaplaceHExt α E Δ σ (halfStepIndex α E Δ θ t) z)).re /
        Real.exp ((halfStepIndex α E Δ θ t : ℝ) * (Real.log (phiRate α E Δ σ) - E)))
      atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := exists_norm_verticalLineIntegral_cexp_halfLaplaceHExt_le hα E Δ σ x hx hx0
    hxS hxA
  set M : ℝ := max (phiRate α E Δ σ / halfPhiReal α E Δ σ x) 1
  set c : ℝ := 2 * α * Real.exp ((E + Δ) / 2) *
    (halfPhasePhi θ (halfRescaledWZero α E Δ σ) - halfPhasePhi θ (halfRescaledWReal α E Δ σ x))
  have hc : 0 < c := mul_pos (by positivity) (sub_pos.mpr hΦ)
  refine tendsto_zero_of_norm_le_const_exp_neg (C := C * M) hc ?_
  refine eventually_atTop.mpr ⟨0, fun t ht ↦ ?_⟩
  set D : ℝ := Real.exp ((halfStepIndex α E Δ θ t : ℝ) * (Real.log (phiRate α E Δ σ) - E))
  have hD : 0 < D := Real.exp_pos _
  have hbd := exp_mul_halfPhiReal_pow_div_phiRate_le hα E Δ σ θ x t hθ ht hx.le
  have hexp_eq : halfTau α E Δ t * (halfPhasePhi θ (halfRescaledWReal α E Δ σ x) -
      halfPhasePhi θ (halfRescaledWZero α E Δ σ)) = -c * t := by
    rw [halfTau_def]; dsimp only [c]; ring
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hD]
  calc |(verticalLineIntegral x (fun z : ℂ ↦ Complex.exp (z * (t : ℂ)) *
            halfLaplaceHExt α E Δ σ (halfStepIndex α E Δ θ t) z)).re| / D
      ≤ ‖verticalLineIntegral x (fun z : ℂ ↦ Complex.exp (z * (t : ℂ)) *
            halfLaplaceHExt α E Δ σ (halfStepIndex α E Δ θ t) z)‖ / D :=
          div_le_div_of_nonneg_right (Complex.abs_re_le_norm _) hD.le
    _ ≤ (C * Real.exp (x * t - (halfStepIndex α E Δ θ t : ℝ) * E) *
            halfPhiReal α E Δ σ x ^ halfStepIndex α E Δ θ t) / D :=
          div_le_div_of_nonneg_right (hC _ t ht) hD.le
    _ = C * (Real.exp (x * t - (halfStepIndex α E Δ θ t : ℝ) * E) *
            halfPhiReal α E Δ σ x ^ halfStepIndex α E Δ θ t / D) := by ring
    _ ≤ C * (M * Real.exp (halfTau α E Δ t *
            (halfPhasePhi θ (halfRescaledWReal α E Δ σ x) -
              halfPhasePhi θ (halfRescaledWZero α E Δ σ)))) := by gcongr
    _ = (C * M) * Real.exp (-c * t) := by rw [hexp_eq]; ring

theorem tendsto_re_verticalLineIntegral_halfLaplaceHExt_div_poleA_zero {α E Δ : ℝ} (hα : 0 < α)
    (hED : 0 ≤ E + Δ) (σ θ x : ℝ) (hθ : 0 ≤ θ) (hx : halfBranchZ2 α E Δ σ < x) (hx0 : x ≠ 0)
    (hxS : x ≠ halfPoleS E σ) (hxA : x ≠ halfPoleA α E Δ σ)
    (hΦ : halfPhasePhi θ (halfRescaledWReal α E Δ σ x) + θ * ((E + Δ) / 2) <
      halfRescaledWA α E Δ σ) :
    Tendsto (fun t : ℝ ↦
        (verticalLineIntegral x (fun z : ℂ ↦
          Complex.exp (z * (t : ℂ)) *
            halfLaplaceHExt α E Δ σ (halfStepIndex α E Δ θ t) z)).re /
        Real.exp (halfPoleA α E Δ σ * t - (halfStepIndex α E Δ θ t : ℝ) * E))
      atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := exists_norm_verticalLineIntegral_cexp_halfLaplaceHExt_le hα E Δ σ x hx hx0
    hxS hxA
  set M : ℝ := max (1 / halfPhiReal α E Δ σ x) 1
  set c : ℝ := 2 * α * Real.exp ((E + Δ) / 2) *
    (halfRescaledWA α E Δ σ -
      (halfPhasePhi θ (halfRescaledWReal α E Δ σ x) + θ * ((E + Δ) / 2)))
  have hc : 0 < c := mul_pos (by positivity) (sub_pos.mpr hΦ)
  refine tendsto_zero_of_norm_le_const_exp_neg (C := C * M) hc ?_
  refine eventually_atTop.mpr ⟨0, fun t ht ↦ ?_⟩
  set D : ℝ := Real.exp (halfPoleA α E Δ σ * t - (halfStepIndex α E Δ θ t : ℝ) * E)
  have hD : 0 < D := Real.exp_pos _
  have hbd := exp_mul_halfPhiReal_pow_div_poleA_le hα hED σ θ x t hθ ht hx.le
  have hexp_eq : halfTau α E Δ t *
      (halfPhasePhi θ (halfRescaledWReal α E Δ σ x) + θ * ((E + Δ) / 2) -
        halfRescaledWA α E Δ σ) = -c * t := by
    rw [halfTau_def]; dsimp only [c]; ring
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hD]
  calc |(verticalLineIntegral x (fun z : ℂ ↦ Complex.exp (z * (t : ℂ)) *
            halfLaplaceHExt α E Δ σ (halfStepIndex α E Δ θ t) z)).re| / D
      ≤ ‖verticalLineIntegral x (fun z : ℂ ↦ Complex.exp (z * (t : ℂ)) *
            halfLaplaceHExt α E Δ σ (halfStepIndex α E Δ θ t) z)‖ / D :=
          div_le_div_of_nonneg_right (Complex.abs_re_le_norm _) hD.le
    _ ≤ (C * Real.exp (x * t - (halfStepIndex α E Δ θ t : ℝ) * E) *
            halfPhiReal α E Δ σ x ^ halfStepIndex α E Δ θ t) / D :=
          div_le_div_of_nonneg_right (hC _ t ht) hD.le
    _ = C * (Real.exp (x * t - (halfStepIndex α E Δ θ t : ℝ) * E) *
            halfPhiReal α E Δ σ x ^ halfStepIndex α E Δ θ t / D) := by ring
    _ ≤ C * (M * Real.exp (halfTau α E Δ t *
            (halfPhasePhi θ (halfRescaledWReal α E Δ σ x) + θ * ((E + Δ) / 2) -
              halfRescaledWA α E Δ σ))) := by gcongr
    _ = (C * M) * Real.exp (-c * t) := by rw [hexp_eq]; ring

end AsymptoticHelpers

/-! ### Subcritical Regime ($\Delta < \Delta_c$) -/

section SubcriticalAsymptotics

private lemma tendsto_ell_subcrit_div {α E Δ σ δ : ℝ} (hα : 0 < α) (hE : 0 < E)
    (hΔ : Δ < critDelta α E σ) (hδ : 0 < δ) (k : ℝ → ℕ) :
    Tendsto (fun t : ℝ ↦
        bromwichHalfPlaneReal δ (halfLaplaceEll α E Δ σ (k t)) t /
          Real.exp (-(k t : ℝ) * E))
      atTop (𝓝 (coeffAZero α E Δ σ * steadySignalFrac E σ)) := by
  have hzA_neg : halfPoleA α E Δ σ < 0 := (halfPoleA_lt_zero_iff hα hE Δ σ).mpr hΔ
  have hzS_neg : halfPoleS E σ < 0 := halfPoleS_neg hE σ
  set c₀ : ℝ := coeffAZero α E Δ σ * steadySignalFrac E σ
  by_cases hAS : halfPoleA α E Δ σ = halfPoleS E σ
  · set c₁ : ℝ := (halfPoleS E σ + Real.exp σ) / halfPoleS E σ
    have hcongr : ∀ᶠ t in atTop,
        bromwichHalfPlaneReal δ (halfLaplaceEll α E Δ σ (k t)) t / Real.exp (-(k t : ℝ) * E) =
          c₀ + (-c₀ + c₁ * t) * Real.exp (halfPoleS E σ * t) := by
      refine eventually_atTop.mpr ⟨0, fun t ht ↦ ?_⟩
      rw [bromwichHalfPlaneReal_halfLaplaceEll_subcrit_eq hα hE hΔ hAS hδ ht (k t)]
      have hexp_ne : Real.exp (-(k t : ℝ) * E) ≠ 0 := Real.exp_ne_zero _
      field_simp [hexp_ne]; ring
    have hrem : Tendsto (fun t : ℝ ↦ (-c₀ + c₁ * t) * Real.exp (halfPoleS E σ * t)) atTop
        (𝓝 0) := by
      have h' := tendsto_add_mul_exp_neg_mul_zero c₁ (-c₀) (neg_pos.mpr hzS_neg)
      refine h'.congr fun t ↦ ?_
      ring_nf
    have hadd : Tendsto (fun t : ℝ ↦ c₀ + (-c₀ + c₁ * t) * Real.exp (halfPoleS E σ * t))
        atTop (𝓝 c₀) := by
      simpa using tendsto_const_nhds.add hrem
    exact hadd.congr' (hcongr.mono fun _ h ↦ h.symm)
  · set cS : ℝ := (halfPoleS E σ - halfPoleA α E Δ σ)⁻¹ *
      ((halfPoleS E σ + Real.exp σ) / halfPoleS E σ)
    set cA : ℝ := (halfPoleA α E Δ σ + Real.exp σ) /
      (halfPoleA α E Δ σ * (halfPoleA α E Δ σ - halfPoleS E σ))
    have hcongr : ∀ᶠ t in atTop,
        bromwichHalfPlaneReal δ (halfLaplaceEll α E Δ σ (k t)) t / Real.exp (-(k t : ℝ) * E) =
          c₀ + cS * Real.exp (halfPoleS E σ * t) + cA * Real.exp (halfPoleA α E Δ σ * t) := by
      refine eventually_atTop.mpr ⟨0, fun t ht ↦ ?_⟩
      rw [bromwichHalfPlaneReal_halfLaplaceEll_subcrit_ne hα hE hΔ hAS hδ ht (k t)]
      have hexp_ne : Real.exp (-(k t : ℝ) * E) ≠ 0 := Real.exp_ne_zero _
      have hzS0 : halfPoleS E σ ≠ 0 := hzS_neg.ne
      have hzA0 : halfPoleA α E Δ σ ≠ 0 := hzA_neg.ne
      have hSA : halfPoleS E σ - halfPoleA α E Δ σ ≠ 0 := sub_ne_zero.mpr (Ne.symm hAS)
      have hAS' : halfPoleA α E Δ σ - halfPoleS E σ ≠ 0 := sub_ne_zero.mpr hAS
      dsimp only [c₀, cS, cA]
      field_simp [hexp_ne, hzS0, hzA0, hSA, hAS']
    have hS0 : Tendsto (fun t : ℝ ↦ cS * Real.exp (halfPoleS E σ * t)) atTop (𝓝 0) := by
      simpa using tendsto_add_mul_exp_neg_mul_zero 0 cS (neg_pos.mpr hzS_neg)
    have hA0 : Tendsto (fun t : ℝ ↦ cA * Real.exp (halfPoleA α E Δ σ * t)) atTop (𝓝 0) := by
      simpa using tendsto_add_mul_exp_neg_mul_zero 0 cA (neg_pos.mpr hzA_neg)
    have hadd : Tendsto (fun t : ℝ ↦
        c₀ + cS * Real.exp (halfPoleS E σ * t) + cA * Real.exp (halfPoleA α E Δ σ * t))
        atTop (𝓝 c₀) := by
      simpa using (tendsto_const_nhds.add hS0).add hA0
    exact hadd.congr' (hcongr.mono fun _ h ↦ h.symm)

private lemma tendsto_halfH_subcrit_sub_res {α E Δ σ θ : ℝ} (hα : 0 < α) (hE : 0 < E)
    (hED : 0 < E + Δ) (hΔ : Δ < critDelta α E σ) :
    Tendsto (fun t : ℝ ↦
        bromwichHalfPlaneReal 1 (halfLaplaceH α E Δ σ (halfStepIndex α E Δ θ t)) t /
          Real.exp (-(halfStepIndex α E Δ θ t : ℝ) * E) -
        coeffAZero α E Δ σ * coeffBZero α E Δ σ * steadySignalFrac E σ *
          phiRate α E Δ σ ^ halfStepIndex α E Δ θ t)
      atTop (𝓝 0) := by
  set m : ℝ := max (halfBranchZ2 α E Δ σ) (max (halfPoleS E σ) (halfPoleA α E Δ σ))
  have hm_neg : m < 0 := max_lt (halfBranchZ2_neg hα.le E Δ σ)
    (max_lt (halfPoleS_neg hE σ) ((halfPoleA_lt_zero_iff hα hE Δ σ).mpr hΔ))
  set x : ℝ := m / 2
  have hmx : m < x := by dsimp only [x]; linarith
  have hx0 : x < 0 := by dsimp only [x]; linarith
  have hxz2 : halfBranchZ2 α E Δ σ < x := (le_max_left _ _).trans_lt hmx
  have hxS : halfPoleS E σ < x := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hmx
  have hxA : halfPoleA α E Δ σ < x := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hmx
  have hS_not : halfPoleS E σ ∉ Icc x 1 := fun h ↦ absurd h.1 (not_le.mpr hxS)
  have hA_not : halfPoleA α E Δ σ ∉ Icc x 1 := fun h ↦ absurd h.1 (not_le.mpr hxA)
  have hφ_pos : 0 < halfPhiReal α E Δ σ x := halfPhiReal_pos_of_le hα E Δ σ hxz2.le
  have hφ_lt1 : halfPhiReal α E Δ σ x < 1 :=
    (halfPhiReal_lt_one_iff hα hED.le σ hxz2.le).mpr hxA
  obtain ⟨C, _, hC⟩ := exists_norm_verticalLineIntegral_cexp_halfLaplaceHExt_le hα E Δ σ x hxz2
    hx0.ne hxS.ne' hxA.ne'
  refine tendsto_zero_of_norm_le_const_exp_neg (C := C) (neg_pos.mpr hx0) ?_
  refine eventually_atTop.mpr ⟨0, fun t ht ↦ ?_⟩
  set k : ℕ := halfStepIndex α E Δ θ t
  have hshift := verticalLineIntegral_cexp_halfLaplaceHExt_shift_zero hα hE Δ σ x 1 t hxz2 hx0
    zero_lt_one hS_not hA_not ht k
  have h1A : (1 : ℝ) ≠ halfPoleA α E Δ σ :=
    (((halfPoleA_lt_zero_iff hα hE Δ σ).mpr hΔ).trans zero_lt_one).ne'
  have hhext : bromwichHalfPlaneReal 1 (halfLaplaceH α E Δ σ k) t =
      (verticalLineIntegral 1 (fun z : ℂ ↦
        Complex.exp (z * (t : ℂ)) * halfLaplaceHExt α E Δ σ k z)).re :=
    bromwichHalfPlaneReal_halfLaplaceH_eq_HExt hα zero_lt_one h1A hE k
  have hexp_ne : Real.exp (-(k : ℝ) * E) ≠ 0 := Real.exp_ne_zero _
  have hdiff : bromwichHalfPlaneReal 1 (halfLaplaceH α E Δ σ k) t / Real.exp (-(k : ℝ) * E) -
      coeffAZero α E Δ σ * coeffBZero α E Δ σ * steadySignalFrac E σ * phiRate α E Δ σ ^ k =
      (verticalLineIntegral x (fun z : ℂ ↦
        Complex.exp (z * (t : ℂ)) * halfLaplaceHExt α E Δ σ k z)).re / Real.exp (-(k : ℝ) * E) := by
    rw [hhext, hshift]
    set V := (verticalLineIntegral x fun z : ℂ ↦ Complex.exp (z * (t : ℂ)) *
      halfLaplaceHExt α E Δ σ k z).re
    set E_k : ℝ := Real.exp (-(k : ℝ) * E)
    set R : ℝ := coeffAZero α E Δ σ * coeffBZero α E Δ σ * steadySignalFrac E σ *
      phiRate α E Δ σ ^ k
    have hE0 : E_k ≠ 0 := Real.exp_ne_zero _
    have hres : Real.exp (-(k : ℝ) * E) * coeffAZero α E Δ σ * coeffBZero α E Δ σ *
        steadySignalFrac E σ * phiRate α E Δ σ ^ k = E_k * R := by
      dsimp only [E_k, R]; ring
    rw [hres, add_div, mul_div_cancel_left₀ R hE0, add_sub_cancel_right]
  rw [hdiff, Real.norm_eq_abs, abs_div, abs_of_pos (Real.exp_pos _)]
  have hpow : halfPhiReal α E Δ σ x ^ k ≤ 1 := pow_le_one₀ hφ_pos.le hφ_lt1.le
  calc |(verticalLineIntegral x (fun z : ℂ ↦
            Complex.exp (z * (t : ℂ)) * halfLaplaceHExt α E Δ σ k z)).re| /
          Real.exp (-(k : ℝ) * E)
      ≤ ‖verticalLineIntegral x (fun z : ℂ ↦
            Complex.exp (z * (t : ℂ)) * halfLaplaceHExt α E Δ σ k z)‖ /
          Real.exp (-(k : ℝ) * E) :=
          div_le_div_of_nonneg_right (Complex.abs_re_le_norm _) (Real.exp_pos _).le
    _ ≤ (C * Real.exp (x * t - (k : ℝ) * E) * halfPhiReal α E Δ σ x ^ k) /
          Real.exp (-(k : ℝ) * E) :=
          div_le_div_of_nonneg_right (hC k t ht) (Real.exp_pos _).le
    _ ≤ (C * Real.exp (x * t - (k : ℝ) * E) * 1) / Real.exp (-(k : ℝ) * E) := by gcongr
    _ = C * Real.exp (-(-x) * t) := by
          rw [sub_eq_add_neg, Real.exp_add]; field_simp [hexp_ne]

/-- Subcritical half-line asymptotics (Theorem `theo:half line asymptotics delta subcrit`,
`\eqref{asympt half subc}`, repaired to $\theta > 0$): for $\alpha > 0$, $E > 0$, $E + \Delta > 0$,
$\Delta < \Delta_c$, and $\theta > 0$,
$$\lim_{t \to \infty} \frac{n_{\lfloor \theta \tau \rfloor}(t)}{e^{-k E}} = A(0)\overline{n}_S.$$ -/
theorem tendsto_halfC_subcrit {α E Δ σ θ : ℝ} (hα : 0 < α) (hE : 0 < E) (hED : 0 < E + Δ)
    (hΔ : Δ < critDelta α E σ) (hθ : 0 < θ) :
    Tendsto (fun t : ℝ ↦
        halfC (halfLineSol α E Δ σ t) (halfStepIndex α E Δ θ t) /
          Real.exp (-(halfStepIndex α E Δ θ t : ℝ) * E))
      atTop (𝓝 (coeffAZero α E Δ σ * steadySignalFrac E σ)) := by
  have hzA_neg : halfPoleA α E Δ σ < 0 := (halfPoleA_lt_zero_iff hα hE Δ σ).mpr hΔ
  have hell := tendsto_ell_subcrit_div hα hE hΔ zero_lt_one (halfStepIndex α E Δ θ)
  have hh := tendsto_halfH_subcrit_sub_res (θ := θ) hα hE hED hΔ
  have hphi_pow : Tendsto (fun t : ℝ ↦
      coeffAZero α E Δ σ * coeffBZero α E Δ σ * steadySignalFrac E σ *
        phiRate α E Δ σ ^ halfStepIndex α E Δ θ t) atTop (𝓝 0) := by
    have hpow : Tendsto (fun k : ℕ ↦ phiRate α E Δ σ ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (phiRate_pos hα E Δ σ).le
        ((phiRate_lt_one_iff hα hE Δ σ).mpr hΔ)
    simpa using (hpow.comp (tendsto_halfStepIndex_atTop hα hθ E Δ)).const_mul _
  have hh0 : Tendsto (fun t : ℝ ↦
      bromwichHalfPlaneReal 1 (halfLaplaceH α E Δ σ (halfStepIndex α E Δ θ t)) t /
        Real.exp (-(halfStepIndex α E Δ θ t : ℝ) * E)) atTop (𝓝 0) := by
    simpa using hh.add hphi_pow
  have hcongr : ∀ᶠ t in atTop,
      halfC (halfLineSol α E Δ σ t) (halfStepIndex α E Δ θ t) /
        Real.exp (-(halfStepIndex α E Δ θ t : ℝ) * E) =
      bromwichHalfPlaneReal 1 (halfLaplaceEll α E Δ σ (halfStepIndex α E Δ θ t)) t /
        Real.exp (-(halfStepIndex α E Δ θ t : ℝ) * E) +
      bromwichHalfPlaneReal 1 (halfLaplaceH α E Δ σ (halfStepIndex α E Δ θ t)) t /
        Real.exp (-(halfStepIndex α E Δ θ t : ℝ) * E) := by
    refine eventually_atTop.mpr ⟨0, fun t ht ↦ ?_⟩
    rw [halfC_halfLineSol_eq_bromwichHalfPlaneReal hα hE hED zero_lt_one ht,
      bromwichHalfPlaneReal_halfLaplaceCExt_eq_add hα hE hED zero_lt_one
        (hzA_neg.trans zero_lt_one).ne',
      add_div]
  simpa using (hell.add hh0).congr' (hcongr.mono fun _ h ↦ h.symm)

/-- Subcritical $\theta = 0$ repair: for $\alpha > 0$, $E > 0$, $E + \Delta > 0$, and
$\Delta < \Delta_c$, $n_0(t) \to A(0)(1 + B(0))\overline{n}_S$. -/
theorem tendsto_halfC_subcrit_zero {α E Δ σ : ℝ} (hα : 0 < α) (hE : 0 < E) (hED : 0 < E + Δ)
    (hΔ : Δ < critDelta α E σ) :
    Tendsto (fun t : ℝ ↦ halfC (halfLineSol α E Δ σ t) 0)
      atTop (𝓝 (coeffAZero α E Δ σ * (1 + coeffBZero α E Δ σ) * steadySignalFrac E σ)) := by
  have hzA_neg : halfPoleA α E Δ σ < 0 := (halfPoleA_lt_zero_iff hα hE Δ σ).mpr hΔ
  have hell := tendsto_ell_subcrit_div hα hE hΔ zero_lt_one (fun _ ↦ 0)
  have hh := tendsto_halfH_subcrit_sub_res (θ := 0) hα hE hED hΔ
  have hk0 : ∀ t : ℝ, halfStepIndex α E Δ 0 t = 0 := fun t ↦ by simp [halfStepIndex_def]
  simp only [hk0, Nat.cast_zero, neg_zero, zero_mul, Real.exp_zero, div_one, pow_zero,
    mul_one] at hell hh
  have hh' : Tendsto (fun t : ℝ ↦ bromwichHalfPlaneReal 1 (halfLaplaceH α E Δ σ 0) t) atTop
      (𝓝 (coeffAZero α E Δ σ * coeffBZero α E Δ σ * steadySignalFrac E σ)) := by
    simpa using hh.add_const (coeffAZero α E Δ σ * coeffBZero α E Δ σ * steadySignalFrac E σ)
  have hcongr : ∀ᶠ t in atTop, halfC (halfLineSol α E Δ σ t) 0 =
      bromwichHalfPlaneReal 1 (halfLaplaceEll α E Δ σ 0) t +
        bromwichHalfPlaneReal 1 (halfLaplaceH α E Δ σ 0) t := by
    refine eventually_atTop.mpr ⟨0, fun t ht ↦ ?_⟩
    rw [halfC_halfLineSol_eq_bromwichHalfPlaneReal hα hE hED zero_lt_one ht,
      bromwichHalfPlaneReal_halfLaplaceCExt_eq_add hα hE hED zero_lt_one
        (hzA_neg.trans zero_lt_one).ne']
  have hlim := (hell.add hh').congr' (hcongr.mono fun _ h ↦ h.symm)
  have hlim_eq : coeffAZero α E Δ σ * steadySignalFrac E σ +
      coeffAZero α E Δ σ * coeffBZero α E Δ σ * steadySignalFrac E σ =
      coeffAZero α E Δ σ * (1 + coeffBZero α E Δ σ) * steadySignalFrac E σ := by ring
  rwa [hlim_eq] at hlim

/-- Erratum counterexample for Theorem `theo:half line asymptotics delta subcrit`
(`main.tex:1320`): for any $0 < \alpha$, $0 < E$, $0 < \Delta < \Delta_c$ and $\theta = 0$,
$n_0(t)$ converges to $A(0)(1 + B(0))\overline{n}_S \ne A(0)\overline{n}_S$, inhabited by
$(\alpha, E, \Delta, \sigma) = (1, 1, 1/2, 1)$. -/
theorem halfLine_subcrit_theta_zero_erratum {α E Δ σ : ℝ} (hα : 0 < α) (hE : 0 < E) (hΔ0 : 0 < Δ)
    (hΔ : Δ < critDelta α E σ) :
    halfStepIndex α E Δ 0 = (fun _ ↦ 0) ∧
      coeffAZero α E Δ σ * (1 + coeffBZero α E Δ σ) * steadySignalFrac E σ ≠
        coeffAZero α E Δ σ * steadySignalFrac E σ ∧
      Tendsto (fun t : ℝ ↦
          halfC (halfLineSol α E Δ σ t) (halfStepIndex α E Δ 0 t) /
            Real.exp (-(halfStepIndex α E Δ 0 t : ℝ) * E))
        atTop (𝓝 (coeffAZero α E Δ σ * (1 + coeffBZero α E Δ σ) * steadySignalFrac E σ)) := by
  have hk0 : halfStepIndex α E Δ 0 = (fun _ ↦ 0) := funext fun _ ↦ by simp [halfStepIndex_def]
  have hA0 : coeffAZero α E Δ σ ≠ 0 := (coeffAZero_pos_of_lt hα hE hΔ).ne'
  have hB0 : coeffBZero α E Δ σ ≠ 0 := (coeffBZero_neg_of_pos hα hΔ0 E σ).ne
  have hS0 : steadySignalFrac E σ ≠ 0 := (steadySignalFrac_pos hE σ).ne'
  have hne : coeffAZero α E Δ σ * (1 + coeffBZero α E Δ σ) * steadySignalFrac E σ ≠
      coeffAZero α E Δ σ * steadySignalFrac E σ := by
    intro h
    have hdiff : coeffAZero α E Δ σ * coeffBZero α E Δ σ * steadySignalFrac E σ = 0 := by linarith
    exact mul_ne_zero (mul_ne_zero hA0 hB0) hS0 hdiff
  refine ⟨hk0, hne, ?_⟩
  simpa [hk0] using tendsto_halfC_subcrit_zero hα hE (add_pos hE hΔ0) hΔ

end SubcriticalAsymptotics

/-! ### Supercritical Regime ($\Delta > \Delta_c$) -/

section SupercriticalAsymptotics

private lemma tendsto_ell_supercrit_div_phiRate {α E Δ σ δ θ : ℝ} (hα : 0 < α) (hE : 0 < E)
    (hΔ : critDelta α E σ < Δ) (hδ0 : 0 < δ) (hδA : δ < halfPoleA α E Δ σ) (hθ : 0 < θ) :
    Tendsto (fun t : ℝ ↦
        bromwichHalfPlaneReal δ (halfLaplaceEll α E Δ σ (halfStepIndex α E Δ θ t)) t /
          Real.exp ((halfStepIndex α E Δ θ t : ℝ) * (Real.log (phiRate α E Δ σ) - E)))
      atTop (𝓝 0) := by
  have hzS_neg : halfPoleS E σ < 0 := halfPoleS_neg hE σ
  have hphi_gt1 : 1 < phiRate α E Δ σ := (phiRate_gt_one_iff hα hE Δ σ).mpr hΔ
  set c₀ : ℝ := coeffAZero α E Δ σ * steadySignalFrac E σ
  set cS : ℝ := (halfPoleS E σ - halfPoleA α E Δ σ)⁻¹ *
    ((halfPoleS E σ + Real.exp σ) / halfPoleS E σ)
  have hcongr : ∀ᶠ t in atTop,
      bromwichHalfPlaneReal δ (halfLaplaceEll α E Δ σ (halfStepIndex α E Δ θ t)) t /
          Real.exp ((halfStepIndex α E Δ θ t : ℝ) * (Real.log (phiRate α E Δ σ) - E)) =
        (phiRate α E Δ σ)⁻¹ ^ halfStepIndex α E Δ θ t *
          (c₀ + cS * Real.exp (halfPoleS E σ * t)) := by
    refine eventually_atTop.mpr ⟨0, fun t ht ↦ ?_⟩
    set k : ℕ := halfStepIndex α E Δ θ t
    rw [bromwichHalfPlaneReal_halfLaplaceEll_supercrit hα hE hΔ hδ0 hδA ht k]
    have hden_eq : Real.exp ((k : ℝ) * (Real.log (phiRate α E Δ σ) - E)) =
        Real.exp (-(k : ℝ) * E) * phiRate α E Δ σ ^ k := by
      rw [mul_sub, Real.exp_sub, Real.exp_nat_mul, Real.exp_log (phiRate_pos hα E Δ σ),
        div_eq_mul_inv, ← Real.exp_neg, mul_comm (phiRate α E Δ σ ^ k)]
      congr 2; ring
    rw [hden_eq, inv_pow]
    have hexp_ne : Real.exp (-(k : ℝ) * E) ≠ 0 := Real.exp_ne_zero _
    have hphi_ne : phiRate α E Δ σ ^ k ≠ 0 := pow_ne_zero k (phiRate_pos hα E Δ σ).ne'
    dsimp only [c₀, cS]
    field_simp [hexp_ne, hphi_ne]
  have hinv_pow : Tendsto (fun t : ℝ ↦ (phiRate α E Δ σ)⁻¹ ^ halfStepIndex α E Δ θ t) atTop
      (𝓝 0) := by
    have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (phiRate_pos hα E Δ σ).le)
      (inv_lt_one_of_one_lt₀ hphi_gt1)
    exact h0.comp (tendsto_halfStepIndex_atTop hα hθ E Δ)
  have hS0 : Tendsto (fun t : ℝ ↦ c₀ + cS * Real.exp (halfPoleS E σ * t)) atTop (𝓝 c₀) := by
    simpa using tendsto_const_nhds.add (tendsto_add_mul_exp_neg_mul_zero 0 cS (neg_pos.mpr hzS_neg))
  have hmul0 : Tendsto (fun t : ℝ ↦ (phiRate α E Δ σ)⁻¹ ^ halfStepIndex α E Δ θ t *
      (c₀ + cS * Real.exp (halfPoleS E σ * t))) atTop (𝓝 0) := by
    simpa using hinv_pow.mul hS0
  refine hmul0.congr' (hcongr.mono fun _ h ↦ h.symm)

/-- Supercritical $\theta = 0$ repair: for $\alpha > 0$, $E > 0$, and $\Delta > \Delta_c$,
$n_0(t) \to A(0)(1 + B(0))\overline{n}_S$. -/
theorem tendsto_halfC_supercrit_zero {α E Δ σ : ℝ} (hα : 0 < α) (hE : 0 < E)
    (hΔ : critDelta α E σ < Δ) :
    Tendsto (fun t : ℝ ↦ halfC (halfLineSol α E Δ σ t) 0)
      atTop (𝓝 (coeffAZero α E Δ σ * (1 + coeffBZero α E Δ σ) * steadySignalFrac E σ)) := by
  have hΔ0 : 0 < Δ := (critDelta_pos hα hE σ).trans hΔ
  have hED : 0 < E + Δ := add_pos hE hΔ0
  have hzA_pos : 0 < halfPoleA α E Δ σ := (halfPoleA_pos_iff hα hE Δ σ).mpr hΔ
  have hzS_neg : halfPoleS E σ < 0 := halfPoleS_neg hE σ
  set δ : ℝ := halfPoleA α E Δ σ / 2
  have hδ0 : 0 < δ := half_pos hzA_pos
  have hδA : δ < halfPoleA α E Δ σ := half_lt_self hzA_pos
  set m : ℝ := max (halfBranchZ2 α E Δ σ) (halfPoleS E σ)
  have hm_neg : m < 0 := max_lt (halfBranchZ2_neg hα.le E Δ σ) hzS_neg
  set a : ℝ := m / 2
  have hma : m < a := by dsimp only [a]; linarith
  have ha0 : a < 0 := by dsimp only [a]; linarith
  have haz2 : halfBranchZ2 α E Δ σ < a := (le_max_left _ _).trans_lt hma
  have haS : halfPoleS E σ < a := (le_max_right _ _).trans_lt hma
  have hS_not : halfPoleS E σ ∉ Icc a δ := fun h ↦ absurd h.1 (not_le.mpr haS)
  have hA_not : halfPoleA α E Δ σ ∉ Icc a δ := fun h ↦ absurd h.2 (not_le.mpr hδA)
  have hell : Tendsto (fun t : ℝ ↦ bromwichHalfPlaneReal δ (halfLaplaceEll α E Δ σ 0) t) atTop
      (𝓝 (coeffAZero α E Δ σ * steadySignalFrac E σ)) := by
    set c₀ : ℝ := coeffAZero α E Δ σ * steadySignalFrac E σ
    set cS : ℝ := (halfPoleS E σ - halfPoleA α E Δ σ)⁻¹ *
      ((halfPoleS E σ + Real.exp σ) / halfPoleS E σ)
    have hcongr : ∀ᶠ t in atTop, bromwichHalfPlaneReal δ (halfLaplaceEll α E Δ σ 0) t =
        c₀ + cS * Real.exp (halfPoleS E σ * t) := by
      refine eventually_atTop.mpr ⟨0, fun t ht ↦ ?_⟩
      rw [bromwichHalfPlaneReal_halfLaplaceEll_supercrit hα hE hΔ hδ0 hδA ht 0]
      simp [c₀, cS, mul_comm]
    have hS0 : Tendsto (fun t : ℝ ↦ cS * Real.exp (halfPoleS E σ * t)) atTop (𝓝 0) := by
      simpa using tendsto_add_mul_exp_neg_mul_zero 0 cS (neg_pos.mpr hzS_neg)
    have hadd : Tendsto (fun t : ℝ ↦ c₀ + cS * Real.exp (halfPoleS E σ * t)) atTop (𝓝 c₀) := by
      simpa using tendsto_const_nhds.add hS0
    exact hadd.congr' (hcongr.mono fun _ h ↦ h.symm)
  obtain ⟨C, _, hC⟩ := exists_norm_verticalLineIntegral_cexp_halfLaplaceHExt_le hα E Δ σ a haz2
    ha0.ne haS.ne' (ha0.trans hzA_pos).ne
  have hVa0 : Tendsto (fun t : ℝ ↦ (verticalLineIntegral a (fun z : ℂ ↦
      Complex.exp (z * (t : ℂ)) * halfLaplaceHExt α E Δ σ 0 z)).re) atTop (𝓝 0) := by
    refine tendsto_zero_of_norm_le_const_exp_neg (C := C) (neg_pos.mpr ha0) ?_
    refine eventually_atTop.mpr ⟨0, fun t ht ↦ ?_⟩
    calc |(verticalLineIntegral a (fun z : ℂ ↦ Complex.exp (z * (t : ℂ)) *
              halfLaplaceHExt α E Δ σ 0 z)).re|
        ≤ ‖verticalLineIntegral a (fun z : ℂ ↦ Complex.exp (z * (t : ℂ)) *
              halfLaplaceHExt α E Δ σ 0 z)‖ := Complex.abs_re_le_norm _
      _ ≤ C * Real.exp (a * t - (0 : ℕ) * E) * halfPhiReal α E Δ σ a ^ 0 := hC 0 t ht
      _ = C * Real.exp (-(-a) * t) := by simp
  have hh : Tendsto (fun t : ℝ ↦ bromwichHalfPlaneReal δ (halfLaplaceH α E Δ σ 0) t) atTop
      (𝓝 (coeffAZero α E Δ σ * coeffBZero α E Δ σ * steadySignalFrac E σ)) := by
    have hcongr : ∀ᶠ t in atTop, bromwichHalfPlaneReal δ (halfLaplaceH α E Δ σ 0) t =
        (verticalLineIntegral a (fun z : ℂ ↦
          Complex.exp (z * (t : ℂ)) * halfLaplaceHExt α E Δ σ 0 z)).re +
          coeffAZero α E Δ σ * coeffBZero α E Δ σ * steadySignalFrac E σ := by
      refine eventually_atTop.mpr ⟨0, fun t ht ↦ ?_⟩
      rw [bromwichHalfPlaneReal_halfLaplaceH_eq_HExt hα hδ0 hδA.ne hE 0,
        verticalLineIntegral_cexp_halfLaplaceHExt_shift_zero hα hE Δ σ a δ t haz2 ha0 hδ0
          hS_not hA_not ht 0]
      simp [mul_assoc]
    have hadd : Tendsto (fun t : ℝ ↦ (verticalLineIntegral a (fun z : ℂ ↦
        Complex.exp (z * (t : ℂ)) * halfLaplaceHExt α E Δ σ 0 z)).re +
        coeffAZero α E Δ σ * coeffBZero α E Δ σ * steadySignalFrac E σ) atTop
        (𝓝 (coeffAZero α E Δ σ * coeffBZero α E Δ σ * steadySignalFrac E σ)) := by
      simpa using hVa0.add_const _
    exact hadd.congr' (hcongr.mono fun _ h ↦ h.symm)
  have hcongr : ∀ᶠ t in atTop, halfC (halfLineSol α E Δ σ t) 0 =
      bromwichHalfPlaneReal δ (halfLaplaceEll α E Δ σ 0) t +
        bromwichHalfPlaneReal δ (halfLaplaceH α E Δ σ 0) t := by
    refine eventually_atTop.mpr ⟨0, fun t ht ↦ ?_⟩
    rw [halfC_halfLineSol_eq_bromwichHalfPlaneReal hα hE hED hδ0 ht,
      bromwichHalfPlaneReal_halfLaplaceCExt_eq_add hα hE hED hδ0 hδA.ne]
  have hlim := (hell.add hh).congr' (hcongr.mono fun _ h ↦ h.symm)
  have hlim_eq : coeffAZero α E Δ σ * steadySignalFrac E σ +
      coeffAZero α E Δ σ * coeffBZero α E Δ σ * steadySignalFrac E σ =
      coeffAZero α E Δ σ * (1 + coeffBZero α E Δ σ) * steadySignalFrac E σ := by ring
  rwa [hlim_eq] at hlim

/-- Erratum counterexample for Theorem `theo:half line asymptotics delta supercrit` at
$\theta = 0$ (`main.tex:1492`): for all $\alpha, E > 0$ and $\Delta > \Delta_c$, $n_0(t) \to
A(0)(1 + B(0))\overline{n}_S \ne A(0)B(0)\overline{n}_S$. -/
theorem halfLine_supercrit_theta_zero_erratum {α E Δ σ : ℝ} (hα : 0 < α) (hE : 0 < E)
    (hΔ : critDelta α E σ < Δ) :
    halfStepIndex α E Δ 0 = (fun _ ↦ 0) ∧
      coeffAZero α E Δ σ * (1 + coeffBZero α E Δ σ) * steadySignalFrac E σ ≠
        coeffAZero α E Δ σ * coeffBZero α E Δ σ * steadySignalFrac E σ ∧
      Tendsto (fun t : ℝ ↦
          halfC (halfLineSol α E Δ σ t) (halfStepIndex α E Δ 0 t) /
            Real.exp ((halfStepIndex α E Δ 0 t : ℝ) * (Real.log (phiRate α E Δ σ) - E)))
        atTop (𝓝 (coeffAZero α E Δ σ * (1 + coeffBZero α E Δ σ) * steadySignalFrac E σ)) := by
  have hk0 : halfStepIndex α E Δ 0 = (fun _ ↦ 0) := funext fun _ ↦ by simp [halfStepIndex_def]
  have hA0 : coeffAZero α E Δ σ ≠ 0 := (coeffAZero_neg_of_gt hα hE hΔ).ne
  have hS0 : steadySignalFrac E σ ≠ 0 := (steadySignalFrac_pos hE σ).ne'
  have hne : coeffAZero α E Δ σ * (1 + coeffBZero α E Δ σ) * steadySignalFrac E σ ≠
      coeffAZero α E Δ σ * coeffBZero α E Δ σ * steadySignalFrac E σ := by
    intro h
    have hdiff : coeffAZero α E Δ σ * steadySignalFrac E σ = 0 := by linarith
    exact mul_ne_zero hA0 hS0 hdiff
  refine ⟨hk0, hne, ?_⟩
  simpa [hk0] using tendsto_halfC_supercrit_zero hα hE hΔ

/-- Repaired Theorem `theo:half line asymptotics delta supercrit`, Item 1 (`w_θ < w_0` rather than
`w_θ < w_S`, `0 < θ`):
$$\lim_{t \to \infty} \frac{n_k(t)}{e^{k(\log \varphi(\sigma) - E)}} = A(0)B(0)\overline{n}_S.$$ -/
theorem tendsto_halfC_supercrit_small {α E Δ σ θ : ℝ} (hα : 0 < α) (hE : 0 < E)
    (hΔ : critDelta α E σ < Δ) (hθ : 0 < θ) (hwθ0 : halfSaddleW θ < halfRescaledWZero α E Δ σ) :
    Tendsto (fun t : ℝ ↦
        halfC (halfLineSol α E Δ σ t) (halfStepIndex α E Δ θ t) /
          Real.exp ((halfStepIndex α E Δ θ t : ℝ) * (Real.log (phiRate α E Δ σ) - E)))
      atTop (𝓝 (coeffAZero α E Δ σ * coeffBZero α E Δ σ * steadySignalFrac E σ)) := by
  have hΔ0 : 0 < Δ := (critDelta_pos hα hE σ).trans hΔ
  have hED : 0 < E + Δ := add_pos hE hΔ0
  have hzA_pos : 0 < halfPoleA α E Δ σ := (halfPoleA_pos_iff hα hE Δ σ).mpr hΔ
  have hzS_neg : halfPoleS E σ < 0 := halfPoleS_neg hE σ
  set δ : ℝ := halfPoleA α E Δ σ / 2
  have hδ0 : 0 < δ := half_pos hzA_pos
  have hδA : δ < halfPoleA α E Δ σ := half_lt_self hzA_pos
  set xθ : ℝ := halfSaddleX α E Δ σ θ
  have hxθ_z2 : halfBranchZ2 α E Δ σ < xθ := halfBranchZ2_lt_halfSaddleX hα E Δ σ hθ.ne'
  have hxθ0 : xθ < 0 :=
    (halfSaddleX_lt_iff hα E Δ σ θ 0).mpr (by simpa [halfRescaledWZero_def] using hwθ0)
  set D : ℝ → ℝ := fun t ↦
    Real.exp ((halfStepIndex α E Δ θ t : ℝ) * (Real.log (phiRate α E Δ σ) - E))
  have hh0 : Tendsto (fun t : ℝ ↦
      bromwichHalfPlaneReal δ (halfLaplaceH α E Δ σ (halfStepIndex α E Δ θ t)) t / D t -
      coeffAZero α E Δ σ * coeffBZero α E Δ σ * steadySignalFrac E σ) atTop (𝓝 0) := by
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
        · have hle : xθ ≤ halfPoleS E σ := not_lt.mp hlt
          exact hle.trans hx_S.le
      have hxz2 : halfBranchZ2 α E Δ σ < x := hxθ_z2.trans_le hxθ_le_x
      have hw_le : halfSaddleW θ ≤ halfRescaledWReal α E Δ σ x := by
        rw [← halfRescaledWReal_halfSaddleX hα.ne' E Δ σ θ]
        exact (halfRescaledWReal_strictMono hα E Δ σ).monotone hxθ_le_x
      have hw_lt0 : halfRescaledWReal α E Δ σ x < halfRescaledWZero α E Δ σ := by
        simpa [halfRescaledWZero_def] using halfRescaledWReal_strictMono hα E Δ σ hx0
      have hΦ : halfPhasePhi θ (halfRescaledWReal α E Δ σ x) <
          halfPhasePhi θ (halfRescaledWZero α E Δ σ) :=
        halfPhasePhi_strictMonoOn hθ.le hw_le (hw_le.trans hw_lt0.le) hw_lt0
      have hS_not : halfPoleS E σ ∉ Icc x δ := fun h ↦ absurd h.1 (not_le.mpr hx_S)
      have hA_not : halfPoleA α E Δ σ ∉ Icc x δ := fun h ↦ absurd h.2 (not_le.mpr hδA)
      have hVx := tendsto_re_verticalLineIntegral_halfLaplaceHExt_div_phiRate_zero hα E Δ σ θ x
        hθ.le hxz2 hx0.ne hx_S.ne' (hx0.trans hzA_pos).ne hΦ
      refine hVx.congr' (eventually_atTop.mpr ⟨0, fun t ht ↦ ?_⟩)
      dsimp only
      rw [bromwichHalfPlaneReal_halfLaplaceH_eq_HExt hα hδ0 hδA.ne hE,
        verticalLineIntegral_cexp_halfLaplaceHExt_shift_zero hα hE Δ σ x δ t hxz2 hx0 hδ0
          hS_not hA_not ht]
      set E_k : ℝ := Real.exp (-(halfStepIndex α E Δ θ t : ℝ) * E)
      set P_k : ℝ := phiRate α E Δ σ ^ halfStepIndex α E Δ θ t
      set R : ℝ := coeffAZero α E Δ σ * coeffBZero α E Δ σ * steadySignalFrac E σ
      have hEP : E_k * P_k ≠ 0 := mul_ne_zero (Real.exp_ne_zero _)
        (pow_ne_zero _ (phiRate_pos hα E Δ σ).ne')
      have hden_eq : Real.exp ((halfStepIndex α E Δ θ t : ℝ) *
          (Real.log (phiRate α E Δ σ) - E)) = E_k * P_k := by
        dsimp only [E_k, P_k]
        rw [mul_sub, Real.exp_sub, Real.exp_nat_mul, Real.exp_log (phiRate_pos hα E Δ σ),
          div_eq_mul_inv, ← Real.exp_neg, mul_comm (phiRate α E Δ σ ^ _)]
        congr 2; ring
      have hres_eq : Real.exp (-(halfStepIndex α E Δ θ t : ℝ) * E) * coeffAZero α E Δ σ *
          coeffBZero α E Δ σ * steadySignalFrac E σ *
          phiRate α E Δ σ ^ halfStepIndex α E Δ θ t = R * (E_k * P_k) := by
        dsimp only [R, E_k, P_k]; ring
      dsimp only [D]
      rw [hres_eq, hden_eq, add_div, mul_div_cancel_right₀ R hEP, add_sub_cancel_right]
    · push Not at hSx
      set b : ℝ := halfPoleS E σ / 2
      have hSb : halfPoleS E σ < b := by dsimp only [b]; linarith
      have hb0 : b < 0 := by dsimp only [b]; linarith
      have hbz2 : halfBranchZ2 α E Δ σ < b := (hxθ_z2.trans hSx).trans hSb
      have hSb_not : halfPoleS E σ ∉ Icc b δ := fun h ↦ absurd h.1 (not_le.mpr hSb)
      have hAb_not : halfPoleA α E Δ σ ∉ Icc b δ := fun h ↦ absurd h.2 (not_le.mpr hδA)
      have hAS_not : halfPoleA α E Δ σ ∉ Icc xθ b :=
        fun h ↦ absurd h.2 (not_le.mpr (hb0.trans hzA_pos))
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
      have hVx := tendsto_re_verticalLineIntegral_halfLaplaceHExt_div_phiRate_zero hα E Δ σ θ xθ
        hθ.le hxθ_z2 hxθ0.ne hSx.ne (hxθ0.trans hzA_pos).ne hΦx
      obtain ⟨C_S, _, hCS⟩ := verticalLineIntegral_cexp_halfLaplaceHExt_shift_poleS_norm hα E Δ σ
        xθ b hxθ_z2 hSx hSb hb0 hAS_not
      set M_S : ℝ := max (phiRate α E Δ σ / halfPhiReal α E Δ σ (halfPoleS E σ)) 1
      set c_S : ℝ := 2 * α * Real.exp ((E + Δ) / 2) *
        (halfPhasePhi θ (halfRescaledWZero α E Δ σ) -
          halfPhasePhi θ (halfRescaledWReal α E Δ σ (halfPoleS E σ)))
      have hc_S : 0 < c_S := mul_pos (by positivity) (sub_pos.mpr hΦS)
      have hdiff_tend : Tendsto (fun t : ℝ ↦
          ‖verticalLineIntegral b (fun z : ℂ ↦ Complex.exp (z * (t : ℂ)) *
              halfLaplaceHExt α E Δ σ (halfStepIndex α E Δ θ t) z) -
            verticalLineIntegral xθ (fun z : ℂ ↦ Complex.exp (z * (t : ℂ)) *
              halfLaplaceHExt α E Δ σ (halfStepIndex α E Δ θ t) z)‖ / D t) atTop (𝓝 0) := by
        refine tendsto_zero_of_norm_le_const_exp_neg (C := C_S * M_S) hc_S ?_
        refine eventually_atTop.mpr ⟨0, fun t ht ↦ ?_⟩
        have hD : 0 < D t := Real.exp_pos _
        have hbd := exp_mul_halfPhiReal_pow_div_phiRate_le hα E Δ σ θ (halfPoleS E σ) t hθ.le ht
          (hxθ_z2.trans hSx).le
        have hexp_eq : halfTau α E Δ t *
            (halfPhasePhi θ (halfRescaledWReal α E Δ σ (halfPoleS E σ)) -
              halfPhasePhi θ (halfRescaledWZero α E Δ σ)) = -c_S * t := by
          rw [halfTau_def]; dsimp only [c_S]; ring
        rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) hD.le)]
        calc ‖verticalLineIntegral b _ - verticalLineIntegral xθ _‖ / D t
            ≤ (C_S * Real.exp (halfPoleS E σ * t - (halfStepIndex α E Δ θ t : ℝ) * E) *
                halfPhiReal α E Δ σ (halfPoleS E σ) ^ halfStepIndex α E Δ θ t) / D t :=
              div_le_div_of_nonneg_right (hCS _ t ht) hD.le
          _ = C_S * (Real.exp (halfPoleS E σ * t - (halfStepIndex α E Δ θ t : ℝ) * E) *
                halfPhiReal α E Δ σ (halfPoleS E σ) ^ halfStepIndex α E Δ θ t / D t) := by ring
          _ ≤ C_S * (M_S * Real.exp (halfTau α E Δ t *
                (halfPhasePhi θ (halfRescaledWReal α E Δ σ (halfPoleS E σ)) -
                  halfPhasePhi θ (halfRescaledWZero α E Δ σ)))) := by gcongr
          _ = (C_S * M_S) * Real.exp (-c_S * t) := by rw [hexp_eq]; ring
      have hVb0 : Tendsto (fun t : ℝ ↦
          (verticalLineIntegral b (fun z : ℂ ↦ Complex.exp (z * (t : ℂ)) *
            halfLaplaceHExt α E Δ σ (halfStepIndex α E Δ θ t) z)).re / D t) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hdom : Tendsto (fun t : ℝ ↦
            ‖(verticalLineIntegral xθ (fun z : ℂ ↦ Complex.exp (z * (t : ℂ)) *
                halfLaplaceHExt α E Δ σ (halfStepIndex α E Δ θ t) z)).re / D t‖ +
              ‖verticalLineIntegral b (fun z : ℂ ↦ Complex.exp (z * (t : ℂ)) *
                  halfLaplaceHExt α E Δ σ (halfStepIndex α E Δ θ t) z) -
                verticalLineIntegral xθ (fun z : ℂ ↦ Complex.exp (z * (t : ℂ)) *
                  halfLaplaceHExt α E Δ σ (halfStepIndex α E Δ θ t) z)‖ / D t)
            atTop (𝓝 0) := by
          have hadd := hVx.norm.add hdiff_tend
          rw [norm_zero, add_zero] at hadd
          exact hadd
        refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (eventually_atTop.mpr ⟨0, fun t _ ↦ ?_⟩) hdom
        have hD : 0 < D t := Real.exp_pos _
        set Vb := verticalLineIntegral b (fun z : ℂ ↦ Complex.exp (z * (t : ℂ)) *
          halfLaplaceHExt α E Δ σ (halfStepIndex α E Δ θ t) z)
        set Vx := verticalLineIntegral xθ (fun z : ℂ ↦ Complex.exp (z * (t : ℂ)) *
          halfLaplaceHExt α E Δ σ (halfStepIndex α E Δ θ t) z)
        have hre_le : |Vb.re| ≤ |Vx.re| + ‖Vb - Vx‖ := by
          have h1 : Vb.re = Vx.re + (Vb - Vx).re := by simp [Complex.sub_re]
          calc |Vb.re| = |Vx.re + (Vb - Vx).re| := by rw [h1]
            _ ≤ |Vx.re| + |(Vb - Vx).re| := abs_add_le _ _
            _ ≤ |Vx.re| + ‖Vb - Vx‖ := by gcongr; exact Complex.abs_re_le_norm _
        rw [Real.norm_eq_abs, abs_div, abs_of_pos hD]
        calc |Vb.re| / D t ≤ (|Vx.re| + ‖Vb - Vx‖) / D t :=
              div_le_div_of_nonneg_right hre_le hD.le
          _ = ‖Vx.re / D t‖ + ‖Vb - Vx‖ / D t := by
              rw [add_div, Real.norm_eq_abs, abs_div, abs_of_pos hD]
      refine hVb0.congr' (eventually_atTop.mpr ⟨0, fun t ht ↦ ?_⟩)
      dsimp only
      rw [bromwichHalfPlaneReal_halfLaplaceH_eq_HExt hα hδ0 hδA.ne hE,
        verticalLineIntegral_cexp_halfLaplaceHExt_shift_zero hα hE Δ σ b δ t hbz2 hb0 hδ0
          hSb_not hAb_not ht]
      set E_k : ℝ := Real.exp (-(halfStepIndex α E Δ θ t : ℝ) * E)
      set P_k : ℝ := phiRate α E Δ σ ^ halfStepIndex α E Δ θ t
      set R : ℝ := coeffAZero α E Δ σ * coeffBZero α E Δ σ * steadySignalFrac E σ
      have hEP : E_k * P_k ≠ 0 := mul_ne_zero (Real.exp_ne_zero _)
        (pow_ne_zero _ (phiRate_pos hα E Δ σ).ne')
      have hden_eq : Real.exp ((halfStepIndex α E Δ θ t : ℝ) *
          (Real.log (phiRate α E Δ σ) - E)) = E_k * P_k := by
        dsimp only [E_k, P_k]
        rw [mul_sub, Real.exp_sub, Real.exp_nat_mul, Real.exp_log (phiRate_pos hα E Δ σ),
          div_eq_mul_inv, ← Real.exp_neg, mul_comm (phiRate α E Δ σ ^ _)]
        congr 2; ring
      have hres_eq : Real.exp (-(halfStepIndex α E Δ θ t : ℝ) * E) * coeffAZero α E Δ σ *
          coeffBZero α E Δ σ * steadySignalFrac E σ *
          phiRate α E Δ σ ^ halfStepIndex α E Δ θ t = R * (E_k * P_k) := by
        dsimp only [R, E_k, P_k]; ring
      dsimp only [D]
      rw [hres_eq, hden_eq, add_div, mul_div_cancel_right₀ R hEP, add_sub_cancel_right]
  have hh : Tendsto (fun t : ℝ ↦
      bromwichHalfPlaneReal δ (halfLaplaceH α E Δ σ (halfStepIndex α E Δ θ t)) t / D t) atTop
      (𝓝 (coeffAZero α E Δ σ * coeffBZero α E Δ σ * steadySignalFrac E σ)) := by
    simpa using hh0.add_const (coeffAZero α E Δ σ * coeffBZero α E Δ σ * steadySignalFrac E σ)
  have hell := tendsto_ell_supercrit_div_phiRate hα hE hΔ hδ0 hδA hθ
  have hcongr : ∀ᶠ t in atTop,
      halfC (halfLineSol α E Δ σ t) (halfStepIndex α E Δ θ t) / D t =
        bromwichHalfPlaneReal δ (halfLaplaceEll α E Δ σ (halfStepIndex α E Δ θ t)) t / D t +
          bromwichHalfPlaneReal δ (halfLaplaceH α E Δ σ (halfStepIndex α E Δ θ t)) t / D t := by
    refine eventually_atTop.mpr ⟨0, fun t ht ↦ ?_⟩
    rw [halfC_halfLineSol_eq_bromwichHalfPlaneReal hα hE hED hδ0 ht,
      bromwichHalfPlaneReal_halfLaplaceCExt_eq_add hα hE hED hδ0 hδA.ne, add_div]
  simpa using (hell.add hh).congr' (hcongr.mono fun _ h ↦ h.symm)

/-- Repaired Theorem `theo:half line asymptotics delta supercrit`, Item 2 (valid for all
$w_0 < w_\theta$, dividing by $\exp(k(\log \varphi(\sigma) - E))$ rather than
$\exp(k(\log \varphi(\sqrt{1+\theta^2}) - E))$):
$$\lim_{t \to \infty} \frac{n_k(t)}{e^{k(\log \varphi(\sigma) - E)}} = 0.$$ -/
theorem tendsto_halfC_supercrit_mid {α E Δ σ θ : ℝ} (hα : 0 < α) (hE : 0 < E)
    (hΔ : critDelta α E σ < Δ) (hθ : 0 ≤ θ) (hw0θ : halfRescaledWZero α E Δ σ < halfSaddleW θ) :
    Tendsto (fun t : ℝ ↦
        halfC (halfLineSol α E Δ σ t) (halfStepIndex α E Δ θ t) /
          Real.exp ((halfStepIndex α E Δ θ t : ℝ) * (Real.log (phiRate α E Δ σ) - E)))
      atTop (𝓝 0) := by
  have hΔ0 : 0 < Δ := (critDelta_pos hα hE σ).trans hΔ
  have hED : 0 < E + Δ := add_pos hE hΔ0
  have h1w0 : 1 < halfRescaledWZero α E Δ σ := one_lt_halfRescaledWZero hα E Δ σ
  have hθ_ne : θ ≠ 0 := by
    intro h0; subst h0; simp [halfSaddleW_def] at hw0θ; linarith
  have hθ_pos : 0 < θ := lt_of_le_of_ne hθ hθ_ne.symm
  have hw0A : halfRescaledWZero α E Δ σ < halfRescaledWA α E Δ σ :=
    (w0_lt_halfRescaledWA_iff hα hE Δ σ).mpr hΔ
  set w_mid : ℝ := (halfRescaledWZero α E Δ σ + min (halfSaddleW θ) (halfRescaledWA α E Δ σ)) / 2
  have hw0_mid : halfRescaledWZero α E Δ σ < w_mid := by
    have : halfRescaledWZero α E Δ σ < min (halfSaddleW θ) (halfRescaledWA α E Δ σ) :=
      lt_min hw0θ hw0A
    dsimp only [w_mid]; linarith
  have hmid_min : w_mid < min (halfSaddleW θ) (halfRescaledWA α E Δ σ) := by
    have : halfRescaledWZero α E Δ σ < min (halfSaddleW θ) (halfRescaledWA α E Δ σ) :=
      lt_min hw0θ hw0A
    dsimp only [w_mid]; linarith
  have hmid_θ : w_mid < halfSaddleW θ := hmid_min.trans_le (min_le_left _ _)
  have hmid_A : w_mid < halfRescaledWA α E Δ σ := hmid_min.trans_le (min_le_right _ _)
  set δ : ℝ := halfUnscaledX α E Δ σ w_mid
  have hδ0 : 0 < δ := by
    rw [← halfUnscaledX_halfRescaledWReal hα.ne' E Δ σ 0, ← halfRescaledWZero_def]
    exact halfUnscaledX_strictMono hα E Δ σ hw0_mid
  have hδA : δ < halfPoleA α E Δ σ := by
    rw [← halfUnscaledX_halfRescaledWReal hα.ne' E Δ σ (halfPoleA α E Δ σ), ← halfRescaledWA_def]
    exact halfUnscaledX_strictMono hα E Δ σ hmid_A
  have hδ_z2 : halfBranchZ2 α E Δ σ < δ := (halfBranchZ2_neg hα.le E Δ σ).trans hδ0
  have hδS : δ ≠ halfPoleS E σ := ((halfPoleS_neg hE σ).trans hδ0).ne'
  have hΦ : halfPhasePhi θ (halfRescaledWReal α E Δ σ δ) <
      halfPhasePhi θ (halfRescaledWZero α E Δ σ) := by
    have hδ_w : halfRescaledWReal α E Δ σ δ = w_mid :=
      halfRescaledWReal_halfUnscaledX hα.ne' _ _ _ _
    rw [hδ_w]
    exact halfPhasePhi_strictAntiOn hθ_pos ⟨h1w0.le, hw0θ.le⟩
      ⟨(h1w0.trans hw0_mid).le, hmid_θ.le⟩ hw0_mid
  have hh := tendsto_re_verticalLineIntegral_halfLaplaceHExt_div_phiRate_zero hα E Δ σ θ δ hθ
    hδ_z2 hδ0.ne' hδS hδA.ne hΦ
  have hell := tendsto_ell_supercrit_div_phiRate hα hE hΔ hδ0 hδA hθ_pos
  have hcongr : ∀ᶠ t in atTop,
      halfC (halfLineSol α E Δ σ t) (halfStepIndex α E Δ θ t) /
          Real.exp ((halfStepIndex α E Δ θ t : ℝ) * (Real.log (phiRate α E Δ σ) - E)) =
        bromwichHalfPlaneReal δ (halfLaplaceEll α E Δ σ (halfStepIndex α E Δ θ t)) t /
          Real.exp ((halfStepIndex α E Δ θ t : ℝ) * (Real.log (phiRate α E Δ σ) - E)) +
        (verticalLineIntegral δ (fun z : ℂ ↦ Complex.exp (z * (t : ℂ)) *
            halfLaplaceHExt α E Δ σ (halfStepIndex α E Δ θ t) z)).re /
          Real.exp ((halfStepIndex α E Δ θ t : ℝ) * (Real.log (phiRate α E Δ σ) - E)) := by
    refine eventually_atTop.mpr ⟨0, fun t ht ↦ ?_⟩
    rw [halfC_halfLineSol_eq_bromwichHalfPlaneReal hα hE hED hδ0 ht,
      bromwichHalfPlaneReal_halfLaplaceCExt_eq_add hα hE hED hδ0 hδA.ne,
      bromwichHalfPlaneReal_halfLaplaceH_eq_HExt hα hδ0 hδA.ne hE, add_div]
  simpa using (hell.add hh).congr' (hcongr.mono fun _ h ↦ h.symm)

/-- Supercritical above-$w_A$ asymptotics ($\Delta > \Delta_c$, $w_A < w_\theta$):
$$\lim_{t \to \infty} \frac{n_k(t)}{e^{z_A t - k E}} =
  \frac{z_A + e^\sigma}{z_A (z_A - z_S)} > 0.$$ -/
theorem tendsto_halfC_supercrit_large {α E Δ σ θ : ℝ} (hα : 0 < α) (hE : 0 < E)
    (hΔ : critDelta α E σ < Δ) (hθ : 0 ≤ θ) (hwAθ : halfRescaledWA α E Δ σ < halfSaddleW θ) :
    Tendsto (fun t : ℝ ↦
        halfC (halfLineSol α E Δ σ t) (halfStepIndex α E Δ θ t) /
          Real.exp (halfPoleA α E Δ σ * t - (halfStepIndex α E Δ θ t : ℝ) * E))
      atTop (𝓝 ((halfPoleA α E Δ σ + Real.exp σ) /
        (halfPoleA α E Δ σ * (halfPoleA α E Δ σ - halfPoleS E σ)))) := by
  have hΔ0 : 0 < Δ := (critDelta_pos hα hE σ).trans hΔ
  have hED : 0 < E + Δ := add_pos hE hΔ0
  have hzA_pos : 0 < halfPoleA α E Δ σ := (halfPoleA_pos_iff hα hE Δ σ).mpr hΔ
  have hzS_neg : halfPoleS E σ < 0 := halfPoleS_neg hE σ
  set δ : ℝ := halfSaddleX α E Δ σ θ
  have hAδ : halfPoleA α E Δ σ < δ :=
    (lt_halfSaddleX_iff hα E Δ σ θ (halfPoleA α E Δ σ)).mpr
      (by simpa [halfRescaledWA_def] using hwAθ)
  have hδ0 : 0 < δ := hzA_pos.trans hAδ
  have hδ_z2 : halfBranchZ2 α E Δ σ < δ := (halfBranchZ2_neg hα.le E Δ σ).trans hδ0
  have hδS : δ ≠ halfPoleS E σ := (hzS_neg.trans hδ0).ne'
  have hθM : θ ≠ halfThetaM E Δ := fun h ↦ by
    rw [h, halfSaddleW_halfThetaM hα.ne' E Δ σ] at hwAθ
    exact hwAθ.false
  have hΦ : halfPhasePhi θ (halfRescaledWReal α E Δ σ δ) + θ * ((E + Δ) / 2) <
      halfRescaledWA α E Δ σ := by
    rw [halfRescaledWReal_halfSaddleX hα.ne' E Δ σ θ, ← halfPhaseMax_def]
    exact halfPhaseMax_lt_wA_of_ne hα.ne' hED.le σ hθ hθM
  have hh := tendsto_re_verticalLineIntegral_halfLaplaceHExt_div_poleA_zero hα hED.le σ θ δ hθ
    hδ_z2 hδ0.ne' hδS hAδ.ne' hΦ
  set c₀ : ℝ := coeffAZero α E Δ σ * steadySignalFrac E σ
  set cS : ℝ := (halfPoleS E σ - halfPoleA α E Δ σ)⁻¹ *
    ((halfPoleS E σ + Real.exp σ) / halfPoleS E σ)
  set cA : ℝ := (halfPoleA α E Δ σ + Real.exp σ) /
    (halfPoleA α E Δ σ * (halfPoleA α E Δ σ - halfPoleS E σ))
  have hell : Tendsto (fun t : ℝ ↦
      bromwichHalfPlaneReal δ (halfLaplaceEll α E Δ σ (halfStepIndex α E Δ θ t)) t /
        Real.exp (halfPoleA α E Δ σ * t - (halfStepIndex α E Δ θ t : ℝ) * E)) atTop (𝓝 cA) := by
    have hcongr : ∀ᶠ t in atTop,
        bromwichHalfPlaneReal δ (halfLaplaceEll α E Δ σ (halfStepIndex α E Δ θ t)) t /
            Real.exp (halfPoleA α E Δ σ * t - (halfStepIndex α E Δ θ t : ℝ) * E) =
          c₀ * Real.exp (-halfPoleA α E Δ σ * t) +
            cS * Real.exp ((halfPoleS E σ - halfPoleA α E Δ σ) * t) + cA := by
      refine eventually_atTop.mpr ⟨0, fun t ht ↦ ?_⟩
      set k : ℕ := halfStepIndex α E Δ θ t
      rw [bromwichHalfPlaneReal_halfLaplaceEll_supercrit_gt hα hE hΔ hAδ ht k]
      have hdiv_A : Real.exp (-(k : ℝ) * E) / Real.exp (halfPoleA α E Δ σ * t - (k : ℝ) * E) =
          Real.exp (-halfPoleA α E Δ σ * t) := by
        rw [← Real.exp_sub]; congr 1; ring
      have hdiv_S : Real.exp (-(k : ℝ) * E) * Real.exp (halfPoleS E σ * t) /
          Real.exp (halfPoleA α E Δ σ * t - (k : ℝ) * E) =
          Real.exp ((halfPoleS E σ - halfPoleA α E Δ σ) * t) := by
        rw [← Real.exp_add, ← Real.exp_sub]; congr 1; ring
      have hdiv_eq : Real.exp (-(k : ℝ) * E) * Real.exp (halfPoleA α E Δ σ * t) /
          Real.exp (halfPoleA α E Δ σ * t - (k : ℝ) * E) = 1 := by
        rw [← Real.exp_add, show -(k : ℝ) * E + halfPoleA α E Δ σ * t =
          halfPoleA α E Δ σ * t - (k : ℝ) * E by ring, div_self (Real.exp_ne_zero _)]
      dsimp only [c₀, cS, cA]
      calc Real.exp (-(k : ℝ) * E) * (c₀ + Real.exp (halfPoleS E σ * t) * cS +
              Real.exp (halfPoleA α E Δ σ * t) * cA) /
            Real.exp (halfPoleA α E Δ σ * t - (k : ℝ) * E)
          = c₀ * (Real.exp (-(k : ℝ) * E) / Real.exp (halfPoleA α E Δ σ * t - (k : ℝ) * E)) +
              cS * (Real.exp (-(k : ℝ) * E) * Real.exp (halfPoleS E σ * t) /
                Real.exp (halfPoleA α E Δ σ * t - (k : ℝ) * E)) +
              cA * (Real.exp (-(k : ℝ) * E) * Real.exp (halfPoleA α E Δ σ * t) /
                Real.exp (halfPoleA α E Δ σ * t - (k : ℝ) * E)) := by ring
        _ = _ := by rw [hdiv_A, hdiv_S, hdiv_eq, mul_one]
    have h0 : Tendsto (fun t : ℝ ↦ c₀ * Real.exp (-halfPoleA α E Δ σ * t)) atTop (𝓝 0) := by
      simpa using tendsto_add_mul_exp_neg_mul_zero 0 c₀ hzA_pos
    have hS : Tendsto (fun t : ℝ ↦ cS * Real.exp ((halfPoleS E σ - halfPoleA α E Δ σ) * t)) atTop
        (𝓝 0) := by
      have hc_pos : 0 < halfPoleA α E Δ σ - halfPoleS E σ := by linarith
      simpa [neg_sub] using tendsto_add_mul_exp_neg_mul_zero 0 cS hc_pos
    have hadd : Tendsto (fun t : ℝ ↦ c₀ * Real.exp (-halfPoleA α E Δ σ * t) +
        cS * Real.exp ((halfPoleS E σ - halfPoleA α E Δ σ) * t) + cA) atTop (𝓝 cA) := by
      simpa using (h0.add hS).add_const cA
    exact hadd.congr' (hcongr.mono fun _ h ↦ h.symm)
  have hcongr : ∀ᶠ t in atTop,
      halfC (halfLineSol α E Δ σ t) (halfStepIndex α E Δ θ t) /
          Real.exp (halfPoleA α E Δ σ * t - (halfStepIndex α E Δ θ t : ℝ) * E) =
        bromwichHalfPlaneReal δ (halfLaplaceEll α E Δ σ (halfStepIndex α E Δ θ t)) t /
          Real.exp (halfPoleA α E Δ σ * t - (halfStepIndex α E Δ θ t : ℝ) * E) +
        (verticalLineIntegral δ (fun z : ℂ ↦ Complex.exp (z * (t : ℂ)) *
            halfLaplaceHExt α E Δ σ (halfStepIndex α E Δ θ t) z)).re /
          Real.exp (halfPoleA α E Δ σ * t - (halfStepIndex α E Δ θ t : ℝ) * E) := by
    refine eventually_atTop.mpr ⟨0, fun t ht ↦ ?_⟩
    rw [halfC_halfLineSol_eq_bromwichHalfPlaneReal hα hE hED hδ0 ht,
      bromwichHalfPlaneReal_halfLaplaceCExt_eq_add hα hE hED hδ0 hAδ.ne',
      bromwichHalfPlaneReal_halfLaplaceH_eq_HExt hα hδ0 hAδ.ne' hE, add_div]
  simpa using (hell.add hh).congr' (hcongr.mono fun _ h ↦ h.symm)

/-- Erratum counterexample for the written $w_S$ vs $w_0$ threshold in Theorem
`theo:half line asymptotics delta supercrit` (`main.tex:1495-1502`): at
$(\alpha, E, \Delta, \sigma, \theta) = (1, 1, 1, 0, 1/2)$, $w_S < w_\theta < w_0$, yet the
normalized concentration converges to $A(0)B(0)\overline{n}_S \ne 0$. -/
theorem halfLine_supercrit_mid_nonzero_erratum :
    critDelta 1 1 0 < 1 ∧
      halfRescaledWS 1 1 1 0 < halfSaddleW (1 / 2) ∧
      halfSaddleW (1 / 2) < halfRescaledWZero 1 1 1 0 ∧
      coeffAZero 1 1 1 0 * coeffBZero 1 1 1 0 * steadySignalFrac 1 0 ≠ 0 ∧
      Tendsto (fun t : ℝ ↦
          halfC (halfLineSol 1 1 1 0 t) (halfStepIndex 1 1 1 (1 / 2) t) /
            Real.exp ((halfStepIndex 1 1 1 (1 / 2) t : ℝ) * (Real.log (phiRate 1 1 1 0) - 1)))
        atTop (𝓝 (coeffAZero 1 1 1 0 * coeffBZero 1 1 1 0 * steadySignalFrac 1 0)) := by
  have he_gt2 : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero (α := ℝ))]
  have he_lt3 : Real.exp 1 < 3 := by
    linarith [Real.exp_one_lt_d9]
  have hcrit : critDelta 1 1 0 < 1 := by
    have hE1 : 0 < Real.exp 1 - 1 := by linarith
    rw [critDelta_def, Real.exp_zero, one_mul]
    rw [Real.log_lt_iff_lt_exp (by positivity)]
    rw [add_div' _ _ _ hE1.ne', div_lt_iff₀ hE1]
    nlinarith
  have hwS : halfRescaledWS 1 1 1 0 < 1 := by
    rw [halfRescaledWS_eq one_ne_zero]
    have h1m : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
    simp only [sub_self, zero_div, Real.cosh_zero]
    have hpos : 0 < Real.exp (-((1 + 1) / 2 : ℝ)) / (2 * 1 * (1 - Real.exp (-1))) := by
      positivity
    linarith
  have hwθ_gt1 : 1 < halfSaddleW (1 / 2) := one_lt_halfSaddleW (by norm_num)
  have hwθ_lt : halfSaddleW (1 / 2) < 9 / 8 := by
    rw [halfSaddleW_def, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9 / 8)]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  have hw0_gt : 9 / 8 < halfRescaledWZero 1 1 1 0 := by
    rw [halfRescaledWZero_eq one_ne_zero]
    have hexp_inv : (1 : ℝ) / 3 < Real.exp (-1) := by
      rw [Real.exp_neg]
      simpa [one_div] using one_div_lt_one_div_of_lt (Real.exp_pos 1) he_lt3
    have h0 : (0 : ℝ) - (1 + 1) / 2 = -1 := by norm_num
    have h1 : ((1 : ℝ) - 1) / 2 = 0 := by norm_num
    rw [h0, h1, Real.cosh_zero]
    linarith
  have hne : coeffAZero 1 1 1 0 * coeffBZero 1 1 1 0 * steadySignalFrac 1 0 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (coeffAZero_neg_of_gt zero_lt_one zero_lt_one hcrit).ne
      (coeffBZero_neg_of_pos zero_lt_one zero_lt_one 1 0).ne)
      (steadySignalFrac_pos zero_lt_one 0).ne'
  refine ⟨hcrit, hwS.trans hwθ_gt1, hwθ_lt.trans hw0_gt, hne, ?_⟩
  exact tendsto_halfC_supercrit_small zero_lt_one zero_lt_one hcrit (by norm_num)
    (hwθ_lt.trans hw0_gt)

private lemma not_tendsto_nhds_zero_of_tendsto_atTop {f : ℝ → ℝ} (hf : Tendsto f atTop atTop) :
    ¬ Tendsto f atTop (𝓝 0) := fun h ↦ by
  obtain ⟨M1, hM1⟩ := eventually_atTop.mp (hf.eventually (eventually_gt_atTop 1))
  obtain ⟨M2, hM2⟩ := eventually_atTop.mp (h.eventually (Metric.ball_mem_nhds 0 zero_lt_one))
  have hmem := hM2 (max M1 M2) (le_max_right _ _)
  rw [Real.dist_eq, sub_zero] at hmem
  linarith [hM1 (max M1 M2) (le_max_left _ _), (abs_lt.mp hmem).2]

/-- Standard-Lean-axioms refutation of Theorem
`theo:half line asymptotics delta supercrit`, Item 2 (`main.tex:1499-1502`, `arXiv:2508.19983`):
for ALL $\alpha, E > 0$ and $\Delta > \Delta_c$, there exists $\theta > 0$ with $w_\theta > w_S$
such that under all three mathematical readings of $\varphi(\sqrt{1+\theta^2})$,
$n_{\lfloor \theta \tau \rfloor}(t) / \exp(k(\log \varphi_{\text{reading}} - E)) \to +\infty$,
so the claimed limit $0$ fails. -/
theorem halfLine_supercrit_item2_refuted {α E σ Δ : ℝ} (hα : 0 < α) (hE : 0 < E)
    (hΔ : critDelta α E σ < Δ) :
    ∃ θ : ℝ, 0 < Δ ∧ 0 < θ ∧ halfRescaledWS α E Δ σ < halfSaddleW θ ∧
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
  have hΔ0 : 0 < Δ := (critDelta_pos hα hE σ).trans hΔ
  have hED : 0 < E + Δ := add_pos hE hΔ0
  set B : ℝ := max (halfPoleA α E Δ σ)
    (max (halfRescaledWA α E Δ σ) (Real.log (1 + α * (Real.exp Δ - 1) * (Real.exp E - 1))))
  set θ : ℝ := max (halfThetaM E Δ) B + 1
  have hθM_nn : 0 ≤ halfThetaM E Δ := by
    rw [halfThetaM_def, Real.sinh_eq]
    exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))) two_pos.le
  have hθ : 0 < θ := by
    have : 0 ≤ max (halfThetaM E Δ) B := hθM_nn.trans (le_max_left _ _)
    dsimp only [θ]; linarith
  have hθ_gt_B : B < θ := lt_of_le_of_lt (le_max_right _ _) (by dsimp only [θ]; linarith)
  have hwθ_gt_θ : θ < halfSaddleW θ := by
    rw [halfSaddleW_def]
    nth_rw 1 [← Real.sqrt_sq hθ.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  have hwθ_gt_A : halfPoleA α E Δ σ < halfSaddleW θ :=
    ((le_max_left _ _).trans_lt hθ_gt_B).trans hwθ_gt_θ
  have hwAθ : halfRescaledWA α E Δ σ < halfSaddleW θ :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans_lt hθ_gt_B).trans hwθ_gt_θ
  have hw0A : halfRescaledWZero α E Δ σ < halfRescaledWA α E Δ σ :=
    (w0_lt_halfRescaledWA_iff hα hE Δ σ).mpr hΔ
  have hwSθ : halfRescaledWS α E Δ σ < halfSaddleW θ :=
    ((halfRescaledWS_lt_w0 hα hE Δ σ).trans hw0A).trans hwAθ
  have hzA_pos : 0 < halfPoleA α E Δ σ := (halfPoleA_pos_iff hα hE Δ σ).mpr hΔ
  have hzS_neg : halfPoleS E σ < 0 := halfPoleS_neg hE σ
  set cA : ℝ := (halfPoleA α E Δ σ + Real.exp σ) /
    (halfPoleA α E Δ σ * (halfPoleA α E Δ σ - halfPoleS E σ))
  have hcA_pos : 0 < cA := by
    have hnum : 0 < halfPoleA α E Δ σ + Real.exp σ := by linarith [Real.exp_pos σ]
    have hden : 0 < halfPoleA α E Δ σ * (halfPoleA α E Δ σ - halfPoleS E σ) :=
      mul_pos hzA_pos (by linarith)
    exact div_pos hnum hden
  have hmain := tendsto_halfC_supercrit_large hα hE hΔ hθ.le hwAθ
  refine ⟨θ, hΔ0, hθ, hwSθ, fun φθ hφ_cases ↦ ?_⟩
  have hφ_bounds : 0 < φθ ∧ φθ < 1 := by
    rcases hφ_cases with rfl | rfl | rfl
    · refine ⟨phiRate_pos hα E Δ _, (phiRate_lt_one_iff hα hE Δ _).mpr ?_⟩
      have hlog_lt : Real.log (1 + α * (Real.exp Δ - 1) * (Real.exp E - 1)) < halfSaddleW θ :=
        (((le_max_right _ _).trans (le_max_right _ _)).trans_lt hθ_gt_B).trans hwθ_gt_θ
      have hE1 : 0 < Real.exp E - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hE)
      have hΔ1 : 0 < Real.exp Δ - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hΔ0)
      have harg_pos : 0 < 1 + α * (Real.exp Δ - 1) * (Real.exp E - 1) := by positivity
      have hexp_gt : 1 + α * (Real.exp Δ - 1) * (Real.exp E - 1) < Real.exp (halfSaddleW θ) :=
        (Real.log_lt_iff_lt_exp harg_pos).mp hlog_lt
      have hmul_pos : 0 < α * (Real.exp E - 1) := mul_pos hα hE1
      have hlt_mul : (Real.exp Δ - 1) * (α * (Real.exp E - 1)) < Real.exp (halfSaddleW θ) := by
        have heq : (Real.exp Δ - 1) * (α * (Real.exp E - 1)) =
            α * (Real.exp Δ - 1) * (Real.exp E - 1) := by ring
        linarith
      have hexp_Δ : Real.exp Δ < 1 + Real.exp (halfSaddleW θ) / (α * (Real.exp E - 1)) := by
        linarith [(lt_div_iff₀ hmul_pos).mpr hlt_mul]
      have hpos : 0 < 1 + Real.exp (halfSaddleW θ) / (α * (Real.exp E - 1)) := by positivity
      rwa [critDelta_def, Real.lt_log_iff_exp_lt hpos]
    · have hz2_lt : halfBranchZ2 α E Δ σ < halfSaddleW θ :=
        (halfBranchZ2_neg hα.le E Δ σ).trans (zero_lt_one.trans_le (one_le_halfSaddleW θ))
      exact ⟨halfPhiReal_pos_of_le hα E Δ σ hz2_lt.le,
        (halfPhiReal_lt_one_iff hα hED.le σ hz2_lt.le).mpr hwθ_gt_A⟩
    · have hz2_lt : halfBranchZ2 α E Δ σ < halfSaddleX α E Δ σ θ :=
        halfBranchZ2_lt_halfSaddleX hα E Δ σ hθ.ne'
      have hxA : halfPoleA α E Δ σ < halfSaddleX α E Δ σ θ :=
        (lt_halfSaddleX_iff hα E Δ σ θ (halfPoleA α E Δ σ)).mpr
          (by simpa [halfRescaledWA_def] using hwAθ)
      exact ⟨halfPhiReal_pos_of_le hα E Δ σ hz2_lt.le,
        (halfPhiReal_lt_one_iff hα hED.le σ hz2_lt.le).mpr hxA⟩
  have hlog_neg : Real.log φθ < 0 := Real.log_neg hφ_bounds.1 hφ_bounds.2
  have hfactor : Tendsto (fun t : ℝ ↦
      Real.exp (halfPoleA α E Δ σ * t - (halfStepIndex α E Δ θ t : ℝ) * E) /
        Real.exp ((halfStepIndex α E Δ θ t : ℝ) * (Real.log φθ - E))) atTop atTop := by
    have hsimp : (fun t : ℝ ↦
        Real.exp (halfPoleA α E Δ σ * t - (halfStepIndex α E Δ θ t : ℝ) * E) /
          Real.exp ((halfStepIndex α E Δ θ t : ℝ) * (Real.log φθ - E))) =
        fun t : ℝ ↦ Real.exp (halfPoleA α E Δ σ * t +
          (halfStepIndex α E Δ θ t : ℝ) * (-Real.log φθ)) := by
      ext t; rw [← Real.exp_sub]; congr 1; ring
    rw [hsimp]
    refine Real.tendsto_exp_atTop.comp (tendsto_atTop_mono (fun t ↦ ?_)
      (Tendsto.const_mul_atTop hzA_pos tendsto_id))
    have hk_nn : (0 : ℝ) ≤ (halfStepIndex α E Δ θ t : ℝ) * (-Real.log φθ) :=
      mul_nonneg (Nat.cast_nonneg _) (neg_nonneg.mpr hlog_neg.le)
    dsimp only [id_eq]; linarith
  have htop : Tendsto (fun t : ℝ ↦
      halfC (halfLineSol α E Δ σ t) (halfStepIndex α E Δ θ t) /
        Real.exp ((halfStepIndex α E Δ θ t : ℝ) * (Real.log φθ - E))) atTop atTop := by
    have hprod := Tendsto.pos_mul_atTop hcA_pos hmain hfactor
    refine hprod.congr fun t ↦ ?_
    rw [div_mul_div_cancel₀ (Real.exp_ne_zero _)]
  exact ⟨htop, not_tendsto_nhds_zero_of_tendsto_atTop htop⟩

end SupercriticalAsymptotics

end Papers.arxiv_2508_19983
