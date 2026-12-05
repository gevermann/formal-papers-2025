module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Carfagnini, "A note on small
   probabilities for spherical random fields at a critical regime", arXiv:2508.08562 (v1),
   https://arxiv.org/abs/2508.08562. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LambertQuadratic
public import PaperLib.Analysis.SpecialFunctions.LegendrePoly
public import Papers.arxiv_2508_08562.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Appendix: Lambert Equations, Legendre Estimates, and Logarithmic Integrals

Formalizes Section 5 (Appendix) of `Final_Paper.tex`
(lines 663–728, `arXiv:2508.08562v1`):

1. **Lambert $W$ branches and roots of $\theta^2 |\ln \theta| = \varepsilon^2$**
   (Section 5.1, Lemma 5.1 `\label{l.approx}`): basic identities,
   derivative, and small-argument asymptotics of $W_0$ and $W_{-1}$; existence, ordering
   $0 < \theta_1(\varepsilon) < e^{-1/2} < \theta_2(\varepsilon) < 1 < \theta_3(\varepsilon)$,
   and exhaustion of the three positive solutions $\theta_i(\varepsilon)$; asymptotic expansions
   of $\theta_1(\varepsilon)^2$, $\theta_2(\varepsilon)$, and $\theta_3(\varepsilon)$ as
   $\varepsilon \to 0^+$; the exact leading coefficient $1$ in
   $\theta_1(\varepsilon)^2 = \varepsilon^2 |\ln \varepsilon|^{-1} +
   o(\varepsilon^2 |\ln \varepsilon|^{-1})$; and refutation of the factor $4$ at line 332.
2. **Legendre polynomial small-angle bound** (Section 5.2, Lemma 5.2
   `\label{lemma.taylor.expansion.Pl}`): global upper bound
   $1 - P_\ell(\cos \theta) \le \ell^2 \theta^2 + \ell^4 \theta^4$, strict positivity on
   $\ell \ge 1$ and $\theta \in (0, \pi)$, and counterexamples at $\ell = 0$ and $\theta = 0$.
3. **Weighted logarithmic integral bound** (Section 5.2, Lemma 5.3
   `\label{lemma.integral.bound}`): repaired upper bound on $(0, a_0]$ for any $a_0 \in (0, 1)$
   and $p < 1$, together with refutation of a uniform constant over $a \in (0, 1)$.

## Main declarations

* `Papers.arxiv_2508_08562.lambert_branch_properties`: defining identities, derivative, and
  asymptotic behavior of $W_0$ and $W_{-1}$.
* `Papers.arxiv_2508_08562.lambert_eqn_three_solutions`,
  `Papers.arxiv_2508_08562.rho_eq_iff_sq_mul_abs_log_eq`,
  `Papers.arxiv_2508_08562.rho_lambertTheta_eq`: exact classification and ordering of the
  three positive solutions to $\theta^2 |\ln \theta| = \varepsilon^2$ (equivalently
  $\rho(\theta) = \varepsilon$).
* `Papers.arxiv_2508_08562.lambertTheta_asymptotics`,
  `Papers.arxiv_2508_08562.lambertThetaSmall_sq_asymp_one`,
  `Papers.arxiv_2508_08562.not_lambertThetaSmall_four_asymp`: small-$\varepsilon$ asymptotics
  for $\theta_1, \theta_2, \theta_3$ and verification that the coefficient of
  $\varepsilon^2 |\ln \varepsilon|^{-1}$ in $\theta_1(\varepsilon)^2$ is $1$ rather than $4$.
* `Papers.arxiv_2508_08562.lemma_taylor_expansion_Pl`,
  `Papers.arxiv_2508_08562.lemma_taylor_expansion_Pl_nonneg`,
  `Papers.arxiv_2508_08562.counterexample_lemma_taylor_expansion_Pl_deg_zero`,
  `Papers.arxiv_2508_08562.counterexample_lemma_taylor_expansion_Pl_at_zero`,
  `Papers.arxiv_2508_08562.not_exists_delta_lemma_taylor_expansion_Pl`:
  small-angle Legendre estimates and boundary counterexamples for strict positivity.
* `Papers.arxiv_2508_08562.lemma_integral_bound_repaired`,
  `Papers.arxiv_2508_08562.not_exists_uniform_integral_bound_at`,
  `Papers.arxiv_2508_08562.counterexample_lemma_integral_bound_unbounded_near_one`:
  repaired integral estimate on $(0, a_0]$ and unboundedness near $a = 1$.

## Source correspondence

* `Final_Paper.tex`:
  - Section 5.1 (`\label{sub.sec.lambert}`, `\eqref{eqn.lambert}`, `\eqref{eqn.prop.lambert}`,
    lines 665–681): `lambert_branch_properties`.
  - Lemma 5.1 (`\label{l.approx}`, `\eqref{e.log}`, `\eqref{e.asymptotic1}`,
    `\eqref{e.asymptotic2}`, lines 685–711) and line 332: `lambert_eqn_three_solutions`,
    `rho_eq_iff_sq_mul_abs_log_eq`, `rho_lambertTheta_eq`, `lambertTheta_asymptotics`,
    `lambertThetaSmall_sq_asymp_one`, `not_lambertThetaSmall_four_asymp`.
  - Lemma 5.2 (`\label{lemma.taylor.expansion.Pl}`, lines 716–721):
    `lemma_taylor_expansion_Pl`, `lemma_taylor_expansion_Pl_nonneg`,
    `counterexample_lemma_taylor_expansion_Pl_deg_zero`,
    `counterexample_lemma_taylor_expansion_Pl_at_zero`,
    `not_exists_delta_lemma_taylor_expansion_Pl`.
  - Lemma 5.3 (`\label{lemma.integral.bound}`, `\eqref{eqn.integral.bound}`, lines 723–728):
    `lemma_integral_bound_repaired`, `not_exists_uniform_integral_bound_at`,
    `counterexample_lemma_integral_bound_unbounded_near_one`.

## Formalization notes

1. In `Final_Paper.tex:332` (`arXiv:2508.08562v1`), invoking Lemma 5.1
   writes $\theta_1(\varepsilon)^2 = 4\varepsilon^2 |\ln \varepsilon|^{-1} +
   o(\varepsilon^2 |\ln \varepsilon|^{-1})$. Since $|\ln(2\varepsilon^2)| \sim 2|\ln \varepsilon|$
   as $\varepsilon \to 0^+$, the correct asymptotic coefficient is $1$
   (`lambertThetaSmall_sq_asymp_one`), not $4$ (`not_lambertThetaSmall_four_asymp`).
2. In Lemma 5.2 (`\label{lemma.taylor.expansion.Pl}`, `Final_Paper.tex:716-721`), the strict
   inequality $0 < 1 - P_\ell(\cos \theta)$ omits the hypotheses $\ell \ge 1$ and
   $\theta \not\equiv 0 \pmod{2\pi}$ (`counterexample_lemma_taylor_expansion_Pl_deg_zero`,
   `counterexample_lemma_taylor_expansion_Pl_at_zero`); it holds on $\ell \ge 1$ and
   $\theta \in (0, \pi)$ (`lemma_taylor_expansion_Pl`).
3. In Lemma 5.3 (`\label{lemma.integral.bound}`, `Final_Paper.tex:723-728`), the bound
   $\int_0^a u^{-p} \sqrt{-\ln u}\,du \le c_p a^{1-p} \sqrt{-\ln a}$ cannot hold uniformly over
   all $a \in (0, 1)$ for any constant $c_p$ when $p < 1$, since the right-hand side vanishes as
   $a \to 1^-$ while the integral remains strictly positive
   (`not_exists_uniform_integral_bound_at`,
   `counterexample_lemma_integral_bound_unbounded_near_one`).
   Restricting to $a \in (0, a_0]$ for any fixed $a_0 \in (0, 1)$ repairs the estimate
   (`lemma_integral_bound_repaired`).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2508_08562

/-! ### 1. Lambert Function Branches and Small-Scale Solutions -/

/-- Defining equations, derivative, and small-argument asymptotics of the principal branch
$W_0$ and lower branch $W_{-1}$ of the Lambert $W$ function. -/
theorem lambert_branch_properties :
    (∀ {x : ℝ}, -Real.exp (-1) ≤ x → Real.lambertW x * Real.exp (Real.lambertW x) = x) ∧
    (∀ {x : ℝ}, x ∈ Set.Ico (-Real.exp (-1)) 0 →
      Real.lambertWNeg x * Real.exp (Real.lambertWNeg x) = x) ∧
    (∀ {x : ℝ}, x ∈ Set.Ioo (-Real.exp (-1)) 0 →
      HasDerivAt Real.lambertWNeg
        (Real.lambertWNeg x / (x * (1 + Real.lambertWNeg x))) x) ∧
    Tendsto (fun x : ℝ ↦ Real.lambertWNeg (-x) / Real.log x) (𝓝[>] 0) (𝓝 1) ∧
    ((fun x : ℝ ↦ Real.lambertW x - x) =o[𝓝 (0 : ℝ)] id) :=
  ⟨fun hx ↦ Real.lambertW_mul_exp hx,
    fun hx ↦ Real.lambertWNeg_mul_exp hx.1 hx.2,
    fun hx ↦ Real.hasDerivAt_lambertWNeg_div hx.1 hx.2,
    Real.tendsto_lambertWNeg_neg_div_log,
    Real.isLittleO_lambertW_sub_id_nhds_zero⟩

/-- For any $\varepsilon > 0$ with $2\varepsilon^2 < e^{-1}$, the three values
$\theta_1(\varepsilon) = \exp(\frac{1}{2} W_{-1}(-2\varepsilon^2))$,
$\theta_2(\varepsilon) = \exp(\frac{1}{2} W_0(-2\varepsilon^2))$, and
$\theta_3(\varepsilon) = \exp(\frac{1}{2} W_0(2\varepsilon^2))$ are distinct positive
solutions to $\theta^2 |\ln \theta| = \varepsilon^2$ ordered as
$0 < \theta_1(\varepsilon) < e^{-1/2} < \theta_2(\varepsilon) < 1 < \theta_3(\varepsilon)$,
and every positive solution equals one of these three values. -/
theorem lambert_eqn_three_solutions {ε : ℝ} (hε : 0 < ε)
    (hbd : 2 * ε ^ 2 < Real.exp (-1)) :
    0 < Real.lambertThetaSmall ε ∧
      Real.lambertThetaSmall ε < Real.exp (-1 / 2) ∧
      Real.exp (-1 / 2) < Real.lambertThetaMid ε ∧
      Real.lambertThetaMid ε < 1 ∧
      1 < Real.lambertThetaLarge ε ∧
      Real.lambertThetaSmall ε ^ 2 * |Real.log (Real.lambertThetaSmall ε)| = ε ^ 2 ∧
      Real.lambertThetaMid ε ^ 2 * |Real.log (Real.lambertThetaMid ε)| = ε ^ 2 ∧
      Real.lambertThetaLarge ε ^ 2 * |Real.log (Real.lambertThetaLarge ε)| = ε ^ 2 ∧
      ∀ θ : ℝ, 0 < θ → θ ^ 2 * |Real.log θ| = ε ^ 2 →
        θ = Real.lambertThetaSmall ε ∨
          θ = Real.lambertThetaMid ε ∨
          θ = Real.lambertThetaLarge ε := by
  have hord := Real.lambertThetaSmall_order hε hbd
  exact ⟨hord.1, hord.2.1, hord.2.2.1, hord.2.2.2.1, hord.2.2.2.2,
    Real.lambertThetaSmall_sq_mul_abs_log hε hbd.le,
    Real.lambertThetaMid_sq_mul_abs_log hε hbd.le,
    Real.lambertThetaLarge_sq_mul_abs_log hε,
    fun θ hθ heq ↦ Real.eq_lambertTheta_of_sq_mul_abs_log_eq hθ hε hbd.le heq⟩

/-- For $\theta > 0$ and $\varepsilon > 0$, the critical-modulus level equation
$\rho(\theta) = \varepsilon$ is equivalent to $\theta^2 |\ln \theta| = \varepsilon^2$. -/
theorem rho_eq_iff_sq_mul_abs_log_eq {θ ε : ℝ} (hθ : 0 < θ) (hε : 0 < ε) :
    rho θ = ε ↔ θ ^ 2 * |Real.log θ| = ε ^ 2 := by
  constructor
  · intro h
    rw [← h, rho_of_pos hθ, mul_pow, Real.sq_sqrt (abs_nonneg _)]
  · intro h
    have hsq : rho θ ^ 2 = ε ^ 2 := by
      rw [rho_of_pos hθ, mul_pow, Real.sq_sqrt (abs_nonneg _), h]
    nlinarith [rho_nonneg θ]

/-- Every Lambert root $\theta_i(\varepsilon)$ ($i \in \{1, 2, 3\}$) solves
$\rho(\theta_i(\varepsilon)) = \varepsilon$ whenever $\varepsilon > 0$ and
$2\varepsilon^2 \le e^{-1}$. -/
theorem rho_lambertTheta_eq {ε : ℝ} (hε : 0 < ε) (hbd : 2 * ε ^ 2 ≤ Real.exp (-1)) :
    rho (Real.lambertThetaSmall ε) = ε ∧
      rho (Real.lambertThetaMid ε) = ε ∧
      rho (Real.lambertThetaLarge ε) = ε := by
  have h1 : 0 < Real.lambertThetaSmall ε := by
    rw [Real.lambertThetaSmall_def]; exact Real.exp_pos _
  have h2 : 0 < Real.lambertThetaMid ε := by
    rw [Real.lambertThetaMid_def]; exact Real.exp_pos _
  have h3 : 0 < Real.lambertThetaLarge ε := by
    rw [Real.lambertThetaLarge_def]; exact Real.exp_pos _
  exact ⟨(rho_eq_iff_sq_mul_abs_log_eq h1 hε).mpr (Real.lambertThetaSmall_sq_mul_abs_log hε hbd),
    (rho_eq_iff_sq_mul_abs_log_eq h2 hε).mpr (Real.lambertThetaMid_sq_mul_abs_log hε hbd),
    (rho_eq_iff_sq_mul_abs_log_eq h3 hε).mpr (Real.lambertThetaLarge_sq_mul_abs_log hε)⟩

/-- Small-$\varepsilon$ asymptotic expansions of $\theta_1(\varepsilon)^2$,
$\theta_2(\varepsilon)$, and $\theta_3(\varepsilon)$ as $\varepsilon \to 0^+$. -/
theorem lambertTheta_asymptotics :
    ((fun ε : ℝ ↦ Real.lambertThetaSmall ε ^ 2 - 2 * ε ^ 2 / |Real.log (2 * ε ^ 2)|)
      =o[nhdsWithin 0 (Set.Ioi 0)] (fun ε : ℝ ↦ ε ^ 2 / |Real.log ε|)) ∧
    ((fun ε : ℝ ↦ Real.lambertThetaMid ε - (1 - ε ^ 2))
      =o[nhdsWithin 0 (Set.Ioi 0)] (fun ε : ℝ ↦ ε ^ 2)) ∧
    ((fun ε : ℝ ↦ Real.lambertThetaLarge ε - (1 + ε ^ 2))
      =o[nhdsWithin 0 (Set.Ioi 0)] (fun ε : ℝ ↦ ε ^ 2)) :=
  ⟨Real.isLittleO_lambertThetaSmall_sq_sub, Real.isLittleO_lambertThetaMid_sub,
    Real.isLittleO_lambertThetaLarge_sub⟩

private lemma tendsto_two_abs_log_div_abs_log_two_sq :
    Tendsto (fun ε : ℝ ↦ 2 * |Real.log ε| / |Real.log (2 * ε ^ 2)|) (𝓝[>] 0) (𝓝 1) := by
  have hlog_inv : Tendsto (fun ε : ℝ ↦ (Real.log ε)⁻¹) (𝓝[>] 0) (𝓝 0) :=
    tendsto_inv_atBot_zero.comp Real.tendsto_log_nhdsGT_zero
  have hsum : Tendsto (fun ε : ℝ ↦ 2 + Real.log 2 * (Real.log ε)⁻¹) (𝓝[>] 0) (𝓝 2) := by
    simpa using tendsto_const_nhds.add (hlog_inv.const_mul (Real.log 2))
  have hinv : Tendsto (fun ε : ℝ ↦ 2 / (2 + Real.log 2 * (Real.log ε)⁻¹)) (𝓝[>] 0) (𝓝 1) := by
    have h1 : Tendsto (fun ε : ℝ ↦ 2 * (2 + Real.log 2 * (Real.log ε)⁻¹)⁻¹)
        (𝓝[>] 0) (𝓝 (2 * (2 : ℝ)⁻¹)) := (hsum.inv₀ (by norm_num)).const_mul 2
    rw [show (2 : ℝ) * (2 : ℝ)⁻¹ = 1 by norm_num] at h1
    simpa [div_eq_mul_inv] using h1
  refine hinv.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
  have hε0 : 0 < ε := hε.1
  have hε1 : ε < 1 := by linarith [hε.2]
  have h2ε0 : 0 < 2 * ε ^ 2 := mul_pos zero_lt_two (sq_pos_of_pos hε0)
  have h2ε1 : 2 * ε ^ 2 < 1 := by nlinarith [hε.2]
  have hlog1 : Real.log ε < 0 := Real.log_neg hε0 hε1
  have hlog2 : Real.log (2 * ε ^ 2) < 0 := Real.log_neg h2ε0 h2ε1
  have hlog2_eq : Real.log (2 * ε ^ 2) = Real.log 2 + 2 * Real.log ε := by
    rw [Real.log_mul two_ne_zero (sq_pos_of_pos hε0).ne', Real.log_pow]; norm_num
  have hlog2_add : Real.log 2 + 2 * Real.log ε ≠ 0 := hlog2_eq ▸ hlog2.ne
  have heq : 2 + Real.log 2 * (Real.log ε)⁻¹ = (Real.log 2 + 2 * Real.log ε) / Real.log ε := by
    rw [add_div, mul_div_cancel_right₀ _ hlog1.ne, div_eq_mul_inv]; ring
  rw [abs_of_neg hlog1, abs_of_neg hlog2, hlog2_eq, heq]
  field_simp [hlog1.ne, hlog2_add]

/-- Leading asymptotic equivalent for the smallest root squared:
$\theta_1(\varepsilon)^2 = \varepsilon^2 |\ln \varepsilon|^{-1} +
o(\varepsilon^2 |\ln \varepsilon|^{-1})$ as $\varepsilon \to 0^+$. -/
theorem lambertThetaSmall_sq_asymp_one :
    (fun ε : ℝ ↦ Real.lambertThetaSmall ε ^ 2 - ε ^ 2 / |Real.log ε|)
      =o[nhdsWithin 0 (Set.Ioi 0)] (fun ε : ℝ ↦ ε ^ 2 / |Real.log ε|) := by
  have hbridge :
      (fun ε : ℝ ↦ 2 * ε ^ 2 / |Real.log (2 * ε ^ 2)| - ε ^ 2 / |Real.log ε|)
        =o[𝓝[>] 0] (fun ε : ℝ ↦ ε ^ 2 / |Real.log ε|) := by
    rw [Asymptotics.isLittleO_iff_tendsto']
    · have hlim : Tendsto (fun ε : ℝ ↦ 2 * |Real.log ε| / |Real.log (2 * ε ^ 2)| - 1)
          (𝓝[>] 0) (𝓝 0) := by
        simpa using tendsto_two_abs_log_div_abs_log_two_sq.sub
          (tendsto_const_nhds (x := (1 : ℝ)))
      refine hlim.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
      have hε0 : 0 < ε := hε.1
      have hlog1 : Real.log ε < 0 := Real.log_neg hε0 (by linarith [hε.2])
      have hlog2 : Real.log (2 * ε ^ 2) < 0 :=
        Real.log_neg (mul_pos zero_lt_two (sq_pos_of_pos hε0)) (by nlinarith [hε.2])
      have ha1 : |Real.log ε| ≠ 0 := abs_ne_zero.mpr hlog1.ne
      have ha2 : |Real.log (2 * ε ^ 2)| ≠ 0 := abs_ne_zero.mpr hlog2.ne
      field_simp [hε0.ne', ha1, ha2]
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε hzero
      exfalso
      have hne : ε ^ 2 / |Real.log ε| ≠ 0 :=
        div_ne_zero (pow_ne_zero 2 hε.1.ne') (abs_ne_zero.mpr (Real.log_neg hε.1 hε.2).ne)
      exact hne hzero
  convert Real.isLittleO_lambertThetaSmall_sq_sub.add hbridge using 1
  ext ε; ring

/-- Refutation of the factor $4$ in
$\theta_1(\varepsilon)^2 = 4 \varepsilon^2 |\ln \varepsilon|^{-1} +
o(\varepsilon^2 |\ln \varepsilon|^{-1})$: the difference from
$4\varepsilon^2 |\ln \varepsilon|^{-1}$ is not $o(\varepsilon^2 |\ln \varepsilon|^{-1})$
as $\varepsilon \to 0^+$. -/
theorem not_lambertThetaSmall_four_asymp :
    ¬ ((fun ε : ℝ ↦ Real.lambertThetaSmall ε ^ 2 - 4 * (ε ^ 2 / |Real.log ε|))
      =o[nhdsWithin 0 (Set.Ioi 0)] (fun ε : ℝ ↦ ε ^ 2 / |Real.log ε|)) := by
  intro h4
  have hdiff : (fun ε : ℝ ↦ 3 * (ε ^ 2 / |Real.log ε|))
      =o[nhdsWithin 0 (Set.Ioi 0)] (fun ε : ℝ ↦ ε ^ 2 / |Real.log ε|) := by
    convert lambertThetaSmall_sq_asymp_one.sub h4 using 1
    ext ε; ring
  have hbound : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ‖3 * (ε ^ 2 / |Real.log ε|)‖ ≤ 1 * ‖ε ^ 2 / |Real.log ε|‖ :=
    (Asymptotics.isLittleO_iff.mp hdiff) zero_lt_one
  obtain ⟨ε, hε_mem, hε_bd⟩ :=
    (Filter.Eventually.and (Ioo_mem_nhdsGT zero_lt_one) hbound).exists
  have hg_pos : 0 < ε ^ 2 / |Real.log ε| :=
    div_pos (sq_pos_of_pos hε_mem.1) (abs_pos.mpr (Real.log_neg hε_mem.1 hε_mem.2).ne)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hg_pos.le] at hε_bd
  linarith

/-! ### 2. Legendre Polynomial Small-Angle Estimate -/

/-- Small-angle estimate for Legendre polynomials: for every degree $\ell \ge 1$ and every
$\theta \in (0, \pi)$, $0 < 1 - P_\ell(\cos \theta) \le \ell^2 \theta^2 + \ell^4 \theta^4$. -/
theorem lemma_taylor_expansion_Pl {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    0 < 1 - (Polynomial.legendre ℓ).eval (Real.cos θ) ∧
      1 - (Polynomial.legendre ℓ).eval (Real.cos θ) ≤
        (ℓ : ℝ) ^ 2 * θ ^ 2 + (ℓ : ℝ) ^ 4 * θ ^ 4 :=
  ⟨Polynomial.one_sub_legendre_cos_pos hℓ hθ.1 hθ.2, Polynomial.one_sub_legendre_cos_le ℓ θ⟩

/-- Global non-strict Legendre cosine bound: for all $\ell \in \mathbb{N}$ and
$\theta \in \mathbb{R}$,
$0 \le 1 - P_\ell(\cos \theta) \le \ell^2 \theta^2 + \ell^4 \theta^4$. -/
theorem lemma_taylor_expansion_Pl_nonneg (ℓ : ℕ) (θ : ℝ) :
    0 ≤ 1 - (Polynomial.legendre ℓ).eval (Real.cos θ) ∧
      1 - (Polynomial.legendre ℓ).eval (Real.cos θ) ≤
        (ℓ : ℝ) ^ 2 * θ ^ 2 + (ℓ : ℝ) ^ 4 * θ ^ 4 :=
  ⟨Polynomial.one_sub_legendre_cos_nonneg ℓ θ, Polynomial.one_sub_legendre_cos_le ℓ θ⟩

/-- At degree $\ell = 0$, $P_0(\cos \theta) = 1$ identically, so the strict positivity
$0 < 1 - P_0(\cos \theta)$ fails for every $\theta \in \mathbb{R}$. -/
theorem counterexample_lemma_taylor_expansion_Pl_deg_zero :
    ∀ θ : ℝ, ¬ (0 < 1 - (Polynomial.legendre 0).eval (Real.cos θ)) := by
  intro θ
  simp

/-- At $\theta = 0$, $\cos 0 = 1$ and $P_\ell(1) = 1$, so the strict positivity
$0 < 1 - P_\ell(\cos 0)$ fails for every degree $\ell \in \mathbb{N}$. -/
theorem counterexample_lemma_taylor_expansion_Pl_at_zero :
    ∀ ℓ : ℕ, ¬ (0 < 1 - (Polynomial.legendre ℓ).eval (Real.cos 0)) := by
  intro ℓ
  rw [Real.cos_zero, Polynomial.legendre_eval_one, sub_self]
  exact lt_irrefl 0

/-- Consequently, strict positivity $0 < 1 - P_\ell(\cos \theta)$ cannot hold for all degrees
$\ell \in \mathbb{N}$ and all $\theta$ in a neighborhood $(-\delta, \delta)$ of $0$. -/
theorem not_exists_delta_lemma_taylor_expansion_Pl :
    ¬ ∃ δ : ℝ, 0 < δ ∧ ∀ ℓ : ℕ, ∀ θ : ℝ, |θ| < δ →
      0 < 1 - (Polynomial.legendre ℓ).eval (Real.cos θ) := by
  rintro ⟨δ, hδ, hall⟩
  exact counterexample_lemma_taylor_expansion_Pl_at_zero 1 (hall 1 0 (by simpa using hδ))

/-! ### 3. Weighted Logarithmic Integral Estimate -/

/-- Repaired weighted logarithmic integral bound on any compact subinterval $(0, a_0]$ with
$a_0 \in (0, 1)$: for every $p < 1$, there exists $c > 0$ such that
$\int_0^a u^{-p} \sqrt{-\ln u}\,du \le c \, a^{1-p} \sqrt{-\ln a}$ for all $a \in (0, a_0]$. -/
theorem lemma_integral_bound_repaired {p : ℝ} (hp : p < 1) {a₀ : ℝ}
    (ha₀ : a₀ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ c > 0, ∀ a ∈ Set.Ioc 0 a₀,
      (∫ u in (0 : ℝ)..a, u ^ (-p) * Real.sqrt (-Real.log u)) ≤
        c * a ^ (1 - p) * Real.sqrt (-Real.log a) := by
  refine ⟨1 / (1 - p) + 1 / (2 * (1 - p) ^ 2 * |Real.log a₀|), ?_, fun a ha ↦ ?_⟩
  · have h1mp : 0 < 1 - p := sub_pos.mpr hp
    have hlog_neg : Real.log a₀ < 0 := Real.log_neg ha₀.1 ha₀.2
    have habs_pos : 0 < |Real.log a₀| := abs_pos.mpr hlog_neg.ne
    positivity
  · exact Real.integral_rpow_mul_sqrt_neg_log_le hp ha.1 ha.2 ha₀.2

private lemma integral_rpow_mul_sqrt_neg_log_pos {p a : ℝ} (hp : p < 1)
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    0 < ∫ u in (0 : ℝ)..a, u ^ (-p) * Real.sqrt (-Real.log u) := by
  have hint : IntervalIntegrable (fun u : ℝ ↦ u ^ (-p) * Real.sqrt (-Real.log u)) volume 0 a :=
    Real.intervalIntegrable_rpow_mul_sqrt_neg_log hp ha.1
  have hhalf_lt : a / 2 < a := half_lt_self ha.1
  have hhalf_pos : 0 < a / 2 := half_pos ha.1
  have hcont :
      ContinuousOn (fun u : ℝ ↦ u ^ (-p) * Real.sqrt (-Real.log u)) (Icc (a / 2) a) := by
    intro u hu
    have hu0 : 0 < u := hhalf_pos.trans_le hu.1
    exact ((Real.continuousAt_rpow_const _ _ (Or.inl hu0.ne')).mul
      ((Real.continuousAt_log hu0.ne').neg.sqrt)).continuousWithinAt
  have hpos_on : ∀ u ∈ Icc (a / 2) a, 0 < u ^ (-p) * Real.sqrt (-Real.log u) := fun u hu ↦ by
    have hu0 : 0 < u := hhalf_pos.trans_le hu.1
    have hu1 : u < 1 := hu.2.trans_lt ha.2
    exact mul_pos (Real.rpow_pos_of_pos hu0 _)
      (Real.sqrt_pos.mpr (neg_pos.mpr (Real.log_neg hu0 hu1)))
  have hpos_sub : 0 < ∫ u in (a / 2)..a, u ^ (-p) * Real.sqrt (-Real.log u) :=
    intervalIntegral.integral_pos hhalf_lt hcont (fun u hu ↦ (hpos_on u ⟨hu.1.le, hu.2⟩).le)
      ⟨a / 2, ⟨le_rfl, hhalf_lt.le⟩, hpos_on _ ⟨le_rfl, hhalf_lt.le⟩⟩
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hint.mono_set (by
      rw [uIcc_of_le hhalf_pos.le, uIcc_of_le ha.1.le]
      exact Icc_subset_Icc le_rfl hhalf_lt.le))
    (hint.mono_set (by
      rw [uIcc_of_le hhalf_lt.le, uIcc_of_le ha.1.le]
      exact Icc_subset_Icc hhalf_pos.le le_rfl))
  have hnn : 0 ≤ ∫ u in (0 : ℝ)..(a / 2), u ^ (-p) * Real.sqrt (-Real.log u) :=
    intervalIntegral.integral_nonneg hhalf_pos.le fun u hu ↦
      mul_nonneg (Real.rpow_nonneg hu.1 _) (Real.sqrt_nonneg _)
  linarith

/-- For every fixed $p < 1$, no single constant $c$ satisfies
$\int_0^a u^{-p} \sqrt{-\ln u}\,du \le c \, a^{1-p} \sqrt{-\ln a}$ uniformly over all
$a \in (0, 1)$, because the right-hand side vanishes as $a \to 1^-$ whereas the integral stays
bounded below by $\int_0^{1/2} u^{-p} \sqrt{-\ln u}\,du > 0$. -/
theorem not_exists_uniform_integral_bound_at {p : ℝ} (hp : p < 1) :
    ¬ ∃ c : ℝ, ∀ a ∈ Set.Ioo (0 : ℝ) 1,
      (∫ u in (0 : ℝ)..a, u ^ (-p) * Real.sqrt (-Real.log u)) ≤
        c * a ^ (1 - p) * Real.sqrt (-Real.log a) := by
  rintro ⟨c, hc⟩
  set I₀ : ℝ := ∫ u in (0 : ℝ)..(1 / 2 : ℝ), u ^ (-p) * Real.sqrt (-Real.log u)
  have hI₀_pos : 0 < I₀ :=
    integral_rpow_mul_sqrt_neg_log_pos hp ⟨by norm_num, by norm_num⟩
  have hmono : ∀ a ∈ Ioo (1 / 2 : ℝ) 1,
      I₀ ≤ c * a ^ (1 - p) * Real.sqrt (-Real.log a) := fun a ha ↦ by
    have ha01 : a ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ha.1], ha.2⟩
    have hint_a :
        IntervalIntegrable (fun u : ℝ ↦ u ^ (-p) * Real.sqrt (-Real.log u)) volume 0 a :=
      Real.intervalIntegrable_rpow_mul_sqrt_neg_log hp ha01.1
    have hsp := intervalIntegral.integral_add_adjacent_intervals
      (hint_a.mono_set (by
        rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2), uIcc_of_le ha01.1.le]
        exact Icc_subset_Icc le_rfl ha.1.le))
      (hint_a.mono_set (by
        rw [uIcc_of_le ha.1.le, uIcc_of_le ha01.1.le]
        exact Icc_subset_Icc (by norm_num) le_rfl))
    have hnn2 : 0 ≤ ∫ u in (1 / 2 : ℝ)..a, u ^ (-p) * Real.sqrt (-Real.log u) :=
      intervalIntegral.integral_nonneg ha.1.le fun u hu ↦
        mul_nonneg (Real.rpow_nonneg (by linarith [hu.1]) _) (Real.sqrt_nonneg _)
    have hca := hc a ha01
    dsimp [I₀]
    linarith
  have htend :
      Tendsto (fun a : ℝ ↦ c * a ^ (1 - p) * Real.sqrt (-Real.log a)) (𝓝[<] 1) (𝓝 0) := by
    have h1 : Tendsto (fun a : ℝ ↦ c * a ^ (1 - p)) (𝓝[<] 1) (𝓝 c) := by
      have hc1 : ContinuousAt (fun a : ℝ ↦ c * a ^ (1 - p)) 1 :=
        continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inl one_ne_zero))
      simpa using hc1.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 1))
    have h2 : Tendsto (fun a : ℝ ↦ Real.sqrt (-Real.log a)) (𝓝[<] 1) (𝓝 0) := by
      simpa [Real.log_one] using
        (((Real.continuousAt_log one_ne_zero).neg.sqrt).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Iio 1)))
    simpa using h1.mul h2
  have hge : I₀ ≤ 0 := ge_of_tendsto htend <| by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with a ha
    exact hmono a ha
  linarith

/-- Disproof of the unrestricted $a \in (0, 1)$ formulation of the weighted logarithmic
integral bound for $p < 1$. -/
theorem counterexample_lemma_integral_bound_unbounded_near_one :
    ¬ (∀ p < (1 : ℝ), ∃ c : ℝ, ∀ a ∈ Set.Ioo (0 : ℝ) 1,
      (∫ u in (0 : ℝ)..a, u ^ (-p) * Real.sqrt (-Real.log u)) ≤
        c * a ^ (1 - p) * Real.sqrt (-Real.log a)) := by
  intro h
  exact Real.not_exists_uniform_integral_rpow_mul_sqrt_neg_log (h 0 zero_lt_one)

end Papers.arxiv_2508_08562
