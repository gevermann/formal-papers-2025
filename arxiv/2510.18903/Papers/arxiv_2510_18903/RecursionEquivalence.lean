module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harrison Katz, "Centered-Innovation MA for
   Bayesian Dirichlet ARMA: Theoretical Equivalence and an Application to Bank-Asset Shares",
   arXiv:2510.18903 (v1), https://arxiv.org/abs/2510.18903, DOI:
   https://doi.org/10.1002/for.70205. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.GelfandRadius
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Papers.arxiv_2510_18903.ForecastRecursion
public import TauCeti.Analysis.SpecialFunctions.Gamma.SectorialDigamma
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Recursion-Level First-Order Equivalence and H.8 Intended-Domain Verification

This module formalizes Section 2.4, including Lemma 2, the centered-innovation ALR recursion
`\eqref{eq:centered-recursion}`,
the digamma-link DARMA recursion `\eqref{eq:digamma-recursion}`, the discrepancy recursion
`\eqref{eq:delta-recursion}`, Assumptions 1--4 (`\label{ass:interior}`--`\label{ass:init}`), and
Theorem 1, together with a concrete 4-part ($J = 4, K = 3$, loans reference)
H.8 bank-asset domain verification of joint hypothesis satisfiability, from Harrison Katz,
*"Centered-Innovation MA for Bayesian Dirichlet ARMA: Theoretical Equivalence and an Application to
Bank-Asset Shares"* (`arXiv:2510.18903v1`).

## Main declarations

* `Papers.arxiv_2510_18903.abs_digamma_sub_log_add_inv_two_mul_le`: the real second-order digamma
  expansion bound $|\psi(x) - \log x + \frac{1}{2x}| \le \frac{2}{x^2}$ for $x > 0$.
* `Papers.arxiv_2510_18903.digamma_alr_expansion_second_order`,
  `Papers.arxiv_2510_18903.condALRMean_sub_alr_abs_le`,
  `Papers.arxiv_2510_18903.norm_condALRMean_sub_alr_le`,
  `Papers.arxiv_2510_18903.norm_digammaLink_sub_self_le`, and
  `Papers.arxiv_2510_18903.isBigO_condALRMean_sub_alr`: **Lemma 2 (Digamma-ALR expansion)**.
* `Papers.arxiv_2510_18903.IsCenteredALRRecursion` and
  `Papers.arxiv_2510_18903.IsDigammaLinkRecursion`: recursions (C) and (D).
* `innovationDiscrepancy_recursion`: the discrepancy recursion (4), $\delta_t = d_t -
  \sum_{q=1}^Q \mathbf{B}_q \delta_{t-q}$.
* `Papers.arxiv_2510_18903.discrepancyCompanionMatrix` and
  `Papers.arxiv_2510_18903.discrepancyCompanionCLM`: the $KQ \times KQ$ block companion matrix
  $\mathcal{B}$ and its continuous linear operator.
* `Papers.arxiv_2510_18903.stackedDiscrepancy_step` and
  `Papers.arxiv_2510_18903.stackedDiscrepancy_iter`: the stacked discrepancy state equation
  $\boldsymbol{\delta}_t = \mathcal{B}\boldsymbol{\delta}_{t-1} + v_t$ and its iterated formula
  $\boldsymbol{\delta}_t = \mathcal{B}^t \boldsymbol{\delta}_0 +
  \sum_{s=1}^t \mathcal{B}^{t-s} v_s$.
* `Papers.arxiv_2510_18903.exists_pow_norm_bound_of_gelfandRadius_lt_one`: deducing the
  exponential power bound $\|\mathcal{B}^\ell\| \le C_B \varrho_B^\ell$ with $\varrho_B \in (0, 1)$
  from $\rho(\mathcal{B}) < 1$.
* `Papers.arxiv_2510_18903.norm_stackedDiscrepancy_le`,
  `Papers.arxiv_2510_18903.recursion_first_order_equivalence`,
  `Papers.arxiv_2510_18903.max_recursion_first_order_equivalence`, and
  `Papers.arxiv_2510_18903.recursion_first_order_equivalence_isBigO`: **Theorem 1
  (Recursion-level first-order equivalence)**.
* `Papers.arxiv_2510_18903.h8_intended_domain_nonvacuity`: concrete 4-part ($J = 4, K = 3$)
  intended-domain verification that all assumptions of Theorem 1 hold simultaneously on a
  non-degenerate H.8 composition model.

## Source correspondence

* Section 2.4, Lemma 2
* Section 2.4, equations (C), (D), and (4)
* Section 2.4, Assumptions 1--4
* Section 2.4, Theorem 1

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_18903

open Asymptotics Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### Section 2.4 Lemma 2: Digamma-ALR expansion -/

section DigammaExpansion

variable {ι : Type*}

/-- Second-order asymptotic expansion bound for the real digamma function on $(0, \infty)$:
$|\psi(x) - \log x + \frac{1}{2x}| \le \frac{2}{x^2}$ for all $x > 0$
(`main.tex`, proof of Lemma 2). -/
theorem abs_digamma_sub_log_add_inv_two_mul_le {x : ℝ} (hx : 0 < x) :
    |Real.digamma x - Real.log x + 1 / (2 * x)| ≤ 2 / x ^ 2 := by
  have hpi2_pos : 0 < Real.pi / 2 := half_pos Real.pi_pos
  have hpi2_lt : Real.pi / 2 < Real.pi := half_lt_self Real.pi_pos
  have harg : |(x : ℂ).arg| ≤ Real.pi - Real.pi / 2 := by
    rw [Complex.arg_ofReal_of_nonneg hx.le, abs_zero]
    linarith [Real.pi_pos]
  have hsec :=
    Complex.norm_digamma_sub_log_add_inv_two_mul_le_of_abs_arg_le hpi2_pos hpi2_lt harg
  have hcast :
      Complex.digamma (x : ℂ) - Complex.log (x : ℂ) + (2 * (x : ℂ))⁻¹ =
        ((Real.digamma x - Real.log x + 1 / (2 * x) : ℝ) : ℂ) := by
    rw [Complex.digamma_ofReal, ← Complex.ofReal_log hx.le, one_div, mul_inv_rev]
    push_cast
    ring
  rw [hcast, Complex.norm_real, Real.norm_eq_abs] at hsec
  have hnorm : ‖(x : ℂ)‖ = x := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]
  rw [Real.cos_pi_div_two, hnorm] at hsec
  ring_nf at hsec ⊢
  exact hsec

/-- **Lemma 2: Digamma-ALR second-order uniform expansion**
(`main.tex`).
Fix $\epsilon > 0$. Uniformly over $\{\mu \in \Delta^{J-1} : \min_{1 \le k \le J} \mu_k \ge
\epsilon\}$, for each $j \neq j^\star$ and $\phi > 0$,
$\left|\psi(\phi \mu_j) - \psi(\phi \mu_{j^\star}) - \left(\log(\mu_j / \mu_{j^\star}) -
\frac{1}{2\phi}(1 / \mu_j - 1 / \mu_{j^\star})\right)\right| \le \frac{4}{\epsilon^2} \phi^{-2}$. -/
theorem digamma_alr_expansion_second_order (jStar : ι) {ε ϕ : ℝ} (hε : 0 < ε) (hϕ : 0 < ϕ)
    {μ : EuclideanSpace ℝ ι} (hμ : ∀ k, ε ≤ μ k) (j : NonRefIdx jStar) :
    |(Real.digamma (ϕ * μ j.1) - Real.digamma (ϕ * μ jStar)) -
        (Real.log (μ j.1 / μ jStar) - (1 / (2 * ϕ)) * (1 / μ j.1 - 1 / μ jStar))| ≤
      (4 / ε ^ 2) * (ϕ⁻¹) ^ 2 := by
  have hμj : 0 < μ j.1 := hε.trans_le (hμ j.1)
  have hμs : 0 < μ jStar := hε.trans_le (hμ jStar)
  have hxj : 0 < ϕ * μ j.1 := mul_pos hϕ hμj
  have hxs : 0 < ϕ * μ jStar := mul_pos hϕ hμs
  have hlog :
      Real.log (μ j.1 / μ jStar) = Real.log (ϕ * μ j.1) - Real.log (ϕ * μ jStar) := by
    rw [Real.log_div hμj.ne' hμs.ne', Real.log_mul hϕ.ne' hμj.ne',
      Real.log_mul hϕ.ne' hμs.ne']
    ring
  have hinv :
      (1 / (2 * ϕ)) * (1 / μ j.1 - 1 / μ jStar) =
        1 / (2 * (ϕ * μ j.1)) - 1 / (2 * (ϕ * μ jStar)) := by
    field_simp
  have hsplit :
      (Real.digamma (ϕ * μ j.1) - Real.digamma (ϕ * μ jStar)) -
          (Real.log (μ j.1 / μ jStar) - (1 / (2 * ϕ)) * (1 / μ j.1 - 1 / μ jStar)) =
        (Real.digamma (ϕ * μ j.1) - Real.log (ϕ * μ j.1) + 1 / (2 * (ϕ * μ j.1))) -
          (Real.digamma (ϕ * μ jStar) - Real.log (ϕ * μ jStar) + 1 / (2 * (ϕ * μ jStar))) := by
    rw [hlog, hinv]
    ring
  rw [hsplit]
  have hb1 := abs_digamma_sub_log_add_inv_two_mul_le hxj
  have hb2 := abs_digamma_sub_log_add_inv_two_mul_le hxs
  have hεϕ : 0 < ϕ * ε := mul_pos hϕ hε
  have hsq1 : (ϕ * ε) ^ 2 ≤ (ϕ * μ j.1) ^ 2 :=
    pow_le_pow_left₀ hεϕ.le (mul_le_mul_of_nonneg_left (hμ j.1) hϕ.le) 2
  have hsq2 : (ϕ * ε) ^ 2 ≤ (ϕ * μ jStar) ^ 2 :=
    pow_le_pow_left₀ hεϕ.le (mul_le_mul_of_nonneg_left (hμ jStar) hϕ.le) 2
  have hdiv1 : 2 / (ϕ * μ j.1) ^ 2 ≤ 2 / (ϕ * ε) ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hεϕ) hsq1
  have hdiv2 : 2 / (ϕ * μ jStar) ^ 2 ≤ 2 / (ϕ * ε) ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hεϕ) hsq2
  calc
    |(Real.digamma (ϕ * μ j.1) - Real.log (ϕ * μ j.1) + 1 / (2 * (ϕ * μ j.1))) -
        (Real.digamma (ϕ * μ jStar) - Real.log (ϕ * μ jStar) + 1 / (2 * (ϕ * μ jStar)))| ≤
        |Real.digamma (ϕ * μ j.1) - Real.log (ϕ * μ j.1) + 1 / (2 * (ϕ * μ j.1))| +
          |Real.digamma (ϕ * μ jStar) - Real.log (ϕ * μ jStar) + 1 / (2 * (ϕ * μ jStar))| :=
      abs_sub _ _
    _ ≤ 2 / (ϕ * μ j.1) ^ 2 + 2 / (ϕ * μ jStar) ^ 2 := add_le_add hb1 hb2
    _ ≤ 2 / (ϕ * ε) ^ 2 + 2 / (ϕ * ε) ^ 2 := add_le_add hdiv1 hdiv2
    _ = (4 / ε ^ 2) * (ϕ⁻¹) ^ 2 := by
      field_simp
      ring

/-- Asymptotic `=O[atTop]` form of **Lemma 2**:
$\psi(\phi \mu_j) - \psi(\phi \mu_{j^\star}) - (\log(\mu_j / \mu_{j^\star}) -
\frac{1}{2\phi}(1/\mu_j - 1/\mu_{j^\star})) = O(\phi^{-2})$ as $\phi \to \infty$. -/
theorem isBigO_digamma_alr_expansion (jStar : ι) {ε : ℝ} (hε : 0 < ε)
    {μ : EuclideanSpace ℝ ι} (hμ : ∀ k, ε ≤ μ k) (j : NonRefIdx jStar) :
    (fun ϕ : ℝ ↦
      (Real.digamma (ϕ * μ j.1) - Real.digamma (ϕ * μ jStar)) -
        (Real.log (μ j.1 / μ jStar) - (1 / (2 * ϕ)) * (1 / μ j.1 - 1 / μ jStar)))
      =O[atTop] fun ϕ : ℝ ↦ (ϕ⁻¹) ^ 2 := by
  refine IsBigO.of_bound (4 / ε ^ 2) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ϕ hϕ
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ϕ⁻¹)]
  exact digamma_alr_expansion_second_order jStar hε hϕ hμ j

/-- **Lemma 2 (first-order componentwise bound)**:
Uniformly over $\{\mu \in \Delta^{J-1} : \min_k \mu_k \ge \epsilon\}$,
$|\mathbf{g}(\mu, \phi)_j - \mathrm{alr}_j(\mu)| \le \frac{2}{\epsilon} \phi^{-1}$ for every
$j \neq j^\star$ and $\phi > 0$. -/
theorem condALRMean_sub_alr_abs_le (jStar : ι) {ε ϕ : ℝ} (hε : 0 < ε) (hϕ : 0 < ϕ)
    {μ : EuclideanSpace ℝ ι} (hμ : ∀ k, ε ≤ μ k) (j : NonRefIdx jStar) :
    |condALRMean jStar μ ϕ j - alr jStar μ j| ≤ (2 / ε) * ϕ⁻¹ := by
  have hμj : 0 < μ j.1 := hε.trans_le (hμ j.1)
  have hμs : 0 < μ jStar := hε.trans_le (hμ jStar)
  have hxj : 0 < ϕ * μ j.1 := mul_pos hϕ hμj
  have hxs : 0 < ϕ * μ jStar := mul_pos hϕ hμs
  have hlog :
      alr jStar μ j = Real.log (ϕ * μ j.1) - Real.log (ϕ * μ jStar) := by
    rw [alr_apply, Real.log_div hμj.ne' hμs.ne', Real.log_mul hϕ.ne' hμj.ne',
      Real.log_mul hϕ.ne' hμs.ne']
    ring
  have hsplit :
      condALRMean jStar μ ϕ j - alr jStar μ j =
        (Real.digamma (ϕ * μ j.1) - Real.log (ϕ * μ j.1)) -
          (Real.digamma (ϕ * μ jStar) - Real.log (ϕ * μ jStar)) := by
    rw [condALRMean_apply, hlog]
    ring
  rw [hsplit]
  have hb1 := Real.abs_digamma_sub_log_le hxj
  have hb2 := Real.abs_digamma_sub_log_le hxs
  have hεϕ : 0 < ϕ * ε := mul_pos hϕ hε
  have hdiv1 : 1 / (ϕ * μ j.1) ≤ 1 / (ϕ * ε) :=
    div_le_div_of_nonneg_left zero_le_one hεϕ (mul_le_mul_of_nonneg_left (hμ j.1) hϕ.le)
  have hdiv2 : 1 / (ϕ * μ jStar) ≤ 1 / (ϕ * ε) :=
    div_le_div_of_nonneg_left zero_le_one hεϕ (mul_le_mul_of_nonneg_left (hμ jStar) hϕ.le)
  calc
    |(Real.digamma (ϕ * μ j.1) - Real.log (ϕ * μ j.1)) -
        (Real.digamma (ϕ * μ jStar) - Real.log (ϕ * μ jStar))| ≤
        |Real.digamma (ϕ * μ j.1) - Real.log (ϕ * μ j.1)| +
          |Real.digamma (ϕ * μ jStar) - Real.log (ϕ * μ jStar)| :=
      abs_sub _ _
    _ ≤ 1 / (ϕ * μ j.1) + 1 / (ϕ * μ jStar) := add_le_add hb1 hb2
    _ ≤ 1 / (ϕ * ε) + 1 / (ϕ * ε) := add_le_add hdiv1 hdiv2
    _ = (2 / ε) * ϕ⁻¹ := by
      field_simp
      ring

variable [Fintype ι] [DecidableEq ι]

/-- The uniform first-order discrepancy constant
$M(\epsilon, K) = \frac{2\sqrt{K}}{\epsilon}$ bounding $\|H_s(\eta_s^C) - \eta_s^C\| \le M
\phi_s^{-1}$ in the proof of Theorem 1. -/
def digammaDiscrepancyConst (jStar : ι) (ε : ℝ) : ℝ :=
  Real.sqrt (Fintype.card (NonRefIdx jStar) : ℝ) * (2 / ε)

/-- For $\epsilon > 0$, the discrepancy constant $M(\epsilon, K)$ is nonnegative. -/
theorem digammaDiscrepancyConst_nonneg (jStar : ι) {ε : ℝ} (hε : 0 < ε) :
    0 ≤ digammaDiscrepancyConst jStar ε := by
  unfold digammaDiscrepancyConst
  positivity

/-- **Lemma 2 (Euclidean norm bound)**:
Uniformly over $\{\mu \in \Delta^{J-1} : \min_k \mu_k \ge \epsilon\}$,
$\|\mathbf{g}(\mu, \phi) - \mathrm{alr}(\mu)\| \le M(\epsilon, K) \phi^{-1}$. -/
theorem norm_condALRMean_sub_alr_le (jStar : ι) {ε ϕ : ℝ} (hε : 0 < ε) (hϕ : 0 < ϕ)
    {μ : EuclideanSpace ℝ ι} (hμ : ∀ k, ε ≤ μ k) :
    ‖condALRMean jStar μ ϕ - alr jStar μ‖ ≤ digammaDiscrepancyConst jStar ε * ϕ⁻¹ := by
  have hpos : 0 ≤ (2 / ε) * ϕ⁻¹ := by positivity
  have hsq :
      ∑ j : NonRefIdx jStar, ‖(condALRMean jStar μ ϕ - alr jStar μ) j‖ ^ 2 ≤
        (Fintype.card (NonRefIdx jStar) : ℝ) * ((2 / ε) * ϕ⁻¹) ^ 2 := by
    calc
      ∑ j : NonRefIdx jStar, ‖(condALRMean jStar μ ϕ - alr jStar μ) j‖ ^ 2 ≤
          ∑ _j : NonRefIdx jStar, ((2 / ε) * ϕ⁻¹) ^ 2 := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [PiLp.sub_apply, Real.norm_eq_abs, sq_le_sq, abs_abs, abs_of_nonneg hpos]
        exact condALRMean_sub_alr_abs_le jStar hε hϕ hμ j
      _ = (Fintype.card (NonRefIdx jStar) : ℝ) * ((2 / ε) * ϕ⁻¹) ^ 2 := by
        simp
  rw [EuclideanSpace.norm_eq]
  calc
    Real.sqrt (∑ j : NonRefIdx jStar, ‖(condALRMean jStar μ ϕ - alr jStar μ) j‖ ^ 2) ≤
        Real.sqrt ((Fintype.card (NonRefIdx jStar) : ℝ) * ((2 / ε) * ϕ⁻¹) ^ 2) :=
      Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (Fintype.card (NonRefIdx jStar) : ℝ) *
          Real.sqrt (((2 / ε) * ϕ⁻¹) ^ 2) :=
      Real.sqrt_mul (Nat.cast_nonneg _) _
    _ = digammaDiscrepancyConst jStar ε * ϕ⁻¹ := by
      rw [Real.sqrt_sq hpos, digammaDiscrepancyConst, mul_assoc]

/-- **Lemma 2 (digamma-link discrepancy bound)** (`\label{lem:expansion}` and proof of Theorem 1
`\label{thm:equiv}`):
If $\mu = \mathrm{alr}^{-1}(\eta)$ satisfies $\min_k \mu_k \ge \epsilon > 0$ and $\phi > 0$, then
$H(\eta, \phi) - \eta = \mathbf{g}(\mathrm{alr}^{-1}(\eta), \phi) - \eta$ satisfies
$\|H(\eta, \phi) - \eta\| \le M(\epsilon, K) \phi^{-1}$. -/
theorem norm_digammaLink_sub_self_le (jStar : ι) {ε ϕ : ℝ} (hε : 0 < ε) (hϕ : 0 < ϕ)
    {η : EuclideanSpace ℝ (NonRefIdx jStar)} (hμ : ∀ k, ε ≤ alrInv jStar η k) :
    ‖digammaLink jStar ϕ η - η‖ ≤ digammaDiscrepancyConst jStar ε * ϕ⁻¹ := by
  have heq :
      digammaLink jStar ϕ η - η =
        condALRMean jStar (alrInv jStar η) ϕ - alr jStar (alrInv jStar η) := by
    rw [digammaLink_def, alr_alrInv]
  rw [heq]
  exact norm_condALRMean_sub_alr_le jStar hε hϕ hμ

/-- Asymptotic `=O[atTop]` form of **Lemma 2**:
$\mathbf{g}(\mu, \phi) - \mathrm{alr}(\mu) = O(\phi^{-1})$ as $\phi \to \infty$
(`main.tex`). -/
theorem isBigO_condALRMean_sub_alr (jStar : ι) {ε : ℝ} (hε : 0 < ε)
    {μ : EuclideanSpace ℝ ι} (hμ : ∀ k, ε ≤ μ k) :
    (fun ϕ : ℝ ↦ condALRMean jStar μ ϕ - alr jStar μ) =O[atTop] fun ϕ : ℝ ↦ ϕ⁻¹ := by
  refine IsBigO.of_bound (digammaDiscrepancyConst jStar ε) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ϕ hϕ
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hϕ)]
  exact norm_condALRMean_sub_alr_le jStar hε hϕ hμ

end DigammaExpansion

/-! ### Section 2.4 Recursions (C) and (D), Discrepancy Recursion (4), and Theorem 1 -/

section DiscrepancyRecursion

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Centered-innovation ALR recursion (C)
(`main.tex`):
$\eta_t^C = \mathbf{C}_t + \sum_{q=1}^Q \mathbf{B}_q \{\mathbf{w}_{t-q} -
H_{t-q}(\eta_{t-q}^C)\}$ for $1 \le t \le T$. -/
def IsCenteredALRRecursion (jStar : ι) (Q T : ℕ)
    (B : ℕ → Matrix (NonRefIdx jStar) (NonRefIdx jStar) ℝ)
    (C w : ℤ → EuclideanSpace ℝ (NonRefIdx jStar))
    (ϕ : ℤ → ℝ)
    (ηC : ℤ → EuclideanSpace ℝ (NonRefIdx jStar)) : Prop :=
  ∀ t ∈ Finset.Icc (1 : ℤ) (T : ℤ),
    ηC t =
      C t +
        ∑ q ∈ Finset.Icc 1 Q,
          (B q).toEuclideanLin
            (w (t - (q : ℤ)) - digammaLink jStar (ϕ (t - (q : ℤ))) (ηC (t - (q : ℤ))))

/-- Digamma-link DARMA recursion (D)
(`main.tex`):
$\zeta_t = \mathbf{C}_t + \sum_{q=1}^Q \mathbf{B}_q (\mathbf{w}_{t-q} - \zeta_{t-q})$ for
$1 \le t \le T$. -/
def IsDigammaLinkRecursion (jStar : ι) (Q T : ℕ)
    (B : ℕ → Matrix (NonRefIdx jStar) (NonRefIdx jStar) ℝ)
    (C w : ℤ → EuclideanSpace ℝ (NonRefIdx jStar))
    (ζ : ℤ → EuclideanSpace ℝ (NonRefIdx jStar)) : Prop :=
  ∀ t ∈ Finset.Icc (1 : ℤ) (T : ℤ),
    ζ t =
      C t +
        ∑ q ∈ Finset.Icc 1 Q,
          (B q).toEuclideanLin (w (t - (q : ℤ)) - ζ (t - (q : ℤ)))

/-- Local digamma-link discrepancy $d_s \equiv H_s(\eta_s^C) - \eta_s^C$
(`main.tex`, proof of Theorem 1). -/
def linkDiscrepancy (jStar : ι) (ϕ : ℤ → ℝ)
    (ηC : ℤ → EuclideanSpace ℝ (NonRefIdx jStar)) (s : ℤ) :
    EuclideanSpace ℝ (NonRefIdx jStar) :=
  digammaLink jStar (ϕ s) (ηC s) - ηC s

/-- Innovation discrepancy $\delta_s \equiv H_s(\eta_s^C) - \zeta_s$
(`main.tex`, proof of Theorem 1). -/
def innovationDiscrepancy (jStar : ι) (ϕ : ℤ → ℝ)
    (ηC ζ : ℤ → EuclideanSpace ℝ (NonRefIdx jStar)) (s : ℤ) :
    EuclideanSpace ℝ (NonRefIdx jStar) :=
  digammaLink jStar (ϕ s) (ηC s) - ζ s

/-- State difference identity $\zeta_t - \eta_t^C = -\delta_t + d_t$
(`main.tex`, proof of Theorem 1). -/
theorem stateDiff_eq_neg_innovationDiscrepancy_add_linkDiscrepancy (jStar : ι)
    (ϕ : ℤ → ℝ) (ηC ζ : ℤ → EuclideanSpace ℝ (NonRefIdx jStar)) (t : ℤ) :
    ζ t - ηC t =
      -innovationDiscrepancy jStar ϕ ηC ζ t + linkDiscrepancy jStar ϕ ηC t := by
  simp only [innovationDiscrepancy, linkDiscrepancy]
  abel

/-- Innovation difference identity $(\mathbf{w}_t - \zeta_t) - (\mathbf{w}_t - H_t(\eta_t^C)) =
\delta_t$ (`main.tex`, proof of Theorem 1). -/
theorem innovationDiff_eq_innovationDiscrepancy (jStar : ι)
    (w : ℤ → EuclideanSpace ℝ (NonRefIdx jStar))
    (ϕ : ℤ → ℝ) (ηC ζ : ℤ → EuclideanSpace ℝ (NonRefIdx jStar)) (t : ℤ) :
    (w t - ζ t) - (w t - digammaLink jStar (ϕ t) (ηC t)) =
      innovationDiscrepancy jStar ϕ ηC ζ t := by
  simp only [innovationDiscrepancy]
  abel

/-- Under common initialization (Assumption 4), $\zeta_s = \eta_s^C$ implies
$\delta_s = d_s$ on the initialization lags $s \in \{1 - Q, \dots, 0\}$. -/
theorem innovationDiscrepancy_eq_linkDiscrepancy_of_eq (jStar : ι)
    (ϕ : ℤ → ℝ) (ηC ζ : ℤ → EuclideanSpace ℝ (NonRefIdx jStar)) {s : ℤ}
    (hs : ζ s = ηC s) :
    innovationDiscrepancy jStar ϕ ηC ζ s = linkDiscrepancy jStar ϕ ηC s := by
  simp only [innovationDiscrepancy, linkDiscrepancy, hs]

/-- **Discrepancy recursion (Equation (4))**
(`main.tex`):
If $\eta_t^C$ satisfies the centered-innovation ALR recursion (C) and $\zeta_t$ satisfies the
digamma-link DARMA recursion (D), then $\delta_t = H_t(\eta_t^C) - \zeta_t$ and
$d_t = H_t(\eta_t^C) - \eta_t^C$ satisfy
$\delta_t = d_t - \sum_{q=1}^Q \mathbf{B}_q \delta_{t-q}$ for all $1 \le t \le T$. -/
theorem innovationDiscrepancy_recursion (jStar : ι) (Q T : ℕ)
    (B : ℕ → Matrix (NonRefIdx jStar) (NonRefIdx jStar) ℝ)
    (C w : ℤ → EuclideanSpace ℝ (NonRefIdx jStar))
    (ϕ : ℤ → ℝ)
    (ηC ζ : ℤ → EuclideanSpace ℝ (NonRefIdx jStar))
    (hC : IsCenteredALRRecursion jStar Q T B C w ϕ ηC)
    (hD : IsDigammaLinkRecursion jStar Q T B C w ζ)
    {t : ℤ} (ht : t ∈ Finset.Icc (1 : ℤ) (T : ℤ)) :
    innovationDiscrepancy jStar ϕ ηC ζ t =
      linkDiscrepancy jStar ϕ ηC t -
        ∑ q ∈ Finset.Icc 1 Q,
          (B q).toEuclideanLin (innovationDiscrepancy jStar ϕ ηC ζ (t - (q : ℤ))) := by
  have h1 := hC t ht
  have h2 := hD t ht
  have hsum :
      (∑ q ∈ Finset.Icc 1 Q,
        (B q).toEuclideanLin
          (w (t - (q : ℤ)) - digammaLink jStar (ϕ (t - (q : ℤ))) (ηC (t - (q : ℤ))))) -
      (∑ q ∈ Finset.Icc 1 Q,
        (B q).toEuclideanLin (w (t - (q : ℤ)) - ζ (t - (q : ℤ)))) =
      -(∑ q ∈ Finset.Icc 1 Q,
        (B q).toEuclideanLin (innovationDiscrepancy jStar ϕ ηC ζ (t - (q : ℤ)))) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← map_sub, ← map_neg]
    congr 1
    simp only [innovationDiscrepancy]
    abel
  calc
    innovationDiscrepancy jStar ϕ ηC ζ t =
        (ηC t - ζ t) + linkDiscrepancy jStar ϕ ηC t := by
      simp only [innovationDiscrepancy, linkDiscrepancy]
      abel
    _ = ((∑ q ∈ Finset.Icc 1 Q,
            (B q).toEuclideanLin
              (w (t - (q : ℤ)) - digammaLink jStar (ϕ (t - (q : ℤ))) (ηC (t - (q : ℤ))))) -
          (∑ q ∈ Finset.Icc 1 Q,
            (B q).toEuclideanLin (w (t - (q : ℤ)) - ζ (t - (q : ℤ))))) +
          linkDiscrepancy jStar ϕ ηC t := by
      rw [h1, h2]
      abel
    _ = linkDiscrepancy jStar ϕ ηC t -
          ∑ q ∈ Finset.Icc 1 Q,
            (B q).toEuclideanLin (innovationDiscrepancy jStar ϕ ηC ζ (t - (q : ℤ))) := by
      rw [hsum]
      abel

/-! ### Companion matrix $\mathcal{B}$, stacked state space, and Assumption 3 -/

/-- The $KQ \times KQ$ block companion matrix $\mathcal{B}$ for the discrepancy recursion
`\eqref{eq:delta-recursion}` (`main.tex`, Assumption 3), with top block row $(-\mathbf{B}_1,
\dots, -\mathbf{B}_Q)$ and subdiagonal
identity blocks $\mathbf{I}_K$. -/
def discrepancyCompanionMatrix (jStar : ι) (Q : ℕ)
    (B : ℕ → Matrix (NonRefIdx jStar) (NonRefIdx jStar) ℝ) :
    Matrix (Fin Q × NonRefIdx jStar) (Fin Q × NonRefIdx jStar) ℝ :=
  Matrix.of fun (r, i) (c, j) ↦
    if r.1 = 0 then
      -B (c.1 + 1) i j
    else if r.1 = c.1 + 1 then
      if i = j then 1 else 0
    else
      0

/-- The continuous linear endomorphism on `EuclideanSpace ℝ (Fin Q × NonRefIdx jStar)` associated
with the block companion matrix $\mathcal{B}$. -/
def discrepancyCompanionCLM (jStar : ι) (Q : ℕ)
    (B : ℕ → Matrix (NonRefIdx jStar) (NonRefIdx jStar) ℝ) :
    EuclideanSpace ℝ (Fin Q × NonRefIdx jStar) →L[ℝ]
      EuclideanSpace ℝ (Fin Q × NonRefIdx jStar) :=
  (discrepancyCompanionMatrix jStar Q B).toEuclideanLin.toContinuousLinearMap

/-- Stacked discrepancy vector $\boldsymbol{\delta}_t = (\delta_t', \delta_{t-1}', \dots,
\delta_{t-Q+1}')' \in \mathbb{R}^{KQ}$
(`main.tex`, proof of Theorem 1). -/
def stackedDiscrepancy (jStar : ι) (Q : ℕ)
    (δ : ℤ → EuclideanSpace ℝ (NonRefIdx jStar)) (t : ℤ) :
    EuclideanSpace ℝ (Fin Q × NonRefIdx jStar) :=
  (EuclideanSpace.equiv (Fin Q × NonRefIdx jStar) ℝ).symm fun (r, i) ↦
    δ (t - (r.1 : ℤ)) i

omit [Fintype ι] [DecidableEq ι] in
@[simp]
theorem stackedDiscrepancy_apply (jStar : ι) (Q : ℕ)
    (δ : ℤ → EuclideanSpace ℝ (NonRefIdx jStar)) (t : ℤ)
    (p : Fin Q × NonRefIdx jStar) :
    stackedDiscrepancy jStar Q δ t p = δ (t - (p.1.1 : ℤ)) p.2 := by
  simp [stackedDiscrepancy]

/-- Stacked forcing vector $v_t = (d_t', 0, \dots, 0)' \in \mathbb{R}^{KQ}$
(`main.tex`, proof of Theorem 1). -/
def stackedForcing (jStar : ι) (Q : ℕ)
    (d : ℤ → EuclideanSpace ℝ (NonRefIdx jStar)) (t : ℤ) :
    EuclideanSpace ℝ (Fin Q × NonRefIdx jStar) :=
  (EuclideanSpace.equiv (Fin Q × NonRefIdx jStar) ℝ).symm fun (r, i) ↦
    if r.1 = 0 then d t i else 0

omit [Fintype ι] [DecidableEq ι] in
@[simp]
theorem stackedForcing_apply (jStar : ι) (Q : ℕ)
    (d : ℤ → EuclideanSpace ℝ (NonRefIdx jStar)) (t : ℤ)
    (p : Fin Q × NonRefIdx jStar) :
    stackedForcing jStar Q d t p = if p.1.1 = 0 then d t p.2 else 0 := by
  simp [stackedForcing]

/-- The Euclidean norm of the stacked forcing vector $v_t = (d_t', 0, \dots, 0)'$ is at most
$\|d_t\|$ (and equals $\|d_t\|$ whenever $Q \ge 1$). -/
theorem norm_stackedForcing_le (jStar : ι) (Q : ℕ)
    (d : ℤ → EuclideanSpace ℝ (NonRefIdx jStar)) (t : ℤ) :
    ‖stackedForcing jStar Q d t‖ ≤ ‖d t‖ := by
  rcases Nat.eq_zero_or_pos Q with rfl | hQ
  · have hzero : stackedForcing jStar 0 d t = 0 := by
      ext ⟨r, _⟩
      exact Fin.elim0 r
    rw [hzero, norm_zero]
    exact norm_nonneg _
  · let r0 : Fin Q := ⟨0, hQ⟩
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    rw [Fintype.sum_prod_type]
    have hsingle :
        (∑ r : Fin Q, ∑ i : NonRefIdx jStar, ‖stackedForcing jStar Q d t (r, i)‖ ^ 2) =
          ∑ i : NonRefIdx jStar, ‖d t i‖ ^ 2 := by
      rw [Finset.sum_eq_single r0]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [r0]
      · intro r _ hr
        have hr0 : r.1 ≠ 0 := fun h ↦ hr (Fin.ext h)
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        simp [hr0]
      · intro hr0
        exact False.elim (hr0 (Finset.mem_univ r0))
    rw [hsingle]

/-- For $Q \ge 1$, the norm of the top block $\delta_t$ is bounded by the norm of the stacked
discrepancy vector $\boldsymbol{\delta}_t$. -/
theorem norm_le_norm_stackedDiscrepancy (jStar : ι) (Q : ℕ) [NeZero Q]
    (δ : ℤ → EuclideanSpace ℝ (NonRefIdx jStar)) (t : ℤ) :
    ‖δ t‖ ≤ ‖stackedDiscrepancy jStar Q δ t‖ := by
  let r0 : Fin Q := ⟨0, NeZero.pos Q⟩
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  rw [Fintype.sum_prod_type]
  have h0 :
      (∑ i : NonRefIdx jStar, ‖δ t i‖ ^ 2) =
        ∑ i : NonRefIdx jStar, ‖stackedDiscrepancy jStar Q δ t (r0, i)‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [r0]
  rw [h0]
  exact Finset.single_le_sum
    (f := fun r : Fin Q ↦ ∑ i : NonRefIdx jStar, ‖stackedDiscrepancy jStar Q δ t (r, i)‖ ^ 2)
    (fun r _ ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
    (Finset.mem_univ r0)

/-- If $\|\delta_{-r}\| \le B$ for every lag $r \in \{0, \dots, Q - 1\}$, then the initial stacked
discrepancy satisfies $\|\boldsymbol{\delta}_0\| \le \sqrt{Q} B$. -/
theorem norm_stackedDiscrepancy_zero_le (jStar : ι) (Q : ℕ)
    (δ : ℤ → EuclideanSpace ℝ (NonRefIdx jStar)) {B : ℝ} (hB : 0 ≤ B)
    (hinit : ∀ r : Fin Q, ‖δ (-(r.1 : ℤ))‖ ≤ B) :
    ‖stackedDiscrepancy jStar Q δ 0‖ ≤ Real.sqrt (Q : ℝ) * B := by
  rw [EuclideanSpace.norm_eq]
  have hsum :
      (∑ p : Fin Q × NonRefIdx jStar, ‖stackedDiscrepancy jStar Q δ 0 p‖ ^ 2) ≤
        (Q : ℝ) * B ^ 2 := by
    rw [Fintype.sum_prod_type]
    calc
      (∑ r : Fin Q, ∑ i : NonRefIdx jStar, ‖stackedDiscrepancy jStar Q δ 0 (r, i)‖ ^ 2) ≤
          ∑ _r : Fin Q, B ^ 2 := by
        refine Finset.sum_le_sum fun r _ ↦ ?_
        have hr := hinit r
        rw [EuclideanSpace.norm_eq] at hr
        have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) hr
        rw [Real.mul_self_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _), ← sq] at hsq
        simpa using hsq
      _ = (Q : ℝ) * B ^ 2 := by
        simp
  calc
    Real.sqrt (∑ p : Fin Q × NonRefIdx jStar, ‖stackedDiscrepancy jStar Q δ 0 p‖ ^ 2) ≤
        Real.sqrt ((Q : ℝ) * B ^ 2) :=
      Real.sqrt_le_sqrt hsum
    _ = Real.sqrt (Q : ℝ) * Real.sqrt (B ^ 2) :=
      Real.sqrt_mul (Nat.cast_nonneg Q) _
    _ = Real.sqrt (Q : ℝ) * B := by
      rw [Real.sqrt_sq hB]

/-- **Stacked discrepancy state transition equation**
(`main.tex`, proof of Theorem 1):
If $\delta_t = d_t - \sum_{q=1}^Q \mathbf{B}_q \delta_{t-q}$, then
$\boldsymbol{\delta}_t = \mathcal{B} \boldsymbol{\delta}_{t-1} + v_t$. -/
theorem stackedDiscrepancy_step (jStar : ι) (Q : ℕ)
    (B : ℕ → Matrix (NonRefIdx jStar) (NonRefIdx jStar) ℝ)
    (δ d : ℤ → EuclideanSpace ℝ (NonRefIdx jStar)) {t : ℤ}
    (hrec :
      δ t =
        d t -
          ∑ q ∈ Finset.Icc 1 Q,
            (B q).toEuclideanLin (δ (t - (q : ℤ)))) :
    stackedDiscrepancy jStar Q δ t =
      discrepancyCompanionCLM jStar Q B (stackedDiscrepancy jStar Q δ (t - 1)) +
        stackedForcing jStar Q d t := by
  ext ⟨r, i⟩
  change δ (t - (r.1 : ℤ)) i =
    ((discrepancyCompanionMatrix jStar Q B).mulVec
      (stackedDiscrepancy jStar Q δ (t - 1))) (r, i) +
      (if r.1 = 0 then d t i else 0)
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  rcases Nat.eq_zero_or_pos r.1 with hr0 | hrpos
  · simp only [hr0, Nat.cast_zero, sub_zero, ↓reduceIte, discrepancyCompanionMatrix,
      Matrix.of_apply, stackedDiscrepancy_apply]
    have hrec_i := congrArg (EuclideanSpace.proj i) hrec
    simp only [map_sub, map_sum] at hrec_i
    change δ t i =
      d t i - ∑ q ∈ Finset.Icc 1 Q, ((B q).toEuclideanLin (δ (t - (q : ℤ)))) i at hrec_i
    rw [hrec_i]
    have hsum_fin :
        (∑ c : Fin Q, ∑ j : NonRefIdx jStar,
          -B (c.1 + 1) i j * δ (t - 1 - (c.1 : ℤ)) j) =
          -(∑ q ∈ Finset.Icc 1 Q, ((B q).toEuclideanLin (δ (t - (q : ℤ)))) i) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun (c : Fin Q) _ ↦ c.1 + 1) ?_ ?_ ?_ ?_
      · intro c _
        simp only [Finset.mem_Icc]
        exact ⟨Nat.succ_pos c.1, c.2⟩
      · intro c₁ _ c₂ _ h
        exact Fin.ext (Nat.succ.inj h)
      · intro q hq
        simp only [Finset.mem_Icc] at hq
        refine ⟨⟨q - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
      · intro c _
        change (∑ j : NonRefIdx jStar, -B (c.1 + 1) i j * δ (t - 1 - (c.1 : ℤ)) j) =
          -(((B (c.1 + 1)).mulVec (δ (t - ((c.1 + 1 : ℕ) : ℤ)))) i)
        rw [Matrix.mulVec, dotProduct, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hidx : t - ((c.1 + 1 : ℕ) : ℤ) = t - 1 - (c.1 : ℤ) := by
          push_cast
          ring
        rw [hidx, neg_mul]
    rw [hsum_fin]
    ring
  · have hr_ne : r.1 ≠ 0 := hrpos.ne'
    let cPrev : Fin Q := ⟨r.1 - 1, by omega⟩
    have hcPrev : r.1 = cPrev.1 + 1 := by
      dsimp [cPrev]
      omega
    simp only [hr_ne, ↓reduceIte, add_zero, discrepancyCompanionMatrix, Matrix.of_apply,
      stackedDiscrepancy_apply]
    rw [Finset.sum_eq_single cPrev]
    · simp only [hcPrev, ↓reduceIte]
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte, one_mul]
        have hidx : t - ((cPrev.1 + 1 : ℕ) : ℤ) = t - 1 - (cPrev.1 : ℤ) := by
          push_cast
          ring
        rw [hidx]
      · intro j _ hji
        simp [hji.symm]
      · intro hi
        exact False.elim (hi (Finset.mem_univ i))
    · intro c _ hc
      have hne : r.1 ≠ c.1 + 1 := by
        intro h
        apply hc
        ext
        dsimp [cPrev]
        omega
      simp [hne]
    · intro hcPrev_mem
      exact False.elim (hcPrev_mem (Finset.mem_univ cPrev))

/-- **Iterated stacked discrepancy formula**
(`main.tex`, proof of Theorem 1):
$\boldsymbol{\delta}_t = \mathcal{B}^t \boldsymbol{\delta}_0 + \sum_{s=1}^t \mathcal{B}^{t-s} v_s$
for every $1 \le t \le T$. -/
theorem stackedDiscrepancy_iter (jStar : ι) (Q : ℕ)
    (B : ℕ → Matrix (NonRefIdx jStar) (NonRefIdx jStar) ℝ)
    (δ d : ℤ → EuclideanSpace ℝ (NonRefIdx jStar))
    {t : ℕ}
    (hstep : ∀ s ∈ Finset.Icc 1 t,
      stackedDiscrepancy jStar Q δ (s : ℤ) =
        discrepancyCompanionCLM jStar Q B (stackedDiscrepancy jStar Q δ ((s : ℤ) - 1)) +
          stackedForcing jStar Q d (s : ℤ)) :
    stackedDiscrepancy jStar Q δ (t : ℤ) =
      (discrepancyCompanionCLM jStar Q B ^ t) (stackedDiscrepancy jStar Q δ 0) +
        ∑ s ∈ Finset.Icc 1 t,
          (discrepancyCompanionCLM jStar Q B ^ (t - s)) (stackedForcing jStar Q d (s : ℤ)) := by
  induction t with
  | zero =>
    simp
  | succ n ih =>
    have hn_step :
        stackedDiscrepancy jStar Q δ ((n + 1 : ℕ) : ℤ) =
          discrepancyCompanionCLM jStar Q B (stackedDiscrepancy jStar Q δ (n : ℤ)) +
            stackedForcing jStar Q d ((n + 1 : ℕ) : ℤ) := by
      have h := hstep (n + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
      have hsub : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by
        push_cast
        ring
      rwa [hsub] at h
    have hih := ih fun s hs ↦ hstep s (Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hs).1, (Finset.mem_Icc.mp hs).2.trans (Nat.le_succ n)⟩)
    rw [hn_step, hih, map_add, map_sum]
    have hpow0 :
        discrepancyCompanionCLM jStar Q B
          ((discrepancyCompanionCLM jStar Q B ^ n) (stackedDiscrepancy jStar Q δ 0)) =
          (discrepancyCompanionCLM jStar Q B ^ (n + 1)) (stackedDiscrepancy jStar Q δ 0) := by
      rw [pow_succ']
      rfl
    have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext s
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotMem : n + 1 ∉ Finset.Icc 1 n := by
      simp only [Finset.mem_Icc]
      omega
    have hone :
        (discrepancyCompanionCLM jStar Q B ^ 0)
          (stackedForcing jStar Q d ((n + 1 : ℕ) : ℤ)) =
          stackedForcing jStar Q d ((n + 1 : ℕ) : ℤ) := rfl
    rw [hpow0, hsplit, Finset.sum_insert hnotMem, Nat.sub_self, hone]
    have hsum_eq :
        (∑ s ∈ Finset.Icc 1 n,
          discrepancyCompanionCLM jStar Q B
            ((discrepancyCompanionCLM jStar Q B ^ (n - s))
              (stackedForcing jStar Q d (s : ℤ)))) =
          ∑ s ∈ Finset.Icc 1 n,
            (discrepancyCompanionCLM jStar Q B ^ (n + 1 - s))
              (stackedForcing jStar Q d (s : ℤ)) := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hs_le : s ≤ n := (Finset.mem_Icc.mp hs).2
      have hsub : n + 1 - s = (n - s) + 1 := by omega
      rw [hsub, pow_succ']
      rfl
    rw [hsum_eq]
    abel

/-- **Assumption 3 consequence (Lag-stability power bound)**
(`main.tex`, Assumption 3 `\label{ass:stab}` and proof of Theorem 1
`\label{thm:equiv}`):
If the spectral / Gelfand radius $\rho(\mathcal{B}) < 1$, then there exist $C_B > 0$ and
$\varrho_B \in (0, 1)$ such that $\|\mathcal{B}^\ell\| \le C_B \varrho_B^\ell$ for all
$\ell \in \mathbb{N}$. -/
theorem exists_pow_norm_bound_of_gelfandRadius_lt_one (jStar : ι) (Q : ℕ)
    (B : ℕ → Matrix (NonRefIdx jStar) (NonRefIdx jStar) ℝ)
    (hstab : gelfandRadius (discrepancyCompanionCLM jStar Q B) < 1) :
    ∃ C_B > 0, ∃ ϱ_B ∈ Set.Ioo (0 : ℝ) 1,
      ∀ ℓ : ℕ, ‖discrepancyCompanionCLM jStar Q B ^ ℓ‖ ≤ C_B * ϱ_B ^ ℓ := by
  let ϱ_B : ℝ := (gelfandRadius (discrepancyCompanionCLM jStar Q B) + 1) / 2
  have hnonneg := gelfandRadius_nonneg (discrepancyCompanionCLM jStar Q B)
  have hlt : gelfandRadius (discrepancyCompanionCLM jStar Q B) < ϱ_B := by
    dsimp [ϱ_B]
    linarith
  have hϱ_mem : ϱ_B ∈ Set.Ioo (0 : ℝ) 1 := by
    dsimp [ϱ_B]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨C_B, hC_B, hpow⟩ :=
    norm_pow_le_mul_pow_of_gelfandRadius_lt (discrepancyCompanionCLM jStar Q B) hlt
  exact ⟨C_B, hC_B, ϱ_B, hϱ_mem, hpow⟩

omit [Fintype ι] [DecidableEq ι] in
private lemma geom_sum_le_inv_one_sub {ϱ : ℝ} (hϱ0 : 0 ≤ ϱ) (hϱ1 : ϱ < 1) (t : ℕ) :
    ∑ s ∈ Finset.Icc 1 t, ϱ ^ (t - s) ≤ 1 / (1 - ϱ) := by
  have h1 : 0 < 1 - ϱ := sub_pos.mpr hϱ1
  have hbij :
      (∑ s ∈ Finset.Icc 1 t, ϱ ^ (t - s)) = ∑ k ∈ Finset.range t, ϱ ^ k := by
    refine Finset.sum_bij (fun s _ ↦ t - s) ?_ ?_ ?_ ?_
    · intro s hs
      simp only [Finset.mem_Icc] at hs
      simp only [Finset.mem_range]
      omega
    · intro s₁ hs₁ s₂ hs₂ h
      simp only [Finset.mem_Icc] at hs₁ hs₂
      omega
    · intro k hk
      simp only [Finset.mem_range] at hk
      refine ⟨t - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro _ _
      rfl
  rw [hbij, geom_sum_eq hϱ1.ne]
  have hpow : 0 ≤ ϱ ^ t := pow_nonneg hϱ0 t
  have hnum : 1 - ϱ ^ t ≤ 1 := by linarith
  have hdiv : (1 - ϱ ^ t) / (1 - ϱ) ≤ 1 / (1 - ϱ) :=
    div_le_div_of_nonneg_right hnum h1.le
  have hdiv_eq : (ϱ ^ t - 1) / (ϱ - 1) = (1 - ϱ ^ t) / (1 - ϱ) := by
    rw [← neg_div_neg_eq]
    ring_nf
  rw [hdiv_eq]
  exact hdiv

/-- **Stacked discrepancy bound in the proof of Theorem 1**
(`main.tex`, equation on line 390):
If $\|\mathcal{B}^\ell\| \le C_B \varrho_B^\ell$ with $\varrho_B \in (0, 1)$ and $\|d_s\| \le M r_T$
for $1 \le s \le t$, then
$\|\boldsymbol{\delta}_t\| \le C_B \|\boldsymbol{\delta}_0\| + \frac{C_B M}{1 - \varrho_B} r_T$. -/
theorem norm_stackedDiscrepancy_le (jStar : ι) (Q : ℕ)
    (B : ℕ → Matrix (NonRefIdx jStar) (NonRefIdx jStar) ℝ)
    (δ d : ℤ → EuclideanSpace ℝ (NonRefIdx jStar))
    {C_B ϱ_B M r_T : ℝ} (hC_B : 0 ≤ C_B) (hϱ_B : ϱ_B ∈ Set.Ioo (0 : ℝ) 1)
    (hM : 0 ≤ M) (hr_T : 0 ≤ r_T)
    (hpow : ∀ ℓ : ℕ, ‖discrepancyCompanionCLM jStar Q B ^ ℓ‖ ≤ C_B * ϱ_B ^ ℓ)
    {t : ℕ}
    (hstep : ∀ s ∈ Finset.Icc 1 t,
      stackedDiscrepancy jStar Q δ (s : ℤ) =
        discrepancyCompanionCLM jStar Q B (stackedDiscrepancy jStar Q δ ((s : ℤ) - 1)) +
          stackedForcing jStar Q d (s : ℤ))
    (hd : ∀ s ∈ Finset.Icc 1 t, ‖d (s : ℤ)‖ ≤ M * r_T) :
    ‖stackedDiscrepancy jStar Q δ (t : ℤ)‖ ≤
      C_B * ‖stackedDiscrepancy jStar Q δ 0‖ + (C_B * M / (1 - ϱ_B)) * r_T := by
  rw [stackedDiscrepancy_iter jStar Q B δ d hstep]
  have h1 :
      ‖(discrepancyCompanionCLM jStar Q B ^ t) (stackedDiscrepancy jStar Q δ 0)‖ ≤
        C_B * ‖stackedDiscrepancy jStar Q δ 0‖ := by
    have hpow_le : ϱ_B ^ t ≤ 1 := pow_le_one₀ hϱ_B.1.le hϱ_B.2.le
    calc
      ‖(discrepancyCompanionCLM jStar Q B ^ t) (stackedDiscrepancy jStar Q δ 0)‖ ≤
          ‖discrepancyCompanionCLM jStar Q B ^ t‖ * ‖stackedDiscrepancy jStar Q δ 0‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ (C_B * ϱ_B ^ t) * ‖stackedDiscrepancy jStar Q δ 0‖ :=
        mul_le_mul_of_nonneg_right (hpow t) (norm_nonneg _)
      _ ≤ (C_B * 1) * ‖stackedDiscrepancy jStar Q δ 0‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hC_B) (norm_nonneg _)
      _ = C_B * ‖stackedDiscrepancy jStar Q δ 0‖ := by ring
  have h2 :
      ‖∑ s ∈ Finset.Icc 1 t,
        (discrepancyCompanionCLM jStar Q B ^ (t - s)) (stackedForcing jStar Q d (s : ℤ))‖ ≤
        (C_B * M / (1 - ϱ_B)) * r_T := by
    calc
      ‖∑ s ∈ Finset.Icc 1 t,
        (discrepancyCompanionCLM jStar Q B ^ (t - s)) (stackedForcing jStar Q d (s : ℤ))‖ ≤
          ∑ s ∈ Finset.Icc 1 t,
            ‖(discrepancyCompanionCLM jStar Q B ^ (t - s)) (stackedForcing jStar Q d (s : ℤ))‖ :=
        norm_sum_le _ _
      _ ≤ ∑ s ∈ Finset.Icc 1 t, (C_B * M * r_T) * ϱ_B ^ (t - s) := by
        refine Finset.sum_le_sum fun s hs ↦ ?_
        have hvs : ‖stackedForcing jStar Q d (s : ℤ)‖ ≤ M * r_T :=
          (norm_stackedForcing_le jStar Q d (s : ℤ)).trans (hd s hs)
        calc
          ‖(discrepancyCompanionCLM jStar Q B ^ (t - s)) (stackedForcing jStar Q d (s : ℤ))‖ ≤
              ‖discrepancyCompanionCLM jStar Q B ^ (t - s)‖ *
                ‖stackedForcing jStar Q d (s : ℤ)‖ :=
            ContinuousLinearMap.le_opNorm _ _
          _ ≤ (C_B * ϱ_B ^ (t - s)) * (M * r_T) :=
            mul_le_mul (hpow (t - s)) hvs (norm_nonneg _)
              (mul_nonneg hC_B (pow_nonneg hϱ_B.1.le _))
          _ = (C_B * M * r_T) * ϱ_B ^ (t - s) := by ring
      _ = (C_B * M * r_T) * ∑ s ∈ Finset.Icc 1 t, ϱ_B ^ (t - s) := by
        rw [← Finset.mul_sum]
      _ ≤ (C_B * M * r_T) * (1 / (1 - ϱ_B)) :=
        mul_le_mul_of_nonneg_left
          (geom_sum_le_inv_one_sub hϱ_B.1.le hϱ_B.2 t) (by positivity)
      _ = (C_B * M / (1 - ϱ_B)) * r_T := by ring
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-- The index window $\mathcal{I}_T = \{1 - Q, \dots, T\}$ on which precision and interior
conditions are evaluated (`main.tex`, Section 2.4). -/
def precisionWindow (Q T : ℕ) : Finset ℤ :=
  Finset.Icc (1 - (Q : ℤ)) (T : ℤ)

omit [Fintype ι] [DecidableEq ι] in
/-- For $Q \ge 1$, the precision window $\mathcal{I}_T = \{1 - Q, \dots, T\}$ is nonempty (it
always contains $0$). -/
theorem precisionWindow_nonempty (Q T : ℕ) [NeZero Q] :
    (precisionWindow Q T).Nonempty := by
  refine ⟨0, Finset.mem_Icc.mpr ?_⟩
  have hQ : 1 ≤ Q := NeZero.pos Q
  omega

/-- The maximum inverse precision $r_T = \max_{s \in \mathcal{I}_T} \phi_s^{-1}$
(`main.tex`, Section 2.4 and Assumption 2 `\label{ass:phi}`). -/
def maxInvPrecision (Q T : ℕ) [NeZero Q] (ϕ : ℤ → ℝ) : ℝ :=
  (precisionWindow Q T).sup' (precisionWindow_nonempty Q T) fun s ↦ (ϕ s)⁻¹

omit [Fintype ι] [DecidableEq ι] in
/-- For every $s \in \mathcal{I}_T$, $\phi_s^{-1} \le r_T$. -/
theorem inv_precision_le_maxInvPrecision (Q T : ℕ) [NeZero Q] (ϕ : ℤ → ℝ)
    {s : ℤ} (hs : s ∈ precisionWindow Q T) :
    (ϕ s)⁻¹ ≤ maxInvPrecision Q T ϕ :=
  Finset.le_sup' (fun u ↦ (ϕ u)⁻¹) hs

omit [Fintype ι] [DecidableEq ι] in
/-- If $\phi_s > 0$ on $\mathcal{I}_T$, then $r_T = \max_{s \in \mathcal{I}_T} \phi_s^{-1} > 0$. -/
theorem maxInvPrecision_pos (Q T : ℕ) [NeZero Q] {ϕ : ℤ → ℝ}
    (hϕ : ∀ s ∈ precisionWindow Q T, 0 < ϕ s) :
    0 < maxInvPrecision Q T ϕ := by
  have h0_mem : (0 : ℤ) ∈ precisionWindow Q T := by
    simp only [precisionWindow, Finset.mem_Icc]
    have hQ : 1 ≤ Q := NeZero.pos Q
    omega
  exact (inv_pos.mpr (hϕ 0 h0_mem)).trans_le (inv_precision_le_maxInvPrecision Q T ϕ h0_mem)

/-- The innovation-discrepancy constant
$K_{\mathrm{innov}}(\epsilon, K, Q, C_B, \varrho_B) =
C_B \left(\sqrt{Q} + \frac{1}{1 - \varrho_B}\right) M(\epsilon, K)$ from the proof of Theorem 1,
independent of $t$ and $T$. -/
def equivInnovConst (jStar : ι) (Q : ℕ) (ε C_B ϱ_B : ℝ) : ℝ :=
  C_B * (Real.sqrt (Q : ℝ) + 1 / (1 - ϱ_B)) * digammaDiscrepancyConst jStar ε

/-- The state-discrepancy constant
$K_{\mathrm{state}}(\epsilon, K, Q, C_B, \varrho_B) =
K_{\mathrm{innov}}(\epsilon, K, Q, C_B, \varrho_B) + M(\epsilon, K)$ from the proof of Theorem
1, independent of $t$ and $T$. -/
def equivStateConst (jStar : ι) (Q : ℕ) (ε C_B ϱ_B : ℝ) : ℝ :=
  equivInnovConst jStar Q ε C_B ϱ_B + digammaDiscrepancyConst jStar ε

/-- **Theorem 1: Recursion-level first-order equivalence (pathwise uniform bound)**
(`main.tex`).
Under Assumption 1 (pathwise interior condition $\min_{s \in \mathcal{I}_T} \min_j \mu_{sj}^C \ge
\epsilon > 0$), positive precision $\phi_s > 0$ on $\mathcal{I}_T$ with
$r_T = \max_{s \in \mathcal{I}_T} \phi_s^{-1}$ (Assumption 2), Assumption 3
(lag-stability $\|\mathcal{B}^\ell\| \le C_B \varrho_B^\ell$ with $\varrho_B \in (0, 1)$ from
$\rho(\mathcal{B}) < 1$), and Assumption 4 (common initialization
$\zeta_s = \eta_s^C$ for $s = 1 - Q, \dots, 0$), the centered-innovation ALR
recursion (C) and the digamma-link DARMA recursion (D) satisfy for every $1 \le t \le T$:
$\|\zeta_t - \eta_t^C\| \le K_{\mathrm{state}} r_T$ and
$\|(\mathbf{w}_t - \zeta_t) - \{\mathbf{w}_t - H_t(\eta_t^C)\}\| \le K_{\mathrm{innov}} r_T$,
where $K_{\mathrm{state}}$ and $K_{\mathrm{innov}}$ depend only on $\epsilon, J, K, Q$, and the
matrices $\mathbf{B}_q$, and not on $t$ or $T$. -/
theorem recursion_first_order_equivalence (jStar : ι) (Q T : ℕ) [NeZero Q]
    (B : ℕ → Matrix (NonRefIdx jStar) (NonRefIdx jStar) ℝ)
    (C w : ℤ → EuclideanSpace ℝ (NonRefIdx jStar))
    (ϕ : ℤ → ℝ)
    (ηC ζ : ℤ → EuclideanSpace ℝ (NonRefIdx jStar))
    {ε C_B ϱ_B : ℝ} (hε : 0 < ε) (hC_B : 0 ≤ C_B) (hϱ_B : ϱ_B ∈ Set.Ioo (0 : ℝ) 1)
    (hC : IsCenteredALRRecursion jStar Q T B C w ϕ ηC)
    (hD : IsDigammaLinkRecursion jStar Q T B C w ζ)
    (hinterior : ∀ s ∈ precisionWindow Q T, ∀ j : ι, ε ≤ alrInv jStar (ηC s) j)
    (hϕ : ∀ s ∈ precisionWindow Q T, 0 < ϕ s)
    (hpow : ∀ ℓ : ℕ, ‖discrepancyCompanionCLM jStar Q B ^ ℓ‖ ≤ C_B * ϱ_B ^ ℓ)
    (hinit : ∀ s ∈ Finset.Icc (1 - (Q : ℤ)) 0, ζ s = ηC s)
    {t : ℤ} (ht : t ∈ Finset.Icc (1 : ℤ) (T : ℤ)) :
    ‖ζ t - ηC t‖ ≤ equivStateConst jStar Q ε C_B ϱ_B * maxInvPrecision Q T ϕ ∧
      ‖(w t - ζ t) - (w t - digammaLink jStar (ϕ t) (ηC t))‖ ≤
        equivInnovConst jStar Q ε C_B ϱ_B * maxInvPrecision Q T ϕ := by
  let d := linkDiscrepancy jStar ϕ ηC
  let δ := innovationDiscrepancy jStar ϕ ηC ζ
  let M := digammaDiscrepancyConst jStar ε
  let r_T := maxInvPrecision Q T ϕ
  have hM : 0 ≤ M := digammaDiscrepancyConst_nonneg jStar hε
  have hr_T : 0 ≤ r_T := (maxInvPrecision_pos Q T hϕ).le
  have hd_bound : ∀ s ∈ precisionWindow Q T, ‖d s‖ ≤ M * r_T := by
    intro s hs
    calc
      ‖d s‖ ≤ M * (ϕ s)⁻¹ :=
        norm_digammaLink_sub_self_le jStar hε (hϕ s hs) (hinterior s hs)
      _ ≤ M * r_T :=
        mul_le_mul_of_nonneg_left (inv_precision_le_maxInvPrecision Q T ϕ hs) hM
  have hinit_norm :
      ‖stackedDiscrepancy jStar Q δ 0‖ ≤ Real.sqrt (Q : ℝ) * (M * r_T) := by
    refine norm_stackedDiscrepancy_zero_le jStar Q δ (mul_nonneg hM hr_T) fun r ↦ ?_
    have hr_init : -(r.1 : ℤ) ∈ Finset.Icc (1 - (Q : ℤ)) 0 := by
      simp only [Finset.mem_Icc]
      have hr_lt := r.2
      omega
    have hr_win : -(r.1 : ℤ) ∈ precisionWindow Q T := by
      simp only [precisionWindow, Finset.mem_Icc]
      have hr_lt := r.2
      omega
    dsimp only [δ]
    rw [innovationDiscrepancy_eq_linkDiscrepancy_of_eq jStar ϕ ηC ζ (hinit _ hr_init)]
    exact hd_bound _ hr_win
  obtain ⟨ht1, htT⟩ := Finset.mem_Icc.mp ht
  let tNat : ℕ := t.toNat
  have htNat_eq : (tNat : ℤ) = t := Int.toNat_of_nonneg (by omega)
  have htNat_le : tNat ≤ T := by omega
  have hstep :
      ∀ s ∈ Finset.Icc 1 tNat,
        stackedDiscrepancy jStar Q δ (s : ℤ) =
          discrepancyCompanionCLM jStar Q B (stackedDiscrepancy jStar Q δ ((s : ℤ) - 1)) +
            stackedForcing jStar Q d (s : ℤ) := by
    intro s hs
    have hs_mem : (s : ℤ) ∈ Finset.Icc (1 : ℤ) (T : ℤ) := by
      simp only [Finset.mem_Icc] at hs ⊢
      omega
    exact stackedDiscrepancy_step jStar Q B δ d
      (innovationDiscrepancy_recursion jStar Q T B C w ϕ ηC ζ hC hD hs_mem)
  have hd_step : ∀ s ∈ Finset.Icc 1 tNat, ‖d (s : ℤ)‖ ≤ M * r_T := by
    intro s hs
    have hs_win : (s : ℤ) ∈ precisionWindow Q T := by
      simp only [precisionWindow, Finset.mem_Icc] at hs ⊢
      omega
    exact hd_bound (s : ℤ) hs_win
  have hstack_le :=
    norm_stackedDiscrepancy_le jStar Q B δ d hC_B hϱ_B hM hr_T hpow hstep hd_step
  rw [htNat_eq] at hstack_le
  have hδ_le : ‖δ t‖ ≤ equivInnovConst jStar Q ε C_B ϱ_B * r_T := by
    calc
      ‖δ t‖ ≤ ‖stackedDiscrepancy jStar Q δ t‖ :=
        norm_le_norm_stackedDiscrepancy jStar Q δ t
      _ ≤ C_B * ‖stackedDiscrepancy jStar Q δ 0‖ + (C_B * M / (1 - ϱ_B)) * r_T := hstack_le
      _ ≤ C_B * (Real.sqrt (Q : ℝ) * (M * r_T)) + (C_B * M / (1 - ϱ_B)) * r_T :=
        add_le_add (mul_le_mul_of_nonneg_left hinit_norm hC_B) le_rfl
      _ = equivInnovConst jStar Q ε C_B ϱ_B * r_T := by
        unfold equivInnovConst
        ring
  have ht_win : t ∈ precisionWindow Q T := by
    simp only [precisionWindow, Finset.mem_Icc]
    omega
  have hdt_le : ‖d t‖ ≤ M * r_T := hd_bound t ht_win
  refine ⟨?_, ?_⟩
  · rw [stateDiff_eq_neg_innovationDiscrepancy_add_linkDiscrepancy jStar ϕ ηC ζ t]
    calc
      ‖-δ t + d t‖ ≤ ‖-δ t‖ + ‖d t‖ := norm_add_le _ _
      _ = ‖δ t‖ + ‖d t‖ := by rw [norm_neg]
      _ ≤ equivInnovConst jStar Q ε C_B ϱ_B * r_T + M * r_T := add_le_add hδ_le hdt_le
      _ = equivStateConst jStar Q ε C_B ϱ_B * r_T := by
        unfold equivStateConst
        ring
  · rw [innovationDiff_eq_innovationDiscrepancy jStar w ϕ ηC ζ t]
    exact hδ_le

/-- **Theorem 1: Maximum over $1 \le t \le T$ first-order equivalence bound**
(`main.tex`):
$\max_{1 \le t \le T} \|\zeta_t - \eta_t^C\| \le K_{\mathrm{state}} r_T$ and
$\max_{1 \le t \le T} \|(\mathbf{w}_t - \zeta_t) - \{\mathbf{w}_t - H_t(\eta_t^C)\}\| \le
K_{\mathrm{innov}} r_T$. -/
theorem max_recursion_first_order_equivalence (jStar : ι) (Q T : ℕ) [NeZero Q] (hT : 1 ≤ T)
    (B : ℕ → Matrix (NonRefIdx jStar) (NonRefIdx jStar) ℝ)
    (C w : ℤ → EuclideanSpace ℝ (NonRefIdx jStar))
    (ϕ : ℤ → ℝ)
    (ηC ζ : ℤ → EuclideanSpace ℝ (NonRefIdx jStar))
    {ε C_B ϱ_B : ℝ} (hε : 0 < ε) (hC_B : 0 ≤ C_B) (hϱ_B : ϱ_B ∈ Set.Ioo (0 : ℝ) 1)
    (hC : IsCenteredALRRecursion jStar Q T B C w ϕ ηC)
    (hD : IsDigammaLinkRecursion jStar Q T B C w ζ)
    (hinterior : ∀ s ∈ precisionWindow Q T, ∀ j : ι, ε ≤ alrInv jStar (ηC s) j)
    (hϕ : ∀ s ∈ precisionWindow Q T, 0 < ϕ s)
    (hpow : ∀ ℓ : ℕ, ‖discrepancyCompanionCLM jStar Q B ^ ℓ‖ ≤ C_B * ϱ_B ^ ℓ)
    (hinit : ∀ s ∈ Finset.Icc (1 - (Q : ℤ)) 0, ζ s = ηC s) :
    have hne : (Finset.Icc (1 : ℤ) (T : ℤ)).Nonempty :=
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
    ((Finset.Icc (1 : ℤ) (T : ℤ)).sup' hne fun t ↦ ‖ζ t - ηC t‖) ≤
        equivStateConst jStar Q ε C_B ϱ_B * maxInvPrecision Q T ϕ ∧
      ((Finset.Icc (1 : ℤ) (T : ℤ)).sup' hne fun t ↦
        ‖(w t - ζ t) - (w t - digammaLink jStar (ϕ t) (ηC t))‖) ≤
        equivInnovConst jStar Q ε C_B ϱ_B * maxInvPrecision Q T ϕ := by
  intro hne
  refine ⟨Finset.sup'_le hne _ fun t ht ↦
      (recursion_first_order_equivalence jStar Q T B C w ϕ ηC ζ hε hC_B hϱ_B
        hC hD hinterior hϕ hpow hinit ht).1,
    Finset.sup'_le hne _ fun t ht ↦
      (recursion_first_order_equivalence jStar Q T B C w ϕ ηC ζ hε hC_B hϱ_B
        hC hD hinterior hϕ hpow hinit ht).2⟩

/-- **Theorem 1: Asymptotic $O(r_T)$ formulation along any sequence of horizons / precision paths**
(`main.tex`). -/
theorem recursion_first_order_equivalence_isBigO {α : Type*} (l : Filter α)
    (jStar : ι) (Q : ℕ) [NeZero Q]
    (T : α → ℕ)
    (B : ℕ → Matrix (NonRefIdx jStar) (NonRefIdx jStar) ℝ)
    (C w : α → ℤ → EuclideanSpace ℝ (NonRefIdx jStar))
    (ϕ : α → ℤ → ℝ)
    (ηC ζ : α → ℤ → EuclideanSpace ℝ (NonRefIdx jStar))
    {ε : ℝ} (hε : 0 < ε)
    (hstab : gelfandRadius (discrepancyCompanionCLM jStar Q B) < 1)
    (hC : ∀ n, IsCenteredALRRecursion jStar Q (T n) B (C n) (w n) (ϕ n) (ηC n))
    (hD : ∀ n, IsDigammaLinkRecursion jStar Q (T n) B (C n) (w n) (ζ n))
    (hinterior : ∀ n, ∀ s ∈ precisionWindow Q (T n), ∀ j : ι, ε ≤ alrInv jStar (ηC n s) j)
    (hϕ : ∀ n, ∀ s ∈ precisionWindow Q (T n), 0 < ϕ n s)
    (hinit : ∀ n, ∀ s ∈ Finset.Icc (1 - (Q : ℤ)) 0, ζ n s = ηC n s)
    (t : α → ℤ) (ht : ∀ n, t n ∈ Finset.Icc (1 : ℤ) (T n : ℤ)) :
    (fun n ↦ ζ n (t n) - ηC n (t n)) =O[l] (fun n ↦ maxInvPrecision Q (T n) (ϕ n)) ∧
      (fun n ↦
        (w n (t n) - ζ n (t n)) -
          (w n (t n) - digammaLink jStar (ϕ n (t n)) (ηC n (t n))))
        =O[l] (fun n ↦ maxInvPrecision Q (T n) (ϕ n)) := by
  obtain ⟨C_B, hC_B, ϱ_B, hϱ_B, hpow⟩ :=
    exists_pow_norm_bound_of_gelfandRadius_lt_one jStar Q B hstab
  refine ⟨IsBigO.of_bound (equivStateConst jStar Q ε C_B ϱ_B) ?_,
    IsBigO.of_bound (equivInnovConst jStar Q ε C_B ϱ_B) ?_⟩
  · refine Filter.Eventually.of_forall fun n ↦ ?_
    have hr := (maxInvPrecision_pos Q (T n) (hϕ n)).le
    rw [Real.norm_eq_abs, abs_of_nonneg hr]
    exact (recursion_first_order_equivalence jStar Q (T n) B (C n) (w n) (ϕ n) (ηC n) (ζ n)
      hε hC_B.le hϱ_B (hC n) (hD n) (hinterior n) (hϕ n) hpow (hinit n) (ht n)).1
  · refine Filter.Eventually.of_forall fun n ↦ ?_
    have hr := (maxInvPrecision_pos Q (T n) (hϕ n)).le
    rw [Real.norm_eq_abs, abs_of_nonneg hr]
    exact (recursion_first_order_equivalence jStar Q (T n) B (C n) (w n) (ϕ n) (ηC n) (ζ n)
      hε hC_B.le hϱ_B (hC n) (hD n) (hinterior n) (hϕ n) hpow (hinit n) (ht n)).2

/-! ### Concrete 4-part ($J = 4, K = 3$, loans reference) H.8 intended-domain non-vacuity check -/

/-- The four H.8 bank-asset categories (`cash = 0`, `securities = 1`, `loans = 2`, `other = 3`)
modeled as `Fin 4`, with loans (`2 : Fin 4`) as the main ALR reference $j^\star$
(`main.tex`, Section 3.4). -/
abbrev H8AssetIdx : Type := Fin 4

/-- Loans reference component $j^\star = 2 \in \mathrm{Fin}\ 4$
(`main.tex`, Section 3.4). -/
def h8LoansRef : H8AssetIdx := 2

/-- At the loans reference $j^\star \in \mathrm{Fin}\ 4$, the ALR coordinate dimension is
$K = J - 1 = 3$. -/
theorem card_nonRefIdx_h8LoansRef :
    Fintype.card (NonRefIdx h8LoansRef) = 3 := by
  decide

/-- At $\eta = 0 \in \mathbb{R}^3$, $\mathrm{alr}^{-1}(0)$ is the uniform 4-part composition
$(1/4, 1/4, 1/4, 1/4) \in \Delta^3$, which lies in the $\epsilon$-interior simplex for
$\epsilon = 1 / 4 > 0$. -/
theorem alrInv_zero_h8LoansRef_apply (j : H8AssetIdx) :
    alrInv h8LoansRef 0 j = (1 / 4 : ℝ) := by
  have hden : alrInvDenom h8LoansRef 0 = 4 := by
    rw [alrInvDenom_def]
    simp
    norm_num
  rcases eq_or_ne j h8LoansRef with rfl | hj
  · rw [alrInv_apply_self, hden]
  · rw [alrInv_apply_ne h8LoansRef 0 hj, hden]
    simp

/-- Concrete non-vacuity verification on the 4-part ($J = 4, K = 3$) H.8 bank-asset composition
domain with reference $j^\star = \mathrm{loans}$, $Q = 1$, precision $\phi_t = 100 > 80$
(matching Section 4, where realized $\phi_t > 80$), and interior margin $\epsilon = 1 / 4 > 0$,
confirming that all assumptions of **Theorem 1** are jointly satisfiable on
the intended domain. -/
theorem h8_intended_domain_nonvacuity (T : ℕ) :
    ∃ (B : ℕ → Matrix (NonRefIdx h8LoansRef) (NonRefIdx h8LoansRef) ℝ)
      (C w : ℤ → EuclideanSpace ℝ (NonRefIdx h8LoansRef))
      (ϕ : ℤ → ℝ)
      (ηC ζ : ℤ → EuclideanSpace ℝ (NonRefIdx h8LoansRef)),
      gelfandRadius (discrepancyCompanionCLM h8LoansRef 1 B) < 1 ∧
      IsCenteredALRRecursion h8LoansRef 1 T B C w ϕ ηC ∧
      IsDigammaLinkRecursion h8LoansRef 1 T B C w ζ ∧
      (∀ s ∈ precisionWindow 1 T, ∀ j : H8AssetIdx,
        (1 / 4 : ℝ) ≤ alrInv h8LoansRef (ηC s) j) ∧
      (∀ s ∈ precisionWindow 1 T, 80 < ϕ s) ∧
      (∀ s ∈ Finset.Icc (1 - (1 : ℤ)) 0, ζ s = ηC s) ∧
      ∀ t ∈ Finset.Icc (1 : ℤ) (T : ℤ),
        ‖ζ t - ηC t‖ ≤
          equivStateConst h8LoansRef 1 (1 / 4) 1 (1 / 2) * maxInvPrecision 1 T ϕ := by
  let B : ℕ → Matrix (NonRefIdx h8LoansRef) (NonRefIdx h8LoansRef) ℝ := fun _ ↦ 0
  let C : ℤ → EuclideanSpace ℝ (NonRefIdx h8LoansRef) := fun _ ↦ 0
  let w : ℤ → EuclideanSpace ℝ (NonRefIdx h8LoansRef) := fun _ ↦ 0
  let ϕ : ℤ → ℝ := fun _ ↦ 100
  let ηC : ℤ → EuclideanSpace ℝ (NonRefIdx h8LoansRef) := fun _ ↦ 0
  let ζ : ℤ → EuclideanSpace ℝ (NonRefIdx h8LoansRef) := fun _ ↦ 0
  have hCLM : discrepancyCompanionCLM h8LoansRef 1 B = 0 := by
    ext v ⟨r, i⟩
    change ((discrepancyCompanionMatrix h8LoansRef 1 B).mulVec v) (r, i) = 0
    simp [Matrix.mulVec, dotProduct, discrepancyCompanionMatrix, B]
  have hstab : gelfandRadius (discrepancyCompanionCLM h8LoansRef 1 B) < 1 := by
    rw [hCLM, gelfandRadius_zero]
    exact zero_lt_one
  have hC : IsCenteredALRRecursion h8LoansRef 1 T B C w ϕ ηC := by
    intro t _
    simp [B, C, ηC]
  have hD : IsDigammaLinkRecursion h8LoansRef 1 T B C w ζ := by
    intro t _
    simp [B, C, ζ]
  have hinterior :
      ∀ s ∈ precisionWindow 1 T, ∀ j : H8AssetIdx,
        (1 / 4 : ℝ) ≤ alrInv h8LoansRef (ηC s) j := by
    intro s _ j
    rw [alrInv_zero_h8LoansRef_apply j]
  have hϕ80 : ∀ s ∈ precisionWindow 1 T, 80 < ϕ s := by
    intro _ _
    norm_num [ϕ]
  have hϕ0 : ∀ s ∈ precisionWindow 1 T, 0 < ϕ s := by
    intro s hs
    linarith [hϕ80 s hs]
  have hpow :
      ∀ ℓ : ℕ, ‖discrepancyCompanionCLM h8LoansRef 1 B ^ ℓ‖ ≤ 1 * (1 / 2 : ℝ) ^ ℓ := by
    intro ℓ
    rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
    · rw [pow_zero, one_mul]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp
    · rw [hCLM, zero_pow hℓ.ne', norm_zero]
      positivity
  have hinit : ∀ s ∈ Finset.Icc (1 - (1 : ℤ)) 0, ζ s = ηC s := by
    intro _ _
    rfl
  refine ⟨B, C, w, ϕ, ηC, ζ, hstab, hC, hD, hinterior, hϕ80, hinit, fun t ht ↦ ?_⟩
  exact (recursion_first_order_equivalence h8LoansRef 1 T B C w ϕ ηC ζ
    (by norm_num : (0 : ℝ) < 1 / 4) zero_le_one (by constructor <;> norm_num)
    hC hD hinterior hϕ0 hpow hinit ht).1

end DiscrepancyRecursion

end Papers.arxiv_2510_18903
