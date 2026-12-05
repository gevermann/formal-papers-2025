module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nurgül Gökgöz, "Generalized Chebyshev
   Acceleration on the unit disc", arXiv:2512.18848 (v1), https://arxiv.org/abs/2512.18848v1.
   Original paper copyright (c) 2025 Nurgül Gökgöz, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.SteinerDeltoid
public import Papers.arxiv_2512_18848.StationaryIteration

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Matrix

/-!
# Asymptotic Convergence Factor, Companion Spectrum, and Practicality Threshold

Asymptotic error analysis and practicality threshold for the generalized $A_2$ Chebyshev
semi-iterative method of Nurgül Gökgöz, *Generalized Chebyshev Acceleration on the unit disc*
(`arXiv:2512.18848v1`):

1. **Hyperbolic parameter and asymptotic convergence factor** (Section 4.1): for $r \in (0, 1)$,
   the unique positive real parameter $\alpha = \mathrm{a2HyperbolicAlpha}(r)$ solving
   $(e^\alpha + e^{-\alpha} + 1) / 3 = 1 / r$ (equivalently
   $\varphi_1(\alpha / (2\pi i), \alpha / (2\pi i)) = 1 / r$), together with the closed-form
   asymptotic convergence factor $g(r) = (1 - \sqrt{1 - (2r/(3-r))^2}) / (2r/(3-r)) = e^{-\alpha}$,
   strict positivity, $g(r) < r$, and strict monotonicity of $g$ on $(0, 1)$.
2. **Asymptotic weights, spectral cubic, and $3n \times 3n$ block companion matrix**
   (Section 3.1): exact limits of the generalized Chebyshev step coefficients as $m \to \infty$,
   the limiting cubic $\mu^3 - a\lambda\mu^2 - b\bar{\lambda}\mu - c = 0$, its exact rescaling
   equivalence with Steiner's cubic `Complex.steinerCubic (λ / r)`, the universal root-modulus
   characterization $(\forall \mu,\; \mathrm{root}(\mu) \to \|\mu\| = g(r)) \leftrightarrow
   \lambda / r \in \Delta$, and the full spectrum and spectral radius $g(r)$ of the $3n \times 3n$
   block companion matrix when all scaled eigenvalues $\lambda / r$ lie in $\Delta$.
3. **Practicality crossover and power-stepped threshold table** (Section 4.1): existence and
   uniqueness of the real root $z_* \in (0.392646, 0.392647)$ of $z^3 + z^2 + 2z - 1 = 0$, the
   fair-comparison equivalences $g(r) < r^2 \leftrightarrow z_* < r$ and
   $g(r^k) < (r^k)^2 \leftrightarrow z_*^{1/k} < r$, and verified three-decimal lower bounds for
   $k = 1, \dots, 7$.

## Main declarations

- `Papers.arxiv_2512_18848.a2HyperbolicAlpha`, `Papers.arxiv_2512_18848.a2HyperbolicAlpha_pos`,
  `Papers.arxiv_2512_18848.exp_a2HyperbolicAlpha_eq`,
  `Papers.arxiv_2512_18848.existsUnique_pos_hyperbolic_eq`,
  `Papers.arxiv_2512_18848.a2Cosine_a2HyperbolicAlpha`,
  `Papers.arxiv_2512_18848.two_mul_div_three_sub_eq_inv_exp`,
  `Papers.arxiv_2512_18848.a2AsymptoticFactor`,
  `Papers.arxiv_2512_18848.a2AsymptoticFactor_eq_exp_neg`,
  `Papers.arxiv_2512_18848.a2AsymptoticFactor_pos`,
  `Papers.arxiv_2512_18848.a2AsymptoticFactor_lt_self`,
  `Papers.arxiv_2512_18848.strictMonoOn_a2AsymptoticFactor`.
- `Papers.arxiv_2512_18848.a2AsymptoticCoeffA`, `Papers.arxiv_2512_18848.a2AsymptoticCoeffB`,
  `Papers.arxiv_2512_18848.a2AsymptoticCoeffC`,
  `Papers.arxiv_2512_18848.tendsto_three_mul_chebyshevA2_div_mul_chebyshevA2_add_one`,
  `Papers.arxiv_2512_18848.tendsto_neg_three_mul_chebyshevA2_div_mul_chebyshevA2_add_two`,
  `Papers.arxiv_2512_18848.tendsto_chebyshevA2_div_chebyshevA2_add_three`.
- `Papers.arxiv_2512_18848.a2AsymptoticCubic`,
  `Papers.arxiv_2512_18848.isRoot_a2AsymptoticCubic_iff`,
  `Papers.arxiv_2512_18848.forall_isRoot_a2AsymptoticCubic_norm_eq_iff`,
  `Papers.arxiv_2512_18848.isRoot_a2AsymptoticCubic_self`.
- `Papers.arxiv_2512_18848.stack3`, `Papers.arxiv_2512_18848.a2AsymptoticCompanion`,
  `Papers.arxiv_2512_18848.a2AsymptoticCompanion_mulVec_stack3`,
  `Papers.arxiv_2512_18848.mem_spectrum_a2AsymptoticCompanion_iff`,
  `Papers.arxiv_2512_18848.norm_eq_a2AsymptoticFactor_of_mem_spectrum_a2AsymptoticCompanion`,
  `Papers.arxiv_2512_18848.spectralRadius_a2AsymptoticCompanion`,
  `Papers.arxiv_2512_18848.spectralRadius_a2AsymptoticCompanion_conjTranspose`.
- `Papers.arxiv_2512_18848.practicalityCubic`,
  `Papers.arxiv_2512_18848.existsUnique_isRoot_practicalityCubic`,
  `Papers.arxiv_2512_18848.a2PracticalThreshold`,
  `Papers.arxiv_2512_18848.isRoot_a2PracticalThreshold`,
  `Papers.arxiv_2512_18848.eq_a2PracticalThreshold_iff_isRoot`,
  `Papers.arxiv_2512_18848.a2PracticalThreshold_bounds`,
  `Papers.arxiv_2512_18848.a2AsymptoticFactor_eq_sq_iff`,
  `Papers.arxiv_2512_18848.a2AsymptoticFactor_lt_sq_iff`,
  `Papers.arxiv_2512_18848.sq_lt_a2AsymptoticFactor_iff`,
  `Papers.arxiv_2512_18848.a2AsymptoticFactor_pow_lt_sq_iff`,
  `Papers.arxiv_2512_18848.a2PracticalThreshold_table_bounds`,
  `Papers.arxiv_2512_18848.a2AsymptoticFactor_eighty_one_div_hundred_bounds`.

## Source correspondence

- `chebydisc.tex` (`arXiv:2512.18848v1`):
  - Section 3.1 (, lines 303–327):
    `Papers.arxiv_2512_18848.a2AsymptoticCoeffA`,
    `Papers.arxiv_2512_18848.a2AsymptoticCoeffB`,
    `Papers.arxiv_2512_18848.a2AsymptoticCoeffC`,
    `Papers.arxiv_2512_18848.tendsto_three_mul_chebyshevA2_div_mul_chebyshevA2_add_one`,
    `Papers.arxiv_2512_18848.tendsto_neg_three_mul_chebyshevA2_div_mul_chebyshevA2_add_two`,
    `Papers.arxiv_2512_18848.tendsto_chebyshevA2_div_chebyshevA2_add_three`,
    `Papers.arxiv_2512_18848.a2AsymptoticCubic`,
    `Papers.arxiv_2512_18848.isRoot_a2AsymptoticCubic_iff`,
    `Papers.arxiv_2512_18848.forall_isRoot_a2AsymptoticCubic_norm_eq_iff`,
    `Papers.arxiv_2512_18848.isRoot_a2AsymptoticCubic_self`,
    `Papers.arxiv_2512_18848.stack3`, `Papers.arxiv_2512_18848.a2AsymptoticCompanion`,
    `Papers.arxiv_2512_18848.a2AsymptoticCompanion_mulVec_stack3`,
    `Papers.arxiv_2512_18848.mem_spectrum_a2AsymptoticCompanion_iff`,
    `Papers.arxiv_2512_18848.norm_eq_a2AsymptoticFactor_of_mem_spectrum_a2AsymptoticCompanion`,
    `Papers.arxiv_2512_18848.spectralRadius_a2AsymptoticCompanion`,
    `Papers.arxiv_2512_18848.spectralRadius_a2AsymptoticCompanion_conjTranspose`,
    `Papers.arxiv_2512_18848.a2AsymptoticFactor_eighty_one_div_hundred_bounds`.
  - Section 4.1 (, lines 360–368):
    `Papers.arxiv_2512_18848.a2HyperbolicAlpha`,
    `Papers.arxiv_2512_18848.a2HyperbolicAlpha_pos`,
    `Papers.arxiv_2512_18848.exp_a2HyperbolicAlpha_eq`,
    `Papers.arxiv_2512_18848.existsUnique_pos_hyperbolic_eq`,
    `Papers.arxiv_2512_18848.a2Cosine_a2HyperbolicAlpha`,
    `Papers.arxiv_2512_18848.two_mul_div_three_sub_eq_inv_exp`,
    `Papers.arxiv_2512_18848.a2AsymptoticFactor`,
    `Papers.arxiv_2512_18848.a2AsymptoticFactor_eq_exp_neg`,
    `Papers.arxiv_2512_18848.a2AsymptoticFactor_pos`,
    `Papers.arxiv_2512_18848.a2AsymptoticFactor_lt_self`,
    `Papers.arxiv_2512_18848.strictMonoOn_a2AsymptoticFactor`.
  - Section 4.1 (, lines 369–388):
    `Papers.arxiv_2512_18848.practicalityCubic`,
    `Papers.arxiv_2512_18848.existsUnique_isRoot_practicalityCubic`,
    `Papers.arxiv_2512_18848.a2PracticalThreshold`,
    `Papers.arxiv_2512_18848.isRoot_a2PracticalThreshold`,
    `Papers.arxiv_2512_18848.eq_a2PracticalThreshold_iff_isRoot`,
    `Papers.arxiv_2512_18848.a2PracticalThreshold_bounds`,
    `Papers.arxiv_2512_18848.a2AsymptoticFactor_eq_sq_iff`,
    `Papers.arxiv_2512_18848.a2AsymptoticFactor_lt_sq_iff`,
    `Papers.arxiv_2512_18848.sq_lt_a2AsymptoticFactor_iff`,
    `Papers.arxiv_2512_18848.a2AsymptoticFactor_pow_lt_sq_iff`,
    `Papers.arxiv_2512_18848.a2PracticalThreshold_table_bounds`.

## Formalization Notes

- Formalization notes on `arXiv:2512.18848v1`:
  - In Section 3.1 (lines 322–326), the roots $\mu$ of  satisfy
    $\|\mu\| = g(r) = e^{-\alpha}$ for all roots if and only if $\lambda / r \in \Delta$
    (`Papers.arxiv_2512_18848.forall_isRoot_a2AsymptoticCubic_norm_eq_iff`). Without the deltoid
    scaling hypothesis $\lambda / r \in \Delta$, an eigenvalue with $|\lambda| \le r$ can produce a
    root of  with modulus strictly greater than $g(r)$.
  - In Section 4.1 (line 366), the expression `2\lambda_1/(3-\lambda_1) )` contains an extra
    closing parenthesis.
  - In Section 4.1 (line 379), `\sqrt[k]{0.329}` is a digit transposition for
    `\sqrt[k]{0.392}` (more precisely $z_*^{1/k}$ where $z_* \approx 0.39264678$ is the unique
    real root of $z^3 + z^2 + 2z - 1 = 0$, whose three-decimal truncations match all seven entries
    of ).
-/

public section

namespace Papers.arxiv_2512_18848

open Filter
open scoped NNReal ENNReal Topology

/-! ### Hyperbolic parameter and asymptotic convergence factor -/

/-- The positive hyperbolic parameter
$\alpha(r) = \log((3/r - 1 + \sqrt{(3/r - 1)^2 - 4}) / 2)$ solving
$(e^\alpha + e^{-\alpha} + 1) / 3 = 1 / r$ for $r \in (0, 1)$. -/
noncomputable def a2HyperbolicAlpha (r : ℝ) : ℝ :=
  Real.log ((3 / r - 1 + Real.sqrt ((3 / r - 1) ^ 2 - 4)) / 2)

/-- Definitional formula for `Papers.arxiv_2512_18848.a2HyperbolicAlpha`. -/
theorem a2HyperbolicAlpha_def (r : ℝ) :
    a2HyperbolicAlpha r = Real.log ((3 / r - 1 + Real.sqrt ((3 / r - 1) ^ 2 - 4)) / 2) := by
  rfl

private lemma one_lt_a2HyperbolicArg {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    1 < (3 / r - 1 + Real.sqrt ((3 / r - 1) ^ 2 - 4)) / 2 := by
  have h3r : 3 < 3 / r := (lt_div_iff₀ hr₀).mpr (by linarith)
  have hs : 2 < 3 / r - 1 := by linarith
  have hsq : 0 < (3 / r - 1) ^ 2 - 4 := by nlinarith
  have hsqrt : 0 < Real.sqrt ((3 / r - 1) ^ 2 - 4) := Real.sqrt_pos.mpr hsq
  linarith

/-- For $0 < r < 1$, `Papers.arxiv_2512_18848.a2HyperbolicAlpha r` is strictly positive. -/
theorem a2HyperbolicAlpha_pos {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    0 < a2HyperbolicAlpha r := by
  rw [a2HyperbolicAlpha_def]
  exact Real.log_pos (one_lt_a2HyperbolicArg hr₀ hr₁)

/-- For $0 < r < 1$, $\alpha = \mathrm{a2HyperbolicAlpha}(r)$ satisfies
$(e^\alpha + e^{-\alpha} + 1) / 3 = 1 / r$. -/
theorem exp_a2HyperbolicAlpha_eq {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    (Real.exp (a2HyperbolicAlpha r) + Real.exp (-a2HyperbolicAlpha r) + 1) / 3 = 1 / r := by
  set s : ℝ := 3 / r - 1
  set d : ℝ := Real.sqrt (s ^ 2 - 4)
  set t : ℝ := (s + d) / 2
  have h3r : 3 < 3 / r := (lt_div_iff₀ hr₀).mpr (by linarith)
  have hs : 2 < s := by dsimp [s]; linarith
  have hsq : 0 ≤ s ^ 2 - 4 := by nlinarith
  have ht1 : 1 < t := one_lt_a2HyperbolicArg hr₀ hr₁
  have ht0 : 0 < t := zero_lt_one.trans ht1
  have hd2 : d ^ 2 = s ^ 2 - 4 := Real.sq_sqrt hsq
  have hmul : (s + d) * (s - d) = 4 := by linear_combination -hd2
  have ht_exp : Real.exp (a2HyperbolicAlpha r) = t := by
    rw [a2HyperbolicAlpha_def]
    exact Real.exp_log ht0
  have ht_neg_exp : Real.exp (-a2HyperbolicAlpha r) = (s - d) / 2 := by
    rw [Real.exp_neg, ht_exp]
    dsimp [t]
    have hd_nn : 0 ≤ d := Real.sqrt_nonneg _
    have hsd : s + d ≠ 0 := by linarith
    field_simp [hsd]
    linarith
  rw [ht_exp, ht_neg_exp]
  dsimp [t, s]
  ring

/-- For $0 < r < 1$, there exists a unique positive real $\alpha$ satisfying
$(e^\alpha + e^{-\alpha} + 1) / 3 = 1 / r$. -/
theorem existsUnique_pos_hyperbolic_eq {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    ∃! α : ℝ, 0 < α ∧ (Real.exp α + Real.exp (-α) + 1) / 3 = 1 / r := by
  refine ⟨a2HyperbolicAlpha r,
    ⟨a2HyperbolicAlpha_pos hr₀ hr₁, exp_a2HyperbolicAlpha_eq hr₀ hr₁⟩, ?_⟩
  rintro α ⟨hα_pos, hα_eq⟩
  have heq : Real.exp α + Real.exp (-α) =
      Real.exp (a2HyperbolicAlpha r) + Real.exp (-a2HyperbolicAlpha r) := by
    linarith [exp_a2HyperbolicAlpha_eq hr₀ hr₁]
  set u : ℝ := Real.exp α
  set v : ℝ := Real.exp (a2HyperbolicAlpha r)
  have hu1 : 1 < u := Real.one_lt_exp_iff.mpr hα_pos
  have hv1 : 1 < v := Real.one_lt_exp_iff.mpr (a2HyperbolicAlpha_pos hr₀ hr₁)
  have hu0 : u ≠ 0 := (zero_lt_one.trans hu1).ne'
  have hv0 : v ≠ 0 := (zero_lt_one.trans hv1).ne'
  rw [Real.exp_neg, Real.exp_neg] at heq
  change u + u⁻¹ = v + v⁻¹ at heq
  have hprod : (u - v) * (u * v - 1) = 0 := by
    field_simp [hu0, hv0] at heq
    linear_combination heq
  have huv1 : u * v - 1 ≠ 0 := by nlinarith
  have huv : u = v := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right huv1)
  exact Real.exp_injective huv

/-- Trigonometric-hyperbolic identity for $0 < r < 1$:
$2r / (3 - r) = 2 / (e^{\alpha(r)} + e^{-\alpha(r)})$. -/
theorem two_mul_div_three_sub_eq_inv_exp {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    2 * r / (3 - r) =
      2 / (Real.exp (a2HyperbolicAlpha r) + Real.exp (-a2HyperbolicAlpha r)) := by
  have hexp : Real.exp (a2HyperbolicAlpha r) + Real.exp (-a2HyperbolicAlpha r) = 3 / r - 1 := by
    have h := exp_a2HyperbolicAlpha_eq hr₀ hr₁
    linarith [show 3 * (1 / r) = 3 / r by ring]
  have h3r : 3 - r ≠ 0 := by linarith
  have hr : r ≠ 0 := hr₀.ne'
  rw [hexp]
  field_simp [h3r, hr]

/-- Closed-form asymptotic convergence factor
$g(r) = (1 - \sqrt{1 - (2r/(3-r))^2}) / (2r/(3-r))$. -/
noncomputable def a2AsymptoticFactor (r : ℝ) : ℝ :=
  (1 - Real.sqrt (1 - (2 * r / (3 - r)) ^ 2)) / (2 * r / (3 - r))

/-- Definitional formula for `Papers.arxiv_2512_18848.a2AsymptoticFactor`. -/
theorem a2AsymptoticFactor_def (r : ℝ) :
    a2AsymptoticFactor r =
      (1 - Real.sqrt (1 - (2 * r / (3 - r)) ^ 2)) / (2 * r / (3 - r)) := by
  rfl

/-- For $0 < r < 1$, the closed-form asymptotic convergence factor satisfies
$g(r) = e^{-\alpha(r)}$. -/
theorem a2AsymptoticFactor_eq_exp_neg {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    a2AsymptoticFactor r = Real.exp (-a2HyperbolicAlpha r) := by
  set r' : ℝ := 2 * r / (3 - r)
  have h3r : 0 < 3 - r := by linarith
  have hr'₀ : 0 < r' := div_pos (by linarith) h3r
  have hr'₁ : r' < 1 := (div_lt_one h3r).mpr (by linarith)
  have hα : 0 < a2HyperbolicAlpha r := a2HyperbolicAlpha_pos hr₀ hr₁
  have hcosh : 1 / r' = Real.cosh (a2HyperbolicAlpha r) := by
    rw [Real.cosh_eq]
    have hinv := two_mul_div_three_sub_eq_inv_exp hr₀ hr₁
    change r' = 2 / (Real.exp (a2HyperbolicAlpha r) + Real.exp (-a2HyperbolicAlpha r)) at hinv
    have hpos : 0 < Real.exp (a2HyperbolicAlpha r) + Real.exp (-a2HyperbolicAlpha r) := by
      positivity
    rw [hinv]
    field_simp [hpos.ne']
  rw [a2AsymptoticFactor_def]
  exact classicalChebyshevFactor_eq_exp_neg hr'₀ hr'₁ hα hcosh

/-- For $0 < r < 1$, `Papers.arxiv_2512_18848.a2AsymptoticFactor r` is strictly positive. -/
theorem a2AsymptoticFactor_pos {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    0 < a2AsymptoticFactor r := by
  rw [a2AsymptoticFactor_eq_exp_neg hr₀ hr₁]
  exact Real.exp_pos _

/-- For $0 < r < 1$, `Papers.arxiv_2512_18848.a2AsymptoticFactor r` is strictly less than $1$. -/
theorem a2AsymptoticFactor_lt_one {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    a2AsymptoticFactor r < 1 := by
  rw [a2AsymptoticFactor_eq_exp_neg hr₀ hr₁]
  exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (a2HyperbolicAlpha_pos hr₀ hr₁))

private lemma a2AsymptoticFactor_add_inv_eq {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    (a2AsymptoticFactor r + (a2AsymptoticFactor r)⁻¹ + 1) / 3 = 1 / r := by
  rw [a2AsymptoticFactor_eq_exp_neg hr₀ hr₁, Real.exp_neg, inv_inv]
  have h := exp_a2HyperbolicAlpha_eq hr₀ hr₁
  rw [Real.exp_neg] at h
  linarith

/-- For $0 < r < 1$, the generalized Chebyshev asymptotic factor improves on the basic
stationary factor: $g(r) < r$. -/
theorem a2AsymptoticFactor_lt_self {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    a2AsymptoticFactor r < r := by
  set t : ℝ := a2AsymptoticFactor r
  have ht₀ : 0 < t := a2AsymptoticFactor_pos hr₀ hr₁
  have ht₁ : t < 1 := a2AsymptoticFactor_lt_one hr₀ hr₁
  have heq : (t + t⁻¹ + 1) / 3 = 1 / r := a2AsymptoticFactor_add_inv_eq hr₀ hr₁
  have hmul : r * (t ^ 2 + t + 1) = 3 * t := by
    have h1 : t * (t + t⁻¹ + 1) = t ^ 2 + t + 1 := by
      field_simp [ht₀.ne']
      ring
    have h2 : r * (t + t⁻¹ + 1) = 3 := by
      field_simp [hr₀.ne'] at heq ⊢
      linarith
    calc
      r * (t ^ 2 + t + 1) = r * (t * (t + t⁻¹ + 1)) := by rw [h1]
      _ = t * (r * (t + t⁻¹ + 1)) := by ring
      _ = 3 * t := by rw [h2]; ring
  have hpos : 0 < t ^ 2 + t + 1 := by positivity
  have hlt : t * (t ^ 2 + t + 1) < 3 * t := by
    have hfac : t * (t ^ 2 + t + 1) - 3 * t = t * (t - 1) * (t + 2) := by ring
    have hneg : t * (t - 1) * (t + 2) < 0 := by
      nlinarith
    linarith
  nlinarith

/-- On $(0, 1)$, `Papers.arxiv_2512_18848.a2AsymptoticFactor` is strictly increasing. -/
theorem strictMonoOn_a2AsymptoticFactor : StrictMonoOn a2AsymptoticFactor (Set.Ioo 0 1) := by
  intro r₁ hr₁ r₂ hr₂ hr₁₂
  set t₁ : ℝ := a2AsymptoticFactor r₁
  set t₂ : ℝ := a2AsymptoticFactor r₂
  have ht₁₀ : 0 < t₁ := a2AsymptoticFactor_pos hr₁.1 hr₁.2
  have ht₁₁ : t₁ < 1 := a2AsymptoticFactor_lt_one hr₁.1 hr₁.2
  have ht₂₀ : 0 < t₂ := a2AsymptoticFactor_pos hr₂.1 hr₂.2
  have ht₂₁ : t₂ < 1 := a2AsymptoticFactor_lt_one hr₂.1 hr₂.2
  have hdiv : 1 / r₂ < 1 / r₁ := one_div_lt_one_div_of_lt hr₁.1 hr₁₂
  have hsum : t₂ + t₂⁻¹ < t₁ + t₁⁻¹ := by
    linarith [a2AsymptoticFactor_add_inv_eq hr₁.1 hr₁.2,
      a2AsymptoticFactor_add_inv_eq hr₂.1 hr₂.2]
  have hdiff : 0 < (t₂ - t₁) * (1 - t₁ * t₂) / (t₁ * t₂) := by
    have heq : (t₁ + t₁⁻¹) - (t₂ + t₂⁻¹) = (t₂ - t₁) * (1 - t₁ * t₂) / (t₁ * t₂) := by
      field_simp [ht₁₀.ne', ht₂₀.ne']
      ring
    linarith
  have hden : 0 < t₁ * t₂ := mul_pos ht₁₀ ht₂₀
  have hfac : 0 < 1 - t₁ * t₂ := by nlinarith
  have hnum : 0 < (t₂ - t₁) * (1 - t₁ * t₂) := (div_pos_iff_of_pos_right hden).mp hdiff
  have hsub : 0 < t₂ - t₁ := (mul_pos_iff_of_pos_right hfac).mp hnum
  linarith

/-! ### Asymptotic companion coefficients -/

/-- Limiting coefficient $a(\alpha) = 1 + e^{-\alpha} + e^{-2\alpha}$ of the asymptotic $A_2$
Chebyshev three-term recurrence. -/
noncomputable def a2AsymptoticCoeffA (α : ℝ) : ℝ :=
  1 + Real.exp (-α) + Real.exp (-2 * α)

/-- Definitional formula for `Papers.arxiv_2512_18848.a2AsymptoticCoeffA`. -/
theorem a2AsymptoticCoeffA_def (α : ℝ) :
    a2AsymptoticCoeffA α = 1 + Real.exp (-α) + Real.exp (-2 * α) := by
  rfl

/-- Limiting coefficient $b(\alpha) = -(e^{-\alpha} + e^{-2\alpha} + e^{-3\alpha})$ of the
asymptotic $A_2$ Chebyshev three-term recurrence. -/
noncomputable def a2AsymptoticCoeffB (α : ℝ) : ℝ :=
  -(Real.exp (-α) + Real.exp (-2 * α) + Real.exp (-3 * α))

/-- Definitional formula for `Papers.arxiv_2512_18848.a2AsymptoticCoeffB`. -/
theorem a2AsymptoticCoeffB_def (α : ℝ) :
    a2AsymptoticCoeffB α = -(Real.exp (-α) + Real.exp (-2 * α) + Real.exp (-3 * α)) := by
  rfl

/-- Limiting coefficient $c(\alpha) = e^{-3\alpha}$ of the asymptotic $A_2$ Chebyshev three-term
recurrence. -/
noncomputable def a2AsymptoticCoeffC (α : ℝ) : ℝ :=
  Real.exp (-3 * α)

/-- Definitional formula for `Papers.arxiv_2512_18848.a2AsymptoticCoeffC`. -/
theorem a2AsymptoticCoeffC_def (α : ℝ) :
    a2AsymptoticCoeffC α = Real.exp (-3 * α) := by
  rfl

section ComplexSection

open Complex

/-! ### Normalized $A_2$ invariant and asymptotic step-weight limits -/

/-- For $0 < r < 1$, evaluating `Complex.a2Cosine` at the imaginary diagonal
$(\alpha(r)/(2\pi i), \alpha(r)/(2\pi i))$ returns $1 / r$. -/
theorem a2Cosine_a2HyperbolicAlpha {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    a2Cosine
        ((a2HyperbolicAlpha r : ℂ) / (2 * Real.pi * I),
          (a2HyperbolicAlpha r : ℂ) / (2 * Real.pi * I)) =
      ((1 / r : ℝ) : ℂ) := by
  rw [a2Cosine_hyperbolic, ← ofReal_ofNat, ← ofReal_div,
    exp_a2HyperbolicAlpha_eq hr₀ hr₁]

private lemma chebyshevA2_one_div_eq {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) (m : ℕ) :
    chebyshevA2 m ((1 / r : ℝ) : ℂ) =
      (((Real.exp (m * a2HyperbolicAlpha r) *
          (1 + (Real.exp (-a2HyperbolicAlpha r)) ^ m +
            (Real.exp (-a2HyperbolicAlpha r)) ^ (2 * m))) / 3 : ℝ) : ℂ) := by
  set α : ℝ := a2HyperbolicAlpha r
  have h1r : ((1 / r : ℝ) : ℂ) = ((Real.exp α + Real.exp (-α) + 1 : ℝ) : ℂ) / 3 := by
    rw [← exp_a2HyperbolicAlpha_eq hr₀ hr₁]
    push_cast
    rfl
  rw [h1r, chebyshevA2_hyperbolic m α]
  have hfac : Real.exp (m * α) + Real.exp (-(m * α)) + 1 =
      Real.exp (m * α) * (1 + (Real.exp (-α)) ^ m + (Real.exp (-α)) ^ (2 * m)) := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_add, mul_add, mul_one, ← Real.exp_add,
      ← Real.exp_add]
    have h1 : (m : ℝ) * α + (m : ℝ) * (-α) = 0 := by ring
    have h2 : (m : ℝ) * α + ((2 * m : ℕ) : ℝ) * (-α) = -(m * α) := by push_cast; ring
    rw [h1, Real.exp_zero, h2]
    ring
  rw [hfac]
  push_cast
  rfl

private lemma tendsto_one_add_exp_neg_pow {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    Tendsto
      (fun m : ℕ ↦ 1 + (Real.exp (-a2HyperbolicAlpha r)) ^ m +
        (Real.exp (-a2HyperbolicAlpha r)) ^ (2 * m))
      atTop (nhds 1) := by
  set u : ℝ := Real.exp (-a2HyperbolicAlpha r)
  have hu0 : 0 ≤ u := (Real.exp_pos _).le
  have hu1 : u < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (a2HyperbolicAlpha_pos hr₀ hr₁))
  have h1 : Tendsto (fun m : ℕ ↦ u ^ m) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hu0 hu1
  have h2 : Tendsto (fun m : ℕ ↦ u ^ (2 * m)) atTop (nhds 0) := by
    have h2m : ∀ m : ℕ, u ^ (2 * m) = (u ^ 2) ^ m := fun m ↦ by rw [← pow_mul]
    simp_rw [h2m]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg u) (by nlinarith)
  simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add h1).add h2

private lemma chebyshevA2_ratio_tendsto_real {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) (k : ℕ) :
    Tendsto
      (fun m : ℕ ↦
        (Real.exp (m * a2HyperbolicAlpha r) *
          (1 + (Real.exp (-a2HyperbolicAlpha r)) ^ m +
            (Real.exp (-a2HyperbolicAlpha r)) ^ (2 * m))) /
        (Real.exp (((m + k : ℕ) : ℝ) * a2HyperbolicAlpha r) *
          (1 + (Real.exp (-a2HyperbolicAlpha r)) ^ (m + k) +
            (Real.exp (-a2HyperbolicAlpha r)) ^ (2 * (m + k)))))
      atTop (nhds (Real.exp (-(k * a2HyperbolicAlpha r)))) := by
  set α : ℝ := a2HyperbolicAlpha r
  let g : ℕ → ℝ := fun m ↦
    1 + (Real.exp (-α)) ^ m + (Real.exp (-α)) ^ (2 * m)
  have hg : Tendsto g atTop (nhds 1) := tendsto_one_add_exp_neg_pow hr₀ hr₁
  have hg_shift : Tendsto (fun m : ℕ ↦ g (m + k)) atTop (nhds 1) :=
    hg.comp (tendsto_add_atTop_nat k)
  have hdiv : Tendsto (fun m : ℕ ↦ g m / g (m + k)) atTop (nhds (1 / 1)) :=
    hg.div hg_shift one_ne_zero
  rw [div_one] at hdiv
  have hconst := (tendsto_const_nhds (x := Real.exp (-(k * α)))).mul hdiv
  rw [mul_one] at hconst
  refine hconst.congr fun m ↦ ?_
  have hexp_eq : Real.exp (m * α) / Real.exp (((m + k : ℕ) : ℝ) * α) = Real.exp (-(k * α)) := by
    rw [← Real.exp_sub]
    congr 1
    push_cast
    ring
  dsimp [g]
  calc
    Real.exp (-(k * α)) *
        ((1 + Real.exp (-α) ^ m + Real.exp (-α) ^ (2 * m)) /
          (1 + Real.exp (-α) ^ (m + k) + Real.exp (-α) ^ (2 * (m + k))))
      = (Real.exp (m * α) / Real.exp (((m + k : ℕ) : ℝ) * α)) *
          ((1 + Real.exp (-α) ^ m + Real.exp (-α) ^ (2 * m)) /
            (1 + Real.exp (-α) ^ (m + k) + Real.exp (-α) ^ (2 * (m + k)))) := by rw [hexp_eq]
    _ = (Real.exp (m * α) * (1 + Real.exp (-α) ^ m + Real.exp (-α) ^ (2 * m))) /
          (Real.exp (((m + k : ℕ) : ℝ) * α) *
            (1 + Real.exp (-α) ^ (m + k) + Real.exp (-α) ^ (2 * (m + k)))) := by
          rw [div_mul_div_comm]

private lemma three_mul_div_three_eq (r a b : ℝ) (hr : r ≠ 0) :
    3 * ((a / 3 : ℝ) : ℂ) / ((r : ℂ) * ((b / 3 : ℝ) : ℂ)) = (((3 / r) * (a / b) : ℝ) : ℂ) := by
  by_cases hb : b = 0
  · simp [hb]
  · have hrc : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr
    have hbc : (b : ℂ) ≠ 0 := ofReal_ne_zero.mpr hb
    simp only [ofReal_div, ofReal_mul, ofReal_ofNat]
    field_simp [hrc, hbc]

private lemma div_three_div_div_three (a b : ℝ) :
    ((a / 3 : ℝ) : ℂ) / ((b / 3 : ℝ) : ℂ) = ((a / b : ℝ) : ℂ) := by
  simp only [ofReal_div, ofReal_ofNat]
  exact div_div_div_cancel_right₀ (by norm_num : (3 : ℂ) ≠ 0) (a : ℂ) (b : ℂ)

/-- Asymptotic limit of the first semi-iterative step coefficient:
$3 f_m(1 / r) / (r f_{m+1}(1 / r)) \to 1 + e^{-\alpha(r)} + e^{-2\alpha(r)}$. -/
theorem tendsto_three_mul_chebyshevA2_div_mul_chebyshevA2_add_one
    {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    Tendsto
      (fun m : ℕ ↦
        3 * chebyshevA2 m ((1 / r : ℝ) : ℂ) /
          ((r : ℂ) * chebyshevA2 (m + 1) ((1 / r : ℝ) : ℂ)))
      atTop (nhds (a2AsymptoticCoeffA (a2HyperbolicAlpha r) : ℂ)) := by
  set α : ℝ := a2HyperbolicAlpha r
  have hsum : 3 / r = Real.exp α + Real.exp (-α) + 1 := by
    have h := exp_a2HyperbolicAlpha_eq hr₀ hr₁
    linarith [show 3 * (1 / r) = 3 / r by ring]
  have h3r : (3 : ℝ) / r = Real.exp α * a2AsymptoticCoeffA α := by
    rw [a2AsymptoticCoeffA_def, hsum, mul_add, mul_add, mul_one, ← Real.exp_add,
      ← Real.exp_add]
    have h1 : α + -α = 0 := by ring
    have h2 : α + -2 * α = -α := by ring
    rw [h1, Real.exp_zero, h2]
    ring
  have hlim : (3 / r) * Real.exp (-((1 : ℕ) * α)) = a2AsymptoticCoeffA α := by
    rw [h3r, Nat.cast_one, one_mul, mul_assoc, mul_comm (a2AsymptoticCoeffA α), ← mul_assoc,
      ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have hreal := (tendsto_const_nhds (x := (3 / r : ℝ))).mul
    (chebyshevA2_ratio_tendsto_real hr₀ hr₁ 1)
  rw [hlim] at hreal
  have hcx : Tendsto
      (fun m : ℕ ↦
        (((3 / r) *
          ((Real.exp (m * α) * (1 + (Real.exp (-α)) ^ m + (Real.exp (-α)) ^ (2 * m))) /
            (Real.exp (((m + 1 : ℕ) : ℝ) * α) *
              (1 + (Real.exp (-α)) ^ (m + 1) + (Real.exp (-α)) ^ (2 * (m + 1))))) : ℝ) : ℂ))
      atTop (nhds (a2AsymptoticCoeffA α : ℂ)) :=
    (continuous_ofReal.continuousAt.tendsto).comp hreal
  refine hcx.congr fun m ↦ ?_
  rw [chebyshevA2_one_div_eq hr₀ hr₁ m, chebyshevA2_one_div_eq hr₀ hr₁ (m + 1),
    three_mul_div_three_eq r _ _ hr₀.ne']

/-- Asymptotic limit of the second semi-iterative step coefficient:
$-(3 f_m(1 / r) / (r f_{m+2}(1 / r))) \to -(e^{-\alpha(r)} + e^{-2\alpha(r)} + e^{-3\alpha(r)})$. -/
theorem tendsto_neg_three_mul_chebyshevA2_div_mul_chebyshevA2_add_two
    {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    Tendsto
      (fun m : ℕ ↦
        -(3 * chebyshevA2 m ((1 / r : ℝ) : ℂ) /
          ((r : ℂ) * chebyshevA2 (m + 2) ((1 / r : ℝ) : ℂ))))
      atTop (nhds (a2AsymptoticCoeffB (a2HyperbolicAlpha r) : ℂ)) := by
  set α : ℝ := a2HyperbolicAlpha r
  have hsum : 3 / r = Real.exp α + Real.exp (-α) + 1 := by
    have h := exp_a2HyperbolicAlpha_eq hr₀ hr₁
    linarith [show 3 * (1 / r) = 3 / r by ring]
  have h3r : -(3 / r) = -(Real.exp α * (1 + Real.exp (-α) + Real.exp (-2 * α))) := by
    have hexp : Real.exp α * (1 + Real.exp (-α) + Real.exp (-2 * α)) =
        Real.exp α + 1 + Real.exp (-α) := by
      rw [mul_add, mul_add, mul_one, ← Real.exp_add, ← Real.exp_add]
      have h1 : α + -α = 0 := by ring
      have h2 : α + -2 * α = -α := by ring
      rw [h1, Real.exp_zero, h2]
    linarith
  have hlim : -(3 / r) * Real.exp (-((2 : ℕ) * α)) = a2AsymptoticCoeffB α := by
    rw [h3r, a2AsymptoticCoeffB_def]
    calc
      -(Real.exp α * (1 + Real.exp (-α) + Real.exp (-2 * α))) * Real.exp (-((2 : ℕ) * α))
        = -((Real.exp α * Real.exp (-(2 * α))) * (1 + Real.exp (-α) + Real.exp (-2 * α))) := by
          push_cast; ring
      _ = -(Real.exp (-α) * (1 + Real.exp (-α) + Real.exp (-2 * α))) := by
          rw [← Real.exp_add]; congr 3; ring
      _ = -(Real.exp (-α) + Real.exp (-α) * Real.exp (-α) +
            Real.exp (-α) * Real.exp (-2 * α)) := by ring
      _ = -(Real.exp (-α) + Real.exp (-2 * α) + Real.exp (-3 * α)) := by
          rw [← Real.exp_add, ← Real.exp_add,
            show (-α + -α : ℝ) = -2 * α by ring, show (-α + -2 * α : ℝ) = -3 * α by ring]
  have hreal := (tendsto_const_nhds (x := -(3 / r : ℝ))).mul
    (chebyshevA2_ratio_tendsto_real hr₀ hr₁ 2)
  rw [hlim] at hreal
  have hcx : Tendsto
      (fun m : ℕ ↦
        (((-(3 / r)) *
          ((Real.exp (m * α) * (1 + (Real.exp (-α)) ^ m + (Real.exp (-α)) ^ (2 * m))) /
            (Real.exp (((m + 2 : ℕ) : ℝ) * α) *
              (1 + (Real.exp (-α)) ^ (m + 2) + (Real.exp (-α)) ^ (2 * (m + 2))))) : ℝ) : ℂ))
      atTop (nhds (a2AsymptoticCoeffB α : ℂ)) :=
    (continuous_ofReal.continuousAt.tendsto).comp hreal
  refine hcx.congr fun m ↦ ?_
  rw [chebyshevA2_one_div_eq hr₀ hr₁ m, chebyshevA2_one_div_eq hr₀ hr₁ (m + 2),
    three_mul_div_three_eq r _ _ hr₀.ne', ← ofReal_neg]
  congr 1
  ring

/-- Asymptotic limit of the third semi-iterative step coefficient:
$f_m(1 / r) / f_{m+3}(1 / r) \to e^{-3\alpha(r)}$. -/
theorem tendsto_chebyshevA2_div_chebyshevA2_add_three
    {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    Tendsto
      (fun m : ℕ ↦
        chebyshevA2 m ((1 / r : ℝ) : ℂ) / chebyshevA2 (m + 3) ((1 / r : ℝ) : ℂ))
      atTop (nhds (a2AsymptoticCoeffC (a2HyperbolicAlpha r) : ℂ)) := by
  set α : ℝ := a2HyperbolicAlpha r
  have hlim : Real.exp (-((3 : ℕ) * α)) = a2AsymptoticCoeffC α := by
    rw [a2AsymptoticCoeffC_def]
    push_cast
    congr 1
    ring
  have hreal := chebyshevA2_ratio_tendsto_real hr₀ hr₁ 3
  rw [hlim] at hreal
  have hcx : Tendsto
      (fun m : ℕ ↦
        (((Real.exp (m * α) * (1 + (Real.exp (-α)) ^ m + (Real.exp (-α)) ^ (2 * m))) /
          (Real.exp (((m + 3 : ℕ) : ℝ) * α) *
            (1 + (Real.exp (-α)) ^ (m + 3) + (Real.exp (-α)) ^ (2 * (m + 3)))) : ℝ) : ℂ))
      atTop (nhds (a2AsymptoticCoeffC α : ℂ)) :=
    (continuous_ofReal.continuousAt.tendsto).comp hreal
  refine hcx.congr fun m ↦ ?_
  rw [chebyshevA2_one_div_eq hr₀ hr₁ m, chebyshevA2_one_div_eq hr₀ hr₁ (m + 3),
    div_three_div_div_three]

end ComplexSection

section PolynomialSection

open Polynomial

/-! ### Asymptotic spectral cubic and practicality cubic -/

/-- Limiting cubic polynomial $\mu^3 - a(\alpha)\lambda\mu^2 - b(\alpha)\bar{\lambda}\mu -
c(\alpha)$ associated with the asymptotic $A_2$ block-companion matrix at rate parameter $r$. -/
noncomputable def a2AsymptoticCubic (r : ℝ) (lam : ℂ) : Polynomial ℂ :=
  X ^ 3 -
    C ((a2AsymptoticCoeffA (a2HyperbolicAlpha r) : ℂ) * lam) * X ^ 2 -
    C ((a2AsymptoticCoeffB (a2HyperbolicAlpha r) : ℂ) * star lam) * X -
    C (a2AsymptoticCoeffC (a2HyperbolicAlpha r) : ℂ)

/-- Definitional formula for `Papers.arxiv_2512_18848.a2AsymptoticCubic`. -/
theorem a2AsymptoticCubic_def (r : ℝ) (lam : ℂ) :
    a2AsymptoticCubic r lam =
      X ^ 3 -
        C ((a2AsymptoticCoeffA (a2HyperbolicAlpha r) : ℂ) * lam) * X ^ 2 -
        C ((a2AsymptoticCoeffB (a2HyperbolicAlpha r) : ℂ) * star lam) * X -
        C (a2AsymptoticCoeffC (a2HyperbolicAlpha r) : ℂ) := by
  rfl

@[simp, grind =] theorem eval_a2AsymptoticCubic (r : ℝ) (lam μ : ℂ) :
    (a2AsymptoticCubic r lam).eval μ =
      μ ^ 3 -
        (a2AsymptoticCoeffA (a2HyperbolicAlpha r) : ℂ) * lam * μ ^ 2 -
        (a2AsymptoticCoeffB (a2HyperbolicAlpha r) : ℂ) * star lam * μ -
        (a2AsymptoticCoeffC (a2HyperbolicAlpha r) : ℂ) := by
  simp [a2AsymptoticCubic_def]

/-- Exact rescaling identity relating roots of `Papers.arxiv_2512_18848.a2AsymptoticCubic r lam`
to roots of `Complex.steinerCubic (lam / r)` for $0 < r < 1$. -/
theorem isRoot_a2AsymptoticCubic_iff {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) (lam μ : ℂ) :
    (a2AsymptoticCubic r lam).IsRoot μ ↔
      (Complex.steinerCubic (lam / r)).IsRoot
        ((Real.exp (a2HyperbolicAlpha r) : ℂ) * μ) := by
  set α : ℝ := a2HyperbolicAlpha r
  have h3r : (3 : ℝ) / r = Real.exp α + Real.exp (-α) + 1 := by
    have h := exp_a2HyperbolicAlpha_eq hr₀ hr₁
    linarith [show 3 * (1 / r) = 3 / r by ring]
  have ha : Real.exp α * a2AsymptoticCoeffA α = 3 / r := by
    rw [a2AsymptoticCoeffA_def, h3r, mul_add, mul_add, mul_one, ← Real.exp_add,
      ← Real.exp_add]
    have h1 : α + -α = 0 := by ring
    have h2 : α + -2 * α = -α := by ring
    rw [h1, Real.exp_zero, h2]
    ring
  have hb : -(Real.exp (2 * α) * a2AsymptoticCoeffB α) = 3 / r := by
    rw [a2AsymptoticCoeffB_def, h3r]
    simp only [mul_neg, neg_neg, mul_add, ← Real.exp_add]
    have h1 : 2 * α + -α = α := by ring
    have h2 : 2 * α + -2 * α = 0 := by ring
    have h3 : 2 * α + -3 * α = -α := by ring
    rw [h1, h2, h3, Real.exp_zero]
    ring
  have hc : Real.exp (3 * α) * a2AsymptoticCoeffC α = 1 := by
    rw [a2AsymptoticCoeffC_def, ← Real.exp_add]
    have h0 : 3 * α + -3 * α = 0 := by ring
    rw [h0, Real.exp_zero]
  have ha3 : (Real.exp (3 * α) : ℂ) * (a2AsymptoticCoeffA α : ℂ) =
      ((3 / r : ℝ) : ℂ) * (Real.exp α : ℂ) ^ 2 := by
    have hreal : Real.exp (3 * α) * a2AsymptoticCoeffA α =
        (3 / r) * (Real.exp α) ^ 2 := by
      calc
        Real.exp (3 * α) * a2AsymptoticCoeffA α
          = Real.exp (2 * α) * (Real.exp α * a2AsymptoticCoeffA α) := by
            rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
        _ = Real.exp (2 * α) * (3 / r) := by rw [ha]
        _ = (3 / r) * (Real.exp α) ^ 2 := by
            rw [mul_comm, show (2 : ℝ) * α = α + α by ring, Real.exp_add, sq]
    exact_mod_cast hreal
  have hb3 : -((Real.exp (3 * α) : ℂ) * (a2AsymptoticCoeffB α : ℂ)) =
      ((3 / r : ℝ) : ℂ) * (Real.exp α : ℂ) := by
    have hreal : -(Real.exp (3 * α) * a2AsymptoticCoeffB α) = (3 / r) * Real.exp α := by
      calc
        -(Real.exp (3 * α) * a2AsymptoticCoeffB α)
          = Real.exp α * -(Real.exp (2 * α) * a2AsymptoticCoeffB α) := by
            rw [show (3 : ℝ) * α = α + 2 * α by ring, Real.exp_add]
            ring
        _ = (3 / r) * Real.exp α := by rw [hb, mul_comm]
    exact_mod_cast hreal
  have hc3 : (Real.exp (3 * α) : ℂ) * (a2AsymptoticCoeffC α : ℂ) = 1 := by
    exact_mod_cast hc
  have hexp3_pow : ((Real.exp (3 * α) : ℂ)) = (Real.exp α : ℂ) ^ 3 := by
    have hreal : Real.exp (3 * α) = (Real.exp α) ^ 3 := by
      rw [show (3 : ℝ) * α = (3 : ℕ) * α by norm_num, Real.exp_nat_mul]
    exact_mod_cast hreal
  have hstar_div : star (lam / (r : ℂ)) = star lam / (r : ℂ) := by
    rw [star_div₀, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
  have heval :
      (Complex.steinerCubic (lam / r)).eval ((Real.exp α : ℂ) * μ) =
        (Real.exp (3 * α) : ℂ) * (a2AsymptoticCubic r lam).eval μ := by
    rw [Complex.eval_steinerCubic, eval_a2AsymptoticCubic, hstar_div]
    calc
      ((Real.exp α : ℂ) * μ) ^ 3 - 3 * (lam / (r : ℂ)) * ((Real.exp α : ℂ) * μ) ^ 2 +
          3 * (star lam / (r : ℂ)) * ((Real.exp α : ℂ) * μ) - 1
        = (Real.exp α : ℂ) ^ 3 * μ ^ 3 -
            (((3 / r : ℝ) : ℂ) * (Real.exp α : ℂ) ^ 2) * lam * μ ^ 2 +
            (((3 / r : ℝ) : ℂ) * (Real.exp α : ℂ)) * star lam * μ - 1 := by
          simp only [Complex.ofReal_div, Complex.ofReal_ofNat]
          ring
      _ = (Real.exp (3 * α) : ℂ) * μ ^ 3 -
            ((Real.exp (3 * α) : ℂ) * (a2AsymptoticCoeffA α : ℂ)) * lam * μ ^ 2 -
            ((Real.exp (3 * α) : ℂ) * (a2AsymptoticCoeffB α : ℂ)) * star lam * μ -
            (Real.exp (3 * α) : ℂ) * (a2AsymptoticCoeffC α : ℂ) := by
          rw [← hexp3_pow, ← ha3, ← hb3, hc3]
          ring
      _ = (Real.exp (3 * α) : ℂ) *
            (μ ^ 3 - (a2AsymptoticCoeffA α : ℂ) * lam * μ ^ 2 -
              (a2AsymptoticCoeffB α : ℂ) * star lam * μ -
              (a2AsymptoticCoeffC α : ℂ)) := by ring
  have hne : (Real.exp (3 * α) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  rw [IsRoot.def, IsRoot.def, heval, mul_eq_zero, or_iff_right hne]

/-- Universal root-modulus characterization for `Papers.arxiv_2512_18848.a2AsymptoticCubic`:
for $0 < r < 1$, every complex root $\mu$ of `Papers.arxiv_2512_18848.a2AsymptoticCubic r lam`
has modulus equal to `Papers.arxiv_2512_18848.a2AsymptoticFactor r` if and only if
$\lambda / r \in \Delta$. -/
theorem forall_isRoot_a2AsymptoticCubic_norm_eq_iff
    {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) (lam : ℂ) :
    (∀ μ : ℂ, (a2AsymptoticCubic r lam).IsRoot μ → ‖μ‖ = a2AsymptoticFactor r) ↔
      lam / r ∈ Complex.steinerDeltoid := by
  set α : ℝ := a2HyperbolicAlpha r
  have hexp_pos : 0 < Real.exp α := Real.exp_pos α
  have hfac : a2AsymptoticFactor r = (Real.exp α)⁻¹ := by
    rw [a2AsymptoticFactor_eq_exp_neg hr₀ hr₁, Real.exp_neg]
  rw [Complex.mem_steinerDeltoid_iff_forall_root_norm_eq_one]
  constructor
  · intro h u hu
    have hroot : (a2AsymptoticCubic r lam).IsRoot ((Real.exp (-α) : ℂ) * u) := by
      rw [isRoot_a2AsymptoticCubic_iff hr₀ hr₁]
      have hcancel : (Real.exp α : ℂ) * ((Real.exp (-α) : ℂ) * u) = u := by
        have h1 : Real.exp α * Real.exp (-α) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        calc
          (Real.exp α : ℂ) * ((Real.exp (-α) : ℂ) * u)
            = ((Real.exp α * Real.exp (-α) : ℝ) : ℂ) * u := by push_cast; ring
          _ = u := by rw [h1, Complex.ofReal_one, one_mul]
      rwa [hcancel]
    have hnorm := h ((Real.exp (-α) : ℂ) * u) hroot
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      a2AsymptoticFactor_eq_exp_neg hr₀ hr₁] at hnorm
    exact mul_left_cancel₀ (Real.exp_ne_zero _) (hnorm.trans (mul_one _).symm)
  · intro h μ hμ
    have hroot : (Complex.steinerCubic (lam / r)).IsRoot ((Real.exp α : ℂ) * μ) :=
      (isRoot_a2AsymptoticCubic_iff hr₀ hr₁ lam μ).mp hμ
    have hnorm1 := h ((Real.exp α : ℂ) * μ) hroot
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hexp_pos.le] at hnorm1
    rw [hfac]
    exact eq_inv_of_mul_eq_one_right hnorm1

/-- At the dominant positive real eigenvalue $\lambda = r \in (0, 1)$,
`Papers.arxiv_2512_18848.a2AsymptoticFactor r` is a root of
`Papers.arxiv_2512_18848.a2AsymptoticCubic r r`. -/
theorem isRoot_a2AsymptoticCubic_self {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    (a2AsymptoticCubic r (r : ℂ)).IsRoot (a2AsymptoticFactor r : ℂ) := by
  rw [isRoot_a2AsymptoticCubic_iff hr₀ hr₁,
    div_self (Complex.ofReal_ne_zero.mpr hr₀.ne'),
    a2AsymptoticFactor_eq_exp_neg hr₀ hr₁]
  have h1 : (Real.exp (a2HyperbolicAlpha r) : ℂ) *
      (Real.exp (-a2HyperbolicAlpha r) : ℂ) = 1 := by
    have hr : Real.exp (a2HyperbolicAlpha r) * Real.exp (-a2HyperbolicAlpha r) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    exact_mod_cast hr
  rw [h1, IsRoot.def, Complex.eval_steinerCubic]
  simp

end PolynomialSection

section MatrixSection

open Matrix Polynomial

/-! ### Block-companion matrix and asymptotic spectrum -/

/-- Stacked $3n$-vector formed by concatenating three vectors $\eta_2, \eta_1, \eta_0 : n \to
\mathbb{C}$ along `Fin 3 × n`. -/
def stack3 {n : Type*} (η₂ η₁ η₀ : n → ℂ) (p : Fin 3 × n) : ℂ :=
  ![η₂, η₁, η₀] p.1 p.2

/-- Definitional formula for `Papers.arxiv_2512_18848.stack3`. -/
theorem stack3_def {n : Type*} (η₂ η₁ η₀ : n → ℂ) (p : Fin 3 × n) :
    stack3 η₂ η₁ η₀ p = ![η₂, η₁, η₀] p.1 p.2 := by
  rfl

@[simp, grind =] theorem stack3_zero {n : Type*} (η₂ η₁ η₀ : n → ℂ) (i : n) :
    stack3 η₂ η₁ η₀ (0, i) = η₂ i := by
  rfl

@[simp, grind =] theorem stack3_one {n : Type*} (η₂ η₁ η₀ : n → ℂ) (i : n) :
    stack3 η₂ η₁ η₀ (1, i) = η₁ i := by
  rfl

@[simp, grind =] theorem stack3_two {n : Type*} (η₂ η₁ η₀ : n → ℂ) (i : n) :
    stack3 η₂ η₁ η₀ (2, i) = η₀ i := by
  rfl

private lemma stack3_eq_zero_iff {n : Type*} {η₂ η₁ η₀ : n → ℂ} :
    stack3 η₂ η₁ η₀ = 0 ↔ η₂ = 0 ∧ η₁ = 0 ∧ η₀ = 0 := by
  constructor
  · intro h
    refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_, funext fun i ↦ ?_⟩
    · simpa using congr_fun h (0, i)
    · simpa using congr_fun h (1, i)
    · simpa using congr_fun h (2, i)
  · rintro ⟨rfl, rfl, rfl⟩
    ext ⟨k, i⟩
    fin_cases k <;> rfl

/-- The $3n \times 3n$ asymptotic block-companion matrix
$$\begin{bmatrix} a(\alpha) M & b(\alpha) \widetilde{M} & c(\alpha) I \\
I & 0 & 0 \\ 0 & I & 0 \end{bmatrix}$$
indexed by `Fin 3 × n`. -/
noncomputable def a2AsymptoticCompanion {n : Type*} [DecidableEq n]
    (M Mtilde : Matrix n n ℂ) (α : ℝ) : Matrix (Fin 3 × n) (Fin 3 × n) ℂ :=
  Matrix.of fun p q ↦
    if p.1 = 0 then
      if q.1 = 0 then (a2AsymptoticCoeffA α : ℂ) * M p.2 q.2
      else if q.1 = 1 then (a2AsymptoticCoeffB α : ℂ) * Mtilde p.2 q.2
      else (a2AsymptoticCoeffC α : ℂ) * (1 : Matrix n n ℂ) p.2 q.2
    else if p.1 = 1 then
      if q.1 = 0 then (1 : Matrix n n ℂ) p.2 q.2 else 0
    else
      if q.1 = 1 then (1 : Matrix n n ℂ) p.2 q.2 else 0

/-- Definitional formula for `Papers.arxiv_2512_18848.a2AsymptoticCompanion`. -/
theorem a2AsymptoticCompanion_def {n : Type*} [DecidableEq n]
    (M Mtilde : Matrix n n ℂ) (α : ℝ) :
    a2AsymptoticCompanion M Mtilde α =
      Matrix.of fun p q ↦
        if p.1 = 0 then
          if q.1 = 0 then (a2AsymptoticCoeffA α : ℂ) * M p.2 q.2
          else if q.1 = 1 then (a2AsymptoticCoeffB α : ℂ) * Mtilde p.2 q.2
          else (a2AsymptoticCoeffC α : ℂ) * (1 : Matrix n n ℂ) p.2 q.2
        else if p.1 = 1 then
          if q.1 = 0 then (1 : Matrix n n ℂ) p.2 q.2 else 0
        else
          if q.1 = 1 then (1 : Matrix n n ℂ) p.2 q.2 else 0 := by
  rfl

/-- Block action of `Papers.arxiv_2512_18848.a2AsymptoticCompanion` on stacked $3n$-vectors:
$\mathrm{comp}(M, \widetilde{M}, \alpha)\, (\eta_2, \eta_1, \eta_0)^T =
(a(\alpha) M \eta_2 + b(\alpha) \widetilde{M} \eta_1 + c(\alpha) \eta_0, \eta_2, \eta_1)^T$. -/
@[simp, grind =] theorem a2AsymptoticCompanion_mulVec_stack3
    {n : Type*} [Fintype n] [DecidableEq n]
    (M Mtilde : Matrix n n ℂ) (α : ℝ) (η₂ η₁ η₀ : n → ℂ) :
    a2AsymptoticCompanion M Mtilde α *ᵥ stack3 η₂ η₁ η₀ =
      stack3
        ((a2AsymptoticCoeffA α : ℂ) • (M *ᵥ η₂) +
          (a2AsymptoticCoeffB α : ℂ) • (Mtilde *ᵥ η₁) +
          (a2AsymptoticCoeffC α : ℂ) • η₀)
        η₂ η₁ := by
  ext ⟨k, i⟩
  rw [mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three]
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  rcases hk with rfl | rfl | rfl
  · have hM : (∑ x : n, (a2AsymptoticCoeffA α : ℂ) * M i x * η₂ x) =
        (a2AsymptoticCoeffA α : ℂ) * (M *ᵥ η₂) i := by
      simp_rw [mul_assoc, ← Finset.mul_sum]; rfl
    have hMt : (∑ x : n, (a2AsymptoticCoeffB α : ℂ) * Mtilde i x * η₁ x) =
        (a2AsymptoticCoeffB α : ℂ) * (Mtilde *ᵥ η₁) i := by
      simp_rw [mul_assoc, ← Finset.mul_sum]; rfl
    have h1 : (∑ x : n, (1 : Matrix n n ℂ) i x * η₀ x) = η₀ i := by
      simpa [mulVec, dotProduct] using congr_fun (one_mulVec η₀) i
    have hC : (∑ x : n, (a2AsymptoticCoeffC α : ℂ) * (1 : Matrix n n ℂ) i x * η₀ x) =
        (a2AsymptoticCoeffC α : ℂ) * η₀ i := by
      simp_rw [mul_assoc, ← Finset.mul_sum, h1]
    simp only [a2AsymptoticCompanion_def, Matrix.of_apply, Fin.isValue, ↓reduceIte,
      Fin.reduceEq, stack3_zero, stack3_one, stack3_two, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [hM, hMt, hC]
  · have h1 : (∑ x : n, (1 : Matrix n n ℂ) i x * η₂ x) = η₂ i := by
      simpa [mulVec, dotProduct] using congr_fun (one_mulVec η₂) i
    simp only [a2AsymptoticCompanion_def, Matrix.of_apply, Fin.isValue, Fin.reduceEq,
      ↓reduceIte, zero_mul, Finset.sum_const_zero, add_zero, stack3_zero, stack3_one, h1]
  · have h1 : (∑ x : n, (1 : Matrix n n ℂ) i x * η₁ x) = η₁ i := by
      simpa [mulVec, dotProduct] using congr_fun (one_mulVec η₁) i
    simp only [a2AsymptoticCompanion_def, Matrix.of_apply, Fin.isValue, Fin.reduceEq,
      ↓reduceIte, zero_mul, Finset.sum_const_zero, zero_add, add_zero, stack3_one, stack3_two, h1]

private lemma mem_spectrum_iff_exists_mulVec_eq {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℂ) (μ : ℂ) :
    μ ∈ spectrum ℂ A ↔ ∃ v : m → ℂ, v ≠ 0 ∧ A *ᵥ v = μ • v := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    ← Matrix.exists_mulVec_eq_zero_iff]
  constructor <;> rintro ⟨v, hv, hmul⟩
  · refine ⟨v, hv, ?_⟩
    have hsub : (algebraMap ℂ (Matrix m m ℂ) μ - A) *ᵥ v = μ • v - A *ᵥ v := by
      rw [sub_mulVec, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]
    rw [hsub, sub_eq_zero] at hmul
    exact hmul.symm
  · refine ⟨v, hv, ?_⟩
    rw [sub_mulVec, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, hmul, sub_self]

private lemma exists_isRoot_of_mulVec_a2AsymptoticCompanion_eq
    {n : Type*} [Fintype n] [DecidableEq n] {M Mtilde P : Matrix n n ℂ} {d : n → ℂ}
    (hdet : IsUnit P.det) (hMd : M = P * Matrix.diagonal d * P⁻¹)
    (hMtd : Mtilde = P * Matrix.diagonal (star d) * P⁻¹) (r : ℝ) (μ : ℂ)
    {v : Fin 3 × n → ℂ} (hv_ne : v ≠ 0)
    (hv_eq : a2AsymptoticCompanion M Mtilde (a2HyperbolicAlpha r) *ᵥ v = μ • v) :
    ∃ i : n, (a2AsymptoticCubic r (d i)).IsRoot μ := by
  set α : ℝ := a2HyperbolicAlpha r
  set a : ℂ := (a2AsymptoticCoeffA α : ℂ)
  set b : ℂ := (a2AsymptoticCoeffB α : ℂ)
  set c : ℂ := (a2AsymptoticCoeffC α : ℂ)
  let η₂ : n → ℂ := fun i ↦ v (0, i)
  let η₁ : n → ℂ := fun i ↦ v (1, i)
  let η₀ : n → ℂ := fun i ↦ v (2, i)
  have hv_stack : v = stack3 η₂ η₁ η₀ := by
    ext ⟨k, i⟩
    fin_cases k <;> rfl
  rw [hv_stack, a2AsymptoticCompanion_mulVec_stack3] at hv_eq
  have hη₁ : η₁ = μ • η₀ := by
    funext i
    simpa using congr_fun hv_eq (2, i)
  have hη₂ : η₂ = μ • η₁ := by
    funext i
    simpa using congr_fun hv_eq (1, i)
  have hη₀_ne : η₀ ≠ 0 := by
    intro h0
    have h1 : η₁ = 0 := by rw [hη₁, h0, smul_zero]
    have h2 : η₂ = 0 := by rw [hη₂, h1, smul_zero]
    apply hv_ne
    rw [hv_stack, stack3_eq_zero_iff]
    exact ⟨h2, h1, h0⟩
  let u₀ : n → ℂ := P⁻¹ *ᵥ η₀
  have hu₀_ne : u₀ ≠ 0 := by
    intro h0
    apply hη₀_ne
    calc
      η₀ = (P * P⁻¹) *ᵥ η₀ := by rw [mul_nonsing_inv P hdet, one_mulVec]
      _ = P *ᵥ u₀ := by rw [mulVec_mulVec]
      _ = 0 := by rw [h0, mulVec_zero]
  obtain ⟨i, hi⟩ : ∃ i : n, u₀ i ≠ 0 := Function.ne_iff.mp hu₀_ne
  have hrow0 : a • (M *ᵥ η₂) + b • (Mtilde *ᵥ η₁) + c • η₀ = μ • η₂ := by
    funext j
    simpa using congr_fun hv_eq (0, j)
  have hdiag_eq : (a * d i * μ ^ 2 + b * star (d i) * μ + c) * u₀ i = μ ^ 3 * u₀ i := by
    have hPinv : P⁻¹ *ᵥ (a • (M *ᵥ η₂) + b • (Mtilde *ᵥ η₁) + c • η₀) =
        P⁻¹ *ᵥ (μ • η₂) := congrArg (P⁻¹ *ᵥ ·) hrow0
    have hMu2 : P⁻¹ *ᵥ (M *ᵥ η₂) = Matrix.diagonal d *ᵥ (μ ^ 2 • u₀) := by
      calc
        P⁻¹ *ᵥ (M *ᵥ η₂) = (P⁻¹ * (P * Matrix.diagonal d * P⁻¹)) *ᵥ (μ • (μ • η₀)) := by
          rw [mulVec_mulVec, hMd, hη₂, hη₁]
        _ = ((P⁻¹ * P) * Matrix.diagonal d * P⁻¹) *ᵥ (μ ^ 2 • η₀) := by
          simp only [Matrix.mul_assoc, smul_smul, sq]
        _ = (Matrix.diagonal d * P⁻¹) *ᵥ (μ ^ 2 • η₀) := by
          rw [nonsing_inv_mul P hdet, Matrix.one_mul]
        _ = Matrix.diagonal d *ᵥ (μ ^ 2 • u₀) := by
          rw [← mulVec_mulVec, mulVec_smul]
    have hMtu1 : P⁻¹ *ᵥ (Mtilde *ᵥ η₁) = Matrix.diagonal (star d) *ᵥ (μ • u₀) := by
      calc
        P⁻¹ *ᵥ (Mtilde *ᵥ η₁) = (P⁻¹ * (P * Matrix.diagonal (star d) * P⁻¹)) *ᵥ (μ • η₀) := by
          rw [mulVec_mulVec, hMtd, hη₁]
        _ = ((P⁻¹ * P) * Matrix.diagonal (star d) * P⁻¹) *ᵥ (μ • η₀) := by
          simp only [Matrix.mul_assoc]
        _ = (Matrix.diagonal (star d) * P⁻¹) *ᵥ (μ • η₀) := by
          rw [nonsing_inv_mul P hdet, Matrix.one_mul]
        _ = Matrix.diagonal (star d) *ᵥ (μ • u₀) := by
          rw [← mulVec_mulVec, mulVec_smul]
    have hmu2 : P⁻¹ *ᵥ (μ • η₂) = μ ^ 3 • u₀ := by
      calc
        P⁻¹ *ᵥ (μ • η₂) = P⁻¹ *ᵥ (μ • (μ • (μ • η₀))) := by rw [hη₂, hη₁]
        _ = μ ^ 3 • u₀ := by
          rw [mulVec_smul, mulVec_smul, mulVec_smul, smul_smul, smul_smul]
          congr 1; ring
    rw [mulVec_add, mulVec_add, mulVec_smul, mulVec_smul, mulVec_smul,
      hMu2, hMtu1, hmu2] at hPinv
    have hcomp := congr_fun hPinv i
    simp only [u₀, mulVec_diagonal, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hcomp
    linear_combination hcomp
  refine ⟨i, ?_⟩
  rw [IsRoot.def, eval_a2AsymptoticCubic]
  have hdiff : (μ ^ 3 - a * d i * μ ^ 2 - b * star (d i) * μ - c) * u₀ i = 0 := by
    linear_combination -hdiag_eq
  exact (mul_eq_zero.mp hdiff).resolve_right hi

private lemma exists_mulVec_a2AsymptoticCompanion_eq_of_isRoot
    {n : Type*} [Fintype n] [DecidableEq n] {M Mtilde P : Matrix n n ℂ} {d : n → ℂ}
    (hdet : IsUnit P.det) (hMd : M = P * Matrix.diagonal d * P⁻¹)
    (hMtd : Mtilde = P * Matrix.diagonal (star d) * P⁻¹) (r : ℝ) (μ : ℂ)
    (i : n) (hroot : (a2AsymptoticCubic r (d i)).IsRoot μ) :
    ∃ v : Fin 3 × n → ℂ, v ≠ 0 ∧
      a2AsymptoticCompanion M Mtilde (a2HyperbolicAlpha r) *ᵥ v = μ • v := by
  set α : ℝ := a2HyperbolicAlpha r
  set a : ℂ := (a2AsymptoticCoeffA α : ℂ)
  set b : ℂ := (a2AsymptoticCoeffB α : ℂ)
  set c : ℂ := (a2AsymptoticCoeffC α : ℂ)
  let u₀ : n → ℂ := Pi.single i 1
  let η₀ : n → ℂ := P *ᵥ u₀
  let η₁ : n → ℂ := μ • η₀
  let η₂ : n → ℂ := μ ^ 2 • η₀
  have hη₀_ne : η₀ ≠ 0 := by
    intro h0
    have hu₀ : u₀ = 0 := by
      calc
        u₀ = (P⁻¹ * P) *ᵥ u₀ := by rw [nonsing_inv_mul P hdet, one_mulVec]
        _ = P⁻¹ *ᵥ η₀ := by rw [mulVec_mulVec]
        _ = 0 := by rw [h0, mulVec_zero]
    have hi1 : u₀ i = 1 := Pi.single_eq_same i 1
    rw [hu₀, Pi.zero_apply] at hi1
    exact zero_ne_one hi1
  refine ⟨stack3 η₂ η₁ η₀, ?_, ?_⟩
  · intro h0
    rw [stack3_eq_zero_iff] at h0
    exact hη₀_ne h0.2.2
  · rw [a2AsymptoticCompanion_mulVec_stack3]
    have hPinvP : P⁻¹ *ᵥ (P *ᵥ u₀) = u₀ := by
      rw [mulVec_mulVec, nonsing_inv_mul P hdet, one_mulVec]
    have hMη₂ : M *ᵥ η₂ = P *ᵥ (μ ^ 2 • (Matrix.diagonal d *ᵥ u₀)) := by
      calc
        M *ᵥ η₂ = μ ^ 2 • ((P * Matrix.diagonal d * P⁻¹) *ᵥ (P *ᵥ u₀)) := by
          rw [show η₂ = μ ^ 2 • (P *ᵥ u₀) from rfl, mulVec_smul, hMd]
        _ = μ ^ 2 • ((P * Matrix.diagonal d) *ᵥ (P⁻¹ *ᵥ (P *ᵥ u₀))) := by
          rw [← mulVec_mulVec]
        _ = μ ^ 2 • (P *ᵥ (Matrix.diagonal d *ᵥ u₀)) := by
          rw [hPinvP, ← mulVec_mulVec]
        _ = P *ᵥ (μ ^ 2 • (Matrix.diagonal d *ᵥ u₀)) := (P.mulVec_smul _ _).symm
    have hMtη₁ : Mtilde *ᵥ η₁ = P *ᵥ (μ • (Matrix.diagonal (star d) *ᵥ u₀)) := by
      calc
        Mtilde *ᵥ η₁ = μ • ((P * Matrix.diagonal (star d) * P⁻¹) *ᵥ (P *ᵥ u₀)) := by
          rw [show η₁ = μ • (P *ᵥ u₀) from rfl, mulVec_smul, hMtd]
        _ = μ • ((P * Matrix.diagonal (star d)) *ᵥ (P⁻¹ *ᵥ (P *ᵥ u₀))) := by
          rw [← mulVec_mulVec]
        _ = μ • (P *ᵥ (Matrix.diagonal (star d) *ᵥ u₀)) := by
          rw [hPinvP, ← mulVec_mulVec]
        _ = P *ᵥ (μ • (Matrix.diagonal (star d) *ᵥ u₀)) := (P.mulVec_smul _ _).symm
    have hrow0 : a • (M *ᵥ η₂) + b • (Mtilde *ᵥ η₁) + c • η₀ = μ • η₂ := by
      rw [hMη₂, hMtη₁]
      dsimp only [η₀, η₂]
      rw [show μ • (μ ^ 2 • (P *ᵥ u₀)) = (μ * μ ^ 2) • (P *ᵥ u₀) from smul_smul _ _ _,
        ← P.mulVec_smul a, ← P.mulVec_smul b, ← P.mulVec_smul c, ← P.mulVec_smul (μ * μ ^ 2),
        ← mulVec_add, ← mulVec_add]
      congr 1
      funext j
      by_cases hj : j = i
      · subst hj
        rw [IsRoot.def, eval_a2AsymptoticCubic] at hroot
        simp only [u₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec_diagonal,
          Pi.single_eq_same]
        linear_combination -hroot
      · simp only [u₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec_diagonal,
          Pi.single_eq_of_ne hj, mul_zero, add_zero]
    ext ⟨k, j⟩
    fin_cases k
    · simpa [a, b, c] using congr_fun hrow0 j
    · simp [η₂, η₁, sq, mul_assoc]
    · simp [η₁]

/-- Complete spectral characterization of `Papers.arxiv_2512_18848.a2AsymptoticCompanion`:
when `M` and `Mtilde` are conjugate-eigenvalue partners,
$\mu \in \sigma(\mathrm{comp}(M, \widetilde{M}, \alpha(r)))$ if and only if $\mu$ is a root of
`Papers.arxiv_2512_18848.a2AsymptoticCubic r lam` for some $\lambda \in \sigma(M)$. -/
theorem mem_spectrum_a2AsymptoticCompanion_iff {n : Type*} [Fintype n] [DecidableEq n]
    {M Mtilde : Matrix n n ℂ} (hM : IsConjugateEigenPartner M Mtilde) (r : ℝ) (μ : ℂ) :
    μ ∈ spectrum ℂ (a2AsymptoticCompanion M Mtilde (a2HyperbolicAlpha r)) ↔
      ∃ lam ∈ spectrum ℂ M, (a2AsymptoticCubic r lam).IsRoot μ := by
  obtain ⟨P, hP, d, hMd, hMtd⟩ := hM.exists_eq_mul_diagonal_mul_inv
  have hdet : IsUnit P.det := P.isUnit_iff_isUnit_det.mp hP
  let uP : (Matrix n n ℂ)ˣ := ⟨P, P⁻¹, mul_nonsing_inv P hdet, nonsing_inv_mul P hdet⟩
  have hspecM : spectrum ℂ M = Set.range d := by
    have hconj : (((uP⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) * M * (uP : Matrix n n ℂ)) =
        Matrix.diagonal d := by
      rw [hMd]
      change P⁻¹ * (P * Matrix.diagonal d * P⁻¹) * P = Matrix.diagonal d
      calc
        P⁻¹ * (P * Matrix.diagonal d * P⁻¹) * P
          = (P⁻¹ * P) * Matrix.diagonal d * (P⁻¹ * P) := by simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal d := by rw [nonsing_inv_mul P hdet, Matrix.one_mul, Matrix.mul_one]
    have hs := spectrum.units_conjugate' (R := ℂ) (a := M) (u := uP)
    rw [hconj, spectrum_diagonal] at hs
    exact hs.symm
  rw [mem_spectrum_iff_exists_mulVec_eq]
  constructor
  · rintro ⟨v, hv_ne, hv_eq⟩
    obtain ⟨i, hroot⟩ :=
      exists_isRoot_of_mulVec_a2AsymptoticCompanion_eq hdet hMd hMtd r μ hv_ne hv_eq
    exact ⟨d i, hspecM.symm ▸ Set.mem_range_self i, hroot⟩
  · rintro ⟨lam, hlam, hroot⟩
    rw [hspecM] at hlam
    obtain ⟨i, rfl⟩ := hlam
    exact exists_mulVec_a2AsymptoticCompanion_eq_of_isRoot hdet hMd hMtd r μ i hroot

/-- Every eigenvalue $\mu$ of the asymptotic block-companion matrix has modulus
`Papers.arxiv_2512_18848.a2AsymptoticFactor r` whenever `M` and `Mtilde` are
conjugate-eigenvalue partners and $\lambda / r \in \Delta$ for every $\lambda \in \sigma(M)$. -/
theorem norm_eq_a2AsymptoticFactor_of_mem_spectrum_a2AsymptoticCompanion
    {n : Type*} [Fintype n] [DecidableEq n]
    {M Mtilde : Matrix n n ℂ} (hM : IsConjugateEigenPartner M Mtilde)
    {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1)
    (hΔ : ∀ lam ∈ spectrum ℂ M, lam / r ∈ Complex.steinerDeltoid)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ (a2AsymptoticCompanion M Mtilde (a2HyperbolicAlpha r))) :
    ‖μ‖ = a2AsymptoticFactor r := by
  obtain ⟨lam, hlam, hroot⟩ := (mem_spectrum_a2AsymptoticCompanion_iff hM r μ).mp hμ
  exact (forall_isRoot_a2AsymptoticCubic_norm_eq_iff hr₀ hr₁ lam).mpr
    (hΔ lam hlam) μ hroot

/-- Exact asymptotic spectral radius: when `[Nonempty n]`, `M` and `Mtilde` are
conjugate-eigenvalue partners, $0 < r < 1$, and $\lambda / r \in \Delta$ for every
$\lambda \in \sigma(M)$, the $3n \times 3n$ asymptotic block-companion matrix has spectral radius
`Papers.arxiv_2512_18848.a2AsymptoticFactor r`. -/
theorem spectralRadius_a2AsymptoticCompanion
    {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {M Mtilde : Matrix n n ℂ} (hM : IsConjugateEigenPartner M Mtilde)
    {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1)
    (hΔ : ∀ lam ∈ spectrum ℂ M, lam / r ∈ Complex.steinerDeltoid) :
    spectralRadius ℂ (a2AsymptoticCompanion M Mtilde (a2HyperbolicAlpha r)) =
      ENNReal.ofReal (a2AsymptoticFactor r) := by
  set A := a2AsymptoticCompanion M Mtilde (a2HyperbolicAlpha r)
  have hspec_ne : (spectrum ℂ A).Nonempty :=
    spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ A
  obtain ⟨μ₀, hμ₀⟩ := hspec_ne
  have hnorm_eq : ∀ μ ∈ spectrum ℂ A, (‖μ‖₊ : ℝ≥0∞) = ENNReal.ofReal (a2AsymptoticFactor r) :=
    fun μ hμ ↦ by
      have hof : (‖μ‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖μ‖ := by
        rw [← coe_nnNorm μ, ENNReal.ofReal_coe_nnreal]
      rw [hof, norm_eq_a2AsymptoticFactor_of_mem_spectrum_a2AsymptoticCompanion hM hr₀ hr₁ hΔ hμ]
  rw [spectralRadius_eq_of_unital]
  refine le_antisymm (iSup₂_le fun μ hμ ↦ (hnorm_eq μ hμ).le) ?_
  rw [← hnorm_eq μ₀ hμ₀]
  exact le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ A) ↦ (‖k‖₊ : ℝ≥0∞)) μ₀ hμ₀

/-- Normal-matrix specialization of
`Papers.arxiv_2512_18848.spectralRadius_a2AsymptoticCompanion` with $\widetilde{M} = M^*$. -/
theorem spectralRadius_a2AsymptoticCompanion_conjTranspose
    {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {M : Matrix n n ℂ} [IsStarNormal M]
    {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1)
    (hΔ : ∀ lam ∈ spectrum ℂ M, lam / r ∈ Complex.steinerDeltoid) :
    spectralRadius ℂ (a2AsymptoticCompanion M Mᴴ (a2HyperbolicAlpha r)) =
      ENNReal.ofReal (a2AsymptoticFactor r) :=
  spectralRadius_a2AsymptoticCompanion (isConjugateEigenPartner_conjTranspose_of_isStarNormal M)
    hr₀ hr₁ hΔ

end MatrixSection

section PracticalitySection

open Polynomial

/-! ### Practicality cubic and unique threshold root -/

/-- Practicality crossover cubic $z^3 + z^2 + 2z - 1$ obtained from setting $g(r) = r^2$. -/
noncomputable def practicalityCubic : Polynomial ℝ :=
  X ^ 3 + X ^ 2 + 2 * X - 1

/-- Definitional formula for `Papers.arxiv_2512_18848.practicalityCubic`. -/
theorem practicalityCubic_def : practicalityCubic = X ^ 3 + X ^ 2 + 2 * X - 1 := by
  rfl

@[simp, grind =] theorem eval_practicalityCubic (z : ℝ) :
    practicalityCubic.eval z = z ^ 3 + z ^ 2 + 2 * z - 1 := by
  simp [practicalityCubic_def]

/-- The real polynomial function $z \mapsto z^3 + z^2 + 2z - 1$ is strictly increasing on
$\mathbb{R}$. -/
theorem strictMono_eval_practicalityCubic : StrictMono (fun z : ℝ ↦ practicalityCubic.eval z) := by
  intro x y hxy
  dsimp only
  rw [eval_practicalityCubic, eval_practicalityCubic]
  have hfac : (y ^ 3 + y ^ 2 + 2 * y - 1) - (x ^ 3 + x ^ 2 + 2 * x - 1) =
      (y - x) * ((x + y) ^ 2 + (x + 1) ^ 2 + (y + 1) ^ 2 + 2) / 2 := by
    ring
  have hpos : 0 < (x + y) ^ 2 + (x + 1) ^ 2 + (y + 1) ^ 2 + 2 := by positivity
  have hdiff : 0 < (y - x) * ((x + y) ^ 2 + (x + 1) ^ 2 + (y + 1) ^ 2 + 2) / 2 :=
    div_pos (mul_pos (sub_pos.mpr hxy) hpos) (by norm_num)
  linarith

/-- There exists a unique real root of `Papers.arxiv_2512_18848.practicalityCubic`. -/
theorem existsUnique_isRoot_practicalityCubic : ∃! z : ℝ, practicalityCubic.IsRoot z := by
  have hcont : ContinuousOn (fun z : ℝ ↦ practicalityCubic.eval z) (Set.Icc 0 1) := by
    simp only [eval_practicalityCubic]
    fun_prop
  have h0 : practicalityCubic.eval 0 ≤ 0 := by norm_num
  have h1 : 0 ≤ practicalityCubic.eval 1 := by norm_num
  obtain ⟨z, _, hz⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hcont ⟨h0, h1⟩
  refine ⟨z, hz, fun w hw ↦ strictMono_eval_practicalityCubic.injective (hw.trans hz.symm)⟩

end PracticalitySection

/-! ### Practicality crossover $g(r) < r^2$ and power-stepped threshold table -/

/-- The unique real root $z_* \approx 0.39264678$ of
`Papers.arxiv_2512_18848.practicalityCubic` ($z^3 + z^2 + 2z - 1 = 0$), marking the
practicality crossover $g(z_*) = z_*^2$. -/
noncomputable def a2PracticalThreshold : ℝ :=
  existsUnique_isRoot_practicalityCubic.choose

/-- `Papers.arxiv_2512_18848.a2PracticalThreshold` is a root of
`Papers.arxiv_2512_18848.practicalityCubic`. -/
theorem isRoot_a2PracticalThreshold :
    practicalityCubic.IsRoot a2PracticalThreshold :=
  existsUnique_isRoot_practicalityCubic.choose_spec.1

/-- Uniqueness characterization of `Papers.arxiv_2512_18848.a2PracticalThreshold`. -/
theorem eq_a2PracticalThreshold_iff_isRoot {z : ℝ} :
    z = a2PracticalThreshold ↔ practicalityCubic.IsRoot z :=
  ⟨fun h ↦ h ▸ isRoot_a2PracticalThreshold,
    fun h ↦ existsUnique_isRoot_practicalityCubic.choose_spec.2 z h⟩

/-- Tight six-decimal enclosure $0.392646 < z_* < 0.392647$. -/
theorem a2PracticalThreshold_bounds :
    (392646 : ℝ) / 1000000 < a2PracticalThreshold ∧
      a2PracticalThreshold < (392647 : ℝ) / 1000000 := by
  have hroot : practicalityCubic.eval a2PracticalThreshold = 0 :=
    isRoot_a2PracticalThreshold
  have hlo : practicalityCubic.eval ((392646 : ℝ) / 1000000) <
      practicalityCubic.eval a2PracticalThreshold := by
    rw [hroot, eval_practicalityCubic]
    norm_num
  have hhi : practicalityCubic.eval a2PracticalThreshold <
      practicalityCubic.eval ((392647 : ℝ) / 1000000) := by
    rw [hroot, eval_practicalityCubic]
    norm_num
  exact ⟨strictMono_eval_practicalityCubic.lt_iff_lt.mp hlo,
    strictMono_eval_practicalityCubic.lt_iff_lt.mp hhi⟩

/-- `Papers.arxiv_2512_18848.a2PracticalThreshold` is strictly positive. -/
theorem a2PracticalThreshold_pos : 0 < a2PracticalThreshold :=
  lt_trans (by norm_num) a2PracticalThreshold_bounds.1

/-- `Papers.arxiv_2512_18848.a2PracticalThreshold` is strictly less than $1$. -/
theorem a2PracticalThreshold_lt_one : a2PracticalThreshold < 1 :=
  lt_trans a2PracticalThreshold_bounds.2 (by norm_num)

private lemma a2AsymptoticFactor_sub_sq_sign {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    ∃ c : ℝ, 0 < c ∧
      (r ^ 2 - a2AsymptoticFactor r) * c = practicalityCubic.eval r := by
  set t : ℝ := a2AsymptoticFactor r
  have ht₀ : 0 < t := a2AsymptoticFactor_pos hr₀ hr₁
  have ht₁ : t < 1 := a2AsymptoticFactor_lt_one hr₀ hr₁
  have hr2₀ : 0 < r ^ 2 := sq_pos_of_pos hr₀
  have hr2₁ : r ^ 2 < 1 := by nlinarith
  have hsum : t + t⁻¹ = 3 / r - 1 := by
    have h := a2AsymptoticFactor_add_inv_eq hr₀ hr₁
    linarith [show 3 * (1 / r) = 3 / r by ring]
  have hid : (r ^ 2 - t) * (1 - t * r ^ 2) / (t * r ^ 2) =
      (t + t⁻¹) - (r ^ 2 + (r ^ 2)⁻¹) := by
    field_simp [ht₀.ne', hr₀.ne']
    ring
  have hpoly : (t + t⁻¹) - (r ^ 2 + (r ^ 2)⁻¹) =
      (1 - r) * practicalityCubic.eval r / r ^ 2 := by
    rw [hsum, eval_practicalityCubic]
    field_simp [hr₀.ne']
    ring
  have h1tr : 0 < 1 - t * r ^ 2 := by nlinarith
  have h1r : 0 < 1 - r := sub_pos.mpr hr₁
  refine ⟨(1 - t * r ^ 2) / (t * (1 - r)), div_pos h1tr (mul_pos ht₀ h1r), ?_⟩
  have hcross : (r ^ 2 - t) * (1 - t * r ^ 2) / (t * r ^ 2) =
      (1 - r) * practicalityCubic.eval r / r ^ 2 := hid.trans hpoly
  field_simp [ht₀.ne', hr₀.ne', h1r.ne'] at hcross ⊢
  linarith

/-- For $0 < r < 1$, equality $g(r) = r^2$ holds if and only if $r = z_*$. -/
theorem a2AsymptoticFactor_eq_sq_iff {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    a2AsymptoticFactor r = r ^ 2 ↔ r = a2PracticalThreshold := by
  obtain ⟨c, hc, hce⟩ := a2AsymptoticFactor_sub_sq_sign hr₀ hr₁
  rw [eq_a2PracticalThreshold_iff_isRoot, Polynomial.IsRoot.def, ← hce, mul_eq_zero,
    or_iff_left hc.ne', sub_eq_zero, eq_comm]

/-- For $0 < r < 1$, the generalized Chebyshev method beats two basic iterations ($g(r) < r^2$) if
and only if $z_* < r$. -/
theorem a2AsymptoticFactor_lt_sq_iff {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    a2AsymptoticFactor r < r ^ 2 ↔ a2PracticalThreshold < r := by
  obtain ⟨c, hc, hce⟩ := a2AsymptoticFactor_sub_sq_sign hr₀ hr₁
  have hroot : practicalityCubic.eval a2PracticalThreshold = 0 :=
    isRoot_a2PracticalThreshold
  calc
    a2AsymptoticFactor r < r ^ 2 ↔ 0 < r ^ 2 - a2AsymptoticFactor r := sub_pos.symm
    _ ↔ 0 < (r ^ 2 - a2AsymptoticFactor r) * c := (mul_pos_iff_of_pos_right hc).symm
    _ ↔ practicalityCubic.eval a2PracticalThreshold <
        practicalityCubic.eval r := by rw [hce, hroot]
    _ ↔ a2PracticalThreshold < r := strictMono_eval_practicalityCubic.lt_iff_lt

/-- For $0 < r < 1$, two basic iterations beat the generalized Chebyshev method ($r^2 < g(r)$) if
and only if $r < z_*$. -/
theorem sq_lt_a2AsymptoticFactor_iff {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    r ^ 2 < a2AsymptoticFactor r ↔ r < a2PracticalThreshold := by
  obtain ⟨c, hc, hce⟩ := a2AsymptoticFactor_sub_sq_sign hr₀ hr₁
  have hroot : practicalityCubic.eval a2PracticalThreshold = 0 :=
    isRoot_a2PracticalThreshold
  have hmul_neg : (r ^ 2 - a2AsymptoticFactor r) * c < 0 ↔ r ^ 2 - a2AsymptoticFactor r < 0 :=
    ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_neg_of_pos h hc⟩
  calc
    r ^ 2 < a2AsymptoticFactor r ↔ r ^ 2 - a2AsymptoticFactor r < 0 := sub_neg.symm
    _ ↔ (r ^ 2 - a2AsymptoticFactor r) * c < 0 := hmul_neg.symm
    _ ↔ practicalityCubic.eval r <
        practicalityCubic.eval a2PracticalThreshold := by rw [hce, hroot]
    _ ↔ r < a2PracticalThreshold := strictMono_eval_practicalityCubic.lt_iff_lt

/-- Power-stepped practicality criterion: for $0 < r < 1$ and $k > 0$, $g(r^k) < (r^k)^2$ if and
only if $z_*^{1/k} < r$. -/
theorem a2AsymptoticFactor_pow_lt_sq_iff {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1)
    {k : ℕ} (hk : 0 < k) :
    a2AsymptoticFactor (r ^ k) < (r ^ k) ^ 2 ↔
      a2PracticalThreshold ^ ((1 : ℝ) / k) < r := by
  have hrk₀ : 0 < r ^ k := pow_pos hr₀ k
  have hrk₁ : r ^ k < 1 := pow_lt_one₀ hr₀.le hr₁ hk.ne'
  rw [a2AsymptoticFactor_lt_sq_iff hrk₀ hrk₁]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hpow_z : (a2PracticalThreshold ^ ((1 : ℝ) / k)) ^ (k : ℝ) = a2PracticalThreshold := by
    rw [← Real.rpow_mul a2PracticalThreshold_pos.le, one_div_mul_cancel hk_pos.ne', Real.rpow_one]
  have hpow_r : r ^ (k : ℝ) = r ^ k := Real.rpow_natCast r k
  rw [← Real.rpow_lt_rpow_iff (Real.rpow_nonneg a2PracticalThreshold_pos.le _) hr₀.le hk_pos,
    hpow_z, hpow_r]

private lemma a2PracticalThreshold_rpow_bounds {k : ℕ} {val : ℝ} (hk : 0 < k) (hv₀ : 0 ≤ val)
    (hlo : val ^ k < a2PracticalThreshold)
    (hhi : a2PracticalThreshold < (val + 1 / 1000) ^ k) :
    val < a2PracticalThreshold ^ ((1 : ℝ) / k) ∧
      a2PracticalThreshold ^ ((1 : ℝ) / k) < val + 1 / 1000 := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hpow_z : (a2PracticalThreshold ^ ((1 : ℝ) / k)) ^ (k : ℝ) = a2PracticalThreshold := by
    rw [← Real.rpow_mul a2PracticalThreshold_pos.le, one_div_mul_cancel hk_pos.ne', Real.rpow_one]
  have hv₁ : 0 ≤ val + 1 / 1000 := by linarith
  have h1 : val < a2PracticalThreshold ^ ((1 : ℝ) / k) := by
    rw [← Real.rpow_lt_rpow_iff hv₀ (Real.rpow_nonneg a2PracticalThreshold_pos.le _) hk_pos,
      Real.rpow_natCast, hpow_z]
    exact hlo
  have h2 : a2PracticalThreshold ^ ((1 : ℝ) / k) < val + 1 / 1000 := by
    rw [← Real.rpow_lt_rpow_iff (Real.rpow_nonneg a2PracticalThreshold_pos.le _) hv₁ hk_pos,
      hpow_z, Real.rpow_natCast]
    exact hhi
  exact ⟨h1, h2⟩

/-- Three-decimal truncation bounds for `Papers.arxiv_2512_18848.a2PracticalThreshold ^ (1 / k)`
across all $1 \le k \le 7$. -/
theorem a2PracticalThreshold_table_bounds :
    ∀ k val, (k, val) ∈
        ([(1, (392 : ℝ) / 1000), (2, 626 / 1000), (3, 732 / 1000),
          (4, 791 / 1000), (5, 829 / 1000), (6, 855 / 1000), (7, 874 / 1000)] : List (ℕ × ℝ)) →
      val < a2PracticalThreshold ^ ((1 : ℝ) / k) ∧
        a2PracticalThreshold ^ ((1 : ℝ) / k) < val + 1 / 1000 := by
  intro k val hmem
  have hlo := a2PracticalThreshold_bounds.1
  have hhi := a2PracticalThreshold_bounds.2
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    exact a2PracticalThreshold_rpow_bounds (by norm_num) (by norm_num)
      (by linarith) (by linarith)

/-- Numerical verification for the $k = 2$ example ($\lambda_1^2 = 0.81$):
$0.442 < g(81/100) < 0.443$ and $g(81/100) < (81/100)^2$. -/
theorem a2AsymptoticFactor_eighty_one_div_hundred_bounds :
    (442 : ℝ) / 1000 < a2AsymptoticFactor (81 / 100) ∧
      a2AsymptoticFactor (81 / 100) < 443 / 1000 ∧
      a2AsymptoticFactor (81 / 100) < ((81 : ℝ) / 100) ^ 2 := by
  have hsqrt_lo : (4912 : ℝ) / 100 < Real.sqrt 2413 :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hsqrt_hi : Real.sqrt 2413 < (4913 : ℝ) / 100 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hsqrt_div : Real.sqrt (1 - (2 * ((81 : ℝ) / 100) / (3 - 81 / 100)) ^ 2) =
      Real.sqrt 2413 / 73 := by
    rw [show (1 : ℝ) - (2 * ((81 : ℝ) / 100) / (3 - 81 / 100)) ^ 2 = 2413 / 73 ^ 2 by norm_num,
      Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
  have hg : a2AsymptoticFactor (81 / 100) = (73 - Real.sqrt 2413) / 54 := by
    rw [a2AsymptoticFactor_def, hsqrt_div]
    have harg : 2 * ((81 : ℝ) / 100) / (3 - 81 / 100) = 54 / 73 := by norm_num
    rw [harg]
    ring
  have hsq : (443 : ℝ) / 1000 < ((81 : ℝ) / 100) ^ 2 := by norm_num
  refine ⟨?_, ?_, ?_⟩ <;> linarith [hg, hsqrt_lo, hsqrt_hi, hsq]

end Papers.arxiv_2512_18848
