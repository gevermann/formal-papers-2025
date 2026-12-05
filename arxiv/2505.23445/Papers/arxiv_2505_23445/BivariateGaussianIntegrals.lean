module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrien Majka, El-Mahdi El-Mhamdi, "The
   Strong, Weak and Benign Goodhart's law. An independence-free and paradigm-agnostic
   formalisation", arXiv:2505.23445 (v2), https://arxiv.org/abs/2505.23445v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_23445.GaussianTailAsymptotics

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Bivariate Half-Plane Gaussian Integrals

This module formalizes the bivariate half-plane Gaussian moment integrals (,
,  in `appendix.tex:17-141`, Lemmas 6.2–6.4) of Majka and
El-Mhamdi, *The Strong, Weak and Benign Goodhart's law. An independence-free and paradigm-agnostic
formalisation* (`arXiv:2505.23445v2`). All three lemmas hold for arbitrary slope $\theta \in
\mathbb{R}$, covering both $\theta > 0$ and $\theta \le 0$ (`b + c \le 0` in Section 6.2).

## Main declarations

* `Papers.arxiv_2505_23445.lemma_NN_4`: closed-form evaluation of
  $\int_{\mathbb{R}} e^{-\sigma_2 x^2} \int_{t \ge \mu - x\theta} t e^{-\sigma_1 t^2}\,
  \mathrm{d}t\,\mathrm{d}x$ (, Lemma 6.4).
* `Papers.arxiv_2505_23445.lemma_NN_2` and
  `Papers.arxiv_2505_23445.lemma_NN_2_bivariate`: closed-form evaluation of
  $\int_{\mathbb{R}} e^{-x^2/(2\sigma_1)} \int_{t \ge m - x\theta} t x e^{-t^2/(2\sigma_2)}\,
  \mathrm{d}t\,\mathrm{d}x$ and its scaled bivariate specialization (,
  Lemma 6.2), together with `not_lemma_NN_2_proof_rhs` and
  `not_lemma_NN_2_statement_specialized`.
* `Papers.arxiv_2505_23445.lemma_NN_3_decomp` and
  `Papers.arxiv_2505_23445.lemma_NN_3`: exact decomposition into $\mathfrak{I}_2 + \mathfrak{A}$
  and asymptotic expansion up to $o(\mu^{-6} \exp(-\mu^2 \sigma_2 \sigma_1 /
  (2(\sigma_1 + \theta^2 \sigma_2))))$ (, Lemma 6.3).

## Source correspondence

* `appendix.tex:17-36` and
  `appendix.tex:271`: `lemma_NN_2`, `lemma_NN_2_bivariate`, `not_lemma_NN_2_proof_rhs`,
  `not_lemma_NN_2_statement_specialized`.
* `appendix.tex:38-121`:
  `lemma_NN_3_decomp`, `lemma_NN_3`.
* `appendix.tex:123-141`: `lemma_NN_4`.

## Formalization notes

* `appendix.tex:18-19` ( statement): the RHS is printed specialized to
  $\sigma_1 = b$, $\sigma_2 = (ab - c^2)/b$, $\theta = 1 + c/b$ and pre-multiplied by $2c/b$
  (matching `appendix.tex:271`), whereas the LHS integral is unscaled (`lemma_NN_2`,
  `lemma_NN_2_bivariate`, `not_lemma_NN_2_statement_specialized`).
* `appendix.tex:28-34` ( proof): combines $\frac{1}{\sigma_1} +
  \frac{\theta^2}{\sigma_2}$ as $\frac{\sigma_2 + \theta^2}{\sigma_2 \sigma_1}$ (missing a factor
  $\sigma_1$ on $\theta^2$), flips an intermediate sign when completing the square, and omits a
  factor of $\theta$ on line 34 (`not_lemma_NN_2_proof_rhs`).
* `appendix.tex:53-59, 118` ( proof): contains minor intermediate typos in the
  proof display (sign flips on lines 53–59 and coefficient $2$ in place of $3$ on line 118), while
  the main statement (`appendix.tex:41-43`) has the sharp coefficient $3$.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics Set
open scoped Topology

namespace Papers.arxiv_2505_23445

/-! ### Univariate shifted Gaussian and half-line primitives -/

private lemma tendsto_pow_mul_exp_neg_mul_sq_zero {b : ℝ} (hb : 0 < b) (k : ℕ) :
    Tendsto (fun t : ℝ ↦ t ^ k * Real.exp (-b * t ^ 2)) atTop (𝓝 0) := by
  have ho := rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg hb (k : ℝ)
  have hexp0 : Tendsto (fun u : ℝ ↦ u ^ 0 * Real.exp (-u)) atTop (𝓝 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * t)) atTop (𝓝 0) :=
    (hexp0.comp (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2) tendsto_id)).congr
      fun t ↦ by dsimp only [Function.comp_def, id]; ring_nf
  refine (ho.trans_tendsto hexp).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _
  simp [Real.rpow_natCast]

private lemma integral_Ici_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) (a : ℝ) :
    ∫ t in Set.Ici a, t * Real.exp (-b * t ^ 2) = 1 / (2 * b) * Real.exp (-b * a ^ 2) := by
  rw [integral_Ici_eq_integral_Ioi]
  let F : ℝ → ℝ := fun t ↦ -(1 / (2 * b)) * Real.exp (-b * t ^ 2)
  have hderiv : ∀ t ∈ Set.Ici a, HasDerivAt F (t * Real.exp (-b * t ^ 2)) t := by
    intro t _
    have hq : HasDerivAt (fun u : ℝ ↦ -b * u ^ 2) (-b * (2 * t)) t := by
      simpa using ((hasDerivAt_pow 2 t).const_mul (-b)).congr_deriv (by ring)
    refine (hq.exp.const_mul (-(1 / (2 * b)))).congr_deriv ?_
    field_simp [hb.ne']
  have hint : IntegrableOn (fun t : ℝ ↦ t * Real.exp (-b * t ^ 2)) (Set.Ioi a) :=
    (integrable_mul_exp_neg_mul_sq hb).integrableOn
  have hlim : Tendsto F atTop (𝓝 0) := by
    have hm : Tendsto (fun t : ℝ ↦ -(1 / (2 * b)) * (t ^ 0 * Real.exp (-b * t ^ 2)))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using
        tendsto_const_nhds.mul (tendsto_pow_mul_exp_neg_mul_sq_zero hb 0)
    exact hm.congr fun t ↦ by dsimp only [F]; ring
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim]
  dsimp only [F]
  ring

private lemma integral_exp_neg_mul_sub_sq (A x₀ : ℝ) :
    ∫ x : ℝ, Real.exp (-A * (x - x₀) ^ 2) = Real.sqrt Real.pi / Real.sqrt A := by
  rw [integral_sub_right_eq_self (fun u : ℝ ↦ Real.exp (-A * u ^ 2)) x₀,
    integral_gaussian A, Real.sqrt_div Real.pi_nonneg]

private lemma integral_sub_mul_exp_neg_mul_sub_sq (A x₀ : ℝ) :
    ∫ x : ℝ, (x - x₀) * Real.exp (-A * (x - x₀) ^ 2) = 0 := by
  rw [integral_sub_right_eq_self (fun u : ℝ ↦ u * Real.exp (-A * u ^ 2)) x₀]
  set I : ℝ := ∫ u : ℝ, u * Real.exp (-A * u ^ 2)
  have hneg : I = -I := by
    calc
      I = ∫ u : ℝ, (-u) * Real.exp (-A * (-u) ^ 2) :=
        (integral_neg_eq_self (fun u : ℝ ↦ u * Real.exp (-A * u ^ 2)) volume).symm
      _ = ∫ u : ℝ, -(u * Real.exp (-A * u ^ 2)) :=
        integral_congr_ae (Eventually.of_forall fun u ↦ by dsimp only; ring)
      _ = -I := integral_neg _
  linarith

private lemma integral_mul_exp_neg_mul_sub_sq {A : ℝ} (hA : 0 < A) (x₀ : ℝ) :
    ∫ x : ℝ, x * Real.exp (-A * (x - x₀) ^ 2) =
      x₀ * (Real.sqrt Real.pi / Real.sqrt A) := by
  have hint1 : Integrable (fun x : ℝ ↦ (x - x₀) * Real.exp (-A * (x - x₀) ^ 2)) :=
    (integrable_mul_exp_neg_mul_sq hA).comp_sub_right x₀
  have hint2 : Integrable (fun x : ℝ ↦ x₀ * Real.exp (-A * (x - x₀) ^ 2)) :=
    ((integrable_exp_neg_mul_sq hA).comp_sub_right x₀).const_mul x₀
  have hsplit : (fun x : ℝ ↦ x * Real.exp (-A * (x - x₀) ^ 2)) =
      fun x : ℝ ↦ (x - x₀) * Real.exp (-A * (x - x₀) ^ 2) +
        x₀ * Real.exp (-A * (x - x₀) ^ 2) := by
    ext x; ring
  rw [hsplit, integral_add hint1 hint2, integral_sub_mul_exp_neg_mul_sub_sq,
    integral_const_mul, integral_exp_neg_mul_sub_sq, zero_add]

/-! ### Lemma 6.4 -/

/-- Closed-form evaluation of the bivariate half-plane Gaussian first-moment integral
(, `appendix.tex:123-141`). -/
theorem lemma_NN_4 {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (θ μ : ℝ) :
    ∫ x : ℝ, Real.exp (-σ₂ * x ^ 2) *
        (∫ t in Set.Ici (μ - x * θ), t * Real.exp (-σ₁ * t ^ 2)) =
      Real.sqrt Real.pi / (2 * σ₁ * Real.sqrt (σ₂ + σ₁ * θ ^ 2)) *
        Real.exp (-μ ^ 2 * (σ₁ * σ₂ / (σ₂ + σ₁ * θ ^ 2))) := by
  set A : ℝ := σ₂ + σ₁ * θ ^ 2
  have hA : 0 < A := by dsimp only [A]; positivity
  set x₀ : ℝ := σ₁ * θ * μ / A
  have hcongr :
      (fun x : ℝ ↦ Real.exp (-σ₂ * x ^ 2) *
          (∫ t in Set.Ici (μ - x * θ), t * Real.exp (-σ₁ * t ^ 2))) =
        fun x : ℝ ↦ (1 / (2 * σ₁) * Real.exp (-μ ^ 2 * (σ₁ * σ₂ / A))) *
          Real.exp (-A * (x - x₀) ^ 2) := by
    ext x
    rw [integral_Ici_mul_exp_neg_mul_sq hσ₁]
    have hexp : -σ₂ * x ^ 2 + (-σ₁ * (μ - x * θ) ^ 2) =
        -μ ^ 2 * (σ₁ * σ₂ / A) + (-A * (x - x₀) ^ 2) := by
      dsimp only [A, x₀]; field_simp [hA.ne']; ring
    calc
      Real.exp (-σ₂ * x ^ 2) * (1 / (2 * σ₁) * Real.exp (-σ₁ * (μ - x * θ) ^ 2))
        = 1 / (2 * σ₁) * Real.exp (-σ₂ * x ^ 2 + (-σ₁ * (μ - x * θ) ^ 2)) := by
          rw [Real.exp_add]; ring
      _ = (1 / (2 * σ₁) * Real.exp (-μ ^ 2 * (σ₁ * σ₂ / A))) * Real.exp (-A * (x - x₀) ^ 2) := by
          rw [hexp, Real.exp_add]; ring
  rw [hcongr, integral_const_mul, integral_exp_neg_mul_sub_sq]
  ring

/-! ### Lemma 6.2 and discrepancy witnesses -/

/-- Closed-form evaluation of the cross-moment half-plane Gaussian integral (,
`appendix.tex:17-36`), valid for all $\theta \in \mathbb{R}$. -/
theorem lemma_NN_2 {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (θ m : ℝ) :
    ∫ x : ℝ, Real.exp (-x ^ 2 / (2 * σ₁)) *
        (∫ t in Set.Ici (m - x * θ), t * x * Real.exp (-t ^ 2 / (2 * σ₂))) =
      Real.sqrt (2 * Real.pi) * θ * (σ₁ * σ₂ / (σ₂ + σ₁ * θ ^ 2)) ^ ((3 : ℝ) / 2) *
        m * Real.exp (-m ^ 2 / (2 * (σ₂ + σ₁ * θ ^ 2))) := by
  set S : ℝ := σ₂ + σ₁ * θ ^ 2
  have hS : 0 < S := by dsimp only [S]; positivity
  set A : ℝ := S / (2 * σ₁ * σ₂)
  have hA : 0 < A := by dsimp only [A]; positivity
  have hb : 0 < 1 / (2 * σ₂) := by positivity
  set x₀ : ℝ := σ₁ * θ * m / S
  have hcongr :
      (fun x : ℝ ↦ Real.exp (-x ^ 2 / (2 * σ₁)) *
          (∫ t in Set.Ici (m - x * θ), t * x * Real.exp (-t ^ 2 / (2 * σ₂)))) =
        fun x : ℝ ↦ (σ₂ * Real.exp (-m ^ 2 / (2 * S))) *
          (x * Real.exp (-A * (x - x₀) ^ 2)) := by
    ext x
    have hinner :
        (∫ t in Set.Ici (m - x * θ), t * x * Real.exp (-t ^ 2 / (2 * σ₂))) =
          x * (σ₂ * Real.exp (-(m - x * θ) ^ 2 / (2 * σ₂))) := by
      have hpull : (fun t : ℝ ↦ t * x * Real.exp (-t ^ 2 / (2 * σ₂))) =
          fun t : ℝ ↦ x * (t * Real.exp (-(1 / (2 * σ₂)) * t ^ 2)) := by
        ext t
        rw [show -t ^ 2 / (2 * σ₂) = -(1 / (2 * σ₂)) * t ^ 2 by ring]
        ring
      rw [hpull, integral_const_mul, integral_Ici_mul_exp_neg_mul_sq hb]
      congr 1
      rw [show 1 / (2 * (1 / (2 * σ₂))) = σ₂ by field_simp [hσ₂.ne']]
      congr 1
      ring
    rw [hinner]
    have hexp : -x ^ 2 / (2 * σ₁) + (-(m - x * θ) ^ 2 / (2 * σ₂)) =
        -m ^ 2 / (2 * S) + (-A * (x - x₀) ^ 2) := by
      dsimp only [A, S, x₀]; field_simp [hσ₁.ne', hσ₂.ne', hS.ne']; ring
    calc
      Real.exp (-x ^ 2 / (2 * σ₁)) * (x * (σ₂ * Real.exp (-(m - x * θ) ^ 2 / (2 * σ₂))))
        = σ₂ * x * Real.exp (-x ^ 2 / (2 * σ₁) + (-(m - x * θ) ^ 2 / (2 * σ₂))) := by
          rw [Real.exp_add]; ring
      _ = (σ₂ * Real.exp (-m ^ 2 / (2 * S))) * (x * Real.exp (-A * (x - x₀) ^ 2)) := by
          rw [hexp, Real.exp_add]; ring
  rw [hcongr, integral_const_mul, integral_mul_exp_neg_mul_sub_sq hA]
  set r : ℝ := σ₁ * σ₂ / S
  have hr : 0 < r := by dsimp only [r]; positivity
  have hsqrtA : Real.sqrt Real.pi / Real.sqrt A = Real.sqrt (2 * Real.pi) * Real.sqrt r := by
    have hA_eq : A = 1 / (2 * r) := by dsimp only [A, r]; field_simp [hσ₁.ne', hσ₂.ne', hS.ne']
    rw [hA_eq, Real.sqrt_div zero_le_one, Real.sqrt_one, div_div_eq_mul_div, div_one,
      Real.sqrt_mul zero_le_two, Real.sqrt_mul zero_le_two]
    ring
  have hrpow : r ^ ((3 : ℝ) / 2) = r * Real.sqrt r := by
    rw [show ((3 : ℝ) / 2) = (1 : ℝ) + 1 / 2 by norm_num, Real.rpow_add hr, Real.rpow_one,
      Real.sqrt_eq_rpow]
  rw [hsqrtA, hrpow]
  dsimp only [x₀, r]
  field_simp [hS.ne']

/-- Scaled bivariate Gaussian specialization of  (`appendix.tex:19, 271`) with
$\sigma_1 = b$, $\sigma_2 = (ab - c^2)/b$, $\theta = 1 + c/b$, and prefactor $2c/b$. -/
theorem lemma_NN_2_bivariate {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : |c| < Real.sqrt (a * b)) (m : ℝ) :
    ∫ x : ℝ, Real.exp (-x ^ 2 / (2 * b)) *
        (∫ t in Set.Ici (m - x * (1 + c / b)),
          2 * (c / b) * t * x * Real.exp (-t ^ 2 / (2 * ((a * b - c ^ 2) / b)))) =
      Real.sqrt (2 * Real.pi) * (2 * c * (b + c) / b ^ 2) *
        ((a * b - c ^ 2) / (a + b + 2 * c)) ^ ((3 : ℝ) / 2) *
        m * Real.exp (-m ^ 2 / (2 * (a + b + 2 * c))) := by
  have hdet : 0 < a * b - c ^ 2 := by
    have h1 := sq_lt_sq.mpr (hc.trans_eq (abs_of_nonneg (Real.sqrt_nonneg _)).symm)
    rw [Real.sq_sqrt (by positivity)] at h1
    linarith
  have hσ₂ : 0 < (a * b - c ^ 2) / b := div_pos hdet hb
  have hpull :
      (fun x : ℝ ↦ Real.exp (-x ^ 2 / (2 * b)) *
          (∫ t in Set.Ici (m - x * (1 + c / b)),
            2 * (c / b) * t * x * Real.exp (-t ^ 2 / (2 * ((a * b - c ^ 2) / b))))) =
        fun x : ℝ ↦ (2 * (c / b)) * (Real.exp (-x ^ 2 / (2 * b)) *
          (∫ t in Set.Ici (m - x * (1 + c / b)),
            t * x * Real.exp (-t ^ 2 / (2 * ((a * b - c ^ 2) / b))))) := by
    ext x
    have hin :
        (fun t : ℝ ↦ 2 * (c / b) * t * x * Real.exp (-t ^ 2 / (2 * ((a * b - c ^ 2) / b)))) =
          fun t : ℝ ↦ (2 * (c / b)) *
            (t * x * Real.exp (-t ^ 2 / (2 * ((a * b - c ^ 2) / b)))) := by
      ext t; ring
    rw [hin, integral_const_mul]
    ring
  rw [hpull, integral_const_mul, lemma_NN_2 hb hσ₂ (1 + c / b) m]
  have hS : (a * b - c ^ 2) / b + b * (1 + c / b) ^ 2 = a + b + 2 * c := by
    field_simp [hb.ne']; ring
  have hr : b * ((a * b - c ^ 2) / b) / (a + b + 2 * c) =
      (a * b - c ^ 2) / (a + b + 2 * c) := by
    congr 1; field_simp [hb.ne']
  rw [hS, hr]
  field_simp [hb.ne']

/-- Counterexample showing that the final expression printed in the proof of
(`appendix.tex:34`) does not match the integral for $\theta = 2$, $\sigma_1 = 1$, $\sigma_2 = 1$,
$m = 1$. -/
theorem not_lemma_NN_2_proof_rhs :
    ∃ θ > 0, ∃ σ₁ > 0, ∃ σ₂ > 0, ∃ m : ℝ,
      (∫ x : ℝ, Real.exp (-x ^ 2 / (2 * σ₁)) *
          (∫ t in Set.Ici (m - x * θ), t * x * Real.exp (-t ^ 2 / (2 * σ₂)))) ≠
        Real.sqrt (2 * Real.pi) * (σ₂ * σ₁ / (σ₂ + θ ^ 2)) ^ ((3 : ℝ) / 2) *
          m * Real.exp (-(σ₁ + σ₂ + θ ^ 2) / (2 * σ₂ * σ₁) * m ^ 2) := by
  refine ⟨2, by norm_num, 1, by norm_num, 1, by norm_num, 1, ?_⟩
  rw [lemma_NN_2 zero_lt_one zero_lt_one 2 1]
  have hp : 0 < Real.sqrt (2 * Real.pi) * ((1 : ℝ) / 5) ^ ((3 : ℝ) / 2) :=
    mul_pos (Real.sqrt_pos.mpr (mul_pos two_pos Real.pi_pos))
      (Real.rpow_pos_of_pos (by norm_num) _)
  have hexp : Real.exp (-3) < 2 * Real.exp (-(1 : ℝ) / 10) :=
    (Real.exp_lt_exp.mpr (by norm_num : (-3 : ℝ) < -(1 : ℝ) / 10)).trans
      (by linarith [Real.exp_pos (-(1 : ℝ) / 10)])
  have hlt :
      Real.sqrt (2 * Real.pi) * (1 * 1 / (1 + 2 ^ 2)) ^ ((3 : ℝ) / 2) *
          1 * Real.exp (-(1 + 1 + 2 ^ 2) / (2 * 1 * 1) * 1 ^ 2) <
        Real.sqrt (2 * Real.pi) * 2 * (1 * 1 / (1 + 1 * 2 ^ 2)) ^ ((3 : ℝ) / 2) *
          1 * Real.exp (-1 ^ 2 / (2 * (1 + 1 * 2 ^ 2))) := by
    have hl :
        Real.sqrt (2 * Real.pi) * (1 * 1 / (1 + 2 ^ 2)) ^ ((3 : ℝ) / 2) *
            1 * Real.exp (-(1 + 1 + 2 ^ 2) / (2 * 1 * 1) * 1 ^ 2) =
          (Real.sqrt (2 * Real.pi) * ((1 : ℝ) / 5) ^ ((3 : ℝ) / 2)) * Real.exp (-3) := by
      norm_num
    have hr :
        Real.sqrt (2 * Real.pi) * 2 * (1 * 1 / (1 + 1 * 2 ^ 2)) ^ ((3 : ℝ) / 2) *
            1 * Real.exp (-1 ^ 2 / (2 * (1 + 1 * 2 ^ 2))) =
          (Real.sqrt (2 * Real.pi) * ((1 : ℝ) / 5) ^ ((3 : ℝ) / 2)) *
            (2 * Real.exp (-(1 : ℝ) / 10)) := by
      norm_num; ring
    rw [hl, hr]
    exact mul_lt_mul_of_pos_left hexp hp
  exact hlt.ne'

/-- Counterexample showing that at $a = 4$, $b = 1$, $c = 1$, $m = 1$ (satisfying $a > 0$,
$b > 0$, $|c| < \sqrt{ab}$, and $\theta = 1 + c/b > 0$), the unscaled LHS integral of
 (`appendix.tex:19`) differs from the printed RHS by the missing factor
$2c/b = 2$. -/
theorem not_lemma_NN_2_statement_specialized :
    ∃ a > 0, ∃ b > 0, ∃ c : ℝ, |c| < Real.sqrt (a * b) ∧ 0 < 1 + c / b ∧
      ∃ m : ℝ,
        (∫ x : ℝ, Real.exp (-x ^ 2 / (2 * b)) *
            (∫ t in Set.Ici (m - x * (1 + c / b)),
              t * x * Real.exp (-t ^ 2 / (2 * ((a * b - c ^ 2) / b))))) ≠
          Real.sqrt (2 * Real.pi) * (2 * c * (b + c) / b ^ 2) *
            ((a * b - c ^ 2) / (a + b + 2 * c)) ^ ((3 : ℝ) / 2) *
            m * Real.exp (-m ^ 2 / (2 * (a + b + 2 * c))) := by
  refine ⟨4, by norm_num, 1, by norm_num, 1, ?_, by norm_num, 1, ?_⟩
  · rw [abs_of_pos zero_lt_one, show (4 : ℝ) * 1 = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    norm_num
  · rw [lemma_NN_2 zero_lt_one (by norm_num : (0 : ℝ) < (4 * 1 - 1 ^ 2) / 1) (1 + 1 / 1) 1]
    have hp : 0 < Real.sqrt (2 * Real.pi) * ((3 : ℝ) / 7) ^ ((3 : ℝ) / 2) *
        Real.exp (-(1 : ℝ) / 14) :=
      mul_pos
        (mul_pos (Real.sqrt_pos.mpr (mul_pos two_pos Real.pi_pos))
          (Real.rpow_pos_of_pos (by norm_num) _))
        (Real.exp_pos _)
    intro heq
    have hl :
        Real.sqrt (2 * Real.pi) * (1 + 1 / 1) *
            (1 * ((4 * 1 - 1 ^ 2) / 1) / ((4 * 1 - 1 ^ 2) / 1 + 1 * (1 + 1 / 1) ^ 2)) ^
              ((3 : ℝ) / 2) * 1 *
            Real.exp (-1 ^ 2 / (2 * ((4 * 1 - 1 ^ 2) / 1 + 1 * (1 + 1 / 1) ^ 2))) =
          2 * (Real.sqrt (2 * Real.pi) * ((3 : ℝ) / 7) ^ ((3 : ℝ) / 2) *
            Real.exp (-(1 : ℝ) / 14)) := by
      norm_num; ring
    have hr :
        Real.sqrt (2 * Real.pi) * (2 * 1 * (1 + 1) / 1 ^ 2) *
            ((4 * 1 - 1 ^ 2) / (4 + 1 + 2 * 1)) ^ ((3 : ℝ) / 2) * 1 *
            Real.exp (-1 ^ 2 / (2 * (4 + 1 + 2 * 1))) =
          4 * (Real.sqrt (2 * Real.pi) * ((3 : ℝ) / 7) ^ ((3 : ℝ) / 2) *
            Real.exp (-(1 : ℝ) / 14)) := by
      norm_num; ring
    linarith

/-! ### Lemma 6.3: half-plane decomposition and asymptotic expansion -/

private lemma integral_Ioi_exp_neg_half_mul_sq {b : ℝ} (hb : 0 < b) (a : ℝ) :
    ∫ t in Set.Ioi a, Real.exp (-(b / 2) * t ^ 2) =
      Real.sqrt (2 * Real.pi / b) * gaussianQ (Real.sqrt b * a) := by
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have hcomp := integral_comp_mul_left_Ioi (fun u : ℝ ↦ Real.exp (-u ^ 2 / 2)) a hsb
  have hlhs : (fun t : ℝ ↦ Real.exp (-(Real.sqrt b * t) ^ 2 / 2)) =
      fun t : ℝ ↦ Real.exp (-(b / 2) * t ^ 2) := by
    ext t; rw [mul_pow, Real.sq_sqrt hb.le]; ring_nf
  rw [hlhs, smul_eq_mul] at hcomp
  rw [hcomp, gaussianQ_def, Real.sqrt_div (mul_nonneg zero_le_two Real.pi_nonneg)]
  field_simp [hsb.ne', (Real.sqrt_pos.mpr (mul_pos two_pos Real.pi_pos)).ne']

private lemma integrable_exp_mul_gaussianQ {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (θ u : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (-(σ₁ / 2) * x ^ 2) *
      (Real.sqrt (2 * Real.pi / σ₂) * gaussianQ (Real.sqrt σ₂ * (u - x * θ)))) := by
  refine ((integrable_exp_neg_mul_sq (half_pos hσ₁)).const_mul
    (Real.sqrt (2 * Real.pi / σ₂))).mono' ?_ ?_
  · refine Continuous.aestronglyMeasurable ?_
    exact (Real.continuous_exp.comp (by fun_prop)).mul
      (continuous_const.mul (continuous_gaussianQ.comp (by fun_prop)))
  · refine Eventually.of_forall fun x ↦ ?_
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
      (mul_nonneg (Real.sqrt_nonneg _) (gaussianQ_nonneg _)))]
    calc
      Real.exp (-(σ₁ / 2) * x ^ 2) *
          (Real.sqrt (2 * Real.pi / σ₂) * gaussianQ (Real.sqrt σ₂ * (u - x * θ)))
        ≤ Real.exp (-(σ₁ / 2) * x ^ 2) * (Real.sqrt (2 * Real.pi / σ₂) * 1) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (gaussianQ_lt_one _).le (Real.sqrt_nonneg _))
            (Real.exp_pos _).le
      _ = Real.sqrt (2 * Real.pi / σ₂) * Real.exp (-(σ₁ / 2) * x ^ 2) := by ring

private lemma integral_Ici_sq_mul_exp_neg_half_mul_sq {σ₂ : ℝ} (hσ₂ : 0 < σ₂) (a : ℝ) :
    ∫ t in Set.Ici a, t ^ 2 * Real.exp (-(σ₂ / 2) * t ^ 2) =
      a / σ₂ * Real.exp (-(σ₂ / 2) * a ^ 2) +
        1 / σ₂ * ∫ t in Set.Ioi a, Real.exp (-(σ₂ / 2) * t ^ 2) := by
  rw [integral_Ici_eq_integral_Ioi]
  have hb : 0 < σ₂ / 2 := half_pos hσ₂
  let F : ℝ → ℝ := fun t ↦ -(t / σ₂) * Real.exp (-(σ₂ / 2) * t ^ 2)
  let f' : ℝ → ℝ := fun t ↦
    t ^ 2 * Real.exp (-(σ₂ / 2) * t ^ 2) - 1 / σ₂ * Real.exp (-(σ₂ / 2) * t ^ 2)
  have hderiv : ∀ t ∈ Set.Ici a, HasDerivAt F (f' t) t := by
    intro t _
    have hlin : HasDerivAt (fun u : ℝ ↦ -(u / σ₂)) (-(1 / σ₂)) t := by
      simpa [neg_div] using ((hasDerivAt_id t).div_const σ₂).fun_neg
    have hq : HasDerivAt (fun u : ℝ ↦ -(σ₂ / 2) * u ^ 2) (-σ₂ * t) t := by
      simpa using ((hasDerivAt_pow 2 t).const_mul (-(σ₂ / 2))).congr_deriv (by ring)
    refine (hlin.fun_mul hq.exp).congr_deriv ?_
    dsimp only [f']; field_simp [hσ₂.ne']; ring
  have hint1 : IntegrableOn (fun t : ℝ ↦ t ^ 2 * Real.exp (-(σ₂ / 2) * t ^ 2)) (Set.Ioi a) := by
    simpa only [Real.rpow_ofNat] using
      (integrable_rpow_mul_exp_neg_mul_sq hb (s := (2 : ℝ)) (by norm_num)).integrableOn
  have hint2 : IntegrableOn (fun t : ℝ ↦ 1 / σ₂ * Real.exp (-(σ₂ / 2) * t ^ 2)) (Set.Ioi a) :=
    ((integrable_exp_neg_mul_sq hb).const_mul (1 / σ₂)).integrableOn
  have hlim : Tendsto F atTop (𝓝 0) := by
    have hm : Tendsto (fun t : ℝ ↦ -(1 / σ₂) * (t ^ 1 * Real.exp (-(σ₂ / 2) * t ^ 2)))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using
        tendsto_const_nhds.mul (tendsto_pow_mul_exp_neg_mul_sq_zero hb 1)
    exact hm.congr fun t ↦ by dsimp only [F]; ring
  have hibp := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (hint1.sub hint2) hlim
  rw [show f' = fun t ↦ t ^ 2 * Real.exp (-(σ₂ / 2) * t ^ 2) -
      1 / σ₂ * Real.exp (-(σ₂ / 2) * t ^ 2) from rfl,
    integral_sub hint1 hint2, integral_const_mul] at hibp
  dsimp only [F] at hibp
  linarith

private lemma integral_half_plane_gaussian {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (θ μ : ℝ) :
    ∫ x : ℝ, Real.exp (-(σ₁ / 2) * x ^ 2) *
        (∫ t in Set.Ioi (μ - x * θ), Real.exp (-(σ₂ / 2) * t ^ 2)) =
      Real.sqrt (2 * Real.pi / (σ₁ + θ ^ 2 * σ₂)) *
        ∫ z in Set.Ioi μ, Real.exp (-(σ₁ * σ₂ / (2 * (σ₁ + θ ^ 2 * σ₂))) * z ^ 2) := by
  set S : ℝ := σ₁ + θ ^ 2 * σ₂
  have hS : 0 < S := by dsimp only [S]; positivity
  set c : ℝ := σ₁ * σ₂ / S
  have hc : 0 < c := by dsimp only [c]; positivity
  let F : ℝ → ℝ → ℝ := fun u x ↦
    Real.exp (-(σ₁ / 2) * x ^ 2) *
      (Real.sqrt (2 * Real.pi / σ₂) * gaussianQ (Real.sqrt σ₂ * (u - x * θ)))
  let F' : ℝ → ℝ → ℝ := fun u x ↦
    -Real.exp (-(σ₁ / 2) * x ^ 2 - (σ₂ / 2) * (u - x * θ) ^ 2)
  let H : ℝ → ℝ := fun u ↦ ∫ x : ℝ, F u x
  let G : ℝ → ℝ := fun u ↦
    Real.sqrt (2 * Real.pi / S) * (Real.sqrt (2 * Real.pi / c) * gaussianQ (Real.sqrt c * u))
  have hH_eq :
      (∫ x : ℝ, Real.exp (-(σ₁ / 2) * x ^ 2) *
          (∫ t in Set.Ioi (μ - x * θ), Real.exp (-(σ₂ / 2) * t ^ 2))) = H μ := by
    dsimp only [H, F]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only; rw [integral_Ioi_exp_neg_half_mul_sq hσ₂])
  have hG_eq :
      Real.sqrt (2 * Real.pi / S) *
        (∫ z in Set.Ioi μ, Real.exp (-(σ₁ * σ₂ / (2 * S)) * z ^ 2)) = G μ := by
    dsimp only [G]
    rw [show -(σ₁ * σ₂ / (2 * S)) = -(c / 2) by dsimp only [c]; ring,
      integral_Ioi_exp_neg_half_mul_sq hc]
  rw [hH_eq, hG_eq]
  have hdom : Integrable (fun x : ℝ ↦ Real.exp (-(σ₁ / 2) * x ^ 2)) :=
    integrable_exp_neg_mul_sq (half_pos hσ₁)
  have hF_int : ∀ u : ℝ, Integrable (F u) := fun u ↦ integrable_exp_mul_gaussianQ hσ₁ θ u
  have hF_deriv : ∀ u x : ℝ, HasDerivAt (fun v ↦ F v x) (F' u x) u := by
    intro u x
    have hinner : HasDerivAt (fun v : ℝ ↦ Real.sqrt σ₂ * (v - x * θ)) (Real.sqrt σ₂) u := by
      simpa using ((hasDerivAt_id u).sub_const (x * θ)).const_mul (Real.sqrt σ₂)
    have hq := (hasDerivAt_gaussianQ (Real.sqrt σ₂ * (u - x * θ))).comp u hinner
    refine ((hq.const_mul (Real.sqrt (2 * Real.pi / σ₂))).const_mul
      (Real.exp (-(σ₁ / 2) * x ^ 2))).congr_deriv ?_
    dsimp only [F']
    rw [TauCeti.Probability.gaussianPDFReal_zero_one, mul_pow, Real.sq_sqrt hσ₂.le,
      Real.sqrt_div (mul_nonneg zero_le_two Real.pi_nonneg)]
    have hs2pi : Real.sqrt (2 * Real.pi) ≠ 0 :=
      (Real.sqrt_pos.mpr (mul_pos two_pos Real.pi_pos)).ne'
    have hsσ2 : Real.sqrt σ₂ ≠ 0 := (Real.sqrt_pos.mpr hσ₂).ne'
    have hexp : Real.exp (-(σ₁ / 2) * x ^ 2) * Real.exp (-(σ₂ * (u - x * θ) ^ 2 / 2)) =
        Real.exp (-(σ₁ / 2) * x ^ 2 - (σ₂ / 2) * (u - x * θ) ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    calc
      Real.exp (-(σ₁ / 2) * x ^ 2) *
          (Real.sqrt (2 * Real.pi) / Real.sqrt σ₂ *
            (-((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(σ₂ * (u - x * θ) ^ 2 / 2))) *
              Real.sqrt σ₂))
        = -(Real.exp (-(σ₁ / 2) * x ^ 2) * Real.exp (-(σ₂ * (u - x * θ) ^ 2 / 2))) := by
          field_simp [hs2pi, hsσ2]
      _ = -Real.exp (-(σ₁ / 2) * x ^ 2 - (σ₂ / 2) * (u - x * θ) ^ 2) := by rw [hexp]
  have hH_deriv : ∀ u : ℝ,
      HasDerivAt H (-Real.sqrt (2 * Real.pi / S) * Real.exp (-(c / 2) * u ^ 2)) u := by
    intro u
    have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.univ) (x₀ := u)
      (F := F) (F' := F') (bound := fun x ↦ Real.exp (-(σ₁ / 2) * x ^ 2))
      univ_mem
      (Eventually.of_forall fun v ↦ (hF_int v).aestronglyMeasurable)
      (hF_int u)
      (Continuous.aestronglyMeasurable
        (by dsimp only [F']; exact (Real.continuous_exp.comp (by fun_prop)).neg))
      (Eventually.of_forall fun x v _ ↦ by
        change ‖-Real.exp (-(σ₁ / 2) * x ^ 2 - (σ₂ / 2) * (v - x * θ) ^ 2)‖ ≤ _
        rw [norm_neg, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (v - x * θ)]))
      hdom
      (Eventually.of_forall fun x v _ ↦ hF_deriv v x)
    refine hd.2.congr_deriv ?_
    set x₀ : ℝ := u * σ₂ * θ / S
    have hf' : F' u = fun x : ℝ ↦
        (-Real.exp (-(c / 2) * u ^ 2)) * Real.exp (-(S / 2) * (x - x₀) ^ 2) := by
      ext x
      change -Real.exp (-(σ₁ / 2) * x ^ 2 - (σ₂ / 2) * (u - x * θ) ^ 2) = _
      have hexp : -(σ₁ / 2) * x ^ 2 - (σ₂ / 2) * (u - x * θ) ^ 2 =
          -(c / 2) * u ^ 2 + (-(S / 2) * (x - x₀) ^ 2) := by
        dsimp only [c, S, x₀]; field_simp [hS.ne']; ring
      rw [hexp, Real.exp_add]
      ring
    rw [hf', integral_const_mul, integral_exp_neg_mul_sub_sq,
      Real.sqrt_div hS.le, Real.sqrt_div (mul_nonneg zero_le_two Real.pi_nonneg),
      Real.sqrt_mul zero_le_two]
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    have hsS : Real.sqrt S ≠ 0 := (Real.sqrt_pos.mpr hS).ne'
    field_simp [hs2, hsS]
  have hG_deriv : ∀ u : ℝ,
      HasDerivAt G (-Real.sqrt (2 * Real.pi / S) * Real.exp (-(c / 2) * u ^ 2)) u := by
    intro u
    have hinner : HasDerivAt (fun v : ℝ ↦ Real.sqrt c * v) (Real.sqrt c) u := by
      simpa using (hasDerivAt_id u).const_mul (Real.sqrt c)
    have hq := (hasDerivAt_gaussianQ (Real.sqrt c * u)).comp u hinner
    refine ((hq.const_mul (Real.sqrt (2 * Real.pi / c))).const_mul
      (Real.sqrt (2 * Real.pi / S))).congr_deriv ?_
    rw [TauCeti.Probability.gaussianPDFReal_zero_one, mul_pow, Real.sq_sqrt hc.le,
      Real.sqrt_div (mul_nonneg zero_le_two Real.pi_nonneg) c,
      show -(c * u ^ 2 / 2) = -(c / 2) * u ^ 2 by ring]
    have hs2pi : Real.sqrt (2 * Real.pi) ≠ 0 :=
      (Real.sqrt_pos.mpr (mul_pos two_pos Real.pi_pos)).ne'
    have hsc : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
    field_simp [hs2pi, hsc]
  have hdiff_zero : ∀ u : ℝ, HasDerivAt (fun v ↦ H v - G v) 0 u := fun u ↦ by
    simpa using (hH_deriv u).fun_sub (hG_deriv u)
  have hconst : ∀ u v : ℝ, H u - G u = H v - G v :=
    is_const_of_deriv_eq_zero (fun u ↦ (hdiff_zero u).differentiableAt)
      (fun u ↦ (hdiff_zero u).deriv)
  have hH_lim : Tendsto H atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) by simp]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x ↦ Real.sqrt (2 * Real.pi / σ₂) * Real.exp (-(σ₁ / 2) * x ^ 2))
      (Eventually.of_forall fun u ↦ (hF_int u).aestronglyMeasurable)
      (Eventually.of_forall fun u ↦ Eventually.of_forall fun x ↦ by
        change ‖Real.exp (-(σ₁ / 2) * x ^ 2) *
          (Real.sqrt (2 * Real.pi / σ₂) * gaussianQ (Real.sqrt σ₂ * (u - x * θ)))‖ ≤ _
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
          (mul_nonneg (Real.sqrt_nonneg _) (gaussianQ_nonneg _)))]
        calc
          Real.exp (-(σ₁ / 2) * x ^ 2) *
              (Real.sqrt (2 * Real.pi / σ₂) * gaussianQ (Real.sqrt σ₂ * (u - x * θ)))
            ≤ Real.exp (-(σ₁ / 2) * x ^ 2) * (Real.sqrt (2 * Real.pi / σ₂) * 1) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (gaussianQ_lt_one _).le (Real.sqrt_nonneg _))
                (Real.exp_pos _).le
          _ = Real.sqrt (2 * Real.pi / σ₂) * Real.exp (-(σ₁ / 2) * x ^ 2) := by ring)
      (hdom.const_mul _)
      (Eventually.of_forall fun x ↦ ?_)
    have hsub_top : Tendsto (fun u : ℝ ↦ u - x * θ) atTop atTop :=
      (tendsto_atTop_add_const_right atTop (-(x * θ)) tendsto_id).congr
        fun u ↦ (sub_eq_add_neg u (x * θ)).symm
    have hlin : Tendsto (fun u : ℝ ↦ Real.sqrt σ₂ * (u - x * θ)) atTop atTop :=
      Tendsto.const_mul_atTop (Real.sqrt_pos.mpr hσ₂) hsub_top
    have hq0 : Tendsto (fun u : ℝ ↦ gaussianQ (Real.sqrt σ₂ * (u - x * θ))) atTop (𝓝 0) :=
      tendsto_gaussianQ_atTop.comp hlin
    simpa only [F, mul_zero] using tendsto_const_nhds.mul (tendsto_const_nhds.mul hq0)
  have hG_lim : Tendsto G atTop (𝓝 0) := by
    have hq0 : Tendsto (fun u : ℝ ↦ gaussianQ (Real.sqrt c * u)) atTop (𝓝 0) :=
      tendsto_gaussianQ_atTop.comp (Tendsto.const_mul_atTop (Real.sqrt_pos.mpr hc) tendsto_id)
    simpa only [G, mul_zero] using tendsto_const_nhds.mul (tendsto_const_nhds.mul hq0)
  have hsub_lim : Tendsto (fun v ↦ H v - G v) atTop (𝓝 0) := by
    simpa using hH_lim.sub hG_lim
  have heq0 : H μ - G μ = 0 :=
    tendsto_nhds_unique tendsto_const_nhds (hsub_lim.congr fun v ↦ hconst v μ)
  linarith

/-- Exact decomposition of the second-moment half-plane Gaussian integral into $\mathfrak{I}_2 +
\mathfrak{A}$ (`appendix.tex:59, 91, 110`). -/
theorem lemma_NN_3_decomp {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (θ μ : ℝ) :
    ∫ x : ℝ, Real.exp (-(σ₁ / 2) * x ^ 2) *
        (∫ t in Set.Ici (μ - x * θ), t ^ 2 * Real.exp (-(σ₂ / 2) * t ^ 2)) =
      Real.sqrt (2 * Real.pi) / Real.sqrt (σ₁ + θ ^ 2 * σ₂) *
          Real.exp (-μ ^ 2 * σ₂ * σ₁ / (2 * (σ₁ + θ ^ 2 * σ₂))) *
          (μ * σ₁ / (σ₂ * (σ₁ + θ ^ 2 * σ₂))) +
        1 / σ₂ * Real.sqrt (2 * Real.pi / (σ₁ + θ ^ 2 * σ₂)) *
          ∫ z in Set.Ioi μ,
            Real.exp (-(σ₁ * σ₂ / (2 * (σ₁ + θ ^ 2 * σ₂))) * z ^ 2) := by
  set S : ℝ := σ₁ + θ ^ 2 * σ₂
  have hS : 0 < S := by dsimp only [S]; positivity
  set x₀ : ℝ := μ * σ₂ * θ / S
  let f₁ : ℝ → ℝ := fun x ↦
    Real.exp (-(σ₁ / 2) * x ^ 2) *
      ((μ - x * θ) / σ₂ * Real.exp (-(σ₂ / 2) * (μ - x * θ) ^ 2))
  let f₂ : ℝ → ℝ := fun x ↦
    Real.exp (-(σ₁ / 2) * x ^ 2) *
      (1 / σ₂ * ∫ t in Set.Ioi (μ - x * θ), Real.exp (-(σ₂ / 2) * t ^ 2))
  have hf₁_eq : f₁ = fun x : ℝ ↦
      Real.exp (-μ ^ 2 * σ₂ * σ₁ / (2 * S)) *
        ((μ / σ₂) * Real.exp (-(S / 2) * (x - x₀) ^ 2) -
          (θ / σ₂) * (x * Real.exp (-(S / 2) * (x - x₀) ^ 2))) := by
    ext x
    dsimp only [f₁]
    have hexp : -(σ₁ / 2) * x ^ 2 + (-(σ₂ / 2) * (μ - x * θ) ^ 2) =
        -μ ^ 2 * σ₂ * σ₁ / (2 * S) + (-(S / 2) * (x - x₀) ^ 2) := by
      dsimp only [S, x₀]; field_simp [hS.ne']; ring
    have hprod : Real.exp (-(σ₁ / 2) * x ^ 2) * Real.exp (-(σ₂ / 2) * (μ - x * θ) ^ 2) =
        Real.exp (-μ ^ 2 * σ₂ * σ₁ / (2 * S)) * Real.exp (-(S / 2) * (x - x₀) ^ 2) := by
      rw [← Real.exp_add, hexp, Real.exp_add]
    calc
      Real.exp (-(σ₁ / 2) * x ^ 2) *
          ((μ - x * θ) / σ₂ * Real.exp (-(σ₂ / 2) * (μ - x * θ) ^ 2))
        = ((μ - x * θ) / σ₂) *
            (Real.exp (-μ ^ 2 * σ₂ * σ₁ / (2 * S)) * Real.exp (-(S / 2) * (x - x₀) ^ 2)) := by
          rw [← hprod]; ring
      _ = Real.exp (-μ ^ 2 * σ₂ * σ₁ / (2 * S)) *
            ((μ / σ₂) * Real.exp (-(S / 2) * (x - x₀) ^ 2) -
              (θ / σ₂) * (x * Real.exp (-(S / 2) * (x - x₀) ^ 2))) := by ring
  have hint_exp : Integrable (fun x : ℝ ↦ Real.exp (-(S / 2) * (x - x₀) ^ 2)) :=
    (integrable_exp_neg_mul_sq (half_pos hS)).comp_sub_right x₀
  have hint_xexp : Integrable (fun x : ℝ ↦ x * Real.exp (-(S / 2) * (x - x₀) ^ 2)) := by
    have hsub : (fun x : ℝ ↦ x * Real.exp (-(S / 2) * (x - x₀) ^ 2)) =
        fun x : ℝ ↦ (x - x₀) * Real.exp (-(S / 2) * (x - x₀) ^ 2) +
          x₀ * Real.exp (-(S / 2) * (x - x₀) ^ 2) := by
      ext x; ring
    rw [hsub]
    exact ((integrable_mul_exp_neg_mul_sq (half_pos hS)).comp_sub_right x₀).add
      (hint_exp.const_mul x₀)
  have hf₁_int : Integrable f₁ := by
    rw [hf₁_eq]
    exact ((hint_exp.const_mul (μ / σ₂)).sub (hint_xexp.const_mul (θ / σ₂))).const_mul _
  have hf₂_int : Integrable f₂ := by
    have hf₂_eq : f₂ = fun x ↦ (1 / σ₂) * (Real.exp (-(σ₁ / 2) * x ^ 2) *
        (Real.sqrt (2 * Real.pi / σ₂) * gaussianQ (Real.sqrt σ₂ * (μ - x * θ)))) := by
      ext x; dsimp only [f₂]; rw [integral_Ioi_exp_neg_half_mul_sq hσ₂]; ring
    rw [hf₂_eq]
    exact (integrable_exp_mul_gaussianQ hσ₁ θ μ).const_mul (1 / σ₂)
  have hsplit :
      (fun x : ℝ ↦ Real.exp (-(σ₁ / 2) * x ^ 2) *
          (∫ t in Set.Ici (μ - x * θ), t ^ 2 * Real.exp (-(σ₂ / 2) * t ^ 2))) =
        fun x : ℝ ↦ f₁ x + f₂ x := by
    ext x; rw [integral_Ici_sq_mul_exp_neg_half_mul_sq hσ₂]; dsimp only [f₁, f₂]; ring
  rw [hsplit, integral_add hf₁_int hf₂_int]
  congr 1
  · rw [hf₁_eq, integral_const_mul,
      integral_sub (hint_exp.const_mul _) (hint_xexp.const_mul _),
      integral_const_mul, integral_const_mul,
      integral_exp_neg_mul_sub_sq,
      integral_mul_exp_neg_mul_sub_sq (half_pos hS)]
    have hsqrt : Real.sqrt Real.pi / Real.sqrt (S / 2) =
        Real.sqrt (2 * Real.pi) / Real.sqrt S := by
      rw [Real.sqrt_div hS.le, Real.sqrt_mul zero_le_two]
      have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
      have hsS : Real.sqrt S ≠ 0 := (Real.sqrt_pos.mpr hS).ne'
      field_simp [hs2, hsS]
    rw [hsqrt]
    dsimp only [x₀, S]
    field_simp [hσ₂.ne', hS.ne', (Real.sqrt_pos.mpr hS).ne']
    ring
  · have hf₂_pull : f₂ = fun x ↦ (1 / σ₂) * (Real.exp (-(σ₁ / 2) * x ^ 2) *
        ∫ t in Set.Ioi (μ - x * θ), Real.exp (-(σ₂ / 2) * t ^ 2)) := by
      ext x; dsimp only [f₂]; ring
    rw [hf₂_pull, integral_const_mul, integral_half_plane_gaussian hσ₁ hσ₂ θ μ]
    ring

/-- Asymptotic expansion of the second-moment half-plane Gaussian integral as $\mu \to +\infty$
(, `appendix.tex:38-121`), valid for all $\theta \in \mathbb{R}$. -/
theorem lemma_NN_3 {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (θ : ℝ) :
    (fun μ ↦
      (∫ x : ℝ, Real.exp (-(σ₁ / 2) * x ^ 2) *
          (∫ t in Set.Ici (μ - x * θ), t ^ 2 * Real.exp (-(σ₂ / 2) * t ^ 2))) -
        Real.sqrt (2 * Real.pi) / Real.sqrt (σ₁ + θ ^ 2 * σ₂) *
          Real.exp (-μ ^ 2 * σ₂ * σ₁ / (2 * (σ₁ + θ ^ 2 * σ₂))) *
          (μ * σ₁ / (σ₂ * (σ₁ + θ ^ 2 * σ₂)) +
            (σ₂ * θ ^ 2 + σ₁) / (σ₁ * σ₂ ^ 2 * μ) *
              (1 - (σ₂ * θ ^ 2 + σ₁) / (μ ^ 2 * σ₁ * σ₂) +
                3 * (σ₂ * θ ^ 2 + σ₁) ^ 2 / (μ ^ 4 * σ₁ ^ 2 * σ₂ ^ 2)))) =o[atTop]
      (fun μ ↦ Real.exp (-μ ^ 2 * σ₂ * σ₁ / (2 * (σ₁ + θ ^ 2 * σ₂))) * μ ^ (-6 : ℤ)) := by
  set S : ℝ := σ₁ + θ ^ 2 * σ₂
  have hS : 0 < S := by dsimp only [S]; positivity
  set c : ℝ := σ₁ * σ₂ / S
  have hc : 0 < c := by dsimp only [c]; positivity
  set k : ℝ := Real.sqrt c
  have hk : 0 < k := Real.sqrt_pos.mpr hc
  refine (isLittleO_iff_tendsto' ?_).mpr ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with μ hμ h0
    exact absurd h0 (mul_pos (Real.exp_pos _) (zpow_pos hμ _)).ne'
  · have hm3 := (isLittleO_iff_tendsto' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz h0
      exact absurd h0 (by positivity))).mp millsRatio_asymptotic_three
    have hcomp : Tendsto
        (fun μ : ℝ ↦ (millsRatio (k * μ) -
            (1 / (k * μ) - 1 / (k * μ) ^ 3 + 3 / (k * μ) ^ 5)) / (1 / (k * μ) ^ 6))
        atTop (𝓝 0) :=
      hm3.comp (Tendsto.const_mul_atTop hk tendsto_id)
    set C : ℝ := Real.sqrt (2 * Real.pi) / Real.sqrt S / (σ₂ * k ^ 7)
    have hscaled : Tendsto
        (fun μ : ℝ ↦ C * ((millsRatio (k * μ) -
            (1 / (k * μ) - 1 / (k * μ) ^ 3 + 3 / (k * μ) ^ 5)) / (1 / (k * μ) ^ 6)))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul hcomp
    refine hscaled.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with μ hμ
    have hdec := lemma_NN_3_decomp hσ₁ hσ₂ θ μ
    change (∫ x : ℝ, Real.exp (-(σ₁ / 2) * x ^ 2) *
        (∫ t in Set.Ici (μ - x * θ), t ^ 2 * Real.exp (-(σ₂ / 2) * t ^ 2))) =
      Real.sqrt (2 * Real.pi) / Real.sqrt S *
          Real.exp (-μ ^ 2 * σ₂ * σ₁ / (2 * S)) * (μ * σ₁ / (σ₂ * S)) +
        1 / σ₂ * Real.sqrt (2 * Real.pi / S) *
          ∫ z in Set.Ioi μ, Real.exp (-(σ₁ * σ₂ / (2 * S)) * z ^ 2) at hdec
    change _ = ((∫ x : ℝ, Real.exp (-(σ₁ / 2) * x ^ 2) *
        (∫ t in Set.Ici (μ - x * θ), t ^ 2 * Real.exp (-(σ₂ / 2) * t ^ 2))) -
      Real.sqrt (2 * Real.pi) / Real.sqrt S *
        Real.exp (-μ ^ 2 * σ₂ * σ₁ / (2 * S)) *
        (μ * σ₁ / (σ₂ * S) +
          (σ₂ * θ ^ 2 + σ₁) / (σ₁ * σ₂ ^ 2 * μ) *
            (1 - (σ₂ * θ ^ 2 + σ₁) / (μ ^ 2 * σ₁ * σ₂) +
              3 * (σ₂ * θ ^ 2 + σ₁) ^ 2 / (μ ^ 4 * σ₁ ^ 2 * σ₂ ^ 2)))) /
      (Real.exp (-μ ^ 2 * σ₂ * σ₁ / (2 * S)) * μ ^ (-6 : ℤ))
    rw [hdec]
    have htail :
        (∫ z in Set.Ioi μ, Real.exp (-(σ₁ * σ₂ / (2 * S)) * z ^ 2)) =
          1 / k * Real.exp (-μ ^ 2 * σ₂ * σ₁ / (2 * S)) * millsRatio (k * μ) := by
      rw [show -(σ₁ * σ₂ / (2 * S)) = -(c / 2) by dsimp only [c]; ring,
        integral_Ioi_exp_neg_half_mul_sq hc, gaussianQ_eq_millsRatio_mul_gaussianPDFReal,
        TauCeti.Probability.gaussianPDFReal_zero_one,
        Real.sqrt_div (mul_nonneg zero_le_two Real.pi_nonneg) c]
      have hs2pi : Real.sqrt (2 * Real.pi) ≠ 0 :=
        (Real.sqrt_pos.mpr (mul_pos two_pos Real.pi_pos)).ne'
      change _ = 1 / k * Real.exp (-μ ^ 2 * σ₂ * σ₁ / (2 * S)) * millsRatio (k * μ)
      have hkc : Real.sqrt c = k := rfl
      rw [hkc]
      have hexp : -((k * μ) ^ 2 / 2) = -μ ^ 2 * σ₂ * σ₁ / (2 * S) := by
        rw [mul_pow, show k ^ 2 = c from Real.sq_sqrt hc.le]
        dsimp only [c]; ring
      rw [hexp]
      field_simp [hs2pi, hk.ne']
    rw [htail, Real.sqrt_div (mul_nonneg zero_le_two Real.pi_nonneg) S]
    have hexp_ne : Real.exp (-μ ^ 2 * σ₂ * σ₁ / (2 * S)) ≠ 0 := (Real.exp_pos _).ne'
    have hzp : μ ^ (-6 : ℤ) = 1 / μ ^ 6 := by
      rw [show (-6 : ℤ) = -((6 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, one_div]
    rw [hzp]
    have hpoly :
        (σ₂ * θ ^ 2 + σ₁) / (σ₁ * σ₂ ^ 2 * μ) *
            (1 - (σ₂ * θ ^ 2 + σ₁) / (μ ^ 2 * σ₁ * σ₂) +
              3 * (σ₂ * θ ^ 2 + σ₁) ^ 2 / (μ ^ 4 * σ₁ ^ 2 * σ₂ ^ 2)) =
          1 / (σ₂ * k) * (1 / (k * μ) - 1 / (k * μ) ^ 3 + 3 / (k * μ) ^ 5) := by
      have hk2 : k ^ 2 = σ₁ * σ₂ / S := Real.sq_sqrt hc.le
      have hk6 : k ^ 6 = (σ₁ * σ₂ / S) ^ 3 := by
        calc k ^ 6 = (k ^ 2) ^ 3 := by ring
          _ = (σ₁ * σ₂ / S) ^ 3 := by rw [hk2]
      rw [show σ₂ * θ ^ 2 + σ₁ = S by dsimp only [S]; ring]
      field_simp [hσ₁.ne', hσ₂.ne', hS.ne', hk.ne', hμ.ne']
      rw [hk2, hk6]
      field_simp [hS.ne']
    rw [hpoly]
    dsimp only [C]
    field_simp [hσ₂.ne', hk.ne', hμ.ne', hexp_ne, hS.ne', (Real.sqrt_pos.mpr hS).ne']
    ring

end Papers.arxiv_2505_23445

end
