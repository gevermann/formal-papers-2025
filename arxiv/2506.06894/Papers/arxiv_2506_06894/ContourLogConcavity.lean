module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdelmalek Abdesselam, "Proof of a
   conjecture by Starr and log-concavity for random commuting permutations", arXiv:2506.06894 (v1),
   https://arxiv.org/abs/2506.06894v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_06894.Defs
public import Papers.arxiv_2506_06894.LogConvexity
public import Papers.arxiv_2506_06894.SaddleParams
public import Papers.arxiv_2506_06894.SaddlePatchBounds
public import Papers.arxiv_2506_06894.SaddlePoint

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Common-Contour Saddle-Point Analysis for Log-Concavity

This module closes the Section 6 proof of Corollary 1.4 in Abdelmalek
Abdesselam, *Proof of a conjecture by Starr and log-concavity for random commuting permutations*
(`arXiv:2506.06894v1`), proved under standard Lean axioms. Applying Theorems 1.1--1.3
separately at $k_n - 1$, $k_n$, and $k_n + 1$ yields $o(1)$ errors larger than the
$n^{-(\ell-1)/\ell}$ log-concavity gap; evaluating $A(\ell, n, k_n \mp 1) / n!$ on the common
saddle contour $(t_n, \rho_n)$ cancels the leading exponential prefactor $\mathscr{M}_\ell(t_n,
\rho_n)$ identically and isolates
$\mathscr{I}_{n, k_n}^2 - \mathscr{I}_{n, k_n - 1}\mathscr{I}_{n, k_n + 1} =
(\mathscr{I}_{n, k_n}^2 - C_n^2) + S_n^2 \sim \frac{\ell}{\rho_\infty}\mu_n^2\mathscr{I}_{n,k_n}^2$.

## Main declarations

- `Papers.arxiv_2506_06894.integrable_sq_mul_exp_neg_mul_sq`,
  `Papers.arxiv_2506_06894.integral_sq_mul_exp_neg_mul_sq`,
  `Papers.arxiv_2506_06894.integral_sq_snd_exp_neg_saddleQuadLimit`: exact 1D and 2D Gaussian
  second-moment integrals via integration by parts.
- `Papers.arxiv_2506_06894.saddleCosPart`, `Papers.arxiv_2506_06894.saddleSinPart`:
  common-contour cosine and sine integrals representing $\mathscr{I}_{n, k \mp 1}(t, \rho) =
  C_n \mp S_n$.
- `Papers.arxiv_2506_06894.tendsto_cosDiff_div_mu_sq`,
  `Papers.arxiv_2506_06894.tendsto_sinPart_div_mu`: dominated-convergence limits on the rescaled
  major patch together with super-polynomial minor-patch decay.
- `Papers.arxiv_2506_06894.tendsto_rpow_mul_saddleRatioGap`,
  `Papers.arxiv_2506_06894.saddleIntegral_shifted_eventually_pos`: exact common-contour ratio gap
  $n^{(\ell - 1)/\ell} (1 - \mathscr{I}_{n,k_n-1}\mathscr{I}_{n,k_n+1}/\mathscr{I}_{n,k_n}^2)
  \to \ell s^{-1}$ and positivity of the shifted contour integrals.

## Source correspondence

Source file: `BivariateAsymptoticsV1.tex` (`arXiv:2506.06894v1`):
- Lines 123--131 and 1603--1680 (Section 6): rigorous common-contour proof of
  the $\Upsilon_n \sim \ell s^{-1} n^{-(\ell-1)/\ell}$ asymptotic and log-concavity.
-/

public section

namespace Papers.arxiv_2506_06894

open Asymptotics Complex Filter MeasureTheory Topology

/-! ### Gaussian second-moment integrals -/

private lemma sq_mul_exp_neg_le {b : ℝ} (hb : 0 < b) (x : ℝ) :
    x ^ 2 * Real.exp (-b * x ^ 2) ≤ (2 / b) * Real.exp (-(b / 2) * x ^ 2) := by
  have hexp : (b / 2) * x ^ 2 ≤ Real.exp ((b / 2) * x ^ 2) := by
    linarith [Real.add_one_le_exp ((b / 2) * x ^ 2)]
  have hm := mul_le_mul_of_nonneg_right hexp
    (mul_nonneg (show 0 ≤ 2 / b by positivity) (Real.exp_pos (-b * x ^ 2)).le)
  have hlhs : (b / 2) * x ^ 2 * ((2 / b) * Real.exp (-b * x ^ 2)) =
      x ^ 2 * Real.exp (-b * x ^ 2) := by
    field_simp [hb.ne']
  have hrhs : Real.exp ((b / 2) * x ^ 2) * ((2 / b) * Real.exp (-b * x ^ 2)) =
      (2 / b) * Real.exp (-(b / 2) * x ^ 2) := by
    rw [mul_left_comm, ← Real.exp_add]
    congr 2; ring
  linarith

private lemma abs_mul_exp_neg_le {b : ℝ} (hb : 0 < b) (x : ℝ) :
    |x| * Real.exp (-b * x ^ 2) ≤ (1 + 2 / b) * Real.exp (-(b / 2) * x ^ 2) := by
  have habs_le : |x| ≤ 1 + x ^ 2 := by
    nlinarith [sq_nonneg (|x| - 1), sq_abs x]
  have hexp_le : Real.exp (-b * x ^ 2) ≤ Real.exp (-(b / 2) * x ^ 2) :=
    Real.exp_le_exp.mpr (by nlinarith [sq_nonneg x])
  have h1 := mul_le_mul_of_nonneg_right habs_le (Real.exp_pos (-b * x ^ 2)).le
  rw [add_mul, one_mul] at h1
  linarith [sq_mul_exp_neg_le hb x]

/-- Integrability of $x^2 e^{-b x^2}$ on $\mathbb{R}$ for $b > 0$. -/
theorem integrable_sq_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : ℝ ↦ x ^ 2 * Real.exp (-b * x ^ 2)) := by
  refine ((integrable_exp_neg_mul_sq (half_pos hb)).const_mul (2 / b)).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards with x
  have hnn : 0 ≤ x ^ 2 * Real.exp (-b * x ^ 2) := by positivity
  rw [Real.norm_of_nonneg hnn]
  exact (sq_mul_exp_neg_le hb x).trans_eq (by ring_nf)

private lemma tendsto_exp_neg_sq_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x : ℝ ↦ Real.exp (-a * x ^ 2)) atTop (𝓝 0) ∧
      Tendsto (fun x : ℝ ↦ Real.exp (-a * x ^ 2)) atBot (𝓝 0) := by
  have htop : Tendsto (fun x : ℝ ↦ -a * x ^ 2) atTop atBot := by
    rw [tendsto_atBot]
    intro M
    obtain ⟨N, hN⟩ := exists_nat_gt (Real.sqrt (max (-M / a) 0))
    refine eventually_atTop.mpr ⟨(N : ℝ), fun x hx ↦ ?_⟩
    have h1 : Real.sqrt (max (-M / a) 0) ≤ x := hN.le.trans hx
    have hsq : max (-M / a) 0 ≤ x ^ 2 := by
      calc max (-M / a) 0 = (Real.sqrt (max (-M / a) 0)) ^ 2 :=
            (Real.sq_sqrt (le_max_right _ _)).symm
        _ ≤ x ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    have hle : -M / a ≤ x ^ 2 := (le_max_left _ _).trans hsq
    have hm := mul_le_mul_of_nonneg_left hle ha.le
    rw [mul_div_cancel₀ _ ha.ne'] at hm
    linarith
  have hbot : Tendsto (fun x : ℝ ↦ -a * x ^ 2) atBot atBot := by
    have hneg : Tendsto (fun x : ℝ ↦ -x) atBot atTop := tendsto_neg_atBot_atTop
    exact (htop.comp hneg).congr fun x ↦ by dsimp only [Function.comp_def]; ring
  exact ⟨Real.tendsto_exp_atBot.comp htop, Real.tendsto_exp_atBot.comp hbot⟩

/-- Exact Gaussian second moment $\int_{\mathbb{R}} x^2 e^{-b x^2}\,\mathrm{d}x =
\frac{1}{2b}\sqrt{\frac{\pi}{b}}$ for $b > 0$. -/
theorem integral_sq_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    (∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2)) = (1 / (2 * b)) * Real.sqrt (Real.pi / b) := by
  let F : ℝ → ℝ := fun x ↦ -(x / (2 * b)) * Real.exp (-b * x ^ 2)
  let f' : ℝ → ℝ := fun x ↦ x ^ 2 * Real.exp (-b * x ^ 2) - (1 / (2 * b)) * Real.exp (-b * x ^ 2)
  have hderiv : ∀ x : ℝ, HasDerivAt F (f' x) x := fun x ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ -(u / (2 * b))) (-(1 / (2 * b))) x :=
      (((hasDerivAt_id' x).div_const (2 * b)).neg).congr_deriv (by ring)
    have h2 : HasDerivAt (fun u : ℝ ↦ Real.exp (-b * u ^ 2))
        (Real.exp (-b * x ^ 2) * (-b * (2 * x))) x := by
      have hp : HasDerivAt (fun u : ℝ ↦ -b * u ^ 2) (-b * (2 * x)) x := by
        simpa using ((hasDerivAt_id' x).fun_pow 2).const_mul (-b)
      exact hp.exp
    refine (h1.mul h2).congr_deriv ?_
    dsimp only [f']
    field_simp [hb.ne']
    ring
  have hf'_int : Integrable f' :=
    (integrable_sq_mul_exp_neg_mul_sq hb).sub
      ((integrable_exp_neg_mul_sq hb).const_mul (1 / (2 * b)))
  have hF_lim : Tendsto F atTop (𝓝 0) ∧ Tendsto F atBot (𝓝 0) := by
    have ht0 := ((tendsto_exp_neg_sq_zero (half_pos hb)).1.const_mul
      ((1 / (2 * b)) * (1 + 2 / b)))
    have hb0 := ((tendsto_exp_neg_sq_zero (half_pos hb)).2.const_mul
      ((1 / (2 * b)) * (1 + 2 / b)))
    rw [mul_zero] at ht0 hb0
    have hnorm : ∀ x : ℝ, ‖F x‖ ≤
        ((1 / (2 * b)) * (1 + 2 / b)) * Real.exp (-(b / 2) * x ^ 2) := fun x ↦ by
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_div, abs_of_pos (by positivity : 0 < 2 * b),
        abs_of_pos (Real.exp_pos _)]
      have hbd := abs_mul_exp_neg_le hb x
      calc |x| / (2 * b) * Real.exp (-b * x ^ 2)
          = (1 / (2 * b)) * (|x| * Real.exp (-b * x ^ 2)) := by ring
        _ ≤ (1 / (2 * b)) * ((1 + 2 / b) * Real.exp (-(b / 2) * x ^ 2)) :=
            mul_le_mul_of_nonneg_left hbd (by positivity)
        _ = ((1 / (2 * b)) * (1 + 2 / b)) * Real.exp (-(b / 2) * x ^ 2) := by ring
    exact ⟨tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
        tendsto_const_nhds ht0 (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Eventually.of_forall fun x ↦ hnorm x)),
      tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
        tendsto_const_nhds hb0 (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Eventually.of_forall fun x ↦ hnorm x))⟩
  have hint0 := integral_of_hasDerivAt_of_tendsto hderiv hf'_int hF_lim.2 hF_lim.1
  rw [sub_zero, MeasureTheory.integral_sub (integrable_sq_mul_exp_neg_mul_sq hb)
    ((integrable_exp_neg_mul_sq hb).const_mul (1 / (2 * b))),
    MeasureTheory.integral_const_mul, integral_gaussian b] at hint0
  linarith

private lemma saddleQuadLimit_complete_square' {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (s Θ Ω : ℝ) :
    saddleQuadLimit ℓ s Θ Ω =
      (saddleAsympRho ℓ s / 2) * (Θ + Real.sqrt (((ℓ : ℝ) - 1) / (ℓ : ℝ)) * Ω) ^ 2 +
        (saddleAsympRho ℓ s / (2 * (ℓ : ℝ))) * Ω ^ 2 := by
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
  have hℓ1_nonneg : (0 : ℝ) ≤ (ℓ : ℝ) - 1 := by
    linarith [show (2 : ℝ) ≤ (ℓ : ℝ) by exact_mod_cast hℓ]
  have hsq : Real.sqrt (((ℓ : ℝ) - 1) / (ℓ : ℝ)) ^ 2 = ((ℓ : ℝ) - 1) / (ℓ : ℝ) :=
    Real.sq_sqrt (div_nonneg hℓ1_nonneg hℓ_pos.le)
  rw [saddleQuadLimit_apply]
  have h1 : (saddleAsympRho ℓ s / 2) * (Θ + Real.sqrt (((ℓ : ℝ) - 1) / (ℓ : ℝ)) * Ω) ^ 2 +
      (saddleAsympRho ℓ s / (2 * (ℓ : ℝ))) * Ω ^ 2 =
      saddleAsympRho ℓ s * (Θ ^ 2 / 2 + Real.sqrt (((ℓ : ℝ) - 1) / (ℓ : ℝ)) * Θ * Ω +
        (Real.sqrt (((ℓ : ℝ) - 1) / (ℓ : ℝ)) ^ 2 / 2 + 1 / (2 * (ℓ : ℝ))) * Ω ^ 2) := by ring
  rw [h1, hsq]
  have h2 : (((ℓ : ℝ) - 1) / (ℓ : ℝ)) / 2 + 1 / (2 * (ℓ : ℝ)) = 1 / 2 := by
    field_simp [hℓ_pos.ne']; ring
  rw [h2]; ring

/-- Integrability and exact evaluation of $\int_{\mathbb{R}^2} \frac{\Omega^2}{2}
\exp(-Q_\infty(\Theta, \Omega))\,\mathrm{d}\Theta\,\mathrm{d}\Omega =
\frac{\ell}{2\rho_\infty} \cdot \frac{2\pi\sqrt{\ell}}{\rho_\infty}$. -/
theorem integral_sq_snd_exp_neg_saddleQuadLimit {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {s : ℝ} (hs0 : 0 < s) :
    Integrable (fun p : ℝ × ℝ ↦ (p.2 ^ 2 / 2) * Real.exp (-saddleQuadLimit ℓ s p.1 p.2)) ∧
      (∫ p : ℝ × ℝ, (p.2 ^ 2 / 2) * Real.exp (-saddleQuadLimit ℓ s p.1 p.2)) =
        ((ℓ : ℝ) / (2 * saddleAsympRho ℓ s)) *
          (2 * Real.pi * Real.sqrt (ℓ : ℝ) / saddleAsympRho ℓ s) := by
  let c : ℝ := saddleAsympRho ℓ s
  let α : ℝ := Real.sqrt (((ℓ : ℝ) - 1) / (ℓ : ℝ))
  let b₁ : ℝ := c / 2
  let b₂ : ℝ := c / (2 * (ℓ : ℝ))
  have hc_pos : 0 < c := saddleAsympRho_pos hℓ hs0
  have hb₁ : 0 < b₁ := half_pos hc_pos
  have hb₂ : 0 < b₂ := div_pos hc_pos (by positivity)
  have hfact : ∀ Θ Ω : ℝ,
      (Ω ^ 2 / 2) * Real.exp (-saddleQuadLimit ℓ s Θ Ω) =
        ((Ω ^ 2 / 2) * Real.exp (-b₂ * Ω ^ 2)) * Real.exp (-b₁ * (Θ + α * Ω) ^ 2) := fun Θ Ω ↦ by
    rw [saddleQuadLimit_complete_square' hℓ s Θ Ω,
      show -(saddleAsympRho ℓ s / 2 * (Θ + Real.sqrt (((ℓ : ℝ) - 1) / (ℓ : ℝ)) * Ω) ^ 2 +
        saddleAsympRho ℓ s / (2 * (ℓ : ℝ)) * Ω ^ 2) =
        (-b₂ * Ω ^ 2) + (-b₁ * (Θ + α * Ω) ^ 2) by dsimp only [b₁, b₂, c, α]; ring,
      Real.exp_add]
    ring
  have hcont : Continuous fun p : ℝ × ℝ ↦
      (p.2 ^ 2 / 2) * Real.exp (-saddleQuadLimit ℓ s p.1 p.2) := by
    simp_rw [saddleQuadLimit_apply]; fun_prop
  have hint : Integrable (fun p : ℝ × ℝ ↦
      (p.2 ^ 2 / 2) * Real.exp (-saddleQuadLimit ℓ s p.1 p.2)) := by
    rw [MeasureTheory.Measure.volume_eq_prod]
    refine (MeasureTheory.integrable_prod_iff' hcont.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · refine Filter.Eventually.of_forall fun Ω ↦ ?_
      have hint1 : Integrable (fun Θ : ℝ ↦ Real.exp (-b₁ * (Θ + α * Ω) ^ 2)) :=
        (integrable_exp_neg_mul_sq hb₁).comp_add_right (α * Ω)
      simpa only [hfact] using hint1.const_mul ((Ω ^ 2 / 2) * Real.exp (-b₂ * Ω ^ 2))
    · have hinner : ∀ Ω : ℝ,
          (∫ Θ : ℝ, ‖(Ω ^ 2 / 2) * Real.exp (-saddleQuadLimit ℓ s Θ Ω)‖) =
            ((Ω ^ 2 / 2) * Real.exp (-b₂ * Ω ^ 2)) * Real.sqrt (Real.pi / b₁) := fun Ω ↦ by
        simp_rw [Real.norm_of_nonneg (by positivity :
          0 ≤ (Ω ^ 2 / 2) * Real.exp (-saddleQuadLimit ℓ s _ Ω)), hfact,
          MeasureTheory.integral_const_mul,
          MeasureTheory.integral_add_right_eq_self (fun Θ : ℝ ↦ Real.exp (-b₁ * Θ ^ 2)) (α * Ω),
          integral_gaussian b₁]
      simp_rw [hinner]
      exact (((integrable_sq_mul_exp_neg_mul_sq hb₂).div_const 2).congr
        (Eventually.of_forall fun Ω ↦ by ring)).mul_const _
  refine ⟨hint, ?_⟩
  rw [MeasureTheory.Measure.volume_eq_prod] at hint ⊢
  rw [MeasureTheory.integral_prod_symm _ hint]
  have hinner : ∀ Ω : ℝ,
      (∫ Θ : ℝ, (Ω ^ 2 / 2) * Real.exp (-saddleQuadLimit ℓ s Θ Ω)) =
        ((Ω ^ 2 / 2) * Real.exp (-b₂ * Ω ^ 2)) * Real.sqrt (Real.pi / b₁) := fun Ω ↦ by
    simp_rw [hfact, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_add_right_eq_self (fun Θ : ℝ ↦ Real.exp (-b₁ * Θ ^ 2)) (α * Ω),
      integral_gaussian b₁]
  have houter : (∫ Ω : ℝ, (Ω ^ 2 / 2) * Real.exp (-b₂ * Ω ^ 2)) =
      (1 / (4 * b₂)) * Real.sqrt (Real.pi / b₂) := by
    have heq : (fun Ω : ℝ ↦ (Ω ^ 2 / 2) * Real.exp (-b₂ * Ω ^ 2)) =
        fun Ω : ℝ ↦ (1 / 2 : ℝ) * (Ω ^ 2 * Real.exp (-b₂ * Ω ^ 2)) := by ext Ω; ring
    rw [heq, MeasureTheory.integral_const_mul, integral_sq_mul_exp_neg_mul_sq hb₂]
    ring
  simp_rw [hinner, MeasureTheory.integral_mul_const, houter]
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
  have hprod : Real.sqrt (Real.pi / b₂) * Real.sqrt (Real.pi / b₁) =
      2 * Real.pi * Real.sqrt (ℓ : ℝ) / c := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      div_pow, mul_pow, mul_pow, Real.sq_sqrt hℓ_pos.le]
    dsimp only [b₁, b₂]
    field_simp [hc_pos.ne', hℓ_pos.ne']
  have hb2_eq : (1 / (4 * b₂)) = (ℓ : ℝ) / (2 * c) := by
    dsimp only [b₂]; field_simp [hc_pos.ne', hℓ_pos.ne']; ring
  calc (1 / (4 * b₂)) * Real.sqrt (Real.pi / b₂) * Real.sqrt (Real.pi / b₁)
      = (1 / (4 * b₂)) * (Real.sqrt (Real.pi / b₂) * Real.sqrt (Real.pi / b₁)) := by ring
    _ = ((ℓ : ℝ) / (2 * c)) * (2 * Real.pi * Real.sqrt (ℓ : ℝ) / c) := by rw [hb2_eq, hprod]

/-! ### Common-contour cosine/sine decomposition for $k \mp 1, k, k + 1$ -/

/-- Real-part contour integral $\mathscr{I}_{n,k}^{[\ell]}(t, \rho).\mathrm{re}$. -/
noncomputable def saddleReIntegral (ℓ n k : ℕ) (t ρ : ℝ) : ℝ :=
  (saddleIntegral ℓ n k t ρ).re

theorem saddleReIntegral_def (ℓ n k : ℕ) (t ρ : ℝ) :
    saddleReIntegral ℓ n k t ρ = (saddleIntegral ℓ n k t ρ).re := by rfl

/-- Cosine-weighted contour integral $C_{n,k}^{[\ell]}(t, \rho) :=
\frac{1}{(2\pi)^2} \int_{(-\pi,\pi)^2} \cos\omega\,\mathrm{Re}\,\mathcal{I}_{n,k}^{[\ell]}$. -/
noncomputable def saddleCosPart (ℓ n k : ℕ) (t ρ : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ ^ 2 *
    ∫ p in Set.Ioo (-Real.pi) Real.pi ×ˢ Set.Ioo (-Real.pi) Real.pi,
      Real.cos p.2 * (saddleIntegrand ℓ n k t ρ p.1 p.2).re

theorem saddleCosPart_def (ℓ n k : ℕ) (t ρ : ℝ) :
    saddleCosPart ℓ n k t ρ = (2 * Real.pi)⁻¹ ^ 2 *
      ∫ p in Set.Ioo (-Real.pi) Real.pi ×ˢ Set.Ioo (-Real.pi) Real.pi,
        Real.cos p.2 * (saddleIntegrand ℓ n k t ρ p.1 p.2).re := by rfl

/-- Sine-weighted contour integral $S_{n,k}^{[\ell]}(t, \rho) :=
\frac{1}{(2\pi)^2} \int_{(-\pi,\pi)^2} \sin\omega\,\mathrm{Im}\,\mathcal{I}_{n,k}^{[\ell]}$. -/
noncomputable def saddleSinPart (ℓ n k : ℕ) (t ρ : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ ^ 2 *
    ∫ p in Set.Ioo (-Real.pi) Real.pi ×ˢ Set.Ioo (-Real.pi) Real.pi,
      Real.sin p.2 * (saddleIntegrand ℓ n k t ρ p.1 p.2).im

theorem saddleSinPart_def (ℓ n k : ℕ) (t ρ : ℝ) :
    saddleSinPart ℓ n k t ρ = (2 * Real.pi)⁻¹ ^ 2 *
      ∫ p in Set.Ioo (-Real.pi) Real.pi ×ˢ Set.Ioo (-Real.pi) Real.pi,
        Real.sin p.2 * (saddleIntegrand ℓ n k t ρ p.1 p.2).im := by rfl

private lemma saddleIntegral_eq_setIntegral (ℓ n k : ℕ) {t : ℝ} (ht : 0 < t) (ρ : ℝ) :
    saddleIntegral ℓ n k t ρ =
      ((2 * Real.pi : ℂ)⁻¹ * (2 * Real.pi : ℂ)⁻¹) *
        ∫ p in Set.Ioo (-Real.pi) Real.pi ×ˢ Set.Ioo (-Real.pi) Real.pi,
          saddleIntegrand ℓ n k t ρ p.1 p.2 := by
  let f : ℝ × ℝ → ℂ := fun p ↦ saddleIntegrand ℓ n k t ρ p.1 p.2
  have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hIoo_eq : (∫ θ in (-Real.pi)..Real.pi, ∫ ω in (-Real.pi)..Real.pi, f (θ, ω)) =
      ∫ θ in Set.Ioo (-Real.pi) Real.pi, ∫ ω in Set.Ioo (-Real.pi) Real.pi, f (θ, ω) := by
    simp_rw [intervalIntegral.integral_of_le hle, ← MeasureTheory.restrict_Ioo_eq_restrict_Ioc]
  have hbox_int : IntegrableOn f (Set.Ioo (-Real.pi) Real.pi ×ˢ Set.Ioo (-Real.pi) Real.pi) := by
    rw [← majorPatch_union_minorPatch t]
    exact (integrableOn_saddleIntegrand_majorPatch ℓ n k ht).union
      (integrableOn_saddleIntegrand_minorPatch ℓ n k ht)
  have hprod : (∫ θ in Set.Ioo (-Real.pi) Real.pi, ∫ ω in Set.Ioo (-Real.pi) Real.pi, f (θ, ω)) =
      ∫ p in Set.Ioo (-Real.pi) Real.pi ×ˢ Set.Ioo (-Real.pi) Real.pi, f p := by
    rw [MeasureTheory.Measure.volume_eq_prod] at hbox_int ⊢
    exact (MeasureTheory.setIntegral_prod f hbox_int).symm
  rw [saddleIntegral_apply]
  change ((2 * Real.pi : ℂ)⁻¹ * (2 * Real.pi : ℂ)⁻¹) *
      (∫ θ in (-Real.pi)..Real.pi, ∫ ω in (-Real.pi)..Real.pi, f (θ, ω)) = _
  rw [hIoo_eq, hprod]

private lemma integrableOn_box_saddleIntegrand (ℓ n k : ℕ) {t : ℝ} (ht : 0 < t) (ρ : ℝ) :
    IntegrableOn (fun p : ℝ × ℝ ↦ saddleIntegrand ℓ n k t ρ p.1 p.2)
      (Set.Ioo (-Real.pi) Real.pi ×ˢ Set.Ioo (-Real.pi) Real.pi) := by
  rw [← majorPatch_union_minorPatch t]
  exact (integrableOn_saddleIntegrand_majorPatch ℓ n k ht).union
    (integrableOn_saddleIntegrand_minorPatch ℓ n k ht)

private lemma saddleIntegrand_pred_eq {ℓ n k : ℕ} (hk : 1 ≤ k) (t ρ θ ω : ℝ) :
    saddleIntegrand ℓ n (k - 1) t ρ θ ω =
      Complex.exp (Complex.I * (ω : ℂ)) * saddleIntegrand ℓ n k t ρ θ ω := by
  have hk_cast : ((k - 1 : ℕ) : ℂ) = (k : ℂ) - 1 := by rw [Nat.cast_sub hk, Nat.cast_one]
  rw [saddleIntegrand_apply, saddleIntegrand_apply, ← Complex.exp_add]
  congr 1
  simp only [saddleQ_apply, hk_cast]
  ring

private lemma saddleIntegrand_succ_eq (ℓ n k : ℕ) (t ρ θ ω : ℝ) :
    saddleIntegrand ℓ n (k + 1) t ρ θ ω =
      Complex.exp (-(Complex.I * (ω : ℂ))) * saddleIntegrand ℓ n k t ρ θ ω := by
  rw [saddleIntegrand_apply, saddleIntegrand_apply, ← Complex.exp_add]
  congr 1
  simp only [saddleQ_apply, Nat.cast_add, Nat.cast_one]
  ring

/-- Common-contour identity $\mathrm{Re}\,\mathscr{I}_{n, k}^ {[\ell]}(t, \rho) =
\frac{1}{(2\pi)^2}\int_{(-\pi,\pi)^2} \mathrm{Re}\,\mathcal{I}_{n,k}^{[\ell]}$. -/
theorem saddleReIntegral_eq_setIntegral (ℓ n k : ℕ) {t : ℝ} (ht : 0 < t) (ρ : ℝ) :
    saddleReIntegral ℓ n k t ρ = (2 * Real.pi)⁻¹ ^ 2 *
      ∫ p in Set.Ioo (-Real.pi) Real.pi ×ˢ Set.Ioo (-Real.pi) Real.pi,
        (saddleIntegrand ℓ n k t ρ p.1 p.2).re := by
  have hpre : ((2 * Real.pi : ℂ)⁻¹ * (2 * Real.pi : ℂ)⁻¹) =
      (((2 * Real.pi)⁻¹ ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  have hint := integrableOn_box_saddleIntegrand ℓ n k ht ρ
  rw [saddleReIntegral_def, saddleIntegral_eq_setIntegral ℓ n k ht ρ, hpre, Complex.re_ofReal_mul]
  congr 1
  simpa only [← Complex.reCLM_apply] using (Complex.reCLM.integral_comp_comm hint).symm

/-- Shifted common-contour identities:
$\mathrm{Re}\,\mathscr{I}_{n, k-1}^{[\ell]}(t, \rho) = C_{n,k} - S_{n,k}$ and
$\mathrm{Re}\,\mathscr{I}_{n, k+1}^{[\ell]}(t, \rho) = C_{n,k} + S_{n,k}$. -/
theorem saddleReIntegral_shifted_eq {ℓ n k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : 0 < t) (ρ : ℝ) :
    saddleReIntegral ℓ n (k - 1) t ρ = saddleCosPart ℓ n k t ρ - saddleSinPart ℓ n k t ρ ∧
      saddleReIntegral ℓ n (k + 1) t ρ = saddleCosPart ℓ n k t ρ + saddleSinPart ℓ n k t ρ := by
  let B : Set (ℝ × ℝ) := Set.Ioo (-Real.pi) Real.pi ×ˢ Set.Ioo (-Real.pi) Real.pi
  have hint := integrableOn_box_saddleIntegrand ℓ n k ht ρ
  have hint_re : IntegrableOn (fun p : ℝ × ℝ ↦ (saddleIntegrand ℓ n k t ρ p.1 p.2).re) B :=
    Complex.reCLM.integrable_comp hint
  have hint_im : IntegrableOn (fun p : ℝ × ℝ ↦ (saddleIntegrand ℓ n k t ρ p.1 p.2).im) B :=
    Complex.imCLM.integrable_comp hint
  have hcos_int : IntegrableOn
      (fun p : ℝ × ℝ ↦ Real.cos p.2 * (saddleIntegrand ℓ n k t ρ p.1 p.2).re) B := by
    refine hint_re.bdd_mul (c := 1) (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards with p
    rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one p.2
  have hsin_int : IntegrableOn
      (fun p : ℝ × ℝ ↦ Real.sin p.2 * (saddleIntegrand ℓ n k t ρ p.1 p.2).im) B := by
    refine hint_im.bdd_mul (c := 1) (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards with p
    rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one p.2
  have hpred_pt : ∀ p : ℝ × ℝ, (saddleIntegrand ℓ n (k - 1) t ρ p.1 p.2).re =
      Real.cos p.2 * (saddleIntegrand ℓ n k t ρ p.1 p.2).re -
        Real.sin p.2 * (saddleIntegrand ℓ n k t ρ p.1 p.2).im := fun p ↦ by
    rw [saddleIntegrand_pred_eq hk, Complex.mul_re,
      show Complex.I * (p.2 : ℂ) = ((p.2 : ℝ) : ℂ) * Complex.I by ring,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have hsucc_pt : ∀ p : ℝ × ℝ, (saddleIntegrand ℓ n (k + 1) t ρ p.1 p.2).re =
      Real.cos p.2 * (saddleIntegrand ℓ n k t ρ p.1 p.2).re +
        Real.sin p.2 * (saddleIntegrand ℓ n k t ρ p.1 p.2).im := fun p ↦ by
    rw [saddleIntegrand_succ_eq, Complex.mul_re,
      show -(Complex.I * (p.2 : ℂ)) = ((-p.2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg]
    ring
  rw [saddleReIntegral_eq_setIntegral ℓ n (k - 1) ht ρ,
    saddleReIntegral_eq_setIntegral ℓ n (k + 1) ht ρ, saddleCosPart_def, saddleSinPart_def]
  constructor
  · change (2 * Real.pi)⁻¹ ^ 2 * (∫ p in B, (saddleIntegrand ℓ n (k - 1) t ρ p.1 p.2).re) =
        (2 * Real.pi)⁻¹ ^ 2 * (∫ p in B, Real.cos p.2 * (saddleIntegrand ℓ n k t ρ p.1 p.2).re) -
          (2 * Real.pi)⁻¹ ^ 2 * (∫ p in B, Real.sin p.2 * (saddleIntegrand ℓ n k t ρ p.1 p.2).im)
    rw [MeasureTheory.setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo)
        (fun p _ ↦ hpred_pt p), MeasureTheory.integral_sub hcos_int hsin_int]
    ring
  · change (2 * Real.pi)⁻¹ ^ 2 * (∫ p in B, (saddleIntegrand ℓ n (k + 1) t ρ p.1 p.2).re) =
        (2 * Real.pi)⁻¹ ^ 2 * (∫ p in B, Real.cos p.2 * (saddleIntegrand ℓ n k t ρ p.1 p.2).re) +
          (2 * Real.pi)⁻¹ ^ 2 * (∫ p in B, Real.sin p.2 * (saddleIntegrand ℓ n k t ρ p.1 p.2).im)
    rw [MeasureTheory.setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo)
        (fun p _ ↦ hsucc_pt p), MeasureTheory.integral_add hcos_int hsin_int]
    ring

/-- Common-contour identity canceling the contour maximum modulus:
$$A(\ell,n,k)^2 - A(\ell,n,k-1)A(\ell,n,k+1) = (n!)^2 \mathscr{M}_\ell(t,\rho,k)^2
  \bigl(\mathscr{I}_{n,k}^2 - \mathscr{I}_{n,k-1}\mathscr{I}_{n,k+1}\bigr)$$
for $1 \le \ell$, $1 \le k$, $k + 1 \le n$, $t > 0$, and $\rho > 0$. -/
theorem contourMaxModulus_shifted_mul_eq {ℓ n k : ℕ} (hk : 1 ≤ k) {t ρ : ℝ} (ht : 0 < t)
    (hρ : 0 < ρ) :
    contourMaxModulus ℓ n (k - 1) t ρ * contourMaxModulus ℓ n (k + 1) t ρ =
      contourMaxModulus ℓ n k t ρ ^ 2 := by
  rw [contourMaxModulus_eq ℓ n (k - 1) ht hρ, contourMaxModulus_eq ℓ n (k + 1) ht hρ,
    contourMaxModulus_eq ℓ n k ht hρ, ← Real.exp_add, sq, ← Real.exp_add]
  have hk_sub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk, Nat.cast_one]
  have hk_add : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  congr 1; rw [hk_sub, hk_add]; ring

/-! ### Change of variables, DCT limits, and minor-patch decay -/

private lemma majorPatch_subset_box (t : ℝ) :
    majorPatch t ⊆ Set.Ioo (-Real.pi) Real.pi ×ˢ Set.Ioo (-Real.pi) Real.pi := by
  rw [majorPatch_def]; exact Set.inter_subset_left

private lemma minorPatch_subset_box (t : ℝ) :
    minorPatch t ⊆ Set.Ioo (-Real.pi) Real.pi ×ˢ Set.Ioo (-Real.pi) Real.pi := by
  rw [minorPatch_def]; exact Set.sdiff_subset

private lemma setIntegral_majorPatch_real_eq_rescaled {ℓ n : ℕ} (hℓ : 2 ≤ ℓ) (k : ℕ → ℕ)
    (hk : 0 < k n) (hkn : k n < n) (ht_pi : saddleT ℓ n (k n) < Real.pi)
    (f : ℝ × ℝ → ℝ) (hf : Continuous f) :
    (∫ p in majorPatch (saddleT ℓ n (k n)), f p) =
      (saddleLambda ℓ n (k n) * saddleMu ℓ n (k n)) *
        ∫ p : ℝ × ℝ,
          if |p.1| ≤ saddleT ℓ n (k n) / saddleLambda ℓ n (k n) ∧
              |p.2| ≤ (Real.pi / 2) / saddleMu ℓ n (k n) then
            f (saddleLambda ℓ n (k n) * p.1, saddleMu ℓ n (k n) * p.2)
          else 0 := by
  classical
  let t : ℝ := saddleT ℓ n (k n)
  let lam : ℝ := saddleLambda ℓ n (k n)
  let mu : ℝ := saddleMu ℓ n (k n)
  have ht_pos : 0 < t := saddleT_pos hℓ hk hkn
  have hlam_pos : 0 < lam := saddleLambda_pos hℓ hk hkn
  have hmu_pos : 0 < mu := saddleMu_pos hℓ hk hkn
  let g : ℝ × ℝ → ℝ := (majorPatch t).indicator f
  have hg_int : Integrable g := by
    have hbox : IntegrableOn f (majorPatch t) :=
      (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        ((majorPatch_subset_box t).trans
          (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self))
    exact hbox.integrable_indicator (measurableSet_majorPatch t)
  have hmajor_eq : ∀ θ ω : ℝ, (θ, ω) ∈ majorPatch t ↔ |θ| ≤ t ∧ |ω| ≤ Real.pi / 2 := by
    intro θ ω
    rw [mem_majorPatch]
    refine ⟨fun ⟨_, _, h⟩ ↦ h, fun ⟨h1, h2⟩ ↦ ?_⟩
    have hθ_bd := abs_le.mp h1
    have hω_bd := abs_le.mp h2
    have hpi : 0 < Real.pi := Real.pi_pos
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, h1, h2⟩
  let r : ℝ × ℝ → ℝ := fun p ↦
    if |p.1| ≤ t / lam ∧ |p.2| ≤ (Real.pi / 2) / mu then f (lam * p.1, mu * p.2) else 0
  have hrescaled_eq : ∀ p : ℝ × ℝ, r p = g (lam * p.1, mu * p.2) := fun p ↦ by
    have hc1 : |p.1| ≤ t / lam ↔ |lam * p.1| ≤ t := by
      rw [le_div_iff₀ hlam_pos, mul_comm, abs_mul, abs_of_pos hlam_pos]
    have hc2 : |p.2| ≤ (Real.pi / 2) / mu ↔ |mu * p.2| ≤ Real.pi / 2 := by
      rw [le_div_iff₀ hmu_pos, mul_comm, abs_mul, abs_of_pos hmu_pos]
    dsimp only [r, g]
    rw [Set.indicator_apply]
    simp only [hmajor_eq, hc1, hc2]
  have hr_int : Integrable r := by
    let B : Set (ℝ × ℝ) :=
      Set.Icc (-(t / lam)) (t / lam) ×ˢ Set.Icc (-((Real.pi / 2) / mu)) ((Real.pi / 2) / mu)
    have hmeas : Measurable r := by
      have hset : MeasurableSet {p : ℝ × ℝ | |p.1| ≤ t / lam ∧ |p.2| ≤ (Real.pi / 2) / mu} :=
        ((continuous_abs.comp continuous_fst).measurable measurableSet_Iic).inter
          ((continuous_abs.comp continuous_snd).measurable measurableSet_Iic)
      exact Measurable.ite hset (hf.measurable.comp ((continuous_const.mul continuous_fst).prodMk
        (continuous_const.mul continuous_snd)).measurable) measurable_const
    have hB_int : IntegrableOn r B := by
      have hcomp_B : IsCompact B := isCompact_Icc.prod isCompact_Icc
      have hf_B : IntegrableOn (fun p : ℝ × ℝ ↦ f (lam * p.1, mu * p.2)) B :=
        (hf.comp ((continuous_const.mul continuous_fst).prodMk
          (continuous_const.mul continuous_snd))).continuousOn.integrableOn_compact hcomp_B
      exact Integrable.mono hf_B hmeas.aestronglyMeasurable <|
        Filter.Eventually.of_forall fun p ↦ by dsimp only [r]; split_ifs <;> simp
    refine (integrableOn_iff_integrable_of_support_subset (s := B) ?_).mp hB_int
    intro p hp
    rw [Function.mem_support] at hp
    dsimp only [r] at hp
    split_ifs at hp with h
    · exact ⟨abs_le.mp h.1, abs_le.mp h.2⟩
    · exact absurd rfl hp
  have hscaled_int : Integrable (fun p : ℝ × ℝ ↦ g (lam * p.1, mu * p.2)) :=
    hr_int.congr (Filter.Eventually.of_forall hrescaled_eq)
  have hfub_g : (∫ p : ℝ × ℝ, g p) = ∫ x : ℝ, ∫ y : ℝ, g (x, y) := by
    rw [MeasureTheory.Measure.volume_eq_prod] at hg_int ⊢
    exact MeasureTheory.integral_prod g hg_int
  have hfub_s : (∫ p : ℝ × ℝ, g (lam * p.1, mu * p.2)) =
      ∫ x : ℝ, ∫ y : ℝ, g (lam * x, mu * y) := by
    rw [MeasureTheory.Measure.volume_eq_prod] at hscaled_int ⊢
    exact MeasureTheory.integral_prod (fun p : ℝ × ℝ ↦ g (lam * p.1, mu * p.2)) hscaled_int
  have hinner : ∀ x : ℝ, (∫ y : ℝ, g (lam * x, mu * y)) =
      mu⁻¹ * ∫ y : ℝ, g (lam * x, y) := fun x ↦ by
    rw [MeasureTheory.Measure.integral_comp_mul_left (fun y ↦ g (lam * x, y)) mu,
      abs_of_pos (inv_pos.mpr hmu_pos), smul_eq_mul]
  have houter : (∫ x : ℝ, ∫ y : ℝ, g (lam * x, mu * y)) = (lam * mu)⁻¹ * ∫ p : ℝ × ℝ, g p := by
    simp_rw [hinner]
    rw [MeasureTheory.integral_const_mul,
      MeasureTheory.Measure.integral_comp_mul_left (fun x : ℝ ↦ ∫ y : ℝ, g (x, y)) lam,
      abs_of_pos (inv_pos.mpr hlam_pos), smul_eq_mul, ← hfub_g]
    ring
  have hind : (∫ p in majorPatch t, f p) = ∫ p : ℝ × ℝ, g p :=
    (MeasureTheory.integral_indicator (measurableSet_majorPatch t)).symm
  rw [hind, show (∫ p : ℝ × ℝ, r p) = ∫ p : ℝ × ℝ, g (lam * p.1, mu * p.2)
      from integral_congr_ae (Eventually.of_forall hrescaled_eq),
    hfub_s, houter, ← mul_assoc, mul_inv_cancel₀ (mul_pos hlam_pos hmu_pos).ne', one_mul]

private lemma one_sub_cos_le_half_sq (x : ℝ) : 1 - Real.cos x ≤ x ^ 2 / 2 := by
  have hcos : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
    rw [Real.sin_sq_eq_half_sub, show 2 * (x / 2) = x by ring]; ring
  have hsin : Real.sin (x / 2) ^ 2 ≤ (x / 2) ^ 2 := by
    have ha := Real.abs_sin_le_abs (x := x / 2)
    have hsq := pow_le_pow_left₀ (abs_nonneg _) ha 2
    rwa [sq_abs, sq_abs] at hsq
  linarith

private lemma tendsto_one_sub_cos_div_sq {μ : ℕ → ℝ} (hμ0 : Tendsto μ atTop (𝓝 0))
    (hμ_ne : ∀ᶠ n : ℕ in atTop, μ n ≠ 0) (Ω : ℝ) :
    Tendsto (fun n : ℕ ↦ (1 - Real.cos (μ n * Ω)) / μ n ^ 2) atTop (𝓝 (Ω ^ 2 / 2)) := by
  by_cases hΩ : Ω = 0
  · subst hΩ; simp
  · have harg_nhds : Tendsto (fun n : ℕ ↦ μ n * Ω / 2) atTop (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · simpa using (hμ0.mul_const Ω).div_const 2
      · filter_upwards [hμ_ne] with n hn
        exact div_ne_zero (mul_ne_zero hn hΩ) two_ne_zero
    have hsin : Tendsto (fun y : ℝ ↦ Real.sin y / y) (𝓝[≠] 0) (𝓝 1) := by
      simpa [Real.cos_zero, div_eq_mul_inv, mul_comm] using
        (Real.hasDerivAt_sin 0).tendsto_slope_zero
    have hlim := ((hsin.comp harg_nhds).pow 2).const_mul (Ω ^ 2 / 2)
    rw [one_pow, mul_one] at hlim
    refine hlim.congr' ?_
    filter_upwards [hμ_ne] with n hμn
    have hcos : 1 - Real.cos (μ n * Ω) = 2 * Real.sin (μ n * Ω / 2) ^ 2 := by
      rw [Real.sin_sq_eq_half_sub, show 2 * (μ n * Ω / 2) = μ n * Ω by ring]; ring
    dsimp only [Function.comp_def]
    rw [hcos]
    field_simp [hμn, hΩ]

private lemma tendsto_natCast_sq_mul_exp_neg_rpow {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * Real.exp (-η * (n : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ))))
      atTop (𝓝 0) := by
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
  have hneg : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 : ℝ) / (ℓ : ℝ))) atTop (𝓝 0) := by
    rw [show (fun n : ℕ ↦ (n : ℝ) ^ (-(1 : ℝ) / (ℓ : ℝ))) =
        fun n : ℕ ↦ (n : ℝ) ^ (-(1 / (ℓ : ℝ))) by ext n; congr 1; ring]
    exact (tendsto_rpow_neg_atTop (one_div_pos.mpr hℓ_pos)).comp tendsto_natCast_atTop_atTop
  have hhi : Tendsto (fun n : ℕ ↦
      (((2 * ℓ + 1).factorial : ℝ) / η ^ (2 * ℓ + 1)) * (n : ℝ) ^ (-(1 : ℝ) / (ℓ : ℝ)))
      atTop (𝓝 0) := by
    simpa using hneg.const_mul (((2 * ℓ + 1).factorial : ℝ) / η ^ (2 * ℓ + 1))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi
    (Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hexp_ge := Real.pow_div_factorial_le_exp
    (x := η * (n : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ))) (by positivity) (2 * ℓ + 1)
  have hpow_rpow : ((n : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ))) ^ (2 * ℓ + 1) =
      (n : ℝ) ^ 2 / (n : ℝ) ^ (-(1 : ℝ) / (ℓ : ℝ)) := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ))) (2 * ℓ + 1),
      ← Real.rpow_mul hn_pos.le, ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_sub hn_pos]
    congr 1; push_cast; field_simp [hℓ_pos.ne']; ring
  have hfac_pos : (0 : ℝ) < ((2 * ℓ + 1).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hη_pow_pos : 0 < η ^ (2 * ℓ + 1) := pow_pos hη (2 * ℓ + 1)
  have hexp_pos : 0 < Real.exp (η * (n : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ))) := Real.exp_pos _
  have hrneg_ne : (n : ℝ) ^ (-(1 : ℝ) / (ℓ : ℝ)) ≠ 0 :=
    (Real.rpow_pos_of_pos hn_pos _).ne'
  rw [mul_pow, hpow_rpow] at hexp_ge
  rw [show -η * (n : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ)) = -(η * (n : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ))) by ring,
    Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hexp_pos]
  calc (n : ℝ) ^ 2 = (((2 * ℓ + 1).factorial : ℝ) / η ^ (2 * ℓ + 1)) *
          (n : ℝ) ^ (-(1 : ℝ) / (ℓ : ℝ)) *
          (η ^ (2 * ℓ + 1) * ((n : ℝ) ^ 2 / (n : ℝ) ^ (-(1 : ℝ) / (ℓ : ℝ))) /
            ((2 * ℓ + 1).factorial : ℝ)) := by
        field_simp [hfac_pos.ne', hη_pow_pos.ne', hrneg_ne]
    _ ≤ (((2 * ℓ + 1).factorial : ℝ) / η ^ (2 * ℓ + 1)) *
          (n : ℝ) ^ (-(1 : ℝ) / (ℓ : ℝ)) *
          Real.exp (η * (n : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ))) := by gcongr

private lemma inv_saddleMu_sq_le_atTop {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))) atTop (𝓝 s)) :
    ∀ᶠ n : ℕ in atTop,
      (saddleMu ℓ n (k n))⁻¹ ^ 2 ≤ (2 / saddleAsympRho ℓ s) * (n : ℝ) := by
  have hρ_lim := tendsto_saddleRho_atTop hℓ hs0 hs1 hk
  have hρ_pos : 0 < saddleAsympRho ℓ s := saddleAsympRho_pos hℓ hs0
  filter_upwards [eventually_pos_lt_of_tendsto hℓ hs0 hs1 hk,
    hρ_lim.eventually (Ici_mem_nhds (half_lt_self hρ_pos))] with n ⟨hk_pos, hkn⟩ hρ_ge
  have hmu_sq : (saddleMu ℓ n (k n))⁻¹ ^ 2 =
      staircaseZ ℓ ((ℓ : ℤ) - 1) (saddleT ℓ n (k n)) := by
    have ht := saddleT_pos hℓ hk_pos hkn
    rw [saddleMu_apply, inv_inv, Real.sq_sqrt (staircaseZ_pos (ℓ := ℓ) ((ℓ : ℤ) - 1) ht).le]
  have hZ : staircaseZ ℓ ((ℓ : ℤ) - 1) (saddleT ℓ n (k n)) =
      (k n : ℝ) / saddleRho ℓ n (k n) := by
    have hρ_n := saddleRho_pos hℓ hk_pos hkn
    have heq := saddleRho_mul_staircaseZ_pred hℓ hk_pos hkn
    field_simp [hρ_n.ne']; linarith
  have hkn_r : (k n : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn.le
  have hρ_pos' : 0 < saddleRho ℓ n (k n) := saddleRho_pos hℓ hk_pos hkn
  rw [hmu_sq, hZ]
  calc (k n : ℝ) / saddleRho ℓ n (k n)
      ≤ (n : ℝ) / saddleRho ℓ n (k n) := div_le_div_of_nonneg_right hkn_r hρ_pos'.le
    _ ≤ (n : ℝ) / (saddleAsympRho ℓ s / 2) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg n) (half_pos hρ_pos) hρ_ge
    _ = (2 / saddleAsympRho ℓ s) * (n : ℝ) := by ring

private lemma rescaledMajor_re_bound_int {η : ℝ} (hη : 0 < η) :
    Integrable (fun p : ℝ × ℝ ↦ (1 + 2 / η) * Real.exp (-(η / 2) * (p.1 ^ 2 + p.2 ^ 2))) := by
  have h1 := integrable_exp_neg_mul_sq (half_pos hη)
  rw [MeasureTheory.Measure.volume_eq_prod]
  exact ((h1.mul_prod h1).const_mul (1 + 2 / η)).congr (Filter.Eventually.of_forall fun p ↦ by
    dsimp only; rw [← Real.exp_add]; congr 2; ring)

private lemma rescaledMajor_re_bound_le {η : ℝ} (hη : 0 < η) (p : ℝ × ℝ) :
    (p.2 ^ 2 / 2) * Real.exp (-η * (p.1 ^ 2 + p.2 ^ 2)) ≤
      (1 + 2 / η) * Real.exp (-(η / 2) * (p.1 ^ 2 + p.2 ^ 2)) ∧
    |p.2| * Real.exp (-η * (p.1 ^ 2 + p.2 ^ 2)) ≤
      (1 + 2 / η) * Real.exp (-(η / 2) * (p.1 ^ 2 + p.2 ^ 2)) := by
  have hadd1 : -η * (p.1 ^ 2 + p.2 ^ 2) = (-η * p.1 ^ 2) + (-η * p.2 ^ 2) := by ring
  have hadd2 : -(η / 2) * (p.1 ^ 2 + p.2 ^ 2) = (-(η / 2) * p.1 ^ 2) + (-(η / 2) * p.2 ^ 2) := by
    ring
  have hp1 : Real.exp (-η * p.1 ^ 2) ≤ Real.exp (-(η / 2) * p.1 ^ 2) :=
    Real.exp_le_exp.mpr (by nlinarith [sq_nonneg p.1])
  have hsq : p.2 ^ 2 / 2 * Real.exp (-η * p.2 ^ 2) ≤
      (1 + 2 / η) * Real.exp (-(η / 2) * p.2 ^ 2) := by
    have h := sq_mul_exp_neg_le hη p.2
    have he1 : p.2 ^ 2 / 2 * Real.exp (-η * p.2 ^ 2) ≤ p.2 ^ 2 * Real.exp (-η * p.2 ^ 2) :=
      mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg p.2]) (Real.exp_pos _).le
    have he2 : (2 / η) * Real.exp (-(η / 2) * p.2 ^ 2) ≤
        (1 + 2 / η) * Real.exp (-(η / 2) * p.2 ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    exact he1.trans (h.trans he2)
  have habs := abs_mul_exp_neg_le hη p.2
  rw [hadd1, Real.exp_add, hadd2, Real.exp_add]
  constructor
  · calc p.2 ^ 2 / 2 * (Real.exp (-η * p.1 ^ 2) * Real.exp (-η * p.2 ^ 2))
        = Real.exp (-η * p.1 ^ 2) * (p.2 ^ 2 / 2 * Real.exp (-η * p.2 ^ 2)) := by ring
      _ ≤ Real.exp (-(η / 2) * p.1 ^ 2) *
            ((1 + 2 / η) * Real.exp (-(η / 2) * p.2 ^ 2)) :=
          mul_le_mul hp1 hsq (by positivity) (Real.exp_pos _).le
      _ = (1 + 2 / η) * (Real.exp (-(η / 2) * p.1 ^ 2) * Real.exp (-(η / 2) * p.2 ^ 2)) := by
          ring
  · calc |p.2| * (Real.exp (-η * p.1 ^ 2) * Real.exp (-η * p.2 ^ 2))
        = Real.exp (-η * p.1 ^ 2) * (|p.2| * Real.exp (-η * p.2 ^ 2)) := by ring
      _ ≤ Real.exp (-(η / 2) * p.1 ^ 2) *
            ((1 + 2 / η) * Real.exp (-(η / 2) * p.2 ^ 2)) :=
          mul_le_mul hp1 habs (by positivity) (Real.exp_pos _).le
      _ = (1 + 2 / η) * (Real.exp (-(η / 2) * p.1 ^ 2) * Real.exp (-(η / 2) * p.2 ^ 2)) := by
          ring

private lemma measurable_rescaledMajorIntegrand' (ℓ : ℕ) (k : ℕ → ℕ) (n : ℕ) :
    Measurable (rescaledMajorIntegrand ℓ k n) := by
  have hsum : Measurable fun p : ℝ × ℝ ↦ ∑' δ : Fin ℓ → ℕ+,
      (∏ j : Fin ℓ, ((δ j : ℕ) : ℂ) ^ ((ℓ : ℤ) - 2 - (j : ℤ))) *
        Complex.exp (-(((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℂ) * (saddleT ℓ n (k n) : ℂ)) *
        (1 - Complex.exp (Complex.I *
          ((p.2 : ℂ) + (((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℂ) * (p.1 : ℂ)))) := by
    refine Measurable.tsum fun δ ↦ ?_; fun_prop
  have hQ : Measurable fun p : ℝ × ℝ ↦
      saddleQ ℓ n (k n) (saddleT ℓ n (k n)) (saddleRho ℓ n (k n)) p.1 p.2 := by
    simp_rw [saddleQ_apply]
    exact ((measurable_const.mul (Complex.continuous_ofReal.measurable.comp measurable_fst)).add
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp measurable_snd))).add
      (measurable_const.mul hsum)
  have hI : Measurable fun p : ℝ × ℝ ↦
      saddleIntegrand ℓ n (k n) (saddleT ℓ n (k n)) (saddleRho ℓ n (k n)) p.1 p.2 := by
    simp_rw [saddleIntegrand_apply]; exact Complex.continuous_exp.measurable.comp hQ.neg
  rw [rescaledMajorIntegrand_def]
  have hset : MeasurableSet {p : ℝ × ℝ |
      |p.1| ≤ saddleT ℓ n (k n) / saddleLambda ℓ n (k n) ∧
        |p.2| ≤ (Real.pi / 2) / saddleMu ℓ n (k n)} :=
    ((continuous_abs.comp continuous_fst).measurable measurableSet_Iic).inter
      ((continuous_abs.comp continuous_snd).measurable measurableSet_Iic)
  exact Measurable.ite hset (hI.comp ((continuous_const.mul continuous_fst).prodMk
    (continuous_const.mul continuous_snd)).measurable) measurable_const

private lemma tendsto_rescaledMajor_pt {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))) atTop (𝓝 s))
    (p : ℝ × ℝ) :
    Tendsto (fun n : ℕ ↦ rescaledMajorIntegrand ℓ k n p) atTop
      (𝓝 ((Real.exp (-saddleQuadLimit ℓ s p.1 p.2) : ℝ) : ℂ)) := by
  have hp1 : ∀ᶠ n : ℕ in atTop, |p.1| ≤ saddleT ℓ n (k n) / saddleLambda ℓ n (k n) :=
    (tendsto_saddleT_div_saddleLambda_atTop hℓ hs0 hs1 hk).eventually (eventually_ge_atTop |p.1|)
  have hmu_div : Tendsto (fun n : ℕ ↦ (Real.pi / 2) / saddleMu ℓ n (k n)) atTop atTop := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_saddleMu_atTop hℓ hs0 hs1 hk).const_mul_atTop (half_pos Real.pi_pos)
  have hp2 : ∀ᶠ n : ℕ in atTop, |p.2| ≤ (Real.pi / 2) / saddleMu ℓ n (k n) :=
    hmu_div.eventually (eventually_ge_atTop |p.2|)
  have hcexp := (Complex.continuous_exp.continuousAt.tendsto.comp
    (tendsto_saddleQ_rescaled hℓ hs0 hs1 hk p.1 p.2).neg)
  rw [← Complex.ofReal_neg, ← Complex.ofReal_exp] at hcexp
  refine hcexp.congr' ?_
  filter_upwards [hp1, hp2] with n h1 h2
  dsimp only [Function.comp_def]
  rw [rescaledMajorIntegrand_apply]
  split_ifs with h
  · rw [saddleIntegrand_apply]
  · exact absurd ⟨h1, h2⟩ h

private lemma tendsto_rescaled_cos_integral {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {s : ℝ} (hs0 : 0 < s)
    (hs1 : s < 1) {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))) atTop (𝓝 s)) :
    Tendsto (fun n : ℕ ↦ ∫ p : ℝ × ℝ,
        ((1 - Real.cos (saddleMu ℓ n (k n) * p.2)) / saddleMu ℓ n (k n) ^ 2) *
          (rescaledMajorIntegrand ℓ k n p).re) atTop
      (𝓝 (((ℓ : ℝ) / (2 * saddleAsympRho ℓ s)) *
        (2 * Real.pi * Real.sqrt (ℓ : ℝ) / saddleAsympRho ℓ s))) := by
  obtain ⟨η_maj, hη_pos, hQ_ev⟩ := exists_majorPatch_re_saddleQ_ge hℓ hs0 hs1 hk
  let bound : ℝ × ℝ → ℝ := fun p ↦
    (1 + 2 / η_maj) * Real.exp (-(η_maj / 2) * (p.1 ^ 2 + p.2 ^ 2))
  have ht_lt_pi : ∀ᶠ n : ℕ in atTop, saddleT ℓ n (k n) < Real.pi :=
    ((tendsto_saddleT_nhdsGT_zero hℓ hs0 hs1 hk).mono_right nhdsWithin_le_nhds).eventually
      (Iio_mem_nhds Real.pi_pos)
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable (fun p : ℝ × ℝ ↦
      ((1 - Real.cos (saddleMu ℓ n (k n) * p.2)) / saddleMu ℓ n (k n) ^ 2) *
        (rescaledMajorIntegrand ℓ k n p).re) volume := fun n ↦
    (((continuous_const.sub (Real.continuous_cos.comp
        (continuous_const.mul continuous_snd))).div_const _).measurable.mul
      (Complex.continuous_re.measurable.comp
        (measurable_rescaledMajorIntegrand' ℓ k n))).aestronglyMeasurable
  have hbound_ev : ∀ᶠ n : ℕ in atTop, ∀ᵐ p : ℝ × ℝ,
      ‖((1 - Real.cos (saddleMu ℓ n (k n) * p.2)) / saddleMu ℓ n (k n) ^ 2) *
          (rescaledMajorIntegrand ℓ k n p).re‖ ≤ bound p := by
    filter_upwards [eventually_pos_lt_of_tendsto hℓ hs0 hs1 hk, ht_lt_pi, hQ_ev] with
      n ⟨hk_pos, hkn⟩ _ hQn
    refine Filter.Eventually.of_forall fun p ↦ ?_
    have hlam_pos : 0 < saddleLambda ℓ n (k n) := saddleLambda_pos hℓ hk_pos hkn
    have hmu_pos : 0 < saddleMu ℓ n (k n) := saddleMu_pos hℓ hk_pos hkn
    have hcos_nn : 0 ≤ (1 - Real.cos (saddleMu ℓ n (k n) * p.2)) / saddleMu ℓ n (k n) ^ 2 :=
      div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (sq_nonneg _)
    have hcos_le : (1 - Real.cos (saddleMu ℓ n (k n) * p.2)) / saddleMu ℓ n (k n) ^ 2 ≤
        p.2 ^ 2 / 2 := by
      have h1 := one_sub_cos_le_half_sq (saddleMu ℓ n (k n) * p.2)
      rw [div_le_iff₀ (sq_pos_of_pos hmu_pos)]
      linarith [show (saddleMu ℓ n (k n) * p.2) ^ 2 / 2 =
        (p.2 ^ 2 / 2) * saddleMu ℓ n (k n) ^ 2 by ring]
    have hre_le : |(rescaledMajorIntegrand ℓ k n p).re| ≤
        Real.exp (-η_maj * (p.1 ^ 2 + p.2 ^ 2)) := by
      rw [rescaledMajorIntegrand_apply]
      split_ifs with h
      · have hmem : (saddleLambda ℓ n (k n) * p.1, saddleMu ℓ n (k n) * p.2) ∈
            majorPatch (saddleT ℓ n (k n)) := by
          have h1 : |saddleLambda ℓ n (k n) * p.1| ≤ saddleT ℓ n (k n) := by
            rw [abs_mul, abs_of_pos hlam_pos, mul_comm]; exact (le_div_iff₀ hlam_pos).mp h.1
          have h2 : |saddleMu ℓ n (k n) * p.2| ≤ Real.pi / 2 := by
            rw [abs_mul, abs_of_pos hmu_pos, mul_comm]; exact (le_div_iff₀ hmu_pos).mp h.2
          have hb1 := abs_le.mp h1
          have hb2 := abs_le.mp h2
          have hpi := Real.pi_pos
          exact mem_majorPatch.mpr ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, h1, h2⟩
        have hre := hQn (saddleLambda ℓ n (k n) * p.1) (saddleMu ℓ n (k n) * p.2) hmem
        have hquad : (saddleLambda ℓ n (k n))⁻¹ ^ 2 * (saddleLambda ℓ n (k n) * p.1) ^ 2 +
            (saddleMu ℓ n (k n))⁻¹ ^ 2 * (saddleMu ℓ n (k n) * p.2) ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
          field_simp [hlam_pos.ne', hmu_pos.ne']
        rw [hquad] at hre
        calc |(saddleIntegrand ℓ n (k n) (saddleT ℓ n (k n)) (saddleRho ℓ n (k n))
                (saddleLambda ℓ n (k n) * p.1) (saddleMu ℓ n (k n) * p.2)).re|
            ≤ ‖saddleIntegrand ℓ n (k n) (saddleT ℓ n (k n)) (saddleRho ℓ n (k n))
                (saddleLambda ℓ n (k n) * p.1) (saddleMu ℓ n (k n) * p.2)‖ :=
              Complex.abs_re_le_norm _
          _ = Real.exp (-(saddleQ ℓ n (k n) (saddleT ℓ n (k n)) (saddleRho ℓ n (k n))
                (saddleLambda ℓ n (k n) * p.1) (saddleMu ℓ n (k n) * p.2)).re) := by
              rw [saddleIntegrand_apply, Complex.norm_exp, Complex.neg_re]
          _ ≤ Real.exp (-η_maj * (p.1 ^ 2 + p.2 ^ 2)) := Real.exp_le_exp.mpr (by linarith)
      · rw [Complex.zero_re, abs_zero]; exact (Real.exp_pos _).le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hcos_nn]
    calc ((1 - Real.cos (saddleMu ℓ n (k n) * p.2)) / saddleMu ℓ n (k n) ^ 2) *
          |(rescaledMajorIntegrand ℓ k n p).re|
        ≤ (p.2 ^ 2 / 2) * Real.exp (-η_maj * (p.1 ^ 2 + p.2 ^ 2)) :=
          mul_le_mul hcos_le hre_le (abs_nonneg _) (by positivity)
      _ ≤ bound p := (rescaledMajor_re_bound_le hη_pos p).1
  have hmu0 : Tendsto (fun n : ℕ ↦ saddleMu ℓ n (k n)) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp (tendsto_inv_saddleMu_atTop hℓ hs0 hs1 hk))
    simpa [Function.comp_def, inv_inv] using h
  have hmu_ne : ∀ᶠ n : ℕ in atTop, saddleMu ℓ n (k n) ≠ 0 :=
    (eventually_pos_lt_of_tendsto hℓ hs0 hs1 hk).mono fun n ⟨hk_pos, hkn⟩ ↦
      (saddleMu_pos hℓ hk_pos hkn).ne'
  have hlim_pt : ∀ᵐ p : ℝ × ℝ, Tendsto (fun n : ℕ ↦
      ((1 - Real.cos (saddleMu ℓ n (k n) * p.2)) / saddleMu ℓ n (k n) ^ 2) *
        (rescaledMajorIntegrand ℓ k n p).re) atTop
      (𝓝 ((p.2 ^ 2 / 2) * Real.exp (-saddleQuadLimit ℓ s p.1 p.2))) := by
    refine Filter.Eventually.of_forall fun p ↦ ?_
    have hre := Complex.continuous_re.continuousAt.tendsto.comp
      (tendsto_rescaledMajor_pt hℓ hs0 hs1 hk p)
    rw [Complex.ofReal_re] at hre
    exact (tendsto_one_sub_cos_div_sq hmu0 hmu_ne p.2).mul hre
  have hdct := MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound
    (Eventually.of_forall hmeas) hbound_ev (rescaledMajor_re_bound_int hη_pos) hlim_pt
  rwa [(integral_sq_snd_exp_neg_saddleQuadLimit hℓ hs0).2] at hdct

private lemma tendsto_rescaled_sin_integral_zero {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {s : ℝ} (hs0 : 0 < s)
    (hs1 : s < 1) {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))) atTop (𝓝 s)) :
    Tendsto (fun n : ℕ ↦ ∫ p : ℝ × ℝ,
        (Real.sin (saddleMu ℓ n (k n) * p.2) / saddleMu ℓ n (k n)) *
          (rescaledMajorIntegrand ℓ k n p).im) atTop (𝓝 0) := by
  obtain ⟨η_maj, hη_pos, hQ_ev⟩ := exists_majorPatch_re_saddleQ_ge hℓ hs0 hs1 hk
  let bound : ℝ × ℝ → ℝ := fun p ↦
    (1 + 2 / η_maj) * Real.exp (-(η_maj / 2) * (p.1 ^ 2 + p.2 ^ 2))
  have ht_lt_pi : ∀ᶠ n : ℕ in atTop, saddleT ℓ n (k n) < Real.pi :=
    ((tendsto_saddleT_nhdsGT_zero hℓ hs0 hs1 hk).mono_right nhdsWithin_le_nhds).eventually
      (Iio_mem_nhds Real.pi_pos)
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable (fun p : ℝ × ℝ ↦
      (Real.sin (saddleMu ℓ n (k n) * p.2) / saddleMu ℓ n (k n)) *
        (rescaledMajorIntegrand ℓ k n p).im) volume := fun n ↦
    (((Real.continuous_sin.comp (continuous_const.mul continuous_snd)).div_const _).measurable.mul
      (Complex.continuous_im.measurable.comp
        (measurable_rescaledMajorIntegrand' ℓ k n))).aestronglyMeasurable
  have hbound_ev : ∀ᶠ n : ℕ in atTop, ∀ᵐ p : ℝ × ℝ,
      ‖(Real.sin (saddleMu ℓ n (k n) * p.2) / saddleMu ℓ n (k n)) *
          (rescaledMajorIntegrand ℓ k n p).im‖ ≤ bound p := by
    filter_upwards [eventually_pos_lt_of_tendsto hℓ hs0 hs1 hk, ht_lt_pi, hQ_ev] with
      n ⟨hk_pos, hkn⟩ _ hQn
    refine Filter.Eventually.of_forall fun p ↦ ?_
    have hlam_pos : 0 < saddleLambda ℓ n (k n) := saddleLambda_pos hℓ hk_pos hkn
    have hmu_pos : 0 < saddleMu ℓ n (k n) := saddleMu_pos hℓ hk_pos hkn
    have hsin_le : |Real.sin (saddleMu ℓ n (k n) * p.2) / saddleMu ℓ n (k n)| ≤ |p.2| := by
      rw [abs_div, abs_of_pos hmu_pos, div_le_iff₀ hmu_pos]
      calc |Real.sin (saddleMu ℓ n (k n) * p.2)|
          ≤ |saddleMu ℓ n (k n) * p.2| := Real.abs_sin_le_abs
        _ = |p.2| * saddleMu ℓ n (k n) := by rw [abs_mul, abs_of_pos hmu_pos, mul_comm]
    have him_le : |(rescaledMajorIntegrand ℓ k n p).im| ≤
        Real.exp (-η_maj * (p.1 ^ 2 + p.2 ^ 2)) := by
      rw [rescaledMajorIntegrand_apply]
      split_ifs with h
      · have hmem : (saddleLambda ℓ n (k n) * p.1, saddleMu ℓ n (k n) * p.2) ∈
            majorPatch (saddleT ℓ n (k n)) := by
          have h1 : |saddleLambda ℓ n (k n) * p.1| ≤ saddleT ℓ n (k n) := by
            rw [abs_mul, abs_of_pos hlam_pos, mul_comm]; exact (le_div_iff₀ hlam_pos).mp h.1
          have h2 : |saddleMu ℓ n (k n) * p.2| ≤ Real.pi / 2 := by
            rw [abs_mul, abs_of_pos hmu_pos, mul_comm]; exact (le_div_iff₀ hmu_pos).mp h.2
          have hb1 := abs_le.mp h1
          have hb2 := abs_le.mp h2
          have hpi := Real.pi_pos
          exact mem_majorPatch.mpr ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, h1, h2⟩
        have hre := hQn (saddleLambda ℓ n (k n) * p.1) (saddleMu ℓ n (k n) * p.2) hmem
        have hquad : (saddleLambda ℓ n (k n))⁻¹ ^ 2 * (saddleLambda ℓ n (k n) * p.1) ^ 2 +
            (saddleMu ℓ n (k n))⁻¹ ^ 2 * (saddleMu ℓ n (k n) * p.2) ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
          field_simp [hlam_pos.ne', hmu_pos.ne']
        rw [hquad] at hre
        calc |(saddleIntegrand ℓ n (k n) (saddleT ℓ n (k n)) (saddleRho ℓ n (k n))
                (saddleLambda ℓ n (k n) * p.1) (saddleMu ℓ n (k n) * p.2)).im|
            ≤ ‖saddleIntegrand ℓ n (k n) (saddleT ℓ n (k n)) (saddleRho ℓ n (k n))
                (saddleLambda ℓ n (k n) * p.1) (saddleMu ℓ n (k n) * p.2)‖ :=
              Complex.abs_im_le_norm _
          _ = Real.exp (-(saddleQ ℓ n (k n) (saddleT ℓ n (k n)) (saddleRho ℓ n (k n))
                (saddleLambda ℓ n (k n) * p.1) (saddleMu ℓ n (k n) * p.2)).re) := by
              rw [saddleIntegrand_apply, Complex.norm_exp, Complex.neg_re]
          _ ≤ Real.exp (-η_maj * (p.1 ^ 2 + p.2 ^ 2)) := Real.exp_le_exp.mpr (by linarith)
      · rw [Complex.zero_im, abs_zero]; exact (Real.exp_pos _).le
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul hsin_le him_le (abs_nonneg _) (abs_nonneg _)).trans
      (rescaledMajor_re_bound_le hη_pos p).2
  have hmu_ne : ∀ᶠ n : ℕ in atTop, saddleMu ℓ n (k n) ≠ 0 :=
    (eventually_pos_lt_of_tendsto hℓ hs0 hs1 hk).mono fun n ⟨hk_pos, hkn⟩ ↦
      (saddleMu_pos hℓ hk_pos hkn).ne'
  have hlim_pt : ∀ᵐ p : ℝ × ℝ, Tendsto (fun n : ℕ ↦
      (Real.sin (saddleMu ℓ n (k n) * p.2) / saddleMu ℓ n (k n)) *
        (rescaledMajorIntegrand ℓ k n p).im) atTop (𝓝 0) := by
    refine Filter.Eventually.of_forall fun p ↦ ?_
    have him := Complex.continuous_im.continuousAt.tendsto.comp
      (tendsto_rescaledMajor_pt hℓ hs0 hs1 hk p)
    rw [Complex.ofReal_im] at him
    dsimp only [Function.comp_def] at him
    have hmul : Tendsto (fun n : ℕ ↦ |p.2| * |(rescaledMajorIntegrand ℓ k n p).im|) atTop
        (𝓝 0) := by
      simpa using (him.abs).const_mul |p.2|
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmul
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [hmu_ne] with n hμn
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have hμp : 0 < |saddleMu ℓ n (k n)| := abs_pos.mpr hμn
    rw [abs_div, div_le_iff₀ hμp]
    simpa [abs_mul, mul_comm] using Real.abs_sin_le_abs (x := saddleMu ℓ n (k n) * p.2)
  have hdct := MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound
    (Eventually.of_forall hmeas) hbound_ev (rescaledMajor_re_bound_int hη_pos) hlim_pt
  simpa using hdct

private lemma minorPatch_weighted_integral_zero {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {s : ℝ} (hs0 : 0 < s)
    (hs1 : s < 1) {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))) atTop (𝓝 s))
    (M : ℝ) (hM : 0 < M) (g : ℕ → ℝ × ℝ → ℝ)
    (hg : ∀ n p, ‖g n p‖ ≤ M * ‖saddleIntegrand ℓ n (k n) (saddleT ℓ n (k n))
      (saddleRho ℓ n (k n)) p.1 p.2‖)
    (p_mu : ℕ → ℝ) (hpmu : ∀ᶠ n : ℕ in atTop, |p_mu n| ≤ (saddleMu ℓ n (k n))⁻¹ ^ 2) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * p_mu n *
      ((2 * Real.pi)⁻¹ ^ 2 * ∫ p in minorPatch (saddleT ℓ n (k n)), g n p)) atTop (𝓝 0) := by
  obtain ⟨η_min, hη_pos, hmin_ev⟩ := exists_norm_minorPatch_integral_le hℓ hs0 hs1 hk
  have hrho_pos := saddleAsympRho_pos hℓ hs0
  have hmu_sq := inv_saddleMu_sq_le_atTop hℓ hs0 hs1 hk
  have hpre_bd : ‖((2 * Real.pi : ℂ)⁻¹ * (2 * Real.pi : ℂ)⁻¹)‖ = (2 * Real.pi)⁻¹ ^ 2 := by
    rw [norm_mul, norm_inv, norm_mul, Complex.norm_two, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, sq]
  set B : Set (ℝ × ℝ) := Set.Ioo (-Real.pi) Real.pi ×ˢ Set.Ioo (-Real.pi) Real.pi
  have hB_vol : volume B = ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (2 * Real.pi) := by
    rw [show B = Set.Ioo (-Real.pi) Real.pi ×ˢ Set.Ioo (-Real.pi) Real.pi from rfl,
      MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod, Real.volume_Ioo]
    simp [show Real.pi - -Real.pi = 2 * Real.pi by ring]
  have hB_lt : volume B < ⊤ := by
    rw [hB_vol]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hB_real : volume.real B = (2 * Real.pi) ^ 2 := by
    rw [MeasureTheory.Measure.real_def, hB_vol, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), sq]
  obtain ⟨η_min', hη_pos', hQ_ev⟩ := exists_minorPatch_re_saddleQ_ge hℓ hs0 hs1 hk
  have hbd : ∀ᶠ n : ℕ in atTop,
      ‖(n : ℝ) * p_mu n *
          ((2 * Real.pi)⁻¹ ^ 2 * ∫ p in minorPatch (saddleT ℓ n (k n)), g n p)‖ ≤
        (M * (2 / saddleAsympRho ℓ s)) *
          ((n : ℝ) ^ 2 * Real.exp (-η_min' * (n : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ)))) := by
    filter_upwards [hpmu, hmu_sq, hQ_ev] with n hpn hmun hQn
    have hvol_lt : volume (minorPatch (saddleT ℓ n (k n))) < ⊤ :=
      lt_of_le_of_lt (measure_mono (minorPatch_subset_box _)) hB_lt
    have hvol_le : volume.real (minorPatch (saddleT ℓ n (k n))) ≤ (2 * Real.pi) ^ 2 :=
      (MeasureTheory.measureReal_mono (minorPatch_subset_box _) hB_lt.ne).trans_eq hB_real
    have hpt : ∀ p ∈ minorPatch (saddleT ℓ n (k n)),
        ‖g n p‖ ≤ M * Real.exp (-η_min' * (n : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ))) := fun p hp ↦ by
      refine (hg n p).trans (mul_le_mul_of_nonneg_left ?_ hM.le)
      rw [saddleIntegrand_apply, Complex.norm_exp, neg_re]
      exact Real.exp_le_exp.mpr (by linarith [hQn p.1 p.2 hp])
    have hint_le := MeasureTheory.norm_setIntegral_le_of_norm_le_const hvol_lt hpt
    have hpi_le : (2 * Real.pi)⁻¹ ^ 2 *
        ‖∫ p in minorPatch (saddleT ℓ n (k n)), g n p‖ ≤
        M * Real.exp (-η_min' * (n : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ))) := by
      calc (2 * Real.pi)⁻¹ ^ 2 * ‖∫ p in minorPatch (saddleT ℓ n (k n)), g n p‖
          ≤ (2 * Real.pi)⁻¹ ^ 2 *
              (M * Real.exp (-η_min' * (n : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ))) *
                volume.real (minorPatch (saddleT ℓ n (k n)))) :=
            mul_le_mul_of_nonneg_left hint_le (by positivity)
        _ ≤ (2 * Real.pi)⁻¹ ^ 2 *
              (M * Real.exp (-η_min' * (n : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ))) * (2 * Real.pi) ^ 2) := by
            gcongr
        _ = M * Real.exp (-η_min' * (n : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ))) := by
            field_simp [Real.pi_ne_zero]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg n), abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ (2 * Real.pi)⁻¹ ^ 2)]
    calc (n : ℝ) * |p_mu n| *
          ((2 * Real.pi)⁻¹ ^ 2 * |∫ p in minorPatch (saddleT ℓ n (k n)), g n p|)
        ≤ (n : ℝ) * ((2 / saddleAsympRho ℓ s) * (n : ℝ)) *
            (M * Real.exp (-η_min' * (n : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ)))) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (hpn.trans hmun) (Nat.cast_nonneg n))
            (by simpa only [Real.norm_eq_abs] using hpi_le) (by positivity) (by positivity)
      _ = (M * (2 / saddleAsympRho ℓ s)) *
            ((n : ℝ) ^ 2 * Real.exp (-η_min' * (n : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ)))) := by ring
  have hlim := (tendsto_natCast_sq_mul_exp_neg_rpow hℓ hη_pos').const_mul
    (M * (2 / saddleAsympRho ℓ s))
  rw [mul_zero] at hlim
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ norm_nonneg _) hbd

private lemma norm_one_sub_cexp_I_le' (x : ℝ) :
    ‖1 - Complex.exp (Complex.I * (x : ℂ))‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one, Complex.norm_exp, show (Complex.I * (x : ℂ)).re = 0 by simp, Real.exp_zero]
  norm_num

private lemma norm_saddleQ_term_le'' (ℓ : ℕ) (t θ ω : ℝ) (δ : Fin ℓ → ℕ+) :
    ‖(∏ j : Fin ℓ, ((δ j : ℕ) : ℂ) ^ ((ℓ : ℤ) - 2 - (j : ℤ))) *
      Complex.exp (-(((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℂ) * (t : ℂ)) *
      (1 - Complex.exp (Complex.I *
        ((ω : ℂ) + (((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℂ) * (θ : ℂ))))‖ ≤
      2 * ((∏ j : Fin ℓ, ((δ j : ℕ) : ℝ) ^ (((ℓ : ℤ) - 1) - (j : ℤ) - 1)) *
        Real.exp (-(((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℝ) * t)) := by
  set P : ℕ := ∏ j : Fin ℓ, (δ j : ℕ)
  have hrot : ‖1 - Complex.exp (Complex.I * ((ω : ℂ) + ((P : ℕ) : ℂ) * (θ : ℂ)))‖ ≤ 2 := by
    simpa [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_natCast] using
      norm_one_sub_cexp_I_le' (ω + ((P : ℕ) : ℝ) * θ)
  have hcoeff : ‖(∏ j : Fin ℓ, ((δ j : ℕ) : ℂ) ^ ((ℓ : ℤ) - 2 - (j : ℤ))) *
        Complex.exp (-((P : ℕ) : ℂ) * (t : ℂ))‖ =
      (∏ j : Fin ℓ, ((δ j : ℕ) : ℝ) ^ (((ℓ : ℤ) - 1) - (j : ℤ) - 1)) *
        Real.exp (-((P : ℕ) : ℝ) * t) := by
    rw [norm_mul, norm_prod, Complex.norm_exp,
      show (-((P : ℕ) : ℂ) * (t : ℂ)).re = -((P : ℕ) : ℝ) * t by simp]
    congr 1
    exact Finset.prod_congr rfl fun j _ ↦ by
      rw [norm_zpow, Complex.norm_natCast]; congr 1; ring
  have hnn : 0 ≤ (∏ j : Fin ℓ, ((δ j : ℕ) : ℝ) ^ (((ℓ : ℤ) - 1) - (j : ℤ) - 1)) *
      Real.exp (-((P : ℕ) : ℝ) * t) :=
    mul_nonneg (Finset.prod_nonneg fun j _ ↦ zpow_nonneg (Nat.cast_nonneg _) _) (Real.exp_pos _).le
  rw [norm_mul, hcoeff]; linarith [mul_le_mul_of_nonneg_left hrot hnn]

private lemma continuous_saddleIntegrand' (ℓ n k : ℕ) {t ρ : ℝ} (ht : 0 < t) :
    Continuous fun p : ℝ × ℝ ↦ saddleIntegrand ℓ n k t ρ p.1 p.2 := by
  have hsum : Continuous fun p : ℝ × ℝ ↦ ∑' δ : Fin ℓ → ℕ+,
      (∏ j : Fin ℓ, ((δ j : ℕ) : ℂ) ^ ((ℓ : ℤ) - 2 - (j : ℤ))) *
        Complex.exp (-(((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℂ) * (t : ℂ)) *
        (1 - Complex.exp (Complex.I *
          ((p.2 : ℂ) + (((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℂ) * (p.1 : ℂ)))) :=
    continuousOn_univ.mp (continuousOn_tsum (u := fun δ : Fin ℓ → ℕ+ ↦ 2 *
        ((∏ j : Fin ℓ, ((δ j : ℕ) : ℝ) ^ (((ℓ : ℤ) - 1) - (j : ℤ) - 1)) *
          Real.exp (-(((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℝ) * t)))
      (fun _ ↦ Continuous.continuousOn (by fun_prop))
      ((summable_staircaseZ_term ℓ ((ℓ : ℤ) - 1) ht).mul_left 2)
      fun δ p _ ↦ norm_saddleQ_term_le'' ℓ t p.1 p.2 δ)
  have hQ : Continuous fun p : ℝ × ℝ ↦ saddleQ ℓ n k t ρ p.1 p.2 := by
    simp_rw [saddleQ_apply]
    exact ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).add
      (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))).add
      (continuous_const.mul hsum)
  rw [saddleIntegrand_def]; exact Complex.continuous_exp.comp hQ.neg

/-- Cosine difference limit on the common contour:
$$\frac{I_{n,0} - C_n}{\mu_n^2 I_{n,0}} \longrightarrow \frac{\ell}{2 \rho_\infty}$$
as $n \to \infty$. -/
theorem tendsto_cosDiff_div_mu_sq {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))) atTop (𝓝 s)) :
    Tendsto (fun n : ℕ ↦
      (saddleReIntegral ℓ n (k n) (saddleT ℓ n (k n)) (saddleRho ℓ n (k n)) -
          saddleCosPart ℓ n (k n) (saddleT ℓ n (k n)) (saddleRho ℓ n (k n))) /
        (saddleMu ℓ n (k n) ^ 2 *
          saddleReIntegral ℓ n (k n) (saddleT ℓ n (k n)) (saddleRho ℓ n (k n))))
      atTop (𝓝 ((ℓ : ℝ) / (2 * saddleAsympRho ℓ s))) := by
  have hpre : Tendsto (fun n : ℕ ↦
      ((n : ℝ) * saddleLambda ℓ n (k n) * saddleMu ℓ n (k n)) * (2 * Real.pi)⁻¹ ^ 2)
      atTop (𝓝 ((Real.sqrt (((ℓ : ℝ) - 1) / (ℓ : ℝ)) * saddleAsympRho ℓ s) *
        (2 * Real.pi)⁻¹ ^ 2)) := by
    have hreal := tendsto_saddleLambda_mul_saddleMu_mul_n hℓ hs0 hs1 hk
    rw [← saddleAsympRho_apply] at hreal
    exact hreal.mul_const _
  have hmaj := hpre.mul (tendsto_rescaled_cos_integral hℓ hs0 hs1 hk)
  let g : ℕ → ℝ × ℝ → ℝ := fun n p ↦
    (1 - Real.cos p.2) * (saddleIntegrand ℓ n (k n) (saddleT ℓ n (k n)) (saddleRho ℓ n (k n))
      p.1 p.2).re
  have hg_bd : ∀ n p, ‖g n p‖ ≤ 2 * ‖saddleIntegrand ℓ n (k n) (saddleT ℓ n (k n))
      (saddleRho ℓ n (k n)) p.1 p.2‖ := fun n p ↦ by
    dsimp only [g]
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |1 - Real.cos p.2| ≤ 2 :=
      (abs_sub (1 : ℝ) (Real.cos p.2)).trans
        (by linarith [Real.abs_cos_le_one p.2, abs_one (α := ℝ)])
    exact mul_le_mul h1 (Complex.abs_re_le_norm _) (abs_nonneg _) (by norm_num)
  have hpmu : ∀ᶠ n : ℕ in atTop, |(saddleMu ℓ n (k n) ^ 2)⁻¹| ≤ (saddleMu ℓ n (k n))⁻¹ ^ 2 := by
    filter_upwards with n
    rw [abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _)), inv_pow]
  have hmin := minorPatch_weighted_integral_zero hℓ hs0 hs1 hk 2 two_pos g hg_bd
    (fun n ↦ (saddleMu ℓ n (k n) ^ 2)⁻¹) hpmu
  have htot := hmaj.add hmin
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
  have hℓ1_nn : (0 : ℝ) ≤ (ℓ : ℝ) - 1 := by
    linarith [show (2 : ℝ) ≤ (ℓ : ℝ) by exact_mod_cast hℓ]
  have hρ_ne : saddleAsympRho ℓ s ≠ 0 := (saddleAsympRho_pos hℓ hs0).ne'
  have hc_pos : 0 < Real.sqrt ((ℓ : ℝ) - 1) / (2 * Real.pi) :=
    div_pos (Real.sqrt_pos.mpr (by linarith [show (2 : ℝ) ≤ (ℓ : ℝ) by exact_mod_cast hℓ]))
      (by positivity)
  have hlim_num : Real.sqrt (((ℓ : ℝ) - 1) / (ℓ : ℝ)) * saddleAsympRho ℓ s *
      (2 * Real.pi)⁻¹ ^ 2 *
      (((ℓ : ℝ) / (2 * saddleAsympRho ℓ s)) *
        (2 * Real.pi * Real.sqrt (ℓ : ℝ) / saddleAsympRho ℓ s)) + 0 =
      ((ℓ : ℝ) / (2 * saddleAsympRho ℓ s)) * (Real.sqrt ((ℓ : ℝ) - 1) / (2 * Real.pi)) := by
    have hsqrt_mul : Real.sqrt (((ℓ : ℝ) - 1) / (ℓ : ℝ)) * Real.sqrt (ℓ : ℝ) =
        Real.sqrt ((ℓ : ℝ) - 1) := by
      rw [← Real.sqrt_mul (div_nonneg hℓ1_nn hℓ_pos.le), div_mul_cancel₀ _ hℓ_pos.ne']
    rw [add_zero]
    calc Real.sqrt (((ℓ : ℝ) - 1) / (ℓ : ℝ)) * saddleAsympRho ℓ s * (2 * Real.pi)⁻¹ ^ 2 *
          ((ℓ : ℝ) / (2 * saddleAsympRho ℓ s) *
            (2 * Real.pi * Real.sqrt (ℓ : ℝ) / saddleAsympRho ℓ s))
        = ((ℓ : ℝ) / (2 * saddleAsympRho ℓ s)) *
            (Real.sqrt (((ℓ : ℝ) - 1) / (ℓ : ℝ)) * Real.sqrt (ℓ : ℝ)) *
            (saddleAsympRho ℓ s / saddleAsympRho ℓ s) *
            (2 * Real.pi * (2 * Real.pi)⁻¹) * (2 * Real.pi)⁻¹ := by ring
      _ = ((ℓ : ℝ) / (2 * saddleAsympRho ℓ s)) * Real.sqrt ((ℓ : ℝ) - 1) * 1 * 1 *
            (2 * Real.pi)⁻¹ := by
          rw [hsqrt_mul, div_self hρ_ne, mul_inv_cancel₀ (by positivity)]
      _ = ((ℓ : ℝ) / (2 * saddleAsympRho ℓ s)) * (Real.sqrt ((ℓ : ℝ) - 1) / (2 * Real.pi)) := by
          ring
  rw [hlim_num] at htot
  have hnum_eq : Tendsto (fun n : ℕ ↦ (n : ℝ) *
      (saddleReIntegral ℓ n (k n) (saddleT ℓ n (k n)) (saddleRho ℓ n (k n)) -
        saddleCosPart ℓ n (k n) (saddleT ℓ n (k n)) (saddleRho ℓ n (k n))) /
      saddleMu ℓ n (k n) ^ 2) atTop
      (𝓝 (((ℓ : ℝ) / (2 * saddleAsympRho ℓ s)) *
        (Real.sqrt ((ℓ : ℝ) - 1) / (2 * Real.pi)))) := by
    refine htot.congr' ?_
    have ht_lt_pi : ∀ᶠ n : ℕ in atTop, saddleT ℓ n (k n) < Real.pi :=
      ((tendsto_saddleT_nhdsGT_zero hℓ hs0 hs1 hk).mono_right nhdsWithin_le_nhds).eventually
        (Iio_mem_nhds Real.pi_pos)
    filter_upwards [eventually_pos_lt_of_tendsto hℓ hs0 hs1 hk, ht_lt_pi] with
      n ⟨hk_pos, hkn⟩ ht_pi
    have ht_pos : 0 < saddleT ℓ n (k n) := saddleT_pos hℓ hk_pos hkn
    have hlam_pos : 0 < saddleLambda ℓ n (k n) := saddleLambda_pos hℓ hk_pos hkn
    have hmu_pos : 0 < saddleMu ℓ n (k n) := saddleMu_pos hℓ hk_pos hkn
    let B : Set (ℝ × ℝ) := Set.Ioo (-Real.pi) Real.pi ×ˢ Set.Ioo (-Real.pi) Real.pi
    have hint_c := integrableOn_box_saddleIntegrand ℓ n (k n) ht_pos (saddleRho ℓ n (k n))
    have hint_re : IntegrableOn (fun p : ℝ × ℝ ↦
        (saddleIntegrand ℓ n (k n) (saddleT ℓ n (k n)) (saddleRho ℓ n (k n)) p.1 p.2).re) B :=
      Complex.reCLM.integrable_comp hint_c
    have hcos_re : IntegrableOn (fun p : ℝ × ℝ ↦ Real.cos p.2 *
        (saddleIntegrand ℓ n (k n) (saddleT ℓ n (k n)) (saddleRho ℓ n (k n)) p.1 p.2).re) B :=
      hint_re.bdd_mul (c := 1) (Continuous.aestronglyMeasurable (by fun_prop))
        (Eventually.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one p.2)
    have hdiff_int : IntegrableOn (g n) B := by
      have hsub := hint_re.sub hcos_re
      refine hsub.congr_fun (fun p _ ↦ ?_) (measurableSet_Ioo.prod measurableSet_Ioo)
      dsimp only [Pi.sub_apply, g]; ring
    have hsplit : (∫ p in B, g n p) =
        (∫ p in majorPatch (saddleT ℓ n (k n)), g n p) +
          ∫ p in minorPatch (saddleT ℓ n (k n)), g n p := by
      have hm1 : IntegrableOn (g n) (majorPatch (saddleT ℓ n (k n))) :=
        hdiff_int.mono_set (majorPatch_subset_box _)
      have hm2 : IntegrableOn (g n) (minorPatch (saddleT ℓ n (k n))) :=
        hdiff_int.mono_set (minorPatch_subset_box _)
      rw [show B = majorPatch (saddleT ℓ n (k n)) ∪ minorPatch (saddleT ℓ n (k n)) from
        (majorPatch_union_minorPatch _).symm]
      exact MeasureTheory.setIntegral_union (disjoint_majorPatch_minorPatch _)
        (measurableSet_minorPatch _) hm1 hm2
    have hg_cont : Continuous (g n) := by
      have hsc := continuous_saddleIntegrand' ℓ n (k n) ht_pos (ρ := saddleRho ℓ n (k n))
      dsimp only [g]
      exact (continuous_const.sub (Real.continuous_cos.comp continuous_snd)).mul
        (Complex.continuous_re.comp hsc)
    have hmaj_eq := setIntegral_majorPatch_real_eq_rescaled hℓ k hk_pos hkn ht_pi (g n) hg_cont
    have hres_eq : (∫ p : ℝ × ℝ,
          if |p.1| ≤ saddleT ℓ n (k n) / saddleLambda ℓ n (k n) ∧
              |p.2| ≤ (Real.pi / 2) / saddleMu ℓ n (k n) then
            g n (saddleLambda ℓ n (k n) * p.1, saddleMu ℓ n (k n) * p.2)
          else 0) =
        saddleMu ℓ n (k n) ^ 2 * ∫ p : ℝ × ℝ,
          ((1 - Real.cos (saddleMu ℓ n (k n) * p.2)) / saddleMu ℓ n (k n) ^ 2) *
            (rescaledMajorIntegrand ℓ k n p).re := by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
      dsimp only
      rw [rescaledMajorIntegrand_apply]
      split_ifs with h
      · dsimp only [g]; field_simp [hmu_pos.ne']
      · simp
    rw [saddleReIntegral_eq_setIntegral ℓ n (k n) ht_pos (saddleRho ℓ n (k n)),
      saddleCosPart_def]
    change _ = (n : ℝ) * ((2 * Real.pi)⁻¹ ^ 2 * (∫ p in B,
        (saddleIntegrand ℓ n (k n) (saddleT ℓ n (k n)) (saddleRho ℓ n (k n)) p.1 p.2).re) -
        (2 * Real.pi)⁻¹ ^ 2 * (∫ p in B, Real.cos p.2 *
          (saddleIntegrand ℓ n (k n) (saddleT ℓ n (k n)) (saddleRho ℓ n (k n)) p.1 p.2).re)) /
        saddleMu ℓ n (k n) ^ 2
    rw [← mul_sub, ← MeasureTheory.integral_sub hint_re hcos_re,
      show (∫ p in B, ((saddleIntegrand ℓ n (k n) (saddleT ℓ n (k n))
            (saddleRho ℓ n (k n)) p.1 p.2).re -
          Real.cos p.2 * (saddleIntegrand ℓ n (k n) (saddleT ℓ n (k n))
            (saddleRho ℓ n (k n)) p.1 p.2).re)) = ∫ p in B, g n p from
        MeasureTheory.setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo)
          fun p _ ↦ by dsimp only [g]; ring,
      hsplit, hmaj_eq, hres_eq]
    field_simp [hmu_pos.ne']
  have hdiv := hnum_eq.div (tendsto_n_mul_saddleIntegral hℓ hs0 hs1 hk) hc_pos.ne'
  rw [mul_div_cancel_right₀ _ hc_pos.ne'] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only [Pi.div_apply]
  rw [← saddleReIntegral_def]
  field_simp [hn_ne]

/-- Sine contour integral decay on the common contour:
$$\frac{S_n}{\mu_n I_{n,0}} \longrightarrow 0$$
as $n \to \infty$. -/
theorem tendsto_sinPart_div_mu {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))) atTop (𝓝 s)) :
    Tendsto (fun n : ℕ ↦
      saddleSinPart ℓ n (k n) (saddleT ℓ n (k n)) (saddleRho ℓ n (k n)) /
        (saddleMu ℓ n (k n) *
          saddleReIntegral ℓ n (k n) (saddleT ℓ n (k n)) (saddleRho ℓ n (k n))))
      atTop (𝓝 0) := by
  have hpre : Tendsto (fun n : ℕ ↦
      ((n : ℝ) * saddleLambda ℓ n (k n) * saddleMu ℓ n (k n)) * (2 * Real.pi)⁻¹ ^ 2)
      atTop (𝓝 ((Real.sqrt (((ℓ : ℝ) - 1) / (ℓ : ℝ)) * saddleAsympRho ℓ s) *
        (2 * Real.pi)⁻¹ ^ 2)) := by
    have hreal := tendsto_saddleLambda_mul_saddleMu_mul_n hℓ hs0 hs1 hk
    rw [← saddleAsympRho_apply] at hreal
    exact hreal.mul_const _
  have hmaj := hpre.mul (tendsto_rescaled_sin_integral_zero hℓ hs0 hs1 hk)
  rw [mul_zero] at hmaj
  let g : ℕ → ℝ × ℝ → ℝ := fun n p ↦
    Real.sin p.2 * (saddleIntegrand ℓ n (k n) (saddleT ℓ n (k n)) (saddleRho ℓ n (k n))
      p.1 p.2).im
  have hg_bd : ∀ n p, ‖g n p‖ ≤ 1 * ‖saddleIntegrand ℓ n (k n) (saddleT ℓ n (k n))
      (saddleRho ℓ n (k n)) p.1 p.2‖ := fun n p ↦ by
    dsimp only [g]
    rw [one_mul, Real.norm_eq_abs, abs_mul]
    calc |Real.sin p.2| * |(saddleIntegrand ℓ n (k n) (saddleT ℓ n (k n))
            (saddleRho ℓ n (k n)) p.1 p.2).im|
        ≤ 1 * ‖saddleIntegrand ℓ n (k n) (saddleT ℓ n (k n)) (saddleRho ℓ n (k n)) p.1 p.2‖ :=
          mul_le_mul (Real.abs_sin_le_one p.2) (Complex.abs_im_le_norm _) (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  have hpmu : ∀ᶠ n : ℕ in atTop, |(saddleMu ℓ n (k n))⁻¹| ≤ (saddleMu ℓ n (k n))⁻¹ ^ 2 := by
    have hmu0 : Tendsto (fun n : ℕ ↦ saddleMu ℓ n (k n)) atTop (𝓝 0) := by
      have h := tendsto_inv_atTop_zero.comp (tendsto_inv_saddleMu_atTop hℓ hs0 hs1 hk)
      simpa [Function.comp_def, inv_inv] using h
    filter_upwards [(tendsto_inv_saddleMu_atTop hℓ hs0 hs1 hk).eventually_ge_atTop 1,
      eventually_pos_lt_of_tendsto hℓ hs0 hs1 hk] with n hinv1 ⟨hk_pos, hkn⟩
    have hmu_pos : 0 < saddleMu ℓ n (k n) := saddleMu_pos hℓ hk_pos hkn
    rw [abs_of_nonneg (inv_nonneg.mpr hmu_pos.le)]
    exact le_self_pow₀ hinv1 (by decide : 2 ≠ 0)
  have hmin := minorPatch_weighted_integral_zero hℓ hs0 hs1 hk 1 one_pos g hg_bd
    (fun n ↦ (saddleMu ℓ n (k n))⁻¹) hpmu
  have htot := hmaj.add hmin
  rw [add_zero] at htot
  have hc_pos : 0 < Real.sqrt ((ℓ : ℝ) - 1) / (2 * Real.pi) :=
    div_pos (Real.sqrt_pos.mpr (by linarith [show (2 : ℝ) ≤ (ℓ : ℝ) by exact_mod_cast hℓ]))
      (by positivity)
  have hnum_eq : Tendsto (fun n : ℕ ↦ (n : ℝ) *
      saddleSinPart ℓ n (k n) (saddleT ℓ n (k n)) (saddleRho ℓ n (k n)) /
      saddleMu ℓ n (k n)) atTop (𝓝 0) := by
    refine htot.congr' ?_
    have ht_lt_pi : ∀ᶠ n : ℕ in atTop, saddleT ℓ n (k n) < Real.pi :=
      ((tendsto_saddleT_nhdsGT_zero hℓ hs0 hs1 hk).mono_right nhdsWithin_le_nhds).eventually
        (Iio_mem_nhds Real.pi_pos)
    filter_upwards [eventually_pos_lt_of_tendsto hℓ hs0 hs1 hk, ht_lt_pi] with
      n ⟨hk_pos, hkn⟩ ht_pi
    have ht_pos : 0 < saddleT ℓ n (k n) := saddleT_pos hℓ hk_pos hkn
    have hmu_pos : 0 < saddleMu ℓ n (k n) := saddleMu_pos hℓ hk_pos hkn
    let B : Set (ℝ × ℝ) := Set.Ioo (-Real.pi) Real.pi ×ˢ Set.Ioo (-Real.pi) Real.pi
    have hint_c := integrableOn_box_saddleIntegrand ℓ n (k n) ht_pos (saddleRho ℓ n (k n))
    have hint_im : IntegrableOn (fun p : ℝ × ℝ ↦
        (saddleIntegrand ℓ n (k n) (saddleT ℓ n (k n)) (saddleRho ℓ n (k n)) p.1 p.2).im) B :=
      Complex.imCLM.integrable_comp hint_c
    have hsin_int : IntegrableOn (g n) B :=
      hint_im.bdd_mul (c := 1) (Continuous.aestronglyMeasurable (by fun_prop))
        (Eventually.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one p.2)
    have hsplit : (∫ p in B, g n p) =
        (∫ p in majorPatch (saddleT ℓ n (k n)), g n p) +
          ∫ p in minorPatch (saddleT ℓ n (k n)), g n p := by
      have hm1 : IntegrableOn (g n) (majorPatch (saddleT ℓ n (k n))) :=
        hsin_int.mono_set (majorPatch_subset_box _)
      have hm2 : IntegrableOn (g n) (minorPatch (saddleT ℓ n (k n))) :=
        hsin_int.mono_set (minorPatch_subset_box _)
      rw [show B = majorPatch (saddleT ℓ n (k n)) ∪ minorPatch (saddleT ℓ n (k n)) from
        (majorPatch_union_minorPatch _).symm]
      exact MeasureTheory.setIntegral_union (disjoint_majorPatch_minorPatch _)
        (measurableSet_minorPatch _) hm1 hm2
    have hg_cont : Continuous (g n) := by
      have hsc := continuous_saddleIntegrand' ℓ n (k n) ht_pos (ρ := saddleRho ℓ n (k n))
      dsimp only [g]
      exact (Real.continuous_sin.comp continuous_snd).mul (Complex.continuous_im.comp hsc)
    have hmaj_eq := setIntegral_majorPatch_real_eq_rescaled hℓ k hk_pos hkn ht_pi (g n) hg_cont
    have hres_eq : (∫ p : ℝ × ℝ,
          if |p.1| ≤ saddleT ℓ n (k n) / saddleLambda ℓ n (k n) ∧
              |p.2| ≤ (Real.pi / 2) / saddleMu ℓ n (k n) then
            g n (saddleLambda ℓ n (k n) * p.1, saddleMu ℓ n (k n) * p.2)
          else 0) =
        saddleMu ℓ n (k n) * ∫ p : ℝ × ℝ,
          (Real.sin (saddleMu ℓ n (k n) * p.2) / saddleMu ℓ n (k n)) *
            (rescaledMajorIntegrand ℓ k n p).im := by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
      dsimp only
      rw [rescaledMajorIntegrand_apply]
      split_ifs with h
      · dsimp only [g]; field_simp [hmu_pos.ne']
      · simp
    rw [saddleSinPart_def]
    change _ = (n : ℝ) * ((2 * Real.pi)⁻¹ ^ 2 * (∫ p in B, g n p)) / saddleMu ℓ n (k n)
    rw [hsplit, hmaj_eq, hres_eq]
    field_simp [hmu_pos.ne']
  have hdiv := hnum_eq.div (tendsto_n_mul_saddleIntegral hℓ hs0 hs1 hk) hc_pos.ne'
  rw [zero_div] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only [Pi.div_apply]
  rw [← saddleReIntegral_def]
  field_simp [hn_ne]

/-- Asymptotic of $\mu_n^2 n^{(\ell - 1)/\ell} / \rho_\infty \to s^{-1}$ as $n \to \infty$. -/
theorem tendsto_mu_sq_mul_rpow_div_asympRho {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {s : ℝ} (hs0 : 0 < s)
    (hs1 : s < 1) {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))) atTop (𝓝 s)) :
    Tendsto (fun n : ℕ ↦
      saddleMu ℓ n (k n) ^ 2 * (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ)) / saddleAsympRho ℓ s)
      atTop (𝓝 s⁻¹) := by
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
  have hℓ1_pos : (0 : ℝ) < (ℓ : ℝ) - 1 := by
    linarith [show (2 : ℝ) ≤ (ℓ : ℝ) by exact_mod_cast hℓ]
  have hK_pos := zetaProdConst_pos ℓ
  have hρ_pos := saddleAsympRho_pos hℓ hs0
  have hmu2 := (tendsto_saddleMu_div hℓ hs0 hs1 hk).pow 2
  have ht := (tendsto_saddleT_div_rpow hℓ hs0 hs1 hk).pow (ℓ - 1)
  have hprod := (hmu2.mul ht).const_mul
    (((ℓ : ℝ) - 1) ^ ℓ * s ^ (ℓ - 1) / (zetaProdConst ℓ * saddleAsympRho ℓ s))
  have hlim : ((ℓ : ℝ) - 1) ^ ℓ * s ^ (ℓ - 1) / (zetaProdConst ℓ * saddleAsympRho ℓ s) *
      (1 ^ 2 * 1 ^ (ℓ - 1)) = s⁻¹ := by
    rw [one_pow, one_pow, mul_one, mul_one, saddleAsympRho_apply]
    have hpow_s : s ^ ℓ = s * s ^ (ℓ - 1) := by
      calc s ^ ℓ = s ^ (1 + (ℓ - 1)) := by congr 1; omega
        _ = s * s ^ (ℓ - 1) := by rw [pow_add, pow_one]
    rw [hpow_s]
    field_simp [hs0.ne', hK_pos.ne', hℓ1_pos.ne']
  rw [hlim] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1, eventually_pos_lt_of_tendsto hℓ hs0 hs1 hk] with
    n hn ⟨hk_pos, hkn⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht_pos : 0 < saddleT ℓ n (k n) := saddleT_pos hℓ hk_pos hkn
  have hsqt : (saddleT ℓ n (k n) ^ (((ℓ : ℝ) - 1) / 2)) ^ 2 = saddleT ℓ n (k n) ^ (ℓ - 1) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul ht_pos.le, Nat.cast_ofNat,
      div_mul_cancel₀ _ two_ne_zero, ← Real.rpow_natCast, Nat.cast_sub (by omega : 1 ≤ ℓ),
      Nat.cast_one]
  have hrpow_n : ((n : ℝ) ^ (-(1 : ℝ) / (ℓ : ℝ))) ^ (ℓ - 1) =
      ((n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ)))⁻¹ := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ (-(1 : ℝ) / (ℓ : ℝ))) (ℓ - 1),
      ← Real.rpow_mul hn_pos.le, ← Real.rpow_neg hn_pos.le]
    congr 1; rw [Nat.cast_sub (by omega : 1 ≤ ℓ), Nat.cast_one]; ring
  have hsqC : Real.sqrt (((ℓ : ℝ) - 1) / zetaProdConst ℓ) ^ 2 = ((ℓ : ℝ) - 1) / zetaProdConst ℓ :=
    Real.sq_sqrt (by positivity)
  have hden1 : (Real.sqrt (((ℓ : ℝ) - 1) / zetaProdConst ℓ) *
      saddleT ℓ n (k n) ^ (((ℓ : ℝ) - 1) / 2)) ^ 2 ≠ 0 := by positivity
  have hden2 : (((ℓ : ℝ) - 1) * s * (n : ℝ) ^ (-(1 : ℝ) / (ℓ : ℝ))) ^ (ℓ - 1) ≠ 0 := by positivity
  have hℓpow : ((ℓ : ℝ) - 1) * ((ℓ : ℝ) - 1) ^ (ℓ - 1) = ((ℓ : ℝ) - 1) ^ ℓ := by
    calc ((ℓ : ℝ) - 1) * ((ℓ : ℝ) - 1) ^ (ℓ - 1) = ((ℓ : ℝ) - 1) ^ 1 * ((ℓ : ℝ) - 1) ^ (ℓ - 1) := by
          rw [pow_one]
      _ = ((ℓ : ℝ) - 1) ^ (1 + (ℓ - 1)) := (pow_add _ _ _).symm
      _ = ((ℓ : ℝ) - 1) ^ ℓ := by congr 1; omega
  rw [div_pow, div_pow, mul_pow, mul_pow, mul_pow, hsqt, hsqC, hrpow_n]
  field_simp [hden1, hden2, hK_pos.ne', hρ_pos.ne', hℓ1_pos.ne', hs0.ne',
    (Real.rpow_pos_of_pos hn_pos (((ℓ : ℝ) - 1) / (ℓ : ℝ))).ne']
  rw [← hℓpow]
  ring

/-- Common-contour ratio gap asymptotic:
$$n^{(\ell - 1)/\ell} \left(1 -
  \frac{\mathscr{I}_{n, k_n - 1}^{[\ell]}(t_n, \rho_n)
    \mathscr{I}_{n, k_n + 1}^{[\ell]}(t_n, \rho_n)}
    {\mathscr{I}_{n, k_n}^{[\ell]}(t_n, \rho_n)^2}\right) \longrightarrow \ell s^{-1}$$
together with eventual strict positivity of the shifted contour integrals. -/
theorem tendsto_rpow_mul_saddleRatioGap {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))) atTop (𝓝 s)) :
    (∀ᶠ n : ℕ in atTop,
        0 < saddleReIntegral ℓ n (k n - 1) (saddleT ℓ n (k n)) (saddleRho ℓ n (k n)) ∧
        0 < saddleReIntegral ℓ n (k n) (saddleT ℓ n (k n)) (saddleRho ℓ n (k n)) ∧
        0 < saddleReIntegral ℓ n (k n + 1) (saddleT ℓ n (k n)) (saddleRho ℓ n (k n))) ∧
      Tendsto (fun n : ℕ ↦
        (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ)) *
          (1 - saddleReIntegral ℓ n (k n - 1) (saddleT ℓ n (k n)) (saddleRho ℓ n (k n)) *
              saddleReIntegral ℓ n (k n + 1) (saddleT ℓ n (k n)) (saddleRho ℓ n (k n)) /
            saddleReIntegral ℓ n (k n) (saddleT ℓ n (k n)) (saddleRho ℓ n (k n)) ^ 2))
        atTop (𝓝 ((ℓ : ℝ) * s⁻¹)) := by
  have hI0_pos : ∀ᶠ n : ℕ in atTop,
      0 < saddleReIntegral ℓ n (k n) (saddleT ℓ n (k n)) (saddleRho ℓ n (k n)) := by
    have hc_pos : 0 < Real.sqrt ((ℓ : ℝ) - 1) / (2 * Real.pi) :=
      div_pos (Real.sqrt_pos.mpr (by linarith [show (2 : ℝ) ≤ (ℓ : ℝ) by exact_mod_cast hℓ]))
        (by positivity)
    filter_upwards [eventually_ge_atTop 1,
      (tendsto_n_mul_saddleIntegral hℓ hs0 hs1 hk).eventually (Ioi_mem_nhds hc_pos)] with
      n hn hpos
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    exact (mul_pos_iff_of_pos_left hn_pos).mp hpos
  have hmu0 : Tendsto (fun n : ℕ ↦ saddleMu ℓ n (k n)) atTop (𝓝 0) := by
    have h := tendsto_inv_atTop_zero.comp (tendsto_inv_saddleMu_atTop hℓ hs0 hs1 hk)
    simpa [Function.comp_def, inv_inv] using h
  have hcos_lim := tendsto_cosDiff_div_mu_sq hℓ hs0 hs1 hk
  have hsin_lim := tendsto_sinPart_div_mu hℓ hs0 hs1 hk
  have hC_ratio : Tendsto (fun n : ℕ ↦
      saddleCosPart ℓ n (k n) (saddleT ℓ n (k n)) (saddleRho ℓ n (k n)) /
        saddleReIntegral ℓ n (k n) (saddleT ℓ n (k n)) (saddleRho ℓ n (k n)))
      atTop (𝓝 1) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub ((hmu0.pow 2).mul hcos_lim)
    rw [zero_pow (by decide : 2 ≠ 0), zero_mul, sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_pos_lt_of_tendsto hℓ hs0 hs1 hk, hI0_pos] with n ⟨hk_pos, hkn⟩ hI0
    have hmu_ne : saddleMu ℓ n (k n) ≠ 0 := (saddleMu_pos hℓ hk_pos hkn).ne'
    field_simp [hmu_ne, hI0.ne']
    ring
  have hS_ratio : Tendsto (fun n : ℕ ↦
      saddleSinPart ℓ n (k n) (saddleT ℓ n (k n)) (saddleRho ℓ n (k n)) /
        saddleReIntegral ℓ n (k n) (saddleT ℓ n (k n)) (saddleRho ℓ n (k n)))
      atTop (𝓝 0) := by
    have h1 := hmu0.mul hsin_lim
    rw [zero_mul] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_pos_lt_of_tendsto hℓ hs0 hs1 hk, hI0_pos] with n ⟨hk_pos, hkn⟩ hI0
    have hmu_ne : saddleMu ℓ n (k n) ≠ 0 := (saddleMu_pos hℓ hk_pos hkn).ne'
    field_simp [hmu_ne, hI0.ne']
  have hIm_ratio : Tendsto (fun n : ℕ ↦
      saddleReIntegral ℓ n (k n - 1) (saddleT ℓ n (k n)) (saddleRho ℓ n (k n)) /
        saddleReIntegral ℓ n (k n) (saddleT ℓ n (k n)) (saddleRho ℓ n (k n)))
      atTop (𝓝 1) := by
    have h1 := hC_ratio.sub hS_ratio
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_pos_lt_of_tendsto hℓ hs0 hs1 hk] with n ⟨hk_pos, hkn⟩
    have ht_pos : 0 < saddleT ℓ n (k n) := saddleT_pos hℓ hk_pos hkn
    rw [(saddleReIntegral_shifted_eq hk_pos ht_pos (saddleRho ℓ n (k n))).1, sub_div]
  have hIp_ratio : Tendsto (fun n : ℕ ↦
      saddleReIntegral ℓ n (k n + 1) (saddleT ℓ n (k n)) (saddleRho ℓ n (k n)) /
        saddleReIntegral ℓ n (k n) (saddleT ℓ n (k n)) (saddleRho ℓ n (k n)))
      atTop (𝓝 1) := by
    have h1 := hC_ratio.add hS_ratio
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_pos_lt_of_tendsto hℓ hs0 hs1 hk] with n ⟨hk_pos, hkn⟩
    have ht_pos : 0 < saddleT ℓ n (k n) := saddleT_pos hℓ hk_pos hkn
    rw [(saddleReIntegral_shifted_eq hk_pos ht_pos (saddleRho ℓ n (k n))).2, add_div]
  have hpos_ev : ∀ᶠ n : ℕ in atTop,
      0 < saddleReIntegral ℓ n (k n - 1) (saddleT ℓ n (k n)) (saddleRho ℓ n (k n)) ∧
      0 < saddleReIntegral ℓ n (k n) (saddleT ℓ n (k n)) (saddleRho ℓ n (k n)) ∧
      0 < saddleReIntegral ℓ n (k n + 1) (saddleT ℓ n (k n)) (saddleRho ℓ n (k n)) := by
    filter_upwards [hI0_pos, hIm_ratio.eventually (Ioi_mem_nhds zero_lt_one),
      hIp_ratio.eventually (Ioi_mem_nhds zero_lt_one)] with n hI0 hm hp
    exact ⟨(div_pos_iff_of_pos_right hI0).mp hm, hI0, (div_pos_iff_of_pos_right hI0).mp hp⟩
  have hgap_mu : Tendsto (fun n : ℕ ↦
      ((saddleReIntegral ℓ n (k n) (saddleT ℓ n (k n)) (saddleRho ℓ n (k n)) -
          saddleCosPart ℓ n (k n) (saddleT ℓ n (k n)) (saddleRho ℓ n (k n))) /
        (saddleMu ℓ n (k n) ^ 2 *
          saddleReIntegral ℓ n (k n) (saddleT ℓ n (k n)) (saddleRho ℓ n (k n)))) *
        (1 + saddleCosPart ℓ n (k n) (saddleT ℓ n (k n)) (saddleRho ℓ n (k n)) /
          saddleReIntegral ℓ n (k n) (saddleT ℓ n (k n)) (saddleRho ℓ n (k n))) +
      (saddleSinPart ℓ n (k n) (saddleT ℓ n (k n)) (saddleRho ℓ n (k n)) /
        (saddleMu ℓ n (k n) *
          saddleReIntegral ℓ n (k n) (saddleT ℓ n (k n)) (saddleRho ℓ n (k n)))) ^ 2)
      atTop (𝓝 ((ℓ : ℝ) / saddleAsympRho ℓ s)) := by
    have htot := (hcos_lim.mul ((tendsto_const_nhds (x := (1 : ℝ))).add hC_ratio)).add
      (hsin_lim.pow 2)
    have hlim : ((ℓ : ℝ) / (2 * saddleAsympRho ℓ s)) * (1 + 1) + 0 ^ 2 =
        (ℓ : ℝ) / saddleAsympRho ℓ s := by ring
    rwa [hlim] at htot
  have hmul := hgap_mu.mul (tendsto_mu_sq_mul_rpow_div_asympRho hℓ hs0 hs1 hk)
  refine ⟨hpos_ev, ?_⟩
  have hmul' := hmul.const_mul (saddleAsympRho ℓ s)
  rw [show saddleAsympRho ℓ s * ((ℓ : ℝ) / saddleAsympRho ℓ s * s⁻¹) = (ℓ : ℝ) * s⁻¹ by
    have hρ_ne : saddleAsympRho ℓ s ≠ 0 := (saddleAsympRho_pos hℓ hs0).ne'
    field_simp [hρ_ne, hs0.ne']] at hmul'
  refine hmul'.congr' ?_
  filter_upwards [eventually_pos_lt_of_tendsto hℓ hs0 hs1 hk, hI0_pos] with n ⟨hk_pos, hkn⟩ hI0
  have ht_pos : 0 < saddleT ℓ n (k n) := saddleT_pos hℓ hk_pos hkn
  have hmu_ne : saddleMu ℓ n (k n) ≠ 0 := (saddleMu_pos hℓ hk_pos hkn).ne'
  have hρ_ne : saddleAsympRho ℓ s ≠ 0 := (saddleAsympRho_pos hℓ hs0).ne'
  have hsh := saddleReIntegral_shifted_eq (ℓ := ℓ) (n := n) hk_pos ht_pos
    (saddleRho ℓ n (k n))
  rw [hsh.1, hsh.2]
  field_simp [hmu_ne, hI0.ne', hρ_ne]
  ring

end Papers.arxiv_2506_06894
