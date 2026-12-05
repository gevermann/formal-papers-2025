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

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# Bivariate Saddle-Point Asymptotics for the Normalized Contour Integral $\mathscr{I}_n$

This module formalizes Section 3.3 of Abdelmalek Abdesselam, *Proof of a conjecture by Starr and
log-concavity for random commuting permutations* (`arXiv:2506.06894v1`), proved under standard
Lean axioms: the imaginary-axis cubic remainder bound for $e^w - 1 - w - w^2/2$, the rescaled
Taylor decomposition (`bigQeq`) and pointwise quadratic limit of $Q_n(\lambda_n \Theta,
\mu_n \Omega)$, the exact 2D Gaussian integral evaluation, the major-patch change of variables and
dominated convergence theorem, and the full asymptotic
$\mathscr{I}_n \sim \frac{\sqrt{\ell - 1}}{2\pi n}$.

## Main declarations

- `Papers.arxiv_2506_06894.norm_exp_I_mul_sub_quadratic_le`: cubic Taylor remainder bound
  $\|e^{iu} - 1 - iu - (iu)^2/2\| \le |u|^3 / 6$.
- `Papers.arxiv_2506_06894.saddleQuadLimit`: limiting quadratic phase $Q_\infty(\Theta, \Omega)$.
- `Papers.arxiv_2506_06894.saddleQ_decompose`,
  `Papers.arxiv_2506_06894.saddleQ_rescaled_decompose`,
  `Papers.arxiv_2506_06894.saddleQ_rescaled_error_coeffs_isBigO`,
  `Papers.arxiv_2506_06894.tendsto_saddleQ_rescaled`: quadratic-plus-error decomposition
  (`bigQeq`), $O(t_n^{(\ell-1)/2})$ error bounds, and pointwise limit of
  $Q_n(\lambda_n \Theta, \mu_n \Omega)$.
- `Papers.arxiv_2506_06894.integral_exp_neg_saddleQuadLimit`: exact 2D Gaussian integral
  $\int_{\mathbb{R}^2} e^{-Q_\infty} = 2\pi\sqrt{\ell} / \rho_\infty$.
- `Papers.arxiv_2506_06894.rescaledMajorIntegrand`,
  `Papers.arxiv_2506_06894.saddleIntegral_eq_major_add_minor`,
  `Papers.arxiv_2506_06894.setIntegral_majorPatch_eq_rescaled`,
  `Papers.arxiv_2506_06894.tendsto_integral_rescaledMajorIntegrand`,
  `Papers.arxiv_2506_06894.tendsto_n_mul_majorPatch_saddleIntegral`: change of variables on
  $\mathcal{D}_{\mathrm{maj}}$ and dominated convergence.
- `Papers.arxiv_2506_06894.tendsto_n_mul_saddleIntegral_complex`,
  `Papers.arxiv_2506_06894.tendsto_n_mul_saddleIntegral`,
  `Papers.arxiv_2506_06894.tendsto_saddleIntegral_div`: main Section 3.3 asymptotic
  $\mathscr{I}_n \sim \frac{\sqrt{\ell - 1}}{2\pi n}$.

## Source correspondence

Source file: `BivariateAsymptoticsV1.tex` (`arXiv:2506.06894v1`):
- Lines 1180--1306 (`\label{bigQeq}`, Section 3.3): all declarations in this module.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_06894

open Asymptotics Complex Filter Finset MeasureTheory Topology

/-! ### Remainder bound for $e^{iu} - 1 - iu - (iu)^2/2$ -/

private lemma hasDerivAt_cexp_I_mul (y : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Complex.exp (Complex.I * (x : ℂ)))
      (Complex.I * Complex.exp (Complex.I * (y : ℂ))) y := by
  have hlin : HasDerivAt (fun x : ℝ ↦ Complex.I * (x : ℂ)) Complex.I y := by
    simpa using (((hasDerivAt_id (y : ℂ)).const_mul Complex.I)).comp_ofReal
  simpa [Function.comp_def, mul_comm] using (Complex.hasDerivAt_exp _).comp y hlin

private lemma norm_exp_I_mul_sub_one_le_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    ‖Complex.exp (Complex.I * (t : ℂ)) - 1‖ ≤ t := by
  let f : ℝ → ℂ := fun x ↦ Complex.exp (Complex.I * (x : ℂ))
  let f' : ℝ → ℂ := fun x ↦ Complex.I * Complex.exp (Complex.I * (x : ℂ))
  have hint : IntervalIntegrable f' volume 0 t :=
    (Continuous.continuousOn (by fun_prop)).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hasDerivAt_cexp_I_mul x) hint
  have hf0 : f 0 = 1 := by simp [f]
  have hnorm_eq : ‖f t - 1‖ = ‖∫ x in (0 : ℝ)..t, f' x‖ := by rw [← hf0, ← hftc]
  have hbound : ‖∫ x in (0 : ℝ)..t, f' x‖ ≤ ∫ x in (0 : ℝ)..t, ‖f' x‖ :=
    intervalIntegral.norm_integral_le_integral_norm ht
  have hnorm1 : ∀ x : ℝ, ‖f' x‖ = 1 := fun x ↦ by
    simp [f', Complex.norm_exp, show (Complex.I * (x : ℂ)).re = 0 by simp]
  calc ‖Complex.exp (Complex.I * (t : ℂ)) - 1‖
      = ‖∫ x in (0 : ℝ)..t, f' x‖ := hnorm_eq
    _ ≤ ∫ x in (0 : ℝ)..t, ‖f' x‖ := hbound
    _ = ∫ _ in (0 : ℝ)..t, (1 : ℝ) := intervalIntegral.integral_congr fun x _ ↦ hnorm1 x
    _ = t := by simp

private lemma norm_exp_I_mul_sub_lin_le_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    ‖Complex.exp (Complex.I * (t : ℂ)) - 1 - Complex.I * (t : ℂ)‖ ≤ t ^ 2 / 2 := by
  let f : ℝ → ℂ := fun x ↦ Complex.exp (Complex.I * (x : ℂ)) - 1 - Complex.I * (x : ℂ)
  let f' : ℝ → ℂ := fun x ↦ Complex.I * (Complex.exp (Complex.I * (x : ℂ)) - 1)
  have hd : ∀ x : ℝ, HasDerivAt f (f' x) x := fun x ↦ by
    have h1 := hasDerivAt_cexp_I_mul x
    have h2 : HasDerivAt (fun y : ℝ ↦ (1 : ℂ)) 0 x := hasDerivAt_const x 1
    have h3 : HasDerivAt (fun y : ℝ ↦ Complex.I * (y : ℂ)) Complex.I x := by
      simpa using (((hasDerivAt_id (x : ℂ)).const_mul Complex.I)).comp_ofReal
    refine ((h1.sub h2).sub h3).congr_deriv ?_
    dsimp only [f']; ring
  have hint : IntervalIntegrable f' volume 0 t :=
    (Continuous.continuousOn (by fun_prop)).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x) hint
  have hf0 : f 0 = 0 := by simp [f]
  have hmono : (∫ x in (0 : ℝ)..t, ‖f' x‖) ≤ ∫ x in (0 : ℝ)..t, x := by
    refine intervalIntegral.integral_mono_on ht ?_ ?_ fun x hx ↦ ?_
    · exact (Continuous.continuousOn (by fun_prop)).intervalIntegrable
    · exact (continuous_id.continuousOn).intervalIntegrable
    · dsimp only [f']
      rw [norm_mul, Complex.norm_I, one_mul]
      exact norm_exp_I_mul_sub_one_le_of_nonneg hx.1
  calc ‖f t‖ = ‖f t - f 0‖ := by rw [hf0, sub_zero]
    _ = ‖∫ x in (0 : ℝ)..t, f' x‖ := by rw [hftc]
    _ ≤ ∫ x in (0 : ℝ)..t, ‖f' x‖ := intervalIntegral.norm_integral_le_integral_norm ht
    _ ≤ ∫ x in (0 : ℝ)..t, x := hmono
    _ = t ^ 2 / 2 := by rw [integral_id]; ring

private lemma norm_exp_I_mul_sub_quad_le_of_nonneg {u : ℝ} (hu : 0 ≤ u) :
    ‖Complex.exp (Complex.I * (u : ℂ)) - 1 - Complex.I * (u : ℂ) -
        (Complex.I * (u : ℂ)) ^ 2 / 2‖ ≤ u ^ 3 / 6 := by
  let f : ℝ → ℂ := fun x ↦
    Complex.exp (Complex.I * (x : ℂ)) - 1 - Complex.I * (x : ℂ) - (Complex.I * (x : ℂ)) ^ 2 / 2
  let f' : ℝ → ℂ :=
    fun x ↦ Complex.I * (Complex.exp (Complex.I * (x : ℂ)) - 1 - Complex.I * (x : ℂ))
  have hd : ∀ x : ℝ, HasDerivAt f (f' x) x := fun x ↦ by
    have h1 := hasDerivAt_cexp_I_mul x
    have h2 : HasDerivAt (fun _ : ℝ ↦ (1 : ℂ)) 0 x := hasDerivAt_const x 1
    have h3 : HasDerivAt (fun y : ℝ ↦ Complex.I * (y : ℂ)) Complex.I x := by
      simpa using (((hasDerivAt_id (x : ℂ)).const_mul Complex.I)).comp_ofReal
    have h4 : HasDerivAt (fun y : ℝ ↦ (Complex.I * (y : ℂ)) ^ 2 / 2)
        (Complex.I ^ 2 * (x : ℂ)) x := by
      have hc : HasDerivAt (fun z : ℂ ↦ (Complex.I * z) ^ 2 / 2) (Complex.I ^ 2 * (x : ℂ))
          (x : ℂ) := by
        have hmul : HasDerivAt (fun z : ℂ ↦ Complex.I * z) Complex.I (x : ℂ) := by
          simpa using (hasDerivAt_id (x : ℂ)).const_mul Complex.I
        have hsq := (hmul.pow 2).div_const 2
        refine hsq.congr_deriv ?_
        ring
      exact hc.comp_ofReal
    refine (((h1.sub h2).sub h3).sub h4).congr_deriv ?_
    dsimp only [f']; ring
  have hint : IntervalIntegrable f' volume 0 u :=
    (Continuous.continuousOn (by fun_prop)).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x) hint
  have hf0 : f 0 = 0 := by simp [f]
  have hmono : (∫ x in (0 : ℝ)..u, ‖f' x‖) ≤ ∫ x in (0 : ℝ)..u, x ^ 2 / 2 := by
    refine intervalIntegral.integral_mono_on hu ?_ ?_ fun x hx ↦ ?_
    · exact (Continuous.continuousOn (by fun_prop)).intervalIntegrable
    · exact (Continuous.continuousOn (by fun_prop)).intervalIntegrable
    · dsimp only [f']
      rw [norm_mul, Complex.norm_I, one_mul]
      exact norm_exp_I_mul_sub_lin_le_of_nonneg hx.1
  calc ‖f u‖ = ‖f u - f 0‖ := by rw [hf0, sub_zero]
    _ = ‖∫ x in (0 : ℝ)..u, f' x‖ := by rw [hftc]
    _ ≤ ∫ x in (0 : ℝ)..u, ‖f' x‖ := intervalIntegral.norm_integral_le_integral_norm hu
    _ ≤ ∫ x in (0 : ℝ)..u, x ^ 2 / 2 := hmono
    _ = u ^ 3 / 6 := by
        rw [intervalIntegral.integral_div, integral_pow]
        ring

/-- Cubic Taylor remainder bound on the imaginary axis:
$\|e^{iu} - 1 - iu - (iu)^2/2\| \le |u|^3 / 6$ for every $u \in \mathbb{R}$. -/
theorem norm_exp_I_mul_sub_quadratic_le (u : ℝ) :
    ‖Complex.exp (Complex.I * (u : ℂ)) - 1 - Complex.I * (u : ℂ) -
        (Complex.I * (u : ℂ)) ^ 2 / 2‖ ≤ |u| ^ 3 / 6 := by
  rcases le_or_gt 0 u with hu | hu
  · rw [abs_of_nonneg hu]
    exact norm_exp_I_mul_sub_quad_le_of_nonneg hu
  · have hconj :
        Complex.exp (Complex.I * (u : ℂ)) - 1 - Complex.I * (u : ℂ) -
            (Complex.I * (u : ℂ)) ^ 2 / 2 =
          star (Complex.exp (Complex.I * ((-u : ℝ) : ℂ)) - 1 - Complex.I * ((-u : ℝ) : ℂ) -
            (Complex.I * ((-u : ℝ) : ℂ)) ^ 2 / 2) := by
      simp only [Complex.star_def, map_sub, map_div₀, map_pow, map_mul, map_one, map_ofNat,
        ← Complex.exp_conj, Complex.conj_I, Complex.conj_ofReal]
      push_cast
      ring
    rw [hconj, norm_star, abs_of_neg hu]
    exact norm_exp_I_mul_sub_quad_le_of_nonneg (by linarith)

/-! ### Quadratic phase limit $Q_\infty$ and rescaled Taylor decomposition (`bigQeq`) -/

/-- Limiting quadratic phase $Q_\infty(\Theta, \Omega) := \rho_\infty\bigl(\frac{1}{2}\Theta^2 +
\sqrt{\frac{\ell - 1}{\ell}}\,\Theta\Omega + \frac{1}{2}\Omega^2\bigr)$ on $\mathbb{R}^2$. -/
noncomputable def saddleQuadLimit (ℓ : ℕ) (s Θ Ω : ℝ) : ℝ :=
  saddleAsympRho ℓ s *
    (Θ ^ 2 / 2 + Real.sqrt (((ℓ : ℝ) - 1) / (ℓ : ℝ)) * Θ * Ω + Ω ^ 2 / 2)

theorem saddleQuadLimit_def :
    saddleQuadLimit = fun (ℓ : ℕ) (s Θ Ω : ℝ) ↦
      saddleAsympRho ℓ s *
        (Θ ^ 2 / 2 + Real.sqrt (((ℓ : ℝ) - 1) / (ℓ : ℝ)) * Θ * Ω + Ω ^ 2 / 2) := by rfl

@[simp]
theorem saddleQuadLimit_apply (ℓ : ℕ) (s Θ Ω : ℝ) :
    saddleQuadLimit ℓ s Θ Ω =
      saddleAsympRho ℓ s *
        (Θ ^ 2 / 2 + Real.sqrt (((ℓ : ℝ) - 1) / (ℓ : ℝ)) * Θ * Ω + Ω ^ 2 / 2) := by rfl

private noncomputable def staircaseWeight (ℓ : ℕ) (t : ℝ) (δ : Fin ℓ → ℕ+) : ℝ :=
  (∏ j : Fin ℓ, ((δ j : ℕ) : ℝ) ^ ((ℓ : ℤ) - 2 - (j : ℤ))) *
    Real.exp (-(((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℝ) * t)

private lemma staircaseWeight_nonneg (ℓ : ℕ) (t : ℝ) (δ : Fin ℓ → ℕ+) :
    0 ≤ staircaseWeight ℓ t δ :=
  mul_nonneg (Finset.prod_nonneg fun _ _ ↦ zpow_nonneg (Nat.cast_nonneg _) _)
    (Real.exp_pos _).le

private lemma staircaseWeight_mul_pow_eq (ℓ : ℕ) (t : ℝ) (m : ℕ) (δ : Fin ℓ → ℕ+) :
    (((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℝ) ^ m * staircaseWeight ℓ t δ =
      (∏ j : Fin ℓ, ((δ j : ℕ) : ℝ) ^ (((ℓ : ℤ) - 1 + (m : ℤ)) - (j : ℤ) - 1)) *
        Real.exp (-(((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℝ) * t) := by
  have hP : (((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℝ) ^ m =
      ∏ j : Fin ℓ, ((δ j : ℕ) : ℝ) ^ (m : ℤ) := by
    simp only [Nat.cast_prod, Finset.prod_pow, zpow_natCast]
  rw [staircaseWeight, ← mul_assoc, hP, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hj : ((δ j : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (δ j).ne_zero
  rw [← zpow_add₀ hj]
  congr 1
  ring

private lemma summable_staircaseWeight_mul_pow (ℓ : ℕ) {t : ℝ} (ht : 0 < t) (m : ℕ) :
    Summable fun δ : Fin ℓ → ℕ+ ↦
      (((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℝ) ^ m * staircaseWeight ℓ t δ :=
  (summable_staircaseZ_term ℓ ((ℓ : ℤ) - 1 + (m : ℤ)) ht).congr fun δ ↦
    (staircaseWeight_mul_pow_eq ℓ t m δ).symm

private lemma tsum_staircaseWeight_mul_pow (ℓ : ℕ) (t : ℝ) (m : ℕ) :
    (∑' δ : Fin ℓ → ℕ+,
        (((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℝ) ^ m * staircaseWeight ℓ t δ) =
      staircaseZ ℓ ((ℓ : ℤ) - 1 + (m : ℤ)) t := by
  rw [staircaseZ_def]
  exact tsum_congr (staircaseWeight_mul_pow_eq ℓ t m)

private lemma ofReal_staircaseWeight_eq (ℓ : ℕ) (t : ℝ) (δ : Fin ℓ → ℕ+) :
    (staircaseWeight ℓ t δ : ℂ) =
      (∏ j : Fin ℓ, ((δ j : ℕ) : ℂ) ^ ((ℓ : ℤ) - 2 - (j : ℤ))) *
        Complex.exp (-(((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℂ) * (t : ℂ)) := by
  rw [staircaseWeight, Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_exp]
  congr 1
  · exact Finset.prod_congr rfl fun j _ ↦ by rw [Complex.ofReal_zpow, Complex.ofReal_natCast]
  · push_cast; ring_nf

/-- Quadratic-plus-remainder decomposition of $Q_{n,k}^{[\ell]}(t, \rho, \theta, \omega)$ for
general $(t, \rho, \theta, \omega)$ with $t > 0$ and $\rho \ge 0$, exhibiting the linear terms
(which vanish at the saddle point) and the cubic remainder bound. -/
theorem saddleQ_decompose (ℓ n k : ℕ) {t ρ : ℝ} (ht : 0 < t) (hρ : 0 ≤ ρ) (θ ω : ℝ) :
    let lin : ℂ :=
      Complex.I * ((n : ℂ) - (ρ : ℂ) * (staircaseZ ℓ (ℓ : ℤ) t : ℂ)) * (θ : ℂ) +
        Complex.I * ((k : ℂ) - (ρ : ℂ) * (staircaseZ ℓ ((ℓ : ℤ) - 1) t : ℂ)) * (ω : ℂ)
    let quad : ℝ :=
      (1 / 2 : ℝ) * ρ * θ ^ 2 * staircaseZ ℓ ((ℓ : ℤ) + 1) t +
        ρ * θ * ω * staircaseZ ℓ (ℓ : ℤ) t +
        (1 / 2 : ℝ) * ρ * ω ^ 2 * staircaseZ ℓ ((ℓ : ℤ) - 1) t
    ‖saddleQ ℓ n k t ρ θ ω - (lin + (quad : ℂ))‖ ≤
      (1 / 6 : ℝ) * ρ * |ω| ^ 3 * staircaseZ ℓ ((ℓ : ℤ) - 1) t +
        (1 / 2 : ℝ) * ρ * ω ^ 2 * |θ| * staircaseZ ℓ (ℓ : ℤ) t +
        (1 / 2 : ℝ) * ρ * |ω| * θ ^ 2 * staircaseZ ℓ ((ℓ : ℤ) + 1) t +
        (1 / 6 : ℝ) * ρ * |θ| ^ 3 * staircaseZ ℓ ((ℓ : ℤ) + 2) t := by
  intro lin quad
  let P : (Fin ℓ → ℕ+) → ℕ := fun δ ↦ ∏ j : Fin ℓ, (δ j : ℕ)
  let w : (Fin ℓ → ℕ+) → ℝ := fun δ ↦ staircaseWeight ℓ t δ
  let R : ℝ → ℂ := fun u ↦
    Complex.exp (Complex.I * (u : ℂ)) - 1 - Complex.I * (u : ℂ) - (Complex.I * (u : ℂ)) ^ 2 / 2
  have hs0 : Summable w := by simpa [w] using summable_staircaseWeight_mul_pow ℓ ht 0
  have hs1 : Summable fun δ ↦ (P δ : ℝ) * w δ := by
    simpa [P, w] using summable_staircaseWeight_mul_pow ℓ ht 1
  have hs2 : Summable fun δ ↦ (P δ : ℝ) ^ 2 * w δ := by
    simpa [P, w] using summable_staircaseWeight_mul_pow ℓ ht 2
  have hs3 : Summable fun δ ↦ (P δ : ℝ) ^ 3 * w δ := by
    simpa [P, w] using summable_staircaseWeight_mul_pow ℓ ht 3
  have hz0 : (∑' δ, w δ) = staircaseZ ℓ ((ℓ : ℤ) - 1) t := by
    simpa [w] using tsum_staircaseWeight_mul_pow ℓ t 0
  have hz1 : (∑' δ, (P δ : ℝ) * w δ) = staircaseZ ℓ (ℓ : ℤ) t := by
    simpa [P, w] using tsum_staircaseWeight_mul_pow ℓ t 1
  have hz2 : (∑' δ, (P δ : ℝ) ^ 2 * w δ) = staircaseZ ℓ ((ℓ : ℤ) + 1) t := by
    rw [tsum_staircaseWeight_mul_pow ℓ t 2, show (ℓ : ℤ) - 1 + ((2 : ℕ) : ℤ) = (ℓ : ℤ) + 1 by ring]
  have hz3 : (∑' δ, (P δ : ℝ) ^ 3 * w δ) = staircaseZ ℓ ((ℓ : ℤ) + 2) t := by
    rw [tsum_staircaseWeight_mul_pow ℓ t 3, show (ℓ : ℤ) - 1 + ((3 : ℕ) : ℤ) = (ℓ : ℤ) + 2 by ring]
  let linTerm0 : (Fin ℓ → ℕ+) → ℂ := fun δ ↦ (-Complex.I * (ω : ℂ)) * (w δ : ℂ)
  let linTerm1 : (Fin ℓ → ℕ+) → ℂ :=
    fun δ ↦ (-Complex.I * (θ : ℂ)) * (((P δ : ℝ) * w δ : ℝ) : ℂ)
  let quadTerm : (Fin ℓ → ℕ+) → ℝ := fun δ ↦
    (1 / 2 : ℝ) * ω ^ 2 * w δ + θ * ω * ((P δ : ℝ) * w δ) +
      (1 / 2 : ℝ) * θ ^ 2 * ((P δ : ℝ) ^ 2 * w δ)
  let errTerm : (Fin ℓ → ℕ+) → ℂ := fun δ ↦ -(w δ : ℂ) * R (ω + (P δ : ℝ) * θ)
  let errBd : (Fin ℓ → ℕ+) → ℝ := fun δ ↦
    (1 / 6 : ℝ) * |ω| ^ 3 * w δ + (1 / 2 : ℝ) * ω ^ 2 * |θ| * ((P δ : ℝ) * w δ) +
      (1 / 2 : ℝ) * |ω| * θ ^ 2 * ((P δ : ℝ) ^ 2 * w δ) +
      (1 / 6 : ℝ) * |θ| ^ 3 * ((P δ : ℝ) ^ 3 * w δ)
  have hlin0 : Summable linTerm0 := (Complex.summable_ofReal.mpr hs0).mul_left _
  have hlin1 : Summable linTerm1 := (Complex.summable_ofReal.mpr hs1).mul_left _
  have hquad_s0 : Summable fun δ ↦ (1 / 2 : ℝ) * ω ^ 2 * w δ := hs0.mul_left _
  have hquad_s1 : Summable fun δ ↦ θ * ω * ((P δ : ℝ) * w δ) := hs1.mul_left _
  have hquad_s2 : Summable fun δ ↦ (1 / 2 : ℝ) * θ ^ 2 * ((P δ : ℝ) ^ 2 * w δ) := hs2.mul_left _
  have hquad_sum : Summable quadTerm := (hquad_s0.add hquad_s1).add hquad_s2
  have hmain_sum : Summable fun δ ↦ (linTerm0 δ + linTerm1 δ) + (quadTerm δ : ℂ) :=
    (hlin0.add hlin1).add (Complex.summable_ofReal.mpr hquad_sum)
  have herr_bd_le : ∀ δ, ‖errTerm δ‖ ≤ errBd δ := fun δ ↦ by
    have hw_nn : 0 ≤ w δ := staircaseWeight_nonneg ℓ t δ
    have hR := norm_exp_I_mul_sub_quadratic_le (ω + (P δ : ℝ) * θ)
    have hP_nn : (0 : ℝ) ≤ (P δ : ℝ) := Nat.cast_nonneg _
    have hu : |ω + (P δ : ℝ) * θ| ≤ |ω| + (P δ : ℝ) * |θ| := by
      calc |ω + (P δ : ℝ) * θ| ≤ |ω| + |(P δ : ℝ) * θ| := abs_add_le _ _
        _ = |ω| + (P δ : ℝ) * |θ| := by rw [abs_mul, abs_of_nonneg hP_nn]
    have hcube : |ω + (P δ : ℝ) * θ| ^ 3 / 6 ≤ (|ω| + (P δ : ℝ) * |θ|) ^ 3 / 6 :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hu 3) (by norm_num)
    have herr_norm : ‖errTerm δ‖ = w δ * ‖R (ω + (P δ : ℝ) * θ)‖ := by
      dsimp only [errTerm]
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hw_nn]
    have hpoly : w δ * ((|ω| + (P δ : ℝ) * |θ|) ^ 3 / 6) = errBd δ := by
      dsimp only [errBd]
      rw [← sq_abs ω, ← sq_abs θ]
      ring
    calc ‖errTerm δ‖ = w δ * ‖R (ω + (P δ : ℝ) * θ)‖ := herr_norm
      _ ≤ w δ * (|ω + (P δ : ℝ) * θ| ^ 3 / 6) := mul_le_mul_of_nonneg_left hR hw_nn
      _ ≤ w δ * ((|ω| + (P δ : ℝ) * |θ|) ^ 3 / 6) := mul_le_mul_of_nonneg_left hcube hw_nn
      _ = errBd δ := hpoly
  have herr_bd_sum : Summable errBd :=
    (((hs0.mul_left _).add (hs1.mul_left _)).add (hs2.mul_left _)).add (hs3.mul_left _)
  have herr_sum : Summable errTerm := Summable.of_norm_bounded herr_bd_sum herr_bd_le
  have hterm_eq : ∀ δ,
      (w δ : ℂ) * (1 - Complex.exp (Complex.I * ((ω : ℂ) + ((P δ : ℕ) : ℂ) * (θ : ℂ)))) =
        ((linTerm0 δ + linTerm1 δ) + (quadTerm δ : ℂ)) + errTerm δ := fun δ ↦ by
    dsimp only [linTerm0, linTerm1, quadTerm, errTerm, R]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hu : ((ω : ℂ) + ((P δ : ℕ) : ℂ) * (θ : ℂ)) = ((ω + (P δ : ℝ) * θ : ℝ) : ℂ) := by
      push_cast; ring
    rw [hu]
    push_cast
    linear_combination -((w δ : ℂ) * (ω + (P δ : ℝ) * θ) ^ 2 / 2) * hI2
  have htsum_eq :
      (∑' δ : Fin ℓ → ℕ+,
        (w δ : ℂ) * (1 - Complex.exp (Complex.I * ((ω : ℂ) + ((P δ : ℕ) : ℂ) * (θ : ℂ))))) =
        (∑' δ, ((linTerm0 δ + linTerm1 δ) + (quadTerm δ : ℂ))) + ∑' δ, errTerm δ := by
    rw [← hmain_sum.tsum_add herr_sum]
    exact tsum_congr hterm_eq
  have hlin_val : (∑' δ, (linTerm0 δ + linTerm1 δ)) =
      (-Complex.I * (ω : ℂ)) * (staircaseZ ℓ ((ℓ : ℤ) - 1) t : ℂ) +
        (-Complex.I * (θ : ℂ)) * (staircaseZ ℓ (ℓ : ℤ) t : ℂ) := by
    rw [hlin0.tsum_add hlin1]
    dsimp only [linTerm0, linTerm1]
    rw [tsum_mul_left, tsum_mul_left, ← Complex.ofReal_tsum, ← Complex.ofReal_tsum, hz0, hz1]
  have hquad_val : (∑' δ, quadTerm δ) =
      (1 / 2 : ℝ) * ω ^ 2 * staircaseZ ℓ ((ℓ : ℤ) - 1) t +
        θ * ω * staircaseZ ℓ (ℓ : ℤ) t +
        (1 / 2 : ℝ) * θ ^ 2 * staircaseZ ℓ ((ℓ : ℤ) + 1) t := by
    dsimp only [quadTerm]
    rw [(hquad_s0.add hquad_s1).tsum_add hquad_s2, hquad_s0.tsum_add hquad_s1,
      tsum_mul_left, tsum_mul_left, tsum_mul_left, hz0, hz1, hz2]
  have hmain_val : (ρ : ℂ) * ∑' δ, ((linTerm0 δ + linTerm1 δ) + (quadTerm δ : ℂ)) =
      (-Complex.I * (ρ : ℂ) * (staircaseZ ℓ (ℓ : ℤ) t : ℂ) * (θ : ℂ) -
        Complex.I * (ρ : ℂ) * (staircaseZ ℓ ((ℓ : ℤ) - 1) t : ℂ) * (ω : ℂ)) + (quad : ℂ) := by
    rw [(hlin0.add hlin1).tsum_add (Complex.summable_ofReal.mpr hquad_sum), hlin_val,
      ← Complex.ofReal_tsum, hquad_val]
    dsimp only [quad]
    push_cast
    ring
  have hQ_sub : saddleQ ℓ n k t ρ θ ω - (lin + (quad : ℂ)) = (ρ : ℂ) * ∑' δ, errTerm δ := by
    rw [saddleQ_apply]
    have hser : (∑' δ : Fin ℓ → ℕ+,
        (∏ j : Fin ℓ, ((δ j : ℕ) : ℂ) ^ ((ℓ : ℤ) - 2 - (j : ℤ))) *
          Complex.exp (-(((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℂ) * (t : ℂ)) *
          (1 - Complex.exp (Complex.I *
            ((ω : ℂ) + (((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℂ) * (θ : ℂ))))) =
        (∑' δ, ((linTerm0 δ + linTerm1 δ) + (quadTerm δ : ℂ))) + ∑' δ, errTerm δ := by
      rw [← htsum_eq]
      exact tsum_congr fun δ ↦ by rw [ofReal_staircaseWeight_eq]
    rw [hser, mul_add, hmain_val]
    dsimp only [lin, quad]
    ring
  have herr_sum_val : (∑' δ, errBd δ) =
      (1 / 6 : ℝ) * |ω| ^ 3 * staircaseZ ℓ ((ℓ : ℤ) - 1) t +
        (1 / 2 : ℝ) * ω ^ 2 * |θ| * staircaseZ ℓ (ℓ : ℤ) t +
        (1 / 2 : ℝ) * |ω| * θ ^ 2 * staircaseZ ℓ ((ℓ : ℤ) + 1) t +
        (1 / 6 : ℝ) * |θ| ^ 3 * staircaseZ ℓ ((ℓ : ℤ) + 2) t := by
    dsimp only [errBd]
    rw [(((hs0.mul_left _).add (hs1.mul_left _)).add (hs2.mul_left _)).tsum_add (hs3.mul_left _),
      ((hs0.mul_left _).add (hs1.mul_left _)).tsum_add (hs2.mul_left _),
      (hs0.mul_left _).tsum_add (hs1.mul_left _),
      tsum_mul_left, tsum_mul_left, tsum_mul_left, tsum_mul_left, hz0, hz1, hz2, hz3]
  rw [hQ_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ]
  calc ρ * ‖∑' δ, errTerm δ‖
      ≤ ρ * ∑' δ, ‖errTerm δ‖ :=
        mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm herr_sum.norm) hρ
    _ ≤ ρ * ∑' δ, errBd δ :=
        mul_le_mul_of_nonneg_left (herr_sum.norm.tsum_le_tsum herr_bd_le herr_bd_sum) hρ
    _ = _ := by rw [herr_sum_val]; ring

/-- Rescaled saddle-point phase decomposition (`bigQeq`) at $(t_n, \rho_n, \lambda_n \Theta,
\mu_n \Omega)$: the linear terms vanish by the saddle equations and the error satisfies the
4-term cubic bound. -/
theorem saddleQ_rescaled_decompose {ℓ n k : ℕ} (hℓ : 2 ≤ ℓ) (hk : 0 < k) (hkn : k < n)
    (Θ Ω : ℝ) :
    let t := saddleT ℓ n k
    let ρ := saddleRho ℓ n k
    let lam := saddleLambda ℓ n k
    let mu := saddleMu ℓ n k
    let quad : ℝ :=
      (1 / 2 : ℝ) * ρ * lam ^ 2 * Θ ^ 2 * staircaseZ ℓ ((ℓ : ℤ) + 1) t +
        ρ * lam * mu * Θ * Ω * staircaseZ ℓ (ℓ : ℤ) t +
        (1 / 2 : ℝ) * ρ * mu ^ 2 * Ω ^ 2 * staircaseZ ℓ ((ℓ : ℤ) - 1) t
    ‖saddleQ ℓ n k t ρ (lam * Θ) (mu * Ω) - (quad : ℂ)‖ ≤
      (1 / 6 : ℝ) * ρ * mu ^ 3 * |Ω| ^ 3 * staircaseZ ℓ ((ℓ : ℤ) - 1) t +
        (1 / 2 : ℝ) * ρ * mu ^ 2 * lam * Ω ^ 2 * |Θ| * staircaseZ ℓ (ℓ : ℤ) t +
        (1 / 2 : ℝ) * ρ * mu * lam ^ 2 * |Ω| * Θ ^ 2 * staircaseZ ℓ ((ℓ : ℤ) + 1) t +
        (1 / 6 : ℝ) * ρ * lam ^ 3 * |Θ| ^ 3 * staircaseZ ℓ ((ℓ : ℤ) + 2) t := by
  have ht_pos : 0 < saddleT ℓ n k := saddleT_pos hℓ hk hkn
  have hρ_pos : 0 < saddleRho ℓ n k := saddleRho_pos hℓ hk hkn
  have hlam_pos : 0 < saddleLambda ℓ n k := saddleLambda_pos hℓ hk hkn
  have hmu_pos : 0 < saddleMu ℓ n k := saddleMu_pos hℓ hk hkn
  have hdec := saddleQ_decompose ℓ n k ht_pos hρ_pos.le
    (saddleLambda ℓ n k * Θ) (saddleMu ℓ n k * Ω)
  have hlin1 :
      (n : ℂ) - (saddleRho ℓ n k : ℂ) * (staircaseZ ℓ (ℓ : ℤ) (saddleT ℓ n k) : ℂ) = 0 := by
    have h := congrArg (fun x : ℝ ↦ (x : ℂ)) (saddleRho_mul_staircaseZ_self hℓ hk hkn)
    push_cast at h
    rw [h, sub_self]
  have hlin2 :
      (k : ℂ) - (saddleRho ℓ n k : ℂ) * (staircaseZ ℓ ((ℓ : ℤ) - 1) (saddleT ℓ n k) : ℂ) = 0 := by
    have h := congrArg (fun x : ℝ ↦ (x : ℂ)) (saddleRho_mul_staircaseZ_pred hℓ hk hkn)
    push_cast at h
    rw [h, sub_self]
  have hlin0 :
      Complex.I * ((n : ℂ) - (saddleRho ℓ n k : ℂ) *
          (staircaseZ ℓ (ℓ : ℤ) (saddleT ℓ n k) : ℂ)) *
          ((saddleLambda ℓ n k * Θ : ℝ) : ℂ) +
        Complex.I * ((k : ℂ) - (saddleRho ℓ n k : ℂ) *
          (staircaseZ ℓ ((ℓ : ℤ) - 1) (saddleT ℓ n k) : ℂ)) *
          ((saddleMu ℓ n k * Ω : ℝ) : ℂ) = 0 := by
    rw [hlin1, hlin2]
    simp
  have hquad_eq :
      (1 / 2 : ℝ) * saddleRho ℓ n k * (saddleLambda ℓ n k * Θ) ^ 2 *
          staircaseZ ℓ ((ℓ : ℤ) + 1) (saddleT ℓ n k) +
        saddleRho ℓ n k * (saddleLambda ℓ n k * Θ) * (saddleMu ℓ n k * Ω) *
          staircaseZ ℓ (ℓ : ℤ) (saddleT ℓ n k) +
        (1 / 2 : ℝ) * saddleRho ℓ n k * (saddleMu ℓ n k * Ω) ^ 2 *
          staircaseZ ℓ ((ℓ : ℤ) - 1) (saddleT ℓ n k) =
      (1 / 2 : ℝ) * saddleRho ℓ n k * saddleLambda ℓ n k ^ 2 * Θ ^ 2 *
          staircaseZ ℓ ((ℓ : ℤ) + 1) (saddleT ℓ n k) +
        saddleRho ℓ n k * saddleLambda ℓ n k * saddleMu ℓ n k * Θ * Ω *
          staircaseZ ℓ (ℓ : ℤ) (saddleT ℓ n k) +
        (1 / 2 : ℝ) * saddleRho ℓ n k * saddleMu ℓ n k ^ 2 * Ω ^ 2 *
          staircaseZ ℓ ((ℓ : ℤ) - 1) (saddleT ℓ n k) := by ring
  have hbd_eq :
      (1 / 6 : ℝ) * saddleRho ℓ n k * |saddleMu ℓ n k * Ω| ^ 3 *
          staircaseZ ℓ ((ℓ : ℤ) - 1) (saddleT ℓ n k) +
        (1 / 2 : ℝ) * saddleRho ℓ n k * (saddleMu ℓ n k * Ω) ^ 2 * |saddleLambda ℓ n k * Θ| *
          staircaseZ ℓ (ℓ : ℤ) (saddleT ℓ n k) +
        (1 / 2 : ℝ) * saddleRho ℓ n k * |saddleMu ℓ n k * Ω| * (saddleLambda ℓ n k * Θ) ^ 2 *
          staircaseZ ℓ ((ℓ : ℤ) + 1) (saddleT ℓ n k) +
        (1 / 6 : ℝ) * saddleRho ℓ n k * |saddleLambda ℓ n k * Θ| ^ 3 *
          staircaseZ ℓ ((ℓ : ℤ) + 2) (saddleT ℓ n k) =
      (1 / 6 : ℝ) * saddleRho ℓ n k * saddleMu ℓ n k ^ 3 * |Ω| ^ 3 *
          staircaseZ ℓ ((ℓ : ℤ) - 1) (saddleT ℓ n k) +
        (1 / 2 : ℝ) * saddleRho ℓ n k * saddleMu ℓ n k ^ 2 * saddleLambda ℓ n k * Ω ^ 2 * |Θ| *
          staircaseZ ℓ (ℓ : ℤ) (saddleT ℓ n k) +
        (1 / 2 : ℝ) * saddleRho ℓ n k * saddleMu ℓ n k * saddleLambda ℓ n k ^ 2 * |Ω| * Θ ^ 2 *
          staircaseZ ℓ ((ℓ : ℤ) + 1) (saddleT ℓ n k) +
        (1 / 6 : ℝ) * saddleRho ℓ n k * saddleLambda ℓ n k ^ 3 * |Θ| ^ 3 *
          staircaseZ ℓ ((ℓ : ℤ) + 2) (saddleT ℓ n k) := by
    rw [abs_mul, abs_mul, abs_of_pos hlam_pos, abs_of_pos hmu_pos]
    ring
  dsimp only at hdec ⊢
  rw [hlin0, zero_add, hquad_eq] at hdec
  exact hdec.trans_eq hbd_eq

private lemma saddleLambda_sq_mul_staircaseZ {ℓ n k : ℕ} (hℓ : 2 ≤ ℓ) (hk : 0 < k)
    (hkn : k < n) :
    saddleLambda ℓ n k ^ 2 * staircaseZ ℓ ((ℓ : ℤ) + 1) (saddleT ℓ n k) = 1 := by
  have hZ : 0 < staircaseZ ℓ ((ℓ : ℤ) + 1) (saddleT ℓ n k) :=
    staircaseZ_pos (ℓ := ℓ) ((ℓ : ℤ) + 1) (saddleT_pos hℓ hk hkn)
  rw [saddleLambda_apply, inv_pow, Real.sq_sqrt hZ.le, inv_mul_cancel₀ hZ.ne']

private lemma saddleMu_sq_mul_staircaseZ {ℓ n k : ℕ} (hℓ : 2 ≤ ℓ) (hk : 0 < k) (hkn : k < n) :
    saddleMu ℓ n k ^ 2 * staircaseZ ℓ ((ℓ : ℤ) - 1) (saddleT ℓ n k) = 1 := by
  have hZ : 0 < staircaseZ ℓ ((ℓ : ℤ) - 1) (saddleT ℓ n k) :=
    staircaseZ_pos (ℓ := ℓ) ((ℓ : ℤ) - 1) (saddleT_pos hℓ hk hkn)
  rw [saddleMu_apply, inv_pow, Real.sq_sqrt hZ.le, inv_mul_cancel₀ hZ.ne']

private lemma tendsto_saddleLambda_div_rpow {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {s : ℝ} (hs0 : 0 < s)
    (hs1 : s < 1) {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))) atTop (𝓝 s)) :
    Tendsto (fun n : ℕ ↦ saddleLambda ℓ n (k n) / saddleT ℓ n (k n) ^ (((ℓ : ℝ) + 1) / 2))
      atTop (𝓝 (Real.sqrt ((ℓ : ℝ) * zetaProdConst ℓ))⁻¹) := by
  have h := (tendsto_saddleLambda_div hℓ hs0 hs1 hk).const_mul
    (Real.sqrt ((ℓ : ℝ) * zetaProdConst ℓ))⁻¹
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards with n
  have hC : (Real.sqrt ((ℓ : ℝ) * zetaProdConst ℓ))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.mpr (mul_pos (by positivity) (zetaProdConst_pos ℓ))).ne'
  have hsqrt : Real.sqrt ((ℓ : ℝ) * zetaProdConst ℓ) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos (by positivity) (zetaProdConst_pos ℓ))).ne'
  field_simp [hC, hsqrt]

private lemma tendsto_saddleMu_div_rpow {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))) atTop (𝓝 s)) :
    Tendsto (fun n : ℕ ↦ saddleMu ℓ n (k n) / saddleT ℓ n (k n) ^ (((ℓ : ℝ) - 1) / 2))
      atTop (𝓝 (Real.sqrt (((ℓ : ℝ) - 1) / zetaProdConst ℓ))) := by
  have h := (tendsto_saddleMu_div hℓ hs0 hs1 hk).const_mul
    (Real.sqrt (((ℓ : ℝ) - 1) / zetaProdConst ℓ))
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards with n
  have hℓ1 : (0 : ℝ) < (ℓ : ℝ) - 1 := by
    linarith [show (2 : ℝ) ≤ (ℓ : ℝ) by exact_mod_cast hℓ]
  have hC : Real.sqrt (((ℓ : ℝ) - 1) / zetaProdConst ℓ) ≠ 0 :=
    (Real.sqrt_pos.mpr (div_pos hℓ1 (zetaProdConst_pos ℓ))).ne'
  field_simp [hC]

private lemma tendsto_saddleCross_coeff {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))) atTop (𝓝 s)) :
    Tendsto (fun n : ℕ ↦
        saddleRho ℓ n (k n) * saddleLambda ℓ n (k n) * saddleMu ℓ n (k n) *
          staircaseZ ℓ (ℓ : ℤ) (saddleT ℓ n (k n)))
      atTop (𝓝 (saddleAsympRho ℓ s * Real.sqrt (((ℓ : ℝ) - 1) / (ℓ : ℝ)))) := by
  have hK := zetaProdConst_pos ℓ
  have hℓ1 : (0 : ℝ) < (ℓ : ℝ) - 1 := by
    linarith [show (2 : ℝ) ≤ (ℓ : ℝ) by exact_mod_cast hℓ]
  have hZ := (tendsto_staircaseZ_self_mul_pow_nhdsGT_zero hℓ).comp
    (tendsto_saddleT_nhdsGT_zero hℓ hs0 hs1 hk)
  have hprod := (((tendsto_saddleRho_atTop hℓ hs0 hs1 hk).mul
    (tendsto_saddleLambda_div_rpow hℓ hs0 hs1 hk)).mul
    (tendsto_saddleMu_div_rpow hℓ hs0 hs1 hk)).mul hZ
  have hlim : saddleAsympRho ℓ s * (Real.sqrt ((ℓ : ℝ) * zetaProdConst ℓ))⁻¹ *
      Real.sqrt (((ℓ : ℝ) - 1) / zetaProdConst ℓ) * zetaProdConst ℓ =
      saddleAsympRho ℓ s * Real.sqrt (((ℓ : ℝ) - 1) / (ℓ : ℝ)) := by
    have hsq : (Real.sqrt ((ℓ : ℝ) * zetaProdConst ℓ))⁻¹ *
        Real.sqrt (((ℓ : ℝ) - 1) / zetaProdConst ℓ) * zetaProdConst ℓ =
        Real.sqrt (((ℓ : ℝ) - 1) / (ℓ : ℝ)) := by
      refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
      rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
        Real.sq_sqrt (by positivity)]
      field_simp [hK.ne', (show (ℓ : ℝ) ≠ 0 by positivity)]
    linear_combination saddleAsympRho ℓ s * hsq
  rw [hlim] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_pos_lt_of_tendsto hℓ hs0 hs1 hk] with n ⟨hk_pos, hkn⟩
  have ht_pos : 0 < saddleT ℓ n (k n) := saddleT_pos hℓ hk_pos hkn
  have hrpow_mul : saddleT ℓ n (k n) ^ (((ℓ : ℝ) + 1) / 2) *
      saddleT ℓ n (k n) ^ (((ℓ : ℝ) - 1) / 2) = saddleT ℓ n (k n) ^ ℓ := by
    rw [← Real.rpow_add ht_pos, show (((ℓ : ℝ) + 1) / 2 + ((ℓ : ℝ) - 1) / 2) = (ℓ : ℝ) by ring,
      Real.rpow_natCast]
  have h1 : saddleT ℓ n (k n) ^ (((ℓ : ℝ) + 1) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos ht_pos _).ne'
  have h2 : saddleT ℓ n (k n) ^ (((ℓ : ℝ) - 1) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos ht_pos _).ne'
  dsimp only [Function.comp_def]
  field_simp [h1, h2]
  rw [← hrpow_mul]
  ring

private lemma isBigO_of_div_tendsto {f g : ℕ → ℝ} {L : ℝ} (hdiv : Tendsto (fun n ↦ f n / g n)
    atTop (𝓝 L)) (hg : ∀ᶠ n in atTop, g n ≠ 0) : f =O[atTop] g := by
  have hbd : ∀ᶠ n in atTop, ‖f n / g n‖ ≤ |L| + 1 := by
    filter_upwards [hdiv.eventually (Metric.ball_mem_nhds L zero_lt_one)] with n hn
    rw [Real.dist_eq] at hn
    rw [Real.norm_eq_abs]
    linarith [abs_sub_abs_le_abs_sub (f n / g n) L]
  refine IsBigO.of_bound (|L| + 1) ?_
  filter_upwards [hbd, hg] with n hn hgn
  rw [Real.norm_eq_abs, abs_div] at hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  exact (div_le_iff₀ (abs_pos.mpr hgn)).mp hn

private lemma tendsto_saddleT_rpow_half_zero {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {s : ℝ} (hs0 : 0 < s)
    (hs1 : s < 1) {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))) atTop (𝓝 s)) :
    Tendsto (fun n : ℕ ↦ saddleT ℓ n (k n) ^ (((ℓ : ℝ) - 1) / 2)) atTop (𝓝 0) := by
  have hexp : (0 : ℝ) < ((ℓ : ℝ) - 1) / 2 := by
    have : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    linarith
  have h0 : Tendsto (fun t : ℝ ↦ t ^ (((ℓ : ℝ) - 1) / 2)) (𝓝 0)
      (𝓝 ((0 : ℝ) ^ (((ℓ : ℝ) - 1) / 2))) :=
    (Real.continuousAt_rpow_const 0 (((ℓ : ℝ) - 1) / 2) (Or.inr hexp.le)).tendsto
  rw [Real.zero_rpow hexp.ne'] at h0
  exact (h0.mono_left nhdsWithin_le_nhds).comp (tendsto_saddleT_nhdsGT_zero hℓ hs0 hs1 hk)

/-- Each of the 4 error coefficients in `saddleQ_rescaled_decompose` is
$O\bigl(t_n^{(\ell - 1)/2}\bigr)$ as $n \to \infty$. -/
theorem saddleQ_rescaled_error_coeffs_isBigO {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {s : ℝ} (hs0 : 0 < s)
    (hs1 : s < 1) {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))) atTop (𝓝 s)) :
    ((fun n : ℕ ↦ saddleRho ℓ n (k n) * saddleMu ℓ n (k n) ^ 3 *
        staircaseZ ℓ ((ℓ : ℤ) - 1) (saddleT ℓ n (k n)))
        =O[atTop] fun n : ℕ ↦ saddleT ℓ n (k n) ^ (((ℓ : ℝ) - 1) / 2)) ∧
      ((fun n : ℕ ↦ saddleRho ℓ n (k n) * saddleMu ℓ n (k n) ^ 2 * saddleLambda ℓ n (k n) *
          staircaseZ ℓ (ℓ : ℤ) (saddleT ℓ n (k n)))
          =O[atTop] fun n : ℕ ↦ saddleT ℓ n (k n) ^ (((ℓ : ℝ) - 1) / 2)) ∧
      ((fun n : ℕ ↦ saddleRho ℓ n (k n) * saddleMu ℓ n (k n) * saddleLambda ℓ n (k n) ^ 2 *
          staircaseZ ℓ ((ℓ : ℤ) + 1) (saddleT ℓ n (k n)))
          =O[atTop] fun n : ℕ ↦ saddleT ℓ n (k n) ^ (((ℓ : ℝ) - 1) / 2)) ∧
      ((fun n : ℕ ↦ saddleRho ℓ n (k n) * saddleLambda ℓ n (k n) ^ 3 *
          staircaseZ ℓ ((ℓ : ℤ) + 2) (saddleT ℓ n (k n)))
          =O[atTop] fun n : ℕ ↦ saddleT ℓ n (k n) ^ (((ℓ : ℝ) - 1) / 2)) := by
  have hg_ne : ∀ᶠ n : ℕ in atTop, saddleT ℓ n (k n) ^ (((ℓ : ℝ) - 1) / 2) ≠ 0 := by
    filter_upwards [eventually_pos_lt_of_tendsto hℓ hs0 hs1 hk] with n ⟨hk_pos, hkn⟩
    exact (Real.rpow_pos_of_pos (saddleT_pos hℓ hk_pos hkn) _).ne'
  have h13 : Tendsto (fun n : ℕ ↦
      saddleRho ℓ n (k n) * (saddleMu ℓ n (k n) / saddleT ℓ n (k n) ^ (((ℓ : ℝ) - 1) / 2)))
      atTop (𝓝 (saddleAsympRho ℓ s * Real.sqrt (((ℓ : ℝ) - 1) / zetaProdConst ℓ))) :=
    (tendsto_saddleRho_atTop hℓ hs0 hs1 hk).mul (tendsto_saddleMu_div_rpow hℓ hs0 hs1 hk)
  refine ⟨isBigO_of_div_tendsto (h13.congr' ?_) hg_ne,
    isBigO_of_div_tendsto (((tendsto_saddleCross_coeff hℓ hs0 hs1 hk).mul
      (tendsto_saddleMu_div_rpow hℓ hs0 hs1 hk)).congr' ?_) hg_ne,
    isBigO_of_div_tendsto (h13.congr' ?_) hg_ne, ?_⟩
  · filter_upwards [eventually_pos_lt_of_tendsto hℓ hs0 hs1 hk] with n ⟨hk_pos, hkn⟩
    have hmu2 := saddleMu_sq_mul_staircaseZ hℓ hk_pos hkn
    calc saddleRho ℓ n (k n) * (saddleMu ℓ n (k n) / saddleT ℓ n (k n) ^ (((ℓ : ℝ) - 1) / 2))
        = saddleRho ℓ n (k n) * saddleMu ℓ n (k n) *
            (saddleMu ℓ n (k n) ^ 2 * staircaseZ ℓ ((ℓ : ℤ) - 1) (saddleT ℓ n (k n))) /
            saddleT ℓ n (k n) ^ (((ℓ : ℝ) - 1) / 2) := by rw [hmu2]; ring
      _ = saddleRho ℓ n (k n) * saddleMu ℓ n (k n) ^ 3 *
            staircaseZ ℓ ((ℓ : ℤ) - 1) (saddleT ℓ n (k n)) /
            saddleT ℓ n (k n) ^ (((ℓ : ℝ) - 1) / 2) := by ring
  · filter_upwards with n; ring
  · filter_upwards [eventually_pos_lt_of_tendsto hℓ hs0 hs1 hk] with n ⟨hk_pos, hkn⟩
    have hlam2 := saddleLambda_sq_mul_staircaseZ hℓ hk_pos hkn
    calc saddleRho ℓ n (k n) * (saddleMu ℓ n (k n) / saddleT ℓ n (k n) ^ (((ℓ : ℝ) - 1) / 2))
        = saddleRho ℓ n (k n) * saddleMu ℓ n (k n) *
            (saddleLambda ℓ n (k n) ^ 2 * staircaseZ ℓ ((ℓ : ℤ) + 1) (saddleT ℓ n (k n))) /
            saddleT ℓ n (k n) ^ (((ℓ : ℝ) - 1) / 2) := by rw [hlam2]; ring
      _ = saddleRho ℓ n (k n) * saddleMu ℓ n (k n) * saddleLambda ℓ n (k n) ^ 2 *
            staircaseZ ℓ ((ℓ : ℤ) + 1) (saddleT ℓ n (k n)) /
            saddleT ℓ n (k n) ^ (((ℓ : ℝ) - 1) / 2) := by ring
  · have hZ2 := (tendsto_staircaseZ_add_two_mul_pow_nhdsGT_zero hℓ).comp
      (tendsto_saddleT_nhdsGT_zero hℓ hs0 hs1 hk)
    have h4 := ((tendsto_saddleRho_atTop hℓ hs0 hs1 hk).mul
      ((tendsto_saddleLambda_div_rpow hℓ hs0 hs1 hk).pow 3)).mul hZ2
    refine isBigO_of_div_tendsto (h4.congr' ?_) hg_ne
    filter_upwards [eventually_pos_lt_of_tendsto hℓ hs0 hs1 hk] with n ⟨hk_pos, hkn⟩
    have ht_pos : 0 < saddleT ℓ n (k n) := saddleT_pos hℓ hk_pos hkn
    have hpow_eq : saddleT ℓ n (k n) ^ (ℓ + 2) =
        (saddleT ℓ n (k n) ^ (((ℓ : ℝ) + 1) / 2)) ^ 3 /
          saddleT ℓ n (k n) ^ (((ℓ : ℝ) - 1) / 2) := by
      rw [← Real.rpow_natCast (saddleT ℓ n (k n)) (ℓ + 2),
        ← Real.rpow_natCast (saddleT ℓ n (k n) ^ (((ℓ : ℝ) + 1) / 2)) 3,
        ← Real.rpow_mul ht_pos.le, ← Real.rpow_sub ht_pos]
      congr 1; push_cast; ring
    have hden1 : (saddleT ℓ n (k n) ^ (((ℓ : ℝ) + 1) / 2)) ^ 3 ≠ 0 :=
      pow_ne_zero 3 (Real.rpow_pos_of_pos ht_pos _).ne'
    dsimp only [Function.comp_def]
    rw [div_pow, hpow_eq]
    field_simp [hden1]

/-- Pointwise quadratic limit of the rescaled phase:
$Q_n(\lambda_n \Theta, \mu_n \Omega) \to Q_\infty(\Theta, \Omega)$ as $n \to \infty$. -/
theorem tendsto_saddleQ_rescaled {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))) atTop (𝓝 s))
    (Θ Ω : ℝ) :
    Tendsto (fun n : ℕ ↦
        saddleQ ℓ n (k n) (saddleT ℓ n (k n)) (saddleRho ℓ n (k n))
          (saddleLambda ℓ n (k n) * Θ) (saddleMu ℓ n (k n) * Ω))
      atTop (𝓝 (saddleQuadLimit ℓ s Θ Ω : ℂ)) := by
  let quad : ℕ → ℝ := fun n ↦
    (1 / 2 : ℝ) * saddleRho ℓ n (k n) * saddleLambda ℓ n (k n) ^ 2 * Θ ^ 2 *
        staircaseZ ℓ ((ℓ : ℤ) + 1) (saddleT ℓ n (k n)) +
      saddleRho ℓ n (k n) * saddleLambda ℓ n (k n) * saddleMu ℓ n (k n) * Θ * Ω *
        staircaseZ ℓ (ℓ : ℤ) (saddleT ℓ n (k n)) +
      (1 / 2 : ℝ) * saddleRho ℓ n (k n) * saddleMu ℓ n (k n) ^ 2 * Ω ^ 2 *
        staircaseZ ℓ ((ℓ : ℤ) - 1) (saddleT ℓ n (k n))
  have hquad_lim : Tendsto quad atTop (𝓝 (saddleQuadLimit ℓ s Θ Ω)) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * saddleRho ℓ n (k n) * Θ ^ 2) atTop
        (𝓝 ((1 / 2 : ℝ) * saddleAsympRho ℓ s * Θ ^ 2)) :=
      ((tendsto_saddleRho_atTop hℓ hs0 hs1 hk).const_mul (1 / 2 : ℝ)).mul_const (Θ ^ 2)
    have h2 : Tendsto (fun n : ℕ ↦
        (saddleRho ℓ n (k n) * saddleLambda ℓ n (k n) * saddleMu ℓ n (k n) *
          staircaseZ ℓ (ℓ : ℤ) (saddleT ℓ n (k n))) * (Θ * Ω)) atTop
        (𝓝 (saddleAsympRho ℓ s * Real.sqrt (((ℓ : ℝ) - 1) / (ℓ : ℝ)) * (Θ * Ω))) :=
      (tendsto_saddleCross_coeff hℓ hs0 hs1 hk).mul_const (Θ * Ω)
    have h3 : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * saddleRho ℓ n (k n) * Ω ^ 2) atTop
        (𝓝 ((1 / 2 : ℝ) * saddleAsympRho ℓ s * Ω ^ 2)) :=
      ((tendsto_saddleRho_atTop hℓ hs0 hs1 hk).const_mul (1 / 2 : ℝ)).mul_const (Ω ^ 2)
    have htot := (h1.add h2).add h3
    rw [show (1 / 2 : ℝ) * saddleAsympRho ℓ s * Θ ^ 2 +
        saddleAsympRho ℓ s * Real.sqrt (((ℓ : ℝ) - 1) / (ℓ : ℝ)) * (Θ * Ω) +
        (1 / 2 : ℝ) * saddleAsympRho ℓ s * Ω ^ 2 = saddleQuadLimit ℓ s Θ Ω by
      rw [saddleQuadLimit_apply]; ring] at htot
    refine htot.congr' ?_
    filter_upwards [eventually_pos_lt_of_tendsto hℓ hs0 hs1 hk] with n ⟨hk_pos, hkn⟩
    dsimp only [quad]
    rw [show (1 / 2 : ℝ) * saddleRho ℓ n (k n) * saddleLambda ℓ n (k n) ^ 2 * Θ ^ 2 *
          staircaseZ ℓ ((ℓ : ℤ) + 1) (saddleT ℓ n (k n)) =
        (1 / 2 : ℝ) * saddleRho ℓ n (k n) * Θ ^ 2 *
          (saddleLambda ℓ n (k n) ^ 2 * staircaseZ ℓ ((ℓ : ℤ) + 1) (saddleT ℓ n (k n))) by ring,
      show (1 / 2 : ℝ) * saddleRho ℓ n (k n) * saddleMu ℓ n (k n) ^ 2 * Ω ^ 2 *
          staircaseZ ℓ ((ℓ : ℤ) - 1) (saddleT ℓ n (k n)) =
        (1 / 2 : ℝ) * saddleRho ℓ n (k n) * Ω ^ 2 *
          (saddleMu ℓ n (k n) ^ 2 * staircaseZ ℓ ((ℓ : ℤ) - 1) (saddleT ℓ n (k n))) by ring,
      saddleLambda_sq_mul_staircaseZ hℓ hk_pos hkn, saddleMu_sq_mul_staircaseZ hℓ hk_pos hkn]
    ring
  have herr_coeffs := saddleQ_rescaled_error_coeffs_isBigO hℓ hs0 hs1 hk
  have ht_zero := (isLittleO_one_iff (F := ℝ)).mpr (tendsto_saddleT_rpow_half_zero hℓ hs0 hs1 hk)
  have ht1 : Tendsto (fun n : ℕ ↦ saddleRho ℓ n (k n) * saddleMu ℓ n (k n) ^ 3 *
      staircaseZ ℓ ((ℓ : ℤ) - 1) (saddleT ℓ n (k n))) atTop (𝓝 0) :=
    (isLittleO_one_iff (F := ℝ)).mp (herr_coeffs.1.trans_isLittleO ht_zero)
  have ht2 : Tendsto (fun n : ℕ ↦ saddleRho ℓ n (k n) * saddleMu ℓ n (k n) ^ 2 *
      saddleLambda ℓ n (k n) * staircaseZ ℓ (ℓ : ℤ) (saddleT ℓ n (k n))) atTop (𝓝 0) :=
    (isLittleO_one_iff (F := ℝ)).mp (herr_coeffs.2.1.trans_isLittleO ht_zero)
  have ht3 : Tendsto (fun n : ℕ ↦ saddleRho ℓ n (k n) * saddleMu ℓ n (k n) *
      saddleLambda ℓ n (k n) ^ 2 * staircaseZ ℓ ((ℓ : ℤ) + 1) (saddleT ℓ n (k n))) atTop (𝓝 0) :=
    (isLittleO_one_iff (F := ℝ)).mp (herr_coeffs.2.2.1.trans_isLittleO ht_zero)
  have ht4 : Tendsto (fun n : ℕ ↦ saddleRho ℓ n (k n) * saddleLambda ℓ n (k n) ^ 3 *
      staircaseZ ℓ ((ℓ : ℤ) + 2) (saddleT ℓ n (k n))) atTop (𝓝 0) :=
    (isLittleO_one_iff (F := ℝ)).mp (herr_coeffs.2.2.2.trans_isLittleO ht_zero)
  let errBd : ℕ → ℝ := fun n ↦
    (1 / 6 : ℝ) * saddleRho ℓ n (k n) * saddleMu ℓ n (k n) ^ 3 * |Ω| ^ 3 *
        staircaseZ ℓ ((ℓ : ℤ) - 1) (saddleT ℓ n (k n)) +
      (1 / 2 : ℝ) * saddleRho ℓ n (k n) * saddleMu ℓ n (k n) ^ 2 * saddleLambda ℓ n (k n) *
        Ω ^ 2 * |Θ| * staircaseZ ℓ (ℓ : ℤ) (saddleT ℓ n (k n)) +
      (1 / 2 : ℝ) * saddleRho ℓ n (k n) * saddleMu ℓ n (k n) * saddleLambda ℓ n (k n) ^ 2 *
        |Ω| * Θ ^ 2 * staircaseZ ℓ ((ℓ : ℤ) + 1) (saddleT ℓ n (k n)) +
      (1 / 6 : ℝ) * saddleRho ℓ n (k n) * saddleLambda ℓ n (k n) ^ 3 * |Θ| ^ 3 *
        staircaseZ ℓ ((ℓ : ℤ) + 2) (saddleT ℓ n (k n))
  have herr_bd_zero : Tendsto errBd atTop (𝓝 0) := by
    have hsum := (((ht1.const_mul ((1 / 6 : ℝ) * |Ω| ^ 3)).add
      (ht2.const_mul ((1 / 2 : ℝ) * Ω ^ 2 * |Θ|))).add
      (ht3.const_mul ((1 / 2 : ℝ) * |Ω| * Θ ^ 2))).add
      (ht4.const_mul ((1 / 6 : ℝ) * |Θ| ^ 3))
    rw [mul_zero, mul_zero, mul_zero, mul_zero, add_zero, add_zero, add_zero] at hsum
    exact hsum.congr fun n ↦ by dsimp only [errBd]; ring
  have herr_zero : Tendsto (fun n : ℕ ↦
      saddleQ ℓ n (k n) (saddleT ℓ n (k n)) (saddleRho ℓ n (k n))
        (saddleLambda ℓ n (k n) * Θ) (saddleMu ℓ n (k n) * Ω) - (quad n : ℂ)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds herr_bd_zero
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [eventually_pos_lt_of_tendsto hℓ hs0 hs1 hk] with n ⟨hk_pos, hkn⟩
    exact saddleQ_rescaled_decompose hℓ hk_pos hkn Θ Ω
  have hquad_c : Tendsto (fun n : ℕ ↦ (quad n : ℂ)) atTop (𝓝 (saddleQuadLimit ℓ s Θ Ω : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp hquad_lim
  simpa using herr_zero.add hquad_c

/-! ### Exact 2D Gaussian integral of $\exp(-Q_\infty)$ -/

private lemma saddleQuadLimit_complete_square {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (s Θ Ω : ℝ) :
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
        (Real.sqrt (((ℓ : ℝ) - 1) / (ℓ : ℝ)) ^ 2 / 2 + 1 / (2 * (ℓ : ℝ))) * Ω ^ 2) := by
    ring
  rw [h1, hsq]
  have h2 : (((ℓ : ℝ) - 1) / (ℓ : ℝ)) / 2 + 1 / (2 * (ℓ : ℝ)) = 1 / 2 := by
    field_simp [hℓ_pos.ne']
    ring
  rw [h2]
  ring

/-- Integrability of $\exp(-Q_\infty)$ on $\mathbb{R}^2$ for $\ell \ge 2$ and $s > 0$. -/
theorem integrable_exp_neg_saddleQuadLimit {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {s : ℝ} (hs0 : 0 < s) :
    Integrable (fun p : ℝ × ℝ ↦ Real.exp (-saddleQuadLimit ℓ s p.1 p.2)) := by
  let c : ℝ := saddleAsympRho ℓ s
  let α : ℝ := Real.sqrt (((ℓ : ℝ) - 1) / (ℓ : ℝ))
  let b₁ : ℝ := c / 2
  let b₂ : ℝ := c / (2 * (ℓ : ℝ))
  have hc_pos : 0 < c := saddleAsympRho_pos hℓ hs0
  have hb₁ : 0 < b₁ := half_pos hc_pos
  have hb₂ : 0 < b₂ := div_pos hc_pos (by positivity)
  have hfact : ∀ Θ Ω : ℝ,
      Real.exp (-saddleQuadLimit ℓ s Θ Ω) =
        Real.exp (-b₂ * Ω ^ 2) * Real.exp (-b₁ * (Θ + α * Ω) ^ 2) := fun Θ Ω ↦ by
    rw [saddleQuadLimit_complete_square hℓ s Θ Ω, ← Real.exp_add]
    congr 1; dsimp only [b₁, b₂, c, α]; ring
  have hcont : Continuous fun p : ℝ × ℝ ↦ Real.exp (-saddleQuadLimit ℓ s p.1 p.2) := by
    simp_rw [saddleQuadLimit_apply]
    fun_prop
  rw [MeasureTheory.Measure.volume_eq_prod]
  refine (MeasureTheory.integrable_prod_iff' hcont.aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · refine Filter.Eventually.of_forall fun Ω ↦ ?_
    have hint1 : Integrable (fun Θ : ℝ ↦ Real.exp (-b₁ * (Θ + α * Ω) ^ 2)) :=
      (integrable_exp_neg_mul_sq hb₁).comp_add_right (α * Ω)
    simpa only [hfact] using hint1.const_mul (Real.exp (-b₂ * Ω ^ 2))
  · have hinner : ∀ Ω : ℝ,
        (∫ Θ : ℝ, ‖Real.exp (-saddleQuadLimit ℓ s Θ Ω)‖) =
          Real.exp (-b₂ * Ω ^ 2) * Real.sqrt (Real.pi / b₁) := fun Ω ↦ by
      simp_rw [Real.norm_of_nonneg (Real.exp_pos _).le, hfact, MeasureTheory.integral_const_mul,
        MeasureTheory.integral_add_right_eq_self (fun Θ : ℝ ↦ Real.exp (-b₁ * Θ ^ 2)) (α * Ω),
        integral_gaussian b₁]
    simp_rw [hinner]
    exact (integrable_exp_neg_mul_sq hb₂).mul_const _

/-- Exact 2D Gaussian integral evaluation:
$$\int_{\mathbb{R}^2} \exp\bigl(-Q_\infty(\Theta, \Omega)\bigr)\,\mathrm{d}\Theta\,\mathrm{d}\Omega
  = \frac{2\pi\sqrt{\ell}}{\rho_\infty}.$$ -/
theorem integral_exp_neg_saddleQuadLimit {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {s : ℝ} (hs0 : 0 < s) :
    (∫ p : ℝ × ℝ, Real.exp (-saddleQuadLimit ℓ s p.1 p.2)) =
      2 * Real.pi * Real.sqrt (ℓ : ℝ) / saddleAsympRho ℓ s := by
  let c : ℝ := saddleAsympRho ℓ s
  let α : ℝ := Real.sqrt (((ℓ : ℝ) - 1) / (ℓ : ℝ))
  let b₁ : ℝ := c / 2
  let b₂ : ℝ := c / (2 * (ℓ : ℝ))
  have hc_pos : 0 < c := saddleAsympRho_pos hℓ hs0
  have hint : Integrable (fun p : ℝ × ℝ ↦ Real.exp (-saddleQuadLimit ℓ s p.1 p.2)) :=
    integrable_exp_neg_saddleQuadLimit hℓ hs0
  have hfact : ∀ Θ Ω : ℝ,
      Real.exp (-saddleQuadLimit ℓ s Θ Ω) =
        Real.exp (-b₂ * Ω ^ 2) * Real.exp (-b₁ * (Θ + α * Ω) ^ 2) := fun Θ Ω ↦ by
    rw [saddleQuadLimit_complete_square hℓ s Θ Ω, ← Real.exp_add]
    congr 1; dsimp only [b₁, b₂, c, α]; ring
  rw [MeasureTheory.Measure.volume_eq_prod] at hint ⊢
  rw [MeasureTheory.integral_prod_symm _ hint]
  have hinner : ∀ Ω : ℝ,
      (∫ Θ : ℝ, Real.exp (-saddleQuadLimit ℓ s Θ Ω)) =
        Real.exp (-b₂ * Ω ^ 2) * Real.sqrt (Real.pi / b₁) := fun Ω ↦ by
    simp_rw [hfact, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_add_right_eq_self (fun Θ : ℝ ↦ Real.exp (-b₁ * Θ ^ 2)) (α * Ω),
      integral_gaussian b₁]
  simp_rw [hinner, MeasureTheory.integral_mul_const, integral_gaussian b₂]
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
  have hprod : Real.sqrt (Real.pi / b₂) * Real.sqrt (Real.pi / b₁) =
      2 * Real.pi * Real.sqrt (ℓ : ℝ) / c := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      div_pow, mul_pow, mul_pow, Real.sq_sqrt hℓ_pos.le]
    dsimp only [b₁, b₂]
    field_simp [hc_pos.ne', hℓ_pos.ne']
  exact hprod

/-! ### Change of variables, dominated convergence, and Section 3.3 asymptotic -/

/-- Rescaled major-patch integrand
$f_n(\Theta, \Omega) := \mathbf{1}\{|\Theta| \le t_n \lambda_n^{-1},\,
|\Omega| \le \frac{\pi}{2}\mu_n^{-1}\}
\mathcal{I}_{n,k_n}^{[\ell]}(t_n, \rho_n, \lambda_n \Theta, \mu_n \Omega)$. -/
noncomputable def rescaledMajorIntegrand (ℓ : ℕ) (k : ℕ → ℕ) (n : ℕ) (p : ℝ × ℝ) : ℂ :=
  if |p.1| ≤ saddleT ℓ n (k n) / saddleLambda ℓ n (k n) ∧
      |p.2| ≤ (Real.pi / 2) / saddleMu ℓ n (k n) then
    saddleIntegrand ℓ n (k n) (saddleT ℓ n (k n)) (saddleRho ℓ n (k n))
      (saddleLambda ℓ n (k n) * p.1) (saddleMu ℓ n (k n) * p.2)
  else 0

theorem rescaledMajorIntegrand_def (ℓ : ℕ) (k : ℕ → ℕ) (n : ℕ) :
    rescaledMajorIntegrand ℓ k n = fun p : ℝ × ℝ ↦
      if |p.1| ≤ saddleT ℓ n (k n) / saddleLambda ℓ n (k n) ∧
          |p.2| ≤ (Real.pi / 2) / saddleMu ℓ n (k n) then
        saddleIntegrand ℓ n (k n) (saddleT ℓ n (k n)) (saddleRho ℓ n (k n))
          (saddleLambda ℓ n (k n) * p.1) (saddleMu ℓ n (k n) * p.2)
      else 0 := by rfl

@[simp]
theorem rescaledMajorIntegrand_apply (ℓ : ℕ) (k : ℕ → ℕ) (n : ℕ) (p : ℝ × ℝ) :
    rescaledMajorIntegrand ℓ k n p =
      if |p.1| ≤ saddleT ℓ n (k n) / saddleLambda ℓ n (k n) ∧
          |p.2| ≤ (Real.pi / 2) / saddleMu ℓ n (k n) then
        saddleIntegrand ℓ n (k n) (saddleT ℓ n (k n)) (saddleRho ℓ n (k n))
          (saddleLambda ℓ n (k n) * p.1) (saddleMu ℓ n (k n) * p.2)
      else 0 := by rfl

private lemma measurable_saddleIntegrand (ℓ n k : ℕ) (t ρ : ℝ) :
    Measurable fun p : ℝ × ℝ ↦ saddleIntegrand ℓ n k t ρ p.1 p.2 := by
  have hsum : Measurable fun p : ℝ × ℝ ↦ ∑' δ : Fin ℓ → ℕ+,
      (∏ j : Fin ℓ, ((δ j : ℕ) : ℂ) ^ ((ℓ : ℤ) - 2 - (j : ℤ))) *
        Complex.exp (-(((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℂ) * (t : ℂ)) *
        (1 - Complex.exp (Complex.I *
          ((p.2 : ℂ) + (((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℂ) * (p.1 : ℂ)))) := by
    refine Measurable.tsum fun δ ↦ ?_
    fun_prop
  have hQ : Measurable fun p : ℝ × ℝ ↦ saddleQ ℓ n k t ρ p.1 p.2 := by
    simp_rw [saddleQ_apply]
    exact ((measurable_const.mul (Complex.continuous_ofReal.measurable.comp measurable_fst)).add
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp measurable_snd))).add
      (measurable_const.mul hsum)
  simp_rw [saddleIntegrand_apply]
  exact Complex.continuous_exp.measurable.comp hQ.neg

private lemma measurable_rescaledMajorIntegrand (ℓ : ℕ) (k : ℕ → ℕ) (n : ℕ) :
    Measurable (rescaledMajorIntegrand ℓ k n) := by
  rw [rescaledMajorIntegrand_def]
  have hset : MeasurableSet {p : ℝ × ℝ |
      |p.1| ≤ saddleT ℓ n (k n) / saddleLambda ℓ n (k n) ∧
        |p.2| ≤ (Real.pi / 2) / saddleMu ℓ n (k n)} :=
    ((continuous_abs.comp continuous_fst).measurable measurableSet_Iic).inter
      ((continuous_abs.comp continuous_snd).measurable measurableSet_Iic)
  refine Measurable.ite hset ?_ measurable_const
  exact (measurable_saddleIntegrand ℓ n (k n) (saddleT ℓ n (k n)) (saddleRho ℓ n (k n))).comp
    ((continuous_const.mul continuous_fst).prodMk (continuous_const.mul continuous_snd)).measurable

/-- Decomposition of the normalized saddle-point integral $\mathscr{I}_{n,k}^{[\ell]}(t, \rho)$
into major-patch and minor-patch integrals for $t > 0$. -/
theorem saddleIntegral_eq_major_add_minor (ℓ n k : ℕ) {t ρ : ℝ} (ht : 0 < t) :
    saddleIntegral ℓ n k t ρ =
      ((2 * Real.pi : ℂ)⁻¹ * (2 * Real.pi : ℂ)⁻¹) *
        (∫ p in majorPatch t, saddleIntegrand ℓ n k t ρ p.1 p.2) +
      ((2 * Real.pi : ℂ)⁻¹ * (2 * Real.pi : ℂ)⁻¹) *
        (∫ p in minorPatch t, saddleIntegrand ℓ n k t ρ p.1 p.2) := by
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
  have hunion : (∫ p in Set.Ioo (-Real.pi) Real.pi ×ˢ Set.Ioo (-Real.pi) Real.pi, f p) =
      (∫ p in majorPatch t, f p) + ∫ p in minorPatch t, f p := by
    rw [← majorPatch_union_minorPatch t]
    exact MeasureTheory.setIntegral_union (disjoint_majorPatch_minorPatch t)
      (measurableSet_minorPatch t) (integrableOn_saddleIntegrand_majorPatch ℓ n k ht)
      (integrableOn_saddleIntegrand_minorPatch ℓ n k ht)
  rw [saddleIntegral_apply]
  change ((2 * Real.pi : ℂ)⁻¹ * (2 * Real.pi : ℂ)⁻¹) *
      (∫ θ in (-Real.pi)..Real.pi, ∫ ω in (-Real.pi)..Real.pi, f (θ, ω)) = _
  rw [hIoo_eq, hprod, hunion, mul_add]

/-- Change of variables $(\theta, \omega) = (\lambda_n \Theta, \mu_n \Omega)$ on the major patch
whenever $0 < k < n$ and $t_n < \pi$. -/
theorem setIntegral_majorPatch_eq_rescaled {ℓ n : ℕ} (hℓ : 2 ≤ ℓ) (k : ℕ → ℕ)
    (hk : 0 < k n) (hkn : k n < n) (ht_pi : saddleT ℓ n (k n) < Real.pi) :
    (∫ p in majorPatch (saddleT ℓ n (k n)),
        saddleIntegrand ℓ n (k n) (saddleT ℓ n (k n)) (saddleRho ℓ n (k n)) p.1 p.2) =
      (saddleLambda ℓ n (k n) * saddleMu ℓ n (k n)) •
        ∫ p : ℝ × ℝ, rescaledMajorIntegrand ℓ k n p := by
  classical
  let t : ℝ := saddleT ℓ n (k n)
  let ρ : ℝ := saddleRho ℓ n (k n)
  let lam : ℝ := saddleLambda ℓ n (k n)
  let mu : ℝ := saddleMu ℓ n (k n)
  have ht_pos : 0 < t := saddleT_pos hℓ hk hkn
  have hlam_pos : 0 < lam := saddleLambda_pos hℓ hk hkn
  have hmu_pos : 0 < mu := saddleMu_pos hℓ hk hkn
  let g : ℝ × ℝ → ℂ := (majorPatch t).indicator fun p ↦ saddleIntegrand ℓ n (k n) t ρ p.1 p.2
  have hg_int : Integrable g :=
    (integrableOn_saddleIntegrand_majorPatch ℓ n (k n) ht_pos).integrable_indicator
      (measurableSet_majorPatch t)
  have hmajor_eq : ∀ θ ω : ℝ, (θ, ω) ∈ majorPatch t ↔ |θ| ≤ t ∧ |ω| ≤ Real.pi / 2 := by
    intro θ ω
    rw [mem_majorPatch]
    refine ⟨fun ⟨_, _, h⟩ ↦ h, fun ⟨h1, h2⟩ ↦ ?_⟩
    have hθ_bd := abs_le.mp h1
    have hω_bd := abs_le.mp h2
    have hpi : 0 < Real.pi := Real.pi_pos
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, h1, h2⟩
  have hrescaled_eq : ∀ p : ℝ × ℝ,
      rescaledMajorIntegrand ℓ k n p = g (lam * p.1, mu * p.2) := fun p ↦ by
    have hc1 : |p.1| ≤ t / lam ↔ |lam * p.1| ≤ t := by
      rw [le_div_iff₀ hlam_pos, mul_comm, abs_mul, abs_of_pos hlam_pos]
    have hc2 : |p.2| ≤ (Real.pi / 2) / mu ↔ |mu * p.2| ≤ Real.pi / 2 := by
      rw [le_div_iff₀ hmu_pos, mul_comm, abs_mul, abs_of_pos hmu_pos]
    dsimp only [g]
    rw [rescaledMajorIntegrand_apply, Set.indicator_apply]
    change (if |p.1| ≤ t / lam ∧ |p.2| ≤ (Real.pi / 2) / mu then
        saddleIntegrand ℓ n (k n) t ρ (lam * p.1) (mu * p.2) else 0) = _
    simp only [hmajor_eq, hc1, hc2]
  have hrescaled_int : Integrable (rescaledMajorIntegrand ℓ k n) := by
    let B : Set (ℝ × ℝ) :=
      Set.Icc (-(t / lam)) (t / lam) ×ˢ Set.Icc (-((Real.pi / 2) / mu)) ((Real.pi / 2) / mu)
    have hB_lt : volume B < ⊤ := by
      rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod]
      exact ENNReal.mul_lt_top measure_Icc_lt_top measure_Icc_lt_top
    have hB_int : IntegrableOn (rescaledMajorIntegrand ℓ k n) B := by
      refine (integrableOn_const (C := (1 : ℝ)) (hs := hB_lt.ne)).mono'
        (measurable_rescaledMajorIntegrand ℓ k n).aestronglyMeasurable ?_
      filter_upwards with p
      rw [rescaledMajorIntegrand_apply]
      split_ifs
      · exact norm_saddleIntegrand_le ℓ n (k n) ht_pos (saddleRho_pos hℓ hk hkn).le _ _
      · norm_num
    refine (integrableOn_iff_integrable_of_support_subset (s := B) ?_).mp hB_int
    intro p hp
    rw [Function.mem_support, rescaledMajorIntegrand_apply] at hp
    split_ifs at hp with h
    · exact ⟨abs_le.mp h.1, abs_le.mp h.2⟩
    · exact absurd rfl hp
  have hscaled_int : Integrable (fun p : ℝ × ℝ ↦ g (lam * p.1, mu * p.2)) :=
    hrescaled_int.congr (Filter.Eventually.of_forall hrescaled_eq)
  have hfub_g : (∫ p : ℝ × ℝ, g p) = ∫ x : ℝ, ∫ y : ℝ, g (x, y) := by
    rw [MeasureTheory.Measure.volume_eq_prod] at hg_int ⊢
    exact MeasureTheory.integral_prod g hg_int
  have hfub_s : (∫ p : ℝ × ℝ, g (lam * p.1, mu * p.2)) =
      ∫ x : ℝ, ∫ y : ℝ, g (lam * x, mu * y) := by
    rw [MeasureTheory.Measure.volume_eq_prod] at hscaled_int ⊢
    exact MeasureTheory.integral_prod (fun p : ℝ × ℝ ↦ g (lam * p.1, mu * p.2)) hscaled_int
  have hinner : ∀ x : ℝ, (∫ y : ℝ, g (lam * x, mu * y)) =
      mu⁻¹ • ∫ y : ℝ, g (lam * x, y) := fun x ↦ by
    rw [MeasureTheory.Measure.integral_comp_mul_left (fun y ↦ g (lam * x, y)) mu,
      abs_of_pos (inv_pos.mpr hmu_pos)]
  have houter : (∫ x : ℝ, ∫ y : ℝ, g (lam * x, mu * y)) = (lam * mu)⁻¹ • ∫ p : ℝ × ℝ, g p := by
    simp_rw [hinner]
    rw [MeasureTheory.integral_smul,
      MeasureTheory.Measure.integral_comp_mul_left (fun x : ℝ ↦ ∫ y : ℝ, g (x, y)) lam,
      abs_of_pos (inv_pos.mpr hlam_pos), ← hfub_g, ← mul_smul, mul_inv_rev, mul_comm mu⁻¹ lam⁻¹]
  have hind : (∫ p in majorPatch t, saddleIntegrand ℓ n (k n) t ρ p.1 p.2) =
      ∫ p : ℝ × ℝ, g p := (MeasureTheory.integral_indicator (measurableSet_majorPatch t)).symm
  rw [hind, show (∫ p : ℝ × ℝ, rescaledMajorIntegrand ℓ k n p) =
      ∫ p : ℝ × ℝ, g (lam * p.1, mu * p.2)
      from integral_congr_ae (Eventually.of_forall hrescaled_eq),
    hfub_s, houter, ← mul_smul, mul_inv_cancel₀ (mul_pos hlam_pos hmu_pos).ne', one_smul]

/-- Dominated convergence limit for the rescaled major-patch integral:
$\int_{\mathbb{R}^2} f_n(\Theta, \Omega)\,\mathrm{d}\Theta\,\mathrm{d}\Omega \to
\frac{2\pi\sqrt{\ell}}{\rho_\infty}$ as $n \to \infty$. -/
theorem tendsto_integral_rescaledMajorIntegrand {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {s : ℝ} (hs0 : 0 < s)
    (hs1 : s < 1) {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))) atTop (𝓝 s)) :
    Tendsto (fun n : ℕ ↦ ∫ p : ℝ × ℝ, rescaledMajorIntegrand ℓ k n p) atTop
      (𝓝 ((2 * Real.pi * Real.sqrt (ℓ : ℝ) / saddleAsympRho ℓ s : ℝ) : ℂ)) := by
  obtain ⟨η_maj, hη_pos, hQ_ev⟩ := exists_majorPatch_re_saddleQ_ge hℓ hs0 hs1 hk
  let bound : ℝ × ℝ → ℝ := fun p ↦ Real.exp (-η_maj * (p.1 ^ 2 + p.2 ^ 2))
  have hbound_int : Integrable bound := by
    have h1 := integrable_exp_neg_mul_sq hη_pos
    rw [MeasureTheory.Measure.volume_eq_prod]
    exact (h1.mul_prod h1).congr (Filter.Eventually.of_forall fun p ↦ by
      dsimp only [bound]; rw [← Real.exp_add]; congr 1; ring)
  have ht_lt_pi : ∀ᶠ n : ℕ in atTop, saddleT ℓ n (k n) < Real.pi :=
    ((tendsto_saddleT_nhdsGT_zero hℓ hs0 hs1 hk).mono_right nhdsWithin_le_nhds).eventually
      (Iio_mem_nhds Real.pi_pos)
  have hbound_ev : ∀ᶠ n : ℕ in atTop, ∀ᵐ p : ℝ × ℝ, ‖rescaledMajorIntegrand ℓ k n p‖ ≤ bound p := by
    filter_upwards [eventually_pos_lt_of_tendsto hℓ hs0 hs1 hk, ht_lt_pi, hQ_ev] with
      n ⟨hk_pos, hkn⟩ ht_pi hQn
    refine Filter.Eventually.of_forall fun p ↦ ?_
    have hlam_pos : 0 < saddleLambda ℓ n (k n) := saddleLambda_pos hℓ hk_pos hkn
    have hmu_pos : 0 < saddleMu ℓ n (k n) := saddleMu_pos hℓ hk_pos hkn
    rw [rescaledMajorIntegrand_apply]
    split_ifs with h
    · have hmem : (saddleLambda ℓ n (k n) * p.1, saddleMu ℓ n (k n) * p.2) ∈
          majorPatch (saddleT ℓ n (k n)) := by
        have h1 : |saddleLambda ℓ n (k n) * p.1| ≤ saddleT ℓ n (k n) := by
          rw [abs_mul, abs_of_pos hlam_pos, mul_comm]
          exact (le_div_iff₀ hlam_pos).mp h.1
        have h2 : |saddleMu ℓ n (k n) * p.2| ≤ Real.pi / 2 := by
          rw [abs_mul, abs_of_pos hmu_pos, mul_comm]
          exact (le_div_iff₀ hmu_pos).mp h.2
        have hb1 := abs_le.mp h1
        have hb2 := abs_le.mp h2
        have hpi := Real.pi_pos
        exact mem_majorPatch.mpr ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, h1, h2⟩
      have hre := hQn (saddleLambda ℓ n (k n) * p.1) (saddleMu ℓ n (k n) * p.2) hmem
      have hquad_eq :
          (saddleLambda ℓ n (k n))⁻¹ ^ 2 * (saddleLambda ℓ n (k n) * p.1) ^ 2 +
            (saddleMu ℓ n (k n))⁻¹ ^ 2 * (saddleMu ℓ n (k n) * p.2) ^ 2 =
            p.1 ^ 2 + p.2 ^ 2 := by
        field_simp [hlam_pos.ne', hmu_pos.ne']
      rw [hquad_eq] at hre
      rw [saddleIntegrand_apply, Complex.norm_exp, Complex.neg_re]
      exact Real.exp_le_exp.mpr (by linarith)
    · rw [norm_zero]
      exact (Real.exp_pos _).le
  have hlim_pt : ∀ᵐ p : ℝ × ℝ,
      Tendsto (fun n : ℕ ↦ rescaledMajorIntegrand ℓ k n p) atTop
        (𝓝 (Complex.exp (-(saddleQuadLimit ℓ s p.1 p.2 : ℂ)))) := by
    refine Filter.Eventually.of_forall fun p ↦ ?_
    have hp1 : ∀ᶠ n : ℕ in atTop, |p.1| ≤ saddleT ℓ n (k n) / saddleLambda ℓ n (k n) :=
      (tendsto_saddleT_div_saddleLambda_atTop hℓ hs0 hs1 hk).eventually (eventually_ge_atTop |p.1|)
    have hmu_div : Tendsto (fun n : ℕ ↦ (Real.pi / 2) / saddleMu ℓ n (k n)) atTop atTop := by
      simpa [div_eq_mul_inv] using
        (tendsto_inv_saddleMu_atTop hℓ hs0 hs1 hk).const_mul_atTop (half_pos Real.pi_pos)
    have hp2 : ∀ᶠ n : ℕ in atTop, |p.2| ≤ (Real.pi / 2) / saddleMu ℓ n (k n) :=
      hmu_div.eventually (eventually_ge_atTop |p.2|)
    have hcexp := (Complex.continuous_exp.continuousAt.tendsto.comp
      (tendsto_saddleQ_rescaled hℓ hs0 hs1 hk p.1 p.2).neg)
    refine hcexp.congr' ?_
    filter_upwards [hp1, hp2] with n h1 h2
    dsimp only [Function.comp_def]
    rw [rescaledMajorIntegrand_apply]
    split_ifs with h
    · rw [saddleIntegrand_apply]
    · exact absurd ⟨h1, h2⟩ h
  have hdct := MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound
    (Eventually.of_forall fun n ↦ (measurable_rescaledMajorIntegrand ℓ k n).aestronglyMeasurable)
    hbound_ev hbound_int hlim_pt
  have hint_eq : (∫ p : ℝ × ℝ, Complex.exp (-(saddleQuadLimit ℓ s p.1 p.2 : ℂ))) =
      ((2 * Real.pi * Real.sqrt (ℓ : ℝ) / saddleAsympRho ℓ s : ℝ) : ℂ) := by
    have hcast : (fun p : ℝ × ℝ ↦ Complex.exp (-(saddleQuadLimit ℓ s p.1 p.2 : ℂ))) =
        fun p : ℝ × ℝ ↦ Complex.ofRealCLM (Real.exp (-saddleQuadLimit ℓ s p.1 p.2)) := by
      ext p; rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.ofRealCLM_apply]
    rw [hcast, Complex.ofRealCLM.integral_comp_comm (integrable_exp_neg_saddleQuadLimit hℓ hs0),
      Complex.ofRealCLM_apply, integral_exp_neg_saddleQuadLimit hℓ hs0]
  rwa [hint_eq] at hdct

/-- Major-patch contribution asymptotic:
$n \cdot \frac{1}{(2\pi)^2} \int_{\mathcal{D}_{\mathrm{maj}}(t_n)} \mathcal{I}_n \to
\frac{\sqrt{\ell - 1}}{2\pi}$ in $\mathbb{C}$ as $n \to \infty$. -/
theorem tendsto_n_mul_majorPatch_saddleIntegral {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {s : ℝ} (hs0 : 0 < s)
    (hs1 : s < 1) {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))) atTop (𝓝 s)) :
    Tendsto (fun n : ℕ ↦
        (n : ℂ) * (((2 * Real.pi : ℂ)⁻¹ * (2 * Real.pi : ℂ)⁻¹) *
          ∫ p in majorPatch (saddleT ℓ n (k n)),
            saddleIntegrand ℓ n (k n) (saddleT ℓ n (k n)) (saddleRho ℓ n (k n)) p.1 p.2))
      atTop (𝓝 (((Real.sqrt ((ℓ : ℝ) - 1) / (2 * Real.pi) : ℝ) : ℂ))) := by
  have hpre : Tendsto (fun n : ℕ ↦
      (((n : ℝ) * saddleLambda ℓ n (k n) * saddleMu ℓ n (k n) : ℝ) : ℂ) *
        ((2 * Real.pi : ℂ)⁻¹ * (2 * Real.pi : ℂ)⁻¹))
      atTop (𝓝 (((Real.sqrt (((ℓ : ℝ) - 1) / (ℓ : ℝ)) * saddleAsympRho ℓ s : ℝ) : ℂ) *
        ((2 * Real.pi : ℂ)⁻¹ * (2 * Real.pi : ℂ)⁻¹))) := by
    have hreal := tendsto_saddleLambda_mul_saddleMu_mul_n hℓ hs0 hs1 hk
    rw [← saddleAsympRho_apply] at hreal
    exact (Complex.continuous_ofReal.continuousAt.tendsto.comp hreal).mul_const _
  have hprod := hpre.mul (tendsto_integral_rescaledMajorIntegrand hℓ hs0 hs1 hk)
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
  have hℓ1_nonneg : (0 : ℝ) ≤ (ℓ : ℝ) - 1 := by
    linarith [show (2 : ℝ) ≤ (ℓ : ℝ) by exact_mod_cast hℓ]
  have hlim_eq :
      ((Real.sqrt (((ℓ : ℝ) - 1) / (ℓ : ℝ)) * saddleAsympRho ℓ s : ℝ) : ℂ) *
          ((2 * Real.pi : ℂ)⁻¹ * (2 * Real.pi : ℂ)⁻¹) *
          ((2 * Real.pi * Real.sqrt (ℓ : ℝ) / saddleAsympRho ℓ s : ℝ) : ℂ) =
        ((Real.sqrt ((ℓ : ℝ) - 1) / (2 * Real.pi) : ℝ) : ℂ) := by
    have hsqrt_mul : Real.sqrt (((ℓ : ℝ) - 1) / (ℓ : ℝ)) * Real.sqrt (ℓ : ℝ) =
        Real.sqrt ((ℓ : ℝ) - 1) := by
      rw [← Real.sqrt_mul (div_nonneg hℓ1_nonneg hℓ_pos.le), div_mul_cancel₀ _ hℓ_pos.ne']
    have hρ_ne : saddleAsympRho ℓ s ≠ 0 := (saddleAsympRho_pos hℓ hs0).ne'
    have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hreal_eq : Real.sqrt (((ℓ : ℝ) - 1) / (ℓ : ℝ)) * saddleAsympRho ℓ s *
        ((2 * Real.pi)⁻¹ * (2 * Real.pi)⁻¹) * (2 * Real.pi * Real.sqrt (ℓ : ℝ) /
          saddleAsympRho ℓ s) = Real.sqrt ((ℓ : ℝ) - 1) / (2 * Real.pi) := by
      calc Real.sqrt (((ℓ : ℝ) - 1) / (ℓ : ℝ)) * saddleAsympRho ℓ s *
            ((2 * Real.pi)⁻¹ * (2 * Real.pi)⁻¹) *
            (2 * Real.pi * Real.sqrt (ℓ : ℝ) / saddleAsympRho ℓ s)
          = (Real.sqrt (((ℓ : ℝ) - 1) / (ℓ : ℝ)) * Real.sqrt (ℓ : ℝ)) *
              (saddleAsympRho ℓ s / saddleAsympRho ℓ s) *
              ((2 * Real.pi) * (2 * Real.pi)⁻¹) * (2 * Real.pi)⁻¹ := by ring
        _ = Real.sqrt ((ℓ : ℝ) - 1) * 1 * 1 * (2 * Real.pi)⁻¹ := by
            rw [hsqrt_mul, div_self hρ_ne, mul_inv_cancel₀ hpi_ne]
        _ = Real.sqrt ((ℓ : ℝ) - 1) / (2 * Real.pi) := by ring
    have hcast := congrArg (fun x : ℝ ↦ (x : ℂ)) hreal_eq
    push_cast at hcast ⊢
    exact hcast
  rw [hlim_eq] at hprod
  refine hprod.congr' ?_
  have ht_lt_pi : ∀ᶠ n : ℕ in atTop, saddleT ℓ n (k n) < Real.pi :=
    ((tendsto_saddleT_nhdsGT_zero hℓ hs0 hs1 hk).mono_right nhdsWithin_le_nhds).eventually
      (Iio_mem_nhds Real.pi_pos)
  filter_upwards [eventually_pos_lt_of_tendsto hℓ hs0 hs1 hk, ht_lt_pi] with n ⟨hk_pos, hkn⟩ ht_pi
  rw [setIntegral_majorPatch_eq_rescaled hℓ k hk_pos hkn ht_pi, Complex.real_smul]
  push_cast
  ring

private lemma tendsto_natCast_mul_exp_neg_rpow {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.exp (-η * (n : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ))))
      atTop (𝓝 0) := by
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
  have hneg : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 : ℝ) / (ℓ : ℝ))) atTop (𝓝 0) := by
    rw [show (fun n : ℕ ↦ (n : ℝ) ^ (-(1 : ℝ) / (ℓ : ℝ))) =
        fun n : ℕ ↦ (n : ℝ) ^ (-(1 / (ℓ : ℝ))) by ext n; congr 1; ring]
    exact (tendsto_rpow_neg_atTop (one_div_pos.mpr hℓ_pos)).comp tendsto_natCast_atTop_atTop
  have hhi : Tendsto (fun n : ℕ ↦
      (((ℓ + 1).factorial : ℝ) / η ^ (ℓ + 1)) * (n : ℝ) ^ (-(1 : ℝ) / (ℓ : ℝ)))
      atTop (𝓝 0) := by
    simpa using hneg.const_mul (((ℓ + 1).factorial : ℝ) / η ^ (ℓ + 1))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi
    (Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrpow_pos : 0 < (n : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ)) := Real.rpow_pos_of_pos hn_pos _
  have hexp_ge := Real.pow_div_factorial_le_exp
    (x := η * (n : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ))) (by positivity) (ℓ + 1)
  have hpow_rpow : ((n : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ))) ^ (ℓ + 1) =
      (n : ℝ) / (n : ℝ) ^ (-(1 : ℝ) / (ℓ : ℝ)) := by
    have hdiv_ne : 1 - (-(1 : ℝ) / (ℓ : ℝ)) ≠ 0 := by
      rw [neg_div, sub_neg_eq_add]
      positivity
    rw [← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ))) (ℓ + 1),
      ← Real.rpow_mul hn_pos.le,
      show ((1 : ℝ) / (ℓ : ℝ)) * ((ℓ + 1 : ℕ) : ℝ) = 1 - (-(1 : ℝ) / (ℓ : ℝ)) by
        push_cast; field_simp [hℓ_pos.ne']; ring,
      Real.rpow_one_sub' hn_pos.le hdiv_ne]
  have hfac_pos : (0 : ℝ) < ((ℓ + 1).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hη_pow_pos : 0 < η ^ (ℓ + 1) := pow_pos hη (ℓ + 1)
  have hexp_pos : 0 < Real.exp (η * (n : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ))) := Real.exp_pos _
  have hrneg_ne : (n : ℝ) ^ (-(1 : ℝ) / (ℓ : ℝ)) ≠ 0 :=
    (Real.rpow_pos_of_pos hn_pos _).ne'
  rw [mul_pow, hpow_rpow] at hexp_ge
  rw [show -η * (n : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ)) = -(η * (n : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ))) by ring,
    Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hexp_pos]
  calc (n : ℝ) = (((ℓ + 1).factorial : ℝ) / η ^ (ℓ + 1)) * (n : ℝ) ^ (-(1 : ℝ) / (ℓ : ℝ)) *
        (η ^ (ℓ + 1) * ((n : ℝ) / (n : ℝ) ^ (-(1 : ℝ) / (ℓ : ℝ))) /
          ((ℓ + 1).factorial : ℝ)) := by
        field_simp [hfac_pos.ne', hη_pow_pos.ne', hrneg_ne]
    _ ≤ (((ℓ + 1).factorial : ℝ) / η ^ (ℓ + 1)) * (n : ℝ) ^ (-(1 : ℝ) / (ℓ : ℝ)) *
        Real.exp (η * (n : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ))) := by gcongr

/-- Main Section 3.3 complex asymptotic for the normalized saddle-point integral:
$n\,\mathscr{I}_{n,k_n}^{[\ell]}(t_n, \rho_n) \to \frac{\sqrt{\ell - 1}}{2\pi}$ in $\mathbb{C}$
as $n \to \infty$ when $\ell \ge 2$ and $k_n \sim s\,n^{(\ell - 1)/\ell}$ with $s \in (0, 1)$. -/
theorem tendsto_n_mul_saddleIntegral_complex {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {s : ℝ} (hs0 : 0 < s)
    (hs1 : s < 1) {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))) atTop (𝓝 s)) :
    Tendsto (fun n : ℕ ↦
        (n : ℂ) * saddleIntegral ℓ n (k n) (saddleT ℓ n (k n)) (saddleRho ℓ n (k n)))
      atTop (𝓝 (((Real.sqrt ((ℓ : ℝ) - 1) / (2 * Real.pi) : ℝ) : ℂ))) := by
  obtain ⟨η_min, hη_pos, hmin_ev⟩ := exists_norm_minorPatch_integral_le hℓ hs0 hs1 hk
  have hmin_zero : Tendsto (fun n : ℕ ↦
      (n : ℂ) * (((2 * Real.pi : ℂ)⁻¹ * (2 * Real.pi : ℂ)⁻¹) *
        ∫ p in minorPatch (saddleT ℓ n (k n)),
          saddleIntegrand ℓ n (k n) (saddleT ℓ n (k n)) (saddleRho ℓ n (k n)) p.1 p.2))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_natCast_mul_exp_neg_rpow hℓ hη_pos) (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [hmin_ev] with n hmn
    rw [norm_mul, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left hmn (Nat.cast_nonneg n)
  have htot := (tendsto_n_mul_majorPatch_saddleIntegral hℓ hs0 hs1 hk).add hmin_zero
  rw [add_zero] at htot
  refine htot.congr' ?_
  filter_upwards [eventually_pos_lt_of_tendsto hℓ hs0 hs1 hk] with n ⟨hk_pos, hkn⟩
  rw [saddleIntegral_eq_major_add_minor ℓ n (k n) (saddleT_pos hℓ hk_pos hkn), mul_add]

/-- Main Section 3.3 real asymptotic for the normalized saddle-point integral:
$n\,\mathrm{Re}\,\mathscr{I}_{n,k_n}^{[\ell]}(t_n, \rho_n) \to \frac{\sqrt{\ell - 1}}{2\pi}$
as $n \to \infty$. -/
theorem tendsto_n_mul_saddleIntegral {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))) atTop (𝓝 s)) :
    Tendsto (fun n : ℕ ↦
        (n : ℝ) * (saddleIntegral ℓ n (k n) (saddleT ℓ n (k n)) (saddleRho ℓ n (k n))).re)
      atTop (𝓝 (Real.sqrt ((ℓ : ℝ) - 1) / (2 * Real.pi))) := by
  have h := Complex.continuous_re.continuousAt.tendsto.comp
    (tendsto_n_mul_saddleIntegral_complex hℓ hs0 hs1 hk)
  rw [Complex.ofReal_re] at h
  refine h.congr fun n ↦ ?_
  dsimp only [Function.comp_def]
  rw [show (n : ℂ) = ((n : ℝ) : ℂ) by norm_cast, Complex.re_ofReal_mul]

/-- Ratio form of the main Section 3.3 asymptotic equivalence:
$\mathrm{Re}\,\mathscr{I}_{n,k_n}^{[\ell]}(t_n, \rho_n) /
\bigl(\frac{\sqrt{\ell - 1}}{2\pi n}\bigr) \to 1$ as $n \to \infty$. -/
theorem tendsto_saddleIntegral_div {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))) atTop (𝓝 s)) :
    Tendsto (fun n : ℕ ↦
        (saddleIntegral ℓ n (k n) (saddleT ℓ n (k n)) (saddleRho ℓ n (k n))).re /
          (Real.sqrt ((ℓ : ℝ) - 1) / (2 * Real.pi * (n : ℝ))))
      atTop (𝓝 1) := by
  have hℓ1_pos : (0 : ℝ) < (ℓ : ℝ) - 1 := by
    linarith [show (2 : ℝ) ≤ (ℓ : ℝ) by exact_mod_cast hℓ]
  have hc_ne : Real.sqrt ((ℓ : ℝ) - 1) / (2 * Real.pi) ≠ 0 := by positivity
  have h := (tendsto_n_mul_saddleIntegral hℓ hs0 hs1 hk).div_const
    (Real.sqrt ((ℓ : ℝ) - 1) / (2 * Real.pi))
  rw [div_self hc_ne] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hc_ne, hn_ne]

end Papers.arxiv_2506_06894
