module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tsukasa Yoshida, Kazuho Watanabe,
   "Empirical Bayes Estimation for Lasso-Type Regularizers: Analysis of Automatic Relevance
   Determination", arXiv:2501.11280v2, https://arxiv.org/abs/2501.11280v2. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ScaledErfc
public import Papers.arxiv_2501_11280.GroupLassoReduction

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Papers.arxiv_2501_11280.Regularizers

/-!
# Three-Dimensional Group-Lasso Marginal Likelihood Integral Evaluation

Complete formalization of the three-dimensional group-lasso prior normalizing constant $C(1) = 8\pi$
and Proposition 3 (`\label{prop: Z_GL}`, Appendix C, lines 578–606) of Yoshida and Watanabe
(`main.tex`), evaluating `whitenedGLIntegral` and
`marginalLikelihoodGL` at $m = 3$ in closed form via `Real.erfcx` for both $\tilde{y} = 0$ and
$\tilde{y} \neq 0$.

## Main declarations

- `Papers.arxiv_2501_11280.priorNormConst_groupLassoReg_three_one`: exact normalizing constant
  $C(1) = 8\pi$ of the $m = 3$ group-lasso prior.
- `Papers.arxiv_2501_11280.whitenedGLIntegral_fin_three_zero_eq`,
  `Papers.arxiv_2501_11280.whitenedGLIntegral_fin_three_ne_zero_eq`: closed-form evaluation of
  the whitened $m = 3$ integral for $\tilde{y} = 0$ (via polar coordinates and integration by parts)
  and $\tilde{y} \neq 0$ (via Householder rotation to the first coordinate axis, 2D polar
  coordinates on the transverse plane, Fubini's theorem, and `Real.erfcx`).
- `Papers.arxiv_2501_11280.marginalLikelihoodGL_fin_three_zero_eq`,
  `Papers.arxiv_2501_11280.marginalLikelihoodGL_fin_three_ne_zero_eq` (Proposition 3,
  `\label{prop: Z_GL}`): exact closed-form representation of $Z_{\mathrm{GL}}(\lambda)$ at $m = 3$
  under $\Phi^\top \Phi = n I_3$ ($n > 0$, $\lambda > 0$).

## Source correspondence (`main.tex`)

- Proposition 3 (`\label{prop: Z_GL}`, lines 319–346; Appendix C, lines 578–606):
  `whitenedGLIntegral_fin_three_zero_eq`, `whitenedGLIntegral_fin_three_ne_zero_eq`,
  `marginalLikelihoodGL_fin_three_zero_eq`, `marginalLikelihoodGL_fin_three_ne_zero_eq`.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Metric Set
open scoped BigOperators Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2501_11280

/-! ### Three-dimensional prior normalizing constant -/

/-- Exact normalizing constant `C(1) = ∫_{ℝ^3} exp (-‖w‖_2) dw = 8π` for the `m = 3` group-lasso
prior. -/
theorem priorNormConst_groupLassoReg_three_one :
    priorNormConst (groupLassoReg (m := 3)) 1 = 8 * Real.pi := by
  rw [priorNormConst_one]
  simp_rw [groupLassoReg_def]
  rw [integral_fun_norm_addHaar (E := EuclideanSpace ℝ (Fin 3)) volume
      (fun r : ℝ ↦ Real.exp (-r)),
    finrank_euclideanSpace_fin]
  have hball : volume.real (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) = Real.pi * 4 / 3 := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow, one_mul,
      ENNReal.toReal_ofReal (by positivity)]
  have hgamma : ∫ r in Ioi (0 : ℝ), r ^ (3 - 1) • Real.exp (-r) = 2 := by
    have heq : EqOn (fun r : ℝ ↦ r ^ (3 - 1) • Real.exp (-r))
        (fun r : ℝ ↦ Real.exp (-r) * r ^ ((3 : ℝ) - 1)) (Ioi 0) := fun r _ ↦ by
      dsimp only [smul_eq_mul]
      rw [show (3 : ℝ) - 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi heq, ← Real.Gamma_eq_integral (by norm_num),
      show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  rw [hball, hgamma, nsmul_eq_mul, smul_eq_mul]
  ring

/-! ### Proposition 3 (Appendix C): Half-line Gaussian moments and `ỹ = 0` integral -/

private lemma integrableOn_exp_neg_half_sq_sub_Ioi (a : ℝ) :
    IntegrableOn (fun r : ℝ ↦ Real.exp (-r ^ 2 / 2 - Real.sqrt 2 * a * r)) (Ioi 0) := by
  have heq : (fun r : ℝ ↦ Real.exp (-r ^ 2 / 2 - Real.sqrt 2 * a * r)) =
      fun r : ℝ ↦ Real.exp (a ^ 2) * Real.exp (-(1 / 2 : ℝ) * (r + Real.sqrt 2 * a) ^ 2) := by
    ext r
    rw [← Real.exp_add]
    congr 1
    rw [add_sq, mul_pow, Real.sq_sqrt zero_le_two]
    ring
  rw [heq]
  exact ((integrable_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)).comp_add_right
    (Real.sqrt 2 * a)).const_mul _ |>.integrableOn

private lemma integrableOn_mul_exp_neg_half_sq_sub_Ioi (a : ℝ) :
    IntegrableOn (fun r : ℝ ↦ r * Real.exp (-r ^ 2 / 2 - Real.sqrt 2 * a * r)) (Ioi 0) := by
  let f : ℝ → ℝ := fun r ↦ Real.exp (-r ^ 2 / 2 - Real.sqrt 2 * a * r)
  have hf_int : IntegrableOn f (Ioi 0) := integrableOn_exp_neg_half_sq_sub_Ioi a
  have hmul : Integrable (fun u : ℝ ↦ u * Real.exp (-(1 / 2 : ℝ) * u ^ 2)) volume := by
    simpa using integrable_mul_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)
  have hshift : Integrable (fun r : ℝ ↦ Real.exp (a ^ 2) *
      ((r + Real.sqrt 2 * a) * Real.exp (-(1 / 2 : ℝ) * (r + Real.sqrt 2 * a) ^ 2))) volume :=
    (hmul.comp_add_right (Real.sqrt 2 * a)).const_mul _
  have hsum : IntegrableOn (fun r : ℝ ↦ (r + Real.sqrt 2 * a) * f r) (Ioi 0) := by
    refine hshift.integrableOn.congr_fun (fun r _ ↦ ?_) measurableSet_Ioi
    dsimp only [f]
    rw [show -r ^ 2 / 2 - Real.sqrt 2 * a * r =
        a ^ 2 + -(1 / 2 : ℝ) * (r + Real.sqrt 2 * a) ^ 2 by
      rw [add_sq, mul_pow, Real.sq_sqrt zero_le_two]; ring, Real.exp_add]
    ring
  refine (hsum.sub (hf_int.const_mul (Real.sqrt 2 * a))).congr_fun (fun r _ ↦ ?_)
    measurableSet_Ioi
  simp only [Pi.sub_apply]
  ring

private lemma integral_Ioi_sq_mul_exp_neg_half_sq_sub (a : ℝ) :
    ∫ r in Ioi (0 : ℝ), r ^ 2 * Real.exp (-r ^ 2 / 2 - Real.sqrt 2 * a * r) =
      Real.sqrt (Real.pi / 2) *
        ((2 * a ^ 2 + 1) * Real.erfcx a - 2 / Real.sqrt Real.pi * a) := by
  let f : ℝ → ℝ := fun r ↦ Real.exp (-r ^ 2 / 2 - Real.sqrt 2 * a * r)
  let F : ℝ → ℝ := fun r ↦ -r * f r
  have hderiv : ∀ r ∈ Ici (0 : ℝ),
      HasDerivAt F ((r ^ 2 + Real.sqrt 2 * a * r - 1) * f r) r := fun r _ ↦ by
    have hd_arg : HasDerivAt (fun u : ℝ ↦ -u ^ 2 / 2 - Real.sqrt 2 * a * u)
        (-(r + Real.sqrt 2 * a)) r := by
      have h1 := ((hasDerivAt_pow 2 r).neg.div_const 2).sub
        ((hasDerivAt_id r).const_mul (Real.sqrt 2 * a))
      exact h1.congr_deriv (by ring)
    have hd_prod := (hasDerivAt_id r).neg.mul hd_arg.exp
    have hfun : (-id * fun x ↦ Real.exp (-x ^ 2 / 2 - Real.sqrt 2 * a * x)) = F := by
      ext x
      simp [F, f]
    rw [hfun] at hd_prod
    exact hd_prod.congr_deriv (by dsimp [f, id]; ring)
  have hf_int : IntegrableOn f (Ioi 0) := integrableOn_exp_neg_half_sq_sub_Ioi a
  have hrf_int : IntegrableOn (fun r : ℝ ↦ r * f r) (Ioi 0) :=
    integrableOn_mul_exp_neg_half_sq_sub_Ioi a
  have hr2f_int : IntegrableOn (fun r : ℝ ↦ r ^ 2 * f r) (Ioi 0) := by
    have h2 : Integrable (fun u : ℝ ↦ u ^ 2 * Real.exp (-(1 / 2 : ℝ) * u ^ 2)) volume := by
      have h := integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (-1 : ℝ) < 2)
      refine h.congr (Eventually.of_forall fun u ↦ ?_)
      dsimp only
      rw [Real.rpow_two]
    have hshift : IntegrableOn (fun r : ℝ ↦ (r + Real.sqrt 2 * a) ^ 2 * f r) (Ioi 0) := by
      refine ((h2.comp_add_right (Real.sqrt 2 * a)).const_mul
          (Real.exp (a ^ 2))).integrableOn.congr_fun (fun r _ ↦ ?_) measurableSet_Ioi
      dsimp only [f]
      rw [show -r ^ 2 / 2 - Real.sqrt 2 * a * r =
          a ^ 2 + -(1 / 2 : ℝ) * (r + Real.sqrt 2 * a) ^ 2 by
        rw [add_sq, mul_pow, Real.sq_sqrt zero_le_two]; ring, Real.exp_add]
      ring
    refine ((hshift.sub (hrf_int.const_mul (2 * Real.sqrt 2 * a))).sub
      (hf_int.const_mul (2 * a ^ 2))).congr_fun (fun r _ ↦ ?_) measurableSet_Ioi
    simp only [Pi.sub_apply]
    rw [add_sq, mul_pow, Real.sq_sqrt zero_le_two]
    ring
  have hint_all :
      IntegrableOn (fun r : ℝ ↦ (r ^ 2 + Real.sqrt 2 * a * r - 1) * f r) (Ioi 0) := by
    refine ((hr2f_int.add (hrf_int.const_mul (Real.sqrt 2 * a))).sub hf_int).congr_fun
      (fun r _ ↦ ?_) measurableSet_Ioi
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  have htop : Tendsto F atTop (𝓝 0) := by
    have hdom : ∀ᶠ r : ℝ in atTop, |F r| ≤ Real.exp (-r ^ 2 / 4) := by
      have hquad : ∀ᶠ r : ℝ in atTop, -r ^ 2 / 2 - Real.sqrt 2 * a * r ≤ -r ^ 2 / 4 - r := by
        filter_upwards [eventually_ge_atTop (max 4 (4 * |Real.sqrt 2 * a| + 4))] with r hr
        have hr4 : 4 ≤ r := (le_max_left _ _).trans hr
        have hra : 4 * |Real.sqrt 2 * a| + 4 ≤ r := (le_max_right _ _).trans hr
        have habs : -(Real.sqrt 2 * a) ≤ |Real.sqrt 2 * a| := neg_le_abs _
        nlinarith [mul_le_mul_of_nonneg_right habs (by linarith : 0 ≤ r)]
      filter_upwards [hquad, eventually_gt_atTop (0 : ℝ)] with r hq hr0
      dsimp only [F, f]
      rw [abs_mul, abs_neg, abs_of_pos hr0, abs_of_pos (Real.exp_pos _)]
      have hr_le_exp : r ≤ Real.exp r := by linarith [Real.add_one_le_exp r]
      calc
        r * Real.exp (-r ^ 2 / 2 - Real.sqrt 2 * a * r)
            ≤ Real.exp r * Real.exp (-r ^ 2 / 4 - r) :=
          mul_le_mul hr_le_exp (Real.exp_le_exp.mpr hq) (Real.exp_pos _).le (Real.exp_pos _).le
        _ = Real.exp (-r ^ 2 / 4) := by rw [← Real.exp_add]; congr 1; ring
    have hexp0 : Tendsto (fun r : ℝ ↦ Real.exp (-r ^ 2 / 4)) atTop (𝓝 0) := by
      have hbot : Tendsto (fun r : ℝ ↦ -(1 / 4 : ℝ) * r ^ 2) atTop atBot := by
        have h1 : Tendsto (fun r : ℝ ↦ -((1 / 4 : ℝ) * r ^ 2)) atTop atBot :=
          tendsto_neg_atTop_atBot.comp
            ((tendsto_pow_atTop two_ne_zero).const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 4))
        have heq : (fun r : ℝ ↦ -((1 / 4 : ℝ) * r ^ 2)) = fun r : ℝ ↦ -(1 / 4 : ℝ) * r ^ 2 := by
          ext r; ring
        rwa [heq] at h1
      exact (Real.tendsto_exp_atBot.comp hbot).congr fun r ↦ by
        dsimp only [Function.comp_apply]; congr 1; ring
    refine squeeze_zero_norm' ?_ hexp0
    filter_upwards [hdom] with r hr
    rwa [Real.norm_eq_abs]
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_all htop
  have hF0 : 0 - F 0 = 0 := by simp [F, f]
  have hlin : ∫ r in Ioi (0 : ℝ), (r ^ 2 + Real.sqrt 2 * a * r - 1) * f r =
      (∫ r in Ioi (0 : ℝ), r ^ 2 * f r) +
        Real.sqrt 2 * a * (∫ r in Ioi (0 : ℝ), r * f r) -
        ∫ r in Ioi (0 : ℝ), f r := by
    have heq : EqOn (fun r : ℝ ↦ (r ^ 2 + Real.sqrt 2 * a * r - 1) * f r)
        (fun r : ℝ ↦ (r ^ 2 * f r + Real.sqrt 2 * a * (r * f r)) - f r) (Ioi 0) :=
      fun r _ ↦ by ring
    calc
      ∫ r in Ioi (0 : ℝ), (r ^ 2 + Real.sqrt 2 * a * r - 1) * f r
          = ∫ r in Ioi (0 : ℝ), (r ^ 2 * f r + Real.sqrt 2 * a * (r * f r)) - f r :=
        setIntegral_congr_fun measurableSet_Ioi heq
      _ = (∫ r in Ioi (0 : ℝ), r ^ 2 * f r + Real.sqrt 2 * a * (r * f r)) -
            ∫ r in Ioi (0 : ℝ), f r :=
        MeasureTheory.integral_sub (hr2f_int.add (hrf_int.const_mul (Real.sqrt 2 * a))) hf_int
      _ = (∫ r in Ioi (0 : ℝ), r ^ 2 * f r) +
            (∫ r in Ioi (0 : ℝ), Real.sqrt 2 * a * (r * f r)) -
            ∫ r in Ioi (0 : ℝ), f r := by
        rw [MeasureTheory.integral_add hr2f_int (hrf_int.const_mul (Real.sqrt 2 * a))]
      _ = (∫ r in Ioi (0 : ℝ), r ^ 2 * f r) +
            Real.sqrt 2 * a * (∫ r in Ioi (0 : ℝ), r * f r) -
            ∫ r in Ioi (0 : ℝ), f r := by
        rw [MeasureTheory.integral_const_mul]
  rw [hftc, hF0] at hlin
  have hint0 : ∫ r in Ioi (0 : ℝ), f r = Real.sqrt (Real.pi / 2) * Real.erfcx a :=
    Real.integral_Ioi_exp_neg_half_sq_sub a
  have hint1 : ∫ r in Ioi (0 : ℝ), r * f r = 1 - Real.sqrt Real.pi * a * Real.erfcx a :=
    Real.integral_Ioi_mul_exp_neg_half_sq_sub a
  rw [hint0, hint1] at hlin
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hsq_pi2 : Real.sqrt (Real.pi / 2) = Real.sqrt Real.pi / Real.sqrt 2 :=
    Real.sqrt_div Real.pi_pos.le 2
  have hgoal : ∫ r in Ioi (0 : ℝ), r ^ 2 * f r =
      Real.sqrt (Real.pi / 2) * Real.erfcx a -
        Real.sqrt 2 * a * (1 - Real.sqrt Real.pi * a * Real.erfcx a) := by
    linarith
  rw [hgoal, hsq_pi2]
  field_simp [hpi, hsq2]
  rw [Real.sq_sqrt zero_le_two]
  ring

/-- **Proposition 3 (`\label{prop: Z_GL}`, `ỹ = 0` integral)**: at `m = 3` and `yTilde = 0`,
`whitenedGLIntegral 0 n lam = 2 * √2 * π^(3/2) * ((2 * Λ^2 + 1) * Real.erfcx Λ - (2 / √π) * Λ)`
where `Λ = lam / √(2 * n)`. -/
theorem whitenedGLIntegral_fin_three_zero_eq (n : ℕ) (lam : ℝ) :
    let Lam := lam / Real.sqrt (2 * (n : ℝ))
    whitenedGLIntegral (0 : EuclideanSpace ℝ (Fin 3)) n lam =
      2 * Real.sqrt 2 * Real.pi * Real.sqrt Real.pi *
        ((2 * Lam ^ 2 + 1) * Real.erfcx Lam - 2 / Real.sqrt Real.pi * Lam) := by
  intro Lam
  rw [whitenedGLIntegral_def]
  have h0 : (fun w : EuclideanSpace ℝ (Fin 3) ↦
      Real.exp (-(1 / 2 : ℝ) * ‖(0 : EuclideanSpace ℝ (Fin 3)) - w‖ ^ 2 -
        lam / Real.sqrt (n : ℝ) * ‖w‖)) =
      fun w : EuclideanSpace ℝ (Fin 3) ↦
        Real.exp (-‖w‖ ^ 2 / 2 - Real.sqrt 2 * Lam * ‖w‖) := by
    ext w
    rw [zero_sub, norm_neg]
    congr 1
    dsimp only [Lam]
    have hsq2n : Real.sqrt (2 * (n : ℝ)) = Real.sqrt 2 * Real.sqrt (n : ℝ) :=
      Real.sqrt_mul zero_le_two (n : ℝ)
    rw [hsq2n]
    have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    field_simp [hsq2]
  rw [h0, integral_fun_norm_addHaar (E := EuclideanSpace ℝ (Fin 3)) volume
      (fun r : ℝ ↦ Real.exp (-r ^ 2 / 2 - Real.sqrt 2 * Lam * r)),
    finrank_euclideanSpace_fin]
  have hball : volume.real (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) = Real.pi * 4 / 3 := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow, one_mul,
      ENNReal.toReal_ofReal (by positivity)]
  rw [hball, nsmul_eq_mul, smul_eq_mul]
  have hsmul : (fun y : ℝ ↦ y ^ (3 - 1) • Real.exp (-y ^ 2 / 2 - Real.sqrt 2 * Lam * y)) =
      fun y : ℝ ↦ y ^ 2 * Real.exp (-y ^ 2 / 2 - Real.sqrt 2 * Lam * y) := by
    ext y
    simp [smul_eq_mul]
  rw [hsmul, integral_Ioi_sq_mul_exp_neg_half_sq_sub Lam, Real.sqrt_div Real.pi_pos.le]
  have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  field_simp [hsq2]
  rw [Real.sq_sqrt zero_le_two]
  ring

/-! ### Proposition 3 (Appendix C): `ỹ ≠ 0` 2D transverse integral and full evaluation -/

private lemma integral_plane_exp_radial (w₀ α : ℝ) :
    (∫ p : ℝ × ℝ, Real.exp (-(w₀ ^ 2 + p.1 ^ 2 + p.2 ^ 2) / 2 -
        α * Real.sqrt (w₀ ^ 2 + p.1 ^ 2 + p.2 ^ 2))) =
      2 * Real.pi * ∫ r in Ioi |w₀|, r * Real.exp (-r ^ 2 / 2 - α * r) := by
  let g : ℝ × ℝ → ℝ := fun p ↦
    Real.exp (-(w₀ ^ 2 + p.1 ^ 2 + p.2 ^ 2) / 2 - α * Real.sqrt (w₀ ^ 2 + p.1 ^ 2 + p.2 ^ 2))
  rw [← integral_comp_polarCoord_symm g, polarCoord_target]
  have hcongr : EqOn (fun p : ℝ × ℝ ↦ p.1 • g (polarCoord.symm p))
      (fun p : ℝ × ℝ ↦ (p.1 * Real.exp (-(w₀ ^ 2 + p.1 ^ 2) / 2 -
        α * Real.sqrt (w₀ ^ 2 + p.1 ^ 2))) * (1 : ℝ))
      (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) := by
    rintro ⟨ρ, θ⟩ ⟨_, _⟩
    dsimp only [g, smul_eq_mul]
    rw [polarCoord_symm_apply]
    have hsq : (ρ * Real.cos θ) ^ 2 + (ρ * Real.sin θ) ^ 2 = ρ ^ 2 := by
      calc
        (ρ * Real.cos θ) ^ 2 + (ρ * Real.sin θ) ^ 2
            = ρ ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
        _ = ρ ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    rw [add_assoc (w₀ ^ 2), hsq, mul_one]
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hcongr,
    Measure.volume_eq_prod, ← Measure.prod_restrict (Ioi (0 : ℝ)) (Ioo (-Real.pi) Real.pi),
    MeasureTheory.integral_prod_mul
      (fun r : ℝ ↦ r * Real.exp (-(w₀ ^ 2 + r ^ 2) / 2 - α * Real.sqrt (w₀ ^ 2 + r ^ 2)))
      (fun _ : ℝ ↦ (1 : ℝ))]
  have h_ang : ∫ _ in Ioo (-Real.pi) Real.pi, (1 : ℝ) = 2 * Real.pi := by
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo,
      sub_neg_eq_add, max_eq_left (by positivity)]
    ring
  rw [h_ang, mul_comm]
  congr 1
  let φ : ℝ → ℝ := fun ρ ↦ Real.sqrt (w₀ ^ 2 + ρ ^ 2)
  let φ' : ℝ → ℝ := fun ρ ↦ ρ / Real.sqrt (w₀ ^ 2 + ρ ^ 2)
  have hφ_im : φ '' Ioi 0 = Ioi |w₀| := by
    ext r
    simp only [mem_image, mem_Ioi, φ]
    constructor
    · rintro ⟨ρ, hρ, rfl⟩
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg w₀) (by nlinarith [sq_pos_of_pos hρ])
    · intro hr
      have hr_pos : 0 < r := (abs_nonneg w₀).trans_lt hr
      have hw_lt : w₀ ^ 2 < r ^ 2 := by
        have := pow_lt_pow_left₀ hr (abs_nonneg w₀) two_ne_zero
        rwa [sq_abs] at this
      refine ⟨Real.sqrt (r ^ 2 - w₀ ^ 2), Real.sqrt_pos.mpr (sub_pos.mpr hw_lt), ?_⟩
      rw [Real.sq_sqrt (sub_pos.mpr hw_lt).le, add_sub_cancel, Real.sqrt_sq hr_pos.le]
  have hφ_inj : InjOn φ (Ioi 0) := by
    intro x hx y hy hxy
    have hx0 : 0 < x := hx
    have hy0 : 0 < y := hy
    have hsq := congrArg (· ^ 2) hxy
    dsimp only [φ] at hsq
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq
    nlinarith
  have hφ_deriv : ∀ ρ ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (φ' ρ) (Ioi 0) ρ := by
    intro ρ hρ
    have hρ_pos : 0 < ρ := hρ
    have hsum_pos : 0 < w₀ ^ 2 + ρ ^ 2 := by positivity
    have hd_in : HasDerivAt (fun t : ℝ ↦ w₀ ^ 2 + t ^ 2) (2 * ρ) ρ :=
      ((hasDerivAt_const ρ (w₀ ^ 2)).add (hasDerivAt_pow 2 ρ)).congr_deriv (by simp)
    have hd := (Real.hasDerivAt_sqrt hsum_pos.ne').comp (h := fun t : ℝ ↦ w₀ ^ 2 + t ^ 2) ρ hd_in
    refine (hd.congr_deriv ?_).hasDerivWithinAt
    dsimp only [φ']
    ring
  rw [← hφ_im, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hφ_deriv hφ_inj]
  refine setIntegral_congr_fun measurableSet_Ioi fun ρ hρ ↦ ?_
  have hρ_pos : 0 < ρ := hρ
  have hsqrt_pos : 0 < Real.sqrt (w₀ ^ 2 + ρ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  dsimp only [φ, φ', smul_eq_mul]
  rw [abs_of_pos (div_pos hρ_pos hsqrt_pos), Real.sq_sqrt (by positivity)]
  field_simp [hsqrt_pos.ne']

/-- **Proposition 3 (`\label{prop: Z_GL}`, `ỹ ≠ 0` integral)**: at `m = 3` and `yTilde ≠ 0`,
`whitenedGLIntegral yTilde n lam = (√2 * π^(3/2) / M) * exp (-‖yTilde‖^2 / 2) *
  ((Λ + M) * Real.erfcx (Λ + M) - (Λ - M) * Real.erfcx (Λ - M))`
where `Λ = lam / √(2 * n)` and `M = ‖yTilde‖ / √2`. -/
theorem whitenedGLIntegral_fin_three_ne_zero_eq {yTilde : EuclideanSpace ℝ (Fin 3)}
    (hy : yTilde ≠ 0) (n : ℕ) (lam : ℝ) :
    let Lam := lam / Real.sqrt (2 * (n : ℝ))
    let M := ‖yTilde‖ / Real.sqrt 2
    whitenedGLIntegral yTilde n lam =
      Real.sqrt 2 * Real.pi * Real.sqrt Real.pi / M *
        Real.exp (-(1 / 2 : ℝ) * ‖yTilde‖ ^ 2) *
        ((Lam + M) * Real.erfcx (Lam + M) - (Lam - M) * Real.erfcx (Lam - M)) := by
  intro Lam M
  set b := ‖yTilde‖
  have hb_pos : 0 < b := norm_pos_iff.mpr hy
  have hM_pos : 0 < M := div_pos hb_pos (Real.sqrt_pos.mpr two_pos)
  set α := lam / Real.sqrt (n : ℝ)
  let v₀ : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 fun i : Fin 3 ↦ if i = 0 then b else 0
  have hv₀_norm : ‖yTilde‖ = ‖v₀‖ := by
    have hsq : ‖v₀‖ ^ 2 = b ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
      simp [v₀, Real.norm_eq_abs, sq_abs]
    have hv_eq : ‖v₀‖ = b := (sq_eq_sq₀ (norm_nonneg _) hb_pos.le).mp hsq
    exact hv_eq.symm
  rw [whitenedGLIntegral_eq_of_norm_eq hv₀_norm, whitenedGLIntegral_def]
  have hmp_lp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).symm
  rw [← hmp_lp.integral_comp (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding]
  set e1 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0
  have hmp1 := (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm
  let g_fin3 : (Fin 3 → ℝ) → ℝ := fun x ↦
    Real.exp (-(1 / 2 : ℝ) * ‖v₀ - (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.symm x‖ ^ 2 -
      α * ‖(MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.symm x‖)
  change (∫ x : Fin 3 → ℝ, g_fin3 x) = _
  rw [← hmp1.integral_comp e1.symm.measurableEmbedding g_fin3]
  set e2 := MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
    (MeasurableEquiv.finTwoArrow (α := ℝ))
  have hmp2 : MeasurePreserving e2.symm volume volume :=
    ((MeasurePreserving.id volume).prod (MeasureTheory.volume_preserving_finTwoArrow ℝ)).symm
  change (∫ x : ℝ × (Fin 2 → ℝ), (g_fin3 ∘ e1.symm) x) = _
  rw [← hmp2.integral_comp e2.symm.measurableEmbedding (g_fin3 ∘ e1.symm)]
  let G : ℝ × (ℝ × ℝ) → ℝ := fun q ↦
    Real.exp (-(1 / 2 : ℝ) * b ^ 2 + b * q.1) *
      Real.exp (-(q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2) / 2 -
        α * Real.sqrt (q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2))
  have hG_eq : ∀ q : ℝ × (ℝ × ℝ), (g_fin3 ∘ e1.symm) (e2.symm q) = G q := by
    rintro ⟨w₀, x₁, x₂⟩
    have he2 : e2.symm (w₀, x₁, x₂) = (w₀, MeasurableEquiv.finTwoArrow.symm (x₁, x₂)) := rfl
    dsimp only [Function.comp_apply]
    rw [he2]
    dsimp only [g_fin3, G, e1]
    have happ0 : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm
        (w₀, MeasurableEquiv.finTwoArrow.symm (x₁, x₂)) 0 = w₀ := by
      simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
    have happ1 : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm
        (w₀, MeasurableEquiv.finTwoArrow.symm (x₁, x₂)) 1 = x₁ := by
      simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
    have happ2 : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm
        (w₀, MeasurableEquiv.finTwoArrow.symm (x₁, x₂)) 2 = x₂ := by
      simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
    have hnorm_sub : ‖v₀ - WithLp.toLp 2
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm
          (w₀, MeasurableEquiv.finTwoArrow.symm (x₁, x₂)))‖ ^ 2 =
        (b - w₀) ^ 2 + x₁ ^ 2 + x₂ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
      have h20 : (2 : Fin 3) ≠ 0 := by decide
      simp only [PiLp.sub_apply, v₀, Real.norm_eq_abs, sq_abs,
        happ0, happ1, happ2, Fin.isValue, ↓reduceIte, one_ne_zero, h20, zero_sub, neg_sq]
    have hnorm_w : ‖WithLp.toLp 2 ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm
        (w₀, MeasurableEquiv.finTwoArrow.symm (x₁, x₂)))‖ =
        Real.sqrt (w₀ ^ 2 + x₁ ^ 2 + x₂ ^ 2) := by
      rw [PiLp.norm_eq_of_L2, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs, happ0, happ1, happ2]
    change Real.exp (-(1 / 2 : ℝ) * ‖v₀ - WithLp.toLp 2 _‖ ^ 2 - α * ‖WithLp.toLp 2 _‖) = _
    rw [hnorm_sub, hnorm_w, ← Real.exp_add]
    congr 1
    ring
  simp_rw [hG_eq]
  have hG_int : Integrable G volume := by
    have hbound : ∀ q : ℝ × (ℝ × ℝ), ‖G q‖ ≤
        Real.exp (3 * α ^ 2 + |α| * b) *
          (Real.exp (-(1 / 4 : ℝ) * (q.1 - b) ^ 2) *
            (Real.exp (-(1 / 4 : ℝ) * q.2.1 ^ 2) * Real.exp (-(1 / 4 : ℝ) * q.2.2 ^ 2))) := by
      rintro ⟨w₀, x₁, x₂⟩
      dsimp only [G]
      rw [Real.norm_of_nonneg (by positivity), ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
        ← Real.exp_add, Real.exp_le_exp]
      set R := Real.sqrt (w₀ ^ 2 + x₁ ^ 2 + x₂ ^ 2)
      have hR_sq : R ^ 2 = w₀ ^ 2 + x₁ ^ 2 + x₂ ^ 2 := Real.sq_sqrt (by positivity)
      have hR_le : R ≤ |w₀ - b| + b + |x₁| + |x₂| := by
        have h1 : R ^ 2 ≤ (|w₀| + |x₁| + |x₂|) ^ 2 := by
          rw [hR_sq]
          nlinarith [abs_nonneg w₀, abs_nonneg x₁, abs_nonneg x₂, sq_abs w₀, sq_abs x₁, sq_abs x₂]
        have h2 : R ≤ |w₀| + |x₁| + |x₂| := by
          dsimp only [R]
          exact Real.sqrt_le_iff.mpr ⟨by positivity, by simpa [hR_sq] using h1⟩
        have hw_tri : |w₀| ≤ |w₀ - b| + b := by
          have := abs_add_le (w₀ - b) b
          rw [sub_add_cancel, abs_of_pos hb_pos] at this
          exact this
        linarith
      have hneg_aR : -α * R ≤ |α| * (|w₀ - b| + b + |x₁| + |x₂|) := by
        have h1 : -α * R ≤ |α| * R := by
          have := neg_le_abs (α * R)
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at this
          linarith
        exact h1.trans (mul_le_mul_of_nonneg_left hR_le (abs_nonneg α))
      have hq1 : |α| * |w₀ - b| ≤ (1 / 4 : ℝ) * (w₀ - b) ^ 2 + α ^ 2 := by
        nlinarith [sq_nonneg (|w₀ - b| / 2 - |α|), sq_abs (w₀ - b), sq_abs α]
      have hq2 : |α| * |x₁| ≤ (1 / 4 : ℝ) * x₁ ^ 2 + α ^ 2 := by
        nlinarith [sq_nonneg (|x₁| / 2 - |α|), sq_abs x₁, sq_abs α]
      have hq3 : |α| * |x₂| ≤ (1 / 4 : ℝ) * x₂ ^ 2 + α ^ 2 := by
        nlinarith [sq_nonneg (|x₂| / 2 - |α|), sq_abs x₂, sq_abs α]
      nlinarith
    have h1 : Integrable (fun w₀ : ℝ ↦ Real.exp (-(1 / 4 : ℝ) * (w₀ - b) ^ 2)) volume :=
      (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).comp_sub_right b
    have h2 : Integrable (fun x : ℝ ↦ Real.exp (-(1 / 4 : ℝ) * x ^ 2)) volume :=
      integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)
    have hprod : Integrable (fun q : ℝ × (ℝ × ℝ) ↦
        Real.exp (3 * α ^ 2 + |α| * b) *
          (Real.exp (-(1 / 4 : ℝ) * (q.1 - b) ^ 2) *
            (Real.exp (-(1 / 4 : ℝ) * q.2.1 ^ 2) * Real.exp (-(1 / 4 : ℝ) * q.2.2 ^ 2))))
        volume :=
      (h1.mul_prod (h2.mul_prod h2)).const_mul (Real.exp (3 * α ^ 2 + |α| * b))
    refine hprod.mono' ?_ (Eventually.of_forall hbound)
    have hcont : Continuous G := by
      dsimp only [G]
      fun_prop
    exact hcont.aestronglyMeasurable
  rw [Measure.volume_eq_prod, MeasureTheory.integral_prod G hG_int]
  have hinner_plane : ∀ w₀ : ℝ,
      (∫ p : ℝ × ℝ, G (w₀, p)) =
        2 * Real.pi * Real.exp (-(1 / 2 : ℝ) * b ^ 2) *
          (Real.exp (b * w₀) * ∫ r in Ioi |w₀|, r * Real.exp (-r ^ 2 / 2 - α * r)) := by
    intro w₀
    have hfac : (fun p : ℝ × ℝ ↦ G (w₀, p)) =
        fun p : ℝ × ℝ ↦ Real.exp (-(1 / 2 : ℝ) * b ^ 2 + b * w₀) *
          Real.exp (-(w₀ ^ 2 + p.1 ^ 2 + p.2 ^ 2) / 2 -
            α * Real.sqrt (w₀ ^ 2 + p.1 ^ 2 + p.2 ^ 2)) := rfl
    rw [hfac, MeasureTheory.integral_const_mul, integral_plane_exp_radial w₀ α,
      Real.exp_add]
    ring
  simp_rw [hinner_plane, MeasureTheory.integral_const_mul]
  let H : ℝ → ℝ → ℝ := fun w₀ r ↦
    if |w₀| < r then Real.exp (b * w₀) * (r * Real.exp (-r ^ 2 / 2 - α * r)) else 0
  have hH_w₀ : ∀ w₀ : ℝ,
      Real.exp (b * w₀) * (∫ r in Ioi |w₀|, r * Real.exp (-r ^ 2 / 2 - α * r)) =
        ∫ r : ℝ, H w₀ r := fun w₀ ↦ by
    rw [← MeasureTheory.integral_const_mul, ← integral_indicator measurableSet_Ioi]
    congr 1
  simp_rw [hH_w₀]
  have hH_int : Integrable (Function.uncurry H) volume := by
    let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | |p.1| < p.2}
    have hS_meas : MeasurableSet S :=
      measurableSet_lt (continuous_abs.comp continuous_fst).measurable continuous_snd.measurable
    have hH_meas : Measurable (Function.uncurry H) := by
      have heq : Function.uncurry H = S.indicator (fun p : ℝ × ℝ ↦
          Real.exp (b * p.1) * (p.2 * Real.exp (-p.2 ^ 2 / 2 - α * p.2))) := by
        ext ⟨w₀, r⟩
        simp only [Function.uncurry_apply_pair, Set.indicator_apply, Set.mem_ofPred_eq, S, H]
      rw [heq]
      have hcont : Continuous (fun p : ℝ × ℝ ↦
          Real.exp (b * p.1) * (p.2 * Real.exp (-p.2 ^ 2 / 2 - α * p.2))) := by fun_prop
      exact hcont.measurable.indicator hS_meas
    have hdom : ∀ p : ℝ × ℝ, ‖Function.uncurry H p‖ ≤
        Real.exp (2 * b ^ 2 + 2 * (1 - α) ^ 2) *
          (Real.exp (-(1 / 8 : ℝ) * p.1 ^ 2) * Real.exp (-(1 / 8 : ℝ) * p.2 ^ 2)) := by
      rintro ⟨w₀, r⟩
      dsimp only [Function.uncurry_apply_pair, H]
      split_ifs with hlt
      · have hr_pos : 0 < r := (abs_nonneg w₀).trans_lt hlt
        have hw_sq : w₀ ^ 2 < r ^ 2 := by
          have := pow_lt_pow_left₀ hlt (abs_nonneg w₀) two_ne_zero
          rwa [sq_abs] at this
        have hpos_val : 0 ≤ Real.exp (b * w₀) * (r * Real.exp (-r ^ 2 / 2 - α * r)) := by
          positivity
        rw [Real.norm_of_nonneg hpos_val]
        have hr_exp : r ≤ Real.exp r := by linarith [Real.add_one_le_exp r]
        have hstep1 : Real.exp (b * w₀) * (r * Real.exp (-r ^ 2 / 2 - α * r)) ≤
            Real.exp (b * w₀) * (Real.exp r * Real.exp (-r ^ 2 / 2 - α * r)) := by
          gcongr
        refine hstep1.trans ?_
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
        nlinarith [sq_nonneg (w₀ - 4 * b), sq_nonneg (r - 4 * (1 - α))]
      · rw [norm_zero]
        positivity
    have hg8 : Integrable (fun t : ℝ ↦ Real.exp (-(1 / 8 : ℝ) * t ^ 2)) volume :=
      integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 8)
    exact ((hg8.mul_prod hg8).const_mul (Real.exp (2 * b ^ 2 + 2 * (1 - α) ^ 2))).mono'
      hH_meas.aestronglyMeasurable (Eventually.of_forall hdom)
  rw [MeasureTheory.integral_integral_swap hH_int]
  have hinner_r : ∀ r : ℝ, (∫ w₀ : ℝ, H w₀ r) = (Ioi (0 : ℝ)).indicator
      (fun r ↦ (r * Real.exp (-r ^ 2 / 2 - α * r)) *
        ((Real.exp (b * r) - Real.exp (-(b * r))) / b)) r := by
    intro r
    by_cases hr : 0 < r
    · rw [Set.indicator_of_mem hr]
      have hH_ind : (fun w₀ : ℝ ↦ H w₀ r) =
          (Ioo (-r) r).indicator
            (fun w₀ ↦ Real.exp (b * w₀) * (r * Real.exp (-r ^ 2 / 2 - α * r))) := by
        ext w₀
        simp only [H, Set.indicator_apply, mem_Ioo, abs_lt]
      rw [hH_ind, integral_indicator measurableSet_Ioo, MeasureTheory.integral_mul_const,
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith : -r ≤ r)]
      have hftc : ∫ w₀ in (-r)..r, Real.exp (b * w₀) =
          (Real.exp (b * r) - Real.exp (-(b * r))) / b := by
        have hd : ∀ w₀ ∈ uIcc (-r) r,
            HasDerivAt (fun t : ℝ ↦ Real.exp (b * t) / b) (Real.exp (b * w₀)) w₀ := fun w₀ _ ↦ by
          have h1 := (((hasDerivAt_id w₀).const_mul b).exp).div_const b
          refine h1.congr_deriv ?_
          dsimp only [id]
          field_simp [hb_pos.ne']
        have hcont : Continuous (fun t : ℝ ↦ Real.exp (b * t)) := by fun_prop
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable (-r) r)]
        rw [show b * (-r) = -(b * r) by ring]
        ring
      rw [hftc, mul_comm]
    · rw [Set.indicator_of_notMem hr]
      have hH_zero : (fun w₀ : ℝ ↦ H w₀ r) = 0 := by
        ext w₀
        dsimp only [H, Pi.zero_apply]
        split_ifs with hlt
        · exact False.elim (hr ((abs_nonneg w₀).trans_lt hlt))
        · rfl
      simp [hH_zero]
  simp_rw [hinner_r, integral_indicator measurableSet_Ioi]
  have hsplit_eq : EqOn
      (fun r : ℝ ↦ r * Real.exp (-r ^ 2 / 2 - α * r) *
        ((Real.exp (b * r) - Real.exp (-(b * r))) / b))
      (fun r : ℝ ↦ b⁻¹ *
        (r * Real.exp (-r ^ 2 / 2 - Real.sqrt 2 * (Lam - M) * r) -
          r * Real.exp (-r ^ 2 / 2 - Real.sqrt 2 * (Lam + M) * r)))
      (Ioi 0) := by
    intro r _
    have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    have hLam2 : Real.sqrt 2 * Lam = α := by
      dsimp only [Lam, α]
      rw [Real.sqrt_mul zero_le_two (n : ℝ)]
      field_simp [hsq2]
    have hM2 : Real.sqrt 2 * M = b := mul_div_cancel₀ b hsq2
    have hsub_exp : Real.exp (-r ^ 2 / 2 - α * r) * Real.exp (b * r) =
        Real.exp (-r ^ 2 / 2 - Real.sqrt 2 * (Lam - M) * r) := by
      rw [← Real.exp_add]
      congr 1
      rw [mul_sub, hLam2, hM2]
      ring
    have hadd_exp : Real.exp (-r ^ 2 / 2 - α * r) * Real.exp (-(b * r)) =
        Real.exp (-r ^ 2 / 2 - Real.sqrt 2 * (Lam + M) * r) := by
      rw [← Real.exp_add]
      congr 1
      rw [mul_add, hLam2, hM2]
      ring
    calc
      r * Real.exp (-r ^ 2 / 2 - α * r) * ((Real.exp (b * r) - Real.exp (-(b * r))) / b)
          = b⁻¹ * (r * (Real.exp (-r ^ 2 / 2 - α * r) * Real.exp (b * r)) -
              r * (Real.exp (-r ^ 2 / 2 - α * r) * Real.exp (-(b * r)))) := by ring
      _ = b⁻¹ * (r * Real.exp (-r ^ 2 / 2 - Real.sqrt 2 * (Lam - M) * r) -
              r * Real.exp (-r ^ 2 / 2 - Real.sqrt 2 * (Lam + M) * r)) := by
          rw [hsub_exp, hadd_exp]
  rw [setIntegral_congr_fun measurableSet_Ioi hsplit_eq, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_sub (integrableOn_mul_exp_neg_half_sq_sub_Ioi (Lam - M))
      (integrableOn_mul_exp_neg_half_sq_sub_Ioi (Lam + M)),
    Real.integral_Ioi_mul_exp_neg_half_sq_sub (Lam - M),
    Real.integral_Ioi_mul_exp_neg_half_sq_sub (Lam + M)]
  have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hb_eq : b = Real.sqrt 2 * M := (mul_div_cancel₀ b hsq2).symm
  rw [hb_eq]
  field_simp [hsq2, hM_pos.ne']
  rw [Real.sq_sqrt zero_le_two]
  ring

/-! ### Proposition 3 (`\label{prop: Z_GL}`): Marginal likelihood `Z_GL` at `m = 3` -/

/-- **Proposition 3 (`\label{prop: Z_GL}`, `ỹ = 0` branch)**: under `IsWhitened Phi`, `n > 0`, and
`lam > 0`, when `whitenedResponse Phi y = 0`,
`marginalLikelihoodGL y Phi lam = C3 * (Λ^3 * ((2 * Λ^2 + 1) * erfcx Λ - (2 / √π) * Λ))`
for an explicit `λ`-independent constant `C3 > 0`, where `Λ = lam / √(2 * n)`. -/
theorem marginalLikelihoodGL_fin_three_zero_eq {n : ℕ} {Phi : Matrix (Fin n) (Fin 3) ℝ}
    (hPhi : IsWhitened Phi) (hn : 0 < n) (y : EuclideanSpace ℝ (Fin n))
    (hy : whitenedResponse Phi y = 0) {lam : ℝ} (hlam : 0 < lam) :
    let Lam := lam / Real.sqrt (2 * (n : ℝ))
    let C3 := (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.sqrt Real.pi *
      Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2)
    0 < C3 ∧
      marginalLikelihoodGL y Phi lam =
        C3 * (Lam ^ 3 * ((2 * Lam ^ 2 + 1) * Real.erfcx Lam - 2 / Real.sqrt Real.pi * Lam)) := by
  intro Lam C3
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hC3_pos : 0 < C3 := by dsimp only [C3]; positivity
  refine ⟨hC3_pos, ?_⟩
  obtain ⟨_, hprop2⟩ :=
    marginalLikelihoodGL_eq_const_mul_pow_mul_whitenedGLIntegral hPhi hn y hlam
  rw [hprop2, hy, norm_zero, zero_pow two_ne_zero, mul_zero, sub_zero,
    priorNormConst_groupLassoReg_three_one, whitenedGLIntegral_fin_three_zero_eq]
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hsqn_inv : (Real.sqrt (n : ℝ)) ^ (-(3 : ℕ) : ℝ) = ((Real.sqrt (n : ℝ)) ^ 3)⁻¹ := by
    rw [Real.rpow_neg hsqn_pos.le, Real.rpow_natCast]
  have hsq2n : Real.sqrt (2 * (n : ℝ)) = Real.sqrt 2 * Real.sqrt (n : ℝ) :=
    Real.sqrt_mul zero_le_two (n : ℝ)
  have hlam_eq : lam = Real.sqrt 2 * Real.sqrt (n : ℝ) * Lam := by
    dsimp only [Lam]
    rw [hsq2n]
    field_simp [hsq2_pos.ne', hsqn_pos.ne']
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  rw [hsqn_inv]
  conv_lhs =>
    rhs
    lhs
    rw [hlam_eq]
  dsimp only [C3, Lam]
  field_simp [hpi_ne, hsqn_pos.ne', hsq2_pos.ne']
  rw [show (Real.sqrt 2) ^ 4 = 4 by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt zero_le_two]; norm_num,
    hsq2n, mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt hn_pos.le]
  ring

/-- **Proposition 3 (`\label{prop: Z_GL}`, `ỹ ≠ 0` branch)**: under `IsWhitened Phi`, `n > 0`, and
`lam > 0`, when `whitenedResponse Phi y ≠ 0`,
`marginalLikelihoodGL y Phi lam = C3 * (Λ^3 * ((Λ + M) * erfcx (Λ + M) - (Λ - M) * erfcx (Λ - M)))`
for an explicit `λ`-independent constant `C3 > 0`, where `Λ = lam / √(2 * n)` and
`M = ‖whitenedResponse Phi y‖ / √2`. -/
theorem marginalLikelihoodGL_fin_three_ne_zero_eq {n : ℕ} {Phi : Matrix (Fin n) (Fin 3) ℝ}
    (hPhi : IsWhitened Phi) (hn : 0 < n) (y : EuclideanSpace ℝ (Fin n))
    (hy : whitenedResponse Phi y ≠ 0) {lam : ℝ} (hlam : 0 < lam) :
    let yTilde := whitenedResponse Phi y
    let Lam := lam / Real.sqrt (2 * (n : ℝ))
    let M := ‖yTilde‖ / Real.sqrt 2
    let C3 := (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.sqrt Real.pi *
      Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2) / (2 * M)
    0 < C3 ∧
      marginalLikelihoodGL y Phi lam =
        C3 * (Lam ^ 3 *
          ((Lam + M) * Real.erfcx (Lam + M) - (Lam - M) * Real.erfcx (Lam - M))) := by
  intro yTilde Lam M C3
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hy_pos : 0 < ‖yTilde‖ := norm_pos_iff.mpr hy
  have hM_pos : 0 < M := div_pos hy_pos (Real.sqrt_pos.mpr two_pos)
  have hC3_pos : 0 < C3 := by dsimp only [C3]; positivity
  refine ⟨hC3_pos, ?_⟩
  obtain ⟨_, hprop2⟩ :=
    marginalLikelihoodGL_eq_const_mul_pow_mul_whitenedGLIntegral hPhi hn y hlam
  rw [hprop2, priorNormConst_groupLassoReg_three_one, whitenedGLIntegral_fin_three_ne_zero_eq hy]
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hsqn_inv : (Real.sqrt (n : ℝ)) ^ (-(3 : ℕ) : ℝ) = ((Real.sqrt (n : ℝ)) ^ 3)⁻¹ := by
    rw [Real.rpow_neg hsqn_pos.le, Real.rpow_natCast]
  have hsq2n : Real.sqrt (2 * (n : ℝ)) = Real.sqrt 2 * Real.sqrt (n : ℝ) :=
    Real.sqrt_mul zero_le_two (n : ℝ)
  have hlam_eq : lam = Real.sqrt 2 * Real.sqrt (n : ℝ) * Lam := by
    dsimp only [Lam]
    rw [hsq2n]
    field_simp [hsq2_pos.ne', hsqn_pos.ne']
  have hexp_cancel :
      Real.exp (-((1 / 2 : ℝ) * ‖y‖ ^ 2 - (1 / 2 : ℝ) * ‖whitenedResponse Phi y‖ ^ 2)) *
        Real.exp (-(1 / 2 : ℝ) * ‖whitenedResponse Phi y‖ ^ 2) =
      Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  rw [hsqn_inv]
  conv_lhs =>
    rhs
    lhs
    rw [hlam_eq]
  dsimp only [C3, yTilde, M]
  set E := (Lam + ‖whitenedResponse Phi y‖ / Real.sqrt 2) *
      Real.erfcx (Lam + ‖whitenedResponse Phi y‖ / Real.sqrt 2) -
    (Lam - ‖whitenedResponse Phi y‖ / Real.sqrt 2) *
      Real.erfcx (Lam - ‖whitenedResponse Phi y‖ / Real.sqrt 2)
  have hmul :
      (2 * Real.pi) ^ (-(n : ℝ) / 2) *
          Real.exp (-((1 / 2 : ℝ) * ‖y‖ ^ 2 - (1 / 2 : ℝ) * ‖whitenedResponse Phi y‖ ^ 2)) *
          ((Real.sqrt (n : ℝ)) ^ 3)⁻¹ / (8 * Real.pi) *
          ((Real.sqrt 2 * Real.sqrt (n : ℝ) * Lam) ^ 3 *
            (Real.sqrt 2 * Real.pi * Real.sqrt Real.pi / (‖whitenedResponse Phi y‖ / Real.sqrt 2) *
              Real.exp (-(1 / 2 : ℝ) * ‖whitenedResponse Phi y‖ ^ 2) * E)) =
        (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.sqrt Real.pi *
          (Real.exp (-((1 / 2 : ℝ) * ‖y‖ ^ 2 - (1 / 2 : ℝ) * ‖whitenedResponse Phi y‖ ^ 2)) *
            Real.exp (-(1 / 2 : ℝ) * ‖whitenedResponse Phi y‖ ^ 2)) /
          (2 * (‖whitenedResponse Phi y‖ / Real.sqrt 2)) *
          (Lam ^ 3 * E) := by
    field_simp [hpi_ne, hsqn_pos.ne', hsq2_pos.ne', hy_pos.ne']
    rw [show (Real.sqrt 2) ^ 4 = 4 by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt zero_le_two]; norm_num]
    ring
  rw [hmul, hexp_cancel]

end Papers.arxiv_2501_11280

end
