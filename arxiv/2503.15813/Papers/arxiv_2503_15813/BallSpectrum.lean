module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Gao, Kui Wang, "An isoperimetric
   inequality for lower order Neumann eigenvalues in Gauss space", arXiv:2503.15813,
   https://arxiv.org/abs/2503.15813. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2503_15813/README.md.
-/

public import Papers.arxiv_2503_15813.BallRadialGap

import PaperLib.Analysis.ODE.WeightedRadialRobin.Shooting
import PaperLib.Analysis.Sobolev.SharpSobolev.SphereSpectral
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.Distributions.Uniform.Sphere.Moments

/-!
# Neumann Spectrum, Multiplicity $m$, and Eigenfunctions on Gaussian Balls

This module establishes the complete spectral identification for the first nonzero Neumann
eigenvalue and its $m$-dimensional eigenspace on the origin-centered Gaussian ball
$B_R = \mathrm{ball}(0, R) \subset \mathbb{R}^m$ ($1 \le m$, $0 < R$) under standard Lean axioms:

1. **Spherical-harmonic Poincaré lower bound**: decomposing smooth test functions on $B_R$ into
   spherical means ($\ell = 0$, controlled by `exists_second_radial_robin_gaussian_gap`) and
   mean-zero spherical remainders ($\ell \ge 1$, controlled by the round-sphere spectral gap `d`
   and `radialBallEig_mul_le_rayleigh`), together with smooth density up to the boundary, yields
   $\mu_1^{\mathrm{ODE}}(B_R) \le \mu_1(B_R)$.
2. **Multiplicity $m$, ODE identification, and radial variational characterization**:
   $$\mu_1(B_R) = \mu_2(B_R) = \cdots = \mu_m(B_R) = \mu_1^{\mathrm{ODE}}(B_R),$$
   together with the radial Rayleigh infimum characterization `(2.4)`.
3. **Explicit directional eigenfunctions**: for every nonzero $a \in \mathbb{R}^m$, the radial
   trial function $v_a(x) = g(\|x\|)\,\langle a, x \rangle / \|x\|$ is a weak Neumann eigenfunction
   on $B_R$ with eigenvalue $\mu_1(B_R) = \mu_1^{\mathrm{ODE}}(B_R)$.
4. **Section 2 PDE and radial profile properties on $B_R$**: strict anti-monotonicity
   $R \mapsto \mu_1(B_R)$ (Lemma 2.1), the strict lower bound $\mu_1(B_R) > 1$ (Lemma 2.2), and
   positivity of $g'$ and nonpositivity of $g'(r) - g(r)/r$ for arbitrary nonnegative nonzero
   solutions $g$ of `(2.2)` corresponding to $\mu_1(B_R)$ (Lemma 2.3).

## Main declarations

* `Papers.arxiv_2503_15813.radialBallEig_le_neumannEigenvalue_ball_one`:
  $\mu_1^{\mathrm{ODE}}(B_R) \le \mu_1(B_R)$.
* `Papers.arxiv_2503_15813.neumannEigenvalue_ball_one_eq_radialBallEig`,
  `Papers.arxiv_2503_15813.neumannEigenvalue_ball_one_eq_sInf_radial`:
  $\mu_1(B_R) = \mu_1^{\mathrm{ODE}}(B_R)$ and the radial Rayleigh infimum characterization `(2.4)`.
* `Papers.arxiv_2503_15813.neumannEigenvalue_ball_eq_radialBallEig`:
  $\mu_k(B_R) = \mu_1^{\mathrm{ODE}}(B_R)$ for every $1 \le k \le m$.
* `Papers.arxiv_2503_15813.exists_pos_mul_radialBallEigenfun_of_isWeightedRadialSol_ball`,
  `Papers.arxiv_2503_15813.deriv_pos_and_sub_div_nonpos_of_isWeightedRadialSol_ball`:
  one-dimensional proportionality and Lemma 2.3 (`(2.7)`–`(2.8)`) for arbitrary nonnegative nonzero
  radial solutions at $\mu_1(B_R)$.
* `Papers.arxiv_2503_15813.isNeumannEigenpair_trialGaussianH1_ball`,
  `Papers.arxiv_2503_15813.isNeumannEigenpair_neumannEigenvalue_trialGaussianH1_ball`:
  weak Neumann eigenpair property for every nonzero direction $a \in \mathbb{R}^m$.
* `Papers.arxiv_2503_15813.neumannEigenvalue_ball_strictAntiOn`,
  `Papers.arxiv_2503_15813.one_lt_neumannEigenvalue_ball`: Section 2 Lemmas 2.1 and 2.2 on $B_R$.

## Source correspondence

* `main.tex` (`arXiv:2503.15813`), Section 2:
  `(2.1)`–`(2.4)`, multiplicity $\mu_1(B_R) = \cdots = \mu_m(B_R)$, eigenfunctions
  $u_i(x) = g(r)\psi_i(\theta)$, Lemma 2.1, Lemma 2.2,
  and Lemma 2.3 (`\label{Lemma 2.3}`, `(2.7)`–`(2.8)`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Bornology Bundle Filter MeasureTheory Metric Module ODE ProbabilityTheory Set TauCeti
  TauCeti.Manifold TauCeti.Probability TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Interval Manifold NNReal
  Real Topology

namespace Papers.arxiv_2503_15813

/-! ### 1. Poincaré Lower Bound $\mu_1^{\mathrm{ODE}}(B_R) \le \mu_1(B_R)$ -/

section LowerBound

private lemma fderiv_apply_eq_inner_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (f : E → ℝ) (x v : E) :
    fderiv ℝ f x v = ⟪∇ f x, v⟫_ℝ := by
  rw [← toDual_gradient, InnerProductSpace.toDual_apply_apply]

private lemma hasDerivAt_comp_smul_testFunction {m : ℕ}
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin m))), ℝ))
    (u : EuclideanSpace ℝ (Fin m)) (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ φ (s • u)) ⟪∇ φ (r • u), u⟫_ℝ r := by
  have h1 := ((φ.contDiff.differentiable (by simp) (r • u)).hasFDerivAt.comp r
    ((hasDerivAt_id r).smul_const u).hasFDerivAt).hasDerivAt
  refine h1.congr_deriv ?_
  simp

private lemma derivWithin_Icc_eq_deriv {R : ℝ} (hR : 0 < R) {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    {r : ℝ} (hr : r ∈ Icc 0 R) :
    derivWithin g (Icc 0 R) r = deriv g r :=
  ((hg.differentiable one_ne_zero r).hasDerivAt.hasDerivWithinAt).derivWithin
    (uniqueDiffOn_Icc hR r hr)

private lemma lowerBound_ball_one_dim {R : ℝ} (hR : 0 < R)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 1))), ℝ))
    (hmean : ∫ x in ball (0 : EuclideanSpace ℝ (Fin 1)) R, φ x ∂gaussianMeasure 1 = 0) :
    radialBallEig 1 le_rfl hR *
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin 1)) R, φ x ^ 2 ∂gaussianMeasure 1 ≤
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin 1)) R, ‖∇ φ x‖ ^ 2 ∂gaussianMeasure 1 := by
  let u₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let Fe : ℝ → ℝ := fun r ↦ (φ (r • u₀) + φ (-(r • u₀))) / 2
  let Fo : ℝ → ℝ := fun r ↦ (φ (r • u₀) - φ (-(r • u₀))) / 2
  have hx_cases : ∀ x : EuclideanSpace ℝ (Fin 1), x = ‖x‖ • u₀ ∨ x = -(‖x‖ • u₀) := by
    intro x
    have hnorm : ‖x‖ = |x 0| := by
      rw [EuclideanSpace.norm_eq]
      simp [Finset.univ_unique, Real.sqrt_sq_eq_abs]
    rcases le_or_gt 0 (x 0) with hx0 | hx0
    · left; ext i; fin_cases i; simp [u₀, hnorm, abs_of_nonneg hx0]
    · right; ext i; fin_cases i; simp [u₀, hnorm, abs_of_neg hx0]
  have hFe_c1 : ContDiff ℝ 1 Fe := by
    have h1 : ContDiff ℝ 1 (fun r : ℝ ↦ φ (r • u₀)) :=
      (φ.contDiff.of_le (by simp)).comp (contDiff_id.smul contDiff_const)
    have h2 : ContDiff ℝ 1 (fun r : ℝ ↦ φ (-(r • u₀))) :=
      (φ.contDiff.of_le (by simp)).comp (contDiff_id.smul contDiff_const).neg
    exact (h1.add h2).div_const 2
  have hFo_c1 : ContDiff ℝ 1 Fo := by
    have h1 : ContDiff ℝ 1 (fun r : ℝ ↦ φ (r • u₀)) :=
      (φ.contDiff.of_le (by simp)).comp (contDiff_id.smul contDiff_const)
    have h2 : ContDiff ℝ 1 (fun r : ℝ ↦ φ (-(r • u₀))) :=
      (φ.contDiff.of_le (by simp)).comp (contDiff_id.smul contDiff_const).neg
    exact (h1.sub h2).div_const 2
  have hFo0 : Fo 0 = 0 := by dsimp only [Fo]; simp
  have hd_pos : ∀ r : ℝ, HasDerivAt (fun s : ℝ ↦ φ (s • u₀)) ⟪∇ φ (r • u₀), u₀⟫_ℝ r :=
    hasDerivAt_comp_smul_testFunction φ u₀
  have hd_neg : ∀ r : ℝ,
      HasDerivAt (fun s : ℝ ↦ φ (-(s • u₀))) (-⟪∇ φ (-(r • u₀)), u₀⟫_ℝ) r := by
    intro r
    have h1 := hasDerivAt_comp_smul_testFunction φ (-u₀) r
    have hrew : (fun s : ℝ ↦ φ (s • -u₀)) = fun s ↦ φ (-(s • u₀)) :=
      funext fun s ↦ by rw [smul_neg]
    rw [hrew, smul_neg, inner_neg_right] at h1
    exact h1
  have hdFe : ∀ r : ℝ,
      deriv Fe r = (⟪∇ φ (r • u₀), u₀⟫_ℝ - ⟪∇ φ (-(r • u₀)), u₀⟫_ℝ) / 2 := by
    intro r
    have h1 : HasDerivAt Fe ((⟪∇ φ (r • u₀), u₀⟫_ℝ + -⟪∇ φ (-(r • u₀)), u₀⟫_ℝ) / 2) r :=
      ((hd_pos r).add (hd_neg r)).div_const 2
    rw [h1.deriv]; ring
  have hdFo : ∀ r : ℝ,
      deriv Fo r = (⟪∇ φ (r • u₀), u₀⟫_ℝ + ⟪∇ φ (-(r • u₀)), u₀⟫_ℝ) / 2 := by
    intro r
    have h1 : HasDerivAt Fo ((⟪∇ φ (r • u₀), u₀⟫_ℝ - -⟪∇ φ (-(r • u₀)), u₀⟫_ℝ) / 2) r :=
      ((hd_pos r).sub (hd_neg r)).div_const 2
    rw [h1.deriv]; ring
  have hnorm_sq_1d : ∀ y : EuclideanSpace ℝ (Fin 1), ‖y‖ ^ 2 = ⟪y, u₀⟫_ℝ ^ 2 := by
    intro y
    rw [EuclideanSpace.norm_eq]
    simp [u₀, Finset.univ_unique, EuclideanSpace.inner_single_right, Real.sq_sqrt (sq_nonneg _)]
  have hneg_ball : (LinearIsometryEquiv.neg ℝ :
      EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1)) ⁻¹' ball 0 R = ball 0 R := by
    ext x; simp
  have hneg_int : ∀ g : EuclideanSpace ℝ (Fin 1) → ℝ,
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin 1)) R, g (-x) ∂gaussianMeasure 1 =
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin 1)) R, g x ∂gaussianMeasure 1 := fun g ↦
    setIntegral_gaussian_comp_linearIsometryEquiv
      (LinearIsometryEquiv.neg ℝ :
        EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1))
      measurableSet_ball hneg_ball g
  have hFe_pt : ∀ x : EuclideanSpace ℝ (Fin 1), (φ x + φ (-x)) / 2 = Fe ‖x‖ := by
    intro x
    rcases hx_cases x with hx | hx
    · conv_lhs => rw [hx]
    · conv_lhs => rw [hx]
      dsimp only [Fe]; rw [neg_neg, add_comm]
  have hsq_pt : ∀ x : EuclideanSpace ℝ (Fin 1),
      (φ x ^ 2 + φ (-x) ^ 2) / 2 = Fe ‖x‖ ^ 2 + Fo ‖x‖ ^ 2 := by
    intro x
    rcases hx_cases x with hx | hx
    · conv_lhs => rw [hx]
      dsimp only [Fe, Fo]; ring
    · conv_lhs => rw [hx]
      dsimp only [Fe, Fo]; simp only [neg_neg]; ring
  have hgrad_pt : ∀ x : EuclideanSpace ℝ (Fin 1),
      (‖∇ φ x‖ ^ 2 + ‖∇ φ (-x)‖ ^ 2) / 2 = deriv Fe ‖x‖ ^ 2 + deriv Fo ‖x‖ ^ 2 := by
    intro x
    rw [hnorm_sq_1d (∇ φ x), hnorm_sq_1d (∇ φ (-x)), hdFe ‖x‖, hdFo ‖x‖]
    rcases hx_cases x with hx | hx
    · conv_lhs => rw [hx]
      ring
    · conv_lhs => rw [hx]
      simp only [neg_neg]; ring
  have hFe_mean_ball :
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin 1)) R, Fe ‖x‖ ∂gaussianMeasure 1 = 0 := by
    have hcongr : (∫ x in ball (0 : EuclideanSpace ℝ (Fin 1)) R, Fe ‖x‖ ∂gaussianMeasure 1) =
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin 1)) R, (φ x + φ (-x)) / 2 ∂gaussianMeasure 1 :=
      setIntegral_congr_fun measurableSet_ball fun x _ ↦ (hFe_pt x).symm
    have hi1 : IntegrableOn φ (ball (0 : EuclideanSpace ℝ (Fin 1)) R) (gaussianMeasure 1) :=
      (φ.contDiff.continuous.continuousOn.integrableOn_compact
        (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
    have hi2 : IntegrableOn (fun x ↦ φ (-x))
        (ball (0 : EuclideanSpace ℝ (Fin 1)) R) (gaussianMeasure 1) :=
      ((φ.contDiff.continuous.comp continuous_neg).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
    rw [hcongr]
    simp_rw [div_eq_mul_inv]
    rw [integral_mul_const, integral_add hi1 hi2, hneg_int φ, hmean]
    ring
  have hFe_mean_1d : ∫ r in (0 : ℝ)..R, Fe r * r ^ (1 - 1) * Real.exp (-r ^ 2 / 2) = 0 := by
    have hrad := setIntegral_gaussian_ball_radial le_rfl hR hFe_c1.continuous.continuousOn
    rw [hFe_mean_ball] at hrad
    exact (mul_eq_zero.mp hrad.symm).resolve_left (polarSphereConst_pos le_rfl).ne'
  obtain ⟨τ₂, hμ_lt, hpic2⟩ := exists_second_radial_robin_gaussian_gap 1 le_rfl hR
  have hFe_ineq : radialBallEig 1 le_rfl hR *
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin 1)) R, Fe ‖x‖ ^ 2 ∂gaussianMeasure 1 ≤
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin 1)) R, deriv Fe ‖x‖ ^ 2 ∂gaussianMeasure 1 := by
    have hdFe_cont : Continuous (deriv Fe) := (contDiff_one_iff_deriv.1 hFe_c1).2
    rw [setIntegral_gaussian_ball_radial le_rfl hR (f := fun r ↦ Fe r ^ 2)
        (hFe_c1.continuous.continuousOn.pow 2),
      setIntegral_gaussian_ball_radial le_rfl hR (f := fun r ↦ deriv Fe r ^ 2)
        (hdFe_cont.continuousOn.pow 2),
      ← mul_assoc, mul_comm (radialBallEig 1 le_rfl hR), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (polarSphereConst_pos le_rfl).le
    have hnn : 0 ≤ ∫ r in (0 : ℝ)..R, Fe r ^ 2 * r ^ (1 - 1) * Real.exp (-r ^ 2 / 2) :=
      intervalIntegral.integral_nonneg hR.le fun r hr ↦
        mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg hr.1 _)) (Real.exp_pos _).le
    have h1 := hpic2 Fe hFe_c1.contDiffOn hFe_mean_1d
    have hcongr : (∫ r in (0 : ℝ)..R,
          derivWithin Fe (Icc 0 R) r ^ 2 * r ^ (1 - 1) * Real.exp (-r ^ 2 / 2)) =
        ∫ r in (0 : ℝ)..R, deriv Fe r ^ 2 * r ^ (1 - 1) * Real.exp (-r ^ 2 / 2) := by
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le hR.le] at hr
      rw [derivWithin_Icc_eq_deriv hR hFe_c1 hr]
    rw [hcongr] at h1
    exact (mul_le_mul_of_nonneg_right hμ_lt.le hnn).trans h1
  have hFo_ineq : radialBallEig 1 le_rfl hR *
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin 1)) R, Fo ‖x‖ ^ 2 ∂gaussianMeasure 1 ≤
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin 1)) R, deriv Fo ‖x‖ ^ 2 ∂gaussianMeasure 1 := by
    have hdFo_cont : Continuous (deriv Fo) := (contDiff_one_iff_deriv.1 hFo_c1).2
    rw [setIntegral_gaussian_ball_radial le_rfl hR (f := fun r ↦ Fo r ^ 2)
        (hFo_c1.continuous.continuousOn.pow 2),
      setIntegral_gaussian_ball_radial le_rfl hR (f := fun r ↦ deriv Fo r ^ 2)
        (hdFo_cont.continuousOn.pow 2),
      ← mul_assoc, mul_comm (radialBallEig 1 le_rfl hR), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (polarSphereConst_pos le_rfl).le
    have h1 := radialBallEig_mul_le_rayleigh 1 le_rfl hR hFo_c1.contDiffOn hFo0
    have hcongr : (∫ r in (0 : ℝ)..R,
          (derivWithin Fo (Icc 0 R) r ^ 2 + ((1 : ℕ) - 1 : ℝ) / r ^ 2 * Fo r ^ 2) *
            r ^ (1 - 1) * Real.exp (-r ^ 2 / 2)) =
        ∫ r in (0 : ℝ)..R, deriv Fo r ^ 2 * r ^ (1 - 1) * Real.exp (-r ^ 2 / 2) := by
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le hR.le] at hr
      rw [derivWithin_Icc_eq_deriv hR hFo_c1 hr]
      simp
    rwa [hcongr] at h1
  have hval_split : (∫ x in ball (0 : EuclideanSpace ℝ (Fin 1)) R, φ x ^ 2 ∂gaussianMeasure 1) =
      (∫ x in ball (0 : EuclideanSpace ℝ (Fin 1)) R, Fe ‖x‖ ^ 2 ∂gaussianMeasure 1) +
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin 1)) R, Fo ‖x‖ ^ 2 ∂gaussianMeasure 1 := by
    have hi1 : IntegrableOn (fun x ↦ φ x ^ 2)
        (ball (0 : EuclideanSpace ℝ (Fin 1)) R) (gaussianMeasure 1) :=
      ((φ.contDiff.continuous.continuousOn.pow 2).integrableOn_compact
        (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
    have hi2 : IntegrableOn (fun x ↦ φ (-x) ^ 2)
        (ball (0 : EuclideanSpace ℝ (Fin 1)) R) (gaussianMeasure 1) :=
      (((φ.contDiff.continuous.comp continuous_neg).continuousOn.pow 2).integrableOn_compact
        (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
    have hfe_i : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 1) ↦ Fe ‖x‖ ^ 2)
        (ball 0 R) (gaussianMeasure 1) :=
      (((hFe_c1.continuous.comp continuous_norm).continuousOn.pow 2).integrableOn_compact
        (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
    have hfo_i : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 1) ↦ Fo ‖x‖ ^ 2)
        (ball 0 R) (gaussianMeasure 1) :=
      (((hFo_c1.continuous.comp continuous_norm).continuousOn.pow 2).integrableOn_compact
        (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
    have hsum : (∫ x in ball (0 : EuclideanSpace ℝ (Fin 1)) R, (φ x ^ 2 + φ (-x) ^ 2) / 2
          ∂gaussianMeasure 1) =
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin 1)) R, (Fe ‖x‖ ^ 2 + Fo ‖x‖ ^ 2)
          ∂gaussianMeasure 1 :=
      setIntegral_congr_fun measurableSet_ball fun x _ ↦ hsq_pt x
    simp_rw [div_eq_mul_inv] at hsum
    rw [integral_mul_const, integral_add hi1 hi2, hneg_int (fun x ↦ φ x ^ 2),
      integral_add hfe_i hfo_i] at hsum
    linarith
  have hgrad_split :
      (∫ x in ball (0 : EuclideanSpace ℝ (Fin 1)) R, ‖∇ φ x‖ ^ 2 ∂gaussianMeasure 1) =
      (∫ x in ball (0 : EuclideanSpace ℝ (Fin 1)) R, deriv Fe ‖x‖ ^ 2 ∂gaussianMeasure 1) +
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin 1)) R, deriv Fo ‖x‖ ^ 2 ∂gaussianMeasure 1 := by
    have hdφ_cont : Continuous (∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ)) :=
      φ.contDiff.continuous_gradient (by simp)
    have hdFe_cont : Continuous (deriv Fe) := (contDiff_one_iff_deriv.1 hFe_c1).2
    have hdFo_cont : Continuous (deriv Fo) := (contDiff_one_iff_deriv.1 hFo_c1).2
    have hi1 : IntegrableOn (fun x ↦ ‖∇ φ x‖ ^ 2)
        (ball (0 : EuclideanSpace ℝ (Fin 1)) R) (gaussianMeasure 1) :=
      ((hdφ_cont.norm.continuousOn.pow 2).integrableOn_compact
        (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
    have hi2 : IntegrableOn (fun x ↦ ‖∇ φ (-x)‖ ^ 2)
        (ball (0 : EuclideanSpace ℝ (Fin 1)) R) (gaussianMeasure 1) :=
      (((hdφ_cont.comp continuous_neg).norm.continuousOn.pow 2).integrableOn_compact
        (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
    have hfe_i : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 1) ↦ deriv Fe ‖x‖ ^ 2)
        (ball 0 R) (gaussianMeasure 1) :=
      (((hdFe_cont.comp continuous_norm).continuousOn.pow 2).integrableOn_compact
        (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
    have hfo_i : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 1) ↦ deriv Fo ‖x‖ ^ 2)
        (ball 0 R) (gaussianMeasure 1) :=
      (((hdFo_cont.comp continuous_norm).continuousOn.pow 2).integrableOn_compact
        (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
    have hsum : (∫ x in ball (0 : EuclideanSpace ℝ (Fin 1)) R,
          (‖∇ φ x‖ ^ 2 + ‖∇ φ (-x)‖ ^ 2) / 2 ∂gaussianMeasure 1) =
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin 1)) R,
          (deriv Fe ‖x‖ ^ 2 + deriv Fo ‖x‖ ^ 2) ∂gaussianMeasure 1 :=
      setIntegral_congr_fun measurableSet_ball fun x _ ↦ hgrad_pt x
    simp_rw [div_eq_mul_inv] at hsum
    rw [integral_mul_const, integral_add hi1 hi2, hneg_int (fun x ↦ ‖∇ φ x‖ ^ 2),
      integral_add hfe_i hfo_i] at hsum
    linarith
  rw [hval_split, hgrad_split, mul_add]
  exact add_le_add hFe_ineq hFo_ineq

section HigherDim

open PaperLib.Analysis.Sobolev.SharpSobolev

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

private lemma integrable_sphere_of_continuous {d : ℕ}
    {f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ} (hf : Continuous f) :
    Integrable f (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private lemma integral_sub_mean_sq_sphere {d : ℕ}
    {f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ} (hf : Continuous f) :
    (∫ θ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        (f θ - ∫ η : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
          f η ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ^ 2
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) =
      (∫ θ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, f θ ^ 2
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) -
        (∫ η : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
          f η ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ^ 2 := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let μ := uniformSphereMeasure E
  let m₀ : ℝ := ∫ η : sphere (0 : E) 1, f η ∂μ
  have hi1 : Integrable (fun θ : sphere (0 : E) 1 ↦ f θ ^ 2) μ :=
    integrable_sphere_of_continuous (hf.pow 2)
  have hi2 : Integrable (fun θ : sphere (0 : E) 1 ↦ (2 * m₀) * f θ) μ :=
    (integrable_sphere_of_continuous hf).const_mul (2 * m₀)
  have hi12 : Integrable (fun θ : sphere (0 : E) 1 ↦ f θ ^ 2 - (2 * m₀) * f θ) μ :=
    integrable_sphere_of_continuous ((hf.pow 2).sub (continuous_const.mul hf))
  have hi3 : Integrable (fun _ : sphere (0 : E) 1 ↦ m₀ ^ 2) μ := integrable_const _
  have hexp : (∫ θ : sphere (0 : E) 1, (f θ - m₀) ^ 2 ∂μ) =
      ∫ θ : sphere (0 : E) 1, ((f θ ^ 2 - (2 * m₀) * f θ) + m₀ ^ 2) ∂μ :=
    integral_congr_ae (.of_forall fun _ ↦ by ring)
  rw [hexp, integral_add hi12 hi3, integral_sub hi1 hi2, integral_const_mul, integral_const,
    probReal_univ, one_smul]
  dsimp only [m₀]
  ring

private lemma setIntegral_gaussian_ball_sphere {d : ℕ} {R : ℝ} (hR : 0 < R)
    {h : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hh : ContinuousOn h (closedBall 0 R)) :
    ∫ x in ball (0 : EuclideanSpace ℝ (Fin (d + 1))) R, h x ∂gaussianMeasure (d + 1) =
      polarSphereConst (d + 1) * ∫ r in (0 : ℝ)..R,
        (∫ θ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
          h (r • (θ : EuclideanSpace ℝ (Fin (d + 1))))
          ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) *
        r ^ d * Real.exp (-r ^ 2 / 2) := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let c₁ : ℝ := (2 * Real.pi) ^ (-((d + 1 : ℕ) : ℝ) / 2)
  have hint_ball : IntegrableOn (fun x : E ↦ h x * gaussianDensityReal (d + 1) x)
      (ball 0 R) volume :=
    ((hh.mul (continuous_gaussianDensityReal (d + 1)).continuousOn).integrableOn_compact
      (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
  rw [gaussianMeasure_eq_withDensity, restrict_withDensity measurableSet_ball,
    integral_withDensity_eq_integral_toReal_smul
      (measurable_gaussianDensityReal (d + 1)).ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hcongr1 : (∫ x in ball (0 : E) R,
        (ENNReal.ofReal (gaussianDensityReal (d + 1) x)).toReal • h x) =
      ∫ x in ball (0 : E) R, h x * gaussianDensityReal (d + 1) x := by
    refine setIntegral_congr_fun measurableSet_ball fun x _ ↦ ?_
    rw [ENNReal.toReal_ofReal (gaussianDensityReal_pos (d + 1) x).le, smul_eq_mul, mul_comm]
  rw [hcongr1, setIntegral_ball_zero_eq_integral_Ioo hint_ball, finrank_euclideanSpace_fin]
  have hne : (volume : Measure E).toSphere Set.univ ≠ 0 :=
    Measure.measure_univ_ne_zero.2 (Measure.toSphere_ne_zero _)
  have hsph_pos : 0 < (volume : Measure E).toSphere.real Set.univ :=
    ENNReal.toReal_pos hne (measure_ne_top _ _)
  have hcongr2 : (∫ s in Ioo (0 : ℝ) R, s ^ (d + 1 - 1) •
        ∫ θ : sphere (0 : E) 1, h (s • (θ : E)) * gaussianDensityReal (d + 1) (s • (θ : E))
          ∂(volume : Measure E).toSphere) =
      ∫ s in Ioo (0 : ℝ) R, polarSphereConst (d + 1) *
        ((∫ θ : sphere (0 : E) 1, h (s • (θ : E)) ∂uniformSphereMeasure E) *
          s ^ d * Real.exp (-s ^ 2 / 2)) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hdens : ∀ θ : sphere (0 : E) 1,
        h (s • (θ : E)) * gaussianDensityReal (d + 1) (s • (θ : E)) =
          (c₁ * Real.exp (-s ^ 2 / 2)) * h (s • (θ : E)) := fun θ ↦ by
      rw [gaussianDensityReal_def, norm_smul, norm_eq_of_mem_sphere θ, mul_one,
        Real.norm_of_nonneg hs.1.le]
      dsimp only [c₁]
      ring
    simp_rw [hdens, integral_const_mul]
    have hne_real : ((volume : Measure E).toSphere Set.univ).toReal ≠ 0 := hsph_pos.ne'
    rw [uniformSphereMeasure_def, integral_smul_measure, smul_eq_mul, smul_eq_mul,
      ENNReal.toReal_inv, Nat.add_sub_cancel, polarSphereConst_def, Measure.real_def]
    dsimp only [c₁]
    field_simp [hne_real]
  rw [hcongr2, integral_const_mul, intervalIntegral.integral_of_le hR.le,
    integral_Ioc_eq_integral_Ioo]

private lemma norm_mgradient_sphere_slice_sq {d : ℕ}
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (d + 1)))), ℝ)) (r : ℝ)
    (θ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    ‖Manifold.mgradient (𝓡 d) (fun η : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
        φ (r • (η : EuclideanSpace ℝ (Fin (d + 1))))) θ‖ ^ 2 =
      r ^ 2 * (‖∇ φ (r • (θ : EuclideanSpace ℝ (Fin (d + 1))))‖ ^ 2 -
        ⟪∇ φ (r • (θ : EuclideanSpace ℝ (Fin (d + 1)))),
          (θ : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ ^ 2) := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let f : sphere (0 : E) 1 → ℝ := fun η ↦ φ (r • (η : E))
  set g : E := r • ∇ φ (r • (θ : E)) with hg_def
  have hdiff : ∀ v : TangentSpace (𝓡 d) θ,
      mvfderiv (𝓡 d) f θ v = ⟪g, mvfderiv (𝓡 d) ((↑) : sphere (0 : E) 1 → E) θ v⟫_ℝ := by
    intro v
    have hcomp : f = ((φ : E → ℝ) ∘ fun x : E ↦ r • x) ∘ ((↑) : sphere (0 : E) 1 → E) := rfl
    have h1 : DifferentiableAt ℝ ((φ : E → ℝ) ∘ fun x : E ↦ r • x) (θ : E) :=
      (φ.contDiff.differentiable (by simp) (r • (θ : E))).comp (θ : E)
        (differentiableAt_id.const_smul r)
    rw [hcomp, mvfderiv_comp_apply_of_differentiableAt h1
      ((contMDiff_coe_sphere (m := 1) θ).mdifferentiableAt one_ne_zero)]
    have hfd := ((φ.contDiff.differentiable (by simp) (r • (θ : E))).hasFDerivAt.comp (θ : E)
      ((hasFDerivAt_id (θ : E)).const_smul r)).fderiv
    rw [hfd, ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, fderiv_apply_eq_inner_gradient, hg_def,
      real_inner_smul_left, real_inner_smul_right]
  have hgrad : Manifold.mgradient (𝓡 d) f θ =
      Manifold.mgradient (𝓡 d) (fun η : sphere (0 : E) 1 ↦ inner ℝ g (η : E)) θ := by
    refine (Manifold.eq_mgradient_iff.2 fun v ↦ ?_).symm
    rw [Manifold.inner_mgradient, mvfderiv_inner_coe_sphere, ← hdiff v]
  rw [hgrad, norm_mgradient_inner_coe_sphere_sq g θ, hg_def, norm_smul, Real.norm_eq_abs,
    real_inner_smul_left, mul_pow, mul_pow, sq_abs]
  ring

private lemma sphere_poincare_smooth {d : ℕ} (hd : 0 < d)
    (u : C^∞⟮𝓡 d, sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1; ℝ⟯) :
    (d : ℝ) * ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        (u θ - ∫ η : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
          u η ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ^ 2
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))) ≤
      ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        ‖Manifold.mgradient (𝓡 d) u θ‖ ^ 2
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))) := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let μ := uniformSphereMeasure E
  let m₀ : ℝ := ∫ η : sphere (0 : E) 1, u η ∂μ
  have hspec := dirichletForm_ge_spectral_sum_add_tail hd (SobolevH1.ofSmooth u) 1
  simp only [Finset.sum_range_one] at hspec
  have hnorm_sq : ‖toLpProb (SobolevH1.ofSmooth u)‖ ^ 2 =
      ∫ θ : sphere (0 : E) 1, u θ ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, toLpProb_ofSmooth, ContinuousMap.inner_toLp]
    refine integral_congr_ae (.of_forall fun θ ↦ ?_)
    change u θ * starRingEnd ℝ (u θ) = u θ ^ 2
    rw [conj_trivial, sq]
  have hproj0 :
      ‖sphericalHarmonicProj d 0 (toLpProb (SobolevH1.ofSmooth u))‖ ^ 2 =
        m₀ ^ 2 := by
    rw [norm_sphericalHarmonicProj_zero_sq]
    congr 1
    exact integral_congr_ae (toLpProb_ofSmooth_ae_eq u)
  have hdir : SobolevH1.dirichletForm (SobolevH1.ofSmooth u) (SobolevH1.ofSmooth u) =
      roundSphereVolume d * ∫ θ : sphere (0 : E) 1, ‖Manifold.mgradient (𝓡 d) u θ‖ ^ 2 ∂μ := by
    rw [SobolevH1.dirichletForm_ofSmooth,
      riemannianVolume_sphere_eq_ofReal_roundSphereVolume_smul hd E, integral_smul_measure,
      ENNReal.toReal_ofReal (roundSphereVolume_pos d).le, smul_eq_mul]
    congr 1
    exact integral_congr_ae (.of_forall fun θ ↦ real_inner_self_eq_norm_sq _)
  have hvar := integral_sub_mean_sq_sphere u.contMDiff.continuous
  have hV : roundSphereVolume d ≠ 0 := (roundSphereVolume_pos d).ne'
  rw [hnorm_sq, hproj0, hdir, inv_mul_cancel_left₀ hV] at hspec
  simp only [Nat.cast_zero, zero_mul, Nat.cast_one, one_mul, zero_add] at hspec
  have hcoeff : ((1 : ℝ) + (d : ℝ) - 1) = (d : ℝ) := by ring
  rw [hcoeff] at hspec
  dsimp only [m₀, μ] at hspec
  rwa [← hvar] at hspec

private lemma lowerBound_ball_succ_dim {d : ℕ} (hd : 0 < d) {R : ℝ} (hR : 0 < R)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (d + 1)))), ℝ))
    (hmean : ∫ x in ball (0 : EuclideanSpace ℝ (Fin (d + 1))) R,
      φ x ∂gaussianMeasure (d + 1) = 0) :
    radialBallEig (d + 1) (by omega) hR *
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin (d + 1))) R, φ x ^ 2 ∂gaussianMeasure (d + 1) ≤
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin (d + 1))) R,
        ‖∇ φ x‖ ^ 2 ∂gaussianMeasure (d + 1) := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let μ := uniformSphereMeasure E
  let φbar : ℝ → ℝ := fun r ↦ ∫ θ : sphere (0 : E) 1, φ (r • (θ : E)) ∂μ
  let dφbar : ℝ → ℝ := fun r ↦ ∫ θ : sphere (0 : E) 1, ⟪∇ φ (r • (θ : E)), (θ : E)⟫_ℝ ∂μ
  have hdφ_cont : Continuous (∇ (φ : E → ℝ)) :=
    φ.contDiff.continuous_gradient (by simp)
  have hcont_g : Continuous (fun p : ℝ × sphere (0 : E) 1 ↦
      ⟪∇ φ (p.1 • (p.2 : E)), (p.2 : E)⟫_ℝ) :=
    Continuous.inner
      (hdφ_cont.comp (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)))
      (continuous_subtype_val.comp continuous_snd)
  have hφbar_deriv : ∀ r : ℝ, HasDerivAt φbar (dφbar r) r := by
    intro r
    have hK : IsCompact (Icc (r - 1) (r + 1) ×ˢ (univ : Set (sphere (0 : E) 1))) :=
      (isCompact_Icc (a := r - 1) (b := r + 1)).prod isCompact_univ
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont_g.continuousOn
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun s : ℝ ↦ fun θ : sphere (0 : E) 1 ↦ φ (s • (θ : E)))
      (F' := fun s : ℝ ↦ fun θ : sphere (0 : E) 1 ↦ ⟪∇ φ (s • (θ : E)), (θ : E)⟫_ℝ)
      (s := Ioo (r - 1) (r + 1))
      (Ioo_mem_nhds (by linarith : r - 1 < r) (by linarith : r < r + 1))
      (Eventually.of_forall fun s ↦
        (φ.contDiff.continuous.comp (continuous_subtype_val.const_smul s)).aestronglyMeasurable)
      (integrable_sphere_of_continuous
        (φ.contDiff.continuous.comp (continuous_subtype_val.const_smul r)))
      ((hcont_g.comp (Continuous.prodMk_right r)).aestronglyMeasurable)
      (ae_of_all _ fun θ s hs ↦ hC (s, θ) ⟨Ioo_subset_Icc_self hs, mem_univ θ⟩)
      (integrable_const C)
      (ae_of_all _ fun θ s _ ↦ hasDerivAt_comp_smul_testFunction φ (θ : E) s)).2
  have hdφbar_cont : Continuous dφbar := by
    refine continuous_iff_continuousAt.2 fun r ↦ ?_
    have hK : IsCompact (Icc (r - 1) (r + 1) ×ˢ (univ : Set (sphere (0 : E) 1))) :=
      (isCompact_Icc (a := r - 1) (b := r + 1)).prod isCompact_univ
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont_g.continuousOn
    refine continuousAt_of_dominated
      (F := fun s : ℝ ↦ fun θ : sphere (0 : E) 1 ↦ ⟪∇ φ (s • (θ : E)), (θ : E)⟫_ℝ)
      (Eventually.of_forall fun s ↦
        (hcont_g.comp (Continuous.prodMk_right s)).aestronglyMeasurable)
      (?_) (integrable_const C)
      (ae_of_all _ fun θ ↦
        (hcont_g.comp (Continuous.prodMk_left θ)).continuousAt)
    filter_upwards [Ioo_mem_nhds (by linarith : r - 1 < r) (by linarith : r < r + 1)] with s hs
    exact ae_of_all _ fun θ ↦ hC (s, θ) ⟨Ioo_subset_Icc_self hs, mem_univ θ⟩
  have hφbar_c1 : ContDiff ℝ 1 φbar :=
    contDiff_one_iff_deriv.2 ⟨fun r ↦ (hφbar_deriv r).differentiableAt,
      by convert hdφbar_cont using 1; ext r; exact (hφbar_deriv r).deriv⟩
  have hφbar_orth :
      ∫ r in (0 : ℝ)..R, φbar r * r ^ ((d + 1) - 1) * Real.exp (-r ^ 2 / 2) = 0 := by
    have hrad := setIntegral_gaussian_ball_sphere (d := d) hR φ.contDiff.continuous.continuousOn
    rw [hmean] at hrad
    have h0 := (mul_eq_zero.mp hrad.symm).resolve_left (polarSphereConst_pos (by omega)).ne'
    simpa [Nat.add_sub_cancel] using h0
  obtain ⟨τ₂, hμ_lt, hpic2⟩ := exists_second_radial_robin_gaussian_gap (d + 1) (by omega) hR
  have hφbar_ineq : radialBallEig (d + 1) (by omega) hR *
      ∫ r in (0 : ℝ)..R, φbar r ^ 2 * r ^ d * Real.exp (-r ^ 2 / 2) ≤
      ∫ r in (0 : ℝ)..R, dφbar r ^ 2 * r ^ d * Real.exp (-r ^ 2 / 2) := by
    have hnn : 0 ≤ ∫ r in (0 : ℝ)..R, φbar r ^ 2 * r ^ d * Real.exp (-r ^ 2 / 2) :=
      intervalIntegral.integral_nonneg hR.le fun r hr ↦
        mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg hr.1 _)) (Real.exp_pos _).le
    have h1 := hpic2 φbar hφbar_c1.contDiffOn (by simpa [Nat.add_sub_cancel] using hφbar_orth)
    have hcongr : (∫ r in (0 : ℝ)..R,
          derivWithin φbar (Icc 0 R) r ^ 2 * r ^ ((d + 1) - 1) * Real.exp (-r ^ 2 / 2)) =
        ∫ r in (0 : ℝ)..R, dφbar r ^ 2 * r ^ d * Real.exp (-r ^ 2 / 2) := by
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le hR.le] at hr
      rw [derivWithin_Icc_eq_deriv hR hφbar_c1 hr, (hφbar_deriv r).deriv, Nat.add_sub_cancel]
    rw [hcongr] at h1
    simp only [Nat.add_sub_cancel] at h1
    exact (mul_le_mul_of_nonneg_right hμ_lt.le hnn).trans h1
  let w : sphere (0 : E) 1 → ℝ → ℝ := fun θ r ↦ φ (r • (θ : E)) - φbar r
  have hw_c1 : ∀ θ : sphere (0 : E) 1, ContDiff ℝ 1 (w θ) := fun θ ↦
    ((φ.contDiff.of_le (by simp)).comp (contDiff_id.smul contDiff_const)).sub hφbar_c1
  have hw0 : ∀ θ : sphere (0 : E) 1, w θ 0 = 0 := fun θ ↦ by
    dsimp only [w, φbar]
    simp [integral_const]
  have hdw : ∀ θ : sphere (0 : E) 1, ∀ r : ℝ,
      deriv (w θ) r = ⟪∇ φ (r • (θ : E)), (θ : E)⟫_ℝ - dφbar r := fun θ r ↦
    ((hasDerivAt_comp_smul_testFunction φ (θ : E) r).sub (hφbar_deriv r)).deriv
  have hw_ray : ∀ θ : sphere (0 : E) 1,
      radialBallEig (d + 1) (by omega) hR *
        ∫ r in (0 : ℝ)..R, w θ r ^ 2 * r ^ d * Real.exp (-r ^ 2 / 2) ≤
      ∫ r in (0 : ℝ)..R,
        ((⟪∇ φ (r • (θ : E)), (θ : E)⟫_ℝ - dφbar r) ^ 2 + (d : ℝ) / r ^ 2 * w θ r ^ 2) *
          r ^ d * Real.exp (-r ^ 2 / 2) := by
    intro θ
    have h1 := radialBallEig_mul_le_rayleigh (d + 1) (by omega) hR (hw_c1 θ).contDiffOn (hw0 θ)
    have hcoeff : (((d + 1 : ℕ) : ℝ) - 1) = (d : ℝ) := by push_cast; ring
    have hcongr : (∫ r in (0 : ℝ)..R,
          (derivWithin (w θ) (Icc 0 R) r ^ 2 +
            (((d + 1 : ℕ) : ℝ) - 1) / r ^ 2 * w θ r ^ 2) *
            r ^ ((d + 1) - 1) * Real.exp (-r ^ 2 / 2)) =
        ∫ r in (0 : ℝ)..R,
          ((⟪∇ φ (r • (θ : E)), (θ : E)⟫_ℝ - dφbar r) ^ 2 + (d : ℝ) / r ^ 2 * w θ r ^ 2) *
            r ^ d * Real.exp (-r ^ 2 / 2) := by
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le hR.le] at hr
      rw [derivWithin_Icc_eq_deriv hR (hw_c1 θ) hr, hdw θ r, hcoeff, Nat.add_sub_cancel]
    rw [hcongr] at h1
    simpa only [Nat.add_sub_cancel] using h1
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn
    hdφ_cont.continuousOn
  have hw_lip : ∀ θ : sphere (0 : E) 1, ∀ r ∈ Ioc (0 : ℝ) R, |w θ r| ≤ 2 * |M₁| * r := by
    intro θ r hr
    have hbd : ∀ s ∈ Icc (0 : ℝ) r, ‖deriv (w θ) s‖ ≤ 2 * |M₁| := by
      intro s hs
      rw [hdw θ s, Real.norm_eq_abs]
      have hpt : ∀ η : sphere (0 : E) 1, |⟪∇ φ (s • (η : E)), (η : E)⟫_ℝ| ≤ |M₁| := by
        intro η
        have hmem : s • (η : E) ∈ closedBall (0 : E) R := by
          rw [mem_closedBall_zero_iff, norm_smul, norm_eq_of_mem_sphere η, mul_one,
            Real.norm_of_nonneg hs.1]
          exact hs.2.trans hr.2
        calc
          |⟪∇ φ (s • (η : E)), (η : E)⟫_ℝ| ≤ ‖∇ φ (s • (η : E))‖ * ‖(η : E)‖ :=
            abs_real_inner_le_norm _ _
          _ = ‖∇ φ (s • (η : E))‖ := by rw [norm_eq_of_mem_sphere η, mul_one]
          _ ≤ |M₁| := (hM₁ _ hmem).trans (le_abs_self M₁)
      have hdφ_bd : |dφbar s| ≤ |M₁| := by
        dsimp only [dφbar]
        calc
          |∫ η : sphere (0 : E) 1, ⟪∇ φ (s • (η : E)), (η : E)⟫_ℝ ∂μ|
            ≤ ∫ η : sphere (0 : E) 1, |⟪∇ φ (s • (η : E)), (η : E)⟫_ℝ| ∂μ :=
              abs_integral_le_integral_abs
          _ ≤ ∫ _ : sphere (0 : E) 1, |M₁| ∂μ :=
              integral_mono_ae (integrable_sphere_of_continuous (Continuous.abs (Continuous.inner
                (hdφ_cont.comp (continuous_subtype_val.const_smul s))
                continuous_subtype_val))) (integrable_const _) (ae_of_all _ hpt)
          _ = |M₁| := by rw [integral_const, probReal_univ, one_smul]
      calc
        |⟪∇ φ (s • (θ : E)), (θ : E)⟫_ℝ - dφbar s|
          ≤ |⟪∇ φ (s • (θ : E)), (θ : E)⟫_ℝ| + |dφbar s| := abs_sub _ _
        _ ≤ |M₁| + |M₁| := add_le_add (hpt θ) hdφ_bd
        _ = 2 * |M₁| := by ring
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := w θ) (f' := deriv (w θ))
      (fun s _ ↦ ((hw_c1 θ).differentiable one_ne_zero s).hasDerivAt.hasDerivWithinAt)
      hbd (convex_Icc 0 r) ⟨le_rfl, hr.1.le⟩ ⟨hr.1.le, le_rfl⟩
    rw [hw0 θ, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_of_nonneg hr.1.le] at hmvt
    exact hmvt
  have hprod_eq : ((volume.restrict (uIoc (0 : ℝ) R)).prod μ) =
      (volume.prod μ).restrict (uIoc (0 : ℝ) R ×ˢ univ) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hprod_meas_finite : IsFiniteMeasure ((volume.restrict (uIoc (0 : ℝ) R)).prod μ) := by
    have : Fact (volume (uIoc (0 : ℝ) R) < ⊤) :=
      ⟨by rw [uIoc_of_le hR.le]; exact measure_Ioc_lt_top⟩
    infer_instance
  have hK0 : IsCompact (Icc (0 : ℝ) R ×ˢ (univ : Set (sphere (0 : E) 1))) :=
    (isCompact_Icc (a := 0) (b := R)).prod isCompact_univ
  have hcont_w_sq : Continuous (fun p : ℝ × sphere (0 : E) 1 ↦
      w p.2 p.1 ^ 2 * p.1 ^ d * Real.exp (-p.1 ^ 2 / 2)) :=
    ((((φ.contDiff.continuous.comp
      (continuous_fst.smul (continuous_subtype_val.comp continuous_snd))).sub
      (hφbar_c1.continuous.comp continuous_fst)).pow 2).mul
      (continuous_pow d |>.comp continuous_fst)).mul
      (Real.continuous_exp.comp ((continuous_fst.pow 2).neg.div_const 2))
  have hint_w_sq : Integrable (Function.uncurry fun r : ℝ ↦ fun θ : sphere (0 : E) 1 ↦
      w θ r ^ 2 * r ^ d * Real.exp (-r ^ 2 / 2))
      ((volume.restrict (uIoc (0 : ℝ) R)).prod μ) := by
    obtain ⟨B₁, hB₁⟩ := hK0.exists_bound_of_continuousOn hcont_w_sq.continuousOn
    refine Integrable.of_bound hcont_w_sq.aestronglyMeasurable B₁ ?_
    rw [hprod_eq, ae_restrict_iff' (measurableSet_uIoc.prod MeasurableSet.univ)]
    refine ae_of_all _ fun p hp ↦ ?_
    rw [uIoc_of_le hR.le] at hp
    exact hB₁ p ⟨Ioc_subset_Icc_self hp.1, hp.2⟩
  have hint_rhs : Integrable (Function.uncurry fun r : ℝ ↦ fun θ : sphere (0 : E) 1 ↦
      ((⟪∇ φ (r • (θ : E)), (θ : E)⟫_ℝ - dφbar r) ^ 2 + (d : ℝ) / r ^ 2 * w θ r ^ 2) *
        r ^ d * Real.exp (-r ^ 2 / 2)) ((volume.restrict (uIoc (0 : ℝ) R)).prod μ) := by
    have hmeas1 : Continuous (fun p : ℝ × sphere (0 : E) 1 ↦
        (⟪∇ φ (p.1 • (p.2 : E)), (p.2 : E)⟫_ℝ - dφbar p.1) ^ 2 *
          p.1 ^ d * Real.exp (-p.1 ^ 2 / 2)) :=
      (((hcont_g.sub (hdφbar_cont.comp continuous_fst)).pow 2).mul
        (continuous_pow d |>.comp continuous_fst)).mul
        (Real.continuous_exp.comp ((continuous_fst.pow 2).neg.div_const 2))
    have hmeas2 : AEStronglyMeasurable (fun p : ℝ × sphere (0 : E) 1 ↦
        ((d : ℝ) / p.1 ^ 2 * w p.2 p.1 ^ 2) * p.1 ^ d * Real.exp (-p.1 ^ 2 / 2))
        ((volume.restrict (uIoc (0 : ℝ) R)).prod μ) := by
      have hrew : (fun p : ℝ × sphere (0 : E) 1 ↦
          ((d : ℝ) / p.1 ^ 2 * w p.2 p.1 ^ 2) * p.1 ^ d * Real.exp (-p.1 ^ 2 / 2)) =
          fun p ↦ ((d : ℝ) / p.1 ^ 2) * (w p.2 p.1 ^ 2 * p.1 ^ d * Real.exp (-p.1 ^ 2 / 2)) :=
        funext fun _ ↦ by ring
      rw [hrew]
      exact ((measurable_const.div (measurable_fst.pow_const 2)).aestronglyMeasurable).mul
        hcont_w_sq.aestronglyMeasurable
    obtain ⟨B₂, hB₂⟩ := hK0.exists_bound_of_continuousOn hmeas1.continuousOn
    let B₃ : ℝ := (d : ℝ) * (2 * |M₁|) ^ 2 * R ^ d
    have hsum_eq : (Function.uncurry fun r : ℝ ↦ fun θ : sphere (0 : E) 1 ↦
        ((⟪∇ φ (r • (θ : E)), (θ : E)⟫_ℝ - dφbar r) ^ 2 + (d : ℝ) / r ^ 2 * w θ r ^ 2) *
          r ^ d * Real.exp (-r ^ 2 / 2)) =
        fun p : ℝ × sphere (0 : E) 1 ↦
          ((⟪∇ φ (p.1 • (p.2 : E)), (p.2 : E)⟫_ℝ - dφbar p.1) ^ 2 *
            p.1 ^ d * Real.exp (-p.1 ^ 2 / 2)) +
          (((d : ℝ) / p.1 ^ 2 * w p.2 p.1 ^ 2) * p.1 ^ d * Real.exp (-p.1 ^ 2 / 2)) :=
      funext fun p ↦ by dsimp only [Function.uncurry]; ring
    rw [hsum_eq]
    refine (Integrable.of_bound hmeas1.aestronglyMeasurable B₂ ?_).add
      (Integrable.of_bound hmeas2 B₃ ?_)
    · rw [hprod_eq, ae_restrict_iff' (measurableSet_uIoc.prod MeasurableSet.univ)]
      refine ae_of_all _ fun p hp ↦ ?_
      rw [uIoc_of_le hR.le] at hp
      exact hB₂ p ⟨Ioc_subset_Icc_self hp.1, hp.2⟩
    · rw [hprod_eq, ae_restrict_iff' (measurableSet_uIoc.prod MeasurableSet.univ)]
      refine ae_of_all _ fun p hp ↦ ?_
      rw [uIoc_of_le hR.le] at hp
      have hr0 : p.1 ≠ 0 := hp.1.1.ne'
      have hlip := hw_lip p.2 p.1 hp.1
      have hsq : w p.2 p.1 ^ 2 ≤ (2 * |M₁|) ^ 2 * p.1 ^ 2 := by
        have h1 : |w p.2 p.1| ^ 2 ≤ (2 * |M₁| * p.1) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hlip 2
        rw [sq_abs] at h1
        linarith [show (2 * |M₁| * p.1) ^ 2 = (2 * |M₁|) ^ 2 * p.1 ^ 2 by ring]
      have hdiv : (d : ℝ) / p.1 ^ 2 * w p.2 p.1 ^ 2 ≤ (d : ℝ) * (2 * |M₁|) ^ 2 := by
        calc
          (d : ℝ) / p.1 ^ 2 * w p.2 p.1 ^ 2
            ≤ (d : ℝ) / p.1 ^ 2 * ((2 * |M₁|) ^ 2 * p.1 ^ 2) :=
              mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = (d : ℝ) * (2 * |M₁|) ^ 2 := by field_simp [hr0]
      have hp1 : 0 ≤ p.1 := hp.1.1.le
      have hpow : p.1 ^ d ≤ R ^ d := pow_le_pow_left₀ hp1 hp.1.2 d
      have hexp : Real.exp (-p.1 ^ 2 / 2) ≤ 1 :=
        Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg p.1])
      have hnn_lhs : 0 ≤ ((d : ℝ) / p.1 ^ 2 * w p.2 p.1 ^ 2) * p.1 ^ d *
          Real.exp (-p.1 ^ 2 / 2) :=
        mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg d) (sq_nonneg _))
          (sq_nonneg _)) (pow_nonneg hp1 d)) (Real.exp_pos _).le
      rw [Real.norm_of_nonneg hnn_lhs]
      calc
        ((d : ℝ) / p.1 ^ 2 * w p.2 p.1 ^ 2) * p.1 ^ d * Real.exp (-p.1 ^ 2 / 2)
          ≤ ((d : ℝ) * (2 * |M₁|) ^ 2 * R ^ d) * 1 :=
            mul_le_mul (mul_le_mul hdiv hpow (pow_nonneg hp1 d) (by positivity))
              hexp (Real.exp_pos _).le (by positivity)
        _ = B₃ := by dsimp only [B₃]; ring
  have hw_ray_int : radialBallEig (d + 1) (by omega) hR *
      ∫ r in (0 : ℝ)..R,
        (∫ θ : sphere (0 : E) 1, w θ r ^ 2 ∂μ) * r ^ d * Real.exp (-r ^ 2 / 2) ≤
      ∫ r in (0 : ℝ)..R,
        (∫ θ : sphere (0 : E) 1,
          ((⟪∇ φ (r • (θ : E)), (θ : E)⟫_ℝ - dφbar r) ^ 2 + (d : ℝ) / r ^ 2 * w θ r ^ 2) ∂μ) *
        r ^ d * Real.exp (-r ^ 2 / 2) := by
    have hiL : Integrable (fun θ : sphere (0 : E) 1 ↦
        ∫ r in (0 : ℝ)..R, w θ r ^ 2 * r ^ d * Real.exp (-r ^ 2 / 2)) μ := by
      have h1 := hint_w_sq.integral_prod_right
      refine h1.congr (ae_of_all _ fun θ ↦ ?_)
      dsimp only
      rw [intervalIntegral.integral_of_le hR.le, uIoc_of_le hR.le]
      rfl
    have hiR : Integrable (fun θ : sphere (0 : E) 1 ↦
        ∫ r in (0 : ℝ)..R,
          ((⟪∇ φ (r • (θ : E)), (θ : E)⟫_ℝ - dφbar r) ^ 2 + (d : ℝ) / r ^ 2 * w θ r ^ 2) *
            r ^ d * Real.exp (-r ^ 2 / 2)) μ := by
      have h1 := hint_rhs.integral_prod_right
      refine h1.congr (ae_of_all _ fun θ ↦ ?_)
      dsimp only
      rw [intervalIntegral.integral_of_le hR.le, uIoc_of_le hR.le]
      rfl
    have hsph_int := integral_mono_ae
      (hiL.const_mul (radialBallEig (d + 1) (by omega) hR)) hiR (ae_of_all _ hw_ray)
    rw [integral_const_mul, ← MeasureTheory.intervalIntegral_integral_swap hint_w_sq,
      ← MeasureTheory.intervalIntegral_integral_swap hint_rhs] at hsph_int
    have hcongrL : (∫ r in (0 : ℝ)..R,
          ∫ θ : sphere (0 : E) 1, w θ r ^ 2 * r ^ d * Real.exp (-r ^ 2 / 2) ∂μ) =
        ∫ r in (0 : ℝ)..R,
          (∫ θ : sphere (0 : E) 1, w θ r ^ 2 ∂μ) * r ^ d * Real.exp (-r ^ 2 / 2) := by
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      rw [integral_mul_const, integral_mul_const]
    have hcongrR : (∫ r in (0 : ℝ)..R,
          ∫ θ : sphere (0 : E) 1,
            ((⟪∇ φ (r • (θ : E)), (θ : E)⟫_ℝ - dφbar r) ^ 2 + (d : ℝ) / r ^ 2 * w θ r ^ 2) *
              r ^ d * Real.exp (-r ^ 2 / 2) ∂μ) =
        ∫ r in (0 : ℝ)..R,
          (∫ θ : sphere (0 : E) 1,
            ((⟪∇ φ (r • (θ : E)), (θ : E)⟫_ℝ - dφbar r) ^ 2 + (d : ℝ) / r ^ 2 * w θ r ^ 2) ∂μ) *
          r ^ d * Real.exp (-r ^ 2 / 2) := by
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      rw [integral_mul_const, integral_mul_const]
    rwa [hcongrL, hcongrR] at hsph_int
  have hslice_ineq : ∀ r ∈ Ioo (0 : ℝ) R,
      (∫ θ : sphere (0 : E) 1,
        ((⟪∇ φ (r • (θ : E)), (θ : E)⟫_ℝ - dφbar r) ^ 2 + (d : ℝ) / r ^ 2 * w θ r ^ 2) ∂μ) +
      dφbar r ^ 2 ≤
        ∫ θ : sphere (0 : E) 1, ‖∇ φ (r • (θ : E))‖ ^ 2 ∂μ := by
    intro r hr
    let ur : C^∞⟮𝓡 d, sphere (0 : E) 1; ℝ⟯ :=
      ⟨fun θ : sphere (0 : E) 1 ↦ φ (r • (θ : E)),
        (φ.contDiff.comp (contDiff_id.const_smul r)).comp_contMDiff
          (contMDiff_coe_sphere (m := ∞))⟩
    have hsp := sphere_poincare_smooth hd ur
    have hsp_rew : (d : ℝ) * ∫ θ : sphere (0 : E) 1, w θ r ^ 2 ∂μ ≤
        r ^ 2 * ∫ θ : sphere (0 : E) 1,
          (‖∇ φ (r • (θ : E))‖ ^ 2 - ⟪∇ φ (r • (θ : E)), (θ : E)⟫_ℝ ^ 2) ∂μ := by
      have hcongr : (∫ θ : sphere (0 : E) 1,
            ‖Manifold.mgradient (𝓡 d) ur θ‖ ^ 2 ∂μ) =
          r ^ 2 * ∫ θ : sphere (0 : E) 1,
            (‖∇ φ (r • (θ : E))‖ ^ 2 - ⟪∇ φ (r • (θ : E)), (θ : E)⟫_ℝ ^ 2) ∂μ := by
        rw [← integral_const_mul]
        exact integral_congr_ae (.of_forall fun θ ↦ norm_mgradient_sphere_slice_sq φ r θ)
      rwa [← hcongr]
    have htan : (d : ℝ) / r ^ 2 * ∫ θ : sphere (0 : E) 1, w θ r ^ 2 ∂μ ≤
        ∫ θ : sphere (0 : E) 1,
          (‖∇ φ (r • (θ : E))‖ ^ 2 - ⟪∇ φ (r • (θ : E)), (θ : E)⟫_ℝ ^ 2) ∂μ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hr.1), mul_comm _ (r ^ 2)]
      exact hsp_rew
    have hcrad : Continuous (fun θ : sphere (0 : E) 1 ↦ ⟪∇ φ (r • (θ : E)), (θ : E)⟫_ℝ) :=
      Continuous.inner (hdφ_cont.comp (continuous_subtype_val.const_smul r))
        continuous_subtype_val
    have hrad_var : (∫ θ : sphere (0 : E) 1,
          (⟪∇ φ (r • (θ : E)), (θ : E)⟫_ℝ - dφbar r) ^ 2 ∂μ) + dφbar r ^ 2 =
        ∫ θ : sphere (0 : E) 1, ⟪∇ φ (r • (θ : E)), (θ : E)⟫_ℝ ^ 2 ∂μ := by
      have h := integral_sub_mean_sq_sphere hcrad
      dsimp only [dφbar, μ] at h ⊢
      linarith
    have hi_rsub : Integrable (fun θ : sphere (0 : E) 1 ↦
        (⟪∇ φ (r • (θ : E)), (θ : E)⟫_ℝ - dφbar r) ^ 2) μ :=
      integrable_sphere_of_continuous ((hcrad.sub continuous_const).pow 2)
    have hc_phi_r : Continuous (fun θ : sphere (0 : E) 1 ↦ φ (r • (θ : E))) :=
      φ.contDiff.continuous.comp (continuous_subtype_val.const_smul r)
    have hi_w : Integrable (fun θ : sphere (0 : E) 1 ↦ w θ r ^ 2) μ :=
      integrable_sphere_of_continuous ((hc_phi_r.sub continuous_const).pow 2)
    have hi_g1 : Integrable (fun θ : sphere (0 : E) 1 ↦ ‖∇ φ (r • (θ : E))‖ ^ 2) μ :=
      integrable_sphere_of_continuous
        (show Continuous (fun θ : sphere (0 : E) 1 ↦ ‖∇ φ (r • (θ : E))‖ ^ 2) from
          (hdφ_cont.comp (continuous_subtype_val.const_smul r)).norm.pow 2)
    have hi_rad1 : Integrable (fun θ : sphere (0 : E) 1 ↦ ⟪∇ φ (r • (θ : E)), (θ : E)⟫_ℝ ^ 2) μ :=
      integrable_sphere_of_continuous (hcrad.pow 2)
    rw [integral_add hi_rsub (hi_w.const_mul _), integral_const_mul]
    rw [integral_sub hi_g1 hi_rad1] at htan
    linarith
  have hval_slice : ∀ r : ℝ,
      (∫ θ : sphere (0 : E) 1, w θ r ^ 2 ∂μ) + φbar r ^ 2 =
        ∫ θ : sphere (0 : E) 1, φ (r • (θ : E)) ^ 2 ∂μ := by
    intro r
    have hc_phi_r : Continuous (fun θ : sphere (0 : E) 1 ↦ φ (r • (θ : E))) :=
      φ.contDiff.continuous.comp (continuous_subtype_val.const_smul r)
    have h := integral_sub_mean_sq_sphere hc_phi_r
    dsimp only [w, φbar, μ, E] at h ⊢
    linarith
  rw [setIntegral_gaussian_ball_sphere (d := d) hR
      (h := fun x ↦ φ x ^ 2) (φ.contDiff.continuous.continuousOn.pow 2),
    setIntegral_gaussian_ball_sphere (d := d) hR
      (h := fun x ↦ ‖∇ φ x‖ ^ 2) (hdφ_cont.norm.continuousOn.pow 2),
    ← mul_assoc, mul_comm (radialBallEig (d + 1) (by omega) hR), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (polarSphereConst_pos (by omega)).le
  have hi_w_r : IntervalIntegrable (fun r : ℝ ↦
      (∫ θ : sphere (0 : E) 1, w θ r ^ 2 ∂μ) * r ^ d * Real.exp (-r ^ 2 / 2)) volume 0 R := by
    rw [intervalIntegrable_iff]
    refine hint_w_sq.integral_prod_left.congr (ae_of_all _ fun r ↦ ?_)
    dsimp only [Function.uncurry]
    rw [integral_mul_const, integral_mul_const]
  have hi_b_r : IntervalIntegrable (fun r : ℝ ↦
      φbar r ^ 2 * r ^ d * Real.exp (-r ^ 2 / 2)) volume 0 R := by
    have hc : Continuous (fun r : ℝ ↦ φbar r ^ 2 * r ^ d * Real.exp (-r ^ 2 / 2)) :=
      (((hφbar_c1.continuous.pow 2).mul (continuous_pow d)).mul
        (Real.continuous_exp.comp ((continuous_pow 2).neg.div_const 2)))
    exact hc.continuousOn.intervalIntegrable_of_Icc hR.le
  have hL_split : (∫ r in (0 : ℝ)..R,
        (∫ θ : sphere (0 : E) 1, φ (r • (θ : E)) ^ 2 ∂μ) * r ^ d * Real.exp (-r ^ 2 / 2)) =
      (∫ r in (0 : ℝ)..R,
        (∫ θ : sphere (0 : E) 1, w θ r ^ 2 ∂μ) * r ^ d * Real.exp (-r ^ 2 / 2)) +
        ∫ r in (0 : ℝ)..R, φbar r ^ 2 * r ^ d * Real.exp (-r ^ 2 / 2) := by
    rw [← intervalIntegral.integral_add hi_w_r hi_b_r]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    rw [← add_mul, ← add_mul, hval_slice r]
  have hR_bound : (∫ r in (0 : ℝ)..R,
        (∫ θ : sphere (0 : E) 1,
          ((⟪∇ φ (r • (θ : E)), (θ : E)⟫_ℝ - dφbar r) ^ 2 + (d : ℝ) / r ^ 2 * w θ r ^ 2) ∂μ) *
        r ^ d * Real.exp (-r ^ 2 / 2)) +
      (∫ r in (0 : ℝ)..R, dφbar r ^ 2 * r ^ d * Real.exp (-r ^ 2 / 2)) ≤
      ∫ r in (0 : ℝ)..R,
        (∫ θ : sphere (0 : E) 1, ‖∇ φ (r • (θ : E))‖ ^ 2 ∂μ) * r ^ d * Real.exp (-r ^ 2 / 2) := by
    have hi_1 : IntervalIntegrable (fun r : ℝ ↦
        (∫ θ : sphere (0 : E) 1,
          ((⟪∇ φ (r • (θ : E)), (θ : E)⟫_ℝ - dφbar r) ^ 2 + (d : ℝ) / r ^ 2 * w θ r ^ 2) ∂μ) *
        r ^ d * Real.exp (-r ^ 2 / 2)) volume 0 R := by
      rw [intervalIntegrable_iff]
      refine hint_rhs.integral_prod_left.congr (ae_of_all _ fun r ↦ ?_)
      dsimp only [Function.uncurry]
      rw [integral_mul_const, integral_mul_const]
    have hi_2 : IntervalIntegrable (fun r : ℝ ↦
        dφbar r ^ 2 * r ^ d * Real.exp (-r ^ 2 / 2)) volume 0 R := by
      have hc : Continuous (fun r : ℝ ↦ dφbar r ^ 2 * r ^ d * Real.exp (-r ^ 2 / 2)) :=
        (((hdφbar_cont.pow 2).mul (continuous_pow d)).mul
          (Real.continuous_exp.comp ((continuous_pow 2).neg.div_const 2)))
      exact hc.continuousOn.intervalIntegrable_of_Icc hR.le
    have hcont_g_norm : Continuous (fun r : ℝ ↦
        ∫ θ : sphere (0 : E) 1, ‖∇ φ (r • (θ : E))‖ ^ 2 ∂μ) := by
      have hc : Continuous (fun p : ℝ × sphere (0 : E) 1 ↦
          ‖∇ φ (p.1 • (p.2 : E))‖ ^ 2) :=
        (hdφ_cont.comp
          (continuous_fst.smul (continuous_subtype_val.comp continuous_snd))).norm.pow 2
      refine continuous_iff_continuousAt.2 fun r ↦ ?_
      have hKr : IsCompact (Icc (r - 1) (r + 1) ×ˢ (univ : Set (sphere (0 : E) 1))) :=
        (isCompact_Icc (a := r - 1) (b := r + 1)).prod isCompact_univ
      obtain ⟨C, hC⟩ := hKr.exists_bound_of_continuousOn hc.continuousOn
      refine continuousAt_of_dominated
        (F := fun s : ℝ ↦ fun θ : sphere (0 : E) 1 ↦ ‖∇ φ (s • (θ : E))‖ ^ 2)
        (Eventually.of_forall fun s ↦
          (hc.comp (Continuous.prodMk_right s)).aestronglyMeasurable)
        (?_) (integrable_const C)
        (ae_of_all _ fun θ ↦
          (hc.comp (Continuous.prodMk_left θ)).continuousAt)
      filter_upwards [Ioo_mem_nhds (by linarith : r - 1 < r) (by linarith : r < r + 1)] with s hs
      exact ae_of_all _ fun θ ↦ hC (s, θ) ⟨Ioo_subset_Icc_self hs, mem_univ θ⟩
    have hi_3 : IntervalIntegrable (fun r : ℝ ↦
        (∫ θ : sphere (0 : E) 1, ‖∇ φ (r • (θ : E))‖ ^ 2 ∂μ) * r ^ d * Real.exp (-r ^ 2 / 2))
        volume 0 R := by
      have hc : Continuous (fun r : ℝ ↦
          (∫ θ : sphere (0 : E) 1, ‖∇ φ (r • (θ : E))‖ ^ 2 ∂μ) *
            r ^ d * Real.exp (-r ^ 2 / 2)) :=
        ((hcont_g_norm.mul (continuous_pow d)).mul
          (Real.continuous_exp.comp ((continuous_pow 2).neg.div_const 2)))
      exact hc.continuousOn.intervalIntegrable_of_Icc hR.le
    rw [← intervalIntegral.integral_add hi_1 hi_2]
    refine intervalIntegral.integral_mono_on_of_le_Ioo hR.le (hi_1.add hi_2) hi_3 fun r hr ↦ ?_
    rw [← add_mul, ← add_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hslice_ineq r hr) (pow_nonneg hr.1.le d))
      (Real.exp_pos _).le
  rw [hL_split, mul_add]
  exact (add_le_add hw_ray_int hφbar_ineq).trans hR_bound

end HigherDim

private lemma lowerBound_ball_testFunction {m : ℕ} (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin m))), ℝ))
    (hmean : ∫ x in ball (0 : EuclideanSpace ℝ (Fin m)) R, φ x ∂gaussianMeasure m = 0) :
    radialBallEig m hm hR *
        ‖GaussianH1.value (restrictTestFunction m ⟨ball 0 R, isOpen_ball⟩ φ)‖ ^ 2 ≤
      ‖GaussianH1.gradient (restrictTestFunction m ⟨ball 0 R, isOpen_ball⟩ φ)‖ ^ 2 := by
  let B : Opens (EuclideanSpace ℝ (Fin m)) := ⟨ball 0 R, isOpen_ball⟩
  have hval : ‖GaussianH1.value (restrictTestFunction m B φ)‖ ^ 2 =
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin m)) R, φ x ^ 2 ∂gaussianMeasure m := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [value_restrictTestFunction_ae B φ] with x hx
    rw [hx, Real.norm_eq_abs, sq_abs]
  have hgrad : ‖GaussianH1.gradient (restrictTestFunction m B φ)‖ ^ 2 =
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin m)) R, ‖∇ φ x‖ ^ 2 ∂gaussianMeasure m := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [gradient_restrictTestFunction_ae B φ] with x hx
    rw [hx]
  rw [hval, hgrad]
  rcases m with _ | d
  · omega
  · rcases eq_or_lt_of_le (Nat.zero_le d) with rfl | hd
    · exact lowerBound_ball_one_dim hR φ hmean
    · exact lowerBound_ball_succ_dim hd hR φ hmean

private lemma restrictTestFunction_sub {m : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin m)))
    (φ ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin m))), ℝ)) :
    restrictTestFunction m Ω (φ - ψ) =
      restrictTestFunction m Ω φ - restrictTestFunction m Ω ψ := by
  apply GaussianH1.ext_value
  apply Lp.ext
  have hsub : GaussianH1.value (restrictTestFunction m Ω φ - restrictTestFunction m Ω ψ) =
      GaussianH1.value (restrictTestFunction m Ω φ) -
        GaussianH1.value (restrictTestFunction m Ω ψ) := by
    rw [← GaussianH1.valueL_apply, map_sub, GaussianH1.valueL_apply, GaussianH1.valueL_apply]
  rw [hsub]
  filter_upwards [value_restrictTestFunction_ae Ω (φ - ψ),
    Lp.coeFn_sub (GaussianH1.value (restrictTestFunction m Ω φ))
      (GaussianH1.value (restrictTestFunction m Ω ψ)),
    value_restrictTestFunction_ae Ω φ,
    value_restrictTestFunction_ae Ω ψ] with x h1 h2 h3 h4
  exact h1.trans (by rw [h2, Pi.sub_apply, h3, h4]; rfl)

private lemma restrictTestFunction_smul {m : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin m)))
    (c : ℝ) (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin m))), ℝ)) :
    restrictTestFunction m Ω (c • φ) = c • restrictTestFunction m Ω φ := by
  apply GaussianH1.ext_value
  apply Lp.ext
  have hsmul : GaussianH1.value (c • restrictTestFunction m Ω φ) =
      c • GaussianH1.value (restrictTestFunction m Ω φ) := by
    rw [← GaussianH1.valueL_apply, map_smul, GaussianH1.valueL_apply]
  rw [hsmul]
  filter_upwards [value_restrictTestFunction_ae Ω (c • φ),
    Lp.coeFn_smul c (GaussianH1.value (restrictTestFunction m Ω φ)),
    value_restrictTestFunction_ae Ω φ] with x h1 h2 h3
  exact h1.trans (by rw [h2, Pi.smul_apply, h3]; rfl)

/-- **Poincaré lower bound on the Gaussian ball**:
$\mu_1^{\mathrm{ODE}}(B_R) \le \mu_1(B_R)$. -/
theorem radialBallEig_le_neumannEigenvalue_ball_one {m : ℕ} (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R) :
    radialBallEig m hm hR ≤
      neumannEigenvalue m ⟨ball (0 : EuclideanSpace ℝ (Fin m)) R, isOpen_ball⟩ 1 := by
  let B : Opens (EuclideanSpace ℝ (Fin m)) := ⟨ball 0 R, isOpen_ball⟩
  have hne : (B : Set (EuclideanSpace ℝ (Fin m))).Nonempty := ⟨0, mem_ball_self hR⟩
  have hconn : IsPreconnected (B : Set (EuclideanSpace ℝ (Fin m))) :=
    (convex_ball (0 : EuclideanSpace ℝ (Fin m)) R).isPreconnected
  have hK : IsCompactOperator (GaussianH1.valueL m B) :=
    isCompactOperator_valueL_of_isBounded hm B (isLipschitzDomain_ball hm 0 hR) isBounded_ball
  rw [neumannEigenvalue_one_eq_sInf_meanZero hm hne hconn hK]
  refine le_csInf ?_ ?_
  · let v := trialGaussianH1 m hm hR B (EuclideanSpace.single ⟨0, hm⟩ 1)
    have hpos := trial_ball_energy_and_norm_pos hm hR ⟨0, hm⟩
    refine ⟨neumannRayleigh m B v, v, ?_, ?_, rfl⟩
    · intro hv0
      have hv_val : GaussianH1.value v = 0 := by
        simpa [← GaussianH1.valueL_apply] using congrArg (GaussianH1.valueL m B) hv0
      rw [hv_val, norm_zero, zero_pow two_ne_zero] at hpos
      exact hpos.1.ne' rfl
    · exact inner_value_trial_const_one_eq_zero hm hR ⟨0, hm⟩
  · rintro _ ⟨u, hu_ne, hu_orth, rfl⟩
    have hu_val_pos : 0 < ‖GaussianH1.value u‖ ^ 2 :=
      sq_pos_of_ne_zero (norm_ne_zero_iff.2 fun h0 ↦
        hu_ne (GaussianH1.ext_value (h0.trans (map_zero (GaussianH1.valueL m B)).symm)))
    rw [neumannRayleigh_def, le_div_iff₀ hu_val_pos]
    have hdense := denseRange_restrictTestFunction_of_isBounded hm B
      (isLipschitzDomain_ball hm 0 hR) isBounded_ball
    obtain ⟨yseq, hy_mem, hy_lim⟩ := mem_closure_iff_seq_limit.1 (hdense u)
    choose seq hseq_eq using hy_mem
    have hseq : Tendsto (fun n ↦ restrictTestFunction m B (seq n)) atTop (𝓝 u) :=
      hy_lim.congr fun n ↦ (hseq_eq n).symm
    let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)) := ⟨R, R + 1, hR, lt_add_one R⟩
    let ψ₁ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin m))), ℝ) :=
      ⟨χ, χ.contDiff, χ.hasCompactSupport, subset_univ _⟩
    have hψ₁_eq : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin m)) R, ψ₁ x = 1 :=
      fun x hx ↦ χ.one_of_mem_closedBall (ball_subset_closedBall hx)
    let c₀ : ℝ := (gaussianMeasure m (ball (0 : EuclideanSpace ℝ (Fin m)) R)).toReal
    have hc₀_pos : 0 < c₀ := gaussianMeasure_restrict_pos_of_nonempty hne
    have hψ₁_int : ∫ x in ball (0 : EuclideanSpace ℝ (Fin m)) R, ψ₁ x ∂gaussianMeasure m = c₀ := by
      have hcongr : (∫ x in ball (0 : EuclideanSpace ℝ (Fin m)) R, ψ₁ x ∂gaussianMeasure m) =
          ∫ _ in ball (0 : EuclideanSpace ℝ (Fin m)) R, (1 : ℝ) ∂gaussianMeasure m :=
        setIntegral_congr_fun measurableSet_ball hψ₁_eq
      rw [hcongr, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
    let coeff : ℕ → ℝ := fun n ↦
      (∫ x in ball (0 : EuclideanSpace ℝ (Fin m)) R, seq n x ∂gaussianMeasure m) / c₀
    have hcoeff_lim : Tendsto coeff atTop (𝓝 0) := by
      have hinner_lim : Tendsto (fun n ↦
          ⟪GaussianH1.value (restrictTestFunction m B (seq n)),
            GaussianH1.value (GaussianH1.const (1 : ℝ))⟫_ℝ) atTop
          (𝓝 ⟪GaussianH1.value u,
            GaussianH1.value (GaussianH1.const (1 : ℝ))⟫_ℝ) :=
        (((GaussianH1.valueL m B).continuous.tendsto u).comp hseq).inner tendsto_const_nhds
      rw [hu_orth] at hinner_lim
      have heq : ∀ n : ℕ,
          ⟪GaussianH1.value (restrictTestFunction m B (seq n)),
            GaussianH1.value (GaussianH1.const (1 : ℝ))⟫_ℝ =
            ∫ x in ball (0 : EuclideanSpace ℝ (Fin m)) R, seq n x ∂gaussianMeasure m := by
        intro n
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [value_restrictTestFunction_ae B (seq n),
          Lp.coeFn_const 2 ((gaussianMeasure m).restrict (B : Set _)) (1 : ℝ)] with x hx1 hx2
        rw [hx1, GaussianH1.value_const, hx2, Function.const_apply, RCLike.inner_apply,
          conj_trivial, one_mul]
      simp_rw [heq] at hinner_lim
      simpa [coeff, zero_div] using hinner_lim.div_const c₀
    let φseq : ℕ → 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin m))), ℝ) :=
      fun n ↦ seq n - coeff n • ψ₁
    have hφseq_mean : ∀ n : ℕ,
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin m)) R, φseq n x ∂gaussianMeasure m = 0 := by
      intro n
      have hi1 : IntegrableOn (seq n)
          (ball (0 : EuclideanSpace ℝ (Fin m)) R) (gaussianMeasure m) :=
        ((seq n).contDiff.continuous.continuousOn.integrableOn_compact
          (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
      have hi2 : IntegrableOn (fun x ↦ coeff n * ψ₁ x)
          (ball (0 : EuclideanSpace ℝ (Fin m)) R) (gaussianMeasure m) :=
        ((ψ₁.contDiff.continuous.continuousOn.integrableOn_compact
          (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall).const_mul (coeff n)
      have hcongr : (∫ x in ball (0 : EuclideanSpace ℝ (Fin m)) R, φseq n x ∂gaussianMeasure m) =
          ∫ x in ball (0 : EuclideanSpace ℝ (Fin m)) R,
            (seq n x - coeff n * ψ₁ x) ∂gaussianMeasure m :=
        setIntegral_congr_fun measurableSet_ball fun _ _ ↦ rfl
      rw [hcongr, integral_sub hi1 hi2, integral_const_mul, hψ₁_int]
      dsimp only [coeff]
      exact sub_eq_zero.2 (div_mul_cancel₀ _ hc₀_pos.ne').symm
    have hφseq_lim : Tendsto (fun n ↦ restrictTestFunction m B (φseq n)) atTop (𝓝 u) := by
      have hrew : (fun n ↦ restrictTestFunction m B (φseq n)) =
          fun n ↦ restrictTestFunction m B (seq n) - coeff n • restrictTestFunction m B ψ₁ :=
        funext fun n ↦ by
          dsimp only [φseq]
          rw [restrictTestFunction_sub, restrictTestFunction_smul]
      rw [hrew]
      simpa using hseq.sub (hcoeff_lim.smul_const (restrictTestFunction m B ψ₁))
    have hval_lim : Tendsto (fun n ↦
        radialBallEig m hm hR *
          ‖GaussianH1.value (restrictTestFunction m B (φseq n))‖ ^ 2) atTop
        (𝓝 (radialBallEig m hm hR * ‖GaussianH1.value u‖ ^ 2)) :=
      (((GaussianH1.valueL m B).continuous.tendsto u |>.comp hφseq_lim).norm.pow 2).const_mul _
    have hgrad_lim : Tendsto (fun n ↦
        ‖GaussianH1.gradient (restrictTestFunction m B (φseq n))‖ ^ 2) atTop
        (𝓝 (‖GaussianH1.gradient u‖ ^ 2)) :=
      ((GaussianH1.gradientL m B).continuous.tendsto u |>.comp hφseq_lim).norm.pow 2
    exact le_of_tendsto_of_tendsto hval_lim hgrad_lim
      (Eventually.of_forall fun n ↦ lowerBound_ball_testFunction hm hR (φseq n) (hφseq_mean n))

end LowerBound

/-! ### 2. Main Spectral Identification and Section 2 Properties on $B_R$ -/

section SpectralIdentification

/-- **Multiplicity $m$ of the first nonzero Neumann eigenvalue on $B_R$**:
for every $1 \le k \le m$, $\mu_k(B_R) = \mu_1^{\mathrm{ODE}}(B_R)$. -/
theorem neumannEigenvalue_ball_eq_radialBallEig {m : ℕ} (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R)
    {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    neumannEigenvalue m ⟨ball (0 : EuclideanSpace ℝ (Fin m)) R, isOpen_ball⟩ k =
      radialBallEig m hm hR := by
  let B : Opens (EuclideanSpace ℝ (Fin m)) := ⟨ball 0 R, isOpen_ball⟩
  have hne : (B : Set (EuclideanSpace ℝ (Fin m))).Nonempty := ⟨0, mem_ball_self hR⟩
  have hK : IsCompactOperator (GaussianH1.valueL m B) :=
    isCompactOperator_valueL_of_isBounded hm B (isLipschitzDomain_ball hm 0 hR) isBounded_ball
  exact le_antisymm
    ((neumannEigenvalue_mono hm hne hK hkm).trans
      (neumannEigenvalue_ball_le_radialBallEig m hm hR))
    ((radialBallEig_le_neumannEigenvalue_ball_one hm hR).trans
      (neumannEigenvalue_mono hm hne hK hk1))

/-- **Exact identification of $\mu_1(B_R)$**:
$\mu_1(B_R) = \mu_1^{\mathrm{ODE}}(B_R)$. -/
theorem neumannEigenvalue_ball_one_eq_radialBallEig {m : ℕ} (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R) :
    neumannEigenvalue m ⟨ball (0 : EuclideanSpace ℝ (Fin m)) R, isOpen_ball⟩ 1 =
      radialBallEig m hm hR :=
  neumannEigenvalue_ball_eq_radialBallEig hm hR le_rfl hm

/-- Variational infimum characterization of the first nonzero Neumann eigenvalue $\mu_1(B_R)$
over nontrivial $C^1([0, R])$ radial profiles satisfying $\varphi(0) = 0$ and
$\varphi'(R) = 0$. -/
theorem neumannEigenvalue_ball_one_eq_sInf_radial {m : ℕ} (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R) :
    neumannEigenvalue m ⟨ball (0 : EuclideanSpace ℝ (Fin m)) R, isOpen_ball⟩ 1 =
      sInf {q : ℝ | ∃ φ : ℝ → ℝ, ContDiffOn ℝ 1 φ (Icc 0 R) ∧
        φ 0 = 0 ∧ derivWithin φ (Icc 0 R) R = 0 ∧ (∃ r ∈ Icc 0 R, φ r ≠ 0) ∧
        q = (∫ r in (0 : ℝ)..R, (derivWithin φ (Icc 0 R) r ^ 2 +
              (m - 1 : ℝ) / r ^ 2 * φ r ^ 2) * r ^ (m - 1) * Real.exp (-r ^ 2 / 2)) /
            ∫ r in (0 : ℝ)..R, φ r ^ 2 * r ^ (m - 1) * Real.exp (-r ^ 2 / 2)} := by
  rw [neumannEigenvalue_ball_one_eq_radialBallEig hm hR]
  exact radialBallEig_eq_sInf_rayleigh m hm hR

/-- One-dimensional simplicity of radial solutions at $\mu_1(B_R)$: every nonnegative nonzero
solution $g$ on $[0, R]$ of the radial Ornstein–Uhlenbeck differential equation for $\mu_1(B_R)$
vanishing at $r = 0$ is a strictly positive scalar multiple of `radialBallEigenfun m hm hR`. -/
theorem exists_pos_mul_radialBallEigenfun_of_isWeightedRadialSol_ball {m : ℕ} (hm : 1 ≤ m)
    {R : ℝ} (hR : 0 < R) {g : ℝ → ℝ}
    (hg : IsWeightedRadialSol m 1 gaussianWeight
      (neumannEigenvalue m ⟨ball (0 : EuclideanSpace ℝ (Fin m)) R, isOpen_ball⟩ 1) R g)
    (hg0 : g 0 = 0) (hg_nn : ∀ r ∈ Icc 0 R, 0 ≤ g r) (hg_ne : ∃ r ∈ Icc 0 R, g r ≠ 0) :
    ∃ c > 0, ∀ r ∈ Icc 0 R, g r = c * radialBallEigenfun m hm hR r := by
  have hg' : IsWeightedRadialSol m 1 gaussianWeight (radialBallEig m hm hR) R g := by
    rwa [neumannEigenvalue_ball_one_eq_radialBallEig hm hR] at hg
  have hmul : ∀ r ∈ Icc 0 R, g r = deriv g 0 * radialBallEigenfun m hm hR r :=
    eq_mul_weightedRadialShoot_one m hm hR (contDiffOn_gaussianWeight R) hg' hg0
  have hc_ne : deriv g 0 ≠ 0 := by
    intro hc0
    obtain ⟨r₀, hr₀, hgr₀⟩ := hg_ne
    apply hgr₀
    rw [hmul r₀ hr₀, hc0, zero_mul]
  have hc_pos : 0 < deriv g 0 := by
    by_contra! hle
    have hc_neg : deriv g 0 < 0 := lt_of_le_of_ne hle hc_ne
    have hR_mem : R ∈ Icc 0 R := ⟨hR.le, le_rfl⟩
    have hgR_nn : 0 ≤ g R := hg_nn R hR_mem
    have hgR_neg : g R < 0 := by
      rw [hmul R hR_mem]
      exact mul_neg_of_neg_of_pos hc_neg (radialBallEigenfun_pos m hm hR R ⟨hR, le_rfl⟩)
    linarith
  exact ⟨deriv g 0, hc_pos, hmul⟩

/-- Monotonicity and secant-slope bound for radial eigenfunctions on $B_R$: every nonnegative
nonzero solution $g$ on $[0, R]$ of the radial Ornstein–Uhlenbeck differential equation at
$\mu_1(B_R)$ vanishing at $r = 0$ satisfies $g'(r) > 0$ for all $r \in (0, R)$ and
$g'(r) - g(r)/r \le 0$ for all $r \in (0, R]$. -/
theorem deriv_pos_and_sub_div_nonpos_of_isWeightedRadialSol_ball {m : ℕ} (hm : 1 ≤ m)
    {R : ℝ} (hR : 0 < R) {g : ℝ → ℝ}
    (hg : IsWeightedRadialSol m 1 gaussianWeight
      (neumannEigenvalue m ⟨ball (0 : EuclideanSpace ℝ (Fin m)) R, isOpen_ball⟩ 1) R g)
    (hg0 : g 0 = 0) (hg_nn : ∀ r ∈ Icc 0 R, 0 ≤ g r) (hg_ne : ∃ r ∈ Icc 0 R, g r ≠ 0) :
    (∀ r ∈ Ioo 0 R, 0 < deriv g r) ∧ (∀ r ∈ Ioc 0 R, deriv g r - g r / r ≤ 0) := by
  obtain ⟨c, hc_pos, hgc⟩ :=
    exists_pos_mul_radialBallEigenfun_of_isWeightedRadialSol_ball hm hR hg hg0 hg_nn hg_ne
  let g₀ := radialBallEigenfun m hm hR
  have hderiv_eq : ∀ r ∈ Icc 0 R, deriv g r = c * deriv g₀ r := by
    intro r hr
    have h1 : deriv g r = derivWithin g (Icc 0 R) r :=
      (hg.derivWithin_eq_deriv hR hr).symm
    have h2 : derivWithin g (Icc 0 R) r = derivWithin (fun s ↦ c * g₀ s) (Icc 0 R) r :=
      derivWithin_congr (fun s hs ↦ hgc s hs) (hgc r hr)
    have h3 : derivWithin (fun s ↦ c * g₀ s) (Icc 0 R) r = deriv (fun s ↦ c * g₀ s) r :=
      ((isWeightedRadialSol_radialBallEigenfun m hm hR).const_mul c).derivWithin_eq_deriv hR hr
    have h4 : deriv (fun s ↦ c * g₀ s) r = c * deriv g₀ r :=
      deriv_const_mul c ((contDiff_one_radialBallEigenfun m hm hR).differentiable (by norm_num) r)
    exact ((h1.trans h2).trans h3).trans h4
  refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · rw [hderiv_eq r ⟨hr.1.le, hr.2.le⟩]
    exact mul_pos hc_pos (deriv_radialBallEigenfun_pos m hm hR ⟨hr.1.le, hr.2⟩)
  · have hr_mem : r ∈ Icc 0 R := ⟨hr.1.le, hr.2⟩
    rw [hderiv_eq r hr_mem, hgc r hr_mem]
    have hrew : c * deriv g₀ r - c * g₀ r / r = c * (deriv g₀ r - g₀ r / r) := by ring
    rw [hrew]
    exact (mul_neg_of_pos_of_neg hc_pos
      (deriv_radialBallEigenfun_sub_div_neg m hm hR hr)).le

private lemma trialGaussianH1_finsetSum {m : ℕ} (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R)
    (Ω : Opens (EuclideanSpace ℝ (Fin m))) {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin m)) :
    trialGaussianH1 m hm hR Ω (∑ i ∈ s, f i) =
      ∑ i ∈ s, trialGaussianH1 m hm hR Ω (f i) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simpa using trialGaussianH1_smul m hm hR Ω 0 0
  · intro i s hi ih
    rw [Finset.sum_insert hi, trialGaussianH1_add, ih, Finset.sum_insert hi]

private lemma radialBallEig_mul_norm_value_sq_le_ball {m : ℕ} (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R)
    (z : GaussianH1 m ⟨ball (0 : EuclideanSpace ℝ (Fin m)) R, isOpen_ball⟩)
    (horth : ⟪GaussianH1.value z,
      GaussianH1.value (GaussianH1.const (1 : ℝ))⟫_ℝ = 0) :
    radialBallEig m hm hR * ‖GaussianH1.value z‖ ^ 2 ≤ ‖GaussianH1.gradient z‖ ^ 2 := by
  let B : Opens (EuclideanSpace ℝ (Fin m)) := ⟨ball 0 R, isOpen_ball⟩
  by_cases hz : z = 0
  · subst hz
    have hv0 : GaussianH1.value (0 : GaussianH1 m B) = 0 := map_zero (GaussianH1.valueL m B)
    rw [hv0, norm_zero, zero_pow two_ne_zero, mul_zero]
    exact sq_nonneg _
  · have hz_pos : 0 < ‖GaussianH1.value z‖ ^ 2 :=
      sq_pos_of_ne_zero (norm_ne_zero_iff.2 fun h0 ↦
        hz (GaussianH1.ext_value (h0.trans (map_zero (GaussianH1.valueL m B)).symm)))
    have hne : (B : Set (EuclideanSpace ℝ (Fin m))).Nonempty := ⟨0, mem_ball_self hR⟩
    have hconn : IsPreconnected (B : Set (EuclideanSpace ℝ (Fin m))) :=
      (convex_ball (0 : EuclideanSpace ℝ (Fin m)) R).isPreconnected
    have hK : IsCompactOperator (GaussianH1.valueL m B) :=
      isCompactOperator_valueL_of_isBounded hm B (isLipschitzDomain_ball hm 0 hR) isBounded_ball
    have hle : radialBallEig m hm hR ≤ neumannRayleigh m B z := by
      rw [← neumannEigenvalue_ball_one_eq_radialBallEig hm hR,
        neumannEigenvalue_one_eq_sInf_meanZero hm hne hconn hK]
      refine csInf_le ⟨0, ?_⟩ ⟨z, hz, horth, rfl⟩
      rintro _ ⟨u, -, -, rfl⟩
      rw [neumannRayleigh_def]
      positivity
    rwa [neumannRayleigh_def, le_div_iff₀ hz_pos] at hle

/-- **Weak Neumann eigenpair property on $B_R$**: for every nonzero $a \in \mathbb{R}^m$,
the trial function $v_a(x) = g(\|x\|)\,\langle a, x \rangle / \|x\|$ is a weak Neumann
eigenfunction on $B_R$ with eigenvalue $\mu_1^{\mathrm{ODE}}(B_R)$. -/
theorem isNeumannEigenpair_trialGaussianH1_ball {m : ℕ} (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R)
    {a : EuclideanSpace ℝ (Fin m)} (ha : a ≠ 0) :
    IsNeumannEigenpair ⟨ball (0 : EuclideanSpace ℝ (Fin m)) R, isOpen_ball⟩
      (radialBallEig m hm hR)
      (trialGaussianH1 m hm hR ⟨ball (0 : EuclideanSpace ℝ (Fin m)) R, isOpen_ball⟩ a) := by
  let B : Opens (EuclideanSpace ℝ (Fin m)) := ⟨ball 0 R, isOpen_ball⟩
  let μ₁ := radialBallEig m hm hR
  let v : Fin m → GaussianH1 m B :=
    fun i ↦ trialGaussianH1 m hm hR B (EuclideanSpace.single i 1)
  let va := trialGaussianH1 m hm hR B a
  have hva_sum : va = ∑ i : Fin m, a i • v i := by
    have ha_sum : a = ∑ i : Fin m, a i • EuclideanSpace.single i (1 : ℝ) := by
      ext j
      simp [EuclideanSpace.single, Pi.single_apply]
    dsimp only [va, v]
    conv_lhs => rw [ha_sum]
    rw [trialGaussianH1_finsetSum hm hR B]
    refine Finset.sum_congr rfl fun i _ ↦ trialGaussianH1_smul m hm hR B (a i) _
  have heq_meanZero : ∀ (i : Fin m) (w₀ : GaussianH1 m B),
      ⟪GaussianH1.value w₀, GaussianH1.value (GaussianH1.const (1 : ℝ))⟫_ℝ = 0 →
      ⟪GaussianH1.gradient (v i), GaussianH1.gradient w₀⟫_ℝ =
        μ₁ * ⟪GaussianH1.value (v i), GaussianH1.value w₀⟫_ℝ := by
    intro i w₀ hw₀_orth
    let A : ℝ := ⟪GaussianH1.gradient (v i), GaussianH1.gradient w₀⟫_ℝ -
      μ₁ * ⟪GaussianH1.value (v i), GaussianH1.value w₀⟫_ℝ
    let D : ℝ := ‖GaussianH1.gradient w₀‖ ^ 2 - μ₁ * ‖GaussianH1.value w₀‖ ^ 2
    have hD_nn : 0 ≤ D := sub_nonneg.2 (radialBallEig_mul_norm_value_sq_le_ball hm hR w₀ hw₀_orth)
    have hquad : ∀ t : ℝ, 0 ≤ 2 * t * A + t ^ 2 * D := by
      intro t
      have horth_t : ⟪GaussianH1.value (v i + t • w₀),
          GaussianH1.value (GaussianH1.const (1 : ℝ))⟫_ℝ = 0 := by
        have hv_add : GaussianH1.value (v i + t • w₀) =
            GaussianH1.value (v i) + t • GaussianH1.value w₀ := by
          simp only [← GaussianH1.valueL_apply, map_add, map_smul]
        rw [hv_add, inner_add_left, real_inner_smul_left,
          inner_value_trial_const_one_eq_zero hm hR i, hw₀_orth, mul_zero, add_zero]
      have hineq := radialBallEig_mul_norm_value_sq_le_ball hm hR (v i + t • w₀) horth_t
      have hv_add : GaussianH1.value (v i + t • w₀) =
          GaussianH1.value (v i) + t • GaussianH1.value w₀ := by
        simp only [← GaussianH1.valueL_apply, map_add, map_smul]
      have hg_add : GaussianH1.gradient (v i + t • w₀) =
          GaussianH1.gradient (v i) + t • GaussianH1.gradient w₀ := by
        simp only [← GaussianH1.gradientL_apply, map_add, map_smul]
      have hvi_eq : ‖GaussianH1.gradient (v i)‖ ^ 2 = μ₁ * ‖GaussianH1.value (v i)‖ ^ 2 :=
        (trial_ball_energy_and_norm_pos hm hR i).2
      rw [hv_add, hg_add, norm_add_sq_real, norm_add_sq_real, real_inner_smul_right,
        real_inner_smul_right, norm_smul, norm_smul, Real.norm_eq_abs, mul_pow, mul_pow,
        sq_abs, hvi_eq] at hineq
      dsimp only [A, D, μ₁] at hineq ⊢
      linarith
    have hA0 : A = 0 := by
      by_contra hAne
      have hposD : 0 < D + 1 := by linarith
      have hqt := hquad (-A / (D + 1))
      have hneg : 2 * (-A / (D + 1)) * A + (-A / (D + 1)) ^ 2 * D < 0 := by
        have hrew : 2 * (-A / (D + 1)) * A + (-A / (D + 1)) ^ 2 * D =
            -(A ^ 2 * (D + 2)) / (D + 1) ^ 2 := by
          field_simp [hposD.ne']
          ring
        rw [hrew]
        exact div_neg_of_neg_of_pos
          (neg_neg_of_pos (mul_pos (sq_pos_of_ne_zero hAne) (by linarith)))
          (sq_pos_of_pos hposD)
      linarith
    dsimp only [A] at hA0
    linarith
  have heq_coord : ∀ (i : Fin m) (w : GaussianH1 m B),
      ⟪GaussianH1.gradient (v i), GaussianH1.gradient w⟫_ℝ =
        μ₁ * ⟪GaussianH1.value (v i), GaussianH1.value w⟫_ℝ := by
    intro i w
    let u₁ : GaussianH1 m B := GaussianH1.const (1 : ℝ)
    have hne : (B : Set (EuclideanSpace ℝ (Fin m))).Nonempty := ⟨0, mem_ball_self hR⟩
    have hu₁_pos : 0 < ‖GaussianH1.value u₁‖ ^ 2 := sq_pos_of_pos (norm_value_const_one_pos hne)
    let c₁ : ℝ := ⟪GaussianH1.value w, GaussianH1.value u₁⟫_ℝ / ‖GaussianH1.value u₁‖ ^ 2
    let w₀ : GaussianH1 m B := w - c₁ • u₁
    have hw₀_orth : ⟪GaussianH1.value w₀, GaussianH1.value u₁⟫_ℝ = 0 := by
      have hv_sub : GaussianH1.value w₀ = GaussianH1.value w - c₁ • GaussianH1.value u₁ := by
        dsimp only [w₀]
        simp only [← GaussianH1.valueL_apply, map_sub, map_smul]
      rw [hv_sub, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      dsimp only [c₁]
      exact sub_eq_zero.2 (div_mul_cancel₀ _ hu₁_pos.ne').symm
    have hw_decomp : w = w₀ + c₁ • u₁ := by dsimp only [w₀]; abel
    have hv_decomp : GaussianH1.value w = GaussianH1.value w₀ + c₁ • GaussianH1.value u₁ := by
      conv_lhs => rw [hw_decomp]
      simp only [← GaussianH1.valueL_apply, map_add, map_smul]
    have hg_decomp : GaussianH1.gradient w = GaussianH1.gradient w₀ := by
      conv_lhs => rw [hw_decomp]
      rw [← GaussianH1.gradientL_apply, map_add, map_smul, GaussianH1.gradientL_apply,
        GaussianH1.gradientL_apply, GaussianH1.gradient_const (1 : ℝ), smul_zero, add_zero]
    rw [hg_decomp, hv_decomp, inner_add_right, real_inner_smul_right,
      inner_value_trial_const_one_eq_zero hm hR i, mul_zero, add_zero]
    exact heq_meanZero i w₀ hw₀_orth
  have hinner_a : ∀ w : GaussianH1 m B,
      ⟪GaussianH1.gradient va, GaussianH1.gradient w⟫_ℝ =
        μ₁ * ⟪GaussianH1.value va, GaussianH1.value w⟫_ℝ := by
    intro w
    have hv_sum : GaussianH1.value va = ∑ i : Fin m, a i • GaussianH1.value (v i) := by
      rw [hva_sum]
      simp only [← GaussianH1.valueL_apply, map_sum, map_smul]
    have hg_sum : GaussianH1.gradient va = ∑ i : Fin m, a i • GaussianH1.gradient (v i) := by
      rw [hva_sum]
      simp only [← GaussianH1.gradientL_apply, map_sum, map_smul]
    rw [hg_sum, hv_sum, sum_inner, sum_inner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_left, heq_coord i w]
    ring
  refine ⟨?_, hinner_a⟩
  intro hva0
  have hai : ∃ i : Fin m, a i ≠ 0 := by
    by_contra! hall
    exact ha (by ext i; exact hall i)
  obtain ⟨i₀, hi₀⟩ := hai
  have hinner0 : ⟪GaussianH1.value va, GaussianH1.value (v i₀)⟫_ℝ = 0 := by
    have hv0 : GaussianH1.value va = 0 := by
      simpa [← GaussianH1.valueL_apply] using congrArg (GaussianH1.valueL m B) hva0
    rw [hv0, inner_zero_left]
  have hv_sum : GaussianH1.value va = ∑ j : Fin m, a j • GaussianH1.value (v j) := by
    rw [hva_sum]
    simp only [← GaussianH1.valueL_apply, map_sum, map_smul]
  rw [hv_sum, sum_inner, Finset.sum_eq_single i₀] at hinner0
  · rw [real_inner_smul_left, real_inner_self_eq_norm_sq] at hinner0
    exact (mul_ne_zero hi₀ (trial_ball_energy_and_norm_pos hm hR i₀).1.ne') hinner0
  · intro j _ hji
    rw [real_inner_smul_left, inner_value_trial_ne_eq_zero hm hR hji, mul_zero]
  · intro hi
    exact (hi (Finset.mem_univ i₀)).elim

/-- **Weak Neumann eigenpair with $\mu_1(B_R)$**: for every nonzero $a \in \mathbb{R}^m$,
$v_a$ is a weak Neumann eigenfunction on $B_R$ with eigenvalue $\mu_1(B_R)$. -/
theorem isNeumannEigenpair_neumannEigenvalue_trialGaussianH1_ball {m : ℕ} (hm : 1 ≤ m)
    {R : ℝ} (hR : 0 < R) {a : EuclideanSpace ℝ (Fin m)} (ha : a ≠ 0) :
    IsNeumannEigenpair ⟨ball (0 : EuclideanSpace ℝ (Fin m)) R, isOpen_ball⟩
      (neumannEigenvalue m ⟨ball (0 : EuclideanSpace ℝ (Fin m)) R, isOpen_ball⟩ 1)
      (trialGaussianH1 m hm hR ⟨ball (0 : EuclideanSpace ℝ (Fin m)) R, isOpen_ball⟩ a) := by
  rw [neumannEigenvalue_ball_one_eq_radialBallEig hm hR]
  exact isNeumannEigenpair_trialGaussianH1_ball hm hR ha

/-- Strict anti-monotonicity on centered balls: the first nonzero Neumann eigenvalue
$R \mapsto \mu_1(B_R)$ is strictly decreasing on $(0, \infty)$. -/
theorem neumannEigenvalue_ball_strictAntiOn (m : ℕ) (hm : 1 ≤ m) :
    StrictAntiOn (fun R : ℝ ↦
      neumannEigenvalue m ⟨ball (0 : EuclideanSpace ℝ (Fin m)) R, isOpen_ball⟩ 1)
      (Ioi 0) := by
  intro R₁ hR₁ R₂ hR₂ hlt
  dsimp only
  rw [neumannEigenvalue_ball_one_eq_radialBallEig hm hR₁,
    neumannEigenvalue_ball_one_eq_radialBallEig hm hR₂]
  exact radialBallEig_strictAntiOn m hm (Set.mem_univ ⟨R₁, hR₁⟩) (Set.mem_univ ⟨R₂, hR₂⟩) hlt

/-- Strict lower bound on centered balls: for every dimension $m \ge 1$ and radius $R > 0$,
$\mu_1(B_R) > 1$. -/
theorem one_lt_neumannEigenvalue_ball {m : ℕ} (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R) :
    1 < neumannEigenvalue m ⟨ball (0 : EuclideanSpace ℝ (Fin m)) R, isOpen_ball⟩ 1 := by
  rw [neumannEigenvalue_ball_one_eq_radialBallEig hm hR]
  exact one_lt_radialBallEig m hm hR

end SpectralIdentification

end Papers.arxiv_2503_15813

end
