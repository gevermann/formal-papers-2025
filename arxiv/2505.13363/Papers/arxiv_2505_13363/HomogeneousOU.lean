module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Pacheco-Pozo, Igor M. Sokolov, Ralf
   Metzler, Diego Krapf, "Heterogeneous diffusion in an harmonic potential: the role of the
   interpretation", arXiv:2505.13363 (v1), https://arxiv.org/abs/2505.13363. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import PaperLib.Probability.Diffusion.OrnsteinUhlenbeck
public import PaperLib.Probability.Diffusion.BakryEmery
public import PaperLib.Probability.Diffusion.OrnsteinUhlenbeckCovariance
public import PaperLib.Probability.FunctionalLimit.Donsker
public import PaperLib.Probability.StochasticIntegration.WienerIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Homogeneous Ornstein–Uhlenbeck Process and Gaussian Half-Line Moments

Formalizes Section 2 (`adrian_ou.tex`, Eqs. (1)–(7)) of
`arXiv:2505.13363v1` together with Gaussian half-line probability and moment identities reused
across the piecewise-constant heterogeneous Ornstein–Uhlenbeck analysis.

## Main declarations

- `ouTimeScale`: dimensionless relaxation factor $S(t) = 1 - e^{-2t/\tau}$.
- `homogeneousOUPdf`: time-dependent homogeneous Ornstein–Uhlenbeck transition density
  $p(x,t) = (2\pi D\tau S(t))^{-1/2} \exp(-x^2 / (2 D\tau S(t)))$ (Eq. (5)).
- `shiftedOUPdf`: time-dependent homogeneous Ornstein–Uhlenbeck density starting at $x_0$
  (Eq. (25)), bridged to `ProbabilityTheory.gaussianPDFReal`,
  `ProbabilityTheory.ornsteinUhlenbeckMean`, and `ProbabilityTheory.ornsteinUhlenbeckVar`.
- `homogeneousOUStationaryPdf`: stationary Boltzmann–Gaussian density (Eq. (6)), bridged to
  `ProbabilityTheory.ornsteinUhlenbeckStationaryMeasure`.
- `homogeneousOUPdf_solves_fokkerPlanck`: exact pointwise verification of the homogeneous
  Fokker–Planck equation $\partial_t p = \tau^{-1}\partial_x[x p] + D\partial_{xx} p$ (Eq. (4)).
- `homogeneousOUCov`, `homogeneousOUMSD`, `einsteinSmoluchowski_iff`: two-time covariance,
  mean-squared displacement (Eq. (3)), and Einstein–Smoluchowski fluctuation–dissipation
  equivalence $D\tau = k_B T / k \iff D = (\tau k)^{-1} k_B T$ (Eq. (7)).
- `homogeneousOU_pathwise_integral`, `homogeneousOU_pathwise_ae_eq_wienerIntegralL2`,
  `covariance_homogeneousOU_pathwise`, `variance_homogeneousOU_pathwise`,
  `hasLaw_shiftedOU_pathwise`, `exists_homogeneousOU_pathwise_witness`: pathwise Langevin SDE
  realization and Gaussian law via `ornsteinUhlenbeckPathwise`.
- `integral_Ioi_gaussianPDFReal_zero`, `integral_Iic_gaussianPDFReal_zero`,
  `integral_Ioi_mul_gaussianPDFReal_zero`, `integral_Iic_mul_gaussianPDFReal_zero`,
  `integral_Ioi_sq_mul_gaussianPDFReal_zero`, `integral_Iic_sq_mul_gaussianPDFReal_zero`:
  half-line probability, first moment, and second moment of centered Gaussian densities.

## Source correspondence

- `adrian_ou.tex` Section 2 (lines 135–177), Eqs. (1)–(7):
  `\label{eq:OU_SDE}`, `\label{eq:FP_HOU}`, `\label{eq:OU_gen_PDF}`, `\label{eq:OU_proc_stat}`,
  `\label{eq:FD_r}`.
- `adrian_ou.tex` Section 4 (line 441), `\label{eq:free_OU}`.
-/

@[expose] public section

namespace Papers.arxiv_2505_13363

open MeasureTheory ProbabilityTheory Real Set Filter Topology TauCeti.Probability
open scoped NNReal ENNReal

/-- Dimensionless Ornstein–Uhlenbeck relaxation factor $S(t) = 1 - e^{-2t/\tau}$. -/
noncomputable def ouTimeScale (τ t : ℝ) : ℝ :=
  1 - Real.exp (-2 * t / τ)

lemma ouTimeScale_def (τ : ℝ) :
    ouTimeScale τ = fun t ↦ 1 - Real.exp (-2 * t / τ) := rfl

@[simp]
lemma ouTimeScale_apply (τ t : ℝ) :
    ouTimeScale τ t = 1 - Real.exp (-2 * t / τ) := rfl

/-- Positivity of $S(t) = 1 - e^{-2t/\tau}$ when $\tau > 0$ and $t > 0$. -/
theorem ouTimeScale_pos {τ t : ℝ} (hτ : 0 < τ) (ht : 0 < t) :
    0 < ouTimeScale τ t := by
  rw [ouTimeScale_apply, sub_pos, Real.exp_lt_one_iff]
  exact div_neg_of_neg_of_pos (by linarith) hτ

/-- Derivative of $S(t) = 1 - e^{-2t/\tau}$ with respect to $t$. -/
theorem hasDerivAt_ouTimeScale (τ t : ℝ) :
    HasDerivAt (ouTimeScale τ) ((2 / τ) * Real.exp (-2 * t / τ)) t := by
  have h1 : HasDerivAt (fun s ↦ -2 * s / τ) (-2 / τ) t := by
    have hd : HasDerivAt (fun s : ℝ ↦ (-2 / τ) * s) (-2 / τ) t := by
      simpa using (hasDerivAt_id t).const_mul (-2 / τ)
    refine hd.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
    ring
  have hsub := (hasDerivAt_const t (1 : ℝ)).sub h1.exp
  refine hsub.congr_deriv ?_
  ring

/-- Long-time convergence $S(t) \to 1$ as $t \to \infty$ for $\tau > 0$. -/
theorem tendsto_ouTimeScale_atTop {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (ouTimeScale τ) atTop (𝓝 1) := by
  have hlin : Tendsto (fun t ↦ (-2 / τ) * t) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg (div_neg_of_neg_of_pos (by norm_num) hτ) tendsto_id
  have hexp : Tendsto (fun t ↦ Real.exp (-2 * t / τ)) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_atBot.comp hlin
    refine h.congr fun t ↦ ?_
    dsimp [Function.comp]
    ring_nf
  rw [ouTimeScale_def]
  simpa using tendsto_const_nhds.sub hexp

/-- Zero-potential limit $\lim_{\tau \to \infty} \tau S(t) = 2t$. -/
theorem tendsto_mul_ouTimeScale_zero_potential (t : ℝ) :
    Tendsto (fun τ ↦ τ * ouTimeScale τ t) atTop (𝓝 (2 * t)) := by
  have hd : HasDerivAt (fun u ↦ Real.exp (-2 * t * u)) (-2 * t) 0 := by
    have h1 : HasDerivAt (fun u : ℝ ↦ (-2 * t) * u) (-2 * t) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-2 * t)
    refine h1.exp.congr_deriv ?_
    simp
  rw [hasDerivAt_iff_tendsto_slope] at hd
  have hinv : Tendsto (fun τ : ℝ ↦ τ⁻¹) atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_inv_atTop_zero, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
    exact inv_ne_zero hτ.ne'
  have hcomp := hd.comp hinv
  have hneg : Tendsto (fun τ : ℝ ↦ -(slope (fun u ↦ Real.exp (-2 * t * u)) 0 τ⁻¹))
      atTop (𝓝 (2 * t)) := by
    simpa using hcomp.neg
  refine hneg.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
  rw [ouTimeScale_apply, slope_def_field]
  have hτ0 : τ ≠ 0 := hτ.ne'
  have hexp : -2 * t / τ = -2 * t * τ⁻¹ := div_eq_mul_inv (-2 * t) τ
  rw [hexp]
  simp only [sub_zero, mul_zero, Real.exp_zero]
  field_simp [hτ0]
  ring

/-- Time-dependent homogeneous Ornstein–Uhlenbeck PDF starting at $x_0 = 0$ (Eq. (5)). -/
noncomputable def homogeneousOUPdf (D τ t x : ℝ) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi * D * τ * ouTimeScale τ t)) *
    Real.exp (-(x ^ 2) / (2 * D * τ * ouTimeScale τ t))

lemma homogeneousOUPdf_def (D τ t : ℝ) :
    homogeneousOUPdf D τ t = fun x ↦
      (1 / Real.sqrt (2 * Real.pi * D * τ * ouTimeScale τ t)) *
        Real.exp (-(x ^ 2) / (2 * D * τ * ouTimeScale τ t)) := rfl

@[simp]
lemma homogeneousOUPdf_apply (D τ t x : ℝ) :
    homogeneousOUPdf D τ t x =
      (1 / Real.sqrt (2 * Real.pi * D * τ * ouTimeScale τ t)) *
        Real.exp (-(x ^ 2) / (2 * D * τ * ouTimeScale τ t)) := rfl

/-- Time-dependent homogeneous Ornstein–Uhlenbeck PDF starting at $x_0 \in \mathbb{R}$
(Eq. (25)). -/
noncomputable def shiftedOUPdf (D τ x₀ t x : ℝ) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi * D * τ * ouTimeScale τ t)) *
    Real.exp (-((x - x₀ * Real.exp (-t / τ)) ^ 2) / (2 * D * τ * ouTimeScale τ t))

lemma shiftedOUPdf_def (D τ x₀ t : ℝ) :
    shiftedOUPdf D τ x₀ t = fun x ↦
      (1 / Real.sqrt (2 * Real.pi * D * τ * ouTimeScale τ t)) *
        Real.exp (-((x - x₀ * Real.exp (-t / τ)) ^ 2) / (2 * D * τ * ouTimeScale τ t)) := rfl

@[simp]
lemma shiftedOUPdf_apply (D τ x₀ t x : ℝ) :
    shiftedOUPdf D τ x₀ t x =
      (1 / Real.sqrt (2 * Real.pi * D * τ * ouTimeScale τ t)) *
        Real.exp (-((x - x₀ * Real.exp (-t / τ)) ^ 2) / (2 * D * τ * ouTimeScale τ t)) := rfl

lemma shiftedOUPdf_zero (D τ t x : ℝ) :
    shiftedOUPdf D τ 0 t x = homogeneousOUPdf D τ t x := by
  simp [shiftedOUPdf_apply, homogeneousOUPdf_apply]

/-- Stationary Boltzmann–Gaussian PDF of the homogeneous Ornstein–Uhlenbeck process (Eq. (6)). -/
noncomputable def homogeneousOUStationaryPdf (D τ x : ℝ) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi * D * τ)) * Real.exp (-(x ^ 2) / (2 * D * τ))

lemma homogeneousOUStationaryPdf_def (D τ : ℝ) :
    homogeneousOUStationaryPdf D τ = fun x ↦
      (1 / Real.sqrt (2 * Real.pi * D * τ)) * Real.exp (-(x ^ 2) / (2 * D * τ)) := rfl

@[simp]
lemma homogeneousOUStationaryPdf_apply (D τ x : ℝ) :
    homogeneousOUStationaryPdf D τ x =
      (1 / Real.sqrt (2 * Real.pi * D * τ)) * Real.exp (-(x ^ 2) / (2 * D * τ)) := rfl

/-- Bridge from `shiftedOUPdf` to Mathlib's `ProbabilityTheory.gaussianPDFReal` and
`PaperLib`'s `ornsteinUhlenbeckMean` / `ornsteinUhlenbeckVar` (with rate $\gamma = \tau^{-1}$,
equilibrium mean $0$, and noise amplitude $\sigma = \sqrt{2D}$). -/
theorem shiftedOUPdf_eq_gaussianPDFReal {D τ : ℝ} (hD : 0 < D) (hτ : 0 < τ) (x₀ : ℝ)
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    shiftedOUPdf D τ x₀ t x =
      gaussianPDFReal (ornsteinUhlenbeckMean (1 / τ) 0 t x₀)
        (ornsteinUhlenbeckVar (1 / τ) (Real.sqrt (2 * D)) t) x := by
  have hγ : 0 < 1 / τ := one_div_pos.mpr hτ
  have hmean : ornsteinUhlenbeckMean (1 / τ) 0 t x₀ = x₀ * Real.exp (-t / τ) := by
    rw [ornsteinUhlenbeckMean_apply]
    ring_nf
  have hvar : (ornsteinUhlenbeckVar (1 / τ) (Real.sqrt (2 * D)) t : ℝ) =
      D * τ * ouTimeScale τ t := by
    rw [coe_ornsteinUhlenbeckVar hγ ht, Real.sq_sqrt (by positivity), ouTimeScale_apply]
    have hτ0 : τ ≠ 0 := hτ.ne'
    have hexp : -2 * (1 / τ) * t = -2 * t / τ := by ring
    rw [hexp]
    field_simp [hτ0]
  rw [shiftedOUPdf_apply, gaussianPDFReal_def, hmean, hvar]
  simp only [one_div, mul_assoc]

/-- Bridge from `homogeneousOUPdf` to `ProbabilityTheory.gaussianPDFReal`. -/
theorem homogeneousOUPdf_eq_gaussianPDFReal {D τ : ℝ} (hD : 0 < D) (hτ : 0 < τ)
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    homogeneousOUPdf D τ t x =
      gaussianPDFReal 0 (ornsteinUhlenbeckVar (1 / τ) (Real.sqrt (2 * D)) t) x := by
  simpa [ornsteinUhlenbeckMean_apply] using shiftedOUPdf_eq_gaussianPDFReal hD hτ 0 ht x

/-- Bridge from `homogeneousOUStationaryPdf` to `ProbabilityTheory.gaussianPDFReal`. -/
theorem homogeneousOUStationaryPdf_eq_gaussianPDFReal {D τ : ℝ} (hD : 0 < D) (hτ : 0 < τ)
    (x : ℝ) :
    homogeneousOUStationaryPdf D τ x =
      gaussianPDFReal 0 (Real.toNNReal (D * τ)) x := by
  have hDT : 0 ≤ D * τ := by positivity
  rw [homogeneousOUStationaryPdf_apply, gaussianPDFReal_def, Real.coe_toNNReal _ hDT]
  simp only [sub_zero, one_div, mul_assoc]

/-- Total probability mass of `homogeneousOUPdf` equals $1$ for $D > 0$, $\tau > 0$, $t > 0$. -/
theorem integral_homogeneousOUPdf_eq_one {D τ t : ℝ} (hD : 0 < D) (hτ : 0 < τ) (ht : 0 < t) :
    ∫ x, homogeneousOUPdf D τ t x = 1 := by
  have hv_pos : 0 < (ornsteinUhlenbeckVar (1 / τ) (Real.sqrt (2 * D)) t : ℝ) := by
    rw [coe_ornsteinUhlenbeckVar (one_div_pos.mpr hτ) ht.le, Real.sq_sqrt (by positivity)]
    have hS := ouTimeScale_pos hτ ht
    rw [ouTimeScale_apply] at hS
    have hτ0 : τ ≠ 0 := hτ.ne'
    have hval : 2 * D / (2 * (1 / τ)) * (1 - Real.exp (-2 * (1 / τ) * t)) =
        D * τ * (1 - Real.exp (-2 * t / τ)) := by
      have hexp : -2 * (1 / τ) * t = -2 * t / τ := by ring
      rw [hexp]
      field_simp [hτ0]
    rw [hval]
    positivity
  have hv_ne : ornsteinUhlenbeckVar (1 / τ) (Real.sqrt (2 * D)) t ≠ 0 := by
    intro h0
    rw [h0, NNReal.coe_zero] at hv_pos
    exact lt_irrefl 0 hv_pos
  have hfun : homogeneousOUPdf D τ t =
      gaussianPDFReal 0 (ornsteinUhlenbeckVar (1 / τ) (Real.sqrt (2 * D)) t) := by
    ext x
    exact homogeneousOUPdf_eq_gaussianPDFReal hD hτ ht.le x
  rw [hfun]
  exact integral_gaussianPDFReal_eq_one 0 hv_ne

/-- Exact time derivative of `homogeneousOUPdf D τ t x` for $D > 0$, $\tau > 0$, $t > 0$. -/
theorem hasDerivAt_homogeneousOUPdf_t {D τ t : ℝ} (hD : 0 < D) (hτ : 0 < τ) (ht : 0 < t)
    (x : ℝ) :
    HasDerivAt (fun s ↦ homogeneousOUPdf D τ s x)
      ((D * Real.exp (-2 * t / τ) / (D * τ * ouTimeScale τ t) ^ 2) *
        (x ^ 2 - D * τ * ouTimeScale τ t) * homogeneousOUPdf D τ t x) t := by
  have hS : 0 < ouTimeScale τ t := ouTimeScale_pos hτ ht
  have hv_pos : 0 < D * τ * ouTimeScale τ t := by positivity
  let v : ℝ → ℝ := fun s ↦ D * τ * ouTimeScale τ s
  have hv_deriv : HasDerivAt v (2 * D * Real.exp (-2 * t / τ)) t := by
    have hd : HasDerivAt (fun s ↦ (D * τ) * ouTimeScale τ s)
        ((D * τ) * ((2 / τ) * Real.exp (-2 * t / τ))) t :=
      (hasDerivAt_ouTimeScale τ t).const_mul (D * τ)
    refine hd.congr_deriv ?_
    field_simp [hτ.ne']
  have h2πv_pos : 0 < 2 * Real.pi * v t := by
    change 0 < 2 * Real.pi * (D * τ * ouTimeScale τ t)
    positivity
  have h2πv_deriv : HasDerivAt (fun s ↦ 2 * Real.pi * v s)
      (2 * Real.pi * (2 * D * Real.exp (-2 * t / τ))) t :=
    hv_deriv.const_mul (2 * Real.pi)
  have hsqrt : HasDerivAt (fun s ↦ Real.sqrt (2 * Real.pi * v s))
      ((2 * Real.pi * (2 * D * Real.exp (-2 * t / τ))) /
        (2 * Real.sqrt (2 * Real.pi * v t))) t := by
    have hc := (Real.hasDerivAt_sqrt h2πv_pos.ne').comp t h2πv_deriv
    refine hc.congr_deriv ?_
    ring
  have hpre : HasDerivAt (fun s ↦ (Real.sqrt (2 * Real.pi * v s))⁻¹)
      (-((2 * Real.pi * (2 * D * Real.exp (-2 * t / τ))) /
          (2 * Real.sqrt (2 * Real.pi * v t))) /
        (Real.sqrt (2 * Real.pi * v t)) ^ 2) t :=
    hsqrt.inv (Real.sqrt_ne_zero'.mpr h2πv_pos)
  have h2v_ne : 2 * v t ≠ 0 := by
    change 2 * (D * τ * ouTimeScale τ t) ≠ 0
    positivity
  have h2v_deriv : HasDerivAt (fun s ↦ 2 * v s) (2 * (2 * D * Real.exp (-2 * t / τ))) t :=
    hv_deriv.const_mul 2
  have hexp_arg : HasDerivAt (fun s ↦ -(x ^ 2) * (2 * v s)⁻¹)
      (-(x ^ 2) * (-(2 * (2 * D * Real.exp (-2 * t / τ))) / (2 * v t) ^ 2)) t :=
    (h2v_deriv.inv h2v_ne).const_mul (-(x ^ 2))
  have hprod : HasDerivAt
      (fun s ↦ (Real.sqrt (2 * Real.pi * v s))⁻¹ * Real.exp (-(x ^ 2) * (2 * v s)⁻¹))
      ((-((2 * Real.pi * (2 * D * Real.exp (-2 * t / τ))) /
            (2 * Real.sqrt (2 * Real.pi * v t))) /
          (Real.sqrt (2 * Real.pi * v t)) ^ 2) *
        Real.exp (-(x ^ 2) * (2 * v t)⁻¹) +
        (Real.sqrt (2 * Real.pi * v t))⁻¹ *
          (Real.exp (-(x ^ 2) * (2 * v t)⁻¹) *
            (-(x ^ 2) * (-(2 * (2 * D * Real.exp (-2 * t / τ))) / (2 * v t) ^ 2)))) t :=
    hpre.mul hexp_arg.exp
  have hfun_eq : (fun s ↦ homogeneousOUPdf D τ s x) =
      fun s ↦ (Real.sqrt (2 * Real.pi * v s))⁻¹ * Real.exp (-(x ^ 2) * (2 * v s)⁻¹) := by
    ext s
    simp [homogeneousOUPdf_apply, v, div_eq_mul_inv, mul_assoc]
  rw [hfun_eq]
  refine hprod.congr_deriv ?_
  have hsq : Real.sqrt (2 * Real.pi * v t) ^ 2 = 2 * Real.pi * v t :=
    Real.sq_sqrt h2πv_pos.le
  have hvt : v t = D * τ * ouTimeScale τ t := rfl
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hv_ne : v t ≠ 0 := hv_pos.ne'
  rw [hsq, homogeneousOUPdf_apply]
  have hsqrt_eq : Real.sqrt (2 * Real.pi * D * τ * ouTimeScale τ t) =
      Real.sqrt (2 * Real.pi * v t) := by
    rw [hvt]
    ring_nf
  have hexp_eq : Real.exp (-(x ^ 2) / (2 * D * τ * ouTimeScale τ t)) =
      Real.exp (-(x ^ 2) * (2 * v t)⁻¹) := by
    congr 1
    rw [hvt]
    ring
  rw [hsqrt_eq, hexp_eq, ← hvt]
  simp only [div_eq_mul_inv, mul_assoc]
  field_simp [hpi_ne, hv_ne, Real.sqrt_ne_zero'.mpr h2πv_pos]
  ring

/-- Spatial Fokker–Planck PDE verification for the homogeneous Ornstein–Uhlenbeck process (Eq. (4)):
$$\frac{\partial p}{\partial t}(x,t) = \frac{1}{\tau}\frac{\partial}{\partial x}[x p(x,t)] +
D \frac{\partial^2 p}{\partial x^2}(x,t)$$
for all $D > 0$, $\tau > 0$, $t > 0$, and $x \in \mathbb{R}$. -/
theorem homogeneousOUPdf_solves_fokkerPlanck {D τ t : ℝ} (hD : 0 < D) (hτ : 0 < τ) (ht : 0 < t)
    (x : ℝ) :
    deriv (fun s ↦ homogeneousOUPdf D τ s x) t =
      (1 / τ) * deriv (fun y ↦ y * homogeneousOUPdf D τ t y) x +
        D * deriv (deriv (homogeneousOUPdf D τ t)) x := by
  have hS : 0 < ouTimeScale τ t := ouTimeScale_pos hτ ht
  have hv_pos : 0 < D * τ * ouTimeScale τ t := by positivity
  set v : ℝ := D * τ * ouTimeScale τ t
  set c : ℝ := 1 / Real.sqrt (2 * Real.pi * v)
  have hp_eq : homogeneousOUPdf D τ t = fun y ↦ c * Real.exp (-(y ^ 2) / (2 * v)) := by
    ext y
    simp [homogeneousOUPdf_apply, c, v, mul_assoc]
  have hdx : ∀ y : ℝ, HasDerivAt (homogeneousOUPdf D τ t)
      ((-y / v) * homogeneousOUPdf D τ t y) y := by
    intro y
    rw [hp_eq]
    have h1 : HasDerivAt (fun z ↦ -(z ^ 2) / (2 * v)) (-(2 * y) / (2 * v)) y := by
      simpa using ((hasDerivAt_pow 2 y).neg).div_const (2 * v)
    have h2 := h1.exp.const_mul c
    refine h2.congr_deriv ?_
    field_simp [hv_pos.ne']
  have hderiv_eq : deriv (homogeneousOUPdf D τ t) =
      fun y ↦ (-y / v) * homogeneousOUPdf D τ t y := by
    ext y
    exact (hdx y).deriv
  have hdxx : HasDerivAt (deriv (homogeneousOUPdf D τ t))
      (((x ^ 2 - v) / v ^ 2) * homogeneousOUPdf D τ t x) x := by
    rw [hderiv_eq]
    have h1 : HasDerivAt (fun y ↦ -y / v) (-1 / v) x := by
      simpa using ((hasDerivAt_id x).neg).div_const v
    have hprod : HasDerivAt (fun y ↦ (-y / v) * homogeneousOUPdf D τ t y)
        ((-1 / v) * homogeneousOUPdf D τ t x +
          (-x / v) * ((-x / v) * homogeneousOUPdf D τ t x)) x :=
      h1.mul (hdx x)
    refine hprod.congr_deriv ?_
    field_simp [hv_pos.ne']
    ring
  have hdrift : HasDerivAt (fun y ↦ y * homogeneousOUPdf D τ t y)
      (((v - x ^ 2) / v) * homogeneousOUPdf D τ t x) x := by
    have hprod : HasDerivAt (fun y ↦ y * homogeneousOUPdf D τ t y)
        (1 * homogeneousOUPdf D τ t x + x * ((-x / v) * homogeneousOUPdf D τ t x)) x :=
      (hasDerivAt_id x).mul (hdx x)
    refine hprod.congr_deriv ?_
    field_simp [hv_pos.ne']
    ring
  rw [(hasDerivAt_homogeneousOUPdf_t hD hτ ht x).deriv, hdrift.deriv, hdxx.deriv]
  have hexp_rel : D * Real.exp (-2 * t / τ) = D - v / τ := by
    dsimp [v]
    field_simp [hτ.ne']
    ring
  calc
    (D * Real.exp (-2 * t / τ) / v ^ 2) * (x ^ 2 - v) * homogeneousOUPdf D τ t x
      = ((D - v / τ) / v ^ 2) * (x ^ 2 - v) * homogeneousOUPdf D τ t x := by rw [hexp_rel]
    _ = (1 / τ) * (((v - x ^ 2) / v) * homogeneousOUPdf D τ t x) +
          D * (((x ^ 2 - v) / v ^ 2) * homogeneousOUPdf D τ t x) := by
        field_simp [hτ.ne', hv_pos.ne']
        ring

/-- Stationary Fokker–Planck equation for `homogeneousOUStationaryPdf` (Eq. (6)):
$$\frac{1}{\tau}\frac{d}{dx}[x p_{\mathrm{st}}(x)] + D \frac{d^2}{dx^2} p_{\mathrm{st}}(x) = 0.$$ -/
theorem homogeneousOUStationaryPdf_solves_stationary_fp {D τ : ℝ} (hD : 0 < D) (hτ : 0 < τ)
    (x : ℝ) :
    (1 / τ) * deriv (fun y ↦ y * homogeneousOUStationaryPdf D τ y) x +
      D * deriv (deriv (homogeneousOUStationaryPdf D τ)) x = 0 := by
  have hv_pos : 0 < D * τ := by positivity
  set v : ℝ := D * τ
  set c : ℝ := 1 / Real.sqrt (2 * Real.pi * v)
  have hp_eq : homogeneousOUStationaryPdf D τ = fun y ↦ c * Real.exp (-(y ^ 2) / (2 * v)) := by
    ext y
    simp [homogeneousOUStationaryPdf_apply, c, v, mul_assoc]
  have hdx : ∀ y : ℝ, HasDerivAt (homogeneousOUStationaryPdf D τ)
      ((-y / v) * homogeneousOUStationaryPdf D τ y) y := by
    intro y
    rw [hp_eq]
    have h1 : HasDerivAt (fun z ↦ -(z ^ 2) / (2 * v)) (-(2 * y) / (2 * v)) y := by
      simpa using ((hasDerivAt_pow 2 y).neg).div_const (2 * v)
    have h2 := h1.exp.const_mul c
    refine h2.congr_deriv ?_
    field_simp [hv_pos.ne']
  have hderiv_eq : deriv (homogeneousOUStationaryPdf D τ) =
      fun y ↦ (-y / v) * homogeneousOUStationaryPdf D τ y := by
    ext y
    exact (hdx y).deriv
  have hdxx : HasDerivAt (deriv (homogeneousOUStationaryPdf D τ))
      (((x ^ 2 - v) / v ^ 2) * homogeneousOUStationaryPdf D τ x) x := by
    rw [hderiv_eq]
    have h1 : HasDerivAt (fun y ↦ -y / v) (-1 / v) x := by
      simpa using ((hasDerivAt_id x).neg).div_const v
    have hprod : HasDerivAt (fun y ↦ (-y / v) * homogeneousOUStationaryPdf D τ y)
        ((-1 / v) * homogeneousOUStationaryPdf D τ x +
          (-x / v) * ((-x / v) * homogeneousOUStationaryPdf D τ x)) x :=
      h1.mul (hdx x)
    refine hprod.congr_deriv ?_
    field_simp [hv_pos.ne']
    ring
  have hdrift : HasDerivAt (fun y ↦ y * homogeneousOUStationaryPdf D τ y)
      (((v - x ^ 2) / v) * homogeneousOUStationaryPdf D τ x) x := by
    have hprod : HasDerivAt (fun y ↦ y * homogeneousOUStationaryPdf D τ y)
        (1 * homogeneousOUStationaryPdf D τ x +
          x * ((-x / v) * homogeneousOUStationaryPdf D τ x)) x :=
      (hasDerivAt_id x).mul (hdx x)
    refine hprod.congr_deriv ?_
    field_simp [hv_pos.ne']
    ring
  rw [hdrift.deriv, hdxx.deriv]
  dsimp [v]
  field_simp [hD.ne', hτ.ne']
  ring

/-- Two-time covariance function $\langle x(t) x(t') \rangle$ of the homogeneous
Ornstein–Uhlenbeck process starting at $x(0) = 0$ (Eq. (3)). -/
noncomputable def homogeneousOUCov (D τ t t' : ℝ) : ℝ :=
  D * τ * (Real.exp (-|t - t'| / τ) - Real.exp (-(t + t') / τ))

lemma homogeneousOUCov_def (D τ t : ℝ) :
    homogeneousOUCov D τ t = fun t' ↦
      D * τ * (Real.exp (-|t - t'| / τ) - Real.exp (-(t + t') / τ)) := rfl

lemma homogeneousOUCov_apply (D τ t t' : ℝ) :
    homogeneousOUCov D τ t t' =
      D * τ * (Real.exp (-|t - t'| / τ) - Real.exp (-(t + t') / τ)) := rfl

/-- Mean-squared displacement $\langle x^2(t) \rangle = D\tau (1 - e^{-2t/\tau})$ (Section 2). -/
noncomputable def homogeneousOUMSD (D τ t : ℝ) : ℝ :=
  D * τ * ouTimeScale τ t

lemma homogeneousOUMSD_def (D τ : ℝ) :
    homogeneousOUMSD D τ = fun t ↦ D * τ * ouTimeScale τ t := rfl

lemma homogeneousOUMSD_apply (D τ t : ℝ) :
    homogeneousOUMSD D τ t = D * τ * ouTimeScale τ t := rfl

@[simp]
theorem homogeneousOUCov_self_eq_msd (D τ t : ℝ) :
    homogeneousOUCov D τ t t = homogeneousOUMSD D τ t := by
  simp only [homogeneousOUCov_apply, homogeneousOUMSD_apply, ouTimeScale_apply, sub_self, abs_zero,
    neg_zero, zero_div, Real.exp_zero]
  ring_nf

/-- Equilibrium limit $\lim_{t \to \infty} \langle x^2(t) \rangle = D\tau$. -/
theorem tendsto_homogeneousOUMSD_atTop {D τ : ℝ} (hτ : 0 < τ) :
    Tendsto (homogeneousOUMSD D τ) atTop (𝓝 (D * τ)) := by
  rw [homogeneousOUMSD_def]
  simpa using (tendsto_ouTimeScale_atTop hτ).const_mul (D * τ)

/-- Brownian-motion limit $\lim_{\tau \to \infty} \langle x^2(t) \rangle = 2Dt$. -/
theorem tendsto_homogeneousOUMSD_zero_potential (D t : ℝ) :
    Tendsto (fun τ ↦ homogeneousOUMSD D τ t) atTop (𝓝 (2 * D * t)) := by
  have h := (tendsto_mul_ouTimeScale_zero_potential t).const_mul D
  have hlim : Tendsto (fun τ ↦ D * (τ * ouTimeScale τ t)) atTop (𝓝 (2 * D * t)) := by
    convert h using 2
    ring
  refine hlim.congr fun τ ↦ ?_
  rw [homogeneousOUMSD_apply]
  ring

/-- Einstein–Smoluchowski fluctuation–dissipation relation (Eq. (7)):
$D\tau = k_B T / k \iff D = \mu k_B T$ with mobility $\mu = (\tau k)^{-1}$, for $\tau \ne 0$ and
$k \ne 0$. -/
theorem einsteinSmoluchowski_iff {D τ k kBT : ℝ} (hτ : τ ≠ 0) (hk : k ≠ 0) :
    D * τ = kBT / k ↔ D = (τ * k)⁻¹ * kBT := by
  constructor
  · intro h
    calc
      D = (D * τ) * τ⁻¹ := by field_simp [hτ]
      _ = (kBT / k) * τ⁻¹ := by rw [h]
      _ = (τ * k)⁻¹ * kBT := by
        rw [mul_inv]
        ring
  · intro h
    rw [h, mul_inv]
    field_simp [hτ, hk]

/-- Total probability mass of `homogeneousOUStationaryPdf` equals $1$ for $D > 0$ and $\tau > 0$
(Eq. (6)). -/
theorem integral_homogeneousOUStationaryPdf_eq_one {D τ : ℝ} (hD : 0 < D) (hτ : 0 < τ) :
    ∫ x, homogeneousOUStationaryPdf D τ x = 1 := by
  have hfun : homogeneousOUStationaryPdf D τ = gaussianPDFReal 0 (Real.toNNReal (D * τ)) := by
    ext x
    exact homogeneousOUStationaryPdf_eq_gaussianPDFReal hD hτ x
  have hv_ne : Real.toNNReal (D * τ) ≠ 0 := by
    rw [← NNReal.coe_ne_zero, Real.coe_toNNReal _ (by positivity)]
    positivity
  rw [hfun]
  exact integral_gaussianPDFReal_eq_one 0 hv_ne

/-- Long-time convergence of the transition density to the stationary Boltzmann–Gaussian density:
$\lim_{t \to \infty} p(x,t) = p_{\mathrm{st}}(x)$ (Eqs. (5)–(6)). -/
theorem tendsto_homogeneousOUPdf_atTop {D τ : ℝ} (hD : 0 < D) (hτ : 0 < τ) (x : ℝ) :
    Tendsto (fun t ↦ homogeneousOUPdf D τ t x) atTop
      (𝓝 (homogeneousOUStationaryPdf D τ x)) := by
  have hv : Tendsto (fun t ↦ D * τ * ouTimeScale τ t) atTop (𝓝 (D * τ)) := by
    simpa using (tendsto_ouTimeScale_atTop hτ).const_mul (D * τ)
  have h2πv : Tendsto (fun t ↦ 2 * Real.pi * (D * τ * ouTimeScale τ t)) atTop
      (𝓝 (2 * Real.pi * (D * τ))) :=
    hv.const_mul (2 * Real.pi)
  have hsqrt : Tendsto (fun t ↦ Real.sqrt (2 * Real.pi * D * τ * ouTimeScale τ t)) atTop
      (𝓝 (Real.sqrt (2 * Real.pi * D * τ))) := by
    convert h2πv.sqrt using 2 <;> ring_nf
  have hpre : Tendsto (fun t ↦ 1 / Real.sqrt (2 * Real.pi * D * τ * ouTimeScale τ t)) atTop
      (𝓝 (1 / Real.sqrt (2 * Real.pi * D * τ))) := by
    simpa [one_div] using hsqrt.inv₀ (Real.sqrt_ne_zero'.mpr (by positivity))
  have hexp_arg : Tendsto (fun t ↦ -(x ^ 2) / (2 * D * τ * ouTimeScale τ t)) atTop
      (𝓝 (-(x ^ 2) / (2 * D * τ))) := by
    have hd2 : Tendsto (fun t ↦ 2 * (D * τ * ouTimeScale τ t)) atTop (𝓝 (2 * (D * τ))) :=
      hv.const_mul 2
    have hinv := (hd2.inv₀ (by positivity)).const_mul (-(x ^ 2))
    convert hinv using 2 <;> ring
  have hexp := (Real.continuous_exp.tendsto _).comp hexp_arg
  simpa [homogeneousOUPdf_apply, homogeneousOUStationaryPdf_apply] using hpre.mul hexp

/-! ### Pathwise Langevin SDE realization (Eqs. (1)–(3), (5)) -/

section PathwiseLangevin

/-- For every continuous driving Brownian path $t \mapsto B_t(\omega_0)$, Doob's pathwise
Ornstein–Uhlenbeck process $X_t = \mathrm{ornsteinUhlenbeckPathwise}(1/\tau, 0, \sqrt{2D}, 0, B, t)$
solves the integral Langevin equation $X_t = -\tau^{-1}\int_0^t X_s\,ds + \sqrt{2D}(B_t - B_0)$
(Eqs. (1)–(2)). -/
theorem homogeneousOU_pathwise_integral {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} (D τ : ℝ) {ω₀ : Ω}
    (hBc : Continuous fun t : ℝ≥0 ↦ B t ω₀) (t : ℝ≥0) :
    ornsteinUhlenbeckPathwise (1 / τ) 0 (Real.sqrt (2 * D)) 0 B t ω₀ =
      -(1 / τ) * (∫ s in (0 : ℝ)..(t : ℝ),
        ornsteinUhlenbeckPathwise (1 / τ) 0 (Real.sqrt (2 * D)) 0 B s.toNNReal ω₀) +
        Real.sqrt (2 * D) * (B t ω₀ - B 0 ω₀) := by
  have h := ornsteinUhlenbeckPathwise_eq_integral (1 / τ) 0 (Real.sqrt (2 * D)) 0 hBc t
  simpa [sub_zero, zero_sub] using h

section MeasureSpace

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- Wiener-integral realization of Eq. (2): for any `IsBrownianReal B P`,
`ornsteinUhlenbeckPathwise (1/τ) 0 √(2D) 0 B t` agrees $P$-a.s. with the Paley–Wiener–Zygmund
integral $\sqrt{2D}\int_0^t e^{-(t-s)/\tau}\,dB_s$. -/
theorem homogeneousOU_pathwise_ae_eq_wienerIntegralL2 (hB : IsBrownianReal B P)
    (D τ : ℝ) (t : ℝ≥0) {kLp : Lp ℝ 2 (timeMeasure t)}
    (hkLp : ⇑kLp =ᵐ[timeMeasure t] fun s : ℝ≥0 ↦ Real.exp (-(1 / τ) * ((t : ℝ) - s))) :
    ornsteinUhlenbeckPathwise (1 / τ) 0 (Real.sqrt (2 * D)) 0 B t =ᵐ[P]
      fun ω ↦ Real.sqrt (2 * D) * hB.toIsPreBrownianReal.wienerIntegralL2 t kLp ω := by
  have h := hB.ornsteinUhlenbeckPathwise_ae_eq_wienerIntegralL2
    (1 / τ) 0 (Real.sqrt (2 * D)) 0 t hkLp
  simpa [ornsteinUhlenbeckMean_apply] using h

/-- Zero mean $\langle x(t) \rangle = 0$ for the homogeneous pathwise Ornstein–Uhlenbeck process
starting at $x(0) = 0$ (Section 2, line 146). -/
theorem integral_homogeneousOU_pathwise (hB : IsBrownianReal B P) (D τ : ℝ) (t : ℝ≥0) :
    P[ornsteinUhlenbeckPathwise (1 / τ) 0 (Real.sqrt (2 * D)) 0 B t] = 0 := by
  simpa [ornsteinUhlenbeckMean_apply] using
    hB.integral_ornsteinUhlenbeckPathwise (1 / τ) 0 (Real.sqrt (2 * D)) 0 t

/-- Exact two-time covariance identity (Eq. (3)):
$\mathrm{cov}[X_s, X_t] = D\tau [e^{-|t - s|/\tau} - e^{-(t + s)/\tau}]$. -/
theorem covariance_homogeneousOU_pathwise (hB : IsBrownianReal B P) {D τ : ℝ}
    (hD : 0 ≤ D) (hτ : 0 < τ) (s t : ℝ≥0) :
    cov[ornsteinUhlenbeckPathwise (1 / τ) 0 (Real.sqrt (2 * D)) 0 B s,
      ornsteinUhlenbeckPathwise (1 / τ) 0 (Real.sqrt (2 * D)) 0 B t; P] =
      homogeneousOUCov D τ s t := by
  have hγ : (1 / τ : ℝ) ≠ 0 := (one_div_pos.mpr hτ).ne'
  rw [hB.covariance_ornsteinUhlenbeckPathwise hγ 0 (Real.sqrt (2 * D)) 0 s t,
    Real.sq_sqrt (by positivity), homogeneousOUCov_apply]
  have hτ0 : τ ≠ 0 := hτ.ne'
  have hcoef : 2 * D / (2 * (1 / τ)) = D * τ := by field_simp [hτ0]
  have h1 : -(1 / τ) * |(t : ℝ) - s| = -|(s : ℝ) - t| / τ := by
    rw [abs_sub_comm]
    ring
  have h2 : -(1 / τ) * ((t : ℝ) + s) = -((s : ℝ) + t) / τ := by ring
  rw [hcoef, h1, h2]

/-- Exact mean-squared displacement identity (Section 2, line 150):
$\mathrm{Var}[X_t] = D\tau(1 - e^{-2t/\tau})$. -/
theorem variance_homogeneousOU_pathwise (hB : IsBrownianReal B P) {D τ : ℝ}
    (hD : 0 ≤ D) (hτ : 0 < τ) (t : ℝ≥0) :
    Var[ornsteinUhlenbeckPathwise (1 / τ) 0 (Real.sqrt (2 * D)) 0 B t; P] =
      homogeneousOUMSD D τ t := by
  have hγ : 0 < (1 / τ : ℝ) := one_div_pos.mpr hτ
  rw [hB.variance_ornsteinUhlenbeckPathwise hγ 0 (Real.sqrt (2 * D)) 0 t,
    coe_ornsteinUhlenbeckVar hγ t.coe_nonneg,
    Real.sq_sqrt (by positivity), homogeneousOUMSD_apply, ouTimeScale_apply]
  have hτ0 : τ ≠ 0 := hτ.ne'
  have hcoef : 2 * D / (2 * (1 / τ)) = D * τ := by field_simp [hτ0]
  have hexp : -2 * (1 / τ) * (t : ℝ) = -2 * t / τ := by ring
  rw [hcoef, hexp]

/-- Marginal Gaussian law of the pathwise homogeneous Ornstein–Uhlenbeck process starting at
$x_0 \in \mathbb{R}$, whose density is `shiftedOUPdf D τ x₀ t` (and `homogeneousOUPdf D τ t`
for $x_0 = 0$) (Eqs. (5), (25)). -/
theorem hasLaw_shiftedOU_pathwise (hB : IsBrownianReal B P) {τ : ℝ} (hτ : 0 < τ)
    (D x₀ : ℝ) (t : ℝ≥0) :
    HasLaw (ornsteinUhlenbeckPathwise (1 / τ) 0 (Real.sqrt (2 * D)) x₀ B t)
      (gaussianReal (ornsteinUhlenbeckMean (1 / τ) 0 t x₀)
        (ornsteinUhlenbeckVar (1 / τ) (Real.sqrt (2 * D)) t)) P :=
  hB.hasLaw_ornsteinUhlenbeckPathwise (one_div_pos.mpr hτ) 0 (Real.sqrt (2 * D)) x₀ t

end MeasureSpace

/-- Non-vacuity witness on Wiener path space: for any $D \ge 0$ and $\tau > 0$, there
exist a nontrivial probability space $(\Omega, P)$, a Brownian motion $B$, and a pathwise
Ornstein–Uhlenbeck process $X$ satisfying Eqs. (1)–(3) and (5) jointly. -/
theorem exists_homogeneousOU_pathwise_witness {D τ : ℝ} (hD : 0 ≤ D) (hτ : 0 < τ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (B X : ℝ≥0 → Ω → ℝ),
      Nontrivial Ω ∧ IsProbabilityMeasure P ∧ IsBrownianReal B P ∧
      X = ornsteinUhlenbeckPathwise (1 / τ) 0 (Real.sqrt (2 * D)) 0 B ∧
      (∀ t : ℝ≥0, P[X t] = 0) ∧
      (∀ s t : ℝ≥0, cov[X s, X t; P] = homogeneousOUCov D τ s t) ∧
      (∀ t : ℝ≥0, Var[X t; P] = homogeneousOUMSD D τ t) ∧
      (∀ t : ℝ≥0, HasLaw (X t)
        (gaussianReal 0 (ornsteinUhlenbeckVar (1 / τ) (Real.sqrt (2 * D)) t)) P) := by
  obtain ⟨Ω, mΩ, P, B, _, hNontriv, hProb, hB, _, _, _, _, _, _, _, _⟩ :=
    exists_gluedWiener_ornsteinUhlenbeckCovariance_witness
  refine ⟨Ω, mΩ, P, B, ornsteinUhlenbeckPathwise (1 / τ) 0 (Real.sqrt (2 * D)) 0 B,
    hNontriv, hProb, hB, rfl,
    fun t ↦ integral_homogeneousOU_pathwise hB D τ t,
    fun s t ↦ covariance_homogeneousOU_pathwise hB hD hτ s t,
    fun t ↦ variance_homogeneousOU_pathwise hB hD hτ t,
    fun t ↦ ?_⟩
  simpa [ornsteinUhlenbeckMean_apply] using hasLaw_shiftedOU_pathwise hB hτ D 0 t

end PathwiseLangevin

/-! ### Half-line Gaussian probability and moment identities -/

/-- Half-line probability $\int_0^\infty \phi_{0, v}(x)\,dx = 1/2$ for $v > 0$. -/
theorem integral_Ioi_gaussianPDFReal_zero {v : ℝ≥0} (hv : 0 < v) :
    ∫ x in Ioi (0 : ℝ), gaussianPDFReal 0 v x = 1 / 2 := by
  rw [TauCeti.Probability.integral_Ioi_gaussianPDFReal_eq_cdf 0 hv.ne' 0]
  have h0 : ((0 : ℝ) - 0) / Real.sqrt (v : ℝ) = 0 := by simp
  rw [h0, TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]

/-- Negative half-line probability $\int_{-\infty}^0 \phi_{0, v}(x)\,dx = 1/2$ for $v > 0$. -/
theorem integral_Iic_gaussianPDFReal_zero {v : ℝ≥0} (hv : 0 < v) :
    ∫ x in Iic (0 : ℝ), gaussianPDFReal 0 v x = 1 / 2 := by
  rw [TauCeti.Probability.integral_Iic_gaussianPDFReal 0 hv.ne' 0]
  simp

/-- Positive half-line first moment $\int_0^\infty x \phi_{0, v}(x)\,dx = \sqrt{v / (2\pi)}$
for $v > 0$. -/
theorem integral_Ioi_mul_gaussianPDFReal_zero {v : ℝ≥0} (hv : 0 < v) :
    ∫ x in Ioi (0 : ℝ), x * gaussianPDFReal 0 v x = Real.sqrt ((v : ℝ) / (2 * Real.pi)) := by
  have hv' : (0 : ℝ) < v := hv
  let a : ℝ := (2 * (v : ℝ))⁻¹
  have ha : 0 < a := inv_pos.mpr (by positivity)
  let F : ℝ → ℝ := fun x ↦ -(1 / Real.sqrt (2 * Real.pi * v)) * (v : ℝ) * Real.exp (-a * x ^ 2)
  have hF_deriv : ∀ x ∈ Ici (0 : ℝ),
      HasDerivAt F (x * gaussianPDFReal 0 v x) x := by
    intro x _
    have h1 : HasDerivAt (fun y ↦ -a * y ^ 2) (-2 * a * x) x := by
      have hd := (hasDerivAt_pow 2 x).const_mul (-a)
      refine hd.congr_deriv ?_
      norm_num
      ring
    have h2 := h1.exp.const_mul (-(1 / Real.sqrt (2 * Real.pi * v)) * (v : ℝ))
    refine h2.congr_deriv ?_
    rw [gaussianPDFReal_def]
    dsimp [a]
    simp only [sub_zero, one_div]
    have harg : -(2 * (v : ℝ))⁻¹ * x ^ 2 = -(x ^ 2) / (2 * (v : ℝ)) := by ring
    rw [harg]
    field_simp [hv'.ne']
  have hF_lim : Tendsto F atTop (𝓝 0) := by
    have hlim : Tendsto (fun x : ℝ ↦ -a * x ^ 2) atTop atBot := by
      have hpow : Tendsto (fun x : ℝ ↦ x ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
      exact Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr ha) hpow
    have hexp := Real.tendsto_exp_atBot.comp hlim
    simpa [F] using hexp.const_mul (-(1 / Real.sqrt (2 * Real.pi * v)) * (v : ℝ))
  have hint_nonneg : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ x * gaussianPDFReal 0 v x :=
    fun x hx ↦ mul_nonneg (le_of_lt hx) (gaussianPDFReal_nonneg 0 v x)
  have hint_int : IntegrableOn (fun x ↦ x * gaussianPDFReal 0 v x) (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' hF_deriv hint_nonneg hF_lim
  have hint := integral_Ioi_of_hasDerivAt_of_tendsto' hF_deriv hint_int hF_lim
  rw [hint]
  dsimp [F]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, Real.exp_zero,
    mul_one, zero_sub]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsqrt_eq : Real.sqrt (2 * Real.pi * (v : ℝ)) =
      Real.sqrt (2 * Real.pi) * Real.sqrt (v : ℝ) :=
    Real.sqrt_mul (by positivity) _
  rw [hsqrt_eq, Real.sqrt_div hv'.le]
  have hvs : Real.sqrt (v : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hv'
  have h2pis : Real.sqrt (2 * Real.pi) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  calc
    -(-(1 / (Real.sqrt (2 * Real.pi) * Real.sqrt (v : ℝ))) * (v : ℝ))
      = (Real.sqrt (v : ℝ) ^ 2) / (Real.sqrt (2 * Real.pi) * Real.sqrt (v : ℝ)) := by
        rw [Real.sq_sqrt hv'.le]
        ring
    _ = Real.sqrt (v : ℝ) / Real.sqrt (2 * Real.pi) := by
        field_simp [hvs, h2pis]

/-- Negative half-line first moment $\int_{-\infty}^0 x \phi_{0, v}(x)\,dx = -\sqrt{v / (2\pi)}$
for $v > 0$. -/
theorem integral_Iic_mul_gaussianPDFReal_zero {v : ℝ≥0} (hv : 0 < v) :
    ∫ x in Iic (0 : ℝ), x * gaussianPDFReal 0 v x = -Real.sqrt ((v : ℝ) / (2 * Real.pi)) := by
  have hneg : ∫ x in Iic (0 : ℝ), x * gaussianPDFReal 0 v x =
      ∫ x in Ioi (0 : ℝ), (-x) * gaussianPDFReal 0 v (-x) := by
    have h := integral_comp_neg_Ioi (0 : ℝ) (fun x ↦ x * gaussianPDFReal 0 v x)
    simpa [neg_zero] using h.symm
  rw [hneg]
  have hsym : (fun x ↦ (-x) * gaussianPDFReal 0 v (-x)) = fun x ↦ -(x * gaussianPDFReal 0 v x) := by
    ext x
    rw [gaussianPDFReal_def]
    simp only [sub_zero, neg_sq, neg_mul]
  rw [hsym, MeasureTheory.integral_neg, integral_Ioi_mul_gaussianPDFReal_zero hv]

/-- Positive half-line second moment $\int_0^\infty x^2 \phi_{0, v}(x)\,dx = v / 2$ for $v > 0$. -/
theorem integral_Ioi_sq_mul_gaussianPDFReal_zero {v : ℝ≥0} (hv : 0 < v) :
    ∫ x in Ioi (0 : ℝ), x ^ 2 * gaussianPDFReal 0 v x = (v : ℝ) / 2 := by
  have hv' : (0 : ℝ) < v := hv
  let a : ℝ := (2 * (v : ℝ))⁻¹
  have ha : 0 < a := inv_pos.mpr (by positivity)
  let c : ℝ := 1 / Real.sqrt (2 * Real.pi * v)
  let G : ℝ → ℝ := fun x ↦ -c * (v : ℝ) * x * Real.exp (-a * x ^ 2)
  have hG_deriv : ∀ x ∈ Ici (0 : ℝ),
      HasDerivAt G (x ^ 2 * gaussianPDFReal 0 v x - (v : ℝ) * gaussianPDFReal 0 v x) x := by
    intro x _
    have h1 : HasDerivAt (fun y ↦ -a * y ^ 2) (-2 * a * x) x := by
      have hd := (hasDerivAt_pow 2 x).const_mul (-a)
      refine hd.congr_deriv ?_
      norm_num
      ring
    have hlin : HasDerivAt (fun y ↦ -c * (v : ℝ) * y) (-c * (v : ℝ)) x := by
      simpa using (hasDerivAt_id x).const_mul (-c * (v : ℝ))
    have hprod := hlin.mul h1.exp
    refine hprod.congr_deriv ?_
    rw [gaussianPDFReal_def]
    dsimp [c, a]
    simp only [sub_zero, one_div]
    have harg : -(2 * (v : ℝ))⁻¹ * x ^ 2 = -(x ^ 2) / (2 * (v : ℝ)) := by ring
    rw [harg]
    field_simp [hv'.ne']
    ring
  have hG_lim : Tendsto G atTop (𝓝 0) := by
    have hlim : Tendsto (fun y : ℝ ↦ y * Real.exp (-y)) atTop (𝓝 0) := by
      simpa [Real.exp_neg, mul_div_assoc] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have hscale : Tendsto (fun x : ℝ ↦ a * x ^ 2) atTop atTop :=
      Tendsto.const_mul_atTop ha (tendsto_pow_atTop (by norm_num))
    have hcomp := hlim.comp hscale
    have hsq_nonneg : ∀ᶠ x : ℝ in atTop, 0 ≤ G x ^ 2 :=
      Eventually.of_forall fun _ ↦ sq_nonneg _
    have hsq_ub : ∀ᶠ x : ℝ in atTop,
        G x ^ 2 ≤ ((c * (v : ℝ)) ^ 2 / a) * (a * x ^ 2 * Real.exp (-(a * x ^ 2))) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with x _
      dsimp [G]
      have hexp_le : Real.exp (-a * x ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
      have hexp_sq : (Real.exp (-a * x ^ 2)) ^ 2 ≤ Real.exp (-(a * x ^ 2)) := by
        rw [sq]
        have hpos : 0 ≤ Real.exp (-a * x ^ 2) := Real.exp_nonneg _
        have h1 := mul_le_mul_of_nonneg_left hexp_le hpos
        simpa [neg_mul] using h1
      calc
        (-c * (v : ℝ) * x * Real.exp (-a * x ^ 2)) ^ 2
          = ((c * (v : ℝ)) ^ 2 / a) * (a * x ^ 2) * (Real.exp (-a * x ^ 2)) ^ 2 := by
            field_simp [ha.ne']
        _ ≤ ((c * (v : ℝ)) ^ 2 / a) * (a * x ^ 2) * Real.exp (-(a * x ^ 2)) := by
            apply mul_le_mul_of_nonneg_left hexp_sq
            positivity
        _ = ((c * (v : ℝ)) ^ 2 / a) * (a * x ^ 2 * Real.exp (-(a * x ^ 2))) := by ring
    have hsq_lim : Tendsto (fun x ↦ G x ^ 2) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using hcomp.const_mul ((c * (v : ℝ)) ^ 2 / a)) hsq_nonneg hsq_ub
    rw [tendsto_zero_iff_norm_tendsto_zero] at hsq_lim ⊢
    have habs : (fun x ↦ ‖G x‖) = fun x ↦ Real.sqrt (‖G x ^ 2‖) := by
      ext x
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sq, ← Real.sqrt_sq_eq_abs]
    rw [habs]
    simpa using hsq_lim.sqrt
  let H : ℝ → ℝ := fun x ↦ G x + (v : ℝ) * cdf (gaussianReal 0 v) x
  have hH_deriv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt H (x ^ 2 * gaussianPDFReal 0 v x) x := by
    intro x hx
    have hcdf : HasDerivAt (fun y ↦ (v : ℝ) * cdf (gaussianReal 0 v) y)
        ((v : ℝ) * gaussianPDFReal 0 v x) x :=
      (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 hv.ne' x).const_mul (v : ℝ)
    refine ((hG_deriv x hx).add hcdf).congr_deriv ?_
    ring
  have hH_lim : Tendsto H atTop (𝓝 (v : ℝ)) := by
    have hcdf_lim : Tendsto (cdf (gaussianReal 0 v)) atTop (𝓝 1) := tendsto_cdf_atTop _
    simpa [H] using hG_lim.add (hcdf_lim.const_mul (v : ℝ))
  have hint_nonneg : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ x ^ 2 * gaussianPDFReal 0 v x :=
    fun x _ ↦ mul_nonneg (sq_nonneg x) (gaussianPDFReal_nonneg 0 v x)
  have hint_int : IntegrableOn (fun x ↦ x ^ 2 * gaussianPDFReal 0 v x) (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' hH_deriv hint_nonneg hH_lim
  have hint := integral_Ioi_of_hasDerivAt_of_tendsto' hH_deriv hint_int hH_lim
  rw [hint]
  dsimp [H, G]
  rw [TauCeti.Probability.cdf_gaussianReal_self 0 hv.ne']
  ring

/-- Negative half-line second moment $\int_{-\infty}^0 x^2 \phi_{0, v}(x)\,dx = v / 2$
for $v > 0$. -/
theorem integral_Iic_sq_mul_gaussianPDFReal_zero {v : ℝ≥0} (hv : 0 < v) :
    ∫ x in Iic (0 : ℝ), x ^ 2 * gaussianPDFReal 0 v x = (v : ℝ) / 2 := by
  have hneg : ∫ x in Iic (0 : ℝ), x ^ 2 * gaussianPDFReal 0 v x =
      ∫ x in Ioi (0 : ℝ), (-x) ^ 2 * gaussianPDFReal 0 v (-x) := by
    have h := integral_comp_neg_Ioi (0 : ℝ) (fun x ↦ x ^ 2 * gaussianPDFReal 0 v x)
    simpa [neg_zero] using h.symm
  rw [hneg]
  have hsym : (fun x ↦ (-x) ^ 2 * gaussianPDFReal 0 v (-x)) =
      fun x ↦ x ^ 2 * gaussianPDFReal 0 v x := by
    ext x
    rw [gaussianPDFReal_def]
    simp only [sub_zero, neg_sq]
  rw [hsym, integral_Ioi_sq_mul_gaussianPDFReal_zero hv]

end Papers.arxiv_2505_13363
