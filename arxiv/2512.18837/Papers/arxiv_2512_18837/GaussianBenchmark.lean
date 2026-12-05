module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanchao Xu, Fengyi Li, Masahiro Fujisawa,
   Xiaoyuan Cheng, Youssef Marzouk, Isao Ishikawa, "Generative Modeling through Koopman Spectral
   Analysis: An Operator-Theoretic Perspective", arXiv:2512.18837 (v1),
   https://arxiv.org/abs/2512.18837. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_18837.DiscreteConvergence

import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Ornstein–Uhlenbeck / Gaussian Benchmark and Joint Hypothesis Consistency

This module constructs an explicit, non-degenerate Gaussian Langevin benchmark witnessing joint
consistency of the definitions, differential operators, and convergence hypotheses of Koopman
Spectral Wasserstein Gradient Descent (KSWGD):
1. **First Hermite eigenmode of the 1D Ornstein–Uhlenbeck generator**: on
   `EuclideanSpace ℝ (Fin 1)` with quadratic potential $V(x) = \frac{1}{2}\|x\|^2$, the linear
   coordinate observable $\phi_1(x) = \langle x, e_0 \rangle$ is an exact eigenfunction of the
   overdamped Langevin generator $\mathcal{L}_V \phi_1 = 1 \cdot \phi_1$ and of the Kolmogorov
   backward operator $\mathcal{A}_{-\nabla V, \sqrt{2}I_1} \phi_1 = -\phi_1$.
2. **Exact Ornstein–Uhlenbeck Gaussian trajectories**: along $\mu_t = \mathcal{N}(e^{-c t}, 1)$
   targeting $\pi = \mathcal{N}(0, 1)$ ($c > 0$), $\mu_t \ne \pi$ for every $t \ge 0$,
   $\mathrm{KL}(\mu_t \Vert \pi) = \frac{1}{2}e^{-2ct} > 0$,
   $\chi^2(\mu_t \Vert \pi) = e^{e^{-2ct}} - 1 < \infty$, and the $L^2(\pi)$ inner product of the
   density fluctuation $f_t = \frac{\mathrm{d}\mu_t}{\mathrm{d}\pi} - 1$ against the normalized
   first Hermite mode $\phi_1(x) = x$ equals $\langle f_t, \phi_1 \rangle_{L^2(\pi)} = e^{-ct}$.
3. **Joint hypothesis inhabitation**: `exists_joint_kswgd_convergence_witness` exhibits a
   nontrivial target probability measure $\pi = \mathcal{N}(0, 1)$, a non-stationary trajectory
   $(\mu_t)_{t \ge 0}$ with $\mu_t \ne \pi$, a nonzero generator $L = \mathrm{id}$ on $L^2(\pi)$,
   a unit first Hermite eigenmode $\phi_1$ ($\|\phi_1\|_{L^2(\pi)} = 1$), and strictly positive
   constants $\eta_1 > 0$ and $0 < \varepsilon_1 < 1$ jointly satisfying `HasDissipationIdentity`,
   `HasUniformSpectralTailBound`, and `HasControlledApproxError`.

## Main declarations

* `Papers.arxiv_2512_18837.ouPotential`,
  `Papers.arxiv_2512_18837.ouHermiteOne`,
  `Papers.arxiv_2512_18837.langevinGenerator_ouHermiteOne`,
  `Papers.arxiv_2512_18837.kolmogorovBackwardOp_ouHermiteOne`.
* `Papers.arxiv_2512_18837.ouGaussianFlow`,
  `Papers.arxiv_2512_18837.toReal_klDiv_ouGaussianFlow`,
  `Papers.arxiv_2512_18837.ouGaussianFlow_ne_target`,
  `Papers.arxiv_2512_18837.hasDerivAt_toReal_klDiv_ouGaussianFlow`,
  `Papers.arxiv_2512_18837.chiSqDiv_ouGaussianFlow_ne_top`,
  `Papers.arxiv_2512_18837.toReal_chiSqDiv_ouGaussianFlow`,
  `Papers.arxiv_2512_18837.ouHermiteOneLp`,
  `Papers.arxiv_2512_18837.norm_ouHermiteOneLp`,
  `Papers.arxiv_2512_18837.inner_densityFluctuationLp_ouHermiteOneLp`.
* `Papers.arxiv_2512_18837.exists_joint_kswgd_convergence_witness`.

## Source correspondence

* `main.tex`: Section 2.1,
  Section 3.1, Section 4.1, and Section 4.2.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators InnerProductSpace ENNReal NNReal Topology

namespace Papers.arxiv_2512_18837

/-! ### 1. Ornstein–Uhlenbeck Potential and First Hermite Eigenmode -/

section OrnsteinUhlenbeckGenerator

/-- Quadratic potential $V(x) = \frac{1}{2}\|x\|^2$ on `EuclideanSpace ℝ (Fin 1)` generating the
standard 1D Gaussian target $\pi = \mathcal{N}(0, 1)$. -/
noncomputable def ouPotential (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (1 / 2 : ℝ) * ‖x‖ ^ 2

/-- First Hermite polynomial observable $\phi_1(x) = \langle x, e_0 \rangle$ on
`EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def ouHermiteOne (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  ⟪x, EuclideanSpace.single 0 1⟫_ℝ

private lemma gradient_ouPotential (x : EuclideanSpace ℝ (Fin 1)) :
    gradient ouPotential x = x := by
  have hf : HasFDerivAt ouPotential (innerSL ℝ x) x := by
    convert ((hasFDerivAt_id x).norm_sq).const_mul (1 / 2 : ℝ) using 1
    · ext v
      simp [ouPotential]
    · ext v
      simp
  rw [gradient, hf.fderiv]
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).injective
  ext v
  simp [InnerProductSpace.toDual_apply_apply]

private lemma gradient_ouHermiteOne (x : EuclideanSpace ℝ (Fin 1)) :
    gradient ouHermiteOne x = EuclideanSpace.single 0 1 := by
  have hf : HasFDerivAt ouHermiteOne
      (innerSL ℝ (EuclideanSpace.single (0 : Fin 1) 1)) x := by
    have hlin : ouHermiteOne = innerSL ℝ (EuclideanSpace.single (0 : Fin 1) 1) := by
      ext y
      simp [ouHermiteOne, real_inner_comm]
    rw [hlin]
    exact ContinuousLinearMap.hasFDerivAt _
  rw [gradient, hf.fderiv]
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).injective
  ext v
  simp [InnerProductSpace.toDual_apply_apply, real_inner_comm]

private lemma euclideanLaplacian_ouHermiteOne (x : EuclideanSpace ℝ (Fin 1)) :
    euclideanLaplacian ouHermiteOne x = 0 := by
  rw [euclideanLaplacian_def, Fin.sum_univ_one]
  have hconst : (fun y : EuclideanSpace ℝ (Fin 1) ↦
      fderiv ℝ ouHermiteOne y (EuclideanSpace.single 0 1)) = fun _ ↦ (1 : ℝ) := by
    ext y
    have hf : HasFDerivAt ouHermiteOne
        (innerSL ℝ (EuclideanSpace.single (0 : Fin 1) 1)) y := by
      have hlin : ouHermiteOne = innerSL ℝ (EuclideanSpace.single (0 : Fin 1) 1) := by
        ext z
        simp [ouHermiteOne, real_inner_comm]
      rw [hlin]
      exact ContinuousLinearMap.hasFDerivAt _
    rw [hf.fderiv]
    simp
  rw [hconst]
  simp

/-- **Exact Hermite eigenvalue equation**: for the 1D Ornstein–Uhlenbeck potential
$V(x) = \frac{1}{2}\|x\|^2$, the first Hermite mode $\phi_1(x) = \langle x, e_0 \rangle$ is an
exact eigenfunction of $\mathcal{L}_V$ with eigenvalue $\lambda_1 = 1$:
$\mathcal{L}_V \phi_1(x) = \phi_1(x)$. -/
theorem langevinGenerator_ouHermiteOne (x : EuclideanSpace ℝ (Fin 1)) :
    langevinGenerator ouPotential ouHermiteOne x = ouHermiteOne x := by
  rw [langevinGenerator_def, euclideanLaplacian_ouHermiteOne, gradient_ouPotential,
    gradient_ouHermiteOne, ouHermiteOne]
  ring

/-- **Kolmogorov backward action on $\phi_1$**:
$\mathcal{A}_{-\nabla V, \sqrt{2}I_1} \phi_1(x) = -\phi_1(x)$. -/
theorem kolmogorovBackwardOp_ouHermiteOne (x : EuclideanSpace ℝ (Fin 1)) :
    kolmogorovBackwardOp (fun y ↦ -gradient ouPotential y)
      (fun _ ↦ Real.sqrt 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ouHermiteOne x =
      -ouHermiteOne x := by
  rw [kolmogorovBackwardOp_langevin_eq_neg, langevinGenerator_ouHermiteOne]

end OrnsteinUhlenbeckGenerator

/-! ### 2. Exact Ornstein–Uhlenbeck Gaussian Trajectories and Joint Hypothesis Witness -/

section OrnsteinUhlenbeckFlow

/-- Ornstein–Uhlenbeck probability measure trajectory $\mu_t := \mathcal{N}(e^{-c t}, 1)$ on
$\mathbb{R}$ converging toward the standard Gaussian target $\pi = \mathcal{N}(0, 1)$. -/
noncomputable def ouGaussianFlow (c t : ℝ) : Measure ℝ :=
  gaussianReal (Real.exp (-c * t)) 1

/-- Exact KL divergence along the Ornstein–Uhlenbeck flow:
$\mathrm{KL}(\mathcal{N}(e^{-ct}, 1) \Vert \mathcal{N}(0, 1)) = \frac{1}{2} e^{-2ct}$. -/
theorem toReal_klDiv_ouGaussianFlow (c t : ℝ) :
    (InformationTheory.klDiv (ouGaussianFlow c t) (gaussianReal 0 1)).toReal =
      (1 / 2 : ℝ) * Real.exp (-2 * c * t) := by
  rw [ouGaussianFlow, InformationTheory.toReal_klDiv_gaussianReal_same_var _ 0 one_ne_zero]
  simp only [NNReal.coe_one, sub_zero, mul_one]
  rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (-c * t) = -2 * c * t by push_cast; ring]
  ring

/-- Non-degeneracy: at every time $t \in \mathbb{R}$, $\mu_t = \mathcal{N}(e^{-ct}, 1) \ne
\mathcal{N}(0, 1) = \pi$. -/
theorem ouGaussianFlow_ne_target (c t : ℝ) :
    ouGaussianFlow c t ≠ gaussianReal 0 1 := by
  intro heq
  have h0 : (InformationTheory.klDiv (ouGaussianFlow c t) (gaussianReal 0 1)).toReal = 0 := by
    rw [heq, InformationTheory.klDiv_self, ENNReal.toReal_zero]
  rw [toReal_klDiv_ouGaussianFlow] at h0
  have hpos : 0 < (1 / 2 : ℝ) * Real.exp (-2 * c * t) := by positivity
  linarith

/-- Exact time derivative of KL divergence along the Ornstein–Uhlenbeck flow:
$\frac{\mathrm{d}}{\mathrm{d}t}\mathrm{KL}(\mu_t \Vert \pi) = -c e^{-2ct}$. -/
theorem hasDerivAt_toReal_klDiv_ouGaussianFlow (c t : ℝ) :
    HasDerivAt
      (fun s ↦ (InformationTheory.klDiv (ouGaussianFlow c s) (gaussianReal 0 1)).toReal)
      (-c * Real.exp (-2 * c * t)) t := by
  have hfun :
      (fun s ↦ (InformationTheory.klDiv (ouGaussianFlow c s) (gaussianReal 0 1)).toReal) =
        fun s ↦ (1 / 2 : ℝ) * Real.exp (-2 * c * s) :=
    funext (toReal_klDiv_ouGaussianFlow c)
  rw [hfun]
  have hd : HasDerivAt (fun s : ℝ ↦ -2 * c * s) (-2 * c) t := by
    simpa using (hasDerivAt_id t).const_mul (-2 * c : ℝ)
  convert (hd.exp).const_mul (1 / 2 : ℝ) using 1
  ring

/-- Closed-form Pearson $\chi^2$-divergence between $\mathcal{N}(m, 1)$ and $\mathcal{N}(0, 1)$:
$\chi^2(\mathcal{N}(m, 1) \Vert \mathcal{N}(0, 1)) = \mathrm{ENNReal.ofReal}(e^{m^2} - 1)$. -/
theorem chiSqDiv_gaussianReal_one_eq (m : ℝ) :
    InformationTheory.chiSqDiv (gaussianReal m 1) (gaussianReal 0 1) =
      ENNReal.ofReal (Real.exp (m ^ 2) - 1) := by
  have hμπ : gaussianReal m 1 ≪ gaussianReal 0 1 :=
    InformationTheory.gaussianReal_absolutelyContinuous_gaussianReal m 0 one_ne_zero one_ne_zero
  rw [InformationTheory.chiSqDiv_of_ac hμπ]
  have hrn_toReal : (fun x ↦ ((gaussianReal m 1).rnDeriv (gaussianReal 0 1) x).toReal)
      =ᵐ[gaussianReal 0 1] fun x ↦ Real.exp (m * x - m ^ 2 / 2) := by
    have hdiv : (gaussianReal m 1).rnDeriv (gaussianReal 0 1) =ᵐ[gaussianReal 0 1]
        fun x ↦ (gaussianReal m 1).rnDeriv volume x / (gaussianReal 0 1).rnDeriv volume x :=
      Measure.rnDeriv_eq_div (gaussianReal_absolutelyContinuous m one_ne_zero)
        (gaussianReal_absolutelyContinuous 0 one_ne_zero)
    have hπ_ac : gaussianReal 0 1 ≪ volume :=
      gaussianReal_absolutelyContinuous 0 one_ne_zero
    filter_upwards [hdiv, hπ_ac.ae_le (rnDeriv_gaussianReal m 1),
      hπ_ac.ae_le (rnDeriv_gaussianReal 0 1)] with x hx h1 h2
    have hp0 : 0 < gaussianPDFReal 0 1 x := gaussianPDFReal_pos 0 1 x one_ne_zero
    rw [hx, h1, h2, ENNReal.toReal_div, toReal_gaussianPDF, toReal_gaussianPDF]
    simp only [gaussianPDFReal_def, NNReal.coe_one, sub_zero, mul_one]
    rw [mul_div_mul_left _ _ (by positivity), ← Real.exp_sub]
    congr 1
    ring
  have hae_lint :
      (fun x ↦ ENNReal.ofReal ((((gaussianReal m 1).rnDeriv (gaussianReal 0 1) x).toReal - 1) ^ 2))
      =ᵐ[gaussianReal 0 1]
      fun x ↦ ENNReal.ofReal ((Real.exp (m * x - m ^ 2 / 2) - 1) ^ 2) := by
    filter_upwards [hrn_toReal] with x hx
    rw [hx]
  rw [lintegral_congr_ae hae_lint, gaussianReal_of_var_ne_zero 0 one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) (by fun_prop)]
  simp only [Pi.mul_apply]
  have hdecomp :
      (fun x ↦ gaussianPDFReal 0 1 x * (Real.exp (m * x - m ^ 2 / 2) - 1) ^ 2) =
      fun x ↦ (Real.exp (m ^ 2) * gaussianPDFReal (2 * m) 1 x -
        2 * gaussianPDFReal m 1 x) + gaussianPDFReal 0 1 x := by
    ext x
    have h1 : gaussianPDFReal 0 1 x * Real.exp (m * x - m ^ 2 / 2) =
        gaussianPDFReal m 1 x := by
      simp only [gaussianPDFReal_def, NNReal.coe_one, sub_zero, mul_one]
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    have h2 : gaussianPDFReal m 1 x * Real.exp (m * x - m ^ 2 / 2) =
        Real.exp (m ^ 2) * gaussianPDFReal (2 * m) 1 x := by
      simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one]
      calc (√(2 * Real.pi))⁻¹ * Real.exp (-(x - m) ^ 2 / 2) * Real.exp (m * x - m ^ 2 / 2)
          = (√(2 * Real.pi))⁻¹ *
              (Real.exp (-(x - m) ^ 2 / 2) * Real.exp (m * x - m ^ 2 / 2)) := by ring
        _ = (√(2 * Real.pi))⁻¹ * Real.exp (-(x - m) ^ 2 / 2 + (m * x - m ^ 2 / 2)) := by
              rw [← Real.exp_add]
        _ = Real.exp (m ^ 2) *
              ((√(2 * Real.pi))⁻¹ * Real.exp (-(x - 2 * m) ^ 2 / 2)) := by
              rw [show -(x - m) ^ 2 / 2 + (m * x - m ^ 2 / 2) =
                m ^ 2 + -(x - 2 * m) ^ 2 / 2 by ring, Real.exp_add]
              ring
    calc gaussianPDFReal 0 1 x * (Real.exp (m * x - m ^ 2 / 2) - 1) ^ 2
        = (gaussianPDFReal 0 1 x * Real.exp (m * x - m ^ 2 / 2)) *
            Real.exp (m * x - m ^ 2 / 2) -
          2 * (gaussianPDFReal 0 1 x * Real.exp (m * x - m ^ 2 / 2)) +
          gaussianPDFReal 0 1 x := by ring
      _ = (Real.exp (m ^ 2) * gaussianPDFReal (2 * m) 1 x -
            2 * gaussianPDFReal m 1 x) + gaussianPDFReal 0 1 x := by rw [h1, h2]
  have hint_vol : Integrable
      (fun x ↦ gaussianPDFReal 0 1 x * (Real.exp (m * x - m ^ 2 / 2) - 1) ^ 2) volume := by
    rw [hdecomp]
    exact (((integrable_gaussianPDFReal (2 * m) 1).const_mul (Real.exp (m ^ 2))).sub
      ((integrable_gaussianPDFReal m 1).const_mul 2)).add (integrable_gaussianPDFReal 0 1)
  have hval_vol :
      (∫ x, gaussianPDFReal 0 1 x * (Real.exp (m * x - m ^ 2 / 2) - 1) ^ 2) =
        Real.exp (m ^ 2) - 1 := by
    rw [hdecomp,
      integral_add
        (f := fun x ↦ Real.exp (m ^ 2) * gaussianPDFReal (2 * m) 1 x -
          2 * gaussianPDFReal m 1 x)
        (g := fun x ↦ gaussianPDFReal 0 1 x)
        (((integrable_gaussianPDFReal (2 * m) 1).const_mul (Real.exp (m ^ 2))).sub
          ((integrable_gaussianPDFReal m 1).const_mul 2))
        (integrable_gaussianPDFReal 0 1),
      integral_sub
        (f := fun x ↦ Real.exp (m ^ 2) * gaussianPDFReal (2 * m) 1 x)
        (g := fun x ↦ 2 * gaussianPDFReal m 1 x)
        ((integrable_gaussianPDFReal (2 * m) 1).const_mul (Real.exp (m ^ 2)))
        ((integrable_gaussianPDFReal m 1).const_mul 2),
      integral_const_mul, integral_const_mul,
      integral_gaussianPDFReal_eq_one (2 * m) one_ne_zero,
      integral_gaussianPDFReal_eq_one m one_ne_zero,
      integral_gaussianPDFReal_eq_one 0 one_ne_zero]
    ring
  have hlint_eq : (∫⁻ x, gaussianPDF 0 1 x *
      ENNReal.ofReal ((Real.exp (m * x - m ^ 2 / 2) - 1) ^ 2)) =
      ∫⁻ x, ENNReal.ofReal
        (gaussianPDFReal 0 1 x * (Real.exp (m * x - m ^ 2 / 2) - 1) ^ 2) := by
    refine lintegral_congr fun x ↦ ?_
    rw [gaussianPDF_def, ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 x)]
  rw [hlint_eq, ← ofReal_integral_eq_lintegral_ofReal hint_vol
    (ae_of_all _ fun x ↦ mul_nonneg (gaussianPDFReal_nonneg 0 1 x) (sq_nonneg _)), hval_vol]

/-- Finiteness of Pearson $\chi^2$-divergence along `ouGaussianFlow c t`. -/
theorem chiSqDiv_ouGaussianFlow_ne_top (c t : ℝ) :
    InformationTheory.chiSqDiv (ouGaussianFlow c t) (gaussianReal 0 1) ≠ ⊤ := by
  rw [ouGaussianFlow, chiSqDiv_gaussianReal_one_eq]
  exact ENNReal.ofReal_ne_top

/-- Exact real value of Pearson $\chi^2$-divergence along `ouGaussianFlow c t`:
$(\chi^2(\mathcal{N}(e^{-ct}, 1) \Vert \mathcal{N}(0, 1))).\mathrm{toReal} =
e^{e^{-2ct}} - 1$. -/
theorem toReal_chiSqDiv_ouGaussianFlow (c t : ℝ) :
    (InformationTheory.chiSqDiv (ouGaussianFlow c t) (gaussianReal 0 1)).toReal =
      Real.exp (Real.exp (-2 * c * t)) - 1 := by
  rw [ouGaussianFlow, chiSqDiv_gaussianReal_one_eq, ENNReal.toReal_ofReal]
  · congr 2
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  · have hge : 1 ≤ Real.exp (Real.exp (-c * t) ^ 2) :=
      Real.one_le_exp (sq_nonneg _)
    linarith

/-- Normalized first Hermite mode $\phi_1(x) = x$ in $L^2(\mathcal{N}(0, 1))$. -/
noncomputable def ouHermiteOneLp : Lp ℝ 2 (gaussianReal 0 1) :=
  (memLp_id_gaussianReal 2).toLp id

/-- The first Hermite mode $\phi_1(x) = x$ has unit $L^2(\mathcal{N}(0, 1))$ norm:
$\|\phi_1\|_{L^2(\mathcal{N}(0, 1))} = 1$. -/
theorem norm_ouHermiteOneLp : ‖ouHermiteOneLp‖ = 1 := by
  have hsq : ‖ouHermiteOneLp‖ ^ 2 = 1 := by
    have hae : (fun x : ℝ ↦ ‖(ouHermiteOneLp : ℝ → ℝ) x‖ ^ 2) =ᵐ[gaussianReal 0 1]
        fun x ↦ x ^ 2 := by
      filter_upwards [(memLp_id_gaussianReal (μ := 0) (v := 1) 2).coeFn_toLp] with x hx
      change ‖((memLp_id_gaussianReal (μ := 0) (v := 1) 2).toLp id : ℝ → ℝ) x‖ ^ 2 = x ^ 2
      rw [hx, id_eq, Real.norm_eq_abs, sq_abs]
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hae_inner :
        (fun x : ℝ ↦ ⟪(ouHermiteOneLp : ℝ → ℝ) x, (ouHermiteOneLp : ℝ → ℝ) x⟫_ℝ)
        =ᵐ[gaussianReal 0 1] fun x ↦ x ^ 2 := by
      filter_upwards [hae] with x hx
      rw [real_inner_self_eq_norm_sq, hx]
    rw [integral_congr_ae hae_inner]
    have hvar := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id.aemeasurable] at hvar
    simp only [id_eq, integral_id_gaussianReal, sub_zero, NNReal.coe_one] at hvar
    exact hvar
  nlinarith [norm_nonneg ouHermiteOneLp]

/-- Exact modal projection inner product along the Ornstein–Uhlenbeck flow:
$\langle f_t, \phi_1 \rangle_{L^2(\mathcal{N}(0, 1))} = e^{-c t}$ for
$\mu_t = \mathcal{N}(e^{-c t}, 1)$. -/
theorem inner_densityFluctuationLp_ouHermiteOneLp (c t : ℝ) :
    ⟪densityFluctuationLp (chiSqDiv_ouGaussianFlow_ne_top c t), ouHermiteOneLp⟫_ℝ =
      Real.exp (-c * t) := by
  have hne :
      InformationTheory.chiSqDiv (gaussianReal (Real.exp (-c * t)) 1) (gaussianReal 0 1) ≠ ⊤ :=
    chiSqDiv_ouGaussianFlow_ne_top c t
  rw [L2.inner_def]
  have hae : (fun x : ℝ ↦
      ⟪(densityFluctuationLp (chiSqDiv_ouGaussianFlow_ne_top c t) : ℝ → ℝ) x,
        (ouHermiteOneLp : ℝ → ℝ) x⟫_ℝ) =ᵐ[gaussianReal 0 1]
      fun x ↦
        ((gaussianReal (Real.exp (-c * t)) 1).rnDeriv (gaussianReal 0 1) x).toReal * x - x := by
    filter_upwards [densityFluctuationLp_ae_eq (chiSqDiv_ouGaussianFlow_ne_top c t),
      (memLp_id_gaussianReal (μ := 0) (v := 1) 2).coeFn_toLp] with x hfx hx1
    change ⟪(densityFluctuationLp (chiSqDiv_ouGaussianFlow_ne_top c t) : ℝ → ℝ) x,
      ((memLp_id_gaussianReal (μ := 0) (v := 1) 2).toLp id : ℝ → ℝ) x⟫_ℝ = _
    rw [hfx, hx1, densityFluctuation_def, ouGaussianFlow, id_eq, RCLike.inner_apply, conj_trivial]
    ring
  rw [integral_congr_ae hae]
  have h1 : Integrable
      (fun x : ℝ ↦
        ((gaussianReal (Real.exp (-c * t)) 1).rnDeriv (gaussianReal 0 1) x).toReal * x)
      (gaussianReal 0 1) :=
    (InformationTheory.memLp_two_rnDeriv_of_chiSqDiv_ne_top hne).integrable_mul
      (p := 2) (q := 2) (memLp_id_gaussianReal (μ := 0) (v := 1) 2)
  have h2 : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable one_le_two
  rw [integral_sub h1 h2,
    ← InformationTheory.integral_eq_integral_toReal_rnDeriv_mul_of_chiSqDiv_ne_top hne,
    integral_id_gaussianReal, integral_id_gaussianReal, sub_zero]

/-- **Joint intended-domain consistency witness**: on the canonical 1D Gaussian target
$\pi = \mathcal{N}(0, 1)$ with non-stationary Ornstein–Uhlenbeck trajectory
$\mu_t = \mathcal{N}(e^{-t/2}, 1)$ ($\mu_t \ne \pi$,
$\mathrm{KL}(\mu_0 \Vert \pi) = \frac{1}{2} > 0$), identity generator $L = \mathrm{id}$, unit first
Hermite eigenmode $\phi_1(x) = x$, estimated eigenpair
$(\widehat{\lambda}_1, \widehat{\phi}_1) = (2, \phi_1)$, uniform spectral tail bound
$\eta_1 = \sqrt{e^1 - 2} > 0$, and operator approximation error
$\varepsilon_1 = \frac{1}{2} \in (0, 1)$, all hypotheses of `HasDissipationIdentity`,
`HasUniformSpectralTailBound`, and `HasControlledApproxError` (hence Proposition 4.3 and
Theorem 4.8) hold simultaneously. -/
theorem exists_joint_kswgd_convergence_witness :
    ∃ (π : Measure ℝ) (_ : IsProbabilityMeasure π)
      (μ : ℝ → Measure ℝ) (_ : ∀ t, IsProbabilityMeasure (μ t))
      (L : Lp ℝ 2 π →ₗ[ℝ] Lp ℝ 2 π)
      (ϕ : ℕ → Lp ℝ 2 π) (lamHat : ℕ → ℝ) (phiHat : ℕ → Lp ℝ 2 π)
      (η_1 ε_1 : ℝ),
      (∀ t ≥ 0, μ t ≠ π) ∧
      0 < (InformationTheory.klDiv (μ 0) π).toReal ∧
      0 < η_1 ∧
      0 < ε_1 ∧ ε_1 < 1 ∧
      HasDissipationIdentity π μ
        { toFun := approxTruncatedInverseOp lamHat phiHat 1
          map_add' := fun f g ↦ by
            simp only [approxTruncatedInverseOp_def, inner_add_left, add_smul, smul_add,
              Finset.sum_add_distrib]
          map_smul' := fun c f ↦ by
            simp only [approxTruncatedInverseOp_def, real_inner_smul_left, RingHom.id_apply,
              Finset.smul_sum, smul_smul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [mul_left_comm] } L ∧
      HasUniformSpectralTailBound π μ ϕ 1 η_1 ∧
      HasControlledApproxError π μ L ϕ lamHat phiHat 1 ε_1 := by
  let π : Measure ℝ := gaussianReal 0 1
  let μ : ℝ → Measure ℝ := ouGaussianFlow (1 / 2)
  let L : Lp ℝ 2 π →ₗ[ℝ] Lp ℝ 2 π := LinearMap.id
  let ϕ : ℕ → Lp ℝ 2 π := fun k ↦ if k = 1 then ouHermiteOneLp else 0
  let lamHat : ℕ → ℝ := fun _ ↦ 2
  let phiHat : ℕ → Lp ℝ 2 π := fun k ↦ if k = 1 then ouHermiteOneLp else 0
  let η_1 : ℝ := Real.sqrt (Real.exp 1 - 2)
  let ε_1 : ℝ := 1 / 2
  have hπ_prob : IsProbabilityMeasure π := by dsimp [π]; infer_instance
  have hμ_prob : ∀ t, IsProbabilityMeasure (μ t) := fun t ↦ by
    dsimp [μ]; unfold ouGaussianFlow; infer_instance
  have hproj_eq : ∀ f : Lp ℝ 2 π,
      spectralProjector ϕ 1 f = ⟪f, ouHermiteOneLp⟫_ℝ • ouHermiteOneLp := by
    intro f
    rw [spectralProjector_def]
    set v : Lp ℝ 2 π := ⟪f, ouHermiteOneLp⟫_ℝ • ouHermiteOneLp
    have hmem : v ∈ spectralSubspace ϕ 1 :=
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, ⟨le_rfl, le_rfl⟩, by simp [ϕ]⟩)
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem fun w hw ↦ ?_
    rw [spectralSubspace_def] at hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
        rcases hx with ⟨j, hj, rfl⟩
        rcases Set.mem_Icc.mp hj with ⟨hj1, hj2⟩
        have hj_eq : j = 1 := by omega
        subst hj_eq
        simp only [ϕ, ↓reduceIte, v]
        rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq ouHermiteOneLp,
          norm_ouHermiteOneLp, one_pow, mul_one, sub_self]
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
    | smul c x _ hx => rw [real_inner_smul_right, hx, mul_zero]
  refine ⟨π, hπ_prob, μ, hμ_prob, L, ϕ, lamHat, phiHat, η_1, ε_1,
    fun t _ ↦ ouGaussianFlow_ne_target (1 / 2) t, ?_, ?_, by norm_num [ε_1], by norm_num [ε_1],
    ?_, ?_, ?_⟩
  · rw [toReal_klDiv_ouGaussianFlow (1 / 2) 0]
    norm_num
  · have hexp1 : 2 < Real.exp 1 := by
      have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
      linarith
    exact Real.sqrt_pos.mpr (by linarith)
  · refine ⟨fun t _ ↦ chiSqDiv_ouGaussianFlow_ne_top (1 / 2) t, ?_, ?_⟩
    · have hfun : (fun t ↦ (InformationTheory.klDiv (μ t) π).toReal) =
          fun t ↦ (1 / 2 : ℝ) * Real.exp (-2 * (1 / 2) * t) :=
        funext (toReal_klDiv_ouGaussianFlow (1 / 2))
      rw [hfun]
      fun_prop
    · intro t _
      set f := densityFluctuationLp (chiSqDiv_ouGaussianFlow_ne_top (1 / 2) t)
      have hval :
          -⟪f, L (approxTruncatedInverseOp lamHat phiHat 1 f)⟫_ℝ =
            -(1 / 2 : ℝ) * Real.exp (-2 * (1 / 2) * t) := by
        simp only [L, LinearMap.id_apply, approxTruncatedInverseOp_def, Finset.Icc_self,
          Finset.sum_singleton, lamHat, phiHat, ↓reduceIte, real_inner_smul_right]
        rw [inner_densityFluctuationLp_ouHermiteOneLp (1 / 2) t, ← Real.exp_add,
          show -(1 / 2) * t + -(1 / 2) * t = -2 * (1 / 2) * t by ring]
        ring
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [hval]
      exact (hasDerivAt_toReal_klDiv_ouGaussianFlow (1 / 2) t).hasDerivWithinAt
  · refine ⟨Real.sqrt_nonneg _, fun t ht hχ ↦ ?_⟩
    set f := densityFluctuationLp hχ
    have hpyth := norm_sq_eq_spectralProjector_add_tail_sq ϕ 1 f
    have hproj_norm : ‖spectralProjector ϕ 1 f‖ ^ 2 = Real.exp (-t) := by
      rw [hproj_eq f, norm_smul, norm_ouHermiteOneLp, mul_one, Real.norm_eq_abs, sq_abs,
        inner_densityFluctuationLp_ouHermiteOneLp (1 / 2) t, ← Real.exp_nat_mul,
        show ((2 : ℕ) : ℝ) * (-(1 / 2) * t) = -t by push_cast; ring]
    have hf_norm : ‖f‖ ^ 2 = Real.exp (Real.exp (-t)) - 1 := by
      rw [norm_sq_densityFluctuationLp_eq_toReal_chiSqDiv hχ,
        toReal_chiSqDiv_ouGaussianFlow (1 / 2) t, show -2 * (1 / 2) * t = -t by ring]
    set u := Real.exp (-t)
    have hu_nonneg : 0 ≤ u := Real.exp_nonneg _
    have hu_le_one : u ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hconv : Real.exp u - 1 - u ≤ Real.exp 1 - 2 := by
      have hlin : Real.exp ((1 - u) * (0 : ℝ) + u * (1 : ℝ)) ≤
          (1 - u) * Real.exp 0 + u * Real.exp 1 :=
        convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _)
          (sub_nonneg.mpr hu_le_one) hu_nonneg (sub_add_cancel 1 u)
      simp only [mul_zero, zero_add, mul_one, Real.exp_zero] at hlin
      have hexp2 : 0 ≤ Real.exp 1 - 2 := by
        have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
        linarith
      nlinarith
    have htail_sq : spectralTailError ϕ 1 f ^ 2 ≤ η_1 ^ 2 := by
      rw [Real.sq_sqrt (by
        have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
        linarith)]
      linarith
    have habs := Real.sqrt_le_sqrt htail_sq
    rwa [Real.sqrt_sq (spectralTailError_nonneg ϕ 1 f),
      Real.sqrt_sq (Real.sqrt_nonneg _)] at habs
  · refine ⟨by norm_num [ε_1], by norm_num [ε_1], fun t _ hχ ↦ ?_⟩
    set f := densityFluctuationLp hχ
    have herr : approxErrorOp L ϕ lamHat phiHat 1 f =
        -(1 / 2 : ℝ) • spectralProjector ϕ 1 f := by
      rw [approxErrorOp_def, hproj_eq f]
      simp only [L, LinearMap.id_apply, approxTruncatedInverseOp_def, Finset.Icc_self,
        Finset.sum_singleton, lamHat, phiHat, ↓reduceIte]
      module
    rw [herr, real_inner_smul_right, inner_spectralProjector_self_eq_norm_sq, abs_mul,
      abs_of_nonpos (by norm_num), neg_neg, abs_of_nonneg (sq_nonneg _)]
    have hle : ‖spectralProjector ϕ 1 f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
      linarith [norm_sq_eq_spectralProjector_add_tail_sq ϕ 1 f,
        sq_nonneg (spectralTailError ϕ 1 f)]
    dsimp only [ε_1]
    linarith

end OrnsteinUhlenbeckFlow

end Papers.arxiv_2512_18837
