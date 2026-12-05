module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanchao Xu, Fengyi Li, Masahiro Fujisawa,
   Xiaoyuan Cheng, Youssef Marzouk, Isao Ishikawa, "Generative Modeling through Koopman Spectral
   Analysis: An Operator-Theoretic Perspective", arXiv:2512.18837 (v3),
   https://arxiv.org/abs/2512.18837. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.Gaussian
public import Papers.arxiv_2512_18837.ContinuousConvergence

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Discrete-Time Linear Convergence of KSWGD via Approximate Gradient Flow

This module formalizes the discrete-time Approximate Gradient Flow (AGF) convergence analysis of
Koopman Spectral Wasserstein Gradient Descent (KSWGD):
1. **AGF parameters and approximate $\chi^2$-gradient flow**: `agfDissipationRate` ($\alpha = 1 -
   \varepsilon_r$), `agfBiasFloor` ($\beta = \eta_r^2$), `IsApproximateChiSqGradientFlow`, and
   `kswgdPushforwardStep` ($\mu_{t+1} = (\mathrm{I} + h \widehat{v}_t)_\# \mu_t$ with
   $\widehat{v}_t = -\nabla \widehat{\mathcal{K}}_r(\mathrm{d}\mu_t/\mathrm{d}\pi)$).
2. **One-step and iterated geometric convergence**: `discrete_kswgd_one_step_kl_bound`
   ($\mathrm{KL}(\mu_{t+1} \Vert \pi) \le (1 - \alpha h)\mathrm{KL}(\mu_t \Vert \pi) + h\beta +
   C h^2$), `discrete_kswgd_linear_convergence_sharp`, and `discrete_kswgd_linear_convergence`
   ($\mathrm{KL}(\mu_T \Vert \pi) \le (1 - \alpha h)^T \mathrm{KL}(\mu_0 \Vert \pi) +
   \frac{\beta}{\alpha} + \frac{C}{\alpha} h$).
3. **Continuous-time scaling limit**: `tendsto_discrete_kswgd_bound_continuous` showing that
   under $h_T = t / T \to 0$, the discrete geometric bound recovers the continuous-time exponential
   bound of Theorem 4.8.
4. **Gaussian sign-convention verification**: `gaussian_ascent_sign_violates_decay` and
   `gaussian_descent_sign_satisfies_decay` contrasting $(\mathrm{I} - h \widehat{v}_0)_\# \mu_0$
   and $(\mathrm{I} + h \widehat{v}_0)_\# \mu_0$ for $\widehat{v}_0 =
   -\nabla \widehat{\mathcal{K}}_r(\mathrm{d}\mu_0/\mathrm{d}\pi)$ on $\mathcal{N}(1, 1)$ vs
   $\mathcal{N}(0, 1)$.

## Main declarations

* `Papers.arxiv_2512_18837.agfDissipationRate`,
  `Papers.arxiv_2512_18837.agfBiasFloor`,
  `Papers.arxiv_2512_18837.IsApproximateChiSqGradientFlow`,
  `Papers.arxiv_2512_18837.kswgdPushforwardStep`.
* `Papers.arxiv_2512_18837.discrete_kswgd_one_step_kl_bound`,
  `Papers.arxiv_2512_18837.discrete_kswgd_linear_convergence_sharp`,
  `Papers.arxiv_2512_18837.discrete_kswgd_linear_convergence`,
  `Papers.arxiv_2512_18837.tendsto_discrete_kswgd_bound_continuous`.
* `Papers.arxiv_2512_18837.gaussian_ascent_sign_violates_decay`,
  `Papers.arxiv_2512_18837.gaussian_descent_sign_satisfies_decay`.

## Source correspondence

* `main.tex`: Section 3.3 (Eq. (9) `\label{eq:kswgd_update}`), Section 4.2
  (`\label{sec:discrete_agf}`, Corollary 4.10 `\label{cor:discrete_convergence}`,
  Eq. (14) `\label{eq:disc_iter}`, Remarks 4.11 and 4.12).
* `supplementary.tex`: Proof of Corollary 4.10.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators InnerProductSpace ENNReal NNReal Topology

namespace Papers.arxiv_2512_18837

/-! ### 1. Approximate Gradient Flow Parameters and Discrete KSWGD Step -/

section DiscreteAGF

/-- Effective AGF dissipation rate $\alpha := 1 - \varepsilon_r$. -/
def agfDissipationRate (ε_r : ℝ) : ℝ := 1 - ε_r

/-- Definitional unfolding of `agfDissipationRate`. -/
theorem agfDissipationRate_def (ε_r : ℝ) : agfDissipationRate ε_r = 1 - ε_r := rfl

/-- Effective AGF asymptotic bias floor $\beta := \eta_r^2$. -/
def agfBiasFloor (η_r : ℝ) : ℝ := η_r ^ 2

/-- Definitional unfolding of `agfBiasFloor`. -/
theorem agfBiasFloor_def (η_r : ℝ) : agfBiasFloor η_r = η_r ^ 2 := rfl

/-- Discrete KSWGD pushforward measure update $\mu_{t+1} = (\mathrm{I} + h \widehat{v}_t)_\# \mu_t$
along the descent velocity field $\widehat{v}_t(x) = -g_t(x)$ where
$g_t = \nabla \widehat{\mathcal{K}}_r(\mathrm{d}\mu_t/\mathrm{d}\pi)$. -/
noncomputable def kswgdPushforwardStep {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (vHat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (h : ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  μ.map (fun x ↦ x + h • vHat x)

/-- Definitional unfolding of `kswgdPushforwardStep`. -/
theorem kswgdPushforwardStep_def {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (vHat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (h : ℝ) :
    kswgdPushforwardStep μ vHat h = μ.map (fun x ↦ x + h • vHat x) := rfl

/-- Discrete-time $(\alpha, \beta)$-approximate $\chi^2$-gradient flow condition for a sequence
of probability measures $(\mu_t)_{t \in \mathbb{N}}$ with respect to $\pi$. -/
structure IsApproximateChiSqGradientFlow {X : Type*} [MeasurableSpace X]
    (π : Measure X) [IsProbabilityMeasure π]
    (μ : ℕ → Measure X) [∀ t, IsProbabilityMeasure (μ t)]
    (KHat L : Lp ℝ 2 π →ₗ[ℝ] Lp ℝ 2 π) (α β : ℝ) : Prop where
  /-- Strict positivity of the dissipation rate $\alpha$. -/
  alpha_pos : 0 < α
  /-- Nonnegativity of the bias floor $\beta$. -/
  beta_nonneg : 0 ≤ β
  /-- Finiteness of $\chi^2(\mu_t \Vert \pi)$ at every discrete iteration $t \in \mathbb{N}$. -/
  chiSq_ne_top : ∀ t : ℕ, InformationTheory.chiSqDiv (μ t) π ≠ ⊤
  /-- Directional $\chi^2$-dissipation bound at every iteration $t \in \mathbb{N}$. -/
  dissipation_le : ∀ t : ℕ,
    -⟪densityFluctuationLp (chiSq_ne_top t), L (KHat (densityFluctuationLp (chiSq_ne_top t)))⟫_ℝ ≤
      -α * (InformationTheory.chiSqDiv (μ t) π).toReal + β

/-- Any discrete sequence $(\mu_t)_{t \in \mathbb{N}}$ satisfying the spectral tail bound $\eta_r$
and operator approximation error bound $\varepsilon_r < 1$ is an
$(\alpha, \beta)$-approximate $\chi^2$-gradient flow with $\alpha = 1 - \varepsilon_r$ and
$\beta = \eta_r^2$. -/
theorem isApproximateChiSqGradientFlow_of_spectral_bounds {X : Type*} [MeasurableSpace X]
    {π : Measure X} [IsProbabilityMeasure π]
    {μ : ℕ → Measure X} [∀ t, IsProbabilityMeasure (μ t)]
    {L : Lp ℝ 2 π →ₗ[ℝ] Lp ℝ 2 π}
    {ϕ : ℕ → Lp ℝ 2 π} {lamHat : ℕ → ℝ} {phiHat : ℕ → Lp ℝ 2 π}
    {r : ℕ} {η_r ε_r : ℝ}
    (hχ : ∀ t : ℕ, InformationTheory.chiSqDiv (μ t) π ≠ ⊤)
    (htail : ∀ t : ℕ, spectralTailError ϕ r (densityFluctuationLp (hχ t)) ≤ η_r)
    (hε_lt : ε_r < 1)
    (happrox : ∀ t : ℕ,
      |⟪densityFluctuationLp (hχ t),
        approxErrorOp L ϕ lamHat phiHat r (densityFluctuationLp (hχ t))⟫_ℝ| ≤
        ε_r * ‖densityFluctuationLp (hχ t)‖ ^ 2) :
    IsApproximateChiSqGradientFlow π μ
      { toFun := approxTruncatedInverseOp lamHat phiHat r
        map_add' := fun f g ↦ by
          simp only [approxTruncatedInverseOp_def, inner_add_left, add_smul, smul_add,
            Finset.sum_add_distrib]
        map_smul' := fun c f ↦ by
          simp only [approxTruncatedInverseOp_def, real_inner_smul_left, RingHom.id_apply,
            Finset.smul_sum, smul_smul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [mul_left_comm] }
      L (agfDissipationRate ε_r) (agfBiasFloor η_r) where
  alpha_pos := sub_pos.mpr hε_lt
  beta_nonneg := sq_nonneg η_r
  chiSq_ne_top := hχ
  dissipation_le t := by
    set f := densityFluctuationLp (hχ t)
    have hpert : L (approxTruncatedInverseOp lamHat phiHat r f) =
        spectralProjector ϕ r f + approxErrorOp L ϕ lamHat phiHat r f :=
      generator_comp_approxTruncatedInverseOp_eq L ϕ lamHat phiHat r f
    change -⟪f, L (approxTruncatedInverseOp lamHat phiHat r f)⟫_ℝ ≤
      -agfDissipationRate ε_r * (InformationTheory.chiSqDiv (μ t) π).toReal + agfBiasFloor η_r
    rw [hpert, inner_add_right, inner_spectralProjector_self_eq_norm_sq,
      agfDissipationRate_def, agfBiasFloor_def]
    have herr_neg : -⟪f, approxErrorOp L ϕ lamHat phiHat r f⟫_ℝ ≤ ε_r * ‖f‖ ^ 2 :=
      (neg_le_abs _).trans (happrox t)
    have hpyth := norm_sq_eq_spectralProjector_add_tail_sq ϕ r f
    have htail_sq : spectralTailError ϕ r f ^ 2 ≤ η_r ^ 2 :=
      pow_le_pow_left₀ (spectralTailError_nonneg ϕ r f) (htail t) 2
    have hnorm_chi : ‖f‖ ^ 2 = (InformationTheory.chiSqDiv (μ t) π).toReal :=
      norm_sq_densityFluctuationLp_eq_toReal_chiSqDiv (hχ t)
    nlinarith

/-! ### 2. One-Step and Iterated Discrete Linear Convergence -/

variable {X : Type*} [MeasurableSpace X]

/-- **One-step discrete KL recursion**: for step size $h > 0$, combining the second-order step
expansion $\mathrm{KL}(\mu_{t+1} \Vert \pi) - \mathrm{KL}(\mu_t \Vert \pi) \le
-h \langle f_t, \mathcal{L}\widehat{\mathcal{K}}_r f_t \rangle_{L^2(\pi)} + C h^2$, the
$(\alpha, \beta)$-approximate $\chi^2$-gradient flow bound, and
$\chi^2(\mu_t \Vert \pi) \ge \mathrm{KL}(\mu_t \Vert \pi)$ yields
$\mathrm{KL}(\mu_{t+1} \Vert \pi) \le (1 - \alpha h)\mathrm{KL}(\mu_t \Vert \pi) + h\beta + C h^2$.
-/
theorem discrete_kswgd_one_step_kl_bound
    {π : Measure X} [IsProbabilityMeasure π]
    {μ : ℕ → Measure X} [∀ t, IsProbabilityMeasure (μ t)]
    {KHat L : Lp ℝ 2 π →ₗ[ℝ] Lp ℝ 2 π} {α β C h : ℝ}
    (hagf : IsApproximateChiSqGradientFlow π μ KHat L α β)
    (hh : 0 < h) (t : ℕ)
    (hstep :
      (InformationTheory.klDiv (μ (t + 1)) π).toReal -
        (InformationTheory.klDiv (μ t) π).toReal ≤
        -h * ⟪densityFluctuationLp (hagf.chiSq_ne_top t),
          L (KHat (densityFluctuationLp (hagf.chiSq_ne_top t)))⟫_ℝ + C * h ^ 2) :
    (InformationTheory.klDiv (μ (t + 1)) π).toReal ≤
      (1 - α * h) * (InformationTheory.klDiv (μ t) π).toReal + h * β + C * h ^ 2 := by
  have hdiss := hagf.dissipation_le t
  have hkl_chi := toReal_klDiv_le_toReal_chiSqDiv (hagf.chiSq_ne_top t)
  have h1 : -h * ⟪densityFluctuationLp (hagf.chiSq_ne_top t),
      L (KHat (densityFluctuationLp (hagf.chiSq_ne_top t)))⟫_ℝ ≤
      h * (-α * (InformationTheory.chiSqDiv (μ t) π).toReal + β) := by
    have := mul_le_mul_of_nonneg_left hdiss hh.le
    linarith
  have h2 : -α * (InformationTheory.chiSqDiv (μ t) π).toReal ≤
      -α * (InformationTheory.klDiv (μ t) π).toReal :=
    mul_le_mul_of_nonpos_left hkl_chi (by linarith [hagf.alpha_pos])
  have h3 : h * (-α * (InformationTheory.chiSqDiv (μ t) π).toReal + β) ≤
      h * (-α * (InformationTheory.klDiv (μ t) π).toReal + β) :=
    mul_le_mul_of_nonneg_left (by linarith) hh.le
  linarith

/-- **Sharp finite-$T$ geometric recursion**: if a sequence $(u_t)_{t \in \mathbb{N}}$
satisfies $u_{t+1} \le (1 - \alpha h) u_t + h\beta + C h^2$ for all $t < T$ with $\alpha > 0$
and $\alpha h \le 1$, then
$u_T \le (1 - \alpha h)^T u_0 + \left(\frac{\beta}{\alpha} + \frac{C}{\alpha} h\right)
\bigl(1 - (1 - \alpha h)^T\bigr)$. -/
theorem discrete_geometric_recursion_sharp {u : ℕ → ℝ} {α β C h : ℝ}
    (hα : 0 < α) (hαh : α * h ≤ 1)
    (hrec : ∀ t : ℕ, u (t + 1) ≤ (1 - α * h) * u t + h * β + C * h ^ 2) (T : ℕ) :
    u T ≤ (1 - α * h) ^ T * u 0 +
      (β / α + (C / α) * h) * (1 - (1 - α * h) ^ T) := by
  have hρ_nonneg : 0 ≤ 1 - α * h := sub_nonneg.mpr hαh
  induction T with
  | zero => simp
  | succ n ih =>
      have hstep := hrec n
      have hmul : (1 - α * h) * u n ≤
          (1 - α * h) * ((1 - α * h) ^ n * u 0 +
            (β / α + (C / α) * h) * (1 - (1 - α * h) ^ n)) :=
        mul_le_mul_of_nonneg_left ih hρ_nonneg
      have halg : (1 - α * h) * ((1 - α * h) ^ n * u 0 +
          (β / α + (C / α) * h) * (1 - (1 - α * h) ^ n)) + h * β + C * h ^ 2 =
          (1 - α * h) ^ (n + 1) * u 0 +
            (β / α + (C / α) * h) * (1 - (1 - α * h) ^ (n + 1)) := by
        rw [pow_succ']
        field_simp [hα.ne']
        ring
      linarith

/-- **Discrete-time linear convergence of KSWGD**: under the conditions of
`discrete_kswgd_one_step_kl_bound` with $0 < h < 1/\alpha$, $\beta \ge 0$, and $C \ge 0$,
the discrete KSWGD iterates satisfy
$\mathrm{KL}(\mu_T \Vert \pi) \le (1 - \alpha h)^T \mathrm{KL}(\mu_0 \Vert \pi) +
\frac{\beta}{\alpha} + \frac{C}{\alpha} h$ for every $T \in \mathbb{N}$. -/
theorem discrete_kswgd_linear_convergence
    {π : Measure X} [IsProbabilityMeasure π]
    {μ : ℕ → Measure X} [∀ t, IsProbabilityMeasure (μ t)]
    {KHat L : Lp ℝ 2 π →ₗ[ℝ] Lp ℝ 2 π} {α β C h : ℝ}
    (hagf : IsApproximateChiSqGradientFlow π μ KHat L α β)
    (hh : 0 < h) (hαh : α * h < 1) (hC : 0 ≤ C)
    (hstep : ∀ t : ℕ,
      (InformationTheory.klDiv (μ (t + 1)) π).toReal -
        (InformationTheory.klDiv (μ t) π).toReal ≤
        -h * ⟪densityFluctuationLp (hagf.chiSq_ne_top t),
          L (KHat (densityFluctuationLp (hagf.chiSq_ne_top t)))⟫_ℝ + C * h ^ 2)
    (T : ℕ) :
    (InformationTheory.klDiv (μ T) π).toReal ≤
      (1 - α * h) ^ T * (InformationTheory.klDiv (μ 0) π).toReal +
        β / α + (C / α) * h := by
  have hsharp := discrete_geometric_recursion_sharp
    (u := fun t ↦ (InformationTheory.klDiv (μ t) π).toReal) (β := β) (C := C)
    hagf.alpha_pos hαh.le
    (fun t ↦ discrete_kswgd_one_step_kl_bound hagf hh t (hstep t)) T
  have hρ_nonneg : 0 ≤ 1 - α * h := sub_nonneg.mpr hαh.le
  have hpow_nonneg : 0 ≤ (1 - α * h) ^ T := pow_nonneg hρ_nonneg T
  have hcoef_nonneg : 0 ≤ β / α + (C / α) * h :=
    add_nonneg (div_nonneg hagf.beta_nonneg hagf.alpha_pos.le)
      (mul_nonneg (div_nonneg hC hagf.alpha_pos.le) hh.le)
  have hdrop : (β / α + (C / α) * h) * (1 - (1 - α * h) ^ T) ≤
      β / α + (C / α) * h :=
    mul_le_of_le_one_right hcoef_nonneg (sub_le_self 1 hpow_nonneg)
  linarith

/-- **Continuous-time limit of the discrete convergence bound**: identifying physical time
$t = T h_T$ with $h_T = t / T$, as $T \to \infty$ the discrete convergence bound
$(1 - \alpha h_T)^T K_0 + \frac{\beta}{\alpha} + \frac{C}{\alpha} h_T$ converges to the
continuous-time exponential bound $e^{-\alpha t} K_0 + \frac{\beta}{\alpha}$. -/
theorem tendsto_discrete_kswgd_bound_continuous (K₀ α β C t : ℝ) :
    Tendsto
      (fun T : ℕ ↦ (1 - α * (t / (T : ℝ))) ^ T * K₀ + β / α + (C / α) * (t / (T : ℝ)))
      atTop
      (𝓝 (Real.exp (-α * t) * K₀ + β / α)) := by
  have h_exp : Tendsto (fun T : ℕ ↦ (1 + (-α * t) / (T : ℝ)) ^ T)
      atTop (𝓝 (Real.exp (-α * t))) :=
    Real.tendsto_one_add_div_pow_exp (-α * t)
  have h_eq : ∀ T : ℕ, (1 - α * (t / (T : ℝ))) ^ T = (1 + (-α * t) / (T : ℝ)) ^ T := by
    intro T; congr 1; ring
  simp_rw [h_eq]
  have h_term1 : Tendsto (fun T : ℕ ↦ (1 + (-α * t) / (T : ℝ)) ^ T * K₀)
      atTop (𝓝 (Real.exp (-α * t) * K₀)) :=
    h_exp.mul_const K₀
  have h_term2 : Tendsto (fun T : ℕ ↦ (C / α) * (t / (T : ℝ))) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun T : ℕ ↦ t / (T : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using hdiv.const_mul (C / α)
  simpa using (h_term1.add_const (β / α)).add h_term2

end DiscreteAGF

/-! ### 3. Gaussian Sign-Convention Verification -/

section SignVerification

/-- **Sign-convention verification (ascent vs. descent pushforward)**: on $\mathbb{R}$ with target
$\pi = \mathcal{N}(0, 1)$, initial distribution $\mu_0 = \mathcal{N}(1, 1)$, and exact rank-$1$
Hermite velocity field $\widehat{v}_0(x) = -\nabla \mathcal{K}_1(\mathrm{d}\mu_0/\mathrm{d}\pi)(x)
= -1$:
1. Using the ascent sign $(\mathrm{id} - h \widehat{v}_0)_\# \mu_0 = \mathcal{N}(1 + h, 1)$
   strictly increases KL divergence to $\frac{1}{2}(1 + h)^2 > \frac{1}{2} =
   \mathrm{KL}(\mu_0 \Vert \pi)$ for all $h > 0$, failing the contraction bound
   $(1 - h)\mathrm{KL}(\mu_0 \Vert \pi) + C h^2$ for small $h > 0$.
2. Using the descent sign $(\mathrm{id} + h \widehat{v}_0)_\# \mu_0 = \mathcal{N}(1 - h, 1)$
   gives KL divergence $\frac{1}{2}(1 - h)^2 = (1 - h)\mathrm{KL}(\mu_0 \Vert \pi) +
   \frac{1}{2}(h^2 - h) \le (1 - h)\mathrm{KL}(\mu_0 \Vert \pi) + \frac{1}{2} h^2$
   for all $h \ge 0$. -/
theorem gaussian_ascent_sign_violates_decay {C h : ℝ} (hh0 : 0 < h)
    (hh_small : (2 * C - 1) * h < 3) :
    (1 - h) * (InformationTheory.klDiv (gaussianReal 1 1) (gaussianReal 0 1)).toReal + C * h ^ 2 <
      (InformationTheory.klDiv ((gaussianReal 1 1).map (fun x ↦ x - h * (-1)))
        (gaussianReal 0 1)).toReal := by
  have hmap : (gaussianReal 1 1).map (fun x ↦ x - h * (-1)) = gaussianReal (1 + h) 1 := by
    have hfun : (fun x : ℝ ↦ x - h * (-1)) = fun x ↦ x + h := by ext x; ring
    rw [hfun, gaussianReal_map_add_const]
  rw [hmap, InformationTheory.toReal_klDiv_gaussianReal_same_var 1 0 one_ne_zero,
    InformationTheory.toReal_klDiv_gaussianReal_same_var (1 + h) 0 one_ne_zero]
  simp only [NNReal.coe_one, sub_zero, one_pow, mul_one]
  nlinarith

/-- Descent pushforward $(\mathrm{id} + h \widehat{v}_0)_\# \mathcal{N}(1, 1) =
\mathcal{N}(1 - h, 1)$ satisfies the one-step discrete KSWGD decay bound for every $h \ge 0$. -/
theorem gaussian_descent_sign_satisfies_decay {h : ℝ} (hh : 0 ≤ h) :
    (InformationTheory.klDiv ((gaussianReal 1 1).map (fun x ↦ x + h * (-1)))
      (gaussianReal 0 1)).toReal ≤
      (1 - h) * (InformationTheory.klDiv (gaussianReal 1 1) (gaussianReal 0 1)).toReal +
        (1 / 2 : ℝ) * h ^ 2 := by
  have hmap : (gaussianReal 1 1).map (fun x ↦ x + h * (-1)) = gaussianReal (1 - h) 1 := by
    have hfun : (fun x : ℝ ↦ x + h * (-1)) = fun x ↦ x + (-h) := by ext x; ring
    rw [hfun, gaussianReal_map_add_const, ← sub_eq_add_neg]
  rw [hmap, InformationTheory.toReal_klDiv_gaussianReal_same_var 1 0 one_ne_zero,
    InformationTheory.toReal_klDiv_gaussianReal_same_var (1 - h) 0 one_ne_zero]
  simp only [NNReal.coe_one, sub_zero, one_pow, mul_one]
  nlinarith

end SignVerification

end Papers.arxiv_2512_18837
