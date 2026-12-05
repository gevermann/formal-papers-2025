module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kansei Ushiyama, Shun Sato, Takayasu
   Matsuo, "Essential Convergence Rates of Continuous-Time Models for Optimization Methods",
   arXiv:2512.23317, https://arxiv.org/abs/2512.23317v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_23317.Defs
public import Papers.arxiv_2512_23317.SpectralBlocks

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Gradient Flow and Accelerated Gradient ODE Examples

Formalization of Sections 4.1 and 4.2 of Ushiyama, Sato, and Matsuo,
*"Essential Convergence Rates of Continuous-Time Models for Optimization Methods"*
(`arXiv:2512.23317`):

* **Section 4.1 (Gradient flow)**:
  * Rescaled vector field `gradFlowVec`, its Fréchet derivative `hasFDerivAt_gradFlowVec`, and
    Jacobian `vecFieldJacobian_gradFlowVec`.
  * Spectral radius upper bound `vecFieldSpectralRadius_gradFlowVec_le` on $\mathcal{S}_{\mu, L}$
    and exact quadratic attainment `vecFieldSpectralRadius_gradFlowVec_quadObj`.
  * $1$-essentiality `isEssentialDynamics_gradFlow` under $\alpha(t) = t / L$
    (`gradFlowEssentialScale`).
  * Self-contained Lyapunov convergence proofs for $\mu = 0$ (`gradFlow_rate_convex`) and
    $\mu > 0$ (`gradFlow_rate_stronglyConvex`), together with essential worst-case rates
    (`isWorstCaseRate_gradFlow_convex`, `isWorstCaseRate_gradFlow_stronglyConvex`).
* **Section 4.2 (ODE for accelerated gradient method)**:
  * Rescaled first-order system `nagVec`, Jacobian block decomposition `vecFieldJacobian_nagVec`,
    spectral radius upper bound `vecFieldSpectralRadius_nagVec_le`, and exact quadratic attainment
    `vecFieldSpectralRadius_nagVec_quadObj` for $t > 1$.
  * $1$-essentiality `isEssentialDynamics_nag` under $\alpha(t) = t^2 / L$ (`nagEssentialScale`).
  * Bidirectional equivalence with the second-order ODE $\ddot{x} + \frac{3}{t}\dot{x} +
    c \nabla f(x) = 0$ (`nag_secondOrder_ode_of_quadScale`, `nag_of_secondOrder_ode`,
    `nag_essential_secondOrder_ode`, `nag_agm_secondOrder_ode`).
  * Self-contained Lyapunov convergence proof `nag_rate_convex` and essential worst-case rate
    `isWorstCaseRate_nag_convex`.

All proofs use standard Lean axioms only.

## Source correspondence

* `arxiv.tex` Section 4.1 (`\eqref{eq:ode:gf}`, L808–823): `gradFlowVec`,
  `vecFieldSpectralRadius_gradFlowVec_le`, `vecFieldSpectralRadius_gradFlowVec_quadObj`,
  `gradFlowEssentialScale`, `isEssentialDynamics_gradFlow`, `gradFlow_rate_convex`,
  `gradFlow_rate_stronglyConvex`, `isWorstCaseRate_gradFlow_convex`,
  `isWorstCaseRate_gradFlow_stronglyConvex`.
* `arxiv.tex` Section 4.2 (`\label{subsec:NAG}`, `\eqref{NAG}`, `\eqref{NAGLODE}`, L824–859):
  `nagVec`, `vecFieldJacobian_nagVec`, `vecFieldSpectralRadius_nagVec_le`,
  `vecFieldSpectralRadius_nagVec_quadObj`, `nagEssentialScale`, `isEssentialDynamics_nag`,
  `nag_essential_secondOrder_ode`, `nag_agm_secondOrder_ode`, `nag_of_secondOrder_ode`,
  `nag_rate_convex`, `nag_essentialRate_convex`, `isWorstCaseRate_nag_convex`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2512_23317

/-! ### Common calculus helpers for ODE solutions and Lyapunov functions -/

section CommonHelpers

variable {E E' : Type*}

private theorem hasDerivAt_of_isOdeSolution [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {v : E' → ℝ → E'} {y₀ : E'} {y : ℝ → E'} (hy : IsOdeSolution v y₀ y)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt y (v (y t) t) t :=
  ((isOdeSolution_iff.1 hy).2.2 t ht).hasDerivAt (Ioi_mem_nhds ht)

private theorem continuousOn_Ici_of_isOdeSolution [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {v : E' → ℝ → E'} {y₀ : E'} {y : ℝ → E'} (hy : IsOdeSolution v y₀ y) :
    ContinuousOn y (Set.Ici 0) := by
  intro t ht
  rcases (ht : 0 ≤ t).eq_or_lt with rfl | hpos
  · exact (isOdeSolution_iff.1 hy).2.1
  · exact (hasDerivAt_of_isOdeSolution hy hpos).continuousAt.continuousWithinAt

private theorem continuous_of_hasLipschitzGrad [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {L : ℝ} {f : E → ℝ} (hf : TauCeti.HasLipschitzGrad L f (gradient f)) :
    Continuous f :=
  continuous_iff_continuousAt.2 fun x ↦ (hf.hasFDerivAt x).differentiableAt.continuousAt

private theorem hasDerivAt_comp_hasLipschitzGrad [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {L : ℝ} {f : E → ℝ} (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    {x : ℝ → E} {v : E} {t : ℝ} (hx : HasDerivAt x v t) :
    HasDerivAt (fun s ↦ f (x s)) ⟪gradient f (x t), v⟫ t := by
  have h := (hf.hasFDerivAt (x t)).comp_hasDerivAt t hx
  simpa only [Function.comp_def, innerSL_apply_apply] using h

private theorem hasDerivAt_half_norm_sub_sq [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x : ℝ → E} {v : E} {t : ℝ} (hx : HasDerivAt x v t) (c : E) :
    HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ‖x s - c‖ ^ 2) ⟪x t - c, v⟫ t := by
  have h1 : HasDerivAt (fun s ↦ x s - c) v t := hx.sub_const c
  have h2 := (hasFDerivAt_quadObj (1 : ℝ) (x t - c)).comp_hasDerivAt t h1
  have hfun : (quadObj 1 ∘ fun s ↦ x s - c) = fun s ↦ (1 / 2 : ℝ) * ‖x s - c‖ ^ 2 := by
    ext s
    simp [quadObj_apply]
  rw [hfun] at h2
  simpa only [one_smul, innerSL_apply_apply] using h2

private theorem hasDerivAt_fst_of_prod [NormedAddCommGroup E] [NormedSpace ℝ E]
    {y : ℝ → E × E} {v : E × E} {t : ℝ} (hy : HasDerivAt y v t) :
    HasDerivAt (fun s ↦ (y s).1) v.1 t := by
  have h := (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt t hy
  simpa only [Function.comp_def, ContinuousLinearMap.coe_fst'] using h

private theorem hasDerivAt_snd_of_prod [NormedAddCommGroup E] [NormedSpace ℝ E]
    {y : ℝ → E × E} {v : E × E} {t : ℝ} (hy : HasDerivAt y v t) :
    HasDerivAt (fun s ↦ (y s).2) v.2 t := by
  have h := (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt t hy
  simpa only [Function.comp_def, ContinuousLinearMap.coe_snd'] using h

private theorem mem_complexifiedSpectrum_smul_id [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] (c : ℝ) :
    (c : ℂ) ∈ Dynamics.complexifiedSpectrum (c • (LinearMap.id : E →ₗ[ℝ] E)) := by
  rw [Dynamics.mem_complexifiedSpectrum_iff, spectrum.mem_iff]
  have hbase : (c • (LinearMap.id : E →ₗ[ℝ] E)).baseChange ℂ =
      algebraMap ℂ (Module.End ℂ (TensorProduct ℝ ℂ E)) (c : ℂ) := by
    refine LinearMap.ext fun t ↦ TensorProduct.inductionOn t ?_ ?_
    · intro a v
      simp only [LinearMap.baseChange_tmul, LinearMap.smul_apply, LinearMap.id_coe, id_eq,
        Module.algebraMap_end_apply, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      rw [Complex.real_smul, smul_eq_mul]
    · intro x y hx hy
      rw [map_add, map_add, hx, hy]
  rw [hbase, sub_self]
  have hpos : 0 < Module.finrank ℂ (TensorProduct ℝ ℂ E) := by
    simpa [Module.finrank_tensorProduct] using (Module.finrank_pos (R := ℝ) (M := E))
  have : Nontrivial (TensorProduct ℝ ℂ E) := Module.finrank_pos_iff.1 hpos
  exact not_isUnit_zero

private theorem lyapunov_le_zero {V dV : ℝ → ℝ}
    (hcont : ContinuousOn V (Set.Ici 0))
    (hderiv : ∀ s > 0, HasDerivAt V (dV s) s)
    (hnonpos : ∀ s > 0, dV s ≤ 0) {t : ℝ} (ht : 0 ≤ t) :
    V t ≤ V 0 := by
  have hdiff : DifferentiableOn ℝ V (interior (Set.Ici (0 : ℝ))) := fun s hs ↦ by
    rw [interior_Ici] at hs
    exact (hderiv s hs).differentiableAt.differentiableWithinAt
  have hle : ∀ s ∈ interior (Set.Ici (0 : ℝ)), deriv V s ≤ 0 := fun s hs ↦ by
    rw [interior_Ici] at hs
    rw [(hderiv s hs).deriv]
    exact hnonpos s hs
  exact antitoneOn_of_deriv_nonpos (convex_Ici 0) hcont hdiff hle
    (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht) ht

end CommonHelpers

/-! ### Part 1: Section 4.1 — Gradient flow (`\eqref{eq:ode:gf}`) -/

section GradientFlow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Rescaled gradient flow vector field $g[f](x, t) = -\dot{\alpha}(t) \nabla f(x)$
(`\eqref{eq:ode:gf}`). -/
noncomputable def gradFlowVec [CompleteSpace E] (α : ℝ → ℝ) (f : E → ℝ) (x : E) (t : ℝ) : E :=
  -(deriv α t) • gradient f x

/-- Definitional unfolding of `gradFlowVec`. -/
theorem gradFlowVec_def [CompleteSpace E] (α : ℝ → ℝ) (f : E → ℝ) :
    gradFlowVec α f = fun x t ↦ -(deriv α t) • gradient f x := by
  rfl

/-- Pointwise evaluation of `gradFlowVec`. -/
@[simp, grind =]
theorem gradFlowVec_apply [CompleteSpace E] (α : ℝ → ℝ) (f : E → ℝ) (x : E) (t : ℝ) :
    gradFlowVec α f x t = -(deriv α t) • gradient f x := by
  rfl

/-- Essential time-rescaling $\alpha(t) = t / L$ for the gradient flow. -/
noncomputable def gradFlowEssentialScale (L t : ℝ) : ℝ :=
  t / L

/-- Definitional unfolding of `gradFlowEssentialScale`. -/
theorem gradFlowEssentialScale_def (L : ℝ) :
    gradFlowEssentialScale L = fun t ↦ t / L := by
  rfl

/-- Pointwise evaluation of `gradFlowEssentialScale`. -/
@[simp, grind =]
theorem gradFlowEssentialScale_apply (L t : ℝ) :
    gradFlowEssentialScale L t = t / L := by
  rfl

/-- Derivative of `gradFlowEssentialScale L` is constantly `1 / L`. -/
theorem hasDerivAt_gradFlowEssentialScale (L t : ℝ) :
    HasDerivAt (gradFlowEssentialScale L) (1 / L) t := by
  have h : gradFlowEssentialScale L = fun s ↦ s / L := rfl
  rw [h]
  exact (hasDerivAt_id t).div_const L

/-- `deriv (gradFlowEssentialScale L) t = 1 / L`. -/
@[simp]
theorem deriv_gradFlowEssentialScale (L t : ℝ) :
    deriv (gradFlowEssentialScale L) t = 1 / L :=
  (hasDerivAt_gradFlowEssentialScale L t).deriv

/-- `gradFlowEssentialScale L` is a valid time-rescaling whenever `0 < L`. -/
theorem isTimeRescaling_gradFlowEssentialScale {L : ℝ} (hL : 0 < L) :
    IsTimeRescaling (gradFlowEssentialScale L) := by
  have heq : gradFlowEssentialScale L = fun t ↦ L⁻¹ * t := by
    ext t
    simp [gradFlowEssentialScale_apply, div_eq_inv_mul]
  rw [heq]
  exact IsTimeRescaling.linear (inv_pos.2 hL)

/-- Spatial Fréchet derivative of `gradFlowVec α f` at `(x, t)` for a $C^2$ function `f`. -/
theorem hasFDerivAt_gradFlowVec [CompleteSpace E] {α : ℝ → ℝ} {f : E → ℝ} {x : E} {t : ℝ}
    (hc2 : ContDiffAt ℝ 2 f x) :
    HasFDerivAt (fun z ↦ gradFlowVec α f z t)
      (-(deriv α t) • TauCeti.hessianOperator f x) x := by
  have h := hc2.hasFDerivAt_gradient.const_smul (-deriv α t)
  have heq : ((-deriv α t) • gradient f) = fun z ↦ gradFlowVec α f z t := by
    ext z
    simp [gradFlowVec_apply]
  rwa [heq] at h

/-- Spatial Jacobian of `gradFlowVec α f` at `(x, t)` equals
`-(deriv α t) • (TauCeti.hessianOperator f x).toLinearMap`. -/
theorem vecFieldJacobian_gradFlowVec [CompleteSpace E] {α : ℝ → ℝ} {f : E → ℝ} {x : E} {t : ℝ}
    (hc2 : ContDiffAt ℝ 2 f x) :
    vecFieldJacobian (gradFlowVec α f) x t =
      -(deriv α t) • (TauCeti.hessianOperator f x).toLinearMap := by
  rw [vecFieldJacobian_def, (hasFDerivAt_gradFlowVec hc2).fderiv]
  ext v
  simp

/-- Spectral radius upper bound for `gradFlowVec α f` on $\mathcal{S}_{\mu, L}$:
$\rho(\partial g / \partial x) \le \dot{\alpha}(t) L$. -/
theorem vecFieldSpectralRadius_gradFlowVec_le [FiniteDimensional ℝ E] {μ L : ℝ} {α : ℝ → ℝ}
    {f : E → ℝ} {x : E} {t : ℝ} (hf : SmoothStronglyConvex μ L f) (hμ : 0 ≤ μ) (hμL : μ ≤ L)
    (hc2 : ContDiffAt ℝ 2 f x) (hα : 0 ≤ deriv α t) :
    vecFieldSpectralRadius (gradFlowVec α f) x t ≤ deriv α t * L := by
  rw [vecFieldSpectralRadius_def, vecFieldJacobian_gradFlowVec hc2,
    linearSpectralRadius_smul, abs_neg, abs_of_nonneg hα]
  refine mul_le_mul_of_nonneg_left ?_ hα
  refine linearSpectralRadius_le_of_forall_mem (hμ.trans hμL) fun z hz ↦ ?_
  obtain ⟨him, hlow, hupp⟩ := mem_complexifiedSpectrum_hessianOperator_mem_Icc hf hc2 hz
  have hz_eq : z = (z.re : ℂ) := Complex.ext rfl (by simp [him])
  rw [hz_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hμ.trans hlow)]
  exact hupp

/-- Exact spectral radius of `gradFlowVec α (quadObj L)` equals `deriv α t * L` on nontrivial
finite-dimensional spaces. -/
theorem vecFieldSpectralRadius_gradFlowVec_quadObj [FiniteDimensional ℝ E] [Nontrivial E]
    {L : ℝ} {α : ℝ → ℝ} {x : E} {t : ℝ} (hL : 0 < L) (hα : 0 ≤ deriv α t) :
    vecFieldSpectralRadius (gradFlowVec α (quadObj (E := E) L)) x t = deriv α t * L := by
  have hc2 : ContDiffAt ℝ 2 (quadObj (E := E) L) x := (quadObj_contDiff L).contDiffAt
  rw [vecFieldSpectralRadius_def, vecFieldJacobian_gradFlowVec hc2, quadObj_hessianOperator]
  have heq : -(deriv α t) • (L • ContinuousLinearMap.id ℝ E).toLinearMap =
      (-(deriv α t * L)) • (LinearMap.id : E →ₗ[ℝ] E) := by
    ext v
    simp [mul_smul, neg_smul]
  rw [heq, linearSpectralRadius_smul, linearSpectralRadius_id, abs_neg,
    abs_of_nonneg (mul_nonneg hα hL.le), mul_one]

/-- Section 4.1: the rescaled gradient flow with $\alpha(t) = t / L$ is $1$-essential on
$\mathcal{S}_{\mu, L} \cap C^2$ for any nonempty initial set `𝒱` and any solution map `sol`. -/
theorem isEssentialDynamics_gradFlow [FiniteDimensional ℝ E] [Nontrivial E]
    {μ L : ℝ} (hμ : 0 ≤ μ) (hμL : μ ≤ L) (hL : 0 < L)
    {𝒱 : Set E} (h𝒱 : 𝒱.Nonempty) (sol : (E → ℝ) → E → ℝ → E) :
    IsEssentialDynamics {f : E → ℝ | SmoothStronglyConvex μ L f ∧ ContDiff ℝ 2 f} 𝒱
      (gradFlowVec (gradFlowEssentialScale L)) sol 1 := by
  let ℱ : Set (E → ℝ) := {f : E → ℝ | SmoothStronglyConvex μ L f ∧ ContDiff ℝ 2 f}
  obtain ⟨y₀, hy₀⟩ := h𝒱
  let q : E → ℝ := quadObj L
  have hq_mem : q ∈ ℱ := ⟨quadObj_smoothStronglyConvex hL.le hμL le_rfl, quadObj_contDiff L⟩
  have hq_rad : ∀ t : ℝ,
      vecFieldSpectralRadius (gradFlowVec (gradFlowEssentialScale L) q) (sol q y₀ t) t = 1 := by
    intro t
    have hd : 0 ≤ deriv (gradFlowEssentialScale L) t := by
      rw [deriv_gradFlowEssentialScale]
      exact div_nonneg zero_le_one hL.le
    rw [vecFieldSpectralRadius_gradFlowVec_quadObj hL hd, deriv_gradFlowEssentialScale]
    field_simp [hL.ne']
  have hq_conv : (q, y₀) ∈ convergingDomain ℱ 𝒱
      (gradFlowVec (gradFlowEssentialScale L)) sol := by
    rw [mem_convergingDomain_iff]
    refine ⟨hq_mem, hy₀, 1, ?_⟩
    simp only [hq_rad]
    exact tendsto_const_nhds
  refine isEssentialDynamics_of_ub_of_lb zero_lt_one ⟨(q, y₀), hq_conv⟩ ?_ ?_
  · intro f hf x₀ _
    refine Filter.limsup_le_of_le (by isBoundedDefault) (Filter.Eventually.of_forall fun t ↦ ?_)
    have hd : 0 ≤ deriv (gradFlowEssentialScale L) t := by
      rw [deriv_gradFlowEssentialScale]
      exact div_nonneg zero_le_one hL.le
    have hle := vecFieldSpectralRadius_gradFlowVec_le (x := sol f x₀ t)
      hf.1 hμ hμL hf.2.contDiffAt hd
    rw [deriv_gradFlowEssentialScale, one_div_mul_cancel hL.ne'] at hle
    exact ENNReal.ofReal_le_ofReal hle
  · refine le_iSup₂_of_le (q, y₀) hq_conv ?_
    simp only [hq_rad, Filter.limsup_const, le_rfl]

/-- Convex ($\mu = 0$) gradient flow convergence rate: for any solution of
$\dot{x} = -\dot{\alpha}(t) \nabla f(x)$ with `f ∈ \mathcal{S}_{0, L}` and any reference point
`xStar : E` (in particular, a global minimizer),
$f(x(t)) - f(x^\star) \le \|x_0 - x^\star\|^2 / (2 \alpha(t))$ for all $t > 0$. -/
theorem gradFlow_rate_convex [CompleteSpace E] {L : ℝ} {α : ℝ → ℝ} {f : E → ℝ}
    {x₀ : E} (xStar : E) {x : ℝ → E}
    (hf : SmoothStronglyConvex 0 L f) (hα : IsTimeRescaling α)
    (hx : IsOdeSolution (gradFlowVec α f) x₀ x) {t : ℝ} (ht : 0 < t) :
    f (x t) - f xStar ≤ ‖x₀ - xStar‖ ^ 2 / (2 * α t) := by
  let V : ℝ → ℝ := fun s ↦ α s * (f (x s) - f xStar) + (1 / 2 : ℝ) * ‖x s - xStar‖ ^ 2
  have hx_cont : ContinuousOn x (Set.Ici 0) := continuousOn_Ici_of_isOdeSolution hx
  have hf_cont : Continuous f := continuous_of_hasLipschitzGrad hf.hasLipschitzGrad
  have hV_cont : ContinuousOn V (Set.Ici 0) := by
    refine (hα.continuousOn.mul ((hf_cont.comp_continuousOn hx_cont).sub continuousOn_const)).add ?_
    exact continuousOn_const.mul (((hx_cont.sub continuousOn_const).norm).pow 2)
  have hV_deriv : ∀ s > 0,
      HasDerivAt V (deriv α s * (f (x s) + ⟪gradient f (x s), xStar - x s⟫ - f xStar) -
        α s * deriv α s * ‖gradient f (x s)‖ ^ 2) s := by
    intro s hs
    have hdα : HasDerivAt α (deriv α s) s := (hα.differentiableAt_pos hs).hasDerivAt
    have hdx : HasDerivAt x (-(deriv α s) • gradient f (x s)) s := by
      simpa [gradFlowVec_apply] using hasDerivAt_of_isOdeSolution hx hs
    have hdf : HasDerivAt (fun u ↦ f (x u) - f xStar)
        ⟪gradient f (x s), -(deriv α s) • gradient f (x s)⟫ s :=
      (hasDerivAt_comp_hasLipschitzGrad hf.hasLipschitzGrad hdx).sub_const (f xStar)
    have hdn : HasDerivAt (fun u ↦ (1 / 2 : ℝ) * ‖x u - xStar‖ ^ 2)
        ⟪x s - xStar, -(deriv α s) • gradient f (x s)⟫ s :=
      hasDerivAt_half_norm_sub_sq hdx xStar
    have hsum := (hdα.mul hdf).add hdn
    convert hsum using 1
    rw [inner_smul_right, real_inner_self_eq_norm_sq, inner_smul_right,
      real_inner_comm (gradient f (x s)) (x s - xStar)]
    have hsub : xStar - x s = -(x s - xStar) := by abel
    rw [hsub, inner_neg_right]
    ring
  have hVt_le : V t ≤ V 0 := by
    refine lyapunov_le_zero hV_cont hV_deriv (fun s hs ↦ ?_) ht.le
    have hα_pos : 0 < α s := hα.pos_of_pos hs
    have hdα_pos : 0 < deriv α s := hα.deriv_pos hs
    have hconv : f (x s) + ⟪gradient f (x s), xStar - x s⟫ - f xStar ≤ 0 := by
      have hsc := hf.add_inner_add_half_le (x s) xStar
      linarith
    have h1 : deriv α s * (f (x s) + ⟪gradient f (x s), xStar - x s⟫ - f xStar) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hdα_pos.le hconv
    have h2 : 0 ≤ α s * deriv α s * ‖gradient f (x s)‖ ^ 2 := by positivity
    linarith
  have hV0 : V 0 = (1 / 2 : ℝ) * ‖x₀ - xStar‖ ^ 2 := by
    simp [V, hα.map_zero, (isOdeSolution_iff.1 hx).1]
  have hαt : 0 < α t := hα.pos_of_pos ht
  have hprod : α t * (f (x t) - f xStar) ≤ (1 / 2 : ℝ) * ‖x₀ - xStar‖ ^ 2 := by
    have hnn : 0 ≤ (1 / 2 : ℝ) * ‖x t - xStar‖ ^ 2 := by positivity
    rw [hV0] at hVt_le
    dsimp only [V] at hVt_le
    linarith
  rw [le_div_iff₀ (by positivity : 0 < 2 * α t)]
  linarith

/-- Strongly convex ($\mu > 0$) gradient flow convergence rate: for any solution of
$\dot{x} = -\dot{\alpha}(t) \nabla f(x)$ with `f ∈ \mathcal{S}_{\mu, L}` and any reference point
`xStar : E` (in particular, a global minimizer),
$f(x(t)) - f(x^\star) \le e^{-2\mu \alpha(t)} (f(x_0) - f(x^\star))$ for all $t \ge 0$. -/
theorem gradFlow_rate_stronglyConvex [CompleteSpace E] {μ L : ℝ} {α : ℝ → ℝ} {f : E → ℝ}
    {x₀ : E} (xStar : E) {x : ℝ → E}
    (hf : SmoothStronglyConvex μ L f) (hμ : 0 < μ) (hα : IsTimeRescaling α)
    (hx : IsOdeSolution (gradFlowVec α f) x₀ x) {t : ℝ} (ht : 0 ≤ t) :
    f (x t) - f xStar ≤ Real.exp (-2 * μ * α t) * (f x₀ - f xStar) := by
  let V : ℝ → ℝ := fun s ↦ Real.exp (2 * μ * α s) * (f (x s) - f xStar)
  have hx_cont : ContinuousOn x (Set.Ici 0) := continuousOn_Ici_of_isOdeSolution hx
  have hf_cont : Continuous f := continuous_of_hasLipschitzGrad hf.hasLipschitzGrad
  have hV_cont : ContinuousOn V (Set.Ici 0) := by
    refine (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hα.continuousOn)).mul ?_
    exact (hf_cont.comp_continuousOn hx_cont).sub continuousOn_const
  have hV_deriv : ∀ s > 0,
      HasDerivAt V (Real.exp (2 * μ * α s) * deriv α s *
        (2 * μ * (f (x s) - f xStar) - ‖gradient f (x s)‖ ^ 2)) s := by
    intro s hs
    have hdα : HasDerivAt α (deriv α s) s := (hα.differentiableAt_pos hs).hasDerivAt
    have hdexp : HasDerivAt (fun u ↦ Real.exp (2 * μ * α u))
        (Real.exp (2 * μ * α s) * (2 * μ * deriv α s)) s :=
      (hdα.const_mul (2 * μ)).exp
    have hdx : HasDerivAt x (-(deriv α s) • gradient f (x s)) s := by
      simpa [gradFlowVec_apply] using hasDerivAt_of_isOdeSolution hx hs
    have hdf : HasDerivAt (fun u ↦ f (x u) - f xStar)
        ⟪gradient f (x s), -(deriv α s) • gradient f (x s)⟫ s :=
      (hasDerivAt_comp_hasLipschitzGrad hf.hasLipschitzGrad hdx).sub_const (f xStar)
    have hprod := hdexp.mul hdf
    convert hprod using 1
    rw [inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  have hVt_le : V t ≤ V 0 := by
    refine lyapunov_le_zero hV_cont hV_deriv (fun s hs ↦ ?_) ht
    have hdα_pos : 0 < deriv α s := hα.deriv_pos hs
    have hpl := hf.two_mul_sub_le_norm_grad_sq hμ (x s) xStar
    have hfac : 0 ≤ Real.exp (2 * μ * α s) * deriv α s :=
      mul_nonneg (Real.exp_pos _).le hdα_pos.le
    exact mul_nonpos_of_nonneg_of_nonpos hfac (by linarith)
  have hV0 : V 0 = f x₀ - f xStar := by
    simp [V, hα.map_zero, (isOdeSolution_iff.1 hx).1]
  rw [hV0] at hVt_le
  have hmul := mul_le_mul_of_nonneg_left hVt_le (Real.exp_pos (-2 * μ * α t)).le
  calc
    f (x t) - f xStar
        = Real.exp (-2 * μ * α t) * (Real.exp (2 * μ * α t) * (f (x t) - f xStar)) := by
          rw [← mul_assoc, ← Real.exp_add]
          have hzero : -2 * μ * α t + 2 * μ * α t = 0 := by ring
          rw [hzero, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-2 * μ * α t) * (f x₀ - f xStar) := hmul

/-- Essential convex ($\mu = 0$) gradient flow convergence rate under $\alpha(t) = t / L$:
if $\|x_0 - x^\star\| \le R$, then $f(x(t)) - f(x^\star) \le L R^2 / (2 t)$ for $t > 0$. -/
theorem gradFlow_essentialRate_convex [CompleteSpace E] {L R : ℝ} {f : E → ℝ}
    {x₀ xStar : E} {x : ℝ → E}
    (hf : SmoothStronglyConvex 0 L f) (hL : 0 < L)
    (hx : IsOdeSolution (gradFlowVec (gradFlowEssentialScale L) f) x₀ x)
    (hR : ‖x₀ - xStar‖ ≤ R) {t : ℝ} (ht : 0 < t) :
    f (x t) - f xStar ≤ L * R ^ 2 / (2 * t) := by
  have hrate := gradFlow_rate_convex xStar hf (isTimeRescaling_gradFlowEssentialScale hL) hx ht
  have hsq : ‖x₀ - xStar‖ ^ 2 ≤ R ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (x₀ - xStar)]) hR
  calc
    f (x t) - f xStar ≤ ‖x₀ - xStar‖ ^ 2 / (2 * (t / L)) := hrate
    _ = L * ‖x₀ - xStar‖ ^ 2 / (2 * t) := by field_simp [hL.ne', ht.ne']
    _ ≤ L * R ^ 2 / (2 * t) := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hL.le) (by positivity)

/-- Essential strongly convex ($\mu > 0$) gradient flow convergence rate under
$\alpha(t) = t / L$: if $f(x_0) - f(x^\star) \le R$, then
$f(x(t)) - f(x^\star) \le e^{-2(\mu / L) t} R$ for $t \ge 0$. -/
theorem gradFlow_essentialRate_stronglyConvex [CompleteSpace E] {μ L R : ℝ} {f : E → ℝ}
    {x₀ xStar : E} {x : ℝ → E}
    (hf : SmoothStronglyConvex μ L f) (hμ : 0 < μ) (hL : 0 < L)
    (hx : IsOdeSolution (gradFlowVec (gradFlowEssentialScale L) f) x₀ x)
    (hR : f x₀ - f xStar ≤ R) {t : ℝ} (ht : 0 ≤ t) :
    f (x t) - f xStar ≤ Real.exp (-2 * (μ / L) * t) * R := by
  have hrate :=
    gradFlow_rate_stronglyConvex xStar hf hμ (isTimeRescaling_gradFlowEssentialScale hL) hx ht
  have hexp : -2 * μ * (t / L) = -2 * (μ / L) * t := by ring
  rw [gradFlowEssentialScale_apply, hexp] at hrate
  exact hrate.trans (mul_le_mul_of_nonneg_left hR (Real.exp_pos _).le)

/-- Worst-case / essential rate $O(1 / t)$ of the $1$-essential convex gradient flow on any
objective class `ℱ` and initial set `𝒱` with $\|x_0 - x^\star\| \le R$. -/
theorem isWorstCaseRate_gradFlow_convex [CompleteSpace E] {L R : ℝ} {xStar : E}
    {ℱ : Set (E → ℝ)} {𝒱 : Set E} {sol : (E → ℝ) → E → ℝ → E}
    (hL : 0 < L)
    (hℱ : ∀ f ∈ ℱ, SmoothStronglyConvex 0 L f)
    (h𝒱 : ∀ x₀ ∈ 𝒱, ‖x₀ - xStar‖ ≤ R)
    (hsol : ∀ f ∈ ℱ, ∀ x₀ ∈ 𝒱,
      IsOdeSolution (gradFlowVec (gradFlowEssentialScale L) f) x₀ (sol f x₀)) :
    IsWorstCaseRate ℱ 𝒱 sol (fun f x t ↦ f (x t) - f xStar)
      (essentialRate (fun t ↦ L * R ^ 2 / (2 * t)) 1) := by
  rw [isWorstCaseRate_iff]
  intro f hf x₀ hx₀
  refine ⟨1, zero_lt_one, fun t ht ↦ ?_⟩
  simpa [essentialRate_apply] using
    gradFlow_essentialRate_convex (hℱ f hf) hL (hsol f hf x₀ hx₀) (h𝒱 x₀ hx₀)
      (zero_lt_one.trans_le ht)

/-- Worst-case / essential rate $O(e^{-2(\mu / L) t})$ of the $1$-essential strongly convex
gradient flow on any objective class `ℱ` and initial set `𝒱` with $f(x_0) - f(x^\star) \le R$. -/
theorem isWorstCaseRate_gradFlow_stronglyConvex [CompleteSpace E] {μ L R : ℝ} {xStar : E}
    {ℱ : Set (E → ℝ)} {𝒱 : Set E} {sol : (E → ℝ) → E → ℝ → E}
    (hμ : 0 < μ) (hL : 0 < L)
    (hℱ : ∀ f ∈ ℱ, SmoothStronglyConvex μ L f)
    (h𝒱 : ∀ f ∈ ℱ, ∀ x₀ ∈ 𝒱, f x₀ - f xStar ≤ R)
    (hsol : ∀ f ∈ ℱ, ∀ x₀ ∈ 𝒱,
      IsOdeSolution (gradFlowVec (gradFlowEssentialScale L) f) x₀ (sol f x₀)) :
    IsWorstCaseRate ℱ 𝒱 sol (fun f x t ↦ f (x t) - f xStar)
      (essentialRate (fun t ↦ Real.exp (-2 * (μ / L) * t) * R) 1) := by
  rw [isWorstCaseRate_iff]
  intro f hf x₀ hx₀
  refine ⟨1, zero_lt_one, fun t ht ↦ ?_⟩
  simpa [essentialRate_apply] using
    gradFlow_essentialRate_stronglyConvex (hℱ f hf) hμ hL (hsol f hf x₀ hx₀) (h𝒱 f hf x₀ hx₀)
      (zero_le_one.trans ht)

end GradientFlow

/-! ### Part 2: Section 4.2 — ODE for Accelerated Gradient Method -/

section AcceleratedGradientODE

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Rescaled first-order ODE vector field `\eqref{NAG}` for the accelerated gradient method on
`E × E`:
$\dot{x} = \frac{\dot{\alpha}(t)}{\alpha(t)}(v - x)$,
$\dot{v} = -\frac{\dot{\alpha}(t)}{4} \nabla f(x)$. -/
noncomputable def nagVec [CompleteSpace E] (α : ℝ → ℝ) (f : E → ℝ) (y : E × E) (t : ℝ) : E × E :=
  ((deriv α t / α t) • (y.2 - y.1), -(deriv α t / 4) • gradient f y.1)

/-- Definitional unfolding of `nagVec`. -/
theorem nagVec_def [CompleteSpace E] (α : ℝ → ℝ) (f : E → ℝ) :
    nagVec α f = fun y t ↦
      ((deriv α t / α t) • (y.2 - y.1), -(deriv α t / 4) • gradient f y.1) := by
  rfl

/-- Pointwise evaluation of `nagVec`. -/
@[simp, grind =]
theorem nagVec_apply [CompleteSpace E] (α : ℝ → ℝ) (f : E → ℝ) (y : E × E) (t : ℝ) :
    nagVec α f y t = ((deriv α t / α t) • (y.2 - y.1), -(deriv α t / 4) • gradient f y.1) := by
  rfl

/-- Essential time-rescaling $\alpha(t) = t^2 / L$ for the accelerated gradient ODE. -/
noncomputable def nagEssentialScale (L t : ℝ) : ℝ :=
  t ^ 2 / L

/-- Definitional unfolding of `nagEssentialScale`. -/
theorem nagEssentialScale_def (L : ℝ) :
    nagEssentialScale L = fun t ↦ t ^ 2 / L := by
  rfl

/-- Pointwise evaluation of `nagEssentialScale`. -/
@[simp, grind =]
theorem nagEssentialScale_apply (L t : ℝ) :
    nagEssentialScale L t = t ^ 2 / L := by
  rfl

/-- Derivative of `nagEssentialScale L` is `2 * t / L`. -/
theorem hasDerivAt_nagEssentialScale (L t : ℝ) :
    HasDerivAt (nagEssentialScale L) (2 * t / L) t := by
  have h : nagEssentialScale L = fun s ↦ s ^ 2 / L := rfl
  rw [h]
  simpa [pow_one] using (hasDerivAt_pow 2 t).div_const L

/-- `deriv (nagEssentialScale L) t = 2 * t / L`. -/
@[simp]
theorem deriv_nagEssentialScale (L t : ℝ) :
    deriv (nagEssentialScale L) t = 2 * t / L :=
  (hasDerivAt_nagEssentialScale L t).deriv

/-- `nagEssentialScale L` is a valid time-rescaling whenever `0 < L`. -/
theorem isTimeRescaling_nagEssentialScale {L : ℝ} (hL : 0 < L) :
    IsTimeRescaling (nagEssentialScale L) := by
  rw [isTimeRescaling_iff]
  refine ⟨by simp [nagEssentialScale_apply], ?_, ?_, ?_⟩
  · have h : nagEssentialScale L = fun t ↦ t ^ 2 / L := rfl
    rw [h]
    exact ((continuous_pow 2).div_const L).continuousOn
  · intro t ht
    refine ⟨(hasDerivAt_nagEssentialScale L t).differentiableAt, ?_⟩
    rw [deriv_nagEssentialScale]
    positivity
  · have h : nagEssentialScale L = fun t ↦ L⁻¹ * t ^ 2 := by
      ext t
      simp [nagEssentialScale_apply, div_eq_inv_mul]
    rw [h]
    exact (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop (inv_pos.2 hL)

/-- Spatial Jacobian of `nagVec α f` at `(y, t)` equals the $2 \times 2$ block operator
`blockTwoOp (TauCeti.hessianOperator f y.1).toLinearMap (-(deriv α t / α t)) (deriv α t / α t)
  (-(deriv α t / 4)) 0 0 0`. -/
theorem vecFieldJacobian_nagVec [CompleteSpace E] {α : ℝ → ℝ} {f : E → ℝ} {y : E × E} {t : ℝ}
    (hc2 : ContDiffAt ℝ 2 f y.1) :
    vecFieldJacobian (nagVec α f) y t =
      blockTwoOp (TauCeti.hessianOperator f y.1).toLinearMap
        (-(deriv α t / α t)) (deriv α t / α t) (-(deriv α t / 4)) 0 0 0 := by
  let a : ℝ := deriv α t / α t
  let b : ℝ := -(deriv α t / 4)
  have h1 : HasFDerivAt (fun z : E × E ↦ a • (z.2 - z.1))
      (a • (ContinuousLinearMap.snd ℝ E E - ContinuousLinearMap.fst ℝ E E)) y :=
    (hasFDerivAt_snd.sub hasFDerivAt_fst).const_smul a
  have h2 : HasFDerivAt (fun z : E × E ↦ b • gradient f z.1)
      (b • ((TauCeti.hessianOperator f y.1).comp (ContinuousLinearMap.fst ℝ E E))) y := by
    have hgrad : HasFDerivAt (fun z : E × E ↦ gradient f z.1)
        ((TauCeti.hessianOperator f y.1).comp (ContinuousLinearMap.fst ℝ E E)) y :=
      hc2.hasFDerivAt_gradient.comp y hasFDerivAt_fst
    exact hgrad.const_smul b
  have hprod : HasFDerivAt (fun z : E × E ↦ nagVec α f z t)
      ((a • (ContinuousLinearMap.snd ℝ E E - ContinuousLinearMap.fst ℝ E E)).prod
        (b • ((TauCeti.hessianOperator f y.1).comp (ContinuousLinearMap.fst ℝ E E)))) y := by
    have heq : (fun z : E × E ↦ nagVec α f z t) =
        fun z : E × E ↦ (a • (z.2 - z.1), b • gradient f z.1) := by
      ext z <;> simp [nagVec_apply, a, b]
    rw [heq]
    exact h1.prodMk h2
  rw [vecFieldJacobian_def, hprod.fderiv]
  refine LinearMap.ext fun ⟨dx, dv⟩ ↦ Prod.ext ?_ ?_
  · simp [blockTwoOp_apply, a, sub_eq_add_neg, add_comm, neg_smul]
  · simp [blockTwoOp_apply, b]

/-- Spectral radius upper bound for `nagVec α f` on $\mathcal{S}_{0, L}$ (Section 4.2, L847):
$\rho(\partial g / \partial y) \le \max(\dot{\alpha}(t) / \alpha(t),
(\dot{\alpha}(t) / 2) \sqrt{L / \alpha(t)})$. -/
theorem vecFieldSpectralRadius_nagVec_le [FiniteDimensional ℝ E] {L : ℝ} {α : ℝ → ℝ}
    {f : E → ℝ} {y : E × E} {t : ℝ}
    (hf : SmoothStronglyConvex 0 L f) (hc2 : ContDiffAt ℝ 2 f y.1)
    (hα : 0 < α t) (hdα : 0 ≤ deriv α t) :
    vecFieldSpectralRadius (nagVec α f) y t ≤
      max (deriv α t / α t) (deriv α t / 2 * Real.sqrt (L / α t)) := by
  have hmax_nn : 0 ≤ max (deriv α t / α t) (deriv α t / 2 * Real.sqrt (L / α t)) :=
    le_max_of_le_left (div_nonneg hdα hα.le)
  by_cases hnt : Nontrivial E
  · rw [vecFieldSpectralRadius_def, vecFieldJacobian_nagVec hc2]
    refine linearSpectralRadius_le_of_forall_mem hmax_nn fun z hz ↦ ?_
    rw [mem_complexifiedSpectrum_blockTwoOp_iff] at hz
    obtain ⟨lam, hlam_spec, hquad⟩ := hz
    obtain ⟨him, hlow, hupp⟩ :=
      mem_complexifiedSpectrum_hessianOperator_mem_Icc hf hc2 hlam_spec
    have hlam_eq : lam = (lam.re : ℂ) := Complex.ext rfl (by simp [him])
    rw [hlam_eq] at hquad
    let a : ℝ := deriv α t / α t
    let d : ℝ := deriv α t
    have hquad' : (z : ℂ) ^ 2 + (a : ℂ) * z + ((a : ℂ) * (d : ℂ) * (lam.re : ℂ) / 4) = 0 := by
      simp only [a, d]
      push_cast at hquad ⊢
      linear_combination hquad
    exact norm_le_of_nag_quadratic hα hdα rfl hlow hupp hquad'
  · have : Subsingleton E := not_nontrivial_iff_subsingleton.1 hnt
    have hzero : vecFieldJacobian (nagVec α f) y t = 0 := Subsingleton.elim _ _
    rw [vecFieldSpectralRadius_def, hzero, linearSpectralRadius_zero]
    exact hmax_nn

/-- Exact spectral radius attainment for `nagVec (nagEssentialScale L) (quadObj L)`:
for every $t > 1$ and $L > 0$, $\rho(\partial g / \partial y) = 1$. -/
theorem vecFieldSpectralRadius_nagVec_quadObj [FiniteDimensional ℝ E] [Nontrivial E]
    {L : ℝ} (hL : 0 < L) (y : E × E) {t : ℝ} (ht : 1 < t) :
    vecFieldSpectralRadius (nagVec (nagEssentialScale L) (quadObj (E := E) L)) y t = 1 := by
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hc2 : ContDiffAt ℝ 2 (quadObj (E := E) L) y.1 := (quadObj_contDiff L).contDiffAt
  have hcoeff1 : deriv (nagEssentialScale L) t / nagEssentialScale L t = 2 / t := by
    rw [deriv_nagEssentialScale, nagEssentialScale_apply]
    field_simp [hL.ne', ht0.ne']
  have hcoeff2 : deriv (nagEssentialScale L) t / 4 = t / (2 * L) := by
    rw [deriv_nagEssentialScale]
    field_simp [hL.ne']
    ring
  rw [vecFieldSpectralRadius_def, vecFieldJacobian_nagVec hc2, hcoeff1, hcoeff2]
  have hspec_eq : ∀ z : ℂ,
      z ∈ Dynamics.complexifiedSpectrum
        (blockTwoOp (TauCeti.hessianOperator (quadObj (E := E) L) y.1).toLinearMap
          (-(2 / t)) (2 / t) (-(t / (2 * L))) 0 0 0) ↔
      z ^ 2 + ((2 / t : ℝ) : ℂ) * z + 1 = 0 := by
    intro z
    rw [mem_complexifiedSpectrum_blockTwoOp_iff]
    constructor
    · rintro ⟨lam, hlam_spec, hquad⟩
      have hsc := quadObj_smoothStronglyConvex (E := E) hL.le le_rfl le_rfl
      obtain ⟨him, hlow, hupp⟩ :=
        mem_complexifiedSpectrum_hessianOperator_mem_Icc hsc hc2 hlam_spec
      have hlam_eq : lam = (L : ℂ) := Complex.ext (le_antisymm hupp hlow) (by simp [him])
      rw [hlam_eq] at hquad
      have hL_ne : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hL.ne'
      have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht0.ne'
      push_cast at hquad ⊢
      have hcancel : (2 / (t : ℂ)) * (-(t / (2 * L)) * L) = -1 := by
        field_simp [hL_ne, ht_ne]
      linear_combination hquad + hcancel
    · intro hquad
      have hL_mem : (L : ℂ) ∈ Dynamics.complexifiedSpectrum
          (TauCeti.hessianOperator (quadObj (E := E) L) y.1).toLinearMap := by
        rw [quadObj_hessianOperator]
        exact mem_complexifiedSpectrum_smul_id L
      refine ⟨(L : ℂ), hL_mem, ?_⟩
      have hL_ne : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hL.ne'
      have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht0.ne'
      push_cast at hquad ⊢
      have hcancel : (2 / (t : ℂ)) * (-(t / (2 * L)) * L) = -1 := by
        field_simp [hL_ne, ht_ne]
      linear_combination hquad - hcancel
  have ht2 : 0 ≤ t ^ 2 - 1 := by nlinarith
  refine le_antisymm ?_ ?_
  · refine linearSpectralRadius_le_of_forall_mem zero_le_one fun z hz ↦ ?_
    have hquad := (hspec_eq z).1 hz
    have hsq : ((t : ℂ) * z + 1) ^ 2 = (Complex.I * (Real.sqrt (t ^ 2 - 1) : ℂ)) ^ 2 := by
      rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt ht2]
      push_cast at hquad ⊢
      have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht0.ne'
      have hmul : (t : ℂ) ^ 2 * (z ^ 2 + 2 / (t : ℂ) * z + 1) = 0 := by rw [hquad, mul_zero]
      have hsimp : (t : ℂ) ^ 2 * (z ^ 2 + 2 / (t : ℂ) * z + 1) =
          (t : ℂ) ^ 2 * z ^ 2 + 2 * (t : ℂ) * z + (t : ℂ) ^ 2 := by
        field_simp [ht_ne]
      linear_combination hmul - hsimp
    have hnorm_tz : ‖(t : ℂ) * z‖ ^ 2 = t ^ 2 := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with hrt | hrt
      · have heq : (t : ℂ) * z = ((-1 : ℝ) : ℂ) + (Real.sqrt (t ^ 2 - 1) : ℂ) * Complex.I := by
          push_cast; linear_combination hrt
        rw [← Complex.normSq_eq_norm_sq, heq, Complex.normSq_add_mul_I, Real.sq_sqrt ht2]
        ring
      · have heq : (t : ℂ) * z =
            ((-1 : ℝ) : ℂ) + ((-Real.sqrt (t ^ 2 - 1) : ℝ) : ℂ) * Complex.I := by
          push_cast; linear_combination hrt
        rw [← Complex.normSq_eq_norm_sq, heq, Complex.normSq_add_mul_I, neg_sq, neg_sq,
          Real.sq_sqrt ht2]
        ring
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0, mul_pow] at hnorm_tz
    have hz_sq : ‖z‖ ^ 2 = 1 := by
      have ht2_pos : (0 : ℝ) < t ^ 2 := sq_pos_of_pos ht0
      nlinarith
    have hz_eq : ‖z‖ = 1 := by nlinarith [norm_nonneg z]
    exact hz_eq.le
  · let z₀ : ℂ := ((-1 / t : ℝ) : ℂ) + ((Real.sqrt (t ^ 2 - 1) / t : ℝ) : ℂ) * Complex.I
    have hz₀_mem : z₀ ∈ Dynamics.complexifiedSpectrum
        (blockTwoOp (TauCeti.hessianOperator (quadObj (E := E) L) y.1).toLinearMap
          (-(2 / t)) (2 / t) (-(t / (2 * L))) 0 0 0) := by
      rw [hspec_eq]
      have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht0.ne'
      have htz₀ : (t : ℂ) * z₀ = -1 + (Real.sqrt (t ^ 2 - 1) : ℂ) * Complex.I := by
        simp only [z₀]
        push_cast
        field_simp [ht_ne]
      have hsq : ((t : ℂ) * z₀ + 1) ^ 2 = -((t ^ 2 - 1 : ℝ) : ℂ) := by
        rw [htz₀, show (-1 : ℂ) + (Real.sqrt (t ^ 2 - 1) : ℂ) * Complex.I + 1 =
            (Real.sqrt (t ^ 2 - 1) : ℂ) * Complex.I by ring, mul_pow, Complex.I_sq,
          ← Complex.ofReal_pow, Real.sq_sqrt ht2]
        ring
      have hpoly : (t : ℂ) ^ 2 * (z₀ ^ 2 + ((2 / t : ℝ) : ℂ) * z₀ + 1) = 0 := by
        have hid : (t : ℂ) ^ 2 * (z₀ ^ 2 + ((2 / t : ℝ) : ℂ) * z₀ + 1) =
            ((t : ℂ) * z₀ + 1) ^ 2 + ((t ^ 2 - 1 : ℝ) : ℂ) := by
          push_cast
          field_simp [ht_ne]
          ring
        rw [hid, hsq, neg_add_cancel]
      exact (mul_eq_zero.1 hpoly).resolve_left (pow_ne_zero 2 ht_ne)
    have hz₀_norm : ‖z₀‖ = 1 := by
      have hsq : ‖z₀‖ ^ 2 = 1 := by
        rw [← Complex.normSq_eq_norm_sq]
        simp only [z₀, Complex.normSq_add_mul_I]
        rw [div_pow, div_pow, Real.sq_sqrt ht2]
        field_simp [ht0.ne']
        ring
      nlinarith [norm_nonneg z₀]
    exact le_linearSpectralRadius_of_mem hz₀_mem hz₀_norm.ge

/-- Section 4.2: the rescaled accelerated gradient ODE with $\alpha(t) = t^2 / L$ is
$1$-essential on $\mathcal{S}_{0, L} \cap C^2$ for any nonempty initial set `𝒱` and any
solution map `sol`. -/
theorem isEssentialDynamics_nag [FiniteDimensional ℝ E] [Nontrivial E]
    {L : ℝ} (hL : 0 < L) {𝒱 : Set (E × E)} (h𝒱 : 𝒱.Nonempty)
    (sol : (E → ℝ) → (E × E) → ℝ → (E × E)) :
    IsEssentialDynamics {f : E → ℝ | SmoothStronglyConvex 0 L f ∧ ContDiff ℝ 2 f} 𝒱
      (nagVec (nagEssentialScale L)) sol 1 := by
  let ℱ : Set (E → ℝ) := {f : E → ℝ | SmoothStronglyConvex 0 L f ∧ ContDiff ℝ 2 f}
  obtain ⟨y₀, hy₀⟩ := h𝒱
  let q : E → ℝ := quadObj L
  have hq_mem : q ∈ ℱ := ⟨quadObj_smoothStronglyConvex hL.le hL.le le_rfl, quadObj_contDiff L⟩
  have hq_ev : ∀ᶠ t : ℝ in Filter.atTop,
      vecFieldSpectralRadius (nagVec (nagEssentialScale L) q) (sol q y₀ t) t = 1 := by
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with t ht
    exact vecFieldSpectralRadius_nagVec_quadObj hL (sol q y₀ t) ht
  have hq_tendsto : Filter.Tendsto
      (fun t ↦ vecFieldSpectralRadius (nagVec (nagEssentialScale L) q) (sol q y₀ t) t)
      Filter.atTop (𝓝 1) :=
    tendsto_const_nhds.congr' (hq_ev.mono fun _ h ↦ h.symm)
  have hq_conv : (q, y₀) ∈ convergingDomain ℱ 𝒱 (nagVec (nagEssentialScale L)) sol := by
    rw [mem_convergingDomain_iff]
    exact ⟨hq_mem, hy₀, 1, hq_tendsto⟩
  refine isEssentialDynamics_of_ub_of_lb zero_lt_one ⟨(q, y₀), hq_conv⟩ ?_ ?_
  · intro f hf x₀ _
    refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with t ht
    have ht0 : 0 < t := by linarith
    have hα_pos : 0 < nagEssentialScale L t := by
      rw [nagEssentialScale_apply]; positivity
    have hdα_nn : 0 ≤ deriv (nagEssentialScale L) t := by
      rw [deriv_nagEssentialScale]; positivity
    have hle := vecFieldSpectralRadius_nagVec_le (y := sol f x₀ t)
      hf.1 hf.2.contDiffAt hα_pos hdα_nn
    have hterm1 : deriv (nagEssentialScale L) t / nagEssentialScale L t ≤ 1 := by
      rw [deriv_nagEssentialScale, nagEssentialScale_apply]
      have heq : 2 * t / L / (t ^ 2 / L) = 2 / t := by field_simp [hL.ne', ht0.ne']
      rw [heq, div_le_one ht0]
      exact ht
    have hterm2 :
        deriv (nagEssentialScale L) t / 2 * Real.sqrt (L / nagEssentialScale L t) = 1 := by
      rw [deriv_nagEssentialScale, nagEssentialScale_apply]
      have hdiv : L / (t ^ 2 / L) = (L / t) ^ 2 := by field_simp [hL.ne', ht0.ne']
      rw [hdiv, Real.sqrt_sq (div_nonneg hL.le ht0.le)]
      field_simp [hL.ne', ht0.ne']
    have hle1 : vecFieldSpectralRadius (nagVec (nagEssentialScale L) f) (sol f x₀ t) t ≤ 1 :=
      hle.trans (max_le hterm1 hterm2.le)
    exact ENNReal.ofReal_le_ofReal hle1
  · refine le_iSup₂_of_le (q, y₀) hq_conv ?_
    have hlim_eq : Filter.limsup
        (fun t ↦ ENNReal.ofReal
          (vecFieldSpectralRadius (nagVec (nagEssentialScale L) q) (sol q y₀ t) t))
        Filter.atTop = ENNReal.ofReal 1 := by
      have hcongr :
          (fun t ↦ ENNReal.ofReal
            (vecFieldSpectralRadius (nagVec (nagEssentialScale L) q) (sol q y₀ t) t))
          =ᶠ[Filter.atTop] fun _ ↦ ENNReal.ofReal 1 :=
        hq_ev.mono fun t ht ↦ by dsimp only; rw [ht]
      rw [Filter.limsup_congr hcongr, Filter.limsup_const]
    rw [hlim_eq]

/-- General second-order ODE reduction for `nagVec` with quadratic time-scaling
$\alpha(t) = c t^2$ ($c \neq 0$): the $x$-component of any solution satisfies
$\ddot{x} + \frac{3}{t} \dot{x} + c \nabla f(x) = 0$ for all $t > 0$. -/
theorem nag_secondOrder_ode_of_quadScale [CompleteSpace E] {c : ℝ} (hc : c ≠ 0) {f : E → ℝ}
    {y₀ : E × E} {y : ℝ → E × E}
    (hy : IsOdeSolution (nagVec (fun s ↦ c * s ^ 2) f) y₀ y) {t : ℝ} (ht : 0 < t) :
    deriv (deriv (fun s ↦ (y s).1)) t + (3 / t) • deriv (fun s ↦ (y s).1) t +
      c • gradient f (y t).1 = 0 := by
  have hdα : ∀ s : ℝ, deriv (fun u ↦ c * u ^ 2) s = 2 * c * s := by
    intro s
    have h := ((hasDerivAt_pow 2 s).const_mul c).deriv
    rw [h]
    ring
  have hxy : ∀ s > 0, HasDerivAt (fun u ↦ (y u).1) ((2 / s) • ((y s).2 - (y s).1)) s := by
    intro s hs
    have hdy := hasDerivAt_fst_of_prod (hasDerivAt_of_isOdeSolution hy hs)
    have hcoeff : deriv (fun u ↦ c * u ^ 2) s / (c * s ^ 2) = 2 / s := by
      rw [hdα s]; field_simp [hc, hs.ne']
    rw [nagVec_apply, hcoeff] at hdy
    exact hdy
  have hvy : ∀ s > 0, HasDerivAt (fun u ↦ (y u).2) (-(c * s / 2) • gradient f (y s).1) s := by
    intro s hs
    have hdy := hasDerivAt_snd_of_prod (hasDerivAt_of_isOdeSolution hy hs)
    have hcoeff : deriv (fun u ↦ c * u ^ 2) s / 4 = c * s / 2 := by
      rw [hdα s]; ring
    rw [nagVec_apply, hcoeff] at hdy
    exact hdy
  have hev : deriv (fun u ↦ (y u).1) =ᶠ[𝓝 t] fun s ↦ (2 / s) • ((y s).2 - (y s).1) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact (hxy s hs).deriv
  have hinv : HasDerivAt (fun s : ℝ ↦ 2 / s) (-2 / t ^ 2) t := by
    have h1 := (hasDerivAt_inv ht.ne').const_mul (2 : ℝ)
    simpa [div_eq_mul_inv, mul_neg, neg_div] using h1
  have hdiff : HasDerivAt (fun s ↦ (y s).2 - (y s).1)
      (-(c * t / 2) • gradient f (y t).1 - (2 / t) • ((y t).2 - (y t).1)) t :=
    (hvy t ht).sub (hxy t ht)
  have hdd_aux : HasDerivAt (fun s ↦ (2 / s) • ((y s).2 - (y s).1))
      ((2 / t) • (-(c * t / 2) • gradient f (y t).1 - (2 / t) • ((y t).2 - (y t).1)) +
        (-2 / t ^ 2) • ((y t).2 - (y t).1)) t :=
    hinv.smul hdiff
  have hdd : deriv (deriv (fun s ↦ (y s).1)) t =
      (2 / t) • (-(c * t / 2) • gradient f (y t).1 - (2 / t) • ((y t).2 - (y t).1)) +
        (-2 / t ^ 2) • ((y t).2 - (y t).1) := by
    rw [hev.deriv_eq, hdd_aux.deriv]
  have hdx : deriv (fun s ↦ (y s).1) t = (2 / t) • ((y t).2 - (y t).1) := (hxy t ht).deriv
  let u : E := (y t).2 - (y t).1
  let g : E := gradient f (y t).1
  change deriv (deriv (fun s ↦ (y s).1)) t + (3 / t) • deriv (fun s ↦ (y s).1) t + c • g = 0
  rw [hdd, hdx]
  change (2 / t) • (-(c * t / 2) • g - (2 / t) • u) + (-2 / t ^ 2) • u +
      (3 / t) • ((2 / t) • u) + c • g = 0
  rw [smul_sub, smul_smul, smul_smul, smul_smul]
  have hc1 : (2 / t) * (-(c * t / 2)) = -c := by field_simp [ht.ne']
  have hc2 : -((2 / t) * (2 / t)) + (-2 / t ^ 2) + (3 / t) * (2 / t) = 0 := by
    field_simp [ht.ne']; ring
  rw [hc1]
  have hcomb :
      ((-c) • g - ((2 / t) * (2 / t)) • u) + (-2 / t ^ 2) • u +
          ((3 / t) * (2 / t)) • u + c • g =
        (-((2 / t) * (2 / t)) + (-2 / t ^ 2) + (3 / t) * (2 / t)) • u + (-c + c) • g := by
    simp only [add_smul, neg_smul]
    abel
  rw [hcomb, hc2, neg_add_cancel, zero_smul, zero_smul, add_zero]

/-- Equation `\eqref{NAGLODE}` (L851–854): under the $1$-essential scaling $\alpha(t) = t^2 / L$,
any solution `y = (x, v)` of `\eqref{NAG}` satisfies
$\ddot{x} + \frac{3}{t} \dot{x} + \frac{1}{L} \nabla f(x) = 0$ for all $t > 0$. -/
theorem nag_essential_secondOrder_ode [CompleteSpace E] {L : ℝ} (hL : 0 < L) {f : E → ℝ}
    {y₀ : E × E} {y : ℝ → E × E}
    (hy : IsOdeSolution (nagVec (nagEssentialScale L) f) y₀ y) {t : ℝ} (ht : 0 < t) :
    deriv (deriv (fun s ↦ (y s).1)) t + (3 / t) • deriv (fun s ↦ (y s).1) t +
      (1 / L) • gradient f (y t).1 = 0 := by
  have hα : nagEssentialScale L = fun s ↦ (1 / L) * s ^ 2 := by
    ext s; simp [nagEssentialScale_apply, div_eq_inv_mul]
  rw [hα] at hy
  exact nag_secondOrder_ode_of_quadScale (one_div_ne_zero hL.ne') hy ht

/-- Equation `\eqref{example}` (L834): under $\alpha(t) = t^2$, any solution `y = (x, v)` of
`\eqref{NAG}` satisfies the Su–Boyd–Candès AGM ODE
$\ddot{x} + \frac{3}{t} \dot{x} + \nabla f(x) = 0$ for all $t > 0$. -/
theorem nag_agm_secondOrder_ode [CompleteSpace E] {f : E → ℝ} {y₀ : E × E} {y : ℝ → E × E}
    (hy : IsOdeSolution (nagVec (fun s ↦ s ^ 2) f) y₀ y) {t : ℝ} (ht : 0 < t) :
    deriv (deriv (fun s ↦ (y s).1)) t + (3 / t) • deriv (fun s ↦ (y s).1) t +
      gradient f (y t).1 = 0 := by
  have hα : (fun s : ℝ ↦ s ^ 2) = fun s ↦ (1 : ℝ) * s ^ 2 := by ext s; ring
  rw [hα] at hy
  simpa using nag_secondOrder_ode_of_quadScale one_ne_zero hy ht

/-- Converse equivalence for `\eqref{NAGLODE}` / `\eqref{example}`: if `x : ℝ → E` is twice
differentiable on `(0, ∞)` and solves $\ddot{x} + \frac{3}{t} \dot{x} + c \nabla f(x) = 0$
with $x(0) = x_0$, $x$ right-continuous at $0$, and $(t/2)\dot{x}(t) \to 0$ as $t \to 0^+$, then
$y(t) = (x(t), x(t) + \frac{t}{2} \dot{x}(t))$ (with $y(0) = (x_0, x_0)$) solves
`nagVec (fun s ↦ c * s ^ 2) f`. -/
theorem nag_of_secondOrder_ode [CompleteSpace E] {c : ℝ} (hc : c ≠ 0) {f : E → ℝ}
    {x₀ : E} {x : ℝ → E}
    (hx0 : x 0 = x₀)
    (hx_cont : ContinuousWithinAt x (Set.Ici 0) 0)
    (hx_diff : ∀ t > 0, DifferentiableAt ℝ x t)
    (hdx_diff : ∀ t > 0, DifferentiableAt ℝ (deriv x) t)
    (hlim : Filter.Tendsto (fun t : ℝ ↦ (t / 2) • deriv x t) (𝓝[>] 0) (𝓝 0))
    (hode : ∀ t > 0, deriv (deriv x) t + (3 / t) • deriv x t + c • gradient f (x t) = 0) :
    IsOdeSolution (nagVec (fun s ↦ c * s ^ 2) f) (x₀, x₀)
      (fun t ↦ (x t, if t = 0 then x₀ else x t + (t / 2) • deriv x t)) := by
  let v : ℝ → E := fun t ↦ if t = 0 then x₀ else x t + (t / 2) • deriv x t
  have hv0 : v 0 = x₀ := by simp [v]
  have hv_pos : ∀ t > 0, v t = x t + (t / 2) • deriv x t := fun t ht ↦ by
    simp [v, ht.ne']
  have hdα : ∀ s : ℝ, deriv (fun u ↦ c * u ^ 2) s = 2 * c * s := by
    intro s
    have h := ((hasDerivAt_pow 2 s).const_mul c).deriv
    rw [h]
    ring
  rw [isOdeSolution_iff]
  refine ⟨Prod.ext hx0 hv0, ContinuousWithinAt.prodMk hx_cont ?_, ?_⟩
  · change ContinuousWithinAt v (Set.Ici 0) 0
    rw [ContinuousWithinAt, hv0]
    have hzero : Filter.Tendsto v (𝓝[{0}] (0 : ℝ)) (𝓝 x₀) := by
      have heq : v =ᶠ[𝓝[{0}] (0 : ℝ)] fun _ ↦ x₀ := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        rw [Set.mem_singleton_iff.1 ht, hv0]
      exact tendsto_const_nhds.congr' (heq.mono fun _ h ↦ h.symm)
    have hpos : Filter.Tendsto v (𝓝[>] (0 : ℝ)) (𝓝 x₀) := by
      have hx_right : Filter.Tendsto x (𝓝[>] (0 : ℝ)) (𝓝 x₀) := by
        rw [← hx0]
        exact hx_cont.mono Set.Ioi_subset_Ici_self
      have hadd : Filter.Tendsto (fun t ↦ x t + (t / 2) • deriv x t) (𝓝[>] (0 : ℝ)) (𝓝 (x₀ + 0)) :=
        hx_right.add hlim
      rw [add_zero] at hadd
      refine hadd.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (hv_pos t ht).symm
    have hunion : Set.Ici (0 : ℝ) = {0} ∪ Set.Ioi 0 := by
      ext t
      simp [le_iff_eq_or_lt, eq_comm]
    rw [hunion, nhdsWithin_union]
    exact hzero.sup hpos
  · intro t ht
    have hdx_t : HasDerivAt x (deriv x t) t := (hx_diff t ht).hasDerivAt
    have hddx_t : HasDerivAt (deriv x) (deriv (deriv x) t) t := (hdx_diff t ht).hasDerivAt
    have hv_ev : v =ᶠ[𝓝 t] fun s ↦ x s + (s / 2) • deriv x s := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact hv_pos s hs
    have hhalf : HasDerivAt (fun s : ℝ ↦ s / 2) (1 / 2) t := (hasDerivAt_id t).div_const 2
    have hdv_aux : HasDerivAt (fun s ↦ x s + (s / 2) • deriv x s)
        (deriv x t + ((t / 2) • deriv (deriv x) t + (1 / 2 : ℝ) • deriv x t)) t :=
      hdx_t.add (hhalf.smul hddx_t)
    have hdv : HasDerivAt v (-(c * t / 2) • gradient f (x t)) t := by
      have h1 := hdv_aux.congr_of_eventuallyEq hv_ev
      convert h1 using 1
      have hdd_eq : deriv (deriv x) t = -(3 / t) • deriv x t - c • gradient f (x t) := by
        have h0 := hode t ht
        rw [eq_sub_iff_add_eq, neg_smul, eq_neg_iff_add_eq_zero]
        simpa [add_assoc, add_comm, add_left_comm] using h0
      rw [hdd_eq, smul_sub, smul_smul, smul_smul]
      have hc1 : t / 2 * (-(3 / t)) = -(3 / 2) := by field_simp [ht.ne']
      have hc2 : t / 2 * c = c * t / 2 := by ring
      rw [hc1, hc2]
      have hcancel : deriv x t + ((-(3 / 2 : ℝ)) • deriv x t - (c * t / 2) • gradient f (x t) +
          (1 / 2 : ℝ) • deriv x t) =
          ((1 : ℝ) + -(3 / 2) + 1 / 2) • deriv x t - (c * t / 2) • gradient f (x t) := by
        simp only [add_smul, one_smul]
        abel
      rw [hcancel]
      norm_num
    have hpair : HasDerivAt (fun s ↦ (x s, v s))
        (nagVec (fun s ↦ c * s ^ 2) f (x t, v t) t) t := by
      have hfst_eq : (deriv (fun s ↦ c * s ^ 2) t / (c * t ^ 2)) • (v t - x t) = deriv x t := by
        rw [hdα t, hv_pos t ht, add_sub_cancel_left, smul_smul]
        have h1 : 2 * c * t / (c * t ^ 2) * (t / 2) = 1 := by field_simp [hc, ht.ne']
        rw [h1, one_smul]
      have hsnd_eq : -(deriv (fun s ↦ c * s ^ 2) t / 4) • gradient f (x t) =
          -(c * t / 2) • gradient f (x t) := by
        rw [hdα t]
        congr 1
        ring
      have hraw : HasDerivAt (fun s ↦ (x s, v s))
          (deriv x t, -(c * t / 2) • gradient f (x t)) t := by
        simpa using (hdx_t.hasFDerivAt.prodMk hdv.hasFDerivAt).hasDerivAt
      rw [nagVec_apply, hfst_eq, hsnd_eq]
      exact hraw
    exact hpair.hasDerivWithinAt

/-- Accelerated gradient ODE convergence rate (Section 4.2, L835): for any solution `y = (x, v)`
of `\eqref{NAG}` with $y(0) = (x_0, x_0)$, `f ∈ \mathcal{S}_{0, L}`, and any reference point
`xStar : E` (in particular, a global minimizer),
$f(x(t)) - f(x^\star) \le 2 \|x_0 - x^\star\|^2 / \alpha(t)$ for all $t > 0$. -/
theorem nag_rate_convex [CompleteSpace E] {L : ℝ} {α : ℝ → ℝ} {f : E → ℝ}
    {x₀ : E} (xStar : E) {y : ℝ → E × E}
    (hf : SmoothStronglyConvex 0 L f) (hα : IsTimeRescaling α)
    (hy : IsOdeSolution (nagVec α f) (x₀, x₀) y) {t : ℝ} (ht : 0 < t) :
    f (y t).1 - f xStar ≤ 2 * ‖x₀ - xStar‖ ^ 2 / α t := by
  let V : ℝ → ℝ := fun s ↦
    (α s / 4) * (f (y s).1 - f xStar) + (1 / 2 : ℝ) * ‖(y s).2 - xStar‖ ^ 2
  have hy_cont : ContinuousOn y (Set.Ici 0) := continuousOn_Ici_of_isOdeSolution hy
  have hx_cont : ContinuousOn (fun s ↦ (y s).1) (Set.Ici 0) :=
    continuous_fst.comp_continuousOn hy_cont
  have hv_cont : ContinuousOn (fun s ↦ (y s).2) (Set.Ici 0) :=
    continuous_snd.comp_continuousOn hy_cont
  have hf_cont : Continuous f := continuous_of_hasLipschitzGrad hf.hasLipschitzGrad
  have hV_cont : ContinuousOn V (Set.Ici 0) := by
    refine ((hα.continuousOn.div_const 4).mul
      ((hf_cont.comp_continuousOn hx_cont).sub continuousOn_const)).add ?_
    exact continuousOn_const.mul (((hv_cont.sub continuousOn_const).norm).pow 2)
  have hV_deriv : ∀ s > 0,
      HasDerivAt V
        ((deriv α s / 4) * (f (y s).1 + ⟪gradient f (y s).1, xStar - (y s).1⟫ - f xStar)) s := by
    intro s hs
    have hαs : 0 < α s := hα.pos_of_pos hs
    have hdα : HasDerivAt (fun u ↦ α u / 4) (deriv α s / 4) s :=
      (hα.differentiableAt_pos hs).hasDerivAt.div_const 4
    have hdy := hasDerivAt_of_isOdeSolution hy hs
    have hdx : HasDerivAt (fun u ↦ (y u).1) ((deriv α s / α s) • ((y s).2 - (y s).1)) s := by
      simpa [nagVec_apply] using hasDerivAt_fst_of_prod hdy
    have hdv : HasDerivAt (fun u ↦ (y u).2) (-(deriv α s / 4) • gradient f (y s).1) s := by
      simpa [nagVec_apply] using hasDerivAt_snd_of_prod hdy
    have hdf : HasDerivAt (fun u ↦ f (y u).1 - f xStar)
        ⟪gradient f (y s).1, (deriv α s / α s) • ((y s).2 - (y s).1)⟫ s :=
      (hasDerivAt_comp_hasLipschitzGrad hf.hasLipschitzGrad hdx).sub_const (f xStar)
    have hdn : HasDerivAt (fun u ↦ (1 / 2 : ℝ) * ‖(y u).2 - xStar‖ ^ 2)
        ⟪(y s).2 - xStar, -(deriv α s / 4) • gradient f (y s).1⟫ s :=
      hasDerivAt_half_norm_sub_sq hdv xStar
    have hsum := (hdα.mul hdf).add hdn
    convert hsum using 1
    rw [inner_smul_right, inner_smul_right,
      real_inner_comm (gradient f (y s).1) ((y s).2 - xStar)]
    have hcancel : α s / 4 * (deriv α s / α s) = deriv α s / 4 := by
      field_simp [hαs.ne']
    have hvec : (y s).2 - (y s).1 - ((y s).2 - xStar) = xStar - (y s).1 := by abel
    have hinner : ⟪gradient f (y s).1, (y s).2 - (y s).1⟫ -
        ⟪gradient f (y s).1, (y s).2 - xStar⟫ = ⟪gradient f (y s).1, xStar - (y s).1⟫ := by
      rw [← inner_sub_right, hvec]
    calc
      deriv α s / 4 * (f (y s).1 + ⟪gradient f (y s).1, xStar - (y s).1⟫ - f xStar)
          = deriv α s / 4 * (f (y s).1 - f xStar) +
              deriv α s / 4 * ⟪gradient f (y s).1, xStar - (y s).1⟫ := by ring
      _ = deriv α s / 4 * (f (y s).1 - f xStar) +
            (α s / 4 * (deriv α s / α s)) * ⟪gradient f (y s).1, (y s).2 - (y s).1⟫ +
            -(deriv α s / 4) * ⟪gradient f (y s).1, (y s).2 - xStar⟫ := by
            rw [← hinner, hcancel]; ring
      _ = deriv α s / 4 * (f (y s).1 - f xStar) +
            α s / 4 * (deriv α s / α s * ⟪gradient f (y s).1, (y s).2 - (y s).1⟫) +
            -(deriv α s / 4) * ⟪gradient f (y s).1, (y s).2 - xStar⟫ := by ring
  have hVt_le : V t ≤ V 0 := by
    refine lyapunov_le_zero hV_cont hV_deriv (fun s hs ↦ ?_) ht.le
    have hdα_pos : 0 < deriv α s := hα.deriv_pos hs
    have hconv : f (y s).1 + ⟪gradient f (y s).1, xStar - (y s).1⟫ - f xStar ≤ 0 := by
      have hsc := hf.add_inner_add_half_le (y s).1 xStar
      linarith
    exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg hdα_pos.le (by norm_num)) hconv
  have hV0 : V 0 = (1 / 2 : ℝ) * ‖x₀ - xStar‖ ^ 2 := by
    simp [V, hα.map_zero, (isOdeSolution_iff.1 hy).1]
  have hαt : 0 < α t := hα.pos_of_pos ht
  have hprod : (α t / 4) * (f (y t).1 - f xStar) ≤ (1 / 2 : ℝ) * ‖x₀ - xStar‖ ^ 2 := by
    have hnn : 0 ≤ (1 / 2 : ℝ) * ‖(y t).2 - xStar‖ ^ 2 := by positivity
    rw [hV0] at hVt_le
    dsimp only [V] at hVt_le
    linarith
  rw [le_div_iff₀ hαt]
  linarith

/-- Essential accelerated gradient ODE convergence rate (Section 4.2, L856): under
$\alpha(t) = t^2 / L$, $f(x(t)) - f(x^\star) \le 2 L \|x_0 - x^\star\|^2 / t^2$ for $t > 0$. -/
theorem nag_essentialRate_convex [CompleteSpace E] {L : ℝ} {f : E → ℝ}
    {x₀ : E} (xStar : E) {y : ℝ → E × E}
    (hf : SmoothStronglyConvex 0 L f) (hL : 0 < L)
    (hy : IsOdeSolution (nagVec (nagEssentialScale L) f) (x₀, x₀) y) {t : ℝ} (ht : 0 < t) :
    f (y t).1 - f xStar ≤ 2 * L * ‖x₀ - xStar‖ ^ 2 / t ^ 2 := by
  have hrate := nag_rate_convex xStar hf (isTimeRescaling_nagEssentialScale hL) hy ht
  calc
    f (y t).1 - f xStar ≤ 2 * ‖x₀ - xStar‖ ^ 2 / (t ^ 2 / L) := hrate
    _ = 2 * L * ‖x₀ - xStar‖ ^ 2 / t ^ 2 := by field_simp [hL.ne', ht.ne']

/-- Essential accelerated gradient ODE convergence rate with radius bound $\|x_0 - x^\star\| \le R$:
$f(x(t)) - f(x^\star) \le 2 L R^2 / t^2$ for $t > 0$. -/
theorem nag_essentialRate_convex_of_norm_le [CompleteSpace E] {L R : ℝ} {f : E → ℝ}
    {x₀ xStar : E} {y : ℝ → E × E}
    (hf : SmoothStronglyConvex 0 L f) (hL : 0 < L)
    (hy : IsOdeSolution (nagVec (nagEssentialScale L) f) (x₀, x₀) y)
    (hR : ‖x₀ - xStar‖ ≤ R) {t : ℝ} (ht : 0 < t) :
    f (y t).1 - f xStar ≤ 2 * L * R ^ 2 / t ^ 2 := by
  have hrate := nag_essentialRate_convex xStar hf hL hy ht
  have hsq : ‖x₀ - xStar‖ ^ 2 ≤ R ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (x₀ - xStar)]) hR
  refine hrate.trans ?_
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by positivity)) (by positivity)

/-- Worst-case / essential rate $2 L R^2 / t^2$ of the $1$-essential accelerated gradient ODE
on any objective class `ℱ` and initial set `𝒱` of diagonal points $(x_0, x_0)$ with
$\|x_0 - x^\star\| \le R$. -/
theorem isWorstCaseRate_nag_convex [CompleteSpace E] {L R : ℝ} {xStar : E}
    {ℱ : Set (E → ℝ)} {𝒱 : Set (E × E)} {sol : (E → ℝ) → (E × E) → ℝ → (E × E)}
    (hL : 0 < L)
    (hℱ : ∀ f ∈ ℱ, SmoothStronglyConvex 0 L f)
    (h𝒱 : ∀ y₀ ∈ 𝒱, y₀.1 = y₀.2 ∧ ‖y₀.1 - xStar‖ ≤ R)
    (hsol : ∀ f ∈ ℱ, ∀ y₀ ∈ 𝒱,
      IsOdeSolution (nagVec (nagEssentialScale L) f) y₀ (sol f y₀)) :
    IsWorstCaseRate ℱ 𝒱 sol (fun f y t ↦ f (y t).1 - f xStar)
      (essentialRate (fun t ↦ 2 * L * R ^ 2 / t ^ 2) 1) := by
  rw [isWorstCaseRate_iff]
  intro f hf y₀ hy₀
  obtain ⟨hdiag, hR⟩ := h𝒱 y₀ hy₀
  have hy₀_eq : y₀ = (y₀.1, y₀.1) := Prod.ext rfl hdiag.symm
  have hsol' : IsOdeSolution (nagVec (nagEssentialScale L) f) (y₀.1, y₀.1) (sol f y₀) :=
    hy₀_eq ▸ hsol f hf y₀ hy₀
  refine ⟨1, zero_lt_one, fun t ht ↦ ?_⟩
  simpa [essentialRate_apply] using
    nag_essentialRate_convex_of_norm_le (hℱ f hf) hL hsol' hR (zero_lt_one.trans_le ht)

end AcceleratedGradientODE

end Papers.arxiv_2512_23317
