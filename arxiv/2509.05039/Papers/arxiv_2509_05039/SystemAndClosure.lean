module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qian Huang, Christian Rohde, "Numerical
   approximations to statistical conservation laws for scalar hyperbolic equations",
   arXiv:2509.05039, https://arxiv.org/abs/2509.05039. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pi
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gaussian.Smooth

/-!
# Stochastic Fokker–Planck Equations and Source Closures

Formalization of Section 2 remarks ( lines 177–183, `rem:pos_st` lines 359–366,
and closed equations for $Q = Q(u)$ and $Q = Q(u, \nabla_x u)$ lines 185–205) of Qian Huang and
Christian Rohde, *Numerical approximations to statistical conservation laws for scalar hyperbolic
equations* (`arXiv:2509.05039`, `SPP_scalar.tex`).

## Main declarations

* **Stochastic Fokker–Planck CDF/PDF (`eq:F_eq_st`, `rem:pos_st`)**: `fokkerPlanckCDFOp`,
  `fokkerPlanckCDFOp1D`, `fokkerPlanckCDFOp_fin_one_eq`, `fokkerPlanckPDFOp`, `fokkerPlanckPDFOp1D`,
  `deriv_fokkerPlanckCDFOp_eq_fokkerPlanckPDFOp`, `fokkerPlanckPDFOp_eq_zero_of_cdf`,
  `fokkerPlanckPDFOp_zero_drift_eq_zero_of_cdf`.
* **Closed source equations (`lines 185–205`)**: `closedPdfOpQ`, `closedCdfOpQ`,
  `closedPdfOpQ_weak_of_pde`, `jointGradPdfRhs`, `jointGradClosureDiv`,
  `jointGradPdf_weak_of_pde`, `jointGradClosure_weak_of_pde`, `jointGradClosureDiv_eq_zero_of_pde`,
  `closureFlux1D`, `hasDerivAt_closureFlux1D`, `closedJointGradPdfOp1D`.

## Source correspondence & notes

* `SPP_scalar.tex`, lines 177–205 and 359–366.
-/

public section
noncomputable section
namespace Papers.arxiv_2509_05039

open Filter MeasureTheory Set ProbabilityTheory
open scoped Topology ENNReal InnerProductSpace RealInnerProductSpace

private lemma hasDerivAt_inner' {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f g : ℝ → E} {f' g' : E} {t : ℝ} (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ ⟪f s, g s⟫_ℝ) (⟪f t, g'⟫_ℝ + ⟪f', g t⟫_ℝ) t :=
  hf.inner ℝ hg

/-! ### 1. Stochastic Fokker–Planck CDF/PDF operators (`eq:F_eq_st`, `rem:pos_st`) -/

section StochasticFokkerPlanck

/-- Fokker–Planck CDF operator for $du + \nabla_x\cdot g(u)\,dt = \epsilon\Delta_x u\,dt +
\sigma(x)\,dW_t$ (`eq:F_eq_st`, line 180). -/
@[expose] def fokkerPlanckCDFOp {d : ℕ} (g : ℝ → EuclideanSpace ℝ (Fin d))
    (m : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (σ : EuclideanSpace ℝ (Fin d) → ℝ)
    (F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (v : ℝ) : ℝ :=
  deriv (fun s ↦ F s x v) t + ⟪deriv g v, gradient (fun y ↦ F t y v) x⟫_ℝ +
    m t x v * deriv (fun w ↦ F t x w) v - (σ x) ^ 2 / 2 * deriv (deriv (fun w ↦ F t x w)) v

lemma fokkerPlanckCDFOp_def {d : ℕ} (g : ℝ → EuclideanSpace ℝ (Fin d))
    (m : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (σ : EuclideanSpace ℝ (Fin d) → ℝ)
    (F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ) :
    fokkerPlanckCDFOp g m σ F = fun t x v ↦
      deriv (fun s ↦ F s x v) t + ⟪deriv g v, gradient (fun y ↦ F t y v) x⟫_ℝ +
        m t x v * deriv (fun w ↦ F t x w) v - (σ x) ^ 2 / 2 * deriv (deriv (fun w ↦ F t x w)) v :=
  rfl

/-- One-dimensional specialization of `fokkerPlanckCDFOp` (`eq:F_eq_st` for $d = 1$). -/
@[expose] def fokkerPlanckCDFOp1D (g : ℝ → ℝ) (m : ℝ → ℝ → ℝ → ℝ) (σ : ℝ → ℝ)
    (F : ℝ → ℝ → ℝ → ℝ) (t x v : ℝ) : ℝ :=
  deriv (fun s ↦ F s x v) t + deriv g v * deriv (fun y ↦ F t y v) x +
    m t x v * deriv (fun w ↦ F t x w) v - (σ x) ^ 2 / 2 * deriv (deriv (fun w ↦ F t x w)) v

/-- Identification of `fokkerPlanckCDFOp` on `EuclideanSpace ℝ (Fin 1)` with
`fokkerPlanckCDFOp1D`. -/
theorem fokkerPlanckCDFOp_fin_one_eq {g : ℝ → ℝ} {m : ℝ → ℝ → ℝ → ℝ} {σ : ℝ → ℝ}
    {F : ℝ → ℝ → ℝ → ℝ} {g₁ : ℝ → EuclideanSpace ℝ (Fin 1)}
    {m₁ : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ → ℝ} {σ₁ : EuclideanSpace ℝ (Fin 1) → ℝ}
    {F₁ : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ → ℝ} {t x v : ℝ}
    (hg : ∀ w, g₁ w = EuclideanSpace.single 0 (g w)) (hg_diff : DifferentiableAt ℝ g v)
    (hm : m₁ t (EuclideanSpace.single 0 x) v = m t x v)
    (hσ : σ₁ (EuclideanSpace.single 0 x) = σ x)
    (hF_s : ∀ s, F₁ s (EuclideanSpace.single 0 x) v = F s x v)
    (hF_y : ∀ y, F₁ t (EuclideanSpace.single 0 y) v = F t y v)
    (hF_y_diff : DifferentiableAt ℝ (fun y ↦ F₁ t y v) (EuclideanSpace.single 0 x))
    (hF_w : ∀ w, F₁ t (EuclideanSpace.single 0 x) w = F t x w) :
    fokkerPlanckCDFOp g₁ m₁ σ₁ F₁ t (EuclideanSpace.single 0 x) v =
      fokkerPlanckCDFOp1D g m σ F t x v := by
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hsing : ∀ r : ℝ, EuclideanSpace.single (0 : Fin 1) r = r • e := fun r ↦ by
    ext i; simp [e]
  have hdt : deriv (fun s ↦ F₁ s (EuclideanSpace.single 0 x) v) t = deriv (fun s ↦ F s x v) t :=
    congrArg (fun h ↦ deriv h t) (funext hF_s)
  have hdg : deriv g₁ v = deriv g v • e := by
    have hg₁_eq : g₁ = fun w ↦ g w • e := funext fun w ↦ by rw [hg, hsing]
    have hd : HasDerivAt g₁ (deriv g v • e) v := by
      rw [hg₁_eq]; exact hg_diff.hasDerivAt.smul_const e
    exact hd.deriv
  have hdx : ⟪deriv g₁ v, gradient (fun y ↦ F₁ t y v) (EuclideanSpace.single 0 x)⟫_ℝ =
      deriv g v * deriv (fun y ↦ F t y v) x := by
    have hline : HasDerivAt (fun y : ℝ ↦ F₁ t (EuclideanSpace.single 0 y) v)
        (fderiv ℝ (fun y ↦ F₁ t y v) (EuclideanSpace.single 0 x) e) x := by
      have hcurve : HasDerivAt (fun y : ℝ ↦ EuclideanSpace.single (0 : Fin 1) y) e x := by
        have hc_eq : (fun y : ℝ ↦ EuclideanSpace.single (0 : Fin 1) y) = fun y ↦ y • e :=
          funext hsing
        rw [hc_eq]; simpa [id_eq] using (hasDerivAt_id x).smul_const e
      exact hF_y_diff.hasFDerivAt.comp_hasDerivAt x hcurve
    rw [hdg, real_inner_smul_left, real_inner_comm _ e, inner_gradient_left, ← hline.deriv,
      congrArg (fun h ↦ deriv h x) (funext hF_y)]
  have hdw : deriv (fun w ↦ F₁ t (EuclideanSpace.single 0 x) w) v = deriv (fun w ↦ F t x w) v :=
    congrArg (fun h ↦ deriv h v) (funext hF_w)
  have hdw2 : deriv (deriv (fun w ↦ F₁ t (EuclideanSpace.single 0 x) w)) v =
      deriv (deriv (fun w ↦ F t x w)) v :=
    congrArg (fun h ↦ deriv (deriv h) v) (funext hF_w)
  simp only [fokkerPlanckCDFOp, fokkerPlanckCDFOp1D, hdt, hdx, hm, hdw, hσ, hdw2]

/-- Differentiated Fokker–Planck PDF operator (`rem:pos_st`, line 362). -/
@[expose] def fokkerPlanckPDFOp {d : ℕ} (g : ℝ → EuclideanSpace ℝ (Fin d))
    (m : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (σ : EuclideanSpace ℝ (Fin d) → ℝ)
    (f F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (v : ℝ) : ℝ :=
  deriv (fun s ↦ f s x v) t + ⟪deriv g v, gradient (fun y ↦ f t y v) x⟫_ℝ +
    ⟪deriv (deriv g) v, gradient (fun y ↦ F t y v) x⟫_ℝ +
    deriv (fun w ↦ m t x w * f t x w) v - (σ x) ^ 2 / 2 * deriv (deriv (fun w ↦ f t x w)) v

/-- One-dimensional Fokker–Planck PDF operator (`rem:pos_st`, line 362 for $d = 1$). -/
@[expose] def fokkerPlanckPDFOp1D (g : ℝ → ℝ) (m : ℝ → ℝ → ℝ → ℝ) (σ : ℝ → ℝ)
    (f F : ℝ → ℝ → ℝ → ℝ) (t x v : ℝ) : ℝ :=
  deriv (fun s ↦ f s x v) t + deriv g v * deriv (fun y ↦ f t y v) x +
    deriv (deriv g) v * deriv (fun y ↦ F t y v) x +
    deriv (fun w ↦ m t x w * f t x w) v - (σ x) ^ 2 / 2 * deriv (deriv (fun w ↦ f t x w)) v

/-- Exact $v$-differentiation identity linking `eq:F_eq_st` (`line 180`) and `rem:pos_st`
(`line 362`). -/
theorem deriv_fokkerPlanckCDFOp_eq_fokkerPlanckPDFOp {d : ℕ}
    {g : ℝ → EuclideanSpace ℝ (Fin d)} {m : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {σ : EuclideanSpace ℝ (Fin d) → ℝ} {f F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin d)} {v : ℝ}
    (hf_eq : ∀ s y w, deriv (fun u ↦ F s y u) w = f s y w)
    (hF_tv : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ F p.1 x p.2) (t, v))
    (hF_vx : ContDiffAt ℝ 2 (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ F t p.2 p.1) (v, x))
    (hg : ContDiffAt ℝ 2 g v) (hmf_diff : DifferentiableAt ℝ (fun w ↦ m t x w * f t x w) v)
    (hf_v : ContDiffAt ℝ 2 (fun u ↦ f t x u) v) :
    deriv (fun w ↦ fokkerPlanckCDFOp g m σ F t x w) v = fokkerPlanckPDFOp g m σ f F t x v := by
  have ht_swap : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ F q.2 x q.1) (v, t) :=
    hF_tv.comp (v, t) (contDiff_snd.prodMk contDiff_fst).contDiffAt
  have ht_diff : DifferentiableAt ℝ (fun w ↦ deriv (fun s ↦ F s x w) t) v :=
    ht_swap.differentiableAt_deriv_snd
  have hdt_eq : deriv (fun w ↦ deriv (fun s ↦ F s x w) t) v = deriv (fun s ↦ f s x v) t := by
    rw [← deriv_deriv_comm (g := fun p : ℝ × ℝ ↦ F p.1 x p.2) (by simpa using hF_tv)]
    simp_rw [hf_eq _ x v]
  let G : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦ F t p.2 p.1
  have hG_near : ∀ᶠ w in 𝓝 v, DifferentiableAt ℝ G (w, x) :=
    ((continuousAt_id.prodMk continuousAt_const).tendsto.eventually
      ((hF_vx.eventually (by simp)).mono fun _ hp ↦ hp.differentiableAt two_ne_zero))
  have hgrad_ev : (fun w ↦ gradient (fun y ↦ F t y w) x) =ᶠ[𝓝 v]
      fun w ↦
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm (spatialFDeriv G x w) := by
    filter_upwards [hG_near] with w hw
    change (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ (fun y ↦ G (w, y)) x) = _
    rw [fderiv_timeSlice hw]
  have htime_ev : timeFDeriv G v =ᶠ[𝓝 x] fun y ↦ f t y v := by
    filter_upwards [(hF_vx.of_le one_le_two).deriv_parameterCurve_eventuallyEq_timeFDeriv] with y hy
    rw [← hy]; exact hf_eq t y v
  have hgrad_has : HasDerivAt (fun w ↦ gradient (fun y ↦ F t y w) x)
      (gradient (fun y ↦ f t y v) x) v := by
    have hsp := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearMap
      |>.hasFDerivAt.comp_hasDerivAt v (hasDerivAt_spatialFDeriv (by simpa using hF_vx))
    refine (hsp.congr_of_eventuallyEq hgrad_ev).congr_deriv ?_
    change (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ (timeFDeriv G v) x) =
      (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ (fun y ↦ f t y v) x)
    rw [htime_ev.fderiv_eq]
  have hdg_diff : DifferentiableAt ℝ (deriv g) v := by
    rw [show deriv g = fun w ↦ fderiv ℝ g w 1 from funext fun _ ↦ fderiv_apply_one_eq_deriv.symm]
    exact ((hg.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const 1)
  have hflux_has : HasDerivAt (fun w ↦ ⟪deriv g w, gradient (fun y ↦ F t y w) x⟫_ℝ)
      (⟪deriv g v, gradient (fun y ↦ f t y v) x⟫_ℝ +
        ⟪deriv (deriv g) v, gradient (fun y ↦ F t y v) x⟫_ℝ) v :=
    (hasDerivAt_inner' hdg_diff.hasDerivAt hgrad_has).congr_deriv (by ring)
  have hmf_eq : (fun w ↦ m t x w * deriv (fun u ↦ F t x u) w) = fun w ↦ m t x w * f t x w :=
    funext fun w ↦ by rw [hf_eq t x w]
  have hdiff2_eq : (fun w ↦ (σ x) ^ 2 / 2 * deriv (deriv (fun u ↦ F t x u)) w) =
      fun w ↦ (σ x) ^ 2 / 2 * deriv (fun u ↦ f t x u) w :=
    funext fun w ↦ by rw [show deriv (fun u ↦ F t x u) = f t x from funext (hf_eq t x)]
  have hdf_diff : DifferentiableAt ℝ (deriv (fun u ↦ f t x u)) v := by
    rw [show deriv (fun u ↦ f t x u) = fun w ↦ fderiv ℝ (fun u ↦ f t x u) w 1 from
      funext fun _ ↦ fderiv_apply_one_eq_deriv.symm]
    exact ((hf_v.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const 1)
  have hdiff2_has : HasDerivAt (fun w ↦ (σ x) ^ 2 / 2 * deriv (fun u ↦ f t x u) w)
      ((σ x) ^ 2 / 2 * deriv (deriv (fun u ↦ f t x u)) v) v :=
    hdf_diff.hasDerivAt.const_mul _
  have htot := (((ht_diff.hasDerivAt.add hflux_has).add
    (hmf_eq ▸ hmf_diff.hasDerivAt)).sub (hdiff2_eq ▸ hdiff2_has)).deriv
  have hfn : (fun w ↦ fokkerPlanckCDFOp g m σ F t x w) =
      (((fun w ↦ deriv (fun s ↦ F s x w) t) +
        fun w ↦ ⟪deriv g w, gradient (fun y ↦ F t y w) x⟫_ℝ) +
        fun w ↦ m t x w * deriv (fun u ↦ F t x u) w) -
        fun w ↦ (σ x) ^ 2 / 2 * deriv (deriv (fun u ↦ F t x u)) w := rfl
  rw [hfn, htot, hdt_eq, hmf_eq]; simp only [fokkerPlanckPDFOp]; ring

/-- If $F$ solves `eq:F_eq_st` near $v$, then $f = \partial_v F$ solves `fokkerPlanckPDFOp = 0`. -/
theorem fokkerPlanckPDFOp_eq_zero_of_cdf {d : ℕ}
    {g : ℝ → EuclideanSpace ℝ (Fin d)} {m : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {σ : EuclideanSpace ℝ (Fin d) → ℝ} {f F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin d)} {v : ℝ}
    (hF_sol : ∀ᶠ w in 𝓝 v, fokkerPlanckCDFOp g m σ F t x w = 0)
    (hf_eq : ∀ s y w, deriv (fun u ↦ F s y u) w = f s y w)
    (hF_tv : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ F p.1 x p.2) (t, v))
    (hF_vx : ContDiffAt ℝ 2 (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ F t p.2 p.1) (v, x))
    (hg : ContDiffAt ℝ 2 g v) (hmf_diff : DifferentiableAt ℝ (fun w ↦ m t x w * f t x w) v)
    (hf_v : ContDiffAt ℝ 2 (fun u ↦ f t x u) v) :
    fokkerPlanckPDFOp g m σ f F t x v = 0 := by
  have hF_ev : (fun w ↦ fokkerPlanckCDFOp g m σ F t x w) =ᶠ[𝓝 v] 0 := hF_sol
  rw [← deriv_fokkerPlanckCDFOp_eq_fokkerPlanckPDFOp hf_eq hF_tv hF_vx hg hmf_diff hf_v,
    hF_ev.deriv_eq, Pi.zero_def, deriv_const]

/-- Zero-$\epsilon$ limit (`m = 0`, `rem:pos_st`, line 362): $\partial_t f + g'(v)\cdot \nabla_x f +
g''(v)\cdot \nabla_x F - \tfrac{1}{2}\sigma(x)^2 \partial_v^2 f = 0$. -/
theorem fokkerPlanckPDFOp_zero_drift_eq_zero_of_cdf {d : ℕ}
    {g : ℝ → EuclideanSpace ℝ (Fin d)} {σ : EuclideanSpace ℝ (Fin d) → ℝ}
    {f F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin d)} {v : ℝ}
    (hF_sol : ∀ᶠ w in 𝓝 v, fokkerPlanckCDFOp g (fun _ _ _ ↦ 0) σ F t x w = 0)
    (hf_eq : ∀ s y w, deriv (fun u ↦ F s y u) w = f s y w)
    (hF_tv : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ F p.1 x p.2) (t, v))
    (hF_vx : ContDiffAt ℝ 2 (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ F t p.2 p.1) (v, x))
    (hg : ContDiffAt ℝ 2 g v) (hf_v : ContDiffAt ℝ 2 (fun u ↦ f t x u) v) :
    deriv (fun s ↦ f s x v) t + ⟪deriv g v, gradient (fun y ↦ f t y v) x⟫_ℝ +
      ⟪deriv (deriv g) v, gradient (fun y ↦ F t y v) x⟫_ℝ -
      (σ x) ^ 2 / 2 * deriv (deriv (fun w ↦ f t x w)) v = 0 := by
  have h := fokkerPlanckPDFOp_eq_zero_of_cdf hF_sol hf_eq hF_tv hF_vx hg
    (by simp) hf_v
  simpa [fokkerPlanckPDFOp] using h

end StochasticFokkerPlanck

/-! ### 2. Closed source equations for $Q = Q(u)$ and $Q = Q(u, \nabla_x u)$ (`lines 185–205`) -/

section ClosedSourceEquations

/-- Closed single-point PDF operator for $Q = Q(u)$ (`line 189`). -/
@[expose] def closedPdfOpQ {d : ℕ} (g : ℝ → EuclideanSpace ℝ (Fin d)) (Q : ℝ → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (v : ℝ) : ℝ :=
  deriv (fun s ↦ f s x v) t +
    deriv (fun w ↦ ⟪deriv g w, gradient (fun y ↦ ∫ vt in Set.Iic w, f t y vt) x⟫_ℝ) v +
    deriv (fun w ↦ Q w * f t x w) v

/-- Closed single-point CDF operator for $Q = Q(u)$ (`line 190`). -/
@[expose] def closedCdfOpQ {d : ℕ} (g : ℝ → EuclideanSpace ℝ (Fin d)) (Q : ℝ → ℝ)
    (F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (v : ℝ) : ℝ :=
  deriv (fun s ↦ F s x v) t + ⟪deriv g v, gradient (fun y ↦ F t y v) x⟫_ℝ +
    Q v * deriv (fun w ↦ F t x w) v

/-- Weak derivation of the closed $Q(u)$ PDF equation (`line 189`) from
$\partial_t u + \langle g'(u), \nabla_x u \rangle = Q(u)$. -/
theorem closedPdfOpQ_weak_of_pde {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {P : Measure Ω}
    {u u_t : Ω → ℝ} {grad_u : Ω → EuclideanSpace ℝ (Fin d)}
    {g : ℝ → EuclideanSpace ℝ (Fin d)} {Q f : ℝ → ℝ}
    {B_x : ℝ → EuclideanSpace ℝ (Fin d)}
    (hpde : ∀ᵐ ω ∂P, u_t ω + ⟪deriv g (u ω), grad_u ω⟫_ℝ = Q (u ω))
    (hf_law : ∀ ψ : ℝ → ℝ, Continuous ψ → HasCompactSupport ψ →
      ∫ v, ψ v * f v = ∫ ω, ψ (u ω) ∂P)
    (hBx_law : ∀ ψ : ℝ → EuclideanSpace ℝ (Fin d), Continuous ψ → HasCompactSupport ψ →
      ∫ v, ⟪ψ v, B_x v⟫_ℝ = ∫ ω, ⟪ψ (u ω), grad_u ω⟫_ℝ ∂P)
    (hg : ContDiff ℝ 2 g) (hg''_cont : Continuous (deriv (deriv g)))
    (hBx_diff : Differentiable ℝ B_x) (hdBx_cont : Continuous (deriv B_x))
    (hQ_diff : Differentiable ℝ Q) (hQ_cont : Continuous Q) (hdQ_cont : Continuous (deriv Q))
    (hf_diff : Differentiable ℝ f) (hf_cont : Continuous f) (hdf_cont : Continuous (deriv f))
    {φ : ℝ → ℝ} (hφ_cd : ContDiff ℝ 1 φ) (hφ_supp : HasCompactSupport φ)
    (hint_g : Integrable (fun ω ↦ deriv φ (u ω) * ⟪deriv g (u ω), grad_u ω⟫_ℝ) P)
    (hint_Q : Integrable (fun ω ↦ deriv φ (u ω) * Q (u ω)) P) :
    ∫ ω, deriv φ (u ω) * u_t ω ∂P =
      ∫ v, φ v * (deriv (fun w ↦ ⟪deriv g w, B_x w⟫_ℝ) v - deriv (fun w ↦ Q w * f w) v) := by
  have hφ_cont := hφ_cd.continuous; have hφ'_cont := hφ_cd.continuous_deriv_one
  have h1 : ∫ ω, deriv φ (u ω) * u_t ω ∂P = (∫ ω, deriv φ (u ω) * Q (u ω) ∂P) -
      ∫ ω, deriv φ (u ω) * ⟪deriv g (u ω), grad_u ω⟫_ℝ ∂P := by
    have hpt : (fun ω ↦ deriv φ (u ω) * u_t ω) =ᵐ[P] fun ω ↦
        deriv φ (u ω) * Q (u ω) - deriv φ (u ω) * ⟪deriv g (u ω), grad_u ω⟫_ℝ :=
      hpde.mono fun ω hω ↦ by linear_combination deriv φ (u ω) * hω
    rw [integral_congr_ae hpt, integral_sub hint_Q hint_g]
  have hdQf_eq : deriv (fun w ↦ Q w * f w) = fun w ↦ deriv Q w * f w + Q w * deriv f w :=
    funext fun w ↦ ((hQ_diff w).hasDerivAt.mul (hf_diff w).hasDerivAt).deriv
  have hdQf_cont : Continuous (deriv (fun w ↦ Q w * f w)) :=
    hdQf_eq ▸ (hdQ_cont.mul hf_cont).add (hQ_cont.mul hdf_cont)
  have h_Q : ∫ ω, deriv φ (u ω) * Q (u ω) ∂P = - ∫ v, φ v * deriv (fun w ↦ Q w * f w) v := by
    rw [← hf_law (fun v ↦ deriv φ v * Q v) (hφ'_cont.mul hQ_cont) hφ_supp.deriv.mul_right]
    have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable
      (fun v _ ↦ (hφ_cd.differentiable one_ne_zero v).hasDerivAt)
      (fun v _ ↦ (hQ_diff v).hasDerivAt.mul (hf_diff v).hasDerivAt)
      ((hφ_cont.mul ((hdQ_cont.mul hf_cont).add
        (hQ_cont.mul hdf_cont))).integrable_of_hasCompactSupport hφ_supp.mul_right)
      ((hφ'_cont.mul (hQ_cont.mul hf_cont)).integrable_of_hasCompactSupport hφ_supp.deriv.mul_right)
      ((hφ_cont.mul (hQ_cont.mul hf_cont)).integrable_of_hasCompactSupport hφ_supp.mul_right)
    simp_rw [hdQf_eq, Pi.mul_apply, mul_assoc] at hibp ⊢; linarith
  have hg'_cd : ContDiff ℝ 1 (deriv g) :=
    (contDiff_succ_iff_deriv.mp (by simpa only [Nat.cast_one, one_add_one_eq_two] using hg)).2.2
  have hg'_diff := hg'_cd.differentiable one_ne_zero
  have hdGB_eq : deriv (fun w ↦ ⟪deriv g w, B_x w⟫_ℝ) = fun w ↦
      ⟪deriv g w, deriv B_x w⟫_ℝ + ⟪deriv (deriv g) w, B_x w⟫_ℝ := funext fun w ↦
    (hasDerivAt_inner' (hg'_diff w).hasDerivAt (hBx_diff w).hasDerivAt).deriv
  have hdGB_cont : Continuous (deriv (fun w ↦ ⟪deriv g w, B_x w⟫_ℝ)) :=
    hdGB_eq ▸ (hg'_cd.continuous.inner hdBx_cont).add (hg''_cont.inner hBx_diff.continuous)
  have h_g : ∫ ω, deriv φ (u ω) * ⟪deriv g (u ω), grad_u ω⟫_ℝ ∂P =
      - ∫ v, φ v * deriv (fun w ↦ ⟪deriv g w, B_x w⟫_ℝ) v := by
    rw [show (fun ω ↦ deriv φ (u ω) * ⟪deriv g (u ω), grad_u ω⟫_ℝ) =
      fun ω ↦ ⟪(fun v ↦ deriv φ v • deriv g v) (u ω), grad_u ω⟫_ℝ from
        funext fun _ ↦ (real_inner_smul_left _ _ _).symm,
      ← hBx_law (fun v ↦ deriv φ v • deriv g v) (hφ'_cont.smul hg'_cd.continuous)
        hφ_supp.deriv.smul_right]
    simp_rw [real_inner_smul_left]
    have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable
      (fun v _ ↦ (hφ_cd.differentiable one_ne_zero v).hasDerivAt)
      (fun v _ ↦ hasDerivAt_inner' (hg'_diff v).hasDerivAt (hBx_diff v).hasDerivAt)
      ((hφ_cont.mul ((hg'_cd.continuous.inner hdBx_cont).add
        (hg''_cont.inner hBx_diff.continuous))).integrable_of_hasCompactSupport hφ_supp.mul_right)
      ((hφ'_cont.mul (hg'_cd.continuous.inner hBx_diff.continuous)).integrable_of_hasCompactSupport
        hφ_supp.deriv.mul_right)
      ((hφ_cont.mul (hg'_cd.continuous.inner hBx_diff.continuous)).integrable_of_hasCompactSupport
        hφ_supp.mul_right)
    rw [hdGB_eq]
    have hneg := congrArg Neg.neg hibp
    rw [neg_neg] at hneg
    exact hneg.symm
  have hi1 : Integrable (fun v ↦ φ v * deriv (fun w ↦ ⟪deriv g w, B_x w⟫_ℝ) v) volume :=
    (hφ_cont.mul hdGB_cont).integrable_of_hasCompactSupport hφ_supp.mul_right
  have hi2 : Integrable (fun v ↦ φ v * deriv (fun w ↦ Q w * f w) v) volume :=
    (hφ_cont.mul hdQf_cont).integrable_of_hasCompactSupport hφ_supp.mul_right
  rw [h1, h_Q, h_g, show (fun v ↦ φ v * (deriv (fun w ↦ ⟪deriv g w, B_x w⟫_ℝ) v -
    deriv (fun w ↦ Q w * f w) v)) = fun v ↦ φ v * deriv (fun w ↦ ⟪deriv g w, B_x w⟫_ℝ) v -
      φ v * deriv (fun w ↦ Q w * f w) v from funext fun _ ↦ by ring,
    integral_sub hi1 hi2]; ring

/-- Coordinate update on `EuclideanSpace ℝ (Fin d)`. -/
@[expose] def updateEuclidean {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) (j : Fin d) (s : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (Function.update w.ofLp j s)

private lemma updateEuclidean_self {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    updateEuclidean w j (w j) = w := by
  ext i; simp [updateEuclidean]

private lemma updateEuclidean_apply_same {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) (j : Fin d)
    (s : ℝ) : updateEuclidean w j s j = s := by
  simp [updateEuclidean]

private lemma hasDerivAt_updateEuclidean {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) (j : Fin d)
    (s : ℝ) : HasDerivAt (fun r ↦ updateEuclidean w j r) (EuclideanSpace.single j (1 : ℝ)) s := by
  have hfun : (fun r ↦ updateEuclidean w j r) =
      fun r ↦ updateEuclidean w j 0 + r • EuclideanSpace.single j (1 : ℝ) := by
    ext r i
    simp only [updateEuclidean, PiLp.add_apply, PiLp.smul_apply, PiLp.toLp_apply,
      Function.update_apply, smul_eq_mul, PiLp.single_apply]
    split_ifs <;> simp
  rw [hfun]
  refine ((hasDerivAt_const s (updateEuclidean w j 0)).add
    ((hasDerivAt_id s).smul_const (EuclideanSpace.single j (1 : ℝ)))).congr_deriv ?_
  simp [zero_add, one_smul]

private lemma contDiff_euclidCoord {d : ℕ} (j : Fin d) :
    ContDiff ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ p.2 j) := by
  simpa only [Function.comp_def, PiLp.proj_apply] using
    (PiLp.proj (𝕜 := ℝ) (p := 2) (fun _ : Fin d ↦ ℝ) j).contDiff.comp (contDiff_snd (E := ℝ))

private lemma deriv_fst_uncurry_eq {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : ℝ → EuclideanSpace ℝ (Fin d) → E} (hG : ContDiff ℝ 1 (Function.uncurry G))
    (v : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    deriv (fun v' ↦ G v' w) v = fderiv ℝ (Function.uncurry G) (v, w) (1, 0) := by
  have hd : HasDerivAt (fun v' ↦ G v' w) (fderiv ℝ (Function.uncurry G) (v, w) (1, 0)) v := by
    have h := (hG.differentiable one_ne_zero (v, w)).hasFDerivAt.comp_hasDerivAt v
      ((hasDerivAt_id v).prodMk (hasDerivAt_const v w))
    simpa only [Function.comp_def, id_eq, Function.uncurry_apply_pair] using h
  exact hd.deriv

private lemma deriv_updateEuclidean_eq {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {G : ℝ → EuclideanSpace ℝ (Fin d) → E}
    (hG : ContDiff ℝ 1 (Function.uncurry G)) (v : ℝ) (w : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    deriv (fun s ↦ G v (updateEuclidean w j s)) (w j) =
      fderiv ℝ (Function.uncurry G) (v, w) (0, EuclideanSpace.single j (1 : ℝ)) := by
  have hd : HasDerivAt (fun s ↦ G v (updateEuclidean w j s))
      (fderiv ℝ (Function.uncurry G) (v, w) (0, EuclideanSpace.single j (1 : ℝ))) (w j) := by
    have h := (hG.differentiable one_ne_zero (v,
      updateEuclidean w j (w j))).hasFDerivAt.comp_hasDerivAt
      (w j) ((hasDerivAt_const (w j) v).prodMk (hasDerivAt_updateEuclidean w j (w j)))
    simpa only [Function.comp_def, Function.uncurry_apply_pair, updateEuclidean_self] using h
  exact hd.deriv

private lemma continuous_deriv_fst {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : ℝ → EuclideanSpace ℝ (Fin d) → E} (hG : ContDiff ℝ 1 (Function.uncurry G)) :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ deriv (fun v' ↦ G v' p.2) p.1) := by
  rw [show (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ deriv (fun v' ↦ G v' p.2) p.1) =
    fun p ↦ fderiv ℝ (Function.uncurry G) p (1, 0) from funext fun p ↦ deriv_fst_uncurry_eq hG _ _]
  exact (hG.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma continuous_deriv_upd {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : ℝ → EuclideanSpace ℝ (Fin d) → E} (hG : ContDiff ℝ 1 (Function.uncurry G)) (j : Fin d) :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      deriv (fun s ↦ G p.1 (updateEuclidean p.2 j s)) (p.2 j)) := by
  rw [show (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      deriv (fun s ↦ G p.1 (updateEuclidean p.2 j s)) (p.2 j)) =
    fun p ↦ fderiv ℝ (Function.uncurry G) p (0, EuclideanSpace.single j (1 : ℝ)) from
      funext fun p ↦ deriv_updateEuclidean_eq hG _ _ j]
  exact (hG.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma contDiff_deriv_fst {d : ℕ} {G : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : ContDiff ℝ 2 (Function.uncurry G)) :
    ContDiff ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ deriv (fun v' ↦ G v' p.2) p.1) := by
  rw [show (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ deriv (fun v' ↦ G v' p.2) p.1) =
    fun p ↦ fderiv ℝ (Function.uncurry G) p (1, 0) from
      funext fun p ↦ deriv_fst_uncurry_eq (hG.of_le one_le_two) _ _]
  exact (hG.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

private lemma contDiff_gradient_snd {d : ℕ} {G : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : ContDiff ℝ 2 (Function.uncurry G)) :
    ContDiff ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ gradient (G p.1) p.2) := by
  let L : ((ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearMap).comp
      ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d))
        (ℝ × EuclideanSpace ℝ (Fin d)) ℝ).flip
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))))
  have heq : (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ gradient (G p.1) p.2) =
      fun p ↦ L (fderiv ℝ (Function.uncurry G) p) := funext fun p ↦ by
    have hcomp : Function.uncurry G ∘ (fun y : EuclideanSpace ℝ (Fin d) ↦ (p.1, y)) = G p.1 := rfl
    have hg := (((hG.of_le one_le_two).differentiable one_ne_zero p).hasFDerivAt.comp p.2
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)).hasGradientAt.gradient
    rw [hcomp] at hg
    exact hg
  rw [heq]
  exact L.contDiff.comp (hG.fderiv_right (m := 1) (by norm_num))

private lemma hasCompactSupport_deriv_fst {d : ℕ} {F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_cd : ContDiff ℝ 1 (Function.uncurry F)) (hF_supp : HasCompactSupport (Function.uncurry F)) :
    HasCompactSupport (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ deriv (fun v' ↦ F v' p.2) p.1) := by
  rw [show (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ deriv (fun v' ↦ F v' p.2) p.1) =
    fun p ↦ fderiv ℝ (Function.uncurry F) p (1, 0) from
      funext fun p ↦ deriv_fst_uncurry_eq hF_cd _ _]
  exact (hF_supp.fderiv ℝ).comp_left (g := fun L ↦ L (1, 0)) (zero_apply _)

private lemma hasCompactSupport_deriv_upd {d : ℕ} {F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_cd : ContDiff ℝ 1 (Function.uncurry F)) (hF_supp : HasCompactSupport (Function.uncurry F))
    (j : Fin d) :
    HasCompactSupport (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      deriv (fun s ↦ F p.1 (updateEuclidean p.2 j s)) (p.2 j)) := by
  rw [show (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      deriv (fun s ↦ F p.1 (updateEuclidean p.2 j s)) (p.2 j)) =
    fun p ↦ fderiv ℝ (Function.uncurry F) p (0, EuclideanSpace.single j (1 : ℝ)) from
      funext fun p ↦ deriv_updateEuclidean_eq hF_cd _ _ j]
  exact (hF_supp.fderiv ℝ).comp_left (g := fun L ↦ L (0, EuclideanSpace.single j (1 : ℝ)))
    (zero_apply _)

private lemma integrable_uncurry_mul {d : ℕ} {F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hF_cont : Continuous (Function.uncurry F))
    (hF_supp : HasCompactSupport (Function.uncurry F)) (hg_cont : Continuous g) :
    Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ F p.1 p.2 * g p) volume := by
  exact (hF_cont.mul hg_cont).integrable_of_hasCompactSupport (μ := volume) hF_supp.mul_right

private lemma integral_prod_deriv_fst_mul_eq_neg_compact {d : ℕ}
    {F G : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_cd : ContDiff ℝ 1 (Function.uncurry F)) (hF_supp : HasCompactSupport (Function.uncurry F))
    (hG_cont : Continuous (Function.uncurry G))
    (hG_diff : ∀ v w, DifferentiableAt ℝ (fun v' ↦ G v' w) v)
    (hdG_cont : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      deriv (fun v' ↦ G v' p.2) p.1)) :
    ∫ p : ℝ × EuclideanSpace ℝ (Fin d), deriv (fun v' ↦ F v' p.2) p.1 * G p.1 p.2 =
      - ∫ p : ℝ × EuclideanSpace ℝ (Fin d), F p.1 p.2 * deriv (fun v' ↦ G v' p.2) p.1 := by
  let f1 : ℝ × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p ↦ deriv (fun v' ↦ F v' p.2) p.1 * G p.1 p.2
  let f2 : ℝ × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p ↦ F p.1 p.2 * deriv (fun v' ↦ G v' p.2) p.1
  have h1_int : Integrable f1 (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact ((continuous_deriv_fst hF_cd).mul hG_cont).integrable_of_hasCompactSupport
      ((hasCompactSupport_deriv_fst hF_cd hF_supp).mul_right)
  have h2_int : Integrable f2 (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact integrable_uncurry_mul hF_cd.continuous hF_supp hdG_cont
  rw [Measure.volume_eq_prod, integral_prod_symm _ h1_int, integral_prod_symm _ h2_int,
    ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [h1_int.prod_left_ae, h2_int.prod_left_ae] with w hw1 hw2
  obtain ⟨R, hR⟩ := hF_supp.isBounded.subset_closedBall 0
  have hprod_int : Integrable (fun v : ℝ ↦ F v w * G v w) := by
    refine ((hF_cd.continuous.comp (continuous_id'.prodMk continuous_const)).mul
      (hG_cont.comp (continuous_id'.prodMk continuous_const))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ) R)
          fun v hv ↦ ?_)
    have hmem := hR (subset_tsupport (Function.uncurry F) (a := (v, w)) fun h0 ↦ hv (by
      dsimp; rw [show F v w = 0 from h0, zero_mul]))
    have hle : ‖v‖ ≤ ‖(v, w)‖ := le_max_left _ _
    simpa [Metric.mem_closedBall, dist_zero_right] using
      hle.trans (by simpa [Metric.mem_closedBall, dist_zero_right] using hmem)
  have hF_line : ∀ v : ℝ, HasDerivAt (fun v' ↦ F v' w) (deriv (fun v' ↦ F v' w) v) v := fun v ↦ by
    have hd : DifferentiableAt ℝ (fun v' ↦ F v' w) v := by
      have h := (hF_cd.differentiable one_ne_zero (v, w)).comp v
        ((differentiableAt_id (𝕜 := ℝ)).prodMk (differentiableAt_const w))
      simpa only [Function.comp_def, id_eq, Function.uncurry_apply_pair] using h
    exact hd.hasDerivAt
  linarith [integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun v _ ↦ hF_line v) (fun v _ ↦ (hG_diff v w).hasDerivAt) hw2 hw1 hprod_int]

private lemma integral_prod_deriv_upd_mul_eq_neg_compact {d : ℕ} (j : Fin d)
    {F G : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_cd : ContDiff ℝ 1 (Function.uncurry F)) (hF_supp : HasCompactSupport (Function.uncurry F))
    (hG_cont : Continuous (Function.uncurry G))
    (hG_diff : ∀ v w, Differentiable ℝ (fun s ↦ G v (updateEuclidean w j s)))
    (hdG_cont : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      deriv (fun s ↦ G p.1 (updateEuclidean p.2 j s)) (p.2 j))) :
    ∫ p : ℝ × EuclideanSpace ℝ (Fin d),
        deriv (fun s ↦ F p.1 (updateEuclidean p.2 j s)) (p.2 j) * G p.1 p.2 =
      - ∫ p : ℝ × EuclideanSpace ℝ (Fin d),
          F p.1 p.2 * deriv (fun s ↦ G p.1 (updateEuclidean p.2 j s)) (p.2 j) := by
  cases d with
  | zero => exact Fin.elim0 j
  | succ m =>
    let f1 : ℝ × EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
      fun p ↦ deriv (fun s ↦ F p.1 (updateEuclidean p.2 j s)) (p.2 j) * G p.1 p.2
    let f2 : ℝ × EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
      fun p ↦ F p.1 p.2 * deriv (fun s ↦ G p.1 (updateEuclidean p.2 j s)) (p.2 j)
    have h1_int : Integrable f1 (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact ((continuous_deriv_upd hF_cd j).mul hG_cont).integrable_of_hasCompactSupport
        ((hasCompactSupport_deriv_upd hF_cd hF_supp j).mul_right)
    have h2_int : Integrable f2 (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact integrable_uncurry_mul hF_cd.continuous hF_supp hdG_cont
    rw [Measure.volume_eq_prod, integral_prod _ h1_int, integral_prod _ h2_int, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [h1_int.prod_right_ae, h2_int.prod_right_ae] with v hv1 hv2
    let e := (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).symm.trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) j)
    have hmp : MeasurePreserving e volume volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) j).comp
        (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (m + 1)))
    have h1_e : Integrable (fun q : ℝ × (Fin m → ℝ) ↦ f1 (v, e.symm q)) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hv1
    have h2_e : Integrable (fun q : ℝ × (Fin m → ℝ) ↦ f2 (v, e.symm q)) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hv2
    rw [← hmp.symm.integral_comp' (fun w ↦ f1 (v, w)),
      ← hmp.symm.integral_comp' (fun w ↦ f2 (v, w)), Measure.volume_eq_prod,
      integral_prod_symm _ h1_e, integral_prod_symm _ h2_e, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [h1_e.prod_left_ae, h2_e.prod_left_ae] with y hy1 hy2
    let ins : ℝ → EuclideanSpace ℝ (Fin (m + 1)) := fun s ↦ WithLp.toLp 2 (j.insertNth s y)
    have he_symm : ∀ s : ℝ, e.symm (s, y) = ins s := fun s ↦ by
      simp [e, ins, MeasurableEquiv.piFinSuccAbove_symm_apply]
    have hins_upd : ∀ t s : ℝ, updateEuclidean (ins t) j s = ins s := fun t s ↦ by
      ext i; simp [updateEuclidean, ins, Fin.update_insertNth]
    have hins_j : ∀ s : ℝ, ins s j = s := fun s ↦ by simp [ins, Fin.insertNth_apply_same]
    have hF_line : ∀ s : ℝ, HasDerivAt (fun r ↦ F v (ins r))
        (deriv (fun r ↦ F v (updateEuclidean (ins s) j r)) s) s := fun s ↦ by
      rw [show (fun r ↦ F v (ins r)) = fun r ↦ F v (updateEuclidean (ins s) j r) from
        funext fun r ↦ by rw [hins_upd s r]]
      have h := (hF_cd.differentiable one_ne_zero (v, updateEuclidean (ins s) j s)).comp s
        ((differentiableAt_const v).prodMk
          (hasDerivAt_updateEuclidean (ins s) j s).differentiableAt)
      exact (by simpa only [Function.comp_def, Function.uncurry_apply_pair] using h :
        DifferentiableAt ℝ (fun r ↦ F v (updateEuclidean (ins s) j r)) s).hasDerivAt
    have hG_line : ∀ s : ℝ, HasDerivAt (fun r ↦ G v (ins r))
        (deriv (fun r ↦ G v (updateEuclidean (ins s) j r)) s) s := fun s ↦
      (show (fun r ↦ G v (ins r)) = fun r ↦ G v (updateEuclidean (ins s) j r) from
        funext fun r ↦ congrArg (G v) (hins_upd s r).symm) ▸ (hG_diff v (ins s) s).hasDerivAt
    obtain ⟨R, hR⟩ := hF_supp.isBounded.subset_closedBall 0
    have hprod_int : Integrable (fun s : ℝ ↦ F v (ins s) * G v (ins s)) := by
      have hins_cont : Continuous ins := continuous_iff_continuousAt.mpr fun s ↦
        (show ins = fun r ↦ updateEuclidean (ins 0) j r from
          funext fun r ↦ (hins_upd 0 r).symm) ▸
          (hasDerivAt_updateEuclidean (ins 0) j s).continuousAt
      refine ((hF_cd.continuous.comp (continuous_const.prodMk hins_cont)).mul
        (hG_cont.comp (continuous_const.prodMk hins_cont))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ) R)
            fun s hs ↦ ?_)
      have hmem := hR (subset_tsupport (Function.uncurry F) (a := (v, ins s)) fun h0 ↦ hs (by
        dsimp; rw [show F v (ins s) = 0 from h0, zero_mul]))
      have hle : |s| ≤ ‖(v, ins s)‖ := calc
        |s| = ‖ins s j‖ := by rw [hins_j s, Real.norm_eq_abs]
        _ ≤ ‖ins s‖ := PiLp.norm_apply_le (ins s) j
        _ ≤ ‖(v, ins s)‖ := le_max_right _ _
      simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using
        hle.trans (by simpa [Metric.mem_closedBall, dist_zero_right] using hmem)
    have hy1' : Integrable (fun s : ℝ ↦
        deriv (fun r ↦ F v (updateEuclidean (ins s) j r)) s * G v (ins s)) := by
      simpa only [f1, he_symm, hins_j] using hy1
    have hy2' : Integrable (fun s : ℝ ↦
        F v (ins s) * deriv (fun r ↦ G v (updateEuclidean (ins s) j r)) s) := by
      simpa only [f2, he_symm, hins_j] using hy2
    simp only [f1, f2, he_symm, hins_j]
    linarith [integral_mul_deriv_eq_deriv_mul_of_integrable
      (fun s _ ↦ hF_line s) (fun s _ ↦ hG_line s) hy2' hy1' hprod_int]

private lemma eq_zero_of_integral_contDiff_bump_mul_eq_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ]
    {u : E → ℝ} (hu_cont : Continuous u)
    (hu_zero : ∀ φ : E → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → ∫ x, φ x * u x ∂μ = 0)
    (x₀ : E) : u x₀ = 0 := by
  suffices hle : ∀ v : E → ℝ, Continuous v →
      (∀ φ : E → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → ∫ x, φ x * v x ∂μ = 0) → v x₀ ≤ 0 by
    have h1 := hle u hu_cont hu_zero
    have h2 := hle (fun x ↦ -u x) hu_cont.neg fun φ hφ hφc ↦ by
      simp_rw [mul_neg, integral_neg, hu_zero φ hφ hφc, neg_zero]
    linarith
  intro v hv_cont hv_zero; by_contra hgt; rw [not_le] at hgt
  obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.mp hv_cont.continuousAt (v x₀ / 2) (half_pos hgt)
  let b : ContDiffBump x₀ := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hpos_on : ∀ x ∈ Metric.ball x₀ r, 0 < b x * v x := fun x hx ↦
    mul_pos (b.pos_of_mem_ball hx) (by linarith [Real.dist_eq (v x) (v x₀), abs_lt.mp (hball hx)])
  have hnn : 0 ≤ᵐ[μ] fun x ↦ b x * v x := Eventually.of_forall fun x ↦ by
    by_cases hx : x ∈ Metric.ball x₀ r
    · exact (hpos_on x hx).le
    · simp [b.zero_of_le_dist (by simpa [Metric.mem_ball, not_lt] using hx)]
  have hset : 0 < ∫ x in Metric.ball x₀ r, b x * v x ∂μ := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_restrict_of_ae hnn)
      ((b.continuous.mul hv_cont).integrable_of_hasCompactSupport (μ := μ)
        b.hasCompactSupport.mul_right).integrableOn]
    exact lt_of_lt_of_le (Metric.measure_ball_pos μ x₀ hr)
      (measure_mono fun x hx ↦ ⟨(hpos_on x hx).ne', hx⟩)
  have heq : ∫ x in Metric.ball x₀ r, b x * v x ∂μ = ∫ x, b x * v x ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      simp [b.zero_of_le_dist (by simpa [Metric.mem_ball, not_lt] using hx)]
  linarith [hv_zero b b.contDiff b.hasCompactSupport]

/-- Right-hand side of the joint $(u, \nabla_x u)$ PDF equation (`line 199`). -/
@[expose] def jointGradPdfRhs {d : ℕ} (N : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (𝔭 : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (A : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) →
      Fin d → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (v : ℝ) (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  deriv (fun v' ↦ N v' w * 𝔭 t x v' w) v +
    ∑ j : Fin d, deriv (fun s ↦
      deriv (fun v' ↦ N v' (updateEuclidean w j s)) v *
        (updateEuclidean w j s j) * 𝔭 t x v (updateEuclidean w j s)) (w j) +
    ∑ j : Fin d, deriv (fun s ↦
      ⟪gradient (N v) (updateEuclidean w j s), A t x v (updateEuclidean w j s) j⟫_ℝ) (w j)

/-- Closure divergence relation $\nabla_w \cdot \mathcal{A} + \nabla_x \mathfrak{p} +
w \partial_v \mathfrak{p}$ (`line 200`). -/
@[expose] def jointGradClosureDiv {d : ℕ}
    (𝔭 : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (A : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) →
      Fin d → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (v : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (∑ j : Fin d, deriv (fun s ↦ A t x v (updateEuclidean w j s) j) (w j)) +
    gradient (fun y ↦ 𝔭 t y v w) x + deriv (fun v' ↦ 𝔭 t x v' w) v • w

/-- Weak derivation of the joint $(u, \nabla_x u)$ PDF equation (`line 199`) from
$\partial_t u + \mathcal{N}(u, \nabla_x u) = 0$. -/
theorem jointGradPdf_weak_of_pde {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {P : Measure Ω}
    {u u_t : Ω → ℝ} {grad_u grad_ut : Ω → EuclideanSpace ℝ (Fin d)}
    {hess_u : Ω → Fin d → EuclideanSpace ℝ (Fin d)}
    {N : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {𝔭 : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) →
      Fin d → EuclideanSpace ℝ (Fin d)}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hpde_u : ∀ᵐ ω ∂P, u_t ω + N (u ω) (grad_u ω) = 0)
    (hpde_w : ∀ᵐ ω ∂P, ∀ j : Fin d, grad_ut ω j +
      deriv (fun v' ↦ N v' (grad_u ω)) (u ω) * grad_u ω j +
      ⟪gradient (N (u ω)) (grad_u ω), hess_u ω j⟫_ℝ = 0)
    (h𝔭_law : ∀ Ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
      Continuous (Function.uncurry Ψ) → HasCompactSupport (Function.uncurry Ψ) →
      ∫ p : ℝ × EuclideanSpace ℝ (Fin d), Ψ p.1 p.2 * 𝔭 t x p.1 p.2 =
        ∫ ω, Ψ (u ω) (grad_u ω) ∂P)
    (hA_law : ∀ j : Fin d, ∀ Ψ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      Continuous (Function.uncurry Ψ) → HasCompactSupport (Function.uncurry Ψ) →
      ∫ p : ℝ × EuclideanSpace ℝ (Fin d), ⟪Ψ p.1 p.2, A t x p.1 p.2 j⟫_ℝ =
        ∫ ω, ⟪Ψ (u ω) (grad_u ω), hess_u ω j⟫_ℝ ∂P)
    {Φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hΦ_cd : ContDiff ℝ 1 (Function.uncurry Φ))
    (hΦ_supp : HasCompactSupport (Function.uncurry Φ))
    (hN_cd : ContDiff ℝ 2 (Function.uncurry N))
    (h𝔭_cd : ContDiff ℝ 1 (Function.uncurry (𝔭 t x)))
    (hA_cd : ∀ j : Fin d, ContDiff ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ A t x p.1 p.2 j))
    (hint_v : Integrable (fun ω ↦ deriv (fun v' ↦ Φ v' (grad_u ω)) (u ω) * u_t ω) P)
    (hint_w : ∀ j : Fin d, Integrable (fun ω ↦
      deriv (fun s ↦ Φ (u ω) (updateEuclidean (grad_u ω) j s)) (grad_u ω j) * grad_ut ω j) P)
    (hint_w1 : ∀ j : Fin d, Integrable (fun ω ↦
      deriv (fun s ↦ Φ (u ω) (updateEuclidean (grad_u ω) j s)) (grad_u ω j) *
        (deriv (fun v' ↦ N v' (grad_u ω)) (u ω) * grad_u ω j)) P)
    (hint_w2 : ∀ j : Fin d, Integrable (fun ω ↦
      deriv (fun s ↦ Φ (u ω) (updateEuclidean (grad_u ω) j s)) (grad_u ω j) *
        ⟪gradient (N (u ω)) (grad_u ω), hess_u ω j⟫_ℝ) P) :
    ∫ ω, (deriv (fun v' ↦ Φ v' (grad_u ω)) (u ω) * u_t ω +
        ∑ j : Fin d, deriv (fun s ↦ Φ (u ω) (updateEuclidean (grad_u ω) j s)) (grad_u ω j) *
          grad_ut ω j) ∂P =
      ∫ p : ℝ × EuclideanSpace ℝ (Fin d), Φ p.1 p.2 * jointGradPdfRhs N 𝔭 A t x p.1 p.2 := by
  have hN1 := hN_cd.of_le one_le_two
  have hNv_cd := contDiff_deriv_fst hN_cd
  have hgradN_cd := contDiff_gradient_snd hN_cd
  let G1 : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun v w ↦ N v w * 𝔭 t x v w
  have hG1_cd : ContDiff ℝ 1 (Function.uncurry G1) := hN1.mul h𝔭_cd
  let G2 : Fin d → ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun j v w ↦ deriv (fun v' ↦ N v' w) v * w j * 𝔭 t x v w
  have hG2_cd : ∀ j : Fin d, ContDiff ℝ 1 (Function.uncurry (G2 j)) := fun j ↦
    (hNv_cd.mul (contDiff_euclidCoord j)).mul h𝔭_cd
  let G3 : Fin d → ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun j v w ↦ ⟪gradient (N v) w, A t x v w j⟫_ℝ
  have hG3_cd : ∀ j : Fin d, ContDiff ℝ 1 (Function.uncurry (G3 j)) := fun j ↦
    hgradN_cd.inner ℝ (hA_cd j)
  have hu_term : ∫ ω, deriv (fun v' ↦ Φ v' (grad_u ω)) (u ω) * u_t ω ∂P =
      ∫ p : ℝ × EuclideanSpace ℝ (Fin d),
        Φ p.1 p.2 * deriv (fun v' ↦ N v' p.2 * 𝔭 t x v' p.2) p.1 := by
    have hpt : (fun ω ↦ deriv (fun v' ↦ Φ v' (grad_u ω)) (u ω) * u_t ω) =ᵐ[P]
        fun ω ↦ -(deriv (fun v' ↦ Φ v' (grad_u ω)) (u ω) * N (u ω) (grad_u ω)) :=
      hpde_u.mono fun ω hω ↦ by linear_combination deriv (fun v' ↦ Φ v' (grad_u ω)) (u ω) * hω
    rw [integral_congr_ae hpt, integral_neg,
      ← h𝔭_law (fun v w ↦ deriv (fun v' ↦ Φ v' w) v * N v w)
        ((continuous_deriv_fst hΦ_cd).mul hN1.continuous)
        ((hasCompactSupport_deriv_fst hΦ_cd hΦ_supp).mul_right),
      show (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        deriv (fun v' ↦ Φ v' p.2) p.1 * N p.1 p.2 * 𝔭 t x p.1 p.2) =
        fun p ↦ deriv (fun v' ↦ Φ v' p.2) p.1 * G1 p.1 p.2 from funext fun p ↦ by simp [G1,
          mul_assoc],
      integral_prod_deriv_fst_mul_eq_neg_compact hΦ_cd hΦ_supp hG1_cd.continuous
        (fun v w ↦ by
          have h := (hG1_cd.differentiable one_ne_zero (v, w)).comp v
            ((differentiableAt_id (𝕜 := ℝ)).prodMk (differentiableAt_const w))
          simpa only [Function.comp_def, id_eq, Function.uncurry_apply_pair] using h)
        (continuous_deriv_fst hG1_cd), neg_neg]
  have hw_term : ∀ j : Fin d,
      ∫ ω, deriv (fun s ↦ Φ (u ω) (updateEuclidean (grad_u ω) j s)) (grad_u ω j) *
        grad_ut ω j ∂P =
      (∫ p : ℝ × EuclideanSpace ℝ (Fin d), Φ p.1 p.2 * deriv (fun s ↦
        deriv (fun v' ↦ N v' (updateEuclidean p.2 j s)) p.1 *
          (updateEuclidean p.2 j s j) * 𝔭 t x p.1 (updateEuclidean p.2 j s)) (p.2 j)) +
      ∫ p : ℝ × EuclideanSpace ℝ (Fin d), Φ p.1 p.2 * deriv (fun s ↦
        ⟪gradient (N p.1) (updateEuclidean p.2 j s),
          A t x p.1 (updateEuclidean p.2 j s) j⟫_ℝ) (p.2 j) := fun j ↦ by
    have hpt : (fun ω ↦ deriv (fun s ↦ Φ (u ω) (updateEuclidean (grad_u ω) j s)) (grad_u ω j) *
        grad_ut ω j) =ᵐ[P] fun ω ↦
        -(deriv (fun s ↦ Φ (u ω) (updateEuclidean (grad_u ω) j s)) (grad_u ω j) *
            (deriv (fun v' ↦ N v' (grad_u ω)) (u ω) * grad_u ω j) +
          deriv (fun s ↦ Φ (u ω) (updateEuclidean (grad_u ω) j s)) (grad_u ω j) *
            ⟪gradient (N (u ω)) (grad_u ω), hess_u ω j⟫_ℝ) :=
      hpde_w.mono fun ω hω ↦ by
        linear_combination deriv (fun s ↦ Φ (u ω) (updateEuclidean (grad_u ω) j s)) (grad_u ω j) *
          hω j
    have hA_j : ∫ ω, deriv (fun s ↦ Φ (u ω) (updateEuclidean (grad_u ω) j s)) (grad_u ω j) *
        ⟪gradient (N (u ω)) (grad_u ω), hess_u ω j⟫_ℝ ∂P =
        ∫ p : ℝ × EuclideanSpace ℝ (Fin d),
          deriv (fun s ↦ Φ p.1 (updateEuclidean p.2 j s)) (p.2 j) * G3 j p.1 p.2 := by
      rw [integral_congr_ae (Eventually.of_forall fun ω ↦ (real_inner_smul_left _ _ _).symm),
        ← hA_law j (fun v w ↦ deriv (fun s ↦ Φ v (updateEuclidean w j s)) (w j) •
            gradient (N v) w)
          ((continuous_deriv_upd hΦ_cd j).smul hgradN_cd.continuous)
          ((hasCompactSupport_deriv_upd hΦ_cd hΦ_supp j).smul_right)]
      exact integral_congr_ae (Eventually.of_forall fun p ↦ by simp [G3, real_inner_smul_left])
    have h𝔭_j : ∫ ω, deriv (fun s ↦ Φ (u ω) (updateEuclidean (grad_u ω) j s)) (grad_u ω j) *
        (deriv (fun v' ↦ N v' (grad_u ω)) (u ω) * grad_u ω j) ∂P =
        ∫ p : ℝ × EuclideanSpace ℝ (Fin d),
          deriv (fun s ↦ Φ p.1 (updateEuclidean p.2 j s)) (p.2 j) * G2 j p.1 p.2 := by
      rw [← h𝔭_law (fun v w ↦ deriv (fun s ↦ Φ v (updateEuclidean w j s)) (w j) *
          (deriv (fun v' ↦ N v' w) v * w j))
          ((continuous_deriv_upd hΦ_cd j).mul
            (hNv_cd.continuous.mul (contDiff_euclidCoord j).continuous))
          ((hasCompactSupport_deriv_upd hΦ_cd hΦ_supp j).mul_right)]
      exact integral_congr_ae (Eventually.of_forall fun p ↦ by simp [G2, mul_assoc])
    rw [integral_congr_ae hpt, integral_neg, integral_add (hint_w1 j) (hint_w2 j), h𝔭_j, hA_j]
    have hibp2 := integral_prod_deriv_upd_mul_eq_neg_compact j hΦ_cd hΦ_supp (hG2_cd j).continuous
      (fun v w s ↦ by
        have h := ((hG2_cd j).differentiable one_ne_zero (v, updateEuclidean w j s)).comp s
          ((differentiableAt_const v).prodMk (hasDerivAt_updateEuclidean w j s).differentiableAt)
        simpa only [Function.comp_def, Function.uncurry_apply_pair] using h)
      (continuous_deriv_upd (hG2_cd j) j)
    have hibp3 := integral_prod_deriv_upd_mul_eq_neg_compact j hΦ_cd hΦ_supp (hG3_cd j).continuous
      (fun v w s ↦ by
        have h := ((hG3_cd j).differentiable one_ne_zero (v, updateEuclidean w j s)).comp s
          ((differentiableAt_const v).prodMk (hasDerivAt_updateEuclidean w j s).differentiableAt)
        simpa only [Function.comp_def, Function.uncurry_apply_pair] using h)
      (continuous_deriv_upd (hG3_cd j) j)
    simp only [G2, G3, updateEuclidean_apply_same] at hibp2 hibp3 ⊢
    rw [hibp2, hibp3]; ring
  have hi1 : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      Φ p.1 p.2 * deriv (fun v' ↦ N v' p.2 * 𝔭 t x v' p.2) p.1) volume :=
    integrable_uncurry_mul hΦ_cd.continuous hΦ_supp (continuous_deriv_fst hG1_cd)
  have hi2 : ∀ j : Fin d, Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ Φ p.1 p.2 *
      deriv (fun s ↦ deriv (fun v' ↦ N v' (updateEuclidean p.2 j s)) p.1 *
        (updateEuclidean p.2 j s j) * 𝔭 t x p.1 (updateEuclidean p.2 j s)) (p.2 j)) volume :=
    fun j ↦ by
      simpa only [G2, updateEuclidean_apply_same] using
        integrable_uncurry_mul hΦ_cd.continuous hΦ_supp (continuous_deriv_upd (hG2_cd j) j)
  have hi3 : ∀ j : Fin d, Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ Φ p.1 p.2 *
      deriv (fun s ↦ ⟪gradient (N p.1) (updateEuclidean p.2 j s),
        A t x p.1 (updateEuclidean p.2 j s) j⟫_ℝ) (p.2 j)) volume :=
    fun j ↦ integrable_uncurry_mul hΦ_cd.continuous hΦ_supp (continuous_deriv_upd (hG3_cd j) j)
  rw [integral_add hint_v (integrable_finsetSum Finset.univ fun j _ ↦ hint_w j),
    integral_finsetSum Finset.univ fun j _ ↦ hint_w j, hu_term]
  simp_rw [hw_term, Finset.sum_add_distrib, ← integral_finsetSum Finset.univ fun j _ ↦ hi2 j,
    ← integral_finsetSum Finset.univ fun j _ ↦ hi3 j]
  have hi12 : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      Φ p.1 p.2 * deriv (fun v' ↦ N v' p.2 * 𝔭 t x v' p.2) p.1 +
      ∑ j : Fin d, Φ p.1 p.2 * deriv (fun s ↦
        deriv (fun v' ↦ N v' (updateEuclidean p.2 j s)) p.1 *
          (updateEuclidean p.2 j s j) * 𝔭 t x p.1 (updateEuclidean p.2 j s)) (p.2 j)) volume :=
    hi1.add (integrable_finsetSum Finset.univ fun j _ ↦ hi2 j)
  rw [← add_assoc, ← integral_add hi1 (integrable_finsetSum Finset.univ fun j _ ↦ hi2 j),
    ← integral_add hi12 (integrable_finsetSum Finset.univ fun j _ ↦ hi3 j)]
  refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
  simp [jointGradPdfRhs, updateEuclidean_apply_same, mul_add, Finset.mul_sum]

/-- Weak closure relation (`line 200`): $\partial_{x_k} \mathbb{E}[\Phi(u, \nabla_x u)] =
-\int \Phi (\sum_j \partial_{w_j} \mathcal{A}_{jk} + w_k \partial_v \mathfrak{p})$. -/
theorem jointGradClosure_weak_of_pde {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {P : Measure Ω}
    {u : Ω → ℝ} {grad_u : Ω → EuclideanSpace ℝ (Fin d)}
    {hess_u : Ω → Fin d → EuclideanSpace ℝ (Fin d)}
    {𝔭 : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) →
      Fin d → EuclideanSpace ℝ (Fin d)}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin d)} (k : Fin d)
    (h𝔭_law : ∀ Ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
      Continuous (Function.uncurry Ψ) → HasCompactSupport (Function.uncurry Ψ) →
      ∫ p : ℝ × EuclideanSpace ℝ (Fin d), Ψ p.1 p.2 * 𝔭 t x p.1 p.2 =
        ∫ ω, Ψ (u ω) (grad_u ω) ∂P)
    (hA_law : ∀ j : Fin d, ∀ Ψ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      Continuous (Function.uncurry Ψ) → HasCompactSupport (Function.uncurry Ψ) →
      ∫ p : ℝ × EuclideanSpace ℝ (Fin d), ⟪Ψ p.1 p.2, A t x p.1 p.2 j⟫_ℝ =
        ∫ ω, ⟪Ψ (u ω) (grad_u ω), hess_u ω j⟫_ℝ ∂P)
    {Φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hΦ_cd : ContDiff ℝ 1 (Function.uncurry Φ))
    (hΦ_supp : HasCompactSupport (Function.uncurry Φ))
    (h𝔭_cd : ContDiff ℝ 1 (Function.uncurry (𝔭 t x)))
    (hA_cd : ∀ j : Fin d, ContDiff ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ A t x p.1 p.2 j))
    (hint1 : Integrable (fun ω ↦ deriv (fun v' ↦ Φ v' (grad_u ω)) (u ω) * grad_u ω k) P)
    (hint2 : ∀ j : Fin d, Integrable (fun ω ↦
      deriv (fun s ↦ Φ (u ω) (updateEuclidean (grad_u ω) j s)) (grad_u ω j) *
        hess_u ω j k) P) :
    ∫ ω, (deriv (fun v' ↦ Φ v' (grad_u ω)) (u ω) * grad_u ω k +
        ∑ j : Fin d, deriv (fun s ↦ Φ (u ω) (updateEuclidean (grad_u ω) j s)) (grad_u ω j) *
          hess_u ω j k) ∂P =
      - ∫ p : ℝ × EuclideanSpace ℝ (Fin d), Φ p.1 p.2 *
          ((∑ j : Fin d, deriv (fun s ↦ A t x p.1 (updateEuclidean p.2 j s) j) (p.2 j) k) +
            deriv (fun v' ↦ 𝔭 t x v' p.2) p.1 * p.2 k) := by
  let G0 : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun v w ↦ 𝔭 t x v w * w k
  have hG0_cd : ContDiff ℝ 1 (Function.uncurry G0) := h𝔭_cd.mul (contDiff_euclidCoord k)
  have hG0_deriv : ∀ v w, deriv (fun v' ↦ G0 v' w) v = deriv (fun v' ↦ 𝔭 t x v' w) v * w k :=
    fun v w ↦ by
      have hd : DifferentiableAt ℝ (fun v' ↦ 𝔭 t x v' w) v := by
        have h := (h𝔭_cd.differentiable one_ne_zero (v, w)).comp v
          ((differentiableAt_id (𝕜 := ℝ)).prodMk (differentiableAt_const w))
        simpa only [Function.comp_def, id_eq, Function.uncurry_apply_pair] using h
      exact (hd.hasDerivAt.mul_const (w k)).deriv
  have hAk_cd : ∀ j : Fin d,
      ContDiff ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ A t x p.1 p.2 j k) := fun j ↦ by
    simpa only [Function.comp_def, PiLp.proj_apply] using
      (PiLp.proj (𝕜 := ℝ) (p := 2) (fun _ : Fin d ↦ ℝ) k).contDiff.comp (hA_cd j)
  have hAk_deriv : ∀ (j : Fin d) (p : ℝ × EuclideanSpace ℝ (Fin d)),
      deriv (fun s ↦ A t x p.1 (updateEuclidean p.2 j s) j k) (p.2 j) =
        deriv (fun s ↦ A t x p.1 (updateEuclidean p.2 j s) j) (p.2 j) k := fun j p ↦ by
    have hvec : HasDerivAt (fun s ↦ A t x p.1 (updateEuclidean p.2 j s) j)
        (deriv (fun s ↦ A t x p.1 (updateEuclidean p.2 j s) j) (p.2 j)) (p.2 j) := by
      have hd : DifferentiableAt ℝ (fun s ↦ A t x p.1 (updateEuclidean p.2 j s) j) (p.2 j) := by
        have h := ((hA_cd j).differentiable one_ne_zero
          (p.1, updateEuclidean p.2 j (p.2 j))).comp (p.2 j)
            ((differentiableAt_const p.1).prodMk
              (hasDerivAt_updateEuclidean p.2 j (p.2 j)).differentiableAt)
        simpa only [Function.comp_def] using h
      exact hd.hasDerivAt
    exact ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) k).hasFDerivAt.comp_hasDerivAt
      (p.2 j) hvec).deriv
  have h_v : ∫ ω, deriv (fun v' ↦ Φ v' (grad_u ω)) (u ω) * grad_u ω k ∂P =
      - ∫ p : ℝ × EuclideanSpace ℝ (Fin d),
          Φ p.1 p.2 * (deriv (fun v' ↦ 𝔭 t x v' p.2) p.1 * p.2 k) := by
    rw [← h𝔭_law (fun v w ↦ deriv (fun v' ↦ Φ v' w) v * w k)
        ((continuous_deriv_fst hΦ_cd).mul (contDiff_euclidCoord k).continuous)
        ((hasCompactSupport_deriv_fst hΦ_cd hΦ_supp).mul_right),
      show (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        deriv (fun v' ↦ Φ v' p.2) p.1 * p.2 k * 𝔭 t x p.1 p.2) =
        fun p ↦ deriv (fun v' ↦ Φ v' p.2) p.1 * G0 p.1 p.2 from funext fun p ↦ by
          dsimp [G0]; ring,
      integral_prod_deriv_fst_mul_eq_neg_compact hΦ_cd hΦ_supp hG0_cd.continuous
        (fun v w ↦ by
          have h := (hG0_cd.differentiable one_ne_zero (v, w)).comp v
            ((differentiableAt_id (𝕜 := ℝ)).prodMk (differentiableAt_const w))
          simpa only [Function.comp_def, id_eq, Function.uncurry_apply_pair] using h)
        (continuous_deriv_fst hG0_cd)]
    simp_rw [hG0_deriv]
  have h_w : ∀ j : Fin d,
      ∫ ω, deriv (fun s ↦ Φ (u ω) (updateEuclidean (grad_u ω) j s)) (grad_u ω j) *
        hess_u ω j k ∂P =
      - ∫ p : ℝ × EuclideanSpace ℝ (Fin d),
          Φ p.1 p.2 * deriv (fun s ↦ A t x p.1 (updateEuclidean p.2 j s) j) (p.2 j) k := fun j ↦ by
    have hlhs_j : ∫ ω, deriv (fun s ↦ Φ (u ω) (updateEuclidean (grad_u ω) j s)) (grad_u ω j) *
        hess_u ω j k ∂P =
        ∫ ω, ⟪deriv (fun s ↦ Φ (u ω) (updateEuclidean (grad_u ω) j s)) (grad_u ω j) •
          EuclideanSpace.single k (1 : ℝ), hess_u ω j⟫_ℝ ∂P :=
      integral_congr_ae (Eventually.of_forall fun ω ↦ by
        dsimp only; rw [real_inner_smul_left, EuclideanSpace.inner_single_left]; simp)
    have hrhs_j : ∫ p : ℝ × EuclideanSpace ℝ (Fin d),
        deriv (fun s ↦ Φ p.1 (updateEuclidean p.2 j s)) (p.2 j) * A t x p.1 p.2 j k =
        ∫ p : ℝ × EuclideanSpace ℝ (Fin d),
          ⟪deriv (fun s ↦ Φ p.1 (updateEuclidean p.2 j s)) (p.2 j) •
            EuclideanSpace.single k (1 : ℝ), A t x p.1 p.2 j⟫_ℝ :=
      integral_congr_ae (Eventually.of_forall fun p ↦ by
        dsimp only; rw [real_inner_smul_left, EuclideanSpace.inner_single_left]; simp)
    rw [hlhs_j, ← hA_law j (fun v w ↦ deriv (fun s ↦ Φ v (updateEuclidean w j s)) (w j) •
            EuclideanSpace.single k (1 : ℝ))
          ((continuous_deriv_upd hΦ_cd j).smul continuous_const)
          ((hasCompactSupport_deriv_upd hΦ_cd hΦ_supp j).smul_right), ← hrhs_j,
      integral_prod_deriv_upd_mul_eq_neg_compact (G := fun v w ↦ A t x v w j k) j
        hΦ_cd hΦ_supp (hAk_cd j).continuous
        (fun v w s ↦ by
          have h := ((hAk_cd j).differentiable one_ne_zero (v, updateEuclidean w j s)).comp s
            ((differentiableAt_const v).prodMk
              (hasDerivAt_updateEuclidean w j s).differentiableAt)
          simpa only [Function.comp_def] using h)
        (continuous_deriv_upd (G := fun v w ↦ A t x v w j k) (hAk_cd j) j)]
    simp_rw [hAk_deriv]
  have hi_v : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      Φ p.1 p.2 * (deriv (fun v' ↦ 𝔭 t x v' p.2) p.1 * p.2 k)) volume := by
    simpa only [hG0_deriv] using
      integrable_uncurry_mul hΦ_cd.continuous hΦ_supp (continuous_deriv_fst hG0_cd)
  have hi_w : ∀ j : Fin d, Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      Φ p.1 p.2 * deriv (fun s ↦ A t x p.1 (updateEuclidean p.2 j s) j) (p.2 j) k) volume :=
    fun j ↦ by
      simpa only [hAk_deriv] using integrable_uncurry_mul hΦ_cd.continuous hΦ_supp
        (continuous_deriv_upd (G := fun v w ↦ A t x v w j k) (hAk_cd j) j)
  rw [integral_add hint1 (integrable_finsetSum Finset.univ fun j _ ↦ hint2 j),
    integral_finsetSum Finset.univ fun j _ ↦ hint2 j, h_v]
  simp_rw [h_w, Finset.sum_neg_distrib, ← integral_finsetSum Finset.univ fun j _ ↦ hi_w j]
  rw [add_comm (- ∫ p : ℝ × EuclideanSpace ℝ (Fin d), _), ← neg_add,
    ← integral_add (integrable_finsetSum Finset.univ fun j _ ↦ hi_w j) hi_v]
  congr 1; refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
  simp [mul_add, Finset.mul_sum]

/-- Pointwise closure identity `jointGradClosureDiv 𝔭 A t x v w k = 0` (`line 200`) when
$\partial_{x_k} \mathbb{E}[\Phi(u, \nabla_x u)] = \int \Phi \, \partial_{x_k} \mathfrak{p}$. -/
theorem jointGradClosureDiv_eq_zero_of_pde {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {P : Measure Ω}
    {u : Ω → ℝ} {grad_u : Ω → EuclideanSpace ℝ (Fin d)}
    {hess_u : Ω → Fin d → EuclideanSpace ℝ (Fin d)}
    {𝔭 : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) →
      Fin d → EuclideanSpace ℝ (Fin d)}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin d)} (k : Fin d)
    (h𝔭_law : ∀ Ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
      Continuous (Function.uncurry Ψ) → HasCompactSupport (Function.uncurry Ψ) →
      ∫ p : ℝ × EuclideanSpace ℝ (Fin d), Ψ p.1 p.2 * 𝔭 t x p.1 p.2 =
        ∫ ω, Ψ (u ω) (grad_u ω) ∂P)
    (hA_law : ∀ j : Fin d, ∀ Ψ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      Continuous (Function.uncurry Ψ) → HasCompactSupport (Function.uncurry Ψ) →
      ∫ p : ℝ × EuclideanSpace ℝ (Fin d), ⟪Ψ p.1 p.2, A t x p.1 p.2 j⟫_ℝ =
        ∫ ω, ⟪Ψ (u ω) (grad_u ω), hess_u ω j⟫_ℝ ∂P)
    (h𝔭_cd : ContDiff ℝ 1 (Function.uncurry (𝔭 t x)))
    (hA_cd : ∀ j : Fin d, ContDiff ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ A t x p.1 p.2 j))
    (h𝔭_x_cont : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      gradient (fun y ↦ 𝔭 t y p.1 p.2) x k))
    (hdx_law : ∀ Φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ 1 (Function.uncurry Φ) → HasCompactSupport (Function.uncurry Φ) →
      ∫ p : ℝ × EuclideanSpace ℝ (Fin d), Φ p.1 p.2 * gradient (fun y ↦ 𝔭 t y p.1 p.2) x k =
        ∫ ω, (deriv (fun v' ↦ Φ v' (grad_u ω)) (u ω) * grad_u ω k +
          ∑ j : Fin d, deriv (fun s ↦ Φ (u ω) (updateEuclidean (grad_u ω) j s)) (grad_u ω j) *
            hess_u ω j k) ∂P)
    (hint1 : ∀ Φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ 1 (Function.uncurry Φ) → HasCompactSupport (Function.uncurry Φ) →
      Integrable (fun ω ↦ deriv (fun v' ↦ Φ v' (grad_u ω)) (u ω) * grad_u ω k) P)
    (hint2 : ∀ Φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ 1 (Function.uncurry Φ) → HasCompactSupport (Function.uncurry Φ) →
      ∀ j : Fin d, Integrable (fun ω ↦
        deriv (fun s ↦ Φ (u ω) (updateEuclidean (grad_u ω) j s)) (grad_u ω j) *
          hess_u ω j k) P)
    (v : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    jointGradClosureDiv 𝔭 A t x v w k = 0 := by
  have hA_cont : ∀ j : Fin d, Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      deriv (fun s ↦ A t x p.1 (updateEuclidean p.2 j s) j) (p.2 j) k) := fun j ↦ by
    simpa only [Function.comp_def, PiLp.proj_apply] using
      (PiLp.proj (𝕜 := ℝ) (p := 2) (fun _ : Fin d ↦ ℝ) k).continuous.comp
        (continuous_deriv_upd (G := fun v w ↦ A t x v w j) (hA_cd j) j)
  have hsum_cont : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      (∑ j : Fin d, deriv (fun s ↦ A t x p.1 (updateEuclidean p.2 j s) j) (p.2 j) k) +
        deriv (fun v' ↦ 𝔭 t x v' p.2) p.1 * p.2 k) :=
    (continuous_finsetSum Finset.univ fun j _ ↦ hA_cont j).add
      ((continuous_deriv_fst h𝔭_cd).mul (contDiff_euclidCoord k).continuous)
  have hcont_div : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      jointGradClosureDiv 𝔭 A t x p.1 p.2 k) := by
    rw [show (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ jointGradClosureDiv 𝔭 A t x p.1 p.2 k) =
      fun p ↦ (∑ j : Fin d, deriv (fun s ↦ A t x p.1 (updateEuclidean p.2 j s) j) (p.2 j) k) +
        gradient (fun y ↦ 𝔭 t y p.1 p.2) x k + deriv (fun v' ↦ 𝔭 t x v' p.2) p.1 * p.2 k from
      funext fun p ↦ by simp [jointGradClosureDiv, PiLp.add_apply, Finset.sum_apply]]
    exact ((continuous_finsetSum Finset.univ fun j _ ↦ hA_cont j).add h𝔭_x_cont).add
      ((continuous_deriv_fst h𝔭_cd).mul (contDiff_euclidCoord k).continuous)
  refine eq_zero_of_integral_contDiff_bump_mul_eq_zero volume hcont_div (fun φ hφ_cd hφ_supp ↦ ?_)
    (v, w)
  let Φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := Function.curry φ
  have hdx := (hdx_law Φ hφ_cd hφ_supp).trans
    (jointGradClosure_weak_of_pde k h𝔭_law hA_law hφ_cd hφ_supp h𝔭_cd hA_cd
      (hint1 Φ hφ_cd hφ_supp) (hint2 Φ hφ_cd hφ_supp))
  have hzero : ∫ p : ℝ × EuclideanSpace ℝ (Fin d),
      φ p * ((∑ j : Fin d, deriv (fun s ↦ A t x p.1 (updateEuclidean p.2 j s) j) (p.2 j) k) +
        deriv (fun v' ↦ 𝔭 t x v' p.2) p.1 * p.2 k) +
      φ p * gradient (fun y ↦ 𝔭 t y p.1 p.2) x k = 0 := by
    have hiA : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        φ p * ((∑ j : Fin d, deriv (fun s ↦ A t x p.1 (updateEuclidean p.2 j s) j) (p.2 j) k) +
          deriv (fun v' ↦ 𝔭 t x v' p.2) p.1 * p.2 k)) volume :=
      (hφ_cd.continuous.mul hsum_cont).integrable_of_hasCompactSupport (μ := volume)
        hφ_supp.mul_right
    have hiB : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        φ p * gradient (fun y ↦ 𝔭 t y p.1 p.2) x k) volume :=
      (hφ_cd.continuous.mul h𝔭_x_cont).integrable_of_hasCompactSupport (μ := volume)
        hφ_supp.mul_right
    rw [integral_add hiA hiB,
      show (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ φ p * gradient (fun y ↦ 𝔭 t y p.1 p.2) x k) =
        fun p ↦ Φ p.1 p.2 * gradient (fun y ↦ 𝔭 t y p.1 p.2) x k from rfl, hdx]
    simp only [Φ, Function.curry_apply]; ring
  rw [← hzero]
  refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
  simp [jointGradClosureDiv, PiLp.add_apply, Finset.sum_apply]; ring

private noncomputable def gaussJointDensity (v : ℝ) (w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  gaussianPDFReal 0 1 v * ∏ i : Fin 2, gaussianPDFReal 0 1 (w i)

private lemma contDiff_gaussJointDensity :
    ContDiff ℝ 1 (Function.uncurry gaussJointDensity) := by
  have h1 : ContDiff ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ gaussianPDFReal 0 1 p.1) :=
    (TauCeti.Probability.contDiff_gaussianPDFReal 0 1 (n := 1)).comp
      (contDiff_fst (E := ℝ) (F := EuclideanSpace ℝ (Fin 2)))
  have h2 : ∀ i : Fin 2, ContDiff ℝ 1
      (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ gaussianPDFReal 0 1 (p.2 i)) := fun i ↦
    (TauCeti.Probability.contDiff_gaussianPDFReal 0 1 (n := 1)).comp (contDiff_euclidCoord i)
  rw [show (Function.uncurry gaussJointDensity) = fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
    gaussianPDFReal 0 1 p.1 * (gaussianPDFReal 0 1 (p.2 0) * gaussianPDFReal 0 1 (p.2 1)) from
    funext fun p ↦ by dsimp [Function.uncurry, gaussJointDensity]; rw [Fin.prod_univ_two]]
  exact h1.mul ((h2 0).mul (h2 1))

private lemma isProbabilityMeasure_gaussJoint :
    IsProbabilityMeasure (volume.withDensity (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      ENNReal.ofReal (gaussJointDensity p.1 p.2))) := by
  have hnn : 0 ≤ᵐ[volume] fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ gaussJointDensity p.1 p.2 :=
    Eventually.of_forall fun p ↦ mul_nonneg (gaussianPDFReal_nonneg 0 1 p.1)
      (Finset.prod_nonneg fun i _ ↦ gaussianPDFReal_nonneg 0 1 (p.2 i))
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
  have hw_int : Integrable (fun w : EuclideanSpace ℝ (Fin 2) ↦
      ∏ i : Fin 2, gaussianPDFReal 0 1 (w i)) volume := by
    rw [← hmp.symm.integrable_comp_emb (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurableEmbedding]
    exact Integrable.fintype_prod fun _ ↦ integrable_gaussianPDFReal 0 1
  have hint : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ gaussJointDensity p.1 p.2)
      volume := by
    rw [Measure.volume_eq_prod]; exact (integrable_gaussianPDFReal 0 1).mul_prod hw_int
  have htot : ∫ p : ℝ × EuclideanSpace ℝ (Fin 2), gaussJointDensity p.1 p.2 = 1 := by
    simp_rw [gaussJointDensity]
    rw [Measure.volume_eq_prod, integral_prod_mul (gaussianPDFReal 0 1)
        (fun w : EuclideanSpace ℝ (Fin 2) ↦ ∏ i : Fin 2, gaussianPDFReal 0 1 (w i)),
      integral_gaussianPDFReal_eq_one 0 one_ne_zero, one_mul,
      ← hmp.symm.integral_comp' (fun w : EuclideanSpace ℝ (Fin 2) ↦
        ∏ i : Fin 2, gaussianPDFReal 0 1 (w i))]
    exact (integral_fintype_prod_volume_eq_pow (gaussianPDFReal 0 1) (ι := Fin 2)).trans
      (by rw [integral_gaussianPDFReal_eq_one 0 one_ne_zero, one_pow])
  exact ⟨by rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint hnn, htot, ENNReal.ofReal_one]⟩

-- Non-vacuity check (`d = 2` smooth Gaussian field with nonlinear $N$ and nonzero $A$,
-- $\mathfrak{p}$)
-- for `jointGradPdf_weak_of_pde`, `jointGradClosure_weak_of_pde`, and
-- `jointGradClosureDiv_eq_zero_of_pde`.
example (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (k : Fin 2) :
    let P : Measure (ℝ × EuclideanSpace ℝ (Fin 2)) :=
      volume.withDensity (fun p ↦ ENNReal.ofReal (gaussJointDensity p.1 p.2))
    let u : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ := Prod.fst
    let grad_u : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := Prod.snd
    let hess_u : ℝ × EuclideanSpace ℝ (Fin 2) → Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      fun ω j ↦ ω.1 • EuclideanSpace.single j (1 : ℝ)
    let N : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun v w ↦ v + ‖w‖ ^ 2
    let u_t : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ := fun ω ↦ -N (u ω) (grad_u ω)
    let grad_ut : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun ω ↦ WithLp.toLp 2 fun j ↦ -(grad_u ω j + 2 * ω.1 * grad_u ω j)
    let A : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) →
        Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      fun _ _ v w j ↦ (v * gaussJointDensity v w) • EuclideanSpace.single j (1 : ℝ)
    let 𝔭 : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun _ y v w ↦ gaussJointDensity v w +
        ∑ i : Fin 2, (y i - x i) *
          (-((∑ j : Fin 2, deriv (fun s ↦ A t x v (updateEuclidean w j s) j) (w j) i) +
            deriv (fun v' ↦ gaussJointDensity v' w) v * w i))
    let b : ContDiffBump (0 : ℝ × EuclideanSpace ℝ (Fin 2)) := ⟨1, 2, zero_lt_one, one_lt_two⟩
    let Φ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := Function.curry b
    IsProbabilityMeasure P ∧ Φ 0 0 = 1 ∧ N 1 (!₂[1, 0]) = 2 ∧
      (∫ ω, (deriv (fun v' ↦ Φ v' (grad_u ω)) (u ω) * u_t ω +
          ∑ j : Fin 2, deriv (fun s ↦ Φ (u ω) (updateEuclidean (grad_u ω) j s)) (grad_u ω j) *
            grad_ut ω j) ∂P =
        ∫ p : ℝ × EuclideanSpace ℝ (Fin 2), Φ p.1 p.2 * jointGradPdfRhs N 𝔭 A t x p.1 p.2) ∧
      (∫ ω, (deriv (fun v' ↦ Φ v' (grad_u ω)) (u ω) * grad_u ω k +
          ∑ j : Fin 2, deriv (fun s ↦ Φ (u ω) (updateEuclidean (grad_u ω) j s)) (grad_u ω j) *
            hess_u ω j k) ∂P =
        - ∫ p : ℝ × EuclideanSpace ℝ (Fin 2), Φ p.1 p.2 *
            ((∑ j : Fin 2, deriv (fun s ↦ A t x p.1 (updateEuclidean p.2 j s) j) (p.2 j) k) +
              deriv (fun v' ↦ 𝔭 t x v' p.2) p.1 * p.2 k)) ∧
      (∀ v w, jointGradClosureDiv 𝔭 A t x v w k = 0) := by
  intro P u grad_u hess_u N u_t grad_ut A 𝔭 b Φ
  have hP : IsProbabilityMeasure P := isProbabilityMeasure_gaussJoint
  have h𝔭_meas : AEMeasurable (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ gaussJointDensity p.1 p.2)
      volume := contDiff_gaussJointDensity.continuous.measurable.aemeasurable
  have h𝔭_nn : 0 ≤ᵐ[volume] fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ gaussJointDensity p.1 p.2 :=
    Eventually.of_forall fun p ↦ mul_nonneg (gaussianPDFReal_nonneg 0 1 p.1)
      (Finset.prod_nonneg fun i _ ↦ gaussianPDFReal_nonneg 0 1 (p.2 i))
  have h𝔭_at_x : ∀ v w, 𝔭 t x v w = gaussJointDensity v w := fun v w ↦ by simp [𝔭]
  have h𝔭_law : ∀ Ψ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ,
      Continuous (Function.uncurry Ψ) → HasCompactSupport (Function.uncurry Ψ) →
      ∫ p : ℝ × EuclideanSpace ℝ (Fin 2), Ψ p.1 p.2 * 𝔭 t x p.1 p.2 =
        ∫ ω, Ψ (u ω) (grad_u ω) ∂P := fun Ψ _ _ ↦ by
    rw [TauCeti.Probability.integral_withDensity_ofReal h𝔭_meas h𝔭_nn]
    exact integral_congr_ae (Eventually.of_forall fun p ↦ by
      simp [u, grad_u, h𝔭_at_x, smul_eq_mul, mul_comm])
  have hA_law : ∀ j : Fin 2, ∀ Ψ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      Continuous (Function.uncurry Ψ) → HasCompactSupport (Function.uncurry Ψ) →
      ∫ p : ℝ × EuclideanSpace ℝ (Fin 2), ⟪Ψ p.1 p.2, A t x p.1 p.2 j⟫_ℝ =
        ∫ ω, ⟪Ψ (u ω) (grad_u ω), hess_u ω j⟫_ℝ ∂P := fun j Ψ _ _ ↦ by
    rw [TauCeti.Probability.integral_withDensity_ofReal h𝔭_meas h𝔭_nn]
    exact integral_congr_ae (Eventually.of_forall fun p ↦ by
      simp only [A, u, grad_u, hess_u, smul_eq_mul, real_inner_smul_right]; ring)
  have hN_cd : ContDiff ℝ 2 (Function.uncurry N) := contDiff_fst.add (contDiff_snd.norm_sq ℝ)
  have h𝔭_cd : ContDiff ℝ 1 (Function.uncurry (𝔭 t x)) :=
    (funext fun p ↦ h𝔭_at_x p.1 p.2 :
      Function.uncurry (𝔭 t x) = Function.uncurry gaussJointDensity) ▸ contDiff_gaussJointDensity
  have hA_cd : ∀ j : Fin 2, ContDiff ℝ 1
      (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ A t x p.1 p.2 j) := fun j ↦
    (contDiff_fst.mul contDiff_gaussJointDensity).smul contDiff_const
  have hNv : ∀ v w, deriv (fun v' ↦ N v' w) v = 1 := fun v w ↦
    ((hasDerivAt_id v).add_const (‖w‖ ^ 2)).deriv
  have hgradN : ∀ v w, gradient (N v) w = (2 : ℝ) • w := fun v w ↦ by
    have h := ((hasStrictFDerivAt_norm_sq w).hasFDerivAt.const_add v).hasGradientAt
    rw [show (fun x ↦ v + ‖x‖ ^ 2) = N v from rfl] at h
    rw [h.gradient]
    exact ext_inner_right ℝ fun z ↦ by
      rw [InnerProductSpace.toDual_symm_apply, two_smul, two_smul, add_apply, inner_add_left]; rfl
  have hpde_u : ∀ᵐ ω ∂P, u_t ω + N (u ω) (grad_u ω) = 0 :=
    Eventually.of_forall fun ω ↦ by simp [u_t]
  have hpde_w : ∀ᵐ ω ∂P, ∀ j : Fin 2, grad_ut ω j +
      deriv (fun v' ↦ N v' (grad_u ω)) (u ω) * grad_u ω j +
      ⟪gradient (N (u ω)) (grad_u ω), hess_u ω j⟫_ℝ = 0 :=
    Eventually.of_forall fun ω j ↦ by
      rw [hNv, hgradN, real_inner_smul_left, real_inner_smul_right,
        EuclideanSpace.inner_single_right]; simp [grad_ut, grad_u]; ring
  have hint1 : ∀ Φ' : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ,
      ContDiff ℝ 1 (Function.uncurry Φ') → HasCompactSupport (Function.uncurry Φ') →
      Integrable (fun ω ↦ deriv (fun v' ↦ Φ' v' (grad_u ω)) (u ω) * grad_u ω k) P :=
    fun Φ' hΦ' hΦ's ↦ ((continuous_deriv_fst hΦ').mul
      (contDiff_euclidCoord k).continuous).integrable_of_hasCompactSupport
        (hasCompactSupport_deriv_fst hΦ' hΦ's).mul_right
  have hint2 : ∀ Φ' : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ,
      ContDiff ℝ 1 (Function.uncurry Φ') → HasCompactSupport (Function.uncurry Φ') →
      ∀ j : Fin 2, Integrable (fun ω ↦
        deriv (fun s ↦ Φ' (u ω) (updateEuclidean (grad_u ω) j s)) (grad_u ω j) *
          hess_u ω j k) P := fun Φ' hΦ' hΦ's j ↦
    ((continuous_deriv_upd hΦ' j).mul
      (continuous_fst.mul continuous_const)).integrable_of_hasCompactSupport
      (hasCompactSupport_deriv_upd hΦ' hΦ's j).mul_right
  have hΦ_cd : ContDiff ℝ 1 (Function.uncurry Φ) := b.contDiff
  have hΦ_supp : HasCompactSupport (Function.uncurry Φ) := b.hasCompactSupport
  have hint_v : Integrable (fun ω ↦ deriv (fun v' ↦ Φ v' (grad_u ω)) (u ω) * u_t ω) P :=
    (((continuous_deriv_fst hΦ_cd).mul
      (hN_cd.of_le one_le_two).continuous.neg).integrable_of_hasCompactSupport (μ := P)
      (hasCompactSupport_deriv_fst hΦ_cd hΦ_supp).mul_right).congr
      (Eventually.of_forall fun ω ↦ by dsimp [u_t, u, grad_u, Function.uncurry])
  have hint_w : ∀ j : Fin 2, Integrable (fun ω ↦
      deriv (fun s ↦ Φ (u ω) (updateEuclidean (grad_u ω) j s)) (grad_u ω j) * grad_ut ω j) P :=
    fun j ↦ (((continuous_deriv_upd hΦ_cd j).mul (((contDiff_euclidCoord j).continuous.add
      (((continuous_const (y := (2 : ℝ))).mul continuous_fst).mul
        (contDiff_euclidCoord j).continuous)).neg)).integrable_of_hasCompactSupport (μ := P)
      (hasCompactSupport_deriv_upd hΦ_cd hΦ_supp j).mul_right).congr
      (Eventually.of_forall fun ω ↦ by dsimp [grad_ut, u, grad_u])
  have hint_w1 : ∀ j : Fin 2, Integrable (fun ω ↦
      deriv (fun s ↦ Φ (u ω) (updateEuclidean (grad_u ω) j s)) (grad_u ω j) *
        (deriv (fun v' ↦ N v' (grad_u ω)) (u ω) * grad_u ω j)) P := fun j ↦
    (((continuous_deriv_upd hΦ_cd j).mul
      ((continuous_const (y := (1 : ℝ))).mul
        (contDiff_euclidCoord j).continuous)).integrable_of_hasCompactSupport
      (μ := P) (hasCompactSupport_deriv_upd hΦ_cd hΦ_supp j).mul_right).congr
      (Eventually.of_forall fun ω ↦ by simp [hNv, u, grad_u])
  have hint_w2 : ∀ j : Fin 2, Integrable (fun ω ↦
      deriv (fun s ↦ Φ (u ω) (updateEuclidean (grad_u ω) j s)) (grad_u ω j) *
        ⟪gradient (N (u ω)) (grad_u ω), hess_u ω j⟫_ℝ) P := fun j ↦
    (((continuous_deriv_upd hΦ_cd j).mul
      (continuous_inner.comp ((contDiff_gradient_snd hN_cd).continuous.prodMk
        (continuous_fst.smul (continuous_const (y := EuclideanSpace.single j (1 : ℝ))))))
        ).integrable_of_hasCompactSupport (μ := P)
      (hasCompactSupport_deriv_upd hΦ_cd hΦ_supp j).mul_right).congr
      (Eventually.of_forall fun ω ↦ by simp [u, grad_u, hess_u])
  have hjoint := jointGradPdf_weak_of_pde hpde_u hpde_w h𝔭_law hA_law hΦ_cd hΦ_supp hN_cd h𝔭_cd
    hA_cd hint_v hint_w hint_w1 hint_w2
  have hgrad_x : ∀ v w, gradient (fun y ↦ 𝔭 t y v w) x = WithLp.toLp 2 fun i ↦
      -((∑ j : Fin 2, deriv (fun s ↦ A t x v (updateEuclidean w j s) j) (w j) i) +
        deriv (fun v' ↦ gaussJointDensity v' w) v * w i) := fun v w ↦ by
    let dvec : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i ↦
      -((∑ j : Fin 2, deriv (fun s ↦ A t x v (updateEuclidean w j s) j) (w j) i) +
        deriv (fun v' ↦ gaussJointDensity v' w) v * w i)
    rw [show (fun y ↦ 𝔭 t y v w) = fun y ↦ gaussJointDensity v w + ⟪dvec, y - x⟫_ℝ from
      funext fun y ↦ by
        simp only [𝔭, PiLp.inner_apply, PiLp.sub_apply, dvec, RCLike.inner_apply, conj_trivial]]
    have hlin := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) dvec).hasFDerivAt.comp x
      ((hasFDerivAt_id x).sub_const x)
    have hlin' : HasFDerivAt (fun y ↦ gaussJointDensity v w + ⟪dvec, y - x⟫_ℝ)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) dvec) x :=
      (hlin.const_add (gaussJointDensity v w)).congr_fderiv (by ext z; simp)
    simpa only [LinearIsometryEquiv.symm_apply_apply] using hlin'.hasGradientAt.gradient
  have h𝔭_x_cont : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      gradient (fun y ↦ 𝔭 t y p.1 p.2) x k) := by
    rw [show (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ gradient (fun y ↦ 𝔭 t y p.1 p.2) x k) =
      fun p ↦ -((∑ j : Fin 2, deriv (fun s ↦ A t x p.1 (updateEuclidean p.2 j s) j) (p.2 j) k) +
        deriv (fun v' ↦ 𝔭 t x v' p.2) p.1 * p.2 k) from
      funext fun p ↦ by rw [hgrad_x]; simp [h𝔭_at_x]]
    exact ((continuous_finsetSum Finset.univ fun j _ ↦ by
      simpa only [Function.comp_def, PiLp.proj_apply] using
        (PiLp.proj (𝕜 := ℝ) (p := 2) (fun _ : Fin 2 ↦ ℝ) k).continuous.comp
          (continuous_deriv_upd (G := fun v w ↦ A t x v w j) (hA_cd j) j)).add
      ((continuous_deriv_fst h𝔭_cd).mul (contDiff_euclidCoord k).continuous)).neg
  have hdx_law : ∀ Φ' : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ,
      ContDiff ℝ 1 (Function.uncurry Φ') → HasCompactSupport (Function.uncurry Φ') →
      ∫ p : ℝ × EuclideanSpace ℝ (Fin 2), Φ' p.1 p.2 * gradient (fun y ↦ 𝔭 t y p.1 p.2) x k =
        ∫ ω, (deriv (fun v' ↦ Φ' v' (grad_u ω)) (u ω) * grad_u ω k +
          ∑ j : Fin 2, deriv (fun s ↦ Φ' (u ω) (updateEuclidean (grad_u ω) j s)) (grad_u ω j) *
            hess_u ω j k) ∂P := fun Φ' hΦ' hΦ's ↦ by
    rw [jointGradClosure_weak_of_pde k h𝔭_law hA_law hΦ' hΦ's h𝔭_cd hA_cd
      (hint1 Φ' hΦ' hΦ's) (hint2 Φ' hΦ' hΦ's), ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    dsimp only
    rw [hgrad_x]
    have hdeq : deriv (fun v' ↦ gaussJointDensity v' p.2) p.1 =
        deriv (fun v' ↦ 𝔭 t x v' p.2) p.1 := congrArg (deriv · p.1) (funext (h𝔭_at_x · p.2)).symm
    simp [hdeq]; ring
  refine ⟨hP, b.one_of_mem_closedBall (by simp [b]), ?_, hjoint,
    jointGradClosure_weak_of_pde k h𝔭_law hA_law hΦ_cd hΦ_supp h𝔭_cd hA_cd
      (hint1 Φ hΦ_cd hΦ_supp) (hint2 Φ hΦ_cd hΦ_supp),
    fun v w ↦ jointGradClosureDiv_eq_zero_of_pde k h𝔭_law hA_law h𝔭_cd hA_cd h𝔭_x_cont
      hdx_law hint1 hint2 v w⟩
  simp only [N, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]; norm_num

/-- One-dimensional closed flux $\mathcal{A}(t, x, v, w) = -\int_{-\infty}^w
(\partial_x \mathfrak{p}(t, x, v, \tilde{w}) +
\tilde{w}\partial_v \mathfrak{p}(t, x, v, \tilde{w}))\,d\tilde{w}$ (`line 204`). -/
@[expose] def closureFlux1D (𝔭 : ℝ → ℝ → ℝ → ℝ → ℝ) (t x v w : ℝ) : ℝ :=
  - ∫ ws in Set.Iic w, (deriv (fun y ↦ 𝔭 t y v ws) x + ws * deriv (fun v' ↦ 𝔭 t x v' ws) v)

/-- Differentiation identity $\partial_w \mathcal{A} = -\partial_x \mathfrak{p} -
w \partial_v \mathfrak{p}$ (`line 204`). -/
theorem hasDerivAt_closureFlux1D {𝔭 : ℝ → ℝ → ℝ → ℝ → ℝ} {t x v w : ℝ}
    (hint : IntegrableOn (fun ws ↦ deriv (fun y ↦ 𝔭 t y v ws) x +
      ws * deriv (fun v' ↦ 𝔭 t x v' ws) v) (Set.Iic (w + 1)))
    (hcont : ContinuousAt (fun ws ↦ deriv (fun y ↦ 𝔭 t y v ws) x +
      ws * deriv (fun v' ↦ 𝔭 t x v' ws) v) w) :
    HasDerivAt (fun u ↦ closureFlux1D 𝔭 t x v u)
      (- deriv (fun y ↦ 𝔭 t y v w) x - w * deriv (fun v' ↦ 𝔭 t x v' w) v) w := by
  let h : ℝ → ℝ := fun ws ↦ deriv (fun y ↦ 𝔭 t y v ws) x + ws * deriv (fun v' ↦ 𝔭 t x v' ws) v
  have hev : (fun u ↦ ∫ ws in Set.Iic u, h ws) =ᶠ[𝓝 w]
      fun u ↦ (∫ ws in Set.Iic (w - 1), h ws) + ∫ ws in (w - 1)..u, h ws := by
    filter_upwards [Ioo_mem_nhds (sub_one_lt w) (lt_add_one w)] with u hu
    have hsplit : Set.Iic u = Set.Iic (w - 1) ∪ Set.Ioc (w - 1) u := by
      ext ws; simp only [mem_Iic, mem_union, mem_Ioc]
      exact ⟨fun hws ↦ (le_or_gt ws (w - 1)).imp id (⟨·, hws⟩),
        fun h ↦ h.elim (fun hle ↦ by linarith [hu.1]) (·.2)⟩
    rw [hsplit, setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        (hint.mono (Set.Iic_subset_Iic.mpr (by linarith)) le_rfl)
        (hint.mono (Ioc_subset_Iic_self.trans (Set.Iic_subset_Iic.mpr hu.2.le)) le_rfl),
      intervalIntegral.integral_of_le hu.1.le]
  have hint_ab : IntervalIntegrable h volume (w - 1) w :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (sub_one_lt w).le).mpr
      (hint.mono (Ioc_subset_Iic_self.trans (Set.Iic_subset_Iic.mpr (by linarith))) le_rfl)
  have hd := ((intervalIntegral.integral_hasDerivAt_right hint_ab ⟨Ioo (w - 1) (w + 1),
    Ioo_mem_nhds (sub_one_lt w) (lt_add_one w), (hint.mono (Set.Iic_subset_Iic.mpr le_rfl)
      le_rfl).aestronglyMeasurable.mono_measure (Measure.restrict_mono
        (Ioo_subset_Ioc_self.trans Ioc_subset_Iic_self) le_rfl)⟩ hcont).const_add
    _).congr_of_eventuallyEq hev
  exact hd.neg.congr_deriv (by simp [h]; ring)

/-- Closed 1D joint $(u, \partial_x u)$ PDF operator (`line 199` with `closureFlux1D`
substituted, `line 204`). -/
@[expose] def closedJointGradPdfOp1D (N : ℝ → ℝ → ℝ) (𝔭 : ℝ → ℝ → ℝ → ℝ → ℝ)
    (t x v w : ℝ) : ℝ :=
  deriv (fun s ↦ 𝔭 s x v w) t -
    (deriv (fun v' ↦ N v' w * 𝔭 t x v' w) v +
      deriv (fun w' ↦ deriv (fun v' ↦ N v' w') v * w' * 𝔭 t x v w') w +
      deriv (fun w' ↦ deriv (fun s ↦ N v s) w' * closureFlux1D 𝔭 t x v w') w)

end ClosedSourceEquations

end Papers.arxiv_2509_05039
end
