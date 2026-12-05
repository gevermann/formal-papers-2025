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
# Section 4.4: Accelerated Gradient ODE for Strongly Convex Functions

Formalization of Section 4.4 (`\eqref{agmsc}`, L905–932) of Ushiyama, Sato, and Matsuo,
*"Essential Convergence Rates of Continuous-Time Models for Optimization Methods"*
(`arXiv:2512.23317`), using only standard Lean axioms:

* Rescaled first-order system `agmscVec` and its essential time rescaling
  `agmscEssentialScale L t = t / √L`.
* Block operator decomposition `vecFieldJacobian_agmscVec`, spectral radius upper bound
  `vecFieldSpectralRadius_agmscVec_le` on $\mathcal{S}_{\mu, L}$, exact quadratic attainment
  `vecFieldSpectralRadius_agmscVec_quadObj`, and $1$-essentiality `isEssentialDynamics_agmsc`.
* Equivalence with the second-order ODE $\ddot{x} + 2 \sqrt{\mu / L}\, \dot{x} +
  \frac{1}{L} \nabla f(x) = 0$ (`agmsc_essential_secondOrder_ode`, `agmsc_of_secondOrder_ode`).
* Self-contained Lyapunov convergence proof `agmsc_rate`, essential convergence rate
  `agmsc_essentialRate`, and worst-case rate theorem `isWorstCaseRate_agmsc`.

## Source correspondence

* `arxiv.tex` Section 4.4 (`\eqref{agmsc}`, L905–932): `agmscVec`, `agmscEssentialScale`,
  `vecFieldJacobian_agmscVec`, `vecFieldSpectralRadius_agmscVec_le`,
  `vecFieldSpectralRadius_agmscVec_quadObj`, `isEssentialDynamics_agmsc`,
  `agmsc_essential_secondOrder_ode`, `agmsc_of_secondOrder_ode`, `agmsc_rate`,
  `agmsc_essentialRate`, `isWorstCaseRate_agmsc`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2512_23317

/-! ### 1. Calculus and spectrum helpers -/

section Helpers

variable {E : Type*}

private theorem hasDerivAt_of_isOdeSolution [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E → ℝ → E} {y₀ : E} {y : ℝ → E} (hy : IsOdeSolution v y₀ y)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt y (v (y t) t) t :=
  ((isOdeSolution_iff.1 hy).2.2 t ht).hasDerivAt (Ioi_mem_nhds ht)

private theorem continuousOn_Ici_of_isOdeSolution [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E → ℝ → E} {y₀ : E} {y : ℝ → E} (hy : IsOdeSolution v y₀ y) :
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

end Helpers

/-! ### 2. Strongly convex AGM ODE (`\eqref{agmsc}`) and essential scale -/

section AgmscDefinitions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Rescaled first-order ODE vector field `\eqref{agmsc}` for strongly convex AGM on `E × E`
(Section 4.4, L909–912):
$\dot{x} = \dot{\alpha}(t)\sqrt{\mu}(v - x)$,
$\dot{v} = \dot{\alpha}(t)\sqrt{\mu}(x - v) - \frac{\dot{\alpha}(t)}{\sqrt{\mu}}\nabla f(x)$. -/
noncomputable def agmscVec (μ : ℝ) (α : ℝ → ℝ) (f : E → ℝ) (y : E × E) (t : ℝ) : E × E :=
  ((deriv α t * Real.sqrt μ) • (y.2 - y.1),
    (deriv α t * Real.sqrt μ) • (y.1 - y.2) - (deriv α t / Real.sqrt μ) • gradient f y.1)

/-- Definitional unfolding of `agmscVec`. -/
theorem agmscVec_def (μ : ℝ) (α : ℝ → ℝ) (f : E → ℝ) :
    agmscVec μ α f = fun y t ↦
      ((deriv α t * Real.sqrt μ) • (y.2 - y.1),
        (deriv α t * Real.sqrt μ) • (y.1 - y.2) -
          (deriv α t / Real.sqrt μ) • gradient f y.1) := by
  rfl

/-- Pointwise evaluation of `agmscVec`. -/
@[simp, grind =]
theorem agmscVec_apply (μ : ℝ) (α : ℝ → ℝ) (f : E → ℝ) (y : E × E) (t : ℝ) :
    agmscVec μ α f y t =
      ((deriv α t * Real.sqrt μ) • (y.2 - y.1),
        (deriv α t * Real.sqrt μ) • (y.1 - y.2) -
          (deriv α t / Real.sqrt μ) • gradient f y.1) := by
  rfl

end AgmscDefinitions

section AgmscScale

/-- Essential time-rescaling $\alpha(t) = t / \sqrt{L}$ for strongly convex AGM (L917). -/
noncomputable def agmscEssentialScale (L t : ℝ) : ℝ :=
  t / Real.sqrt L

/-- Definitional unfolding of `agmscEssentialScale`. -/
theorem agmscEssentialScale_def (L : ℝ) :
    agmscEssentialScale L = fun t ↦ t / Real.sqrt L := by
  rfl

/-- Pointwise evaluation of `agmscEssentialScale`. -/
@[simp, grind =]
theorem agmscEssentialScale_apply (L t : ℝ) :
    agmscEssentialScale L t = t / Real.sqrt L := by
  rfl

/-- Derivative of `agmscEssentialScale L` is constantly `1 / √L`. -/
theorem hasDerivAt_agmscEssentialScale (L t : ℝ) :
    HasDerivAt (agmscEssentialScale L) (1 / Real.sqrt L) t := by
  have h : agmscEssentialScale L = fun s ↦ s / Real.sqrt L := rfl
  rw [h]
  exact (hasDerivAt_id t).div_const (Real.sqrt L)

/-- `deriv (agmscEssentialScale L) t = 1 / Real.sqrt L`. -/
@[simp]
theorem deriv_agmscEssentialScale (L t : ℝ) :
    deriv (agmscEssentialScale L) t = 1 / Real.sqrt L :=
  (hasDerivAt_agmscEssentialScale L t).deriv

/-- `agmscEssentialScale L` is a valid time-rescaling whenever `0 < L`. -/
theorem isTimeRescaling_agmscEssentialScale {L : ℝ} (hL : 0 < L) :
    IsTimeRescaling (agmscEssentialScale L) := by
  have heq : agmscEssentialScale L = fun t ↦ (Real.sqrt L)⁻¹ * t := by
    ext t
    simp [agmscEssentialScale_apply, div_eq_inv_mul]
  rw [heq]
  exact IsTimeRescaling.linear (inv_pos.2 (Real.sqrt_pos.2 hL))

end AgmscScale

/-! ### 3. Jacobian, complexified spectrum, and $1$-essentiality -/

section AgmscEssential

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Spatial Jacobian of `agmscVec μ α f` at `(y, t)` equals
`blockTwoOp (TauCeti.hessianOperator f y.1).toLinearMap` with parameters `-(d * √μ)`, `d * √μ`,
`-(d / √μ)`, `d * √μ`, `0`, `-(d * √μ)`. -/
theorem vecFieldJacobian_agmscVec {μ : ℝ} {α : ℝ → ℝ} {f : E → ℝ} {y : E × E} {t : ℝ}
    (hc2 : ContDiffAt ℝ 2 f y.1) :
    vecFieldJacobian (agmscVec μ α f) y t =
      blockTwoOp (TauCeti.hessianOperator f y.1).toLinearMap
        (-(deriv α t * Real.sqrt μ)) (deriv α t * Real.sqrt μ)
        (-(deriv α t / Real.sqrt μ)) (deriv α t * Real.sqrt μ)
        0 (-(deriv α t * Real.sqrt μ)) := by
  let a : ℝ := deriv α t * Real.sqrt μ
  let c₀ : ℝ := deriv α t / Real.sqrt μ
  let H := TauCeti.hessianOperator f y.1
  have h1 : HasFDerivAt (fun z : E × E ↦ a • (z.2 - z.1))
      (a • (ContinuousLinearMap.snd ℝ E E - ContinuousLinearMap.fst ℝ E E)) y :=
    (hasFDerivAt_snd.sub hasFDerivAt_fst).const_smul a
  have h2a : HasFDerivAt (fun z : E × E ↦ a • (z.1 - z.2))
      (a • (ContinuousLinearMap.fst ℝ E E - ContinuousLinearMap.snd ℝ E E)) y :=
    (hasFDerivAt_fst.sub hasFDerivAt_snd).const_smul a
  have h2b : HasFDerivAt (fun z : E × E ↦ c₀ • gradient f z.1)
      (c₀ • (H.comp (ContinuousLinearMap.fst ℝ E E))) y :=
    (hc2.hasFDerivAt_gradient.comp y hasFDerivAt_fst).const_smul c₀
  have h2 := h2a.sub h2b
  have hprod : HasFDerivAt (fun z : E × E ↦ agmscVec μ α f z t)
      ((a • (ContinuousLinearMap.snd ℝ E E - ContinuousLinearMap.fst ℝ E E)).prod
        (a • (ContinuousLinearMap.fst ℝ E E - ContinuousLinearMap.snd ℝ E E) -
          c₀ • (H.comp (ContinuousLinearMap.fst ℝ E E)))) y := by
    have heq : (fun z : E × E ↦ agmscVec μ α f z t) =
        fun z : E × E ↦ (a • (z.2 - z.1), a • (z.1 - z.2) - c₀ • gradient f z.1) := rfl
    rw [heq]
    exact h1.prodMk h2
  rw [vecFieldJacobian_def, hprod.fderiv]
  refine LinearMap.ext fun ⟨dx, dv⟩ ↦ Prod.ext ?_ ?_
  · simp [blockTwoOp_apply, a, sub_eq_add_neg, add_comm, neg_smul]
  · simp [blockTwoOp_apply, ContinuousLinearMap.coe_coe, sub_eq_add_neg,
      add_comm, add_left_comm, a, c₀, H]

private theorem agmsc_charpoly_eq {z lam : ℂ} {d μ : ℝ} (hμ : 0 < μ)
    (hz : (z - ((-(d * Real.sqrt μ) : ℝ) : ℂ)) *
        (z - (((-(d * Real.sqrt μ) : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * lam)) -
        ((d * Real.sqrt μ : ℝ) : ℂ) *
          (((d * Real.sqrt μ : ℝ) : ℂ) + ((-(d / Real.sqrt μ) : ℝ) : ℂ) * lam) = 0) :
    z ^ 2 + 2 * (d : ℂ) * (Real.sqrt μ : ℂ) * z + (d : ℂ) ^ 2 * lam = 0 := by
  have hs_ne : (Real.sqrt μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hμ).ne'
  push_cast at hz ⊢
  field_simp [hs_ne] at hz ⊢
  linear_combination hz

private theorem agmsc_charpoly_iff_of_pos {z lam : ℂ} {d μ : ℝ} (hμ : 0 < μ) (hd : d ≠ 0) :
    ((z - ((-(d * Real.sqrt μ) : ℝ) : ℂ)) *
        (z - (((-(d * Real.sqrt μ) : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * lam)) -
        ((d * Real.sqrt μ : ℝ) : ℂ) *
          (((d * Real.sqrt μ : ℝ) : ℂ) + ((-(d / Real.sqrt μ) : ℝ) : ℂ) * lam) = 0) ↔
      ((z / d) ^ 2 + 2 * (Real.sqrt μ : ℂ) * (z / d) + lam = 0) := by
  have hdC : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hd
  have hs_ne : (Real.sqrt μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hμ).ne'
  constructor
  · intro hz
    have hq := agmsc_charpoly_eq hμ hz
    have hid : (d : ℂ) ^ 2 * ((z / d) ^ 2 + 2 * (Real.sqrt μ : ℂ) * (z / d) + lam) =
        z ^ 2 + 2 * (d : ℂ) * (Real.sqrt μ : ℂ) * z + (d : ℂ) ^ 2 * lam := by
      field_simp [hdC]
    rw [← hid, mul_eq_zero] at hq
    exact hq.resolve_left (pow_ne_zero 2 hdC)
  · intro hz
    have hq : z ^ 2 + 2 * (d : ℂ) * (Real.sqrt μ : ℂ) * z + (d : ℂ) ^ 2 * lam = 0 := by
      have hid : z ^ 2 + 2 * (d : ℂ) * (Real.sqrt μ : ℂ) * z + (d : ℂ) ^ 2 * lam =
          (d : ℂ) ^ 2 * ((z / d) ^ 2 + 2 * (Real.sqrt μ : ℂ) * (z / d) + lam) := by
        field_simp [hdC]
      rw [hid, hz, mul_zero]
    push_cast
    field_simp [hs_ne]
    linear_combination hq

/-- Spectral radius upper bound for `agmscVec μ α f` on $\mathcal{S}_{\mu, L}$ (L922):
$\rho(\partial g / \partial y) \le \dot{\alpha}(t) \sqrt{L}$ whenever $\dot{\alpha}(t) \ge 0$. -/
theorem vecFieldSpectralRadius_agmscVec_le [FiniteDimensional ℝ E] {μ L : ℝ} {α : ℝ → ℝ}
    {f : E → ℝ} {y : E × E} {t : ℝ} (hμ : 0 < μ)
    (hf : SmoothStronglyConvex μ L f) (hc2 : ContDiffAt ℝ 2 f y.1) (hdα : 0 ≤ deriv α t) :
    vecFieldSpectralRadius (agmscVec μ α f) y t ≤ deriv α t * Real.sqrt L := by
  have hbd_nn : 0 ≤ deriv α t * Real.sqrt L := mul_nonneg hdα (Real.sqrt_nonneg L)
  by_cases hnt : Nontrivial E
  · rw [vecFieldSpectralRadius_def, vecFieldJacobian_agmscVec hc2]
    refine linearSpectralRadius_le_of_forall_mem hbd_nn fun z hz ↦ ?_
    rw [mem_complexifiedSpectrum_blockTwoOp_iff] at hz
    obtain ⟨lam, hlam_spec, hquad⟩ := hz
    obtain ⟨him, hlow, hupp⟩ :=
      mem_complexifiedSpectrum_hessianOperator_mem_Icc hf hc2 hlam_spec
    have hlam_eq : lam = (lam.re : ℂ) := Complex.ext rfl (by simp [him])
    rw [hlam_eq] at hquad
    rcases hdα.eq_or_lt with hd0 | hd_pos
    · have hquad0 := agmsc_charpoly_eq hμ hquad
      rw [← hd0] at hquad0
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_pow (by norm_num : 2 ≠ 0),
        add_zero, pow_eq_zero_iff (by norm_num : 2 ≠ 0)] at hquad0
      rw [hquad0, norm_zero]
      exact hbd_nn
    · have hq := (agmsc_charpoly_iff_of_pos hμ hd_pos.ne').1 hquad
      have hw := norm_eq_of_agmsc_quadratic hμ.le hlow hq
      have hnorm : ‖z / ((deriv α t : ℝ) : ℂ)‖ = ‖z‖ / deriv α t := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hdα]
      rw [hnorm, div_eq_iff hd_pos.ne'] at hw
      rw [hw, mul_comm (deriv α t)]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hupp) hdα
  · have : Subsingleton E := not_nontrivial_iff_subsingleton.1 hnt
    have hzero : vecFieldJacobian (agmscVec μ α f) y t = 0 := Subsingleton.elim _ _
    rw [vecFieldSpectralRadius_def, hzero, linearSpectralRadius_zero]
    exact hbd_nn

/-- Exact spectral radius of `agmscVec μ α (quadObj L)` equals `|deriv α t| * √L` whenever
`0 < μ ≤ L`. -/
theorem vecFieldSpectralRadius_agmscVec_quadObj [FiniteDimensional ℝ E] [Nontrivial E]
    {μ L : ℝ} {α : ℝ → ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) (y : E × E) (t : ℝ) :
    vecFieldSpectralRadius (agmscVec μ α (quadObj (E := E) L)) y t =
      |deriv α t| * Real.sqrt L := by
  have hL : 0 < L := hμ.trans_le hμL
  have hc2 : ContDiffAt ℝ 2 (quadObj (E := E) L) y.1 := (quadObj_contDiff L).contDiffAt
  rw [vecFieldSpectralRadius_def, vecFieldJacobian_agmscVec hc2]
  rcases eq_or_ne (deriv α t) 0 with hd0 | hd_ne
  · have h0 : |deriv α t| * Real.sqrt L = 0 := by rw [hd0, abs_zero, zero_mul]
    rw [h0]
    refine le_antisymm ?_ (linearSpectralRadius_nonneg _)
    refine linearSpectralRadius_le_of_forall_mem le_rfl fun z hz ↦ ?_
    rw [mem_complexifiedSpectrum_blockTwoOp_iff] at hz
    obtain ⟨lam, _, hquad⟩ := hz
    have hquad0 := agmsc_charpoly_eq hμ hquad
    rw [hd0] at hquad0
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_pow (by norm_num : 2 ≠ 0),
      add_zero, pow_eq_zero_iff (by norm_num : 2 ≠ 0)] at hquad0
    rw [hquad0, norm_zero]
  · let d : ℝ := deriv α t
    have hL_mem : (L : ℂ) ∈ Dynamics.complexifiedSpectrum
        (TauCeti.hessianOperator (quadObj (E := E) L) y.1).toLinearMap := by
      rw [quadObj_hessianOperator]
      exact mem_complexifiedSpectrum_smul_id L
    refine le_antisymm ?_ ?_
    · refine linearSpectralRadius_le_of_forall_mem (mul_nonneg (abs_nonneg d) (Real.sqrt_nonneg L))
          fun z hz ↦ ?_
      rw [mem_complexifiedSpectrum_blockTwoOp_iff] at hz
      obtain ⟨lam, hlam_spec, hquad⟩ := hz
      have hsc := quadObj_smoothStronglyConvex (E := E) hL.le le_rfl le_rfl
      obtain ⟨him, hlow, hupp⟩ :=
        mem_complexifiedSpectrum_hessianOperator_mem_Icc hsc hc2 hlam_spec
      have hlam_eq : lam = (L : ℂ) := Complex.ext (le_antisymm hupp hlow) (by simp [him])
      rw [hlam_eq] at hquad
      have hq := (agmsc_charpoly_iff_of_pos hμ hd_ne).1 hquad
      have hw := norm_eq_of_agmsc_quadratic hμ.le hμL hq
      have hnorm : ‖z / (d : ℂ)‖ = ‖z‖ / |d| := by
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
      rw [hnorm, div_eq_iff (abs_pos.2 hd_ne).ne'] at hw
      rw [hw, mul_comm |d|]
    · let w₀ : ℂ := ((-Real.sqrt μ : ℝ) : ℂ) + (Real.sqrt (L - μ) : ℂ) * Complex.I
      have hw₀_poly : w₀ ^ 2 + 2 * (Real.sqrt μ : ℂ) * w₀ + (L : ℂ) = 0 := by
        have hmu_sq : (Real.sqrt μ : ℂ) ^ 2 = (μ : ℂ) := by
          rw [← Complex.ofReal_pow, Real.sq_sqrt hμ.le]
        have hdiff_sq : (Real.sqrt (L - μ) : ℂ) ^ 2 = ((L - μ : ℝ) : ℂ) := by
          rw [← Complex.ofReal_pow, Real.sq_sqrt (sub_nonneg.2 hμL)]
        have h1 : (w₀ + (Real.sqrt μ : ℂ)) ^ 2 = -((L - μ : ℝ) : ℂ) := by
          have hw : w₀ + (Real.sqrt μ : ℂ) = (Real.sqrt (L - μ) : ℂ) * Complex.I := by
            simp only [w₀]; push_cast; ring
          rw [hw, mul_pow, Complex.I_sq, hdiff_sq]; ring
        push_cast at h1 ⊢
        linear_combination h1 - hmu_sq
      have hw₀_norm : ‖w₀‖ = Real.sqrt L := norm_eq_of_agmsc_quadratic hμ.le hμL hw₀_poly
      let z₀ : ℂ := (d : ℂ) * w₀
      have hz₀_mem : z₀ ∈ Dynamics.complexifiedSpectrum
          (blockTwoOp (TauCeti.hessianOperator (quadObj (E := E) L) y.1).toLinearMap
            (-(d * Real.sqrt μ)) (d * Real.sqrt μ)
            (-(d / Real.sqrt μ)) (d * Real.sqrt μ) 0 (-(d * Real.sqrt μ))) := by
        rw [mem_complexifiedSpectrum_blockTwoOp_iff]
        refine ⟨(L : ℂ), hL_mem, (agmsc_charpoly_iff_of_pos hμ hd_ne).2 ?_⟩
        have hzd : z₀ / (d : ℂ) = w₀ := by
          simp only [z₀]
          exact mul_div_cancel_left₀ w₀ (Complex.ofReal_ne_zero.2 hd_ne)
        rwa [hzd]
      have hz₀_norm : ‖z₀‖ = |d| * Real.sqrt L := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hw₀_norm]
      exact le_linearSpectralRadius_of_mem hz₀_mem hz₀_norm.ge

/-- Section 4.4 (L917–924): under `agmscEssentialScale L` ($\alpha(t) = t / \sqrt{L}$), the
strongly convex AGM ODE `\eqref{agmsc}` is $1$-essential on $\mathcal{S}_{\mu, L} \cap C^2$
whenever $0 < \mu \le L$. -/
theorem isEssentialDynamics_agmsc [FiniteDimensional ℝ E] [Nontrivial E]
    {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) {𝒱 : Set (E × E)} (h𝒱 : 𝒱.Nonempty)
    (sol : (E → ℝ) → (E × E) → ℝ → (E × E)) :
    IsEssentialDynamics {f : E → ℝ | SmoothStronglyConvex μ L f ∧ ContDiff ℝ 2 f} 𝒱
      (agmscVec μ (agmscEssentialScale L)) sol 1 := by
  have hL : 0 < L := hμ.trans_le hμL
  let ℱ : Set (E → ℝ) := {f : E → ℝ | SmoothStronglyConvex μ L f ∧ ContDiff ℝ 2 f}
  obtain ⟨y₀, hy₀⟩ := h𝒱
  let q : E → ℝ := quadObj L
  have hq_mem : q ∈ ℱ := ⟨quadObj_smoothStronglyConvex hL.le hμL le_rfl, quadObj_contDiff L⟩
  have hq_rad : ∀ t : ℝ,
      vecFieldSpectralRadius (agmscVec μ (agmscEssentialScale L) q) (sol q y₀ t) t = 1 := by
    intro t
    rw [vecFieldSpectralRadius_agmscVec_quadObj hμ hμL, deriv_agmscEssentialScale,
      abs_of_pos (div_pos one_pos (Real.sqrt_pos.2 hL))]
    have hs : Real.sqrt L ≠ 0 := (Real.sqrt_pos.2 hL).ne'
    field_simp [hs]
  have hq_conv : (q, y₀) ∈ convergingDomain ℱ 𝒱 (agmscVec μ (agmscEssentialScale L)) sol := by
    rw [mem_convergingDomain_iff]
    exact ⟨hq_mem, hy₀, 1, by simp only [hq_rad]; exact tendsto_const_nhds⟩
  refine isEssentialDynamics_of_ub_of_lb zero_lt_one ⟨(q, y₀), hq_conv⟩ ?_ ?_
  · intro f hf x₀ _
    refine Filter.limsup_le_of_le (by isBoundedDefault) (Filter.Eventually.of_forall fun t ↦ ?_)
    have hd : 0 ≤ deriv (agmscEssentialScale L) t := by
      rw [deriv_agmscEssentialScale]
      exact div_nonneg zero_le_one (Real.sqrt_nonneg L)
    have hle := vecFieldSpectralRadius_agmscVec_le (y := sol f x₀ t) hμ hf.1 hf.2.contDiffAt hd
    rw [deriv_agmscEssentialScale] at hle
    have hs : Real.sqrt L ≠ 0 := (Real.sqrt_pos.2 hL).ne'
    rw [show 1 / Real.sqrt L * Real.sqrt L = 1 by field_simp [hs]] at hle
    exact ENNReal.ofReal_le_ofReal hle
  · refine le_iSup₂_of_le (q, y₀) hq_conv ?_
    simp only [hq_rad, Filter.limsup_const, le_rfl]

end AgmscEssential

/-! ### 4. Second-order ODE equivalence and Lyapunov rate (L915, L925–932) -/

section AgmscRate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Second-order form of `\eqref{agmsc}` under the $1$-essential scaling $\alpha(t) = t / \sqrt{L}$
(Section 4.4, L927): any solution `(x, v)` satisfies
$\ddot{x}(t) + 2\sqrt{\mu / L}\, \dot{x}(t) + \frac{1}{L}\nabla f(x(t)) = 0$ for $t > 0$. -/
theorem agmsc_essential_secondOrder_ode {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    {f : E → ℝ} {y₀ : E × E} {y : ℝ → E × E}
    (hy : IsOdeSolution (agmscVec μ (agmscEssentialScale L) f) y₀ y) {t : ℝ} (ht : 0 < t) :
    deriv (deriv (fun s ↦ (y s).1)) t + (2 * Real.sqrt (μ / L)) • deriv (fun s ↦ (y s).1) t +
      (1 / L) • gradient f (y t).1 = 0 := by
  let c : ℝ := Real.sqrt (μ / L)
  have hc_eq : Real.sqrt μ / Real.sqrt L = c := by
    rw [← Real.sqrt_div hμ.le L]
  have hxy : ∀ s > 0, HasDerivAt (fun u ↦ (y u).1) (c • ((y s).2 - (y s).1)) s := by
    intro s hs
    have hdy := hasDerivAt_fst_of_prod (hasDerivAt_of_isOdeSolution hy hs)
    rw [agmscVec_apply, deriv_agmscEssentialScale, one_div_mul_eq_div, hc_eq] at hdy
    exact hdy
  have hvy : ∀ s > 0, HasDerivAt (fun u ↦ (y u).2)
      (c • ((y s).1 - (y s).2) - (1 / (Real.sqrt L * Real.sqrt μ)) • gradient f (y s).1) s := by
    intro s hs
    have hdy := hasDerivAt_snd_of_prod (hasDerivAt_of_isOdeSolution hy hs)
    rw [agmscVec_apply, deriv_agmscEssentialScale, one_div_mul_eq_div, hc_eq, div_div] at hdy
    exact hdy
  have hev : deriv (fun u ↦ (y u).1) =ᶠ[𝓝 t] fun s ↦ c • ((y s).2 - (y s).1) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact (hxy s hs).deriv
  have hdiff : HasDerivAt (fun s ↦ (y s).2 - (y s).1)
      ((c • ((y t).1 - (y t).2) - (1 / (Real.sqrt L * Real.sqrt μ)) • gradient f (y t).1) -
        c • ((y t).2 - (y t).1)) t :=
    (hvy t ht).sub (hxy t ht)
  have hdd : deriv (deriv (fun s ↦ (y s).1)) t =
      c • ((c • ((y t).1 - (y t).2) - (1 / (Real.sqrt L * Real.sqrt μ)) • gradient f (y t).1) -
        c • ((y t).2 - (y t).1)) := by
    have hsm := hdiff.const_smul c
    rw [hev.deriv_eq]
    exact hsm.deriv
  have hdx : deriv (fun s ↦ (y s).1) t = c • ((y t).2 - (y t).1) := (hxy t ht).deriv
  let w : E := (y t).2 - (y t).1
  let g : E := gradient f (y t).1
  have hsub : (y t).1 - (y t).2 = -w := by simp only [w]; abel
  have hcg : c * (1 / (Real.sqrt L * Real.sqrt μ)) = 1 / L := by
    have hsL : Real.sqrt L ≠ 0 := (Real.sqrt_pos.2 hL).ne'
    have hsμ : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.2 hμ).ne'
    calc
      c * (1 / (Real.sqrt L * Real.sqrt μ))
          = (Real.sqrt μ / Real.sqrt L) * (1 / (Real.sqrt L * Real.sqrt μ)) := by rw [hc_eq]
      _ = 1 / (Real.sqrt L) ^ 2 := by field_simp [hsL, hsμ]
      _ = 1 / L := by rw [Real.sq_sqrt hL.le]
  change deriv (deriv (fun s ↦ (y s).1)) t + (2 * c) • deriv (fun s ↦ (y s).1) t + (1 / L) • g = 0
  rw [hdd, hdx]
  dsimp only [g]
  rw [hsub]
  change c • ((c • (-w) - (1 / (Real.sqrt L * Real.sqrt μ)) • g) - c • w) +
      (2 * c) • (c • w) + (1 / L) • g = 0
  rw [smul_sub, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul, smul_neg, hcg]
  have hcomb : (-((c * c) • w) - (1 / L) • g - (c * c) • w) + (2 * c * c) • w + (1 / L) • g =
      (-(c * c) - c * c + 2 * c * c) • w + (-(1 / L) + 1 / L) • g := by
    simp only [sub_eq_add_neg, add_smul, neg_smul]
    abel
  rw [hcomb]
  have hz1 : -(c * c) - (c * c) + 2 * c * c = 0 := by ring
  have hz2 : -(1 / L) + 1 / L = 0 := by ring
  rw [hz1, hz2, zero_smul, zero_smul, add_zero]

/-- Converse second-order equivalence for `\eqref{agmsc}` under `agmscEssentialScale L`:
any $C^2((0, \infty))$ solution $x$ of
$\ddot{x} + 2\sqrt{\mu / L}\,\dot{x} + \frac{1}{L}\nabla f(x) = 0$
with $x(0) = x_0$, right-continuous at $0$, and $\dot{x}(t) \to 0$ as $t \to 0^+$ lifts via
$v(t) = x(t) + \sqrt{L / \mu}\,\dot{x}(t)$ to a solution of
`agmscVec μ (agmscEssentialScale L) f`. -/
theorem agmsc_of_secondOrder_ode {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    {f : E → ℝ} {x₀ : E} {x : ℝ → E}
    (hx0 : x 0 = x₀) (hx_cont : ContinuousWithinAt x (Set.Ici 0) 0)
    (hx_diff : ∀ t > 0, DifferentiableAt ℝ x t)
    (hdx_diff : ∀ t > 0, DifferentiableAt ℝ (deriv x) t)
    (hlim : Tendsto (deriv x) (𝓝[>] 0) (𝓝 0))
    (hode : ∀ t > 0, deriv (deriv x) t + (2 * Real.sqrt (μ / L)) • deriv x t +
      (1 / L) • gradient f (x t) = 0) :
    IsOdeSolution (agmscVec μ (agmscEssentialScale L) f) (x₀, x₀)
      (fun t ↦ (x t, if t = 0 then x₀ else x t + Real.sqrt (L / μ) • deriv x t)) := by
  let r : ℝ := Real.sqrt (L / μ)
  let c : ℝ := Real.sqrt (μ / L)
  have hc_pos : 0 < c := Real.sqrt_pos.2 (div_pos hμ hL)
  have hrc : r * c = 1 := by
    dsimp only [r, c]
    rw [← Real.sqrt_mul (div_nonneg hL.le hμ.le)]
    have hmul : (L / μ) * (μ / L) = 1 := by field_simp [hμ.ne', hL.ne']
    rw [hmul, Real.sqrt_one]
  have hc_eq : Real.sqrt μ / Real.sqrt L = c := (Real.sqrt_div hμ.le L).symm
  let v : ℝ → E := fun t ↦ if t = 0 then x₀ else x t + r • deriv x t
  have hv0 : v 0 = x₀ := by simp [v]
  have hv_pos : ∀ t > 0, v t = x t + r • deriv x t := fun t ht ↦ by simp [v, ht.ne']
  rw [isOdeSolution_iff]
  refine ⟨Prod.ext hx0 hv0, ContinuousWithinAt.prodMk hx_cont ?_, ?_⟩
  · change ContinuousWithinAt v (Set.Ici 0) 0
    rw [ContinuousWithinAt, hv0]
    have hzero : Tendsto v (𝓝[{0}] (0 : ℝ)) (𝓝 x₀) := by
      have heq : v =ᶠ[𝓝[{0}] (0 : ℝ)] fun _ ↦ x₀ := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        rw [Set.mem_singleton_iff.1 ht, hv0]
      exact tendsto_const_nhds.congr' (heq.mono fun _ h ↦ h.symm)
    have hpos : Tendsto v (𝓝[>] (0 : ℝ)) (𝓝 x₀) := by
      have hx_right : Tendsto x (𝓝[>] (0 : ℝ)) (𝓝 x₀) := by
        rw [← hx0]; exact hx_cont.mono Set.Ioi_subset_Ici_self
      have hrlim : Tendsto (fun t ↦ r • deriv x t) (𝓝[>] (0 : ℝ)) (𝓝 (r • (0 : E))) :=
        tendsto_const_nhds.smul hlim
      rw [smul_zero] at hrlim
      have hadd := hx_right.add hrlim
      rw [add_zero] at hadd
      refine hadd.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (hv_pos t ht).symm
    have hunion : Set.Ici (0 : ℝ) = {0} ∪ Set.Ioi 0 := by
      ext t; simp [le_iff_eq_or_lt, eq_comm]
    rw [hunion, nhdsWithin_union]
    exact hzero.sup hpos
  · intro t ht
    have hdx_t : HasDerivAt x (deriv x t) t := (hx_diff t ht).hasDerivAt
    have hddx_t : HasDerivAt (deriv x) (deriv (deriv x) t) t := (hdx_diff t ht).hasDerivAt
    have hv_ev : v =ᶠ[𝓝 t] fun s ↦ x s + r • deriv x s := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact hv_pos s hs
    have hdv_aux : HasDerivAt (fun s ↦ x s + r • deriv x s)
        (deriv x t + r • deriv (deriv x) t) t :=
      hdx_t.add (hddx_t.const_smul r)
    have hdd_eq : deriv (deriv x) t = -(2 * c) • deriv x t - (1 / L) • gradient f (x t) := by
      have h0 := hode t ht
      rw [eq_sub_iff_add_eq, neg_smul, eq_neg_iff_add_eq_zero]
      simpa [c, add_assoc, add_comm, add_left_comm] using h0
    have hdv : HasDerivAt v (c • (x t - v t) - (1 / (Real.sqrt L * Real.sqrt μ)) •
        gradient f (x t)) t := by
      have h1 := hdv_aux.congr_of_eventuallyEq hv_ev
      convert h1 using 1
      have hxv : x t - v t = -(r • deriv x t) := by rw [hv_pos t ht]; abel
      have hcr : c * r = 1 := by linarith
      have hrc2 : r * (2 * c) = 2 := by linear_combination 2 * hrc
      have hrL : r * (1 / L) = 1 / (Real.sqrt L * Real.sqrt μ) := by
        have hsL : Real.sqrt L ≠ 0 := (Real.sqrt_pos.2 hL).ne'
        have hsμ : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.2 hμ).ne'
        calc
          r * (1 / L) = (Real.sqrt L / Real.sqrt μ) * (1 / (Real.sqrt L) ^ 2) := by
            rw [show r = Real.sqrt L / Real.sqrt μ from Real.sqrt_div hL.le μ, Real.sq_sqrt hL.le]
          _ = 1 / (Real.sqrt L * Real.sqrt μ) := by field_simp [hsL, hsμ]
      rw [hxv, smul_neg, smul_smul, hcr, one_smul, hdd_eq, smul_sub, smul_smul, smul_smul,
        mul_neg, hrc2, hrL, neg_smul, two_smul]
      abel
    have hfst_eq : (deriv (agmscEssentialScale L) t * Real.sqrt μ) • (v t - x t) = deriv x t := by
      rw [deriv_agmscEssentialScale, one_div_mul_eq_div, hc_eq, hv_pos t ht,
        add_sub_cancel_left, smul_smul, show c * r = 1 by linarith, one_smul]
    have hsnd_eq : (deriv (agmscEssentialScale L) t * Real.sqrt μ) • (x t - v t) -
          (deriv (agmscEssentialScale L) t / Real.sqrt μ) • gradient f (x t) =
        c • (x t - v t) - (1 / (Real.sqrt L * Real.sqrt μ)) • gradient f (x t) := by
      rw [deriv_agmscEssentialScale, one_div_mul_eq_div, hc_eq, div_div]
    have hraw : HasDerivAt (fun s ↦ (x s, v s))
        (deriv x t, c • (x t - v t) - (1 / (Real.sqrt L * Real.sqrt μ)) • gradient f (x t)) t := by
      simpa using (hdx_t.hasFDerivAt.prodMk hdv.hasFDerivAt).hasDerivAt
    have hpair : HasDerivAt (fun s ↦ (x s, v s))
        (agmscVec μ (agmscEssentialScale L) f (x t, v t) t) t := by
      rwa [agmscVec_apply, hfst_eq, hsnd_eq]
    exact hpair.hasDerivWithinAt

/-- Strongly convex AGM ODE convergence rate (Section 4.4, L915): for any solution `y = (x, v)`
of `\eqref{agmsc}` starting at $(x_0, x_0)$ with `f ∈ \mathcal{S}_{\mu, L}` (`μ > 0`),
time-rescaling `α`, and reference point `xStar : E`,
$f(x(t)) - f(x^\star) \le e^{-\sqrt{\mu} \alpha(t)} (f(x_0) - f(x^\star) +
\frac{\mu}{2} \|x_0 - x^\star\|^2)$ for all $t \ge 0$. -/
theorem agmsc_rate {μ L : ℝ} {α : ℝ → ℝ} {f : E → ℝ} {x₀ : E} (xStar : E) {y : ℝ → E × E}
    (hf : SmoothStronglyConvex μ L f) (hμ : 0 < μ) (hα : IsTimeRescaling α)
    (hy : IsOdeSolution (agmscVec μ α f) (x₀, x₀) y) {t : ℝ} (ht : 0 ≤ t) :
    f (y t).1 - f xStar ≤ Real.exp (-Real.sqrt μ * α t) *
      (f x₀ - f xStar + μ / 2 * ‖x₀ - xStar‖ ^ 2) := by
  let V : ℝ → ℝ := fun s ↦
    Real.exp (Real.sqrt μ * α s) * (f (y s).1 - f xStar + μ / 2 * ‖(y s).2 - xStar‖ ^ 2)
  have hy_cont : ContinuousOn y (Set.Ici 0) := continuousOn_Ici_of_isOdeSolution hy
  have hx_cont : ContinuousOn (fun s ↦ (y s).1) (Set.Ici 0) :=
    continuous_fst.comp_continuousOn hy_cont
  have hv_cont : ContinuousOn (fun s ↦ (y s).2) (Set.Ici 0) :=
    continuous_snd.comp_continuousOn hy_cont
  have hf_cont : Continuous f := continuous_of_hasLipschitzGrad hf.hasLipschitzGrad
  have hV_cont : ContinuousOn V (Set.Ici 0) := by
    refine (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hα.continuousOn)).mul ?_
    refine ((hf_cont.comp_continuousOn hx_cont).sub continuousOn_const).add ?_
    exact continuousOn_const.mul (((hv_cont.sub continuousOn_const).norm).pow 2)
  have hV_deriv : ∀ s > 0, HasDerivAt V
      (Real.exp (Real.sqrt μ * α s) * (deriv α s * Real.sqrt μ) *
        ((f (y s).1 + ⟪gradient f (y s).1, xStar - (y s).1⟫ + μ / 2 * ‖xStar - (y s).1‖ ^ 2 -
          f xStar) - μ / 2 * ‖(y s).2 - (y s).1‖ ^ 2)) s := by
    intro s hs
    have hdα : HasDerivAt α (deriv α s) s := (hα.differentiableAt_pos hs).hasDerivAt
    have hdexp : HasDerivAt (fun u ↦ Real.exp (Real.sqrt μ * α u))
        (Real.exp (Real.sqrt μ * α s) * (Real.sqrt μ * deriv α s)) s :=
      (hdα.const_mul (Real.sqrt μ)).exp
    have hdy := hasDerivAt_of_isOdeSolution hy hs
    have hdx : HasDerivAt (fun u ↦ (y u).1)
        ((deriv α s * Real.sqrt μ) • ((y s).2 - (y s).1)) s := by
      simpa [agmscVec_apply] using hasDerivAt_fst_of_prod hdy
    have hdv : HasDerivAt (fun u ↦ (y u).2)
        ((deriv α s * Real.sqrt μ) • ((y s).1 - (y s).2) -
          (deriv α s / Real.sqrt μ) • gradient f (y s).1) s := by
      simpa [agmscVec_apply] using hasDerivAt_snd_of_prod hdy
    have hdf : HasDerivAt (fun u ↦ f (y u).1 - f xStar)
        ⟪gradient f (y s).1, (deriv α s * Real.sqrt μ) • ((y s).2 - (y s).1)⟫ s :=
      (hasDerivAt_comp_hasLipschitzGrad hf.hasLipschitzGrad hdx).sub_const (f xStar)
    have hdn : HasDerivAt (fun u ↦ μ / 2 * ‖(y u).2 - xStar‖ ^ 2)
        (μ * ⟪(y s).2 - xStar, (deriv α s * Real.sqrt μ) • ((y s).1 - (y s).2) -
          (deriv α s / Real.sqrt μ) • gradient f (y s).1⟫) s := by
      have h1 := (hasDerivAt_half_norm_sub_sq hdv xStar).const_mul μ
      convert h1 using 1
      ext u; ring
    have hprod := hdexp.mul (hdf.add hdn)
    convert hprod using 1
    let a : E := (y s).2 - xStar
    let b : E := (y s).1 - (y s).2
    let g : E := gradient f (y s).1
    have hnorm_ab : ‖xStar - (y s).1‖ ^ 2 = ‖a + b‖ ^ 2 := by
      rw [norm_sub_rev]
      have hab : (y s).1 - xStar = a + b := by simp only [a, b]; abel
      rw [hab]
    have hpar : ‖a + b‖ ^ 2 - ‖b‖ ^ 2 = ‖a‖ ^ 2 + 2 * ⟪a, b⟫ := by
      rw [norm_add_sq_real]
      ring
    have hb_norm : ‖b‖ ^ 2 = ‖(y s).2 - (y s).1‖ ^ 2 := by
      rw [norm_sub_rev]
    have hdiff_sq : μ / 2 * ‖xStar - (y s).1‖ ^ 2 - f xStar - μ / 2 * ‖(y s).2 - (y s).1‖ ^ 2 =
        μ / 2 * ‖a‖ ^ 2 + μ * ⟪a, b⟫ - f xStar := by
      rw [hnorm_ab, ← hb_norm]
      linear_combination (μ / 2) * hpar
    have hxsz : xStar - (y s).1 = ((y s).2 - (y s).1) - a := by simp only [a]; abel
    have hgs : ⟪g, xStar - (y s).1⟫ = ⟪g, (y s).2 - (y s).1⟫ - ⟪a, g⟫ := by
      rw [hxsz, inner_sub_right, real_inner_comm a g]
    have hs_ne : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.2 hμ).ne'
    have hmu_sq : Real.sqrt μ ^ 2 = μ := Real.sq_sqrt hμ.le
    have hlhs : Real.exp (Real.sqrt μ * α s) * (deriv α s * Real.sqrt μ) *
          (f (y s).1 + ⟪g, xStar - (y s).1⟫ + μ / 2 * ‖xStar - (y s).1‖ ^ 2 -
            f xStar - μ / 2 * ‖(y s).2 - (y s).1‖ ^ 2) =
        Real.exp (Real.sqrt μ * α s) * (deriv α s * Real.sqrt μ) *
          (f (y s).1 + (⟪g, (y s).2 - (y s).1⟫ - ⟪a, g⟫) +
            (μ / 2 * ‖a‖ ^ 2 + μ * ⟪a, b⟫ - f xStar)) := by
      rw [hgs, ← hdiff_sq]
      ring
    have h_a : ⟪a, (deriv α s * Real.sqrt μ) • b - (deriv α s / Real.sqrt μ) • g⟫ =
        deriv α s * Real.sqrt μ * ⟪a, b⟫ - deriv α s / Real.sqrt μ * ⟪a, g⟫ := by
      rw [inner_sub_right, inner_smul_right, inner_smul_right]
    change Real.exp (Real.sqrt μ * α s) * (deriv α s * Real.sqrt μ) *
        (f (y s).1 + ⟪g, xStar - (y s).1⟫ + μ / 2 * ‖xStar - (y s).1‖ ^ 2 -
          f xStar - μ / 2 * ‖(y s).2 - (y s).1‖ ^ 2) =
      Real.exp (Real.sqrt μ * α s) * (Real.sqrt μ * deriv α s) *
          (f (y s).1 - f xStar + μ / 2 * ‖a‖ ^ 2) +
        Real.exp (Real.sqrt μ * α s) *
          (⟪g, (deriv α s * Real.sqrt μ) • ((y s).2 - (y s).1)⟫ +
            μ * ⟪a, (deriv α s * Real.sqrt μ) • b - (deriv α s / Real.sqrt μ) • g⟫)
    rw [hlhs, inner_smul_right, h_a]
    field_simp [hs_ne]
    rw [hmu_sq]
    ring
  have hVt_le : V t ≤ V 0 := by
    refine lyapunov_le_zero hV_cont hV_deriv (fun s hs ↦ ?_) ht
    have hdα : 0 < deriv α s := hα.deriv_pos hs
    have hsc : f (y s).1 + ⟪gradient f (y s).1, xStar - (y s).1⟫ +
        μ / 2 * ‖xStar - (y s).1‖ ^ 2 - f xStar ≤ 0 := by
      linarith [hf.add_inner_add_half_le (y s).1 xStar]
    have hnn : 0 ≤ Real.exp (Real.sqrt μ * α s) * (deriv α s * Real.sqrt μ) := by positivity
    have hw_nn : 0 ≤ μ / 2 * ‖(y s).2 - (y s).1‖ ^ 2 := by positivity
    exact mul_nonpos_of_nonneg_of_nonpos hnn (by linarith)
  have hV0 : V 0 = f x₀ - f xStar + μ / 2 * ‖x₀ - xStar‖ ^ 2 := by
    simp [V, hα.map_zero, (isOdeSolution_iff.1 hy).1]
  have hf_le : Real.exp (Real.sqrt μ * α t) * (f (y t).1 - f xStar) ≤ V t := by
    have hnn : 0 ≤ Real.exp (Real.sqrt μ * α t) * (μ / 2 * ‖(y t).2 - xStar‖ ^ 2) := by positivity
    dsimp only [V]
    linarith
  have hprod : Real.exp (Real.sqrt μ * α t) * (f (y t).1 - f xStar) ≤
      f x₀ - f xStar + μ / 2 * ‖x₀ - xStar‖ ^ 2 :=
    hf_le.trans (hVt_le.trans_eq hV0)
  have hmul := mul_le_mul_of_nonneg_left hprod (Real.exp_pos (-Real.sqrt μ * α t)).le
  calc
    f (y t).1 - f xStar =
        Real.exp (-Real.sqrt μ * α t) *
          (Real.exp (Real.sqrt μ * α t) * (f (y t).1 - f xStar)) := by
      rw [← mul_assoc, ← Real.exp_add]
      have h0 : -Real.sqrt μ * α t + Real.sqrt μ * α t = 0 := by ring
      rw [h0, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-Real.sqrt μ * α t) * (f x₀ - f xStar + μ / 2 * ‖x₀ - xStar‖ ^ 2) := hmul

/-- Essential convergence rate $O(e^{-\sqrt{\mu / L}\, t})$ for `\eqref{agmsc}` under
$\alpha(t) = t / \sqrt{L}$ (Section 4.4, L930):
$f(x(t)) - f(x^\star) \le e^{-\sqrt{\mu / L}\, t} (f(x_0) - f(x^\star) +
\frac{\mu}{2}\|x_0 - x^\star\|^2)$ for all $t \ge 0$. -/
theorem agmsc_essentialRate {μ L : ℝ} {f : E → ℝ} {x₀ : E} (xStar : E) {y : ℝ → E × E}
    (hf : SmoothStronglyConvex μ L f) (hμ : 0 < μ) (hL : 0 < L)
    (hy : IsOdeSolution (agmscVec μ (agmscEssentialScale L) f) (x₀, x₀) y)
    {t : ℝ} (ht : 0 ≤ t) :
    f (y t).1 - f xStar ≤ Real.exp (-Real.sqrt (μ / L) * t) *
      (f x₀ - f xStar + μ / 2 * ‖x₀ - xStar‖ ^ 2) := by
  have hrate := agmsc_rate xStar hf hμ (isTimeRescaling_agmscEssentialScale hL) hy ht
  have hexp : -Real.sqrt μ * agmscEssentialScale L t = -Real.sqrt (μ / L) * t := by
    rw [agmscEssentialScale_apply, Real.sqrt_div hμ.le L]
    ring
  rwa [hexp] at hrate

/-- Worst-case / essential rate $e^{-\sqrt{\mu / L}\, t} R$ of the $1$-essential strongly convex
AGM ODE `\eqref{agmsc}` on any objective class `ℱ` and initial set `𝒱` of diagonal points
$(x_0, x_0)$ with $f(x_0) - f(x^\star) + \frac{\mu}{2}\|x_0 - x^\star\|^2 \le R$ (L914, L930). -/
theorem isWorstCaseRate_agmsc {μ L R : ℝ} {xStar : E}
    {ℱ : Set (E → ℝ)} {𝒱 : Set (E × E)} {sol : (E → ℝ) → (E × E) → ℝ → (E × E)}
    (hμ : 0 < μ) (hL : 0 < L)
    (hℱ : ∀ f ∈ ℱ, SmoothStronglyConvex μ L f)
    (h𝒱 : ∀ f ∈ ℱ, ∀ y₀ ∈ 𝒱, y₀.1 = y₀.2 ∧ f y₀.1 - f xStar + μ / 2 * ‖y₀.1 - xStar‖ ^ 2 ≤ R)
    (hsol : ∀ f ∈ ℱ, ∀ y₀ ∈ 𝒱,
      IsOdeSolution (agmscVec μ (agmscEssentialScale L) f) y₀ (sol f y₀)) :
    IsWorstCaseRate ℱ 𝒱 sol (fun f y t ↦ f (y t).1 - f xStar)
      (essentialRate (fun t ↦ Real.exp (-Real.sqrt (μ / L) * t) * R) 1) := by
  rw [isWorstCaseRate_iff]
  intro f hf y₀ hy₀
  obtain ⟨hdiag, hR⟩ := h𝒱 f hf y₀ hy₀
  have hy₀_eq : y₀ = (y₀.1, y₀.1) := Prod.ext rfl hdiag.symm
  have hsol' : IsOdeSolution (agmscVec μ (agmscEssentialScale L) f) (y₀.1, y₀.1) (sol f y₀) :=
    hy₀_eq ▸ hsol f hf y₀ hy₀
  refine ⟨1, zero_lt_one, fun t ht ↦ ?_⟩
  have hrate := agmsc_essentialRate xStar (hℱ f hf) hμ hL hsol' (zero_le_one.trans ht)
  simp only [essentialRate_apply, div_one]
  exact hrate.trans (mul_le_mul_of_nonneg_left hR (Real.exp_pos _).le)

end AgmscRate

end Papers.arxiv_2512_23317
