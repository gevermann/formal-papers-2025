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
# Section 4.5: Triple Momentum Method (TMM) ODE

Formalization of Section 4.5 (L933–975) of Ushiyama, Sato, and Matsuo,
*"Essential Convergence Rates of Continuous-Time Models for Optimization Methods"*
(`arXiv:2512.23317`), using only standard Lean axioms:

* Rescaled first-order TMM ODE vector field `tmmVec` and its $1$-essential time rescaling
  `tmmEssentialScale μ L t = t / max (2 * √μ) (√(2 * L))`.
* Block operator decomposition `vecFieldJacobian_tmmVec`, spectral radius upper bound
  `vecFieldSpectralRadius_tmmVec_le` on $\mathcal{S}_{\mu, L}$, piecewise quadratic spectral
  attainment `vecFieldSpectralRadius_tmmVec_witness` (`quadObj L` when `2 * μ ≤ L`, `quadObj μ`
  when `L < 2 * μ`), and $1$-essentiality `isEssentialDynamics_tmm`.
* Self-contained Lyapunov convergence proof `tmm_rate` for the shifted iterate
  $\|x(t) + \frac{1}{2 \dot{\alpha}(t) \sqrt{\mu}} \dot{x}(t) - x^\star\|^2$, essential rates
  `tmm_essentialRate_le` / `tmm_essentialRate_gt`, worst-case rate `isWorstCaseRate_tmm`, and
  exponent comparison `tmm_agm_exponent_comparison` ($\sqrt{2\mu/L} = \sqrt{2}\sqrt{\mu/L}$).
* Repaired second-order ODE equivalence `tmm_essential_secondOrder_ode` and `tmm_of_secondOrder_ode`
  for $\ddot{x} + 3\sqrt{\mu / (2L)}\,\dot{x} + \frac{1}{L}\nabla f(x) = 0$, together with the
  Case 1 counterexample `tmm_secondOrder_ode_counterexample` refuting the literal equation in
  `arxiv.tex` L968.

## Source correspondence

* `arxiv.tex` Section 4.5 (L933–975): `tmmVec`, `tmmEssentialScale`, `tmmEssentialSlope`,
  `vecFieldJacobian_tmmVec`, `vecFieldSpectralRadius_tmmVec_le`,
  `vecFieldSpectralRadius_tmmVec_witness`, `isEssentialDynamics_tmm`, `tmm_rate`,
  `tmm_essentialRate_le`, `tmm_essentialRate_gt`, `isWorstCaseRate_tmm`,
  `tmm_agm_exponent_comparison`, `tmm_essential_secondOrder_ode`, `tmm_of_secondOrder_ode`,
  `tmm_secondOrder_ode_counterexample`.

## Formalization Notes

* `arxiv.tex` L968 prints the second-order reduction for `α(t) = t / √(2L)` as
  $\ddot{x} + \sqrt{2\mu/L}\,\dot{x} + \frac{1}{2L}\nabla f(x) = 0$. The true ODE satisfied by
  solutions of L938–939 is $\ddot{x} + 3\sqrt{\mu/(2L)}\,\dot{x} + \frac{1}{L}\nabla f(x) = 0$
  (`tmm_essential_secondOrder_ode`, `tmm_of_secondOrder_ode`), and
  `tmm_secondOrder_ode_counterexample` exhibits a concrete witness with `μ = 1`, `L = 2`,
  `f = quadObj 1` violating L968 everywhere.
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

/-! ### 2. Triple momentum ODE (`L938–939`) and essential time scale (`L945`) -/

section TmmDefinitions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Rescaled first-order ODE vector field for the Triple Momentum Method (Section 4.5, L938–939):
$\dot{x} = 2\dot{\alpha}(t)\sqrt{\mu}(v - x)$,
$\dot{v} = \dot{\alpha}(t)\sqrt{\mu}(x - v) - \frac{\dot{\alpha}(t)}{\sqrt{\mu}}\nabla f(x)$. -/
noncomputable def tmmVec (μ : ℝ) (α : ℝ → ℝ) (f : E → ℝ) (y : E × E) (t : ℝ) : E × E :=
  ((2 * deriv α t * Real.sqrt μ) • (y.2 - y.1),
    (deriv α t * Real.sqrt μ) • (y.1 - y.2) - (deriv α t / Real.sqrt μ) • gradient f y.1)

/-- Definitional unfolding of `tmmVec`. -/
theorem tmmVec_def (μ : ℝ) (α : ℝ → ℝ) (f : E → ℝ) :
    tmmVec μ α f = fun y t ↦
      ((2 * deriv α t * Real.sqrt μ) • (y.2 - y.1),
        (deriv α t * Real.sqrt μ) • (y.1 - y.2) -
          (deriv α t / Real.sqrt μ) • gradient f y.1) := by
  rfl

/-- Pointwise evaluation of `tmmVec`. -/
@[simp, grind =]
theorem tmmVec_apply (μ : ℝ) (α : ℝ → ℝ) (f : E → ℝ) (y : E × E) (t : ℝ) :
    tmmVec μ α f y t =
      ((2 * deriv α t * Real.sqrt μ) • (y.2 - y.1),
        (deriv α t * Real.sqrt μ) • (y.1 - y.2) -
          (deriv α t / Real.sqrt μ) • gradient f y.1) := by
  rfl

end TmmDefinitions

section TmmScale

/-- Essential time-rescaling $\alpha(t) = t / \max(2\sqrt{\mu}, \sqrt{2L})$ for TMM (L945). -/
noncomputable def tmmEssentialScale (μ L t : ℝ) : ℝ :=
  t / max (2 * Real.sqrt μ) (Real.sqrt (2 * L))

/-- Definitional unfolding of `tmmEssentialScale`. -/
theorem tmmEssentialScale_def (μ L : ℝ) :
    tmmEssentialScale μ L = fun t ↦ t / max (2 * Real.sqrt μ) (Real.sqrt (2 * L)) := by
  rfl

/-- Pointwise evaluation of `tmmEssentialScale`. -/
@[simp, grind =]
theorem tmmEssentialScale_apply (μ L t : ℝ) :
    tmmEssentialScale μ L t = t / max (2 * Real.sqrt μ) (Real.sqrt (2 * L)) := by
  rfl

/-- Essential scale slope $1 / \max(2\sqrt{\mu}, \sqrt{2L})$ for `tmmEssentialScale`. -/
noncomputable def tmmEssentialSlope (μ L : ℝ) : ℝ :=
  1 / max (2 * Real.sqrt μ) (Real.sqrt (2 * L))

/-- Definitional unfolding of `tmmEssentialSlope`. -/
theorem tmmEssentialSlope_def :
    tmmEssentialSlope = fun μ L : ℝ ↦ 1 / max (2 * Real.sqrt μ) (Real.sqrt (2 * L)) := by
  rfl

/-- Pointwise evaluation of `tmmEssentialSlope`. -/
@[simp, grind =]
theorem tmmEssentialSlope_apply (μ L : ℝ) :
    tmmEssentialSlope μ L = 1 / max (2 * Real.sqrt μ) (Real.sqrt (2 * L)) := by
  rfl

/-- `tmmEssentialSlope μ L` is strictly positive whenever `0 < μ` or `0 < L`. -/
theorem tmmEssentialSlope_pos {μ L : ℝ} (hμ : 0 < μ) : 0 < tmmEssentialSlope μ L := by
  rw [tmmEssentialSlope_apply]
  exact div_pos one_pos (lt_of_lt_of_le (mul_pos two_pos (Real.sqrt_pos.2 hμ)) (le_max_left _ _))

/-- Derivative of `tmmEssentialScale μ L` is constantly `tmmEssentialSlope μ L`. -/
theorem hasDerivAt_tmmEssentialScale (μ L t : ℝ) :
    HasDerivAt (tmmEssentialScale μ L) (tmmEssentialSlope μ L) t := by
  have h : tmmEssentialScale μ L = fun s ↦ s / max (2 * Real.sqrt μ) (Real.sqrt (2 * L)) := rfl
  rw [h, tmmEssentialSlope_apply, one_div]
  simpa [div_eq_mul_inv] using
    (hasDerivAt_id t).div_const (max (2 * Real.sqrt μ) (Real.sqrt (2 * L)))

/-- `deriv (tmmEssentialScale μ L) t = tmmEssentialSlope μ L`. -/
@[simp]
theorem deriv_tmmEssentialScale (μ L t : ℝ) :
    deriv (tmmEssentialScale μ L) t = tmmEssentialSlope μ L :=
  (hasDerivAt_tmmEssentialScale μ L t).deriv

/-- `tmmEssentialScale μ L` is a valid time-rescaling whenever `0 < μ`. -/
theorem isTimeRescaling_tmmEssentialScale {μ L : ℝ} (hμ : 0 < μ) :
    IsTimeRescaling (tmmEssentialScale μ L) := by
  have heq : tmmEssentialScale μ L = fun t ↦ tmmEssentialSlope μ L * t := by
    ext t
    simp [tmmEssentialScale_apply, tmmEssentialSlope_apply, div_eq_inv_mul, mul_comm]
  rw [heq]
  exact IsTimeRescaling.linear (tmmEssentialSlope_pos hμ)

/-- Regime `2 * μ ≤ L`: `max (2 * √μ) (√(2 * L)) = √(2 * L)`. -/
theorem max_tmm_eq_sqrt_two_L {μ L : ℝ} (hμ : 0 ≤ μ) (hle : 2 * μ ≤ L) :
    max (2 * Real.sqrt μ) (Real.sqrt (2 * L)) = Real.sqrt (2 * L) := by
  refine max_eq_right ?_
  refine Real.le_sqrt_of_sq_le ?_
  rw [mul_pow, Real.sq_sqrt hμ]
  linarith

/-- Regime `L < 2 * μ`: `max (2 * √μ) (√(2 * L)) = 2 * √μ`. -/
theorem max_tmm_eq_two_sqrt_mu {μ L : ℝ} (hμ : 0 ≤ μ) (hgt : L < 2 * μ) :
    max (2 * Real.sqrt μ) (Real.sqrt (2 * L)) = 2 * Real.sqrt μ := by
  refine max_eq_left ?_
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt hμ]
  linarith

end TmmScale

/-! ### 3. Jacobian, complexified spectrum, and $1$-essentiality -/

section TmmEssential

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Spatial Jacobian of `tmmVec μ α f` at `(y, t)` as a `blockTwoOp`. -/
theorem vecFieldJacobian_tmmVec {μ : ℝ} {α : ℝ → ℝ} {f : E → ℝ} {y : E × E} {t : ℝ}
    (hc2 : ContDiffAt ℝ 2 f y.1) :
    vecFieldJacobian (tmmVec μ α f) y t =
      blockTwoOp (TauCeti.hessianOperator f y.1).toLinearMap
        (-(2 * deriv α t * Real.sqrt μ)) (2 * deriv α t * Real.sqrt μ)
        (-(deriv α t / Real.sqrt μ)) (deriv α t * Real.sqrt μ)
        0 (-(deriv α t * Real.sqrt μ)) := by
  let a : ℝ := deriv α t * Real.sqrt μ
  let c₀ : ℝ := deriv α t / Real.sqrt μ
  let H := TauCeti.hessianOperator f y.1
  have h1 : HasFDerivAt (fun z : E × E ↦ (2 * a) • (z.2 - z.1))
      ((2 * a) • (ContinuousLinearMap.snd ℝ E E - ContinuousLinearMap.fst ℝ E E)) y :=
    (hasFDerivAt_snd.sub hasFDerivAt_fst).const_smul (2 * a)
  have h2a : HasFDerivAt (fun z : E × E ↦ a • (z.1 - z.2))
      (a • (ContinuousLinearMap.fst ℝ E E - ContinuousLinearMap.snd ℝ E E)) y :=
    (hasFDerivAt_fst.sub hasFDerivAt_snd).const_smul a
  have h2b : HasFDerivAt (fun z : E × E ↦ c₀ • gradient f z.1)
      (c₀ • (H.comp (ContinuousLinearMap.fst ℝ E E))) y :=
    (hc2.hasFDerivAt_gradient.comp y hasFDerivAt_fst).const_smul c₀
  have h2 := h2a.sub h2b
  have hprod : HasFDerivAt (fun z : E × E ↦ tmmVec μ α f z t)
      (((2 * a) • (ContinuousLinearMap.snd ℝ E E - ContinuousLinearMap.fst ℝ E E)).prod
        (a • (ContinuousLinearMap.fst ℝ E E - ContinuousLinearMap.snd ℝ E E) -
          c₀ • (H.comp (ContinuousLinearMap.fst ℝ E E)))) y := by
    have heq : (fun z : E × E ↦ tmmVec μ α f z t) =
        fun z : E × E ↦ ((2 * a) • (z.2 - z.1), a • (z.1 - z.2) - c₀ • gradient f z.1) := by
      ext z <;> simp [tmmVec_apply, a, c₀, mul_assoc]
    rw [heq]
    exact h1.prodMk h2
  rw [vecFieldJacobian_def, hprod.fderiv]
  refine LinearMap.ext fun ⟨dx, dv⟩ ↦ Prod.ext ?_ ?_
  · simp [blockTwoOp_apply, a, sub_eq_add_neg, add_comm, neg_smul, mul_assoc]
  · simp [blockTwoOp_apply, ContinuousLinearMap.coe_coe, sub_eq_add_neg,
      add_comm, add_left_comm, a, c₀, H]

private theorem tmm_charpoly_eq {z lam : ℂ} {d μ : ℝ} (hμ : 0 < μ)
    (hz : (z - ((-(2 * d * Real.sqrt μ) : ℝ) : ℂ)) *
        (z - (((-(d * Real.sqrt μ) : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * lam)) -
        ((2 * d * Real.sqrt μ : ℝ) : ℂ) *
          (((d * Real.sqrt μ : ℝ) : ℂ) + ((-(d / Real.sqrt μ) : ℝ) : ℂ) * lam) = 0) :
    z ^ 2 + 3 * (d : ℂ) * (Real.sqrt μ : ℂ) * z + 2 * (d : ℂ) ^ 2 * lam = 0 := by
  have hs_ne : (Real.sqrt μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hμ).ne'
  push_cast at hz ⊢
  field_simp [hs_ne] at hz ⊢
  linear_combination hz

private theorem tmm_charpoly_iff_of_pos {z lam : ℂ} {d μ : ℝ} (hμ : 0 < μ) (hd : d ≠ 0) :
    ((z - ((-(2 * d * Real.sqrt μ) : ℝ) : ℂ)) *
        (z - (((-(d * Real.sqrt μ) : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * lam)) -
        ((2 * d * Real.sqrt μ : ℝ) : ℂ) *
          (((d * Real.sqrt μ : ℝ) : ℂ) + ((-(d / Real.sqrt μ) : ℝ) : ℂ) * lam) = 0) ↔
      ((z / d) ^ 2 + 3 * (Real.sqrt μ : ℂ) * (z / d) + 2 * lam = 0) := by
  have hdC : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hd
  have hs_ne : (Real.sqrt μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hμ).ne'
  constructor
  · intro hz
    have hq := tmm_charpoly_eq hμ hz
    have hid : (d : ℂ) ^ 2 * ((z / d) ^ 2 + 3 * (Real.sqrt μ : ℂ) * (z / d) + 2 * lam) =
        z ^ 2 + 3 * (d : ℂ) * (Real.sqrt μ : ℂ) * z + 2 * (d : ℂ) ^ 2 * lam := by
      field_simp [hdC]
    rw [← hid, mul_eq_zero] at hq
    exact hq.resolve_left (pow_ne_zero 2 hdC)
  · intro hz
    have hq : z ^ 2 + 3 * (d : ℂ) * (Real.sqrt μ : ℂ) * z + 2 * (d : ℂ) ^ 2 * lam = 0 := by
      have hid : z ^ 2 + 3 * (d : ℂ) * (Real.sqrt μ : ℂ) * z + 2 * (d : ℂ) ^ 2 * lam =
          (d : ℂ) ^ 2 * ((z / d) ^ 2 + 3 * (Real.sqrt μ : ℂ) * (z / d) + 2 * lam) := by
        field_simp [hdC]
      rw [hid, hz, mul_zero]
    push_cast
    field_simp [hs_ne]
    linear_combination hq

/-- Spectral radius upper bound for `tmmVec μ α f` on $\mathcal{S}_{\mu, L}$ (L953–954):
$\rho(\partial g / \partial y) \le \dot{\alpha}(t) \max(2\sqrt{\mu}, \sqrt{2L})$ whenever
$\dot{\alpha}(t) \ge 0$. -/
theorem vecFieldSpectralRadius_tmmVec_le [FiniteDimensional ℝ E] {μ L : ℝ} {α : ℝ → ℝ}
    {f : E → ℝ} {y : E × E} {t : ℝ} (hμ : 0 < μ)
    (hf : SmoothStronglyConvex μ L f) (hc2 : ContDiffAt ℝ 2 f y.1) (hdα : 0 ≤ deriv α t) :
    vecFieldSpectralRadius (tmmVec μ α f) y t ≤
      deriv α t * max (2 * Real.sqrt μ) (Real.sqrt (2 * L)) := by
  have hbd_nn : 0 ≤ deriv α t * max (2 * Real.sqrt μ) (Real.sqrt (2 * L)) :=
    mul_nonneg hdα (le_trans (mul_nonneg two_pos.le (Real.sqrt_nonneg μ)) (le_max_left _ _))
  by_cases hnt : Nontrivial E
  · rw [vecFieldSpectralRadius_def, vecFieldJacobian_tmmVec hc2]
    refine linearSpectralRadius_le_of_forall_mem hbd_nn fun z hz ↦ ?_
    rw [mem_complexifiedSpectrum_blockTwoOp_iff] at hz
    obtain ⟨lam, hlam_spec, hquad⟩ := hz
    obtain ⟨him, hlow, hupp⟩ :=
      mem_complexifiedSpectrum_hessianOperator_mem_Icc hf hc2 hlam_spec
    have hlam_eq : lam = (lam.re : ℂ) := Complex.ext rfl (by simp [him])
    rw [hlam_eq] at hquad
    rcases hdα.eq_or_lt with hd0 | hd_pos
    · have hquad0 := tmm_charpoly_eq hμ hquad
      rw [← hd0] at hquad0
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_pow (by norm_num : 2 ≠ 0),
        add_zero, pow_eq_zero_iff (by norm_num : 2 ≠ 0)] at hquad0
      rw [hquad0, norm_zero]
      exact hbd_nn
    · have hq := (tmm_charpoly_iff_of_pos hμ hd_pos.ne').1 hquad
      have hw := norm_le_of_tmm_quadratic hμ.le hlow hupp hq
      have hnorm : ‖z / ((deriv α t : ℝ) : ℂ)‖ = ‖z‖ / deriv α t := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hdα]
      rw [hnorm, div_le_iff₀ hd_pos] at hw
      rwa [mul_comm (deriv α t)]
  · have : Subsingleton E := not_nontrivial_iff_subsingleton.1 hnt
    have hzero : vecFieldJacobian (tmmVec μ α f) y t = 0 := Subsingleton.elim _ _
    rw [vecFieldSpectralRadius_def, hzero, linearSpectralRadius_zero]
    exact hbd_nn

/-- Exact spectral radius attainment on `quadObj (if 2 * μ ≤ L then L else μ)` (L958–964):
under `tmmEssentialScale μ L`, $\rho(\partial g / \partial y) = 1$ everywhere. -/
theorem vecFieldSpectralRadius_tmmVec_witness [FiniteDimensional ℝ E] [Nontrivial E]
    {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) (y : E × E) (t : ℝ) :
    let q : E → ℝ := if 2 * μ ≤ L then quadObj L else quadObj μ
    vecFieldSpectralRadius (tmmVec μ (tmmEssentialScale μ L) q) y t = 1 := by
  intro q
  have hL : 0 < L := hμ.trans_le hμL
  let c : ℝ := if 2 * μ ≤ L then L else μ
  have hc_eq : q = quadObj (E := E) c := by simp only [q, c]; split_ifs <;> rfl
  have hc_mem : μ ≤ c ∧ c ≤ L := by
    simp only [c]; split_ifs with h
    · exact ⟨hμL, le_rfl⟩
    · exact ⟨le_rfl, hμL⟩
  have hc_pos : 0 < c := hμ.trans_le hc_mem.1
  rw [hc_eq]
  let d : ℝ := tmmEssentialSlope μ L
  have hd_pos : 0 < d := tmmEssentialSlope_pos hμ
  have hc2 : ContDiffAt ℝ 2 (quadObj (E := E) c) y.1 := (quadObj_contDiff c).contDiffAt
  have hle1 : vecFieldSpectralRadius (tmmVec μ (tmmEssentialScale μ L) (quadObj (E := E) c)) y t ≤
      1 := by
    have hq_sc : SmoothStronglyConvex μ L (quadObj (E := E) c) :=
      quadObj_smoothStronglyConvex hc_pos.le hc_mem.1 hc_mem.2
    have hbd := vecFieldSpectralRadius_tmmVec_le (y := y) (t := t) hμ hq_sc hc2
      (by rw [deriv_tmmEssentialScale]; exact hd_pos.le)
    rw [deriv_tmmEssentialScale, tmmEssentialSlope_apply,
      Real.sqrt_mul (by norm_num) L] at hbd
    have hmax : max (2 * Real.sqrt μ) (Real.sqrt 2 * Real.sqrt L) ≠ 0 := by positivity
    simpa [inv_mul_cancel₀ hmax] using hbd
  refine le_antisymm hle1 ?_
  have hc_spec : (c : ℂ) ∈ Dynamics.complexifiedSpectrum
      (TauCeti.hessianOperator (quadObj (E := E) c) y.1).toLinearMap := by
    rw [quadObj_hessianOperator]
    exact mem_complexifiedSpectrum_smul_id c
  rw [vecFieldSpectralRadius_def, vecFieldJacobian_tmmVec hc2, deriv_tmmEssentialScale]
  change 1 ≤ linearSpectralRadius
    (blockTwoOp (TauCeti.hessianOperator (quadObj (E := E) c) y.1).toLinearMap
      (-(2 * d * Real.sqrt μ)) (2 * d * Real.sqrt μ) (-(d / Real.sqrt μ)) (d * Real.sqrt μ)
      0 (-(d * Real.sqrt μ)))
  by_cases hreg : 2 * μ ≤ L
  · have hc_val : c = L := by simp only [c, hreg, ↓reduceIte]
    have h9μ_8L : 0 < 8 * L - 9 * μ := by linarith [hμ, hreg]
    let w₀ : ℂ := ((-3 * Real.sqrt μ / 2 : ℝ) : ℂ) +
      ((Real.sqrt (8 * L - 9 * μ) / 2 : ℝ) : ℂ) * Complex.I
    have hw₀_poly : w₀ ^ 2 + 3 * (Real.sqrt μ : ℂ) * w₀ + 2 * (c : ℂ) = 0 := by
      have hmu_sq : (Real.sqrt μ : ℂ) ^ 2 = (μ : ℂ) := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt hμ.le]
      have hdisc_sq : (Real.sqrt (8 * L - 9 * μ) : ℂ) ^ 2 = ((8 * L - 9 * μ : ℝ) : ℂ) := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt h9μ_8L.le]
      have h1 : (2 * w₀ + 3 * (Real.sqrt μ : ℂ)) ^ 2 = -((8 * L - 9 * μ : ℝ) : ℂ) := by
        have hw : 2 * w₀ + 3 * (Real.sqrt μ : ℂ) =
            (Real.sqrt (8 * L - 9 * μ) : ℂ) * Complex.I := by
          simp only [w₀]; push_cast; ring
        rw [hw, mul_pow, Complex.I_sq, hdisc_sq]; ring
      rw [hc_val]
      push_cast at h1 ⊢
      linear_combination (h1 - 9 * hmu_sq) / 4
    have hw₀_norm : ‖w₀‖ = Real.sqrt (2 * L) := by
      have hsq : ‖w₀‖ ^ 2 = 2 * L := by
        rw [← Complex.normSq_eq_norm_sq]
        simp only [w₀, Complex.normSq_add_mul_I]
        rw [div_pow, div_pow, mul_pow, neg_sq, Real.sq_sqrt hμ.le, Real.sq_sqrt h9μ_8L.le]
        ring
      rw [← Real.sqrt_sq (norm_nonneg w₀), hsq]
    let z₀ : ℂ := (d : ℂ) * w₀
    have hz₀_mem : z₀ ∈ Dynamics.complexifiedSpectrum
        (blockTwoOp (TauCeti.hessianOperator (quadObj (E := E) c) y.1).toLinearMap
          (-(2 * d * Real.sqrt μ)) (2 * d * Real.sqrt μ)
          (-(d / Real.sqrt μ)) (d * Real.sqrt μ) 0 (-(d * Real.sqrt μ))) := by
      rw [mem_complexifiedSpectrum_blockTwoOp_iff]
      refine ⟨(c : ℂ), hc_spec, (tmm_charpoly_iff_of_pos hμ hd_pos.ne').2 ?_⟩
      have hzd : z₀ / (d : ℂ) = w₀ := by
        simp only [z₀]; exact mul_div_cancel_left₀ w₀ (Complex.ofReal_ne_zero.2 hd_pos.ne')
      rwa [hzd]
    have hz₀_norm : ‖z₀‖ = 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hd_pos.le, hw₀_norm]
      simp only [d, tmmEssentialSlope_apply, max_tmm_eq_sqrt_two_L hμ.le hreg]
      have hs : Real.sqrt (2 * L) ≠ 0 := (Real.sqrt_pos.2 (mul_pos two_pos hL)).ne'
      field_simp [hs]
    exact le_linearSpectralRadius_of_mem hz₀_mem hz₀_norm.ge
  · have hc_val : c = μ := by simp only [c, hreg, ↓reduceIte]
    have hgt : L < 2 * μ := lt_of_not_ge hreg
    let w₀ : ℂ := ((-2 * Real.sqrt μ : ℝ) : ℂ)
    have hw₀_poly : w₀ ^ 2 + 3 * (Real.sqrt μ : ℂ) * w₀ + 2 * (c : ℂ) = 0 := by
      have hmu_sq : (Real.sqrt μ : ℂ) ^ 2 = (μ : ℂ) := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt hμ.le]
      rw [hc_val]
      simp only [w₀]
      push_cast
      linear_combination (-2 : ℂ) * hmu_sq
    have hw₀_norm : ‖w₀‖ = 2 * Real.sqrt μ := by
      rw [Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonpos (by linarith [Real.sqrt_nonneg μ])]
      ring
    let z₀ : ℂ := (d : ℂ) * w₀
    have hz₀_mem : z₀ ∈ Dynamics.complexifiedSpectrum
        (blockTwoOp (TauCeti.hessianOperator (quadObj (E := E) c) y.1).toLinearMap
          (-(2 * d * Real.sqrt μ)) (2 * d * Real.sqrt μ)
          (-(d / Real.sqrt μ)) (d * Real.sqrt μ) 0 (-(d * Real.sqrt μ))) := by
      rw [mem_complexifiedSpectrum_blockTwoOp_iff]
      refine ⟨(c : ℂ), hc_spec, (tmm_charpoly_iff_of_pos hμ hd_pos.ne').2 ?_⟩
      have hzd : z₀ / (d : ℂ) = w₀ := by
        simp only [z₀]; exact mul_div_cancel_left₀ w₀ (Complex.ofReal_ne_zero.2 hd_pos.ne')
      rwa [hzd]
    have hz₀_norm : ‖z₀‖ = 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hd_pos.le, hw₀_norm]
      simp only [d, tmmEssentialSlope_apply, max_tmm_eq_two_sqrt_mu hμ.le hgt]
      have hs : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.2 hμ).ne'
      field_simp [hs]
    exact le_linearSpectralRadius_of_mem hz₀_mem hz₀_norm.ge

/-- Section 4.5 (L945–964): under `tmmEssentialScale μ L`, the TMM ODE is $1$-essential on
$\mathcal{S}_{\mu, L} \cap C^2$ whenever $0 < \mu \le L$. -/
theorem isEssentialDynamics_tmm [FiniteDimensional ℝ E] [Nontrivial E]
    {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) {𝒱 : Set (E × E)} (h𝒱 : 𝒱.Nonempty)
    (sol : (E → ℝ) → (E × E) → ℝ → (E × E)) :
    IsEssentialDynamics {f : E → ℝ | SmoothStronglyConvex μ L f ∧ ContDiff ℝ 2 f} 𝒱
      (tmmVec μ (tmmEssentialScale μ L)) sol 1 := by
  let ℱ : Set (E → ℝ) := {f : E → ℝ | SmoothStronglyConvex μ L f ∧ ContDiff ℝ 2 f}
  obtain ⟨y₀, hy₀⟩ := h𝒱
  let q : E → ℝ := if 2 * μ ≤ L then quadObj L else quadObj μ
  have hq_mem : q ∈ ℱ := by
    simp only [q]
    split_ifs
    · exact ⟨quadObj_smoothStronglyConvex (hμ.le.trans hμL) hμL le_rfl, quadObj_contDiff L⟩
    · exact ⟨quadObj_smoothStronglyConvex hμ.le le_rfl hμL, quadObj_contDiff μ⟩
  have hq_rad : ∀ t : ℝ,
      vecFieldSpectralRadius (tmmVec μ (tmmEssentialScale μ L) q) (sol q y₀ t) t = 1 :=
    fun t ↦ vecFieldSpectralRadius_tmmVec_witness hμ hμL (sol q y₀ t) t
  have hq_conv : (q, y₀) ∈ convergingDomain ℱ 𝒱 (tmmVec μ (tmmEssentialScale μ L)) sol := by
    rw [mem_convergingDomain_iff]
    exact ⟨hq_mem, hy₀, 1, by simp only [hq_rad]; exact tendsto_const_nhds⟩
  refine isEssentialDynamics_of_ub_of_lb zero_lt_one ⟨(q, y₀), hq_conv⟩ ?_ ?_
  · intro f hf x₀ _
    refine Filter.limsup_le_of_le (by isBoundedDefault) (Filter.Eventually.of_forall fun t ↦ ?_)
    have hd : 0 ≤ deriv (tmmEssentialScale μ L) t := by
      rw [deriv_tmmEssentialScale]; exact (tmmEssentialSlope_pos hμ).le
    have hle := vecFieldSpectralRadius_tmmVec_le (y := sol f x₀ t) hμ hf.1 hf.2.contDiffAt hd
    rw [deriv_tmmEssentialScale, tmmEssentialSlope_apply] at hle
    have hmax : max (2 * Real.sqrt μ) (Real.sqrt (2 * L)) ≠ 0 :=
      (lt_of_lt_of_le (mul_pos two_pos (Real.sqrt_pos.2 hμ)) (le_max_left _ _)).ne'
    rw [one_div_mul_cancel hmax] at hle
    exact ENNReal.ofReal_le_ofReal hle
  · refine le_iSup₂_of_le (q, y₀) hq_conv ?_
    simp only [hq_rad, Filter.limsup_const, le_rfl]

end TmmEssential

/-! ### 4. Convergence rate and repaired second-order ODE (L943, L966–975) -/

section TmmRate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Convergence rate of the TMM ODE (Section 4.5, L943): for any solution `y = (x, v)` starting at
`(x₀, x₀)` with `f ∈ \mathcal{S}_{\mu, L}` (`μ > 0`), global minimizer `xStar`, and time
rescaling `α`:
$\|v(t) - x^\star\|^2 \le e^{-2\sqrt{\mu}\alpha(t)} (\frac{1}{\mu}(f(x_0) - f^\star) +
\frac{1}{2}\|x_0 - x^\star\|^2)$ for all `t ≥ 0`, and for all `t > 0`,
$x(t) + \frac{1}{2\dot{\alpha}(t)\sqrt{\mu}} \dot{x}(t) = v(t)$. -/
theorem tmm_rate {μ L : ℝ} {α : ℝ → ℝ} {f : E → ℝ} {x₀ xStar : E} {y : ℝ → E × E}
    (hf : SmoothStronglyConvex μ L f) (hμ : 0 < μ) (hmin : IsMinOn f Set.univ xStar)
    (hα : IsTimeRescaling α) (hy : IsOdeSolution (tmmVec μ α f) (x₀, x₀) y) :
    (∀ t ≥ 0, ‖(y t).2 - xStar‖ ^ 2 ≤ Real.exp (-2 * Real.sqrt μ * α t) *
      (1 / μ * (f x₀ - f xStar) + 1 / 2 * ‖x₀ - xStar‖ ^ 2)) ∧
    (∀ t > 0, (y t).1 + (1 / (2 * deriv α t * Real.sqrt μ)) • deriv (fun s ↦ (y s).1) t =
      (y t).2 ∧
      ‖(y t).1 + (1 / (2 * deriv α t * Real.sqrt μ)) • deriv (fun s ↦ (y s).1) t - xStar‖ ^ 2 ≤
        Real.exp (-2 * Real.sqrt μ * α t) *
          (1 / μ * (f x₀ - f xStar) + 1 / 2 * ‖x₀ - xStar‖ ^ 2)) := by
  have hmain : ∀ t ≥ 0, ‖(y t).2 - xStar‖ ^ 2 ≤ Real.exp (-2 * Real.sqrt μ * α t) *
      (1 / μ * (f x₀ - f xStar) + 1 / 2 * ‖x₀ - xStar‖ ^ 2) := by
    intro t ht
    let W : ℝ → ℝ := fun s ↦ 1 / μ * (f (y s).1 - f xStar) + ‖(y s).2 - xStar‖ ^ 2 -
      1 / 2 * ‖(y s).1 - xStar‖ ^ 2
    let V : ℝ → ℝ := fun s ↦ Real.exp (2 * Real.sqrt μ * α s) * W s
    have hy_cont : ContinuousOn y (Set.Ici 0) := continuousOn_Ici_of_isOdeSolution hy
    have hx_cont : ContinuousOn (fun s ↦ (y s).1) (Set.Ici 0) :=
      continuous_fst.comp_continuousOn hy_cont
    have hv_cont : ContinuousOn (fun s ↦ (y s).2) (Set.Ici 0) :=
      continuous_snd.comp_continuousOn hy_cont
    have hf_cont : Continuous f := continuous_of_hasLipschitzGrad hf.hasLipschitzGrad
    have hW_cont : ContinuousOn W (Set.Ici 0) :=
      ((continuousOn_const.mul ((hf_cont.comp_continuousOn hx_cont).sub continuousOn_const)).add
        ((hv_cont.sub continuousOn_const).norm.pow 2)).sub
        (continuousOn_const.mul ((hx_cont.sub continuousOn_const).norm.pow 2))
    have hV_cont : ContinuousOn V (Set.Ici 0) :=
      (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hα.continuousOn)).mul hW_cont
    have hV_deriv : ∀ s > 0, HasDerivAt V
        (Real.exp (2 * Real.sqrt μ * α s) * (2 * deriv α s / Real.sqrt μ) *
          (f (y s).1 + ⟪gradient f (y s).1, xStar - (y s).1⟫ +
            μ / 2 * ‖xStar - (y s).1‖ ^ 2 - f xStar)) s := by
      intro s hs
      let d : ℝ := deriv α s
      let m : ℝ := Real.sqrt μ
      let u : E := (y s).1 - xStar
      let w : E := (y s).2 - xStar
      let g : E := gradient f (y s).1
      have hdα : HasDerivAt α d s := (hα.differentiableAt_pos hs).hasDerivAt
      have hdexp : HasDerivAt (fun r ↦ Real.exp (2 * m * α r))
          (Real.exp (2 * m * α s) * (2 * m * d)) s :=
        (hdα.const_mul (2 * m)).exp
      have hdy := hasDerivAt_of_isOdeSolution hy hs
      have hdx : HasDerivAt (fun r ↦ (y r).1) ((2 * d * m) • (w - u)) s := by
        have h := hasDerivAt_fst_of_prod hdy
        simpa [tmmVec_apply, d, m, u, w, sub_sub_sub_cancel_right] using h
      have hdv : HasDerivAt (fun r ↦ (y r).2) ((d * m) • (u - w) - (d / m) • g) s := by
        have h := hasDerivAt_snd_of_prod hdy
        simpa [tmmVec_apply, d, m, u, w, g, sub_sub_sub_cancel_right] using h
      have hdf : HasDerivAt (fun r ↦ 1 / μ * (f (y r).1 - f xStar))
          (1 / μ * ⟪g, (2 * d * m) • (w - u)⟫) s :=
        ((hasDerivAt_comp_hasLipschitzGrad hf.hasLipschitzGrad hdx).sub_const (f xStar)).const_mul
          (1 / μ)
      have hdw2 : HasDerivAt (fun r ↦ ‖(y r).2 - xStar‖ ^ 2)
          (2 * ⟪w, (d * m) • (u - w) - (d / m) • g⟫) s := by
        have h1 := (hasDerivAt_half_norm_sub_sq hdv xStar).const_mul 2
        convert h1 using 1
        ext r; ring
      have hdu2 : HasDerivAt (fun r ↦ 1 / 2 * ‖(y r).1 - xStar‖ ^ 2)
          ⟪u, (2 * d * m) • (w - u)⟫ s :=
        hasDerivAt_half_norm_sub_sq hdx xStar
      have hW_deriv := (hdf.add hdw2).sub hdu2
      have hprod := hdexp.mul hW_deriv
      convert hprod using 1
      have hm_ne : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.2 hμ).ne'
      have hxsz : xStar - (y s).1 = -u := by simp only [u]; abel
      have hnx : ‖xStar - (y s).1‖ ^ 2 = ‖u‖ ^ 2 := norm_sub_rev xStar (y s).1 ▸ rfl
      rw [hnx, hxsz, inner_neg_right]
      dsimp only [W, g, d, m]
      simp only [Pi.add_apply, Pi.sub_apply, inner_sub_right, inner_smul_right,
        real_inner_comm w u, real_inner_comm w (gradient f (y s).1), real_inner_self_eq_norm_sq]
      field_simp [hm_ne, hμ.ne']
      rw [Real.sq_sqrt hμ.le]
      ring
    have hVt_le : V t ≤ V 0 := by
      refine lyapunov_le_zero hV_cont hV_deriv (fun s hs ↦ ?_) ht
      have hsc : f (y s).1 + ⟪gradient f (y s).1, xStar - (y s).1⟫ +
          μ / 2 * ‖xStar - (y s).1‖ ^ 2 - f xStar ≤ 0 := by
        linarith [hf.add_inner_add_half_le (y s).1 xStar]
      have hnn : 0 ≤ Real.exp (2 * Real.sqrt μ * α s) * (2 * deriv α s / Real.sqrt μ) := by
        have hdα := (hα.deriv_pos hs).le
        positivity
      exact mul_nonpos_of_nonneg_of_nonpos hnn hsc
    have hV0 : V 0 = 1 / μ * (f x₀ - f xStar) + 1 / 2 * ‖x₀ - xStar‖ ^ 2 := by
      simp only [V, W, hα.map_zero, (isOdeSolution_iff.1 hy).1, mul_zero, Real.exp_zero, one_mul]
      ring
    have hnorm_le_W : ‖(y t).2 - xStar‖ ^ 2 ≤ W t := by
      have hgrow := hf.half_mul_norm_sub_sq_le_of_isMin hmin (y t).1
      have hsub : 0 ≤ 1 / μ * (f (y t).1 - f xStar) - 1 / 2 * ‖(y t).1 - xStar‖ ^ 2 := by
        rw [sub_nonneg, ← mul_le_mul_iff_right₀ hμ]
        calc
          μ * (1 / 2 * ‖(y t).1 - xStar‖ ^ 2) = μ / 2 * ‖(y t).1 - xStar‖ ^ 2 := by ring
          _ ≤ f (y t).1 - f xStar := hgrow
          _ = μ * (1 / μ * (f (y t).1 - f xStar)) := by field_simp [hμ.ne']
      dsimp only [W]
      linarith
    have hW_le : Real.exp (2 * Real.sqrt μ * α t) * W t ≤
        1 / μ * (f x₀ - f xStar) + 1 / 2 * ‖x₀ - xStar‖ ^ 2 :=
      hVt_le.trans_eq hV0
    have hmul := mul_le_mul_of_nonneg_left hW_le (Real.exp_pos (-2 * Real.sqrt μ * α t)).le
    have hexp_cancel : Real.exp (-2 * Real.sqrt μ * α t) *
        (Real.exp (2 * Real.sqrt μ * α t) * W t) = W t := by
      rw [← mul_assoc, ← Real.exp_add]
      have h0 : -2 * Real.sqrt μ * α t + 2 * Real.sqrt μ * α t = 0 := by ring
      rw [h0, Real.exp_zero, one_mul]
    rw [hexp_cancel] at hmul
    exact hnorm_le_W.trans hmul
  refine ⟨hmain, fun t ht ↦ ?_⟩
  have hdx : deriv (fun s ↦ (y s).1) t = (2 * deriv α t * Real.sqrt μ) • ((y t).2 - (y t).1) := by
    have h := (hasDerivAt_fst_of_prod (hasDerivAt_of_isOdeSolution hy ht)).deriv
    simpa [tmmVec_apply] using h
  have hd_ne : deriv α t ≠ 0 := (hα.deriv_pos ht).ne'
  have hs_ne : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.2 hμ).ne'
  have hshift : (y t).1 + (1 / (2 * deriv α t * Real.sqrt μ)) • deriv (fun s ↦ (y s).1) t =
      (y t).2 := by
    rw [hdx, smul_smul, one_div_mul_cancel (by positivity), one_smul, add_sub_cancel]
  exact ⟨hshift, hshift ▸ hmain t ht.le⟩

/-- Essential rate of TMM in the `2 * μ ≤ L` regime ($\alpha(t) = t / \sqrt{2L}$, L970):
$\|x(t) + \sqrt{L / (2\mu)}\,\dot{x}(t) - x^\star\|^2 \le
e^{-\sqrt{2\mu/L}\, t} (\frac{1}{\mu}(f(x_0) - f^\star) + \frac{1}{2}\|x_0 - x^\star\|^2)$
for all `t > 0`. -/
theorem tmm_essentialRate_le {μ L : ℝ} {f : E → ℝ} {x₀ xStar : E} {y : ℝ → E × E}
    (hf : SmoothStronglyConvex μ L f) (hμ : 0 < μ) (hle : 2 * μ ≤ L)
    (hmin : IsMinOn f Set.univ xStar)
    (hy : IsOdeSolution (tmmVec μ (tmmEssentialScale μ L) f) (x₀, x₀) y)
    {t : ℝ} (ht : 0 < t) :
    ‖(y t).1 + Real.sqrt (L / (2 * μ)) • deriv (fun s ↦ (y s).1) t - xStar‖ ^ 2 ≤
      Real.exp (-Real.sqrt (2 * μ / L) * t) *
        (1 / μ * (f x₀ - f xStar) + 1 / 2 * ‖x₀ - xStar‖ ^ 2) := by
  have hL : 0 < L := lt_of_lt_of_le (by positivity) hle
  have hmax := max_tmm_eq_sqrt_two_L hμ.le hle
  have hs2L : Real.sqrt (2 * L) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have hcoeff :
      1 / (2 * deriv (tmmEssentialScale μ L) t * Real.sqrt μ) = Real.sqrt (L / (2 * μ)) := by
    rw [deriv_tmmEssentialScale, tmmEssentialSlope_apply, hmax]
    have h2 : (2 : ℝ) * Real.sqrt μ = Real.sqrt (4 * μ) := by
      rw [show (4 : ℝ) * μ = 2 ^ 2 * μ by ring, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by norm_num)]
    calc
      1 / (2 * (1 / Real.sqrt (2 * L)) * Real.sqrt μ)
          = Real.sqrt (2 * L) / (2 * Real.sqrt μ) := by field_simp [hs2L]
      _ = Real.sqrt (2 * L) / Real.sqrt (4 * μ) := by rw [h2]
      _ = Real.sqrt ((2 * L) / (4 * μ)) := (Real.sqrt_div (by positivity) (4 * μ)).symm
      _ = Real.sqrt (L / (2 * μ)) := by congr 1; ring
  have hexp : -2 * Real.sqrt μ * tmmEssentialScale μ L t = -Real.sqrt (2 * μ / L) * t := by
    rw [tmmEssentialScale_apply, hmax, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) L]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
    have hsL : Real.sqrt L ≠ 0 := (Real.sqrt_pos.2 hL).ne'
    calc
      -2 * Real.sqrt μ * (t / (Real.sqrt 2 * Real.sqrt L))
          = -((Real.sqrt 2 * Real.sqrt μ) / Real.sqrt L) * t := by
            field_simp [hs2, hsL]
            nlinarith [h2]
      _ = -(Real.sqrt (2 * μ) / Real.sqrt L) * t := by
            rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) μ]
      _ = -Real.sqrt (2 * μ / L) * t := by rw [Real.sqrt_div (by positivity) L]
  have hrate := (tmm_rate hf hμ hmin (isTimeRescaling_tmmEssentialScale hμ) hy).2 t ht
  rw [hcoeff, hexp] at hrate
  exact hrate.2

/-- Essential rate of TMM in the `L < 2 * μ` regime ($\alpha(t) = t / (2\sqrt{\mu})$):
$\|x(t) + \dot{x}(t) - x^\star\|^2 \le
e^{-t} (\frac{1}{\mu}(f(x_0) - f^\star) + \frac{1}{2}\|x_0 - x^\star\|^2)$ for `t > 0`. -/
theorem tmm_essentialRate_gt {μ L : ℝ} {f : E → ℝ} {x₀ xStar : E} {y : ℝ → E × E}
    (hf : SmoothStronglyConvex μ L f) (hμ : 0 < μ) (hgt : L < 2 * μ)
    (hmin : IsMinOn f Set.univ xStar)
    (hy : IsOdeSolution (tmmVec μ (tmmEssentialScale μ L) f) (x₀, x₀) y)
    {t : ℝ} (ht : 0 < t) :
    ‖(y t).1 + deriv (fun s ↦ (y s).1) t - xStar‖ ^ 2 ≤
      Real.exp (-t) * (1 / μ * (f x₀ - f xStar) + 1 / 2 * ‖x₀ - xStar‖ ^ 2) := by
  have hmax := max_tmm_eq_two_sqrt_mu hμ.le hgt
  have hs : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.2 hμ).ne'
  have hcoeff : 1 / (2 * deriv (tmmEssentialScale μ L) t * Real.sqrt μ) = 1 := by
    rw [deriv_tmmEssentialScale, tmmEssentialSlope_apply, hmax]
    field_simp [hs]
  have hexp : -2 * Real.sqrt μ * tmmEssentialScale μ L t = -t := by
    rw [tmmEssentialScale_apply, hmax]
    field_simp [hs]
  have hrate := (tmm_rate hf hμ hmin (isTimeRescaling_tmmEssentialScale hμ) hy).2 t ht
  rw [hcoeff, one_smul, hexp] at hrate
  exact hrate.2

/-- Worst-case / essential rate $e^{-\sqrt{2\mu/L}\,t} (R / \mu)$ of the $1$-essential TMM ODE
when `2 * μ ≤ L` (L942, L970). -/
theorem isWorstCaseRate_tmm {μ L R : ℝ} {xStar : E}
    {ℱ : Set (E → ℝ)} {𝒱 : Set (E × E)} {sol : (E → ℝ) → (E × E) → ℝ → (E × E)}
    (hμ : 0 < μ) (hle : 2 * μ ≤ L)
    (hℱ : ∀ f ∈ ℱ, SmoothStronglyConvex μ L f ∧ IsMinOn f Set.univ xStar)
    (h𝒱 : ∀ f ∈ ℱ, ∀ y₀ ∈ 𝒱, y₀.1 = y₀.2 ∧ f y₀.1 - f xStar + μ / 2 * ‖y₀.1 - xStar‖ ^ 2 ≤ R)
    (hsol : ∀ f ∈ ℱ, ∀ y₀ ∈ 𝒱,
      IsOdeSolution (tmmVec μ (tmmEssentialScale μ L) f) y₀ (sol f y₀)) :
    IsWorstCaseRate ℱ 𝒱 sol
      (fun _f y t ↦
        ‖(y t).1 + Real.sqrt (L / (2 * μ)) • deriv (fun s ↦ (y s).1) t - xStar‖ ^ 2)
      (essentialRate (fun t ↦ Real.exp (-Real.sqrt (2 * μ / L) * t) * (R / μ)) 1) := by
  rw [isWorstCaseRate_iff]
  intro f hf y₀ hy₀
  obtain ⟨hdiag, hR⟩ := h𝒱 f hf y₀ hy₀
  have hy₀_eq : y₀ = (y₀.1, y₀.1) := Prod.ext rfl hdiag.symm
  have hsol' : IsOdeSolution (tmmVec μ (tmmEssentialScale μ L) f) (y₀.1, y₀.1) (sol f y₀) :=
    hy₀_eq ▸ hsol f hf y₀ hy₀
  refine ⟨1, zero_lt_one, fun t ht ↦ ?_⟩
  have hrate := tmm_essentialRate_le (hℱ f hf).1 hμ hle (hℱ f hf).2 hsol' (zero_lt_one.trans_le ht)
  have hR_div : 1 / μ * (f y₀.1 - f xStar) + 1 / 2 * ‖y₀.1 - xStar‖ ^ 2 ≤ R / μ := by
    rw [show 1 / μ * (f y₀.1 - f xStar) + 1 / 2 * ‖y₀.1 - xStar‖ ^ 2 =
        (f y₀.1 - f xStar + μ / 2 * ‖y₀.1 - xStar‖ ^ 2) / μ by field_simp [hμ.ne']]
    exact div_le_div_of_nonneg_right hR hμ.le
  simp only [essentialRate_apply, div_one]
  exact hrate.trans (mul_le_mul_of_nonneg_left hR_div (Real.exp_pos _).le)

/-- Exponent comparison (L972–973): TMM's essential exponential rate constant
$\sqrt{2\mu/L}$ equals $\sqrt{2}\sqrt{\mu/L}$, strictly faster than AGM's $\sqrt{\mu/L}$ by
$\sqrt{2}$, while discrete TMM's $2\sqrt{\mu/L}$ is faster by another factor of $\sqrt{2}$. -/
theorem tmm_agm_exponent_comparison {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L) :
    Real.sqrt (2 * μ / L) = Real.sqrt 2 * Real.sqrt (μ / L) ∧
      2 * Real.sqrt (μ / L) = Real.sqrt 2 * Real.sqrt (2 * μ / L) ∧
      Real.sqrt (μ / L) < Real.sqrt (2 * μ / L) := by
  have h1 : Real.sqrt (2 * μ / L) = Real.sqrt 2 * Real.sqrt (μ / L) := by
    rw [show 2 * μ / L = 2 * (μ / L) by ring, Real.sqrt_mul (by norm_num)]
  have h2 : 2 * Real.sqrt (μ / L) = Real.sqrt 2 * Real.sqrt (2 * μ / L) := by
    rw [h1, ← mul_assoc, Real.mul_self_sqrt (by norm_num)]
  have h3 : Real.sqrt (μ / L) < Real.sqrt (2 * μ / L) := by
    rw [mul_div_assoc]
    exact Real.sqrt_lt_sqrt (div_pos hμ hL).le (by linarith [div_pos hμ hL])
  exact ⟨h1, h2, h3⟩

/-- **Repaired second-order ODE for TMM** (`arxiv.tex` L968 erratum repair): when `2 * μ ≤ L`,
any solution `y = (x, v)` of `tmmVec μ (tmmEssentialScale μ L) f` satisfies
$\ddot{x} + 3\sqrt{\mu / (2L)}\,\dot{x} + \frac{1}{L}\nabla f(x) = 0$ for all `t > 0`. -/
theorem tmm_essential_secondOrder_ode {μ L : ℝ} (hμ : 0 < μ) (hle : 2 * μ ≤ L)
    {f : E → ℝ} {y₀ : E × E} {y : ℝ → E × E}
    (hy : IsOdeSolution (tmmVec μ (tmmEssentialScale μ L) f) y₀ y) {t : ℝ} (ht : 0 < t) :
    deriv (deriv (fun s ↦ (y s).1)) t + (3 * Real.sqrt (μ / (2 * L))) • deriv (fun s ↦ (y s).1) t +
      (1 / L) • gradient f (y t).1 = 0 := by
  have hL : 0 < L := lt_of_lt_of_le (by positivity) hle
  have hmax := max_tmm_eq_sqrt_two_L hμ.le hle
  let c : ℝ := Real.sqrt (μ / (2 * L))
  have hc_eq : Real.sqrt μ / Real.sqrt (2 * L) = c := (Real.sqrt_div hμ.le (2 * L)).symm
  have hxy : ∀ s > 0, HasDerivAt (fun u ↦ (y u).1) ((2 * c) • ((y s).2 - (y s).1)) s := by
    intro s hs
    have hdy := hasDerivAt_fst_of_prod (hasDerivAt_of_isOdeSolution hy hs)
    rw [tmmVec_apply, deriv_tmmEssentialScale, tmmEssentialSlope_apply, hmax, mul_assoc,
      one_div_mul_eq_div, hc_eq] at hdy
    exact hdy
  have hvy : ∀ s > 0, HasDerivAt (fun u ↦ (y u).2)
      (c • ((y s).1 - (y s).2) -
        (1 / (Real.sqrt (2 * L) * Real.sqrt μ)) • gradient f (y s).1) s := by
    intro s hs
    have hdy := hasDerivAt_snd_of_prod (hasDerivAt_of_isOdeSolution hy hs)
    rw [tmmVec_apply, deriv_tmmEssentialScale, tmmEssentialSlope_apply, hmax, one_div_mul_eq_div,
      hc_eq, div_div] at hdy
    exact hdy
  have hev : deriv (fun u ↦ (y u).1) =ᶠ[𝓝 t] fun s ↦ (2 * c) • ((y s).2 - (y s).1) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact (hxy s hs).deriv
  have hdiff : HasDerivAt (fun s ↦ (y s).2 - (y s).1)
      ((c • ((y t).1 - (y t).2) -
          (1 / (Real.sqrt (2 * L) * Real.sqrt μ)) • gradient f (y t).1) -
        (2 * c) • ((y t).2 - (y t).1)) t :=
    (hvy t ht).sub (hxy t ht)
  have hdd : deriv (deriv (fun s ↦ (y s).1)) t =
      (2 * c) • ((c • ((y t).1 - (y t).2) -
          (1 / (Real.sqrt (2 * L) * Real.sqrt μ)) • gradient f (y t).1) -
        (2 * c) • ((y t).2 - (y t).1)) := by
    have hsm := hdiff.const_smul (2 * c)
    rw [hev.deriv_eq]
    exact hsm.deriv
  have hdx : deriv (fun s ↦ (y s).1) t = (2 * c) • ((y t).2 - (y t).1) := (hxy t ht).deriv
  let w : E := (y t).2 - (y t).1
  let g : E := gradient f (y t).1
  have hsub : (y t).1 - (y t).2 = -w := by simp only [w]; abel
  have hcg : (2 * c) * (1 / (Real.sqrt (2 * L) * Real.sqrt μ)) = 1 / L := by
    have hs2L : Real.sqrt (2 * L) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    have hsμ : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.2 hμ).ne'
    calc
      (2 * c) * (1 / (Real.sqrt (2 * L) * Real.sqrt μ))
          = (2 * (Real.sqrt μ / Real.sqrt (2 * L))) * (1 / (Real.sqrt (2 * L) * Real.sqrt μ)) := by
            rw [hc_eq]
      _ = 2 / (Real.sqrt (2 * L)) ^ 2 := by field_simp [hs2L, hsμ]
      _ = 2 / (2 * L) := by rw [Real.sq_sqrt (by positivity)]
      _ = 1 / L := by field_simp [hL.ne']
  change deriv (deriv (fun s ↦ (y s).1)) t + (3 * c) • deriv (fun s ↦ (y s).1) t +
      (1 / L) • g = 0
  rw [hdd, hdx]
  dsimp only [g]
  rw [hsub]
  change (2 * c) • ((c • (-w) - (1 / (Real.sqrt (2 * L) * Real.sqrt μ)) • g) - (2 * c) • w) +
      (3 * c) • ((2 * c) • w) + (1 / L) • g = 0
  rw [smul_sub, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul, smul_neg, hcg]
  have hcomb : (-((2 * c * c) • w) - (1 / L) • g - (2 * c * (2 * c)) • w) +
        (3 * c * (2 * c)) • w + (1 / L) • g =
      (-(2 * c * c) - 2 * c * (2 * c) + 3 * c * (2 * c)) • w + (-(1 / L) + 1 / L) • g := by
    simp only [sub_eq_add_neg, add_smul, neg_smul]
    abel
  rw [hcomb]
  have hz1 : -(2 * c * c) - 2 * c * (2 * c) + 3 * c * (2 * c) = 0 := by ring
  have hz2 : -(1 / L) + 1 / L = 0 := by ring
  rw [hz1, hz2, zero_smul, zero_smul, add_zero]

/-- Converse equivalence for the repaired second-order TMM ODE when `2 * μ ≤ L`:
any $C^2((0,\infty))$ solution $x$ of
$\ddot{x} + 3\sqrt{\mu / (2L)}\,\dot{x} + \frac{1}{L}\nabla f(x) = 0$ with $x(0) = x_0$,
right-continuous at $0$, and $\dot{x}(t) \to 0$ as $t \to 0^+$, lifts via
$v(t) = x(t) + \sqrt{L / (2\mu)}\,\dot{x}(t)$ to a solution of
`tmmVec μ (tmmEssentialScale μ L) f`. -/
theorem tmm_of_secondOrder_ode {μ L : ℝ} (hμ : 0 < μ) (hle : 2 * μ ≤ L)
    {f : E → ℝ} {x₀ : E} {x : ℝ → E}
    (hx0 : x 0 = x₀) (hx_cont : ContinuousWithinAt x (Set.Ici 0) 0)
    (hx_diff : ∀ t > 0, DifferentiableAt ℝ x t)
    (hdx_diff : ∀ t > 0, DifferentiableAt ℝ (deriv x) t)
    (hlim : Tendsto (deriv x) (𝓝[>] 0) (𝓝 0))
    (hode : ∀ t > 0, deriv (deriv x) t + (3 * Real.sqrt (μ / (2 * L))) • deriv x t +
      (1 / L) • gradient f (x t) = 0) :
    IsOdeSolution (tmmVec μ (tmmEssentialScale μ L) f) (x₀, x₀)
      (fun t ↦ (x t, if t = 0 then x₀ else x t + Real.sqrt (L / (2 * μ)) • deriv x t)) := by
  have hL : 0 < L := lt_of_lt_of_le (by positivity) hle
  have hmax := max_tmm_eq_sqrt_two_L hμ.le hle
  let r : ℝ := Real.sqrt (L / (2 * μ))
  let c : ℝ := Real.sqrt (μ / (2 * L))
  have h2rc : 2 * c * r = 1 := by
    dsimp only [r, c]
    have hmul : c * r = 1 / 2 := by
      dsimp only [r, c]
      rw [← Real.sqrt_mul (div_nonneg hμ.le (by positivity)),
        show (μ / (2 * L)) * (L / (2 * μ)) = (1 / 2 : ℝ) ^ 2 by
          field_simp [hμ.ne', hL.ne'],
        Real.sqrt_sq (by norm_num)]
    linarith
  have hc_eq : Real.sqrt μ / Real.sqrt (2 * L) = c := (Real.sqrt_div hμ.le (2 * L)).symm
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
    have hdd_eq : deriv (deriv x) t = -(3 * c) • deriv x t - (1 / L) • gradient f (x t) := by
      have h0 := hode t ht
      rw [eq_sub_iff_add_eq, neg_smul, eq_neg_iff_add_eq_zero]
      simpa [c, add_assoc, add_comm, add_left_comm] using h0
    have hdv : HasDerivAt v (c • (x t - v t) -
        (1 / (Real.sqrt (2 * L) * Real.sqrt μ)) • gradient f (x t)) t := by
      have h1 := hdv_aux.congr_of_eventuallyEq hv_ev
      convert h1 using 1
      have hxv : x t - v t = -(r • deriv x t) := by rw [hv_pos t ht]; abel
      have hcr : c * r = 1 / 2 := by linarith
      have hr3c : r * (3 * c) = 3 / 2 := by linarith
      have hrL : r * (1 / L) = 1 / (Real.sqrt (2 * L) * Real.sqrt μ) := by
        have hs2L : Real.sqrt (2 * L) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
        have hsμ : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.2 hμ).ne'
        have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
        calc
          r * (1 / L) = (Real.sqrt L / Real.sqrt (2 * μ)) * (1 / L) := by
            rw [show r = Real.sqrt L / Real.sqrt (2 * μ) from Real.sqrt_div hL.le (2 * μ)]
          _ = (Real.sqrt L / (Real.sqrt 2 * Real.sqrt μ)) * (1 / (Real.sqrt L) ^ 2) := by
            rw [Real.sqrt_mul (by norm_num) μ, Real.sq_sqrt hL.le]
          _ = 1 / (Real.sqrt 2 * Real.sqrt L * Real.sqrt μ) := by
            field_simp [hsμ, (Real.sqrt_pos.2 hL).ne', hs2]
          _ = 1 / (Real.sqrt (2 * L) * Real.sqrt μ) := by
            rw [Real.sqrt_mul (by norm_num) L]
      rw [hxv, smul_neg, smul_smul, hcr, hdd_eq, smul_sub, smul_smul, smul_smul, mul_neg,
        hr3c, hrL, neg_smul]
      module
    have hfst_eq : (2 * deriv (tmmEssentialScale μ L) t * Real.sqrt μ) • (v t - x t) =
        deriv x t := by
      have hcoeff : 2 * deriv (tmmEssentialScale μ L) t * Real.sqrt μ = 2 * c := by
        rw [deriv_tmmEssentialScale, tmmEssentialSlope_apply, hmax, mul_assoc, one_div_mul_eq_div,
          hc_eq]
      rw [hcoeff, hv_pos t ht, add_sub_cancel_left, smul_smul, h2rc, one_smul]
    have hsnd_eq : (deriv (tmmEssentialScale μ L) t * Real.sqrt μ) • (x t - v t) -
          (deriv (tmmEssentialScale μ L) t / Real.sqrt μ) • gradient f (x t) =
        c • (x t - v t) - (1 / (Real.sqrt (2 * L) * Real.sqrt μ)) • gradient f (x t) := by
      rw [deriv_tmmEssentialScale, tmmEssentialSlope_apply, hmax, one_div_mul_eq_div, hc_eq,
        div_div]
    have hraw : HasDerivAt (fun s ↦ (x s, v s))
        (deriv x t, c • (x t - v t) -
          (1 / (Real.sqrt (2 * L) * Real.sqrt μ)) • gradient f (x t)) t := by
      simpa using (hdx_t.hasFDerivAt.prodMk hdv.hasFDerivAt).hasDerivAt
    have hpair : HasDerivAt (fun s ↦ (x s, v s))
        (tmmVec μ (tmmEssentialScale μ L) f (x t, v t) t) t := by
      rwa [tmmVec_apply, hfst_eq, hsnd_eq]
    exact hpair.hasDerivWithinAt

/-- **Case 1 Erratum counterexample (`arxiv.tex` L968)**: for `E = ℝ`, `μ = 1`, `L = 2`,
`f = quadObj 1`, the explicit curve `x t = 2 * exp (-t / 2) - exp (-t)` paired with
`v t = exp (-t / 2)` solves the $1$-essential TMM system `tmmVec 1 (tmmEssentialScale 1 2) f`
starting at `(1, 1)` and solves the repaired ODE $\ddot{x} + 3\sqrt{\mu/(2L)}\dot{x} +
\frac{1}{L}\nabla f(x) = 0$, yet strictly violates the equation printed in L968
($\ddot{x} + \sqrt{2\mu/L}\,\dot{x} + \frac{1}{2L}\nabla f(x) = -\frac{1}{4} e^{-t} < 0$)
for every `t : ℝ`. -/
theorem tmm_secondOrder_ode_counterexample :
    let μ : ℝ := 1
    let L : ℝ := 2
    let f : ℝ → ℝ := quadObj 1
    let x : ℝ → ℝ := fun t ↦ 2 * Real.exp (-t / 2) - Real.exp (-t)
    let v : ℝ → ℝ := fun t ↦ Real.exp (-t / 2)
    0 < μ ∧ 2 * μ ≤ L ∧ SmoothStronglyConvex μ L f ∧
    IsOdeSolution (tmmVec μ (tmmEssentialScale μ L) f) (1, 1) (fun t ↦ (x t, v t)) ∧
    (∀ t > 0, deriv (deriv x) t + (3 * Real.sqrt (μ / (2 * L))) * deriv x t +
      (1 / L) * gradient f (x t) = 0) ∧
    (∀ t : ℝ, deriv (deriv x) t + Real.sqrt (2 * μ / L) * deriv x t +
      (1 / (2 * L)) * gradient f (x t) = -(1 / 4) * Real.exp (-t) ∧
      deriv (deriv x) t + Real.sqrt (2 * μ / L) * deriv x t +
        (1 / (2 * L)) * gradient f (x t) < 0) := by
  intro μ L f x v
  have hsc : SmoothStronglyConvex μ L f :=
    quadObj_smoothStronglyConvex zero_le_one le_rfl (by norm_num)
  have hdx : ∀ t : ℝ, HasDerivAt x (-Real.exp (-t / 2) + Real.exp (-t)) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ -s / 2) (-(1 / 2)) t := by
      convert (hasDerivAt_neg t).div_const 2 using 1
      norm_num
    have h2 := (h1.exp).const_mul 2
    have h3 := (hasDerivAt_neg t).exp
    convert h2.sub h3 using 1
    ring
  have hddx : ∀ t : ℝ, HasDerivAt (deriv x) ((1 / 2) * Real.exp (-t / 2) - Real.exp (-t)) t := by
    intro t
    have heq : deriv x = fun s ↦ -Real.exp (-s / 2) + Real.exp (-s) :=
      funext fun s ↦ (hdx s).deriv
    rw [heq]
    have h1 : HasDerivAt (fun s : ℝ ↦ -s / 2) (-(1 / 2)) t := by
      convert (hasDerivAt_neg t).div_const 2 using 1
      norm_num
    have h2 := (h1.exp).neg
    have h3 := (hasDerivAt_neg t).exp
    convert h2.add h3 using 1
    ring
  have hdv : ∀ t : ℝ, HasDerivAt v (-(1 / 2) * Real.exp (-t / 2)) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ -s / 2) (-(1 / 2)) t := by
      convert (hasDerivAt_neg t).div_const 2 using 1
      norm_num
    convert h1.exp using 1
    ring
  have hsol : IsOdeSolution (tmmVec μ (tmmEssentialScale μ L) f) (1, 1) (fun t ↦ (x t, v t)) := by
    rw [isOdeSolution_iff]
    refine ⟨?_, ?_, ?_⟩
    · ext <;> simp [x, v]; norm_num
    · have hcx : Continuous x :=
        (continuous_const.mul (Real.continuous_exp.comp (continuous_neg.div_const 2))).sub
          (Real.continuous_exp.comp continuous_neg)
      have hcv : Continuous v := Real.continuous_exp.comp (continuous_neg.div_const 2)
      exact (hcx.prodMk hcv).continuousWithinAt
    · intro t _
      have hmax : max (2 * Real.sqrt μ) (Real.sqrt (2 * L)) = 2 := by
        simp only [μ, L, Real.sqrt_one, mul_one, show (2 : ℝ) * 2 = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), max_self]
      have hd_slope : deriv (tmmEssentialScale μ L) t = 1 / 2 := by
        rw [deriv_tmmEssentialScale, tmmEssentialSlope_apply, hmax]
      have hpair : HasDerivAt (fun s ↦ (x s, v s))
          (tmmVec μ (tmmEssentialScale μ L) f (x t, v t) t) t := by
        convert ((hdx t).hasFDerivAt.prodMk (hdv t).hasFDerivAt).hasDerivAt using 1
        ext
        · simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.toSpanSingleton_apply,
            tmmVec_apply, hd_slope, μ, Real.sqrt_one, mul_one, smul_eq_mul, x, v]
          ring
        · simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.toSpanSingleton_apply,
            tmmVec_apply, hd_slope, μ, Real.sqrt_one, mul_one, div_one, smul_eq_mul, f,
            quadObj_gradient, x, v]
          ring
      exact hpair.hasDerivWithinAt
  have hrep : ∀ t > 0, deriv (deriv x) t + (3 * Real.sqrt (μ / (2 * L))) * deriv x t +
      (1 / L) * gradient f (x t) = 0 := fun t ht ↦ by
    simpa [smul_eq_mul] using tmm_essential_secondOrder_ode (μ := μ) (L := L) zero_lt_one
      (by norm_num) hsol ht
  refine ⟨by norm_num, by norm_num, hsc, hsol, hrep, fun t ↦ ?_⟩
  have hsqrt : Real.sqrt (2 * μ / L) = 1 := by simp [μ, L]
  have hres : deriv (deriv x) t + Real.sqrt (2 * μ / L) * deriv x t +
      (1 / (2 * L)) * gradient f (x t) = -(1 / 4) * Real.exp (-t) := by
    rw [hsqrt, (hddx t).deriv, (hdx t).deriv]
    simp only [f, quadObj_gradient, one_smul, L, x]
    ring
  exact ⟨hres, by rw [hres]; linarith [Real.exp_pos (-t)]⟩

end TmmRate

end Papers.arxiv_2512_23317
