module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Everardo Rivera-Oliva, "Solving the Riccati
   Equation", arXiv:2502.20688 (v1), https://arxiv.org/abs/2502.20688. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.IntegralEquation.Volterra.Resolvent
public import Papers.arxiv_2502_20688.SecondOrderIntegratingFactor

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Volterra Series Solution for the Normal-Form Integrating Factor and Explicit General Solution

Formalizes Section 3 of Everardo Rivera-Oliva, "Solving the Riccati Equation"
(`arXiv:2502.20688v1`), lines 181–237 (`(2.1.19)`–`(extra1)`):
* Equivalence between the normal-form ODE `α'' - h α = 0` on an open convex interval `J` and the
  double-integral equation `α(x) = C₂ + C₁ (x - x₀) + ∫_{x₀}^x ∫_{x₀}^{t₁} h(t₂) α(t₂) dt₂ dt₁`,
  along with the `x₀ = 0, C₂ = 1, C₁ = 0` specialization and the repaired one-step recursion
  `(2.1.21)`.
* Cauchy's repeated-integration identity
  `∫_{x₀}^x ∫_{x₀}^{t₁} g(t₂) dt₂ dt₁ = ∫_{x₀}^x (x - t) g(t) dt`.
* Identification of the iterated double integrals `(2.1.22)` with
  `MeasureTheory.iteratedVolterraOp` for `volterraSecondOrderKernel h` (`(2.1.28)`), negative-`x`
  reflection invariance, convergence and continuity of `alphaVolterraSeries h` on any open
  convex `J` containing `0`, the Volterra integral equation, differentiation `(2.1.24)`, and ODE
  verification `(2.1.25)`–`(2.1.27)`.
* Repaired explicit general solution `(extra1)` for `y'' + p y' + q y = f` on `J`, together with a
  nonnegativity criterion (`h ≥ 0 → α ≥ 1 ≠ 0`) and nontrivial witness.

## Main declarations

* `Papers.arxiv_2502_20688.eq_integralEq_of_isSecondOrderLinearSolOn_normalForm`,
  `Papers.arxiv_2502_20688.isSecondOrderLinearSolOn_normalForm_iff_integralEq`,
  `Papers.arxiv_2502_20688.isSecondOrderLinearSolOn_normalForm_ivp_iff_integralEq`,
  `Papers.arxiv_2502_20688.alpha_integralEq_one_step`.
* `Papers.arxiv_2502_20688.intervalIntegral_intervalIntegral_eq_sub_mul`.
* `Papers.arxiv_2502_20688.volterraSecondOrderKernel`,
  `Papers.arxiv_2502_20688.doubleIntegralIter`,
  `Papers.arxiv_2502_20688.doubleIntegralIter_eq_iteratedVolterraOp`,
  `Papers.arxiv_2502_20688.alphaVolterraSeries`,
  `Papers.arxiv_2502_20688.iteratedVolterraOp_volterraSecondOrderKernel_neg`,
  `Papers.arxiv_2502_20688.alphaVolterraSeries_neg`.
* `Papers.arxiv_2502_20688.summable_doubleIntegralIter`,
  `Papers.arxiv_2502_20688.alphaVolterraSeries_eq_tsum_doubleIntegralIter`,
  `Papers.arxiv_2502_20688.continuousOn_alphaVolterraSeries`,
  `Papers.arxiv_2502_20688.alphaVolterraSeries_eq_one_add_volterraOp`,
  `Papers.arxiv_2502_20688.alphaVolterraSeries_eq_one_add_doubleIntegral`,
  `Papers.arxiv_2502_20688.hasDerivAt_alphaVolterraSeries`,
  `Papers.arxiv_2502_20688.deriv_alphaVolterraSeries_zero`,
  `Papers.arxiv_2502_20688.isSecondOrderLinearSolOn_alphaVolterraSeries`,
  `Papers.arxiv_2502_20688.eq_alphaVolterraSeries_of_isSecondOrderLinearSolOn`.
* `Papers.arxiv_2502_20688.isSecondOrderLinearSolOn_explicitVolterraGeneralSol`,
  `Papers.arxiv_2502_20688.isSecondOrderLinearSolOn_iff_exists_explicitVolterraGeneralSol`.

## Source correspondence

* `main.tex` (`arXiv:2502.20688v1`):
  Eqs. `(2.1.19)`–`(2.1.28)`, `(2.1.29)`–`(extra)`, `(extra1)`.

## Formalization Notes

* Eq. `(2.1.21)` in `arXiv:2502.20688v1` omits the factor `h(t₄)` inside the four-fold integral,
  writing `∫₀^x ∫₀^{t₁} ∫₀^{t₂} ∫₀^{t₃} h(t₂) α(t₄) dt₄ dt₃ dt₂ dt₁`; the repaired statement
  (`alpha_integralEq_one_step`) includes `h(t₂) * h(t₄) * α(t₄)`, matching `(2.1.22)`.
* Eqs. `(2.1.29)`–`(extra)` abbreviate the bivariate Volterra series `(2.1.28)` with univariate
  notation `H(tₙ) = (tₙ₋₁ - tₙ) h(tₙ)` and write `τ[exp(∫₀^x H(t) dt)]` for the ordered
  exponential / Volterra Neumann series `alphaVolterraSeries h x`.
* Eq. `(extra1)` has a sign slip in the denominators of both its `C₁` and `f` terms, writing
  `τ[exp(-∫₀^t (t - t') h(t') dt')]²` instead of `τ[exp(+∫₀^t (t - t') h(t') dt')]² = α(t)²`
  (as required by `(2.1.13)`), and omits `dt'` inside the inner numerator integral; repaired in
  `isSecondOrderLinearSolOn_explicitVolterraGeneralSol` via
  `secondOrderGeneralSol (alphaVolterraSeries (riccatiAuxKernel p q)) (betaFactor p 0) f 0 C₁ C₂`.
-/

public section

namespace Papers.arxiv_2502_20688

open Filter MeasureTheory Set Topology
open scoped intervalIntegral Nat

/-! ### 1. Local Calculus and Interval-Integral Helpers -/

section CalculusHelpers

private lemma contDiffAt_deriv_of_succ {n : ℕ} {y : ℝ → ℝ} {t : ℝ}
    (hy : ContDiffAt ℝ (n + 1 : ℕ) y t) : ContDiffAt ℝ n (deriv y) t := by
  obtain ⟨f', ⟨u, hu, hff'⟩, hf'⟩ := contDiffAt_succ_iff_hasFDerivAt.mp hy
  exact (((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt).comp t hf'
    ).congr_of_eventuallyEq (eventually_of_mem hu fun τ hτ ↦ (hff' τ hτ).hasDerivAt.deriv)

private lemma contDiffAt_succ_of_hasDerivAt {n : ℕ} {v v' : ℝ → ℝ} {t : ℝ}
    (hv : ∀ᶠ τ in 𝓝 t, HasDerivAt v (v' τ) τ) (hv' : ContDiffAt ℝ n v' t) :
    ContDiffAt ℝ (n + 1 : ℕ) v t := by
  rcases eventually_iff_exists_mem.mp hv with ⟨u, hu, hvu⟩
  exact contDiffAt_succ_iff_hasFDerivAt.mpr
    ⟨fun τ ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (v' τ),
      ⟨u, hu, fun τ hτ ↦ (hvu τ hτ).hasFDerivAt⟩,
      ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).contDiff.contDiffAt).comp t hv'⟩

private lemma hasDerivAt_of_contDiffAt_two {y : ℝ → ℝ} {t : ℝ} (hy : ContDiffAt ℝ 2 y t) :
    HasDerivAt y (deriv y t) t :=
  (hy.differentiableAt (by decide)).hasDerivAt

private lemma hasDerivAt_deriv_of_contDiffAt_two {y : ℝ → ℝ} {t : ℝ} (hy : ContDiffAt ℝ 2 y t) :
    HasDerivAt (deriv y) (iteratedDeriv 2 y t) t := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact ((contDiffAt_deriv_of_succ (n := 1) hy).differentiableAt (by decide)).hasDerivAt

private lemma hasDerivAt_intervalIntegral_of_open_convex {J : Set ℝ} (hJo : IsOpen J)
    (hJc : Convex ℝ J) {x₀ x : ℝ} (hx₀ : x₀ ∈ J) (hx : x ∈ J) {g : ℝ → ℝ}
    (hg : ContinuousOn g J) :
    HasDerivAt (fun t ↦ ∫ s in x₀..t, g s) (g x) x := by
  have hint : IntervalIntegrable g volume x₀ x :=
    (hg.mono (hJc.ordConnected.uIcc_subset hx₀ hx)).intervalIntegrable
  have hcont : ContinuousAt g x := hg.continuousAt (hJo.mem_nhds hx)
  exact intervalIntegral.integral_hasDerivAt_right hint
    (hg.stronglyMeasurableAtFilter hJo x hx) hcont

private lemma continuousOn_intervalIntegral_of_convex {J : Set ℝ} (hJc : Convex ℝ J)
    {x₀ : ℝ} (hx₀ : x₀ ∈ J) {g : ℝ → ℝ} (hg : ContinuousOn g J) :
    ContinuousOn (fun t ↦ ∫ s in x₀..t, g s) J := by
  intro x hx
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ, hδ0, hδ⟩ := Metric.continuousWithinAt_iff.mp (hg x hx) 1 zero_lt_one
  set M : ℝ := ‖g x‖ + 1
  have hM : 0 < M := by positivity
  refine ⟨min δ (ε / M), lt_min hδ0 (div_pos hε hM), fun {t} ht hdist ↦ ?_⟩
  have h1 : IntervalIntegrable g volume x₀ x :=
    (hg.mono (hJc.ordConnected.uIcc_subset hx₀ hx)).intervalIntegrable
  have h2 : IntervalIntegrable g volume x t :=
    (hg.mono (hJc.ordConnected.uIcc_subset hx ht)).intervalIntegrable
  rw [Real.dist_eq, ← intervalIntegral.integral_add_adjacent_intervals h1 h2, add_sub_cancel_left]
  have hbound : ∀ s ∈ uIoc x t, ‖g s‖ ≤ M := by
    intro s hs
    have hs_uIcc : s ∈ uIcc x t := uIoc_subset_uIcc hs
    have hsJ : s ∈ J := hJc.ordConnected.uIcc_subset hx ht hs_uIcc
    have hs_dist : dist s x < δ := by
      have hle : |s - x| ≤ |t - x| := by
        rcases le_total x t with hxt | htx
        · rw [uIcc_of_le hxt] at hs_uIcc
          rw [abs_of_nonneg (sub_nonneg.mpr hs_uIcc.1), abs_of_nonneg (sub_nonneg.mpr hxt)]
          linarith [hs_uIcc.2]
        · rw [uIcc_of_ge htx] at hs_uIcc
          rw [abs_of_nonpos (sub_nonpos.mpr hs_uIcc.2), abs_of_nonpos (sub_nonpos.mpr htx)]
          linarith [hs_uIcc.1]
      rw [Real.dist_eq] at hdist ⊢
      exact hle.trans_lt (hdist.trans_le (min_le_left _ _))
    have hg_lt := hδ hsJ hs_dist
    rw [Real.dist_eq, ← Real.norm_eq_abs] at hg_lt
    calc ‖g s‖ = ‖(g s - g x) + g x‖ := by ring_nf
      _ ≤ ‖g s - g x‖ + ‖g x‖ := norm_add_le _ _
      _ ≤ 1 + ‖g x‖ := by linarith [hg_lt]
      _ = M := by ring
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [Real.norm_eq_abs] at hle
  have hdist_lt : |t - x| < ε / M := by
    rw [Real.dist_eq] at hdist
    exact hdist.trans_le (min_le_right _ _)
  calc |∫ s in x..t, g s| ≤ M * |t - x| := hle
    _ < M * (ε / M) := mul_lt_mul_of_pos_left hdist_lt hM
    _ = ε := mul_div_cancel₀ ε hM.ne'

private lemma eq_of_hasDerivAt_eq_on_convex {J : Set ℝ} (hJc : Convex ℝ J)
    {x₀ x : ℝ} (hx₀ : x₀ ∈ J) (hx : x ∈ J) {F G : ℝ → ℝ}
    (hF : ∀ t ∈ J, HasDerivAt F (G t) t) (hG : ContinuousOn G J) :
    F x = F x₀ + ∫ t in x₀..x, G t := by
  have hint : IntervalIntegrable G volume x₀ x :=
    (hG.mono (hJc.ordConnected.uIcc_subset hx₀ hx)).intervalIntegrable
  have hderiv : ∀ t ∈ uIcc x₀ x, HasDerivAt F (G t) t :=
    fun t ht ↦ hF t (hJc.ordConnected.uIcc_subset hx₀ hx ht)
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  linarith

private lemma eq_of_hasDerivAt_zero_on_convex {J : Set ℝ} (hJc : Convex ℝ J)
    {x₀ x : ℝ} (hx₀ : x₀ ∈ J) (hx : x ∈ J) {F : ℝ → ℝ}
    (hF : ∀ t ∈ J, HasDerivAt F 0 t) :
    F x = F x₀ := by
  have heq := eq_of_hasDerivAt_eq_on_convex hJc hx₀ hx hF continuousOn_const
  simpa using heq

end CalculusHelpers

/-! ### 2. Normal-Form Integral Equation `(2.1.19)`–`(2.1.21)` and Cauchy Formula -/

section IntegralEquationAndCauchy

/-- **Forward integration of the normal form `(2.1.19)`**: if `α` is a `C²` solution of
`α'' - h α = 0` on a convex interval `J` with `x₀ ∈ J`, then
`α x = α x₀ + α'(x₀) (x - x₀) + ∫_{x₀}^x ∫_{x₀}^{t₁} h(t₂) α(t₂) dt₂ dt₁`. -/
theorem eq_integralEq_of_isSecondOrderLinearSolOn_normalForm {J : Set ℝ} (hJc : Convex ℝ J)
    {x₀ x : ℝ} (hx₀ : x₀ ∈ J) (hx : x ∈ J) {h α : ℝ → ℝ} (hh : ContinuousOn h J)
    (hsol : ODE.IsSecondOrderLinearSolOn (fun _ ↦ 1) 0 (fun t ↦ -h t) 0 J α) :
    α x = α x₀ + deriv α x₀ * (x - x₀) + ∫ t₁ in x₀..x, ∫ t₂ in x₀..t₁, h t₂ * α t₂ := by
  have hαc : ContinuousOn α J := fun t ht ↦ (hsol.1 t ht).continuousAt.continuousWithinAt
  have hhαc : ContinuousOn (fun t ↦ h t * α t) J := hh.mul hαc
  have hd2 : ∀ t ∈ J, HasDerivAt (deriv α) (h t * α t) t := by
    intro t ht
    have hpt := hsol.2 t ht
    simp only [ODE.secondOrderLinearOp_apply, Pi.zero_apply, one_mul, zero_mul, add_zero] at hpt
    have heq : iteratedDeriv 2 α t = h t * α t := by linear_combination hpt
    simpa only [heq] using hasDerivAt_deriv_of_contDiffAt_two (hsol.1 t ht)
  have hderiv1 : ∀ t₁ ∈ J, deriv α t₁ = deriv α x₀ + ∫ t₂ in x₀..t₁, h t₂ * α t₂ :=
    fun t₁ ht₁ ↦ eq_of_hasDerivAt_eq_on_convex hJc hx₀ ht₁ hd2 hhαc
  set G : ℝ → ℝ := fun t₁ ↦ deriv α x₀ + ∫ t₂ in x₀..t₁, h t₂ * α t₂
  have hGc : ContinuousOn G J :=
    continuousOn_const.add (continuousOn_intervalIntegral_of_convex hJc hx₀ hhαc)
  have hF : ∀ t₁ ∈ J, HasDerivAt α (G t₁) t₁ := by
    intro t₁ ht₁
    simpa only [G, hderiv1 t₁ ht₁] using hasDerivAt_of_contDiffAt_two (hsol.1 t₁ ht₁)
  have hαeq := eq_of_hasDerivAt_eq_on_convex hJc hx₀ hx hF hGc
  have hsub : uIcc x₀ x ⊆ J := hJc.ordConnected.uIcc_subset hx₀ hx
  have hi1 : IntervalIntegrable (fun _ : ℝ ↦ deriv α x₀) volume x₀ x := intervalIntegrable_const
  have hi2 : IntervalIntegrable (fun t₁ ↦ ∫ t₂ in x₀..t₁, h t₂ * α t₂) volume x₀ x :=
    ((continuousOn_intervalIntegral_of_convex hJc hx₀ hhαc).mono hsub).intervalIntegrable
  rw [hαeq, intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- **Equivalence `(2.1.19)` between `α'' - h α = 0` and the double-integral equation**: on an
open convex interval `J` with `x₀ ∈ J` and `ContinuousOn h J`, `α` solves `α'' - h α = 0` on `J`
iff `α` is continuous on `J` and equals `C₂ + C₁ (x - x₀) + ∫_{x₀}^x ∫_{x₀}^{t₁} h(t₂) α(t₂)`
for some `C₁, C₂ : ℝ`. -/
theorem isSecondOrderLinearSolOn_normalForm_iff_integralEq {J : Set ℝ} (hJo : IsOpen J)
    (hJc : Convex ℝ J) {x₀ : ℝ} (hx₀ : x₀ ∈ J) {h α : ℝ → ℝ} (hh : ContinuousOn h J) :
    ODE.IsSecondOrderLinearSolOn (fun _ ↦ 1) 0 (fun x ↦ -h x) 0 J α ↔
      ContinuousOn α J ∧ ∃ C₁ C₂ : ℝ, ∀ x ∈ J,
        α x = C₂ + C₁ * (x - x₀) + ∫ t₁ in x₀..x, ∫ t₂ in x₀..t₁, h t₂ * α t₂ := by
  constructor
  · intro hsol
    refine ⟨fun t ht ↦ (hsol.1 t ht).continuousAt.continuousWithinAt, deriv α x₀, α x₀,
      fun x hx ↦ eq_integralEq_of_isSecondOrderLinearSolOn_normalForm hJc hx₀ hx hh hsol⟩
  · rintro ⟨hαc, C₁, C₂, heq⟩
    have hhαc : ContinuousOn (fun t ↦ h t * α t) J := hh.mul hαc
    set I₁ : ℝ → ℝ := fun t₁ ↦ ∫ t₂ in x₀..t₁, h t₂ * α t₂
    set I₂ : ℝ → ℝ := fun x ↦ ∫ t₁ in x₀..x, I₁ t₁
    set F : ℝ → ℝ := fun x ↦ C₂ + C₁ * (x - x₀) + I₂ x
    have hI₁_deriv : ∀ t₁ ∈ J, HasDerivAt I₁ (h t₁ * α t₁) t₁ :=
      fun t₁ ht₁ ↦ hasDerivAt_intervalIntegral_of_open_convex hJo hJc hx₀ ht₁ hhαc
    have hI₁_cont : ContinuousOn I₁ J :=
      fun t₁ ht₁ ↦ (hI₁_deriv t₁ ht₁).continuousAt.continuousWithinAt
    have hI₂_deriv : ∀ x ∈ J, HasDerivAt I₂ (I₁ x) x :=
      fun x hx ↦ hasDerivAt_intervalIntegral_of_open_convex hJo hJc hx₀ hx hI₁_cont
    have hF_deriv : ∀ x ∈ J, HasDerivAt F (C₁ + I₁ x) x := by
      intro x hx
      have hlin : HasDerivAt (fun s ↦ C₂ + C₁ * (s - x₀)) C₁ x := by
        simpa only [mul_one] using (((hasDerivAt_id' x).sub_const x₀).const_mul C₁).const_add C₂
      exact hlin.add (hI₂_deriv x hx)
    have hI₁_C1 : ∀ x ∈ J, ContDiffAt ℝ 1 I₁ x := fun x hx ↦
      contDiffAt_succ_of_hasDerivAt (eventually_of_mem (hJo.mem_nhds hx) hI₁_deriv)
        (contDiffAt_zero.mpr ⟨J, hJo.mem_nhds hx, hhαc⟩)
    have hF_C2 : ∀ x ∈ J, ContDiffAt ℝ 2 F x := fun x hx ↦
      contDiffAt_succ_of_hasDerivAt (n := 1) (eventually_of_mem (hJo.mem_nhds hx) hF_deriv)
        (contDiffAt_const.add (hI₁_C1 x hx))
    refine ⟨fun x hx ↦ (hF_C2 x hx).congr_of_eventuallyEq
      (eventually_of_mem (hJo.mem_nhds hx) fun t ht ↦ heq t ht), fun x hx ↦ ?_⟩
    have hev : α =ᶠ[𝓝 x] F := eventually_of_mem (hJo.mem_nhds hx) fun t ht ↦ heq t ht
    have hd_ev : deriv α =ᶠ[𝓝 x] fun t ↦ C₁ + I₁ t := by
      filter_upwards [hJo.mem_nhds hx, hev.deriv] with t ht hdt
      rw [hdt, (hF_deriv t ht).deriv]
    have hd2 : iteratedDeriv 2 α x = h x * α x := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hd_ev.deriv_eq]
      exact ((hI₁_deriv x hx).const_add C₁).deriv
    simp only [ODE.secondOrderLinearOp_apply, Pi.zero_apply, one_mul, zero_mul, add_zero, hd2]
    ring

/-- **Normalized initial-value specialization `(2.1.20)`**: on an open convex interval `J` with
`0 ∈ J` and `ContinuousOn h J`, `α` solves `α'' - h α = 0` with `α(0) = 1` and `α'(0) = 0` iff
`α` is continuous on `J` and `α(x) = 1 + ∫₀^x ∫₀^{t₁} h(t₂) α(t₂) dt₂ dt₁` on `J`. -/
theorem isSecondOrderLinearSolOn_normalForm_ivp_iff_integralEq {J : Set ℝ} (hJo : IsOpen J)
    (hJc : Convex ℝ J) (h0 : (0 : ℝ) ∈ J) {h α : ℝ → ℝ} (hh : ContinuousOn h J) :
    (ODE.IsSecondOrderLinearSolOn (fun _ ↦ 1) 0 (fun x ↦ -h x) 0 J α ∧
        α 0 = 1 ∧ deriv α 0 = 0) ↔
      ContinuousOn α J ∧
        ∀ x ∈ J, α x = 1 + ∫ t₁ in (0 : ℝ)..x, ∫ t₂ in (0 : ℝ)..t₁, h t₂ * α t₂ := by
  constructor
  · rintro ⟨hsol, hα0, hdα0⟩
    refine ⟨fun t ht ↦ (hsol.1 t ht).continuousAt.continuousWithinAt, fun x hx ↦ ?_⟩
    have heq := eq_integralEq_of_isSecondOrderLinearSolOn_normalForm hJc h0 hx hh hsol
    simpa only [hα0, hdα0, zero_mul, add_zero] using heq
  · rintro ⟨hαc, heq⟩
    have hsol : ODE.IsSecondOrderLinearSolOn (fun _ ↦ 1) 0 (fun x ↦ -h x) 0 J α := by
      refine (isSecondOrderLinearSolOn_normalForm_iff_integralEq hJo hJc h0 hh).mpr
        ⟨hαc, 0, 1, fun x hx ↦ ?_⟩
      simpa only [zero_mul, add_zero] using heq x hx
    refine ⟨hsol, by simpa using heq 0 h0, ?_⟩
    have hhαc : ContinuousOn (fun t ↦ h t * α t) J := hh.mul hαc
    set I₁ : ℝ → ℝ := fun t₁ ↦ ∫ t₂ in (0 : ℝ)..t₁, h t₂ * α t₂
    have hI₁_cont : ContinuousOn I₁ J := continuousOn_intervalIntegral_of_convex hJc h0 hhαc
    have hderiv0 : HasDerivAt (fun x ↦ 1 + ∫ t₁ in (0 : ℝ)..x, I₁ t₁) (I₁ 0) 0 :=
      (hasDerivAt_intervalIntegral_of_open_convex hJo hJc h0 h0 hI₁_cont).const_add 1
    have hderivα : HasDerivAt α (I₁ 0) 0 :=
      hderiv0.congr_of_eventuallyEq (eventually_of_mem (hJo.mem_nhds h0) fun t ht ↦ heq t ht)
    simpa [I₁] using hderivα.deriv

/-- **Repaired one-step recursion `(2.1.21)`**: substituting `(2.1.20)` once into itself yields
`α(x) = 1 + ∫₀^x ∫₀^{t₁} h(t₂) dt₂ dt₁ + ∫₀^x ∫₀^{t₁} ∫₀^{t₂} ∫₀^{t₃} h(t₂) h(t₄) α(t₄) ...`
(repairing the omitted `h(t₄)` factor in `arXiv:2502.20688v1`). -/
theorem alpha_integralEq_one_step {J : Set ℝ} (hJc : Convex ℝ J) (h0 : (0 : ℝ) ∈ J)
    {h α : ℝ → ℝ} (hh : ContinuousOn h J) (hα : ContinuousOn α J)
    (heq : ∀ x ∈ J, α x = 1 + ∫ t₁ in (0 : ℝ)..x, ∫ t₂ in (0 : ℝ)..t₁, h t₂ * α t₂)
    {x : ℝ} (hx : x ∈ J) :
    α x = 1 + (∫ t₁ in (0 : ℝ)..x, ∫ t₂ in (0 : ℝ)..t₁, h t₂) +
      ∫ t₁ in (0 : ℝ)..x, ∫ t₂ in (0 : ℝ)..t₁,
        ∫ t₃ in (0 : ℝ)..t₂, ∫ t₄ in (0 : ℝ)..t₃, h t₂ * h t₄ * α t₄ := by
  have hhαc : ContinuousOn (fun t ↦ h t * α t) J := hh.mul hα
  have hI₁_cont : ContinuousOn (fun t₂ ↦ ∫ t₃ in (0 : ℝ)..t₂, ∫ t₄ in (0 : ℝ)..t₃, h t₄ * α t₄)
      J :=
    continuousOn_intervalIntegral_of_convex hJc h0
      (continuousOn_intervalIntegral_of_convex hJc h0 hhαc)
  have hterm_cont : ContinuousOn
      (fun t₂ ↦ ∫ t₃ in (0 : ℝ)..t₂, ∫ t₄ in (0 : ℝ)..t₃, h t₂ * h t₄ * α t₄) J := by
    refine (hh.mul hI₁_cont).congr fun t₂ _ ↦ ?_
    simp only [Pi.mul_apply, mul_assoc, intervalIntegral.integral_const_mul]
  have hsub_x : uIcc 0 x ⊆ J := hJc.ordConnected.uIcc_subset h0 hx
  have hinner : ∀ t₁ ∈ uIcc 0 x,
      (∫ t₂ in (0 : ℝ)..t₁, h t₂ * α t₂) =
        (∫ t₂ in (0 : ℝ)..t₁, h t₂) +
          ∫ t₂ in (0 : ℝ)..t₁, ∫ t₃ in (0 : ℝ)..t₂, ∫ t₄ in (0 : ℝ)..t₃,
            h t₂ * h t₄ * α t₄ := by
    intro t₁ ht₁
    have ht₁J : t₁ ∈ J := hsub_x ht₁
    have hsub_t₁ : uIcc 0 t₁ ⊆ J := hJc.ordConnected.uIcc_subset h0 ht₁J
    have hcongr : (∫ t₂ in (0 : ℝ)..t₁, h t₂ * α t₂) =
        ∫ t₂ in (0 : ℝ)..t₁,
          h t₂ + ∫ t₃ in (0 : ℝ)..t₂, ∫ t₄ in (0 : ℝ)..t₃, h t₂ * h t₄ * α t₄ := by
      refine intervalIntegral.integral_congr fun t₂ ht₂ ↦ ?_
      have ht₂J : t₂ ∈ J := hsub_t₁ ht₂
      rw [heq t₂ ht₂J, mul_add, mul_one]
      simp_rw [mul_assoc, intervalIntegral.integral_const_mul]
    rw [hcongr, intervalIntegral.integral_add (hh.mono hsub_t₁).intervalIntegrable
      (hterm_cont.mono hsub_t₁).intervalIntegrable]
  have hi_h : ContinuousOn (fun t₁ ↦ ∫ t₂ in (0 : ℝ)..t₁, h t₂) J :=
    continuousOn_intervalIntegral_of_convex hJc h0 hh
  have hi_tail : ContinuousOn
      (fun t₁ ↦ ∫ t₂ in (0 : ℝ)..t₁,
        ∫ t₃ in (0 : ℝ)..t₂, ∫ t₄ in (0 : ℝ)..t₃, h t₂ * h t₄ * α t₄) J :=
    continuousOn_intervalIntegral_of_convex hJc h0 hterm_cont
  rw [heq x hx, intervalIntegral.integral_congr hinner,
    intervalIntegral.integral_add (hi_h.mono hsub_x).intervalIntegrable
      (hi_tail.mono hsub_x).intervalIntegrable]
  ring

/-- **Cauchy repeated-integration formula**: for `g` continuous on an open convex interval `J`
with `x₀, x ∈ J`, `∫_{x₀}^x ∫_{x₀}^{t₁} g(t₂) dt₂ dt₁ = ∫_{x₀}^x (x - t) g(t) dt`. -/
theorem intervalIntegral_intervalIntegral_eq_sub_mul {J : Set ℝ} (hJo : IsOpen J)
    (hJc : Convex ℝ J) {x₀ x : ℝ} (hx₀ : x₀ ∈ J) (hx : x ∈ J) {g : ℝ → ℝ}
    (hg : ContinuousOn g J) :
    (∫ t₁ in x₀..x, ∫ t₂ in x₀..t₁, g t₂) = ∫ t in x₀..x, (x - t) * g t := by
  set G : ℝ → ℝ := fun t₁ ↦ ∫ t₂ in x₀..t₁, g t₂
  set L : ℝ → ℝ := fun s ↦ ∫ t₁ in x₀..s, G t₁
  set R : ℝ → ℝ := fun s ↦ s * G s - ∫ t in x₀..s, t * g t
  have hGc : ContinuousOn G J := continuousOn_intervalIntegral_of_convex hJc hx₀ hg
  have htg : ContinuousOn (fun t ↦ t * g t) J := continuousOn_id.mul hg
  have hLR_deriv : ∀ s ∈ J, HasDerivAt (fun τ ↦ L τ - R τ) 0 s := by
    intro s hs
    have hL : HasDerivAt L (G s) s := hasDerivAt_intervalIntegral_of_open_convex hJo hJc hx₀ hs hGc
    have hG : HasDerivAt G (g s) s := hasDerivAt_intervalIntegral_of_open_convex hJo hJc hx₀ hs hg
    have hT : HasDerivAt (fun τ ↦ ∫ t in x₀..τ, t * g t) (s * g s) s :=
      hasDerivAt_intervalIntegral_of_open_convex hJo hJc hx₀ hs htg
    have hR : HasDerivAt R (1 * G s + s * g s - s * g s) s :=
      ((hasDerivAt_id s).fun_mul hG).fun_sub hT
    refine (hL.fun_sub hR).congr_deriv ?_
    ring
  have hLR_eq : L x - R x = L x₀ - R x₀ := eq_of_hasDerivAt_zero_on_convex hJc hx₀ hx hLR_deriv
  have hLR0 : L x₀ - R x₀ = 0 := by simp [L, R, G]
  have hLRx : L x = R x := sub_eq_zero.mp (hLR_eq.trans hLR0)
  have hsub : uIcc x₀ x ⊆ J := hJc.ordConnected.uIcc_subset hx₀ hx
  have hR_eq : (∫ t in x₀..x, (x - t) * g t) = R x := by
    have hfun : (fun t ↦ (x - t) * g t) = fun t ↦ x * g t - t * g t := by ext t; ring
    rw [hfun, intervalIntegral.integral_sub
      (((hg.mono hsub).const_mul x).intervalIntegrable)
      (htg.mono hsub).intervalIntegrable, intervalIntegral.integral_const_mul]
  exact hLRx.trans hR_eq.symm

end IntegralEquationAndCauchy

/-! ### 3. Volterra Kernel Bridge and Neumann Series `(2.1.22)`–`(2.1.28)` -/

section VolterraSeriesBridge

/-- Scalar Volterra kernel `K(t, s) = ((t - s) * h(s)) • id_ℝ` representing the double-integral
operator `u ↦ ∫₀^x ∫₀^{t₁} h(t₂) u(t₂) dt₂ dt₁ = ∫₀^x (x - s) h(s) u(s) ds`. -/
noncomputable def volterraSecondOrderKernel (h : ℝ → ℝ) (t s : ℝ) : ℝ →L[ℝ] ℝ :=
  ((t - s) * h s) • ContinuousLinearMap.id ℝ ℝ

/-- Function-level definitional equation for `volterraSecondOrderKernel`. -/
theorem volterraSecondOrderKernel_def (h : ℝ → ℝ) :
    volterraSecondOrderKernel h =
      fun t s ↦ ((t - s) * h s) • ContinuousLinearMap.id ℝ ℝ := by
  rfl

/-- Pointwise evaluation of `volterraSecondOrderKernel`. -/
@[simp, grind =]
theorem volterraSecondOrderKernel_apply (h : ℝ → ℝ) (t s x : ℝ) :
    volterraSecondOrderKernel h t s x = (t - s) * h s * x := by
  rfl

/-- Joint continuity of `volterraSecondOrderKernel h` on `J × J` when `ContinuousOn h J`. -/
theorem continuousOn_volterraSecondOrderKernel {J : Set ℝ} {h : ℝ → ℝ} (hh : ContinuousOn h J) :
    ContinuousOn (volterraSecondOrderKernel h).uncurry (J ×ˢ J) := by
  have hcoef : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1 - p.2) * h p.2) (J ×ˢ J) :=
    (continuousOn_fst.sub continuousOn_snd).mul (hh.comp continuousOn_snd fun _ hp ↦ hp.2)
  exact hcoef.smul continuousOn_const

/-- `n`-th double-integral term of the recursive series `(2.1.22)` starting from `1`. -/
noncomputable def doubleIntegralIter (h : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n + 1, x => ∫ t₁ in (0 : ℝ)..x, ∫ t₂ in (0 : ℝ)..t₁, h t₂ * doubleIntegralIter h n t₂

/-- Recursive definitional characterization of `doubleIntegralIter`. -/
theorem doubleIntegralIter_def (h : ℝ → ℝ) (n : ℕ) :
    doubleIntegralIter h n =
      Nat.rec (fun _ ↦ 1)
        (fun _ ih x ↦ ∫ t₁ in (0 : ℝ)..x, ∫ t₂ in (0 : ℝ)..t₁, h t₂ * ih t₂) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    ext x
    simp [doubleIntegralIter, ih]

/-- Zeroth iterate of `doubleIntegralIter`. -/
@[simp, grind =]
theorem doubleIntegralIter_zero (h : ℝ → ℝ) (x : ℝ) : doubleIntegralIter h 0 x = 1 := by
  rfl

/-- Successor step of `doubleIntegralIter`. -/
theorem doubleIntegralIter_succ (h : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    doubleIntegralIter h (n + 1) x =
      ∫ t₁ in (0 : ℝ)..x, ∫ t₂ in (0 : ℝ)..t₁, h t₂ * doubleIntegralIter h n t₂ := by
  rfl

/-- Successor iterates of `doubleIntegralIter` vanish at `x = 0`. -/
@[simp]
theorem doubleIntegralIter_succ_zero (h : ℝ → ℝ) (n : ℕ) :
    doubleIntegralIter h (n + 1) 0 = 0 := by
  simp [doubleIntegralIter_succ]

/-- **Term-by-term equivalence between `(2.1.22)` and `(2.1.28)`**: for `h` continuous on an
open convex interval `J` with `0 ∈ J`, each double-integral iterate `doubleIntegralIter h n`
equals `MeasureTheory.iteratedVolterraOp (volterraSecondOrderKernel h) 0 n (fun _ ↦ 1)` on `J`. -/
theorem doubleIntegralIter_eq_iteratedVolterraOp {J : Set ℝ} (hJo : IsOpen J)
    (hJc : Convex ℝ J) (h0 : (0 : ℝ) ∈ J) {h : ℝ → ℝ} (hh : ContinuousOn h J)
    (n : ℕ) {x : ℝ} (hx : x ∈ J) :
    doubleIntegralIter h n x =
      MeasureTheory.iteratedVolterraOp (volterraSecondOrderKernel h) 0 n (fun _ ↦ 1) x := by
  have hmain : ∀ m : ℕ, ContinuousOn (doubleIntegralIter h m) J ∧
      ∀ t ∈ J, doubleIntegralIter h m t =
        MeasureTheory.iteratedVolterraOp (volterraSecondOrderKernel h) 0 m (fun _ ↦ 1) t := by
    intro m
    induction m with
    | zero =>
      refine ⟨continuousOn_const, fun t _ ↦ rfl⟩
    | succ m ih =>
      have hprod : ContinuousOn (fun t ↦ h t * doubleIntegralIter h m t) J := hh.mul ih.1
      have hcont : ContinuousOn (doubleIntegralIter h (m + 1)) J :=
        continuousOn_intervalIntegral_of_convex hJc h0
          (continuousOn_intervalIntegral_of_convex hJc h0 hprod)
      refine ⟨hcont, fun t ht ↦ ?_⟩
      rw [doubleIntegralIter_succ,
        intervalIntegral_intervalIntegral_eq_sub_mul hJo hJc h0 ht hprod,
        MeasureTheory.iteratedVolterraOp_succ, MeasureTheory.volterraOp_apply]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      have hsJ : s ∈ J := hJc.ordConnected.uIcc_subset h0 ht hs
      rw [volterraSecondOrderKernel_apply, ih.2 s hsJ]
      ring
  exact (hmain n).2 x hx

/-- Volterra Neumann series solution `α(x) = ∑' n, iteratedVolterraOp (volterraSecondOrderKernel h)
0 n (fun _ ↦ 1) x` solving `α'' - h α = 0`, `α(0) = 1`, `α'(0) = 0`. -/
noncomputable def alphaVolterraSeries (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  MeasureTheory.volterraNeumannSolution (volterraSecondOrderKernel h) 0 (fun _ ↦ 1) x

/-- Function-level definitional equation for `alphaVolterraSeries`. -/
theorem alphaVolterraSeries_def (h : ℝ → ℝ) :
    alphaVolterraSeries h =
      MeasureTheory.volterraNeumannSolution (volterraSecondOrderKernel h) 0 (fun _ ↦ 1) := by
  rfl

/-- Pointwise evaluation of `alphaVolterraSeries`. -/
@[simp, grind =]
theorem alphaVolterraSeries_apply (h : ℝ → ℝ) (x : ℝ) :
    alphaVolterraSeries h x =
      MeasureTheory.volterraNeumannSolution (volterraSecondOrderKernel h) 0 (fun _ ↦ 1) x := by
  rfl

/-- Initial value `alphaVolterraSeries h 0 = 1`. -/
theorem alphaVolterraSeries_zero (h : ℝ → ℝ) : alphaVolterraSeries h 0 = 1 := by
  simp [alphaVolterraSeries_apply]

/-- **Negative-`x` reflection invariance of iterated Volterra operators**: evaluating the `n`-th
iterate for kernel `h` at `-r` equals evaluating the `n`-th iterate for `s ↦ h (-s)` at `r`. -/
theorem iteratedVolterraOp_volterraSecondOrderKernel_neg (h : ℝ → ℝ) (n : ℕ) (r : ℝ) :
    MeasureTheory.iteratedVolterraOp (volterraSecondOrderKernel h) 0 n (fun _ ↦ 1) (-r) =
      MeasureTheory.iteratedVolterraOp (volterraSecondOrderKernel fun s ↦ h (-s)) 0 n
        (fun _ ↦ 1) r := by
  induction n generalizing r with
  | zero => simp
  | succ n ih =>
    rw [MeasureTheory.iteratedVolterraOp_succ, MeasureTheory.volterraOp_apply,
      MeasureTheory.iteratedVolterraOp_succ, MeasureTheory.volterraOp_apply]
    have hcomp := intervalIntegral.integral_comp_neg
      (fun s ↦ volterraSecondOrderKernel h (-r) s
        (MeasureTheory.iteratedVolterraOp (volterraSecondOrderKernel h) 0 n (fun _ ↦ 1) s))
      (a := (0 : ℝ)) (b := r)
    rw [neg_zero] at hcomp
    rw [intervalIntegral.integral_symm (-r) 0, ← hcomp, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun v _ ↦ ?_
    rw [volterraSecondOrderKernel_apply, volterraSecondOrderKernel_apply, ih v]
    ring

/-- **Negative-`x` reflection invariance of `alphaVolterraSeries`**:
`alphaVolterraSeries h (-r) = alphaVolterraSeries (fun s ↦ h (-s)) r` for all `r : ℝ`. -/
theorem alphaVolterraSeries_neg (h : ℝ → ℝ) (r : ℝ) :
    alphaVolterraSeries h (-r) = alphaVolterraSeries (fun s ↦ h (-s)) r := by
  simp only [alphaVolterraSeries_apply, MeasureTheory.volterraNeumannSolution_apply]
  exact tsum_congr fun n ↦ iteratedVolterraOp_volterraSecondOrderKernel_neg h n r

private lemma continuousOn_volterraSecondOrderKernel_nonneg_Icc {J : Set ℝ} (hJc : Convex ℝ J)
    (h0 : (0 : ℝ) ∈ J) {h : ℝ → ℝ} (hh : ContinuousOn h J) {b : ℝ} (hb0 : 0 ≤ b) (hbJ : b ∈ J) :
    ContinuousOn (volterraSecondOrderKernel h).uncurry (Icc (0 : ℝ) b ×ˢ Icc (0 : ℝ) b) :=
  continuousOn_volterraSecondOrderKernel
    (hh.mono (uIcc_of_le hb0 ▸ hJc.ordConnected.uIcc_subset h0 hbJ))

private lemma continuousOn_neg_Icc {J : Set ℝ} (hJc : Convex ℝ J) (h0 : (0 : ℝ) ∈ J)
    {h : ℝ → ℝ} (hh : ContinuousOn h J) {a : ℝ} (ha0 : a ≤ 0) (haJ : a ∈ J) :
    ContinuousOn (fun s ↦ h (-s)) (Icc (0 : ℝ) (-a)) := by
  refine hh.comp continuous_neg.continuousOn fun s hs ↦ ?_
  have hneg : -s ∈ Icc a 0 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  exact (uIcc_of_le ha0 ▸ hJc.ordConnected.uIcc_subset haJ h0) hneg

/-- **Summability of the double-integral series `(2.1.22)`**: for `h` continuous on an open
convex interval `J` with `0 ∈ J`, `doubleIntegralIter h n x` is summable at every `x ∈ J`. -/
theorem summable_doubleIntegralIter {J : Set ℝ} (hJo : IsOpen J) (hJc : Convex ℝ J)
    (h0 : (0 : ℝ) ∈ J) {h : ℝ → ℝ} (hh : ContinuousOn h J) {x : ℝ} (hx : x ∈ J) :
    Summable fun n ↦ doubleIntegralIter h n x := by
  have hcongr : (fun n ↦ doubleIntegralIter h n x) =
      fun n ↦ MeasureTheory.iteratedVolterraOp (volterraSecondOrderKernel h) 0 n (fun _ ↦ 1) x :=
    funext fun n ↦ doubleIntegralIter_eq_iteratedVolterraOp hJo hJc h0 hh n hx
  rw [hcongr]
  rcases le_total 0 x with hx0 | hx0
  · exact MeasureTheory.summable_iteratedVolterraOp hx0
      (continuousOn_volterraSecondOrderKernel_nonneg_Icc hJc h0 hh hx0 hx)
      continuousOn_const ⟨hx0, le_rfl⟩
  · have hneg_fun : (fun n ↦ MeasureTheory.iteratedVolterraOp (volterraSecondOrderKernel h) 0 n
          (fun _ ↦ 1) x) =
        fun n ↦ MeasureTheory.iteratedVolterraOp
          (volterraSecondOrderKernel fun s ↦ h (-s)) 0 n (fun _ ↦ 1) (-x) :=
      funext fun n ↦ by
        simpa only [neg_neg] using iteratedVolterraOp_volterraSecondOrderKernel_neg h n (-x)
    rw [hneg_fun]
    have hx0' : 0 ≤ -x := neg_nonneg.mpr hx0
    exact MeasureTheory.summable_iteratedVolterraOp hx0'
      (continuousOn_volterraSecondOrderKernel (continuousOn_neg_Icc hJc h0 hh hx0 hx))
      continuousOn_const ⟨hx0', le_rfl⟩

/-- **`alphaVolterraSeries` equals the sum of the double-integral series `(2.1.22)`** on `J`. -/
theorem alphaVolterraSeries_eq_tsum_doubleIntegralIter {J : Set ℝ} (hJo : IsOpen J)
    (hJc : Convex ℝ J) (h0 : (0 : ℝ) ∈ J) {h : ℝ → ℝ} (hh : ContinuousOn h J)
    {x : ℝ} (hx : x ∈ J) :
    alphaVolterraSeries h x = ∑' n : ℕ, doubleIntegralIter h n x := by
  rw [alphaVolterraSeries_apply, MeasureTheory.volterraNeumannSolution_apply]
  exact tsum_congr fun n ↦ (doubleIntegralIter_eq_iteratedVolterraOp hJo hJc h0 hh n hx).symm

/-- **Continuity of `alphaVolterraSeries`** on any open convex interval `J` with `0 ∈ J` where `h`
is continuous. -/
theorem continuousOn_alphaVolterraSeries {J : Set ℝ} (hJo : IsOpen J) (hJc : Convex ℝ J)
    (h0 : (0 : ℝ) ∈ J) {h : ℝ → ℝ} (hh : ContinuousOn h J) :
    ContinuousOn (alphaVolterraSeries h) J := by
  intro x hx
  rcases Metric.isOpen_iff.mp hJo 0 h0 with ⟨r, hr0, hr⟩
  rcases Metric.isOpen_iff.mp hJo x hx with ⟨s, hs0, hs⟩
  set a : ℝ := min (-r / 2) (x - s / 2)
  set b : ℝ := max (r / 2) (x + s / 2)
  have ha0 : a < 0 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hb0 : 0 < b := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have haJ : a ∈ J := by
    rcases min_cases (-r / 2) (x - s / 2) with ⟨heq, _⟩ | ⟨heq, _⟩
    · simp only [a, heq]; exact hr (by simp [abs_of_pos hr0]; linarith)
    · simp only [a, heq]; exact hs (by simp [abs_of_pos hs0]; linarith)
  have hbJ : b ∈ J := by
    rcases max_cases (r / 2) (x + s / 2) with ⟨heq, _⟩ | ⟨heq, _⟩
    · simp only [b, heq]; exact hr (by simp [abs_of_pos hr0]; linarith)
    · simp only [b, heq]; exact hs (by simp [abs_of_pos hs0]; linarith)
  have hpos : ContinuousOn (alphaVolterraSeries h) (Icc (0 : ℝ) b) := by
    rw [alphaVolterraSeries_def]
    exact MeasureTheory.continuousOn_volterraNeumannSolution hb0.le
      (continuousOn_volterraSecondOrderKernel_nonneg_Icc hJc h0 hh hb0.le hbJ) continuousOn_const
  have hneg_part : ContinuousOn (alphaVolterraSeries fun t ↦ h (-t)) (Icc (0 : ℝ) (-a)) := by
    rw [alphaVolterraSeries_def]
    exact MeasureTheory.continuousOn_volterraNeumannSolution (neg_nonneg.mpr ha0.le)
      (continuousOn_volterraSecondOrderKernel (continuousOn_neg_Icc hJc h0 hh ha0.le haJ))
      continuousOn_const
  have hneg : ContinuousOn (alphaVolterraSeries h) (Icc a (0 : ℝ)) := by
    have hcomp : ContinuousOn (fun t ↦ alphaVolterraSeries (fun u ↦ h (-u)) (-t))
        (Icc a (0 : ℝ)) :=
      hneg_part.comp continuous_neg.continuousOn fun t ht ↦ ⟨neg_nonneg.mpr ht.2, neg_le_neg ht.1⟩
    refine hcomp.congr fun t _ ↦ ?_
    simpa only [neg_neg] using alphaVolterraSeries_neg h (-t)
  have hunion : ContinuousOn (alphaVolterraSeries h) (Icc a 0 ∪ Icc 0 b) :=
    hneg.union_of_isClosed hpos isClosed_Icc isClosed_Icc
  have hsub : Ioo a b ⊆ Icc a 0 ∪ Icc 0 b := by
    intro t ht
    rcases le_total t 0 with ht0 | ht0
    · exact Or.inl ⟨ht.1.le, ht0⟩
    · exact Or.inr ⟨ht0, ht.2.le⟩
  have hx_mem : x ∈ Ioo a b :=
    ⟨lt_of_le_of_lt (min_le_right _ _) (by linarith),
      lt_of_lt_of_le (by linarith) (le_max_right _ _)⟩
  exact ((hunion.mono hsub).continuousAt (isOpen_Ioo.mem_nhds hx_mem)).continuousWithinAt

/-- **Volterra second-kind integral equation on `J`** (covering both `x ≥ 0` and `x ≤ 0`):
`alphaVolterraSeries h x = 1 + ∫₀^x (x - s) h(s) alphaVolterraSeries h s ds`. -/
theorem alphaVolterraSeries_eq_one_add_volterraOp {J : Set ℝ} (hJc : Convex ℝ J)
    (h0 : (0 : ℝ) ∈ J) {h : ℝ → ℝ} (hh : ContinuousOn h J) {x : ℝ} (hx : x ∈ J) :
    alphaVolterraSeries h x =
      1 + ∫ s in (0 : ℝ)..x, (x - s) * h s * alphaVolterraSeries h s := by
  rcases le_total 0 x with hx0 | hx0
  · have hsol := MeasureTheory.isVolterraSecondKindSolutionOn_volterraNeumannSolution hx0
      (continuousOn_volterraSecondOrderKernel_nonneg_Icc hJc h0 hh hx0 hx)
      (continuousOn_const (c := (1 : ℝ)))
    have hpt := hsol.2 x ⟨hx0, le_rfl⟩
    rw [MeasureTheory.volterraOp_apply] at hpt
    simp_rw [← alphaVolterraSeries_apply] at hpt
    have heq : alphaVolterraSeries h x =
        1 + ∫ s in (0 : ℝ)..x,
          volterraSecondOrderKernel h x s (alphaVolterraSeries h s) := by
      linear_combination hpt
    rw [heq]
    simp_rw [volterraSecondOrderKernel_apply]
  · set r : ℝ := -x
    have hr0 : 0 ≤ r := neg_nonneg.mpr hx0
    have hsol := MeasureTheory.isVolterraSecondKindSolutionOn_volterraNeumannSolution hr0
      (continuousOn_volterraSecondOrderKernel (continuousOn_neg_Icc hJc h0 hh hx0 hx))
      (continuousOn_const (c := (1 : ℝ)))
    have hpt := hsol.2 r ⟨hr0, le_rfl⟩
    rw [MeasureTheory.volterraOp_apply] at hpt
    simp_rw [← alphaVolterraSeries_apply] at hpt
    have hrefl_pt : alphaVolterraSeries h x =
        1 + ∫ s in (0 : ℝ)..r, (r - s) * h (-s) * alphaVolterraSeries h (-s) := by
      have hLHS : alphaVolterraSeries h x = alphaVolterraSeries (fun t ↦ h (-t)) r := by
        simpa only [r, neg_neg] using alphaVolterraSeries_neg h (-x)
      rw [hLHS]
      have heq : alphaVolterraSeries (fun t ↦ h (-t)) r =
          1 + ∫ s in (0 : ℝ)..r,
            volterraSecondOrderKernel (fun t ↦ h (-t)) r s
              (alphaVolterraSeries (fun t ↦ h (-t)) s) := by
        linear_combination hpt
      rw [heq]
      congr 1
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [volterraSecondOrderKernel_apply, ← alphaVolterraSeries_neg h s]
    have hint_eq : (∫ s in (0 : ℝ)..r, (r - s) * h (-s) * alphaVolterraSeries h (-s)) =
        ∫ u in (0 : ℝ)..x, (x - u) * h u * alphaVolterraSeries h u := by
      have hneg_integrand : (∫ s in (0 : ℝ)..r, (r - s) * h (-s) * alphaVolterraSeries h (-s)) =
          -∫ s in (0 : ℝ)..r, (x - (-s)) * h (-s) * alphaVolterraSeries h (-s) := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        simp only [r]
        ring
      rw [hneg_integrand, intervalIntegral.integral_comp_neg
        (fun u ↦ (x - u) * h u * alphaVolterraSeries h u), neg_zero, show -r = x from neg_neg x,
        intervalIntegral.integral_symm x 0]
    rw [hrefl_pt, hint_eq]

/-- **Double-integral equation `(2.1.20)` for `alphaVolterraSeries`** on any open convex interval
`J` containing `0` where `h` is continuous. -/
theorem alphaVolterraSeries_eq_one_add_doubleIntegral {J : Set ℝ} (hJo : IsOpen J)
    (hJc : Convex ℝ J) (h0 : (0 : ℝ) ∈ J) {h : ℝ → ℝ} (hh : ContinuousOn h J)
    {x : ℝ} (hx : x ∈ J) :
    alphaVolterraSeries h x =
      1 + ∫ t₁ in (0 : ℝ)..x, ∫ t₂ in (0 : ℝ)..t₁, h t₂ * alphaVolterraSeries h t₂ := by
  have hcont : ContinuousOn (fun s ↦ h s * alphaVolterraSeries h s) J :=
    hh.mul (continuousOn_alphaVolterraSeries hJo hJc h0 hh)
  rw [alphaVolterraSeries_eq_one_add_volterraOp hJc h0 hh hx,
    intervalIntegral_intervalIntegral_eq_sub_mul hJo hJc h0 hx hcont]
  congr 1
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  ring

/-- **First derivative `(2.1.24)` of `alphaVolterraSeries`**:
`HasDerivAt (alphaVolterraSeries h) (∫₀^x h(t) alphaVolterraSeries h t dt) x` for all `x ∈ J`. -/
theorem hasDerivAt_alphaVolterraSeries {J : Set ℝ} (hJo : IsOpen J) (hJc : Convex ℝ J)
    (h0 : (0 : ℝ) ∈ J) {h : ℝ → ℝ} (hh : ContinuousOn h J) {x : ℝ} (hx : x ∈ J) :
    HasDerivAt (alphaVolterraSeries h)
      (∫ t in (0 : ℝ)..x, h t * alphaVolterraSeries h t) x := by
  have hcont : ContinuousOn (fun t ↦ h t * alphaVolterraSeries h t) J :=
    hh.mul (continuousOn_alphaVolterraSeries hJo hJc h0 hh)
  have hI₁_cont : ContinuousOn (fun t₁ ↦ ∫ t₂ in (0 : ℝ)..t₁, h t₂ * alphaVolterraSeries h t₂) J :=
    continuousOn_intervalIntegral_of_convex hJc h0 hcont
  have hd : HasDerivAt
      (fun s ↦ 1 + ∫ t₁ in (0 : ℝ)..s, ∫ t₂ in (0 : ℝ)..t₁, h t₂ * alphaVolterraSeries h t₂)
      (∫ t in (0 : ℝ)..x, h t * alphaVolterraSeries h t) x :=
    (hasDerivAt_intervalIntegral_of_open_convex hJo hJc h0 hx hI₁_cont).const_add 1
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [hJo.mem_nhds hx] with t ht
  exact alphaVolterraSeries_eq_one_add_doubleIntegral hJo hJc h0 hh ht

/-- Pointwise derivative `deriv (alphaVolterraSeries h) x = ∫₀^x h(t) α(t) dt`. -/
theorem deriv_alphaVolterraSeries {J : Set ℝ} (hJo : IsOpen J) (hJc : Convex ℝ J)
    (h0 : (0 : ℝ) ∈ J) {h : ℝ → ℝ} (hh : ContinuousOn h J) {x : ℝ} (hx : x ∈ J) :
    deriv (alphaVolterraSeries h) x = ∫ t in (0 : ℝ)..x, h t * alphaVolterraSeries h t :=
  (hasDerivAt_alphaVolterraSeries hJo hJc h0 hh hx).deriv

/-- Initial derivative `deriv (alphaVolterraSeries h) 0 = 0`. -/
theorem deriv_alphaVolterraSeries_zero {J : Set ℝ} (hJo : IsOpen J) (hJc : Convex ℝ J)
    (h0 : (0 : ℝ) ∈ J) {h : ℝ → ℝ} (hh : ContinuousOn h J) :
    deriv (alphaVolterraSeries h) 0 = 0 := by
  rw [deriv_alphaVolterraSeries hJo hJc h0 hh h0, intervalIntegral.integral_same]

/-- **Normal-form ODE verification `(2.1.25)`–`(2.1.27)`**: on any open convex interval `J` with
`0 ∈ J` and `ContinuousOn h J`, `alphaVolterraSeries h` is `C²` on `J` and solves
`α'' - h α = 0` on `J`. -/
theorem isSecondOrderLinearSolOn_alphaVolterraSeries {J : Set ℝ} (hJo : IsOpen J)
    (hJc : Convex ℝ J) (h0 : (0 : ℝ) ∈ J) {h : ℝ → ℝ} (hh : ContinuousOn h J) :
    ODE.IsSecondOrderLinearSolOn (fun _ ↦ 1) 0 (fun x ↦ -h x) 0 J (alphaVolterraSeries h) := by
  refine (isSecondOrderLinearSolOn_normalForm_iff_integralEq hJo hJc h0 hh).mpr ?_
  refine ⟨continuousOn_alphaVolterraSeries hJo hJc h0 hh, 0, 1, fun x hx ↦ ?_⟩
  simpa only [zero_mul, add_zero] using
    alphaVolterraSeries_eq_one_add_doubleIntegral hJo hJc h0 hh hx

/-- Second-derivative identity `(2.1.27)`: `α''(x) = h(x) α(x)` on `J`. -/
theorem iteratedDeriv_two_alphaVolterraSeries {J : Set ℝ} (hJo : IsOpen J) (hJc : Convex ℝ J)
    (h0 : (0 : ℝ) ∈ J) {h : ℝ → ℝ} (hh : ContinuousOn h J) {x : ℝ} (hx : x ∈ J) :
    iteratedDeriv 2 (alphaVolterraSeries h) x = h x * alphaVolterraSeries h x := by
  have hpt := (isSecondOrderLinearSolOn_alphaVolterraSeries hJo hJc h0 hh).2 x hx
  simp only [ODE.secondOrderLinearOp_apply, Pi.zero_apply, one_mul, zero_mul, add_zero] at hpt
  linear_combination hpt

/-- **Uniqueness of the normalized normal-form solution**: any `C²` solution `α` of
`α'' - h α = 0` on `J` satisfying `α(0) = 1` and `α'(0) = 0` coincides with
`alphaVolterraSeries h` throughout `J`. -/
theorem eq_alphaVolterraSeries_of_isSecondOrderLinearSolOn {J : Set ℝ} (hJo : IsOpen J)
    (hJc : Convex ℝ J) (h0 : (0 : ℝ) ∈ J) {h α : ℝ → ℝ} (hh : ContinuousOn h J)
    (hsol : ODE.IsSecondOrderLinearSolOn (fun _ ↦ 1) 0 (fun x ↦ -h x) 0 J α)
    (hα0 : α 0 = 1) (hdα0 : deriv α 0 = 0) {x : ℝ} (hx : x ∈ J) :
    α x = alphaVolterraSeries h x := by
  obtain ⟨hαc, heq⟩ :=
    (isSecondOrderLinearSolOn_normalForm_ivp_iff_integralEq hJo hJc h0 hh).mp ⟨hsol, hα0, hdα0⟩
  have hvol : ∀ t ∈ J, α t = 1 + ∫ s in (0 : ℝ)..t, (t - s) * h s * α s := by
    intro t ht
    have hhαc : ContinuousOn (fun s ↦ h s * α s) J := hh.mul hαc
    rw [heq t ht, intervalIntegral_intervalIntegral_eq_sub_mul hJo hJc h0 ht hhαc]
    congr 1
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    ring
  rcases le_total 0 x with hx0 | hx0
  · have hsub : Icc (0 : ℝ) x ⊆ J := uIcc_of_le hx0 ▸ hJc.ordConnected.uIcc_subset h0 hx
    have hsol_v : MeasureTheory.IsVolterraSecondKindSolutionOn
        (volterraSecondOrderKernel h) 0 x (fun _ ↦ 1) α := by
      refine ⟨hαc.mono hsub, fun t ht ↦ ?_⟩
      rw [MeasureTheory.volterraOp_apply]
      simp_rw [volterraSecondOrderKernel_apply]
      linarith [hvol t (hsub ht)]
    rw [alphaVolterraSeries_apply]
    exact hsol_v.eq_volterraNeumannSolution hx0
      (continuousOn_volterraSecondOrderKernel_nonneg_Icc hJc h0 hh hx0 hx)
      continuousOn_const ⟨hx0, le_rfl⟩
  · set r : ℝ := -x
    have hr0 : 0 ≤ r := neg_nonneg.mpr hx0
    have hmap : ∀ s ∈ Icc (0 : ℝ) r, -s ∈ J := fun s hs ↦
      (uIcc_of_le hx0 ▸ hJc.ordConnected.uIcc_subset hx h0)
        ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hsol_v : MeasureTheory.IsVolterraSecondKindSolutionOn
        (volterraSecondOrderKernel fun s ↦ h (-s)) 0 r (fun _ ↦ 1) (fun s ↦ α (-s)) := by
      refine ⟨hαc.comp continuous_neg.continuousOn hmap, fun t ht ↦ ?_⟩
      have hnt := hvol (-t) (hmap t ht)
      have hcomp := intervalIntegral.integral_comp_neg
        (fun u ↦ (-t - u) * h u * α u) (a := (0 : ℝ)) (b := t)
      rw [neg_zero] at hcomp
      rw [intervalIntegral.integral_symm (-t) 0, ← hcomp, ← intervalIntegral.integral_neg] at hnt
      have hint_eq : (∫ s in (0 : ℝ)..t, -((-t - -s) * h (-s) * α (-s))) =
          ∫ s in (0 : ℝ)..t, volterraSecondOrderKernel (fun u ↦ h (-u)) t s (α (-s)) := by
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        rw [volterraSecondOrderKernel_apply]
        ring
      rw [MeasureTheory.volterraOp_apply, ← hint_eq]
      linarith [hnt]
    have heq_r := hsol_v.eq_volterraNeumannSolution hr0
      (continuousOn_volterraSecondOrderKernel (continuousOn_neg_Icc hJc h0 hh hx0 hx))
      continuousOn_const ⟨hr0, le_rfl⟩
    have hLHS : α x = α (-r) := by simp [r]
    rw [hLHS, heq_r, ← alphaVolterraSeries_apply, ← alphaVolterraSeries_neg, neg_neg]

end VolterraSeriesBridge

/-! ### 4. Repaired Explicit General Solution `(extra1)` and Nonnegativity Witness -/

section ExplicitGeneralSolution

/-- Continuity of `riccatiAuxKernel p q` on `J` when `p` is `C¹` and `q` is continuous on `J`. -/
theorem continuousOn_riccatiAuxKernel {p q : ℝ → ℝ} {J : Set ℝ}
    (hp : ∀ x ∈ J, ContDiffAt ℝ 1 p x) (hq : ContinuousOn q J) :
    ContinuousOn (riccatiAuxKernel p q) J := by
  have hpc : ContinuousOn p J := fun x hx ↦ (hp x hx).continuousAt.continuousWithinAt
  have hpdc : ContinuousOn (deriv p) J :=
    fun x hx ↦ (contDiffAt_deriv_of_succ (n := 0) (hp x hx)).continuousAt.continuousWithinAt
  rw [riccatiAuxKernel_def]
  exact ((hq.neg.add (hpdc.div_const 2)).add ((hpc.pow 2).div_const 4))

/-- The Volterra series `alphaVolterraSeries (riccatiAuxKernel p q)` and `betaFactor p 0` form a
recursive integrating-factor pair for `(p, q)` on any open convex interval `J` with `0 ∈ J`. -/
theorem isRecursiveIntegratingPairOn_alphaVolterraSeries_betaFactor {p q : ℝ → ℝ} {J : Set ℝ}
    (hJo : IsOpen J) (hJc : Convex ℝ J) (h0 : (0 : ℝ) ∈ J)
    (hp : ∀ x ∈ J, ContDiffAt ℝ 1 p x) (hq : ContinuousOn q J) :
    IsRecursiveIntegratingPairOn p q (alphaVolterraSeries (riccatiAuxKernel p q))
      (betaFactor p 0) J := by
  refine (isRecursiveIntegratingPairOn_betaFactor_iff hJo hJc h0 hp).mpr ?_
  exact isSecondOrderLinearSolOn_alphaVolterraSeries hJo hJc h0
    (continuousOn_riccatiAuxKernel hp hq)

/-- **Repaired Eq. `(extra1)`**: if `J` is an open convex interval with `0 ∈ J`, `p` is `C¹`, `q`
and `f` are continuous on `J`, and `alphaVolterraSeries (riccatiAuxKernel p q)` is nonvanishing on
`J`, then `secondOrderGeneralSol (alphaVolterraSeries (riccatiAuxKernel p q)) (betaFactor p 0) f
0 C₁ C₂` is a `C²` solution of `y'' + p y' + q y = f` on `J` for all `C₁, C₂ : ℝ`. -/
theorem isSecondOrderLinearSolOn_explicitVolterraGeneralSol {p q f : ℝ → ℝ} {J : Set ℝ}
    (hJo : IsOpen J) (hJc : Convex ℝ J) (h0 : (0 : ℝ) ∈ J)
    (hp : ∀ x ∈ J, ContDiffAt ℝ 1 p x) (hq : ContinuousOn q J) (hf : ContinuousOn f J)
    (hα0 : ∀ x ∈ J, alphaVolterraSeries (riccatiAuxKernel p q) x ≠ 0) (C₁ C₂ : ℝ) :
    ODE.IsSecondOrderLinearSolOn (fun _ ↦ 1) p q f J
      (secondOrderGeneralSol (alphaVolterraSeries (riccatiAuxKernel p q)) (betaFactor p 0) f
        0 C₁ C₂) :=
  isSecondOrderLinearSolOn_secondOrderGeneralSol hJo hJc h0 hf
    (isRecursiveIntegratingPairOn_alphaVolterraSeries_betaFactor hJo hJc h0 hp hq)
    hα0 (fun x _ ↦ betaFactor_ne_zero p 0 x) C₁ C₂

/-- **Necessity and sufficiency for `(extra1)`**: on the nonvanishing locus of `α`, every `C²`
solution of `y'' + p y' + q y = f` on `J` has the explicit Volterra general-solution form. -/
theorem isSecondOrderLinearSolOn_iff_exists_explicitVolterraGeneralSol {p q f y : ℝ → ℝ}
    {J : Set ℝ} (hJo : IsOpen J) (hJc : Convex ℝ J) (h0 : (0 : ℝ) ∈ J)
    (hp : ∀ x ∈ J, ContDiffAt ℝ 1 p x) (hq : ContinuousOn q J) (hf : ContinuousOn f J)
    (hα0 : ∀ x ∈ J, alphaVolterraSeries (riccatiAuxKernel p q) x ≠ 0) :
    ODE.IsSecondOrderLinearSolOn (fun _ ↦ 1) p q f J y ↔
      ∃ C₁ C₂ : ℝ, EqOn y
        (secondOrderGeneralSol (alphaVolterraSeries (riccatiAuxKernel p q)) (betaFactor p 0) f
          0 C₁ C₂) J :=
  isSecondOrderLinearSolOn_iff_exists_secondOrderGeneralSol hJo hJc h0 hf
    (isRecursiveIntegratingPairOn_alphaVolterraSeries_betaFactor hJo hJc h0 hp hq)
    hα0 (fun x _ ↦ betaFactor_ne_zero p 0 x)

private lemma iteratedVolterraOp_volterraSecondOrderKernel_nonneg {h : ℝ → ℝ} {b : ℝ}
    (hh : ∀ s ∈ Icc (0 : ℝ) b, 0 ≤ h s) (n : ℕ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) b) :
    0 ≤ MeasureTheory.iteratedVolterraOp (volterraSecondOrderKernel h) 0 n (fun _ ↦ 1) t := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [MeasureTheory.iteratedVolterraOp_succ, MeasureTheory.volterraOp_apply]
    refine intervalIntegral.integral_nonneg ht.1 fun s hs ↦ ?_
    rw [volterraSecondOrderKernel_apply]
    have hs_ab : s ∈ Icc (0 : ℝ) b := ⟨hs.1, hs.2.trans ht.2⟩
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hs.2) (hh s hs_ab)) (ih hs_ab)

/-- **Lower bound and nonvanishing criterion**: if `h` is continuous and nonnegative on an open
convex interval `J` with `0 ∈ J`, then `1 ≤ alphaVolterraSeries h x` (hence `≠ 0`) on `J`. -/
theorem one_le_alphaVolterraSeries_of_nonneg {J : Set ℝ} (hJo : IsOpen J) (hJc : Convex ℝ J)
    (h0 : (0 : ℝ) ∈ J) {h : ℝ → ℝ} (hh : ContinuousOn h J) (hh0 : ∀ s ∈ J, 0 ≤ h s)
    {x : ℝ} (hx : x ∈ J) :
    1 ≤ alphaVolterraSeries h x := by
  have hterm : ∀ n : ℕ, 0 ≤ doubleIntegralIter h n x := by
    intro n
    rw [doubleIntegralIter_eq_iteratedVolterraOp hJo hJc h0 hh n hx]
    rcases le_total 0 x with hx0 | hx0
    · refine iteratedVolterraOp_volterraSecondOrderKernel_nonneg (fun s hs ↦ ?_) n
        ⟨hx0, le_rfl⟩
      exact hh0 s ((uIcc_of_le hx0 ▸ hJc.ordConnected.uIcc_subset h0 hx) hs)
    · rw [← neg_neg x, iteratedVolterraOp_volterraSecondOrderKernel_neg]
      have hx0' : 0 ≤ -x := neg_nonneg.mpr hx0
      refine iteratedVolterraOp_volterraSecondOrderKernel_nonneg (fun s hs ↦ ?_) n
        ⟨hx0', le_rfl⟩
      have hsJ : -s ∈ J :=
        (uIcc_of_le hx0 ▸ hJc.ordConnected.uIcc_subset hx h0)
          ⟨by linarith [hs.2], by linarith [hs.1]⟩
      exact hh0 (-s) hsJ
  rw [alphaVolterraSeries_eq_tsum_doubleIntegralIter hJo hJc h0 hh hx]
  have hsum := summable_doubleIntegralIter hJo hJc h0 hh hx
  simpa only [doubleIntegralIter_zero] using hsum.le_tsum 0 fun n _ ↦ hterm n

/-- **Non-vacuity witness** for `isSecondOrderLinearSolOn_explicitVolterraGeneralSol`: on `J = univ`
with `p = 0`, `q = -1`, `f = 0`, `riccatiAuxKernel = 1 ≥ 0`, so `alphaVolterraSeries ≥ 1 ≠ 0`
globally and `secondOrderGeneralSol` solves `y'' - y = 0` on `univ`. -/
theorem exists_isSecondOrderLinearSolOn_explicitVolterraGeneralSol_witness :
    let α := alphaVolterraSeries (riccatiAuxKernel 0 fun _ ↦ -1)
    let β := betaFactor 0 0
    (∀ x : ℝ, 1 ≤ α x) ∧
      ODE.IsSecondOrderLinearSolOn (fun _ ↦ 1) 0 (fun _ ↦ -1) 0 Set.univ
        (secondOrderGeneralSol α β 0 0 1 1) := by
  have hkh : riccatiAuxKernel 0 (fun _ ↦ -1) = fun _ ↦ (1 : ℝ) := by
    ext x
    simp [riccatiAuxKernel_apply]
  have hα : ∀ x : ℝ, 1 ≤ alphaVolterraSeries (riccatiAuxKernel 0 fun _ ↦ -1) x := by
    intro x
    refine one_le_alphaVolterraSeries_of_nonneg isOpen_univ convex_univ (Set.mem_univ 0) ?_
      (fun s _ ↦ ?_) (Set.mem_univ x)
    · rw [hkh]; exact continuousOn_const
    · rw [hkh]; norm_num
  have hα_ne : ∀ x ∈ Set.univ, alphaVolterraSeries (riccatiAuxKernel 0 fun _ ↦ -1) x ≠ 0 :=
    fun x _ ↦ ne_of_gt (lt_of_lt_of_le zero_lt_one (hα x))
  exact ⟨hα, isSecondOrderLinearSolOn_explicitVolterraGeneralSol isOpen_univ convex_univ
    (Set.mem_univ 0) (fun _ _ ↦ contDiffAt_const) continuousOn_const continuousOn_const
    hα_ne 1 1⟩

end ExplicitGeneralSolution

end Papers.arxiv_2502_20688
