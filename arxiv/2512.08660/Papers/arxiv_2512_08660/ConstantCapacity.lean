module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Bratus, Tatiana Yakushkina,
   Vladimir Posvyanski, "Flow-Based Modelling of Population Dynamics with Consecutive Continuous
   Mutations", arXiv:2512.08660 (v1), https://arxiv.org/abs/2512.08660. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_08660.Model
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Analytical Solutions for Constant Carrying Capacity via Method of Characteristics

Method-of-characteristics explicit solutions and PDE verification for the first-order
mutation-selection advection-reaction equation (`μ = 0`) with constant carrying capacity `q`
(`Bratus2025.tex`, Section 3, Theorem 1 `\label{th:t1}`, and Section 4 parameter specializations).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2512_08660.characteristicZ`: characteristic growth integral `Z(x, t)`.
- `Papers.arxiv_2512_08660.characteristicZ_solves_pde`: proof that `Z` solves
  `∂ₜ Z + v(t) ∂ₓ Z = r(x, t) q` with `Z(x, 0) = 0`.
- `Papers.arxiv_2512_08660.solD₁Const`: explicit solution `u₁(x, t)` in the initial-data
  characteristic domain `D₁ = {(x, t) : x ≥ V(t), t ≥ 0}`.
- `Papers.arxiv_2512_08660.solD₁Const_denom_pos`,
  `Papers.arxiv_2512_08660.solD₁Const_denom_ne_zero`: positivity and non-vanishing of the `D₁`
  Bernoulli-logistic denominator for biologically bounded data `0 ≤ φ ≤ q`.
- `Papers.arxiv_2512_08660.characteristicMu`: boundary-adjusted characteristic integral `μ(x, t)`
  evaluating `r` strictly on `[0, ∞) × [0, ∞)` across `D₂`.
- `Papers.arxiv_2512_08660.characteristicMu_eq_sub_characteristicZ`: equivalence
  `μ(x, t) = Z(x, t) - Z(0, V⁻¹(V(t) - x))` (`Bratus2025.tex`, Eq. (216)).
- `Papers.arxiv_2512_08660.solD₂Const`: explicit solution `u₂(x, t)` in the boundary-inflow
  characteristic domain `D₂ = {(x, t) : 0 ≤ x < V(t), t ≥ 0}`.
- `Papers.arxiv_2512_08660.solD₂Const_denom_pos`,
  `Papers.arxiv_2512_08660.solD₂Const_denom_ne_zero`: positivity and non-vanishing of the `D₂`
  Bernoulli-logistic denominator for biologically bounded inflow `0 ≤ g ≤ q`.
- `Papers.arxiv_2512_08660.theorem_1_constant_capacity`: bundled Theorem 1
  under `[0, ∞) × [0, ∞)` regularity.
- `Papers.arxiv_2512_08660.errata_theorem1_continuous_r_disproof`,
  `Papers.arxiv_2512_08660.errata_theorem1_denominator_vanishing`: counterexamples showing
  necessity of spatial differentiability `r_x` and non-vanishing Bernoulli-logistic denominators
  for Theorem 1 (`Bratus2025.tex:164-189`).
- `Papers.arxiv_2512_08660.theorem_1_section4_specialization_param`,
  `Papers.arxiv_2512_08660.theorem_1_section4_specialization`,
  `Papers.arxiv_2512_08660.theorem_1_section4_decay_specialization`,
  `Papers.arxiv_2512_08660.theorem_1_section4_nonmonotone_specialization`: non-vacuous
  specializations to the Section 4 growth and inflow parameter sets (`Bratus2025.tex:291-340`).
-/

public section

open MeasureTheory Set Filter
open scoped Topology Interval

namespace Papers.arxiv_2512_08660

/-! ### Characteristic Integral `Z(x, t)` -/

/-- Characteristic growth integral
`Z(x, t) = q ∫₀ᵗ r(x - V(t) + V(τ), τ) dτ` solving `∂ₜ Z + v(t) ∂ₓ Z = r(x, t) q` with
`Z(x, 0) = 0` (`Bratus2025.tex`, Eq. (176)). -/
noncomputable def characteristicZ (r : ℝ → ℝ → ℝ) (v : ℝ → ℝ) (q x t : ℝ) : ℝ :=
  q * ∫ τ in (0 : ℝ)..t, r (x - cumulativeVelocity v t + cumulativeVelocity v τ) τ

lemma characteristicZ_def (r : ℝ → ℝ → ℝ) (v : ℝ → ℝ) (q x t : ℝ) :
    characteristicZ r v q x t =
      q * ∫ τ in (0 : ℝ)..t, r (x - cumulativeVelocity v t + cumulativeVelocity v τ) τ := by
  unfold characteristicZ; rfl

@[simp]
lemma characteristicZ_zero (r : ℝ → ℝ → ℝ) (v : ℝ → ℝ) (q x : ℝ) :
    characteristicZ r v q x 0 = 0 := by
  simp [characteristicZ]

/-- Partial derivative in `x` of `characteristicZ r v q` on `openCharacteristicRegion₁ v`
under `[0, ∞) × [0, ∞)` regularity. -/
theorem hasDerivAt_characteristicZ_x {r r_x : ℝ → ℝ → ℝ}
    (hr_cont : ContinuousOn (Function.uncurry r) (Ici 0 ×ˢ Ici 0))
    (hrx_cont : ContinuousOn (Function.uncurry r_x) (Ici 0 ×ˢ Ici 0))
    (hrx_deriv : ∀ x ≥ 0, ∀ t ≥ 0, HasDerivWithinAt (fun ξ ↦ r ξ t) (r_x x t) (Ici 0) x)
    {v : ℝ → ℝ} (hv : Continuous v) (hv_nonneg : ∀ τ ≥ 0, 0 ≤ v τ)
    (q : ℝ) {x₀ t₀ : ℝ} (ht₀ : 0 < t₀) (hx₀ : cumulativeVelocity v t₀ < x₀) :
    HasDerivAt (fun x ↦ characteristicZ r v q x t₀)
      (q * ∫ τ in (0 : ℝ)..t₀,
        r_x (x₀ - cumulativeVelocity v t₀ + cumulativeVelocity v τ) τ) x₀ := by
  simpa [characteristicZ_def] using
    (hasDerivAt_characteristicIntegral_x_nonneg hr_cont hrx_cont hrx_deriv hv hv_nonneg ht₀
      hx₀).const_mul q

/-- Partial derivative in `t` of `characteristicZ r v q` on `openCharacteristicRegion₁ v`
under `[0, ∞) × [0, ∞)` regularity. -/
theorem hasDerivAt_characteristicZ_t {r r_x : ℝ → ℝ → ℝ}
    (hr_cont : ContinuousOn (Function.uncurry r) (Ici 0 ×ˢ Ici 0))
    (hrx_cont : ContinuousOn (Function.uncurry r_x) (Ici 0 ×ˢ Ici 0))
    (hrx_deriv : ∀ x ≥ 0, ∀ t ≥ 0, HasDerivWithinAt (fun ξ ↦ r ξ t) (r_x x t) (Ici 0) x)
    {v : ℝ → ℝ} (hv : Continuous v) (hv_nonneg : ∀ τ ≥ 0, 0 ≤ v τ)
    (q : ℝ) {x₀ t₀ : ℝ} (ht₀ : 0 < t₀) (hx₀ : cumulativeVelocity v t₀ < x₀) :
    HasDerivAt (fun t ↦ characteristicZ r v q x₀ t)
      (q * (r x₀ t₀ - v t₀ *
        ∫ τ in (0 : ℝ)..t₀,
          r_x (x₀ - cumulativeVelocity v t₀ + cumulativeVelocity v τ) τ)) t₀ := by
  simpa [characteristicZ_def] using
    (hasDerivAt_characteristicIntegral_t_nonneg hr_cont hrx_cont hrx_deriv hv hv_nonneg ht₀
      hx₀).const_mul q

/-- `characteristicZ r v q` solves the linear characteristic transport equation
`∂ₜ Z + v(t) ∂ₓ Z = r(x, t) q` on `openCharacteristicRegion₁ v` (`Bratus2025.tex`, Eq. (176)). -/
theorem characteristicZ_solves_pde {r r_x : ℝ → ℝ → ℝ}
    (hr_cont : ContinuousOn (Function.uncurry r) (Ici 0 ×ˢ Ici 0))
    (hrx_cont : ContinuousOn (Function.uncurry r_x) (Ici 0 ×ˢ Ici 0))
    (hrx_deriv : ∀ x ≥ 0, ∀ t ≥ 0, HasDerivWithinAt (fun ξ ↦ r ξ t) (r_x x t) (Ici 0) x)
    {v : ℝ → ℝ} (hv : Continuous v) (hv_nonneg : ∀ τ ≥ 0, 0 ≤ v τ)
    (q : ℝ) {x t : ℝ} (ht : 0 < t) (hx : cumulativeVelocity v t < x) :
    advectionOperator v (characteristicZ r v q) x t = r x t * q := by
  rw [advectionOperator_def]
  rw [(hasDerivAt_characteristicZ_t hr_cont hrx_cont hrx_deriv hv hv_nonneg q ht hx).deriv]
  rw [(hasDerivAt_characteristicZ_x hr_cont hrx_cont hrx_deriv hv hv_nonneg q ht hx).deriv]
  ring

/-! ### Bernoulli-Logistic Characteristic Transport Identity -/

private theorem bernoulli_advection_solution
    {r : ℝ → ℝ → ℝ} {v : ℝ → ℝ} {H W : ℝ → ℝ → ℝ} {q x t H_x H_t W_x W_t : ℝ}
    (hH_x : HasDerivAt (fun ξ ↦ H ξ t) H_x x)
    (hH_t : HasDerivAt (fun s ↦ H x s) H_t t)
    (hW_x : HasDerivAt (fun ξ ↦ W ξ t) W_x x)
    (hW_t : HasDerivAt (fun s ↦ W x s) W_t t)
    (hH_pde : H_t + v t * H_x = 0)
    (hW_pde : W_t + v t * W_x = r x t * q)
    (hdenom : H x t + (q - H x t) * Real.exp (-W x t) ≠ 0) :
    advectionOperator v
      (fun ξ s ↦ (q * H ξ s) / (H ξ s + (q - H ξ s) * Real.exp (-W ξ s))) x t =
      localLogisticSource r (fun _ ↦ q)
        (fun ξ s ↦ (q * H ξ s) / (H ξ s + (q - H ξ s) * Real.exp (-W ξ s))) x t := by
  have hN_x : HasDerivAt (fun ξ ↦ q * H ξ t) (q * H_x) x := hH_x.const_mul q
  have hE_x : HasDerivAt (fun ξ ↦ Real.exp (-W ξ t)) (Real.exp (-W x t) * (-W_x)) x := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (-W x t)).comp x hW_x.neg
  have hD_x : HasDerivAt (fun ξ ↦ H ξ t + (q - H ξ t) * Real.exp (-W ξ t))
      (H_x + (-H_x * Real.exp (-W x t) + (q - H x t) * (Real.exp (-W x t) * (-W_x)))) x := by
    simpa using hH_x.fun_add ((hH_x.const_sub q).fun_mul hE_x)
  have hu_x := hN_x.fun_div hD_x hdenom
  have hN_t : HasDerivAt (fun s ↦ q * H x s) (q * H_t) t := hH_t.const_mul q
  have hE_t : HasDerivAt (fun s ↦ Real.exp (-W x s)) (Real.exp (-W x t) * (-W_t)) t := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (-W x t)).comp t hW_t.neg
  have hD_t : HasDerivAt (fun s ↦ H x s + (q - H x s) * Real.exp (-W x s))
      (H_t + (-H_t * Real.exp (-W x t) + (q - H x t) * (Real.exp (-W x t) * (-W_t)))) t := by
    simpa using hH_t.fun_add ((hH_t.const_sub q).fun_mul hE_t)
  have hu_t := hN_t.fun_div hD_t hdenom
  rw [advectionOperator_def, localLogisticSource_apply, hu_t.deriv, hu_x.deriv]
  have hHt_eq : H_t = -(v t * H_x) := by linarith
  have hWt_eq : W_t = r x t * q - v t * W_x := by linarith
  rw [hHt_eq, hWt_eq]
  field_simp [hdenom]
  ring

private lemma bernoulli_denom_pos {a q W : ℝ} (hq : 0 < q) (ha0 : 0 ≤ a) (haq : a ≤ q) :
    0 < a + (q - a) * Real.exp (-W) := by
  have hE : 0 < Real.exp (-W) := Real.exp_pos (-W)
  rcases eq_or_lt_of_le ha0 with rfl | ha_pos
  · rw [zero_add, sub_zero]
    exact mul_pos hq hE
  · have hprod : 0 ≤ (q - a) * Real.exp (-W) := mul_nonneg (sub_nonneg.mpr haq) hE.le
    linarith

/-! ### Solution in `D₁` (`x ≥ V(t)`) -/

/-- Explicit solution `u₁(x, t)` in the initial-data characteristic region
`D₁ = {(x, t) : x ≥ V(t), t ≥ 0}` (`Bratus2025.tex`, Eq. (170)). -/
noncomputable def solD₁Const (r : ℝ → ℝ → ℝ) (v : ℝ → ℝ) (φ : ℝ → ℝ) (q x t : ℝ) : ℝ :=
  (q * φ (x - cumulativeVelocity v t)) /
    (φ (x - cumulativeVelocity v t) +
      (q - φ (x - cumulativeVelocity v t)) * Real.exp (-characteristicZ r v q x t))

lemma solD₁Const_def (r : ℝ → ℝ → ℝ) (v : ℝ → ℝ) (φ : ℝ → ℝ) (q x t : ℝ) :
    solD₁Const r v φ q x t =
      (q * φ (x - cumulativeVelocity v t)) /
        (φ (x - cumulativeVelocity v t) +
          (q - φ (x - cumulativeVelocity v t)) * Real.exp (-characteristicZ r v q x t)) := by
  unfold solD₁Const; rfl

/-- At `t = 0`, `solD₁Const` recovers the initial profile `φ(x)` whenever `q ≠ 0`. -/
theorem solD₁Const_initial (r : ℝ → ℝ → ℝ) (v : ℝ → ℝ) (φ : ℝ → ℝ) {q : ℝ} (hq : q ≠ 0) (x : ℝ) :
    solD₁Const r v φ q x 0 = φ x := by
  rw [solD₁Const_def, cumulativeVelocity_zero, sub_zero, characteristicZ_zero, neg_zero,
    Real.exp_zero, mul_one, add_sub_cancel]
  exact mul_div_cancel_left₀ (φ x) hq

/-- Biological non-vanishing (positivity) of the `D₁` Bernoulli-logistic denominator when `0 < q`,
`0 ≤ φ ≤ q` on `[0, ∞)`, and `V(t) ≤ x`. -/
theorem solD₁Const_denom_pos (r : ℝ → ℝ → ℝ) (v : ℝ → ℝ) {φ : ℝ → ℝ} {q x t : ℝ}
    (hq : 0 < q) (hφ : ∀ y ≥ 0, 0 ≤ φ y ∧ φ y ≤ q)
    (hx : cumulativeVelocity v t ≤ x) :
    0 < φ (x - cumulativeVelocity v t) +
      (q - φ (x - cumulativeVelocity v t)) * Real.exp (-characteristicZ r v q x t) := by
  have hy := hφ (x - cumulativeVelocity v t) (sub_nonneg.mpr hx)
  exact bernoulli_denom_pos hq hy.1 hy.2

/-- Non-vanishing of the `D₁` Bernoulli-logistic denominator when `0 < q`, `0 ≤ φ ≤ q` on
`[0, ∞)`, and `V(t) ≤ x`. -/
theorem solD₁Const_denom_ne_zero (r : ℝ → ℝ → ℝ) (v : ℝ → ℝ) {φ : ℝ → ℝ} {q x t : ℝ}
    (hq : 0 < q) (hφ : ∀ y ≥ 0, 0 ≤ φ y ∧ φ y ≤ q)
    (hx : cumulativeVelocity v t ≤ x) :
    φ (x - cumulativeVelocity v t) +
      (q - φ (x - cumulativeVelocity v t)) * Real.exp (-characteristicZ r v q x t) ≠ 0 :=
  (solD₁Const_denom_pos r v hq hφ hx).ne'

/-- `solD₁Const` solves the local logistic advection-reaction PDE
`∂ₜ u₁ + v(t) ∂ₓ u₁ = r(x, t)(q - u₁)u₁` on `openCharacteristicRegion₁ v` wherever `φ` is
differentiable at `x - V(t)` and the denominator is nonzero (`Bratus2025.tex`, Theorem 1(i)). -/
theorem solD₁Const_solves_pde {r r_x : ℝ → ℝ → ℝ}
    (hr_cont : ContinuousOn (Function.uncurry r) (Ici 0 ×ˢ Ici 0))
    (hrx_cont : ContinuousOn (Function.uncurry r_x) (Ici 0 ×ˢ Ici 0))
    (hrx_deriv : ∀ x ≥ 0, ∀ t ≥ 0, HasDerivWithinAt (fun ξ ↦ r ξ t) (r_x x t) (Ici 0) x)
    {v : ℝ → ℝ} (hv : Continuous v) (hv_nonneg : ∀ τ ≥ 0, 0 ≤ v τ)
    {φ : ℝ → ℝ} {q x t : ℝ} (ht : 0 < t) (hx : cumulativeVelocity v t < x)
    (hφ : DifferentiableAt ℝ φ (x - cumulativeVelocity v t))
    (hdenom : φ (x - cumulativeVelocity v t) +
      (q - φ (x - cumulativeVelocity v t)) * Real.exp (-characteristicZ r v q x t) ≠ 0) :
    advectionOperator v (solD₁Const r v φ q) x t =
      localLogisticSource r (fun _ ↦ q) (solD₁Const r v φ q) x t := by
  let H : ℝ → ℝ → ℝ := fun ξ s ↦ φ (ξ - cumulativeVelocity v s)
  have hH_x : HasDerivAt (fun ξ ↦ H ξ t) (deriv φ (x - cumulativeVelocity v t)) x := by
    have hsub : HasDerivAt (fun ξ ↦ ξ - cumulativeVelocity v t) 1 x :=
      (hasDerivAt_id x).sub_const _
    simpa [H, Function.comp_def] using hφ.hasDerivAt.comp x hsub
  have hH_t : HasDerivAt (fun s ↦ H x s) (deriv φ (x - cumulativeVelocity v t) * (-v t)) t := by
    have hsub : HasDerivAt (fun s ↦ x - cumulativeVelocity v s) (-v t) t := by
      simpa using (hasDerivAt_cumulativeVelocity hv t).const_sub x
    simpa [H, Function.comp_def] using hφ.hasDerivAt.comp t hsub
  have hZ_x := hasDerivAt_characteristicZ_x hr_cont hrx_cont hrx_deriv hv hv_nonneg q ht hx
  have hZ_t := hasDerivAt_characteristicZ_t hr_cont hrx_cont hrx_deriv hv hv_nonneg q ht hx
  have hfn : solD₁Const r v φ q =
      fun ξ s ↦ (q * H ξ s) / (H ξ s + (q - H ξ s) *
        Real.exp (-characteristicZ r v q ξ s)) := by
    ext ξ s
    exact solD₁Const_def r v φ q ξ s
  rw [hfn]
  refine bernoulli_advection_solution hH_x hH_t hZ_x hZ_t (by ring) ?_ hdenom
  ring

/-! ### Boundary-Adjusted Characteristic Integral `μ(x, t)` and Solution in `D₂` (`0 ≤ x < V(t)`) -/

/-- Boundary-adjusted characteristic integral
`μ(x, t) = q ∫_{V⁻¹(V(t)-x)}^t r(x - V(t) + V(τ), τ) dτ`, evaluating `r` strictly at
nonnegative spatial arguments on `D₂ = {(x, t) : 0 ≤ x < V(t), t ≥ 0}`
(`Bratus2025.tex`, Eq. (216)). -/
noncomputable def characteristicMu (r : ℝ → ℝ → ℝ) (v : ℝ → ℝ) (q x t : ℝ) : ℝ :=
  q * ∫ τ in (inverseCumulativeVelocity v (cumulativeVelocity v t - x))..t,
    r (x - cumulativeVelocity v t + cumulativeVelocity v τ) τ

lemma characteristicMu_def (r : ℝ → ℝ → ℝ) (v : ℝ → ℝ) (q x t : ℝ) :
    characteristicMu r v q x t =
      q * ∫ τ in (inverseCumulativeVelocity v (cumulativeVelocity v t - x))..t,
        r (x - cumulativeVelocity v t + cumulativeVelocity v τ) τ := by
  unfold characteristicMu; rfl

/-- On the inflow boundary `x = 0` (`t > 0`), `characteristicMu` vanishes (`Bratus2025.tex`,
Eq. (221) corrected from the misprint `\mu(x,0)=0` to `\mu(0,t)=0`). -/
theorem characteristicMu_boundary_zero {v : ℝ → ℝ} (hv : Continuous v)
    (hv_pos : ∀ τ ≥ 0, 0 < v τ) (r : ℝ → ℝ → ℝ) (q : ℝ) {t : ℝ} (ht : 0 < t) :
    characteristicMu r v q 0 t = 0 := by
  have hV_mono := strictMonoOn_cumulativeVelocity hv hv_pos
  rw [characteristicMu_def, sub_zero,
    inverseCumulativeVelocity_cumulativeVelocity hV_mono ht.le,
    intervalIntegral.integral_same, mul_zero]

/-- On `D₂ = {(x, t) : 0 ≤ x ≤ V(t), t ≥ 0}`, when `r` is globally continuous,
`μ(x, t) = Z(x, t) - Z(0, V⁻¹(V(t) - x))` (`Bratus2025.tex`, Eq. (216)). -/
theorem characteristicMu_eq_sub_characteristicZ {r : ℝ → ℝ → ℝ}
    (hr_cont : Continuous (Function.uncurry r))
    {v : ℝ → ℝ} (hv : Continuous v)
    (q : ℝ) {x t : ℝ} (ht : 0 ≤ t) (hx0 : 0 ≤ x) (hxt : x ≤ cumulativeVelocity v t) :
    characteristicMu r v q x t =
      characteristicZ r v q x t -
        characteristicZ r v q 0 (inverseCumulativeVelocity v (cumulativeVelocity v t - x)) := by
  let y₂ := inverseCumulativeVelocity v (cumulativeVelocity v t - x)
  have hs_img : cumulativeVelocity v t - x ∈ cumulativeVelocity v '' Ici 0 :=
    mem_image_cumulativeVelocity_of_le hv ht (sub_nonneg.mpr hxt) (sub_le_self _ hx0)
  have hVy₂ : cumulativeVelocity v y₂ = cumulativeVelocity v t - x :=
    cumulativeVelocity_inverseCumulativeVelocity hs_img
  let f : ℝ → ℝ := fun τ ↦ r (x - cumulativeVelocity v t + cumulativeVelocity v τ) τ
  have hf_cont : Continuous f :=
    hr_cont.comp ((continuous_const.add (continuous_cumulativeVelocity hv)).prodMk continuous_id)
  have hadj : (∫ τ in (0 : ℝ)..y₂, f τ) + (∫ τ in y₂..t, f τ) = ∫ τ in (0 : ℝ)..t, f τ :=
    intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable 0 y₂) (hf_cont.intervalIntegrable y₂ t)
  have h_sub_int :
      (∫ τ in y₂..t, f τ) = (∫ τ in (0 : ℝ)..t, f τ) - (∫ τ in (0 : ℝ)..y₂, f τ) := by
    linarith
  have h_y₂_int : (∫ τ in (0 : ℝ)..y₂, f τ) =
      ∫ τ in (0 : ℝ)..y₂, r (0 - cumulativeVelocity v y₂ + cumulativeVelocity v τ) τ := by
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    have hshift : x - cumulativeVelocity v t + cumulativeVelocity v τ =
        0 - cumulativeVelocity v y₂ + cumulativeVelocity v τ := by
      linarith [hVy₂]
    simp [f, hshift]
  rw [characteristicMu_def, characteristicZ_def, characteristicZ_def]
  change q * (∫ τ in y₂..t, f τ) =
    q * (∫ τ in (0 : ℝ)..t, f τ) -
      q * ∫ τ in (0 : ℝ)..y₂, r (0 - cumulativeVelocity v y₂ + cumulativeVelocity v τ) τ
  rw [h_sub_int, h_y₂_int, mul_sub]

private def nonnegTaylorExt (r r_x : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  r (max x 0) (max t 0) + r_x 0 (max t 0) * min x 0

private def nonnegDerivExt (r_x : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  r_x (max x 0) (max t 0)

private lemma continuous_nonnegDerivExt {r_x : ℝ → ℝ → ℝ}
    (hrx_cont : ContinuousOn (Function.uncurry r_x) (Ici 0 ×ˢ Ici 0)) :
    Continuous (Function.uncurry (nonnegDerivExt r_x)) := by
  have hmap : Continuous (fun p : ℝ × ℝ ↦ (max p.1 0, max p.2 0)) :=
    (continuous_fst.max continuous_const).prodMk (continuous_snd.max continuous_const)
  exact hrx_cont.comp_continuous hmap fun p ↦ ⟨le_max_right p.1 0, le_max_right p.2 0⟩

private lemma continuous_nonnegTaylorExt {r r_x : ℝ → ℝ → ℝ}
    (hr_cont : ContinuousOn (Function.uncurry r) (Ici 0 ×ˢ Ici 0))
    (hrx_cont : ContinuousOn (Function.uncurry r_x) (Ici 0 ×ˢ Ici 0)) :
    Continuous (Function.uncurry (nonnegTaylorExt r r_x)) := by
  have h1 : Continuous (fun p : ℝ × ℝ ↦ Function.uncurry r (max p.1 0, max p.2 0)) :=
    hr_cont.comp_continuous
      ((continuous_fst.max continuous_const).prodMk (continuous_snd.max continuous_const))
      fun p ↦ ⟨le_max_right p.1 0, le_max_right p.2 0⟩
  have h2 : Continuous (fun p : ℝ × ℝ ↦ Function.uncurry r_x (0, max p.2 0)) :=
    hrx_cont.comp_continuous
      (continuous_const.prodMk (continuous_snd.max continuous_const))
      fun p ↦ ⟨le_rfl, le_max_right p.2 0⟩
  have h3 : Continuous (fun p : ℝ × ℝ ↦ min p.1 0) :=
    continuous_fst.min continuous_const
  exact h1.add (h2.mul h3)

private lemma hasDerivAt_nonnegTaylorExt {r r_x : ℝ → ℝ → ℝ}
    (hrx_deriv : ∀ x ≥ 0, ∀ t ≥ 0, HasDerivWithinAt (fun ξ ↦ r ξ t) (r_x x t) (Ici 0) x)
    (x t : ℝ) :
    HasDerivAt (fun ξ ↦ nonnegTaylorExt r r_x ξ t) (nonnegDerivExt r_x x t) x := by
  set t' : ℝ := max t 0
  have ht' : 0 ≤ t' := le_max_right t 0
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : (fun ξ ↦ nonnegTaylorExt r r_x ξ t) =ᶠ[𝓝 x]
        fun ξ ↦ r 0 t' + r_x 0 t' * ξ := by
      filter_upwards [Iio_mem_nhds hx] with ξ (hξ : ξ < 0)
      simp [nonnegTaylorExt, t', max_eq_right hξ.le, min_eq_left hξ.le]
    have hd : HasDerivAt (fun ξ ↦ r 0 t' + r_x 0 t' * ξ) (0 + r_x 0 t' * 1) x :=
      (hasDerivAt_const x (r 0 t')).add ((hasDerivAt_id x).const_mul (r_x 0 t'))
    rw [zero_add, mul_one] at hd
    have hderiv_eq : nonnegDerivExt r_x x t = r_x 0 t' := by
      simp [nonnegDerivExt, t', max_eq_right hx.le]
    rw [hderiv_eq]
    exact hd.congr_of_eventuallyEq hev
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    have hderiv_eq : nonnegDerivExt r_x 0 t = r_x 0 t' := by
      simp [nonnegDerivExt, t']
    rw [hderiv_eq]
    have h_compl : ({(0 : ℝ)}ᶜ : Set ℝ) = Iio 0 ∪ Ioi 0 := by
      ext s
      simp only [mem_compl_iff, mem_singleton_iff, mem_union, mem_Iio, mem_Ioi]
      exact ne_iff_lt_or_gt
    change Tendsto
      (fun s : ℝ ↦ s⁻¹ • (nonnegTaylorExt r r_x (0 + s) t - nonnegTaylorExt r r_x 0 t))
      (𝓝[{(0 : ℝ)}ᶜ] 0) (𝓝 (r_x 0 t'))
    rw [h_compl, nhdsWithin_union]
    refine Tendsto.sup ?_ ?_
    · have hev :
          (fun s : ℝ ↦ s⁻¹ • (nonnegTaylorExt r r_x (0 + s) t - nonnegTaylorExt r r_x 0 t))
          =ᶠ[𝓝[Iio 0] 0] fun _ ↦ r_x 0 t' := by
        filter_upwards [self_mem_nhdsWithin] with s (hs : s < 0)
        simp only [zero_add, nonnegTaylorExt, t', max_eq_right hs.le, min_eq_left hs.le,
          max_self, min_self, mul_zero, add_zero, add_sub_cancel_left, smul_eq_mul]
        rw [mul_comm (r_x 0 t') s, inv_mul_cancel_left₀ hs.ne]
      exact tendsto_const_nhds.congr' hev.symm
    · have hr0 : Tendsto (slope (fun ξ ↦ r ξ t') 0)
          (𝓝[Ici (0 : ℝ) \ {0}] 0) (𝓝 (r_x 0 t')) :=
        hasDerivWithinAt_iff_tendsto_slope.mp (hrx_deriv 0 le_rfl t' ht')
      have h_ici_eq : Ici (0 : ℝ) \ {0} = Ioi (0 : ℝ) := by
        ext s
        simp only [Set.mem_sdiff, mem_Ici, mem_singleton_iff, mem_Ioi]
        exact (and_congr_right fun _ ↦ ne_comm).trans lt_iff_le_and_ne.symm
      rw [h_ici_eq] at hr0
      have hev :
          (fun s : ℝ ↦ s⁻¹ • (nonnegTaylorExt r r_x (0 + s) t - nonnegTaylorExt r r_x 0 t))
          =ᶠ[𝓝[Ioi 0] 0] slope (fun ξ ↦ r ξ t') 0 := by
        filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
        rw [slope_def_module]
        simp [nonnegTaylorExt, t', max_eq_left hs.le, min_eq_right hs.le]
      exact hr0.congr' hev.symm
  · have hev : (fun ξ ↦ nonnegTaylorExt r r_x ξ t) =ᶠ[𝓝 x] fun ξ ↦ r ξ t' := by
      filter_upwards [Ioi_mem_nhds hx] with ξ (hξ : 0 < ξ)
      simp [nonnegTaylorExt, t', max_eq_left hξ.le, min_eq_right hξ.le]
    have hd : HasDerivAt (fun ξ ↦ r ξ t') (r_x x t') x :=
      (hrx_deriv x hx.le t' ht').hasDerivAt (Ici_mem_nhds hx)
    have hderiv_eq : nonnegDerivExt r_x x t = r_x x t' := by
      simp [nonnegDerivExt, t', max_eq_left hx.le]
    rw [hderiv_eq]
    exact hd.congr_of_eventuallyEq hev

private lemma characteristicMu_eq_sub_characteristicZ_ext {r r_x : ℝ → ℝ → ℝ}
    (hr_cont : ContinuousOn (Function.uncurry r) (Ici 0 ×ˢ Ici 0))
    (hrx_cont : ContinuousOn (Function.uncurry r_x) (Ici 0 ×ˢ Ici 0))
    {v : ℝ → ℝ} (hv : Continuous v) (hv_pos : ∀ τ ≥ 0, 0 < v τ)
    (q : ℝ) {x t : ℝ} (hp : (x, t) ∈ openCharacteristicRegion₂ v) :
    characteristicMu r v q x t =
      characteristicZ (nonnegTaylorExt r r_x) v q x t -
        characteristicZ (nonnegTaylorExt r r_x) v q 0
          (inverseCumulativeVelocity v (cumulativeVelocity v t - x)) := by
  have hp' := mem_openCharacteristicRegion₂_iff.mp hp
  have hV_mono := strictMonoOn_cumulativeVelocity hv hv_pos
  let y₂ := inverseCumulativeVelocity v (cumulativeVelocity v t - x)
  have hs_img : cumulativeVelocity v t - x ∈ cumulativeVelocity v '' Ici 0 :=
    mem_image_cumulativeVelocity_of_le hv hp'.2.2.le
      (sub_nonneg.mpr hp'.2.1.le) (sub_le_self _ hp'.1.le)
  have hy₂_nonneg : 0 ≤ y₂ := inverseCumulativeVelocity_nonneg hs_img
  have hVy₂ : cumulativeVelocity v y₂ = cumulativeVelocity v t - x :=
    cumulativeVelocity_inverseCumulativeVelocity hs_img
  have hy₂_le_t : y₂ ≤ t := by
    by_contra hlt
    have := hV_mono.monotoneOn hp'.2.2.le hy₂_nonneg (not_le.mp hlt).le
    linarith [hp'.1]
  have hmu_eq : characteristicMu r v q x t =
      characteristicMu (nonnegTaylorExt r r_x) v q x t := by
    rw [characteristicMu_def, characteristicMu_def]
    congr 1
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le hy₂_le_t] at hτ
    have hτ_nonneg : 0 ≤ τ := le_trans hy₂_nonneg hτ.1
    have hVτ_ge : cumulativeVelocity v y₂ ≤ cumulativeVelocity v τ :=
      hV_mono.monotoneOn hy₂_nonneg hτ_nonneg hτ.1
    have harg_nonneg : 0 ≤ x - cumulativeVelocity v t + cumulativeVelocity v τ := by
      linarith [hVy₂]
    simp [nonnegTaylorExt, max_eq_left harg_nonneg, min_eq_right harg_nonneg,
      max_eq_left hτ_nonneg]
  rw [hmu_eq]
  exact characteristicMu_eq_sub_characteristicZ
    (continuous_nonnegTaylorExt hr_cont hrx_cont) hv q
    hp'.2.2.le hp'.1.le hp'.2.1.le

private theorem hasDerivAt_invCumVel_sub_x {v : ℝ → ℝ} (hv : Continuous v)
    (hv_pos : ∀ τ ≥ 0, 0 < v τ) {x t : ℝ} (hp : (x, t) ∈ openCharacteristicRegion₂ v) :
    HasDerivAt (fun ξ ↦ inverseCumulativeVelocity v (cumulativeVelocity v t - ξ))
      (-(v (inverseCumulativeVelocity v (cumulativeVelocity v t - x)))⁻¹) x := by
  have hp' := mem_openCharacteristicRegion₂_iff.mp hp
  have hVinv := hasDerivAt_inverseCumulativeVelocity hv hv_pos hp'.2.2
    (sub_pos.mpr hp'.2.1) (sub_lt_self _ hp'.1)
  have hsub : HasDerivAt (fun ξ ↦ cumulativeVelocity v t - ξ) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub (cumulativeVelocity v t)
  simpa [Function.comp_def] using hVinv.comp x hsub

private theorem hasDerivAt_invCumVel_sub_t {v : ℝ → ℝ} (hv : Continuous v)
    (hv_pos : ∀ τ ≥ 0, 0 < v τ) {x t : ℝ} (hp : (x, t) ∈ openCharacteristicRegion₂ v) :
    HasDerivAt (fun s ↦ inverseCumulativeVelocity v (cumulativeVelocity v s - x))
      ((v (inverseCumulativeVelocity v (cumulativeVelocity v t - x)))⁻¹ * v t) t := by
  have hp' := mem_openCharacteristicRegion₂_iff.mp hp
  have hVinv := hasDerivAt_inverseCumulativeVelocity hv hv_pos hp'.2.2
    (sub_pos.mpr hp'.2.1) (sub_lt_self _ hp'.1)
  have hsub : HasDerivAt (fun s ↦ cumulativeVelocity v s - x) (v t) t :=
    (hasDerivAt_cumulativeVelocity hv t).sub_const x
  simpa [Function.comp_def] using hVinv.comp t hsub

private theorem hasDerivAt_characteristicMu_x {r r_x : ℝ → ℝ → ℝ}
    (hr_cont : ContinuousOn (Function.uncurry r) (Ici 0 ×ˢ Ici 0))
    (hrx_cont : ContinuousOn (Function.uncurry r_x) (Ici 0 ×ˢ Ici 0))
    (hrx_deriv : ∀ x ≥ 0, ∀ t ≥ 0, HasDerivWithinAt (fun ξ ↦ r ξ t) (r_x x t) (Ici 0) x)
    {v : ℝ → ℝ} (hv : Continuous v) (hv_pos : ∀ τ ≥ 0, 0 < v τ)
    (q : ℝ) {x t : ℝ} (hp : (x, t) ∈ openCharacteristicRegion₂ v) :
    HasDerivAt (fun ξ ↦ characteristicMu r v q ξ t)
      ((q * ∫ τ in (0 : ℝ)..t,
          nonnegDerivExt r_x (x - cumulativeVelocity v t + cumulativeVelocity v τ) τ) -
        (q * (nonnegTaylorExt r r_x 0 (inverseCumulativeVelocity v (cumulativeVelocity v t - x)) -
          v (inverseCumulativeVelocity v (cumulativeVelocity v t - x)) *
            ∫ τ in (0 : ℝ)..(inverseCumulativeVelocity v (cumulativeVelocity v t - x)),
              nonnegDerivExt r_x (0 - cumulativeVelocity v
                (inverseCumulativeVelocity v (cumulativeVelocity v t - x)) +
                cumulativeVelocity v τ) τ)) *
          (-(v (inverseCumulativeVelocity v (cumulativeVelocity v t - x)))⁻¹)) x := by
  let rExt := nonnegTaylorExt r r_x
  let rExt_x := nonnegDerivExt r_x
  have hrExt_cont := continuous_nonnegTaylorExt hr_cont hrx_cont
  have hrExt_x_cont := continuous_nonnegDerivExt hrx_cont
  have hrExt_deriv := hasDerivAt_nonnegTaylorExt hrx_deriv
  let y₂ := inverseCumulativeVelocity v (cumulativeVelocity v t - x)
  have hZ_x : HasDerivAt (fun ξ ↦ characteristicZ rExt v q ξ t)
      (q * ∫ τ in (0 : ℝ)..t,
        rExt_x (x - cumulativeVelocity v t + cumulativeVelocity v τ) τ) x := by
    simpa [characteristicZ_def] using
      (hasDerivAt_characteristicIntegral_x hrExt_cont hrExt_x_cont hrExt_deriv hv x t).const_mul q
  have hZ0_t : HasDerivAt (fun s ↦ characteristicZ rExt v q 0 s)
      (q * (rExt 0 y₂ - v y₂ *
        ∫ τ in (0 : ℝ)..y₂, rExt_x (0 - cumulativeVelocity v y₂ +
          cumulativeVelocity v τ) τ)) y₂ := by
    simpa [characteristicZ_def] using
      (hasDerivAt_characteristicIntegral_t hrExt_cont hrExt_x_cont hrExt_deriv hv 0 y₂).const_mul q
  have hy_x := hasDerivAt_invCumVel_sub_x hv hv_pos hp
  have hP_x : HasDerivAt
      (fun ξ ↦ characteristicZ rExt v q 0
        (inverseCumulativeVelocity v (cumulativeVelocity v t - ξ)))
      ((q * (rExt 0 y₂ - v y₂ *
        ∫ τ in (0 : ℝ)..y₂,
          rExt_x (0 - cumulativeVelocity v y₂ + cumulativeVelocity v τ) τ)) *
        (-(v y₂)⁻¹)) x := by
    simpa [Function.comp_def, y₂] using hZ0_t.comp x hy_x
  have hp' := mem_openCharacteristicRegion₂_iff.mp hp
  refine (hZ_x.sub hP_x).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hp'.1 hp'.2.1] with ξ hξ
  exact characteristicMu_eq_sub_characteristicZ_ext hr_cont hrx_cont hv hv_pos q
    (mem_openCharacteristicRegion₂_iff.mpr ⟨hξ.1, hξ.2, hp'.2.2⟩)

private theorem hasDerivAt_characteristicMu_t {r r_x : ℝ → ℝ → ℝ}
    (hr_cont : ContinuousOn (Function.uncurry r) (Ici 0 ×ˢ Ici 0))
    (hrx_cont : ContinuousOn (Function.uncurry r_x) (Ici 0 ×ˢ Ici 0))
    (hrx_deriv : ∀ x ≥ 0, ∀ t ≥ 0, HasDerivWithinAt (fun ξ ↦ r ξ t) (r_x x t) (Ici 0) x)
    {v : ℝ → ℝ} (hv : Continuous v) (hv_pos : ∀ τ ≥ 0, 0 < v τ)
    (q : ℝ) {x t : ℝ} (hp : (x, t) ∈ openCharacteristicRegion₂ v) :
    HasDerivAt (fun s ↦ characteristicMu r v q x s)
      ((q * (nonnegTaylorExt r r_x x t - v t *
          ∫ τ in (0 : ℝ)..t,
            nonnegDerivExt r_x (x - cumulativeVelocity v t + cumulativeVelocity v τ) τ)) -
        (q * (nonnegTaylorExt r r_x 0 (inverseCumulativeVelocity v (cumulativeVelocity v t - x)) -
          v (inverseCumulativeVelocity v (cumulativeVelocity v t - x)) *
            ∫ τ in (0 : ℝ)..(inverseCumulativeVelocity v (cumulativeVelocity v t - x)),
              nonnegDerivExt r_x (0 - cumulativeVelocity v
                (inverseCumulativeVelocity v (cumulativeVelocity v t - x)) +
                cumulativeVelocity v τ) τ)) *
          ((v (inverseCumulativeVelocity v (cumulativeVelocity v t - x)))⁻¹ * v t)) t := by
  let rExt := nonnegTaylorExt r r_x
  let rExt_x := nonnegDerivExt r_x
  have hrExt_cont := continuous_nonnegTaylorExt hr_cont hrx_cont
  have hrExt_x_cont := continuous_nonnegDerivExt hrx_cont
  have hrExt_deriv := hasDerivAt_nonnegTaylorExt hrx_deriv
  let y₂ := inverseCumulativeVelocity v (cumulativeVelocity v t - x)
  have hZ_t : HasDerivAt (fun s ↦ characteristicZ rExt v q x s)
      (q * (rExt x t - v t *
        ∫ τ in (0 : ℝ)..t,
          rExt_x (x - cumulativeVelocity v t + cumulativeVelocity v τ) τ)) t := by
    simpa [characteristicZ_def] using
      (hasDerivAt_characteristicIntegral_t hrExt_cont hrExt_x_cont hrExt_deriv hv x t).const_mul q
  have hZ0_t : HasDerivAt (fun s ↦ characteristicZ rExt v q 0 s)
      (q * (rExt 0 y₂ - v y₂ *
        ∫ τ in (0 : ℝ)..y₂, rExt_x (0 - cumulativeVelocity v y₂ +
          cumulativeVelocity v τ) τ)) y₂ := by
    simpa [characteristicZ_def] using
      (hasDerivAt_characteristicIntegral_t hrExt_cont hrExt_x_cont hrExt_deriv hv 0 y₂).const_mul q
  have hy_t := hasDerivAt_invCumVel_sub_t hv hv_pos hp
  have hP_t : HasDerivAt
      (fun s ↦ characteristicZ rExt v q 0
        (inverseCumulativeVelocity v (cumulativeVelocity v s - x)))
      ((q * (rExt 0 y₂ - v y₂ *
        ∫ τ in (0 : ℝ)..y₂,
          rExt_x (0 - cumulativeVelocity v y₂ + cumulativeVelocity v τ) τ)) *
        ((v y₂)⁻¹ * v t)) t := by
    simpa [Function.comp_def, y₂] using hZ0_t.comp t hy_t
  have hp' := mem_openCharacteristicRegion₂_iff.mp hp
  refine (hZ_t.sub hP_t).congr_of_eventuallyEq ?_
  have hV_mem : {s : ℝ | x < cumulativeVelocity v s} ∈ 𝓝 t :=
    (continuous_cumulativeVelocity hv).continuousAt.preimage_mem_nhds (Ioi_mem_nhds hp'.2.1)
  filter_upwards [inter_mem (Ioi_mem_nhds hp'.2.2) hV_mem] with s ⟨(hs0 : 0 < s), (hsV : x < _)⟩
  exact characteristicMu_eq_sub_characteristicZ_ext hr_cont hrx_cont hv hv_pos q
    (mem_openCharacteristicRegion₂_iff.mpr ⟨hp'.1, hsV, hs0⟩)

/-- On `openCharacteristicRegion₂ v` (`0 < x < V(t), 0 < t`), `characteristicMu` solves
`∂ₜ μ + v(t) ∂ₓ μ = r(x, t) q` under `[0, ∞) × [0, ∞)` regularity (`Bratus2025.tex`, Eq. (220)). -/
theorem characteristicMu_solves_pde {r r_x : ℝ → ℝ → ℝ}
    (hr_cont : ContinuousOn (Function.uncurry r) (Ici 0 ×ˢ Ici 0))
    (hrx_cont : ContinuousOn (Function.uncurry r_x) (Ici 0 ×ˢ Ici 0))
    (hrx_deriv : ∀ x ≥ 0, ∀ t ≥ 0, HasDerivWithinAt (fun ξ ↦ r ξ t) (r_x x t) (Ici 0) x)
    {v : ℝ → ℝ} (hv : Continuous v) (hv_pos : ∀ τ ≥ 0, 0 < v τ)
    (q : ℝ) {x t : ℝ} (hp : (x, t) ∈ openCharacteristicRegion₂ v) :
    advectionOperator v (characteristicMu r v q) x t = r x t * q := by
  have hp' := mem_openCharacteristicRegion₂_iff.mp hp
  have hr_eq : nonnegTaylorExt r r_x x t = r x t := by
    simp [nonnegTaylorExt, max_eq_left hp'.1.le, min_eq_right hp'.1.le, max_eq_left hp'.2.2.le]
  rw [advectionOperator_def]
  rw [(hasDerivAt_characteristicMu_t hr_cont hrx_cont hrx_deriv hv hv_pos q hp).deriv]
  rw [(hasDerivAt_characteristicMu_x hr_cont hrx_cont hrx_deriv hv hv_pos q hp).deriv]
  rw [hr_eq]
  ring

/-- Explicit solution `u₂(x, t)` in the boundary-inflow characteristic region
`D₂ = {(x, t) : 0 ≤ x < V(t), t ≥ 0}` (`Bratus2025.tex`, Eq. (184)). -/
noncomputable def solD₂Const (r : ℝ → ℝ → ℝ) (v : ℝ → ℝ) (g : ℝ → ℝ) (q x t : ℝ) : ℝ :=
  (q * g (inverseCumulativeVelocity v (cumulativeVelocity v t - x))) /
    (g (inverseCumulativeVelocity v (cumulativeVelocity v t - x)) +
      (q - g (inverseCumulativeVelocity v (cumulativeVelocity v t - x))) *
        Real.exp (-characteristicMu r v q x t))

lemma solD₂Const_def (r : ℝ → ℝ → ℝ) (v : ℝ → ℝ) (g : ℝ → ℝ) (q x t : ℝ) :
    solD₂Const r v g q x t =
      (q * g (inverseCumulativeVelocity v (cumulativeVelocity v t - x))) /
        (g (inverseCumulativeVelocity v (cumulativeVelocity v t - x)) +
          (q - g (inverseCumulativeVelocity v (cumulativeVelocity v t - x))) *
            Real.exp (-characteristicMu r v q x t)) := by
  unfold solD₂Const; rfl

/-- Along the inflow boundary `x = 0` (`t > 0`), `solD₂Const` recovers `g(t)` whenever `q ≠ 0` and
`v` is continuous and strictly positive on `[0, ∞)`. -/
theorem solD₂Const_boundary (r : ℝ → ℝ → ℝ) {v : ℝ → ℝ} (hv : Continuous v)
    (hv_pos : ∀ τ ≥ 0, 0 < v τ) (g : ℝ → ℝ) {q : ℝ} (hq : q ≠ 0) {t : ℝ} (ht : 0 < t) :
    solD₂Const r v g q 0 t = g t := by
  have hV_mono := strictMonoOn_cumulativeVelocity hv hv_pos
  rw [solD₂Const_def, sub_zero,
    inverseCumulativeVelocity_cumulativeVelocity hV_mono ht.le,
    characteristicMu_boundary_zero hv hv_pos r q ht, neg_zero, Real.exp_zero, mul_one,
    add_sub_cancel]
  exact mul_div_cancel_left₀ (g t) hq

/-- Biological non-vanishing (positivity) of the `D₂` Bernoulli-logistic denominator when `0 < q`,
`0 ≤ g ≤ q` on `[0, ∞)`, and `0 ≤ x ≤ V(t)`, `0 ≤ t`. -/
theorem solD₂Const_denom_pos (r : ℝ → ℝ → ℝ) {v : ℝ → ℝ} (hv : Continuous v)
    {g : ℝ → ℝ} {q x t : ℝ} (hq : 0 < q) (hg : ∀ y ≥ 0, 0 ≤ g y ∧ g y ≤ q)
    (ht : 0 ≤ t) (hx0 : 0 ≤ x) (hxt : x ≤ cumulativeVelocity v t) :
    0 < g (inverseCumulativeVelocity v (cumulativeVelocity v t - x)) +
      (q - g (inverseCumulativeVelocity v (cumulativeVelocity v t - x))) *
        Real.exp (-characteristicMu r v q x t) := by
  have hy₂_nonneg : 0 ≤ inverseCumulativeVelocity v (cumulativeVelocity v t - x) :=
    inverseCumulativeVelocity_nonneg
      (mem_image_cumulativeVelocity_of_le hv ht (sub_nonneg.mpr hxt) (sub_le_self _ hx0))
  have hy := hg _ hy₂_nonneg
  exact bernoulli_denom_pos hq hy.1 hy.2

/-- Non-vanishing of the `D₂` Bernoulli-logistic denominator when `0 < q`, `0 ≤ g ≤ q` on
`[0, ∞)`, and `0 ≤ x ≤ V(t)`, `0 ≤ t`. -/
theorem solD₂Const_denom_ne_zero (r : ℝ → ℝ → ℝ) {v : ℝ → ℝ} (hv : Continuous v)
    {g : ℝ → ℝ} {q x t : ℝ} (hq : 0 < q) (hg : ∀ y ≥ 0, 0 ≤ g y ∧ g y ≤ q)
    (ht : 0 ≤ t) (hx0 : 0 ≤ x) (hxt : x ≤ cumulativeVelocity v t) :
    g (inverseCumulativeVelocity v (cumulativeVelocity v t - x)) +
      (q - g (inverseCumulativeVelocity v (cumulativeVelocity v t - x))) *
        Real.exp (-characteristicMu r v q x t) ≠ 0 :=
  (solD₂Const_denom_pos r hv hq hg ht hx0 hxt).ne'

/-- `solD₂Const` solves the local logistic advection-reaction PDE
`∂ₜ u₂ + v(t) ∂ₓ u₂ = r(x, t)(q - u₂)u₂` on `openCharacteristicRegion₂ v` under `[0, ∞) × [0, ∞)`
regularity whenever `g` is differentiable at `y₂ = V⁻¹(V(t) - x)` and the denominator is nonzero
(`Bratus2025.tex`, Theorem 1(ii)). -/
theorem solD₂Const_solves_pde {r r_x : ℝ → ℝ → ℝ}
    (hr_cont : ContinuousOn (Function.uncurry r) (Ici 0 ×ˢ Ici 0))
    (hrx_cont : ContinuousOn (Function.uncurry r_x) (Ici 0 ×ˢ Ici 0))
    (hrx_deriv : ∀ x ≥ 0, ∀ t ≥ 0, HasDerivWithinAt (fun ξ ↦ r ξ t) (r_x x t) (Ici 0) x)
    {v : ℝ → ℝ} (hv : Continuous v) (hv_pos : ∀ τ ≥ 0, 0 < v τ)
    {g : ℝ → ℝ} {q x t : ℝ} (hp : (x, t) ∈ openCharacteristicRegion₂ v)
    (hg : DifferentiableAt ℝ g (inverseCumulativeVelocity v (cumulativeVelocity v t - x)))
    (hdenom : g (inverseCumulativeVelocity v (cumulativeVelocity v t - x)) +
      (q - g (inverseCumulativeVelocity v (cumulativeVelocity v t - x))) *
        Real.exp (-characteristicMu r v q x t) ≠ 0) :
    advectionOperator v (solD₂Const r v g q) x t =
      localLogisticSource r (fun _ ↦ q) (solD₂Const r v g q) x t := by
  let H : ℝ → ℝ → ℝ :=
    fun ξ s ↦ g (inverseCumulativeVelocity v (cumulativeVelocity v s - ξ))
  let y₂ := inverseCumulativeVelocity v (cumulativeVelocity v t - x)
  have hH_x : HasDerivAt (fun ξ ↦ H ξ t) (deriv g y₂ * (-(v y₂)⁻¹)) x := by
    simpa [H, Function.comp_def, y₂] using
      hg.hasDerivAt.comp x (hasDerivAt_invCumVel_sub_x hv hv_pos hp)
  have hH_t : HasDerivAt (fun s ↦ H x s) (deriv g y₂ * ((v y₂)⁻¹ * v t)) t := by
    simpa [H, Function.comp_def, y₂] using
      hg.hasDerivAt.comp t (hasDerivAt_invCumVel_sub_t hv hv_pos hp)
  have hμ_x := hasDerivAt_characteristicMu_x hr_cont hrx_cont hrx_deriv hv hv_pos q hp
  have hμ_t := hasDerivAt_characteristicMu_t hr_cont hrx_cont hrx_deriv hv hv_pos q hp
  have hfn : solD₂Const r v g q =
      fun ξ s ↦ (q * H ξ s) / (H ξ s + (q - H ξ s) *
        Real.exp (-characteristicMu r v q ξ s)) := by
    ext ξ s
    exact solD₂Const_def r v g q ξ s
  rw [hfn]
  have hp' := mem_openCharacteristicRegion₂_iff.mp hp
  have hr_eq : nonnegTaylorExt r r_x x t = r x t := by
    simp [nonnegTaylorExt, max_eq_left hp'.1.le, min_eq_right hp'.1.le, max_eq_left hp'.2.2.le]
  refine bernoulli_advection_solution hH_x hH_t hμ_x hμ_t (by ring) ?_ hdenom
  rw [hr_eq]
  ring

/-! ### Interface Continuity and Bundled Theorem 1 -/

/-- When `φ 0 = g 0`, the two piecewise branches `solD₁Const` and `solD₂Const` agree along the
characteristic interface `x = V(t)`. -/
theorem solD₁Const_eq_solD₂Const_on_interface (r : ℝ → ℝ → ℝ) {v : ℝ → ℝ}
    (hv : Continuous v) (hv_pos : ∀ τ ≥ 0, 0 < v τ) {φ g : ℝ → ℝ} (hφg : φ 0 = g 0)
    (q t : ℝ) :
    solD₁Const r v φ q (cumulativeVelocity v t) t =
      solD₂Const r v g q (cumulativeVelocity v t) t := by
  have hV_mono := strictMonoOn_cumulativeVelocity hv hv_pos
  rw [solD₁Const_def, solD₂Const_def, characteristicMu_def, characteristicZ_def, sub_self,
    inverseCumulativeVelocity_zero hV_mono, hφg]

/-- **Theorem 1** (`Bratus2025.tex`): For constant carrying capacity `q ≠ 0`,
continuous strictly positive mutation rate `v`, growth rate `r` continuous on `[0, ∞) × [0, ∞)`
with continuous partial derivative `r_x` on `[0, ∞) × [0, ∞)`, and differentiable initial/boundary
data `φ, g` on `[0, ∞)` matching at the origin (`φ 0 = g 0`), `characteristicZ` solves the linear
characteristic transport equation with `Z(x, 0) = 0`, and the piecewise characteristic formulas
`solD₁Const` on `D₁` and `solD₂Const` on `D₂` satisfy initial data on `x ≥ 0`, boundary inflow on
`t > 0`, the first-order logistic advection-reaction PDE on `openCharacteristicRegion₁ v` and
`openCharacteristicRegion₂ v`, and interface continuity across `x = V(t)`. -/
theorem theorem_1_constant_capacity
    {r r_x : ℝ → ℝ → ℝ} {v φ g : ℝ → ℝ} {q : ℝ}
    (hr_cont : ContinuousOn (Function.uncurry r) (Ici 0 ×ˢ Ici 0))
    (hrx_cont : ContinuousOn (Function.uncurry r_x) (Ici 0 ×ˢ Ici 0))
    (hrx_deriv : ∀ x ≥ 0, ∀ t ≥ 0, HasDerivWithinAt (fun ξ ↦ r ξ t) (r_x x t) (Ici 0) x)
    (hv : Continuous v)
    (hv_pos : ∀ τ ≥ 0, 0 < v τ)
    (hφ_diff : ∀ x ≥ 0, DifferentiableAt ℝ φ x)
    (hg_diff : ∀ t ≥ 0, DifferentiableAt ℝ g t)
    (hφg : φ 0 = g 0)
    (hq : q ≠ 0)
    (hdenom₁ : ∀ p ∈ openCharacteristicRegion₁ v,
      φ (p.1 - cumulativeVelocity v p.2) +
        (q - φ (p.1 - cumulativeVelocity v p.2)) *
          Real.exp (-characteristicZ r v q p.1 p.2) ≠ 0)
    (hdenom₂ : ∀ p ∈ openCharacteristicRegion₂ v,
      g (inverseCumulativeVelocity v (cumulativeVelocity v p.2 - p.1)) +
        (q - g (inverseCumulativeVelocity v (cumulativeVelocity v p.2 - p.1))) *
          Real.exp (-characteristicMu r v q p.1 p.2) ≠ 0) :
    (∀ x ≥ 0, solD₁Const r v φ q x 0 = φ x) ∧
    (∀ t > 0, solD₂Const r v g q 0 t = g t) ∧
    (∀ p ∈ openCharacteristicRegion₁ v,
      advectionOperator v (characteristicZ r v q) p.1 p.2 = r p.1 p.2 * q ∧
        characteristicZ r v q p.1 0 = 0) ∧
    (∀ p ∈ openCharacteristicRegion₁ v,
      advectionOperator v (solD₁Const r v φ q) p.1 p.2 =
        localLogisticSource r (fun _ ↦ q) (solD₁Const r v φ q) p.1 p.2) ∧
    (∀ p ∈ openCharacteristicRegion₂ v,
      advectionOperator v (solD₂Const r v g q) p.1 p.2 =
        localLogisticSource r (fun _ ↦ q) (solD₂Const r v g q) p.1 p.2) ∧
    (∀ t ≥ 0, solD₁Const r v φ q (cumulativeVelocity v t) t =
      solD₂Const r v g q (cumulativeVelocity v t) t) := by
  have hv_nonneg : ∀ τ ≥ 0, 0 ≤ v τ := fun τ hτ ↦ (hv_pos τ hτ).le
  refine ⟨fun x _ ↦ solD₁Const_initial r v φ hq x,
    fun t ht ↦ solD₂Const_boundary r hv hv_pos g hq ht,
    fun p hp ↦ ?_,
    fun p hp ↦ ?_,
    fun p hp ↦ ?_,
    fun t _ ↦ solD₁Const_eq_solD₂Const_on_interface r hv hv_pos hφg q t⟩
  · have hp' := mem_openCharacteristicRegion₁_iff.mp hp
    exact ⟨characteristicZ_solves_pde hr_cont hrx_cont hrx_deriv hv hv_nonneg q hp'.2 hp'.1,
      characteristicZ_zero r v q p.1⟩
  · have hp' := mem_openCharacteristicRegion₁_iff.mp hp
    exact solD₁Const_solves_pde hr_cont hrx_cont hrx_deriv hv hv_nonneg hp'.2 hp'.1
      (hφ_diff _ (sub_nonneg.mpr hp'.1.le)) (hdenom₁ p hp)
  · have hp' := mem_openCharacteristicRegion₂_iff.mp hp
    have hy₂_nonneg : 0 ≤ inverseCumulativeVelocity v (cumulativeVelocity v p.2 - p.1) :=
      inverseCumulativeVelocity_nonneg
        (mem_image_cumulativeVelocity_of_le hv hp'.2.2.le
          (sub_nonneg.mpr hp'.2.1.le) (sub_le_self _ hp'.1.le))
    exact solD₂Const_solves_pde hr_cont hrx_cont hrx_deriv hv hv_pos hp
      (hg_diff _ hy₂_nonneg) (hdenom₂ p hp)

/-! ### Counterexamples for Theorem 1 Regularity and Denominator Hypotheses -/

private lemma cumulativeVelocity_const_one (t : ℝ) :
    cumulativeVelocity (fun _ : ℝ ↦ 1) t = t := by
  rw [cumulativeVelocity_def, intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]

private lemma not_differentiableAt_abs_sub_two :
    ¬ DifferentiableAt ℝ (fun ξ : ℝ ↦ |ξ - 2|) 2 := by
  intro h
  have hcomp : DifferentiableAt ℝ (fun y : ℝ ↦ |y|) 0 := by
    have heq : (fun y : ℝ ↦ |(y + 2) - 2|) = (fun y : ℝ ↦ |y|) := by
      ext y; ring_nf
    have hshift : DifferentiableAt ℝ (fun y : ℝ ↦ y + 2) 0 := differentiableAt_id.add_const 2
    have h0 : (0 : ℝ) + 2 = 2 := by norm_num
    rw [← h0] at h
    simpa [heq, Function.comp_def] using h.comp 0 hshift
  exact not_differentiableAt_abs_zero hcomp

private lemma not_differentiableAt_mul_abs_one_sub :
    ¬ DifferentiableAt ℝ (fun s : ℝ ↦ s * (1 + |1 - s|)) 1 := by
  intro h
  have hdiv : DifferentiableAt ℝ (fun s : ℝ ↦ (s * (1 + |1 - s|)) / s) 1 :=
    h.fun_div differentiableAt_id one_ne_zero
  have hev : (fun s : ℝ ↦ (s * (1 + |1 - s|)) / s) =ᶠ[𝓝 (1 : ℝ)]
      fun s : ℝ ↦ 1 + |1 - s| := by
    filter_upwards [Ioi_mem_nhds zero_lt_one] with s (hs : 0 < s)
    rw [mul_div_cancel_left₀ _ hs.ne']
  have habs_add : DifferentiableAt ℝ (fun s : ℝ ↦ 1 + |1 - s|) 1 :=
    hdiv.congr_of_eventuallyEq hev.symm
  have habs_sub : DifferentiableAt ℝ (fun s : ℝ ↦ |1 - s|) 1 := by
    have heq : (fun s : ℝ ↦ |1 - s|) = fun s : ℝ ↦ (1 + |1 - s|) - 1 := by
      ext s; ring
    rw [heq]
    exact habs_add.sub_const 1
  have habs_zero : DifferentiableAt ℝ (fun y : ℝ ↦ |y|) 0 := by
    have heq : (fun y : ℝ ↦ |1 - (1 - y)|) = (fun y : ℝ ↦ |y|) := by
      ext y; ring_nf
    have h1y : DifferentiableAt ℝ (fun y : ℝ ↦ (1 : ℝ) - y) 0 :=
      (differentiableAt_const (1 : ℝ)).sub differentiableAt_id
    have h10 : (1 : ℝ) - 0 = 1 := by norm_num
    rw [← h10] at habs_sub
    simpa [heq, Function.comp_def] using habs_sub.comp 0 h1y
  exact not_differentiableAt_abs_zero habs_zero

private lemma not_differentiableAt_logistic_of_not_differentiableAt
    {f : ℝ → ℝ} {x₀ : ℝ} (hf : ¬ DifferentiableAt ℝ f x₀) :
    ¬ DifferentiableAt ℝ (fun x ↦ (1 / 2 : ℝ) / ((1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.exp (-f x)))
      x₀ := by
  intro h
  have hu_pos : 0 < (1 / 2 : ℝ) / ((1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.exp (-f x₀)) := by
    positivity
  have hinv : DifferentiableAt ℝ
      (fun x ↦ (1 / 2 : ℝ) /
        ((1 / 2 : ℝ) / ((1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.exp (-f x)))) x₀ :=
    (differentiableAt_const (1 / 2 : ℝ)).fun_div h hu_pos.ne'
  have hdiv_eq :
      (fun x ↦ (1 / 2 : ℝ) /
        ((1 / 2 : ℝ) / ((1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.exp (-f x))) - (1 / 2 : ℝ)) =
      fun x ↦ (1 / 2 : ℝ) * Real.exp (-f x) := by
    ext x
    have hden_ne : (1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.exp (-f x) ≠ 0 := by positivity
    field_simp [hden_ne]
    ring
  have hhalf_exp : DifferentiableAt ℝ (fun x ↦ (1 / 2 : ℝ) * Real.exp (-f x)) x₀ := by
    rw [← hdiv_eq]
    exact hinv.sub_const (1 / 2 : ℝ)
  have hexp_diff : DifferentiableAt ℝ (fun x ↦ Real.exp (-f x)) x₀ := by
    have heq : (fun x ↦ (2 : ℝ) * ((1 / 2 : ℝ) * Real.exp (-f x))) =
        fun x ↦ Real.exp (-f x) := by
      ext x; ring
    rw [← heq]
    exact hhalf_exp.const_mul 2
  have hneg_f : DifferentiableAt ℝ (fun x ↦ -f x) x₀ := by
    have hlog := hexp_diff.log (Real.exp_pos (-f x₀)).ne'
    simpa [Real.log_exp] using hlog
  have hf_diff : DifferentiableAt ℝ f x₀ := by
    simpa using hneg_f.neg
  exact hf hf_diff

/-- Counterexample showing that mere continuity of `r ≥ 0` on `[0, ∞) × [0, ∞)` (without spatial
differentiability `r_x`) is insufficient for `characteristicZ` and `solD₁Const` to satisfy the
classical PDEs of Theorem 1 (`Bratus2025.tex:164-189`): for `r(x, t) = 1 + |x - t - 1|` and
`v ≡ 1`, `φ ≡ 1/2`, `g ≡ 1/2`, `q = 1`, both `characteristicZ` and `solD₁Const` fail to be
differentiable in `x` and `t` at `(2, 1) ∈ D₁°` and fail the respective advection PDEs. -/
theorem errata_theorem1_continuous_r_disproof :
    let r : ℝ → ℝ → ℝ := fun x t ↦ 1 + |x - t - 1|
    let v : ℝ → ℝ := fun _ ↦ 1
    let φ : ℝ → ℝ := fun _ ↦ 1 / 2
    let g : ℝ → ℝ := fun _ ↦ 1 / 2
    let q : ℝ := 1
    Continuous (Function.uncurry r) ∧
    (∀ x t, 0 ≤ r x t) ∧
    ContDiff ℝ ⊤ φ ∧
    ContDiff ℝ ⊤ g ∧
    φ 0 = g 0 ∧
    deriv φ 0 = deriv g 0 ∧
    Continuous v ∧
    (∀ τ ≥ 0, 0 < v τ) ∧
    StrictMonoOn (cumulativeVelocity v) (Ici 0) ∧
    ((2 : ℝ), (1 : ℝ)) ∈ openCharacteristicRegion₁ v ∧
    ¬ DifferentiableAt ℝ (fun ξ ↦ characteristicZ r v q ξ 1) 2 ∧
    ¬ DifferentiableAt ℝ (fun s ↦ characteristicZ r v q 2 s) 1 ∧
    advectionOperator v (characteristicZ r v q) 2 1 ≠ r 2 1 * q ∧
    ¬ DifferentiableAt ℝ (fun ξ ↦ solD₁Const r v φ q ξ 1) 2 ∧
    ¬ DifferentiableAt ℝ (fun s ↦ solD₁Const r v φ q 2 s) 1 ∧
    advectionOperator v (solD₁Const r v φ q) 2 1 ≠
      localLogisticSource r (fun _ ↦ q) (solD₁Const r v φ q) 2 1 := by
  intro r v φ g q
  have hr_cont : Continuous (Function.uncurry r) :=
    continuous_const.add ((continuous_fst.sub continuous_snd).sub continuous_const).abs
  have hr_nonneg : ∀ x t, 0 ≤ r x t := fun x t ↦ by
    dsimp [r]
    positivity
  have hφ_smooth : ContDiff ℝ ⊤ φ := contDiff_const
  have hg_smooth : ContDiff ℝ ⊤ g := contDiff_const
  have hφg0 : φ 0 = g 0 := rfl
  have hdφg0 : deriv φ 0 = deriv g 0 := by simp [φ, g]
  have hv_cont : Continuous v := continuous_const
  have hv_pos : ∀ τ ≥ 0, 0 < v τ := fun _ _ ↦ zero_lt_one
  have hV_mono : StrictMonoOn (cumulativeVelocity v) (Ici 0) :=
    strictMonoOn_cumulativeVelocity hv_cont hv_pos
  have hp_mem : ((2 : ℝ), (1 : ℝ)) ∈ openCharacteristicRegion₁ v := by
    rw [mem_openCharacteristicRegion₁_iff, cumulativeVelocity_const_one]
    norm_num
  have hZ_eval : ∀ ξ s : ℝ, characteristicZ r v q ξ s = s * (1 + |ξ - s - 1|) := by
    intro ξ s
    rw [characteristicZ_def]
    have hint : (∫ τ in (0 : ℝ)..s, r (ξ - cumulativeVelocity v s + cumulativeVelocity v τ) τ) =
        ∫ _τ in (0 : ℝ)..s, (1 + |ξ - s - 1|) := by
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      rw [cumulativeVelocity_const_one, cumulativeVelocity_const_one]
      have harg : ξ - s + τ - τ - 1 = ξ - s - 1 := by ring
      dsimp [r]
      rw [harg]
    rw [hint, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    dsimp [q]
    ring
  have hZ_x_not_diff : ¬ DifferentiableAt ℝ (fun ξ ↦ characteristicZ r v q ξ 1) 2 := by
    have heq : (fun ξ ↦ characteristicZ r v q ξ 1) = fun ξ ↦ 1 + |ξ - 2| := by
      ext ξ
      rw [hZ_eval]
      have harg : ξ - 1 - 1 = ξ - 2 := by ring
      rw [harg, one_mul]
    rw [heq]
    intro hdiff
    have habs : DifferentiableAt ℝ (fun ξ : ℝ ↦ |ξ - 2|) 2 := by
      have hsub : (fun ξ : ℝ ↦ |ξ - 2|) = fun ξ : ℝ ↦ (1 + |ξ - 2|) - 1 := by
        ext ξ; ring
      rw [hsub]
      exact hdiff.sub_const 1
    exact not_differentiableAt_abs_sub_two habs
  have hZ_t_not_diff : ¬ DifferentiableAt ℝ (fun s ↦ characteristicZ r v q 2 s) 1 := by
    have heq : (fun s ↦ characteristicZ r v q 2 s) = fun s ↦ s * (1 + |1 - s|) := by
      ext s
      rw [hZ_eval]
      have harg : (2 : ℝ) - s - 1 = 1 - s := by ring
      rw [harg]
    rw [heq]
    exact not_differentiableAt_mul_abs_one_sub
  have hZ_adv_ne : advectionOperator v (characteristicZ r v q) 2 1 ≠ r 2 1 * q := by
    rw [advectionOperator_def, deriv_zero_of_not_differentiableAt hZ_t_not_diff,
      deriv_zero_of_not_differentiableAt hZ_x_not_diff, mul_zero, add_zero]
    dsimp [r, q]
    norm_num
  have hu_eq : ∀ ξ s : ℝ, solD₁Const r v φ q ξ s =
      (1 / 2 : ℝ) / ((1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.exp (-characteristicZ r v q ξ s)) := by
    intro ξ s
    rw [solD₁Const_def]
    dsimp [φ, q]
    norm_num
  have hu_x_not_diff : ¬ DifferentiableAt ℝ (fun ξ ↦ solD₁Const r v φ q ξ 1) 2 := by
    have heq : (fun ξ ↦ solD₁Const r v φ q ξ 1) =
        fun ξ ↦ (1 / 2 : ℝ) /
          ((1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.exp (-characteristicZ r v q ξ 1)) := by
      ext ξ
      exact hu_eq ξ 1
    rw [heq]
    exact not_differentiableAt_logistic_of_not_differentiableAt hZ_x_not_diff
  have hu_t_not_diff : ¬ DifferentiableAt ℝ (fun s ↦ solD₁Const r v φ q 2 s) 1 := by
    have heq : (fun s ↦ solD₁Const r v φ q 2 s) =
        fun s ↦ (1 / 2 : ℝ) /
          ((1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.exp (-characteristicZ r v q 2 s)) := by
      ext s
      exact hu_eq 2 s
    rw [heq]
    exact not_differentiableAt_logistic_of_not_differentiableAt hZ_t_not_diff
  have hu_adv_ne : advectionOperator v (solD₁Const r v φ q) 2 1 ≠
      localLogisticSource r (fun _ ↦ q) (solD₁Const r v φ q) 2 1 := by
    rw [advectionOperator_def, deriv_zero_of_not_differentiableAt hu_t_not_diff,
      deriv_zero_of_not_differentiableAt hu_x_not_diff, mul_zero, add_zero,
      localLogisticSource_apply, solD₁Const_def, hZ_eval]
    dsimp [r, φ, q]
    have h_abs : (1 : ℝ) + |(2 : ℝ) - 1 - 1| = 1 := by norm_num
    have h_half : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [h_abs, one_mul, one_mul, mul_one, h_half]
    refine ne_of_lt ?_
    have hpos : 0 < ((1 / 2 : ℝ) / ((1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.exp (-1))) := by
      positivity
    have hlt : ((1 / 2 : ℝ) / ((1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.exp (-1))) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith [Real.exp_pos (-1 : ℝ)]
    exact mul_pos (sub_pos.mpr hlt) hpos
  exact ⟨hr_cont, hr_nonneg, hφ_smooth, hg_smooth, hφg0, hdφg0, hv_cont, hv_pos, hV_mono,
    hp_mem, hZ_x_not_diff, hZ_t_not_diff, hZ_adv_ne, hu_x_not_diff, hu_t_not_diff, hu_adv_ne⟩

/-- Counterexample showing necessity of the carrying-capacity non-vanishing denominator condition
in Theorem 1 (`Bratus2025.tex:164-189`): for smooth initial/inflow data `φ ≡ -1`, `g ≡ -1` with
`q = 1`, `r ≡ 1`, and `v ≡ 1`, the point `(2, log 2)` lies in `openCharacteristicRegion₁ v`, yet
the Bernoulli-logistic denominator of `solD₁Const` vanishes there. -/
theorem errata_theorem1_denominator_vanishing :
    let r : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let v : ℝ → ℝ := fun _ ↦ 1
    let φ : ℝ → ℝ := fun _ ↦ -1
    let g : ℝ → ℝ := fun _ ↦ -1
    let q : ℝ := 1
    let t₀ : ℝ := Real.log 2
    φ 0 = g 0 ∧ deriv φ 0 = deriv g 0 ∧
    ((2 : ℝ), t₀) ∈ openCharacteristicRegion₁ v ∧
    φ (2 - cumulativeVelocity v t₀) +
      (q - φ (2 - cumulativeVelocity v t₀)) * Real.exp (-characteristicZ r v q 2 t₀) = 0 := by
  intro r v φ g q t₀
  have ht₀_pos : 0 < t₀ := Real.log_pos (by norm_num)
  have ht₀_lt : t₀ < 2 := by
    have hexp : Real.exp t₀ < Real.exp 2 := by
      dsimp only [t₀]
      rw [Real.exp_log (by norm_num)]
      have h1 : (2 : ℝ) ≤ 1 + 2 := by norm_num
      have h2 := Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)
      linarith
    exact Real.exp_lt_exp.mp hexp
  have hp_mem : ((2 : ℝ), t₀) ∈ openCharacteristicRegion₁ v := by
    rw [mem_openCharacteristicRegion₁_iff, cumulativeVelocity_const_one]
    exact ⟨ht₀_lt, ht₀_pos⟩
  have hZ_val : characteristicZ r v q 2 t₀ = t₀ := by
    rw [characteristicZ_def]
    dsimp only [r, q]
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one, one_mul]
  refine ⟨rfl, rfl, hp_mem, ?_⟩
  have hexp_neg : Real.exp (-characteristicZ r v q 2 t₀) = (1 / 2 : ℝ) := by
    rw [hZ_val, Real.exp_neg]
    dsimp only [t₀]
    rw [Real.exp_log (by norm_num), one_div]
  rw [hexp_neg]
  change (-1 : ℝ) + ((1 : ℝ) - (-1 : ℝ)) * (1 / 2 : ℝ) = 0
  ring

/-! ### Non-Vacuous Specializations to Section 4 Parameter Sets -/

private lemma cumulativeVelocity_sec4 (t : ℝ) :
    cumulativeVelocity (fun _ ↦ (3 / 10 : ℝ)) t = (3 / 10 : ℝ) * t := by
  rw [cumulativeVelocity_def, intervalIntegral.integral_const, smul_eq_mul]
  ring

private lemma sec4_phi_bounds (y : ℝ) :
    0 ≤ (1 / 2 : ℝ) * Real.exp (-(y / (1 / 2 : ℝ)) ^ 2) ∧
      (1 / 2 : ℝ) * Real.exp (-(y / (1 / 2 : ℝ)) ^ 2) ≤ (1 : ℝ) := by
  have hexp_pos : 0 < Real.exp (-(y / (1 / 2 : ℝ)) ^ 2) := Real.exp_pos _
  have hexp_le : Real.exp (-(y / (1 / 2 : ℝ)) ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (y / (1 / 2 : ℝ))])
  exact ⟨by linarith, by linarith⟩

private lemma sec4_g_diff {ε₁ : ℝ} {t : ℝ} (ht : 0 ≤ t) :
    DifferentiableAt ℝ (fun s ↦ ((1 / 2 : ℝ) + ε₁ * s) / (1 + s)) t := by
  have h1t : (1 : ℝ) + t ≠ 0 := by linarith
  have hnum : DifferentiableAt ℝ (fun s ↦ (1 / 2 : ℝ) + ε₁ * s) t :=
    (differentiableAt_id.const_mul ε₁).const_add (1 / 2 : ℝ)
  have hden : DifferentiableAt ℝ (fun s ↦ (1 : ℝ) + s) t :=
    differentiableAt_id.const_add (1 : ℝ)
  exact hnum.fun_div hden h1t

private lemma sec4_g_bounds {ε₁ : ℝ} (hε₁_nonneg : 0 ≤ ε₁) (hε₁_le : ε₁ ≤ 1)
    {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ ((1 / 2 : ℝ) + ε₁ * y) / (1 + y) ∧ ((1 / 2 : ℝ) + ε₁ * y) / (1 + y) ≤ (1 : ℝ) := by
  have h1y : 0 < 1 + y := by linarith
  refine ⟨div_nonneg (by nlinarith) h1y.le, ?_⟩
  rw [div_le_one h1y]
  nlinarith

/-- Shared conclusion of Theorem 1 specialized to the Section 4 parameter regimes with
`q = 1` and constant mutation velocity `v₀ = 3/10`. -/
abbrev Section4Theorem1Claim (r : ℝ → ℝ → ℝ) (φ g : ℝ → ℝ) : Prop :=
  let v : ℝ → ℝ := fun _ ↦ (3 / 10 : ℝ)
  (∀ x ≥ 0, solD₁Const r v φ 1 x 0 = φ x) ∧
  (∀ t > 0, solD₂Const r v g 1 0 t = g t) ∧
  (∀ p ∈ openCharacteristicRegion₁ v,
    advectionOperator v (characteristicZ r v 1) p.1 p.2 = r p.1 p.2 * 1 ∧
      characteristicZ r v 1 p.1 0 = 0) ∧
  (∀ p ∈ openCharacteristicRegion₁ v,
    advectionOperator v (solD₁Const r v φ 1) p.1 p.2 =
      localLogisticSource r (fun _ ↦ 1) (solD₁Const r v φ 1) p.1 p.2) ∧
  (∀ p ∈ openCharacteristicRegion₂ v,
    advectionOperator v (solD₂Const r v g 1) p.1 p.2 =
      localLogisticSource r (fun _ ↦ 1) (solD₂Const r v g 1) p.1 p.2) ∧
  (∀ t ≥ 0, solD₁Const r v φ 1 ((3 / 10 : ℝ) * t) t =
    solD₂Const r v g 1 ((3 / 10 : ℝ) * t) t)

/-- Parametric non-vacuous specialization of Theorem 1 to the Section 4 monotone growth rate
`r(x, t) = (3/20) x / (1 + x)` (`Bratus2025.tex:291-300`) with `ε = 1/2` (`0.5`),
`δ = 3/20` (`0.15`), `v₀ = 3/10` (`0.3`), `q = 1`, `φ(x) = (1/2) exp(-(x/(1/2))²)`, and
`g(t) = (1/2 + ε₁ t)/(1 + t)` for any `0 ≤ ε₁ ≤ 1`. -/
theorem theorem_1_section4_specialization_param {ε₁ : ℝ}
    (hε₁_nonneg : 0 ≤ ε₁) (hε₁_le : ε₁ ≤ 1) :
    Section4Theorem1Claim
      (fun x _t ↦ (3 / 20 : ℝ) * x / (1 + x))
      (fun x ↦ (1 / 2 : ℝ) * Real.exp (-(x / (1 / 2 : ℝ)) ^ 2))
      (fun t ↦ ((1 / 2 : ℝ) + ε₁ * t) / (1 + t)) := by
  let r : ℝ → ℝ → ℝ := fun x _t ↦ (3 / 20 : ℝ) * x / (1 + x)
  let v : ℝ → ℝ := fun _ ↦ (3 / 10 : ℝ)
  let φ : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * Real.exp (-(x / (1 / 2 : ℝ)) ^ 2)
  let g : ℝ → ℝ := fun t ↦ ((1 / 2 : ℝ) + ε₁ * t) / (1 + t)
  let r_x : ℝ → ℝ → ℝ := fun x _t ↦ (3 / 20 : ℝ) / (1 + x) ^ 2
  have hr_cont : ContinuousOn (Function.uncurry r) (Ici 0 ×ˢ Ici 0) := by
    refine ((continuous_const.mul continuous_fst).continuousOn).div
      ((continuous_const.add continuous_fst).continuousOn) fun p hp ↦ ?_
    have hp1 : 0 ≤ p.1 := hp.1
    linarith
  have hrx_cont : ContinuousOn (Function.uncurry r_x) (Ici 0 ×ˢ Ici 0) := by
    refine continuous_const.continuousOn.div
      (((continuous_const.add continuous_fst).pow 2).continuousOn) fun p hp ↦ ?_
    have hp1 : 0 ≤ p.1 := hp.1
    positivity
  have hrx_deriv : ∀ x ≥ 0, ∀ t ≥ 0,
      HasDerivWithinAt (fun ξ ↦ r ξ t) (r_x x t) (Ici 0) x := by
    intro x hx _t _ht
    have h1x : (1 : ℝ) + x ≠ 0 := by linarith
    have hnum : HasDerivAt (fun ξ : ℝ ↦ (3 / 20 : ℝ) * ξ) (3 / 20 : ℝ) x := by
      simpa using (hasDerivAt_id x).const_mul (3 / 20 : ℝ)
    have hden : HasDerivAt (fun ξ : ℝ ↦ (1 : ℝ) + ξ) 1 x := by
      simpa using (hasDerivAt_id x).const_add (1 : ℝ)
    have hd : HasDerivAt (fun ξ ↦ r ξ _t) (r_x x _t) x := by
      convert hnum.fun_div hden h1x using 1
      dsimp [r_x]
      ring
    exact hd.hasDerivWithinAt
  have hv : Continuous v := continuous_const
  have hv_pos : ∀ τ ≥ 0, 0 < v τ := fun _ _ ↦ by norm_num [v]
  have hφ_diff : ∀ x ≥ 0, DifferentiableAt ℝ φ x := fun x _ ↦
    (((differentiableAt_id.div_const (1 / 2 : ℝ)).pow 2).neg.exp).const_mul (1 / 2 : ℝ)
  have hφg : φ 0 = g 0 := by norm_num [φ, g]
  have hdenom₁ : ∀ p ∈ openCharacteristicRegion₁ v,
      φ (p.1 - cumulativeVelocity v p.2) +
        ((1 : ℝ) - φ (p.1 - cumulativeVelocity v p.2)) *
          Real.exp (-characteristicZ r v 1 p.1 p.2) ≠ 0 := by
    intro p hp
    exact solD₁Const_denom_ne_zero r v zero_lt_one (fun y _ ↦ sec4_phi_bounds y)
      (mem_openCharacteristicRegion₁_iff.mp hp).1.le
  have hdenom₂ : ∀ p ∈ openCharacteristicRegion₂ v,
      g (inverseCumulativeVelocity v (cumulativeVelocity v p.2 - p.1)) +
        ((1 : ℝ) - g (inverseCumulativeVelocity v (cumulativeVelocity v p.2 - p.1))) *
          Real.exp (-characteristicMu r v 1 p.1 p.2) ≠ 0 := by
    intro p hp
    have hp' := mem_openCharacteristicRegion₂_iff.mp hp
    exact solD₂Const_denom_ne_zero r hv zero_lt_one
      (fun _ hy ↦ sec4_g_bounds hε₁_nonneg hε₁_le hy) hp'.2.2.le hp'.1.le hp'.2.1.le
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := theorem_1_constant_capacity
    hr_cont hrx_cont hrx_deriv hv hv_pos hφ_diff (fun _ ht ↦ sec4_g_diff ht) hφg one_ne_zero
    hdenom₁ hdenom₂
  exact ⟨h1, h2, h3, h4, h5,
    fun t ht ↦ by simpa [r, v, φ, g, cumulativeVelocity_sec4] using h6 t ht⟩

/-- Specialization of Theorem 1 to the Section 4 monotone growth parameter set with
`ε₁ = 3/10` (`0.3`, `Bratus2025.tex:291-299`, Fig. 1a). -/
theorem theorem_1_section4_specialization :
    Section4Theorem1Claim
      (fun x _t ↦ (3 / 20 : ℝ) * x / (1 + x))
      (fun x ↦ (1 / 2 : ℝ) * Real.exp (-(x / (1 / 2 : ℝ)) ^ 2))
      (fun t ↦ ((1 / 2 : ℝ) + (3 / 10 : ℝ) * t) / (1 + t)) :=
  theorem_1_section4_specialization_param (by norm_num) (by norm_num)

/-- Specialization of Theorem 1 to the Section 4 monotone growth parameter set with decaying
boundary influx `ε₁ = 0`, `g(t) = (1/2)/(1 + t)` (`Bratus2025.tex:300`, Fig. 1b). -/
theorem theorem_1_section4_decay_specialization :
    Section4Theorem1Claim
      (fun x _t ↦ (3 / 20 : ℝ) * x / (1 + x))
      (fun x ↦ (1 / 2 : ℝ) * Real.exp (-(x / (1 / 2 : ℝ)) ^ 2))
      (fun t ↦ (1 / 2 : ℝ) / (1 + t)) := by
  simpa using theorem_1_section4_specialization_param (ε₁ := 0) (by norm_num) (by norm_num)

/-- Specialization of Theorem 1 to the Section 4 non-monotone growth rate
`r(x, t) = (3/20) x / (1 + (1/10) x²)` (`Bratus2025.tex:340`, Fig. 2a/2b) with `δ₁ = 3/20`
(`0.15`), `δ₂ = 1/10` (`0.1`), `ε = 1/2` (`0.5`), `v₀ = 3/10` (`0.3`), `q = 1`, and
`g(t) = (1/2 + ε₁ t)/(1 + t)` for `0 ≤ ε₁ ≤ 1`. -/
theorem theorem_1_section4_nonmonotone_specialization {ε₁ : ℝ}
    (hε₁_nonneg : 0 ≤ ε₁) (hε₁_le : ε₁ ≤ 1) :
    Section4Theorem1Claim
      (fun x _t ↦ (3 / 20 : ℝ) * x / (1 + (1 / 10 : ℝ) * x ^ 2))
      (fun x ↦ (1 / 2 : ℝ) * Real.exp (-(x / (1 / 2 : ℝ)) ^ 2))
      (fun t ↦ ((1 / 2 : ℝ) + ε₁ * t) / (1 + t)) := by
  let r : ℝ → ℝ → ℝ := fun x _t ↦ (3 / 20 : ℝ) * x / (1 + (1 / 10 : ℝ) * x ^ 2)
  let v : ℝ → ℝ := fun _ ↦ (3 / 10 : ℝ)
  let φ : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * Real.exp (-(x / (1 / 2 : ℝ)) ^ 2)
  let g : ℝ → ℝ := fun t ↦ ((1 / 2 : ℝ) + ε₁ * t) / (1 + t)
  let r_x : ℝ → ℝ → ℝ := fun x _t ↦
    (3 / 20 : ℝ) * (1 - (1 / 10 : ℝ) * x ^ 2) / (1 + (1 / 10 : ℝ) * x ^ 2) ^ 2
  have hden_ne : ∀ x : ℝ, 1 + (1 / 10 : ℝ) * x ^ 2 ≠ 0 := fun x ↦ by positivity
  have hr_cont : ContinuousOn (Function.uncurry r) (Ici 0 ×ˢ Ici 0) :=
    ((continuous_const.mul continuous_fst).continuousOn).div
      ((continuous_const.add (continuous_const.mul (continuous_fst.pow 2))).continuousOn)
      fun p _ ↦ hden_ne p.1
  have hrx_cont : ContinuousOn (Function.uncurry r_x) (Ici 0 ×ˢ Ici 0) :=
    ((continuous_const.mul
      (continuous_const.sub (continuous_const.mul (continuous_fst.pow 2)))).continuousOn).div
      (((continuous_const.add (continuous_const.mul (continuous_fst.pow 2))).pow 2).continuousOn)
      fun p _ ↦ pow_ne_zero 2 (hden_ne p.1)
  have hrx_deriv : ∀ x ≥ 0, ∀ t ≥ 0,
      HasDerivWithinAt (fun ξ ↦ r ξ t) (r_x x t) (Ici 0) x := by
    intro x _hx _t _ht
    have hnum : HasDerivAt (fun ξ : ℝ ↦ (3 / 20 : ℝ) * ξ) (3 / 20 : ℝ) x := by
      simpa using (hasDerivAt_id x).const_mul (3 / 20 : ℝ)
    have hden : HasDerivAt (fun ξ : ℝ ↦ (1 : ℝ) + (1 / 10 : ℝ) * ξ ^ 2)
        ((1 / 10 : ℝ) * (2 * x)) x := by
      simpa using ((hasDerivAt_pow 2 x).const_mul (1 / 10 : ℝ)).const_add (1 : ℝ)
    have hd : HasDerivAt (fun ξ : ℝ ↦ r ξ _t) (r_x x _t) x := by
      convert hnum.fun_div hden (hden_ne x) using 1
      dsimp [r_x]
      ring
    exact hd.hasDerivWithinAt
  have hv : Continuous v := continuous_const
  have hv_pos : ∀ τ ≥ 0, 0 < v τ := fun _ _ ↦ by norm_num [v]
  have hφ_diff : ∀ x ≥ 0, DifferentiableAt ℝ φ x := fun x _ ↦
    (((differentiableAt_id.div_const (1 / 2 : ℝ)).pow 2).neg.exp).const_mul (1 / 2 : ℝ)
  have hφg : φ 0 = g 0 := by norm_num [φ, g]
  have hdenom₁ : ∀ p ∈ openCharacteristicRegion₁ v,
      φ (p.1 - cumulativeVelocity v p.2) +
        ((1 : ℝ) - φ (p.1 - cumulativeVelocity v p.2)) *
          Real.exp (-characteristicZ r v 1 p.1 p.2) ≠ 0 := by
    intro p hp
    exact solD₁Const_denom_ne_zero r v zero_lt_one (fun y _ ↦ sec4_phi_bounds y)
      (mem_openCharacteristicRegion₁_iff.mp hp).1.le
  have hdenom₂ : ∀ p ∈ openCharacteristicRegion₂ v,
      g (inverseCumulativeVelocity v (cumulativeVelocity v p.2 - p.1)) +
        ((1 : ℝ) - g (inverseCumulativeVelocity v (cumulativeVelocity v p.2 - p.1))) *
          Real.exp (-characteristicMu r v 1 p.1 p.2) ≠ 0 := by
    intro p hp
    have hp' := mem_openCharacteristicRegion₂_iff.mp hp
    exact solD₂Const_denom_ne_zero r hv zero_lt_one
      (fun _ hy ↦ sec4_g_bounds hε₁_nonneg hε₁_le hy) hp'.2.2.le hp'.1.le hp'.2.1.le
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := theorem_1_constant_capacity
    hr_cont hrx_cont hrx_deriv hv hv_pos hφ_diff (fun _ ht ↦ sec4_g_diff ht) hφg one_ne_zero
    hdenom₁ hdenom₂
  exact ⟨h1, h2, h3, h4, h5,
    fun t ht ↦ by simpa [r, v, φ, g, cumulativeVelocity_sec4] using h6 t ht⟩

end Papers.arxiv_2512_08660
