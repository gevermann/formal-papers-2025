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

public import Papers.arxiv_2502_20688.VolterraSeries
public import Papers.arxiv_2502_20688.RiccatiTransformation

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Explicit Volterra-Series Formulas for the Riccati Equation

Formalizes the explicit solution formulas in Section 4 of Everardo Rivera-Oliva,
"Solving the Riccati Equation" (`arXiv:2502.20688v1`), lines 291–320, under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):
* The explicit integrating factor `riccatiBeta q₁ q₂ x₀ x = exp(-1/2 * ∫_{x₀}^x q₁) / √(q₂ x)`
  (Eq. `(Riccati 5)`), its relation to `betaFactor (riccatiToSecondOrderP q₁ q₂) x₀`, its `C²`
  regularity, and its logarithmic derivative `-(1 / 2) * (q₁ x + (log q₂)'(x))`.
* The explicit normal-form kernel `riccatiAuxiliaryH q₀ q₁ q₂` (Eq. `(R10)`), its equality with
  `riccatiAuxKernel (riccatiToSecondOrderP q₁ q₂) (riccatiToSecondOrderQ q₀ q₂)`, continuity on
  `J`, the normal-form Volterra solution `alphaVolterraSeries (riccatiAuxiliaryH q₀ q₁ q₂)`
  (Eqs. `(R11)`–`(R12)`), and the explicit recursive integrating-factor pair theorem.
* The explicit particular solution `riccatiExplicitParticularSol` (Eq. `(R13)`), quadrature term
  `riccatiExplicitQuadratureSol` (Eq. `(R14)`), and general solution
  `riccatiExplicitGeneralSol`, together with Riccati ODE verification, Bernoulli equation,
  completeness on `J`, local existence near `0`, and a global non-vacuity witness.

## Main declarations

* `Papers.arxiv_2502_20688.riccatiBeta`,
  `Papers.arxiv_2502_20688.betaFactor_riccatiToSecondOrderP_eq`,
  `Papers.arxiv_2502_20688.riccatiBeta_eq_betaFactor_div_sqrt`,
  `Papers.arxiv_2502_20688.contDiffAt_riccatiBeta`,
  `Papers.arxiv_2502_20688.hasDerivAt_riccatiBeta`,
  `Papers.arxiv_2502_20688.deriv_div_riccatiBeta_eq`.
* `Papers.arxiv_2502_20688.riccatiAuxiliaryH`,
  `Papers.arxiv_2502_20688.riccatiAuxiliaryH_eq_riccatiAuxKernel`,
  `Papers.arxiv_2502_20688.continuousOn_riccatiAuxiliaryH`,
  `Papers.arxiv_2502_20688.isRecursiveIntegratingPairOn_explicitRiccati`.
* `Papers.arxiv_2502_20688.riccatiExplicitParticularSol`,
  `Papers.arxiv_2502_20688.riccatiExplicitQuadratureSol`,
  `Papers.arxiv_2502_20688.riccatiExplicitGeneralSol`,
  `Papers.arxiv_2502_20688.isRiccatiSolOn_riccatiExplicitParticularSol`,
  `Papers.arxiv_2502_20688.isRiccatiSolOn_riccatiExplicitGeneralSol`,
  `Papers.arxiv_2502_20688.eqOn_riccatiExplicit_of_isRiccatiSolOn`,
  `Papers.arxiv_2502_20688.exists_isRiccatiSolOn_riccatiExplicit_nhds_zero`.

## Source correspondence

* `main.tex` (`arXiv:2502.20688v1`):
  Eqs. `(Riccati 5)`, `(R10)`–`(R14)` (lines 291–320).

## Formalization Notes

* Eq. `(Riccati 5)` omits the normalization factor `√(q₂(0))` (or `1 / √(q₂(0))`):
  `betaFactor (riccatiToSecondOrderP q₁ q₂) x₀ x = √(q₂ x₀) * riccatiBeta q₁ q₂ x₀ x`.
  Because `β` enters the integrating-factor pair system homogeneously, this constant factor
  cancels in `β'/β` and in `riccatiParticularSol`.
* Eq. `(R11)` writes `d² ln q₂ / dx²` inside the `x'`-integrand, and Eqs. `(R12)`–`(R14)` use the
  ordered-exponential notation `τ[exp ∫₀^x ...]` for
  `alphaVolterraSeries (riccatiAuxiliaryH ...)`.
-/

public section

namespace Papers.arxiv_2502_20688

open Filter MeasureTheory Set Topology
open scoped intervalIntegral

/-! ### 1. Local Calculus and Exponential-Square-Root Helpers -/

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

private lemma hasDerivAt_of_contDiffAt_one {y : ℝ → ℝ} {t : ℝ} (hy : ContDiffAt ℝ 1 y t) :
    HasDerivAt y (deriv y t) t :=
  (hy.differentiableAt (by decide)).hasDerivAt

private lemma eventually_differentiableAt_of_contDiffAt_two {y : ℝ → ℝ} {x : ℝ}
    (hy : ContDiffAt ℝ 2 y x) : ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ y t := by
  obtain ⟨f', ⟨u, hu, hff'⟩, _⟩ := (contDiffAt_succ_iff_hasFDerivAt (n := 1)).mp hy
  exact eventually_of_mem hu fun t ht ↦ (hff' t ht).differentiableAt

private lemma hasDerivAt_intervalIntegral_of_open_convex {J : Set ℝ} (hJo : IsOpen J)
    (hJc : Convex ℝ J) {x₀ x : ℝ} (hx₀ : x₀ ∈ J) (hx : x ∈ J) {g : ℝ → ℝ}
    (hg : ContinuousOn g J) :
    HasDerivAt (fun t ↦ ∫ s in x₀..t, g s) (g x) x := by
  have hint : IntervalIntegrable g volume x₀ x :=
    (hg.mono (hJc.ordConnected.uIcc_subset hx₀ hx)).intervalIntegrable
  have hcont : ContinuousAt g x := hg.continuousAt (hJo.mem_nhds hx)
  exact intervalIntegral.integral_hasDerivAt_right hint
    (hg.stronglyMeasurableAtFilter hJo x hx) hcont

private lemma contDiffAt_intervalIntegral_of_open_convex {n : ℕ} {J : Set ℝ} (hJo : IsOpen J)
    (hJc : Convex ℝ J) {x₀ x : ℝ} (hx₀ : x₀ ∈ J) (hx : x ∈ J) {g : ℝ → ℝ}
    (hg : ContinuousOn g J) (hgn : ContDiffAt ℝ n g x) :
    ContDiffAt ℝ (n + 1 : ℕ) (fun t ↦ ∫ s in x₀..t, g s) x := by
  refine contDiffAt_succ_of_hasDerivAt ?_ hgn
  filter_upwards [hJo.mem_nhds hx] with t ht
  exact hasDerivAt_intervalIntegral_of_open_convex hJo hJc hx₀ ht hg

private lemma exp_half_log_eq_sqrt {y : ℝ} (hy : 0 < y) :
    Real.exp ((1 / 2 : ℝ) * Real.log y) = Real.sqrt y := by
  rw [← Real.sqrt_sq (Real.exp_pos _).le, ← Real.exp_nat_mul]
  rw [show ((2 : ℕ) : ℝ) * ((1 / 2 : ℝ) * Real.log y) = Real.log y by push_cast; ring,
    Real.exp_log hy]

end CalculusHelpers

/-! ### 2. Explicit Integrating Factor `β` — Eq. `(Riccati 5)` -/

section ExplicitBeta

/-- Explicit integrating factor `β(x) = exp(-(1 / 2) * ∫_{x₀}^x q₁(t) dt) / √(q₂(x))` for the
Riccati-associated second-order linear ODE (`(Riccati 5)`). -/
noncomputable def riccatiBeta (q₁ q₂ : ℝ → ℝ) (x₀ x : ℝ) : ℝ :=
  Real.exp (-(1 / 2 : ℝ) * ∫ t in x₀..x, q₁ t) / Real.sqrt (q₂ x)

/-- Explicit defining formula for `riccatiBeta`. -/
theorem riccatiBeta_def (q₁ q₂ : ℝ → ℝ) (x₀ : ℝ) :
    riccatiBeta q₁ q₂ x₀ =
      fun x ↦ Real.exp (-(1 / 2 : ℝ) * ∫ t in x₀..x, q₁ t) / Real.sqrt (q₂ x) := by
  rfl

/-- Pointwise evaluation of `riccatiBeta`. -/
@[simp, grind =]
theorem riccatiBeta_apply (q₁ q₂ : ℝ → ℝ) (x₀ x : ℝ) :
    riccatiBeta q₁ q₂ x₀ x =
      Real.exp (-(1 / 2 : ℝ) * ∫ t in x₀..x, q₁ t) / Real.sqrt (q₂ x) := by
  rfl

/-- Evaluation of `riccatiBeta` at the basepoint `x₀`. -/
theorem riccatiBeta_init (q₁ q₂ : ℝ → ℝ) (x₀ : ℝ) :
    riccatiBeta q₁ q₂ x₀ x₀ = 1 / Real.sqrt (q₂ x₀) := by
  simp [riccatiBeta_apply]

/-- Strict positivity of `riccatiBeta` wherever `0 < q₂ x`. -/
theorem riccatiBeta_pos {q₁ q₂ : ℝ → ℝ} {x₀ x : ℝ} (hq₂ : 0 < q₂ x) :
    0 < riccatiBeta q₁ q₂ x₀ x :=
  div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr hq₂)

/-- Nonvanishing of `riccatiBeta` wherever `0 < q₂ x`. -/
theorem riccatiBeta_ne_zero {q₁ q₂ : ℝ → ℝ} {x₀ x : ℝ} (hq₂ : 0 < q₂ x) :
    riccatiBeta q₁ q₂ x₀ x ≠ 0 :=
  (riccatiBeta_pos hq₂).ne'

/-- Exact relation between `betaFactor (riccatiToSecondOrderP q₁ q₂) x₀` and `riccatiBeta` on a
convex interval `J` where `q₁` is continuous and `q₂` is `C¹` and strictly positive:
`betaFactor (riccatiToSecondOrderP q₁ q₂) x₀ x = √(q₂ x₀) * riccatiBeta q₁ q₂ x₀ x`. -/
theorem betaFactor_riccatiToSecondOrderP_eq {q₁ q₂ : ℝ → ℝ} {J : Set ℝ} (hJc : Convex ℝ J)
    {x₀ x : ℝ} (hx₀ : x₀ ∈ J) (hx : x ∈ J) (hq₁ : ContinuousOn q₁ J)
    (hq₂_C1 : ∀ t ∈ J, ContDiffAt ℝ 1 q₂ t) (hq₂_pos : ∀ t ∈ J, 0 < q₂ t) :
    betaFactor (riccatiToSecondOrderP q₁ q₂) x₀ x =
      Real.sqrt (q₂ x₀) * riccatiBeta q₁ q₂ x₀ x := by
  have hsub : uIcc x₀ x ⊆ J := hJc.ordConnected.uIcc_subset hx₀ hx
  have hq₂c : ContinuousOn q₂ J := fun t ht ↦ (hq₂_C1 t ht).continuousAt.continuousWithinAt
  have hdq₂c : ContinuousOn (deriv q₂) J :=
    fun t ht ↦ (contDiffAt_deriv_of_succ (n := 0) (hq₂_C1 t ht)).continuousAt.continuousWithinAt
  have hlogd_cont : ContinuousOn (fun t ↦ deriv q₂ t / q₂ t) J :=
    hdq₂c.div hq₂c fun t ht ↦ (hq₂_pos t ht).ne'
  have hlogd_int : IntervalIntegrable (fun t ↦ deriv q₂ t / q₂ t) volume x₀ x :=
    (hlogd_cont.mono hsub).intervalIntegrable
  have hq₁_int : IntervalIntegrable q₁ volume x₀ x := (hq₁.mono hsub).intervalIntegrable
  have hlog_ftc : (∫ t in x₀..x, deriv q₂ t / q₂ t) = Real.log (q₂ x) - Real.log (q₂ x₀) := by
    have hderiv : ∀ t ∈ uIcc x₀ x,
        HasDerivAt (fun s ↦ Real.log (q₂ s)) (deriv q₂ t / q₂ t) t := by
      intro t ht
      have htJ : t ∈ J := hsub ht
      refine ((Real.hasDerivAt_log (hq₂_pos t htJ).ne').comp t
        (hasDerivAt_of_contDiffAt_one (hq₂_C1 t htJ))).congr_deriv ?_
      ring
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hlogd_int
  have hp_eq : (fun t ↦ riccatiToSecondOrderP q₁ q₂ t / 2) =
      fun t ↦ (-(1 / 2 : ℝ) * q₁ t) - (1 / 2 : ℝ) * (deriv q₂ t / q₂ t) := by
    ext t
    rw [riccatiToSecondOrderP_apply]
    ring
  have hint_eq : (∫ t in x₀..x, riccatiToSecondOrderP q₁ q₂ t / 2) =
      (-(1 / 2 : ℝ) * ∫ t in x₀..x, q₁ t) - (1 / 2 : ℝ) * Real.log (q₂ x) +
        (1 / 2 : ℝ) * Real.log (q₂ x₀) := by
    rw [hp_eq, intervalIntegral.integral_sub (hq₁_int.const_mul _) (hlogd_int.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hlog_ftc]
    ring
  rw [betaFactor_apply, hint_eq, Real.exp_add, Real.exp_sub,
    exp_half_log_eq_sqrt (hq₂_pos x₀ hx₀), exp_half_log_eq_sqrt (hq₂_pos x hx),
    riccatiBeta_apply]
  ring

/-- Quotient form of `betaFactor_riccatiToSecondOrderP_eq`:
`riccatiBeta q₁ q₂ x₀ x = betaFactor (riccatiToSecondOrderP q₁ q₂) x₀ x / √(q₂ x₀)`. -/
theorem riccatiBeta_eq_betaFactor_div_sqrt {q₁ q₂ : ℝ → ℝ} {J : Set ℝ} (hJc : Convex ℝ J)
    {x₀ x : ℝ} (hx₀ : x₀ ∈ J) (hx : x ∈ J) (hq₁ : ContinuousOn q₁ J)
    (hq₂_C1 : ∀ t ∈ J, ContDiffAt ℝ 1 q₂ t) (hq₂_pos : ∀ t ∈ J, 0 < q₂ t) :
    riccatiBeta q₁ q₂ x₀ x =
      betaFactor (riccatiToSecondOrderP q₁ q₂) x₀ x / Real.sqrt (q₂ x₀) := by
  have hsqrt0 : Real.sqrt (q₂ x₀) ≠ 0 := (Real.sqrt_pos.mpr (hq₂_pos x₀ hx₀)).ne'
  rw [betaFactor_riccatiToSecondOrderP_eq hJc hx₀ hx hq₁ hq₂_C1 hq₂_pos,
    mul_div_cancel_left₀ _ hsqrt0]

/-- `C²` regularity of `riccatiBeta q₁ q₂ x₀` at `x ∈ J`. -/
theorem contDiffAt_riccatiBeta {q₁ q₂ : ℝ → ℝ} {J : Set ℝ} (hJo : IsOpen J) (hJc : Convex ℝ J)
    {x₀ x : ℝ} (hx₀ : x₀ ∈ J) (hx : x ∈ J) (hq₁c : ContinuousOn q₁ J)
    (hq₁x : ContDiffAt ℝ 1 q₁ x) (hq₂x : ContDiffAt ℝ 2 q₂ x) (hq₂_pos : 0 < q₂ x) :
    ContDiffAt ℝ 2 (riccatiBeta q₁ q₂ x₀) x := by
  have hI_C2 : ContDiffAt ℝ 2 (fun t ↦ ∫ s in x₀..t, q₁ s) x :=
    contDiffAt_intervalIntegral_of_open_convex hJo hJc hx₀ hx hq₁c hq₁x
  have hnum : ContDiffAt ℝ 2 (fun t ↦ Real.exp (-(1 / 2 : ℝ) * ∫ s in x₀..t, q₁ s)) x :=
    (contDiffAt_const.mul hI_C2).exp
  have hden : ContDiffAt ℝ 2 (fun t ↦ Real.sqrt (q₂ t)) x :=
    (Real.contDiffAt_sqrt hq₂_pos.ne').comp x hq₂x
  rw [riccatiBeta_def]
  exact hnum.div hden (Real.sqrt_pos.mpr hq₂_pos).ne'

/-- First derivative of `riccatiBeta q₁ q₂ x₀` at `x ∈ J` in terms of `riccatiToSecondOrderP`:
`β'(x) = β(x) * (p(x) / 2)`. -/
theorem hasDerivAt_riccatiBeta {q₁ q₂ : ℝ → ℝ} {J : Set ℝ} (hJo : IsOpen J) (hJc : Convex ℝ J)
    {x₀ x : ℝ} (hx₀ : x₀ ∈ J) (hx : x ∈ J) (hq₁c : ContinuousOn q₁ J)
    (hq₂_diff : DifferentiableAt ℝ q₂ x) (hq₂_pos : 0 < q₂ x) :
    HasDerivAt (riccatiBeta q₁ q₂ x₀)
      (riccatiBeta q₁ q₂ x₀ x * (riccatiToSecondOrderP q₁ q₂ x / 2)) x := by
  have hint := hasDerivAt_intervalIntegral_of_open_convex hJo hJc hx₀ hx hq₁c
  have hnum : HasDerivAt (fun t ↦ Real.exp (-(1 / 2 : ℝ) * ∫ s in x₀..t, q₁ s))
      (-(1 / 2 : ℝ) * q₁ x * Real.exp (-(1 / 2 : ℝ) * ∫ s in x₀..x, q₁ s)) x := by
    refine (hint.const_mul (-(1 / 2 : ℝ))).exp.congr_deriv ?_
    ring
  have hsqrt : HasDerivAt (fun t ↦ Real.sqrt (q₂ t))
      (1 / (2 * Real.sqrt (q₂ x)) * deriv q₂ x) x :=
    (Real.hasDerivAt_sqrt hq₂_pos.ne').comp x hq₂_diff.hasDerivAt
  have hdiv := hnum.fun_div hsqrt (Real.sqrt_pos.mpr hq₂_pos).ne'
  rw [← riccatiBeta_def] at hdiv
  refine hdiv.congr_deriv ?_
  have hsq : Real.sqrt (q₂ x) ^ 2 = q₂ x := Real.sq_sqrt hq₂_pos.le
  have hs0 : Real.sqrt (q₂ x) ≠ 0 := (Real.sqrt_pos.mpr hq₂_pos).ne'
  have hq₂_ne : q₂ x ≠ 0 := hq₂_pos.ne'
  simp only [riccatiBeta_apply, riccatiToSecondOrderP_apply]
  field_simp [hs0, hq₂_ne]
  rw [hsq]
  ring

/-- Logarithmic-derivative form of `hasDerivAt_riccatiBeta` at `x ∈ J`. -/
theorem hasDerivAt_riccatiBeta_log {q₁ q₂ : ℝ → ℝ} {J : Set ℝ} (hJo : IsOpen J)
    (hJc : Convex ℝ J) {x₀ x : ℝ} (hx₀ : x₀ ∈ J) (hx : x ∈ J) (hq₁c : ContinuousOn q₁ J)
    (hq₂_diff : DifferentiableAt ℝ q₂ x) (hq₂_pos : 0 < q₂ x) :
    HasDerivAt (riccatiBeta q₁ q₂ x₀)
      (riccatiBeta q₁ q₂ x₀ x *
        (-(1 / 2 : ℝ) * (q₁ x + deriv (fun t ↦ Real.log (q₂ t)) x))) x := by
  refine (hasDerivAt_riccatiBeta hJo hJc hx₀ hx hq₁c hq₂_diff hq₂_pos).congr_deriv ?_
  rw [riccatiToSecondOrderP_eq_log hq₂_pos hq₂_diff]
  ring

/-- Quotient derivative identity `β'(x) / β(x) = -(1 / 2) * (q₁(x) + (log q₂)'(x))`. -/
theorem deriv_div_riccatiBeta_eq {q₁ q₂ : ℝ → ℝ} {J : Set ℝ} (hJo : IsOpen J)
    (hJc : Convex ℝ J) {x₀ x : ℝ} (hx₀ : x₀ ∈ J) (hx : x ∈ J) (hq₁c : ContinuousOn q₁ J)
    (hq₂_diff : DifferentiableAt ℝ q₂ x) (hq₂_pos : 0 < q₂ x) :
    deriv (riccatiBeta q₁ q₂ x₀) x / riccatiBeta q₁ q₂ x₀ x =
      -(1 / 2 : ℝ) * (q₁ x + deriv (fun t ↦ Real.log (q₂ t)) x) := by
  rw [(hasDerivAt_riccatiBeta_log hJo hJc hx₀ hx hq₁c hq₂_diff hq₂_pos).deriv,
    mul_div_cancel_left₀ _ (riccatiBeta_ne_zero hq₂_pos)]

end ExplicitBeta

/-! ### 3. Auxiliary Kernel `h(x)` and Volterra Series `α(x)` — Eqs. `(R10)`–`(R12)` -/

section AuxiliaryKernelAndPair

/-- Explicit normal-form auxiliary coefficient `h(x)` of Eq. `(R10)`:
`-q₂ q₀ - (1/2) q₁' - (1/2) (log q₂)'' + (1/4) q₁² + (1/2) q₁ (log q₂)' + (1/4) ((log q₂)')²`. -/
noncomputable def riccatiAuxiliaryH (q₀ q₁ q₂ : ℝ → ℝ) (x : ℝ) : ℝ :=
  -q₂ x * q₀ x - (1 / 2 : ℝ) * deriv q₁ x -
    (1 / 2 : ℝ) * iteratedDeriv 2 (fun t ↦ Real.log (q₂ t)) x +
    (1 / 4 : ℝ) * (q₁ x) ^ 2 + (1 / 2 : ℝ) * q₁ x * deriv (fun t ↦ Real.log (q₂ t)) x +
    (1 / 4 : ℝ) * (deriv (fun t ↦ Real.log (q₂ t)) x) ^ 2

/-- Explicit defining formula for `riccatiAuxiliaryH`. -/
theorem riccatiAuxiliaryH_def (q₀ q₁ q₂ : ℝ → ℝ) :
    riccatiAuxiliaryH q₀ q₁ q₂ = fun x ↦
      -q₂ x * q₀ x - (1 / 2 : ℝ) * deriv q₁ x -
        (1 / 2 : ℝ) * iteratedDeriv 2 (fun t ↦ Real.log (q₂ t)) x +
        (1 / 4 : ℝ) * (q₁ x) ^ 2 + (1 / 2 : ℝ) * q₁ x * deriv (fun t ↦ Real.log (q₂ t)) x +
        (1 / 4 : ℝ) * (deriv (fun t ↦ Real.log (q₂ t)) x) ^ 2 := by
  rfl

/-- Pointwise evaluation of `riccatiAuxiliaryH`. -/
@[simp, grind =]
theorem riccatiAuxiliaryH_apply (q₀ q₁ q₂ : ℝ → ℝ) (x : ℝ) :
    riccatiAuxiliaryH q₀ q₁ q₂ x =
      -q₂ x * q₀ x - (1 / 2 : ℝ) * deriv q₁ x -
        (1 / 2 : ℝ) * iteratedDeriv 2 (fun t ↦ Real.log (q₂ t)) x +
        (1 / 4 : ℝ) * (q₁ x) ^ 2 + (1 / 2 : ℝ) * q₁ x * deriv (fun t ↦ Real.log (q₂ t)) x +
        (1 / 4 : ℝ) * (deriv (fun t ↦ Real.log (q₂ t)) x) ^ 2 := by
  rfl

/-- `C¹` regularity of `riccatiToSecondOrderP q₁ q₂` at `x` when `q₁` is `C¹`, `q₂` is `C²`, and
`q₂ x ≠ 0`. -/
theorem contDiffAt_riccatiToSecondOrderP {q₁ q₂ : ℝ → ℝ} {x : ℝ}
    (hq₁ : ContDiffAt ℝ 1 q₁ x) (hq₂ : ContDiffAt ℝ 2 q₂ x) (hq₂_ne : q₂ x ≠ 0) :
    ContDiffAt ℝ 1 (riccatiToSecondOrderP q₁ q₂) x := by
  have hdq₂ : ContDiffAt ℝ 1 (deriv q₂) x := contDiffAt_deriv_of_succ (n := 1) hq₂
  have hq₂_1 : ContDiffAt ℝ 1 q₂ x := hq₂.of_le (by decide)
  rw [riccatiToSecondOrderP_def]
  exact hq₁.neg.sub (hdq₂.div hq₂_1 hq₂_ne)

/-- **Identification of `(R10)` with `riccatiAuxKernel`**: at every point where `q₁` is `C¹`, `q₂`
is `C²`, and `0 < q₂ x`, `riccatiAuxiliaryH q₀ q₁ q₂ x` coincides with
`riccatiAuxKernel (riccatiToSecondOrderP q₁ q₂) (riccatiToSecondOrderQ q₀ q₂) x`. -/
theorem riccatiAuxiliaryH_eq_riccatiAuxKernel {q₀ q₁ q₂ : ℝ → ℝ} {x : ℝ}
    (hq₁ : ContDiffAt ℝ 1 q₁ x) (hq₂ : ContDiffAt ℝ 2 q₂ x) (hq₂_pos : 0 < q₂ x) :
    riccatiAuxiliaryH q₀ q₁ q₂ x =
      riccatiAuxKernel (riccatiToSecondOrderP q₁ q₂) (riccatiToSecondOrderQ q₀ q₂) x := by
  set L : ℝ → ℝ := fun t ↦ Real.log (q₂ t)
  have hL_C2 : ContDiffAt ℝ 2 L x := hq₂.log hq₂_pos.ne'
  have hL_dC1 : ContDiffAt ℝ 1 (deriv L) x := contDiffAt_deriv_of_succ (n := 1) hL_C2
  have hq₁_diff : DifferentiableAt ℝ q₁ x := hq₁.differentiableAt (by decide)
  have hL_ddiff : DifferentiableAt ℝ (deriv L) x := hL_dC1.differentiableAt (by decide)
  have hp_ev : riccatiToSecondOrderP q₁ q₂ =ᶠ[𝓝 x] fun t ↦ -q₁ t - deriv L t := by
    have hpos_ev : ∀ᶠ t in 𝓝 x, 0 < q₂ t :=
      hq₂.continuousAt.eventually (isOpen_Ioi.mem_nhds hq₂_pos)
    filter_upwards [hpos_ev, eventually_differentiableAt_of_contDiffAt_two hq₂] with
      t ht_pos ht_diff
    exact riccatiToSecondOrderP_eq_log ht_pos ht_diff
  have hd_sub : HasDerivAt (fun t ↦ -q₁ t - deriv L t)
      (-deriv q₁ x - deriv (deriv L) x) x :=
    hq₁_diff.hasDerivAt.neg.sub hL_ddiff.hasDerivAt
  have hdp : deriv (riccatiToSecondOrderP q₁ q₂) x = -deriv q₁ x - iteratedDeriv 2 L x := by
    rw [hp_ev.deriv_eq, hd_sub.deriv, iteratedDeriv_succ, iteratedDeriv_one]
  have hp_x : riccatiToSecondOrderP q₁ q₂ x = -q₁ x - deriv L x :=
    riccatiToSecondOrderP_eq_log hq₂_pos (hq₂.differentiableAt (by decide))
  rw [riccatiAuxKernel_apply, riccatiToSecondOrderQ_apply, hdp, hp_x, riccatiAuxiliaryH_apply]
  dsimp only [L]
  ring

/-- Continuity of `riccatiAuxiliaryH q₀ q₁ q₂` on `J`. -/
theorem continuousOn_riccatiAuxiliaryH {q₀ q₁ q₂ : ℝ → ℝ} {J : Set ℝ}
    (hq₀ : ContinuousOn q₀ J) (hq₁ : ∀ x ∈ J, ContDiffAt ℝ 1 q₁ x)
    (hq₂ : ∀ x ∈ J, ContDiffAt ℝ 2 q₂ x) (hq₂_pos : ∀ x ∈ J, 0 < q₂ x) :
    ContinuousOn (riccatiAuxiliaryH q₀ q₁ q₂) J := by
  have hp_C1 : ∀ x ∈ J, ContDiffAt ℝ 1 (riccatiToSecondOrderP q₁ q₂) x :=
    fun x hx ↦ contDiffAt_riccatiToSecondOrderP (hq₁ x hx) (hq₂ x hx) (hq₂_pos x hx).ne'
  have hq₂c : ContinuousOn q₂ J := fun x hx ↦ (hq₂ x hx).continuousAt.continuousWithinAt
  have hq_cont : ContinuousOn (riccatiToSecondOrderQ q₀ q₂) J := by
    rw [riccatiToSecondOrderQ_def]
    exact hq₂c.mul hq₀
  exact (continuousOn_riccatiAuxKernel hp_C1 hq_cont).congr fun x hx ↦
    riccatiAuxiliaryH_eq_riccatiAuxKernel (hq₁ x hx) (hq₂ x hx) (hq₂_pos x hx)

private lemma iteratedVolterraOp_congr_on_convex {J : Set ℝ} (hJc : Convex ℝ J)
    (h0 : (0 : ℝ) ∈ J) {h₁ h₂ : ℝ → ℝ} (heq : Set.EqOn h₁ h₂ J) (n : ℕ) {x : ℝ}
    (hx : x ∈ J) :
    MeasureTheory.iteratedVolterraOp (volterraSecondOrderKernel h₁) 0 n (fun _ ↦ 1) x =
      MeasureTheory.iteratedVolterraOp (volterraSecondOrderKernel h₂) 0 n (fun _ ↦ 1) x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [MeasureTheory.iteratedVolterraOp_succ, MeasureTheory.volterraOp_apply,
      MeasureTheory.iteratedVolterraOp_succ, MeasureTheory.volterraOp_apply]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hsJ : s ∈ J := hJc.ordConnected.uIcc_subset h0 hx hs
    rw [volterraSecondOrderKernel_apply, volterraSecondOrderKernel_apply, heq hsJ, ih hsJ]

/-- On any convex interval `J` with `0 ∈ J`, `alphaVolterraSeries` depends only on the values of
`h` on `J`. -/
theorem alphaVolterraSeries_congr_on_convex {J : Set ℝ} (hJc : Convex ℝ J) (h0 : (0 : ℝ) ∈ J)
    {h₁ h₂ : ℝ → ℝ} (heq : Set.EqOn h₁ h₂ J) {x : ℝ} (hx : x ∈ J) :
    alphaVolterraSeries h₁ x = alphaVolterraSeries h₂ x := by
  simp only [alphaVolterraSeries_apply, MeasureTheory.volterraNeumannSolution_apply]
  exact tsum_congr fun n ↦ iteratedVolterraOp_congr_on_convex hJc h0 heq n hx

/-- On a convex interval `J` with `0 ∈ J`, `alphaVolterraSeries (riccatiAuxiliaryH q₀ q₁ q₂)`
agrees with
`alphaVolterraSeries (riccatiAuxKernel (riccatiToSecondOrderP q₁ q₂) (riccatiToSecondOrderQ
q₀ q₂))`. -/
theorem alphaVolterraSeries_riccatiAuxiliaryH_eqOn {q₀ q₁ q₂ : ℝ → ℝ} {J : Set ℝ}
    (hJc : Convex ℝ J) (h0 : (0 : ℝ) ∈ J) (hq₁ : ∀ x ∈ J, ContDiffAt ℝ 1 q₁ x)
    (hq₂ : ∀ x ∈ J, ContDiffAt ℝ 2 q₂ x) (hq₂_pos : ∀ x ∈ J, 0 < q₂ x) :
    Set.EqOn (alphaVolterraSeries (riccatiAuxiliaryH q₀ q₁ q₂))
      (alphaVolterraSeries
        (riccatiAuxKernel (riccatiToSecondOrderP q₁ q₂) (riccatiToSecondOrderQ q₀ q₂))) J :=
  fun _ hx ↦ alphaVolterraSeries_congr_on_convex hJc h0
    (fun t ht ↦ riccatiAuxiliaryH_eq_riccatiAuxKernel (hq₁ t ht) (hq₂ t ht) (hq₂_pos t ht)) hx

/-- **Explicit normal-form ODE verification `(R12)`**: `alphaVolterraSeries (riccatiAuxiliaryH
q₀ q₁ q₂)` is `C²` on `J` and solves `α'' - riccatiAuxiliaryH * α = 0` on `J`. -/
theorem isSecondOrderLinearSolOn_alphaVolterraSeries_riccatiAuxiliaryH {q₀ q₁ q₂ : ℝ → ℝ}
    {J : Set ℝ} (hJo : IsOpen J) (hJc : Convex ℝ J) (h0 : (0 : ℝ) ∈ J)
    (hq₀ : ContinuousOn q₀ J) (hq₁ : ∀ x ∈ J, ContDiffAt ℝ 1 q₁ x)
    (hq₂ : ∀ x ∈ J, ContDiffAt ℝ 2 q₂ x) (hq₂_pos : ∀ x ∈ J, 0 < q₂ x) :
    ODE.IsSecondOrderLinearSolOn (fun _ ↦ 1) 0 (fun x ↦ -riccatiAuxiliaryH q₀ q₁ q₂ x) 0 J
      (alphaVolterraSeries (riccatiAuxiliaryH q₀ q₁ q₂)) :=
  isSecondOrderLinearSolOn_alphaVolterraSeries hJo hJc h0
    (continuousOn_riccatiAuxiliaryH hq₀ hq₁ hq₂ hq₂_pos)

/-- **Explicit recursive integrating-factor pair theorem**: on an open convex interval `J` with
`0 ∈ J` and `x₀ ∈ J`, `(alphaVolterraSeries (riccatiAuxiliaryH q₀ q₁ q₂), riccatiBeta q₁ q₂ x₀)`
is a recursive integrating-factor pair for `(riccatiToSecondOrderP q₁ q₂,
riccatiToSecondOrderQ q₀ q₂)` on `J`. -/
theorem isRecursiveIntegratingPairOn_explicitRiccati {q₀ q₁ q₂ : ℝ → ℝ} {J : Set ℝ}
    (hJo : IsOpen J) (hJc : Convex ℝ J) (h0 : (0 : ℝ) ∈ J) {x₀ : ℝ} (hx₀ : x₀ ∈ J)
    (hq₀ : ContinuousOn q₀ J) (hq₁ : ∀ x ∈ J, ContDiffAt ℝ 1 q₁ x)
    (hq₂ : ∀ x ∈ J, ContDiffAt ℝ 2 q₂ x) (hq₂_pos : ∀ x ∈ J, 0 < q₂ x) :
    IsRecursiveIntegratingPairOn (riccatiToSecondOrderP q₁ q₂) (riccatiToSecondOrderQ q₀ q₂)
      (alphaVolterraSeries (riccatiAuxiliaryH q₀ q₁ q₂)) (riccatiBeta q₁ q₂ x₀) J := by
  have hq₁c : ContinuousOn q₁ J := fun x hx ↦ (hq₁ x hx).continuousAt.continuousWithinAt
  have hp_C1 : ∀ x ∈ J, ContDiffAt ℝ 1 (riccatiToSecondOrderP q₁ q₂) x :=
    fun x hx ↦ contDiffAt_riccatiToSecondOrderP (hq₁ x hx) (hq₂ x hx) (hq₂_pos x hx).ne'
  have hβ_C2 : ∀ x ∈ J, ContDiffAt ℝ 2 (riccatiBeta q₁ q₂ x₀) x :=
    fun x hx ↦ contDiffAt_riccatiBeta hJo hJc hx₀ hx hq₁c (hq₁ x hx) (hq₂ x hx) (hq₂_pos x hx)
  have hβ0 : ∀ x ∈ J, riccatiBeta q₁ q₂ x₀ x ≠ 0 :=
    fun x hx ↦ riccatiBeta_ne_zero (hq₂_pos x hx)
  have hβd : ∀ x ∈ J, deriv (riccatiBeta q₁ q₂ x₀) x =
      riccatiBeta q₁ q₂ x₀ x * (riccatiToSecondOrderP q₁ q₂ x / 2) :=
    fun x hx ↦ (hasDerivAt_riccatiBeta hJo hJc hx₀ hx hq₁c
      ((hq₂ x hx).differentiableAt (by decide)) (hq₂_pos x hx)).deriv
  refine (isRecursiveIntegratingPairOn_iff_secondOrderLinear hJo hp_C1 hβ_C2 hβ0 hβd).mpr ?_
  have hα_sol := isSecondOrderLinearSolOn_alphaVolterraSeries_riccatiAuxiliaryH
    hJo hJc h0 hq₀ hq₁ hq₂ hq₂_pos
  refine ⟨hα_sol.1, fun x hx ↦ ?_⟩
  have hpt := hα_sol.2 x hx
  simp only [ODE.secondOrderLinearOp_apply, one_mul, Pi.zero_apply, zero_mul, add_zero] at hpt ⊢
  rw [← riccatiAuxiliaryH_eq_riccatiAuxKernel (hq₁ x hx) (hq₂ x hx) (hq₂_pos x hx)]
  exact hpt

end AuxiliaryKernelAndPair

/-! ### 4. Explicit Particular and General Riccati Solutions — Eqs. `(R13)`–`(R14)` -/

section ExplicitSolutions

/-- Explicit particular solution `y_p` of the Riccati equation `y' = q₀ + q₁ y + q₂ y²` (`(R13)`):
`-(1 / q₂ x) * d/dx log(α(x)) - (1 / (2 q₂ x)) * (q₁ x + d/dx log(q₂ x))` with
`α = alphaVolterraSeries (riccatiAuxiliaryH q₀ q₁ q₂)`. -/
noncomputable def riccatiExplicitParticularSol (q₀ q₁ q₂ : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(1 / q₂ x) *
      deriv (fun t ↦ Real.log (alphaVolterraSeries (riccatiAuxiliaryH q₀ q₁ q₂) t)) x -
    (1 / (2 * q₂ x)) * (q₁ x + deriv (fun t ↦ Real.log (q₂ t)) x)

/-- Explicit defining formula for `riccatiExplicitParticularSol`. -/
theorem riccatiExplicitParticularSol_def (q₀ q₁ q₂ : ℝ → ℝ) :
    riccatiExplicitParticularSol q₀ q₁ q₂ = fun x ↦
      -(1 / q₂ x) *
          deriv (fun t ↦ Real.log (alphaVolterraSeries (riccatiAuxiliaryH q₀ q₁ q₂) t)) x -
        (1 / (2 * q₂ x)) * (q₁ x + deriv (fun t ↦ Real.log (q₂ t)) x) := by
  rfl

/-- Pointwise evaluation of `riccatiExplicitParticularSol`. -/
@[simp, grind =]
theorem riccatiExplicitParticularSol_apply (q₀ q₁ q₂ : ℝ → ℝ) (x : ℝ) :
    riccatiExplicitParticularSol q₀ q₁ q₂ x =
      -(1 / q₂ x) *
          deriv (fun t ↦ Real.log (alphaVolterraSeries (riccatiAuxiliaryH q₀ q₁ q₂) t)) x -
        (1 / (2 * q₂ x)) * (q₁ x + deriv (fun t ↦ Real.log (q₂ t)) x) := by
  rfl

/-- Explicit quadrature term `y_q` of the Riccati equation (`(R14)`):
`-(C + ∫₀^x α(t)⁻² dt)⁻¹ / (q₂(x) * α(x)²)`. -/
noncomputable def riccatiExplicitQuadratureSol (q₀ q₁ q₂ : ℝ → ℝ) (C x : ℝ) : ℝ :=
  -(C + ∫ t in (0 : ℝ)..x,
      ((alphaVolterraSeries (riccatiAuxiliaryH q₀ q₁ q₂) t) ^ 2)⁻¹)⁻¹ /
    (q₂ x * (alphaVolterraSeries (riccatiAuxiliaryH q₀ q₁ q₂) x) ^ 2)

/-- Explicit defining formula for `riccatiExplicitQuadratureSol`. -/
theorem riccatiExplicitQuadratureSol_def (q₀ q₁ q₂ : ℝ → ℝ) (C : ℝ) :
    riccatiExplicitQuadratureSol q₀ q₁ q₂ C = fun x ↦
      -(C + ∫ t in (0 : ℝ)..x,
          ((alphaVolterraSeries (riccatiAuxiliaryH q₀ q₁ q₂) t) ^ 2)⁻¹)⁻¹ /
        (q₂ x * (alphaVolterraSeries (riccatiAuxiliaryH q₀ q₁ q₂) x) ^ 2) := by
  rfl

/-- Pointwise evaluation of `riccatiExplicitQuadratureSol`. -/
@[simp, grind =]
theorem riccatiExplicitQuadratureSol_apply (q₀ q₁ q₂ : ℝ → ℝ) (C x : ℝ) :
    riccatiExplicitQuadratureSol q₀ q₁ q₂ C x =
      -(C + ∫ t in (0 : ℝ)..x,
          ((alphaVolterraSeries (riccatiAuxiliaryH q₀ q₁ q₂) t) ^ 2)⁻¹)⁻¹ /
        (q₂ x * (alphaVolterraSeries (riccatiAuxiliaryH q₀ q₁ q₂) x) ^ 2) := by
  rfl

/-- Explicit general Riccati solution `y_p + y_q` combining `(R13)` and `(R14)`. -/
noncomputable def riccatiExplicitGeneralSol (q₀ q₁ q₂ : ℝ → ℝ) (C x : ℝ) : ℝ :=
  riccatiExplicitParticularSol q₀ q₁ q₂ x + riccatiExplicitQuadratureSol q₀ q₁ q₂ C x

/-- Explicit defining formula for `riccatiExplicitGeneralSol`. -/
theorem riccatiExplicitGeneralSol_def (q₀ q₁ q₂ : ℝ → ℝ) (C : ℝ) :
    riccatiExplicitGeneralSol q₀ q₁ q₂ C =
      fun x ↦ riccatiExplicitParticularSol q₀ q₁ q₂ x +
        riccatiExplicitQuadratureSol q₀ q₁ q₂ C x := by
  rfl

/-- Pointwise evaluation of `riccatiExplicitGeneralSol`. -/
@[simp, grind =]
theorem riccatiExplicitGeneralSol_apply (q₀ q₁ q₂ : ℝ → ℝ) (C x : ℝ) :
    riccatiExplicitGeneralSol q₀ q₁ q₂ C x =
      riccatiExplicitParticularSol q₀ q₁ q₂ x + riccatiExplicitQuadratureSol q₀ q₁ q₂ C x := by
  rfl

/-- Identification of `riccatiExplicitParticularSol` with `riccatiParticularSol` for the explicit
pair `(alphaVolterraSeries (riccatiAuxiliaryH q₀ q₁ q₂), riccatiBeta q₁ q₂ x₀)`. -/
theorem riccatiExplicitParticularSol_eq_riccatiParticularSol {q₀ q₁ q₂ : ℝ → ℝ} {J : Set ℝ}
    (hJo : IsOpen J) (hJc : Convex ℝ J) (h0 : (0 : ℝ) ∈ J) {x₀ x : ℝ} (hx₀ : x₀ ∈ J) (hx : x ∈ J)
    (hq₀ : ContinuousOn q₀ J) (hq₁ : ∀ t ∈ J, ContDiffAt ℝ 1 q₁ t)
    (hq₂ : ∀ t ∈ J, ContDiffAt ℝ 2 q₂ t) (hq₂_pos : ∀ t ∈ J, 0 < q₂ t)
    (hα_pos : 0 < alphaVolterraSeries (riccatiAuxiliaryH q₀ q₁ q₂) x) :
    riccatiExplicitParticularSol q₀ q₁ q₂ x =
      riccatiParticularSol (alphaVolterraSeries (riccatiAuxiliaryH q₀ q₁ q₂))
        (riccatiBeta q₁ q₂ x₀) q₂ x := by
  set α := alphaVolterraSeries (riccatiAuxiliaryH q₀ q₁ q₂)
  set β := riccatiBeta q₁ q₂ x₀
  have hh_cont : ContinuousOn (riccatiAuxiliaryH q₀ q₁ q₂) J :=
    continuousOn_riccatiAuxiliaryH hq₀ hq₁ hq₂ hq₂_pos
  have hα_deriv := hasDerivAt_alphaVolterraSeries hJo hJc h0 hh_cont hx
  have hlog_α : deriv (fun t ↦ Real.log (α t)) x = deriv α x / α x := by
    have hlog := (Real.hasDerivAt_log hα_pos.ne').comp x hα_deriv
    rw [show (fun t ↦ Real.log (α t)) = Real.log ∘ α from rfl, hlog.deriv, hα_deriv.deriv]
    ring
  have hq₁c : ContinuousOn q₁ J := fun t ht ↦ (hq₁ t ht).continuousAt.continuousWithinAt
  have hβ_div := deriv_div_riccatiBeta_eq hJo hJc hx₀ hx hq₁c
    ((hq₂ x hx).differentiableAt (by decide)) (hq₂_pos x hx)
  have hq₂x : q₂ x ≠ 0 := (hq₂_pos x hx).ne'
  have hαx : α x ≠ 0 := hα_pos.ne'
  have hβx : β x ≠ 0 := riccatiBeta_ne_zero (hq₂_pos x hx)
  rw [riccatiExplicitParticularSol_apply, riccatiParticularSol_apply, hlog_α]
  have hβ_term : (1 / (2 * q₂ x)) * (q₁ x + deriv (fun t ↦ Real.log (q₂ t)) x) =
      -(deriv β x / (q₂ x * β x)) := by
    rw [show deriv β x / (q₂ x * β x) = (deriv β x / β x) / q₂ x by field_simp [hq₂x, hβx],
      hβ_div]
    field_simp [hq₂x]
  rw [hβ_term]
  field_simp [hq₂x, hαx]
  ring

/-- Unconditional identification of `riccatiExplicitQuadratureSol` with
`riccatiQuadratureSol ... 0 C x`. -/
theorem riccatiExplicitQuadratureSol_eq_riccatiQuadratureSol (q₀ q₁ q₂ : ℝ → ℝ) (C x : ℝ) :
    riccatiExplicitQuadratureSol q₀ q₁ q₂ C x =
      riccatiQuadratureSol (alphaVolterraSeries (riccatiAuxiliaryH q₀ q₁ q₂)) q₂ 0 C x := by
  rw [riccatiExplicitQuadratureSol_apply, riccatiQuadratureSol_apply, div_eq_mul_inv,
    div_eq_mul_inv, one_div, neg_mul, neg_mul, mul_comm]

/-- Identification of `riccatiExplicitGeneralSol` with `riccatiGeneralSol ... 0 C x`. -/
theorem riccatiExplicitGeneralSol_eq_riccatiGeneralSol {q₀ q₁ q₂ : ℝ → ℝ} {J : Set ℝ}
    (hJo : IsOpen J) (hJc : Convex ℝ J) (h0 : (0 : ℝ) ∈ J) {x₀ x : ℝ} (hx₀ : x₀ ∈ J) (hx : x ∈ J)
    (hq₀ : ContinuousOn q₀ J) (hq₁ : ∀ t ∈ J, ContDiffAt ℝ 1 q₁ t)
    (hq₂ : ∀ t ∈ J, ContDiffAt ℝ 2 q₂ t) (hq₂_pos : ∀ t ∈ J, 0 < q₂ t)
    (hα_pos : 0 < alphaVolterraSeries (riccatiAuxiliaryH q₀ q₁ q₂) x) (C : ℝ) :
    riccatiExplicitGeneralSol q₀ q₁ q₂ C x =
      riccatiGeneralSol (alphaVolterraSeries (riccatiAuxiliaryH q₀ q₁ q₂))
        (riccatiBeta q₁ q₂ x₀) q₂ 0 C x := by
  rw [riccatiExplicitGeneralSol_apply, riccatiGeneralSol_apply,
    riccatiExplicitParticularSol_eq_riccatiParticularSol hJo hJc h0 hx₀ hx hq₀ hq₁ hq₂ hq₂_pos
      hα_pos,
    riccatiExplicitQuadratureSol_eq_riccatiQuadratureSol]

/-- **Explicit particular solution theorem `(R13)`**: if `J` is an open convex interval containing
`0`, `q₀` is continuous, `q₁` is `C¹`, `q₂` is `C²` and strictly positive on `J`, and
`0 < alphaVolterraSeries (riccatiAuxiliaryH q₀ q₁ q₂)` on `J`, then `riccatiExplicitParticularSol
q₀ q₁ q₂` solves `y' = q₀ + q₁ y + q₂ y²` on `J`. -/
theorem isRiccatiSolOn_riccatiExplicitParticularSol {q₀ q₁ q₂ : ℝ → ℝ} {J : Set ℝ}
    (hJo : IsOpen J) (hJc : Convex ℝ J) (h0 : (0 : ℝ) ∈ J) (hq₀ : ContinuousOn q₀ J)
    (hq₁ : ∀ x ∈ J, ContDiffAt ℝ 1 q₁ x) (hq₂ : ∀ x ∈ J, ContDiffAt ℝ 2 q₂ x)
    (hq₂_pos : ∀ x ∈ J, 0 < q₂ x)
    (hα_pos : ∀ x ∈ J, 0 < alphaVolterraSeries (riccatiAuxiliaryH q₀ q₁ q₂) x) :
    ODE.IsRiccatiSolOn q₀ q₁ q₂ (riccatiExplicitParticularSol q₀ q₁ q₂) J := by
  have hpair := isRecursiveIntegratingPairOn_explicitRiccati hJo hJc h0 h0 hq₀ hq₁ hq₂ hq₂_pos
  have hsol := isRiccatiSolOn_riccatiParticularSol hJo (fun x hx ↦ (hq₂ x hx).of_le (by decide))
    (fun x hx ↦ (hq₂_pos x hx).ne') hpair (fun x hx ↦ (hα_pos x hx).ne')
    (fun x hx ↦ riccatiBeta_ne_zero (hq₂_pos x hx))
  refine hsol.congr (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun x hx ↦ ?_
  exact (riccatiExplicitParticularSol_eq_riccatiParticularSol hJo hJc h0 h0 hx hq₀ hq₁ hq₂ hq₂_pos
    (hα_pos x hx)).symm

/-- **Explicit general solution theorem `(R13)`–`(R14)`**: under the same regularity and
positivity assumptions, for any constant `C : ℝ` whose quadrature denominator
`C + ∫₀^x α(t)⁻² dt` does not vanish on `J`, `riccatiExplicitGeneralSol q₀ q₁ q₂ C` solves
`y' = q₀ + q₁ y + q₂ y²` on `J`. -/
theorem isRiccatiSolOn_riccatiExplicitGeneralSol {q₀ q₁ q₂ : ℝ → ℝ} {J : Set ℝ}
    (hJo : IsOpen J) (hJc : Convex ℝ J) (h0 : (0 : ℝ) ∈ J) (hq₀ : ContinuousOn q₀ J)
    (hq₁ : ∀ x ∈ J, ContDiffAt ℝ 1 q₁ x) (hq₂ : ∀ x ∈ J, ContDiffAt ℝ 2 q₂ x)
    (hq₂_pos : ∀ x ∈ J, 0 < q₂ x)
    (hα_pos : ∀ x ∈ J, 0 < alphaVolterraSeries (riccatiAuxiliaryH q₀ q₁ q₂) x) {C : ℝ}
    (hden : ∀ x ∈ J,
      C + ∫ t in (0 : ℝ)..x, ((alphaVolterraSeries (riccatiAuxiliaryH q₀ q₁ q₂) t) ^ 2)⁻¹ ≠ 0) :
    ODE.IsRiccatiSolOn q₀ q₁ q₂ (riccatiExplicitGeneralSol q₀ q₁ q₂ C) J := by
  have hpair := isRecursiveIntegratingPairOn_explicitRiccati hJo hJc h0 h0 hq₀ hq₁ hq₂ hq₂_pos
  have hsol := isRiccatiSolOn_riccatiGeneralSol_zero hJo hJc h0
    (fun x hx ↦ (hq₂ x hx).of_le (by decide)) (fun x hx ↦ (hq₂_pos x hx).ne') hpair
    (fun x hx ↦ (hα_pos x hx).ne') (fun x hx ↦ riccatiBeta_ne_zero (hq₂_pos x hx)) hden
  refine hsol.congr (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun x hx ↦ ?_
  exact (riccatiExplicitGeneralSol_eq_riccatiGeneralSol hJo hJc h0 h0 hx hq₀ hq₁ hq₂ hq₂_pos
    (hα_pos x hx) C).symm

/-- **Bernoulli equation for `(R14)`**: `y_q = riccatiExplicitQuadratureSol q₀ q₁ q₂ C` satisfies
`y_q' = (q₁ + 2 q₂ y_p) y_q + q₂ y_q²` on `J`. -/
theorem hasDerivWithinAt_riccatiExplicitQuadratureSol_bernoulli {q₀ q₁ q₂ : ℝ → ℝ} {J : Set ℝ}
    (hJo : IsOpen J) (hJc : Convex ℝ J) (h0 : (0 : ℝ) ∈ J) (hq₀ : ContinuousOn q₀ J)
    (hq₁ : ∀ x ∈ J, ContDiffAt ℝ 1 q₁ x) (hq₂ : ∀ x ∈ J, ContDiffAt ℝ 2 q₂ x)
    (hq₂_pos : ∀ x ∈ J, 0 < q₂ x)
    (hα_pos : ∀ x ∈ J, 0 < alphaVolterraSeries (riccatiAuxiliaryH q₀ q₁ q₂) x) {C : ℝ}
    (hden : ∀ x ∈ J,
      C + ∫ t in (0 : ℝ)..x, ((alphaVolterraSeries (riccatiAuxiliaryH q₀ q₁ q₂) t) ^ 2)⁻¹ ≠ 0)
    {x : ℝ} (hx : x ∈ J) :
    HasDerivWithinAt (riccatiExplicitQuadratureSol q₀ q₁ q₂ C)
      ((q₁ x + 2 * q₂ x * riccatiExplicitParticularSol q₀ q₁ q₂ x) *
          riccatiExplicitQuadratureSol q₀ q₁ q₂ C x +
        q₂ x * (riccatiExplicitQuadratureSol q₀ q₁ q₂ C x) ^ 2) J x := by
  have hg := isRiccatiSolOn_riccatiExplicitGeneralSol hJo hJc h0 hq₀ hq₁ hq₂ hq₂_pos hα_pos hden
  have hp := isRiccatiSolOn_riccatiExplicitParticularSol hJo hJc h0 hq₀ hq₁ hq₂ hq₂_pos hα_pos
  have hb := ODE.hasDerivWithinAt_sub_bernoulli_of_isRiccatiSolOn hg hp hx
  have hsub : (fun s ↦ riccatiExplicitGeneralSol q₀ q₁ q₂ C s -
      riccatiExplicitParticularSol q₀ q₁ q₂ s) = riccatiExplicitQuadratureSol q₀ q₁ q₂ C := by
    ext s
    simp [riccatiExplicitGeneralSol_apply]
  have hsubx : riccatiExplicitGeneralSol q₀ q₁ q₂ C x -
      riccatiExplicitParticularSol q₀ q₁ q₂ x = riccatiExplicitQuadratureSol q₀ q₁ q₂ C x := by
    simp [riccatiExplicitGeneralSol_apply]
  rwa [hsub, hsubx] at hb

/-- **Completeness of the explicit Riccati general solution `(R13)`–`(R14)`**: on any open convex
interval `J` containing `0` where `0 < alphaVolterraSeries (riccatiAuxiliaryH q₀ q₁ q₂)`, every
Riccati solution `y` coincides on `J` with either `(R13)` or `(R13) + (R14)` for some `C : ℝ`. -/
theorem eqOn_riccatiExplicit_of_isRiccatiSolOn {q₀ q₁ q₂ y : ℝ → ℝ} {J : Set ℝ}
    (hJo : IsOpen J) (hJc : Convex ℝ J) (h0 : (0 : ℝ) ∈ J) (hq₀ : ContinuousOn q₀ J)
    (hq₁ : ∀ x ∈ J, ContDiffAt ℝ 1 q₁ x) (hq₂ : ∀ x ∈ J, ContDiffAt ℝ 2 q₂ x)
    (hq₂_pos : ∀ x ∈ J, 0 < q₂ x)
    (hα_pos : ∀ x ∈ J, 0 < alphaVolterraSeries (riccatiAuxiliaryH q₀ q₁ q₂) x)
    (hy : ODE.IsRiccatiSolOn q₀ q₁ q₂ y J) :
    Set.EqOn y (riccatiExplicitParticularSol q₀ q₁ q₂) J ∨
      ∃ C : ℝ, (∀ x ∈ J,
          C + ∫ t in (0 : ℝ)..x,
            ((alphaVolterraSeries (riccatiAuxiliaryH q₀ q₁ q₂) t) ^ 2)⁻¹ ≠ 0) ∧
        Set.EqOn y (riccatiExplicitGeneralSol q₀ q₁ q₂ C) J := by
  have hq₁c : ContinuousOn q₁ J := fun x hx ↦ (hq₁ x hx).continuousAt.continuousWithinAt
  have hpair := isRecursiveIntegratingPairOn_explicitRiccati hJo hJc h0 h0 hq₀ hq₁ hq₂ hq₂_pos
  rcases eqOn_particular_or_general_zero_of_isRiccatiSolOn hJo hJc h0 hq₀ hq₁c
      (fun x hx ↦ (hq₂ x hx).of_le (by decide)) (fun x hx ↦ (hq₂_pos x hx).ne') hpair
      (fun x hx ↦ (hα_pos x hx).ne') (fun x hx ↦ riccatiBeta_ne_zero (hq₂_pos x hx)) hy with
    hp | ⟨C, hden, hg⟩
  · left
    intro x hx
    rw [hp hx, ← riccatiExplicitParticularSol_eq_riccatiParticularSol hJo hJc h0 h0 hx hq₀ hq₁ hq₂
      hq₂_pos (hα_pos x hx)]
  · right
    refine ⟨C, hden, fun x hx ↦ ?_⟩
    rw [hg hx, ← riccatiExplicitGeneralSol_eq_riccatiGeneralSol hJo hJc h0 h0 hx hq₀ hq₁ hq₂
      hq₂_pos (hα_pos x hx) C]

/-- **Local existence near `0` for `(R13)`–`(R14)`**: if `J` is open with `0 ∈ J`, `q₀` is
continuous on `J`, `q₁` is `C¹` on `J`, and `q₂` is `C²` and strictly positive on `J`, then there
exists `δ > 0` with `Ioo (-δ) δ ⊆ J` on which
`0 < alphaVolterraSeries (riccatiAuxiliaryH q₀ q₁ q₂)` and `(R13)` solves
`y' = q₀ + q₁ y + q₂ y²`. Moreover, for every `C ≠ 0`, there exists `0 < δ' ≤ δ` such that
`(R13) + (R14)` solves the Riccati ODE on `Ioo (-δ') δ'`. -/
theorem exists_isRiccatiSolOn_riccatiExplicit_nhds_zero {q₀ q₁ q₂ : ℝ → ℝ} {J : Set ℝ}
    (hJo : IsOpen J) (h0 : (0 : ℝ) ∈ J) (hq₀ : ContinuousOn q₀ J)
    (hq₁ : ∀ x ∈ J, ContDiffAt ℝ 1 q₁ x) (hq₂ : ∀ x ∈ J, ContDiffAt ℝ 2 q₂ x)
    (hq₂_pos : ∀ x ∈ J, 0 < q₂ x) :
    ∃ δ > 0, Ioo (-δ) δ ⊆ J ∧
      (∀ x ∈ Ioo (-δ) δ, 0 < alphaVolterraSeries (riccatiAuxiliaryH q₀ q₁ q₂) x) ∧
      ODE.IsRiccatiSolOn q₀ q₁ q₂ (riccatiExplicitParticularSol q₀ q₁ q₂) (Ioo (-δ) δ) ∧
      ∀ C : ℝ, C ≠ 0 → ∃ δ' > 0, δ' ≤ δ ∧
        (∀ x ∈ Ioo (-δ') δ',
          C + ∫ t in (0 : ℝ)..x,
            ((alphaVolterraSeries (riccatiAuxiliaryH q₀ q₁ q₂) t) ^ 2)⁻¹ ≠ 0) ∧
        ODE.IsRiccatiSolOn q₀ q₁ q₂ (riccatiExplicitGeneralSol q₀ q₁ q₂ C) (Ioo (-δ') δ') := by
  set α := alphaVolterraSeries (riccatiAuxiliaryH q₀ q₁ q₂)
  rcases Metric.isOpen_iff.mp hJo 0 h0 with ⟨r, hr0, hr⟩
  have hr_sub : Ioo (-r) r ⊆ J := fun t ht ↦
    hr (by simpa [Real.dist_eq, abs_lt] using ht)
  have h0r : (0 : ℝ) ∈ Ioo (-r) r := ⟨neg_lt_zero.mpr hr0, hr0⟩
  have hh_r : ContinuousOn (riccatiAuxiliaryH q₀ q₁ q₂) (Ioo (-r) r) :=
    (continuousOn_riccatiAuxiliaryH hq₀ hq₁ hq₂ hq₂_pos).mono hr_sub
  have hα_cont : ContinuousOn α (Ioo (-r) r) :=
    continuousOn_alphaVolterraSeries isOpen_Ioo (convex_Ioo (-r) r) h0r hh_r
  have hα_contAt : ContinuousAt α 0 := hα_cont.continuousAt (isOpen_Ioo.mem_nhds h0r)
  have hα0 : 0 < α 0 := by simp [α]
  have hα_ev : ∀ᶠ x in 𝓝 (0 : ℝ), 0 < α x := hα_contAt.eventually (isOpen_Ioi.mem_nhds hα0)
  rcases Metric.mem_nhds_iff.mp hα_ev with ⟨s, hs0, hs⟩
  set δ := min r s
  have hδ0 : 0 < δ := lt_min hr0 hs0
  have h0δ : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ0, hδ0⟩
  have hδ_r : Ioo (-δ) δ ⊆ Ioo (-r) r :=
    Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
  have hδ_s : Ioo (-δ) δ ⊆ Ioo (-s) s :=
    Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _)
  have hδ_sub : Ioo (-δ) δ ⊆ J := hδ_r.trans hr_sub
  have hα_pos : ∀ x ∈ Ioo (-δ) δ, 0 < α x := fun x hx ↦
    hs (by simpa [Real.dist_eq, abs_lt] using hδ_s hx)
  refine ⟨δ, hδ0, hδ_sub, hα_pos, ?_, ?_⟩
  · exact isRiccatiSolOn_riccatiExplicitParticularSol isOpen_Ioo (convex_Ioo (-δ) δ) h0δ
      (hq₀.mono hδ_sub) (fun x hx ↦ hq₁ x (hδ_sub hx)) (fun x hx ↦ hq₂ x (hδ_sub hx))
      (fun x hx ↦ hq₂_pos x (hδ_sub hx)) hα_pos
  · intro C hC
    have hα_contδ : ContinuousOn α (Ioo (-δ) δ) := hα_cont.mono hδ_r
    have hinv_cont : ContinuousOn (fun t ↦ ((α t) ^ 2)⁻¹) (Ioo (-δ) δ) :=
      (hα_contδ.pow 2).inv₀ fun t ht ↦ pow_ne_zero 2 (hα_pos t ht).ne'
    have hI_contAt : ContinuousAt (fun x ↦ ∫ t in (0 : ℝ)..x, ((α t) ^ 2)⁻¹) 0 :=
      (hasDerivAt_intervalIntegral_of_open_convex isOpen_Ioo (convex_Ioo (-δ) δ) h0δ h0δ
        hinv_cont).continuousAt
    have hD_contAt : ContinuousAt (fun x ↦ C + ∫ t in (0 : ℝ)..x, ((α t) ^ 2)⁻¹) 0 :=
      continuousAt_const.add hI_contAt
    have hD0 : C + ∫ t in (0 : ℝ)..(0 : ℝ), ((α t) ^ 2)⁻¹ ≠ 0 := by
      simpa using hC
    have hD_ev : ∀ᶠ x in 𝓝 (0 : ℝ), C + ∫ t in (0 : ℝ)..x, ((α t) ^ 2)⁻¹ ≠ 0 :=
      hD_contAt.eventually (isOpen_ne.mem_nhds hD0)
    rcases Metric.mem_nhds_iff.mp hD_ev with ⟨u, hu0, hu⟩
    set δ' := min δ u
    have hδ'0 : 0 < δ' := lt_min hδ0 hu0
    have h0δ' : (0 : ℝ) ∈ Ioo (-δ') δ' := ⟨neg_lt_zero.mpr hδ'0, hδ'0⟩
    have hδ'δ : Ioo (-δ') δ' ⊆ Ioo (-δ) δ :=
      Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
    have hδ'J : Ioo (-δ') δ' ⊆ J := hδ'δ.trans hδ_sub
    have hden' : ∀ x ∈ Ioo (-δ') δ', C + ∫ t in (0 : ℝ)..x, ((α t) ^ 2)⁻¹ ≠ 0 := fun x hx ↦
      hu (by simpa [Real.dist_eq, abs_lt] using
        Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _) hx)
    refine ⟨δ', hδ'0, min_le_left _ _, hden', ?_⟩
    exact isRiccatiSolOn_riccatiExplicitGeneralSol isOpen_Ioo (convex_Ioo (-δ') δ') h0δ'
      (hq₀.mono hδ'J) (fun x hx ↦ hq₁ x (hδ'J hx)) (fun x hx ↦ hq₂ x (hδ'J hx))
      (fun x hx ↦ hq₂_pos x (hδ'J hx)) (fun x hx ↦ hα_pos x (hδ'δ hx)) hden'

/-- **Non-vacuity witness** for `(R13)` and `(R14)`: for `q₀ = -1`, `q₁ = 0`, `q₂ = 1`
(`y' = -1 + y²`), `riccatiAuxiliaryH = 1 ≥ 0` globally, so `1 ≤ alphaVolterraSeries` on `ℝ`,
`(R13)` solves the Riccati ODE on all of `ℝ`, and `(R14)` with `C = 1` solves it on `(-1, 1)`. -/
theorem exists_isRiccatiSolOn_riccatiExplicit_univ_witness :
    let q₀ : ℝ → ℝ := fun _ ↦ -1
    let q₁ : ℝ → ℝ := 0
    let q₂ : ℝ → ℝ := fun _ ↦ 1
    let α := alphaVolterraSeries (riccatiAuxiliaryH q₀ q₁ q₂)
    (∀ x : ℝ, 1 ≤ α x) ∧
      ODE.IsRiccatiSol q₀ q₁ q₂ (riccatiExplicitParticularSol q₀ q₁ q₂) ∧
      ODE.IsRiccatiSolOn q₀ q₁ q₂ (riccatiExplicitGeneralSol q₀ q₁ q₂ 1) (Ioo (-1) 1) := by
  intro q₀ q₁ q₂ α
  have hH : riccatiAuxiliaryH q₀ q₁ q₂ = fun _ ↦ (1 : ℝ) := by
    ext x
    simp [q₀, q₁, q₂, riccatiAuxiliaryH_apply, Real.log_one]
  have hα : ∀ x : ℝ, 1 ≤ α x := by
    intro x
    refine one_le_alphaVolterraSeries_of_nonneg isOpen_univ convex_univ (Set.mem_univ 0)
      (by rw [hH]; exact continuousOn_const) (fun s _ ↦ by rw [hH]; norm_num) (Set.mem_univ x)
  have hα_pos : ∀ x ∈ Set.univ, 0 < α x := fun x _ ↦ lt_of_lt_of_le zero_lt_one (hα x)
  have hp : ODE.IsRiccatiSol q₀ q₁ q₂ (riccatiExplicitParticularSol q₀ q₁ q₂) := by
    rw [← ODE.isRiccatiSolOn_univ]
    exact isRiccatiSolOn_riccatiExplicitParticularSol isOpen_univ convex_univ (Set.mem_univ 0)
      continuousOn_const (fun _ _ ↦ contDiffAt_const) (fun _ _ ↦ contDiffAt_const)
      (fun _ _ ↦ zero_lt_one) hα_pos
  have hden : ∀ x ∈ Ioo (-1 : ℝ) 1, 1 + ∫ t in (0 : ℝ)..x, ((α t) ^ 2)⁻¹ ≠ 0 := by
    intro x hx
    have hbound : ∀ t ∈ uIoc (0 : ℝ) x, ‖((α t) ^ 2)⁻¹‖ ≤ (1 : ℝ) := by
      intro t _
      rw [Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _)), inv_le_one_iff₀]
      right
      have h1 : 1 ≤ α t := hα t
      nlinarith
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    rw [Real.norm_eq_abs, one_mul, sub_zero] at hint
    have habs : |x| < 1 := abs_lt.mpr hx
    linarith [neg_le_abs (∫ t in (0 : ℝ)..x, ((α t) ^ 2)⁻¹),
      neg_abs_le (∫ t in (0 : ℝ)..x, ((α t) ^ 2)⁻¹)]
  have hg := isRiccatiSolOn_riccatiExplicitGeneralSol isOpen_Ioo (convex_Ioo (-1) 1)
    (by norm_num) continuousOn_const (fun _ _ ↦ contDiffAt_const) (fun _ _ ↦ contDiffAt_const)
    (fun _ _ ↦ zero_lt_one) (fun x _ ↦ hα_pos x (Set.mem_univ x)) hden
  exact ⟨hα, hp, hg⟩

end ExplicitSolutions

end Papers.arxiv_2502_20688
