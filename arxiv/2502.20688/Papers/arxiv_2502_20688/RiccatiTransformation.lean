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

public import PaperLib.Analysis.ODE.Riccati
public import Papers.arxiv_2502_20688.SecondOrderIntegratingFactor

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Riccati-to-Second-Order Transformation and Integrating-Factor General Solution

Formalizes the first part of Section 4 of Everardo Rivera-Oliva, "Solving the
Riccati Equation" (`arXiv:2502.20688v1`), connecting the scalar Riccati ODE
`y' = q₀ + q₁ y + q₂ y²` to a homogeneous second-order linear ODE and solving it via recursive
integrating factors under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
* The Riccati-to-second-order transformation `y = -u' / (q₂ u)` sending `u'' + p u' + q u = 0`
  with `p = -q₁ - q₂' / q₂` and `q = q₂ q₀` to the Riccati equation, together with the
  logarithmic form `p = -q₁ - (log q₂)'` when `0 < q₂` and the converse Cole–Hopf lift
  `u(x) = exp(-∫_{x₀}^x q₂(t) y(t) dt)` on an open interval `J` with `x₀ ∈ J`.
* The homogeneous integrating-factor general solution `u = C₂ (α / β) + C₁ (α / β) ∫_{x₀}^x α⁻²`,
  its logarithmic derivative, and the splitting `y = y_p + y_q` into a particular Riccati
  solution `y_p = β' / (q₂ β) - α' / (q₂ α)` and a Bernoulli quadrature term
  `y_q = -(q₂ α²)⁻¹ / (C + ∫_{x₀}^x α⁻²)`.
* Completeness: every solution of the Riccati equation on an open interval `J` equals either `y_p`
  or `y_p + y_q` for some constant `C : ℝ` (with nonvanishing quadrature denominator on `J`).

## Main declarations

* `Papers.arxiv_2502_20688.riccatiToSecondOrderP`,
  `Papers.arxiv_2502_20688.riccatiToSecondOrderQ`,
  `Papers.arxiv_2502_20688.riccatiFromSecondOrder`,
  `Papers.arxiv_2502_20688.isRiccatiSolOn_riccatiFromSecondOrder`,
  `Papers.arxiv_2502_20688.isRiccatiSolOn_riccatiFromSecondOrder_of_log`,
  `Papers.arxiv_2502_20688.isSecondOrderLinearSolOn_coleHopfLift_of_isRiccatiSolOn`.
* `Papers.arxiv_2502_20688.riccatiHomSecondOrderSol`,
  `Papers.arxiv_2502_20688.deriv_div_riccatiHomSecondOrderSol_eq`,
  `Papers.arxiv_2502_20688.riccatiParticularSol`,
  `Papers.arxiv_2502_20688.riccatiQuadratureSol`,
  `Papers.arxiv_2502_20688.riccatiGeneralSol`.
* `Papers.arxiv_2502_20688.isRiccatiSolOn_riccatiParticularSol`,
  `Papers.arxiv_2502_20688.isRiccatiSolOn_riccatiGeneralSol`,
  `Papers.arxiv_2502_20688.hasDerivWithinAt_riccatiQuadratureSol_bernoulli`,
  `Papers.arxiv_2502_20688.eqOn_particular_or_general_of_isRiccatiSolOn`,
  `Papers.arxiv_2502_20688.isRiccatiSolOn_iff_eqOn_particular_or_general`.

## Source correspondence

* `main.tex` (`arXiv:2502.20688v1`):
  Eqs. `(Riccati 1)`–`(Riccati 4)`, `(Riccati extra)`, and `(R0)`–`(R6)`.

## Formalization Notes

None for the results in this module (`(Riccati 1)`–`(Riccati extra)` and `(R0)`–`(R6)`).
-/

public section

namespace Papers.arxiv_2502_20688

open Filter MeasureTheory Set Topology
open scoped intervalIntegral

/-! ### 1. Local `C²` Calculus and Integral Helpers -/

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

private lemma contDiffAt_intervalIntegral_of_open_convex {n : ℕ} {J : Set ℝ} (hJo : IsOpen J)
    (hJc : Convex ℝ J) {x₀ x : ℝ} (hx₀ : x₀ ∈ J) (hx : x ∈ J) {g : ℝ → ℝ}
    (hg : ContinuousOn g J) (hgn : ContDiffAt ℝ n g x) :
    ContDiffAt ℝ (n + 1 : ℕ) (fun t ↦ ∫ s in x₀..t, g s) x := by
  refine contDiffAt_succ_of_hasDerivAt ?_ hgn
  filter_upwards [hJo.mem_nhds hx] with t ht
  exact hasDerivAt_intervalIntegral_of_open_convex hJo hJc hx₀ ht hg

end CalculusHelpers

/-! ### 2. Riccati-to-Second-Order Transformation and Cole–Hopf Lift -/

section RiccatiSecondOrder

/-- Second-order linear ODE damping coefficient `p(x) = -q₁(x) - q₂'(x) / q₂(x)` associated to
the Riccati equation `y' = q₀ + q₁ y + q₂ y²`. -/
noncomputable def riccatiToSecondOrderP (q₁ q₂ : ℝ → ℝ) (x : ℝ) : ℝ :=
  -q₁ x - deriv q₂ x / q₂ x

/-- Explicit defining formula for `riccatiToSecondOrderP`. -/
theorem riccatiToSecondOrderP_def (q₁ q₂ : ℝ → ℝ) :
    riccatiToSecondOrderP q₁ q₂ = fun x ↦ -q₁ x - deriv q₂ x / q₂ x := by
  rfl

/-- Pointwise evaluation of `riccatiToSecondOrderP`. -/
@[simp, grind =]
theorem riccatiToSecondOrderP_apply (q₁ q₂ : ℝ → ℝ) (x : ℝ) :
    riccatiToSecondOrderP q₁ q₂ x = -q₁ x - deriv q₂ x / q₂ x := by
  rfl

/-- Logarithmic expression `-q₁(x) - (log q₂)'(x)` for `riccatiToSecondOrderP` when `0 < q₂ x`
and `q₂` is differentiable at `x`. -/
theorem riccatiToSecondOrderP_eq_log {q₁ q₂ : ℝ → ℝ} {x : ℝ}
    (hq₂_pos : 0 < q₂ x) (hq₂_diff : DifferentiableAt ℝ q₂ x) :
    riccatiToSecondOrderP q₁ q₂ x = -q₁ x - deriv (fun t ↦ Real.log (q₂ t)) x := by
  have hd : HasDerivAt (fun t ↦ Real.log (q₂ t)) (deriv q₂ x / q₂ x) x := by
    refine ((Real.hasDerivAt_log hq₂_pos.ne').comp x hq₂_diff.hasDerivAt).congr_deriv ?_
    ring
  rw [riccatiToSecondOrderP_apply, hd.deriv]

/-- Second-order linear ODE potential coefficient `q(x) = q₂(x) * q₀(x)` associated to the
Riccati equation `y' = q₀ + q₁ y + q₂ y²`. -/
def riccatiToSecondOrderQ (q₀ q₂ : ℝ → ℝ) (x : ℝ) : ℝ :=
  q₂ x * q₀ x

/-- Explicit defining formula for `riccatiToSecondOrderQ`. -/
theorem riccatiToSecondOrderQ_def (q₀ q₂ : ℝ → ℝ) :
    riccatiToSecondOrderQ q₀ q₂ = fun x ↦ q₂ x * q₀ x := by
  rfl

/-- Pointwise evaluation of `riccatiToSecondOrderQ`. -/
@[simp, grind =]
theorem riccatiToSecondOrderQ_apply (q₀ q₂ : ℝ → ℝ) (x : ℝ) :
    riccatiToSecondOrderQ q₀ q₂ x = q₂ x * q₀ x := by
  rfl

/-- Inverse Cole–Hopf transformation `y(x) = -u'(x) / (q₂(x) u(x))` recovering a Riccati
trajectory from a nonvanishing solution `u` of the associated second-order linear ODE. -/
noncomputable def riccatiFromSecondOrder (q₂ u : ℝ → ℝ) (x : ℝ) : ℝ :=
  -deriv u x / (q₂ x * u x)

/-- Explicit defining formula for `riccatiFromSecondOrder`. -/
theorem riccatiFromSecondOrder_def (q₂ u : ℝ → ℝ) :
    riccatiFromSecondOrder q₂ u = fun x ↦ -deriv u x / (q₂ x * u x) := by
  rfl

/-- Pointwise evaluation of `riccatiFromSecondOrder`. -/
@[simp, grind =]
theorem riccatiFromSecondOrder_apply (q₂ u : ℝ → ℝ) (x : ℝ) :
    riccatiFromSecondOrder q₂ u x = -deriv u x / (q₂ x * u x) := by
  rfl

/-- **Forward Riccati transformation**: if `u` is a nonvanishing `C²` solution on `J ⊆ ℝ`
of `u'' + (-q₁ - q₂'/q₂) u' + (q₂ q₀) u = 0` with `q₂` `C¹` and nonvanishing on `J`, then
`y = -u' / (q₂ u)` solves `y' = q₀ + q₁ y + q₂ y²` on `J`. -/
theorem isRiccatiSolOn_riccatiFromSecondOrder {q₀ q₁ q₂ u : ℝ → ℝ} {J : Set ℝ}
    (hq₂_C1 : ∀ x ∈ J, ContDiffAt ℝ 1 q₂ x) (hq₂ : ∀ x ∈ J, q₂ x ≠ 0)
    (hu0 : ∀ x ∈ J, u x ≠ 0)
    (hu : ODE.IsSecondOrderLinearSolOn (fun _ ↦ 1)
      (riccatiToSecondOrderP q₁ q₂) (riccatiToSecondOrderQ q₀ q₂) 0 J u) :
    ODE.IsRiccatiSolOn q₀ q₁ q₂ (riccatiFromSecondOrder q₂ u) J := by
  rw [ODE.isRiccatiSolOn_iff]
  intro x hx
  have hq₂_d : HasDerivAt q₂ (deriv q₂ x) x := hasDerivAt_of_contDiffAt_one (hq₂_C1 x hx)
  have hu_d : HasDerivAt u (deriv u x) x := hasDerivAt_of_contDiffAt_two (hu.1 x hx)
  have hdu_d : HasDerivAt (deriv u) (iteratedDeriv 2 u x) x :=
    hasDerivAt_deriv_of_contDiffAt_two (hu.1 x hx)
  have hden : q₂ x * u x ≠ 0 := mul_ne_zero (hq₂ x hx) (hu0 x hx)
  have hy_d : HasDerivAt (fun t ↦ -deriv u t / (q₂ t * u t))
      ((-iteratedDeriv 2 u x * (q₂ x * u x) -
          (-deriv u x) * (deriv q₂ x * u x + q₂ x * deriv u x)) /
        (q₂ x * u x) ^ 2) x :=
    (hdu_d.neg).div (hq₂_d.fun_mul hu_d) hden
  rw [← riccatiFromSecondOrder_def] at hy_d
  refine hy_d.hasDerivWithinAt.congr_deriv ?_
  have hode := hu.2 x hx
  simp only [ODE.secondOrderLinearOp_apply, one_mul, Pi.zero_apply, riccatiToSecondOrderP_apply,
    riccatiToSecondOrderQ_apply] at hode
  simp only [riccatiFromSecondOrder_apply]
  have hq₂x : q₂ x ≠ 0 := hq₂ x hx
  have hux : u x ≠ 0 := hu0 x hx
  have hode_mul : q₂ x * iteratedDeriv 2 u x + (-q₁ x * q₂ x - deriv q₂ x) * deriv u x +
      q₂ x ^ 2 * q₀ x * u x = 0 := by
    field_simp [hq₂x] at hode
    linear_combination hode
  field_simp [hq₂x, hux]
  linear_combination -u x * hode_mul

/-- Equivalence between the logarithmic coefficient form `-(q₁ + (log q₂)')` and
`riccatiToSecondOrderP q₁ q₂` when `0 < q₂` and `q₂` is differentiable on `J`. -/
theorem isSecondOrderLinearSolOn_riccati_log_iff {q₀ q₁ q₂ u : ℝ → ℝ} {J : Set ℝ}
    (hq₂_pos : ∀ x ∈ J, 0 < q₂ x) (hq₂_diff : ∀ x ∈ J, DifferentiableAt ℝ q₂ x) :
    ODE.IsSecondOrderLinearSolOn (fun _ ↦ 1)
        (fun x ↦ -(q₁ x + deriv (fun t ↦ Real.log (q₂ t)) x))
        (fun x ↦ q₂ x * q₀ x) 0 J u ↔
      ODE.IsSecondOrderLinearSolOn (fun _ ↦ 1)
        (riccatiToSecondOrderP q₁ q₂) (riccatiToSecondOrderQ q₀ q₂) 0 J u := by
  have heq : ∀ x ∈ J, -(q₁ x + deriv (fun t ↦ Real.log (q₂ t)) x) =
      riccatiToSecondOrderP q₁ q₂ x := by
    intro x hx
    rw [riccatiToSecondOrderP_eq_log (hq₂_pos x hx) (hq₂_diff x hx)]
    ring
  simp only [ODE.isSecondOrderLinearSolOn_iff, ODE.secondOrderLinearOp_apply,
    riccatiToSecondOrderQ_apply]
  constructor <;> rintro ⟨hC2, hode⟩ <;> refine ⟨hC2, fun x hx ↦ ?_⟩
  · rw [← heq x hx]
    exact hode x hx
  · rw [heq x hx]
    exact hode x hx

/-- Logarithmic-coefficient form of `isRiccatiSolOn_riccatiFromSecondOrder` on the locus where
`0 < q₂`. -/
theorem isRiccatiSolOn_riccatiFromSecondOrder_of_log {q₀ q₁ q₂ u : ℝ → ℝ} {J : Set ℝ}
    (hq₂_C1 : ∀ x ∈ J, ContDiffAt ℝ 1 q₂ x)
    (hq₂_pos : ∀ x ∈ J, 0 < q₂ x) (hu0 : ∀ x ∈ J, u x ≠ 0)
    (hu : ODE.IsSecondOrderLinearSolOn (fun _ ↦ 1)
      (fun x ↦ -(q₁ x + deriv (fun t ↦ Real.log (q₂ t)) x))
      (fun x ↦ q₂ x * q₀ x) 0 J u) :
    ODE.IsRiccatiSolOn q₀ q₁ q₂ (riccatiFromSecondOrder q₂ u) J :=
  isRiccatiSolOn_riccatiFromSecondOrder hq₂_C1 (fun x hx ↦ (hq₂_pos x hx).ne') hu0
    ((isSecondOrderLinearSolOn_riccati_log_iff hq₂_pos
      (fun x hx ↦ (hq₂_C1 x hx).differentiableAt (by decide))).mp hu)

/-- **Converse Cole–Hopf lift**: every Riccati solution `y` on an open convex interval `J` with
basepoint `x₀ ∈ J` (where `q₀, q₁` are continuous and `q₂` is `C¹` and nonvanishing) lifts via
`u(x) = exp(-∫_{x₀}^x q₂(t) y(t) dt)` to a strictly positive `C²` solution of the associated
second-order linear ODE satisfying `-u' / (q₂ u) = y` on `J`. -/
theorem isSecondOrderLinearSolOn_coleHopfLift_of_isRiccatiSolOn {q₀ q₁ q₂ y : ℝ → ℝ} {J : Set ℝ}
    {x₀ : ℝ} (hJo : IsOpen J) (hJc : Convex ℝ J) (hx₀ : x₀ ∈ J)
    (hq₀ : ContinuousOn q₀ J) (hq₁ : ContinuousOn q₁ J)
    (hq₂_C1 : ∀ x ∈ J, ContDiffAt ℝ 1 q₂ x) (hq₂ : ∀ x ∈ J, q₂ x ≠ 0)
    (hy : ODE.IsRiccatiSolOn q₀ q₁ q₂ y J) :
    let u : ℝ → ℝ := fun x ↦ Real.exp (-∫ t in x₀..x, q₂ t * y t)
    (∀ x ∈ J, 0 < u x) ∧
      Set.EqOn (riccatiFromSecondOrder q₂ u) y J ∧
      ODE.IsSecondOrderLinearSolOn (fun _ ↦ 1)
        (riccatiToSecondOrderP q₁ q₂) (riccatiToSecondOrderQ q₀ q₂) 0 J u := by
  intro u
  have hy_cont : ContinuousOn y J := hy.continuousOn
  have hq₂_cont : ContinuousOn q₂ J := fun t ht ↦ (hq₂_C1 t ht).continuousAt.continuousWithinAt
  have hqy_cont : ContinuousOn (fun t ↦ q₂ t * y t) J := hq₂_cont.mul hy_cont
  have hu_pos : ∀ x ∈ J, 0 < u x := fun _ _ ↦ Real.exp_pos _
  have hu_deriv : ∀ x ∈ J, HasDerivAt u (-(q₂ x * y x * u x)) x := by
    intro x hx
    have hint := hasDerivAt_intervalIntegral_of_open_convex hJo hJc hx₀ hx hqy_cont
    exact hint.fun_neg.exp.congr_deriv (by ring)
  have hu_eq : Set.EqOn (riccatiFromSecondOrder q₂ u) y J := by
    intro x hx
    have hdx : deriv u x = -(q₂ x * y x * u x) := (hu_deriv x hx).deriv
    simp only [riccatiFromSecondOrder_apply, hdx]
    have hq₂x : q₂ x ≠ 0 := hq₂ x hx
    have hux : u x ≠ 0 := (hu_pos x hx).ne'
    field_simp [hq₂x, hux]
  have hy_deriv : ∀ x ∈ J, HasDerivAt y (q₀ x + q₁ x * y x + q₂ x * y x ^ 2) x :=
    fun x hx ↦ ((ODE.isRiccatiSolOn_iff.mp hy) x hx).hasDerivAt (hJo.mem_nhds hx)
  have hy_C1 : ∀ x ∈ J, ContDiffAt ℝ 1 y x := by
    intro x hx
    have hrhs_cont : ContinuousOn (fun t ↦ q₀ t + q₁ t * y t + q₂ t * y t ^ 2) J :=
      (hq₀.add (hq₁.mul hy_cont)).add (hq₂_cont.mul (hy_cont.pow 2))
    refine contDiffAt_succ_of_hasDerivAt
      (eventually_of_mem (hJo.mem_nhds hx) fun t ht ↦ hy_deriv t ht)
      (contDiffAt_zero.mpr ⟨J, hJo.mem_nhds hx, hrhs_cont⟩)
  have hu_C1 : ∀ x ∈ J, ContDiffAt ℝ 1 u x := by
    intro x hx
    have hI_C1 : ContDiffAt ℝ 1 (fun s ↦ ∫ t in x₀..s, q₂ t * y t) x :=
      contDiffAt_intervalIntegral_of_open_convex hJo hJc hx₀ hx hqy_cont
        (contDiffAt_zero.mpr ⟨J, hJo.mem_nhds hx, hqy_cont⟩)
    exact hI_C1.neg.exp
  have hu_C2 : ∀ x ∈ J, ContDiffAt ℝ 2 u x := by
    intro x hx
    have hv'_C1 : ContDiffAt ℝ 1 (fun t ↦ -(q₂ t * y t * u t)) x :=
      (((hq₂_C1 x hx).mul (hy_C1 x hx)).mul (hu_C1 x hx)).neg
    exact contDiffAt_succ_of_hasDerivAt
      (eventually_of_mem (hJo.mem_nhds hx) fun t ht ↦ hu_deriv t ht) hv'_C1
  refine ⟨hu_pos, hu_eq, hu_C2, fun x hx ↦ ?_⟩
  have hdev : deriv u =ᶠ[𝓝 x] fun t ↦ -(q₂ t * y t * u t) := by
    filter_upwards [hJo.mem_nhds hx] with t ht
    exact (hu_deriv t ht).deriv
  have hq₂_d := hasDerivAt_of_contDiffAt_one (hq₂_C1 x hx)
  have hdv : HasDerivAt (fun t ↦ -(q₂ t * y t * u t))
      (-(deriv q₂ x * y x * u x +
        q₂ x * (q₀ x + q₁ x * y x + q₂ x * y x ^ 2) * u x +
        q₂ x * y x * (-(q₂ x * y x * u x)))) x :=
    (((hq₂_d.fun_mul (hy_deriv x hx)).fun_mul (hu_deriv x hx)).fun_neg).congr_deriv (by ring)
  have hd2 : iteratedDeriv 2 u x =
      -(deriv q₂ x * y x * u x + q₂ x * (q₀ x + q₁ x * y x + q₂ x * y x ^ 2) * u x +
        q₂ x * y x * (-(q₂ x * y x * u x))) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hdev.deriv_eq, hdv.deriv]
  simp only [ODE.secondOrderLinearOp_apply, one_mul, Pi.zero_apply, riccatiToSecondOrderP_apply,
    riccatiToSecondOrderQ_apply]
  rw [hd2, (hu_deriv x hx).deriv]
  have hq₂x : q₂ x ≠ 0 := hq₂ x hx
  field_simp [hq₂x]
  ring

/-- Logarithmic-coefficient corollary of `isSecondOrderLinearSolOn_coleHopfLift_of_isRiccatiSolOn`
on the locus where `0 < q₂`. -/
theorem isSecondOrderLinearSolOn_coleHopfLift_of_isRiccatiSolOn_log {q₀ q₁ q₂ y : ℝ → ℝ}
    {J : Set ℝ} {x₀ : ℝ} (hJo : IsOpen J) (hJc : Convex ℝ J) (hx₀ : x₀ ∈ J)
    (hq₀ : ContinuousOn q₀ J) (hq₁ : ContinuousOn q₁ J)
    (hq₂_C1 : ∀ x ∈ J, ContDiffAt ℝ 1 q₂ x) (hq₂_pos : ∀ x ∈ J, 0 < q₂ x)
    (hy : ODE.IsRiccatiSolOn q₀ q₁ q₂ y J) :
    let u : ℝ → ℝ := fun x ↦ Real.exp (-∫ t in x₀..x, q₂ t * y t)
    (∀ x ∈ J, 0 < u x) ∧
      Set.EqOn (riccatiFromSecondOrder q₂ u) y J ∧
      ODE.IsSecondOrderLinearSolOn (fun _ ↦ 1)
        (fun x ↦ -(q₁ x + deriv (fun t ↦ Real.log (q₂ t)) x))
        (fun x ↦ q₂ x * q₀ x) 0 J u := by
  intro u
  have hmain := isSecondOrderLinearSolOn_coleHopfLift_of_isRiccatiSolOn hJo hJc hx₀ hq₀ hq₁
    hq₂_C1 (fun x hx ↦ (hq₂_pos x hx).ne') hy
  refine ⟨hmain.1, hmain.2.1, ?_⟩
  exact (isSecondOrderLinearSolOn_riccati_log_iff hq₂_pos
    (fun x hx ↦ (hq₂_C1 x hx).differentiableAt (by decide))).mpr hmain.2.2

end RiccatiSecondOrder

/-! ### 3. Integrating-Factor General Solution, Bernoulli Splitting, and Completeness -/

section RiccatiGeneralSolution

/-- Homogeneous second-order general solution `secondOrderGeneralSol α β 0 x₀ C₁ C₂` in terms of
an integrating-factor pair `(α, β)`. -/
noncomputable def riccatiHomSecondOrderSol (α β : ℝ → ℝ) (x₀ C₁ C₂ x : ℝ) : ℝ :=
  secondOrderGeneralSol α β 0 x₀ C₁ C₂ x

/-- Explicit defining formula for `riccatiHomSecondOrderSol`. -/
theorem riccatiHomSecondOrderSol_def (α β : ℝ → ℝ) (x₀ C₁ C₂ : ℝ) :
    riccatiHomSecondOrderSol α β x₀ C₁ C₂ = secondOrderGeneralSol α β 0 x₀ C₁ C₂ := by
  rfl

/-- Pointwise evaluation of `riccatiHomSecondOrderSol`. -/
@[simp, grind =]
theorem riccatiHomSecondOrderSol_apply (α β : ℝ → ℝ) (x₀ C₁ C₂ x : ℝ) :
    riccatiHomSecondOrderSol α β x₀ C₁ C₂ x = secondOrderGeneralSol α β 0 x₀ C₁ C₂ x := by
  rfl

/-- Simplified homogeneous general solution formula
`C₂ * (α x / β x) + C₁ * (α x / β x) * ∫ t in x₀..x, ((α t) ^ 2)⁻¹`. -/
theorem riccatiHomSecondOrderSol_eq (α β : ℝ → ℝ) (x₀ C₁ C₂ x : ℝ) :
    riccatiHomSecondOrderSol α β x₀ C₁ C₂ x =
      C₂ * (α x / β x) + C₁ * (α x / β x) * ∫ t in x₀..x, ((α t) ^ 2)⁻¹ := by
  simp [riccatiHomSecondOrderSol_apply, secondOrderGeneralSol_apply]

/-- Evaluation of `riccatiHomSecondOrderSol` at the basepoint `x₀`. -/
theorem riccatiHomSecondOrderSol_init (α β : ℝ → ℝ) (x₀ C₁ C₂ : ℝ) :
    riccatiHomSecondOrderSol α β x₀ C₁ C₂ x₀ = C₂ * (α x₀ / β x₀) := by
  simp

/-- Logarithmic expansion of `riccatiHomSecondOrderSol` when `α x`, `β x`, and
`C₂ + C₁ * ∫ t in x₀..x, ((α t) ^ 2)⁻¹` are strictly positive. -/
theorem log_riccatiHomSecondOrderSol_eq {α β : ℝ → ℝ} {x₀ C₁ C₂ x : ℝ}
    (hα_pos : 0 < α x) (hβ_pos : 0 < β x)
    (hden_pos : 0 < C₂ + C₁ * ∫ t in x₀..x, ((α t) ^ 2)⁻¹) :
    Real.log (riccatiHomSecondOrderSol α β x₀ C₁ C₂ x) =
      Real.log (α x) - Real.log (β x) +
        Real.log (C₂ + C₁ * ∫ t in x₀..x, ((α t) ^ 2)⁻¹) := by
  have heq : riccatiHomSecondOrderSol α β x₀ C₁ C₂ x =
      (α x / β x) * (C₂ + C₁ * ∫ t in x₀..x, ((α t) ^ 2)⁻¹) := by
    rw [riccatiHomSecondOrderSol_eq]
    ring
  rw [heq, Real.log_mul (div_pos hα_pos hβ_pos).ne' hden_pos.ne',
    Real.log_div hα_pos.ne' hβ_pos.ne']

private lemma hasDerivAt_riccatiHomSecondOrderSol {α β : ℝ → ℝ} {J : Set ℝ}
    {x₀ : ℝ} (C₁ C₂ : ℝ) {x : ℝ} (hJo : IsOpen J) (hJc : Convex ℝ J) (hx₀ : x₀ ∈ J) (hx : x ∈ J)
    (hα_cont : ContinuousOn α J) (hα_diff : DifferentiableAt ℝ α x)
    (hβ_diff : DifferentiableAt ℝ β x) (hα0 : ∀ t ∈ J, α t ≠ 0) (hβ0 : β x ≠ 0) :
    HasDerivAt (riccatiHomSecondOrderSol α β x₀ C₁ C₂)
      ((deriv α x * β x - α x * deriv β x) / β x ^ 2 *
          (C₂ + C₁ * ∫ t in x₀..x, ((α t) ^ 2)⁻¹) +
        (α x / β x) * (C₁ * ((α x) ^ 2)⁻¹)) x := by
  have hinv_cont : ContinuousOn (fun t ↦ ((α t) ^ 2)⁻¹) J :=
    (hα_cont.pow 2).inv₀ fun t ht ↦ pow_ne_zero 2 (hα0 t ht)
  have hint := hasDerivAt_intervalIntegral_of_open_convex hJo hJc hx₀ hx hinv_cont
  have hfac : HasDerivAt (fun t ↦ C₂ + C₁ * ∫ s in x₀..t, ((α s) ^ 2)⁻¹)
      (C₁ * ((α x) ^ 2)⁻¹) x :=
    (hint.const_mul C₁).const_add C₂
  have hdiv : HasDerivAt (fun t ↦ α t / β t)
      ((deriv α x * β x - α x * deriv β x) / β x ^ 2) x :=
    hα_diff.hasDerivAt.div hβ_diff.hasDerivAt hβ0
  have hfun : riccatiHomSecondOrderSol α β x₀ C₁ C₂ =
      fun t ↦ (α t / β t) * (C₂ + C₁ * ∫ s in x₀..t, ((α s) ^ 2)⁻¹) := by
    ext t
    rw [riccatiHomSecondOrderSol_eq]
    ring
  rw [hfun]
  exact hdiv.fun_mul hfac

/-- Logarithmic derivative `u'(x) / u(x)` of `u = riccatiHomSecondOrderSol α β x₀ C₁ C₂` when
`C₁ ≠ 0` and `C₂ / C₁ + ∫ t in x₀..x, ((α t) ^ 2)⁻¹ ≠ 0`. -/
theorem deriv_div_riccatiHomSecondOrderSol_eq {α β : ℝ → ℝ} {J : Set ℝ} {x₀ C₁ C₂ x : ℝ}
    (hJo : IsOpen J) (hJc : Convex ℝ J) (hx₀ : x₀ ∈ J) (hx : x ∈ J)
    (hα_cont : ContinuousOn α J) (hα_diff : DifferentiableAt ℝ α x)
    (hβ_diff : DifferentiableAt ℝ β x) (hα0 : ∀ t ∈ J, α t ≠ 0) (hβ0 : β x ≠ 0)
    (hC₁ : C₁ ≠ 0) (hden : C₂ / C₁ + ∫ t in x₀..x, ((α t) ^ 2)⁻¹ ≠ 0) :
    let u := riccatiHomSecondOrderSol α β x₀ C₁ C₂
    deriv u x / u x =
      deriv α x / α x - deriv β x / β x +
        ((α x) ^ 2)⁻¹ / (C₂ / C₁ + ∫ t in x₀..x, ((α t) ^ 2)⁻¹) := by
  intro u
  have hd := hasDerivAt_riccatiHomSecondOrderSol C₁ C₂ hJo hJc hx₀ hx hα_cont hα_diff hβ_diff
    hα0 hβ0
  set I : ℝ := ∫ t in x₀..x, ((α t) ^ 2)⁻¹
  have heq : u x = (α x / β x) * (C₂ + C₁ * I) := by
    simp only [u, riccatiHomSecondOrderSol_eq, I]
    ring
  have hderiv : deriv u x =
      (deriv α x * β x - α x * deriv β x) / β x ^ 2 * (C₂ + C₁ * I) +
        (α x / β x) * (C₁ * ((α x) ^ 2)⁻¹) := hd.deriv
  have hαx : α x ≠ 0 := hα0 x hx
  have hden' : C₂ + C₁ * I ≠ 0 := by
    have hmul : C₂ + C₁ * I = C₁ * (C₂ / C₁ + I) := by field_simp [hC₁]
    rw [hmul]
    exact mul_ne_zero hC₁ hden
  rw [hderiv, heq]
  field_simp [hαx, hβ0, hC₁, hden, hden']

/-- Derivative of `log ∘ riccatiHomSecondOrderSol α β x₀ C₁ C₂` when `C₁ ≠ 0` and
`0 < riccatiHomSecondOrderSol α β x₀ C₁ C₂ x`. -/
theorem deriv_log_riccatiHomSecondOrderSol_eq {α β : ℝ → ℝ} {J : Set ℝ} {x₀ C₁ C₂ x : ℝ}
    (hJo : IsOpen J) (hJc : Convex ℝ J) (hx₀ : x₀ ∈ J) (hx : x ∈ J)
    (hα_cont : ContinuousOn α J) (hα_diff : DifferentiableAt ℝ α x)
    (hβ_diff : DifferentiableAt ℝ β x) (hα0 : ∀ t ∈ J, α t ≠ 0) (hβ0 : β x ≠ 0)
    (hC₁ : C₁ ≠ 0) (hu_pos : 0 < riccatiHomSecondOrderSol α β x₀ C₁ C₂ x) :
    let u := riccatiHomSecondOrderSol α β x₀ C₁ C₂
    deriv (fun t ↦ Real.log (u t)) x =
      deriv α x / α x - deriv β x / β x +
        ((α x) ^ 2)⁻¹ / (C₂ / C₁ + ∫ t in x₀..x, ((α t) ^ 2)⁻¹) := by
  intro u
  have hd := hasDerivAt_riccatiHomSecondOrderSol C₁ C₂ hJo hJc hx₀ hx hα_cont hα_diff hβ_diff
    hα0 hβ0
  have hden : C₂ / C₁ + ∫ t in x₀..x, ((α t) ^ 2)⁻¹ ≠ 0 := by
    intro hz
    have hu0 : u x = 0 := by
      have heq : u x = (α x / β x) * (C₁ * (C₂ / C₁ + ∫ t in x₀..x, ((α t) ^ 2)⁻¹)) := by
        simp only [u, riccatiHomSecondOrderSol_eq]
        field_simp [hC₁]
      rw [heq, hz, mul_zero, mul_zero]
    exact hu_pos.ne' hu0
  have hlog : HasDerivAt (fun t ↦ Real.log (u t)) (deriv u x / u x) x := by
    refine ((Real.hasDerivAt_log hu_pos.ne').comp x hd).congr_deriv ?_
    rw [hd.deriv]
    ring
  rw [hlog.deriv]
  exact deriv_div_riccatiHomSecondOrderSol_eq hJo hJc hx₀ hx hα_cont hα_diff hβ_diff hα0 hβ0
    hC₁ hden

/-- Logarithmic derivative of `riccatiHomSecondOrderSol α β x₀ 0 C₂` when `C₁ = 0` and
`C₂ ≠ 0`. -/
theorem deriv_div_riccatiHomSecondOrderSol_zero_eq {α β : ℝ → ℝ} {x₀ C₂ x : ℝ}
    (hα_diff : DifferentiableAt ℝ α x) (hβ_diff : DifferentiableAt ℝ β x)
    (hα0 : α x ≠ 0) (hβ0 : β x ≠ 0) (hC₂ : C₂ ≠ 0) :
    let u := riccatiHomSecondOrderSol α β x₀ 0 C₂
    deriv u x / u x = deriv α x / α x - deriv β x / β x := by
  intro u
  have hfun : u = fun t ↦ C₂ * (α t / β t) := by
    ext t
    simp [u]
  have hd : HasDerivAt u (C₂ * ((deriv α x * β x - α x * deriv β x) / β x ^ 2)) x := by
    rw [hfun]
    exact (hα_diff.hasDerivAt.div hβ_diff.hasDerivAt hβ0).const_mul C₂
  have hux : u x = C₂ * (α x / β x) := by
    rw [hfun]
  rw [hd.deriv, hux]
  field_simp [hα0, hβ0, hC₂]

/-- Particular Riccati solution `y_p(x) = β'(x) / (q₂(x) β(x)) - α'(x) / (q₂(x) α(x))` induced
by an integrating-factor pair `(α, β)`. -/
noncomputable def riccatiParticularSol (α β q₂ : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv β x / (q₂ x * β x) - deriv α x / (q₂ x * α x)

/-- Explicit defining formula for `riccatiParticularSol`. -/
theorem riccatiParticularSol_def (α β q₂ : ℝ → ℝ) :
    riccatiParticularSol α β q₂ =
      fun x ↦ deriv β x / (q₂ x * β x) - deriv α x / (q₂ x * α x) := by
  rfl

/-- Pointwise evaluation of `riccatiParticularSol`. -/
@[simp, grind =]
theorem riccatiParticularSol_apply (α β q₂ : ℝ → ℝ) (x : ℝ) :
    riccatiParticularSol α β q₂ x =
      deriv β x / (q₂ x * β x) - deriv α x / (q₂ x * α x) := by
  rfl

/-- Bernoulli quadrature term `y_q(x) = -(1 / (q₂(x) α(x)²)) / (C + ∫_{x₀}^x α⁻²)` in the
general Riccati solution formula. -/
noncomputable def riccatiQuadratureSol (α q₂ : ℝ → ℝ) (x₀ C x : ℝ) : ℝ :=
  -(1 / (q₂ x * (α x) ^ 2)) / (C + ∫ t in x₀..x, ((α t) ^ 2)⁻¹)

/-- Explicit defining formula for `riccatiQuadratureSol`. -/
theorem riccatiQuadratureSol_def (α q₂ : ℝ → ℝ) (x₀ C : ℝ) :
    riccatiQuadratureSol α q₂ x₀ C =
      fun x ↦ -(1 / (q₂ x * (α x) ^ 2)) / (C + ∫ t in x₀..x, ((α t) ^ 2)⁻¹) := by
  rfl

/-- Pointwise evaluation of `riccatiQuadratureSol`. -/
@[simp, grind =]
theorem riccatiQuadratureSol_apply (α q₂ : ℝ → ℝ) (x₀ C x : ℝ) :
    riccatiQuadratureSol α q₂ x₀ C x =
      -(1 / (q₂ x * (α x) ^ 2)) / (C + ∫ t in x₀..x, ((α t) ^ 2)⁻¹) := by
  rfl

/-- General Riccati solution formula `y(x) = y_p(x) + y_q(x)` in terms of an integrating-factor
pair `(α, β)` and integration constant `C`. -/
noncomputable def riccatiGeneralSol (α β q₂ : ℝ → ℝ) (x₀ C x : ℝ) : ℝ :=
  riccatiParticularSol α β q₂ x + riccatiQuadratureSol α q₂ x₀ C x

/-- Explicit defining formula for `riccatiGeneralSol`. -/
theorem riccatiGeneralSol_def (α β q₂ : ℝ → ℝ) (x₀ C : ℝ) :
    riccatiGeneralSol α β q₂ x₀ C =
      fun x ↦ riccatiParticularSol α β q₂ x + riccatiQuadratureSol α q₂ x₀ C x := by
  rfl

/-- Pointwise evaluation of `riccatiGeneralSol`. -/
@[simp, grind =]
theorem riccatiGeneralSol_apply (α β q₂ : ℝ → ℝ) (x₀ C x : ℝ) :
    riccatiGeneralSol α β q₂ x₀ C x =
      riccatiParticularSol α β q₂ x + riccatiQuadratureSol α q₂ x₀ C x := by
  rfl

/-- Identification of `riccatiParticularSol α β q₂ x` with the inverse Cole–Hopf transform of
`riccatiHomSecondOrderSol α β x₀ 0 C₂` when `C₂ ≠ 0`. -/
theorem riccatiParticularSol_eq_riccatiFromSecondOrder {α β q₂ : ℝ → ℝ} {x₀ C₂ x : ℝ}
    (hα_diff : DifferentiableAt ℝ α x) (hβ_diff : DifferentiableAt ℝ β x)
    (hα0 : α x ≠ 0) (hβ0 : β x ≠ 0) (hq₂ : q₂ x ≠ 0) (hC₂ : C₂ ≠ 0) :
    riccatiParticularSol α β q₂ x =
      riccatiFromSecondOrder q₂ (riccatiHomSecondOrderSol α β x₀ 0 C₂) x := by
  set u := riccatiHomSecondOrderSol α β x₀ 0 C₂
  have hdiv := deriv_div_riccatiHomSecondOrderSol_zero_eq (x₀ := x₀) hα_diff hβ_diff hα0 hβ0 hC₂
  have hux : u x ≠ 0 := by
    simp only [u, riccatiHomSecondOrderSol_eq, zero_mul, add_zero]
    exact mul_ne_zero hC₂ (div_ne_zero hα0 hβ0)
  rw [riccatiFromSecondOrder_apply, show -deriv u x / (q₂ x * u x) =
      -(deriv u x / u x) / q₂ x from by field_simp [hq₂, hux], hdiv]
  simp only [riccatiParticularSol_apply]
  field_simp [hq₂, hα0, hβ0]
  ring

/-- Identification of `riccatiParticularSol α β q₂ x` with
`riccatiFromSecondOrder q₂ (α / β) x`. -/
theorem riccatiParticularSol_eq_riccatiFromSecondOrder_div {α β q₂ : ℝ → ℝ} {x : ℝ}
    (hα_diff : DifferentiableAt ℝ α x) (hβ_diff : DifferentiableAt ℝ β x)
    (hα0 : α x ≠ 0) (hβ0 : β x ≠ 0) (hq₂ : q₂ x ≠ 0) :
    riccatiParticularSol α β q₂ x = riccatiFromSecondOrder q₂ (fun t ↦ α t / β t) x := by
  have hd : HasDerivAt (fun t ↦ α t / β t)
      ((deriv α x * β x - α x * deriv β x) / β x ^ 2) x :=
    hα_diff.hasDerivAt.div hβ_diff.hasDerivAt hβ0
  rw [riccatiFromSecondOrder_apply, hd.deriv, riccatiParticularSol_apply]
  field_simp [hq₂, hα0, hβ0]
  ring

/-- Identification of `riccatiGeneralSol α β q₂ x₀ (C₂ / C₁) x` with the inverse Cole–Hopf
transform of `riccatiHomSecondOrderSol α β x₀ C₁ C₂` when `C₁ ≠ 0`. -/
theorem riccatiGeneralSol_eq_riccatiFromSecondOrder {α β q₂ : ℝ → ℝ} {J : Set ℝ}
    {x₀ C₁ C₂ x : ℝ} (hJo : IsOpen J) (hJc : Convex ℝ J) (hx₀ : x₀ ∈ J) (hx : x ∈ J)
    (hα_cont : ContinuousOn α J) (hα_diff : DifferentiableAt ℝ α x)
    (hβ_diff : DifferentiableAt ℝ β x) (hα0 : ∀ t ∈ J, α t ≠ 0) (hβ0 : β x ≠ 0)
    (hq₂ : q₂ x ≠ 0) (hC₁ : C₁ ≠ 0) (hden : C₂ / C₁ + ∫ t in x₀..x, ((α t) ^ 2)⁻¹ ≠ 0) :
    riccatiGeneralSol α β q₂ x₀ (C₂ / C₁) x =
      riccatiFromSecondOrder q₂ (riccatiHomSecondOrderSol α β x₀ C₁ C₂) x := by
  set u := riccatiHomSecondOrderSol α β x₀ C₁ C₂
  have hdiv := deriv_div_riccatiHomSecondOrderSol_eq hJo hJc hx₀ hx hα_cont hα_diff hβ_diff
    hα0 hβ0 hC₁ hden
  have hux : u x ≠ 0 := by
    have heq : u x = (α x / β x) * (C₁ * (C₂ / C₁ + ∫ t in x₀..x, ((α t) ^ 2)⁻¹)) := by
      simp only [u, riccatiHomSecondOrderSol_eq]
      field_simp [hC₁]
    rw [heq]
    exact mul_ne_zero (div_ne_zero (hα0 x hx) hβ0) (mul_ne_zero hC₁ hden)
  rw [riccatiFromSecondOrder_apply, show -deriv u x / (q₂ x * u x) =
      -(deriv u x / u x) / q₂ x from by field_simp [hq₂, hux], hdiv]
  simp only [riccatiGeneralSol_apply, riccatiParticularSol_apply, riccatiQuadratureSol_apply]
  have hαx : α x ≠ 0 := hα0 x hx
  field_simp [hq₂, hαx, hβ0, hden]
  ring

/-- Specialization of `riccatiGeneralSol_eq_riccatiFromSecondOrder` at `C₁ = 1, C₂ = C`. -/
theorem riccatiGeneralSol_eq_riccatiFromSecondOrder_one {α β q₂ : ℝ → ℝ} {J : Set ℝ}
    {x₀ C x : ℝ} (hJo : IsOpen J) (hJc : Convex ℝ J) (hx₀ : x₀ ∈ J) (hx : x ∈ J)
    (hα_cont : ContinuousOn α J) (hα_diff : DifferentiableAt ℝ α x)
    (hβ_diff : DifferentiableAt ℝ β x) (hα0 : ∀ t ∈ J, α t ≠ 0) (hβ0 : β x ≠ 0)
    (hq₂ : q₂ x ≠ 0) (hden : C + ∫ t in x₀..x, ((α t) ^ 2)⁻¹ ≠ 0) :
    riccatiGeneralSol α β q₂ x₀ C x =
      riccatiFromSecondOrder q₂ (riccatiHomSecondOrderSol α β x₀ 1 C) x := by
  simpa only [div_one] using riccatiGeneralSol_eq_riccatiFromSecondOrder hJo hJc hx₀ hx
    hα_cont hα_diff hβ_diff hα0 hβ0 hq₂ one_ne_zero (by simpa only [div_one] using hden)

private lemma isSecondOrderLinearSolOn_div_of_pair {p q α β : ℝ → ℝ} {J : Set ℝ}
    (hJo : IsOpen J) (hpair : IsRecursiveIntegratingPairOn p q α β J)
    (hα : ∀ x ∈ J, α x ≠ 0) (hβ : ∀ x ∈ J, β x ≠ 0) :
    ODE.IsSecondOrderLinearSolOn (fun _ ↦ 1) p q 0 J (fun t ↦ α t / β t) := by
  have hpair' := isRecursiveIntegratingPairOn_iff.mp hpair
  set u : ℝ → ℝ := fun t ↦ α t / β t
  have hu_C2 : ∀ x ∈ J, ContDiffAt ℝ 2 u x :=
    fun x hx ↦ (hpair'.1 x hx).1.div (hpair'.1 x hx).2 (hβ x hx)
  refine ⟨hu_C2, fun x hx ↦ ?_⟩
  have hfi_eq : ∀ t ∈ J, integratingFirstIntegral α β u t = 0 := by
    intro t ht
    have ht_ev : (fun s ↦ u s * (β s / α s)) =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) := by
      filter_upwards [hJo.mem_nhds ht] with s hs
      have hαs : α s ≠ 0 := hα s hs
      have hβs : β s ≠ 0 := hβ s hs
      simp only [u]
      field_simp [hαs, hβs]
    have h1 := hasDerivAt_mul_div_integratingFactor (hpair'.1 t ht).1 (hpair'.1 t ht).2
      (hasDerivAt_of_contDiffAt_two (hu_C2 t ht)) (hα t ht)
    have h2 := (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq ht_ev
    have hdiv0 := h1.unique h2
    exact (div_eq_zero_iff.mp hdiv0).resolve_right (pow_ne_zero 2 (hα t ht))
  have hfi_ev : integratingFirstIntegral α β u =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
    eventually_of_mem (hJo.mem_nhds hx) hfi_eq
  have hfi_d : HasDerivAt (integratingFirstIntegral α β u) 0 x :=
    (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hfi_ev
  have hpair_d := hasDerivAt_integratingFirstIntegral_of_pair hx hpair (hu_C2 x hx)
  have hmul0 := hpair_d.unique hfi_d
  have hαβ : α x * β x ≠ 0 := mul_ne_zero (hα x hx) (hβ x hx)
  exact mul_left_cancel₀ hαβ (by simpa only [Pi.zero_apply, mul_zero] using hmul0)

/-- **Particular solution theorem**: for any recursive integrating-factor pair `(α, β)` with
`α, β` nonvanishing on an open set `J` (and `q₂` `C¹` and nonvanishing on `J`),
`riccatiParticularSol α β q₂` solves the Riccati equation `y' = q₀ + q₁ y + q₂ y²` on `J`. -/
theorem isRiccatiSolOn_riccatiParticularSol {q₀ q₁ q₂ α β : ℝ → ℝ} {J : Set ℝ}
    (hJo : IsOpen J) (hq₂_C1 : ∀ x ∈ J, ContDiffAt ℝ 1 q₂ x) (hq₂ : ∀ x ∈ J, q₂ x ≠ 0)
    (hpair : IsRecursiveIntegratingPairOn
      (riccatiToSecondOrderP q₁ q₂) (riccatiToSecondOrderQ q₀ q₂) α β J)
    (hα : ∀ x ∈ J, α x ≠ 0) (hβ : ∀ x ∈ J, β x ≠ 0) :
    ODE.IsRiccatiSolOn q₀ q₁ q₂ (riccatiParticularSol α β q₂) J := by
  have hpair' := isRecursiveIntegratingPairOn_iff.mp hpair
  have hu_sol := isSecondOrderLinearSolOn_div_of_pair hJo hpair hα hβ
  have hu0 : ∀ x ∈ J, (fun t ↦ α t / β t) x ≠ 0 := fun x hx ↦ div_ne_zero (hα x hx) (hβ x hx)
  have hric := isRiccatiSolOn_riccatiFromSecondOrder hq₂_C1 hq₂ hu0 hu_sol
  refine hric.congr (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun x hx ↦ ?_
  exact (riccatiParticularSol_eq_riccatiFromSecondOrder_div
    ((hpair'.1 x hx).1.differentiableAt (by decide))
    ((hpair'.1 x hx).2.differentiableAt (by decide)) (hα x hx) (hβ x hx) (hq₂ x hx)).symm

/-- **General solution theorem**: under an integrating-factor pair `(α, β)` with `α, β`
nonvanishing on an open convex interval `J` (`x₀ ∈ J`), for every constant `C : ℝ` whose
quadrature denominator `C + ∫_{x₀}^x α⁻²` does not vanish on `J`, `riccatiGeneralSol α β q₂ x₀ C`
solves the Riccati equation `y' = q₀ + q₁ y + q₂ y²` on `J`. -/
theorem isRiccatiSolOn_riccatiGeneralSol {q₀ q₁ q₂ α β : ℝ → ℝ} {J : Set ℝ}
    {x₀ C : ℝ} (hJo : IsOpen J) (hJc : Convex ℝ J) (hx₀ : x₀ ∈ J)
    (hq₂_C1 : ∀ x ∈ J, ContDiffAt ℝ 1 q₂ x) (hq₂ : ∀ x ∈ J, q₂ x ≠ 0)
    (hpair : IsRecursiveIntegratingPairOn
      (riccatiToSecondOrderP q₁ q₂) (riccatiToSecondOrderQ q₀ q₂) α β J)
    (hα : ∀ x ∈ J, α x ≠ 0) (hβ : ∀ x ∈ J, β x ≠ 0)
    (hden : ∀ x ∈ J, C + ∫ t in x₀..x, ((α t) ^ 2)⁻¹ ≠ 0) :
    ODE.IsRiccatiSolOn q₀ q₁ q₂ (riccatiGeneralSol α β q₂ x₀ C) J := by
  have hpair' := isRecursiveIntegratingPairOn_iff.mp hpair
  have hα_cont : ContinuousOn α J :=
    fun t ht ↦ (hpair'.1 t ht).1.continuousAt.continuousWithinAt
  have hu_sol : ODE.IsSecondOrderLinearSolOn (fun _ ↦ 1)
      (riccatiToSecondOrderP q₁ q₂) (riccatiToSecondOrderQ q₀ q₂) 0 J
      (riccatiHomSecondOrderSol α β x₀ 1 C) := by
    simpa only [riccatiHomSecondOrderSol_def] using
      isSecondOrderLinearSolOn_secondOrderGeneralSol hJo hJc hx₀
        (show ContinuousOn (0 : ℝ → ℝ) J from continuousOn_const) hpair hα hβ 1 C
  have hu0 : ∀ x ∈ J, riccatiHomSecondOrderSol α β x₀ 1 C x ≠ 0 := by
    intro x hx
    rw [riccatiHomSecondOrderSol_eq]
    have heq : C * (α x / β x) + 1 * (α x / β x) * ∫ t in x₀..x, ((α t) ^ 2)⁻¹ =
        (α x / β x) * (C + ∫ t in x₀..x, ((α t) ^ 2)⁻¹) := by ring
    rw [heq]
    exact mul_ne_zero (div_ne_zero (hα x hx) (hβ x hx)) (hden x hx)
  have hric := isRiccatiSolOn_riccatiFromSecondOrder hq₂_C1 hq₂ hu0 hu_sol
  refine hric.congr (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun x hx ↦ ?_
  exact (riccatiGeneralSol_eq_riccatiFromSecondOrder_one hJo hJc hx₀ hx hα_cont
    ((hpair'.1 x hx).1.differentiableAt (by decide))
    ((hpair'.1 x hx).2.differentiableAt (by decide))
    hα (hβ x hx) (hq₂ x hx) (hden x hx)).symm

/-- **Bernoulli quadrature equation**: the quadrature part `y_q = riccatiQuadratureSol α q₂ x₀ C`
satisfies the homogeneous Bernoulli equation `y_q' = (q₁ + 2 q₂ y_p) y_q + q₂ y_q²` on `J`. -/
theorem hasDerivWithinAt_riccatiQuadratureSol_bernoulli {q₀ q₁ q₂ α β : ℝ → ℝ} {J : Set ℝ}
    {x₀ C : ℝ} (hJo : IsOpen J) (hJc : Convex ℝ J) (hx₀ : x₀ ∈ J)
    (hq₂_C1 : ∀ x ∈ J, ContDiffAt ℝ 1 q₂ x) (hq₂ : ∀ x ∈ J, q₂ x ≠ 0)
    (hpair : IsRecursiveIntegratingPairOn
      (riccatiToSecondOrderP q₁ q₂) (riccatiToSecondOrderQ q₀ q₂) α β J)
    (hα : ∀ x ∈ J, α x ≠ 0) (hβ : ∀ x ∈ J, β x ≠ 0)
    (hden : ∀ x ∈ J, C + ∫ t in x₀..x, ((α t) ^ 2)⁻¹ ≠ 0) {x : ℝ} (hx : x ∈ J) :
    HasDerivWithinAt (riccatiQuadratureSol α q₂ x₀ C)
      ((q₁ x + 2 * q₂ x * riccatiParticularSol α β q₂ x) *
          riccatiQuadratureSol α q₂ x₀ C x +
        q₂ x * (riccatiQuadratureSol α q₂ x₀ C x) ^ 2) J x := by
  have hg := isRiccatiSolOn_riccatiGeneralSol hJo hJc hx₀ hq₂_C1 hq₂ hpair hα hβ hden
  have hp := isRiccatiSolOn_riccatiParticularSol hJo hq₂_C1 hq₂ hpair hα hβ
  have hb := ODE.hasDerivWithinAt_sub_bernoulli_of_isRiccatiSolOn hg hp hx
  have hsub : (fun s ↦ riccatiGeneralSol α β q₂ x₀ C s - riccatiParticularSol α β q₂ s) =
      riccatiQuadratureSol α q₂ x₀ C := by
    ext s
    simp [riccatiGeneralSol_apply]
  have hsubx : riccatiGeneralSol α β q₂ x₀ C x - riccatiParticularSol α β q₂ x =
      riccatiQuadratureSol α q₂ x₀ C x := by
    simp [riccatiGeneralSol_apply]
  rw [hsub, hsubx] at hb
  exact hb

/-- **Completeness of the Riccati general solution**: every solution `y` of
`y' = q₀ + q₁ y + q₂ y²` on an open convex interval `J` with `x₀ ∈ J` (where `q₀, q₁` are
continuous, `q₂` is `C¹` and nonvanishing, and `(α, β)` is a nonvanishing integrating-factor pair
on `J`) agrees on `J` either with `riccatiParticularSol α β q₂` or with
`riccatiGeneralSol α β q₂ x₀ C` for some constant `C` whose quadrature denominator never vanishes
on `J`. -/
theorem eqOn_particular_or_general_of_isRiccatiSolOn {q₀ q₁ q₂ α β y : ℝ → ℝ} {J : Set ℝ}
    {x₀ : ℝ} (hJo : IsOpen J) (hJc : Convex ℝ J) (hx₀ : x₀ ∈ J)
    (hq₀ : ContinuousOn q₀ J) (hq₁ : ContinuousOn q₁ J)
    (hq₂_C1 : ∀ x ∈ J, ContDiffAt ℝ 1 q₂ x) (hq₂ : ∀ x ∈ J, q₂ x ≠ 0)
    (hpair : IsRecursiveIntegratingPairOn
      (riccatiToSecondOrderP q₁ q₂) (riccatiToSecondOrderQ q₀ q₂) α β J)
    (hα : ∀ x ∈ J, α x ≠ 0) (hβ : ∀ x ∈ J, β x ≠ 0)
    (hy : ODE.IsRiccatiSolOn q₀ q₁ q₂ y J) :
    Set.EqOn y (riccatiParticularSol α β q₂) J ∨
      ∃ C : ℝ, (∀ x ∈ J, C + ∫ t in x₀..x, ((α t) ^ 2)⁻¹ ≠ 0) ∧
        Set.EqOn y (riccatiGeneralSol α β q₂ x₀ C) J := by
  have hpair' := isRecursiveIntegratingPairOn_iff.mp hpair
  have hα_cont : ContinuousOn α J :=
    fun t ht ↦ (hpair'.1 t ht).1.continuousAt.continuousWithinAt
  have hch := isSecondOrderLinearSolOn_coleHopfLift_of_isRiccatiSolOn hJo hJc hx₀ hq₀ hq₁
    hq₂_C1 hq₂ hy
  set u : ℝ → ℝ := fun x ↦ Real.exp (-∫ t in x₀..x, q₂ t * y t)
  have hu_pos : ∀ x ∈ J, 0 < u x := hch.1
  have huy : Set.EqOn (riccatiFromSecondOrder q₂ u) y J := hch.2.1
  have hu_sol : ODE.IsSecondOrderLinearSolOn (fun _ ↦ 1)
      (riccatiToSecondOrderP q₁ q₂) (riccatiToSecondOrderQ q₀ q₂) 0 J u := hch.2.2
  obtain ⟨C₁, C₂, huv⟩ := (isSecondOrderLinearSolOn_iff_exists_secondOrderGeneralSol
    hJo hJc hx₀ (show ContinuousOn (0 : ℝ → ℝ) J from continuousOn_const) hpair hα hβ).mp hu_sol
  set v := riccatiHomSecondOrderSol α β x₀ C₁ C₂
  have huv' : Set.EqOn u v J := huv
  have hvy : Set.EqOn y (riccatiFromSecondOrder q₂ v) J := by
    intro x hx
    have hev : u =ᶠ[𝓝 x] v := eventually_of_mem (hJo.mem_nhds hx) fun t ht ↦ huv' ht
    have hdx : deriv u x = deriv v x := hev.deriv_eq
    have hux : u x = v x := huv' hx
    rw [← huy hx]
    simp only [riccatiFromSecondOrder_apply, hdx, hux]
  have hv0 : ∀ x ∈ J, v x ≠ 0 := by
    intro x hx
    rw [← huv' hx]
    exact (hu_pos x hx).ne'
  by_cases hC₁ : C₁ = 0
  · left
    have hC₂ : C₂ ≠ 0 := by
      intro hzero
      have h0 : v x₀ = 0 := by
        simp [v, hzero]
      exact hv0 x₀ hx₀ h0
    intro x hx
    rw [hvy hx]
    have hv_eq : v = riccatiHomSecondOrderSol α β x₀ 0 C₂ := by
      simp [v, hC₁]
    rw [hv_eq]
    exact (riccatiParticularSol_eq_riccatiFromSecondOrder
      ((hpair'.1 x hx).1.differentiableAt (by decide))
      ((hpair'.1 x hx).2.differentiableAt (by decide))
      (hα x hx) (hβ x hx) (hq₂ x hx) hC₂).symm
  · right
    have hden : ∀ x ∈ J, C₂ / C₁ + ∫ t in x₀..x, ((α t) ^ 2)⁻¹ ≠ 0 := by
      intro x hx hzero
      have hvx : v x = 0 := by
        simp only [v, riccatiHomSecondOrderSol_eq]
        have heq : C₂ * (α x / β x) + C₁ * (α x / β x) * ∫ t in x₀..x, ((α t) ^ 2)⁻¹ =
            C₁ * (α x / β x) * (C₂ / C₁ + ∫ t in x₀..x, ((α t) ^ 2)⁻¹) := by
          field_simp [hC₁]
        rw [heq, hzero, mul_zero]
      exact hv0 x hx hvx
    refine ⟨C₂ / C₁, hden, fun x hx ↦ ?_⟩
    rw [hvy hx]
    exact (riccatiGeneralSol_eq_riccatiFromSecondOrder hJo hJc hx₀ hx hα_cont
      ((hpair'.1 x hx).1.differentiableAt (by decide))
      ((hpair'.1 x hx).2.differentiableAt (by decide))
      hα (hβ x hx) (hq₂ x hx) hC₁ (hden x hx)).symm

/-- **Exact characterization of Riccati solutions on an open convex interval `J`**: `y` solves
`y' = q₀ + q₁ y + q₂ y²` on `J` iff `y` coincides on `J` with either `riccatiParticularSol` or
`riccatiGeneralSol` for some constant `C` with nonvanishing quadrature denominator. -/
theorem isRiccatiSolOn_iff_eqOn_particular_or_general {q₀ q₁ q₂ α β y : ℝ → ℝ} {J : Set ℝ}
    {x₀ : ℝ} (hJo : IsOpen J) (hJc : Convex ℝ J) (hx₀ : x₀ ∈ J)
    (hq₀ : ContinuousOn q₀ J) (hq₁ : ContinuousOn q₁ J)
    (hq₂_C1 : ∀ x ∈ J, ContDiffAt ℝ 1 q₂ x) (hq₂ : ∀ x ∈ J, q₂ x ≠ 0)
    (hpair : IsRecursiveIntegratingPairOn
      (riccatiToSecondOrderP q₁ q₂) (riccatiToSecondOrderQ q₀ q₂) α β J)
    (hα : ∀ x ∈ J, α x ≠ 0) (hβ : ∀ x ∈ J, β x ≠ 0) :
    ODE.IsRiccatiSolOn q₀ q₁ q₂ y J ↔
      Set.EqOn y (riccatiParticularSol α β q₂) J ∨
        ∃ C : ℝ, (∀ x ∈ J, C + ∫ t in x₀..x, ((α t) ^ 2)⁻¹ ≠ 0) ∧
          Set.EqOn y (riccatiGeneralSol α β q₂ x₀ C) J := by
  constructor
  · exact eqOn_particular_or_general_of_isRiccatiSolOn hJo hJc hx₀ hq₀ hq₁ hq₂_C1 hq₂
      hpair hα hβ
  · rintro (hp | ⟨C, hden, hg⟩)
    · exact (isRiccatiSolOn_riccatiParticularSol hJo hq₂_C1 hq₂ hpair hα hβ).congr
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hp.symm
    · exact (isRiccatiSolOn_riccatiGeneralSol hJo hJc hx₀ hq₂_C1 hq₂ hpair hα hβ hden).congr
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hg.symm

/-! ### 4. Specializations at Basepoint `x₀ = 0` -/

/-- Specialization of `riccatiHomSecondOrderSol_eq` to `x₀ = 0`. -/
theorem riccatiHomSecondOrderSol_eq_zero (α β : ℝ → ℝ) (C₁ C₂ x : ℝ) :
    riccatiHomSecondOrderSol α β 0 C₁ C₂ x =
      C₂ * (α x / β x) + C₁ * (α x / β x) * ∫ t in (0 : ℝ)..x, ((α t) ^ 2)⁻¹ :=
  riccatiHomSecondOrderSol_eq α β 0 C₁ C₂ x

/-- Specialization of `isRiccatiSolOn_riccatiGeneralSol` to `x₀ = 0`. -/
theorem isRiccatiSolOn_riccatiGeneralSol_zero {q₀ q₁ q₂ α β : ℝ → ℝ} {J : Set ℝ} {C : ℝ}
    (hJo : IsOpen J) (hJc : Convex ℝ J) (h0 : (0 : ℝ) ∈ J)
    (hq₂_C1 : ∀ x ∈ J, ContDiffAt ℝ 1 q₂ x) (hq₂ : ∀ x ∈ J, q₂ x ≠ 0)
    (hpair : IsRecursiveIntegratingPairOn
      (riccatiToSecondOrderP q₁ q₂) (riccatiToSecondOrderQ q₀ q₂) α β J)
    (hα : ∀ x ∈ J, α x ≠ 0) (hβ : ∀ x ∈ J, β x ≠ 0)
    (hden : ∀ x ∈ J, C + ∫ t in (0 : ℝ)..x, ((α t) ^ 2)⁻¹ ≠ 0) :
    ODE.IsRiccatiSolOn q₀ q₁ q₂ (riccatiGeneralSol α β q₂ 0 C) J :=
  isRiccatiSolOn_riccatiGeneralSol hJo hJc h0 hq₂_C1 hq₂ hpair hα hβ hden

/-- Specialization of `hasDerivWithinAt_riccatiQuadratureSol_bernoulli` to `x₀ = 0`. -/
theorem hasDerivWithinAt_riccatiQuadratureSol_bernoulli_zero {q₀ q₁ q₂ α β : ℝ → ℝ}
    {J : Set ℝ} {C : ℝ} (hJo : IsOpen J) (hJc : Convex ℝ J) (h0 : (0 : ℝ) ∈ J)
    (hq₂_C1 : ∀ x ∈ J, ContDiffAt ℝ 1 q₂ x) (hq₂ : ∀ x ∈ J, q₂ x ≠ 0)
    (hpair : IsRecursiveIntegratingPairOn
      (riccatiToSecondOrderP q₁ q₂) (riccatiToSecondOrderQ q₀ q₂) α β J)
    (hα : ∀ x ∈ J, α x ≠ 0) (hβ : ∀ x ∈ J, β x ≠ 0)
    (hden : ∀ x ∈ J, C + ∫ t in (0 : ℝ)..x, ((α t) ^ 2)⁻¹ ≠ 0) {x : ℝ} (hx : x ∈ J) :
    HasDerivWithinAt (riccatiQuadratureSol α q₂ 0 C)
      ((q₁ x + 2 * q₂ x * riccatiParticularSol α β q₂ x) *
          riccatiQuadratureSol α q₂ 0 C x +
        q₂ x * (riccatiQuadratureSol α q₂ 0 C x) ^ 2) J x :=
  hasDerivWithinAt_riccatiQuadratureSol_bernoulli hJo hJc h0 hq₂_C1 hq₂ hpair hα hβ hden hx

/-- Specialization of `eqOn_particular_or_general_of_isRiccatiSolOn` to `x₀ = 0`. -/
theorem eqOn_particular_or_general_zero_of_isRiccatiSolOn {q₀ q₁ q₂ α β y : ℝ → ℝ}
    {J : Set ℝ} (hJo : IsOpen J) (hJc : Convex ℝ J) (h0 : (0 : ℝ) ∈ J)
    (hq₀ : ContinuousOn q₀ J) (hq₁ : ContinuousOn q₁ J)
    (hq₂_C1 : ∀ x ∈ J, ContDiffAt ℝ 1 q₂ x) (hq₂ : ∀ x ∈ J, q₂ x ≠ 0)
    (hpair : IsRecursiveIntegratingPairOn
      (riccatiToSecondOrderP q₁ q₂) (riccatiToSecondOrderQ q₀ q₂) α β J)
    (hα : ∀ x ∈ J, α x ≠ 0) (hβ : ∀ x ∈ J, β x ≠ 0)
    (hy : ODE.IsRiccatiSolOn q₀ q₁ q₂ y J) :
    Set.EqOn y (riccatiParticularSol α β q₂) J ∨
      ∃ C : ℝ, (∀ x ∈ J, C + ∫ t in (0 : ℝ)..x, ((α t) ^ 2)⁻¹ ≠ 0) ∧
        Set.EqOn y (riccatiGeneralSol α β q₂ 0 C) J :=
  eqOn_particular_or_general_of_isRiccatiSolOn hJo hJc h0 hq₀ hq₁ hq₂_C1 hq₂ hpair hα hβ hy

end RiccatiGeneralSolution

end Papers.arxiv_2502_20688
