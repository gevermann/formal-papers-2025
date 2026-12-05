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

public import PaperLib.Analysis.ODE.LinearScalar
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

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
# Generalized Recursive Integrating Factors for Second-Order Linear ODEs

Formalizes Section 3 of Everardo Rivera-Oliva, "Solving the Riccati Equation"
(`arXiv:2502.20688v1`), up to the reduction to the normal-form equation `α'' - h α = 0`:
* Exact differential identities for `α β y'`, `α' β y`, and `α β' y`.
* The integrating-factor pair conditions `β' = β p / 2` and `α β'' - β α'' = α β q`, the
  associated first integral, the integrating factor `μ = β / α`, and necessity and sufficiency of
  the general solution formula on any open interval `J` with basepoint `x₀ ∈ J`.
* The explicit integrating factor `β(x) = exp(∫_{x₀}^x (p(t) / 2) dt)` and the equivalence
  between the integrating-factor pair system and `α'' - h α = 0` with
  `h = -q + p' / 2 + p² / 4`.

## Main declarations

* `Papers.arxiv_2502_20688.IsRecursiveIntegratingPairOn`,
  `Papers.arxiv_2502_20688.integratingFirstIntegral`,
  `Papers.arxiv_2502_20688.secondOrderGeneralSol`,
  `Papers.arxiv_2502_20688.betaFactor`,
  `Papers.arxiv_2502_20688.riccatiAuxKernel`.
* `Papers.arxiv_2502_20688.hasDerivAt_integratingFirstIntegral`,
  `Papers.arxiv_2502_20688.integratingFirstIntegral_eq_add_intervalIntegral`,
  `Papers.arxiv_2502_20688.hasDerivAt_mul_div_integratingFactor`,
  `Papers.arxiv_2502_20688.eq_secondOrderGeneralSol_of_isSecondOrderLinearSolOn`,
  `Papers.arxiv_2502_20688.isSecondOrderLinearSolOn_secondOrderGeneralSol`,
  `Papers.arxiv_2502_20688.isSecondOrderLinearSolOn_iff_exists_secondOrderGeneralSol`.
* `Papers.arxiv_2502_20688.betaFactor_pos`,
  `Papers.arxiv_2502_20688.hasDerivAt_betaFactor`,
  `Papers.arxiv_2502_20688.isRecursiveIntegratingPairOn_iff_secondOrderLinear`.

## Source correspondence

* `main.tex` (`arXiv:2502.20688v1`):
  Eqs. `(2.1.1)`–`(2.1.6)`, `(2.1.7)`–`(2.1.13)`, `(2.1.14)`–`(2.1.18)`.

## Formalization Notes

None for the results in this module (`(2.1.1)`–`(2.1.18)`).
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

private lemma hasDerivAt_of_contDiffAt_two {y : ℝ → ℝ} {t : ℝ} (hy : ContDiffAt ℝ 2 y t) :
    HasDerivAt y (deriv y t) t :=
  (hy.differentiableAt (by decide)).hasDerivAt

private lemma hasDerivAt_deriv_of_contDiffAt_two {y : ℝ → ℝ} {t : ℝ} (hy : ContDiffAt ℝ 2 y t) :
    HasDerivAt (deriv y) (iteratedDeriv 2 y t) t := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact ((contDiffAt_deriv_of_succ (n := 1) hy).differentiableAt (by decide)).hasDerivAt

private lemma hasDerivAt_of_contDiffAt_one {y : ℝ → ℝ} {t : ℝ} (hy : ContDiffAt ℝ 1 y t) :
    HasDerivAt y (deriv y t) t :=
  (hy.differentiableAt (by decide)).hasDerivAt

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

private lemma eq_of_hasDerivAt_eq_on_open_convex {J : Set ℝ} (hJc : Convex ℝ J)
    {x₀ x : ℝ} (hx₀ : x₀ ∈ J) (hx : x ∈ J) {F G : ℝ → ℝ}
    (hF : ∀ t ∈ J, HasDerivAt F (G t) t) (hG : ContinuousOn G J) :
    F x = F x₀ + ∫ t in x₀..x, G t := by
  have hint : IntervalIntegrable G volume x₀ x :=
    (hG.mono (hJc.ordConnected.uIcc_subset hx₀ hx)).intervalIntegrable
  have hderiv : ∀ t ∈ uIcc x₀ x, HasDerivAt F (G t) t :=
    fun t ht ↦ hF t (hJc.ordConnected.uIcc_subset hx₀ hx ht)
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  linarith

end CalculusHelpers

/-! ### 2. Exact Differential Identities and Integrating-Factor Pair Conditions -/

section IntegratingPair

/-- Two `C²` functions `α, β : ℝ → ℝ` form a **recursive integrating-factor pair** for
`y'' + p y' + q y = f` on `J ⊆ ℝ` if `β' = β p / 2` and `α β'' - β α'' = α β q` on `J`. -/
def IsRecursiveIntegratingPairOn (p q α β : ℝ → ℝ) (J : Set ℝ) : Prop :=
  (∀ x ∈ J, ContDiffAt ℝ 2 α x ∧ ContDiffAt ℝ 2 β x) ∧
    (∀ x ∈ J, deriv β x = β x * (p x / 2)) ∧
    ∀ x ∈ J, α x * iteratedDeriv 2 β x - iteratedDeriv 2 α x * β x = α x * β x * q x

/-- Explicit defining formula for `IsRecursiveIntegratingPairOn`. -/
theorem isRecursiveIntegratingPairOn_def (p q α β : ℝ → ℝ) (J : Set ℝ) :
    IsRecursiveIntegratingPairOn p q α β J =
      ((∀ x ∈ J, ContDiffAt ℝ 2 α x ∧ ContDiffAt ℝ 2 β x) ∧
        (∀ x ∈ J, deriv β x = β x * (p x / 2)) ∧
        ∀ x ∈ J, α x * iteratedDeriv 2 β x - iteratedDeriv 2 α x * β x = α x * β x * q x) := by
  rfl

/-- Pointwise characterization of `IsRecursiveIntegratingPairOn`. -/
@[simp, grind =]
theorem isRecursiveIntegratingPairOn_iff {p q α β : ℝ → ℝ} {J : Set ℝ} :
    IsRecursiveIntegratingPairOn p q α β J ↔
      (∀ x ∈ J, ContDiffAt ℝ 2 α x ∧ ContDiffAt ℝ 2 β x) ∧
        (∀ x ∈ J, deriv β x = β x * (p x / 2)) ∧
        ∀ x ∈ J, α x * iteratedDeriv 2 β x - iteratedDeriv 2 α x * β x = α x * β x * q x := by
  rfl

/-- Subset monotonicity for `IsRecursiveIntegratingPairOn`. -/
theorem IsRecursiveIntegratingPairOn.mono {p q α β : ℝ → ℝ} {J K : Set ℝ}
    (h : IsRecursiveIntegratingPairOn p q α β K) (hJK : J ⊆ K) :
    IsRecursiveIntegratingPairOn p q α β J :=
  ⟨fun x hx ↦ h.1 x (hJK hx), fun x hx ↦ h.2.1 x (hJK hx), fun x hx ↦ h.2.2 x (hJK hx)⟩

/-- First-integral functional `α(x) β(x) y'(x) + (-α'(x) β(x) + α(x) β'(x)) y(x)` associated to
an integrating-factor pair `(α, β)`. -/
noncomputable def integratingFirstIntegral (α β y : ℝ → ℝ) (x : ℝ) : ℝ :=
  α x * β x * deriv y x + (-deriv α x * β x + α x * deriv β x) * y x

/-- Explicit defining formula for `integratingFirstIntegral`. -/
theorem integratingFirstIntegral_def (α β y : ℝ → ℝ) :
    integratingFirstIntegral α β y =
      fun x ↦ α x * β x * deriv y x + (-deriv α x * β x + α x * deriv β x) * y x := by
  rfl

/-- Pointwise evaluation of `integratingFirstIntegral`. -/
@[simp, grind =]
theorem integratingFirstIntegral_apply (α β y : ℝ → ℝ) (x : ℝ) :
    integratingFirstIntegral α β y x =
      α x * β x * deriv y x + (-deriv α x * β x + α x * deriv β x) * y x := by
  rfl

/-- Product-rule identity `(α β y')' = α β y'' + α' β y' + α β' y'`. -/
theorem hasDerivAt_mul_mul_deriv {α β y : ℝ → ℝ} {x : ℝ}
    (hα : ContDiffAt ℝ 2 α x) (hβ : ContDiffAt ℝ 2 β x) (hy : ContDiffAt ℝ 2 y x) :
    HasDerivAt (fun t ↦ α t * β t * deriv y t)
      (α x * β x * iteratedDeriv 2 y x + deriv α x * β x * deriv y x +
        α x * deriv β x * deriv y x) x := by
  have hd : HasDerivAt (fun t ↦ α t * β t)
      (deriv α x * β x + α x * deriv β x) x :=
    (hasDerivAt_of_contDiffAt_two hα).fun_mul (hasDerivAt_of_contDiffAt_two hβ)
  refine (hd.fun_mul (hasDerivAt_deriv_of_contDiffAt_two hy)).congr_deriv ?_
  ring

/-- Product-rule identity `(α' β y)' = α'' β y + α' β' y + α' β y'`. -/
theorem hasDerivAt_deriv_mul_mul {α β y : ℝ → ℝ} {x : ℝ}
    (hα : ContDiffAt ℝ 2 α x) (hβ : ContDiffAt ℝ 2 β x) (hy : ContDiffAt ℝ 2 y x) :
    HasDerivAt (fun t ↦ deriv α t * β t * y t)
      (iteratedDeriv 2 α x * β x * y x + deriv α x * deriv β x * y x +
        deriv α x * β x * deriv y x) x := by
  have hd : HasDerivAt (fun t ↦ deriv α t * β t)
      (iteratedDeriv 2 α x * β x + deriv α x * deriv β x) x :=
    (hasDerivAt_deriv_of_contDiffAt_two hα).fun_mul (hasDerivAt_of_contDiffAt_two hβ)
  refine (hd.fun_mul (hasDerivAt_of_contDiffAt_two hy)).congr_deriv ?_
  ring

/-- Product-rule identity `(α β' y)' = α' β' y + α β'' y + α β' y'`. -/
theorem hasDerivAt_mul_deriv_mul {α β y : ℝ → ℝ} {x : ℝ}
    (hα : ContDiffAt ℝ 2 α x) (hβ : ContDiffAt ℝ 2 β x) (hy : ContDiffAt ℝ 2 y x) :
    HasDerivAt (fun t ↦ α t * deriv β t * y t)
      (deriv α x * deriv β x * y x + α x * iteratedDeriv 2 β x * y x +
        α x * deriv β x * deriv y x) x := by
  have hd : HasDerivAt (fun t ↦ α t * deriv β t)
      (deriv α x * deriv β x + α x * iteratedDeriv 2 β x) x :=
    (hasDerivAt_of_contDiffAt_two hα).fun_mul (hasDerivAt_deriv_of_contDiffAt_two hβ)
  refine (hd.fun_mul (hasDerivAt_of_contDiffAt_two hy)).congr_deriv ?_
  ring

/-- Exact differential identity:
`(α β y' + (-α' β + α β') y)' = α β y'' + 2 α β' y' + (α β'' - α'' β) y`. -/
theorem hasDerivAt_integratingFirstIntegral {α β y : ℝ → ℝ} {x : ℝ}
    (hα : ContDiffAt ℝ 2 α x) (hβ : ContDiffAt ℝ 2 β x) (hy : ContDiffAt ℝ 2 y x) :
    HasDerivAt (integratingFirstIntegral α β y)
      (α x * β x * iteratedDeriv 2 y x + 2 * α x * deriv β x * deriv y x +
        (α x * iteratedDeriv 2 β x - iteratedDeriv 2 α x * β x) * y x) x := by
  have heq : integratingFirstIntegral α β y =
      fun t ↦ α t * β t * deriv y t - deriv α t * β t * y t + α t * deriv β t * y t := by
    ext t
    simp only [integratingFirstIntegral_apply]
    ring
  rw [heq]
  refine (((hasDerivAt_mul_mul_deriv hα hβ hy).fun_sub
    (hasDerivAt_deriv_mul_mul hα hβ hy)).fun_add
      (hasDerivAt_mul_deriv_mul hα hβ hy)).congr_deriv ?_
  ring

/-- Derivative of `integratingFirstIntegral α β y` along an integrating-factor pair `(α, β)`
for `y'' + p y' + q y = f`. -/
theorem hasDerivAt_integratingFirstIntegral_of_pair {p q α β y : ℝ → ℝ} {J : Set ℝ} {x : ℝ}
    (hx : x ∈ J) (hpair : IsRecursiveIntegratingPairOn p q α β J) (hy : ContDiffAt ℝ 2 y x) :
    HasDerivAt (integratingFirstIntegral α β y)
      (α x * β x * ODE.secondOrderLinearOp (fun _ ↦ 1) p q y x) x := by
  refine (hasDerivAt_integratingFirstIntegral (hpair.1 x hx).1 (hpair.1 x hx).2 hy).congr_deriv ?_
  rw [ODE.secondOrderLinearOp_apply, hpair.2.1 x hx, hpair.2.2 x hx]
  ring

/-- **First integral on a convex interval `J` with basepoint `x₀ ∈ J`**: if `(α, β)` is a
recursive integrating-factor pair for `(p, q)` on `J` and `y` solves `y'' + p y' + q y = f`,
then `integratingFirstIntegral α β y x = (∫ t in x₀..x, α t * β t * f t) + C₁` with
`C₁ = integratingFirstIntegral α β y x₀`. -/
theorem integratingFirstIntegral_eq_add_intervalIntegral {p q f α β y : ℝ → ℝ} {J : Set ℝ}
    (hJc : Convex ℝ J) {x₀ x : ℝ} (hx₀ : x₀ ∈ J) (hx : x ∈ J)
    (hf : ContinuousOn f J) (hpair : IsRecursiveIntegratingPairOn p q α β J)
    (hy : ODE.IsSecondOrderLinearSolOn (fun _ ↦ 1) p q f J y) :
    integratingFirstIntegral α β y x =
      (∫ t in x₀..x, α t * β t * f t) + integratingFirstIntegral α β y x₀ := by
  have hαc : ContinuousOn α J := fun t ht ↦ (hpair.1 t ht).1.continuousAt.continuousWithinAt
  have hβc : ContinuousOn β J := fun t ht ↦ (hpair.1 t ht).2.continuousAt.continuousWithinAt
  have hG : ContinuousOn (fun t ↦ α t * β t * f t) J := (hαc.mul hβc).mul hf
  have hF : ∀ t ∈ J, HasDerivAt (integratingFirstIntegral α β y) (α t * β t * f t) t := by
    intro t ht
    have hd := hasDerivAt_integratingFirstIntegral_of_pair ht hpair (hy.1 t ht)
    rwa [hy.2 t ht] at hd
  have heq := eq_of_hasDerivAt_eq_on_open_convex hJc hx₀ hx hF hG
  linarith

/-- First integral specialized at basepoint `x₀ = 0`. -/
theorem integratingFirstIntegral_eq_add_intervalIntegral_zero {p q f α β y : ℝ → ℝ} {J : Set ℝ}
    (hJc : Convex ℝ J) (h0 : (0 : ℝ) ∈ J) {x : ℝ} (hx : x ∈ J)
    (hf : ContinuousOn f J) (hpair : IsRecursiveIntegratingPairOn p q α β J)
    (hy : ODE.IsSecondOrderLinearSolOn (fun _ ↦ 1) p q f J y) :
    integratingFirstIntegral α β y x =
      (∫ t in (0 : ℝ)..x, α t * β t * f t) + integratingFirstIntegral α β y 0 :=
  integratingFirstIntegral_eq_add_intervalIntegral hJc h0 hx hf hpair hy

end IntegratingPair

/-! ### 3. Integrating Factor `μ = β / α` and Second-Order General Solution Formula -/

section GeneralSolution

/-- General solution formula for `y'' + p y' + q y = f` in terms of an integrating-factor pair
`(α, β)` and basepoint `x₀`:
`C₂ (α/β) + C₁ (α/β) ∫_{x₀}^x α⁻² + (α/β) ∫_{x₀}^x α⁻² ∫_{x₀}^t α β f`. -/
noncomputable def secondOrderGeneralSol (α β f : ℝ → ℝ) (x₀ C₁ C₂ x : ℝ) : ℝ :=
  C₂ * (α x / β x) + C₁ * (α x / β x) * (∫ t in x₀..x, ((α t) ^ 2)⁻¹) +
    (α x / β x) * ∫ t in x₀..x, ((α t) ^ 2)⁻¹ * ∫ t' in x₀..t, α t' * β t' * f t'

/-- Explicit defining formula for `secondOrderGeneralSol`. -/
theorem secondOrderGeneralSol_def (α β f : ℝ → ℝ) (x₀ C₁ C₂ : ℝ) :
    secondOrderGeneralSol α β f x₀ C₁ C₂ = fun x ↦
      C₂ * (α x / β x) + C₁ * (α x / β x) * (∫ t in x₀..x, ((α t) ^ 2)⁻¹) +
        (α x / β x) * ∫ t in x₀..x, ((α t) ^ 2)⁻¹ * ∫ t' in x₀..t, α t' * β t' * f t' := by
  rfl

/-- Pointwise evaluation of `secondOrderGeneralSol`. -/
@[simp, grind =]
theorem secondOrderGeneralSol_apply (α β f : ℝ → ℝ) (x₀ C₁ C₂ x : ℝ) :
    secondOrderGeneralSol α β f x₀ C₁ C₂ x =
      C₂ * (α x / β x) + C₁ * (α x / β x) * (∫ t in x₀..x, ((α t) ^ 2)⁻¹) +
        (α x / β x) * ∫ t in x₀..x, ((α t) ^ 2)⁻¹ * ∫ t' in x₀..t, α t' * β t' * f t' := by
  rfl

/-- Evaluation of `secondOrderGeneralSol` at the basepoint `x₀`. -/
theorem secondOrderGeneralSol_init (α β f : ℝ → ℝ) (x₀ C₁ C₂ : ℝ) :
    secondOrderGeneralSol α β f x₀ C₁ C₂ x₀ = C₂ * (α x₀ / β x₀) := by
  simp [secondOrderGeneralSol_apply]

/-- Derivative of `t ↦ y t * (β t / α t)` equals `integratingFirstIntegral α β y x / (α x) ^ 2`
whenever `α, β` are `C²` at `x`, `y` is differentiable at `x`, and `α x ≠ 0`. -/
theorem hasDerivAt_mul_div_integratingFactor {α β y : ℝ → ℝ} {x : ℝ}
    (hα : ContDiffAt ℝ 2 α x) (hβ : ContDiffAt ℝ 2 β x) (hy : HasDerivAt y (deriv y x) x)
    (hα0 : α x ≠ 0) :
    HasDerivAt (fun t ↦ y t * (β t / α t))
      (integratingFirstIntegral α β y x / (α x) ^ 2) x := by
  have hdiv : HasDerivAt (fun t ↦ β t / α t)
      ((deriv β x * α x - β x * deriv α x) / (α x) ^ 2) x :=
    (hasDerivAt_of_contDiffAt_two hβ).div (hasDerivAt_of_contDiffAt_two hα) hα0
  refine (hy.fun_mul hdiv).congr_deriv ?_
  simp only [integratingFirstIntegral_apply]
  field_simp [hα0]
  ring

/-- Canonical first-order logarithmic form on the locus where `0 < α x` and `0 < β x`:
`deriv y x + deriv (fun t ↦ Real.log (β t / α t)) x * y x = ...` when `y` solves
`y'' + p y' + q y = f` on an open interval `J` with `x₀ ∈ J`. -/
theorem deriv_add_deriv_log_mul_eq {p q f α β y : ℝ → ℝ} {J : Set ℝ}
    (hJc : Convex ℝ J) {x₀ x : ℝ} (hx₀ : x₀ ∈ J) (hx : x ∈ J)
    (hf : ContinuousOn f J) (hpair : IsRecursiveIntegratingPairOn p q α β J)
    (hαpos : ∀ t ∈ J, 0 < α t) (hβpos : ∀ t ∈ J, 0 < β t)
    (hy : ODE.IsSecondOrderLinearSolOn (fun _ ↦ 1) p q f J y) :
    deriv y x + deriv (fun t ↦ Real.log (β t / α t)) x * y x =
      integratingFirstIntegral α β y x₀ / (α x * β x) +
        (∫ t in x₀..x, α t * β t * f t) / (α x * β x) := by
  have hαx : α x ≠ 0 := (hαpos x hx).ne'
  have hβx : β x ≠ 0 := (hβpos x hx).ne'
  have hdivPos : 0 < β x / α x := div_pos (hβpos x hx) (hαpos x hx)
  have hdivDeriv : HasDerivAt (fun t ↦ β t / α t)
      ((deriv β x * α x - β x * deriv α x) / (α x) ^ 2) x :=
    (hasDerivAt_of_contDiffAt_two (hpair.1 x hx).2).div
      (hasDerivAt_of_contDiffAt_two (hpair.1 x hx).1) hαx
  have hlog : deriv (fun t ↦ Real.log (β t / α t)) x =
      ((deriv β x * α x - β x * deriv α x) / (α x) ^ 2) / (β x / α x) := by
    have hd := (Real.hasDerivAt_log hdivPos.ne').comp x hdivDeriv
    change deriv (Real.log ∘ fun t ↦ β t / α t) x = _
    rw [hd.deriv]
    ring
  have hfi := integratingFirstIntegral_eq_add_intervalIntegral hJc hx₀ hx hf hpair hy
  simp only [integratingFirstIntegral_apply] at hfi ⊢
  rw [hlog]
  field_simp [hαx, hβx]
  linear_combination hfi

/-- **Necessity of the general solution formula**: every `C²` solution `y` of
`y'' + p y' + q y = f` on an open interval `J` with `x₀ ∈ J` coincides with
`secondOrderGeneralSol α β f x₀ C₁ C₂` on `J` for `C₁ = integratingFirstIntegral α β y x₀` and
`C₂ = y x₀ * β x₀ / α x₀`. -/
theorem eq_secondOrderGeneralSol_of_isSecondOrderLinearSolOn {p q f α β y : ℝ → ℝ} {J : Set ℝ}
    (hJo : IsOpen J) (hJc : Convex ℝ J) {x₀ x : ℝ} (hx₀ : x₀ ∈ J) (hx : x ∈ J)
    (hf : ContinuousOn f J) (hpair : IsRecursiveIntegratingPairOn p q α β J)
    (hα : ∀ t ∈ J, α t ≠ 0) (hβ : ∀ t ∈ J, β t ≠ 0)
    (hy : ODE.IsSecondOrderLinearSolOn (fun _ ↦ 1) p q f J y) :
    y x = secondOrderGeneralSol α β f x₀
      (integratingFirstIntegral α β y x₀) (y x₀ * β x₀ / α x₀) x := by
  set C₁ := integratingFirstIntegral α β y x₀
  set C₂ := y x₀ * β x₀ / α x₀
  have hαc : ContinuousOn α J := fun t ht ↦ (hpair.1 t ht).1.continuousAt.continuousWithinAt
  have hβc : ContinuousOn β J := fun t ht ↦ (hpair.1 t ht).2.continuousAt.continuousWithinAt
  have hinvα2 : ContinuousOn (fun t ↦ ((α t) ^ 2)⁻¹) J :=
    (hαc.pow 2).inv₀ fun t ht ↦ pow_ne_zero 2 (hα t ht)
  have hg_cont : ContinuousOn (fun t ↦ ∫ t' in x₀..t, α t' * β t' * f t') J := by
    intro t ht
    exact (hasDerivAt_intervalIntegral_of_open_convex hJo hJc hx₀ ht
      ((hαc.mul hβc).mul hf)).continuousAt.continuousWithinAt
  have hG_cont : ContinuousOn
      (fun t ↦ (C₁ + ∫ t' in x₀..t, α t' * β t' * f t') / (α t) ^ 2) J :=
    (continuousOn_const.add hg_cont).div (hαc.pow 2) fun t ht ↦ pow_ne_zero 2 (hα t ht)
  have hF : ∀ t ∈ J, HasDerivAt (fun s ↦ y s * (β s / α s))
      ((C₁ + ∫ t' in x₀..t, α t' * β t' * f t') / (α t) ^ 2) t := by
    intro t ht
    have hd := hasDerivAt_mul_div_integratingFactor (hpair.1 t ht).1 (hpair.1 t ht).2
      (hasDerivAt_of_contDiffAt_two (hy.1 t ht)) (hα t ht)
    rwa [integratingFirstIntegral_eq_add_intervalIntegral hJc hx₀ ht hf hpair hy,
      add_comm] at hd
  have hquot := eq_of_hasDerivAt_eq_on_open_convex hJc hx₀ hx hF hG_cont
  have hsub : uIcc x₀ x ⊆ J := hJc.ordConnected.uIcc_subset hx₀ hx
  have hi1 : IntervalIntegrable (fun t ↦ C₁ * ((α t) ^ 2)⁻¹) volume x₀ x :=
    (continuousOn_const.mul (hinvα2.mono hsub)).intervalIntegrable
  have hi2 : IntervalIntegrable
      (fun t ↦ ((α t) ^ 2)⁻¹ * ∫ t' in x₀..t, α t' * β t' * f t') volume x₀ x :=
    ((hinvα2.mono hsub).mul (hg_cont.mono hsub)).intervalIntegrable
  have hsplit : (∫ t in x₀..x, (C₁ + ∫ t' in x₀..t, α t' * β t' * f t') / (α t) ^ 2) =
      C₁ * (∫ t in x₀..x, ((α t) ^ 2)⁻¹) +
        ∫ t in x₀..x, ((α t) ^ 2)⁻¹ * ∫ t' in x₀..t, α t' * β t' * f t' := by
    have hfun : (fun t ↦ (C₁ + ∫ t' in x₀..t, α t' * β t' * f t') / (α t) ^ 2) =
        fun t ↦ C₁ * ((α t) ^ 2)⁻¹ +
          ((α t) ^ 2)⁻¹ * ∫ t' in x₀..t, α t' * β t' * f t' := by
      ext t; ring
    rw [hfun, intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul]
  rw [hsplit] at hquot
  have hαx : α x ≠ 0 := hα x hx
  have hβx : β x ≠ 0 := hβ x hx
  have hy_eq : y x = (y x * (β x / α x)) * (α x / β x) := by
    field_simp [hαx, hβx]
  rw [hy_eq, hquot]
  simp only [secondOrderGeneralSol_apply, C₂]
  ring

/-- **Sufficiency of the general solution formula**: for any constants `C₁, C₂ : ℝ`,
`secondOrderGeneralSol α β f x₀ C₁ C₂` is `C²` on `J` and solves `y'' + p y' + q y = f` on `J`. -/
theorem isSecondOrderLinearSolOn_secondOrderGeneralSol {p q f α β : ℝ → ℝ} {J : Set ℝ}
    (hJo : IsOpen J) (hJc : Convex ℝ J) {x₀ : ℝ} (hx₀ : x₀ ∈ J) (hf : ContinuousOn f J)
    (hpair : IsRecursiveIntegratingPairOn p q α β J) (hα : ∀ t ∈ J, α t ≠ 0)
    (hβ : ∀ t ∈ J, β t ≠ 0) (C₁ C₂ : ℝ) :
    ODE.IsSecondOrderLinearSolOn (fun _ ↦ 1) p q f J
      (secondOrderGeneralSol α β f x₀ C₁ C₂) := by
  set y := secondOrderGeneralSol α β f x₀ C₁ C₂
  set g : ℝ → ℝ := fun t ↦ ∫ t' in x₀..t, α t' * β t' * f t'
  set H : ℝ → ℝ := fun x ↦ ∫ t in x₀..x, ((α t) ^ 2)⁻¹ * (C₁ + g t)
  have hαc : ContinuousOn α J := fun t ht ↦ (hpair.1 t ht).1.continuousAt.continuousWithinAt
  have hβc : ContinuousOn β J := fun t ht ↦ (hpair.1 t ht).2.continuousAt.continuousWithinAt
  have hg_deriv : ∀ t ∈ J, HasDerivAt g (α t * β t * f t) t :=
    fun t ht ↦ hasDerivAt_intervalIntegral_of_open_convex hJo hJc hx₀ ht ((hαc.mul hβc).mul hf)
  have hg_cont : ContinuousOn g J := fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt
  have hinvα2 : ContinuousOn (fun t ↦ ((α t) ^ 2)⁻¹) J :=
    (hαc.pow 2).inv₀ fun t ht ↦ pow_ne_zero 2 (hα t ht)
  have hI_cont : ContinuousOn (fun t ↦ ((α t) ^ 2)⁻¹ * (C₁ + g t)) J :=
    hinvα2.mul (continuousOn_const.add hg_cont)
  have hH_deriv : ∀ t ∈ J, HasDerivAt H (((α t) ^ 2)⁻¹ * (C₁ + g t)) t :=
    fun t ht ↦ hasDerivAt_intervalIntegral_of_open_convex hJo hJc hx₀ ht hI_cont
  have hEqOn : EqOn y (fun x ↦ (α x / β x) * (C₂ + H x)) J := by
    intro x hx
    have hsub : uIcc x₀ x ⊆ J := hJc.ordConnected.uIcc_subset hx₀ hx
    have hi1 : IntervalIntegrable (fun t ↦ ((α t) ^ 2)⁻¹ * C₁) volume x₀ x :=
      ((hinvα2.mono hsub).mul continuousOn_const).intervalIntegrable
    have hi2 : IntervalIntegrable (fun t ↦ ((α t) ^ 2)⁻¹ * g t) volume x₀ x :=
      ((hinvα2.mono hsub).mul (hg_cont.mono hsub)).intervalIntegrable
    have hH_eq : H x = C₁ * (∫ t in x₀..x, ((α t) ^ 2)⁻¹) + ∫ t in x₀..x, ((α t) ^ 2)⁻¹ * g t := by
      have hfun : (fun t ↦ ((α t) ^ 2)⁻¹ * (C₁ + g t)) =
          fun t ↦ ((α t) ^ 2)⁻¹ * C₁ + ((α t) ^ 2)⁻¹ * g t := by ext t; ring
      rw [show H x = ∫ t in x₀..x, ((α t) ^ 2)⁻¹ * (C₁ + g t) from rfl, hfun,
        intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_mul_const, mul_comm C₁]
    simp only [y, secondOrderGeneralSol_apply, g, hH_eq]
    ring
  have hy_C2 : ∀ x ∈ J, ContDiffAt ℝ 2 y x := by
    intro x hx
    have hg_C1 : ContDiffAt ℝ 1 g x :=
      contDiffAt_succ_of_hasDerivAt
        (eventually_of_mem (hJo.mem_nhds hx) fun t ht ↦ hg_deriv t ht)
        ((((hpair.1 x hx).1.of_le (by decide)).mul
          ((hpair.1 x hx).2.of_le (by decide))).mul
          (contDiffAt_zero.mpr ⟨J, hJo.mem_nhds hx, hf⟩))
    have hinv_C1 : ContDiffAt ℝ 1 (fun t ↦ ((α t) ^ 2)⁻¹) x :=
      (((hpair.1 x hx).1.of_le (by decide)).pow 2).inv (pow_ne_zero 2 (hα x hx))
    have hI_C1 : ContDiffAt ℝ 1 (fun t ↦ ((α t) ^ 2)⁻¹ * (C₁ + g t)) x :=
      hinv_C1.mul (contDiffAt_const.add hg_C1)
    have hH_C2 : ContDiffAt ℝ 2 H x :=
      contDiffAt_intervalIntegral_of_open_convex hJo hJc hx₀ hx hI_cont hI_C1
    have hαβ_C2 : ContDiffAt ℝ 2 (fun t ↦ α t / β t) x :=
      (hpair.1 x hx).1.div (hpair.1 x hx).2 (hβ x hx)
    exact (hαβ_C2.mul (contDiffAt_const.add hH_C2)).congr_of_eventuallyEq
      (eventually_of_mem (hJo.mem_nhds hx) fun t ht ↦ hEqOn ht)
  refine ⟨hy_C2, fun x hx ↦ ?_⟩
  have hy_quot_deriv : ∀ t ∈ J, HasDerivAt (fun s ↦ y s * (β s / α s))
      (((α t) ^ 2)⁻¹ * (C₁ + g t)) t := by
    intro t ht
    refine ((hH_deriv t ht).const_add C₂).congr_of_eventuallyEq ?_
    filter_upwards [hJo.mem_nhds ht] with s hs
    rw [hEqOn hs]
    have hαs : α s ≠ 0 := hα s hs
    have hβs : β s ≠ 0 := hβ s hs
    field_simp [hαs, hβs]
  have hfi_eq : EqOn (integratingFirstIntegral α β y) (fun t ↦ C₁ + g t) J := by
    intro t ht
    have h1 := hasDerivAt_mul_div_integratingFactor (hpair.1 t ht).1 (hpair.1 t ht).2
      (hasDerivAt_of_contDiffAt_two (hy_C2 t ht)) (hα t ht)
    have h2 := h1.unique (hy_quot_deriv t ht)
    have hαt2 : (α t) ^ 2 ≠ 0 := pow_ne_zero 2 (hα t ht)
    rw [div_eq_mul_inv, mul_comm _ (((α t) ^ 2)⁻¹)] at h2
    exact mul_left_cancel₀ (inv_ne_zero hαt2) h2
  have hfi_deriv : HasDerivAt (integratingFirstIntegral α β y) (α x * β x * f x) x := by
    refine ((hg_deriv x hx).const_add C₁).congr_of_eventuallyEq ?_
    filter_upwards [hJo.mem_nhds hx] with t ht
    exact hfi_eq ht
  have hode := (hasDerivAt_integratingFirstIntegral_of_pair hx hpair (hy_C2 x hx)).unique hfi_deriv
  have hαβx : α x * β x ≠ 0 := mul_ne_zero (hα x hx) (hβ x hx)
  exact mul_left_cancel₀ hαβx hode

/-- **Exact characterization of the general solution**: under `IsRecursiveIntegratingPairOn`
with nonvanishing `α, β` on an open interval `J` with `x₀ ∈ J`, `y` solves `y'' + p y' + q y = f`
on `J` iff `y` equals `secondOrderGeneralSol α β f x₀ C₁ C₂` on `J` for some `C₁, C₂ : ℝ`. -/
theorem isSecondOrderLinearSolOn_iff_exists_secondOrderGeneralSol {p q f α β y : ℝ → ℝ}
    {J : Set ℝ} (hJo : IsOpen J) (hJc : Convex ℝ J) {x₀ : ℝ} (hx₀ : x₀ ∈ J)
    (hf : ContinuousOn f J) (hpair : IsRecursiveIntegratingPairOn p q α β J)
    (hα : ∀ t ∈ J, α t ≠ 0) (hβ : ∀ t ∈ J, β t ≠ 0) :
    ODE.IsSecondOrderLinearSolOn (fun _ ↦ 1) p q f J y ↔
      ∃ C₁ C₂ : ℝ, EqOn y (secondOrderGeneralSol α β f x₀ C₁ C₂) J := by
  constructor
  · intro hy
    refine ⟨integratingFirstIntegral α β y x₀, y x₀ * β x₀ / α x₀, fun x hx ↦ ?_⟩
    exact eq_secondOrderGeneralSol_of_isSecondOrderLinearSolOn hJo hJc hx₀ hx hf hpair hα hβ hy
  · rintro ⟨C₁, C₂, hy⟩
    have hsol := isSecondOrderLinearSolOn_secondOrderGeneralSol hJo hJc hx₀ hf hpair hα hβ C₁ C₂
    refine ⟨fun x hx ↦ (hsol.1 x hx).congr_of_eventuallyEq
        (eventually_of_mem (hJo.mem_nhds hx) fun t ht ↦ hy ht), fun x hx ↦ ?_⟩
    have hev : y =ᶠ[𝓝 x] secondOrderGeneralSol α β f x₀ C₁ C₂ :=
      eventually_of_mem (hJo.mem_nhds hx) fun t ht ↦ hy ht
    have hd1 : deriv y x = deriv (secondOrderGeneralSol α β f x₀ C₁ C₂) x := hev.deriv_eq
    have hd2 : iteratedDeriv 2 y x =
        iteratedDeriv 2 (secondOrderGeneralSol α β f x₀ C₁ C₂) x := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
      exact hev.deriv.deriv_eq
    have hpt := hsol.2 x hx
    simp only [ODE.secondOrderLinearOp_apply] at hpt ⊢
    rw [hy hx, hd1, hd2]
    exact hpt

end GeneralSolution

/-! ### 4. Explicit `β(x)` and Reduction of `α` to `α'' - h α = 0` -/

section NormalFormReduction

/-- Explicit integrating factor `β(x) = exp(∫_{x₀}^x (p(t) / 2) dt)` solving `β' = β p / 2`. -/
noncomputable def betaFactor (p : ℝ → ℝ) (x₀ x : ℝ) : ℝ :=
  Real.exp (∫ t in x₀..x, p t / 2)

/-- Explicit defining formula for `betaFactor`. -/
theorem betaFactor_def (p : ℝ → ℝ) (x₀ : ℝ) :
    betaFactor p x₀ = fun x ↦ Real.exp (∫ t in x₀..x, p t / 2) := by
  rfl

/-- Pointwise evaluation of `betaFactor`. -/
@[simp, grind =]
theorem betaFactor_apply (p : ℝ → ℝ) (x₀ x : ℝ) :
    betaFactor p x₀ x = Real.exp (∫ t in x₀..x, p t / 2) := by
  rfl

/-- Normalization `betaFactor p x₀ x₀ = 1`. -/
theorem betaFactor_init (p : ℝ → ℝ) (x₀ : ℝ) : betaFactor p x₀ x₀ = 1 := by
  simp [betaFactor_apply]

/-- Strict positivity of `betaFactor`. -/
theorem betaFactor_pos (p : ℝ → ℝ) (x₀ x : ℝ) : 0 < betaFactor p x₀ x :=
  Real.exp_pos _

/-- Nonvanishing of `betaFactor`. -/
theorem betaFactor_ne_zero (p : ℝ → ℝ) (x₀ x : ℝ) : betaFactor p x₀ x ≠ 0 :=
  Real.exp_ne_zero _

/-- First derivative of `betaFactor p x₀` on an open interval `J` with `x₀ ∈ J` where `p` is
continuous. -/
theorem hasDerivAt_betaFactor {p : ℝ → ℝ} {J : Set ℝ} (hJo : IsOpen J) (hJc : Convex ℝ J)
    {x₀ x : ℝ} (hx₀ : x₀ ∈ J) (hx : x ∈ J) (hp : ContinuousOn p J) :
    HasDerivAt (betaFactor p x₀) (betaFactor p x₀ x * (p x / 2)) x := by
  have hint := hasDerivAt_intervalIntegral_of_open_convex hJo hJc hx₀ hx (hp.div_const 2)
  exact hint.exp

/-- `C²` regularity of `betaFactor p x₀` on an open interval `J` when `p` is `C¹` on `J`. -/
theorem contDiffAt_betaFactor {p : ℝ → ℝ} {J : Set ℝ} (hJo : IsOpen J) (hJc : Convex ℝ J)
    {x₀ x : ℝ} (hx₀ : x₀ ∈ J) (hx : x ∈ J) (hp : ∀ t ∈ J, ContDiffAt ℝ 1 p t) :
    ContDiffAt ℝ 2 (betaFactor p x₀) x := by
  have hp_cont : ContinuousOn p J := fun t ht ↦ (hp t ht).continuousAt.continuousWithinAt
  have hI_C2 : ContDiffAt ℝ 2 (fun s ↦ ∫ t in x₀..s, p t / 2) x :=
    contDiffAt_intervalIntegral_of_open_convex hJo hJc hx₀ hx (hp_cont.div_const 2)
      ((hp x hx).div_const 2)
  exact hI_C2.exp

/-- Second derivative of `betaFactor p x₀` on `J`:
`β''(x) = β(x) (p'(x) / 2 + p(x)² / 4)`. -/
theorem iteratedDeriv_two_betaFactor {p : ℝ → ℝ} {J : Set ℝ} (hJo : IsOpen J) (hJc : Convex ℝ J)
    {x₀ x : ℝ} (hx₀ : x₀ ∈ J) (hx : x ∈ J) (hp : ∀ t ∈ J, ContDiffAt ℝ 1 p t) :
    iteratedDeriv 2 (betaFactor p x₀) x =
      betaFactor p x₀ x * (deriv p x / 2 + p x ^ 2 / 4) := by
  have hp_cont : ContinuousOn p J := fun t ht ↦ (hp t ht).continuousAt.continuousWithinAt
  have hd_ev : deriv (betaFactor p x₀) =ᶠ[𝓝 x] fun t ↦ betaFactor p x₀ t * (p t / 2) := by
    filter_upwards [hJo.mem_nhds hx] with t ht
    exact (hasDerivAt_betaFactor hJo hJc hx₀ ht hp_cont).deriv
  have hβd := hasDerivAt_betaFactor hJo hJc hx₀ hx hp_cont
  have hpd := (hasDerivAt_of_contDiffAt_one (hp x hx)).div_const (2 : ℝ)
  have hd2 : HasDerivAt (fun t ↦ betaFactor p x₀ t * (p t / 2))
      (betaFactor p x₀ x * (p x / 2) * (p x / 2) + betaFactor p x₀ x * (deriv p x / 2)) x :=
    hβd.fun_mul hpd
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd_ev.deriv_eq, hd2.deriv]
  ring

/-- Auxiliary normal-form coefficient `h(x) = -q(x) + p'(x) / 2 + p(x)² / 4`. -/
noncomputable def riccatiAuxKernel (p q : ℝ → ℝ) (x : ℝ) : ℝ :=
  -q x + deriv p x / 2 + p x ^ 2 / 4

/-- Explicit defining formula for `riccatiAuxKernel`. -/
theorem riccatiAuxKernel_def (p q : ℝ → ℝ) :
    riccatiAuxKernel p q = fun x ↦ -q x + deriv p x / 2 + p x ^ 2 / 4 := by
  rfl

/-- Pointwise evaluation of `riccatiAuxKernel`. -/
@[simp, grind =]
theorem riccatiAuxKernel_apply (p q : ℝ → ℝ) (x : ℝ) :
    riccatiAuxKernel p q x = -q x + deriv p x / 2 + p x ^ 2 / 4 := by
  rfl

/-- **Normal-form equivalence for `α`**: if `β` is `C²` and nonvanishing on an open set `J`, `p`
is `C¹` on `J`, and `β' = β p / 2` on `J`, then `(α, β)` is a recursive integrating-factor pair
for `(p, q)` on `J` if and only if `α` is a `C²` solution of `α'' - h α = 0` on `J` with
`h = riccatiAuxKernel p q`. -/
theorem isRecursiveIntegratingPairOn_iff_secondOrderLinear {p q α β : ℝ → ℝ} {J : Set ℝ}
    (hJo : IsOpen J) (hp : ∀ x ∈ J, ContDiffAt ℝ 1 p x) (hβ_C2 : ∀ x ∈ J, ContDiffAt ℝ 2 β x)
    (hβ0 : ∀ x ∈ J, β x ≠ 0) (hβd : ∀ x ∈ J, deriv β x = β x * (p x / 2)) :
    IsRecursiveIntegratingPairOn p q α β J ↔
      ODE.IsSecondOrderLinearSolOn (fun _ ↦ 1) 0 (fun x ↦ -riccatiAuxKernel p q x) 0 J α := by
  have hβd2 : ∀ x ∈ J, iteratedDeriv 2 β x = β x * (deriv p x / 2 + p x ^ 2 / 4) := by
    intro x hx
    have hev : deriv β =ᶠ[𝓝 x] fun t ↦ β t * (p t / 2) := by
      filter_upwards [hJo.mem_nhds hx] with t ht
      exact hβd t ht
    have hβ_deriv : HasDerivAt β (β x * (p x / 2)) x := by
      rw [← hβd x hx]
      exact hasDerivAt_of_contDiffAt_two (hβ_C2 x hx)
    have hp_deriv : HasDerivAt (fun t ↦ p t / 2) (deriv p x / 2) x :=
      (hasDerivAt_of_contDiffAt_one (hp x hx)).div_const 2
    have hmul : HasDerivAt (fun t ↦ β t * (p t / 2))
        (β x * (p x / 2) * (p x / 2) + β x * (deriv p x / 2)) x :=
      hβ_deriv.fun_mul hp_deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq, hmul.deriv]
    ring
  constructor
  · rintro ⟨hC2, _, heq⟩
    refine ⟨fun x hx ↦ (hC2 x hx).1, fun x hx ↦ ?_⟩
    have hrel := heq x hx
    rw [hβd2 x hx] at hrel
    simp only [ODE.secondOrderLinearOp_apply, Pi.zero_apply, zero_mul, add_zero, one_mul,
      riccatiAuxKernel_apply]
    have hdiff : β x * (iteratedDeriv 2 α x + (-(-q x + deriv p x / 2 + p x ^ 2 / 4)) * α x) =
        0 := by
      linear_combination -hrel
    exact (mul_eq_zero.mp hdiff).resolve_left (hβ0 x hx)
  · rintro ⟨hα_C2, heq⟩
    refine ⟨fun x hx ↦ ⟨hα_C2 x hx, hβ_C2 x hx⟩, hβd, fun x hx ↦ ?_⟩
    have hrel := heq x hx
    simp only [ODE.secondOrderLinearOp_apply, Pi.zero_apply, zero_mul, add_zero, one_mul,
      riccatiAuxKernel_apply] at hrel
    rw [hβd2 x hx]
    linear_combination -β x * hrel

/-- Specialization of `isRecursiveIntegratingPairOn_iff_secondOrderLinear` to
`β = betaFactor p x₀`. -/
theorem isRecursiveIntegratingPairOn_betaFactor_iff {p q α : ℝ → ℝ} {J : Set ℝ}
    (hJo : IsOpen J) (hJc : Convex ℝ J) {x₀ : ℝ} (hx₀ : x₀ ∈ J)
    (hp : ∀ x ∈ J, ContDiffAt ℝ 1 p x) :
    IsRecursiveIntegratingPairOn p q α (betaFactor p x₀) J ↔
      ODE.IsSecondOrderLinearSolOn (fun _ ↦ 1) 0 (fun x ↦ -riccatiAuxKernel p q x) 0 J α := by
  have hp_cont : ContinuousOn p J := fun t ht ↦ (hp t ht).continuousAt.continuousWithinAt
  exact isRecursiveIntegratingPairOn_iff_secondOrderLinear hJo hp
    (fun x hx ↦ contDiffAt_betaFactor hJo hJc hx₀ hx hp)
    (fun x _ ↦ betaFactor_ne_zero p x₀ x)
    (fun x hx ↦ (hasDerivAt_betaFactor hJo hJc hx₀ hx hp_cont).deriv)

end NormalFormReduction

end Papers.arxiv_2502_20688
