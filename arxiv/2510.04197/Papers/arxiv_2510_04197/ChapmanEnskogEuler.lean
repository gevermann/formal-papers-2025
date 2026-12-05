module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. M. Strässle, S. A. Hosseini, I. V.
   Karlin, "Consistent kinetic modeling of compressible flows with variable Prandtl numbers:
   Double-distribution quasi-equilibrium approach", arXiv:2510.04197 (v2),
   https://arxiv.org/abs/2510.04197v2, DOI: https://doi.org/10.1103/jgwb-6493. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_04197.ChapmanEnskogCalculus
public import Papers.arxiv_2510_04197.ChapmanEnskogOrders
public import Papers.arxiv_2510_04197.MaxwellianMoments
public import Papers.arxiv_2510_04197.Model

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Chapman--Enskog Order-`ε¹` Compressible Euler Level and Auxiliary PDEs

Formalization of the compressible Euler recovery at order `ε¹` (`ce_order1_recovers_euler`) for
both energy splits `I`/`II` and all Prandtl regimes, together with the 6 auxiliary Euler-level
transport PDEs (`euler_{kineticEnergy,internalEnergy,pressure,velocity,pu,Eu}_transport`) from
Appendix B of Strässle, Hosseini, and Karlin (`_main.tex`,
`arXiv:2510.04197v2`, lines 1889--2090).
-/

public section
noncomputable section

open MeasureTheory Filter
open scoped InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2510_04197

/-! ### 1. Spacetime regularity and order-`ε¹` Euler equations (`_main.tex:1892-1929`) -/

/-- Spacetime `C¹`-regularity and positivity of `(ρ, T, u)` in `t₁` and `x` at `(t₁, t₂, x)`. -/
def IsCESpacetimeC1 {d : ℕ} (ρ T : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t₁ t₂ : ℝ) (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  0 < ρ (t₁, t₂, x) ∧ 0 < T (t₁, t₂, x) ∧
  DifferentiableAt ℝ (fun s ↦ ρ (s, t₂, x)) t₁ ∧ DifferentiableAt ℝ (fun y ↦ ρ (t₁, t₂, y)) x ∧
  DifferentiableAt ℝ (fun s ↦ T (s, t₂, x)) t₁ ∧ DifferentiableAt ℝ (fun y ↦ T (t₁, t₂, y)) x ∧
  DifferentiableAt ℝ (fun s ↦ u (s, t₂, x)) t₁ ∧ DifferentiableAt ℝ (fun y ↦ u (t₁, t₂, y)) x

theorem isCESpacetimeC1_iff {d : ℕ} (ρ T : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t₁ t₂ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    IsCESpacetimeC1 ρ T u t₁ t₂ x ↔
      0 < ρ (t₁, t₂, x) ∧ 0 < T (t₁, t₂, x) ∧
      DifferentiableAt ℝ (fun s ↦ ρ (s, t₂, x)) t₁ ∧
      DifferentiableAt ℝ (fun y ↦ ρ (t₁, t₂, y)) x ∧
      DifferentiableAt ℝ (fun s ↦ T (s, t₂, x)) t₁ ∧
      DifferentiableAt ℝ (fun y ↦ T (t₁, t₂, y)) x ∧
      DifferentiableAt ℝ (fun s ↦ u (s, t₂, x)) t₁ ∧
      DifferentiableAt ℝ (fun y ↦ u (t₁, t₂, y)) x := by rw [IsCESpacetimeC1.eq_1]

section SpacetimeC1API
variable {d : ℕ} {ρ T : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
  {u : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {t₁ t₂ : ℝ} {x : EuclideanSpace ℝ (Fin d)}
theorem IsCESpacetimeC1.pos_rho (h : IsCESpacetimeC1 ρ T u t₁ t₂ x) :
    0 < ρ (t₁, t₂, x) := ((isCESpacetimeC1_iff _ _ _ _ _ _).mp h).1
theorem IsCESpacetimeC1.pos_T (h : IsCESpacetimeC1 ρ T u t₁ t₂ x) :
    0 < T (t₁, t₂, x) := ((isCESpacetimeC1_iff _ _ _ _ _ _).mp h).2.1
theorem IsCESpacetimeC1.ne_rho (h : IsCESpacetimeC1 ρ T u t₁ t₂ x) :
    ρ (t₁, t₂, x) ≠ 0 := h.pos_rho.ne'
theorem IsCESpacetimeC1.diff_t1_rho (h : IsCESpacetimeC1 ρ T u t₁ t₂ x) :
    DifferentiableAt ℝ (fun s ↦ ρ (s, t₂, x)) t₁ := ((isCESpacetimeC1_iff _ _ _ _ _ _).mp h).2.2.1
theorem IsCESpacetimeC1.diff_x_rho (h : IsCESpacetimeC1 ρ T u t₁ t₂ x) :
    DifferentiableAt ℝ (fun y ↦ ρ (t₁, t₂, y)) x :=
  ((isCESpacetimeC1_iff _ _ _ _ _ _).mp h).2.2.2.1
theorem IsCESpacetimeC1.diff_t1_T (h : IsCESpacetimeC1 ρ T u t₁ t₂ x) :
    DifferentiableAt ℝ (fun s ↦ T (s, t₂, x)) t₁ :=
  ((isCESpacetimeC1_iff _ _ _ _ _ _).mp h).2.2.2.2.1
theorem IsCESpacetimeC1.diff_x_T (h : IsCESpacetimeC1 ρ T u t₁ t₂ x) :
    DifferentiableAt ℝ (fun y ↦ T (t₁, t₂, y)) x :=
  ((isCESpacetimeC1_iff _ _ _ _ _ _).mp h).2.2.2.2.2.1
theorem IsCESpacetimeC1.diff_t1_u (h : IsCESpacetimeC1 ρ T u t₁ t₂ x) :
    DifferentiableAt ℝ (fun s ↦ u (s, t₂, x)) t₁ :=
  ((isCESpacetimeC1_iff _ _ _ _ _ _).mp h).2.2.2.2.2.2.1
theorem IsCESpacetimeC1.diff_x_u (h : IsCESpacetimeC1 ρ T u t₁ t₂ x) :
    DifferentiableAt ℝ (fun y ↦ u (t₁, t₂, y)) x :=
  ((isCESpacetimeC1_iff _ _ _ _ _ _).mp h).2.2.2.2.2.2.2
theorem IsCESpacetimeC1.diff_t1_uCoord (h : IsCESpacetimeC1 ρ T u t₁ t₂ x) (α : Fin d) :
    DifferentiableAt ℝ (fun s ↦ u (s, t₂, x) α) t₁ :=
  ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) α).differentiableAt).comp t₁ h.diff_t1_u
theorem IsCESpacetimeC1.diff_x_uCoord (h : IsCESpacetimeC1 ρ T u t₁ t₂ x) (α : Fin d) :
    DifferentiableAt ℝ (fun y ↦ u (t₁, t₂, y) α) x :=
  ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) α).differentiableAt).comp x h.diff_x_u
theorem IsCESpacetimeC1.diff_t1_pressure (h : IsCESpacetimeC1 ρ T u t₁ t₂ x) (R : ℝ) :
    DifferentiableAt ℝ (fun s ↦ pressure (ρ (s, t₂, x)) R (T (s, t₂, x))) t₁ := by
  simp_rw [pressure_def]; exact (h.diff_t1_rho.mul_const R).mul h.diff_t1_T
theorem IsCESpacetimeC1.diff_x_pressure (h : IsCESpacetimeC1 ρ T u t₁ t₂ x) (R : ℝ) :
    DifferentiableAt ℝ (fun y ↦ pressure (ρ (t₁, t₂, y)) R (T (t₁, t₂, y))) x := by
  simp_rw [pressure_def]; exact (h.diff_x_rho.mul_const R).mul h.diff_x_T
theorem IsCESpacetimeC1.diff_t1_kineticEnergy (h : IsCESpacetimeC1 ρ T u t₁ t₂ x) :
    DifferentiableAt ℝ (fun s ↦ kineticEnergy (ρ (s, t₂, x)) (u (s, t₂, x))) t₁ := by
  rw [show (fun s ↦ kineticEnergy (ρ (s, t₂, x)) (u (s, t₂, x))) =
      fun s ↦ (1 / 2 : ℝ) * ρ (s, t₂, x) * ∑ γ : Fin d, u (s, t₂, x) γ ^ 2 from
    funext fun s ↦ by rw [kineticEnergy_def, EuclideanSpace.real_norm_sq_eq]]
  exact (h.diff_t1_rho.const_mul _).mul
    (DifferentiableAt.fun_sum fun γ _ ↦ (h.diff_t1_uCoord γ).pow 2)
theorem IsCESpacetimeC1.diff_x_kineticEnergy (h : IsCESpacetimeC1 ρ T u t₁ t₂ x) :
    DifferentiableAt ℝ (fun y ↦ kineticEnergy (ρ (t₁, t₂, y)) (u (t₁, t₂, y))) x := by
  rw [show (fun y ↦ kineticEnergy (ρ (t₁, t₂, y)) (u (t₁, t₂, y))) =
      fun y ↦ (1 / 2 : ℝ) * ρ (t₁, t₂, y) * ∑ γ : Fin d, u (t₁, t₂, y) γ ^ 2 from
    funext fun y ↦ by rw [kineticEnergy_def, EuclideanSpace.real_norm_sq_eq]]
  exact (h.diff_x_rho.const_mul _).mul
    (DifferentiableAt.fun_sum fun γ _ ↦ (h.diff_x_uCoord γ).pow 2)
theorem IsCESpacetimeC1.diff_t1_internalEnergy (h : IsCESpacetimeC1 ρ T u t₁ t₂ x) (Cᵥ : ℝ) :
    DifferentiableAt ℝ (fun s ↦ internalEnergy (ρ (s, t₂, x)) Cᵥ (T (s, t₂, x))) t₁ := by
  simp_rw [internalEnergy_def]; exact (h.diff_t1_rho.mul_const Cᵥ).mul h.diff_t1_T
theorem IsCESpacetimeC1.diff_x_internalEnergy (h : IsCESpacetimeC1 ρ T u t₁ t₂ x) (Cᵥ : ℝ) :
    DifferentiableAt ℝ (fun y ↦ internalEnergy (ρ (t₁, t₂, y)) Cᵥ (T (t₁, t₂, y))) x := by
  simp_rw [internalEnergy_def]; exact (h.diff_x_rho.mul_const Cᵥ).mul h.diff_x_T
theorem IsCESpacetimeC1.diff_t1_totalEnergy (h : IsCESpacetimeC1 ρ T u t₁ t₂ x) (Cᵥ : ℝ) :
    DifferentiableAt ℝ (fun s ↦ totalEnergy (ρ (s, t₂, x)) Cᵥ (T (s, t₂, x)) (u (s, t₂, x)))
      t₁ := by
  simp_rw [totalEnergy_eq_internal_add_kinetic]
  exact (h.diff_t1_internalEnergy Cᵥ).add h.diff_t1_kineticEnergy
theorem IsCESpacetimeC1.diff_x_totalEnergy (h : IsCESpacetimeC1 ρ T u t₁ t₂ x) (Cᵥ : ℝ) :
    DifferentiableAt ℝ (fun y ↦ totalEnergy (ρ (t₁, t₂, y)) Cᵥ (T (t₁, t₂, y)) (u (t₁, t₂, y)))
      x := by
  simp_rw [totalEnergy_eq_internal_add_kinetic]
  exact (h.diff_x_internalEnergy Cᵥ).add h.diff_x_kineticEnergy
end SpacetimeC1API

/-- Order-`ε¹` compressible Euler equations at `(t₁, t₂, x)` (`_main.tex:1892-1912`). -/
def SatisfiesEulerOrder1 {d : ℕ} (R Cᵥ : ℝ) (ρ T : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t₁ t₂ : ℝ) (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  dt1 ρ t₁ t₂ x + divVec (fun z α ↦ ρ z * u z α) t₁ t₂ x = 0 ∧
  (∀ β : Fin d, dt1 (fun z ↦ ρ z * u z β) t₁ t₂ x +
    divTensor (fun z α γ ↦ ρ z * u z α * u z γ +
      pressure (ρ z) R (T z) * (if α = γ then 1 else 0)) t₁ t₂ x β = 0) ∧
  dt1 (fun z ↦ totalEnergy (ρ z) Cᵥ (T z) (u z)) t₁ t₂ x +
    divVec (fun z α ↦ (totalEnergy (ρ z) Cᵥ (T z) (u z) + pressure (ρ z) R (T z)) * u z α)
      t₁ t₂ x = 0

theorem satisfiesEulerOrder1_iff {d : ℕ} (R Cᵥ : ℝ)
    (ρ T : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t₁ t₂ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    SatisfiesEulerOrder1 R Cᵥ ρ T u t₁ t₂ x ↔
      dt1 ρ t₁ t₂ x + divVec (fun z α ↦ ρ z * u z α) t₁ t₂ x = 0 ∧
      (∀ β : Fin d, dt1 (fun z ↦ ρ z * u z β) t₁ t₂ x +
        divTensor (fun z α γ ↦ ρ z * u z α * u z γ +
          pressure (ρ z) R (T z) * (if α = γ then 1 else 0)) t₁ t₂ x β = 0) ∧
      dt1 (fun z ↦ totalEnergy (ρ z) Cᵥ (T z) (u z)) t₁ t₂ x +
        divVec (fun z α ↦ (totalEnergy (ρ z) Cᵥ (T z) (u z) + pressure (ρ z) R (T z)) * u z α)
          t₁ t₂ x = 0 := by rw [SatisfiesEulerOrder1.eq_1]

section EulerAPI
variable {d : ℕ} {R Cᵥ : ℝ} {ρ T : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
  {u : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {t₁ t₂ : ℝ} {x : EuclideanSpace ℝ (Fin d)}
theorem SatisfiesEulerOrder1.continuity (h : SatisfiesEulerOrder1 R Cᵥ ρ T u t₁ t₂ x) :
    dt1 ρ t₁ t₂ x + divVec (fun z α ↦ ρ z * u z α) t₁ t₂ x = 0 :=
  ((satisfiesEulerOrder1_iff _ _ _ _ _ _ _ _).mp h).1
theorem SatisfiesEulerOrder1.momentum (h : SatisfiesEulerOrder1 R Cᵥ ρ T u t₁ t₂ x) (β : Fin d) :
    dt1 (fun z ↦ ρ z * u z β) t₁ t₂ x +
      divTensor (fun z α γ ↦ ρ z * u z α * u z γ +
        pressure (ρ z) R (T z) * (if α = γ then 1 else 0)) t₁ t₂ x β = 0 :=
  ((satisfiesEulerOrder1_iff _ _ _ _ _ _ _ _).mp h).2.1 β
theorem SatisfiesEulerOrder1.energy (h : SatisfiesEulerOrder1 R Cᵥ ρ T u t₁ t₂ x) :
    dt1 (fun z ↦ totalEnergy (ρ z) Cᵥ (T z) (u z)) t₁ t₂ x +
      divVec (fun z α ↦ (totalEnergy (ρ z) Cᵥ (T z) (u z) + pressure (ρ z) R (T z)) * u z α)
        t₁ t₂ x = 0 := ((satisfiesEulerOrder1_iff _ _ _ _ _ _ _ _).mp h).2.2
theorem SatisfiesEulerOrder1.momentum_expanded (hc1 : IsCESpacetimeC1 ρ T u t₁ t₂ x)
    (heul : SatisfiesEulerOrder1 R Cᵥ ρ T u t₁ t₂ x) (β : Fin d) :
    dt1 (fun z ↦ ρ z * u z β) t₁ t₂ x +
      divTensor (fun z α γ ↦ ρ z * u z α * u z γ) t₁ t₂ x β +
      dxCoord β (fun z ↦ pressure (ρ z) R (T z)) t₁ t₂ x = 0 := by
  have hm := heul.momentum β
  have hA : ∀ α γ : Fin d, DifferentiableAt ℝ (fun y ↦ ρ (t₁, t₂, y) * u (t₁, t₂, y) α *
      u (t₁, t₂, y) γ) x := fun α γ ↦
    (hc1.diff_x_rho.mul (hc1.diff_x_uCoord α)).mul (hc1.diff_x_uCoord γ)
  have hB : ∀ α γ : Fin d, DifferentiableAt ℝ (fun y ↦
      pressure (ρ (t₁, t₂, y)) R (T (t₁, t₂, y)) * (if α = γ then (1 : ℝ) else 0)) x := fun α γ ↦
    (hc1.diff_x_pressure R).mul_const (if α = γ then (1 : ℝ) else 0)
  rw [divTensor_add hA hB β, divTensor_pressure_diag (fun z ↦ pressure (ρ z) R (T z)) t₁ t₂ x β]
    at hm; linarith
end EulerAPI

/-- Helper integrating a kinetic balance equation against zero-moment collision perturbations. -/
theorem integral_balance_eq_zero {d : ℕ} (τ₁ τ₂ : ℝ)
    {A C D : EuclideanSpace ℝ (Fin d) → ℝ} {B : Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    (hA : Integrable A) (hB : ∀ α, Integrable (B α)) (hC : Integrable C) (hD : Integrable D)
    (hC0 : ∫ v, C v = 0) (hD0 : ∫ v, D v = 0)
    (heq : ∀ v, A v + ∑ α : Fin d, B α v = -(1 / τ₁) * C v + (1 / τ₁ - 1 / τ₂) * D v) :
    (∫ v, A v) + ∑ α : Fin d, ∫ v, B α v = 0 := by
  have hint := congr_arg (fun F : EuclideanSpace ℝ (Fin d) → ℝ ↦ ∫ v, F v) (funext heq)
  rwa [integral_add hA (integrable_finsetSum Finset.univ fun α _ ↦ hB α),
    integral_finsetSum Finset.univ fun α _ ↦ hB α,
    integral_add (hC.const_mul _) (hD.const_mul _), integral_const_mul, integral_const_mul,
    hC0, hD0, mul_zero, mul_zero, add_zero] at hint

/-- **Euler recovery at order `ε¹`** (`_main.tex:1889-1913`): for both energy splits `I` and `II`,
integrating the order-`ε¹` kinetic equations for `(f^{eq}, g^{eq})` with `HasCESolvabilityK`
recovers `SatisfiesEulerOrder1`. -/
theorem ce_order1_recovers_euler {d : ℕ} (split : EnergySplit) (Pr τ₁ τ₂ : ℝ)
    {R : ℝ} (hR : 0 < R) (Cᵥ : ℝ) (ρ T : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f₁ g₁ fStar₁ gStar₁ : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (t₁ t₂ : ℝ) (x : EuclideanSpace ℝ (Fin d)) (hc1 : IsCESpacetimeC1 ρ T u t₁ t₂ x)
    (hf1_eq : ∀ v, ceOrder1Eq τ₁ τ₂ (fun z w ↦ fEq d (ρ z) (u z) R (T z) w) f₁ fStar₁ t₁ t₂ x v)
    (hg1_eq : ∀ v, ceOrder1Eq τ₁ τ₂
      (fun z w ↦ gEq split d (ρ z) (u z) R Cᵥ (T z) w) g₁ gStar₁ t₁ t₂ x v)
    (hsol : HasCESolvabilityK split Pr (u (t₁, t₂, x))
      (f₁ (t₁, t₂, x)) (g₁ (t₁, t₂, x)) (fStar₁ (t₁, t₂, x)) (gStar₁ (t₁, t₂, x)))
    (hf1_int : Integrable (f₁ (t₁, t₂, x))) (hfS1_int : Integrable (fStar₁ (t₁, t₂, x)))
    (hvf1_int : Integrable (fun v ↦ f₁ (t₁, t₂, x) v • v))
    (hvfS1_int : Integrable (fun v ↦ fStar₁ (t₁, t₂, x) v • v))
    (he1_int : Integrable (energyIntegrand split (f₁ (t₁, t₂, x)) (g₁ (t₁, t₂, x))))
    (heS1_int : Integrable (energyIntegrand split (fStar₁ (t₁, t₂, x)) (gStar₁ (t₁, t₂, x))))
    (hdt_f : Integrable (fun v ↦ dt1 (fun z ↦ fEq d (ρ z) (u z) R (T z) v) t₁ t₂ x))
    (hdx_f : ∀ α, Integrable (fun v ↦
      v α * dxCoord α (fun z ↦ fEq d (ρ z) (u z) R (T z) v) t₁ t₂ x))
    (hdt_vf : ∀ β, Integrable (fun v ↦
      v β * dt1 (fun z ↦ fEq d (ρ z) (u z) R (T z) v) t₁ t₂ x))
    (hdx_vf : ∀ α β, Integrable (fun v ↦
      v α * v β * dxCoord α (fun z ↦ fEq d (ρ z) (u z) R (T z) v) t₁ t₂ x))
    (hdt_e : Integrable (fun v ↦ energyIntegrand split
      (fun w ↦ dt1 (fun z ↦ fEq d (ρ z) (u z) R (T z) w) t₁ t₂ x)
      (fun w ↦ dt1 (fun z ↦ gEq split d (ρ z) (u z) R Cᵥ (T z) w) t₁ t₂ x) v))
    (hdx_e : ∀ α, Integrable (fun v ↦ v α * energyIntegrand split
      (fun w ↦ dxCoord α (fun z ↦ fEq d (ρ z) (u z) R (T z) w) t₁ t₂ x)
      (fun w ↦ dxCoord α (fun z ↦ gEq split d (ρ z) (u z) R Cᵥ (T z) w) t₁ t₂ x) v))
    (hcomm_dt_f : ∫ v, dt1 (fun z ↦ fEq d (ρ z) (u z) R (T z) v) t₁ t₂ x =
      dt1 (fun z ↦ ∫ v, fEq d (ρ z) (u z) R (T z) v) t₁ t₂ x)
    (hcomm_dx_f : ∀ α, ∫ v, v α * dxCoord α (fun z ↦ fEq d (ρ z) (u z) R (T z) v) t₁ t₂ x =
      dxCoord α (fun z ↦ ∫ v, v α * fEq d (ρ z) (u z) R (T z) v) t₁ t₂ x)
    (hcomm_dt_vf : ∀ β, ∫ v, v β * dt1 (fun z ↦ fEq d (ρ z) (u z) R (T z) v) t₁ t₂ x =
      dt1 (fun z ↦ ∫ v, v β * fEq d (ρ z) (u z) R (T z) v) t₁ t₂ x)
    (hcomm_dx_vf : ∀ α β,
      ∫ v, v α * v β * dxCoord α (fun z ↦ fEq d (ρ z) (u z) R (T z) v) t₁ t₂ x =
        dxCoord α (fun z ↦ ∫ v, v α * v β * fEq d (ρ z) (u z) R (T z) v) t₁ t₂ x)
    (hcomm_dt_e : ∫ v, energyIntegrand split
        (fun w ↦ dt1 (fun z ↦ fEq d (ρ z) (u z) R (T z) w) t₁ t₂ x)
        (fun w ↦ dt1 (fun z ↦ gEq split d (ρ z) (u z) R Cᵥ (T z) w) t₁ t₂ x) v =
      dt1 (fun z ↦ ∫ v, energyIntegrand split
        (fEq d (ρ z) (u z) R (T z)) (gEq split d (ρ z) (u z) R Cᵥ (T z)) v) t₁ t₂ x)
    (hcomm_dx_e : ∀ α, ∫ v, v α * energyIntegrand split
        (fun w ↦ dxCoord α (fun z ↦ fEq d (ρ z) (u z) R (T z) w) t₁ t₂ x)
        (fun w ↦ dxCoord α (fun z ↦ gEq split d (ρ z) (u z) R Cᵥ (T z) w) t₁ t₂ x) v =
      dxCoord α (fun z ↦ ∫ v, v α * energyIntegrand split
        (fEq d (ρ z) (u z) R (T z)) (gEq split d (ρ z) (u z) R Cᵥ (T z)) v) t₁ t₂ x) :
    SatisfiesEulerOrder1 R Cᵥ ρ T u t₁ t₂ x := by
  have hT_t1 : ∀ᶠ s in 𝓝 t₁, 0 < T (s, t₂, x) :=
    hc1.diff_t1_T.continuousAt.eventually (Ioi_mem_nhds hc1.pos_T)
  have hT_x : ∀ᶠ y in 𝓝 x, 0 < T (t₁, t₂, y) :=
    hc1.diff_x_T.continuousAt.eventually (Ioi_mem_nhds hc1.pos_T)
  rw [hasCESolvabilityK_def] at hsol; rcases hsol with ⟨⟨hmS, hmK⟩, ⟨hpS, hpK⟩, ⟨heS, heK⟩, _⟩
  rw [satisfiesEulerOrder1_iff]; refine ⟨?_, fun β ↦ ?_, ?_⟩
  · have hbal := integral_balance_eq_zero τ₁ τ₂ hdt_f hdx_f hf1_int hfS1_int hmK hmS fun v ↦ by
      simpa [ceOrder1Eq_def, dirDeriv_apply] using hf1_eq v
    rw [hcomm_dt_f, dt1_congr_nhds (G := ρ) (hT_t1.mono fun s hs ↦ by
        dsimp only; rw [integral_fEq d (ρ (s, t₂, x)) (u (s, t₂, x)) hR hs])] at hbal
    simp_rw [hcomm_dx_f] at hbal
    rw [Finset.sum_congr rfl fun α _ ↦ dxCoord_congr_nhds α (G := fun z ↦ ρ z * u z α)
        (hT_x.mono fun y hy ↦ by
          dsimp only; rw [integral_coord_mul_fEq d (ρ (t₁, t₂, y)) (u (t₁, t₂, y)) hR hy α])]
      at hbal
    simpa only [divVec_apply] using hbal
  · have hvf1_c : Integrable (fun v ↦ v β * f₁ (t₁, t₂, x) v) :=
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) β).integrable_comp hvf1_int).congr
        (Eventually.of_forall fun v ↦ by simp [mul_comm])
    have hvfS1_c : Integrable (fun v ↦ v β * fStar₁ (t₁, t₂, x) v) :=
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) β).integrable_comp hvfS1_int).congr
        (Eventually.of_forall fun v ↦ by simp [mul_comm])
    have hbal := integral_balance_eq_zero τ₁ τ₂ (hdt_vf β) (fun α ↦ hdx_vf α β) hvf1_c hvfS1_c
        (integral_coord_mul_eq_zero_of_smul hvf1_int hpK β)
        (integral_coord_mul_eq_zero_of_smul hvfS1_int hpS β) fun v ↦ by
      have hv := (ceOrder1Eq_def _ _ _ _ _ _ _ _ _).mp (hf1_eq v); rw [dirDeriv_apply] at hv
      have hmul := congr_arg (v β * ·) hv; dsimp only at hmul
      rw [mul_add, Finset.mul_sum] at hmul
      have hsw : ∑ α : Fin d,
            v α * v β * dxCoord α (fun z ↦ fEq d (ρ z) (u z) R (T z) v) t₁ t₂ x =
          ∑ α : Fin d,
            v β * (v α * dxCoord α (fun z ↦ fEq d (ρ z) (u z) R (T z) v) t₁ t₂ x) :=
        Finset.sum_congr rfl fun α _ ↦ by ring
      linarith
    rw [hcomm_dt_vf β, dt1_congr_nhds (G := fun z ↦ ρ z * u z β) (hT_t1.mono fun s hs ↦ by
        dsimp only; rw [integral_coord_mul_fEq d (ρ (s, t₂, x)) (u (s, t₂, x)) hR hs β])] at hbal
    simp_rw [hcomm_dx_vf] at hbal
    rw [Finset.sum_congr rfl fun α _ ↦ dxCoord_congr_nhds α
        (G := fun z ↦ ρ z * u z α * u z β + pressure (ρ z) R (T z) * (if α = β then 1 else 0))
        (hT_x.mono fun y hy ↦ by
          dsimp only; rw [integral_coord2_mul_fEq d (ρ (t₁, t₂, y)) (u (t₁, t₂, y)) hR hy α β,
            pressure_def])] at hbal
    simpa only [divTensor_apply] using hbal
  · have hbal := integral_balance_eq_zero τ₁ τ₂ hdt_e hdx_e he1_int heS1_int heK heS fun v ↦ by
      have hf := (ceOrder1Eq_def _ _ _ _ _ _ _ _ _).mp (hf1_eq v)
      have hg := (ceOrder1Eq_def _ _ _ _ _ _ _ _ _).mp (hg1_eq v)
      rw [dirDeriv_apply] at hf hg; cases split
      · simp only [energyIntegrand_totalEnergy]; exact hg
      · simp only [energyIntegrand_internalNonTranslational]
        have hmul := congr_arg ((1 / 2 : ℝ) * ‖v‖ ^ 2 * ·) hf
        dsimp only at hmul; rw [mul_add, Finset.mul_sum] at hmul
        have hsw : ∑ α : Fin d, v α *
              (dxCoord α (fun z ↦ gEq .internalNonTranslational d (ρ z) (u z) R Cᵥ (T z) v)
                t₁ t₂ x + (1 / 2 : ℝ) * ‖v‖ ^ 2 *
                  dxCoord α (fun z ↦ fEq d (ρ z) (u z) R (T z) v) t₁ t₂ x) =
            (∑ α : Fin d, v α * dxCoord α
              (fun z ↦ gEq .internalNonTranslational d (ρ z) (u z) R Cᵥ (T z) v) t₁ t₂ x) +
              ∑ α : Fin d, (1 / 2 : ℝ) * ‖v‖ ^ 2 *
                (v α * dxCoord α (fun z ↦ fEq d (ρ z) (u z) R (T z) v) t₁ t₂ x) := by
          simp only [mul_add, Finset.sum_add_distrib]
          congr 1; exact Finset.sum_congr rfl fun α _ ↦ by ring
        linarith
    rw [hcomm_dt_e, dt1_congr_nhds (G := fun z ↦ totalEnergy (ρ z) Cᵥ (T z) (u z))
        (hT_t1.mono fun s hs ↦ by
          dsimp only
          rw [integral_energyIntegrand_eq split d (ρ (s, t₂, x)) (u (s, t₂, x)) hR Cᵥ hs])]
      at hbal
    simp_rw [hcomm_dx_e] at hbal
    rw [Finset.sum_congr rfl fun α _ ↦ dxCoord_congr_nhds α
        (G := fun z ↦ (totalEnergy (ρ z) Cᵥ (T z) (u z) + pressure (ρ z) R (T z)) * u z α)
        (hT_x.mono fun y hy ↦ by
          dsimp only; rw [integral_coord_mul_energyIntegrand_eq split d
            (ρ (t₁, t₂, y)) (u (t₁, t₂, y)) hR Cᵥ hy α, pressure_def]; ring)] at hbal
    simpa only [divVec_apply] using hbal

/-! ### 2. The 6 auxiliary Euler-level transport PDEs (`_main.tex:1933-2089`) -/

private lemma dt1_kineticEnergy_eq {d : ℕ} {ρ T : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {t₁ t₂ : ℝ} {x : EuclideanSpace ℝ (Fin d)} (hc1 : IsCESpacetimeC1 ρ T u t₁ t₂ x) :
    ∑ β : Fin d, u (t₁, t₂, x) β * dt1 (fun z ↦ ρ z * u z β) t₁ t₂ x =
      dt1 (fun z ↦ kineticEnergy (ρ z) (u z)) t₁ t₂ x +
        (1 / 2 : ℝ) * ‖u (t₁, t₂, x)‖ ^ 2 * dt1 ρ t₁ t₂ x := by
  let S : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ ∑ β : Fin d, u z β * u z β
  have hS_diff : DifferentiableAt ℝ (fun s ↦ S (s, t₂, x)) t₁ :=
    DifferentiableAt.fun_sum fun β _ ↦ (hc1.diff_t1_uCoord β).mul (hc1.diff_t1_uCoord β)
  have hdtS : dt1 S t₁ t₂ x =
      ∑ β : Fin d, 2 * (u (t₁, t₂, x) β * dt1 (fun z ↦ u z β) t₁ t₂ x) := by
    rw [dt1_sum Finset.univ fun β _ ↦ (hc1.diff_t1_uCoord β).mul (hc1.diff_t1_uCoord β)]
    exact Finset.sum_congr rfl fun β _ ↦ by
      rw [dt1_mul (hc1.diff_t1_uCoord β) (hc1.diff_t1_uCoord β)]; ring
  have hK : dt1 (fun z ↦ kineticEnergy (ρ z) (u z)) t₁ t₂ x =
      (1 / 2 : ℝ) * (dt1 ρ t₁ t₂ x * S (t₁, t₂, x) + ρ (t₁, t₂, x) * dt1 S t₁ t₂ x) := by
    rw [dt1_congr (G := fun z ↦ (1 / 2 : ℝ) * (ρ z * S z)) fun s ↦ by
        rw [kineticEnergy_def, EuclideanSpace.real_norm_sq_eq]; simp only [sq, S]; ring,
      dt1_const_mul _ (hc1.diff_t1_rho.mul hS_diff), dt1_mul hc1.diff_t1_rho hS_diff]
  have hL : ∑ β : Fin d, u (t₁, t₂, x) β * dt1 (fun z ↦ ρ z * u z β) t₁ t₂ x =
      dt1 ρ t₁ t₂ x * S (t₁, t₂, x) +
        ρ (t₁, t₂, x) * ∑ β : Fin d, u (t₁, t₂, x) β * dt1 (fun z ↦ u z β) t₁ t₂ x := by
    rw [show ∑ β : Fin d, u (t₁, t₂, x) β * dt1 (fun z ↦ ρ z * u z β) t₁ t₂ x =
        ∑ β : Fin d, (dt1 ρ t₁ t₂ x * (u (t₁, t₂, x) β * u (t₁, t₂, x) β) +
          ρ (t₁, t₂, x) * (u (t₁, t₂, x) β * dt1 (fun z ↦ u z β) t₁ t₂ x)) from
        Finset.sum_congr rfl fun β _ ↦ by
          rw [dt1_mul hc1.diff_t1_rho (hc1.diff_t1_uCoord β)]; ring,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hK, hL, hdtS, ← Finset.mul_sum, show ‖u (t₁, t₂, x)‖ ^ 2 = S (t₁, t₂, x) by
    rw [EuclideanSpace.real_norm_sq_eq]; simp only [sq, S]]; ring

private lemma div_kineticEnergy_eq {d : ℕ} {ρ T : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {t₁ t₂ : ℝ} {x : EuclideanSpace ℝ (Fin d)} (hc1 : IsCESpacetimeC1 ρ T u t₁ t₂ x) :
    ∑ β : Fin d, u (t₁, t₂, x) β * divTensor (fun z α γ ↦ ρ z * u z α * u z γ) t₁ t₂ x β =
      divVec (fun z α ↦ kineticEnergy (ρ z) (u z) * u z α) t₁ t₂ x +
        (1 / 2 : ℝ) * ‖u (t₁, t₂, x)‖ ^ 2 * divVec (fun z α ↦ ρ z * u z α) t₁ t₂ x := by
  let S : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ ∑ β : Fin d, u z β * u z β
  have hS_diff : DifferentiableAt ℝ (fun y ↦ S (t₁, t₂, y)) x :=
    DifferentiableAt.fun_sum fun β _ ↦ (hc1.diff_x_uCoord β).mul (hc1.diff_x_uCoord β)
  have hdxS : ∀ α, dxCoord α S t₁ t₂ x =
      ∑ β : Fin d, 2 * (u (t₁, t₂, x) β * dxCoord α (fun z ↦ u z β) t₁ t₂ x) := fun α ↦ by
    rw [dxCoord_sum α Finset.univ fun β _ ↦ (hc1.diff_x_uCoord β).mul (hc1.diff_x_uCoord β)]
    exact Finset.sum_congr rfl fun β _ ↦ by
      rw [dxCoord_mul α (hc1.diff_x_uCoord β) (hc1.diff_x_uCoord β)]; ring
  have hdiv_K : divVec (fun z α ↦ kineticEnergy (ρ z) (u z) * u z α) t₁ t₂ x =
      (1 / 2 : ℝ) * S (t₁, t₂, x) * divVec (fun z α ↦ ρ z * u z α) t₁ t₂ x +
        ∑ α : Fin d, ∑ β : Fin d, ρ (t₁, t₂, x) * u (t₁, t₂, x) α * u (t₁, t₂, x) β *
          dxCoord α (fun z ↦ u z β) t₁ t₂ x := by
    rw [divVec_apply, divVec_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hru : DifferentiableAt ℝ (fun y ↦ ρ (t₁, t₂, y) * u (t₁, t₂, y) α) x :=
      hc1.diff_x_rho.mul (hc1.diff_x_uCoord α)
    rw [dxCoord_congr α (G := fun z ↦ (1 / 2 : ℝ) * ((ρ z * u z α) * S z)) fun y ↦ by
        rw [kineticEnergy_def, EuclideanSpace.real_norm_sq_eq]; simp only [sq, S]; ring,
      dxCoord_const_mul α _ (hru.mul hS_diff), dxCoord_mul α hru hS_diff, hdxS α,
      mul_add, ← mul_assoc]
    congr 1; rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun β _ ↦ by ring
  have hL : ∑ β : Fin d, u (t₁, t₂, x) β *
        divTensor (fun z α γ ↦ ρ z * u z α * u z γ) t₁ t₂ x β =
      S (t₁, t₂, x) * divVec (fun z α ↦ ρ z * u z α) t₁ t₂ x +
        ∑ β : Fin d, ∑ α : Fin d, ρ (t₁, t₂, x) * u (t₁, t₂, x) α * u (t₁, t₂, x) β *
          dxCoord α (fun z ↦ u z β) t₁ t₂ x := by
    have hterm : ∀ β : Fin d, u (t₁, t₂, x) β *
          divTensor (fun z α γ ↦ ρ z * u z α * u z γ) t₁ t₂ x β =
        (u (t₁, t₂, x) β * u (t₁, t₂, x) β) * divVec (fun z α ↦ ρ z * u z α) t₁ t₂ x +
          ∑ α : Fin d, ρ (t₁, t₂, x) * u (t₁, t₂, x) α * u (t₁, t₂, x) β *
            dxCoord α (fun z ↦ u z β) t₁ t₂ x := fun β ↦ by
      rw [divTensor_mul_vec_outer hc1.diff_x_rho hc1.diff_x_uCoord β, advectVec_apply,
        mul_add, Finset.mul_sum]
      congr 1; · ring
      · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun α _ ↦ by ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul]; rfl
  rw [hL, hdiv_K, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun α β ↦ ρ (t₁, t₂, x) * u (t₁, t₂, x) α * u (t₁, t₂, x) β *
        dxCoord α (fun z ↦ u z β) t₁ t₂ x),
    show ‖u (t₁, t₂, x)‖ ^ 2 = S (t₁, t₂, x) by
      rw [EuclideanSpace.real_norm_sq_eq]; simp only [sq, S]]; ring

/-- Auxiliary Euler transport PDE 1 (`_main.tex:1975`): `∂_{t₁} K + ∇·(K u) + u · ∇p = 0`. -/
theorem euler_kineticEnergy_transport {d : ℕ} {R Cᵥ : ℝ}
    {ρ T : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {t₁ t₂ : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hc1 : IsCESpacetimeC1 ρ T u t₁ t₂ x) (heul : SatisfiesEulerOrder1 R Cᵥ ρ T u t₁ t₂ x) :
    dt1 (fun z ↦ kineticEnergy (ρ z) (u z)) t₁ t₂ x +
      divVec (fun z α ↦ kineticEnergy (ρ z) (u z) * u z α) t₁ t₂ x +
      dirDeriv (u (t₁, t₂, x)) (fun z ↦ pressure (ρ z) R (T z)) t₁ t₂ x = 0 := by
  have hsum : ∑ β : Fin d, u (t₁, t₂, x) β * (dt1 (fun z ↦ ρ z * u z β) t₁ t₂ x +
      divTensor (fun z α γ ↦ ρ z * u z α * u z γ) t₁ t₂ x β +
      dxCoord β (fun z ↦ pressure (ρ z) R (T z)) t₁ t₂ x) = 0 :=
    Finset.sum_eq_zero fun β _ ↦ by rw [heul.momentum_expanded hc1 β, mul_zero]
  simp_rw [mul_add, Finset.sum_add_distrib] at hsum
  rw [dt1_kineticEnergy_eq hc1, div_kineticEnergy_eq hc1, ← dirDeriv_apply] at hsum
  have hcont : (1 / 2 : ℝ) * ‖u (t₁, t₂, x)‖ ^ 2 * dt1 ρ t₁ t₂ x +
      (1 / 2 : ℝ) * ‖u (t₁, t₂, x)‖ ^ 2 * divVec (fun z α ↦ ρ z * u z α) t₁ t₂ x = 0 := by
    rw [← mul_add, heul.continuity, mul_zero]
  linarith

/-- Auxiliary Euler transport PDE 2 (`_main.tex:2000`): `∂_{t₁} U + ∇·(U u) + p (∇ · u) = 0`. -/
theorem euler_internalEnergy_transport {d : ℕ} {R Cᵥ : ℝ}
    {ρ T : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {t₁ t₂ : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hc1 : IsCESpacetimeC1 ρ T u t₁ t₂ x) (heul : SatisfiesEulerOrder1 R Cᵥ ρ T u t₁ t₂ x) :
    dt1 (fun z ↦ internalEnergy (ρ z) Cᵥ (T z)) t₁ t₂ x +
      divVec (fun z α ↦ internalEnergy (ρ z) Cᵥ (T z) * u z α) t₁ t₂ x +
      pressure (ρ (t₁, t₂, x)) R (T (t₁, t₂, x)) * divVec (fun z α ↦ u z α) t₁ t₂ x = 0 := by
  have hE := heul.energy
  have hdtE : dt1 (fun z ↦ totalEnergy (ρ z) Cᵥ (T z) (u z)) t₁ t₂ x =
      dt1 (fun z ↦ internalEnergy (ρ z) Cᵥ (T z)) t₁ t₂ x +
        dt1 (fun z ↦ kineticEnergy (ρ z) (u z)) t₁ t₂ x := by
    rw [dt1_congr (G := fun z ↦ internalEnergy (ρ z) Cᵥ (T z) + kineticEnergy (ρ z) (u z))
        fun s ↦ totalEnergy_eq_internal_add_kinetic _ _ _ _]
    exact dt1_add (hc1.diff_t1_internalEnergy Cᵥ) hc1.diff_t1_kineticEnergy
  have hdivE : divVec (fun z α ↦
        (totalEnergy (ρ z) Cᵥ (T z) (u z) + pressure (ρ z) R (T z)) * u z α) t₁ t₂ x =
      divVec (fun z α ↦ internalEnergy (ρ z) Cᵥ (T z) * u z α) t₁ t₂ x +
        divVec (fun z α ↦ kineticEnergy (ρ z) (u z) * u z α) t₁ t₂ x +
        divVec (fun z α ↦ pressure (ρ z) R (T z) * u z α) t₁ t₂ x := by
    rw [show (fun z α ↦ (totalEnergy (ρ z) Cᵥ (T z) (u z) + pressure (ρ z) R (T z)) * u z α) =
        fun z α ↦ (internalEnergy (ρ z) Cᵥ (T z) * u z α + kineticEnergy (ρ z) (u z) * u z α) +
          pressure (ρ z) R (T z) * u z α by
        ext z α; rw [totalEnergy_eq_internal_add_kinetic]; ring,
      divVec_add (fun α ↦ ((hc1.diff_x_internalEnergy Cᵥ).mul (hc1.diff_x_uCoord α)).add
          (hc1.diff_x_kineticEnergy.mul (hc1.diff_x_uCoord α)))
        (fun α ↦ (hc1.diff_x_pressure R).mul (hc1.diff_x_uCoord α)),
      divVec_add (fun α ↦ (hc1.diff_x_internalEnergy Cᵥ).mul (hc1.diff_x_uCoord α))
        (fun α ↦ hc1.diff_x_kineticEnergy.mul (hc1.diff_x_uCoord α))]
  have hdivP : divVec (fun z α ↦ pressure (ρ z) R (T z) * u z α) t₁ t₂ x =
      dirDeriv (u (t₁, t₂, x)) (fun z ↦ pressure (ρ z) R (T z)) t₁ t₂ x +
        pressure (ρ (t₁, t₂, x)) R (T (t₁, t₂, x)) * divVec (fun z α ↦ u z α) t₁ t₂ x := by
    rw [divVec_mul_vec (hc1.diff_x_pressure R) hc1.diff_x_uCoord, dirDeriv_apply]
  have hK := euler_kineticEnergy_transport hc1 heul; rw [hdtE, hdivE, hdivP] at hE; linarith

/-- Auxiliary Euler transport PDE 3 (`_main.tex:2010`):
`∂_{t₁} p + ∇·(p u) + (R / Cᵥ) p (∇ · u) = 0`. -/
theorem euler_pressure_transport {d : ℕ} {R Cᵥ : ℝ} (hCᵥ : Cᵥ ≠ 0)
    {ρ T : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {t₁ t₂ : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hc1 : IsCESpacetimeC1 ρ T u t₁ t₂ x) (heul : SatisfiesEulerOrder1 R Cᵥ ρ T u t₁ t₂ x) :
    dt1 (fun z ↦ pressure (ρ z) R (T z)) t₁ t₂ x +
      divVec (fun z α ↦ pressure (ρ z) R (T z) * u z α) t₁ t₂ x +
      (R / Cᵥ) * pressure (ρ (t₁, t₂, x)) R (T (t₁, t₂, x)) *
        divVec (fun z α ↦ u z α) t₁ t₂ x = 0 := by
  have hpU : ∀ z, pressure (ρ z) R (T z) = (R / Cᵥ) * internalEnergy (ρ z) Cᵥ (T z) := fun z ↦ by
    rw [pressure_def, internalEnergy_def]; field_simp [hCᵥ]
  have hdtp : dt1 (fun z ↦ pressure (ρ z) R (T z)) t₁ t₂ x =
      (R / Cᵥ) * dt1 (fun z ↦ internalEnergy (ρ z) Cᵥ (T z)) t₁ t₂ x := by
    rw [dt1_congr (G := fun z ↦ (R / Cᵥ) * internalEnergy (ρ z) Cᵥ (T z)) fun s ↦ hpU (s, t₂, x)]
    exact dt1_const_mul (R / Cᵥ) (hc1.diff_t1_internalEnergy Cᵥ)
  have hdivp : divVec (fun z α ↦ pressure (ρ z) R (T z) * u z α) t₁ t₂ x =
      (R / Cᵥ) * divVec (fun z α ↦ internalEnergy (ρ z) Cᵥ (T z) * u z α) t₁ t₂ x := by
    rw [show (fun z α ↦ pressure (ρ z) R (T z) * u z α) =
        fun z α ↦ (R / Cᵥ) * (internalEnergy (ρ z) Cᵥ (T z) * u z α) by
        ext z α; rw [hpU z]; ring]
    exact divVec_const_mul (R / Cᵥ) fun α ↦
      (hc1.diff_x_internalEnergy Cᵥ).mul (hc1.diff_x_uCoord α)
  have hmul := congr_arg ((R / Cᵥ) * ·) (euler_internalEnergy_transport hc1 heul)
  dsimp only at hmul; rw [hdtp, hdivp]; linarith

/-- Auxiliary Euler transport PDE 4 (`_main.tex:2036`):
`∂_{t₁}(u_β) + ∑ α, u_α ∂_α(u_β) + (1 / ρ) ∂_β p = 0`. -/
theorem euler_velocity_transport {d : ℕ} {R Cᵥ : ℝ}
    {ρ T : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {t₁ t₂ : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hc1 : IsCESpacetimeC1 ρ T u t₁ t₂ x) (heul : SatisfiesEulerOrder1 R Cᵥ ρ T u t₁ t₂ x)
    (β : Fin d) : dt1 (fun z ↦ u z β) t₁ t₂ x + advectVec (u (t₁, t₂, x)) u t₁ t₂ x β +
      (1 / ρ (t₁, t₂, x)) * dxCoord β (fun z ↦ pressure (ρ z) R (T z)) t₁ t₂ x = 0 := by
  have hm := heul.momentum_expanded hc1 β
  rw [dt1_mul hc1.diff_t1_rho (hc1.diff_t1_uCoord β),
    divTensor_mul_vec_outer hc1.diff_x_rho hc1.diff_x_uCoord β] at hm
  have hcont : dt1 ρ t₁ t₂ x * u (t₁, t₂, x) β +
      divVec (fun z α ↦ ρ z * u z α) t₁ t₂ x * u (t₁, t₂, x) β = 0 := by
    rw [← add_mul, heul.continuity, zero_mul]
  have hscaled : ρ (t₁, t₂, x) * (dt1 (fun z ↦ u z β) t₁ t₂ x +
      advectVec (u (t₁, t₂, x)) u t₁ t₂ x β) +
      dxCoord β (fun z ↦ pressure (ρ z) R (T z)) t₁ t₂ x = 0 := by linarith
  have hne : ρ (t₁, t₂, x) ≠ 0 := hc1.ne_rho
  have hdivρ := congr_arg ((1 / ρ (t₁, t₂, x)) * ·) hscaled; dsimp only at hdivρ
  calc dt1 (fun z ↦ u z β) t₁ t₂ x + advectVec (u (t₁, t₂, x)) u t₁ t₂ x β +
        (1 / ρ (t₁, t₂, x)) * dxCoord β (fun z ↦ pressure (ρ z) R (T z)) t₁ t₂ x
      = (1 / ρ (t₁, t₂, x)) * (ρ (t₁, t₂, x) * (dt1 (fun z ↦ u z β) t₁ t₂ x +
          advectVec (u (t₁, t₂, x)) u t₁ t₂ x β) +
          dxCoord β (fun z ↦ pressure (ρ z) R (T z)) t₁ t₂ x) := by field_simp [hne]
    _ = 0 := by rw [hdivρ, mul_zero]

/-- Auxiliary Euler transport PDE 5 (`_main.tex:2057`):
`∂_{t₁}(p u_β) + ∑ α, ∂_α(p u_α u_β) + (p / ρ) ∂_β p + (R / Cᵥ) p u_β (∇ · u) = 0`. -/
theorem euler_pu_transport {d : ℕ} {R Cᵥ : ℝ} (hCᵥ : Cᵥ ≠ 0)
    {ρ T : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {t₁ t₂ : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hc1 : IsCESpacetimeC1 ρ T u t₁ t₂ x) (heul : SatisfiesEulerOrder1 R Cᵥ ρ T u t₁ t₂ x)
    (β : Fin d) : dt1 (fun z ↦ pressure (ρ z) R (T z) * u z β) t₁ t₂ x +
      divTensor (fun z α γ ↦ pressure (ρ z) R (T z) * u z α * u z γ) t₁ t₂ x β +
      (pressure (ρ (t₁, t₂, x)) R (T (t₁, t₂, x)) / ρ (t₁, t₂, x)) *
        dxCoord β (fun z ↦ pressure (ρ z) R (T z)) t₁ t₂ x +
      (R / Cᵥ) * pressure (ρ (t₁, t₂, x)) R (T (t₁, t₂, x)) * u (t₁, t₂, x) β *
        divVec (fun z α ↦ u z α) t₁ t₂ x = 0 := by
  have hmul1 := congr_arg (u (t₁, t₂, x) β * ·) (euler_pressure_transport hCᵥ hc1 heul)
  have hmul2 := congr_arg (pressure (ρ (t₁, t₂, x)) R (T (t₁, t₂, x)) * ·)
    (euler_velocity_transport hc1 heul β)
  dsimp only at hmul1 hmul2
  rw [dt1_mul (hc1.diff_t1_pressure R) (hc1.diff_t1_uCoord β),
    divTensor_mul_vec_outer (hc1.diff_x_pressure R) hc1.diff_x_uCoord β]
  simp only [div_eq_mul_inv, one_mul] at hmul1 hmul2 ⊢; linarith

/-- Auxiliary Euler transport PDE 6 (`_main.tex:2082`):
`∂_{t₁}(E u_β) + ∑ α, ∂_α((E + p) u_α u_β) + (E / ρ) ∂_β p - p ∑ α, u_α ∂_α(u_β) = 0`. -/
theorem euler_Eu_transport {d : ℕ} {R Cᵥ : ℝ}
    {ρ T : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {t₁ t₂ : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hc1 : IsCESpacetimeC1 ρ T u t₁ t₂ x) (heul : SatisfiesEulerOrder1 R Cᵥ ρ T u t₁ t₂ x)
    (β : Fin d) : dt1 (fun z ↦ totalEnergy (ρ z) Cᵥ (T z) (u z) * u z β) t₁ t₂ x +
      divTensor (fun z α γ ↦
        (totalEnergy (ρ z) Cᵥ (T z) (u z) + pressure (ρ z) R (T z)) * u z α * u z γ) t₁ t₂ x β +
      (totalEnergy (ρ (t₁, t₂, x)) Cᵥ (T (t₁, t₂, x)) (u (t₁, t₂, x)) / ρ (t₁, t₂, x)) *
        dxCoord β (fun z ↦ pressure (ρ z) R (T z)) t₁ t₂ x -
      pressure (ρ (t₁, t₂, x)) R (T (t₁, t₂, x)) * advectVec (u (t₁, t₂, x)) u t₁ t₂ x β = 0 := by
  have hmul1 := congr_arg (u (t₁, t₂, x) β * ·) heul.energy
  have hmul2 := congr_arg (totalEnergy (ρ (t₁, t₂, x)) Cᵥ (T (t₁, t₂, x)) (u (t₁, t₂, x)) * ·)
    (euler_velocity_transport hc1 heul β)
  dsimp only at hmul1 hmul2
  rw [dt1_mul (hc1.diff_t1_totalEnergy Cᵥ) (hc1.diff_t1_uCoord β),
    divTensor_mul_vec_outer ((hc1.diff_x_totalEnergy Cᵥ).add (hc1.diff_x_pressure R))
      hc1.diff_x_uCoord β]
  simp only [div_eq_mul_inv, one_mul] at hmul2 ⊢; linarith

end Papers.arxiv_2510_04197
