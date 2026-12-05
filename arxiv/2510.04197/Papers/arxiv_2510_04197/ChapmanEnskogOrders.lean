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
public import Papers.arxiv_2510_04197.MaxwellianMoments
public import Papers.arxiv_2510_04197.Model

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Chapman--Enskog Order Equations, $H$-Theorem Equilibrium, and Order-`k` Solvability

Formalization of the order `ε⁰`, `ε¹`, and `ε²` Chapman--Enskog expansion equations
(`\label{Eq:CE_Eq_orders_0}`, `_main.tex:1748-1756`; `\label{Eq:CE_Eq_orders_1}`,
`_main.tex:1758-1763`; `\label{Eq:CE_Eq_orders_2}`, `_main.tex:1765-1770`), the order-`ε⁰`
$H$-theorem equilibrium characterization (`ceOrder0_eq_of_h_theorem`, `_main.tex:1777-1781`),
order-`k > 0` solvability conditions (`HasCESolvabilityK`, `_main.tex:1784-1887`), and the
Split-`II` `Pr < 1` solvability discrepancy (`ceSolvability_splitII_pr_lt_one_disproof`,
`_main.tex:1838`) from Appendix B of Strässle, Hosseini, and Karlin
(`_main.tex`, `arXiv:2510.04197v2`, lines 1746--1888).
-/

public section
noncomputable section

open MeasureTheory Filter
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2510_04197

section ExpansionOrders
variable {d : ℕ}

/-- Quadratic-in-`ε` ansatz `a₀ + ε * a₁ + ε ^ 2 * a₂`. -/
def poly2 (a₀ a₁ a₂ ε : ℝ) : ℝ := a₀ + ε * a₁ + ε ^ 2 * a₂
theorem poly2_def (a₀ a₁ a₂ : ℝ) : poly2 a₀ a₁ a₂ = fun ε ↦ a₀ + ε * a₁ + ε ^ 2 * a₂ := by
  ext ε; exact poly2.eq_1 a₀ a₁ a₂ ε
@[simp, grind =] theorem poly2_apply (a₀ a₁ a₂ ε : ℝ) :
    poly2 a₀ a₁ a₂ ε = a₀ + ε * a₁ + ε ^ 2 * a₂ := poly2.eq_1 a₀ a₁ a₂ ε

/-- Order-`ε⁰` left-hand side (`0`). -/
def ceOrder0LHS : ℝ := 0
theorem ceOrder0LHS_def : ceOrder0LHS = 0 := ceOrder0LHS.eq_1

/-- Order-`ε⁰` BGK-perturbation collision RHS
`(1/τ₁)(f^{eq}-f⁽⁰⁾) + (1/τ₁-1/τ₂)(f*⁽⁰⁾-f^{eq})` (`_main.tex:1748-1756`). -/
def ceOrder0RHS (τ₁ τ₂ : ℝ) (fEquil fStar0 f0 : EuclideanSpace ℝ (Fin d) → ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / τ₁) * (fEquil v - f0 v) + (1 / τ₁ - 1 / τ₂) * (fStar0 v - fEquil v)
theorem ceOrder0RHS_def (τ₁ τ₂ : ℝ) (fEquil fStar0 f0 : EuclideanSpace ℝ (Fin d) → ℝ) :
    ceOrder0RHS τ₁ τ₂ fEquil fStar0 f0 = fun v ↦
      (1 / τ₁) * (fEquil v - f0 v) + (1 / τ₁ - 1 / τ₂) * (fStar0 v - fEquil v) := by
  ext v; exact ceOrder0RHS.eq_1 τ₁ τ₂ fEquil fStar0 f0 v
@[simp, grind =] theorem ceOrder0RHS_apply (τ₁ τ₂ : ℝ)
    (fEquil fStar0 f0 : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    ceOrder0RHS τ₁ τ₂ fEquil fStar0 f0 v =
      (1 / τ₁) * (fEquil v - f0 v) + (1 / τ₁ - 1 / τ₂) * (fStar0 v - fEquil v) :=
  ceOrder0RHS.eq_1 τ₁ τ₂ fEquil fStar0 f0 v

/-- Serial order-`ε⁰` collision RHS (`_main.tex:1748-1756`):
`-(1 / τ₁) * (f⁽⁰⁾ - f*⁽⁰⁾) - (1 / τ₂) * (f*⁽⁰⁾ - f^{eq})`. -/
def ceOrder0SerialRHS (τ₁ τ₂ : ℝ) (fEquil fStar0 f0 : EuclideanSpace ℝ (Fin d) → ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -(1 / τ₁) * (f0 v - fStar0 v) - (1 / τ₂) * (fStar0 v - fEquil v)
theorem ceOrder0SerialRHS_def (τ₁ τ₂ : ℝ) (fEquil fStar0 f0 : EuclideanSpace ℝ (Fin d) → ℝ) :
    ceOrder0SerialRHS τ₁ τ₂ fEquil fStar0 f0 = fun v ↦
      -(1 / τ₁) * (f0 v - fStar0 v) - (1 / τ₂) * (fStar0 v - fEquil v) := by
  ext v; exact ceOrder0SerialRHS.eq_1 τ₁ τ₂ fEquil fStar0 f0 v
@[simp, grind =] theorem ceOrder0SerialRHS_apply (τ₁ τ₂ : ℝ)
    (fEquil fStar0 f0 : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    ceOrder0SerialRHS τ₁ τ₂ fEquil fStar0 f0 v =
      -(1 / τ₁) * (f0 v - fStar0 v) - (1 / τ₂) * (fStar0 v - fEquil v) :=
  ceOrder0SerialRHS.eq_1 τ₁ τ₂ fEquil fStar0 f0 v

/-- Exact algebraic equivalence between the `v2` serial order-`ε⁰` RHS
(`\label{Eq:CE_Eq_orders_0}`, `_main.tex:1748-1756`) and `ceOrder0RHS`. -/
theorem ceOrder0SerialRHS_eq_ceOrder0RHS (τ₁ τ₂ : ℝ)
    (fEquil fStar0 f0 : EuclideanSpace ℝ (Fin d) → ℝ) :
    ceOrder0SerialRHS τ₁ τ₂ fEquil fStar0 f0 = ceOrder0RHS τ₁ τ₂ fEquil fStar0 f0 := by
  ext v; rw [ceOrder0SerialRHS_apply, ceOrder0RHS_apply]; ring

/-- Exact equivalence between `ceOrder0SerialRHS` and `qeCollisionOp`. -/
theorem ceOrder0SerialRHS_eq_qeCollisionOp (τ₁ τ₂ : ℝ)
    (fEquil fStar0 f0 : EuclideanSpace ℝ (Fin d) → ℝ) :
    ceOrder0SerialRHS τ₁ τ₂ fEquil fStar0 f0 = qeCollisionOp τ₁ τ₂ fEquil fStar0 f0 := by
  ext v; rw [ceOrder0SerialRHS_apply, qeCollisionOp_apply]; ring

/-- Order-`ε⁰` collision balance equation (`_main.tex:1748-1756`). -/
def ceOrder0Repaired (τ₁ τ₂ : ℝ) (fEquil fStar0 f0 : EuclideanSpace ℝ (Fin d) → ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : Prop :=
  (1 / τ₁) * (fEquil v - f0 v) + (1 / τ₁ - 1 / τ₂) * (fStar0 v - fEquil v) = 0
@[simp, grind =] theorem ceOrder0Repaired_iff (τ₁ τ₂ : ℝ)
    (fEquil fStar0 f0 : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    ceOrder0Repaired τ₁ τ₂ fEquil fStar0 f0 v ↔
      (1 / τ₁) * (fEquil v - f0 v) + (1 / τ₁ - 1 / τ₂) * (fStar0 v - fEquil v) = 0 := by
  rw [ceOrder0Repaired.eq_1]
theorem ceOrder0RHS_eq_zero_iff (τ₁ τ₂ : ℝ) (fEquil fStar0 f0 : EuclideanSpace ℝ (Fin d) → ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    ceOrder0RHS τ₁ τ₂ fEquil fStar0 f0 v = 0 ↔ ceOrder0Repaired τ₁ τ₂ fEquil fStar0 f0 v := by
  rw [ceOrder0RHS_apply, ceOrder0Repaired_iff]

/-- Equivalence between vanishing of `ceOrder0SerialRHS` and vanishing of `ceOrder0RHS`. -/
theorem ceOrder0SerialRHS_eq_zero_iff (τ₁ τ₂ : ℝ)
    (fEquil fStar0 f0 : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    ceOrder0SerialRHS τ₁ τ₂ fEquil fStar0 f0 v = 0 ↔
      ceOrder0RHS τ₁ τ₂ fEquil fStar0 f0 v = 0 := by
  rw [ceOrder0SerialRHS_eq_ceOrder0RHS]

/-- Order-`ε¹` streaming left-hand side `∂_{t₁} f⁽⁰⁾ + v · ∇ f⁽⁰⁾`. -/
def ceOrder1LHS (f₀ : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (t₁ t₂ : ℝ) (x v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  dt1 (fun z ↦ f₀ z v) t₁ t₂ x + dirDeriv v (fun z ↦ f₀ z v) t₁ t₂ x
theorem ceOrder1LHS_def
    (f₀ : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    ceOrder1LHS f₀ = fun t₁ t₂ x v ↦
      dt1 (fun z ↦ f₀ z v) t₁ t₂ x + dirDeriv v (fun z ↦ f₀ z v) t₁ t₂ x := by
  ext t₁ t₂ x v; exact ceOrder1LHS.eq_1 f₀ t₁ t₂ x v
@[simp, grind =] theorem ceOrder1LHS_apply
    (f₀ : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (t₁ t₂ : ℝ) (x v : EuclideanSpace ℝ (Fin d)) : ceOrder1LHS f₀ t₁ t₂ x v =
      dt1 (fun z ↦ f₀ z v) t₁ t₂ x + dirDeriv v (fun z ↦ f₀ z v) t₁ t₂ x :=
  ceOrder1LHS.eq_1 f₀ t₁ t₂ x v

/-- Order-`ε¹` collision right-hand side `-(1 / τ₁) f⁽¹⁾ + (1 / τ₁ - 1 / τ₂) f*⁽¹⁾`. -/
def ceOrder1RHS (τ₁ τ₂ : ℝ) (fStar₁ f₁ : EuclideanSpace ℝ (Fin d) → ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : ℝ := -(1 / τ₁) * f₁ v + (1 / τ₁ - 1 / τ₂) * fStar₁ v
theorem ceOrder1RHS_def (τ₁ τ₂ : ℝ) (fStar₁ f₁ : EuclideanSpace ℝ (Fin d) → ℝ) :
    ceOrder1RHS τ₁ τ₂ fStar₁ f₁ = fun v ↦ -(1 / τ₁) * f₁ v + (1 / τ₁ - 1 / τ₂) * fStar₁ v := by
  ext v; exact ceOrder1RHS.eq_1 τ₁ τ₂ fStar₁ f₁ v
@[simp, grind =] theorem ceOrder1RHS_apply (τ₁ τ₂ : ℝ) (fStar₁ f₁ : EuclideanSpace ℝ (Fin d) → ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : ceOrder1RHS τ₁ τ₂ fStar₁ f₁ v =
      -(1 / τ₁) * f₁ v + (1 / τ₁ - 1 / τ₂) * fStar₁ v :=
  ceOrder1RHS.eq_1 τ₁ τ₂ fStar₁ f₁ v

/-- Order-`ε¹` kinetic equation (`_main.tex:1758-1763`). -/
def ceOrder1Eq (τ₁ τ₂ : ℝ)
    (f₀ f₁ fStar₁ : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (t₁ t₂ : ℝ) (x v : EuclideanSpace ℝ (Fin d)) : Prop :=
  ceOrder1LHS f₀ t₁ t₂ x v = ceOrder1RHS τ₁ τ₂ (fStar₁ (t₁, t₂, x)) (f₁ (t₁, t₂, x)) v
theorem ceOrder1Eq_def (τ₁ τ₂ : ℝ)
    (f₀ f₁ fStar₁ : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (t₁ t₂ : ℝ) (x v : EuclideanSpace ℝ (Fin d)) :
    ceOrder1Eq τ₁ τ₂ f₀ f₁ fStar₁ t₁ t₂ x v ↔
      dt1 (fun z ↦ f₀ z v) t₁ t₂ x + dirDeriv v (fun z ↦ f₀ z v) t₁ t₂ x =
        -(1 / τ₁) * f₁ (t₁, t₂, x) v + (1 / τ₁ - 1 / τ₂) * fStar₁ (t₁, t₂, x) v := by
  rw [ceOrder1Eq.eq_1, ceOrder1LHS_apply, ceOrder1RHS_apply]

/-- Order-`ε²` streaming left-hand side `∂_{t₁} f⁽¹⁾ + v · ∇ f⁽¹⁾ + ∂_{t₂} f⁽⁰⁾`. -/
def ceOrder2LHS (f₀ f₁ : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (t₁ t₂ : ℝ) (x v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  dt1 (fun z ↦ f₁ z v) t₁ t₂ x + dirDeriv v (fun z ↦ f₁ z v) t₁ t₂ x +
    dt2 (fun z ↦ f₀ z v) t₁ t₂ x
theorem ceOrder2LHS_def
    (f₀ f₁ : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    ceOrder2LHS f₀ f₁ = fun t₁ t₂ x v ↦ dt1 (fun z ↦ f₁ z v) t₁ t₂ x +
      dirDeriv v (fun z ↦ f₁ z v) t₁ t₂ x + dt2 (fun z ↦ f₀ z v) t₁ t₂ x := by
  ext t₁ t₂ x v; exact ceOrder2LHS.eq_1 f₀ f₁ t₁ t₂ x v
@[simp, grind =] theorem ceOrder2LHS_apply
    (f₀ f₁ : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (t₁ t₂ : ℝ) (x v : EuclideanSpace ℝ (Fin d)) : ceOrder2LHS f₀ f₁ t₁ t₂ x v =
      dt1 (fun z ↦ f₁ z v) t₁ t₂ x + dirDeriv v (fun z ↦ f₁ z v) t₁ t₂ x +
        dt2 (fun z ↦ f₀ z v) t₁ t₂ x := ceOrder2LHS.eq_1 f₀ f₁ t₁ t₂ x v

/-- Order-`ε²` collision right-hand side `-(1 / τ₁) f⁽²⁾ + (1 / τ₁ - 1 / τ₂) f*⁽²⁾`. -/
def ceOrder2RHS (τ₁ τ₂ : ℝ) (fStar₂ f₂ : EuclideanSpace ℝ (Fin d) → ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : ℝ := -(1 / τ₁) * f₂ v + (1 / τ₁ - 1 / τ₂) * fStar₂ v
theorem ceOrder2RHS_def (τ₁ τ₂ : ℝ) (fStar₂ f₂ : EuclideanSpace ℝ (Fin d) → ℝ) :
    ceOrder2RHS τ₁ τ₂ fStar₂ f₂ = fun v ↦ -(1 / τ₁) * f₂ v + (1 / τ₁ - 1 / τ₂) * fStar₂ v := by
  ext v; exact ceOrder2RHS.eq_1 τ₁ τ₂ fStar₂ f₂ v
@[simp, grind =] theorem ceOrder2RHS_apply (τ₁ τ₂ : ℝ) (fStar₂ f₂ : EuclideanSpace ℝ (Fin d) → ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : ceOrder2RHS τ₁ τ₂ fStar₂ f₂ v =
      -(1 / τ₁) * f₂ v + (1 / τ₁ - 1 / τ₂) * fStar₂ v := ceOrder2RHS.eq_1 τ₁ τ₂ fStar₂ f₂ v

/-- Order-`ε²` kinetic equation (`_main.tex:1765-1770`). -/
def ceOrder2Eq (τ₁ τ₂ : ℝ)
    (f₀ f₁ f₂ fStar₂ : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (t₁ t₂ : ℝ) (x v : EuclideanSpace ℝ (Fin d)) : Prop :=
  ceOrder2LHS f₀ f₁ t₁ t₂ x v = ceOrder2RHS τ₁ τ₂ (fStar₂ (t₁, t₂, x)) (f₂ (t₁, t₂, x)) v
theorem ceOrder2Eq_def (τ₁ τ₂ : ℝ)
    (f₀ f₁ f₂ fStar₂ : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (t₁ t₂ : ℝ) (x v : EuclideanSpace ℝ (Fin d)) :
    ceOrder2Eq τ₁ τ₂ f₀ f₁ f₂ fStar₂ t₁ t₂ x v ↔
      dt1 (fun z ↦ f₁ z v) t₁ t₂ x + dirDeriv v (fun z ↦ f₁ z v) t₁ t₂ x +
          dt2 (fun z ↦ f₀ z v) t₁ t₂ x =
        -(1 / τ₁) * f₂ (t₁, t₂, x) v + (1 / τ₁ - 1 / τ₂) * fStar₂ (t₁, t₂, x) v := by
  rw [ceOrder2Eq.eq_1, ceOrder2LHS_apply, ceOrder2RHS_apply]

theorem qeCollisionOp_poly2 (τ₁ τ₂ : ℝ)
    (fEquil fStar₀ fStar₁ fStar₂ f₀ f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℝ)
    (v : EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    qeCollisionOp τ₁ τ₂ fEquil (fun w ↦ poly2 (fStar₀ w) (fStar₁ w) (fStar₂ w) ε)
        (fun w ↦ poly2 (f₀ w) (f₁ w) (f₂ w) ε) v =
      poly2 (ceOrder0RHS τ₁ τ₂ fEquil fStar₀ f₀ v) (ceOrder1RHS τ₁ τ₂ fStar₁ f₁ v)
        (ceOrder2RHS τ₁ τ₂ fStar₂ f₂ v) ε := by
  simp only [qeCollisionOp_apply, poly2_apply, ceOrder0RHS_apply, ceOrder1RHS_apply,
    ceOrder2RHS_apply]; ring

/-- Asymptotic uniqueness of quadratic polynomial coefficients modulo `O(ε³)`. -/
theorem poly2_eq_of_o_cube {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ}
    (h : ∃ δ > 0, ∃ C : ℝ, ∀ ε : ℝ, |ε| < δ →
      |poly2 a₀ a₁ a₂ ε - poly2 b₀ b₁ b₂ ε| ≤ C * |ε| ^ 3) :
    a₀ = b₀ ∧ a₁ = b₁ ∧ a₂ = b₂ := by
  rcases h with ⟨δ, hδ, C, hbound⟩
  have h0 : a₀ = b₀ := sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa using hbound 0 (by simpa)))
  have h1 : a₁ = b₁ := by
    by_contra hne
    set M := |C| + |a₂ - b₂| + 1; set ε := min (δ / 2) (min 1 (|a₁ - b₁| / (2 * M)))
    have hM : 0 < M := by positivity
    have hε : 0 < ε :=
      lt_min (half_pos hδ) (lt_min one_pos (div_pos (abs_sub_pos.mpr hne) (by positivity)))
    have hε1 : ε ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    have hb := hbound ε
      (by rw [abs_of_pos hε]; exact (min_le_left _ _).trans_lt (half_lt_self hδ))
    rw [h0, show poly2 b₀ a₁ a₂ ε - poly2 b₀ b₁ b₂ ε = ε * ((a₁ - b₁) + ε * (a₂ - b₂)) by
      simp only [poly2_apply]; ring, abs_mul, abs_of_pos hε] at hb
    have hdiv : |(a₁ - b₁) + ε * (a₂ - b₂)| ≤ C * ε ^ 2 := by nlinarith [sq_nonneg ε]
    have hC : C * ε ^ 2 ≤ |C| * ε := by
      nlinarith [le_abs_self C, abs_nonneg C, mul_le_of_le_one_right hε.le hε1]
    have htri : |a₁ - b₁| ≤ |(a₁ - b₁) + ε * (a₂ - b₂)| + ε * |a₂ - b₂| := by
      simpa [abs_mul, abs_of_pos hε] using abs_sub ((a₁ - b₁) + ε * (a₂ - b₂)) (ε * (a₂ - b₂))
    have hMε : M * ε ≤ |a₁ - b₁| / 2 :=
      (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _))
        hM.le).trans_eq (by field_simp [hM.ne'])
    linarith [abs_sub_pos.mpr hne, show |C| * ε + ε * |a₂ - b₂| ≤ M * ε by dsimp [M]; nlinarith]
  have h2 : a₂ = b₂ := by
    by_contra hne
    set M := |C| + 1; set ε := min (δ / 2) (|a₂ - b₂| / (2 * M))
    have hM : 0 < M := by positivity
    have hε : 0 < ε := lt_min (half_pos hδ) (div_pos (abs_sub_pos.mpr hne) (by positivity))
    have hb := hbound ε
      (by rw [abs_of_pos hε]; exact (min_le_left _ _).trans_lt (half_lt_self hδ))
    rw [h0, h1, show poly2 b₀ b₁ a₂ ε - poly2 b₀ b₁ b₂ ε = ε ^ 2 * (a₂ - b₂) by
      simp only [poly2_apply]; ring, abs_mul, abs_sq, abs_of_pos hε] at hb
    have hdiv : |a₂ - b₂| ≤ C * ε := by nlinarith [sq_pos_of_pos hε]
    have hC : C * ε ≤ |C| * ε := by gcongr; exact le_abs_self C
    have hMε : M * ε ≤ |a₂ - b₂| / 2 :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hM.le).trans_eq (by field_simp [hM.ne'])
    linarith [abs_sub_pos.mpr hne, show |C| * ε ≤ M * ε by dsimp [M]; nlinarith]
  exact ⟨h0, h1, h2⟩

/-- Deriving the order `ε⁰`, `ε¹`, and `ε²` kinetic equations (`_main.tex:1748-1770`) by
equating polynomial coefficients modulo `O(ε³)`. -/
theorem ce_order_equations_of_poly2 (τ₁ τ₂ : ℝ) (fEquil : EuclideanSpace ℝ (Fin d) → ℝ)
    (f₀ f₁ f₂ fStar₀ fStar₁ fStar₂ :
      ℝ × ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (t₁ t₂ : ℝ) (x v : EuclideanSpace ℝ (Fin d))
    (hf₀_t1 : DifferentiableAt ℝ (fun s ↦ f₀ (s, t₂, x) v) t₁)
    (hf₁_t1 : DifferentiableAt ℝ (fun s ↦ f₁ (s, t₂, x) v) t₁)
    (hf₂_t1 : DifferentiableAt ℝ (fun s ↦ f₂ (s, t₂, x) v) t₁)
    (hf₀_t2 : DifferentiableAt ℝ (fun s ↦ f₀ (t₁, s, x) v) t₂)
    (hf₁_t2 : DifferentiableAt ℝ (fun s ↦ f₁ (t₁, s, x) v) t₂)
    (hf₂_t2 : DifferentiableAt ℝ (fun s ↦ f₂ (t₁, s, x) v) t₂)
    (hf₀_x : DifferentiableAt ℝ (fun y ↦ f₀ (t₁, t₂, y) v) x)
    (hf₁_x : DifferentiableAt ℝ (fun y ↦ f₁ (t₁, t₂, y) v) x)
    (hf₂_x : DifferentiableAt ℝ (fun y ↦ f₂ (t₁, t₂, y) v) x)
    (hbal : ∃ δ > 0, ∃ C : ℝ, ∀ ε : ℝ, |ε| < δ →
      let fEps : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
        fun z w ↦ poly2 (f₀ z w) (f₁ z w) (f₂ z w) ε
      let fStarEps : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦
        poly2 (fStar₀ (t₁, t₂, x) w) (fStar₁ (t₁, t₂, x) w) (fStar₂ (t₁, t₂, x) w) ε
      |ε * (dt1 (fun z ↦ fEps z v) t₁ t₂ x + ε * dt2 (fun z ↦ fEps z v) t₁ t₂ x +
            dirDeriv v (fun z ↦ fEps z v) t₁ t₂ x) -
          qeCollisionOp τ₁ τ₂ fEquil fStarEps (fEps (t₁, t₂, x)) v| ≤ C * |ε| ^ 3) :
    ceOrder0Repaired τ₁ τ₂ fEquil (fStar₀ (t₁, t₂, x)) (f₀ (t₁, t₂, x)) v ∧
    ceOrder1Eq τ₁ τ₂ f₀ f₁ fStar₁ t₁ t₂ x v ∧ ceOrder2Eq τ₁ τ₂ f₀ f₁ f₂ fStar₂ t₁ t₂ x v := by
  rcases hbal with ⟨δ, hδ, C, hbound⟩
  let g₀ z := f₀ z v; let g₁ z := f₁ z v; let g₂ z := f₂ z v
  let r₃ := dt2 g₁ t₁ t₂ x + dt1 g₂ t₁ t₂ x + dirDeriv v g₂ t₁ t₂ x
  let r₄ := dt2 g₂ t₁ t₂ x
  have hstream : ∀ ε : ℝ, let fE z := poly2 (g₀ z) (g₁ z) (g₂ z) ε
      ε * (dt1 fE t₁ t₂ x + ε * dt2 fE t₁ t₂ x + dirDeriv v fE t₁ t₂ x) =
        poly2 0 (ceOrder1LHS f₀ t₁ t₂ x v) (ceOrder2LHS f₀ f₁ t₁ t₂ x v) ε +
          ε ^ 3 * (r₃ + ε * r₄) := fun ε ↦ by
    have hdt1 : dt1 (fun z ↦ poly2 (g₀ z) (g₁ z) (g₂ z) ε) t₁ t₂ x =
        poly2 (dt1 g₀ t₁ t₂ x) (dt1 g₁ t₁ t₂ x) (dt1 g₂ t₁ t₂ x) ε := by
      simp only [poly2_apply]
      rw [dt1_add (hf₀_t1.add (hf₁_t1.const_mul _)) (hf₂_t1.const_mul _),
        dt1_add hf₀_t1 (hf₁_t1.const_mul _), dt1_const_mul _ hf₁_t1, dt1_const_mul _ hf₂_t1]
    have hdt2 : dt2 (fun z ↦ poly2 (g₀ z) (g₁ z) (g₂ z) ε) t₁ t₂ x =
        poly2 (dt2 g₀ t₁ t₂ x) (dt2 g₁ t₁ t₂ x) (dt2 g₂ t₁ t₂ x) ε := by
      simp only [poly2_apply]
      rw [dt2_add (hf₀_t2.add (hf₁_t2.const_mul _)) (hf₂_t2.const_mul _),
        dt2_add hf₀_t2 (hf₁_t2.const_mul _), dt2_const_mul _ hf₁_t2, dt2_const_mul _ hf₂_t2]
    have hdir : dirDeriv v (fun z ↦ poly2 (g₀ z) (g₁ z) (g₂ z) ε) t₁ t₂ x =
        poly2 (dirDeriv v g₀ t₁ t₂ x) (dirDeriv v g₁ t₁ t₂ x) (dirDeriv v g₂ t₁ t₂ x) ε := by
      simp only [poly2_apply, dirDeriv_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [dxCoord_add α (hf₀_x.add (hf₁_x.const_mul _)) (hf₂_x.const_mul _),
        dxCoord_add α hf₀_x (hf₁_x.const_mul _), dxCoord_const_mul α _ hf₁_x,
        dxCoord_const_mul α _ hf₂_x]; ring
    dsimp only; rw [hdt1, hdt2, hdir]
    simp only [poly2_apply, ceOrder1LHS_apply, ceOrder2LHS_apply, r₃, r₄, g₀, g₁, g₂]; ring
  have hcoeff := poly2_eq_of_o_cube (a₀ := 0) (a₁ := ceOrder1LHS f₀ t₁ t₂ x v)
    (a₂ := ceOrder2LHS f₀ f₁ t₁ t₂ x v)
    (b₀ := ceOrder0RHS τ₁ τ₂ fEquil (fStar₀ (t₁, t₂, x)) (f₀ (t₁, t₂, x)) v)
    (b₁ := ceOrder1RHS τ₁ τ₂ (fStar₁ (t₁, t₂, x)) (f₁ (t₁, t₂, x)) v)
    (b₂ := ceOrder2RHS τ₁ τ₂ (fStar₂ (t₁, t₂, x)) (f₂ (t₁, t₂, x)) v) ?_
  · exact ⟨(ceOrder0RHS_eq_zero_iff _ _ _ _ _ _).mp hcoeff.1.symm, hcoeff.2.1, hcoeff.2.2⟩
  · refine ⟨δ, hδ, C + |r₃| + δ * |r₄|, fun ε hε ↦ ?_⟩
    have hb := hbound ε hε; dsimp only at hb; rw [hstream ε, qeCollisionOp_poly2] at hb
    set P := poly2 0 (ceOrder1LHS f₀ t₁ t₂ x v) (ceOrder2LHS f₀ f₁ t₁ t₂ x v) ε
    set Q := poly2 (ceOrder0RHS τ₁ τ₂ fEquil (fStar₀ (t₁, t₂, x)) (f₀ (t₁, t₂, x)) v)
      (ceOrder1RHS τ₁ τ₂ (fStar₁ (t₁, t₂, x)) (f₁ (t₁, t₂, x)) v)
      (ceOrder2RHS τ₁ τ₂ (fStar₂ (t₁, t₂, x)) (f₂ (t₁, t₂, x)) v) ε
    set R := ε ^ 3 * (r₃ + ε * r₄)
    have htri : |P - Q| ≤ |P + R - Q| + |R| := by
      simpa [show (P + R - Q) - R = P - Q by ring] using abs_sub (P + R - Q) R
    have hrem : |R| ≤ |ε| ^ 3 * (|r₃| + δ * |r₄|) := by
      rw [show R = ε ^ 3 * (r₃ + ε * r₄) from rfl, abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (by rw [abs_mul]; gcongr))
        (pow_nonneg (abs_nonneg ε) 3)
    linarith [show C * |ε| ^ 3 + |ε| ^ 3 * (|r₃| + δ * |r₄|) =
      (C + |r₃| + δ * |r₄|) * |ε| ^ 3 by ring]
end ExpansionOrders

/-! ### 2. Order `ε⁰` equation and H-theorem equilibrium (`_main.tex:1748-1756, 1777-1781`) -/

/-- Unconditional satisfaction of `ceOrder0Repaired` at `(f^{eq}, f^{eq})`. -/
theorem ceOrder0Repaired_self {d : ℕ} (τ₁ τ₂ : ℝ) (fEquil : EuclideanSpace ℝ (Fin d) → ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : ceOrder0Repaired τ₁ τ₂ fEquil fEquil fEquil v := by
  rw [ceOrder0Repaired_iff]; ring

/-- If `f*⁽⁰⁾ = f^{eq}` and `τ₁ ≠ 0`, `ceOrder0Repaired` forces `f⁽⁰⁾ = f^{eq}`. -/
theorem ceOrder0Repaired_eq_of_star_eq {d : ℕ} {τ₁ : ℝ} (hτ₁ : τ₁ ≠ 0) (τ₂ : ℝ)
    {fEquil f0 : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : ∀ v, ceOrder0Repaired τ₁ τ₂ fEquil fEquil f0 v) : f0 = fEquil := by
  ext v; have hv := (ceOrder0Repaired_iff τ₁ τ₂ fEquil fEquil f0 v).mp (h v)
  simp only [sub_self, mul_zero, add_zero] at hv
  linarith [(mul_eq_zero.mp hv).resolve_left (one_div_ne_zero hτ₁)]

/-- If `f*⁽⁰⁾ = f⁽⁰⁾` and `τ₂ ≠ 0`, `ceOrder0Repaired` forces `f⁽⁰⁾ = f^{eq}`. -/
theorem ceOrder0Repaired_eq_of_eq_star {d : ℕ} (τ₁ : ℝ) {τ₂ : ℝ} (hτ₂ : τ₂ ≠ 0)
    {fEquil f0 : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : ∀ v, ceOrder0Repaired τ₁ τ₂ fEquil f0 f0 v) : f0 = fEquil := by
  ext v; have hv := (ceOrder0Repaired_iff τ₁ τ₂ fEquil f0 f0 v).mp (h v)
  linarith [(mul_eq_zero.mp (by linarith : (1 / τ₂) * (fEquil v - f0 v) = 0)).resolve_left
    (one_div_ne_zero hτ₂)]

/-- For any field with `g*⁽⁰⁾ = g^{eq}` (in particular the second distribution `g`), `τ₁ ≠ 0`
and `ceOrder0SerialRHS τ₁ τ₂ g^{eq} g*⁽⁰⁾ g⁽⁰⁾ = 0` force `g⁽⁰⁾ = g^{eq}`. -/
theorem ceOrder0SerialRHS_eq_of_star_eq {d : ℕ} {τ₁ : ℝ} (hτ₁ : τ₁ ≠ 0) (τ₂ : ℝ)
    {gEquil gStar0 g0 : EuclideanSpace ℝ (Fin d) → ℝ} (hstar : gStar0 = gEquil)
    (h : ∀ v, ceOrder0SerialRHS τ₁ τ₂ gEquil gStar0 g0 v = 0) : g0 = gEquil := by
  rcases hstar with rfl
  exact ceOrder0Repaired_eq_of_star_eq hτ₁ τ₂ fun v ↦
    (ceOrder0RHS_eq_zero_iff τ₁ τ₂ gStar0 gStar0 g0 v).mp
      ((ceOrder0SerialRHS_eq_zero_iff τ₁ τ₂ gStar0 gStar0 g0 v).mp (h v))

/-- Order-`ε⁰` $H$-theorem consequence, a.e. form (`_main.tex:1777-1781`): under `0 < τ₁ ≤ τ₂`,
any positive exponential-family `(f^{eq}, f*⁽⁰⁾)` and solution `f⁽⁰⁾` of `ceOrder0SerialRHS = 0`
sharing conserved moments `M` and quasi-conserved moments `N` satisfy
`f⁽⁰⁾ =ᵐ[volume] f*⁽⁰⁾` and `f*⁽⁰⁾ =ᵐ[volume] f^{eq}`. -/
theorem ceOrder0_ae_eq_of_h_theorem {d k m : ℕ} {τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (hτ : τ₁ ≤ τ₂)
    {M : Fin k → EuclideanSpace ℝ (Fin d) → ℝ} {N : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {lamEq lamStar : Fin k → ℝ} {beta : Fin m → ℝ}
    {fEquil fStar0 f0 : EuclideanSpace ℝ (Fin d) → ℝ}
    (hfs_pos : ∀ v, 0 < fStar0 v) (hfe_pos : ∀ v, 0 < fEquil v)
    (hfe_log : ∀ v, Real.log (fEquil v) = ∑ i, lamEq i * M i v)
    (hfs_log : ∀ v, Real.log (fStar0 v) = ∑ i, lamStar i * M i v + ∑ j, beta j * N j v)
    (hfs_logf_int : Integrable (fun v ↦ (fStar0 v - f0 v) * Real.log (f0 v)))
    (hfe_logf_int : Integrable (fun v ↦ (fEquil v - f0 v) * Real.log (f0 v)))
    (hfM_int : ∀ i, Integrable (fun v ↦ M i v * f0 v))
    (hfsM_int : ∀ i, Integrable (fun v ↦ M i v * fStar0 v))
    (hfeM_int : ∀ i, Integrable (fun v ↦ M i v * fEquil v))
    (hfN_int : ∀ j, Integrable (fun v ↦ N j v * f0 v))
    (hfsN_int : ∀ j, Integrable (fun v ↦ N j v * fStar0 v))
    (hMs_eq : ∀ i, ∫ v, M i v * f0 v = ∫ v, M i v * fStar0 v)
    (hMe_eq : ∀ i, ∫ v, M i v * f0 v = ∫ v, M i v * fEquil v)
    (hNs_eq : ∀ j, ∫ v, N j v * f0 v = ∫ v, N j v * fStar0 v)
    (h0 : ∀ v, ceOrder0SerialRHS τ₁ τ₂ fEquil fStar0 f0 v = 0) :
    f0 =ᵐ[volume] fStar0 ∧ fStar0 =ᵐ[volume] fEquil := by
  have hτ₂ : 0 < τ₂ := lt_of_lt_of_le hτ₁ hτ
  have hf_pos : ∀ v, 0 < f0 v := fun v ↦ by
    have hv := h0 v
    rw [ceOrder0SerialRHS_apply] at hv
    have hmul : τ₁ * (-(1 / τ₁) * (f0 v - fStar0 v) - (1 / τ₂) * (fStar0 v - fEquil v)) = 0 := by
      rw [hv, mul_zero]
    have hcomb : f0 v = (1 - τ₁ / τ₂) * fStar0 v + (τ₁ / τ₂) * fEquil v := by
      field_simp [hτ₁.ne', hτ₂.ne'] at hmul ⊢
      linarith
    have hα0 : 0 < τ₁ / τ₂ := div_pos hτ₁ hτ₂
    have hα1 : 0 ≤ 1 - τ₁ / τ₂ := sub_nonneg.mpr ((div_le_one hτ₂).mpr hτ)
    linarith [mul_nonneg hα1 (hfs_pos v).le, mul_pos hα0 (hfe_pos v)]
  have h_prod_zero : ∫ v, Real.log (f0 v) * qeCollisionOp τ₁ τ₂ fEquil fStar0 f0 v = 0 := by
    have hfun : (fun v ↦ Real.log (f0 v) * qeCollisionOp τ₁ τ₂ fEquil fStar0 f0 v) =
        fun _ ↦ 0 := by
      ext v
      have hv := h0 v
      rw [ceOrder0SerialRHS_eq_qeCollisionOp] at hv
      rw [hv, mul_zero]
    rw [hfun, integral_zero]
  have hf_ae_eq : f0 =ᵐ[volume] fEquil :=
    (qe_h_theorem_of_log_multipliers_eq_zero_iff hτ₁ hτ hf_pos hfs_pos hfe_pos hfe_log hfs_log
      hfs_logf_int hfe_logf_int hfM_int hfsM_int hfeM_int hfN_int hfsN_int hMs_eq hMe_eq
      hNs_eq).mp h_prod_zero
  have hfeN_int : ∀ j, Integrable (fun v ↦ N j v * fEquil v) := fun j ↦
    (hfN_int j).congr (hf_ae_eq.mono fun v hv ↦ by simp [hv])
  have hMse_eq : ∀ i, ∫ v, M i v * fStar0 v = ∫ v, M i v * fEquil v := fun i ↦ by
    rw [← hMs_eq i, hMe_eq i]
  have hNse_eq : ∀ j, ∫ v, N j v * fStar0 v = ∫ v, N j v * fEquil v := fun j ↦ by
    rw [← hNs_eq j]
    exact integral_congr_ae (hf_ae_eq.mono fun v hv ↦ by simp [hv])
  have hfs_ae_eq : fStar0 =ᵐ[volume] fEquil := qedf_consistent_with_eq_ae hfe_pos hfs_pos
    hfe_log hfs_log hfeM_int hfsM_int hfeN_int hfsN_int hMse_eq hNse_eq
  exact ⟨hf_ae_eq.trans hfs_ae_eq.symm, hfs_ae_eq⟩

/-- **Order-`ε⁰` $H$-theorem consequence** (`_main.tex:1777-1781`): under the relaxation-time
hierarchy `0 < τ₁ ≤ τ₂`, if `f^{eq}` and `f*⁽⁰⁾` are continuous positive exponential-family
distributions sharing conserved moments `M` and quasi-conserved moments `N` with `f⁽⁰⁾`, then
`ceOrder0SerialRHS τ₁ τ₂ f^{eq} f*⁽⁰⁾ f⁽⁰⁾ = 0` forces `f⁽⁰⁾ = f*⁽⁰⁾ = f^{eq}` everywhere. -/
theorem ceOrder0_eq_of_h_theorem {d k m : ℕ} {τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (hτ : τ₁ ≤ τ₂)
    {M : Fin k → EuclideanSpace ℝ (Fin d) → ℝ} {N : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {lamEq lamStar : Fin k → ℝ} {beta : Fin m → ℝ}
    {fEquil fStar0 f0 : EuclideanSpace ℝ (Fin d) → ℝ}
    (hfe_cont : Continuous fEquil) (hfs_cont : Continuous fStar0)
    (hfs_pos : ∀ v, 0 < fStar0 v) (hfe_pos : ∀ v, 0 < fEquil v)
    (hfe_log : ∀ v, Real.log (fEquil v) = ∑ i, lamEq i * M i v)
    (hfs_log : ∀ v, Real.log (fStar0 v) = ∑ i, lamStar i * M i v + ∑ j, beta j * N j v)
    (hfs_logf_int : Integrable (fun v ↦ (fStar0 v - f0 v) * Real.log (f0 v)))
    (hfe_logf_int : Integrable (fun v ↦ (fEquil v - f0 v) * Real.log (f0 v)))
    (hfM_int : ∀ i, Integrable (fun v ↦ M i v * f0 v))
    (hfsM_int : ∀ i, Integrable (fun v ↦ M i v * fStar0 v))
    (hfeM_int : ∀ i, Integrable (fun v ↦ M i v * fEquil v))
    (hfN_int : ∀ j, Integrable (fun v ↦ N j v * f0 v))
    (hfsN_int : ∀ j, Integrable (fun v ↦ N j v * fStar0 v))
    (hMs_eq : ∀ i, ∫ v, M i v * f0 v = ∫ v, M i v * fStar0 v)
    (hMe_eq : ∀ i, ∫ v, M i v * f0 v = ∫ v, M i v * fEquil v)
    (hNs_eq : ∀ j, ∫ v, N j v * f0 v = ∫ v, N j v * fStar0 v)
    (h0 : ∀ v, ceOrder0SerialRHS τ₁ τ₂ fEquil fStar0 f0 v = 0) :
    f0 = fStar0 ∧ fStar0 = fEquil := by
  have ⟨_, hfs_ae⟩ := ceOrder0_ae_eq_of_h_theorem hτ₁ hτ hfs_pos hfe_pos hfe_log hfs_log
    hfs_logf_int hfe_logf_int hfM_int hfsM_int hfeM_int hfN_int hfsN_int hMs_eq hMe_eq hNs_eq h0
  have hfs_eq : fStar0 = fEquil := (Continuous.ae_eq_iff_eq volume hfs_cont hfe_cont).mp hfs_ae
  have hf_eq : f0 = fEquil := ceOrder0SerialRHS_eq_of_star_eq hτ₁.ne' τ₂ hfs_eq h0
  exact ⟨hf_eq.trans hfs_eq.symm, hfs_eq⟩

/-- Specialization of `ceOrder0_eq_of_h_theorem` to the Maxwell--Boltzmann equilibrium
`fEq d ρ u R T` (`_main.tex:1777-1781`). -/
theorem ceOrder0_eq_of_h_theorem_fEq {d m : ℕ} {τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (hτ : τ₁ ≤ τ₂)
    {ρ : ℝ} (hρ : 0 < ρ) (u : EuclideanSpace ℝ (Fin d)) {R T : ℝ} (hR : 0 < R) (hT : 0 < T)
    {N : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {c₀ c₂ : ℝ} {c₁ : EuclideanSpace ℝ (Fin d)} {beta : Fin m → ℝ}
    {fStar0 f0 : EuclideanSpace ℝ (Fin d) → ℝ}
    (hfs_cont : Continuous fStar0) (hfs_pos : ∀ v, 0 < fStar0 v)
    (hfs_log : ∀ v, Real.log (fStar0 v) = c₀ + ⟪v, c₁⟫_ℝ + c₂ * ‖v‖ ^ 2 + ∑ j, beta j * N j v)
    (hfs_logf_int : Integrable (fun v ↦ (fStar0 v - f0 v) * Real.log (f0 v)))
    (hfe_logf_int : Integrable (fun v ↦ (fEq d ρ u R T v - f0 v) * Real.log (f0 v)))
    (hf_int : Integrable f0) (hfs_int : Integrable fStar0)
    (hvf_int : Integrable (fun v ↦ f0 v • v)) (hvfs_int : Integrable (fun v ↦ fStar0 v • v))
    (hv2f_int : Integrable (fun v ↦ ‖v‖ ^ 2 * f0 v))
    (hv2fs_int : Integrable (fun v ↦ ‖v‖ ^ 2 * fStar0 v))
    (hfN_int : ∀ j, Integrable (fun v ↦ N j v * f0 v))
    (hfsN_int : ∀ j, Integrable (fun v ↦ N j v * fStar0 v))
    (hmass_fs : ∫ v, f0 v = ∫ v, fStar0 v) (hmass_fe : ∫ v, f0 v = ρ)
    (hmom_fs : ∫ v, f0 v • v = ∫ v, fStar0 v • v) (hmom_fe : ∫ v, f0 v • v = ρ • u)
    (henergy_fs : ∫ v, ‖v‖ ^ 2 * f0 v = ∫ v, ‖v‖ ^ 2 * fStar0 v)
    (henergy_fe : ∫ v, ‖v‖ ^ 2 * f0 v = ρ * (‖u‖ ^ 2 + (d : ℝ) * (R * T)))
    (hNs_eq : ∀ j, ∫ v, N j v * f0 v = ∫ v, N j v * fStar0 v)
    (h0 : ∀ v, ceOrder0SerialRHS τ₁ τ₂ (fEq d ρ u R T) fStar0 f0 v = 0) :
    f0 = fStar0 ∧ fStar0 = fEq d ρ u R T := by
  have hθ : 0 < R * T := mul_pos hR hT
  let M : Fin (d + 2) → EuclideanSpace ℝ (Fin d) → ℝ :=
    Fin.cons (fun _ ↦ 1) (Fin.cons (fun v ↦ ‖v‖ ^ 2) (fun j v ↦ v j))
  let cEq₀ : ℝ := Real.log (ρ / (2 * Real.pi * (R * T)) ^ ((d : ℝ) / 2)) - ‖u‖ ^ 2 / (2 * (R * T))
  let cEq₁ : EuclideanSpace ℝ (Fin d) := (R * T)⁻¹ • u
  let cEq₂ : ℝ := -(2 * (R * T))⁻¹
  let lamEq : Fin (d + 2) → ℝ := Fin.cons cEq₀ (Fin.cons cEq₂ (fun j ↦ cEq₁ j))
  let lamStar : Fin (d + 2) → ℝ := Fin.cons c₀ (Fin.cons c₂ (fun j ↦ c₁ j))
  have hfe_cont : Continuous (fEq d ρ u R T) := by
    rw [fEq_def]; exact KineticTransport.continuous_maxwellian d ρ u hθ.ne'
  have hfe_pos : ∀ v, 0 < fEq d ρ u R T v := fun v ↦ by
    rw [fEq_apply]; exact KineticTransport.maxwellian_pos d hρ u hθ v
  have h_inner : ∀ (w v : EuclideanSpace ℝ (Fin d)),
      ⟪v, w⟫_ℝ = ∑ j : Fin d, w j * v j := fun w v ↦ by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun j _ ↦ by simp [RCLike.inner_apply]
  have hfe_log : ∀ v, Real.log (fEq d ρ u R T v) = ∑ i, lamEq i * M i v := fun v ↦ by
    rw [fEq_apply, KineticTransport.log_maxwellian_eq d hρ u hθ v, Fin.sum_univ_succ,
      Fin.sum_univ_succ]
    simp only [lamEq, M, Fin.cons_zero, Fin.cons_succ, mul_one, cEq₀, cEq₂]
    rw [h_inner cEq₁ v]; ring
  have hfs_log' : ∀ v, Real.log (fStar0 v) =
      ∑ i, lamStar i * M i v + ∑ j, beta j * N j v := fun v ↦ by
    rw [hfs_log v, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [lamStar, M, Fin.cons_zero, Fin.cons_succ, mul_one]
    rw [h_inner c₁ v]; ring
  have hfe_int : Integrable (fEq d ρ u R T) := by
    rw [fEq_def]; exact KineticTransport.integrable_maxwellian d ρ u hθ
  have hvfe_int : Integrable (fun v ↦ fEq d ρ u R T v • v) := by
    simp_rw [fEq_apply]; exact KineticTransport.integrable_smul_maxwellian d ρ u hθ
  have hv2fe_int : Integrable (fun v ↦ ‖v‖ ^ 2 * fEq d ρ u R T v) := by
    simp_rw [fEq_apply]; exact KineticTransport.integrable_norm_sq_mul_maxwellian d ρ u hθ
  have int_of_moments : ∀ g : EuclideanSpace ℝ (Fin d) → ℝ,
      Integrable g → Integrable (fun v ↦ g v • v) → Integrable (fun v ↦ ‖v‖ ^ 2 * g v) →
      ∀ i : Fin (d + 2), Integrable (fun v ↦ M i v * g v) := by
    intro g hg hvg hv2g i
    refine Fin.cases ?_ (Fin.cases ?_ ?_) i
    · simpa only [M, Fin.cons_zero, one_mul] using hg
    · simpa only [M, Fin.cons_succ, Fin.cons_zero] using hv2g
    · intro j
      have hp := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) j).integrable_comp hvg
      exact hp.congr (Eventually.of_forall fun v ↦ by
        simp only [M, Fin.cons_succ, PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul]; ring)
  have coord_int : ∀ (g : EuclideanSpace ℝ (Fin d) → ℝ),
      Integrable (fun v ↦ g v • v) → ∀ j : Fin d, ∫ v, v j * g v = (∫ v, g v • v) j := by
    intro g hvg j
    have hp := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) j).integral_comp_comm hvg
    simpa only [PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul, mul_comm] using hp
  have hMs_eq : ∀ i, ∫ v, M i v * f0 v = ∫ v, M i v * fStar0 v := by
    intro i; refine Fin.cases ?_ (Fin.cases ?_ ?_) i
    · simpa only [M, Fin.cons_zero, one_mul] using hmass_fs
    · simpa only [M, Fin.cons_succ, Fin.cons_zero] using henergy_fs
    · intro j
      simp only [M, Fin.cons_succ]
      rw [coord_int f0 hvf_int j, coord_int fStar0 hvfs_int j, hmom_fs]
  have hMe_eq : ∀ i, ∫ v, M i v * f0 v = ∫ v, M i v * fEq d ρ u R T v := by
    intro i; refine Fin.cases ?_ (Fin.cases ?_ ?_) i
    · simp only [M, Fin.cons_zero, one_mul, hmass_fe, fEq_apply]
      rw [KineticTransport.integral_maxwellian d ρ u hθ]
    · simp only [M, Fin.cons_succ, Fin.cons_zero, henergy_fe, fEq_apply]
      rw [KineticTransport.integral_norm_sq_mul_maxwellian d ρ u hθ]
    · intro j
      simp only [M, Fin.cons_succ]
      rw [coord_int f0 hvf_int j, coord_int (fEq d ρ u R T) hvfe_int j, hmom_fe]
      simp_rw [fEq_apply]
      rw [KineticTransport.integral_smul_maxwellian d ρ u hθ]
  exact ceOrder0_eq_of_h_theorem hτ₁ hτ hfe_cont hfs_cont hfs_pos hfe_pos hfe_log hfs_log'
    hfs_logf_int hfe_logf_int (int_of_moments f0 hf_int hvf_int hv2f_int)
    (int_of_moments fStar0 hfs_int hvfs_int hv2fs_int)
    (int_of_moments (fEq d ρ u R T) hfe_int hvfe_int hv2fe_int)
    hfN_int hfsN_int hMs_eq hMe_eq hNs_eq h0

/-- Joint non-vacuity witness for `ceOrder0_eq_of_h_theorem_fEq` (and `ceOrder0_eq_of_h_theorem`)
with distinct relaxation times `0 < τ₁ < τ₂` (`τ₁ = 1, τ₂ = 2`) in `d = 2`. -/
theorem ceOrder0_eq_of_h_theorem_witness :
    ∃ (τ₁ τ₂ : ℝ) (fEquil fStar0 f0 : EuclideanSpace ℝ (Fin 2) → ℝ),
      0 < τ₁ ∧ τ₁ < τ₂ ∧ Continuous fEquil ∧ Continuous fStar0 ∧
      (∀ v, 0 < fStar0 v) ∧ (∀ v, 0 < fEquil v) ∧
      (∀ v, ceOrder0SerialRHS τ₁ τ₂ fEquil fStar0 f0 v = 0) ∧
      f0 = fStar0 ∧ fStar0 = fEquil := by
  let u : EuclideanSpace ℝ (Fin 2) := 0
  let f0 := fEq 2 1 u 1 1
  have hθ : (0 : ℝ) < 1 * 1 := by positivity
  have h0 : ∀ v, ceOrder0SerialRHS (1 : ℝ) 2 f0 f0 f0 v = 0 := fun v ↦ by
    rw [ceOrder0SerialRHS_apply]; ring
  have hcont : Continuous f0 := by
    dsimp [f0]; rw [fEq_def]; exact KineticTransport.continuous_maxwellian 2 1 u hθ.ne'
  have hpos : ∀ v, 0 < f0 v := fun v ↦ by
    dsimp [f0]; rw [fEq_apply]; exact KineticTransport.maxwellian_pos 2 one_pos u hθ v
  have hlog : ∀ v, Real.log (f0 v) =
      (Real.log (1 / (2 * Real.pi * (1 * 1)) ^ ((2 : ℝ) / 2)) - ‖u‖ ^ 2 / (2 * (1 * 1))) +
        ⟪v, ((1 : ℝ) * 1)⁻¹ • u⟫_ℝ + (-(2 * ((1 : ℝ) * 1))⁻¹) * ‖v‖ ^ 2 +
        ∑ j : Fin 0, (0 : ℝ) * (Fin.elim0 j : EuclideanSpace ℝ (Fin 2) → ℝ) v := fun v ↦ by
    dsimp [f0]
    rw [fEq_apply, KineticTransport.log_maxwellian_eq 2 one_pos u hθ v]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, one_mul, inv_one, one_smul]
    ring
  have hint : Integrable f0 := by
    dsimp [f0]; rw [fEq_def]; exact KineticTransport.integrable_maxwellian 2 1 u hθ
  have hvint : Integrable (fun v ↦ f0 v • v) := by
    dsimp [f0]; simp_rw [fEq_apply]; exact KineticTransport.integrable_smul_maxwellian 2 1 u hθ
  have hv2int : Integrable (fun v ↦ ‖v‖ ^ 2 * f0 v) := by
    dsimp [f0]; simp_rw [fEq_apply]
    exact KineticTransport.integrable_norm_sq_mul_maxwellian 2 1 u hθ
  have hzero_int : Integrable (fun v ↦ (f0 v - f0 v) * Real.log (f0 v)) := by
    simp only [sub_self, zero_mul]; exact integrable_zero _ _ _
  have hres := ceOrder0_eq_of_h_theorem_fEq (τ₁ := 1) (τ₂ := 2) one_pos (by norm_num)
    (ρ := 1) one_pos u (R := 1) (T := 1) one_pos one_pos
    (N := fun j ↦ (Fin.elim0 j : EuclideanSpace ℝ (Fin 2) → ℝ)) (beta := fun _ ↦ 0)
    (fStar0 := f0) (f0 := f0) hcont hpos hlog hzero_int hzero_int hint hint hvint hvint
    hv2int hv2int (fun j ↦ Fin.elim0 j) (fun j ↦ Fin.elim0 j) rfl
    (by dsimp [f0]; simp_rw [fEq_apply]; exact KineticTransport.integral_maxwellian 2 1 u hθ)
    rfl (by
      dsimp [f0]; simp_rw [fEq_apply]; exact KineticTransport.integral_smul_maxwellian 2 1 u hθ)
    rfl (by
      dsimp [f0]; simp_rw [fEq_apply]
      rw [KineticTransport.integral_norm_sq_mul_maxwellian 2 1 u hθ]; norm_num)
    (fun j ↦ Fin.elim0 j) h0
  exact ⟨1, 2, f0, f0, f0, one_pos, one_lt_two, hcont, hcont, hpos, hpos, h0, hres⟩

/-! ### 3. Order `k > 0` solvability conditions and split-`II` discrepancy
(`_main.tex:1784-1887`, `:1838`) -/

/-- Order `k > 0` solvability conditions on `(f^{(k)}, g^{(k)}, f^{*(k)}, g^{*(k)})`
(`_main.tex:1784-1887`). -/
def HasCESolvabilityK {d : ℕ} (split : EnergySplit) (Pr : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (fK gK fStarK gStarK : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∫ v, fStarK v = 0 ∧ ∫ v, fK v = 0) ∧
  (∫ v, fStarK v • v = 0 ∧ ∫ v, fK v • v = 0) ∧
  (∫ v, energyIntegrand split fStarK gStarK v = 0 ∧
   ∫ v, energyIntegrand split fK gK v = 0) ∧
  (if Pr < 1 then (∀ α β : Fin d, ∫ v, v α * v β * fStarK v = 0) ∧
    (∀ α : Fin d, (∫ v, (energyFluxIntegrand split fStarK gStarK v) α) -
        ∑ β : Fin d, u β * ∫ v, v β * v α * fStarK v =
      (∫ v, (energyFluxIntegrand split fK gK v) α) -
        ∑ β : Fin d, u β * ∫ v, v β * v α * fK v)
  else if 1 < Pr then (∀ α β : Fin d, ∫ v, v α * v β * fStarK v = ∫ v, v α * v β * fK v) ∧
    (∀ α : Fin d, (∫ v, (energyFluxIntegrand split fStarK gStarK v) α) -
        ∑ β : Fin d, u β * ∫ v, v β * v α * fStarK v = 0)
  else fStarK = 0 ∧ gStarK = 0)

theorem hasCESolvabilityK_def {d : ℕ} (split : EnergySplit) (Pr : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (fK gK fStarK gStarK : EuclideanSpace ℝ (Fin d) → ℝ) :
    HasCESolvabilityK split Pr u fK gK fStarK gStarK ↔
      (∫ v, fStarK v = 0 ∧ ∫ v, fK v = 0) ∧ (∫ v, fStarK v • v = 0 ∧ ∫ v, fK v • v = 0) ∧
      (∫ v, energyIntegrand split fStarK gStarK v = 0 ∧
       ∫ v, energyIntegrand split fK gK v = 0) ∧
      (if Pr < 1 then (∀ α β : Fin d, ∫ v, v α * v β * fStarK v = 0) ∧
        (∀ α : Fin d, (∫ v, (energyFluxIntegrand split fStarK gStarK v) α) -
            ∑ β : Fin d, u β * ∫ v, v β * v α * fStarK v =
          (∫ v, (energyFluxIntegrand split fK gK v) α) -
            ∑ β : Fin d, u β * ∫ v, v β * v α * fK v)
      else if 1 < Pr then
        (∀ α β : Fin d, ∫ v, v α * v β * fStarK v = ∫ v, v α * v β * fK v) ∧
        (∀ α : Fin d, (∫ v, (energyFluxIntegrand split fStarK gStarK v) α) -
            ∑ β : Fin d, u β * ∫ v, v β * v α * fStarK v = 0)
      else fStarK = 0 ∧ gStarK = 0) := by rw [HasCESolvabilityK.eq_1]

@[simp, grind =] theorem hasCESolvabilityK_of_lt_one {d : ℕ} (split : EnergySplit) {Pr : ℝ}
    (hPr : Pr < 1) (u : EuclideanSpace ℝ (Fin d))
    (fK gK fStarK gStarK : EuclideanSpace ℝ (Fin d) → ℝ) :
    HasCESolvabilityK split Pr u fK gK fStarK gStarK ↔
      (∫ v, fStarK v = 0 ∧ ∫ v, fK v = 0) ∧ (∫ v, fStarK v • v = 0 ∧ ∫ v, fK v • v = 0) ∧
      (∫ v, energyIntegrand split fStarK gStarK v = 0 ∧
       ∫ v, energyIntegrand split fK gK v = 0) ∧
      ((∀ α β : Fin d, ∫ v, v α * v β * fStarK v = 0) ∧
      (∀ α : Fin d, (∫ v, (energyFluxIntegrand split fStarK gStarK v) α) -
          ∑ β : Fin d, u β * ∫ v, v β * v α * fStarK v =
        (∫ v, (energyFluxIntegrand split fK gK v) α) -
          ∑ β : Fin d, u β * ∫ v, v β * v α * fK v)) := by
  rw [hasCESolvabilityK_def, ite_eq_left_iff.mpr fun h ↦ absurd hPr h]

@[simp, grind =] theorem hasCESolvabilityK_of_one_lt {d : ℕ} (split : EnergySplit) {Pr : ℝ}
    (hPr : 1 < Pr) (u : EuclideanSpace ℝ (Fin d))
    (fK gK fStarK gStarK : EuclideanSpace ℝ (Fin d) → ℝ) :
    HasCESolvabilityK split Pr u fK gK fStarK gStarK ↔
      (∫ v, fStarK v = 0 ∧ ∫ v, fK v = 0) ∧ (∫ v, fStarK v • v = 0 ∧ ∫ v, fK v • v = 0) ∧
      (∫ v, energyIntegrand split fStarK gStarK v = 0 ∧
       ∫ v, energyIntegrand split fK gK v = 0) ∧
      ((∀ α β : Fin d, ∫ v, v α * v β * fStarK v = ∫ v, v α * v β * fK v) ∧
      (∀ α : Fin d, (∫ v, (energyFluxIntegrand split fStarK gStarK v) α) -
          ∑ β : Fin d, u β * ∫ v, v β * v α * fStarK v = 0)) := by
  rw [hasCESolvabilityK_def, ite_eq_right_iff.mpr fun h ↦ absurd h hPr.asymm,
    ite_eq_left_iff.mpr fun h ↦ absurd hPr h]

@[simp, grind =] theorem hasCESolvabilityK_of_eq_one {d : ℕ} (split : EnergySplit)
    (u : EuclideanSpace ℝ (Fin d)) (fK gK fStarK gStarK : EuclideanSpace ℝ (Fin d) → ℝ) :
    HasCESolvabilityK split 1 u fK gK fStarK gStarK ↔
      (∫ v, fStarK v = 0 ∧ ∫ v, fK v = 0) ∧ (∫ v, fStarK v • v = 0 ∧ ∫ v, fK v • v = 0) ∧
      (∫ v, energyIntegrand split fStarK gStarK v = 0 ∧
       ∫ v, energyIntegrand split fK gK v = 0) ∧ (fStarK = 0 ∧ gStarK = 0) := by
  rw [hasCESolvabilityK_def, ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl (1 : ℝ)),
    ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl (1 : ℝ))]

theorem integral_coord_mul_eq_zero_of_smul {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Integrable (fun v ↦ f v • v)) (h0 : ∫ v, f v • v = 0) (α : Fin d) :
    ∫ v, v α * f v = 0 := by
  have hp := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) α).integral_comp_comm hf
  simp only [PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul, h0, PiLp.zero_apply] at hp
  simpa only [mul_comm] using hp

theorem energyIntegrand_add {d : ℕ} (split : EnergySplit)
    (f₁ g₁ f₂ g₂ : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    energyIntegrand split (f₁ + f₂) (g₁ + g₂) v =
      energyIntegrand split f₁ g₁ v + energyIntegrand split f₂ g₂ v := by
  cases split <;> simp [energyIntegrand_totalEnergy, energyIntegrand_internalNonTranslational]
  ring

theorem energyIntegrand_smul {d : ℕ} (split : EnergySplit) (c : ℝ)
    (f g : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    energyIntegrand split (c • f) (c • g) v = c * energyIntegrand split f g v := by
  cases split <;> simp [energyIntegrand_totalEnergy, energyIntegrand_internalNonTranslational]
  ring

theorem energyFluxIntegrand_add_coord {d : ℕ} (split : EnergySplit)
    (f₁ g₁ f₂ g₂ : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) (α : Fin d) :
    (energyFluxIntegrand split (f₁ + f₂) (g₁ + g₂) v) α =
      (energyFluxIntegrand split f₁ g₁ v) α + (energyFluxIntegrand split f₂ g₂ v) α := by
  simp only [energyFluxIntegrand_apply, PiLp.smul_apply, smul_eq_mul, energyIntegrand_add]; ring

theorem energyFluxIntegrand_smul_coord {d : ℕ} (split : EnergySplit) (c : ℝ)
    (f g : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) (α : Fin d) :
    (energyFluxIntegrand split (c • f) (c • g) v) α =
      c * (energyFluxIntegrand split f g v) α := by
  simp only [energyFluxIntegrand_apply, PiLp.smul_apply, smul_eq_mul, energyIntegrand_smul]; ring

private lemma eq_zero_of_add_const_mul {a b ε : ℝ} (hε : ε ≠ 0) (hab : a + ε * b = a) : b = 0 :=
  (mul_eq_zero.mp (by linarith)).resolve_left hε

/-- Deriving `HasCESolvabilityK` from a linearized perturbation satisfying `HasConservedMoments`
and `HasQuasiEqMoments` for some `ε ≠ 0`. -/
theorem hasCESolvabilityK_of_linearized {d : ℕ} (split : EnergySplit) (Pr ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (Cᵥ T : ℝ) {ε : ℝ} (hε : ε ≠ 0)
    {fEquil gEquil fK gK fStarK gStarK : EuclideanSpace ℝ (Fin d) → ℝ}
    (hfE : Integrable fEquil) (hfK : Integrable fK) (hfSK : Integrable fStarK)
    (hvfE : Integrable (fun v ↦ fEquil v • v)) (hvfK : Integrable (fun v ↦ fK v • v))
    (hvfSK : Integrable (fun v ↦ fStarK v • v))
    (heE : Integrable (energyIntegrand split fEquil gEquil))
    (heK : Integrable (energyIntegrand split fK gK))
    (heSK : Integrable (energyIntegrand split fStarK gStarK))
    (h2E : ∀ α β, Integrable (fun v ↦ v α * v β * fEquil v))
    (h2K : ∀ α β, Integrable (fun v ↦ v α * v β * fK v))
    (h2SK : ∀ α β, Integrable (fun v ↦ v α * v β * fStarK v))
    (hqE : ∀ α, Integrable (fun v ↦ (energyFluxIntegrand split fEquil gEquil v) α))
    (hqK : ∀ α, Integrable (fun v ↦ (energyFluxIntegrand split fK gK v) α))
    (hqSK : ∀ α, Integrable (fun v ↦ (energyFluxIntegrand split fStarK gStarK v) α))
    (hcons : HasConservedMoments split ρ u Cᵥ T (fEquil + ε • fK) (gEquil + ε • gK)
      fEquil gEquil (fEquil + ε • fStarK) (gEquil + ε • gStarK))
    (hqe : HasQuasiEqMoments split Pr u (fEquil + ε • fK) (gEquil + ε • gK)
      fEquil gEquil (fEquil + ε • fStarK) (gEquil + ε • gStarK)) :
    HasCESolvabilityK split Pr u fK gK fStarK gStarK := by
  rw [hasConservedMoments_def] at hcons
  rcases hcons with ⟨⟨hmS, hmK, hmE⟩, ⟨hpS, hpK, hpE⟩, ⟨heS, heeK, heEq⟩⟩
  have mass0 : ∀ f : EuclideanSpace ℝ (Fin d) → ℝ,
      Integrable f → ∫ v, (fEquil + ε • f) v = ρ → ∫ v, f v = 0 := fun f hf h ↦ by
    have hs : ∫ v, (fEquil + ε • f) v = (∫ v, fEquil v) + ε * ∫ v, f v := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [integral_add hfE (hf.const_mul ε), integral_const_mul]
    rw [h, hmE] at hs; exact eq_zero_of_add_const_mul hε hs.symm
  have mom0 : ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, Integrable (fun v ↦ f v • v) →
      ∫ v, (fEquil + ε • f) v • v = ρ • u → ∫ v, f v • v = 0 := fun f hf h ↦ by
    have hεf : Integrable (fun v ↦ ε • (f v • v)) := hf.smul ε
    have hs : ∫ v, (fEquil + ε • f) v • v = (∫ v, fEquil v • v) + ε • ∫ v, f v • v := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul]
      rw [integral_add hvfE hεf, integral_smul]
    rw [h, hpE] at hs
    exact (smul_eq_zero.mp (by rw [← add_right_inj (ρ • u), add_zero, ← hs])).resolve_left hε
  have en0 : ∀ f g : EuclideanSpace ℝ (Fin d) → ℝ, Integrable (energyIntegrand split f g) →
      ∫ v, energyIntegrand split (fEquil + ε • f) (gEquil + ε • g) v = totalEnergy ρ Cᵥ T u →
      ∫ v, energyIntegrand split f g v = 0 := fun f g hfg h ↦ by
    have hs : ∫ v, energyIntegrand split (fEquil + ε • f) (gEquil + ε • g) v =
        (∫ v, energyIntegrand split fEquil gEquil v) + ε * ∫ v, energyIntegrand split f g v := by
      simp_rw [energyIntegrand_add, energyIntegrand_smul]
      rw [integral_add heE (hfg.const_mul ε), integral_const_mul]
    rw [h, heEq] at hs; exact eq_zero_of_add_const_mul hε hs.symm
  have h2_lin : ∀ f : EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ α β, Integrable (fun v ↦ v α * v β * f v)) → ∀ α β,
      ∫ v, v α * v β * (fEquil + ε • f) v =
        (∫ v, v α * v β * fEquil v) + ε * ∫ v, v α * v β * f v := fun f hf α β ↦ by
    have hεf : Integrable (fun v ↦ ε * (v α * v β * f v)) := (hf α β).const_mul ε
    rw [show (fun v ↦ v α * v β * (fEquil + ε • f) v) =
        fun v ↦ v α * v β * fEquil v + ε * (v α * v β * f v) from
        funext fun v ↦ by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring,
      integral_add (h2E α β) hεf, integral_const_mul]
  have hq_lin : ∀ f g : EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ α, Integrable (fun v ↦ (energyFluxIntegrand split f g v) α)) →
      (∀ α β, Integrable (fun v ↦ v α * v β * f v)) → ∀ α,
      (∫ v, (energyFluxIntegrand split (fEquil + ε • f) (gEquil + ε • g) v) α) -
          ∑ β : Fin d, u β * ∫ v, v β * v α * (fEquil + ε • f) v =
        ((∫ v, (energyFluxIntegrand split fEquil gEquil v) α) -
          ∑ β : Fin d, u β * ∫ v, v β * v α * fEquil v) +
        ε * ((∫ v, (energyFluxIntegrand split f g v) α) -
          ∑ β : Fin d, u β * ∫ v, v β * v α * f v) := fun f g hfg hf2 α ↦ by
    have hflx : ∫ v, (energyFluxIntegrand split (fEquil + ε • f) (gEquil + ε • g) v) α =
        (∫ v, (energyFluxIntegrand split fEquil gEquil v) α) +
          ε * ∫ v, (energyFluxIntegrand split f g v) α := by
      simp_rw [energyFluxIntegrand_add_coord, energyFluxIntegrand_smul_coord]
      rw [integral_add (hqE α) ((hfg α).const_mul ε), integral_const_mul]
    rw [hflx]; simp_rw [h2_lin f hf2 _ α, mul_add, Finset.sum_add_distrib,
      mul_left_comm (u _) ε, ← Finset.mul_sum]; ring
  have hm : ∫ v, fStarK v = 0 ∧ ∫ v, fK v = 0 := ⟨mass0 fStarK hfSK hmS, mass0 fK hfK hmK⟩
  have hp : ∫ v, fStarK v • v = 0 ∧ ∫ v, fK v • v = 0 :=
    ⟨mom0 fStarK hvfSK hpS, mom0 fK hvfK hpK⟩
  have he : ∫ v, energyIntegrand split fStarK gStarK v = 0 ∧
      ∫ v, energyIntegrand split fK gK v = 0 :=
    ⟨en0 fStarK gStarK heSK heS, en0 fK gK heK heeK⟩
  rcases lt_trichotomy Pr 1 with hlt | rfl | hgt
  · rw [hasCESolvabilityK_of_lt_one _ hlt]; rw [hasQuasiEqMoments_of_lt_one split hlt] at hqe
    exact ⟨hm, hp, he, fun α β ↦ eq_zero_of_add_const_mul hε
        (by rw [← h2_lin fStarK h2SK α β]; exact hqe.1 α β),
      fun α ↦ mul_left_cancel₀ hε (by
        have h := hqe.2 α; rw [hq_lin fStarK gStarK hqSK h2SK α, hq_lin fK gK hqK h2K α] at h
        linarith)⟩
  · rw [hasCESolvabilityK_of_eq_one]; rw [hasQuasiEqMoments_of_eq_one] at hqe
    refine ⟨hm, hp, he, ?_⟩
    constructor <;> ext v <;> [have hv := congr_fun hqe.1 v; have hv := congr_fun hqe.2 v] <;>
      exact eq_zero_of_add_const_mul hε
        (by simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hv)
  · rw [hasCESolvabilityK_of_one_lt _ hgt]; rw [hasQuasiEqMoments_of_one_lt split hgt] at hqe
    exact ⟨hm, hp, he, fun α β ↦ mul_left_cancel₀ hε (by
        have h := hqe.1 α β; rw [h2_lin fStarK h2SK α β, h2_lin fK h2K α β] at h; linarith),
      fun α ↦ eq_zero_of_add_const_mul hε (by
        rw [← hq_lin fStarK gStarK hqSK h2SK α]; exact hqe.2 α)⟩

private def oddFEqDiff (T : ℝ) (v : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  fEq 1 1 (EuclideanSpace.single 0 1) 1 T v - fEq 1 1 (EuclideanSpace.single 0 (-1)) 1 T v

private lemma odd_fEq_diff_moments {T : ℝ} (hT : 0 < T) :
    let e₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    Integrable (oddFEqDiff T) ∧ Integrable (fun v ↦ oddFEqDiff T v • v) ∧
    Integrable (fun v ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2 * oddFEqDiff T v) ∧
    Integrable (fun v ↦ v 0 * oddFEqDiff T v) ∧
    Integrable (fun v ↦ v 0 * ((1 / 2 : ℝ) * ‖v‖ ^ 2) * oddFEqDiff T v) ∧
    ∫ v, oddFEqDiff T v = 0 ∧ ∫ v, oddFEqDiff T v • v = (2 : ℝ) • e₁ ∧
    ∫ v, (1 / 2 : ℝ) * ‖v‖ ^ 2 * oddFEqDiff T v = 0 ∧ ∫ v, v 0 * oddFEqDiff T v = 2 ∧
    ∫ v, v 0 * ((1 / 2 : ℝ) * ‖v‖ ^ 2) * oddFEqDiff T v = 3 * T + 1 := by
  intro e₁; let em₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (-1 : ℝ)
  have h1p := integrable_fEq 1 1 e₁ one_pos hT; have h1m := integrable_fEq 1 1 em₁ one_pos hT
  have hsp := integrable_smul_fEq 1 1 e₁ one_pos hT
  have hsm := integrable_smul_fEq 1 1 em₁ one_pos hT
  have hhp := integrable_half_norm_sq_mul_fEq 1 1 e₁ one_pos hT
  have hhm := integrable_half_norm_sq_mul_fEq 1 1 em₁ one_pos hT
  have hcp := integrable_coord_mul_fEq 1 1 e₁ one_pos hT 0
  have hcm := integrable_coord_mul_fEq 1 1 em₁ one_pos hT 0
  have hchp := integrable_coord_mul_half_norm_sq_mul_fEq 1 1 e₁ one_pos hT 0
  have hchm := integrable_coord_mul_half_norm_sq_mul_fEq 1 1 em₁ one_pos hT 0
  have hn1 : ‖e₁‖ = 1 := by simp [e₁]
  have hn2 : ‖em₁‖ = 1 := by simp [em₁]
  refine ⟨h1p.sub h1m, (hsp.sub hsm).congr (Eventually.of_forall fun v ↦ by
      simp only [oddFEqDiff, e₁, em₁, Pi.sub_apply, sub_smul]),
    (hhp.sub hhm).congr
      (Eventually.of_forall fun v ↦ by simp only [oddFEqDiff, Pi.sub_apply]; ring),
    (hcp.sub hcm).congr
      (Eventually.of_forall fun v ↦ by simp only [oddFEqDiff, Pi.sub_apply]; ring),
    (hchp.sub hchm).congr (Eventually.of_forall fun v ↦ by
      simp only [oddFEqDiff, Pi.sub_apply]; ring), ?_, ?_, ?_, ?_, ?_⟩
  · rw [show (fun v ↦ oddFEqDiff T v) = fun v ↦ fEq 1 1 e₁ 1 T v - fEq 1 1 em₁ 1 T v by
        ext v; rfl,
      integral_sub h1p h1m, integral_fEq 1 1 e₁ one_pos hT, integral_fEq 1 1 em₁ one_pos hT,
      sub_self]
  · rw [show (fun v ↦ oddFEqDiff T v • v) =
        fun v ↦ fEq 1 1 e₁ 1 T v • v - fEq 1 1 em₁ 1 T v • v by
        ext v; simp only [oddFEqDiff, e₁, em₁, sub_smul],
      integral_sub hsp hsm, integral_smul_fEq 1 1 e₁ one_pos hT,
      integral_smul_fEq 1 1 em₁ one_pos hT]
    ext α; obtain rfl := Fin.eq_zero α; simp [e₁, em₁]; norm_num
  · rw [show (fun v ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2 * oddFEqDiff T v) = fun v ↦
        (1 / 2 : ℝ) * ‖v‖ ^ 2 * fEq 1 1 e₁ 1 T v - (1 / 2 : ℝ) * ‖v‖ ^ 2 * fEq 1 1 em₁ 1 T v by
        ext v; simp only [oddFEqDiff]; ring,
      integral_sub hhp hhm, integral_half_norm_sq_mul_fEq 1 1 e₁ one_pos hT,
      integral_half_norm_sq_mul_fEq 1 1 em₁ one_pos hT, hn1, hn2]; ring
  · rw [show (fun v ↦ v 0 * oddFEqDiff T v) =
        fun v ↦ v 0 * fEq 1 1 e₁ 1 T v - v 0 * fEq 1 1 em₁ 1 T v by
        ext v; simp only [oddFEqDiff]; ring,
      integral_sub hcp hcm, integral_coord_mul_fEq 1 1 e₁ one_pos hT 0,
      integral_coord_mul_fEq 1 1 em₁ one_pos hT 0]; simp [e₁, em₁]; norm_num
  · rw [show (fun v ↦ v 0 * ((1 / 2 : ℝ) * ‖v‖ ^ 2) * oddFEqDiff T v) = fun v ↦
        v 0 * ((1 / 2 : ℝ) * ‖v‖ ^ 2) * fEq 1 1 e₁ 1 T v -
          v 0 * ((1 / 2 : ℝ) * ‖v‖ ^ 2) * fEq 1 1 em₁ 1 T v by
        ext v; simp only [oddFEqDiff]; ring,
      integral_sub hchp hchm, integral_coord_mul_half_norm_sq_mul_fEq 1 1 e₁ one_pos hT 0,
      integral_coord_mul_half_norm_sq_mul_fEq 1 1 em₁ one_pos hT 0, hn1, hn2]
    simp [e₁, em₁]; ring

/-- Source-discrepancy disproof for `\label{eq:Solvability_QE_Pr<1_quasiconserved}`
(`_main.tex:1838`): for split `II` and `Pr < 1`, the true solvability condition puts `f^{(k)}`
(not `f^{*(k)}`) in the `v (v²/2)` term on the RHS, whereas `f^{*(k)}` fails for an explicit
distribution. -/
theorem ceSolvability_splitII_pr_lt_one_disproof :
    (∀ {d : ℕ} {Pr : ℝ}, Pr < 1 → ∀ {u : EuclideanSpace ℝ (Fin d)}
        {fK gK fStarK gStarK : EuclideanSpace ℝ (Fin d) → ℝ},
        HasCESolvabilityK .internalNonTranslational Pr u fK gK fStarK gStarK → ∀ α : Fin d,
          ∫ v, (energyFluxIntegrand .internalNonTranslational fStarK gStarK v) α =
            (∫ v, (v α * gK v + v α * ((1 / 2 : ℝ) * ‖v‖ ^ 2) * fK v)) -
              ∑ β : Fin d, u β * ∫ v, v β * v α * fK v) ∧
    (∃ (fK gK fStarK gStarK : EuclideanSpace ℝ (Fin 1) → ℝ),
      Integrable fK ∧ Integrable gK ∧ Integrable fStarK ∧ Integrable gStarK ∧
      Integrable (fun v ↦ fK v • v) ∧ Integrable (fun v ↦ fStarK v • v) ∧
      Integrable (energyIntegrand .internalNonTranslational fK gK) ∧
      Integrable (energyIntegrand .internalNonTranslational fStarK gStarK) ∧
      (∀ α, Integrable (fun v ↦ (energyFluxIntegrand .internalNonTranslational fK gK v) α)) ∧
      (∀ α, Integrable (fun v ↦
        (energyFluxIntegrand .internalNonTranslational fStarK gStarK v) α)) ∧
      HasCESolvabilityK .internalNonTranslational (1 / 2) (0 : EuclideanSpace ℝ (Fin 1))
        fK gK fStarK gStarK ∧
      (∫ v, (energyFluxIntegrand .internalNonTranslational fStarK gStarK v) 0) -
          ∑ β : Fin 1, (0 : EuclideanSpace ℝ (Fin 1)) β * ∫ v, v β * v 0 * fStarK v ≠
        (∫ v, (v 0 * gK v + v 0 * ((1 / 2 : ℝ) * ‖v‖ ^ 2) * fStarK v)) -
          ∑ β : Fin 1, (0 : EuclideanSpace ℝ (Fin 1)) β * ∫ v, v β * v 0 * fK v) := by
  refine ⟨fun {d Pr} hPr {u fK gK fStarK gStarK} hsol α ↦ ?_, ?_⟩
  · rw [hasCESolvabilityK_of_lt_one _ hPr] at hsol
    have hzero : ∑ β : Fin d, u β * ∫ v, v β * v α * fStarK v = 0 :=
      Finset.sum_eq_zero fun β _ ↦ by rw [hsol.2.2.2.1 β α, mul_zero]
    have h2 := hsol.2.2.2.2 α; rw [hzero, sub_zero] at h2; rw [h2]; congr 1
    refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
    dsimp only; rw [energyFluxIntegrand_apply, PiLp.smul_apply, smul_eq_mul,
      energyIntegrand_internalNonTranslational]; ring
  · obtain ⟨hF1, hvF1, hhF1, hcF1, hchF1, hi1, hm1, hhv1, hcv1, hchv1⟩ :=
      odd_fEq_diff_moments (T := 1) one_pos
    obtain ⟨hF2, hvF2, hhF2, _, hchF2, hi2, hm2, hhv2, _, hchv2⟩ :=
      odd_fEq_diff_moments (T := 2) two_pos
    let fK : EuclideanSpace ℝ (Fin 1) → ℝ := fun v ↦ oddFEqDiff 2 v - oddFEqDiff 1 v
    let gK : EuclideanSpace ℝ (Fin 1) → ℝ := fun v ↦ -(3 / 2 : ℝ) * oddFEqDiff 1 v
    have hvg_int : Integrable (fun v ↦ v 0 * gK v) :=
      (hcF1.const_mul (-(3 / 2 : ℝ))).congr (Eventually.of_forall fun v ↦ by dsimp [gK]; ring)
    have hvf3_int : Integrable (fun v ↦ v 0 * ((1 / 2 : ℝ) * ‖v‖ ^ 2) * fK v) :=
      (hchF2.sub hchF1).congr (Eventually.of_forall fun v ↦ by simp only [Pi.sub_apply, fK]; ring)
    have hvgK : ∫ v, v 0 * gK v = -3 := by
      rw [show (fun v ↦ v 0 * gK v) = fun v ↦ -(3 / 2 : ℝ) * (v 0 * oddFEqDiff 1 v) by
          ext v; dsimp only [gK]; ring, integral_const_mul, hcv1]; norm_num
    have hv3_fK : ∫ v, v 0 * ((1 / 2 : ℝ) * ‖v‖ ^ 2) * fK v = 3 := by
      rw [show (fun v ↦ v 0 * ((1 / 2 : ℝ) * ‖v‖ ^ 2) * fK v) = fun v ↦
          v 0 * ((1 / 2 : ℝ) * ‖v‖ ^ 2) * oddFEqDiff 2 v -
            v 0 * ((1 / 2 : ℝ) * ‖v‖ ^ 2) * oddFEqDiff 1 v by ext v; dsimp only [fK]; ring,
        integral_sub hchF2 hchF1, hchv2, hchv1]; norm_num
    refine ⟨fK, gK, 0, 0, hF2.sub hF1, hF1.const_mul _, integrable_zero _ _ _,
      integrable_zero _ _ _, (hvF2.sub hvF1).congr (Eventually.of_forall fun v ↦ by
        simp only [fK, Pi.sub_apply, sub_smul]),
      by simp only [Pi.zero_apply, zero_smul]; exact integrable_zero _ _ _,
      ((hF1.const_mul (-(3 / 2 : ℝ))).add (hhF2.sub hhF1)).congr (Eventually.of_forall fun v ↦ by
        simp [energyIntegrand_internalNonTranslational, gK, fK]; ring),
      (integrable_zero _ _ _).congr (Eventually.of_forall fun v ↦ by
        simp [energyIntegrand_internalNonTranslational]),
      fun α ↦ by
        obtain rfl := Fin.eq_zero α
        exact (hvg_int.add hvf3_int).congr (Eventually.of_forall fun v ↦ by
          simp [energyFluxIntegrand_apply, energyIntegrand_internalNonTranslational]; ring),
      fun α ↦ by
        simp [energyFluxIntegrand_apply, energyIntegrand_internalNonTranslational], ?_, ?_⟩
    · rw [hasCESolvabilityK_of_lt_one _ (by norm_num)]
      refine ⟨⟨by simp, by rw [integral_sub hF2 hF1, hi2, hi1, sub_self]⟩,
        ⟨by simp, by
          rw [show (fun v ↦ fK v • v) = fun v ↦ oddFEqDiff 2 v • v - oddFEqDiff 1 v • v by
              ext v; dsimp only [fK]; rw [sub_smul],
            integral_sub hvF2 hvF1, hm2, hm1, sub_self]⟩,
        ⟨by simp [energyIntegrand_internalNonTranslational], by
          have h0a : Integrable (fun v ↦ -(3 / 2 : ℝ) * oddFEqDiff 1 v) := hF1.const_mul _
          have h0b : Integrable (fun v ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2 * oddFEqDiff 2 v -
              (1 / 2 : ℝ) * ‖v‖ ^ 2 * oddFEqDiff 1 v) := hhF2.sub hhF1
          rw [show (fun v ↦ energyIntegrand .internalNonTranslational fK gK v) = fun v ↦
              -(3 / 2 : ℝ) * oddFEqDiff 1 v + ((1 / 2 : ℝ) * ‖v‖ ^ 2 * oddFEqDiff 2 v -
                (1 / 2 : ℝ) * ‖v‖ ^ 2 * oddFEqDiff 1 v) by
              ext v; rw [energyIntegrand_internalNonTranslational]; dsimp only [gK, fK]; ring,
            integral_add h0a h0b, integral_const_mul, integral_sub hhF2 hhF1, hi1, hhv2, hhv1]
          ring⟩, ⟨fun α β ↦ by simp, fun α ↦ ?_⟩⟩
      obtain rfl := Fin.eq_zero α
      simp only [PiLp.zero_apply, Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero,
        energyFluxIntegrand_apply, PiLp.smul_apply, smul_eq_mul,
        energyIntegrand_internalNonTranslational, mul_zero, add_zero, integral_zero]
      rw [show (fun v : EuclideanSpace ℝ (Fin 1) ↦ (gK v + (1 / 2 : ℝ) * ‖v‖ ^ 2 * fK v) * v 0) =
          fun v ↦ v 0 * gK v + v 0 * ((1 / 2 : ℝ) * ‖v‖ ^ 2) * fK v by ext v; ring,
        integral_add hvg_int hvf3_int, hvgK, hv3_fK]; norm_num
    · simp only [energyFluxIntegrand_apply, PiLp.smul_apply, smul_eq_mul,
        energyIntegrand_internalNonTranslational, Pi.zero_apply, mul_zero, add_zero, zero_mul,
        integral_zero, PiLp.zero_apply, Finset.sum_const_zero, sub_zero]
      rw [hvgK]; norm_num

end Papers.arxiv_2510_04197
