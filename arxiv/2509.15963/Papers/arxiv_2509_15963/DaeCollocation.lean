module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michail Kavousanakis, Gianluca Fabiani,
   Anastasia Georgiou, Constantinos Siettos, Panagiotis Kevrekidis, Ioannis Kevrekidis, "Going
   with the Flow: Solving for Symmetry-Driven PDE dynamics with Physics-informed Neural
   Networks", arXiv:2509.15963 (arXiv:2509.15963v1), https://arxiv.org/abs/2509.15963v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Coupled PDE-DAE PINN Collocation Losses, Warm-Up Preconditioning, and `tanh` Realizations

This module formalizes Section 4 and Remark 4.1 of Kavousanakis, Fabiani, Georgiou, Siettos,
Kevrekidis, and Kevrekidis, *"Going with the Flow: Solving for Symmetry-Driven PDE dynamics with
Physics-informed Neural Networks"* (`arXiv:2509.15963v1`), proved under standard Lean axioms.

1. **Coupled differential-algebraic collocation losses**:
   finite-grid residual functionals `daePdeLoss`, `daeAlgLoss`, `daeBcLoss`, `daeIcLoss`, and the
   weighted total objective `daeTotalLoss`, together with nonnegativity, exact zero-residual
   characterizations under positive weights (`daeTotalLoss_eq_zero_iff`), and global optimality
   (`isMinOn_daeTotalLoss_of_exact`) of classical PDE-DAE solutions.
2. **Constant-in-time warm-up preconditioning**:
   the warm-up objective `warmupLoss` penalizing deviation from `u₀(x)` across all collocation
   times, and simultaneous vanishing of `warmupLoss` and `daeIcLoss` on `(x, t) ↦ u₀ x`.
3. **Hyperbolic-tangent feedforward realizations and smoothness**:
   1D and 2D scalar space-time field realizations `realizeTanhField1D` and `realizeTanhField2D`,
   parameter-trajectory realizations `realizeTanhParams`, and `C^∞` regularity (`ContDiff ℝ ⊤`) of
   all three `Real.tanh`-activated `NeuralNetwork.ANNChain` architectures.

## Main declarations

- **Collocation losses**: `daePdeLoss`, `daeAlgLoss`, `daeBcLoss`, `daeIcLoss`, `daeTotalLoss`,
  `daePdeLoss_nonneg`, `daeAlgLoss_nonneg`, `daeBcLoss_nonneg`, `daeIcLoss_nonneg`,
  `daeTotalLoss_nonneg`, `daePdeLoss_eq_zero_iff`, `daeAlgLoss_eq_zero_iff`,
  `daeBcLoss_eq_zero_iff`, `daeIcLoss_eq_zero_iff`, `daeTotalLoss_eq_zero_iff`,
  `isMinOn_daeTotalLoss_of_exact`.
- **Warm-up preconditioning**: `warmupLoss`, `warmupLoss_nonneg`, `warmupLoss_eq_zero_iff`,
  `warmupLoss_const_time_eq_zero`, `daeIcLoss_const_time_eq_zero`.
- **Smooth `tanh` network realizations**: `realizeTanhField1D`, `realizeTanhField2D`,
  `realizeTanhParams`, `contDiff_realizeTanhField1D`, `contDiff_realizeTanhField2D`,
  `contDiff_realizeTanhParams`.

## Source correspondence

From `AA_main_Arxiv.tex`:
- Section 4 (lines 365–427): coupled PDE-DAE collocation residuals and weighted total loss
  `\label{eq:lossterm}`.
- Section 5 preamble and Remark 4.1 (lines 438–446): `tanh`-activated feedforward architectures and
  constant-in-time initial-condition warm-up preconditioning.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Sections 3 and 5).
-/

public section

namespace Papers.arxiv_2509_15963

section CoupledDaePinn

variable {X P : Type*} {m : ℕ}

/-- PDE collocation residual sum
`∑_{x ∈ xGrid} ∑_{t ∈ tGrid} (∂_t u(x, t) - Lop(u(·, t), p(t))(x))^2`. -/
noncomputable def daePdeLoss (xGrid : Finset X) (tGrid : Finset ℝ)
    (Lop : (X → ℝ) → P → X → ℝ) (u : X → ℝ → ℝ) (p : ℝ → P) : ℝ :=
  ∑ x ∈ xGrid, ∑ t ∈ tGrid, (deriv (u x) t - Lop (fun z ↦ u z t) (p t) x) ^ 2

lemma daePdeLoss_def (xGrid : Finset X) (tGrid : Finset ℝ)
    (Lop : (X → ℝ) → P → X → ℝ) (u : X → ℝ → ℝ) (p : ℝ → P) :
    daePdeLoss xGrid tGrid Lop u p =
      ∑ x ∈ xGrid, ∑ t ∈ tGrid, (deriv (u x) t - Lop (fun z ↦ u z t) (p t) x) ^ 2 := by rfl

/-- Algebraic-closure collocation loss `∑_{j : Fin m} ∑_{t ∈ tGrid} (alg j (u(·, t)) (p t))^2`. -/
def daeAlgLoss (tGrid : Finset ℝ) (alg : Fin m → (X → ℝ) → P → ℝ)
    (u : X → ℝ → ℝ) (p : ℝ → P) : ℝ :=
  ∑ j : Fin m, ∑ t ∈ tGrid, (alg j (fun z ↦ u z t) (p t)) ^ 2

lemma daeAlgLoss_def (tGrid : Finset ℝ) (alg : Fin m → (X → ℝ) → P → ℝ)
    (u : X → ℝ → ℝ) (p : ℝ → P) :
    daeAlgLoss tGrid alg u p =
      ∑ j : Fin m, ∑ t ∈ tGrid, (alg j (fun z ↦ u z t) (p t)) ^ 2 := by rfl

/-- Boundary-condition collocation loss
`∑_{x ∈ bcGrid} ∑_{t ∈ tGrid} (Bop(u(·, t))(x) - g(x, t))^2`. -/
def daeBcLoss (bcGrid : Finset X) (tGrid : Finset ℝ) (Bop : (X → ℝ) → X → ℝ)
    (g : X → ℝ → ℝ) (u : X → ℝ → ℝ) : ℝ :=
  ∑ x ∈ bcGrid, ∑ t ∈ tGrid, (Bop (fun z ↦ u z t) x - g x t) ^ 2

lemma daeBcLoss_def (bcGrid : Finset X) (tGrid : Finset ℝ) (Bop : (X → ℝ) → X → ℝ)
    (g : X → ℝ → ℝ) (u : X → ℝ → ℝ) :
    daeBcLoss bcGrid tGrid Bop g u =
      ∑ x ∈ bcGrid, ∑ t ∈ tGrid, (Bop (fun z ↦ u z t) x - g x t) ^ 2 := by rfl

/-- Initial-condition collocation loss `∑_{x ∈ xGrid} (u(x, t₀) - u₀(x))^2`. -/
def daeIcLoss (xGrid : Finset X) (t₀ : ℝ) (u₀ : X → ℝ) (u : X → ℝ → ℝ) : ℝ :=
  ∑ x ∈ xGrid, (u x t₀ - u₀ x) ^ 2

lemma daeIcLoss_def (xGrid : Finset X) (t₀ : ℝ) (u₀ : X → ℝ) (u : X → ℝ → ℝ) :
    daeIcLoss xGrid t₀ u₀ u = ∑ x ∈ xGrid, (u x t₀ - u₀ x) ^ 2 := by rfl

/-- Total weighted PINN collocation loss for a coupled differential-algebraic PDE system. -/
noncomputable def daeTotalLoss (wPde wAlg wBc wIc : ℝ) (xGrid bcGrid : Finset X)
    (tGrid : Finset ℝ) (Lop : (X → ℝ) → P → X → ℝ) (alg : Fin m → (X → ℝ) → P → ℝ)
    (Bop : (X → ℝ) → X → ℝ) (g : X → ℝ → ℝ) (t₀ : ℝ) (u₀ : X → ℝ)
    (u : X → ℝ → ℝ) (p : ℝ → P) : ℝ :=
  wPde * daePdeLoss xGrid tGrid Lop u p + wAlg * daeAlgLoss tGrid alg u p +
    wBc * daeBcLoss bcGrid tGrid Bop g u + wIc * daeIcLoss xGrid t₀ u₀ u

lemma daeTotalLoss_def (wPde wAlg wBc wIc : ℝ) (xGrid bcGrid : Finset X)
    (tGrid : Finset ℝ) (Lop : (X → ℝ) → P → X → ℝ) (alg : Fin m → (X → ℝ) → P → ℝ)
    (Bop : (X → ℝ) → X → ℝ) (g : X → ℝ → ℝ) (t₀ : ℝ) (u₀ : X → ℝ)
    (u : X → ℝ → ℝ) (p : ℝ → P) :
    daeTotalLoss wPde wAlg wBc wIc xGrid bcGrid tGrid Lop alg Bop g t₀ u₀ u p =
      wPde * daePdeLoss xGrid tGrid Lop u p + wAlg * daeAlgLoss tGrid alg u p +
        wBc * daeBcLoss bcGrid tGrid Bop g u + wIc * daeIcLoss xGrid t₀ u₀ u := by rfl

theorem daePdeLoss_nonneg (xGrid : Finset X) (tGrid : Finset ℝ)
    (Lop : (X → ℝ) → P → X → ℝ) (u : X → ℝ → ℝ) (p : ℝ → P) :
    0 ≤ daePdeLoss xGrid tGrid Lop u p :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem daeAlgLoss_nonneg (tGrid : Finset ℝ) (alg : Fin m → (X → ℝ) → P → ℝ)
    (u : X → ℝ → ℝ) (p : ℝ → P) : 0 ≤ daeAlgLoss tGrid alg u p :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem daeBcLoss_nonneg (bcGrid : Finset X) (tGrid : Finset ℝ)
    (Bop : (X → ℝ) → X → ℝ) (g : X → ℝ → ℝ) (u : X → ℝ → ℝ) :
    0 ≤ daeBcLoss bcGrid tGrid Bop g u :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem daeIcLoss_nonneg (xGrid : Finset X) (t₀ : ℝ) (u₀ : X → ℝ) (u : X → ℝ → ℝ) :
    0 ≤ daeIcLoss xGrid t₀ u₀ u := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Nonnegativity of `daeTotalLoss` for nonnegative penalty weights. -/
theorem daeTotalLoss_nonneg {wPde wAlg wBc wIc : ℝ}
    (hwPde : 0 ≤ wPde) (hwAlg : 0 ≤ wAlg) (hwBc : 0 ≤ wBc) (hwIc : 0 ≤ wIc)
    (xGrid bcGrid : Finset X) (tGrid : Finset ℝ)
    (Lop : (X → ℝ) → P → X → ℝ) (alg : Fin m → (X → ℝ) → P → ℝ)
    (Bop : (X → ℝ) → X → ℝ) (g : X → ℝ → ℝ) (t₀ : ℝ) (u₀ : X → ℝ)
    (u : X → ℝ → ℝ) (p : ℝ → P) :
    0 ≤ daeTotalLoss wPde wAlg wBc wIc xGrid bcGrid tGrid Lop alg Bop g t₀ u₀ u p := by
  have h1 := mul_nonneg hwPde (daePdeLoss_nonneg xGrid tGrid Lop u p)
  have h2 := mul_nonneg hwAlg (daeAlgLoss_nonneg tGrid alg u p)
  have h3 := mul_nonneg hwBc (daeBcLoss_nonneg bcGrid tGrid Bop g u)
  have h4 := mul_nonneg hwIc (daeIcLoss_nonneg xGrid t₀ u₀ u)
  rw [daeTotalLoss_def]; linarith

private lemma doubleSumSq_eq_zero_iff {α β : Type*} (s : Finset α) (t : Finset β)
    (f : α → β → ℝ) :
    (∑ a ∈ s, ∑ b ∈ t, f a b ^ 2) = 0 ↔ ∀ a ∈ s, ∀ b ∈ t, f a b = 0 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  refine forall₂_congr fun _ _ ↦ ?_
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]; simp

@[simp, grind =]
theorem daePdeLoss_eq_zero_iff (xGrid : Finset X) (tGrid : Finset ℝ)
    (Lop : (X → ℝ) → P → X → ℝ) (u : X → ℝ → ℝ) (p : ℝ → P) :
    daePdeLoss xGrid tGrid Lop u p = 0 ↔
      ∀ x ∈ xGrid, ∀ t ∈ tGrid, deriv (u x) t = Lop (fun z ↦ u z t) (p t) x := by
  simp [daePdeLoss_def, doubleSumSq_eq_zero_iff, sub_eq_zero]

@[simp, grind =]
theorem daeAlgLoss_eq_zero_iff (tGrid : Finset ℝ) (alg : Fin m → (X → ℝ) → P → ℝ)
    (u : X → ℝ → ℝ) (p : ℝ → P) :
    daeAlgLoss tGrid alg u p = 0 ↔ ∀ (j : Fin m), ∀ t ∈ tGrid, alg j (fun z ↦ u z t) (p t) = 0 := by
  simp [daeAlgLoss_def, doubleSumSq_eq_zero_iff]

@[simp, grind =]
theorem daeBcLoss_eq_zero_iff (bcGrid : Finset X) (tGrid : Finset ℝ)
    (Bop : (X → ℝ) → X → ℝ) (g : X → ℝ → ℝ) (u : X → ℝ → ℝ) :
    daeBcLoss bcGrid tGrid Bop g u = 0 ↔
      ∀ x ∈ bcGrid, ∀ t ∈ tGrid, Bop (fun z ↦ u z t) x = g x t := by
  simp [daeBcLoss_def, doubleSumSq_eq_zero_iff, sub_eq_zero]

@[simp, grind =]
theorem daeIcLoss_eq_zero_iff (xGrid : Finset X) (t₀ : ℝ) (u₀ : X → ℝ) (u : X → ℝ → ℝ) :
    daeIcLoss xGrid t₀ u₀ u = 0 ↔ ∀ x ∈ xGrid, u x t₀ = u₀ x := by
  rw [daeIcLoss_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]; simp [sub_eq_zero]

/-- For strictly positive penalty weights, `daeTotalLoss` vanishes if and only if all PDE,
algebraic-closure, boundary, and initial residuals vanish across the collocation grids. -/
theorem daeTotalLoss_eq_zero_iff {wPde wAlg wBc wIc : ℝ}
    (hwPde : 0 < wPde) (hwAlg : 0 < wAlg) (hwBc : 0 < wBc) (hwIc : 0 < wIc)
    (xGrid bcGrid : Finset X) (tGrid : Finset ℝ)
    (Lop : (X → ℝ) → P → X → ℝ) (alg : Fin m → (X → ℝ) → P → ℝ)
    (Bop : (X → ℝ) → X → ℝ) (g : X → ℝ → ℝ) (t₀ : ℝ) (u₀ : X → ℝ)
    (u : X → ℝ → ℝ) (p : ℝ → P) :
    daeTotalLoss wPde wAlg wBc wIc xGrid bcGrid tGrid Lop alg Bop g t₀ u₀ u p = 0 ↔
      (∀ x ∈ xGrid, ∀ t ∈ tGrid, deriv (u x) t = Lop (fun z ↦ u z t) (p t) x) ∧
        (∀ (j : Fin m), ∀ t ∈ tGrid, alg j (fun z ↦ u z t) (p t) = 0) ∧
        (∀ x ∈ bcGrid, ∀ t ∈ tGrid, Bop (fun z ↦ u z t) x = g x t) ∧
        (∀ x ∈ xGrid, u x t₀ = u₀ x) := by
  rw [← daePdeLoss_eq_zero_iff, ← daeAlgLoss_eq_zero_iff,
    ← daeBcLoss_eq_zero_iff, ← daeIcLoss_eq_zero_iff]
  have hpde := mul_nonneg hwPde.le (daePdeLoss_nonneg xGrid tGrid Lop u p)
  have halg := mul_nonneg hwAlg.le (daeAlgLoss_nonneg tGrid alg u p)
  have hbc := mul_nonneg hwBc.le (daeBcLoss_nonneg bcGrid tGrid Bop g u)
  have hic := mul_nonneg hwIc.le (daeIcLoss_nonneg xGrid t₀ u₀ u)
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2, h3, h4⟩ ↦ by simp [daeTotalLoss_def, h1, h2, h3, h4]⟩
  rw [daeTotalLoss_def] at h
  exact ⟨(mul_eq_zero.mp (by linarith : wPde * daePdeLoss xGrid tGrid Lop u p = 0)).resolve_left
      hwPde.ne',
    (mul_eq_zero.mp (by linarith : wAlg * daeAlgLoss tGrid alg u p = 0)).resolve_left hwAlg.ne',
    (mul_eq_zero.mp (by linarith : wBc * daeBcLoss bcGrid tGrid Bop g u = 0)).resolve_left hwBc.ne',
    (mul_eq_zero.mp (by linarith : wIc * daeIcLoss xGrid t₀ u₀ u = 0)).resolve_left hwIc.ne'⟩

/-- Any exact collocation solution pair `(u, p)` is a global minimizer of `daeTotalLoss` on
`Set.univ` whenever the weights are nonnegative. -/
theorem isMinOn_daeTotalLoss_of_exact {wPde wAlg wBc wIc : ℝ}
    (hwPde : 0 ≤ wPde) (hwAlg : 0 ≤ wAlg) (hwBc : 0 ≤ wBc) (hwIc : 0 ≤ wIc)
    (xGrid bcGrid : Finset X) (tGrid : Finset ℝ)
    (Lop : (X → ℝ) → P → X → ℝ) (alg : Fin m → (X → ℝ) → P → ℝ)
    (Bop : (X → ℝ) → X → ℝ) (g : X → ℝ → ℝ) (t₀ : ℝ) (u₀ : X → ℝ)
    {u : X → ℝ → ℝ} {p : ℝ → P}
    (hPde : ∀ x ∈ xGrid, ∀ t ∈ tGrid, deriv (u x) t = Lop (fun z ↦ u z t) (p t) x)
    (hAlg : ∀ (j : Fin m), ∀ t ∈ tGrid, alg j (fun z ↦ u z t) (p t) = 0)
    (hBc : ∀ x ∈ bcGrid, ∀ t ∈ tGrid, Bop (fun z ↦ u z t) x = g x t)
    (hIc : ∀ x ∈ xGrid, u x t₀ = u₀ x) :
    IsMinOn (fun q : (X → ℝ → ℝ) × (ℝ → P) ↦
      daeTotalLoss wPde wAlg wBc wIc xGrid bcGrid tGrid Lop alg Bop g t₀ u₀ q.1 q.2)
      Set.univ (u, p) := by
  intro q _
  have hz : daeTotalLoss wPde wAlg wBc wIc xGrid bcGrid tGrid Lop alg Bop g t₀ u₀ u p = 0 := by
    rw [daeTotalLoss_def, (daePdeLoss_eq_zero_iff xGrid tGrid Lop u p).mpr hPde,
      (daeAlgLoss_eq_zero_iff tGrid alg u p).mpr hAlg,
      (daeBcLoss_eq_zero_iff bcGrid tGrid Bop g u).mpr hBc,
      (daeIcLoss_eq_zero_iff xGrid t₀ u₀ u).mpr hIc]; ring
  change daeTotalLoss wPde wAlg wBc wIc xGrid bcGrid tGrid Lop alg Bop g t₀ u₀ u p ≤
    daeTotalLoss wPde wAlg wBc wIc xGrid bcGrid tGrid Lop alg Bop g t₀ u₀ q.1 q.2
  rw [hz]
  exact daeTotalLoss_nonneg hwPde hwAlg hwBc hwIc xGrid bcGrid tGrid Lop alg Bop g t₀ u₀ q.1 q.2

/-- Warm-up preconditioning collocation loss penalizing deviation of `u(x, t)` from `u₀(x)`. -/
def warmupLoss (xGrid : Finset X) (tGrid : Finset ℝ) (u₀ : X → ℝ) (u : X → ℝ → ℝ) : ℝ :=
  ∑ x ∈ xGrid, ∑ t ∈ tGrid, (u x t - u₀ x) ^ 2

lemma warmupLoss_def (xGrid : Finset X) (tGrid : Finset ℝ) (u₀ : X → ℝ) (u : X → ℝ → ℝ) :
    warmupLoss xGrid tGrid u₀ u = ∑ x ∈ xGrid, ∑ t ∈ tGrid, (u x t - u₀ x) ^ 2 := by rfl

theorem warmupLoss_nonneg (xGrid : Finset X) (tGrid : Finset ℝ) (u₀ : X → ℝ) (u : X → ℝ → ℝ) :
    0 ≤ warmupLoss xGrid tGrid u₀ u :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

@[simp, grind =]
theorem warmupLoss_eq_zero_iff (xGrid : Finset X) (tGrid : Finset ℝ)
    (u₀ : X → ℝ) (u : X → ℝ → ℝ) :
    warmupLoss xGrid tGrid u₀ u = 0 ↔ ∀ x ∈ xGrid, ∀ t ∈ tGrid, u x t = u₀ x := by
  simp [warmupLoss_def, doubleSumSq_eq_zero_iff, sub_eq_zero]

/-- Constant-in-time extension `(x, t) ↦ u₀ x` achieves zero `warmupLoss`. -/
@[simp, grind =]
theorem warmupLoss_const_time_eq_zero (xGrid : Finset X) (tGrid : Finset ℝ) (u₀ : X → ℝ) :
    warmupLoss xGrid tGrid u₀ (fun x _ ↦ u₀ x) = 0 := by simp [warmupLoss_eq_zero_iff]

/-- Constant-in-time extension `(x, t) ↦ u₀ x` simultaneously achieves zero `daeIcLoss` at `t₀`. -/
@[simp, grind =]
theorem daeIcLoss_const_time_eq_zero (xGrid : Finset X) (t₀ : ℝ) (u₀ : X → ℝ) :
    daeIcLoss xGrid t₀ u₀ (fun x _ ↦ u₀ x) = 0 := by simp [daeIcLoss_eq_zero_iff]

/-- Scalar 1D space-time field realization `(x, t) ↦ netU.realize Real.tanh ![x, t] 0`. -/
noncomputable def realizeTanhField1D (netU : NeuralNetwork.ANNChain 2 1) (x t : ℝ) : ℝ :=
  netU.realize Real.tanh ![x, t] 0

lemma realizeTanhField1D_def (netU : NeuralNetwork.ANNChain 2 1) (x t : ℝ) :
    realizeTanhField1D netU x t = netU.realize Real.tanh ![x, t] 0 := by rfl

@[simp, grind =]
lemma realizeTanhField1D_apply (netU : NeuralNetwork.ANNChain 2 1) (x t : ℝ) :
    realizeTanhField1D netU x t = netU.realize Real.tanh ![x, t] 0 := by rfl

/-- Scalar 2D space-time field realization `(ξ, η, τ) ↦ netU.realize Real.tanh ![ξ, η, τ] 0`. -/
noncomputable def realizeTanhField2D (netU : NeuralNetwork.ANNChain 3 1) (ξ η τ : ℝ) : ℝ :=
  netU.realize Real.tanh ![ξ, η, τ] 0

lemma realizeTanhField2D_def (netU : NeuralNetwork.ANNChain 3 1) (ξ η τ : ℝ) :
    realizeTanhField2D netU ξ η τ = netU.realize Real.tanh ![ξ, η, τ] 0 := by rfl

@[simp, grind =]
lemma realizeTanhField2D_apply (netU : NeuralNetwork.ANNChain 3 1) (ξ η τ : ℝ) :
    realizeTanhField2D netU ξ η τ = netU.realize Real.tanh ![ξ, η, τ] 0 := by rfl

/-- Parameter trajectory realization `t ↦ netP.realize Real.tanh ![t]`. -/
noncomputable def realizeTanhParams (netP : NeuralNetwork.ANNChain 1 m) (t : ℝ) : Fin m → ℝ :=
  netP.realize Real.tanh ![t]

lemma realizeTanhParams_def (netP : NeuralNetwork.ANNChain 1 m) (t : ℝ) :
    realizeTanhParams netP t = netP.realize Real.tanh ![t] := by rfl

@[simp, grind =]
lemma realizeTanhParams_apply (netP : NeuralNetwork.ANNChain 1 m) (t : ℝ) (j : Fin m) :
    realizeTanhParams netP t j = netP.realize Real.tanh ![t] j := by rfl

/-- Every 1D `Real.tanh` field network `realizeTanhField1D netU` is `C^∞` (`ContDiff ℝ ⊤`). -/
theorem contDiff_realizeTanhField1D (netU : NeuralNetwork.ANNChain 2 1) :
    ContDiff ℝ ⊤ (Function.uncurry (realizeTanhField1D netU)) :=
  (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0).comp
    ((netU.contDiff_realize NeuralNetwork.contDiff_tanh).comp
      (contDiff_pi.mpr fun i ↦ by fin_cases i; exacts [contDiff_fst, contDiff_snd]))

/-- Every 2D `Real.tanh` field network `realizeTanhField2D netU` is `C^∞` (`ContDiff ℝ ⊤`). -/
theorem contDiff_realizeTanhField2D (netU : NeuralNetwork.ANNChain 3 1) :
    ContDiff ℝ ⊤ (fun p : (ℝ × ℝ) × ℝ ↦ realizeTanhField2D netU p.1.1 p.1.2 p.2) :=
  (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0).comp
    ((netU.contDiff_realize NeuralNetwork.contDiff_tanh).comp
      (contDiff_pi.mpr fun i ↦ by
        fin_cases i
        exacts [contDiff_fst.comp contDiff_fst, contDiff_snd.comp contDiff_fst, contDiff_snd]))

/-- Every `Real.tanh` parameter network `realizeTanhParams netP` is `C^∞` (`ContDiff ℝ ⊤`). -/
theorem contDiff_realizeTanhParams (netP : NeuralNetwork.ANNChain 1 m) :
    ContDiff ℝ ⊤ (realizeTanhParams netP) :=
  (netP.contDiff_realize NeuralNetwork.contDiff_tanh).comp
    (contDiff_pi.mpr fun i ↦ by fin_cases i; exact contDiff_id)

end CoupledDaePinn

end Papers.arxiv_2509_15963
