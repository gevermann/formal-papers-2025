module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Colin Rogers and Adriana C. Briozzo,
"Moving boundary problems with Ermakov symmetry reduction: nonlinear superposition principle
and reciprocal transformation applications", arXiv:2508.17421,
https://arxiv.org/abs/2508.17421v2 (DOI: 10.46298/ocnmp.16483). Original paper copyright (c) 2025
Colin Rogers and Adriana C. Briozzo, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.ODE.Ermakov

/-!
# Temporally Modulated Third-Order Nonlinear Evolution PDE and General Similarity Ansatz

Formalization of the temporally modulated third-order nonlinear evolution equation
`u_t + u_{xxx} + λ (t + a)^μ u^{-4} u_x = 0` and its general power-law similarity
ansatz `u(x, t) = (t + a)^m Ψ(x / (t + a)^n)` (`\label{trans}` and Eq. (3)) from Section 2 of
Colin Rogers and Adriana C. Briozzo, *Moving boundary problems with Ermakov symmetry reduction:
nonlinear superposition principle and reciprocal transformation applications* (`arXiv:2508.17421v2`,
`OCNMP__3_.tex`).

## Main declarations

* `Papers.arxiv_2508_17421.partialT`, `Papers.arxiv_2508_17421.partialX`,
  `Papers.arxiv_2508_17421.partialXX`, `Papers.arxiv_2508_17421.partialXXX`,
  `Papers.arxiv_2508_17421.IsSpatiallyC2At`, `Papers.arxiv_2508_17421.IsSpatiallyC3At`:
  partial derivatives and pointwise spatial `C^2` / `C^3` regularity.
* `Papers.arxiv_2508_17421.IsModulatedThirdOrderPDESolOn`,
  `Papers.arxiv_2508_17421.isModulatedThirdOrderPDESolOn_neg_two_iff`,
  `Papers.arxiv_2508_17421.deriv_spatialFlux_eq_partialXXX_add`: solution predicate for
  `u_t + u_{xxx} + λ (t + a)^μ u^{-4} u_x = 0`, its `μ = -2` form, and the spatial flux identity.
* `Papers.arxiv_2508_17421.similarityVar`, `Papers.arxiv_2508_17421.similarityAnsatz`,
  `Papers.arxiv_2508_17421.isSpatiallyC2At_similarityAnsatz_iff`,
  `Papers.arxiv_2508_17421.isSpatiallyC3At_similarityAnsatz_iff`,
  `Papers.arxiv_2508_17421.partialT_similarityAnsatz`,
  `Papers.arxiv_2508_17421.partialX_similarityAnsatz`,
  `Papers.arxiv_2508_17421.partialXX_similarityAnsatz`,
  `Papers.arxiv_2508_17421.partialXXX_similarityAnsatz`,
  `Papers.arxiv_2508_17421.modulatedThirdOrderPDE_similarityAnsatz_eq`: general similarity ansatz
  `u(x, t) = (t + a)^m Ψ(x / (t + a)^n)`, spatial/temporal derivative formulas, and PDE insertion
  identity.

## Source correspondence

- `OCNMP__3_.tex`, Section 2 (`lines 195–206`):
  - `\label{ec}` (`line 197`): `Papers.arxiv_2508_17421.IsModulatedThirdOrderPDESolOn`,
    `Papers.arxiv_2508_17421.isModulatedThirdOrderPDESolOn_neg_two_iff`,
    `Papers.arxiv_2508_17421.isModulatedThirdOrderPDESolOn_neg_two_iff_zpow`,
    `Papers.arxiv_2508_17421.deriv_spatialFlux_eq_partialXXX_add`.
  - `\label{trans}` (`line 201`) and Eq. (3) (`line 205`):
    `Papers.arxiv_2508_17421.similarityVar`, `Papers.arxiv_2508_17421.similarityAnsatz`,
    `Papers.arxiv_2508_17421.differentiableAt_time_similarityAnsatz`,
    `Papers.arxiv_2508_17421.isSpatiallyC2At_similarityAnsatz_iff`,
    `Papers.arxiv_2508_17421.isSpatiallyC3At_similarityAnsatz_iff`,
    `Papers.arxiv_2508_17421.partialT_similarityAnsatz`,
    `Papers.arxiv_2508_17421.partialX_similarityAnsatz`,
    `Papers.arxiv_2508_17421.partialXX_similarityAnsatz`,
    `Papers.arxiv_2508_17421.partialXXX_similarityAnsatz`,
    `Papers.arxiv_2508_17421.modulatedThirdOrderPDE_similarityAnsatz_eq`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2508_17421

open Filter Set
open scoped ContDiff Topology

/-! ### 1. Partial Derivatives and Pointwise Spatial Regularity -/

/-- First temporal partial derivative `u_t(x, t)` of `u : ℝ → ℝ → ℝ`. -/
noncomputable def partialT (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ := deriv (fun τ ↦ u x τ) t

/-- Definitional unfolding of `Papers.arxiv_2508_17421.partialT`. -/
theorem partialT_def (u : ℝ → ℝ → ℝ) : partialT u = fun x t ↦ deriv (fun τ ↦ u x τ) t := by rfl

@[simp, grind =] theorem partialT_apply (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialT u x t = deriv (fun τ ↦ u x τ) t := by rfl

/-- First spatial partial derivative `u_x(x, t)` of `u : ℝ → ℝ → ℝ`. -/
noncomputable def partialX (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ := deriv (fun y ↦ u y t) x

/-- Definitional unfolding of `Papers.arxiv_2508_17421.partialX`. -/
theorem partialX_def (u : ℝ → ℝ → ℝ) : partialX u = fun x t ↦ deriv (fun y ↦ u y t) x := by rfl

@[simp, grind =] theorem partialX_apply (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialX u x t = deriv (fun y ↦ u y t) x := by rfl

/-- Second spatial partial derivative `u_{xx}(x, t)` of `u : ℝ → ℝ → ℝ`. -/
noncomputable def partialXX (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ := deriv (deriv (fun y ↦ u y t)) x

/-- Definitional unfolding of `Papers.arxiv_2508_17421.partialXX`. -/
theorem partialXX_def (u : ℝ → ℝ → ℝ) :
    partialXX u = fun x t ↦ deriv (deriv (fun y ↦ u y t)) x := by rfl

@[simp, grind =] theorem partialXX_apply (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialXX u x t = deriv (deriv (fun y ↦ u y t)) x := by rfl

/-- Expresses `Papers.arxiv_2508_17421.partialXX` as the spatial derivative of
`Papers.arxiv_2508_17421.partialX`. -/
theorem partialXX_eq_deriv_partialX (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialXX u x t = deriv (fun y ↦ partialX u y t) x := by rfl

/-- Third spatial partial derivative `u_{xxx}(x, t)` of `u : ℝ → ℝ → ℝ`. -/
noncomputable def partialXXX (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (deriv (deriv (fun y ↦ u y t))) x

/-- Definitional unfolding of `Papers.arxiv_2508_17421.partialXXX`. -/
theorem partialXXX_def (u : ℝ → ℝ → ℝ) :
    partialXXX u = fun x t ↦ deriv (deriv (deriv (fun y ↦ u y t))) x := by rfl

@[simp, grind =] theorem partialXXX_apply (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialXXX u x t = deriv (deriv (deriv (fun y ↦ u y t))) x := by rfl

/-- Expresses `Papers.arxiv_2508_17421.partialXXX` as the spatial derivative of
`Papers.arxiv_2508_17421.partialXX`. -/
theorem partialXXX_eq_deriv_partialXX (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialXXX u x t = deriv (fun y ↦ partialXX u y t) x := by rfl

/-- Pointwise twice-spatial-differentiability of `u : ℝ → ℝ → ℝ` at `(x, t)`. -/
def IsSpatiallyC2At (u : ℝ → ℝ → ℝ) (x t : ℝ) : Prop :=
  DifferentiableAt ℝ (fun y ↦ u y t) x ∧ DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x

/-- Definitional unfolding of `Papers.arxiv_2508_17421.IsSpatiallyC2At`. -/
theorem isSpatiallyC2At_def (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    IsSpatiallyC2At u x t =
      (DifferentiableAt ℝ (fun y ↦ u y t) x ∧ DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x) := by
  rfl

@[grind =] theorem isSpatiallyC2At_iff {u : ℝ → ℝ → ℝ} {x t : ℝ} :
    IsSpatiallyC2At u x t ↔
      DifferentiableAt ℝ (fun y ↦ u y t) x ∧ DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x := by
  rfl

/-- Pointwise thrice-spatial-differentiability of `u : ℝ → ℝ → ℝ` at `(x, t)`. -/
def IsSpatiallyC3At (u : ℝ → ℝ → ℝ) (x t : ℝ) : Prop :=
  DifferentiableAt ℝ (fun y ↦ u y t) x ∧ DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x ∧
    DifferentiableAt ℝ (deriv (deriv (fun y ↦ u y t))) x

/-- Definitional unfolding of `Papers.arxiv_2508_17421.IsSpatiallyC3At`. -/
theorem isSpatiallyC3At_def (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    IsSpatiallyC3At u x t =
      (DifferentiableAt ℝ (fun y ↦ u y t) x ∧ DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x ∧
        DifferentiableAt ℝ (deriv (deriv (fun y ↦ u y t))) x) := by rfl

@[grind =] theorem isSpatiallyC3At_iff {u : ℝ → ℝ → ℝ} {x t : ℝ} :
    IsSpatiallyC3At u x t ↔
      DifferentiableAt ℝ (fun y ↦ u y t) x ∧ DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x ∧
        DifferentiableAt ℝ (deriv (deriv (fun y ↦ u y t))) x := by rfl

/-- Spatial `C^3` regularity at `(x, t)` implies spatial `C^2` regularity there. -/
theorem IsSpatiallyC3At.isSpatiallyC2At {u : ℝ → ℝ → ℝ} {x t : ℝ} (h : IsSpatiallyC3At u x t) :
    IsSpatiallyC2At u x t := ⟨h.1, h.2.1⟩

/-- Spatial `C^n` regularity at `x` with `2 ≤ n` implies
`Papers.arxiv_2508_17421.IsSpatiallyC2At u x t`. -/
theorem IsSpatiallyC2At.of_contDiffAt {n : WithTop ℕ∞} {u : ℝ → ℝ → ℝ} {x t : ℝ}
    (h : ContDiffAt ℝ n (fun y ↦ u y t) x) (hn : (2 : WithTop ℕ∞) ≤ n) :
    IsSpatiallyC2At u x t := by
  have h2 : ContDiffAt ℝ (2 : ℕ) (fun y ↦ u y t) x := h.of_le hn
  have h1 : ContDiffAt ℝ (1 : ℕ) (deriv (fun y ↦ u y t)) x :=
    h2.derivWithin (by decide : (1 : WithTop ℕ∞) + 1 ≤ (2 : ℕ))
  exact ⟨h2.differentiableAt (by decide), h1.differentiableAt (by decide)⟩

/-- Spatial `C^n` regularity at `x` with `3 ≤ n` implies
`Papers.arxiv_2508_17421.IsSpatiallyC3At u x t`. -/
theorem IsSpatiallyC3At.of_contDiffAt {n : WithTop ℕ∞} {u : ℝ → ℝ → ℝ} {x t : ℝ}
    (h : ContDiffAt ℝ n (fun y ↦ u y t) x) (hn : (3 : WithTop ℕ∞) ≤ n) :
    IsSpatiallyC3At u x t := by
  have h3 : ContDiffAt ℝ (3 : ℕ) (fun y ↦ u y t) x := h.of_le hn
  have h2 : ContDiffAt ℝ (2 : ℕ) (deriv (fun y ↦ u y t)) x :=
    h3.derivWithin (by decide : (2 : WithTop ℕ∞) + 1 ≤ (3 : ℕ))
  have h1 : ContDiffAt ℝ (1 : ℕ) (deriv (deriv (fun y ↦ u y t))) x :=
    h2.derivWithin (by decide : (1 : WithTop ℕ∞) + 1 ≤ (2 : ℕ))
  exact ⟨h3.differentiableAt (by decide), h2.differentiableAt (by decide),
    h1.differentiableAt (by decide)⟩

/-- Smoothness (`ContDiff ℝ ∞`) of `y ↦ u y t` implies
`Papers.arxiv_2508_17421.IsSpatiallyC2At u x t`. -/
theorem IsSpatiallyC2At.of_contDiff {u : ℝ → ℝ → ℝ} {t : ℝ}
    (h : ContDiff ℝ ∞ (fun y ↦ u y t)) (x : ℝ) : IsSpatiallyC2At u x t :=
  IsSpatiallyC2At.of_contDiffAt h.contDiffAt (by simp)

/-- Smoothness (`ContDiff ℝ ∞`) of `y ↦ u y t` implies
`Papers.arxiv_2508_17421.IsSpatiallyC3At u x t`. -/
theorem IsSpatiallyC3At.of_contDiff {u : ℝ → ℝ → ℝ} {t : ℝ}
    (h : ContDiff ℝ ∞ (fun y ↦ u y t)) (x : ℝ) : IsSpatiallyC3At u x t :=
  IsSpatiallyC3At.of_contDiffAt h.contDiffAt (by simp)

/-! ### 2. Temporally Modulated Third-Order Nonlinear Evolution Equation -/

/-- A scalar field `u : ℝ → ℝ → ℝ` solves `u_t + u_{xxx} + λ (t + a)^μ u^{-4} u_x = 0` on
`D ⊆ ℝ × ℝ` if at every `p = (x, t) ∈ D`, `0 < t + a`, `u x t ≠ 0`, `u` is differentiable in `t`
and thrice differentiable in `x`, and the PDE holds pointwise. -/
def IsModulatedThirdOrderPDESolOn (lam a mu : ℝ) (u : ℝ → ℝ → ℝ) (D : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ D, 0 < p.2 + a ∧ u p.1 p.2 ≠ 0 ∧ DifferentiableAt ℝ (fun τ ↦ u p.1 τ) p.2 ∧
    IsSpatiallyC3At u p.1 p.2 ∧
    partialT u p.1 p.2 + partialXXX u p.1 p.2 +
      lam * (p.2 + a) ^ mu * (u p.1 p.2) ^ (-4 : ℤ) * partialX u p.1 p.2 = 0

/-- Definitional unfolding of `Papers.arxiv_2508_17421.IsModulatedThirdOrderPDESolOn`. -/
theorem isModulatedThirdOrderPDESolOn_def (lam a mu : ℝ) (u : ℝ → ℝ → ℝ) (D : Set (ℝ × ℝ)) :
    IsModulatedThirdOrderPDESolOn lam a mu u D =
      (∀ p ∈ D, 0 < p.2 + a ∧ u p.1 p.2 ≠ 0 ∧ DifferentiableAt ℝ (fun τ ↦ u p.1 τ) p.2 ∧
        IsSpatiallyC3At u p.1 p.2 ∧
        partialT u p.1 p.2 + partialXXX u p.1 p.2 +
          lam * (p.2 + a) ^ mu * (u p.1 p.2) ^ (-4 : ℤ) * partialX u p.1 p.2 = 0) := by rfl

@[grind =] theorem isModulatedThirdOrderPDESolOn_iff {lam a mu : ℝ} {u : ℝ → ℝ → ℝ}
    {D : Set (ℝ × ℝ)} :
    IsModulatedThirdOrderPDESolOn lam a mu u D ↔
      ∀ p ∈ D, 0 < p.2 + a ∧ u p.1 p.2 ≠ 0 ∧ DifferentiableAt ℝ (fun τ ↦ u p.1 τ) p.2 ∧
        IsSpatiallyC3At u p.1 p.2 ∧
        partialT u p.1 p.2 + partialXXX u p.1 p.2 +
          lam * (p.2 + a) ^ mu * (u p.1 p.2) ^ (-4 : ℤ) * partialX u p.1 p.2 = 0 := by rfl

/-- Subset monotonicity of `Papers.arxiv_2508_17421.IsModulatedThirdOrderPDESolOn`. -/
theorem IsModulatedThirdOrderPDESolOn.mono {lam a mu : ℝ} {u : ℝ → ℝ → ℝ}
    {D₁ D₂ : Set (ℝ × ℝ)} (h : IsModulatedThirdOrderPDESolOn lam a mu u D₂) (hsub : D₁ ⊆ D₂) :
    IsModulatedThirdOrderPDESolOn lam a mu u D₁ := fun p hp ↦ h p (hsub hp)

/-- Rewrites `Papers.arxiv_2508_17421.IsModulatedThirdOrderPDESolOn` at `μ = -2` using
`((p.2 + a) ^ 2)⁻¹`. -/
theorem isModulatedThirdOrderPDESolOn_neg_two_iff {lam a : ℝ} {u : ℝ → ℝ → ℝ}
    {D : Set (ℝ × ℝ)} :
    IsModulatedThirdOrderPDESolOn lam a (-2) u D ↔
      ∀ p ∈ D, 0 < p.2 + a ∧ u p.1 p.2 ≠ 0 ∧ DifferentiableAt ℝ (fun τ ↦ u p.1 τ) p.2 ∧
        IsSpatiallyC3At u p.1 p.2 ∧
        partialT u p.1 p.2 + partialXXX u p.1 p.2 +
          lam * ((p.2 + a) ^ 2)⁻¹ * (u p.1 p.2) ^ (-4 : ℤ) * partialX u p.1 p.2 = 0 := by
  rw [isModulatedThirdOrderPDESolOn_iff]
  refine forall₂_congr fun p _ ↦ ?_
  rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg, zpow_ofNat]

/-- Rewrites `Papers.arxiv_2508_17421.IsModulatedThirdOrderPDESolOn` at `μ = -2` using
`(p.2 + a) ^ (-2 : ℤ)`. -/
theorem isModulatedThirdOrderPDESolOn_neg_two_iff_zpow {lam a : ℝ} {u : ℝ → ℝ → ℝ}
    {D : Set (ℝ × ℝ)} :
    IsModulatedThirdOrderPDESolOn lam a (-2) u D ↔
      ∀ p ∈ D, 0 < p.2 + a ∧ u p.1 p.2 ≠ 0 ∧ DifferentiableAt ℝ (fun τ ↦ u p.1 τ) p.2 ∧
        IsSpatiallyC3At u p.1 p.2 ∧
        partialT u p.1 p.2 + partialXXX u p.1 p.2 +
          lam * (p.2 + a) ^ (-2 : ℤ) * (u p.1 p.2) ^ (-4 : ℤ) * partialX u p.1 p.2 = 0 := by
  rw [isModulatedThirdOrderPDESolOn_neg_two_iff]
  simp only [zpow_neg, zpow_ofNat]

/-- Chain-rule derivative `(f ^ (-3 : ℤ))'(x) = -3 * f(x) ^ (-4 : ℤ) * f'(x)` where `f` is
differentiable at `x` and `f x ≠ 0`. -/
theorem hasDerivAt_comp_zpow_neg_three {f : ℝ → ℝ} {x : ℝ}
    (hf : DifferentiableAt ℝ f x) (hne : f x ≠ 0) :
    HasDerivAt (fun y ↦ (f y) ^ (-3 : ℤ)) (-3 * (f x) ^ (-4 : ℤ) * deriv f x) x := by
  have hc : HasDerivAt ((fun z : ℝ ↦ z ^ (-3 : ℤ)) ∘ f)
      (((-3 : ℤ) * (f x) ^ (-3 - 1 : ℤ)) * deriv f x) x :=
    (hasDerivAt_zpow (-3) (f x) (Or.inl hne)).comp x hf.hasDerivAt
  refine hc.congr_deriv ?_
  rw [show (-3 - 1 : ℤ) = -4 by norm_num]; push_cast; ring

/-- Conservation-law spatial derivative identity
`∂_x (u_{xx} - (λ / 3) (t + a)^μ u^{-3}) = u_{xxx} + λ (t + a)^μ u^{-4} u_x` where `u(x, t) ≠ 0`
and `u` is spatially `C^3` at `(x, t)`. -/
theorem deriv_spatialFlux_eq_partialXXX_add {lam a mu : ℝ} {u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hne : u x t ≠ 0) (hc3 : IsSpatiallyC3At u x t) :
    deriv (fun y ↦ partialXX u y t - (lam / 3) * (t + a) ^ mu * (u y t) ^ (-3 : ℤ)) x =
      partialXXX u x t + lam * (t + a) ^ mu * (u x t) ^ (-4 : ℤ) * partialX u x t := by
  have h1 : HasDerivAt (fun y ↦ partialXX u y t) (partialXXX u x t) x := hc3.2.2.hasDerivAt
  have h2 := (hasDerivAt_comp_zpow_neg_three hc3.1 hne).const_mul ((lam / 3) * (t + a) ^ mu)
  exact (h1.sub h2).deriv.trans (by rw [partialX_apply]; ring)

/-! ### 3. General Similarity Ansatz and PDE Insertion Identity -/

/-- General power-law similarity variable `ξ(x, t) = x / (t + a)^n`. -/
noncomputable def similarityVar (n a x t : ℝ) : ℝ := x / (t + a) ^ n

/-- Definitional unfolding of `Papers.arxiv_2508_17421.similarityVar`. -/
theorem similarityVar_def (n a : ℝ) : similarityVar n a = fun x t ↦ x / (t + a) ^ n := by rfl

@[simp, grind =] theorem similarityVar_apply (n a x t : ℝ) :
    similarityVar n a x t = x / (t + a) ^ n := by rfl

/-- General power-law similarity ansatz `u(x, t) = (t + a)^m Ψ(x / (t + a)^n)`. -/
noncomputable def similarityAnsatz (m n a : ℝ) (Ψ : ℝ → ℝ) (x t : ℝ) : ℝ :=
  (t + a) ^ m * Ψ (similarityVar n a x t)

/-- Definitional unfolding of `Papers.arxiv_2508_17421.similarityAnsatz`. -/
theorem similarityAnsatz_def (m n a : ℝ) (Ψ : ℝ → ℝ) :
    similarityAnsatz m n a Ψ = fun x t ↦ (t + a) ^ m * Ψ (similarityVar n a x t) := by rfl

@[simp, grind =] theorem similarityAnsatz_apply (m n a : ℝ) (Ψ : ℝ → ℝ) (x t : ℝ) :
    similarityAnsatz m n a Ψ x t = (t + a) ^ m * Ψ (similarityVar n a x t) := by rfl

/-- Differentiability of `y ↦ c * f y` at `x` is equivalent to differentiability of `f` at `x`
whenever `c ≠ 0`. -/
theorem diffAt_const_mul_iff {f : ℝ → ℝ} {c x : ℝ} (hc : c ≠ 0) :
    DifferentiableAt ℝ (fun y ↦ c * f y) x ↔ DifferentiableAt ℝ f x :=
  ⟨fun h ↦ by simpa [inv_mul_cancel_left₀ hc] using h.const_mul c⁻¹, fun h ↦ h.const_mul c⟩

/-- Differentiability of `y ↦ F (s * y)` at `x` is equivalent to differentiability of `F` at
`s * x` whenever `s ≠ 0`. -/
theorem diffAt_comp_mul_const_iff {F : ℝ → ℝ} {s x : ℝ} (hs : s ≠ 0) :
    DifferentiableAt ℝ (fun y ↦ F (s * y)) x ↔ DifferentiableAt ℝ F (s * x) := by
  refine ⟨fun hd ↦ ?_, fun hF ↦ hF.comp x (differentiableAt_id.const_mul s)⟩
  have hd' : DifferentiableAt ℝ (fun y ↦ F (s * y)) (s⁻¹ * (s * x)) := by
    rwa [inv_mul_cancel_left₀ hs]
  refine (hd'.comp (s * x) (differentiableAt_id.const_mul s⁻¹)).congr_of_eventuallyEq ?_
  exact Eventually.of_forall fun z ↦ by
    dsimp only [Function.comp_apply]; rw [mul_inv_cancel_left₀ hs]

/-- Spatial derivative function of `Papers.arxiv_2508_17421.similarityAnsatz m n a Ψ` at fixed
time `t`. -/
theorem deriv_spatial_similarityAnsatz (m n a : ℝ) (Ψ : ℝ → ℝ) (t : ℝ) :
    deriv (fun y ↦ similarityAnsatz m n a Ψ y t) =
      fun y ↦ (t + a) ^ m * ((t + a) ^ n)⁻¹ * deriv Ψ (similarityVar n a y t) := by
  ext y
  have hfun : (fun w ↦ similarityAnsatz m n a Ψ w t) =
      fun w ↦ (t + a) ^ m * Ψ (((t + a) ^ n)⁻¹ * w) := by
    ext w; rw [similarityAnsatz_apply, similarityVar_apply, div_eq_inv_mul]
  rw [hfun, deriv_const_mul_field, deriv_comp_mul_left, smul_eq_mul,
    similarityVar_apply, div_eq_inv_mul, mul_assoc]

/-- Second spatial derivative function of `Papers.arxiv_2508_17421.similarityAnsatz m n a Ψ` at
fixed time `t`. -/
theorem deriv2_spatial_similarityAnsatz (m n a : ℝ) (Ψ : ℝ → ℝ) (t : ℝ) :
    deriv (deriv (fun y ↦ similarityAnsatz m n a Ψ y t)) =
      fun y ↦ (t + a) ^ m * (((t + a) ^ n)⁻¹) ^ 2 * deriv (deriv Ψ) (similarityVar n a y t) := by
  ext y
  rw [deriv_spatial_similarityAnsatz]
  have hfun : (fun w ↦ (t + a) ^ m * ((t + a) ^ n)⁻¹ * deriv Ψ (similarityVar n a w t)) =
      fun w ↦ ((t + a) ^ m * ((t + a) ^ n)⁻¹) * deriv Ψ (((t + a) ^ n)⁻¹ * w) := by
    ext w; rw [similarityVar_apply, div_eq_inv_mul]
  rw [hfun, deriv_const_mul_field, deriv_comp_mul_left, smul_eq_mul,
    similarityVar_apply, div_eq_inv_mul]
  ring

private lemma hasDerivAt_time_similarityVar {n a x t : ℝ} (ht : 0 < t + a) :
    HasDerivAt (fun τ ↦ similarityVar n a x τ) (-n * similarityVar n a x t / (t + a)) t := by
  have hshift : HasDerivAt (fun τ : ℝ ↦ τ + a) 1 t := by simpa using (hasDerivAt_id t).add_const a
  have hrpow := (hshift.rpow_const (p := -n) (Or.inl ht.ne')).const_mul x
  have hev : (fun τ ↦ similarityVar n a x τ) =ᶠ[𝓝 t] fun τ ↦ x * (τ + a) ^ (-n) := by
    filter_upwards [hshift.continuousAt.eventually (lt_mem_nhds ht)] with τ hτ
    rw [similarityVar_apply, Real.rpow_neg hτ.le, div_eq_mul_inv]
  refine (hrpow.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [similarityVar_apply, show -n - 1 = -(n + 1) by ring, Real.rpow_neg ht.le,
    Real.rpow_add ht, Real.rpow_one]
  field_simp [ht.ne', (Real.rpow_pos_of_pos ht n).ne']

private lemma hasDerivAt_time_similarityAnsatz_aux {m n a x t : ℝ} {Ψ : ℝ → ℝ}
    (ht : 0 < t + a) (hΨ : DifferentiableAt ℝ Ψ (similarityVar n a x t)) :
    HasDerivAt (fun τ ↦ similarityAnsatz m n a Ψ x τ)
      ((t + a) ^ (m - 1) * (m * Ψ (similarityVar n a x t) -
        n * similarityVar n a x t * deriv Ψ (similarityVar n a x t))) t := by
  have hshift : HasDerivAt (fun τ : ℝ ↦ τ + a) 1 t := by simpa using (hasDerivAt_id t).add_const a
  have hm := hshift.rpow_const (p := m) (Or.inl ht.ne')
  have hcomp := hΨ.hasDerivAt.comp t (hasDerivAt_time_similarityVar ht)
  refine (hm.mul hcomp).congr_deriv ?_
  have hpow : (t + a) ^ m / (t + a) = (t + a) ^ (m - 1) := by rw [Real.rpow_sub ht, Real.rpow_one]
  calc 1 * m * (t + a) ^ (m - 1) * Ψ (similarityVar n a x t) +
        (t + a) ^ m * (deriv Ψ (similarityVar n a x t) * (-n * similarityVar n a x t / (t + a)))
      = m * (t + a) ^ (m - 1) * Ψ (similarityVar n a x t) -
          ((t + a) ^ m / (t + a)) *
            (n * similarityVar n a x t * deriv Ψ (similarityVar n a x t)) := by ring
    _ = (t + a) ^ (m - 1) * (m * Ψ (similarityVar n a x t) -
          n * similarityVar n a x t * deriv Ψ (similarityVar n a x t)) := by rw [hpow]; ring

/-- Temporal differentiability of `Papers.arxiv_2508_17421.similarityAnsatz` when `0 < t + a`
and `Ψ` is differentiable at `similarityVar n a x t`. -/
theorem differentiableAt_time_similarityAnsatz {m n a x t : ℝ} {Ψ : ℝ → ℝ}
    (ht : 0 < t + a) (hΨ : DifferentiableAt ℝ Ψ (similarityVar n a x t)) :
    DifferentiableAt ℝ (fun τ ↦ similarityAnsatz m n a Ψ x τ) t :=
  (hasDerivAt_time_similarityAnsatz_aux ht hΨ).differentiableAt

private lemma diffAt_const_mul_comp_similarityVar_iff {F : ℝ → ℝ} {c n a x t : ℝ}
    (hc : c ≠ 0) (ht : 0 < t + a) :
    DifferentiableAt ℝ (fun y ↦ c * F (similarityVar n a y t)) x ↔
      DifferentiableAt ℝ F (similarityVar n a x t) := by
  have hn_ne : ((t + a) ^ n)⁻¹ ≠ 0 := inv_ne_zero (Real.rpow_pos_of_pos ht n).ne'
  have hfun : (fun y ↦ c * F (similarityVar n a y t)) =
      fun y ↦ c * F (((t + a) ^ n)⁻¹ * y) := by ext y; rw [similarityVar_apply, div_eq_inv_mul]
  rw [hfun, diffAt_const_mul_iff hc, diffAt_comp_mul_const_iff hn_ne,
    similarityVar_apply, div_eq_inv_mul]

/-- Equivalence between spatial `C^2` regularity of `Papers.arxiv_2508_17421.similarityAnsatz`
at `(x, t)` and twice differentiability of `Ψ` at `similarityVar n a x t` when `0 < t + a`. -/
theorem isSpatiallyC2At_similarityAnsatz_iff {m n a x t : ℝ} {Ψ : ℝ → ℝ} (ht : 0 < t + a) :
    IsSpatiallyC2At (similarityAnsatz m n a Ψ) x t ↔
      DifferentiableAt ℝ Ψ (similarityVar n a x t) ∧
        DifferentiableAt ℝ (deriv Ψ) (similarityVar n a x t) := by
  have hm_ne : (t + a) ^ m ≠ 0 := (Real.rpow_pos_of_pos ht m).ne'
  have hn_ne : ((t + a) ^ n)⁻¹ ≠ 0 := inv_ne_zero (Real.rpow_pos_of_pos ht n).ne'
  rw [isSpatiallyC2At_iff, deriv_spatial_similarityAnsatz,
    show (fun y ↦ similarityAnsatz m n a Ψ y t) =
      fun y ↦ (t + a) ^ m * Ψ (similarityVar n a y t) from rfl,
    diffAt_const_mul_comp_similarityVar_iff hm_ne ht,
    diffAt_const_mul_comp_similarityVar_iff (mul_ne_zero hm_ne hn_ne) ht]

/-- Equivalence between spatial `C^3` regularity of `Papers.arxiv_2508_17421.similarityAnsatz`
at `(x, t)` and thrice differentiability of `Ψ` at `similarityVar n a x t` when `0 < t + a`. -/
theorem isSpatiallyC3At_similarityAnsatz_iff {m n a x t : ℝ} {Ψ : ℝ → ℝ} (ht : 0 < t + a) :
    IsSpatiallyC3At (similarityAnsatz m n a Ψ) x t ↔
      DifferentiableAt ℝ Ψ (similarityVar n a x t) ∧
        DifferentiableAt ℝ (deriv Ψ) (similarityVar n a x t) ∧
        DifferentiableAt ℝ (deriv (deriv Ψ)) (similarityVar n a x t) := by
  have hm_ne : (t + a) ^ m ≠ 0 := (Real.rpow_pos_of_pos ht m).ne'
  have hn_ne : ((t + a) ^ n)⁻¹ ≠ 0 := inv_ne_zero (Real.rpow_pos_of_pos ht n).ne'
  rw [isSpatiallyC3At_iff, ← and_assoc, ← isSpatiallyC2At_iff,
    isSpatiallyC2At_similarityAnsatz_iff ht, deriv2_spatial_similarityAnsatz,
    diffAt_const_mul_comp_similarityVar_iff (mul_ne_zero hm_ne (pow_ne_zero 2 hn_ne)) ht,
    and_assoc]

/-- Temporal partial derivative formula for `Papers.arxiv_2508_17421.similarityAnsatz` when
`0 < t + a` and `Ψ` is differentiable at `similarityVar n a x t`. -/
theorem partialT_similarityAnsatz {m n a x t : ℝ} {Ψ : ℝ → ℝ}
    (ht : 0 < t + a) (hΨ : DifferentiableAt ℝ Ψ (similarityVar n a x t)) :
    partialT (similarityAnsatz m n a Ψ) x t =
      (t + a) ^ (m - 1) * (m * Ψ (similarityVar n a x t) -
        n * similarityVar n a x t * deriv Ψ (similarityVar n a x t)) :=
  (hasDerivAt_time_similarityAnsatz_aux ht hΨ).deriv

/-- First spatial partial derivative formula for `Papers.arxiv_2508_17421.similarityAnsatz`
when `0 < t + a` and `Ψ` is differentiable at `similarityVar n a x t`. -/
theorem partialX_similarityAnsatz {m n a x t : ℝ} {Ψ : ℝ → ℝ}
    (ht : 0 < t + a) (hΨ : DifferentiableAt ℝ Ψ (similarityVar n a x t)) :
    partialX (similarityAnsatz m n a Ψ) x t =
      (t + a) ^ (m - n) * deriv Ψ (similarityVar n a x t) := by
  have hvar : HasDerivAt (fun y ↦ similarityVar n a y t) (1 / (t + a) ^ n) x :=
    (hasDerivAt_id x).div_const ((t + a) ^ n)
  have hd := (hΨ.hasDerivAt.comp x hvar).const_mul ((t + a) ^ m)
  refine hd.deriv.trans ?_
  rw [Real.rpow_sub ht]; ring

/-- Second spatial partial derivative formula for `Papers.arxiv_2508_17421.similarityAnsatz`
when `0 < t + a`, `Ψ` is differentiable near `similarityVar n a x t`, and `deriv Ψ` is
differentiable there. -/
theorem partialXX_similarityAnsatz {m n a x t : ℝ} {Ψ : ℝ → ℝ}
    (ht : 0 < t + a) (hΨ : ∀ᶠ ξ in 𝓝 (similarityVar n a x t), DifferentiableAt ℝ Ψ ξ)
    (hΨ' : DifferentiableAt ℝ (deriv Ψ) (similarityVar n a x t)) :
    partialXX (similarityAnsatz m n a Ψ) x t =
      (t + a) ^ (m - 2 * n) * deriv (deriv Ψ) (similarityVar n a x t) := by
  have hcont : ContinuousAt (fun y ↦ similarityVar n a y t) x :=
    (continuous_id.div_const ((t + a) ^ n)).continuousAt
  have hev : deriv (fun y ↦ similarityAnsatz m n a Ψ y t) =ᶠ[𝓝 x]
      fun y ↦ (t + a) ^ (m - n) * deriv Ψ (similarityVar n a y t) := by
    filter_upwards [hcont.eventually hΨ] with y hy using partialX_similarityAnsatz ht hy
  have hvar : HasDerivAt (fun y ↦ similarityVar n a y t) (1 / (t + a) ^ n) x :=
    (hasDerivAt_id x).div_const ((t + a) ^ n)
  have hd := ((hΨ'.hasDerivAt.comp x hvar).const_mul ((t + a) ^ (m - n))).congr_of_eventuallyEq hev
  refine hd.deriv.trans ?_
  calc (t + a) ^ (m - n) * (deriv (deriv Ψ) (similarityVar n a x t) * (1 / (t + a) ^ n))
      = ((t + a) ^ (m - n) / (t + a) ^ n) * deriv (deriv Ψ) (similarityVar n a x t) := by ring
    _ = (t + a) ^ (m - 2 * n) * deriv (deriv Ψ) (similarityVar n a x t) := by
        rw [← Real.rpow_sub ht]; congr 2; ring

/-- Third spatial partial derivative formula for `Papers.arxiv_2508_17421.similarityAnsatz`
when `0 < t + a`, `Ψ` and `deriv Ψ` are differentiable near `similarityVar n a x t`, and
`deriv (deriv Ψ)` is differentiable there. -/
theorem partialXXX_similarityAnsatz {m n a x t : ℝ} {Ψ : ℝ → ℝ}
    (ht : 0 < t + a) (hΨ : ∀ᶠ ξ in 𝓝 (similarityVar n a x t), DifferentiableAt ℝ Ψ ξ)
    (hΨ' : ∀ᶠ ξ in 𝓝 (similarityVar n a x t), DifferentiableAt ℝ (deriv Ψ) ξ)
    (hΨ'' : DifferentiableAt ℝ (deriv (deriv Ψ)) (similarityVar n a x t)) :
    partialXXX (similarityAnsatz m n a Ψ) x t =
      (t + a) ^ (m - 3 * n) * deriv (deriv (deriv Ψ)) (similarityVar n a x t) := by
  have hcont : ContinuousAt (fun y ↦ similarityVar n a y t) x :=
    (continuous_id.div_const ((t + a) ^ n)).continuousAt
  have hev : deriv (deriv (fun y ↦ similarityAnsatz m n a Ψ y t)) =ᶠ[𝓝 x]
      fun y ↦ (t + a) ^ (m - 2 * n) * deriv (deriv Ψ) (similarityVar n a y t) := by
    filter_upwards [hcont.eventually hΨ.eventually_nhds, hcont.eventually hΨ'] with y hy hy'
      using partialXX_similarityAnsatz ht hy hy'
  have hvar : HasDerivAt (fun y ↦ similarityVar n a y t) (1 / (t + a) ^ n) x :=
    (hasDerivAt_id x).div_const ((t + a) ^ n)
  have hd :=
    ((hΨ''.hasDerivAt.comp x hvar).const_mul ((t + a) ^ (m - 2 * n))).congr_of_eventuallyEq hev
  refine hd.deriv.trans ?_
  calc (t + a) ^ (m - 2 * n) *
        (deriv (deriv (deriv Ψ)) (similarityVar n a x t) * (1 / (t + a) ^ n))
      = ((t + a) ^ (m - 2 * n) / (t + a) ^ n) *
          deriv (deriv (deriv Ψ)) (similarityVar n a x t) := by ring
    _ = (t + a) ^ (m - 3 * n) * deriv (deriv (deriv Ψ)) (similarityVar n a x t) := by
        rw [← Real.rpow_sub ht]; congr 2; ring

/-- **PDE insertion identity for `Papers.arxiv_2508_17421.similarityAnsatz` (Eq. (3)).** For
`0 < t + a` and thrice differentiable `Ψ` around `ξ = similarityVar n a x t`, inserting
`similarityAnsatz m n a Ψ` into the temporally modulated third-order PDE factors out
`(t + a) ^ (m - 1)`. -/
theorem modulatedThirdOrderPDE_similarityAnsatz_eq {lam a mu m n x t : ℝ} {Ψ : ℝ → ℝ}
    (ht : 0 < t + a) (hΨ : ∀ᶠ ξ in 𝓝 (similarityVar n a x t), DifferentiableAt ℝ Ψ ξ)
    (hΨ' : ∀ᶠ ξ in 𝓝 (similarityVar n a x t), DifferentiableAt ℝ (deriv Ψ) ξ)
    (hΨ'' : DifferentiableAt ℝ (deriv (deriv Ψ)) (similarityVar n a x t)) :
    partialT (similarityAnsatz m n a Ψ) x t + partialXXX (similarityAnsatz m n a Ψ) x t +
        lam * (t + a) ^ mu * (similarityAnsatz m n a Ψ x t) ^ (-4 : ℤ) *
          partialX (similarityAnsatz m n a Ψ) x t =
      (t + a) ^ (m - 1) *
        (m * Ψ (similarityVar n a x t) -
          n * similarityVar n a x t * deriv Ψ (similarityVar n a x t) +
          (t + a) ^ (-3 * n + 1) * deriv (deriv (deriv Ψ)) (similarityVar n a x t) +
          lam * (t + a) ^ (mu - 4 * m - n + 1) * (Ψ (similarityVar n a x t)) ^ (-4 : ℤ) *
            deriv Ψ (similarityVar n a x t)) := by
  have hΨ0 : DifferentiableAt ℝ Ψ (similarityVar n a x t) := hΨ.self_of_nhds
  rw [partialT_similarityAnsatz ht hΨ0, partialXXX_similarityAnsatz ht hΨ hΨ' hΨ'',
    partialX_similarityAnsatz ht hΨ0, similarityAnsatz_apply, mul_zpow]
  have hm4 : ((t + a) ^ m) ^ (-4 : ℤ) = (t + a) ^ (-4 * m) := by
    rw [← Real.rpow_intCast ((t + a) ^ m) (-4), ← Real.rpow_mul ht.le]; congr 1; norm_num; ring
  have hexp3 : (t + a) ^ (m - 1) * (t + a) ^ (-3 * n + 1) = (t + a) ^ (m - 3 * n) := by
    rw [← Real.rpow_add ht]; congr 1; ring
  have hexpnl : (t + a) ^ mu * (t + a) ^ (-4 * m) * (t + a) ^ (m - n) =
      (t + a) ^ (m - 1) * (t + a) ^ (mu - 4 * m - n + 1) := by
    rw [← Real.rpow_add ht, ← Real.rpow_add ht, ← Real.rpow_add ht]; congr 1; ring
  rw [hm4, ← hexp3]
  linear_combination
    lam * (Ψ (similarityVar n a x t)) ^ (-4 : ℤ) * deriv Ψ (similarityVar n a x t) * hexpnl

end Papers.arxiv_2508_17421
