module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julieta Bollati, Ernesto A. Borrego
   Rodriguez, Adriana C. Briozzo, Colin Rogers, "A class of moving boundary problems with an
   exponential source term", arXiv:2501.08746v1, https://arxiv.org/abs/2501.08746v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Core Definitions for Moving Boundary Problems `(P_1)`–`(P_3)` (`arXiv:2501.08746`)

This module defines the partial differential operators, moving boundary domains, standing
coefficient assumptions, problem predicates `(P_1)`–`(P_3)`, and the Cole-Hopf and Bäcklund
reciprocal transformations of Section 2.1 (`main.tex:127-413`).
-/

public section

noncomputable section

open MeasureTheory Filter Set Real

namespace Papers.arxiv_2501_08746

/-! ### Partial differential operators on `(z, t) : ℝ × ℝ` -/

/-- First partial derivative `u_z(z, t)` with respect to the spatial coordinate. -/
def partialSpace (u : ℝ → ℝ → ℝ) (z t : ℝ) : ℝ :=
  deriv (fun ξ ↦ u ξ t) z

theorem partialSpace_def (u : ℝ → ℝ → ℝ) :
    partialSpace u = fun z t ↦ deriv (fun ξ ↦ u ξ t) z := by rfl

theorem partialSpace_apply (u : ℝ → ℝ → ℝ) (z t : ℝ) :
    partialSpace u z t = deriv (fun ξ ↦ u ξ t) z := by rfl

/-- Second partial derivative `u_{zz}(z, t)` with respect to the spatial coordinate. -/
def partialSpace2 (u : ℝ → ℝ → ℝ) (z t : ℝ) : ℝ :=
  deriv (deriv (fun ξ ↦ u ξ t)) z

theorem partialSpace2_def (u : ℝ → ℝ → ℝ) :
    partialSpace2 u = fun z t ↦ deriv (deriv (fun ξ ↦ u ξ t)) z := by rfl

theorem partialSpace2_apply (u : ℝ → ℝ → ℝ) (z t : ℝ) :
    partialSpace2 u z t = deriv (deriv (fun ξ ↦ u ξ t)) z := by rfl

/-- Third partial derivative `u_{zzz}(z, t)` with respect to the spatial coordinate. -/
def partialSpace3 (u : ℝ → ℝ → ℝ) (z t : ℝ) : ℝ :=
  deriv (deriv (deriv (fun ξ ↦ u ξ t))) z

theorem partialSpace3_def (u : ℝ → ℝ → ℝ) :
    partialSpace3 u = fun z t ↦ deriv (deriv (deriv (fun ξ ↦ u ξ t))) z := by rfl

theorem partialSpace3_apply (u : ℝ → ℝ → ℝ) (z t : ℝ) :
    partialSpace3 u z t = deriv (deriv (deriv (fun ξ ↦ u ξ t))) z := by rfl

/-- First partial derivative `u_t(z, t)` with respect to time `t`. -/
def partialTime (u : ℝ → ℝ → ℝ) (z t : ℝ) : ℝ :=
  deriv (fun τ ↦ u z τ) t

theorem partialTime_def (u : ℝ → ℝ → ℝ) :
    partialTime u = fun z t ↦ deriv (fun τ ↦ u z τ) t := by rfl

theorem partialTime_apply (u : ℝ → ℝ → ℝ) (z t : ℝ) :
    partialTime u z t = deriv (fun τ ↦ u z τ) t := by rfl

/-! ### Moving boundary domains (`main.tex:140, 145`) -/

/-- The unbounded open moving domain `D = {(z, t) : 0 < z < s(t), t > 0}` (`main.tex:140`). -/
def movingDomain (s : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 < p.2 ∧ 0 < p.1 ∧ p.1 < s p.2}

theorem movingDomain_def (s : ℝ → ℝ) :
    movingDomain s = {p : ℝ × ℝ | 0 < p.2 ∧ 0 < p.1 ∧ p.1 < s p.2} := by rfl

theorem mem_movingDomain_iff {s : ℝ → ℝ} {p : ℝ × ℝ} :
    p ∈ movingDomain s ↔ 0 < p.2 ∧ 0 < p.1 ∧ p.1 < s p.2 := Iff.rfl

/-- Closed spatial slices `{(z, t) : t > 0, 0 ≤ z ≤ s(t)}`. -/
def closedMovingSlice (s : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 < p.2 ∧ 0 ≤ p.1 ∧ p.1 ≤ s p.2}

theorem closedMovingSlice_def (s : ℝ → ℝ) :
    closedMovingSlice s = {p : ℝ × ℝ | 0 < p.2 ∧ 0 ≤ p.1 ∧ p.1 ≤ s p.2} := by rfl

theorem mem_closedMovingSlice_iff {s : ℝ → ℝ} {p : ℝ × ℝ} :
    p ∈ closedMovingSlice s ↔ 0 < p.2 ∧ 0 ≤ p.1 ∧ p.1 ≤ s p.2 := Iff.rfl

/-- The bounded moving domain `D_T = {(z, t) : 0 < z < s(t), 0 < t < T}` (`main.tex:145`). -/
def boundedMovingDomain (s : ℝ → ℝ) (T : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < T ∧ 0 < p.1 ∧ p.1 < s p.2}

theorem boundedMovingDomain_def (s : ℝ → ℝ) (T : ℝ) :
    boundedMovingDomain s T = {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < T ∧ 0 < p.1 ∧ p.1 < s p.2} := by rfl

theorem mem_boundedMovingDomain_iff {s : ℝ → ℝ} {T : ℝ} {p : ℝ × ℝ} :
    p ∈ boundedMovingDomain s T ↔ 0 < p.2 ∧ p.2 < T ∧ 0 < p.1 ∧ p.1 < s p.2 := Iff.rfl

/-- The lateral parabolic boundary
`B_T = {(0, t) : 0 ≤ t < T} ∪ {(s(t), t) : 0 ≤ t < T}` (`main.tex:145`). -/
def parabolicBoundary (s : ℝ → ℝ) (T : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 < T ∧ (p.1 = 0 ∨ p.1 = s p.2)}

theorem parabolicBoundary_def (s : ℝ → ℝ) (T : ℝ) :
    parabolicBoundary s T =
      {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 < T ∧ (p.1 = 0 ∨ p.1 = s p.2)} := by rfl

theorem mem_parabolicBoundary_iff {s : ℝ → ℝ} {T : ℝ} {p : ℝ × ℝ} :
    p ∈ parabolicBoundary s T ↔ 0 ≤ p.2 ∧ p.2 < T ∧ (p.1 = 0 ∨ p.1 = s p.2) := Iff.rfl

/-- Open reciprocal domain `{(x, t) : t > 0, X₀(t) < x < X₁(t)}`. -/
def reciprocalDomain (X₀ X₁ : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 < p.2 ∧ X₀ p.2 < p.1 ∧ p.1 < X₁ p.2}

theorem reciprocalDomain_def (X₀ X₁ : ℝ → ℝ) :
    reciprocalDomain X₀ X₁ = {p : ℝ × ℝ | 0 < p.2 ∧ X₀ p.2 < p.1 ∧ p.1 < X₁ p.2} := by rfl

theorem mem_reciprocalDomain_iff {X₀ X₁ : ℝ → ℝ} {p : ℝ × ℝ} :
    p ∈ reciprocalDomain X₀ X₁ ↔ 0 < p.2 ∧ X₀ p.2 < p.1 ∧ p.1 < X₁ p.2 := Iff.rfl

/-! ### Classical Regularity on Open Moving Domains -/

/-- Classical `C^{2,1}` regularity of a two-variable field `u` on a domain `Ω`: `u`, `u_z`, `u_t`,
and `u_{zz}` exist classically and are continuous on `Ω`. -/
def IsClassicalHeatRegOn (u : ℝ → ℝ → ℝ) (Ω : Set (ℝ × ℝ)) : Prop :=
  ContinuousOn (Function.uncurry u) Ω ∧
  ContinuousOn (Function.uncurry (partialSpace u)) Ω ∧
  ContinuousOn (Function.uncurry (partialTime u)) Ω ∧
  ContinuousOn (Function.uncurry (partialSpace2 u)) Ω ∧
  ∀ p ∈ Ω,
    DifferentiableAt ℝ (fun ξ ↦ u ξ p.2) p.1 ∧
    DifferentiableAt ℝ (fun τ ↦ u p.1 τ) p.2 ∧
    DifferentiableAt ℝ (fun ξ ↦ partialSpace u ξ p.2) p.1

theorem isClassicalHeatRegOn_iff {u : ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)} :
    IsClassicalHeatRegOn u Ω ↔
      ContinuousOn (Function.uncurry u) Ω ∧
      ContinuousOn (Function.uncurry (partialSpace u)) Ω ∧
      ContinuousOn (Function.uncurry (partialTime u)) Ω ∧
      ContinuousOn (Function.uncurry (partialSpace2 u)) Ω ∧
      ∀ p ∈ Ω,
        DifferentiableAt ℝ (fun ξ ↦ u ξ p.2) p.1 ∧
        DifferentiableAt ℝ (fun τ ↦ u p.1 τ) p.2 ∧
        DifferentiableAt ℝ (fun ξ ↦ partialSpace u ξ p.2) p.1 := Iff.rfl

/-- Classical regularity for reciprocal fields `Φ` on an open domain `Ω` where `(Φ⁻¹)_{xx}`
is evaluated. -/
def IsClassicalReciprocalRegOn (Φ : ℝ → ℝ → ℝ) (Ω : Set (ℝ × ℝ)) : Prop :=
  ContinuousOn (Function.uncurry Φ) Ω ∧
  ContinuousOn (Function.uncurry (partialSpace Φ)) Ω ∧
  ContinuousOn (Function.uncurry (partialTime Φ)) Ω ∧
  ContinuousOn (Function.uncurry (partialSpace2 (fun ξ τ ↦ (Φ ξ τ)⁻¹))) Ω ∧
  ∀ p ∈ Ω,
    Φ p.1 p.2 ≠ 0 ∧
    DifferentiableAt ℝ (fun ξ ↦ Φ ξ p.2) p.1 ∧
    DifferentiableAt ℝ (fun τ ↦ Φ p.1 τ) p.2 ∧
    DifferentiableAt ℝ (fun ξ ↦ partialSpace (fun η τ ↦ (Φ η τ)⁻¹) ξ p.2) p.1

theorem isClassicalReciprocalRegOn_iff {Φ : ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)} :
    IsClassicalReciprocalRegOn Φ Ω ↔
      ContinuousOn (Function.uncurry Φ) Ω ∧
      ContinuousOn (Function.uncurry (partialSpace Φ)) Ω ∧
      ContinuousOn (Function.uncurry (partialTime Φ)) Ω ∧
      ContinuousOn (Function.uncurry (partialSpace2 (fun ξ τ ↦ (Φ ξ τ)⁻¹))) Ω ∧
      ∀ p ∈ Ω,
        Φ p.1 p.2 ≠ 0 ∧
        DifferentiableAt ℝ (fun ξ ↦ Φ ξ p.2) p.1 ∧
        DifferentiableAt ℝ (fun τ ↦ Φ p.1 τ) p.2 ∧
        DifferentiableAt ℝ (fun ξ ↦ partialSpace (fun η τ ↦ (Φ η τ)⁻¹) ξ p.2) p.1 := Iff.rfl

/-! ### Section 2.1: Dirichlet Stefan Problem `(P_1)` and Cole-Hopf Problem `(P_2)` -/

/-- Standing assumptions on `L`, `v`, and `w_m` (`main.tex:138`): `L` and `v` are continuous and
positive for `t > 0`, `w_m` is differentiable for `t > 0`, `v(t) > w_m(t) > 0` for `t > 0`, and
`v(0) = w_m(0)`. -/
def IsAdmissibleStefanCoeffs (L v w_m : ℝ → ℝ) : Prop :=
  ContinuousOn L (Ioi 0) ∧
  ContinuousOn v (Ioi 0) ∧
  (∀ t, 0 < t → 0 < L t) ∧
  (∀ t, 0 < t → DifferentiableAt ℝ w_m t) ∧
  (∀ t, 0 < t → 0 < w_m t ∧ w_m t < v t) ∧
  v 0 = w_m 0

theorem isAdmissibleStefanCoeffs_iff {L v w_m : ℝ → ℝ} :
    IsAdmissibleStefanCoeffs L v w_m ↔
      ContinuousOn L (Ioi 0) ∧
      ContinuousOn v (Ioi 0) ∧
      (∀ t, 0 < t → 0 < L t) ∧
      (∀ t, 0 < t → DifferentiableAt ℝ w_m t) ∧
      (∀ t, 0 < t → 0 < w_m t ∧ w_m t < v t) ∧
      v 0 = w_m 0 := Iff.rfl

/-- Solution predicate for the Dirichlet Stefan problem `(P_1)` given by (1a)–(1e) together with
domain positivity `s(t) > 0` and classical continuity/differentiability in `D` (`main.tex:129-140`).
-/
def IsProblemP1Solution (L v w_m : ℝ → ℝ) (w : ℝ → ℝ → ℝ) (s : ℝ → ℝ) : Prop :=
  (∀ t, 0 < t → 0 < s t) ∧
  (∀ t, 0 < t → DifferentiableAt ℝ s t) ∧
  IsClassicalHeatRegOn w (movingDomain s) ∧
  (∀ z t, 0 < t → 0 < z → z < s t → partialSpace2 w z t = partialTime w z t) ∧
  (∀ t, 0 < t →
    DifferentiableAt ℝ (fun ξ ↦ w ξ t) (s t) ∧ partialSpace w (s t) t = -L t * deriv s t) ∧
  (∀ t, 0 < t → w (s t) t = w_m t) ∧
  (∀ t, 0 < t → w 0 t = v t) ∧
  s 0 = 0

theorem isProblemP1Solution_iff {L v w_m : ℝ → ℝ} {w : ℝ → ℝ → ℝ} {s : ℝ → ℝ} :
    IsProblemP1Solution L v w_m w s ↔
      (∀ t, 0 < t → 0 < s t) ∧
      (∀ t, 0 < t → DifferentiableAt ℝ s t) ∧
      IsClassicalHeatRegOn w (movingDomain s) ∧
      (∀ z t, 0 < t → 0 < z → z < s t → partialSpace2 w z t = partialTime w z t) ∧
      (∀ t, 0 < t →
        DifferentiableAt ℝ (fun ξ ↦ w ξ t) (s t) ∧ partialSpace w (s t) t = -L t * deriv s t) ∧
      (∀ t, 0 < t → w (s t) t = w_m t) ∧
      (∀ t, 0 < t → w 0 t = v t) ∧
      s 0 = 0 := Iff.rfl

/-- The Cole-Hopf transformation (2) (`\label{transf x-w}`, `main.tex:160`):
`x(z, t) = -(2 / σ) * (w_z(z, t) / w(z, t))`. -/
def coleHopfTransform (σ : ℝ) (w : ℝ → ℝ → ℝ) (z t : ℝ) : ℝ :=
  -(2 / σ) * (partialSpace w z t / w z t)

theorem coleHopfTransform_def (σ : ℝ) (w : ℝ → ℝ → ℝ) :
    coleHopfTransform σ w = fun z t ↦ -(2 / σ) * (partialSpace w z t / w z t) := by rfl

theorem coleHopfTransform_apply (σ : ℝ) (w : ℝ → ℝ → ℝ) (z t : ℝ) :
    coleHopfTransform σ w z t = -(2 / σ) * (partialSpace w z t / w z t) := by rfl

/-- The inverse Cole-Hopf transformation (4) (`\label{transf w-x}`, `main.tex:234`):
`w(z, t) = w_m(t) * exp((σ / 2) * ∫ ξ in z..s(t), x(ξ, t) dξ)`. -/
def inverseColeHopfTransform (σ : ℝ) (w_m : ℝ → ℝ)
    (x : ℝ → ℝ → ℝ) (s : ℝ → ℝ) (z t : ℝ) : ℝ :=
  w_m t * Real.exp ((σ / 2) * ∫ ξ in z..(s t), x ξ t)

theorem inverseColeHopfTransform_def (σ : ℝ) (w_m : ℝ → ℝ) (x : ℝ → ℝ → ℝ) (s : ℝ → ℝ) :
    inverseColeHopfTransform σ w_m x s =
      fun z t ↦ w_m t * Real.exp ((σ / 2) * ∫ ξ in z..(s t), x ξ t) := by rfl

theorem inverseColeHopfTransform_apply (σ : ℝ) (w_m : ℝ → ℝ)
    (x : ℝ → ℝ → ℝ) (s : ℝ → ℝ) (z t : ℝ) :
    inverseColeHopfTransform σ w_m x s z t =
      w_m t * Real.exp ((σ / 2) * ∫ ξ in z..(s t), x ξ t) := by rfl

/-- Solution predicate for the Burgers moving boundary problem `(P_2)` given by (3a)–(3e)
(`main.tex:166-175`), including domain positivity, classical regularity in `D`, endpoint
differentiability, and spatial integrability on `[0, s(t)]`. -/
def IsProblemP2Solution (σ : ℝ) (L v w_m : ℝ → ℝ) (x : ℝ → ℝ → ℝ) (s : ℝ → ℝ) : Prop :=
  (∀ t, 0 < t → 0 < s t) ∧
  (∀ t, 0 < t → DifferentiableAt ℝ s t) ∧
  IsClassicalHeatRegOn x (movingDomain s) ∧
  (∀ z t, 0 < t → 0 < z → z < s t →
    partialTime x z t = partialSpace2 x z t - σ * x z t * partialSpace x z t) ∧
  (∀ t, 0 < t → x (s t) t = (2 / σ) * (L t / w_m t) * deriv s t) ∧
  (∀ t, 0 < t →
    DifferentiableAt ℝ (fun ξ ↦ x ξ t) (s t) ∧
    partialSpace x (s t) t =
      -(2 / σ) * (deriv w_m t / w_m t) +
        (σ / 2) * (x (s t) t) ^ 2 * (1 - w_m t / L t)) ∧
  (∀ t, 0 < t →
    IntervalIntegrable (fun ξ ↦ x ξ t) volume 0 (s t) ∧
    (∫ ξ in (0 : ℝ)..(s t), x ξ t) = (2 / σ) * Real.log (v t / w_m t)) ∧
  s 0 = 0

theorem isProblemP2Solution_iff {σ : ℝ} {L v w_m : ℝ → ℝ} {x : ℝ → ℝ → ℝ} {s : ℝ → ℝ} :
    IsProblemP2Solution σ L v w_m x s ↔
      (∀ t, 0 < t → 0 < s t) ∧
      (∀ t, 0 < t → DifferentiableAt ℝ s t) ∧
      IsClassicalHeatRegOn x (movingDomain s) ∧
      (∀ z t, 0 < t → 0 < z → z < s t →
        partialTime x z t = partialSpace2 x z t - σ * x z t * partialSpace x z t) ∧
      (∀ t, 0 < t → x (s t) t = (2 / σ) * (L t / w_m t) * deriv s t) ∧
      (∀ t, 0 < t →
        DifferentiableAt ℝ (fun ξ ↦ x ξ t) (s t) ∧
        partialSpace x (s t) t =
          -(2 / σ) * (deriv w_m t / w_m t) +
            (σ / 2) * (x (s t) t) ^ 2 * (1 - w_m t / L t)) ∧
      (∀ t, 0 < t →
        IntervalIntegrable (fun ξ ↦ x ξ t) volume 0 (s t) ∧
        (∫ ξ in (0 : ℝ)..(s t), x ξ t) = (2 / σ) * Real.log (v t / w_m t)) ∧
      s 0 = 0 := Iff.rfl

/-! ### Section 2.1: Bäcklund Reciprocal Problem `(P_3)` -/

/-- Left boundary curve `X_0(t) = x(0, t)` (`\label{XceroXuno}`, `main.tex:295`). -/
def reciprocalBoundaryX0 (x : ℝ → ℝ → ℝ) (t : ℝ) : ℝ := x 0 t

theorem reciprocalBoundaryX0_def (x : ℝ → ℝ → ℝ) :
    reciprocalBoundaryX0 x = fun t ↦ x 0 t := by rfl

theorem reciprocalBoundaryX0_apply (x : ℝ → ℝ → ℝ) (t : ℝ) :
    reciprocalBoundaryX0 x t = x 0 t := by rfl

/-- Right moving boundary curve `X_1(t) = x(s(t), t)` (`\label{XceroXuno}`, `main.tex:295`). -/
def reciprocalBoundaryX1 (x : ℝ → ℝ → ℝ) (s : ℝ → ℝ) (t : ℝ) : ℝ := x (s t) t

theorem reciprocalBoundaryX1_def (x : ℝ → ℝ → ℝ) (s : ℝ → ℝ) :
    reciprocalBoundaryX1 x s = fun t ↦ x (s t) t := by rfl

theorem reciprocalBoundaryX1_apply (x : ℝ → ℝ → ℝ) (s : ℝ → ℝ) (t : ℝ) :
    reciprocalBoundaryX1 x s t = x (s t) t := by rfl

/-- The Bäcklund reciprocal transformation relations (6) (`\label{T3}`, `main.tex:288-290`). -/
def IsReciprocalBacklundOn (σ : ℝ) (x : ℝ → ℝ → ℝ) (s : ℝ → ℝ) (Ψ : ℝ → ℝ → ℝ) : Prop :=
  (∀ z t, 0 < t → 0 ≤ z → z ≤ s t → Ψ (x z t) t ≠ 0) ∧
  (∀ z t, 0 < t → 0 ≤ z → z ≤ s t → partialSpace x z t = 1 / Ψ (x z t) t) ∧
  (∀ z t, 0 < t → 0 ≤ z → z ≤ s t →
    partialTime x z t =
      -partialSpace Ψ (x z t) t / (Ψ (x z t) t) ^ 3 - σ * x z t / Ψ (x z t) t)

theorem isReciprocalBacklundOn_iff {σ : ℝ} {x : ℝ → ℝ → ℝ} {s : ℝ → ℝ} {Ψ : ℝ → ℝ → ℝ} :
    IsReciprocalBacklundOn σ x s Ψ ↔
      (∀ z t, 0 < t → 0 ≤ z → z ≤ s t → Ψ (x z t) t ≠ 0) ∧
      (∀ z t, 0 < t → 0 ≤ z → z ≤ s t → partialSpace x z t = 1 / Ψ (x z t) t) ∧
      (∀ z t, 0 < t → 0 ≤ z → z ≤ s t →
        partialTime x z t =
          -partialSpace Ψ (x z t) t / (Ψ (x z t) t) ^ 3 - σ * x z t / Ψ (x z t) t) := Iff.rfl

/-- Inverse reciprocal spatial coordinate `z(x, t) = ∫ ξ in X_0(t)..x, Ψ(ξ, t) dξ` in (10)
(`\label{defz}`, `main.tex:368`). -/
def inverseReciprocalCoordZ (Ψ : ℝ → ℝ → ℝ) (X₀ : ℝ → ℝ) (x t : ℝ) : ℝ :=
  ∫ ξ in X₀ t..x, Ψ ξ t

theorem inverseReciprocalCoordZ_def (Ψ : ℝ → ℝ → ℝ) (X₀ : ℝ → ℝ) :
    inverseReciprocalCoordZ Ψ X₀ = fun x t ↦ ∫ ξ in X₀ t..x, Ψ ξ t := by rfl

theorem inverseReciprocalCoordZ_apply (Ψ : ℝ → ℝ → ℝ) (X₀ : ℝ → ℝ) (x t : ℝ) :
    inverseReciprocalCoordZ Ψ X₀ x t = ∫ ξ in X₀ t..x, Ψ ξ t := by rfl

/-- Inverse reciprocal free boundary `s(t) = ∫ ξ in X_0(t)..X_1(t), Ψ(ξ, t) dξ` in (10)
(`\label{defz}`, `main.tex:368`). -/
def inverseReciprocalBoundaryS (Ψ : ℝ → ℝ → ℝ) (X₀ X₁ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ ξ in X₀ t..X₁ t, Ψ ξ t

theorem inverseReciprocalBoundaryS_def (Ψ : ℝ → ℝ → ℝ) (X₀ X₁ : ℝ → ℝ) :
    inverseReciprocalBoundaryS Ψ X₀ X₁ = fun t ↦ ∫ ξ in X₀ t..X₁ t, Ψ ξ t := by rfl

theorem inverseReciprocalBoundaryS_apply (Ψ : ℝ → ℝ → ℝ) (X₀ X₁ : ℝ → ℝ) (t : ℝ) :
    inverseReciprocalBoundaryS Ψ X₀ X₁ t = ∫ ξ in X₀ t..X₁ t, Ψ ξ t := by rfl

/-- Solution predicate for the reciprocal moving boundary problem `(P_3)` defined by (8a)–(8e)
(`main.tex:297-305`) with `ln(v(t) / w_m(0))` (or `ln(2 v(t) / (σ w_m(0)))` via `rhsLog`),
initial constants `(c₀, c₁)` in (8e) and (8b), non-empty domain `X₀(t) < X₁(t)`, non-vanishing
`Ψ`, and classical regularity. -/
def IsProblemP3Core (c₀ c₁ σ : ℝ) (L w_m : ℝ → ℝ) (rhsLog : ℝ → ℝ)
    (Ψ : ℝ → ℝ → ℝ) (X₀ X₁ : ℝ → ℝ) : Prop :=
  (∀ t, 0 < t → X₀ t < X₁ t) ∧
  (∀ x t, 0 < t → X₀ t ≤ x → x ≤ X₁ t → Ψ x t ≠ 0) ∧
  IsClassicalReciprocalRegOn Ψ (reciprocalDomain X₀ X₁) ∧
  (∀ t, 0 < t →
    DifferentiableAt ℝ (fun ξ ↦ Ψ ξ t) (X₀ t) ∧
    DifferentiableAt ℝ (fun ξ ↦ Ψ ξ t) (X₁ t)) ∧
  (∀ x t, 0 < t → X₀ t < x → x < X₁ t →
    partialTime Ψ x t = partialSpace2 (fun ξ τ ↦ -(Ψ ξ τ)⁻¹) x t + σ) ∧
  (∀ t, 0 < t →
    IntervalIntegrable (fun τ ↦ (σ * X₁ τ / Ψ (X₁ τ) τ) * (w_m τ / (2 * L τ) - 1) -
      partialSpace Ψ (X₁ τ) τ / (Ψ (X₁ τ) τ) ^ 3) volume 0 t ∧
    X₁ t = c₁ + ∫ τ in (0 : ℝ)..t,
      ((σ * X₁ τ / Ψ (X₁ τ) τ) * (w_m τ / (2 * L τ) - 1) -
        partialSpace Ψ (X₁ τ) τ / (Ψ (X₁ τ) τ) ^ 3)) ∧
  (∀ t, 0 < t →
    Ψ (X₁ t) t =
      (-(2 / σ) * (deriv w_m t / w_m t) +
        (σ * (X₁ t) ^ 2 / 2) * (1 - w_m t / L t))⁻¹) ∧
  (∀ t, 0 < t →
    IntervalIntegrable (fun τ ↦ (σ ^ 2 / 4) * (X₀ τ) ^ 2 - (σ / 2) * (1 / Ψ (X₀ τ) τ))
      volume 0 t ∧
    (∫ τ in (0 : ℝ)..t,
      ((σ ^ 2 / 4) * (X₀ τ) ^ 2 - (σ / 2) * (1 / Ψ (X₀ τ) τ))) = rhsLog t) ∧
  (∀ t, 0 < t →
    IntervalIntegrable (fun τ ↦ -partialSpace Ψ (X₀ τ) τ / (Ψ (X₀ τ) τ) ^ 3 -
      σ * X₀ τ / Ψ (X₀ τ) τ) volume 0 t ∧
    X₀ t = c₀ + ∫ τ in (0 : ℝ)..t,
      (-partialSpace Ψ (X₀ τ) τ / (Ψ (X₀ τ) τ) ^ 3 -
        σ * X₀ τ / Ψ (X₀ τ) τ))

theorem isProblemP3Core_iff {c₀ c₁ σ : ℝ} {L w_m rhsLog : ℝ → ℝ}
    {Ψ : ℝ → ℝ → ℝ} {X₀ X₁ : ℝ → ℝ} :
    IsProblemP3Core c₀ c₁ σ L w_m rhsLog Ψ X₀ X₁ ↔
      (∀ t, 0 < t → X₀ t < X₁ t) ∧
      (∀ x t, 0 < t → X₀ t ≤ x → x ≤ X₁ t → Ψ x t ≠ 0) ∧
      IsClassicalReciprocalRegOn Ψ (reciprocalDomain X₀ X₁) ∧
      (∀ t, 0 < t →
        DifferentiableAt ℝ (fun ξ ↦ Ψ ξ t) (X₀ t) ∧
        DifferentiableAt ℝ (fun ξ ↦ Ψ ξ t) (X₁ t)) ∧
      (∀ x t, 0 < t → X₀ t < x → x < X₁ t →
        partialTime Ψ x t = partialSpace2 (fun ξ τ ↦ -(Ψ ξ τ)⁻¹) x t + σ) ∧
      (∀ t, 0 < t →
        IntervalIntegrable (fun τ ↦ (σ * X₁ τ / Ψ (X₁ τ) τ) * (w_m τ / (2 * L τ) - 1) -
          partialSpace Ψ (X₁ τ) τ / (Ψ (X₁ τ) τ) ^ 3) volume 0 t ∧
        X₁ t = c₁ + ∫ τ in (0 : ℝ)..t,
          ((σ * X₁ τ / Ψ (X₁ τ) τ) * (w_m τ / (2 * L τ) - 1) -
            partialSpace Ψ (X₁ τ) τ / (Ψ (X₁ τ) τ) ^ 3)) ∧
      (∀ t, 0 < t →
        Ψ (X₁ t) t =
          (-(2 / σ) * (deriv w_m t / w_m t) +
            (σ * (X₁ t) ^ 2 / 2) * (1 - w_m t / L t))⁻¹) ∧
      (∀ t, 0 < t →
        IntervalIntegrable (fun τ ↦ (σ ^ 2 / 4) * (X₀ τ) ^ 2 - (σ / 2) * (1 / Ψ (X₀ τ) τ))
          volume 0 t ∧
        (∫ τ in (0 : ℝ)..t,
          ((σ ^ 2 / 4) * (X₀ τ) ^ 2 - (σ / 2) * (1 / Ψ (X₀ τ) τ))) = rhsLog t) ∧
      (∀ t, 0 < t →
        IntervalIntegrable (fun τ ↦ -partialSpace Ψ (X₀ τ) τ / (Ψ (X₀ τ) τ) ^ 3 -
          σ * X₀ τ / Ψ (X₀ τ) τ) volume 0 t ∧
        X₀ t = c₀ + ∫ τ in (0 : ℝ)..t,
          (-partialSpace Ψ (X₀ τ) τ / (Ψ (X₀ τ) τ) ^ 3 -
            σ * X₀ τ / Ψ (X₀ τ) τ)) := Iff.rfl

/-- Solution predicate for problem `(P_3)` (8a)–(8e) with initial boundary constants `(c₀, c₁)`
and repaired right-hand side `ln(v(t) / w_m(0))` in (8d). -/
def IsProblemP3SolutionWithInit (c₀ c₁ σ : ℝ) (L v w_m : ℝ → ℝ)
    (Ψ : ℝ → ℝ → ℝ) (X₀ X₁ : ℝ → ℝ) : Prop :=
  IsProblemP3Core c₀ c₁ σ L w_m (fun t ↦ Real.log (v t / w_m 0)) Ψ X₀ X₁

theorem isProblemP3SolutionWithInit_iff {c₀ c₁ σ : ℝ} {L v w_m : ℝ → ℝ}
    {Ψ : ℝ → ℝ → ℝ} {X₀ X₁ : ℝ → ℝ} :
    IsProblemP3SolutionWithInit c₀ c₁ σ L v w_m Ψ X₀ X₁ ↔
      IsProblemP3Core c₀ c₁ σ L w_m (fun t ↦ Real.log (v t / w_m 0)) Ψ X₀ X₁ := Iff.rfl

/-- Solution predicate for problem `(P_3)` (8a)–(8e) (`main.tex:297-305`) with zero initial
boundaries `c₀ = c₁ = 0` and repaired right-hand side `ln(v(t) / w_m(0))` in (8d). -/
def IsProblemP3Solution (σ : ℝ) (L v w_m : ℝ → ℝ)
    (Ψ : ℝ → ℝ → ℝ) (X₀ X₁ : ℝ → ℝ) : Prop :=
  IsProblemP3Core 0 0 σ L w_m (fun t ↦ Real.log (v t / w_m 0)) Ψ X₀ X₁

theorem isProblemP3Solution_iff {σ : ℝ} {L v w_m : ℝ → ℝ}
    {Ψ : ℝ → ℝ → ℝ} {X₀ X₁ : ℝ → ℝ} :
    IsProblemP3Solution σ L v w_m Ψ X₀ X₁ ↔
      IsProblemP3Core 0 0 σ L w_m (fun t ↦ Real.log (v t / w_m 0)) Ψ X₀ X₁ := Iff.rfl

/-- Solution predicate for problem `(P_3)` with the literal printed right-hand side
`ln(2 * v(t) / (σ * w_m(0)))` in (8d) (`\label{P3-4}`, `main.tex:302`). -/
def IsProblemP3PrintedSolution (σ : ℝ) (L v w_m : ℝ → ℝ)
    (Ψ : ℝ → ℝ → ℝ) (X₀ X₁ : ℝ → ℝ) : Prop :=
  IsProblemP3Core 0 0 σ L w_m (fun t ↦ Real.log (2 * v t / (σ * w_m 0))) Ψ X₀ X₁

theorem isProblemP3PrintedSolution_iff {σ : ℝ} {L v w_m : ℝ → ℝ}
    {Ψ : ℝ → ℝ → ℝ} {X₀ X₁ : ℝ → ℝ} :
    IsProblemP3PrintedSolution σ L v w_m Ψ X₀ X₁ ↔
      IsProblemP3Core 0 0 σ L w_m (fun t ↦ Real.log (2 * v t / (σ * w_m 0))) Ψ X₀ X₁ := Iff.rfl

end Papers.arxiv_2501_08746
