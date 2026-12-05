module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshiki Jikumaru, "On the governing
   equations of membrane O surfaces", arXiv:2510.19284 (v1), https://arxiv.org/abs/2510.19284.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_19284.MembraneEquilibrium

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Governing Equations for Membrane O Surfaces of the 2nd Kind

Formalization of the 2nd-kind governing equations in Section 4 of
Yoshiki Jikumaru, *On the governing equations of membrane O surfaces* (`arXiv:2510.19284v1`):

1. **Second-kind algebraic constraint & trigonometric parameterization (`main.tex:549-560`)**:
   verification of `q_n K₀² + q_n H₀² = q_n (H₀ A₂ - K₀ A₁)²`
   (`secondKind_constraint_identity`) and local existence of `(h, α, ξ)` realizing
   `H₀ = e^ξ sin α`, `K₀ = -e^ξ cos α`, `A₁ = cos α + h sin α`, `A₂ = sin α - h cos α`
   (`secondKind_parameterization_exists`).
2. **Membrane O surfaces of the 2nd kind**:
   under the first-integral normalization `f(x) = g(y) = q_n` (`q_n ≠ 0`) and trigonometric
   parametrization `(h, α, ξ)`, derivation of the first and third fundamental forms, the governing
   PDE system `GoverningSecondKind` (`\eqref{eq:2nd_govern}`), and the stress resultant formulas
   `\eqref{eq:2nd_stress}` (`thm_main1_2nd`).

## Main declarations

- `Papers.arxiv_2510_19284.GoverningSecondKind`,
  `Papers.arxiv_2510_19284.GoverningSecondKind_def`,
  `Papers.arxiv_2510_19284.secondKind_constraint_identity`,
  `Papers.arxiv_2510_19284.secondKind_parameterization_exists`,
  `Papers.arxiv_2510_19284.MembraneOSurfaceSecondKind`,
  `Papers.arxiv_2510_19284.thm_main1_2nd`.

## Source correspondence

- `main.tex` (`\label{sec:1st_2nd_kind}`, `arXiv:2510.19284v1`):
  - Constraint & parameterization (`main.tex:549-560`):
    `secondKind_constraint_identity`, `secondKind_parameterization_exists`.
  - `\label{thm:main1_2nd}`, `\eqref{eq:2nd_govern}`, `\eqref{eq:2nd_stress}`:
    `GoverningSecondKind`, `MembraneOSurfaceSecondKind`, `thm_main1_2nd`.

## Formalization Notes

None.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

open Matrix WithLp
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2510_19284

/-- **Governing PDE system for membrane O surfaces of the 2nd kind** (`\eqref{eq:2nd_govern}`,
`main.tex:372-379`). -/
def GoverningSecondKind (U : Set Plane2) (h α ξ : Plane2 → ℝ) : Prop :=
  ∀ pt ∈ U,
    partialX h pt = (h pt + Real.cos (α pt) / Real.sin (α pt)) * partialX ξ pt ∧
    partialY h pt = (h pt - Real.sin (α pt) / Real.cos (α pt)) * partialY ξ pt ∧
    partialXY ξ pt =
      partialX ξ pt * partialY ξ pt +
        (Real.cos (α pt) * partialY α pt / Real.sin (α pt)) * partialX ξ pt +
        (-Real.sin (α pt) * partialX α pt / Real.cos (α pt)) * partialY ξ pt ∧
    partialX (fun z ↦
      -partialX α z + partialX ξ z * (Real.cos (α z) / Real.sin (α z))) pt +
      partialY (fun z ↦
        partialY α z + partialY ξ z * (Real.sin (α z) / Real.cos (α z))) pt +
      Real.exp (2 * ξ pt) * Real.sin (α pt) * Real.cos (α pt) = 0

/-- Definitional characterization of `GoverningSecondKind`. -/
theorem GoverningSecondKind_def (U : Set Plane2) (h α ξ : Plane2 → ℝ) :
    GoverningSecondKind U h α ξ ↔
      ∀ pt ∈ U,
        partialX h pt = (h pt + Real.cos (α pt) / Real.sin (α pt)) * partialX ξ pt ∧
        partialY h pt = (h pt - Real.sin (α pt) / Real.cos (α pt)) * partialY ξ pt ∧
        partialXY ξ pt =
          partialX ξ pt * partialY ξ pt +
            (Real.cos (α pt) * partialY α pt / Real.sin (α pt)) * partialX ξ pt +
            (-Real.sin (α pt) * partialX α pt / Real.cos (α pt)) * partialY ξ pt ∧
        partialX (fun z ↦
          -partialX α z + partialX ξ z * (Real.cos (α z) / Real.sin (α z))) pt +
          partialY (fun z ↦
            partialY α z + partialY ξ z * (Real.sin (α z) / Real.cos (α z))) pt +
          Real.exp (2 * ξ pt) * Real.sin (α pt) * Real.cos (α pt) = 0 :=
  Iff.rfl

/-- Algebraic verification that the 2nd-kind representation
`H₀ = e^ξ sin α`, `K₀ = -e^ξ cos α`, `A₁ = cos α + h sin α`, `A₂ = sin α - h cos α`
satisfies the normalized constraint `q_n K₀^2 + q_n H₀^2 = q_n (H₀ A₂ - K₀ A₁)^2`
(`main.tex:549-561`). -/
theorem secondKind_constraint_identity (q_n h α ξ : ℝ) :
    let H₀ := Real.exp ξ * Real.sin α
    let K₀ := -Real.exp ξ * Real.cos α
    let A₁ := Real.cos α + h * Real.sin α
    let A₂ := Real.sin α - h * Real.cos α
    q_n * K₀ ^ 2 + q_n * H₀ ^ 2 = q_n * (H₀ * A₂ - K₀ * A₁) ^ 2 := by
  dsimp only
  have h1 : Real.sin α ^ 2 + Real.cos α ^ 2 = 1 := Real.sin_sq_add_cos_sq α
  have h2 : Real.exp ξ * Real.sin α * (Real.sin α - h * Real.cos α) -
      (-Real.exp ξ * Real.cos α) * (Real.cos α + h * Real.sin α) =
      Real.exp ξ * (Real.sin α ^ 2 + Real.cos α ^ 2) := by ring
  rw [h2, h1]
  have h3 : (-Real.exp ξ * Real.cos α) ^ 2 + (Real.exp ξ * Real.sin α) ^ 2 =
      Real.exp ξ ^ 2 * (Real.sin α ^ 2 + Real.cos α ^ 2) := by ring
  calc
    q_n * (-Real.exp ξ * Real.cos α) ^ 2 + q_n * (Real.exp ξ * Real.sin α) ^ 2
      = q_n * ((-Real.exp ξ * Real.cos α) ^ 2 + (Real.exp ξ * Real.sin α) ^ 2) := by ring
    _ = q_n * (Real.exp ξ ^ 2 * (Real.sin α ^ 2 + Real.cos α ^ 2)) := by rw [h3]
    _ = q_n * (Real.exp ξ * 1) ^ 2 := by rw [h1]; ring

/-- **Existence of the 2nd-kind trigonometric parameterization (`main.tex:549-560`)**:
given real scalars `(H₀, K₀, A₁, A₂)` satisfying `K₀² + H₀² = (H₀ A₂ - K₀ A₁)² > 0` with
positive orientation `H₀ A₂ - K₀ A₁ > 0`, there exist `(h, α, ξ)` such that
`H₀ = e^ξ sin α`, `K₀ = -e^ξ cos α`, `A₁ = cos α + h sin α`, and `A₂ = sin α - h cos α`. -/
theorem secondKind_parameterization_exists {H₀ K₀ A₁ A₂ : ℝ}
    (hcon : K₀ ^ 2 + H₀ ^ 2 = (H₀ * A₂ - K₀ * A₁) ^ 2)
    (hsum_pos : 0 < K₀ ^ 2 + H₀ ^ 2)
    (horient : 0 < H₀ * A₂ - K₀ * A₁) :
    ∃ h α ξ : ℝ,
      H₀ = Real.exp ξ * Real.sin α ∧
      K₀ = -Real.exp ξ * Real.cos α ∧
      A₁ = Real.cos α + h * Real.sin α ∧
      A₂ = Real.sin α - h * Real.cos α := by
  let E : ℝ := Real.sqrt (K₀ ^ 2 + H₀ ^ 2)
  have hE_pos : 0 < E := Real.sqrt_pos.mpr hsum_pos
  have hE_ne : E ≠ 0 := hE_pos.ne'
  have hE_eq : E = H₀ * A₂ - K₀ * A₁ := by
    dsimp only [E]
    rw [hcon, Real.sqrt_sq horient.le]
  have hE_sq : E ^ 2 = K₀ ^ 2 + H₀ ^ 2 := Real.sq_sqrt hsum_pos.le
  let ξ : ℝ := Real.log E
  have hexp_ξ : Real.exp ξ = E := Real.exp_log hE_pos
  let s : ℝ := H₀ / E
  let c : ℝ := -K₀ / E
  have hsc : s ^ 2 + c ^ 2 = 1 := by
    dsimp only [s, c]
    field_simp [hE_ne]
    linear_combination -hE_sq
  have hc_ge : -1 ≤ c := by nlinarith [sq_nonneg s]
  have hc_le : c ≤ 1 := by nlinarith [sq_nonneg s]
  have h1c2 : 1 - c ^ 2 = s ^ 2 := by linarith
  let α : ℝ := if 0 ≤ s then Real.arccos c else -Real.arccos c
  have hcos : Real.cos α = c := by
    by_cases hs : 0 ≤ s
    · simp only [α, hs, ↓reduceIte, Real.cos_arccos hc_ge hc_le]
    · simp only [α, hs, ↓reduceIte, Real.cos_neg, Real.cos_arccos hc_ge hc_le]
  have hsin : Real.sin α = s := by
    by_cases hs : 0 ≤ s
    · simp only [α, hs, ↓reduceIte, Real.sin_arccos, h1c2, Real.sqrt_sq hs]
    · have hs' : s ≤ 0 := le_of_not_ge hs
      simp only [α, hs, ↓reduceIte, Real.sin_neg, Real.sin_arccos, h1c2]
      rw [show s ^ 2 = (-s) ^ 2 from by ring, Real.sqrt_sq (neg_nonneg.mpr hs'), neg_neg]
  have hH₀ : H₀ = Real.exp ξ * Real.sin α := by
    rw [hexp_ξ, hsin]
    dsimp only [s]
    field_simp [hE_ne]
  have hK₀ : K₀ = -Real.exp ξ * Real.cos α := by
    rw [hexp_ξ, hcos]
    dsimp only [c]
    field_simp [hE_ne]
  have hunit : A₂ * Real.sin α + A₁ * Real.cos α = 1 := by
    apply mul_left_cancel₀ hE_ne
    calc
      E * (A₂ * Real.sin α + A₁ * Real.cos α)
        = (E * Real.sin α) * A₂ - (-E * Real.cos α) * A₁ := by ring
      _ = H₀ * A₂ - K₀ * A₁ := by rw [← hexp_ξ, ← hH₀, ← hK₀]
      _ = E * 1 := by rw [hE_eq, mul_one]
  let h : ℝ := A₁ * Real.sin α - A₂ * Real.cos α
  have hsc2 : Real.sin α ^ 2 + Real.cos α ^ 2 = 1 := Real.sin_sq_add_cos_sq α
  have hA₁ : A₁ = Real.cos α + h * Real.sin α := by
    dsimp only [h]
    linear_combination -A₁ * hsc2 + Real.cos α * hunit
  have hA₂ : A₂ = Real.sin α - h * Real.cos α := by
    dsimp only [h]
    linear_combination -A₂ * hsc2 + Real.sin α * hunit
  exact ⟨h, α, ξ, hH₀, hK₀, hA₁, hA₂⟩

/-- A **membrane O surface of the 2nd kind** (`\label{thm:main1_2nd}`, `main.tex:357-369`):
a membrane O surface with nonzero normal load `q_n ≠ 0` under the normalization
`f(x) = g(y) = q_n` and trigonometric parametrization `(h, α, ξ)`. -/
structure MembraneOSurfaceSecondKind (U : Set Plane2) (q_n : ℝ)
    extends MembraneOSurface U q_n where
  /-- Nonzero normal load `q_n ≠ 0`. -/
  q_n_ne_zero : q_n ≠ 0
  /-- First governing potential `h`. -/
  h : Plane2 → ℝ
  /-- Second governing potential `α`. -/
  α : Plane2 → ℝ
  /-- Third governing potential `ξ`. -/
  ξ : Plane2 → ℝ
  /-- Regularity of `(h, α, ξ)` on `U`. -/
  contDiff_h : ContDiffOn ℝ 2 h U
  contDiff_α : ContDiffOn ℝ 2 α U
  contDiff_ξ : ContDiffOn ℝ 2 ξ U
  /-- Non-parabolic conditions `sin α ≠ 0` and `cos α ≠ 0` on `U`. -/
  sin_α_ne_zero : ∀ pt ∈ U, Real.sin (α pt) ≠ 0
  cos_α_ne_zero : ∀ pt ∈ U, Real.cos (α pt) ≠ 0
  /-- Second-kind parametrization of `H₀`, `K₀`, `A₁`, `A₂` (`main.tex:555-560`). -/
  H₀_eq : ∀ pt ∈ U, -κ₁ pt * A₁ pt = Real.exp (ξ pt) * Real.sin (α pt)
  K₀_eq : ∀ pt ∈ U, -κ₂ pt * A₂ pt = -Real.exp (ξ pt) * Real.cos (α pt)
  A₁_eq : ∀ pt ∈ U, A₁ pt = Real.cos (α pt) + h pt * Real.sin (α pt)
  A₂_eq : ∀ pt ∈ U, A₂ pt = Real.sin (α pt) - h pt * Real.cos (α pt)
  /-- Normalized first integrals `f(x) = q_n` and `g(y) = q_n` (`main.tex:565-568`). -/
  firstIntegralX_norm : ∀ pt ∈ U,
    2 * (T₂ pt * A₁ pt) * (-κ₁ pt * A₁ pt) - q_n * A₁ pt ^ 2 = -q_n
  firstIntegralY_norm : ∀ pt ∈ U,
    2 * (T₁ pt * A₂ pt) * (-κ₂ pt * A₂ pt) - q_n * A₂ pt ^ 2 = -q_n

private lemma secondKind_A₁y {U : Set Plane2} {q_n : ℝ}
    (M : MembraneOSurfaceSecondKind U q_n) {pt : Plane2} (hpt : pt ∈ U) :
    partialY M.A₁ pt =
      (-Real.sin (M.α pt) + M.h pt * Real.cos (M.α pt)) * partialY M.α pt +
        partialY M.h pt * Real.sin (M.α pt) := by
  have hU := M.isOpen_U.mem_nhds hpt
  have hh : DifferentiableAt ℝ M.h pt := (M.contDiff_h.contDiffAt hU).differentiableAt (by simp)
  have hα : DifferentiableAt ℝ M.α pt := (M.contDiff_α.contDiffAt hU).differentiableAt (by simp)
  have hev : M.A₁ =ᶠ[nhds pt] fun z ↦ Real.cos (M.α z) + M.h z * Real.sin (M.α z) := by
    filter_upwards [hU] with z hz using M.A₁_eq z hz
  rw [partialY_def, hev.fderiv_eq, ← partialY_def,
    partialY_add (f := fun z ↦ Real.cos (M.α z)) (g := fun z ↦ M.h z * Real.sin (M.α z))
      (Real.differentiable_cos.differentiableAt.comp pt hα)
      (hh.mul (Real.differentiable_sin.differentiableAt.comp pt hα)),
    partialY_mul (f := M.h) (g := fun z ↦ Real.sin (M.α z))
      hh (Real.differentiable_sin.differentiableAt.comp pt hα),
    partialY_cos hα, partialY_sin hα]
  ring

private lemma secondKind_A₂x {U : Set Plane2} {q_n : ℝ}
    (M : MembraneOSurfaceSecondKind U q_n) {pt : Plane2} (hpt : pt ∈ U) :
    partialX M.A₂ pt =
      (Real.cos (M.α pt) + M.h pt * Real.sin (M.α pt)) * partialX M.α pt -
        partialX M.h pt * Real.cos (M.α pt) := by
  have hU := M.isOpen_U.mem_nhds hpt
  have hh : DifferentiableAt ℝ M.h pt := (M.contDiff_h.contDiffAt hU).differentiableAt (by simp)
  have hα : DifferentiableAt ℝ M.α pt := (M.contDiff_α.contDiffAt hU).differentiableAt (by simp)
  have hev : M.A₂ =ᶠ[nhds pt] fun z ↦ Real.sin (M.α z) - M.h z * Real.cos (M.α z) := by
    filter_upwards [hU] with z hz using M.A₂_eq z hz
  rw [partialX_def, hev.fderiv_eq, ← partialX_def,
    partialX_sub (f := fun z ↦ Real.sin (M.α z)) (g := fun z ↦ M.h z * Real.cos (M.α z))
      (Real.differentiable_sin.differentiableAt.comp pt hα)
      (hh.mul (Real.differentiable_cos.differentiableAt.comp pt hα)),
    partialX_mul (f := M.h) (g := fun z ↦ Real.cos (M.α z))
      hh (Real.differentiable_cos.differentiableAt.comp pt hα),
    partialX_sin hα, partialX_cos hα]
  ring

private lemma secondKind_H₀y {U : Set Plane2} {q_n : ℝ}
    (M : MembraneOSurfaceSecondKind U q_n) {pt : Plane2} (hpt : pt ∈ U) :
    partialY (fun z ↦ -M.κ₁ z * M.A₁ z) pt =
      Real.exp (M.ξ pt) *
        (partialY M.ξ pt * Real.sin (M.α pt) + partialY M.α pt * Real.cos (M.α pt)) := by
  have hU := M.isOpen_U.mem_nhds hpt
  have hα : DifferentiableAt ℝ M.α pt := (M.contDiff_α.contDiffAt hU).differentiableAt (by simp)
  have hξ : DifferentiableAt ℝ M.ξ pt := (M.contDiff_ξ.contDiffAt hU).differentiableAt (by simp)
  have hev : (fun z ↦ -M.κ₁ z * M.A₁ z) =ᶠ[nhds pt]
      fun z ↦ Real.exp (M.ξ z) * Real.sin (M.α z) := by
    filter_upwards [hU] with z hz using M.H₀_eq z hz
  rw [partialY_def, hev.fderiv_eq, ← partialY_def,
    partialY_mul (f := fun z ↦ Real.exp (M.ξ z)) (g := fun z ↦ Real.sin (M.α z))
      (Real.differentiable_exp.differentiableAt.comp pt hξ)
      (Real.differentiable_sin.differentiableAt.comp pt hα),
    partialY_exp hξ, partialY_sin hα]
  ring

private lemma secondKind_K₀x {U : Set Plane2} {q_n : ℝ}
    (M : MembraneOSurfaceSecondKind U q_n) {pt : Plane2} (hpt : pt ∈ U) :
    partialX (fun z ↦ -M.κ₂ z * M.A₂ z) pt =
      -Real.exp (M.ξ pt) *
        (partialX M.ξ pt * Real.cos (M.α pt) - partialX M.α pt * Real.sin (M.α pt)) := by
  have hU := M.isOpen_U.mem_nhds hpt
  have hα : DifferentiableAt ℝ M.α pt := (M.contDiff_α.contDiffAt hU).differentiableAt (by simp)
  have hξ : DifferentiableAt ℝ M.ξ pt := (M.contDiff_ξ.contDiffAt hU).differentiableAt (by simp)
  have hev : (fun z ↦ -M.κ₂ z * M.A₂ z) =ᶠ[nhds pt]
      fun z ↦ -(Real.exp (M.ξ z) * Real.cos (M.α z)) := by
    filter_upwards [hU] with z hz using by rw [M.K₀_eq z hz]; ring
  rw [partialX_def, hev.fderiv_eq, ← partialX_def, partialX_neg,
    partialX_mul (f := fun z ↦ Real.exp (M.ξ z)) (g := fun z ↦ Real.cos (M.α z))
      (Real.differentiable_exp.differentiableAt.comp pt hξ)
      (Real.differentiable_cos.differentiableAt.comp pt hα),
    partialX_exp hξ, partialX_cos hα]
  ring

private lemma secondKind_p_eq {U : Set Plane2} {q_n : ℝ}
    (M : MembraneOSurfaceSecondKind U q_n) {pt : Plane2} (hpt : pt ∈ U) :
    M.p pt = -partialY M.α pt - partialY M.ξ pt * (Real.sin (M.α pt) / Real.cos (M.α pt)) := by
  have hmc := M.H₀y_eq pt hpt
  rw [secondKind_H₀y M hpt, M.K₀_eq pt hpt] at hmc
  have hdiv := congrArg (· / (-Real.exp (M.ξ pt) * Real.cos (M.α pt))) hmc
  field_simp [Real.exp_ne_zero _, M.cos_α_ne_zero pt hpt] at hdiv ⊢
  linarith

private lemma secondKind_q_eq {U : Set Plane2} {q_n : ℝ}
    (M : MembraneOSurfaceSecondKind U q_n) {pt : Plane2} (hpt : pt ∈ U) :
    M.q pt = partialX M.α pt - partialX M.ξ pt * (Real.cos (M.α pt) / Real.sin (M.α pt)) := by
  have hmc := M.K₀x_eq pt hpt
  rw [secondKind_K₀x M hpt, M.H₀_eq pt hpt] at hmc
  have hdiv := congrArg (· / (Real.exp (M.ξ pt) * Real.sin (M.α pt))) hmc
  field_simp [Real.exp_ne_zero _, M.sin_α_ne_zero pt hpt] at hdiv ⊢
  linarith

private lemma secondKind_hx_eq {U : Set Plane2} {q_n : ℝ}
    (M : MembraneOSurfaceSecondKind U q_n) {pt : Plane2} (hpt : pt ∈ U) :
    partialX M.h pt = (M.h pt + Real.cos (M.α pt) / Real.sin (M.α pt)) * partialX M.ξ pt := by
  have hsin : Real.sin (M.α pt) ≠ 0 := M.sin_α_ne_zero pt hpt
  have hcos : Real.cos (M.α pt) ≠ 0 := M.cos_α_ne_zero pt hpt
  have hl := M.A₂x_eq pt hpt
  rw [secondKind_A₂x M hpt, M.A₁_eq pt hpt, secondKind_q_eq M hpt] at hl
  field_simp [hsin] at hl ⊢
  apply mul_left_cancel₀ hcos
  linear_combination -hl

private lemma secondKind_hy_eq {U : Set Plane2} {q_n : ℝ}
    (M : MembraneOSurfaceSecondKind U q_n) {pt : Plane2} (hpt : pt ∈ U) :
    partialY M.h pt = (M.h pt - Real.sin (M.α pt) / Real.cos (M.α pt)) * partialY M.ξ pt := by
  have hsin : Real.sin (M.α pt) ≠ 0 := M.sin_α_ne_zero pt hpt
  have hcos : Real.cos (M.α pt) ≠ 0 := M.cos_α_ne_zero pt hpt
  have hl := M.A₁y_eq pt hpt
  rw [secondKind_A₁y M hpt, M.A₂_eq pt hpt, secondKind_p_eq M hpt] at hl
  field_simp [hcos] at hl ⊢
  apply mul_left_cancel₀ hsin
  linear_combination hl

/-- **Theorem 4.2 (`\label{thm:main1_2nd}`, `main.tex:357-390`)**:
For a membrane O surface of the 2nd kind, the first and third fundamental forms are given by
`\mathrm{I} = (\cos α + h \sin α)^2 dx^2 + (\sin α - h \cos α)^2 dy^2` and
`\mathrm{III} = e^{2ξ}(\sin^2 α \, dx^2 + \cos^2 α \, dy^2)`, `(h, α, ξ)` solves the
governing system `GoverningSecondKind` (`\eqref{eq:2nd_govern}`), and the stress resultants
`T₁, T₂` are given by `\eqref{eq:2nd_stress}`. -/
theorem thm_main1_2nd {U : Set Plane2} {q_n : ℝ} (M : MembraneOSurfaceSecondKind U q_n) :
    (∀ pt ∈ U,
      ParametricSurface.firstFundForm M.r pt =
        !![(Real.cos (M.α pt) + M.h pt * Real.sin (M.α pt)) ^ 2, 0;
          0, (Real.sin (M.α pt) - M.h pt * Real.cos (M.α pt)) ^ 2]) ∧
    (∀ pt ∈ U,
      ParametricSurface.firstFundForm M.toCurvatureLineSurface.N pt =
        !![Real.exp (2 * M.ξ pt) * Real.sin (M.α pt) ^ 2, 0;
          0, Real.exp (2 * M.ξ pt) * Real.cos (M.α pt) ^ 2]) ∧
    GoverningSecondKind U M.h M.α M.ξ ∧
    (∀ pt ∈ U,
      M.T₁ pt = (q_n * Real.exp (-M.ξ pt) / 2) *
        ((2 * M.h pt * Real.sin (M.α pt) + (1 - M.h pt ^ 2) * Real.cos (M.α pt)) /
          (Real.sin (M.α pt) - M.h pt * Real.cos (M.α pt))) ∧
      M.T₂ pt = (q_n * Real.exp (-M.ξ pt) / 2) *
        ((2 * M.h pt * Real.cos (M.α pt) - (1 - M.h pt ^ 2) * Real.sin (M.α pt)) /
          (Real.cos (M.α pt) + M.h pt * Real.sin (M.α pt)))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro pt hpt
    rw [M.toCurvatureLineSurface.firstFundForm_eq hpt, M.A₁_eq pt hpt, M.A₂_eq pt hpt]
  · intro pt hpt
    rw [M.toCurvatureLineSurface.thirdFundForm_eq hpt,
      CurvatureLineSurface.H₀_def, CurvatureLineSurface.K₀_def,
      M.H₀_eq pt hpt, M.K₀_eq pt hpt, two_mul, Real.exp_add]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  · rw [GoverningSecondKind_def]
    intro pt hpt
    have hU := M.isOpen_U.mem_nhds hpt
    have hh : DifferentiableAt ℝ M.h pt := (M.contDiff_h.contDiffAt hU).differentiableAt (by simp)
    have hα : DifferentiableAt ℝ M.α pt := (M.contDiff_α.contDiffAt hU).differentiableAt (by simp)
    have hξ : DifferentiableAt ℝ M.ξ pt := (M.contDiff_ξ.contDiffAt hU).differentiableAt (by simp)
    have hsin : Real.sin (M.α pt) ≠ 0 := M.sin_α_ne_zero pt hpt
    have hcos : Real.cos (M.α pt) ≠ 0 := M.cos_α_ne_zero pt hpt
    have hsc2 : Real.sin (M.α pt) ^ 2 + Real.cos (M.α pt) ^ 2 = 1 :=
      Real.sin_sq_add_cos_sq (M.α pt)
    have hhx := secondKind_hx_eq M hpt
    have hhy := secondKind_hy_eq M hpt
    have hξxy : partialXY M.ξ pt =
        partialX M.ξ pt * partialY M.ξ pt +
          (Real.cos (M.α pt) * partialY M.α pt / Real.sin (M.α pt)) * partialX M.ξ pt +
          (-Real.sin (M.α pt) * partialX M.α pt / Real.cos (M.α pt)) * partialY M.ξ pt := by
      have hsymm_h := partialXY_eq_partialYX (M.contDiff_h.contDiffAt hU)
      have hsymm_ξ := partialXY_eq_partialYX (M.contDiff_ξ.contDiffAt hU)
      have hhx_ev : partialX M.h =ᶠ[nhds pt] fun z ↦
          (M.h z + Real.cos (M.α z) / Real.sin (M.α z)) * partialX M.ξ z := by
        filter_upwards [hU] with z hz using secondKind_hx_eq M hz
      have hhy_ev : partialY M.h =ᶠ[nhds pt] fun z ↦
          (M.h z - Real.sin (M.α z) / Real.cos (M.α z)) * partialY M.ξ z := by
        filter_upwards [hU] with z hz using secondKind_hy_eq M hz
      have hξx_diff : DifferentiableAt ℝ (partialX M.ξ) pt := by
        rw [show partialX M.ξ = fun z ↦ fderiv ℝ M.ξ z (EuclideanSpace.single 0 1) from
          funext (partialX_def M.ξ)]
        exact ((M.contDiff_ξ.contDiffAt hU).fderiv_right
          (by norm_num : (1 + 1 : WithTop ℕ∞) ≤ 2)).differentiableAt
          (by simp) |>.clm_apply (differentiableAt_const _)
      have hξy_diff : DifferentiableAt ℝ (partialY M.ξ) pt := by
        rw [show partialY M.ξ = fun z ↦ fderiv ℝ M.ξ z (EuclideanSpace.single 1 1) from
          funext (partialY_def M.ξ)]
        exact ((M.contDiff_ξ.contDiffAt hU).fderiv_right
          (by norm_num : (1 + 1 : WithTop ℕ∞) ≤ 2)).differentiableAt
          (by simp) |>.clm_apply (differentiableAt_const _)
      have hcot_diff : DifferentiableAt ℝ (fun z ↦ Real.cos (M.α z) / Real.sin (M.α z)) pt :=
        (Real.differentiable_cos.differentiableAt.div
          Real.differentiable_sin.differentiableAt hsin).comp pt hα
      have htan_diff : DifferentiableAt ℝ (fun z ↦ Real.sin (M.α z) / Real.cos (M.α z)) pt :=
        (Real.differentiable_sin.differentiableAt.div
          Real.differentiable_cos.differentiableAt hcos).comp pt hα
      have h1 : partialXY M.h pt =
          partialY (fun z ↦
            (M.h z + Real.cos (M.α z) / Real.sin (M.α z)) * partialX M.ξ z) pt := by
        rw [partialXY_def, partialY_def, hhx_ev.fderiv_eq, ← partialY_def]
      have h2 : partialYX M.h pt =
          partialX (fun z ↦
            (M.h z - Real.sin (M.α z) / Real.cos (M.α z)) * partialY M.ξ z) pt := by
        rw [partialYX_def, partialX_def, hhy_ev.fderiv_eq, ← partialX_def]
      rw [partialY_mul (f := fun z ↦ M.h z + Real.cos (M.α z) / Real.sin (M.α z))
          (g := partialX M.ξ) (hh.add hcot_diff) hξx_diff,
        partialY_add (f := M.h) (g := fun z ↦ Real.cos (M.α z) / Real.sin (M.α z)) hh hcot_diff,
        partialY_div (f := fun z ↦ Real.cos (M.α z)) (g := fun z ↦ Real.sin (M.α z))
          (Real.differentiable_cos.differentiableAt.comp pt hα)
          (Real.differentiable_sin.differentiableAt.comp pt hα) hsin,
        partialY_cos hα, partialY_sin hα] at h1
      rw [partialX_mul (f := fun z ↦ M.h z - Real.sin (M.α z) / Real.cos (M.α z))
          (g := partialY M.ξ) (hh.sub htan_diff) hξy_diff,
        partialX_sub (f := M.h) (g := fun z ↦ Real.sin (M.α z) / Real.cos (M.α z)) hh htan_diff,
        partialX_div (f := fun z ↦ Real.sin (M.α z)) (g := fun z ↦ Real.cos (M.α z))
          (Real.differentiable_sin.differentiableAt.comp pt hα)
          (Real.differentiable_cos.differentiableAt.comp pt hα) hcos,
        partialX_sin hα, partialX_cos hα] at h2
      have heq := h1.symm.trans (hsymm_h.trans h2)
      rw [← partialXY_def, ← partialYX_def, ← hsymm_ξ, hhy, hhx] at heq
      field_simp [hsin, hcos] at heq ⊢
      linear_combination heq -
        (Real.sin (M.α pt) * Real.cos (M.α pt) *
            (partialXY M.ξ pt - partialX M.ξ pt * partialY M.ξ pt) -
          Real.cos (M.α pt) ^ 2 * partialY M.α pt * partialX M.ξ pt +
          Real.sin (M.α pt) ^ 2 * partialX M.α pt * partialY M.ξ pt) * hsc2
    have hgauss_eqn :
        partialX (fun z ↦
          -partialX M.α z + partialX M.ξ z * (Real.cos (M.α z) / Real.sin (M.α z))) pt +
        partialY (fun z ↦
          partialY M.α z + partialY M.ξ z * (Real.sin (M.α z) / Real.cos (M.α z))) pt +
        Real.exp (2 * M.ξ pt) * Real.sin (M.α pt) * Real.cos (M.α pt) = 0 := by
      have hg := M.toCurvatureLineSurface.gauss_equation hpt
      have hp_ev : M.p =ᶠ[nhds pt] fun z ↦
          -(partialY M.α z + partialY M.ξ z * (Real.sin (M.α z) / Real.cos (M.α z))) := by
        filter_upwards [hU] with z hz using by rw [secondKind_p_eq M hz]; ring
      have hq_ev : M.q =ᶠ[nhds pt] fun z ↦
          -(-partialX M.α z + partialX M.ξ z * (Real.cos (M.α z) / Real.sin (M.α z))) := by
        filter_upwards [hU] with z hz using by rw [secondKind_q_eq M hz]; ring
      have h2ξ : Real.exp (M.ξ pt) ^ 2 = Real.exp (2 * M.ξ pt) := by
        rw [sq, ← Real.exp_add, ← two_mul]
      rw [partialY_def, hp_ev.fderiv_eq, ← partialY_def, partialY_neg,
        partialX_def, hq_ev.fderiv_eq, ← partialX_def, partialX_neg,
        CurvatureLineSurface.H₀_def, CurvatureLineSurface.K₀_def,
        M.H₀_eq pt hpt, M.K₀_eq pt hpt] at hg
      linear_combination -hg - Real.sin (M.α pt) * Real.cos (M.α pt) * h2ξ
    exact ⟨hhx, hhy, hξxy, hgauss_eqn⟩
  · intro pt hpt
    have hsin : Real.sin (M.α pt) ≠ 0 := M.sin_α_ne_zero pt hpt
    have hcos : Real.cos (M.α pt) ≠ 0 := M.cos_α_ne_zero pt hpt
    have hA₁_ne : Real.cos (M.α pt) + M.h pt * Real.sin (M.α pt) ≠ 0 := by
      rw [← M.A₁_eq pt hpt]; exact M.A₁_ne_zero hpt
    have hA₂_ne : Real.sin (M.α pt) - M.h pt * Real.cos (M.α pt) ≠ 0 := by
      rw [← M.A₂_eq pt hpt]; exact M.A₂_ne_zero hpt
    have hexp_ne : Real.exp (M.ξ pt) ≠ 0 := Real.exp_ne_zero _
    have hexp_neg : Real.exp (-M.ξ pt) = (Real.exp (M.ξ pt))⁻¹ := Real.exp_neg (M.ξ pt)
    have hsc2 : Real.sin (M.α pt) ^ 2 + Real.cos (M.α pt) ^ 2 = 1 :=
      Real.sin_sq_add_cos_sq (M.α pt)
    have hfiX := M.firstIntegralX_norm pt hpt
    have hfiY := M.firstIntegralY_norm pt hpt
    rw [M.H₀_eq pt hpt, M.A₁_eq pt hpt] at hfiX
    rw [M.K₀_eq pt hpt, M.A₂_eq pt hpt] at hfiY
    refine ⟨?_, ?_⟩
    · rw [hexp_neg]
      field_simp [hexp_ne, hcos, hA₂_ne] at hfiY ⊢
      apply mul_left_cancel₀ hcos
      linear_combination -hfiY - q_n * hsc2
    · rw [hexp_neg]
      field_simp [hexp_ne, hsin, hA₁_ne] at hfiX ⊢
      apply mul_left_cancel₀ hsin
      linear_combination hfiX + q_n * hsc2

end Papers.arxiv_2510_19284

end
