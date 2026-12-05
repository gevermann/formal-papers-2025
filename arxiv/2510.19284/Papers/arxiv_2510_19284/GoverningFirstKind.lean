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

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Governing Equations for Membrane O Surfaces of the 1st Kind

Formalization of the 1st-kind governing system in Section 4 of
Yoshiki Jikumaru, *On the governing equations of membrane O surfaces* (`arXiv:2510.19284v1`):

1. **Governing PDE system and algebraic parameterization**:
   the 1st-kind PDE system `GoverningFirstKind` (`\eqref{eq:1st_govern}`), its definitional
   equivalence `GoverningFirstKind_def`, verification of the normalized algebraic constraint
   `firstKind_constraint_identity`, and existence of `(h, α, ξ)` from the algebraic constraint
   (`firstKind_parameterization_exists`, `main.tex:493-506`).
2. **Membrane O surfaces of the 1st kind**:
   under the first-integral normalization `f(x) = -g(y) = q_n` (`q_n ≠ 0`) and representation
   `H₀ = e^ξ sinh α`, `K₀ = e^ξ cosh α`, `A₁ = cosh α + h sinh α`, `A₂ = sinh α + h cosh α`,
   derivation of the first and third fundamental forms, `GoverningFirstKind`, and the stress
   resultant formulas `\eqref{eq:1st_stress}` (`thm_main1_1st`).

## Main declarations

- `Papers.arxiv_2510_19284.GoverningFirstKind`,
  `Papers.arxiv_2510_19284.GoverningFirstKind_def`,
  `Papers.arxiv_2510_19284.firstKind_constraint_identity`,
  `Papers.arxiv_2510_19284.firstKind_parameterization_exists`,
  `Papers.arxiv_2510_19284.MembraneOSurfaceFirstKind`,
  `Papers.arxiv_2510_19284.thm_main1_1st`.

## Source correspondence

- `main.tex` (`\label{sec:1st_2nd_kind}`, `arXiv:2510.19284v1`):
  - Algebraic constraint and 1st-kind parameterization (`main.tex:493-506`):
    `firstKind_constraint_identity`, `firstKind_parameterization_exists`.
  - `\label{thm:main1_1st}`, `\eqref{eq:1st_govern}`, `\eqref{eq:1st_stress}`:
    `GoverningFirstKind`, `MembraneOSurfaceFirstKind`, `thm_main1_1st`.

## Formalization Notes

None in the theorem statements. (In the proof of `\ref{thm:main1_1st}` at `main.tex:511-514`,
the left-hand labels `(A₁)_y / A₂` and `(H₀)_y / K₀` are swapped in display `(35)`; the
derivation below proves the exact identities `(A₁)_y / A₂ = α_y + h_y / (1 + h coth α)` and
`(H₀)_y / K₀ = α_y + ξ_y tanh α`.)

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

open Matrix WithLp
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2510_19284

/-! ### Membrane O surfaces of the 1st kind -/

/-- **Governing PDE system for membrane O surfaces of the 1st kind** (`\eqref{eq:1st_govern}`,
`main.tex:335-344`). -/
def GoverningFirstKind (U : Set Plane2) (h α ξ : Plane2 → ℝ) : Prop :=
  ∀ pt ∈ U,
    partialX h pt = (h pt + Real.cosh (α pt) / Real.sinh (α pt)) * partialX ξ pt ∧
    partialY h pt = (h pt + Real.sinh (α pt) / Real.cosh (α pt)) * partialY ξ pt ∧
    partialXY ξ pt =
      partialX ξ pt * partialY ξ pt +
        (Real.cosh (α pt) * partialY α pt / Real.sinh (α pt)) * partialX ξ pt +
        (Real.sinh (α pt) * partialX α pt / Real.cosh (α pt)) * partialY ξ pt ∧
    partialX (fun z ↦ partialX α z + partialX ξ z * (Real.cosh (α z) / Real.sinh (α z))) pt +
      partialY (fun z ↦ partialY α z + partialY ξ z * (Real.sinh (α z) / Real.cosh (α z))) pt +
      Real.exp (2 * ξ pt) * Real.sinh (α pt) * Real.cosh (α pt) = 0

/-- Definitional unfolding lemma for `GoverningFirstKind`. -/
theorem GoverningFirstKind_def (U : Set Plane2) (h α ξ : Plane2 → ℝ) :
    GoverningFirstKind U h α ξ ↔
      ∀ pt ∈ U,
        partialX h pt = (h pt + Real.cosh (α pt) / Real.sinh (α pt)) * partialX ξ pt ∧
        partialY h pt = (h pt + Real.sinh (α pt) / Real.cosh (α pt)) * partialY ξ pt ∧
        partialXY ξ pt =
          partialX ξ pt * partialY ξ pt +
            (Real.cosh (α pt) * partialY α pt / Real.sinh (α pt)) * partialX ξ pt +
            (Real.sinh (α pt) * partialX α pt / Real.cosh (α pt)) * partialY ξ pt ∧
        partialX (fun z ↦ partialX α z +
            partialX ξ z * (Real.cosh (α z) / Real.sinh (α z))) pt +
          partialY (fun z ↦ partialY α z +
            partialY ξ z * (Real.sinh (α z) / Real.cosh (α z))) pt +
          Real.exp (2 * ξ pt) * Real.sinh (α pt) * Real.cosh (α pt) = 0 :=
  Iff.rfl

/-- Algebraic verification that the 1st-kind representation
`H₀ = e^ξ sinh α`, `K₀ = e^ξ cosh α`, `A₁ = cosh α + h sinh α`, `A₂ = sinh α + h cosh α`
satisfies the normalized constraint `q_n K₀^2 - q_n H₀^2 = q_n (H₀ A₂ - K₀ A₁)^2`
(`main.tex:493-506`). -/
theorem firstKind_constraint_identity (q_n h α ξ : ℝ) :
    let H₀ := Real.exp ξ * Real.sinh α
    let K₀ := Real.exp ξ * Real.cosh α
    let A₁ := Real.cosh α + h * Real.sinh α
    let A₂ := Real.sinh α + h * Real.cosh α
    q_n * K₀ ^ 2 - q_n * H₀ ^ 2 = q_n * (H₀ * A₂ - K₀ * A₁) ^ 2 := by
  dsimp only
  have h1 : Real.cosh α ^ 2 - Real.sinh α ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq α
  have h2 : Real.exp ξ * Real.sinh α * (Real.sinh α + h * Real.cosh α) -
      Real.exp ξ * Real.cosh α * (Real.cosh α + h * Real.sinh α) =
      -Real.exp ξ * (Real.cosh α ^ 2 - Real.sinh α ^ 2) := by ring
  rw [h2, h1]
  have h3 : (Real.exp ξ * Real.cosh α) ^ 2 - (Real.exp ξ * Real.sinh α) ^ 2 =
      Real.exp ξ ^ 2 * (Real.cosh α ^ 2 - Real.sinh α ^ 2) := by ring
  calc
    q_n * (Real.exp ξ * Real.cosh α) ^ 2 - q_n * (Real.exp ξ * Real.sinh α) ^ 2
      = q_n * ((Real.exp ξ * Real.cosh α) ^ 2 - (Real.exp ξ * Real.sinh α) ^ 2) := by ring
    _ = q_n * (Real.exp ξ ^ 2 * (Real.cosh α ^ 2 - Real.sinh α ^ 2)) := by rw [h3]
    _ = q_n * (-Real.exp ξ * 1) ^ 2 := by rw [h1]; ring

/-- Existence of the 1st-kind hyperbolic parameterization `(h, α, ξ)` from the algebraic
constraint `K₀^2 - H₀^2 = (H₀ A₂ - K₀ A₁)^2` (`main.tex:493-506`). -/
theorem firstKind_parameterization_exists {H₀ K₀ A₁ A₂ : ℝ}
    (hcon : K₀ ^ 2 - H₀ ^ 2 = (H₀ * A₂ - K₀ * A₁) ^ 2)
    (hK₀_pos : 0 < K₀) (hdiff_pos : 0 < K₀ ^ 2 - H₀ ^ 2)
    (horient : 0 < K₀ * A₁ - H₀ * A₂) :
    ∃ h α ξ : ℝ,
      H₀ = Real.exp ξ * Real.sinh α ∧
      K₀ = Real.exp ξ * Real.cosh α ∧
      A₁ = Real.cosh α + h * Real.sinh α ∧
      A₂ = Real.sinh α + h * Real.cosh α := by
  let E : ℝ := Real.sqrt (K₀ ^ 2 - H₀ ^ 2)
  have hE_pos : 0 < E := Real.sqrt_pos.mpr hdiff_pos
  have hE_ne : E ≠ 0 := hE_pos.ne'
  have hE_sq : E ^ 2 = K₀ ^ 2 - H₀ ^ 2 := Real.sq_sqrt hdiff_pos.le
  have hE_eq : E = K₀ * A₁ - H₀ * A₂ := by
    have hsq : K₀ ^ 2 - H₀ ^ 2 = (K₀ * A₁ - H₀ * A₂) ^ 2 := by rw [hcon]; ring
    rw [show E = Real.sqrt (K₀ ^ 2 - H₀ ^ 2) from rfl, hsq, Real.sqrt_sq horient.le]
  have hprod : (K₀ + H₀) * (K₀ - H₀) = K₀ ^ 2 - H₀ ^ 2 := by ring
  have hsum_pos : 0 < K₀ + H₀ := by
    by_contra hle
    have hle' : K₀ + H₀ ≤ 0 := not_lt.mp hle
    have hsub_pos' : 0 < K₀ - H₀ := by linarith
    have hle0 : (K₀ + H₀) * (K₀ - H₀) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle' hsub_pos'.le
    linarith [hprod]
  have hsub_pos : 0 < K₀ - H₀ := by
    by_contra hle
    have hle' : K₀ - H₀ ≤ 0 := not_lt.mp hle
    have hle0 : (K₀ + H₀) * (K₀ - H₀) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hsum_pos.le hle'
    linarith [hprod]
  let ξ : ℝ := Real.log E
  have hexp_ξ : Real.exp ξ = E := Real.exp_log hE_pos
  let u : ℝ := Real.sqrt ((K₀ + H₀) / (K₀ - H₀))
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (div_pos hsum_pos hsub_pos)
  have hu_sq : u ^ 2 = (K₀ + H₀) / (K₀ - H₀) := Real.sq_sqrt (div_pos hsum_pos hsub_pos).le
  let α : ℝ := Real.log u
  have hexp_α : Real.exp α = u := Real.exp_log hu_pos
  have hexp_neg_α : Real.exp (-α) = u⁻¹ := by rw [Real.exp_neg, hexp_α]
  have hEu_sq : (E * u) ^ 2 = (K₀ + H₀) ^ 2 := by
    rw [mul_pow, hE_sq, hu_sq]
    field_simp [hsub_pos.ne']
    ring
  have hEu : E * u = K₀ + H₀ := by
    have h := Real.sqrt_sq (mul_pos hE_pos hu_pos).le
    rw [hEu_sq, Real.sqrt_sq hsum_pos.le] at h
    exact h.symm
  have hEdivu_sq : (E / u) ^ 2 = (K₀ - H₀) ^ 2 := by
    rw [div_pow, hE_sq, hu_sq]
    field_simp [hsum_pos.ne', hsub_pos.ne']
    ring
  have hEdivu : E / u = K₀ - H₀ := by
    have h := Real.sqrt_sq (div_pos hE_pos hu_pos).le
    rw [hEdivu_sq, Real.sqrt_sq hsub_pos.le] at h
    exact h.symm
  have hEinv : E * u⁻¹ = K₀ - H₀ := by simpa [div_eq_mul_inv] using hEdivu
  have hH₀_eq : H₀ = Real.exp ξ * Real.sinh α := by
    rw [Real.sinh_eq, hexp_ξ, hexp_α, hexp_neg_α, mul_div_assoc', mul_sub, hEu, hEinv]
    ring
  have hK₀_eq : K₀ = Real.exp ξ * Real.cosh α := by
    rw [Real.cosh_eq, hexp_ξ, hexp_α, hexp_neg_α, mul_div_assoc', mul_add, hEu, hEinv]
    ring
  let h : ℝ := A₂ * Real.cosh α - A₁ * Real.sinh α
  have h1 : A₁ * Real.cosh α - A₂ * Real.sinh α = 1 := by
    have heq : E * (A₁ * Real.cosh α - A₂ * Real.sinh α) = E * 1 := by
      calc
        E * (A₁ * Real.cosh α - A₂ * Real.sinh α)
          = (E * Real.cosh α) * A₁ - (E * Real.sinh α) * A₂ := by ring
        _ = K₀ * A₁ - H₀ * A₂ := by rw [← hexp_ξ, ← hK₀_eq, ← hH₀_eq]
        _ = E := hE_eq.symm
        _ = E * 1 := (mul_one E).symm
    exact mul_left_cancel₀ hE_ne heq
  have hch2 : Real.cosh α ^ 2 - Real.sinh α ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq α
  refine ⟨h, α, ξ, hH₀_eq, hK₀_eq, ?_, ?_⟩
  · calc
      A₁ = A₁ * (Real.cosh α ^ 2 - Real.sinh α ^ 2) := by rw [hch2, mul_one]
      _ = Real.cosh α * (A₁ * Real.cosh α - A₂ * Real.sinh α) + h * Real.sinh α := by
        dsimp only [h]; ring
      _ = Real.cosh α + h * Real.sinh α := by rw [h1, mul_one]
  · calc
      A₂ = A₂ * (Real.cosh α ^ 2 - Real.sinh α ^ 2) := by rw [hch2, mul_one]
      _ = Real.sinh α * (A₁ * Real.cosh α - A₂ * Real.sinh α) + h * Real.cosh α := by
        dsimp only [h]; ring
      _ = Real.sinh α + h * Real.cosh α := by rw [h1, mul_one]

/-- A **membrane O surface of the 1st kind** (`\label{thm:main1_1st}`, `main.tex:320-332`):
a membrane O surface with nonzero normal load `q_n ≠ 0` under the normalization
`f(x) = -g(y) = q_n` and hyperbolic parametrization `(h, α, ξ)`. -/
structure MembraneOSurfaceFirstKind (U : Set Plane2) (q_n : ℝ)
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
  /-- Non-parabolic condition `sinh α ≠ 0` on `U`. -/
  sinh_α_ne_zero : ∀ pt ∈ U, Real.sinh (α pt) ≠ 0
  /-- First-kind parametrization of `H₀`, `K₀`, `A₁`, `A₂` (`\eqref{eq:1st_kind_parameters}`). -/
  H₀_eq : ∀ pt ∈ U, -κ₁ pt * A₁ pt = Real.exp (ξ pt) * Real.sinh (α pt)
  K₀_eq : ∀ pt ∈ U, -κ₂ pt * A₂ pt = Real.exp (ξ pt) * Real.cosh (α pt)
  A₁_eq : ∀ pt ∈ U, A₁ pt = Real.cosh (α pt) + h pt * Real.sinh (α pt)
  A₂_eq : ∀ pt ∈ U, A₂ pt = Real.sinh (α pt) + h pt * Real.cosh (α pt)
  /-- Normalized first integrals `f(x) = q_n` and `g(y) = -q_n` (`\eqref{eq:first_integral}`). -/
  firstIntegralX_norm : ∀ pt ∈ U,
    2 * (T₂ pt * A₁ pt) * (-κ₁ pt * A₁ pt) - q_n * A₁ pt ^ 2 = -q_n
  firstIntegralY_norm : ∀ pt ∈ U,
    2 * (T₁ pt * A₂ pt) * (-κ₂ pt * A₂ pt) - q_n * A₂ pt ^ 2 = q_n

private lemma differentiableAt_h {U : Set Plane2} {q_n : ℝ}
    (M : MembraneOSurfaceFirstKind U q_n) {pt : Plane2} (hpt : pt ∈ U) :
    DifferentiableAt ℝ M.h pt :=
  (M.contDiff_h.contDiffAt (M.isOpen_U.mem_nhds hpt)).differentiableAt (by simp)

private lemma differentiableAt_α {U : Set Plane2} {q_n : ℝ}
    (M : MembraneOSurfaceFirstKind U q_n) {pt : Plane2} (hpt : pt ∈ U) :
    DifferentiableAt ℝ M.α pt :=
  (M.contDiff_α.contDiffAt (M.isOpen_U.mem_nhds hpt)).differentiableAt (by simp)

private lemma differentiableAt_ξ {U : Set Plane2} {q_n : ℝ}
    (M : MembraneOSurfaceFirstKind U q_n) {pt : Plane2} (hpt : pt ∈ U) :
    DifferentiableAt ℝ M.ξ pt :=
  (M.contDiff_ξ.contDiffAt (M.isOpen_U.mem_nhds hpt)).differentiableAt (by simp)

private lemma firstKind_p_eq {U : Set Plane2} {q_n : ℝ}
    (M : MembraneOSurfaceFirstKind U q_n) {pt : Plane2} (hpt : pt ∈ U) :
    M.p pt = partialY M.α pt + partialY M.ξ pt * (Real.sinh (M.α pt) / Real.cosh (M.α pt)) := by
  have hU := M.isOpen_U.mem_nhds hpt
  have hα := differentiableAt_α M hpt
  have hξ := differentiableAt_ξ M hpt
  have hch : Real.cosh (M.α pt) ≠ 0 := (Real.cosh_pos (M.α pt)).ne'
  have hexp_ne : Real.exp (M.ξ pt) ≠ 0 := Real.exp_ne_zero _
  have hH₀y_expr : partialY (fun z ↦ -M.κ₁ z * M.A₁ z) pt =
      Real.exp (M.ξ pt) *
        (partialY M.ξ pt * Real.sinh (M.α pt) + partialY M.α pt * Real.cosh (M.α pt)) := by
    have hev : (fun z ↦ -M.κ₁ z * M.A₁ z) =ᶠ[nhds pt]
        fun z ↦ Real.exp (M.ξ z) * Real.sinh (M.α z) := by
      filter_upwards [hU] with z hz using M.H₀_eq z hz
    rw [partialY_def, hev.fderiv_eq, ← partialY_def,
      partialY_mul (f := fun z ↦ Real.exp (M.ξ z)) (g := fun z ↦ Real.sinh (M.α z))
        (Real.differentiable_exp.differentiableAt.comp pt hξ)
        (Real.differentiable_sinh.differentiableAt.comp pt hα),
      partialY_exp hξ, partialY_sinh hα]
    ring
  have hmc := M.H₀y_eq pt hpt
  rw [hH₀y_expr, M.K₀_eq pt hpt] at hmc
  have hdiv := congrArg (· / (Real.exp (M.ξ pt) * Real.cosh (M.α pt))) hmc
  field_simp [hexp_ne, hch] at hdiv ⊢
  linarith

private lemma firstKind_q_eq {U : Set Plane2} {q_n : ℝ}
    (M : MembraneOSurfaceFirstKind U q_n) {pt : Plane2} (hpt : pt ∈ U) :
    M.q pt = partialX M.α pt + partialX M.ξ pt * (Real.cosh (M.α pt) / Real.sinh (M.α pt)) := by
  have hU := M.isOpen_U.mem_nhds hpt
  have hα := differentiableAt_α M hpt
  have hξ := differentiableAt_ξ M hpt
  have hsh : Real.sinh (M.α pt) ≠ 0 := M.sinh_α_ne_zero pt hpt
  have hexp_ne : Real.exp (M.ξ pt) ≠ 0 := Real.exp_ne_zero _
  have hK₀x_expr : partialX (fun z ↦ -M.κ₂ z * M.A₂ z) pt =
      Real.exp (M.ξ pt) *
        (partialX M.ξ pt * Real.cosh (M.α pt) + partialX M.α pt * Real.sinh (M.α pt)) := by
    have hev : (fun z ↦ -M.κ₂ z * M.A₂ z) =ᶠ[nhds pt]
        fun z ↦ Real.exp (M.ξ z) * Real.cosh (M.α z) := by
      filter_upwards [hU] with z hz using M.K₀_eq z hz
    rw [partialX_def, hev.fderiv_eq, ← partialX_def,
      partialX_mul (f := fun z ↦ Real.exp (M.ξ z)) (g := fun z ↦ Real.cosh (M.α z))
        (Real.differentiable_exp.differentiableAt.comp pt hξ)
        (Real.differentiable_cosh.differentiableAt.comp pt hα),
      partialX_exp hξ, partialX_cosh hα]
    ring
  have hmc := M.K₀x_eq pt hpt
  rw [hK₀x_expr, M.H₀_eq pt hpt] at hmc
  have hdiv := congrArg (· / (Real.exp (M.ξ pt) * Real.sinh (M.α pt))) hmc
  field_simp [hexp_ne, hsh] at hdiv ⊢
  linarith

private lemma firstKind_hx_eq {U : Set Plane2} {q_n : ℝ}
    (M : MembraneOSurfaceFirstKind U q_n) {pt : Plane2} (hpt : pt ∈ U) :
    partialX M.h pt = (M.h pt + Real.cosh (M.α pt) / Real.sinh (M.α pt)) * partialX M.ξ pt := by
  have hA₂x_expr : partialX M.A₂ pt =
      (Real.cosh (M.α pt) + M.h pt * Real.sinh (M.α pt)) * partialX M.α pt +
        partialX M.h pt * Real.cosh (M.α pt) := by
    have hh := differentiableAt_h M hpt
    have hα := differentiableAt_α M hpt
    have hev : M.A₂ =ᶠ[nhds pt] fun z ↦ Real.sinh (M.α z) + M.h z * Real.cosh (M.α z) := by
      filter_upwards [M.isOpen_U.mem_nhds hpt] with z hz using M.A₂_eq z hz
    rw [partialX_def, hev.fderiv_eq, ← partialX_def,
      partialX_add (f := fun z ↦ Real.sinh (M.α z)) (g := fun z ↦ M.h z * Real.cosh (M.α z))
        (Real.differentiable_sinh.differentiableAt.comp pt hα)
        (hh.mul (Real.differentiable_cosh.differentiableAt.comp pt hα)),
      partialX_mul (f := M.h) (g := fun z ↦ Real.cosh (M.α z))
        hh (Real.differentiable_cosh.differentiableAt.comp pt hα),
      partialX_sinh hα, partialX_cosh hα]
    ring
  have hl := M.A₂x_eq pt hpt
  rw [hA₂x_expr, M.A₁_eq pt hpt, firstKind_q_eq M hpt] at hl
  field_simp [M.sinh_α_ne_zero pt hpt] at hl ⊢
  have hl' : Real.cosh (M.α pt) *
      (Real.sinh (M.α pt) * partialX M.h pt -
        (Real.sinh (M.α pt) * M.h pt + Real.cosh (M.α pt)) * partialX M.ξ pt) = 0 := by
    linear_combination hl
  have hzero := (mul_eq_zero.mp hl').resolve_left (Real.cosh_pos (M.α pt)).ne'
  linear_combination hzero

private lemma firstKind_hy_eq {U : Set Plane2} {q_n : ℝ}
    (M : MembraneOSurfaceFirstKind U q_n) {pt : Plane2} (hpt : pt ∈ U) :
    partialY M.h pt = (M.h pt + Real.sinh (M.α pt) / Real.cosh (M.α pt)) * partialY M.ξ pt := by
  have hA₁y_expr : partialY M.A₁ pt =
      (Real.sinh (M.α pt) + M.h pt * Real.cosh (M.α pt)) * partialY M.α pt +
        partialY M.h pt * Real.sinh (M.α pt) := by
    have hh := differentiableAt_h M hpt
    have hα := differentiableAt_α M hpt
    have hev : M.A₁ =ᶠ[nhds pt] fun z ↦ Real.cosh (M.α z) + M.h z * Real.sinh (M.α z) := by
      filter_upwards [M.isOpen_U.mem_nhds hpt] with z hz using M.A₁_eq z hz
    rw [partialY_def, hev.fderiv_eq, ← partialY_def,
      partialY_add (f := fun z ↦ Real.cosh (M.α z)) (g := fun z ↦ M.h z * Real.sinh (M.α z))
        (Real.differentiable_cosh.differentiableAt.comp pt hα)
        (hh.mul (Real.differentiable_sinh.differentiableAt.comp pt hα)),
      partialY_mul (f := M.h) (g := fun z ↦ Real.sinh (M.α z))
        hh (Real.differentiable_sinh.differentiableAt.comp pt hα),
      partialY_cosh hα, partialY_sinh hα]
    ring
  have hl := M.A₁y_eq pt hpt
  rw [hA₁y_expr, M.A₂_eq pt hpt, firstKind_p_eq M hpt] at hl
  field_simp [(Real.cosh_pos (M.α pt)).ne'] at hl ⊢
  have hl' : Real.sinh (M.α pt) *
      (Real.cosh (M.α pt) * partialY M.h pt -
        (Real.cosh (M.α pt) * M.h pt + Real.sinh (M.α pt)) * partialY M.ξ pt) = 0 := by
    linear_combination hl
  have hzero := (mul_eq_zero.mp hl').resolve_left (M.sinh_α_ne_zero pt hpt)
  linear_combination hzero

/-- **Theorem 4.1 (`\label{thm:main1_1st}`, `main.tex:320-355`)**:
For a membrane O surface of the 1st kind, the first and third fundamental forms are given by
`\mathrm{I} = (\cosh α + h \sinh α)^2 dx^2 + (\sinh α + h \cosh α)^2 dy^2` and
`\mathrm{III} = e^{2ξ}(\sinh^2 α \, dx^2 + \cosh^2 α \, dy^2)`, `(h, α, ξ)` solves the
governing system `GoverningFirstKind` (`\eqref{eq:1st_govern}`), and the stress resultants
`T₁, T₂` are given by `\eqref{eq:1st_stress}`. -/
theorem thm_main1_1st {U : Set Plane2} {q_n : ℝ} (M : MembraneOSurfaceFirstKind U q_n) :
    (∀ pt ∈ U,
      ParametricSurface.firstFundForm M.r pt =
        !![(Real.cosh (M.α pt) + M.h pt * Real.sinh (M.α pt)) ^ 2, 0;
          0, (Real.sinh (M.α pt) + M.h pt * Real.cosh (M.α pt)) ^ 2]) ∧
    (∀ pt ∈ U,
      ParametricSurface.firstFundForm M.toCurvatureLineSurface.N pt =
        !![Real.exp (2 * M.ξ pt) * Real.sinh (M.α pt) ^ 2, 0;
          0, Real.exp (2 * M.ξ pt) * Real.cosh (M.α pt) ^ 2]) ∧
    GoverningFirstKind U M.h M.α M.ξ ∧
    (∀ pt ∈ U,
      M.T₁ pt = (q_n * Real.exp (-M.ξ pt) / 2) *
        ((2 * M.h pt * Real.sinh (M.α pt) + (1 + M.h pt ^ 2) * Real.cosh (M.α pt)) /
          (Real.sinh (M.α pt) + M.h pt * Real.cosh (M.α pt))) ∧
      M.T₂ pt = (q_n * Real.exp (-M.ξ pt) / 2) *
        ((2 * M.h pt * Real.cosh (M.α pt) + (1 + M.h pt ^ 2) * Real.sinh (M.α pt)) /
          (Real.cosh (M.α pt) + M.h pt * Real.sinh (M.α pt)))) := by
  refine ⟨?_, ?_, (GoverningFirstKind_def _ _ _ _).mpr ?_, ?_⟩
  · intro pt hpt
    rw [M.toCurvatureLineSurface.firstFundForm_eq hpt, M.A₁_eq pt hpt, M.A₂_eq pt hpt]
  · intro pt hpt
    have hH : (M.toCurvatureLineSurface.H₀ pt) ^ 2 =
        Real.exp (2 * M.ξ pt) * Real.sinh (M.α pt) ^ 2 := by
      rw [CurvatureLineSurface.H₀_def, M.H₀_eq pt hpt, two_mul, Real.exp_add]
      ring
    have hK : (M.toCurvatureLineSurface.K₀ pt) ^ 2 =
        Real.exp (2 * M.ξ pt) * Real.cosh (M.α pt) ^ 2 := by
      rw [CurvatureLineSurface.K₀_def, M.K₀_eq pt hpt, two_mul, Real.exp_add]
      ring
    rw [M.toCurvatureLineSurface.thirdFundForm_eq hpt, hH, hK]
  · intro pt hpt
    have hU := M.isOpen_U.mem_nhds hpt
    have hh := differentiableAt_h M hpt
    have hα := differentiableAt_α M hpt
    have hsh : Real.sinh (M.α pt) ≠ 0 := M.sinh_α_ne_zero pt hpt
    have hch : Real.cosh (M.α pt) ≠ 0 := (Real.cosh_pos (M.α pt)).ne'
    have hch2 : Real.cosh (M.α pt) ^ 2 - Real.sinh (M.α pt) ^ 2 = 1 :=
      Real.cosh_sq_sub_sinh_sq (M.α pt)
    have hhx := firstKind_hx_eq M hpt
    have hhy := firstKind_hy_eq M hpt
    have hξxy : partialXY M.ξ pt =
        partialX M.ξ pt * partialY M.ξ pt +
          (Real.cosh (M.α pt) * partialY M.α pt / Real.sinh (M.α pt)) * partialX M.ξ pt +
          (Real.sinh (M.α pt) * partialX M.α pt / Real.cosh (M.α pt)) * partialY M.ξ pt := by
      have hsymm_h := partialXY_eq_partialYX (M.contDiff_h.contDiffAt hU)
      have hsymm_ξ := partialXY_eq_partialYX (M.contDiff_ξ.contDiffAt hU)
      have hhx_ev : partialX M.h =ᶠ[nhds pt] fun z ↦
          (M.h z + Real.cosh (M.α z) / Real.sinh (M.α z)) * partialX M.ξ z := by
        filter_upwards [hU] with z hz using firstKind_hx_eq M hz
      have hhy_ev : partialY M.h =ᶠ[nhds pt] fun z ↦
          (M.h z + Real.sinh (M.α z) / Real.cosh (M.α z)) * partialY M.ξ z := by
        filter_upwards [hU] with z hz using firstKind_hy_eq M hz
      have hξx_diff : DifferentiableAt ℝ (partialX M.ξ) pt := by
        rw [show partialX M.ξ = fun z ↦ fderiv ℝ M.ξ z (EuclideanSpace.single 0 1) from
          funext (partialX_def M.ξ)]
        exact (((M.contDiff_ξ.contDiffAt hU).fderiv_right (m := 1) (by decide)).differentiableAt
          one_ne_zero).clm_apply (differentiableAt_const _)
      have hξy_diff : DifferentiableAt ℝ (partialY M.ξ) pt := by
        rw [show partialY M.ξ = fun z ↦ fderiv ℝ M.ξ z (EuclideanSpace.single 1 1) from
          funext (partialY_def M.ξ)]
        exact (((M.contDiff_ξ.contDiffAt hU).fderiv_right (m := 1) (by decide)).differentiableAt
          one_ne_zero).clm_apply (differentiableAt_const _)
      have hcoth_diff : DifferentiableAt ℝ (fun z ↦ Real.cosh (M.α z) / Real.sinh (M.α z)) pt := by
        rw [show (fun z ↦ Real.cosh (M.α z) / Real.sinh (M.α z)) =
            fun z ↦ Real.cosh (M.α z) * (Real.sinh (M.α z))⁻¹ by
          funext z; exact div_eq_mul_inv _ _]
        exact (Real.differentiable_cosh.differentiableAt.comp pt hα).mul
          ((Real.differentiable_sinh.differentiableAt.comp pt hα).inv hsh)
      have htanh_diff : DifferentiableAt ℝ (fun z ↦ Real.sinh (M.α z) / Real.cosh (M.α z)) pt := by
        rw [show (fun z ↦ Real.sinh (M.α z) / Real.cosh (M.α z)) =
            fun z ↦ Real.sinh (M.α z) * (Real.cosh (M.α z))⁻¹ by
          funext z; exact div_eq_mul_inv _ _]
        exact (Real.differentiable_sinh.differentiableAt.comp pt hα).mul
          ((Real.differentiable_cosh.differentiableAt.comp pt hα).inv hch)
      have h1 : partialXY M.h pt =
          partialY (fun z ↦
            (M.h z + Real.cosh (M.α z) / Real.sinh (M.α z)) * partialX M.ξ z) pt := by
        rw [partialXY_def, partialY_def, hhx_ev.fderiv_eq, ← partialY_def]
      have h2 : partialYX M.h pt =
          partialX (fun z ↦
            (M.h z + Real.sinh (M.α z) / Real.cosh (M.α z)) * partialY M.ξ z) pt := by
        rw [partialYX_def, partialX_def, hhy_ev.fderiv_eq, ← partialX_def]
      rw [partialY_mul
          (f := fun z ↦ M.h z + Real.cosh (M.α z) / Real.sinh (M.α z)) (g := partialX M.ξ)
          (hh.add hcoth_diff) hξx_diff,
        partialY_add (f := M.h) (g := fun z ↦ Real.cosh (M.α z) / Real.sinh (M.α z))
          hh hcoth_diff,
        partialY_div (f := fun z ↦ Real.cosh (M.α z)) (g := fun z ↦ Real.sinh (M.α z))
          (Real.differentiable_cosh.differentiableAt.comp pt hα)
          (Real.differentiable_sinh.differentiableAt.comp pt hα) hsh,
        partialY_cosh hα, partialY_sinh hα] at h1
      rw [partialX_mul
          (f := fun z ↦ M.h z + Real.sinh (M.α z) / Real.cosh (M.α z)) (g := partialY M.ξ)
          (hh.add htanh_diff) hξy_diff,
        partialX_add (f := M.h) (g := fun z ↦ Real.sinh (M.α z) / Real.cosh (M.α z))
          hh htanh_diff,
        partialX_div (f := fun z ↦ Real.sinh (M.α z)) (g := fun z ↦ Real.cosh (M.α z))
          (Real.differentiable_sinh.differentiableAt.comp pt hα)
          (Real.differentiable_cosh.differentiableAt.comp pt hα) hch,
        partialX_sinh hα, partialX_cosh hα] at h2
      have heq := h1.symm.trans (hsymm_h.trans h2)
      rw [← partialXY_def, ← partialYX_def, hsymm_ξ, hhy, hhx] at heq
      rw [hsymm_ξ]
      field_simp [hsh, hch] at heq ⊢
      linear_combination heq -
        (Real.sinh (M.α pt) * Real.cosh (M.α pt) *
            (partialYX M.ξ pt - partialX M.ξ pt * partialY M.ξ pt) -
          Real.cosh (M.α pt) ^ 2 * partialY M.α pt * partialX M.ξ pt -
          Real.sinh (M.α pt) ^ 2 * partialX M.α pt * partialY M.ξ pt) * hch2
    have hgauss_eqn :
        partialX (fun z ↦
          partialX M.α z + partialX M.ξ z * (Real.cosh (M.α z) / Real.sinh (M.α z))) pt +
        partialY (fun z ↦
          partialY M.α z + partialY M.ξ z * (Real.sinh (M.α z) / Real.cosh (M.α z))) pt +
        Real.exp (2 * M.ξ pt) * Real.sinh (M.α pt) * Real.cosh (M.α pt) = 0 := by
      have hg := M.toCurvatureLineSurface.gauss_equation hpt
      have hp_ev : M.p =ᶠ[nhds pt] fun z ↦
          partialY M.α z + partialY M.ξ z * (Real.sinh (M.α z) / Real.cosh (M.α z)) := by
        filter_upwards [hU] with z hz using firstKind_p_eq M hz
      have hq_ev : M.q =ᶠ[nhds pt] fun z ↦
          partialX M.α z + partialX M.ξ z * (Real.cosh (M.α z) / Real.sinh (M.α z)) := by
        filter_upwards [hU] with z hz using firstKind_q_eq M hz
      have h2ξ : Real.exp (M.ξ pt) ^ 2 = Real.exp (2 * M.ξ pt) := by
        rw [sq, ← Real.exp_add, ← two_mul]
      rw [partialY_def, hp_ev.fderiv_eq, ← partialY_def,
        partialX_def, hq_ev.fderiv_eq, ← partialX_def,
        CurvatureLineSurface.H₀_def, CurvatureLineSurface.K₀_def,
        M.H₀_eq pt hpt, M.K₀_eq pt hpt] at hg
      have hg' : partialY (fun z ↦ partialY M.α z +
          partialY M.ξ z * (Real.sinh (M.α z) / Real.cosh (M.α z))) pt +
        partialX (fun z ↦ partialX M.α z +
          partialX M.ξ z * (Real.cosh (M.α z) / Real.sinh (M.α z))) pt +
        Real.exp (M.ξ pt) ^ 2 * Real.sinh (M.α pt) * Real.cosh (M.α pt) = 0 := by
        linear_combination hg
      rw [h2ξ] at hg'
      linarith [hg']
    exact ⟨hhx, hhy, hξxy, hgauss_eqn⟩
  · intro pt hpt
    have hsh : Real.sinh (M.α pt) ≠ 0 := M.sinh_α_ne_zero pt hpt
    have hch : Real.cosh (M.α pt) ≠ 0 := (Real.cosh_pos (M.α pt)).ne'
    have hA₁_ne : Real.cosh (M.α pt) + M.h pt * Real.sinh (M.α pt) ≠ 0 := by
      rw [← M.A₁_eq pt hpt]; exact M.A₁_ne_zero hpt
    have hA₂_ne : Real.sinh (M.α pt) + M.h pt * Real.cosh (M.α pt) ≠ 0 := by
      rw [← M.A₂_eq pt hpt]; exact M.A₂_ne_zero hpt
    have hexp_ne : Real.exp (M.ξ pt) ≠ 0 := Real.exp_ne_zero _
    have hexp_neg : Real.exp (-M.ξ pt) = (Real.exp (M.ξ pt))⁻¹ := Real.exp_neg (M.ξ pt)
    have hch2 : Real.cosh (M.α pt) ^ 2 - Real.sinh (M.α pt) ^ 2 = 1 :=
      Real.cosh_sq_sub_sinh_sq (M.α pt)
    have hfiX := M.firstIntegralX_norm pt hpt
    have hfiY := M.firstIntegralY_norm pt hpt
    rw [M.H₀_eq pt hpt, M.A₁_eq pt hpt] at hfiX
    rw [M.K₀_eq pt hpt, M.A₂_eq pt hpt] at hfiY
    refine ⟨?_, ?_⟩
    · rw [hexp_neg]
      field_simp [hexp_ne, hch, hA₂_ne] at hfiY ⊢
      apply mul_left_cancel₀ hch
      linear_combination hfiY - q_n * hch2
    · rw [hexp_neg]
      field_simp [hexp_ne, hsh, hA₁_ne] at hfiX ⊢
      apply mul_left_cancel₀ hsh
      linear_combination hfiX + q_n * hch2

end Papers.arxiv_2510_19284

end
