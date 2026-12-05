module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayantan Choudhury, Nicolas Loizou,
   "Extragradient Method for $(L_0, L_1)$-Lipschitz Root-finding Problems", arXiv:2510.22421,
   https://arxiv.org/abs/2510.22421v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2510_22421/README.md.
-/

public import PaperLib.Optimization.MonotoneEquation.HalfspaceProjection
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Multivariate Cubic Saddle Problem and GlobalForsaken (`arXiv:2510.22421`)

Formalizes the Section 5 / Appendix F Hilbert cubic min-max saddle
problem `\eqref{eq:min_max_cubic_Rd}` and the Section 5 GlobalForsaken problem
`\eqref{eq:globalforsaken}` from Sayantan Choudhury and Nicolas Loizou, *Extragradient Method for
$(L_0, L_1)$-Lipschitz Root-finding Problems* (`arXiv:2510.22421`).

## Main declarations

- **Appendix F / Eq. `\eqref{eq:min_max_cubic_Rd}`**:
  - `Papers.arxiv_2510_22421.cubicSaddleRdObj`, `Papers.arxiv_2510_22421.cubicSaddleRdOp`
  - `Papers.arxiv_2510_22421.convexOn_cubicSaddleRdObj`,
    `Papers.arxiv_2510_22421.concaveOn_cubicSaddleRdObj`
  - `Papers.arxiv_2510_22421.isMonotoneOperator_cubicSaddleRdOp`
  - `Papers.arxiv_2510_22421.cubicSaddleRdOp_eq_zero_iff`
- **Section 5 / Eq. `\eqref{eq:globalforsaken}`**:
  - `Papers.arxiv_2510_22421.globalForsakenPsi`,
    `Papers.arxiv_2510_22421.globalForsakenGradPsi`,
    `Papers.arxiv_2510_22421.globalForsakenObj`,
    `Papers.arxiv_2510_22421.globalForsakenOp`
  - `Papers.arxiv_2510_22421.hasDerivAt_globalForsakenPsi`,
    `Papers.arxiv_2510_22421.globalForsakenPsi_nonneg`,
    `Papers.arxiv_2510_22421.globalForsaken_isGlobalNash`,
    `Papers.arxiv_2510_22421.not_isMonotoneOperator_globalForsakenOp`

## Source correspondence

- Section 5 (`\eqref{eq:min_max_cubic_Rd}`) and Appendix F:
  `cubicSaddleRdObj`, `cubicSaddleRdOp`, `convexOn_cubicSaddleRdObj`,
  `concaveOn_cubicSaddleRdObj`, `isMonotoneOperator_cubicSaddleRdOp`,
  `cubicSaddleRdOp_eq_zero_iff`.
- Section 5 (`\eqref{eq:globalforsaken}`): `globalForsakenPsi`, `globalForsakenGradPsi`,
  `globalForsakenObj`, `globalForsakenOp`, `hasDerivAt_globalForsakenPsi`,
  `globalForsakenPsi_nonneg`, `globalForsaken_isGlobalNash`, `globalForsakenOp_zero`,
  `not_isMonotoneOperator_globalForsakenOp`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2510_22421

open Set
open scoped InnerProductSpace

/-! ### Section 5 & Appendix F: Multivariate Cubic Saddle Problem `\eqref{eq:min_max_cubic_Rd}` -/

section CubicSaddleRd

variable {U V : Type*}
variable [NormedAddCommGroup U] [InnerProductSpace ℝ U]
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Saddle objective
`L(w₁, w₂) = (1 / 3) * ⟪w₁, A w₁⟫^(3/2) + ⟪w₁, B w₂⟫ - (1 / 3) * ⟪w₂, C w₂⟫^(3/2)`
of `\eqref{eq:min_max_cubic_Rd}`. -/
noncomputable def cubicSaddleRdObj (A : U →L[ℝ] U) (B : V →L[ℝ] U) (C : V →L[ℝ] V)
    (w₁ : U) (w₂ : V) : ℝ :=
  (1 / 3 : ℝ) * Real.sqrt ⟪w₁, A w₁⟫_ℝ ^ 3 + ⟪w₁, B w₂⟫_ℝ -
    (1 / 3 : ℝ) * Real.sqrt ⟪w₂, C w₂⟫_ℝ ^ 3

theorem cubicSaddleRdObj_def (A : U →L[ℝ] U) (B : V →L[ℝ] U) (C : V →L[ℝ] V)
    (w₁ : U) (w₂ : V) :
    cubicSaddleRdObj A B C w₁ w₂ =
      (1 / 3 : ℝ) * Real.sqrt ⟪w₁, A w₁⟫_ℝ ^ 3 + ⟪w₁, B w₂⟫_ℝ -
        (1 / 3 : ℝ) * Real.sqrt ⟪w₂, C w₂⟫_ℝ ^ 3 := rfl

/-- Primal-dual saddle operator associated with `\eqref{eq:min_max_cubic_Rd}` on `WithLp 2 (U × V)`:
`F(w₁, w₂) = (√⟪w₁, A w₁⟫ • A w₁ + B w₂, √⟪w₂, C w₂⟫ • C w₂ - B† w₁)`. -/
noncomputable def cubicSaddleRdOp [CompleteSpace U] [CompleteSpace V]
    (A : U →L[ℝ] U) (B : V →L[ℝ] U) (C : V →L[ℝ] V) :
    WithLp 2 (U × V) → WithLp 2 (U × V) :=
  MonotoneEquation.saddleOperator
    (fun w₁ w₂ ↦ Real.sqrt ⟪w₁, A w₁⟫_ℝ • A w₁ + B w₂)
    (fun w₁ w₂ ↦ B.adjoint w₁ - Real.sqrt ⟪w₂, C w₂⟫_ℝ • C w₂)

theorem cubicSaddleRdOp_def [CompleteSpace U] [CompleteSpace V]
    (A : U →L[ℝ] U) (B : V →L[ℝ] U) (C : V →L[ℝ] V)
    (z : WithLp 2 (U × V)) :
    cubicSaddleRdOp A B C z =
      WithLp.toLp 2
        (Real.sqrt ⟪z.fst, A z.fst⟫_ℝ • A z.fst + B z.snd,
          Real.sqrt ⟪z.snd, C z.snd⟫_ℝ • C z.snd - B.adjoint z.fst) := by
  apply WithLp.ofLp_injective 2
  simp [cubicSaddleRdOp, MonotoneEquation.saddleOperator_def, sub_eq_add_neg, add_comm]

private lemma symm_psd_cauchy_schwarz {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {A : W →L[ℝ] W} (hSym : ∀ x y : W, ⟪x, A y⟫_ℝ = ⟪A x, y⟫_ℝ)
    (hNonneg : ∀ x : W, 0 ≤ ⟪x, A x⟫_ℝ) (u v : W) :
    ⟪u, A v⟫_ℝ ^ 2 ≤ ⟪u, A u⟫_ℝ * ⟪v, A v⟫_ℝ := by
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * ⟪u, A u⟫_ℝ + 2 * t * ⟪u, A v⟫_ℝ + ⟪v, A v⟫_ℝ := by
    intro t
    have h0 := hNonneg (t • u + v)
    have hcalc : ⟪t • u + v, A (t • u + v)⟫_ℝ =
        t ^ 2 * ⟪u, A u⟫_ℝ + 2 * t * ⟪u, A v⟫_ℝ + ⟪v, A v⟫_ℝ := by
      rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right]
      have hvu : ⟪v, A u⟫_ℝ = ⟪u, A v⟫_ℝ := by rw [hSym, real_inner_comm]
      rw [hvu]
      ring
    linarith
  rcases eq_or_lt_of_le (hNonneg u) with hu0 | hu_pos
  · have hlin : ∀ t : ℝ, 0 ≤ 2 * t * ⟪u, A v⟫_ℝ + ⟪v, A v⟫_ℝ := fun t ↦ by
      have h1 := hquad t
      rw [← hu0, mul_zero, zero_add] at h1
      exact h1
    by_contra hne
    have huv0 : ⟪u, A v⟫_ℝ ≠ 0 := by
      intro h0
      rw [h0, sq, mul_zero, ← hu0, zero_mul] at hne
      exact hne le_rfl
    have h1 := hlin (-(⟪v, A v⟫_ℝ + 1) / (2 * ⟪u, A v⟫_ℝ))
    have hcancel : 2 * (-(⟪v, A v⟫_ℝ + 1) / (2 * ⟪u, A v⟫_ℝ)) * ⟪u, A v⟫_ℝ =
        -(⟪v, A v⟫_ℝ + 1) := by
      field_simp [huv0]
    linarith
  · have h1 := hquad (-(⟪u, A v⟫_ℝ / ⟪u, A u⟫_ℝ))
    have hmul := mul_le_mul_of_nonneg_left h1 hu_pos.le
    have hid : ⟪u, A u⟫_ℝ * ((-(⟪u, A v⟫_ℝ / ⟪u, A u⟫_ℝ)) ^ 2 * ⟪u, A u⟫_ℝ +
        2 * (-(⟪u, A v⟫_ℝ / ⟪u, A u⟫_ℝ)) * ⟪u, A v⟫_ℝ + ⟪v, A v⟫_ℝ) =
        ⟪u, A u⟫_ℝ * ⟪v, A v⟫_ℝ - ⟪u, A v⟫_ℝ ^ 2 := by
      field_simp [hu_pos.ne']
      ring
    linarith

private lemma symm_psd_triangle {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {A : W →L[ℝ] W} (hSym : ∀ x y : W, ⟪x, A y⟫_ℝ = ⟪A x, y⟫_ℝ)
    (hNonneg : ∀ x : W, 0 ≤ ⟪x, A x⟫_ℝ) (u v : W) :
    Real.sqrt ⟪u + v, A (u + v)⟫_ℝ ≤ Real.sqrt ⟪u, A u⟫_ℝ + Real.sqrt ⟪v, A v⟫_ℝ := by
  have hcs := symm_psd_cauchy_schwarz hSym hNonneg u v
  have hprod : ⟪u, A v⟫_ℝ ≤ Real.sqrt ⟪u, A u⟫_ℝ * Real.sqrt ⟪v, A v⟫_ℝ := by
    have hsq : ⟪u, A v⟫_ℝ ^ 2 ≤ (Real.sqrt ⟪u, A u⟫_ℝ * Real.sqrt ⟪v, A v⟫_ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (hNonneg u), Real.sq_sqrt (hNonneg v)]
      exact hcs
    rcases le_total ⟪u, A v⟫_ℝ 0 with hneg | hpos
    · exact hneg.trans (by positivity)
    · exact (sq_le_sq₀ hpos (by positivity)).mp hsq
  have hsq : ⟪u + v, A (u + v)⟫_ℝ ≤ (Real.sqrt ⟪u, A u⟫_ℝ + Real.sqrt ⟪v, A v⟫_ℝ) ^ 2 := by
    have hexp : ⟪u + v, A (u + v)⟫_ℝ = ⟪u, A u⟫_ℝ + 2 * ⟪u, A v⟫_ℝ + ⟪v, A v⟫_ℝ := by
      rw [map_add, inner_add_left, inner_add_right, inner_add_right]
      have hvu : ⟪v, A u⟫_ℝ = ⟪u, A v⟫_ℝ := by rw [hSym, real_inner_comm]
      linarith
    rw [hexp, add_sq, Real.sq_sqrt (hNonneg u), Real.sq_sqrt (hNonneg v)]
    linarith
  exact (Real.sqrt_le_iff).mpr ⟨by positivity, hsq⟩

private lemma symm_psd_cube_first_order {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {A : W →L[ℝ] W} (hSym : ∀ x y : W, ⟪x, A y⟫_ℝ = ⟪A x, y⟫_ℝ)
    (hNonneg : ∀ x : W, 0 ≤ ⟪x, A x⟫_ℝ) (u u' : W) :
    (1 / 3 : ℝ) * Real.sqrt ⟪u, A u⟫_ℝ ^ 3 + ⟪Real.sqrt ⟪u, A u⟫_ℝ • A u, u' - u⟫_ℝ ≤
      (1 / 3 : ℝ) * Real.sqrt ⟪u', A u'⟫_ℝ ^ 3 := by
  set a : ℝ := Real.sqrt ⟪u, A u⟫_ℝ
  set b : ℝ := Real.sqrt ⟪u', A u'⟫_ℝ
  have ha_nn : 0 ≤ a := Real.sqrt_nonneg _
  have hb_nn : 0 ≤ b := Real.sqrt_nonneg _
  have ha2 : ⟪u, A u⟫_ℝ = a ^ 2 := (Real.sq_sqrt (hNonneg u)).symm
  have hcs := symm_psd_cauchy_schwarz hSym hNonneg u u'
  have huv : ⟪u, A u'⟫_ℝ ≤ a * b := by
    rcases le_total ⟪u, A u'⟫_ℝ 0 with hle | hge
    · exact hle.trans (mul_nonneg ha_nn hb_nn)
    · have hsq : ⟪u, A u'⟫_ℝ ^ 2 ≤ (a * b) ^ 2 := by
        rw [mul_pow]
        dsimp only [a, b]
        rw [Real.sq_sqrt (hNonneg u), Real.sq_sqrt (hNonneg u')]
        exact hcs
      exact (sq_le_sq₀ hge (mul_nonneg ha_nn hb_nn)).mp hsq
  have hinner : ⟪a • A u, u' - u⟫_ℝ = a * ⟪u, A u'⟫_ℝ - a ^ 3 := by
    rw [inner_sub_right, real_inner_smul_left, real_inner_smul_left, ← hSym u u', ← hSym u u, ha2]
    ring
  have hprod : a * ⟪u, A u'⟫_ℝ ≤ a ^ 2 * b := by
    nlinarith [mul_le_mul_of_nonneg_left huv ha_nn]
  have hsos : 0 ≤ (1 / 3 : ℝ) * (b - a) ^ 2 * (b + 2 * a) := by positivity
  linarith [show (1 / 3 : ℝ) * b ^ 3 - (-(2 / 3 : ℝ) * a ^ 3 + a ^ 2 * b) =
    (1 / 3 : ℝ) * (b - a) ^ 2 * (b + 2 * a) by ring]

private lemma symm_psd_cube_convexOn {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {A : W →L[ℝ] W} (hSym : ∀ x y : W, ⟪x, A y⟫_ℝ = ⟪A x, y⟫_ℝ)
    (hNonneg : ∀ x : W, 0 ≤ ⟪x, A x⟫_ℝ) :
    ConvexOn ℝ univ (fun w : W ↦ (1 / 3 : ℝ) * Real.sqrt ⟪w, A w⟫_ℝ ^ 3) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have htri : Real.sqrt ⟪a • x + b • y, A (a • x + b • y)⟫_ℝ ≤
      a * Real.sqrt ⟪x, A x⟫_ℝ + b * Real.sqrt ⟪y, A y⟫_ℝ := by
    have h1 := symm_psd_triangle hSym hNonneg (a • x) (b • y)
    have ha_eq : Real.sqrt ⟪a • x, A (a • x)⟫_ℝ = a * Real.sqrt ⟪x, A x⟫_ℝ := by
      rw [map_smul, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← sq,
        Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]
    have hb_eq : Real.sqrt ⟪b • y, A (b • y)⟫_ℝ = b * Real.sqrt ⟪y, A y⟫_ℝ := by
      rw [map_smul, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← sq,
        Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq hb]
    rwa [ha_eq, hb_eq] at h1
  set r := Real.sqrt ⟪x, A x⟫_ℝ
  set s := Real.sqrt ⟪y, A y⟫_ℝ
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hpow3 : Real.sqrt ⟪a • x + b • y, A (a • x + b • y)⟫_ℝ ^ 3 ≤ (a * r + b * s) ^ 3 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) htri 3
  have hconv3 : (a * r + b * s) ^ 3 ≤ a * r ^ 3 + b * s ^ 3 := by
    have hb_eq : b = 1 - a := by linarith
    have hsos : 0 ≤ a * b * (r - s) ^ 2 * ((1 + a) * r + (1 + b) * s) := by positivity
    nlinarith [show a * r ^ 3 + b * s ^ 3 - (a * r + b * s) ^ 3 =
      a * b * (r - s) ^ 2 * ((1 + a) * r + (1 + b) * s) by rw [hb_eq]; ring]
  simp only [smul_eq_mul]
  linarith

/-- **Appendix F (Convexity in `w₁`)**: for symmetric positive-definite `A` and fixed `w₂`,
`w₁ ↦ cubicSaddleRdObj A B C w₁ w₂` is convex everywhere on `U`. -/
theorem convexOn_cubicSaddleRdObj {A : U →L[ℝ] U} {B : V →L[ℝ] U} {C : V →L[ℝ] V}
    (hSymA : ∀ x y : U, ⟪x, A y⟫_ℝ = ⟪A x, y⟫_ℝ) (hPosA : ∀ x : U, x ≠ 0 → 0 < ⟪x, A x⟫_ℝ)
    (w₂ : V) :
    ConvexOn ℝ univ (fun w₁ : U ↦ cubicSaddleRdObj A B C w₁ w₂) := by
  have hNonnegA : ∀ x : U, 0 ≤ ⟪x, A x⟫_ℝ := fun x ↦ by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · exact (hPosA x hx).le
  have h1 := symm_psd_cube_convexOn hSymA hNonnegA
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hc := h1.2 (mem_univ x) (mem_univ y) ha hb hab
  have hlin : ⟪a • x + b • y, B w₂⟫_ℝ = a * ⟪x, B w₂⟫_ℝ + b * ⟪y, B w₂⟫_ℝ := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hconst : (a + b) * ((1 / 3 : ℝ) * Real.sqrt ⟪w₂, C w₂⟫_ℝ ^ 3) =
      (1 / 3 : ℝ) * Real.sqrt ⟪w₂, C w₂⟫_ℝ ^ 3 := by rw [hab, one_mul]
  simp only [cubicSaddleRdObj_def, smul_eq_mul] at hc ⊢
  linarith [hc, hlin, hconst]

/-- **Appendix F (Concavity in `w₂`)**: for symmetric positive-definite `C` and fixed `w₁`,
`w₂ ↦ cubicSaddleRdObj A B C w₁ w₂` is concave everywhere on `V`. -/
theorem concaveOn_cubicSaddleRdObj {A : U →L[ℝ] U} {B : V →L[ℝ] U} {C : V →L[ℝ] V}
    (hSymC : ∀ x y : V, ⟪x, C y⟫_ℝ = ⟪C x, y⟫_ℝ) (hPosC : ∀ x : V, x ≠ 0 → 0 < ⟪x, C x⟫_ℝ)
    (w₁ : U) :
    ConcaveOn ℝ univ (fun w₂ : V ↦ cubicSaddleRdObj A B C w₁ w₂) := by
  have hNonnegC : ∀ x : V, 0 ≤ ⟪x, C x⟫_ℝ := fun x ↦ by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · exact (hPosC x hx).le
  have h1 := symm_psd_cube_convexOn hSymC hNonnegC
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hc := h1.2 (mem_univ x) (mem_univ y) ha hb hab
  have hlin : ⟪w₁, B (a • x + b • y)⟫_ℝ = a * ⟪w₁, B x⟫_ℝ + b * ⟪w₁, B y⟫_ℝ := by
    rw [map_add, map_smul, map_smul, inner_add_right, real_inner_smul_right,
      real_inner_smul_right]
  have hconst : (a + b) * ((1 / 3 : ℝ) * Real.sqrt ⟪w₁, A w₁⟫_ℝ ^ 3) =
      (1 / 3 : ℝ) * Real.sqrt ⟪w₁, A w₁⟫_ℝ ^ 3 := by rw [hab, one_mul]
  simp only [cubicSaddleRdObj_def, smul_eq_mul] at hc ⊢
  linarith [hc, hlin, hconst]

/-- **Appendix F (Monotonicity of `F`)**: `cubicSaddleRdOp A B C` is a monotone operator on
`WithLp 2 (U × V)` whenever `A` and `C` are symmetric positive-definite. -/
theorem isMonotoneOperator_cubicSaddleRdOp [CompleteSpace U] [CompleteSpace V]
    {A : U →L[ℝ] U} {B : V →L[ℝ] U} {C : V →L[ℝ] V}
    (hSymA : ∀ x y : U, ⟪x, A y⟫_ℝ = ⟪A x, y⟫_ℝ) (hPosA : ∀ x : U, x ≠ 0 → 0 < ⟪x, A x⟫_ℝ)
    (hSymC : ∀ x y : V, ⟪x, C y⟫_ℝ = ⟪C x, y⟫_ℝ) (hPosC : ∀ x : V, x ≠ 0 → 0 < ⟪x, C x⟫_ℝ) :
    IsMonotoneOperator (cubicSaddleRdOp A B C) := by
  have hNonnegA : ∀ x : U, 0 ≤ ⟪x, A x⟫_ℝ := fun x ↦ by
    rcases eq_or_ne x 0 with rfl | hx <;> [simp; exact (hPosA x hx).le]
  have hNonnegC : ∀ x : V, 0 ≤ ⟪x, C x⟫_ℝ := fun x ↦ by
    rcases eq_or_ne x 0 with rfl | hx <;> [simp; exact (hPosC x hx).le]
  refine MonotoneEquation.isMonotoneOperator_saddleOperator
    (L := cubicSaddleRdObj A B C) ?_ ?_
  · intro u u' v
    have hcube := symm_psd_cube_first_order hSymA hNonnegA u u'
    have hlin : ⟪B v, u' - u⟫_ℝ = ⟪u', B v⟫_ℝ - ⟪u, B v⟫_ℝ := by
      rw [inner_sub_right, real_inner_comm (B v) u', real_inner_comm (B v) u]
    simp only [cubicSaddleRdObj_def]
    rw [inner_add_left, hlin]
    linarith
  · intro u v v'
    have hcube := symm_psd_cube_first_order hSymC hNonnegC v v'
    have hlin : ⟪B.adjoint u, v' - v⟫_ℝ = ⟪u, B v'⟫_ℝ - ⟪u, B v⟫_ℝ := by
      rw [inner_sub_right, B.adjoint_inner_left, B.adjoint_inner_left]
    simp only [cubicSaddleRdObj_def]
    rw [inner_sub_left, hlin]
    linarith

/-- **Appendix F (Unique equilibrium at `(0, 0)`)**: for symmetric positive-definite `A` and `C`,
`cubicSaddleRdOp A B C z = 0 ↔ z = 0`. -/
theorem cubicSaddleRdOp_eq_zero_iff [CompleteSpace U] [CompleteSpace V]
    {A : U →L[ℝ] U} {B : V →L[ℝ] U} {C : V →L[ℝ] V}
    (hPosA : ∀ x : U, x ≠ 0 → 0 < ⟪x, A x⟫_ℝ) (hPosC : ∀ x : V, x ≠ 0 → 0 < ⟪x, C x⟫_ℝ)
    (z : WithLp 2 (U × V)) :
    cubicSaddleRdOp A B C z = 0 ↔ z = 0 := by
  constructor
  · intro hz
    have hfst : Real.sqrt ⟪z.fst, A z.fst⟫_ℝ • A z.fst + B z.snd = 0 := by
      have h := congrArg WithLp.fst hz
      rwa [cubicSaddleRdOp_def] at h
    have hsnd : Real.sqrt ⟪z.snd, C z.snd⟫_ℝ • C z.snd - B.adjoint z.fst = 0 := by
      have h := congrArg WithLp.snd hz
      rwa [cubicSaddleRdOp_def] at h
    have h1 : Real.sqrt ⟪z.fst, A z.fst⟫_ℝ * ⟪z.fst, A z.fst⟫_ℝ + ⟪z.fst, B z.snd⟫_ℝ = 0 := by
      have h := congrArg (fun t : U ↦ ⟪z.fst, t⟫_ℝ) hfst
      simpa [inner_add_right, real_inner_smul_right] using h
    have h2 : Real.sqrt ⟪z.snd, C z.snd⟫_ℝ * ⟪z.snd, C z.snd⟫_ℝ - ⟪z.fst, B z.snd⟫_ℝ = 0 := by
      have h := congrArg (fun t : V ↦ ⟪z.snd, t⟫_ℝ) hsnd
      simpa [inner_sub_right, real_inner_smul_right, B.adjoint_inner_right, real_inner_comm]
        using h
    have hNonnegA : 0 ≤ ⟪z.fst, A z.fst⟫_ℝ := by
      rcases eq_or_ne z.fst 0 with h0 | hne <;> [simp [h0]; exact (hPosA _ hne).le]
    have hNonnegC : 0 ≤ ⟪z.snd, C z.snd⟫_ℝ := by
      rcases eq_or_ne z.snd 0 with h0 | hne <;> [simp [h0]; exact (hPosC _ hne).le]
    have hcube_sum : Real.sqrt ⟪z.fst, A z.fst⟫_ℝ ^ 3 + Real.sqrt ⟪z.snd, C z.snd⟫_ℝ ^ 3 = 0 := by
      rw [show Real.sqrt ⟪z.fst, A z.fst⟫_ℝ ^ 3 =
          Real.sqrt ⟪z.fst, A z.fst⟫_ℝ * ⟪z.fst, A z.fst⟫_ℝ by
        rw [pow_succ, Real.sq_sqrt hNonnegA, mul_comm]]
      rw [show Real.sqrt ⟪z.snd, C z.snd⟫_ℝ ^ 3 =
          Real.sqrt ⟪z.snd, C z.snd⟫_ℝ * ⟪z.snd, C z.snd⟫_ℝ by
        rw [pow_succ, Real.sq_sqrt hNonnegC, mul_comm]]
      linarith
    have ha0 : Real.sqrt ⟪z.fst, A z.fst⟫_ℝ = 0 := by
      by_contra hne
      have hpos : 0 < Real.sqrt ⟪z.fst, A z.fst⟫_ℝ :=
        lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hne)
      have hp1 : 0 < Real.sqrt ⟪z.fst, A z.fst⟫_ℝ ^ 3 := pow_pos hpos 3
      have hp2 : 0 ≤ Real.sqrt ⟪z.snd, C z.snd⟫_ℝ ^ 3 := by positivity
      linarith
    have hc0 : Real.sqrt ⟪z.snd, C z.snd⟫_ℝ = 0 := by
      by_contra hne
      have hpos : 0 < Real.sqrt ⟪z.snd, C z.snd⟫_ℝ :=
        lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hne)
      have hp1 : 0 ≤ Real.sqrt ⟪z.fst, A z.fst⟫_ℝ ^ 3 := by positivity
      have hp2 : 0 < Real.sqrt ⟪z.snd, C z.snd⟫_ℝ ^ 3 := pow_pos hpos 3
      linarith
    have hw₁0 : z.fst = 0 := by
      by_contra hne
      have hpos := hPosA z.fst hne
      have hsq0 : ⟪z.fst, A z.fst⟫_ℝ = 0 := by
        rw [← Real.sq_sqrt hNonnegA, ha0, zero_pow two_ne_zero]
      linarith
    have hw₂0 : z.snd = 0 := by
      by_contra hne
      have hpos := hPosC z.snd hne
      have hsq0 : ⟪z.snd, C z.snd⟫_ℝ = 0 := by
        rw [← Real.sq_sqrt hNonnegC, hc0, zero_pow two_ne_zero]
      linarith
    apply WithLp.ofLp_injective 2
    ext <;> simp [hw₁0, hw₂0]
  · rintro rfl
    apply WithLp.ofLp_injective 2
    simp [cubicSaddleRdOp_def]

end CubicSaddleRd

/-! ### Section 5: GlobalForsaken Saddle-Point Problem `\eqref{eq:globalforsaken}` -/

section GlobalForsaken

/-- Regularizer `ψ(w) = 2 w^6 / 21 - w^4 / 3 + w^2 / 3` of `\eqref{eq:globalforsaken}`. -/
noncomputable def globalForsakenPsi (w : ℝ) : ℝ :=
  2 * w ^ 6 / 21 - w ^ 4 / 3 + w ^ 2 / 3

/-- Derivative `ψ'(w) = 4 w^5 / 7 - 4 w^3 / 3 + 2 w / 3`. -/
noncomputable def globalForsakenGradPsi (w : ℝ) : ℝ :=
  4 * w ^ 5 / 7 - 4 * w ^ 3 / 3 + 2 * w / 3

/-- GlobalForsaken min-max objective `L(w₁, w₂) = w₁ w₂ + ψ(w₁) - ψ(w₂)`
(`\eqref{eq:globalforsaken}`). -/
noncomputable def globalForsakenObj (w₁ w₂ : ℝ) : ℝ :=
  w₁ * w₂ + globalForsakenPsi w₁ - globalForsakenPsi w₂

/-- Primal-dual saddle operator `F(w₁, w₂) = (w₂ + ψ'(w₁), -w₁ + ψ'(w₂))` on
`EuclideanSpace ℝ (Fin 2)` for `\eqref{eq:globalforsaken}`. -/
noncomputable def globalForsakenOp (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x.ofLp 1 + globalForsakenGradPsi (x.ofLp 0),
    -(x.ofLp 0) + globalForsakenGradPsi (x.ofLp 1)]

theorem hasDerivAt_globalForsakenPsi (w : ℝ) :
    HasDerivAt globalForsakenPsi (globalForsakenGradPsi w) w := by
  have h6 : HasDerivAt (fun t : ℝ ↦ 2 * t ^ 6 / 21) (4 * w ^ 5 / 7) w := by
    have h := ((hasDerivAt_pow 6 w).const_mul (2 : ℝ)).div_const (21 : ℝ)
    convert h using 1
    ring
  have h4 : HasDerivAt (fun t : ℝ ↦ t ^ 4 / 3) (4 * w ^ 3 / 3) w := by
    have h := (hasDerivAt_pow 4 w).div_const (3 : ℝ)
    convert h using 1
  have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 3) (2 * w / 3) w := by
    have h := (hasDerivAt_pow 2 w).div_const (3 : ℝ)
    convert h using 1
    ring
  exact (h6.sub h4).add h2

theorem globalForsakenPsi_nonneg (w : ℝ) : 0 ≤ globalForsakenPsi w := by
  have hsos : globalForsakenPsi w = w ^ 2 * ((2 / 21 : ℝ) * (w ^ 2 - 7 / 4) ^ 2 + 1 / 24) := by
    rw [globalForsakenPsi]; ring
  rw [hsos]
  positivity

/-- `(0, 0)` is a global Nash equilibrium of `\eqref{eq:globalforsaken}`:
`L(0, w₂) ≤ L(0, 0) ≤ L(w₁, 0)` for all `w₁, w₂ : ℝ`. -/
theorem globalForsaken_isGlobalNash (w₁ w₂ : ℝ) :
    globalForsakenObj 0 w₂ ≤ globalForsakenObj 0 0 ∧
      globalForsakenObj 0 0 ≤ globalForsakenObj w₁ 0 := by
  have h00 : globalForsakenObj 0 0 = 0 := by simp [globalForsakenObj, globalForsakenPsi]
  have h1 : globalForsakenObj 0 w₂ = -globalForsakenPsi w₂ := by
    simp [globalForsakenObj, globalForsakenPsi]
  have h2 : globalForsakenObj w₁ 0 = globalForsakenPsi w₁ := by
    simp [globalForsakenObj, globalForsakenPsi]
  rw [h00, h1, h2]
  exact ⟨neg_nonpos.mpr (globalForsakenPsi_nonneg w₂), globalForsakenPsi_nonneg w₁⟩

@[simp]
theorem globalForsakenOp_zero : globalForsakenOp 0 = 0 := by
  ext i
  fin_cases i <;> simp [globalForsakenOp, globalForsakenGradPsi]

/-- `globalForsakenOp` is genuinely non-monotone (witnessed by `(1, 0)` and `(9 / 10, 0)`). -/
theorem not_isMonotoneOperator_globalForsakenOp : ¬ IsMonotoneOperator globalForsakenOp := by
  intro hmono
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![9 / 10, 0]
  have hxy := hmono x y
  rw [EuclideanSpace.inner_eq_star_dotProduct] at hxy
  simp only [dotProduct, star_trivial, Fin.sum_univ_two, PiLp.sub_apply, globalForsakenOp,
    globalForsakenGradPsi, x, y, Matrix.cons_val_zero, Matrix.cons_val_one] at hxy
  norm_num at hxy

end GlobalForsaken

end Papers.arxiv_2510_22421
