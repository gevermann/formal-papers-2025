/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qing Liu, Juan J. Manfredi, Xiaodan Zhou,
   "Superposition Property in Disjoint Variables for the Infinity Laplace Equation",
   arXiv:2508.17106, https://arxiv.org/abs/2508.17106. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2508_17106.CommonVariables
public import Papers.arxiv_2508_17106.Defs
public import Papers.arxiv_2508_17106.Operators

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Example (c): One-Dimensional Inverse Curvature Operator

Formalization of Example (c) (`2509010Revision.tex`, lines 622--638) of Qing Liu, Juan J. Manfredi,
and Xiaodan Zhou, *Superposition Property in Disjoint Variables for the Infinity Laplace Equation*
(`arXiv:2508.17106v2`):

1. Scalar operator `invCurvatureOp ξ X = (1 + ξ²)² / X`, its normal-velocity/inverse-curvature
   derivation from `u_t / (1 + u_x²)^{1/2} = -(u_{xx} / (1 + u_x²)^{3/2})⁻¹`
   (`invCurvatureOp_eq_neg_of_normalVelocity_eq_iff`, `invCurvatureOp_eq_neg_of_normalVelocity_eq`,
   `invCurvatureOp_deriv_eq_neg_of_normalVelocity_eq_iff`,
   `invCurvatureOp_deriv_eq_neg_of_normalVelocity_eq`, `invCurvatureOp_normalVelocity_witness`),
   its exact first/second partial derivatives and 2×2 Hessian `invCurvatureHessian ξ X`
   (`det = 8 (1 + ξ²)³ / X⁴ > 0`, positive definiteness), and convexity on `ℝ × (0, ∞)`
   (`convexOn_invCurvatureOp`, `invCurvatureOp_midpoint_le`).
2. 1D Euclidean-space operator `invCurvatureOp1D` on the open convex domain
   `invCurvatureDomain1D`, with degenerate ellipticity (`isEllipticOpOn_invCurvatureOp1D`),
   midpoint convexity, classical $C^2$ consistency
   (`isDomainViscositySubsolutionOn_invCurvatureOp1D_of_contDiffOn`), and both classical $C^2$
   and full $USC$ domain-restricted viscosity midpoint closure
   (`contDiffOn_midpoint_subsolution_invCurvatureOp1D`,
   `isDomainViscositySubsolutionOn_midpoint_invCurvatureOp1D`).
3. Joint non-vacuity witnesses: classical $C^2$ (`invCurvatureOp1D_midpoint_subsolution_witness`)
   and genuinely non-$C^2$ $C^{1,1}$ piecewise-quadratic $USC$
   (`invCurvatureOp1D_nonC2_usc_witness`).
4. Negative sharpness theorems (`section NegativeSharpness`): failure of subadditivity, failure
   of convexity on `{X ≠ 0}`, failure of global ellipticity, failure of sum closure for
   subsolutions, and non-existence of $C^2$ domain-admissible subsolutions for `c ≤ 0`.

## Source correspondence

* `2509010Revision.tex`:
  - Example (c) (lines 622--638): `invCurvatureOp`, `invCurvatureHessian`,
    `det_invCurvatureHessian`, `posDef_invCurvatureHessian`, `convexOn_invCurvatureOp`,
    `invCurvatureDomain1D`, `invCurvatureOp1D`,
    `isDomainViscositySubsolutionOn_midpoint_invCurvatureOp1D`.
  - Normal-velocity / curvature derivation (lines 633--637):
    `invCurvatureOp_eq_neg_of_normalVelocity_eq_iff`, `invCurvatureOp_eq_neg_of_normalVelocity_eq`,
    `invCurvatureOp_deriv_eq_neg_of_normalVelocity_eq_iff`,
    `invCurvatureOp_deriv_eq_neg_of_normalVelocity_eq`, `invCurvatureOp_normalVelocity_witness`.

## Formalization Notes

See `Papers/arxiv_2508_17106/Errata.lean` for the Example (c) Hessian display diagonal swap at
lines 628--631 of `2509010Revision.tex`.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_17106

open Filter InnerProductSpace Matrix Metric Set Topology
open scoped Gradient MatrixOrder RealInnerProductSpace

/-! ### Section 1: Example (c) — 1D Inverse Curvature Operator -/

section ExampleC

/-- **Example (c)** (scalar form): `invCurvatureOp ξ X = (1 + ξ²)² / X` (`X > 0`). -/
def invCurvatureOp (ξ X : ℝ) : ℝ := (1 + ξ ^ 2) ^ 2 / X

/-- Definitional unfolding of `invCurvatureOp`. -/
theorem invCurvatureOp_def (ξ X : ℝ) :
    invCurvatureOp ξ X = (1 + ξ ^ 2) ^ 2 / X := by rw [invCurvatureOp]

@[simp, grind =]
theorem invCurvatureOp_apply (ξ X : ℝ) :
    invCurvatureOp ξ X = (1 + ξ ^ 2) ^ 2 / X := by rw [invCurvatureOp_def]

/-- First partial derivative of `invCurvatureOp` with respect to `ξ`. -/
theorem hasDerivAt_invCurvatureOp_fst (ξ X : ℝ) :
    HasDerivAt (fun t ↦ invCurvatureOp t X) (4 * ξ * (1 + ξ ^ 2) / X) ξ := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * ξ) ξ :=
    ((hasDerivAt_pow 2 ξ).const_add (1 : ℝ)).congr_deriv (by norm_num)
  have h2 : HasDerivAt (fun t : ℝ ↦ (1 + t ^ 2) ^ 2) (4 * ξ * (1 + ξ ^ 2)) ξ :=
    (h1.pow 2).congr_deriv (by ring)
  exact (h2.div_const X).congr_deriv (by ring)

/-- First partial derivative of `invCurvatureOp` with respect to `X ≠ 0`. -/
theorem hasDerivAt_invCurvatureOp_snd (ξ : ℝ) {X : ℝ} (hX : X ≠ 0) :
    HasDerivAt (fun s ↦ invCurvatureOp ξ s) (-(1 + ξ ^ 2) ^ 2 / X ^ 2) X := by
  simpa only [invCurvatureOp_apply, div_eq_mul_inv] using
    ((hasDerivAt_inv hX).const_mul ((1 + ξ ^ 2) ^ 2)).congr_deriv (by ring)

/-- Second partial derivative of `invCurvatureOp` with respect to `ξ`. -/
theorem iteratedDeriv_two_invCurvatureOp_fst (ξ X : ℝ) :
    iteratedDeriv 2 (fun t ↦ invCurvatureOp t X) ξ = (4 + 12 * ξ ^ 2) / X := by
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    show deriv (fun t ↦ invCurvatureOp t X) = fun t ↦ (4 * t + 4 * t ^ 3) / X from
      funext fun t ↦ by rw [(hasDerivAt_invCurvatureOp_fst t X).deriv]; ring]
  have h1 : HasDerivAt (fun t : ℝ ↦ 4 * t + 4 * t ^ 3) (4 + 12 * ξ ^ 2) ξ :=
    (((hasDerivAt_id ξ).const_mul 4).add ((hasDerivAt_pow 3 ξ).const_mul 4)).congr_deriv
      (by dsimp; ring)
  exact (h1.div_const X).deriv

/-- Mixed partial derivative `∂_X ∂_ξ invCurvatureOp`. -/
theorem deriv_snd_deriv_fst_invCurvatureOp (ξ : ℝ) {X : ℝ} (hX : X ≠ 0) :
    deriv (fun s ↦ deriv (fun t ↦ invCurvatureOp t s) ξ) X = -4 * ξ * (1 + ξ ^ 2) / X ^ 2 := by
  rw [show (fun s ↦ deriv (fun t ↦ invCurvatureOp t s) ξ) =
      fun s ↦ 4 * ξ * (1 + ξ ^ 2) * s⁻¹ from
        funext fun s ↦ by rw [(hasDerivAt_invCurvatureOp_fst ξ s).deriv, div_eq_mul_inv]]
  exact (((hasDerivAt_inv hX).const_mul (4 * ξ * (1 + ξ ^ 2))).congr_deriv (by ring)).deriv

/-- Mixed partial derivative `∂_ξ ∂_X invCurvatureOp`. -/
theorem deriv_fst_deriv_snd_invCurvatureOp (ξ : ℝ) {X : ℝ} (hX : X ≠ 0) :
    deriv (fun t ↦ deriv (fun s ↦ invCurvatureOp t s) X) ξ = -4 * ξ * (1 + ξ ^ 2) / X ^ 2 := by
  rw [show (fun t ↦ deriv (fun s ↦ invCurvatureOp t s) X) = fun t ↦ -(1 + t ^ 2) ^ 2 / X ^ 2 from
    funext fun t ↦ (hasDerivAt_invCurvatureOp_snd t hX).deriv]
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * ξ) ξ :=
    ((hasDerivAt_pow 2 ξ).const_add (1 : ℝ)).congr_deriv (by norm_num)
  exact (((h1.pow 2).neg.div_const (X ^ 2)).congr_deriv (by ring)).deriv

/-- Second partial derivative of `invCurvatureOp` with respect to `X ≠ 0`. -/
theorem iteratedDeriv_two_invCurvatureOp_snd (ξ : ℝ) {X : ℝ} (hX : X ≠ 0) :
    iteratedDeriv 2 (fun s ↦ invCurvatureOp ξ s) X = 2 * (1 + ξ ^ 2) ^ 2 / X ^ 3 := by
  have hev : deriv (fun s ↦ invCurvatureOp ξ s) =ᶠ[𝓝 X] fun s ↦ -(1 + ξ ^ 2) ^ 2 * (s ^ 2)⁻¹ :=
    Filter.Eventually.mono (isOpen_ne.mem_nhds hX) fun s hs ↦ by
      rw [(hasDerivAt_invCurvatureOp_snd ξ hs).deriv, div_eq_mul_inv]
  rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq]
  have hinv := (hasDerivAt_pow 2 X).inv (pow_ne_zero 2 hX)
  exact ((hinv.const_mul (-(1 + ξ ^ 2) ^ 2)).congr_deriv (by field_simp [hX]; ring)).deriv

/-- True `2 × 2` Hessian matrix `∇² invCurvatureOp (ξ, X)` of `(ξ, X) ↦ (1 + ξ²)² / X`. -/
def invCurvatureHessian (ξ X : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(4 + 12 * ξ ^ 2) / X, -4 * ξ * (1 + ξ ^ 2) / X ^ 2;
     -4 * ξ * (1 + ξ ^ 2) / X ^ 2, 2 * (1 + ξ ^ 2) ^ 2 / X ^ 3]

/-- Definitional unfolding of `invCurvatureHessian`. -/
theorem invCurvatureHessian_def (ξ X : ℝ) :
    invCurvatureHessian ξ X =
      !![(4 + 12 * ξ ^ 2) / X, -4 * ξ * (1 + ξ ^ 2) / X ^ 2;
         -4 * ξ * (1 + ξ ^ 2) / X ^ 2, 2 * (1 + ξ ^ 2) ^ 2 / X ^ 3] := by rw [invCurvatureHessian]

@[simp, grind =]
theorem invCurvatureHessian_apply (ξ X : ℝ) (i j : Fin 2) :
    invCurvatureHessian ξ X i j =
      !![(4 + 12 * ξ ^ 2) / X, -4 * ξ * (1 + ξ ^ 2) / X ^ 2;
         -4 * ξ * (1 + ξ ^ 2) / X ^ 2, 2 * (1 + ξ ^ 2) ^ 2 / X ^ 3] i j := by
  rw [invCurvatureHessian_def]

/-- `invCurvatureHessian ξ X` is symmetric. -/
theorem invCurvatureHessian_isSymm (ξ X : ℝ) : (invCurvatureHessian ξ X).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [invCurvatureHessian_apply]

/-- The quadratic form of `invCurvatureHessian ξ X` equals the exact second Fréchet derivative of
`(ξ, X) ↦ invCurvatureOp ξ X` whenever `X ≠ 0`. -/
theorem fderiv_fderiv_invCurvatureOp_eq (ξ : ℝ) {X : ℝ} (hX : X ≠ 0) (u v : ℝ × ℝ) :
    fderiv ℝ (fderiv ℝ (fun p : ℝ × ℝ ↦ invCurvatureOp p.1 p.2)) (ξ, X) u v =
      ![u.1, u.2] ⬝ᵥ (invCurvatureHessian ξ X *ᵥ ![v.1, v.2]) := by
  let fstC := ContinuousLinearMap.fst ℝ ℝ ℝ; let sndC := ContinuousLinearMap.snd ℝ ℝ ℝ
  let c₁ : ℝ × ℝ → ℝ := fun p ↦ (4 * p.1 + 4 * p.1 ^ 3) * p.2⁻¹
  let c₂ : ℝ × ℝ → ℝ := fun p ↦ -((1 + p.1 ^ 2) ^ 2) * (p.2 ^ 2)⁻¹
  let L : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ := fun p ↦ c₁ p • fstC + c₂ p • sndC
  have hL_ev : fderiv ℝ (fun p : ℝ × ℝ ↦ invCurvatureOp p.1 p.2) =ᶠ[𝓝 (ξ, X)] L := by
    filter_upwards [(isOpen_ne.preimage continuous_snd).mem_nhds hX] with p hp
    have hnum := (((fstC.hasFDerivAt (x := p)).pow 2).const_add (1 : ℝ)).pow 2
    have hinv := (hasDerivAt_inv hp).comp_hasFDerivAt p (sndC.hasFDerivAt (x := p))
    have hmul := hnum.mul hinv
    rw [show ((fun x ↦ (1 + fstC x ^ 2) ^ 2) * (fun y ↦ y⁻¹) ∘ Prod.snd) =
        fun q : ℝ × ℝ ↦ invCurvatureOp q.1 q.2 from by
      ext q; simp [invCurvatureOp_apply, fstC, div_eq_mul_inv]] at hmul
    refine (hmul.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)).fderiv
    simp [L, c₁, c₂, fstC, sndC]; ring
  have hc₁ := (((fstC.hasFDerivAt (x := (ξ, X))).const_mul 4).add
    (((fstC.hasFDerivAt (x := (ξ, X))).pow 3).const_mul 4)).mul
    ((hasDerivAt_inv hX).comp_hasFDerivAt (ξ, X) (sndC.hasFDerivAt (x := (ξ, X))))
  have hc₂ := ((((fstC.hasFDerivAt (x := (ξ, X))).pow 2).const_add (1 : ℝ)).pow 2).neg.mul
    ((hasDerivAt_inv (pow_ne_zero 2 hX)).comp_hasFDerivAt (ξ, X)
      ((sndC.hasFDerivAt (x := (ξ, X))).pow 2))
  have hL_diff : HasFDerivAt L _ (ξ, X) := (hc₁.smul_const fstC).add (hc₂.smul_const sndC)
  rw [hL_ev.fderiv_eq, hL_diff.fderiv]
  simp only [add_apply, neg_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', fstC, sndC, Function.comp_apply,
    Pi.add_apply, Pi.neg_apply, smul_eq_mul, invCurvatureHessian_apply, dotProduct, Matrix.mulVec,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  field_simp [hX]; ring

/-- Exact determinant of `invCurvatureHessian ξ X`: `8 (1 + ξ²)³ / X⁴`. -/
theorem det_invCurvatureHessian (ξ X : ℝ) :
    (invCurvatureHessian ξ X).det = 8 * (1 + ξ ^ 2) ^ 3 / X ^ 4 := by
  rw [invCurvatureHessian_def, Matrix.det_fin_two_of]
  by_cases hX : X = 0
  · subst hX; simp
  · field_simp [hX]; ring

/-- Strict positivity of `det (invCurvatureHessian ξ X)` for `X > 0`. -/
theorem det_invCurvatureHessian_pos (ξ : ℝ) {X : ℝ} (hX : 0 < X) :
    0 < (invCurvatureHessian ξ X).det := by rw [det_invCurvatureHessian]; positivity

private lemma invCurvatureHessian_quad_eq (ξ : ℝ) {X : ℝ} (hX : X ≠ 0) (v : Fin 2 → ℝ) :
    v ⬝ᵥ (invCurvatureHessian ξ X *ᵥ v) =
      2 * ((1 + ξ ^ 2) * v 1 - 2 * ξ * X * v 0) ^ 2 / X ^ 3 +
        4 * (1 + ξ ^ 2) * (v 0) ^ 2 / X := by
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, invCurvatureHessian_apply]
  field_simp [hX]; ring

/-- `invCurvatureHessian ξ X` is positive definite for all `ξ ∈ ℝ` and `X > 0`. -/
theorem posDef_invCurvatureHessian (ξ : ℝ) {X : ℝ} (hX : 0 < X) :
    (invCurvatureHessian ξ X).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (invCurvatureHessian_isSymm ξ X)) fun v hv ↦ ?_
  rw [star_trivial, invCurvatureHessian_quad_eq ξ hX.ne' v]
  by_cases hv0 : v 0 = 0
  · have hv1 : v 1 ≠ 0 := fun h ↦ hv (funext fun i ↦ by fin_cases i <;> simp [hv0, h])
    have hterm : 0 < 2 * ((1 + ξ ^ 2) * v 1) ^ 2 / X ^ 3 := by positivity
    simpa [hv0] using hterm
  · have hterm1 : 0 ≤ 2 * ((1 + ξ ^ 2) * v 1 - 2 * ξ * X * v 0) ^ 2 / X ^ 3 := by positivity
    have hterm0 : 0 < 4 * (1 + ξ ^ 2) * (v 0) ^ 2 / X := by positivity
    linarith

/-- Convexity of `invCurvatureOp` on `ℝ × (0, ∞)`. -/
theorem convexOn_invCurvatureOp :
    ConvexOn ℝ (Set.univ ×ˢ Set.Ioi (0 : ℝ)) (fun p : ℝ × ℝ ↦ invCurvatureOp p.1 p.2) := by
  refine convexOn_iff_forall_pos.mpr
    ⟨convex_univ.prod (convex_Ioi 0), fun p hp q hq a b ha hb hab ↦ ?_⟩
  let dξ := q.1 - p.1; let dX := q.2 - p.2
  let ξt : ℝ → ℝ := fun t ↦ p.1 + t * dξ
  let Xt : ℝ → ℝ := fun t ↦ p.2 + t * dX
  let g : ℝ → ℝ := fun t ↦ invCurvatureOp (ξt t) (Xt t)
  let g₁ : ℝ → ℝ := fun t ↦
    (4 * ξt t * (1 + ξt t ^ 2) * dξ * Xt t - (1 + ξt t ^ 2) ^ 2 * dX) / Xt t ^ 2
  have hXt_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < Xt t := fun t ht ↦ by
    rw [show Xt t = (1 - t) * p.2 + t * q.2 from by dsimp only [Xt, dX]; ring]
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simpa using hp.2
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) hp.2.le) (mul_pos ht0 hq.2)
  have hξd : ∀ t, HasDerivAt ξt dξ t := fun t ↦
    (((hasDerivAt_id t).mul_const dξ).const_add p.1).congr_deriv (by ring)
  have hXd : ∀ t, HasDerivAt Xt dX t := fun t ↦
    (((hasDerivAt_id t).mul_const dX).const_add p.2).congr_deriv (by ring)
  have hξ2 : ∀ t, HasDerivAt (fun s ↦ 1 + ξt s ^ 2) (2 * ξt t * dξ) t := fun t ↦
    (((hξd t).pow 2).const_add (1 : ℝ)).congr_deriv (by ring)
  have hξ4 : ∀ t, HasDerivAt (fun s ↦ (1 + ξt s ^ 2) ^ 2) (4 * ξt t * (1 + ξt t ^ 2) * dξ) t :=
    fun t ↦ ((hξ2 t).pow 2).congr_deriv (by ring)
  have hg_deriv : ∀ t, Xt t ≠ 0 → HasDerivAt g (g₁ t) t := fun t ht ↦ (hξ4 t).div (hXd t) ht
  have hg1_deriv : ∀ t, Xt t ≠ 0 →
      HasDerivAt g₁ (![dξ, dX] ⬝ᵥ (invCurvatureHessian (ξt t) (Xt t) *ᵥ ![dξ, dX])) t :=
    fun t ht ↦ by
      have hξ3 : HasDerivAt (fun s ↦ ξt s ^ 3) (3 * ξt t ^ 2 * dξ) t :=
        ((hξd t).pow 3).congr_deriv (by ring)
      have hdiv := (((((hξd t).add hξ3).const_mul 4).mul_const dξ).mul (hXd t) |>.sub
        ((hξ4 t).mul_const dX)).div ((hXd t).pow 2) (pow_ne_zero 2 ht)
      rw [show ((fun y ↦ 4 * (ξt + fun s ↦ ξt s ^ 3) y * dξ) * Xt -
          fun y ↦ (1 + ξt y ^ 2) ^ 2 * dX) / Xt ^ 2 = g₁ from by ext s; simp [g₁]; ring] at hdiv
      refine hdiv.congr_deriv ?_
      rw [invCurvatureHessian_quad_eq (ξt t) ht ![dξ, dX],
        show ![dξ, dX] 0 = dξ from rfl, show ![dξ, dX] 1 = dX from rfl]
      dsimp only [Pi.pow_apply, Pi.add_apply, Pi.mul_apply, Pi.sub_apply]; field_simp [ht]; ring
  have hderiv_ev : ∀ t ∈ Set.Icc (0 : ℝ) 1, deriv g =ᶠ[𝓝 t] g₁ := fun t ht ↦
    (((continuous_const.add (continuous_id.mul continuous_const)).continuousAt.tendsto.eventually
      (isOpen_ne.mem_nhds (hXt_pos t ht).ne')).mono fun s hs ↦ (hg_deriv s hs).deriv)
  have hg_conv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) g := by
    refine convexOn_of_deriv2_nonneg' (convex_Icc 0 1)
      (fun t ht ↦ (hg_deriv t (hXt_pos t ht).ne').differentiableAt.differentiableWithinAt)
      (fun t ht ↦ ((hg1_deriv t (hXt_pos t ht).ne').congr_of_eventuallyEq
        (hderiv_ev t ht)).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    change 0 ≤ deriv (deriv g) t
    rw [((hg1_deriv t (hXt_pos t ht).ne').congr_of_eventuallyEq (hderiv_ev t ht)).deriv,
      invCurvatureHessian_quad_eq (ξt t) (hXt_pos t ht).ne' ![dξ, dX]]
    have hXt0 := hXt_pos t ht; positivity
  have h1 := hg_conv.2
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) ha.le hb.le hab
  have ha' : a = 1 - b := by linarith
  have hmix : a • p + b • q = (ξt b, Xt b) := by ext <;> simp [ξt, Xt, dξ, dX, ha'] <;> ring
  rw [show a • (0 : ℝ) + b • (1 : ℝ) = b by simp] at h1
  simpa only [smul_eq_mul, show g 0 = invCurvatureOp p.1 p.2 by simp [g, ξt, Xt],
    show g 1 = invCurvatureOp q.1 q.2 by simp [g, ξt, Xt, dξ, dX],
    show g b = invCurvatureOp (a • p + b • q).1 (a • p + b • q).2 by rw [hmix]] using h1

/-- Midpoint convexity of scalar `invCurvatureOp` on `ℝ × (0, ∞)`. -/
theorem invCurvatureOp_midpoint_le {ξ η X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) :
    invCurvatureOp ((ξ + η) / 2) ((X + Y) / 2) ≤
      (invCurvatureOp ξ X + invCurvatureOp η Y) / 2 := by
  have hc := convexOn_invCurvatureOp.2 (⟨trivial, hX⟩ : (ξ, X) ∈ Set.univ ×ˢ Set.Ioi (0 : ℝ))
    (⟨trivial, hY⟩ : (η, Y) ∈ Set.univ ×ˢ Set.Ioi (0 : ℝ)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [show (1 / 2 : ℝ) • (ξ, X) + (1 / 2 : ℝ) • (η, Y) = ((ξ + η) / 2, (X + Y) / 2) from by
    ext <;> simp <;> ring, smul_eq_mul, smul_eq_mul] at hc
  linarith

/-- Convex domain `{X | 0 < X e₀ 0}` of positive-definite 1D operators. -/
def invCurvatureDomain1D : Set (EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) :=
  {X | 0 < X (EuclideanSpace.single 0 1) 0}

/-- Definitional unfolding of `invCurvatureDomain1D`. -/
theorem invCurvatureDomain1D_def :
    invCurvatureDomain1D = {X : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) |
      0 < X (EuclideanSpace.single 0 1) 0} := by rw [invCurvatureDomain1D]

@[simp, grind =]
theorem mem_invCurvatureDomain1D_iff {X : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)} :
    X ∈ invCurvatureDomain1D ↔ 0 < X (EuclideanSpace.single 0 1) 0 := by
  rw [invCurvatureDomain1D_def]; rfl

/-- `invCurvatureDomain1D` is open. -/
theorem isOpen_invCurvatureDomain1D : IsOpen invCurvatureDomain1D := by
  rw [invCurvatureDomain1D_def]
  exact isOpen_Ioi.preimage ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 1))
      (EuclideanSpace.single 0 1)).continuous)

/-- `invCurvatureDomain1D` is convex. -/
theorem convex_invCurvatureDomain1D : Convex ℝ invCurvatureDomain1D :=
  fun X hX Y hY a b ha hb hab ↦ by
    rw [mem_invCurvatureDomain1D_iff] at hX hY ⊢
    simp only [add_apply, smul_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [show b = 1 by linarith]; simpa using hY
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hX) (mul_nonneg hb hY.le)

/-- 1D Euclidean-space operator form of Example (c). -/
def invCurvatureOp1D (ξ : EuclideanSpace ℝ (Fin 1))
    (X : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) : ℝ :=
  invCurvatureOp (ξ 0) (X (EuclideanSpace.single 0 1) 0)

/-- Definitional unfolding of `invCurvatureOp1D`. -/
theorem invCurvatureOp1D_def (ξ : EuclideanSpace ℝ (Fin 1))
    (X : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) :
    invCurvatureOp1D ξ X = invCurvatureOp (ξ 0) (X (EuclideanSpace.single 0 1) 0) := by
  rw [invCurvatureOp1D]

@[simp, grind =]
theorem invCurvatureOp1D_apply (ξ : EuclideanSpace ℝ (Fin 1))
    (X : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) :
    invCurvatureOp1D ξ X = invCurvatureOp (ξ 0) (X (EuclideanSpace.single 0 1) 0) := by
  rw [invCurvatureOp1D_def]

private lemma inner_single_zero (Z : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) :
    ⟪Z (EuclideanSpace.single 0 1), EuclideanSpace.single 0 (1 : ℝ)⟫_ℝ =
      Z (EuclideanSpace.single 0 1) 0 := by simp [PiLp.inner_apply]

/-- `invCurvatureOp1D` is degenerate elliptic on `invCurvatureDomain1D`. -/
theorem isEllipticOpOn_invCurvatureOp1D :
    IsEllipticOpOn invCurvatureDomain1D
      (fun (_ : EuclideanSpace ℝ (Fin 1)) ↦ invCurvatureOp1D) := by
  rw [isEllipticOpOn_iff]; intro _ ξ X Y _ _ _ hY hYX
  rw [mem_invCurvatureDomain1D_iff] at hY
  have h1 := hYX (EuclideanSpace.single 0 1)
  rw [inner_single_zero Y, inner_single_zero X] at h1
  simp only [invCurvatureOp1D_apply, invCurvatureOp_apply]
  exact div_le_div_of_nonneg_left (sq_nonneg _) hY h1

/-- Midpoint convexity of `invCurvatureOp1D` on
`EuclideanSpace ℝ (Fin 1) × invCurvatureDomain1D`. -/
theorem invCurvatureOp1D_midpoint_le (ξ η : EuclideanSpace ℝ (Fin 1))
    {X Y : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)}
    (hX : X ∈ invCurvatureDomain1D) (hY : Y ∈ invCurvatureDomain1D) :
    invCurvatureOp1D ((1 / 2 : ℝ) • (ξ + η)) ((1 / 2 : ℝ) • (X + Y)) ≤
      (1 / 2 : ℝ) * invCurvatureOp1D ξ X + (1 / 2 : ℝ) * invCurvatureOp1D η Y := by
  rw [mem_invCurvatureDomain1D_iff] at hX hY
  have hmid := invCurvatureOp_midpoint_le (ξ := ξ 0) (η := η 0) hX hY
  simp only [invCurvatureOp1D_apply, PiLp.smul_apply, PiLp.add_apply, smul_apply, add_apply,
    smul_eq_mul]
  simp_rw [show ∀ a : ℝ, (1 / 2 : ℝ) * a = a / 2 from fun _ ↦ by ring]
  linarith

/-- Classical $C^2$ midpoint-subsolution closure for `invCurvatureOp1D ξ X ≤ c`. -/
theorem contDiffOn_midpoint_subsolution_invCurvatureOp1D
    {Ω : Set (EuclideanSpace ℝ (Fin 1))} (hΩ : IsOpen Ω) (c : ℝ)
    {u v : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hu_cd : ContDiffOn ℝ 2 u Ω) (hv_cd : ContDiffOn ℝ 2 v Ω)
    (hu_S : ∀ x ∈ Ω, TauCeti.hessianOperator u x ∈ invCurvatureDomain1D)
    (hv_S : ∀ x ∈ Ω, TauCeti.hessianOperator v x ∈ invCurvatureDomain1D)
    (hu_sub : ∀ x ∈ Ω, invCurvatureOp1D (∇ u x) (TauCeti.hessianOperator u x) ≤ c)
    (hv_sub : ∀ x ∈ Ω, invCurvatureOp1D (∇ v x) (TauCeti.hessianOperator v x) ≤ c) :
    let w : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (u x + v x) / 2
    ContDiffOn ℝ 2 w Ω ∧ (∀ x ∈ Ω, TauCeti.hessianOperator w x ∈ invCurvatureDomain1D) ∧
      (∀ x ∈ Ω, invCurvatureOp1D (∇ w x) (TauCeti.hessianOperator w x) ≤ c) ∧
      IsViscositySubsolutionOn Ω (fun _ ξ X ↦ invCurvatureOp1D ξ X - c) w := by
  intro w
  let L : EuclideanSpace ℝ (Fin 1) →
      (EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) → ℝ :=
    fun ξ X ↦ invCurvatureOp1D ξ X - c
  have hL_mid : ∀ (ξ η : EuclideanSpace ℝ (Fin 1))
      (X Y : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)),
      X.IsSymmetric → Y.IsSymmetric → X ∈ invCurvatureDomain1D → Y ∈ invCurvatureDomain1D →
      L ((1 / 2 : ℝ) • (ξ + η)) ((1 / 2 : ℝ) • (X + Y)) ≤
        (1 / 2 : ℝ) * L ξ X + (1 / 2 : ℝ) * L η Y := fun ξ η X Y _ _ hX hY ↦ by
    dsimp only [L]; linarith [invCurvatureOp1D_midpoint_le ξ η hX hY]
  have hL_ellip : IsEllipticOpOn invCurvatureDomain1D
      (fun (_ : EuclideanSpace ℝ (Fin 1)) ↦ L) := by
    rw [isEllipticOpOn_iff]; intro x ξ X Y hX hY hxS hyS hYX
    dsimp only [L]; linarith [isEllipticOpOn_iff.mp isEllipticOpOn_invCurvatureOp1D x ξ X Y hX hY
      hxS hyS hYX]
  obtain ⟨hw_cd, hw_S, hw_sub⟩ := contDiffOn_midpoint_subsolution_of_convex hΩ
    convex_invCurvatureDomain1D hL_mid hu_cd hv_cd hu_S hv_S
    (fun x hx ↦ sub_nonpos.mpr (hu_sub x hx)) (fun x hx ↦ sub_nonpos.mpr (hv_sub x hx))
  refine ⟨hw_cd, hw_S, fun x hx ↦ sub_nonpos.mp (hw_sub x hx),
    isViscositySubsolutionOn_of_contDiffOn_upwardClosed hΩ (fun X Y _ _ hX hXY ↦ by
      rw [mem_invCurvatureDomain1D_iff] at hX ⊢
      have h1 := hXY (EuclideanSpace.single 0 1)
      rw [inner_single_zero X, inner_single_zero Y] at h1; linarith) hL_ellip hw_cd hw_S hw_sub⟩

/-- Joint non-vacuity witness for `contDiffOn_midpoint_subsolution_invCurvatureOp1D`: on
`Metric.ball 0 (1 / 2)` with `c = 2`, `u(x) = ‖x‖² / 2` and `v(x) = ‖x‖²` satisfy all hypotheses
and their midpoint `(u + v) / 2` is a viscosity subsolution of `invCurvatureOp1D - 2 = 0`. -/
theorem invCurvatureOp1D_midpoint_subsolution_witness :
    let Ω := Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2)
    let u : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let v : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ ‖x‖ ^ 2
    IsViscositySubsolutionOn Ω (fun _ ξ X ↦ invCurvatureOp1D ξ X - 2)
      (fun x ↦ (u x + v x) / 2) := by
  let Ω := Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2)
  have hnorm_cd : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ ^ 2) := by
    rw [show (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ ^ 2) = fun x ↦ ⟪x, x⟫_ℝ from
      funext fun x ↦ (real_inner_self_eq_norm_sq x).symm]
    exact contDiff_id.inner ℝ contDiff_id
  have hnorm_grad : ∀ x : EuclideanSpace ℝ (Fin 1),
      ∇ (fun y : EuclideanSpace ℝ (Fin 1) ↦ ‖y‖ ^ 2) x = (2 : ℝ) • x := fun x ↦ by
    simpa [sub_zero] using TauCeti.gradient_norm_sq_sub (0 : EuclideanSpace ℝ (Fin 1)) x
  have hnorm_hess : ∀ x : EuclideanSpace ℝ (Fin 1),
      TauCeti.hessianOperator (fun y : EuclideanSpace ℝ (Fin 1) ↦ ‖y‖ ^ 2) x =
        (2 : ℝ) • ContinuousLinearMap.id ℝ _ := fun x ↦ by
    rw [← TauCeti.fderiv_gradient, show ∇ (fun y : EuclideanSpace ℝ (Fin 1) ↦ ‖y‖ ^ 2) =
      fun y ↦ (2 : ℝ) • y from funext hnorm_grad]
    exact ((hasFDerivAt_id x).const_smul (2 : ℝ)).fderiv
  have hq : ∀ (k : ℝ) (x : EuclideanSpace ℝ (Fin 1)),
      ∇ (fun y ↦ k * ‖y‖ ^ 2) x = (2 * k) • x ∧
        TauCeti.hessianOperator (fun y ↦ k * ‖y‖ ^ 2) x =
          (2 * k) • ContinuousLinearMap.id ℝ _ := fun k x ↦ by
    refine ⟨?_, ?_⟩
    · rw [show (fun y ↦ k * ‖y‖ ^ 2) = k • fun y ↦ ‖y‖ ^ 2 from rfl,
        TauCeti.gradient_const_smul, conj_trivial, hnorm_grad, smul_smul]; ring_nf
    · rw [← TauCeti.fderiv_gradient, show ∇ (fun y ↦ k * ‖y‖ ^ 2) = fun y ↦ (2 * k) • y from
        funext fun y ↦ by rw [show (fun z ↦ k * ‖z‖ ^ 2) = k • fun z ↦ ‖z‖ ^ 2 from rfl,
          TauCeti.gradient_const_smul, conj_trivial, hnorm_grad, smul_smul]; ring_nf]
      exact ((hasFDerivAt_id x).const_smul (2 * k)).fderiv
  have hcoord : ∀ x ∈ Ω, |x 0| ≤ 1 / 2 := fun x hx ↦ by
    have hx' : ‖x‖ < 1 / 2 := by simpa [Ω, Metric.mem_ball, dist_zero_right] using hx
    exact (PiLp.norm_apply_le x 0).trans hx'.le
  refine (contDiffOn_midpoint_subsolution_invCurvatureOp1D Metric.isOpen_ball 2
    ((contDiff_const.mul hnorm_cd).contDiffOn) hnorm_cd.contDiffOn
    (fun x _ ↦ ?_) (fun x _ ↦ ?_) (fun x hx ↦ ?_) (fun x hx ↦ ?_)).2.2.2
  · rw [mem_invCurvatureDomain1D_iff, (hq (1 / 2) x).2]; norm_num [EuclideanSpace.single]
  · rw [mem_invCurvatureDomain1D_iff, hnorm_hess]; norm_num [EuclideanSpace.single]
  · rw [(hq (1 / 2) x).1, (hq (1 / 2) x).2]
    simp only [invCurvatureOp1D_apply, invCurvatureOp_apply, PiLp.smul_apply, smul_eq_mul,
      smul_apply, ContinuousLinearMap.id_apply, EuclideanSpace.single]
    have hx0 : (x 0) ^ 2 ≤ 1 / 4 := by nlinarith [abs_le.mp (hcoord x hx)]
    norm_num; nlinarith
  · rw [hnorm_grad, hnorm_hess]
    simp only [invCurvatureOp1D_apply, invCurvatureOp_apply, PiLp.smul_apply, smul_eq_mul,
      smul_apply, ContinuousLinearMap.id_apply, EuclideanSpace.single]
    have hx0 : (x 0) ^ 2 ≤ 1 / 4 := by nlinarith [abs_le.mp (hcoord x hx)]
    norm_num
    have hnum : (1 + (2 * x 0) ^ 2) ^ 2 ≤ 4 := by nlinarith
    linarith

/-- **Example (c)** normal-velocity / inverse-curvature equivalence: for `u_xx ≠ 0`,
`u_t / (1 + u_x²) ^ (1 / 2) = -(u_xx / (1 + u_x²) ^ (3 / 2))⁻¹` holds if and only if
`invCurvatureOp u_x u_xx = -u_t`. -/
theorem invCurvatureOp_eq_neg_of_normalVelocity_eq_iff
    (u_t u_x u_xx : ℝ) (hu_xx : u_xx ≠ 0) :
    u_t / (1 + u_x ^ 2) ^ (1 / 2 : ℝ) =
        -(u_xx / (1 + u_x ^ 2) ^ (3 / 2 : ℝ))⁻¹ ↔
      invCurvatureOp u_x u_xx = -u_t := by
  have hw_pos : 0 < 1 + u_x ^ 2 := by positivity
  have hhalf_pos : 0 < (1 + u_x ^ 2) ^ (1 / 2 : ℝ) :=
    Real.rpow_pos_of_pos hw_pos (1 / 2 : ℝ)
  have hexp : (3 / 2 : ℝ) + 1 / 2 = 2 := by norm_num
  have hpow :
      (1 + u_x ^ 2) ^ (3 / 2 : ℝ) * (1 + u_x ^ 2) ^ (1 / 2 : ℝ) =
        (1 + u_x ^ 2) ^ 2 := by
    rw [← Real.rpow_add hw_pos (3 / 2 : ℝ) (1 / 2 : ℝ), hexp, Real.rpow_two]
  rw [inv_div, div_eq_iff hhalf_pos.ne', neg_mul, div_mul_eq_mul_div₀, hpow,
    ← neg_div, eq_div_iff hu_xx, invCurvatureOp_apply, div_eq_iff hu_xx, neg_mul]
  constructor <;> intro h <;> linarith

/-- **Example (c)** normal-velocity to inverse-curvature equation: for `u_xx ≠ 0`,
`u_t / (1 + u_x²) ^ (1 / 2) = -(u_xx / (1 + u_x²) ^ (3 / 2))⁻¹` implies
`invCurvatureOp u_x u_xx = -u_t`. -/
theorem invCurvatureOp_eq_neg_of_normalVelocity_eq
    {u_t u_x u_xx : ℝ} (hu_xx : u_xx ≠ 0)
    (h : u_t / (1 + u_x ^ 2) ^ (1 / 2 : ℝ) =
      -(u_xx / (1 + u_x ^ 2) ^ (3 / 2 : ℝ))⁻¹) :
    invCurvatureOp u_x u_xx = -u_t :=
  (invCurvatureOp_eq_neg_of_normalVelocity_eq_iff u_t u_x u_xx hu_xx).mp h

/-- **Example (c)** PDE derivation on functions `u(t, x)`: at any `(t, x)` with `u_xx(t, x) ≠ 0`,
the normal-velocity equation `u_t / (1 + u_x²) ^ (1 / 2) = -(u_xx / (1 + u_x²) ^ (3 / 2))⁻¹`
holds if and only if `invCurvatureOp u_x u_xx = -u_t`. -/
theorem invCurvatureOp_deriv_eq_neg_of_normalVelocity_eq_iff
    (u : ℝ → ℝ → ℝ) (t x : ℝ) (hu_xx : iteratedDeriv 2 (u t) x ≠ 0) :
    deriv (fun s ↦ u s x) t / (1 + deriv (u t) x ^ 2) ^ (1 / 2 : ℝ) =
        -(iteratedDeriv 2 (u t) x / (1 + deriv (u t) x ^ 2) ^ (3 / 2 : ℝ))⁻¹ ↔
      invCurvatureOp (deriv (u t) x) (iteratedDeriv 2 (u t) x) =
        -deriv (fun s ↦ u s x) t :=
  invCurvatureOp_eq_neg_of_normalVelocity_eq_iff
    (deriv (fun s ↦ u s x) t) (deriv (u t) x) (iteratedDeriv 2 (u t) x) hu_xx

/-- **Example (c)** PDE derivation on functions `u(t, x)`: if `u_xx(t, x) ≠ 0` and
`u_t / (1 + u_x²) ^ (1 / 2) = -(u_xx / (1 + u_x²) ^ (3 / 2))⁻¹`, then
`invCurvatureOp u_x u_xx = -u_t`. -/
theorem invCurvatureOp_deriv_eq_neg_of_normalVelocity_eq
    {u : ℝ → ℝ → ℝ} {t x : ℝ} (hu_xx : iteratedDeriv 2 (u t) x ≠ 0)
    (h : deriv (fun s ↦ u s x) t / (1 + deriv (u t) x ^ 2) ^ (1 / 2 : ℝ) =
      -(iteratedDeriv 2 (u t) x / (1 + deriv (u t) x ^ 2) ^ (3 / 2 : ℝ))⁻¹) :
    invCurvatureOp (deriv (u t) x) (iteratedDeriv 2 (u t) x) =
      -deriv (fun s ↦ u s x) t :=
  invCurvatureOp_eq_neg_of_normalVelocity_eq hu_xx h

/-- Non-trivial graph witness for `invCurvatureOp_deriv_eq_neg_of_normalVelocity_eq`:
for `u t x = x ^ 2 / 2 + x - 4 * t` at `(t, x) = (0, 0)`, we have `u_x = 1`, `u_xx = 1 ≠ 0`,
`u_t = -4`, the normal-velocity / inverse-curvature equation holds, and
`invCurvatureOp (deriv (u 0) 0) (iteratedDeriv 2 (u 0) 0) = -deriv (fun s ↦ u s 0) 0`. -/
theorem invCurvatureOp_normalVelocity_witness :
    let u : ℝ → ℝ → ℝ := fun t x ↦ x ^ 2 / 2 + x - 4 * t
    deriv (u 0) 0 = 1 ∧
      iteratedDeriv 2 (u 0) 0 = 1 ∧
      deriv (fun s ↦ u s 0) 0 = -4 ∧
      deriv (fun s ↦ u s 0) 0 / (1 + deriv (u 0) 0 ^ 2) ^ (1 / 2 : ℝ) =
        -(iteratedDeriv 2 (u 0) 0 / (1 + deriv (u 0) 0 ^ 2) ^ (3 / 2 : ℝ))⁻¹ ∧
      invCurvatureOp (deriv (u 0) 0) (iteratedDeriv 2 (u 0) 0) =
        -deriv (fun s ↦ u s 0) 0 := by
  intro u
  have hderiv_x : ∀ y : ℝ, HasDerivAt (u 0) (y + 1) y := fun y ↦ by
    have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) y y :=
      ((hasDerivAt_pow 2 y).div_const 2).congr_deriv (by norm_num)
    exact (hsq.add (hasDerivAt_id y)).sub_const (4 * (0 : ℝ))
  have hux_fun : deriv (u 0) = fun y : ℝ ↦ y + 1 :=
    funext fun y ↦ (hderiv_x y).deriv
  have hux : deriv (u 0) 0 = 1 := by
    rw [hux_fun]; norm_num
  have huxx : iteratedDeriv 2 (u 0) 0 = 1 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hux_fun]
    exact ((hasDerivAt_id (0 : ℝ)).add_const (1 : ℝ)).deriv
  have hut : deriv (fun s ↦ u s 0) 0 = -4 := by
    have hlin : HasDerivAt (fun s : ℝ ↦ 4 * s) 4 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_mul 4).congr_deriv (by norm_num)
    exact (hlin.const_sub ((0 : ℝ) ^ 2 / 2 + 0)).deriv
  have hpde :
      deriv (fun s ↦ u s 0) 0 / (1 + deriv (u 0) 0 ^ 2) ^ (1 / 2 : ℝ) =
        -(iteratedDeriv 2 (u 0) 0 / (1 + deriv (u 0) 0 ^ 2) ^ (3 / 2 : ℝ))⁻¹ := by
    rw [hux, huxx, hut, inv_div]
    have h2 : (0 : ℝ) < 1 + 1 ^ 2 := by norm_num
    have hhalf : (1 + (1 : ℝ) ^ 2) ^ (1 / 2 : ℝ) ≠ 0 :=
      (Real.rpow_pos_of_pos h2 (1 / 2 : ℝ)).ne'
    have hexp : (3 / 2 : ℝ) + 1 / 2 = 2 := by norm_num
    rw [div_eq_iff hhalf, neg_mul, div_mul_eq_mul_div₀,
      ← Real.rpow_add h2 (3 / 2 : ℝ) (1 / 2 : ℝ), hexp, Real.rpow_two]
    norm_num
  exact ⟨hux, huxx, hut, hpde,
    invCurvatureOp_deriv_eq_neg_of_normalVelocity_eq (by rw [huxx]; exact one_ne_zero) hpde⟩

end ExampleC

/-! ### Section 2: Full USC Domain-Restricted Viscosity Midpoint Closure -/

section DomainViscosityClosure

private lemma isEllipticOpOn_invCurvatureOp1D_sub (c : ℝ) :
    IsEllipticOpOn invCurvatureDomain1D
      (fun (_ : EuclideanSpace ℝ (Fin 1)) ξ X ↦ invCurvatureOp1D ξ X - c) := by
  rw [isEllipticOpOn_iff]
  intro x ξ X Y hX hY hXS hYS hYX
  linarith [isEllipticOpOn_iff.mp isEllipticOpOn_invCurvatureOp1D x ξ X Y hX hY hXS hYS hYX]

private lemma continuousOn_invCurvatureOp1D_sub (c : ℝ) :
    ContinuousOn
      (fun q : EuclideanSpace ℝ (Fin 1) ×
        (EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) ↦
        invCurvatureOp1D q.1 q.2 - c)
      (Set.univ ×ˢ ({X | X.IsSymmetric} ∩ invCurvatureDomain1D)) := by
  simp only [invCurvatureOp1D_apply, invCurvatureOp_apply]
  have hξ : Continuous (fun q : EuclideanSpace ℝ (Fin 1) ×
      (EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) ↦ q.1 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp continuous_fst
  have hX : Continuous (fun q : EuclideanSpace ℝ (Fin 1) ×
      (EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) ↦
      q.2 (EuclideanSpace.single 0 1) 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 1))
        (EuclideanSpace.single 0 1)).continuous.comp continuous_snd)
  have hnum : Continuous (fun q : EuclideanSpace ℝ (Fin 1) ×
      (EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) ↦
      (1 + (q.1 0) ^ 2) ^ 2) :=
    (continuous_const.add (hξ.pow 2)).pow 2
  have hdiv : ContinuousOn
      (fun q : EuclideanSpace ℝ (Fin 1) ×
        (EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) ↦
        (1 + q.1 0 ^ 2) ^ 2 / q.2 (EuclideanSpace.single 0 1) 0)
      (Set.univ ×ˢ ({X | X.IsSymmetric} ∩ invCurvatureDomain1D)) :=
    hnum.continuousOn.div hX.continuousOn fun q hq ↦ by
      exact ne_of_gt (mem_invCurvatureDomain1D_iff.mp hq.2.2)
  exact hdiv.sub continuousOn_const

/-- Classical $C^2$ consistency for domain-restricted viscosity subsolutions of
`invCurvatureOp1D(∇u, ∇²u) - c = 0` on open `Ω`. -/
theorem isDomainViscositySubsolutionOn_invCurvatureOp1D_of_contDiffOn
    {Ω : Set (EuclideanSpace ℝ (Fin 1))} (hΩ : IsOpen Ω) (c : ℝ)
    {u : EuclideanSpace ℝ (Fin 1) → ℝ} (hu : ContDiffOn ℝ 2 u Ω)
    (hu_S : ∀ x ∈ Ω, TauCeti.hessianOperator u x ∈ invCurvatureDomain1D)
    (hle : ∀ x ∈ Ω, invCurvatureOp1D (∇ u x) (TauCeti.hessianOperator u x) ≤ c) :
    IsDomainViscositySubsolutionOn invCurvatureDomain1D Ω
      (fun _ ξ X ↦ invCurvatureOp1D ξ X - c) u :=
  isDomainViscositySubsolutionOn_of_contDiffOn hΩ (isEllipticOpOn_invCurvatureOp1D_sub c) hu hu_S
    fun x hx ↦ sub_nonpos.mpr (hle x hx)

/-- **Full $USC$ domain-restricted midpoint closure for Example (c)**: if `u, v ∈ USC(Ω)` are
domain-restricted viscosity subsolutions of `invCurvatureOp1D(∇w, ∇²w) - c = 0` on open `Ω`
with Hessian domain `invCurvatureDomain1D = {X | 0 < X e₀ 0}`, then `(u + v) / 2` is also a
domain-restricted viscosity subsolution of `invCurvatureOp1D(∇w, ∇²w) - c = 0`. -/
theorem isDomainViscositySubsolutionOn_midpoint_invCurvatureOp1D
    {Ω : Set (EuclideanSpace ℝ (Fin 1))} (hΩ : IsOpen Ω) (c : ℝ)
    {u v : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hu : IsDomainViscositySubsolutionOn invCurvatureDomain1D Ω
      (fun _ ξ X ↦ invCurvatureOp1D ξ X - c) u)
    (hv : IsDomainViscositySubsolutionOn invCurvatureDomain1D Ω
      (fun _ ξ X ↦ invCurvatureOp1D ξ X - c) v) :
    IsDomainViscositySubsolutionOn invCurvatureDomain1D Ω
      (fun _ ξ X ↦ invCurvatureOp1D ξ X - c) (fun x ↦ (u x + v x) / 2) := by
  have hS_up : ∀ X Y : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1),
      X.IsSymmetric → Y.IsSymmetric → X ∈ invCurvatureDomain1D →
      (∀ v : EuclideanSpace ℝ (Fin 1), ⟪X v, v⟫_ℝ ≤ ⟪Y v, v⟫_ℝ) →
      Y ∈ invCurvatureDomain1D := fun X Y _ _ hX hXY ↦ by
    rw [mem_invCurvatureDomain1D_iff] at hX ⊢
    have h1 := hXY (EuclideanSpace.single 0 1)
    rw [inner_single_zero X, inner_single_zero Y] at h1
    linarith
  have hL_mid : ∀ (ξ η : EuclideanSpace ℝ (Fin 1))
      (X Y : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)),
      X.IsSymmetric → Y.IsSymmetric →
      X ∈ invCurvatureDomain1D → Y ∈ invCurvatureDomain1D →
      invCurvatureOp1D ((1 / 2 : ℝ) • (ξ + η)) ((1 / 2 : ℝ) • (X + Y)) - c ≤
        (1 / 2 : ℝ) * (invCurvatureOp1D ξ X - c) +
          (1 / 2 : ℝ) * (invCurvatureOp1D η Y - c) := fun ξ η X Y _ _ hX hY ↦ by
    linarith [invCurvatureOp1D_midpoint_le ξ η hX hY]
  have hS_coercive : ∀ (p : EuclideanSpace ℝ (Fin 1))
      (X : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)),
      X.IsSymmetric → X ∉ invCurvatureDomain1D →
      ∃ Y ∈ invCurvatureDomain1D, Y.IsSymmetric ∧
        (∀ v : EuclideanSpace ℝ (Fin 1), ⟪X v, v⟫_ℝ ≤ ⟪Y v, v⟫_ℝ) ∧
        0 < invCurvatureOp1D p Y - c := fun p X hX hnot ↦ by
    rw [mem_invCurvatureDomain1D_iff, not_lt] at hnot
    set a : ℝ := (max c 0 + 1)⁻¹
    have ha : 0 < a := by positivity
    set t : ℝ := a - X (EuclideanSpace.single 0 1) 0
    have ht : 0 < t := by dsimp only [t]; linarith
    set Y : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      X + t • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
    have hY0 : Y (EuclideanSpace.single 0 1) 0 = a := by
      simp only [Y, add_apply, smul_apply, ContinuousLinearMap.id_apply, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, t]
      norm_num [EuclideanSpace.single]
    have hnum : (1 : ℝ) ≤ (1 + (p 0) ^ 2) ^ 2 := by
      have : (1 : ℝ) ≤ 1 + (p 0) ^ 2 := by nlinarith [sq_nonneg (p 0)]
      nlinarith
    have hdiv : max c 0 + 1 ≤ invCurvatureOp1D p Y := by
      rw [invCurvatureOp1D_apply, invCurvatureOp_apply, hY0, div_eq_mul_inv, inv_inv]
      nlinarith [show (0 : ℝ) < max c 0 + 1 by positivity]
    refine ⟨Y, mem_invCurvatureDomain1D_iff.mpr (hY0.symm ▸ ha), fun v w ↦ ?_, fun v ↦ ?_, ?_⟩
    · simp only [Y, ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
        LinearMap.add_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
        ContinuousLinearMap.id_apply, inner_add_left, inner_add_right,
        real_inner_smul_left, real_inner_smul_right]
      rw [show ⟪X v, w⟫_ℝ = ⟪v, X w⟫_ℝ from hX v w]
    · simp only [Y, add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_left,
        real_inner_smul_left]
      exact le_add_of_nonneg_right (mul_nonneg ht.le real_inner_self_nonneg)
    · linarith [le_max_left c 0]
  have hS_closed : IsClosed
      {q : EuclideanSpace ℝ (Fin 1) ×
        (EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) |
        q.2.IsSymmetric ∧ q.2 ∈ invCurvatureDomain1D ∧ invCurvatureOp1D q.1 q.2 - c ≤ 0} := by
    rw [← isSeqClosed_iff_isClosed]
    intro qs q hqs hlim
    have hsymm : q.2.IsSymmetric :=
      TauCeti.PDE.isSymmetric_of_tendsto (fun k ↦ (hqs k).1)
        (continuous_snd.continuousAt.tendsto.comp hlim)
    have hX_cont : Continuous (fun p : EuclideanSpace ℝ (Fin 1) ×
        (EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) ↦
        p.2 (EuclideanSpace.single 0 1) 0) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp
        ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 1))
          (EuclideanSpace.single 0 1)).continuous.comp continuous_snd)
    have h0pos : 0 < (qs 0).2 (EuclideanSpace.single 0 1) 0 :=
      mem_invCurvatureDomain1D_iff.mp (hqs 0).2.1
    have h0num : (1 : ℝ) ≤ (1 + ((qs 0).1 0) ^ 2) ^ 2 := by
      have : (1 : ℝ) ≤ 1 + ((qs 0).1 0) ^ 2 := by nlinarith [sq_nonneg ((qs 0).1 0)]
      nlinarith
    have h0le : invCurvatureOp1D (qs 0).1 (qs 0).2 - c ≤ 0 := (hqs 0).2.2
    have hc_pos : 0 < c := by
      rw [invCurvatureOp1D_apply, invCurvatureOp_apply, sub_nonpos, div_le_iff₀ h0pos] at h0le
      nlinarith
    have hge : ∀ k, c⁻¹ ≤ (qs k).2 (EuclideanSpace.single 0 1) 0 := fun k ↦ by
      have hkpos : 0 < (qs k).2 (EuclideanSpace.single 0 1) 0 :=
        mem_invCurvatureDomain1D_iff.mp (hqs k).2.1
      have hknum : (1 : ℝ) ≤ (1 + ((qs k).1 0) ^ 2) ^ 2 := by
        have : (1 : ℝ) ≤ 1 + ((qs k).1 0) ^ 2 := by nlinarith [sq_nonneg ((qs k).1 0)]
        nlinarith
      have hkle : invCurvatureOp1D (qs k).1 (qs k).2 - c ≤ 0 := (hqs k).2.2
      rw [invCurvatureOp1D_apply, invCurvatureOp_apply, sub_nonpos, div_le_iff₀ hkpos] at hkle
      rw [inv_le_iff_one_le_mul₀' hc_pos]
      linarith
    have hX_lim : Tendsto (fun k ↦ (qs k).2 (EuclideanSpace.single 0 1) 0)
        atTop (𝓝 (q.2 (EuclideanSpace.single 0 1) 0)) :=
      hX_cont.continuousAt.tendsto.comp hlim
    have hqS : q.2 ∈ invCurvatureDomain1D := by
      rw [mem_invCurvatureDomain1D_iff]
      have hc_inv : 0 < c⁻¹ := inv_pos.mpr hc_pos
      linarith [ge_of_tendsto hX_lim (.of_forall hge)]
    have hwithin : Tendsto qs atTop
        (𝓝[Set.univ ×ˢ ({X | X.IsSymmetric} ∩ invCurvatureDomain1D)] q) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
        (.of_forall fun k ↦ ⟨trivial, (hqs k).1, (hqs k).2.1⟩)
    exact ⟨hsymm, hqS, le_of_tendsto
      (((continuousOn_invCurvatureOp1D_sub c).continuousWithinAt
        ⟨trivial, hsymm, hqS⟩).tendsto.comp hwithin) (.of_forall fun k ↦ (hqs k).2.2)⟩
  exact isDomainViscositySubsolutionOn_midpoint_of_convex hΩ isOpen_invCurvatureDomain1D
    convex_invCurvatureDomain1D hS_up (continuousOn_invCurvatureOp1D_sub c)
    (isEllipticOpOn_invCurvatureOp1D_sub c) hL_mid hS_coercive hS_closed hu hv

end DomainViscosityClosure

/-! ### Section 3: Non-$C^2$ $USC$ Joint Non-Vacuity Witness -/

section NonC2Witness

private def piecewiseQuad (a b : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  if x 0 ≤ 0 then a * (x 0) ^ 2 else b * (x 0) ^ 2

private lemma continuous_piecewiseQuad (a b : ℝ) : Continuous (piecewiseQuad a b) := by
  have heq : piecewiseQuad a b =
      fun x ↦ a * (min (x 0) 0) ^ 2 + b * (max (x 0) 0) ^ 2 := by
    ext x
    by_cases h : x 0 ≤ 0
    · simp [piecewiseQuad, h]
    · have hlt : 0 ≤ x 0 := (lt_of_not_ge h).le
      simp [piecewiseQuad, h, hlt]
  rw [heq]
  have h0 : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0
  exact (continuous_const.mul ((h0.min continuous_const).pow 2)).add
    (continuous_const.mul ((h0.max continuous_const).pow 2))

private lemma single_zero_smul_apply (t : ℝ) :
    (t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = t := by
  simp [PiLp.smul_apply, EuclideanSpace.single]

private lemma not_contDiffOn_two_piecewiseQuad {a b : ℝ} (hab : a ≠ b)
    {Ω : Set (EuclideanSpace ℝ (Fin 1))} (hΩ : IsOpen Ω)
    (h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ Ω) :
    ¬ ContDiffOn ℝ 2 (piecewiseQuad a b) Ω := by
  intro hf
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let g : ℝ → ℝ := piecewiseQuad a b ∘ (fun t : ℝ ↦ t • e₀)
  have hline : ContDiff ℝ 2 (fun t : ℝ ↦ t • e₀) :=
    (contDiff_id.smul contDiff_const).of_le le_top
  have hu0 : ContDiffAt ℝ 2 (piecewiseQuad a b) ((0 : ℝ) • e₀) := by
    rw [zero_smul]
    exact hf.contDiffAt (hΩ.mem_nhds h0)
  have hg : ContDiffAt ℝ 2 g 0 := hu0.comp 0 hline.contDiffAt
  have hg1 : ContDiffAt ℝ 1 (deriv g) 0 := by
    rw [show deriv g = fun t ↦ fderiv ℝ g t 1 from funext fun _ ↦ rfl]
    exact (hg.fderiv_right (m := 1) le_rfl).clm_apply contDiffAt_const
  have hfd : HasDerivAt (deriv g) (deriv (deriv g) 0) 0 :=
    (hg1.differentiableAt one_ne_zero).hasDerivAt
  have hneg : ∀ t < 0, deriv g t = 2 * a * t := fun t ht ↦ by
    have hev : g =ᶠ[𝓝 t] fun s ↦ a * s ^ 2 :=
      Filter.Eventually.mono (Iio_mem_nhds ht) fun s hs ↦ by
        simp only [g, Function.comp_apply, piecewiseQuad, e₀, single_zero_smul_apply, hs.le,
          ↓reduceIte]
    rw [hev.deriv_eq]
    exact (((hasDerivAt_pow 2 t).const_mul a).congr_deriv (by ring)).deriv
  have hpos : ∀ t > 0, deriv g t = 2 * b * t := fun t ht ↦ by
    have hev : g =ᶠ[𝓝 t] fun s ↦ b * s ^ 2 :=
      Filter.Eventually.mono (Ioi_mem_nhds ht) fun s hs ↦ by
        simp only [g, Function.comp_apply, piecewiseQuad, e₀, single_zero_smul_apply,
          not_le.mpr hs, ↓reduceIte]
    rw [hev.deriv_eq]
    exact (((hasDerivAt_pow 2 t).const_mul b).congr_deriv (by ring)).deriv
  have hg0 : deriv g 0 = 0 := by
    have ht1 : Tendsto (deriv g) (𝓝[<] 0) (𝓝 (deriv g 0)) :=
      (hg1.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
    have ht2' : Tendsto (fun t : ℝ ↦ 2 * a * t) (𝓝[<] 0) (𝓝 (2 * a * 0)) :=
      tendsto_const_nhds.mul continuousWithinAt_id.tendsto
    rw [mul_zero] at ht2'
    have ht2 : Tendsto (deriv g) (𝓝[<] 0) (𝓝 0) :=
      Tendsto.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun t (ht : t < 0) ↦
        (hneg t ht).symm) ht2'
    exact tendsto_nhds_unique ht1 ht2
  have hsl : Tendsto (fun t ↦ t⁻¹ * (deriv g t - deriv g 0)) (𝓝[≠] 0)
      (𝓝 (deriv (deriv g) 0)) := by
    simpa only [zero_add, smul_eq_mul, sub_zero] using hfd.tendsto_slope_zero
  have hd_left : deriv (deriv g) 0 = 2 * a := by
    have hlt := hsl.mono_left (nhdsWithin_mono 0 (s := Iio 0) (t := {0}ᶜ)
      (fun _ ht ↦ ne_of_lt ht))
    have hconst : Tendsto (fun t : ℝ ↦ t⁻¹ * (deriv g t - deriv g 0)) (𝓝[<] 0) (𝓝 (2 * a)) :=
      Tendsto.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun t (ht : t < 0) ↦ by
        dsimp only
        rw [hneg t ht, hg0, sub_zero, mul_comm (2 * a) t, ← mul_assoc, inv_mul_cancel₀ ht.ne,
          one_mul]) tendsto_const_nhds
    exact tendsto_nhds_unique hlt hconst
  have hd_right : deriv (deriv g) 0 = 2 * b := by
    have hgt := hsl.mono_left (nhdsWithin_mono 0 (s := Ioi 0) (t := {0}ᶜ)
      (fun _ ht ↦ ne_of_gt ht))
    have hconst : Tendsto (fun t : ℝ ↦ t⁻¹ * (deriv g t - deriv g 0)) (𝓝[>] 0) (𝓝 (2 * b)) :=
      Tendsto.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun t (ht : 0 < t) ↦ by
        dsimp only
        rw [hpos t ht, hg0, sub_zero, mul_comm (2 * b) t, ← mul_assoc, inv_mul_cancel₀ ht.ne',
          one_mul]) tendsto_const_nhds
    exact tendsto_nhds_unique hgt hconst
  exact hab (by linarith)

private lemma le_iteratedDeriv_two_of_eventually_quad {g : ℝ → ℝ} {a : ℝ}
    (hg : ContDiffAt ℝ 2 g 0) (hg0 : deriv g 0 = 0)
    (hle : ∀ᶠ t in 𝓝[>] 0, a * t ^ 2 ≤ g t - g 0) :
    2 * a ≤ iteratedDeriv 2 g 0 := by
  by_contra hlt
  rw [not_le] at hlt
  let h : ℝ → ℝ := fun t ↦ g t - g 0 - a * t ^ 2
  have hh_cd : ContDiffAt ℝ 2 h 0 :=
    (hg.sub contDiffAt_const).sub ((contDiff_const.mul (contDiff_id.pow 2)).contDiffAt)
  have hh_ev : ∀ᶠ t in 𝓝 0, ContDiffAt ℝ 2 h t := hh_cd.eventually (by simp)
  have hh1 : ContDiffAt ℝ 1 (deriv h) 0 := by
    rw [show deriv h = fun t ↦ fderiv ℝ h t 1 from funext fun _ ↦ rfl]
    exact (hh_cd.fderiv_right (m := 1) le_rfl).clm_apply contDiffAt_const
  have hderiv_ev : deriv h =ᶠ[𝓝 0] fun t ↦ deriv g t - 2 * a * t := by
    filter_upwards [hg.eventually (by simp)] with t ht
    have hquad : HasDerivAt (fun s : ℝ ↦ a * s ^ 2) (2 * a * t) t :=
      ((hasDerivAt_pow 2 t).const_mul a).congr_deriv (by ring)
    have h1 := ((ht.differentiableAt (by norm_num)).hasDerivAt.sub_const (g 0)).sub hquad
    have h_eq : h = (fun s ↦ g s - g 0) - fun s ↦ a * s ^ 2 := rfl
    rw [← h_eq] at h1
    simpa [mul_assoc] using h1.deriv
  have hh0 : deriv h 0 = 0 := by
    have h0 := hderiv_ev.self_of_nhds
    simp [h0, hg0]
  have hh2_neg : deriv (deriv h) 0 < 0 := by
    rw [hderiv_ev.deriv_eq]
    have hdg : HasDerivAt (deriv g) (iteratedDeriv 2 g 0) 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      have hg1 : ContDiffAt ℝ 1 (deriv g) 0 := by
        rw [show deriv g = fun t ↦ fderiv ℝ g t 1 from funext fun _ ↦ rfl]
        exact (hg.fderiv_right (m := 1) le_rfl).clm_apply contDiffAt_const
      exact (hg1.differentiableAt one_ne_zero).hasDerivAt
    have hlin : HasDerivAt (fun t : ℝ ↦ 2 * a * t) (2 * a) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * a)
    have hsub : (fun t : ℝ ↦ deriv g t - 2 * a * t) = deriv g - fun t ↦ 2 * a * t := by
      ext t; simp [mul_assoc]
    rw [hsub, (hdg.sub hlin).deriv]
    linarith
  have hfd_h : HasDerivAt (deriv h) (deriv (deriv h) 0) 0 :=
    (hh1.differentiableAt one_ne_zero).hasDerivAt
  have hsl : Tendsto (fun t ↦ t⁻¹ * deriv h t) (𝓝[>] 0) (𝓝 (deriv (deriv h) 0)) := by
    have h0 := hfd_h.tendsto_slope_zero.mono_left
      (nhdsWithin_mono 0 (s := Ioi 0) (t := {0}ᶜ) (fun _ ht ↦ ne_of_gt ht))
    simpa only [zero_add, smul_eq_mul, hh0, sub_zero] using h0
  have hneg_ev : ∀ᶠ t in 𝓝[>] 0, t⁻¹ * deriv h t < 0 :=
    hsl.eventually (Iio_mem_nhds hh2_neg)
  obtain ⟨r₁, hr₁, hcd_ball⟩ := Metric.mem_nhds_iff.mp hh_ev
  obtain ⟨r₂, hr₂, hneg_ball⟩ := Metric.mem_nhdsWithin_iff.mp hneg_ev
  obtain ⟨r₃, hr₃, hle_ball⟩ := Metric.mem_nhdsWithin_iff.mp hle
  set δ : ℝ := min r₁ (min r₂ r₃) / 2
  have hδ : 0 < δ := by positivity
  have hδ_min : δ < min r₁ (min r₂ r₃) := half_lt_self (lt_min hr₁ (lt_min hr₂ hr₃))
  have hδ_lt₁ : δ < r₁ := hδ_min.trans_le (min_le_left _ _)
  have hδ_lt₂ : δ < r₂ := hδ_min.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_lt₃ : δ < r₃ := hδ_min.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hcont : ContinuousOn h (Icc 0 δ) := fun t ht ↦ by
    have hmem : t ∈ Metric.ball 0 r₁ := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg ht.1]
      exact ht.2.trans_lt hδ_lt₁
    have hcd_t : ContDiffAt ℝ 2 h t := hcd_ball hmem
    exact hcd_t.continuousAt.continuousWithinAt
  have hderiv : ∀ t ∈ Ioo 0 δ, HasDerivAt h (deriv h t) t := fun t ht ↦ by
    have hmem : t ∈ Metric.ball 0 r₁ := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg ht.1.le]
      exact ht.2.trans hδ_lt₁
    have hcd_t : ContDiffAt ℝ 2 h t := hcd_ball hmem
    exact (hcd_t.differentiableAt (by norm_num)).hasDerivAt
  obtain ⟨c, hc, hc_slope⟩ := exists_hasDerivAt_eq_slope h (deriv h) hδ hcont hderiv
  have hc_mem₂ : c ∈ Metric.ball 0 r₂ ∩ Ioi 0 :=
    ⟨by rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hc.1.le]; exact hc.2.trans hδ_lt₂,
      hc.1⟩
  have hc_neg : deriv h c < 0 := by
    have hc_prod : c⁻¹ * deriv h c < 0 := hneg_ball hc_mem₂
    have hc_mul := mul_lt_mul_of_pos_left hc_prod hc.1
    rw [← mul_assoc, mul_inv_cancel₀ hc.1.ne', one_mul, mul_zero] at hc_mul
    exact hc_mul
  have hδ_mem₃ : δ ∈ Metric.ball 0 r₃ ∩ Ioi 0 :=
    ⟨by rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hδ.le]; exact hδ_lt₃, hδ⟩
  have hδ_nonneg : 0 ≤ h δ := by
    have h0 : a * δ ^ 2 ≤ g δ - g 0 := hle_ball hδ_mem₃
    dsimp only [h]
    linarith
  have hh0_val : h 0 = 0 := by simp [h]
  rw [hh0_val, sub_zero, sub_zero, eq_div_iff hδ.ne'] at hc_slope
  nlinarith

private lemma isDomainViscositySubsolutionOn_piecewiseQuad {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hneg_le : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) (1 / 4),
      x 0 < 0 → invCurvatureOp (2 * a * x 0) (2 * a) ≤ c)
    (hpos_le : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) (1 / 4),
      0 < x 0 → invCurvatureOp (2 * b * x 0) (2 * b) ≤ c)
    (hzero_le : 1 / (2 * max a b) ≤ c) :
    IsDomainViscositySubsolutionOn invCurvatureDomain1D
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) (1 / 4))
      (fun _ ξ X ↦ invCurvatureOp1D ξ X - c) (piecewiseQuad a b) := by
  let Ω := Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) (1 / 4)
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  refine isDomainViscositySubsolutionOn_iff.mpr
    ⟨(continuous_piecewiseQuad a b).continuousOn.upperSemicontinuousOn,
      fun x₀ hx₀ φ hφ hφ_S hmax ↦ ?_⟩
  have hquad_cd : ∀ k : ℝ, ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 1) ↦ k * ‖x‖ ^ 2) :=
    fun k ↦ by
      rw [show (fun x : EuclideanSpace ℝ (Fin 1) ↦ k * ‖x‖ ^ 2) = fun x ↦ k * ⟪x, x⟫_ℝ from
        funext fun x ↦ by rw [real_inner_self_eq_norm_sq]]
      exact contDiff_const.mul (contDiff_id.inner ℝ contDiff_id)
  have hquad_grad : ∀ (k : ℝ) (x : EuclideanSpace ℝ (Fin 1)),
      ∇ (fun y : EuclideanSpace ℝ (Fin 1) ↦ k * ‖y‖ ^ 2) x = (2 * k) • x := fun k x ↦ by
    rw [show (fun y ↦ k * ‖y‖ ^ 2) = k • fun y ↦ ‖y‖ ^ 2 from rfl,
      TauCeti.gradient_const_smul, conj_trivial,
      show ∇ (fun y : EuclideanSpace ℝ (Fin 1) ↦ ‖y‖ ^ 2) x = (2 : ℝ) • x from by
        simpa [sub_zero] using TauCeti.gradient_norm_sq_sub (0 : EuclideanSpace ℝ (Fin 1)) x,
      smul_smul]
    ring_nf
  have hquad_hess : ∀ (k : ℝ) (x : EuclideanSpace ℝ (Fin 1)),
      TauCeti.hessianOperator (fun y : EuclideanSpace ℝ (Fin 1) ↦ k * ‖y‖ ^ 2) x =
        (2 * k) • ContinuousLinearMap.id ℝ _ := fun k x ↦ by
    rw [← TauCeti.fderiv_gradient,
      show ∇ (fun y : EuclideanSpace ℝ (Fin 1) ↦ k * ‖y‖ ^ 2) = fun y ↦ (2 * k) • y from
        funext (hquad_grad k)]
    exact ((hasFDerivAt_id x).const_smul (2 * k)).fderiv
  have hnorm_sq : ∀ y : EuclideanSpace ℝ (Fin 1), ‖y‖ ^ 2 = (y 0) ^ 2 := fun y ↦ by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
  have hφ_at : ContDiffAt ℝ 2 φ x₀ := hφ.contDiffAt (Metric.isOpen_ball.mem_nhds hx₀)
  rcases lt_trichotomy (x₀ 0) 0 with hx0 | hx0 | hx0
  · have hev : piecewiseQuad a b =ᶠ[𝓝 x₀] fun x ↦ a * ‖x‖ ^ 2 := by
      have hopen : IsOpen {x : EuclideanSpace ℝ (Fin 1) | x 0 < 0} :=
        isOpen_Iio.preimage (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)
      filter_upwards [hopen.mem_nhds hx0] with y hy
      simp only [piecewiseQuad, hy.le, ↓reduceIte, hnorm_sq y]
    have hu_at : ContDiffAt ℝ 2 (piecewiseQuad a b) x₀ :=
      (hquad_cd a).contDiffAt.congr_of_eventuallyEq hev
    set ψ : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ φ y + (piecewiseQuad a b x₀ - φ x₀)
    have htouch : TauCeti.PDE.TouchesFromAboveOn Ω (piecewiseQuad a b) ψ x₀ :=
      TauCeti.PDE.touchesFromAboveOn_iff.mpr ⟨hx₀, by simp [ψ],
        Filter.Eventually.mono hmax fun y hy ↦ by dsimp only [ψ]; linarith⟩
    obtain ⟨hgrad, hhess⟩ := TauCeti.PDE.eq_gradient_and_le_hessianOperator_of_mem_upperSemijet
      Metric.isOpen_ball hu_at
      (TauCeti.PDE.mem_upperSemijet_of_touchesFromAboveOn (hφ_at.add contDiffAt_const) htouch)
    have hgrad_ψ : ∇ ψ x₀ = ∇ φ x₀ := by simp only [ψ, gradient, fderiv_add_const]
    have hhess_ψ : TauCeti.hessianOperator ψ x₀ = TauCeti.hessianOperator φ x₀ := by
      rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient,
        show ∇ ψ = ∇ φ from funext fun _ ↦ by simp only [ψ, gradient, fderiv_add_const]]
    have hgrad_u : ∇ (piecewiseQuad a b) x₀ = (2 * a) • x₀ := by
      rw [gradient, hev.fderiv_eq]
      exact hquad_grad a x₀
    have hhess_u : TauCeti.hessianOperator (piecewiseQuad a b) x₀ =
        (2 * a) • ContinuousLinearMap.id ℝ _ := by
      rw [TauCeti.hessianOperator_congr_of_eventuallyEq hev]
      exact hquad_hess a x₀
    rw [hgrad_ψ, hgrad_u] at hgrad
    rw [hhess_ψ, hhess_u] at hhess
    have h_ellip := isEllipticOpOn_iff.mp isEllipticOpOn_invCurvatureOp1D x₀ (∇ φ x₀)
      (TauCeti.hessianOperator φ x₀) ((2 * a) • ContinuousLinearMap.id ℝ _)
      hφ_at.isSelfAdjoint_hessianOperator.isSymmetric
      (fun v w ↦ by simp [real_inner_smul_left, real_inner_smul_right])
      hφ_S (by rw [mem_invCurvatureDomain1D_iff]; simp; linarith)
      hhess
    rw [hgrad] at h_ellip ⊢
    have hev_op : invCurvatureOp1D ((2 * a) • x₀) ((2 * a) • ContinuousLinearMap.id ℝ _) =
        invCurvatureOp (2 * a * x₀ 0) (2 * a) := by
      simp [invCurvatureOp1D_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single]
    linarith [h_ellip, hev_op, hneg_le x₀ hx₀ hx0]
  · have hx0_eq : x₀ = 0 := by ext i; fin_cases i; exact hx0
    subst hx0_eq
    let g : ℝ → ℝ := φ ∘ (fun t : ℝ ↦ t • e₀)
    have hline : ContDiff ℝ 2 (fun t : ℝ ↦ t • e₀) :=
      (contDiff_id.smul contDiff_const).of_le le_top
    have hφ0 : ContDiffAt ℝ 2 φ ((0 : ℝ) • e₀) := by rw [zero_smul]; exact hφ_at
    have hg_at : ContDiffAt ℝ 2 g 0 := hφ0.comp 0 hline.contDiffAt
    have hmax_nhds : ∀ᶠ y in 𝓝 (0 : EuclideanSpace ℝ (Fin 1)),
        piecewiseQuad a b y - φ y ≤ piecewiseQuad a b 0 - φ 0 := by
      rw [IsLocalMaxOn, IsMaxFilter, Metric.isOpen_ball.nhdsWithin_eq hx₀] at hmax
      exact hmax
    have hline_tend : Tendsto (fun t : ℝ ↦ t • e₀) (𝓝 0) (𝓝 0) := by
      have hline_cont : Continuous (fun t : ℝ ↦ t • e₀) := continuous_id.smul continuous_const
      simpa using hline_cont.tendsto 0
    have hmax_line : ∀ᶠ t in 𝓝 (0 : ℝ), piecewiseQuad a b (t • e₀) ≤ g t - g 0 := by
      refine (hline_tend.eventually hmax_nhds).mono fun t ht ↦ ?_
      have h0v : piecewiseQuad a b 0 = 0 := by simp [piecewiseQuad]
      dsimp only [g, Function.comp_apply]; rw [zero_smul]; linarith
    have hmin_g : IsLocalMin g 0 := hmax_line.mono fun t ht ↦ by
      have hnn : 0 ≤ piecewiseQuad a b (t • e₀) := by
        dsimp only [piecewiseQuad]
        split_ifs <;> positivity
      linarith
    have hg0 : deriv g 0 = 0 := hmin_g.deriv_eq_zero
    have hgrad_coord : (∇ φ 0) 0 = 0 := by
      have hfd_line : HasDerivAt (fun t : ℝ ↦ t • e₀) e₀ 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const e₀
      have hgrad_at : HasGradientAt φ (∇ φ 0) ((0 : ℝ) • e₀) := by
        rw [zero_smul]
        exact (hφ_at.differentiableAt (by norm_num)).hasGradientAt
      have hg_deriv : HasDerivAt g
          ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))) (∇ φ 0) e₀) 0 :=
        (hasGradientAt_iff_hasFDerivAt.mp hgrad_at).comp_hasDerivAt 0 hfd_line
      rw [InnerProductSpace.toDual_apply_apply] at hg_deriv
      have hinner : ⟪∇ φ 0, e₀⟫_ℝ = (∇ φ 0) 0 := by
        rw [real_inner_comm]
        simp only [e₀, EuclideanSpace.inner_single_left, map_one, one_mul]
      rw [← hinner, ← hg_deriv.deriv, hg0]
    have hpos_ev : ∀ᶠ t in 𝓝[>] 0, b * t ^ 2 ≤ g t - g 0 := by
      filter_upwards [hmax_line.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht htp
      have htp' : ¬ t ≤ 0 := not_le.mpr htp
      simpa [piecewiseQuad, e₀, single_zero_smul_apply, htp'] using ht
    have hb_le : 2 * b ≤ iteratedDeriv 2 g 0 :=
      le_iteratedDeriv_two_of_eventually_quad hg_at hg0 hpos_ev
    have ha_le : 2 * a ≤ iteratedDeriv 2 g 0 := by
      let g_neg : ℝ → ℝ := g ∘ (fun t : ℝ ↦ -t)
      have hg_neg0_at : ContDiffAt ℝ 2 g (-(0 : ℝ)) := by rw [neg_zero]; exact hg_at
      have hg_neg_at : ContDiffAt ℝ 2 g_neg 0 :=
        hg_neg0_at.comp 0 (contDiff_neg.of_le le_top).contDiffAt
      have hg_neg0 : deriv g_neg 0 = 0 := by
        have hg_deriv0 : HasDerivAt g (deriv g 0) (-(0 : ℝ)) := by
          rw [neg_zero]; exact (hg_at.differentiableAt (by norm_num)).hasDerivAt
        have hfd : deriv g_neg 0 = -(deriv g 0) := by
          simpa [g_neg] using (hg_deriv0.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))).deriv
        rw [hfd, hg0, neg_zero]
      have hneg_ev : ∀ᶠ t in 𝓝[>] 0, a * t ^ 2 ≤ g_neg t - g_neg 0 := by
        have hneg_tend : Tendsto (fun t : ℝ ↦ -t) (𝓝[>] 0) (𝓝 0) := by
          simpa using
            ((continuous_neg : Continuous fun t : ℝ ↦ -t).tendsto 0).mono_left nhdsWithin_le_nhds
        filter_upwards [hneg_tend.eventually hmax_line, self_mem_nhdsWithin] with t ht htp
        have hval : piecewiseQuad a b ((-t) • e₀) = a * t ^ 2 := by
          rw [piecewiseQuad, single_zero_smul_apply, neg_sq]
          exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot (neg_nonpos.mpr htp.le))
        dsimp only [g_neg, Function.comp_apply]; rw [neg_zero]; linarith
      have hcomp2 : iteratedDeriv 2 g_neg 0 = iteratedDeriv 2 g 0 := by
        have hc := TauCeti.iteratedDeriv_two_comp (f := g) (γ := fun t : ℝ ↦ -t) (t := 0)
          (by simpa using hg_at) contDiff_neg.contDiffAt
        have hd1 : deriv (fun t : ℝ ↦ -t) 0 = -1 := (hasDerivAt_neg (0 : ℝ)).deriv
        have hd2 : iteratedDeriv 2 (fun t : ℝ ↦ -t) 0 = 0 := by
          rw [iteratedDeriv_succ, iteratedDeriv_one,
            show deriv (fun t : ℝ ↦ -t) = fun _ ↦ (-1 : ℝ) from
              funext fun t ↦ (hasDerivAt_neg t).deriv]
          simp
        rw [hd1, hd2, neg_zero, map_zero, add_zero,
          TauCeti.fderiv_fderiv_apply_eq_smul_iteratedDeriv] at hc
        simpa [g_neg] using hc
      rw [← hcomp2]
      exact le_iteratedDeriv_two_of_eventually_quad hg_neg_at hg_neg0 hneg_ev
    have hhess_eq : TauCeti.hessianOperator φ 0 e₀ 0 = iteratedDeriv 2 g 0 := by
      have hc := TauCeti.iteratedDeriv_two_comp (f := φ) (γ := fun t : ℝ ↦ t • e₀) (t := 0)
        (by simpa using hφ_at) (contDiff_id.smul contDiff_const).contDiffAt
      have hd1 : deriv (fun t : ℝ ↦ t • e₀) 0 = e₀ := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e₀).deriv
      have hd2 : iteratedDeriv 2 (fun t : ℝ ↦ t • e₀) 0 = 0 := by
        rw [iteratedDeriv_succ, iteratedDeriv_one,
          show deriv (fun t : ℝ ↦ t • e₀) = fun _ ↦ e₀ from
            funext fun t ↦ by simpa using ((hasDerivAt_id t).smul_const e₀).deriv]
        simp
      rw [hd1, hd2, zero_smul, map_zero, add_zero] at hc
      rw [TauCeti.hessianOperator_single_apply hφ_at 0 0]
      exact hc.symm
    have hmax_le : 2 * max a b ≤ TauCeti.hessianOperator φ 0 e₀ 0 := by
      rw [hhess_eq, mul_max_of_nonneg a b (by norm_num)]
      exact max_le ha_le hb_le
    have hX_pos : 0 < TauCeti.hessianOperator φ 0 e₀ 0 := by
      have : 0 < 2 * max a b := by positivity
      linarith
    rw [invCurvatureOp1D_apply, invCurvatureOp_apply, hgrad_coord]
    norm_num
    have hdiv_le : (TauCeti.hessianOperator φ 0 e₀ 0)⁻¹ ≤ (2 * max a b)⁻¹ :=
      inv_anti₀ (by positivity) hmax_le
    rw [one_div] at hzero_le
    linarith
  · have hev : piecewiseQuad a b =ᶠ[𝓝 x₀] fun x ↦ b * ‖x‖ ^ 2 := by
      have hopen : IsOpen {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0} :=
        isOpen_Ioi.preimage (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)
      filter_upwards [hopen.mem_nhds hx0] with y hy
      simp only [piecewiseQuad, not_le.mpr hy, ↓reduceIte, hnorm_sq y]
    have hu_at : ContDiffAt ℝ 2 (piecewiseQuad a b) x₀ :=
      (hquad_cd b).contDiffAt.congr_of_eventuallyEq hev
    set ψ : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ φ y + (piecewiseQuad a b x₀ - φ x₀)
    have htouch : TauCeti.PDE.TouchesFromAboveOn Ω (piecewiseQuad a b) ψ x₀ :=
      TauCeti.PDE.touchesFromAboveOn_iff.mpr ⟨hx₀, by simp [ψ],
        Filter.Eventually.mono hmax fun y hy ↦ by dsimp only [ψ]; linarith⟩
    obtain ⟨hgrad, hhess⟩ := TauCeti.PDE.eq_gradient_and_le_hessianOperator_of_mem_upperSemijet
      Metric.isOpen_ball hu_at
      (TauCeti.PDE.mem_upperSemijet_of_touchesFromAboveOn (hφ_at.add contDiffAt_const) htouch)
    have hgrad_ψ : ∇ ψ x₀ = ∇ φ x₀ := by simp only [ψ, gradient, fderiv_add_const]
    have hhess_ψ : TauCeti.hessianOperator ψ x₀ = TauCeti.hessianOperator φ x₀ := by
      rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient,
        show ∇ ψ = ∇ φ from funext fun _ ↦ by simp only [ψ, gradient, fderiv_add_const]]
    have hgrad_u : ∇ (piecewiseQuad a b) x₀ = (2 * b) • x₀ := by
      rw [gradient, hev.fderiv_eq]
      exact hquad_grad b x₀
    have hhess_u : TauCeti.hessianOperator (piecewiseQuad a b) x₀ =
        (2 * b) • ContinuousLinearMap.id ℝ _ := by
      rw [TauCeti.hessianOperator_congr_of_eventuallyEq hev]
      exact hquad_hess b x₀
    rw [hgrad_ψ, hgrad_u] at hgrad
    rw [hhess_ψ, hhess_u] at hhess
    have h_ellip := isEllipticOpOn_iff.mp isEllipticOpOn_invCurvatureOp1D x₀ (∇ φ x₀)
      (TauCeti.hessianOperator φ x₀) ((2 * b) • ContinuousLinearMap.id ℝ _)
      hφ_at.isSelfAdjoint_hessianOperator.isSymmetric
      (fun v w ↦ by simp [real_inner_smul_left, real_inner_smul_right])
      hφ_S (by rw [mem_invCurvatureDomain1D_iff]; simp; linarith)
      hhess
    rw [hgrad] at h_ellip ⊢
    have hev_op : invCurvatureOp1D ((2 * b) • x₀) ((2 * b) • ContinuousLinearMap.id ℝ _) =
        invCurvatureOp (2 * b * x₀ 0) (2 * b) := by
      simp [invCurvatureOp1D_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single]
    linarith [h_ellip, hev_op, hpos_le x₀ hx₀ hx0]

/-- **Genuinely non-$C^2$ $USC$ joint non-vacuity witness**: on `Ω = Metric.ball 0 (1 / 4)` with
`c = 2`, the piecewise-quadratic $C^{1,1}$ functions `u(x) = x₀²` (`x₀ ≤ 0`) / `2 x₀²` (`x₀ > 0`)
and `v(x) = 3 x₀²` (`x₀ ≤ 0`) / `x₀²` (`x₀ > 0`) are not $C^2$, have non-empty upper semijet at
the kink `0`, satisfy the domain-restricted viscosity subsolution inequality for
`invCurvatureOp1D - 2 = 0`, and their midpoint `(u + v) / 2` is also a non-$C^2$ domain-restricted
viscosity subsolution. -/
theorem invCurvatureOp1D_nonC2_usc_witness :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 (1 / 4)
    let u : EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun x ↦ if x 0 ≤ 0 then (x 0) ^ 2 else 2 * (x 0) ^ 2
    let v : EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun x ↦ if x 0 ≤ 0 then 3 * (x 0) ^ 2 else (x 0) ^ 2
    ¬ ContDiffOn ℝ 2 u Ω ∧
      ¬ ContDiffOn ℝ 2 v Ω ∧
      ¬ ContDiffOn ℝ 2 (fun x ↦ (u x + v x) / 2) Ω ∧
      ((0 : EuclideanSpace ℝ (Fin 1)),
        (4 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) ∈
        TauCeti.PDE.upperSemijet Ω u 0 ∧
      IsDomainViscositySubsolutionOn invCurvatureDomain1D Ω
        (fun _ ξ X ↦ invCurvatureOp1D ξ X - 2) u ∧
      IsDomainViscositySubsolutionOn invCurvatureDomain1D Ω
        (fun _ ξ X ↦ invCurvatureOp1D ξ X - 2) v ∧
      IsDomainViscositySubsolutionOn invCurvatureDomain1D Ω
        (fun _ ξ X ↦ invCurvatureOp1D ξ X - 2) (fun x ↦ (u x + v x) / 2) := by
  intro Ω u v
  have hu_eq : u = piecewiseQuad 1 2 := funext fun x ↦ by
    by_cases h : x 0 ≤ 0 <;> simp [u, piecewiseQuad, h]
  have hv_eq : v = piecewiseQuad 3 1 := funext fun x ↦ by
    by_cases h : x 0 ≤ 0 <;> simp [v, piecewiseQuad, h]
  have hw_eq : (fun x ↦ (u x + v x) / 2) = piecewiseQuad 2 (3 / 2) := funext fun x ↦ by
    by_cases h : x 0 ≤ 0 <;> simp [u, v, piecewiseQuad, h] <;> ring
  have h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ Ω := Metric.mem_ball_self (by norm_num)
  have hcoord : ∀ x ∈ Ω, |x 0| ≤ 1 / 4 := fun x hx ↦ by
    have hx' : ‖x‖ < 1 / 4 := by simpa [Ω, Metric.mem_ball, dist_zero_right] using hx
    exact (PiLp.norm_apply_le x 0).trans hx'.le
  have hu_sub : IsDomainViscositySubsolutionOn invCurvatureDomain1D Ω
      (fun _ ξ X ↦ invCurvatureOp1D ξ X - 2) u := by
    rw [hu_eq]
    refine isDomainViscositySubsolutionOn_piecewiseQuad one_pos (by norm_num)
      (fun x hx _ ↦ ?_) (fun x hx _ ↦ ?_) (by norm_num)
    · have hx0 : (x 0) ^ 2 ≤ 1 / 16 := by nlinarith [abs_le.mp (hcoord x hx)]
      simp only [invCurvatureOp_apply]; norm_num; nlinarith
    · have hx0 : (x 0) ^ 2 ≤ 1 / 16 := by nlinarith [abs_le.mp (hcoord x hx)]
      simp only [invCurvatureOp_apply]; norm_num
      have hnum : (1 + (4 * x 0) ^ 2) ^ 2 ≤ 4 := by nlinarith
      linarith
  have hv_sub : IsDomainViscositySubsolutionOn invCurvatureDomain1D Ω
      (fun _ ξ X ↦ invCurvatureOp1D ξ X - 2) v := by
    rw [hv_eq]
    refine isDomainViscositySubsolutionOn_piecewiseQuad (by norm_num) one_pos
      (fun x hx _ ↦ ?_) (fun x hx _ ↦ ?_) (by norm_num)
    · have hx0 : (x 0) ^ 2 ≤ 1 / 16 := by nlinarith [abs_le.mp (hcoord x hx)]
      simp only [invCurvatureOp_apply]; norm_num
      have hnum : (1 + (6 * x 0) ^ 2) ^ 2 ≤ 12 := by nlinarith
      linarith
    · have hx0 : (x 0) ^ 2 ≤ 1 / 16 := by nlinarith [abs_le.mp (hcoord x hx)]
      simp only [invCurvatureOp_apply]; norm_num; nlinarith
  refine ⟨?_, ?_, ?_, ?_, hu_sub, hv_sub,
    isDomainViscositySubsolutionOn_midpoint_invCurvatureOp1D Metric.isOpen_ball 2 hu_sub hv_sub⟩
  · rw [hu_eq]
    exact not_contDiffOn_two_piecewiseQuad (by norm_num) Metric.isOpen_ball h0
  · rw [hv_eq]
    exact not_contDiffOn_two_piecewiseQuad (by norm_num) Metric.isOpen_ball h0
  · rw [hw_eq]
    exact not_contDiffOn_two_piecewiseQuad (by norm_num) Metric.isOpen_ball h0
  · rw [TauCeti.PDE.mem_upperSemijet_iff]
    refine ⟨h0, fun v w ↦ ?_, fun ε hε ↦ Filter.Eventually.of_forall fun y ↦ ?_⟩
    · simp only [ContinuousLinearMap.toLinearMap_smul, LinearMap.smul_apply,
        ContinuousLinearMap.coe_coe, ContinuousLinearMap.id_apply, real_inner_smul_left,
        real_inner_smul_right]
    · have hnorm : ‖y‖ ^ 2 = (y 0) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
      have hu0 : u 0 = 0 := by simp [u]
      have huy : u y ≤ 2 * (y 0) ^ 2 := by
        by_cases hy : y 0 ≤ 0
        · simp [u, hy]; nlinarith [sq_nonneg (y 0)]
        · simp [u, hy]
      simp only [hu0, zero_add, sub_zero, inner_zero_left, smul_apply,
        ContinuousLinearMap.id_apply, real_inner_smul_left, real_inner_self_eq_norm_sq, hnorm]
      nlinarith [sq_nonneg (y 0)]

end NonC2Witness

/-! ### Section 4: Negative Sharpness Theorems -/

section NegativeSharpness

/-- `invCurvatureOp` fails subadditivity on `ℝ × (0, ∞)` (witness `ξ = η = 1`, `X = Y = 1`). -/
theorem invCurvatureOp_not_subadditive :
    ¬ ∀ ξ η X Y : ℝ, 0 < X → 0 < Y →
      invCurvatureOp (ξ + η) (X + Y) ≤ invCurvatureOp ξ X + invCurvatureOp η Y := by
  intro h
  have h1 := h 1 1 1 1 one_pos one_pos
  simp only [invCurvatureOp_apply] at h1
  norm_num at h1

/-- `invCurvatureOp` fails convexity on the disconnected domain `{p : ℝ × ℝ | p.2 ≠ 0}`
(witness `(0, -1)` and `(0, -3)` with midpoint `(0, -2)`). -/
theorem invCurvatureOp_not_convexOn_ne_zero :
    ¬ ConvexOn ℝ {p : ℝ × ℝ | p.2 ≠ 0} (fun p ↦ invCurvatureOp p.1 p.2) := by
  intro hc
  have h1 := hc.2 (by norm_num : ((0 : ℝ), (-1 : ℝ)) ∈ {p : ℝ × ℝ | p.2 ≠ 0})
    (by norm_num : ((0 : ℝ), (-3 : ℝ)) ∈ {p : ℝ × ℝ | p.2 ≠ 0})
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [show (1 / 2 : ℝ) • ((0 : ℝ), (-1 : ℝ)) + (1 / 2 : ℝ) • ((0 : ℝ), (-3 : ℝ)) =
      ((0 : ℝ), (-2 : ℝ)) from by ext <;> simp; norm_num] at h1
  simp only [invCurvatureOp_apply, smul_eq_mul] at h1
  norm_num at h1

/-- `invCurvatureOp1D` is not globally degenerate elliptic on all symmetric operators
(witness `-id ≤ id` with `invCurvatureOp1D 0 id = 1 > -1 = invCurvatureOp1D 0 (-id)`). -/
theorem not_isEllipticOp_invCurvatureOp1D :
    ¬ IsEllipticOp (fun (_ : EuclideanSpace ℝ (Fin 1)) ↦ invCurvatureOp1D) := by
  intro h
  let idE := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
  have h1 := isEllipticOp_iff.mp h 0 0 idE (-idE)
    (fun _ _ ↦ rfl)
    (fun v w ↦ by simp [idE, inner_neg_left, inner_neg_right])
    (fun v ↦ by simp [idE, inner_neg_left])
  simp only [invCurvatureOp1D_apply, invCurvatureOp_apply, PiLp.zero_apply, idE, neg_apply,
    ContinuousLinearMap.id_apply, PiLp.neg_apply, EuclideanSpace.single] at h1
  norm_num at h1

/-- Failure of sum closure (additivity) for `invCurvatureOp1D` subsolutions: on
`Ω = Metric.ball 0 (1 / 10)`, `u(x) = v(x) = x₀ + x₀² / 2` are smooth domain-restricted viscosity
subsolutions of `invCurvatureOp1D - 5 = 0`, yet `u + v` fails to be a subsolution of both
`invCurvatureOp1D - 5 = 0` and `invCurvatureOp1D - 10 = 0`. -/
theorem not_isDomainViscositySubsolutionOn_add_invCurvatureOp1D :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 (1 / 10)
    let u : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0 + (x 0) ^ 2 / 2
    let v : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0 + (x 0) ^ 2 / 2
    IsDomainViscositySubsolutionOn invCurvatureDomain1D Ω
      (fun _ ξ X ↦ invCurvatureOp1D ξ X - 5) u ∧
    IsDomainViscositySubsolutionOn invCurvatureDomain1D Ω
      (fun _ ξ X ↦ invCurvatureOp1D ξ X - 5) v ∧
    ¬ IsDomainViscositySubsolutionOn invCurvatureDomain1D Ω
      (fun _ ξ X ↦ invCurvatureOp1D ξ X - 5) (fun x ↦ u x + v x) ∧
    ¬ IsDomainViscositySubsolutionOn invCurvatureDomain1D Ω
      (fun _ ξ X ↦ invCurvatureOp1D ξ X - 10) (fun x ↦ u x + v x) := by
  intro Ω u v
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hu_eq : u = fun x ↦ ⟪e₀, x⟫_ℝ + (1 / 2 : ℝ) * ‖x‖ ^ 2 := funext fun x ↦ by
    have hinner : ⟪e₀, x⟫_ℝ = x 0 := by simp [PiLp.inner_apply, e₀, EuclideanSpace.single]
    have hnorm : ‖x‖ ^ 2 = (x 0) ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
    simp only [u, hinner, hnorm]; ring
  have hu_cd : ContDiffOn ℝ 2 u Ω := by
    rw [hu_eq]
    have h1 : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 1) ↦ ⟪e₀, x⟫_ℝ) :=
      (innerSL ℝ e₀).contDiff.of_le le_top
    have h2 : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) := by
      rw [show (fun x : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) =
          fun x ↦ (1 / 2 : ℝ) * ⟪x, x⟫_ℝ from
        funext fun x ↦ by rw [real_inner_self_eq_norm_sq]]
      exact contDiff_const.mul (contDiff_id.inner ℝ contDiff_id)
    exact (h1.add h2).contDiffOn
  have hu_grad : ∀ x : EuclideanSpace ℝ (Fin 1), ∇ u x = e₀ + x := fun x ↦ by
    rw [hu_eq]
    have hg1 : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ ⟪e₀, y⟫_ℝ) e₀ x :=
      hasGradientAt_iff_hasFDerivAt.mpr (innerSL ℝ e₀).hasFDerivAt
    have hg2 : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) x x := by
      simpa [mul_comm, div_eq_mul_inv] using
        TauCeti.hasGradientAt_mul_norm_sq_add (E := EuclideanSpace ℝ (Fin 1)) 1 0 x
    have h2cd : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) x :=
      hg2.differentiableAt
    change ∇ ((fun y ↦ ⟪e₀, y⟫_ℝ) + fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) x = e₀ + x
    rw [TauCeti.gradient_add hg1.differentiableAt h2cd, hg1.gradient, hg2.gradient]
  have hu_hess : ∀ x : EuclideanSpace ℝ (Fin 1),
      TauCeti.hessianOperator u x = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) :=
    fun x ↦ by
      rw [← TauCeti.fderiv_gradient,
        show ∇ u = fun y ↦ e₀ + y from funext hu_grad]
      exact ((hasFDerivAt_id x).const_add e₀).fderiv
  have hu_S : ∀ x ∈ Ω, TauCeti.hessianOperator u x ∈ invCurvatureDomain1D := fun x _ ↦ by
    rw [hu_hess x, mem_invCurvatureDomain1D_iff]
    simp [EuclideanSpace.single]
  have hu_le : ∀ x ∈ Ω, invCurvatureOp1D (∇ u x) (TauCeti.hessianOperator u x) ≤ 5 :=
    fun x hx ↦ by
      rw [hu_grad x, hu_hess x, invCurvatureOp1D_apply, invCurvatureOp_apply]
      have hx' : |x 0| ≤ 1 / 10 := by
        have hb : ‖x‖ < 1 / 10 := by simpa [Ω, Metric.mem_ball, dist_zero_right] using hx
        exact (PiLp.norm_apply_le x 0).trans hb.le
      have he0 : e₀ 0 = 1 := by simp [e₀, EuclideanSpace.single]
      simp only [PiLp.add_apply, ContinuousLinearMap.id_apply]
      rw [he0]
      have hbd := abs_le.mp hx'
      have hsq : (1 + x 0) ^ 2 ≤ 121 / 100 := by nlinarith
      have hpow : (1 + (1 + x 0) ^ 2) ^ 2 ≤ 5 := by nlinarith
      norm_num [EuclideanSpace.single]
      exact hpow
  have hu_sub : IsDomainViscositySubsolutionOn invCurvatureDomain1D Ω
      (fun _ ξ X ↦ invCurvatureOp1D ξ X - 5) u :=
    isDomainViscositySubsolutionOn_invCurvatureOp1D_of_contDiffOn Metric.isOpen_ball 5
      hu_cd hu_S hu_le
  have hw_eq : (fun x ↦ u x + v x) = (2 : ℝ) • u := funext fun x ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, u, v]; ring
  have hw_cd : ContDiffOn ℝ 2 (fun x ↦ u x + v x) Ω := by
    rw [hw_eq]; exact contDiffOn_const.mul hu_cd
  have hw_grad0 : ∇ (fun x ↦ u x + v x) 0 = (2 : ℝ) • e₀ := by
    rw [hw_eq, TauCeti.gradient_const_smul, conj_trivial, hu_grad 0, add_zero]
  have hw_hess0 : TauCeti.hessianOperator (fun x ↦ u x + v x) 0 =
      (2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
    rw [← TauCeti.fderiv_gradient,
      show ∇ (fun x ↦ u x + v x) = (2 : ℝ) • ∇ u from funext fun x ↦ by
        rw [hw_eq, TauCeti.gradient_const_smul, conj_trivial]; rfl,
      show (2 : ℝ) • ∇ u = fun y ↦ (2 : ℝ) • (e₀ + y) from funext fun y ↦ by
        simp [Pi.smul_apply, hu_grad y]]
    exact (((hasFDerivAt_id (0 : EuclideanSpace ℝ (Fin 1))).const_add e₀).const_smul
      (2 : ℝ)).fderiv
  have hw_S0 : TauCeti.hessianOperator (fun x ↦ u x + v x) 0 ∈ invCurvatureDomain1D := by
    rw [hw_hess0, mem_invCurvatureDomain1D_iff]
    simp [EuclideanSpace.single]
  have hw_val0 : invCurvatureOp1D (∇ (fun x ↦ u x + v x) 0)
      (TauCeti.hessianOperator (fun x ↦ u x + v x) 0) = 25 / 2 := by
    rw [hw_grad0, hw_hess0, invCurvatureOp1D_apply, invCurvatureOp_apply]
    simp [e₀, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single]
    norm_num
  have h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ Ω := Metric.mem_ball_self (by norm_num)
  have hmax0 : IsLocalMaxOn (fun x ↦ (u x + v x) - (u x + v x)) Ω 0 := by
    simp [IsLocalMaxOn, IsMaxFilter]
  refine ⟨hu_sub, hu_sub, fun h5 ↦ ?_, fun h10 ↦ ?_⟩
  · have hle := (isDomainViscositySubsolutionOn_iff.mp h5).2 0 h0
      (fun x ↦ u x + v x) hw_cd hw_S0 hmax0
    rw [hw_val0] at hle
    norm_num at hle
  · have hle := (isDomainViscositySubsolutionOn_iff.mp h10).2 0 h0
      (fun x ↦ u x + v x) hw_cd hw_S0 hmax0
    rw [hw_val0] at hle
    norm_num at hle

/-- `invCurvatureOp1D` is strictly positive on `invCurvatureDomain1D`. -/
theorem invCurvatureOp1D_pos_of_mem_domain (ξ : EuclideanSpace ℝ (Fin 1))
    {X : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)}
    (hX : X ∈ invCurvatureDomain1D) :
    0 < invCurvatureOp1D ξ X := by
  rw [mem_invCurvatureDomain1D_iff] at hX
  rw [invCurvatureOp1D_apply, invCurvatureOp_apply]
  positivity

/-- For `c ≤ 0` and nonempty `Ω`, no $C^2$ function with Hessian in `invCurvatureDomain1D`
can satisfy `invCurvatureOp1D (∇ u x) (hessianOperator u x) ≤ c` on `Ω` (showing `c > 0` is
necessary for non-vacuity). -/
theorem not_exists_contDiffOn_invCurvatureOp1D_subsolution_nonpos
    {Ω : Set (EuclideanSpace ℝ (Fin 1))} (hΩ_ne : Ω.Nonempty) {c : ℝ} (hc : c ≤ 0) :
    ¬ ∃ u : EuclideanSpace ℝ (Fin 1) → ℝ,
      ContDiffOn ℝ 2 u Ω ∧
        (∀ x ∈ Ω, TauCeti.hessianOperator u x ∈ invCurvatureDomain1D) ∧
        (∀ x ∈ Ω, invCurvatureOp1D (∇ u x) (TauCeti.hessianOperator u x) ≤ c) := by
  rintro ⟨u, -, hu_S, hu_le⟩
  obtain ⟨x, hx⟩ := hΩ_ne
  linarith [invCurvatureOp1D_pos_of_mem_domain (∇ u x) (hu_S x hx), hu_le x hx]

end NegativeSharpness

end Papers.arxiv_2508_17106

end
