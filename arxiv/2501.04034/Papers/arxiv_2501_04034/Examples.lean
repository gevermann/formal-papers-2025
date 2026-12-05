module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad S. Alkousa, Belal A. Alashqar,
   Fedor S. Stonyakin, Tarek Nabhani, Seydamet S. Ablaev, "Mirror Descent Methods with Weighting
   Scheme for Outputs for Constrained Variational Inequality Problems", arXiv:2501.04034,
   https://arxiv.org/abs/2501.04034. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.Order.SaddlePoint
public import Papers.arxiv_2501_04034.Defs

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Convex.Strong

/-!
# Special Cases and Numerical Example Operators for Variational Inequalities

Formalization of the special-case variational inequality reductions from Section 3 and the
Euclidean prox-setup and test operators from Section 5 of Alkousa, Alashqar, Stonyakin,
Nabhani, and Ablaev (`arXiv:2501.04034`).

## Main declarations

- `isMinOn_iff_isStampacchiaVISol_fderiv`, `mem_and_isMinOn_iff_isStampacchiaVISol_fderiv`:
  convex minimization equivalence with Stampacchia variational inequalities.
- `saddleOp`, `isSaddlePointOn_iff_isStampacchiaVISol_saddleOp`: variational inequality
  reduction for convex–concave saddle points on `Q₁ ×ˢ Q₂`.
- `fixedPointOp`, `isStampacchiaVISol_univ_fixedPointOp_iff`: equivalence between fixed points
  and Stampacchia variational inequalities on `Set.univ`.
- `euclideanProx`, `strongConvexOn_euclideanProx`, `bregmanDivergence_euclideanProx_le_two`,
  `euclideanUnitInit`: Euclidean prox-structure and unit-ball bounds.
- `ex1Op`, `ex3Op`, `hpHardOp`: test operators with continuity, monotonicity (`δ = 0`), unit-ball
  bounds, and zero-solution certificates for `hpHardOp` at `q = 0`.

## Source correspondence

Read against `main_old.tex` (`arXiv:2501.04034`):
- Section 3 (`\label{ex:minproblem}`,
  lines 158–181); Section 5 (`\label{sect_numerical}`, lines 910–950).

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped InnerProductSpace Matrix Topology

namespace Papers.arxiv_2501_04034

section MinimizationExample

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Variational inequality characterization of constrained convex minimization: for `f` convex
on `Q` and Fréchet differentiable at `xStar ∈ Q`, `xStar` minimizes `f` on `Q` if and only if
`xStar` solves `IsStampacchiaVISol Q (fderiv ℝ f) xStar`. -/
theorem isMinOn_iff_isStampacchiaVISol_fderiv {Q : Set E} {f : E → ℝ} {xStar : E}
    (hf : ConvexOn ℝ Q f) (hdiff : DifferentiableAt ℝ f xStar) (hxStar : xStar ∈ Q) :
    IsMinOn f Q xStar ↔ IsStampacchiaVISol Q (fderiv ℝ f) xStar := by
  rw [isStampacchiaVISol_iff]
  constructor
  · intro hmin
    refine ⟨hxStar, fun x hx ↦ ?_⟩
    let g : ℝ → ℝ := fun t ↦ f (xStar + t • (x - xStar))
    have hline : HasDerivAt (fun t : ℝ ↦ xStar + t • (x - xStar)) (x - xStar) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t • (x - xStar)) ((1 : ℝ) • (x - xStar)) 0 :=
        (hasDerivAt_id (0 : ℝ)).smul_const (x - xStar)
      simpa only [one_smul] using h1.const_add xStar
    have hg := hdiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
    have hgs := (hasDerivAt_iff_tendsto_slope_left_right.mp hg).2
    have hnn : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 ≤ slope g 0 t := by
      refine mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ ?_
      have hmem := hf.1.add_smul_sub_mem hxStar hx (Ioo_subset_Icc_self ht)
      simp only [slope_def_field, g, sub_zero, zero_smul, add_zero]
      exact div_nonneg (sub_nonneg.mpr (hmin hmem)) ht.1.le
    have hge : 0 ≤ fderiv ℝ f xStar (x - xStar) := ge_of_tendsto hgs hnn
    rw [show xStar - x = -(x - xStar) by abel, map_neg]
    linarith
  · intro hvi x hx
    change f xStar ≤ f x
    have htan := (strongConvexOn_zero.mpr hf).add_add_le_of_hasFDerivWithinAt hxStar hx
      hdiff.hasFDerivAt.hasFDerivWithinAt
    have hle := hvi.2 x hx
    rw [show x - xStar = -(xStar - x) by abel, map_neg] at htan
    linarith

/-- Joint membership and minimization equivalence with `IsStampacchiaVISol Q (fderiv ℝ f)` when
`f` is convex and Fréchet differentiable on `Q`. -/
theorem mem_and_isMinOn_iff_isStampacchiaVISol_fderiv {Q : Set E} {f : E → ℝ} {xStar : E}
    (hf : ConvexOn ℝ Q f) (hdiff : ∀ x ∈ Q, DifferentiableAt ℝ f x) :
    (xStar ∈ Q ∧ IsMinOn f Q xStar) ↔ IsStampacchiaVISol Q (fderiv ℝ f) xStar :=
  ⟨fun ⟨hx, hmin⟩ ↦ (isMinOn_iff_isStampacchiaVISol_fderiv hf (hdiff xStar hx) hx).mp hmin,
    fun hvi ↦
      let hx : xStar ∈ Q := (isStampacchiaVISol_iff.mp hvi).1
      ⟨hx, (isMinOn_iff_isStampacchiaVISol_fderiv hf (hdiff xStar hx) hx).mpr hvi⟩⟩

end MinimizationExample

section SaddlePointExample

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

/-- Saddle-point variational inequality operator `(u, v) ↦ (D_u f(u, v), -D_v f(u, v))`. -/
noncomputable def saddleOp (f : E₁ → E₂ → ℝ) (p : E₁ × E₂) : StrongDual ℝ (E₁ × E₂) :=
  (fderiv ℝ (fun x ↦ f x p.2) p.1).comp (ContinuousLinearMap.fst ℝ E₁ E₂) -
    (fderiv ℝ (fun y ↦ f p.1 y) p.2).comp (ContinuousLinearMap.snd ℝ E₁ E₂)

/-- Definitional unfolding of `saddleOp`. -/
theorem saddleOp_def (f : E₁ → E₂ → ℝ) (p : E₁ × E₂) :
    saddleOp f p =
      (fderiv ℝ (fun x ↦ f x p.2) p.1).comp (ContinuousLinearMap.fst ℝ E₁ E₂) -
        (fderiv ℝ (fun y ↦ f p.1 y) p.2).comp (ContinuousLinearMap.snd ℝ E₁ E₂) :=
  (rfl)

/-- Pointwise evaluation of `saddleOp`. -/
@[simp, grind =]
theorem saddleOp_apply (f : E₁ → E₂ → ℝ) (p d : E₁ × E₂) :
    saddleOp f p d =
      fderiv ℝ (fun x ↦ f x p.2) p.1 d.1 - fderiv ℝ (fun y ↦ f p.1 y) p.2 d.2 := by
  simp [saddleOp_def, sub_apply]

/-- Pointwise variational inequality characterization of convex–concave saddle points: for
`uStar ∈ Q₁` and `vStar ∈ Q₂`, `(uStar, vStar)` is a saddle point on `Q₁ ×ˢ Q₂` iff it solves
`IsStampacchiaVISol (Q₁ ×ˢ Q₂) (saddleOp f) (uStar, vStar)`. -/
theorem isSaddlePointOn_iff_isStampacchiaVISol_saddleOp_at {Q₁ : Set E₁} {Q₂ : Set E₂}
    {f : E₁ → E₂ → ℝ} {uStar : E₁} {vStar : E₂}
    (hconv : ConvexOn ℝ Q₁ (fun u ↦ f u vStar)) (hconc : ConcaveOn ℝ Q₂ (fun v ↦ f uStar v))
    (hdu : DifferentiableAt ℝ (fun u ↦ f u vStar) uStar)
    (hdv : DifferentiableAt ℝ (fun v ↦ f uStar v) vStar)
    (huStar : uStar ∈ Q₁) (hvStar : vStar ∈ Q₂) :
    IsSaddlePointOn Q₁ Q₂ f uStar vStar ↔
      IsStampacchiaVISol (Q₁ ×ˢ Q₂) (saddleOp f) (uStar, vStar) := by
  have hconc_neg : ConvexOn ℝ Q₂ (fun v ↦ -f uStar v) := hconc.neg
  have hfneg : fderiv ℝ (fun v ↦ -f uStar v) vStar = -fderiv ℝ (fun v ↦ f uStar v) vStar :=
    fderiv_neg
  constructor
  · intro hsad
    have hvi_u := (isMinOn_iff_isStampacchiaVISol_fderiv hconv hdu huStar).mp
      fun u hu ↦ hsad u hu vStar hvStar
    have hvi_v := (isMinOn_iff_isStampacchiaVISol_fderiv hconc_neg hdv.neg hvStar).mp
      fun v hv ↦ neg_le_neg (hsad uStar huStar v hv)
    rw [isStampacchiaVISol_iff] at hvi_u hvi_v ⊢
    refine ⟨⟨huStar, hvStar⟩, fun p hp ↦ ?_⟩
    have hu_le := hvi_u.2 p.1 hp.1
    have hv_le := hvi_v.2 p.2 hp.2
    rw [hfneg, neg_apply] at hv_le
    rw [saddleOp_apply]
    change fderiv ℝ (fun x ↦ f x vStar) uStar (uStar - p.1) -
      fderiv ℝ (fun y ↦ f uStar y) vStar (vStar - p.2) ≤ 0
    linarith
  · intro hvi u hu v hv
    rw [isStampacchiaVISol_iff] at hvi
    have hvi_u : IsStampacchiaVISol Q₁ (fderiv ℝ (fun x ↦ f x vStar)) uStar := by
      rw [isStampacchiaVISol_iff]
      refine ⟨huStar, fun x hx ↦ ?_⟩
      simpa only [saddleOp_apply, Prod.fst_sub, Prod.snd_sub, sub_self, map_zero, sub_zero] using
        hvi.2 (x, vStar) ⟨hx, hvStar⟩
    have hvi_v : IsStampacchiaVISol Q₂ (fderiv ℝ (fun y ↦ -f uStar y)) vStar := by
      rw [isStampacchiaVISol_iff]
      refine ⟨hvStar, fun y hy ↦ ?_⟩
      rw [hfneg, neg_apply]
      simpa only [saddleOp_apply, Prod.fst_sub, Prod.snd_sub, sub_self, map_zero, zero_sub] using
        hvi.2 (uStar, y) ⟨huStar, hy⟩
    have hmin_u := (isMinOn_iff_isStampacchiaVISol_fderiv hconv hdu huStar).mpr hvi_u
    have hmin_v := (isMinOn_iff_isStampacchiaVISol_fderiv hconc_neg hdv.neg hvStar).mpr hvi_v
    have hv_le : -f uStar vStar ≤ -f uStar v := hmin_v hv
    exact (by linarith : f uStar v ≤ f uStar vStar).trans (hmin_u hu)

/-- Variational inequality characterization of convex–concave saddle points on `Q₁ ×ˢ Q₂` for
a jointly Fréchet differentiable bifunction `f`. -/
theorem isSaddlePointOn_iff_isStampacchiaVISol_saddleOp {Q₁ : Set E₁} {Q₂ : Set E₂}
    {f : E₁ → E₂ → ℝ} {uStar : E₁} {vStar : E₂}
    (hconv : ∀ v ∈ Q₂, ConvexOn ℝ Q₁ (fun u ↦ f u v))
    (hconc : ∀ u ∈ Q₁, ConcaveOn ℝ Q₂ (fun v ↦ f u v))
    (hdiff : ∀ p ∈ Q₁ ×ˢ Q₂, DifferentiableAt ℝ (fun q : E₁ × E₂ ↦ f q.1 q.2) p)
    (huStar : uStar ∈ Q₁) (hvStar : vStar ∈ Q₂) :
    IsSaddlePointOn Q₁ Q₂ f uStar vStar ↔
      IsStampacchiaVISol (Q₁ ×ˢ Q₂) (saddleOp f) (uStar, vStar) := by
  have hp := hdiff (uStar, vStar) ⟨huStar, hvStar⟩
  have hdu : HasFDerivAt ((fun q : E₁ × E₂ ↦ f q.1 q.2) ∘ fun u : E₁ ↦ (u, vStar)) _ uStar :=
    hp.hasFDerivAt.comp uStar (hasFDerivAt_prodMk_left uStar vStar)
  have hdv : HasFDerivAt ((fun q : E₁ × E₂ ↦ f q.1 q.2) ∘ fun v : E₂ ↦ (uStar, v)) _ vStar :=
    hp.hasFDerivAt.comp vStar (hasFDerivAt_prodMk_right uStar vStar)
  exact isSaddlePointOn_iff_isStampacchiaVISol_saddleOp_at
    (hconv vStar hvStar) (hconc uStar huStar) hdu.differentiableAt hdv.differentiableAt
    huStar hvStar

end SaddlePointExample

section FixedPointExample

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Any point where `F xStar = 0` solves the Stampacchia variational inequality on `Set.univ`. -/
theorem isStampacchiaVISol_univ_of_eq_zero {F : E → StrongDual ℝ E} {xStar : E}
    (hF : F xStar = 0) : IsStampacchiaVISol Set.univ F xStar := by
  rw [isStampacchiaVISol_iff]
  exact ⟨Set.mem_univ xStar, fun x _ ↦ by simp [hF]⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Variational inequality operator `x ↦ ⟪x - T x, ·⟫_ℝ` for a fixed-point problem `T x = x`. -/
noncomputable def fixedPointOp (T : H → H) (x : H) : StrongDual ℝ H := innerSL ℝ (x - T x)

/-- Definitional unfolding of `fixedPointOp`. -/
theorem fixedPointOp_def (T : H → H) (x : H) : fixedPointOp T x = innerSL ℝ (x - T x) := (rfl)

/-- Pointwise evaluation of `fixedPointOp`. -/
@[simp, grind =]
theorem fixedPointOp_apply (T : H → H) (x y : H) : fixedPointOp T x y = ⟪x - T x, y⟫_ℝ := (rfl)

/-- On a Hilbert space `H`, `fixedPointOp T x` agrees with `InnerProductSpace.toDual ℝ H`. -/
theorem fixedPointOp_eq_toDual [CompleteSpace H] (T : H → H) (x : H) :
    fixedPointOp T x = InnerProductSpace.toDual ℝ H (x - T x) :=
  ContinuousLinearMap.ext fun _ ↦ rfl

/-- If `T xStar = xStar`, then `fixedPointOp T xStar = 0`. -/
theorem fixedPointOp_eq_zero_of_eq {T : H → H} {xStar : H} (h : T xStar = xStar) :
    fixedPointOp T xStar = 0 := by
  simp [fixedPointOp_def, h]

/-- Unconstrained equivalence between fixed points of `T` and solutions of the Stampacchia
variational inequality for `fixedPointOp T` on `Set.univ`. -/
theorem isStampacchiaVISol_univ_fixedPointOp_iff {T : H → H} {xStar : H} :
    IsStampacchiaVISol Set.univ (fixedPointOp T) xStar ↔ T xStar = xStar := by
  constructor
  · intro hvi
    rw [isStampacchiaVISol_iff] at hvi
    have hle := hvi.2 (T xStar) (Set.mem_univ (T xStar))
    rw [fixedPointOp_apply, real_inner_self_eq_norm_sq] at hle
    have hnorm : ‖xStar - T xStar‖ = 0 := by nlinarith [norm_nonneg (xStar - T xStar)]
    exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm)).symm
  · intro h
    exact isStampacchiaVISol_univ_of_eq_zero (fixedPointOp_eq_zero_of_eq h)

/-- Hilbert-space version of `isStampacchiaVISol_univ_fixedPointOp_iff` via `toDual`. -/
theorem isStampacchiaVISol_univ_toDual_sub_iff [CompleteSpace H] {T : H → H} {xStar : H} :
    IsStampacchiaVISol Set.univ (fun x ↦ InnerProductSpace.toDual ℝ H (x - T x)) xStar ↔
      T xStar = xStar := by
  have heq : (fun x ↦ InnerProductSpace.toDual ℝ H (x - T x)) = fixedPointOp T := by
    ext x y; rfl
  rw [heq]
  exact isStampacchiaVISol_univ_fixedPointOp_iff

end FixedPointExample

section EuclideanSetup

/-- Standard Euclidean prox-function `ψ(x) = (1 / 2) * ‖x‖ ^ 2` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def euclideanProx (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ‖x‖ ^ 2

/-- Definitional unfolding of `euclideanProx`. -/
theorem euclideanProx_def (n : ℕ) :
    euclideanProx n = fun x : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 := (rfl)

/-- Pointwise evaluation of `euclideanProx`. -/
@[simp, grind =]
theorem euclideanProx_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    euclideanProx n x = (1 / 2 : ℝ) * ‖x‖ ^ 2 := (rfl)

/-- `euclideanProx n` is `1`-strongly convex on any convex set `Q`. -/
theorem strongConvexOn_euclideanProx {n : ℕ} {Q : Set (EuclideanSpace ℝ (Fin n))}
    (hQ : Convex ℝ Q) : StrongConvexOn Q 1 (euclideanProx n) := by
  rw [euclideanProx_def]; exact Optimization.strongConvexOn_half_norm_sq hQ

/-- Explicit formula `D_ψ(x, y) = (1 / 2) * ‖x - y‖ ^ 2` for `euclideanProx`. -/
theorem bregmanDivergence_euclideanProx {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    bregmanDivergence (euclideanProx n) x y = (1 / 2 : ℝ) * ‖x - y‖ ^ 2 := by
  rw [euclideanProx_def, bregmanDivergence_half_norm_sq]

/-- Diameter bound `‖x - y‖ ≤ 2` on the closed unit ball in `EuclideanSpace ℝ (Fin n)`. -/
theorem norm_sub_le_two_of_mem_closedBall {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) : ‖x - y‖ ≤ 2 :=
  (norm_sub_le x y).trans <| by
    linarith [mem_closedBall_zero_iff.mp hx, mem_closedBall_zero_iff.mp hy]

/-- Uniform Bregman divergence bound `D_ψ(x, y) ≤ 2` on the closed unit ball. -/
theorem bregmanDivergence_euclideanProx_le_two {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :
    bregmanDivergence (euclideanProx n) x y ≤ 2 := by
  rw [bregmanDivergence_euclideanProx]
  have hnorm := norm_sub_le_two_of_mem_closedBall hx hy
  nlinarith [norm_nonneg (x - y)]

/-- Unit-sphere diagonal starting point `(n⁻¹/², ..., n⁻¹/²) ∈ EuclideanSpace ℝ (Fin n)`. -/
noncomputable def euclideanUnitInit (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun _ ↦ (Real.sqrt n)⁻¹)

/-- Definitional unfolding of `euclideanUnitInit`. -/
theorem euclideanUnitInit_def (n : ℕ) :
    euclideanUnitInit n = WithLp.toLp 2 (fun _ ↦ (Real.sqrt n)⁻¹) := (rfl)

/-- Coordinatewise evaluation of `euclideanUnitInit`. -/
@[simp, grind =]
theorem euclideanUnitInit_apply (n : ℕ) (i : Fin n) :
    euclideanUnitInit n i = (Real.sqrt n)⁻¹ := (rfl)

/-- For `1 ≤ n`, `euclideanUnitInit n` has Euclidean norm `1`. -/
theorem norm_euclideanUnitInit {n : ℕ} (hn : 1 ≤ n) : ‖euclideanUnitInit n‖ = 1 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : ‖euclideanUnitInit n‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [euclideanUnitInit_apply, inv_pow, Real.sq_sqrt hn_pos.le, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ hn_pos.ne'
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_one]

/-- For `1 ≤ n`, `euclideanUnitInit n` belongs to `Metric.closedBall 0 1`. -/
theorem euclideanUnitInit_mem_closedBall {n : ℕ} (hn : 1 ≤ n) :
    euclideanUnitInit n ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
  rw [mem_closedBall_zero_iff, norm_euclideanUnitInit hn]

end EuclideanSetup

section NumericalExamples

private lemma sq_add_sin_sub_mul_nonneg (a b : ℝ) :
    0 ≤ (a - b) ^ 2 + (Real.sin a - Real.sin b) * (a - b) := by
  have hmul : |(Real.sin a - Real.sin b) * (a - b)| ≤ (a - b) ^ 2 := by
    calc
      |(Real.sin a - Real.sin b) * (a - b)|
          = |Real.sin a - Real.sin b| * |a - b| := abs_mul _ _
      _ ≤ |a - b| * |a - b| :=
        mul_le_mul_of_nonneg_right (Real.abs_sin_sub_sin_le a b) (abs_nonneg _)
      _ = (a - b) ^ 2 := by rw [← sq, sq_abs]
  linarith [(abs_le.mp hmul).1]

private lemma sin_sq_le_sq (u : ℝ) : Real.sin u ^ 2 ≤ u ^ 2 :=
  sq_le_sq.mpr (Real.abs_sin_le_abs (x := u))

private lemma inner_toLp_fin2 (a b : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    ⟪WithLp.toLp 2 ![a, b], y⟫_ℝ = a * y 0 + b * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  change y 0 * a + y 1 * b = a * y 0 + b * y 1; ring

private lemma inner_toLp_fin3 (a b c : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    ⟪WithLp.toLp 2 ![a, b, c], y⟫_ℝ = a * y 0 + b * y 1 + c * y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  change y 0 * a + y 1 * b + y 2 * c = a * y 0 + b * y 1 + c * y 2; ring

private lemma norm_toLp_fin2_sq (a b : ℝ) : ‖WithLp.toLp 2 ![a, b]‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; rfl

private lemma norm_toLp_fin3_sq (a b c : ℝ) :
    ‖WithLp.toLp 2 ![a, b, c]‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; rfl

/-- Two-dimensional test operator `F(x₁, x₂) = (2 x₁ + 2 x₂ + sin x₁, -2 x₁ + 2 x₂ + sin x₂)`
paired into `StrongDual ℝ (EuclideanSpace ℝ (Fin 2))`. -/
noncomputable def ex1Op (x : EuclideanSpace ℝ (Fin 2)) :
    StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
  InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
    (WithLp.toLp 2 ![2 * x 0 + 2 * x 1 + Real.sin (x 0), -2 * x 0 + 2 * x 1 + Real.sin (x 1)])

/-- Definitional unfolding of `ex1Op`. -/
theorem ex1Op_def :
    ex1Op = fun x : EuclideanSpace ℝ (Fin 2) ↦
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
        (WithLp.toLp 2
          ![2 * x 0 + 2 * x 1 + Real.sin (x 0), -2 * x 0 + 2 * x 1 + Real.sin (x 1)]) :=
  (rfl)

/-- Pointwise evaluation of `ex1Op`. -/
@[simp, grind =]
theorem ex1Op_apply (x y : EuclideanSpace ℝ (Fin 2)) :
    ex1Op x y =
      (2 * x 0 + 2 * x 1 + Real.sin (x 0)) * y 0 +
        (-2 * x 0 + 2 * x 1 + Real.sin (x 1)) * y 1 := by
  rw [ex1Op_def, InnerProductSpace.toDual_apply_apply, inner_toLp_fin2]

/-- Continuity of `ex1Op` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem continuous_ex1Op : Continuous ex1Op := by
  rw [ex1Op_def]
  refine (InnerProductSpace.toDual ℝ _).continuous.comp
    ((PiLp.lipschitzWith_toLp 2 (fun _ : Fin 2 ↦ ℝ)).continuous.comp (continuous_pi fun i ↦ ?_))
  have hc (k : Fin 2) : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x k) :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).continuous
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · change Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ 2 * x 0 + 2 * x 1 + Real.sin (x 0)
    exact ((continuous_const.mul (hc 0)).add (continuous_const.mul (hc 1))).add
      (Real.continuous_sin.comp (hc 0))
  · obtain rfl : j = 0 := Subsingleton.elim j 0
    change Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ -2 * x 0 + 2 * x 1 + Real.sin (x 1)
    exact ((continuous_const.mul (hc 0)).add (continuous_const.mul (hc 1))).add
      (Real.continuous_sin.comp (hc 1))

/-- Strong monotonicity (`1`-strong monotonicity) of `ex1Op`. -/
theorem ex1Op_strongMonotone (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖y - x‖ ^ 2 ≤ (ex1Op y - ex1Op x) (y - x) := by
  have hnorm : ‖y - x‖ ^ 2 = (y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [PiLp.sub_apply]
  have hpair : (ex1Op y - ex1Op x) (y - x) =
      (2 * (y 0 - x 0) ^ 2 + (Real.sin (y 0) - Real.sin (x 0)) * (y 0 - x 0)) +
        (2 * (y 1 - x 1) ^ 2 + (Real.sin (y 1) - Real.sin (x 1)) * (y 1 - x 1)) := by
    simp only [sub_apply, ex1Op_apply, PiLp.sub_apply]; ring
  rw [hnorm, hpair]
  linarith [sq_add_sin_sub_mul_nonneg (y 0) (x 0), sq_add_sin_sub_mul_nonneg (y 1) (x 1)]

/-- Monotonicity (`δ = 0`) of `ex1Op` on `Set.univ`. -/
theorem isDeltaMonotoneOn_ex1Op : IsDeltaMonotoneOn Set.univ 0 ex1Op := by
  rw [isDeltaMonotoneOn_iff]
  intro x _ y _
  rw [neg_zero]
  exact (sq_nonneg ‖y - x‖).trans (ex1Op_strongMonotone x y)

/-- Explicit operator norm bound `2 * √2 + 1` for `ex1Op` on the closed unit ball in `ℝ²`. -/
theorem isBoundedOpOn_ex1Op :
    IsBoundedOpOn (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) (2 * Real.sqrt 2 + 1)
      ex1Op := by
  rw [isBoundedOpOn_iff]
  intro x hx
  have hx_sq : x 0 ^ 2 + x 1 ^ 2 ≤ 1 := by
    have h := pow_le_pow_left₀ (norm_nonneg x) (mem_closedBall_zero_iff.mp hx) 2
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at h
    simpa only [one_pow] using h
  let linVec : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 ![2 * x 0 + 2 * x 1, -2 * x 0 + 2 * x 1]
  let sinVec : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.sin (x 0), Real.sin (x 1)]
  have hex : ex1Op x = InnerProductSpace.toDual ℝ _ (linVec + sinVec) := by
    ext y
    rw [ex1Op_apply, InnerProductSpace.toDual_apply_apply, inner_add_left,
      inner_toLp_fin2, inner_toLp_fin2]
    ring
  have hlin : ‖linVec‖ ≤ 2 * Real.sqrt 2 := by
    have h8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
      rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by norm_num)]
    refine h8 ▸ Real.le_sqrt_of_sq_le ?_
    rw [norm_toLp_fin2_sq]; nlinarith
  have hsin : ‖sinVec‖ ≤ 1 := by
    refine Real.sqrt_one ▸ Real.le_sqrt_of_sq_le ?_
    rw [norm_toLp_fin2_sq]; linarith [sin_sq_le_sq (x 0), sin_sq_le_sq (x 1)]
  rw [hex, (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).norm_map]
  exact (norm_add_le linVec sinVec).trans (add_le_add hlin hsin)

/-- Three-dimensional test operator parameterized by `(r, s, t) : ℝ`:
`(x₁ - s x₂ + t x₃ + sin x₁, x₂ - r x₃ + s x₁ + sin x₂, x₃ - t x₁ + r x₂ + sin x₃)`
paired into `StrongDual ℝ (EuclideanSpace ℝ (Fin 3))`. -/
noncomputable def ex3Op (r s t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    StrongDual ℝ (EuclideanSpace ℝ (Fin 3)) :=
  InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))
    (WithLp.toLp 2 ![x 0 - s * x 1 + t * x 2 + Real.sin (x 0),
      x 1 - r * x 2 + s * x 0 + Real.sin (x 1),
      x 2 - t * x 0 + r * x 1 + Real.sin (x 2)])

/-- Definitional unfolding of `ex3Op`. -/
theorem ex3Op_def (r s t : ℝ) :
    ex3Op r s t = fun x : EuclideanSpace ℝ (Fin 3) ↦
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))
        (WithLp.toLp 2 ![x 0 - s * x 1 + t * x 2 + Real.sin (x 0),
          x 1 - r * x 2 + s * x 0 + Real.sin (x 1),
          x 2 - t * x 0 + r * x 1 + Real.sin (x 2)]) :=
  (rfl)

/-- Pointwise evaluation of `ex3Op`. -/
@[simp, grind =]
theorem ex3Op_apply (r s t : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) :
    ex3Op r s t x y =
      (x 0 - s * x 1 + t * x 2 + Real.sin (x 0)) * y 0 +
        (x 1 - r * x 2 + s * x 0 + Real.sin (x 1)) * y 1 +
        (x 2 - t * x 0 + r * x 1 + Real.sin (x 2)) * y 2 := by
  rw [ex3Op_def, InnerProductSpace.toDual_apply_apply, inner_toLp_fin3]

/-- Continuity of `ex3Op r s t` on `EuclideanSpace ℝ (Fin 3)` for all `r, s, t : ℝ`. -/
theorem continuous_ex3Op (r s t : ℝ) : Continuous (ex3Op r s t) := by
  rw [ex3Op_def]
  refine (InnerProductSpace.toDual ℝ _).continuous.comp
    ((PiLp.lipschitzWith_toLp 2 (fun _ : Fin 3 ↦ ℝ)).continuous.comp (continuous_pi fun i ↦ ?_))
  have hc (k : Fin 3) : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ x k) :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).continuous
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · change Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0 - s * x 1 + t * x 2 + Real.sin (x 0)
    exact (((hc 0).sub (continuous_const.mul (hc 1))).add (continuous_const.mul (hc 2))).add
      (Real.continuous_sin.comp (hc 0))
  · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
    · change Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦
        x 1 - r * x 2 + s * x 0 + Real.sin (x 1)
      exact (((hc 1).sub (continuous_const.mul (hc 2))).add (continuous_const.mul (hc 0))).add
        (Real.continuous_sin.comp (hc 1))
    · obtain rfl : k = 0 := Subsingleton.elim k 0
      change Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦
        x 2 - t * x 0 + r * x 1 + Real.sin (x 2)
      exact (((hc 2).sub (continuous_const.mul (hc 0))).add (continuous_const.mul (hc 1))).add
        (Real.continuous_sin.comp (hc 2))

/-- Monotonicity (`δ = 0`) of `ex3Op r s t` on `Set.univ` for all `r, s, t : ℝ`. -/
theorem isDeltaMonotoneOn_ex3Op (r s t : ℝ) : IsDeltaMonotoneOn Set.univ 0 (ex3Op r s t) := by
  rw [isDeltaMonotoneOn_iff]
  intro x _ y _
  rw [neg_zero]
  have hpair : (ex3Op r s t y - ex3Op r s t x) (y - x) =
      ((y 0 - x 0) ^ 2 + (Real.sin (y 0) - Real.sin (x 0)) * (y 0 - x 0)) +
        ((y 1 - x 1) ^ 2 + (Real.sin (y 1) - Real.sin (x 1)) * (y 1 - x 1)) +
        ((y 2 - x 2) ^ 2 + (Real.sin (y 2) - Real.sin (x 2)) * (y 2 - x 2)) := by
    simp only [sub_apply, ex3Op_apply, PiLp.sub_apply]; ring
  rw [hpair]
  linarith [sq_add_sin_sub_mul_nonneg (y 0) (x 0), sq_add_sin_sub_mul_nonneg (y 1) (x 1),
    sq_add_sin_sub_mul_nonneg (y 2) (x 2)]

/-- Explicit operator norm bound `√(1 + r ^ 2 + s ^ 2 + t ^ 2) + 1` for `ex3Op r s t` on the
closed unit ball in `ℝ³`. -/
theorem isBoundedOpOn_ex3Op (r s t : ℝ) :
    IsBoundedOpOn (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (Real.sqrt (1 + r ^ 2 + s ^ 2 + t ^ 2) + 1) (ex3Op r s t) := by
  rw [isBoundedOpOn_iff]
  intro x hx
  have hx_sq : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ 1 := by
    have h := pow_le_pow_left₀ (norm_nonneg x) (mem_closedBall_zero_iff.mp hx) 2
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at h
    simpa only [one_pow] using h
  let linVec : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 ![x 0 - s * x 1 + t * x 2, x 1 - r * x 2 + s * x 0, x 2 - t * x 0 + r * x 1]
  let sinVec : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 ![Real.sin (x 0), Real.sin (x 1), Real.sin (x 2)]
  have hex : ex3Op r s t x = InnerProductSpace.toDual ℝ _ (linVec + sinVec) := by
    ext y
    rw [ex3Op_apply, InnerProductSpace.toDual_apply_apply, inner_add_left,
      inner_toLp_fin3, inner_toLp_fin3]
    ring
  have hlin : ‖linVec‖ ≤ Real.sqrt (1 + r ^ 2 + s ^ 2 + t ^ 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [norm_toLp_fin3_sq]
    have hid :
        (x 0 - s * x 1 + t * x 2) ^ 2 + (x 1 - r * x 2 + s * x 0) ^ 2 +
            (x 2 - t * x 0 + r * x 1) ^ 2 =
          (1 + r ^ 2 + s ^ 2 + t ^ 2) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) -
            (r * x 0 + t * x 1 + s * x 2) ^ 2 := by
      ring
    rw [hid]
    nlinarith [sq_nonneg (r * x 0 + t * x 1 + s * x 2)]
  have hsin : ‖sinVec‖ ≤ 1 := by
    refine Real.sqrt_one ▸ Real.le_sqrt_of_sq_le ?_
    rw [norm_toLp_fin3_sq]; linarith [sin_sq_le_sq (x 0), sin_sq_le_sq (x 1), sin_sq_le_sq (x 2)]
  rw [hex, (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).norm_map]
  exact (norm_add_le linVec sinVec).trans (add_le_add hlin hsin)

/-- Harker–Pang (`HpHard`) affine variational inequality operator `x ↦ K x + q` on
`EuclideanSpace ℝ (Fin n)` dualized into `StrongDual ℝ (EuclideanSpace ℝ (Fin n))`. -/
noncomputable def hpHardOp {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    (q x : EuclideanSpace ℝ (Fin n)) : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) :=
  InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (Matrix.toEuclideanLin K x + q)

/-- Definitional unfolding of `hpHardOp`. -/
theorem hpHardOp_def {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (q : EuclideanSpace ℝ (Fin n)) :
    hpHardOp K q = fun x : EuclideanSpace ℝ (Fin n) ↦
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (Matrix.toEuclideanLin K x + q) :=
  (rfl)

/-- Pointwise evaluation of `hpHardOp`. -/
@[simp, grind =]
theorem hpHardOp_apply {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    (q x y : EuclideanSpace ℝ (Fin n)) :
    hpHardOp K q x y = ⟪Matrix.toEuclideanLin K x + q, y⟫_ℝ :=
  (rfl)

/-- Positive semidefiniteness of `K = A * Aᵀ + B + C` when `Bᵀ = -B` is skew-symmetric and
`C` is diagonal with nonnegative diagonal entries. -/
theorem inner_toEuclideanLin_hpHard_nonneg {n : ℕ} (A B C : Matrix (Fin n) (Fin n) ℝ)
    (hB : Bᵀ = -B) (hC_diag : C.IsDiag) (hC_nonneg : ∀ i, 0 ≤ C i i)
    (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ ⟪Matrix.toEuclideanLin (A * Aᵀ + B + C) x, x⟫_ℝ := by
  have hsplit : Matrix.toEuclideanLin (A * Aᵀ + B + C) x =
      Matrix.toEuclideanLin (A * Aᵀ) x + Matrix.toEuclideanLin B x +
        Matrix.toEuclideanLin C x := by
    simp only [map_add, LinearMap.add_apply]
  rw [hsplit, inner_add_left, inner_add_left]
  have hAA : 0 ≤ ⟪Matrix.toEuclideanLin (A * Aᵀ) x, x⟫_ℝ := by
    let TA := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A
    have hadj : TA.adjoint = Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Aᵀ := by
      rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star]; rfl
    have hmul : Matrix.toEuclideanLin (A * Aᵀ) x = TA (TA.adjoint x) := by
      change Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (A * Aᵀ) x = _
      rw [hadj, map_mul]; rfl
    rw [hmul, ← ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  have hB0 : ⟪Matrix.toEuclideanLin B x, x⟫_ℝ = 0 := by
    let TB := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) B
    have hadj : TB.adjoint = -TB := by
      rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star]
      change Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Bᵀ = -TB
      rw [hB, map_neg]
    have heq : ⟪TB x, x⟫_ℝ = -⟪TB x, x⟫_ℝ := by
      calc
        ⟪TB x, x⟫_ℝ = ⟪x, TB.adjoint x⟫_ℝ :=
          (ContinuousLinearMap.adjoint_inner_right TB x x).symm
        _ = ⟪x, -TB x⟫_ℝ := by rw [hadj, neg_apply]
        _ = -⟪TB x, x⟫_ℝ := by rw [inner_neg_right, real_inner_comm]
    change ⟪TB x, x⟫_ℝ = 0
    linarith
  have hC : 0 ≤ ⟪Matrix.toEuclideanLin C x, x⟫_ℝ := by
    rw [PiLp.inner_apply]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have hCi : (Matrix.toEuclideanLin C x) i = C i i * x i := by
      rw [Matrix.toLpLin_apply]; change (C *ᵥ x.ofLp) i = C i i * x i
      rw [Matrix.mulVec, dotProduct]
      exact Finset.sum_eq_single i (fun j _ hj ↦ by simp [hC_diag hj.symm]) (by simp)
    rw [hCi, RCLike.inner_apply, conj_trivial]
    nlinarith [hC_nonneg i, sq_nonneg (x i)]
  linarith

/-- Continuity of `hpHardOp K q` on `EuclideanSpace ℝ (Fin n)`. -/
theorem continuous_hpHardOp {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n)) : Continuous (hpHardOp K q) := by
  rw [hpHardOp_def]
  change Continuous fun x : EuclideanSpace ℝ (Fin n) ↦
    InnerProductSpace.toDual ℝ _ (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) K x + q)
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).continuous.comp
    ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) K).continuous.add continuous_const)

/-- Monotonicity (`δ = 0`) of `hpHardOp (A * Aᵀ + B + C) q` on `Set.univ`. -/
theorem isDeltaMonotoneOn_hpHardOp {n : ℕ} {A B C : Matrix (Fin n) (Fin n) ℝ}
    (hB : Bᵀ = -B) (hC_diag : C.IsDiag) (hC_nonneg : ∀ i, 0 ≤ C i i)
    (q : EuclideanSpace ℝ (Fin n)) :
    IsDeltaMonotoneOn Set.univ 0 (hpHardOp (A * Aᵀ + B + C) q) := by
  rw [isDeltaMonotoneOn_iff]
  intro x _ y _
  rw [neg_zero, sub_apply, hpHardOp_apply, hpHardOp_apply, ← inner_sub_left,
    add_sub_add_right_eq_sub, ← map_sub]
  exact inner_toEuclideanLin_hpHard_nonneg A B C hB hC_diag hC_nonneg (y - x)

/-- Explicit operator norm bound `‖Matrix.toEuclideanCLM K‖ + ‖q‖` (the spectral norm `‖K‖₂`
plus `‖q‖₂`) for `hpHardOp K q` on the closed unit ball in `EuclideanSpace ℝ (Fin n)`. -/
theorem isBoundedOpOn_hpHardOp {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n)) :
    IsBoundedOpOn (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
      (‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) K‖ + ‖q‖) (hpHardOp K q) := by
  rw [isBoundedOpOn_iff]
  intro x hx
  rw [hpHardOp_def, (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).norm_map]
  have hKx : ‖Matrix.toEuclideanLin K x‖ ≤ ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) K‖ := by
    change ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) K x‖ ≤ _
    simpa only [mul_one] using ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) K).le_opNorm x).trans
      (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx) (norm_nonneg _))
  exact (norm_add_le (Matrix.toEuclideanLin K x) q).trans (add_le_add hKx le_rfl)

/-- At `q = 0`, `0` solves `IsStampacchiaVISol (Metric.closedBall 0 1) (hpHardOp K 0) 0`. -/
theorem zero_isStampacchiaVISol_hpHardOp {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) :
    IsStampacchiaVISol (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) (hpHardOp K 0) 0 := by
  rw [isStampacchiaVISol_iff]
  refine ⟨Metric.mem_closedBall_self zero_le_one, fun x _ ↦ ?_⟩
  simp only [hpHardOp_apply, map_zero, add_zero, inner_zero_left, le_refl]

/-- At `q = 0`, `0` solves `IsMintyVISol (Metric.closedBall 0 1) (hpHardOp K 0) 0` for
`K = A * Aᵀ + B + C`. -/
theorem zero_isMintyVISol_hpHardOp {n : ℕ} {A B C : Matrix (Fin n) (Fin n) ℝ}
    (hB : Bᵀ = -B) (hC_diag : C.IsDiag) (hC_nonneg : ∀ i, 0 ≤ C i i) :
    IsMintyVISol (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
      (hpHardOp (A * Aᵀ + B + C) 0) 0 := by
  have hmono : IsDeltaMonotoneOn (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) 0
      (hpHardOp (A * Aᵀ + B + C) 0) := by
    rw [isDeltaMonotoneOn_iff]
    intro x _ y _
    exact (isDeltaMonotoneOn_iff.mp (isDeltaMonotoneOn_hpHardOp hB hC_diag hC_nonneg 0))
      x (Set.mem_univ x) y (Set.mem_univ y)
  exact (isMintyVISol_iff_isStampacchiaVISol
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
    (continuous_hpHardOp (A * Aᵀ + B + C) 0).continuousOn hmono).mpr
    (zero_isStampacchiaVISol_hpHardOp (A * Aᵀ + B + C))

end NumericalExamples

end Papers.arxiv_2501_04034
