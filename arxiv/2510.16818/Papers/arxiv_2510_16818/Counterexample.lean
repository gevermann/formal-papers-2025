module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengwei Xu, Yu-Hong Dai, Xin-Wei Liu, Meiqi
   Ma, "A Surrogate Value Function Formulation for Bilevel Optimization", arXiv:2510.16818 (v1),
   https://arxiv.org/abs/2510.16818v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2510_16818.Stationarity

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Illustrative Counterexample Where `(VP)` and `(KP)` Fail While `(SVF)` Succeeds

Complete formalization of Section 2.2 (`\label{Counterexample}`, Example 2.1, L833–922) of
"A Surrogate Value Function Formulation for Bilevel Optimization" (Xu, Dai, Liu, and Ma,
`arXiv:2510.16818v1`), formalized under standard Lean axioms:

- Smooth bilevel problem `ex2_1Program : BilevelProgram 1 2 3` with upper-level box constraints
  `ex2_1UpperCon1`, `ex2_1UpperCon2`, and `ex2_1IsUpperFeasible` (`x_0 ∈ [-1, 1]`).
- Geometry of `Y(x)` showing that `ex2_1YBar = (-2, 0)` is an isolated feasible point separated
  from `{y ∈ Y(x) : y_0 ≥ 2}` by a ball of radius `4`.
- Exact lower-level solution set `S(x)` across all three regimes (`x = 0`, `-1 ≤ x < 0`, and
  `0 < x ≤ 1`), proving `(0, (-2, 0))` is the unique global optimal solution of `(BP)`.
- Explicit piecewise formula for `V(x)`, non-differentiability of `V` at `0`, exact Bouligand
  subdifferential `∂V(0) = {-25/8, 11/8}` and Clarke subdifferential `∂^c V(0) = [-25/8, 11/8]`,
  and failure of `(VP)` stationarity and `(KP)`/`(CP)` feasibility at `(0, (-2, 0))`.
- Feasibility, global optimality, exact index sets, and W-stationarity of
  `(ex2_1XBar, ex2_1YBar, ex2_1UBar, ex2_1SBar)` for `(SVF)`, plus multiplier uniqueness proving
  failure of C-, M-, and S-stationarity.

## Main declarations

- Problem data and distinguished points:
  `ex2_1Program`, `ex2_1UpperCon1`, `ex2_1UpperCon2`, `ex2_1IsUpperFeasible`, `ex2_1XBar`,
  `ex2_1YBar`, `ex2_1UBar`, `ex2_1SBar`, `ex2_1PosSol`, `ex2_1Program_isSmooth`.
- Lower-level geometry, solution sets, and `(BP)` global optimality:
  `ex2_1_eq_yBar_or_two_le`, `ex2_1_lowerFeasibleSet_inter_ball_yBar`,
  `ex2_1_lowerSolSet_zero`, `ex2_1_lowerSolSet_neg`, `ex2_1_lowerSolSet_pos`,
  `ex2_1_globalOpt`, `ex2_1_strictGlobalOpt`.
- Value function, subdifferentials, and failure of `(VP)` and `(KP)`:
  `ex2_1_lowerValue_neg`, `ex2_1_lowerValue_nonneg`, `ex2_1_bouligandSubdiff_zero`,
  `ex2_1_clarkeSubdiffVec_zero`, `ex2_1_not_isVPStationary`, `ex2_1_not_vpKKT_with_upperCon`,
  `ex2_1_lowerMultiplierSet_yBar_empty`, `ex2_1_not_isKPFeasible`, `ex2_1_not_isCPFeasible`.
- `(SVF)` feasibility, global optimality, and strict W-stationarity:
  `ex2_1_isSVFFeasible`, `ex2_1_isSVFSolOn`, `ex2_1_activeSet_yBar`, `ex2_1_activeSet_uBar`,
  `ex2_1_indexIg`, `ex2_1_indexI0`, `ex2_1_indexIs`, `ex2_1Lam0`, `ex2_1Lam`, `ex2_1MuPhi`,
  `ex2_1MuG`, `ex2_1_isWStationarySVFWith`, `ex2_1_isWStationarySVF`,
  `ex2_1_not_isCStationarySVF`, `ex2_1_not_isMStationarySVF`, `ex2_1_not_isSStationarySVF`.

## Source correspondence

Anchored to `SPALapproxVP-251019.tex`:
- Section 2.2 (`\label{Counterexample}`, Example 2.1, L836–922): problem data, lower-level
  solution sets across `[-1, 1]`, global optimum `(0, (-2, 0))`, value function and Clarke
  subdifferential at `0`, failure of `(VP)` stationarity and `(KP)` feasibility, and `(SVF)`
  feasibility and W-stationarity at `(0, (-2, 0), (5/2, 3/2), (5/8, 0, 0))`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Topology InnerProductSpace Pointwise

namespace Papers.arxiv_2510_16818

/-! ### Problem Data and Distinguished Points -/

/-- The smooth bilevel optimization counterexample on `ℝ^1 × ℝ^2` with `3` lower-level inequality
constraints. -/
noncomputable def ex2_1Program : BilevelProgram 1 2 3 where
  upperObj p := (p.1 0) ^ 2 - 2 * p.1 0 + 3 * p.2 0 + p.2 1
  lowerObj p := (1 / 2 : ℝ) * ((p.2 0 - p.1 0 + 5 / 8) ^ 2 + (p.2 1 - 27 / 8) ^ 2)
  lowerCon := ![
    fun p ↦ -(p.2 0) ^ 2 + (p.2 1) ^ 2 + 4,
    fun p ↦ (p.2 0 - 1) ^ 2 + (p.2 1) ^ 2 - 9,
    fun p ↦ p.1 0 + p.2 1 - 3 / 2]

/-- Definitional unfolding of `ex2_1Program`. -/
theorem ex2_1Program_def :
    ex2_1Program =
      { upperObj := fun p ↦ (p.1 0) ^ 2 - 2 * p.1 0 + 3 * p.2 0 + p.2 1
        lowerObj := fun p ↦ (1 / 2 : ℝ) * ((p.2 0 - p.1 0 + 5 / 8) ^ 2 + (p.2 1 - 27 / 8) ^ 2)
        lowerCon := ![
          fun p ↦ -(p.2 0) ^ 2 + (p.2 1) ^ 2 + 4,
          fun p ↦ (p.2 0 - 1) ^ 2 + (p.2 1) ^ 2 - 9,
          fun p ↦ p.1 0 + p.2 1 - 3 / 2] } := rfl

@[simp] theorem ex2_1Program_upperObj (x : EuclideanSpace ℝ (Fin 1))
    (y : EuclideanSpace ℝ (Fin 2)) :
    ex2_1Program.upperObj (x, y) = (x 0) ^ 2 - 2 * x 0 + 3 * y 0 + y 1 := rfl
@[simp] theorem ex2_1Program_lowerObj (x : EuclideanSpace ℝ (Fin 1))
    (y : EuclideanSpace ℝ (Fin 2)) :
    ex2_1Program.lowerObj (x, y) =
      (1 / 2 : ℝ) * ((y 0 - x 0 + 5 / 8) ^ 2 + (y 1 - 27 / 8) ^ 2) := rfl
@[simp] theorem ex2_1Program_lowerCon_zero (x : EuclideanSpace ℝ (Fin 1))
    (y : EuclideanSpace ℝ (Fin 2)) :
    ex2_1Program.lowerCon 0 (x, y) = -(y 0) ^ 2 + (y 1) ^ 2 + 4 := rfl
@[simp] theorem ex2_1Program_lowerCon_one (x : EuclideanSpace ℝ (Fin 1))
    (y : EuclideanSpace ℝ (Fin 2)) :
    ex2_1Program.lowerCon 1 (x, y) = (y 0 - 1) ^ 2 + (y 1) ^ 2 - 9 := rfl
@[simp] theorem ex2_1Program_lowerCon_two (x : EuclideanSpace ℝ (Fin 1))
    (y : EuclideanSpace ℝ (Fin 2)) :
    ex2_1Program.lowerCon 2 (x, y) = x 0 + y 1 - 3 / 2 := rfl

/-- First upper-level inequality constraint `G_1(x) = x_0 - 1`. -/
def ex2_1UpperCon1 (x : EuclideanSpace ℝ (Fin 1)) : ℝ := x 0 - 1
/-- Definitional unfolding of `ex2_1UpperCon1`. -/
theorem ex2_1UpperCon1_def (x : EuclideanSpace ℝ (Fin 1)) : ex2_1UpperCon1 x = x 0 - 1 := rfl
/-- Second upper-level inequality constraint `G_2(x) = -x_0 - 1`. -/
def ex2_1UpperCon2 (x : EuclideanSpace ℝ (Fin 1)) : ℝ := -x 0 - 1
/-- Definitional unfolding of `ex2_1UpperCon2`. -/
theorem ex2_1UpperCon2_def (x : EuclideanSpace ℝ (Fin 1)) : ex2_1UpperCon2 x = -x 0 - 1 := rfl
/-- Upper-level feasibility predicate `G_1(x) ≤ 0 ∧ G_2(x) ≤ 0` (`x_0 ∈ [-1, 1]`). -/
def ex2_1IsUpperFeasible (x : EuclideanSpace ℝ (Fin 1)) : Prop :=
  ex2_1UpperCon1 x ≤ 0 ∧ ex2_1UpperCon2 x ≤ 0
/-- Definitional unfolding of `ex2_1IsUpperFeasible`. -/
theorem ex2_1IsUpperFeasible_def (x : EuclideanSpace ℝ (Fin 1)) :
    ex2_1IsUpperFeasible x ↔ ex2_1UpperCon1 x ≤ 0 ∧ ex2_1UpperCon2 x ≤ 0 := Iff.rfl
/-- Upper-level feasibility holds if and only if `x 0 ∈ [-1, 1]`. -/
@[simp, grind =] theorem ex2_1IsUpperFeasible_iff (x : EuclideanSpace ℝ (Fin 1)) :
    ex2_1IsUpperFeasible x ↔ x 0 ∈ Set.Icc (-1) 1 := by
  rw [ex2_1IsUpperFeasible_def, ex2_1UpperCon1_def, ex2_1UpperCon2_def, Set.mem_Icc]
  constructor <;> intro h <;> constructor <;> linarith

/-- Optimal upper-level decision `x̄ = (0)` of `ex2_1Program`. -/
def ex2_1XBar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![0]
/-- Definitional unfolding of `ex2_1XBar`. -/
theorem ex2_1XBar_def : ex2_1XBar = WithLp.toLp 2 ![0] := rfl
@[simp] theorem ex2_1XBar_zero : ex2_1XBar 0 = 0 := rfl

/-- Isolated optimal lower-level decision `ȳ = (-2, 0)` of `ex2_1Program`. -/
def ex2_1YBar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-2, 0]
/-- Definitional unfolding of `ex2_1YBar`. -/
theorem ex2_1YBar_def : ex2_1YBar = WithLp.toLp 2 ![-2, 0] := rfl
@[simp] theorem ex2_1YBar_zero : ex2_1YBar 0 = -2 := rfl
@[simp] theorem ex2_1YBar_one : ex2_1YBar 1 = 0 := rfl

/-- Surrogate lower-level KKT reference point `ū = (5/2, 3/2)` at `x̄ = 0`. -/
noncomputable def ex2_1UBar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![5 / 2, 3 / 2]
/-- Definitional unfolding of `ex2_1UBar`. -/
theorem ex2_1UBar_def : ex2_1UBar = WithLp.toLp 2 ![5 / 2, 3 / 2] := rfl
@[simp] theorem ex2_1UBar_zero : ex2_1UBar 0 = 5 / 2 := rfl
@[simp] theorem ex2_1UBar_one : ex2_1UBar 1 = 3 / 2 := rfl

/-- Lower-level KKT multiplier `s̄ = (5/8, 0, 0)` paired with `ū = (5/2, 3/2)` at `x̄ = 0`. -/
noncomputable def ex2_1SBar : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![5 / 8, 0, 0]
/-- Definitional unfolding of `ex2_1SBar`. -/
theorem ex2_1SBar_def : ex2_1SBar = WithLp.toLp 2 ![5 / 8, 0, 0] := rfl
@[simp] theorem ex2_1SBar_zero : ex2_1SBar 0 = 5 / 8 := rfl
@[simp] theorem ex2_1SBar_one : ex2_1SBar 1 = 0 := rfl
@[simp] theorem ex2_1SBar_two : ex2_1SBar 2 = 0 := rfl

/-- Parametric lower-level optimal solution `(√((3/2 - x_0)^2 + 4), 3/2 - x_0)` on `(0, 1]`. -/
noncomputable def ex2_1PosSol (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.sqrt ((3 / 2 - x 0) ^ 2 + 4), 3 / 2 - x 0]
/-- Definitional unfolding of `ex2_1PosSol`. -/
theorem ex2_1PosSol_def (x : EuclideanSpace ℝ (Fin 1)) :
    ex2_1PosSol x = WithLp.toLp 2 ![Real.sqrt ((3 / 2 - x 0) ^ 2 + 4), 3 / 2 - x 0] := rfl
@[simp] theorem ex2_1PosSol_zero (x : EuclideanSpace ℝ (Fin 1)) :
    ex2_1PosSol x 0 = Real.sqrt ((3 / 2 - x 0) ^ 2 + 4) := rfl
@[simp] theorem ex2_1PosSol_one (x : EuclideanSpace ℝ (Fin 1)) :
    ex2_1PosSol x 1 = 3 / 2 - x 0 := rfl

/-! ### Coordinate Helpers, Partial Gradients, and Smoothness -/

private lemma ext_fin1 {x y : EuclideanSpace ℝ (Fin 1)} (h0 : x 0 = y 0) : x = y := by
  ext i; fin_cases i; exact h0

private lemma ext_fin2 {x y : EuclideanSpace ℝ (Fin 2)} (h0 : x 0 = y 0) (h1 : x 1 = y 1) :
    x = y := by
  ext i; fin_cases i
  · exact h0
  · exact h1

private lemma inner_fin1 (u v : EuclideanSpace ℝ (Fin 1)) : ⟪u, v⟫_ℝ = u 0 * v 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_one, real_inner_eq_re_inner, RCLike.inner_apply,
    conj_trivial, RCLike.re_to_real]
  ring

private lemma inner_fin2 (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two, real_inner_eq_re_inner, real_inner_eq_re_inner,
    RCLike.inner_apply, RCLike.inner_apply, conj_trivial, conj_trivial, RCLike.re_to_real,
    RCLike.re_to_real]
  ring

private lemma gradient_fin1_of_hasFDerivAt {f : EuclideanSpace ℝ (Fin 1) → ℝ}
    {x : EuclideanSpace ℝ (Fin 1)} {a : ℝ}
    (hf : HasFDerivAt f (a • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0) x) :
    gradient f x = WithLp.toLp 2 ![a] := by
  refine (hasGradientAt_iff_hasFDerivAt.2 (hf.congr_fderiv ?_)).gradient
  ext dx
  rw [InnerProductSpace.toDual_apply_apply, inner_fin1]
  simp

private lemma grad₁_eq_of_hasFDerivAt
    {φ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 1)} {y : EuclideanSpace ℝ (Fin 2)} {a : ℝ}
    (h : HasFDerivAt (fun x' ↦ φ (x', y))
      (a • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0) x) :
    grad₁ φ x y = WithLp.toLp 2 ![a] := by
  rw [grad₁_def]; exact gradient_fin1_of_hasFDerivAt h

private lemma grad₂_eq_of_hasFDerivAt
    {φ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 1)} {y : EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    (h : HasFDerivAt (fun y' ↦ φ (x, y'))
      (a • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 +
        b • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1) y) :
    grad₂ φ x y = WithLp.toLp 2 ![a, b] := by
  refine ext_inner_right ℝ fun dy ↦ ?_
  rw [inner_grad₂_eq_fderiv, h.fderiv, inner_fin2]; simp

private lemma contDiff_toLp_fin2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f₀ f₁ : E → ℝ} (h₀ : ContDiff ℝ 1 f₀) (h₁ : ContDiff ℝ 1 f₁) :
    ContDiff ℝ 1 (fun z ↦ (WithLp.toLp 2 ![f₀ z, f₁ z] : EuclideanSpace ℝ (Fin 2))) := by
  have hpi : ContDiff ℝ 1 (fun z (i : Fin 2) ↦ (![f₀ z, f₁ z] : Fin 2 → ℝ) i) :=
    contDiff_pi.2 fun i ↦ by fin_cases i; exacts [h₀, h₁]
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.contDiff.comp hpi

/-- Evaluation of `ex2_1PosSol` at `ex2_1XBar` yields `ex2_1UBar`. -/
@[simp] theorem ex2_1PosSol_xBar : ex2_1PosSol ex2_1XBar = ex2_1UBar := by
  refine ext_fin2 ?_ (by norm_num)
  simp only [ex2_1PosSol_zero, ex2_1XBar_zero, ex2_1UBar_zero]
  have hsq : ((3 / 2 - (0 : ℝ)) ^ 2 + 4) = (5 / 2 : ℝ) ^ 2 := by norm_num
  rw [hsq, Real.sqrt_sq (by norm_num)]

private lemma grad₂_ex2_1_lowerObj (x : EuclideanSpace ℝ (Fin 1)) (y : EuclideanSpace ℝ (Fin 2)) :
    grad₂ ex2_1Program.lowerObj x y =
      WithLp.toLp 2 ![y 0 - x 0 + 5 / 8, y 1 - 27 / 8] := by
  have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt (x := y)
  have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt (x := y)
  have h0 := (((hp0.sub_const (x 0)).add_const (5 / 8 : ℝ)).pow 2)
  have h1 := ((hp1.sub_const (27 / 8 : ℝ)).pow 2)
  refine grad₂_eq_of_hasFDerivAt (((h0.add h1).const_mul (1 / 2 : ℝ)).congr_fderiv ?_)
  ext dy; simp; ring

private lemma grad₂_ex2_1_lowerCon_zero (x : EuclideanSpace ℝ (Fin 1))
    (y : EuclideanSpace ℝ (Fin 2)) :
    grad₂ (ex2_1Program.lowerCon 0) x y = WithLp.toLp 2 ![-2 * y 0, 2 * y 1] := by
  have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt (x := y)
  have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt (x := y)
  refine grad₂_eq_of_hasFDerivAt ((((hp0.pow 2).neg.add (hp1.pow 2)).add_const 4).congr_fderiv ?_)
  ext dy; simp

private lemma grad₂_ex2_1_lowerCon_one (x : EuclideanSpace ℝ (Fin 1))
    (y : EuclideanSpace ℝ (Fin 2)) :
    grad₂ (ex2_1Program.lowerCon 1) x y = WithLp.toLp 2 ![2 * (y 0 - 1), 2 * y 1] := by
  have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt (x := y)
  have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt (x := y)
  refine grad₂_eq_of_hasFDerivAt
    (((((hp0.sub_const 1).pow 2).add (hp1.pow 2)).sub_const 9).congr_fderiv ?_)
  ext dy; simp

private lemma grad₂_ex2_1_lowerCon_two (x : EuclideanSpace ℝ (Fin 1))
    (y : EuclideanSpace ℝ (Fin 2)) :
    grad₂ (ex2_1Program.lowerCon 2) x y = WithLp.toLp 2 ![0, 1] := by
  have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt (x := y)
  refine grad₂_eq_of_hasFDerivAt
    ((((hasFDerivAt_const (x 0) y).add hp1).sub_const (3 / 2 : ℝ)).congr_fderiv ?_)
  ext dy; simp

/-- Standing `C^1` smoothness of `ex2_1Program`. -/
theorem ex2_1Program_isSmooth : ex2_1Program.IsSmooth := by
  rw [BilevelProgram.isSmooth_def, BilevelProgram.isLowerSmooth_def]
  have hx0 : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) ↦ p.1 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).contDiff.comp contDiff_fst
  have hy0 : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) ↦ p.2 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff.comp contDiff_snd
  have hy1 : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) ↦ p.2 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff.comp contDiff_snd
  refine ⟨(((hx0.pow 2).sub (contDiff_const.mul hx0)).add (contDiff_const.mul hy0)).add hy1,
    contDiff_const.mul
      ((((hy0.sub hx0).add contDiff_const).pow 2).add ((hy1.sub contDiff_const).pow 2)),
    ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact ((hy0.pow 2).neg.add (hy1.pow 2)).add contDiff_const
    · exact (((hy0.sub contDiff_const).pow 2).add (hy1.pow 2)).sub contDiff_const
    · exact (hx0.add hy1).sub contDiff_const
  · have heq : (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) ↦
        grad₂ ex2_1Program.lowerObj p.1 p.2) =
        fun p ↦ WithLp.toLp 2 ![p.2 0 - p.1 0 + 5 / 8, p.2 1 - 27 / 8] :=
      funext fun p ↦ grad₂_ex2_1_lowerObj p.1 p.2
    rw [heq]
    exact contDiff_toLp_fin2 ((hy0.sub hx0).add contDiff_const) (hy1.sub contDiff_const)
  · intro i; fin_cases i
    · change ContDiff ℝ 1
        (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) ↦
          grad₂ (ex2_1Program.lowerCon 0) p.1 p.2)
      rw [show (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) ↦
          grad₂ (ex2_1Program.lowerCon 0) p.1 p.2) =
          fun p ↦ WithLp.toLp 2 ![-2 * p.2 0, 2 * p.2 1] from
        funext fun p ↦ grad₂_ex2_1_lowerCon_zero p.1 p.2]
      exact contDiff_toLp_fin2 (contDiff_const.mul hy0) (contDiff_const.mul hy1)
    · change ContDiff ℝ 1
        (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) ↦
          grad₂ (ex2_1Program.lowerCon 1) p.1 p.2)
      rw [show (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) ↦
          grad₂ (ex2_1Program.lowerCon 1) p.1 p.2) =
          fun p ↦ WithLp.toLp 2 ![2 * (p.2 0 - 1), 2 * p.2 1] from
        funext fun p ↦ grad₂_ex2_1_lowerCon_one p.1 p.2]
      exact contDiff_toLp_fin2 (contDiff_const.mul (hy0.sub contDiff_const))
        (contDiff_const.mul hy1)
    · change ContDiff ℝ 1
        (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) ↦
          grad₂ (ex2_1Program.lowerCon 2) p.1 p.2)
      rw [show (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) ↦
          grad₂ (ex2_1Program.lowerCon 2) p.1 p.2) = fun _ ↦ WithLp.toLp 2 ![0, 1] from
        funext fun p ↦ grad₂_ex2_1_lowerCon_two p.1 p.2]
      exact contDiff_const

private lemma ex2_1_upperGradX (x : EuclideanSpace ℝ (Fin 1)) (y : EuclideanSpace ℝ (Fin 2)) :
    ex2_1Program.upperGradX x y = WithLp.toLp 2 ![2 * x 0 - 2] := by
  rw [BilevelProgram.upperGradX_def]
  have hp := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).hasFDerivAt (x := x)
  refine grad₁_eq_of_hasFDerivAt
    (((((hp.pow 2).sub (hp.const_mul 2)).add_const (3 * y 0)).add_const (y 1)).congr_fderiv ?_)
  ext dx; simp; ring

private lemma ex2_1_upperGradY (x : EuclideanSpace ℝ (Fin 1)) (y : EuclideanSpace ℝ (Fin 2)) :
    ex2_1Program.upperGradY x y = WithLp.toLp 2 ![3, 1] := by
  rw [BilevelProgram.upperGradY_def]
  have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt (x := y)
  have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt (x := y)
  refine grad₂_eq_of_hasFDerivAt
    ((((hasFDerivAt_const ((x 0) ^ 2 - 2 * x 0) y).add (hp0.const_mul 3)).add hp1).congr_fderiv ?_)
  ext dy; simp

private lemma ex2_1_lowerGradX (x : EuclideanSpace ℝ (Fin 1)) (y : EuclideanSpace ℝ (Fin 2)) :
    ex2_1Program.lowerGradX x y = WithLp.toLp 2 ![x 0 - y 0 - 5 / 8] := by
  rw [BilevelProgram.lowerGradX_def]
  have hp := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).hasFDerivAt (x := x)
  have h0 := ((((hasFDerivAt_const (y 0) x).sub hp).add_const (5 / 8 : ℝ)).pow 2)
  refine grad₁_eq_of_hasFDerivAt
    (((h0.add_const ((y 1 - 27 / 8) ^ 2)).const_mul (1 / 2 : ℝ)).congr_fderiv ?_)
  ext dx; simp; ring

private lemma ex2_1_lowerGradY (x : EuclideanSpace ℝ (Fin 1)) (y : EuclideanSpace ℝ (Fin 2)) :
    ex2_1Program.lowerGradY x y = WithLp.toLp 2 ![y 0 - x 0 + 5 / 8, y 1 - 27 / 8] := by
  rw [BilevelProgram.lowerGradY_def]; exact grad₂_ex2_1_lowerObj x y

private lemma ex2_1_lowerConGradX_zero (x : EuclideanSpace ℝ (Fin 1))
    (y : EuclideanSpace ℝ (Fin 2)) :
    ex2_1Program.lowerConGradX 0 x y = WithLp.toLp 2 ![0] := by
  rw [BilevelProgram.lowerConGradX_def]
  refine grad₁_eq_of_hasFDerivAt
    ((hasFDerivAt_const (-(y 0) ^ 2 + (y 1) ^ 2 + 4) x).congr_fderiv ?_)
  ext dx; simp

private lemma ex2_1_lowerConGradX_one (x : EuclideanSpace ℝ (Fin 1))
    (y : EuclideanSpace ℝ (Fin 2)) :
    ex2_1Program.lowerConGradX 1 x y = WithLp.toLp 2 ![0] := by
  rw [BilevelProgram.lowerConGradX_def]
  refine grad₁_eq_of_hasFDerivAt
    ((hasFDerivAt_const ((y 0 - 1) ^ 2 + (y 1) ^ 2 - 9) x).congr_fderiv ?_)
  ext dx; simp

private lemma ex2_1_lowerConGradX_two (x : EuclideanSpace ℝ (Fin 1))
    (y : EuclideanSpace ℝ (Fin 2)) :
    ex2_1Program.lowerConGradX 2 x y = WithLp.toLp 2 ![1] := by
  rw [BilevelProgram.lowerConGradX_def]
  have hp := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).hasFDerivAt (x := x)
  refine grad₁_eq_of_hasFDerivAt (((hp.add_const (y 1)).sub_const (3 / 2 : ℝ)).congr_fderiv ?_)
  ext dx; simp

private lemma ex2_1_lowerConGradY_zero (x : EuclideanSpace ℝ (Fin 1))
    (y : EuclideanSpace ℝ (Fin 2)) :
    ex2_1Program.lowerConGradY 0 x y = WithLp.toLp 2 ![-2 * y 0, 2 * y 1] := by
  rw [BilevelProgram.lowerConGradY_def]; exact grad₂_ex2_1_lowerCon_zero x y

private lemma ex2_1_lowerConGradY_one (x : EuclideanSpace ℝ (Fin 1))
    (y : EuclideanSpace ℝ (Fin 2)) :
    ex2_1Program.lowerConGradY 1 x y = WithLp.toLp 2 ![2 * (y 0 - 1), 2 * y 1] := by
  rw [BilevelProgram.lowerConGradY_def]; exact grad₂_ex2_1_lowerCon_one x y

private lemma ex2_1_lowerConGradY_two (x : EuclideanSpace ℝ (Fin 1))
    (y : EuclideanSpace ℝ (Fin 2)) :
    ex2_1Program.lowerConGradY 2 x y = WithLp.toLp 2 ![0, 1] := by
  rw [BilevelProgram.lowerConGradY_def]; exact grad₂_ex2_1_lowerCon_two x y

private lemma ex2_1_kktMapY (x : EuclideanSpace ℝ (Fin 1)) (u : EuclideanSpace ℝ (Fin 2))
    (s : EuclideanSpace ℝ (Fin 3)) :
    ex2_1Program.kktMapY x u s =
      WithLp.toLp 2 ![u 0 - x 0 + 5 / 8 - 2 * s 0 * u 0 + 2 * s 1 * (u 0 - 1),
        u 1 - 27 / 8 + 2 * s 0 * u 1 + 2 * s 1 * u 1 + s 2] := by
  rw [BilevelProgram.kktMapY_def, Fin.sum_univ_three, ex2_1_lowerGradY,
    ex2_1_lowerConGradY_zero, ex2_1_lowerConGradY_one, ex2_1_lowerConGradY_two]
  refine ext_fin2 ?_ ?_ <;> simp <;> ring

private lemma ex2_1_kktJacXAdjoint (x : EuclideanSpace ℝ (Fin 1)) (u : EuclideanSpace ℝ (Fin 2))
    (s : EuclideanSpace ℝ (Fin 3)) (μPhi : EuclideanSpace ℝ (Fin 2)) :
    ex2_1Program.kktJacXAdjoint x u s μPhi = WithLp.toLp 2 ![-μPhi 0] := by
  refine ext_inner_right ℝ fun dx ↦ ?_
  rw [BilevelProgram.inner_kktJacXAdjoint_left]
  set c : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 ![u 0 + 5 / 8 - 2 * s 0 * u 0 + 2 * s 1 * (u 0 - 1),
      u 1 - 27 / 8 + 2 * s 0 * u 1 + 2 * s 1 * u 1 + s 2]
  set e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have heq : (fun x' : EuclideanSpace ℝ (Fin 1) ↦ ex2_1Program.kktMapY x' u s) =
      fun x' ↦ c - (x' 0) • e₀ := by
    funext x'; rw [ex2_1_kktMapY]; refine ext_fin2 ?_ ?_ <;> simp [c, e₀]; ring
  have hfd : HasFDerivAt (fun x' : EuclideanSpace ℝ (Fin 1) ↦ ex2_1Program.kktMapY x' u s)
      (-((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).smulRight e₀)) x := by
    rw [heq]
    exact (((hasFDerivAt_const c x).sub
      (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).hasFDerivAt (x := x)).smul_const
        e₀)).congr_fderiv (by ext dx'; simp))
  rw [hfd.fderiv, inner_fin1, inner_fin2]; simp [e₀]

private lemma ex2_1_kktJacUAdjoint (x : EuclideanSpace ℝ (Fin 1)) (u : EuclideanSpace ℝ (Fin 2))
    (s : EuclideanSpace ℝ (Fin 3)) (μPhi : EuclideanSpace ℝ (Fin 2)) :
    ex2_1Program.kktJacUAdjoint x u s μPhi =
      WithLp.toLp 2 ![(1 - 2 * s 0 + 2 * s 1) * μPhi 0, (1 + 2 * s 0 + 2 * s 1) * μPhi 1] := by
  refine ext_inner_right ℝ fun du ↦ ?_
  rw [BilevelProgram.inner_kktJacUAdjoint_left]
  set c₀ : ℝ := 1 - 2 * s 0 + 2 * s 1
  set c₁ : ℝ := 1 + 2 * s 0 + 2 * s 1
  set c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-x 0 + 5 / 8 - 2 * s 1, -27 / 8 + s 2]
  set v₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![c₀, 0]
  set v₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, c₁]
  have heq : (fun u' : EuclideanSpace ℝ (Fin 2) ↦ ex2_1Program.kktMapY x u' s) =
      fun u' ↦ c + (u' 0) • v₀ + (u' 1) • v₁ := by
    funext u'; rw [ex2_1_kktMapY]; refine ext_fin2 ?_ ?_ <;> simp [c, v₀, v₁, c₀, c₁] <;> ring
  have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt (x := u)
  have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt (x := u)
  have hfd : HasFDerivAt (fun u' : EuclideanSpace ℝ (Fin 2) ↦ ex2_1Program.kktMapY x u' s)
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).smulRight v₀ +
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).smulRight v₁) u := by
    rw [heq]
    exact ((((hasFDerivAt_const c u).add (hp0.smul_const v₀)).add
      (hp1.smul_const v₁)).congr_fderiv (by ext du'; simp))
  rw [hfd.fderiv, inner_fin2, inner_fin2]; simp [v₀, v₁, c₀, c₁]; ring

/-! ### Geometry of `Y(x)` and Isolated Point `(-2, 0)` -/

/-- Lower-level feasibility of `ex2_1YBar = (-2, 0)` whenever `x_0 ≤ 3/2`. -/
theorem ex2_1_yBar_mem_lowerFeasibleSet {x : EuclideanSpace ℝ (Fin 1)} (hx : x 0 ≤ 3 / 2) :
    ex2_1YBar ∈ ex2_1Program.lowerFeasibleSet x := by
  rw [BilevelProgram.mem_lowerFeasibleSet_iff, BilevelProgram.isLowerFeasible_def]
  intro i; fin_cases i <;> simp <;> linarith

/-- Every lower-level feasible point `y ∈ Y(x)` either equals the isolated point `(-2, 0)` or
lies on the right branch `y_0 ≥ 2`. -/
theorem ex2_1_eq_yBar_or_two_le {x : EuclideanSpace ℝ (Fin 1)} {y : EuclideanSpace ℝ (Fin 2)}
    (hy : y ∈ ex2_1Program.lowerFeasibleSet x) :
    y = ex2_1YBar ∨ 2 ≤ y 0 := by
  rw [BilevelProgram.mem_lowerFeasibleSet_iff, BilevelProgram.isLowerFeasible_def] at hy
  have h0 : -(y 0) ^ 2 + (y 1) ^ 2 + 4 ≤ 0 := by simpa using hy 0
  have h1 : (y 0 - 1) ^ 2 + (y 1) ^ 2 - 9 ≤ 0 := by simpa using hy 1
  by_cases hy2 : 2 ≤ y 0
  · exact Or.inr hy2
  · left
    have hle : y 0 ≤ -2 := by nlinarith [sq_nonneg (y 1)]
    have hprod : 0 ≤ (y 0 + 2) * (y 0 - 4) :=
      mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    refine ext_fin2 ?_ ?_ <;> simp <;> nlinarith [sq_nonneg (y 1)]

/-- For `x_0 ≤ 3/2`, the ball of radius `4` around `ex2_1YBar = (-2, 0)` intersects `Y(x)`
solely at `ex2_1YBar`, witnessing that `ex2_1YBar` is an isolated point of `Y(x)`. -/
theorem ex2_1_lowerFeasibleSet_inter_ball_yBar {x : EuclideanSpace ℝ (Fin 1)}
    (hx : x 0 ≤ 3 / 2) :
    ex2_1Program.lowerFeasibleSet x ∩ Metric.ball ex2_1YBar 4 = {ex2_1YBar} := by
  ext y
  simp only [Set.mem_inter_iff, Metric.mem_ball, Set.mem_singleton_iff]
  refine ⟨fun ⟨hy, hdist⟩ ↦ ?_, ?_⟩
  · rcases ex2_1_eq_yBar_or_two_le hy with rfl | hy2
    · rfl
    · exfalso
      have hcoord : ‖(y - ex2_1YBar) 0‖ ≤ ‖y - ex2_1YBar‖ := PiLp.norm_apply_le (y - ex2_1YBar) 0
      rw [← dist_eq_norm, PiLp.sub_apply, ex2_1YBar_zero, Real.norm_eq_abs] at hcoord
      linarith [le_abs_self (y 0 - -2)]
  · rintro rfl
    exact ⟨ex2_1_yBar_mem_lowerFeasibleSet hx, by simp⟩

/-! ### Exact Lower-Level Solution Set `S(x)` Across All Three Regimes -/

/-- Lower-level feasibility of `ex2_1PosSol x` for every `x_0 ∈ [0, 1]`. -/
theorem ex2_1_posSol_mem_lowerFeasibleSet {x : EuclideanSpace ℝ (Fin 1)}
    (hx0 : 0 ≤ x 0) (hx1 : x 0 ≤ 1) :
    ex2_1PosSol x ∈ ex2_1Program.lowerFeasibleSet x := by
  rw [BilevelProgram.mem_lowerFeasibleSet_iff, BilevelProgram.isLowerFeasible_def]
  have hsq : (Real.sqrt ((3 / 2 - x 0) ^ 2 + 4)) ^ 2 = (3 / 2 - x 0) ^ 2 + 4 :=
    Real.sq_sqrt (by positivity)
  have hge2 : 2 ≤ Real.sqrt ((3 / 2 - x 0) ^ 2 + 4) := by
    have h4 : (2 : ℝ) ^ 2 ≤ (3 / 2 - x 0) ^ 2 + 4 := by nlinarith
    simpa using Real.sqrt_le_sqrt h4
  intro i; fin_cases i <;> simp
  · linarith
  · nlinarith only [hx0, hx1, hsq, hge2]

private lemma five_mul_le_three_mul_sqrt_sq_add_four {t : ℝ} (ht : t ≤ 3 / 2) :
    5 * t ≤ 3 * Real.sqrt (t ^ 2 + 4) := by
  have hpos : 0 ≤ Real.sqrt (t ^ 2 + 4) := Real.sqrt_nonneg _
  by_cases ht0 : t ≤ 0
  · nlinarith only [ht0, hpos]
  · have hsq : (Real.sqrt (t ^ 2 + 4)) ^ 2 = t ^ 2 + 4 := Real.sq_sqrt (by positivity)
    nlinarith only [ht, ht0, hpos, hsq]

private lemma ex2_1_posSol_le_of_two_le {x : EuclideanSpace ℝ (Fin 1)}
    {y : EuclideanSpace ℝ (Fin 2)} (hx0 : 0 ≤ x 0) (hx1 : x 0 ≤ 1)
    (hy : y ∈ ex2_1Program.lowerFeasibleSet x) (hy2 : 2 ≤ y 0) :
    ex2_1Program.lowerObj (x, ex2_1PosSol x) ≤ ex2_1Program.lowerObj (x, y) ∧
      (ex2_1Program.lowerObj (x, ex2_1PosSol x) = ex2_1Program.lowerObj (x, y) →
        y = ex2_1PosSol x) := by
  rw [BilevelProgram.mem_lowerFeasibleSet_iff, BilevelProgram.isLowerFeasible_def] at hy
  have hg0 : -(y 0) ^ 2 + (y 1) ^ 2 + 4 ≤ 0 := by simpa using hy 0
  have hg2 : x 0 + y 1 - 3 / 2 ≤ 0 := by simpa using hy 2
  set w : ℝ := 3 / 2 - x 0 with hw_def
  set t : ℝ := y 1 with ht_def
  set a : ℝ := Real.sqrt (t ^ 2 + 4) with ha_def
  set b : ℝ := Real.sqrt (w ^ 2 + 4) with hb_def
  set c : ℝ := 5 / 8 - x 0 with hc_def
  have ha_sq : a ^ 2 = t ^ 2 + 4 := by rw [ha_def]; exact Real.sq_sqrt (by positivity)
  have hb_sq : b ^ 2 = w ^ 2 + 4 := by rw [hb_def]; exact Real.sq_sqrt (by positivity)
  have ha2 : 2 ≤ a := by
    have h4 : (2 : ℝ) ^ 2 ≤ t ^ 2 + 4 := by nlinarith only
    simpa [← ha_def] using Real.sqrt_le_sqrt h4
  have hb2 : 2 ≤ b := by
    have h4 : (2 : ℝ) ^ 2 ≤ w ^ 2 + 4 := by nlinarith only
    simpa [← hb_def] using Real.sqrt_le_sqrt h4
  have hu_ge_a : a ≤ y 0 := by nlinarith only [hg0, ht_def, ha_sq, ha2, hy2]
  have hac_pos : 0 < a + c := by linarith only [ha2, hx1, hc_def]
  have h_u_step : (a + c) ^ 2 ≤ (y 0 + c) ^ 2 := by nlinarith only [hu_ge_a, hac_pos]
  have htw : t ≤ w := by linarith only [hg2, hw_def, ht_def]
  have hw_le : w ≤ 3 / 2 := by linarith only [hx0, hw_def]
  have hid : (a + b) * ((a + c) ^ 2 + (t - 27 / 8) ^ 2 - ((b + c) ^ 2 + (w - 27 / 8) ^ 2)) =
      (w - t) * ((27 / 4 - 2 * (w + t)) * (a + b) - 2 * c * (w + t)) := by
    linear_combination (a + b + 2 * c) * ha_sq - (a + b + 2 * c) * hb_sq
  have hbrack_pos : t < w → 0 < (27 / 4 - 2 * (w + t)) * (a + b) - 2 * c * (w + t) := by
    intro hlt
    by_cases hsum : w + t ≤ 0
    · have hc_low : -3 / 8 ≤ c := by linarith only [hx1, hc_def]
      nlinarith only [ha2, hb2, hsum, hc_low]
    · have h5t : 5 * t ≤ 3 * a := five_mul_le_three_mul_sqrt_sq_add_four (htw.trans hw_le)
      have h5w : 5 * w ≤ 3 * b := five_mul_le_three_mul_sqrt_sq_add_four hw_le
      have hc_up : c ≤ 5 / 8 := by linarith only [hx0, hc_def]
      nlinarith only [ha2, hb2, hlt, hw_le, hsum, h5t, h5w, hc_up]
  have h_t_step : (b + c) ^ 2 + (w - 27 / 8) ^ 2 ≤ (a + c) ^ 2 + (t - 27 / 8) ^ 2 := by
    rcases eq_or_lt_of_le htw with hteq | hlt
    · have hab : a = b := by rw [ha_def, hb_def, hteq]
      rw [hab, hteq]
    · have hprod_pos : 0 < (w - t) * ((27 / 4 - 2 * (w + t)) * (a + b) - 2 * c * (w + t)) :=
        mul_pos (sub_pos.2 hlt) (hbrack_pos hlt)
      nlinarith only [ha2, hb2, hid, hprod_pos]
  have hobj_posSol : ex2_1Program.lowerObj (x, ex2_1PosSol x) =
      (1 / 2 : ℝ) * ((b + c) ^ 2 + (w - 27 / 8) ^ 2) := by
    simp only [ex2_1Program_lowerObj, ex2_1PosSol_zero, ex2_1PosSol_one]
    rw [← hw_def, ← hb_def, hc_def]; ring
  have hobj_y : ex2_1Program.lowerObj (x, y) =
      (1 / 2 : ℝ) * ((y 0 + c) ^ 2 + (t - 27 / 8) ^ 2) := by
    simp only [ex2_1Program_lowerObj]; rw [← ht_def, hc_def]; ring
  refine ⟨by linarith only [hobj_posSol, hobj_y, h_u_step, h_t_step], fun heq ↦ ?_⟩
  have htw_eq : t = w := by
    by_contra hne
    have hlt : t < w := lt_of_le_of_ne htw hne
    have hprod_pos : 0 < (w - t) * ((27 / 4 - 2 * (w + t)) * (a + b) - 2 * c * (w + t)) :=
      mul_pos (sub_pos.2 hlt) (hbrack_pos hlt)
    nlinarith only [ha2, hb2, hid, hprod_pos, h_u_step, hobj_posSol, hobj_y, heq]
  have hab : a = b := by rw [ha_def, hb_def, htw_eq]
  have hua : y 0 = a := by
    have hsq_eq : (y 0 + c) ^ 2 = (a + c) ^ 2 := by
      have ht0 : (b + c) ^ 2 + (w - 27 / 8) ^ 2 = (a + c) ^ 2 + (t - 27 / 8) ^ 2 := by
        rw [hab, htw_eq]
      linarith only [hobj_posSol, hobj_y, heq, ht0]
    nlinarith only [hu_ge_a, hac_pos, hsq_eq]
  refine ext_fin2 ?_ (by rw [← ht_def, htw_eq, hw_def]; rfl)
  rw [hua, hab, hb_def, hw_def]; rfl

/-- At `x̄ = 0`, the lower-level optimal solution set is the two-point set `{ȳ, ū}`. -/
theorem ex2_1_lowerSolSet_zero :
    ex2_1Program.lowerSolSet ex2_1XBar = {ex2_1YBar, ex2_1UBar} := by
  have hy_feas : ex2_1Program.IsLowerFeasible ex2_1XBar ex2_1YBar :=
    (BilevelProgram.mem_lowerFeasibleSet_iff _ _ _).1
      (ex2_1_yBar_mem_lowerFeasibleSet (by norm_num))
  have hu_feas : ex2_1Program.IsLowerFeasible ex2_1XBar ex2_1UBar := by
    have h := ex2_1_posSol_mem_lowerFeasibleSet (x := ex2_1XBar) (by norm_num) (by norm_num)
    rwa [ex2_1PosSol_xBar, BilevelProgram.mem_lowerFeasibleSet_iff] at h
  have hfy : ex2_1Program.lowerObj (ex2_1XBar, ex2_1YBar) = 425 / 64 := by norm_num
  have hfu : ex2_1Program.lowerObj (ex2_1XBar, ex2_1UBar) = 425 / 64 := by norm_num
  have hmin : ∀ y', ex2_1Program.IsLowerFeasible ex2_1XBar y' →
      425 / 64 ≤ ex2_1Program.lowerObj (ex2_1XBar, y') := fun y' hy' ↦ by
    rcases ex2_1_eq_yBar_or_two_le ((BilevelProgram.mem_lowerFeasibleSet_iff _ _ _).2 hy') with
      rfl | hy2
    · linarith
    · have hle := (ex2_1_posSol_le_of_two_le (x := ex2_1XBar) (by norm_num) (by norm_num)
        ((BilevelProgram.mem_lowerFeasibleSet_iff _ _ _).2 hy') hy2).1
      rwa [ex2_1PosSol_xBar, hfu] at hle
  ext y
  rw [BilevelProgram.mem_lowerSolSet_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hy, hopt⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases ex2_1_eq_yBar_or_two_le ((BilevelProgram.mem_lowerFeasibleSet_iff _ _ _).2 hy) with
      rfl | hy2
    · exact Or.inl rfl
    · right
      have hboth := ex2_1_posSol_le_of_two_le (x := ex2_1XBar) (by norm_num) (by norm_num)
        ((BilevelProgram.mem_lowerFeasibleSet_iff _ _ _).2 hy) hy2
      rw [ex2_1PosSol_xBar] at hboth
      exact hboth.2 (le_antisymm hboth.1 (hopt ex2_1UBar hu_feas))
  · rcases h with rfl | rfl
    · exact ⟨hy_feas, fun y' hy' ↦ hfy.trans_le (hmin y' hy')⟩
    · exact ⟨hu_feas, fun y' hy' ↦ hfu.trans_le (hmin y' hy')⟩

/-- For `-1 ≤ x_0 < 0`, the unique lower-level optimal solution is `ex2_1YBar = (-2, 0)`. -/
theorem ex2_1_lowerSolSet_neg {x : EuclideanSpace ℝ (Fin 1)} (hx_lo : -1 ≤ x 0)
    (hx_hi : x 0 < 0) :
    ex2_1Program.lowerSolSet x = {ex2_1YBar} := by
  have hy_feas : ex2_1Program.IsLowerFeasible x ex2_1YBar :=
    (BilevelProgram.mem_lowerFeasibleSet_iff _ _ _).1
      (ex2_1_yBar_mem_lowerFeasibleSet (by linarith))
  have hstrict : ∀ y, ex2_1Program.IsLowerFeasible x y → 2 ≤ y 0 →
      ex2_1Program.lowerObj (x, ex2_1YBar) < ex2_1Program.lowerObj (x, y) := by
    intro y hy hy2
    rw [BilevelProgram.isLowerFeasible_def] at hy
    have hg0 : -(y 0) ^ 2 + (y 1) ^ 2 + 4 ≤ 0 := by simpa using hy 0
    have hg2 : x 0 + y 1 - 3 / 2 ≤ 0 := by simpa using hy 2
    set r : ℝ := -x 0 with hr_def
    set s : ℝ := 3 / 2 + r - y 1 with hs_def
    have hr_pos : 0 < r := by linarith only [hx_hi, hr_def]
    have hr_le : r ≤ 1 := by linarith only [hx_lo, hr_def]
    have ht_eq : y 1 = 3 / 2 + r - s := by linarith only [hs_def]
    have hu_sq_full : (3 / 2 + r - s) ^ 2 + 4 ≤ (y 0) ^ 2 := by rw [← ht_eq]; linarith only [hg0]
    have hpyth : (5 / 2 + 3 / 5 * (r - s)) ^ 2 + (4 / 5 * (r - s)) ^ 2 =
        (3 / 2 + r - s) ^ 2 + 4 := by ring
    have hu_sq : (5 / 2 + 3 / 5 * (r - s)) ^ 2 ≤ (y 0) ^ 2 := by
      nlinarith only [hu_sq_full, hpyth, sq_nonneg (4 / 5 * (r - s))]
    have hu_lin : 5 / 2 + 3 / 5 * (r - s) ≤ y 0 := by
      by_cases hsign : 5 / 2 + 3 / 5 * (r - s) ≤ 0
      · linarith only [hy2, hsign]
      · nlinarith only [hy2, hsign, hu_sq]
    have hdiff : 2 * (ex2_1Program.lowerObj (x, y) - ex2_1Program.lowerObj (x, ex2_1YBar)) =
        ((y 0) ^ 2 - ((3 / 2 + r - s) ^ 2 + 4)) +
          (2 * r + 5 / 4) * (y 0 - (5 / 2 + 3 / 5 * (r - s))) +
          2 * (s - 13 / 10 * r) ^ 2 + r * (9 - 9 / 50 * r) := by
      simp only [ex2_1Program_lowerObj, ex2_1YBar_zero, ex2_1YBar_one]
      rw [hr_def, hs_def]; ring
    nlinarith only [hr_pos, hr_le, hu_sq_full, hu_lin, hdiff, sq_nonneg (s - 13 / 10 * r)]
  ext y
  rw [BilevelProgram.mem_lowerSolSet_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hy, hopt⟩ ↦ ?_, fun hy ↦ ?_⟩
  · rcases ex2_1_eq_yBar_or_two_le ((BilevelProgram.mem_lowerFeasibleSet_iff _ _ _).2 hy) with
      rfl | hy2
    · rfl
    · exact absurd (hopt ex2_1YBar hy_feas) (not_le_of_gt (hstrict y hy hy2))
  · subst hy
    refine ⟨hy_feas, fun y' hy' ↦ ?_⟩
    rcases ex2_1_eq_yBar_or_two_le ((BilevelProgram.mem_lowerFeasibleSet_iff _ _ _).2 hy') with
      rfl | hy2
    · exact le_rfl
    · exact (hstrict y' hy' hy2).le

private lemma ex2_1_posSol_lt_yBar {x : EuclideanSpace ℝ (Fin 1)} (hx0 : 0 < x 0)
    (hx1 : x 0 ≤ 1) :
    ex2_1Program.lowerObj (x, ex2_1PosSol x) < ex2_1Program.lowerObj (x, ex2_1YBar) := by
  set w : ℝ := 3 / 2 - x 0 with hw_def
  set b : ℝ := Real.sqrt (w ^ 2 + 4) with hb_def
  have hb_sq : b ^ 2 = w ^ 2 + 4 := by rw [hb_def]; exact Real.sq_sqrt (by positivity)
  have hb_ge2 : 2 ≤ b := by
    have h4 : (2 : ℝ) ^ 2 ≤ w ^ 2 + 4 := by nlinarith only
    simpa [← hb_def] using Real.sqrt_le_sqrt h4
  have hb_lt : b < 5 / 2 := by
    have hlt_sq : b ^ 2 < (5 / 2 : ℝ) ^ 2 := by rw [hb_sq, hw_def]; nlinarith only [hx0, hx1]
    nlinarith only [hb_ge2, hlt_sq]
  have h1 : (b - x 0 + 5 / 8) ^ 2 < (25 / 8 - x 0) ^ 2 := by
    nlinarith only [hx1, hb_ge2, hb_lt]
  simp only [ex2_1Program_lowerObj, ex2_1PosSol_zero, ex2_1PosSol_one, ex2_1YBar_zero,
    ex2_1YBar_one]
  rw [← hw_def, ← hb_def, hw_def]
  nlinarith only [hx0, hx1, h1]

/-- For `0 < x_0 ≤ 1`, the unique lower-level optimal solution is `ex2_1PosSol x`. -/
theorem ex2_1_lowerSolSet_pos {x : EuclideanSpace ℝ (Fin 1)} (hx0 : 0 < x 0) (hx1 : x 0 ≤ 1) :
    ex2_1Program.lowerSolSet x = {ex2_1PosSol x} := by
  have hp_feas : ex2_1Program.IsLowerFeasible x (ex2_1PosSol x) :=
    (BilevelProgram.mem_lowerFeasibleSet_iff _ _ _).1
      (ex2_1_posSol_mem_lowerFeasibleSet hx0.le hx1)
  ext y
  rw [BilevelProgram.mem_lowerSolSet_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hy, hopt⟩ ↦ ?_, fun hy ↦ ?_⟩
  · rcases ex2_1_eq_yBar_or_two_le ((BilevelProgram.mem_lowerFeasibleSet_iff _ _ _).2 hy) with
      rfl | hy2
    · exact absurd (hopt (ex2_1PosSol x) hp_feas) (not_le_of_gt (ex2_1_posSol_lt_yBar hx0 hx1))
    · have hboth := ex2_1_posSol_le_of_two_le hx0.le hx1
        ((BilevelProgram.mem_lowerFeasibleSet_iff _ _ _).2 hy) hy2
      exact hboth.2 (le_antisymm hboth.1 (hopt (ex2_1PosSol x) hp_feas))
  · subst hy
    refine ⟨hp_feas, fun y' hy' ↦ ?_⟩
    rcases ex2_1_eq_yBar_or_two_le ((BilevelProgram.mem_lowerFeasibleSet_iff _ _ _).2 hy') with
      rfl | hy2
    · exact (ex2_1_posSol_lt_yBar hx0 hx1).le
    · exact (ex2_1_posSol_le_of_two_le hx0.le hx1
        ((BilevelProgram.mem_lowerFeasibleSet_iff _ _ _).2 hy') hy2).1

/-! ### Global Optimal Solution of `(BP)` -/

private lemma eq_xBar_of_zero {x : EuclideanSpace ℝ (Fin 1)} (h : x 0 = 0) : x = ex2_1XBar :=
  ext_fin1 h

/-- Strict global optimality of `(ex2_1XBar, ex2_1YBar)` among all upper-feasible `(BP)`-feasible
points `(x, y) ≠ (ex2_1XBar, ex2_1YBar)`. -/
theorem ex2_1_strictGlobalOpt (x : EuclideanSpace ℝ (Fin 1)) (y : EuclideanSpace ℝ (Fin 2))
    (hx : ex2_1IsUpperFeasible x) (hbp : (x, y) ∈ ex2_1Program.bpFeasibleSet)
    (hne : (x, y) ≠ (ex2_1XBar, ex2_1YBar)) :
    ex2_1Program.upperObj (ex2_1XBar, ex2_1YBar) < ex2_1Program.upperObj (x, y) := by
  rw [ex2_1IsUpperFeasible_iff, Set.mem_Icc] at hx
  rw [BilevelProgram.mem_bpFeasibleSet_iff] at hbp
  have hval_bar : ex2_1Program.upperObj (ex2_1XBar, ex2_1YBar) = -6 := by norm_num
  rw [hval_bar]
  rcases lt_trichotomy (x 0) 0 with hneg | hx0 | hpos
  · rw [ex2_1_lowerSolSet_neg hx.1 hneg, Set.mem_singleton_iff] at hbp; subst hbp
    simp only [ex2_1Program_upperObj, ex2_1YBar_zero, ex2_1YBar_one]
    nlinarith only [hneg]
  · have hxeq := eq_xBar_of_zero hx0; subst hxeq
    rw [ex2_1_lowerSolSet_zero, Set.mem_insert_iff, Set.mem_singleton_iff] at hbp
    rcases hbp with rfl | rfl
    · exact absurd rfl hne
    · norm_num
  · rw [ex2_1_lowerSolSet_pos hpos hx.2, Set.mem_singleton_iff] at hbp; subst hbp
    have hge2 : 2 ≤ Real.sqrt ((3 / 2 - x 0) ^ 2 + 4) := by
      have h4 : (2 : ℝ) ^ 2 ≤ (3 / 2 - x 0) ^ 2 + 4 := by nlinarith only
      simpa using Real.sqrt_le_sqrt h4
    simp only [ex2_1Program_upperObj, ex2_1PosSol_zero, ex2_1PosSol_one]
    nlinarith only [hx.2, hge2, sq_nonneg (x 0 - 1)]

/-- `(ex2_1XBar, ex2_1YBar)` is feasible and globally optimal for `ex2_1Program` over all
upper-feasible `(BP)`-feasible pairs `(x, y)`. -/
theorem ex2_1_globalOpt :
    (ex2_1XBar, ex2_1YBar) ∈ ex2_1Program.bpFeasibleSet ∧
      ex2_1IsUpperFeasible ex2_1XBar ∧
      ∀ x y, ex2_1IsUpperFeasible x → (x, y) ∈ ex2_1Program.bpFeasibleSet →
        ex2_1Program.upperObj (ex2_1XBar, ex2_1YBar) ≤ ex2_1Program.upperObj (x, y) := by
  refine ⟨?_, by rw [ex2_1IsUpperFeasible_iff]; norm_num, fun x y hx hbp ↦ ?_⟩
  · rw [BilevelProgram.mem_bpFeasibleSet_iff, ex2_1_lowerSolSet_zero]
    exact Set.mem_insert _ _
  · by_cases h : (x, y) = (ex2_1XBar, ex2_1YBar)
    · rw [h]
    · exact (ex2_1_strictGlobalOpt x y hx hbp h).le

/-! ### Value Function, Subdifferentials at `0`, and Failure of `(VP)` Stationarity -/

/-- For `-1 ≤ x_0 < 0`, the lower-level value function equals `f(x, ex2_1YBar)`. -/
theorem ex2_1_lowerValue_neg {x : EuclideanSpace ℝ (Fin 1)} (hx_lo : -1 ≤ x 0)
    (hx_hi : x 0 < 0) :
    ex2_1Program.lowerValue x = ex2_1Program.lowerObj (x, ex2_1YBar) :=
  (BilevelProgram.lowerValue_eq_of_mem_lowerSolSet
    (by rw [ex2_1_lowerSolSet_neg hx_lo hx_hi]; rfl)).2.1

/-- For `0 ≤ x_0 ≤ 1`, the lower-level value function equals `f(x, ex2_1PosSol x)`. -/
theorem ex2_1_lowerValue_nonneg {x : EuclideanSpace ℝ (Fin 1)} (hx0 : 0 ≤ x 0) (hx1 : x 0 ≤ 1) :
    ex2_1Program.lowerValue x = ex2_1Program.lowerObj (x, ex2_1PosSol x) := by
  rcases eq_or_lt_of_le hx0 with h0 | hpos
  · have hxeq := eq_xBar_of_zero h0.symm; subst hxeq
    exact (BilevelProgram.lowerValue_eq_of_mem_lowerSolSet
      (by rw [ex2_1PosSol_xBar, ex2_1_lowerSolSet_zero]; exact Set.mem_insert_of_mem _ rfl)).2.1
  · exact (BilevelProgram.lowerValue_eq_of_mem_lowerSolSet
      (by rw [ex2_1_lowerSolSet_pos hpos hx1]; rfl)).2.1

private noncomputable def vNegFun (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  ex2_1Program.lowerObj (x, ex2_1YBar)

private noncomputable def vPosFun (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  ex2_1Program.lowerObj (x, ex2_1PosSol x)

private noncomputable def vPosDerivScalar (t : ℝ) : ℝ :=
  (Real.sqrt ((3 / 2 - t) ^ 2 + 4) - t + 5 / 8) *
    (-(3 / 2 - t) / Real.sqrt ((3 / 2 - t) ^ 2 + 4) - 1) - (3 / 2 - t - 27 / 8)

private lemma hasFDerivAt_vNegFun (x : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt vNegFun
      ((x 0 + 11 / 8) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0) x := by
  have hp := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).hasFDerivAt (x := x)
  have h0 := ((((hasFDerivAt_const (-2 : ℝ) x).sub hp).add_const (5 / 8 : ℝ)).pow 2)
  change HasFDerivAt (fun x' : EuclideanSpace ℝ (Fin 1) ↦
    (1 / 2 : ℝ) * ((-2 - x' 0 + 5 / 8) ^ 2 + (0 - 27 / 8) ^ 2)) _ x
  refine ((h0.add_const ((0 - 27 / 8 : ℝ) ^ 2)).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
  ext dx; simp; ring

private lemma hasDerivAt_vPosScalar (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ (1 / 2 : ℝ) *
        ((Real.sqrt ((3 / 2 - s) ^ 2 + 4) - s + 5 / 8) ^ 2 + (3 / 2 - s - 27 / 8) ^ 2))
      (vPosDerivScalar t) t := by
  have hw : HasDerivAt (fun s : ℝ ↦ 3 / 2 - s) (-1) t :=
    (((hasDerivAt_const t (3 / 2 : ℝ)).sub (hasDerivAt_id t)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  have hq : HasDerivAt (fun s : ℝ ↦ (3 / 2 - s) ^ 2 + 4) (-2 * (3 / 2 - t)) t :=
    (((hw.pow 2).add_const (4 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  have hrt : HasDerivAt (fun s : ℝ ↦ Real.sqrt ((3 / 2 - s) ^ 2 + 4))
      (-(3 / 2 - t) / Real.sqrt ((3 / 2 - t) ^ 2 + 4)) t :=
    (hq.sqrt (by positivity)).congr_deriv (by ring)
  have hterm1 : HasDerivAt (fun s : ℝ ↦ (Real.sqrt ((3 / 2 - s) ^ 2 + 4) - s + 5 / 8) ^ 2)
      (2 * (Real.sqrt ((3 / 2 - t) ^ 2 + 4) - t + 5 / 8) *
        (-(3 / 2 - t) / Real.sqrt ((3 / 2 - t) ^ 2 + 4) - 1)) t :=
    ((((hrt.sub (hasDerivAt_id t)).add_const (5 / 8 : ℝ)).pow 2).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp)
  have hterm2 : HasDerivAt (fun s : ℝ ↦ (3 / 2 - s - 27 / 8) ^ 2)
      (-2 * (3 / 2 - t - 27 / 8)) t :=
    (((hw.sub_const (27 / 8 : ℝ)).pow 2).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  exact (((hterm1.add hterm2).const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by dsimp [vPosDerivScalar]; ring)

private lemma hasFDerivAt_vPosFun (x : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt vPosFun
      (vPosDerivScalar (x 0) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0) x := by
  have hp := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).hasFDerivAt (x := x)
  have h := HasFDerivAt.comp x (hasDerivAt_vPosScalar (x 0)).hasFDerivAt hp
  exact h.congr_fderiv (by ext dx; simp [mul_comm])

private lemma vPosDerivScalar_zero : vPosDerivScalar 0 = -25 / 8 := by
  dsimp [vPosDerivScalar]
  have hsq : ((3 / 2 - (0 : ℝ)) ^ 2 + 4) = (5 / 2 : ℝ) ^ 2 := by norm_num
  rw [hsq, Real.sqrt_sq (by norm_num)]; norm_num

private lemma continuous_vPosDerivScalar : Continuous vPosDerivScalar := by
  have hw : Continuous (fun t : ℝ ↦ 3 / 2 - t) := continuous_const.sub continuous_id
  have hrt : Continuous (fun t : ℝ ↦ Real.sqrt ((3 / 2 - t) ^ 2 + 4)) :=
    Real.continuous_sqrt.comp ((hw.pow 2).add continuous_const)
  have hne : ∀ t : ℝ, Real.sqrt ((3 / 2 - t) ^ 2 + 4) ≠ 0 := fun t ↦
    Real.sqrt_ne_zero'.2 (by positivity)
  exact ((hrt.sub continuous_id).add continuous_const).mul
    ((hw.neg.div hrt hne).sub continuous_const) |>.sub (hw.sub continuous_const)

private lemma hasFDerivAt_lowerValue_neg {x : EuclideanSpace ℝ (Fin 1)} (hx_lo : -1 < x 0)
    (hx_hi : x 0 < 0) :
    HasFDerivAt ex2_1Program.lowerValue
      ((x 0 + 11 / 8) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0) x := by
  have hopen : IsOpen {z : EuclideanSpace ℝ (Fin 1) | -1 < z 0 ∧ z 0 < 0} :=
    isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).continuous
  exact (hasFDerivAt_vNegFun x).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (hopen.mem_nhds ⟨hx_lo, hx_hi⟩) fun _ hz ↦
      ex2_1_lowerValue_neg hz.1.le hz.2)

private lemma hasFDerivAt_lowerValue_pos {x : EuclideanSpace ℝ (Fin 1)} (hx0 : 0 < x 0)
    (hx1 : x 0 < 1) :
    HasFDerivAt ex2_1Program.lowerValue
      (vPosDerivScalar (x 0) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0) x := by
  have hopen : IsOpen {z : EuclideanSpace ℝ (Fin 1) | 0 < z 0 ∧ z 0 < 1} :=
    isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).continuous
  exact (hasFDerivAt_vPosFun x).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (hopen.mem_nhds ⟨hx0, hx1⟩) fun _ hz ↦
      ex2_1_lowerValue_nonneg hz.1.le hz.2.le)

private noncomputable def fin1Incl : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ ℝ)

private lemma fin1Incl_apply_zero (t : ℝ) : fin1Incl t 0 = t := rfl
private lemma fin1Incl_eq_toLp (t : ℝ) : fin1Incl t = WithLp.toLp 2 ![t] := ext_fin1 rfl
private lemma fin1Incl_zero_eq_xBar : fin1Incl 0 = ex2_1XBar := ext_fin1 rfl

private lemma posSeq_bounds (k : ℕ) :
    0 < (1 : ℝ) / ((k : ℝ) + 2) ∧ (1 : ℝ) / ((k : ℝ) + 2) < 1 :=
  ⟨by positivity, by rw [div_lt_iff₀ (by positivity)]; linarith⟩

private lemma negSeq_bounds (k : ℕ) :
    -1 < -(1 : ℝ) / ((k : ℝ) + 2) ∧ -(1 : ℝ) / ((k : ℝ) + 2) < 0 :=
  ⟨by rw [lt_div_iff₀ (by positivity)]; linarith,
    div_neg_of_neg_of_pos (by norm_num) (by positivity)⟩

private lemma tendsto_posSeq : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private lemma tendsto_negSeq : Tendsto (fun k : ℕ ↦ -(1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
  (tendsto_const_nhds (x := (-1 : ℝ))).div_atTop
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

/-- The lower-level value function `ex2_1Program.lowerValue` is not differentiable at `0`
because its left derivative `11/8` and right derivative `-25/8` disagree. -/
theorem ex2_1_not_differentiableAt_lowerValue_zero :
    ¬ DifferentiableAt ℝ ex2_1Program.lowerValue ex2_1XBar := by
  intro hdiff
  have hdiff0 : DifferentiableAt ℝ ex2_1Program.lowerValue (fin1Incl 0) :=
    fin1Incl_zero_eq_xBar.symm ▸ hdiff
  have hV : HasDerivAt (ex2_1Program.lowerValue ∘ fin1Incl)
      (fderiv ℝ ex2_1Program.lowerValue (fin1Incl 0) (fin1Incl 1)) 0 :=
    hdiff0.hasFDerivAt.comp_hasDerivAt 0 fin1Incl.hasFDerivAt.hasDerivAt
  have hN : HasDerivAt (vNegFun ∘ fin1Incl) (11 / 8) 0 :=
    ((hasFDerivAt_vNegFun (fin1Incl 0)).comp_hasDerivAt 0
      fin1Incl.hasFDerivAt.hasDerivAt).congr_deriv (by simp [fin1Incl_apply_zero])
  have hP : HasDerivAt (vPosFun ∘ fin1Incl) (-25 / 8) 0 :=
    ((hasFDerivAt_vPosFun (fin1Incl 0)).comp_hasDerivAt 0
      fin1Incl.hasFDerivAt.hasDerivAt).congr_deriv
      (by simp [fin1Incl_apply_zero, vPosDerivScalar_zero])
  have hpos_ne : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_posSeq, Eventually.of_forall fun k ↦ (posSeq_bounds k).1.ne'⟩
  have hneg_ne : Tendsto (fun k : ℕ ↦ -(1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_negSeq, Eventually.of_forall fun k ↦ (negSeq_bounds k).2.ne⟩
  have hV0_neg : ex2_1Program.lowerValue (fin1Incl 0) = vNegFun (fin1Incl 0) := by
    rw [fin1Incl_zero_eq_xBar, ex2_1_lowerValue_nonneg (by norm_num) (by norm_num),
      ex2_1PosSol_xBar]
    dsimp [vNegFun]; norm_num
  have hV0_pos : ex2_1Program.lowerValue (fin1Incl 0) = vPosFun (fin1Incl 0) := by
    rw [fin1Incl_zero_eq_xBar, ex2_1_lowerValue_nonneg (by norm_num) (by norm_num)]; rfl
  have ha_neg : fderiv ℝ ex2_1Program.lowerValue (fin1Incl 0) (fin1Incl 1) = 11 / 8 :=
    tendsto_nhds_unique (hV.tendsto_slope_zero.comp hneg_ne)
      ((hN.tendsto_slope_zero.comp hneg_ne).congr fun k ↦ by
        dsimp only [Function.comp_def]
        rw [zero_add, hV0_neg, ex2_1_lowerValue_neg (negSeq_bounds k).1.le (negSeq_bounds k).2]
        rfl)
  have ha_pos : fderiv ℝ ex2_1Program.lowerValue (fin1Incl 0) (fin1Incl 1) = -25 / 8 :=
    tendsto_nhds_unique (hV.tendsto_slope_zero.comp hpos_ne)
      ((hP.tendsto_slope_zero.comp hpos_ne).congr fun k ↦ by
        dsimp only [Function.comp_def]
        rw [zero_add, hV0_pos,
          ex2_1_lowerValue_nonneg (posSeq_bounds k).1.le (posSeq_bounds k).2.le]
        rfl)
  linarith

/-- Exact Bouligand subdifferential `∂V(0) = {-25/8, 11/8}` of `ex2_1Program.lowerValue` at
`ex2_1XBar`. -/
theorem ex2_1_bouligandSubdiff_zero :
    bouligandSubdiff ex2_1Program.lowerValue ex2_1XBar =
      {WithLp.toLp 2 ![-25 / 8], WithLp.toLp 2 ![11 / 8]} := by
  ext v
  rw [mem_bouligandSubdiff_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨u, hu_lim, hu_diff, hg_lim⟩ ↦ ?_, fun hv ↦ ?_⟩
  · have hu0_lim : Tendsto (fun k ↦ u k 0) atTop (𝓝 0) :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).continuous.tendsto ex2_1XBar).comp
        hu_lim).congr fun _ ↦ rfl
    have hg0_lim : Tendsto (fun k ↦ gradient ex2_1Program.lowerValue (u k) 0) atTop (𝓝 (v 0)) :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).continuous.tendsto v).comp
        hg_lim).congr fun _ ↦ rfl
    have hu_ne : ∀ k, u k 0 ≠ 0 := fun k h0 ↦
      ex2_1_not_differentiableAt_lowerValue_zero (eq_xBar_of_zero h0 ▸ hu_diff k)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
      (hu0_lim.eventually (isOpen_Ioo.mem_nhds (by norm_num : (0 : ℝ) ∈ Set.Ioo (-1) 1)))
    by_cases hcof : ∀ M : ℕ, ∃ k ≥ M, 0 < u k 0
    · left
      choose φ hφ_ge hφ_pos using fun n : ℕ ↦ hcof (N + n)
      have hφ_top : Tendsto φ atTop atTop :=
        tendsto_atTop_mono (fun n ↦ by have := hφ_ge n; dsimp only [id]; omega) tendsto_id
      have hlim2 : Tendsto (fun n ↦ vPosDerivScalar (u (φ n) 0)) atTop (𝓝 (-25 / 8)) := by
        rw [← vPosDerivScalar_zero]
        exact (continuous_vPosDerivScalar.tendsto 0).comp (hu0_lim.comp hφ_top)
      refine ext_fin1 (tendsto_nhds_unique (hg0_lim.comp hφ_top) (hlim2.congr fun n ↦ ?_))
      dsimp only [Function.comp_def]
      have hlt1 : u (φ n) 0 < 1 := (hN (φ n) (by have := hφ_ge n; omega)).2
      rw [gradient_fin1_of_hasFDerivAt (hasFDerivAt_lowerValue_pos (hφ_pos n) hlt1)]
      rfl
    · right
      push Not at hcof; obtain ⟨M, hM⟩ := hcof
      have hev_neg : (fun k ↦ gradient ex2_1Program.lowerValue (u k) 0) =ᶠ[atTop]
          fun k ↦ u k 0 + 11 / 8 :=
        Filter.eventually_atTop.2 ⟨max N M, fun k hk ↦ by
          dsimp only
          rw [gradient_fin1_of_hasFDerivAt (hasFDerivAt_lowerValue_neg
            (hN k (le_of_max_le_left hk)).1
            (lt_of_le_of_ne (hM k (le_of_max_le_right hk)) (hu_ne k)))]
          rfl⟩
      have hlim2 : Tendsto (fun k ↦ u k 0 + 11 / 8) atTop (𝓝 (11 / 8)) := by
        simpa using hu0_lim.add_const (11 / 8 : ℝ)
      exact ext_fin1 (tendsto_nhds_unique hg0_lim (hlim2.congr' hev_neg.symm))
  · rcases hv with rfl | rfl
    · refine ⟨fun k ↦ fin1Incl ((1 : ℝ) / ((k : ℝ) + 2)),
        fin1Incl_zero_eq_xBar ▸ (fin1Incl.continuous.tendsto 0).comp tendsto_posSeq,
        fun k ↦ (hasFDerivAt_lowerValue_pos (posSeq_bounds k).1
          (posSeq_bounds k).2).differentiableAt, ?_⟩
      have hge : (fun k : ℕ ↦ gradient ex2_1Program.lowerValue
          (fin1Incl ((1 : ℝ) / ((k : ℝ) + 2)))) =
          fun k : ℕ ↦ fin1Incl (vPosDerivScalar ((1 : ℝ) / ((k : ℝ) + 2))) := funext fun k ↦ by
        rw [gradient_fin1_of_hasFDerivAt
          (hasFDerivAt_lowerValue_pos (posSeq_bounds k).1 (posSeq_bounds k).2)]
        exact ext_fin1 rfl
      rw [hge, ← fin1Incl_eq_toLp]
      have hval := (continuous_vPosDerivScalar.tendsto 0).comp tendsto_posSeq
      rw [vPosDerivScalar_zero] at hval
      exact (fin1Incl.continuous.tendsto (-25 / 8)).comp hval
    · refine ⟨fun k ↦ fin1Incl (-(1 : ℝ) / ((k : ℝ) + 2)),
        fin1Incl_zero_eq_xBar ▸ (fin1Incl.continuous.tendsto 0).comp tendsto_negSeq,
        fun k ↦ (hasFDerivAt_lowerValue_neg (negSeq_bounds k).1
          (negSeq_bounds k).2).differentiableAt, ?_⟩
      have hge : (fun k : ℕ ↦ gradient ex2_1Program.lowerValue
          (fin1Incl (-(1 : ℝ) / ((k : ℝ) + 2)))) =
          fun k : ℕ ↦ fin1Incl (-(1 : ℝ) / ((k : ℝ) + 2) + 11 / 8) := funext fun k ↦ by
        rw [gradient_fin1_of_hasFDerivAt
          (hasFDerivAt_lowerValue_neg (negSeq_bounds k).1 (negSeq_bounds k).2)]
        exact ext_fin1 rfl
      rw [hge, ← fin1Incl_eq_toLp]
      have hseq : Tendsto (fun k : ℕ ↦ -(1 : ℝ) / ((k : ℝ) + 2) + 11 / 8) atTop (𝓝 (11 / 8)) := by
        simpa using tendsto_negSeq.add_const (11 / 8 : ℝ)
      exact (fin1Incl.continuous.tendsto (11 / 8)).comp hseq

/-- Convex-hull representation of `∂^c V(0)` for `ex2_1Program`. -/
theorem ex2_1_clarkeSubdiffVec_zero_eq_convexHull :
    clarkeSubdiffVec ex2_1Program.lowerValue ex2_1XBar =
      convexHull ℝ {WithLp.toLp 2 ![-25 / 8], WithLp.toLp 2 ![11 / 8]} := by
  rw [clarkeSubdiffVec_def, ex2_1_bouligandSubdiff_zero]

/-- Exact Clarke subdifferential `∂^c V(0) = {v : v_0 ∈ [-25/8, 11/8]}` of
`ex2_1Program.lowerValue` at `ex2_1XBar`. -/
theorem ex2_1_clarkeSubdiffVec_zero :
    clarkeSubdiffVec ex2_1Program.lowerValue ex2_1XBar =
      {v : EuclideanSpace ℝ (Fin 1) | v 0 ∈ Set.Icc (-25 / 8) (11 / 8)} := by
  rw [ex2_1_clarkeSubdiffVec_zero_eq_convexHull]
  refine Set.Subset.antisymm (convexHull_min ?_ ?_) ?_
  · intro w hw; rcases hw with rfl | rfl <;> simp [Set.mem_Icc] <;> norm_num
  · rintro v₁ hv₁ v₂ hv₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, Set.mem_Icc] at hv₁ hv₂ ⊢
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    constructor <;> nlinarith
  · intro v hv
    simp only [Set.mem_ofPred_eq, Set.mem_Icc] at hv
    set a : ℝ := (11 / 8 - v 0) / (36 / 8)
    set b : ℝ := (v 0 + 25 / 8) / (36 / 8)
    have ha : 0 ≤ a := div_nonneg (by linarith) (by norm_num)
    have hb : 0 ≤ b := div_nonneg (by linarith) (by norm_num)
    have hab : a + b = 1 := by dsimp [a, b]; ring
    have hv_eq : v = a • (WithLp.toLp 2 ![-25 / 8] : EuclideanSpace ℝ (Fin 1)) +
        b • (WithLp.toLp 2 ![11 / 8] : EuclideanSpace ℝ (Fin 1)) :=
      ext_fin1 (by simp [a, b]; ring)
    rw [hv_eq]
    exact mem_convexHull_iff.2 fun t hst hconv ↦
      hconv (hst (Set.mem_insert _ _)) (hst (Set.mem_insert_of_mem _ rfl)) ha hb hab

/-- Active lower-level constraint index set `I(x̄, ȳ) = {0, 1}` at `(0, (-2, 0))`. -/
theorem ex2_1_activeSet_yBar : ex2_1Program.activeSet ex2_1XBar ex2_1YBar = {0, 1} := by
  ext i; rw [BilevelProgram.mem_activeSet_iff]; fin_cases i <;> simp <;> norm_num

/-- Feasibility of `(ex2_1XBar, ex2_1YBar)` for the value-function formulation `(VP)`. -/
theorem ex2_1_isVPFeasible : ex2_1Program.IsVPFeasible ex2_1XBar ex2_1YBar := by
  rw [BilevelProgram.isVPFeasible_iff_mem_lowerSolSet, ex2_1_lowerSolSet_zero]
  exact Set.mem_insert _ _

private lemma ex2_1_lam0_eq_of_yBar_stationarity {lam0 : ℝ} {lam : Fin 3 → ℝ}
    (hy_eq : ex2_1Program.upperGradY ex2_1XBar ex2_1YBar +
      lam0 • ex2_1Program.lowerGradY ex2_1XBar ex2_1YBar +
      ∑ i ∈ ex2_1Program.activeSet ex2_1XBar ex2_1YBar,
        lam i • ex2_1Program.lowerConGradY i ex2_1XBar ex2_1YBar = 0) :
    lam0 = 8 / 27 := by
  rw [ex2_1_activeSet_yBar] at hy_eq
  have hy1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hy_eq
  simp only [Finset.sum_insert (by decide : (0 : Fin 3) ∉ ({1} : Finset (Fin 3))),
    Finset.sum_singleton, ex2_1_upperGradY, ex2_1_lowerGradY, ex2_1_lowerConGradY_zero,
    ex2_1_lowerConGradY_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    PiLp.zero_apply] at hy1
  norm_num [ex2_1XBar_zero, ex2_1YBar_zero, ex2_1YBar_one] at hy1
  linarith

/-- Even with upper-level inequality multipliers `lamG1, lamG2 ≥ 0` complementary to
`G_1(x̄) = -1` and `G_2(x̄) = -1`, the `(VP)` Clarke KKT conditions have no solution at
`(ex2_1XBar, ex2_1YBar)`. -/
theorem ex2_1_not_vpKKT_with_upperCon :
    ¬ ∃ (lam0 : ℝ) (lam : Fin 3 → ℝ) (lamG1 lamG2 : ℝ),
      0 ≤ lam0 ∧ (∀ i, 0 ≤ lam i) ∧ 0 ≤ lamG1 ∧ 0 ≤ lamG2 ∧
      (∀ i, lam i * ex2_1Program.lowerCon i (ex2_1XBar, ex2_1YBar) = 0) ∧
      lamG1 * ex2_1UpperCon1 ex2_1XBar = 0 ∧
      lamG2 * ex2_1UpperCon2 ex2_1XBar = 0 ∧
      (∃ v ∈ clarkeSubdiffVec ex2_1Program.lowerValue ex2_1XBar,
        ex2_1Program.upperGradX ex2_1XBar ex2_1YBar +
          lam0 • (ex2_1Program.lowerGradX ex2_1XBar ex2_1YBar - v) +
          ∑ i ∈ ex2_1Program.activeSet ex2_1XBar ex2_1YBar,
            lam i • ex2_1Program.lowerConGradX i ex2_1XBar ex2_1YBar +
          lamG1 • gradient ex2_1UpperCon1 ex2_1XBar +
          lamG2 • gradient ex2_1UpperCon2 ex2_1XBar = 0) ∧
      ex2_1Program.upperGradY ex2_1XBar ex2_1YBar +
        lam0 • ex2_1Program.lowerGradY ex2_1XBar ex2_1YBar +
        ∑ i ∈ ex2_1Program.activeSet ex2_1XBar ex2_1YBar,
          lam i • ex2_1Program.lowerConGradY i ex2_1XBar ex2_1YBar = 0 := by
  rintro ⟨lam0, lam, lamG1, lamG2, _, _, _, _, _, hc1, hc2, ⟨v, hv, hx_eq⟩, hy_eq⟩
  have hG1 : lamG1 = 0 := by simp [ex2_1UpperCon1_def] at hc1; linarith
  have hG2 : lamG2 = 0 := by simp [ex2_1UpperCon2_def] at hc2; linarith
  have hlam0 := ex2_1_lam0_eq_of_yBar_stationarity hy_eq
  subst hG1; subst hG2
  rw [ex2_1_clarkeSubdiffVec_zero, Set.mem_ofPred_eq, Set.mem_Icc] at hv
  rw [ex2_1_activeSet_yBar] at hx_eq
  have hx0 := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) hx_eq
  simp only [zero_smul, add_zero,
    Finset.sum_insert (by decide : (0 : Fin 3) ∉ ({1} : Finset (Fin 3))),
    Finset.sum_singleton, ex2_1_upperGradX, ex2_1_lowerGradX, ex2_1_lowerConGradX_zero,
    ex2_1_lowerConGradX_one, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    PiLp.zero_apply] at hx0
  norm_num [ex2_1XBar_zero, ex2_1YBar_zero, hlam0] at hx0
  linarith [hv.1]

/-- Failure of Clarke stationarity for `(VP)` at the global optimal solution
`(ex2_1XBar, ex2_1YBar)`. -/
theorem ex2_1_not_isVPStationary : ¬ ex2_1Program.IsVPStationary ex2_1XBar ex2_1YBar := by
  rw [BilevelProgram.isVPStationary_def]
  rintro ⟨_, lam0, lam, hlam0, hlam, hcomp, ⟨v, hv, hx⟩, hy⟩
  exact ex2_1_not_vpKKT_with_upperCon
    ⟨lam0, lam, 0, 0, hlam0, hlam, le_rfl, le_rfl, hcomp, by simp, by simp,
      ⟨v, hv, by simpa using hx⟩, hy⟩

/-! ### Failure of `(KP)` and `(CP)` Feasibility at `(xBar, yBar)` -/

/-- The lower-level KKT multiplier set `M(x̄, ȳ)` at `(0, (-2, 0))` is empty. -/
theorem ex2_1_lowerMultiplierSet_yBar_empty :
    ex2_1Program.lowerMultiplierSet ex2_1XBar ex2_1YBar = ∅ := by
  ext s
  rw [BilevelProgram.mem_lowerMultiplierSet_iff]
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨hkkt, _, hsum⟩
  rw [Fin.sum_univ_three] at hsum
  simp only [ex2_1Program_lowerCon_zero, ex2_1Program_lowerCon_one, ex2_1Program_lowerCon_two,
    ex2_1XBar_zero, ex2_1YBar_zero, ex2_1YBar_one] at hsum
  have hs2 : s 2 = 0 := by linarith
  have hk1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hkkt
  rw [ex2_1_kktMapY] at hk1; simp [hs2] at hk1

/-- For every multiplier candidate `s`, `(ex2_1XBar, ex2_1YBar, s)` is infeasible for `(KP)`. -/
theorem ex2_1_not_isKPFeasible (s : EuclideanSpace ℝ (Fin 3)) :
    ¬ ex2_1Program.IsKPFeasible ex2_1XBar ex2_1YBar s := by
  rw [BilevelProgram.isKPFeasible_iff_isLowerKKTPair, BilevelProgram.isLowerKKTPair_def,
    ex2_1_lowerMultiplierSet_yBar_empty]
  exact fun h ↦ h.2

/-- For every multiplier candidate `s`, `(ex2_1XBar, ex2_1YBar, s)` is infeasible for `(CP)`. -/
theorem ex2_1_not_isCPFeasible (s : EuclideanSpace ℝ (Fin 3)) :
    ¬ ex2_1Program.IsCPFeasible ex2_1XBar ex2_1YBar s := by
  rw [BilevelProgram.isCPFeasible_def]; exact fun h ↦ ex2_1_not_isKPFeasible s h.2

/-! ### Success of `(SVF)`: Feasibility, Global Optimality, and Strict W-Stationarity -/

/-- `(ex2_1XBar, ex2_1YBar, ex2_1UBar, ex2_1SBar)` is feasible for `(SVF)`. -/
theorem ex2_1_isSVFFeasible :
    ex2_1Program.IsSVFFeasible ex2_1XBar ex2_1YBar ex2_1UBar ex2_1SBar := by
  rw [BilevelProgram.isSVFFeasible_def, BilevelProgram.isLowerFeasible_def]
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · rw [ex2_1_kktMapY]; refine ext_fin2 ?_ ?_ <;> simp <;> norm_num
  · intro i; fin_cases i <;> simp <;> norm_num
  · intro i; fin_cases i <;> simp <;> norm_num

private lemma ex2_1_eq_posSol_of_isLowerKKTPair_pos {x : EuclideanSpace ℝ (Fin 1)}
    {u : EuclideanSpace ℝ (Fin 2)} {s : EuclideanSpace ℝ (Fin 3)}
    (hx0 : 0 < x 0) (hx1 : x 0 ≤ 1) (hkkt : ex2_1Program.IsLowerKKTPair x u s) :
    u = ex2_1PosSol x := by
  rw [BilevelProgram.isLowerKKTPair_iff] at hkkt
  obtain ⟨hfea, hmap, hs_nn, hcomp⟩ := hkkt
  have hmap0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hmap
  have hmap1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hmap
  rw [ex2_1_kktMapY] at hmap0 hmap1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.zero_apply] at hmap0 hmap1
  have hu2 : 2 ≤ u 0 := by
    rcases ex2_1_eq_yBar_or_two_le ((BilevelProgram.mem_lowerFeasibleSet_iff _ _ _).2 hfea) with
      rfl | hu2
    · exfalso
      have hc2 := hcomp 2; simp only [ex2_1Program_lowerCon_two, ex2_1YBar_one] at hc2
      have hs2 : s 2 = 0 := by nlinarith only [hx1, hc2]
      simp only [ex2_1YBar_one, hs2] at hmap1; linarith
    · exact hu2
  rw [BilevelProgram.isLowerFeasible_def] at hfea
  have hg0 : -(u 0) ^ 2 + (u 1) ^ 2 + 4 ≤ 0 := by simpa using hfea 0
  have hg1 : (u 0 - 1) ^ 2 + (u 1) ^ 2 - 9 ≤ 0 := by simpa using hfea 1
  have hg2 : x 0 + u 1 - 3 / 2 ≤ 0 := by simpa using hfea 2
  have hs0_pos : 0 < s 0 := by nlinarith only [hu2, hx1, hs_nn 1, hmap0]
  have hg0_eq : (u 0) ^ 2 = (u 1) ^ 2 + 4 := by
    have hc0 := hcomp 0; simp only [ex2_1Program_lowerCon_zero] at hc0
    nlinarith only [hs0_pos, hc0]
  have hu1_pos : 0 < u 1 := by
    by_contra hle; push Not at hle
    have hc2 := hcomp 2; simp only [ex2_1Program_lowerCon_two] at hc2
    have hs2 : s 2 = 0 := by nlinarith only [hx1, hle, hc2]
    nlinarith only [hle, hs_nn 0, hs_nn 1, hs2, hmap1]
  have hu1_lt : u 1 < 3 / 2 := by linarith only [hx0, hg2]
  have hu0_lt : u 0 < 5 / 2 := by nlinarith only [hu2, hu1_pos, hu1_lt, hg0_eq]
  have hs1_zero : s 1 = 0 := by
    have hc1 := hcomp 1; simp only [ex2_1Program_lowerCon_one] at hc1
    have hg1_neg : (u 0 - 1) ^ 2 + (u 1) ^ 2 - 9 < 0 := by
      nlinarith only [hu2, hu0_lt, hu1_pos, hu1_lt]
    nlinarith only [hc1, hg1_neg]
  have hs2_ne : s 2 ≠ 0 := by
    intro hs2
    have hrel : (2 * u 1 - 27 / 8) * u 0 + (-x 0 + 5 / 8) * u 1 = 0 := by
      linear_combination u 1 * hmap0 + u 0 * hmap1 - 2 * u 1 * (u 0 - 1) * hs1_zero -
        2 * u 0 * u 1 * hs1_zero - u 0 * hs2
    have h53 : 5 * u 1 < 3 * u 0 := by
      nlinarith only [hu2, hu1_pos, hu1_lt, hg0_eq, sq_nonneg (3 * u 0 - 5 * u 1)]
    nlinarith only [hu2, hu1_pos, hu1_lt, hx0, hrel, h53]
  have hu1_eq : u 1 = 3 / 2 - x 0 := by
    have hc2 := hcomp 2; simp only [ex2_1Program_lowerCon_two] at hc2
    linarith [(mul_eq_zero.1 hc2).resolve_left hs2_ne]
  have hu0_eq : u 0 = Real.sqrt ((3 / 2 - x 0) ^ 2 + 4) := by
    have hsq : (u 0) ^ 2 = (3 / 2 - x 0) ^ 2 + 4 := by rw [hg0_eq, hu1_eq]
    calc u 0 = Real.sqrt ((u 0) ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ = Real.sqrt ((3 / 2 - x 0) ^ 2 + 4) := congrArg Real.sqrt hsq
  exact ext_fin2 hu0_eq hu1_eq

/-- `(ex2_1XBar, ex2_1YBar, ex2_1UBar, ex2_1SBar)` is globally optimal for `(SVF)` among all
points `(x, y, u, s)` with upper-feasible `x`. -/
theorem ex2_1_isSVFSolOn :
    ex2_1Program.IsSVFSolOn
      {p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) | ex2_1IsUpperFeasible p.1}
      ex2_1XBar ex2_1YBar ex2_1UBar ex2_1SBar := by
  rw [BilevelProgram.isSVFSolOn_iff]
  refine ⟨by simp [ex2_1IsUpperFeasible_iff], ex2_1_isSVFFeasible, fun x y u s hx hfeas ↦ ?_⟩
  simp only [Set.mem_ofPred_eq, ex2_1IsUpperFeasible_iff, Set.mem_Icc] at hx
  rw [BilevelProgram.isSVFFeasible_iff_isLowerKKTPair] at hfeas
  obtain ⟨hf_le, hkkt, hy_feas⟩ := hfeas
  have hval_bar : ex2_1Program.upperObj (ex2_1XBar, ex2_1YBar) = -6 := by norm_num
  rw [hval_bar]
  rcases ex2_1_eq_yBar_or_two_le ((BilevelProgram.mem_lowerFeasibleSet_iff _ _ _).2 hy_feas) with
    rfl | hy2
  · rcases le_or_gt (x 0) 0 with hx_le | hx_pos
    · simp only [ex2_1Program_upperObj, ex2_1YBar_zero, ex2_1YBar_one]
      nlinarith only [hx_le]
    · exfalso
      have hu_eq := ex2_1_eq_posSol_of_isLowerKKTPair_pos hx_pos hx.2 hkkt; subst hu_eq
      linarith [ex2_1_posSol_lt_yBar hx_pos hx.2]
  · rw [BilevelProgram.isLowerFeasible_def] at hy_feas
    have hg1 : (y 0 - 1) ^ 2 + (y 1) ^ 2 - 9 ≤ 0 := by simpa using hy_feas 1
    have hy1_lo : -3 < y 1 := by nlinarith only [hy2, hg1, sq_nonneg (y 0 - 1)]
    simp only [ex2_1Program_upperObj]
    nlinarith only [hy2, hy1_lo, sq_nonneg (x 0 - 1)]

/-- Active lower-level constraint index set `I(x̄, ū) = {0, 2}` at `(0, (5/2, 3/2))`. -/
theorem ex2_1_activeSet_uBar : ex2_1Program.activeSet ex2_1XBar ex2_1UBar = {0, 2} := by
  ext i; rw [BilevelProgram.mem_activeSet_iff]; fin_cases i <;> simp <;> norm_num

/-- Strongly active lower-level index set `I_g(x̄, ū) = {0}` at `(x̄, ū, s̄)`. -/
theorem ex2_1_indexIg : ex2_1Program.indexIg ex2_1XBar ex2_1UBar ex2_1SBar = {0} := by
  ext i; rw [BilevelProgram.mem_indexIg_iff]; fin_cases i <;> simp; norm_num

/-- Biactive lower-level index set `I_0(x̄, ū) = {2}` at `(x̄, ū, s̄)`. -/
theorem ex2_1_indexI0 : ex2_1Program.indexI0 ex2_1XBar ex2_1UBar ex2_1SBar = {2} := by
  ext i; rw [BilevelProgram.mem_indexI0_iff]; fin_cases i <;> simp; norm_num

/-- Inactive lower-level index set `I_s(x̄, ū) = {1}` at `(x̄, ū, s̄)`. -/
theorem ex2_1_indexIs : ex2_1Program.indexIs ex2_1XBar ex2_1UBar ex2_1SBar = {1} := by
  ext i; rw [BilevelProgram.mem_indexIs_iff]; fin_cases i <;> simp; norm_num

/-- Surrogate value inequality multiplier `λ_0 = 8/27` for `(SVF)` at `(x̄, ȳ, ū, s̄)`. -/
noncomputable def ex2_1Lam0 : ℝ := 8 / 27
/-- Definitional unfolding of `ex2_1Lam0`. -/
theorem ex2_1Lam0_def : ex2_1Lam0 = 8 / 27 := rfl

/-- Primal lower-level constraint multiplier `λ = (0, 35/81, 0)` for `(SVF)` at `(x̄, ȳ, ū, s̄)`. -/
noncomputable def ex2_1Lam : Fin 3 → ℝ := ![0, 35 / 81, 0]
/-- Definitional unfolding of `ex2_1Lam`. -/
theorem ex2_1Lam_def : ex2_1Lam = ![0, 35 / 81, 0] := rfl

/-- Stationarity-equation multiplier `μ_φ = (-10/69, -50/207)` for `(SVF)` at `(x̄, ȳ, ū, s̄)`. -/
noncomputable def ex2_1MuPhi : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-10 / 69, -50 / 207]
/-- Definitional unfolding of `ex2_1MuPhi`. -/
theorem ex2_1MuPhi_def : ex2_1MuPhi = WithLp.toLp 2 ![-10 / 69, -50 / 207] := rfl

/-- Complementarity multiplier `μ^g = (-221/1242, 0, 12/23)` for `(SVF)` at `(x̄, ȳ, ū, s̄)`. -/
noncomputable def ex2_1MuG : Fin 3 → ℝ := ![-221 / 1242, 0, 12 / 23]
/-- Definitional unfolding of `ex2_1MuG`. -/
theorem ex2_1MuG_def : ex2_1MuG = ![-221 / 1242, 0, 12 / 23] := rfl

/-- `(ex2_1XBar, ex2_1YBar, ex2_1UBar, ex2_1SBar)` satisfies `IsWStationarySVFWith` for
`ex2_1Program` with the rational multipliers `(ex2_1Lam0, ex2_1Lam, ex2_1MuPhi, ex2_1MuG)`. -/
theorem ex2_1_isWStationarySVFWith :
    ex2_1Program.IsWStationarySVFWith ex2_1XBar ex2_1YBar ex2_1UBar ex2_1SBar
      ex2_1Lam0 ex2_1Lam ex2_1MuPhi ex2_1MuG := by
  rw [BilevelProgram.isWStationarySVFWith_def]
  refine ⟨ex2_1_isSVFFeasible, by rw [ex2_1Lam0_def]; norm_num, ?_,
    by rw [ex2_1Lam0_def]; norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; rw [ex2_1Lam_def]; fin_cases i <;> simp; norm_num
  · rw [ex2_1_activeSet_yBar, ex2_1_activeSet_uBar, ex2_1_upperGradX, ex2_1_lowerGradX,
      ex2_1_lowerGradX, ex2_1_kktJacXAdjoint]
    refine ext_fin1 ?_
    simp [Finset.sum_insert, ex2_1_lowerConGradX_zero, ex2_1_lowerConGradX_one,
      ex2_1_lowerConGradX_two, ex2_1Lam0_def, ex2_1Lam_def, ex2_1MuPhi_def, ex2_1MuG_def]
    norm_num
  · rw [ex2_1_activeSet_yBar, ex2_1_upperGradY, ex2_1_lowerGradY]
    refine ext_fin2 ?_ ?_ <;>
      simp [Finset.sum_insert, ex2_1_lowerConGradY_zero, ex2_1_lowerConGradY_one,
        ex2_1Lam0_def, ex2_1Lam_def]; norm_num
  · rw [ex2_1_activeSet_uBar, ex2_1_lowerGradY, ex2_1_kktJacUAdjoint]
    refine ext_fin2 ?_ ?_ <;>
      simp [Finset.sum_insert, ex2_1_lowerConGradY_zero, ex2_1_lowerConGradY_two,
        ex2_1Lam0_def, ex2_1MuPhi_def, ex2_1MuG_def] <;> norm_num
  · intro i hi; rw [ex2_1_indexIs, Finset.mem_singleton] at hi; subst hi; rfl
  · intro i hi; rw [ex2_1_indexIg, Finset.mem_singleton] at hi; subst hi
    rw [ex2_1_lowerConGradY_zero, inner_fin2, ex2_1MuPhi_def]; simp; norm_num

/-- `(ex2_1XBar, ex2_1YBar, ex2_1UBar, ex2_1SBar)` is a W-stationary point of `(SVF)`. -/
theorem ex2_1_isWStationarySVF :
    ex2_1Program.IsWStationarySVF ex2_1XBar ex2_1YBar ex2_1UBar ex2_1SBar :=
  ⟨ex2_1Lam0, ex2_1Lam, ex2_1MuPhi, ex2_1MuG, ex2_1_isWStationarySVFWith⟩

/-- Every W-stationary multiplier tuple `(lam0, lam, μPhi, μg)` for `(SVF)` at
`(ex2_1XBar, ex2_1YBar, ex2_1UBar, ex2_1SBar)` uniquely forces `lam0 = 8/27`,
`μPhi = (-10/69, -50/207)`, and `μg = (-221/1242, 0, 12/23)`. -/
theorem ex2_1_wStationarySVF_unique_multipliers {lam0 : ℝ} {lam : Fin 3 → ℝ}
    {μPhi : EuclideanSpace ℝ (Fin 2)} {μg : Fin 3 → ℝ}
    (hw : ex2_1Program.IsWStationarySVFWith ex2_1XBar ex2_1YBar ex2_1UBar ex2_1SBar
      lam0 lam μPhi μg) :
    lam0 = ex2_1Lam0 ∧ μPhi = ex2_1MuPhi ∧ μg = ex2_1MuG := by
  rw [BilevelProgram.isWStationarySVFWith_def] at hw
  obtain ⟨_, _, _, _, hx_eq, hy_eq, hu_eq, his, hig⟩ := hw
  have hlam0 := ex2_1_lam0_eq_of_yBar_stationarity hy_eq
  rw [ex2_1_activeSet_yBar, ex2_1_activeSet_uBar] at hx_eq
  rw [ex2_1_activeSet_uBar] at hu_eq
  have hx0 := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) hx_eq
  simp only [Finset.sum_insert (by decide : (0 : Fin 3) ∉ ({1} : Finset (Fin 3))),
    Finset.sum_insert (by decide : (0 : Fin 3) ∉ ({2} : Finset (Fin 3))),
    Finset.sum_singleton, ex2_1_upperGradX, ex2_1_lowerGradX, ex2_1_lowerConGradX_zero,
    ex2_1_lowerConGradX_one, ex2_1_lowerConGradX_two, ex2_1_kktJacXAdjoint,
    PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at hx0
  norm_num [ex2_1XBar_zero, ex2_1YBar_zero, ex2_1UBar_zero] at hx0
  have hu0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hu_eq
  have hu1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hu_eq
  simp only [Finset.sum_insert (by decide : (0 : Fin 3) ∉ ({2} : Finset (Fin 3))),
    Finset.sum_singleton, ex2_1_lowerGradY, ex2_1_lowerConGradY_zero, ex2_1_lowerConGradY_two,
    ex2_1_kktJacUAdjoint, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
    PiLp.zero_apply] at hu0 hu1
  norm_num [ex2_1XBar_zero, ex2_1UBar_zero, ex2_1UBar_one, ex2_1SBar_zero, ex2_1SBar_one]
    at hu0 hu1
  have hig0 := hig 0 (by rw [ex2_1_indexIg]; exact Finset.mem_singleton_self 0)
  rw [ex2_1_lowerConGradY_zero, inner_fin2] at hig0
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ex2_1UBar_zero, ex2_1UBar_one] at hig0
  have his1 := his 1 (by rw [ex2_1_indexIs]; exact Finset.mem_singleton_self 1)
  refine ⟨by rw [ex2_1Lam0_def]; exact hlam0, ?_, ?_⟩
  · rw [ex2_1MuPhi_def]; refine ext_fin2 ?_ ?_ <;> simp <;> linarith
  · ext i; rw [ex2_1MuG_def]; fin_cases i <;> simp <;> linarith

/-- `(ex2_1XBar, ex2_1YBar, ex2_1UBar, ex2_1SBar)` is NOT C-stationary for `(SVF)` because on
the biactive index `2 ∈ I_0(x̄, ū)` the uniquely determined multipliers satisfy
`μ^g_2 ⟪∇_2 g_2(x̄, ū), μ_φ⟫ = (12/23) * (-50/207) = -200/1587 < 0`. -/
theorem ex2_1_not_isCStationarySVF :
    ¬ ex2_1Program.IsCStationarySVF ex2_1XBar ex2_1YBar ex2_1UBar ex2_1SBar := by
  rw [BilevelProgram.isCStationarySVF_def]
  rintro ⟨lam0, lam, μPhi, μg, hw, hc⟩
  obtain ⟨_, rfl, rfl⟩ := ex2_1_wStationarySVF_unique_multipliers hw
  have hc2 := hc 2 (by rw [ex2_1_indexI0]; exact Finset.mem_singleton_self 2)
  rw [ex2_1_lowerConGradY_two, inner_fin2, ex2_1MuPhi_def, ex2_1MuG_def] at hc2
  simp at hc2; norm_num at hc2

/-- `(ex2_1XBar, ex2_1YBar, ex2_1UBar, ex2_1SBar)` is NOT M-stationary for `(SVF)`. -/
theorem ex2_1_not_isMStationarySVF :
    ¬ ex2_1Program.IsMStationarySVF ex2_1XBar ex2_1YBar ex2_1UBar ex2_1SBar :=
  fun h ↦ ex2_1_not_isCStationarySVF h.isCStationarySVF

/-- `(ex2_1XBar, ex2_1YBar, ex2_1UBar, ex2_1SBar)` is NOT S-stationary for `(SVF)`. -/
theorem ex2_1_not_isSStationarySVF :
    ¬ ex2_1Program.IsSStationarySVF ex2_1XBar ex2_1YBar ex2_1UBar ex2_1SBar :=
  fun h ↦ ex2_1_not_isMStationarySVF h.isMStationarySVF

end Papers.arxiv_2510_16818
