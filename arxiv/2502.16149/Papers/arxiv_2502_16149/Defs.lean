module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashok Kumar, Hemangi Madhusudan Shah,
   Bankteshwar Tiwari, "The Funk-Finsler Structure in the Constant Curvature Spaces",
   arXiv:2502.16149, https://arxiv.org/abs/2502.16149. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2502_16149/README.md.
-/

public import PaperLib.Geometry.Finsler.ZermeloNavigation
public import PaperLib.Geometry.Finsler.SCurvature
public import PaperLib.Geometry.Hyperbolic.BeltramiKleinKilling
public import Mathlib.Analysis.Convex.Basic

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Core Definitions for the Constant-Curvature Funk–Finsler Metric

Foundational definitions and properties on `EuclideanSpace ℝ (Fin 2)` for the constant-curvature
Funk–Finsler Randers metric `F_ε = α + β_ε` on `diskE r` (`ε ∈ {-1, 0, 1}`): domain
admissibility, Randers data, curvature/Zermelo formulas, and constant-curvature metrics.
-/

public section

open Filter Set Matrix
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Operator

namespace Papers.arxiv_2502_16149

private lemma norm_sq_fin2 (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
private lemma inner_fin2 (x y : EuclideanSpace ℝ (Fin 2)) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]; ring
private noncomputable def basisMat2 (i j : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun a b ↦ if a = i ∧ b = j then 1 else 0
private lemma contDiff_norm_sq_fin2 :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) :=
  (show (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) = fun x ↦ ⟪x, x⟫ from
    funext fun x ↦ (real_inner_self_eq_norm_sq x).symm) ▸ contDiff_id.inner ℝ contDiff_id
private lemma contDiff_vecMulVec_self :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ Matrix.vecMulVec x.ofLp x.ofLp) := by
  have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ Matrix.vecMulVec x.ofLp x.ofLp) =
      fun x ↦ ∑ i : Fin 2, ∑ j : Fin 2, (x i * x j) • basisMat2 i j := funext fun x ↦ by
    ext a b; fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_two, basisMat2, vecMulVec_apply]
  rw [heq]; exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.mul
      (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff).smul contDiff_const

/-! ### 1. Domain and Admissibility -/

/-- The open Euclidean disc `D_E(r) = {x ∈ ℝ² : ‖x‖ < r}` of radius `r`. -/
noncomputable def diskE (r : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 r
/-- Definitional formula for `diskE`. -/
theorem diskE_def (r : ℝ) : diskE r = Metric.ball 0 r := by rfl
/-- Membership characterization for `diskE`. -/
@[simp, grind =] theorem mem_diskE_iff {r : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ diskE r ↔ ‖x‖ < r := by simp [diskE]
/-- Squared-norm membership characterization for `diskE` when `0 ≤ r`. -/
theorem mem_diskE_sq_iff {r : ℝ} (hr : 0 ≤ r) {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ diskE r ↔ ‖x‖ ^ 2 < r ^ 2 := by
  rw [mem_diskE_iff]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> nlinarith [norm_nonneg x]
/-- `diskE r` is an open subset of `ℝ²`. -/
theorem isOpen_diskE (r : ℝ) : IsOpen (diskE r) := by rw [diskE_def]; exact Metric.isOpen_ball
/-- `diskE r` is a convex subset of `ℝ²`. -/
theorem convex_diskE (r : ℝ) : Convex ℝ (diskE r) := by rw [diskE_def]; exact convex_ball 0 r
/-- On `diskE r`, `r² - ‖x‖²` is strictly positive. -/
theorem sub_norm_sq_pos {r : ℝ} {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ diskE r) :
    0 < r ^ 2 - ‖x‖ ^ 2 := by rw [mem_diskE_iff] at hx; nlinarith [norm_nonneg x]

/-- Admissibility of `(ε, r)`: `ε ∈ {-1, 0, 1}`, `0 < r`, and `r ≤ 1` when `ε = ±1`. -/
def IsAdmissibleRadius (ε r : ℝ) : Prop :=
  (ε = -1 ∨ ε = 0 ∨ ε = 1) ∧ 0 < r ∧ ((ε = -1 ∨ ε = 1) → r ≤ 1)
/-- Definitional formula for `IsAdmissibleRadius`. -/
theorem isAdmissibleRadius_def (ε r : ℝ) : IsAdmissibleRadius ε r =
    ((ε = -1 ∨ ε = 0 ∨ ε = 1) ∧ 0 < r ∧ ((ε = -1 ∨ ε = 1) → r ≤ 1)) := by rfl
/-- Characterization of `IsAdmissibleRadius`. -/
@[simp, grind =] theorem isAdmissibleRadius_iff {ε r : ℝ} : IsAdmissibleRadius ε r ↔
    (ε = -1 ∨ ε = 0 ∨ ε = 1) ∧ 0 < r ∧ ((ε = -1 ∨ ε = 1) → r ≤ 1) := by rfl
/-- Under `IsAdmissibleRadius ε r` and `x ∈ diskE r`, `1 + ε ‖x‖² > 0`. -/
theorem one_add_eps_norm_sq_pos {ε r : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hεr : IsAdmissibleRadius ε r) (hx : x ∈ diskE r) : 0 < 1 + ε * ‖x‖ ^ 2 := by
  rw [mem_diskE_iff] at hx; rcases hεr.1 with rfl | rfl | rfl
  · have := hεr.2.2 (Or.inl rfl); nlinarith [norm_nonneg x]
  · norm_num
  · positivity
/-- Under `IsAdmissibleRadius ε r` and `x ∈ diskE r`, `1 - ε² r² ‖x‖² > 0`. -/
theorem one_sub_eps_sq_r_sq_norm_sq_pos {ε r : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hεr : IsAdmissibleRadius ε r) (hx : x ∈ diskE r) : 0 < 1 - ε ^ 2 * r ^ 2 * ‖x‖ ^ 2 := by
  rw [mem_diskE_iff] at hx; rcases hεr.1 with rfl | rfl | rfl <;> norm_num
  all_goals
    have hr1 := hεr.2.2 (by simp); have hrsq : r ^ 2 ≤ 1 := by nlinarith [hεr.2.1]
    have hxsq : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x]
    nlinarith [mul_le_mul_of_nonneg_right hrsq (sq_nonneg ‖x‖)]
/-- Under `IsAdmissibleRadius ε r`, `1 + ε r² ≥ 0`. -/
theorem one_add_eps_r_sq_nonneg {ε r : ℝ} (hεr : IsAdmissibleRadius ε r) : 0 ≤ 1 + ε * r ^ 2 := by
  rcases hεr.1 with rfl | rfl | rfl
  · have := hεr.2.2 (Or.inl rfl); nlinarith [hεr.2.1]
  · norm_num
  · positivity

/-! ### 2. Metric Matrices, Forms, Potential, and Funk–Finsler Norm -/
section FormulaDefinitions
variable (ε r : ℝ) (x ξ : EuclideanSpace ℝ (Fin 2))

/-- The Riemannian metric matrix `a(x) = (r² - ‖x‖²)⁻² ((r² - ‖x‖²) I + x xᵀ)`. -/
noncomputable def alphaMat : Matrix (Fin 2) (Fin 2) ℝ := ((r ^ 2 - ‖x‖ ^ 2) ^ 2)⁻¹ •
  ((r ^ 2 - ‖x‖ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Matrix.vecMulVec x.ofLp x.ofLp)
/-- Definitional formula for `alphaMat`. -/
theorem alphaMat_def : alphaMat r x = ((r ^ 2 - ‖x‖ ^ 2) ^ 2)⁻¹ •
    ((r ^ 2 - ‖x‖ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Matrix.vecMulVec x.ofLp x.ofLp) := by rfl
/-- Entrywise evaluation of `alphaMat`. -/
@[simp, grind =] theorem alphaMat_apply (i j : Fin 2) : alphaMat r x i j =
    ((if i = j then r ^ 2 - ‖x‖ ^ 2 else 0) + x i * x j) / (r ^ 2 - ‖x‖ ^ 2) ^ 2 := by
  simp [alphaMat, Matrix.one_apply, Matrix.vecMulVec_apply, div_eq_inv_mul]

/-- The explicit inverse matrix `a⁻¹(x) = ((r² - ‖x‖²) / r²) (r² I - x xᵀ)` of `alphaMat r x`. -/
noncomputable def alphaInvMat : Matrix (Fin 2) (Fin 2) ℝ := ((r ^ 2 - ‖x‖ ^ 2) / r ^ 2) •
  (r ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) - Matrix.vecMulVec x.ofLp x.ofLp)
/-- Definitional formula for `alphaInvMat`. -/
theorem alphaInvMat_def : alphaInvMat r x = ((r ^ 2 - ‖x‖ ^ 2) / r ^ 2) •
    (r ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) - Matrix.vecMulVec x.ofLp x.ofLp) := by rfl
/-- Entrywise evaluation of `alphaInvMat`. -/
@[simp, grind =] theorem alphaInvMat_apply (i j : Fin 2) : alphaInvMat r x i j =
    (r ^ 2 - ‖x‖ ^ 2) / r ^ 2 * ((if i = j then r ^ 2 else 0) - x i * x j) := by
  simp [alphaInvMat, Matrix.one_apply, Matrix.vecMulVec_apply]

/-- The Riemannian norm `α(x, ξ) = √(ξᵀ alphaMat(r, x) ξ)` on `diskE r`. -/
noncomputable def alphaNorm : ℝ := FinslerGeometry.riemannianNorm (alphaMat r x) ξ
/-- Definitional formula for `alphaNorm`. -/
theorem alphaNorm_def : alphaNorm r x ξ = FinslerGeometry.riemannianNorm (alphaMat r x) ξ := by rfl
/-- Evaluation formula for `alphaNorm`. -/
@[simp, grind =] theorem alphaNorm_apply :
    alphaNorm r x ξ = Real.sqrt (ξ.ofLp ⬝ᵥ (alphaMat r x *ᵥ ξ.ofLp)) := by rfl

/-- The drift vector `b_ε(x) = ((1 + ε r²) / ((r² - ‖x‖²)(1 + ε ‖x‖²))) • x`. -/
noncomputable def betaVec : EuclideanSpace ℝ (Fin 2) :=
  ((1 + ε * r ^ 2) / ((r ^ 2 - ‖x‖ ^ 2) * (1 + ε * ‖x‖ ^ 2))) • x
/-- Definitional formula for `betaVec`. -/
theorem betaVec_def :
    betaVec ε r x = ((1 + ε * r ^ 2) / ((r ^ 2 - ‖x‖ ^ 2) * (1 + ε * ‖x‖ ^ 2))) • x := by rfl
/-- Coordinate entry formula for `betaVec`. -/
@[simp, grind =] theorem betaVec_apply (i : Fin 2) :
    betaVec ε r x i = (1 + ε * r ^ 2) / ((r ^ 2 - ‖x‖ ^ 2) * (1 + ε * ‖x‖ ^ 2)) * x i := by rfl

/-- The closed `1`-form `β_ε(x, ξ) = ⟪betaVec ε r x, ξ⟫`. -/
noncomputable def betaForm : ℝ := ⟪betaVec ε r x, ξ⟫
/-- Definitional formula for `betaForm`. -/
theorem betaForm_def : betaForm ε r x ξ = ⟪betaVec ε r x, ξ⟫ := by rfl
/-- Evaluation formula for `betaForm`. -/
@[simp, grind =] theorem betaForm_apply : betaForm ε r x ξ = ⟪betaVec ε r x, ξ⟫ := by rfl

/-- The constant-curvature Funk–Finsler metric `F_ε = α + β_ε` as an `(α, β)`-metric. -/
noncomputable def funkFinsler : ℝ :=
  FinslerGeometry.alphaBetaMetric (alphaMat r) (betaVec ε r) (fun s ↦ 1 + s) x ξ
/-- Definitional formula for `funkFinsler`. -/
theorem funkFinsler_def : funkFinsler ε r x ξ =
    FinslerGeometry.alphaBetaMetric (alphaMat r) (betaVec ε r) (fun s ↦ 1 + s) x ξ := by rfl
/-- Evaluation formula for `funkFinsler`. -/
@[simp, grind =] theorem funkFinsler_apply : funkFinsler ε r x ξ =
    if ξ = 0 then 0 else Real.sqrt (ξ.ofLp ⬝ᵥ (alphaMat r x *ᵥ ξ.ofLp)) *
      (1 + ⟪betaVec ε r x, ξ⟫ / Real.sqrt (ξ.ofLp ⬝ᵥ (alphaMat r x *ᵥ ξ.ofLp))) := by rfl

/-- Potential function `f(x) = (1 / 2) log ((1 + ε ‖x‖²) / (r² - ‖x‖²))` for `β_ε`. -/
noncomputable def potentialFn : ℝ := (1 / 2 : ℝ) * Real.log ((1 + ε * ‖x‖ ^ 2) / (r ^ 2 - ‖x‖ ^ 2))
/-- Definitional formula for `potentialFn`. -/
theorem potentialFn_def :
    potentialFn ε r x = (1 / 2 : ℝ) * Real.log ((1 + ε * ‖x‖ ^ 2) / (r ^ 2 - ‖x‖ ^ 2)) := by rfl
/-- Evaluation formula for `potentialFn`. -/
@[simp, grind =] theorem potentialFn_apply : potentialFn ε r x =
    2⁻¹ * Real.log ((1 + ε * ‖x‖ ^ 2) / (r ^ 2 - ‖x‖ ^ 2)) := by simp [potentialFn]

/-! ### 3. Curvature Formulas and Zermelo Navigation Data -/

/-- The explicit `S`-curvature formula for `funkFinsler ε r` matching the proof of Theorem 4.1. -/
noncomputable def sCurvatureFormula : ℝ :=
  3 * (1 + ε * r ^ 2) * ((1 + ε * ‖x‖ ^ 2) * ‖ξ‖ ^ 2 - 2 * ε * ⟪x, ξ⟫ ^ 2) /
    (2 * funkFinsler ε r x ξ * (r ^ 2 - ‖x‖ ^ 2) * (1 + ε * ‖x‖ ^ 2) ^ 2) +
  3 * ⟪x, ξ⟫ * (1 + ε * r ^ 2) ^ 2 * (1 - ε * ‖x‖ ^ 2) /
    ((r ^ 2 - ‖x‖ ^ 2) * (1 - ε ^ 2 * r ^ 2 * ‖x‖ ^ 2) * (1 + ε * ‖x‖ ^ 2))
/-- Definitional formula for `sCurvatureFormula`. -/
theorem sCurvatureFormula_def : sCurvatureFormula ε r x ξ =
    3 * (1 + ε * r ^ 2) * ((1 + ε * ‖x‖ ^ 2) * ‖ξ‖ ^ 2 - 2 * ε * ⟪x, ξ⟫ ^ 2) /
      (2 * funkFinsler ε r x ξ * (r ^ 2 - ‖x‖ ^ 2) * (1 + ε * ‖x‖ ^ 2) ^ 2) +
    3 * ⟪x, ξ⟫ * (1 + ε * r ^ 2) ^ 2 * (1 - ε * ‖x‖ ^ 2) /
      ((r ^ 2 - ‖x‖ ^ 2) * (1 - ε ^ 2 * r ^ 2 * ‖x‖ ^ 2) * (1 + ε * ‖x‖ ^ 2)) := by rfl
/-- Evaluation formula for `sCurvatureFormula`. -/
@[simp, grind =] theorem sCurvatureFormula_apply : sCurvatureFormula ε r x ξ =
    3 * (1 + ε * r ^ 2) * ((1 + ε * ‖x‖ ^ 2) * ‖ξ‖ ^ 2 - 2 * ε * ⟪x, ξ⟫ ^ 2) /
      (2 * funkFinsler ε r x ξ * (r ^ 2 - ‖x‖ ^ 2) * (1 + ε * ‖x‖ ^ 2) ^ 2) +
    3 * ⟪x, ξ⟫ * (1 + ε * r ^ 2) ^ 2 * (1 - ε * ‖x‖ ^ 2) /
      ((r ^ 2 - ‖x‖ ^ 2) * (1 - ε ^ 2 * r ^ 2 * ‖x‖ ^ 2) * (1 + ε * ‖x‖ ^ 2)) := by rfl

/-- Literal display expression from Theorem 4.1 (omitting `ε` in `-2 * ε * ⟪x, ξ⟫ ^ 2`). -/
noncomputable def sCurvatureErrataLiteral : ℝ :=
  3 * (1 + ε * r ^ 2) * ((1 + ε * ‖x‖ ^ 2) * ‖ξ‖ ^ 2 - 2 * ⟪x, ξ⟫ ^ 2) /
    (2 * funkFinsler ε r x ξ * (r ^ 2 - ‖x‖ ^ 2) * (1 + ε * ‖x‖ ^ 2) ^ 2) +
  3 * ⟪x, ξ⟫ * (1 + ε * r ^ 2) ^ 2 * (1 - ε * ‖x‖ ^ 2) /
    ((r ^ 2 - ‖x‖ ^ 2) * (1 - ε ^ 2 * r ^ 2 * ‖x‖ ^ 2) * (1 + ε * ‖x‖ ^ 2))
/-- Definitional formula for `sCurvatureErrataLiteral`. -/
theorem sCurvatureErrataLiteral_def : sCurvatureErrataLiteral ε r x ξ =
    3 * (1 + ε * r ^ 2) * ((1 + ε * ‖x‖ ^ 2) * ‖ξ‖ ^ 2 - 2 * ⟪x, ξ⟫ ^ 2) /
      (2 * funkFinsler ε r x ξ * (r ^ 2 - ‖x‖ ^ 2) * (1 + ε * ‖x‖ ^ 2) ^ 2) +
    3 * ⟪x, ξ⟫ * (1 + ε * r ^ 2) ^ 2 * (1 - ε * ‖x‖ ^ 2) /
      ((r ^ 2 - ‖x‖ ^ 2) * (1 - ε ^ 2 * r ^ 2 * ‖x‖ ^ 2) * (1 + ε * ‖x‖ ^ 2)) := by rfl
/-- Evaluation formula for `sCurvatureErrataLiteral`. -/
@[simp, grind =] theorem sCurvatureErrataLiteral_apply : sCurvatureErrataLiteral ε r x ξ =
    3 * (1 + ε * r ^ 2) * ((1 + ε * ‖x‖ ^ 2) * ‖ξ‖ ^ 2 - 2 * ⟪x, ξ⟫ ^ 2) /
      (2 * funkFinsler ε r x ξ * (r ^ 2 - ‖x‖ ^ 2) * (1 + ε * ‖x‖ ^ 2) ^ 2) +
    3 * ⟪x, ξ⟫ * (1 + ε * r ^ 2) ^ 2 * (1 - ε * ‖x‖ ^ 2) /
      ((r ^ 2 - ‖x‖ ^ 2) * (1 - ε ^ 2 * r ^ 2 * ‖x‖ ^ 2) * (1 + ε * ‖x‖ ^ 2)) := by rfl

/-- The covariant-derivative quadratic form `φ(x, ξ) = b_{i|j} ξ^i ξ^j`. -/
noncomputable def phiFn : ℝ := (1 + ε * r ^ 2) *
  ((1 + ε * ‖x‖ ^ 2) * ‖ξ‖ ^ 2 - 2 * ε * ⟪x, ξ⟫ ^ 2) / ((r ^ 2 - ‖x‖ ^ 2) * (1 + ε * ‖x‖ ^ 2) ^ 2)
/-- Definitional formula for `phiFn`. -/
theorem phiFn_def : phiFn ε r x ξ = (1 + ε * r ^ 2) * ((1 + ε * ‖x‖ ^ 2) * ‖ξ‖ ^ 2 -
    2 * ε * ⟪x, ξ⟫ ^ 2) / ((r ^ 2 - ‖x‖ ^ 2) * (1 + ε * ‖x‖ ^ 2) ^ 2) := by rfl
/-- Evaluation formula for `phiFn`. -/
@[simp, grind =] theorem phiFn_apply : phiFn ε r x ξ = (1 + ε * r ^ 2) * ((1 + ε * ‖x‖ ^ 2) *
    ‖ξ‖ ^ 2 - 2 * ε * ⟪x, ξ⟫ ^ 2) / ((r ^ 2 - ‖x‖ ^ 2) * (1 + ε * ‖x‖ ^ 2) ^ 2) := by rfl

/-- The second covariant-derivative cubic form `ψ(x, ξ) = b_{i|j|k} ξ^i ξ^j ξ^k`. -/
noncomputable def psiFn : ℝ :=
  -2 * (1 + ε * r ^ 2) * ⟪x, ξ⟫ / ((1 + ε * ‖x‖ ^ 2) ^ 3 * (r ^ 2 - ‖x‖ ^ 2) ^ 2) *
    ((1 + ε * ‖x‖ ^ 2) * ‖ξ‖ ^ 2 * (3 * ε * r ^ 2 - 2 * ε * ‖x‖ ^ 2 + 1) -
      2 * ε * ⟪x, ξ⟫ ^ 2 * (1 - ε * ‖x‖ ^ 2 + 2 * ε * r ^ 2))
/-- Definitional formula for `psiFn`. -/
theorem psiFn_def : psiFn ε r x ξ = -2 * (1 + ε * r ^ 2) * ⟪x, ξ⟫ / ((1 + ε * ‖x‖ ^ 2) ^ 3 *
    (r ^ 2 - ‖x‖ ^ 2) ^ 2) * ((1 + ε * ‖x‖ ^ 2) * ‖ξ‖ ^ 2 * (3 * ε * r ^ 2 - 2 * ε * ‖x‖ ^ 2 +
    1) - 2 * ε * ⟪x, ξ⟫ ^ 2 * (1 - ε * ‖x‖ ^ 2 + 2 * ε * r ^ 2)) := by rfl
/-- Evaluation formula for `psiFn`. -/
@[simp, grind =] theorem psiFn_apply : psiFn ε r x ξ = -2 * (1 + ε * r ^ 2) * ⟪x, ξ⟫ /
    ((1 + ε * ‖x‖ ^ 2) ^ 3 * (r ^ 2 - ‖x‖ ^ 2) ^ 2) * ((1 + ε * ‖x‖ ^ 2) * ‖ξ‖ ^ 2 *
    (3 * ε * r ^ 2 - 2 * ε * ‖x‖ ^ 2 + 1) - 2 * ε * ⟪x, ξ⟫ ^ 2 *
    (1 - ε * ‖x‖ ^ 2 + 2 * ε * r ^ 2)) := by rfl

/-- The curvature-skew vector `τ(x, ξ)` with `τ_k = F⁻¹ (b_{i|j|k} - b_{i|k|j}) ξ^i ξ^j`. -/
noncomputable def tauVec : EuclideanSpace ℝ (Fin 2) :=
  ((1 + ε * r ^ 2) / (funkFinsler ε r x ξ * (r ^ 2 - ‖x‖ ^ 2) ^ 2 * (1 + ε * ‖x‖ ^ 2))) •
    (‖ξ‖ ^ 2 • x - ⟪x, ξ⟫ • ξ)
/-- Definitional formula for `tauVec`. -/
theorem tauVec_def : tauVec ε r x ξ = ((1 + ε * r ^ 2) /
    (funkFinsler ε r x ξ * (r ^ 2 - ‖x‖ ^ 2) ^ 2 * (1 + ε * ‖x‖ ^ 2))) •
    (‖ξ‖ ^ 2 • x - ⟪x, ξ⟫ • ξ) := by rfl
/-- Coordinate entry formula for `tauVec`. -/
@[simp, grind =] theorem tauVec_apply (k : Fin 2) : tauVec ε r x ξ k = (1 + ε * r ^ 2) /
    (funkFinsler ε r x ξ * (r ^ 2 - ‖x‖ ^ 2) ^ 2 * (1 + ε * ‖x‖ ^ 2)) *
    (‖ξ‖ ^ 2 * x k - ⟪x, ξ⟫ * ξ k) := by rfl
/-- Orthogonality of `tauVec ε r x ξ` to `ξ`. -/
theorem inner_tauVec_right : ⟪tauVec ε r x ξ, ξ⟫ = 0 := by
  simp only [tauVec_def, real_inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq]; ring

/-- The Zermelo navigation factor `c(x) = 1 - ‖β_ε‖²_α`. -/
noncomputable def zermeloC : ℝ :=
  (r ^ 2 - ‖x‖ ^ 2) * (1 - ε ^ 2 * r ^ 2 * ‖x‖ ^ 2) / (r ^ 2 * (1 + ε * ‖x‖ ^ 2) ^ 2)
/-- Definitional formula for `zermeloC`. -/
theorem zermeloC_def : zermeloC ε r x =
    (r ^ 2 - ‖x‖ ^ 2) * (1 - ε ^ 2 * r ^ 2 * ‖x‖ ^ 2) / (r ^ 2 * (1 + ε * ‖x‖ ^ 2) ^ 2) := by rfl
/-- Evaluation formula for `zermeloC`. -/
@[simp, grind =] theorem zermeloC_apply : zermeloC ε r x =
    (r ^ 2 - ‖x‖ ^ 2) * (1 - ε ^ 2 * r ^ 2 * ‖x‖ ^ 2) / (r ^ 2 * (1 + ε * ‖x‖ ^ 2) ^ 2) := by rfl

/-- The Zermelo navigation Riemannian metric matrix `h(x)` for `funkFinsler ε r`. -/
noncomputable def zermeloHMat : Matrix (Fin 2) (Fin 2) ℝ :=
  ((1 - ε ^ 2 * r ^ 2 * ‖x‖ ^ 2) / (r ^ 2 * (1 + ε * ‖x‖ ^ 2) ^ 4)) •
    ((1 + ε * ‖x‖ ^ 2) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
      (ε * (2 + ε * r ^ 2 + ε * ‖x‖ ^ 2)) • Matrix.vecMulVec x.ofLp x.ofLp)
/-- Definitional formula for `zermeloHMat`. -/
theorem zermeloHMat_def : zermeloHMat ε r x =
    ((1 - ε ^ 2 * r ^ 2 * ‖x‖ ^ 2) / (r ^ 2 * (1 + ε * ‖x‖ ^ 2) ^ 4)) •
      ((1 + ε * ‖x‖ ^ 2) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
        (ε * (2 + ε * r ^ 2 + ε * ‖x‖ ^ 2)) • Matrix.vecMulVec x.ofLp x.ofLp) := by rfl
/-- Entrywise evaluation of `zermeloHMat`. -/
@[simp, grind =] theorem zermeloHMat_apply (i j : Fin 2) : zermeloHMat ε r x i j =
    (1 - ε ^ 2 * r ^ 2 * ‖x‖ ^ 2) / (r ^ 2 * (1 + ε * ‖x‖ ^ 2) ^ 4) *
      ((if i = j then (1 + ε * ‖x‖ ^ 2) ^ 2 else 0) -
        ε * (2 + ε * r ^ 2 + ε * ‖x‖ ^ 2) * (x i * x j)) := by
  simp [zermeloHMat, Matrix.one_apply, Matrix.vecMulVec_apply]

/-- The Zermelo navigation wind vector field `W(x) = -b^♯ / c`. -/
noncomputable def zermeloWVec : EuclideanSpace ℝ (Fin 2) :=
  -(((1 + ε * r ^ 2) * (1 + ε * ‖x‖ ^ 2) / (1 - ε ^ 2 * r ^ 2 * ‖x‖ ^ 2)) • x)
/-- Definitional formula for `zermeloWVec`. -/
theorem zermeloWVec_def : zermeloWVec ε r x =
    -(((1 + ε * r ^ 2) * (1 + ε * ‖x‖ ^ 2) / (1 - ε ^ 2 * r ^ 2 * ‖x‖ ^ 2)) • x) := by rfl
/-- Coordinate entry formula for `zermeloWVec`. -/
@[simp, grind =] theorem zermeloWVec_apply (i : Fin 2) : zermeloWVec ε r x i =
    -((1 + ε * r ^ 2) * (1 + ε * ‖x‖ ^ 2) / (1 - ε ^ 2 * r ^ 2 * ‖x‖ ^ 2) * x i) := by rfl

/-- Literal sign-omitted wind vector from Section 5 (`+` instead of `-`). -/
noncomputable def zermeloWErrataVec : EuclideanSpace ℝ (Fin 2) :=
  (((1 + ε * r ^ 2) * (1 + ε * ‖x‖ ^ 2) / (1 - ε ^ 2 * r ^ 2 * ‖x‖ ^ 2)) • x)
/-- Definitional formula for `zermeloWErrataVec`. -/
theorem zermeloWErrataVec_def : zermeloWErrataVec ε r x =
    (((1 + ε * r ^ 2) * (1 + ε * ‖x‖ ^ 2) / (1 - ε ^ 2 * r ^ 2 * ‖x‖ ^ 2)) • x) := by rfl
/-- Coordinate entry formula for `zermeloWErrataVec`. -/
@[simp, grind =] theorem zermeloWErrataVec_apply (i : Fin 2) : zermeloWErrataVec ε r x i =
    (1 + ε * r ^ 2) * (1 + ε * ‖x‖ ^ 2) / (1 - ε ^ 2 * r ^ 2 * ‖x‖ ^ 2) * x i := by rfl

end FormulaDefinitions

/-! ### 4. Constant-Curvature Underlying Riemannian Metrics -/

/-- Projective coordinate metric matrix `(1 + ε ‖x‖²)⁻² ((1 + ε ‖x‖²) I - ε x xᵀ)` of constant
curvature `ε` (`-1` Beltrami–Klein, `0` Euclidean, `1` spherical gnomonic). -/
noncomputable def constCurvMetricMat (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin 2) (Fin 2) ℝ := (1 + ε * ‖x‖ ^ 2)⁻¹ ^ 2 •
  ((1 + ε * ‖x‖ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - ε • Matrix.vecMulVec x.ofLp x.ofLp)
/-- Definitional formula for `constCurvMetricMat`. -/
theorem constCurvMetricMat_def (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : constCurvMetricMat ε x =
    (1 + ε * ‖x‖ ^ 2)⁻¹ ^ 2 • ((1 + ε * ‖x‖ ^ 2) • 1 - ε • vecMulVec x.ofLp x.ofLp) := by rfl
/-- Entrywise evaluation of `constCurvMetricMat`. -/
@[simp, grind =] theorem constCurvMetricMat_apply (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (i j : Fin 2) : constCurvMetricMat ε x i j =
    ((if i = j then 1 + ε * ‖x‖ ^ 2 else 0) - ε * (x i * x j)) / (1 + ε * ‖x‖ ^ 2) ^ 2 := by
  simp [constCurvMetricMat, Matrix.one_apply, Matrix.vecMulVec_apply, div_eq_inv_mul, inv_pow]

/-- Riemannian norm induced by `constCurvMetricMat ε x`. -/
noncomputable def constCurvNorm (ε : ℝ) (x ξ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  FinslerGeometry.riemannianNorm (constCurvMetricMat ε x) ξ
/-- Definitional formula for `constCurvNorm`. -/
theorem constCurvNorm_def (ε : ℝ) (x ξ : EuclideanSpace ℝ (Fin 2)) :
    constCurvNorm ε x ξ = FinslerGeometry.riemannianNorm (constCurvMetricMat ε x) ξ := by rfl
/-- Evaluation formula for `constCurvNorm`. -/
@[simp, grind =] theorem constCurvNorm_apply (ε : ℝ) (x ξ : EuclideanSpace ℝ (Fin 2)) :
    constCurvNorm ε x ξ = Real.sqrt (ξ.ofLp ⬝ᵥ (constCurvMetricMat ε x *ᵥ ξ.ofLp)) := by rfl

/-- Symmetry of `constCurvMetricMat ε x`. -/
theorem constCurvMetricMat_isSymm (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (constCurvMetricMat ε x).IsSymm := by
  ext i j; by_cases hij : i = j <;> simp [hij, eq_comm]; ring
/-- At `ε = -1`, `constCurvMetricMat (-1) x` equals `TauCeti.kleinBallMetricMatrix x`. -/
theorem constCurvMetricMat_neg_one (x : EuclideanSpace ℝ (Fin 2)) :
    constCurvMetricMat (-1) x = TauCeti.kleinBallMetricMatrix x := by
  ext i j; rw [constCurvMetricMat_apply, TauCeti.kleinBallMetricMatrix_apply,
    show 1 + (-1 : ℝ) * ‖x‖ ^ 2 = 1 - ‖x‖ ^ 2 by ring]
  by_cases h : 1 - ‖x‖ ^ 2 = 0
  · rw [h]; split_ifs <;> simp
  · split_ifs <;> (field_simp [h]; ring)
/-- At `ε = 0`, `constCurvMetricMat 0 x` equals the identity matrix `1`. -/
theorem constCurvMetricMat_zero (x : EuclideanSpace ℝ (Fin 2)) : constCurvMetricMat 0 x = 1 := by
  ext i j; by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
/-- At `ε = 1`, `constCurvMetricMat 1 x` equals the spherical gnomonic metric matrix. -/
theorem constCurvMetricMat_one (x : EuclideanSpace ℝ (Fin 2)) : constCurvMetricMat 1 x =
    (1 + ‖x‖ ^ 2)⁻¹ ^ 2 • ((1 + ‖x‖ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
      Matrix.vecMulVec x.ofLp x.ofLp) := by simp [constCurvMetricMat_def]

private lemma dotProduct_mulVec_constCurvMetricMat (ε : ℝ) (x ξ : EuclideanSpace ℝ (Fin 2)) :
    ξ.ofLp ⬝ᵥ (constCurvMetricMat ε x *ᵥ ξ.ofLp) =
      ((1 + ε * ‖x‖ ^ 2) * ‖ξ‖ ^ 2 - ε * ⟪x, ξ⟫ ^ 2) / (1 + ε * ‖x‖ ^ 2) ^ 2 := by
  simp only [dotProduct, mulVec, Fin.sum_univ_two, constCurvMetricMat_apply, norm_sq_fin2,
    inner_fin2]; norm_num; ring

private lemma constCurvQuad_pos {ε : ℝ} {x ξ : EuclideanSpace ℝ (Fin 2)}
    (hε : 0 < 1 + ε * ‖x‖ ^ 2) (hξ : ξ ≠ 0) :
    0 < (1 + ε * ‖x‖ ^ 2) * ‖ξ‖ ^ 2 - ε * ⟪x, ξ⟫ ^ 2 := by
  have hξ_sq : 0 < ‖ξ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hξ)
  rcases le_or_gt 0 ε with h0 | h0
  · have hcs : ⟪x, ξ⟫ ^ 2 ≤ ‖x‖ ^ 2 * ‖ξ‖ ^ 2 := by
      rw [← sq_abs, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm x ξ) 2
    linarith [mul_le_mul_of_nonneg_left hcs h0]
  · nlinarith [sq_nonneg ⟪x, ξ⟫]

/-- Positive definiteness of `constCurvMetricMat ε x` whenever `0 < 1 + ε ‖x‖²`. -/
theorem constCurvMetricMat_posDef {ε : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hε : 0 < 1 + ε * ‖x‖ ^ 2) : (constCurvMetricMat ε x).PosDef := by
  have hHerm : (constCurvMetricMat ε x).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact (constCurvMetricMat_isSymm ε x).eq
  rw [Matrix.posDef_iff_dotProduct_mulVec]; refine ⟨hHerm, fun v hv ↦ ?_⟩
  let ξ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 v
  rw [show star v ⬝ᵥ (constCurvMetricMat ε x *ᵥ v) = ((1 + ε * ‖x‖ ^ 2) * ‖ξ‖ ^ 2 -
      ε * ⟪x, ξ⟫ ^ 2) / (1 + ε * ‖x‖ ^ 2) ^ 2 by
    simpa [star_trivial, ξ] using dotProduct_mulVec_constCurvMetricMat ε x ξ]
  exact div_pos (constCurvQuad_pos hε fun h0 ↦ hv (congrArg WithLp.ofLp h0)) (pow_pos hε 2)

/-- Closed-form expression for `constCurvNorm ε x ξ` when `0 < 1 + ε ‖x‖²`. -/
theorem constCurvNorm_eq {ε : ℝ} {x : EuclideanSpace ℝ (Fin 2)} (hε : 0 < 1 + ε * ‖x‖ ^ 2)
    (ξ : EuclideanSpace ℝ (Fin 2)) : constCurvNorm ε x ξ =
      Real.sqrt ((1 + ε * ‖x‖ ^ 2) * ‖ξ‖ ^ 2 - ε * ⟪x, ξ⟫ ^ 2) / (1 + ε * ‖x‖ ^ 2) := by
  rw [constCurvNorm_apply, dotProduct_mulVec_constCurvMetricMat, Real.sqrt_div, Real.sqrt_sq hε.le]
  by_cases hξ : ξ = 0 <;> [ (subst hξ; simp); exact (constCurvQuad_pos hε hξ).le ]

/-! ### 5. Algebraic, Positivity, Smoothness, and Finsler Properties -/

/-- Symmetry of `alphaMat r x`. -/
theorem alphaMat_isSymm (r : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : (alphaMat r x).IsSymm := by
  ext i j; by_cases hij : i = j <;> simp [hij, eq_comm]; ring

/-- Exact rescaling `alphaMat r x = (r⁻¹ ^ 2) • TauCeti.kleinBallMetricMatrix (r⁻¹ • x)`. -/
theorem alphaMat_eq_smul_kleinBallMetricMatrix {r : ℝ} (hr : r ≠ 0)
    (x : EuclideanSpace ℝ (Fin 2)) :
    alphaMat r x = (r⁻¹ ^ 2) • TauCeti.kleinBallMetricMatrix (r⁻¹ • x) := by
  ext i j; rw [alphaMat_apply, Matrix.smul_apply, smul_eq_mul, TauCeti.kleinBallMetricMatrix_apply]
  have hnorm : ‖r⁻¹ • x‖ ^ 2 = (r ^ 2)⁻¹ * ‖x‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow]
  simp only [PiLp.smul_apply, smul_eq_mul, hnorm, inv_pow]
  by_cases hd : r ^ 2 - ‖x‖ ^ 2 = 0
  · have hd' : 1 - (r ^ 2)⁻¹ * ‖x‖ ^ 2 = 0 := by
      rw [show ‖x‖ ^ 2 = r ^ 2 by linarith, inv_mul_cancel₀ (pow_ne_zero 2 hr), sub_self]
    rw [hd, hd']; split_ifs <;> simp
  · have hd' : 1 - (r ^ 2)⁻¹ * ‖x‖ ^ 2 ≠ 0 := fun h0 ↦ hd <| by
      have : r ^ 2 - ‖x‖ ^ 2 = r ^ 2 * (1 - (r ^ 2)⁻¹ * ‖x‖ ^ 2) := by field_simp [hr]
      rw [this, h0, mul_zero]
    split_ifs <;> field_simp [hr, hd, hd']; ring

private lemma r_pos_of_mem_diskE {r : ℝ} {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ diskE r) :
    0 < r := lt_of_le_of_lt (norm_nonneg x) (mem_diskE_iff.mp hx)
private lemma norm_inv_smul_lt_one {r : ℝ} {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ diskE r) :
    ‖r⁻¹ • x‖ < 1 := by
  have hr := r_pos_of_mem_diskE hx; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
  exact (inv_mul_lt_one₀ hr).mpr (mem_diskE_iff.mp hx)

/-- Positive definiteness of `alphaMat r x` on `diskE r`. -/
theorem alphaMat_posDef {r : ℝ} {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ diskE r) :
    (alphaMat r x).PosDef := by
  have hr := r_pos_of_mem_diskE hx; rw [alphaMat_eq_smul_kleinBallMetricMatrix hr.ne' x]
  exact (TauCeti.kleinBallMetricMatrix_posDef (norm_inv_smul_lt_one hx)).smul
    (pow_pos (inv_pos.mpr hr) 2)
/-- Determinant formula `(alphaMat r x).det = r ^ 2 / (r ^ 2 - ‖x‖ ^ 2) ^ 3` on `diskE r`. -/
theorem det_alphaMat {r : ℝ} {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ diskE r) :
    (alphaMat r x).det = r ^ 2 / (r ^ 2 - ‖x‖ ^ 2) ^ 3 := by
  have hr := r_pos_of_mem_diskE hx; have hd := sub_norm_sq_pos hx
  have hsub : 1 - ‖r⁻¹ • x‖ ^ 2 = (r ^ 2 - ‖x‖ ^ 2) / r ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow]; field_simp [hr.ne']
  rw [alphaMat_eq_smul_kleinBallMetricMatrix hr.ne' x, Matrix.det_smul, Fintype.card_fin,
    TauCeti.det_kleinBallMetricMatrix (norm_inv_smul_lt_one hx), hsub, div_pow, inv_div,
    show (r⁻¹ ^ 2) ^ 2 = (r ^ 4)⁻¹ by rw [inv_pow]; ring]
  field_simp [hr.ne', hd.ne']; ring

/-- Right inverse identity `alphaMat r x * alphaInvMat r x = 1` on `diskE r`. -/
theorem alphaMat_mul_alphaInvMat {r : ℝ} {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ diskE r) :
    alphaMat r x * alphaInvMat r x = 1 := by
  have hr := r_pos_of_mem_diskE hx; have hd := sub_norm_sq_pos hx
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, alphaMat_apply,
      alphaInvMat_apply, norm_sq_fin2] <;> norm_num <;>
    (field_simp [hr.ne', hd.ne', (norm_sq_fin2 x ▸ hd).ne']; ring)
/-- Explicit matrix inverse `(alphaMat r x)⁻¹ = alphaInvMat r x` on `diskE r`. -/
theorem alphaMat_inv {r : ℝ} {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ diskE r) :
    (alphaMat r x)⁻¹ = alphaInvMat r x := Matrix.inv_eq_right_inv (alphaMat_mul_alphaInvMat hx)
/-- Left inverse identity `alphaInvMat r x * alphaMat r x = 1` on `diskE r`. -/
theorem alphaInvMat_mul_alphaMat {r : ℝ} {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ diskE r) :
    alphaInvMat r x * alphaMat r x = 1 := by
  rw [← alphaMat_inv hx]
  exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (alphaMat_posDef hx).isUnit)

/-- Closed-form expression for `alphaNorm r x ξ` on `diskE r`. -/
theorem alphaNorm_eq {r : ℝ} {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ diskE r)
    (ξ : EuclideanSpace ℝ (Fin 2)) : alphaNorm r x ξ =
      Real.sqrt ((r ^ 2 - ‖x‖ ^ 2) * ‖ξ‖ ^ 2 + ⟪x, ξ⟫ ^ 2) / (r ^ 2 - ‖x‖ ^ 2) := by
  have hd := sub_norm_sq_pos hx
  have hquad : ξ.ofLp ⬝ᵥ (alphaMat r x *ᵥ ξ.ofLp) =
      ((r ^ 2 - ‖x‖ ^ 2) * ‖ξ‖ ^ 2 + ⟪x, ξ⟫ ^ 2) / (r ^ 2 - ‖x‖ ^ 2) ^ 2 := by
    simp only [dotProduct, mulVec, Fin.sum_univ_two, alphaMat_apply, norm_sq_fin2, inner_fin2]
    norm_num; field_simp [hd.ne']; ring
  rw [alphaNorm_apply, hquad, Real.sqrt_div (by positivity), Real.sqrt_sq hd.le]
/-- Randers identity `funkFinsler ε r x ξ = alphaNorm r x ξ + betaForm ε r x ξ` on `diskE r`. -/
theorem funkFinsler_eq {ε r : ℝ} {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ diskE r)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    funkFinsler ε r x ξ = alphaNorm r x ξ + betaForm ε r x ξ := by
  by_cases hξ : ξ = 0
  · subst hξ; simp [alphaNorm_apply, betaForm_apply]
  · have hα : alphaNorm r x ξ ≠ 0 :=
      (FinslerGeometry.riemannianNorm_pos (alphaMat_posDef hx) hξ).ne'
    rw [funkFinsler_def, FinslerGeometry.alphaBetaMetric_apply,
      FinslerGeometry.alphaBetaNorm_apply, ite_eq_right_iff.mpr (fun h ↦ (hξ h).elim),
      ← alphaNorm_def, ← betaForm_def]
    field_simp [hα]

/-- Exact dual covector norm squared `‖β_ε‖²_α` on `diskE r`. -/
theorem covectorNormSq_alphaMat_betaVec {ε r : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hεr : IsAdmissibleRadius ε r) (hx : x ∈ diskE r) :
    FinslerGeometry.covectorNormSq (alphaMat r x) (betaVec ε r x) =
      ‖x‖ ^ 2 * (1 + ε * r ^ 2) ^ 2 / (r ^ 2 * (1 + ε * ‖x‖ ^ 2) ^ 2) := by
  have hr := r_pos_of_mem_diskE hx; have hd := sub_norm_sq_pos hx
  have h1 := one_add_eps_norm_sq_pos hεr hx
  rw [FinslerGeometry.covectorNormSq_apply, alphaMat_inv hx]
  simp only [dotProduct, mulVec, Fin.sum_univ_two, betaVec_apply, alphaInvMat_apply, norm_sq_fin2]
  norm_num; field_simp [hr.ne', hd.ne', h1.ne', (norm_sq_fin2 x ▸ hd).ne',
    (norm_sq_fin2 x ▸ h1).ne']; ring
/-- Identity `1 - ‖β_ε‖²_α = zermeloC ε r x` on `diskE r`. -/
theorem one_sub_covectorNormSq_alphaMat_betaVec {ε r : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hεr : IsAdmissibleRadius ε r) (hx : x ∈ diskE r) :
    1 - FinslerGeometry.covectorNormSq (alphaMat r x) (betaVec ε r x) = zermeloC ε r x := by
  have hden : r ^ 2 * (1 + ε * ‖x‖ ^ 2) ^ 2 ≠ 0 := mul_ne_zero
    (pow_ne_zero 2 (r_pos_of_mem_diskE hx).ne')
    (pow_ne_zero 2 (one_add_eps_norm_sq_pos hεr hx).ne')
  rw [covectorNormSq_alphaMat_betaVec hεr hx, zermeloC_apply, sub_eq_iff_eq_add, ← add_div]
  exact ((div_eq_one_iff_eq hden).mpr (by ring)).symm
/-- Randers admissibility bound `‖β_ε‖²_α < 1` on `diskE r`. -/
theorem covectorNormSq_alphaMat_betaVec_lt_one {ε r : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hεr : IsAdmissibleRadius ε r) (hx : x ∈ diskE r) :
    FinslerGeometry.covectorNormSq (alphaMat r x) (betaVec ε r x) < 1 := by
  have hden : 0 < r ^ 2 * (1 + ε * ‖x‖ ^ 2) ^ 2 := mul_pos
    (pow_pos (r_pos_of_mem_diskE hx) 2) (pow_pos (one_add_eps_norm_sq_pos hεr hx) 2)
  rw [covectorNormSq_alphaMat_betaVec hεr hx, div_lt_one hden]
  linarith [mul_pos (sub_norm_sq_pos hx) (one_sub_eps_sq_r_sq_norm_sq_pos hεr hx),
    show r ^ 2 * (1 + ε * ‖x‖ ^ 2) ^ 2 - ‖x‖ ^ 2 * (1 + ε * r ^ 2) ^ 2 =
      (r ^ 2 - ‖x‖ ^ 2) * (1 - ε ^ 2 * r ^ 2 * ‖x‖ ^ 2) by ring]

/-- At `x ∈ diskE r` with `IsAdmissibleRadius ε r`, `funkFinsler ε r x` is a Minkowski norm. -/
theorem isMinkowskiNorm_funkFinsler {ε r : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hεr : IsAdmissibleRadius ε r) (hx : x ∈ diskE r) :
    FinslerGeometry.IsMinkowskiNorm (funkFinsler ε r x) := by
  have hA := alphaMat_posDef hx
  rw [show funkFinsler ε r x = FinslerGeometry.alphaBetaNorm (alphaMat r x) (betaVec ε r x)
    (fun s ↦ 1 + s) from funext (funkFinsler_def ε r x)]
  exact FinslerGeometry.isMinkowskiNorm_alphaBetaNorm_of_isRegularGenAlphaBetaProfile hA
    (betaVec ε r x) (FinslerGeometry.isRegularGenAlphaBetaProfile_randers
      (FinslerGeometry.covectorNormSq_nonneg hA _) (covectorNormSq_alphaMat_betaVec_lt_one hεr hx))
/-- Strict positivity of `funkFinsler ε r x ξ` for `ξ ≠ 0` on `diskE r`. -/
theorem funkFinsler_pos {ε r : ℝ} {x ξ : EuclideanSpace ℝ (Fin 2)}
    (hεr : IsAdmissibleRadius ε r) (hx : x ∈ diskE r) (hξ : ξ ≠ 0) :
    0 < funkFinsler ε r x ξ := (isMinkowskiNorm_funkFinsler hεr hx).pos_of_ne_zero hξ

/-- Exact Fréchet derivative `df(x) = β_ε(x, ·)` of `potentialFn ε r` on `diskE r`. -/
theorem hasFDerivAt_potentialFn {ε r : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hεr : IsAdmissibleRadius ε r) (hx : x ∈ diskE r) :
    HasFDerivAt (potentialFn ε r) (innerSL ℝ (betaVec ε r x)) x := by
  have h1 := one_add_eps_norm_sq_pos hεr hx; have h2 := sub_norm_sq_pos hx
  have hnorm : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ x) x := by
    rw [show (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) = fun y ↦ ⟪y, y⟫ from
      funext fun y ↦ (real_inner_self_eq_norm_sq y).symm]
    refine ((hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)).congr_fderiv
      (ContinuousLinearMap.ext fun w ↦ ?_)
    simp only [ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, smul_apply,
      innerSL_apply_apply ℝ, smul_eq_mul, real_inner_comm w x, id_eq]; ring
  have hlog := (Real.hasDerivAt_log (div_pos h1 h2).ne').comp_hasFDerivAt x (by
    simpa only [div_eq_mul_inv] using ((hnorm.const_mul ε).const_add (1 : ℝ)).mul
      ((hasDerivAt_inv h2.ne').comp_hasFDerivAt x ((hasFDerivAt_const (r ^ 2) x).sub hnorm)))
  rw [show potentialFn ε r = _ from funext (potentialFn_def ε r)]
  refine (hlog.const_mul (1 / 2 : ℝ)).congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
  simp only [smul_apply, add_apply, sub_apply, zero_apply, Pi.sub_apply, Function.comp_apply,
    innerSL_apply_apply ℝ, smul_eq_mul, betaVec_def, inner_smul_left, RCLike.conj_to_real]
  field_simp [h1.ne', h2.ne']; ring

/-- Smoothness of `alphaMat r` on `diskE r`. -/
theorem contDiffOn_alphaMat (r : ℝ) : ContDiffOn ℝ ∞ (alphaMat r) (diskE r) := by
  have hd : ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ r ^ 2 - ‖x‖ ^ 2) (diskE r) :=
    (contDiff_const.sub contDiff_norm_sq_fin2).contDiffOn
  rw [show alphaMat r = _ from funext (alphaMat_def r)]
  exact ((hd.pow 2).inv fun _ hx ↦ pow_ne_zero 2 (sub_norm_sq_pos hx).ne').smul
    ((hd.smul contDiffOn_const).add contDiff_vecMulVec_self.contDiffOn)
/-- Smoothness of `betaVec ε r` on `diskE r` under `IsAdmissibleRadius ε r`. -/
theorem contDiffOn_betaVec (ε r : ℝ) (hεr : IsAdmissibleRadius ε r) :
    ContDiffOn ℝ ∞ (betaVec ε r) (diskE r) := by
  have hd1 : ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ r ^ 2 - ‖x‖ ^ 2) (diskE r) :=
    (contDiff_const.sub contDiff_norm_sq_fin2).contDiffOn
  have hd2 : ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ 1 + ε * ‖x‖ ^ 2) (diskE r) :=
    (contDiff_const.add (contDiff_const.mul contDiff_norm_sq_fin2)).contDiffOn
  rw [show betaVec ε r = _ from funext (betaVec_def ε r)]
  exact ((contDiffOn_const (c := 1 + ε * r ^ 2)).div (hd1.mul hd2) fun _ hx ↦
    mul_ne_zero (sub_norm_sq_pos hx).ne' (one_add_eps_norm_sq_pos hεr hx).ne').smul
    contDiffOn_id
/-- Smoothness and Minkowski regularity of `alphaNorm r` on `diskE r`. -/
theorem isSmoothFinslerMetricOn_alphaNorm (r : ℝ) :
    FinslerGeometry.IsSmoothFinslerMetricOn (alphaNorm r) (diskE r) := by
  rw [show alphaNorm r = fun x y ↦ FinslerGeometry.riemannianNorm (alphaMat r x) y from
    funext₂ (alphaNorm_def r)]
  exact FinslerGeometry.isSmoothFinslerMetricOn_riemannianMetric (contDiffOn_alphaMat r)
    fun _ hx ↦ alphaMat_posDef hx
/-- Smoothness and Minkowski regularity of `funkFinsler ε r` on `diskE r`. -/
theorem isSmoothFinslerMetricOn_funkFinsler {ε r : ℝ} (hεr : IsAdmissibleRadius ε r) :
    FinslerGeometry.IsSmoothFinslerMetricOn (funkFinsler ε r) (diskE r) := by
  refine ⟨?_, fun _ hx ↦ isMinkowskiNorm_funkFinsler hεr hx⟩
  let S : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
    diskE r ×ˢ ({(0 : EuclideanSpace ℝ (Fin 2))}ᶜ : Set _)
  have hβ : ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      ⟪betaVec ε r p.1, p.2⟫) S :=
    ((contDiffOn_betaVec ε r hεr).comp (contDiffOn_fst (s := S))
      fun _ hp ↦ hp.1).inner ℝ contDiffOn_snd
  refine ((isSmoothFinslerMetricOn_alphaNorm r).1.add hβ).congr fun p (hp : p ∈ S) ↦ ?_
  change funkFinsler ε r p.1 p.2 = alphaNorm r p.1 p.2 + ⟪betaVec ε r p.1, p.2⟫
  rw [funkFinsler_eq hp.1 p.2, betaForm_apply]

end Papers.arxiv_2502_16149
end
