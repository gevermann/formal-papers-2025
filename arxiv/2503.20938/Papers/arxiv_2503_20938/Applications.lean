module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Díaz Fuentes, J. Estrada Sarlabous, V.
   Hernández Mederos, "ConicCurv: A curvature estimation algorithm for planar polygons",
   arXiv:2503.20938v1, https://arxiv.org/abs/2503.20938. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2503_20938.BezierConic

import Mathlib.Data.Finset.Max

/-!
# Tikhonov L-Curve Corner Estimation and Binary Interpolatory Subdivision Snakes

Formalization of Sections 6 (`sec:Lcurv`) and 7 (`snake`) of R. Díaz Fuentes,
J. Estrada Sarlabous, and V. Hernández Mederos, *ConicCurv: A curvature estimation algorithm for
planar polygons* (`arXiv:2503.20938v1`), under standard Lean axioms.

## Main declarations

* **Section 6 (Tikhonov regularization and log-log L-curve corner estimation)**:
  `tikhonovGenObjective`, `tikhonovObjective`, `tikhonovGenObjective_id_zero`,
  `tikhonovObjective_eq_matrixTikhonovObjective`, `tikhonovObjective_nonneg`,
  `tikhonovObjective_eq_add_norm_sq_of_normalEq`, `tikhonovObjective_unique_min_of_normalEq`,
  `existsUnique_tikhonovMinimizer`, `logLogLCurvePoint`, `exp_logLogLCurvePoint`,
  `sampleConicCurv`, `sampleConicCurv_planarRot`, `sampleCornerIndex`,
  `sampleConicCurv_le_sampleCornerIndex`, `sampleCornerIndex_planarRot`, `lCurveCornerSample`, and
  `lCurveCornerSample_witness`.
* **Section 7 (Binary interpolatory subdivision snakes and elastica quadrature)**:
  `subdivideStep`, `subdivideIter`, `subdivideStep_length_of_nonempty`,
  `subdivideIter_length_of_nonempty`, `subdivideStep_even`, `subdivideStep_odd`,
  `subdivideIter_dyadic`, `subdivideIter_four_mul`, `subdivisionStencil_bounds`,
  `subdivisionStencil_arc_lt`, `subdivisionArcPoint`, `subdivisionStretchEnergy`,
  `subdivisionBendingEnergy`, `subdivisionElasticaEnergy`, `subdivisionStretchEnergy_nonneg`,
  `subdivisionBendingEnergy_nonneg`, `subdivisionElasticaEnergy_nonneg`,
  `subdivisionStretchEnergy_mono`, `controlPolygon_le_subdivisionStretchEnergy`,
  `midpointSubdivision`, `subdivisionStretchEnergy_midpointSubdivision`, `algEnergyDelta`,
  `coarseChord_le_algEnergyDelta`, `algEnergyDelta_midpointSubdivision`,
  `subdivisionStretchEnergy_planarRot`, `subdivisionBendingEnergy_planarRot`,
  `subdivisionElasticaEnergy_planarRot`, `algEnergyBendingRepaired`,
  `algEnergyBendingRepaired_eq_subdivisionBendingEnergy`, and `algEnergy_literal_oob_witness`.

## Source correspondence

* `main.tex`, Section 6 (`sec:Lcurv`, lines 1289–1939):
  generalized Tikhonov objective (`eq:reg_Tij_g`), standard Tikhonov objective (`eq:reg_Tij`),
  normal-equation global optimality, log-log L-curve point (`eq:lcurve`), and interior 7-point
  `ConicCurv` corner estimation.
* `main.tex`, Section 7 (`snake`, lines 1941–2035):
  two-point binary interpolatory subdivision (`subdivideStep`, `subdivideIter`), dyadic index
  preservation (`P^j_m = P^{j+2}_{4m}`, line 1979), 7-point stencil containment (lines 1979–1980),
  stretching energy `S_j` (`Sj`), bending energy quadrature `\widetilde{E}_j` (`Ej`, line 1982),
  and single-level energy estimation (`alg:AlgEnergy`).

## Formalization Notes

* Section 7, Algorithm `alg:AlgEnergy` (lines 2005–2008): the printed bending-energy loop iterates
  over `h = 1, ..., 2^{j^*-1} - 1` with center index `m = 2^{j^*}(i - 1) + 2h`. At `h = 1`
  (`j^* ≥ 2`), the left stencil index `m - 3 = 2^{j^*}(i - 1) - 1` underflows below the refined
  arc start `2^{j^*}(i - 1)`; at `h = 2^{j^*-1} - 1` (`j^* ≥ 3`), the subchord index
  `2^{j^*}(i - 1) + 2(4h - 1) + 2` in line 2006 overflows past the refined arc end
  `2^{j^*}(i + 1)` (`algEnergy_literal_oob_witness`). Repairing the loop to
  `r = 0, ..., 2^{j-1} - 1` (`j^* = j + 2`) with center `m = 2^{j+2}(i - 1) + 8r + 4` and dyadic
  chord `‖P^{j+2}_{8r+8} - P^{j+2}_{8r}‖` matches `\widetilde{E}_j` identically
  (`algEnergyBendingRepaired_eq_subdivisionBendingEnergy`).
-/

public section

namespace Papers.arxiv_2503_20938

open Matrix
open scoped Matrix Real InnerProductSpace EuclideanSpace

/-! ### Section 6: Tikhonov Regularization and Log-Log L-Curve Corner Estimation -/

section TikhonovAndLCurve

/-- Generalized Tikhonov regularization objective `‖A x - b‖₂² + α² ‖L (x - x₀)‖₂²` with forward
matrix `A`, regularization matrix `L`, right-hand side `b`, prior estimate `x₀`, and parameter `α`.
-/
noncomputable def tikhonovGenObjective {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin p) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖WithLp.toLp 2 (A.mulVec x.ofLp) - b‖ ^ 2 +
    α ^ 2 * ‖WithLp.toLp 2 (L.mulVec (x - x₀).ofLp)‖ ^ 2

/-- Definitional unfolding of `tikhonovGenObjective`. -/
theorem tikhonovGenObjective_def {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin p) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    tikhonovGenObjective A L b x₀ α x =
      ‖WithLp.toLp 2 (A.mulVec x.ofLp) - b‖ ^ 2 +
        α ^ 2 * ‖WithLp.toLp 2 (L.mulVec (x - x₀).ofLp)‖ ^ 2 := by rfl

/-- Standard Tikhonov regularization objective `‖A x - b‖₂² + α² ‖x‖₂²`. -/
noncomputable def tikhonovObjective {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖WithLp.toLp 2 (A.mulVec x.ofLp) - b‖ ^ 2 + α ^ 2 * ‖x‖ ^ 2

/-- Definitional unfolding of `tikhonovObjective`. -/
theorem tikhonovObjective_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    tikhonovObjective A b α x =
      ‖WithLp.toLp 2 (A.mulVec x.ofLp) - b‖ ^ 2 + α ^ 2 * ‖x‖ ^ 2 := by rfl

/-- Bridge from `tikhonovObjective` to `Matrix.tikhonovObjective` with damping `α ^ 2`. -/
theorem tikhonovObjective_eq_matrixTikhonovObjective {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    tikhonovObjective A b α x = A.tikhonovObjective b (α ^ 2) x := by
  rw [tikhonovObjective_def, Matrix.tikhonovObjective_def]; rfl

/-- With identity regularizer `L = 1` and zero prior `x₀ = 0`, `tikhonovGenObjective` reduces to
`tikhonovObjective`. -/
@[simp]
theorem tikhonovGenObjective_id_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    tikhonovGenObjective A (1 : Matrix (Fin n) (Fin n) ℝ) b 0 α x =
      tikhonovObjective A b α x := by
  simp [tikhonovGenObjective_def, tikhonovObjective_def]

/-- Nonnegativity of `tikhonovGenObjective`. -/
theorem tikhonovGenObjective_nonneg {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin p) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ tikhonovGenObjective A L b x₀ α x := by
  rw [tikhonovGenObjective_def]; positivity

/-- Nonnegativity of `tikhonovObjective`. -/
theorem tikhonovObjective_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ tikhonovObjective A b α x := by
  rw [tikhonovObjective_def]; positivity

/-- Completion-of-squares identity for the normal equations: if
`(Aᵀ * A + α ^ 2 • 1) xStar = Aᵀ b`, then `tikhonovObjective A b α x` splits as the value at
`xStar` plus the quadratic excess `‖A (x - xStar)‖₂² + α² ‖x - xStar‖₂²`. -/
theorem tikhonovObjective_eq_add_norm_sq_of_normalEq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (α : ℝ) {xStar : EuclideanSpace ℝ (Fin n)}
    (hnorm : (Aᵀ * A + α ^ 2 • 1).mulVec xStar.ofLp = Aᵀ.mulVec b.ofLp)
    (x : EuclideanSpace ℝ (Fin n)) :
    tikhonovObjective A b α x =
      tikhonovObjective A b α xStar +
        ‖WithLp.toLp 2 (A.mulVec (x - xStar).ofLp)‖ ^ 2 + α ^ 2 * ‖x - xStar‖ ^ 2 := by
  set d : EuclideanSpace ℝ (Fin n) := x - xStar
  have hx : x = xStar + d := (add_sub_cancel xStar x).symm
  let rStar : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (A.mulVec xStar.ofLp) - b
  let Ad : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (A.mulVec d.ofLp)
  have hres : WithLp.toLp 2 (A.mulVec x.ofLp) - b = rStar + Ad := by
    ext i; simp [rStar, Ad, hx, Matrix.mulVec_add]; ring
  have horth : ⟪rStar, Ad⟫_ℝ + α ^ 2 * ⟪xStar, d⟫_ℝ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial]
    have hdot1 : dotProduct Ad.ofLp rStar.ofLp =
        dotProduct d.ofLp ((Aᵀ * A).mulVec xStar.ofLp - Aᵀ.mulVec b.ofLp) := by
      change dotProduct (A.mulVec d.ofLp) (A.mulVec xStar.ofLp - b.ofLp) = _
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, dotProduct_comm, Matrix.sub_vecMul,
        ← Matrix.mulVec_transpose, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec]
    have hdot2 : α ^ 2 * dotProduct d.ofLp xStar.ofLp =
        dotProduct d.ofLp ((α ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)).mulVec xStar.ofLp) := by
      simp [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hcomb : dotProduct d.ofLp ((Aᵀ * A).mulVec xStar.ofLp - Aᵀ.mulVec b.ofLp) +
        dotProduct d.ofLp ((α ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)).mulVec xStar.ofLp) =
        dotProduct d.ofLp ((Aᵀ * A + α ^ 2 • 1).mulVec xStar.ofLp - Aᵀ.mulVec b.ofLp) := by
      rw [← dotProduct_add, Matrix.add_mulVec]; congr 1; abel
    rw [hdot1, hdot2, hcomb, hnorm, sub_self, dotProduct_zero]
  have h1 := norm_add_sq_real rStar Ad
  have h2 := norm_add_sq_real xStar d
  rw [tikhonovObjective_def, tikhonovObjective_def, hres, h1]
  conv_lhs => enter [2, 2, 1, 1]; rw [hx]
  rw [h2]; dsimp only [rStar, Ad, d] at horth ⊢; linarith

/-- Unique global optimality of a normal-equation solution when `α ≠ 0`: any solution `xStar` of
`(Aᵀ * A + α ^ 2 • 1) xStar = Aᵀ b` globally minimizes `tikhonovObjective A b α`, with equality
if and only if `x = xStar`. -/
theorem tikhonovObjective_unique_min_of_normalEq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {α : ℝ} (hα : α ≠ 0) {xStar : EuclideanSpace ℝ (Fin n)}
    (hnorm : (Aᵀ * A + α ^ 2 • 1).mulVec xStar.ofLp = Aᵀ.mulVec b.ofLp)
    (x : EuclideanSpace ℝ (Fin n)) :
    tikhonovObjective A b α xStar ≤ tikhonovObjective A b α x ∧
      (tikhonovObjective A b α x = tikhonovObjective A b α xStar ↔ x = xStar) := by
  have hid := tikhonovObjective_eq_add_norm_sq_of_normalEq A b α hnorm x
  have h1 : 0 ≤ ‖WithLp.toLp 2 (A.mulVec (x - xStar).ofLp)‖ ^ 2 := sq_nonneg _
  have hα2 : 0 < α ^ 2 := sq_pos_of_ne_zero hα
  have h2 : 0 ≤ α ^ 2 * ‖x - xStar‖ ^ 2 := by positivity
  refine ⟨by linarith, ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩⟩
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith)))

/-- Existence and uniqueness of the normal-equation solution and global minimizer of
`tikhonovObjective A b α` for `α ≠ 0`, realized by `(A.tikhonovMatrix (α ^ 2)).toEuclideanLin b`.
-/
theorem existsUnique_tikhonovMinimizer {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {α : ℝ} (hα : α ≠ 0) :
    ∃! xStar : EuclideanSpace ℝ (Fin n),
      (Aᵀ * A + α ^ 2 • 1).mulVec xStar.ofLp = Aᵀ.mulVec b.ofLp ∧
        ∀ x : EuclideanSpace ℝ (Fin n),
          tikhonovObjective A b α xStar ≤ tikhonovObjective A b α x := by
  have hα2 : 0 < α ^ 2 := sq_pos_of_ne_zero hα
  let xStar : EuclideanSpace ℝ (Fin n) := (A.tikhonovMatrix (α ^ 2)).toEuclideanLin b
  have hnorm : (Aᵀ * A + α ^ 2 • 1).mulVec xStar.ofLp = Aᵀ.mulVec b.ofLp := by
    have h0 := congrArg WithLp.ofLp (Matrix.tikhonovMatrix_stationary_eq A b hα2)
    change Aᴴ.mulVec (A.mulVec xStar.ofLp - b.ofLp) + α ^ 2 • xStar.ofLp = 0 at h0
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mulVec_sub] at h0
    rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    exact sub_eq_zero.mp (by abel_nf at h0 ⊢; exact h0)
  refine ⟨xStar, ⟨hnorm, fun x ↦ (tikhonovObjective_unique_min_of_normalEq A b hα hnorm x).1⟩, ?_⟩
  rintro y ⟨_, hymin⟩
  exact (tikhonovObjective_unique_min_of_normalEq A b hα hnorm y).2.mp
    (le_antisymm (hymin xStar) (tikhonovObjective_unique_min_of_normalEq A b hα hnorm y).1)

/-- Planar point `(log ‖A x - b‖₂, log ‖x‖₂)` on the Tikhonov L-curve in log-log coordinates. -/
noncomputable def logLogLCurvePoint {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.log ‖WithLp.toLp 2 (A.mulVec x.ofLp) - b‖, Real.log ‖x‖]

/-- Definitional unfolding of `logLogLCurvePoint`. -/
theorem logLogLCurvePoint_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    logLogLCurvePoint A b x =
      WithLp.toLp 2 ![Real.log ‖WithLp.toLp 2 (A.mulVec x.ofLp) - b‖, Real.log ‖x‖] := by rfl

/-- First coordinate `log ‖A x - b‖₂` of `logLogLCurvePoint`. -/
@[simp]
theorem logLogLCurvePoint_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    logLogLCurvePoint A b x 0 = Real.log ‖WithLp.toLp 2 (A.mulVec x.ofLp) - b‖ := by rfl

/-- Second coordinate `log ‖x‖₂` of `logLogLCurvePoint`. -/
@[simp]
theorem logLogLCurvePoint_one {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    logLogLCurvePoint A b x 1 = Real.log ‖x‖ := by rfl

/-- Guarded exponential recovery of the residual norm `‖A x - b‖₂` and solution norm `‖x‖₂` from
`logLogLCurvePoint A b x` whenever `A x ≠ b` and `x ≠ 0`. -/
theorem exp_logLogLCurvePoint {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {x : EuclideanSpace ℝ (Fin n)}
    (hres : WithLp.toLp 2 (A.mulVec x.ofLp) ≠ b) (hx : x ≠ 0) :
    Real.exp (logLogLCurvePoint A b x 0) = ‖WithLp.toLp 2 (A.mulVec x.ofLp) - b‖ ∧
      Real.exp (logLogLCurvePoint A b x 1) = ‖x‖ :=
  ⟨Real.exp_log (norm_pos_iff.mpr (sub_ne_zero.mpr hres)),
   Real.exp_log (norm_pos_iff.mpr hx)⟩

/-- Interior 7-point `ConicCurv` profile on a planar sample `P : Fin (n + 7) → ℝ²`, evaluating
the curvature estimator at interior vertex `i + 3` for each `i : Fin (n + 1)`. -/
noncomputable def sampleConicCurv {n : ℕ}
    (P : Fin (n + 7) → EuclideanSpace ℝ (Fin 2)) (i : Fin (n + 1)) : ℝ :=
  conicCurv (P ⟨i.val, by omega⟩) (P ⟨i.val + 1, by omega⟩) (P ⟨i.val + 2, by omega⟩)
    (P ⟨i.val + 3, by omega⟩) (P ⟨i.val + 4, by omega⟩) (P ⟨i.val + 5, by omega⟩)
    (P ⟨i.val + 6, by omega⟩)

/-- Definitional unfolding of `sampleConicCurv`. -/
theorem sampleConicCurv_def {n : ℕ}
    (P : Fin (n + 7) → EuclideanSpace ℝ (Fin 2)) (i : Fin (n + 1)) :
    sampleConicCurv P i =
      conicCurv (P ⟨i.val, by omega⟩) (P ⟨i.val + 1, by omega⟩) (P ⟨i.val + 2, by omega⟩)
        (P ⟨i.val + 3, by omega⟩) (P ⟨i.val + 4, by omega⟩) (P ⟨i.val + 5, by omega⟩)
        (P ⟨i.val + 6, by omega⟩) := by rfl

/-- Direct `SE(2)` invariance of `sampleConicCurv` at interior sample index `i` when the two
consecutive ABFH tangent lines around `P (i + 3)` intersect at finite affine points. -/
theorem sampleConicCurv_planarRot {n : ℕ} (φ : ℝ) (v : EuclideanSpace ℝ (Fin 2))
    (P : Fin (n + 7) → EuclideanSpace ℝ (Fin 2)) (i : Fin (n + 1))
    (hm1 : (abfhTangentLine (P ⟨i.val, by omega⟩) (P ⟨i.val + 1, by omega⟩)
        (P ⟨i.val + 2, by omega⟩) (P ⟨i.val + 3, by omega⟩) (P ⟨i.val + 4, by omega⟩) ⨯₃
      abfhTangentLine (P ⟨i.val + 1, by omega⟩) (P ⟨i.val + 2, by omega⟩)
        (P ⟨i.val + 3, by omega⟩) (P ⟨i.val + 4, by omega⟩) (P ⟨i.val + 5, by omega⟩)) 2 ≠ 0)
    (hp1 : (abfhTangentLine (P ⟨i.val + 1, by omega⟩) (P ⟨i.val + 2, by omega⟩)
        (P ⟨i.val + 3, by omega⟩) (P ⟨i.val + 4, by omega⟩) (P ⟨i.val + 5, by omega⟩) ⨯₃
      abfhTangentLine (P ⟨i.val + 2, by omega⟩) (P ⟨i.val + 3, by omega⟩)
        (P ⟨i.val + 4, by omega⟩) (P ⟨i.val + 5, by omega⟩) (P ⟨i.val + 6, by omega⟩)) 2 ≠ 0) :
    sampleConicCurv (fun k ↦ EuclideanGeometry.planarRot φ (P k) + v) i =
      sampleConicCurv P i :=
  conicCurv_planarRot φ v _ _ _ _ _ _ _ hm1 hp1

/-- Discrete corner index selector returning an interior sample index maximizing `sampleConicCurv`
over `Fin (n + 1)`. -/
noncomputable def sampleCornerIndex {n : ℕ}
    (P : Fin (n + 7) → EuclideanSpace ℝ (Fin 2)) : Fin (n + 1) :=
  (Finset.exists_max_image Finset.univ (sampleConicCurv P) Finset.univ_nonempty).choose

/-- Every interior sample curvature is bounded above by the curvature at `sampleCornerIndex P`. -/
theorem sampleConicCurv_le_sampleCornerIndex {n : ℕ}
    (P : Fin (n + 7) → EuclideanSpace ℝ (Fin 2)) (j : Fin (n + 1)) :
    sampleConicCurv P j ≤ sampleConicCurv P (sampleCornerIndex P) :=
  (Finset.exists_max_image Finset.univ (sampleConicCurv P) Finset.univ_nonempty).choose_spec.2 j
    (Finset.mem_univ j)

/-- If `iStar` strictly maximizes `sampleConicCurv P` over all `j ≠ iStar`, then
`sampleCornerIndex P = iStar`. -/
theorem sampleCornerIndex_eq_of_strictMax {n : ℕ}
    {P : Fin (n + 7) → EuclideanSpace ℝ (Fin 2)} {iStar : Fin (n + 1)}
    (hmax : ∀ j : Fin (n + 1), j ≠ iStar → sampleConicCurv P j < sampleConicCurv P iStar) :
    sampleCornerIndex P = iStar := by
  by_contra hne
  exact lt_irrefl _ ((hmax (sampleCornerIndex P) hne).trans_le
    (sampleConicCurv_le_sampleCornerIndex P iStar))

/-- `SE(2)` invariance of `sampleCornerIndex` when `P` admits a strict interior curvature maximum
and all interior 7-point windows have finite ABFH tangent intersections. -/
theorem sampleCornerIndex_planarRot {n : ℕ} (φ : ℝ) (v : EuclideanSpace ℝ (Fin 2))
    {P : Fin (n + 7) → EuclideanSpace ℝ (Fin 2)} {iStar : Fin (n + 1)}
    (hmax : ∀ j : Fin (n + 1), j ≠ iStar → sampleConicCurv P j < sampleConicCurv P iStar)
    (hm1 : ∀ i : Fin (n + 1),
      (abfhTangentLine (P ⟨i.val, by omega⟩) (P ⟨i.val + 1, by omega⟩)
          (P ⟨i.val + 2, by omega⟩) (P ⟨i.val + 3, by omega⟩) (P ⟨i.val + 4, by omega⟩) ⨯₃
        abfhTangentLine (P ⟨i.val + 1, by omega⟩) (P ⟨i.val + 2, by omega⟩)
          (P ⟨i.val + 3, by omega⟩) (P ⟨i.val + 4, by omega⟩) (P ⟨i.val + 5, by omega⟩)) 2 ≠ 0)
    (hp1 : ∀ i : Fin (n + 1),
      (abfhTangentLine (P ⟨i.val + 1, by omega⟩) (P ⟨i.val + 2, by omega⟩)
          (P ⟨i.val + 3, by omega⟩) (P ⟨i.val + 4, by omega⟩) (P ⟨i.val + 5, by omega⟩) ⨯₃
        abfhTangentLine (P ⟨i.val + 2, by omega⟩) (P ⟨i.val + 3, by omega⟩)
          (P ⟨i.val + 4, by omega⟩) (P ⟨i.val + 5, by omega⟩) (P ⟨i.val + 6, by omega⟩)) 2 ≠ 0) :
    sampleCornerIndex (fun k ↦ EuclideanGeometry.planarRot φ (P k) + v) = sampleCornerIndex P := by
  rw [sampleCornerIndex_eq_of_strictMax hmax]
  refine sampleCornerIndex_eq_of_strictMax fun j hj ↦ ?_
  rw [sampleConicCurv_planarRot φ v P j (hm1 j) (hp1 j),
    sampleConicCurv_planarRot φ v P iStar (hm1 iStar) (hp1 iStar)]
  exact hmax j hj

private noncomputable def parabolaPt (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![t, t ^ 2]

private noncomputable def parabolaConicMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![2, 0, 0], ![0, 0, -1], ![0, -1, 0]]

private lemma parabolaConicMatrix_isSymm : parabolaConicMatrix.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma parabolaConicMatrix_det_ne_zero : parabolaConicMatrix.det ≠ 0 := by
  rw [parabolaConicMatrix, Matrix.det_fin_three]; norm_num

private lemma isOnConic_parabolaPt (t : ℝ) :
    EuclideanGeometry.IsOnConic parabolaConicMatrix
      (EuclideanGeometry.affineToProj (parabolaPt t)) := by
  rw [EuclideanGeometry.isOnConic_iff]
  simp only [parabolaConicMatrix, parabolaPt, EuclideanGeometry.affineToProj_def, Matrix.mulVec,
    dotProduct, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

private lemma parabolaConicMatrix_mulVec (t : ℝ) :
    parabolaConicMatrix.mulVec (EuclideanGeometry.affineToProj (parabolaPt t)) =
      ![2 * t, -1, -(t ^ 2)] := by
  ext i; fin_cases i <;> simp [parabolaConicMatrix, parabolaPt,
    EuclideanGeometry.affineToProj_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma parabolaPt_injective : Function.Injective parabolaPt := fun a b h ↦ by
  simpa [parabolaPt] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h

private lemma parabola_tangent_cross (a b : ℝ) :
    (![2 * a, -1, -(a ^ 2)] : Fin 3 → ℝ) ⨯₃ ![2 * b, -1, -(b ^ 2)] =
      ![(b - a) * (a + b), 2 * a * b * (b - a), 2 * (b - a)] := by
  ext i; fin_cases i <;> simp [cross_apply] <;> ring

private lemma parabola_tangent_meet {a b : ℝ} (hab : a ≠ b) :
    projLineMeet ![2 * a, -1, -(a ^ 2)] ![2 * b, -1, -(b ^ 2)] =
      WithLp.toLp 2 ![(a + b) / 2, a * b] := by
  have hd : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  rw [projLineMeet_def, parabola_tangent_cross]
  ext i; fin_cases i
  · change ((b - a) * (a + b)) / (2 * (b - a)) = (a + b) / 2; field_simp [hd]
  · change (2 * a * b * (b - a)) / (2 * (b - a)) = a * b; field_simp [hd]

private lemma norm_parabola_meet_sub {a t₀ s : ℝ} (hs : 0 ≤ s) (hsq : 1 + 4 * t₀ ^ 2 = s ^ 2) :
    ‖(WithLp.toLp 2 ![(a + t₀) / 2, a * t₀] : EuclideanSpace ℝ (Fin 2)) - parabolaPt t₀‖ =
      |a - t₀| / 2 * s := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, mul_pow, div_pow, sq_abs]
  change ‖(a + t₀) / 2 - t₀‖ ^ 2 + ‖a * t₀ - t₀ ^ 2‖ ^ 2 = (a - t₀) ^ 2 / 2 ^ 2 * s ^ 2
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  linear_combination ((a - t₀) ^ 2 / 4) * hsq

private lemma conicCurv_parabola_strictMono {t : Fin 7 → ℝ} (ht : StrictMono t) {s : ℝ}
    (hs : 0 < s) (hsq : 1 + 4 * t 3 ^ 2 = s ^ 2) :
    ((abfhTangentLine (parabolaPt (t 0)) (parabolaPt (t 1)) (parabolaPt (t 2))
        (parabolaPt (t 3)) (parabolaPt (t 4)) ⨯₃
      abfhTangentLine (parabolaPt (t 1)) (parabolaPt (t 2)) (parabolaPt (t 3))
        (parabolaPt (t 4)) (parabolaPt (t 5))) 2 ≠ 0) ∧
    ((abfhTangentLine (parabolaPt (t 1)) (parabolaPt (t 2)) (parabolaPt (t 3))
        (parabolaPt (t 4)) (parabolaPt (t 5)) ⨯₃
      abfhTangentLine (parabolaPt (t 2)) (parabolaPt (t 3)) (parabolaPt (t 4))
        (parabolaPt (t 5)) (parabolaPt (t 6))) 2 ≠ 0) ∧
    conicCurv (parabolaPt (t 0)) (parabolaPt (t 1)) (parabolaPt (t 2)) (parabolaPt (t 3))
        (parabolaPt (t 4)) (parabolaPt (t 5)) (parabolaPt (t 6)) = 2 / s ^ 3 := by
  have hInj : Function.Injective (fun k : Fin 7 ↦ parabolaPt (t k)) :=
    parabolaPt_injective.comp ht.injective
  have hOn : ∀ k : Fin 7, EuclideanGeometry.IsOnConic parabolaConicMatrix
      (EuclideanGeometry.affineToProj (parabolaPt (t k))) := fun k ↦ isOnConic_parabolaPt (t k)
  obtain ⟨c2, hc2, hr2⟩ := abfhTangentLine_eq_smul_mulVec_of_isOnConic
    parabolaConicMatrix_isSymm parabolaConicMatrix_det_ne_zero
    (P := fun k : Fin 5 ↦ parabolaPt (t ⟨k.val, by omega⟩))
    (hInj.comp fun a b h ↦ Fin.ext (Fin.mk.inj h)) (fun k ↦ hOn _)
  obtain ⟨c3, hc3, hr3⟩ := abfhTangentLine_eq_smul_mulVec_of_isOnConic
    parabolaConicMatrix_isSymm parabolaConicMatrix_det_ne_zero
    (P := fun k : Fin 5 ↦ parabolaPt (t ⟨k.val + 1, by omega⟩))
    (hInj.comp fun a b h ↦ Fin.ext (Nat.add_right_cancel (Fin.mk.inj h))) (fun k ↦ hOn _)
  obtain ⟨c4, hc4, hr4⟩ := abfhTangentLine_eq_smul_mulVec_of_isOnConic
    parabolaConicMatrix_isSymm parabolaConicMatrix_det_ne_zero
    (P := fun k : Fin 5 ↦ parabolaPt (t ⟨k.val + 2, by omega⟩))
    (hInj.comp fun a b h ↦ Fin.ext (Nat.add_right_cancel (Fin.mk.inj h))) (fun k ↦ hOn _)
  change abfhTangentLine (parabolaPt (t 0)) (parabolaPt (t 1)) (parabolaPt (t 2))
    (parabolaPt (t 3)) (parabolaPt (t 4)) =
    c2 • parabolaConicMatrix.mulVec (EuclideanGeometry.affineToProj (parabolaPt (t 2))) at hr2
  change abfhTangentLine (parabolaPt (t 1)) (parabolaPt (t 2)) (parabolaPt (t 3))
    (parabolaPt (t 4)) (parabolaPt (t 5)) =
    c3 • parabolaConicMatrix.mulVec (EuclideanGeometry.affineToProj (parabolaPt (t 3))) at hr3
  change abfhTangentLine (parabolaPt (t 2)) (parabolaPt (t 3)) (parabolaPt (t 4))
    (parabolaPt (t 5)) (parabolaPt (t 6)) =
    c4 • parabolaConicMatrix.mulVec (EuclideanGeometry.affineToProj (parabolaPt (t 4))) at hr4
  rw [parabolaConicMatrix_mulVec] at hr2 hr3 hr4
  have ht23 : t 2 < t 3 := ht (by decide)
  have ht34 : t 3 < t 4 := ht (by decide)
  have ht24 : t 2 < t 4 := ht (by decide)
  have hm1 : (abfhTangentLine (parabolaPt (t 0)) (parabolaPt (t 1)) (parabolaPt (t 2))
      (parabolaPt (t 3)) (parabolaPt (t 4)) ⨯₃
    abfhTangentLine (parabolaPt (t 1)) (parabolaPt (t 2)) (parabolaPt (t 3))
      (parabolaPt (t 4)) (parabolaPt (t 5))) 2 ≠ 0 := by
    rw [hr2, hr3]
    simp only [map_smul, LinearMap.smul_apply, parabola_tangent_cross, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val]
    exact mul_ne_zero hc3 (mul_ne_zero hc2 (mul_ne_zero two_ne_zero (sub_ne_zero.mpr ht23.ne')))
  have hp1 : (abfhTangentLine (parabolaPt (t 1)) (parabolaPt (t 2)) (parabolaPt (t 3))
      (parabolaPt (t 4)) (parabolaPt (t 5)) ⨯₃
    abfhTangentLine (parabolaPt (t 2)) (parabolaPt (t 3)) (parabolaPt (t 4))
      (parabolaPt (t 5)) (parabolaPt (t 6))) 2 ≠ 0 := by
    rw [hr3, hr4]
    simp only [map_smul, LinearMap.smul_apply, parabola_tangent_cross, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val]
    exact mul_ne_zero hc4 (mul_ne_zero hc3 (mul_ne_zero two_ne_zero (sub_ne_zero.mpr ht34.ne')))
  refine ⟨hm1, hp1, ?_⟩
  rw [conicCurv_def, conicCurvGivenTangents_def, conicCurvLeftGivenTangents_def,
    conicCurvRightGivenTangents_def, hr2, hr3, hr4, projLineMeet_smul_left hc2,
    projLineMeet_smul_right hc3, projLineMeet_smul_left hc3, projLineMeet_smul_right hc4,
    parabola_tangent_meet ht23.ne, parabola_tangent_meet ht34.ne]
  dsimp only
  have hQ34 : (WithLp.toLp 2 ![(t 3 + t 4) / 2, t 3 * t 4] : EuclideanSpace ℝ (Fin 2)) =
      WithLp.toLp 2 ![(t 4 + t 3) / 2, t 4 * t 3] := by
    ext i; fin_cases i <;> simp <;> ring
  have hden : signedAreaCW (parabolaPt (t 2)) (parabolaPt (t 3)) (parabolaPt (t 4)) =
      -((t 3 - t 2) * (t 4 - t 2) * (t 4 - t 3)) / 2 := by
    simp only [parabolaPt, signedAreaCW_def, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  rw [hden, norm_parabola_meet_sub hs.le hsq, abs_of_neg (sub_neg.mpr ht23),
    show -(t 2 - t 3) = t 3 - t 2 by ring, hQ34,
    norm_parabola_meet_sub hs.le hsq, abs_of_pos (sub_pos.mpr ht34)]
  simp only [parabolaPt, signedAreaCW_def, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [sub_ne_zero.mpr ht23.ne', sub_ne_zero.mpr ht34.ne', sub_ne_zero.mpr ht24.ne', hs.ne']
  ring

/-- Nine-point convex planar curve sample `(x_k, x_k²)` with three interior 7-point windows
centered at `x = -3/8`, `x = 0`, and `x = 3/8`, modeling a smooth convex corner flanked by
flatter branches. -/
noncomputable def lCurveCornerSample : Fin 9 → EuclideanSpace ℝ (Fin 2) :=
  fun k ↦
    let xs : Fin 9 → ℝ := ![-(3 / 2), -1, -(3 / 4), -(3 / 8), 0, 3 / 8, 3 / 4, 1, 3 / 2]
    WithLp.toLp 2 ![xs k, xs k ^ 2]

/-- Definitional unfolding of `lCurveCornerSample`. -/
theorem lCurveCornerSample_def (k : Fin 9) :
    lCurveCornerSample k =
      let xs : Fin 9 → ℝ := ![-(3 / 2), -1, -(3 / 4), -(3 / 8), 0, 3 / 8, 3 / 4, 1, 3 / 2]
      WithLp.toLp 2 ![xs k, xs k ^ 2] := by rfl

/-- Concrete corner-detection witness: `lCurveCornerSample` is in general position, its three
interior `ConicCurv` values are `(128 / 125, 2, 128 / 125)`, and `sampleCornerIndex` uniquely
selects the central corner index `1` under any `SE(2)` rigid motion. -/
theorem lCurveCornerSample_witness (φ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    InGeneralPosition lCurveCornerSample ∧
      sampleConicCurv lCurveCornerSample 0 = 128 / 125 ∧
      sampleConicCurv lCurveCornerSample 1 = 2 ∧
      sampleConicCurv lCurveCornerSample 2 = 128 / 125 ∧
      sampleCornerIndex lCurveCornerSample = 1 ∧
      sampleCornerIndex (fun k ↦ EuclideanGeometry.planarRot φ (lCurveCornerSample k) + v) = 1 := by
  let xs : Fin 9 → ℝ := ![-(3 / 2), -1, -(3 / 4), -(3 / 8), 0, 3 / 8, 3 / 4, 1, 3 / 2]
  have hPeq : lCurveCornerSample = fun k ↦ parabolaPt (xs k) := rfl
  have hxs : StrictMono xs := fun a b hab ↦ by
    fin_cases a <;> fin_cases b
    all_goals dsimp only at hab ⊢
    all_goals first | (simp only [Fin.lt_def] at hab; omega) | (dsimp only [xs]; norm_num)
  have hGen : InGeneralPosition lCurveCornerSample :=
    inGeneralPosition_of_isOnConic parabolaConicMatrix_isSymm parabolaConicMatrix_det_ne_zero
      (parabolaPt_injective.comp hxs.injective) (fun k ↦ isOnConic_parabolaPt (xs k))
  have hw0 := conicCurv_parabola_strictMono (t := fun k : Fin 7 ↦ xs ⟨k.val, by omega⟩)
    (fun a b hab ↦ hxs (by exact hab)) (s := 5 / 4) (by norm_num) (by norm_num [xs])
  have hw1 := conicCurv_parabola_strictMono (t := fun k : Fin 7 ↦ xs ⟨1 + k.val, by omega⟩)
    (fun a b hab ↦ hxs (by simp only [Fin.lt_def] at hab ⊢; omega))
    (s := 1) (by norm_num) (by norm_num [xs])
  have hw2 := conicCurv_parabola_strictMono (t := fun k : Fin 7 ↦ xs ⟨2 + k.val, by omega⟩)
    (fun a b hab ↦ hxs (by simp only [Fin.lt_def] at hab ⊢; omega))
    (s := 5 / 4) (by norm_num) (by norm_num [xs])
  have hc0 : sampleConicCurv lCurveCornerSample 0 = 128 / 125 := by
    rw [sampleConicCurv_def, hPeq]; exact hw0.2.2.trans (by norm_num)
  have hc1 : sampleConicCurv lCurveCornerSample 1 = 2 := by
    rw [sampleConicCurv_def, hPeq]; exact hw1.2.2.trans (by norm_num)
  have hc2 : sampleConicCurv lCurveCornerSample 2 = 128 / 125 := by
    rw [sampleConicCurv_def, hPeq]; exact hw2.2.2.trans (by norm_num)
  have hmax : ∀ j : Fin 3, j ≠ 1 →
      sampleConicCurv lCurveCornerSample j < sampleConicCurv lCurveCornerSample 1 := by
    intro j hj; fin_cases j <;> dsimp only at hj ⊢
    · change sampleConicCurv lCurveCornerSample 0 < _; rw [hc0, hc1]; norm_num
    · exact absurd rfl hj
    · change sampleConicCurv lCurveCornerSample 2 < _; rw [hc2, hc1]; norm_num
  have hcorner : sampleCornerIndex lCurveCornerSample = 1 := sampleCornerIndex_eq_of_strictMax hmax
  have hrot : sampleCornerIndex
      (fun k ↦ EuclideanGeometry.planarRot φ (lCurveCornerSample k) + v) = 1 := by
    rw [sampleCornerIndex_planarRot φ v hmax
      (fun i ↦ by fin_cases i <;> dsimp only [hPeq]; exacts [hw0.1, hw1.1, hw2.1])
      (fun i ↦ by fin_cases i <;> dsimp only [hPeq]; exacts [hw0.2.1, hw1.2.1, hw2.2.1]), hcorner]
  exact ⟨hGen, hc0, hc1, hc2, hcorner, hrot⟩

end TikhonovAndLCurve

/-! ### Section 7: Binary Interpolatory Subdivision Snakes and Elastica Quadrature -/

section SubdivisionPolymorphic

/-- Single refinement step of a two-point binary interpolatory subdivision scheme `F : E → E → E`,
inserting `F p q` between each consecutive pair `(p, q)` while preserving all existing vertices. -/
def subdivideStep {E : Type*} (F : E → E → E) : List E → List E
  | [] => []
  | [p] => [p]
  | p :: q :: rest => p :: F p q :: subdivideStep F (q :: rest)

/-- `subdivideStep` maps the empty list to the empty list. -/
@[simp] theorem subdivideStep_nil {E : Type*} (F : E → E → E) :
    subdivideStep F ([] : List E) = [] := by rfl

/-- `subdivideStep` fixes any singleton list `[p]`. -/
@[simp] theorem subdivideStep_singleton {E : Type*} (F : E → E → E) (p : E) :
    subdivideStep F [p] = [p] := by rfl

/-- Recursive unfolding of `subdivideStep` on `p :: q :: rest`. -/
@[simp] theorem subdivideStep_cons_cons {E : Type*} (F : E → E → E) (p q : E) (rest : List E) :
    subdivideStep F (p :: q :: rest) = p :: F p q :: subdivideStep F (q :: rest) := by rfl

/-- `j`-fold iteration of the binary interpolatory subdivision operator `subdivideStep F`. -/
def subdivideIter {E : Type*} (F : E → E → E) : ℕ → List E → List E
  | 0, pts => pts
  | j + 1, pts => subdivideStep F (subdivideIter F j pts)

/-- Zero subdivision steps act as the identity on `pts`. -/
@[simp] theorem subdivideIter_zero {E : Type*} (F : E → E → E) (pts : List E) :
    subdivideIter F 0 pts = pts := by rfl

/-- Step equation `subdivideIter F (j + 1) pts = subdivideStep F (subdivideIter F j pts)`. -/
theorem subdivideIter_succ {E : Type*} (F : E → E → E) (j : ℕ) (pts : List E) :
    subdivideIter F (j + 1) pts = subdivideStep F (subdivideIter F j pts) := by rfl

/-- `subdivideIter` preserves the empty list at every level `j`. -/
@[simp] theorem subdivideIter_nil {E : Type*} (F : E → E → E) (j : ℕ) :
    subdivideIter F j ([] : List E) = [] := by
  induction j with | zero => rfl | succ _ ih => simp [subdivideIter_succ, ih]

/-- `subdivideIter` fixes any singleton list `[p]` at every level `j`. -/
@[simp] theorem subdivideIter_singleton {E : Type*} (F : E → E → E) (j : ℕ) (p : E) :
    subdivideIter F j [p] = [p] := by
  induction j with | zero => rfl | succ _ ih => simp [subdivideIter_succ, ih]

/-- Addition law `subdivideIter F (j + d) pts = subdivideIter F d (subdivideIter F j pts)`. -/
theorem subdivideIter_add {E : Type*} (F : E → E → E) (j d : ℕ) (pts : List E) :
    subdivideIter F (j + d) pts = subdivideIter F d (subdivideIter F j pts) := by
  induction d with
  | zero => rfl
  | succ d ih => rw [Nat.add_succ, subdivideIter_succ, ih, ← subdivideIter_succ]

private lemma subdivideStep_ne_nil {E : Type*} (F : E → E → E) {pts : List E} (h : pts ≠ []) :
    subdivideStep F pts ≠ [] := by
  match pts with | [] => exact absurd rfl h | [_] => simp | _ :: _ :: _ => simp

private lemma subdivideIter_ne_nil {E : Type*} (F : E → E → E) {pts : List E} (h : pts ≠ [])
    (j : ℕ) : subdivideIter F j pts ≠ [] := by
  induction j with | zero => exact h | succ _ ih => exact subdivideStep_ne_nil F ih

/-- Length law `|P^{j+1}| = 2 |P^j| - 1` for a single binary subdivision step on a nonempty
control polygon. -/
theorem subdivideStep_length_of_nonempty {E : Type*} (F : E → E → E) {pts : List E}
    (h : pts ≠ []) : (subdivideStep F pts).length = 2 * pts.length - 1 := by
  induction pts with
  | nil => exact absurd rfl h
  | cons p rest ih =>
    cases rest with
    | nil => rfl
    | cons q rest' =>
      have hlen := ih (List.cons_ne_nil q rest')
      simp only [subdivideStep_cons_cons, List.length_cons] at hlen ⊢; omega

/-- Iterated length law `|P^j| = 2^j (|P^0| - 1) + 1` for `j` binary subdivision steps on a
nonempty control polygon. -/
theorem subdivideIter_length_of_nonempty {E : Type*} (F : E → E → E) {pts : List E}
    (h : pts ≠ []) (j : ℕ) :
    (subdivideIter F j pts).length = 2 ^ j * (pts.length - 1) + 1 := by
  induction j with
  | zero => have := List.length_pos_iff.mpr h; simp; omega
  | succ j ih =>
    rw [subdivideIter_succ, subdivideStep_length_of_nonempty F (subdivideIter_ne_nil F h j), ih]
    have hmul : 2 ^ (j + 1) * (pts.length - 1) = 2 * (2 ^ j * (pts.length - 1)) := by ring
    rw [hmul]; omega

/-- Length of the `j`-step refined polygon from a three-point control arc `[P₀, P₁, P₂]`. -/
@[simp]
theorem subdivideIter_three_length {E : Type*} (F : E → E → E) (j : ℕ) (P₀ P₁ P₂ : E) :
    (subdivideIter F j [P₀, P₁, P₂]).length = 2 ^ (j + 1) + 1 := by
  rw [subdivideIter_length_of_nonempty F (List.cons_ne_nil P₀ [P₁, P₂]) j]
  simp only [List.length_cons, List.length_nil]; ring

/-- Bound guaranteeing `2 * k < (subdivideStep F pts).length` whenever `k < pts.length`. -/
theorem subdivideStep_even_lt {E : Type*} (F : E → E → E) {pts : List E} {k : ℕ}
    (hk : k < pts.length) : 2 * k < (subdivideStep F pts).length := by
  rw [subdivideStep_length_of_nonempty F (List.ne_nil_of_length_pos (by omega))]; omega

/-- Bound guaranteeing `2 * k + 1 < (subdivideStep F pts).length` whenever `k + 1 < pts.length`. -/
theorem subdivideStep_odd_lt {E : Type*} (F : E → E → E) {pts : List E} {k : ℕ}
    (hk : k + 1 < pts.length) : 2 * k + 1 < (subdivideStep F pts).length := by
  rw [subdivideStep_length_of_nonempty F (List.ne_nil_of_length_pos (by omega))]; omega

/-- Even-index interpolation law `(subdivideStep F pts)[2 * k] = pts[k]`. -/
theorem subdivideStep_even {E : Type*} (F : E → E → E) {pts : List E} {k : ℕ}
    (hk : k < pts.length) :
    (subdivideStep F pts)[2 * k]'(subdivideStep_even_lt F hk) = pts[k] := by
  induction pts generalizing k with
  | nil => nomatch hk
  | cons p rest ih =>
    cases rest with
    | nil =>
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0; rfl
    | cons q rest' =>
      cases k with
      | zero => rfl
      | succ k' => simpa [Nat.mul_succ] using ih (by simpa using hk : k' < (q :: rest').length)

/-- Odd-index insertion law `(subdivideStep F pts)[2 * k + 1] = F pts[k] pts[k + 1]`. -/
theorem subdivideStep_odd {E : Type*} (F : E → E → E) {pts : List E} {k : ℕ}
    (hk : k + 1 < pts.length) :
    (subdivideStep F pts)[2 * k + 1]'(subdivideStep_odd_lt F hk) = F pts[k] pts[k + 1] := by
  induction pts generalizing k with
  | nil => nomatch hk
  | cons p rest ih =>
    cases rest with
    | nil => simp at hk
    | cons q rest' =>
      cases k with
      | zero => rfl
      | succ k' =>
        have hk' : k' + 1 < (q :: rest').length := by simpa using hk
        have hidx : 2 * (k' + 1) + 1 = (2 * k' + 1) + 2 := by omega
        have hstep : (subdivideStep F (p :: q :: rest'))[2 * (k' + 1) + 1]'(
            subdivideStep_odd_lt F hk) =
            (subdivideStep F (q :: rest'))[2 * k' + 1]'(subdivideStep_odd_lt F hk') := by
          simp only [subdivideStep_cons_cons, hidx, List.getElem_cons_succ]
        rw [hstep, ih hk']
        rfl

/-- Bound guaranteeing `2 ^ d * m < (subdivideIter F (j + d) pts).length` whenever
`m < (subdivideIter F j pts).length`. -/
theorem subdivideIter_dyadic_lt {E : Type*} (F : E → E → E) {pts : List E} {j d m : ℕ}
    (hm : m < (subdivideIter F j pts).length) :
    2 ^ d * m < (subdivideIter F (j + d) pts).length := by
  induction d with
  | zero => simpa using hm
  | succ d ih =>
    rw [show j + (d + 1) = (j + d) + 1 by omega, subdivideIter_succ,
      show 2 ^ (d + 1) * m = 2 * (2 ^ d * m) by ring]
    exact subdivideStep_even_lt F ih

/-- Dyadic interpolation theorem: subdividing `d` additional times preserves every level-`j` vertex
at scaled index `2 ^ d * m`. -/
theorem subdivideIter_dyadic {E : Type*} (F : E → E → E) {pts : List E} {j m : ℕ} (d : ℕ)
    (hm : m < (subdivideIter F j pts).length) :
    (subdivideIter F (j + d) pts)[2 ^ d * m]'(subdivideIter_dyadic_lt F hm) =
      (subdivideIter F j pts)[m] := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hpow : 2 ^ (d + 1) * m = 2 * (2 ^ d * m) := by ring
    have heq : (subdivideIter F (j + (d + 1)) pts)[2 ^ (d + 1) * m]'(subdivideIter_dyadic_lt F hm) =
        (subdivideStep F (subdivideIter F (j + d) pts))[2 * (2 ^ d * m)]'(
          subdivideStep_even_lt F (subdivideIter_dyadic_lt F hm)) := by
      simp only [Nat.add_succ, subdivideIter_succ, hpow]
    rw [heq, subdivideStep_even F (subdivideIter_dyadic_lt F hm), ih]

/-- Two-level dyadic interpolation specialization `P^{j+2}_{4m} = P^j_m` (`d = 2`). -/
theorem subdivideIter_four_mul {E : Type*} (F : E → E → E) {pts : List E} {j m : ℕ}
    (hm : m < (subdivideIter F j pts).length) :
    (subdivideIter F (j + 2) pts)[4 * m]'(by
        simpa [show (4 : ℕ) = 2 ^ 2 by norm_num] using subdivideIter_dyadic_lt F (d := 2) hm) =
      (subdivideIter F j pts)[m] := by
  simpa [show (4 : ℕ) = 2 ^ 2 by norm_num] using subdivideIter_dyadic F (d := 2) hm

/-- Functoriality of `subdivideStep` under any map intertwining two subdivision rules. -/
theorem subdivideStep_map {E E' : Type*} (F : E → E → E) (F' : E' → E' → E') (g : E → E')
    (hg : ∀ p q, F' (g p) (g q) = g (F p q)) (pts : List E) :
    subdivideStep F' (pts.map g) = (subdivideStep F pts).map g := by
  induction pts with
  | nil => rfl
  | cons p rest ih =>
    cases rest with
    | nil => rfl
    | cons q rest' =>
      rw [List.map_cons, List.map_cons, subdivideStep_cons_cons, subdivideStep_cons_cons,
        List.map_cons, List.map_cons, hg, ← List.map_cons, ih]

/-- Functoriality of `subdivideIter` under any map intertwining two subdivision rules. -/
theorem subdivideIter_map {E E' : Type*} (F : E → E → E) (F' : E' → E' → E') (g : E → E')
    (hg : ∀ p q, F' (g p) (g q) = g (F p q)) (j : ℕ) (pts : List E) :
    subdivideIter F' j (pts.map g) = (subdivideIter F j pts).map g := by
  induction j with
  | zero => rfl
  | succ j ih => rw [subdivideIter_succ, subdivideIter_succ, ih, subdivideStep_map F F' g hg]

private lemma pow_two_pred_rel {j : ℕ} (hj : 1 ≤ j) :
    2 ^ j = 2 * 2 ^ (j - 1) ∧ 2 ^ (j + 1) = 4 * 2 ^ (j - 1) ∧
      2 ^ (j + 2) = 8 * 2 ^ (j - 1) := by
  cases j with
  | zero => omega
  | succ k => simp only [Nat.add_sub_cancel]; refine ⟨by ring, by ring, by ring⟩

/-- Exact 7-point stencil index-bounds theorem: for `1 ≤ j`, `r < 2 ^ (j - 1)`, and midpoint index
`m = 2 ^ j * i₀ + 2 * r + 1`, the level-`(j + 2)` center index `4 * m` satisfies
`2 ^ (j + 2) * i₀ + 3 ≤ 4 * m ∧ 4 * m ≤ 2 ^ (j + 2) * (i₀ + 2) - 3`. -/
theorem subdivisionStencil_bounds {j i₀ r : ℕ} (hj : 1 ≤ j) (hr : r < 2 ^ (j - 1)) :
    let m := 2 ^ j * i₀ + 2 * r + 1
    2 ^ (j + 2) * i₀ + 3 ≤ 4 * m ∧ 4 * m ≤ 2 ^ (j + 2) * (i₀ + 2) - 3 := by
  intro m
  obtain ⟨hp0, _, hp2⟩ := pow_two_pred_rel hj
  have h1 : 2 ^ j * i₀ = 2 * (2 ^ (j - 1) * i₀) := by rw [hp0]; ring
  have h2 : 2 ^ (j + 2) * i₀ = 8 * (2 ^ (j - 1) * i₀) := by rw [hp2]; ring
  have h3 : 2 ^ (j + 2) * (i₀ + 2) = 8 * (2 ^ (j - 1) * i₀) + 16 * 2 ^ (j - 1) := by
    rw [hp2]; ring
  dsimp only [m]; rw [h1, h2, h3]; omega

/-- For a three-point control arc `[P₀, P₁, P₂]`, `1 ≤ j`, and `r < 2 ^ (j - 1)`, all seven
stencil indices `8 * r + 1, ..., 8 * r + 7` around `4 * (2 * r + 1) = 8 * r + 4` lie strictly
within `subdivideIter F (j + 2) [P₀, P₁, P₂]`. -/
theorem subdivisionStencil_arc_lt {E : Type*} (F : E → E → E) (P₀ P₁ P₂ : E) {j r s : ℕ}
    (hj : 1 ≤ j) (hr : r < 2 ^ (j - 1)) (hs : s ≤ 6) :
    8 * r + 1 + s < (subdivideIter F (j + 2) [P₀, P₁, P₂]).length := by
  have hb := (subdivisionStencil_bounds (i₀ := 0) hj hr).2
  rw [subdivideIter_three_length]
  have hlen : 2 ^ ((j + 2) + 1) = 2 ^ (j + 2) * 2 := by ring
  omega

/-- Vertex `m` (with zero fallback outside bounds) of the `j`-step subdivided polygon starting
from `[P₀, P₁, P₂]`. -/
def subdivisionArcPoint {E : Type*} [Zero E] (F : E → E → E) (j : ℕ) (P₀ P₁ P₂ : E) (m : ℕ) : E :=
  (subdivideIter F j [P₀, P₁, P₂]).getD m 0

private lemma list_getD_eq_getElem {E : Type*} [Zero E] (xs : List E) {m : ℕ}
    (hm : m < xs.length) : xs.getD m 0 = xs[m] := by simp [hm]

/-- Within bounds, `subdivisionArcPoint` agrees with `(subdivideIter F j [P₀, P₁, P₂])[m]`. -/
theorem subdivisionArcPoint_eq_getElem {E : Type*} [Zero E] (F : E → E → E) (j : ℕ)
    (P₀ P₁ P₂ : E) {m : ℕ} (hm : m < (subdivideIter F j [P₀, P₁, P₂]).length) :
    subdivisionArcPoint F j P₀ P₁ P₂ m = (subdivideIter F j [P₀, P₁, P₂])[m] :=
  list_getD_eq_getElem _ hm

/-- Out-of-bounds witness for the literal pseudocode loop in Section 7 (`j^* ≥ 3`, arc indices
`2^{j^*} i₀, ..., 2^{j^*} (i₀ + 2)`):
1. At `h = 1` (`1 ≤ 2^{j^*-1} - 1`), `m = 2^{j^*} i₀ + 2 < 2^{j^*} i₀ + 3`, so `m - 3` underflows
   below the arc start `2^{j^*} i₀`.
2. At `h = 2^{j^*-1} - 1`, the final subchord endpoint `2^{j^*} i₀ + 2 * (4 * h - 1) + 2` strictly
   exceeds the arc end `2^{j^*} (i₀ + 2)` and `(subdivideIter F j^* [P₀, P₁, P₂]).length` at
   `i₀ = 0`. -/
theorem algEnergy_literal_oob_witness {E : Type*} (F : E → E → E) (P₀ P₁ P₂ : E)
    {jStar : ℕ} (hj : 3 ≤ jStar) (i₀ : ℕ) :
    let hFirst := 1
    let hLast := 2 ^ (jStar - 1) - 1
    (1 ≤ hLast ∧ 2 ^ jStar * i₀ + 2 * hFirst < 2 ^ jStar * i₀ + 3) ∧
      (2 ^ jStar * (i₀ + 2) < 2 ^ jStar * i₀ + 2 * (4 * hLast - 1) + 2) ∧
      ((subdivideIter F jStar [P₀, P₁, P₂]).length ≤ 2 * (4 * hLast - 1) + 2) := by
  intro hFirst hLast
  obtain ⟨hp0, hp1, _⟩ := pow_two_pred_rel (by omega : 1 ≤ jStar)
  have hge4 : 4 ≤ 2 ^ (jStar - 1) :=
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (jStar - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hi0 : 2 ^ jStar * i₀ = 2 * (2 ^ (jStar - 1) * i₀) := by rw [hp0]; ring
  have hi2 : 2 ^ jStar * (i₀ + 2) = 2 * (2 ^ (jStar - 1) * i₀) + 4 * 2 ^ (jStar - 1) := by
    rw [hp0]; ring
  rw [subdivideIter_three_length]; dsimp only [hFirst, hLast]; rw [hi2, hi0, hp1]; omega

end SubdivisionPolymorphic

section SubdivisionEnergies

private lemma arcChordIdx_lt {E : Type*} (F : E → E → E) (P₀ P₁ P₂ : E) {j r s : ℕ}
    (hr : r < 2 ^ j) (hs : s ≤ 2) :
    2 * r + s < (subdivideIter F j [P₀, P₁, P₂]).length := by
  rw [subdivideIter_three_length, show 2 ^ (j + 1) = 2 * 2 ^ j by ring]; omega

/-- Bound guaranteeing `2 * r + s < (subdivideIter F j [P₀, P₁, P₂]).length` when `1 ≤ j`,
`r < 2 ^ (j - 1)`, and `s ≤ 2`. -/
theorem subdivisionMidChord_lt {E : Type*} (F : E → E → E) (P₀ P₁ P₂ : E) {j r s : ℕ}
    (hj : 1 ≤ j) (hr : r < 2 ^ (j - 1)) (hs : s ≤ 2) :
    2 * r + s < (subdivideIter F j [P₀, P₁, P₂]).length := by
  obtain ⟨hp0, _, _⟩ := pow_two_pred_rel hj
  exact arcChordIdx_lt F P₀ P₁ P₂ (by omega) hs

/-- Bound guaranteeing `8 * r + k < (subdivideIter F (j + 2) [P₀, P₁, P₂]).length` when `1 ≤ j`,
`r < 2 ^ (j - 1)`, and `1 ≤ k ≤ 7`. -/
theorem subdivisionStencilOffset_lt {E : Type*} (F : E → E → E) (P₀ P₁ P₂ : E) {j r k : ℕ}
    (hj : 1 ≤ j) (hr : r < 2 ^ (j - 1)) (hk1 : 1 ≤ k) (hk7 : k ≤ 7) :
    8 * r + k < (subdivideIter F (j + 2) [P₀, P₁, P₂]).length := by
  have h := subdivisionStencil_arc_lt F P₀ P₁ P₂ hj hr (s := k - 1) (by omega); omega

/-- Level-`j` stretching energy quadrature `S_j = ∑_{r=0}^{2^j - 1} ‖P^j_{2r+2} - P^j_{2r}‖` for
a three-point control arc `[P₀, P₁, P₂]`. -/
noncomputable def subdivisionStretchEnergy (F : EuclideanSpace ℝ (Fin 2) →
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (j : ℕ)
    (P₀ P₁ P₂ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ r ∈ Finset.range (2 ^ j),
    ‖subdivisionArcPoint F j P₀ P₁ P₂ (2 * r + 2) - subdivisionArcPoint F j P₀ P₁ P₂ (2 * r)‖

/-- Definitional unfolding of `subdivisionStretchEnergy`. -/
theorem subdivisionStretchEnergy_def (F : EuclideanSpace ℝ (Fin 2) →
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (j : ℕ)
    (P₀ P₁ P₂ : EuclideanSpace ℝ (Fin 2)) :
    subdivisionStretchEnergy F j P₀ P₁ P₂ =
      ∑ r ∈ Finset.range (2 ^ j),
        ‖subdivisionArcPoint F j P₀ P₁ P₂ (2 * r + 2) -
          subdivisionArcPoint F j P₀ P₁ P₂ (2 * r)‖ := by rfl

/-- Level-`j` bending energy midpoint quadrature `\widetilde{E}_j` on `[P₀, P₁, P₂]`, estimating
`κ(P^j_{2r+1})` via 7-point `ConicCurv` on `P^{j+2}_{8r+1..8r+7}`. -/
noncomputable def subdivisionBendingEnergy (F : EuclideanSpace ℝ (Fin 2) →
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (j : ℕ)
    (P₀ P₁ P₂ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ r ∈ Finset.range (2 ^ (j - 1)),
    conicCurv
      (subdivisionArcPoint F (j + 2) P₀ P₁ P₂ (8 * r + 1))
      (subdivisionArcPoint F (j + 2) P₀ P₁ P₂ (8 * r + 2))
      (subdivisionArcPoint F (j + 2) P₀ P₁ P₂ (8 * r + 3))
      (subdivisionArcPoint F (j + 2) P₀ P₁ P₂ (8 * r + 4))
      (subdivisionArcPoint F (j + 2) P₀ P₁ P₂ (8 * r + 5))
      (subdivisionArcPoint F (j + 2) P₀ P₁ P₂ (8 * r + 6))
      (subdivisionArcPoint F (j + 2) P₀ P₁ P₂ (8 * r + 7)) ^ 2 *
    ‖subdivisionArcPoint F j P₀ P₁ P₂ (2 * r + 2) - subdivisionArcPoint F j P₀ P₁ P₂ (2 * r)‖

/-- Combined elastica energy quadrature `\widetilde{E}_j + lam * S_j` on `[P₀, P₁, P₂]`. -/
noncomputable def subdivisionElasticaEnergy (F : EuclideanSpace ℝ (Fin 2) →
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (lam : ℝ) (j : ℕ)
    (P₀ P₁ P₂ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  subdivisionBendingEnergy F j P₀ P₁ P₂ + lam * subdivisionStretchEnergy F j P₀ P₁ P₂

/-- Definitional unfolding of `subdivisionElasticaEnergy`. -/
theorem subdivisionElasticaEnergy_def (F : EuclideanSpace ℝ (Fin 2) →
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (lam : ℝ) (j : ℕ)
    (P₀ P₁ P₂ : EuclideanSpace ℝ (Fin 2)) :
    subdivisionElasticaEnergy F lam j P₀ P₁ P₂ =
      subdivisionBendingEnergy F j P₀ P₁ P₂ + lam * subdivisionStretchEnergy F j P₀ P₁ P₂ := by rfl

/-- Exact bounds-checked `Fin` sum representation of `subdivisionBendingEnergy` for `1 ≤ j`,
showing that every stencil vertex and chord endpoint is strictly in bounds. -/
theorem subdivisionBendingEnergy_eq_sum_fin (F : EuclideanSpace ℝ (Fin 2) →
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) {j : ℕ} (hj : 1 ≤ j)
    (P₀ P₁ P₂ : EuclideanSpace ℝ (Fin 2)) :
    subdivisionBendingEnergy F j P₀ P₁ P₂ =
      ∑ r : Fin (2 ^ (j - 1)),
        let pts2 := subdivideIter F (j + 2) [P₀, P₁, P₂]
        let pts0 := subdivideIter F j [P₀, P₁, P₂]
        conicCurv
          (pts2[8 * r.val + 1]'(
            subdivisionStencilOffset_lt F P₀ P₁ P₂ hj r.2 (by omega) (by omega)))
          (pts2[8 * r.val + 2]'(
            subdivisionStencilOffset_lt F P₀ P₁ P₂ hj r.2 (by omega) (by omega)))
          (pts2[8 * r.val + 3]'(
            subdivisionStencilOffset_lt F P₀ P₁ P₂ hj r.2 (by omega) (by omega)))
          (pts2[8 * r.val + 4]'(
            subdivisionStencilOffset_lt F P₀ P₁ P₂ hj r.2 (by omega) (by omega)))
          (pts2[8 * r.val + 5]'(
            subdivisionStencilOffset_lt F P₀ P₁ P₂ hj r.2 (by omega) (by omega)))
          (pts2[8 * r.val + 6]'(
            subdivisionStencilOffset_lt F P₀ P₁ P₂ hj r.2 (by omega) (by omega)))
          (pts2[8 * r.val + 7]'(
            subdivisionStencilOffset_lt F P₀ P₁ P₂ hj r.2 (by omega) (by omega))) ^ 2 *
        ‖pts0[2 * r.val + 2]'(subdivisionMidChord_lt F P₀ P₁ P₂ hj r.2 (by omega)) -
          pts0[2 * r.val]'(by
            have h := subdivisionMidChord_lt F P₀ P₁ P₂ hj r.2 (s := 0) (by omega); omega)‖ := by
  rw [subdivisionBendingEnergy, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hc2 := subdivisionMidChord_lt F P₀ P₁ P₂ hj r.2 (s := 2) (by omega)
  have hc0 : 2 * r.val < (subdivideIter F j [P₀, P₁, P₂]).length := by omega
  dsimp only
  rw [subdivisionArcPoint_eq_getElem _ _ _ _ _
      (subdivisionStencilOffset_lt F P₀ P₁ P₂ hj r.2 (k := 1) (by omega) (by omega)),
    subdivisionArcPoint_eq_getElem _ _ _ _ _
      (subdivisionStencilOffset_lt F P₀ P₁ P₂ hj r.2 (k := 2) (by omega) (by omega)),
    subdivisionArcPoint_eq_getElem _ _ _ _ _
      (subdivisionStencilOffset_lt F P₀ P₁ P₂ hj r.2 (k := 3) (by omega) (by omega)),
    subdivisionArcPoint_eq_getElem _ _ _ _ _
      (subdivisionStencilOffset_lt F P₀ P₁ P₂ hj r.2 (k := 4) (by omega) (by omega)),
    subdivisionArcPoint_eq_getElem _ _ _ _ _
      (subdivisionStencilOffset_lt F P₀ P₁ P₂ hj r.2 (k := 5) (by omega) (by omega)),
    subdivisionArcPoint_eq_getElem _ _ _ _ _
      (subdivisionStencilOffset_lt F P₀ P₁ P₂ hj r.2 (k := 6) (by omega) (by omega)),
    subdivisionArcPoint_eq_getElem _ _ _ _ _
      (subdivisionStencilOffset_lt F P₀ P₁ P₂ hj r.2 (k := 7) (by omega) (by omega)),
    subdivisionArcPoint_eq_getElem _ _ _ _ _ hc2,
    subdivisionArcPoint_eq_getElem _ _ _ _ _ hc0]

/-- Nonnegativity of `subdivisionStretchEnergy`. -/
theorem subdivisionStretchEnergy_nonneg (F : EuclideanSpace ℝ (Fin 2) →
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (j : ℕ)
    (P₀ P₁ P₂ : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ subdivisionStretchEnergy F j P₀ P₁ P₂ :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- Nonnegativity of `subdivisionBendingEnergy`. -/
theorem subdivisionBendingEnergy_nonneg (F : EuclideanSpace ℝ (Fin 2) →
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (j : ℕ)
    (P₀ P₁ P₂ : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ subdivisionBendingEnergy F j P₀ P₁ P₂ :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (norm_nonneg _)

/-- Nonnegativity of `subdivisionElasticaEnergy` for nonnegative tension parameter `0 ≤ lam`. -/
theorem subdivisionElasticaEnergy_nonneg (F : EuclideanSpace ℝ (Fin 2) →
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) {lam : ℝ} (hlam : 0 ≤ lam) (j : ℕ)
    (P₀ P₁ P₂ : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ subdivisionElasticaEnergy F lam j P₀ P₁ P₂ :=
  add_nonneg (subdivisionBendingEnergy_nonneg F j P₀ P₁ P₂)
    (mul_nonneg hlam (subdivisionStretchEnergy_nonneg F j P₀ P₁ P₂))

private noncomputable def polygonEdgeSum {E : Type*} [NormedAddCommGroup E] : List E → ℝ
  | [] => 0
  | [_] => 0
  | p :: q :: rest => ‖q - p‖ + polygonEdgeSum (q :: rest)

private lemma subdivideStep_cons_head {E : Type*} (F : E → E → E) (q : E) (rest : List E) :
    ∃ tail, subdivideStep F (q :: rest) = q :: tail := by
  cases rest with
  | nil => exact ⟨[], rfl⟩
  | cons r rest' => exact ⟨F q r :: subdivideStep F (r :: rest'), rfl⟩

private lemma polygonEdgeSum_le_subdivideStep {E : Type*} [NormedAddCommGroup E] (F : E → E → E)
    (pts : List E) : polygonEdgeSum pts ≤ polygonEdgeSum (subdivideStep F pts) := by
  induction pts with
  | nil => rfl
  | cons p rest ih =>
    cases rest with
    | nil => rfl
    | cons q rest' =>
      obtain ⟨tail, htail⟩ := subdivideStep_cons_head F q rest'
      have htri : ‖q - p‖ ≤ ‖F p q - p‖ + ‖q - F p q‖ :=
        calc ‖q - p‖ = ‖(F p q - p) + (q - F p q)‖ := by congr 1; abel
          _ ≤ ‖F p q - p‖ + ‖q - F p q‖ := norm_add_le _ _
      have ih' : polygonEdgeSum (q :: rest') ≤ polygonEdgeSum (q :: tail) := by rwa [← htail]
      simp only [subdivideStep_cons_cons, htail, polygonEdgeSum]; linarith

private lemma polygonEdgeSum_eq_sum_getD {E : Type*} [NormedAddCommGroup E] (pts : List E) :
    polygonEdgeSum pts =
      ∑ r ∈ Finset.range (pts.length - 1), ‖pts.getD (r + 1) 0 - pts.getD r 0‖ := by
  induction pts with
  | nil => simp [polygonEdgeSum]
  | cons p rest ih =>
    cases rest with
    | nil => simp [polygonEdgeSum]
    | cons q rest' =>
      rw [show (p :: q :: rest').length - 1 = ((q :: rest').length - 1) + 1 by simp,
        Finset.sum_range_succ']
      simp only [polygonEdgeSum, ih, List.getD_cons_zero, List.getD_cons_succ]; ring

private lemma subdivisionStretchEnergy_succ_eq_polygonEdgeSum
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (j : ℕ) (P₀ P₁ P₂ : EuclideanSpace ℝ (Fin 2)) :
    subdivisionStretchEnergy F (j + 1) P₀ P₁ P₂ =
      polygonEdgeSum (subdivideIter F j [P₀, P₁, P₂]) := by
  let pts := subdivideIter F j [P₀, P₁, P₂]
  have hpts_len : pts.length = 2 ^ (j + 1) + 1 := subdivideIter_three_length F j P₀ P₁ P₂
  rw [polygonEdgeSum_eq_sum_getD, show pts.length - 1 = 2 ^ (j + 1) by omega,
    subdivisionStretchEnergy_def]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Finset.mem_range] at hr
  have hr1 : r + 1 < pts.length := by omega
  have hr0 : r < pts.length := by omega
  have h2r0 : 2 * r < (subdivideIter F (j + 1) [P₀, P₁, P₂]).length := by
    rw [subdivideIter_succ]; exact subdivideStep_even_lt F hr0
  have h2r2 : 2 * r + 2 < (subdivideIter F (j + 1) [P₀, P₁, P₂]).length := by
    rw [subdivideIter_succ, show 2 * r + 2 = 2 * (r + 1) by omega]
    exact subdivideStep_even_lt F hr1
  rw [subdivisionArcPoint_eq_getElem _ _ _ _ _ h2r2,
    subdivisionArcPoint_eq_getElem _ _ _ _ _ h2r0,
    list_getD_eq_getElem pts hr1, list_getD_eq_getElem pts hr0]
  have he1 : (subdivideIter F (j + 1) [P₀, P₁, P₂])[2 * r + 2]'h2r2 = pts[r + 1]'hr1 := by
    simpa [subdivideIter_succ, Nat.mul_succ, pts] using subdivideStep_even F hr1
  have he0 : (subdivideIter F (j + 1) [P₀, P₁, P₂])[2 * r]'h2r0 = pts[r]'hr0 := by
    simpa [subdivideIter_succ, pts] using subdivideStep_even F hr0
  rw [he1, he0]

/-- Level-`0` and level-`1` evaluations of `subdivisionStretchEnergy`. -/
theorem subdivisionStretchEnergy_zero_one (F : EuclideanSpace ℝ (Fin 2) →
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (P₀ P₁ P₂ : EuclideanSpace ℝ (Fin 2)) :
    subdivisionStretchEnergy F 0 P₀ P₁ P₂ = ‖P₂ - P₀‖ ∧
      subdivisionStretchEnergy F 1 P₀ P₁ P₂ = ‖P₁ - P₀‖ + ‖P₂ - P₁‖ := by
  refine ⟨by simp [subdivisionStretchEnergy_def, subdivisionArcPoint], ?_⟩
  rw [subdivisionStretchEnergy_succ_eq_polygonEdgeSum F 0 P₀ P₁ P₂]; simp [polygonEdgeSum]

/-- Monotonicity of `subdivisionStretchEnergy` under subdivision refinement:
`S_j ≤ S_{j+1}` for every binary interpolatory rule `F` and `j : ℕ`. -/
theorem subdivisionStretchEnergy_mono (F : EuclideanSpace ℝ (Fin 2) →
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (j : ℕ)
    (P₀ P₁ P₂ : EuclideanSpace ℝ (Fin 2)) :
    subdivisionStretchEnergy F j P₀ P₁ P₂ ≤ subdivisionStretchEnergy F (j + 1) P₀ P₁ P₂ := by
  cases j with
  | zero =>
    obtain ⟨h0, h1⟩ := subdivisionStretchEnergy_zero_one F P₀ P₁ P₂
    rw [h0, h1]
    calc ‖P₂ - P₀‖ = ‖(P₁ - P₀) + (P₂ - P₁)‖ := by congr 1; abel
      _ ≤ ‖P₁ - P₀‖ + ‖P₂ - P₁‖ := norm_add_le _ _
  | succ k =>
    rw [subdivisionStretchEnergy_succ_eq_polygonEdgeSum,
      subdivisionStretchEnergy_succ_eq_polygonEdgeSum, subdivideIter_succ]
    exact polygonEdgeSum_le_subdivideStep F _

/-- Chord-triangle-inequality lower bound: for every `1 ≤ j` and binary interpolatory rule `F`,
`‖P₀ - P₁‖ + ‖P₁ - P₂‖ ≤ subdivisionStretchEnergy F j P₀ P₁ P₂`. -/
theorem controlPolygon_le_subdivisionStretchEnergy (F : EuclideanSpace ℝ (Fin 2) →
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) {j : ℕ} (hj : 1 ≤ j)
    (P₀ P₁ P₂ : EuclideanSpace ℝ (Fin 2)) :
    ‖P₀ - P₁‖ + ‖P₁ - P₂‖ ≤ subdivisionStretchEnergy F j P₀ P₁ P₂ := by
  have hmono : Monotone fun k ↦ subdivisionStretchEnergy F k P₀ P₁ P₂ :=
    monotone_nat_of_le_succ fun k ↦ subdivisionStretchEnergy_mono F k P₀ P₁ P₂
  rw [norm_sub_rev P₀ P₁, norm_sub_rev P₁ P₂, ← (subdivisionStretchEnergy_zero_one F P₀ P₁ P₂).2]
  exact hmono hj

/-- Linear midpoint binary subdivision rule `(p, q) ↦ (1 / 2) • (p + q)`. -/
noncomputable def midpointSubdivision (p q : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (1 / 2 : ℝ) • (p + q)

/-- Definitional unfolding of `midpointSubdivision`. -/
theorem midpointSubdivision_def (p q : EuclideanSpace ℝ (Fin 2)) :
    midpointSubdivision p q = (1 / 2 : ℝ) • (p + q) := by rfl

/-- Direct `SE(2)` equivariance of `midpointSubdivision`. -/
theorem midpointSubdivision_planarRot (φ : ℝ) (v p q : EuclideanSpace ℝ (Fin 2)) :
    let g := fun x ↦ EuclideanGeometry.planarRot φ x + v
    midpointSubdivision (g p) (g q) = g (midpointSubdivision p q) := by
  intro g; simp only [midpointSubdivision_def, g, map_smul, map_add]; module

private lemma polygonEdgeSum_subdivideStep_midpoint (pts : List (EuclideanSpace ℝ (Fin 2))) :
    polygonEdgeSum (subdivideStep midpointSubdivision pts) = polygonEdgeSum pts := by
  induction pts with
  | nil => rfl
  | cons p rest ih =>
    cases rest with
    | nil => rfl
    | cons q rest' =>
      obtain ⟨tail, htail⟩ := subdivideStep_cons_head midpointSubdivision q rest'
      have hmid : ‖midpointSubdivision p q - p‖ + ‖q - midpointSubdivision p q‖ = ‖q - p‖ := by
        rw [show midpointSubdivision p q - p = (1 / 2 : ℝ) • (q - p) by
            rw [midpointSubdivision_def]; module,
          show q - midpointSubdivision p q = (1 / 2 : ℝ) • (q - p) by
            rw [midpointSubdivision_def]; module, norm_smul]
        norm_num; ring
      have ih' : polygonEdgeSum (q :: tail) = polygonEdgeSum (q :: rest') := by rwa [← htail]
      simp only [subdivideStep_cons_cons, htail, polygonEdgeSum, ih']; linarith

/-- Under linear midpoint subdivision, `subdivisionStretchEnergy` equals the exact control-polygon
length `‖P₀ - P₁‖ + ‖P₁ - P₂‖` at every level `1 ≤ j` (and `‖P₂ - P₀‖ ≤ S_j` by the triangle
inequality). -/
theorem subdivisionStretchEnergy_midpointSubdivision {j : ℕ} (hj : 1 ≤ j)
    (P₀ P₁ P₂ : EuclideanSpace ℝ (Fin 2)) :
    subdivisionStretchEnergy midpointSubdivision j P₀ P₁ P₂ = ‖P₀ - P₁‖ + ‖P₁ - P₂‖ ∧
      ‖P₂ - P₀‖ ≤ subdivisionStretchEnergy midpointSubdivision j P₀ P₁ P₂ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have hiter : ∀ m : ℕ, polygonEdgeSum (subdivideIter midpointSubdivision m [P₀, P₁, P₂]) =
      polygonEdgeSum [P₀, P₁, P₂] := fun m ↦ by
    induction m with
    | zero => rfl
    | succ m ih => rw [subdivideIter_succ, polygonEdgeSum_subdivideStep_midpoint, ih]
  have heq : subdivisionStretchEnergy midpointSubdivision (k + 1) P₀ P₁ P₂ =
      ‖P₀ - P₁‖ + ‖P₁ - P₂‖ := by
    rw [subdivisionStretchEnergy_succ_eq_polygonEdgeSum, hiter k]
    simp [polygonEdgeSum, norm_sub_rev P₀ P₁, norm_sub_rev P₁ P₂]
  refine ⟨heq, ?_⟩
  rw [heq, norm_sub_rev P₀ P₁, norm_sub_rev P₁ P₂]
  calc ‖P₂ - P₀‖ = ‖(P₁ - P₀) + (P₂ - P₁)‖ := by congr 1; abel
    _ ≤ ‖P₁ - P₀‖ + ‖P₂ - P₁‖ := norm_add_le _ _

/-- Four-subchord length sum `δ_r = ∑_{s=0}^3 ‖P^{j+2}_{8r+2s+2} - P^{j+2}_{8r+2s}‖` at level
`j + 2` corresponding to the subchord accumulator in `alg:AlgEnergy` line 2006. -/
noncomputable def algEnergyDelta (F : EuclideanSpace ℝ (Fin 2) →
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (j : ℕ)
    (P₀ P₁ P₂ : EuclideanSpace ℝ (Fin 2)) (r : ℕ) : ℝ :=
  ∑ s ∈ Finset.range 4,
    ‖subdivisionArcPoint F (j + 2) P₀ P₁ P₂ (8 * r + 2 * s + 2) -
      subdivisionArcPoint F (j + 2) P₀ P₁ P₂ (8 * r + 2 * s)‖

/-- Definitional unfolding of `algEnergyDelta`. -/
theorem algEnergyDelta_def (F : EuclideanSpace ℝ (Fin 2) →
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (j : ℕ)
    (P₀ P₁ P₂ : EuclideanSpace ℝ (Fin 2)) (r : ℕ) :
    algEnergyDelta F j P₀ P₁ P₂ r =
      ∑ s ∈ Finset.range 4,
        ‖subdivisionArcPoint F (j + 2) P₀ P₁ P₂ (8 * r + 2 * s + 2) -
          subdivisionArcPoint F (j + 2) P₀ P₁ P₂ (8 * r + 2 * s)‖ := by rfl

/-- Telescoping chord-triangle-inequality bound: for every subdivision rule `F` and `r < 2 ^ j`,
the level-`j` chord length `‖P^j_{2r+2} - P^j_{2r}‖` is bounded above by the four-subchord sum
`algEnergyDelta F j P₀ P₁ P₂ r` at level `j + 2`. -/
theorem coarseChord_le_algEnergyDelta (F : EuclideanSpace ℝ (Fin 2) →
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (j : ℕ)
    (P₀ P₁ P₂ : EuclideanSpace ℝ (Fin 2)) {r : ℕ} (hr : r < 2 ^ j) :
    ‖subdivisionArcPoint F j P₀ P₁ P₂ (2 * r + 2) -
        subdivisionArcPoint F j P₀ P₁ P₂ (2 * r)‖ ≤
      algEnergyDelta F j P₀ P₁ P₂ r := by
  have hm2 := arcChordIdx_lt F P₀ P₁ P₂ hr (s := 2) (by omega)
  have hm0 : 2 * r < (subdivideIter F j [P₀, P₁, P₂]).length := by omega
  have hr2 : 4 * r + 3 < 2 ^ (j + 2) := by
    have : 2 ^ (j + 2) = 4 * 2 ^ j := by ring
    omega
  have hf8 : 8 * r + 8 < (subdivideIter F (j + 2) [P₀, P₁, P₂]).length := by
    have h := arcChordIdx_lt F P₀ P₁ P₂ (j := j + 2) (r := 4 * r + 3) (s := 2) hr2 (by omega)
    omega
  have hf0 : 8 * r < (subdivideIter F (j + 2) [P₀, P₁, P₂]).length := by omega
  have heq0 : subdivisionArcPoint F j P₀ P₁ P₂ (2 * r) =
      subdivisionArcPoint F (j + 2) P₀ P₁ P₂ (8 * r) := by
    rw [subdivisionArcPoint_eq_getElem _ _ _ _ _ hm0,
      subdivisionArcPoint_eq_getElem _ _ _ _ _ hf0, ← subdivideIter_four_mul F hm0]
    congr 1; omega
  have heq2 : subdivisionArcPoint F j P₀ P₁ P₂ (2 * r + 2) =
      subdivisionArcPoint F (j + 2) P₀ P₁ P₂ (8 * r + 8) := by
    rw [subdivisionArcPoint_eq_getElem _ _ _ _ _ hm2,
      subdivisionArcPoint_eq_getElem _ _ _ _ _ hf8, ← subdivideIter_four_mul F hm2]
    congr 1; omega
  rw [heq0, heq2, algEnergyDelta_def]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  let a := fun k : ℕ ↦ subdivisionArcPoint F (j + 2) P₀ P₁ P₂ k
  change ‖a (8 * r + 8) - a (8 * r)‖ ≤
    ‖a (8 * r + 2 * 0 + 2) - a (8 * r + 2 * 0)‖ +
    ‖a (8 * r + 2 * 1 + 2) - a (8 * r + 2 * 1)‖ +
    ‖a (8 * r + 2 * 2 + 2) - a (8 * r + 2 * 2)‖ +
    ‖a (8 * r + 2 * 3 + 2) - a (8 * r + 2 * 3)‖
  rw [show 8 * r + 2 * 0 = 8 * r by omega, show 8 * r + 2 * 0 + 2 = 8 * r + 2 by omega,
    show 8 * r + 2 * 1 = 8 * r + 2 by omega, show 8 * r + 2 * 1 + 2 = 8 * r + 4 by omega,
    show 8 * r + 2 * 2 = 8 * r + 4 by omega, show 8 * r + 2 * 2 + 2 = 8 * r + 6 by omega,
    show 8 * r + 2 * 3 = 8 * r + 6 by omega, show 8 * r + 2 * 3 + 2 = 8 * r + 8 by omega,
    show a (8 * r + 8) - a (8 * r) =
      ((a (8 * r + 2) - a (8 * r)) + (a (8 * r + 4) - a (8 * r + 2))) +
        ((a (8 * r + 6) - a (8 * r + 4)) + (a (8 * r + 8) - a (8 * r + 6))) by abel]
  linarith [norm_add_le ((a (8 * r + 2) - a (8 * r)) + (a (8 * r + 4) - a (8 * r + 2)))
      ((a (8 * r + 6) - a (8 * r + 4)) + (a (8 * r + 8) - a (8 * r + 6))),
    norm_add_le (a (8 * r + 2) - a (8 * r)) (a (8 * r + 4) - a (8 * r + 2)),
    norm_add_le (a (8 * r + 6) - a (8 * r + 4)) (a (8 * r + 8) - a (8 * r + 6))]

private lemma midpoint_step_two_edges (pts : List (EuclideanSpace ℝ (Fin 2))) {m : ℕ}
    (hm : m + 1 < pts.length) :
    let pts' := subdivideStep midpointSubdivision pts
    ‖pts'[2 * m + 1]'(subdivideStep_odd_lt _ hm) -
        pts'[2 * m]'(subdivideStep_even_lt _ (by omega))‖ +
      ‖pts'[2 * m + 2]'(
          by simpa [Nat.mul_succ] using subdivideStep_even_lt midpointSubdivision hm) -
        pts'[2 * m + 1]'(subdivideStep_odd_lt _ hm)‖ =
      ‖pts[m + 1] - pts[m]‖ := by
  intro pts'
  have he0 := subdivideStep_even midpointSubdivision (pts := pts) (k := m) (by omega)
  have ho := subdivideStep_odd midpointSubdivision hm
  have he2 : pts'[2 * m + 2]'(by
      simpa [Nat.mul_succ] using subdivideStep_even_lt midpointSubdivision hm) = pts[m + 1] := by
    simpa [pts', Nat.mul_succ] using subdivideStep_even midpointSubdivision hm
  rw [he0, ho, he2,
    show midpointSubdivision pts[m] pts[m + 1] - pts[m] = (1 / 2 : ℝ) • (pts[m + 1] - pts[m]) by
      rw [midpointSubdivision_def]; module,
    show pts[m + 1] - midpointSubdivision pts[m] pts[m + 1] = (1 / 2 : ℝ) • (pts[m + 1] - pts[m]) by
      rw [midpointSubdivision_def]; module, norm_smul]
  norm_num; ring

/-- Exact telescoping equality for linear midpoint subdivision: for `1 ≤ j` and `r < 2 ^ j`,
the four-subchord sum `algEnergyDelta midpointSubdivision j P₀ P₁ P₂ r` equals the level-`j`
chord length `‖P^j_{2r+2} - P^j_{2r}‖`. -/
theorem algEnergyDelta_midpointSubdivision {j : ℕ} (hj : 1 ≤ j)
    (P₀ P₁ P₂ : EuclideanSpace ℝ (Fin 2)) {r : ℕ} (hr : r < 2 ^ j) :
    algEnergyDelta midpointSubdivision j P₀ P₁ P₂ r =
      ‖subdivisionArcPoint midpointSubdivision j P₀ P₁ P₂ (2 * r + 2) -
        subdivisionArcPoint midpointSubdivision j P₀ P₁ P₂ (2 * r)‖ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  let pts0 := subdivideIter midpointSubdivision k [P₀, P₁, P₂]
  let pts1 := subdivideStep midpointSubdivision pts0
  let pts2 := subdivideStep midpointSubdivision pts1
  let pts3 := subdivideStep midpointSubdivision pts2
  have hlen0 : pts0.length = 2 ^ (k + 1) + 1 := subdivideIter_three_length _ k P₀ P₁ P₂
  have hlen1 : pts1.length = 2 * 2 ^ (k + 1) + 1 := by
    change (subdivideIter midpointSubdivision (k + 1) [P₀, P₁, P₂]).length = _
    rw [subdivideIter_three_length]; ring
  have hlen2 : pts2.length = 4 * 2 ^ (k + 1) + 1 := by
    change (subdivideIter midpointSubdivision (k + 2) [P₀, P₁, P₂]).length = _
    rw [subdivideIter_three_length]; ring
  have hlen3 : pts3.length = 8 * 2 ^ (k + 1) + 1 := by
    change (subdivideIter midpointSubdivision (k + 3) [P₀, P₁, P₂]).length = _
    rw [subdivideIter_three_length]; ring
  have heven3 : ∀ (s : ℕ) (hs : s ≤ 4),
      subdivisionArcPoint midpointSubdivision ((k + 1) + 2) P₀ P₁ P₂ (8 * r + 2 * s) =
        pts2[4 * r + s]'(by omega) := fun s hs ↦ by
    have hs2 : 4 * r + s < pts2.length := by omega
    have hs3 : 8 * r + 2 * s < pts3.length := by omega
    change pts3.getD (8 * r + 2 * s) 0 = _
    rw [list_getD_eq_getElem pts3 hs3]
    simpa [show 2 * (4 * r + s) = 8 * r + 2 * s by omega] using
      subdivideStep_even midpointSubdivision hs2
  rw [algEnergyDelta_def]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  let a := fun m : ℕ ↦ subdivisionArcPoint midpointSubdivision ((k + 1) + 2) P₀ P₁ P₂ m
  change ‖a (8 * r + 2 * 0 + 2) - a (8 * r + 2 * 0)‖ +
      ‖a (8 * r + 2 * 1 + 2) - a (8 * r + 2 * 1)‖ +
      ‖a (8 * r + 2 * 2 + 2) - a (8 * r + 2 * 2)‖ +
      ‖a (8 * r + 2 * 3 + 2) - a (8 * r + 2 * 3)‖ =
    ‖pts1.getD (2 * r + 2) 0 - pts1.getD (2 * r) 0‖
  rw [show 8 * r + 2 * 0 + 2 = 8 * r + 2 * 1 by omega,
    show 8 * r + 2 * 1 + 2 = 8 * r + 2 * 2 by omega,
    show 8 * r + 2 * 2 + 2 = 8 * r + 2 * 3 by omega,
    show 8 * r + 2 * 3 + 2 = 8 * r + 2 * 4 by omega]
  dsimp only [a]
  have h2r2 : 2 * r + 2 < pts1.length := by omega
  have h2r0 : 2 * r < pts1.length := by omega
  rw [heven3 0 (by omega), heven3 1 (by omega), heven3 2 (by omega), heven3 3 (by omega),
    heven3 4 (by omega), list_getD_eq_getElem pts1 h2r2, list_getD_eq_getElem pts1 h2r0]
  have hm_left := midpoint_step_two_edges pts1 (m := 2 * r) (by omega)
  have hm_right := midpoint_step_two_edges pts1 (m := 2 * r + 1) (by omega)
  have hm_top := midpoint_step_two_edges pts0 (m := r) (by omega)
  have he1_0 := subdivideStep_even midpointSubdivision (pts := pts0) (k := r) (by omega)
  have he1_2 : pts1[2 * r + 2]'h2r2 = pts0[r + 1]'(by omega) := by
    simpa [pts1, Nat.mul_succ] using
      subdivideStep_even midpointSubdivision (pts := pts0) (k := r + 1) (by omega)
  dsimp only at hm_left hm_right hm_top
  simp only [show 2 * (2 * r) = 4 * r by omega, show 2 * (2 * r + 1) = 4 * r + 2 by omega,
    show 4 * r + 2 + 1 = 4 * r + 3 by omega, show 4 * r + 2 + 2 = 4 * r + 4 by omega,
    show 2 * r + 1 + 1 = 2 * r + 2 by omega, Nat.add_zero] at hm_left hm_right ⊢
  rw [he1_0, he1_2]; linarith

private lemma subdivisionArcPoint_map_planarRot
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (φ : ℝ) (v : EuclideanSpace ℝ (Fin 2))
    (hF : ∀ p q,
      F (EuclideanGeometry.planarRot φ p + v) (EuclideanGeometry.planarRot φ q + v) =
        EuclideanGeometry.planarRot φ (F p q) + v)
    (j : ℕ) (P₀ P₁ P₂ : EuclideanSpace ℝ (Fin 2)) {m : ℕ}
    (hm : m < (subdivideIter F j [P₀, P₁, P₂]).length) :
    let g := fun x ↦ EuclideanGeometry.planarRot φ x + v
    subdivisionArcPoint F j (g P₀) (g P₁) (g P₂) m =
      g (subdivisionArcPoint F j P₀ P₁ P₂ m) := by
  intro g
  have hmap : subdivideIter F j [g P₀, g P₁, g P₂] =
      (subdivideIter F j [P₀, P₁, P₂]).map g :=
    subdivideIter_map F F g hF j [P₀, P₁, P₂]
  have hm' : m < (subdivideIter F j [g P₀, g P₁, g P₂]).length := by
    rw [hmap, List.length_map]; exact hm
  rw [subdivisionArcPoint_eq_getElem _ _ _ _ _ hm',
    subdivisionArcPoint_eq_getElem _ _ _ _ _ hm]
  simp [hmap]

/-- Direct `SE(2)` invariance of `subdivisionStretchEnergy` for any rigid-motion-equivariant
binary subdivision rule `F`. -/
theorem subdivisionStretchEnergy_planarRot
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (φ : ℝ) (v : EuclideanSpace ℝ (Fin 2))
    (hF : ∀ p q,
      F (EuclideanGeometry.planarRot φ p + v) (EuclideanGeometry.planarRot φ q + v) =
        EuclideanGeometry.planarRot φ (F p q) + v)
    (j : ℕ) (P₀ P₁ P₂ : EuclideanSpace ℝ (Fin 2)) :
    let g := fun x ↦ EuclideanGeometry.planarRot φ x + v
    subdivisionStretchEnergy F j (g P₀) (g P₁) (g P₂) =
      subdivisionStretchEnergy F j P₀ P₁ P₂ := by
  intro g; rw [subdivisionStretchEnergy_def, subdivisionStretchEnergy_def]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Finset.mem_range] at hr
  have hm2 := arcChordIdx_lt F P₀ P₁ P₂ hr (s := 2) (by omega)
  have hm0 : 2 * r < (subdivideIter F j [P₀, P₁, P₂]).length := by omega
  rw [subdivisionArcPoint_map_planarRot φ v hF j P₀ P₁ P₂ hm2,
    subdivisionArcPoint_map_planarRot φ v hF j P₀ P₁ P₂ hm0]
  dsimp only [g]
  rw [add_sub_add_right_eq_sub, ← map_sub, (EuclideanGeometry.planarRot φ).norm_map]

/-- Direct `SE(2)` invariance of `subdivisionBendingEnergy` for `1 ≤ j` and any
rigid-motion-equivariant binary subdivision rule `F` whose level-`(j + 2)` 7-point stencils have
finite ABFH tangent intersections. -/
theorem subdivisionBendingEnergy_planarRot
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (φ : ℝ) (v : EuclideanSpace ℝ (Fin 2))
    (hF : ∀ p q,
      F (EuclideanGeometry.planarRot φ p + v) (EuclideanGeometry.planarRot φ q + v) =
        EuclideanGeometry.planarRot φ (F p q) + v)
    {j : ℕ} (hj : 1 ≤ j) (P₀ P₁ P₂ : EuclideanSpace ℝ (Fin 2))
    (hm1 : ∀ r < 2 ^ (j - 1),
      (abfhTangentLine
          (subdivisionArcPoint F (j + 2) P₀ P₁ P₂ (8 * r + 1))
          (subdivisionArcPoint F (j + 2) P₀ P₁ P₂ (8 * r + 2))
          (subdivisionArcPoint F (j + 2) P₀ P₁ P₂ (8 * r + 3))
          (subdivisionArcPoint F (j + 2) P₀ P₁ P₂ (8 * r + 4))
          (subdivisionArcPoint F (j + 2) P₀ P₁ P₂ (8 * r + 5)) ⨯₃
        abfhTangentLine
          (subdivisionArcPoint F (j + 2) P₀ P₁ P₂ (8 * r + 2))
          (subdivisionArcPoint F (j + 2) P₀ P₁ P₂ (8 * r + 3))
          (subdivisionArcPoint F (j + 2) P₀ P₁ P₂ (8 * r + 4))
          (subdivisionArcPoint F (j + 2) P₀ P₁ P₂ (8 * r + 5))
          (subdivisionArcPoint F (j + 2) P₀ P₁ P₂ (8 * r + 6))) 2 ≠ 0)
    (hp1 : ∀ r < 2 ^ (j - 1),
      (abfhTangentLine
          (subdivisionArcPoint F (j + 2) P₀ P₁ P₂ (8 * r + 2))
          (subdivisionArcPoint F (j + 2) P₀ P₁ P₂ (8 * r + 3))
          (subdivisionArcPoint F (j + 2) P₀ P₁ P₂ (8 * r + 4))
          (subdivisionArcPoint F (j + 2) P₀ P₁ P₂ (8 * r + 5))
          (subdivisionArcPoint F (j + 2) P₀ P₁ P₂ (8 * r + 6)) ⨯₃
        abfhTangentLine
          (subdivisionArcPoint F (j + 2) P₀ P₁ P₂ (8 * r + 3))
          (subdivisionArcPoint F (j + 2) P₀ P₁ P₂ (8 * r + 4))
          (subdivisionArcPoint F (j + 2) P₀ P₁ P₂ (8 * r + 5))
          (subdivisionArcPoint F (j + 2) P₀ P₁ P₂ (8 * r + 6))
          (subdivisionArcPoint F (j + 2) P₀ P₁ P₂ (8 * r + 7))) 2 ≠ 0) :
    let g := fun x ↦ EuclideanGeometry.planarRot φ x + v
    subdivisionBendingEnergy F j (g P₀) (g P₁) (g P₂) =
      subdivisionBendingEnergy F j P₀ P₁ P₂ := by
  intro g; unfold subdivisionBendingEnergy
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Finset.mem_range] at hr
  have hc2 := subdivisionMidChord_lt F P₀ P₁ P₂ hj hr (s := 2) (by omega)
  have hc0 : 2 * r < (subdivideIter F j [P₀, P₁, P₂]).length := by omega
  rw [subdivisionArcPoint_map_planarRot φ v hF (j + 2) P₀ P₁ P₂
      (subdivisionStencilOffset_lt F P₀ P₁ P₂ hj hr (by omega) (by omega)),
    subdivisionArcPoint_map_planarRot φ v hF (j + 2) P₀ P₁ P₂
      (subdivisionStencilOffset_lt F P₀ P₁ P₂ hj hr (by omega) (by omega)),
    subdivisionArcPoint_map_planarRot φ v hF (j + 2) P₀ P₁ P₂
      (subdivisionStencilOffset_lt F P₀ P₁ P₂ hj hr (by omega) (by omega)),
    subdivisionArcPoint_map_planarRot φ v hF (j + 2) P₀ P₁ P₂
      (subdivisionStencilOffset_lt F P₀ P₁ P₂ hj hr (by omega) (by omega)),
    subdivisionArcPoint_map_planarRot φ v hF (j + 2) P₀ P₁ P₂
      (subdivisionStencilOffset_lt F P₀ P₁ P₂ hj hr (by omega) (by omega)),
    subdivisionArcPoint_map_planarRot φ v hF (j + 2) P₀ P₁ P₂
      (subdivisionStencilOffset_lt F P₀ P₁ P₂ hj hr (by omega) (by omega)),
    subdivisionArcPoint_map_planarRot φ v hF (j + 2) P₀ P₁ P₂
      (subdivisionStencilOffset_lt F P₀ P₁ P₂ hj hr (by omega) (by omega)),
    subdivisionArcPoint_map_planarRot φ v hF j P₀ P₁ P₂ hc2,
    subdivisionArcPoint_map_planarRot φ v hF j P₀ P₁ P₂ hc0,
    conicCurv_planarRot φ v _ _ _ _ _ _ _ (hm1 r hr) (hp1 r hr)]
  congr 1
  rw [add_sub_add_right_eq_sub, ← map_sub, (EuclideanGeometry.planarRot φ).norm_map]

/-- Direct `SE(2)` invariance of `subdivisionElasticaEnergy` for `1 ≤ j` and any
rigid-motion-equivariant binary subdivision rule `F` whose level-`(j + 2)` stencils have finite
ABFH tangent intersections. -/
theorem subdivisionElasticaEnergy_planarRot
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (φ : ℝ) (v : EuclideanSpace ℝ (Fin 2))
    (hF : ∀ p q,
      F (EuclideanGeometry.planarRot φ p + v) (EuclideanGeometry.planarRot φ q + v) =
        EuclideanGeometry.planarRot φ (F p q) + v)
    (lam : ℝ) {j : ℕ} (hj : 1 ≤ j) (P₀ P₁ P₂ : EuclideanSpace ℝ (Fin 2))
    (hm1 : ∀ r < 2 ^ (j - 1),
      (abfhTangentLine
          (subdivisionArcPoint F (j + 2) P₀ P₁ P₂ (8 * r + 1))
          (subdivisionArcPoint F (j + 2) P₀ P₁ P₂ (8 * r + 2))
          (subdivisionArcPoint F (j + 2) P₀ P₁ P₂ (8 * r + 3))
          (subdivisionArcPoint F (j + 2) P₀ P₁ P₂ (8 * r + 4))
          (subdivisionArcPoint F (j + 2) P₀ P₁ P₂ (8 * r + 5)) ⨯₃
        abfhTangentLine
          (subdivisionArcPoint F (j + 2) P₀ P₁ P₂ (8 * r + 2))
          (subdivisionArcPoint F (j + 2) P₀ P₁ P₂ (8 * r + 3))
          (subdivisionArcPoint F (j + 2) P₀ P₁ P₂ (8 * r + 4))
          (subdivisionArcPoint F (j + 2) P₀ P₁ P₂ (8 * r + 5))
          (subdivisionArcPoint F (j + 2) P₀ P₁ P₂ (8 * r + 6))) 2 ≠ 0)
    (hp1 : ∀ r < 2 ^ (j - 1),
      (abfhTangentLine
          (subdivisionArcPoint F (j + 2) P₀ P₁ P₂ (8 * r + 2))
          (subdivisionArcPoint F (j + 2) P₀ P₁ P₂ (8 * r + 3))
          (subdivisionArcPoint F (j + 2) P₀ P₁ P₂ (8 * r + 4))
          (subdivisionArcPoint F (j + 2) P₀ P₁ P₂ (8 * r + 5))
          (subdivisionArcPoint F (j + 2) P₀ P₁ P₂ (8 * r + 6)) ⨯₃
        abfhTangentLine
          (subdivisionArcPoint F (j + 2) P₀ P₁ P₂ (8 * r + 3))
          (subdivisionArcPoint F (j + 2) P₀ P₁ P₂ (8 * r + 4))
          (subdivisionArcPoint F (j + 2) P₀ P₁ P₂ (8 * r + 5))
          (subdivisionArcPoint F (j + 2) P₀ P₁ P₂ (8 * r + 6))
          (subdivisionArcPoint F (j + 2) P₀ P₁ P₂ (8 * r + 7))) 2 ≠ 0) :
    let g := fun x ↦ EuclideanGeometry.planarRot φ x + v
    subdivisionElasticaEnergy F lam j (g P₀) (g P₁) (g P₂) =
      subdivisionElasticaEnergy F lam j P₀ P₁ P₂ := by
  intro g
  rw [subdivisionElasticaEnergy_def, subdivisionElasticaEnergy_def,
    subdivisionBendingEnergy_planarRot φ v hF hj P₀ P₁ P₂ hm1 hp1,
    subdivisionStretchEnergy_planarRot φ v hF j P₀ P₁ P₂]

/-- Repaired single-level bending-energy loop at finest level `j^* = j + 2`, reading both the
7-point `ConicCurv` stencil around `m = 8 * r + 4` and the coarse dyadic chord
`‖P^{j+2}_{8r+8} - P^{j+2}_{8r}‖` directly from `subdivideIter F (j + 2) [P₀, P₁, P₂]`. -/
noncomputable def algEnergyBendingRepaired (F : EuclideanSpace ℝ (Fin 2) →
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (j : ℕ)
    (P₀ P₁ P₂ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ r ∈ Finset.range (2 ^ (j - 1)),
    let m := 8 * r + 4
    conicCurv
      (subdivisionArcPoint F (j + 2) P₀ P₁ P₂ (m - 3))
      (subdivisionArcPoint F (j + 2) P₀ P₁ P₂ (m - 2))
      (subdivisionArcPoint F (j + 2) P₀ P₁ P₂ (m - 1))
      (subdivisionArcPoint F (j + 2) P₀ P₁ P₂ m)
      (subdivisionArcPoint F (j + 2) P₀ P₁ P₂ (m + 1))
      (subdivisionArcPoint F (j + 2) P₀ P₁ P₂ (m + 2))
      (subdivisionArcPoint F (j + 2) P₀ P₁ P₂ (m + 3)) ^ 2 *
    ‖subdivisionArcPoint F (j + 2) P₀ P₁ P₂ (8 * r + 8) -
      subdivisionArcPoint F (j + 2) P₀ P₁ P₂ (8 * r)‖

/-- Equivalence of the repaired single-level `j^* = j + 2` loop `algEnergyBendingRepaired` and the
two-level midpoint bending-energy quadrature `subdivisionBendingEnergy` for all `1 ≤ j`. -/
theorem algEnergyBendingRepaired_eq_subdivisionBendingEnergy (F : EuclideanSpace ℝ (Fin 2) →
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) {j : ℕ} (hj : 1 ≤ j)
    (P₀ P₁ P₂ : EuclideanSpace ℝ (Fin 2)) :
    algEnergyBendingRepaired F j P₀ P₁ P₂ = subdivisionBendingEnergy F j P₀ P₁ P₂ := by
  unfold algEnergyBendingRepaired subdivisionBendingEnergy
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Finset.mem_range] at hr
  obtain ⟨_, _, hp2⟩ := pow_two_pred_rel hj
  have hc2 := subdivisionMidChord_lt F P₀ P₁ P₂ hj hr (s := 2) (by omega)
  have hc0 : 2 * r < (subdivideIter F j [P₀, P₁, P₂]).length := by omega
  have hr4 : 4 * r + 3 < 2 ^ (j + 2) := by omega
  have hf8 : 8 * r + 8 < (subdivideIter F (j + 2) [P₀, P₁, P₂]).length := by
    have h := arcChordIdx_lt F P₀ P₁ P₂ (j := j + 2) (r := 4 * r + 3) (s := 2) hr4 (by omega)
    omega
  have hf0 : 8 * r < (subdivideIter F (j + 2) [P₀, P₁, P₂]).length := by omega
  have heq0 : subdivisionArcPoint F (j + 2) P₀ P₁ P₂ (8 * r) =
      subdivisionArcPoint F j P₀ P₁ P₂ (2 * r) := by
    rw [subdivisionArcPoint_eq_getElem _ _ _ _ _ hf0,
      subdivisionArcPoint_eq_getElem _ _ _ _ _ hc0, ← subdivideIter_four_mul F hc0]
    congr 1; omega
  have heq8 : subdivisionArcPoint F (j + 2) P₀ P₁ P₂ (8 * r + 8) =
      subdivisionArcPoint F j P₀ P₁ P₂ (2 * r + 2) := by
    rw [subdivisionArcPoint_eq_getElem _ _ _ _ _ hf8,
      subdivisionArcPoint_eq_getElem _ _ _ _ _ hc2, ← subdivideIter_four_mul F hc2]
    congr 1; omega
  dsimp only
  rw [show 8 * r + 4 - 3 = 8 * r + 1 by omega, show 8 * r + 4 - 2 = 8 * r + 2 by omega,
    show 8 * r + 4 - 1 = 8 * r + 3 by omega, show 8 * r + 4 + 1 = 8 * r + 5 by omega,
    show 8 * r + 4 + 2 = 8 * r + 6 by omega, show 8 * r + 4 + 3 = 8 * r + 7 by omega,
    heq0, heq8]

end SubdivisionEnergies

end Papers.arxiv_2503_20938
