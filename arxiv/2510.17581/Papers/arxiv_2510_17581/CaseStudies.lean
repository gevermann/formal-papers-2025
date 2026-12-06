module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Humberto Gimenes Macedo and Luís Felipe Bueno, "An Inexact General Descent Method with
Applications in Differential Equation-Constrained Optimization", arXiv:2510.17581 (v1),
https://arxiv.org/abs/2510.17581. Original paper copyright (c) 2025 Humberto Gimenes Macedo
and Luís Felipe Bueno, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import Papers.arxiv_2510_17581.DECOAdjoint

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Case Study 1: Second-Order ODE Inverse Problem

Formalization of Section 3.1 (`sections/study_cases.tex:9-76`) and the
corresponding Section 6.1 parameter setup (`sections/numerical_results.tex:38-143`)
of Macedo and Bueno (*An Inexact General Descent Method with
Applications in Differential Equation-Constrained Optimization*, `arXiv:2510.17581v1`).

## Main declarations

* `odeGridPoint`, `odeGridPoint_def`, `odeGridPoint_zero`, `odeGridPoint_last`: uniform mesh
  coordinates `x_k = k / (M + 1)` on `[0, 1]`.
* `odeCoeffA`, `odeCoeffB`, `odeCoeffC` (`_def`, `_eq_div`): second-order central-difference
  stencil coefficients for `z₀ u'' + z₁ u' + z₂ u = z₃ + z₄ x + z₅ x²`.
* `odeStateMatrix`, `odeRhs`, `odeExactState`, `odeStateResidual`: affine state matrix `A(z)`,
  source/Dirichlet vector `b(z)`, exact state `u(z) = A(z)⁻¹ b(z)`, and residual `A(z) y - b(z)`.
* `odeStateMatrix_isStrictlyRowDiagDominant`, `odeStateMatrix_isUnit`,
  `odeStateMatrix_mulVec_odeExactState`, `odeStateResidual_odeExactState`,
  `eq_odeExactState_of_odeStateResidual_eq_zero`, `existsUnique_odeStateResidual_eq_zero`:
  Levy–Desplanques invertibility and unique solvability for `|z 1| / (2 * (M + 1)) ≤ z 0`,
  `z 2 < 0`.
* `differentiableAt_odeStateMatrix`, `differentiableAt_odeRhs`, `differentiableAt_odeExactState`:
  Fréchet differentiability via `CalculusBridge.differentiableAt_matrix_inv_mulVec`.
* `odeFullObjRaw`, `odeReducedObjRaw`, `odeFullObj`, `odeReducedObj`,
  `odeReducedObj_eq_odeFullObj`, `differentiableAt_odeReducedObj`,
  `exists_odeReducedObjRaw_ne_odeFullObjRaw`: literal source vs repaired penalty objectives and
  in-domain separating counterexample.
* `caseStudy1ZRef`, `caseStudy1Z0`, `caseStudy1ZRef_diag_cond`, `caseStudy1ZRef_isUnit`,
  `caseStudy1Z0_diag_cond`, `caseStudy1Z0_isUnit`, `caseStudy1_fin_one_witness`: Section 6.1
  reference/initial controls and mesh-refinement invertibility checks.

## Source correspondence

Corresponds to `sections/study_cases.tex` (Section 3.1, Eqs. (5)-(6) at `lines 13-63`)
and `sections/numerical_results.tex` (Section 6.1, `lines 38-143`).

## Formalization Notes

In `sections/study_cases.tex` (Eq. (6), `lines 58-67`), the penalty term is printed as
`α [u₀(z) - 1]²` (evaluating component `0` of the state vector `u(z)`, which equals `z₆`),
while the accompanying prose states that this term penalizes deviations of the leading ODE
coefficient `z₀` from `1`; similarly `F(z, y)` omits the penalty term present in `\widetilde{F}(z)`.
`exists_odeReducedObjRaw_ne_odeFullObjRaw` gives a separating witness satisfying every standing and
local assumption of Case Study 1 (`0 < M`, `S.Nonempty`, `S.card < M + 1`, `z 0 ≠ 0`, `z 1 ≠ 0`,
`|z 1| / (2 * (M + 1)) ≤ z 0`, `z 2 < 0`, `0 < α`) where `odeReducedObjRaw` disagrees with both
`odeFullObjRaw` and the repaired `odeReducedObj`.
-/

public section

noncomputable section

open scoped BigOperators Matrix

namespace Papers.arxiv_2510_17581

section CaseStudy1

/-- Grid point `x_k = k / (M + 1)` on `[0, 1]` for a uniform mesh with `M` interior points. -/
@[expose, nolint defsWithUnderscore]
def odeGridPoint (M : ℕ) (k : ℕ) : ℝ := (k : ℝ) / ((M : ℝ) + 1)

/-- Definitional unfolding of `odeGridPoint`. -/
theorem odeGridPoint_def (M : ℕ) (k : ℕ) :
    odeGridPoint M k = (k : ℝ) / ((M : ℝ) + 1) := rfl

/-- Evaluation of `odeGridPoint` at `k = 0`. -/
@[simp, grind =]
theorem odeGridPoint_zero (M : ℕ) : odeGridPoint M 0 = 0 := by
  simp [odeGridPoint_def]

/-- Evaluation of `odeGridPoint` at `k = M + 1`. -/
@[simp, grind =]
theorem odeGridPoint_last (M : ℕ) : odeGridPoint M (M + 1) = 1 := by
  have hm : (M : ℝ) + 1 ≠ 0 := by positivity
  simp [odeGridPoint_def, hm]

/-- Subdiagonal stencil coefficient `ā = z₀ / Δx² - z₁ / (2 Δx)` with `Δx = 1 / (M + 1)`. -/
@[expose, nolint defsWithUnderscore]
def odeCoeffA (M : ℕ) (z : EuclideanSpace ℝ (Fin 8)) : ℝ :=
  ((M : ℝ) + 1) ^ 2 * z 0 - ((M : ℝ) + 1) / 2 * z 1

/-- Definitional unfolding of `odeCoeffA`. -/
theorem odeCoeffA_def (M : ℕ) (z : EuclideanSpace ℝ (Fin 8)) :
    odeCoeffA M z = ((M : ℝ) + 1) ^ 2 * z 0 - ((M : ℝ) + 1) / 2 * z 1 := rfl

/-- Mesh-spacing form `z₀ / Δx² - z₁ / (2 Δx)` of `odeCoeffA`. -/
theorem odeCoeffA_eq_div (M : ℕ) (z : EuclideanSpace ℝ (Fin 8)) :
    let h : ℝ := 1 / ((M : ℝ) + 1)
    odeCoeffA M z = z 0 / h ^ 2 - z 1 / (2 * h) := by
  intro h
  have hm : (M : ℝ) + 1 ≠ 0 := by positivity
  dsimp [h]
  rw [odeCoeffA_def]
  field_simp

/-- Main-diagonal interior stencil coefficient `b̄ = -2 z₀ / Δx² + z₂` with `Δx = 1 / (M + 1)`. -/
@[expose, nolint defsWithUnderscore]
def odeCoeffB (M : ℕ) (z : EuclideanSpace ℝ (Fin 8)) : ℝ :=
  -2 * ((M : ℝ) + 1) ^ 2 * z 0 + z 2

/-- Definitional unfolding of `odeCoeffB`. -/
theorem odeCoeffB_def (M : ℕ) (z : EuclideanSpace ℝ (Fin 8)) :
    odeCoeffB M z = -2 * ((M : ℝ) + 1) ^ 2 * z 0 + z 2 := rfl

/-- Mesh-spacing form `-2 z₀ / Δx² + z₂` of `odeCoeffB`. -/
theorem odeCoeffB_eq_div (M : ℕ) (z : EuclideanSpace ℝ (Fin 8)) :
    let h : ℝ := 1 / ((M : ℝ) + 1)
    odeCoeffB M z = -2 * z 0 / h ^ 2 + z 2 := by
  intro h
  have hm : (M : ℝ) + 1 ≠ 0 := by positivity
  dsimp [h]
  rw [odeCoeffB_def]
  field_simp

/-- Superdiagonal stencil coefficient `c̄ = z₀ / Δx² + z₁ / (2 Δx)` with `Δx = 1 / (M + 1)`. -/
@[expose, nolint defsWithUnderscore]
def odeCoeffC (M : ℕ) (z : EuclideanSpace ℝ (Fin 8)) : ℝ :=
  ((M : ℝ) + 1) ^ 2 * z 0 + ((M : ℝ) + 1) / 2 * z 1

/-- Definitional unfolding of `odeCoeffC`. -/
theorem odeCoeffC_def (M : ℕ) (z : EuclideanSpace ℝ (Fin 8)) :
    odeCoeffC M z = ((M : ℝ) + 1) ^ 2 * z 0 + ((M : ℝ) + 1) / 2 * z 1 := rfl

/-- Mesh-spacing form `z₀ / Δx² + z₁ / (2 Δx)` of `odeCoeffC`. -/
theorem odeCoeffC_eq_div (M : ℕ) (z : EuclideanSpace ℝ (Fin 8)) :
    let h : ℝ := 1 / ((M : ℝ) + 1)
    odeCoeffC M z = z 0 / h ^ 2 + z 1 / (2 * h) := by
  intro h
  have hm : (M : ℝ) + 1 ≠ 0 := by positivity
  dsimp [h]
  rw [odeCoeffC_def]
  field_simp

/-- Finite-difference state matrix `A(z) : Matrix (Fin (M + 2)) (Fin (M + 2)) ℝ` for the
second-order ODE BVP (`rows 0` and `M + 1` enforce Dirichlet boundary conditions; interior rows
`1 ≤ i.1 ≤ M` apply the central-difference stencil `(ā, b̄, c̄)`). -/
@[expose, nolint defsWithUnderscore]
def odeStateMatrix (M : ℕ) (z : EuclideanSpace ℝ (Fin 8)) :
    Matrix (Fin (M + 2)) (Fin (M + 2)) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = 0 ∨ i.1 = M + 1 then
      if i.1 = j.1 then 1 else 0
    else if i.1 = j.1 then odeCoeffB M z
    else if j.1 + 1 = i.1 then odeCoeffA M z
    else if i.1 + 1 = j.1 then odeCoeffC M z
    else 0

/-- Definitional unfolding of `odeStateMatrix`. -/
theorem odeStateMatrix_def (M : ℕ) (z : EuclideanSpace ℝ (Fin 8)) :
    odeStateMatrix M z =
      Matrix.of fun i j ↦
        if i.1 = 0 ∨ i.1 = M + 1 then
          if i.1 = j.1 then 1 else 0
        else if i.1 = j.1 then odeCoeffB M z
        else if j.1 + 1 = i.1 then odeCoeffA M z
        else if i.1 + 1 = j.1 then odeCoeffC M z
        else 0 :=
  rfl

/-- Entrywise formula for `odeStateMatrix`. -/
@[simp, grind =]
theorem odeStateMatrix_apply (M : ℕ) (z : EuclideanSpace ℝ (Fin 8)) (i j : Fin (M + 2)) :
    odeStateMatrix M z i j =
      if i.1 = 0 ∨ i.1 = M + 1 then
        if i.1 = j.1 then 1 else 0
      else if i.1 = j.1 then odeCoeffB M z
      else if j.1 + 1 = i.1 then odeCoeffA M z
      else if i.1 + 1 = j.1 then odeCoeffC M z
      else 0 :=
  rfl

/-- Right-hand side vector `b(z) : EuclideanSpace ℝ (Fin (M + 2))` for the discretized ODE BVP,
with boundary entries `z 6`, `z 7` and interior quadratic source `z 3 + z 4 x + z 5 x²`. -/
@[expose, nolint defsWithUnderscore]
def odeRhs (M : ℕ) (z : EuclideanSpace ℝ (Fin 8)) : EuclideanSpace ℝ (Fin (M + 2)) :=
  WithLp.toLp 2 fun i : Fin (M + 2) ↦
    if i.1 = 0 then z 6
    else if i.1 = M + 1 then z 7
    else z 3 + z 4 * odeGridPoint M i.1 + z 5 * (odeGridPoint M i.1) ^ 2

/-- Definitional unfolding of `odeRhs`. -/
theorem odeRhs_def (M : ℕ) (z : EuclideanSpace ℝ (Fin 8)) :
    odeRhs M z =
      WithLp.toLp 2 fun i : Fin (M + 2) ↦
        if i.1 = 0 then z 6
        else if i.1 = M + 1 then z 7
        else z 3 + z 4 * odeGridPoint M i.1 + z 5 * (odeGridPoint M i.1) ^ 2 :=
  rfl

/-- Componentwise formula for `odeRhs`. -/
@[simp, grind =]
theorem odeRhs_apply (M : ℕ) (z : EuclideanSpace ℝ (Fin 8)) (i : Fin (M + 2)) :
    odeRhs M z i =
      if i.1 = 0 then z 6
      else if i.1 = M + 1 then z 7
      else z 3 + z 4 * odeGridPoint M i.1 + z 5 * (odeGridPoint M i.1) ^ 2 :=
  rfl

/-- Exact discrete ODE state vector `u(z) = A(z)⁻¹ *ᵥ b(z)` in `EuclideanSpace ℝ (Fin (M + 2))`.
-/
@[expose, nolint defsWithUnderscore]
def odeExactState (M : ℕ) (z : EuclideanSpace ℝ (Fin 8)) :
    EuclideanSpace ℝ (Fin (M + 2)) :=
  decoExactState (odeStateMatrix M) (odeRhs M) z

/-- Definitional unfolding of `odeExactState`. -/
theorem odeExactState_def (M : ℕ) (z : EuclideanSpace ℝ (Fin 8)) :
    odeExactState M z = WithLp.toLp 2 ((odeStateMatrix M z)⁻¹ *ᵥ (odeRhs M z).ofLp) := rfl

/-- Discrete ODE state residual `R(z, y) = A(z) *ᵥ y - b(z)`. -/
@[expose, nolint defsWithUnderscore]
def odeStateResidual (M : ℕ) (z : EuclideanSpace ℝ (Fin 8))
    (y : EuclideanSpace ℝ (Fin (M + 2))) : EuclideanSpace ℝ (Fin (M + 2)) :=
  decoAffineResidual (odeStateMatrix M) (odeRhs M) z y

/-- Definitional unfolding of `odeStateResidual`. -/
theorem odeStateResidual_def (M : ℕ) (z : EuclideanSpace ℝ (Fin 8))
    (y : EuclideanSpace ℝ (Fin (M + 2))) :
    odeStateResidual M z y = WithLp.toLp 2 (odeStateMatrix M z *ᵥ y.ofLp - (odeRhs M z).ofLp) :=
  rfl

private lemma odeCoeff_nonneg_of_diag_bound {M : ℕ} {z : EuclideanSpace ℝ (Fin 8)}
    (hz0 : |z 1| / (2 * ((M : ℝ) + 1)) ≤ z 0) :
    0 ≤ odeCoeffA M z ∧ 0 ≤ odeCoeffC M z := by
  have hm : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have hden : (0 : ℝ) < 2 * ((M : ℝ) + 1) := by positivity
  have hhalf : |z 1| ≤ z 0 * (2 * ((M : ℝ) + 1)) := (div_le_iff₀ hden).mp hz0
  have hmul : ((M : ℝ) + 1) / 2 * |z 1| ≤ ((M : ℝ) + 1) ^ 2 * z 0 := by nlinarith
  have h1 : -|z 1| ≤ z 1 ∧ z 1 ≤ |z 1| := abs_le.mp le_rfl
  constructor
  · rw [odeCoeffA_def]; nlinarith
  · rw [odeCoeffC_def]; nlinarith

/-- Strict row diagonal dominance of `odeStateMatrix M z`: holds for every `M : ℕ` whenever
`|z 1| / (2 * (M + 1)) ≤ z 0` and `z 2 < 0`. -/
theorem odeStateMatrix_isStrictlyRowDiagDominant (M : ℕ) {z : EuclideanSpace ℝ (Fin 8)}
    (hz0 : |z 1| / (2 * ((M : ℝ) + 1)) ≤ z 0) (hz2 : z 2 < 0) :
    (odeStateMatrix M z).IsStrictlyRowDiagDominant := by
  intro i
  rw [Matrix.offDiagRowSum_def]
  by_cases hbd : i.1 = 0 ∨ i.1 = M + 1
  · have hsum0 : ∑ j ∈ Finset.univ.erase i, ‖odeStateMatrix M z i j‖ = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hne : i.1 ≠ j.1 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h.symm)
      rw [odeStateMatrix_apply]
      split_ifs; simp_all
    rw [hsum0, odeStateMatrix_apply]
    split_ifs <;> simp_all
  · push Not at hbd
    let jPrev : Fin (M + 2) := ⟨i.1 - 1, by omega⟩
    let jNext : Fin (M + 2) := ⟨i.1 + 1, by omega⟩
    have hjPrev_ne : jPrev ≠ i := by
      intro h; have := congrArg Fin.val h; dsimp [jPrev] at this; omega
    have hjNext_ne : jNext ≠ i := by
      intro h; have := congrArg Fin.val h; dsimp [jNext] at this; omega
    have hjPN : jPrev ≠ jNext := by
      intro h; have := congrArg Fin.val h; dsimp [jPrev, jNext] at this; omega
    have hsum_le : ∑ j ∈ Finset.univ.erase i, ‖odeStateMatrix M z i j‖ =
        |odeCoeffA M z| + |odeCoeffC M z| := by
      have hterm : ∀ j ∈ Finset.univ.erase i, ‖odeStateMatrix M z i j‖ =
          (if j = jPrev then |odeCoeffA M z| else 0) +
            (if j = jNext then |odeCoeffC M z| else 0) := by
        intro j hj
        have hij : i.1 ≠ j.1 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h.symm)
        rw [odeStateMatrix_apply]
        have hnot0 : i.1 ≠ 0 := hbd.1
        have hnotM : i.1 ≠ M + 1 := hbd.2
        by_cases hp : j = jPrev
        · subst hp
          have h1 : jPrev.1 + 1 = i.1 := by dsimp [jPrev]; omega
          have h2 : i.1 ≠ jPrev.1 := hij
          simp [hnot0, hnotM, h2, h1, hjPN]
        · by_cases hn : j = jNext
          · subst hn
            have h2 : i.1 ≠ jNext.1 := hij
            have h1 : ¬ (jNext.1 + 1 = i.1) := by dsimp [jNext]; omega
            simp only [hnot0, hnotM, h2, h1, hp, or_self, ↓reduceIte, zero_add]
            simp [jNext]
          · have h1 : ¬ (j.1 + 1 = i.1) := fun h ↦ hp (Fin.ext (by dsimp [jPrev]; omega))
            have h3 : ¬ (i.1 + 1 = j.1) := fun h ↦ hn (Fin.ext (by dsimp [jNext]; omega))
            simp [hnot0, hnotM, hij, h1, h3, hp, hn]
      calc
        ∑ j ∈ Finset.univ.erase i, ‖odeStateMatrix M z i j‖
            = ∑ j ∈ Finset.univ.erase i,
                ((if j = jPrev then |odeCoeffA M z| else 0) +
                  (if j = jNext then |odeCoeffC M z| else 0)) := Finset.sum_congr rfl hterm
        _ = (∑ j ∈ Finset.univ.erase i, if j = jPrev then |odeCoeffA M z| else 0) +
              (∑ j ∈ Finset.univ.erase i, if j = jNext then |odeCoeffC M z| else 0) :=
            Finset.sum_add_distrib
        _ = |odeCoeffA M z| + |odeCoeffC M z| := by
            simp [Finset.mem_erase.mpr ⟨hjPrev_ne, Finset.mem_univ _⟩,
              Finset.mem_erase.mpr ⟨hjNext_ne, Finset.mem_univ _⟩]
    obtain ⟨ha, hc⟩ := odeCoeff_nonneg_of_diag_bound hz0
    have hz0_nn : 0 ≤ z 0 := le_trans (by positivity) hz0
    have hb_neg : odeCoeffB M z < 0 := by
      rw [odeCoeffB_def]
      nlinarith [sq_nonneg ((M : ℝ) + 1)]
    have hdiag_norm : ‖odeStateMatrix M z i i‖ = -odeCoeffB M z := by
      rw [odeStateMatrix_apply]
      simp only [hbd.1, hbd.2, or_self, ↓reduceIte, Real.norm_eq_abs, abs_of_neg hb_neg]
    have hsum_exact : |odeCoeffA M z| + |odeCoeffC M z| = 2 * ((M : ℝ) + 1) ^ 2 * z 0 := by
      rw [abs_of_nonneg ha, abs_of_nonneg hc, odeCoeffA_def, odeCoeffC_def]
      ring
    rw [hsum_le, hdiag_norm, odeCoeffB_def]
    linarith

/-- Under `|z 1| / (2 * (M + 1)) ≤ z 0` and `z 2 < 0`, `odeStateMatrix M z` is invertible. -/
theorem odeStateMatrix_isUnit (M : ℕ) {z : EuclideanSpace ℝ (Fin 8)}
    (hz0 : |z 1| / (2 * ((M : ℝ) + 1)) ≤ z 0) (hz2 : z 2 < 0) :
    IsUnit (odeStateMatrix M z) :=
  (odeStateMatrix_isStrictlyRowDiagDominant M hz0 hz2).isUnit

/-- When `odeStateMatrix M z` is invertible, `odeExactState M z` solves `A(z) *ᵥ y = b(z)`. -/
theorem odeStateMatrix_mulVec_odeExactState {M : ℕ} {z : EuclideanSpace ℝ (Fin 8)}
    (hu : IsUnit (odeStateMatrix M z)) :
    odeStateMatrix M z *ᵥ (odeExactState M z).ofLp = (odeRhs M z).ofLp := by
  have hdet : IsUnit (odeStateMatrix M z).det := (Matrix.isUnit_iff_isUnit_det _).mp hu
  rw [odeExactState_def, WithLp.ofLp_toLp, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- When `odeStateMatrix M z` is invertible, `odeStateResidual M z (odeExactState M z) = 0`. -/
@[simp]
theorem odeStateResidual_odeExactState {M : ℕ} {z : EuclideanSpace ℝ (Fin 8)}
    (hu : IsUnit (odeStateMatrix M z)) :
    odeStateResidual M z (odeExactState M z) = 0 :=
  decoAffineResidual_decoExactState hu

/-- Uniqueness of the discrete ODE state solution: any `y` solving `odeStateResidual M z y = 0`
equals `odeExactState M z` when `odeStateMatrix M z` is invertible. -/
theorem eq_odeExactState_of_odeStateResidual_eq_zero {M : ℕ} {z : EuclideanSpace ℝ (Fin 8)}
    {y : EuclideanSpace ℝ (Fin (M + 2))} (hu : IsUnit (odeStateMatrix M z))
    (hy : odeStateResidual M z y = 0) :
    y = odeExactState M z :=
  eq_decoExactState_of_decoAffineResidual_eq_zero hu hy

/-- Unique solvability of the discrete ODE state residual `odeStateResidual M z y = 0`. -/
theorem existsUnique_odeStateResidual_eq_zero {M : ℕ} {z : EuclideanSpace ℝ (Fin 8)}
    (hu : IsUnit (odeStateMatrix M z)) :
    ∃! y : EuclideanSpace ℝ (Fin (M + 2)), odeStateResidual M z y = 0 :=
  existsUnique_decoAffineResidual_eq_zero hu

private lemma differentiableAt_coord {d : ℕ} (k : Fin d) (z : EuclideanSpace ℝ (Fin d)) :
    DifferentiableAt ℝ (fun w : EuclideanSpace ℝ (Fin d) ↦ w k) z :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) k).differentiableAt

/-- Entrywise Fréchet differentiability of `odeStateMatrix M` on `EuclideanSpace ℝ (Fin 8)`. -/
theorem differentiableAt_odeStateMatrix (M : ℕ) (z : EuclideanSpace ℝ (Fin 8)) :
    ∀ i j : Fin (M + 2), DifferentiableAt ℝ (fun w ↦ odeStateMatrix M w i j) z := by
  intro i j
  simp only [odeStateMatrix_apply]
  split_ifs
  · exact differentiableAt_const _
  · exact differentiableAt_const _
  · exact ((differentiableAt_coord 0 z).const_mul _).add (differentiableAt_coord 2 z)
  · exact ((differentiableAt_coord 0 z).const_mul _).sub
      ((differentiableAt_coord 1 z).const_mul _)
  · exact ((differentiableAt_coord 0 z).const_mul _).add
      ((differentiableAt_coord 1 z).const_mul _)
  · exact differentiableAt_const _

/-- Fréchet differentiability of `odeRhs M` at every control `z : EuclideanSpace ℝ (Fin 8)`. -/
theorem differentiableAt_odeRhs (M : ℕ) (z : EuclideanSpace ℝ (Fin 8)) :
    DifferentiableAt ℝ (odeRhs M) z := by
  let iso : EuclideanSpace ℝ (Fin (M + 2)) ≃L[ℝ] (Fin (M + 2) → ℝ) :=
    EuclideanSpace.equiv (Fin (M + 2)) ℝ
  refine iso.comp_differentiableAt_iff.mp ?_
  rw [differentiableAt_pi]
  intro i
  change DifferentiableAt ℝ (fun w ↦ odeRhs M w i) z
  simp only [odeRhs_apply]
  split_ifs
  · exact differentiableAt_coord 6 z
  · exact differentiableAt_coord 7 z
  · exact ((differentiableAt_coord 3 z).add
      ((differentiableAt_coord 4 z).mul (differentiableAt_const _))).add
      ((differentiableAt_coord 5 z).mul (differentiableAt_const _))

/-- Fréchet differentiability of `odeExactState M` at every `z` where `odeStateMatrix M z` is
invertible, via `CalculusBridge.differentiableAt_matrix_inv_mulVec`. -/
theorem differentiableAt_odeExactState (M : ℕ) {z : EuclideanSpace ℝ (Fin 8)}
    (hu : IsUnit (odeStateMatrix M z)) :
    DifferentiableAt ℝ (odeExactState M) z := by
  have hA := differentiableAt_odeStateMatrix M z
  have hb : ∀ i : Fin (M + 2), DifferentiableAt ℝ (fun w ↦ (odeRhs M w).ofLp i) z := fun i ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin (M + 2)) i).differentiableAt.comp z
      (differentiableAt_odeRhs M z))
  have hmul := differentiableAt_matrix_inv_mulVec (odeStateMatrix M)
    (fun w ↦ (odeRhs M w).ofLp) z hA hb hu
  exact (EuclideanSpace.equiv (Fin (M + 2)) ℝ).symm.differentiableAt.comp z hmul

/-- Raw full-space objective `F(z, y) = ∑ k ∈ S, (y k - uRef k)²` literally printed in
`sections/study_cases.tex` (omitting the penalty term and ignoring `z`). -/
@[expose, nolint defsWithUnderscore]
def odeFullObjRaw (M : ℕ) (S : Finset (Fin (M + 2))) (uRef : Fin (M + 2) → ℝ)
    (_z : EuclideanSpace ℝ (Fin 8)) (y : EuclideanSpace ℝ (Fin (M + 2))) : ℝ :=
  ∑ k ∈ S, (y k - uRef k) ^ 2

/-- Raw reduced objective `F̃_raw(z) = ∑ k ∈ S, (u_k(z) - uRef k)² + α (u₀(z) - 1)²` literally
printed in Eq. (6) (`sections/study_cases.tex:58-63`), penalizing `u₀(z) = z₆` rather than `z₀`. -/
@[expose, nolint defsWithUnderscore]
def odeReducedObjRaw (M : ℕ) (S : Finset (Fin (M + 2))) (uRef : Fin (M + 2) → ℝ)
    (α : ℝ) (z : EuclideanSpace ℝ (Fin 8)) : ℝ :=
  (∑ k ∈ S, (odeExactState M z k - uRef k) ^ 2) + α * (odeExactState M z 0 - 1) ^ 2

/-- Repaired full-space objective `F(z, y) = ∑ k ∈ S, (y k - uRef k)² + α (z₀ - 1)²` matching the
prose description of Eq. (6) (`sections/study_cases.tex:67`, penalizing deviations of `z₀` from
`1`). -/
@[expose, nolint defsWithUnderscore]
def odeFullObj (M : ℕ) (S : Finset (Fin (M + 2))) (uRef : Fin (M + 2) → ℝ) (α : ℝ)
    (z : EuclideanSpace ℝ (Fin 8)) (y : EuclideanSpace ℝ (Fin (M + 2))) : ℝ :=
  (∑ k ∈ S, (y k - uRef k) ^ 2) + α * (z 0 - 1) ^ 2

/-- Definitional unfolding of `odeFullObj`. -/
theorem odeFullObj_def (M : ℕ) (S : Finset (Fin (M + 2))) (uRef : Fin (M + 2) → ℝ) (α : ℝ)
    (z : EuclideanSpace ℝ (Fin 8)) (y : EuclideanSpace ℝ (Fin (M + 2))) :
    odeFullObj M S uRef α z y = (∑ k ∈ S, (y k - uRef k) ^ 2) + α * (z 0 - 1) ^ 2 :=
  rfl

/-- Repaired reduced objective `F̃(z) = ∑ k ∈ S, (u_k(z) - uRef k)² + α (z₀ - 1)²`. -/
@[expose, nolint defsWithUnderscore]
def odeReducedObj (M : ℕ) (S : Finset (Fin (M + 2))) (uRef : Fin (M + 2) → ℝ)
    (α : ℝ) (z : EuclideanSpace ℝ (Fin 8)) : ℝ :=
  decoReducedObj (odeFullObj M S uRef α) (odeExactState M) z

/-- Definitional unfolding of `odeReducedObj`. -/
theorem odeReducedObj_def (M : ℕ) (S : Finset (Fin (M + 2))) (uRef : Fin (M + 2) → ℝ)
    (α : ℝ) (z : EuclideanSpace ℝ (Fin 8)) :
    odeReducedObj M S uRef α z =
      (∑ k ∈ S, (odeExactState M z k - uRef k) ^ 2) + α * (z 0 - 1) ^ 2 :=
  rfl

/-- Exact reduction `odeReducedObj M S uRef α z = odeFullObj M S uRef α z (odeExactState M z)`. -/
@[simp, grind =]
theorem odeReducedObj_eq_odeFullObj (M : ℕ) (S : Finset (Fin (M + 2))) (uRef : Fin (M + 2) → ℝ)
    (α : ℝ) (z : EuclideanSpace ℝ (Fin 8)) :
    odeReducedObj M S uRef α z = odeFullObj M S uRef α z (odeExactState M z) :=
  rfl

/-- Differentiability of `odeReducedObj` at any control `z` where `odeStateMatrix M z` is
invertible. -/
theorem differentiableAt_odeReducedObj (M : ℕ) (S : Finset (Fin (M + 2)))
    (uRef : Fin (M + 2) → ℝ) (α : ℝ) {z : EuclideanSpace ℝ (Fin 8)}
    (hu : IsUnit (odeStateMatrix M z)) :
    DifferentiableAt ℝ (odeReducedObj M S uRef α) z := by
  have hu_state := differentiableAt_odeExactState M hu
  have hcomp : ∀ k : Fin (M + 2), DifferentiableAt ℝ (fun w ↦ odeExactState M w k) z := fun k ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin (M + 2)) k).differentiableAt.comp z hu_state
  have hsum : DifferentiableAt ℝ (fun w ↦ ∑ k ∈ S, (odeExactState M w k - uRef k) ^ 2) z :=
    DifferentiableAt.fun_sum fun k _ ↦ ((hcomp k).sub (differentiableAt_const _)).pow 2
  have hpen : DifferentiableAt ℝ (fun w : EuclideanSpace ℝ (Fin 8) ↦ α * (w 0 - 1) ^ 2) z :=
    (((differentiableAt_coord 0 z).sub (differentiableAt_const _)).pow 2).const_mul _
  change DifferentiableAt ℝ
    (fun w ↦ (∑ k ∈ S, (odeExactState M w k - uRef k) ^ 2) + α * (w 0 - 1) ^ 2) z
  exact hsum.add hpen

/-- **Separating counterexample for Eq. (6) (`sections/study_cases.tex:58-67`)**: under every
standing and local assumption of Case Study 1 (`0 < M`, `S.Nonempty`, `S.card < M + 1`, `z 0 ≠ 0`,
`z 1 ≠ 0`, `|z 1| / (2 * (M + 1)) ≤ z 0`, `z 2 < 0`, `0 < α`), `odeReducedObjRaw M S uRef α z`
disagrees with both `odeFullObjRaw M S uRef z (odeExactState M z)` and
`odeReducedObj M S uRef α z`. -/
theorem exists_odeReducedObjRaw_ne_odeFullObjRaw :
    ∃ (M : ℕ) (S : Finset (Fin (M + 2))) (uRef : Fin (M + 2) → ℝ)
      (α : ℝ) (z : EuclideanSpace ℝ (Fin 8)),
      0 < M ∧ S.Nonempty ∧ S.card < M + 1 ∧
      z 0 ≠ 0 ∧ z 1 ≠ 0 ∧ |z 1| / (2 * ((M : ℝ) + 1)) ≤ z 0 ∧ z 2 < 0 ∧ 0 < α ∧
      odeReducedObjRaw M S uRef α z ≠ odeFullObjRaw M S uRef z (odeExactState M z) ∧
      odeReducedObjRaw M S uRef α z ≠ odeReducedObj M S uRef α z := by
  let z : EuclideanSpace ℝ (Fin 8) := !₂[3, 1, -1, 0, 0, 0, 0, 0]
  refine ⟨1, {(1 : Fin 3)}, fun _ ↦ 0, 1, z, Nat.one_pos, ⟨1, Finset.mem_singleton_self 1⟩,
    by simp, by norm_num [z], by norm_num [z], by norm_num [z], by norm_num [z], zero_lt_one, ?_,
    ?_⟩
  · have hz0 : |z 1| / (2 * (((1 : ℕ) : ℝ) + 1)) ≤ z 0 := by norm_num [z]
    have hz2 : z 2 < 0 := by norm_num [z]
    have hmul := odeStateMatrix_mulVec_odeExactState (odeStateMatrix_isUnit 1 hz0 hz2)
    have hrow0 : (odeStateMatrix 1 z *ᵥ (odeExactState 1 z).ofLp) 0 = (odeRhs 1 z).ofLp 0 :=
      congrFun hmul 0
    have hu0 : odeExactState 1 z 0 = 0 := by
      simpa [z, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hrow0
    simp [odeReducedObjRaw, odeFullObjRaw, hu0]
  · have hz0 : |z 1| / (2 * (((1 : ℕ) : ℝ) + 1)) ≤ z 0 := by norm_num [z]
    have hz2 : z 2 < 0 := by norm_num [z]
    have hmul := odeStateMatrix_mulVec_odeExactState (odeStateMatrix_isUnit 1 hz0 hz2)
    have hrow0 : (odeStateMatrix 1 z *ᵥ (odeExactState 1 z).ofLp) 0 = (odeRhs 1 z).ofLp 0 :=
      congrFun hmul 0
    have hu0 : odeExactState 1 z 0 = 0 := by
      simpa [z, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hrow0
    simp [odeReducedObjRaw, odeFullObj_def, hu0, z]
    norm_num

/-- Section 6.1 reference control vector `z_ref = [1, -3, -4, 1, 1, 5, 0, 0]ᵀ`. -/
@[expose, nolint defsWithUnderscore]
def caseStudy1ZRef : EuclideanSpace ℝ (Fin 8) :=
  !₂[1, -3, -4, 1, 1, 5, 0, 0]

/-- Section 6.1 initial control iterate `z₀ = [1.5, 2.0, -7.0, 0.2, -0.4, 0.1, 1.0, -0.2]ᵀ`. -/
@[expose, nolint defsWithUnderscore]
def caseStudy1Z0 : EuclideanSpace ℝ (Fin 8) :=
  !₂[1.5, 2.0, -7.0, 0.2, -0.4, 0.1, 1.0, -0.2]

/-- For every `M > 0`, `caseStudy1ZRef` satisfies the diagonal-dominance sufficient conditions
`|z 1| / (2 * (M + 1)) ≤ z 0` and `z 2 < 0`. -/
theorem caseStudy1ZRef_diag_cond {M : ℕ} (hM : 0 < M) :
    |caseStudy1ZRef 1| / (2 * ((M : ℝ) + 1)) ≤ caseStudy1ZRef 0 ∧ caseStudy1ZRef 2 < 0 := by
  have hm1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hnum : (3 : ℝ) ≤ 2 * ((M : ℝ) + 1) := by linarith
  have hdiv : (3 : ℝ) / (2 * ((M : ℝ) + 1)) ≤ 1 := (div_le_one (by positivity)).mpr hnum
  refine ⟨?_, ?_⟩
  · simpa [caseStudy1ZRef] using hdiv
  · norm_num [caseStudy1ZRef]

/-- For every `M > 0`, `odeStateMatrix M caseStudy1ZRef` is strictly row diagonally dominant and a
unit. -/
theorem caseStudy1ZRef_isUnit {M : ℕ} (hM : 0 < M) :
    IsUnit (odeStateMatrix M caseStudy1ZRef) :=
  let h := caseStudy1ZRef_diag_cond hM
  odeStateMatrix_isUnit M h.1 h.2

/-- For every `M : ℕ`, `caseStudy1Z0` satisfies `|z 1| / (2 * (M + 1)) ≤ z 0` and `z 2 < 0`. -/
theorem caseStudy1Z0_diag_cond (M : ℕ) :
    |caseStudy1Z0 1| / (2 * ((M : ℝ) + 1)) ≤ caseStudy1Z0 0 ∧ caseStudy1Z0 2 < 0 := by
  have hm0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hnum : (2 : ℝ) ≤ (3 / 2 : ℝ) * (2 * ((M : ℝ) + 1)) := by nlinarith
  have hdiv : (2 : ℝ) / (2 * ((M : ℝ) + 1)) ≤ 3 / 2 := (div_le_iff₀ (by positivity)).mpr hnum
  refine ⟨?_, ?_⟩
  · simp only [caseStudy1Z0, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero]
    norm_num
    exact hdiv
  · norm_num [caseStudy1Z0]

/-- For every `M : ℕ`, `odeStateMatrix M caseStudy1Z0` is strictly row diagonally dominant and a
unit. -/
theorem caseStudy1Z0_isUnit (M : ℕ) :
    IsUnit (odeStateMatrix M caseStudy1Z0) :=
  let h := caseStudy1Z0_diag_cond M
  odeStateMatrix_isUnit M h.1 h.2

/-- Concrete `M = 1` sanity witness for Case Study 1 (`caseStudy1ZRef` and `caseStudy1Z0`). -/
theorem caseStudy1_fin_one_witness :
    (odeStateMatrix 1 caseStudy1ZRef).IsStrictlyRowDiagDominant ∧
      IsUnit (odeStateMatrix 1 caseStudy1ZRef) ∧
      (odeStateMatrix 1 caseStudy1Z0).IsStrictlyRowDiagDominant ∧
      IsUnit (odeStateMatrix 1 caseStudy1Z0) := by
  have h1 := caseStudy1ZRef_diag_cond Nat.one_pos
  have h2 := caseStudy1Z0_diag_cond 1
  exact ⟨odeStateMatrix_isStrictlyRowDiagDominant 1 h1.1 h1.2, caseStudy1ZRef_isUnit Nat.one_pos,
    odeStateMatrix_isStrictlyRowDiagDominant 1 h2.1 h2.2, caseStudy1Z0_isUnit 1⟩

end CaseStudy1

end Papers.arxiv_2510_17581

end
