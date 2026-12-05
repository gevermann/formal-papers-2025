module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nhat A. Nghiem, "New Quantum Algorithm For
   Solving Linear System of Equations", arXiv:2502.13630, https://arxiv.org/abs/2502.13630.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_13630.BlockEncoding
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Diagonal

/-!
# Gradient Descent Formulation, Density-Operator Recurrence, and Appendices A–D

Formalization of the sound mathematical results in Sections 3–4 and Appendices A–D of
Nhat A. Nghiem, *New Quantum Algorithm For Solving Linear System of Equations*
(`arXiv:2502.13630`):

## Main definitions

- `Papers.arxiv_2502_13630.ridgeObjective`: regularized objective
  `f(x) = (1/2) ‖x‖² + (1/2) ‖A x - b‖²` (Section 3, Equation `eqn: gradient`, line 224).
- `Papers.arxiv_2502_13630.ridgeGrad`, `ridgeHessian`, `ridgeMinimizer`: analytical gradient
  `(I + Aᵀ A) x - Aᵀ b` (Equation `eqn: analyticalgradient`), Hessian `I + Aᵀ A`, and unique
  global minimizer `(I + Aᵀ A)⁻¹ Aᵀ b`.
- `Papers.arxiv_2502_13630.gdIter`, `realRankOne`, `densityIter`, `successProb`:
  gradient-descent iterates `x_t`, rank-one operator `x_t x_tᵀ`, scaled density operator `X_t`
  (Equation 42), and post-selection success probability `p` (Equations 55 and 69).
- `Papers.arxiv_2502_13630.errorRecurrence`, `complexityRecurrence`: Section 4 linear
  error and complexity recurrences (lines 412 and 465).

## Main results

- `hasGradientAt_ridgeObjective`, `ridgeObjective_expand`: analytical gradient and expansion.
- `ridgeGrad_lipschitz`, `ridgeObjective_strongConvex_grad`, `ridgeObjective_strongConvexOn`:
  Appendix A `L`-smoothness (`L = 1 + ‖A‖²`) and `μ`-strong convexity (`μ = 1 + σ_min²`).
- `ridgeObjective_minimizer_unique`, `gdIter_linear_convergence`: uniqueness of the Ridge
  minimizer and geometric convergence of gradient descent to `ridgeMinimizer A b`.
- `rankOne_gd_step_expand`, `densityIter_step`, `postselect_state_and_prob`: exact algebraic
  density-operator gradient-descent step and post-selection probability (Section 3).
- `evalF_blockEncoding_norm_and_overlap`, `evalInnerProduct_overlap`: Appendices B and C
  block-encoding norm and overlap identities.
- `norm_ridgeGrad_le_three`, `norm_gdIter_le_one`, `successProb_lower_bound`,
  `successProb_paper_choice_lower_bound`: Appendix D gradient/iterate norm bounds and
  success-probability lower bounds (with the clarified hypothesis `3 η T ≤ ⟨b, x₀⟩`).
- `errorRecurrence_closed_form`, `complexityRecurrence_closed_form`: exact closed forms of the
  Section 4 linear recurrences.
-/

public section

open scoped Matrix BigOperators RealInnerProductSpace

namespace Papers.arxiv_2502_13630

/-! ### Section 3 & Appendix A: Regularized Objective, Gradient, Smoothness, Strong Convexity -/

section ObjectiveAndConvexity

variable {n : ℕ}

/-- Shorthand for the linear action of a real `n × n` matrix on `EuclideanSpace ℝ (Fin n)`. -/
@[expose] noncomputable def realMatCLM (A : Matrix (Fin n) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A

/-- Underlying coordinate action of `realMatCLM A` as matrix-vector multiplication `A *ᵥ v`. -/
theorem realMatCLM_apply_ofLp (A : Matrix (Fin n) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    (realMatCLM A v).ofLp = A *ᵥ v.ofLp :=
  Matrix.ofLp_toEuclideanCLM A v

/-- Composition of `realMatCLM` actions corresponds to matrix multiplication. -/
theorem realMatCLM_mul_apply (A B : Matrix (Fin n) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    realMatCLM A (realMatCLM B v) = realMatCLM (A * B) v := by
  apply WithLp.ofLp_injective (p := 2)
  rw [realMatCLM_apply_ofLp, realMatCLM_apply_ofLp, realMatCLM_apply_ofLp, Matrix.mulVec_mulVec]

/-- Coordinatewise action of a diagonal matrix under `realMatCLM`. -/
theorem realMatCLM_diagonal_apply (d : Fin n → ℝ) (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (realMatCLM (Matrix.diagonal d) v).ofLp i = d i * v.ofLp i := by
  rw [realMatCLM_apply_ofLp, Matrix.mulVec_diagonal]

/-- Regularized objective `f(x) = (1/2) ‖x‖² + (1/2) ‖A x - b‖²`
(Section 3, Equation `eqn: gradient`, line 224). -/
@[expose] noncomputable def ridgeObjective (A : Matrix (Fin n) (Fin n) ℝ)
    (b x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ‖x‖ ^ 2 + (1 / 2 : ℝ) * ‖realMatCLM A x - b‖ ^ 2

/-- Analytical gradient `∇f(x) = (I + Aᵀ A) x - Aᵀ b`
(Section 3, Equation `eqn: analyticalgradient`, lines 246–247). -/
@[expose] noncomputable def ridgeGrad (A : Matrix (Fin n) (Fin n) ℝ)
    (b x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  realMatCLM (1 + Aᵀ * A) x - realMatCLM Aᵀ b

/-- Hessian matrix `∇²f(x) = I + Aᵀ A` (Appendix A, line 546). -/
@[expose] def ridgeHessian (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 + Aᵀ * A

/-- Hessian of a diagonal matrix `diag(d)` is `diag(1 + d_i²)`. -/
theorem ridgeHessian_diagonal (d : Fin n → ℝ) :
    ridgeHessian (Matrix.diagonal d) = Matrix.diagonal (fun i => 1 + d i ^ 2) := by
  unfold ridgeHessian
  rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij; simp [sq]
  · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]

/-- Coordinatewise gradient of `ridgeObjective` for a diagonal matrix `diag(d)`. -/
theorem ridgeGrad_diagonal_apply (d : Fin n → ℝ)
    (b x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (ridgeGrad (Matrix.diagonal d) b x).ofLp i = (1 + d i ^ 2) * x.ofLp i - d i * b.ofLp i := by
  have hH : 1 + (Matrix.diagonal d)ᵀ * Matrix.diagonal d =
      Matrix.diagonal (fun j => 1 + d j ^ 2) := ridgeHessian_diagonal d
  unfold ridgeGrad
  rw [hH, Matrix.diagonal_transpose]
  simp only [WithLp.ofLp_sub, Pi.sub_apply, realMatCLM_diagonal_apply]

/-- Adjoint relation `⟪A x, y⟫ = ⟪x, Aᵀ y⟫` in `EuclideanSpace ℝ (Fin n)`. -/
theorem inner_realMatCLM_left (A : Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪realMatCLM A x, y⟫ = ⟪x, realMatCLM Aᵀ y⟫ := by
  rw [real_inner_comm, realMatCLM, realMatCLM, Matrix.inner_toEuclideanCLM,
    Matrix.inner_toEuclideanCLM]
  simp [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]

/-- Expansion of `f(x)` for a unit vector `b` (Section 3, Equations 5–6, lines 228–229):
`f(x) = (1/2) ‖x‖² + (1/2) ‖A x‖² - ⟪b, A x⟫ + 1/2`. -/
theorem ridgeObjective_expand (A : Matrix (Fin n) (Fin n) ℝ)
    {b : EuclideanSpace ℝ (Fin n)} (hb : ‖b‖ = 1) (x : EuclideanSpace ℝ (Fin n)) :
    ridgeObjective A b x =
      (1 / 2 : ℝ) * ‖x‖ ^ 2 + (1 / 2 : ℝ) * ‖realMatCLM A x‖ ^ 2 -
        ⟪b, realMatCLM A x⟫ + 1 / 2 := by
  unfold ridgeObjective
  rw [norm_sub_sq_real, hb, one_pow, real_inner_comm (realMatCLM A x) b]
  ring

/-- Exact quadratic Taylor identity for `ridgeObjective A b`:
`f(x) = f(y) + ⟪∇f(y), x - y⟫ + (1/2) (‖x - y‖² + ‖A (x - y)‖²)`. -/
theorem ridgeObjective_taylor (A : Matrix (Fin n) (Fin n) ℝ)
    (b x y : EuclideanSpace ℝ (Fin n)) :
    ridgeObjective A b x =
      ridgeObjective A b y + ⟪ridgeGrad A b y, x - y⟫ +
        (1 / 2 : ℝ) * (‖x - y‖ ^ 2 + ‖realMatCLM A (x - y)‖ ^ 2) := by
  set d := x - y
  have hx : x = y + d := by simp [d]
  have hAx : realMatCLM A x - b = (realMatCLM A y - b) + realMatCLM A d := by
    rw [hx, map_add]; abel
  have h1 : ‖x‖ ^ 2 = ‖y‖ ^ 2 + 2 * ⟪y, d⟫ + ‖d‖ ^ 2 := by
    rw [hx, norm_add_sq_real]
  have h2 : ‖realMatCLM A x - b‖ ^ 2 =
      ‖realMatCLM A y - b‖ ^ 2 + 2 * ⟪realMatCLM A y - b, realMatCLM A d⟫ +
        ‖realMatCLM A d‖ ^ 2 := by
    rw [hAx, norm_add_sq_real]
  have hgrad : ⟪ridgeGrad A b y, d⟫ = ⟪y, d⟫ + ⟪realMatCLM A y - b, realMatCLM A d⟫ := by
    have hlin : ridgeGrad A b y = y + realMatCLM Aᵀ (realMatCLM A y - b) := by
      unfold ridgeGrad realMatCLM
      rw [map_add, map_one, map_mul, map_sub]
      simp only [add_apply, one_apply_eq_self, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.comp_apply]
      abel
    rw [hlin, inner_add_left, inner_realMatCLM_left, Matrix.transpose_transpose]
  unfold ridgeObjective
  rw [h1, h2, hgrad]
  ring

/-- The analytical gradient `ridgeGrad A b x` is the exact Fréchet gradient of
`ridgeObjective A b` at every `x` (Section 3, Equation `eqn: analyticalgradient`). -/
theorem hasGradientAt_ridgeObjective (A : Matrix (Fin n) (Fin n) ℝ)
    (b x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (ridgeObjective A b) (ridgeGrad A b x) x := by
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  set L : ℝ := 1 + ‖realMatCLM A‖ ^ 2
  have hL_pos : 0 < L := by positivity
  rw [Metric.eventually_nhds_iff]
  refine ⟨2 * c / L, by positivity, fun h hh => ?_⟩
  rw [dist_zero_right] at hh
  have htay := ridgeObjective_taylor A b (x + h) x
  have hsub : x + h - x = h := add_sub_cancel_left x h
  rw [hsub] at htay
  have hdiff : ridgeObjective A b (x + h) - ridgeObjective A b x -
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (ridgeGrad A b x) h =
      (1 / 2 : ℝ) * (‖h‖ ^ 2 + ‖realMatCLM A h‖ ^ 2) := by
    rw [InnerProductSpace.toDual_apply_apply, htay]
    ring
  rw [hdiff, Real.norm_of_nonneg (by positivity)]
  have hAh : ‖realMatCLM A h‖ ^ 2 ≤ ‖realMatCLM A‖ ^ 2 * ‖h‖ ^ 2 := by
    have hle := ContinuousLinearMap.le_opNorm (realMatCLM A) h
    simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hbd : (1 / 2 : ℝ) * (‖h‖ ^ 2 + ‖realMatCLM A h‖ ^ 2) ≤ (L / 2) * ‖h‖ ^ 2 := by
    dsimp [L]; nlinarith
  have hLh : (L / 2) * ‖h‖ ≤ c := by
    have h1 := mul_le_mul_of_nonneg_left hh.le (by linarith : 0 ≤ L / 2)
    have h2 : L / 2 * (2 * c / L) = c := by field_simp [hL_pos.ne']
    linarith
  calc (1 / 2 : ℝ) * (‖h‖ ^ 2 + ‖realMatCLM A h‖ ^ 2)
      ≤ (L / 2) * ‖h‖ ^ 2 := hbd
    _ = ((L / 2) * ‖h‖) * ‖h‖ := by ring
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hLh (norm_nonneg h)

/-- **Appendix A (`sec: strongconvexity`, lines 543–552)**: `ridgeGrad A b` is `L`-Lipschitz
with `L = 1 + ‖A‖² = 1 + σ_max²(A)`. -/
theorem ridgeGrad_lipschitz (A : Matrix (Fin n) (Fin n) ℝ)
    (b x y : EuclideanSpace ℝ (Fin n)) :
    ‖ridgeGrad A b x - ridgeGrad A b y‖ ≤ (1 + ‖realMatCLM A‖ ^ 2) * ‖x - y‖ := by
  have hdiff : ridgeGrad A b x - ridgeGrad A b y = realMatCLM (1 + Aᵀ * A) (x - y) := by
    unfold ridgeGrad
    rw [map_sub]
    abel
  rw [hdiff]
  have hop : ‖realMatCLM (1 + Aᵀ * A)‖ ≤ 1 + ‖realMatCLM A‖ ^ 2 := by
    unfold realMatCLM
    rw [map_add, map_one, map_mul]
    calc
      ‖(1 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) +
          Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Aᵀ *
            Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A‖
          ≤ ‖(1 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ +
            ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Aᵀ *
              Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A‖ := norm_add_le _ _
      _ ≤ 1 + ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Aᵀ‖ *
            ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A‖ := by
              have h1 : ‖(1 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ ≤ 1 :=
                ContinuousLinearMap.norm_id_le
              have h2 : ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Aᵀ *
                  Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A‖ ≤
                  ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Aᵀ‖ *
                    ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A‖ :=
                norm_mul_le _ _
              linarith
      _ = 1 + ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A‖ ^ 2 := by
            have hT : ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Aᵀ‖ =
                ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A‖ := by
              have hstar : Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Aᵀ =
                  star (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A) := by
                rw [← map_star]; rfl
              rw [hstar, norm_star]
            rw [hT, sq]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right hop (norm_nonneg _))

/-- **Appendix A (`sec: strongconvexity`, lines 541 and 553–557)**: gradient strong-convexity
inequality with `μ = 1 + σ_min²` whenever `σ_min ‖v‖ ≤ ‖A v‖` for all `v`. -/
theorem ridgeObjective_strongConvex_grad (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) {σ_min : ℝ} (hσ_nonneg : 0 ≤ σ_min)
    (hσ : ∀ v : EuclideanSpace ℝ (Fin n), σ_min * ‖v‖ ≤ ‖realMatCLM A v‖)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ridgeObjective A b y + ⟪ridgeGrad A b y, x - y⟫ +
      ((1 + σ_min ^ 2) / 2) * ‖x - y‖ ^ 2 ≤ ridgeObjective A b x := by
  rw [ridgeObjective_taylor A b x y]
  have hAv : (σ_min * ‖x - y‖) ^ 2 ≤ ‖realMatCLM A (x - y)‖ ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hσ_nonneg (norm_nonneg _)) (hσ (x - y)) 2
  rw [mul_pow] at hAv
  linarith

/-- **Appendix A (`sec: strongconvexity`)** in Mathlib's canonical `StrongConvexOn` predicate:
`ridgeObjective A b` is `(1 + σ_min²)`-strongly convex on `Set.univ`. -/
theorem ridgeObjective_strongConvexOn (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) {σ_min : ℝ} (hσ_nonneg : 0 ≤ σ_min)
    (hσ : ∀ v : EuclideanSpace ℝ (Fin n), σ_min * ‖v‖ ≤ ‖realMatCLM A v‖) :
    StrongConvexOn Set.univ (1 + σ_min ^ 2) (ridgeObjective A b) := by
  refine ⟨convex_univ, fun x _ y _ t u ht hu htu => ?_⟩
  set z := t • x + u • y
  have h1 := ridgeObjective_strongConvex_grad A b hσ_nonneg hσ x z
  have h2 := ridgeObjective_strongConvex_grad A b hσ_nonneg hσ y z
  have hlin : t * ⟪ridgeGrad A b z, x - z⟫ + u * ⟪ridgeGrad A b z, y - z⟫ = 0 := by
    have hvec : t • (x - z) + u • (y - z) = 0 := by
      have : t • (x - z) + u • (y - z) = (t • x + u • y) - (t + u) • z := by
        simp [smul_sub, add_smul]; abel
      rw [this, htu, one_smul]
      exact sub_self z
    calc
      t * ⟪ridgeGrad A b z, x - z⟫ + u * ⟪ridgeGrad A b z, y - z⟫
          = ⟪ridgeGrad A b z, t • (x - z) + u • (y - z)⟫ := by
              rw [inner_add_right, inner_smul_right, inner_smul_right]
      _ = 0 := by rw [hvec, inner_zero_right]
  have hdx : x - z = u • (x - y) := by
    have : x - (t • x + u • y) = (1 - t) • x - u • y := by
      rw [sub_smul, one_smul]; abel
    have h1t : 1 - t = u := by linarith
    rw [show x - z = x - (t • x + u • y) from rfl, this, h1t, smul_sub]
  have hdy : y - z = (-t) • (x - y) := by
    have : y - (t • x + u • y) = (1 - u) • y - t • x := by
      rw [sub_smul, one_smul]; abel
    have h1u : 1 - u = t := by linarith
    rw [show y - z = y - (t • x + u • y) from rfl, this, h1u, neg_smul, smul_sub]; abel
  have hnorm : t * ‖x - z‖ ^ 2 + u * ‖y - z‖ ^ 2 = t * u * ‖x - y‖ ^ 2 := by
    rw [hdx, hdy, norm_smul, norm_smul, Real.norm_of_nonneg hu, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg ht]
    have : t * (u * ‖x - y‖) ^ 2 + u * (t * ‖x - y‖) ^ 2 = (t + u) * t * u * ‖x - y‖ ^ 2 := by
      ring
    rw [this, htu, one_mul]
  have hcomb : t * (ridgeObjective A b z + ⟪ridgeGrad A b z, x - z⟫ +
      ((1 + σ_min ^ 2) / 2) * ‖x - z‖ ^ 2) +
      u * (ridgeObjective A b z + ⟪ridgeGrad A b z, y - z⟫ +
        ((1 + σ_min ^ 2) / 2) * ‖y - z‖ ^ 2) ≤
      t * ridgeObjective A b x + u * ridgeObjective A b y :=
    add_le_add (mul_le_mul_of_nonneg_left h1 ht) (mul_le_mul_of_nonneg_left h2 hu)
  have hsimp : t * (ridgeObjective A b z + ⟪ridgeGrad A b z, x - z⟫ +
      ((1 + σ_min ^ 2) / 2) * ‖x - z‖ ^ 2) +
      u * (ridgeObjective A b z + ⟪ridgeGrad A b z, y - z⟫ +
        ((1 + σ_min ^ 2) / 2) * ‖y - z‖ ^ 2) =
      ridgeObjective A b z + ((1 + σ_min ^ 2) / 2) * (t * u * ‖x - y‖ ^ 2) := by
    calc
      t * (ridgeObjective A b z + ⟪ridgeGrad A b z, x - z⟫ +
          ((1 + σ_min ^ 2) / 2) * ‖x - z‖ ^ 2) +
        u * (ridgeObjective A b z + ⟪ridgeGrad A b z, y - z⟫ +
          ((1 + σ_min ^ 2) / 2) * ‖y - z‖ ^ 2)
          = (t + u) * ridgeObjective A b z +
              (t * ⟪ridgeGrad A b z, x - z⟫ + u * ⟪ridgeGrad A b z, y - z⟫) +
              ((1 + σ_min ^ 2) / 2) * (t * ‖x - z‖ ^ 2 + u * ‖y - z‖ ^ 2) := by ring
      _ = ridgeObjective A b z + ((1 + σ_min ^ 2) / 2) * (t * u * ‖x - y‖ ^ 2) := by
            rw [htu, one_mul, hlin, add_zero, hnorm]
  rw [hsimp] at hcomb
  simp only [smul_eq_mul]
  linarith

/-- The Hessian `I + Aᵀ A` is positive definite for every real `n × n` matrix `A`. -/
theorem ridgeHessian_posDef (A : Matrix (Fin n) (Fin n) ℝ) : (ridgeHessian A).PosDef := by
  have h1 : (1 : Matrix (Fin n) (Fin n) ℝ).PosDef := Matrix.PosDef.one
  have h2 : (Aᵀ * A).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
  exact h1.add_posSemidef h2

/-- The Hessian `I + Aᵀ A` has invertible determinant for every real `n × n` matrix `A`. -/
theorem ridgeHessian_isUnit_det (A : Matrix (Fin n) (Fin n) ℝ) :
    IsUnit (ridgeHessian A).det :=
  (ridgeHessian_posDef A).det_pos.ne'.isUnit

/-- The unique global minimizer `x* = (I + Aᵀ A)⁻¹ Aᵀ b` of `ridgeObjective A b`. -/
@[expose] noncomputable def ridgeMinimizer (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  realMatCLM ((ridgeHessian A)⁻¹ * Aᵀ) b

/-- Coordinatewise closed form of `ridgeMinimizer` for a diagonal matrix `diag(d)`. -/
theorem ridgeMinimizer_diagonal_apply (d : Fin n → ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (ridgeMinimizer (Matrix.diagonal d) b).ofLp i = (1 + d i ^ 2)⁻¹ * d i * b.ofLp i := by
  have hHinv : (ridgeHessian (Matrix.diagonal d))⁻¹ =
      Matrix.diagonal (fun j => (1 + d j ^ 2)⁻¹) := by
    rw [ridgeHessian_diagonal]
    have hmul : Matrix.diagonal (fun j => 1 + d j ^ 2) *
        Matrix.diagonal (fun j => (1 + d j ^ 2)⁻¹) = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      ext a b'
      by_cases hab : a = b'
      · subst hab; simp [mul_inv_cancel₀ (by positivity : (1 + d a ^ 2 : ℝ) ≠ 0)]
      · simp [Matrix.diagonal_apply_ne _ hab, Matrix.one_apply_ne hab]
    have hleft := Matrix.nonsing_inv_mul _ (ridgeHessian_isUnit_det (Matrix.diagonal d))
    rw [ridgeHessian_diagonal] at hleft
    calc (Matrix.diagonal (fun j => 1 + d j ^ 2))⁻¹
        = (Matrix.diagonal (fun j => 1 + d j ^ 2))⁻¹ *
            (Matrix.diagonal (fun j => 1 + d j ^ 2) *
              Matrix.diagonal (fun j => (1 + d j ^ 2)⁻¹)) := by rw [hmul, Matrix.mul_one]
      _ = ((Matrix.diagonal (fun j => 1 + d j ^ 2))⁻¹ *
            Matrix.diagonal (fun j => 1 + d j ^ 2)) *
            Matrix.diagonal (fun j => (1 + d j ^ 2)⁻¹) := by rw [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun j => (1 + d j ^ 2)⁻¹) := by rw [hleft, one_mul]
  unfold ridgeMinimizer
  rw [hHinv, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, realMatCLM_diagonal_apply]

/-- The gradient of `ridgeObjective A b` vanishes at `ridgeMinimizer A b`. -/
theorem ridgeGrad_ridgeMinimizer (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) :
    ridgeGrad A b (ridgeMinimizer A b) = 0 := by
  unfold ridgeGrad ridgeMinimizer realMatCLM
  have hmul_app :
      Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (1 + Aᵀ * A)
          (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) ((ridgeHessian A)⁻¹ * Aᵀ) b) =
        Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
          ((1 + Aᵀ * A) * ((ridgeHessian A)⁻¹ * Aᵀ)) b := by
    apply WithLp.ofLp_injective (p := 2)
    simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_mulVec]
  rw [hmul_app, ← Matrix.mul_assoc]
  have hmul : (1 + Aᵀ * A) * (ridgeHessian A)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (ridgeHessian A) (ridgeHessian_isUnit_det A)
  rw [hmul, one_mul, sub_self]

/-- `ridgeMinimizer A b` is the unique global minimizer of `ridgeObjective A b` on `ℝ^n`. -/
theorem ridgeObjective_minimizer_unique (A : Matrix (Fin n) (Fin n) ℝ)
    (b x : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (ridgeObjective A b) Set.univ x ↔ x = ridgeMinimizer A b := by
  constructor
  · intro hmin
    have hle : ridgeObjective A b x ≤ ridgeObjective A b (ridgeMinimizer A b) :=
      hmin (Set.mem_univ _)
    have hge := ridgeObjective_taylor A b x (ridgeMinimizer A b)
    rw [ridgeGrad_ridgeMinimizer, inner_zero_left, add_zero] at hge
    have hsq : ‖x - ridgeMinimizer A b‖ ^ 2 ≤ 0 := by
      have : 0 ≤ ‖realMatCLM A (x - ridgeMinimizer A b)‖ ^ 2 := sq_nonneg _
      linarith
    have hnorm0 : ‖x - ridgeMinimizer A b‖ = 0 :=
      sq_eq_zero_iff.1 (le_antisymm hsq (sq_nonneg _))
    exact sub_eq_zero.1 (norm_eq_zero.1 hnorm0)
  · rintro rfl y _
    change ridgeObjective A b (ridgeMinimizer A b) ≤ ridgeObjective A b y
    rw [ridgeObjective_taylor A b y (ridgeMinimizer A b), ridgeGrad_ridgeMinimizer,
      inner_zero_left, add_zero]
    have : 0 ≤ ‖y - ridgeMinimizer A b‖ ^ 2 + ‖realMatCLM A (y - ridgeMinimizer A b)‖ ^ 2 :=
      add_nonneg (sq_nonneg _) (sq_nonneg _)
    linarith

/-! ### Gradient Descent Iteration and Linear Convergence to `ridgeMinimizer` -/

/-- Gradient descent iteration `x_{t+1} = x_t - η ∇f(x_t)` (Section 3, line 233). -/
@[expose] noncomputable def gdIter (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (η : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x₀
  | t + 1 => gdIter A b η x₀ t - η • ridgeGrad A b (gdIter A b η x₀ t)

@[simp]
theorem gdIter_zero (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n))
    (η : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    gdIter A b η x₀ 0 = x₀ :=
  rfl

@[simp]
theorem gdIter_succ (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n))
    (η : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    gdIter A b η x₀ (t + 1) = gdIter A b η x₀ t - η • ridgeGrad A b (gdIter A b η x₀ t) :=
  rfl

/-- One-step contraction of gradient descent on `ridgeObjective A b` towards `ridgeMinimizer A b`
for step size `0 ≤ η` with `η (1 + ‖A‖²) ≤ 1` (Section 3, line 235). -/
theorem gdIter_step_contraction (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) {η σ_min : ℝ} (hη : 0 ≤ η)
    (hηL : η * (1 + ‖realMatCLM A‖ ^ 2) ≤ 1) (hσ_nonneg : 0 ≤ σ_min)
    (hσ : ∀ v : EuclideanSpace ℝ (Fin n), σ_min * ‖v‖ ≤ ‖realMatCLM A v‖)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖(x - η • ridgeGrad A b x) - ridgeMinimizer A b‖ ≤
      (1 - η * (1 + σ_min ^ 2)) * ‖x - ridgeMinimizer A b‖ := by
  set xstar := ridgeMinimizer A b
  set d := x - xstar
  have hgd : ridgeGrad A b x = realMatCLM (ridgeHessian A) d := by
    have h0 := ridgeGrad_ridgeMinimizer A b
    have hsub : ridgeGrad A b x - ridgeGrad A b xstar = realMatCLM (ridgeHessian A) d := by
      unfold ridgeGrad ridgeHessian
      rw [map_sub]
      abel
    rwa [h0, sub_zero] at hsub
  have hstep : (x - η • ridgeGrad A b x) - xstar = d - η • realMatCLM (ridgeHessian A) d := by
    rw [hgd]; dsimp [d]; abel
  rw [hstep]
  by_cases hd0 : d = 0
  · simp [hd0]
  have hσ_le_L : σ_min ≤ ‖realMatCLM A‖ :=
    le_of_mul_le_mul_right ((hσ d).trans (ContinuousLinearMap.le_opNorm _ _)) (norm_pos_iff.2 hd0)
  have h1m_nonneg : 0 ≤ 1 - η * (1 + σ_min ^ 2) := by
    have hsq : σ_min ^ 2 ≤ ‖realMatCLM A‖ ^ 2 := pow_le_pow_left₀ hσ_nonneg hσ_le_L 2
    have : η * (1 + σ_min ^ 2) ≤ η * (1 + ‖realMatCLM A‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hη
    linarith
  have hH_herm : (ridgeHessian A).IsHermitian := (ridgeHessian_posDef A).isHermitian
  let eb := hH_herm.eigenvectorBasis
  let ev := hH_herm.eigenvalues
  have hH_eb : ∀ i : Fin n, realMatCLM (ridgeHessian A) (eb i) = ev i • eb i := by
    intro i
    apply WithLp.ofLp_injective (p := 2)
    rw [realMatCLM, Matrix.ofLp_toEuclideanCLM]
    simpa [eb, ev] using hH_herm.mulVec_eigenvectorBasis i
  have hH_symm : (ridgeHessian A)ᵀ = ridgeHessian A := hH_herm
  have hrepr_H : ∀ i : Fin n, eb.repr (realMatCLM (ridgeHessian A) d) i = ev i * eb.repr d i := by
    intro i
    rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply,
      real_inner_comm (realMatCLM (ridgeHessian A) d) (eb i), inner_realMatCLM_left,
      hH_symm, hH_eb i, inner_smul_right, real_inner_comm]
  have hev_bounds : ∀ i : Fin n, 1 + σ_min ^ 2 ≤ ev i ∧ ev i ≤ 1 + ‖realMatCLM A‖ ^ 2 := by
    intro i
    have hnorm1 : ‖eb i‖ = 1 := eb.orthonormal.1 i
    have hquad : ⟪eb i, realMatCLM (ridgeHessian A) (eb i)⟫ =
        ‖eb i‖ ^ 2 + ‖realMatCLM A (eb i)‖ ^ 2 := by
      have hHd_eq : realMatCLM (ridgeHessian A) (eb i) =
          eb i + realMatCLM Aᵀ (realMatCLM A (eb i)) := by
        unfold ridgeHessian realMatCLM
        rw [map_add, map_one, map_mul]
        simp
      rw [hHd_eq, inner_add_right, real_inner_self_eq_norm_sq, ← inner_realMatCLM_left,
        real_inner_self_eq_norm_sq]
    have hev_eq : ev i = 1 + ‖realMatCLM A (eb i)‖ ^ 2 := by
      have h1 : ⟪eb i, realMatCLM (ridgeHessian A) (eb i)⟫ = ev i := by
        rw [hH_eb i, inner_smul_right, real_inner_self_eq_norm_sq, hnorm1, one_pow, mul_one]
      rw [← h1, hquad, hnorm1, one_pow]
    rw [hev_eq]
    constructor
    · have h1 : σ_min ≤ ‖realMatCLM A (eb i)‖ := by
        simpa [hnorm1] using hσ (eb i)
      have h2 : σ_min ^ 2 ≤ ‖realMatCLM A (eb i)‖ ^ 2 := pow_le_pow_left₀ hσ_nonneg h1 2
      linarith
    · have h1 : ‖realMatCLM A (eb i)‖ ≤ ‖realMatCLM A‖ := by
        simpa [hnorm1] using ContinuousLinearMap.le_opNorm (realMatCLM A) (eb i)
      have h2 : ‖realMatCLM A (eb i)‖ ^ 2 ≤ ‖realMatCLM A‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      linarith
  have hsq : ‖d - η • realMatCLM (ridgeHessian A) d‖ ^ 2 ≤
      ((1 - η * (1 + σ_min ^ 2)) * ‖d‖) ^ 2 := by
    rw [← eb.repr.norm_map, ← eb.repr.norm_map d, mul_pow,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hcoord : (eb.repr (d - η • realMatCLM (ridgeHessian A) d)).ofLp i =
        (1 - η * ev i) * (eb.repr d).ofLp i := by
      rw [map_sub, map_smul]
      change (eb.repr d) i - η * (eb.repr (realMatCLM (ridgeHessian A) d)) i =
        (1 - η * ev i) * (eb.repr d) i
      rw [hrepr_H i]
      ring
    rw [hcoord, Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs, mul_pow]
    have hbi := hev_bounds i
    have hfac_nn : 0 ≤ 1 - η * ev i := by
      have : η * ev i ≤ η * (1 + ‖realMatCLM A‖ ^ 2) := mul_le_mul_of_nonneg_left hbi.2 hη
      linarith
    have hfac_le : 1 - η * ev i ≤ 1 - η * (1 + σ_min ^ 2) := by
      have : η * (1 + σ_min ^ 2) ≤ η * ev i := mul_le_mul_of_nonneg_left hbi.1 hη
      linarith
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hfac_nn hfac_le 2) (sq_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg h1m_nonneg (norm_nonneg _))).1 hsq

/-- Linear (geometric) convergence of gradient descent `gdIter` to `ridgeMinimizer A b`
(Section 3, line 235; Appendix A). -/
theorem gdIter_linear_convergence (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) {η σ_min : ℝ} (hη : 0 ≤ η)
    (hηL : η * (1 + ‖realMatCLM A‖ ^ 2) ≤ 1) (hσ_nonneg : 0 ≤ σ_min)
    (hσ : ∀ v : EuclideanSpace ℝ (Fin n), σ_min * ‖v‖ ≤ ‖realMatCLM A v‖)
    (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    ‖gdIter A b η x₀ t - ridgeMinimizer A b‖ ≤
      (1 - η * (1 + σ_min ^ 2)) ^ t * ‖x₀ - ridgeMinimizer A b‖ := by
  by_cases hx0 : x₀ - ridgeMinimizer A b = 0
  · have heq : ∀ k : ℕ, gdIter A b η x₀ k = ridgeMinimizer A b := by
      intro k
      induction k with
      | zero => exact sub_eq_zero.1 hx0
      | succ k ih =>
        simp [gdIter_succ, ih, ridgeGrad_ridgeMinimizer]
    simp [heq t, hx0]
  have hσ_le_L : σ_min ≤ ‖realMatCLM A‖ :=
    le_of_mul_le_mul_right ((hσ _).trans (ContinuousLinearMap.le_opNorm _ _)) (norm_pos_iff.2 hx0)
  have h1m_nonneg : 0 ≤ 1 - η * (1 + σ_min ^ 2) := by
    have hsq : σ_min ^ 2 ≤ ‖realMatCLM A‖ ^ 2 := pow_le_pow_left₀ hσ_nonneg hσ_le_L 2
    have : η * (1 + σ_min ^ 2) ≤ η * (1 + ‖realMatCLM A‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hη
    linarith
  induction t with
  | zero => simp
  | succ t ih =>
    calc ‖gdIter A b η x₀ (t + 1) - ridgeMinimizer A b‖
        ≤ (1 - η * (1 + σ_min ^ 2)) * ‖gdIter A b η x₀ t - ridgeMinimizer A b‖ :=
          gdIter_step_contraction A b hη hηL hσ_nonneg hσ (gdIter A b η x₀ t)
      _ ≤ (1 - η * (1 + σ_min ^ 2)) *
            ((1 - η * (1 + σ_min ^ 2)) ^ t * ‖x₀ - ridgeMinimizer A b‖) :=
          mul_le_mul_of_nonneg_left ih h1m_nonneg
      _ = (1 - η * (1 + σ_min ^ 2)) ^ (t + 1) * ‖x₀ - ridgeMinimizer A b‖ := by
          rw [← mul_assoc, ← pow_succ']

end ObjectiveAndConvexity

/-! ### Section 3: Density-Operator Representation and Post-Selection -/

section DensityOperatorRecurrence

variable {n : ℕ}

/-- Real rank-one outer product `u vᵀ` as an `n × n` matrix. -/
@[expose] def realRankOne (u v : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.vecMulVec u.ofLp v.ofLp

@[simp]
theorem realRankOne_apply (u v : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    realRankOne u v i j = u.ofLp i * v.ofLp j :=
  rfl

private theorem realRankOne_add_left (u₁ u₂ v : EuclideanSpace ℝ (Fin n)) :
    realRankOne (u₁ + u₂) v = realRankOne u₁ v + realRankOne u₂ v := by
  ext i j; simp only [realRankOne_apply, Matrix.add_apply, WithLp.ofLp_add, Pi.add_apply]; ring

private theorem realRankOne_sub_left (u₁ u₂ v : EuclideanSpace ℝ (Fin n)) :
    realRankOne (u₁ - u₂) v = realRankOne u₁ v - realRankOne u₂ v := by
  ext i j; simp only [realRankOne_apply, Matrix.sub_apply, WithLp.ofLp_sub, Pi.sub_apply]; ring

private theorem realRankOne_sub_right (u v₁ v₂ : EuclideanSpace ℝ (Fin n)) :
    realRankOne u (v₁ - v₂) = realRankOne u v₁ - realRankOne u v₂ := by
  ext i j; simp only [realRankOne_apply, Matrix.sub_apply, WithLp.ofLp_sub, Pi.sub_apply]; ring

private theorem realRankOne_smul_left (c : ℝ) (u v : EuclideanSpace ℝ (Fin n)) :
    realRankOne (c • u) v = c • realRankOne u v := by
  ext i j; simp only [realRankOne_apply, Matrix.smul_apply, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul]; ring

private theorem realRankOne_smul_right (c : ℝ) (u v : EuclideanSpace ℝ (Fin n)) :
    realRankOne u (c • v) = c • realRankOne u v := by
  ext i j; simp only [realRankOne_apply, Matrix.smul_apply, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul]; ring

private theorem realRankOne_mul_matrix (u v : EuclideanSpace ℝ (Fin n))
    (M : Matrix (Fin n) (Fin n) ℝ) :
    realRankOne u (realMatCLM Mᵀ v) = realRankOne u v * M := by
  ext i j
  simp only [realRankOne_apply, Matrix.mul_apply, realMatCLM, Matrix.ofLp_toEuclideanCLM,
    Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private theorem matrix_mul_realRankOne (M : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    realRankOne (realMatCLM M u) v = M * realRankOne u v := by
  ext i j
  simp only [realRankOne_apply, Matrix.mul_apply, realMatCLM, Matrix.ofLp_toEuclideanCLM,
    Matrix.mulVec, dotProduct]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private theorem realRankOne_mul_realRankOne (u₁ v₁ u₂ v₂ : EuclideanSpace ℝ (Fin n)) :
    realRankOne u₁ v₁ * realRankOne u₂ v₂ = ⟪v₁, u₂⟫ • realRankOne u₁ v₂ := by
  ext i j
  simp only [Matrix.mul_apply, realRankOne_apply, Matrix.smul_apply, smul_eq_mul,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  calc ∑ k : Fin n, u₁.ofLp i * v₁.ofLp k * (u₂.ofLp k * v₂.ofLp j)
      = (∑ k : Fin n, v₁.ofLp k * u₂.ofLp k) * (u₁.ofLp i * v₂.ofLp j) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          ring
    _ = (∑ k : Fin n, u₂.ofLp k * v₁.ofLp k) * (u₁.ofLp i * v₂.ofLp j) := by
          congr 1; refine Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- **Section 3, Equations 8–13 (`eqn: gradientstep`, `main.tex:253-262`)**: exact algebraic
expansion of the rank-one gradient-descent step `(x - η ∇f(x))(x - η ∇f(x))ᵀ`. -/
theorem rankOne_gd_step_expand (A : Matrix (Fin n) (Fin n) ℝ)
    (b x : EuclideanSpace ℝ (Fin n)) (η : ℝ) :
    realRankOne (x - η • ridgeGrad A b x) (x - η • ridgeGrad A b x) =
      realRankOne x x -
        η • (realRankOne x x * ridgeHessian A - realRankOne x b * A) -
        η • (ridgeHessian A * realRankOne x x - Aᵀ * realRankOne b x) +
        η ^ 2 • (ridgeHessian A * realRankOne x x * ridgeHessian A -
          ridgeHessian A * realRankOne x b * A -
          Aᵀ * realRankOne b x * ridgeHessian A +
          Aᵀ * realRankOne b b * A) := by
  set H := ridgeHessian A
  have hHt : Hᵀ = H := (ridgeHessian_posDef A).isHermitian
  have hg : ridgeGrad A b x = realMatCLM H x - realMatCLM Aᵀ b := rfl
  have hH_right : ∀ u v : EuclideanSpace ℝ (Fin n),
      realRankOne u (realMatCLM H v) = realRankOne u v * H := by
    intro u v
    have h := realRankOne_mul_matrix u v H
    rwa [hHt] at h
  have hxg : realRankOne x (ridgeGrad A b x) = realRankOne x x * H - realRankOne x b * A := by
    rw [hg, realRankOne_sub_right, hH_right, realRankOne_mul_matrix]
  have hgx : realRankOne (ridgeGrad A b x) x = H * realRankOne x x - Aᵀ * realRankOne b x := by
    rw [hg, realRankOne_sub_left, matrix_mul_realRankOne, matrix_mul_realRankOne]
  have hgg : realRankOne (ridgeGrad A b x) (ridgeGrad A b x) =
      H * realRankOne x x * H - H * realRankOne x b * A -
        Aᵀ * realRankOne b x * H + Aᵀ * realRankOne b b * A := by
    rw [hg, realRankOne_sub_left, realRankOne_sub_right, realRankOne_sub_right,
      matrix_mul_realRankOne, matrix_mul_realRankOne, matrix_mul_realRankOne,
      matrix_mul_realRankOne, hH_right, realRankOne_mul_matrix, hH_right,
      realRankOne_mul_matrix, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    abel
  rw [realRankOne_sub_left, realRankOne_sub_right, realRankOne_sub_right,
    realRankOne_smul_right, realRankOne_smul_left, realRankOne_smul_left, realRankOne_smul_right,
    smul_smul, ← sq, hxg, hgx, hgg]
  abel

/-- Cumulative prefix product `∏_{j=0}^{t-1} ⟪b, x_j⟫` appearing in `X_t`
(Section 3, Equation 42, `main.tex:374, 390`). -/
@[expose] noncomputable def innerProdPrefix (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (η : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) : ℝ :=
  ∏ j : Fin t, ⟪b, gdIter A b η x₀ j⟫

theorem innerProdPrefix_zero (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (η : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    innerProdPrefix A b η x₀ 0 = 1 := by
  simp [innerProdPrefix]

theorem innerProdPrefix_succ (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (η : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    innerProdPrefix A b η x₀ (t + 1) =
      innerProdPrefix A b η x₀ t * ⟪b, gdIter A b η x₀ t⟫ := by
  simp [innerProdPrefix, Fin.prod_univ_castSucc]

/-- Scaled density-operator iterate
`X_t = ((∏_{j=0}^{t-1} ⟪b, x_j⟫) / 4^t) x_t x_tᵀ`
(Section 3, Equations 374, 390, 438). -/
@[expose] noncomputable def densityIter (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (η : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (innerProdPrefix A b η x₀ t / (4 : ℝ) ^ t) •
    realRankOne (gdIter A b η x₀ t) (gdIter A b η x₀ t)

/-- **Section 3, Step 4 (`main.tex:358-375, 396-411, 458-461`)**: exact recurrence expressing
`X_{t+1}` as a linear combination of products of `X_t`, `b bᵀ`, `A`, and `ridgeHessian A`. -/
theorem densityIter_step (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (η : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    densityIter A b η x₀ (t + 1) =
      (1 / 4 : ℝ) •
        (⟪b, gdIter A b η x₀ t⟫ • densityIter A b η x₀ t -
          η • (⟪b, gdIter A b η x₀ t⟫ • (densityIter A b η x₀ t * ridgeHessian A) -
            densityIter A b η x₀ t * realRankOne b b * A) -
          η • (⟪b, gdIter A b η x₀ t⟫ • (ridgeHessian A * densityIter A b η x₀ t) -
            Aᵀ * realRankOne b b * densityIter A b η x₀ t) +
          η ^ 2 • (⟪b, gdIter A b η x₀ t⟫ •
              (ridgeHessian A * densityIter A b η x₀ t * ridgeHessian A) -
            ridgeHessian A * densityIter A b η x₀ t * realRankOne b b * A -
            Aᵀ * realRankOne b b * densityIter A b η x₀ t * ridgeHessian A +
            (innerProdPrefix A b η x₀ (t + 1) / (4 : ℝ) ^ t) •
              (Aᵀ * realRankOne b b * A))) := by
  set x := gdIter A b η x₀ t
  set c := innerProdPrefix A b η x₀ t / (4 : ℝ) ^ t
  set s := ⟪b, x⟫
  set H := ridgeHessian A
  have hc_next : innerProdPrefix A b η x₀ (t + 1) / (4 : ℝ) ^ (t + 1) = (1 / 4 : ℝ) * (c * s) := by
    rw [innerProdPrefix_succ, pow_succ]
    dsimp [c, s]
    ring
  have hc_cur : innerProdPrefix A b η x₀ (t + 1) / (4 : ℝ) ^ t = c * s := by
    rw [innerProdPrefix_succ]
    dsimp [c, s]
    ring
  have hX : densityIter A b η x₀ t = c • realRankOne x x := rfl
  have hXbb : densityIter A b η x₀ t * realRankOne b b = (c * s) • realRankOne x b := by
    rw [hX, Matrix.smul_mul, realRankOne_mul_realRankOne, smul_smul, real_inner_comm b x]
  have hbbX : realRankOne b b * densityIter A b η x₀ t = (c * s) • realRankOne b x := by
    rw [hX, Matrix.mul_smul, realRankOne_mul_realRankOne, smul_smul]
  have hlhs : densityIter A b η x₀ (t + 1) =
      (1 / 4 : ℝ) • ((c * s) • realRankOne (x - η • ridgeGrad A b x)
        (x - η • ridgeGrad A b x)) := by
    unfold densityIter
    rw [gdIter_succ, hc_next, smul_smul]
  rw [hlhs, rankOne_gd_step_expand A b x η]
  congr 1
  rw [hc_cur, hXbb]
  have hAtbbX : Aᵀ * realRankOne b b * densityIter A b η x₀ t =
      (c * s) • (Aᵀ * realRankOne b x) := by
    rw [Matrix.mul_assoc, hbbX, Matrix.mul_smul]
  have hHXbb : H * densityIter A b η x₀ t * realRankOne b b =
      (c * s) • (H * realRankOne x b) := by
    rw [Matrix.mul_assoc, hXbb, Matrix.mul_smul]
  rw [hAtbbX, hHXbb, hX]
  have hcs : s * c = c * s := mul_comm s c
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_sub, smul_smul, hcs, mul_assoc]
  dsimp only [H]
  simp only [show c * (s * η) = η * (c * s) by ring,
    show c * (s * η ^ 2) = η ^ 2 * (c * s) by ring]

/-- Embed a real Euclidean vector into `EuclideanSpace ℂ (Fin n)`. -/
@[expose] noncomputable def realToComplexVec (v : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 fun i => (v.ofLp i : ℂ)

/-- Embed a real `n × n` matrix into `Matrix (Fin n) (Fin n) ℂ`. -/
@[expose] def realToComplexMat (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  M.map Complex.ofReal

/-- `realToComplexVec` commutes with real scalar multiplication. -/
theorem realToComplexVec_smul (c : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    realToComplexVec (c • v) = c • realToComplexVec v := by
  apply WithLp.ofLp_injective (p := 2)
  ext i
  simp [realToComplexVec]

/-- `realToComplexVec` preserves Euclidean norm. -/
theorem norm_realToComplexVec (v : EuclideanSpace ℝ (Fin n)) :
    ‖realToComplexVec v‖ = ‖v‖ := by
  have hsq : ‖realToComplexVec v‖ ^ 2 = ‖v‖ ^ 2 := by
    simp [realToComplexVec, EuclideanSpace.norm_sq_eq]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

private theorem realToComplexMat_mul_vec (M : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (realToComplexMat M) (realToComplexVec v) =
      realToComplexVec (realMatCLM M v) := by
  apply WithLp.ofLp_injective (p := 2)
  ext i
  simp [realToComplexMat, realToComplexVec, realMatCLM, Matrix.ofLp_toEuclideanCLM,
    Matrix.mulVec, dotProduct]

/-- `realToComplexVec` preserves inner products (as complexified reals). -/
theorem inner_realToComplexVec (u v : EuclideanSpace ℝ (Fin n)) :
    inner ℂ (realToComplexVec u) (realToComplexVec v) = (⟪u, v⟫ : ℂ) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, realToComplexVec, dotProduct, star_trivial,
    Pi.star_apply, RCLike.star_def, Complex.conj_ofReal, Complex.ofReal_sum, Complex.ofReal_mul]

private theorem realMatCLM_realRankOne (u v w : EuclideanSpace ℝ (Fin n)) :
    realMatCLM (realRankOne u v) w = ⟪v, w⟫ • u := by
  apply WithLp.ofLp_injective (p := 2)
  ext i
  simp only [realMatCLM, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
    realRankOne_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  calc ∑ j : Fin n, u.ofLp i * v.ofLp j * w.ofLp j
      = (∑ j : Fin n, w.ofLp j * v.ofLp j) * u.ofLp i := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by ring

/-- Post-selection success probability `p` after `T` gradient-descent steps
(Section 4, Equation 55, `main.tex:490`; Appendix D, Equation 69, `main.tex:603`). -/
@[expose] noncomputable def successProb (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (η : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (T : ℕ) : ℝ :=
  (innerProdPrefix A b η x₀ (T + 1) / (4 : ℝ) ^ T) ^ 2 * ‖gdIter A b η x₀ T‖ ^ 2

/-- Closed form of `successProb` after one step (`T = 1`). -/
theorem successProb_one (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) (η : ℝ) :
    successProb A b η x₀ 1 =
      (⟪b, x₀⟫ * ⟪b, gdIter A b η x₀ 1⟫ / 4) ^ 2 * ‖gdIter A b η x₀ 1‖ ^ 2 := by
  unfold successProb
  rw [innerProdPrefix_succ, innerProdPrefix_succ, innerProdPrefix_zero, one_mul, gdIter_zero,
    pow_one]

/-- **Section 3–4 Post-Selection Identity (`main.tex:378, 486-490`)**: applying an exact unitary
block encoding `U` of `X_T = densityIter A b η x₀ T` to `|a₀⟩ ⊗ |b⟩` yields
`|a₀⟩ ⊗ ((c_T ⟪b, x_T⟫) • x_T) + |Garbage⟩`, where `|Garbage⟩` vanishes on the `a₀` slice and
the squared norm of the post-selected `a₀` slice equals `successProb A b η x₀ T`. -/
theorem postselect_state_and_prob {α : Type*} [Fintype α] [DecidableEq α]
    {a₀ : α} {U : Matrix (α × Fin n) (α × Fin n) ℂ}
    (A : Matrix (Fin n) (Fin n) ℝ) (b x₀ : EuclideanSpace ℝ (Fin n)) (η : ℝ) (T : ℕ)
    (hU : IsBlockEncoding a₀ U (realToComplexMat (densityIter A b η x₀ T))) :
    ∃ garbage : EuclideanSpace ℂ (α × Fin n),
      let psi := ((innerProdPrefix A b η x₀ (T + 1) / (4 : ℝ) ^ T : ℝ) : ℂ) •
        realToComplexVec (gdIter A b η x₀ T)
      Matrix.toEuclideanCLM (n := α × Fin n) (𝕜 := ℂ) U (ketTensor a₀ (realToComplexVec b)) =
        ketTensor a₀ psi + garbage ∧
      (∀ i : Fin n, garbage.ofLp (a₀, i) = 0) ∧
      inner ℂ garbage (ketTensor a₀ psi) = 0 ∧
      ‖psi‖ ^ 2 = successProb A b η x₀ T := by
  obtain ⟨garbage, hact, hgarb, horth⟩ := blockEncoding_action hU (realToComplexVec b)
  have hpsi : Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)
      (realToComplexMat (densityIter A b η x₀ T)) (realToComplexVec b) =
      ((innerProdPrefix A b η x₀ (T + 1) / (4 : ℝ) ^ T : ℝ) : ℂ) •
        realToComplexVec (gdIter A b η x₀ T) := by
    rw [realToComplexMat_mul_vec]
    have hreal : realMatCLM (densityIter A b η x₀ T) b =
        (innerProdPrefix A b η x₀ (T + 1) / (4 : ℝ) ^ T) • gdIter A b η x₀ T := by
      unfold densityIter
      rw [realMatCLM, map_smul, smul_apply]
      change (innerProdPrefix A b η x₀ T / (4 : ℝ) ^ T) •
        realMatCLM (realRankOne (gdIter A b η x₀ T) (gdIter A b η x₀ T)) b = _
      rw [realMatCLM_realRankOne, smul_smul, innerProdPrefix_succ, real_inner_comm]
      congr 1; ring
    rw [hreal]
    apply WithLp.ofLp_injective (p := 2)
    ext i
    simp [realToComplexVec]
  rw [hpsi] at hact horth
  refine ⟨garbage, hact, hgarb, horth, ?_⟩
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, norm_realToComplexVec]
  rfl

end DensityOperatorRecurrence

/-! ### Appendices B and C: Function-Value and Inner-Product Block-Encoding Overlaps -/

section AppendicesBC

variable {n : ℕ}

/-- **Appendix B (`sec: evaluationfunctionf`, `main.tex:566-575`)**: given an exact unitary block
encoding `U_A` of `A / s` (`s > 0`), applying `U_A` to `|a₀⟩ ⊗ (C • x)` yields
`|a₀⟩ ⊗ ((C / s) • A x)` plus an orthogonal garbage component, with post-selected amplitude
`(|C| / s) ‖A x‖` and overlap `⟨a₀, b | U_A | a₀, C x⟩ = (C / s) ⟪b, A x⟫`. -/
theorem evalF_blockEncoding_norm_and_overlap {α : Type*} [Fintype α] [DecidableEq α]
    {a₀ : α} {U_A : Matrix (α × Fin n) (α × Fin n) ℂ}
    (A : Matrix (Fin n) (Fin n) ℝ) {s : ℝ} (hs : 0 < s)
    (hU : IsBlockEncoding a₀ U_A ((1 / (s : ℂ)) • realToComplexMat A))
    (C : ℝ) (x b : EuclideanSpace ℝ (Fin n)) :
    ∃ garbage : EuclideanSpace ℂ (α × Fin n),
      let sig := ((C / s : ℝ) : ℂ) • realToComplexVec (realMatCLM A x)
      Matrix.toEuclideanCLM (n := α × Fin n) (𝕜 := ℂ) U_A
          (ketTensor a₀ ((C : ℂ) • realToComplexVec x)) =
        ketTensor a₀ sig + garbage ∧
      (∀ i : Fin n, garbage.ofLp (a₀, i) = 0) ∧
      inner ℂ garbage (ketTensor a₀ sig) = 0 ∧
      ‖sig‖ = (|C| / s) * ‖realMatCLM A x‖ ∧
      inner ℂ (ketTensor a₀ (realToComplexVec b))
          (Matrix.toEuclideanCLM (n := α × Fin n) (𝕜 := ℂ) U_A
            (ketTensor a₀ ((C : ℂ) • realToComplexVec x))) =
        (((C / s) * ⟪b, realMatCLM A x⟫ : ℝ) : ℂ) := by
  obtain ⟨garbage, hact, hgarb, horth⟩ :=
    blockEncoding_action hU ((C : ℂ) • realToComplexVec x)
  have hsig : Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)
      ((1 / (s : ℂ)) • realToComplexMat A) ((C : ℂ) • realToComplexVec x) =
      ((C / s : ℝ) : ℂ) • realToComplexVec (realMatCLM A x) := by
    rw [ContinuousLinearMap.map_smul, map_smul, smul_apply, realToComplexMat_mul_vec, smul_smul]
    congr 1
    push_cast
    ring
  have hnorm : ‖((C / s : ℝ) : ℂ) • realToComplexVec (realMatCLM A x)‖ =
      (|C| / s) * ‖realMatCLM A x‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hs,
      norm_realToComplexVec]
  have hoverlap : inner ℂ (ketTensor a₀ (realToComplexVec b))
      (ketTensor a₀ (((C / s : ℝ) : ℂ) • realToComplexVec (realMatCLM A x)) + garbage) =
      (((C / s) * ⟪b, realMatCLM A x⟫ : ℝ) : ℂ) := by
    rw [inner_add_right]
    have hg0 : inner ℂ (ketTensor a₀ (realToComplexVec b)) garbage = 0 := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type,
        Pi.star_apply, ketTensor_apply]
      rw [Finset.sum_eq_single a₀]
      · refine Finset.sum_eq_zero fun i _ => by simp [hgarb i]
      · intro a _ ha
        refine Finset.sum_eq_zero fun i _ => by simp [ha]
      · intro h; exact (h (Finset.mem_univ a₀)).elim
    have hkt : inner ℂ (ketTensor a₀ (realToComplexVec b))
        (ketTensor a₀ (((C / s : ℝ) : ℂ) • realToComplexVec (realMatCLM A x))) =
        inner ℂ (realToComplexVec b)
          (((C / s : ℝ) : ℂ) • realToComplexVec (realMatCLM A x)) := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type,
        Pi.star_apply, ketTensor_apply]
      rw [Finset.sum_eq_single a₀]
      · simp
      · intro a _ ha
        refine Finset.sum_eq_zero fun i _ => by simp [ha]
      · intro h; exact (h (Finset.mem_univ a₀)).elim
    rw [hg0, add_zero, hkt, inner_smul_right, inner_realToComplexVec]
    push_cast
    rfl
  rw [hsig] at hact horth
  exact ⟨garbage, hact, hgarb, horth, hnorm, by rw [hact]; exact hoverlap⟩

/-- **Appendix C (`sec: evaluationinnerpdouct`, `main.tex:579-588`)**: given an exact unitary block
encoding `U_x` of `C x xᵀ`, applying `U_x` to `|a₀⟩ ⊗ |b⟩` yields
`|a₀⟩ ⊗ ((C ⟪b, x⟫) • x) + |Garbage⟩`, and its overlap with `|a₀⟩ ⊗ |b⟩` equals `C ⟪b, x⟫²`.
(The paper's subsequent line 589 claim that the sign of `⟪b, x⟫` can also be recovered from `U_x`
is refuted in `Refutations.lean`.) -/
theorem evalInnerProduct_overlap {α : Type*} [Fintype α] [DecidableEq α]
    {a₀ : α} {U_x : Matrix (α × Fin n) (α × Fin n) ℂ}
    (C : ℝ) (x b : EuclideanSpace ℝ (Fin n))
    (hU : IsBlockEncoding a₀ U_x ((C : ℂ) • realToComplexMat (realRankOne x x))) :
    ∃ garbage : EuclideanSpace ℂ (α × Fin n),
      let sig := ((C * ⟪b, x⟫ : ℝ) : ℂ) • realToComplexVec x
      Matrix.toEuclideanCLM (n := α × Fin n) (𝕜 := ℂ) U_x (ketTensor a₀ (realToComplexVec b)) =
        ketTensor a₀ sig + garbage ∧
      (∀ i : Fin n, garbage.ofLp (a₀, i) = 0) ∧
      inner ℂ garbage (ketTensor a₀ sig) = 0 ∧
      inner ℂ (ketTensor a₀ (realToComplexVec b))
          (Matrix.toEuclideanCLM (n := α × Fin n) (𝕜 := ℂ) U_x
            (ketTensor a₀ (realToComplexVec b))) =
        ((C * ⟪b, x⟫ ^ 2 : ℝ) : ℂ) := by
  obtain ⟨garbage, hact, hgarb, horth⟩ := blockEncoding_action hU (realToComplexVec b)
  have hsig : Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)
      ((C : ℂ) • realToComplexMat (realRankOne x x)) (realToComplexVec b) =
      ((C * ⟪b, x⟫ : ℝ) : ℂ) • realToComplexVec x := by
    rw [map_smul, smul_apply, realToComplexMat_mul_vec,
      realMatCLM_realRankOne, real_inner_comm x b]
    apply WithLp.ofLp_injective (p := 2)
    ext i
    simp [realToComplexVec, mul_assoc]
  have hoverlap : inner ℂ (ketTensor a₀ (realToComplexVec b))
      (ketTensor a₀ (((C * ⟪b, x⟫ : ℝ) : ℂ) • realToComplexVec x) + garbage) =
      ((C * ⟪b, x⟫ ^ 2 : ℝ) : ℂ) := by
    rw [inner_add_right]
    have hg0 : inner ℂ (ketTensor a₀ (realToComplexVec b)) garbage = 0 := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type,
        Pi.star_apply, ketTensor_apply]
      rw [Finset.sum_eq_single a₀]
      · refine Finset.sum_eq_zero fun i _ => by simp [hgarb i]
      · intro a _ ha
        refine Finset.sum_eq_zero fun i _ => by simp [ha]
      · intro h; exact (h (Finset.mem_univ a₀)).elim
    have hkt : inner ℂ (ketTensor a₀ (realToComplexVec b))
        (ketTensor a₀ (((C * ⟪b, x⟫ : ℝ) : ℂ) • realToComplexVec x)) =
        inner ℂ (realToComplexVec b) (((C * ⟪b, x⟫ : ℝ) : ℂ) • realToComplexVec x) := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type,
        Pi.star_apply, ketTensor_apply]
      rw [Finset.sum_eq_single a₀]
      · simp
      · intro a _ ha
        refine Finset.sum_eq_zero fun i _ => by simp [ha]
      · intro h; exact (h (Finset.mem_univ a₀)).elim
    rw [hg0, add_zero, hkt, inner_smul_right, inner_realToComplexVec]
    push_cast
    ring
  rw [hsig] at hact horth
  exact ⟨garbage, hact, hgarb, horth, by rw [hact]; exact hoverlap⟩

end AppendicesBC

/-! ### Appendix D: Gradient Norm, Iterate Norm, and Success-Probability Lower Bounds -/

section AppendixD

variable {n : ℕ}

/-- **Appendix D (`main.tex:611-617`)**: if `‖A‖ ≤ 1`, `‖b‖ ≤ 1`, and `‖x‖ ≤ 1`, then
`‖∇f(x)‖ ≤ 3`. -/
theorem norm_ridgeGrad_le_three (A : Matrix (Fin n) (Fin n) ℝ)
    {b x : EuclideanSpace ℝ (Fin n)} (hA : ‖realMatCLM A‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hx : ‖x‖ ≤ 1) :
    ‖ridgeGrad A b x‖ ≤ 3 := by
  have hT : ‖realMatCLM Aᵀ‖ = ‖realMatCLM A‖ := by
    unfold realMatCLM
    have hstar : Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Aᵀ =
        star (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A) := by
      rw [← map_star]; rfl
    rw [hstar, norm_star]
  have hH_norm : ‖realMatCLM (1 + Aᵀ * A) x‖ ≤ 2 := by
    have hsplit : realMatCLM (1 + Aᵀ * A) x = x + realMatCLM Aᵀ (realMatCLM A x) := by
      unfold realMatCLM
      rw [map_add, map_one, map_mul]
      simp
    rw [hsplit]
    have hAtAx : ‖realMatCLM Aᵀ (realMatCLM A x)‖ ≤ 1 := by
      calc ‖realMatCLM Aᵀ (realMatCLM A x)‖
          ≤ ‖realMatCLM Aᵀ‖ * ‖realMatCLM A x‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖realMatCLM A‖ * ‖realMatCLM A x‖ := by rw [hT]
        _ ≤ ‖realMatCLM A‖ * (‖realMatCLM A‖ * ‖x‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ 1 * (1 * 1) := by
            have h1 : ‖realMatCLM A‖ * ‖x‖ ≤ 1 * 1 :=
              mul_le_mul hA hx (norm_nonneg _) zero_le_one
            exact mul_le_mul hA h1 (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
        _ = 1 := by norm_num
    exact (norm_add_le _ _).trans (by linarith)
  have hAtb : ‖realMatCLM Aᵀ b‖ ≤ 1 := by
    calc ‖realMatCLM Aᵀ b‖
        ≤ ‖realMatCLM Aᵀ‖ * ‖b‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖realMatCLM A‖ * ‖b‖ := by rw [hT]
      _ ≤ 1 * 1 := mul_le_mul hA hb (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  unfold ridgeGrad
  exact (norm_sub_le _ _).trans (by linarith)

/-- **Appendix D (`main.tex:653-671`)**: if `‖A‖ ≤ 1`, `‖b‖ ≤ 1`, `0 ≤ η`, and
`‖x₀‖ + 3 η T ≤ 1`, then for every `t ≤ T`, `‖x_t‖ ≤ 1` and `‖x_t - x₀‖ ≤ 3 η t`. -/
theorem norm_gdIter_le_one (A : Matrix (Fin n) (Fin n) ℝ)
    {b x₀ : EuclideanSpace ℝ (Fin n)} {η : ℝ} {T : ℕ}
    (hA : ‖realMatCLM A‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hη : 0 ≤ η)
    (hx0 : ‖x₀‖ + 3 * η * T ≤ 1) :
    ∀ t ≤ T, ‖gdIter A b η x₀ t‖ ≤ 1 ∧ ‖gdIter A b η x₀ t - x₀‖ ≤ 3 * η * t := by
  intro t ht
  induction t with
  | zero =>
    refine ⟨?_, by simp⟩
    rw [gdIter_zero]
    have : 0 ≤ 3 * η * (T : ℝ) := by positivity
    linarith
  | succ t ih =>
    obtain ⟨hnorm_t, hdiff_t⟩ := ih (Nat.le_of_succ_le ht)
    have hgrad : ‖ridgeGrad A b (gdIter A b η x₀ t)‖ ≤ 3 :=
      norm_ridgeGrad_le_three A hA hb hnorm_t
    have hstep_diff : ‖gdIter A b η x₀ (t + 1) - x₀‖ ≤ 3 * η * (t + 1 : ℕ) := by
      have heq : gdIter A b η x₀ (t + 1) - x₀ =
          (gdIter A b η x₀ t - x₀) - η • ridgeGrad A b (gdIter A b η x₀ t) := by
        rw [gdIter_succ]; abel
      rw [heq]
      have h1 : ‖η • ridgeGrad A b (gdIter A b η x₀ t)‖ ≤ 3 * η := by
        rw [norm_smul, Real.norm_of_nonneg hη]
        nlinarith
      calc ‖(gdIter A b η x₀ t - x₀) - η • ridgeGrad A b (gdIter A b η x₀ t)‖
          ≤ ‖gdIter A b η x₀ t - x₀‖ + ‖η • ridgeGrad A b (gdIter A b η x₀ t)‖ :=
            norm_sub_le _ _
        _ ≤ 3 * η * (t : ℝ) + 3 * η := add_le_add hdiff_t h1
        _ = 3 * η * (t + 1 : ℕ) := by push_cast; ring
    have hnorm_succ : ‖gdIter A b η x₀ (t + 1)‖ ≤ 1 := by
      have htri : ‖gdIter A b η x₀ (t + 1)‖ ≤ ‖x₀‖ + ‖gdIter A b η x₀ (t + 1) - x₀‖ := by
        have := norm_add_le x₀ (gdIter A b η x₀ (t + 1) - x₀)
        simpa [add_sub_cancel] using this
      have htT : ((t + 1 : ℕ) : ℝ) ≤ (T : ℝ) := Nat.cast_le.2 ht
      have h3 : 3 * η * ((t + 1 : ℕ) : ℝ) ≤ 3 * η * (T : ℝ) :=
        mul_le_mul_of_nonneg_left htT (by linarith)
      linarith
    exact ⟨hnorm_succ, hstep_diff⟩

/-- **Appendix D (`main.tex:625-636`)**: lower bound `⟪b, x₀⟫ - 3 η T ≤ ⟪b, x_t⟫` for `t ≤ T`. -/
theorem inner_b_gdIter_ge (A : Matrix (Fin n) (Fin n) ℝ)
    {b x₀ : EuclideanSpace ℝ (Fin n)} {η : ℝ} {T : ℕ}
    (hA : ‖realMatCLM A‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hη : 0 ≤ η)
    (hx0 : ‖x₀‖ + 3 * η * T ≤ 1) {t : ℕ} (ht : t ≤ T) :
    ⟪b, x₀⟫ - 3 * η * T ≤ ⟪b, gdIter A b η x₀ t⟫ := by
  have hdiff := (norm_gdIter_le_one A hA hb hη hx0 t ht).2
  have hcs : |⟪b, gdIter A b η x₀ t - x₀⟫| ≤ ‖b‖ * ‖gdIter A b η x₀ t - x₀‖ :=
    abs_real_inner_le_norm _ _
  have hle : ‖b‖ * ‖gdIter A b η x₀ t - x₀‖ ≤ 3 * η * T := by
    have htT : (t : ℝ) ≤ (T : ℝ) := Nat.cast_le.2 ht
    have h1 : ‖gdIter A b η x₀ t - x₀‖ ≤ 3 * η * T :=
      hdiff.trans (mul_le_mul_of_nonneg_left htT (by linarith))
    calc ‖b‖ * ‖gdIter A b η x₀ t - x₀‖
        ≤ 1 * (3 * η * T) := mul_le_mul hb h1 (norm_nonneg _) zero_le_one
      _ = 3 * η * T := one_mul _
  rw [inner_sub_right] at hcs
  have hneg := (abs_le.1 (hcs.trans hle)).1
  linarith

/-- **Appendix D (`main.tex:639-641`)**: lower bound `‖x₀‖ - 3 η T ≤ ‖x_t‖` for `t ≤ T`. -/
theorem norm_gdIter_ge (A : Matrix (Fin n) (Fin n) ℝ)
    {b x₀ : EuclideanSpace ℝ (Fin n)} {η : ℝ} {T : ℕ}
    (hA : ‖realMatCLM A‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hη : 0 ≤ η)
    (hx0 : ‖x₀‖ + 3 * η * T ≤ 1) {t : ℕ} (ht : t ≤ T) :
    ‖x₀‖ - 3 * η * T ≤ ‖gdIter A b η x₀ t‖ := by
  have hdiff := (norm_gdIter_le_one A hA hb hη hx0 t ht).2
  have htT : (t : ℝ) ≤ (T : ℝ) := Nat.cast_le.2 ht
  have h1 : ‖gdIter A b η x₀ t - x₀‖ ≤ 3 * η * T :=
    hdiff.trans (mul_le_mul_of_nonneg_left htT (by linarith))
  have hrev : ‖x₀‖ - ‖gdIter A b η x₀ t‖ ≤ ‖gdIter A b η x₀ t - x₀‖ := by
    rw [norm_sub_rev]
    exact norm_sub_norm_le _ _
  linarith

/-- **Appendix D (`main.tex:494, 645-652`, clarified with `3 η T ≤ ⟪b, x₀⟫`)**: lower bound on
the post-selection success probability `p` after `T` steps of gradient descent.
(The counterexample when the tacit hypothesis `3 η T ≤ ⟪b, x₀⟫` is omitted is given in
`Refutations.lean`.) -/
theorem successProb_lower_bound (A : Matrix (Fin n) (Fin n) ℝ)
    {b x₀ : EuclideanSpace ℝ (Fin n)} {η : ℝ} {T : ℕ}
    (hA : ‖realMatCLM A‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hη : 0 ≤ η)
    (hx0_ub : ‖x₀‖ + 3 * η * T ≤ 1) (hx0_lb : 3 * η * T ≤ ⟪b, x₀⟫) :
    (1 / (4 : ℝ) ^ (2 * T)) * ⟪b, x₀⟫ ^ 2 * (⟪b, x₀⟫ - 3 * η * T) ^ (2 * T) *
      (‖x₀‖ - 3 * η * T) ^ 2 ≤ successProb A b η x₀ T := by
  have hinner_le_norm : ⟪b, x₀⟫ ≤ ‖x₀‖ := by
    calc ⟪b, x₀⟫ ≤ |⟪b, x₀⟫| := le_abs_self _
      _ ≤ ‖b‖ * ‖x₀‖ := abs_real_inner_le_norm b x₀
      _ ≤ 1 * ‖x₀‖ := mul_le_mul_of_nonneg_right hb (norm_nonneg _)
      _ = ‖x₀‖ := one_mul _
  have hnorm_lb : 0 ≤ ‖x₀‖ - 3 * η * T := by linarith
  have hnormT : (‖x₀‖ - 3 * η * T) ^ 2 ≤ ‖gdIter A b η x₀ T‖ ^ 2 :=
    pow_le_pow_left₀ hnorm_lb (norm_gdIter_ge A hA hb hη hx0_ub le_rfl) 2
  have hprod_lb : ⟪b, x₀⟫ ^ 2 * (⟪b, x₀⟫ - 3 * η * T) ^ (2 * T) ≤
      innerProdPrefix A b η x₀ (T + 1) ^ 2 := by
    unfold innerProdPrefix
    rw [Fin.prod_univ_succ, mul_pow, ← Finset.prod_pow]
    have h0 : gdIter A b η x₀ (0 : Fin (T + 1)) = x₀ := rfl
    rw [h0]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have hpow : (⟪b, x₀⟫ - 3 * η * T) ^ (2 * T) =
        ∏ _j : Fin T, (⟪b, x₀⟫ - 3 * η * T) ^ 2 := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]
    rw [hpow]
    gcongr with j _
    exact inner_b_gdIter_ge A hA hb hη hx0_ub (Nat.succ_le_of_lt j.isLt)
  unfold successProb
  have hpow4 : ((4 : ℝ) ^ T) ^ 2 = (4 : ℝ) ^ (2 * T) := by rw [← pow_mul, mul_comm]
  rw [div_pow, hpow4]
  calc (1 / (4 : ℝ) ^ (2 * T)) * ⟪b, x₀⟫ ^ 2 * (⟪b, x₀⟫ - 3 * η * T) ^ (2 * T) *
        (‖x₀‖ - 3 * η * T) ^ 2
      = (⟪b, x₀⟫ ^ 2 * (⟪b, x₀⟫ - 3 * η * T) ^ (2 * T)) / (4 : ℝ) ^ (2 * T) *
          (‖x₀‖ - 3 * η * T) ^ 2 := by ring
    _ ≤ innerProdPrefix A b η x₀ (T + 1) ^ 2 / (4 : ℝ) ^ (2 * T) *
          ‖gdIter A b η x₀ T‖ ^ 2 :=
        mul_le_mul (div_le_div_of_nonneg_right hprod_lb (by positivity)) hnormT
          (sq_nonneg _) (div_nonneg (sq_nonneg _) (by positivity))

/-- **Section 4 (`main.tex:500-507`)**: specialization of `successProb_lower_bound` to the paper's
choice `η = α / 8`, `0 ≤ α`, `6 α T ≤ 4` (i.e. `α ≤ 4 / (6 T)`), unit `b`, and
`x₀ = (1 - 3 α T / 8) • b`, yielding `p ≥ 4^{-2T} · (1/4) · (1/2)^{2T} · (1/2)^2`. -/
theorem successProb_paper_choice_lower_bound (A : Matrix (Fin n) (Fin n) ℝ)
    {b : EuclideanSpace ℝ (Fin n)} {α : ℝ} {T : ℕ}
    (hA : ‖realMatCLM A‖ ≤ 1) (hb : ‖b‖ = 1) (hα0 : 0 ≤ α) (hαT : 6 * α * T ≤ 4) :
    (1 / (4 : ℝ) ^ (2 * T)) * (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (2 * T) * (1 / 2 : ℝ) ^ 2 ≤
      successProb A b (α / 8) ((1 - 3 * α * T / 8) • b) T := by
  set c := 1 - 3 * α * T / 8
  have hc_ge : (1 / 2 : ℝ) ≤ c - 3 * (α / 8) * T := by
    dsimp [c]; linarith
  have hc_ge_half : (1 / 2 : ℝ) ≤ c := by
    have : 0 ≤ 3 * (α / 8) * T := by positivity
    linarith
  have hx0_norm : ‖c • b‖ = c := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith), hb, mul_one]
  have hx0_inner : ⟪b, c • b⟫ = c := by
    rw [inner_smul_right, real_inner_self_eq_norm_sq, hb, one_pow, mul_one]
  have hub : ‖c • b‖ + 3 * (α / 8) * T ≤ 1 := by
    rw [hx0_norm]; dsimp [c]; linarith
  have hlb : 3 * (α / 8) * T ≤ ⟪b, c • b⟫ := by
    rw [hx0_inner]; linarith
  have hbase := successProb_lower_bound A hA hb.le (by linarith) hub hlb
  rw [hx0_inner, hx0_norm] at hbase
  have h1 : (1 / 4 : ℝ) ≤ c ^ 2 := by nlinarith
  have h2 : (1 / 2 : ℝ) ^ (2 * T) ≤ (c - 3 * (α / 8) * T) ^ (2 * T) :=
    pow_le_pow_left₀ (by norm_num) hc_ge (2 * T)
  have h3 : (1 / 2 : ℝ) ^ 2 ≤ (c - 3 * (α / 8) * T) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hc_ge 2
  calc (1 / (4 : ℝ) ^ (2 * T)) * (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (2 * T) * (1 / 2 : ℝ) ^ 2
      ≤ (1 / (4 : ℝ) ^ (2 * T)) * c ^ 2 * (c - 3 * (α / 8) * T) ^ (2 * T) *
          (c - 3 * (α / 8) * T) ^ 2 := by
        gcongr
    _ ≤ successProb A b (α / 8) (c • b) T := hbase

end AppendixD

/-! ### Section 4: Linear Error and Complexity Recurrences -/

section Section4Recurrences

/-- Section 4 linear error recurrence `ε_{t+1} = (9/4) ε_t + (19/4) ε`
(`main.tex:412-424`). -/
@[expose] noncomputable def errorRecurrence (ε₀ ε : ℝ) : ℕ → ℝ
  | 0 => ε₀
  | t + 1 => (9 / 4 : ℝ) * errorRecurrence ε₀ ε t + (19 / 4 : ℝ) * ε

@[simp]
theorem errorRecurrence_zero (ε₀ ε : ℝ) : errorRecurrence ε₀ ε 0 = ε₀ :=
  rfl

@[simp]
theorem errorRecurrence_succ (ε₀ ε : ℝ) (t : ℕ) :
    errorRecurrence ε₀ ε (t + 1) = (9 / 4 : ℝ) * errorRecurrence ε₀ ε t + (19 / 4 : ℝ) * ε :=
  rfl

/-- **Section 4 (`main.tex:422-424`)**: exact closed form of `errorRecurrence`. -/
theorem errorRecurrence_closed_form (ε₀ ε : ℝ) (t : ℕ) :
    errorRecurrence ε₀ ε t =
      (9 / 4 : ℝ) ^ t * ε₀ + (19 / 4 : ℝ) * ε * (((9 / 4 : ℝ) ^ t - 1) / ((9 / 4 : ℝ) - 1)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [errorRecurrence_succ, ih, pow_succ']
    ring

/-- **Section 4 (`main.tex:425-431`)**: for `ε₀ = ε ≥ 0`, `errorRecurrence ε ε t ≤ 5 (9/4)^t ε`,
so choosing `ε = (δ / 5) (4 / 9)^t` yields `errorRecurrence ε ε t ≤ δ`. -/
theorem errorRecurrence_eq_self_le {ε : ℝ} (hε : 0 ≤ ε) (t : ℕ) :
    errorRecurrence ε ε t ≤ 5 * (9 / 4 : ℝ) ^ t * ε := by
  rw [errorRecurrence_closed_form]
  have h1 : (9 / 4 : ℝ) ^ t * ε + (19 / 4 : ℝ) * ε * (((9 / 4 : ℝ) ^ t - 1) / ((9 / 4 : ℝ) - 1)) =
      (24 / 5 : ℝ) * (9 / 4 : ℝ) ^ t * ε - (19 / 5 : ℝ) * ε := by ring
  rw [h1]
  have hpow : 0 ≤ (9 / 4 : ℝ) ^ t := by positivity
  nlinarith

/-- Section 4 linear complexity recurrence `C_{t+1} = 9 s² C_t + 17 s² cA`
(`main.tex:465-474`). -/
@[expose] noncomputable def complexityRecurrence (s c₀ cA : ℝ) : ℕ → ℝ
  | 0 => c₀
  | t + 1 => 9 * s ^ 2 * complexityRecurrence s c₀ cA t + 17 * s ^ 2 * cA

@[simp]
theorem complexityRecurrence_zero (s c₀ cA : ℝ) : complexityRecurrence s c₀ cA 0 = c₀ :=
  rfl

@[simp]
theorem complexityRecurrence_succ (s c₀ cA : ℝ) (t : ℕ) :
    complexityRecurrence s c₀ cA (t + 1) =
      9 * s ^ 2 * complexityRecurrence s c₀ cA t + 17 * s ^ 2 * cA :=
  rfl

/-- **Section 4 (`main.tex:473-474`, exact geometric-series denominator `9 s² - 1`)**: exact
closed form of `complexityRecurrence` whenever `9 s² ≠ 1`.
(The paper's line 474 writes `9 - 1` in place of `9 s² - 1`; see `Refutations.lean`.) -/
theorem complexityRecurrence_closed_form {s : ℝ} (hs : 9 * s ^ 2 ≠ 1) (c₀ cA : ℝ) (t : ℕ) :
    complexityRecurrence s c₀ cA t =
      (9 * s ^ 2) ^ t * c₀ + (((9 * s ^ 2) ^ t - 1) / (9 * s ^ 2 - 1)) * (17 * s ^ 2 * cA) := by
  have hden : 9 * s ^ 2 - 1 ≠ 0 := sub_ne_zero.2 hs
  induction t with
  | zero => simp
  | succ t ih =>
    rw [complexityRecurrence_succ, ih, pow_succ']
    field_simp [hden]
    ring

end Section4Recurrences

end Papers.arxiv_2502_13630
