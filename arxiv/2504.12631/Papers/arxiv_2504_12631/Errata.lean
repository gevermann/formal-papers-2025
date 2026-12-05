module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Wang, Victor Solo, "Geometry-preserving
   Numerical Scheme for Riemannian Stochastic Differential Equations", arXiv:2504.12631v1,
   https://arxiv.org/abs/2504.12631v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_12631.ExpApproximation

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Topology.Order.IntermediateValue

/-!
# Counterexamples and Errata for Literal Source Statements

This module formalizes explicit smooth counterexamples demonstrating the exact mathematical gaps
repaired in `EmbeddedManifold` and `ExpApproximation`, under standard Lean axioms.

## Main declarations

* `counterexampleH2`, `isRegularZeroLocus_counterexampleH2`, `hasGradLowerBound_counterexampleH2`,
  `hasHigherDerivBounds_counterexampleH2`, `not_lem_sec_fun_codim_two`, `not_thm_exp_codim_two`:
  codimension-`2` counterexample showing that componentwise gradient lower bounds
  (`HasGradLowerBound`) do not prevent near-collinear constraint gradients, violating both Lemma 1
  (`lem:sec-fun`) and Theorem 1 (`thm:exp`) without `HasNormalCoercivity`.
* `circleH1`, `nonGeodField`, `isRegularZeroLocus_circleH1`, `hasGradLowerBound_circleH1`,
  `hasHigherDerivBounds_circleH1`, `nonGeodField_mem_tangentSpace`,
  `not_lemma_sec_lip_without_geodesic`: unit-circle counterexample showing that Lemma 4
  (`lemma:sec-lip`) fails for general tangent vector fields without the geodesic hypothesis.
* `hyperbolaH1`, `isRegularZeroLocus_hyperbolaH1`, `hasGradLowerBound_hyperbolaH1`,
  `hasHigherDerivBounds_hyperbolaH1`, `not_eq_lem4_nor_missing_factor_three`: hyperbola
  counterexample along a genuine geodesic falsifying the un-factored normal derivative bound
  (`eq:lem4-nor`) in Appendix B, establishing necessity of factor `3` in `repairedApproxConstC3`.

## Source correspondence

* Section 4 (`asm:middle`, `lem:sec-fun`, `thm:exp`) and Appendices A--B (`lemma:sec-lip`,
  `eq:lem4-nor`) of Wang and Solo (arXiv:2504.12631v1).

## Formalization Notes

* Documents and refutes the three compiled-source gaps above under standard Lean axioms; see
  `README.md#formalization-notes` for full details and corresponding repairs.
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped ContDiff InnerProductSpace

namespace Papers.arxiv_2504_12631

/-! ### 1. Coordinate and quadratic calculus helpers -/
section Helpers

private lemma norm_ge_abs_coord {k : ℕ} (x : EuclideanSpace ℝ (Fin k)) (i : Fin k) :
    |x i| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i

private lemma contDiff_quad {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (L : E →L[ℝ] ℝ) (B : E →L[ℝ] E →L[ℝ] ℝ) :
    ContDiff ℝ 3 (fun x : E ↦ c + L x + (1 / 2 : ℝ) * B x x) :=
  (contDiff_const.add L.contDiff).add (contDiff_const.mul (B.contDiff.clm_apply contDiff_id))

private lemma hasFDerivAt_quad {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (L : E →L[ℝ] ℝ) (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hBsym : ∀ u v : E, B u v = B v u) (x : E) :
    HasFDerivAt (fun y : E ↦ c + L y + (1 / 2 : ℝ) * B y y) (L + B x) x := by
  have hBxx : HasFDerivAt (fun y : E ↦ B y y)
      ((B x).comp (ContinuousLinearMap.id ℝ E) + B.flip x) x := by
    simpa [ContinuousLinearMap.flip_apply] using B.hasFDerivAt.clm_apply (hasFDerivAt_id x)
  have hBsym_eq : (B x).comp (ContinuousLinearMap.id ℝ E) + B.flip x = (2 : ℝ) • B x := by
    ext v; simp [hBsym, two_smul]
  rw [hBsym_eq] at hBxx
  have hQ : HasFDerivAt (fun y : E ↦ (1 / 2 : ℝ) * B y y) (B x) x := by
    convert hBxx.const_mul (1 / 2 : ℝ) using 1; ext v; simp
  have hL : HasFDerivAt (fun y : E ↦ c + L y) L x := by
    have h := (hasFDerivAt_const c x).add L.hasFDerivAt; rwa [zero_add] at h
  exact hL.add hQ

private lemma fderiv_quad_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (L : E →L[ℝ] ℝ) (B : E →L[ℝ] E →L[ℝ] ℝ) (hBsym : ∀ u v : E, B u v = B v u) :
    fderiv ℝ (fun y : E ↦ c + L y + (1 / 2 : ℝ) * B y y) = fun x ↦ L + B x := by
  ext x v; rw [(hasFDerivAt_quad c L B hBsym x).fderiv]

private lemma fderiv_fderiv_quad_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (L : E →L[ℝ] ℝ) (B : E →L[ℝ] E →L[ℝ] ℝ) (hBsym : ∀ u v : E, B u v = B v u) :
    fderiv ℝ (fun y ↦ fderiv ℝ (fun z : E ↦ c + L z + (1 / 2 : ℝ) * B z z) y) = fun _ ↦ B := by
  rw [fderiv_quad_eq c L B hBsym]; ext x u v
  have h : HasFDerivAt (fun _x : E ↦ L + B _x) B x := by
    have h0 := (hasFDerivAt_const L x).add B.hasFDerivAt; rwa [zero_add] at h0
  rw [h.fderiv]

private lemma iteratedFDeriv_three_quad_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (L : E →L[ℝ] ℝ) (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hBsym : ∀ u v : E, B u v = B v u) (x u v w : E) :
    iteratedFDeriv ℝ 3 (fun z : E ↦ c + L z + (1 / 2 : ℝ) * B z z) x ![u, v, w] = 0 := by
  rw [iteratedFDeriv_three_eq_fderiv_fderiv_fderiv, fderiv_fderiv_quad_eq c L B hBsym]
  simp [fderiv_const_apply]
end Helpers

/-! ### 2. Counterexample to literal Lemma 1 (`lem:sec-fun`) for `m = 2` -/
section CounterexampleLemma1

/-- Codimension-`2` constraint map `h(x) = (x₀ - x₂² / 2, x₀ + x₁ / 20)` on `ℝ³`, whose
constraint gradients have norm `≥ 1` everywhere yet become nearly collinear at `x = 0`. -/
def counterexampleH2 (x : EuclideanSpace ℝ (Fin (1 + 2))) : Fin 2 → ℝ :=
  ![x 0 - (x 2) ^ 2 / 2, x 0 + x 1 / 20]
/-- Definitional unfolding of `counterexampleH2`. -/
theorem counterexampleH2_def (x : EuclideanSpace ℝ (Fin 3)) :
    counterexampleH2 x = ![x 0 - (x 2) ^ 2 / 2, x 0 + x 1 / 20] := by rfl
@[simp, grind =]
theorem counterexampleH2_zero (x : EuclideanSpace ℝ (Fin 3)) :
    counterexampleH2 x 0 = x 0 - (x 2) ^ 2 / 2 := by rfl
@[simp, grind =]
theorem counterexampleH2_one (x : EuclideanSpace ℝ (Fin 3)) :
    counterexampleH2 x 1 = x 0 + x 1 / 20 := by rfl

private def h2L0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)
private def h2B0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  - ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).smulRight
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)))
private lemma h2B0_symm (u v : EuclideanSpace ℝ (Fin 3)) : h2B0 u v = h2B0 v u := by
  simp [h2B0, mul_comm]
private lemma counterexampleH2_zero_eq_quad :
    (fun x : EuclideanSpace ℝ (Fin 3) ↦ counterexampleH2 x 0) =
      fun x ↦ 0 + h2L0 x + (1 / 2 : ℝ) * h2B0 x x := by ext x; simp [h2L0, h2B0]; ring
private def h2L1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) + (1 / 20 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)
private lemma counterexampleH2_one_eq_quad :
    (fun x : EuclideanSpace ℝ (Fin 3) ↦ counterexampleH2 x 1) =
      fun x ↦ 0 + h2L1 x + (1 / 2 : ℝ) *
        (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) x x := by
  ext x; simp [h2L1]; ring

/-- Global `C³` smoothness of `counterexampleH2`. -/
theorem contDiff_counterexampleH2 : ContDiff ℝ 3 counterexampleH2 := by
  rw [contDiff_pi]; intro l; fin_cases l <;> dsimp
  · rw [counterexampleH2_zero_eq_quad]; exact contDiff_quad 0 h2L0 h2B0
  · rw [counterexampleH2_one_eq_quad]; exact contDiff_quad 0 h2L1 0

/-- Exact gradient `∇ h⁰(x) = (1, 0, -x₂)` of the first constraint component. -/
theorem gradient_counterexampleH2_zero (x : EuclideanSpace ℝ (Fin 3)) :
    gradient (fun y ↦ counterexampleH2 y 0) x = WithLp.toLp 2 ![1, 0, -x 2] := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_gradient_left, counterexampleH2_zero_eq_quad, fderiv_quad_eq 0 h2L0 h2B0 h2B0_symm]
  simp [h2L0, h2B0, PiLp.inner_apply, Fin.sum_univ_three]; ring

/-- Exact gradient `∇ h¹(x) = (1, 1/20, 0)` of the second constraint component. -/
theorem gradient_counterexampleH2_one (x : EuclideanSpace ℝ (Fin 3)) :
    gradient (fun y ↦ counterexampleH2 y 1) x = WithLp.toLp 2 ![1, 1 / 20, 0] := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_gradient_left, counterexampleH2_one_eq_quad, fderiv_quad_eq 0 h2L1 0 (fun _ _ ↦ rfl)]
  simp [h2L1, PiLp.inner_apply, Fin.sum_univ_three]; ring

/-- `counterexampleH2` defines a regular zero locus everywhere. -/
theorem isRegularZeroLocus_counterexampleH2 : IsRegularZeroLocus counterexampleH2 := by
  refine (isRegularZeroLocus_iff counterexampleH2).2 ⟨contDiff_counterexampleH2, fun x _ ↦ ?_⟩
  rw [Fintype.linearIndependent_iff]; intro c hc l
  have hc0 : (∑ i : Fin 2, c i • gradient (fun y ↦ counterexampleH2 y i) x) 0 = 0 := by
    simp [hc]
  have hc1 : (∑ i : Fin 2, c i • gradient (fun y ↦ counterexampleH2 y i) x) 1 = 0 := by
    simp [hc]
  rw [Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
    gradient_counterexampleH2_zero, gradient_counterexampleH2_one] at hc0 hc1
  simp only [smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_add,
    mul_one] at hc0 hc1
  fin_cases l <;> dsimp <;> linarith

/-- Componentwise gradient lower bound `HasGradLowerBound counterexampleH2 1`. -/
theorem hasGradLowerBound_counterexampleH2 : HasGradLowerBound counterexampleH2 1 := by
  refine (hasGradLowerBound_iff counterexampleH2 1).2 ⟨zero_lt_one, fun x _ l ↦ ?_⟩
  fin_cases l <;> dsimp
  · rw [gradient_counterexampleH2_zero, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_three]; nlinarith [sq_nonneg (x 2)]
  · rw [gradient_counterexampleH2_one, EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three]

/-- Second- and third-order derivative bounds `HasHigherDerivBounds counterexampleH2 1 1`. -/
theorem hasHigherDerivBounds_counterexampleH2 : HasHigherDerivBounds counterexampleH2 1 1 := by
  refine (hasHigherDerivBounds_iff counterexampleH2 1 1).2
    ⟨zero_lt_one, zero_lt_one, fun x _ l w w' ↦ ?_, fun x _ l w ↦ ?_⟩
  · fin_cases l <;> dsimp
    · rw [counterexampleH2_zero_eq_quad, fderiv_fderiv_quad_eq 0 h2L0 h2B0 h2B0_symm]
      simp only [h2B0, neg_apply, ContinuousLinearMap.smulRight_apply, abs_neg]
      change |w 2 * w' 2| ≤ 1 * ‖w‖ * ‖w'‖; rw [abs_mul, one_mul]
      exact mul_le_mul (norm_ge_abs_coord w 2) (norm_ge_abs_coord w' 2)
        (abs_nonneg _) (norm_nonneg _)
    · rw [counterexampleH2_one_eq_quad, fderiv_fderiv_quad_eq 0 h2L1 0 (fun _ _ ↦ rfl)]
      simp only [zero_apply, abs_zero]; positivity
  · fin_cases l <;> dsimp
    · rw [counterexampleH2_zero_eq_quad, iteratedFDeriv_three_quad_eq_zero 0 h2L0 h2B0 h2B0_symm]
      simp only [abs_zero]; positivity
    · rw [counterexampleH2_one_eq_quad, iteratedFDeriv_three_quad_eq_zero 0 h2L1 0 (fun _ _ ↦ rfl)]
      simp only [abs_zero]; positivity

/-- The origin `0` lies on `zeroLocus counterexampleH2`. -/
theorem zero_mem_zeroLocus_counterexampleH2 :
    (0 : EuclideanSpace ℝ (Fin 3)) ∈ zeroLocus counterexampleH2 := by
  rw [mem_zeroLocus_iff_forall]; intro l; fin_cases l <;> simp

/-- Explicit Gram matrix of `counterexampleH2` at `0`. -/
theorem gramMatrix_counterexampleH2_zero :
    gramMatrix counterexampleH2 0 = ![![1, 1], ![1, 401 / 400]] := by
  ext i j; rw [gramMatrix_apply]
  fin_cases i <;> fin_cases j <;> dsimp <;>
    simp only [gradient_counterexampleH2_zero, gradient_counterexampleH2_one,
      PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial] <;> norm_num

/-- Explicit inverse Gram matrix `(G(0))⁻¹ = ![![401, -400], ![-400, 400]]` at `0`. -/
theorem gramMatrix_inv_counterexampleH2_zero :
    (gramMatrix counterexampleH2 0)⁻¹ = ![![401, -400], ![-400, 400]] := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, 401 / 400]]
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![401, -400], ![-400, 400]]
  have hmul : A * B = 1 := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [A, B] <;> norm_num
  rw [gramMatrix_counterexampleH2_zero]; exact Matrix.inv_eq_right_inv hmul

/-- Explicit computation `Π₀(u₀, u₀) = (1, -20, 0)` for `u₀ = (0, 0, 1)`. -/
theorem secondFundamentalForm_counterexampleH2_zero :
    secondFundamentalForm counterexampleH2 0
        (WithLp.toLp 2 ![0, 0, 1]) (WithLp.toLp 2 ![0, 0, 1]) =
      WithLp.toLp 2 ![1, -20, 0] := by
  rw [secondFundamentalForm_apply, gramMatrix_inv_counterexampleH2_zero]
  have hD20 : fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ counterexampleH2 z 0) y) 0
      (WithLp.toLp 2 ![0, 0, 1]) (WithLp.toLp 2 ![0, 0, 1]) = -1 := by
    rw [counterexampleH2_zero_eq_quad, fderiv_fderiv_quad_eq 0 h2L0 h2B0 h2B0_symm]; simp [h2B0]
  have hD21 : fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ counterexampleH2 z 1) y) 0
      (WithLp.toLp 2 ![0, 0, 1]) (WithLp.toLp 2 ![0, 0, 1]) = 0 := by
    rw [counterexampleH2_one_eq_quad, fderiv_fderiv_quad_eq 0 h2L1 0 (fun _ _ ↦ rfl)]; simp
  ext k; rw [PiLp.neg_apply, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    gradient_counterexampleH2_zero, gradient_counterexampleH2_one, hD20, hD21]
  fin_cases k <;> simp <;> norm_num

/-- `u₀ = (0, 0, 1)` lies in `tangentSpace counterexampleH2 0`. -/
theorem u0_mem_tangentSpace_counterexampleH2 :
    (WithLp.toLp 2 ![0, 0, 1] : EuclideanSpace ℝ (Fin 3)) ∈ tangentSpace counterexampleH2 0 := by
  rw [mem_tangentSpace_iff]; intro l; fin_cases l
  · change inner ℝ (gradient (fun y ↦ counterexampleH2 y 0) 0) _ = 0
    rw [gradient_counterexampleH2_zero, PiLp.inner_apply, Fin.sum_univ_three]; simp
  · change inner ℝ (gradient (fun y ↦ counterexampleH2 y 1) 0) _ = 0
    rw [gradient_counterexampleH2_one, PiLp.inner_apply, Fin.sum_univ_three]; simp

/-- Counterexample to literal **Lemma 1** (`lem:sec-fun`) in codimension `m = 2`:
`counterexampleH2` satisfies `IsRegularZeroLocus`, `HasGradLowerBound counterexampleH2 1`, and
`HasHigherDerivBounds counterexampleH2 1 1`, yet at `x₀ = 0` and tangent vector `u₀ = (0, 0, 1)`
(`‖u₀‖ = 1`), `‖Π₀(u₀, u₀)‖ = √401 > √2 = approxConstC2 2 1 1 * ‖u₀‖ * ‖u₀‖`. -/
theorem not_lem_sec_fun_codim_two :
    let u₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
    approxConstC2 2 1 1 * ‖u₀‖ * ‖u₀‖ <
      ‖secondFundamentalForm counterexampleH2 0 u₀ u₀‖ := by
  dsimp
  have hu_norm : ‖WithLp.toLp 2 (![0, 0, 1] : Fin 3 → ℝ)‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three]
  have hPi_norm : ‖secondFundamentalForm counterexampleH2 0
      (WithLp.toLp 2 ![0, 0, 1]) (WithLp.toLp 2 ![0, 0, 1])‖ = Real.sqrt 401 := by
    rw [secondFundamentalForm_counterexampleH2_zero, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_three]; norm_num
  rw [approxConstC2_def, hu_norm, hPi_norm]; norm_num [Real.sqrt_lt_sqrt]
end CounterexampleLemma1

/-! ### 3. Counterexample to literal Theorem 1 (`thm:exp`) for `m = 2` -/
section CounterexampleTheorem1

private lemma hasDerivAt_coord_of_hasDerivAt {k : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin k)}
    {f' : EuclideanSpace ℝ (Fin k)} {t : ℝ} (hf : HasDerivAt f f' t) (i : Fin k) :
    HasDerivAt (fun s ↦ f s i) (f' i) t :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hf
private lemma approxConstC3_counterexample_lt_four : approxConstC3 2 1 1 1 < 4 := by
  have hsqrt2 : Real.sqrt 2 < 36 / 25 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hC2 : approxConstC2 2 1 1 = Real.sqrt 2 := by simp [approxConstC2_def]
  have hC2_4 : approxConstC2 2 1 1 ^ 4 = 4 := by
    rw [hC2, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (by norm_num)]; norm_num
  rw [approxConstC3_def, hC2_4, hC2]
  have hrad : 4 + (2 : ℝ) * ((1 + Real.sqrt 2 * 1) / 1) ^ 2 < 16 := by
    nlinarith [Real.sqrt_nonneg 2]
  exact (Real.sqrt_lt_sqrt (by positivity) hrad).trans_eq
    (by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])

/-- Counterexample to literal **Theorem 1** (`thm:exp`) in codimension `m = 2`:
for `counterexampleH2`, `x₀ = 0 ∈ zeroLocus counterexampleH2`, and
`v₀ = (1 / 100 : ℝ) • WithLp.toLp 2 ![0, 0, 1] ∈ tangentSpace counterexampleH2 0`,
`approxConstC3 2 1 1 1 * ‖v₀‖ ^ 3 < ‖exp₀(v₀) - 0 - v₀ - (1/2) Π₀(v₀, v₀)‖`. -/
theorem not_thm_exp_codim_two :
    let u₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
    let v₀ : EuclideanSpace ℝ (Fin 3) := (1 / 100 : ℝ) • u₀
    approxConstC3 2 1 1 1 * ‖v₀‖ ^ 3 <
      ‖geoExp counterexampleH2 0 v₀ - 0 - v₀ -
        (1 / 2 : ℝ) • secondFundamentalForm counterexampleH2 0 v₀ v₀‖ := by
  dsimp
  let u₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
  let c : ℝ := 1 / 100
  let v₀ : EuclideanSpace ℝ (Fin 3) := c • u₀
  let γ : ℝ → EuclideanSpace ℝ (Fin 3) := geoCurve counterexampleH2 0 v₀
  let z : ℝ → ℝ := fun t ↦ γ t 2
  have hc_pos : (0 : ℝ) < c := by norm_num [c]
  have hv₀_mem : v₀ ∈ tangentSpace counterexampleH2 0 :=
    (tangentSpace counterexampleH2 0).smul_mem c u0_mem_tangentSpace_counterexampleH2
  have hu₀_norm : ‖u₀‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [u₀, Fin.sum_univ_three]
  have hv₀_norm : ‖v₀‖ = c := by
    rw [show v₀ = c • u₀ from rfl, norm_smul_of_nonneg hc_pos.le, hu₀_norm, mul_one]
  have hγ := isRegularZeroLocus_counterexampleH2.isGeodesicCurve_geoCurve
    zero_mem_zeroLocus_counterexampleH2 hv₀_mem
  have hγ_0 : ∀ t, γ t 0 = (z t) ^ 2 / 2 := fun t ↦ by
    have h0 := mem_zeroLocus_iff_forall.1 (hγ.mem_zeroLocus t) 0
    simp only [counterexampleH2_zero] at h0; linarith
  have hγ_1 : ∀ t, γ t 1 = -10 * (z t) ^ 2 := fun t ↦ by
    have h1 := mem_zeroLocus_iff_forall.1 (hγ.mem_zeroLocus t) 1
    simp only [counterexampleH2_one] at h1; linarith [hγ_0 t]
  have hz_deriv : ∀ t, HasDerivAt z (deriv γ t 2) t := fun t ↦
    hasDerivAt_coord_of_hasDerivAt (hγ.hasDerivAt t) 2
  have hz_deriv_eq : ∀ t, deriv z t = deriv γ t 2 := fun t ↦ (hz_deriv t).deriv
  have hγ0_deriv : ∀ t, deriv γ t 0 = z t * deriv z t := fun t ↦ by
    have hsq : HasDerivAt (fun s ↦ (z s) ^ 2 / 2) (z t * deriv z t) t := by
      convert ((hz_deriv t).pow 2).div_const 2 using 1; rw [hz_deriv_eq t]; ring
    exact (hasDerivAt_coord_of_hasDerivAt (hγ.hasDerivAt t) 0).unique
      (hsq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ hγ_0 s))
  have hγ1_deriv : ∀ t, deriv γ t 1 = -20 * z t * deriv z t := fun t ↦ by
    have hsq : HasDerivAt (fun s ↦ -10 * (z s) ^ 2) (-20 * z t * deriv z t) t := by
      convert ((hz_deriv t).pow 2).const_mul (-10 : ℝ) using 1; rw [hz_deriv_eq t]; ring
    exact (hasDerivAt_coord_of_hasDerivAt (hγ.hasDerivAt t) 1).unique
      (hsq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ hγ_1 s))
  have hspeed : ∀ t, (1 + 401 * (z t) ^ 2) * (deriv z t) ^ 2 = c ^ 2 := fun t ↦ by
    have hsq : ‖deriv γ t‖ ^ 2 = c ^ 2 := by
      rw [norm_deriv_geoCurve isRegularZeroLocus_counterexampleH2
        zero_mem_zeroLocus_counterexampleH2 hv₀_mem t, hv₀_norm]
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, hγ0_deriv t, hγ1_deriv t,
      ← hz_deriv_eq t] at hsq
    linarith
  have hdz_cont : Continuous (deriv z) := by
    have heq : deriv z = fun t ↦ (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) (deriv γ t) :=
      funext hz_deriv_eq
    rw [heq]; exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp hγ.continuous_deriv
  have hdz_zero : deriv z 0 = c := by
    rw [hz_deriv_eq 0, deriv_geoCurve_zero isRegularZeroLocus_counterexampleH2
      zero_mem_zeroLocus_counterexampleH2 hv₀_mem]
    simp [v₀, u₀]
  have hdz_ne : ∀ t, deriv z t ≠ 0 := fun t ht ↦ by
    have hs := hspeed t; rw [ht] at hs; norm_num [c] at hs
  have hdz_pos : ∀ t, 0 < deriv z t := fun t ↦ by
    by_contra hle; push Not at hle
    have hmem : (0 : ℝ) ∈ Set.Icc (deriv z t) (deriv z 0) :=
      ⟨(lt_of_le_of_ne hle (hdz_ne t)).le, hdz_zero ▸ hc_pos.le⟩
    rcases le_total 0 t with ht0 | ht0
    · obtain ⟨s, _, hs⟩ := intermediate_value_Icc' ht0 hdz_cont.continuousOn hmem
      exact hdz_ne s hs
    · obtain ⟨s, _, hs⟩ := intermediate_value_Icc ht0 hdz_cont.continuousOn hmem
      exact hdz_ne s hs
  have hdz_eq : ∀ t, deriv z t = c / Real.sqrt (1 + 401 * (z t) ^ 2) := fun t ↦ by
    have hsq : (deriv z t) ^ 2 = c ^ 2 / (1 + 401 * (z t) ^ 2) :=
      eq_div_of_mul_eq (by positivity) (by linarith [hspeed t])
    rw [← Real.sqrt_sq (hdz_pos t).le, hsq, Real.sqrt_div (sq_nonneg c), Real.sqrt_sq hc_pos.le]
  have hz_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, |z t| ≤ c := fun t ht ↦ by
    have hd := dist_geoCurve_le counterexampleH2 0 v₀ t
    rw [dist_zero_right, hv₀_norm, abs_of_nonneg ht.1] at hd
    exact (norm_ge_abs_coord (γ t) 2).trans (hd.trans (by nlinarith [ht.2, hc_pos]))
  have hdz_lb : ∀ t ∈ Set.Icc (0 : ℝ) 1, (20 / 21 : ℝ) * c ≤ deriv z t := fun t ht ↦ by
    have hzsq : (z t) ^ 2 ≤ c ^ 2 := by
      simpa [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hc_pos.le).2 (hz_bound t ht)
    have hrad : 1 + 401 * (z t) ^ 2 ≤ (21 / 20 : ℝ) ^ 2 :=
      (by linarith : 1 + 401 * (z t) ^ 2 ≤ 1 + 401 * c ^ 2).trans (by norm_num [c])
    have hsqrt_le : Real.sqrt (1 + 401 * (z t) ^ 2) ≤ 21 / 20 :=
      Real.sqrt_le_iff.2 ⟨by norm_num, hrad⟩
    rw [hdz_eq t]
    have hdiv := div_le_div_of_nonneg_left hc_pos.le (Real.sqrt_pos.2 (by positivity)) hsqrt_le
    linarith
  have hz_diff : Differentiable ℝ z := fun t ↦ (hz_deriv t).differentiableAt
  have hz_lb : ∀ t ∈ Set.Icc (0 : ℝ) 1, (20 / 21 : ℝ) * c * t ≤ z t := fun t ht ↦ by
    let g : ℝ → ℝ := fun s ↦ z s - (20 / 21 : ℝ) * c * s
    have hg_mono : MonotoneOn g (Set.Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (hz_diff.continuous.sub (continuous_const.mul continuous_id)).continuousOn
        (hz_diff.sub ((differentiable_const _).mul differentiable_id)).differentiableOn
        fun s hs ↦ ?_
      have hlin : HasDerivAt (fun τ ↦ (20 / 21 : ℝ) * c * τ) ((20 / 21 : ℝ) * c) s := by
        simpa using (hasDerivAt_id s).const_mul ((20 / 21 : ℝ) * c)
      have hgs : HasDerivAt g (deriv z s - (20 / 21 : ℝ) * c) s :=
        ((hz_deriv s).sub hlin).congr_deriv (by rw [← hz_deriv_eq s])
      change 0 ≤ deriv g s; rw [hgs.deriv]; exact sub_nonneg.2 (hdz_lb s (interior_subset hs))
    have h0_le := hg_mono (Set.left_mem_Icc.2 zero_le_one) ht ht.1
    have hg0 : g 0 = 0 := by simp [g, z, γ, geoCurve_zero]
    rw [hg0] at h0_le; dsimp [g] at h0_le; linarith
  have hdz_ub : ∀ t ∈ Set.Icc (0 : ℝ) 1, deriv z t ≤ c * (1 - 120 * c ^ 2 * t ^ 2) := fun t ht ↦ by
    let u : ℝ := 401 * (z t) ^ 2
    have hzsq_le : (z t) ^ 2 ≤ c ^ 2 := by
      simpa [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hc_pos.le).2 (hz_bound t ht)
    have hu_le : u ≤ 1 / 2 := (by dsimp [u]; nlinarith : u ≤ 401 * c ^ 2).trans (by norm_num [c])
    have hu_nonneg : 0 ≤ u := by positivity
    have h1mu_pos : 0 < 1 - u / 3 := by linarith
    have hpoly : 1 ≤ (1 + u) * (1 - u / 3) ^ 2 := by
      have hdiff : (1 + u) * (1 - u / 3) ^ 2 - 1 = u * (3 - 5 * u + u ^ 2) / 9 := by ring
      have hquad : 0 ≤ 3 - 5 * u + u ^ 2 := by nlinarith [sq_nonneg u]
      have hnonneg : 0 ≤ u * (3 - 5 * u + u ^ 2) / 9 := by positivity
      linarith
    have hsqrt_ge : 1 ≤ Real.sqrt (1 + u) * (1 - u / 3) := by
      refine (sq_le_sq₀ (by norm_num) (mul_nonneg (Real.sqrt_nonneg _) h1mu_pos.le)).1 ?_
      rw [one_pow, mul_pow, Real.sq_sqrt (by linarith)]; exact hpoly
    have hdiv_le : c / Real.sqrt (1 + u) ≤ c * (1 - u / 3) := by
      rw [div_le_iff₀ (Real.sqrt_pos.2 (by linarith))]; nlinarith
    have hu_lb : 120 * c ^ 2 * t ^ 2 ≤ u / 3 := by
      have hzt := hz_lb t ht
      have h0le : 0 ≤ (20 / 21 : ℝ) * c * t :=
        mul_nonneg (mul_nonneg (by norm_num) hc_pos.le) ht.1
      have hsq_zt : ((20 / 21 : ℝ) * c * t) ^ 2 ≤ (z t) ^ 2 :=
        (sq_le_sq₀ h0le (h0le.trans hzt)).2 hzt
      dsimp [u]; nlinarith [sq_nonneg (c * t)]
    rw [hdz_eq t]; exact hdiv_le.trans (by nlinarith)
  have hz1_ub : z 1 ≤ c - 40 * c ^ 3 := by
    let f : ℝ → ℝ := fun s ↦ z s - c * (s - 40 * c ^ 2 * s ^ 3)
    have hf_anti : AntitoneOn f (Set.Icc 0 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
        (hz_diff.continuous.sub (continuous_const.mul
          (continuous_id.sub (continuous_const.mul (continuous_pow 3))))).continuousOn
        (hz_diff.sub ((differentiable_const _).mul (differentiable_id.sub
          ((differentiable_const _).mul (differentiable_pow 3))))).differentiableOn
        fun s hs ↦ ?_
      have hpow : HasDerivAt (fun τ ↦ τ ^ 3) (3 * s ^ 2) s := by simpa using hasDerivAt_pow 3 s
      have hpoly : HasDerivAt (fun τ ↦ c * (τ - 40 * c ^ 2 * τ ^ 3))
          (c * (1 - 120 * c ^ 2 * s ^ 2)) s := by
        convert ((hasDerivAt_id s).const_mul c).sub (hpow.const_mul (40 * c ^ 3)) using 1
        · funext τ; simp; ring
        · ring
      have hfs : HasDerivAt f (deriv z s - c * (1 - 120 * c ^ 2 * s ^ 2)) s :=
        ((hz_deriv s).sub hpoly).congr_deriv (by rw [← hz_deriv_eq s])
      change deriv f s ≤ 0; rw [hfs.deriv]; exact sub_nonpos.2 (hdz_ub s (interior_subset hs))
    have h1_le := hf_anti (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one)
      zero_le_one
    have hf0 : f 0 = 0 := by simp [f, z, γ, geoCurve_zero]
    rw [hf0] at h1_le; dsimp [f] at h1_le; linarith
  have hz1_sq : (z 1) ^ 2 ≤ (c - 40 * c ^ 3) ^ 2 := by
    have hz1_ge := hz_lb 1 (Set.right_mem_Icc.2 zero_le_one)
    exact (sq_le_sq₀ (by linarith) (by norm_num [c])).2 hz1_ub
  have hcoord1_lb : 4 * c ^ 3 < 10 * (c ^ 2 - (z 1) ^ 2) := by
    have hnum : 4 * c ^ 3 < 10 * (c ^ 2 - (c - 40 * c ^ 3) ^ 2) := by norm_num [c]
    nlinarith
  have hR1 :
      (geoExp counterexampleH2 0 v₀ - 0 - v₀ -
          (1 / 2 : ℝ) • secondFundamentalForm counterexampleH2 0 v₀ v₀) 1 =
        10 * (c ^ 2 - (z 1) ^ 2) := by
    have hPi : secondFundamentalForm counterexampleH2 0 v₀ v₀ =
        (c ^ 2) • WithLp.toLp 2 ![1, -20, 0] := by
      dsimp [v₀, u₀]; simp only [map_smul, smul_apply, smul_smul]
      rw [secondFundamentalForm_counterexampleH2_zero]; ring_nf
    simp only [geoExp_def]
    change (γ 1 - 0 - v₀ - (1 / 2 : ℝ) • secondFundamentalForm counterexampleH2 0 v₀ v₀) 1 = _
    rw [hPi]; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, sub_zero, hγ_1 1]
    have hv₀1 : v₀ 1 = 0 := by simp [v₀, u₀]
    rw [hv₀1]; norm_num [c]; ring
  have habs : 10 * (c ^ 2 - (z 1) ^ 2) ≤
      |(geoExp counterexampleH2 0 v₀ - 0 - v₀ -
        (1 / 2 : ℝ) • secondFundamentalForm counterexampleH2 0 v₀ v₀) 1| := by
    rw [hR1]; exact le_abs_self _
  have hc3_bd : approxConstC3 2 1 1 1 * ‖v₀‖ ^ 3 < 4 * c ^ 3 := by
    rw [hv₀_norm]
    exact mul_lt_mul_of_pos_right approxConstC3_counterexample_lt_four (by positivity)
  exact hc3_bd.trans (hcoord1_lb.trans_le (habs.trans (norm_ge_abs_coord _ 1)))
end CounterexampleTheorem1

/-! ### 4. Counterexample to literal Lemma 4 (`lemma:sec-lip`) without geodesic assumption -/
section CounterexampleLemma4NonGeodesic

/-- Unit circle constraint `h(x) = (‖x‖² - 1) / 2` in `ℝ²`. -/
def circleH1 (x : EuclideanSpace ℝ (Fin (1 + 1))) : Fin 1 → ℝ := fun _ ↦ (‖x‖ ^ 2 - 1) / 2
/-- Definitional unfolding of `circleH1`. -/
theorem circleH1_def (x : EuclideanSpace ℝ (Fin 2)) :
    circleH1 x = fun _ ↦ (‖x‖ ^ 2 - 1) / 2 := by rfl
@[simp, grind =]
theorem circleH1_apply (x : EuclideanSpace ℝ (Fin 2)) (l : Fin 1) :
    circleH1 x l = (‖x‖ ^ 2 - 1) / 2 := by rfl

/-- Non-geodesic tangent vector field `V(x) = (1 + 10 x₁)(-x₁, x₀)` on `ℝ²`. -/
def nonGeodField (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (1 + 10 * x 1) • WithLp.toLp 2 ![-x 1, x 0]
/-- Definitional unfolding of `nonGeodField`. -/
theorem nonGeodField_def (x : EuclideanSpace ℝ (Fin 2)) :
    nonGeodField x = (1 + 10 * x 1) • WithLp.toLp 2 ![-x 1, x 0] := by rfl
@[simp, grind =]
theorem nonGeodField_zero (x : EuclideanSpace ℝ (Fin 2)) :
    nonGeodField x 0 = (1 + 10 * x 1) * (-x 1) := by simp [nonGeodField_def]
@[simp, grind =]
theorem nonGeodField_one (x : EuclideanSpace ℝ (Fin 2)) :
    nonGeodField x 1 = (1 + 10 * x 1) * x 0 := by simp [nonGeodField_def]

private lemma circleH1_zero_eq_quad :
    (fun x : EuclideanSpace ℝ (Fin 2) ↦ circleH1 x 0) =
      fun x ↦ (-1 / 2 : ℝ) + (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x +
        (1 / 2 : ℝ) * (innerSL ℝ : EuclideanSpace ℝ (Fin 2) →L[ℝ]
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x x := by
  ext x; change (‖x‖ ^ 2 - 1) / 2 = (-1 / 2 : ℝ) + 0 + (1 / 2 : ℝ) * inner ℝ x x
  rw [real_inner_self_eq_norm_sq]; ring

/-- Global `C³` smoothness of `circleH1`. -/
theorem contDiff_circleH1 : ContDiff ℝ 3 circleH1 := by
  rw [contDiff_pi]; intro l; fin_cases l; dsimp
  rw [circleH1_zero_eq_quad]; exact contDiff_quad (-1 / 2) 0 (innerSL ℝ)

/-- Exact gradient `∇ h⁰(x) = x` for the unit circle constraint `circleH1`. -/
theorem gradient_circleH1 (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (fun y ↦ circleH1 y 0) x = x := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_gradient_left, circleH1_zero_eq_quad,
    fderiv_quad_eq (-1 / 2) 0 (innerSL ℝ) (fun u w ↦ real_inner_comm w u)]
  simp only [zero_add]; exact innerSL_apply_apply (𝕜 := ℝ) x v

/-- `circleH1` defines a regular zero locus on `zeroLocus circleH1`. -/
theorem isRegularZeroLocus_circleH1 : IsRegularZeroLocus circleH1 := by
  refine (isRegularZeroLocus_iff circleH1).2 ⟨contDiff_circleH1, fun x hx ↦ ?_⟩
  have h0 := mem_zeroLocus_iff_forall.1 hx 0; simp only [circleH1_apply] at h0
  have hx_ne : x ≠ 0 := fun h ↦ by simp [h] at h0
  rw [Fintype.linearIndependent_iff]; intro c hc l; fin_cases l
  rw [Fin.sum_univ_one, gradient_circleH1] at hc
  exact (smul_eq_zero.1 hc).resolve_right hx_ne

/-- Componentwise gradient lower bound `HasGradLowerBound circleH1 1`. -/
theorem hasGradLowerBound_circleH1 : HasGradLowerBound circleH1 1 := by
  refine (hasGradLowerBound_iff circleH1 1).2 ⟨zero_lt_one, fun x hx l ↦ ?_⟩
  fin_cases l; dsimp; rw [gradient_circleH1]
  have h0 := mem_zeroLocus_iff_forall.1 hx 0; simp only [circleH1_apply] at h0
  have hx_norm : ‖x‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg x), show ‖x‖ ^ 2 = 1 by linarith, Real.sqrt_one]
  linarith

/-- Second- and third-order derivative bounds `HasHigherDerivBounds circleH1 1 1`. -/
theorem hasHigherDerivBounds_circleH1 : HasHigherDerivBounds circleH1 1 1 := by
  refine (hasHigherDerivBounds_iff circleH1 1 1).2
    ⟨zero_lt_one, zero_lt_one, fun x _ l w w' ↦ ?_, fun x _ l w ↦ ?_⟩
  · fin_cases l; dsimp
    rw [circleH1_zero_eq_quad,
      fderiv_fderiv_quad_eq (-1 / 2) 0 (innerSL ℝ) (fun u v ↦ real_inner_comm v u),
      innerSL_apply_apply, one_mul]
    exact abs_real_inner_le_norm w w'
  · fin_cases l; dsimp
    rw [circleH1_zero_eq_quad,
      iteratedFDeriv_three_quad_eq_zero (-1 / 2) 0 (innerSL ℝ) (fun u v ↦ real_inner_comm v u)]
    simp only [abs_zero]; positivity

/-- The vector field `nonGeodField` is everywhere tangent to the level sets of `circleH1`. -/
theorem nonGeodField_mem_tangentSpace (x : EuclideanSpace ℝ (Fin 2)) :
    nonGeodField x ∈ tangentSpace circleH1 x := by
  rw [mem_tangentSpace_iff]; intro l; fin_cases l; dsimp
  rw [gradient_circleH1, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [nonGeodField_zero, nonGeodField_one, Real.inner_apply]; ring

/-- Counterexample to literal **Lemma 4** (`lemma:sec-lip`) without the geodesic hypothesis:
for `circleH1` and `nonGeodField`, at `x₀ = (1, 0)` we have
`‖D(y ↦ Π_y(V y, V y))(x₀)(V x₀)‖ = √401 > √5 = approxConstC3 1 1 1 1 * ‖V x₀‖³`. -/
theorem not_lemma_sec_lip_without_geodesic :
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    approxConstC3 1 1 1 1 * ‖nonGeodField x₀‖ ^ 3 <
      ‖fderiv ℝ (fun y ↦ secondFundamentalForm circleH1 y (nonGeodField y) (nonGeodField y))
        x₀ (nonGeodField x₀)‖ := by
  dsimp
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hx₀_ne : x₀ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp [x₀] at h0
  let G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun y ↦ -((1 + 10 * y 1) ^ 2) • y
  have hev :
      (fun y ↦ secondFundamentalForm circleH1 y (nonGeodField y) (nonGeodField y)) =ᶠ[𝓝 x₀] G := by
    refine Filter.eventually_of_mem (isOpen_ne.mem_nhds hx₀_ne) fun y hy ↦ ?_
    dsimp only
    have hy_sq : ‖y‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hy)
    have hV_sq : ‖nonGeodField y‖ ^ 2 = (1 + 10 * y 1) ^ 2 * ‖y‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [nonGeodField_zero, nonGeodField_one]; ring
    rw [secondFundamentalForm_of_one, gradient_circleH1, circleH1_zero_eq_quad,
      fderiv_fderiv_quad_eq (-1 / 2) 0 (innerSL ℝ) (fun u v ↦ real_inner_comm v u)]
    change - (inner ℝ (nonGeodField y) (nonGeodField y) / ‖y‖ ^ 2) • y = -((1 + 10 * y 1) ^ 2) • y
    rw [real_inner_self_eq_norm_sq, hV_sq, mul_div_cancel_right₀ _ hy_sq, neg_smul]
  have hx₀1 : x₀ 1 = 0 := by simp [x₀]
  have hG_deriv : HasFDerivAt G
      (((-20 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight x₀ +
        (-1 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) x₀ := by
    let L₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := (10 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
    have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 + 10 * y 1) L₁ x₀ := by
      have h := (hasFDerivAt_const (1 : ℝ) x₀).add L₁.hasFDerivAt; rwa [zero_add] at h
    have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 + 10 * y 1) ^ 2)
        ((2 : ℝ) • L₁) x₀ := by
      convert hlin.mul hlin using 1; · funext y; simp; ring
      · ext v; simp [hx₀1]; ring
    have hneg : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ -((1 + 10 * y 1) ^ 2))
        ((-20 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x₀ := by
      convert hsq.neg using 1; ext v; simp [L₁]; ring
    convert hneg.smul (hasFDerivAt_id x₀) using 1; · funext y; simp [G]
    · ext v; simp [hx₀1, add_comm]
  have hV₀ : nonGeodField x₀ = WithLp.toLp 2 ![0, 1] := by
    ext i; fin_cases i <;> simp [x₀, nonGeodField_zero, nonGeodField_one]
  have hV₀_norm : ‖nonGeodField x₀‖ = 1 := by
    rw [hV₀, EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
  have hfderiv_eq : fderiv ℝ
      (fun y ↦ secondFundamentalForm circleH1 y (nonGeodField y) (nonGeodField y))
      x₀ (nonGeodField x₀) = WithLp.toLp 2 ![-20, -1] := by
    rw [hev.fderiv_eq, hG_deriv.fderiv]; ext i
    fin_cases i <;> simp [x₀, hV₀, PiLp.smul_apply, smul_eq_mul]
  have hrhs_norm : ‖fderiv ℝ
      (fun y ↦ secondFundamentalForm circleH1 y (nonGeodField y) (nonGeodField y))
      x₀ (nonGeodField x₀)‖ = Real.sqrt 401 := by
    rw [hfderiv_eq, EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]; norm_num
  have hlhs : approxConstC3 1 1 1 1 * ‖nonGeodField x₀‖ ^ 3 = Real.sqrt 5 := by
    rw [hV₀_norm, one_pow, mul_one, approxConstC3_def, approxConstC2_one]; norm_num
  rw [hlhs, hrhs_norm]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
end CounterexampleLemma4NonGeodesic

/-! ### 5. Counterexample to Appendix B (`eq:lem4-nor`) along a geodesic -/
section CounterexampleEqLem4Nor

/-- Hyperbola constraint `h(x) = (x₀² - x₁² + 1) / 2` in `ℝ²`. -/
def hyperbolaH1 (x : EuclideanSpace ℝ (Fin (1 + 1))) : Fin 1 → ℝ :=
  fun _ ↦ ((x 0) ^ 2 - (x 1) ^ 2 + 1) / 2
/-- Definitional unfolding of `hyperbolaH1`. -/
theorem hyperbolaH1_def (x : EuclideanSpace ℝ (Fin 2)) :
    hyperbolaH1 x = fun _ ↦ ((x 0) ^ 2 - (x 1) ^ 2 + 1) / 2 := by rfl
@[simp, grind =]
theorem hyperbolaH1_apply (x : EuclideanSpace ℝ (Fin 2)) (l : Fin 1) :
    hyperbolaH1 x l = ((x 0) ^ 2 - (x 1) ^ 2 + 1) / 2 := by rfl

private def hypB : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) -
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
private lemma hypB_symm (u v : EuclideanSpace ℝ (Fin 2)) : hypB u v = hypB v u := by
  simp [hypB]; ring
private lemma hyperbolaH1_zero_eq_quad :
    (fun x : EuclideanSpace ℝ (Fin 2) ↦ hyperbolaH1 x 0) =
      fun x ↦ (1 / 2 : ℝ) + (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x + (1 / 2 : ℝ) * hypB x x := by
  ext x; simp [hyperbolaH1_apply, hypB]; ring

/-- Global `C³` smoothness of `hyperbolaH1`. -/
theorem contDiff_hyperbolaH1 : ContDiff ℝ 3 hyperbolaH1 := by
  rw [contDiff_pi]; intro l; fin_cases l; dsimp
  rw [hyperbolaH1_zero_eq_quad]; exact contDiff_quad (1 / 2) 0 hypB

/-- Exact gradient `∇ h⁰(x) = (x₀, -x₁)` for `hyperbolaH1`. -/
theorem gradient_hyperbolaH1 (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (fun y ↦ hyperbolaH1 y 0) x = WithLp.toLp 2 ![x 0, -x 1] := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_gradient_left, hyperbolaH1_zero_eq_quad, fderiv_quad_eq (1 / 2) 0 hypB hypB_symm]
  simp [hypB, PiLp.inner_apply, Fin.sum_univ_two]; ring

/-- `hyperbolaH1` defines a regular zero locus on `zeroLocus hyperbolaH1`. -/
theorem isRegularZeroLocus_hyperbolaH1 : IsRegularZeroLocus hyperbolaH1 := by
  refine (isRegularZeroLocus_iff hyperbolaH1).2 ⟨contDiff_hyperbolaH1, fun x hx ↦ ?_⟩
  have h0 := mem_zeroLocus_iff_forall.1 hx 0
  have hg_ne : gradient (fun y ↦ hyperbolaH1 y 0) x ≠ 0 := fun hg ↦ by
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hg
    rw [gradient_hyperbolaH1] at hc; simp at hc
    simp only [hyperbolaH1_apply] at h0; nlinarith [sq_nonneg (x 0)]
  rw [Fintype.linearIndependent_iff]; intro c hc l; fin_cases l
  rw [Fin.sum_univ_one] at hc; exact (smul_eq_zero.1 hc).resolve_right hg_ne

/-- Componentwise gradient lower bound `HasGradLowerBound hyperbolaH1 1`. -/
theorem hasGradLowerBound_hyperbolaH1 : HasGradLowerBound hyperbolaH1 1 := by
  refine (hasGradLowerBound_iff hyperbolaH1 1).2 ⟨zero_lt_one, fun x hx l ↦ ?_⟩
  fin_cases l; dsimp
  have h0 := mem_zeroLocus_iff_forall.1 hx 0; simp only [hyperbolaH1_apply] at h0
  rw [gradient_hyperbolaH1, EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two]; nlinarith [sq_nonneg (x 0)]

/-- Second- and third-order derivative bounds `HasHigherDerivBounds hyperbolaH1 1 (1/100)`. -/
theorem hasHigherDerivBounds_hyperbolaH1 : HasHigherDerivBounds hyperbolaH1 1 (1 / 100) := by
  refine (hasHigherDerivBounds_iff hyperbolaH1 1 (1 / 100)).2
    ⟨zero_lt_one, by norm_num, fun x _ l w w' ↦ ?_, fun x _ l w ↦ ?_⟩
  · fin_cases l; dsimp
    rw [hyperbolaH1_zero_eq_quad, fderiv_fderiv_quad_eq (1 / 2) 0 hypB hypB_symm]
    let w'' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![w' 0, -w' 1]
    have hinner : hypB w w' = inner ℝ w w'' := by
      simp [hypB, w'', PiLp.inner_apply, Fin.sum_univ_two]; ring
    have hw''_norm : ‖w''‖ = ‖w'‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [w'']
    rw [hinner, one_mul, ← hw''_norm]; exact abs_real_inner_le_norm w w''
  · fin_cases l; dsimp
    rw [hyperbolaH1_zero_eq_quad, iteratedFDeriv_three_quad_eq_zero (1 / 2) 0 hypB hypB_symm]
    simp only [abs_zero]; positivity

/-- Counterexample to Appendix B (`eq:lem4-nor`) along a genuine geodesic, showing necessity of
the missing factor `3` in `repairedApproxConstC3`: on `hyperbolaH1` with `L₁ = 1`, `L₂ = 1`,
`L₃ = 1 / 100`, at `x₀ = (5 / 12, 13 / 12)` and `u₀ = (13 / 12, 5 / 12)`,
`‖((d/dt) Π_{γ(t)}(γ'(t), γ'(t))|_{t=0})^⊥‖ = (1010880 / 912673) ‖u₀‖³ > (101 / 100) ‖u₀‖³`. -/
theorem not_eq_lem4_nor_missing_factor_three :
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![5 / 12, 13 / 12]
    let u₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![13 / 12, 5 / 12]
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := geoCurve hyperbolaH1 x₀ u₀
    Real.sqrt 1 * ((1 / 100 + approxConstC2 1 1 1 * 1) / 1) * ‖u₀‖ ^ 3 <
      ‖normalProj hyperbolaH1 x₀
        (deriv (fun s ↦ secondFundamentalForm hyperbolaH1 (γ s) (deriv γ s) (deriv γ s)) 0)‖ := by
  dsimp
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![5 / 12, 13 / 12]
  let u₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![13 / 12, 5 / 12]
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := geoCurve hyperbolaH1 x₀ u₀
  have hx₀ : x₀ ∈ zeroLocus hyperbolaH1 := by
    rw [mem_zeroLocus_iff_forall]; intro l; fin_cases l; simp [hyperbolaH1_apply, x₀]; norm_num
  have hu₀ : u₀ ∈ tangentSpace hyperbolaH1 x₀ := by
    rw [mem_tangentSpace_iff]; intro l; fin_cases l; dsimp
    rw [gradient_hyperbolaH1, PiLp.inner_apply, Fin.sum_univ_two]
    simp [x₀, u₀]; norm_num
  have hγ := isRegularZeroLocus_hyperbolaH1.isGeodesicCurve_geoCurve hx₀ hu₀
  have hu₀_sq : ‖u₀‖ ^ 2 = 97 / 72 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp only [u₀]; norm_num
  have hg₀_sq : ‖gradient (fun y ↦ hyperbolaH1 y 0) x₀‖ ^ 2 = 97 / 72 := by
    rw [gradient_hyperbolaH1, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [x₀]; norm_num
  have hg₀_norm : ‖gradient (fun y ↦ hyperbolaH1 y 0) x₀‖ = Real.sqrt (97 / 72) := by
    rw [← Real.sqrt_sq (norm_nonneg _), hg₀_sq]
  have hu₀_norm : ‖u₀‖ = Real.sqrt (97 / 72) := by rw [← Real.sqrt_sq (norm_nonneg _), hu₀_sq]
  have hD2_uu : fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ hyperbolaH1 z 0) y) x₀ u₀ u₀ = 1 := by
    rw [hyperbolaH1_zero_eq_quad, fderiv_fderiv_quad_eq (1 / 2) 0 hypB hypB_symm]
    simp only [hypB, sub_apply, ContinuousLinearMap.smulRight_apply, u₀]; norm_num
  have hPi0 : secondFundamentalForm hyperbolaH1 x₀ u₀ u₀ =
      (- (72 / 97 : ℝ)) • gradient (fun y ↦ hyperbolaH1 y 0) x₀ := by
    rw [secondFundamentalForm_of_one, hD2_uu, hg₀_sq, neg_smul]; norm_num
  have hD2_uPi : fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ hyperbolaH1 z 0) y) x₀ u₀
      (secondFundamentalForm hyperbolaH1 x₀ u₀ u₀) = -65 / 97 := by
    rw [hPi0, map_smul, smul_eq_mul, gradient_hyperbolaH1, hyperbolaH1_zero_eq_quad,
      fderiv_fderiv_quad_eq (1 / 2) 0 hypB hypB_symm]
    simp only [hypB, sub_apply, ContinuousLinearMap.smulRight_apply, x₀, u₀]; norm_num
  let dF₀ : EuclideanSpace ℝ (Fin 2) :=
    deriv (fun s ↦ secondFundamentalForm hyperbolaH1 (γ s) (deriv γ s) (deriv γ s)) 0
  have hinner_dF : inner ℝ dF₀ (gradient (fun y ↦ hyperbolaH1 y 0) x₀) = 195 / 97 := by
    have heq := inner_deriv_secondFundamentalForm_gradient_along_geodesic
      isRegularZeroLocus_hyperbolaH1 hγ 0 0
    change inner ℝ dF₀ (gradient (fun y ↦ hyperbolaH1 y 0) (geoCurve hyperbolaH1 x₀ u₀ 0)) = _
      at heq
    rw [geoCurve_zero, deriv_geoCurve_zero isRegularZeroLocus_hyperbolaH1 hx₀ hu₀] at heq
    have hD3_0 : iteratedFDeriv ℝ 3 (fun z ↦ hyperbolaH1 z 0) x₀ ![u₀, u₀, u₀] = 0 := by
      rw [hyperbolaH1_zero_eq_quad, iteratedFDeriv_three_quad_eq_zero (1 / 2) 0 hypB hypB_symm]
    rw [heq, hD3_0, hD2_uPi]; norm_num
  have hpos : 0 < Real.sqrt (97 / 72) := Real.sqrt_pos.2 (by norm_num)
  have hrhs : ‖normalProj hyperbolaH1 x₀ dF₀‖ = (195 / 97 : ℝ) / Real.sqrt (97 / 72) := by
    rw [normalProj_of_one, real_inner_comm, hinner_dF, hg₀_sq,
      norm_smul_of_nonneg (by norm_num), hg₀_norm]
    calc (195 / 97 : ℝ) / (97 / 72) * Real.sqrt (97 / 72)
        = (195 / 97 : ℝ) / (Real.sqrt (97 / 72) ^ 2) * Real.sqrt (97 / 72) := by
          rw [Real.sq_sqrt (by norm_num)]
      _ = (195 / 97 : ℝ) / Real.sqrt (97 / 72) := by field_simp [hpos.ne']
  have hlhs : Real.sqrt 1 * ((1 / 100 + approxConstC2 1 1 1 * 1) / 1) * ‖u₀‖ ^ 3 =
      (101 / 100 : ℝ) * (Real.sqrt (97 / 72)) ^ 3 := by
    rw [approxConstC2_one, hu₀_norm]; norm_num
  rw [hlhs, hrhs, lt_div_iff₀ hpos]
  have hpow4 : (Real.sqrt (97 / 72)) ^ 3 * Real.sqrt (97 / 72) = (97 / 72 : ℝ) ^ 2 := by
    rw [show (Real.sqrt (97 / 72)) ^ 3 * Real.sqrt (97 / 72) = (Real.sqrt (97 / 72) ^ 2) ^ 2 by
      ring, Real.sq_sqrt (by norm_num)]
  calc (101 / 100 : ℝ) * (Real.sqrt (97 / 72)) ^ 3 * Real.sqrt (97 / 72)
      = (101 / 100 : ℝ) * (97 / 72 : ℝ) ^ 2 := by rw [mul_assoc, hpow4]
    _ < 195 / 97 := by norm_num
end CounterexampleEqLem4Nor

end Papers.arxiv_2504_12631
