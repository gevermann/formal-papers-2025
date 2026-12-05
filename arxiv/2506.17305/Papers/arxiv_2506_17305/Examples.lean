module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinesha Peiris, Nadezda Sukhorukova, Julien
   Ugon, "KKT-based optimality conditions for neural network approximation", arXiv:2506.17305,
   https://arxiv.org/abs/2506.17305. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_17305.ManhattanOptimality

import Papers.arxiv_2506_17305.UniformOptimality

import Mathlib.Tactic.FinCases

/-!
# Intended-Domain Minimizer Witnesses and Non-Stationary Example

Concrete intended-domain instantiations for Vinesha Peiris, Nadezda Sukhorukova, and Julien Ugon,
*KKT-based optimality conditions for neural network approximation* (`arXiv:2506.17305v1`):

1. **Non-vacuous intended-domain minimizers**: explicit global/local minimizers on 3-point and
   4-point datasets in both no-hidden-layer (`Param0 1`) and two-unit single-hidden-layer
   (`Param1 1 2`) settings under both uniform ($L_\infty$) and Manhattan ($L_1$) losses, verifying
   the convex-hull intersection, Minkowski-sum zonotope, and no-zero-residual singleton optimality
   conditions.
2. **Non-stationary witness**: a non-optimal parameter vector failing the convex-hull condition and
   ruled out as a local minimizer by the contrapositive of
   `uniformNoHidden_localMin_zero_mem_convexHull`.

## Main declarations

- `Papers.arxiv_2506_17305.samplePoints3`, `Papers.arxiv_2506_17305.sampleQuadratic`,
  `Papers.arxiv_2506_17305.optUniformParam0`, `Papers.arxiv_2506_17305.optManhattanParam0`,
  `Papers.arxiv_2506_17305.optUniformParam1`, `Papers.arxiv_2506_17305.optManhattanParam1`.
- `Papers.arxiv_2506_17305.example_uniform_noHidden_min`,
  `Papers.arxiv_2506_17305.example_manhattan_noHidden_min`,
  `Papers.arxiv_2506_17305.example_uniform_singleHidden_min`,
  `Papers.arxiv_2506_17305.example_manhattan_singleHidden_min`,
  `Papers.arxiv_2506_17305.example_manhattan_no_zero_residual_min`.
- `Papers.arxiv_2506_17305.example_uniform_noHidden_nonstationary`.

## Source correspondence

- Non-vacuity and sanity benchmarks for Section 3.

## Formalization notes

For Section 3 formalization notes and compiling counterexamples illustrating hypothesis boundaries
(zero optimal uniform error, non-constant activation derivatives, and the block-product relaxation
in one-hidden-layer Manhattan approximation), see `Papers/arxiv_2506_17305/README.md`
(`## Formalization Notes`) and `Papers/arxiv_2506_17305/Counterexamples.lean`.
-/

@[expose] public section

open Filter Set Topology BigOperators
open scoped Pointwise
open NeuralNetwork Optimization

namespace Papers.arxiv_2506_17305

/-! ### 1. Non-Vacuous Intended-Domain Minimizers (`d = 1, N = 3`) -/

/-- Three collinear 1D dataset points `T_0 = 0`, `T_1 = 1`, `T_2 = 2`. -/
def samplePoints3 : Fin 3 → (Fin 1 → ℝ)
  | ⟨0, _⟩ => fun _ ↦ 0
  | ⟨1, _⟩ => fun _ ↦ 1
  | ⟨2, _⟩ => fun _ ↦ 2

/-- Quadratic target function `f(x) = x_0^2`. -/
def sampleQuadratic (x : Fin 1 → ℝ) : ℝ :=
  (x 0) ^ 2

/-- No-hidden-layer parameter `w = 2, w₀ = -1/2` (best uniform linear fit to `x^2` on `{0,1,2}`). -/
noncomputable def optUniformParam0 : Param0 1 :=
  (fun _ ↦ 2, -1 / 2)

/-- No-hidden-layer parameter `w = 2, w₀ = 0` (best Manhattan linear fit to `x^2` on `{0,1,2}`). -/
def optManhattanParam0 : Param0 1 :=
  (fun _ ↦ 2, 0)

/-- Two-unit single-hidden-layer parameter realizing `x ↦ 2x - 1/2` with `a = (1, 1)`. -/
noncomputable def optUniformParam1 : Param1 1 2 :=
  (((fun _ _ ↦ 1), fun j ↦ if j.val = 0 then 0 else -1 / 2), fun _ ↦ 1)

/-- Two-unit single-hidden-layer parameter realizing `x ↦ 2x` with `a = (1, 1)`. -/
def optManhattanParam1 : Param1 1 2 :=
  (((fun _ _ ↦ 1), fun _ ↦ 0), fun _ ↦ 1)

private lemma uniformLoss_samplePoints3_eq (p : Param0 1) :
    uniformLoss (fun i ↦ evalNoHidden id p (samplePoints3 i))
      (fun i ↦ sampleQuadratic (samplePoints3 i)) =
    max |p.2| (max |p.1 0 + p.2 - 1| |2 * p.1 0 + p.2 - 4|) := by
  apply le_antisymm
  · rw [uniformLoss_le_iff]
    intro i
    fin_cases i
    · simp only [Fin.isValue, samplePoints3, sampleQuadratic, evalNoHidden_apply,
        affineNoHidden_apply, Fin.sum_univ_one, mul_zero, zero_add, id_eq, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
      exact le_max_left _ _
    · simp only [Fin.isValue, samplePoints3, sampleQuadratic, evalNoHidden_apply,
        affineNoHidden_apply, Fin.sum_univ_one, mul_one, id_eq, one_pow]
      exact (le_max_left _ _).trans (le_max_right _ _)
    · simp only [Fin.isValue, samplePoints3, sampleQuadratic, evalNoHidden_apply,
        affineNoHidden_apply, Fin.sum_univ_one, id_eq]
      have hring : p.1 0 * 2 + p.2 - (2 : ℝ) ^ 2 = 2 * p.1 0 + p.2 - 4 := by ring
      rw [hring]
      exact (le_max_right _ _).trans (le_max_right _ _)
  · refine max_le ?_ (max_le ?_ ?_)
    · simpa [samplePoints3, sampleQuadratic] using
        abs_sub_le_uniformLoss (fun i ↦ evalNoHidden id p (samplePoints3 i))
          (fun i ↦ sampleQuadratic (samplePoints3 i)) 0
    · simpa [samplePoints3, sampleQuadratic] using
        abs_sub_le_uniformLoss (fun i ↦ evalNoHidden id p (samplePoints3 i))
          (fun i ↦ sampleQuadratic (samplePoints3 i)) 1
    · have h2 := abs_sub_le_uniformLoss (fun i ↦ evalNoHidden id p (samplePoints3 i))
        (fun i ↦ sampleQuadratic (samplePoints3 i)) 2
      conv_lhs at h2 =>
        simp only [Fin.isValue, samplePoints3, sampleQuadratic, evalNoHidden_apply,
          affineNoHidden_apply, Fin.sum_univ_one, id_eq]
      have hring : p.1 0 * 2 + p.2 - (2 : ℝ) ^ 2 = 2 * p.1 0 + p.2 - 4 := by ring
      rwa [hring] at h2

private lemma manhattanLoss_samplePoints3_eq (p : Param0 1) :
    manhattanLoss (fun i ↦ evalNoHidden id p (samplePoints3 i))
      (fun i ↦ sampleQuadratic (samplePoints3 i)) =
    |p.2| + |p.1 0 + p.2 - 1| + |2 * p.1 0 + p.2 - 4| := by
  rw [manhattanLoss_def]
  simp only [Fin.sum_univ_three, Fin.isValue, samplePoints3, sampleQuadratic,
    evalNoHidden_apply, affineNoHidden_apply, Fin.sum_univ_one, mul_zero, zero_add, id_eq, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, mul_one, one_pow, add_assoc]
  have hring : p.1 0 * 2 + p.2 - (2 : ℝ) ^ 2 = 2 * p.1 0 + p.2 - 4 := by ring
  rw [hring]

/-- Non-vacuous witness: `optUniformParam0` is a global (hence local) minimizer of the uniform
loss with optimal error `1/2 > 0`, and satisfies the convex-hull intersection condition. -/
theorem example_uniform_noHidden_min :
    IsLocalMin
      (fun p ↦ uniformLoss (fun i ↦ evalNoHidden id p (samplePoints3 i))
        (fun i ↦ sampleQuadratic (samplePoints3 i))) optUniformParam0 ∧
    uniformLoss (fun i ↦ evalNoHidden id optUniformParam0 (samplePoints3 i))
      (fun i ↦ sampleQuadratic (samplePoints3 i)) = 1 / 2 ∧
    let z := uniformLoss (fun i ↦ evalNoHidden id optUniformParam0 (samplePoints3 i))
      (fun i ↦ sampleQuadratic (samplePoints3 i))
    let r := residualVec (fun i ↦ evalNoHidden id optUniformParam0 (samplePoints3 i))
      (fun i ↦ sampleQuadratic (samplePoints3 i))
    ((convexHull ℝ ((featureGradNoHidden (fun _ ↦ 1) optUniformParam0 ∘ samplePoints3) ''
        (uniformPosSet r z : Set (Fin 3)))) ∩
     (convexHull ℝ ((featureGradNoHidden (fun _ ↦ 1) optUniformParam0 ∘ samplePoints3) ''
        (uniformNegSet r z : Set (Fin 3))))).Nonempty := by
  have hval : uniformLoss (fun i ↦ evalNoHidden id optUniformParam0 (samplePoints3 i))
      (fun i ↦ sampleQuadratic (samplePoints3 i)) = 1 / 2 := by
    rw [uniformLoss_samplePoints3_eq]
    dsimp [optUniformParam0]
    norm_num
  have hmin : IsLocalMin
      (fun p ↦ uniformLoss (fun i ↦ evalNoHidden id p (samplePoints3 i))
        (fun i ↦ sampleQuadratic (samplePoints3 i))) optUniformParam0 := by
    refine Filter.Eventually.of_forall fun p ↦ ?_
    dsimp only
    rw [hval, uniformLoss_samplePoints3_eq]
    have h0 : -|p.2| ≤ p.2 := neg_abs_le _
    have h1 : p.1 0 + p.2 - 1 ≤ |p.1 0 + p.2 - 1| := le_abs_self _
    have h2 : -|2 * p.1 0 + p.2 - 4| ≤ 2 * p.1 0 + p.2 - 4 := neg_abs_le _
    by_contra! hlt
    have hm0 : |p.2| < 1 / 2 := lt_of_le_of_lt (le_max_left _ _) hlt
    have hm1 : |p.1 0 + p.2 - 1| < 1 / 2 :=
      lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hlt
    have hm2 : |2 * p.1 0 + p.2 - 4| < 1 / 2 :=
      lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hlt
    linarith
  refine ⟨hmin, hval, ?_⟩
  exact uniformNoHidden_localMin_convexHull_inter_nonempty samplePoints3 sampleQuadratic hmin
    (fun _ ↦ contDiff_id.contDiffAt) (fun _ ↦ hasDerivAt_id _) (by linarith)
    (c := 1) one_ne_zero (fun _ _ ↦ rfl)

/-- Non-vacuous witness: `optManhattanParam0` is a global (hence local) minimizer of the
Manhattan loss with optimal error `1`, and satisfies the zonotope inclusion condition. -/
theorem example_manhattan_noHidden_min :
    IsLocalMin
      (fun p ↦ manhattanLoss (fun i ↦ evalNoHidden id p (samplePoints3 i))
        (fun i ↦ sampleQuadratic (samplePoints3 i))) optManhattanParam0 ∧
    manhattanLoss (fun i ↦ evalNoHidden id optManhattanParam0 (samplePoints3 i))
      (fun i ↦ sampleQuadratic (samplePoints3 i)) = 1 ∧
    let r := residualVec (fun i ↦ evalNoHidden id optManhattanParam0 (samplePoints3 i))
      (fun i ↦ sampleQuadratic (samplePoints3 i))
    let g := featureGradNoHidden (fun _ ↦ 1) optManhattanParam0 ∘ samplePoints3
    (∑ i ∈ posSet r, g i) - (∑ i ∈ negSet r, g i) ∈
      ∑ i ∈ zeroSet r, convexHull ℝ ({g i, -g i} : Set (Param0 1)) := by
  have hval : manhattanLoss (fun i ↦ evalNoHidden id optManhattanParam0 (samplePoints3 i))
      (fun i ↦ sampleQuadratic (samplePoints3 i)) = 1 := by
    rw [manhattanLoss_samplePoints3_eq]
    dsimp [optManhattanParam0]
    norm_num
  have hmin : IsLocalMin
      (fun p ↦ manhattanLoss (fun i ↦ evalNoHidden id p (samplePoints3 i))
        (fun i ↦ sampleQuadratic (samplePoints3 i))) optManhattanParam0 := by
    refine Filter.Eventually.of_forall fun p ↦ ?_
    dsimp only
    rw [hval, manhattanLoss_samplePoints3_eq]
    have h0 : -|p.2| ≤ p.2 := neg_abs_le _
    have h1 : p.1 0 + p.2 - 1 ≤ |p.1 0 + p.2 - 1| := le_abs_self _
    have h2 : -|2 * p.1 0 + p.2 - 4| ≤ 2 * p.1 0 + p.2 - 4 := neg_abs_le _
    have hnn0 : 0 ≤ |p.2| := abs_nonneg _
    have hnn2 : 0 ≤ |2 * p.1 0 + p.2 - 4| := abs_nonneg _
    linarith
  refine ⟨hmin, hval, ?_⟩
  exact manhattanNoHidden_localMin_zonotope samplePoints3 sampleQuadratic hmin
    (fun _ ↦ contDiff_id.contDiffAt) (fun _ ↦ hasDerivAt_id _)

/-- Non-vacuous witness: `optUniformParam1` is a global minimizer for a 2-unit single-hidden-layer
network (`Param1 1 2`) under uniform loss and satisfies both `0 ∈ co((g '' ℙ) ∪ ((-g) '' ℕ))`
and `co{g_i | i ∈ ℙ} ∩ co{g_i | i ∈ ℕ} ≠ ∅`. -/
theorem example_uniform_singleHidden_min :
    IsLocalMin
      (fun p ↦ uniformLoss (fun i ↦ evalSingleHidden id p (samplePoints3 i))
        (fun i ↦ sampleQuadratic (samplePoints3 i))) optUniformParam1 ∧
    let z := uniformLoss (fun i ↦ evalSingleHidden id optUniformParam1 (samplePoints3 i))
      (fun i ↦ sampleQuadratic (samplePoints3 i))
    let r := residualVec (fun i ↦ evalSingleHidden id optUniformParam1 (samplePoints3 i))
      (fun i ↦ sampleQuadratic (samplePoints3 i))
    (0 : Param1 1 2) ∈ convexHull ℝ
      ((featureGradSingleHidden id (fun _ ↦ 1) optUniformParam1 ∘ samplePoints3) ''
          (uniformPosSet r z : Set (Fin 3)) ∪
        (fun i ↦ -featureGradSingleHidden id (fun _ ↦ 1) optUniformParam1 (samplePoints3 i)) ''
          (uniformNegSet r z : Set (Fin 3))) ∧
    ((convexHull ℝ
        ((featureGradSingleHidden id (fun _ ↦ 1) optUniformParam1 ∘ samplePoints3) ''
          (uniformPosSet r z : Set (Fin 3)))) ∩
     (convexHull ℝ
        ((featureGradSingleHidden id (fun _ ↦ 1) optUniformParam1 ∘ samplePoints3) ''
          (uniformNegSet r z : Set (Fin 3))))).Nonempty := by
  have heval_opt : ∀ x : Fin 1 → ℝ,
      evalSingleHidden id optUniformParam1 x = evalNoHidden id optUniformParam0 x := by
    intro x
    simp [optUniformParam1, optUniformParam0, Fin.sum_univ_two]
    ring
  have heq_opt : (fun i ↦ evalSingleHidden id optUniformParam1 (samplePoints3 i)) =
      (fun i ↦ evalNoHidden id optUniformParam0 (samplePoints3 i)) :=
    funext fun i ↦ heval_opt (samplePoints3 i)
  have hval : uniformLoss (fun i ↦ evalSingleHidden id optUniformParam1 (samplePoints3 i))
      (fun i ↦ sampleQuadratic (samplePoints3 i)) = 1 / 2 := by
    rw [heq_opt, example_uniform_noHidden_min.2.1]
  have hmin : IsLocalMin
      (fun p ↦ uniformLoss (fun i ↦ evalSingleHidden id p (samplePoints3 i))
        (fun i ↦ sampleQuadratic (samplePoints3 i))) optUniformParam1 := by
    refine Filter.Eventually.of_forall fun p ↦ ?_
    dsimp only
    let a : ℝ := p.2 0 * p.1.1 0 0 + p.2 1 * p.1.1 1 0
    let b : ℝ := p.2 0 * p.1.2 0 + p.2 1 * p.1.2 1
    have hlin : ∀ i : Fin 3,
        evalSingleHidden id p (samplePoints3 i) =
          evalNoHidden id (fun _ ↦ a, b) (samplePoints3 i) := by
      intro i
      simp [Fin.sum_univ_two, a, b]
      ring
    have heq2 : (fun i ↦ evalSingleHidden id p (samplePoints3 i)) =
        (fun i ↦ evalNoHidden id (fun _ ↦ a, b) (samplePoints3 i)) :=
      funext hlin
    rw [heq_opt, heq2, example_uniform_noHidden_min.2.1, uniformLoss_samplePoints3_eq]
    have h0 : -|b| ≤ b := neg_abs_le _
    have h1 : a + b - 1 ≤ |a + b - 1| := le_abs_self _
    have h2 : -|2 * a + b - 4| ≤ 2 * a + b - 4 := neg_abs_le _
    by_contra! hlt
    have hm0 : |b| < 1 / 2 := lt_of_le_of_lt (le_max_left _ _) hlt
    have hm1 : |a + b - 1| < 1 / 2 :=
      lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hlt
    have hm2 : |2 * a + b - 4| < 1 / 2 :=
      lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hlt
    linarith
  refine ⟨hmin, ?_, ?_⟩
  · exact uniformSingleHidden_localMin_zero_mem_convexHull samplePoints3 sampleQuadratic hmin
      (fun _ _ ↦ contDiff_id.contDiffAt) (fun _ _ ↦ hasDerivAt_id _)
  · exact uniformSingleHidden_localMin_convexHull_inter_nonempty samplePoints3 sampleQuadratic hmin
      (fun _ _ ↦ contDiff_id.contDiffAt) (fun _ _ ↦ hasDerivAt_id _)
      (by rw [hval]; norm_num)
      ⟨0, 1, one_ne_zero, Or.inl ⟨by simp [optUniformParam1], fun _ _ ↦ rfl⟩⟩

/-- Non-vacuous witness: `optManhattanParam1` is a global minimizer for a 2-unit single-hidden-layer
network (`Param1 1 2`) under Manhattan loss and satisfies the zonotope condition. -/
theorem example_manhattan_singleHidden_min :
    IsLocalMin
      (fun p ↦ manhattanLoss (fun i ↦ evalSingleHidden id p (samplePoints3 i))
        (fun i ↦ sampleQuadratic (samplePoints3 i))) optManhattanParam1 ∧
    let r := residualVec (fun i ↦ evalSingleHidden id optManhattanParam1 (samplePoints3 i))
      (fun i ↦ sampleQuadratic (samplePoints3 i))
    let g := featureGradSingleHidden id (fun _ ↦ 1) optManhattanParam1 ∘ samplePoints3
    (∑ i ∈ posSet r, g i) - (∑ i ∈ negSet r, g i) ∈
      ∑ i ∈ zeroSet r, convexHull ℝ ({g i, -g i} : Set (Param1 1 2)) := by
  have heval_opt : ∀ x : Fin 1 → ℝ,
      evalSingleHidden id optManhattanParam1 x = evalNoHidden id optManhattanParam0 x := by
    intro x
    simp [optManhattanParam1, optManhattanParam0]
  have hmin : IsLocalMin
      (fun p ↦ manhattanLoss (fun i ↦ evalSingleHidden id p (samplePoints3 i))
        (fun i ↦ sampleQuadratic (samplePoints3 i))) optManhattanParam1 := by
    refine Filter.Eventually.of_forall fun p ↦ ?_
    dsimp only
    let a : ℝ := p.2 0 * p.1.1 0 0 + p.2 1 * p.1.1 1 0
    let b : ℝ := p.2 0 * p.1.2 0 + p.2 1 * p.1.2 1
    have hlin : ∀ i : Fin 3,
        evalSingleHidden id p (samplePoints3 i) =
          evalNoHidden id (fun _ ↦ a, b) (samplePoints3 i) := by
      intro i
      simp [Fin.sum_univ_two, a, b]
      ring
    have heq1 : (fun i ↦ evalSingleHidden id optManhattanParam1 (samplePoints3 i)) =
        (fun i ↦ evalNoHidden id optManhattanParam0 (samplePoints3 i)) :=
      funext fun i ↦ heval_opt (samplePoints3 i)
    have heq2 : (fun i ↦ evalSingleHidden id p (samplePoints3 i)) =
        (fun i ↦ evalNoHidden id (fun _ ↦ a, b) (samplePoints3 i)) :=
      funext hlin
    rw [heq1, heq2, example_manhattan_noHidden_min.2.1, manhattanLoss_samplePoints3_eq]
    dsimp only
    have h0 : -|b| ≤ b := neg_abs_le _
    have h1 : a + b - 1 ≤ |a + b - 1| := le_abs_self _
    have h2 : -|2 * a + b - 4| ≤ 2 * a + b - 4 := neg_abs_le _
    have hnn0 : 0 ≤ |b| := abs_nonneg _
    have hnn2 : 0 ≤ |2 * a + b - 4| := abs_nonneg _
    linarith
  refine ⟨hmin, ?_⟩
  exact manhattanSingleHidden_localMin_zonotope samplePoints3 sampleQuadratic hmin
    (fun _ _ ↦ contDiff_id.contDiffAt) (fun _ _ ↦ hasDerivAt_id _)

/-- Non-vacuous intended-domain global (hence local) minimizer witness for the no-zero-residual
singleton Manhattan optimality conditions (`manhattanNoHidden_localMin_no_zero_residual` and
`manhattanSingleHidden_localMin_no_zero_residual`, where `zeroSet r = ∅`) on `{-2, -1, 1, 2}`
with target `f(x) = (2/3) x^2 - 5/3`. -/
theorem example_manhattan_no_zero_residual_min :
    let T : Fin 4 → (Fin 1 → ℝ)
      | ⟨0, _⟩ => fun _ ↦ -2
      | ⟨1, _⟩ => fun _ ↦ -1
      | ⟨2, _⟩ => fun _ ↦ 1
      | ⟨3, _⟩ => fun _ ↦ 2
    let f : (Fin 1 → ℝ) → ℝ := fun x ↦ (2 / 3 : ℝ) * (x 0) ^ 2 - 5 / 3
    let p₀ : Param0 1 := (fun _ ↦ 0, 0)
    let p₁ : Param1 1 2 := (((fun _ _ ↦ 0), fun _ ↦ 0), fun _ ↦ 1)
    let r₀ := residualVec (fun i ↦ evalNoHidden id p₀ (T i)) (fun i ↦ f (T i))
    let g₀ := featureGradNoHidden (fun _ ↦ 1) p₀ ∘ T
    let r₁ := residualVec (fun i ↦ evalSingleHidden id p₁ (T i)) (fun i ↦ f (T i))
    let g₁ := featureGradSingleHidden id (fun _ ↦ 1) p₁ ∘ T
    (IsLocalMin
        (fun p ↦ manhattanLoss (fun i ↦ evalNoHidden id p (T i)) (fun i ↦ f (T i))) p₀ ∧
      (∀ i : Fin 4, evalNoHidden id p₀ (T i) ≠ f (T i)) ∧
      ∑ i ∈ posSet r₀, g₀ i = ∑ i ∈ negSet r₀, g₀ i) ∧
    (IsLocalMin
        (fun p ↦ manhattanLoss (fun i ↦ evalSingleHidden id p (T i)) (fun i ↦ f (T i))) p₁ ∧
      (∀ i : Fin 4, evalSingleHidden id p₁ (T i) ≠ f (T i)) ∧
      ∑ i ∈ posSet r₁, g₁ i = ∑ i ∈ negSet r₁, g₁ i) := by
  intro T f p₀ p₁ r₀ g₀ r₁ g₁
  have hloss_eq : ∀ p : Param0 1,
      manhattanLoss (fun i ↦ evalNoHidden id p (T i)) (fun i ↦ f (T i)) =
        |-2 * p.1 0 + p.2 - 1| + |-p.1 0 + p.2 + 1| + |p.1 0 + p.2 + 1| +
          |2 * p.1 0 + p.2 - 1| := by
    intro p
    rw [manhattanLoss_def, Fin.sum_univ_four]
    simp only [Fin.isValue, T, f, evalNoHidden_apply, affineNoHidden_apply, Fin.sum_univ_one,
      id_eq]
    have h0 : p.1 0 * (-2) + p.2 - ((2 / 3 : ℝ) * (-2) ^ 2 - 5 / 3) = -2 * p.1 0 + p.2 - 1 := by
      ring
    have h1 : p.1 0 * (-1) + p.2 - ((2 / 3 : ℝ) * (-1) ^ 2 - 5 / 3) = -p.1 0 + p.2 + 1 := by
      ring
    have h2 : p.1 0 * 1 + p.2 - ((2 / 3 : ℝ) * 1 ^ 2 - 5 / 3) = p.1 0 + p.2 + 1 := by ring
    have h3 : p.1 0 * 2 + p.2 - ((2 / 3 : ℝ) * 2 ^ 2 - 5 / 3) = 2 * p.1 0 + p.2 - 1 := by ring
    rw [h0, h1, h2, h3]
  have hbound : ∀ (a b : ℝ),
      4 ≤ |-2 * a + b - 1| + |-a + b + 1| + |a + b + 1| + |2 * a + b - 1| := by
    intro a b
    have h12 : |a + 2| ≤ |-2 * a + b - 1| + |-a + b + 1| := by
      have h := abs_add_le (2 * a - b + 1) (-a + b + 1)
      have hneg : |2 * a - b + 1| = |-2 * a + b - 1| := by
        rw [← abs_neg (2 * a - b + 1)]
        ring_nf
      have hsum : (2 * a - b + 1) + (-a + b + 1) = a + 2 := by ring
      rw [hsum, hneg] at h
      exact h
    have h34 : |2 - a| ≤ |a + b + 1| + |2 * a + b - 1| := by
      have h := abs_add_le (a + b + 1) (-2 * a - b + 1)
      have hneg : |-2 * a - b + 1| = |2 * a + b - 1| := by
        rw [← abs_neg (-2 * a - b + 1)]
        ring_nf
      have hsum : (a + b + 1) + (-2 * a - b + 1) = 2 - a := by ring
      rw [hsum, hneg] at h
      exact h
    have h1234 : (4 : ℝ) ≤ |a + 2| + |2 - a| := by
      have h := abs_add_le (a + 2) (2 - a)
      have hsum : (a + 2) + (2 - a) = 4 := by ring
      rw [hsum, abs_of_pos (by norm_num)] at h
      exact h
    linarith
  have hval0 : manhattanLoss (fun i ↦ evalNoHidden id p₀ (T i)) (fun i ↦ f (T i)) = 4 := by
    rw [hloss_eq]
    dsimp [p₀]
    norm_num
  have hmin0 : IsLocalMin
      (fun p ↦ manhattanLoss (fun i ↦ evalNoHidden id p (T i)) (fun i ↦ f (T i))) p₀ := by
    refine Filter.Eventually.of_forall fun p ↦ ?_
    dsimp only
    rw [hval0, hloss_eq]
    exact hbound (p.1 0) p.2
  have hnozero0 : ∀ i : Fin 4, evalNoHidden id p₀ (T i) ≠ f (T i) := by
    intro i
    fin_cases i <;> simp [T, f, p₀] <;> norm_num
  have heval1 : ∀ x : Fin 1 → ℝ, evalSingleHidden id p₁ x = evalNoHidden id p₀ x := by
    intro x
    simp [p₁, p₀]
  have hmin1 : IsLocalMin
      (fun p ↦ manhattanLoss (fun i ↦ evalSingleHidden id p (T i)) (fun i ↦ f (T i))) p₁ := by
    refine Filter.Eventually.of_forall fun p ↦ ?_
    dsimp only
    let a : ℝ := p.2 0 * p.1.1 0 0 + p.2 1 * p.1.1 1 0
    let b : ℝ := p.2 0 * p.1.2 0 + p.2 1 * p.1.2 1
    have hlin : ∀ i : Fin 4,
        evalSingleHidden id p (T i) = evalNoHidden id (fun _ ↦ a, b) (T i) := by
      intro i
      simp [Fin.sum_univ_two, a, b]
      ring
    have heq1 : (fun i ↦ evalSingleHidden id p₁ (T i)) =
        (fun i ↦ evalNoHidden id p₀ (T i)) :=
      funext fun i ↦ heval1 (T i)
    have heq2 : (fun i ↦ evalSingleHidden id p (T i)) =
        (fun i ↦ evalNoHidden id (fun _ ↦ a, b) (T i)) :=
      funext hlin
    rw [heq1, heq2, hval0, hloss_eq]
    exact hbound a b
  have hnozero1 : ∀ i : Fin 4, evalSingleHidden id p₁ (T i) ≠ f (T i) := by
    intro i
    rw [heval1]
    exact hnozero0 i
  refine ⟨⟨hmin0, hnozero0, ?_⟩, ⟨hmin1, hnozero1, ?_⟩⟩
  · exact manhattanNoHidden_localMin_no_zero_residual T f hmin0
      (fun _ ↦ contDiff_id.contDiffAt) (fun _ ↦ hasDerivAt_id _) hnozero0
  · exact manhattanSingleHidden_localMin_no_zero_residual T f hmin1
      (fun _ _ ↦ contDiff_id.contDiffAt) (fun _ _ ↦ hasDerivAt_id _) hnozero1

/-! ### 2. Non-Stationary Witness -/

/-- Non-stationary witness: `p = (0, 10) : Param0 1` on `samplePoints3` and `sampleQuadratic`
has strictly positive residuals `(10, 9, 6)` with uniform error `z = 10` attained solely at
`i = 0` (`ℙ = {0}`, `ℕ = ∅`), so `0 ∉ co((g '' ℙ) ∪ ((-g) '' ℕ))` and hence `p` is not a local
minimizer (by the contrapositive of `uniformNoHidden_localMin_zero_mem_convexHull`). -/
theorem example_uniform_noHidden_nonstationary :
    let p : Param0 1 := (fun _ ↦ 0, 10)
    let z := uniformLoss (fun i ↦ evalNoHidden id p (samplePoints3 i))
      (fun i ↦ sampleQuadratic (samplePoints3 i))
    let r := residualVec (fun i ↦ evalNoHidden id p (samplePoints3 i))
      (fun i ↦ sampleQuadratic (samplePoints3 i))
    (0 : Param0 1) ∉ convexHull ℝ
      ((featureGradNoHidden (fun _ ↦ 1) p ∘ samplePoints3) '' (uniformPosSet r z : Set (Fin 3)) ∪
        (fun i ↦ -featureGradNoHidden (fun _ ↦ 1) p (samplePoints3 i)) ''
          (uniformNegSet r z : Set (Fin 3))) ∧
    ¬ IsLocalMin
      (fun q ↦ uniformLoss (fun i ↦ evalNoHidden id q (samplePoints3 i))
        (fun i ↦ sampleQuadratic (samplePoints3 i))) p := by
  intro p z r
  have hz : z = 10 := by
    dsimp only [z]
    rw [uniformLoss_samplePoints3_eq]
    dsimp [p]
    norm_num
  have hP : uniformPosSet r z = {0} := by
    ext i
    fin_cases i <;> simp [r, hz, p, samplePoints3, sampleQuadratic]
  have hN : uniformNegSet r z = ∅ := by
    ext i
    fin_cases i <;> simp [r, hz, p, samplePoints3, sampleQuadratic] <;> norm_num
  have hnotmem : (0 : Param0 1) ∉ convexHull ℝ
      ((featureGradNoHidden (fun _ ↦ 1) p ∘ samplePoints3) ''
          (uniformPosSet r z : Set (Fin 3)) ∪
        (fun i ↦ -featureGradNoHidden (fun _ ↦ 1) p (samplePoints3 i)) ''
          (uniformNegSet r z : Set (Fin 3))) := by
    simp only [Function.comp_apply]
    rw [zero_mem_convexHull_pos_neg_iff (uniformPosSet r z) (uniformNegSet r z)]
    rintro ⟨lamP, lamN, _, _, hsum1, hvec⟩
    rw [hP, hN] at hsum1 hvec
    simp only [Finset.sum_singleton, Finset.sum_empty, add_zero] at hsum1 hvec
    have h2 := congr_arg Prod.snd hvec
    simp only [Prod.smul_snd, smul_eq_mul, featureGradNoHidden_snd, Prod.snd_zero] at h2
    linarith
  refine ⟨hnotmem, fun hmin ↦ hnotmem ?_⟩
  exact uniformNoHidden_localMin_zero_mem_convexHull samplePoints3 sampleQuadratic hmin
    (fun _ ↦ contDiff_id.contDiffAt) (fun _ ↦ hasDerivAt_id _)

end Papers.arxiv_2506_17305
