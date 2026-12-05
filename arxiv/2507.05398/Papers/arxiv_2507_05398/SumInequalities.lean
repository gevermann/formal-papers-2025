module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: M. H. M. Rashid, "Certain Upper Bounds on
the A-Numerical Radius of Operators in Semi-Hilbertian Spaces and Their Applications",
arXiv:2507.05398 (v1), https://arxiv.org/abs/2507.05398v1. Original paper copyright (c) 2025
M. H. M. Rashid, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See Papers/arxiv_2507_05398/README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.SemiHilbert

import Papers.arxiv_2507_05398.Preliminaries

/-!
# Inequalities for the Sum of Two Semi-Hilbertian Operators

This module formalizes the `A`-operator seminorm and `A`-numerical radius inequalities for the sum
`T + S` of two `A`-adjointable operators on a semi-Hilbertian space from Section 4 of
M. H. M. Rashid, *Certain Upper Bounds on the A-Numerical Radius of Operators in Semi-Hilbertian
Spaces and Their Applications* (`arXiv:2507.05398v1`).

Given a positive operator `0 ≤ A` on a complete Hilbert space `H` over `𝕜` (`[RCLike 𝕜]`) and
`A`-adjointable operators `T, S`, we prove:
* a refinement of the squared triangle inequality for `A.deformedOpSeminorm (T + S)` in terms of
  `A.semiAdjoint T ∘L T ± A.semiAdjoint S ∘L S` and `A.semiNumericalRadius (A.semiAdjoint S ∘L T)`;
* a one-parameter family of upper bounds on `A.deformedOpSeminorm (T + S) ^ 2` for `α ∈ [0, 1]`
  (extended to all `0 ≤ α`), together with the comparison showing that for `α ∈ [0, 1]` this bound
  is at most `(A.deformedOpSeminorm T + A.deformedOpSeminorm S) ^ 2`;
* a corresponding upper bound on `A.semiNumericalRadius (T + S) ^ 2`;
* concrete `2 × 2` operator witnesses on `EuclideanSpace ℂ (Fin 2)` refuting unconstrained
  negative parameters `α < 1 - √2` and demonstrating strict improvement over the classical
  `A`-seminorm triangle inequality when `A ≠ 1` and `A.semiAdjoint T ≠ T.adjoint`.

## Main declarations

* `Papers.arxiv_2507_05398.sq_deformedOpSeminorm_add_le`
* `Papers.arxiv_2507_05398.sq_deformedOpSeminorm_add_le_sqrt_add_convex`
* `Papers.arxiv_2507_05398.sq_deformedOpSeminorm_add_le_sqrt_of_nonneg`
* `Papers.arxiv_2507_05398.sqrt_deformedOpSeminorm_sq_add_le`
* `Papers.arxiv_2507_05398.theorem42_rhs_le_sq_add_deformedOpSeminorm`
* `Papers.arxiv_2507_05398.exists_counterexample_theorem42_unconstrained_alpha`
* `Papers.arxiv_2507_05398.sq_semiNumericalRadius_add_le`
* `Papers.arxiv_2507_05398.exists_strict_triangle_refinement_finTwo`

## Source correspondence

Cites `arXiv:2507.05398v1` (`MOHD-2.tex`, Section 4):
* Theorem 4.1 (`theorem4.1`): `Papers.arxiv_2507_05398.sq_deformedOpSeminorm_add_le`.
* Example 4.2 and Example 4.6 (strict triangle-inequality refinement on `EuclideanSpace ℂ (Fin 2)`
  with `A = [[1, -1], [-1, 2]]`):
  `Papers.arxiv_2507_05398.exists_strict_triangle_refinement_finTwo`.
* Theorem 4.3 (`Theorem4.2`, eq. `Comb2`):
  `Papers.arxiv_2507_05398.sq_deformedOpSeminorm_add_le_sqrt_add_convex`,
  `Papers.arxiv_2507_05398.sq_deformedOpSeminorm_add_le_sqrt_of_nonneg`,
  `Papers.arxiv_2507_05398.exists_counterexample_theorem42_unconstrained_alpha`.
* Remark 4.4 and Remark 4.5:
  `Papers.arxiv_2507_05398.sqrt_deformedOpSeminorm_sq_add_le`,
  `Papers.arxiv_2507_05398.theorem42_rhs_le_sq_add_deformedOpSeminorm`.
* Theorem 4.7 (unlabelled theorem in Section 4):
  `Papers.arxiv_2507_05398.sq_semiNumericalRadius_add_le`.

## Formalization Notes

In `arXiv:2507.05398v1` (`MOHD-2.tex`, Section 4), Theorem 4.3 (`Theorem4.2`, eq. `Comb2`) omits
the parameter domain `α ∈ [0, 1]` inherited from Lemma 2.12 (`Comb1`, eq. `COmb-A1`), and
Remark 4.5 similarly uses `1 - α ≥ 0` (`α ≤ 1`) when bounding the right-hand side above by
`(‖T‖_A + ‖S‖_A)^2`. The inequality of Theorem 4.3 holds for `α ∈ [0, 1]`
(`Papers.arxiv_2507_05398.sq_deformedOpSeminorm_add_le_sqrt_add_convex`) and extends by
monotonicity of the coefficient of `α` to all `0 ≤ α`
(`Papers.arxiv_2507_05398.sq_deformedOpSeminorm_add_le_sqrt_of_nonneg`), whereas for
unconstrained `α : ℝ` it fails whenever `α < 1 - √2` (for instance `α = -1`) on
`EuclideanSpace ℂ (Fin 2)`
(`Papers.arxiv_2507_05398.exists_counterexample_theorem42_unconstrained_alpha`).
-/

public section

namespace Papers.arxiv_2507_05398

open ContinuousLinearMap
open scoped ComplexConjugate InnerProductSpace

/-! ### Sum Inequalities for `A`-Adjointable Operators -/

section PreHilbertHelpers

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

private lemma norm_deformedInner_comm {A : H →L[𝕜] H} (hA : 0 ≤ A) (x y : H) :
    ‖A.deformedInner x y‖ = ‖A.deformedInner y x‖ := by
  rw [← deformedInner_conj hA y x, RCLike.norm_conj]

private lemma norm_deformedInner_unit_self_le {A B : H →L[𝕜] H} (hA : 0 ≤ A)
    (hB : A.IsSemiBounded B) {x : H} (hx : A.deformedNorm x = 1) :
    ‖⟪x, A (B x)⟫_𝕜‖ ≤ A.deformedOpSeminorm B :=
  (norm_deformedInner_self_le_semiNumericalRadius hA hB hx).trans
    (ContinuousLinearMap.semiNumericalRadius_le_deformedOpSeminorm hA hB)

private lemma deformedOpSeminorm_sq_le_of_unit_inner {A B : H →L[𝕜] H} (hA : 0 ≤ A)
    (hB : A.IsSemiBounded B) {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ x y : H, A.deformedNorm x = 1 → A.deformedNorm y = 1 → ‖⟪y, A (B x)⟫_𝕜‖ ^ 2 ≤ R) :
    A.deformedOpSeminorm B ^ 2 ≤ R := by
  have hle : A.deformedOpSeminorm B ≤ Real.sqrt R := by
    rw [deformedOpSeminorm_eq_sSup_inner hA hB]
    refine Real.sSup_le ?_ (Real.sqrt_nonneg R)
    rintro _ ⟨y, x, hy, hx, rfl⟩
    exact Real.le_sqrt_of_sq_le (h x y hx hy)
  calc A.deformedOpSeminorm B ^ 2
      ≤ Real.sqrt R ^ 2 := pow_le_pow_left₀ (deformedOpSeminorm_nonneg A B) hle 2
    _ = R := Real.sq_sqrt hR

end PreHilbertHelpers

section SumInequalities

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

private lemma norm_deformedInner_apply_le_semiNumericalRadius {A T S : H →L[𝕜] H} (hA : 0 ≤ A)
    (hT : A.HasSemiAdjoint T) (hS : A.HasSemiAdjoint S) {x : H} (hx : A.deformedNorm x = 1) :
    ‖A.deformedInner (T x) (S x)‖ ≤ A.semiNumericalRadius (A.semiAdjoint S ∘L T) := by
  have hST : A.IsSemiBounded (A.semiAdjoint S ∘L T) :=
    ((hasSemiAdjoint_semiAdjoint hA hS).comp hT).isSemiBounded hA
  rw [norm_deformedInner_comm hA, deformedInner_apply, ← deformedInner_semiAdjoint_right hA hS,
    ← comp_apply]
  exact norm_deformedInner_self_le_semiNumericalRadius hA hST hx

private lemma semiNumericalRadius_semiAdjoint_comp_le {A T S : H →L[𝕜] H} (hA : 0 ≤ A)
    (hT : A.HasSemiAdjoint T) (hS : A.HasSemiAdjoint S) :
    A.semiNumericalRadius (A.semiAdjoint S ∘L T) ≤
      A.deformedOpSeminorm T * A.deformedOpSeminorm S := by
  have hS' : A.HasSemiAdjoint (A.semiAdjoint S) := hasSemiAdjoint_semiAdjoint hA hS
  calc A.semiNumericalRadius (A.semiAdjoint S ∘L T)
      ≤ A.deformedOpSeminorm (A.semiAdjoint S ∘L T) :=
        semiNumericalRadius_le_deformedOpSeminorm hA ((hS'.comp hT).isSemiBounded hA)
    _ ≤ A.deformedOpSeminorm (A.semiAdjoint S) * A.deformedOpSeminorm T :=
        deformedOpSeminorm_comp_le (hS'.isSemiBounded hA) (hT.isSemiBounded hA)
    _ = A.deformedOpSeminorm T * A.deformedOpSeminorm S := by
        rw [deformedOpSeminorm_semiAdjoint hA hS, mul_comm]

private lemma sq_norm_deformedInner_self_apply_le {A T : H →L[𝕜] H} (hA : 0 ≤ A)
    (hT : A.HasSemiAdjoint T) {a : H} (ha : A.deformedNorm a = 1) :
    ‖A.deformedInner (T a) (T a)‖ ^ 2 ≤
      RCLike.re ⟪a, A (((A.semiAdjoint T ∘L T) ^ 2) a)⟫_𝕜 := by
  set P : H →L[𝕜] H := A.semiAdjoint T ∘L T
  have hP : A.HasSemiAdjoint P := (hasSemiAdjoint_semiAdjoint hA hT).comp hT
  have h1 : ‖A.deformedInner (T a) (T a)‖ ≤ A.deformedNorm (P a) := by
    rw [deformedInner_apply, ← deformedInner_semiAdjoint_right hA hT a (T a)]
    simpa only [P, comp_apply, ha, one_mul] using norm_deformedInner_le hA a (P a)
  have hsq : A.deformedNorm (P a) ^ 2 = RCLike.re ⟪a, A ((P ^ 2) a)⟫_𝕜 := by
    rw [← re_deformedInner_semiAdjoint_comp_self hA hP a,
      semiAdjoint_semiAdjoint_comp_self hA hT, ← mul_def, ← sq]
  exact hsq ▸ pow_le_pow_left₀ (norm_nonneg _) h1 2

/-- **Refined squared triangle inequality for `A.deformedOpSeminorm`**: for `0 ≤ A` and
`A`-adjointable operators `T, S : H →L[𝕜] H`, `A.deformedOpSeminorm (T + S) ^ 2` is bounded above
by `(1 / 2) * (‖T^{\sharp_A} T + S^{\sharp_A} S‖_A + ‖T^{\sharp_A} T - S^{\sharp_A} S‖_A) +
‖T‖_A ‖S‖_A + 2 w_A(S^{\sharp_A} T)`. -/
theorem sq_deformedOpSeminorm_add_le {A T S : H →L[𝕜] H} (hA : 0 ≤ A)
    (hT : A.HasSemiAdjoint T) (hS : A.HasSemiAdjoint S) :
    A.deformedOpSeminorm (T + S) ^ 2 ≤
      (1 / 2) * (A.deformedOpSeminorm (A.semiAdjoint T ∘L T + A.semiAdjoint S ∘L S) +
        A.deformedOpSeminorm (A.semiAdjoint T ∘L T - A.semiAdjoint S ∘L S)) +
      A.deformedOpSeminorm T * A.deformedOpSeminorm S +
      2 * A.semiNumericalRadius (A.semiAdjoint S ∘L T) := by
  set PT : H →L[𝕜] H := A.semiAdjoint T ∘L T
  set PS : H →L[𝕜] H := A.semiAdjoint S ∘L S
  have hPT : A.HasSemiAdjoint PT := (hasSemiAdjoint_semiAdjoint hA hT).comp hT
  have hPS : A.HasSemiAdjoint PS := (hasSemiAdjoint_semiAdjoint hA hS).comp hS
  have hR : 0 ≤ (1 / 2) * (A.deformedOpSeminorm (PT + PS) + A.deformedOpSeminorm (PT - PS)) +
      A.deformedOpSeminorm T * A.deformedOpSeminorm S +
      2 * A.semiNumericalRadius (A.semiAdjoint S ∘L T) := by
    have h1 := deformedOpSeminorm_nonneg A (PT + PS)
    have h2 := deformedOpSeminorm_nonneg A (PT - PS)
    have h3 := mul_nonneg (deformedOpSeminorm_nonneg A T) (deformedOpSeminorm_nonneg A S)
    have h4 := semiNumericalRadius_nonneg A (A.semiAdjoint S ∘L T)
    linarith
  refine deformedOpSeminorm_sq_le_of_unit_inner hA ((hT.add hS).isSemiBounded hA) hR ?_
  intro x y hx hy
  have htri : ‖⟪y, A ((T + S) x)⟫_𝕜‖ ≤
      ‖A.deformedInner (T x) y‖ + ‖A.deformedInner y (S x)‖ := by
    rw [add_apply, map_add, inner_add_right, norm_deformedInner_comm hA (T x) y,
      deformedInner_apply, deformedInner_apply]
    exact norm_add_le _ _
  have hq := htri.trans (norm_deformedInner_add_le_sqrt_max hA (T x) (S x) hy)
  set u : ℝ := A.deformedNorm (T x)
  set v : ℝ := A.deformedNorm (S x)
  have hu : 0 ≤ u := deformedNorm_nonneg A (T x)
  have hv : 0 ≤ v := deformedNorm_nonneg A (S x)
  have hrad_nonneg : 0 ≤ (u + v) * max u v + 2 * ‖A.deformedInner (T x) (S x)‖ := by
    have hmax_nonneg : 0 ≤ max u v := hu.trans (le_max_left u v)
    positivity
  have hsq : ‖⟪y, A ((T + S) x)⟫_𝕜‖ ^ 2 ≤
      (u + v) * max u v + 2 * ‖A.deformedInner (T x) (S x)‖ :=
    (pow_le_pow_left₀ (norm_nonneg _) hq 2).trans_eq (Real.sq_sqrt hrad_nonneg)
  have hmax_id : (u + v) * max u v =
      (1 / 2) * ((u ^ 2 + v ^ 2) + |u ^ 2 - v ^ 2|) + u * v := by
    rcases le_total u v with huv | hvu
    · have huv2 : u ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ hu huv 2
      rw [max_eq_right huv, abs_of_nonpos (sub_nonpos.mpr huv2)]
      ring
    · have hvu2 : v ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hv hvu 2
      rw [max_eq_left hvu, abs_of_nonneg (sub_nonneg.mpr hvu2)]
      ring
  have hsum_le : u ^ 2 + v ^ 2 ≤ A.deformedOpSeminorm (PT + PS) := by
    rw [← re_deformedInner_semiAdjoint_comp_self hA hT x,
      ← re_deformedInner_semiAdjoint_comp_self hA hS x]
    calc RCLike.re ⟪x, A (PT x)⟫_𝕜 + RCLike.re ⟪x, A (PS x)⟫_𝕜
        = RCLike.re ⟪x, A ((PT + PS) x)⟫_𝕜 := by
          rw [add_apply, map_add, inner_add_right, map_add]
      _ ≤ ‖⟪x, A ((PT + PS) x)⟫_𝕜‖ := RCLike.re_le_norm _
      _ ≤ A.deformedOpSeminorm (PT + PS) :=
          norm_deformedInner_unit_self_le hA ((hPT.add hPS).isSemiBounded hA) hx
  have hdiff_le : |u ^ 2 - v ^ 2| ≤ A.deformedOpSeminorm (PT - PS) := by
    rw [← re_deformedInner_semiAdjoint_comp_self hA hT x,
      ← re_deformedInner_semiAdjoint_comp_self hA hS x]
    calc |RCLike.re ⟪x, A (PT x)⟫_𝕜 - RCLike.re ⟪x, A (PS x)⟫_𝕜|
        = |RCLike.re ⟪x, A ((PT - PS) x)⟫_𝕜| := by
          rw [sub_apply, map_sub, inner_sub_right, map_sub]
      _ ≤ ‖⟪x, A ((PT - PS) x)⟫_𝕜‖ := RCLike.abs_re_le_norm _
      _ ≤ A.deformedOpSeminorm (PT - PS) :=
          norm_deformedInner_unit_self_le hA ((hPT.sub hPS).isSemiBounded hA) hx
  have hprod_le : u * v ≤ A.deformedOpSeminorm T * A.deformedOpSeminorm S := by
    have hu_le : u ≤ A.deformedOpSeminorm T := by
      simpa only [u, hx, mul_one] using deformedNorm_apply_le (hT.isSemiBounded hA) x
    have hv_le : v ≤ A.deformedOpSeminorm S := by
      simpa only [v, hx, mul_one] using deformedNorm_apply_le (hS.isSemiBounded hA) x
    exact mul_le_mul hu_le hv_le hv (deformedOpSeminorm_nonneg A T)
  have hnr := norm_deformedInner_apply_le_semiNumericalRadius hA hT hS hx
  linarith

/-- **One-parameter convex Euclidean-norm upper bound on `A.deformedOpSeminorm (T + S) ^ 2`**:
for `0 ≤ A`, `A`-adjointable operators `T, S : H →L[𝕜] H`, and `α ∈ [0, 1]`,
`A.deformedOpSeminorm (T + S) ^ 2` is bounded above by
`√(‖(T^{\sharp_A} T)^2 + (S^{\sharp_A} S)^2‖_A + 2 w_A(S^{\sharp_A} T)^2) +
(α + 1) ‖T‖_A ‖S‖_A + (1 - α) w_A(S^{\sharp_A} T)`. -/
theorem sq_deformedOpSeminorm_add_le_sqrt_add_convex {A T S : H →L[𝕜] H} (hA : 0 ≤ A)
    (hT : A.HasSemiAdjoint T) (hS : A.HasSemiAdjoint S) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    A.deformedOpSeminorm (T + S) ^ 2 ≤
      Real.sqrt (A.deformedOpSeminorm ((A.semiAdjoint T ∘L T) ^ 2 + (A.semiAdjoint S ∘L S) ^ 2) +
        2 * A.semiNumericalRadius (A.semiAdjoint S ∘L T) ^ 2) +
      (α + 1) * A.deformedOpSeminorm T * A.deformedOpSeminorm S +
      (1 - α) * A.semiNumericalRadius (A.semiAdjoint S ∘L T) := by
  set PT : H →L[𝕜] H := A.semiAdjoint T ∘L T
  set PS : H →L[𝕜] H := A.semiAdjoint S ∘L S
  have hPT2 : A.HasSemiAdjoint (PT ^ 2) := ((hasSemiAdjoint_semiAdjoint hA hT).comp hT).pow 2
  have hPS2 : A.HasSemiAdjoint (PS ^ 2) := ((hasSemiAdjoint_semiAdjoint hA hS).comp hS).pow 2
  have hα_add : 0 ≤ α + 1 := by linarith [hα.1]
  have hα_sub : 0 ≤ 1 - α := sub_nonneg.mpr hα.2
  have hR : 0 ≤ Real.sqrt (A.deformedOpSeminorm (PT ^ 2 + PS ^ 2) +
        2 * A.semiNumericalRadius (A.semiAdjoint S ∘L T) ^ 2) +
      (α + 1) * A.deformedOpSeminorm T * A.deformedOpSeminorm S +
      (1 - α) * A.semiNumericalRadius (A.semiAdjoint S ∘L T) := by
    have h1 := Real.sqrt_nonneg (A.deformedOpSeminorm (PT ^ 2 + PS ^ 2) +
      2 * A.semiNumericalRadius (A.semiAdjoint S ∘L T) ^ 2)
    have h2 : 0 ≤ (α + 1) * A.deformedOpSeminorm T * A.deformedOpSeminorm S :=
      mul_nonneg (mul_nonneg hα_add (deformedOpSeminorm_nonneg A T))
        (deformedOpSeminorm_nonneg A S)
    have h3 : 0 ≤ (1 - α) * A.semiNumericalRadius (A.semiAdjoint S ∘L T) :=
      mul_nonneg hα_sub (semiNumericalRadius_nonneg A _)
    linarith
  refine deformedOpSeminorm_sq_le_of_unit_inner hA ((hT.add hS).isSemiBounded hA) hR ?_
  intro a b ha hb
  have htri : ‖⟪b, A ((T + S) a)⟫_𝕜‖ ^ 2 ≤
      (‖A.deformedInner (T a) b‖ + ‖A.deformedInner b (S a)‖) ^ 2 := by
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [add_apply, map_add, inner_add_right, norm_deformedInner_comm hA (T a) b,
      deformedInner_apply, deformedInner_apply]
    exact norm_add_le _ _
  have hcomb := htri.trans (sq_norm_deformedInner_add_le_sqrt_add_convex hA (T a) (S a) hb hα)
  have hsq_sum : ‖A.deformedInner (T a) (T a)‖ ^ 2 + ‖A.deformedInner (S a) (S a)‖ ^ 2 ≤
      A.deformedOpSeminorm (PT ^ 2 + PS ^ 2) := by
    calc ‖A.deformedInner (T a) (T a)‖ ^ 2 + ‖A.deformedInner (S a) (S a)‖ ^ 2
        ≤ RCLike.re ⟪a, A ((PT ^ 2) a)⟫_𝕜 + RCLike.re ⟪a, A ((PS ^ 2) a)⟫_𝕜 :=
          add_le_add (sq_norm_deformedInner_self_apply_le hA hT ha)
            (sq_norm_deformedInner_self_apply_le hA hS ha)
      _ = RCLike.re ⟪a, A ((PT ^ 2 + PS ^ 2) a)⟫_𝕜 := by
          rw [add_apply, map_add, inner_add_right, map_add]
      _ ≤ ‖⟪a, A ((PT ^ 2 + PS ^ 2) a)⟫_𝕜‖ := RCLike.re_le_norm _
      _ ≤ A.deformedOpSeminorm (PT ^ 2 + PS ^ 2) :=
          norm_deformedInner_unit_self_le hA ((hPT2.add hPS2).isSemiBounded hA) ha
  have hnr := norm_deformedInner_apply_le_semiNumericalRadius hA hT hS ha
  have hnr_sq : ‖A.deformedInner (T a) (S a)‖ ^ 2 ≤
      A.semiNumericalRadius (A.semiAdjoint S ∘L T) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnr 2
  have hsqrt : Real.sqrt (‖A.deformedInner (T a) (T a)‖ ^ 2 +
        ‖A.deformedInner (S a) (S a)‖ ^ 2 + 2 * ‖A.deformedInner (T a) (S a)‖ ^ 2) ≤
      Real.sqrt (A.deformedOpSeminorm (PT ^ 2 + PS ^ 2) +
        2 * A.semiNumericalRadius (A.semiAdjoint S ∘L T) ^ 2) :=
    Real.sqrt_le_sqrt (by linarith)
  have hprod : A.deformedNorm (T a) * A.deformedNorm (S a) ≤
      A.deformedOpSeminorm T * A.deformedOpSeminorm S := by
    have hTa : A.deformedNorm (T a) ≤ A.deformedOpSeminorm T := by
      simpa only [ha, mul_one] using deformedNorm_apply_le (hT.isSemiBounded hA) a
    have hSa : A.deformedNorm (S a) ≤ A.deformedOpSeminorm S := by
      simpa only [ha, mul_one] using deformedNorm_apply_le (hS.isSemiBounded hA) a
    exact mul_le_mul hTa hSa (deformedNorm_nonneg A (S a)) (deformedOpSeminorm_nonneg A T)
  have hterm2 : (1 + α) * A.deformedNorm (T a) * A.deformedNorm (S a) ≤
      (α + 1) * A.deformedOpSeminorm T * A.deformedOpSeminorm S := by
    rw [show 1 + α = α + 1 by ring, mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left hprod hα_add
  have hterm3 : (1 - α) * ‖A.deformedInner (T a) (S a)‖ ≤
      (1 - α) * A.semiNumericalRadius (A.semiAdjoint S ∘L T) :=
    mul_le_mul_of_nonneg_left hnr hα_sub
  linarith

/-- **Extension of `sq_deformedOpSeminorm_add_le_sqrt_add_convex` to all `0 ≤ α`**: because
`w_A(S^{\sharp_A} T) ≤ ‖T‖_A ‖S‖_A`, the right-hand side is nondecreasing in `α` and therefore
remains valid for every `0 ≤ α`. -/
theorem sq_deformedOpSeminorm_add_le_sqrt_of_nonneg {A T S : H →L[𝕜] H} (hA : 0 ≤ A)
    (hT : A.HasSemiAdjoint T) (hS : A.HasSemiAdjoint S) {α : ℝ} (hα : 0 ≤ α) :
    A.deformedOpSeminorm (T + S) ^ 2 ≤
      Real.sqrt (A.deformedOpSeminorm ((A.semiAdjoint T ∘L T) ^ 2 + (A.semiAdjoint S ∘L S) ^ 2) +
        2 * A.semiNumericalRadius (A.semiAdjoint S ∘L T) ^ 2) +
      (α + 1) * A.deformedOpSeminorm T * A.deformedOpSeminorm S +
      (1 - α) * A.semiNumericalRadius (A.semiAdjoint S ∘L T) := by
  have h0 := sq_deformedOpSeminorm_add_le_sqrt_add_convex hA hT hS
    (α := 0) ⟨le_rfl, zero_le_one⟩
  have hdiff : 0 ≤ α * (A.deformedOpSeminorm T * A.deformedOpSeminorm S -
      A.semiNumericalRadius (A.semiAdjoint S ∘L T)) :=
    mul_nonneg hα (sub_nonneg.mpr (semiNumericalRadius_semiAdjoint_comp_le hA hT hS))
  linarith

/-- For `0 ≤ A` and `A`-adjointable operators `T, S : H →L[𝕜] H`,
`√(‖(T^{\sharp_A} T)^2 + (S^{\sharp_A} S)^2‖_A + 2 w_A(S^{\sharp_A} T)^2)` is at most
`‖T‖_A ^ 2 + ‖S‖_A ^ 2`. -/
theorem sqrt_deformedOpSeminorm_sq_add_le {A T S : H →L[𝕜] H} (hA : 0 ≤ A)
    (hT : A.HasSemiAdjoint T) (hS : A.HasSemiAdjoint S) :
    Real.sqrt (A.deformedOpSeminorm ((A.semiAdjoint T ∘L T) ^ 2 + (A.semiAdjoint S ∘L S) ^ 2) +
      2 * A.semiNumericalRadius (A.semiAdjoint S ∘L T) ^ 2) ≤
      A.deformedOpSeminorm T ^ 2 + A.deformedOpSeminorm S ^ 2 := by
  set PT : H →L[𝕜] H := A.semiAdjoint T ∘L T
  set PS : H →L[𝕜] H := A.semiAdjoint S ∘L S
  have hPT : A.HasSemiAdjoint PT := (hasSemiAdjoint_semiAdjoint hA hT).comp hT
  have hPS : A.HasSemiAdjoint PS := (hasSemiAdjoint_semiAdjoint hA hS).comp hS
  have hPT_sq : A.deformedOpSeminorm (PT ^ 2) ≤ (A.deformedOpSeminorm T ^ 2) ^ 2 := by
    rw [sq PT, mul_def, ← deformedOpSeminorm_semiAdjoint_comp_self hA hT, sq]
    exact deformedOpSeminorm_comp_le (hPT.isSemiBounded hA) (hPT.isSemiBounded hA)
  have hPS_sq : A.deformedOpSeminorm (PS ^ 2) ≤ (A.deformedOpSeminorm S ^ 2) ^ 2 := by
    rw [sq PS, mul_def, ← deformedOpSeminorm_semiAdjoint_comp_self hA hS, sq]
    exact deformedOpSeminorm_comp_le (hPS.isSemiBounded hA) (hPS.isSemiBounded hA)
  have hadd : A.deformedOpSeminorm (PT ^ 2 + PS ^ 2) ≤
      (A.deformedOpSeminorm T ^ 2) ^ 2 + (A.deformedOpSeminorm S ^ 2) ^ 2 :=
    (deformedOpSeminorm_add_le hA ((hPT.pow 2).isSemiBounded hA)
      ((hPS.pow 2).isSemiBounded hA)).trans (add_le_add hPT_sq hPS_sq)
  have hnr_sq : A.semiNumericalRadius (A.semiAdjoint S ∘L T) ^ 2 ≤
      (A.deformedOpSeminorm T * A.deformedOpSeminorm S) ^ 2 :=
    pow_le_pow_left₀ (semiNumericalRadius_nonneg A _)
      (semiNumericalRadius_semiAdjoint_comp_le hA hT hS) 2
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (sq_nonneg _) (sq_nonneg _), ?_⟩
  calc A.deformedOpSeminorm (PT ^ 2 + PS ^ 2) +
        2 * A.semiNumericalRadius (A.semiAdjoint S ∘L T) ^ 2
      ≤ ((A.deformedOpSeminorm T ^ 2) ^ 2 + (A.deformedOpSeminorm S ^ 2) ^ 2) +
          2 * (A.deformedOpSeminorm T * A.deformedOpSeminorm S) ^ 2 := by linarith
    _ = (A.deformedOpSeminorm T ^ 2 + A.deformedOpSeminorm S ^ 2) ^ 2 := by ring

/-- **Refinement of the `A`-operator seminorm triangle inequality**: for `0 ≤ A`, `A`-adjointable
operators `T, S : H →L[𝕜] H`, and `α ∈ [0, 1]`, the one-parameter upper bound of
`sq_deformedOpSeminorm_add_le_sqrt_add_convex` never exceeds
`(A.deformedOpSeminorm T + A.deformedOpSeminorm S) ^ 2`. -/
theorem theorem42_rhs_le_sq_add_deformedOpSeminorm {A T S : H →L[𝕜] H} (hA : 0 ≤ A)
    (hT : A.HasSemiAdjoint T) (hS : A.HasSemiAdjoint S) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    Real.sqrt (A.deformedOpSeminorm ((A.semiAdjoint T ∘L T) ^ 2 + (A.semiAdjoint S ∘L S) ^ 2) +
      2 * A.semiNumericalRadius (A.semiAdjoint S ∘L T) ^ 2) +
      (α + 1) * A.deformedOpSeminorm T * A.deformedOpSeminorm S +
      (1 - α) * A.semiNumericalRadius (A.semiAdjoint S ∘L T) ≤
      (A.deformedOpSeminorm T + A.deformedOpSeminorm S) ^ 2 := by
  have hsqrt := sqrt_deformedOpSeminorm_sq_add_le hA hT hS
  have hnr : (1 - α) * A.semiNumericalRadius (A.semiAdjoint S ∘L T) ≤
      (1 - α) * (A.deformedOpSeminorm T * A.deformedOpSeminorm S) :=
    mul_le_mul_of_nonneg_left (semiNumericalRadius_semiAdjoint_comp_le hA hT hS)
      (sub_nonneg.mpr hα.2)
  linarith [show (A.deformedOpSeminorm T + A.deformedOpSeminorm S) ^ 2 =
    A.deformedOpSeminorm T ^ 2 + A.deformedOpSeminorm S ^ 2 +
      2 * (A.deformedOpSeminorm T * A.deformedOpSeminorm S) by ring]

/-- **Upper bound on `A.semiNumericalRadius (T + S) ^ 2`**: for `0 ≤ A` and `A`-adjointable
operators `T, S : H →L[𝕜] H`, `w_A(T + S) ^ 2` is bounded above by
`(1 / 2) * (‖T^{\sharp_A} T + S^{\sharp_A} S‖_A + ‖T^{\sharp_A} T - S^{\sharp_A} S‖_A) +
√(w_A(T^{\sharp_A} T) w_A(S^{\sharp_A} S)) + 2 w_A(S^{\sharp_A} T)`. -/
theorem sq_semiNumericalRadius_add_le {A T S : H →L[𝕜] H} (hA : 0 ≤ A)
    (hT : A.HasSemiAdjoint T) (hS : A.HasSemiAdjoint S) :
    A.semiNumericalRadius (T + S) ^ 2 ≤
      (1 / 2) * (A.deformedOpSeminorm (A.semiAdjoint T ∘L T + A.semiAdjoint S ∘L S) +
        A.deformedOpSeminorm (A.semiAdjoint T ∘L T - A.semiAdjoint S ∘L S)) +
      Real.sqrt (A.semiNumericalRadius (A.semiAdjoint T ∘L T) *
        A.semiNumericalRadius (A.semiAdjoint S ∘L S)) +
      2 * A.semiNumericalRadius (A.semiAdjoint S ∘L T) := by
  have hle : A.semiNumericalRadius (T + S) ^ 2 ≤ A.deformedOpSeminorm (T + S) ^ 2 :=
    pow_le_pow_left₀ (semiNumericalRadius_nonneg A (T + S))
      (semiNumericalRadius_le_deformedOpSeminorm hA ((hT.add hS).isSemiBounded hA)) 2
  have hwT : A.semiNumericalRadius (A.semiAdjoint T ∘L T) = A.deformedOpSeminorm T ^ 2 := by
    have hsa := (isSemiPositive_semiAdjoint_comp_self hA hT).isSemiSelfAdjoint
    rw [hsa.semiNumericalRadius_eq_deformedOpSeminorm hA
        (((hasSemiAdjoint_semiAdjoint hA hT).comp hT).isSemiBounded hA),
      deformedOpSeminorm_semiAdjoint_comp_self hA hT]
  have hwS : A.semiNumericalRadius (A.semiAdjoint S ∘L S) = A.deformedOpSeminorm S ^ 2 := by
    have hsa := (isSemiPositive_semiAdjoint_comp_self hA hS).isSemiSelfAdjoint
    rw [hsa.semiNumericalRadius_eq_deformedOpSeminorm hA
        (((hasSemiAdjoint_semiAdjoint hA hS).comp hS).isSemiBounded hA),
      deformedOpSeminorm_semiAdjoint_comp_self hA hS]
  have hsqrt : Real.sqrt (A.semiNumericalRadius (A.semiAdjoint T ∘L T) *
        A.semiNumericalRadius (A.semiAdjoint S ∘L S)) =
      A.deformedOpSeminorm T * A.deformedOpSeminorm S := by
    rw [hwT, hwS, ← mul_pow,
      Real.sqrt_sq (mul_nonneg (deformedOpSeminorm_nonneg A T) (deformedOpSeminorm_nonneg A S))]
  exact hle.trans ((sq_deformedOpSeminorm_add_le hA hT hS).trans_eq (by rw [hsqrt]))

end SumInequalities

/-! ### Concrete `2 × 2` Counterexample and Strict Triangle-Inequality Benchmark -/

section FinTwoWitnesses

private abbrev E2 := EuclideanSpace ℂ (Fin 2)

private noncomputable def finTwoCLM (a b c d : ℂ) : E2 →L[ℂ] E2 :=
  (Matrix.toEuclideanLin (Matrix.of fun i j : Fin 2 ↦
    match i, j with | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d)).toContinuousLinearMap

private lemma finTwoCLM_apply_zero (a b c d : ℂ) (x : E2) :
    finTwoCLM a b c d x 0 = a * x 0 + b * x 1 := by
  simp [finTwoCLM, Matrix.ofLp_toLpLin, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma finTwoCLM_apply_one (a b c d : ℂ) (x : E2) :
    finTwoCLM a b c d x 1 = c * x 0 + d * x 1 := by
  simp [finTwoCLM, Matrix.ofLp_toLpLin, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma inner_finTwoCLM_right (a b c d : ℂ) (x y : E2) :
    ⟪x, finTwoCLM a b c d y⟫_ℂ =
      (a * y 0 + b * y 1) * conj (x 0) + (c * y 0 + d * y 1) * conj (x 1) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
    Pi.star_apply, RCLike.star_def, finTwoCLM_apply_zero, finTwoCLM_apply_one]

private lemma inner_finTwoCLM_left (a b c d : ℂ) (x y : E2) :
    ⟪finTwoCLM a b c d x, y⟫_ℂ =
      y 0 * conj (a * x 0 + b * x 1) + y 1 * conj (c * x 0 + d * x 1) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
    Pi.star_apply, RCLike.star_def, finTwoCLM_apply_zero, finTwoCLM_apply_one]

private lemma clm_finTwo_ext {L₁ L₂ : E2 →L[ℂ] E2}
    (h0 : ∀ x : E2, L₁ x 0 = L₂ x 0) (h1 : ∀ x : E2, L₁ x 1 = L₂ x 1) : L₁ = L₂ :=
  ContinuousLinearMap.ext fun x ↦ by
    ext i
    fin_cases i
    · exact h0 x
    · exact h1 x

private lemma conj_mul_eq_ofReal_norm_sq (z : ℂ) : conj z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [RCLike.conj_mul, ← RCLike.ofReal_pow]; rfl

/-- **Counterexample to `sq_deformedOpSeminorm_add_le_sqrt_add_convex` for unconstrained `α : ℝ`**:
on `EuclideanSpace ℂ (Fin 2)` with `A = 1`, `T = [[1, 0], [0, 0]]`, and `S = [[0, 0], [1, 0]]`,
`0 ≤ A`, `A ≠ 0`, `T ≠ 0`, `S ≠ 0`, `A.HasSemiAdjoint T`, and `A.HasSemiAdjoint S` all hold,
`A.deformedOpSeminorm (T + S) ^ 2 = 2`, while at `α = -1` the right-hand side equals `√2 < 2` and
more generally is strictly less than `A.deformedOpSeminorm (T + S) ^ 2` for every
`α < 1 - √2`. -/
theorem exists_counterexample_theorem42_unconstrained_alpha :
    ∃ A T S : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      0 ≤ A ∧ A ≠ 0 ∧ T ≠ 0 ∧ S ≠ 0 ∧
      A.HasSemiAdjoint T ∧ A.HasSemiAdjoint S ∧
      A.deformedOpSeminorm (T + S) ^ 2 = 2 ∧
      Real.sqrt (A.deformedOpSeminorm ((A.semiAdjoint T ∘L T) ^ 2 +
            (A.semiAdjoint S ∘L S) ^ 2) +
          2 * A.semiNumericalRadius (A.semiAdjoint S ∘L T) ^ 2) +
        ((-1 : ℝ) + 1) * A.deformedOpSeminorm T * A.deformedOpSeminorm S +
        (1 - (-1 : ℝ)) * A.semiNumericalRadius (A.semiAdjoint S ∘L T) = Real.sqrt 2 ∧
      ∀ α : ℝ, α < 1 - Real.sqrt 2 →
        Real.sqrt (A.deformedOpSeminorm ((A.semiAdjoint T ∘L T) ^ 2 +
              (A.semiAdjoint S ∘L S) ^ 2) +
            2 * A.semiNumericalRadius (A.semiAdjoint S ∘L T) ^ 2) +
          (α + 1) * A.deformedOpSeminorm T * A.deformedOpSeminorm S +
          (1 - α) * A.semiNumericalRadius (A.semiAdjoint S ∘L T) <
        A.deformedOpSeminorm (T + S) ^ 2 := by
  let A : E2 →L[ℂ] E2 := 1
  let T : E2 →L[ℂ] E2 := finTwoCLM 1 0 0 0
  let S : E2 →L[ℂ] E2 := finTwoCLM 0 0 1 0
  let S' : E2 →L[ℂ] E2 := finTwoCLM 0 1 0 0
  let e₀ : E2 := EuclideanSpace.single 0 1
  have hA : 0 ≤ A := nonneg_iff_isPositive.mpr isPositive_one
  have hAne : A ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun L : E2 →L[ℂ] E2 ↦ L e₀ 0) h
    simp [A, e₀] at h0
  have hTne : T ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun L : E2 →L[ℂ] E2 ↦ L e₀ 0) h
    simp [T, e₀, finTwoCLM_apply_zero] at h0
  have hSne : S ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun L : E2 →L[ℂ] E2 ↦ L e₀ 1) h
    simp [S, e₀, finTwoCLM_apply_one] at h0
  have hT : A.HasSemiAdjoint T :=
    (hasSemiAdjoint_iff_exists_isDeformedAdjoint hA).mpr ⟨T.adjoint, isDeformedAdjoint_adjoint T⟩
  have hS : A.HasSemiAdjoint S :=
    (hasSemiAdjoint_iff_exists_isDeformedAdjoint hA).mpr ⟨S.adjoint, isDeformedAdjoint_adjoint S⟩
  have hTadj : T.adjoint = T := ((isDeformedAdjoint_one_iff T T).mp fun x y ↦ by
    dsimp only [T]
    rw [one_def, id_apply, id_apply, inner_finTwoCLM_left, inner_finTwoCLM_right]
    simp only [one_mul, zero_mul, add_zero, map_zero, mul_zero]).symm
  have hSadj : S.adjoint = S' := ((isDeformedAdjoint_one_iff S S').mp fun x y ↦ by
    dsimp only [S, S']
    rw [one_def, id_apply, id_apply, inner_finTwoCLM_left, inner_finTwoCLM_right]
    simp only [one_mul, zero_mul, add_zero, zero_add, map_zero, mul_zero]).symm
  have hnorm_e0 : ‖e₀‖ = 1 := by simp [e₀]
  have hnormT : ‖T‖ = 1 := by
    refine le_antisymm (opNorm_le_bound _ zero_le_one fun x ↦ ?_) ?_
    · rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), one_mul, EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      change ‖T x 0‖ ^ 2 + ‖T x 1‖ ^ 2 ≤ ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2
      simp only [T, finTwoCLM_apply_zero, finTwoCLM_apply_one, one_mul, zero_mul, add_zero,
        norm_zero]
      linarith [sq_nonneg ‖x 1‖]
    · have hTe0 : T e₀ = e₀ := by
        ext i; fin_cases i <;> simp [T, e₀, finTwoCLM_apply_zero, finTwoCLM_apply_one]
      simpa only [hTe0, hnorm_e0, mul_one] using T.le_opNorm e₀
  have hnormS : ‖S‖ = 1 := by
    refine le_antisymm (opNorm_le_bound _ zero_le_one fun x ↦ ?_) ?_
    · rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), one_mul, EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      change ‖S x 0‖ ^ 2 + ‖S x 1‖ ^ 2 ≤ ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2
      simp only [S, finTwoCLM_apply_zero, finTwoCLM_apply_one, one_mul, zero_mul, add_zero,
        norm_zero]
      linarith [sq_nonneg ‖x 1‖]
    · have hSe0 : ‖S e₀‖ = 1 := by
        rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        change Real.sqrt (‖S e₀ 0‖ ^ 2 + ‖S e₀ 1‖ ^ 2) = 1
        simp [S, e₀, finTwoCLM_apply_zero, finTwoCLM_apply_one]
      simpa only [hSe0, hnorm_e0, mul_one] using S.le_opNorm e₀
  have hnormTS_sq : ‖T + S‖ ^ 2 = 2 := by
    have hnormTS : ‖T + S‖ = Real.sqrt 2 := by
      refine le_antisymm (opNorm_le_bound _ (Real.sqrt_nonneg 2) fun x ↦ ?_) ?_
      · rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, Real.sq_sqrt (by norm_num),
          EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
        change ‖(T + S) x 0‖ ^ 2 + ‖(T + S) x 1‖ ^ 2 ≤ 2 * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2)
        simp only [add_apply, PiLp.add_apply, T, S, finTwoCLM_apply_zero, finTwoCLM_apply_one,
          one_mul, zero_mul, add_zero, zero_add]
        linarith [sq_nonneg ‖x 1‖]
      · have hTSe0 : ‖(T + S) e₀‖ = Real.sqrt 2 := by
          rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          change Real.sqrt (‖(T + S) e₀ 0‖ ^ 2 + ‖(T + S) e₀ 1‖ ^ 2) = Real.sqrt 2
          simp only [add_apply, PiLp.add_apply, T, S, e₀, PiLp.single_apply, Fin.isValue,
            Fin.reduceEq, ↓reduceIte, finTwoCLM_apply_zero, finTwoCLM_apply_one, one_mul,
            zero_mul, add_zero, zero_add, norm_one]
          norm_num
        simpa only [hTSe0, hnorm_e0, mul_one] using (T + S).le_opNorm e₀
    rw [hnormTS, Real.sq_sqrt (by norm_num)]
  have hS'T : S' ∘L T = 0 := clm_finTwo_ext
    (fun x ↦ by simp [S', T, finTwoCLM_apply_zero, finTwoCLM_apply_one])
    (fun x ↦ by simp [S', T, finTwoCLM_apply_one])
  have hTT : T ∘L T = T := clm_finTwo_ext
    (fun x ↦ by simp [T, finTwoCLM_apply_zero, finTwoCLM_apply_one])
    (fun x ↦ by simp [T, finTwoCLM_apply_one])
  have hS'S : S' ∘L S = T := clm_finTwo_ext
    (fun x ↦ by simp [S', S, T, finTwoCLM_apply_zero, finTwoCLM_apply_one])
    (fun x ↦ by simp [S', S, T, finTwoCLM_apply_one])
  have hsum_sq : (T ∘L T) ^ 2 + (S' ∘L S) ^ 2 = (2 : ℂ) • T := by
    rw [hTT, hS'S, sq T, mul_def, hTT, ← two_smul ℂ T]
  have hrhs : ∀ α : ℝ,
      Real.sqrt (A.deformedOpSeminorm ((A.semiAdjoint T ∘L T) ^ 2 +
            (A.semiAdjoint S ∘L S) ^ 2) +
          2 * A.semiNumericalRadius (A.semiAdjoint S ∘L T) ^ 2) +
        (α + 1) * A.deformedOpSeminorm T * A.deformedOpSeminorm S +
        (1 - α) * A.semiNumericalRadius (A.semiAdjoint S ∘L T) =
      Real.sqrt 2 + α + 1 := fun α ↦ by
    dsimp only [A]
    rw [semiAdjoint_one_left, semiAdjoint_one_left, hTadj, hSadj, hS'T,
      semiNumericalRadius_zero_right, deformedOpSeminorm_one, deformedOpSeminorm_one,
      deformedOpSeminorm_one, hsum_sq, norm_smul, hnormT, hnormS]
    norm_num
    ring
  have hlhs : A.deformedOpSeminorm (T + S) ^ 2 = 2 := by
    dsimp only [A]; rw [deformedOpSeminorm_one, hnormTS_sq]
  refine ⟨A, T, S, hA, hAne, hTne, hSne, hT, hS, hlhs, ?_, fun α hα ↦ ?_⟩
  · rw [hrhs (-1)]; ring
  · rw [hrhs α, hlhs]; linarith

private noncomputable def nonDiagWeightFinTwo : E2 →L[ℂ] E2 := finTwoCLM 1 (-1) (-1) 2

private lemma inner_nonDiagWeightFinTwo_self (x : E2) :
    ⟪x, nonDiagWeightFinTwo x⟫_ℂ = ((‖x 0 - x 1‖ ^ 2 + ‖x 1‖ ^ 2 : ℝ) : ℂ) := by
  dsimp only [nonDiagWeightFinTwo]
  rw [inner_finTwoCLM_right, Complex.ofReal_add, ← conj_mul_eq_ofReal_norm_sq (x 0 - x 1),
    ← conj_mul_eq_ofReal_norm_sq (x 1)]
  simp only [map_sub]; ring

private lemma nonneg_nonDiagWeightFinTwo : 0 ≤ nonDiagWeightFinTwo := by
  rw [nonneg_iff_isPositive, isPositive_iff]; refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · dsimp only [nonDiagWeightFinTwo]; rw [coe_coe, inner_finTwoCLM_left, inner_finTwoCLM_right]
    simp only [map_add, map_mul, map_neg, map_one, map_ofNat]; ring
  · rw [RCLike.nonneg_iff (K := ℂ), ← inner_conj_symm, inner_nonDiagWeightFinTwo_self x,
      Complex.conj_ofReal]
    exact ⟨add_nonneg (sq_nonneg _) (sq_nonneg _), RCLike.ofReal_im _⟩

private lemma ker_nonDiagWeightFinTwo : nonDiagWeightFinTwo.ker = ⊥ := by
  rw [LinearMap.ker_eq_bot']; intro x hx
  have h0 : nonDiagWeightFinTwo x 0 = 0 := congrArg (fun v : E2 ↦ v 0) hx
  have h1 : nonDiagWeightFinTwo x 1 = 0 := congrArg (fun v : E2 ↦ v 1) hx
  dsimp only [nonDiagWeightFinTwo] at h0 h1
  rw [finTwoCLM_apply_zero] at h0; rw [finTwoCLM_apply_one] at h1
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, PiLp.zero_apply]; linear_combination 2 * h0 + h1
  · simp only [Fin.mk_one, Fin.isValue, PiLp.zero_apply]; linear_combination h0 + h1

private lemma deformedNorm_sq_nonDiagWeightFinTwo (x : E2) :
    nonDiagWeightFinTwo.deformedNorm x ^ 2 = ‖x 0 - x 1‖ ^ 2 + ‖x 1‖ ^ 2 := by
  rw [sq_deformedNorm nonneg_nonDiagWeightFinTwo x, inner_nonDiagWeightFinTwo_self x]
  exact RCLike.ofReal_re _

private lemma semiAdjoint_nonDiagWeightFinTwo_eq {D : E2 →L[ℂ] E2}
    (hDD : nonDiagWeightFinTwo.IsDeformedAdjoint D D) :
    nonDiagWeightFinTwo.semiAdjoint D = D := by
  have hD : nonDiagWeightFinTwo.HasSemiAdjoint D :=
    (hasSemiAdjoint_iff_exists_isDeformedAdjoint nonneg_nonDiagWeightFinTwo).mpr ⟨D, hDD⟩
  rw [semiAdjoint_def]
  refine ((eq_rightFactorThru_iff hD).mpr
    ⟨(isDeformedAdjoint_iff nonneg_nonDiagWeightFinTwo).mp hDD, ?_⟩).symm
  rintro _ ⟨x, rfl⟩
  exact (Submodule.mem_orthogonal' nonDiagWeightFinTwo.ker (D x)).mpr fun y hy ↦ by
    rw [ker_nonDiagWeightFinTwo, Submodule.mem_bot] at hy; rw [hy, inner_zero_right]

/-- **Strict semi-Hilbertian triangle-inequality refinement on `EuclideanSpace ℂ (Fin 2)`**:
for the positive non-identity operator `A = [[1, -1], [-1, 2]]` and rank-one `A`-projections
`T = [[1, -1], [0, 0]]` and `S = [[0, 1], [0, 1]]`, both `T` and `S` are `A`-adjointable with
`A.semiAdjoint T ≠ T.adjoint` and `A.semiAdjoint S ≠ S.adjoint`, `‖T + S‖_A ^ 2 = 1`, the upper
bound of `sq_deformedOpSeminorm_add_le` equals `2`, the upper bound of
`sq_deformedOpSeminorm_add_le_sqrt_add_convex` at `α = 1 / 2` equals `5 / 2`, and the squared
classical `A`-seminorm triangle bound `(‖T‖_A + ‖S‖_A) ^ 2` equals `4`. -/
theorem exists_strict_triangle_refinement_finTwo :
    ∃ A T S : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      0 ≤ A ∧ A ≠ 1 ∧
      A.HasSemiAdjoint T ∧ A.HasSemiAdjoint S ∧
      A.semiAdjoint T ≠ T.adjoint ∧ A.semiAdjoint S ≠ S.adjoint ∧
      A.deformedOpSeminorm (T + S) ^ 2 = 1 ∧
      (1 / 2) * (A.deformedOpSeminorm (A.semiAdjoint T ∘L T + A.semiAdjoint S ∘L S) +
          A.deformedOpSeminorm (A.semiAdjoint T ∘L T - A.semiAdjoint S ∘L S)) +
        A.deformedOpSeminorm T * A.deformedOpSeminorm S +
        2 * A.semiNumericalRadius (A.semiAdjoint S ∘L T) = 2 ∧
      Real.sqrt (A.deformedOpSeminorm ((A.semiAdjoint T ∘L T) ^ 2 +
            (A.semiAdjoint S ∘L S) ^ 2) +
          2 * A.semiNumericalRadius (A.semiAdjoint S ∘L T) ^ 2) +
        ((1 / 2 : ℝ) + 1) * A.deformedOpSeminorm T * A.deformedOpSeminorm S +
        (1 - (1 / 2 : ℝ)) * A.semiNumericalRadius (A.semiAdjoint S ∘L T) = 5 / 2 ∧
      (A.deformedOpSeminorm T + A.deformedOpSeminorm S) ^ 2 = 4 := by
  let A : E2 →L[ℂ] E2 := nonDiagWeightFinTwo
  let T : E2 →L[ℂ] E2 := finTwoCLM 1 (-1) 0 0
  let S : E2 →L[ℂ] E2 := finTwoCLM 0 1 0 1
  let u₀ : E2 := EuclideanSpace.single 0 1
  let u₁ : E2 := EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1
  have hA : 0 ≤ A := nonneg_nonDiagWeightFinTwo
  have hAne1 : A ≠ 1 := fun h ↦ by
    have h1 := congrArg (fun L : E2 →L[ℂ] E2 ↦ L u₀ 1) h
    simp [A, nonDiagWeightFinTwo, u₀, finTwoCLM_apply_one] at h1
  have hTT_adj : A.IsDeformedAdjoint T T := fun x y ↦ by
    dsimp only [A, nonDiagWeightFinTwo, T]
    rw [inner_finTwoCLM_left, inner_finTwoCLM_right, finTwoCLM_apply_zero, finTwoCLM_apply_one,
      finTwoCLM_apply_zero, finTwoCLM_apply_one]
    simp only [map_add, map_mul, map_neg, map_one, map_zero]; ring
  have hSS_adj : A.IsDeformedAdjoint S S := fun x y ↦ by
    dsimp only [A, nonDiagWeightFinTwo, S]
    rw [inner_finTwoCLM_left, inner_finTwoCLM_right, finTwoCLM_apply_zero, finTwoCLM_apply_one,
      finTwoCLM_apply_zero, finTwoCLM_apply_one]
    simp only [map_add, map_mul, map_one, map_zero]; ring
  have hT : A.HasSemiAdjoint T := (hasSemiAdjoint_iff_exists_isDeformedAdjoint hA).mpr ⟨T, hTT_adj⟩
  have hS : A.HasSemiAdjoint S := (hasSemiAdjoint_iff_exists_isDeformedAdjoint hA).mpr ⟨S, hSS_adj⟩
  have hsemiT : A.semiAdjoint T = T := semiAdjoint_nonDiagWeightFinTwo_eq hTT_adj
  have hsemiS : A.semiAdjoint S = S := semiAdjoint_nonDiagWeightFinTwo_eq hSS_adj
  have hT_ne_adj : A.semiAdjoint T ≠ T.adjoint := fun h ↦ by
    rw [hsemiT] at h
    have hi := congrArg (fun L : E2 →L[ℂ] E2 ↦ ⟪L u₁, u₀⟫_ℂ) h
    rw [adjoint_inner_left] at hi; dsimp only [T] at hi
    rw [inner_finTwoCLM_left, inner_finTwoCLM_right] at hi
    simp only [u₀, u₁, PiLp.add_apply, PiLp.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      add_zero, zero_add, one_mul, mul_one, mul_zero, map_zero, map_one] at hi
    norm_num at hi
  have hS_ne_adj : A.semiAdjoint S ≠ S.adjoint := fun h ↦ by
    rw [hsemiS] at h
    have hi := congrArg (fun L : E2 →L[ℂ] E2 ↦ ⟪L u₀, u₁⟫_ℂ) h
    rw [adjoint_inner_left] at hi; dsimp only [S] at hi
    rw [inner_finTwoCLM_left, inner_finTwoCLM_right] at hi
    simp only [u₀, u₁, PiLp.add_apply, PiLp.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      add_zero, zero_add, mul_one, mul_zero, map_zero, map_one] at hi
    norm_num at hi
  have hdn_sq : ∀ x : E2, A.deformedNorm x ^ 2 = ‖x 0 - x 1‖ ^ 2 + ‖x 1‖ ^ 2 :=
    deformedNorm_sq_nonDiagWeightFinTwo
  have hdn_u0 : A.deformedNorm u₀ = 1 := by
    rw [← Real.sqrt_sq (deformedNorm_nonneg A u₀), hdn_sq u₀]
    simp [u₀]
  have hdn_u1 : A.deformedNorm u₁ = 1 := by
    rw [← Real.sqrt_sq (deformedNorm_nonneg A u₁), hdn_sq u₁]
    simp [u₁]
  have hTS_one : T + S = 1 := clm_finTwo_ext
    (fun x ↦ by simp only [add_apply, PiLp.add_apply, one_def, id_apply, T, S,
      finTwoCLM_apply_zero]; ring)
    (fun x ↦ by simp only [add_apply, PiLp.add_apply, one_def, id_apply, T, S,
      finTwoCLM_apply_one]; ring)
  have hTT_eq : T ∘L T = T := clm_finTwo_ext
    (fun x ↦ by simp only [comp_apply, T, finTwoCLM_apply_zero, finTwoCLM_apply_one]; ring)
    (fun x ↦ by simp only [comp_apply, T, finTwoCLM_apply_one]; ring)
  have hSS_eq : S ∘L S = S := clm_finTwo_ext
    (fun x ↦ by simp only [comp_apply, S, finTwoCLM_apply_zero, finTwoCLM_apply_one]; ring)
    (fun x ↦ by simp only [comp_apply, S, finTwoCLM_apply_one]; ring)
  have hST_zero : S ∘L T = 0 := clm_finTwo_ext
    (fun x ↦ by simp only [comp_apply, zero_apply, PiLp.zero_apply, S, T,
      finTwoCLM_apply_zero, finTwoCLM_apply_one]; ring)
    (fun x ↦ by simp only [comp_apply, zero_apply, PiLp.zero_apply, S, T,
      finTwoCLM_apply_one]; ring)
  have hnorm_one : A.deformedOpSeminorm 1 = 1 := by
    refine le_antisymm (deformedOpSeminorm_le zero_le_one fun x ↦ by simp) ?_
    simpa only [one_def, id_apply, hdn_u0, mul_one] using
      deformedNorm_apply_le (IsSemiBounded.one A) u₀
  have hnormT : A.deformedOpSeminorm T = 1 := by
    refine le_antisymm (deformedOpSeminorm_le zero_le_one fun x ↦ ?_) ?_
    · rw [one_mul, ← sq_le_sq₀ (deformedNorm_nonneg A _) (deformedNorm_nonneg A _),
        hdn_sq, hdn_sq]
      have h0 : T x 0 - T x 1 = x 0 - x 1 := by
        simp only [T, finTwoCLM_apply_zero, finTwoCLM_apply_one]; ring
      have h1 : T x 1 = 0 := by
        simp only [T, finTwoCLM_apply_one]; ring
      rw [h0, h1, norm_zero]
      linarith [sq_nonneg ‖x 1‖]
    · have hTu0 : T u₀ = u₀ := by
        ext i; fin_cases i <;> simp [T, u₀, finTwoCLM_apply_zero, finTwoCLM_apply_one]
      simpa only [hTu0, hdn_u0, mul_one] using deformedNorm_apply_le (hT.isSemiBounded hA) u₀
  have hnormS : A.deformedOpSeminorm S = 1 := by
    refine le_antisymm (deformedOpSeminorm_le zero_le_one fun x ↦ ?_) ?_
    · rw [one_mul, ← sq_le_sq₀ (deformedNorm_nonneg A _) (deformedNorm_nonneg A _),
        hdn_sq, hdn_sq]
      have h0 : S x 0 - S x 1 = 0 := by
        simp only [S, finTwoCLM_apply_zero, finTwoCLM_apply_one]; ring
      have h1 : S x 1 = x 1 := by
        simp only [S, finTwoCLM_apply_one]; ring
      rw [h0, h1, norm_zero]
      linarith [sq_nonneg ‖x 0 - x 1‖]
    · have hSu1 : S u₁ = u₁ := by
        ext i; fin_cases i <;> simp [S, u₁, finTwoCLM_apply_zero, finTwoCLM_apply_one]
      simpa only [hSu1, hdn_u1, mul_one] using deformedNorm_apply_le (hS.isSemiBounded hA) u₁
  have hnorm_sub : A.deformedOpSeminorm (T - S) = 1 := by
    have hiso (x : E2) : A.deformedNorm ((T - S) x) = A.deformedNorm x := by
      refine (sq_eq_sq₀ (deformedNorm_nonneg A _) (deformedNorm_nonneg A _)).mp ?_
      rw [hdn_sq, hdn_sq]
      have h0 : (T - S) x 0 - (T - S) x 1 = x 0 - x 1 := by
        simp only [sub_apply, PiLp.sub_apply, T, S, finTwoCLM_apply_zero, finTwoCLM_apply_one]
        ring
      have h1 : (T - S) x 1 = -x 1 := by
        simp only [sub_apply, PiLp.sub_apply, T, S, finTwoCLM_apply_one]
        ring
      rw [h0, h1, norm_neg]
    refine le_antisymm (deformedOpSeminorm_le zero_le_one fun x ↦ by rw [hiso, one_mul]) ?_
    have hle := deformedNorm_apply_le ((hT.sub hS).isSemiBounded hA) u₀
    rwa [hiso u₀, hdn_u0, mul_one] at hle
  have hsq_sum : T ^ 2 + S ^ 2 = 1 := by
    rw [sq T, sq S, mul_def, mul_def, hTT_eq, hSS_eq, hTS_one]
  refine ⟨A, T, S, hA, hAne1, hT, hS, hT_ne_adj, hS_ne_adj, ?_, ?_, ?_, ?_⟩
  · rw [hTS_one, hnorm_one]; norm_num
  · rw [hsemiT, hsemiS, hTT_eq, hSS_eq, hST_zero, hTS_one, hnorm_one, hnorm_sub, hnormT, hnormS,
      semiNumericalRadius_zero_right]
    norm_num
  · rw [hsemiT, hsemiS, hTT_eq, hSS_eq, hST_zero, hsq_sum, hnorm_one, hnormT, hnormS,
      semiNumericalRadius_zero_right]
    norm_num
  · rw [hnormT, hnormS]; norm_num

end FinTwoWitnesses

end Papers.arxiv_2507_05398
