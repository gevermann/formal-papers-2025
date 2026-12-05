module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Tian, "Alternating Weighted Residual
   Flows and the Non-Commutative Gap", arXiv:2512.06968, https://arxiv.org/abs/2512.06968v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PositiveOperator.Shorted
public import Papers.arxiv_2512_06968.Flow
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Finite-Dimensional Non-Commutative Gap Example and Discussion Counterexamples

This module formalizes the concrete two-dimensional example on `EuclideanSpace ℝ (Fin 2)` showing
that the strong limit `altWRLimit` of the alternating weighted residual flow can vanish strictly
below the Anderson–Duffin–Trapp shorted operator on `K = P_A.ker ⊓ P_B.ker`, together with the
variational formula check and explicit two-dimensional counterexamples witnessing the failure of
linearity, Loewner monotonicity, concavity, and the Kubo–Ando transformer inequality for
`weightedResidual`:

1. **Concrete `2 × 2` data and positive square root**: `exR0` representing `[[5, 3], [3, 2]]`,
   `exR0Sqrt` representing `[[2, 1], [1, 1]]` with `exR0.posSqrt = exR0Sqrt` and `0 < exR0`,
   projections `exPA = |e₀⟩⟨e₀|` and `exPB = 0`, and common kernel `exK = ℝ ∙ e₁`.
2. **Shorted / Schur-complement maximal operator**: parametrization of positive operators
   supported on `exK` as `t • |e₁⟩⟨e₁|`, determinant formula `det(exR0 - t • |e₁⟩⟨e₁|) = 1 - 5 t`,
   Loewner threshold `t ≤ 1 / 5`, exact identification `exR0.shorted exK = exShorted` for
   `exShorted = (1 / 5) • |e₁⟩⟨e₁|` with `0 < exR0.shorted exK`, and evaluation of the variational
   infimum `sInf_{y ∈ exKᗮ} ⟪exR0 (e₁ + y), e₁ + y⟫_ℝ = 1 / 5`.
3. **Weighted residual orbit and strict non-commutative gap**: `exR1 = [[1, 1], [1, 1]]`
   (`2 |v⟩⟨v|` for unit vector `exV = (1 / √2) • (e₀ + e₁)`), `weightedResidual exPA exR0 = exR1`,
   `exR1.posSqrt = √2 • |v⟩⟨v|`, `weightedResidual exPA exR1 = (1 / 2) • exR1`, geometric decay
   of both `(weightedResidual exPA)^[n] exR0` and `altWRSeq exPA exPB exR0` to `0`, and strict
   Loewner gap `altWRLimit exPA exPB exR0 = 0 < exR0.shorted exK`.
4. **Discussion counterexamples**: non-commutativity with classical compression on `(exPA, exR0)`,
   and two-dimensional counterexamples to additivity, Loewner monotonicity, midpoint concavity,
   and the Kubo–Ando transformer inequality for `weightedResidual`.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.arxiv_2512_06968.exR0`
* `Papers.arxiv_2512_06968.exPA`
* `Papers.arxiv_2512_06968.exPB`
* `Papers.arxiv_2512_06968.exK`
* `Papers.arxiv_2512_06968.exShorted`
* `Papers.arxiv_2512_06968.shorted_exR0_eq_exShorted`
* `Papers.arxiv_2512_06968.iterate_weightedResidual_exPA_exR0`
* `Papers.arxiv_2512_06968.altWRLimit_ex_eq_zero`
* `Papers.arxiv_2512_06968.altWRLimit_ex_lt_shorted`
* `Papers.arxiv_2512_06968.exists_altWRLimit_lt_shorted_finTwo`
* `Papers.arxiv_2512_06968.exists_weightedResidual_not_additive_finTwo`
* `Papers.arxiv_2512_06968.exists_weightedResidual_not_monotone_finTwo`
* `Papers.arxiv_2512_06968.exists_weightedResidual_not_concave_finTwo`
* `Papers.arxiv_2512_06968.exists_weightedResidual_not_transformer_finTwo`

## Source correspondence

`iwr.tex` (arXiv:2512.06968v1):
* Section 4 (setup): `exR0`, `exPA`, `exPB`, `exK`, `ker_exPA`, `ker_exPB`, `exK_eq_span`.
* Section 4 (shorted / Schur-complement subsection): `exShorted`,
  `eq_smul_rankOne_of_nonneg_of_range_le_exK`, `det_exR0_sub_smul_rankOne`,
  `smul_rankOne_le_exR0_iff`, `exR0_sub_exShorted_eq`, `det_exR0_sub_exShorted`,
  `shorted_exR0_eq_exShorted`, `shorted_exR0_pos`.
* Section 4 (WR iteration and limit subsection): `exR0Sqrt`, `posSqrt_exR0`, `exR1`, `exV`,
  `weightedResidual_exPA_exR0`, `posSqrt_exR1`, `weightedResidual_exPA_exR1`,
  `iterate_weightedResidual_exPA_exR0`, `tendsto_iterate_weightedResidual_exPA_exR0`,
  `altWRSeq_ex_one`, `altWRSeq_ex_two_mul`, `altWRSeq_ex_two_mul_add_one`,
  `altWRLimit_ex_eq_zero`, `altWRLimit_ex_lt_shorted`, `exists_altWRLimit_lt_shorted_finTwo`.
* Section 4.1 (Discussion items 1–3): `inner_shorted_exR0_eq_sInf`,
  `sInf_inner_exR0_single_one_add_orthogonal`, `not_commute_exR0_exPA`,
  `weightedResidual_exPA_exR0_ne_compression`, `exists_weightedResidual_not_additive_finTwo`,
  `exists_weightedResidual_not_monotone_finTwo`, `exists_weightedResidual_not_concave_finTwo`,
  `exists_weightedResidual_not_transformer_finTwo`.

## Formalization Notes

* In Section 4 (`WR iteration and its limit`), the prose simplifies the alternating recurrence via
  `Φ_{P_B} = id` to the pure `Φ_{P_A}` orbit `R_{n+1} = Φ_{P_A}(R_n)` (`R_n = 2^{-(n-1)} R_1` for
  `n ≥ 1`), whereas under Section 3's indexing `P_n = P_B` for even `n` (`P_0 = P_B = 0`), step 0
  yields `R_1 = Φ_{P_B}(R_0) = R_0` and `R_{2k} = R_{2k+1} = 2^{-(k-1)} R_1` for `k ≥ 1`. Both the
  pure `Φ_{P_A}` orbit and the exact alternating sequence `altWRSeq exPA exPB exR0` are formalized
  below and have the same limit `0`.
-/

public section

namespace Papers.arxiv_2512_06968

open Filter Topology
open scoped InnerProductSpace InnerProduct

section FinTwoHelpers

private lemma finTwo_ext {x y : EuclideanSpace ℝ (Fin 2)} (h0 : x 0 = y 0) (h1 : x 1 = y 1) :
    x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma clm_finTwo_ext {A B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (h0 : ∀ x, A x 0 = B x 0) (h1 : ∀ x, A x 1 = B x 1) : A = B := by
  ext x i
  fin_cases i
  · exact h0 x
  · exact h1 x

private lemma inner_finTwo_eq (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [star_trivial]
  ring

private lemma single_zero_coord_zero : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = 1 := by
  simp

private lemma single_zero_coord_one : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1 = 0 := by
  simp

private lemma single_one_coord_zero : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 = 0 := by
  simp

private lemma single_one_coord_one : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 = 1 := by
  simp

private lemma inner_single_zero (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ), x⟫_ℝ = x 0 := by
  rw [inner_finTwo_eq, single_zero_coord_zero, single_zero_coord_one]
  ring

private lemma inner_single_one (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪EuclideanSpace.single (1 : Fin 2) (1 : ℝ), x⟫_ℝ = x 1 := by
  rw [inner_finTwo_eq, single_one_coord_zero, single_one_coord_one]
  ring

private lemma norm_single_finTwo (i : Fin 2) :
    ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 i

private lemma det_clm_finTwo_eq (T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    T.det = T (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 *
        T (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 -
      T (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1 *
        T (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)).symm T
  have hMT : Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) M = T :=
    (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)).apply_symm_apply T
  have hentry : ∀ i j : Fin 2, M i j = T (EuclideanSpace.single j (1 : ℝ)) i := fun i j ↦ by
    rw [← hMT, Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_two]
    fin_cases j <;> simp
  conv_lhs => rw [← hMT, Matrix.det_toEuclideanCLM, Matrix.det_fin_two]
  rw [hentry 0 0, hentry 1 1, hentry 0 1, hentry 1 0]
  ring

private lemma posSqrt_smul_real {c : ℝ} (hc : 0 ≤ c)
    {R : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)} (hR : 0 ≤ R) :
    (c • R).posSqrt = Real.sqrt c • R.posSqrt := by
  simpa using posSqrt_smul_of_nonneg hc hR

private lemma weightedResidual_smul_real
    (P : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) {c : ℝ} (hc : 0 ≤ c)
    {R : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)} (hR : 0 ≤ R) :
    weightedResidual P (c • R) = c • weightedResidual P R := by
  simpa using weightedResidual_smul_of_nonneg P hc hR

end FinTwoHelpers

section ExampleData

/-- The initial positive operator `R₀` on `EuclideanSpace ℝ (Fin 2)` with matrix
`[[5, 3], [3, 2]]` in the standard orthonormal basis. -/
noncomputable def exR0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (5 : ℝ) • InnerProductSpace.rankOne ℝ (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) +
    (3 : ℝ) •
      InnerProductSpace.rankOne ℝ (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) +
    (3 : ℝ) •
      InnerProductSpace.rankOne ℝ (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1) +
    (2 : ℝ) • InnerProductSpace.rankOne ℝ (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1)

/-- Definitional unfolding of `exR0`. -/
theorem exR0_def :
    exR0 =
      (5 : ℝ) •
          InnerProductSpace.rankOne ℝ (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) +
        (3 : ℝ) •
          InnerProductSpace.rankOne ℝ (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) +
        (3 : ℝ) •
          InnerProductSpace.rankOne ℝ (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1) +
        (2 : ℝ) •
          InnerProductSpace.rankOne ℝ (EuclideanSpace.single 1 1)
            (EuclideanSpace.single 1 1) := by
  rfl

/-- First coordinate of `exR0 x`. -/
@[simp, grind =]
theorem exR0_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    exR0 x 0 = 5 * x 0 + 3 * x 1 := by
  simp only [exR0_def, add_apply, smul_apply, InnerProductSpace.rankOne_apply, inner_single_zero,
    inner_single_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, single_zero_coord_zero,
    single_one_coord_zero]
  ring

/-- Second coordinate of `exR0 x`. -/
@[simp, grind =]
theorem exR0_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    exR0 x 1 = 3 * x 0 + 2 * x 1 := by
  simp only [exR0_def, add_apply, smul_apply, InnerProductSpace.rankOne_apply, inner_single_zero,
    inner_single_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, single_zero_coord_one,
    single_one_coord_one]
  ring

/-- The positive square root `R₀^{1/2}` of `exR0`, with matrix `[[2, 1], [1, 1]]` in the standard
orthonormal basis. -/
noncomputable def exR0Sqrt : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (2 : ℝ) • InnerProductSpace.rankOne ℝ (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) +
    InnerProductSpace.rankOne ℝ (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) +
    InnerProductSpace.rankOne ℝ (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1) +
    InnerProductSpace.rankOne ℝ (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1)

/-- Definitional unfolding of `exR0Sqrt`. -/
theorem exR0Sqrt_def :
    exR0Sqrt =
      (2 : ℝ) •
          InnerProductSpace.rankOne ℝ (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) +
        InnerProductSpace.rankOne ℝ (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) +
        InnerProductSpace.rankOne ℝ (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1) +
        InnerProductSpace.rankOne ℝ (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1) := by
  rfl

/-- First coordinate of `exR0Sqrt x`. -/
@[simp, grind =]
theorem exR0Sqrt_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    exR0Sqrt x 0 = 2 * x 0 + x 1 := by
  simp only [exR0Sqrt_def, add_apply, smul_apply, InnerProductSpace.rankOne_apply,
    inner_single_zero, inner_single_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    single_zero_coord_zero, single_one_coord_zero]
  ring

/-- Second coordinate of `exR0Sqrt x`. -/
@[simp, grind =]
theorem exR0Sqrt_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    exR0Sqrt x 1 = x 0 + x 1 := by
  simp only [exR0Sqrt_def, add_apply, smul_apply, InnerProductSpace.rankOne_apply,
    inner_single_zero, inner_single_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    single_zero_coord_one, single_one_coord_one]
  ring

/-- Sum-of-squares rank-one decomposition `exR0Sqrt = |e₀⟩⟨e₀| + |e₀ + e₁⟩⟨e₀ + e₁|`. -/
theorem exR0Sqrt_eq_add_rankOne :
    exR0Sqrt =
      InnerProductSpace.rankOne ℝ (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) +
        InnerProductSpace.rankOne ℝ
          (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1)
          (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1) := by
  refine clm_finTwo_ext (fun x ↦ ?_) (fun x ↦ ?_) <;>
    simp [inner_finTwo_eq] ; ring

/-- `exR0Sqrt` is nonnegative in the Loewner order. -/
theorem exR0Sqrt_nonneg : 0 ≤ exR0Sqrt := by
  rw [exR0Sqrt_eq_add_rankOne]
  exact add_nonneg
    (ContinuousLinearMap.nonneg_iff_isPositive.mpr
      (InnerProductSpace.isPositive_rankOne_self _))
    (ContinuousLinearMap.nonneg_iff_isPositive.mpr
      (InnerProductSpace.isPositive_rankOne_self _))

/-- Algebraic square identity `exR0Sqrt ∘L exR0Sqrt = exR0`. -/
theorem exR0Sqrt_comp_self : exR0Sqrt ∘L exR0Sqrt = exR0 := by
  refine clm_finTwo_ext (fun x ↦ ?_) (fun x ↦ ?_) <;> simp <;> ring

/-- `exR0` is nonnegative in the Loewner order. -/
theorem exR0_nonneg : 0 ≤ exR0 := by
  rw [← exR0Sqrt_comp_self, ContinuousLinearMap.nonneg_iff_isPositive]
  have hsa : IsSelfAdjoint exR0Sqrt :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp exR0Sqrt_nonneg).isSelfAdjoint
  simpa only [hsa.adjoint_eq] using ContinuousLinearMap.isPositive_adjoint_comp_self exR0Sqrt

/-- `exR0` is strictly positive in the Loewner order (`0 < exR0`). -/
theorem exR0_pos : 0 < exR0 := by
  refine lt_of_le_of_ne exR0_nonneg fun h ↦ ?_
  have h0 : exR0 (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = 0 := by rw [← h]; simp
  simp at h0

/-- The operator square root `exR0.posSqrt` equals `exR0Sqrt`. -/
theorem posSqrt_exR0 : exR0.posSqrt = exR0Sqrt :=
  ((ContinuousLinearMap.eq_posSqrt_iff exR0_nonneg).mpr
    ⟨exR0Sqrt_nonneg, exR0Sqrt_comp_self⟩).symm

/-- The rank-one orthogonal projection `P_A = |e₀⟩⟨e₀|` onto the first coordinate axis. -/
noncomputable def exPA : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  InnerProductSpace.rankOne ℝ (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)

/-- Definitional unfolding of `exPA`. -/
theorem exPA_def :
    exPA =
      InnerProductSpace.rankOne ℝ (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) := by
  rfl

/-- First coordinate of `exPA x`. -/
@[simp, grind =]
theorem exPA_apply_zero (x : EuclideanSpace ℝ (Fin 2)) : exPA x 0 = x 0 := by
  simp [exPA_def, inner_single_zero]

/-- Second coordinate of `exPA x`. -/
@[simp, grind =]
theorem exPA_apply_one (x : EuclideanSpace ℝ (Fin 2)) : exPA x 1 = 0 := by
  simp [exPA_def, inner_single_zero]

/-- `exPA` is an orthogonal projection (`IsStarProjection`). -/
theorem isStarProjection_exPA : IsStarProjection exPA := by
  rw [exPA_def]
  exact InnerProductSpace.isStarProjection_rankOne_self (norm_single_finTwo 0)

/-- The trivial second projection `P_B = 0` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def exPB : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := 0

/-- Definitional unfolding of `exPB`. -/
theorem exPB_def : exPB = 0 := by
  rfl

/-- Pointwise evaluation of `exPB`. -/
@[simp, grind =]
theorem exPB_apply (x : EuclideanSpace ℝ (Fin 2)) : exPB x = 0 := by
  rfl

/-- `exPB` is an orthogonal projection (`IsStarProjection`). -/
theorem isStarProjection_exPB : IsStarProjection exPB := by
  rw [exPB_def]
  exact ⟨IsIdempotentElem.zero, map_zero ContinuousLinearMap.adjoint⟩

/-- The common kernel `K = ker P_A ⊓ ker P_B` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def exK : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
  exPA.ker ⊓ exPB.ker

/-- Definitional unfolding of `exK`. -/
theorem exK_def : exK = exPA.ker ⊓ exPB.ker := by
  rfl

/-- Coordinate characterization of membership in `exPA.ker`. -/
theorem mem_ker_exPA_iff (x : EuclideanSpace ℝ (Fin 2)) : x ∈ exPA.ker ↔ x 0 = 0 := by
  rw [LinearMap.mem_ker]
  refine ⟨fun h ↦ by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h, fun h0 ↦ ?_⟩
  exact finTwo_ext (by simp [h0]) (by simp)

/-- `ker P_A` is spanned by the second standard basis vector `e₁`. -/
theorem ker_exPA : exPA.ker = Submodule.span ℝ {EuclideanSpace.single 1 (1 : ℝ)} := by
  ext x
  rw [mem_ker_exPA_iff, Submodule.mem_span_singleton]
  refine ⟨fun h0 ↦ ⟨x 1, finTwo_ext (by simp [h0]) (by simp)⟩, ?_⟩
  rintro ⟨c, rfl⟩
  simp

/-- `ker P_B` is the entire space `⊤`. -/
theorem ker_exPB : exPB.ker = ⊤ := by
  ext x
  simp [exPB_def]

/-- Coordinate characterization of membership in `exK`. -/
@[simp, grind =]
theorem mem_exK_iff (x : EuclideanSpace ℝ (Fin 2)) : x ∈ exK ↔ x 0 = 0 := by
  rw [exK_def, Submodule.mem_inf, ker_exPB, mem_ker_exPA_iff]
  simp

/-- `exK = ker P_A ⊓ ker P_B` equals `ℝ ∙ e₁`. -/
theorem exK_eq_span : exK = Submodule.span ℝ {EuclideanSpace.single 1 (1 : ℝ)} := by
  rw [exK_def, ker_exPB, inf_top_eq, ker_exPA]

/-- `exK` is a closed subspace of `EuclideanSpace ℝ (Fin 2)`. -/
theorem isClosed_exK : IsClosed (exK : Set (EuclideanSpace ℝ (Fin 2))) :=
  exK.isClosed_of_finiteDimensional

/-- Coordinate characterization of membership in `exKᗮ`: `y ∈ exKᗮ ↔ y 1 = 0`. -/
theorem mem_exK_orthogonal_iff (y : EuclideanSpace ℝ (Fin 2)) : y ∈ exKᗮ ↔ y 1 = 0 := by
  rw [exK_eq_span, Submodule.mem_orthogonal_singleton_iff_inner_right, inner_single_one]

/-- `exKᗮ` is spanned by the first standard basis vector `e₀`. -/
theorem exK_orthogonal_eq_span : exKᗮ = Submodule.span ℝ {EuclideanSpace.single 0 (1 : ℝ)} := by
  ext y
  rw [mem_exK_orthogonal_iff, Submodule.mem_span_singleton]
  refine ⟨fun h1 ↦ ⟨y 0, finTwo_ext (by simp) (by simp [h1])⟩, ?_⟩
  rintro ⟨c, rfl⟩
  simp

end ExampleData

section ShortedCalculation

/-- The maximal positive operator `[[0, 0], [0, 1/5]]` under `exR0` supported on `exK`. -/
noncomputable def exShorted : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (1 / 5 : ℝ) •
    InnerProductSpace.rankOne ℝ (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1)

/-- Definitional unfolding of `exShorted`. -/
theorem exShorted_def :
    exShorted =
      (1 / 5 : ℝ) •
        InnerProductSpace.rankOne ℝ (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1) := by
  rfl

/-- First coordinate of `exShorted x`. -/
@[simp, grind =]
theorem exShorted_apply_zero (x : EuclideanSpace ℝ (Fin 2)) : exShorted x 0 = 0 := by
  simp [exShorted_def, inner_single_one]

/-- Second coordinate of `exShorted x`. -/
@[simp, grind =]
theorem exShorted_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    exShorted x 1 = (1 / 5 : ℝ) * x 1 := by
  simp [exShorted_def, inner_single_one]

/-- Every positive operator `X` on `EuclideanSpace ℝ (Fin 2)` with `X.range ≤ exK` has the form
`t • |e₁⟩⟨e₁|` with `0 ≤ t`. -/
theorem eq_smul_rankOne_of_nonneg_of_range_le_exK
    {X : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hX : 0 ≤ X) (hrange : X.range ≤ exK) :
    ∃ t : ℝ, 0 ≤ t ∧
      X = t • InnerProductSpace.rankOne ℝ (EuclideanSpace.single 1 1)
        (EuclideanSpace.single 1 1) := by
  have hpos : X.IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.mp hX
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hXe₀ : X e₀ = 0 := by
    refine ext_inner_right ℝ fun y ↦ ?_
    rw [hpos.inner_left_eq_inner_right, inner_zero_left]
    have hy0 : (X y) 0 = 0 := (mem_exK_iff (X y)).mp (hrange ⟨y, rfl⟩)
    rw [inner_single_zero, hy0]
  have hXe₁_mem : X e₁ ∈ Submodule.span ℝ {e₁} := by
    rw [← exK_eq_span]
    exact hrange ⟨e₁, rfl⟩
  obtain ⟨t, ht_eq⟩ := Submodule.mem_span_singleton.mp hXe₁_mem
  have ht_nn : 0 ≤ t := by
    have hnn : 0 ≤ ⟪X e₁, e₁⟫_ℝ := hpos.re_inner_nonneg_left e₁
    rw [← ht_eq, inner_smul_left, conj_trivial, inner_single_one, single_one_coord_one,
      mul_one] at hnn
    exact hnn
  refine ⟨t, ht_nn, clm_finTwo_ext (fun x ↦ ?_) (fun x ↦ ?_)⟩
  · have hx : x = x 0 • e₀ + x 1 • e₁ := finTwo_ext (by simp [e₀, e₁]) (by simp [e₀, e₁])
    conv_lhs => rw [hx, map_add, map_smul, map_smul, hXe₀, ← ht_eq]
    simp [e₁, inner_single_one]
  · have hx : x = x 0 • e₀ + x 1 • e₁ := finTwo_ext (by simp [e₀, e₁]) (by simp [e₀, e₁])
    conv_lhs => rw [hx, map_add, map_smul, map_smul, hXe₀, ← ht_eq]
    simp [e₁, inner_single_one, mul_comm]

/-- Determinant formula `det(exR0 - t • |e₁⟩⟨e₁|) = 1 - 5 * t`. -/
theorem det_exR0_sub_smul_rankOne (t : ℝ) :
    (exR0 -
        t • InnerProductSpace.rankOne ℝ (EuclideanSpace.single 1 1)
          (EuclideanSpace.single 1 1)).det =
      1 - 5 * t := by
  rw [det_clm_finTwo_eq]
  simp only [sub_apply, smul_apply, InnerProductSpace.rankOne_apply, inner_single_one,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, exR0_apply_zero, exR0_apply_one,
    single_zero_coord_zero, single_zero_coord_one, single_one_coord_zero, single_one_coord_one]
  ring

/-- Loewner order threshold: `t • |e₁⟩⟨e₁| ≤ exR0 ↔ t ≤ 1 / 5`. -/
theorem smul_rankOne_le_exR0_iff (t : ℝ) :
    t • InnerProductSpace.rankOne ℝ (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1) ≤
      exR0 ↔ t ≤ 1 / 5 := by
  let P₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    InnerProductSpace.rankOne ℝ (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1)
  let u : EuclideanSpace ℝ (Fin 2) :=
    (5 : ℝ) • EuclideanSpace.single 0 1 + (3 : ℝ) • EuclideanSpace.single 1 1
  constructor
  · intro hle
    let z : EuclideanSpace ℝ (Fin 2) :=
      (3 : ℝ) • EuclideanSpace.single 0 1 - (5 : ℝ) • EuclideanSpace.single 1 1
    have hpos : 0 ≤ ⟪(exR0 - t • P₁) z, z⟫_ℝ :=
      (ContinuousLinearMap.le_def.mp hle).re_inner_nonneg_left z
    rw [inner_finTwo_eq] at hpos
    simp only [P₁, z, sub_apply, smul_apply, InnerProductSpace.rankOne_apply, inner_single_one,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, exR0_apply_zero, exR0_apply_one,
      single_zero_coord_zero, single_zero_coord_one, single_one_coord_zero,
      single_one_coord_one] at hpos
    linarith
  · intro ht
    have hdecomp : exR0 - t • P₁ =
        (1 / 5 : ℝ) • InnerProductSpace.rankOne ℝ u u + (1 / 5 - t) • P₁ := by
      refine clm_finTwo_ext (fun x ↦ ?_) (fun x ↦ ?_) <;>
        simp [P₁, u, inner_finTwo_eq] ; ring
    rw [← sub_nonneg, hdecomp]
    exact add_nonneg
      (ContinuousLinearMap.nonneg_iff_isPositive.mpr
        ((InnerProductSpace.isPositive_rankOne_self u).smul_of_nonneg (by norm_num)))
      (ContinuousLinearMap.nonneg_iff_isPositive.mpr
        ((InnerProductSpace.isPositive_rankOne_self _).smul_of_nonneg (by linarith)))

/-- `exShorted` is nonnegative in the Loewner order. -/
theorem exShorted_nonneg : 0 ≤ exShorted := by
  rw [exShorted_def, ContinuousLinearMap.nonneg_iff_isPositive]
  exact (InnerProductSpace.isPositive_rankOne_self _).smul_of_nonneg (by norm_num)

/-- The range of `exShorted` is contained in `exK`. -/
theorem range_exShorted_le_exK : exShorted.range ≤ exK := by
  rintro _ ⟨x, rfl⟩
  simp

/-- Explicit rank-one factorization of the residual `exR0 - exShorted = [[5, 3], [3, 9/5]]`. -/
theorem exR0_sub_exShorted_eq :
    exR0 - exShorted =
      (1 / 5 : ℝ) • InnerProductSpace.rankOne ℝ
        ((5 : ℝ) • EuclideanSpace.single 0 1 + (3 : ℝ) • EuclideanSpace.single 1 1)
        ((5 : ℝ) • EuclideanSpace.single 0 1 + (3 : ℝ) • EuclideanSpace.single 1 1) := by
  refine clm_finTwo_ext (fun x ↦ ?_) (fun x ↦ ?_) <;>
    simp [inner_finTwo_eq] ; ring

/-- The boundary operator `exR0 - exShorted` has determinant `0`. -/
theorem det_exR0_sub_exShorted : (exR0 - exShorted).det = 0 := by
  rw [exShorted_def, det_exR0_sub_smul_rankOne]
  norm_num

/-- `exShorted ≤ exR0` in the Loewner order. -/
theorem exShorted_le_exR0 : exShorted ≤ exR0 := by
  rw [exShorted_def, smul_rankOne_le_exR0_iff]

/-- `exShorted` is the greatest positive operator under `exR0` with range in `exK`. -/
theorem isGreatest_exShorted :
    IsGreatest {X : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) |
      0 ≤ X ∧ X ≤ exR0 ∧ X.range ≤ exK} exShorted := by
  refine ⟨⟨exShorted_nonneg, exShorted_le_exR0, range_exShorted_le_exK⟩, ?_⟩
  rintro X ⟨hX0, hX_le, hX_range⟩
  obtain ⟨t, -, rfl⟩ := eq_smul_rankOne_of_nonneg_of_range_le_exK hX0 hX_range
  have ht : t ≤ 1 / 5 := (smul_rankOne_le_exR0_iff t).mp hX_le
  have hsub : exShorted -
      t • InnerProductSpace.rankOne ℝ (EuclideanSpace.single 1 1)
        (EuclideanSpace.single 1 1) =
      (1 / 5 - t) • InnerProductSpace.rankOne ℝ (EuclideanSpace.single 1 1)
        (EuclideanSpace.single 1 1) := by
    rw [exShorted_def]
    module
  rw [← sub_nonneg, hsub, ContinuousLinearMap.nonneg_iff_isPositive]
  exact (InnerProductSpace.isPositive_rankOne_self _).smul_of_nonneg (sub_nonneg.mpr ht)

/-- Exact evaluation of the Anderson–Duffin–Trapp shorted operator:
`exR0.shorted exK = exShorted`. -/
theorem shorted_exR0_eq_exShorted : exR0.shorted exK = exShorted :=
  (ContinuousLinearMap.eq_shorted_of_isGreatest isClosed_exK isGreatest_exShorted).symm

/-- The shorted operator `exR0.shorted exK` is strictly positive (`0 < exR0.shorted exK`). -/
theorem shorted_exR0_pos : 0 < exR0.shorted exK := by
  rw [shorted_exR0_eq_exShorted]
  refine lt_of_le_of_ne exShorted_nonneg fun h ↦ ?_
  have h1 : exShorted (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 = 0 := by rw [← h]; simp
  simp at h1

/-- Variational characterization of `exR0.shorted exK`: for every `x`,
`⟪exR0.shorted exK x, x⟫_ℝ = inf_{y ∈ exKᗮ} ⟪exR0 (x + y), x + y⟫_ℝ`. -/
theorem inner_shorted_exR0_eq_sInf (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪exR0.shorted exK x, x⟫_ℝ =
      sInf ((fun y : exKᗮ ↦ ⟪exR0 (x + y), x + y⟫_ℝ) '' Set.univ) :=
  exR0.re_inner_shorted_eq_sInf exR0_nonneg isClosed_exK x

/-- Explicit evaluation of the variational infimum along the unit basis vector `e₁ ∈ exK`:
`inf_{y ∈ exKᗮ} ⟪exR0 (e₁ + y), e₁ + y⟫_ℝ = 1 / 5`. -/
theorem sInf_inner_exR0_single_one_add_orthogonal :
    sInf ((fun y : exKᗮ ↦
      ⟪exR0 (EuclideanSpace.single (1 : Fin 2) (1 : ℝ) + (y : EuclideanSpace ℝ (Fin 2))),
        EuclideanSpace.single (1 : Fin 2) (1 : ℝ) + (y : EuclideanSpace ℝ (Fin 2))⟫_ℝ) ''
          Set.univ) = 1 / 5 := by
  rw [← inner_shorted_exR0_eq_sInf, shorted_exR0_eq_exShorted, inner_finTwo_eq]
  simp

end ShortedCalculation

section IterationAndLimit

/-- The first nontrivial weighted residual iterate `R₁` with matrix `[[1, 1], [1, 1]]` in the
standard orthonormal basis. -/
noncomputable def exR1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  InnerProductSpace.rankOne ℝ (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) +
    InnerProductSpace.rankOne ℝ (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) +
    InnerProductSpace.rankOne ℝ (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1) +
    InnerProductSpace.rankOne ℝ (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1)

/-- Definitional unfolding of `exR1`. -/
theorem exR1_def :
    exR1 =
      InnerProductSpace.rankOne ℝ (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) +
        InnerProductSpace.rankOne ℝ (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) +
        InnerProductSpace.rankOne ℝ (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1) +
        InnerProductSpace.rankOne ℝ (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1) := by
  rfl

/-- First coordinate of `exR1 x`. -/
@[simp, grind =]
theorem exR1_apply_zero (x : EuclideanSpace ℝ (Fin 2)) : exR1 x 0 = x 0 + x 1 := by
  simp only [exR1_def, add_apply, InnerProductSpace.rankOne_apply, inner_single_zero,
    inner_single_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, single_zero_coord_zero,
    single_one_coord_zero]
  ring

/-- Second coordinate of `exR1 x`. -/
@[simp, grind =]
theorem exR1_apply_one (x : EuclideanSpace ℝ (Fin 2)) : exR1 x 1 = x 0 + x 1 := by
  simp only [exR1_def, add_apply, InnerProductSpace.rankOne_apply, inner_single_zero,
    inner_single_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, single_zero_coord_one,
    single_one_coord_one]
  ring

/-- The diagonal unit vector `v = (1 / √2) • (e₀ + e₁)` spanning the range of `exR1`. -/
noncomputable def exV : EuclideanSpace ℝ (Fin 2) :=
  (1 / √2 : ℝ) • (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1)

/-- Definitional unfolding of `exV`. -/
theorem exV_def :
    exV = (1 / √2 : ℝ) • (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1) := by
  rfl

/-- First coordinate of `exV`. -/
@[simp, grind =]
theorem exV_apply_zero : exV 0 = (√2)⁻¹ := by
  simp [exV_def]

/-- Second coordinate of `exV`. -/
@[simp, grind =]
theorem exV_apply_one : exV 1 = (√2)⁻¹ := by
  simp [exV_def]

/-- `exV` has unit Euclidean norm (`‖exV‖ = 1`). -/
theorem norm_exV : ‖exV‖ = 1 := by
  have hsq : ‖exV‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_finTwo_eq, exV_apply_zero, exV_apply_one]
    have hs2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp
    linarith
  nlinarith [norm_nonneg exV]

/-- `|exV⟩⟨exV|` is an orthogonal projection. -/
theorem isStarProjection_rankOne_exV :
    IsStarProjection (InnerProductSpace.rankOne ℝ exV exV) :=
  InnerProductSpace.isStarProjection_rankOne_self norm_exV

/-- Rank-one representation `exR1 = 2 • |exV⟩⟨exV|`. -/
theorem exR1_eq_two_smul_rankOne_exV :
    exR1 = (2 : ℝ) • InnerProductSpace.rankOne ℝ exV exV := by
  have hinv_sq : (√2)⁻¹ ^ 2 = (2 : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
  refine clm_finTwo_ext (fun x ↦ ?_) (fun x ↦ ?_)
  · simp only [exR1_apply_zero, smul_apply, InnerProductSpace.rankOne_apply, inner_finTwo_eq,
      exV_apply_zero, exV_apply_one, PiLp.smul_apply, smul_eq_mul]
    linear_combination -2 * (x 0 + x 1) * hinv_sq
  · simp only [exR1_apply_one, smul_apply, InnerProductSpace.rankOne_apply, inner_finTwo_eq,
      exV_apply_zero, exV_apply_one, PiLp.smul_apply, smul_eq_mul]
    linear_combination -2 * (x 0 + x 1) * hinv_sq

/-- `exR1` is nonnegative in the Loewner order. -/
theorem exR1_nonneg : 0 ≤ exR1 := by
  rw [exR1_eq_two_smul_rankOne_exV, ContinuousLinearMap.nonneg_iff_isPositive]
  exact (InnerProductSpace.isPositive_rankOne_self exV).smul_of_nonneg (by norm_num)

private lemma smul_exR1_nonneg {c : ℝ} (hc : 0 ≤ c) : 0 ≤ c • exR1 :=
  ContinuousLinearMap.nonneg_iff_isPositive.mpr
    ((ContinuousLinearMap.nonneg_iff_isPositive.mp exR1_nonneg).smul_of_nonneg hc)

/-- First non-commuting weighted residual step: `weightedResidual exPA exR0 = exR1`. -/
theorem weightedResidual_exPA_exR0 : weightedResidual exPA exR0 = exR1 := by
  refine clm_finTwo_ext (fun x ↦ ?_) (fun x ↦ ?_) <;>
    simp [weightedResidual_apply, posSqrt_exR0]

/-- Square root of `exR1`: `exR1.posSqrt = √2 • |exV⟩⟨exV|`. -/
theorem posSqrt_exR1 : exR1.posSqrt = √2 • InnerProductSpace.rankOne ℝ exV exV := by
  have hP_nn : 0 ≤ InnerProductSpace.rankOne ℝ exV exV :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr (InnerProductSpace.isPositive_rankOne_self exV)
  rw [exR1_eq_two_smul_rankOne_exV, posSqrt_smul_real (by norm_num : (0 : ℝ) ≤ 2) hP_nn,
    ContinuousLinearMap.posSqrt_of_isStarProjection isStarProjection_rankOne_exV]

/-- Contraction step on `exR1`: `weightedResidual exPA exR1 = (1 / 2) • exR1`. -/
theorem weightedResidual_exPA_exR1 : weightedResidual exPA exR1 = (1 / 2 : ℝ) • exR1 := by
  have hinv_sq : (√2)⁻¹ ^ 2 = (2 : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hinner1 : ⟪exV, EuclideanSpace.single (0 : Fin 2) (1 : ℝ)⟫_ℝ = (√2)⁻¹ := by
    rw [inner_finTwo_eq, exV_apply_zero, exV_apply_one, single_zero_coord_zero,
      single_zero_coord_one]
    ring
  have hinner2 : ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ), exV⟫_ℝ = (√2)⁻¹ := by
    rw [inner_single_zero, exV_apply_zero]
  rw [weightedResidual_eq_sub exPA exR1_nonneg, posSqrt_exR1, ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_smul, smul_smul, ← sq, hs2, exPA_def,
    InnerProductSpace.rankOne_comp_rankOne, ContinuousLinearMap.comp_smul,
    InnerProductSpace.rankOne_comp_rankOne, hinner1, hinner2, smul_smul, smul_smul, mul_assoc,
    ← sq, hinv_sq, exR1_eq_two_smul_rankOne_exV]
  module

/-- Since `exPB = 0`, `weightedResidual exPB R = R` for every `0 ≤ R`. -/
@[simp]
theorem weightedResidual_exPB
    {R : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)} (hR : 0 ≤ R) :
    weightedResidual exPB R = R := by
  rw [exPB_def, weightedResidual_zero_proj hR]

/-- Closed-form geometric formula for the pure `Φ_{exPA}` iteration: for `n ≥ 1`,
`(weightedResidual exPA)^[n] exR0 = ((2 : ℝ)⁻¹ ^ (n - 1)) • exR1`. -/
theorem iterate_weightedResidual_exPA_exR0 {n : ℕ} (hn : 1 ≤ n) :
    (weightedResidual exPA)^[n] exR0 = ((2 : ℝ)⁻¹ ^ (n - 1)) • exR1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction m with
  | zero =>
      simp [weightedResidual_exPA_exR0]
  | succ m ih =>
      have hm1 : 1 ≤ 1 + m := by omega
      have hpow_nn : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (1 + m - 1) := pow_nonneg (by norm_num) _
      rw [show 1 + (m + 1) = (1 + m) + 1 by omega, Function.iterate_succ_apply', ih hm1,
        weightedResidual_smul_real exPA hpow_nn exR1_nonneg, weightedResidual_exPA_exR1,
        smul_smul]
      congr 1
      rw [show 1 + m + 1 - 1 = (1 + m - 1) + 1 by omega, pow_succ]
      ring

private lemma tendsto_half_pow_smul_exR1 :
    Tendsto (fun m : ℕ ↦ ((2 : ℝ)⁻¹ ^ m) • exR1) atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
    (by norm_num : (2 : ℝ)⁻¹ < 1)).smul_const exR1
  have h0 : (0 : ℝ) • exR1 = 0 := zero_smul ℝ exR1
  rwa [h0] at h

/-- Operator-norm convergence of the pure `Φ_{exPA}` orbit `(weightedResidual exPA)^[n] exR0`
to `0`. -/
theorem tendsto_iterate_weightedResidual_exPA_exR0_norm :
    Tendsto (fun n ↦ (weightedResidual exPA)^[n] exR0) atTop (𝓝 0) := by
  have hshift : Tendsto (fun n : ℕ ↦ ((2 : ℝ)⁻¹ ^ (n - 1)) • exR1) atTop (𝓝 0) :=
    tendsto_half_pow_smul_exR1.comp
      (tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun n hn ↦ by omega⟩)
  refine hshift.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (iterate_weightedResidual_exPA_exR0 hn).symm

/-- Strong-operator-topology convergence of the pure `Φ_{exPA}` orbit
`(weightedResidual exPA)^[n] exR0 x` to `0`. -/
theorem tendsto_iterate_weightedResidual_exPA_exR0 (x : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun n ↦ (weightedResidual exPA)^[n] exR0 x) atTop (𝓝 0) := by
  have heval := ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 2)) x).continuous.tendsto
    0).comp tendsto_iterate_weightedResidual_exPA_exR0_norm
  exact heval

/-- At `n = 0`, `altWRSeq exPA exPB exR0 0 = exR0`. -/
theorem altWRSeq_ex_zero : altWRSeq exPA exPB exR0 0 = exR0 :=
  altWRSeq_zero exPA exPB exR0

/-- At `n = 1`, step 0 applies `exPB = 0`, so `altWRSeq exPA exPB exR0 1 = exR0`. -/
theorem altWRSeq_ex_one : altWRSeq exPA exPB exR0 1 = exR0 := by
  rw [show (1 : ℕ) = 2 * 0 + 1 by rfl, altWRSeq_two_mul_add_one, altWRSeq_zero,
    weightedResidual_exPB exR0_nonneg]

/-- Even-indexed terms of `altWRSeq exPA exPB exR0`: for `k ≥ 1`,
`altWRSeq exPA exPB exR0 (2 * k) = ((2 : ℝ)⁻¹ ^ (k - 1)) • exR1`. -/
theorem altWRSeq_ex_two_mul {k : ℕ} (hk : 1 ≤ k) :
    altWRSeq exPA exPB exR0 (2 * k) = ((2 : ℝ)⁻¹ ^ (k - 1)) • exR1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction m with
  | zero =>
      rw [show 2 * (1 + 0) = 2 * 0 + 2 by rfl, altWRSeq_two_mul_add_two, altWRSeq_ex_one,
        weightedResidual_exPA_exR0]
      simp
  | succ m ih =>
      have hm1 : 1 ≤ 1 + m := by omega
      have hpow_nn : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (1 + m - 1) := pow_nonneg (by norm_num) _
      have hodd : altWRSeq exPA exPB exR0 (2 * (1 + m) + 1) =
          ((2 : ℝ)⁻¹ ^ (1 + m - 1)) • exR1 := by
        rw [altWRSeq_two_mul_add_one, ih hm1, weightedResidual_exPB (smul_exR1_nonneg hpow_nn)]
      rw [show 2 * (1 + (m + 1)) = 2 * (1 + m) + 2 by omega, altWRSeq_two_mul_add_two, hodd,
        weightedResidual_smul_real exPA hpow_nn exR1_nonneg, weightedResidual_exPA_exR1,
        smul_smul]
      congr 1
      rw [show 1 + (m + 1) - 1 = (1 + m - 1) + 1 by omega, pow_succ]
      ring

/-- Odd-indexed terms of `altWRSeq exPA exPB exR0`: for `k ≥ 1`,
`altWRSeq exPA exPB exR0 (2 * k + 1) = ((2 : ℝ)⁻¹ ^ (k - 1)) • exR1`. -/
theorem altWRSeq_ex_two_mul_add_one {k : ℕ} (hk : 1 ≤ k) :
    altWRSeq exPA exPB exR0 (2 * k + 1) = ((2 : ℝ)⁻¹ ^ (k - 1)) • exR1 := by
  have hpow_nn : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (k - 1) := pow_nonneg (by norm_num) _
  rw [altWRSeq_two_mul_add_one, altWRSeq_ex_two_mul hk,
    weightedResidual_exPB (smul_exR1_nonneg hpow_nn)]

/-- Strong-operator-topology convergence of `altWRSeq exPA exPB exR0` to `0`. -/
theorem tendsto_altWRSeq_ex_zero (x : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun n ↦ altWRSeq exPA exPB exR0 n x) atTop (𝓝 0) := by
  have hpow : Tendsto (fun m : ℕ ↦ (((2 : ℝ)⁻¹ ^ m) • exR1) x) atTop (𝓝 0) :=
    ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 2)) x).continuous.tendsto 0).comp
      tendsto_half_pow_smul_exR1
  have hdiv : Tendsto (fun n : ℕ ↦ n / 2 - 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * (b + 1), fun n hn ↦ by omega⟩
  refine (hpow.comp hdiv).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  change (((2 : ℝ)⁻¹ ^ (n / 2 - 1)) • exR1) x = altWRSeq exPA exPB exR0 n x
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hk' : 1 ≤ k := by omega
    rw [show (k + k) / 2 = k by omega, show k + k = 2 * k by omega, altWRSeq_ex_two_mul hk']
  · have hk' : 1 ≤ k := by omega
    rw [show (2 * k + 1) / 2 = k by omega, altWRSeq_ex_two_mul_add_one hk']

/-- The alternating weighted residual limit `altWRLimit exPA exPB exR0` vanishes identically. -/
theorem altWRLimit_ex_eq_zero : altWRLimit exPA exPB exR0 = 0 := by
  symm
  exact eq_altWRLimit_of_tendsto isStarProjection_exPA isStarProjection_exPB exR0_nonneg
    fun x ↦ by simpa using tendsto_altWRSeq_ex_zero x

/-- **Non-commutative gap on `EuclideanSpace ℝ (Fin 2)`**: the alternating weighted residual limit
`altWRLimit exPA exPB exR0` is strictly smaller than the shorted operator `exR0.shorted exK`
(`0 < (1 / 5) • |e₁⟩⟨e₁|`). -/
theorem altWRLimit_ex_lt_shorted : altWRLimit exPA exPB exR0 < exR0.shorted exK := by
  rw [altWRLimit_ex_eq_zero]
  exact shorted_exR0_pos

/-- Existential summary of the two-dimensional non-commutative gap: there exist orthogonal
projections `P_A, P_B` and a strictly positive operator `R₀` on `EuclideanSpace ℝ (Fin 2)` whose
alternating weighted residual limit vanishes while the shorted operator on `P_A.ker ⊓ P_B.ker` is
strictly positive. -/
theorem exists_altWRLimit_lt_shorted_finTwo :
    ∃ P_A P_B R₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      IsStarProjection P_A ∧ IsStarProjection P_B ∧ 0 < R₀ ∧
        altWRLimit P_A P_B R₀ = 0 ∧ 0 < R₀.shorted (P_A.ker ⊓ P_B.ker) ∧
        altWRLimit P_A P_B R₀ < R₀.shorted (P_A.ker ⊓ P_B.ker) :=
  ⟨exPA, exPB, exR0, isStarProjection_exPA, isStarProjection_exPB, exR0_pos,
    altWRLimit_ex_eq_zero, shorted_exR0_pos, altWRLimit_ex_lt_shorted⟩

end IterationAndLimit

section DiscussionWitnesses

/-- `exR0` and `exPA` do not commute. -/
theorem not_commute_exR0_exPA : ¬ Commute exR0 exPA := by
  intro hcomm
  have h := congrArg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦
    T (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1) hcomm.eq
  simp at h

/-- On the non-commuting pair `(exPA, exR0)`, `weightedResidual exPA exR0` differs from the
classical linear compression `(1 - exPA) ∘L exR0 ∘L (1 - exPA)`. -/
theorem weightedResidual_exPA_exR0_ne_compression :
    weightedResidual exPA exR0 ≠ (1 - exPA) ∘L exR0 ∘L (1 - exPA) :=
  mt (weightedResidual_eq_compression_iff_commute isStarProjection_exPA exR0_nonneg).mp
    not_commute_exR0_exPA

private noncomputable def finTwoVec (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  a • EuclideanSpace.single 0 1 + b • EuclideanSpace.single 1 1

private lemma finTwoVec_coord_zero (a b : ℝ) : (finTwoVec a b) 0 = a := by
  simp [finTwoVec]

private lemma finTwoVec_coord_one (a b : ℝ) : (finTwoVec a b) 1 = b := by
  simp [finTwoVec]

private lemma finTwoVec_norm_one (a b : ℝ) (hab : a * a + b * b = 1) : ‖finTwoVec a b‖ = 1 := by
  have hsq : ‖finTwoVec a b‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_finTwo_eq, finTwoVec_coord_zero, finTwoVec_coord_one,
      hab]
  nlinarith [norm_nonneg (finTwoVec a b)]

private lemma finTwo_discussion_setup :
    ∃ (P A B C : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (e₀ : EuclideanSpace ℝ (Fin 2)),
      IsStarProjection P ∧ 0 ≤ A ∧ 0 ≤ B ∧ A ≤ 1 ∧ A + B = 1 ∧
        P e₀ = e₀ ∧ ‖e₀‖ = 1 ∧ ⟪A e₀, e₀⟫_ℝ = 1 / 2 ∧
        weightedResidual P A = (1 / 2 : ℝ) • A ∧
        weightedResidual P B = (1 / 2 : ℝ) • B ∧
        C† ∘L A ∘L C = P ∧ weightedResidual P P = 0 := by
  let e₀ := finTwoVec 1 0
  let u := finTwoVec (1 / √2) (1 / √2)
  let v := finTwoVec (1 / √2) (-(1 / √2))
  let P := InnerProductSpace.rankOne ℝ e₀ e₀
  let A := InnerProductSpace.rankOne ℝ u u
  let B := InnerProductSpace.rankOne ℝ v v
  let C := InnerProductSpace.rankOne ℝ u e₀
  have hinv_sq : (√2)⁻¹ ^ 2 = (2 : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
  have hhalf : (1 / √2 : ℝ) * (1 / √2) = 1 / 2 := by
    have hs2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp
    linarith
  have he₀_norm : ‖e₀‖ = 1 := finTwoVec_norm_one 1 0 (by norm_num)
  have hu_norm : ‖u‖ = 1 := finTwoVec_norm_one (1 / √2) (1 / √2) (by linarith)
  have hv_norm : ‖v‖ = 1 := finTwoVec_norm_one (1 / √2) (-(1 / √2)) (by linarith)
  have hP_proj : IsStarProjection P := InnerProductSpace.isStarProjection_rankOne_self he₀_norm
  have hA_proj : IsStarProjection A := InnerProductSpace.isStarProjection_rankOne_self hu_norm
  have hB_proj : IsStarProjection B := InnerProductSpace.isStarProjection_rankOne_self hv_norm
  have hA_nn : 0 ≤ A :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr (InnerProductSpace.isPositive_rankOne_self u)
  have hB_nn : 0 ≤ B :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr (InnerProductSpace.isPositive_rankOne_self v)
  have hA_le_one : A ≤ 1 := by
    rw [← ContinuousLinearMap.norm_le_one_iff_le_one_of_nonneg hA_nn]
    dsimp only [A]
    rw [InnerProductSpace.norm_rankOne, hu_norm, mul_one]
  have hsum : A + B = 1 := by
    refine clm_finTwo_ext (fun x ↦ ?_) (fun x ↦ ?_)
    · simp only [A, B, u, v, add_apply, InnerProductSpace.rankOne_apply, inner_finTwo_eq,
        finTwoVec_coord_zero, finTwoVec_coord_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        one_apply_eq_self, one_div]
      linear_combination 2 * x 0 * hinv_sq
    · simp only [A, B, u, v, add_apply, InnerProductSpace.rankOne_apply, inner_finTwo_eq,
        finTwoVec_coord_zero, finTwoVec_coord_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        one_apply_eq_self, one_div]
      linear_combination 2 * x 1 * hinv_sq
  have hPe₀ : P e₀ = e₀ := by
    dsimp only [P]
    rw [InnerProductSpace.rankOne_apply, real_inner_self_eq_norm_sq, he₀_norm, one_pow, one_smul]
  have hAe₀ : ⟪A e₀, e₀⟫_ℝ = 1 / 2 := by
    simp only [A, e₀, u, InnerProductSpace.rankOne_apply, inner_smul_left, conj_trivial,
      inner_finTwo_eq, finTwoVec_coord_zero, finTwoVec_coord_one]
    linarith
  have hue₀ : ⟪u, e₀⟫_ℝ * ⟪e₀, u⟫_ℝ = 1 / 2 := by
    simp only [e₀, u, inner_finTwo_eq, finTwoVec_coord_zero, finTwoVec_coord_one]
    linarith
  have hve₀ : ⟪v, e₀⟫_ℝ * ⟪e₀, v⟫_ℝ = 1 / 2 := by
    simp only [e₀, v, inner_finTwo_eq, finTwoVec_coord_zero, finTwoVec_coord_one]
    linarith
  have hwrA : weightedResidual P A = (1 / 2 : ℝ) • A := by
    rw [weightedResidual_eq_sub P hA_nn, ContinuousLinearMap.posSqrt_of_isStarProjection hA_proj]
    dsimp only [A, P]
    rw [InnerProductSpace.rankOne_comp_rankOne, ContinuousLinearMap.comp_smul,
      InnerProductSpace.rankOne_comp_rankOne, smul_smul, mul_comm, hue₀]
    module
  have hwrB : weightedResidual P B = (1 / 2 : ℝ) • B := by
    rw [weightedResidual_eq_sub P hB_nn, ContinuousLinearMap.posSqrt_of_isStarProjection hB_proj]
    dsimp only [B, P]
    rw [InnerProductSpace.rankOne_comp_rankOne, ContinuousLinearMap.comp_smul,
      InnerProductSpace.rankOne_comp_rankOne, smul_smul, mul_comm, hve₀]
    module
  have hCAC : C† ∘L A ∘L C = P := by
    have huu : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu_norm, one_pow]
    dsimp only [C, A, P]
    rw [InnerProductSpace.adjoint_rankOne, InnerProductSpace.rankOne_comp_rankOne, huu, one_smul,
      InnerProductSpace.rankOne_comp_rankOne, huu, one_smul]
  have hP_nn : 0 ≤ P :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr (InnerProductSpace.isPositive_rankOne_self e₀)
  have hPP : P ∘L P = P := hP_proj.isIdempotentElem.eq
  have hwrP : weightedResidual P P = 0 := by
    rw [weightedResidual_eq_sub P hP_nn, ContinuousLinearMap.posSqrt_of_isStarProjection hP_proj,
      hPP, hPP, sub_self]
  exact ⟨P, A, B, C, e₀, hP_proj, hA_nn, hB_nn, hA_le_one, hsum, hPe₀, he₀_norm, hAe₀, hwrA,
    hwrB, hCAC, hwrP⟩

/-- Non-additivity witness: there exist an orthogonal projection `P` and positive operators
`A, B` on `EuclideanSpace ℝ (Fin 2)` such that
`weightedResidual P (A + B) ≠ weightedResidual P A + weightedResidual P B`. -/
theorem exists_weightedResidual_not_additive_finTwo :
    ∃ P A B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      IsStarProjection P ∧ 0 ≤ A ∧ 0 ≤ B ∧
        weightedResidual P (A + B) ≠ weightedResidual P A + weightedResidual P B := by
  rcases finTwo_discussion_setup with
    ⟨P, A, B, -, e₀, hP, hA_nn, hB_nn, -, hsum, hPe₀, he₀_norm, -, hwrA, hwrB, -, -⟩
  refine ⟨P, A, B, hP, hA_nn, hB_nn, fun heq ↦ ?_⟩
  have hlhs : weightedResidual P (A + B) e₀ = 0 := by
    simp [hsum, hPe₀]
  have hrhs : (weightedResidual P A + weightedResidual P B) e₀ = (1 / 2 : ℝ) • e₀ := by
    rw [hwrA, hwrB, ← smul_add, hsum]
    simp
  have h0 := congr($heq e₀)
  rw [hlhs, hrhs] at h0
  have hnorm : ‖(1 / 2 : ℝ) • e₀‖ = 0 := by rw [← h0, norm_zero]
  rw [norm_smul, Real.norm_of_nonneg (by norm_num), he₀_norm, mul_one] at hnorm
  norm_num at hnorm

/-- Non-monotonicity witness: there exist an orthogonal projection `P` and positive operators
`0 ≤ A ≤ B` on `EuclideanSpace ℝ (Fin 2)` such that
`¬ weightedResidual P A ≤ weightedResidual P B`. -/
theorem exists_weightedResidual_not_monotone_finTwo :
    ∃ P A B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      IsStarProjection P ∧ 0 ≤ A ∧ A ≤ B ∧
        ¬ weightedResidual P A ≤ weightedResidual P B := by
  rcases finTwo_discussion_setup with
    ⟨P, A, -, -, e₀, hP, hA_nn, -, hA_le_one, -, hPe₀, -, hAe₀, hwrA, -, -, -⟩
  refine ⟨P, A, 1, hP, hA_nn, hA_le_one, fun hle ↦ ?_⟩
  have hpos : 0 ≤ ⟪(weightedResidual P 1 - weightedResidual P A) e₀, e₀⟫_ℝ :=
    (ContinuousLinearMap.le_def.mp hle).re_inner_nonneg_left e₀
  have h1 : weightedResidual P (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) e₀ =
      0 := by
    simp [hPe₀]
  rw [sub_apply, h1, hwrA, smul_apply, inner_sub_left, inner_zero_left, zero_sub,
    inner_smul_left, conj_trivial, hAe₀] at hpos
  linarith

/-- Non-concavity witness: there exist an orthogonal projection `P` and positive operators
`A, B` on `EuclideanSpace ℝ (Fin 2)` such that `(1 / 2) • Φ_P(A) + (1 / 2) • Φ_P(B)` is not
bounded above by `Φ_P((1 / 2) • A + (1 / 2) • B)`. -/
theorem exists_weightedResidual_not_concave_finTwo :
    ∃ P A B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      IsStarProjection P ∧ 0 ≤ A ∧ 0 ≤ B ∧
        ¬ ((1 / 2 : ℝ) • weightedResidual P A + (1 / 2 : ℝ) • weightedResidual P B ≤
          weightedResidual P ((1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B)) := by
  rcases finTwo_discussion_setup with
    ⟨P, A, B, -, e₀, hP, hA_nn, hB_nn, -, hsum, hPe₀, he₀_norm, -, hwrA, hwrB, -, -⟩
  refine ⟨P, A, B, hP, hA_nn, hB_nn, fun hle ↦ ?_⟩
  have hpos : 0 ≤ ⟪(weightedResidual P ((1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B) -
      ((1 / 2 : ℝ) • weightedResidual P A + (1 / 2 : ℝ) • weightedResidual P B)) e₀, e₀⟫_ℝ :=
    (ContinuousLinearMap.le_def.mp hle).re_inner_nonneg_left e₀
  have hhalf_wr : weightedResidual P ((1 / 2 : ℝ) • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ]
      EuclideanSpace ℝ (Fin 2))) = (1 / 2 : ℝ) • weightedResidual P 1 :=
    weightedResidual_smul_real P (by norm_num)
      (ContinuousLinearMap.nonneg_iff_isPositive.mpr ContinuousLinearMap.isPositive_one)
  have hrhs : weightedResidual P ((1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B) e₀ = 0 := by
    rw [← smul_add (1 / 2 : ℝ) A B, hsum, hhalf_wr]
    simp [hPe₀]
  have hlhs : ((1 / 2 : ℝ) • weightedResidual P A + (1 / 2 : ℝ) • weightedResidual P B) e₀ =
      (1 / 4 : ℝ) • e₀ := by
    rw [hwrA, hwrB, smul_smul, smul_smul, ← smul_add ((1 / 2 : ℝ) * (1 / 2)) A B, hsum]
    norm_num
  rw [sub_apply, hrhs, hlhs, inner_sub_left, inner_zero_left, zero_sub,
    inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq, he₀_norm] at hpos
  linarith

/-- Failure of the Kubo–Ando transformer inequality: there exist an operator `C`, an orthogonal
projection `P`, and a positive operator `R` on `EuclideanSpace ℝ (Fin 2)` such that
`¬ (C† ∘L weightedResidual P R ∘L C ≤ weightedResidual P (C† ∘L R ∘L C))`. -/
theorem exists_weightedResidual_not_transformer_finTwo :
    ∃ C P R : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      IsStarProjection P ∧ 0 ≤ R ∧
        ¬ (C† ∘L weightedResidual P R ∘L C ≤ weightedResidual P (C† ∘L R ∘L C)) := by
  rcases finTwo_discussion_setup with
    ⟨P, A, -, C, e₀, hP, hA_nn, -, -, -, hPe₀, he₀_norm, -, hwrA, -, hCAC, hwrP⟩
  refine ⟨C, P, A, hP, hA_nn, fun hle ↦ ?_⟩
  have hpos : 0 ≤ ⟪(weightedResidual P (C† ∘L A ∘L C) -
      (C† ∘L weightedResidual P A ∘L C)) e₀, e₀⟫_ℝ :=
    (ContinuousLinearMap.le_def.mp hle).re_inner_nonneg_left e₀
  have hlhs : (C† ∘L weightedResidual P A ∘L C) e₀ = (1 / 2 : ℝ) • e₀ := by
    rw [hwrA, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, hCAC,
      smul_apply, hPe₀]
  rw [hCAC, hwrP, sub_apply, zero_apply, hlhs, inner_sub_left,
    inner_zero_left, zero_sub, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq,
    he₀_norm] at hpos
  linarith

end DiscussionWitnesses

end Papers.arxiv_2512_06968
