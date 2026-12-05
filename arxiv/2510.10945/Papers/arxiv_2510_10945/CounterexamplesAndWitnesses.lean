module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haishan Ye, Xiangyu Chang, Xi Chen, "A
   Unified Zeroth-Order Optimization Framework via Oblivious Randomized Sketching",
   arXiv:2510.10945, https://arxiv.org/abs/2510.10945. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_10945.MatrixAndConvexLemmas
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Errata Counterexamples and Joint Non-Vacuity Witnesses

Formalizes concrete, standard-Lean-axiom counterexamples for the four source discrepancies
documented in `README.md#formalization-notes` and non-degenerate joint non-vacuity witnesses for the
standing
assumptions of Sections 2–6 of Haishan Ye, Xiangyu Chang, and Xi Chen, *A Unified Zeroth-Order
Optimization Framework via Oblivious Randomized Sketching* (`arXiv:2510.10945`).

All proofs use only standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_10945.counterexample_eq_sta`:
  Counterexample to the spurious factor `4` in Eq. `eq:sta` (`Sec2_Problem_Setting.tex:146-150`).
* `Papers.arxiv_2510_10945.counterexample_lem_ske_union_bound`:
  Counterexample to the omitted union-bound factor of `2` in Lemma `lem:ske`
  (`Sec3_convegence_convex_quad.tex:79-88`).
* `Papers.arxiv_2510_10945.counterexample_eq_tg_literal`:
  Counterexample showing literal Eq. `eq:tg` (`Sec4_Hessian_Aware.tex:16, 34`) with the extra
  `1 / ℓ` factor fails Lemma `lem:tg_prop`, whereas the repaired `hessianZoGradEst` satisfies it.
* `Papers.arxiv_2510_10945.counterexample_thm_trace_gaussian_col_norm`:
  Counterexample to the Gaussian column-norm tail bound in Theorem `thm:trace`
  (`Sec6_Trace_Estimation.tex:42`, `appendix.tex:511`) missing the factor `3` before
  `log (ℓ / δ)`.
* `Papers.arxiv_2510_10945.witness_quadratic_and_hessian_aware`:
  Non-degenerate `d = 2` joint non-vacuity witness for the standing hypotheses of Theorems
  `thm:main` and `thm:main1`.
* `Papers.arxiv_2510_10945.witness_smooth_strongly_convex_hessian_lipschitz`:
  Non-quadratic `C^2` strongly convex, smooth, and Hessian-Lipschitz witness on `ℝ^2` for
  Sections 5 and 6.
-/

public section

namespace Papers.arxiv_2510_10945

noncomputable section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace
open MeasureTheory ProbabilityTheory Set PaperLib

/-! ### Private Helpers for Rank-One Norms and Uniform Measure on `Fin 3` -/

/-- Operator norm bound for a symmetric rank-one matrix `M i j = c * r i * r j`. -/
private lemma opNorm_rankOneSymm_le {d : ℕ} (c : ℝ) (r : EuclideanSpace ℝ (Fin d))
    (M : Matrix (Fin d) (Fin d) ℝ) (hM : ∀ i j, M i j = c * r.ofLp i * r.ofLp j) :
    ‖M‖ ≤ |c| * ‖r‖ ^ 2 := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  have hmul : M.toEuclideanLin x = (c * ⟪r, x⟫) • r := by
    ext i
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, hM, WithLp.ofLp_smul,
      Pi.smul_apply, smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    calc ∑ j : Fin d, c * r.ofLp i * r.ofLp j * x.ofLp j
        = ∑ j : Fin d, (c * r.ofLp i) * (x.ofLp j * r.ofLp j) := by
            refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (c * r.ofLp i) * ∑ j : Fin d, x.ofLp j * r.ofLp j := (Finset.mul_sum _ _ _).symm
      _ = c * (∑ j : Fin d, x.ofLp j * r.ofLp j) * r.ofLp i := by ring
  change ‖M.toEuclideanLin x‖ ≤ |c| * ‖r‖ ^ 2 * ‖x‖
  rw [hmul, norm_smul, Real.norm_eq_abs, abs_mul]
  have hcs : |⟪r, x⟫| ≤ ‖r‖ * ‖x‖ := abs_real_inner_le_norm r x
  have h1 : |c| * |⟪r, x⟫| * ‖r‖ ≤ |c| * (‖r‖ * ‖x‖) * ‖r‖ := by gcongr
  linarith [show |c| * (‖r‖ * ‖x‖) * ‖r‖ = |c| * ‖r‖ ^ 2 * ‖x‖ by ring]

/-- Convert `HasFDerivAt φ (innerSL ℝ g) x` into `gradient φ x = g`. -/
private lemma gradient_eq_of_hasFDerivAt_innerSL {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x g : EuclideanSpace ℝ (Fin d)} (h : HasFDerivAt φ (innerSL ℝ g) x) :
    gradient φ x = g := by
  have hdual : innerSL ℝ g = InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) g := by
    ext v; rfl
  rw [hdual] at h
  simpa using h.hasGradientAt.gradient

/-- Express `innerSL ℝ !₂[a, b]` on `ℝ^2` as a linear combination of coordinate projections. -/
private lemma innerSL_fin2_eq (a b : ℝ) :
    innerSL ℝ (WithLp.toLp 2 ![a, b]) =
      a • (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
      b • (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := by
  ext v
  have hp0 : (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) v = v.ofLp 0 :=
    rfl
  have hp1 : (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) v = v.ofLp 1 :=
    rfl
  simp only [innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, add_apply, smul_apply, smul_eq_mul,
    hp0, hp1]
  ring

/-- Fréchet derivative of a squared coordinate `y ↦ y.ofLp i ^ 2` on `EuclideanSpace ℝ (Fin d)`. -/
private lemma hasFDerivAt_proj_sq {d : ℕ} (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y.ofLp i ^ 2)
      ((2 * x.ofLp i) • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) x := by
  let p : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj i
  have hp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y.ofLp i) p x := p.hasFDerivAt
  convert hp.pow 2 using 1
  ext v
  simp [p, nsmul_eq_mul, mul_assoc]

/-- Uniform probability measure on `Fin 3`. -/
private def unifFin3 : Measure (Fin 3) :=
  (3 : ENNReal)⁻¹ • Measure.count

private lemma isProbabilityMeasure_unifFin3 : IsProbabilityMeasure unifFin3 := by
  refine ⟨?_⟩
  have h : Measure.count (Set.univ : Set (Fin 3)) = 3 := by
    rw [← Finset.coe_univ, Measure.count_apply_finset, Finset.card_univ, Fintype.card_fin]
    norm_num
  rw [unifFin3, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, h,
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

/-- Non-identity 3-outcome oblivious `(1/4, 1, 1/3)`-random sketching matrix on `ℝ^{2 × 2}`. -/
private def sketchFin3 : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => 1
  | 1 => Matrix.diagonal ![Real.sqrt (1 / 3), 1]
  | 2 => Matrix.diagonal ![1, Real.sqrt (5 / 3)]

private lemma unifFin3_real_pair {a b : Fin 3} (hab : a ≠ b) :
    unifFin3.real ({a, b} : Set (Fin 3)) = 2 / 3 := by
  have hcount : Measure.count ({a, b} : Set (Fin 3)) = 2 := by
    rw [show ({a, b} : Set (Fin 3)) = (↑({a, b} : Finset (Fin 3)) : Set (Fin 3)) by simp,
      Measure.count_apply_finset, Finset.card_pair hab]
    norm_num
  rw [Measure.real, unifFin3, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hcount,
    ENNReal.toReal_mul, ENNReal.toReal_inv]
  norm_num

private lemma unifFin3_real_singleton (a : Fin 3) :
    unifFin3.real ({a} : Set (Fin 3)) = 1 / 3 := by
  rw [Measure.real, unifFin3, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.count_singleton, mul_one, ENNReal.toReal_inv]
  norm_num

/-- `sketchFin3` is an oblivious `(1/4, 1, 1/3)`-random sketching matrix under `unifFin3`. -/
private lemma isObliviousSketch_sketchFin3 :
    IsObliviousSketch unifFin3 sketchFin3 (1 / 4) 1 (1 / 3) := by
  have : IsProbabilityMeasure unifFin3 := isProbabilityMeasure_unifFin3
  refine isObliviousSketch_iff.mpr ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro B
  set E : Set (Fin 3) :=
    {ω | ‖Bᵀ * sketchFin3 ω * (sketchFin3 ω)ᵀ * B - Bᵀ * B‖ ≤
      (1 / 4 : ℝ) * (‖B‖ ^ 2 + frobNormSq B / 1)}
  have h0_mem : (0 : Fin 3) ∈ E := by
    change ‖Bᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ) * (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * B - Bᵀ * B‖ ≤ _
    simp only [Matrix.transpose_one, Matrix.mul_one, sub_self, norm_zero]
    have hf : 0 ≤ frobNormSq B := frobNormSq_nonneg B
    positivity
  let r0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun j ↦ B 0 j)
  let r1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun j ↦ B 1 j)
  have hr0_sq : ‖r0‖ ^ 2 = B 0 0 ^ 2 + B 0 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [r0, Real.norm_eq_abs, sq_abs]
  have hr1_sq : ‖r1‖ ^ 2 = B 1 0 ^ 2 + B 1 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [r1, Real.norm_eq_abs, sq_abs]
  have hfrob_split : frobNormSq B = ‖r0‖ ^ 2 + ‖r1‖ ^ 2 := by
    rw [frobNormSq_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, hr0_sq, hr1_sq]
  have hfrob_le : frobNormSq B ≤ 2 * ‖B‖ ^ 2 := by
    simpa using frobNormSq_le_card_mul_opNorm_sq B
  have h1_bound :
      ‖Bᵀ * sketchFin3 1 * (sketchFin3 1)ᵀ * B - Bᵀ * B‖ ≤ (2 / 3 : ℝ) * ‖r0‖ ^ 2 := by
    have hM : ∀ i j : Fin 2,
        (Bᵀ * sketchFin3 1 * (sketchFin3 1)ᵀ * B - Bᵀ * B) i j =
          (-(2 / 3 : ℝ)) * r0.ofLp i * r0.ofLp j := by
      intro i j
      simp only [sketchFin3, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.diagonal_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, r0]
      have hsq1 : √(1 / 3 : ℝ) ^ 2 = 1 / 3 := Real.sq_sqrt (by norm_num)
      fin_cases i <;> fin_cases j <;>
        (simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, ↓reduceIte, one_ne_zero, zero_ne_one,
          mul_zero, add_zero, zero_add, mul_one];
         ring_nf; rw [hsq1]; ring)
    have hle := opNorm_rankOneSymm_le (-(2 / 3 : ℝ)) r0 _ hM
    simpa [abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3)] using hle
  have h2_bound :
      ‖Bᵀ * sketchFin3 2 * (sketchFin3 2)ᵀ * B - Bᵀ * B‖ ≤ (2 / 3 : ℝ) * ‖r1‖ ^ 2 := by
    have hM : ∀ i j : Fin 2,
        (Bᵀ * sketchFin3 2 * (sketchFin3 2)ᵀ * B - Bᵀ * B) i j =
          (2 / 3 : ℝ) * r1.ofLp i * r1.ofLp j := by
      intro i j
      simp only [sketchFin3, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.diagonal_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, r1]
      have hsq2 : √(5 / 3 : ℝ) ^ 2 = 5 / 3 := Real.sq_sqrt (by norm_num)
      fin_cases i <;> fin_cases j <;>
        (simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, ↓reduceIte, one_ne_zero, zero_ne_one,
          mul_zero, add_zero, zero_add, mul_one];
         ring_nf; rw [hsq2]; ring)
    have hle := opNorm_rankOneSymm_le (2 / 3 : ℝ) r1 _ hM
    simpa [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3)] using hle
  by_cases hcase : ‖r0‖ ^ 2 ≤ ‖r1‖ ^ 2
  · have h1_mem : (1 : Fin 3) ∈ E := by
      change ‖Bᵀ * sketchFin3 1 * (sketchFin3 1)ᵀ * B - Bᵀ * B‖ ≤ _
      linarith [frobNormSq_nonneg B]
    have hsub : ({(0 : Fin 3), 1} : Set (Fin 3)) ⊆ E := by
      intro ω hω
      rcases hω with rfl | rfl
      · exact h0_mem
      · exact h1_mem
    calc (1 : ℝ) - 1 / 3 = 2 / 3 := by norm_num
      _ = unifFin3.real ({(0 : Fin 3), 1} : Set (Fin 3)) :=
          (unifFin3_real_pair (by decide)).symm
      _ ≤ unifFin3.real E := measureReal_mono hsub
  · have h2_mem : (2 : Fin 3) ∈ E := by
      change ‖Bᵀ * sketchFin3 2 * (sketchFin3 2)ᵀ * B - Bᵀ * B‖ ≤ _
      linarith [frobNormSq_nonneg B]
    have hsub : ({(0 : Fin 3), 2} : Set (Fin 3)) ⊆ E := by
      intro ω hω
      rcases hω with rfl | rfl
      · exact h0_mem
      · exact h2_mem
    calc (1 : ℝ) - 1 / 3 = 2 / 3 := by norm_num
      _ = unifFin3.real ({(0 : Fin 3), 2} : Set (Fin 3)) :=
          (unifFin3_real_pair (by decide)).symm
      _ ≤ unifFin3.real E := measureReal_mono hsub

/-! ### Part 1: Errata Counterexamples -/

/-- **Counterexample to Eq. `eq:sta` (`Sec2_Problem_Setting.tex:146-150`)**:
with `A = I_2`, `S = √3 • I_2`, `γ = 1`, and `k = 1`, all hypotheses of Eq. `eq:sta`
(including `A.PosDef`, `0 < γ ≤ 1`, `1 ≤ k`, and the matrix-product event `eq:mat_pd` for `A^{1/2}`)
hold, while `‖Sᵀ A S‖_2 = 3 > 5 / 2 = (γ + 1) ‖A‖_2 + γ tr(A) / (4 k)`. -/
theorem counterexample_eq_sta :
    ∃ (A S : Matrix (Fin 2) (Fin 2) ℝ) (γ k : ℝ),
      A.PosDef ∧ 0 < γ ∧ γ ≤ 1 ∧ 1 ≤ k ∧
      ‖(CFC.sqrt A)ᵀ * S * Sᵀ * CFC.sqrt A - (CFC.sqrt A)ᵀ * CFC.sqrt A‖ ≤
        γ * (‖CFC.sqrt A‖ ^ 2 + frobNormSq (CFC.sqrt A) / k) ∧
      ¬ (‖Sᵀ * A * S‖ ≤ (γ + 1) * ‖A‖ + γ * A.trace / (4 * k)) := by
  have hnorm1 : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = 1 := by simp
  refine ⟨(1 : Matrix (Fin 2) (Fin 2) ℝ), Real.sqrt 3 • (1 : Matrix (Fin 2) (Fin 2) ℝ),
    1, 1, Matrix.PosDef.one, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · have hsqrt : CFC.sqrt (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := CFC.sqrt_one
    rw [hsqrt]
    have hmul : (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *
        (Real.sqrt 3 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
        (Real.sqrt 3 • (1 : Matrix (Fin 2) (Fin 2) ℝ))ᵀ *
        (1 : Matrix (Fin 2) (Fin 2) ℝ) -
        (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ) =
        (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      simp only [Matrix.transpose_one, Matrix.mul_one, Matrix.transpose_smul,
        Matrix.mul_smul, smul_smul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> norm_num
    rw [hmul, norm_smul, Real.norm_of_nonneg (by norm_num), hnorm1, frobNormSq_one,
      Fintype.card_fin]
    norm_num
  · have hmul : (Real.sqrt 3 • (1 : Matrix (Fin 2) (Fin 2) ℝ))ᵀ *
        (1 : Matrix (Fin 2) (Fin 2) ℝ) *
        (Real.sqrt 3 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
        (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      simp only [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, smul_smul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    rw [hmul, norm_smul, Real.norm_of_nonneg (by norm_num), hnorm1, Matrix.trace_one,
      Fintype.card_fin]
    norm_num

/-- **Counterexample to Lemma `lem:ske` (`Sec3_convegence_convex_quad.tex:79-88`)**:
on `Fin 3` with the uniform probability measure `unifFin3`, `sketchFin3` is an oblivious
`(1/4, 1, 1/3)`-random sketching matrix (so `δ = 1 / 3`, `T = 1`, `k = 1`), `A = diag(1/100, 1)`
is positive definite, and `φ(x) = (1/2) ‖x‖_A^2 + x₀` satisfies `IsConvexQuadratic φ A 1` with
`∇φ(0) = e₀`, yet the joint event of Eq. `eq:sas1` has probability `1 / 3 < 2 / 3 = 1 - δ / T`. -/
theorem counterexample_lem_ske_union_bound :
    ∃ (P : Measure (Fin 3)) (S : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ)
      (A : Matrix (Fin 2) (Fin 2) ℝ) (φ : EuclideanSpace ℝ (Fin 2) → ℝ),
      IsProbabilityMeasure P ∧
      IsObliviousSketch P S (1 / 4) 1 (1 / 3) ∧
      A.PosDef ∧
      IsConvexQuadratic φ A 1 ∧
      gradient φ 0 = EuclideanSpace.single 0 1 ∧
      P.real {ω | ‖(S ω)ᵀ * A * S ω‖ ≤ 5 * ‖A‖ / 4 + A.trace / (4 * 1) ∧
          (1 / 2 : ℝ) * ‖gradient φ 0‖ ^ 2 ≤ ‖(S ω)ᵀ.toEuclideanLin (gradient φ 0)‖ ^ 2 ∧
          ‖(S ω)ᵀ.toEuclideanLin (gradient φ 0)‖ ^ 2 ≤ (3 / 2 : ℝ) * ‖gradient φ 0‖ ^ 2} <
        1 - (1 / 3 : ℝ) / 1 := by
  have : IsProbabilityMeasure unifFin3 := isProbabilityMeasure_unifFin3
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 100, 1]
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * matrixEnergyNormSq A x + x.ofLp 0
  have hA_pd : A.PosDef := by
    refine Matrix.PosDef.diagonal fun i ↦ ?_
    fin_cases i <;> norm_num
  have hphi_formula (x : EuclideanSpace ℝ (Fin 2)) :
      φ x = (1 / 200 : ℝ) * x.ofLp 0 ^ 2 + (1 / 2 : ℝ) * x.ofLp 1 ^ 2 + x.ofLp 0 := by
    simp only [φ, A, matrixEnergyNormSq_def, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      Matrix.toLpLin_apply, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hgrad_fd (x : EuclideanSpace ℝ (Fin 2)) :
      HasFDerivAt φ
        (innerSL ℝ (WithLp.toLp 2 ![((1 / 100 : ℝ) * x.ofLp 0 + 1), x.ofLp 1])) x := by
    let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
    have hp0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp 0) p0 x := p0.hasFDerivAt
    have h0sq := (hasFDerivAt_proj_sq (0 : Fin 2) x).const_mul (1 / 200 : ℝ)
    have h1sq := (hasFDerivAt_proj_sq (1 : Fin 2) x).const_mul (1 / 2 : ℝ)
    have htot := ((h0sq.add h1sq).add hp0).congr_of_eventuallyEq
      (Filter.Eventually.of_forall hphi_formula)
    rw [innerSL_fin2_eq]
    convert htot using 1
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul, p0]
    ring
  have hgrad (x : EuclideanSpace ℝ (Fin 2)) :
      gradient φ x = WithLp.toLp 2 ![((1 / 100 : ℝ) * x.ofLp 0 + 1), x.ofLp 1] :=
    gradient_eq_of_hasFDerivAt_innerSL (hgrad_fd x)
  have hgrad0 : gradient φ 0 = EuclideanSpace.single 0 1 := by
    rw [hgrad]
    ext i
    fin_cases i <;> simp
  have hquad : IsConvexQuadratic φ A 1 := by
    refine isConvexQuadratic_iff.mpr ⟨by norm_num, hA_pd.posSemidef, ?_,
      fun x ↦ (hgrad_fd x).differentiableAt, ?_⟩
    · have hsub : (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A =
          Matrix.diagonal ![99 / 100, 0] := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [A]
        norm_num
      rw [hsub]
      refine Matrix.PosSemidef.diagonal fun i ↦ ?_
      fin_cases i <;> norm_num
    · intro x y
      rw [hphi_formula y, hphi_formula x, hgrad x]
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, matrixEnergyNormSq_def,
        Matrix.toLpLin_apply, A, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_two,
        WithLp.ofLp_sub, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
  refine ⟨unifFin3, sketchFin3, A, φ, isProbabilityMeasure_unifFin3,
    isObliviousSketch_sketchFin3, hA_pd, hquad, hgrad0, ?_⟩
  set E : Set (Fin 3) :=
    {ω | ‖(sketchFin3 ω)ᵀ * A * sketchFin3 ω‖ ≤ 5 * ‖A‖ / 4 + A.trace / (4 * 1) ∧
      (1 / 2 : ℝ) * ‖gradient φ 0‖ ^ 2 ≤
        ‖(sketchFin3 ω)ᵀ.toEuclideanLin (gradient φ 0)‖ ^ 2 ∧
      ‖(sketchFin3 ω)ᵀ.toEuclideanLin (gradient φ 0)‖ ^ 2 ≤
        (3 / 2 : ℝ) * ‖gradient φ 0‖ ^ 2}
  have hAnorm : ‖A‖ = 1 := by
    rw [Matrix.l2_opNorm_diagonal, Pi.norm_def]
    have hsup : Finset.univ.sup (fun i : Fin 2 ↦ ‖(![1 / 100, 1] : Fin 2 → ℝ) i‖₊) = 1 := by
      refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) ?_
      · fin_cases i
        · change ‖(1 / 100 : ℝ)‖₊ ≤ 1
          rw [← NNReal.coe_le_coe]
          norm_num
        · change ‖(1 : ℝ)‖₊ ≤ 1
          simp
      · exact (Finset.le_sup (f := fun i : Fin 2 ↦ ‖(![1 / 100, 1] : Fin 2 → ℝ) i‖₊)
          (Finset.mem_univ (1 : Fin 2))).trans_eq' (by simp)
    rw [hsup]
    norm_num
  have hAtrace : A.trace = 101 / 100 := by
    simp [A, Matrix.trace_diagonal, Fin.sum_univ_two]
    norm_num
  have h1_not_mem : (1 : Fin 3) ∉ E := by
    intro hmem
    have hlb := hmem.2.1
    rw [hgrad0] at hlb
    have hnorm1 : ‖(EuclideanSpace.single (0 : Fin 2) (1 : ℝ))‖ ^ 2 = 1 := by simp
    have hvec : (sketchFin3 1)ᵀ.toEuclideanLin (EuclideanSpace.single 0 1) =
        WithLp.toLp 2 ![Real.sqrt (1 / 3), 0] := by
      ext i
      fin_cases i <;> simp [sketchFin3, Matrix.toLpLin_apply]
    have hnorm2 : ‖(sketchFin3 1)ᵀ.toEuclideanLin (EuclideanSpace.single 0 1)‖ ^ 2 = 1 / 3 := by
      rw [hvec, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    rw [hnorm1, hnorm2] at hlb
    norm_num at hlb
  have h2_not_mem : (2 : Fin 3) ∉ E := by
    intro hmem
    have hub := hmem.1
    have hprod : (sketchFin3 2)ᵀ * A * sketchFin3 2 = Matrix.diagonal ![1 / 100, 5 / 3] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [sketchFin3, A, Matrix.mul_apply, Fin.sum_univ_two]
      ring_nf
      rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
      norm_num
    have hnorm_prod : ‖(sketchFin3 2)ᵀ * A * sketchFin3 2‖ = 5 / 3 := by
      rw [hprod, Matrix.l2_opNorm_diagonal, Pi.norm_def]
      have hsup : Finset.univ.sup (fun i : Fin 2 ↦ ‖(![1 / 100, 5 / 3] : Fin 2 → ℝ) i‖₊) =
          ‖(5 / 3 : ℝ)‖₊ := by
        refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) ?_
        · fin_cases i
          · change ‖(1 / 100 : ℝ)‖₊ ≤ ‖(5 / 3 : ℝ)‖₊
            rw [← NNReal.coe_le_coe]
            norm_num
          · change ‖(5 / 3 : ℝ)‖₊ ≤ ‖(5 / 3 : ℝ)‖₊
            exact le_rfl
        · exact (Finset.le_sup (f := fun i : Fin 2 ↦ ‖(![1 / 100, 5 / 3] : Fin 2 → ℝ) i‖₊)
            (Finset.mem_univ (1 : Fin 2))).trans_eq' (by simp)
      rw [hsup, coe_nnNorm, Real.norm_of_nonneg (by norm_num)]
    rw [hnorm_prod, hAnorm, hAtrace] at hub
    norm_num at hub
  have hsub : E ⊆ {(0 : Fin 3)} := by
    intro ω hω
    fin_cases ω
    · simp
    · exact absurd hω h1_not_mem
    · exact absurd hω h2_not_mem
  have hle : unifFin3.real E ≤ 1 / 3 := by
    calc unifFin3.real E ≤ unifFin3.real ({(0 : Fin 3)} : Set (Fin 3)) := measureReal_mono hsub
      _ = 1 / 3 := unifFin3_real_singleton 0
  linarith

/-- **Counterexample to literal Eq. `eq:tg` (`Sec4_Hessian_Aware.tex:16, 34`)**:
with `d = 1`, `ℓ = 2`, `A = H = 1`, `L = 1`, `σ = 0`, `α = 1`, `φ(x) = f(x) = (1/2) x₀^2`,
`S = [1/√2, 1/√2]`, and `x = [1]`, the literal estimator `hessianZoGradEstLiteral` (carrying the
extra `1 / ℓ` factor) violates Lemma `lem:tg_prop`, whereas the repaired `hessianZoGradEst`
satisfies it exactly. -/
theorem counterexample_eq_tg_literal :
    ∃ (φ f : EuclideanSpace ℝ (Fin 1) → ℝ) (A H : Matrix (Fin 1) (Fin 1) ℝ)
      (S : Matrix (Fin 1) (Fin 2) ℝ) (x : EuclideanSpace ℝ (Fin 1)) (L σ α : ℝ),
      IsConvexQuadratic φ A L ∧
      IsBoundedNoise f φ σ ∧
      H.PosDef ∧
      0 < α ∧
      hessianZoGradEstLiteral f H S α x ≠
        ((CFC.sqrt H)⁻¹ * S * Sᵀ * (CFC.sqrt H)⁻¹).toEuclideanLin (gradient φ x) ∧
      hessianZoGradEst f H S α x =
        ((CFC.sqrt H)⁻¹ * S * Sᵀ * (CFC.sqrt H)⁻¹).toEuclideanLin (gradient φ x) := by
  let φ : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ (1 / 2 : ℝ) * y.ofLp 0 ^ 2
  let S : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1 / Real.sqrt 2, 1 / Real.sqrt 2]]
  let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  have hgrad_fd (y : EuclideanSpace ℝ (Fin 1)) :
      HasFDerivAt φ (innerSL ℝ y) y := by
    let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
    have hp0_app (v : EuclideanSpace ℝ (Fin 1)) : p0 v = v.ofLp 0 := rfl
    have hp0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0) p0 y := p0.hasFDerivAt
    have h0sq := (hp0.pow 2).const_mul (1 / 2 : ℝ)
    convert h0sq using 1
    ext v
    simp only [innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct, Fin.sum_univ_one, smul_apply, smul_eq_mul, nsmul_eq_mul, hp0_app, Nat.reduceSub,
      pow_one]
    ring
  have hgrad (y : EuclideanSpace ℝ (Fin 1)) : gradient φ y = y :=
    gradient_eq_of_hasFDerivAt_innerSL (hgrad_fd y)
  have hquad : IsConvexQuadratic φ (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 := by
    refine isConvexQuadratic_iff.mpr ⟨by norm_num, Matrix.PosDef.one.posSemidef, ?_,
      fun y ↦ (hgrad_fd y).differentiableAt, ?_⟩
    · simp [Matrix.PosSemidef.zero]
    · intro y z
      rw [hgrad y]
      simp only [φ, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, matrixEnergyNormSq_one,
        EuclideanSpace.norm_sq_eq, dotProduct, Fin.sum_univ_one, WithLp.ofLp_sub, Pi.sub_apply,
        Real.norm_eq_abs, sq_abs]
      ring
  have hnoise : IsBoundedNoise φ φ 0 :=
    isBoundedNoise_iff.mpr ⟨le_rfl, fun y ↦ by simp⟩
  have hsqrt1 : CFC.sqrt (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 := CFC.sqrt_one
  have hinv1 : (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = 1 := by simp
  have hrep : hessianZoGradEst φ (1 : Matrix (Fin 1) (Fin 1) ℝ) S 1 x =
      ((CFC.sqrt (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ * S * Sᵀ *
        (CFC.sqrt (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹).toEuclideanLin (gradient φ x) := by
    rw [hessianZoGradEst_def, hsqrt1, hinv1, hgrad x]
    have hsq2 : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ext i
    fin_cases i
    simp only [Fin.sum_univ_two, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.toLpLin_apply, Matrix.one_mulVec, colVec_apply, Matrix.one_mul,
      Matrix.mul_one, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, φ, S, x,
      WithLp.ofLp_sub, Pi.sub_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.sum_univ_one]
    nlinarith [hsq2]
  have hlit_ne : hessianZoGradEstLiteral φ (1 : Matrix (Fin 1) (Fin 1) ℝ) S 1 x ≠
      ((CFC.sqrt (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ * S * Sᵀ *
        (CFC.sqrt (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹).toEuclideanLin (gradient φ x) := by
    rw [hessianZoGradEstLiteral_def, hrep]
    have hrhs0 : (((CFC.sqrt (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ * S * Sᵀ *
        (CFC.sqrt (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹).toEuclideanLin (gradient φ x)).ofLp 0 = 1 := by
      rw [hsqrt1, hinv1, hgrad x]
      have hsq2 : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2 := by
        rw [← sq, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      simp only [Matrix.one_mul, Matrix.mul_one, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_one, Fin.sum_univ_two, S, x,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [hsq2]
    intro heq
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) heq
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hrhs0, mul_one] at h0
    norm_num at h0
  exact ⟨φ, φ, 1, 1, S, x, 1, 0, 1, hquad, hnoise, Matrix.PosDef.one, by norm_num, hlit_ne, hrep⟩

/-- **Counterexample to the Gaussian column-norm tail bound in Theorem `thm:trace`
(`Sec6_Trace_Estimation.tex:42`, `appendix.tex:511`)**:
for `d = 1`, `ℓ = 1`, `δ = exp (-10)`, and standard Gaussian `S(z) = [z]` under
`gaussianReal 0 1`, the claimed high-probability event
`∑ i, ‖s_i‖ ^ 3 ≤ (2 d + log (ℓ / δ)) ^ (3 / 2) * ℓ ^ (-1 / 2)` has probability strictly less
than `1 - δ`. -/
theorem counterexample_thm_trace_gaussian_col_norm :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      let S : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun z ↦ Matrix.of ![![z]]
      (gaussianReal 0 1).real
        {z : ℝ | ∑ i : Fin 1, ‖colVec (S z) i‖ ^ 3 ≤
          (2 * (1 : ℝ) + Real.log ((1 : ℝ) / δ)) ^ (3 / 2 : ℝ) *
            (1 : ℝ) ^ (-(1 / 2 : ℝ))} < 1 - δ := by
  refine ⟨Real.exp (-10), Real.exp_pos _, Real.exp_lt_one_iff.mpr (by norm_num), ?_⟩
  dsimp only
  set S : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun z ↦ Matrix.of ![![z]]
  set E : Set ℝ :=
    {z : ℝ | ∑ i : Fin 1, ‖colVec (S z) i‖ ^ 3 ≤
      (2 * (1 : ℝ) + Real.log ((1 : ℝ) / Real.exp (-10))) ^ (3 / 2 : ℝ) *
        (1 : ℝ) ^ (-(1 / 2 : ℝ))}
  set I : Set ℝ := Set.Icc (3.5 : ℝ) 4
  have hlog : Real.log ((1 : ℝ) / Real.exp (-10)) = 10 := by
    rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
  have hrhs_sq :
      ((2 * (1 : ℝ) + Real.log ((1 : ℝ) / Real.exp (-10))) ^ (3 / 2 : ℝ) *
        (1 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = 1728 := by
    rw [hlog, Real.one_rpow, mul_one]
    have h12 : (2 * (1 : ℝ) + 10 : ℝ) = 12 := by norm_num
    rw [h12, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 12)]
    norm_num
  have hE_sub : E ⊆ Iᶜ := by
    intro z hz hzI
    have hz_ge : (3.5 : ℝ) ≤ z := hzI.1
    have hcol : ‖colVec (S z) 0‖ = |z| := by
      have hsq : ‖colVec (S z) 0‖ ^ 2 = |z| ^ 2 := by
        rw [norm_colVec_sq, Fin.sum_univ_one]
        simp [S, sq_abs]
      have h1 : 0 ≤ ‖colVec (S z) 0‖ := norm_nonneg _
      have h2 : 0 ≤ |z| := abs_nonneg _
      nlinarith
    have hsum : ∑ i : Fin 1, ‖colVec (S z) i‖ ^ 3 = z ^ 3 := by
      rw [Fin.sum_univ_one, hcol, abs_of_nonneg (by linarith)]
    have hz_mem : z ^ 3 ≤
        (2 * (1 : ℝ) + Real.log ((1 : ℝ) / Real.exp (-10))) ^ (3 / 2 : ℝ) *
          (1 : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [← hsum]
      exact hz
    have hsq_le : (z ^ 3) ^ 2 ≤ 1728 := by
      rw [← hrhs_sq]
      exact pow_le_pow_left₀ (by positivity) hz_mem 2
    have hsq_gt : (1728 : ℝ) < (z ^ 3) ^ 2 := by
      have hz3 : (3.5 : ℝ) ^ 3 ≤ z ^ 3 := pow_le_pow_left₀ (by norm_num) hz_ge 3
      have hz6 : ((3.5 : ℝ) ^ 3) ^ 2 ≤ (z ^ 3) ^ 2 := pow_le_pow_left₀ (by norm_num) hz3 2
      linarith [show (1728 : ℝ) < ((3.5 : ℝ) ^ 3) ^ 2 by norm_num]
    linarith
  have hI_meas : MeasurableSet I := measurableSet_Icc
  have hP_compl : (gaussianReal 0 1).real Iᶜ = 1 - (gaussianReal 0 1).real I :=
    probReal_compl_eq_one_sub hI_meas
  have hP_I_gt : Real.exp (-10) < (gaussianReal 0 1).real I := by
    have hreal : (gaussianReal 0 1).real I = ∫ x in I, gaussianPDFReal 0 1 x := by
      rw [Measure.real, gaussianReal_apply_eq_integral 0 (by norm_num : (1 : NNReal) ≠ 0) I,
        ENNReal.toReal_ofReal (setIntegral_nonneg hI_meas fun x _ ↦ gaussianPDFReal_nonneg 0 1 x)]
    rw [hreal]
    let c : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-8)
    have hpt : ∀ x ∈ I, c ≤ gaussianPDFReal 0 1 x := by
      intro x hx
      rw [gaussianPDFReal_def]
      simp only [NNReal.coe_one, mul_one, sub_zero]
      have hxsq : x ^ 2 ≤ 16 := by nlinarith [hx.1, hx.2]
      have hexp : Real.exp (-8) ≤ Real.exp (-(x ^ 2) / 2) :=
        Real.exp_le_exp.mpr (by linarith)
      exact mul_le_mul_of_nonneg_left hexp (by positivity)
    have hint_c : IntegrableOn (fun _ : ℝ ↦ c) I volume :=
      integrableOn_const (by simp [I])
    have hint_pdf : IntegrableOn (gaussianPDFReal 0 1) I volume :=
      (integrable_gaussianPDFReal 0 1).integrableOn
    have hmono : ∫ _ in I, c ≤ ∫ x in I, gaussianPDFReal 0 1 x :=
      setIntegral_mono_on hint_c hint_pdf hI_meas hpt
    have hconst : ∫ _ in I, c = (1 / 2 : ℝ) * c := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc]
      norm_num
    have hexp2 : (6 : ℝ) < Real.exp 2 := by
      have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 4
      simp [Finset.sum_range_succ, Nat.factorial] at hsum
      linarith
    have hsqrt_lt : 2 * Real.sqrt (2 * Real.pi) < 6 := by
      have hpi : Real.pi < 4 := Real.pi_lt_four
      have hsq : (2 * Real.sqrt (2 * Real.pi)) ^ 2 < 6 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        linarith
      nlinarith [Real.sqrt_nonneg (2 * Real.pi)]
    have hc_gt : Real.exp (-10) < (1 / 2 : ℝ) * c := by
      have hpos : 0 < 2 * Real.sqrt (2 * Real.pi) := by positivity
      have hprod : Real.exp (-10) * (2 * Real.sqrt (2 * Real.pi)) < Real.exp (-8) := by
        have hrel : Real.exp (-8) = Real.exp (-10) * Real.exp 2 := by
          rw [← Real.exp_add]; norm_num
        rw [hrel]
        exact mul_lt_mul_of_pos_left (lt_trans hsqrt_lt hexp2) (Real.exp_pos _)
      have hdiv : Real.exp (-10) < Real.exp (-8) / (2 * Real.sqrt (2 * Real.pi)) :=
        (lt_div_iff₀ hpos).mpr hprod
      have heq : (1 / 2 : ℝ) * c = Real.exp (-8) / (2 * Real.sqrt (2 * Real.pi)) := by
        simp only [c]; ring
      linarith
    linarith
  have hle : (gaussianReal 0 1).real E ≤ (gaussianReal 0 1).real Iᶜ := measureReal_mono hE_sub
  linarith

/-! ### Part 2: Non-Degenerate Joint Non-Vacuity Witnesses -/

/-- **Joint non-vacuity witness for Theorems `thm:main` and `thm:main1`**:
constructs a non-isotropic `d = 2` strongly convex quadratic `φ(x) = x₀^2 + (1/2) x₁^2` with
`A = diag(2, 1)`, distinct preconditioner `H = I_2` (`ρ = 1`, `A - H ≽ 0`), bounded nonzero noise
`f(x) = φ(x) + (1/10) sin(x₀)` (`σ = 1/10`), initial point `x₀ = (1, 1)` with `φ(x*) < φ(x₀)`,
and the non-identity oblivious `(1/4, 1, 1/3)`-random sketching matrix `sketchFin3` on `Fin 3`. -/
theorem witness_quadratic_and_hessian_aware :
    ∃ (P : Measure (Fin 3)) (S : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ)
      (A H : Matrix (Fin 2) (Fin 2) ℝ) (φ f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (xStar x₀ : EuclideanSpace ℝ (Fin 2)) (μ L ρ σ : ℝ),
      IsProbabilityMeasure P ∧
      IsObliviousSketch P S (1 / 4) 1 (1 / 3) ∧
      S 1 ≠ 1 ∧
      0 < μ ∧ μ ≤ L ∧ 0 < ρ ∧ 0 < σ ∧
      A.PosDef ∧ H.PosDef ∧ A ≠ H ∧
      (A - ρ • H).PosSemidef ∧
      IsConvexQuadratic φ A L ∧
      StrongConvexOn Set.univ μ φ ∧
      IsBoundedNoise f φ σ ∧
      IsMinOn φ Set.univ xStar ∧
      φ xStar < φ x₀ := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
  let H : Matrix (Fin 2) (Fin 2) ℝ := 1
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * matrixEnergyNormSq A x
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ φ x + (1 / 10 : ℝ) * Real.sin (x.ofLp 0)
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hS1_ne : sketchFin3 1 ≠ (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    intro h
    have h00 := congr_fun (congr_fun h 0) 0
    simp only [sketchFin3, Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Matrix.one_apply_eq]
      at h00
    have hsq := congr_arg (fun t : ℝ ↦ t ^ 2) h00
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 3)] at hsq
    norm_num at hsq
  have hA_pd : A.PosDef := by
    refine Matrix.PosDef.diagonal fun i ↦ ?_
    fin_cases i <;> norm_num
  have hA_ne_H : A ≠ H := by
    intro h
    have h00 := congr_fun (congr_fun h 0) 0
    simp [A, H] at h00
  have hsub_psd : (A - (1 : ℝ) • H).PosSemidef := by
    have heq : A - (1 : ℝ) • H = Matrix.diagonal ![1, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A, H]
      norm_num
    rw [heq]
    refine Matrix.PosSemidef.diagonal fun i ↦ ?_
    fin_cases i <;> norm_num
  have hphi_formula (x : EuclideanSpace ℝ (Fin 2)) :
      φ x = x.ofLp 0 ^ 2 + (1 / 2 : ℝ) * x.ofLp 1 ^ 2 := by
    simp only [φ, A, matrixEnergyNormSq_def, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      Matrix.toLpLin_apply, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hgrad_fd (x : EuclideanSpace ℝ (Fin 2)) :
      HasFDerivAt φ (innerSL ℝ (WithLp.toLp 2 ![2 * x.ofLp 0, x.ofLp 1])) x := by
    have h0sq := hasFDerivAt_proj_sq (0 : Fin 2) x
    have h1sq := (hasFDerivAt_proj_sq (1 : Fin 2) x).const_mul (1 / 2 : ℝ)
    have htot := (h0sq.add h1sq).congr_of_eventuallyEq
      (Filter.Eventually.of_forall hphi_formula)
    rw [innerSL_fin2_eq]
    convert htot using 1
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have hgrad (x : EuclideanSpace ℝ (Fin 2)) :
      gradient φ x = WithLp.toLp 2 ![2 * x.ofLp 0, x.ofLp 1] :=
    gradient_eq_of_hasFDerivAt_innerSL (hgrad_fd x)
  have hquad : IsConvexQuadratic φ A 2 := by
    refine isConvexQuadratic_iff.mpr ⟨by norm_num, hA_pd.posSemidef, ?_,
      fun x ↦ (hgrad_fd x).differentiableAt, ?_⟩
    · have heq : (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A = Matrix.diagonal ![0, 1] := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [A]
        norm_num
      rw [heq]
      refine Matrix.PosSemidef.diagonal fun i ↦ ?_
      fin_cases i <;> norm_num
    · intro x y
      rw [hphi_formula y, hphi_formula x, hgrad x]
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, matrixEnergyNormSq_def,
        Matrix.toLpLin_apply, A, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_two,
        WithLp.ofLp_sub, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
  have hsc : StrongConvexOn Set.univ 1 φ := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    dsimp only
    rw [hphi_formula, hphi_formula, hphi_formula, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sub, Pi.add_apply, Pi.smul_apply,
      Pi.sub_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs]
    have h0 : a * x.ofLp 0 ^ 2 + b * y.ofLp 0 ^ 2 - (a * x.ofLp 0 + b * y.ofLp 0) ^ 2 =
        a * b * (x.ofLp 0 - y.ofLp 0) ^ 2 := by
      rw [show b = 1 - a by linarith]; ring
    have h1 : a * x.ofLp 1 ^ 2 + b * y.ofLp 1 ^ 2 - (a * x.ofLp 1 + b * y.ofLp 1) ^ 2 =
        a * b * (x.ofLp 1 - y.ofLp 1) ^ 2 := by
      rw [show b = 1 - a by linarith]; ring
    have hab_nonneg : 0 ≤ a * b := mul_nonneg ha hb
    nlinarith [sq_nonneg (x.ofLp 0 - y.ofLp 0), sq_nonneg (x.ofLp 1 - y.ofLp 1)]
  have hnoise : IsBoundedNoise f φ (1 / 10) := by
    refine isBoundedNoise_iff.mpr ⟨by norm_num, fun x ↦ ?_⟩
    have hsub : f x - φ x = (1 / 10 : ℝ) * Real.sin (x.ofLp 0) := by simp [f]
    rw [hsub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10)]
    nlinarith [Real.abs_sin_le_one (x.ofLp 0)]
  have hmin : IsMinOn φ Set.univ 0 := by
    intro x _
    change φ 0 ≤ φ x
    rw [hphi_formula 0, hphi_formula x]
    simp only [WithLp.ofLp_zero, Pi.zero_apply]
    norm_num
    positivity
  have hlt : φ 0 < φ x₀ := by
    rw [hphi_formula 0, hphi_formula x₀]
    simp [x₀]
    norm_num
  exact ⟨unifFin3, sketchFin3, A, H, φ, f, 0, x₀, 1, 2, 1, 1 / 10,
    isProbabilityMeasure_unifFin3, isObliviousSketch_sketchFin3, hS1_ne,
    by norm_num, by norm_num, by norm_num, by norm_num,
    hA_pd, Matrix.PosDef.one, hA_ne_H, hsub_psd, hquad, hsc, hnoise, hmin, hlt⟩

/-- **Non-quadratic `C^2` strongly convex, smooth, and Hessian-Lipschitz witness on `ℝ^2`**:
for `φ(x) = x₀^2 + x₁^2 + (1 / 4) cos(x₀)`, we have `ContDiff ℝ 2 φ`,
`StrongConvexOn Set.univ (7 / 4) φ`, `Optimization.HasQuadSmooth (9 / 4) φ (gradient φ)`,
`HasHessianLipschitz φ (1 / 4)`, global minimizer `IsMinOn φ Set.univ 0`, strict suboptimality
`φ 0 < φ (π, 0)`, and non-constant Hessian (`∇^2 φ(0) ≠ ∇^2 φ(π, 0)`). -/
theorem witness_smooth_strongly_convex_hessian_lipschitz :
    ∃ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (xStar x₀ : EuclideanSpace ℝ (Fin 2))
      (μ L Lhat : ℝ),
      0 < μ ∧ μ ≤ L ∧ 0 < Lhat ∧
      ContDiff ℝ 2 φ ∧
      StrongConvexOn Set.univ μ φ ∧
      Optimization.HasQuadSmooth L φ (gradient φ) ∧
      HasHessianLipschitz φ Lhat ∧
      IsMinOn φ Set.univ xStar ∧
      φ xStar < φ x₀ ∧
      Optimization.hessianMatrix φ xStar ≠ Optimization.hessianMatrix φ x₀ := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have hp0_app (v : EuclideanSpace ℝ (Fin 2)) : p0 v = v.ofLp 0 := rfl
  have hp1_app (v : EuclideanSpace ℝ (Fin 2)) : p1 v = v.ofLp 1 := rfl
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x ↦ x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 + (1 / 4 : ℝ) * Real.cos (x.ofLp 0)
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.pi, 0]
  have hC2 : ContDiff ℝ 2 φ := by
    have h0 : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0) := p0.contDiff
    have h1 : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 1) := p1.contDiff
    exact ((h0.pow 2).add (h1.pow 2)).add (contDiff_const.mul (Real.contDiff_cos.comp h0))
  have hgrad_fd (x : EuclideanSpace ℝ (Fin 2)) :
      HasFDerivAt φ
        (innerSL ℝ
          (WithLp.toLp 2 ![2 * x.ofLp 0 - (1 / 4 : ℝ) * Real.sin (x.ofLp 0), 2 * x.ofLp 1])) x := by
    have hp0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp 0) p0 x := p0.hasFDerivAt
    have h0sq := hasFDerivAt_proj_sq (0 : Fin 2) x
    have h1sq := hasFDerivAt_proj_sq (1 : Fin 2) x
    have hcos := ((Real.hasDerivAt_cos (x.ofLp 0)).comp_hasFDerivAt x hp0).const_mul (1 / 4 : ℝ)
    have htot := ((h0sq.add h1sq).add hcos).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ (rfl : φ y = _))
    rw [innerSL_fin2_eq]
    convert htot using 1
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul, p0]
    ring
  have hgrad (x : EuclideanSpace ℝ (Fin 2)) :
      gradient φ x =
        WithLp.toLp 2 ![2 * x.ofLp 0 - (1 / 4 : ℝ) * Real.sin (x.ofLp 0), 2 * x.ofLp 1] :=
    gradient_eq_of_hasFDerivAt_innerSL (hgrad_fd x)
  have hsc : StrongConvexOn Set.univ (7 / 4) φ := by
    let g0 : ℝ → ℝ := fun t ↦ (1 / 8 : ℝ) * t ^ 2 + (1 / 4 : ℝ) * Real.cos t
    have hg0_d1 (t : ℝ) : HasDerivAt g0 ((1 / 4 : ℝ) * t - (1 / 4 : ℝ) * Real.sin t) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (1 / 8 : ℝ) * s ^ 2) ((1 / 4 : ℝ) * t) t := by
        convert (hasDerivAt_pow 2 t).const_mul (1 / 8 : ℝ) using 1; ring
      have h2 : HasDerivAt (fun s : ℝ ↦ (1 / 4 : ℝ) * Real.cos s)
          (-((1 / 4 : ℝ) * Real.sin t)) t := by
        convert (Real.hasDerivAt_cos t).const_mul (1 / 4 : ℝ) using 1; ring
      convert h1.add h2 using 1
    have hg0_deriv : deriv g0 = fun t ↦ (1 / 4 : ℝ) * t - (1 / 4 : ℝ) * Real.sin t := by
      funext t; exact (hg0_d1 t).deriv
    have hg0_d2 (t : ℝ) : HasDerivAt (deriv g0) ((1 / 4 : ℝ) - (1 / 4 : ℝ) * Real.cos t) t := by
      rw [hg0_deriv]
      have h1 : HasDerivAt (fun s : ℝ ↦ (1 / 4 : ℝ) * s) (1 / 4 : ℝ) t := by
        simpa using (hasDerivAt_id t).const_mul (1 / 4 : ℝ)
      have h2 : HasDerivAt (fun s : ℝ ↦ (1 / 4 : ℝ) * Real.sin s)
          ((1 / 4 : ℝ) * Real.cos t) t :=
        (Real.hasDerivAt_sin t).const_mul (1 / 4 : ℝ)
      exact h1.sub h2
    have hg0_conv : ConvexOn ℝ Set.univ g0 := by
      refine convexOn_of_deriv2_nonneg convex_univ
        (Differentiable.continuous fun t ↦ (hg0_d1 t).differentiableAt).continuousOn
        (fun t _ ↦ (hg0_d1 t).differentiableAt.differentiableWithinAt)
        (fun t _ ↦ (hg0_d2 t).differentiableAt.differentiableWithinAt) fun t _ ↦ ?_
      rw [Function.iterate_succ_apply', Function.iterate_one, (hg0_d2 t).deriv]
      linarith [Real.cos_le_one t]
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    dsimp only
    have hg0_ineq := hg0_conv.2 (Set.mem_univ (x.ofLp 0)) (Set.mem_univ (y.ofLp 0)) ha hb hab
    simp only [smul_eq_mul, g0] at hg0_ineq
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [φ, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sub, Pi.add_apply, Pi.smul_apply,
      Pi.sub_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs]
    have h0 : a * x.ofLp 0 ^ 2 + b * y.ofLp 0 ^ 2 - (a * x.ofLp 0 + b * y.ofLp 0) ^ 2 =
        a * b * (x.ofLp 0 - y.ofLp 0) ^ 2 := by
      rw [show b = 1 - a by linarith]; ring
    have h1 : a * x.ofLp 1 ^ 2 + b * y.ofLp 1 ^ 2 - (a * x.ofLp 1 + b * y.ofLp 1) ^ 2 =
        a * b * (x.ofLp 1 - y.ofLp 1) ^ 2 := by
      rw [show b = 1 - a by linarith]; ring
    have hab_nonneg : 0 ≤ a * b := mul_nonneg ha hb
    nlinarith [sq_nonneg (x.ofLp 1 - y.ofLp 1)]
  have hsmooth : Optimization.HasQuadSmooth (9 / 4) φ (gradient φ) := by
    refine Optimization.HasQuadSmooth.of_hasLipschitzGrad (by norm_num) ?_
    refine TauCeti.hasLipschitzGrad_iff.mpr ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
    · rw [hgrad x]
      exact hgrad_fd x
    · have h0 : |2 * x.ofLp 0 - (1 / 4 : ℝ) * Real.sin (x.ofLp 0) -
          (2 * y.ofLp 0 - (1 / 4 : ℝ) * Real.sin (y.ofLp 0))| ≤
          (9 / 4 : ℝ) * |x.ofLp 0 - y.ofLp 0| := by
        have hsin : |Real.sin (x.ofLp 0) - Real.sin (y.ofLp 0)| ≤ |x.ofLp 0 - y.ofLp 0| :=
          Real.abs_sin_sub_sin_le _ _
        have hrewrite :
            2 * x.ofLp 0 - (1 / 4 : ℝ) * Real.sin (x.ofLp 0) -
              (2 * y.ofLp 0 - (1 / 4 : ℝ) * Real.sin (y.ofLp 0)) =
            2 * (x.ofLp 0 - y.ofLp 0) - (1 / 4 : ℝ) * (Real.sin (x.ofLp 0) - Real.sin (y.ofLp 0)) :=
          by ring
        rw [hrewrite]
        calc |2 * (x.ofLp 0 - y.ofLp 0) -
                (1 / 4 : ℝ) * (Real.sin (x.ofLp 0) - Real.sin (y.ofLp 0))|
            ≤ |2 * (x.ofLp 0 - y.ofLp 0)| +
                |(1 / 4 : ℝ) * (Real.sin (x.ofLp 0) - Real.sin (y.ofLp 0))| :=
              abs_sub _ _
          _ = 2 * |x.ofLp 0 - y.ofLp 0| +
                (1 / 4 : ℝ) * |Real.sin (x.ofLp 0) - Real.sin (y.ofLp 0)| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
                abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
          _ ≤ (9 / 4 : ℝ) * |x.ofLp 0 - y.ofLp 0| := by linarith
      have hsq : ‖gradient φ x - gradient φ y‖ ^ 2 ≤ ((9 / 4 : ℝ) * ‖x - y‖) ^ 2 := by
        rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
          Fin.sum_univ_two, hgrad x, hgrad y]
        simp only [WithLp.ofLp_sub, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Real.norm_eq_abs, sq_abs]
        have h0sq : (2 * x.ofLp 0 - (1 / 4 : ℝ) * Real.sin (x.ofLp 0) -
            (2 * y.ofLp 0 - (1 / 4 : ℝ) * Real.sin (y.ofLp 0))) ^ 2 ≤
            (9 / 4 : ℝ) ^ 2 * (x.ofLp 0 - y.ofLp 0) ^ 2 := by
          have h := pow_le_pow_left₀ (abs_nonneg _) h0 2
          simpa [mul_pow, sq_abs] using h
        have h1sq : (2 * x.ofLp 1 - 2 * y.ofLp 1) ^ 2 ≤
            (9 / 4 : ℝ) ^ 2 * (x.ofLp 1 - y.ofLp 1) ^ 2 := by
          nlinarith [sq_nonneg (x.ofLp 1 - y.ofLp 1)]
        linarith
      nlinarith [norm_nonneg (gradient φ x - gradient φ y), norm_nonneg (x - y)]
  have hhess (x : EuclideanSpace ℝ (Fin 2)) :
      Optimization.hessianMatrix φ x =
        Matrix.diagonal ![2 - (1 / 4 : ℝ) * Real.cos (x.ofLp 0), 2] := by
    have hdiff_fd : DifferentiableAt ℝ (fderiv ℝ φ) x :=
      (((contDiff_succ_iff_fderiv (n := 1)).mp hC2).2.2.differentiable (by decide)) x
    let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1
    let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) 1
    let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      ((2 - (1 / 4 : ℝ) * Real.cos (x.ofLp 0)) • p0).smulRight e0 + ((2 : ℝ) • p1).smulRight e1
    have hgrad_fderiv : HasFDerivAt (gradient φ) D x := by
      have hp0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp 0) p0 x := p0.hasFDerivAt
      have hp1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp 1) p1 x := p1.hasFDerivAt
      have h0d : HasFDerivAt
          (fun y : EuclideanSpace ℝ (Fin 2) ↦ 2 * y.ofLp 0 - (1 / 4 : ℝ) * Real.sin (y.ofLp 0))
          ((2 - (1 / 4 : ℝ) * Real.cos (x.ofLp 0)) • p0) x := by
        have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 2 * y.ofLp 0)
            ((2 : ℝ) • p0) x := hp0.const_mul (2 : ℝ)
        have hsin : HasFDerivAt
            (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 4 : ℝ) * Real.sin (y.ofLp 0))
            ((1 / 4 : ℝ) • (Real.cos (x.ofLp 0) • p0)) x :=
          ((Real.hasDerivAt_sin (x.ofLp 0)).comp_hasFDerivAt x hp0).const_mul (1 / 4 : ℝ)
        convert hlin.sub hsin using 1
        ext v; simp [hp0_app]; ring
      have h1d : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 2 * y.ofLp 1)
          ((2 : ℝ) • p1) x := hp1.const_mul (2 : ℝ)
      have hsum : HasFDerivAt
          (fun y : EuclideanSpace ℝ (Fin 2) ↦
            (2 * y.ofLp 0 - (1 / 4 : ℝ) * Real.sin (y.ofLp 0)) • e0 +
            (2 * y.ofLp 1) • e1) D x :=
        (h0d.smul_const e0).add (h1d.smul_const e1)
      have heq : (fun y : EuclideanSpace ℝ (Fin 2) ↦
            (2 * y.ofLp 0 - (1 / 4 : ℝ) * Real.sin (y.ofLp 0)) • e0 +
            (2 * y.ofLp 1) • e1) = gradient φ := by
        funext y
        rw [hgrad y]
        ext i
        fin_cases i <;> simp [e0, e1]
      rwa [heq] at hsum
    ext j k
    rw [Optimization.hessianMatrix_eq_fderiv_gradient hdiff_fd j k, hgrad_fderiv.fderiv]
    fin_cases j <;> fin_cases k <;>
      simp [D, e0, e1, hp0_app, hp1_app]
  have hhess_lip : HasHessianLipschitz φ (1 / 4) := by
    refine hasHessianLipschitz_iff.mpr ⟨by norm_num, hC2, fun x y ↦ ?_⟩
    rw [hhess x, hhess y]
    have hsub : Matrix.diagonal ![2 - (1 / 4 : ℝ) * Real.cos (x.ofLp 0), 2] -
        Matrix.diagonal ![2 - (1 / 4 : ℝ) * Real.cos (y.ofLp 0), 2] =
        Matrix.diagonal ![(1 / 4 : ℝ) * (Real.cos (y.ofLp 0) - Real.cos (x.ofLp 0)), 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp
      ring
    rw [hsub, Matrix.l2_opNorm_diagonal, Pi.norm_def]
    have hsup : Finset.univ.sup (fun i : Fin 2 ↦
        ‖(![(1 / 4 : ℝ) * (Real.cos (y.ofLp 0) - Real.cos (x.ofLp 0)), 0] : Fin 2 → ℝ) i‖₊) =
        ‖(1 / 4 : ℝ) * (Real.cos (y.ofLp 0) - Real.cos (x.ofLp 0))‖₊ := by
      refine le_antisymm (Finset.sup_le fun i _ ↦ ?_)
        (Finset.le_sup (f := fun i : Fin 2 ↦
          ‖(![(1 / 4 : ℝ) * (Real.cos (y.ofLp 0) - Real.cos (x.ofLp 0)), 0] : Fin 2 → ℝ) i‖₊)
          (Finset.mem_univ (0 : Fin 2)))
      fin_cases i <;> simp
    rw [hsup, coe_nnNorm, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    have hcos : |Real.cos (y.ofLp 0) - Real.cos (x.ofLp 0)| ≤ |y.ofLp 0 - x.ofLp 0| :=
      Real.abs_cos_sub_cos_le _ _
    have hcoord : |y.ofLp 0 - x.ofLp 0| ≤ ‖x - y‖ := by
      rw [abs_sub_comm]
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) (0 : Fin 2)
    linarith
  have hmin : IsMinOn φ Set.univ 0 := by
    intro x _
    change φ 0 ≤ φ x
    have hgrad0_fd : HasFDerivAt φ (innerSL ℝ (gradient φ 0)) 0 := by
      rw [hgrad 0]
      exact hgrad_fd 0
    have h := hsc.add_inner_add_half_le_of_hasFDerivAt hgrad0_fd x
    have hg0 : gradient φ 0 = 0 := by
      rw [hgrad 0]
      ext i; fin_cases i <;> simp
    rw [hg0, inner_zero_left, add_zero] at h
    have hnn : 0 ≤ (7 / 4 : ℝ) / 2 * ‖x - 0‖ ^ 2 := by positivity
    linarith
  have hlt : φ 0 < φ x₀ := by
    simp only [φ, x₀, WithLp.ofLp_zero, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.cos_zero, Real.cos_pi]
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    nlinarith
  have hne_hess : Optimization.hessianMatrix φ 0 ≠ Optimization.hessianMatrix φ x₀ := by
    rw [hhess 0, hhess x₀]
    intro h
    have h00 := congr_fun (congr_fun h 0) 0
    simp [x₀, Real.cos_zero, Real.cos_pi] at h00
    norm_num at h00
  exact ⟨φ, 0, x₀, 7 / 4, 9 / 4, 1 / 4, by norm_num, by norm_num, by norm_num,
    hC2, hsc, hsmooth, hhess_lip, hmin, hlt, hne_hess⟩

end

end Papers.arxiv_2510_10945
