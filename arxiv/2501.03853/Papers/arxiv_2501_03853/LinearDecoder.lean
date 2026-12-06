module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silke Glas, Benjamin Unger, "Leveraging
   time and parameters for nonlinear model reduction methods", arXiv:2501.03853,
   https://arxiv.org/abs/2501.03853v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_03853.Setting
public import PaperLib.Analysis.Matrix.MatrixSign.EckartYoung
public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.NumericalAnalysis.ModelReduction.ShiftedPod

import Mathlib.LinearAlgebra.Matrix.Trace
import TauCeti.Analysis.InnerProductSpace.SingularValues.Planar
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Linear-Decoder Lower Bounds, Extended-State Obstruction, and Numerical Example

Formalization of the linear-decoder optimality results, extended-state lower bound and
singular-value interlacing obstruction, and two-snapshot numerical example from `arXiv:2501.03853v1`
(*Leveraging time and parameters for nonlinear model reduction methods*, Glas & Unger):

1. **Linear-decoder approximation barrier**: `linearDecoderLoss`, `snapshotTailSingularSumSq`,
   `leadingLeftSingularCols`, `snapshotTailSingularSumSq_le_linearDecoderLoss`, attainment by
   `leadingLeftSingularCols S r` with `V₀ᵀ *ᵥ x`, `IsLeast` over nonlinear/linear encoders, and
   equality with squared `ReducedOrder.discreteKolmogorovWidth`.
2. **Extended-state obstruction & singular-value interlacing**: `extDecoderStateBlock`, partial
   state-block/projection lower bounds, `isLeast_linearDecoderLoss_ext` +
   `nonOrthonormal_extLinearDecoder_counterexample`, interlacing `σ_{j+(1+p)}(Z) ≤ σ_j(S) ≤ σ_j(Z)`,
   and tail monotonicity `snapshotTailSingularSumSq S r ≤ snapshotTailSingularSumSq Z r`.
3. **Two-snapshot numerical example**: `ex1S α β` and `ex1Z α β`, rank-`1` Frobenius error `9 / 10`
   for `ex1S 1 (9 / 10)`, closed-form truncated SVD of `ex1Z 1 (9 / 10)`, and tight bounds
   `0.979 < stateErr < 0.981`, `1.255 < projErr < 1.265`, and `0.9 < stateErr < projErr`.

## Main declarations

* `Papers.arxiv_2501_03853.snapshotFamily`, `Papers.arxiv_2501_03853.linearDecoderLoss`,
  `Papers.arxiv_2501_03853.snapshotTailSingularSumSq`,
  `Papers.arxiv_2501_03853.leadingLeftSingularCols`,
  `Papers.arxiv_2501_03853.snapshotTailSingularSumSq_le_linearDecoderLoss`,
  `Papers.arxiv_2501_03853.linearDecoderLoss_leadingLeftSingularCols`,
  `Papers.arxiv_2501_03853.isLeast_linearDecoderLoss`,
  `Papers.arxiv_2501_03853.isLeast_linearDecoderLoss_linearEncoder`,
  `Papers.arxiv_2501_03853.thm_linearDecoder_linear_eq_nonlinear`.
* `Papers.arxiv_2501_03853.extDecoderStateBlock`,
  `Papers.arxiv_2501_03853.isLeast_linearDecoderLoss_ext`,
  `Papers.arxiv_2501_03853.nonOrthonormal_extLinearDecoder_counterexample`,
  `Papers.arxiv_2501_03853.snapshotTailSingularSumSq_le_extDecoderStateLoss`,
  `Papers.arxiv_2501_03853.snapshotTailSingularSumSq_le_extDecoderStateProjLoss`,
  `Papers.arxiv_2501_03853.singularValues_le_extMatrix`,
  `Papers.arxiv_2501_03853.singularValues_ext_add_le`,
  `Papers.arxiv_2501_03853.ex1S`, `Papers.arxiv_2501_03853.ex1Z`,
  `Papers.arxiv_2501_03853.ex1S_best_rank1_frobenius`,
  `Papers.arxiv_2501_03853.ex1Z_truncatedSVD_one`, `Papers.arxiv_2501_03853.ex1_comparison`.

## Source correspondence

* `GlaU25.tex` (`arXiv:2501.03853v1`, Section 3):
  * Theorem 3, Eq. (5) (`GlaU25.tex:211-226`): `linearDecoderLoss`, `snapshotTailSingularSumSq`,
    `leadingLeftSingularCols`, `snapshotTailSingularSumSq_le_linearDecoderLoss`,
    `linearDecoderLoss_leadingLeftSingularCols`, `isLeast_linearDecoderLoss`,
    `isLeast_linearDecoderLoss_linearEncoder`, `thm_linearDecoder_linear_eq_nonlinear`.
  * Extended-state discussion (`GlaU25.tex:228-233`): `extDecoderStateBlock`,
    `isLeast_linearDecoderLoss_ext`, `nonOrthonormal_extLinearDecoder_counterexample`,
    `snapshotTailSingularSumSq_le_extDecoderStateLoss`,
    `snapshotTailSingularSumSq_le_extDecoderStateProjLoss`, `singularValues_le_extMatrix`,
    `singularValues_ext_add_le`.
  * Example 1 (`GlaU25.tex:235-273`): `ex1S`, `ex1Z`, `ex1S_best_rank1_frobenius`,
    `ex1Z_truncatedSVD_one`, `ex1_comparison`.

## Formalization Notes

* `GlaU25.tex:230-232` writes `ρ_ext : ℝ^{n+1} → ℝ^r` (domain typo for `ℝ^{1+n+p}`) and omits
  column orthonormality of `V_ext`; `isLeast_linearDecoderLoss_ext` takes `Fin (1 + n + p) → ℝ`
  with explicit `V_ext.IsOrthonormalCols`, and `nonOrthonormal_extLinearDecoder_counterexample`
  shows optimality fails without it. -/

public section

namespace Papers.arxiv_2501_03853

open scoped InnerProductSpace Matrix
open PaperLib

/-! ### 1. Linear-Decoder Loss, Tail Singular Sum, and Leading Left Singular Vectors -/

section LinearDecoderDefs

/-- View the `M` columns of a snapshot matrix `S : Matrix (Fin n) (Fin M) ℝ` as a snapshot family
`Fin M → EuclideanSpace ℝ (Fin n)`, matching `ReducedOrder.snapshotMatrix`. -/
def snapshotFamily {M n : ℕ} (S : Matrix (Fin n) (Fin M) ℝ) :
    Fin M → EuclideanSpace ℝ (Fin n) :=
  fun i ↦ WithLp.toLp 2 (fun k ↦ S k i)

theorem snapshotFamily_def {M n : ℕ} (S : Matrix (Fin n) (Fin M) ℝ) :
    snapshotFamily S = fun i ↦ WithLp.toLp 2 (fun k ↦ S k i) := by rfl

@[simp, grind =]
theorem snapshotFamily_apply {M n : ℕ} (S : Matrix (Fin n) (Fin M) ℝ) (i : Fin M) (k : Fin n) :
    snapshotFamily S i k = S k i := by rfl

@[simp, grind =]
theorem snapshotMatrix_snapshotFamily {M n : ℕ} (S : Matrix (Fin n) (Fin M) ℝ) :
    ReducedOrder.snapshotMatrix (snapshotFamily S) = S := by
  rw [ReducedOrder.snapshotMatrix_def]
  rfl

/-- Squared Euclidean snapshot reconstruction loss `∑ i, ‖x_i - V ρ(x_i)‖_2^2` for a linear
decoder `V : Matrix (Fin n) (Fin r) ℝ` and (possibly nonlinear) encoder `ρ : ℝ^n → ℝ^r`. -/
def linearDecoderLoss {M n r : ℕ} (S : Matrix (Fin n) (Fin M) ℝ) (V : Matrix (Fin n) (Fin r) ℝ)
    (ρ : (Fin n → ℝ) → (Fin r → ℝ)) : ℝ :=
  ∑ i : Fin M, l2NormSq ((fun k ↦ S k i) - V *ᵥ ρ (fun k ↦ S k i))

theorem linearDecoderLoss_def {M n r : ℕ} (S : Matrix (Fin n) (Fin M) ℝ)
    (V : Matrix (Fin n) (Fin r) ℝ) (ρ : (Fin n → ℝ) → (Fin r → ℝ)) :
    linearDecoderLoss S V ρ =
      ∑ i : Fin M, l2NormSq ((fun k ↦ S k i) - V *ᵥ ρ (fun k ↦ S k i)) := by rfl

/-- Nonnegativity of `linearDecoderLoss`. -/
theorem linearDecoderLoss_nonneg {M n r : ℕ} (S : Matrix (Fin n) (Fin M) ℝ)
    (V : Matrix (Fin n) (Fin r) ℝ) (ρ : (Fin n → ℝ) → (Fin r → ℝ)) :
    0 ≤ linearDecoderLoss S V ρ :=
  Finset.sum_nonneg fun _ _ ↦ l2NormSq_nonneg _

open scoped Matrix.Norms.Frobenius in
/-- Squared Frobenius norm of an `n × M` real matrix equals the sum of squared Euclidean norms of
its columns. -/
theorem frobenius_norm_sq_eq_sum_l2NormSq_cols {M n : ℕ} (A : Matrix (Fin n) (Fin M) ℝ) :
    ‖A‖ ^ 2 = ∑ i : Fin M, l2NormSq (fun k ↦ A k i) := by
  have hnn : 0 ≤ ∑ k : Fin n, ∑ i : Fin M, ‖A k i‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt hnn, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [l2NormSq_def]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Real.norm_eq_abs, Real.rpow_two, sq_abs]

open scoped Matrix.Norms.Frobenius in
/-- `linearDecoderLoss` equals the squared Frobenius norm of `S - V * R` where `R` packs the
encoded coordinates `ρ(x_i)` as columns. -/
theorem linearDecoderLoss_eq_frobenius_norm_sq {M n r : ℕ} (S : Matrix (Fin n) (Fin M) ℝ)
    (V : Matrix (Fin n) (Fin r) ℝ) (ρ : (Fin n → ℝ) → (Fin r → ℝ)) :
    linearDecoderLoss S V ρ =
      ‖S - V * Matrix.of (fun j i ↦ ρ (fun k ↦ S k i) j)‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_l2NormSq_cols, linearDecoderLoss_def]
  rfl

open scoped Matrix.Norms.Frobenius in
/-- For a linear encoder `ρ(x) = Wᵀ *ᵥ x`, `linearDecoderLoss` equals `‖S - V * (Wᵀ * S)‖_F ^ 2`.
-/
theorem linearDecoderLoss_linearEncoder_eq_frobenius_norm_sq {M n r : ℕ}
    (S : Matrix (Fin n) (Fin M) ℝ) (V W : Matrix (Fin n) (Fin r) ℝ) :
    linearDecoderLoss S V (fun x ↦ Wᵀ *ᵥ x) = ‖S - V * (Wᵀ * S)‖ ^ 2 := by
  rw [linearDecoderLoss_eq_frobenius_norm_sq]
  rfl

/-- Tail sum of squared singular values `∑_{j ≥ r} σ_j(S)^2` of the snapshot matrix `S`. -/
noncomputable def snapshotTailSingularSumSq {M n : ℕ} (S : Matrix (Fin n) (Fin M) ℝ)
    (r : ℕ) : ℝ :=
  ∑ j ∈ Finset.univ.filter
      (fun j : Fin (min (Fintype.card (Fin M)) (Fintype.card (Fin n))) ↦ r ≤ (j : ℕ)),
    ((Matrix.toEuclideanLin S).singularValues j) ^ 2

theorem snapshotTailSingularSumSq_def {M n : ℕ} (S : Matrix (Fin n) (Fin M) ℝ) (r : ℕ) :
    snapshotTailSingularSumSq S r =
      ∑ j ∈ Finset.univ.filter
          (fun j : Fin (min (Fintype.card (Fin M)) (Fintype.card (Fin n))) ↦ r ≤ (j : ℕ)),
        ((Matrix.toEuclideanLin S).singularValues j) ^ 2 := by rfl

/-- Nonnegativity of `snapshotTailSingularSumSq`. -/
theorem snapshotTailSingularSumSq_nonneg {M n : ℕ} (S : Matrix (Fin n) (Fin M) ℝ) (r : ℕ) :
    0 ≤ snapshotTailSingularSumSq S r :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Reindexed form of `snapshotTailSingularSumSq` over `Fin (min M n)`. -/
theorem snapshotTailSingularSumSq_eq_sum_fin_min {M n : ℕ} (S : Matrix (Fin n) (Fin M) ℝ)
    (r : ℕ) :
    snapshotTailSingularSumSq S r =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (min M n) ↦ r ≤ (j : ℕ)),
        ((Matrix.toEuclideanLin S).singularValues j) ^ 2 := by
  rw [snapshotTailSingularSumSq_def]
  let eqv : Fin (min (Fintype.card (Fin M)) (Fintype.card (Fin n))) ≃ Fin (min M n) :=
    finCongr (by simp)
  refine Finset.sum_bij (fun j _ ↦ eqv j) (fun j hj ↦ by simpa [eqv] using hj)
    (fun _ _ _ _ h ↦ eqv.injective h)
    (fun b hb ↦ ⟨eqv.symm b, by simpa [eqv] using hb, eqv.apply_symm_apply b⟩)
    (fun j _ ↦ by simp [eqv])

open scoped Matrix.Norms.Frobenius in
/-- Bridge between `snapshotTailSingularSumSq` and `Matrix.truncatedSVD`. -/
theorem snapshotTailSingularSumSq_eq_frobenius_norm_sub_truncatedSVD_sq {M n : ℕ}
    (S : Matrix (Fin n) (Fin M) ℝ) (r : ℕ) :
    snapshotTailSingularSumSq S r = ‖S - S.truncatedSVD r‖ ^ 2 :=
  (S.frobenius_norm_sub_truncatedSVD_sq r).symm

/-- Bridge between `snapshotTailSingularSumSq` and `ReducedOrder.discreteKolmogorovWidth`. -/
theorem snapshotTailSingularSumSq_eq_discreteKolmogorovWidth_sq {M n : ℕ}
    (S : Matrix (Fin n) (Fin M) ℝ) (r : ℕ) :
    snapshotTailSingularSumSq S r =
      ReducedOrder.discreteKolmogorovWidth (snapshotFamily S) r ^ 2 := by
  rw [ReducedOrder.discreteKolmogorovWidth_sq_eq_sum_sq_singularValues,
    snapshotMatrix_snapshotFamily, snapshotTailSingularSumSq_def]

/-- When `min M n ≤ r`, `snapshotTailSingularSumSq S r` vanishes. -/
theorem snapshotTailSingularSumSq_eq_zero_of_min_le {M n : ℕ} (S : Matrix (Fin n) (Fin M) ℝ)
    {r : ℕ} (hr : min M n ≤ r) :
    snapshotTailSingularSumSq S r = 0 := by
  rw [snapshotTailSingularSumSq_eq_sum_fin_min]
  exact Finset.sum_eq_zero fun j hj ↦
    False.elim ((Finset.mem_filter.mp hj).2.not_gt (lt_of_lt_of_le j.isLt hr))

open scoped Matrix.Norms.Frobenius in
/-- At `r = 0`, `snapshotTailSingularSumSq S 0` equals `‖S‖_F ^ 2`. -/
theorem snapshotTailSingularSumSq_zero {M n : ℕ} (S : Matrix (Fin n) (Fin M) ℝ) :
    snapshotTailSingularSumSq S 0 = ‖S‖ ^ 2 := by
  rw [snapshotTailSingularSumSq_eq_frobenius_norm_sub_truncatedSVD_sq, Matrix.truncatedSVD_zero,
    sub_zero]

/-- Matrix of the leading `r` left singular vectors of `S`, built from `S.canonicalThinSVD.U` and
padded with zero columns for column indices `k ≥ min n M`. -/
noncomputable def leadingLeftSingularCols {M n : ℕ} (S : Matrix (Fin n) (Fin M) ℝ) (r : ℕ) :
    Matrix (Fin n) (Fin r) ℝ :=
  Matrix.of fun i (k : Fin r) ↦
    if hk : (k : ℕ) < min n M then S.canonicalThinSVD.U i ⟨k, hk⟩ else 0

theorem leadingLeftSingularCols_def {M n : ℕ} (S : Matrix (Fin n) (Fin M) ℝ) (r : ℕ) :
    leadingLeftSingularCols S r =
      Matrix.of fun i (k : Fin r) ↦
        if hk : (k : ℕ) < min n M then S.canonicalThinSVD.U i ⟨k, hk⟩ else 0 := by rfl

@[simp, grind =]
theorem leadingLeftSingularCols_apply {M n : ℕ} (S : Matrix (Fin n) (Fin M) ℝ) (r : ℕ)
    (i : Fin n) (k : Fin r) :
    leadingLeftSingularCols S r i k =
      if hk : (k : ℕ) < min n M then S.canonicalThinSVD.U i ⟨k, hk⟩ else 0 := by rfl

/-- Gram matrix of `leadingLeftSingularCols S r`: columns below `min n M` are orthonormal and
padded columns vanish. -/
theorem leadingLeftSingularCols_transpose_mul_self {M n : ℕ} (S : Matrix (Fin n) (Fin M) ℝ)
    (r : ℕ) :
    (leadingLeftSingularCols S r)ᵀ * leadingLeftSingularCols S r =
      Matrix.diagonal (fun k : Fin r ↦ if (k : ℕ) < min n M then 1 else 0) := by
  have hD := Matrix.isOrderedThinSVD_canonicalThinSVD S
  ext a b
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  by_cases ha : (a : ℕ) < min n M <;> by_cases hb : (b : ℕ) < min n M
  · have hdot := hD.1.dotProduct_col_U ⟨a, ha⟩ ⟨b, hb⟩
    rw [dotProduct] at hdot
    by_cases hab : a = b
    · subst hab
      simpa [leadingLeftSingularCols_apply, ha] using hdot
    · have hne : (⟨a.1, ha⟩ : Fin (min n M)) ≠ ⟨b.1, hb⟩ :=
        fun h ↦ hab (Fin.ext (Fin.mk.inj h))
      simpa [leadingLeftSingularCols_apply, ha, hb, hab, hne] using hdot
  · simp [leadingLeftSingularCols_apply, ha, hb, show a ≠ b from fun h ↦ hb (h ▸ ha)]
  · simp [leadingLeftSingularCols_apply, ha, hb, show a ≠ b from fun h ↦ ha (h ▸ hb)]
  · simp [leadingLeftSingularCols_apply, ha, hb]

/-- Whenever `r ≤ min n M`, `leadingLeftSingularCols S r` has orthonormal columns. -/
theorem leadingLeftSingularCols_isOrthonormalCols {M n r : ℕ} (S : Matrix (Fin n) (Fin M) ℝ)
    (hr : r ≤ min n M) : (leadingLeftSingularCols S r).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff, leadingLeftSingularCols_transpose_mul_self]
  ext a b
  have ha : (a : ℕ) < n ∧ (a : ℕ) < M := Nat.lt_min.mp (lt_of_lt_of_le a.isLt hr)
  simp [Matrix.diagonal_apply, Matrix.one_apply, ha]

end LinearDecoderDefs

/-! ### 2. Linear-Decoder Optimality and Kolmogorov-Width Equivalence -/

section LinearDecoderTheorem

/-- General rank-`≤ r` column-wise Frobenius lower bound: for any decoder `V` and any columnwise
coefficient vectors `C : Fin M → Fin r → ℝ`, the reconstruction error is at least
`snapshotTailSingularSumSq S r`. -/
theorem snapshotTailSingularSumSq_le_sum_l2NormSq_sub_mulVec {M n r : ℕ}
    (S : Matrix (Fin n) (Fin M) ℝ) (V : Matrix (Fin n) (Fin r) ℝ) (C : Fin M → Fin r → ℝ) :
    snapshotTailSingularSumSq S r ≤
      ∑ i : Fin M, l2NormSq ((fun k ↦ S k i) - V *ᵥ C i) := by
  open scoped Matrix.Norms.Frobenius in
  let B : Matrix (Fin n) (Fin M) ℝ := V * Matrix.of (fun j i ↦ C i j)
  have hBrank : B.rank ≤ r :=
    (Matrix.rank_mul_le_left V _).trans (by simpa using V.rank_le_card_width)
  have hnorm : ‖S - B‖ ^ 2 = ∑ i : Fin M, l2NormSq ((fun k ↦ S k i) - V *ᵥ C i) := by
    rw [frobenius_norm_sq_eq_sum_l2NormSq_cols]
    rfl
  rw [← hnorm, snapshotTailSingularSumSq_def]
  exact S.sum_sq_singularValues_le_frobenius_norm_sub_sq_of_rank_le hBrank

/-- **Universal lower bound for linear decoders**: for any decoder matrix `V` and any (possibly
nonlinear) encoder `ρ : ℝ^n → ℝ^r`, the reconstruction loss is at least
`snapshotTailSingularSumSq S r`. -/
theorem snapshotTailSingularSumSq_le_linearDecoderLoss {M n r : ℕ}
    (S : Matrix (Fin n) (Fin M) ℝ) (V : Matrix (Fin n) (Fin r) ℝ)
    (ρ : (Fin n → ℝ) → (Fin r → ℝ)) :
    snapshotTailSingularSumSq S r ≤ linearDecoderLoss S V ρ :=
  snapshotTailSingularSumSq_le_sum_l2NormSq_sub_mulVec S V fun i ↦ ρ (fun k ↦ S k i)

/-- Pythagorean splitting for an orthonormal-column decoder `V`:
`‖x - V c‖_2^2 = ‖x - V Vᵀ x‖_2^2 + ‖Vᵀ x - c‖_2^2`. -/
theorem l2NormSq_sub_mulVec_eq_add {n r : ℕ} {V : Matrix (Fin n) (Fin r) ℝ}
    (hV : V.IsOrthonormalCols) (x : Fin n → ℝ) (c : Fin r → ℝ) :
    l2NormSq (x - V *ᵥ c) = l2NormSq (x - V *ᵥ (Vᵀ *ᵥ x)) + l2NormSq (Vᵀ *ᵥ x - c) := by
  have hVtV : Vᵀ * V = 1 := Matrix.isOrthonormalCols_iff.mp hV
  let p : Fin n → ℝ := x - V *ᵥ (Vᵀ *ᵥ x)
  let q : Fin n → ℝ := V *ᵥ (Vᵀ *ᵥ x - c)
  have hpq_split : x - V *ᵥ c = p + q := by
    ext i
    simp [p, q, Matrix.mulVec_sub]
  have horth : dotProduct p q = 0 := by
    change dotProduct p (V *ᵥ (Vᵀ *ᵥ x - c)) = 0
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    have hVp : Vᵀ *ᵥ p = 0 := by
      dsimp [p]
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hVtV, Matrix.one_mulVec, sub_self]
    rw [hVp, zero_dotProduct]
  have hqnorm : l2NormSq q = l2NormSq (Vᵀ *ᵥ x - c) := by
    rw [l2NormSq_def, l2NormSq_def]
    have hdot : dotProduct (V *ᵥ (Vᵀ *ᵥ x - c)) (V *ᵥ (Vᵀ *ᵥ x - c)) =
        dotProduct (Vᵀ *ᵥ x - c) (Vᵀ *ᵥ x - c) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
        hVtV, Matrix.one_mulVec]
    simpa only [q, dotProduct, ← sq] using hdot
  have hpyth : l2NormSq (p + q) = l2NormSq p + l2NormSq q := by
    simp only [l2NormSq_def, Pi.add_apply]
    simp_rw [fun i : Fin n ↦ show (p i + q i) ^ 2 = p i ^ 2 + q i ^ 2 + 2 * (p i * q i) by ring,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    have hdot0 : ∑ i : Fin n, p i * q i = 0 := horth
    rw [hdot0, mul_zero, add_zero]
  rw [hpq_split, hpyth, hqnorm]

/-- For fixed orthonormal-column `V`, the orthogonal projection encoder `x ↦ Vᵀ *ᵥ x` minimizes
`linearDecoderLoss S V ρ` among all (possibly nonlinear) encoders `ρ`. -/
theorem linearDecoderLoss_transpose_mulVec_le_of_isOrthonormalCols {M n r : ℕ}
    (S : Matrix (Fin n) (Fin M) ℝ) {V : Matrix (Fin n) (Fin r) ℝ} (hV : V.IsOrthonormalCols)
    (ρ : (Fin n → ℝ) → (Fin r → ℝ)) :
    linearDecoderLoss S V (fun x ↦ Vᵀ *ᵥ x) ≤ linearDecoderLoss S V ρ := by
  rw [linearDecoderLoss_def, linearDecoderLoss_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [l2NormSq_sub_mulVec_eq_add hV (fun k ↦ S k i) (ρ (fun k ↦ S k i))]
  exact le_add_of_nonneg_right (l2NormSq_nonneg _)

/-- `IsLeast` characterization of optimal encoding for fixed orthonormal-column `V`:
the orthogonal projection encoder `x ↦ Vᵀ *ᵥ x` attains the minimum over all encoders `ρ`. -/
theorem isLeast_linearDecoderLoss_of_isOrthonormalCols {M n r : ℕ}
    (S : Matrix (Fin n) (Fin M) ℝ) {V : Matrix (Fin n) (Fin r) ℝ} (hV : V.IsOrthonormalCols) :
    IsLeast
      {e : ℝ | ∃ ρ : (Fin n → ℝ) → (Fin r → ℝ), linearDecoderLoss S V ρ = e}
      (linearDecoderLoss S V (fun x ↦ Vᵀ *ᵥ x)) :=
  ⟨⟨fun x ↦ Vᵀ *ᵥ x, rfl⟩, by
    rintro _ ⟨ρ, rfl⟩
    exact linearDecoderLoss_transpose_mulVec_le_of_isOrthonormalCols S hV ρ⟩

/-- **Exact attainment for the leading left singular vectors**: taking
`V₀ = leadingLeftSingularCols S r` and the linear encoder `ρ₀(x) = V₀ᵀ *ᵥ x` yields
`linearDecoderLoss S V₀ ρ₀ = snapshotTailSingularSumSq S r`. -/
theorem linearDecoderLoss_leadingLeftSingularCols {M n : ℕ}
    (S : Matrix (Fin n) (Fin M) ℝ) (r : ℕ) :
    linearDecoderLoss S (leadingLeftSingularCols S r)
      (fun x ↦ (leadingLeftSingularCols S r)ᵀ *ᵥ x) =
      snapshotTailSingularSumSq S r := by
  open scoped Matrix.Norms.Frobenius in
  let V₀ := leadingLeftSingularCols S r
  let D := S.canonicalThinSVD
  have hD := Matrix.isOrderedThinSVD_canonicalThinSVD S
  have hVtU : V₀ᵀ * D.U =
      Matrix.of fun (a : Fin r) (j : Fin (min n M)) ↦ if (a : ℕ) = j.1 then 1 else 0 := by
    ext a j
    rw [Matrix.mul_apply, Matrix.of_apply]
    by_cases ha : (a : ℕ) < min n M
    · have hdot := hD.1.dotProduct_col_U ⟨a, ha⟩ j
      have hite : ((⟨a, ha⟩ : Fin (min n M)) = j) ↔ (a : ℕ) = j.1 := by simp [Fin.ext_iff]
      simp only [Matrix.transpose_apply, V₀, leadingLeftSingularCols_apply, ha, ↓reduceDIte]
      simpa only [dotProduct, hite] using hdot
    · have hne : (a : ℕ) ≠ j.1 := fun h ↦ ha (h ▸ j.isLt)
      simp [Matrix.transpose_apply, V₀, leadingLeftSingularCols_apply, ha, hne]
  have hVVtU : V₀ * (V₀ᵀ * D.U) =
      Matrix.of fun (i : Fin n) (j : Fin (min n M)) ↦
        if (j : ℕ) < r then D.U i j else 0 := by
    ext i j
    rw [Matrix.mul_apply, hVtU, Matrix.of_apply]
    by_cases hj : (j : ℕ) < r
    · rw [Finset.sum_eq_single (⟨j.1, hj⟩ : Fin r)]
      · simp [V₀, leadingLeftSingularCols_apply, j.isLt, hj, D]
      · intro a _ ha; simp [show (a : ℕ) ≠ j.1 from fun h ↦ ha (Fin.ext h)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero]
      · simp [hj]
      · intro a _; simp [show (a : ℕ) ≠ j.1 from fun h ↦ hj (h ▸ a.isLt)]
  let sTail : Fin (min n M) → ℝ := fun j ↦ if r ≤ (j : ℕ) then D.s j else 0
  have hSdiff : S - V₀ * (V₀ᵀ * S) = D.U * Matrix.diagonal sTail * D.Vᵀ := by
    have hS : S = D.U * Matrix.diagonal D.s * D.Vᵀ := hD.1.2.2.2
    have hprojS : V₀ * (V₀ᵀ * S) =
        D.U * Matrix.diagonal (fun j : Fin (min n M) ↦ if (j : ℕ) < r then D.s j else 0) *
          D.Vᵀ := by
      calc
        V₀ * (V₀ᵀ * S)
            = (V₀ * (V₀ᵀ * D.U)) * Matrix.diagonal D.s * D.Vᵀ := by
              rw [hS]; simp only [Matrix.mul_assoc]
        _ = D.U * Matrix.diagonal (fun j : Fin (min n M) ↦
              if (j : ℕ) < r then D.s j else 0) * D.Vᵀ := by
              congr 1; ext i j
              rw [hVVtU, Matrix.mul_diagonal, Matrix.mul_diagonal, Matrix.of_apply]
              split_ifs <;> simp
    rw [hprojS]
    conv_lhs => rw [hS]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
    have hdiag : (fun j : Fin (min n M) ↦ D.s j - if (j : ℕ) < r then D.s j else 0) = sTail := by
      ext j; by_cases hj : (j : ℕ) < r <;> simp [sTail, hj, not_le]
    rw [hdiag]
  have hgram : (S - V₀ * (V₀ᵀ * S))ᵀ * (S - V₀ * (V₀ᵀ * S)) =
      D.V * Matrix.diagonal (fun j ↦ sTail j ^ 2) * D.Vᵀ := by
    have hUgram : D.Uᵀ * D.U = 1 := Matrix.isOrthonormalCols_iff.mp hD.1.1
    rw [hSdiff, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose]
    calc
      D.V * (Matrix.diagonal sTail * D.Uᵀ) * (D.U * Matrix.diagonal sTail * D.Vᵀ)
          = D.V * Matrix.diagonal sTail * (D.Uᵀ * D.U) * Matrix.diagonal sTail * D.Vᵀ := by
            simp only [Matrix.mul_assoc]
      _ = D.V * (Matrix.diagonal sTail * Matrix.diagonal sTail) * D.Vᵀ := by
            rw [hUgram, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = D.V * Matrix.diagonal (fun j ↦ sTail j ^ 2) * D.Vᵀ := by
            rw [Matrix.diagonal_mul_diagonal]; congr 3; funext j; exact (sq (sTail j)).symm
  have htrace : ((S - V₀ * (V₀ᵀ * S))ᵀ * (S - V₀ * (V₀ᵀ * S))).trace =
      ∑ j : Fin (min n M), sTail j ^ 2 := by
    have hVgram : D.Vᵀ * D.V = 1 := Matrix.isOrthonormalCols_iff.mp hD.1.2.1
    rw [hgram, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hVgram, Matrix.one_mul,
      Matrix.trace_diagonal]
  have hloss_trace : linearDecoderLoss S V₀ (fun x ↦ V₀ᵀ *ᵥ x) =
      ((S - V₀ * (V₀ᵀ * S))ᵀ * (S - V₀ * (V₀ᵀ * S))).trace := by
    rw [linearDecoderLoss_linearEncoder_eq_frobenius_norm_sq,
      frobenius_norm_sq_eq_sum_l2NormSq_cols]
    simp only [l2NormSq_def, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.transpose_apply, ← sq]
  rw [hloss_trace, htrace]
  have hsTail_sq : ∀ j : Fin (min n M),
      sTail j ^ 2 = if r ≤ (j : ℕ) then D.s j ^ 2 else 0 := fun j ↦ by
    by_cases hj : r ≤ (j : ℕ) <;> simp [sTail, hj]
  simp_rw [hsTail_sq, ← Finset.sum_filter]
  rw [snapshotTailSingularSumSq_eq_sum_fin_min]
  let eqv : Fin (min n M) ≃ Fin (min M n) := finCongr (min_comm n M)
  refine Finset.sum_bij (fun j _ ↦ eqv j) (fun j hj ↦ by simpa [eqv] using hj)
    (fun _ _ _ _ h ↦ eqv.injective h)
    (fun b hb ↦ ⟨eqv.symm b, by simpa [eqv] using hb, eqv.apply_symm_apply b⟩)
    (fun j _ ↦ by simp [eqv, D, hD.singularValues_eq j])

/-- **Minimal linear-decoder error over arbitrary (possibly nonlinear) encoders**:
`snapshotTailSingularSumSq S r` is the least loss over all decoders `V` and all encoders `ρ`. -/
theorem isLeast_linearDecoderLoss {M n r : ℕ} (S : Matrix (Fin n) (Fin M) ℝ) :
    IsLeast
      {e : ℝ | ∃ (V : Matrix (Fin n) (Fin r) ℝ) (ρ : (Fin n → ℝ) → (Fin r → ℝ)),
        linearDecoderLoss S V ρ = e}
      (snapshotTailSingularSumSq S r) :=
  ⟨⟨leadingLeftSingularCols S r, fun x ↦ (leadingLeftSingularCols S r)ᵀ *ᵥ x,
      linearDecoderLoss_leadingLeftSingularCols S r⟩,
    fun _ ⟨V, ρ, he⟩ ↦ he ▸ snapshotTailSingularSumSq_le_linearDecoderLoss S V ρ⟩

/-- **Minimal linear-decoder error over matrix-linear encoders**: `snapshotTailSingularSumSq S r`
is the least loss over all decoder/encoder matrix pairs `(V, W)` with `ρ(x) = Wᵀ *ᵥ x`. -/
theorem isLeast_linearDecoderLoss_linearEncoder {M n r : ℕ} (S : Matrix (Fin n) (Fin M) ℝ) :
    IsLeast
      {e : ℝ | ∃ (V W : Matrix (Fin n) (Fin r) ℝ),
        linearDecoderLoss S V (fun x ↦ Wᵀ *ᵥ x) = e}
      (snapshotTailSingularSumSq S r) :=
  ⟨⟨leadingLeftSingularCols S r, leadingLeftSingularCols S r,
      linearDecoderLoss_leadingLeftSingularCols S r⟩,
    fun _ ⟨V, W, he⟩ ↦ he ▸ snapshotTailSingularSumSq_le_linearDecoderLoss S V (fun x ↦ Wᵀ *ᵥ x)⟩

/-- **Minimal linear-decoder error over `LinearMap` encoders**: `snapshotTailSingularSumSq S r`
is the least loss over all `(V, ρ)` with `ρ : (Fin n → ℝ) →ₗ[ℝ] (Fin r → ℝ)`. -/
theorem isLeast_linearDecoderLoss_linearMapEncoder {M n r : ℕ} (S : Matrix (Fin n) (Fin M) ℝ) :
    IsLeast
      {e : ℝ | ∃ (V : Matrix (Fin n) (Fin r) ℝ) (ρ : (Fin n → ℝ) →ₗ[ℝ] (Fin r → ℝ)),
        linearDecoderLoss S V ρ = e}
      (snapshotTailSingularSumSq S r) :=
  ⟨⟨leadingLeftSingularCols S r, Matrix.mulVecLin (leadingLeftSingularCols S r)ᵀ,
      linearDecoderLoss_leadingLeftSingularCols S r⟩,
    fun _ ⟨V, ρ, he⟩ ↦ he ▸ snapshotTailSingularSumSq_le_linearDecoderLoss S V ρ⟩

/-- **Linear vs. nonlinear encoder equivalence for linear decoders**: minimizing over linear
encoders `(V, W)` yields the exact same infimum as minimizing over arbitrary nonlinear encoders
`(V, ρ)`, namely `snapshotTailSingularSumSq S r = discreteKolmogorovWidth (snapshotFamily S) r ^ 2`.
-/
theorem thm_linearDecoder_linear_eq_nonlinear {M n r : ℕ} (S : Matrix (Fin n) (Fin M) ℝ) :
    sInf {e : ℝ | ∃ (V W : Matrix (Fin n) (Fin r) ℝ),
        linearDecoderLoss S V (fun x ↦ Wᵀ *ᵥ x) = e} =
      sInf {e : ℝ | ∃ (V : Matrix (Fin n) (Fin r) ℝ) (ρ : (Fin n → ℝ) → (Fin r → ℝ)),
        linearDecoderLoss S V ρ = e} ∧
    sInf {e : ℝ | ∃ (V : Matrix (Fin n) (Fin r) ℝ) (ρ : (Fin n → ℝ) → (Fin r → ℝ)),
        linearDecoderLoss S V ρ = e} =
      snapshotTailSingularSumSq S r ∧
    snapshotTailSingularSumSq S r =
      ReducedOrder.discreteKolmogorovWidth (snapshotFamily S) r ^ 2 := by
  have hlin := (isLeast_linearDecoderLoss_linearEncoder (r := r) S).csInf_eq
  have hnonlin := (isLeast_linearDecoderLoss (r := r) S).csInf_eq
  exact ⟨hlin.trans hnonlin.symm, hnonlin,
    snapshotTailSingularSumSq_eq_discreteKolmogorovWidth_sq S r⟩

end LinearDecoderTheorem

/-! ### 3. Extended-State Linear-Decoder Lower Bound and Row-Extension Interlacing -/

section ExtendedStateLowerBound

/-- Top time row of an extended matrix `A : Matrix (Fin (1 + n + p)) (Fin c) ℝ`. -/
def extDecoderTimeRow {n p c : ℕ} (A : Matrix (Fin (1 + n + p)) (Fin c) ℝ) : Fin c → ℝ :=
  fun j ↦ A ⟨0, by omega⟩ j

theorem extDecoderTimeRow_def {n p c : ℕ} (A : Matrix (Fin (1 + n + p)) (Fin c) ℝ) :
    extDecoderTimeRow A = fun j ↦ A ⟨0, by omega⟩ j := by rfl

@[simp, grind =]
theorem extDecoderTimeRow_apply {n p c : ℕ} (A : Matrix (Fin (1 + n + p)) (Fin c) ℝ)
    (j : Fin c) : extDecoderTimeRow A j = A ⟨0, by omega⟩ j := by rfl

/-- Middle state block `V_x : Matrix (Fin n) (Fin c) ℝ` extracted from rows `1 .. n` of an
extended matrix `A : Matrix (Fin (1 + n + p)) (Fin c) ℝ`. -/
def extDecoderStateBlock {n p c : ℕ} (A : Matrix (Fin (1 + n + p)) (Fin c) ℝ) :
    Matrix (Fin n) (Fin c) ℝ :=
  Matrix.of fun i j ↦ A ⟨1 + i.1, by omega⟩ j

theorem extDecoderStateBlock_def {n p c : ℕ} (A : Matrix (Fin (1 + n + p)) (Fin c) ℝ) :
    extDecoderStateBlock A = Matrix.of fun i j ↦ A ⟨1 + i.1, by omega⟩ j := by rfl

@[simp, grind =]
theorem extDecoderStateBlock_apply {n p c : ℕ} (A : Matrix (Fin (1 + n + p)) (Fin c) ℝ)
    (i : Fin n) (j : Fin c) :
    extDecoderStateBlock A i j = A ⟨1 + i.1, by omega⟩ j := by rfl

/-- Bottom parameter block `V_p : Matrix (Fin p) (Fin c) ℝ` extracted from rows `1 + n .. n + p`
of an extended matrix `A : Matrix (Fin (1 + n + p)) (Fin c) ℝ`. -/
def extDecoderParamBlock {n p c : ℕ} (A : Matrix (Fin (1 + n + p)) (Fin c) ℝ) :
    Matrix (Fin p) (Fin c) ℝ :=
  Matrix.of fun k j ↦ A ⟨1 + n + k.1, by omega⟩ j

theorem extDecoderParamBlock_def {n p c : ℕ} (A : Matrix (Fin (1 + n + p)) (Fin c) ℝ) :
    extDecoderParamBlock A = Matrix.of fun k j ↦ A ⟨1 + n + k.1, by omega⟩ j := by rfl

@[simp, grind =]
theorem extDecoderParamBlock_apply {n p c : ℕ} (A : Matrix (Fin (1 + n + p)) (Fin c) ℝ)
    (k : Fin p) (j : Fin c) :
    extDecoderParamBlock A k j = A ⟨1 + n + k.1, by omega⟩ j := by rfl

/-- State extraction commutes with matrix-vector multiplication by an extended matrix `V_ext`. -/
@[simp, grind =]
theorem extState_mulVec {n p c : ℕ} (V_ext : Matrix (Fin (1 + n + p)) (Fin c) ℝ)
    (y : Fin c → ℝ) :
    extState (V_ext *ᵥ y) = extDecoderStateBlock V_ext *ᵥ y := by
  ext i; simp [extState_def, Matrix.mulVec, dotProduct]

/-- Parameter extraction commutes with matrix-vector multiplication by an extended matrix `V_ext`.
-/
@[simp, grind =]
theorem extParam_mulVec {n p c : ℕ} (V_ext : Matrix (Fin (1 + n + p)) (Fin c) ℝ)
    (y : Fin c → ℝ) :
    extParam (V_ext *ᵥ y) = extDecoderParamBlock V_ext *ᵥ y := by
  ext k; simp [extParam_def, Matrix.mulVec, dotProduct]

/-- For an extended snapshot matrix `Z` whose columns have state block `S`
(`extDecoderStateBlock Z = S`), the state component of any column of `Z` equals the corresponding
column of `S`. -/
theorem extState_col_eq_of_extDecoderStateBlock_eq {M n p : ℕ}
    {Z : Matrix (Fin (1 + n + p)) (Fin M) ℝ} {S : Matrix (Fin n) (Fin M) ℝ}
    (hZS : extDecoderStateBlock Z = S) (i : Fin M) :
    extState (fun k ↦ Z k i) = fun k ↦ S k i := by
  ext k; simpa [extState_def] using congrFun (congrFun hZS k) i

/-- The squared Euclidean norm of the state part `extState z` never exceeds `l2NormSq z`. -/
theorem l2NormSq_extState_le {n p : ℕ} (z : Fin (1 + n + p) → ℝ) :
    l2NormSq (extState z) ≤ l2NormSq z := by
  have h : l2NormSq z = extTime z ^ 2 + l2NormSq (extState z) + l2NormSq (extParam z) := by
    simpa only [packExt_eta] using l2NormSq_packExt (extTime z) (extState z) (extParam z)
  linarith [sq_nonneg (extTime z), l2NormSq_nonneg (extParam z)]

/-- **Extended-state partial state-approximation lower bound**: for any extended snapshot matrix
`Z`, any extended linear decoder `V_ext`, and any extended encoder `ρ_ext`, the partial state
reconstruction error is at least `snapshotTailSingularSumSq S r`. -/
theorem snapshotTailSingularSumSq_le_extDecoderStateLoss {M n p r : ℕ}
    (S : Matrix (Fin n) (Fin M) ℝ) (Z : Matrix (Fin (1 + n + p)) (Fin M) ℝ)
    (V_ext : Matrix (Fin (1 + n + p)) (Fin r) ℝ) (ρ_ext : (Fin (1 + n + p) → ℝ) → (Fin r → ℝ)) :
    snapshotTailSingularSumSq S r ≤
      ∑ i : Fin M,
        l2NormSq ((fun k ↦ S k i) - extDecoderStateBlock V_ext *ᵥ ρ_ext (fun k ↦ Z k i)) :=
  snapshotTailSingularSumSq_le_sum_l2NormSq_sub_mulVec S (extDecoderStateBlock V_ext)
    fun i ↦ ρ_ext (fun k ↦ Z k i)

/-- **State-block orthogonal projection lower bound**: projecting the original state snapshots onto
the state block `V_x = extDecoderStateBlock V_ext` cannot beat `snapshotTailSingularSumSq S r`. -/
theorem snapshotTailSingularSumSq_le_extDecoderStateProjLoss {M n p r : ℕ}
    (S : Matrix (Fin n) (Fin M) ℝ) (V_ext : Matrix (Fin (1 + n + p)) (Fin r) ℝ) :
    snapshotTailSingularSumSq S r ≤
      ∑ i : Fin M,
        l2NormSq ((fun k ↦ S k i) -
          extDecoderStateBlock V_ext *ᵥ ((extDecoderStateBlock V_ext)ᵀ *ᵥ (fun k ↦ S k i))) :=
  snapshotTailSingularSumSq_le_linearDecoderLoss S (extDecoderStateBlock V_ext)
    (fun x ↦ (extDecoderStateBlock V_ext)ᵀ *ᵥ x)

/-- Whenever `extDecoderStateBlock Z = S`, the partial state-block error of `(V_ext, ρ_ext)` is at
most the total extended reconstruction loss `linearDecoderLoss Z V_ext ρ_ext`. -/
theorem extDecoderStateLoss_le_linearDecoderLoss {M n p r : ℕ}
    {S : Matrix (Fin n) (Fin M) ℝ} {Z : Matrix (Fin (1 + n + p)) (Fin M) ℝ}
    (hZS : extDecoderStateBlock Z = S) (V_ext : Matrix (Fin (1 + n + p)) (Fin r) ℝ)
    (ρ_ext : (Fin (1 + n + p) → ℝ) → (Fin r → ℝ)) :
    ∑ i : Fin M,
        l2NormSq ((fun k ↦ S k i) - extDecoderStateBlock V_ext *ᵥ ρ_ext (fun k ↦ Z k i)) ≤
      linearDecoderLoss Z V_ext ρ_ext := by
  rw [linearDecoderLoss_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hcol : (fun k ↦ S k i) - extDecoderStateBlock V_ext *ᵥ ρ_ext (fun k ↦ Z k i) =
      extState ((fun k ↦ Z k i) - V_ext *ᵥ ρ_ext (fun k ↦ Z k i)) := by
    ext k
    have hZki := congrFun (congrFun hZS k) i
    simp [extState_def, ← hZki, Matrix.mulVec, dotProduct]
  rw [hcol]
  exact l2NormSq_extState_le _

/-- Extended-space encoder optimality: for any orthonormal-column `V_ext`, the linear transpose
encoder `z ↦ V_extᵀ *ᵥ z` minimizes `linearDecoderLoss Z V_ext ρ_ext` over all extended encoders
`ρ_ext`. -/
theorem isLeast_linearDecoderLoss_ext {M n p r : ℕ} (Z : Matrix (Fin (1 + n + p)) (Fin M) ℝ)
    {V_ext : Matrix (Fin (1 + n + p)) (Fin r) ℝ} (hV : V_ext.IsOrthonormalCols) :
    IsLeast
      {e : ℝ | ∃ ρ_ext : (Fin (1 + n + p) → ℝ) → (Fin r → ℝ),
        linearDecoderLoss Z V_ext ρ_ext = e}
      (linearDecoderLoss Z V_ext (fun z ↦ V_extᵀ *ᵥ z)) :=
  isLeast_linearDecoderLoss_of_isOrthonormalCols Z hV

/-- Counterexample (`GlaU25.tex:230-232`): without `V_ext.IsOrthonormalCols`, `z ↦ V_extᵀ *ᵥ z`
fails to minimize `linearDecoderLoss`. -/
theorem nonOrthonormal_extLinearDecoder_counterexample :
    let Z : Matrix (Fin (1 + 1 + 0)) (Fin 1) ℝ := !![(1 : ℝ); 0]
    let V_ext : Matrix (Fin (1 + 1 + 0)) (Fin 1) ℝ := !![(2 : ℝ); 0]
    ¬ V_ext.IsOrthonormalCols ∧ linearDecoderLoss Z V_ext (fun z ↦ V_extᵀ *ᵥ z) = 9 ∧
      (∃ ρ_ext : (Fin (1 + 1 + 0) → ℝ) → (Fin 1 → ℝ), linearDecoderLoss Z V_ext ρ_ext = 0) := by
  intro Z V_ext
  refine ⟨fun h ↦ ?_, ?_, fun _ ↦ ![1 / 2], ?_⟩
  · have h00 := congrFun (congrFun (Matrix.isOrthonormalCols_iff.mp h) 0) 0
    simp [V_ext, Matrix.mul_apply] at h00; norm_num at h00
  · simp [linearDecoderLoss_def, l2NormSq_def, Z, V_ext, Matrix.mulVec, dotProduct]; norm_num
  · simp [linearDecoderLoss_def, l2NormSq_def, Z, V_ext, Matrix.vecHead, Matrix.vecTail]

/-- Row-submatrix Euclidean norm bound: extracting a subset of rows via an injection `rowEmb`
can only decrease `‖(Z.submatrix rowEmb id).toEuclideanLin x‖`. -/
theorem norm_toEuclideanLin_submatrix_le {m n M : ℕ} (Z : Matrix (Fin m) (Fin M) ℝ)
    (rowEmb : Fin n ↪ Fin m) (x : EuclideanSpace ℝ (Fin M)) :
    ‖(Z.submatrix rowEmb id).toEuclideanLin x‖ ≤ ‖Z.toEuclideanLin x‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg
    (s := Finset.univ.map rowEmb) (t := Finset.univ)
    (f := fun a : Fin m ↦ ‖Z.toEuclideanLin x a‖ ^ 2)
    (Finset.subset_univ _) (fun _ _ _ ↦ sq_nonneg _)
  rw [Finset.sum_map] at hsum
  refine le_trans (le_of_eq ?_) hsum
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- **Row-extension singular-value monotonicity**: extracting rows via `rowEmb : Fin n ↪ Fin m`
never increases any singular value, i.e. `σ_j(Z.submatrix rowEmb id) ≤ σ_j(Z)`. -/
theorem singularValues_submatrix_le {m n M : ℕ} (Z : Matrix (Fin m) (Fin M) ℝ)
    (rowEmb : Fin n ↪ Fin m) (j : ℕ) :
    (Matrix.toEuclideanLin (Z.submatrix rowEmb id)).singularValues j ≤
      (Matrix.toEuclideanLin Z).singularValues j := by
  simpa only [one_mul] using LinearMap.singularValues_le_mul_of_norm_apply_le (c := 1)
    (fun x ↦ by simpa only [one_mul] using norm_toEuclideanLin_submatrix_le Z rowEmb x) j

/-- **Extended-matrix singular-value monotonicity**: whenever `extDecoderStateBlock Z = S`,
every singular value of `S` is bounded above by the corresponding singular value of `Z`,
`σ_j(S) ≤ σ_j(Z)`. -/
theorem singularValues_le_extMatrix {M n p : ℕ} {S : Matrix (Fin n) (Fin M) ℝ}
    {Z : Matrix (Fin (1 + n + p)) (Fin M) ℝ} (hZS : extDecoderStateBlock Z = S) (j : ℕ) :
    (Matrix.toEuclideanLin S).singularValues j ≤ (Matrix.toEuclideanLin Z).singularValues j := by
  let rowEmb : Fin n ↪ Fin (1 + n + p) :=
    ⟨fun k ↦ ⟨1 + k.1, by omega⟩, fun a b h ↦ Fin.ext (by
      have hv := congrArg Fin.val h; dsimp at hv; omega)⟩
  have hsub : Z.submatrix rowEmb id = S := by
    ext k i
    exact congrFun (congrFun hZS k) i
  rw [← hsub]
  exact singularValues_submatrix_le Z rowEmb j

/-- Tail singular-value square-sum monotonicity under state extension:
`snapshotTailSingularSumSq S r ≤ snapshotTailSingularSumSq Z r` whenever
`extDecoderStateBlock Z = S`. -/
theorem snapshotTailSingularSumSq_le_ext {M n p : ℕ} {S : Matrix (Fin n) (Fin M) ℝ}
    {Z : Matrix (Fin (1 + n + p)) (Fin M) ℝ} (hZS : extDecoderStateBlock Z = S) (r : ℕ) :
    snapshotTailSingularSumSq S r ≤ snapshotTailSingularSumSq Z r := by
  rw [snapshotTailSingularSumSq_eq_sum_fin_min, snapshotTailSingularSumSq_eq_sum_fin_min]
  let emb : Fin (min M n) ↪ Fin (min M (1 + n + p)) :=
    Fin.castLEEmb (min_le_min le_rfl (by omega))
  calc
    ∑ j ∈ Finset.univ.filter (fun j : Fin (min M n) ↦ r ≤ (j : ℕ)),
        ((Matrix.toEuclideanLin S).singularValues j) ^ 2
        ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin (min M n) ↦ r ≤ (j : ℕ)),
            ((Matrix.toEuclideanLin Z).singularValues j) ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀
            ((Matrix.toEuclideanLin S).singularValues_nonneg _)
            (singularValues_le_extMatrix hZS j) 2
    _ = ∑ k ∈ (Finset.univ.filter (fun j : Fin (min M n) ↦ r ≤ (j : ℕ))).map emb,
          ((Matrix.toEuclideanLin Z).singularValues k) ^ 2 := by rw [Finset.sum_map]; rfl
    _ ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin (min M (1 + n + p)) ↦ r ≤ (k : ℕ)),
          ((Matrix.toEuclideanLin Z).singularValues k) ^ 2 := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ sq_nonneg _)
          intro k hk; rcases Finset.mem_map.mp hk with ⟨j, hj, rfl⟩
          simpa [emb] using (Finset.mem_filter.mp hj).2

/-- **Singular-value interlacing for extended state matrices**: if `extDecoderStateBlock Z = S`
(so `Z` adds `1 + p` time/parameter rows to `S`), then for every `j : ℕ`,
`σ_{j + (1 + p)}(Z) ≤ σ_j(S) ≤ σ_j(Z)`. -/
theorem singularValues_ext_add_le {M n p : ℕ} {S : Matrix (Fin n) (Fin M) ℝ}
    {Z : Matrix (Fin (1 + n + p)) (Fin M) ℝ} (hZS : extDecoderStateBlock Z = S) (j : ℕ) :
    (Matrix.toEuclideanLin Z).singularValues (j + (1 + p)) ≤
        (Matrix.toEuclideanLin S).singularValues j ∧
      (Matrix.toEuclideanLin S).singularValues j ≤
        (Matrix.toEuclideanLin Z).singularValues j := by
  refine ⟨?_, singularValues_le_extMatrix hZS j⟩
  rcases le_or_gt M (j + (1 + p)) with hM | hjlt
  · rw [(Matrix.toEuclideanLin Z).singularValues_of_finrank_le
      (by simpa [finrank_euclideanSpace_fin] using hM)]
    exact (Matrix.toEuclideanLin S).singularValues_nonneg j
  · let R : Matrix (Fin (1 + p)) (Fin M) ℝ := Matrix.of fun a i ↦
      if ha0 : a.1 = 0 then Z 0 i else Z ⟨1 + n + (a.1 - 1), by have ha := a.2; omega⟩ i
    have hnorm_split (x : EuclideanSpace ℝ (Fin M)) :
        ‖Z.toEuclideanLin x‖ ^ 2 = ‖S.toEuclideanLin x‖ ^ 2 + ‖R.toEuclideanLin x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_add (f := fun i : Fin ((1 + n) + p) ↦ ‖Z.toEuclideanLin x i‖ ^ 2),
        Fin.sum_univ_add (f := fun i : Fin (1 + n) ↦
          ‖Z.toEuclideanLin x (Fin.castAdd p i)‖ ^ 2), Fin.sum_univ_one]
      have hS_sum : ∑ k : Fin n, ‖S.toEuclideanLin x k‖ ^ 2 =
          ∑ k : Fin n, ‖Z.toEuclideanLin x (Fin.castAdd p (Fin.natAdd 1 k))‖ ^ 2 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hrow : (fun i : Fin M ↦ S k i) =
            fun i : Fin M ↦ Z (Fin.castAdd p (Fin.natAdd 1 k)) i := by
          ext i
          have hk_idx : Fin.castAdd p (Fin.natAdd 1 k) = ⟨1 + k.1, by omega⟩ :=
            Fin.ext (by simp [Nat.add_comm])
          rw [hk_idx, ← hZS]
          rfl
        simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, hrow]
      have hR0 : ∀ i : Fin M,
          R (Fin.castAdd p 0) i = Z (Fin.castAdd p (Fin.castAdd n 0)) i := fun i ↦ by
        have h2 : Fin.castAdd p (Fin.castAdd n (0 : Fin 1)) = (0 : Fin (1 + n + p)) :=
          Fin.ext (by simp)
        rw [h2]
        dsimp [R]
      have hRk : ∀ (k : Fin p) (i : Fin M),
          R (Fin.natAdd 1 k) i = Z (Fin.natAdd (1 + n) k) i := fun k i ↦ by
        dsimp [R]
        split_ifs with h
        · exfalso; simp at h
        · congr 1; ext; simp [Nat.add_assoc]
      have hR_sum : ∑ a : Fin (1 + p), ‖R.toEuclideanLin x a‖ ^ 2 =
          ‖Z.toEuclideanLin x (Fin.castAdd p (Fin.castAdd n 0))‖ ^ 2 +
            ∑ k : Fin p, ‖Z.toEuclideanLin x (Fin.natAdd (1 + n) k)‖ ^ 2 := by
        rw [Fin.sum_univ_add (f := fun a : Fin (1 + p) ↦ ‖R.toEuclideanLin x a‖ ^ 2),
          Fin.sum_univ_one]
        refine congrArg₂ (· + ·) ?_ ?_
        · simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, hR0]
        · refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, hRk]
      rw [hS_sum, hR_sum]; ring
    let E := EuclideanSpace ℝ (Fin M)
    let K : Submodule ℝ E := LinearMap.ker R.toEuclideanLin
    let VZ : Submodule ℝ E :=
      (Matrix.toEuclideanLin Z).rightSingularBasis.spanIndices {k | (k : ℕ) ≤ j + (1 + p)}
    let VS : Submodule ℝ E :=
      (Matrix.toEuclideanLin S).rightSingularBasis.spanIndices {k | j ≤ (k : ℕ)}
    have hE_fin : Module.finrank ℝ E = M := finrank_euclideanSpace_fin
    have hVZ_fin : Module.finrank ℝ ↥VZ = j + (1 + p) + 1 := by
      rw [OrthonormalBasis.finrank_spanIndices_set, ← Finset.coe_filter_univ,
        Set.ncard_coe_finset]
      have hfilt : (Finset.univ.filter fun k :
            Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin M))) ↦ (k : ℕ) ≤ j + (1 + p)) =
          Finset.univ.filter fun k :
            Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin M))) ↦ (k : ℕ) < j + (1 + p) + 1 := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [hfilt, Fin.card_filter_val_lt, hE_fin]
      exact min_eq_right hjlt
    have hVS_fin : Module.finrank ℝ ↥VS = M - j := by
      rw [OrthonormalBasis.finrank_spanIndices_set, ← Finset.coe_filter_univ,
        Set.ncard_coe_finset]
      have hcard_lt : (Finset.univ.filter fun k :
            Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin M))) ↦ (k : ℕ) < j).card = j := by
        rw [Fin.card_filter_val_lt, hE_fin]
        exact min_eq_right (by omega)
      have hcompl : (Finset.univ.filter fun k :
            Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin M))) ↦ (k : ℕ) < j)ᶜ =
          Finset.univ.filter fun k :
            Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin M))) ↦ j ≤ (k : ℕ) := by
        ext k; simp [not_lt]
      rw [← hcompl, Finset.card_compl, hcard_lt, Fintype.card_fin, hE_fin]
    have hK_fin : M ≤ Module.finrank ℝ ↥K + (1 + p) := by
      have hrk := LinearMap.finrank_range_add_finrank_ker R.toEuclideanLin
      change Module.finrank ℝ ↥(LinearMap.range R.toEuclideanLin) + Module.finrank ℝ ↥K =
        Module.finrank ℝ E at hrk
      have hrg : Module.finrank ℝ ↥(LinearMap.range R.toEuclideanLin) ≤ 1 + p :=
        (Submodule.finrank_le _).trans (by simp)
      rw [hE_fin] at hrk; omega
    have hVSK_fin : M ≤ Module.finrank ℝ ↥(VS ⊓ K) + j + (1 + p) := by
      have hgrass := Submodule.finrank_sup_add_finrank_inf_eq VS K
      have hsup : Module.finrank ℝ ↥(VS ⊔ K) ≤ M :=
        (Submodule.finrank_le (VS ⊔ K)).trans hE_fin.le
      omega
    have hinf_pos : 0 < Module.finrank ℝ ↥((VS ⊓ K) ⊓ VZ) := by
      have hgrass := Submodule.finrank_sup_add_finrank_inf_eq (VS ⊓ K) VZ
      have hsup : Module.finrank ℝ ↥((VS ⊓ K) ⊔ VZ) ≤ M :=
        (Submodule.finrank_le ((VS ⊓ K) ⊔ VZ)).trans hE_fin.le
      omega
    have hne_bot : (VS ⊓ K) ⊓ VZ ≠ ⊥ := fun hbot ↦ by
      rw [hbot, finrank_bot] at hinf_pos
      exact lt_irrefl 0 hinf_pos
    obtain ⟨x, hx_mem, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    have hZ_low := (Matrix.toEuclideanLin Z).singularValues_mul_norm_le_norm_apply hx_mem.2
    have hS_high := (Matrix.toEuclideanLin S).norm_apply_le_singularValues_mul_norm hx_mem.1.1
    have hR0 : R.toEuclideanLin x = 0 := LinearMap.mem_ker.mp hx_mem.1.2
    have hZS_eq : ‖Z.toEuclideanLin x‖ = ‖S.toEuclideanLin x‖ := by
      have hsq := hnorm_split x
      rw [hR0, norm_zero, zero_pow two_ne_zero, add_zero] at hsq
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    exact le_of_mul_le_mul_right (hZ_low.trans (hZS_eq ▸ hS_high)) (norm_pos_iff.mpr hx_ne)

end ExtendedStateLowerBound

/-! ### 4. Two-Snapshot Numerical Example (`α = 1`, `β = 0.9`, `r = 1`) -/

section ExampleOne

/-- State snapshot matrix `ex1S α β = !![α, 0; 0, β]` with columns `x₁ = [α, 0]ᵀ` and
`x₂ = [0, β]ᵀ`. -/
def ex1S (α β : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![α, 0; 0, β]

/-- Extended snapshot matrix `ex1Z α β = !![1, 2; α, 0; 0, β]` obtained by prepending the time
row `[1, 2]` to `ex1S α β`. -/
def ex1Z (α β : ℝ) : Matrix (Fin (1 + 2 + 0)) (Fin 2) ℝ :=
  !![1, 2; α, 0; 0, β]

@[simp, grind =]
theorem ex1S_eq_diagonal (α β : ℝ) : ex1S α β = Matrix.diagonal ![α, β] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ex1S]

@[simp, grind =]
theorem extDecoderStateBlock_ex1Z (α β : ℝ) :
    extDecoderStateBlock (ex1Z α β) = ex1S α β := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ex1Z, ex1S]

theorem ex1Z_col_zero (α β : ℝ) :
    (fun k ↦ ex1Z α β k 0) = packExt 1 ![α, 0] ![] := by
  ext k; fin_cases k <;> simp [ex1Z, packExt_def]

theorem ex1Z_col_one (α β : ℝ) :
    (fun k ↦ ex1Z α β k 1) = packExt 2 ![0, β] ![] := by
  ext k; fin_cases k <;> simp [ex1Z, packExt_def]

/-- Singular values of `ex1S α β` for `0 ≤ β ≤ α`: `(α, β, 0, ...)`. -/
theorem ex1S_singularValues {α β : ℝ} (hβ : 0 ≤ β) (hβα : β ≤ α) :
    (Matrix.toEuclideanLin (ex1S α β)).singularValues =
      Finsupp.single 0 α + Finsupp.single 1 β := by
  have hα : 0 ≤ α := hβ.trans hβα
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have hlin : Matrix.toEuclideanLin (ex1S α β) =
      Matrix.toLin e.toBasis e.toBasis (Matrix.diagonal ![α, β]) := by
    rw [ex1S_eq_diagonal, Matrix.toEuclideanLin_eq_toLin_orthonormal]
  rw [hlin, Matrix.singularValues_toLin_diagonal_fin_two e (by
    simpa [Real.norm_of_nonneg hα, Real.norm_of_nonneg hβ] using hβα)]
  simp [Real.norm_of_nonneg hα, Real.norm_of_nonneg hβ]

open scoped Matrix.Norms.Frobenius in
/-- Best rank-`1` Frobenius approximation error for `ex1S 1 (9 / 10)` is `9 / 10`. -/
theorem ex1S_best_rank1_frobenius :
    ‖ex1S 1 (9 / 10) - (ex1S 1 (9 / 10)).truncatedSVD 1‖ = 9 / 10 := by
  have hsv := ex1S_singularValues (α := (1 : ℝ)) (β := 9 / 10) (by norm_num) (by norm_num)
  have h1 : (Matrix.toEuclideanLin (ex1S 1 (9 / 10))).singularValues 1 = 9 / 10 := by
    rw [hsv]; simp
  rw [Matrix.frobenius_norm_sub_truncatedSVD]
  have hfilt : (Finset.univ.filter
      (fun j : Fin (min (Fintype.card (Fin 2)) (Fintype.card (Fin 2))) ↦ 1 ≤ (j : ℕ))) =
      {⟨1, by decide⟩} := by
    ext ⟨j, hj⟩
    simp only [Fintype.card_fin, min_self] at hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
    omega
  rw [hfilt, Finset.sum_singleton, Fin.val_mk, h1, Real.sqrt_sq (by norm_num)]

/-- Squared tail singular sum of `ex1S 1 (9 / 10)` at `r = 1` is `81 / 100`. -/
theorem ex1S_snapshotTailSingularSumSq :
    snapshotTailSingularSumSq (ex1S 1 (9 / 10)) 1 = 81 / 100 := by
  open scoped Matrix.Norms.Frobenius in
  rw [snapshotTailSingularSumSq_eq_frobenius_norm_sub_truncatedSVD_sq,
    ex1S_best_rank1_frobenius]
  norm_num

/-- Trace of `(ex1Z 1 (9 / 10))ᵀ * ex1Z 1 (9 / 10)`: `681 / 100`. -/
noncomputable def ex1ZTrace : ℝ := 681 / 100

/-- Determinant of `(ex1Z 1 (9 / 10))ᵀ * ex1Z 1 (9 / 10)`: `562 / 100`. -/
noncomputable def ex1ZDet : ℝ := 562 / 100

/-- Discriminant `tr(Zᵀ Z)^2 - 4 det(Zᵀ Z) = 238961 / 10000` for `ex1Z 1 (9 / 10)`. -/
noncomputable def ex1ZDiscrim : ℝ := 238961 / 10000

/-- Leading squared singular value `λ₀ = σ₀(ex1Z 1 (9 / 10))^2`. -/
noncomputable def ex1ZLam0 : ℝ := (ex1ZTrace + Real.sqrt ex1ZDiscrim) / 2

/-- Second squared singular value `λ₁ = σ₁(ex1Z 1 (9 / 10))^2`. -/
noncomputable def ex1ZLam1 : ℝ := (ex1ZTrace - Real.sqrt ex1ZDiscrim) / 2

/-- Eigenvector ratio `t = (λ₀ - 2) / 2` for the leading right singular vector `[1, t]ᵀ`. -/
noncomputable def ex1ZSlope : ℝ := (ex1ZLam0 - 2) / 2

/-- Leading unit right singular vector of `ex1Z 1 (9 / 10)`. -/
noncomputable def ex1ZRightVec0 : Fin 2 → ℝ :=
  (1 / Real.sqrt (1 + ex1ZSlope ^ 2)) • ![1, ex1ZSlope]

/-- Second unit right singular vector of `ex1Z 1 (9 / 10)`. -/
noncomputable def ex1ZRightVec1 : Fin 2 → ℝ :=
  (1 / Real.sqrt (1 + ex1ZSlope ^ 2)) • ![-ex1ZSlope, 1]

/-- Leading unit left singular vector of `ex1Z 1 (9 / 10)`. -/
noncomputable def ex1ZLeftVec0 : Fin (1 + 2 + 0) → ℝ :=
  (1 / Real.sqrt ex1ZLam0) • (ex1Z 1 (9 / 10) *ᵥ ex1ZRightVec0)

private lemma ex1ZRightVec0_zero : ex1ZRightVec0 0 = 1 / Real.sqrt (1 + ex1ZSlope ^ 2) := by
  simp [ex1ZRightVec0]

private lemma ex1ZRightVec0_one : ex1ZRightVec0 1 = ex1ZSlope / Real.sqrt (1 + ex1ZSlope ^ 2) := by
  simp [ex1ZRightVec0, div_eq_mul_inv, mul_comm]

private lemma ex1ZRightVec1_zero :
    ex1ZRightVec1 0 = -ex1ZSlope / Real.sqrt (1 + ex1ZSlope ^ 2) := by
  simp [ex1ZRightVec1, div_eq_mul_inv, mul_comm]

private lemma ex1ZRightVec1_one : ex1ZRightVec1 1 = 1 / Real.sqrt (1 + ex1ZSlope ^ 2) := by
  simp [ex1ZRightVec1]

private lemma ex1ZDiscrim_bounds :
    (488 / 100 : ℝ) < Real.sqrt ex1ZDiscrim ∧ Real.sqrt ex1ZDiscrim < 489 / 100 :=
  ⟨(Real.lt_sqrt (by norm_num)).mpr (by norm_num [ex1ZDiscrim]),
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num [ex1ZDiscrim])⟩

private lemma ex1ZLam_pos : 0 < ex1ZLam0 ∧ 0 < ex1ZLam1 ∧ ex1ZLam1 < ex1ZLam0 := by
  obtain ⟨hlo, hhi⟩ := ex1ZDiscrim_bounds
  refine ⟨?_, ?_, ?_⟩ <;> dsimp only [ex1ZLam0, ex1ZLam1, ex1ZTrace] <;> linarith

private lemma ex1ZSlope_sq : ex1ZSlope ^ 2 = (281 / 200 : ℝ) * ex1ZSlope + 1 := by
  have hsq : (Real.sqrt ex1ZDiscrim) ^ 2 = 238961 / 10000 :=
    Real.sq_sqrt (by norm_num [ex1ZDiscrim])
  dsimp only [ex1ZSlope, ex1ZLam0, ex1ZTrace]; linear_combination hsq / 16

private lemma ex1ZSlope_bounds : (1922 / 1000 : ℝ) < ex1ZSlope ∧ ex1ZSlope < 1928 / 1000 := by
  obtain ⟨hlo, hhi⟩ := ex1ZDiscrim_bounds
  dsimp only [ex1ZSlope, ex1ZLam0, ex1ZTrace]; exact ⟨by linarith, by linarith⟩

private lemma ex1Z_gram_entries :
    let Z₀ := ex1Z 1 (9 / 10)
    (Z₀ᵀ * Z₀) 0 0 = 2 ∧ (Z₀ᵀ * Z₀) 0 1 = 2 ∧
      (Z₀ᵀ * Z₀) 1 0 = 2 ∧ (Z₀ᵀ * Z₀) 1 1 = 481 / 100 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.mul_apply, Fin.sum_univ_three]; simp [ex1Z]; norm_num
  · rw [Matrix.mul_apply, Fin.sum_univ_three]; simp [ex1Z]
  · rw [Matrix.mul_apply, Fin.sum_univ_three]; simp [ex1Z]
  · rw [Matrix.mul_apply, Fin.sum_univ_three]; simp [ex1Z]; norm_num

private lemma ex1Z_gram_trace_det :
    let G := (ex1Z 1 (9 / 10))ᵀ * ex1Z 1 (9 / 10)
    G.trace = ex1ZTrace ∧ G.det = ex1ZDet := by
  obtain ⟨h00, h01, h10, h11⟩ := ex1Z_gram_entries
  refine ⟨?_, ?_⟩
  · rw [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.diag_apply, h00, h11]
    norm_num [ex1ZTrace]
  · rw [Matrix.det_fin_two, h00, h01, h10, h11]; norm_num [ex1ZDet]

private lemma ex1Z_gram_adjoint_eq (Z₀ : Matrix (Fin (1 + 2 + 0)) (Fin 2) ℝ) :
    LinearMap.adjoint Z₀.toEuclideanLin ∘ₗ Z₀.toEuclideanLin = (Z₀ᵀ * Z₀).toEuclideanLin := by
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  ext x i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]

/-- Exact squared singular values of `ex1Z 1 (9 / 10)`. -/
theorem ex1Z_sq_singularValues :
    (Matrix.toEuclideanLin (ex1Z 1 (9 / 10))).singularValues 0 ^ 2 = ex1ZLam0 ∧
      (Matrix.toEuclideanLin (ex1Z 1 (9 / 10))).singularValues 1 ^ 2 = ex1ZLam1 := by
  let Z₀ := ex1Z 1 (9 / 10)
  let L := Z₀.toEuclideanLin
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have htr : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2)) (LinearMap.adjoint L ∘ₗ L) =
      ex1ZTrace := by
    rw [ex1Z_gram_adjoint_eq, Matrix.toEuclideanLin_eq_toLin_orthonormal,
      Matrix.trace_toLin_eq, ex1Z_gram_trace_det.1]
  have hdet : (LinearMap.adjoint L ∘ₗ L).det = ex1ZDet := by
    rw [ex1Z_gram_adjoint_eq, Matrix.toEuclideanLin_eq_toLin_orthonormal,
      LinearMap.det_toLin, ex1Z_gram_trace_det.2]
  have hdisc : ex1ZTrace ^ 2 - 4 * ex1ZDet = ex1ZDiscrim := by
    norm_num [ex1ZTrace, ex1ZDet, ex1ZDiscrim]
  refine ⟨?_, ?_⟩
  · rw [L.sq_singularValues_zero_of_finrank_eq_two hE, RCLike.re_to_real, RCLike.re_to_real,
      htr, hdet, hdisc, ex1ZLam0]
  · rw [L.sq_singularValues_one_of_finrank_eq_two hE, RCLike.re_to_real, RCLike.re_to_real,
      htr, hdet, hdisc, ex1ZLam1]

/-- Strict spectral gap `0 < σ₁(ex1Z 1 (9 / 10)) < σ₀(ex1Z 1 (9 / 10))`. -/
theorem ex1Z_singularValue_gap :
    0 < (Matrix.toEuclideanLin (ex1Z 1 (9 / 10))).singularValues 1 ∧
      (Matrix.toEuclideanLin (ex1Z 1 (9 / 10))).singularValues 1 <
        (Matrix.toEuclideanLin (ex1Z 1 (9 / 10))).singularValues 0 := by
  let L := (ex1Z 1 (9 / 10)).toEuclideanLin
  obtain ⟨h0, h1⟩ := ex1Z_sq_singularValues
  obtain ⟨hl0, hl1, hlt⟩ := ex1ZLam_pos
  have hpos1 : 0 < L.singularValues 1 := by
    rw [← Real.sqrt_sq (L.singularValues_nonneg 1), h1]; exact Real.sqrt_pos.mpr hl1
  have hgap : L.singularValues 1 < L.singularValues 0 := by
    have hsq : L.singularValues 1 ^ 2 < L.singularValues 0 ^ 2 := by rw [h0, h1]; exact hlt
    nlinarith [L.singularValues_nonneg 0, L.singularValues_nonneg 1]
  exact ⟨hpos1, hgap⟩

private lemma ex1Z_rightVec_orthonormal :
    dotProduct ex1ZRightVec0 ex1ZRightVec0 = 1 ∧
      dotProduct ex1ZRightVec1 ex1ZRightVec1 = 1 ∧
      dotProduct ex1ZRightVec0 ex1ZRightVec1 = 0 := by
  have hden : 0 < 1 + ex1ZSlope ^ 2 := by positivity
  have hsq : Real.sqrt (1 + ex1ZSlope ^ 2) ^ 2 = 1 + ex1ZSlope ^ 2 := Real.sq_sqrt hden.le
  have hrt : Real.sqrt (1 + ex1ZSlope ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr hden
  refine ⟨?_, ?_, ?_⟩
  · rw [dotProduct, Fin.sum_univ_two, ex1ZRightVec0_zero, ex1ZRightVec0_one]
    field_simp [hrt]; linarith [hsq]
  · rw [dotProduct, Fin.sum_univ_two, ex1ZRightVec1_zero, ex1ZRightVec1_one]
    field_simp [hrt]; linarith [hsq]
  · rw [dotProduct, Fin.sum_univ_two, ex1ZRightVec0_zero, ex1ZRightVec0_one,
      ex1ZRightVec1_zero, ex1ZRightVec1_one]
    ring

private lemma ex1Z_gram_mulVec_rightVec0 :
    ((ex1Z 1 (9 / 10))ᵀ * ex1Z 1 (9 / 10)) *ᵥ ex1ZRightVec0 = ex1ZLam0 • ex1ZRightVec0 := by
  obtain ⟨h00, h01, h10, h11⟩ := ex1Z_gram_entries
  have hlam : ex1ZLam0 = 2 + 2 * ex1ZSlope := by dsimp [ex1ZSlope]; ring
  have h2 : 2 + (481 / 100 : ℝ) * ex1ZSlope = ex1ZLam0 * ex1ZSlope := by
    rw [hlam]; linarith [ex1ZSlope_sq]
  ext i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  fin_cases i
  · rw [Fin.zero_eta, h00, h01, Pi.smul_apply, smul_eq_mul, ex1ZRightVec0_zero,
      ex1ZRightVec0_one, hlam]
    ring
  · rw [Fin.mk_one, h10, h11, Pi.smul_apply, smul_eq_mul, ex1ZRightVec0_zero, ex1ZRightVec0_one]
    linear_combination (1 / Real.sqrt (1 + ex1ZSlope ^ 2)) * h2

private lemma ex1Z_gram_mulVec_rightVec1 :
    ((ex1Z 1 (9 / 10))ᵀ * ex1Z 1 (9 / 10)) *ᵥ ex1ZRightVec1 = ex1ZLam1 • ex1ZRightVec1 := by
  obtain ⟨h00, h01, h10, h11⟩ := ex1Z_gram_entries
  have hsum : ex1ZLam0 + ex1ZLam1 = 681 / 100 := by
    dsimp [ex1ZLam0, ex1ZLam1, ex1ZTrace]; ring
  have hlam0 : ex1ZLam0 = 2 + 2 * ex1ZSlope := by dsimp [ex1ZSlope]; ring
  have hlam1 : ex1ZLam1 = 481 / 100 - 2 * ex1ZSlope := by linarith
  have h1 : -2 * ex1ZSlope + 2 = -ex1ZLam1 * ex1ZSlope := by
    rw [hlam1]; linarith [ex1ZSlope_sq]
  ext i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  fin_cases i
  · rw [Fin.zero_eta, h00, h01, Pi.smul_apply, smul_eq_mul, ex1ZRightVec1_zero,
      ex1ZRightVec1_one]
    linear_combination (1 / Real.sqrt (1 + ex1ZSlope ^ 2)) * h1
  · rw [Fin.mk_one, h10, h11, Pi.smul_apply, smul_eq_mul, ex1ZRightVec1_zero,
      ex1ZRightVec1_one, hlam1]
    ring

private lemma ex1Z_vecMulVec_rightVecs_eq_one :
    Matrix.vecMulVec ex1ZRightVec0 ex1ZRightVec0 +
      Matrix.vecMulVec ex1ZRightVec1 ex1ZRightVec1 = 1 := by
  have hden : 0 < 1 + ex1ZSlope ^ 2 := by positivity
  have hsq : Real.sqrt (1 + ex1ZSlope ^ 2) ^ 2 = 1 + ex1ZSlope ^ 2 := Real.sq_sqrt hden.le
  have hrt : Real.sqrt (1 + ex1ZSlope ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr hden
  ext i j
  simp only [Matrix.add_apply, Matrix.vecMulVec_apply, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, ex1ZRightVec0_zero, ex1ZRightVec0_one,
      ex1ZRightVec1_zero, ex1ZRightVec1_one, Fin.isValue, one_ne_zero, zero_ne_one, ↓reduceIte] <;>
    · field_simp [hrt]; linarith [hsq]

private lemma mul_vecMulVec_self {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) :
    A * Matrix.vecMulVec v v = Matrix.vecMulVec (A *ᵥ v) v := by
  ext i j
  simp [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.sum_mul,
    mul_assoc]

private lemma frobenius_norm_sq_vecMulVec_fin_two {m : ℕ} (u : Fin m → ℝ) (v : Fin 2 → ℝ)
    (hv : dotProduct v v = 1) :
    (open scoped Matrix.Norms.Frobenius in ‖Matrix.vecMulVec u v‖ ^ 2) = l2NormSq u := by
  open scoped Matrix.Norms.Frobenius in
  rw [frobenius_norm_sq_eq_sum_l2NormSq_cols, Fin.sum_univ_two]
  have hcol : ∀ i : Fin 2, l2NormSq (fun k ↦ Matrix.vecMulVec u v k i) = l2NormSq u * v i ^ 2 :=
    fun i ↦ by
      rw [l2NormSq_def, l2NormSq_def]
      simp [Matrix.vecMulVec_apply, mul_pow, ← Finset.sum_mul]
  rw [hcol 0, hcol 1, ← mul_add]
  simpa [dotProduct, Fin.sum_univ_two, sq] using congrArg (l2NormSq u * ·) hv

/-- **Exact rank-`1` truncated SVD of `ex1Z 1 (9 / 10)`**:
`(ex1Z 1 (9 / 10)).truncatedSVD 1 = Matrix.vecMulVec (ex1Z 1 (9 / 10) *ᵥ ex1ZRightVec0)
ex1ZRightVec0`. -/
theorem ex1Z_truncatedSVD_one :
    (ex1Z 1 (9 / 10)).truncatedSVD 1 =
      Matrix.vecMulVec (ex1Z 1 (9 / 10) *ᵥ ex1ZRightVec0) ex1ZRightVec0 := by
  open scoped Matrix.Norms.Frobenius in
  let Z₀ := ex1Z 1 (9 / 10)
  let B := Matrix.vecMulVec (Z₀ *ᵥ ex1ZRightVec0) ex1ZRightVec0
  have hBrank : B.rank ≤ 1 := Matrix.rank_vecMulVec_le _ _
  have hsplit : Z₀ - B = Matrix.vecMulVec (Z₀ *ᵥ ex1ZRightVec1) ex1ZRightVec1 := by
    have hZ1 : Z₀ * (Matrix.vecMulVec ex1ZRightVec0 ex1ZRightVec0 +
        Matrix.vecMulVec ex1ZRightVec1 ex1ZRightVec1) = Z₀ := by
      rw [ex1Z_vecMulVec_rightVecs_eq_one, Matrix.mul_one]
    rw [Matrix.mul_add, mul_vecMulVec_self, mul_vecMulVec_self] at hZ1
    exact (eq_sub_of_add_eq' hZ1).symm
  have hBnorm : ‖Z₀ - B‖ ^ 2 = ex1ZLam1 := by
    rw [hsplit, frobenius_norm_sq_vecMulVec_fin_two _ _ ex1Z_rightVec_orthonormal.2.1]
    have hdot : l2NormSq (Z₀ *ᵥ ex1ZRightVec1) =
        dotProduct ex1ZRightVec1 ((Z₀ᵀ * Z₀) *ᵥ ex1ZRightVec1) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, l2NormSq_def,
        dotProduct]
      simp_rw [sq]
    rw [hdot, ex1Z_gram_mulVec_rightVec1, dotProduct_smul, ex1Z_rightVec_orthonormal.2.1,
      smul_eq_mul, mul_one]
  have hTnorm : ‖Z₀ - Z₀.truncatedSVD 1‖ ^ 2 = ex1ZLam1 := by
    rw [Z₀.frobenius_norm_sub_truncatedSVD_sq 1]
    have hfilt : (Finset.univ.filter
        (fun j : Fin (min (Fintype.card (Fin 2)) (Fintype.card (Fin (1 + 2 + 0)))) ↦
          1 ≤ (j : ℕ))) = {⟨1, by decide⟩} := by
      ext ⟨j, hj⟩; simp only [Fintype.card_fin] at hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      omega
    rw [hfilt, Finset.sum_singleton, Fin.val_mk, ex1Z_sq_singularValues.2]
  have hF : ‖Z₀ - B‖ ≤ ‖Z₀ - Z₀.truncatedSVD 1‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hBnorm.trans hTnorm.symm).le
  exact (PaperLib.Matrix.eq_truncatedSVD_of_rank_le_of_frobenius_norm_le Z₀ le_rfl
    ex1Z_singularValue_gap.2 hBrank hF).symm

/-- `leadingLeftSingularCols (ex1Z 1 (9 / 10)) 1` recovers `ex1ZLeftVec0` up to a sign
`ε ∈ {1, -1}`. -/
theorem ex1Z_leadingLeftSingularCols_one :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      (fun i ↦ leadingLeftSingularCols (ex1Z 1 (9 / 10)) 1 i 0) = ε • ex1ZLeftVec0 := by
  let Z₀ := ex1Z 1 (9 / 10)
  let D := Z₀.canonicalThinSVD
  have hD := Matrix.isOrderedThinSVD_canonicalThinSVD Z₀
  let idx0 : Fin (min (1 + 2 + 0) 2) := ⟨0, by decide⟩
  have hs0_sq : D.s idx0 ^ 2 = ex1ZLam0 := by
    rw [hD.singularValues_eq idx0, Fin.val_mk, ex1Z_sq_singularValues.1]
  have hs0_pos : 0 < D.s idx0 := by
    have hs_ge := hD.1.2.2.1 idx0; have hl0 := ex1ZLam_pos.1; nlinarith
  let w : Fin 2 → ℝ := fun j ↦ D.V j idx0
  have hw_eig : (Z₀ᵀ * Z₀) *ᵥ w = ex1ZLam0 • w := by
    simpa only [w, hs0_sq, D] using hD.1.transpose_mul_self_mulVec_col_V idx0
  have hw_row0 : 2 * w 0 + 2 * w 1 = ex1ZLam0 * w 0 := by
    have h0 := congrFun hw_eig 0
    obtain ⟨h00, h01, _, _⟩ := ex1Z_gram_entries
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h00, h01] at h0
    simpa using h0
  have hw1 : w 1 = ex1ZSlope * w 0 := by dsimp only [ex1ZSlope]; linarith
  have hw_norm : w 0 ^ 2 + w 1 ^ 2 = 1 := by
    have hdot := hD.1.dotProduct_col_V idx0 idx0
    simpa [w, dotProduct, Fin.sum_univ_two, ← sq] using hdot
  have hden : 0 < 1 + ex1ZSlope ^ 2 := by positivity
  have hsq : Real.sqrt (1 + ex1ZSlope ^ 2) ^ 2 = 1 + ex1ZSlope ^ 2 := Real.sq_sqrt hden.le
  have hrt : Real.sqrt (1 + ex1ZSlope ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr hden
  let ε : ℝ := w 0 * Real.sqrt (1 + ex1ZSlope ^ 2)
  have hε_sq : ε ^ 2 = 1 := by
    calc
      ε ^ 2 = w 0 ^ 2 * (Real.sqrt (1 + ex1ZSlope ^ 2) ^ 2) := by dsimp [ε]; ring
      _ = w 0 ^ 2 * (1 + ex1ZSlope ^ 2) := by rw [hsq]
      _ = w 0 ^ 2 + w 1 ^ 2 := by rw [hw1]; ring
      _ = 1 := hw_norm
  have hw_eq : w = ε • ex1ZRightVec0 := by
    ext j; fin_cases j
    · rw [Fin.zero_eta, Pi.smul_apply, smul_eq_mul, ex1ZRightVec0_zero]
      dsimp [ε]; field_simp [hrt]
    · rw [Fin.mk_one, hw1, Pi.smul_apply, smul_eq_mul, ex1ZRightVec0_one]
      dsimp [ε]; field_simp [hrt]
  have hu_eq : (fun i ↦ D.U i idx0) = ε • ex1ZLeftVec0 := by
    have hs0_eq : D.s idx0 = Real.sqrt ex1ZLam0 := by
      rw [← Real.sqrt_sq hs0_pos.le, hs0_sq]
    have hAv := hD.1.mulVec_col_V idx0
    change Z₀ *ᵥ w = D.s idx0 • (fun i ↦ D.U i idx0) at hAv
    rw [hw_eq, Matrix.mulVec_smul] at hAv
    ext i
    have hi := congrFun hAv i
    simp only [Pi.smul_apply, smul_eq_mul, ex1ZLeftVec0, hs0_eq] at hi ⊢
    have hrtL : Real.sqrt ex1ZLam0 ≠ 0 := Real.sqrt_ne_zero'.mpr ex1ZLam_pos.1
    field_simp [hrtL] at hi ⊢; linarith
  refine ⟨ε, sq_eq_one_iff.mp hε_sq, ?_⟩
  ext i
  rw [leadingLeftSingularCols_apply]
  split_ifs with hk
  · exact congrFun hu_eq i
  · exact absurd (by decide : ((0 : Fin 1) : ℕ) < min (1 + 2 + 0) 2) hk

private lemma ex1Z_leadingLeftSingularCols_proj :
    let V_ext := leadingLeftSingularCols (ex1Z 1 (9 / 10)) 1
    let V_x := extDecoderStateBlock V_ext
    V_x * V_xᵀ =
      (1 / ((1 + ex1ZSlope ^ 2) * ex1ZLam0)) •
        !![(1 : ℝ), (9 / 10 : ℝ) * ex1ZSlope;
          (9 / 10 : ℝ) * ex1ZSlope, (81 / 100 : ℝ) * ex1ZSlope ^ 2] := by
  obtain ⟨ε, hε, hcol⟩ := ex1Z_leadingLeftSingularCols_one
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hcol0 : extDecoderStateBlock (leadingLeftSingularCols (ex1Z 1 (9 / 10)) 1) 0 0 =
      ε * ((1 / Real.sqrt ex1ZLam0) * (1 / Real.sqrt (1 + ex1ZSlope ^ 2))) := by
    have h := congrFun hcol 1
    simp only [Pi.smul_apply, smul_eq_mul, ex1ZLeftVec0, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, ex1ZRightVec0_zero, ex1ZRightVec0_one] at h
    have hz10 : ex1Z 1 (9 / 10) 1 0 = 1 := rfl
    have hz11 : ex1Z 1 (9 / 10) 1 1 = 0 := rfl
    rw [hz10, hz11] at h
    rw [extDecoderStateBlock_apply]
    change leadingLeftSingularCols (ex1Z 1 (9 / 10)) 1 1 0 = _
    exact h.trans (by ring)
  have hcol1 : extDecoderStateBlock (leadingLeftSingularCols (ex1Z 1 (9 / 10)) 1) 1 0 =
      ε * ((1 / Real.sqrt ex1ZLam0) * (1 / Real.sqrt (1 + ex1ZSlope ^ 2)) *
        ((9 / 10 : ℝ) * ex1ZSlope)) := by
    have h := congrFun hcol 2
    simp only [Pi.smul_apply, smul_eq_mul, ex1ZLeftVec0, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, ex1ZRightVec0_zero, ex1ZRightVec0_one] at h
    have hz20 : ex1Z 1 (9 / 10) 2 0 = 0 := rfl
    have hz21 : ex1Z 1 (9 / 10) 2 1 = 9 / 10 := rfl
    rw [hz20, hz21] at h
    rw [extDecoderStateBlock_apply]
    change leadingLeftSingularCols (ex1Z 1 (9 / 10)) 1 2 0 = _
    exact h.trans (by ring)
  have hden1 : 0 < 1 + ex1ZSlope ^ 2 := by positivity
  have hden2 : 0 < ex1ZLam0 := ex1ZLam_pos.1
  have hsq1 : Real.sqrt (1 + ex1ZSlope ^ 2) ^ 2 = 1 + ex1ZSlope ^ 2 := Real.sq_sqrt hden1.le
  have hsq2 : Real.sqrt ex1ZLam0 ^ 2 = ex1ZLam0 := Real.sq_sqrt hden2.le
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_one, Matrix.smul_apply,
    smul_eq_mul]
  fin_cases i <;> fin_cases j <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      try rw [hcol0]
      try rw [hcol1]
      field_simp [Real.sqrt_ne_zero'.mpr hden1, Real.sqrt_ne_zero'.mpr hden2]
      ring_nf; rw [hε2, hsq1, hsq2]; ring

/-- Closed-form expression for the state-block error of `ex1Z 1 (9 / 10).truncatedSVD 1` and tight
numerical bounds matching `0.979 < stateErr < 0.981`. -/
theorem ex1Z_stateErr_bounds :
    open scoped Matrix.Norms.Frobenius in
    let stateErr :=
      ‖ex1S 1 (9 / 10) - extDecoderStateBlock ((ex1Z 1 (9 / 10)).truncatedSVD 1)‖
    stateErr = Real.sqrt (1 - (19 / 100 : ℝ) / (1 + ex1ZSlope ^ 2)) ∧
      (979 / 1000 : ℝ) < stateErr ∧ stateErr < 981 / 1000 := by
  open scoped Matrix.Norms.Frobenius in
  intro stateErr
  let Z₀ := ex1Z 1 (9 / 10)
  let S₀ := ex1S 1 (9 / 10)
  have hsplit : S₀ - extDecoderStateBlock (Z₀.truncatedSVD 1) =
      Matrix.vecMulVec (S₀ *ᵥ ex1ZRightVec1) ex1ZRightVec1 := by
    have hS1 : S₀ * (Matrix.vecMulVec ex1ZRightVec0 ex1ZRightVec0 +
        Matrix.vecMulVec ex1ZRightVec1 ex1ZRightVec1) = S₀ := by
      rw [ex1Z_vecMulVec_rightVecs_eq_one, Matrix.mul_one]
    rw [Matrix.mul_add, mul_vecMulVec_self, mul_vecMulVec_self] at hS1
    have hblock : extDecoderStateBlock (Matrix.vecMulVec (Z₀ *ᵥ ex1ZRightVec0) ex1ZRightVec0) =
        Matrix.vecMulVec (S₀ *ᵥ ex1ZRightVec0) ex1ZRightVec0 := by
      have hv : extState (Z₀ *ᵥ ex1ZRightVec0) = S₀ *ᵥ ex1ZRightVec0 := by
        rw [extState_mulVec, extDecoderStateBlock_ex1Z]
      ext i j
      simp only [extDecoderStateBlock_apply, Matrix.vecMulVec_apply]
      congr 1; rw [extState_def] at hv; exact congrFun hv i
    rw [ex1Z_truncatedSVD_one, hblock]
    exact (eq_sub_of_add_eq' hS1).symm
  have hden : 0 < 1 + ex1ZSlope ^ 2 := by positivity
  have hsqrt : Real.sqrt (1 + ex1ZSlope ^ 2) ^ 2 = 1 + ex1ZSlope ^ 2 := Real.sq_sqrt hden.le
  have hsq : stateErr ^ 2 = 1 - (19 / 100 : ℝ) / (1 + ex1ZSlope ^ 2) := by
    change ‖S₀ - extDecoderStateBlock (Z₀.truncatedSVD 1)‖ ^ 2 = _
    rw [hsplit, frobenius_norm_sq_vecMulVec_fin_two _ _ ex1Z_rightVec_orthonormal.2.1,
      l2NormSq_def, Fin.sum_univ_two]
    have hSv0 : (S₀ *ᵥ ex1ZRightVec1) 0 = ex1ZRightVec1 0 := by
      simp [S₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hSv1 : (S₀ *ᵥ ex1ZRightVec1) 1 = (9 / 10 : ℝ) * ex1ZRightVec1 1 := by
      simp [S₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hSv0, hSv1, ex1ZRightVec1_zero, ex1ZRightVec1_one]
    simp only [mul_div_assoc', div_pow, mul_pow, one_pow, neg_sq, hsqrt]
    field_simp [hden.ne']
    ring
  have hformula : stateErr = Real.sqrt (1 - (19 / 100 : ℝ) / (1 + ex1ZSlope ^ 2)) := by
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  obtain ⟨ht_lo, ht_hi⟩ := ex1ZSlope_bounds
  have ht2_lo : (1922 / 1000 : ℝ) ^ 2 < ex1ZSlope ^ 2 := by nlinarith only [ht_lo]
  have ht2_hi : ex1ZSlope ^ 2 < (1928 / 1000 : ℝ) ^ 2 := by nlinarith only [ht_lo, ht_hi]
  have hd_lo : (469 / 100 : ℝ) < 1 + ex1ZSlope ^ 2 := by linarith only [ht2_lo]
  have hd_hi : 1 + ex1ZSlope ^ 2 < (472 / 100 : ℝ) := by linarith only [ht2_hi]
  have hinv_lo : (19 / 100 : ℝ) / (472 / 100) < (19 / 100 : ℝ) / (1 + ex1ZSlope ^ 2) :=
    div_lt_div_of_pos_left (by norm_num) hden hd_hi
  have hinv_hi : (19 / 100 : ℝ) / (1 + ex1ZSlope ^ 2) < (19 / 100 : ℝ) / (469 / 100) :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num) hd_lo
  have hsq_lo : (979 / 1000 : ℝ) ^ 2 < stateErr ^ 2 := by linarith only [hsq, hinv_hi]
  have hsq_hi : stateErr ^ 2 < (981 / 1000 : ℝ) ^ 2 := by linarith only [hsq, hinv_lo]
  have hnn : 0 ≤ stateErr := norm_nonneg _
  exact ⟨hformula, by nlinarith only [hsq_lo, hnn], by nlinarith only [hsq_hi, hnn]⟩

/-- Tight numerical bounds on the state-block projection error
`projErr = ‖ex1S 1 (9 / 10) - V_x * (V_xᵀ * ex1S 1 (9 / 10))‖_F` where
`V_x = extDecoderStateBlock (leadingLeftSingularCols (ex1Z 1 (9 / 10)) 1)`:
`1.255 < projErr < 1.265`. -/
theorem ex1Z_stateProjErr_bounds :
    open scoped Matrix.Norms.Frobenius in
    let V_x := extDecoderStateBlock (leadingLeftSingularCols (ex1Z 1 (9 / 10)) 1)
    let projErr := ‖ex1S 1 (9 / 10) - V_x * (V_xᵀ * ex1S 1 (9 / 10))‖
    (1255 / 1000 : ℝ) < projErr ∧ projErr < 1265 / 1000 := by
  open scoped Matrix.Norms.Frobenius in
  intro V_x projErr
  let t := ex1ZSlope
  let D := (1 + t ^ 2) * ex1ZLam0
  have ht_lo : (1922 / 1000 : ℝ) < t := ex1ZSlope_bounds.1
  have ht_hi : t < (1928 / 1000 : ℝ) := ex1ZSlope_bounds.2
  have hlam0_eq : ex1ZLam0 = 2 + 2 * t := by dsimp [t, ex1ZSlope]; ring
  have hD_pos : 0 < D := mul_pos (by positivity) ex1ZLam_pos.1
  have ht2_lo : (369 / 100 : ℝ) < t ^ 2 := by nlinarith only [ht_lo]
  have ht2_hi : t ^ 2 < (372 / 100 : ℝ) := by nlinarith only [ht_lo, ht_hi]
  have hD_lo : (274 / 10 : ℝ) < D := by
    have h1 : (469 / 100 : ℝ) < 1 + t ^ 2 := by linarith only [ht2_lo]
    have h2 : (5844 / 1000 : ℝ) < ex1ZLam0 := by linarith only [hlam0_eq, ht_lo]
    dsimp [D]; nlinarith only [h1, h2]
  have hD_hi : D < (2765 / 100 : ℝ) := by
    have h1 : 1 + t ^ 2 < (472 / 100 : ℝ) := by linarith only [ht2_hi]
    have h2 : ex1ZLam0 < (5856 / 1000 : ℝ) := by linarith only [hlam0_eq, ht_hi]
    dsimp [D]; nlinarith only [h1, h2]
  let a2 : ℝ := 1 / D
  let b2 : ℝ := (81 / 100 : ℝ) * t ^ 2 / D
  have hVxx : V_x * V_xᵀ =
      !![a2, (9 / 10 : ℝ) * t / D; (9 / 10 : ℝ) * t / D, b2] := by
    rw [ex1Z_leadingLeftSingularCols_proj]
    ext i j; fin_cases i <;> fin_cases j <;> simp [a2, b2, D, t, mul_comm, div_eq_inv_mul]
  have hproj_sq : projErr ^ 2 =
      (1 - a2) ^ 2 + a2 * b2 + (81 / 100 : ℝ) * (a2 * b2 + (1 - b2) ^ 2) := by
    change ‖ex1S 1 (9 / 10) - V_x * (V_xᵀ * ex1S 1 (9 / 10))‖ ^ 2 = _
    rw [← Matrix.mul_assoc, hVxx, frobenius_norm_sq_eq_sum_l2NormSq_cols, Fin.sum_univ_two,
      l2NormSq_def, l2NormSq_def, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Matrix.sub_apply, Matrix.mul_apply, ex1S, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply, mul_zero, mul_one, add_zero,
      zero_add]
    have hab : ((9 / 10 : ℝ) * t / D) ^ 2 = a2 * b2 := by
      dsimp [a2, b2]; field_simp [hD_pos.ne']; ring
    have h1 : (1 - a2) ^ 2 + (-((9 / 10 : ℝ) * t / D)) ^ 2 = (1 - a2) ^ 2 + a2 * b2 := by
      rw [neg_sq, hab]
    have h2 : (-((9 / 10 : ℝ) * t / D * (9 / 10))) ^ 2 + (9 / 10 - b2 * (9 / 10)) ^ 2 =
        (81 / 100 : ℝ) * (a2 * b2 + (1 - b2) ^ 2) := by
      calc
        (-((9 / 10 : ℝ) * t / D * (9 / 10))) ^ 2 + (9 / 10 - b2 * (9 / 10)) ^ 2
            = (81 / 100 : ℝ) * (((9 / 10 : ℝ) * t / D) ^ 2 + (1 - b2) ^ 2) := by ring
        _ = (81 / 100 : ℝ) * (a2 * b2 + (1 - b2) ^ 2) := by rw [hab]
    linarith only [h1, h2]
  have ha2_lo : (361 / 10000 : ℝ) < a2 := by
    dsimp [a2]; exact (div_lt_div_of_pos_left one_pos hD_pos hD_hi).trans_le' (by norm_num)
  have ha2_hi : a2 < (365 / 10000 : ℝ) := by
    dsimp [a2]; exact (div_lt_div_of_pos_left one_pos (by norm_num) hD_lo).trans_le (by norm_num)
  have hb2_lo : (108 / 1000 : ℝ) < b2 := by
    dsimp [b2]; rw [lt_div_iff₀ hD_pos]; nlinarith only [ht2_lo, hD_hi]
  have hb2_hi : b2 < (110 / 1000 : ℝ) := by
    dsimp [b2]; rw [div_lt_iff₀ hD_pos]; nlinarith only [ht2_hi, hD_lo]
  have h1a_lo : (9635 / 10000 : ℝ) < 1 - a2 := by linarith only [ha2_hi]
  have h1a_hi : 1 - a2 < (9639 / 10000 : ℝ) := by linarith only [ha2_lo]
  have h1b_lo : (890 / 1000 : ℝ) < 1 - b2 := by linarith only [hb2_hi]
  have h1b_hi : 1 - b2 < (892 / 1000 : ℝ) := by linarith only [hb2_lo]
  have hsq1_lo : (9283 / 10000 : ℝ) < (1 - a2) ^ 2 := by nlinarith only [h1a_lo]
  have hsq1_hi : (1 - a2) ^ 2 < (9292 / 10000 : ℝ) := by nlinarith only [h1a_lo, h1a_hi]
  have hsq2_lo : (7921 / 10000 : ℝ) < (1 - b2) ^ 2 := by nlinarith only [h1b_lo]
  have hsq2_hi : (1 - b2) ^ 2 < (7957 / 10000 : ℝ) := by nlinarith only [h1b_lo, h1b_hi]
  have hab_lo : (38 / 10000 : ℝ) < a2 * b2 := by nlinarith only [ha2_lo, hb2_lo]
  have hab_hi : a2 * b2 < (41 / 10000 : ℝ) := by
    nlinarith only [ha2_lo, ha2_hi, hb2_lo, hb2_hi]
  have hproj_lo : (1255 / 1000 : ℝ) ^ 2 < projErr ^ 2 := by
    linarith only [hproj_sq, hsq1_lo, hsq2_lo, hab_lo]
  have hproj_hi : projErr ^ 2 < (1265 / 1000 : ℝ) ^ 2 := by
    linarith only [hproj_sq, hsq1_hi, hsq2_hi, hab_hi]
  have hnn : 0 ≤ projErr := norm_nonneg _
  exact ⟨by nlinarith only [hproj_lo, hnn], by nlinarith only [hproj_hi, hnn]⟩

/-- **Complete Example 1 comparison**: for `α = 1`, `β = 0.9`, `r = 1`, with
`V_ext = leadingLeftSingularCols (ex1Z 1 (9 / 10)) 1` and `V_x = extDecoderStateBlock V_ext`:
1. The optimal rank-`1` state error is `9 / 10`.
2. The state-block error `stateErr = ‖S₀ - extDecoderStateBlock (Z₀.truncatedSVD 1)‖_F` satisfies
   `0.979 < stateErr < 0.981` and matches the linear-decoder reconstruction loss with `(V_ext,
   fun z ↦ V_extᵀ *ᵥ z)`.
3. The state-block projection error `projErr = ‖S₀ - V_x * (V_xᵀ * S₀)‖_F` satisfies
   `1.255 < projErr < 1.265` and equals `√(∑ i, l2NormSq (x_i - V_x *ᵥ (V_xᵀ *ᵥ x_i)))`.
4. Strictly `0.9 < stateErr < projErr`, and `0.9 = σ₁(S₀) < σ₁(Z₀) < σ₀(S₀) = 1 < σ₀(Z₀)`.
-/
theorem ex1_comparison :
    open scoped Matrix.Norms.Frobenius in
    let S₀ := ex1S 1 (9 / 10)
    let Z₀ := ex1Z 1 (9 / 10)
    let V_ext := leadingLeftSingularCols Z₀ 1
    let V_x := extDecoderStateBlock V_ext
    let stateErr := ‖S₀ - extDecoderStateBlock (Z₀.truncatedSVD 1)‖
    let projErr := ‖S₀ - V_x * (V_xᵀ * S₀)‖
    ‖S₀ - S₀.truncatedSVD 1‖ = 9 / 10 ∧
      stateErr = Real.sqrt (∑ i : Fin 2,
        l2NormSq ((fun k ↦ S₀ k i) - V_x *ᵥ (V_extᵀ *ᵥ (fun k ↦ Z₀ k i)))) ∧
      projErr = Real.sqrt (∑ i : Fin 2,
        l2NormSq ((fun k ↦ S₀ k i) - V_x *ᵥ (V_xᵀ *ᵥ (fun k ↦ S₀ k i)))) ∧
      (979 / 1000 : ℝ) < stateErr ∧ stateErr < 981 / 1000 ∧
      (1255 / 1000 : ℝ) < projErr ∧ projErr < 1265 / 1000 ∧
      (9 / 10 : ℝ) < stateErr ∧ stateErr < projErr ∧
      (Matrix.toEuclideanLin S₀).singularValues 1 <
        (Matrix.toEuclideanLin Z₀).singularValues 1 ∧
      (Matrix.toEuclideanLin Z₀).singularValues 1 <
        (Matrix.toEuclideanLin S₀).singularValues 0 ∧
      (Matrix.toEuclideanLin S₀).singularValues 0 <
        (Matrix.toEuclideanLin Z₀).singularValues 0 := by
  open scoped Matrix.Norms.Frobenius in
  intro S₀ Z₀ V_ext V_x stateErr projErr
  have hS := ex1S_best_rank1_frobenius
  obtain ⟨_, hst_lo, hst_hi⟩ := ex1Z_stateErr_bounds
  obtain ⟨hpr_lo, hpr_hi⟩ := ex1Z_stateProjErr_bounds
  have hstate_eq : extDecoderStateBlock (Z₀.truncatedSVD 1) = V_x * (V_extᵀ * Z₀) := by
    obtain ⟨ε, hε, hcol⟩ := ex1Z_leadingLeftSingularCols_one
    have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
    have hVVt : V_ext * V_extᵀ = Matrix.vecMulVec ex1ZLeftVec0 ex1ZLeftVec0 := by
      ext i j
      have hVi : V_ext i 0 = ε * ex1ZLeftVec0 i := congrFun hcol i
      have hVj : V_ext j 0 = ε * ex1ZLeftVec0 j := congrFun hcol j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_one, hVi, hVj,
        Matrix.vecMulVec_apply]
      linear_combination (ex1ZLeftVec0 i * ex1ZLeftVec0 j) * hε2
    have hZ_proj : V_ext * (V_extᵀ * Z₀) = Z₀.truncatedSVD 1 := by
      rw [ex1Z_truncatedSVD_one, ← Matrix.mul_assoc, hVVt]
      have hG0 : Z₀ᵀ *ᵥ (Z₀ *ᵥ ex1ZRightVec0) = ex1ZLam0 • ex1ZRightVec0 := by
        rw [Matrix.mulVec_mulVec]; exact ex1Z_gram_mulVec_rightVec0
      have hZ0T : Z₀ᵀ *ᵥ ex1ZLeftVec0 = Real.sqrt ex1ZLam0 • ex1ZRightVec0 := by
        rw [ex1ZLeftVec0, Matrix.mulVec_smul, hG0, smul_smul]
        have hsqrt : Real.sqrt ex1ZLam0 ≠ 0 := Real.sqrt_ne_zero'.mpr ex1ZLam_pos.1
        have hsq : Real.sqrt ex1ZLam0 ^ 2 = ex1ZLam0 := Real.sq_sqrt ex1ZLam_pos.1.le
        congr 1; field_simp [hsqrt]; linarith [hsq]
      ext i j
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply]
      have hrow : ∑ k : Fin (1 + 2 + 0), ex1ZLeftVec0 i * ex1ZLeftVec0 k * Z₀ k j =
          ex1ZLeftVec0 i * (Z₀ᵀ *ᵥ ex1ZLeftVec0) j := by
        rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Matrix.transpose_apply]
        ring
      rw [hrow, hZ0T]
      dsimp only [ex1ZLeftVec0]
      simp only [Pi.smul_apply, smul_eq_mul]
      have hsqrt : Real.sqrt ex1ZLam0 ≠ 0 := Real.sqrt_ne_zero'.mpr ex1ZLam_pos.1
      field_simp [hsqrt]
    rw [← hZ_proj]
    ext i j; simp only [extDecoderStateBlock_apply, Matrix.mul_apply]; rfl
  have hstate_sqrt : stateErr = Real.sqrt (∑ i : Fin 2,
      l2NormSq ((fun k ↦ S₀ k i) - V_x *ᵥ (V_extᵀ *ᵥ (fun k ↦ Z₀ k i)))) := by
    change ‖S₀ - extDecoderStateBlock (Z₀.truncatedSVD 1)‖ = _
    rw [hstate_eq, ← Real.sqrt_sq (norm_nonneg _), frobenius_norm_sq_eq_sum_l2NormSq_cols]
    rfl
  have hproj_sqrt : projErr = Real.sqrt (∑ i : Fin 2,
      l2NormSq ((fun k ↦ S₀ k i) - V_x *ᵥ (V_xᵀ *ᵥ (fun k ↦ S₀ k i)))) := by
    change ‖S₀ - V_x * (V_xᵀ * S₀)‖ = _
    rw [← Real.sqrt_sq (norm_nonneg _), ← linearDecoderLoss_linearEncoder_eq_frobenius_norm_sq,
      linearDecoderLoss_def]
  have hsvS := ex1S_singularValues (α := (1 : ℝ)) (β := 9 / 10) (by norm_num) (by norm_num)
  have hS0 : (Matrix.toEuclideanLin S₀).singularValues 0 = 1 := by
    change (Matrix.toEuclideanLin (ex1S 1 (9 / 10))).singularValues 0 = 1
    rw [hsvS]; simp
  have hS1 : (Matrix.toEuclideanLin S₀).singularValues 1 = 9 / 10 := by
    change (Matrix.toEuclideanLin (ex1S 1 (9 / 10))).singularValues 1 = 9 / 10
    rw [hsvS]; simp
  obtain ⟨hZ0sq, hZ1sq⟩ := ex1Z_sq_singularValues
  obtain ⟨hdisc_lo, hdisc_hi⟩ := ex1ZDiscrim_bounds
  have hlam0_gt1 : (1 : ℝ) < ex1ZLam0 := by dsimp [ex1ZLam0, ex1ZTrace]; linarith [hdisc_lo]
  have hlam1_bounds : (81 / 100 : ℝ) < ex1ZLam1 ∧ ex1ZLam1 < 1 := by
    dsimp [ex1ZLam1, ex1ZTrace]; exact ⟨by linarith [hdisc_hi], by linarith [hdisc_lo]⟩
  have hZ1_gt : (9 / 10 : ℝ) < (Matrix.toEuclideanLin Z₀).singularValues 1 := by
    have hsq : (9 / 10 : ℝ) ^ 2 < (Matrix.toEuclideanLin Z₀).singularValues 1 ^ 2 := by
      rw [hZ1sq]; linarith [hlam1_bounds.1]
    nlinarith [(Matrix.toEuclideanLin Z₀).singularValues_nonneg 1]
  have hZ1_lt : (Matrix.toEuclideanLin Z₀).singularValues 1 < 1 := by
    have hsq : (Matrix.toEuclideanLin Z₀).singularValues 1 ^ 2 < 1 ^ 2 := by
      rw [hZ1sq]; linarith [hlam1_bounds.2]
    nlinarith [(Matrix.toEuclideanLin Z₀).singularValues_nonneg 1]
  have hZ0_gt : (1 : ℝ) < (Matrix.toEuclideanLin Z₀).singularValues 0 := by
    have hsq : (1 : ℝ) ^ 2 < (Matrix.toEuclideanLin Z₀).singularValues 0 ^ 2 := by
      rw [hZ0sq]; linarith [hlam0_gt1]
    nlinarith [(Matrix.toEuclideanLin Z₀).singularValues_nonneg 0]
  refine ⟨hS, hstate_sqrt, hproj_sqrt, hst_lo, hst_hi, hpr_lo, hpr_hi, by linarith,
    by linarith, ?_, ?_, ?_⟩
  · rwa [hS1]
  · rwa [hS0]
  · rwa [hS0]

end ExampleOne

end Papers.arxiv_2501_03853
