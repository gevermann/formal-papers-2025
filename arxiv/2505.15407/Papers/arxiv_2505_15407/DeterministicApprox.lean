module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naiqi Li, Yuqiu Xie, Peiyuan Liu, Tao Dai,
   Yong Jiang, Shu-Tao Xia, "Efficient Differentiable Approximation of Generalized Low-rank
   Regularization", arXiv:2505.15407 (v1), https://arxiv.org/abs/2505.15407. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Analysis.Matrix.SchattenNorm
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.NumericalAnalysis.LinearAlgebra.BenIsrael
public import PaperLib.NumericalAnalysis.LinearAlgebra.LowRankPreconditioning
public import PaperLib.NumericalAnalysis.LinearAlgebra.NewtonSchulzSqrt.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Analysis.Matrix.Normed
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Deterministic Iterative Subroutines for Pseudo-Inverse and Matrix Square Root

Formalizes the deterministic matrix-analytic foundations and iterative subroutines of
Li, Xie, Liu, Dai, Jiang, and Xia (*Efficient Differentiable Approximation of Generalized
Low-rank Regularization*, `arXiv:2505.15407v1`):

1. **Singular values, Schatten power sums, and generalized LRR objective**:
   `singularValue`, `smallestPosSingularValue`, `schattenPowSum`, and `generalizedLRR`
   (`\sum_{i=1}^r h(\sigma_i(S))`).
2. **Iterative pseudo-inverse and column-space projection**:
   `rangeProj`, `approxPinverse`, `approxProject` (Algorithm 2), convergence (`prop_inv`),
   quantitative Ben-Israel–Cohen error bound (`the_conv_inv`), and Schatten-`p` sandwich
   (`coro_convg_inv`).
3. **Coupled Newton–Schulz matrix square root and powers**:
   `approxSqrt`, `approxRoot` (Algorithm 3), convergence (`prop_droot`), repaired `O(2^{-k})`
   operator-norm bound (`the_conv_root`), and Schatten-`p` sandwich (`coro_convg_root`).

## Main declarations

- `Papers.arxiv_2505_15407.singularValue`,
  `Papers.arxiv_2505_15407.smallestPosSingularValue`,
  `Papers.arxiv_2505_15407.schattenPowSum`,
  `Papers.arxiv_2505_15407.generalizedLRR`
- `Papers.arxiv_2505_15407.rangeProj`,
  `Papers.arxiv_2505_15407.approxPinverse`,
  `Papers.arxiv_2505_15407.approxProject`,
  `Papers.arxiv_2505_15407.prop_inv`,
  `Papers.arxiv_2505_15407.the_conv_inv`,
  `Papers.arxiv_2505_15407.coro_convg_inv`
- `Papers.arxiv_2505_15407.approxSqrt`,
  `Papers.arxiv_2505_15407.approxRoot`,
  `Papers.arxiv_2505_15407.prop_droot`,
  `Papers.arxiv_2505_15407.the_conv_root`,
  `Papers.arxiv_2505_15407.the_conv_root_pow`,
  `Papers.arxiv_2505_15407.coro_convg_root`,
  `Papers.arxiv_2505_15407.coro_convg_root_pow`
-/

@[expose] public section

open Filter Finset
open scoped Matrix ComplexOrder MatrixOrder InnerProductSpace Topology

namespace Papers.arxiv_2505_15407

/-! ### 1. Singular Values, Schatten Power Sums, and Generalized LRR -/

section SingularValues

/-- The `(i + 1)`-th largest singular value `σ_{i+1}(S)` of a real matrix `S` (0-indexed). -/
noncomputable def singularValue {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) (i : ℕ) : ℝ :=
  S.toEuclideanLin.singularValues i

/-- Definitional expansion of `singularValue`. -/
theorem singularValue_def {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) (i : ℕ) :
    singularValue S i = S.toEuclideanLin.singularValues i :=
  rfl

/-- Every singular value of a real matrix is nonnegative. -/
@[simp]
theorem singularValue_nonneg {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) (i : ℕ) :
    0 ≤ singularValue S i :=
  S.toEuclideanLin.singularValues_nonneg i

/-- Singular values are ordered nonincreasingly: `i ≤ j → σ_{j+1}(S) ≤ σ_{i+1}(S)`. -/
theorem singularValue_antitone {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) :
    Antitone (singularValue S) :=
  S.toEuclideanLin.singularValues_antitone

/-- A singular value `singularValue S i` is strictly positive iff `i < S.rank`. -/
theorem singularValue_pos_iff_lt_rank {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) (i : ℕ) :
    0 < singularValue S i ↔ i < S.rank := by
  rw [singularValue_def, S.rank_eq_finrank_range_toEuclideanLin]
  exact S.toEuclideanLin.singularValues_pos_iff_lt_finrank_range

/-- A singular value `singularValue S i` vanishes iff `S.rank ≤ i`. -/
theorem singularValue_eq_zero_iff_le_rank {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) (i : ℕ) :
    singularValue S i = 0 ↔ S.rank ≤ i := by
  rw [singularValue_def, S.rank_eq_finrank_range_toEuclideanLin]
  exact S.toEuclideanLin.singularValues_eq_zero_iff_le_finrank_range

/-- All singular values of the zero matrix vanish. -/
@[simp]
theorem singularValue_zero (m n i : ℕ) :
    singularValue (0 : Matrix (Fin m) (Fin n) ℝ) i = 0 := by
  simp [singularValue_def]

open scoped Matrix.Norms.L2Operator in
/-- The leading singular value `singularValue S 0` equals the Euclidean spectral operator norm
`‖S‖`. -/
theorem singularValue_zero_eq_l2_opNorm {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) :
    singularValue S 0 = ‖S‖ := by
  rw [singularValue_def, ← LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero,
    S.l2_opNorm_def]
  rfl

private lemma rank_eq_zero_iff_eq_zero {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) :
    S.rank = 0 ↔ S = 0 := by
  open scoped Matrix.Norms.L2Operator in
  rw [← Nat.le_zero, ← singularValue_eq_zero_iff_le_rank S 0, singularValue_zero_eq_l2_opNorm,
    norm_eq_zero]

open scoped Matrix.Norms.L2Operator in
/-- For a nonzero matrix `S`, `0 < singularValue S 0`. -/
theorem singularValue_zero_pos_of_ne_zero {m n : ℕ} {S : Matrix (Fin m) (Fin n) ℝ}
    (hS : S ≠ 0) : 0 < singularValue S 0 := by
  rw [singularValue_zero_eq_l2_opNorm]
  exact norm_pos_iff.mpr hS

/-- Smallest positive singular value `σ_r(S)` of `S` (returning `0` when `S = 0`). -/
noncomputable def smallestPosSingularValue {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  if 0 < S.rank then singularValue S (S.rank - 1) else 0

/-- Definitional expansion of `smallestPosSingularValue`. -/
theorem smallestPosSingularValue_def {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) :
    smallestPosSingularValue S = if 0 < S.rank then singularValue S (S.rank - 1) else 0 :=
  rfl

/-- For a nonzero matrix `S`, `0 < smallestPosSingularValue S`. -/
theorem smallestPosSingularValue_pos_of_ne_zero {m n : ℕ} {S : Matrix (Fin m) (Fin n) ℝ}
    (hS : S ≠ 0) : 0 < smallestPosSingularValue S := by
  have hr : 0 < S.rank :=
    Nat.pos_of_ne_zero (fun h ↦ hS ((rank_eq_zero_iff_eq_zero S).mp h))
  rw [smallestPosSingularValue_def, ite_eq_left hr, singularValue_pos_iff_lt_rank]
  omega

/-- Every positive singular value `singularValue S i` (`i < S.rank`) is at least
`smallestPosSingularValue S`. -/
theorem smallestPosSingularValue_le_singularValue {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ)
    {i : ℕ} (hi : i < S.rank) : smallestPosSingularValue S ≤ singularValue S i := by
  have hr : 0 < S.rank := Nat.zero_lt_of_lt hi
  rw [smallestPosSingularValue_def, ite_eq_left hr]
  exact singularValue_antitone S (by omega)

/-- For a nonzero matrix `S`, `smallestPosSingularValue S ≤ singularValue S 0`. -/
theorem smallestPosSingularValue_le_singularValue_zero {m n : ℕ} {S : Matrix (Fin m) (Fin n) ℝ}
    (hS : S ≠ 0) : smallestPosSingularValue S ≤ singularValue S 0 :=
  smallestPosSingularValue_le_singularValue S
    (Nat.pos_of_ne_zero (fun h ↦ hS ((rank_eq_zero_iff_eq_zero S).mp h)))

/-- Sum of `p`-th powers of the positive singular values of `S`:
`schattenPowSum S p = ∑ i : Fin S.rank, (singularValue S i) ^ p`.
This equals `S.rank` at `p = 0` and `(Matrix.schattenNorm p S) ^ p` for `0 < p`. -/
noncomputable def schattenPowSum {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) (p : ℕ) : ℝ :=
  ∑ i : Fin S.rank, singularValue S i ^ p

/-- Definitional expansion of `schattenPowSum`. -/
theorem schattenPowSum_def {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) (p : ℕ) :
    schattenPowSum S p = ∑ i : Fin S.rank, singularValue S i ^ p :=
  rfl

/-- `schattenPowSum S p` is always nonnegative. -/
@[simp]
theorem schattenPowSum_nonneg {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) (p : ℕ) :
    0 ≤ schattenPowSum S p :=
  Finset.sum_nonneg fun i _ ↦ pow_nonneg (singularValue_nonneg S i) p

/-- For a nonzero matrix `S` and any `p : ℕ`, `0 < schattenPowSum S p`. -/
theorem schattenPowSum_pos_of_ne_zero {m n : ℕ} {S : Matrix (Fin m) (Fin n) ℝ}
    (hS : S ≠ 0) (p : ℕ) : 0 < schattenPowSum S p := by
  have hr : 0 < S.rank :=
    Nat.pos_of_ne_zero (fun h ↦ hS ((rank_eq_zero_iff_eq_zero S).mp h))
  rw [schattenPowSum_def]
  refine Finset.sum_pos' (fun i _ ↦ pow_nonneg (singularValue_nonneg S i) p)
    ⟨⟨0, hr⟩, Finset.mem_univ _, ?_⟩
  exact pow_pos ((singularValue_pos_iff_lt_rank S 0).mpr hr) p

/-- At `p = 0`, `schattenPowSum S 0` equals the matrix rank `(S.rank : ℝ)`. -/
@[simp]
theorem schattenPowSum_zero_exp {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) :
    schattenPowSum S 0 = (S.rank : ℝ) := by
  simp [schattenPowSum_def]

/-- For positive integers `p`, `schattenPowSum S p` equals `(Matrix.schattenNorm p S) ^ p`. -/
theorem schattenPowSum_eq_schattenNorm_pow {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ)
    {p : ℕ} (hp : 0 < p) :
    schattenPowSum S p = Matrix.schattenNorm (p : ℝ) S ^ p := by
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hr_le : S.rank ≤ n := by
    simpa only [Fintype.card_fin] using S.rank_le_card_width
  have hsum :
      ∑ i : Fin n, singularValue S i ^ p = ∑ i : Fin S.rank, singularValue S i ^ p := by
    rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < S.rank)
      (Finset.subset_univ _)]
    · refine Finset.sum_bij (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun a _ b _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun j _ ↦ ⟨Fin.castLE hr_le j,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, Fin.ext rfl⟩)
        (fun _ _ ↦ rfl)
    · intro i _ hi
      have hge : S.rank ≤ i := by simpa only [Finset.mem_filter, Finset.mem_univ, true_and,
        not_lt] using hi
      have h0 : singularValue S i = 0 := (singularValue_eq_zero_iff_le_rank S i).mpr hge
      simp [h0, hp.ne']
  rw [Matrix.schattenNorm_def]
  have hnn : 0 ≤ ∑ i : Fin (Fintype.card (Fin n)),
      (S.toEuclideanLin.singularValues i) ^ (p : ℝ) :=
    Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (S.toEuclideanLin.singularValues_nonneg i) _
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnn, one_div_mul_cancel hpR.ne', Real.rpow_one]
  have hrhs : (∑ i : Fin (Fintype.card (Fin n)),
      (S.toEuclideanLin.singularValues i) ^ (p : ℝ)) =
      ∑ i : Fin n, singularValue S i ^ p :=
    Fintype.sum_equiv (finCongr (Fintype.card_fin n)) _ _ fun i ↦ by simp [singularValue_def]
  rw [hrhs, hsum, schattenPowSum_def]

/-- At `p = 1`, `schattenPowSum S 1` equals the nuclear norm `Matrix.schattenNorm 1 S`. -/
@[simp]
theorem schattenPowSum_one_exp {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) :
    schattenPowSum S 1 = Matrix.schattenNorm 1 S := by
  simpa only [Nat.cast_one, pow_one] using schattenPowSum_eq_schattenNorm_pow S zero_lt_one

/-- Generalized low-rank regularization objective:
`generalizedLRR h S = ∑ i : Fin S.rank, h (singularValue S i)`. -/
noncomputable def generalizedLRR {m n : ℕ} (h : ℝ → ℝ) (S : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin S.rank, h (singularValue S i)

/-- Definitional expansion of `generalizedLRR`. -/
theorem generalizedLRR_def {m n : ℕ} (h : ℝ → ℝ) (S : Matrix (Fin m) (Fin n) ℝ) :
    generalizedLRR h S = ∑ i : Fin S.rank, h (singularValue S i) :=
  rfl

/-- Generalized low-rank regularization of the zero matrix vanishes. -/
@[simp]
theorem generalizedLRR_zero_matrix {m n : ℕ} (h : ℝ → ℝ) :
    generalizedLRR h (0 : Matrix (Fin m) (Fin n) ℝ) = 0 := by
  simp [generalizedLRR_def]

end SingularValues

/-! ### 2. Iterative Matrix Pseudo-Inverse and Column-Space Projection -/

section PseudoInverseApprox

private lemma inner_toEuclideanLin_self {ι κ : ℕ} (A : Matrix (Fin κ) (Fin ι) ℝ)
    (y : EuclideanSpace ℝ (Fin ι)) :
    ⟪A.toEuclideanLin y, A.toEuclideanLin y⟫_ℝ = ⟪y, (Aᴴ * A).toEuclideanLin y⟫_ℝ := by
  rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]

/-- Exact orthogonal projection onto the column space of `S`:
`rangeProj S u = (S * S.pinv).toEuclideanLin u`. -/
noncomputable def rangeProj {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  (S * S.pinv).toEuclideanLin u

/-- Definitional expansion of `rangeProj`. -/
theorem rangeProj_def {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) (u : EuclideanSpace ℝ (Fin m)) :
    rangeProj S u = (S * S.pinv).toEuclideanLin u :=
  rfl

/-- `rangeProj S` is symmetric and idempotent:
`⟪rangeProj S u, rangeProj S u⟫ = ⟪u, rangeProj S u⟫`. -/
theorem inner_rangeProj_self {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin m)) :
    ⟪rangeProj S u, rangeProj S u⟫_ℝ = ⟪u, rangeProj S u⟫_ℝ := by
  have hherm : (S * S.pinv).IsHermitian := Matrix.isHermitian_mul_pinv S
  have hidem : (S * S.pinv) * (S * S.pinv) = S * S.pinv :=
    (Matrix.isMoorePenroseInverse_pinv S).isInnerInverse.isIdempotentElem_mul_left
  rw [rangeProj_def, inner_toEuclideanLin_self, hherm.eq, hidem]

/-- Iterative Ben-Israel–Cohen matrix pseudo-inverse sequence:
`S_0 = α • Sᵀ` and `S_{k+1} = S_k * (2 • 1 - S * S_k) = 2 • S_k - S_k * S * S_k`. -/
noncomputable def approxPinverse {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) (α : ℝ) (k : ℕ) :
    Matrix (Fin n) (Fin m) ℝ :=
  Matrix.benIsraelIter S α k

/-- Definitional expansion of `approxPinverse`. -/
theorem approxPinverse_def {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) (α : ℝ) (k : ℕ) :
    approxPinverse S α k = Matrix.benIsraelIter S α k :=
  rfl

/-- Initial iterate of `approxPinverse`: `approxPinverse S α 0 = α • Sᵀ`. -/
@[simp]
theorem approxPinverse_zero {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) (α : ℝ) :
    approxPinverse S α 0 = α • Sᵀ := by
  simp [approxPinverse_def, Matrix.benIsraelIter_zero]

/-- Recursive update of `approxPinverse`:
`approxPinverse S α (k + 1) = 2 • approxPinverse S α k - approxPinverse S α k * S * ...`. -/
@[simp]
theorem approxPinverse_succ {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) (α : ℝ) (k : ℕ) :
    approxPinverse S α (k + 1) =
      (2 : ℝ) • approxPinverse S α k - approxPinverse S α k * S * approxPinverse S α k := by
  rw [approxPinverse_def, Matrix.benIsraelIter_succ, Matrix.benIsraelStep_def, two_smul,
    Matrix.mul_sub, Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc]
  simp only [two_smul, approxPinverse_def]

/-- **Algorithm 2 (`ApproxProject`)**: differentiable approximation of column-space projection
`approxProject S u α k₁ = (S * approxPinverse S α k₁).toEuclideanLin u`. -/
noncomputable def approxProject {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (α : ℝ) (k₁ : ℕ) : EuclideanSpace ℝ (Fin m) :=
  (S * approxPinverse S α k₁).toEuclideanLin u

/-- Definitional expansion of `approxProject`. -/
theorem approxProject_def {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (α : ℝ) (k₁ : ℕ) :
    approxProject S u α k₁ = (S * approxPinverse S α k₁).toEuclideanLin u :=
  rfl

open scoped Matrix.Norms.L2Operator in
/-- **Proposition 1 (`prop:inv`)**: for any `S : Matrix (Fin m) (Fin n) ℝ` and `α > 0` with
`α * singularValue S 0 ^ 2 < 2`, `approxPinverse S α k` converges to `S.pinv` as `k → ∞`. -/
theorem prop_inv {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) {α : ℝ} (hα : 0 < α)
    (hαS : α * singularValue S 0 ^ 2 < 2) :
    Tendsto (approxPinverse S α) atTop (𝓝 S.pinv) := by
  rw [singularValue_zero_eq_l2_opNorm] at hαS
  exact Matrix.tendsto_benIsraelIter_pinv S hα hαS

open scoped Matrix.Norms.L2Operator in
/-- Division form of Proposition 1 (`prop:inv`) when `S ≠ 0` and
`0 < α < 2 / singularValue S 0 ^ 2`. -/
theorem prop_inv_of_lt_div {m n : ℕ} {S : Matrix (Fin m) (Fin n) ℝ} (hS : S ≠ 0) {α : ℝ}
    (hα : 0 < α) (hαS : α < 2 / singularValue S 0 ^ 2) :
    Tendsto (approxPinverse S α) atTop (𝓝 S.pinv) := by
  have hpos : 0 < singularValue S 0 ^ 2 := sq_pos_of_pos (singularValue_zero_pos_of_ne_zero hS)
  exact prop_inv S hα ((lt_div_iff₀ hpos).mp hαS)

open scoped Matrix.Norms.L2Operator in
/-- Convergence of `approxProject S u α k₁` to `rangeProj S u` as `k₁ → ∞`. -/
theorem tendsto_approxProject {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin m)) {α : ℝ} (hα : 0 < α)
    (hαS : α * singularValue S 0 ^ 2 < 2) :
    Tendsto (approxProject S u α) atTop (𝓝 (rangeProj S u)) := by
  have hpinv : Tendsto (approxPinverse S α) atTop (𝓝 S.pinv) := prop_inv S hα hαS
  have hmul : Tendsto (fun k ↦ S * approxPinverse S α k) atTop (𝓝 (S * S.pinv)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero] at hpinv ⊢
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (by simpa only [mul_zero] using hpinv.const_mul ‖S‖)
    rw [← Matrix.mul_sub]
    exact Matrix.l2_opNorm_mul S (approxPinverse S α k - S.pinv)
  have heval : Continuous fun M : Matrix (Fin m) (Fin m) ℝ ↦ M.toEuclideanLin u := by
    rw [continuous_iff_continuousAt]
    intro M₀
    rw [Metric.continuousAt_iff]
    intro ε hε
    rcases le_or_gt ‖u‖ 0 with hu0 | hu_pos
    · refine ⟨1, zero_lt_one, fun M _ ↦ ?_⟩
      have hu : u = 0 := norm_le_zero_iff.mp hu0
      simpa [hu] using hε
    · refine ⟨ε / ‖u‖, div_pos hε hu_pos, fun M hM ↦ ?_⟩
      rw [dist_eq_norm] at hM
      rw [dist_eq_norm, ← LinearMap.sub_apply, ← map_sub Matrix.toEuclideanLin]
      calc
        ‖(M - M₀).toEuclideanLin u‖
            ≤ ‖M - M₀‖ * ‖u‖ := (M - M₀).l2_opNorm_mulVec u
        _ < (ε / ‖u‖) * ‖u‖ := mul_lt_mul_of_pos_right hM hu_pos
        _ = ε := div_mul_cancel₀ ε hu_pos.ne'
  exact (heval.tendsto (S * S.pinv)).comp hmul

theorem singularValue_transpose_mul_self {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ)
    (i : ℕ) : singularValue (Sᵀ * S) i = singularValue S i ^ 2 := by
  rw [singularValue_def, singularValue_def]
  let D := Matrix.canonicalFullSVD S
  have hD : D.IsFullSVD S := Matrix.isFullSVD_canonicalFullSVD S
  let gs : Fin (min n n) → ℝ := fun k ↦
    if h : k.1 < m then D.s ⟨k.1, Nat.lt_min.2 ⟨h, lt_of_lt_of_le k.2 (min_le_left _ _)⟩⟩ ^ 2
    else 0
  let G : Matrix.FullSVD n n := ⟨D.V, gs, D.V⟩
  have hG : G.IsFullSVD (Sᵀ * S) := by
    refine ⟨hD.2.1, hD.2.1, fun k ↦ ?_, fun a b hab ↦ ?_, ?_⟩
    · change 0 ≤ gs k
      dsimp only [gs]
      split_ifs
      · exact sq_nonneg _
      · exact le_rfl
    · change gs b ≤ gs a
      dsimp only [gs]
      split_ifs with hb ha ha
      · exact (sq_le_sq₀ (hD.2.2.1 _) (hD.2.2.1 _)).mpr (hD.2.2.2.1 hab)
      · exact absurd (Nat.lt_of_le_of_lt hab hb) ha
      · exact sq_nonneg _
      · exact le_rfl
    · have hU : D.Uᵀ * D.U = 1 :=
        (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hD.1
      have hsig : D.sigmaMatrixᵀ * D.sigmaMatrix = G.sigmaMatrix := by
        ext a b
        rw [Matrix.mul_apply, Matrix.FullSVD.sigmaMatrix_apply]
        simp only [Matrix.transpose_apply, Matrix.FullSVD.sigmaMatrix_apply]
        by_cases hab : a.1 = b.1
        · obtain rfl : a = b := Fin.ext hab
          rw [dite_eq_left rfl]
          by_cases ham : a.1 < m
          · rw [Finset.sum_eq_single ⟨a.1, ham⟩]
            · change _ = gs _
              simp [gs, ham, sq]
            · intro c _ hc
              have hca : c.1 ≠ a.1 := fun h ↦ hc (Fin.ext h)
              rw [dite_eq_right hca, zero_mul]
            · intro h
              exact absurd (Finset.mem_univ _) h
          · change _ = gs _
            dsimp only [gs]
            rw [dite_eq_right ham]
            refine Finset.sum_eq_zero fun c _ ↦ ?_
            have hca : c.1 ≠ a.1 := fun h ↦ ham (h ▸ c.2)
            rw [dite_eq_right hca, zero_mul]
        · rw [dite_eq_right hab]
          refine Finset.sum_eq_zero fun c _ ↦ ?_
          by_cases hca : c.1 = a.1
          · have hcb : c.1 ≠ b.1 := fun h ↦ hab (hca ▸ h)
            rw [dite_eq_right hcb, mul_zero]
          · rw [dite_eq_right hca, zero_mul]
      calc
        Sᵀ * S = (D.V * D.sigmaMatrixᵀ * D.Uᵀ) * (D.U * D.sigmaMatrix * D.Vᵀ) := by
          conv_lhs => rw [hD.2.2.2.2]
          simp only [Matrix.FullSVD.eval_def, Matrix.transpose_mul, Matrix.transpose_transpose,
            Matrix.mul_assoc]
        _ = D.V * D.sigmaMatrixᵀ * (D.Uᵀ * D.U) * D.sigmaMatrix * D.Vᵀ := by
          simp only [Matrix.mul_assoc]
        _ = D.V * (D.sigmaMatrixᵀ * D.sigmaMatrix) * D.Vᵀ := by
          rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = G.eval := by
          rw [hsig, Matrix.FullSVD.eval_def]
  rcases lt_or_ge i n with hin | hin
  · have hiG := hG.singularValues_eq ⟨i, Nat.lt_min.2 ⟨hin, hin⟩⟩
    change gs ⟨i, Nat.lt_min.2 ⟨hin, hin⟩⟩ =
      (Sᵀ * S).toEuclideanLin.singularValues i at hiG
    rw [← hiG]
    dsimp [gs]
    split_ifs with him
    · have hiS := hD.singularValues_eq ⟨i, Nat.lt_min.2 ⟨him, hin⟩⟩
      change D.s ⟨i, Nat.lt_min.2 ⟨him, hin⟩⟩ = S.toEuclideanLin.singularValues i at hiS
      rw [hiS]
    · have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) ≤ i := by
        simpa only [finrank_euclideanSpace, Fintype.card_fin] using Nat.le_of_not_lt him
      have h0 : S.toEuclideanLin.singularValues i = 0 := by
        rw [← LinearMap.singularValues_adjoint, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
        exact Sᴴ.toEuclideanLin.singularValues_of_finrank_le hfin
      rw [h0, zero_pow two_ne_zero]
  · have h1 : (Sᵀ * S).toEuclideanLin.singularValues i = 0 :=
      (Sᵀ * S).toEuclideanLin.singularValues_of_finrank_le
        (by simpa only [finrank_euclideanSpace, Fintype.card_fin] using hin)
    have h2 : S.toEuclideanLin.singularValues i = 0 :=
      S.toEuclideanLin.singularValues_of_finrank_le
        (by simpa only [finrank_euclideanSpace, Fintype.card_fin] using hin)
    rw [h1, h2, zero_pow two_ne_zero]

private lemma rank_transpose_mul_self {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) :
    (Sᵀ * S).rank = S.rank := by
  have h1 : (Sᵀ * S).rank = (Sᵀ * S).toEuclideanLin.singularValues.support.card := by
    rw [(Sᵀ * S).rank_eq_finrank_range_toEuclideanLin, LinearMap.card_support_singularValues]
  have h2 : S.rank = S.toEuclideanLin.singularValues.support.card := by
    rw [S.rank_eq_finrank_range_toEuclideanLin, LinearMap.card_support_singularValues]
  rw [h1, h2]
  congr 1
  ext i
  have hsi := singularValue_transpose_mul_self S i
  simp only [Finsupp.mem_support_iff, ← singularValue_def, hsi, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, pow_eq_zero_iff]

open scoped Matrix.Norms.L2Operator in
private lemma l2_opNorm_pinv_eq_inv_smallestPos {m n : ℕ} {S : Matrix (Fin m) (Fin n) ℝ}
    (hS : S ≠ 0) :
    ‖S.pinv‖ = (smallestPosSingularValue S)⁻¹ := by
  have hr : 0 < S.rank :=
    Nat.pos_of_ne_zero (fun h ↦ hS ((rank_eq_zero_iff_eq_zero S).mp h))
  let D₀ := Matrix.canonicalThinSVD S
  have hD₀ : D₀.IsOrderedThinSVD S := Matrix.isOrderedThinSVD_canonicalThinSVD S
  have hr_le : S.rank ≤ min m n :=
    le_min (by simpa only [Fintype.card_fin] using S.rank_le_card_height)
      (by simpa only [Fintype.card_fin] using S.rank_le_card_width)
  let U : Matrix (Fin m) (Fin S.rank) ℝ := D₀.U.submatrix id (Fin.castLE hr_le)
  let s : Fin S.rank → ℝ := D₀.s ∘ Fin.castLE hr_le
  let V : Matrix (Fin n) (Fin S.rank) ℝ := D₀.V.submatrix id (Fin.castLE hr_le)
  have hU_orth : Uᵀ * U = 1 := by
    ext a b
    have hab := hD₀.1.dotProduct_col_U (Fin.castLE hr_le a) (Fin.castLE hr_le b)
    simpa only [U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      dotProduct, Matrix.one_apply, (Fin.castLE_injective hr_le).eq_iff] using hab
  have hV_orth : Vᵀ * V = 1 := by
    ext a b
    have hab := hD₀.1.dotProduct_col_V (Fin.castLE hr_le a) (Fin.castLE hr_le b)
    simpa only [V, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      dotProduct, Matrix.one_apply, (Fin.castLE_injective hr_le).eq_iff] using hab
  have hs_pos : ∀ i : Fin S.rank, 0 < s i := fun i ↦ by
    simp only [s, Function.comp_apply]
    exact (hD₀.singularValues_pos_iff_lt_rank (Fin.castLE hr_le i)).mpr i.2
  have hS_eq : S = U * Matrix.diagonal s * Vᵀ := by
    ext i j
    have hD₀_ij : S i j = D₀.eval i j := congrFun (congrFun hD₀.1.2.2.2 i) j
    rw [hD₀_ij, Matrix.CompactSVD.eval_apply, Matrix.mul_apply]
    have hmul : ∀ b : Fin S.rank, (U * Matrix.diagonal s) i b = U i b * s b :=
      fun b ↦ by simp [Matrix.mul_apply, Matrix.diagonal_apply]
    simp_rw [hmul, Matrix.transpose_apply]
    rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun k : Fin (min m n) ↦ (k : ℕ) < S.rank)
      (Finset.subset_univ _)]
    · symm
      refine Finset.sum_bij (fun b _ ↦ Fin.castLE hr_le b)
        (fun b _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩)
        (fun a _ b _ h ↦ Fin.castLE_injective hr_le h)
        (fun k hk ↦ ⟨⟨k.1, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun b _ ↦ rfl)
    · intro k _ hk
      have hge : S.rank ≤ k := by
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] using hk
      have hs0 : D₀.s k = 0 := by
        rw [hD₀.singularValues_eq k]
        exact (singularValue_eq_zero_iff_le_rank S k).mpr hge
      simp [hs0]
  let P : Matrix (Fin n) (Fin m) ℝ := V * Matrix.diagonal (fun i ↦ (s i)⁻¹) * Uᵀ
  have hP_mp : Matrix.IsMoorePenroseInverse S P := by
    rw [Matrix.isMoorePenroseInverse_iff]
    have hs_inv : Matrix.diagonal s * Matrix.diagonal (fun i ↦ (s i)⁻¹) = 1 := by
      ext a b
      by_cases hab : a = b
      · subst hab; simp [(hs_pos a).ne']
      · simp [hab]
    have hinv_s : Matrix.diagonal (fun i ↦ (s i)⁻¹) * Matrix.diagonal s = 1 := by
      ext a b
      by_cases hab : a = b
      · subst hab; simp [(hs_pos a).ne']
      · simp [hab]
    refine ⟨?_, ?_, ?_, ?_⟩
    · calc
        S * P * S
            = (U * Matrix.diagonal s * Vᵀ) * (V * Matrix.diagonal (fun i ↦ (s i)⁻¹) * Uᵀ) *
                (U * Matrix.diagonal s * Vᵀ) := by
              conv_lhs => rw [hS_eq]
        _ = U * Matrix.diagonal s * (Vᵀ * V) * Matrix.diagonal (fun i ↦ (s i)⁻¹) * (Uᵀ * U) *
              Matrix.diagonal s * Vᵀ := by simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal s * Matrix.diagonal (fun i ↦ (s i)⁻¹)) *
              Matrix.diagonal s * Vᵀ := by
            rw [hV_orth, hU_orth]; simp only [Matrix.mul_one, Matrix.mul_assoc]
        _ = S := by rw [hs_inv, Matrix.mul_one, ← hS_eq]
    · calc
        P * S * P
            = (V * Matrix.diagonal (fun i ↦ (s i)⁻¹) * Uᵀ) * (U * Matrix.diagonal s * Vᵀ) *
                (V * Matrix.diagonal (fun i ↦ (s i)⁻¹) * Uᵀ) := by
              conv_lhs => rw [hS_eq]
        _ = V * Matrix.diagonal (fun i ↦ (s i)⁻¹) * (Uᵀ * U) * Matrix.diagonal s * (Vᵀ * V) *
              Matrix.diagonal (fun i ↦ (s i)⁻¹) * Uᵀ := by simp only [Matrix.mul_assoc]
        _ = V * (Matrix.diagonal (fun i ↦ (s i)⁻¹) * Matrix.diagonal s) *
              Matrix.diagonal (fun i ↦ (s i)⁻¹) * Uᵀ := by
            rw [hU_orth, hV_orth]; simp only [Matrix.mul_one, Matrix.mul_assoc]
        _ = P := by rw [hinv_s, Matrix.mul_one]
    · have hSP : S * P = U * Uᵀ := by
        calc
          S * P
              = (U * Matrix.diagonal s * Vᵀ) * (V * Matrix.diagonal (fun i ↦ (s i)⁻¹) * Uᵀ) := by
                  conv_lhs => rw [hS_eq]
          _ = U * Matrix.diagonal s * (Vᵀ * V) * Matrix.diagonal (fun i ↦ (s i)⁻¹) * Uᵀ := by
                  simp only [Matrix.mul_assoc]
          _ = U * (Matrix.diagonal s * Matrix.diagonal (fun i ↦ (s i)⁻¹)) * Uᵀ := by
                  rw [hV_orth, Matrix.mul_one, Matrix.mul_assoc U]
          _ = U * Uᵀ := by rw [hs_inv, Matrix.mul_one]
      rw [hSP, Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_mul,
        Matrix.transpose_transpose]
    · have hPS : P * S = V * Vᵀ := by
        calc
          P * S
              = (V * Matrix.diagonal (fun i ↦ (s i)⁻¹) * Uᵀ) * (U * Matrix.diagonal s * Vᵀ) := by
                  conv_lhs => rw [hS_eq]
          _ = V * Matrix.diagonal (fun i ↦ (s i)⁻¹) * (Uᵀ * U) * Matrix.diagonal s * Vᵀ := by
                  simp only [Matrix.mul_assoc]
          _ = V * (Matrix.diagonal (fun i ↦ (s i)⁻¹) * Matrix.diagonal s) * Vᵀ := by
                  rw [hU_orth, Matrix.mul_one, Matrix.mul_assoc V]
          _ = V * Vᵀ := by rw [hinv_s, Matrix.mul_one]
      rw [hPS, Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_mul,
        Matrix.transpose_transpose]
  have hPeq : S.pinv = P := (Matrix.isMoorePenroseInverse_pinv S).eq hP_mp
  have hsp_pos : 0 < smallestPosSingularValue S := smallestPosSingularValue_pos_of_ne_zero hS
  have hsp_inv_nn : 0 ≤ (smallestPosSingularValue S)⁻¹ := inv_nonneg.mpr hsp_pos.le
  rw [hPeq, Matrix.l2_opNorm_def]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ hsp_inv_nn fun x ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hsp_inv_nn (norm_nonneg x))).mp ?_
    have hUx_norm : ‖Uᵀ.toEuclideanLin x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      have hinner : ‖Uᵀ.toEuclideanLin x‖ ^ 2 = ⟪x, (U * Uᵀ).toEuclideanLin x⟫_ℝ := by
        rw [← real_inner_self_eq_norm_sq, inner_toEuclideanLin_self,
          Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
      rw [hinner]
      have hdiff : 0 ≤ ‖x‖ ^ 2 - ⟪x, (U * Uᵀ).toEuclideanLin x⟫_ℝ := by
        have hidem : (1 - U * Uᵀ)ᵀ * (1 - U * Uᵀ) = 1 - U * Uᵀ := by
          calc
            (1 - U * Uᵀ)ᵀ * (1 - U * Uᵀ)
                = (1 - U * Uᵀ) * (1 - U * Uᵀ) := by
                    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
                      Matrix.transpose_transpose]
            _ = 1 - U * Uᵀ - U * Uᵀ + U * (Uᵀ * U) * Uᵀ := by
                  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
                    Matrix.mul_assoc]
                  abel
            _ = 1 - U * Uᵀ := by rw [hU_orth, Matrix.mul_one]; abel
        have hpos_diff : 0 ≤ ‖(1 - U * Uᵀ).toEuclideanLin x‖ ^ 2 := sq_nonneg _
        have heq_diff : ‖(1 - U * Uᵀ).toEuclideanLin x‖ ^ 2 =
            ‖x‖ ^ 2 - ⟪x, (U * Uᵀ).toEuclideanLin x⟫_ℝ := by
          rw [← real_inner_self_eq_norm_sq, inner_toEuclideanLin_self,
            Matrix.conjTranspose_eq_transpose_of_trivial, hidem, map_sub,
            LinearMap.sub_apply, Matrix.toEuclideanLin, Matrix.toLpLin_one,
            LinearMap.id_apply, inner_sub_right, real_inner_self_eq_norm_sq]
        exact sub_nonneg.mp (by simpa only [sub_zero] using heq_diff ▸ hpos_diff)
      exact sub_nonneg.mp hdiff
    have hVx_norm : ‖P.toEuclideanLin x‖ ^ 2 =
        ∑ i : Fin S.rank, (s i)⁻¹ ^ 2 * (Uᵀ.toEuclideanLin x).ofLp i ^ 2 := by
      have hinner : ‖P.toEuclideanLin x‖ ^ 2 = ⟪x, (Pᵀ * P).toEuclideanLin x⟫_ℝ := by
        rw [← real_inner_self_eq_norm_sq, inner_toEuclideanLin_self,
          Matrix.conjTranspose_eq_transpose_of_trivial]
      have hPtP : Pᵀ * P = U * Matrix.diagonal (fun i ↦ (s i)⁻¹ ^ 2) * Uᵀ := by
        calc
          Pᵀ * P
              = U * Matrix.diagonal (fun i ↦ (s i)⁻¹) * (Vᵀ * V) *
                  Matrix.diagonal (fun i ↦ (s i)⁻¹) * Uᵀ := by
                    dsimp [P]
                    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
                      Matrix.diagonal_transpose]
                    simp only [Matrix.mul_assoc]
          _ = U * (Matrix.diagonal (fun i ↦ (s i)⁻¹) * Matrix.diagonal (fun i ↦ (s i)⁻¹)) *
                Uᵀ := by
                  rw [hV_orth, Matrix.mul_one]
                  simp only [Matrix.mul_assoc]
          _ = U * Matrix.diagonal (fun i ↦ (s i)⁻¹ ^ 2) * Uᵀ := by
                rw [Matrix.diagonal_mul_diagonal]
                congr 3
                funext i
                ring
      have hUadj :
          ⟪x, (U * Matrix.diagonal (fun i ↦ (s i)⁻¹ ^ 2) * Uᵀ).toEuclideanLin x⟫_ℝ =
            ⟪Uᵀ.toEuclideanLin x,
              (Matrix.diagonal (fun i ↦ (s i)⁻¹ ^ 2)).toEuclideanLin (Uᵀ.toEuclideanLin x)⟫_ℝ := by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
          (Matrix.inner_toEuclideanLin_toEuclideanLin Uᵀ
            (Matrix.diagonal (fun i ↦ (s i)⁻¹ ^ 2)) x).symm
      rw [hinner, hPtP, hUadj]
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
        Matrix.mulVec_diagonal]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have hle_sum : ∑ i : Fin S.rank, (s i)⁻¹ ^ 2 * (Uᵀ.toEuclideanLin x).ofLp i ^ 2 ≤
        (smallestPosSingularValue S)⁻¹ ^ 2 * ‖Uᵀ.toEuclideanLin x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hsi_ge : smallestPosSingularValue S ≤ s i := by
        rw [show s i = singularValue S i from hD₀.singularValues_eq (Fin.castLE hr_le i)]
        exact smallestPosSingularValue_le_singularValue S i.2
      have hinv_le : (s i)⁻¹ ≤ (smallestPosSingularValue S)⁻¹ :=
        inv_anti₀ hsp_pos hsi_ge
      have hsq_le : (s i)⁻¹ ^ 2 ≤ (smallestPosSingularValue S)⁻¹ ^ 2 :=
        sq_le_sq₀ (inv_nonneg.mpr (hs_pos i).le) hsp_inv_nn |>.mpr hinv_le
      simpa only [Real.norm_eq_abs, sq_abs] using
        mul_le_mul_of_nonneg_right hsq_le (sq_nonneg ((Uᵀ.toEuclideanLin x).ofLp i))
    calc
      ‖P.toEuclideanLin x‖ ^ 2
          = ∑ i : Fin S.rank, (s i)⁻¹ ^ 2 * (Uᵀ.toEuclideanLin x).ofLp i ^ 2 := hVx_norm
      _ ≤ (smallestPosSingularValue S)⁻¹ ^ 2 * ‖Uᵀ.toEuclideanLin x‖ ^ 2 := hle_sum
      _ ≤ (smallestPosSingularValue S)⁻¹ ^ 2 * ‖x‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hUx_norm (sq_nonneg _)
      _ = ((smallestPosSingularValue S)⁻¹ * ‖x‖) ^ 2 := by ring
  · let k₀ : Fin S.rank := ⟨S.rank - 1, Nat.sub_lt hr zero_lt_one⟩
    let u₀ : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i ↦ U i k₀)
    have hu₀_norm : ‖u₀‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      have hdot : dotProduct (fun i ↦ U i k₀) (fun i ↦ U i k₀) = 1 := by
        have hab := congrFun (congrFun hU_orth k₀) k₀
        simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq,
          dotProduct] using hab
      simpa only [u₀, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, one_pow,
        dotProduct, ← sq] using hdot
    have hPu₀ : P.toEuclideanLin u₀ = (s k₀)⁻¹ • (WithLp.toLp 2 (fun j ↦ V j k₀)) := by
      have hUu₀ : Uᵀ *ᵥ u₀.ofLp = Pi.single k₀ 1 := by
        ext l
        have hab := congrFun (congrFun hU_orth l) k₀
        simpa only [u₀, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.one_apply, Pi.single_apply, eq_comm] using hab
      have hdiag : Matrix.diagonal (fun i ↦ (s i)⁻¹) *ᵥ Pi.single k₀ (1 : ℝ) =
          (s k₀)⁻¹ • Pi.single k₀ 1 := by
        ext l
        rw [Matrix.mulVec_diagonal]
        by_cases hlk : l = k₀
        · subst hlk; simp
        · simp [Pi.single_eq_of_ne hlk]
      ext j
      rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_smul, WithLp.ofLp_toLp,
        Pi.smul_apply, smul_eq_mul]
      calc
        (P *ᵥ u₀.ofLp) j
            = ((V * Matrix.diagonal fun i ↦ (s i)⁻¹) *ᵥ (Uᵀ *ᵥ u₀.ofLp)) j := by
                dsimp [P]; rw [Matrix.mulVec_mulVec]
        _ = (V *ᵥ (Matrix.diagonal (fun i ↦ (s i)⁻¹) *ᵥ Pi.single k₀ 1)) j := by
                rw [hUu₀, Matrix.mulVec_mulVec]
        _ = (V *ᵥ ((s k₀)⁻¹ • Pi.single k₀ (1 : ℝ))) j := by rw [hdiag]
        _ = ((s k₀)⁻¹ • (V *ᵥ Pi.single k₀ (1 : ℝ))) j := by rw [Matrix.mulVec_smul]
        _ = (s k₀)⁻¹ * V j k₀ := by
                simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Pi.smul_apply,
                  Matrix.col_apply, smul_eq_mul]
    have hv₀_norm : ‖WithLp.toLp 2 (fun j ↦ V j k₀)‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      have hdot : dotProduct (fun j ↦ V j k₀) (fun j ↦ V j k₀) = 1 := by
        have hab := congrFun (congrFun hV_orth k₀) k₀
        simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq,
          dotProduct] using hab
      simpa only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, one_pow,
        dotProduct, ← sq] using hdot
    have hnorm_Pu₀ : ‖P.toEuclideanLin u₀‖ = (smallestPosSingularValue S)⁻¹ := by
      rw [hPu₀, norm_smul, hv₀_norm, mul_one, Real.norm_of_nonneg (inv_nonneg.mpr (hs_pos k₀).le)]
      have hsk₀ : s k₀ = smallestPosSingularValue S := by
        rw [show s k₀ = singularValue S k₀.1 from hD₀.singularValues_eq (Fin.castLE hr_le k₀)]
        rw [smallestPosSingularValue_def, ite_eq_left hr]
      rw [hsk₀]
    let f := (Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) P
    have hle := f.le_opNorm u₀
    have hfu₀ : f u₀ = P.toEuclideanLin u₀ := rfl
    rw [hfu₀, hu₀_norm, mul_one, hnorm_Pu₀] at hle
    exact hle

open scoped Matrix.Norms.L2Operator in
/-- **Theorem 2 (`the:conv_inv`)**, step-size form: for `S ≠ 0` and any `α > 0` satisfying
`α * (singularValue (Sᵀ * S) 0 + smallestPosSingularValue (Sᵀ * S)) ≤ 2`, the Ben-Israel–Cohen
iterate `X_k = approxPinverse S α k` satisfies
`‖S.pinv - X_k‖ ≤ (√(σ_1(Sᵀ S)) / σ_r(Sᵀ S)) * (1 - α * σ_r(Sᵀ S)) ^ (2 ^ k)`. -/
theorem the_conv_inv_of_step {m n : ℕ} {S : Matrix (Fin m) (Fin n) ℝ} (hS : S ≠ 0)
    {α : ℝ} (hα : 0 < α)
    (hα_step : α * (singularValue (Sᵀ * S) 0 + smallestPosSingularValue (Sᵀ * S)) ≤ 2) :
    0 ≤ 1 - α * smallestPosSingularValue (Sᵀ * S) ∧
      1 - α * smallestPosSingularValue (Sᵀ * S) < 1 ∧
      ∀ k : ℕ,
        ‖S.pinv - approxPinverse S α k‖ ≤
          (Real.sqrt (singularValue (Sᵀ * S) 0) / smallestPosSingularValue (Sᵀ * S)) *
            (1 - α * smallestPosSingularValue (Sᵀ * S)) ^ (2 ^ k) := by
  have hr : 0 < S.rank :=
    Nat.pos_of_ne_zero (fun h ↦ hS ((rank_eq_zero_iff_eq_zero S).mp h))
  have hrank_eq : (Sᵀ * S).rank = S.rank := rank_transpose_mul_self S
  have hσ0_eq : singularValue (Sᵀ * S) 0 = singularValue S 0 ^ 2 :=
    singularValue_transpose_mul_self S 0
  have hσr_eq : smallestPosSingularValue (Sᵀ * S) = smallestPosSingularValue S ^ 2 := by
    rw [smallestPosSingularValue_def, smallestPosSingularValue_def, hrank_eq, ite_eq_left hr,
      ite_eq_left hr, singularValue_transpose_mul_self]
  have hσr_pos : 0 < smallestPosSingularValue S := smallestPosSingularValue_pos_of_ne_zero hS
  have hσ0_pos : 0 < singularValue S 0 := singularValue_zero_pos_of_ne_zero hS
  have hσr_le_σ0 : smallestPosSingularValue S ≤ singularValue S 0 :=
    smallestPosSingularValue_le_singularValue_zero hS
  have hσr_gram_pos : 0 < smallestPosSingularValue (Sᵀ * S) := by
    rw [hσr_eq]; exact sq_pos_of_pos hσr_pos
  have hcontr_le : 1 - α * smallestPosSingularValue (Sᵀ * S) < 1 := by
    linarith [mul_pos hα hσr_gram_pos]
  have hcontr_nn : 0 ≤ 1 - α * smallestPosSingularValue (Sᵀ * S) := by
    have h2 : 2 * (α * smallestPosSingularValue (Sᵀ * S)) ≤ 2 := by
      have hle : smallestPosSingularValue (Sᵀ * S) ≤ singularValue (Sᵀ * S) 0 := by
        rw [hσr_eq, hσ0_eq]
        exact sq_le_sq₀ hσr_pos.le hσ0_pos.le |>.mpr hσr_le_σ0
      nlinarith
    linarith
  refine ⟨hcontr_nn, hcontr_le, fun k ↦ ?_⟩
  rw [approxPinverse_def, norm_sub_rev]
  have hbase := Matrix.l2_opNorm_benIsraelIter_sub_pinv_le S α k
  have hpinv_norm : ‖S.pinv‖ ≤
      Real.sqrt (singularValue (Sᵀ * S) 0) / smallestPosSingularValue (Sᵀ * S) := by
    rw [l2_opNorm_pinv_eq_inv_smallestPos hS, hσ0_eq, hσr_eq, Real.sqrt_sq hσ0_pos.le,
      le_div_iff₀ (sq_pos_of_pos hσr_pos)]
    calc
      (smallestPosSingularValue S)⁻¹ * smallestPosSingularValue S ^ 2
          = smallestPosSingularValue S := by field_simp [hσr_pos.ne']
      _ ≤ singularValue S 0 := hσr_le_σ0
  have hres_norm :
      ‖S * S.pinv - α • (S * Sᵀ)‖ ≤ 1 - α * smallestPosSingularValue (Sᵀ * S) := by
    let hG := Matrix.isHermitian_mul_conjTranspose_self S
    let hP := Matrix.posSemidef_self_mul_conjTranspose S
    let U := hG.eigenvectorUnitary
    let d : Fin m → ℝ := fun i ↦
      if hG.eigenvalues i = 0 then 0 else 1 - α * hG.eigenvalues i
    have hdiag : S * S.pinv - α • (S * Sᵀ) = Unitary.conjStarAlgAut ℝ _ U (Matrix.diagonal d) := by
      have hlin : (S * S.pinv - α • (S * Sᵀ)).toEuclideanLin =
          (Unitary.conjStarAlgAut ℝ _ U (Matrix.diagonal d)).toEuclideanLin := by
        have hLHS (i : Fin m) :
            (S * S.pinv - α • (S * Sᵀ)).toEuclideanLin (hG.eigenvectorBasis i) =
              d i • hG.eigenvectorBasis i := by
          have hGv : (S * Sᴴ).toEuclideanLin (hG.eigenvectorBasis i) =
              hG.eigenvalues i • hG.eigenvectorBasis i := by
            apply WithLp.ofLp_injective 2
            simpa only [Matrix.toLpLin_apply, WithLp.ofLp_smul] using hG.mulVec_eigenvectorBasis i
          have hPv : (S * S.pinv).toEuclideanLin (hG.eigenvectorBasis i) =
              if hG.eigenvalues i = 0 then 0 else hG.eigenvectorBasis i := by
            split_ifs with hμ
            · have hGv0 : (S * Sᴴ).toEuclideanLin (hG.eigenvectorBasis i) = 0 := by
                rw [hGv, hμ, zero_smul]
              have hinner : ⟪Sᴴ.toEuclideanLin (hG.eigenvectorBasis i),
                  Sᴴ.toEuclideanLin (hG.eigenvectorBasis i)⟫_ℝ = 0 := by
                rw [inner_toEuclideanLin_self, Matrix.conjTranspose_conjTranspose, hGv0,
                  inner_zero_right]
              have hSv0 : Sᴴ.toEuclideanLin (hG.eigenvectorBasis i) = 0 :=
                inner_self_eq_zero.mp hinner
              have hPeq : S * S.pinv = S.pinvᴴ * Sᴴ := by
                rw [← Matrix.conjTranspose_mul, (Matrix.isHermitian_mul_pinv S).eq]
              rw [hPeq, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
                ← Matrix.toEuclideanLin, ← Matrix.toEuclideanLin, hSv0, map_zero]
            · have hPmul :
                  (S * S.pinv).toEuclideanLin ((S * Sᴴ).toEuclideanLin (hG.eigenvectorBasis i)) =
                    (S * Sᴴ).toEuclideanLin (hG.eigenvectorBasis i) := by
                rw [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
                  ← Matrix.mul_assoc, Matrix.mul_pinv_mul_self]
              rw [hGv, map_smul] at hPmul
              exact smul_right_injective (EuclideanSpace ℝ (Fin m)) hμ hPmul
          have hGvT : (S * Sᵀ).toEuclideanLin (hG.eigenvectorBasis i) =
              hG.eigenvalues i • hG.eigenvectorBasis i := by
            simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hGv
          rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply]
          dsimp only [d]
          rw [hPv, hGvT]
          split_ifs with hμ
          · simp only [hμ, smul_zero, zero_smul, sub_zero]
          · rw [sub_smul, one_smul, smul_smul]
        have hRHS (i : Fin m) :
            (Unitary.conjStarAlgAut ℝ _ U (Matrix.diagonal d)).toEuclideanLin
              (hG.eigenvectorBasis i) = d i • hG.eigenvectorBasis i := by
          have hUi : (U : Matrix (Fin m) (Fin m) ℝ) *ᵥ Pi.single i (1 : ℝ) =
              (hG.eigenvectorBasis i).ofLp := by
            ext j; simp [U, Matrix.mulVec_single]
          have hUstar : (star (U : Matrix (Fin m) (Fin m) ℝ)) *ᵥ
              (hG.eigenvectorBasis i).ofLp = Pi.single i (1 : ℝ) := by
            rw [← hUi, Matrix.mulVec_mulVec, Unitary.coe_star_mul_self, Matrix.one_mulVec]
          have hdiag_i : Matrix.diagonal d *ᵥ Pi.single i (1 : ℝ) =
              d i • Pi.single i (1 : ℝ) := by
            ext j; rw [Matrix.mulVec_diagonal]; by_cases hj : j = i <;> simp [hj]
          apply WithLp.ofLp_injective 2
          rw [WithLp.ofLp_smul, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
            Unitary.conjStarAlgAut_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            hUstar, hdiag_i, Matrix.mulVec_smul, hUi]
        refine LinearMap.ext fun x ↦ ?_
        rw [← hG.eigenvectorBasis.sum_repr x, map_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, map_smul, hLHS i, hRHS i]
      exact Matrix.toEuclideanLin.injective hlin
    rw [hdiag, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
      CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg hcontr_nn).mpr fun i ↦ ?_
    dsimp only [d]
    split_ifs with hμ0
    · simpa only [norm_zero] using hcontr_nn
    · have hμ_nn : 0 ≤ hG.eigenvalues i := hP.eigenvalues_nonneg i
      have hμ_pos : 0 < hG.eigenvalues i := lt_of_le_of_ne hμ_nn (Ne.symm hμ0)
      let e := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m)))).symm
      have hμ_sing : hG.eigenvalues i = singularValue S (e i) ^ 2 := by
        have h1 : hG.eigenvalues i = hG.eigenvalues₀ (e i) := rfl
        have hsv : hG.eigenvalues₀ (e i) = (S * Sᵀ).toEuclideanLin.singularValues (e i) :=
          (Matrix.singularValues_toEuclideanLin_of_posSemidef hP (e i)).symm
        have hadj : (Sᵀ).toEuclideanLin.singularValues = S.toEuclideanLin.singularValues := by
          rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
            Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.singularValues_adjoint]
        have h3 := singularValue_transpose_mul_self Sᵀ (e i)
        rw [Matrix.transpose_transpose, singularValue_def, singularValue_def, hadj] at h3
        exact h1.trans (hsv.trans h3)
      have hlt_rank : (e i : ℕ) < S.rank := by
        rw [← singularValue_pos_iff_lt_rank S]
        rw [hμ_sing] at hμ_pos
        exact lt_of_le_of_ne (singularValue_nonneg S _) (Ne.symm (sq_pos_iff.mp hμ_pos))
      have hμ_ge : smallestPosSingularValue (Sᵀ * S) ≤ hG.eigenvalues i := by
        rw [hσr_eq, hμ_sing]
        exact sq_le_sq₀ hσr_pos.le (singularValue_nonneg S _) |>.mpr
          (smallestPosSingularValue_le_singularValue S hlt_rank)
      have hμ_le : hG.eigenvalues i ≤ singularValue (Sᵀ * S) 0 := by
        rw [hσ0_eq, hμ_sing]
        exact sq_le_sq₀ (singularValue_nonneg S _) hσ0_pos.le |>.mpr
          (singularValue_antitone S (Nat.zero_le _))
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · nlinarith
      · nlinarith
  calc
    ‖Matrix.benIsraelIter S α k - S.pinv‖
        ≤ ‖S.pinv‖ * ‖S * S.pinv - α • (S * Sᵀ)‖ ^ (2 ^ k) := hbase
    _ ≤ (Real.sqrt (singularValue (Sᵀ * S) 0) / smallestPosSingularValue (Sᵀ * S)) *
          (1 - α * smallestPosSingularValue (Sᵀ * S)) ^ (2 ^ k) :=
        mul_le_mul hpinv_norm
          (pow_le_pow_left₀ (norm_nonneg _) hres_norm _)
          (pow_nonneg (norm_nonneg _) _)
          (div_nonneg (Real.sqrt_nonneg _) hσr_gram_pos.le)

open scoped Matrix.Norms.L2Operator in
/-- **Theorem 2 (`the:conv_inv`)**: for any nonzero matrix `S : Matrix (Fin m) (Fin n) ℝ`,
there exists `α > 0` (`α * singularValue S 0 ^ 2 < 2`) such that `0 < 1 - α * σ_r(Sᵀ S) < 1`
and `‖S.pinv - approxPinverse S α k‖ ≤ (√(σ_1(Sᵀ S)) / σ_r(Sᵀ S)) * (1 - α * σ_r(Sᵀ S)) ^ (2 ^ k)`
for every `k : ℕ`. -/
theorem the_conv_inv {m n : ℕ} {S : Matrix (Fin m) (Fin n) ℝ} (hS : S ≠ 0) :
    ∃ α > 0, α * singularValue S 0 ^ 2 < 2 ∧
      0 < 1 - α * smallestPosSingularValue (Sᵀ * S) ∧
      1 - α * smallestPosSingularValue (Sᵀ * S) < 1 ∧
      ∀ k : ℕ,
        ‖S.pinv - approxPinverse S α k‖ ≤
          (Real.sqrt (singularValue (Sᵀ * S) 0) / smallestPosSingularValue (Sᵀ * S)) *
            (1 - α * smallestPosSingularValue (Sᵀ * S)) ^ (2 ^ k) := by
  have hr : 0 < S.rank :=
    Nat.pos_of_ne_zero (fun h ↦ hS ((rank_eq_zero_iff_eq_zero S).mp h))
  have hrank_eq : (Sᵀ * S).rank = S.rank := rank_transpose_mul_self S
  have hσ0_eq : singularValue (Sᵀ * S) 0 = singularValue S 0 ^ 2 :=
    singularValue_transpose_mul_self S 0
  have hσr_eq : smallestPosSingularValue (Sᵀ * S) = smallestPosSingularValue S ^ 2 := by
    rw [smallestPosSingularValue_def, smallestPosSingularValue_def, hrank_eq, ite_eq_left hr,
      ite_eq_left hr, singularValue_transpose_mul_self]
  have hσ0_pos : 0 < singularValue S 0 := singularValue_zero_pos_of_ne_zero hS
  have hσr_pos : 0 < smallestPosSingularValue S := smallestPosSingularValue_pos_of_ne_zero hS
  have hσr_le : smallestPosSingularValue S ≤ singularValue S 0 :=
    smallestPosSingularValue_le_singularValue_zero hS
  let α : ℝ := 1 / (2 * singularValue S 0 ^ 2)
  have hα_pos : 0 < α := by positivity
  have hαS : α * singularValue S 0 ^ 2 < 2 := by
    dsimp [α]
    rw [one_div_mul_eq_div, div_lt_iff₀ (by positivity)]
    linarith [sq_pos_of_pos hσ0_pos]
  have hα_step : α * (singularValue (Sᵀ * S) 0 + smallestPosSingularValue (Sᵀ * S)) ≤ 2 := by
    rw [hσ0_eq, hσr_eq]
    have hle : smallestPosSingularValue S ^ 2 ≤ singularValue S 0 ^ 2 :=
      sq_le_sq₀ hσr_pos.le hσ0_pos.le |>.mpr hσr_le
    dsimp [α]
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
    linarith [sq_pos_of_pos hσ0_pos]
  obtain ⟨_, hlt1, hbound⟩ := the_conv_inv_of_step hS hα_pos hα_step
  have hpos_contr : 0 < 1 - α * smallestPosSingularValue (Sᵀ * S) := by
    rw [hσr_eq]
    have hle : smallestPosSingularValue S ^ 2 ≤ singularValue S 0 ^ 2 :=
      sq_le_sq₀ hσr_pos.le hσ0_pos.le |>.mpr hσr_le
    dsimp [α]
    rw [one_div_mul_eq_div, sub_pos, div_lt_iff₀ (by positivity)]
    linarith [sq_pos_of_pos hσ0_pos]
  exact ⟨α, hα_pos, hαS, hpos_contr, hlt1, hbound⟩

open scoped Matrix.Norms.L2Operator in
/-- **Corollary 1 (`coro:convg_inv`)**: for `1 ≤ p` and any nonzero matrix `S`, there exist
step size `α > 0` (`α * singularValue S 0 ^ 2 < 2`), constants `K, L > 0`, and `0 < C, D < 1`
such that for all `k : ℕ`,
`(1 - L * D ^ (2 ^ k)) * ‖S.pinv‖_p ≤ ‖approxPinverse S α k‖_p ≤ (1 + K * C ^ (2 ^ k)) * ...`.
-/
theorem coro_convg_inv {m n : ℕ} {S : Matrix (Fin m) (Fin n) ℝ} (hS : S ≠ 0)
    {p : ℝ} (hp : 1 ≤ p) :
    ∃ α > 0, α * singularValue S 0 ^ 2 < 2 ∧
      ∃ K > 0, ∃ L > 0, ∃ C : ℝ, 0 < C ∧ C < 1 ∧ ∃ D : ℝ, 0 < D ∧ D < 1 ∧
        ∀ k : ℕ,
          (1 - L * D ^ (2 ^ k)) * Matrix.schattenNorm p S.pinv ≤
              Matrix.schattenNorm p (approxPinverse S α k) ∧
            Matrix.schattenNorm p (approxPinverse S α k) ≤
              (1 + K * C ^ (2 ^ k)) * Matrix.schattenNorm p S.pinv := by
  obtain ⟨α, hα, hαS, hC0, hC1, hbound⟩ := the_conv_inv hS
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hpinv_ne : S.pinv ≠ 0 := by
    intro h0
    have hmul := Matrix.mul_pinv_mul_self S
    rw [h0, Matrix.mul_zero, Matrix.zero_mul] at hmul
    exact hS hmul.symm
  have hpinv_p_pos : 0 < Matrix.schattenNorm p S.pinv :=
    lt_of_le_of_ne (Matrix.schattenNorm_nonneg p S.pinv)
      (Ne.symm ((Matrix.schattenNorm_eq_zero_iff hp_pos).not.mpr hpinv_ne))
  have hm_pos : 0 < Fintype.card (Fin m) := by
    by_contra hm0
    have hm' : m = 0 := by simpa using hm0
    subst hm'
    exact hS (Subsingleton.elim S 0)
  let s : ℝ := (Fintype.card (Fin m) : ℝ) ^ (1 / p)
  have hs_pos : 0 < s := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hm_pos) _
  let M : ℝ := Real.sqrt (singularValue (Sᵀ * S) 0) / smallestPosSingularValue (Sᵀ * S)
  have hM_pos : 0 < M :=
    div_pos
      (Real.sqrt_pos.mpr (by
        rw [singularValue_transpose_mul_self]
        exact sq_pos_of_pos (singularValue_zero_pos_of_ne_zero hS)))
      (by
        have hr : 0 < S.rank :=
          Nat.pos_of_ne_zero (fun h ↦ hS ((rank_eq_zero_iff_eq_zero S).mp h))
        have hsp : 0 < singularValue S (S.rank - 1) := by
          have h := smallestPosSingularValue_pos_of_ne_zero hS
          rwa [smallestPosSingularValue_def, ite_eq_left hr] at h
        rw [smallestPosSingularValue_def, rank_transpose_mul_self, ite_eq_left hr,
          singularValue_transpose_mul_self]
        exact sq_pos_of_pos hsp)
  let K : ℝ := s * M / Matrix.schattenNorm p S.pinv
  have hK_pos : 0 < K := div_pos (mul_pos hs_pos hM_pos) hpinv_p_pos
  let C : ℝ := 1 - α * smallestPosSingularValue (Sᵀ * S)
  refine ⟨α, hα, hαS, K, hK_pos, K, hK_pos, C, hC0, hC1, C, hC0, hC1, fun k ↦ ?_⟩
  have hdiff : Matrix.schattenNorm p (approxPinverse S α k - S.pinv) ≤
      K * C ^ (2 ^ k) * Matrix.schattenNorm p S.pinv := by
    calc
      Matrix.schattenNorm p (approxPinverse S α k - S.pinv)
          ≤ s * ‖approxPinverse S α k - S.pinv‖ :=
            Matrix.schattenNorm_le_card_rpow_mul_l2_opNorm hp_pos _
      _ = s * ‖S.pinv - approxPinverse S α k‖ := by rw [norm_sub_rev]
      _ ≤ s * (M * C ^ (2 ^ k)) := mul_le_mul_of_nonneg_left (hbound k) hs_pos.le
      _ = K * C ^ (2 ^ k) * Matrix.schattenNorm p S.pinv := by
          dsimp [K]; field_simp [hpinv_p_pos.ne']
  have hupper : Matrix.schattenNorm p (approxPinverse S α k) ≤
      (1 + K * C ^ (2 ^ k)) * Matrix.schattenNorm p S.pinv := by
    have htri := Matrix.schattenNorm_add_le hp S.pinv (approxPinverse S α k - S.pinv)
    rw [add_sub_cancel] at htri
    linarith
  have hlower : (1 - K * C ^ (2 ^ k)) * Matrix.schattenNorm p S.pinv ≤
      Matrix.schattenNorm p (approxPinverse S α k) := by
    have htri := Matrix.schattenNorm_add_le hp (approxPinverse S α k)
      (S.pinv - approxPinverse S α k)
    rw [add_sub_cancel] at htri
    have hneg : Matrix.schattenNorm p (S.pinv - approxPinverse S α k) =
        Matrix.schattenNorm p (approxPinverse S α k - S.pinv) := by
      rw [← neg_sub (approxPinverse S α k) S.pinv, ← neg_one_smul ℝ]
      simpa only [norm_neg, norm_one, one_mul] using
        Matrix.schattenNorm_smul hp_pos (-1 : ℝ) (approxPinverse S α k - S.pinv)
    rw [hneg] at htri
    linarith
  exact ⟨hlower, hupper⟩

end PseudoInverseApprox

/-! ### 3. Coupled Newton–Schulz Matrix Square Root and Powers -/

section SqrtApprox

/-- Coupled Newton–Schulz matrix square-root approximation `√(‖A‖_F) • Y_k`. -/
noncomputable def approxSqrt {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (k₂ : ℕ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.newtonSchulzSqrtApprox A k₂

/-- Definitional expansion of `approxSqrt`. -/
theorem approxSqrt_def {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (k₂ : ℕ) :
    approxSqrt A k₂ = Matrix.newtonSchulzSqrtApprox A k₂ :=
  rfl

/-- **Algorithm 3 (`ApproxRoot`)**: differentiable approximation `(approxSqrt A k₂) ^ p` of
`A ^ (p / 2)`. -/
noncomputable def approxRoot {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (p k₂ : ℕ) :
    Matrix (Fin m) (Fin m) ℝ :=
  (approxSqrt A k₂) ^ p

/-- Definitional expansion of `approxRoot`. -/
theorem approxRoot_def {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (p k₂ : ℕ) :
    approxRoot A p k₂ = (approxSqrt A k₂) ^ p :=
  rfl

/-- At `p = 0`, `approxRoot A 0 k₂ = 1`. -/
@[simp]
theorem approxRoot_zero_exp {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (k₂ : ℕ) :
    approxRoot A 0 k₂ = 1 := by
  simp [approxRoot_def]

/-- At `p = 1`, `approxRoot A 1 k₂ = approxSqrt A k₂`. -/
@[simp]
theorem approxRoot_one_exp {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (k₂ : ℕ) :
    approxRoot A 1 k₂ = approxSqrt A k₂ := by
  simp [approxRoot_def]

/-- **Proposition 2 (`prop:droot`)**: for any positive semidefinite matrix `A`, `approxSqrt A k₂`
converges quadratically to `CFC.sqrt A` as `k₂ → ∞`. -/
theorem prop_droot {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosSemidef) :
    Tendsto (approxSqrt A) atTop (𝓝 (CFC.sqrt A)) :=
  hA.tendsto_newtonSchulzSqrtApprox

open scoped Matrix.Norms.L2Operator in
/-- **Proposition 2 (`prop:droot`, quadratic rate)**: for any nonzero positive semidefinite
matrix `A`, there exists `q ∈ [0, 1)` such that
`‖approxSqrt A k - CFC.sqrt A‖ ≤ ‖CFC.sqrt A‖ * q ^ (2 ^ k)` for all `k : ℕ`. -/
theorem prop_droot_quadratic {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosSemidef)
    (hAne : A ≠ 0) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧
      ∀ k : ℕ, ‖approxSqrt A k - CFC.sqrt A‖ ≤ ‖CFC.sqrt A‖ * q ^ (2 ^ k) :=
  hA.l2_opNorm_newtonSchulzSqrtApprox_sub_sqrt_le hAne

open scoped Matrix.Norms.L2Operator in
/-- **Theorem 3 (`the:conv_root`, repaired)**: for any positive semidefinite matrix `S`, there
exists `C > 0` such that `‖approxSqrt S k - CFC.sqrt S‖ ≤ C * (1 / 2) ^ k` for all `k : ℕ`.
(The literal equality `‖X_k - S^{1/2}‖ = C * 2^{-k}` without `S.PosSemidef` and `≤` is false;
see `Errata.lean`.) -/
theorem the_conv_root {m : ℕ} {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosSemidef) :
    ∃ C > 0, ∀ k : ℕ, ‖approxSqrt S k - CFC.sqrt S‖ ≤ C * (1 / 2 : ℝ) ^ k :=
  hS.exists_l2_opNorm_newtonSchulzSqrtApprox_sub_le

open scoped Matrix.Norms.L2Operator in
/-- Power extension of Theorem 3 (`the:conv_root`) for `approxRoot S q k`: for any PSD `S` and
`q : ℕ`, `∃ C > 0, ∀ k, ‖approxRoot S q k - (CFC.sqrt S) ^ q‖ ≤ C * (1 / 2) ^ k`. -/
theorem the_conv_root_pow {m : ℕ} {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosSemidef) (q : ℕ) :
    ∃ C > 0, ∀ k : ℕ, ‖approxRoot S q k - (CFC.sqrt S) ^ q‖ ≤ C * (1 / 2 : ℝ) ^ k :=
  hS.exists_l2_opNorm_newtonSchulzSqrtApprox_pow_sub_le q

open scoped Matrix.Norms.L2Operator in
/-- **Corollary 2 (`coro:convg_root`)**: for any positive semidefinite matrix `S` and `1 ≤ p`,
there exist `C, D > 0` such that for all `k : ℕ`,
`(1 - D * (1 / 2) ^ k) * ‖CFC.sqrt S‖_p ≤ ‖approxSqrt S k‖_p ≤ (1 + C * (1 / 2) ^ k) * ...`. -/
theorem coro_convg_root {m : ℕ} {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosSemidef)
    {p : ℝ} (hp : 1 ≤ p) :
    ∃ C > 0, ∃ D > 0, ∀ k : ℕ,
      (1 - D * (1 / 2 : ℝ) ^ k) * Matrix.schattenNorm p (CFC.sqrt S) ≤
          Matrix.schattenNorm p (approxSqrt S k) ∧
        Matrix.schattenNorm p (approxSqrt S k) ≤
          (1 + C * (1 / 2 : ℝ) ^ k) * Matrix.schattenNorm p (CFC.sqrt S) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  rcases eq_or_ne S 0 with rfl | hSne
  · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun k ↦ ?_⟩
    simp [approxSqrt_def, Matrix.newtonSchulzSqrtApprox_zero, hp_pos]
  · obtain ⟨C', hC', hbound⟩ := the_conv_root hS
    have hm_pos : 0 < Fintype.card (Fin m) := by
      by_contra hm0
      have hm' : m = 0 := by simpa using hm0
      subst hm'
      exact hSne (Subsingleton.elim S 0)
    have hsqrt_ne : CFC.sqrt S ≠ 0 := by
      intro h0
      have hmul : CFC.sqrt S * CFC.sqrt S = S := CFC.sqrt_mul_sqrt_self S
      rw [h0, Matrix.zero_mul] at hmul
      exact hSne hmul.symm
    have hsqrt_p_pos : 0 < Matrix.schattenNorm p (CFC.sqrt S) :=
      lt_of_le_of_ne (Matrix.schattenNorm_nonneg p (CFC.sqrt S))
        (Ne.symm ((Matrix.schattenNorm_eq_zero_iff hp_pos).not.mpr hsqrt_ne))
    let s : ℝ := (Fintype.card (Fin m) : ℝ) ^ (1 / p)
    have hs_pos : 0 < s := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hm_pos) _
    let C : ℝ := s * C' / Matrix.schattenNorm p (CFC.sqrt S)
    have hC_pos : 0 < C := div_pos (mul_pos hs_pos hC') hsqrt_p_pos
    refine ⟨C, hC_pos, C, hC_pos, fun k ↦ ?_⟩
    have hdiff : Matrix.schattenNorm p (approxSqrt S k - CFC.sqrt S) ≤
        C * (1 / 2 : ℝ) ^ k * Matrix.schattenNorm p (CFC.sqrt S) := by
      calc
        Matrix.schattenNorm p (approxSqrt S k - CFC.sqrt S)
            ≤ s * ‖approxSqrt S k - CFC.sqrt S‖ :=
              Matrix.schattenNorm_le_card_rpow_mul_l2_opNorm hp_pos _
        _ ≤ s * (C' * (1 / 2 : ℝ) ^ k) := mul_le_mul_of_nonneg_left (hbound k) hs_pos.le
        _ = C * (1 / 2 : ℝ) ^ k * Matrix.schattenNorm p (CFC.sqrt S) := by
            dsimp [C]; field_simp [hsqrt_p_pos.ne']
    have hupper : Matrix.schattenNorm p (approxSqrt S k) ≤
        (1 + C * (1 / 2 : ℝ) ^ k) * Matrix.schattenNorm p (CFC.sqrt S) := by
      have htri := Matrix.schattenNorm_add_le hp (CFC.sqrt S) (approxSqrt S k - CFC.sqrt S)
      rw [add_sub_cancel] at htri
      linarith
    have hlower : (1 - C * (1 / 2 : ℝ) ^ k) * Matrix.schattenNorm p (CFC.sqrt S) ≤
        Matrix.schattenNorm p (approxSqrt S k) := by
      have htri := Matrix.schattenNorm_add_le hp (approxSqrt S k) (CFC.sqrt S - approxSqrt S k)
      rw [add_sub_cancel] at htri
      have hneg : Matrix.schattenNorm p (CFC.sqrt S - approxSqrt S k) =
          Matrix.schattenNorm p (approxSqrt S k - CFC.sqrt S) := by
        rw [← neg_sub (approxSqrt S k) (CFC.sqrt S), ← neg_one_smul ℝ]
        simpa only [norm_neg, norm_one, one_mul] using
          Matrix.schattenNorm_smul hp_pos (-1 : ℝ) (approxSqrt S k - CFC.sqrt S)
      rw [hneg] at htri
      linarith
    exact ⟨hlower, hupper⟩

open scoped Matrix.Norms.L2Operator in
/-- Power extension of Corollary 2 (`coro:convg_root`) for `approxRoot S q k`: for any PSD `S`,
`q : ℕ`, and `1 ≤ p`, there exist `C, D > 0` such that for all `k : ℕ`,
`(1 - D * (1 / 2) ^ k) * ‖(CFC.sqrt S) ^ q‖_p ≤ ‖approxRoot S q k‖_p ≤ ...`. -/
theorem coro_convg_root_pow {m : ℕ} {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosSemidef)
    (q : ℕ) {p : ℝ} (hp : 1 ≤ p) :
    ∃ C > 0, ∃ D > 0, ∀ k : ℕ,
      (1 - D * (1 / 2 : ℝ) ^ k) * Matrix.schattenNorm p ((CFC.sqrt S) ^ q) ≤
          Matrix.schattenNorm p (approxRoot S q k) ∧
        Matrix.schattenNorm p (approxRoot S q k) ≤
          (1 + C * (1 / 2 : ℝ) ^ k) * Matrix.schattenNorm p ((CFC.sqrt S) ^ q) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  rcases eq_or_ne ((CFC.sqrt S) ^ q) 0 with h0 | hne
  · by_cases hm0 : m = 0
    · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun k ↦ ?_⟩
      subst hm0
      have hA : (CFC.sqrt S) ^ q = 0 := Subsingleton.elim _ _
      have hB : approxRoot S q k = 0 := Subsingleton.elim _ _
      rw [hA, hB, Matrix.schattenNorm_zero hp_pos, mul_zero, mul_zero]
      exact ⟨le_rfl, le_rfl⟩
    · have hS0 : S = 0 := by
        have hpow : (CFC.sqrt S) ^ q = 0 := h0
        rcases q with _ | q'
        · rw [pow_zero] at hpow
          have h10 := congrFun (congrFun hpow ⟨0, Nat.pos_of_ne_zero hm0⟩)
            ⟨0, Nat.pos_of_ne_zero hm0⟩
          simp at h10
        · have hsqrt0 : CFC.sqrt S = 0 := by
            let Φ := Unitary.conjStarAlgAut ℝ (Matrix (Fin m) (Fin m) ℝ)
              hS.isHermitian.eigenvectorUnitary
            have hdiag_pow : (CFC.sqrt S) ^ (q' + 1) =
                Φ (Matrix.diagonal fun i ↦
                  Real.sqrt (hS.isHermitian.eigenvalues i) ^ (q' + 1)) := by
              rw [Matrix.PosSemidef.sqrt_eq_conj_diagonal hS, ← map_pow Φ, Matrix.diagonal_pow]
              rfl
            rw [hdiag_pow] at hpow
            have hdiag0 : Matrix.diagonal (fun i : Fin m ↦
                Real.sqrt (hS.isHermitian.eigenvalues i) ^ (q' + 1)) = 0 := by
              have hsym := congrArg Φ.symm hpow
              change Φ.symm (Φ _) = Φ.symm 0 at hsym
              rwa [StarAlgEquiv.symm_apply_apply, map_zero] at hsym
            rw [Matrix.PosSemidef.sqrt_eq_conj_diagonal hS]
            convert map_zero Φ
            ext i j
            by_cases hij : i = j
            · subst hij
              have hi0 := congrFun (congrFun hdiag0 i) i
              simp only [Matrix.diagonal_apply_eq, Matrix.zero_apply,
                pow_eq_zero_iff (Nat.succ_ne_zero q')] at hi0
              simp [hi0]
            · simp [Matrix.diagonal_apply_ne _ hij]
          rw [← CFC.sqrt_mul_sqrt_self S, hsqrt0, Matrix.zero_mul]
      subst hS0
      rcases q with _ | q'
      · have h10 := congrFun (congrFun h0 ⟨0, Nat.pos_of_ne_zero hm0⟩)
          ⟨0, Nat.pos_of_ne_zero hm0⟩
        simp at h10
      · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun k ↦ ?_⟩
        rw [h0]
        simp [approxRoot_def, approxSqrt_def, Matrix.newtonSchulzSqrtApprox_zero,
          zero_pow (Nat.succ_ne_zero q'), hp_pos]
  · obtain ⟨C', hC', hbound⟩ := the_conv_root_pow hS q
    have hm_pos : 0 < Fintype.card (Fin m) := by
      by_contra hm0
      have hm' : m = 0 := by simpa using hm0
      subst hm'
      exact hne (Subsingleton.elim _ 0)
    have hpow_p_pos : 0 < Matrix.schattenNorm p ((CFC.sqrt S) ^ q) :=
      lt_of_le_of_ne (Matrix.schattenNorm_nonneg p ((CFC.sqrt S) ^ q))
        (Ne.symm ((Matrix.schattenNorm_eq_zero_iff hp_pos).not.mpr hne))
    let s : ℝ := (Fintype.card (Fin m) : ℝ) ^ (1 / p)
    have hs_pos : 0 < s := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hm_pos) _
    let C : ℝ := s * C' / Matrix.schattenNorm p ((CFC.sqrt S) ^ q)
    have hC_pos : 0 < C := div_pos (mul_pos hs_pos hC') hpow_p_pos
    refine ⟨C, hC_pos, C, hC_pos, fun k ↦ ?_⟩
    have hdiff : Matrix.schattenNorm p (approxRoot S q k - (CFC.sqrt S) ^ q) ≤
        C * (1 / 2 : ℝ) ^ k * Matrix.schattenNorm p ((CFC.sqrt S) ^ q) := by
      calc
        Matrix.schattenNorm p (approxRoot S q k - (CFC.sqrt S) ^ q)
            ≤ s * ‖approxRoot S q k - (CFC.sqrt S) ^ q‖ :=
              Matrix.schattenNorm_le_card_rpow_mul_l2_opNorm hp_pos _
        _ ≤ s * (C' * (1 / 2 : ℝ) ^ k) := mul_le_mul_of_nonneg_left (hbound k) hs_pos.le
        _ = C * (1 / 2 : ℝ) ^ k * Matrix.schattenNorm p ((CFC.sqrt S) ^ q) := by
            dsimp [C]; field_simp [hpow_p_pos.ne']
    have hupper : Matrix.schattenNorm p (approxRoot S q k) ≤
        (1 + C * (1 / 2 : ℝ) ^ k) * Matrix.schattenNorm p ((CFC.sqrt S) ^ q) := by
      have htri := Matrix.schattenNorm_add_le hp ((CFC.sqrt S) ^ q)
        (approxRoot S q k - (CFC.sqrt S) ^ q)
      rw [add_sub_cancel] at htri
      linarith
    have hlower : (1 - C * (1 / 2 : ℝ) ^ k) * Matrix.schattenNorm p ((CFC.sqrt S) ^ q) ≤
        Matrix.schattenNorm p (approxRoot S q k) := by
      have htri := Matrix.schattenNorm_add_le hp (approxRoot S q k)
        ((CFC.sqrt S) ^ q - approxRoot S q k)
      rw [add_sub_cancel] at htri
      have hneg : Matrix.schattenNorm p ((CFC.sqrt S) ^ q - approxRoot S q k) =
          Matrix.schattenNorm p (approxRoot S q k - (CFC.sqrt S) ^ q) := by
        rw [← neg_sub (approxRoot S q k) ((CFC.sqrt S) ^ q), ← neg_one_smul ℝ]
        simpa only [norm_neg, norm_one, one_mul] using
          Matrix.schattenNorm_smul hp_pos (-1 : ℝ) (approxRoot S q k - (CFC.sqrt S) ^ q)
      rw [hneg] at htri
      linarith
    exact ⟨hlower, hupper⟩

end SqrtApprox

end Papers.arxiv_2505_15407
