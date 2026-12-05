module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao Shan Chen, Hongguo Xu, "Combined
   perturbation bounds for eigenstructure of Hermitian matrices and singular structure of
   general matrices", arXiv:2509.10688v1, https://arxiv.org/abs/2509.10688v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_10688.HermitianBounds

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.MetricSpace.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Canonical-Angle and Local Single-Block Hermitian Perturbation Bounds

This module formalizes under standard Lean axioms the canonical-angle comparisons (Davis–Kahan
and Li–Sun), multi-block operator-sine combined bound, local single-block Hermitian perturbation
bounds, and the explicit $3 \times 3$ joint non-vacuity witness of Xiao Shan Chen and Hongguo Xu
(`arXiv:2509.10688`, Section 2 lines 570–756).

## Main declarations

- `Papers.«arxiv-2509.10688».sinThetaFrob_and_frame_dist_colSlice`: complementary-slice expansion
  of $\sin\Theta_F(U_j(0), U_j(1))$ and Pythagorean frame-distance identity.
- `Papers.«arxiv-2509.10688».li_sun_combined_bound` and
  `Papers.«arxiv-2509.10688».davis_kahan_sinThetaFrob_le`: Li–Sun single-subspace combined bound
  and Davis–Kahan $\sin\Theta$ perturbation theorem.
- `Papers.«arxiv-2509.10688».deltaCrossBlock` and
  `Papers.«arxiv-2509.10688».hermitian_multi_block_sinThetaOp_bound`: multi-block canonical-angle
  combined bound via Li–Sun.
- `Papers.«arxiv-2509.10688».hermitian_single_block_combined_bound`,
  `Papers.«arxiv-2509.10688».hermitian_single_block_sinTheta_combined_bound`,
  `Papers.«arxiv-2509.10688».hermitian_single_block_sinTheta_le`,
  `Papers.«arxiv-2509.10688».hermitian_single_block_combined_bound_of_lt_div_three`, and
  `Papers.«arxiv-2509.10688».exists_hermitian_single_block_mvt_bound`: local single-block combined
  perturbation bounds, canonical-angle corollaries, $\delta_j(0)/3$ sufficiency criterion, and
  mean-value-theorem bound.
- `Papers.«arxiv-2509.10688».exists_hermitian_3x3_block_witness`: explicit non-degenerate
  $3 \times 3$ Hermitian two-block perturbation witness certifying joint satisfiability of all
  hypotheses.

## Source correspondence

- `combinedbounds-arXiv.tex`, Section 2: Remark 2.4
  (Eqs. (2.18)–(2.19)), Theorem 2.2 (Eq. (2.20)), Corollary 2.1 (Eqs. (2.26)–(2.27)),
  Remark 2.5, Remark 2.6.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators ComplexConjugate InnerProductSpace Matrix Topology

namespace Papers.arxiv_2509_10688

/-! ### 1. Canonical-Angle Decomposition, Davis–Kahan, Li–Sun, and Multi-Block Sine Bound -/

/-- Multi-block complementary-slice expansion of `sinThetaFrob` for unitary `U₀, U₁`:
`sinThetaFrob (colSlice U₀ j) (colSlice U₁ j) ^ 2 = ∑ i ∈ univ.erase j, ‖(colSlice U₀ i)ᴴ U₁_j‖_F^2`
together with the exact Pythagorean frame-distance identity and sine lower bound. -/
theorem sinThetaFrob_and_frame_dist_colSlice {k : ℕ} {r : Fin k → ℕ}
    {U₀ U₁ : Matrix (Fin (∑ i, r i)) (Fin (∑ i, r i)) ℂ}
    (hU₀ : U₀ ∈ Matrix.unitaryGroup (Fin (∑ i, r i)) ℂ)
    (hU₁ : U₁ ∈ Matrix.unitaryGroup (Fin (∑ i, r i)) ℂ) (j : Fin k) :
    sinThetaFrob (colSlice U₀ j) (colSlice U₁ j) ^ 2 =
      ∑ i ∈ Finset.univ.erase j, frobNorm ((colSlice U₀ i)ᴴ * colSlice U₁ j) ^ 2 ∧
    frobNorm (colSlice U₁ j - colSlice U₀ j) ^ 2 =
      frobNorm ((colSlice U₀ j)ᴴ * colSlice U₁ j - 1) ^ 2 +
        ∑ i ∈ Finset.univ.erase j, frobNorm ((colSlice U₀ i)ᴴ * colSlice U₁ j) ^ 2 ∧
    sinThetaFrob (colSlice U₀ j) (colSlice U₁ j) ^ 2 ≤
      frobNorm (colSlice U₁ j - colSlice U₀ j) ^ 2 := by
  have h0 := colSlice_orthonormalCols_of_mem_unitaryGroup hU₀ j
  have h1 := colSlice_orthonormalCols_of_mem_unitaryGroup hU₁ j
  have hnorm1 : frobNorm (colSlice U₁ j) ^ 2 = (r j : ℝ) := by
    rw [frobNorm_sq_eq_re_trace, h1, Matrix.trace_one]; simp
  have hsplit := frobNorm_left_slices_sq hU₀ (colSlice U₁ j)
  rw [hnorm1, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hsplit
  have hsin : sinThetaFrob (colSlice U₀ j) (colSlice U₁ j) ^ 2 =
      ∑ i ∈ Finset.univ.erase j, frobNorm ((colSlice U₀ i)ᴴ * colSlice U₁ j) ^ 2 := by
    rw [sinThetaFrob_sq_eq_card_sub_frobNorm_sq h0 h1, Fintype.card_fin]
    linarith
  have hpyth := frobNorm_sub_sq_eq_frobNorm_overlap_sub_one_sq_add_sinThetaFrob_sq h0 h1
  exact ⟨hsin, hpyth.trans (by rw [hsin]), sinThetaFrob_sq_le_frobNorm_sub_sq h0 h1⟩

private theorem sinThetaFrob_comm_of_iso {m r : Type*} [Fintype m] [Fintype r] [DecidableEq r]
    {U₁ U₂ : Matrix m r ℂ} (hU₁ : U₁ᴴ * U₁ = 1) (hU₂ : U₂ᴴ * U₂ = 1) :
    sinThetaFrob U₁ U₂ = sinThetaFrob U₂ U₁ := by
  refine (sq_eq_sq₀ (sinThetaFrob_nonneg _ _) (sinThetaFrob_nonneg _ _)).mp ?_
  rw [sinThetaFrob_sq_eq_card_sub_frobNorm_sq hU₁ hU₂,
    sinThetaFrob_sq_eq_card_sub_frobNorm_sq hU₂ hU₁,
    ← frobNorm_conjTranspose (U₁ᴴ * U₂), Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]

private theorem frobNorm_compl_split_sq {n r₁ r₂ q : Type*} [Fintype n] [DecidableEq n]
    [Fintype r₁] [Fintype r₂] [Fintype q] {V₁ : Matrix n r₁ ℂ} {V₂ : Matrix n r₂ ℂ}
    (hsum : V₁ * V₁ᴴ + V₂ * V₂ᴴ = 1) (M : Matrix n q ℂ) :
    frobNorm M ^ 2 = frobNorm (V₁ᴴ * M) ^ 2 + frobNorm (V₂ᴴ * M) ^ 2 := by
  rw [frobNorm_sq_eq_re_trace, frobNorm_sq_eq_re_trace, frobNorm_sq_eq_re_trace]
  have hid : ((V₁ᴴ * M)ᴴ * (V₁ᴴ * M)) + ((V₂ᴴ * M)ᴴ * (V₂ᴴ * M)) = Mᴴ * M := by
    calc ((V₁ᴴ * M)ᴴ * (V₁ᴴ * M)) + ((V₂ᴴ * M)ᴴ * (V₂ᴴ * M))
        = Mᴴ * (V₁ * V₁ᴴ + V₂ * V₂ᴴ) * M := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = Mᴴ * M := by rw [hsum, Matrix.mul_one]
  rw [← Complex.add_re, ← Matrix.trace_add, hid]

private theorem li_sun_overlap_commutator_bound {m d : ℕ} (hd : 0 < d)
    {M₁ M₂ : Matrix (Fin d) (Fin d) ℂ} (hM₁ : M₁.IsHermitian) (hM₂ : M₂.IsHermitian)
    {U₁ U₂ : Matrix (Fin m) (Fin d) ℂ} (hU₁ : U₁ᴴ * U₁ = 1) (hU₂ : U₂ᴴ * U₂ = 1) :
    (1 - sinThetaOp U₁ U₂ ^ 2) * frobNorm (eigDown M₂ - eigDown M₁) ^ 2 ≤
      frobNorm (M₂ * (U₂ᴴ * U₁) - (U₂ᴴ * U₁) * M₁) ^ 2 := by
  let X : Matrix (Fin d) (Fin d) ℂ := U₂ᴴ * U₁
  obtain ⟨⟨Q₁, hQ₁⟩, ⟨Q₂, hQ₂⟩, hX⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary X
  let s : Fin d → ℝ := fun a ↦ (Matrix.toEuclideanLin X).singularValues a.1
  have hs_nonneg : ∀ a, 0 ≤ s a := fun a ↦ LinearMap.singularValues_nonneg _ a.1
  have hX' : X = Q₁ * Matrix.diagonal (fun a ↦ (s a : ℂ)) * Q₂ := hX
  let hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  let s_min : ℝ := Finset.univ.inf' hne s
  obtain ⟨a₀, _, ha₀⟩ := Finset.exists_mem_eq_inf' hne s
  have hs_min_nonneg : 0 ≤ s_min := by dsimp only [s_min]; rw [ha₀]; exact hs_nonneg a₀
  have hs_min_le : ∀ a, s_min ≤ s a := fun a ↦ Finset.inf'_le s (Finset.mem_univ a)
  have hQ₁s : Q₁ᴴ ∈ Matrix.unitaryGroup (Fin d) ℂ := Unitary.star_mem hQ₁
  have hQ₂s : Q₂ᴴ ∈ Matrix.unitaryGroup (Fin d) ℂ := Unitary.star_mem hQ₂
  have hQ₁l : Q₁ᴴ * Q₁ = 1 := Matrix.mem_unitaryGroup_iff'.mp hQ₁
  have hQ₂r : Q₂ * Q₂ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hQ₂
  have hQ₂l : Q₂ᴴ * Q₂ = 1 := Matrix.mem_unitaryGroup_iff'.mp hQ₂
  let A' : Matrix (Fin d) (Fin d) ℂ := Q₁ᴴ * M₂ * Q₁
  let B' : Matrix (Fin d) (Fin d) ℂ := Q₂ * M₁ * Q₂ᴴ
  have hA' : A'.IsHermitian := by
    simp [A', Matrix.IsHermitian, Matrix.conjTranspose_mul, hM₂.eq, Matrix.mul_assoc]
  have hB' : B'.IsHermitian := by
    simp [B', Matrix.IsHermitian, Matrix.conjTranspose_mul, hM₁.eq, Matrix.mul_assoc]
  let D : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal fun a ↦ (s a : ℂ)
  have hconj : Q₁ᴴ * (M₂ * X - X * M₁) * Q₂ᴴ = A' * D - D * B' := by
    have h1 : Q₁ᴴ * (M₂ * X) * Q₂ᴴ = A' * D := by
      rw [hX']; simp only [A', D, Matrix.mul_assoc]; rw [hQ₂r, Matrix.mul_one]
    have h2 : Q₁ᴴ * (X * M₁) * Q₂ᴴ = D * B' := by
      rw [hX']
      calc Q₁ᴴ * (Q₁ * D * Q₂ * M₁) * Q₂ᴴ = (Q₁ᴴ * Q₁) * D * (Q₂ * M₁ * Q₂ᴴ) := by
            simp only [Matrix.mul_assoc]
        _ = D * B' := by rw [hQ₁l, Matrix.one_mul]
    rw [Matrix.mul_sub, Matrix.sub_mul, h1, h2]
  have hfrob_comm : frobNorm (M₂ * X - X * M₁) ^ 2 = frobNorm (A' * D - D * B') ^ 2 := by
    rw [← hconj, frobNorm_mul_mem_unitaryGroup hQ₂s, frobNorm_mem_unitaryGroup_mul hQ₁s]
  have hpara : 2 * (s_min ^ 2 * frobNorm (A' - B') ^ 2) ≤ 2 * frobNorm (A' * D - D * B') ^ 2 := by
    have hsym : frobNorm (A' * D - D * B') ^ 2 =
        ∑ a : Fin d, ∑ b : Fin d, ‖A' a b * (s a : ℂ) - (s b : ℂ) * B' a b‖ ^ 2 := by
      rw [frobNorm_sq_eq_sum_norm_sq, Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      have hba : (A' * D - D * B') b a = star (A' a b * (s a : ℂ) - (s b : ℂ) * B' a b) := by
        rw [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
        have ha_ent : A' b a = star (A' a b) := by
          simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hA'.eq b) a).symm
        have hb_ent : B' b a = star (B' a b) := by
          simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hB'.eq b) a).symm
        rw [ha_ent, hb_ent]
        simp [mul_comm]
      rw [hba, norm_star]
    have h2 : 2 * frobNorm (A' * D - D * B') ^ 2 =
        ∑ a : Fin d, ∑ b : Fin d, (‖A' a b * (s b : ℂ) - (s a : ℂ) * B' a b‖ ^ 2 +
          ‖A' a b * (s a : ℂ) - (s b : ℂ) * B' a b‖ ^ 2) := by
      calc 2 * frobNorm (A' * D - D * B') ^ 2
          = frobNorm (A' * D - D * B') ^ 2 + frobNorm (A' * D - D * B') ^ 2 := two_mul _
        _ = (∑ a : Fin d, ∑ b : Fin d, ‖(A' * D - D * B') a b‖ ^ 2) +
              ∑ a : Fin d, ∑ b : Fin d, ‖A' a b * (s a : ℂ) - (s b : ℂ) * B' a b‖ ^ 2 :=
            congrArg₂ (· + ·) (frobNorm_sq_eq_sum_norm_sq _) hsym
        _ = _ := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
    rw [h2, frobNorm_sq_eq_sum_norm_sq, ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ ↦ ?_
    have hident : ‖A' a b * (s b : ℂ) - (s a : ℂ) * B' a b‖ ^ 2 +
        ‖A' a b * (s a : ℂ) - (s b : ℂ) * B' a b‖ ^ 2 =
        ((s a + s b) ^ 2 / 2) * ‖A' a b - B' a b‖ ^ 2 +
          ((s a - s b) ^ 2 / 2) * ‖A' a b + B' a b‖ ^ 2 := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
        Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hident, Matrix.sub_apply]
    have hsum_s : 2 * s_min ^ 2 ≤ (s a + s b) ^ 2 / 2 := by
      nlinarith [hs_min_le a, hs_min_le b, hs_min_nonneg]
    have hpos_r : 0 ≤ ((s a - s b) ^ 2 / 2) * ‖A' a b + B' a b‖ ^ 2 := by positivity
    nlinarith [sq_nonneg ‖A' a b - B' a b‖]
  have hsmin_comm : s_min ^ 2 * frobNorm (eigDown M₂ - eigDown M₁) ^ 2 ≤
      frobNorm (M₂ * X - X * M₁) ^ 2 := by
    have heigA : eigDown A' = eigDown M₂ := eigDown_conjTranspose_unitary_conj hQ₁ hM₂
    have heigB : eigDown B' = eigDown M₁ := eigDown_unitary_conj hQ₂ hM₁
    rw [hfrob_comm, ← heigA, ← heigB]
    have h1 : s_min ^ 2 * frobNorm (eigDown A' - eigDown B') ^ 2 ≤
        s_min ^ 2 * frobNorm (A' - B') ^ 2 :=
      mul_le_mul_of_nonneg_left (frobNorm_eigDown_sub_sq_le hB' hA') (sq_nonneg s_min)
    linarith
  have hcos : 1 - sinThetaOp U₁ U₂ ^ 2 ≤ s_min ^ 2 := by
    let S := sinThetaMat U₁ U₂
    have hSS : Q₂ * (S * S) * Q₂ᴴ = Matrix.diagonal fun a ↦ ((1 - s a ^ 2 : ℝ) : ℂ) := by
      have hgram : U₁ᴴ * U₂ * U₂ᴴ * U₁ = Xᴴ * X := by
        simp only [X, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.mul_assoc]
      have hXX : Xᴴ * X = Q₂ᴴ * Matrix.diagonal (fun a ↦ ((s a ^ 2 : ℝ) : ℂ)) * Q₂ := by
        rw [hX']
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        congr 1
        rw [← Matrix.mul_assoc Q₁ᴴ, hQ₁l, Matrix.one_mul, ← Matrix.mul_assoc,
          Matrix.diagonal_conjTranspose, Pi.star_def, Matrix.diagonal_mul_diagonal]
        congr 1; funext a; simp [RCLike.star_def, sq]
      rw [sinThetaMat_mul_self hU₁ hU₂, hgram, hXX, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_one, hQ₂r]
      have hmid : Q₂ * (Q₂ᴴ * Matrix.diagonal (fun a ↦ ((s a ^ 2 : ℝ) : ℂ)) * Q₂) * Q₂ᴴ =
          Matrix.diagonal fun a ↦ ((s a ^ 2 : ℝ) : ℂ) := by
        calc Q₂ * (Q₂ᴴ * Matrix.diagonal (fun a ↦ ((s a ^ 2 : ℝ) : ℂ)) * Q₂) * Q₂ᴴ
            = (Q₂ * Q₂ᴴ) * Matrix.diagonal (fun a ↦ ((s a ^ 2 : ℝ) : ℂ)) * (Q₂ * Q₂ᴴ) := by
              simp only [Matrix.mul_assoc]
          _ = Matrix.diagonal fun a ↦ ((s a ^ 2 : ℝ) : ℂ) := by
              rw [hQ₂r, Matrix.one_mul, Matrix.mul_one]
      rw [hmid]; ext a b
      obtain rfl | hab := eq_or_ne a b
      · simp
      · simp [Matrix.one_apply_ne hab, Matrix.diagonal_apply_ne _ hab]
    have hopQ₂ : opNorm Q₂ ≤ 1 := by
      simpa using opNorm_conjTranspose_mul_le_one (U₁ := (1 : Matrix (Fin d) (Fin d) ℂ))
        (by simp) hQ₂l
    have hent : 1 - s a₀ ^ 2 ≤ opNorm (Q₂ * (S * S) * Q₂ᴴ) := by
      open scoped Matrix.Norms.L2Operator in
      have hle := Matrix.norm_apply_le_l2_opNorm (Q₂ * (S * S) * Q₂ᴴ) a₀ a₀
      have hdiag : ‖(Q₂ * (S * S) * Q₂ᴴ) a₀ a₀‖ = |1 - s a₀ ^ 2| := by
        rw [hSS, Matrix.diagonal_apply_eq, Complex.norm_real, Real.norm_eq_abs]
      have hop_eq : ‖Q₂ * (S * S) * Q₂ᴴ‖ = opNorm (Q₂ * (S * S) * Q₂ᴴ) := rfl
      exact (le_abs_self _).trans (hdiag ▸ hop_eq ▸ hle)
    have hop_le : opNorm (Q₂ * (S * S) * Q₂ᴴ) ≤ sinThetaOp U₁ U₂ ^ 2 := by
      calc opNorm (Q₂ * (S * S) * Q₂ᴴ)
          ≤ opNorm (Q₂ * (S * S)) * opNorm Q₂ᴴ := opNorm_mul_le _ _
        _ ≤ (opNorm Q₂ * opNorm (S * S)) * opNorm Q₂ := by
            rw [opNorm_conjTranspose]
            exact mul_le_mul_of_nonneg_right (opNorm_mul_le _ _) (opNorm_nonneg Q₂)
        _ ≤ (1 * opNorm (S * S)) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_right hopQ₂ (opNorm_nonneg _)) hopQ₂
              (opNorm_nonneg _) (mul_nonneg zero_le_one (opNorm_nonneg _))
        _ = opNorm (S * S) := by ring
        _ ≤ opNorm S * opNorm S := opNorm_mul_le S S
        _ = sinThetaOp U₁ U₂ ^ 2 := by rw [sinThetaOp_def, sq]
    have hs_eq : s_min = s a₀ := ha₀
    rw [hs_eq]; linarith
  exact (mul_le_mul_of_nonneg_right hcos (sq_nonneg _)).trans hsmin_comm

/-- **Li–Sun single-subspace combined perturbation bound**: for Hermitian `A, Atilde` with
invariant orthonormal eigenframe `U₁` of `A` (`0 < r₁`) and complementary orthonormal eigenframes
`Utilde₁, Utilde₂` of `Atilde`,
`(1 - ‖sin Θ(U₁, Utilde₁)‖_2^2) ‖Eig^↓(Utilde₁ᴴ Atilde Utilde₁) - Eig^↓(U₁ᴴ A U₁)‖_F^2 +
δ₁₂^2 ‖sin Θ(U₁, Utilde₁)‖_F^2 ≤ ‖(Atilde - A) U₁‖_F^2`. -/
theorem li_sun_combined_bound {n r₁ r₂ : ℕ} (hr₁ : 0 < r₁)
    {A Atilde : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (hAtilde : Atilde.IsHermitian)
    {U₁ Utilde₁ : Matrix (Fin n) (Fin r₁) ℂ} {Utilde₂ : Matrix (Fin n) (Fin r₂) ℂ}
    (hU₁ : U₁ᴴ * U₁ = 1) (hUtilde₁ : Utilde₁ᴴ * Utilde₁ = 1) (hUtilde₂ : Utilde₂ᴴ * Utilde₂ = 1)
    (hcompl : Utilde₁ * Utilde₁ᴴ + Utilde₂ * Utilde₂ᴴ = 1)
    (hinv₁ : A * U₁ = U₁ * (U₁ᴴ * A * U₁))
    (hinv_t₁ : Atilde * Utilde₁ = Utilde₁ * (Utilde₁ᴴ * Atilde * Utilde₁))
    (hinv_t₂ : Atilde * Utilde₂ = Utilde₂ * (Utilde₂ᴴ * Atilde * Utilde₂)) :
    (1 - sinThetaOp U₁ Utilde₁ ^ 2) *
        frobNorm (eigDown (Utilde₁ᴴ * Atilde * Utilde₁) - eigDown (U₁ᴴ * A * U₁)) ^ 2 +
      specGap (U₁ᴴ * A * U₁) (Utilde₂ᴴ * Atilde * Utilde₂) ^ 2 * sinThetaFrob U₁ Utilde₁ ^ 2 ≤
      frobNorm ((Atilde - A) * U₁) ^ 2 := by
  let M₁ := U₁ᴴ * A * U₁
  let Mtilde₁ := Utilde₁ᴴ * Atilde * Utilde₁
  let Mtilde₂ := Utilde₂ᴴ * Atilde * Utilde₂
  have hM₁ : M₁.IsHermitian := by
    simp [M₁, Matrix.IsHermitian, Matrix.conjTranspose_mul, hA.eq, Matrix.mul_assoc]
  have hMtilde₁ : Mtilde₁.IsHermitian := by
    simp [Mtilde₁, Matrix.IsHermitian, Matrix.conjTranspose_mul, hAtilde.eq, Matrix.mul_assoc]
  have hMtilde₂ : Mtilde₂.IsHermitian := by
    simp [Mtilde₂, Matrix.IsHermitian, Matrix.conjTranspose_mul, hAtilde.eq, Matrix.mul_assoc]
  have hleft₁ : Utilde₁ᴴ * ((Atilde - A) * U₁) =
      Mtilde₁ * (Utilde₁ᴴ * U₁) - (Utilde₁ᴴ * U₁) * M₁ := by
    have ht : Utilde₁ᴴ * Atilde = Mtilde₁ * Utilde₁ᴴ := by
      have hc := congrArg Matrix.conjTranspose hinv_t₁
      simpa [Mtilde₁, Matrix.conjTranspose_mul, hAtilde.eq, hMtilde₁.eq, Matrix.mul_assoc] using hc
    calc Utilde₁ᴴ * ((Atilde - A) * U₁)
        = (Utilde₁ᴴ * Atilde) * U₁ - Utilde₁ᴴ * (A * U₁) := by
          rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
      _ = Mtilde₁ * (Utilde₁ᴴ * U₁) - (Utilde₁ᴴ * U₁) * M₁ := by
          rw [ht, hinv₁]; simp only [M₁, Matrix.mul_assoc]
  have hleft₂ : Utilde₂ᴴ * ((Atilde - A) * U₁) =
      -((Utilde₂ᴴ * U₁) * M₁ - Mtilde₂ * (Utilde₂ᴴ * U₁)) := by
    have ht : Utilde₂ᴴ * Atilde = Mtilde₂ * Utilde₂ᴴ := by
      have hc := congrArg Matrix.conjTranspose hinv_t₂
      simpa [Mtilde₂, Matrix.conjTranspose_mul, hAtilde.eq, hMtilde₂.eq, Matrix.mul_assoc] using hc
    calc Utilde₂ᴴ * ((Atilde - A) * U₁)
        = (Utilde₂ᴴ * Atilde) * U₁ - Utilde₂ᴴ * (A * U₁) := by
          rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
      _ = Mtilde₂ * (Utilde₂ᴴ * U₁) - (Utilde₂ᴴ * U₁) * M₁ := by
          rw [ht, hinv₁]; simp only [M₁, Matrix.mul_assoc]
      _ = -((Utilde₂ᴴ * U₁) * M₁ - Mtilde₂ * (Utilde₂ᴴ * U₁)) := by abel
  have hb1 : (1 - sinThetaOp U₁ Utilde₁ ^ 2) * frobNorm (eigDown Mtilde₁ - eigDown M₁) ^ 2 ≤
      frobNorm (Utilde₁ᴴ * ((Atilde - A) * U₁)) ^ 2 := by
    rw [hleft₁]
    exact li_sun_overlap_commutator_bound hr₁ hM₁ hMtilde₁ hU₁ hUtilde₁
  have hb2 : specGap M₁ Mtilde₂ ^ 2 * sinThetaFrob U₁ Utilde₁ ^ 2 ≤
      frobNorm (Utilde₂ᴴ * ((Atilde - A) * U₁)) ^ 2 := by
    rw [sinThetaFrob_comm_of_iso hU₁ hUtilde₁,
      sinThetaFrob_sq_eq_frobNorm_compl_mul_sq hUtilde₁ hcompl hU₁]
    rcases Nat.eq_zero_or_pos r₂ with rfl | hr₂
    · have hz : frobNorm (Utilde₂ᴴ * U₁) = 0 := by
        refine (sq_eq_zero_iff.mp ?_)
        rw [frobNorm_sq_eq_sum_norm_sq]; simp
      rw [hz, zero_pow two_ne_zero, mul_zero]; exact sq_nonneg _
    · rw [hleft₂, frobNorm_neg]
      exact specGap_sq_mul_frobNorm_sq_le_commutator_sq hr₂ hr₁ hMtilde₂ hM₁ (Utilde₂ᴴ * U₁)
  rw [frobNorm_compl_split_sq hcompl ((Atilde - A) * U₁)]
  exact add_le_add hb1 hb2

/-- **Davis–Kahan sin-Theta perturbation bound**: under `0 < δ₁₂`,
`sinThetaFrob U₁ Utilde₁ ≤ (1 / δ₁₂) * frobNorm ((Atilde - A) * U₁)`. -/
theorem davis_kahan_sinThetaFrob_le {n r₁ r₂ : ℕ}
    {A Atilde : Matrix (Fin n) (Fin n) ℂ} (hAtilde : Atilde.IsHermitian)
    {U₁ Utilde₁ : Matrix (Fin n) (Fin r₁) ℂ} {Utilde₂ : Matrix (Fin n) (Fin r₂) ℂ}
    (hU₁ : U₁ᴴ * U₁ = 1) (hUtilde₁ : Utilde₁ᴴ * Utilde₁ = 1)
    (hcompl : Utilde₁ * Utilde₁ᴴ + Utilde₂ * Utilde₂ᴴ = 1)
    (hA : A.IsHermitian) (hinv₁ : A * U₁ = U₁ * (U₁ᴴ * A * U₁))
    (hinv_t₂ : Atilde * Utilde₂ = Utilde₂ * (Utilde₂ᴴ * Atilde * Utilde₂))
    (hgap : 0 < specGap (U₁ᴴ * A * U₁) (Utilde₂ᴴ * Atilde * Utilde₂)) :
    sinThetaFrob U₁ Utilde₁ ≤
      (1 / specGap (U₁ᴴ * A * U₁) (Utilde₂ᴴ * Atilde * Utilde₂)) *
        frobNorm ((Atilde - A) * U₁) := by
  rcases Nat.eq_zero_or_pos r₁ with rfl | hr₁
  · have hz : sinThetaFrob U₁ Utilde₁ = 0 := by
      refine sq_eq_zero_iff.mp ?_
      rw [sinThetaFrob_def, frobNorm_sq_eq_sum_norm_sq]; simp
    rw [hz]; exact mul_nonneg (one_div_nonneg.mpr hgap.le) (frobNorm_nonneg _)
  rcases Nat.eq_zero_or_pos r₂ with rfl | hr₂
  · have hz : sinThetaFrob U₁ Utilde₁ = 0 := by
      refine sq_eq_zero_iff.mp ?_
      rw [sinThetaFrob_comm_of_iso hU₁ hUtilde₁,
        sinThetaFrob_sq_eq_frobNorm_compl_mul_sq hUtilde₁ hcompl hU₁,
        frobNorm_sq_eq_sum_norm_sq]; simp
    rw [hz]; exact mul_nonneg (one_div_nonneg.mpr hgap.le) (frobNorm_nonneg _)
  let M₁ := U₁ᴴ * A * U₁
  let Mtilde₂ := Utilde₂ᴴ * Atilde * Utilde₂
  have hM₁ : M₁.IsHermitian := by
    simp [M₁, Matrix.IsHermitian, Matrix.conjTranspose_mul, hA.eq, Matrix.mul_assoc]
  have hMtilde₂ : Mtilde₂.IsHermitian := by
    simp [Mtilde₂, Matrix.IsHermitian, Matrix.conjTranspose_mul, hAtilde.eq, Matrix.mul_assoc]
  have ht : Utilde₂ᴴ * Atilde = Mtilde₂ * Utilde₂ᴴ := by
    have hc := congrArg Matrix.conjTranspose hinv_t₂
    simpa [Mtilde₂, Matrix.conjTranspose_mul, hAtilde.eq, hMtilde₂.eq, Matrix.mul_assoc] using hc
  have hleft₂ : Utilde₂ᴴ * ((Atilde - A) * U₁) =
      -((Utilde₂ᴴ * U₁) * M₁ - Mtilde₂ * (Utilde₂ᴴ * U₁)) := by
    calc Utilde₂ᴴ * ((Atilde - A) * U₁)
        = (Utilde₂ᴴ * Atilde) * U₁ - Utilde₂ᴴ * (A * U₁) := by
          rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
      _ = -((Utilde₂ᴴ * U₁) * M₁ - Mtilde₂ * (Utilde₂ᴴ * U₁)) := by
          rw [ht, hinv₁]; simp only [M₁, Matrix.mul_assoc]; abel
  have hsq : (specGap M₁ Mtilde₂ * sinThetaFrob U₁ Utilde₁) ^ 2 ≤
      frobNorm ((Atilde - A) * U₁) ^ 2 := by
    rw [mul_pow, sinThetaFrob_comm_of_iso hU₁ hUtilde₁,
      sinThetaFrob_sq_eq_frobNorm_compl_mul_sq hUtilde₁ hcompl hU₁]
    calc specGap M₁ Mtilde₂ ^ 2 * frobNorm (Utilde₂ᴴ * U₁) ^ 2
        ≤ frobNorm ((Utilde₂ᴴ * U₁) * M₁ - Mtilde₂ * (Utilde₂ᴴ * U₁)) ^ 2 :=
          specGap_sq_mul_frobNorm_sq_le_commutator_sq hr₂ hr₁ hMtilde₂ hM₁ (Utilde₂ᴴ * U₁)
      _ = frobNorm (Utilde₂ᴴ * ((Atilde - A) * U₁)) ^ 2 := by rw [hleft₂, frobNorm_neg]
      _ ≤ frobNorm ((Atilde - A) * U₁) ^ 2 := by
          rw [frobNorm_compl_split_sq hcompl ((Atilde - A) * U₁)]
          linarith [sq_nonneg (frobNorm (Utilde₁ᴴ * ((Atilde - A) * U₁)))]
  have hle := le_of_sq_le_sq hsq (frobNorm_nonneg _)
  rwa [one_div, inv_mul_eq_div, le_div_iff₀' hgap]

/-- Cross-endpoint block spectral gap
$\delta_j = \min_{\lambda_1 \in \lambda(\Lambda_j(0)),\, \lambda_2 \in \bigcup_{i \neq j}
\lambda(\Lambda_i(1))} |\lambda_1 - \lambda_2|$. -/
def deltaCrossBlock {k : ℕ} {r : Fin k → ℕ}
    (Λ : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ) (j : Fin k) : ℝ :=
  sInf { d : ℝ | ∃ i : Fin k, i ≠ j ∧ d = specGap (Λ j 0) (Λ i 1) }

/-- Definitional expansion of `deltaCrossBlock`. -/
theorem deltaCrossBlock_def {k : ℕ} {r : Fin k → ℕ}
    (Λ : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ) (j : Fin k) :
    deltaCrossBlock Λ j = sInf { d : ℝ | ∃ i : Fin k, i ≠ j ∧ d = specGap (Λ j 0) (Λ i 1) } :=
  by rfl

private theorem exists_unitary_conj_eigDown_fin {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ}
    (hM : M.IsHermitian) :
    ∃ Q : Matrix (Fin d) (Fin d) ℂ, Q ∈ Matrix.unitaryGroup (Fin d) ℂ ∧
      M = Q * Matrix.reindex (finCongr (Fintype.card_fin d)) (finCongr (Fintype.card_fin d))
        (eigDown M) * Qᴴ := by
  let e : Fin (Fintype.card (Fin d)) ≃ Fin d :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))
  let σ : Fin d ≃ Fin d := (finCongr (Fintype.card_fin d)).symm.trans e
  let G : Matrix (Fin d) (Fin d) ℂ := hM.eigenvectorUnitary.1
  let P : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun a b ↦ if b = σ.symm a then 1 else 0
  have hP_unit : P ∈ Matrix.unitaryGroup (Fin d) ℂ := by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    ext a b
    simp only [P, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ a)]
    · simp [eq_comm]
    · intro c _ hc
      have hne : a ≠ σ.symm c := fun h ↦ hc (by rw [h, Equiv.apply_symm_apply])
      simp [hne]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  refine ⟨G * P, (Matrix.unitaryGroup (Fin d) ℂ).mul_mem hM.eigenvectorUnitary.2 hP_unit, ?_⟩
  have hspec : M = G * Matrix.diagonal (fun a ↦ (hM.eigenvalues a : ℂ)) * Gᴴ := by
    simpa [G, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def] using hM.spectral_theorem
  have hdiag : P * Matrix.reindex (finCongr (Fintype.card_fin d))
      (finCongr (Fintype.card_fin d)) (eigDown M) * Pᴴ =
      Matrix.diagonal (fun a ↦ (hM.eigenvalues a : ℂ)) := by
    ext a b
    simp only [Matrix.mul_apply, P, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.reindex_apply, Matrix.submatrix_apply, eigDown_def, eigDownVec_of_isHermitian hM]
    rw [Finset.sum_eq_single (σ.symm b)]
    · simp only [↓reduceIte, star_one, mul_one]
      rw [Finset.sum_eq_single (σ.symm a)]
      · simp only [↓reduceIte, one_mul]
        obtain rfl | hab := eq_or_ne a b
        · simp [σ, Matrix.IsHermitian.eigenvalues, e]
        · have hne : (finCongr (Fintype.card_fin d)).symm (σ.symm a) ≠
              (finCongr (Fintype.card_fin d)).symm (σ.symm b) :=
            (finCongr (Fintype.card_fin d)).symm.injective.ne (σ.symm.injective.ne hab)
          rw [Matrix.diagonal_apply_ne _ hne, Matrix.diagonal_apply_ne _ hab]
      · intro c _ hc; simp [hc]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · intro c _ hc; simp [hc]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  calc M = G * (P * Matrix.reindex (finCongr (Fintype.card_fin d))
        (finCongr (Fintype.card_fin d)) (eigDown M) * Pᴴ) * Gᴴ := by rw [hdiag, ← hspec]
    _ = (G * P) * Matrix.reindex (finCongr (Fintype.card_fin d))
        (finCongr (Fintype.card_fin d)) (eigDown M) * (G * P)ᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Multi-block canonical-angle combined bound deduced by applying Li–Sun across all `k` blocks:
`‖Eig^↓(A + ΔA) - Eig^↓(A)‖_F^2 + ∑ j, (δ_j^2 - ‖Eig^↓(Λ_j(1)) - Eig^↓(Λ_j(0))‖_F^2) *
‖sin Θ(U_j(0), U_j(1))‖_2^2 ≤ ‖ΔA‖_F^2`. -/
theorem hermitian_multi_block_sinThetaOp_bound {k : ℕ} {r : Fin k → ℕ}
    (hr : ∀ j : Fin k, 0 < r j)
    {A ΔA : Matrix (Fin (∑ j, r j)) (Fin (∑ j, r j)) ℂ}
    {U : ℝ → Matrix (Fin (∑ j, r j)) (Fin (∑ j, r j)) ℂ}
    {Λ : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ}
    (hA : A.IsHermitian) (hΔA : ΔA.IsHermitian)
    (hU_unit : ∀ t, U t ∈ Matrix.unitaryGroup (Fin (∑ j, r j)) ℂ)
    (hdecomp : ∀ t : ℝ, A + (t : ℂ) • ΔA = U t * blockDiagMat (fun j ↦ Λ j t) * (U t)ᴴ) :
    frobNorm (eigDown (A + ΔA) - eigDown A) ^ 2 +
      ∑ j : Fin k,
        (deltaCrossBlock Λ j ^ 2 - frobNorm (eigDown (Λ j 1) - eigDown (Λ j 0)) ^ 2) *
          sinThetaOp (colSlice (U 0) j) (colSlice (U 1) j) ^ 2 ≤ frobNorm ΔA ^ 2 := by
  have hΛ_herm : ∀ j t, (Λ j t).IsHermitian :=
    fun j t ↦ isHermitian_block_of_affine_decomp hA hΔA hU_unit hdecomp j t
  have hA0 : A = U 0 * blockDiagMat (fun j ↦ Λ j 0) * (U 0)ᴴ := by simpa using hdecomp 0
  have hA1 : A + ΔA = U 1 * blockDiagMat (fun j ↦ Λ j 1) * (U 1)ᴴ := by simpa using hdecomp 1
  have hper_j : ∀ j : Fin k,
      frobNorm (eigDown (Λ j 1) - eigDown (Λ j 0)) ^ 2 +
        (deltaCrossBlock Λ j ^ 2 - frobNorm (eigDown (Λ j 1) - eigDown (Λ j 0)) ^ 2) *
          sinThetaOp (colSlice (U 0) j) (colSlice (U 1) j) ^ 2 ≤
        frobNorm (ΔA * colSlice (U 0) j) ^ 2 := by
    intro j
    have h0_iso := colSlice_orthonormalCols_of_mem_unitaryGroup (hU_unit 0) j
    have h1_iso := colSlice_orthonormalCols_of_mem_unitaryGroup (hU_unit 1) j
    have hinv0 : A * colSlice (U 0) j = colSlice (U 0) j * Λ j 0 := by
      apply mul_colSlice_eq_colSlice_mul_of_conjTranspose_mul_eq_blockDiagMat (hU_unit 0) _ j
      have hUl : (U 0)ᴴ * U 0 = 1 := Matrix.mem_unitaryGroup_iff'.mp (hU_unit 0)
      calc (U 0)ᴴ * A * U 0
          = ((U 0)ᴴ * U 0) * blockDiagMat (fun i ↦ Λ i 0) * ((U 0)ᴴ * U 0) := by
            rw [hA0]; simp only [Matrix.mul_assoc]
        _ = blockDiagMat (fun i ↦ Λ i 0) := by rw [hUl, Matrix.one_mul, Matrix.mul_one]
    have hinv1 : ∀ i : Fin k, (colSlice (U 1) i)ᴴ * (A + ΔA) = Λ i 1 * (colSlice (U 1) i)ᴴ := by
      intro i
      have hi := mul_colSlice_eq_colSlice_mul_of_conjTranspose_mul_eq_blockDiagMat (hU_unit 1)
        (A := A + ΔA) (L := fun l ↦ Λ l 1) (by
          have hUl : (U 1)ᴴ * U 1 = 1 := Matrix.mem_unitaryGroup_iff'.mp (hU_unit 1)
          calc (U 1)ᴴ * (A + ΔA) * U 1
              = ((U 1)ᴴ * U 1) * blockDiagMat (fun l ↦ Λ l 1) * ((U 1)ᴴ * U 1) := by
                rw [hA1]; simp only [Matrix.mul_assoc]
            _ = blockDiagMat (fun l ↦ Λ l 1) := by rw [hUl, Matrix.one_mul, Matrix.mul_one]) i
      have hAt : (A + ΔA)ᴴ = A + ΔA := by rw [Matrix.conjTranspose_add, hA.eq, hΔA.eq]
      simpa [Matrix.conjTranspose_mul, hAt, (hΛ_herm i 1).eq, Matrix.mul_assoc] using
        congrArg Matrix.conjTranspose hi
    have hblk_eq : ∀ i : Fin k, (colSlice (U 1) i)ᴴ * (ΔA * colSlice (U 0) j) =
        Λ i 1 * ((colSlice (U 1) i)ᴴ * colSlice (U 0) j) -
          ((colSlice (U 1) i)ᴴ * colSlice (U 0) j) * Λ j 0 := fun i ↦ by
      have hsub : ΔA * colSlice (U 0) j = (A + ΔA) * colSlice (U 0) j - A * colSlice (U 0) j := by
        rw [Matrix.add_mul, add_sub_cancel_left]
      rw [hsub, Matrix.mul_sub, ← Matrix.mul_assoc, hinv1 i, hinv0]
      simp only [Matrix.mul_assoc]
    have hdiag_le : (1 - sinThetaOp (colSlice (U 0) j) (colSlice (U 1) j) ^ 2) *
        frobNorm (eigDown (Λ j 1) - eigDown (Λ j 0)) ^ 2 ≤
        frobNorm ((colSlice (U 1) j)ᴴ * (ΔA * colSlice (U 0) j)) ^ 2 := by
      rw [hblk_eq j]
      exact li_sun_overlap_commutator_bound (hr j) (hΛ_herm j 0) (hΛ_herm j 1) h0_iso h1_iso
    have hoff_le : deltaCrossBlock Λ j ^ 2 *
        sinThetaOp (colSlice (U 0) j) (colSlice (U 1) j) ^ 2 ≤
        ∑ i ∈ Finset.univ.erase j,
          frobNorm ((colSlice (U 1) i)ᴴ * (ΔA * colSlice (U 0) j)) ^ 2 := by
      have hsin_eq := (sinThetaFrob_and_frame_dist_colSlice (hU_unit 1) (hU_unit 0) j).1
      rw [sinThetaFrob_comm_of_iso h1_iso h0_iso] at hsin_eq
      have hop_frob : sinThetaOp (colSlice (U 0) j) (colSlice (U 1) j) ^ 2 ≤
          sinThetaFrob (colSlice (U 0) j) (colSlice (U 1) j) ^ 2 :=
        pow_le_pow_left₀ (sinThetaOp_nonneg _ _) (sinThetaOp_le_sinThetaFrob _ _) 2
      have hdc_nonneg : 0 ≤ deltaCrossBlock Λ j :=
        Real.sInf_nonneg fun _ ⟨i, _, hd⟩ ↦ hd ▸ specGap_nonneg _ _
      refine (mul_le_mul_of_nonneg_left hop_frob (sq_nonneg _)).trans ?_
      rw [hsin_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hij : i ≠ j := Finset.ne_of_mem_erase hi
      have hle_dc : deltaCrossBlock Λ j ≤ specGap (Λ j 0) (Λ i 1) :=
        csInf_le ⟨0, fun _ ⟨l, _, hd⟩ ↦ hd ▸ specGap_nonneg _ _⟩ ⟨i, hij, rfl⟩
      have hcomm := specGap_sq_mul_frobNorm_sq_le_commutator_sq (hr i) (hr j)
        (hΛ_herm i 1) (hΛ_herm j 0) ((colSlice (U 1) i)ᴴ * colSlice (U 0) j)
      have hneg : Λ i 1 * ((colSlice (U 1) i)ᴴ * colSlice (U 0) j) -
          ((colSlice (U 1) i)ᴴ * colSlice (U 0) j) * Λ j 0 =
          -(((colSlice (U 1) i)ᴴ * colSlice (U 0) j) * Λ j 0 -
            Λ i 1 * ((colSlice (U 1) i)ᴴ * colSlice (U 0) j)) := by abel
      rw [hblk_eq i, hneg, frobNorm_neg]
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hdc_nonneg hle_dc 2)
        (sq_nonneg _)).trans hcomm
    have hsplit : frobNorm (ΔA * colSlice (U 0) j) ^ 2 =
        frobNorm ((colSlice (U 1) j)ᴴ * (ΔA * colSlice (U 0) j)) ^ 2 +
          ∑ i ∈ Finset.univ.erase j,
            frobNorm ((colSlice (U 1) i)ᴴ * (ΔA * colSlice (U 0) j)) ^ 2 :=
      (frobNorm_left_slices_sq (hU_unit 1) (ΔA * colSlice (U 0) j)).trans
        (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm
    linarith
  have heig_sum : frobNorm (eigDown (A + ΔA) - eigDown A) ^ 2 ≤
      ∑ j : Fin k, frobNorm (eigDown (Λ j 1) - eigDown (Λ j 0)) ^ 2 := by
    choose Q0 hQ0_u hQ0_eq using fun j ↦ exists_unitary_conj_eigDown_fin (hΛ_herm j 0)
    choose Q1 hQ1_u hQ1_eq using fun j ↦ exists_unitary_conj_eigDown_fin (hΛ_herm j 1)
    let D0 : ∀ j : Fin k, Matrix (Fin (r j)) (Fin (r j)) ℂ := fun j ↦
      Matrix.reindex (finCongr (Fintype.card_fin (r j))) (finCongr (Fintype.card_fin (r j)))
        (eigDown (Λ j 0))
    let D1 : ∀ j : Fin k, Matrix (Fin (r j)) (Fin (r j)) ℂ := fun j ↦
      Matrix.reindex (finCongr (Fintype.card_fin (r j))) (finCongr (Fintype.card_fin (r j)))
        (eigDown (Λ j 1))
    have hD_herm : ∀ (t : ℝ) (j : Fin k),
        (Matrix.reindex (finCongr (Fintype.card_fin (r j))) (finCongr (Fintype.card_fin (r j)))
          (eigDown (Λ j t))).IsHermitian := fun t j ↦ by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_reindex]
      ext a b
      obtain rfl | hab := eq_or_ne a b
      · simp [eigDown_def]
      · simp [eigDown_def, hab]
    have hbd0 : blockDiagMat (fun j ↦ Λ j 0) =
        blockDiagMat Q0 * blockDiagMat D0 * (blockDiagMat Q0)ᴴ := by
      rw [blockDiagMat_conjTranspose, blockDiagMat_mul, blockDiagMat_mul]
      congr 1; funext j; exact hQ0_eq j
    have hbd1 : blockDiagMat (fun j ↦ Λ j 1) =
        blockDiagMat Q1 * blockDiagMat D1 * (blockDiagMat Q1)ᴴ := by
      rw [blockDiagMat_conjTranspose, blockDiagMat_mul, blockDiagMat_mul]
      congr 1; funext j; exact hQ1_eq j
    have he0 : eigDown A = eigDown (blockDiagMat D0) := by
      rw [hA0, eigDown_unitary_conj (hU_unit 0) (isHermitian_blockDiagMat fun j ↦ hΛ_herm j 0),
        hbd0, eigDown_unitary_conj (mem_unitaryGroup_blockDiagMat hQ0_u)
          (isHermitian_blockDiagMat (hD_herm 0))]
    have he1 : eigDown (A + ΔA) = eigDown (blockDiagMat D1) := by
      rw [hA1, eigDown_unitary_conj (hU_unit 1) (isHermitian_blockDiagMat fun j ↦ hΛ_herm j 1),
        hbd1, eigDown_unitary_conj (mem_unitaryGroup_blockDiagMat hQ1_u)
          (isHermitian_blockDiagMat (hD_herm 1))]
    rw [he0, he1]
    calc frobNorm (eigDown (blockDiagMat D1) - eigDown (blockDiagMat D0)) ^ 2
        ≤ frobNorm (blockDiagMat D1 - blockDiagMat D0) ^ 2 :=
          frobNorm_eigDown_sub_sq_le (isHermitian_blockDiagMat (hD_herm 0))
            (isHermitian_blockDiagMat (hD_herm 1))
      _ = ∑ j : Fin k, frobNorm (D1 j - D0 j) ^ 2 := by
          rw [← blockDiagMat_sub, frobNorm_blockDiagMat_sq]
      _ = ∑ j : Fin k, frobNorm (eigDown (Λ j 1) - eigDown (Λ j 0)) ^ 2 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hsub : D1 j - D0 j = Matrix.reindex (finCongr (Fintype.card_fin (r j)))
              (finCongr (Fintype.card_fin (r j))) (eigDown (Λ j 1) - eigDown (Λ j 0)) := by
            ext a b; simp [D0, D1]
          rw [hsub, frobNorm_reindex]
  have hrhs_sum : ∑ j : Fin k, frobNorm (ΔA * colSlice (U 0) j) ^ 2 = frobNorm ΔA ^ 2 := by
    have h1 := frobNorm_sq_eq_sum_colSlice (ΔA * U 0)
    simp_rw [colSlice_mul_left] at h1
    rw [← h1, frobNorm_mul_mem_unitaryGroup (hU_unit 0)]
  have hsum_le := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hper_j j
  rw [Finset.sum_add_distrib, hrhs_sum] at hsum_le
  linarith

/-! ### 2. Local Single-Block Combined Bounds, Corollaries, and Mean-Value Bound -/

private theorem single_block_rescale_algebra {δ a e u f : ℝ} (hδ : 0 < δ) (hd : 0 < δ - a)
    (hbase : e ^ 2 + δ ^ 2 * u ^ 2 ≤ ((δ / (δ - a)) * f) ^ 2) :
    (1 - a / δ) ^ 2 * e ^ 2 + (δ - a) ^ 2 * u ^ 2 ≤ f ^ 2 := by
  have hmul := mul_le_mul_of_nonneg_left hbase (sq_nonneg ((δ - a) / δ))
  have hc1 : ((δ - a) / δ) ^ 2 = (1 - a / δ) ^ 2 := by congr 1; field_simp [hδ.ne']
  have hc2 : ((δ - a) / δ) ^ 2 * δ ^ 2 = (δ - a) ^ 2 := by field_simp [hδ.ne']
  have hc3 : ((δ - a) / δ) ^ 2 * ((δ / (δ - a)) * f) ^ 2 = f ^ 2 := by
    field_simp [hδ.ne', hd.ne']
  calc (1 - a / δ) ^ 2 * e ^ 2 + (δ - a) ^ 2 * u ^ 2
      = ((δ - a) / δ) ^ 2 * (e ^ 2 + δ ^ 2 * u ^ 2) := by rw [mul_add, ← mul_assoc, hc2, hc1]
    _ ≤ f ^ 2 := by rwa [hc3] at hmul

/-- **Local single-block Hermitian combined perturbation bound**: when
`opNorm ΔA < deltaBlockMin Λ j₀`,
`(1 - ‖ΔA‖_2 / δ_{j₀,min})^2 ‖Eig^↓(Λ_{j₀}(1)) - Eig^↓(Λ_{j₀}(0))‖_F^2 +
(δ_{j₀,min} - ‖ΔA‖_2)^2 ‖U_{j₀}(1) - U_{j₀}(0)‖_F^2 ≤ ‖ΔA U_{j₀}(0)‖_F^2`. -/
theorem hermitian_single_block_combined_bound {k : ℕ} {r : Fin k → ℕ}
    (hr : ∀ j : Fin k, 0 < r j)
    {A ΔA : Matrix (Fin (∑ j, r j)) (Fin (∑ j, r j)) ℂ}
    {U : ℝ → Matrix (Fin (∑ j, r j)) (Fin (∑ j, r j)) ℂ}
    {Λ : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ}
    (hA : A.IsHermitian) (hΔA : ΔA.IsHermitian)
    (hU_ana : IsEntrywiseAnalytic U) (hΛ_ana : ∀ j, IsEntrywiseAnalytic (Λ j))
    (hU_unit : ∀ t, U t ∈ Matrix.unitaryGroup (Fin (∑ j, r j)) ℂ)
    (hdecomp : ∀ t : ℝ, A + (t : ℂ) • ΔA = U t * blockDiagMat (fun j ↦ Λ j t) * (U t)ᴴ)
    (hgauge : ∀ (j : Fin k) (t : ℝ),
      (colSlice (U t) j)ᴴ * matrixDeriv (fun s ↦ colSlice (U s) j) t = 0)
    {j₀ : Fin k} (hloc : opNorm ΔA < deltaBlockMin Λ j₀) :
    (1 - opNorm ΔA / deltaBlockMin Λ j₀) ^ 2 *
        frobNorm (eigDown (Λ j₀ 1) - eigDown (Λ j₀ 0)) ^ 2 +
      (deltaBlockMin Λ j₀ - opNorm ΔA) ^ 2 *
        frobNorm (colSlice (U 1) j₀ - colSlice (U 0) j₀) ^ 2 ≤
      frobNorm (ΔA * colSlice (U 0) j₀) ^ 2 := by
  obtain ⟨δ, hδ_eq⟩ : ∃ δ, δ = deltaBlockMin Λ j₀ := ⟨_, rfl⟩
  rw [← hδ_eq] at hloc ⊢
  have hδ_pos : 0 < δ := lt_of_le_of_lt (opNorm_nonneg ΔA) hloc
  have hdiff_pos : 0 < δ - opNorm ΔA := sub_pos.mpr hloc
  have hU_cd : ∀ a c, ContDiff ℝ 1 (fun s ↦ colSlice (U s) j₀ a c) := contDiff_colSlice hU_ana j₀
  have hφ_cont : Continuous fun t ↦ frobNorm (colSlice (U t) j₀ - colSlice (U 0) j₀) ^ 2 :=
    continuous_frobNorm_sq_of_contDiff fun a c ↦ (hU_cd a c).sub contDiff_const
  obtain ⟨t_star, ht_star, hmax⟩ := isCompact_Icc.exists_isMaxOn
    ⟨0, left_mem_Icc.mpr zero_le_one⟩ hφ_cont.continuousOn
  obtain ⟨M, hM_eq⟩ : ∃ M, M = frobNorm (colSlice (U t_star) j₀ - colSlice (U 0) j₀) := ⟨_, rfl⟩
  have hM_nonneg : 0 ≤ M := hM_eq ▸ frobNorm_nonneg _
  have hpt_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      frobNorm (ΔA * colSlice (U t) j₀) ≤ frobNorm (ΔA * colSlice (U 0) j₀) + opNorm ΔA * M := by
    intro t ht
    have hM_le : frobNorm (colSlice (U t) j₀ - colSlice (U 0) j₀) ≤ M :=
      le_of_sq_le_sq ((hmax ht).trans_eq (hM_eq ▸ rfl)) hM_nonneg
    have hsplit : ΔA * colSlice (U t) j₀ =
        ΔA * colSlice (U 0) j₀ + ΔA * (colSlice (U t) j₀ - colSlice (U 0) j₀) := by
      rw [Matrix.mul_sub, add_sub_cancel]
    rw [hsplit]
    exact (frobNorm_triangle _ _).trans (add_le_add le_rfl
      ((frobNorm_mul_le_opNorm_mul_frobNorm _ _).trans
        (mul_le_mul_of_nonneg_left hM_le (opNorm_nonneg ΔA))))
  have hM_bound : (δ - opNorm ΔA) * M ≤ frobNorm (ΔA * colSlice (U 0) j₀) := by
    obtain ⟨B, hB_eq⟩ : ∃ B, B = frobNorm (ΔA * colSlice (U 0) j₀) + opNorm ΔA * M := ⟨_, rfl⟩
    have hB_nonneg : 0 ≤ B := hB_eq ▸ add_nonneg (frobNorm_nonneg _)
      (mul_nonneg (opNorm_nonneg ΔA) hM_nonneg)
    have hint_U : IntervalIntegrable
        (fun t ↦ frobNorm (matrixDeriv (fun s ↦ colSlice (U s) j₀) t) ^ 2) volume 0 t_star :=
      (continuousOn_frobNorm_matrixDeriv_sq_of_contDiff hU_cd 0 t_star).intervalIntegrable_of_Icc
        ht_star.1
    have hint_rhs : IntervalIntegrable
        (fun t ↦ frobNorm (ΔA * colSlice (U t) j₀) ^ 2) volume 0 t_star :=
      (continuous_frobNorm_sq_of_contDiff
        (contDiff_delta_mul_colSlice ΔA hU_ana j₀)).intervalIntegrable 0 t_star
    have hcs := frobNorm_sub_sq_le_mul_integral_frobNorm_matrixDeriv_sq
      (X := fun s ↦ colSlice (U s) j₀) ht_star.1 hU_cd
    rw [← hM_eq] at hcs
    have hsq : (δ * M) ^ 2 ≤ B ^ 2 := by
      rw [mul_pow]
      calc δ ^ 2 * M ^ 2
          ≤ δ ^ 2 * (t_star *
              ∫ t in (0 : ℝ)..t_star, frobNorm (matrixDeriv (fun s ↦ colSlice (U s) j₀) t) ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (sq_nonneg δ)
        _ = t_star * ∫ t in (0 : ℝ)..t_star,
              δ ^ 2 * frobNorm (matrixDeriv (fun s ↦ colSlice (U s) j₀) t) ^ 2 := by
            rw [intervalIntegral.integral_const_mul]; ring
        _ ≤ t_star * ∫ t in (0 : ℝ)..t_star, frobNorm (ΔA * colSlice (U t) j₀) ^ 2 := by
            refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on ht_star.1
              (hint_U.const_mul _) hint_rhs fun t ht ↦ ?_) ht_star.1
            have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans ht_star.2⟩
            have hmin : δ ^ 2 ≤ deltaBlock Λ j₀ t ^ 2 :=
              pow_le_pow_left₀ hδ_pos.le (hδ_eq ▸ deltaBlockMin_le_deltaBlock Λ j₀ htIcc) 2
            exact ((le_add_of_nonneg_left (sq_nonneg _)).trans (add_le_add le_rfl
              (mul_le_mul_of_nonneg_right hmin (sq_nonneg _)))).trans
              (single_block_deriv_sq_le hr hA hΔA hU_ana hΛ_ana hU_unit hdecomp hgauge j₀ t)
        _ ≤ t_star * ∫ _ in (0 : ℝ)..t_star, B ^ 2 := by
            refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on ht_star.1
              hint_rhs intervalIntegrable_const fun t ht ↦ ?_) ht_star.1
            exact pow_le_pow_left₀ (frobNorm_nonneg _)
              (hB_eq ▸ hpt_bound t ⟨ht.1, ht.2.trans ht_star.2⟩) 2
        _ = t_star ^ 2 * B ^ 2 := by simp; ring
        _ ≤ 1 ^ 2 * B ^ 2 := mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ ht_star.1 ht_star.2 2) (sq_nonneg B)
        _ = B ^ 2 := by ring
    have hlin := le_of_sq_le_sq hsq hB_nonneg
    rw [hB_eq] at hlin; linarith
  have hint_rhs : IntervalIntegrable (fun t ↦ frobNorm (ΔA * colSlice (U t) j₀) ^ 2) volume 0 1 :=
    (continuous_frobNorm_sq_of_contDiff
      (contDiff_delta_mul_colSlice ΔA hU_ana j₀)).intervalIntegrable 0 1
  have hint_le : ∫ t in (0 : ℝ)..1, frobNorm (ΔA * colSlice (U t) j₀) ^ 2 ≤
      ((δ / (δ - opNorm ΔA)) * frobNorm (ΔA * colSlice (U 0) j₀)) ^ 2 := by
    calc ∫ t in (0 : ℝ)..1, frobNorm (ΔA * colSlice (U t) j₀) ^ 2
        ≤ ∫ _ in (0 : ℝ)..1,
            ((δ / (δ - opNorm ΔA)) * frobNorm (ΔA * colSlice (U 0) j₀)) ^ 2 := by
          refine intervalIntegral.integral_mono_on zero_le_one hint_rhs intervalIntegrable_const
            fun t ht ↦ pow_le_pow_left₀ (frobNorm_nonneg _) ((hpt_bound t ht).trans ?_) 2
          rw [div_mul_eq_mul_div, le_div_iff₀ hdiff_pos]
          have h1 : opNorm ΔA * ((δ - opNorm ΔA) * M) ≤
              opNorm ΔA * frobNorm (ΔA * colSlice (U 0) j₀) :=
            mul_le_mul_of_nonneg_left hM_bound (opNorm_nonneg ΔA)
          linarith
      _ = ((δ / (δ - opNorm ΔA)) * frobNorm (ΔA * colSlice (U 0) j₀)) ^ 2 := by simp
  have hbase := single_block_integral_bound hr hA hΔA hU_ana hΛ_ana hU_unit hdecomp hgauge j₀
  rw [← hδ_eq] at hbase
  have hhw : frobNorm (eigDown (Λ j₀ 1) - eigDown (Λ j₀ 0)) ^ 2 ≤ frobNorm (Λ j₀ 1 - Λ j₀ 0) ^ 2 :=
    frobNorm_eigDown_sub_sq_le
      (isHermitian_block_of_affine_decomp hA hΔA hU_unit hdecomp j₀ 0)
      (isHermitian_block_of_affine_decomp hA hΔA hU_unit hdecomp j₀ 1)
  exact single_block_rescale_algebra hδ_pos hdiff_pos (by linarith [hbase.trans hint_le])

/-- Local single-block combined perturbation bound in terms of `sinThetaFrob`. -/
theorem hermitian_single_block_sinTheta_combined_bound {k : ℕ} {r : Fin k → ℕ}
    (hr : ∀ j : Fin k, 0 < r j)
    {A ΔA : Matrix (Fin (∑ j, r j)) (Fin (∑ j, r j)) ℂ}
    {U : ℝ → Matrix (Fin (∑ j, r j)) (Fin (∑ j, r j)) ℂ}
    {Λ : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ}
    (hA : A.IsHermitian) (hΔA : ΔA.IsHermitian)
    (hU_ana : IsEntrywiseAnalytic U) (hΛ_ana : ∀ j, IsEntrywiseAnalytic (Λ j))
    (hU_unit : ∀ t, U t ∈ Matrix.unitaryGroup (Fin (∑ j, r j)) ℂ)
    (hdecomp : ∀ t : ℝ, A + (t : ℂ) • ΔA = U t * blockDiagMat (fun j ↦ Λ j t) * (U t)ᴴ)
    (hgauge : ∀ (j : Fin k) (t : ℝ),
      (colSlice (U t) j)ᴴ * matrixDeriv (fun s ↦ colSlice (U s) j) t = 0)
    {j₀ : Fin k} (hloc : opNorm ΔA < deltaBlockMin Λ j₀) :
    (1 - opNorm ΔA / deltaBlockMin Λ j₀) ^ 2 *
        frobNorm (eigDown (Λ j₀ 1) - eigDown (Λ j₀ 0)) ^ 2 +
      (deltaBlockMin Λ j₀ - opNorm ΔA) ^ 2 *
        sinThetaFrob (colSlice (U 0) j₀) (colSlice (U 1) j₀) ^ 2 ≤
      frobNorm (ΔA * colSlice (U 0) j₀) ^ 2 := by
  have hsin := (sinThetaFrob_and_frame_dist_colSlice (hU_unit 0) (hU_unit 1) j₀).2.2
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsin (sq_nonneg _))).trans
    (hermitian_single_block_combined_bound hr hA hΔA hU_ana hΛ_ana hU_unit hdecomp hgauge hloc)

/-- Local single-block canonical-angle perturbation bound:
`sinThetaFrob (colSlice (U 0) j₀) (colSlice (U 1) j₀) ≤
(1 / (deltaBlockMin Λ j₀ - opNorm ΔA)) * frobNorm (ΔA * colSlice (U 0) j₀)`. -/
theorem hermitian_single_block_sinTheta_le {k : ℕ} {r : Fin k → ℕ}
    (hr : ∀ j : Fin k, 0 < r j)
    {A ΔA : Matrix (Fin (∑ j, r j)) (Fin (∑ j, r j)) ℂ}
    {U : ℝ → Matrix (Fin (∑ j, r j)) (Fin (∑ j, r j)) ℂ}
    {Λ : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ}
    (hA : A.IsHermitian) (hΔA : ΔA.IsHermitian)
    (hU_ana : IsEntrywiseAnalytic U) (hΛ_ana : ∀ j, IsEntrywiseAnalytic (Λ j))
    (hU_unit : ∀ t, U t ∈ Matrix.unitaryGroup (Fin (∑ j, r j)) ℂ)
    (hdecomp : ∀ t : ℝ, A + (t : ℂ) • ΔA = U t * blockDiagMat (fun j ↦ Λ j t) * (U t)ᴴ)
    (hgauge : ∀ (j : Fin k) (t : ℝ),
      (colSlice (U t) j)ᴴ * matrixDeriv (fun s ↦ colSlice (U s) j) t = 0)
    {j₀ : Fin k} (hloc : opNorm ΔA < deltaBlockMin Λ j₀) :
    sinThetaFrob (colSlice (U 0) j₀) (colSlice (U 1) j₀) ≤
      (1 / (deltaBlockMin Λ j₀ - opNorm ΔA)) * frobNorm (ΔA * colSlice (U 0) j₀) := by
  have hcomb := hermitian_single_block_sinTheta_combined_bound hr hA hΔA hU_ana hΛ_ana hU_unit
    hdecomp hgauge hloc
  have hsq : ((deltaBlockMin Λ j₀ - opNorm ΔA) *
      sinThetaFrob (colSlice (U 0) j₀) (colSlice (U 1) j₀)) ^ 2 ≤
      frobNorm (ΔA * colSlice (U 0) j₀) ^ 2 := by
    rw [mul_pow]
    nlinarith [sq_nonneg ((1 - opNorm ΔA / deltaBlockMin Λ j₀) *
      frobNorm (eigDown (Λ j₀ 1) - eigDown (Λ j₀ 0)))]
  have hle := le_of_sq_le_sq hsq (frobNorm_nonneg _)
  rwa [one_div, inv_mul_eq_div, le_div_iff₀' (sub_pos.mpr hloc)]

/-- Initial-gap locality criterion: `opNorm ΔA < deltaBlock Λ j₀ 0 / 3` implies
`opNorm ΔA < deltaBlockMin Λ j₀`. -/
theorem opNorm_lt_deltaBlockMin_of_lt_div_three {k : ℕ} {r : Fin k → ℕ}
    (hr : ∀ i : Fin k, 0 < r i)
    {A ΔA : Matrix (Fin (∑ i, r i)) (Fin (∑ i, r i)) ℂ}
    {U : ℝ → Matrix (Fin (∑ i, r i)) (Fin (∑ i, r i)) ℂ}
    {Λ : ∀ i : Fin k, ℝ → Matrix (Fin (r i)) (Fin (r i)) ℂ}
    (hA : A.IsHermitian) (hΔA : ΔA.IsHermitian)
    (hΛ_cont : ∀ i, Continuous (Λ i))
    (hU_unit : ∀ t, U t ∈ Matrix.unitaryGroup (Fin (∑ i, r i)) ℂ)
    (hdecomp : ∀ t : ℝ, A + (t : ℂ) • ΔA = U t * blockDiagMat (fun i ↦ Λ i t) * (U t)ᴴ)
    {j₀ : Fin k} (hdiv : opNorm ΔA < deltaBlock Λ j₀ 0 / 3) :
    opNorm ΔA < deltaBlockMin Λ j₀ := by
  have h2 : 2 * opNorm ΔA < deltaBlock Λ j₀ 0 := by linarith [opNorm_nonneg ΔA]
  have hle := deltaBlock_sub_two_mul_opNorm_le_deltaBlockMin hr hA hΔA hΛ_cont hU_unit hdecomp h2
  linarith

/-- Single-block combined perturbation bound under the initial-gap condition
`opNorm ΔA < deltaBlock Λ j₀ 0 / 3`. -/
theorem hermitian_single_block_combined_bound_of_lt_div_three {k : ℕ} {r : Fin k → ℕ}
    (hr : ∀ j : Fin k, 0 < r j)
    {A ΔA : Matrix (Fin (∑ j, r j)) (Fin (∑ j, r j)) ℂ}
    {U : ℝ → Matrix (Fin (∑ j, r j)) (Fin (∑ j, r j)) ℂ}
    {Λ : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ}
    (hA : A.IsHermitian) (hΔA : ΔA.IsHermitian)
    (hU_ana : IsEntrywiseAnalytic U) (hΛ_ana : ∀ j, IsEntrywiseAnalytic (Λ j))
    (hU_unit : ∀ t, U t ∈ Matrix.unitaryGroup (Fin (∑ j, r j)) ℂ)
    (hdecomp : ∀ t : ℝ, A + (t : ℂ) • ΔA = U t * blockDiagMat (fun j ↦ Λ j t) * (U t)ᴴ)
    (hgauge : ∀ (j : Fin k) (t : ℝ),
      (colSlice (U t) j)ᴴ * matrixDeriv (fun s ↦ colSlice (U s) j) t = 0)
    {j₀ : Fin k} (hdiv : opNorm ΔA < deltaBlock Λ j₀ 0 / 3) :
    (1 - opNorm ΔA / deltaBlockMin Λ j₀) ^ 2 *
        frobNorm (eigDown (Λ j₀ 1) - eigDown (Λ j₀ 0)) ^ 2 +
      (deltaBlockMin Λ j₀ - opNorm ΔA) ^ 2 *
        frobNorm (colSlice (U 1) j₀ - colSlice (U 0) j₀) ^ 2 ≤
      frobNorm (ΔA * colSlice (U 0) j₀) ^ 2 :=
  hermitian_single_block_combined_bound hr hA hΔA hU_ana hΛ_ana hU_unit hdecomp hgauge
    (opNorm_lt_deltaBlockMin_of_lt_div_three hr hA hΔA (fun i ↦ (hΛ_ana i).continuous) hU_unit
      hdecomp hdiv)

/-- Mean-value-theorem single-block bound: there exists `t₀ ∈ Set.Icc (0 : ℝ) 1` such that
`‖Eig^↓(Λ_{j₀}(1)) - Eig^↓(Λ_{j₀}(0))‖_F^2 + δ_{j₀,min}^2 ‖U_{j₀}(1) - U_{j₀}(0)‖_F^2 ≤
‖ΔA U_{j₀}(t₀)‖_F^2`. -/
theorem exists_hermitian_single_block_mvt_bound {k : ℕ} {r : Fin k → ℕ}
    (hr : ∀ j : Fin k, 0 < r j)
    {A ΔA : Matrix (Fin (∑ j, r j)) (Fin (∑ j, r j)) ℂ}
    {U : ℝ → Matrix (Fin (∑ j, r j)) (Fin (∑ j, r j)) ℂ}
    {Λ : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ}
    (hA : A.IsHermitian) (hΔA : ΔA.IsHermitian)
    (hU_ana : IsEntrywiseAnalytic U) (hΛ_ana : ∀ j, IsEntrywiseAnalytic (Λ j))
    (hU_unit : ∀ t, U t ∈ Matrix.unitaryGroup (Fin (∑ j, r j)) ℂ)
    (hdecomp : ∀ t : ℝ, A + (t : ℂ) • ΔA = U t * blockDiagMat (fun j ↦ Λ j t) * (U t)ᴴ)
    (hgauge : ∀ (j : Fin k) (t : ℝ),
      (colSlice (U t) j)ᴴ * matrixDeriv (fun s ↦ colSlice (U s) j) t = 0)
    (j₀ : Fin k) :
    ∃ t₀ ∈ Set.Icc (0 : ℝ) 1,
      frobNorm (eigDown (Λ j₀ 1) - eigDown (Λ j₀ 0)) ^ 2 +
        deltaBlockMin Λ j₀ ^ 2 * frobNorm (colSlice (U 1) j₀ - colSlice (U 0) j₀) ^ 2 ≤
        frobNorm (ΔA * colSlice (U t₀) j₀) ^ 2 := by
  have hg_cont : Continuous fun t ↦ frobNorm (ΔA * colSlice (U t) j₀) ^ 2 :=
    continuous_frobNorm_sq_of_contDiff (contDiff_delta_mul_colSlice ΔA hU_ana j₀)
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn
    ⟨0, left_mem_Icc.mpr zero_le_one⟩ hg_cont.continuousOn
  refine ⟨t₀, ht₀, ?_⟩
  have hhw : frobNorm (eigDown (Λ j₀ 1) - eigDown (Λ j₀ 0)) ^ 2 ≤ frobNorm (Λ j₀ 1 - Λ j₀ 0) ^ 2 :=
    frobNorm_eigDown_sub_sq_le
      (isHermitian_block_of_affine_decomp hA hΔA hU_unit hdecomp j₀ 0)
      (isHermitian_block_of_affine_decomp hA hΔA hU_unit hdecomp j₀ 1)
  have hint_le : ∫ t in (0 : ℝ)..1, frobNorm (ΔA * colSlice (U t) j₀) ^ 2 ≤
      frobNorm (ΔA * colSlice (U t₀) j₀) ^ 2 := by
    calc ∫ t in (0 : ℝ)..1, frobNorm (ΔA * colSlice (U t) j₀) ^ 2
        ≤ ∫ _ in (0 : ℝ)..1, frobNorm (ΔA * colSlice (U t₀) j₀) ^ 2 :=
          intervalIntegral.integral_mono_on zero_le_one (hg_cont.intervalIntegrable 0 1)
            intervalIntegrable_const fun t ht ↦ hmax ht
      _ = frobNorm (ΔA * colSlice (U t₀) j₀) ^ 2 := by simp
  linarith [single_block_integral_bound hr hA hΔA hU_ana hΛ_ana hU_unit hdecomp hgauge j₀]

/-! ### 3. Intended-Domain Joint Non-Vacuity Witness -/

/-- Non-degenerate $3 \times 3$ Hermitian two-block (`r = ![2, 1]`) perturbation witness
establishing joint satisfiability of all hypotheses of the multi-block and local single-block
combined perturbation theorems, with nontrivial off-diagonal perturbation, rotated subspace
(`U_0(1) ≠ U_0(0)`), and strict gap hierarchy `0 < ‖ΔA‖_2 < δ_0(0) / 3 < δ_{0,min}`. -/
theorem exists_hermitian_3x3_block_witness :
    let r : Fin 2 → ℕ := ![2, 1]
    ∃ (A ΔA : Matrix (Fin (∑ j, r j)) (Fin (∑ j, r j)) ℂ)
      (U : ℝ → Matrix (Fin (∑ j, r j)) (Fin (∑ j, r j)) ℂ)
      (Λ : ∀ j : Fin 2, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ),
      (∀ j : Fin 2, 0 < r j) ∧
      A.IsHermitian ∧ ΔA.IsHermitian ∧ ΔA ≠ 0 ∧
      IsEntrywiseAnalytic U ∧ (∀ j : Fin 2, IsEntrywiseAnalytic (Λ j)) ∧
      (∀ t : ℝ, U t ∈ Matrix.unitaryGroup (Fin (∑ j, r j)) ℂ) ∧
      (∀ t : ℝ, A + (t : ℂ) • ΔA = U t * blockDiagMat (fun j ↦ Λ j t) * (U t)ᴴ) ∧
      (∀ (j : Fin 2) (t : ℝ),
        (colSlice (U t) j)ᴴ * matrixDeriv (fun s ↦ colSlice (U s) j) t = 0) ∧
      0 < opNorm ΔA ∧
      opNorm ΔA < deltaBlock Λ 0 0 / 3 ∧
      deltaBlock Λ 0 0 / 3 < deltaBlockMin Λ 0 ∧
      ΔA * colSlice (U 0) 0 ≠ 0 ∧
      colSlice (U 1) 0 ≠ colSlice (U 0) 0 := by
  intro r
  have hr : ∀ j : Fin 2, 0 < r j := fun j ↦ by fin_cases j <;> decide
  let L₀ : ∀ j : Fin 2, Matrix (Fin (r j)) (Fin (r j)) ℂ := fun j ↦
    if j = 0 then 0 else Matrix.diagonal fun _ ↦ 10
  let A : Matrix (Fin (∑ j, r j)) (Fin (∑ j, r j)) ℂ := blockDiagMat L₀
  let i₀ : Fin (∑ j, r j) := (blockEquiv r).symm ⟨0, ⟨0, by decide⟩⟩
  let i₁ : Fin (∑ j, r j) := (blockEquiv r).symm ⟨0, ⟨1, by decide⟩⟩
  let i₂ : Fin (∑ j, r j) := (blockEquiv r).symm ⟨1, ⟨0, by decide⟩⟩
  have hi₀₁ : i₀ ≠ i₁ := fun h ↦ by simpa [i₀, i₁] using congrArg (blockEquiv r) h
  have hi₀₂ : i₀ ≠ i₂ := fun h ↦ by simpa [i₀, i₂] using congrArg (blockEquiv r) h
  have hi₁₂ : i₁ ≠ i₂ := fun h ↦ by simpa [i₁, i₂] using congrArg (blockEquiv r) h
  have htrich : ∀ a : Fin (∑ j, r j), a = i₀ ∨ a = i₁ ∨ a = i₂ := fun a ↦ by
    rcases ha : blockEquiv r a with ⟨j, p⟩
    have hsym := (Equiv.symm_apply_apply (blockEquiv r) a).symm.trans
      (congrArg (blockEquiv r).symm ha)
    fin_cases j
    · dsimp only [r, Matrix.cons_val_zero] at p
      fin_cases p
      · exact Or.inl hsym
      · exact Or.inr (Or.inl hsym)
    · dsimp only [r, Matrix.cons_val_one, Matrix.cons_val_zero] at p
      fin_cases p
      exact Or.inr (Or.inr hsym)
  let ΔA : Matrix (Fin (∑ j, r j)) (Fin (∑ j, r j)) ℂ :=
    Matrix.of fun a b ↦ if (a = i₁ ∧ b = i₂) ∨ (a = i₂ ∧ b = i₁) then 1 else 0
  have hA : A.IsHermitian := isHermitian_blockDiagMat fun j ↦ by
    dsimp only [L₀]; split_ifs
    · exact Matrix.isHermitian_zero
    · rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]; simp
  have hΔA : ΔA.IsHermitian := by
    ext a b
    simp only [ΔA, Matrix.conjTranspose_apply, Matrix.of_apply]
    by_cases h : (b = i₁ ∧ a = i₂) ∨ (b = i₂ ∧ a = i₁)
    · have h' : (a = i₁ ∧ b = i₂) ∨ (a = i₂ ∧ b = i₁) :=
        h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)
      simp [h, h']
    · have h' : ¬((a = i₁ ∧ b = i₂) ∨ (a = i₂ ∧ b = i₁)) := fun hc ↦
        h (hc.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩))
      simp [h, h']
  have hΔA_ne : ΔA ≠ 0 := fun h ↦ by
    have hent := congrFun (congrFun h i₁) i₂
    simp [ΔA] at hent
  obtain ⟨U_rel, lam, hU_rel_ana, hlam_ana, hU_rel_unit, hrel⟩ :=
    exists_rellich_unitary_spectral_affine hA hΔA
  have hA0_rel : A = U_rel 0 * Matrix.diagonal (fun a ↦ (lam a 0 : ℂ)) * (U_rel 0)ᴴ := by
    simpa using hrel 0
  have h10_mem : (10 : ℂ) ∈ spectrum ℂ A := by
    rw [spectrum_blockDiagMat, Set.mem_iUnion]
    refine ⟨1, ?_⟩
    change (10 : ℂ) ∈ spectrum ℂ (Matrix.diagonal fun _ : Fin (r 1) ↦ (10 : ℂ))
    rw [spectrum_diagonal, Set.mem_range]
    exact ⟨⟨0, hr 1⟩, rfl⟩
  rw [hA0_rel, spectrum_unitary_conj_complex (hU_rel_unit 0), spectrum_diagonal,
    Set.mem_range] at h10_mem
  rcases h10_mem with ⟨a₂, ha₂_c⟩
  have ha₂ : lam a₂ 0 = 10 := Complex.ofReal_injective ha₂_c
  have hfrobA : frobNorm A ^ 2 = 100 := by
    dsimp only [A]
    rw [frobNorm_blockDiagMat_sq, Fin.sum_univ_two]
    have h0 : frobNorm (L₀ 0) ^ 2 = 0 := by simp [L₀]
    have h1 : frobNorm (L₀ 1) ^ 2 = 100 := by
      change frobNorm (Matrix.diagonal fun _ : Fin (r 1) ↦ (10 : ℂ)) ^ 2 = 100
      rw [frobNorm_sq_eq_sum_norm_sq]
      have hp0 : (Finset.univ : Finset (Fin (r 1))) = {⟨0, hr 1⟩} := by
        ext p; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        dsimp only [r, Matrix.cons_val_one, Matrix.cons_val_zero] at p
        fin_cases p; rfl
      rw [hp0]; simp; norm_num
    linarith
  have hsum_lam : ∑ a : Fin (∑ j, r j), lam a 0 ^ 2 = 100 := by
    have hf : frobNorm (Matrix.diagonal (fun a ↦ (lam a 0 : ℂ))) ^ 2 = 100 := by
      have hUs : (U_rel 0)ᴴ ∈ Matrix.unitaryGroup (Fin (∑ j, r j)) ℂ :=
        Unitary.star_mem (hU_rel_unit 0)
      rw [← frobNorm_mul_mem_unitaryGroup hUs,
        ← frobNorm_mem_unitaryGroup_mul (hU_rel_unit 0), ← Matrix.mul_assoc, ← hA0_rel, hfrobA]
    rw [← hf, frobNorm_sq_eq_sum_norm_sq]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single a]
    · simp [Complex.norm_real, sq_abs]
    · intro b _ hba; simp [Matrix.diagonal_apply_ne _ hba.symm]
    · intro h; exact False.elim (h (Finset.mem_univ a))
  have hlam_other : ∀ a, a ≠ a₂ → lam a 0 = 0 := by
    intro a ha
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₂), ha₂] at hsum_lam
    have h0_sum : ∑ b ∈ Finset.univ.erase a₂, lam b 0 ^ 2 = 0 := by linarith
    have hsq0 := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ ↦ sq_nonneg (lam b 0))).mp h0_sum a
      (Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩)
    exact sq_eq_zero_iff.mp hsq0
  let σ : Equiv.Perm (Fin (∑ j, r j)) := Equiv.swap a₂ i₂
  let Pσ : Matrix (Fin (∑ j, r j)) (Fin (∑ j, r j)) ℂ :=
    Matrix.of fun a b ↦ if b = σ.symm a then 1 else 0
  have hPσ_unit : Pσ ∈ Matrix.unitaryGroup (Fin (∑ j, r j)) ℂ := by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    ext a b
    simp only [Pσ, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ a)]
    · simp [eq_comm]
    · intro c _ hc
      have hne : a ≠ σ.symm c := fun h ↦ hc (by rw [h, Equiv.apply_symm_apply])
      simp [hne]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  let Up : ℝ → Matrix (Fin (∑ j, r j)) (Fin (∑ j, r j)) ℂ := fun t ↦ U_rel t * Pσ
  have hUp_unit : ∀ t, Up t ∈ Matrix.unitaryGroup (Fin (∑ j, r j)) ℂ :=
    fun t ↦ (Matrix.unitaryGroup _ ℂ).mul_mem (hU_rel_unit t) hPσ_unit
  have hUp_ana : IsEntrywiseAnalytic Up :=
    isEntrywiseAnalytic_mul hU_rel_ana (isEntrywiseAnalytic_const Pσ)
  let Λ_raw : ∀ j : Fin 2, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ := fun j t ↦
    Matrix.diagonal fun p ↦ (lam (σ ((blockEquiv r).symm ⟨j, p⟩)) t : ℂ)
  have hΛ_raw_ana : ∀ j, IsEntrywiseAnalytic (Λ_raw j) := fun j ↦ by
    rw [isEntrywiseAnalytic_def]; intro p q t _
    obtain rfl | hpq := eq_or_ne p q
    · simp only [Λ_raw, Matrix.diagonal_apply_eq]
      exact Complex.ofRealCLM.analyticAt _ |>.comp (hlam_ana _ t trivial)
    · simp only [Λ_raw, Matrix.diagonal_apply_ne _ hpq]; exact analyticAt_const
  have hUp_decomp : ∀ t : ℝ,
      A + (t : ℂ) • ΔA = Up t * blockDiagMat (fun j ↦ Λ_raw j t) * (Up t)ᴴ := by
    intro t
    have hPdiag : Pσ * blockDiagMat (fun j ↦ Λ_raw j t) * Pσᴴ =
        Matrix.diagonal (fun a ↦ (lam a t : ℂ)) := by
      ext a b
      simp only [Matrix.mul_apply, Pσ, Matrix.conjTranspose_apply, Matrix.of_apply]
      rw [Finset.sum_eq_single (σ.symm b)]
      · simp only [↓reduceIte, star_one, mul_one]
        rw [Finset.sum_eq_single (σ.symm a)]
        · simp only [↓reduceIte, one_mul, blockDiagMat_def, Matrix.reindex_apply,
            Matrix.submatrix_apply, Equiv.symm_symm]
          rcases hpa : blockEquiv r (σ.symm a) with ⟨ja, pa⟩
          rcases hqb : blockEquiv r (σ.symm b) with ⟨jb, pb⟩
          obtain rfl | hab := eq_or_ne a b
          · rw [hpa] at hqb; cases hqb
            simp only [Matrix.blockDiagonal'_apply_eq, Λ_raw, Matrix.diagonal_apply_eq]
            have h1 : (blockEquiv r).symm ⟨ja, pa⟩ = σ.symm a := by
              rw [← hpa, Equiv.symm_apply_apply]
            rw [h1, Equiv.apply_symm_apply]
          · by_cases hj : ja = jb
            · subst hj
              have hpne : pa ≠ pb := fun hp ↦ hab (σ.symm.injective
                ((blockEquiv r).injective (by rw [hpa, hqb, hp])))
              rw [Matrix.blockDiagonal'_apply_eq, Matrix.diagonal_apply_ne _ hab]
              exact Matrix.diagonal_apply_ne _ hpne
            · rw [Matrix.blockDiagonal'_apply_ne (fun j ↦ Λ_raw j t) pa pb hj,
                Matrix.diagonal_apply_ne _ hab]
        · intro c _ hc; simp [hc]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · intro c _ hc; simp [hc]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    calc A + (t : ℂ) • ΔA
        = U_rel t * (Pσ * blockDiagMat (fun j ↦ Λ_raw j t) * Pσᴴ) * (U_rel t)ᴴ := by
          rw [hPdiag, ← hrel t]
      _ = Up t * blockDiagMat (fun j ↦ Λ_raw j t) * (Up t)ᴴ := by
          simp only [Up, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hg_exist : ∀ j : Fin 2, ∃ P : ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ,
      IsEntrywiseAnalytic P ∧ P 0 = 1 ∧ (∀ t, P t ∈ Matrix.unitaryGroup (Fin (r j)) ℂ) ∧
      ∀ t, (colSlice (Up t) j * P t)ᴴ * matrixDeriv (fun s ↦ colSlice (Up s) j * P s) t = 0 := by
    intro j
    have hiso : ∀ t, (colSlice (Up t) j)ᴴ * colSlice (Up t) j = 1 :=
      fun t ↦ colSlice_orthonormalCols_of_mem_unitaryGroup (hUp_unit t) j
    have hana_j : IsEntrywiseAnalytic (fun t ↦ colSlice (Up t) j) := by
      rw [isEntrywiseAnalytic_def]; intro a c t _
      exact hUp_ana.analyticAt a ((blockEquiv r).symm ⟨j, c⟩) t
    obtain ⟨P, hP_ana, hP0, hP_u, hP_ode⟩ := exists_unitary_analytic_gauge_single hana_j hiso
      (isEntrywiseAnalytic_const 0) (fun _ ↦ by simp)
    refine ⟨P, hP_ana, hP0, hP_u, fun t ↦ ?_⟩
    have h0 := hP_ode t
    change ((colSlice (Up t) j * P t)ᴴ * matrixDeriv (fun s ↦ colSlice (Up s) j * P s) t) = 0 at h0
    exact h0
  choose P hP_ana hP0 hP_unit hP_gauge using hg_exist
  let U : ℝ → Matrix (Fin (∑ j, r j)) (Fin (∑ j, r j)) ℂ :=
    fun t ↦ Up t * blockDiagMat (fun j ↦ P j t)
  let Λ : ∀ j : Fin 2, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ :=
    fun j t ↦ (P j t)ᴴ * Λ_raw j t * P j t
  have hU_ana : IsEntrywiseAnalytic U :=
    isEntrywiseAnalytic_mul hUp_ana (isEntrywiseAnalytic_blockDiagMat hP_ana)
  have hΛ_ana : ∀ j, IsEntrywiseAnalytic (Λ j) := fun j ↦
    isEntrywiseAnalytic_mul
      (isEntrywiseAnalytic_mul (isEntrywiseAnalytic_conjTranspose (hP_ana j)) (hΛ_raw_ana j))
      (hP_ana j)
  have hU_unit : ∀ t, U t ∈ Matrix.unitaryGroup (Fin (∑ j, r j)) ℂ := fun t ↦
    (Matrix.unitaryGroup _ ℂ).mul_mem (hUp_unit t)
      (mem_unitaryGroup_blockDiagMat fun j ↦ hP_unit j t)
  have hdecomp : ∀ t : ℝ, A + (t : ℂ) • ΔA = U t * blockDiagMat (fun j ↦ Λ j t) * (U t)ᴴ := by
    intro t
    have hmid : blockDiagMat (fun j ↦ P j t) * blockDiagMat (fun j ↦ Λ j t) *
        (blockDiagMat (fun j ↦ P j t))ᴴ = blockDiagMat (fun j ↦ Λ_raw j t) := by
      rw [blockDiagMat_conjTranspose, blockDiagMat_mul, blockDiagMat_mul]
      congr 1; funext j
      have hPr : P j t * (P j t)ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp (hP_unit j t)
      calc P j t * ((P j t)ᴴ * Λ_raw j t * P j t) * (P j t)ᴴ
          = (P j t * (P j t)ᴴ) * Λ_raw j t * (P j t * (P j t)ᴴ) := by simp only [Matrix.mul_assoc]
        _ = Λ_raw j t := by rw [hPr, Matrix.one_mul, Matrix.mul_one]
    calc A + (t : ℂ) • ΔA = Up t * (blockDiagMat (fun j ↦ P j t) *
          blockDiagMat (fun j ↦ Λ j t) * (blockDiagMat (fun j ↦ P j t))ᴴ) * (Up t)ᴴ := by
          rw [hmid, ← hUp_decomp t]
      _ = U t * blockDiagMat (fun j ↦ Λ j t) * (U t)ᴴ := by
          simp only [U, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hgauge : ∀ (j : Fin 2) (t : ℝ),
      (colSlice (U t) j)ᴴ * matrixDeriv (fun s ↦ colSlice (U s) j) t = 0 := by
    intro j t
    have hslice : ∀ s, colSlice (U s) j = colSlice (Up s) j * P j s :=
      fun s ↦ colSlice_mul_blockDiagMat (Up s) (fun i ↦ P i s) j
    rw [hslice t, funext hslice]
    exact hP_gauge j t
  have hΛ00 : Λ 0 0 = 0 := by
    dsimp only [Λ]; rw [hP0 0, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    ext p q
    obtain rfl | hpq := eq_or_ne p q
    · simp only [Λ_raw, Matrix.diagonal_apply_eq, Matrix.zero_apply]
      have hne_i2 : (blockEquiv r).symm ⟨0, p⟩ ≠ i₂ := fun h ↦ by
        simpa [i₂] using congrArg (blockEquiv r) h
      have hσ_ne : σ ((blockEquiv r).symm ⟨0, p⟩) ≠ a₂ := fun h ↦
        hne_i2 (σ.injective (h.trans (Equiv.swap_apply_right a₂ i₂).symm))
      simp [hlam_other _ hσ_ne]
    · simp [Λ_raw, Matrix.diagonal_apply_ne _ hpq]
  have hΛ10 : Λ 1 0 = Matrix.diagonal (fun _ ↦ (10 : ℂ)) := by
    dsimp only [Λ]; rw [hP0 1, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    ext p q
    obtain rfl | hpq := eq_or_ne p q
    · dsimp only [r, Matrix.cons_val_one, Matrix.cons_val_zero] at p
      fin_cases p
      have h1 : σ i₂ = a₂ := Equiv.swap_apply_right a₂ i₂
      change (lam (σ i₂) 0 : ℂ) = 10
      rw [h1, ha₂]; norm_num
    · simp [Λ_raw, Matrix.diagonal_apply_ne _ hpq]
  have hδ0 : deltaBlock Λ 0 0 = 10 := by
    have hsg : specGap (Λ 0 0) (Λ 1 0) = 10 := by
      have : Nonempty (Fin (r 0)) := ⟨⟨0, hr 0⟩⟩
      have : Nonempty (Fin (r 1)) := ⟨⟨0, hr 1⟩⟩
      apply le_antisymm
      · have hz0 : (0 : ℂ) ∈ spectrum ℂ (Λ 0 0) := by
          rw [hΛ00, ← Matrix.diagonal_zero, spectrum_diagonal, Set.mem_range]
          exact ⟨⟨0, hr 0⟩, rfl⟩
        have hz1 : (10 : ℂ) ∈ spectrum ℂ (Λ 1 0) := by
          rw [hΛ10, spectrum_diagonal, Set.mem_range]; exact ⟨⟨0, hr 1⟩, rfl⟩
        simpa using specGap_le_norm_sub hz0 hz1
      · rw [le_specGap_iff]
        intro z₁ hz₁ z₂ hz₂
        rw [hΛ00, ← Matrix.diagonal_zero, spectrum_diagonal, Set.mem_range] at hz₁
        rw [hΛ10, spectrum_diagonal, Set.mem_range] at hz₂
        rcases hz₁ with ⟨_, rfl⟩; rcases hz₂ with ⟨_, rfl⟩; norm_num
    have hset : { d : ℝ | ∃ i : Fin 2, i ≠ 0 ∧ d = specGap (Λ 0 0) (Λ i 0) } = {10} := by
      ext d; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i, hi, rfl⟩
        fin_cases i
        · exact False.elim (hi rfl)
        · exact hsg
      · rintro rfl; exact ⟨1, one_ne_zero, hsg.symm⟩
    rw [deltaBlock_def, hset, csInf_singleton]
  have hopΔA : opNorm ΔA = 1 := by
    open scoped Matrix.Norms.L2Operator in
    have hop_eq : opNorm ΔA = ‖ΔA‖ := rfl
    rw [hop_eq]
    apply le_antisymm
    · have hsq_eq : ‖ΔAᴴ * ΔA‖ = ‖ΔA‖ * ‖ΔA‖ := CStarRing.norm_star_mul_self
      have hdiag : ΔAᴴ * ΔA =
          Matrix.diagonal (fun a ↦ if a = i₁ ∨ a = i₂ then (1 : ℂ) else 0) := by
        ext a b
        rw [hΔA.eq, Matrix.mul_apply]
        rcases htrich a with rfl | rfl | rfl <;> rcases htrich b with rfl | rfl | rfl
        · simp [ΔA, hi₀₁, hi₀₂]
        · simp [ΔA, hi₀₁, hi₀₂]
        · simp [ΔA, hi₀₁, hi₀₂]
        · simp [ΔA, hi₀₁, hi₀₁.symm, hi₀₂]
        · rw [Finset.sum_eq_single i₂]
          · simp [ΔA, hi₁₂]
          · intro c _ hc
            rcases htrich c with rfl | rfl | rfl
            · simp [ΔA, hi₁₂, hi₀₂]
            · simp [ΔA, hi₁₂]
            · exact False.elim (hc rfl)
          · intro h; exact False.elim (h (Finset.mem_univ _))
        · simp [ΔA, hi₁₂, hi₁₂.symm]
        · simp [ΔA, hi₀₂, hi₀₂.symm, hi₀₁]
        · simp [ΔA, hi₁₂, hi₁₂.symm]
        · rw [Finset.sum_eq_single i₁]
          · simp [ΔA, hi₁₂, hi₁₂.symm]
          · intro c _ hc
            rcases htrich c with rfl | rfl | rfl
            · simp [ΔA, hi₁₂.symm, hi₀₁]
            · exact False.elim (hc rfl)
            · simp [ΔA, hi₁₂.symm]
          · intro h; exact False.elim (h (Finset.mem_univ _))
      have hnorm_le : ‖ΔAᴴ * ΔA‖ ≤ 1 := by
        rw [hdiag, Matrix.l2_opNorm_diagonal]
        refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun a ↦ ?_
        split_ifs <;> simp
      nlinarith [norm_nonneg ΔA]
    · have hle := Matrix.norm_apply_le_l2_opNorm ΔA i₁ i₂
      simpa [ΔA, hi₁₂] using hle
  have h2lt : 2 * opNorm ΔA < deltaBlock Λ 0 0 := by rw [hopΔA, hδ0]; norm_num
  have hmin_ge := deltaBlock_sub_two_mul_opNorm_le_deltaBlockMin hr hA hΔA
    (fun i ↦ (hΛ_ana i).continuous) hU_unit hdecomp h2lt
  let V := colSlice (U 0) 0
  have hV_iso : Vᴴ * V = 1 := colSlice_orthonormalCols_of_mem_unitaryGroup (hU_unit 0) 0
  have hAV : A * V = 0 := by
    have hinv := mul_colSlice_eq_colSlice_mul_of_conjTranspose_mul_eq_blockDiagMat (hU_unit 0)
      (A := A) (L := fun i ↦ Λ i 0) (by
        have hUl : (U 0)ᴴ * U 0 = 1 := Matrix.mem_unitaryGroup_iff'.mp (hU_unit 0)
        have hA0 : A = U 0 * blockDiagMat (fun i ↦ Λ i 0) * (U 0)ᴴ := by simpa using hdecomp 0
        calc (U 0)ᴴ * A * U 0
            = ((U 0)ᴴ * U 0) * blockDiagMat (fun i ↦ Λ i 0) * ((U 0)ᴴ * U 0) := by
              rw [hA0]; simp only [Matrix.mul_assoc]
          _ = blockDiagMat (fun i ↦ Λ i 0) := by rw [hUl, Matrix.one_mul, Matrix.mul_one]) 0
    simpa [V, hΛ00] using hinv
  have hVi₂ : ∀ c : Fin (r 0), V i₂ c = 0 := by
    intro c
    have hent := congrFun (congrFun hAV i₂) c
    rw [Matrix.mul_apply, Matrix.zero_apply, Finset.sum_eq_single i₂] at hent
    · have hAi₂ : A i₂ i₂ = 10 := by
        simp [A, L₀, i₂, blockDiagMat_def]
      rw [hAi₂] at hent
      exact (mul_eq_zero.mp hent).resolve_left (by norm_num)
    · intro b _ hb
      rcases htrich b with rfl | rfl | rfl
      · have h0 : A i₂ i₀ = 0 := by
          simp [A, i₂, i₀, blockDiagMat_def, Matrix.blockDiagonal'_apply_ne]
        rw [h0, zero_mul]
      · have h0 : A i₂ i₁ = 0 := by
          simp [A, i₂, i₁, blockDiagMat_def, Matrix.blockDiagonal'_apply_ne]
        rw [h0, zero_mul]
      · exact False.elim (hb rfl)
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hex_c : ∃ c : Fin (r 0), V i₁ c ≠ 0 := by
    by_contra h_all
    push Not at h_all
    let c₀ : Fin (r 0) := ⟨0, by decide⟩
    let c₁ : Fin (r 0) := ⟨1, by decide⟩
    have hc01 : c₀ ≠ c₁ := by decide
    have hsum_V : ∀ p q : Fin (r 0), (Vᴴ * V) p q = star (V i₀ p) * V i₀ q := fun p q ↦ by
      rw [Matrix.mul_apply, Finset.sum_eq_single i₀]
      · rfl
      · intro b _ hb
        rcases htrich b with rfl | rfl | rfl
        · exact False.elim (hb rfl)
        · simp [h_all q]
        · simp [hVi₂ q]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    have h00 : star (V i₀ c₀) * V i₀ c₀ = 1 := by
      have h1 := congrFun (congrFun hV_iso c₀) c₀
      rwa [hsum_V c₀ c₀, Matrix.one_apply_eq] at h1
    have h11 : star (V i₀ c₁) * V i₀ c₁ = 1 := by
      have h1 := congrFun (congrFun hV_iso c₁) c₁
      rwa [hsum_V c₁ c₁, Matrix.one_apply_eq] at h1
    have h01 : star (V i₀ c₀) * V i₀ c₁ = 0 := by
      have h1 := congrFun (congrFun hV_iso c₀) c₁
      rwa [hsum_V c₀ c₁, Matrix.one_apply_ne hc01] at h1
    have hn0 : star (V i₀ c₀) ≠ 0 := left_ne_zero_of_mul_eq_one h00
    have hn1 : V i₀ c₁ ≠ 0 := right_ne_zero_of_mul_eq_one h11
    exact mul_ne_zero hn0 hn1 h01
  rcases hex_c with ⟨c_star, hc_star⟩
  have hΔAV_i₂ : (ΔA * V) i₂ c_star = V i₁ c_star := by
    rw [Matrix.mul_apply, Finset.sum_eq_single i₁]
    · simp [ΔA, hi₁₂.symm]
    · intro b _ hb
      rcases htrich b with rfl | rfl | rfl
      · simp [ΔA, hi₁₂.symm, hi₀₁]
      · exact False.elim (hb rfl)
      · simp [ΔA, hi₁₂.symm]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hΔAV_ne : ΔA * V ≠ 0 := fun h ↦ hc_star (hΔAV_i₂ ▸ congrFun (congrFun h i₂) c_star)
  have hU1_ne : colSlice (U 1) 0 ≠ V := by
    intro heq
    have hinv1 := mul_colSlice_eq_colSlice_mul_of_conjTranspose_mul_eq_blockDiagMat (hU_unit 1)
      (A := A + ΔA) (L := fun i ↦ Λ i 1) (by
        have hUl : (U 1)ᴴ * U 1 = 1 := Matrix.mem_unitaryGroup_iff'.mp (hU_unit 1)
        have hA1 : A + ΔA = U 1 * blockDiagMat (fun i ↦ Λ i 1) * (U 1)ᴴ := by simpa using hdecomp 1
        calc (U 1)ᴴ * (A + ΔA) * U 1
            = ((U 1)ᴴ * U 1) * blockDiagMat (fun i ↦ Λ i 1) * ((U 1)ᴴ * U 1) := by
              rw [hA1]; simp only [Matrix.mul_assoc]
          _ = blockDiagMat (fun i ↦ Λ i 1) := by rw [hUl, Matrix.one_mul, Matrix.mul_one]) 0
    rw [heq, Matrix.add_mul, hAV, zero_add] at hinv1
    have hent := congrFun (congrFun hinv1 i₂) c_star
    rw [hΔAV_i₂, Matrix.mul_apply] at hent
    have hrhs0 : ∑ p : Fin (r 0), V i₂ p * Λ 0 1 p c_star = 0 :=
      Finset.sum_eq_zero fun p _ ↦ by rw [hVi₂ p, zero_mul]
    exact hc_star (hent.trans hrhs0)
  refine ⟨A, ΔA, U, Λ, hr, hA, hΔA, hΔA_ne, hU_ana, hΛ_ana, hU_unit, hdecomp, hgauge, ?_, ?_, ?_,
    hΔAV_ne, hU1_ne⟩
  · rw [hopΔA]; norm_num
  · rw [hopΔA, hδ0]; norm_num
  · rw [hopΔA] at hmin_ge; rw [hδ0] at hmin_ge ⊢; linarith

end Papers.arxiv_2509_10688
end
