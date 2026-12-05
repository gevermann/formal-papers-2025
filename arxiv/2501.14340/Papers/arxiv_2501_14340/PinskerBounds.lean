module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitri Lanier, Julien Béguinot, Olivier
   Rioul, "From Classical to Quantum: Explicit Classical Distributions Achieving Maximal Quantum
   $f$-Divergence", arXiv:2501.14340 (v1), https://arxiv.org/abs/2501.14340. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_14340.DataProcessing

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Quantum Pinsker and Reverse Pinsker Inequalities

This module formalizes Sections III.A and III.B of Dimitri Lanier, Julien Béguinot, and Olivier
Rioul (`arXiv:2501.14340v1`):

1. **Improved quantum $\chi^2$-Pinsker inequality and decoherence application (Section III.A)**:
   - Standard quantum $\chi^2$-Pinsker bound `chiSq_pinsker` ($\chi^2(\rho \| \sigma) \ge
     \|\rho - \sigma\|_1^2$) and piecewise improved bound `thm_improved_pinsker` (and its inverted
     trace-distance form `traceNorm_sub_le_improved_chiSq`).
   - Short-time decoherence bound `temme_decoherence_improved_bound`, strict short-time
     improvement `temme_decoherence_strict_improvement`, and a concrete qutrit (`Fin 3`)
     depolarizing GKLS semigroup witness `depolarizing_gkls_temme_witness`.
2. **Quantum reverse Pinsker inequality for general $f$-divergences (Section III.B)**:
   - Spectral identifications `relOp_minEigenvalue_eq_inf_div` and `relOp_maxEigenvalue_eq_sup_div`
     for $m = \lambda_{\min}(\sigma^{-1/2}\rho\sigma^{-1/2})$ and
     $M = \lambda_{\max}(\sigma^{-1/2}\rho\sigma^{-1/2})$.
   - Unconditional bounds `maxFDivergence_le_reverse_pinsker` and `maxFDivergence_reverse_pinsker`
     in terms of $D_{|x - 1|}^{\max}(\rho \| \sigma)$, repaired bound
     `thm_QrevPinskerbound_repaired` under the exact trace-norm coincidence condition
     $D_{|x - 1|}^{\max}(\rho \| \sigma) = \|\rho - \sigma\|_1$, commuting specialization
     `thm_QrevPinskerbound_of_commute`, and qutrit sharpness witness
     `thm_QrevPinskerbound_sharpness_witness`.

## Main declarations

- `Papers.arxiv_2501_14340.quantumChiSq_nonneg`,
  `Papers.arxiv_2501_14340.traceNorm_sub_le_two`,
  `Papers.arxiv_2501_14340.traceNorm_sub_lt_two_of_posDef`,
  `Papers.arxiv_2501_14340.traceNorm_sub_le_improved_chiSq`,
  `Papers.arxiv_2501_14340.thm_improved_pinsker`,
  `Papers.arxiv_2501_14340.thm_improved_pinsker_le_one`,
  `Papers.arxiv_2501_14340.thm_improved_pinsker_gt_one`,
  `Papers.arxiv_2501_14340.chiSq_pinsker`.
- `Papers.arxiv_2501_14340.temme_decoherence_improved_bound`,
  `Papers.arxiv_2501_14340.temme_decoherence_strict_improvement`,
  `Papers.arxiv_2501_14340.depolarizingJumpOps`,
  `Papers.arxiv_2501_14340.depolarizingJumpOps_def`,
  `Papers.arxiv_2501_14340.depolarizingGKLS`,
  `Papers.arxiv_2501_14340.depolarizingGKLS_def`,
  `Papers.arxiv_2501_14340.depolarizingGKLS_apply`,
  `Papers.arxiv_2501_14340.depolarizing_gkls_temme_witness`.
- `Papers.arxiv_2501_14340.relOp_minEigenvalue_eq_inf_div`,
  `Papers.arxiv_2501_14340.relOp_maxEigenvalue_eq_sup_div`,
  `Papers.arxiv_2501_14340.relOp_eq_one_iff`,
  `Papers.arxiv_2501_14340.relOp_minEigenvalue_lt_one_lt_maxEigenvalue`,
  `Papers.arxiv_2501_14340.maxFDivergence_le_reverse_pinsker`,
  `Papers.arxiv_2501_14340.maxFDivergence_reverse_pinsker`,
  `Papers.arxiv_2501_14340.thm_QrevPinskerbound_repaired`,
  `Papers.arxiv_2501_14340.thm_QrevPinskerbound_repaired_ereal`,
  `Papers.arxiv_2501_14340.maxFDivergence_abs_sub_one_eq_traceNorm_of_commute`,
  `Papers.arxiv_2501_14340.thm_QrevPinskerbound_of_commute`,
  `Papers.arxiv_2501_14340.thm_QrevPinskerbound_sharpness_witness`.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2501.14340v1`):
- Section III.A (`\label{sub-sec:Q-Pinsker}`, Theorem 3 `\label{thm:improved-pinkser}`,
  Eqs. (42), (44), (45)–(46), lines 517–610): `chiSq_pinsker`, `thm_improved_pinsker`,
  `temme_decoherence_improved_bound`, `depolarizing_gkls_temme_witness`.
- Section III.B (Theorem 4 `\label{thm:QrevPinskerbound}`, Eqs. (49)–(51) `\label{eq:cns}` /
  `\label{eq:QuantumBinette}` / `\label{eq:m-and-M}`, and inline proof line 647, lines 612–660):
  `relOp_minEigenvalue_eq_inf_div`, `relOp_maxEigenvalue_eq_sup_div`,
  `maxFDivergence_le_reverse_pinsker`, `maxFDivergence_reverse_pinsker`,
  `thm_QrevPinskerbound_repaired`, `thm_QrevPinskerbound_sharpness_witness`.

## Formalization Notes

In `paper.tex` Section III.B (lines 628–647), Theorem 4 states
that $|\rho - \sigma| \le \rho + \sigma$ (Eq. (49)) implies Eq. (50) via the claim on line 646
that $|\rho - \sigma| \le \rho + \sigma$ implies $D_{|x - 1|}^{\max}(\rho \| \sigma) =
\|\rho - \sigma\|_1$. As shown by `errata_maxFDivergence_abs_sub_one_gt_traceNorm` and
`errata_theorem4_quantumChiSq_counterexample` in
`Papers/arxiv_2501_14340/ErrataCounterexamples.lean`, $|\rho - \sigma| \le \rho + \sigma$ does not
imply $D_{|x - 1|}^{\max}(\rho \| \sigma) = \|\rho - \sigma\|_1$ and Eq. (50) can fail under
$|\rho - \sigma| \le \rho + \sigma$. Here `maxFDivergence_reverse_pinsker` establishes the
unconditional bound with $D_{|x - 1|}^{\max}(\rho \| \sigma)$, and `thm_QrevPinskerbound_repaired`
formalizes Eq. (50) under the exact coincidence hypothesis
$D_{|x - 1|}^{\max}(\rho \| \sigma) = \|\rho - \sigma\|_1$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2501_14340

open ProbabilityTheory
open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder

/-! ### Diagonal-Matrix Helpers (Shared across Section III) -/

section DiagonalHelpers

/-- A diagonal complex matrix with real diagonal entries is Hermitian. -/
theorem isHermitian_diagonal_ofReal {n : Type*} [DecidableEq n] (d : n → ℝ) :
    (Matrix.diagonal fun i ↦ (d i : ℂ)).IsHermitian :=
  Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun i ↦ Complex.conj_ofReal (d i))

/-- Congruence of `Matrix.IsHermitian.maxEigenvalue` along matrix equality. -/
theorem maxEigenvalue_congr {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A B : Matrix n n ℂ} (h : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    hA.maxEigenvalue = hB.maxEigenvalue := by
  subst h; rfl

/-- A diagonal complex matrix with nonnegative real entries summing to `1` is a density matrix. -/
theorem isDensityMatrix_diagonal {n : Type*} [Fintype n] [DecidableEq n] {d : n → ℝ}
    (hd_nn : ∀ i, 0 ≤ d i) (hd_sum : ∑ i, d i = 1) :
    (Matrix.diagonal fun i ↦ (d i : ℂ)).IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff]
  refine ⟨Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_diagonal_ofReal d)
    fun x ↦ ?_, ?_⟩
  · rw [Complex.nonneg_iff]
    have hdot : star x ⬝ᵥ (Matrix.diagonal fun i ↦ (d i : ℂ)) *ᵥ x =
        ∑ i, ((d i * Complex.normSq (x i) : ℝ) : ℂ) := by
      simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, RCLike.star_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Complex.ofReal_mul, ← Complex.mul_conj, mul_comm (starRingEnd ℂ (x i)), mul_assoc]
    rw [hdot]
    refine ⟨?_, ?_⟩
    · simp only [Complex.re_sum, Complex.ofReal_re]
      exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hd_nn i) (Complex.normSq_nonneg _)
    · simp only [Complex.im_sum, Complex.ofReal_im, Finset.sum_const_zero]
  · simp only [Matrix.trace_diagonal, ← Complex.ofReal_sum, hd_sum, Complex.ofReal_one]

/-- A diagonal complex matrix with strictly positive real entries is positive definite. -/
theorem posDef_diagonal {n : Type*} [Finite n] [DecidableEq n] {d : n → ℝ}
    (hd_pos : ∀ i, 0 < d i) :
    (Matrix.diagonal fun i ↦ (d i : ℂ)).PosDef := by
  have := Fintype.ofFinite n
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_diagonal_ofReal d) fun x hx ↦ ?_
  have hex : ∃ i₀ : n, x i₀ ≠ 0 := by
    by_contra! hall
    exact hx (funext hall)
  obtain ⟨i₀, hi₀⟩ := hex
  have hdot : star x ⬝ᵥ (Matrix.diagonal fun i ↦ (d i : ℂ)) *ᵥ x =
      ∑ i, ((d i * Complex.normSq (x i) : ℝ) : ℂ) := by
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, RCLike.star_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.ofReal_mul, ← Complex.mul_conj, mul_comm (starRingEnd ℂ (x i)), mul_assoc]
  rw [hdot, Complex.pos_iff]
  refine ⟨?_, ?_⟩
  · simp only [Complex.re_sum, Complex.ofReal_re]
    exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (hd_pos i).le (Complex.normSq_nonneg _))
      ⟨i₀, Finset.mem_univ i₀, mul_pos (hd_pos i₀) (Complex.normSq_pos.mpr hi₀)⟩
  · simp only [Complex.im_sum, Complex.ofReal_im, Finset.sum_const_zero]

/-- Inverse of a diagonal complex matrix with nonzero real diagonal entries. -/
theorem inv_diagonal_ofReal {n : Type*} [Fintype n] [DecidableEq n] {d : n → ℝ}
    (hd : ∀ i, d i ≠ 0) :
    (Matrix.diagonal fun i ↦ (d i : ℂ))⁻¹ = Matrix.diagonal fun i ↦ ((d i)⁻¹ : ℂ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.diagonal_mul_diagonal]
  have h1 : (fun i ↦ (d i : ℂ) * ((d i)⁻¹ : ℂ)) = fun _ ↦ (1 : ℂ) := by
    ext i
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, mul_inv_cancel₀ (hd i), Complex.ofReal_one]
  rw [h1, Matrix.diagonal_one]

/-- Minimum eigenvalue of a real diagonal complex matrix equals the minimum diagonal entry. -/
theorem diagonal_minEigenvalue_eq_inf' {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (d : n → ℝ) :
    (isHermitian_diagonal_ofReal d).minEigenvalue = Finset.univ.inf' Finset.univ_nonempty d := by
  let hD := isHermitian_diagonal_ofReal d
  let e := EuclideanSpace.basisFun n ℂ
  have he_eig : ∀ i : n, (Matrix.diagonal fun j ↦ (d j : ℂ)).toEuclideanLin (e i) =
      (d i : ℂ) • e i := by
    intro i
    ext a
    simp only [e, Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.basisFun_apply,
      Matrix.mulVec_diagonal, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hai : a = i <;> simp [hai]
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_
    have hq := hD.minEigenvalue_mul_norm_sq_le_re_inner (e i)
    have hnorm : ‖e i‖ = 1 := e.orthonormal.1 i
    have hinner : RCLike.re ⟪e i, (Matrix.diagonal fun j ↦ (d j : ℂ)).toEuclideanLin (e i)⟫_ℂ =
        d i := by
      rw [he_eig i, inner_smul_right, inner_self_eq_norm_sq_to_K, hnorm]
      simp
    rw [hnorm, hinner] at hq
    linarith
  · obtain ⟨k, hk⟩ := hD.isLeast_range_eigenvalues_minEigenvalue.1
    let v := hD.eigenvectorBasis k
    have hv_norm : ‖v‖ = 1 := hD.eigenvectorBasis.orthonormal.1 k
    have hv_eig : (Matrix.diagonal fun j ↦ (d j : ℂ)).toEuclideanLin v =
        (hD.minEigenvalue : ℂ) • v := by
      have h := Matrix.IsHermitian.toEuclideanLin_eigenvectorBasis hD k
      rw [hk] at h
      exact h
    have hinner_lhs :
        RCLike.re ⟪v, (Matrix.diagonal fun j ↦ (d j : ℂ)).toEuclideanLin v⟫_ℂ =
          hD.minEigenvalue := by
      rw [hv_eig, inner_smul_right, inner_self_eq_norm_sq_to_K, hv_norm]
      simp
    have hinner_rhs :
        RCLike.re ⟪v, (Matrix.diagonal fun j ↦ (d j : ℂ)).toEuclideanLin v⟫_ℂ =
          ∑ i : n, d i * ‖v.ofLp i‖ ^ 2 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal,
        Pi.star_apply, RCLike.star_def, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hterm : (d i : ℂ) * v.ofLp i * starRingEnd ℂ (v.ofLp i) =
          ((d i * ‖v.ofLp i‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_mul]
      rw [hterm, RCLike.re_to_complex, Complex.ofReal_re]
    have hsum_v : ∑ i : n, ‖v.ofLp i‖ ^ 2 = 1 := by
      have h1 : ‖v‖ ^ 2 = ∑ i : n, ‖v.ofLp i‖ ^ 2 := by
        simp [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
      rw [← h1, hv_norm, one_pow]
    calc Finset.univ.inf' Finset.univ_nonempty d
        = (Finset.univ.inf' Finset.univ_nonempty d) * ∑ i : n, ‖v.ofLp i‖ ^ 2 := by
          rw [hsum_v, mul_one]
      _ = ∑ i : n, (Finset.univ.inf' Finset.univ_nonempty d) * ‖v.ofLp i‖ ^ 2 :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ i : n, d i * ‖v.ofLp i‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
            (Finset.inf'_le d (Finset.mem_univ i)) (sq_nonneg _)
      _ = hD.minEigenvalue := by rw [← hinner_rhs, hinner_lhs]

/-- Maximum eigenvalue of a real diagonal complex matrix equals the maximum diagonal entry. -/
theorem diagonal_maxEigenvalue_eq_sup' {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (d : n → ℝ) :
    (isHermitian_diagonal_ofReal d).maxEigenvalue = Finset.univ.sup' Finset.univ_nonempty d := by
  let hD := isHermitian_diagonal_ofReal d
  let e := EuclideanSpace.basisFun n ℂ
  have he_eig : ∀ i : n, (Matrix.diagonal fun j ↦ (d j : ℂ)).toEuclideanLin (e i) =
      (d i : ℂ) • e i := by
    intro i
    ext a
    simp only [e, Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.basisFun_apply,
      Matrix.mulVec_diagonal, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hai : a = i <;> simp [hai]
  refine le_antisymm ?_ ?_
  · obtain ⟨k, hk⟩ := hD.isGreatest_range_eigenvalues_maxEigenvalue.1
    let v := hD.eigenvectorBasis k
    have hv_norm : ‖v‖ = 1 := hD.eigenvectorBasis.orthonormal.1 k
    have hv_eig : (Matrix.diagonal fun j ↦ (d j : ℂ)).toEuclideanLin v =
        (hD.maxEigenvalue : ℂ) • v := by
      have h := Matrix.IsHermitian.toEuclideanLin_eigenvectorBasis hD k
      rw [hk] at h
      exact h
    have hinner_lhs :
        RCLike.re ⟪v, (Matrix.diagonal fun j ↦ (d j : ℂ)).toEuclideanLin v⟫_ℂ =
          hD.maxEigenvalue := by
      rw [hv_eig, inner_smul_right, inner_self_eq_norm_sq_to_K, hv_norm]
      simp
    have hinner_rhs :
        RCLike.re ⟪v, (Matrix.diagonal fun j ↦ (d j : ℂ)).toEuclideanLin v⟫_ℂ =
          ∑ i : n, d i * ‖v.ofLp i‖ ^ 2 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal,
        Pi.star_apply, RCLike.star_def, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hterm : (d i : ℂ) * v.ofLp i * starRingEnd ℂ (v.ofLp i) =
          ((d i * ‖v.ofLp i‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_mul]
      rw [hterm, RCLike.re_to_complex, Complex.ofReal_re]
    have hsum_v : ∑ i : n, ‖v.ofLp i‖ ^ 2 = 1 := by
      have h1 : ‖v‖ ^ 2 = ∑ i : n, ‖v.ofLp i‖ ^ 2 := by
        simp [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
      rw [← h1, hv_norm, one_pow]
    calc hD.maxEigenvalue
        = ∑ i : n, d i * ‖v.ofLp i‖ ^ 2 := by rw [← hinner_lhs, hinner_rhs]
      _ ≤ ∑ i : n, (Finset.univ.sup' Finset.univ_nonempty d) * ‖v.ofLp i‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
            (Finset.le_sup' d (Finset.mem_univ i)) (sq_nonneg _)
      _ = (Finset.univ.sup' Finset.univ_nonempty d) * ∑ i : n, ‖v.ofLp i‖ ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ = Finset.univ.sup' Finset.univ_nonempty d := by rw [hsum_v, mul_one]
  · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
    have hq := hD.re_inner_le_maxEigenvalue_mul_norm_sq (e i)
    have hnorm : ‖e i‖ = 1 := e.orthonormal.1 i
    have hinner : RCLike.re ⟪e i, (Matrix.diagonal fun j ↦ (d j : ℂ)).toEuclideanLin (e i)⟫_ℂ =
        d i := by
      rw [he_eig i, inner_smul_right, inner_self_eq_norm_sq_to_K, hnorm]
      simp
    rw [hnorm, hinner] at hq
    linarith

/-- Relative operator of two real diagonal matrices with strictly positive second diagonal. -/
theorem relOp_diagonal_eq {n : Type*} [Fintype n] [DecidableEq n]
    {p q : n → ℝ} (hq_pos : ∀ i, 0 < q i) :
    relOp (Matrix.diagonal fun i ↦ (p i : ℂ)) (Matrix.diagonal fun i ↦ (q i : ℂ)) =
      Matrix.diagonal fun i ↦ ((p i / q i : ℝ) : ℂ) := by
  let σ : Matrix n n ℂ := Matrix.diagonal fun i ↦ (q i : ℂ)
  have hsqrtσ : CFC.sqrt σ = Matrix.diagonal fun i ↦ ((Real.sqrt (q i) : ℝ) : ℂ) := by
    refine CFC.sqrt_unique ?_ ?_
    · rw [Matrix.diagonal_mul_diagonal]
      congr 1; ext i; rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hq_pos i).le]
    · refine Matrix.nonneg_iff_posSemidef.mpr (Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
        (isHermitian_diagonal_ofReal _) fun x ↦ ?_)
      rw [Complex.nonneg_iff]
      have hdot : star x ⬝ᵥ (Matrix.diagonal fun i ↦ ((Real.sqrt (q i) : ℝ) : ℂ)) *ᵥ x =
          ∑ i, ((Real.sqrt (q i) * Complex.normSq (x i) : ℝ) : ℂ) := by
        simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, RCLike.star_def]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Complex.ofReal_mul, ← Complex.mul_conj, mul_comm (starRingEnd ℂ (x i)), mul_assoc]
      rw [hdot]
      refine ⟨?_, ?_⟩
      · simp only [Complex.re_sum, Complex.ofReal_re]
        exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (Real.sqrt_nonneg _) (Complex.normSq_nonneg _)
      · simp only [Complex.im_sum, Complex.ofReal_im, Finset.sum_const_zero]
  have hinv_sqrtσ : (CFC.sqrt σ)⁻¹ =
      Matrix.diagonal fun i ↦ (((Real.sqrt (q i))⁻¹ : ℝ) : ℂ) := by
    rw [hsqrtσ, inv_diagonal_ofReal fun i ↦ (Real.sqrt_pos.mpr (hq_pos i)).ne']
    congr 1; ext i; rw [Complex.ofReal_inv]
  rw [relOp_def, hinv_sqrtσ, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1; ext i
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, mul_right_comm, ← mul_inv,
    Real.mul_self_sqrt (hq_pos i).le, div_eq_mul_inv, mul_comm]

end DiagonalHelpers

/-! ### Section III.A: Improved Quantum Pinsker Inequality for $\chi^2$-Divergence -/

section ImprovedPinsker

/-- Quantum $\chi^2$-divergence is nonnegative on density matrices when `σ` is positive definite. -/
theorem quantumChiSq_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix)
    (hσ_pos : σ.PosDef) : 0 ≤ quantumChiSq ρ σ :=
  isQuantumFDivergence_quantumChiSq.nonneg hρ hσ hσ_pos

/-- Trace distance between any two density matrices is at most `2`. -/
theorem traceNorm_sub_le_two {n : Type*} [Fintype n]
    {ρ σ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    (ρ - σ).traceNorm ≤ 2 := by
  calc (ρ - σ).traceNorm
      = (ρ + (-σ)).traceNorm := by rw [sub_eq_add_neg]
    _ ≤ ρ.traceNorm + (-σ).traceNorm := Matrix.traceNorm_add_le ρ (-σ)
    _ = ρ.traceNorm + σ.traceNorm := by rw [Matrix.traceNorm_neg]
    _ = RCLike.re ρ.trace + RCLike.re σ.trace := by
        rw [hρ.posSemidef.traceNorm_eq_re_trace, hσ.posSemidef.traceNorm_eq_re_trace]
    _ = 2 := by rw [hρ.re_trace, hσ.re_trace]; norm_num

/-- Trace distance between density matrices `ρ, σ` is strictly less than `2` whenever `σ` is
positive definite. -/
theorem traceNorm_sub_lt_two_of_posDef {n : Type*} [Fintype n]
    {ρ σ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix)
    (hσ_pos : σ.PosDef) : (ρ - σ).traceNorm < 2 := by
  classical
  have hle : (ρ - σ).traceNorm ≤ maxFDivergence (fun x ↦ |x - 1|) ρ σ :=
    (theorem_maintheo isQuantumFDivergence_traceNorm ρ σ hρ hσ hσ_pos).1
  have hs_pos := maxDivDistS_pos ρ σ hρ hσ_pos
  rw [maxFDivergence_eq_classicalFDiv_maxDivDist _ ρ σ hρ hσ_pos,
    classicalFDiv_abs_sub_one (fun i ↦ (hs_pos i).le)
      (fun i hi ↦ absurd hi (hs_pos i).ne')] at hle
  exact hle.trans_lt (classicalTV_lt_two_of_ac (isProbDist_maxDivDistR ρ σ hρ hσ_pos)
    (isProbDist_maxDivDistS ρ σ hρ hσ hσ_pos) (fun i hi ↦ absurd hi (hs_pos i).ne'))

private def improvedChiSqInv (u : ℝ) : ℝ :=
  if u ≤ 1 then Real.sqrt u else 2 * u / (1 + u)

private lemma le_improvedChiSqInv {u v : ℝ} (hu : 0 ≤ u) (hv0 : 0 ≤ v) (hv2 : v < 2)
    (h : (if v ≤ 1 then v ^ 2 else v / (2 - v)) ≤ u) :
    v ≤ improvedChiSqInv u := by
  dsimp only [improvedChiSqInv]
  by_cases hv1 : v ≤ 1 <;> by_cases hu1 : u ≤ 1
  · simp only [hv1, hu1, ↓reduceIte] at h ⊢
    exact (Real.le_sqrt hv0 hu).mpr h
  · simp only [hv1, hu1, ↓reduceIte] at h ⊢
    have h1u : 1 ≤ 2 * u / (1 + u) := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    exact hv1.trans h1u
  · simp only [hv1, hu1, ↓reduceIte] at h ⊢
    push Not at hv1
    have hgt1 : 1 < v / (2 - v) := by
      rw [one_lt_div (sub_pos.mpr hv2)]
      linarith
    linarith
  · simp only [hv1, hu1, ↓reduceIte] at h ⊢
    push Not at hv1 hu1
    rw [div_le_iff₀ (sub_pos.mpr hv2)] at h
    rw [le_div_iff₀ (by linarith)]
    linarith

private lemma improvedChiSqInv_mono {u₁ u₂ : ℝ} (h : u₁ ≤ u₂) :
    improvedChiSqInv u₁ ≤ improvedChiSqInv u₂ := by
  dsimp only [improvedChiSqInv]
  by_cases h1 : u₁ ≤ 1 <;> by_cases h2 : u₂ ≤ 1
  · simp only [h1, h2, ↓reduceIte]
    exact Real.sqrt_le_sqrt h
  · simp only [h1, h2, ↓reduceIte]
    push Not at h2
    have hsq1 : Real.sqrt u₁ ≤ 1 := by
      simpa using Real.sqrt_le_sqrt h1
    have h1u2 : 1 ≤ 2 * u₂ / (1 + u₂) := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    exact hsq1.trans h1u2
  · exfalso; exact h1 (h.trans h2)
  · simp only [h1, h2, ↓reduceIte]
    push Not at h1 h2
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith

/-- Inverted form of the improved quantum $\chi^2$-Pinsker inequality:
`‖ρ - σ‖₁ ≤ √(χ²(ρ ‖ σ))` when `χ²(ρ ‖ σ) ≤ 1`, and
`‖ρ - σ‖₁ ≤ 2 χ²(ρ ‖ σ) / (1 + χ²(ρ ‖ σ))` when `1 < χ²(ρ ‖ σ)`. -/
theorem traceNorm_sub_le_improved_chiSq {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix)
    (hσ_pos : σ.PosDef) :
    (ρ - σ).traceNorm ≤
      if quantumChiSq ρ σ ≤ 1 then Real.sqrt (quantumChiSq ρ σ)
      else 2 * quantumChiSq ρ σ / (1 + quantumChiSq ρ σ) := by
  have hclass : ∀ {m : Type} [Fintype m] (p q : m → ℝ),
      IsProbDist p → IsProbDist q → (∀ i, 0 < q i) →
      classicalFDiv (fun x ↦ |x - 1|) p q ≤
        improvedChiSqInv (classicalFDiv (fun x ↦ x ^ 2 - 1) p q) := by
    intro m _ p q hp hq hq_pos
    have hpq : ∀ i, q i = 0 → p i = 0 := fun i hi ↦ absurd hi (hq_pos i).ne'
    rw [classicalFDiv_abs_sub_one (fun i ↦ (hq_pos i).le) hpq,
      classicalFDiv_sq_sub_one hp hq hpq]
    exact le_improvedChiSqInv (classicalChiSq_nonneg fun i ↦ (hq_pos i).le)
      (classicalTV_nonneg p q) (classicalTV_lt_two_of_ac hp hq hpq)
      (nishiyama_sason_chiSq hp hq hpq)
  have hctq := corollary_ctq hclass isQuantumFDivergence_traceNorm ρ σ hρ hσ hσ_pos
  rwa [maxFDivergence_sq_sub_one hρ hσ hσ_pos] at hctq

/-- **Improved quantum Pinsker inequality for $\chi^2$-divergence**:
for density matrices `ρ, σ` with `σ` positive definite, `χ²(ρ ‖ σ)` is bounded below by
`‖ρ - σ‖₁ ^ 2` when `‖ρ - σ‖₁ ≤ 1`, and by `‖ρ - σ‖₁ / (2 - ‖ρ - σ‖₁)` when `1 < ‖ρ - σ‖₁`. -/
theorem thm_improved_pinsker {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix)
    (hσ_pos : σ.PosDef) :
    (if (ρ - σ).traceNorm ≤ 1 then (ρ - σ).traceNorm ^ 2
      else (ρ - σ).traceNorm / (2 - (ρ - σ).traceNorm)) ≤ quantumChiSq ρ σ := by
  have h := traceNorm_sub_le_improved_chiSq hρ hσ hσ_pos
  have hu := quantumChiSq_nonneg hρ hσ hσ_pos
  have hv0 := Matrix.traceNorm_nonneg (ρ - σ)
  have hv2 := traceNorm_sub_lt_two_of_posDef hρ hσ hσ_pos
  by_cases hv1 : (ρ - σ).traceNorm ≤ 1 <;> by_cases hu1 : quantumChiSq ρ σ ≤ 1
  · simp only [hv1, hu1, ↓reduceIte] at h ⊢
    calc (ρ - σ).traceNorm ^ 2
        ≤ (Real.sqrt (quantumChiSq ρ σ)) ^ 2 := pow_le_pow_left₀ hv0 h 2
      _ = quantumChiSq ρ σ := Real.sq_sqrt hu
  · simp only [hv1, hu1, ↓reduceIte] at h ⊢
    push Not at hu1
    have hsq1 : (ρ - σ).traceNorm ^ 2 ≤ 1 := by
      simpa using pow_le_pow_left₀ hv0 hv1 2
    linarith
  · simp only [hv1, hu1, ↓reduceIte] at h ⊢
    push Not at hv1
    have hsq1 : Real.sqrt (quantumChiSq ρ σ) ≤ 1 := by
      simpa using Real.sqrt_le_sqrt hu1
    linarith
  · simp only [hv1, hu1, ↓reduceIte] at h ⊢
    push Not at hv1 hu1
    rw [le_div_iff₀ (by linarith)] at h
    rw [div_le_iff₀ (sub_pos.mpr hv2)]
    linarith

/-- Small-trace-distance branch of the improved quantum $\chi^2$-Pinsker inequality:
when `‖ρ - σ‖₁ ≤ 1`, `‖ρ - σ‖₁ ^ 2 ≤ χ²(ρ ‖ σ)`. -/
theorem thm_improved_pinsker_le_one {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix)
    (hσ_pos : σ.PosDef) (htv : (ρ - σ).traceNorm ≤ 1) :
    (ρ - σ).traceNorm ^ 2 ≤ quantumChiSq ρ σ := by
  simpa [htv] using thm_improved_pinsker hρ hσ hσ_pos

/-- Large-trace-distance branch of the improved quantum $\chi^2$-Pinsker inequality:
when `1 < ‖ρ - σ‖₁`, `‖ρ - σ‖₁ / (2 - ‖ρ - σ‖₁) ≤ χ²(ρ ‖ σ)`. -/
theorem thm_improved_pinsker_gt_one {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix)
    (hσ_pos : σ.PosDef) (htv : 1 < (ρ - σ).traceNorm) :
    (ρ - σ).traceNorm / (2 - (ρ - σ).traceNorm) ≤ quantumChiSq ρ σ := by
  simpa [not_le.mpr htv] using thm_improved_pinsker hρ hσ hσ_pos

/-- **Standard quantum $\chi^2$-Pinsker inequality**:
`‖ρ - σ‖₁ ^ 2 ≤ χ²(ρ ‖ σ)` for all density matrices `ρ, σ` with `σ` positive definite. -/
theorem chiSq_pinsker {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix)
    (hσ_pos : σ.PosDef) :
    (ρ - σ).traceNorm ^ 2 ≤ quantumChiSq ρ σ := by
  by_cases htv : (ρ - σ).traceNorm ≤ 1
  · exact thm_improved_pinsker_le_one hρ hσ hσ_pos htv
  · push Not at htv
    have hv0 := Matrix.traceNorm_nonneg (ρ - σ)
    have hv2 := traceNorm_sub_lt_two_of_posDef hρ hσ hσ_pos
    have hgt := thm_improved_pinsker_gt_one hρ hσ hσ_pos htv
    have hsq_le : (ρ - σ).traceNorm ^ 2 ≤ (ρ - σ).traceNorm / (2 - (ρ - σ).traceNorm) := by
      rw [le_div_iff₀ (sub_pos.mpr hv2)]
      nlinarith [sq_nonneg ((ρ - σ).traceNorm - 1)]
    exact hsq_le.trans hgt

/-- **Improved Temme et al. decoherence bound**: if the quantum $\chi^2$-divergence
along a state trajectory `ρt` decays as `χ²(ρt ‖ σ) ≤ exp(-lam * t) * χ²(ρ₀ ‖ σ)`, then
`‖ρt - σ‖₁` is bounded by `(2 exp(-lam * t) χ²(ρ₀ ‖ σ)) / (1 + exp(-lam * t) χ²(ρ₀ ‖ σ))` when
`exp(lam * t) < χ²(ρ₀ ‖ σ)`, and by `exp(-(lam / 2) * t) √(χ²(ρ₀ ‖ σ))` otherwise. -/
theorem temme_decoherence_improved_bound {n : Type*} [Fintype n] [DecidableEq n]
    {ρ₀ ρt σ : Matrix n n ℂ} (hρ₀ : ρ₀.IsDensityMatrix) (hρt : ρt.IsDensityMatrix)
    (hσ : σ.IsDensityMatrix) (hσ_pos : σ.PosDef) (lam t : ℝ)
    (hdecay : quantumChiSq ρt σ ≤ Real.exp (-lam * t) * quantumChiSq ρ₀ σ) :
    (ρt - σ).traceNorm ≤
      if Real.exp (lam * t) < quantumChiSq ρ₀ σ then
        (2 * Real.exp (-lam * t) * quantumChiSq ρ₀ σ) /
          (1 + Real.exp (-lam * t) * quantumChiSq ρ₀ σ)
      else
        Real.exp (-(lam / 2) * t) * Real.sqrt (quantumChiSq ρ₀ σ) := by
  let B : ℝ := Real.exp (-lam * t) * quantumChiSq ρ₀ σ
  have hχ₀ : 0 ≤ quantumChiSq ρ₀ σ := quantumChiSq_nonneg hρ₀ hσ hσ_pos
  have hstep : (ρt - σ).traceNorm ≤ improvedChiSqInv B :=
    (traceNorm_sub_le_improved_chiSq hρt hσ hσ_pos).trans (improvedChiSqInv_mono hdecay)
  have hcond : (1 < B) ↔ Real.exp (lam * t) < quantumChiSq ρ₀ σ := by
    dsimp only [B]
    have hexp_pos : 0 < Real.exp (lam * t) := Real.exp_pos (lam * t)
    have hneg : Real.exp (-lam * t) = (Real.exp (lam * t))⁻¹ := by
      rw [← Real.exp_neg, neg_mul]
    rw [hneg, inv_mul_eq_div, one_lt_div hexp_pos]
  by_cases hB : B ≤ 1
  · have hnot : ¬ Real.exp (lam * t) < quantumChiSq ρ₀ σ := fun hlt ↦
      not_lt.mpr hB (hcond.mpr hlt)
    simp only [hnot, ↓reduceIte]
    have hsqrt_exp : Real.sqrt (Real.exp (-lam * t)) = Real.exp (-(lam / 2) * t) := by
      rw [← Real.sqrt_sq (Real.exp_nonneg (-(lam / 2) * t)), ← Real.exp_nat_mul]
      congr 2
      ring
    have hB_eq : improvedChiSqInv B =
        Real.exp (-(lam / 2) * t) * Real.sqrt (quantumChiSq ρ₀ σ) := by
      dsimp only [improvedChiSqInv]
      simp only [hB, ↓reduceIte]
      dsimp only [B]
      rw [Real.sqrt_mul (Real.exp_nonneg _), hsqrt_exp]
    rwa [hB_eq] at hstep
  · have hlt : Real.exp (lam * t) < quantumChiSq ρ₀ σ := hcond.mp (not_le.mp hB)
    simp only [hlt, ↓reduceIte]
    have hB_eq : improvedChiSqInv B =
        (2 * Real.exp (-lam * t) * quantumChiSq ρ₀ σ) /
          (1 + Real.exp (-lam * t) * quantumChiSq ρ₀ σ) := by
      dsimp only [improvedChiSqInv]
      simp only [hB, ↓reduceIte]
      dsimp only [B]
      ring
    rwa [hB_eq] at hstep

/-- Strict short-time improvement over Temme et al.'s bound: whenever `1 < B` (corresponding to
`exp(lam * t) < χ²(ρ₀ ‖ σ)`), `2 * B / (1 + B) < √B`. -/
theorem temme_decoherence_strict_improvement {B : ℝ} (hB : 1 < B) :
    2 * B / (1 + B) < Real.sqrt B := by
  have hB_pos : 0 < B := zero_lt_one.trans hB
  set s := Real.sqrt B
  have hs_sq : s ^ 2 = B := Real.sq_sqrt hB_pos.le
  have hs_gt : 1 < s := by
    by_contra! hle
    have hsq : s ^ 2 ≤ 1 := by
      simpa using pow_le_pow_left₀ (Real.sqrt_nonneg B) hle 2
    linarith
  have hcub : 0 < s * (s - 1) ^ 2 :=
    mul_pos (zero_lt_one.trans hs_gt) (sq_pos_of_pos (sub_pos.mpr hs_gt))
  have hid : s * (1 + B) - 2 * B = s * (s - 1) ^ 2 := by
    rw [← hs_sq]
    ring
  rw [div_lt_iff₀ (by linarith)]
  linarith

/-- Kraus jump operators `L_{a, b} = √(q a) |a⟩⟨b|` generating a depolarizing GKLS semigroup with
stationary diagonal distribution `q`. -/
def depolarizingJumpOps {n : Type*} [DecidableEq n] (q : n → ℝ) (p : n × n) : Matrix n n ℂ :=
  ((Real.sqrt (q p.1) : ℝ) : ℂ) • Matrix.single p.1 p.2 1

/-- Definitional unfolding of `depolarizingJumpOps`. -/
theorem depolarizingJumpOps_def {n : Type*} [DecidableEq n] (q : n → ℝ) (p : n × n) :
    depolarizingJumpOps q p = ((Real.sqrt (q p.1) : ℝ) : ℂ) • Matrix.single p.1 p.2 1 := rfl

/-- Depolarizing GKLS Markovian generator `ℒ(ρ) = Tr(ρ) diag(q) - ρ` built via
`Matrix.gklsGenerator`. -/
def depolarizingGKLS {n : Type*} [Fintype n] [DecidableEq n] (q : n → ℝ) :
    Module.End ℂ (Matrix n n ℂ) :=
  Matrix.gklsGenerator 0 (depolarizingJumpOps q)

/-- Definitional unfolding of `depolarizingGKLS`. -/
theorem depolarizingGKLS_def {n : Type*} [Fintype n] [DecidableEq n] (q : n → ℝ) :
    depolarizingGKLS q = Matrix.gklsGenerator 0 (depolarizingJumpOps q) := rfl

/-- Explicit action `depolarizingGKLS q ρ = ρ.trace • diag(q) - ρ` for any probability
vector `q`. -/
theorem depolarizingGKLS_apply {n : Type*} [Fintype n] [DecidableEq n] {q : n → ℝ}
    (hq_nn : ∀ i, 0 ≤ q i) (hq_sum : ∑ i, q i = 1) (ρ : Matrix n n ℂ) :
    depolarizingGKLS q ρ = ρ.trace • Matrix.diagonal (fun k ↦ (q k : ℂ)) - ρ := by
  let L := depolarizingJumpOps q
  have hsingle_conj (a b : n) :
      (Matrix.single a b (1 : ℂ) : Matrix n n ℂ)ᴴ = Matrix.single b a 1 := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.single_apply]
    by_cases hia : a = j <;> by_cases hjb : b = i <;> simp [hia, hjb]
  have hL_conj (a b : n) :
      L (a, b) * ρ * (L (a, b))ᴴ =
        (q a : ℂ) •
          ((Matrix.single a b (1 : ℂ) : Matrix n n ℂ) * ρ *
            (Matrix.single b a (1 : ℂ) : Matrix n n ℂ)) := by
    dsimp only [L, depolarizingJumpOps]
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hsingle_conj]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (hq_nn a)]
  have hterm1 :
      (∑ p : n × n, L p * ρ * (L p)ᴴ) = ρ.trace • Matrix.diagonal (fun k ↦ (q k : ℂ)) := by
    rw [Fintype.sum_prod_type]
    ext i j
    simp only [Matrix.sum_apply, hL_conj, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply]
    have hmid (a b : n) :
        ((Matrix.single a b (1 : ℂ) : Matrix n n ℂ) * ρ *
            (Matrix.single b a (1 : ℂ) : Matrix n n ℂ)) i j =
          if i = a ∧ j = a then ρ b b else 0 := by
      simp only [Matrix.mul_apply, Matrix.single_apply]
      rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single b]
        · by_cases hia : i = a <;> by_cases hja : j = a <;> simp [hia, hja, eq_comm]
        · intro k _ hkb
          simp [Ne.symm hkb]
        · intro hb; exact False.elim (hb (Finset.mem_univ b))
      · intro k _ hkb
        simp [Ne.symm hkb]
      · intro hb; exact False.elim (hb (Finset.mem_univ b))
    simp_rw [hmid]
    by_cases hij : i = j
    · subst hij
      rw [Finset.sum_eq_single i]
      · simp only [true_and, ↓reduceIte, ← Finset.mul_sum, Matrix.trace, Matrix.diag_apply]
        ring
      · intro a _ hai
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        simp [Ne.symm hai]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    · simp only [hij, ↓reduceIte, mul_zero]
      refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
      have hnot : ¬ (i = a ∧ j = a) := fun ⟨hia, hja⟩ ↦ hij (hia.trans hja.symm)
      simp [hnot]
  have hL_dag_L (a b : n) :
      (L (a, b))ᴴ * L (a, b) =
        (q a : ℂ) •
          ((Matrix.single b a (1 : ℂ) : Matrix n n ℂ) *
            (Matrix.single a b (1 : ℂ) : Matrix n n ℂ)) := by
    dsimp only [L, depolarizingJumpOps]
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hsingle_conj]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (hq_nn a)]
  have hsum_dag : (∑ p : n × n, (L p)ᴴ * L p) = 1 := by
    rw [Fintype.sum_prod_type]
    ext i j
    simp only [Matrix.sum_apply, hL_dag_L, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    have hprod (a b : n) :
        ((Matrix.single b a (1 : ℂ) : Matrix n n ℂ) *
            (Matrix.single a b (1 : ℂ) : Matrix n n ℂ)) i j =
          if i = b ∧ j = b then 1 else 0 := by
      simp only [Matrix.mul_apply, Matrix.single_apply]
      rw [Finset.sum_eq_single a]
      · by_cases hib : i = b <;> by_cases hjb : j = b <;> simp [hib, hjb, eq_comm]
      · intro k _ hka
        simp [Ne.symm hka]
      · intro ha; exact False.elim (ha (Finset.mem_univ a))
    simp_rw [hprod]
    by_cases hij : i = j
    · subst hij
      rw [Finset.sum_comm, Finset.sum_eq_single i]
      · simp only [true_and, ↓reduceIte, mul_one, ← Complex.ofReal_sum, hq_sum, Complex.ofReal_one]
      · intro b _ hbi
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        simp [Ne.symm hbi]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    · simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
      have hnot : ¬ (i = b ∧ j = b) := fun ⟨hib, hjb⟩ ↦ hij (hib.trans hjb.symm)
      simp [hnot]
  have hsum_anti :
      (∑ p : n × n, (1 / 2 : ℂ) • ((L p)ᴴ * L p * ρ + ρ * (L p)ᴴ * L p)) = ρ := by
    have hmul_assoc :
        (∑ p : n × n, ((L p)ᴴ * L p * ρ + ρ * (L p)ᴴ * L p)) =
          (∑ p : n × n, (L p)ᴴ * L p) * ρ + ρ * (∑ p : n × n, (L p)ᴴ * L p) := by
      rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun p _ ↦ Matrix.mul_assoc _ _ _
    rw [← Finset.smul_sum, hmul_assoc, hsum_dag, Matrix.one_mul, Matrix.mul_one, ← two_smul ℂ ρ,
      smul_smul]
    norm_num
  rw [depolarizingGKLS_def, Matrix.gklsGenerator_apply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, sub_self, smul_zero, zero_add]
  change (∑ k : n × n, (L k * ρ * (L k)ᴴ - (1 / 2 : ℂ) • ((L k)ᴴ * L k * ρ + ρ * (L k)ᴴ * L k))) =
    ρ.trace • Matrix.diagonal (fun k ↦ (q k : ℂ)) - ρ
  rw [Finset.sum_sub_distrib, hterm1, hsum_anti]

private lemma depolarizingGKLS_density_evolve_eq {n : Type*} [Fintype n] [DecidableEq n]
    {q : n → ℝ} (hq_nn : ∀ i, 0 ≤ q i) (hq_sum : ∑ i, q i = 1)
    {ρ₀ : Matrix n n ℂ} (hρ₀ : ρ₀.IsDensityMatrix) (t : ℝ) :
    let σ : Matrix n n ℂ := Matrix.diagonal fun i ↦ (q i : ℂ)
    Matrix.superopExp t (depolarizingGKLS q) ρ₀ =
      Real.exp (-t) • (ρ₀ - σ) + σ := by
  intro σ
  have hLσ : depolarizingGKLS q σ = (0 : ℂ) • σ := by
    rw [depolarizingGKLS_apply hq_nn hq_sum]
    have htr : σ.trace = 1 := by
      simp only [σ, Matrix.trace_diagonal, ← Complex.ofReal_sum, hq_sum, Complex.ofReal_one]
    rw [htr, one_smul, sub_self, zero_smul]
  have hLdiff : depolarizingGKLS q (ρ₀ - σ) = (-1 : ℂ) • (ρ₀ - σ) := by
    rw [depolarizingGKLS_apply hq_nn hq_sum]
    have htr : (ρ₀ - σ).trace = 0 := by
      have htrσ : σ.trace = 1 := by
        simp only [σ, Matrix.trace_diagonal, ← Complex.ofReal_sum, hq_sum, Complex.ofReal_one]
      rw [Matrix.trace_sub, hρ₀.trace, htrσ, sub_self]
    rw [htr, zero_smul, zero_sub, neg_one_smul]
  have hρ₀_split : ρ₀ = (ρ₀ - σ) + σ := by abel
  conv_lhs => rw [hρ₀_split, map_add]
  rw [Matrix.superopExp_apply_of_eq_smul hLdiff t, Matrix.superopExp_apply_of_eq_smul hLσ t]
  simp only [mul_zero, Complex.exp_zero, one_smul, mul_neg, mul_one, ← Complex.ofReal_neg,
    ← Complex.ofReal_exp]
  rfl

private lemma quantumChiSq_convex_mix_diag {n : Type*} [Fintype n] [DecidableEq n]
    {ρ₀ σ : Matrix n n ℂ} {c : ℝ} :
    quantumChiSq (c • (ρ₀ - σ) + σ) σ = c ^ 2 * quantumChiSq ρ₀ σ := by
  rw [quantumChiSq_def, quantumChiSq_def]
  have hdiff : (c • (ρ₀ - σ) + σ) - σ = c • (ρ₀ - σ) := by
    ext i j
    simp [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply]
  have hsq : (c • (ρ₀ - σ)) ^ 2 = (c ^ 2) • ((ρ₀ - σ) ^ 2) := by
    ext i j
    simp only [sq, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [hdiff, hsq, Matrix.smul_mul, Matrix.trace_smul, RCLike.smul_re]

/-- **Concrete qutrit (`Fin 3`) GKLS decoherence witness**: for the diagonal qutrit depolarizing
generator `ℒ = depolarizingGKLS ![1/9, 4/9, 4/9]` (verified via
`Matrix.isQDSGenerator_gklsGenerator`) and initial diagonal state `ρ₀ = diag(4/5, 1/10, 1/10)`, we
have `χ²(ρ₀ ‖ σ) = 961 / 200`, `χ²(ρ_t ‖ σ) = exp(-2 t) χ²(ρ₀ ‖ σ) ≤ exp(-t) χ²(ρ₀ ‖ σ)` for
`t ≥ 0`, and at `t = 1/2`, `exp(1/2) < 961 / 200` so `temme_decoherence_strict_improvement` strictly
beats the standard Temme et al. bound `exp(-1/4) √(961 / 200)`. -/
theorem depolarizing_gkls_temme_witness :
    let q : Fin 3 → ℝ := ![1 / 9, 4 / 9, 4 / 9]
    let p₀ : Fin 3 → ℝ := ![4 / 5, 1 / 10, 1 / 10]
    let ρ₀ : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal fun i ↦ (p₀ i : ℂ)
    let σ : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal fun i ↦ (q i : ℂ)
    let ℒ := depolarizingGKLS q
    let ρt := Matrix.superopExp (1 / 2) ℒ ρ₀
    Matrix.IsQDSGenerator ℒ ∧
      ρ₀.IsDensityMatrix ∧
      σ.IsDensityMatrix ∧
      σ.PosDef ∧
      ρt.IsDensityMatrix ∧
      quantumChiSq ρ₀ σ = 961 / 200 ∧
      (∀ t ≥ 0, quantumChiSq (Matrix.superopExp t ℒ ρ₀) σ ≤
        Real.exp (-1 * t) * quantumChiSq ρ₀ σ) ∧
      Real.exp (1 * (1 / 2 : ℝ)) < quantumChiSq ρ₀ σ ∧
      (ρt - σ).traceNorm ≤
        (2 * Real.exp (-1 * (1 / 2 : ℝ)) * quantumChiSq ρ₀ σ) /
          (1 + Real.exp (-1 * (1 / 2 : ℝ)) * quantumChiSq ρ₀ σ) ∧
      (2 * Real.exp (-1 * (1 / 2 : ℝ)) * quantumChiSq ρ₀ σ) /
          (1 + Real.exp (-1 * (1 / 2 : ℝ)) * quantumChiSq ρ₀ σ) <
        Real.exp (-(1 / 2 : ℝ) * (1 / 2 : ℝ)) * Real.sqrt (quantumChiSq ρ₀ σ) := by
  intro q p₀ ρ₀ σ ℒ ρt
  have hq_nn : ∀ i, 0 ≤ q i := fun i ↦ by fin_cases i <;> norm_num [q]
  have hq_pos : ∀ i, 0 < q i := fun i ↦ by fin_cases i <;> norm_num [q]
  have hq_sum : ∑ i, q i = 1 := by rw [Fin.sum_univ_three]; norm_num [q]
  have hp_nn : ∀ i, 0 ≤ p₀ i := fun i ↦ by fin_cases i <;> norm_num [p₀]
  have hp_sum : ∑ i, p₀ i = 1 := by rw [Fin.sum_univ_three]; norm_num [p₀]
  have hgen : Matrix.IsQDSGenerator ℒ :=
    Matrix.isQDSGenerator_gklsGenerator Matrix.isHermitian_zero (depolarizingJumpOps q)
  have hρ₀ : ρ₀.IsDensityMatrix := isDensityMatrix_diagonal hp_nn hp_sum
  have hσ : σ.IsDensityMatrix := isDensityMatrix_diagonal hq_nn hq_sum
  have hσ_pos : σ.PosDef := posDef_diagonal hq_pos
  have hρt_dm : ρt.IsDensityMatrix := by
    have hcptp := hgen (1 / 2) (by norm_num)
    rw [Matrix.isDensityMatrix_iff]
    exact ⟨hcptp.1.posSemidef hρ₀.posSemidef, (hcptp.2 ρ₀).trans hρ₀.trace⟩
  have hchi₀ : quantumChiSq ρ₀ σ = 961 / 200 := by
    have hq_ne : ∀ i, q i ≠ 0 := fun i ↦ (hq_pos i).ne'
    have hσinv : σ⁻¹ = Matrix.diagonal fun i ↦ ((q i)⁻¹ : ℂ) := inv_diagonal_ofReal hq_ne
    have hdiff : ρ₀ - σ = Matrix.diagonal fun i ↦ ((p₀ i - q i : ℝ) : ℂ) := by
      ext i j
      by_cases hij : i = j <;> simp [ρ₀, σ, hij, Complex.ofReal_sub]
    have hsq : (ρ₀ - σ) ^ 2 = Matrix.diagonal fun i ↦ (((p₀ i - q i) ^ 2 : ℝ) : ℂ) := by
      rw [hdiff, sq, Matrix.diagonal_mul_diagonal]
      congr 1; ext i; rw [← Complex.ofReal_mul, sq]
    rw [quantumChiSq_def, hsq, hσinv, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    have hsum_eq :
        (∑ i : Fin 3, (((p₀ i - q i) ^ 2 : ℝ) : ℂ) * ((q i)⁻¹ : ℂ)) =
          ((∑ i : Fin 3, (p₀ i - q i) ^ 2 / q i : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, div_eq_mul_inv]
    rw [hsum_eq]
    simp only [RCLike.re_to_complex, Complex.ofReal_re, Fin.sum_univ_three]
    norm_num [p₀, q]
  have hdecay : ∀ t ≥ 0, quantumChiSq (Matrix.superopExp t ℒ ρ₀) σ ≤
      Real.exp (-1 * t) * quantumChiSq ρ₀ σ := by
    intro t ht
    rw [depolarizingGKLS_density_evolve_eq hq_nn hq_sum hρ₀ t, quantumChiSq_convex_mix_diag,
      ← Real.exp_nat_mul]
    have hle : Real.exp ((2 : ℕ) * (-t)) ≤ Real.exp (-1 * t) :=
      Real.exp_le_exp.mpr (by push_cast; linarith)
    exact mul_le_mul_of_nonneg_right hle (quantumChiSq_nonneg hρ₀ hσ hσ_pos)
  have hexp_lt : Real.exp (1 * (1 / 2 : ℝ)) < quantumChiSq ρ₀ σ := by
    rw [one_mul, hchi₀]
    have h1 : Real.exp (1 / 2 : ℝ) < Real.exp 1 := Real.exp_lt_exp.mpr (by norm_num)
    exact h1.trans (Real.exp_one_lt_three.trans (by norm_num))
  have hB_eq : Real.exp (-1 * (1 / 2 : ℝ)) * quantumChiSq ρ₀ σ =
      (Real.exp (1 * (1 / 2 : ℝ)))⁻¹ * quantumChiSq ρ₀ σ := by
    rw [← Real.exp_neg]; ring_nf
  have hB_gt : 1 < Real.exp (-1 * (1 / 2 : ℝ)) * quantumChiSq ρ₀ σ := by
    rw [hB_eq, inv_mul_eq_div, one_lt_div (Real.exp_pos _)]
    exact hexp_lt
  have hbound := temme_decoherence_improved_bound hρ₀ hρt_dm hσ hσ_pos 1 (1 / 2)
    (hdecay (1 / 2) (by norm_num))
  simp only [hexp_lt, ↓reduceIte] at hbound
  have hstrict := temme_decoherence_strict_improvement hB_gt
  have hsqrt_eq : Real.sqrt (Real.exp (-1 * (1 / 2 : ℝ)) * quantumChiSq ρ₀ σ) =
      Real.exp (-(1 / 2 : ℝ) * (1 / 2 : ℝ)) * Real.sqrt (quantumChiSq ρ₀ σ) := by
    rw [Real.sqrt_mul (Real.exp_nonneg _),
      ← Real.sqrt_sq (Real.exp_nonneg (-(1 / 2 : ℝ) * (1 / 2))), ← Real.exp_nat_mul]
    congr 2; norm_num
  have hstrict' :
      (2 * Real.exp (-1 * (1 / 2 : ℝ)) * quantumChiSq ρ₀ σ) /
          (1 + Real.exp (-1 * (1 / 2 : ℝ)) * quantumChiSq ρ₀ σ) <
        Real.exp (-(1 / 2 : ℝ) * (1 / 2 : ℝ)) * Real.sqrt (quantumChiSq ρ₀ σ) := by
    have hassoc :
        2 * Real.exp (-1 * (1 / 2 : ℝ)) * quantumChiSq ρ₀ σ /
            (1 + Real.exp (-1 * (1 / 2 : ℝ)) * quantumChiSq ρ₀ σ) =
          2 * (Real.exp (-1 * (1 / 2 : ℝ)) * quantumChiSq ρ₀ σ) /
            (1 + Real.exp (-1 * (1 / 2 : ℝ)) * quantumChiSq ρ₀ σ) := by
      ring
    rw [hassoc, ← hsqrt_eq]
    exact hstrict
  exact ⟨hgen, hρ₀, hσ, hσ_pos, hρt_dm, hchi₀, hdecay, hexp_lt, hbound, hstrict'⟩

end ImprovedPinsker

/-! ### Section III.B: Quantum Reverse Pinsker Inequalities for $f$-Divergences -/

section ReversePinsker

/-- Smallest eigenvalue of `relOp ρ σ` equals `min_i (r i / s i)` for the classical
distributions `(r, s)` achieving maximal divergence. -/
theorem relOp_minEigenvalue_eq_inf_div {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {ρ σ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (hσ_pos : σ.PosDef) :
    let hrel := (relOp_posSemidef hρ.posSemidef σ).isHermitian
    hrel.minEigenvalue =
      Finset.univ.inf' Finset.univ_nonempty
        (fun i ↦ maxDivDistR ρ σ hρ hσ_pos i / maxDivDistS ρ σ hρ hσ_pos i) := by
  intro hrel
  have hs_pos := maxDivDistS_pos ρ σ hρ hσ_pos
  have hratio : (fun i : n ↦ maxDivDistR ρ σ hρ hσ_pos i / maxDivDistS ρ σ hρ hσ_pos i) =
      hrel.eigenvalues := funext fun i ↦ by
    rw [maxDivDistR_def, mul_div_cancel_right₀ _ (hs_pos i).ne']
  rw [hratio]
  refine le_antisymm
    (Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ hrel.minEigenvalue_le_eigenvalues i) ?_
  obtain ⟨i, hi⟩ := hrel.isLeast_range_eigenvalues_minEigenvalue.1
  rw [← hi]
  exact Finset.inf'_le hrel.eigenvalues (Finset.mem_univ i)

/-- Largest eigenvalue of `relOp ρ σ` equals `max_i (r i / s i)` for the classical
distributions `(r, s)` achieving maximal divergence. -/
theorem relOp_maxEigenvalue_eq_sup_div {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {ρ σ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (hσ_pos : σ.PosDef) :
    let hrel := (relOp_posSemidef hρ.posSemidef σ).isHermitian
    hrel.maxEigenvalue =
      Finset.univ.sup' Finset.univ_nonempty
        (fun i ↦ maxDivDistR ρ σ hρ hσ_pos i / maxDivDistS ρ σ hρ hσ_pos i) := by
  intro hrel
  have hs_pos := maxDivDistS_pos ρ σ hρ hσ_pos
  have hratio : (fun i : n ↦ maxDivDistR ρ σ hρ hσ_pos i / maxDivDistS ρ σ hρ hσ_pos i) =
      hrel.eigenvalues := funext fun i ↦ by
    rw [maxDivDistR_def, mul_div_cancel_right₀ _ (hs_pos i).ne']
  rw [hratio]
  refine le_antisymm ?_
    (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ hrel.eigenvalues_le_maxEigenvalue i)
  obtain ⟨i, hi⟩ := hrel.isGreatest_range_eigenvalues_maxEigenvalue.1
  rw [← hi]
  exact Finset.le_sup' hrel.eigenvalues (Finset.mem_univ i)

/-- For positive definite `σ`, `relOp ρ σ = 1 ↔ ρ = σ`. -/
theorem relOp_eq_one_iff {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hσ_pos : σ.PosDef) : relOp ρ σ = 1 ↔ ρ = σ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := conjugate_cfc_sqrt_relOp ρ hσ_pos
    rw [← relOp_def, h, Matrix.mul_one, CFC.sqrt_mul_sqrt_self σ hσ_pos.posSemidef.nonneg] at h1
    exact h1.symm
  · subst h
    rw [relOp_def]
    calc (CFC.sqrt ρ)⁻¹ * ρ * (CFC.sqrt ρ)⁻¹
        = (CFC.sqrt ρ)⁻¹ * (CFC.sqrt ρ * CFC.sqrt ρ) * (CFC.sqrt ρ)⁻¹ := by
          rw [CFC.sqrt_mul_sqrt_self ρ hσ_pos.posSemidef.nonneg]
      _ = ((CFC.sqrt ρ)⁻¹ * CFC.sqrt ρ) * (CFC.sqrt ρ * (CFC.sqrt ρ)⁻¹) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [cfc_sqrt_inv_mul hσ_pos, cfc_sqrt_mul_inv hσ_pos, Matrix.one_mul]

/-- For distinct density matrices `ρ ≠ σ` with `σ` positive definite,
`0 ≤ λ_min(σ^{-1/2} ρ σ^{-1/2}) < 1 < λ_max(σ^{-1/2} ρ σ^{-1/2})`. -/
theorem relOp_minEigenvalue_lt_one_lt_maxEigenvalue {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {ρ σ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix)
    (hσ_pos : σ.PosDef) (hne : ρ ≠ σ) :
    let hrel := (relOp_posSemidef hρ.posSemidef σ).isHermitian
    0 ≤ hrel.minEigenvalue ∧ hrel.minEigenvalue < 1 ∧ 1 < hrel.maxEigenvalue := by
  intro hrel
  have hpsd := relOp_posSemidef hρ.posSemidef σ
  have hm_nn : 0 ≤ hrel.minEigenvalue := hrel.posSemidef_iff_minEigenvalue_nonneg.mp hpsd
  have htr : ∑ i : n, maxDivDistR ρ σ hρ hσ_pos i = 1 :=
    isProbDist_iff.mp (isProbDist_maxDivDistR ρ σ hρ hσ_pos) |>.2
  have hts : ∑ i : n, maxDivDistS ρ σ hρ hσ_pos i = 1 :=
    isProbDist_iff.mp (isProbDist_maxDivDistS ρ σ hρ hσ hσ_pos) |>.2
  have hs_pos := maxDivDistS_pos ρ σ hρ hσ_pos
  have hsum_diff : ∑ i : n, (hrel.eigenvalues i - 1) * maxDivDistS ρ σ hρ hσ_pos i = 0 := by
    have hr_eq : ∀ i, hrel.eigenvalues i * maxDivDistS ρ σ hρ hσ_pos i =
        maxDivDistR ρ σ hρ hσ_pos i := fun i ↦ (maxDivDistR_def ρ σ hρ hσ_pos i).symm
    calc ∑ i : n, (hrel.eigenvalues i - 1) * maxDivDistS ρ σ hρ hσ_pos i
        = ∑ i : n, (hrel.eigenvalues i * maxDivDistS ρ σ hρ hσ_pos i -
            maxDivDistS ρ σ hρ hσ_pos i) :=
          Finset.sum_congr rfl fun i _ ↦ by ring
      _ = (∑ i, maxDivDistR ρ σ hρ hσ_pos i) - ∑ i, maxDivDistS ρ σ hρ hσ_pos i := by
          rw [Finset.sum_sub_distrib]; simp_rw [hr_eq]
      _ = 0 := by rw [htr, hts, sub_self]
  have hnot_all_one : ¬ ∀ i, hrel.eigenvalues i = 1 := by
    intro hall
    have hrel1 : relOp ρ σ = 1 := by
      rw [isHermitian_eq_sum_rankOneProj hrel]
      simp_rw [hall, Complex.ofReal_one, one_smul]
      exact sum_rankOneProj_eq_one hrel.eigenvectorBasis
    exact hne ((relOp_eq_one_iff hσ_pos).mp hrel1)
  have hm_lt : hrel.minEigenvalue < 1 := by
    by_contra! hm1
    have hterm_nn : ∀ i : n, 0 ≤ (hrel.eigenvalues i - 1) * maxDivDistS ρ σ hρ hσ_pos i :=
      fun i ↦ mul_nonneg (sub_nonneg.mpr (hm1.trans (hrel.minEigenvalue_le_eigenvalues i)))
        (hs_pos i).le
    have hzero := Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ hterm_nn i) |>.mp hsum_diff
    apply hnot_all_one
    intro i
    rcases mul_eq_zero.mp (hzero i (Finset.mem_univ i)) with h1 | hs0
    · linarith
    · exact absurd hs0 (hs_pos i).ne'
  have hM_gt : 1 < hrel.maxEigenvalue := by
    by_contra! hM1
    have hsum_neg : ∑ i : n, (1 - hrel.eigenvalues i) * maxDivDistS ρ σ hρ hσ_pos i = 0 := by
      calc ∑ i : n, (1 - hrel.eigenvalues i) * maxDivDistS ρ σ hρ hσ_pos i
          = -(∑ i : n, (hrel.eigenvalues i - 1) * maxDivDistS ρ σ hρ hσ_pos i) := by
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
        _ = 0 := by rw [hsum_diff, neg_zero]
    have hterm_nn : ∀ i : n, 0 ≤ (1 - hrel.eigenvalues i) * maxDivDistS ρ σ hρ hσ_pos i :=
      fun i ↦ mul_nonneg (sub_nonneg.mpr ((hrel.eigenvalues_le_maxEigenvalue i).trans hM1))
        (hs_pos i).le
    have hzero := Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ hterm_nn i) |>.mp hsum_neg
    apply hnot_all_one
    intro i
    rcases mul_eq_zero.mp (hzero i (Finset.mem_univ i)) with h1 | hs0
    · linarith
    · exact absurd hs0 (hs_pos i).ne'
  exact ⟨hm_nn, hm_lt, hM_gt⟩

/-- **Unconditional reverse Pinsker bound for `maxFDivergence`**: for any convex `f` on `[0, ∞)`
with `f 1 = 0` (without assuming operator convexity) and any density matrices `ρ, σ` with `σ`
positive definite,
`D_f^{max}(ρ ‖ σ) ≤ (D_{|x - 1|}^{max}(ρ ‖ σ) / 2) * (f m / (1 - m) + f M / (M - 1))`. -/
theorem maxFDivergence_le_reverse_pinsker {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0)
    {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (ρ σ : Matrix n n ℂ) (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) (hσ_pos : σ.PosDef) :
    let hrel := (relOp_posSemidef hρ.posSemidef σ).isHermitian
    let m := hrel.minEigenvalue
    let M := hrel.maxEigenvalue
    maxFDivergence f ρ σ ≤
      (maxFDivergence (fun x ↦ |x - 1|) ρ σ / 2) * (f m / (1 - m) + f M / (M - 1)) := by
  intro hrel m M
  have h2 := maxFDivergence_eq_classicalFDiv_maxDivDist f ρ σ hρ hσ_pos
  have h3 := maxFDivergence_eq_classicalFDiv_maxDivDist (fun x ↦ |x - 1|) ρ σ hρ hσ_pos
  have hs_pos := maxDivDistS_pos ρ σ hρ hσ_pos
  have htv_eq :
      classicalFDiv (fun x ↦ |x - 1|) (maxDivDistR ρ σ hρ hσ_pos) (maxDivDistS ρ σ hρ hσ_pos) =
        classicalTV (maxDivDistR ρ σ hρ hσ_pos) (maxDivDistS ρ σ hρ hσ_pos) :=
    classicalFDiv_abs_sub_one (fun i ↦ (hs_pos i).le) (fun i hi ↦ absurd hi (hs_pos i).ne')
  have hbin := binette_reverse_pinsker_min_max hf hf1 (isProbDist_maxDivDistR ρ σ hρ hσ_pos)
    (isProbDist_maxDivDistS ρ σ hρ hσ hσ_pos) hs_pos
  rw [← relOp_minEigenvalue_eq_inf_div hρ hσ_pos,
    ← relOp_maxEigenvalue_eq_sup_div hρ hσ_pos] at hbin
  rw [h2, h3, htv_eq]
  exact hbin

/-- **Unconditional maximal-trace-distance reverse Pinsker inequality**: for any convex `f` on
`[0, ∞)` with `f 1 = 0`, any quantum $f$-divergence `D`, and any density matrices `ρ, σ` with
`σ` positive definite,
`D ρ σ ≤ (D_{|x - 1|}^{max}(ρ ‖ σ) / 2) * (f m / (1 - m) + f M / (M - 1))`
where `m = λ_min(σ^{-1/2} ρ σ^{-1/2})` and `M = λ_max(σ^{-1/2} ρ σ^{-1/2})`. -/
theorem maxFDivergence_reverse_pinsker.{u} {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0)
    {D : ∀ {n : Type u} [Fintype n] [DecidableEq n], Matrix n n ℂ → Matrix n n ℂ → ℝ}
    (hD : IsQuantumFDivergence.{u} f D) {n : Type u} [Fintype n] [DecidableEq n] [Nonempty n]
    (ρ σ : Matrix n n ℂ) (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) (hσ_pos : σ.PosDef) :
    let hrel := (relOp_posSemidef hρ.posSemidef σ).isHermitian
    let m := hrel.minEigenvalue
    let M := hrel.maxEigenvalue
    D ρ σ ≤ (maxFDivergence (fun x ↦ |x - 1|) ρ σ / 2) * (f m / (1 - m) + f M / (M - 1)) :=
  (theorem_maintheo hD ρ σ hρ hσ hσ_pos).1.trans
    (maxFDivergence_le_reverse_pinsker hf hf1 ρ σ hρ hσ hσ_pos)

/-- **Repaired Quantum Reverse Pinsker Inequality**: under Matsumoto's exact
trace-norm coincidence condition `D_{|x - 1|}^{max}(ρ ‖ σ) = ‖ρ - σ‖₁`, every
quantum $f$-divergence `D` satisfies
`D ρ σ ≤ (‖ρ - σ‖₁ / 2) * (f m / (1 - m) + f M / (M - 1))`. -/
theorem thm_QrevPinskerbound_repaired.{u} {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0)
    {D : ∀ {n : Type u} [Fintype n] [DecidableEq n], Matrix n n ℂ → Matrix n n ℂ → ℝ}
    (hD : IsQuantumFDivergence.{u} f D) {n : Type u} [Fintype n] [DecidableEq n] [Nonempty n]
    (ρ σ : Matrix n n ℂ) (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) (hσ_pos : σ.PosDef)
    (hmats : maxFDivergence (fun x ↦ |x - 1|) ρ σ = (ρ - σ).traceNorm) :
    let hrel := (relOp_posSemidef hρ.posSemidef σ).isHermitian
    let m := hrel.minEigenvalue
    let M := hrel.maxEigenvalue
    D ρ σ ≤ ((ρ - σ).traceNorm / 2) * (f m / (1 - m) + f M / (M - 1)) := by
  simpa only [hmats] using maxFDivergence_reverse_pinsker hf hf1 hD ρ σ hρ hσ hσ_pos

/-- Extended-real (`EReal`) version of the repaired Quantum Reverse Pinsker Inequality. -/
theorem thm_QrevPinskerbound_repaired_ereal.{u} {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0)
    {D : ∀ {n : Type u} [Fintype n] [DecidableEq n], Matrix n n ℂ → Matrix n n ℂ → EReal}
    (hD : IsQuantumFDivergenceEReal.{u} f D) {n : Type u} [Fintype n] [DecidableEq n] [Nonempty n]
    (ρ σ : Matrix n n ℂ) (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) (hσ_pos : σ.PosDef)
    (hmats : maxFDivergence (fun x ↦ |x - 1|) ρ σ = (ρ - σ).traceNorm) :
    let hrel := (relOp_posSemidef hρ.posSemidef σ).isHermitian
    let m := hrel.minEigenvalue
    let M := hrel.maxEigenvalue
    D ρ σ ≤ (((ρ - σ).traceNorm / 2) * (f m / (1 - m) + f M / (M - 1)) : EReal) := by
  have h1 := (theorem_maintheo_ereal hD ρ σ hρ hσ hσ_pos).1
  have h2 := maxFDivergence_le_reverse_pinsker hf hf1 ρ σ hρ hσ hσ_pos
  rw [hmats] at h2
  exact h1.trans (EReal.coe_le_coe_iff.mpr h2)

/-- For commuting density matrices `ρ, σ` with `σ` positive definite,
`D_{|x - 1|}^{max}(ρ ‖ σ) = ‖ρ - σ‖₁`. -/
theorem maxFDivergence_abs_sub_one_eq_traceNorm_of_commute
    {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) (hσ_pos : σ.PosDef)
    (hcomm : Commute ρ σ) :
    maxFDivergence (fun x ↦ |x - 1|) ρ σ = (ρ - σ).traceNorm := by
  obtain ⟨u, p, q, hp, hq⟩ :=
    exists_orthonormalBasis_eigenvectors_of_commute hρ.isHermitian hσ.isHermitian hcomm
  have h1 := maxFDivergence_eq_classicalFDiv_of_commute (fun x ↦ |x - 1|)
    hρ.isHermitian hσ_pos u p q hp hq
  have h2 := isQuantumFDivergence_traceNorm.commute_eq hρ hσ hσ_pos hcomm u p q hp hq
  exact h1.trans h2.symm

/-- Quantum Reverse Pinsker Inequality for commuting states `ρ, σ`. -/
theorem thm_QrevPinskerbound_of_commute.{u} {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0)
    {D : ∀ {n : Type u} [Fintype n] [DecidableEq n], Matrix n n ℂ → Matrix n n ℂ → ℝ}
    (hD : IsQuantumFDivergence.{u} f D) {n : Type u} [Fintype n] [DecidableEq n] [Nonempty n]
    (ρ σ : Matrix n n ℂ) (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) (hσ_pos : σ.PosDef)
    (hcomm : Commute ρ σ) :
    let hrel := (relOp_posSemidef hρ.posSemidef σ).isHermitian
    let m := hrel.minEigenvalue
    let M := hrel.maxEigenvalue
    D ρ σ ≤ ((ρ - σ).traceNorm / 2) * (f m / (1 - m) + f M / (M - 1)) :=
  thm_QrevPinskerbound_repaired hf hf1 hD ρ σ hρ hσ hσ_pos
    (maxFDivergence_abs_sub_one_eq_traceNorm_of_commute hρ hσ hσ_pos hcomm)

/-- **Sharpness witness for the Quantum Reverse Pinsker Inequality**: diagonal qutrit density
matrices `ρ = diag(1/6, 1/3, 1/2)` and `σ = diag(1/3, 1/3, 1/3)` (lifted to `ULift.{u} (Fin 3)`)
satisfy `Commute ρ σ`, Matsumoto's coincidence condition
`D_{|x - 1|}^{max}(ρ ‖ σ) = ‖ρ - σ‖₁`, `m = 1/2`, `M = 3/2`, `‖ρ - σ‖₁ = 1/3`, and attain exact
equality in the quantum reverse Pinsker bound for every quantum $f$-divergence `D` whose generator
satisfies `f 1 = 0`. -/
theorem thm_QrevPinskerbound_sharpness_witness.{u} :
    let p : ULift.{u} (Fin 3) → ℝ := fun i ↦ (![1 / 6, 1 / 3, 1 / 2] : Fin 3 → ℝ) i.down
    let q : ULift.{u} (Fin 3) → ℝ := fun i ↦ (![1 / 3, 1 / 3, 1 / 3] : Fin 3 → ℝ) i.down
    let ρ : Matrix (ULift.{u} (Fin 3)) (ULift.{u} (Fin 3)) ℂ := Matrix.diagonal fun i ↦ (p i : ℂ)
    let σ : Matrix (ULift.{u} (Fin 3)) (ULift.{u} (Fin 3)) ℂ := Matrix.diagonal fun i ↦ (q i : ℂ)
    ∃ (hρ : ρ.IsDensityMatrix),
      σ.IsDensityMatrix ∧
      σ.PosDef ∧
      Commute ρ σ ∧
      maxFDivergence (fun x ↦ |x - 1|) ρ σ = (ρ - σ).traceNorm ∧
      (relOp_posSemidef hρ.posSemidef σ).isHermitian.minEigenvalue = 1 / 2 ∧
      (relOp_posSemidef hρ.posSemidef σ).isHermitian.maxEigenvalue = 3 / 2 ∧
      (ρ - σ).traceNorm = 1 / 3 ∧
      ∀ (f : ℝ → ℝ), f 1 = 0 →
        ∀ (D : ∀ {m : Type u} [Fintype m] [DecidableEq m], Matrix m m ℂ → Matrix m m ℂ → ℝ),
          IsQuantumFDivergence.{u} f D →
            D ρ σ =
              ((ρ - σ).traceNorm / 2) *
                (f ((relOp_posSemidef hρ.posSemidef σ).isHermitian.minEigenvalue) /
                    (1 - (relOp_posSemidef hρ.posSemidef σ).isHermitian.minEigenvalue) +
                  f ((relOp_posSemidef hρ.posSemidef σ).isHermitian.maxEigenvalue) /
                    ((relOp_posSemidef hρ.posSemidef σ).isHermitian.maxEigenvalue - 1)) := by
  intro p q ρ σ
  obtain ⟨hp, hq, hq_pos, _, _, htv0, heq0⟩ := binette_ternary_equality_witness
  have hp_iff := isProbDist_iff.mp hp
  have hq_iff := isProbDist_iff.mp hq
  have hp' : ∀ i, 0 ≤ p i := fun i ↦ hp_iff.1 i.down
  have hq' : ∀ i, 0 ≤ q i := fun i ↦ hq_iff.1 i.down
  have hq_pos' : ∀ i, 0 < q i := fun i ↦ hq_pos i.down
  have hp_sum : ∑ i : ULift.{u} (Fin 3), p i = 1 :=
    (Equiv.sum_comp Equiv.ulift _).trans hp_iff.2
  have hq_sum : ∑ i : ULift.{u} (Fin 3), q i = 1 :=
    (Equiv.sum_comp Equiv.ulift _).trans hq_iff.2
  have hρ : ρ.IsDensityMatrix := isDensityMatrix_diagonal hp' hp_sum
  have hσ : σ.IsDensityMatrix := isDensityMatrix_diagonal hq' hq_sum
  have hσ_pos : σ.PosDef := posDef_diagonal hq_pos'
  have hcomm : Commute ρ σ := by
    rw [Commute, SemiconjBy, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; ext i; exact mul_comm _ _
  have hmats : maxFDivergence (fun x ↦ |x - 1|) ρ σ = (ρ - σ).traceNorm :=
    maxFDivergence_abs_sub_one_eq_traceNorm_of_commute hρ hσ hσ_pos hcomm
  let u₀ := EuclideanSpace.basisFun (ULift.{u} (Fin 3)) ℂ
  have hρ_eig : ∀ i, ρ.toEuclideanLin (u₀ i) = (p i : ℂ) • u₀ i := fun i ↦ by
    ext a
    simp only [u₀, ρ, Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.basisFun_apply,
      Matrix.mulVec_diagonal, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hai : a = i <;> simp [hai]
  have hσ_eig : ∀ i, σ.toEuclideanLin (u₀ i) = (q i : ℂ) • u₀ i := fun i ↦ by
    ext a
    simp only [u₀, σ, Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.basisFun_apply,
      Matrix.mulVec_diagonal, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hai : a = i <;> simp [hai]
  have hrel_diag : relOp ρ σ = Matrix.diagonal fun i ↦ ((p i / q i : ℝ) : ℂ) :=
    relOp_diagonal_eq hq_pos'
  have hm_eq : (relOp_posSemidef hρ.posSemidef σ).isHermitian.minEigenvalue = 1 / 2 := by
    have heq := Matrix.IsHermitian.minEigenvalue_congr hrel_diag
      (relOp_posSemidef hρ.posSemidef σ).isHermitian (isHermitian_diagonal_ofReal fun i ↦ p i / q i)
    rw [heq, diagonal_minEigenvalue_eq_inf']
    refine le_antisymm ?_ ?_
    · exact (Finset.inf'_le (fun i : ULift.{u} (Fin 3) ↦ p i / q i)
        (Finset.mem_univ (ULift.up (0 : Fin 3)))).trans_eq (by dsimp [p, q]; norm_num)
    · refine Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_
      rcases i with ⟨i⟩; fin_cases i <;> dsimp [p, q] <;> norm_num
  have hM_eq : (relOp_posSemidef hρ.posSemidef σ).isHermitian.maxEigenvalue = 3 / 2 := by
    have heq := maxEigenvalue_congr hrel_diag
      (relOp_posSemidef hρ.posSemidef σ).isHermitian (isHermitian_diagonal_ofReal fun i ↦ p i / q i)
    rw [heq, diagonal_maxEigenvalue_eq_sup']
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
      rcases i with ⟨i⟩; fin_cases i <;> dsimp [p, q] <;> norm_num
    · exact le_trans (by dsimp [p, q]; norm_num)
        (Finset.le_sup' (fun i : ULift.{u} (Fin 3) ↦ p i / q i)
          (Finset.mem_univ (ULift.up (2 : Fin 3))))
  have htn_eq : (ρ - σ).traceNorm = 1 / 3 := by
    have htn_c : (ρ - σ).traceNorm = classicalFDiv (fun x ↦ |x - 1|) p q :=
      isQuantumFDivergence_traceNorm.commute_eq hρ hσ hσ_pos hcomm u₀ p q hρ_eig hσ_eig
    rw [htn_c, classicalFDiv_abs_sub_one hq' (fun i hi ↦ absurd hi (hq_pos' i).ne'),
      classicalTV_def]
    exact (Equiv.sum_comp Equiv.ulift (fun i ↦ |((![1 / 6, 1 / 3, 1 / 2] : Fin 3 → ℝ) i) -
      (![1 / 3, 1 / 3, 1 / 3] : Fin 3 → ℝ) i|)).trans (by simpa [classicalTV_def] using htv0)
  refine ⟨hρ, hσ, hσ_pos, hcomm, hmats, hm_eq, hM_eq, htn_eq, fun f hf1 D hD ↦ ?_⟩
  rw [hD.commute_eq hρ hσ hσ_pos hcomm u₀ p q hρ_eig hσ_eig, hm_eq, hM_eq, htn_eq]
  have hcf : classicalFDiv f p q =
      classicalFDiv f (![1 / 6, 1 / 3, 1 / 2] : Fin 3 → ℝ)
        (![1 / 3, 1 / 3, 1 / 3] : Fin 3 → ℝ) := by
    rw [classicalFDiv_def, classicalFDiv_def]
    exact Equiv.sum_comp Equiv.ulift (fun i ↦ f ((![1 / 6, 1 / 3, 1 / 2] : Fin 3 → ℝ) i /
      (![1 / 3, 1 / 3, 1 / 3] : Fin 3 → ℝ) i) * (![1 / 3, 1 / 3, 1 / 3] : Fin 3 → ℝ) i)
  rw [hcf, heq0 f hf1, htv0]

end ReversePinsker

end Papers.arxiv_2501_14340
