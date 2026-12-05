module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ernesto Araya, Hemant Tyagi, "Matching
   correlated VAR time series", arXiv:2511.18553, https://arxiv.org/abs/2511.18553. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ernesto Araya and Hemant Tyagi,
"Matching correlated VAR time series", arXiv:2511.18553 (staged 2026-06-14 source),
https://arxiv.org/abs/2511.18553. Original paper copyright (c) 2026 Ernesto Araya and
Hemant Tyagi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of the CC BY 4.0 legal code at
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2511.18553/README.md.
-/

public import PaperLib.Analysis.Matrix.PseudoDeterminant
public import Papers.arxiv_2511_18553.CycleMatrix
public import TauCeti.Analysis.Matrix.L2OpNorm

import PaperLib.Analysis.Matrix.BlockGershgorin.Basic
import PaperLib.Analysis.Matrix.Interlacing
import Mathlib.Analysis.MeanInequalities
import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Determinant Bound for the Cycle Gram Matrix in VAR(1) Matching

This module proves the determinant lower bound and log-determinant upper bound for the cycle Gram
matrix `cycleMatrixL A m c`, established under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2511.18553».superadd_geo_means`: super-additivity of geometric means for
  nonnegative finite sequences.
* `Papers.«arxiv-2511.18553».isHermitian_det_smul_add_one`,
  `Papers.«arxiv-2511.18553».real_log_prod_mul_add_one_ge`,
  `Papers.«arxiv-2511.18553».log_det_smul_add_one_ge_of_posSemidef`,
  `Papers.«arxiv-2511.18553».det_smul_add_one_rpow_neg_half_le`:
  eigenvalue-product formula and log-determinant / negative-half-power bounds for `γ • Z + 1`.
* `Papers.«arxiv-2511.18553».spectralPseudoDet_mul_mul_transpose_of_rank_eq`,
  `Papers.«arxiv-2511.18553».spectralPseudoDet_mul_mul_transpose_exists_basis`:
  pseudo-determinant congruence factorization for `W * Z * Wᵀ` with full-column-rank `W`.
* `Papers.«arxiv-2511.18553».prod_eigenvalues₀_mul_det_transpose_mul_mul_ge`,
  `Papers.«arxiv-2511.18553».det_transpose_mul_mul_ge_div`,
  `Papers.«arxiv-2511.18553».det_le_l2_opNorm_pow_mul_det_transpose_mul_mul`:
  Poincaré separation determinant lower bounds for `(Uᵀ * M * U).det`.
* `Papers.«arxiv-2511.18553».det_transpose_cycleP_mul_cycleP`,
  `Papers.«arxiv-2511.18553».one_le_det_transpose_cycleP_mul_cycleP_of_strictAnti`,
  `Papers.«arxiv-2511.18553».one_le_det_transpose_cycleP_mul_cycleP`:
  exact block factorization of `((cycleP A m r)ᵀ * cycleP A m r).det` and `1 ≤ det` bound.
* `Papers.«arxiv-2511.18553».l2_opNorm_transpose_cycleP_mul_cycleP_le`:
  block Gershgorin upper bound `‖(cycleP A m r)ᵀ * cycleP A m r‖ ≤ 1 / (1 - ‖A‖) ^ 2`.
* `Papers.«arxiv-2511.18553».spectralPseudoDet_cycleMatrixL_ge`,
  `Papers.«arxiv-2511.18553».det_cycleMatrixL_bound`:
  pseudo-determinant lower bound and main determinant upper bound for `cycleMatrixL A m c`.

## Source correspondence

* `analysis.tex`:
  * `\label{lem:superadd_geo_means}`: `superadd_geo_means`.
  * `\label{lem:bound_logarithm_quant}`: `isHermitian_det_smul_add_one`,
    `real_log_prod_mul_add_one_ge`, `log_det_smul_add_one_ge_of_posSemidef`,
    `det_smul_add_one_rpow_neg_half_le`.
  * `\label{lem:pseudodet_gen_PLPt}`: `pseudoDet_mul_mul_transpose_of_rank_eq`,
    `pseudoDet_mul_mul_transpose_exists_basis`.
  * `\label{lem:bound_PUtPU}`: `prod_eigenvalues₀_mul_det_transpose_mul_mul_ge`,
    `det_transpose_mul_mul_ge_div`, `det_le_l2_opNorm_pow_mul_det_transpose_mul_mul`.
  * `\label{lem:det_PtP}`: `det_transpose_cycleP_mul_cycleP`,
    `one_le_det_transpose_cycleP_mul_cycleP`.
  * `\label{lem:gerschgorin_PtP}`: `l2_opNorm_transpose_cycleP_mul_cycleP_le`.
  * `\label{prop:det_bound}` (`\label{eq:prop_cycles_result}`): `pseudoDet_cycleMatrixL_ge`,
    `det_cycleMatrixL_bound`.
* `appendix_proofs.tex`:
  * `\label{app:proof_sup_geo_means}`, `\label{app:proof_pseudodet_gen_PLPt}`,
    `\label{app:proof_bound_PUtPU}`, `\label{app:proof_lem:det_PtP}`,
    `\label{app:proof_gerschgorin_PtP}`.

## Formalization notes

* In `analysis.tex` (Lemma 10) and
  `appendix_proofs.tex` (Appendix D.4), the explicit product formula for
  `det(Pᵀ P)` omits the decreasing order hypothesis `i_1 > i_2 > ⋯ > i_t` in the statement and
  prints `i_k - i_{k-1} - 1` instead of `i_k - i_{k+1} - 1` in the summation upper limits.
  `det_transpose_cycleP_mul_cycleP` states and proves the corrected formula under `StrictAnti r`,
  and `one_le_det_transpose_cycleP_mul_cycleP` derives `1 ≤ det(Pᵀ P)` for any injective cycle.
-/

public section

noncomputable section

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder Kronecker

namespace Papers.arxiv_2511_18553

/-! ### 1. Super-additivity of geometric means and log-determinant bound -/

section GeometricMeanAndLogDet

/-- Super-additivity of geometric means for nonnegative real sequences. -/
theorem superadd_geo_means {n : ℕ} (hn : 0 < n) (a b : Fin n → ℝ)
    (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k) :
    (∏ k : Fin n, a k) ^ ((1 : ℝ) / n) + (∏ k : Fin n, b k) ^ ((1 : ℝ) / n) ≤
      (∏ k : Fin n, (a k + b k)) ^ ((1 : ℝ) / n) := by
  have hne_exp : ((1 : ℝ) / n) ≠ 0 := by positivity
  by_cases hprod : ∏ k : Fin n, (a k + b k) = 0
  · obtain ⟨k₀, _, hk₀⟩ := Finset.prod_eq_zero_iff.mp hprod
    have ha0 : a k₀ = 0 := by linarith [ha k₀, hb k₀]
    have hb0 : b k₀ = 0 := by linarith [ha k₀, hb k₀]
    have hpa : ∏ k : Fin n, a k = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k₀) ha0
    have hpb : ∏ k : Fin n, b k = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k₀) hb0
    rw [hprod, hpa, hpb, Real.zero_rpow hne_exp, add_zero]
  · have hpos_term : ∀ k : Fin n, 0 < a k + b k := fun k ↦ by
      refine lt_of_le_of_ne (add_nonneg (ha k) (hb k)) (fun h ↦ hprod ?_)
      exact Finset.prod_eq_zero (Finset.mem_univ k) h.symm
    have hpos_prod : 0 < ∏ k : Fin n, (a k + b k) :=
      Finset.prod_pos fun k _ ↦ hpos_term k
    set D : ℝ := (∏ k : Fin n, (a k + b k)) ^ ((1 : ℝ) / n)
    have hD_pos : 0 < D := Real.rpow_pos_of_pos hpos_prod _
    let w : Fin n → ℝ := fun _ ↦ (1 : ℝ) / n
    have hw_nonneg : ∀ k ∈ (Finset.univ : Finset (Fin n)), 0 ≤ w k := fun _ _ ↦ by
      dsimp [w]; positivity
    have hw_sum : ∑ k : Fin n, w k = 1 := by
      simp only [w, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [show (n : ℝ) ≠ 0 by positivity]
    have hA := Real.geom_mean_le_arith_mean_weighted Finset.univ w
      (fun k ↦ a k / (a k + b k)) hw_nonneg hw_sum
      (fun k _ ↦ div_nonneg (ha k) (hpos_term k).le)
    have hB := Real.geom_mean_le_arith_mean_weighted Finset.univ w
      (fun k ↦ b k / (a k + b k)) hw_nonneg hw_sum
      (fun k _ ↦ div_nonneg (hb k) (hpos_term k).le)
    have hLHS_a : (∏ k : Fin n, (a k / (a k + b k)) ^ w k) =
        (∏ k : Fin n, a k) ^ ((1 : ℝ) / n) / D := by
      dsimp [w]
      rw [Real.finsetProd_rpow _ _ (fun k _ ↦ div_nonneg (ha k) (hpos_term k).le),
        Finset.prod_div_distrib, Real.div_rpow (Finset.prod_nonneg fun k _ ↦ ha k)
          hpos_prod.le]
    have hLHS_b : (∏ k : Fin n, (b k / (a k + b k)) ^ w k) =
        (∏ k : Fin n, b k) ^ ((1 : ℝ) / n) / D := by
      dsimp [w]
      rw [Real.finsetProd_rpow _ _ (fun k _ ↦ div_nonneg (hb k) (hpos_term k).le),
        Finset.prod_div_distrib, Real.div_rpow (Finset.prod_nonneg fun k _ ↦ hb k)
          hpos_prod.le]
    have hRHS_sum : (∑ k : Fin n, w k * (a k / (a k + b k))) +
        (∑ k : Fin n, w k * (b k / (a k + b k))) = 1 := by
      rw [← Finset.sum_add_distrib]
      calc ∑ k : Fin n, (w k * (a k / (a k + b k)) + w k * (b k / (a k + b k)))
          = ∑ k : Fin n, w k * ((a k + b k) / (a k + b k)) := by
              refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ = ∑ k : Fin n, w k := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [div_self (hpos_term k).ne', mul_one]
        _ = 1 := hw_sum
    have hdiv : ((∏ k : Fin n, a k) ^ ((1 : ℝ) / n) +
        (∏ k : Fin n, b k) ^ ((1 : ℝ) / n)) / D ≤ 1 := by
      rw [add_div, ← hLHS_a, ← hLHS_b, ← hRHS_sum]
      exact add_le_add hA hB
    exact (div_le_one hD_pos).mp hdiv

/-- Determinant of `γ • Z + 1` as the product over nonzero eigenvalues of a real Hermitian
matrix `Z`. -/
theorem isHermitian_det_smul_add_one {n : Type*} [Fintype n] [DecidableEq n]
    {Z : Matrix n n ℝ} (hZ : Z.IsHermitian) (γ : ℝ) :
    (γ • Z + 1).det =
      ∏ i ∈ Finset.univ.filter (fun i ↦ hZ.eigenvalues i ≠ 0),
        (γ * hZ.eigenvalues i + 1) := by
  have h1 : (hZ.eigenvectorUnitary : Matrix n n ℝ) *
      (hZ.eigenvectorUnitary : Matrix n n ℝ)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hZ.eigenvectorUnitary
  have hspec : γ • Z + 1 =
      (hZ.eigenvectorUnitary : Matrix n n ℝ) *
        Matrix.diagonal (fun i ↦ γ * hZ.eigenvalues i + 1) *
        (hZ.eigenvectorUnitary : Matrix n n ℝ)ᴴ := by
    conv_lhs => rw [hZ.spectral_theorem, Unitary.conjStarAlgAut_apply]
    have hdiag : γ • Matrix.diagonal (RCLike.ofReal ∘ hZ.eigenvalues) + (1 : Matrix n n ℝ) =
        Matrix.diagonal (fun i ↦ γ * hZ.eigenvalues i + 1) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    have hsmul : γ • ((hZ.eigenvectorUnitary : Matrix n n ℝ) *
          Matrix.diagonal (RCLike.ofReal ∘ hZ.eigenvalues) *
          star (hZ.eigenvectorUnitary : Matrix n n ℝ)) =
        (hZ.eigenvectorUnitary : Matrix n n ℝ) *
          (γ • Matrix.diagonal (RCLike.ofReal ∘ hZ.eigenvalues)) *
          (hZ.eigenvectorUnitary : Matrix n n ℝ)ᴴ := by
      rw [← Matrix.smul_mul, ← Matrix.mul_smul, Matrix.star_eq_conjTranspose]
    have h1_term : (1 : Matrix n n ℝ) =
        (hZ.eigenvectorUnitary : Matrix n n ℝ) * (1 : Matrix n n ℝ) *
          (hZ.eigenvectorUnitary : Matrix n n ℝ)ᴴ := by
      rw [Matrix.mul_one, h1]
    rw [hsmul]
    conv_lhs => rhs; rw [h1_term]
    rw [← Matrix.add_mul, ← Matrix.mul_add, hdiag]
  have hdet_u : ((hZ.eigenvectorUnitary : Matrix n n ℝ) *
      (hZ.eigenvectorUnitary : Matrix n n ℝ)ᴴ).det = 1 := by rw [h1, Matrix.det_one]
  rw [hspec, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hdet_u, one_mul,
    Matrix.det_diagonal, ← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun i ↦ hZ.eigenvalues i = 0)]
  have hzero : ∏ i ∈ Finset.univ.filter (fun i ↦ hZ.eigenvalues i = 0),
      (γ * hZ.eigenvalues i + 1) = 1 :=
    Finset.prod_eq_one fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp [hi]
  rw [hzero, one_mul]

/-- Sequence form of the log-product geometric mean lower bound. -/
theorem real_log_prod_mul_add_one_ge {p : ℕ} (hp : 0 < p) (γ : ℝ) (hγ : 0 ≤ γ)
    (lam : Fin p → ℝ) (hlam : ∀ k, 0 ≤ lam k) :
    (p : ℝ) * Real.log (γ * (∏ k : Fin p, lam k) ^ ((1 : ℝ) / p) + 1) ≤
      Real.log (∏ k : Fin p, (γ * lam k + 1)) := by
  have hsg := superadd_geo_means hp (fun k ↦ γ * lam k) (fun _ ↦ 1)
    (fun k ↦ mul_nonneg hγ (hlam k)) (fun _ ↦ zero_le_one)
  have hprod_a : (∏ k : Fin p, (γ * lam k)) ^ ((1 : ℝ) / p) =
      γ * (∏ k : Fin p, lam k) ^ ((1 : ℝ) / p) := by
    have hp_ne : (p : ℝ) ≠ 0 := by positivity
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Real.mul_rpow (pow_nonneg hγ p) (Finset.prod_nonneg fun k _ ↦ hlam k),
      ← Real.rpow_natCast γ p, ← Real.rpow_mul hγ, mul_one_div_cancel hp_ne, Real.rpow_one]
  have hprod_b : (∏ _k : Fin p, (1 : ℝ)) ^ ((1 : ℝ) / p) = 1 := by simp
  rw [hprod_a, hprod_b] at hsg
  have hLHS_pos : 0 < γ * (∏ k : Fin p, lam k) ^ ((1 : ℝ) / p) + 1 := by
    have hnonneg : 0 ≤ γ * (∏ k : Fin p, lam k) ^ ((1 : ℝ) / p) :=
      mul_nonneg hγ (Real.rpow_nonneg (Finset.prod_nonneg fun k _ ↦ hlam k) _)
    linarith
  have hprod_pos : 0 < ∏ k : Fin p, (γ * lam k + 1) :=
    Finset.prod_pos fun k _ ↦ by linarith [mul_nonneg hγ (hlam k)]
  have hlog := Real.log_le_log hLHS_pos hsg
  rw [Real.log_rpow hprod_pos] at hlog
  have hp_pos : (0 : ℝ) < p := by positivity
  calc (p : ℝ) * Real.log (γ * (∏ k : Fin p, lam k) ^ ((1 : ℝ) / p) + 1)
      ≤ (p : ℝ) * (((1 : ℝ) / p) * Real.log (∏ k : Fin p, (γ * lam k + 1))) :=
        mul_le_mul_of_nonneg_left hlog hp_pos.le
    _ = Real.log (∏ k : Fin p, (γ * lam k + 1)) := by
        field_simp [hp_pos.ne']

/-- Log-determinant lower bound for `γ • Z + 1` in terms of `Z.spectralPseudoDet` for PSD `Z`. -/
theorem log_det_smul_add_one_ge_of_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {Z : Matrix n n ℝ} (hZ : Z.PosSemidef) (hr : 1 ≤ Z.rank) {γ : ℝ} (hγ : 0 ≤ γ) :
    (Z.rank : ℝ) * Real.log (γ * Z.spectralPseudoDet ^ ((1 : ℝ) / Z.rank) + 1) ≤
      Real.log (γ • Z + 1).det := by
  classical
  let s : Finset n := Finset.univ.filter (fun i ↦ hZ.isHermitian.eigenvalues i ≠ 0)
  have hs_card : s.card = Z.rank := by
    rw [hZ.isHermitian.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  let e : Fin Z.rank ≃ s := (Finset.equivFinOfCardEq hs_card).symm
  let lam : Fin Z.rank → ℝ := fun k ↦ hZ.isHermitian.eigenvalues (e k).1
  have hlam : ∀ k, 0 ≤ lam k := fun k ↦ hZ.eigenvalues_nonneg (e k).1
  have hprod_lam : (∏ k : Fin Z.rank, lam k) = Z.spectralPseudoDet := by
    rw [hZ.isHermitian.spectralPseudoDet_eq]
    calc ∏ k : Fin Z.rank, hZ.isHermitian.eigenvalues (e k).1
        = ∏ i : s, hZ.isHermitian.eigenvalues i.1 :=
          Fintype.prod_equiv e _ (fun i ↦ hZ.isHermitian.eigenvalues i.1) (fun _ ↦ rfl)
      _ = ∏ i ∈ s, hZ.isHermitian.eigenvalues i := Finset.prod_coe_sort s _
  have hprod_det : (∏ k : Fin Z.rank, (γ * lam k + 1)) = (γ • Z + 1).det := by
    rw [isHermitian_det_smul_add_one hZ.isHermitian γ]
    calc ∏ k : Fin Z.rank, (γ * hZ.isHermitian.eigenvalues (e k).1 + 1)
        = ∏ i : s, (γ * hZ.isHermitian.eigenvalues i.1 + 1) :=
          Fintype.prod_equiv e _ (fun i ↦ γ * hZ.isHermitian.eigenvalues i.1 + 1) (fun _ ↦ rfl)
      _ = ∏ i ∈ s, (γ * hZ.isHermitian.eigenvalues i + 1) :=
          Finset.prod_coe_sort s (fun i ↦ γ * hZ.isHermitian.eigenvalues i + 1)
  have hseq := real_log_prod_mul_add_one_ge hr γ hγ lam hlam
  rwa [hprod_lam, hprod_det] at hseq

/-- Exponentiated inverse-square-root determinant upper bound for `γ • Z + 1`. -/
theorem det_smul_add_one_rpow_neg_half_le {n : Type*} [Fintype n] [DecidableEq n]
    {Z : Matrix n n ℝ} (hZ : Z.PosSemidef) (hr : 1 ≤ Z.rank) {γ : ℝ} (hγ : 0 ≤ γ) :
    (γ • Z + 1).det ^ (-(1 / 2 : ℝ)) ≤
      (γ * Z.spectralPseudoDet ^ ((1 : ℝ) / Z.rank) + 1) ^ (-(Z.rank : ℝ) / 2) := by
  have hdet_pos : 0 < (γ • Z + 1).det := by
    rw [isHermitian_det_smul_add_one hZ.isHermitian γ]
    exact Finset.prod_pos fun i _ ↦ by
      linarith [mul_nonneg hγ (hZ.eigenvalues_nonneg i)]
  have hbase_pos : 0 < γ * Z.spectralPseudoDet ^ ((1 : ℝ) / Z.rank) + 1 := by
    have hnonneg : 0 ≤ γ * Z.spectralPseudoDet ^ ((1 : ℝ) / Z.rank) :=
      mul_nonneg hγ (Real.rpow_nonneg hZ.spectralPseudoDet_nonneg _)
    linarith
  have hlog := log_det_smul_add_one_ge_of_posSemidef hZ hr hγ
  have hmul : Real.log (γ • Z + 1).det * (-(1 / 2 : ℝ)) ≤
      Real.log (γ * Z.spectralPseudoDet ^ ((1 : ℝ) / Z.rank) + 1) * (-(Z.rank : ℝ) / 2) := by
    linarith
  rw [Real.rpow_def_of_pos hdet_pos, Real.rpow_def_of_pos hbase_pos]
  exact Real.exp_le_exp.mpr hmul

end GeometricMeanAndLogDet

/-! ### 2. Pseudo-determinant congruence under full-column-rank maps -/

section PseudoDetCongruence

/-- Pseudo-determinant factorization
`(W * Z * Wᵀ).spectralPseudoDet = Z.spectralPseudoDet * ((W * U)ᵀ * (W * U)).det` for an
orthonormal basis `U` of `range Z` and full-column-rank `W`. -/
theorem pseudoDet_mul_mul_transpose_of_rank_eq {q q' : Type*} [Fintype q] [Fintype q']
    {Z : Matrix q q ℝ} (hZ : Z.PosSemidef) {U : Matrix q (Fin Z.rank) ℝ}
    (hU : Uᵀ * U = 1) (hrange : LinearMap.range U.mulVecLin = LinearMap.range Z.mulVecLin)
    {W : Matrix q' q ℝ} (hW : W.rank = Fintype.card q) :
    ((W * U)ᵀ * (W * U)).PosDef ∧
      (W * Z * Wᵀ).spectralPseudoDet = Z.spectralPseudoDet * ((W * U)ᵀ * (W * U)).det := by
  have hrank : (W * Z).rank = Z.rank := Matrix.rank_mul_eq_right_of_rank_eq_card W Z hW
  obtain ⟨hpd, hpdet, _⟩ :=
    hZ.spectralPseudoDet_mul_mul_transpose_eq_det_mul_spectralPseudoDet hU hrange hrank
  exact ⟨hpd, hpdet.trans (mul_comm _ _)⟩

/-- Existential form of the pseudo-determinant factorization for `W * Z * Wᵀ` when `W` has full
column rank. -/
theorem pseudoDet_mul_mul_transpose_exists_basis {q q' : Type*} [Fintype q] [Fintype q']
    {Z : Matrix q q ℝ} (hZ : Z.PosSemidef) {W : Matrix q' q ℝ} (hW : W.rank = Fintype.card q) :
    ∃ U : Matrix q (Fin Z.rank) ℝ,
      Uᵀ * U = 1 ∧
      LinearMap.range U.mulVecLin = LinearMap.range Z.mulVecLin ∧
      ((W * U)ᵀ * (W * U)).PosDef ∧
      (W * Z * Wᵀ).spectralPseudoDet = Z.spectralPseudoDet * ((W * U)ᵀ * (W * U)).det := by
  obtain ⟨U, hU, hrange, _, _, _⟩ := hZ.exists_orthonormal_factor_real
  obtain ⟨hpd, hpdet⟩ := pseudoDet_mul_mul_transpose_of_rank_eq hZ hU hrange hW
  exact ⟨U, hU, hrange, hpd, hpdet⟩

end PseudoDetCongruence

/-! ### 3. Determinant lower bound via Poincaré separation -/

section PoincareSeparationDet

/-- Determinant of a real Hermitian matrix equals the product of its decreasingly ordered
eigenvalues `eigenvalues₀`. -/
theorem isHermitian_det_eq_prod_eigenvalues₀ {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    A.det = ∏ i : Fin (Fintype.card n), hA.eigenvalues₀ i := by
  rw [hA.det_eq_prod_eigenvalues]
  let e : Fin (Fintype.card n) ≃ n := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  exact (Fintype.prod_equiv e (fun i ↦ hA.eigenvalues₀ i) (fun j ↦ hA.eigenvalues j)
    (fun i ↦ (hA.eigenvalues_apply_equivOfCardEq i).symm)).symm

/-- Determinant of a real Hermitian matrix equals the product of its ascending eigenvalues
`eigenvaluesInc`. -/
private lemma isHermitian_det_eq_prod_eigenvaluesInc {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    A.det = ∏ i : Fin (Fintype.card n), hA.eigenvaluesInc i := by
  rw [isHermitian_det_eq_prod_eigenvalues₀ hA]
  exact Fintype.prod_equiv Fin.revPerm _ _
    fun i ↦ by rw [Matrix.IsHermitian.eigenvaluesInc_def, Fin.revPerm_apply, Fin.rev_rev]

/-- Non-dividing Poincaré separation determinant lower bound:
`M.det ≤ (∏ k < card n - card m, λ_k(M)) * (Uᵀ * M * U).det`. -/
theorem prod_eigenvalues₀_mul_det_transpose_mul_mul_ge
    {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {M : Matrix n n ℝ} (hM : M.PosDef) {U : Matrix n m ℝ} (hU : Uᵀ * U = 1) :
    M.det ≤
      (∏ k : Fin (Fintype.card n - Fintype.card m),
        hM.isHermitian.eigenvalues₀ ⟨k.1, by omega⟩) * (Uᵀ * M * U).det := by
  let B : Matrix m m ℝ := Uᵀ * M * U
  have hB_herm : B.IsHermitian := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_conjTranspose_mul_mul U hM.isHermitian
  have hinter : Matrix.Interlaces hB_herm hM.isHermitian := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.Interlaces.conjTranspose_mul_mul hM.isHermitian (by simpa using hU)
  have hcard : Fintype.card m ≤ Fintype.card n := hinter.card_le
  let c : ℕ := Fintype.card n - Fintype.card m
  let e : Fin (Fintype.card m) ⊕ Fin c ≃ Fin (Fintype.card n) :=
    finSumFinEquiv.trans (Fin.castOrderIso (Nat.add_sub_of_le hcard)).toEquiv
  have hM_split : M.det =
      (∏ i : Fin (Fintype.card m), hM.isHermitian.eigenvaluesInc (Fin.castLE hcard i)) *
        (∏ k : Fin c, hM.isHermitian.eigenvalues₀ ⟨k.1, by omega⟩) := by
    rw [isHermitian_det_eq_prod_eigenvaluesInc hM.isHermitian,
      ← Fintype.prod_equiv e (fun x ↦ hM.isHermitian.eigenvaluesInc (e x))
        hM.isHermitian.eigenvaluesInc (fun _ ↦ rfl),
      Fintype.prod_sum_type]
    congr 1
    refine Fintype.prod_equiv Fin.revPerm
      (fun k ↦ hM.isHermitian.eigenvaluesInc (e (Sum.inr k)))
      (fun k ↦ hM.isHermitian.eigenvalues₀ ⟨k.1, by omega⟩) fun k ↦ ?_
    rw [Matrix.IsHermitian.eigenvaluesInc_def]
    congr 1; ext
    simp only [e, Equiv.trans_apply, finSumFinEquiv_apply_right, RelIso.coe_fn_toEquiv,
      Fin.castOrderIso_apply, Fin.val_rev, Fin.val_cast, Fin.val_natAdd, Fin.revPerm_apply]
    have := k.2; omega
  have hM_eig_pos : ∀ i : Fin (Fintype.card n), 0 ≤ hM.isHermitian.eigenvaluesInc i := fun i ↦ by
    rw [Matrix.IsHermitian.eigenvaluesInc_def]
    exact hM.posSemidef.eigenvalues₀_nonneg i.rev
  have hprod_le : (∏ i : Fin (Fintype.card m),
        hM.isHermitian.eigenvaluesInc (Fin.castLE hcard i)) ≤ B.det := by
    rw [isHermitian_det_eq_prod_eigenvaluesInc hB_herm]
    exact Finset.prod_le_prod₀ (fun i _ ↦ hM_eig_pos _) fun i _ ↦ hinter.le_eigenvaluesInc i
  have htop_nonneg : 0 ≤ ∏ k : Fin c, hM.isHermitian.eigenvalues₀ ⟨k.1, by omega⟩ :=
    Finset.prod_nonneg fun k _ ↦ hM.posSemidef.eigenvalues₀_nonneg ⟨k.1, by omega⟩
  calc M.det
      = (∏ i : Fin (Fintype.card m), hM.isHermitian.eigenvaluesInc (Fin.castLE hcard i)) *
          (∏ k : Fin c, hM.isHermitian.eigenvalues₀ ⟨k.1, by omega⟩) := hM_split
    _ ≤ B.det * (∏ k : Fin c, hM.isHermitian.eigenvalues₀ ⟨k.1, by omega⟩) :=
        mul_le_mul_of_nonneg_right hprod_le htop_nonneg
    _ = (∏ k : Fin c, hM.isHermitian.eigenvalues₀ ⟨k.1, by omega⟩) * B.det := mul_comm _ _

/-- Dividing Poincaré separation determinant lower bound:
`M.det / ∏ k < card n - card m, λ_k(M) ≤ (Uᵀ * M * U).det`. -/
theorem det_transpose_mul_mul_ge_div
    {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {M : Matrix n n ℝ} (hM : M.PosDef) {U : Matrix n m ℝ} (hU : Uᵀ * U = 1) :
    M.det /
        (∏ k : Fin (Fintype.card n - Fintype.card m),
          hM.isHermitian.eigenvalues₀ ⟨k.1, by omega⟩) ≤
      (Uᵀ * M * U).det := by
  have htop_pos : 0 < ∏ k : Fin (Fintype.card n - Fintype.card m),
      hM.isHermitian.eigenvalues₀ ⟨k.1, by omega⟩ := by
    refine Finset.prod_pos fun k _ ↦ ?_
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
    rw [← hM.isHermitian.eigenvalues_apply_equivOfCardEq ⟨k.1, by omega⟩]
    exact hM.eigenvalues_pos _
  exact (div_le_iff₀' htop_pos).mpr (prod_eigenvalues₀_mul_det_transpose_mul_mul_ge hM hU)

/-- Operator-norm corollary of Poincaré separation:
`M.det ≤ ‖M‖ ^ (card n - card m) * (Uᵀ * M * U).det`. -/
theorem det_le_l2_opNorm_pow_mul_det_transpose_mul_mul
    {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {M : Matrix n n ℝ} (hM : M.PosDef) {U : Matrix n m ℝ} (hU : Uᵀ * U = 1) :
    M.det ≤ ‖M‖ ^ (Fintype.card n - Fintype.card m) * (Uᵀ * M * U).det := by
  have hB_pd : (Uᵀ * M * U).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
    · simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.isHermitian_conjTranspose_mul_mul U hM.isHermitian
    · have hUx : U *ᵥ x ≠ 0 := fun h0 ↦ hx <| by
        have h1 : (Uᵀ * U) *ᵥ x = 0 := by rw [← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
        simpa [hU] using h1
      have hpos := hM.dotProduct_mulVec_pos hUx
      have heq : star x ⬝ᵥ (Uᵀ * M * U) *ᵥ x = star (U *ᵥ x) ⬝ᵥ M *ᵥ (U *ᵥ x) := by
        simp only [star_trivial]
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec]
      rwa [heq]
  have heig_le : ∀ k : Fin (Fintype.card n - Fintype.card m),
      hM.isHermitian.eigenvalues₀ ⟨k.1, by omega⟩ ≤ ‖M‖ := fun k ↦ by
    have hnorm := hM.isHermitian.l2_opNorm_eq_norm_eigenvalues
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
    have h1 := norm_le_pi_norm hM.isHermitian.eigenvalues (e ⟨k.1, by omega⟩)
    rw [hM.isHermitian.eigenvalues_apply_equivOfCardEq,
      Real.norm_of_nonneg (hM.posSemidef.eigenvalues₀_nonneg ⟨k.1, by omega⟩), ← hnorm] at h1
    exact h1
  have hprod_le : (∏ k : Fin (Fintype.card n - Fintype.card m),
        hM.isHermitian.eigenvalues₀ ⟨k.1, by omega⟩) ≤
      ‖M‖ ^ (Fintype.card n - Fintype.card m) := by
    calc ∏ k : Fin (Fintype.card n - Fintype.card m),
          hM.isHermitian.eigenvalues₀ ⟨k.1, by omega⟩
        ≤ ∏ _k : Fin (Fintype.card n - Fintype.card m), ‖M‖ :=
          Finset.prod_le_prod₀
            (fun k _ ↦ hM.posSemidef.eigenvalues₀_nonneg ⟨k.1, by omega⟩)
            (fun k _ ↦ heig_le k)
      _ = ‖M‖ ^ (Fintype.card n - Fintype.card m) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact (prod_eigenvalues₀_mul_det_transpose_mul_mul_ge hM hU).trans
    (mul_le_mul_of_nonneg_right hprod_le hB_pd.det_pos.le)

end PoincareSeparationDet

/-! ### 4. Block factorization and determinant of `Pᵀ * P` -/

section DetPtP

private def cycleLowIdx {n : ℕ} (r : Fin (n + 1) → ℕ) (k : Fin (n + 1)) : ℕ :=
  if hk : k.1 < n then r ⟨k.1 + 1, by omega⟩ else 0

private lemma cycleLowIdx_castSucc {n : ℕ} (r : Fin (n + 1) → ℕ) (k : Fin n) :
    cycleLowIdx r k.castSucc = r k.succ := by
  simp only [cycleLowIdx, Fin.val_castSucc, k.isLt, ↓reduceDIte]
  rfl

private lemma cycleLowIdx_last {n : ℕ} (r : Fin (n + 1) → ℕ) :
    cycleLowIdx r (Fin.last n) = 0 := by
  simp [cycleLowIdx]

private lemma cycleLowIdx_le_of_lt {n : ℕ} {r : Fin (n + 1) → ℕ} (hr_anti : StrictAnti r)
    {j k : Fin (n + 1)} (hjk : j < k) : r k ≤ cycleLowIdx r j := by
  have hj : j.1 < n := by omega
  simp only [cycleLowIdx, hj, ↓reduceDIte]
  exact hr_anti.antitone (Fin.le_def.mpr (by simp; omega))

private lemma cycleLowIdx_disjoint {n : ℕ} {r : Fin (n + 1) → ℕ} (hr_anti : StrictAnti r)
    {j k : Fin (n + 1)} (hjk : j ≠ k) (b : ℕ) :
    ¬ ((cycleLowIdx r j ≤ b ∧ b < r j) ∧ (cycleLowIdx r k ≤ b ∧ b < r k)) := by
  intro ⟨⟨hlj, hrj⟩, ⟨hlk, hrk⟩⟩
  rcases lt_trichotomy j k with hlt | heq | hgt
  · have := cycleLowIdx_le_of_lt hr_anti hlt; omega
  · exact hjk heq
  · have := cycleLowIdx_le_of_lt hr_anti hgt; omega

private lemma exists_unique_cycleLowIdx_interval {n : ℕ} {r : Fin (n + 1) → ℕ}
    {k : Fin (n + 1)} {b : ℕ} (hb : b < r k) :
    ∃ j : Fin (n + 1), k ≤ j ∧ cycleLowIdx r j ≤ b ∧ b < r j := by
  let S : Finset (Fin (n + 1)) := Finset.univ.filter (fun j ↦ k ≤ j ∧ b < r j)
  have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hb⟩
  let j := S.max' ⟨k, hkS⟩
  have hjS := Finset.mem_filter.mp (S.max'_mem ⟨k, hkS⟩)
  refine ⟨j, hjS.2.1, ?_, hjS.2.2⟩
  by_cases hj : j.1 < n
  · simp only [cycleLowIdx, hj, ↓reduceDIte]
    let j' : Fin (n + 1) := ⟨j.1 + 1, by omega⟩
    by_contra! hlt
    have hj'S : j' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      le_trans hjS.2.1 (Fin.le_def.mpr (by simp [j']; omega)), hlt⟩
    have hle := S.le_max' j' hj'S
    change j' ≤ j at hle
    rw [Fin.le_def] at hle
    simp only [j'] at hle
    omega
  · simp [cycleLowIdx, hj]

private def cycleFactorV {d n : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (m : ℕ)
    (r : Fin (n + 1) → ℕ) : Matrix (Fin m × Fin d) (Fin (n + 1) × Fin d) ℝ :=
  Matrix.of fun p q ↦
    if cycleLowIdx r q.1 ≤ (p.1 : ℕ) ∧ (p.1 : ℕ) < r q.1 then
      (A ^ (r q.1 - 1 - (p.1 : ℕ))) p.2 q.2
    else 0

private def cycleFactorU {d n : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (r : Fin (n + 1) → ℕ) :
    Matrix (Fin (n + 1) × Fin d) (Fin (n + 1) × Fin d) ℝ :=
  Matrix.of fun p q ↦ if q.1 ≤ p.1 then (A ^ (r q.1 - r p.1)) p.2 q.2 else 0

private lemma cycleP_eq_cycleFactorV_mul_cycleFactorU {d n m : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (r : Fin (n + 1) → ℕ) (hr_anti : StrictAnti r) :
    cycleP A m r = cycleFactorV A m r * cycleFactorU A r := by
  ext ⟨b, u⟩ ⟨k, v⟩
  rw [cycleP_apply, cycleBlockVec_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases hbk : (b : ℕ) < r k
  · simp only [hbk, ↓reduceIte]
    obtain ⟨j₀, hk_le, hlow, hlt⟩ := exists_unique_cycleLowIdx_interval hbk
    rw [Finset.sum_eq_single j₀]
    · simp only [cycleFactorV, cycleFactorU, Matrix.of_apply, hlow, hlt, and_self, ↓reduceIte,
        hk_le]
      have hexp : r j₀ - 1 - (b : ℕ) + (r k - r j₀) = r k - 1 - (b : ℕ) := by
        have := hr_anti.antitone hk_le; omega
      rw [← Matrix.mul_apply, ← pow_add, hexp]
    · intro j _ hj
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      have hdisj := cycleLowIdx_disjoint hr_anti hj (b : ℕ)
      have hnot : ¬ (cycleLowIdx r j ≤ (b : ℕ) ∧ (b : ℕ) < r j) :=
        fun h ↦ hdisj ⟨h, ⟨hlow, hlt⟩⟩
      simp [cycleFactorV, hnot]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · simp only [hbk, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun w _ ↦ ?_
    simp only [cycleFactorV, cycleFactorU, Matrix.of_apply]
    by_cases hkj : k ≤ j
    · have hj_le_k : r j ≤ r k := hr_anti.antitone hkj
      have hnot : ¬ (cycleLowIdx r j ≤ (b : ℕ) ∧ (b : ℕ) < r j) := fun ⟨_, hbj⟩ ↦
        hbk (lt_of_lt_of_le hbj hj_le_k)
      simp [hnot]
    · simp [hkj]

private lemma det_cycleFactorU {d n : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (r : Fin (n + 1) → ℕ) : (cycleFactorU A r).det = 1 := by
  have htri : (cycleFactorU A r).BlockTriangular (OrderDual.toDual ∘ Prod.fst) := by
    rintro ⟨j, w⟩ ⟨k, v⟩ hjk
    change OrderDual.toDual k < OrderDual.toDual j at hjk
    have hlt : j < k := OrderDual.ofDual_lt_ofDual.mpr hjk
    simp [cycleFactorU, not_le.mpr hlt]
  rw [Matrix.BlockTriangular.det_fintype htri]
  refine Finset.prod_eq_one fun a _ ↦ ?_
  let k : Fin (n + 1) := OrderDual.ofDual a
  let e : Fin d ≃ { x : Fin (n + 1) × Fin d // (OrderDual.toDual ∘ Prod.fst) x = a } :=
    { toFun := fun w ↦ ⟨(k, w), rfl⟩
      invFun := fun x ↦ x.1.2
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨j, w⟩, hj⟩ ↦ by
        have hjk : j = k := OrderDual.toDual.injective hj
        subst hjk; rfl }
  have hsub : ((cycleFactorU A r).toSquareBlock (OrderDual.toDual ∘ Prod.fst) a).submatrix
      e e = 1 := by
    ext w v
    simp [Matrix.submatrix_apply, Matrix.toSquareBlock_def, cycleFactorU, e, k]
  rw [← Matrix.det_submatrix_equiv_self e, hsub, Matrix.det_one]

private lemma transpose_cycleFactorV_mul_cycleFactorV_blockTriangular {d n m : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (r : Fin (n + 1) → ℕ) (hr_anti : StrictAnti r) :
    ((cycleFactorV A m r)ᵀ * cycleFactorV A m r).BlockTriangular Prod.fst := by
  rintro ⟨j, w⟩ ⟨k, v⟩ hkj
  have hne : j ≠ k := ne_of_gt hkj
  simp only [Matrix.mul_apply, Matrix.transpose_apply, cycleFactorV, Matrix.of_apply,
    Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun u _ ↦ ?_
  by_cases hj : cycleLowIdx r j ≤ (b : ℕ) ∧ (b : ℕ) < r j
  · have hk : ¬ (cycleLowIdx r k ≤ (b : ℕ) ∧ (b : ℕ) < r k) :=
      fun h ↦ cycleLowIdx_disjoint hr_anti hne (b : ℕ) ⟨hj, h⟩
    simp [hk]
  · simp [hj]

private lemma det_transpose_cycleFactorV_mul_cycleFactorV {d n m : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (r : Fin (n + 1) → ℕ) (hr_anti : StrictAnti r)
    (hr1 : ∀ k, 1 ≤ r k) (hrm : ∀ k, r k ≤ m) :
    ((cycleFactorV A m r)ᵀ * cycleFactorV A m r).det =
      (∏ k : Fin n, (∑ l ∈ Finset.range (r k.castSucc - r k.succ), (A ^ l)ᵀ * A ^ l).det) *
        (∑ l ∈ Finset.range (r (Fin.last n)), (A ^ l)ᵀ * A ^ l).det := by
  rw [Matrix.BlockTriangular.det_fintype
    (transpose_cycleFactorV_mul_cycleFactorV_blockTriangular A r hr_anti)]
  have hblock : ∀ k : Fin (n + 1),
      (((cycleFactorV A m r)ᵀ * cycleFactorV A m r).toSquareBlock Prod.fst k).det =
        (∑ l ∈ Finset.range (r k - cycleLowIdx r k), (A ^ l)ᵀ * A ^ l).det := fun k ↦ by
    let e : Fin d ≃ { x : Fin (n + 1) × Fin d // x.1 = k } :=
      { toFun := fun w ↦ ⟨(k, w), rfl⟩
        invFun := fun x ↦ x.1.2
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨⟨j, w⟩, hj⟩ ↦ by subst hj; rfl }
    have hlow_lt : cycleLowIdx r k < r k := by
      by_cases hk : k.1 < n
      · simp only [cycleLowIdx, hk, ↓reduceDIte]
        exact hr_anti (Fin.lt_def.mpr (by simp))
      · simp only [cycleLowIdx, hk, ↓reduceDIte]; exact hr1 k
    have hsub : (((cycleFactorV A m r)ᵀ * cycleFactorV A m r).toSquareBlock Prod.fst k).submatrix
          e e =
        ∑ l ∈ Finset.range (r k - cycleLowIdx r k), (A ^ l)ᵀ * A ^ l := by
      ext w v
      simp only [Matrix.submatrix_apply, Matrix.toSquareBlock_def, e, Equiv.coe_fn_mk,
        Matrix.mul_apply, Matrix.transpose_apply, cycleFactorV, Matrix.sum_apply, Matrix.of_apply]
      have hterm (b : Fin m) :
          (∑ u : Fin d,
            (if cycleLowIdx r k ≤ (b : ℕ) ∧ (b : ℕ) < r k then
                (A ^ (r k - 1 - (b : ℕ))) u w else 0) *
              (if cycleLowIdx r k ≤ (b : ℕ) ∧ (b : ℕ) < r k then
                (A ^ (r k - 1 - (b : ℕ))) u v else 0)) =
          if cycleLowIdx r k ≤ (b : ℕ) ∧ (b : ℕ) < r k then
            ((A ^ (r k - 1 - (b : ℕ)))ᵀ * A ^ (r k - 1 - (b : ℕ))) w v else 0 := by
        split_ifs
        · rw [Matrix.mul_apply]; simp only [Matrix.transpose_apply]
        · simp
      rw [Fintype.sum_prod_type]
      simp_rw [hterm, ← Finset.sum_filter]
      refine Finset.sum_bij (fun b _ ↦ r k - 1 - (b : ℕ)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro b hb; rw [Finset.mem_filter] at hb; rw [Finset.mem_range]; omega
      · intro b₁ hb₁ b₂ hb₂ heq
        rw [Finset.mem_filter] at hb₁ hb₂; exact Fin.ext (by omega)
      · intro l hl; rw [Finset.mem_range] at hl
        have hbm : r k - 1 - l < m := by have := hrm k; omega
        refine ⟨⟨r k - 1 - l, hbm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · simp only; omega
        · simp only; omega
    rw [← Matrix.det_submatrix_equiv_self e, hsub]
  simp_rw [hblock, Fin.prod_univ_castSucc, cycleLowIdx_castSucc, cycleLowIdx_last, Nat.sub_zero]

/-- Explicit repaired product formula for `((cycleP A m r)ᵀ * cycleP A m r).det` under
`StrictAnti r`. -/
theorem det_transpose_cycleP_mul_cycleP {d n m : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    {r : Fin (n + 1) → ℕ} (hr_anti : StrictAnti r) (hr1 : ∀ k, 1 ≤ r k) (hrm : ∀ k, r k ≤ m) :
    ((cycleP A m r)ᵀ * cycleP A m r).det =
      (∏ k : Fin n, (∑ l ∈ Finset.range (r k.castSucc - r k.succ), (A ^ l)ᵀ * A ^ l).det) *
        (∑ l ∈ Finset.range (r (Fin.last n)), (A ^ l)ᵀ * A ^ l).det := by
  have hfac := cycleP_eq_cycleFactorV_mul_cycleFactorU (m := m) A r hr_anti
  have hGram : (cycleP A m r)ᵀ * cycleP A m r =
      (cycleFactorU A r)ᵀ * ((cycleFactorV A m r)ᵀ * cycleFactorV A m r) *
        cycleFactorU A r := by
    rw [hfac, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
  rw [hGram, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_cycleFactorU, one_mul,
    mul_one, det_transpose_cycleFactorV_mul_cycleFactorV A r hr_anti hr1 hrm]

private lemma one_le_det_sum_range_transpose_mul_pow {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    {s : ℕ} (hs : 1 ≤ s) :
    1 ≤ (∑ l ∈ Finset.range s, (A ^ l)ᵀ * A ^ l).det := by
  rw [← transpose_cycleBlockVec_mul_self_of_le A (m := s) (r := s) le_rfl]
  exact one_le_det_transpose_cycleBlockVec_mul_self A hs le_rfl

/-- Determinant lower bound `1 ≤ ((cycleP A m r)ᵀ * cycleP A m r).det` for strictly decreasing
`r`. -/
theorem one_le_det_transpose_cycleP_mul_cycleP_of_strictAnti {d n m : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) {r : Fin (n + 1) → ℕ} (hr_anti : StrictAnti r)
    (hr1 : ∀ k, 1 ≤ r k) (hrm : ∀ k, r k ≤ m) :
    1 ≤ ((cycleP A m r)ᵀ * cycleP A m r).det := by
  rw [det_transpose_cycleP_mul_cycleP A hr_anti hr1 hrm]
  have hprod : 1 ≤ ∏ k : Fin n,
      (∑ l ∈ Finset.range (r k.castSucc - r k.succ), (A ^ l)ᵀ * A ^ l).det :=
    Finset.one_le_prod₀ fun k _ ↦ one_le_det_sum_range_transpose_mul_pow A
      (by have := hr_anti (Fin.castSucc_lt_succ (i := k)); omega)
  have hlast : 1 ≤ (∑ l ∈ Finset.range (r (Fin.last n)), (A ^ l)ᵀ * A ^ l).det :=
    one_le_det_sum_range_transpose_mul_pow A (hr1 (Fin.last n))
  exact one_le_mul_of_one_le_of_one_le hprod hlast

/-- Determinant lower bound `1 ≤ ((cycleP A m r)ᵀ * cycleP A m r).det` for any injective `r`. -/
theorem one_le_det_transpose_cycleP_mul_cycleP {d t m : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    {r : Fin t → ℕ} (hr_inj : Function.Injective r) (hr1 : ∀ k, 1 ≤ r k) (hrm : ∀ k, r k ≤ m) :
    1 ≤ ((cycleP A m r)ᵀ * cycleP A m r).det := by
  rcases t with _ | n
  · simp
  · let S : Finset ℕ := Finset.univ.image r
    have hS : S.card = n + 1 := by
      rw [Finset.card_image_of_injective _ hr_inj, Finset.card_univ, Fintype.card_fin]
    let f : Fin (n + 1) → S := fun k ↦ ⟨r k, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩
    have hf : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨fun _ _ h ↦ hr_inj (congrArg Subtype.val h), by simp [hS]⟩
    let ef : Fin (n + 1) ≃ S := Equiv.ofBijective f hf
    let o : Fin (n + 1) ≃o S := S.orderIsoOfFin hS
    let σ : Equiv.Perm (Fin (n + 1)) := (Fin.revPerm.trans o.toEquiv).trans ef.symm
    have hcomp : ∀ i : Fin (n + 1), (r ∘ σ) i = (o (Fin.rev i)).1 := fun i ↦ by
      have heq := ef.apply_symm_apply (o (Fin.rev i))
      exact congrArg Subtype.val heq
    have hanti : StrictAnti (r ∘ σ) := fun i j hij ↦ by
      rw [hcomp i, hcomp j]
      exact o.strictMono (Fin.rev_lt_rev.mpr hij)
    let Q : Matrix (Fin (n + 1) × Fin d) (Fin (n + 1) × Fin d) ℝ :=
      (permMat σ)ᵀ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)
    have hQ_orth : Qᵀ * Q = 1 := by
      dsimp [Q]
      rw [← Matrix.kroneckerMap_transpose, Matrix.transpose_transpose, Matrix.transpose_one,
        ← Matrix.mul_kronecker_mul, permMat_mul_transpose_self, Matrix.one_mul,
        Matrix.one_kronecker_one]
    have hQ_det : Qᵀ.det * Q.det = 1 := by rw [← Matrix.det_mul, hQ_orth, Matrix.det_one]
    have hP := cycleP_comp_perm A m r σ
    have hGram : (cycleP A m (r ∘ σ))ᵀ * cycleP A m (r ∘ σ) =
        Qᵀ * ((cycleP A m r)ᵀ * cycleP A m r) * Q := by
      rw [hP, Matrix.transpose_mul]; dsimp only [Q]; simp only [Matrix.mul_assoc]
    have hdet_eq : ((cycleP A m (r ∘ σ))ᵀ * cycleP A m (r ∘ σ)).det =
        ((cycleP A m r)ᵀ * cycleP A m r).det := by
      rw [hGram, Matrix.det_mul, Matrix.det_mul, mul_right_comm, hQ_det, one_mul]
    rw [← hdet_eq]
    exact one_le_det_transpose_cycleP_mul_cycleP_of_strictAnti A hanti
      (fun k ↦ hr1 (σ k)) (fun k ↦ hrm (σ k))

end DetPtP

/-! ### 5. Block Gershgorin bound on `‖(cycleP A m r)ᵀ * cycleP A m r‖` -/

section GershgorinPtP

private lemma l2_opNorm_pow_le {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (l : ℕ) :
    ‖A ^ l‖ ≤ ‖A‖ ^ l := by
  induction l with
  | zero => simpa using Matrix.l2_opNorm_one_le (n := Fin d) (𝕜 := ℝ)
  | succ l ih =>
    rw [pow_succ, pow_succ]
    exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg _))

private lemma sum_l2_opNorm_sq_pow_le {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : ‖A‖ < 1)
    (r : ℕ) : ∑ l ∈ Finset.range r, ‖A ^ l‖ ^ 2 ≤ (1 - ‖A‖ ^ 2)⁻¹ := by
  have hsq_nonneg : 0 ≤ ‖A‖ ^ 2 := sq_nonneg _
  have hsq_lt : ‖A‖ ^ 2 < 1 := by nlinarith [norm_nonneg A]
  have h1 : ∑ l ∈ Finset.range r, ‖A ^ l‖ ^ 2 ≤ ∑ l ∈ Finset.range r, (‖A‖ ^ 2) ^ l := by
    refine Finset.sum_le_sum fun l _ ↦ ?_
    calc ‖A ^ l‖ ^ 2 ≤ (‖A‖ ^ l) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (l2_opNorm_pow_le A l) 2
      _ = (‖A‖ ^ 2) ^ l := by rw [← pow_mul, mul_comm, pow_mul]
  refine h1.trans ?_
  rw [geom_sum_eq hsq_lt.ne]
  have hden : 0 < 1 - ‖A‖ ^ 2 := sub_pos.mpr hsq_lt
  rw [← neg_div_neg_eq, neg_sub, neg_sub, div_eq_mul_inv, inv_eq_one_div]
  have hnum : 1 - (‖A‖ ^ 2) ^ r ≤ 1 := sub_le_self 1 (pow_nonneg hsq_nonneg r)
  calc (1 - (‖A‖ ^ 2) ^ r) * (1 / (1 - ‖A‖ ^ 2))
      ≤ 1 * (1 / (1 - ‖A‖ ^ 2)) := mul_le_mul_of_nonneg_right hnum (by positivity)
    _ = 1 / (1 - ‖A‖ ^ 2) := one_mul _

private lemma sum_l2_opNorm_pow_le {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : ‖A‖ < 1)
    (N : ℕ) : ∑ l ∈ Finset.range N, ‖A‖ ^ l ≤ (1 - ‖A‖)⁻¹ := by
  have hden : 0 < 1 - ‖A‖ := sub_pos.mpr hA
  rw [geom_sum_eq hA.ne, ← neg_div_neg_eq, neg_sub, neg_sub, div_eq_mul_inv]
  have hnum : 1 - ‖A‖ ^ N ≤ 1 := sub_le_self 1 (pow_nonneg (norm_nonneg A) N)
  calc (1 - ‖A‖ ^ N) * (1 - ‖A‖)⁻¹ ≤ 1 * (1 - ‖A‖)⁻¹ :=
        mul_le_mul_of_nonneg_right hnum (by positivity)
    _ = (1 - ‖A‖)⁻¹ := one_mul _

private lemma l2_opNorm_prodBlock_transpose_cycleP_mul_cycleP_diag {d t m : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : ‖A‖ < 1) (r : Fin t → ℕ)
    (hrm : ∀ k, r k ≤ m) (k : Fin t) :
    ‖Matrix.prodBlock ((cycleP A m r)ᵀ * cycleP A m r) k k‖ ≤ (1 - ‖A‖ ^ 2)⁻¹ := by
  have hblock : Matrix.prodBlock ((cycleP A m r)ᵀ * cycleP A m r) k k =
      ∑ l ∈ Finset.range (r k), (A ^ l)ᵀ * A ^ l := by
    ext u v
    rw [Matrix.prodBlock_apply, transpose_cycleP_mul_cycleP_apply,
      transpose_cycleBlockVec_mul_self_of_le A (hrm k)]
  rw [hblock]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ l ∈ Finset.range (r k), ‖(A ^ l)ᵀ * A ^ l‖
      ≤ ∑ l ∈ Finset.range (r k), ‖A ^ l‖ ^ 2 := by
        refine Finset.sum_le_sum fun l _ ↦ ?_
        have hT : ‖(A ^ l)ᵀ‖ = ‖A ^ l‖ := by
          simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
            Matrix.l2_opNorm_conjTranspose (A ^ l)
        exact (Matrix.l2_opNorm_mul _ _).trans_eq (by rw [hT, sq])
    _ ≤ (1 - ‖A‖ ^ 2)⁻¹ := sum_l2_opNorm_sq_pow_le hA (r k)

private lemma l2_opNorm_prodBlock_transpose_cycleP_mul_cycleP_offDiag {d t m : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : ‖A‖ < 1) (r : Fin t → ℕ) (k k' : Fin t) :
    ‖Matrix.prodBlock ((cycleP A m r)ᵀ * cycleP A m r) k k'‖ ≤
      ‖A‖ ^ (max (r k) (r k') - min (r k) (r k')) * (1 - ‖A‖ ^ 2)⁻¹ := by
  have hblock : Matrix.prodBlock ((cycleP A m r)ᵀ * cycleP A m r) k k' =
      ∑ b ∈ Finset.univ.filter (fun b : Fin m ↦ (b : ℕ) < min (r k) (r k')),
        (A ^ (r k - 1 - (b : ℕ)))ᵀ * A ^ (r k' - 1 - (b : ℕ)) := by
    ext u v
    rw [Matrix.prodBlock_apply, transpose_cycleP_mul_cycleP_apply,
      transpose_cycleBlockVec_mul_cycleBlockVec]
  rw [hblock]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ b ∈ Finset.univ.filter (fun b : Fin m ↦ (b : ℕ) < min (r k) (r k')),
      ‖(A ^ (r k - 1 - (b : ℕ)))ᵀ * A ^ (r k' - 1 - (b : ℕ))‖ ≤
        ‖A‖ ^ (max (r k) (r k') - min (r k) (r k')) *
          ‖A ^ (min (r k) (r k') - 1 - (b : ℕ))‖ ^ 2 := fun b hb ↦ by
    rw [Finset.mem_filter] at hb
    have hT : ∀ B : Matrix (Fin d) (Fin d) ℝ, ‖Bᵀ‖ = ‖B‖ := fun B ↦ by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.l2_opNorm_conjTranspose B
    rcases le_total (r k) (r k') with hle | hle
    · have hmin : min (r k) (r k') = r k := min_eq_left hle
      have hmax : max (r k) (r k') = r k' := max_eq_right hle
      have hsplit : r k' - 1 - (b : ℕ) = (r k' - r k) + (r k - 1 - (b : ℕ)) := by
        have := hb.2; rw [hmin] at this; omega
      rw [hmin, hmax, hsplit, pow_add]
      calc ‖(A ^ (r k - 1 - (b : ℕ)))ᵀ * (A ^ (r k' - r k) * A ^ (r k - 1 - (b : ℕ)))‖
          ≤ ‖(A ^ (r k - 1 - (b : ℕ)))ᵀ‖ *
              (‖A ^ (r k' - r k)‖ * ‖A ^ (r k - 1 - (b : ℕ))‖) :=
            (Matrix.l2_opNorm_mul _ _).trans
              (mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
        _ = ‖A ^ (r k' - r k)‖ * ‖A ^ (r k - 1 - (b : ℕ))‖ ^ 2 := by rw [hT]; ring
        _ ≤ ‖A‖ ^ (r k' - r k) * ‖A ^ (r k - 1 - (b : ℕ))‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (l2_opNorm_pow_le A _) (sq_nonneg _)
    · have hmin : min (r k) (r k') = r k' := min_eq_right hle
      have hmax : max (r k) (r k') = r k := max_eq_left hle
      have hsplit : r k - 1 - (b : ℕ) = (r k - r k') + (r k' - 1 - (b : ℕ)) := by
        have := hb.2; rw [hmin] at this; omega
      rw [hmin, hmax, hsplit, pow_add, Matrix.transpose_mul, Matrix.mul_assoc]
      calc ‖(A ^ (r k' - 1 - (b : ℕ)))ᵀ * ((A ^ (r k - r k'))ᵀ * A ^ (r k' - 1 - (b : ℕ)))‖
          ≤ ‖(A ^ (r k' - 1 - (b : ℕ)))ᵀ‖ *
              (‖(A ^ (r k - r k'))ᵀ‖ * ‖A ^ (r k' - 1 - (b : ℕ))‖) :=
            (Matrix.l2_opNorm_mul _ _).trans
              (mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
        _ = ‖A ^ (r k - r k')‖ * ‖A ^ (r k' - 1 - (b : ℕ))‖ ^ 2 := by rw [hT, hT]; ring
        _ ≤ ‖A‖ ^ (r k - r k') * ‖A ^ (r k' - 1 - (b : ℕ))‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (l2_opNorm_pow_le A _) (sq_nonneg _)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (norm_nonneg A) _)
  calc ∑ b ∈ Finset.univ.filter (fun b : Fin m ↦ (b : ℕ) < min (r k) (r k')),
          ‖A ^ (min (r k) (r k') - 1 - (b : ℕ))‖ ^ 2
      ≤ ∑ l ∈ Finset.range (min (r k) (r k')), ‖A ^ l‖ ^ 2 := by
        let s_b := Finset.univ.filter (fun b : Fin m ↦ (b : ℕ) < min (r k) (r k'))
        have hinj : Set.InjOn (fun b : Fin m ↦ min (r k) (r k') - 1 - (b : ℕ)) s_b := by
          intro b₁ hb₁ b₂ hb₂ heq
          have h1 := (Finset.mem_filter.mp hb₁).2
          have h2 := (Finset.mem_filter.mp hb₂).2
          dsimp only at heq
          exact Fin.ext (by omega)
        dsimp only [s_b] at hinj
        rw [← Finset.sum_image (f := fun l ↦ ‖A ^ l‖ ^ 2) hinj]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun l hl ↦ ?_) (fun _ _ _ ↦ sq_nonneg _)
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hl
        exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hb).2; omega)
    _ ≤ (1 - ‖A‖ ^ 2)⁻¹ := sum_l2_opNorm_sq_pow_le hA _

private lemma sum_offDiag_lt_le {t : ℕ} {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1)
    {r : Fin t → ℕ} (hr_inj : Function.Injective r) (k : Fin t) :
    (∑ k' ∈ (Finset.univ.erase k).filter (fun k' ↦ r k' < r k), x ^ (r k - r k')) ≤
      x * (1 - x)⁻¹ := by
  let s_lt := (Finset.univ.erase k).filter (fun k' ↦ r k' < r k)
  have hrewrite : ∀ k' ∈ s_lt, x ^ (r k - r k') = x * x ^ (r k - r k' - 1) := fun k' hk' ↦ by
    have hlt := (Finset.mem_filter.mp hk').2
    rw [← pow_succ', show (r k - r k' - 1) + 1 = r k - r k' by omega]
  rw [Finset.sum_congr rfl hrewrite, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hx0
  have hinj : Set.InjOn (fun k' : Fin t ↦ r k - r k' - 1) s_lt := fun a ha b hb heq ↦ by
    have ha_lt := (Finset.mem_filter.mp ha).2
    have hb_lt := (Finset.mem_filter.mp hb).2
    dsimp only at heq
    exact hr_inj (by omega)
  calc ∑ k' ∈ s_lt, x ^ (r k - r k' - 1)
      = ∑ l ∈ s_lt.image (fun k' ↦ r k - r k' - 1), x ^ l :=
        (Finset.sum_image hinj).symm
    _ ≤ ∑ l ∈ Finset.range (r k), x ^ l := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun l hl ↦ ?_)
          (fun _ _ _ ↦ pow_nonneg hx0 _)
        obtain ⟨k', hk', rfl⟩ := Finset.mem_image.mp hl
        exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hk').2; omega)
    _ ≤ (1 - x)⁻¹ := by
        rw [geom_sum_eq hx1.ne, ← neg_div_neg_eq, neg_sub, neg_sub, div_eq_mul_inv]
        have hden : 0 < 1 - x := sub_pos.mpr hx1
        have hnum : 1 - x ^ r k ≤ 1 := sub_le_self 1 (pow_nonneg hx0 _)
        calc (1 - x ^ r k) * (1 - x)⁻¹ ≤ 1 * (1 - x)⁻¹ :=
              mul_le_mul_of_nonneg_right hnum (by positivity)
          _ = (1 - x)⁻¹ := one_mul _

private lemma sum_offDiag_gt_le {t m : ℕ} {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1)
    {r : Fin t → ℕ} (hr_inj : Function.Injective r) (hrm : ∀ j, r j ≤ m) (k : Fin t) :
    (∑ k' ∈ (Finset.univ.erase k).filter (fun k' ↦ r k < r k'), x ^ (r k' - r k)) ≤
      x * (1 - x)⁻¹ := by
  let s_gt := (Finset.univ.erase k).filter (fun k' ↦ r k < r k')
  have hrewrite : ∀ k' ∈ s_gt, x ^ (r k' - r k) = x * x ^ (r k' - r k - 1) := fun k' hk' ↦ by
    have hlt := (Finset.mem_filter.mp hk').2
    rw [← pow_succ', show (r k' - r k - 1) + 1 = r k' - r k by omega]
  rw [Finset.sum_congr rfl hrewrite, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hx0
  have hinj : Set.InjOn (fun k' : Fin t ↦ r k' - r k - 1) s_gt := fun a ha b hb heq ↦ by
    have ha_lt := (Finset.mem_filter.mp ha).2
    have hb_lt := (Finset.mem_filter.mp hb).2
    dsimp only at heq
    exact hr_inj (by omega)
  calc ∑ k' ∈ s_gt, x ^ (r k' - r k - 1)
      = ∑ l ∈ s_gt.image (fun k' ↦ r k' - r k - 1), x ^ l :=
        (Finset.sum_image hinj).symm
    _ ≤ ∑ l ∈ Finset.range (m + 1), x ^ l := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun l hl ↦ ?_)
          (fun _ _ _ ↦ pow_nonneg hx0 _)
        obtain ⟨k', hk', rfl⟩ := Finset.mem_image.mp hl
        have := hrm k'
        have := (Finset.mem_filter.mp hk').2
        exact Finset.mem_range.mpr (by omega)
    _ ≤ (1 - x)⁻¹ := by
        rw [geom_sum_eq hx1.ne, ← neg_div_neg_eq, neg_sub, neg_sub, div_eq_mul_inv]
        have hden : 0 < 1 - x := sub_pos.mpr hx1
        have hnum : 1 - x ^ (m + 1) ≤ 1 := sub_le_self 1 (pow_nonneg hx0 _)
        calc (1 - x ^ (m + 1)) * (1 - x)⁻¹ ≤ 1 * (1 - x)⁻¹ :=
              mul_le_mul_of_nonneg_right hnum (by positivity)
          _ = (1 - x)⁻¹ := one_mul _

/-- Block Gershgorin upper bound: `‖(cycleP A m r)ᵀ * cycleP A m r‖ ≤ 1 / (1 - ‖A‖) ^ 2`
for any `A` with `‖A‖ < 1` and injective `r`. -/
theorem l2_opNorm_transpose_cycleP_mul_cycleP_le {d t m : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : ‖A‖ < 1) {r : Fin t → ℕ} (hr_inj : Function.Injective r)
    (hrm : ∀ k, r k ≤ m) :
    ‖(cycleP A m r)ᵀ * cycleP A m r‖ ≤ 1 / (1 - ‖A‖) ^ 2 := by
  have h1mA : 0 < 1 - ‖A‖ := sub_pos.mpr hA
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have : (cycleP A m r)ᵀ * cycleP A m r = 0 := Subsingleton.elim _ _
    rw [this, norm_zero]
    positivity
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have : (cycleP A m r)ᵀ * cycleP A m r = 0 := Subsingleton.elim _ _
    rw [this, norm_zero]
    positivity
  have : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let P := cycleP A m r
  let M := Pᵀ * P
  have hM_herm : M.IsHermitian := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_conjTranspose_mul_self P
  have hdiag : ∀ k : Fin t, (Matrix.prodBlock M k k).IsHermitian := fun k ↦ by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      ← Matrix.prodBlock_transpose, hM_herm.isSymm.eq]
  obtain ⟨v, hv_norm, hv_eig, _⟩ :=
    Matrix.exists_unit_eigenvector_conjTranspose_mul_self P
  have hv_ne : v.ofLp ≠ 0 := fun h0 ↦ by
    have : v = 0 := WithLp.ofLp_injective 2 h0
    rw [this, norm_zero] at hv_norm
    norm_num at hv_norm
  have hv_mul : M *ᵥ v.ofLp = ‖M‖ • v.ofLp := by
    have hnorm_eq : ‖M‖ = ‖P‖ ^ 2 := by
      simpa only [M, Matrix.conjTranspose_eq_transpose_of_trivial, pow_two] using
        Matrix.l2_opNorm_conjTranspose_mul_self P
    rw [hnorm_eq]
    simpa only [M, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.toLpLin_apply,
      WithLp.ofLp_smul, RCLike.ofReal_real_eq_id, id_eq] using congrArg WithLp.ofLp hv_eig
  obtain ⟨k, j, hdist⟩ :=
    Matrix.exists_eigenvalue_block_dist_le_of_isHermitian hdiag hv_mul hv_ne
  have heig_le : |(hdiag k).eigenvalues j| ≤ (1 - ‖A‖ ^ 2)⁻¹ := by
    have h1 := norm_le_pi_norm (hdiag k).eigenvalues j
    rw [← (hdiag k).l2_opNorm_eq_norm_eigenvalues, Real.norm_eq_abs] at h1
    exact h1.trans (l2_opNorm_prodBlock_transpose_cycleP_mul_cycleP_diag hA r hrm k)
  have hoff_le : M.offDiagBlockRowSum k ≤
      2 * ‖A‖ / ((1 - ‖A‖) * (1 - ‖A‖ ^ 2)) := by
    rw [Matrix.offDiagBlockRowSum_def]
    have hpt : ∀ k' ∈ Finset.univ.erase k,
        ‖Matrix.prodBlock M k k'‖ ≤
          ‖A‖ ^ (max (r k) (r k') - min (r k) (r k')) * (1 - ‖A‖ ^ 2)⁻¹ := fun k' _ ↦
      l2_opNorm_prodBlock_transpose_cycleP_mul_cycleP_offDiag hA r k k'
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.sum_mul]
    have hsplit : (Finset.univ.erase k : Finset (Fin t)) =
        (Finset.univ.erase k).filter (fun k' ↦ r k' < r k) ∪
          (Finset.univ.erase k).filter (fun k' ↦ r k < r k') := by
      ext k'; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase, ne_eq]
      constructor
      · intro ⟨hne, hu⟩
        rcases lt_trichotomy (r k') (r k) with hlt | heq | hgt
        · exact Or.inl ⟨⟨hne, hu⟩, hlt⟩
        · exact absurd (hr_inj heq) hne
        · exact Or.inr ⟨⟨hne, hu⟩, hgt⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hdisj : Disjoint ((Finset.univ.erase k).filter (fun k' ↦ r k' < r k))
        ((Finset.univ.erase k).filter (fun k' ↦ r k < r k')) := by
      rw [Finset.disjoint_filter]
      intro _ _ h1 h2; omega
    have hsum1 : (∑ k' ∈ (Finset.univ.erase k).filter (fun k' ↦ r k' < r k),
          ‖A‖ ^ (max (r k) (r k') - min (r k) (r k'))) ≤ ‖A‖ * (1 - ‖A‖)⁻¹ := by
      have hcongr : ∀ k' ∈ (Finset.univ.erase k).filter (fun k' ↦ r k' < r k),
          ‖A‖ ^ (max (r k) (r k') - min (r k) (r k')) = ‖A‖ ^ (r k - r k') := fun k' hk' ↦ by
        have hlt := (Finset.mem_filter.mp hk').2
        rw [max_eq_left hlt.le, min_eq_right hlt.le]
      rw [Finset.sum_congr rfl hcongr]
      exact sum_offDiag_lt_le (norm_nonneg A) hA hr_inj k
    have hsum2 : (∑ k' ∈ (Finset.univ.erase k).filter (fun k' ↦ r k < r k'),
          ‖A‖ ^ (max (r k) (r k') - min (r k) (r k'))) ≤ ‖A‖ * (1 - ‖A‖)⁻¹ := by
      have hcongr : ∀ k' ∈ (Finset.univ.erase k).filter (fun k' ↦ r k < r k'),
          ‖A‖ ^ (max (r k) (r k') - min (r k) (r k')) = ‖A‖ ^ (r k' - r k) := fun k' hk' ↦ by
        have hlt := (Finset.mem_filter.mp hk').2
        rw [max_eq_right hlt.le, min_eq_left hlt.le]
      rw [Finset.sum_congr rfl hcongr]
      exact sum_offDiag_gt_le (norm_nonneg A) hA hr_inj hrm k
    have hsum_tot : (∑ k' ∈ Finset.univ.erase k,
          ‖A‖ ^ (max (r k) (r k') - min (r k) (r k'))) ≤
        2 * (‖A‖ * (1 - ‖A‖)⁻¹) := by
      rw [hsplit, Finset.sum_union hdisj, two_mul]
      exact add_le_add hsum1 hsum2
    have hsq_pos : 0 ≤ (1 - ‖A‖ ^ 2)⁻¹ := by
      have : 0 < 1 - ‖A‖ ^ 2 := sub_pos.mpr (by nlinarith [norm_nonneg A])
      positivity
    calc (∑ k' ∈ Finset.univ.erase k, ‖A‖ ^ (max (r k) (r k') - min (r k) (r k'))) *
          (1 - ‖A‖ ^ 2)⁻¹
        ≤ (2 * (‖A‖ * (1 - ‖A‖)⁻¹)) * (1 - ‖A‖ ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right hsum_tot hsq_pos
      _ = 2 * ‖A‖ / ((1 - ‖A‖) * (1 - ‖A‖ ^ 2)) := by
          rw [div_eq_mul_inv, mul_inv]; ring
  have hnorm_le : ‖M‖ ≤ |(hdiag k).eigenvalues j| + M.offDiagBlockRowSum k := by
    have hdist' : |‖M‖ - (hdiag k).eigenvalues j| ≤ M.offDiagBlockRowSum k := by
      simpa [Real.norm_eq_abs] using hdist
    have hle : ‖M‖ - (hdiag k).eigenvalues j ≤ |‖M‖ - (hdiag k).eigenvalues j| := le_abs_self _
    have hval : (hdiag k).eigenvalues j ≤ |(hdiag k).eigenvalues j| := le_abs_self _
    linarith
  have hcomb : (1 - ‖A‖ ^ 2)⁻¹ + 2 * ‖A‖ / ((1 - ‖A‖) * (1 - ‖A‖ ^ 2)) =
      1 / (1 - ‖A‖) ^ 2 := by
    have hne1 : 1 - ‖A‖ ≠ 0 := h1mA.ne'
    have hne2 : 1 - ‖A‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg A]
    field_simp
    ring
  calc ‖M‖ ≤ |(hdiag k).eigenvalues j| + M.offDiagBlockRowSum k := hnorm_le
    _ ≤ (1 - ‖A‖ ^ 2)⁻¹ + 2 * ‖A‖ / ((1 - ‖A‖) * (1 - ‖A‖ ^ 2)) := add_le_add heig_le hoff_le
    _ = 1 / (1 - ‖A‖) ^ 2 := hcomb

end GershgorinPtP

/-! ### 6. Main cycle determinant bound -/

section MainDetBound

/-- Pseudo-determinant lower bound for the cycle Gram matrix:
`(t : ℝ) ^ (2 * d) * (1 - ‖A‖) ^ (2 * d) ≤ (cycleMatrixL A m c).spectralPseudoDet`. -/
theorem pseudoDet_cycleMatrixL_ge {d t T m : ℕ} (ht : 2 ≤ t)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : ‖A‖ < 1)
    {c : Fin t → Fin T} (hc : Function.Injective c) (hm : ∀ k : Fin t, (c k).1 + 1 ≤ m) :
    (t : ℝ) ^ (2 * d) * (1 - ‖A‖) ^ (2 * d) ≤ (cycleMatrixL A m c).spectralPseudoDet := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp only [mul_zero, pow_zero, mul_one]
    have hL0 : cycleMatrixL A m c = 0 := Subsingleton.elim _ _
    rw [hL0, Matrix.spectralPseudoDet_zero]
  let r : Fin t → ℕ := fun k ↦ (c k).1 + 1
  let P := cycleP Aᵀ m r
  let Z := cycleLaplacian t ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)
  have hr_inj : Function.Injective r := fun _ _ h ↦ hc (Fin.ext (Nat.succ.inj h))
  have hr1 : ∀ k, 1 ≤ r k := fun k ↦ by dsimp [r]; omega
  have hZ_eq : Z = (cycleIncidence t ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) *
      (cycleIncidence t ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ))ᵀ := by
    dsimp [Z]
    rw [← Matrix.kroneckerMap_transpose, Matrix.transpose_one, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, ← cycleLaplacian_def]
  have hZ_psd : Z.PosSemidef := by
    rw [hZ_eq]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose
        (cycleIncidence t ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ))
  have hP_rank : P.rank = Fintype.card (Fin t × Fin d) := by
    rw [rank_cycleP Aᵀ hr1 hm hr_inj, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  obtain ⟨U, hU, _, hPU_pd, hpdet⟩ := pseudoDet_mul_mul_transpose_exists_basis hZ_psd hP_rank
  have hL_eq : cycleMatrixL A m c = P * Z * Pᵀ := cycleMatrixL_eq_cycleP_mul_kronecker A m c
  have hM_pd : (Pᵀ * P).PosDef := posDef_transpose_cycleP_mul_cycleP Aᵀ hr1 hm hr_inj
  have hsep := det_le_l2_opNorm_pow_mul_det_transpose_mul_mul hM_pd hU
  have hcard_diff : Fintype.card (Fin t × Fin d) - Fintype.card (Fin Z.rank) = d := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
      rank_cycleLaplacian_kronecker_one d (by omega)]
    cases t with
    | zero => omega
    | succ n => simp [Nat.add_mul]
  have hdet_one : 1 ≤ (Pᵀ * P).det := one_le_det_transpose_cycleP_mul_cycleP Aᵀ hr_inj hr1 hm
  have hAT_norm : ‖Aᵀ‖ < 1 := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.l2_opNorm_conjTranspose A).symm ▸ hA
  have hnorm_M : ‖Pᵀ * P‖ ≤ 1 / (1 - ‖A‖) ^ 2 := by
    have h := l2_opNorm_transpose_cycleP_mul_cycleP_le Aᵀ hAT_norm hr_inj hm
    have hT : ‖Aᵀ‖ = ‖A‖ := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.l2_opNorm_conjTranspose A
    rwa [hT] at h
  have h1mA_pos : 0 < 1 - ‖A‖ := sub_pos.mpr hA
  have hnorm_pow : ‖Pᵀ * P‖ ^ d ≤ 1 / (1 - ‖A‖) ^ (2 * d) := by
    calc ‖Pᵀ * P‖ ^ d ≤ (1 / (1 - ‖A‖) ^ 2) ^ d :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm_M d
      _ = 1 / (1 - ‖A‖) ^ (2 * d) := by rw [div_pow, one_pow, ← pow_mul]
  have hU_mul : Uᵀ * (Pᵀ * P) * U = (P * U)ᵀ * (P * U) := by
    rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
  rw [hcard_diff, hU_mul] at hsep
  have hPU_det_ge : (1 - ‖A‖) ^ (2 * d) ≤ ((P * U)ᵀ * (P * U)).det := by
    have h1 : 1 ≤ (1 / (1 - ‖A‖) ^ (2 * d)) * ((P * U)ᵀ * (P * U)).det :=
      hdet_one.trans (hsep.trans (mul_le_mul_of_nonneg_right hnorm_pow hPU_pd.det_pos.le))
    have hpow_pos : 0 < (1 - ‖A‖) ^ (2 * d) := pow_pos h1mA_pos (2 * d)
    have h2 : 1 ≤ ((P * U)ᵀ * (P * U)).det / (1 - ‖A‖) ^ (2 * d) := by
      simpa [div_eq_inv_mul] using h1
    simpa using (le_div_iff₀ hpow_pos).mp h2
  have hZ_pdet : Z.spectralPseudoDet = (t : ℝ) ^ (2 * d) :=
    pseudoDet_cycleLaplacian_kronecker_one d (by omega)
  rw [hL_eq, hpdet, hZ_pdet]
  exact mul_le_mul_of_nonneg_left hPU_det_ge (by positivity)

/-- Main determinant upper bound for `cycleMatrixL A m c`:
`(((1 - ‖A‖) ^ 3 / (4 * σ ^ 2)) • cycleMatrixL A m c + 1).det ^ (-(1 / 2 : ℝ)) ≤
  ((1 - ‖A‖) ^ 5 / (4 * σ ^ 2) + 1) ^ (-((t - 1 : ℕ) * d : ℝ) / 2)`. -/
theorem det_cycleMatrixL_bound {d t T m : ℕ} (ht : 2 ≤ t)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : ‖A‖ < 1) {σ : ℝ} (hσ : 0 < σ)
    {c : Fin t → Fin T} (hc : Function.Injective c) (hm : ∀ k : Fin t, (c k).1 + 1 ≤ m) :
    (((1 - ‖A‖) ^ 3 / (4 * σ ^ 2)) • cycleMatrixL A m c + 1).det ^ (-(1 / 2 : ℝ)) ≤
      ((1 - ‖A‖) ^ 5 / (4 * σ ^ 2) + 1) ^ (-((t - 1 : ℕ) * d : ℝ) / 2) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hM : (((1 - ‖A‖) ^ 3 / (4 * σ ^ 2)) • cycleMatrixL A m c + 1) = 1 :=
      Subsingleton.elim _ _
    simp [hM]
  let L := cycleMatrixL A m c
  let γ : ℝ := (1 - ‖A‖) ^ 3 / (4 * σ ^ 2)
  have h1mA_pos : 0 < 1 - ‖A‖ := sub_pos.mpr hA
  have h1mA_le : 1 - ‖A‖ ≤ 1 := sub_le_self 1 (norm_nonneg A)
  have hγ_nonneg : 0 ≤ γ := by dsimp [γ]; positivity
  have hL_psd : L.PosSemidef := posSemidef_cycleMatrixL A m c
  have hL_rank : L.rank = (t - 1) * d := rank_cycleMatrixL A (by omega) hc hm
  have hr_pos : 1 ≤ L.rank := by
    rw [hL_rank]
    exact Nat.mul_pos (Nat.sub_pos_of_lt ht) hd
  have hlog_bound := det_smul_add_one_rpow_neg_half_le hL_psd hr_pos hγ_nonneg
  rw [hL_rank] at hlog_bound
  have hpdet_ge : (t : ℝ) ^ (2 * d) * (1 - ‖A‖) ^ (2 * d) ≤ L.spectralPseudoDet :=
    pseudoDet_cycleMatrixL_ge ht hA hc hm
  have htm1_pos : (0 : ℝ) < ((t - 1 : ℕ) : ℝ) := by
    have : 1 ≤ t - 1 := by omega
    exact_mod_cast this
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hprod_base_nonneg : 0 ≤ (t : ℝ) ^ (2 * d) * (1 - ‖A‖) ^ (2 * d) := by positivity
  have hrpow_pdet : ((t : ℝ) ^ (2 * d) * (1 - ‖A‖) ^ (2 * d)) ^
        ((1 : ℝ) / (((t - 1 : ℕ) * d : ℕ) : ℝ)) ≤
      L.spectralPseudoDet ^ ((1 : ℝ) / (((t - 1 : ℕ) * d : ℕ) : ℝ)) :=
    Real.rpow_le_rpow hprod_base_nonneg hpdet_ge (by positivity)
  have hpow_simp : ((t : ℝ) ^ (2 * d) * (1 - ‖A‖) ^ (2 * d)) ^
        ((1 : ℝ) / (((t - 1 : ℕ) * d : ℕ) : ℝ)) =
      (t : ℝ) ^ ((2 : ℝ) / ((t - 1 : ℕ) : ℝ)) *
        (1 - ‖A‖) ^ ((2 : ℝ) / ((t - 1 : ℕ) : ℝ)) := by
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (t : ℝ) (2 * d),
      ← Real.rpow_natCast (1 - ‖A‖) (2 * d), ← Real.rpow_mul (by positivity),
      ← Real.rpow_mul h1mA_pos.le]
    push_cast
    have hexp : (2 * (d : ℝ)) * ((1 : ℝ) / (((t - 1 : ℕ) : ℝ) * d)) =
        (2 : ℝ) / ((t - 1 : ℕ) : ℝ) := by
      field_simp [hd_pos.ne', htm1_pos.ne']
    rw [hexp]
  have ht_ge_one : (1 : ℝ) ≤ (t : ℝ) ^ ((2 : ℝ) / ((t - 1 : ℕ) : ℝ)) :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ t)) (by positivity)
  have hA_exp_le : (1 - ‖A‖) ^ 2 ≤ (1 - ‖A‖) ^ ((2 : ℝ) / ((t - 1 : ℕ) : ℝ)) := by
    rw [← Real.rpow_two]
    refine Real.rpow_le_rpow_of_exponent_ge h1mA_pos h1mA_le ?_
    have h1 : (1 : ℝ) ≤ ((t - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ t - 1)
    exact div_le_self zero_le_two h1
  have hsq_le : (1 - ‖A‖) ^ 2 ≤ L.spectralPseudoDet ^ ((1 : ℝ) / (((t - 1 : ℕ) * d : ℕ) : ℝ)) := by
    calc (1 - ‖A‖) ^ 2 = 1 * (1 - ‖A‖) ^ 2 := (one_mul _).symm
      _ ≤ (t : ℝ) ^ ((2 : ℝ) / ((t - 1 : ℕ) : ℝ)) *
            (1 - ‖A‖) ^ ((2 : ℝ) / ((t - 1 : ℕ) : ℝ)) :=
          mul_le_mul ht_ge_one hA_exp_le (by positivity) (by positivity)
      _ = ((t : ℝ) ^ (2 * d) * (1 - ‖A‖) ^ (2 * d)) ^
            ((1 : ℝ) / (((t - 1 : ℕ) * d : ℕ) : ℝ)) := hpow_simp.symm
      _ ≤ L.spectralPseudoDet ^ ((1 : ℝ) / (((t - 1 : ℕ) * d : ℕ) : ℝ)) := hrpow_pdet
  have hbase_le : (1 - ‖A‖) ^ 5 / (4 * σ ^ 2) + 1 ≤
      γ * L.spectralPseudoDet ^ ((1 : ℝ) / (((t - 1 : ℕ) * d : ℕ) : ℝ)) + 1 := by
    have hmul : γ * (1 - ‖A‖) ^ 2 ≤
        γ * L.spectralPseudoDet ^ ((1 : ℝ) / (((t - 1 : ℕ) * d : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left hsq_le hγ_nonneg
    have h5 : γ * (1 - ‖A‖) ^ 2 = (1 - ‖A‖) ^ 5 / (4 * σ ^ 2) := by
      dsimp [γ]; ring
    linarith
  have hbase_pos : 0 < (1 - ‖A‖) ^ 5 / (4 * σ ^ 2) + 1 := by positivity
  have hexp_nonpos : -((t - 1 : ℕ) * d : ℝ) / 2 ≤ 0 := by
    have hnn : (0 : ℝ) ≤ ((t - 1 : ℕ) * d : ℝ) := by positivity
    linarith
  have hfinal_rpow : (γ * L.spectralPseudoDet ^ ((1 : ℝ) / (((t - 1 : ℕ) * d : ℕ) : ℝ)) + 1) ^
        (-((t - 1 : ℕ) * d : ℝ) / 2) ≤
      ((1 - ‖A‖) ^ 5 / (4 * σ ^ 2) + 1) ^ (-((t - 1 : ℕ) * d : ℝ) / 2) :=
    Real.rpow_le_rpow_of_nonpos hbase_pos hbase_le hexp_nonpos
  exact hlog_bound.trans (by simpa only [Nat.cast_mul] using hfinal_rpow)

end MainDetBound

end Papers.arxiv_2511_18553
