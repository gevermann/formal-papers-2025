module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentio Iverson, Gautam Kamath, Argyris
   Mouzakis, "Optimal Differentially Private Sampling of Unbounded Gaussians", arXiv:2503.01766
   (v1), https://arxiv.org/abs/2503.01766v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.TraceNorm.DaySo
public import PaperLib.Statistics.Multivariate.MahalanobisCalibration
public import PaperLib.Statistics.Whitening.Basic
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.OpNorm
public import TauCeti.Analysis.Matrix.SingularValues

import Mathlib.Analysis.MeanInequalities

/-!
# Linear-Algebraic Foundations for Differentially Private Gaussian Sampling

This module formalizes the linear-algebraic definitions, matrix factorizations, norm invariants,
positive-definite inequalities, and spectral perturbation bounds from `arXiv:2503.01766v1`
(*Optimal Differentially Private Sampling of Unbounded Gaussians* by Valentio Iverson,
Gautam Kamath, and Argyris Mouzakis) under standard Lean axioms.

## Main declarations

- **Section 2.1**: `loewnerLE`, `frobNormSq`, `frobNorm`, `opNorm`, `mahalanobisNormSq`,
  `matrixMahalanobisNormSq`, `matrixMahalanobisNorm`, `vecOuter`, `empiricalMean`, `empiricalCov`,
  `empiricalSecondMoment`, `empiricalCov_pairwise_eq`.
- **Appendix A**: `loewnerLE_iff_one_le_posDefInvSqrt_conj`,
  `loewnerLE_iff_posDefInvSqrt_conj_le_one`, `loewnerLE_iff_covSqrt_inv_conj_le_one`,
  `loewnerLE_iff_inv_le_inv`, `fact_sd_ord`, `loewnerLE_sandwich_iff_covSqrt_inv_conj`,
  `opNorm_unitary_mul`, `opNorm_mul_unitary`, `frobNorm_unitary_mul`, `frobNorm_mul_unitary`,
  `fact_rotational_invariance`, `exists_orthogonal_conj_diagonal_of_isSymm`,
  `eq_sum_eigenvalues_smul_vecOuter_of_isSymm`, `exists_svd_ge`, `exists_svd_le_via_transpose`,
  `det_le_trace_div_card_pow_of_posDef`, `traceNorm_inv_sub_one_le_of_posDef`,
  `traceNorm_inv_sub_one_le_of_le`.
- **Section 4.3.2**: `projMatrix`, `privPerturbMatrix`,
  `matrix_bounds_frob_counterexample`, `matrix_bounds`, `matrix_bounds_supp`,
  `priv_anal_multi1_suff_cond_log_ratio`.

## Source correspondence

- Section 2.1 (`prelim.tex`, lines 10–20):
  `loewnerLE`, `frobNormSq`, `frobNorm`, `opNorm`, `mahalanobisNormSq`, `matrixMahalanobisNorm`,
  `empiricalMean`, `empiricalCov`, `empiricalCov_pairwise_eq`.
- Appendix A (`lin_alg_facts.tex`):
  Fact A.1, Fact A.2,
  Fact A.3, Remark A.4,
  Fact A.5, Lemma A.6.
- Section 4.3.2 (`sampling_algo.tex`, lines 557–765):
  Lemma 4.15, Lemma 4.16,
  Corollary 4.17.

## Formalization Notes

- In Lemma 4.16 (`\label{lem:matrix_bounds}`, `sampling_algo.tex`,
  lines 619–620 and 674–709, `arXiv:2503.01766v1`), maximizing the convex sum of squares
  $\sum_{i=1}^d (\lambda_i - 1 - \varepsilon / (4 n_2))^2$ over the simplex $\lambda_i \ge 1$,
  $\sum_{i=1}^d (\lambda_i - 1) \le \frac{3}{2}\gamma$ is evaluated at the symmetric point
  $\lambda_i - 1 = \frac{3 \gamma}{2 d}$ rather than at a vertex $(\lambda_1 - 1, 0, \dots, 0)$, and
  the $\ell_2$-operator-norm bound omits the $\varepsilon$ divisor in $\frac{128 e^2 \lambda_0}{3
  \varepsilon} - 1$ (violated whenever $0 < \varepsilon < 3/4$). See
  `matrix_bounds_frob_counterexample`, `matrix_bounds`, and `matrix_bounds_supp`.
-/

public section
noncomputable section
open Matrix ProbabilityTheory TauCeti WithLp
open scoped BigOperators MatrixOrder RealInnerProductSpace
namespace Papers.arxiv_2503_01766

/-! ### 1. Section 2.1: Loewner Order, Matrix Norms, Mahalanobis Norm, and Empirical Moments -/

section Preliminaries
variable {ι κ : Type*}
/-- The **Loewner positive-semidefinite order** `A ≼ B` on square real matrices. -/
@[expose] def loewnerLE (A B : Matrix ι ι ℝ) : Prop := (B - A).PosSemidef
theorem loewnerLE_def (A B : Matrix ι ι ℝ) : loewnerLE A B ↔ (B - A).PosSemidef := Iff.rfl
@[simp, grind =]
theorem loewnerLE_iff {A B : Matrix ι ι ℝ} : loewnerLE A B ↔ (B - A).PosSemidef := Iff.rfl
/-- `loewnerLE A B` agrees with `A ≤ B` in the `MatrixOrder` partial order. -/
theorem loewnerLE_iff_le {A B : Matrix ι ι ℝ} : loewnerLE A B ↔ A ≤ B := Iff.rfl
/-- Reflexivity of the Loewner order `A ≼ A`. -/
theorem loewnerLE_refl (A : Matrix ι ι ℝ) : loewnerLE A A := by
  simpa [loewnerLE] using PosSemidef.zero
/-- Transitivity of the Loewner order `A ≼ B → B ≼ C → A ≼ C`. -/
theorem loewnerLE_trans {A B C : Matrix ι ι ℝ} (hAB : loewnerLE A B) (hBC : loewnerLE B C) :
    loewnerLE A C := by rw [loewnerLE_iff_le] at hAB hBC ⊢; exact le_trans hAB hBC
/-- Antisymmetry of the Loewner order `A ≼ B → B ≼ A → A = B`. -/
theorem loewnerLE_antisymm {A B : Matrix ι ι ℝ} (hAB : loewnerLE A B) (hBA : loewnerLE B A) :
    A = B := by rw [loewnerLE_iff_le] at hAB hBA; exact le_antisymm hAB hBA
/-- Quadratic-form characterization of the Loewner order on finite symmetric matrices. -/
theorem loewnerLE_iff_dotProduct_mulVec_nonneg [Fintype ι] {A B : Matrix ι ι ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) :
    loewnerLE A B ↔ ∀ x : ι → ℝ, 0 ≤ x ⬝ᵥ ((B - A) *ᵥ x) := by
  rw [loewnerLE_def, posSemidef_iff_dotProduct_mulVec]
  simpa [star_trivial] using and_iff_right (isHermitian_iff_isSymm.mpr (hB.sub hA))
/-- Congruence invariance of the Loewner order: `A ≼ B → Cᵀ * A * C ≼ Cᵀ * B * C`. -/
theorem loewnerLE_conjTranspose_mul_mul [Fintype ι] {A B : Matrix ι ι ℝ}
    (hAB : loewnerLE A B) (C : Matrix ι κ ℝ) : loewnerLE (Cᵀ * A * C) (Cᵀ * B * C) := by
  rw [loewnerLE_def] at hAB ⊢
  have hsub : Cᵀ * B * C - Cᵀ * A * C = Cᴴ * (B - A) * C := by simp [Matrix.mul_sub, Matrix.sub_mul]
  rw [hsub]; exact hAB.conjTranspose_mul_mul_same C
/-- The **squared Frobenius norm** `‖A‖_F^2 = tr(Aᵀ A)` of a rectangular real matrix `A`. -/
def frobNormSq [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) : ℝ := (Aᵀ * A).trace
theorem frobNormSq_def [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) :
    frobNormSq A = (Aᵀ * A).trace := by unfold frobNormSq; rfl
/-- The **Frobenius norm** `‖A‖_F = √(tr(Aᵀ A))` of a rectangular real matrix `A`. -/
@[expose] def frobNorm [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) : ℝ := Real.sqrt (frobNormSq A)
theorem frobNorm_def [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) :
    frobNorm A = Real.sqrt (frobNormSq A) := by unfold frobNorm; rfl
/-- The squared Frobenius norm equals the sum of the squares of all matrix entries. -/
theorem frobNormSq_eq_sum_sq [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) :
    frobNormSq A = ∑ i : ι, ∑ j : κ, A i j ^ 2 := by
  rw [frobNormSq_def, Matrix.trace, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by simp [sq]
/-- Nonnegativity of the squared Frobenius norm `frobNormSq A`. -/
theorem frobNormSq_nonneg [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) : 0 ≤ frobNormSq A := by
  rw [frobNormSq_eq_sum_sq]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg (A i j)
/-- Nonnegativity of the Frobenius norm `frobNorm A`. -/
theorem frobNorm_nonneg [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) : 0 ≤ frobNorm A :=
  Real.sqrt_nonneg _
@[simp, grind =]
theorem sq_frobNorm [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) :
    frobNorm A ^ 2 = frobNormSq A := Real.sq_sqrt (frobNormSq_nonneg A)
@[simp, grind =]
theorem frobNormSq_zero [Fintype ι] [Fintype κ] : frobNormSq (0 : Matrix ι κ ℝ) = 0 := by
  simp [frobNormSq]
@[simp, grind =]
theorem frobNorm_zero [Fintype ι] [Fintype κ] : frobNorm (0 : Matrix ι κ ℝ) = 0 := by
  simp [frobNorm]
@[simp, grind =]
theorem frobNormSq_transpose [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) :
    frobNormSq Aᵀ = frobNormSq A := by
  rw [frobNormSq_def, frobNormSq_def, transpose_transpose, Matrix.trace_mul_comm]
@[simp, grind =]
theorem frobNorm_transpose [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) :
    frobNorm Aᵀ = frobNorm A := by simp [frobNorm]
/-- For a symmetric matrix `A`, `frobNormSq A = (A * A).trace`. -/
theorem frobNormSq_eq_trace_mul_self_of_isSymm [Fintype ι] {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    frobNormSq A = (A * A).trace := by rw [frobNormSq_def, hA.eq]
/-- For a Hermitian (symmetric) real matrix `A`, `frobNormSq A` equals the sum of its squared
eigenvalues. -/
theorem frobNormSq_eq_sum_sq_eigenvalues [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) : frobNormSq A = ∑ i : ι, (hA.eigenvalues i) ^ 2 := by
  rw [frobNormSq_eq_trace_mul_self_of_isSymm (isHermitian_iff_isSymm.mp hA)]
  conv_lhs => rw [hA.spectral_theorem, Unitary.conjStarAlgAut_apply]
  let U : Matrix ι ι ℝ := hA.eigenvectorUnitary
  let D : Matrix ι ι ℝ := diagonal (RCLike.ofReal ∘ hA.eigenvalues)
  have hmul : U * D * star U * (U * D * star U) = U * (D * D) * star U := by
    calc U * D * star U * (U * D * star U)
      _ = U * D * (star U * U) * D * star U := by simp only [Matrix.mul_assoc]
      _ = U * (D * D) * star U := by
        rw [Unitary.coe_star_mul_self, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [hmul, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul]
  dsimp [D]; rw [diagonal_mul_diagonal, trace_diagonal]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [sq]
/-- For a positive-semidefinite matrix `D`, `tr(D²) = frobNormSq D ≤ (tr D)²`. -/
theorem frobNormSq_le_trace_sq_of_posSemidef [Fintype ι] {D : Matrix ι ι ℝ}
    (hD : D.PosSemidef) : frobNormSq D ≤ D.trace ^ 2 := by
  classical
  rw [frobNormSq_eq_sum_sq_eigenvalues hD.isHermitian, hD.isHermitian.trace_eq_sum_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  have hnn : ∀ i : ι, 0 ≤ hD.isHermitian.eigenvalues i := hD.eigenvalues_nonneg
  calc ∑ i : ι, (hD.isHermitian.eigenvalues i) ^ 2
    _ ≤ ∑ i : ι, hD.isHermitian.eigenvalues i * (∑ j : ι, hD.isHermitian.eigenvalues j) :=
      Finset.sum_le_sum fun i _ ↦ by
        rw [sq]
        exact mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun j _ ↦ hnn j) (Finset.mem_univ i)) (hnn i)
    _ = (∑ i : ι, hD.isHermitian.eigenvalues i) ^ 2 := by rw [← Finset.sum_mul, sq]
/-- `frobNormSq A` equals the squared `TauCeti` Frobenius unitarily invariant seminorm. -/
theorem frobNormSq_eq_sq_frobenius [Fintype ι] [Fintype κ] [DecidableEq κ] (A : Matrix ι κ ℝ) :
    frobNormSq A = (TauCeti.UnitarilyInvariantSeminorm.frobenius ℝ
        (EuclideanSpace ℝ κ) (EuclideanSpace ℝ ι) A.toEuclideanLin) ^ 2 := by
  let b := EuclideanSpace.basisFun κ ℝ
  rw [TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply b, frobNormSq_eq_sum_sq,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have happly : (A.toEuclideanLin (b j)).ofLp i = A i j := by
    simp [b, EuclideanSpace.basisFun_apply, toLpLin_apply]
  rw [happly, Real.norm_eq_abs, sq_abs]
/-- `frobNormSq A` equals the sum of the squared singular values of `A`. -/
theorem frobNormSq_eq_sum_sq_singularValues [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℝ) :
    frobNormSq A = ∑ i : Fin (Fintype.card κ), (A.toEuclideanLin.singularValues i) ^ 2 := by
  rw [frobNormSq_eq_sq_frobenius, LinearMap.sq_frobenius_apply_eq_sum_sq_singularValues]
  exact Equiv.sum_comp (finCongr (finrank_euclideanSpace (𝕜 := ℝ) (ι := κ)))
    fun i ↦ (A.toEuclideanLin.singularValues i) ^ 2
/-- The **spectral norm** (or **operator norm**) `‖A‖₂` of a rectangular real matrix `A`. -/
@[expose] def opNorm [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) : ℝ := let := Classical.decEq κ
  ‖LinearMap.toContinuousLinearMap A.toEuclideanLin‖
theorem opNorm_def [Fintype ι] [Fintype κ] [DecidableEq κ] (A : Matrix ι κ ℝ) :
    opNorm A = ‖LinearMap.toContinuousLinearMap A.toEuclideanLin‖ := by unfold opNorm; congr 1
/-- `opNorm A` equals the `TauCeti` unitarily invariant operator norm of `A.toEuclideanLin`. -/
theorem opNorm_eq_unitarilyInvariant_opNorm [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℝ) :
    opNorm A = TauCeti.UnitarilyInvariantSeminorm.opNorm ℝ
      (EuclideanSpace ℝ κ) (EuclideanSpace ℝ ι) A.toEuclideanLin := by
  rw [opNorm_def, TauCeti.UnitarilyInvariantSeminorm.opNorm_apply]
/-- Nonnegativity of the spectral norm `opNorm A`. -/
theorem opNorm_nonneg [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) : 0 ≤ opNorm A := by
  classical rw [opNorm_def]; exact norm_nonneg _
/-- Operator-norm bound `‖A x‖ ≤ ‖A‖₂ ‖x‖` for `A.toEuclideanLin`. -/
theorem norm_toEuclideanLin_le_opNorm_mul_norm [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℝ) (x : EuclideanSpace ℝ κ) : ‖A.toEuclideanLin x‖ ≤ opNorm A * ‖x‖ := by
  rw [opNorm_def]
  exact ContinuousLinearMap.le_opNorm (LinearMap.toContinuousLinearMap A.toEuclideanLin) x
/-- Characterization of `opNorm A ≤ c` via `∀ x, ‖A x‖ ≤ c * ‖x‖` for `0 ≤ c`. -/
theorem opNorm_le_iff [Fintype ι] [Fintype κ] [DecidableEq κ] (A : Matrix ι κ ℝ) {c : ℝ}
    (hc : 0 ≤ c) : opNorm A ≤ c ↔ ∀ x : EuclideanSpace ℝ κ, ‖A.toEuclideanLin x‖ ≤ c * ‖x‖ := by
  rw [opNorm_def]
  exact ⟨fun h x ↦ (ContinuousLinearMap.le_opNorm _ x).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg x)), fun h ↦ ContinuousLinearMap.opNorm_le_bound
      (LinearMap.toContinuousLinearMap A.toEuclideanLin) hc h⟩
/-- The spectral norm `opNorm A` equals the largest singular value
`A.toEuclideanLin.singularValues 0`. -/
theorem opNorm_eq_singularValues_zero [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℝ) : opNorm A = A.toEuclideanLin.singularValues 0 := by
  refine le_antisymm ?_ ?_
  · rw [opNorm_le_iff A (A.toEuclideanLin.singularValues_nonneg 0)]
    intro x
    refine A.toEuclideanLin.norm_apply_le_singularValues_mul_norm (n := 0) ?_
    simp [OrthonormalBasis.mem_spanIndices_iff]
  · by_cases h0 : Module.finrank ℝ (EuclideanSpace ℝ κ) = 0
    · rw [A.toEuclideanLin.singularValues_of_finrank_le (by omega)]; exact opNorm_nonneg A
    · have hpos : 0 < Module.finrank ℝ (EuclideanSpace ℝ κ) := Nat.pos_of_ne_zero h0
      let v0 := A.toEuclideanLin.rightSingularBasis ⟨0, hpos⟩
      have hle := norm_toEuclideanLin_le_opNorm_mul_norm A v0
      rwa [A.toEuclideanLin.norm_apply_rightSingularBasis ⟨0, hpos⟩,
        A.toEuclideanLin.rightSingularBasis.norm_eq_one ⟨0, hpos⟩, mul_one] at hle
/-- The spectral norm of any square matrix is bounded by its trace norm. -/
theorem opNorm_le_traceNorm [Fintype ι] (A : Matrix ι ι ℝ) : opNorm A ≤ A.traceNorm := by
  classical
  rw [opNorm_eq_singularValues_zero, traceNorm_eq_sum_singularValues]
  by_cases h0 : Fintype.card ι = 0
  · have hfin : Module.finrank ℝ (EuclideanSpace ℝ ι) = 0 := by rw [finrank_euclideanSpace, h0]
    rw [A.toEuclideanLin.singularValues_of_finrank_le (by omega)]
    exact Finset.sum_nonneg fun i _ ↦ A.toEuclideanLin.singularValues_nonneg i
  · have hpos : 0 < Fintype.card ι := Nat.pos_of_ne_zero h0
    simpa using Finset.single_le_sum
      (f := fun i : Fin (Fintype.card ι) ↦ A.toEuclideanLin.singularValues i)
      (fun i _ ↦ A.toEuclideanLin.singularValues_nonneg i)
      (Finset.mem_univ (⟨0, hpos⟩ : Fin (Fintype.card ι)))
/-- For any square matrix `A` and vector `x`, `|x.ofLp ⬝ᵥ (A *ᵥ x.ofLp)| ≤ opNorm A * ‖x‖ ^ 2`. -/
theorem abs_dotProduct_mulVec_le_opNorm_mul_norm_sq [Fintype ι]
    (A : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    |x.ofLp ⬝ᵥ (A *ᵥ x.ofLp)| ≤ opNorm A * ‖x‖ ^ 2 := by
  classical
  have hinner : x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) = ⟪x, A.toEuclideanLin x⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, toLpLin_apply, dotProduct_comm]
  rw [hinner]
  calc |⟪x, A.toEuclideanLin x⟫|
    _ ≤ ‖x‖ * ‖A.toEuclideanLin x‖ := abs_real_inner_le_norm x (A.toEuclideanLin x)
    _ ≤ ‖x‖ * (opNorm A * ‖x‖) :=
      mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le_opNorm_mul_norm A x) (norm_nonneg x)
    _ = opNorm A * ‖x‖ ^ 2 := by ring
/-- Rayleigh-quotient upper bound on the spectral norm of a symmetric matrix. -/
theorem opNorm_le_of_abs_dotProduct_mulVec_le [Fintype ι]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) {c : ℝ} (hc : 0 ≤ c)
    (hquad : ∀ x : EuclideanSpace ℝ ι, |x.ofLp ⬝ᵥ (A *ᵥ x.ofLp)| ≤ c * ‖x‖ ^ 2) :
    opNorm A ≤ c := by
  classical
  have hH : A.IsHermitian := isHermitian_iff_isSymm.mpr hA; let b := hH.eigenvectorBasis
  have hb_eig (i : ι) : A.toEuclideanLin (b i) = (hH.eigenvalues i) • b i := by
    ext j; simpa [toLpLin_apply] using congrFun (hH.mulVec_eigenvectorBasis i) j
  have heig_le (i : ι) : |hH.eigenvalues i| ≤ c := by
    have hq := hquad (b i)
    have hinner : (b i).ofLp ⬝ᵥ (A *ᵥ (b i).ofLp) = hH.eigenvalues i := by
      have h1 : (b i).ofLp ⬝ᵥ (A *ᵥ (b i).ofLp) = ⟪b i, A.toEuclideanLin (b i)⟫ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, toLpLin_apply, dotProduct_comm]
      rw [h1, hb_eig i, inner_smul_right, real_inner_self_eq_norm_sq, b.norm_eq_one i]; ring
    rwa [hinner, b.norm_eq_one i, one_pow, mul_one] at hq
  rw [opNorm_le_iff A hc]; intro x
  have hsq : ‖A.toEuclideanLin x‖ ^ 2 ≤ (c * ‖x‖) ^ 2 := by
    have hparseval_Ax : ‖A.toEuclideanLin x‖ ^ 2 =
        ∑ i : ι, (hH.eigenvalues i) ^ 2 * ‖b.repr x i‖ ^ 2 := by
      rw [← b.sum_sq_norm_inner_right (A.toEuclideanLin x)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hadj : LinearMap.adjoint A.toEuclideanLin = A.toEuclideanLin := by
        rw [← toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_eq_transpose_of_trivial, hA.eq]
      rw [← LinearMap.adjoint_inner_left, hadj, hb_eig i, inner_smul_left, b.repr_apply_apply]
      simp [mul_pow]
    rw [hparseval_Ax, mul_pow, ← b.sum_sq_norm_inner_right x, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [b.repr_apply_apply]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [← sq_abs (hH.eigenvalues i)]; exact pow_le_pow_left₀ (abs_nonneg _) (heig_le i) 2
  exact le_of_sq_le_sq hsq (mul_nonneg hc (norm_nonneg x))
/-- The **vector Mahalanobis norm squared** `‖x‖_S^2 = ‖S^{-1/2} x‖_2^2`. -/
@[expose] def mahalanobisNormSq [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) : ℝ := ‖S.posDefInvSqrt.toEuclideanLin x‖ ^ 2
theorem mahalanobisNormSq_def [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) :
    mahalanobisNormSq S x = ‖S.posDefInvSqrt.toEuclideanLin x‖ ^ 2 := by
  unfold mahalanobisNormSq; rfl
/-- Nonnegativity of `mahalanobisNormSq S x`. -/
theorem mahalanobisNormSq_nonneg [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) : 0 ≤ mahalanobisNormSq S x := sq_nonneg _
/-- For positive-definite `S`, `mahalanobisNormSq S x = x.ofLp ⬝ᵥ (S⁻¹ *ᵥ x.ofLp)`. -/
theorem mahalanobisNormSq_eq_dotProduct_inv_mulVec [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (x : EuclideanSpace ℝ ι) :
    mahalanobisNormSq S x = x.ofLp ⬝ᵥ (S⁻¹ *ᵥ x.ofLp) := by
  rw [mahalanobisNormSq_def, ← real_inner_self_eq_norm_sq,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  change (S.posDefInvSqrt *ᵥ x.ofLp) ⬝ᵥ (S.posDefInvSqrt *ᵥ x.ofLp) = x.ofLp ⬝ᵥ (S⁻¹ *ᵥ x.ofLp)
  rw [dotProduct_mulVec, ← mulVec_transpose, hS.isSymm_posDefInvSqrt.eq,
    mulVec_mulVec, hS.posDefInvSqrt_mul_self, dotProduct_comm]
/-- For positive-definite `S`, `mahalanobisNormSq S x = ProbabilityTheory.mahalanobisSq 0 S x`. -/
theorem mahalanobisNormSq_eq_mahalanobisSq [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (x : EuclideanSpace ℝ ι) :
    mahalanobisNormSq S x = ProbabilityTheory.mahalanobisSq 0 S x := by
  rw [mahalanobisNormSq_eq_dotProduct_inv_mulVec hS, ProbabilityTheory.mahalanobisSq_def,
    sub_zero, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, toLpLin_apply, dotProduct_comm]
/-- For positive-definite `S`, `mahalanobisNormSq S (x - μ) = mahalanobisSq μ S x`. -/
theorem mahalanobisNormSq_sub_eq_mahalanobisSq [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (μ x : EuclideanSpace ℝ ι) :
    mahalanobisNormSq S (x - μ) = ProbabilityTheory.mahalanobisSq μ S x := by
  rw [mahalanobisNormSq_eq_mahalanobisSq hS, ProbabilityTheory.mahalanobisSq_def,
    ProbabilityTheory.mahalanobisSq_def, sub_zero]
/-- The **squared matrix Mahalanobis norm** `‖M‖_S^2 = ‖S^{-1/2} M S^{-1/2}‖_F^2`. -/
def matrixMahalanobisNormSq [Fintype ι] [DecidableEq ι] (S M : Matrix ι ι ℝ) : ℝ :=
  frobNormSq (S.posDefInvSqrt * M * S.posDefInvSqrt)
theorem matrixMahalanobisNormSq_def [Fintype ι] [DecidableEq ι] (S M : Matrix ι ι ℝ) :
    matrixMahalanobisNormSq S M = frobNormSq (S.posDefInvSqrt * M * S.posDefInvSqrt) := by
  unfold matrixMahalanobisNormSq; rfl
/-- The **matrix Mahalanobis norm** `‖M‖_S = ‖S^{-1/2} M S^{-1/2}‖_F`. -/
def matrixMahalanobisNorm [Fintype ι] [DecidableEq ι] (S M : Matrix ι ι ℝ) : ℝ :=
  frobNorm (S.posDefInvSqrt * M * S.posDefInvSqrt)
theorem matrixMahalanobisNorm_def [Fintype ι] [DecidableEq ι] (S M : Matrix ι ι ℝ) :
    matrixMahalanobisNorm S M = frobNorm (S.posDefInvSqrt * M * S.posDefInvSqrt) := by
  unfold matrixMahalanobisNorm; rfl
/-- Rank-one outer product `u ⊗ v = u vᵀ` of two Euclidean vectors `u` and `v`. -/
def vecOuter (u : EuclideanSpace ℝ ι) (v : EuclideanSpace ℝ κ) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ u.ofLp i * v.ofLp j
theorem vecOuter_def (u : EuclideanSpace ℝ ι) (v : EuclideanSpace ℝ κ) :
    vecOuter u v = Matrix.of fun i j ↦ u.ofLp i * v.ofLp j := by unfold vecOuter; rfl
@[simp, grind =]
theorem vecOuter_apply (u : EuclideanSpace ℝ ι) (v : EuclideanSpace ℝ κ) (i : ι) (j : κ) :
    vecOuter u v i j = u.ofLp i * v.ofLp j := by unfold vecOuter; rfl
/-- Outer product `vecOuter u v` agrees with `Matrix.vecMulVec u.ofLp v.ofLp`. -/
theorem vecOuter_eq_vecMulVec (u : EuclideanSpace ℝ ι) (v : EuclideanSpace ℝ κ) :
    vecOuter u v = vecMulVec u.ofLp v.ofLp := by unfold vecOuter; rfl
/-- Every self outer product `vecOuter u u` is positive semidefinite. -/
theorem vecOuter_self_posSemidef (u : EuclideanSpace ℝ ι) :
    (vecOuter u u).PosSemidef := by
  simpa [vecOuter_eq_vecMulVec] using posSemidef_vecMulVec_self_star u.ofLp
/-- The **empirical mean** `(1 / n) ∑ᵢ Xᵢ` of a dataset `X : Fin n → EuclideanSpace ℝ (Fin d)`. -/
@[expose] def empiricalMean {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := ((n : ℝ)⁻¹) • ∑ i : Fin n, X i
theorem empiricalMean_def {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    empiricalMean X = ((n : ℝ)⁻¹) • ∑ i : Fin n, X i := rfl
@[simp, grind =]
theorem empiricalMean_apply {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (a : Fin d) :
    (empiricalMean X).ofLp a = ((n : ℝ)⁻¹) * ∑ i : Fin n, (X i).ofLp a := by simp [empiricalMean]
/-- The **sample (empirical) covariance** `(1 / (n - 1)) ∑ᵢ (Xᵢ - μ̄)(Xᵢ - μ̄)ᵀ`. -/
def empiricalCov {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  (((n : ℝ) - 1)⁻¹) • ∑ i : Fin n, vecOuter (X i - empiricalMean X) (X i - empiricalMean X)
theorem empiricalCov_def {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    empiricalCov X = (((n : ℝ) - 1)⁻¹) •
        ∑ i : Fin n, vecOuter (X i - empiricalMean X) (X i - empiricalMean X) := by
  unfold empiricalCov; rfl
/-- The **uncentered empirical second-moment covariance** `(1 / n) ∑ᵢ Yᵢ Yᵢᵀ`. -/
@[expose] def empiricalSecondMoment {n d : ℕ} (Y : Fin n → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ := ((n : ℝ)⁻¹) • ∑ i : Fin n, vecOuter (Y i) (Y i)
theorem empiricalSecondMoment_def {n d : ℕ} (Y : Fin n → EuclideanSpace ℝ (Fin d)) :
    empiricalSecondMoment Y = ((n : ℝ)⁻¹) • ∑ i : Fin n, vecOuter (Y i) (Y i) := rfl
/-- The uncentered empirical second-moment matrix is positive semidefinite. -/
theorem empiricalSecondMoment_posSemidef {n d : ℕ} (Y : Fin n → EuclideanSpace ℝ (Fin d)) :
    (empiricalSecondMoment Y).PosSemidef := by
  rw [empiricalSecondMoment_def]
  exact (posSemidef_sum Finset.univ fun i _ ↦ vecOuter_self_posSemidef (Y i)).smul (by positivity)
/-- For `1 ≤ n`, the empirical covariance matrix `empiricalCov X` is positive semidefinite. -/
theorem empiricalCov_posSemidef {n d : ℕ} (hn : 1 ≤ n) (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    (empiricalCov X).PosSemidef := by
  rw [empiricalCov_def]
  have hn' : 0 ≤ ((n : ℝ) - 1)⁻¹ := by
    have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn; positivity
  exact (posSemidef_sum Finset.univ fun i _ ↦
    vecOuter_self_posSemidef (X i - empiricalMean X)).smul hn'
/-- Unnormalized pairwise-difference identity for centered empirical outer products:
for `0 < n`, `∑ᵢ (Xᵢ - μ̄) ⊗ (Xᵢ - μ̄) = (1 / (2 n)) • ∑ᵢ ∑ⱼ (Xᵢ - Xⱼ) ⊗ (Xᵢ - Xⱼ)`. -/
theorem empiricalCov_pairwise_sum_eq {n d : ℕ} (hn : 0 < n)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin n, vecOuter (X i - empiricalMean X) (X i - empiricalMean X) = (1 / (2 * (n : ℝ))) •
        ∑ i : Fin n, ∑ j : Fin n, vecOuter (X i - X j) (X i - X j) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'; ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, vecOuter_apply,
    PiLp.sub_apply, empiricalMean_apply]
  set Sx : ℝ := ∑ i : Fin n, (X i).ofLp a; set Sy : ℝ := ∑ i : Fin n, (X i).ofLp b
  set Sxy : ℝ := ∑ i : Fin n, (X i).ofLp a * (X i).ofLp b
  have hLHS : ∑ i : Fin n, ((X i).ofLp a - (n : ℝ)⁻¹ * Sx) * ((X i).ofLp b - (n : ℝ)⁻¹ * Sy) =
      Sxy - (n : ℝ)⁻¹ * Sx * Sy := by
    have hterm (i : Fin n) :
        ((X i).ofLp a - (n : ℝ)⁻¹ * Sx) * ((X i).ofLp b - (n : ℝ)⁻¹ * Sy) =
          (X i).ofLp a * (X i).ofLp b - (X i).ofLp a * ((n : ℝ)⁻¹ * Sy) -
            ((n : ℝ)⁻¹ * Sx) * (X i).ofLp b + ((n : ℝ)⁻¹ * Sx) * ((n : ℝ)⁻¹ * Sy) := by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    simp only [Sx, Sy, Sxy]; field_simp [hn0]; ring
  have hRHS : ∑ i : Fin n, ∑ j : Fin n,
        ((X i).ofLp a - (X j).ofLp a) * ((X i).ofLp b - (X j).ofLp b) =
      2 * (n : ℝ) * Sxy - 2 * Sx * Sy := by
    have hinner (i : Fin n) :
        ∑ j : Fin n, ((X i).ofLp a - (X j).ofLp a) * ((X i).ofLp b - (X j).ofLp b) =
          (n : ℝ) * ((X i).ofLp a * (X i).ofLp b) - (X i).ofLp a * Sy -
            (X i).ofLp b * Sx + Sxy := by
      have hterm (j : Fin n) :
          ((X i).ofLp a - (X j).ofLp a) * ((X i).ofLp b - (X j).ofLp b) =
            (X i).ofLp a * (X i).ofLp b - (X i).ofLp a * (X j).ofLp b -
              (X i).ofLp b * (X j).ofLp a + (X j).ofLp a * (X j).ofLp b := by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      simp [Sx, Sy, Sxy]
    simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    simp only [Sx, Sy, Sxy]; ring
  rw [hLHS, hRHS]; field_simp [hn0]
/-- Pairwise-difference decomposition of the sample covariance matrix: for `1 < n`,
`((n : ℝ) - 1) • empiricalCov X = (1 / (2 * n)) • ∑ᵢ ∑ⱼ (Xᵢ - Xⱼ) ⊗ (Xᵢ - Xⱼ)`. -/
theorem empiricalCov_pairwise_eq {n d : ℕ} (hn : 1 < n) (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    ((n : ℝ) - 1) • empiricalCov X = (1 / (2 * (n : ℝ))) •
        ∑ i : Fin n, ∑ j : Fin n, vecOuter (X i - X j) (X i - X j) := by
  have hn1 : (n : ℝ) - 1 ≠ 0 := by have : (1 : ℝ) < (n : ℝ) := Nat.one_lt_cast.mpr hn; linarith
  rw [empiricalCov_def, smul_smul, mul_inv_cancel₀ hn1, one_smul]
  exact empiricalCov_pairwise_sum_eq (Nat.zero_lt_of_lt hn) X

end Preliminaries

/-! ### 2. Appendix A: Semidefinite Ordering, Rotational Invariance, SVD, AM-GM, and Inverses -/

section AppendixA
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
/-- Helper identity: for positive-definite `A`, `A.posDefInvSqrt * A * A.posDefInvSqrt = 1`. -/
theorem posDefInvSqrt_mul_self_mul_posDefInvSqrt [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) : A.posDefInvSqrt * A * A.posDefInvSqrt = 1 := by
  calc A.posDefInvSqrt * A * A.posDefInvSqrt
    _ = A.posDefInvSqrt * (A.covSqrt * A.covSqrt) * A.posDefInvSqrt := by
      rw [hA.posSemidef.covSqrt_mul_self]
    _ = (A.posDefInvSqrt * A.covSqrt) * (A.covSqrt * A.posDefInvSqrt) := by
      simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hA.posDefInvSqrt_mul_covSqrt, hA.covSqrt_mul_posDefInvSqrt, mul_one]
/-- Helper identity: for positive-definite `A`, `A.covSqrt * A⁻¹ * A.covSqrt = 1`. -/
theorem covSqrt_mul_inv_mul_covSqrt [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) : A.covSqrt * A⁻¹ * A.covSqrt = 1 := by
  calc A.covSqrt * A⁻¹ * A.covSqrt
    _ = A.covSqrt * (A.posDefInvSqrt * A.posDefInvSqrt) * A.covSqrt := by
      rw [hA.posDefInvSqrt_mul_self]
    _ = (A.covSqrt * A.posDefInvSqrt) * (A.posDefInvSqrt * A.covSqrt) := by
      simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hA.covSqrt_mul_posDefInvSqrt, hA.posDefInvSqrt_mul_covSqrt, mul_one]
/-- For positive-definite `A`, `A ≼ B ↔ I ≼ A^{-1/2} B A^{-1/2}`. -/
theorem loewnerLE_iff_one_le_posDefInvSqrt_conj [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : A.PosDef) :
    loewnerLE A B ↔ loewnerLE 1 (A.posDefInvSqrt * B * A.posDefInvSqrt) := by
  rw [loewnerLE_def, loewnerLE_def]
  have hU : IsUnit A.posDefInvSqrt := hA.posDef_posDefInvSqrt.isUnit
  have hsymm : star A.posDefInvSqrt = A.posDefInvSqrt := hA.isSymm_posDefInvSqrt.eq
  have hconj : A.posDefInvSqrt * B * A.posDefInvSqrt - 1 =
      A.posDefInvSqrt * (B - A) * star A.posDefInvSqrt := by
    rw [hsymm, Matrix.mul_sub, Matrix.sub_mul, posDefInvSqrt_mul_self_mul_posDefInvSqrt hA]
  rw [hconj, hU.posSemidef_star_right_conjugate_iff]
/-- For positive-definite `B`, `A ≼ B ↔ B^{-1/2} A B^{-1/2} ≼ I`. -/
theorem loewnerLE_iff_posDefInvSqrt_conj_le_one [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hB : B.PosDef) :
    loewnerLE A B ↔ loewnerLE (B.posDefInvSqrt * A * B.posDefInvSqrt) 1 := by
  rw [loewnerLE_def, loewnerLE_def]
  have hU : IsUnit B.posDefInvSqrt := hB.posDef_posDefInvSqrt.isUnit
  have hsymm : star B.posDefInvSqrt = B.posDefInvSqrt := hB.isSymm_posDefInvSqrt.eq
  have hconj : 1 - B.posDefInvSqrt * A * B.posDefInvSqrt =
      B.posDefInvSqrt * (B - A) * star B.posDefInvSqrt := by
    rw [hsymm, Matrix.mul_sub, Matrix.sub_mul, posDefInvSqrt_mul_self_mul_posDefInvSqrt hB]
  rw [hconj, hU.posSemidef_star_right_conjugate_iff]
/-- For a positive-definite matrix `M`, `I ≼ M ↔ M⁻¹ ≼ I`. -/
theorem loewnerLE_one_iff_inv_le_one [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) : loewnerLE 1 M ↔ loewnerLE M⁻¹ 1 := by
  rw [loewnerLE_def, loewnerLE_def]
  have hU : IsUnit M.posDefInvSqrt := hM.posDef_posDefInvSqrt.isUnit
  have hsymm : star M.posDefInvSqrt = M.posDefInvSqrt := hM.isSymm_posDefInvSqrt.eq
  have hconj : 1 - M⁻¹ = M.posDefInvSqrt * (M - 1) * star M.posDefInvSqrt := by
    rw [hsymm, Matrix.mul_sub, Matrix.sub_mul, posDefInvSqrt_mul_self_mul_posDefInvSqrt hM,
      Matrix.mul_one, hM.posDefInvSqrt_mul_self]
  rw [hconj, hU.posSemidef_star_right_conjugate_iff]
/-- For positive-definite `A` and `B`, `A ≼ B ↔ A^{1/2} B⁻¹ A^{1/2} ≼ I`. -/
theorem loewnerLE_iff_covSqrt_inv_conj_le_one [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    loewnerLE A B ↔ loewnerLE (A.covSqrt * B⁻¹ * A.covSqrt) 1 := by
  rw [loewnerLE_iff_one_le_posDefInvSqrt_conj hA]
  have hM : (A.posDefInvSqrt * B * A.posDefInvSqrt).PosDef := by
    have hinj : Function.Injective A.posDefInvSqrt.vecMul := fun x y hxy ↦ by
      simpa [vecMul_vecMul, hA.posDefInvSqrt_mul_covSqrt] using
        congrArg (fun v ↦ v ᵥ* A.covSqrt) hxy
    simpa [hA.isSymm_posDefInvSqrt.eq] using hB.mul_mul_conjTranspose_same hinj
  rw [loewnerLE_one_iff_inv_le_one hM]
  have hinv : (A.posDefInvSqrt * B * A.posDefInvSqrt)⁻¹ = A.covSqrt * B⁻¹ * A.covSqrt := by
    refine inv_eq_right_inv ?_
    calc (A.posDefInvSqrt * B * A.posDefInvSqrt) * (A.covSqrt * B⁻¹ * A.covSqrt)
      _ = A.posDefInvSqrt * B * (A.posDefInvSqrt * A.covSqrt) * B⁻¹ * A.covSqrt := by
        simp only [Matrix.mul_assoc]
      _ = A.posDefInvSqrt * (B * B⁻¹) * A.covSqrt := by
        rw [hA.posDefInvSqrt_mul_covSqrt, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by
        rw [mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hB.det_pos.ne'), Matrix.mul_one,
          hA.posDefInvSqrt_mul_covSqrt]
  rw [hinv]
/-- For positive-definite `A` and `B`, `A ≼ B ↔ B⁻¹ ≼ A⁻¹`. -/
theorem loewnerLE_iff_inv_le_inv [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    loewnerLE A B ↔ loewnerLE B⁻¹ A⁻¹ := by
  rw [loewnerLE_iff_covSqrt_inv_conj_le_one hA hB, loewnerLE_def, loewnerLE_def]
  have hU : IsUnit A.covSqrt := hA.posDef_covSqrt.isUnit
  have hsymm : star A.covSqrt = A.covSqrt := (isSymm_covSqrt A).eq
  have hconj : 1 - A.covSqrt * B⁻¹ * A.covSqrt = A.covSqrt * (A⁻¹ - B⁻¹) * star A.covSqrt := by
    rw [hsymm, Matrix.mul_sub, Matrix.sub_mul, covSqrt_mul_inv_mul_covSqrt hA]
  rw [hconj, hU.posSemidef_star_right_conjugate_iff]
/-- Combined square-root and inverse characterizations of the Loewner order. -/
theorem fact_sd_ord [DecidableEq ι] {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    (loewnerLE A B ↔ loewnerLE 1 (A.posDefInvSqrt * B * A.posDefInvSqrt)) ∧
      (loewnerLE 1 (A.posDefInvSqrt * B * A.posDefInvSqrt) ↔
        loewnerLE (B.posDefInvSqrt * A * B.posDefInvSqrt) 1) ∧
      (loewnerLE A B ↔ loewnerLE B⁻¹ A⁻¹) :=
  ⟨loewnerLE_iff_one_le_posDefInvSqrt_conj hA,
    (loewnerLE_iff_one_le_posDefInvSqrt_conj hA).symm.trans
      (loewnerLE_iff_posDefInvSqrt_conj_le_one hB),
    loewnerLE_iff_inv_le_inv hA hB⟩
/-- Two-sided scalar sandwich equivalence for the Loewner order under whitening. -/
theorem loewnerLE_sandwich_iff_covSqrt_inv_conj [DecidableEq ι]
    {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) : (loewnerLE (c₁ • S₁) S₂ ∧ loewnerLE S₂ (c₂⁻¹ • S₁)) ↔
      (loewnerLE (c₂ • 1) (S₁.covSqrt * S₂⁻¹ * S₁.covSqrt) ∧
        loewnerLE (S₁.covSqrt * S₂⁻¹ * S₁.covSqrt) (c₁⁻¹ • 1)) := by
  have hU : IsUnit S₁.covSqrt := hS₁.posDef_covSqrt.isUnit
  have hsymm : star S₁.covSqrt = S₁.covSqrt := (isSymm_covSqrt S₁).eq
  have hinv_smul {c : ℝ} (hc : c ≠ 0) : (c • S₁)⁻¹ = c⁻¹ • S₁⁻¹ := by
    refine inv_eq_right_inv ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hc, one_smul,
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hS₁.det_pos.ne')]
  have hleft : loewnerLE (c₁ • S₁) S₂ ↔
      loewnerLE (S₁.covSqrt * S₂⁻¹ * S₁.covSqrt) (c₁⁻¹ • 1) := by
    rw [loewnerLE_iff_inv_le_inv (hS₁.smul hc₁) hS₂, hinv_smul hc₁.ne',
      loewnerLE_def, loewnerLE_def]
    have hconj : c₁⁻¹ • (1 : Matrix ι ι ℝ) - S₁.covSqrt * S₂⁻¹ * S₁.covSqrt =
        S₁.covSqrt * (c₁⁻¹ • S₁⁻¹ - S₂⁻¹) * star S₁.covSqrt := by
      rw [hsymm, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        covSqrt_mul_inv_mul_covSqrt hS₁]
    rw [hconj, hU.posSemidef_star_right_conjugate_iff]
  have hright : loewnerLE S₂ (c₂⁻¹ • S₁) ↔
      loewnerLE (c₂ • 1) (S₁.covSqrt * S₂⁻¹ * S₁.covSqrt) := by
    have hc₂_inv : 0 < c₂⁻¹ := inv_pos.mpr hc₂
    rw [loewnerLE_iff_inv_le_inv hS₂ (hS₁.smul hc₂_inv), hinv_smul hc₂_inv.ne', inv_inv,
      loewnerLE_def, loewnerLE_def]
    have hconj : S₁.covSqrt * S₂⁻¹ * S₁.covSqrt - c₂ • (1 : Matrix ι ι ℝ) =
        S₁.covSqrt * (S₂⁻¹ - c₂ • S₁⁻¹) * star S₁.covSqrt := by
      rw [hsymm, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        covSqrt_mul_inv_mul_covSqrt hS₁]
    rw [hconj, hU.posSemidef_star_right_conjugate_iff]
  rw [hleft, hright, and_comm]
/-- Left orthogonal invariance of the spectral norm. -/
@[simp, grind =]
theorem opNorm_unitary_mul [DecidableEq ι] (U : unitaryGroup ι ℝ) (A : Matrix ι κ ℝ) :
    opNorm ((U : Matrix ι ι ℝ) * A) = opNorm A := by
  classical
  rw [opNorm_eq_singularValues_zero, opNorm_eq_singularValues_zero,
    singularValues_toEuclideanLin_unitary_mul]
/-- Right orthogonal invariance of the spectral norm. -/
@[simp, grind =]
theorem opNorm_mul_unitary [DecidableEq κ] (A : Matrix ι κ ℝ) (U : unitaryGroup κ ℝ) :
    opNorm (A * (U : Matrix κ κ ℝ)) = opNorm A := by
  rw [opNorm_eq_singularValues_zero, opNorm_eq_singularValues_zero,
    singularValues_toEuclideanLin_mul_unitary]
/-- Left orthogonal invariance of the squared Frobenius norm. -/
@[simp, grind =]
theorem frobNormSq_unitary_mul [DecidableEq ι] (U : unitaryGroup ι ℝ) (A : Matrix ι κ ℝ) :
    frobNormSq ((U : Matrix ι ι ℝ) * A) = frobNormSq A := by
  rw [frobNormSq_def, frobNormSq_def, transpose_mul]
  have hUtU : (U : Matrix ι ι ℝ)ᵀ * (U : Matrix ι ι ℝ) = 1 := Unitary.star_mul_self_of_mem U.2
  calc (Aᵀ * (U : Matrix ι ι ℝ)ᵀ * ((U : Matrix ι ι ℝ) * A)).trace
    _ = (Aᵀ * ((U : Matrix ι ι ℝ)ᵀ * (U : Matrix ι ι ℝ)) * A).trace := by
      simp only [Matrix.mul_assoc]
    _ = (Aᵀ * A).trace := by rw [hUtU, Matrix.mul_one]
/-- Right orthogonal invariance of the squared Frobenius norm. -/
@[simp, grind =]
theorem frobNormSq_mul_unitary [DecidableEq κ] (A : Matrix ι κ ℝ) (U : unitaryGroup κ ℝ) :
    frobNormSq (A * (U : Matrix κ κ ℝ)) = frobNormSq A := by
  rw [frobNormSq_def, frobNormSq_def, transpose_mul]
  have hUUt : (U : Matrix κ κ ℝ) * (U : Matrix κ κ ℝ)ᵀ = 1 := Unitary.mul_star_self_of_mem U.2
  calc ((U : Matrix κ κ ℝ)ᵀ * Aᵀ * (A * (U : Matrix κ κ ℝ))).trace
    _ = ((U : Matrix κ κ ℝ)ᵀ * (Aᵀ * A) * (U : Matrix κ κ ℝ)).trace := by
      simp only [Matrix.mul_assoc]
    _ = ((U : Matrix κ κ ℝ) * (U : Matrix κ κ ℝ)ᵀ * (Aᵀ * A)).trace := by
      rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
    _ = (Aᵀ * A).trace := by rw [hUUt, Matrix.one_mul]
/-- Left orthogonal invariance of the Frobenius norm. -/
@[simp, grind =]
theorem frobNorm_unitary_mul [DecidableEq ι] (U : unitaryGroup ι ℝ) (A : Matrix ι κ ℝ) :
    frobNorm ((U : Matrix ι ι ℝ) * A) = frobNorm A := by simp [frobNorm]
/-- Right orthogonal invariance of the Frobenius norm. -/
@[simp, grind =]
theorem frobNorm_mul_unitary [DecidableEq κ] (A : Matrix ι κ ℝ) (U : unitaryGroup κ ℝ) :
    frobNorm (A * (U : Matrix κ κ ℝ)) = frobNorm A := by simp [frobNorm]
/-- Combined left and right orthogonal invariance of spectral, Frobenius, and trace norms. -/
theorem fact_rotational_invariance [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι κ ℝ) (U : unitaryGroup ι ℝ) (V : unitaryGroup κ ℝ) :
    (opNorm ((U : Matrix ι ι ℝ) * A) = opNorm A ∧
      frobNorm ((U : Matrix ι ι ℝ) * A) = frobNorm A ∧
      ((U : Matrix ι ι ℝ) * A).traceNorm = A.traceNorm) ∧
    (opNorm (A * (V : Matrix κ κ ℝ)) = opNorm A ∧
      frobNorm (A * (V : Matrix κ κ ℝ)) = frobNorm A ∧
      (A * (V : Matrix κ κ ℝ)).traceNorm = A.traceNorm) :=
  ⟨⟨opNorm_unitary_mul U A, frobNorm_unitary_mul U A, traceNorm_unitary_mul U A⟩,
    ⟨opNorm_mul_unitary A V, frobNorm_mul_unitary A V, traceNorm_mul_unitary A V⟩⟩
/-- Orthogonal invariance of the Euclidean vector norm `‖U x‖ = ‖x‖`. -/
@[scoped simp, scoped grind =]
theorem norm_toEuclideanLin_unitary [DecidableEq ι]
    (U : unitaryGroup ι ℝ) (x : EuclideanSpace ℝ ι) :
    ‖(U : Matrix ι ι ℝ).toEuclideanLin x‖ = ‖x‖ := by
  have hU := Unitary.map_mem (toEuclideanCLM (n := ι) (𝕜 := ℝ)) U.property
  simpa only [← coe_toEuclideanCLM_eq_toEuclideanLin, ContinuousLinearMap.coe_coe] using
    ContinuousLinearMap.norm_map_of_mem_unitary hU x
/-- Orthogonal spectral decomposition of a real symmetric matrix `A = S * diagonal λ * Sᵀ`. -/
theorem exists_orthogonal_conj_diagonal_of_isSymm [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    let hH : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
    ∃ S : unitaryGroup ι ℝ, (S : Matrix ι ι ℝ) * (S : Matrix ι ι ℝ)ᵀ = 1 ∧
        (S : Matrix ι ι ℝ)ᵀ * (S : Matrix ι ι ℝ) = 1 ∧
        A = (S : Matrix ι ι ℝ) * diagonal hH.eigenvalues * (S : Matrix ι ι ℝ)ᵀ := by
  intro hH
  refine ⟨hH.eigenvectorUnitary, Unitary.mul_star_self_of_mem hH.eigenvectorUnitary.2,
    Unitary.star_mul_self_of_mem hH.eigenvectorUnitary.2, ?_⟩
  have hspec := hH.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at hspec; exact hspec
/-- Rank-one outer-product spectral expansion `A = ∑ᵢ λᵢ sᵢ sᵢᵀ` of a symmetric matrix. -/
theorem eq_sum_eigenvalues_smul_vecOuter_of_isSymm [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    let hH : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
    A = ∑ i : ι, (hH.eigenvalues i) • vecOuter (hH.eigenvectorBasis i) (hH.eigenvectorBasis i) := by
  intro hH; ext j k
  conv_lhs => rw [hH.spectral_theorem, Unitary.conjStarAlgAut_apply]
  simp only [Matrix.mul_apply, diagonal_apply, mul_ite, mul_zero,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, vecOuter_apply,
    RCLike.ofReal_real_eq_id, star_eq_conjTranspose, conjTranspose_apply, star_trivial,
    hH.eigenvectorUnitary_apply, Function.comp_apply, id_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_ite_eq' Finset.univ i]; simp only [Finset.mem_univ, ↓reduceIte]; ring
/-- Spectral expansion of the quadratic form `xᵀ A x = ∑ᵢ λᵢ ⟪sᵢ, x⟫²`. -/
theorem dotProduct_mulVec_eq_sum_eigenvalues_of_isSymm [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) (x : EuclideanSpace ℝ ι) :
    let hH : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
    x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) = ∑ i : ι, (hH.eigenvalues i) * ⟪hH.eigenvectorBasis i, x⟫ ^ 2 := by
  intro hH; let b := hH.eigenvectorBasis
  have hb_eig (i : ι) : A.toEuclideanLin (b i) = (hH.eigenvalues i) • b i := by
    ext j; simpa [toLpLin_apply] using congrFun (hH.mulVec_eigenvectorBasis i) j
  have hinner : x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) = ⟪A.toEuclideanLin x, x⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, toLpLin_apply]
  rw [hinner]
  have hre := LinearMap.re_inner_apply_self_eq_sum_of_eigenbasis A.toEuclideanLin
    (b.reindex (Fintype.equivFin ι)) (μ := fun k ↦ hH.eigenvalues ((Fintype.equivFin ι).symm k))
    (fun k ↦ by
      simpa [OrthonormalBasis.reindex_apply] using hb_eig ((Fintype.equivFin ι).symm k)) x
  simp only [RCLike.re_to_real] at hre; rw [hre, ← Equiv.sum_comp (Fintype.equivFin ι).symm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1; rw [OrthonormalBasis.repr_reindex, b.repr_apply_apply, Real.norm_eq_abs, sq_abs]
/-- Spectral expansion of the shifted quadratic form `xᵀ (A - I) x = ∑ᵢ (λᵢ - 1) ⟪sᵢ, x⟫²`. -/
theorem dotProduct_mulVec_sub_one_eq_sum_of_isSymm [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) (x : EuclideanSpace ℝ ι) :
    let hH : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
    x.ofLp ⬝ᵥ ((A - 1) *ᵥ x.ofLp) =
      ∑ i : ι, (hH.eigenvalues i - 1) * ⟪hH.eigenvectorBasis i, x⟫ ^ 2 := by
  intro hH
  rw [sub_mulVec, dotProduct_sub, one_mulVec, dotProduct_mulVec_eq_sum_eigenvalues_of_isSymm hA x]
  have hnorm : x.ofLp ⬝ᵥ x.ofLp = ∑ i : ι, ⟪hH.eigenvectorBasis i, x⟫ ^ 2 := by
    have h1 : x.ofLp ⬝ᵥ x.ofLp = ‖x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rw [h1, ← hH.eigenvectorBasis.sum_sq_norm_inner_right x]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  rw [hnorm, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring
/-- The rectangular `n × m` diagonal matrix with sequence `σ : ℕ → ℝ` on its main diagonal. -/
def rectDiag (n m : ℕ) (σ : ℕ → ℝ) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun (i : Fin n) (j : Fin m) ↦ if (i : ℕ) = (j : ℕ) then σ j else 0
theorem rectDiag_def (n m : ℕ) (σ : ℕ → ℝ) :
    rectDiag n m σ =
      Matrix.of fun (i : Fin n) (j : Fin m) ↦ if (i : ℕ) = (j : ℕ) then σ j else 0 := by
  unfold rectDiag; rfl
@[simp, grind =]
theorem rectDiag_apply (n m : ℕ) (σ : ℕ → ℝ) (i : Fin n) (j : Fin m) :
    rectDiag n m σ i j = if (i : ℕ) = (j : ℕ) then σ j else 0 := by unfold rectDiag; rfl
/-- Rectangular singular value decomposition `A = U * rectDiag n m σ * Vᵀ`. -/
theorem exists_svd_rect {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    ∃ (U : unitaryGroup (Fin n) ℝ) (V : unitaryGroup (Fin m) ℝ),
      A = (U : Matrix (Fin n) (Fin n) ℝ) *
        rectDiag n m A.toEuclideanLin.singularValues *
        (V : Matrix (Fin m) (Fin m) ℝ)ᵀ := by
  let e := EuclideanSpace.basisFun (Fin m) ℝ; let f := EuclideanSpace.basisFun (Fin n) ℝ
  obtain ⟨U, V, h⟩ := A.toEuclideanLin.exists_linearIsometryEquiv_eq_comp_toLin_comp e f
  have hcU : (U : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
      U.toLinearEquiv.toLinearMap := rfl
  have hcV : (V : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) =
      V.toLinearEquiv.toLinearMap := rfl
  rw [hcU, hcV] at h
  let Um : unitaryGroup (Fin n) ℝ :=
    ⟨U.toMatrix f.toBasis f.toBasis, U.toMatrix_mem_unitaryGroup f f⟩
  let V₀ : unitaryGroup (Fin m) ℝ :=
    ⟨V.toMatrix e.toBasis e.toBasis, V.toMatrix_mem_unitaryGroup e e⟩
  let Vm : unitaryGroup (Fin m) ℝ := star V₀
  refine ⟨Um, Vm, ?_⟩
  have hmat := congrArg (LinearMap.toMatrix e.toBasis f.toBasis) h
  have hVm : (Vm : Matrix (Fin m) (Fin m) ℝ)ᵀ = V.toMatrix e.toBasis e.toBasis :=
    transpose_transpose _
  rw [hVm]
  simpa only [e, f, Um, rectDiag, toEuclideanLin_eq_toLin_orthonormal,
    LinearMap.toMatrix_comp e.toBasis e.toBasis f.toBasis,
    LinearMap.toMatrix_comp e.toBasis f.toBasis f.toBasis,
    LinearMap.toMatrix_toLin, Matrix.mul_assoc, RCLike.ofReal_real_eq_id, id_eq] using hmat
/-- Rank-one outer-product singular value expansion `A = ∑_{j : Fin m} σⱼ uⱼ vⱼᵀ` for `m ≤ n`. -/
theorem exists_svd_ge {n m : ℕ} (hmn : m ≤ n) (A : Matrix (Fin n) (Fin m) ℝ) :
    ∃ (U : unitaryGroup (Fin n) ℝ) (V : unitaryGroup (Fin m) ℝ),
      A = (U : Matrix (Fin n) (Fin n) ℝ) *
          rectDiag n m A.toEuclideanLin.singularValues *
          (V : Matrix (Fin m) (Fin m) ℝ)ᵀ ∧
        A = ∑ j : Fin m, (A.toEuclideanLin.singularValues j) •
          vecOuter
            (WithLp.toLp 2 fun i : Fin n ↦ (U : Matrix (Fin n) (Fin n) ℝ) i (Fin.castLE hmn j))
            (WithLp.toLp 2 fun k : Fin m ↦ (V : Matrix (Fin m) (Fin m) ℝ) k j) := by
  obtain ⟨U, V, hA⟩ := exists_svd_rect A
  refine ⟨U, V, hA, ?_⟩
  ext i k; conv_lhs => rw [hA]
  simp only [Matrix.mul_apply, rectDiag_apply, transpose_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, vecOuter_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsum : ∑ l : Fin n, (U : Matrix (Fin n) (Fin n) ℝ) i l *
        (if (l : ℕ) = (j : ℕ) then A.toEuclideanLin.singularValues j else 0) =
      (U : Matrix (Fin n) (Fin n) ℝ) i (Fin.castLE hmn j) * A.toEuclideanLin.singularValues j := by
    rw [Finset.sum_eq_single (Fin.castLE hmn j)]
    · simp
    · intro l _ hl; have hne : (l : ℕ) ≠ (j : ℕ) := fun h ↦ hl (Fin.ext h); simp [hne]
    · intro habs; exact (habs (Finset.mem_univ _)).elim
  rw [hsum]; ring
/-- Transposing a matrix preserves its sequence of singular values. -/
@[scoped simp]
theorem singularValues_transpose [DecidableEq ι] [DecidableEq κ] (A : Matrix ι κ ℝ) :
    Aᵀ.toEuclideanLin.singularValues = A.toEuclideanLin.singularValues := by
  rw [← conjTranspose_eq_transpose_of_trivial, toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.singularValues_adjoint]
/-- Singular value decomposition of `A` obtained by transposing the SVD of `Aᵀ`. -/
theorem exists_svd_le_via_transpose {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    ∃ (U : unitaryGroup (Fin n) ℝ) (V : unitaryGroup (Fin m) ℝ),
      A = (U : Matrix (Fin n) (Fin n) ℝ) *
        (rectDiag m n A.toEuclideanLin.singularValues)ᵀ *
        (V : Matrix (Fin m) (Fin m) ℝ)ᵀ := by
  obtain ⟨V, U, hAt⟩ := exists_svd_rect Aᵀ
  refine ⟨U, V, ?_⟩
  have h := congrArg Matrix.transpose hAt
  rw [transpose_transpose, transpose_mul, transpose_mul, transpose_transpose,
    singularValues_transpose] at h
  simpa only [Matrix.mul_assoc] using h
/-- Determinant-trace AM-GM inequality `A.det ≤ (A.trace / card ι) ^ card ι` for PSD `A`. -/
theorem det_le_trace_div_card_pow_of_posSemidef [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    A.det ≤ (A.trace / (Fintype.card ι : ℝ)) ^ Fintype.card ι := by
  cases isEmpty_or_nonempty ι
  · simp
  · rw [hA.isHermitian.det_eq_prod_eigenvalues, hA.isHermitian.trace_eq_sum_eigenvalues]
    simp only [RCLike.ofReal_real_eq_id, id_eq]; let z : ι → ℝ := hA.isHermitian.eigenvalues
    have hz : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ z i := fun i _ ↦ hA.eigenvalues_nonneg i
    have hw : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ (1 : ℝ) := fun _ _ ↦ zero_le_one
    have hw_sum : ∑ _i : ι, (1 : ℝ) = (Fintype.card ι : ℝ) := by simp
    have hcard_pos : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hamgm := Real.geom_mean_le_arith_mean Finset.univ (fun _ ↦ (1 : ℝ)) z hw
      (by simpa [hw_sum] using hcard_pos) hz
    simp only [Real.rpow_one, one_mul, hw_sum] at hamgm
    have hprod_nn : 0 ≤ ∏ i : ι, z i := Finset.prod_nonneg hz
    have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hprod_nn _) hamgm (Fintype.card ι)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul hprod_nn,
      inv_mul_cancel₀ hcard_pos.ne', Real.rpow_one] at hpow
/-- Determinant-trace AM-GM inequality `A.det ≤ (A.trace / card ι) ^ card ι` for PD `A`. -/
theorem det_le_trace_div_card_pow_of_posDef [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    A.det ≤ (A.trace / (Fintype.card ι : ℝ)) ^ Fintype.card ι :=
  det_le_trace_div_card_pow_of_posSemidef hA.posSemidef
/-- For any positive-definite matrix `A`, `I - A⁻¹ ≼ A - I`. -/
theorem loewnerLE_one_sub_inv_sub_one_of_posDef [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) : loewnerLE (1 - A⁻¹) (A - 1) := by
  rw [loewnerLE_def]; let S : Matrix ι ι ℝ := A.covSqrt - A.posDefInvSqrt
  have hS_symm : Sᴴ = S := by
    change (A.covSqrt - A.posDefInvSqrt)ᵀ = A.covSqrt - A.posDefInvSqrt
    rw [transpose_sub, (isSymm_covSqrt A).eq, hA.isSymm_posDefInvSqrt.eq]
  have hsq : Sᴴ * S = (A - 1) - (1 - A⁻¹) := by
    rw [hS_symm]; dsimp [S]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      hA.posSemidef.covSqrt_mul_self, hA.covSqrt_mul_posDefInvSqrt,
      hA.posDefInvSqrt_mul_covSqrt, hA.posDefInvSqrt_mul_self]
  rw [← hsq]; exact posSemidef_conjTranspose_mul_self S
/-- For positive-definite `A` with `I ≼ A`, `‖A⁻¹ - I‖_{tr} ≤ ‖A - I‖_{tr}`. -/
theorem traceNorm_inv_sub_one_le_of_posDef [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (hA1 : loewnerLE 1 A) :
    (A⁻¹ - 1).traceNorm ≤ (A - 1).traceNorm := by
  have hA_psd : (A - 1).PosSemidef := hA1
  have hAinv_psd : (1 - A⁻¹).PosSemidef := (loewnerLE_one_iff_inv_le_one hA).mp hA1
  have hdiff_psd : ((A - 1) - (1 - A⁻¹)).PosSemidef := loewnerLE_one_sub_inv_sub_one_of_posDef hA
  have htr_le : (1 - A⁻¹).trace ≤ (A - 1).trace := by
    have hnn : 0 ≤ ((A - 1) - (1 - A⁻¹)).trace := hdiff_psd.trace_nonneg
    rw [trace_sub] at hnn; linarith
  calc (A⁻¹ - 1).traceNorm
    _ = (-(1 - A⁻¹)).traceNorm := by rw [neg_sub]
    _ = (1 - A⁻¹).traceNorm := traceNorm_neg (1 - A⁻¹)
    _ = (1 - A⁻¹).trace := hAinv_psd.traceNorm_eq_trace_real
    _ ≤ (A - 1).trace := htr_le
    _ = (A - 1).traceNorm := hA_psd.traceNorm_eq_trace_real.symm
/-- For positive-definite `A` with `I ≼ A`, `‖A - I‖_{tr} ≤ α → ‖A⁻¹ - I‖_{tr} ≤ α`. -/
theorem traceNorm_inv_sub_one_le_of_le [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (hA1 : loewnerLE 1 A) {α : ℝ}
    (hα : (A - 1).traceNorm ≤ α) : (A⁻¹ - 1).traceNorm ≤ α :=
  (traceNorm_inv_sub_one_le_of_posDef hA hA1).trans hα

end AppendixA

/-! ### 3. Section 4.3.2: Lemma 4.16 and Corollary 4.17 -/

section MatrixBounds

/-- The coordinate projection matrix `Q = (I_{d × d} | 0_{d × (n₂ - d)}) ∈ ℝ^{d × n₂}`. -/
def projMatrix (d n₂ : ℕ) : Matrix (Fin d) (Fin n₂) ℝ :=
  Matrix.of fun (i : Fin d) (j : Fin n₂) ↦ if (i : ℕ) = (j : ℕ) then 1 else 0
theorem projMatrix_def (d n₂ : ℕ) :
    projMatrix d n₂ =
      Matrix.of fun (i : Fin d) (j : Fin n₂) ↦ if (i : ℕ) = (j : ℕ) then 1 else 0 := by
  unfold projMatrix; rfl
@[simp, grind =]
theorem projMatrix_apply (d n₂ : ℕ) (i : Fin d) (j : Fin n₂) :
    projMatrix d n₂ i j = if (i : ℕ) = (j : ℕ) then 1 else 0 := by unfold projMatrix; rfl
/-- When `d ≤ n₂`, `Q * Qᵀ = I_{d × d}`. -/
@[simp, grind =]
theorem projMatrix_mul_transpose {d n₂ : ℕ} (hd : d ≤ n₂) :
    projMatrix d n₂ * (projMatrix d n₂)ᵀ = 1 := by
  ext i k; simp only [Matrix.mul_apply, projMatrix_apply, transpose_apply]
  rw [Finset.sum_eq_single (Fin.castLE hd i)]
  · by_cases hik : i = k
    · subst hik; simp
    · have hne : (k : ℕ) ≠ (i : ℕ) := fun h ↦ hik (Fin.ext h.symm); simp [hik, hne]
  · intro j _ hj; have hne : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm); simp [hne]
  · intro habs; exact (habs (Finset.mem_univ _)).elim
/-- Coordinate evaluation of `(projMatrix d n₂) *ᵥ v` for `d ≤ n₂`. -/
@[simp, grind =]
theorem projMatrix_mulVec_apply {d n₂ : ℕ} (hd : d ≤ n₂) (v : Fin n₂ → ℝ) (i : Fin d) :
    (projMatrix d n₂ *ᵥ v) i = v (Fin.castLE hd i) := by
  simp only [mulVec, dotProduct, projMatrix_apply]; rw [Finset.sum_eq_single (Fin.castLE hd i)]
  · simp
  · intro j _ hj; have hne : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm); simp [hne]
  · intro habs; exact (habs (Finset.mem_univ _)).elim
/-- The Euclidean projection `projMatrix d n₂` is norm-nonincreasing. -/
theorem norm_sq_projMatrix_toEuclideanLin_le {d n₂ : ℕ} (hd : d ≤ n₂)
    (v : EuclideanSpace ℝ (Fin n₂)) :
    ‖(projMatrix d n₂).toEuclideanLin v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  have h1 : ∑ i : Fin d, ‖((projMatrix d n₂).toEuclideanLin v).ofLp i‖ ^ 2 =
      ∑ i : Fin d, ‖v.ofLp (Fin.castLE hd i)‖ ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by
      change ‖(projMatrix d n₂ *ᵥ v.ofLp) i‖ ^ 2 = _; rw [projMatrix_mulVec_apply hd]
  have hmap : ∑ i : Fin d, ‖v.ofLp (Fin.castLE hd i)‖ ^ 2 =
      ∑ j ∈ Finset.univ.map (Fin.castLEEmb hd), ‖v.ofLp j‖ ^ 2 := by rw [Finset.sum_map]; rfl
  rw [h1, hmap]; exact Finset.sum_le_univ_sum_of_nonneg fun j ↦ sq_nonneg ‖v.ofLp j‖
/-- The Hanson–Wright perturbation matrix `A = Qᵀ * (M - I_d) * Q - (ε / (4 n₂)) • I_{n₂}`. -/
def privPerturbMatrix {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (n₂ : ℕ) (ε : ℝ) :
    Matrix (Fin n₂) (Fin n₂) ℝ :=
  (projMatrix d n₂)ᵀ * (M - 1) * projMatrix d n₂ -
    (ε / (4 * (n₂ : ℝ))) • (1 : Matrix (Fin n₂) (Fin n₂) ℝ)
theorem privPerturbMatrix_def {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (n₂ : ℕ) (ε : ℝ) :
    privPerturbMatrix M n₂ ε = (projMatrix d n₂)ᵀ * (M - 1) * projMatrix d n₂ -
        (ε / (4 * (n₂ : ℝ))) • (1 : Matrix (Fin n₂) (Fin n₂) ℝ) := by
  unfold privPerturbMatrix; rfl
/-- Symmetry of `privPerturbMatrix M n₂ ε` when `M` is symmetric. -/
theorem isSymm_privPerturbMatrix {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsSymm)
    (n₂ : ℕ) (ε : ℝ) : (privPerturbMatrix M n₂ ε).IsSymm := by
  rw [privPerturbMatrix_def, IsSymm, transpose_sub, transpose_smul, transpose_one,
    transpose_mul, transpose_mul, transpose_transpose, (hM.sub isSymm_one).eq, Matrix.mul_assoc]
/-- Exact trace formula for `privPerturbMatrix M n₂ ε`: `tr(A) = tr(M - I_d) - ε / 4`. -/
theorem trace_privPerturbMatrix {d n₂ : ℕ} (hd : d ≤ n₂) (hn₂ : 0 < n₂)
    (M : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) :
    (privPerturbMatrix M n₂ ε).trace = (M - 1).trace - ε / 4 := by
  have hn₂0 : (n₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn₂.ne'
  rw [privPerturbMatrix_def, trace_sub, Matrix.trace_mul_cycle,
    projMatrix_mul_transpose hd, Matrix.one_mul, trace_smul, trace_one, Fintype.card_fin,
    smul_eq_mul]
  congr 1; field_simp [hn₂0]
/-- Exact Frobenius-norm-squared formula for `privPerturbMatrix M n₂ ε`. -/
theorem frobNormSq_privPerturbMatrix {d n₂ : ℕ} (hd : d ≤ n₂) (hn₂ : 0 < n₂)
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsSymm) (ε : ℝ) :
    frobNormSq (privPerturbMatrix M n₂ ε) =
      frobNormSq (M - 1) - (ε / (2 * (n₂ : ℝ))) * (M - 1).trace +
        ε ^ 2 / (16 * (n₂ : ℝ)) := by
  have hn₂0 : (n₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn₂.ne'
  rw [frobNormSq_eq_trace_mul_self_of_isSymm (isSymm_privPerturbMatrix hM n₂ ε),
    frobNormSq_eq_trace_mul_self_of_isSymm (hM.sub isSymm_one)]
  let Q := projMatrix d n₂; let D := M - 1
  let P := Qᵀ * D * Q; let c : ℝ := ε / (4 * (n₂ : ℝ))
  have hQ : Q * Qᵀ = 1 := projMatrix_mul_transpose hd
  have hP_tr : P.trace = D.trace := by dsimp [P]; rw [Matrix.trace_mul_cycle, hQ, Matrix.one_mul]
  have hP2_tr : (P * P).trace = (D * D).trace := by
    have hmul : P * P = Qᵀ * (D * D) * Q := by
      dsimp [P]
      calc Qᵀ * D * Q * (Qᵀ * D * Q)
        _ = Qᵀ * D * (Q * Qᵀ) * D * Q := by simp only [Matrix.mul_assoc]
        _ = Qᵀ * (D * D) * Q := by rw [hQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hmul, Matrix.trace_mul_cycle, hQ, Matrix.one_mul]
  have hexp : (privPerturbMatrix M n₂ ε * privPerturbMatrix M n₂ ε).trace =
      (P * P).trace - 2 * c * P.trace + (n₂ : ℝ) * c ^ 2 := by
    change ((P - c • 1) * (P - c • 1)).trace = _
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      smul_smul, trace_sub, trace_sub, trace_sub, trace_smul, trace_smul, trace_one,
      Fintype.card_fin, smul_eq_mul, smul_eq_mul]
    ring
  rw [hexp, hP2_tr, hP_tr]; dsimp [c, D]; field_simp [hn₂0]; ring
/-- Concrete `d = 2` counterexample showing that on the eigenvalue simplex `λᵢ ≥ 1`,
`∑ (λᵢ - 1) ≤ (3 / 2) * γ`, the symmetric center strictly underestimates `frobNormSq A`, and
omitting `ε` in the `opNorm` denominator fails for `0 < ε < 3 / 4` even when `opNorm (M₀ - 1) ≤ γ`.
-/
theorem matrix_bounds_frob_counterexample {n₂ : ℕ} (hn₂ : 2 ≤ n₂) {ε lam0 : ℝ}
    (hlam0 : 0 < lam0) :
    let γ : ℝ := 8 * Real.exp 2 * lam0 / (n₂ : ℝ)
    let M : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1 + (3 / 2) * γ, 1]
    let M₀ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1 + γ, 1]
    let A : Matrix (Fin n₂) (Fin n₂) ℝ := privPerturbMatrix M n₂ ε
    let A₀ : Matrix (Fin n₂) (Fin n₂) ℝ := privPerturbMatrix M₀ n₂ ε
    let paperBound : ℝ := ((2 : ℝ) * ε ^ 2 / (16 * (n₂ : ℝ) ^ 2)) *
        ((48 * Real.exp 2 * lam0 / ((2 : ℝ) * ε) - 1) ^ 2 + ((n₂ : ℝ) / 2 - 1))
    let symmGammaBound : ℝ :=
      2 * (γ / 2 - ε / (4 * (n₂ : ℝ))) ^ 2 + ((n₂ : ℝ) - 2) * (ε / (4 * (n₂ : ℝ))) ^ 2
    let paperOpBound : ℝ := (ε / (4 * (n₂ : ℝ))) * (128 * Real.exp 2 * lam0 / 3 - 1)
    loewnerLE 1 M ∧
      (M - 1).traceNorm = (3 / 2) * γ ∧
      (ε ≠ 0 → paperBound < frobNormSq A) ∧
      loewnerLE ((1 - γ) • 1) M₀ ∧
      loewnerLE M₀ ((1 + γ) • 1) ∧
      (M₀ - 1).traceNorm = γ ∧
      opNorm (M₀ - 1) ≤ (4 / 3) * γ ∧
      γ ≤ (3 / 2) * γ ∧
      symmGammaBound < frobNormSq A₀ ∧
      (0 < ε → ε < 3 / 4 → paperOpBound < opNorm A₀) := by
  have hn₂_pos : 0 < n₂ := by omega
  have hn₂0 : (n₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn₂_pos.ne'
  intro γ M M₀ A A₀ paperBound symmGammaBound paperOpBound
  have hγ_pos : 0 < γ := by dsimp [γ]; positivity
  have hM_sub : M - 1 = diagonal ![(3 / 2) * γ, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, diagonal]
  have hM₀_sub : M₀ - 1 = diagonal ![γ, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M₀, diagonal]
  have hM₀_tr : (M₀ - 1).traceNorm = γ := by
    rw [hM₀_sub, traceNorm_diagonal, Fin.sum_univ_two]; simp [abs_of_pos hγ_pos]
  refine ⟨?_, ?_, ?_, ?_, ?_, hM₀_tr, ?_, by linarith, ?_, ?_⟩
  · rw [loewnerLE_def, hM_sub, posSemidef_diagonal_iff]; intro i; fin_cases i <;> simp [hγ_pos.le]
  · rw [hM_sub, traceNorm_diagonal, Fin.sum_univ_two]; simp [abs_of_pos hγ_pos]
  · intro hε
    have hfrob : frobNormSq A =
        (9 / 4) * γ ^ 2 - (3 / 4) * (ε / (n₂ : ℝ)) * γ + ε ^ 2 / (16 * (n₂ : ℝ)) := by
      rw [frobNormSq_privPerturbMatrix hn₂ hn₂_pos (isSymm_diagonal _) ε, hM_sub]
      have hfd : frobNormSq (diagonal ![(3 / 2) * γ, (0 : ℝ)]) = (9 / 4) * γ ^ 2 := by
        rw [frobNormSq_eq_sum_sq, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]; simp; ring
      have htd : (diagonal ![(3 / 2) * γ, (0 : ℝ)]).trace = (3 / 2) * γ := by
        rw [trace_diagonal, Fin.sum_univ_two]; simp
      rw [hfd, htd]; ring
    have hdiff : frobNormSq A - paperBound = (9 / 8) * γ ^ 2 := by
      rw [hfrob]; dsimp [paperBound, γ]; field_simp [hn₂0, hε]; ring
    have hpos : 0 < (9 / 8) * γ ^ 2 := by positivity
    linarith
  · rw [loewnerLE_def]
    have h1 : M₀ - (1 - γ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = diagonal ![2 * γ, γ] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [M₀, diagonal]; ring
    rw [h1, posSemidef_diagonal_iff]; intro i; fin_cases i <;> simp [hγ_pos.le]
  · rw [loewnerLE_def]
    have h1 : (1 + γ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - M₀ = diagonal ![0, γ] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [M₀, diagonal]
    rw [h1, posSemidef_diagonal_iff]; intro i; fin_cases i <;> simp [hγ_pos.le]
  · exact (opNorm_le_traceNorm (M₀ - 1)).trans (by rw [hM₀_tr]; linarith)
  · have hfrob₀ : frobNormSq A₀ = γ ^ 2 - (ε / (2 * (n₂ : ℝ))) * γ + ε ^ 2 / (16 * (n₂ : ℝ)) := by
      rw [frobNormSq_privPerturbMatrix hn₂ hn₂_pos (isSymm_diagonal _) ε, hM₀_sub]
      have hfd : frobNormSq (diagonal ![γ, (0 : ℝ)]) = γ ^ 2 := by
        rw [frobNormSq_eq_sum_sq, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]; simp
      have htd : (diagonal ![γ, (0 : ℝ)]).trace = γ := by
        rw [trace_diagonal, Fin.sum_univ_two]; simp
      rw [hfd, htd]
    have hdiff : frobNormSq A₀ - symmGammaBound = γ ^ 2 / 2 := by
      rw [hfrob₀]; dsimp [symmGammaBound]; field_simp [hn₂0]; ring
    have hpos : 0 < γ ^ 2 / 2 := by positivity
    linarith
  · intro hε0 hε34
    let i₀ : Fin n₂ := ⟨0, hn₂_pos⟩
    let e₀ : EuclideanSpace ℝ (Fin n₂) := EuclideanSpace.single i₀ 1
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    have h00 : A₀ i₀ i₀ = γ - ε / (4 * (n₂ : ℝ)) := by
      have hmul : (((projMatrix 2 n₂)ᵀ * (M₀ - 1) * projMatrix 2 n₂ :
          Matrix (Fin n₂) (Fin n₂) ℝ)) i₀ i₀ = γ := by
        rw [hM₀_sub]
        simp [Matrix.mul_apply, projMatrix_apply, i₀]
      simp [A₀, privPerturbMatrix_def, hmul, i₀]
    have hcoord : (A₀.toEuclideanLin e₀) i₀ = A₀ i₀ i₀ := by
      change (A₀ *ᵥ e₀.ofLp) i₀ = A₀ i₀ i₀
      simp [e₀, mulVec, dotProduct]
    have hle_norm : γ - ε / (4 * (n₂ : ℝ)) ≤ opNorm A₀ := by
      have h1 : A₀ i₀ i₀ ≤ ‖A₀.toEuclideanLin e₀‖ := by
        rw [← hcoord]
        exact (le_abs_self _).trans (PiLp.norm_apply_le (A₀.toEuclideanLin e₀) i₀)
      have h2 := (norm_toEuclideanLin_le_opNorm_mul_norm A₀ e₀).trans_eq (by rw [he₀, mul_one])
      linarith [h00]
    have hdiff : (γ - ε / (4 * (n₂ : ℝ))) - paperOpBound = γ * (1 - 4 * ε / 3) := by
      dsimp [paperOpBound, γ]; field_simp [hn₂0]; ring
    have hpos : 0 < γ * (1 - 4 * ε / 3) := mul_pos hγ_pos (by linarith)
    linarith
/-- Trace, Frobenius-norm-squared, and spectral-norm bounds for `A = privPerturbMatrix M n₂ ε`
under `d ≤ n₂`, `0 < n₂`, `I_d ≼ M`, and `‖M - I_d‖_{tr} ≤ (3 / 2) * γ`. -/
theorem matrix_bounds {d n₂ : ℕ} (hd : d ≤ n₂) (hn₂ : 0 < n₂)
    {M : Matrix (Fin d) (Fin d) ℝ} (hM1 : loewnerLE 1 M)
    {ε lam0 : ℝ} (hε : 0 < ε) (hlam0 : 0 ≤ lam0) (hεlam0 : ε ≤ 24 * Real.exp 2 * lam0)
    (htr : (M - 1).traceNorm ≤ (3 / 2) * (8 * Real.exp 2 * lam0 / (n₂ : ℝ))) :
    let γ : ℝ := 8 * Real.exp 2 * lam0 / (n₂ : ℝ)
    let A : Matrix (Fin n₂) (Fin n₂) ℝ := privPerturbMatrix M n₂ ε
    A.trace ≤ (3 / 2) * γ - ε / 4 ∧
      ((M - 1).trace ≤ (d : ℝ) * ε / (4 * (n₂ : ℝ)) →
        A.trace ≤ -(((n₂ : ℝ) - (d : ℝ)) * ε / (4 * (n₂ : ℝ)))) ∧
      frobNormSq A ≤ (9 / 4) * γ ^ 2 + (n₂ : ℝ) * ε ^ 2 / (16 * (n₂ : ℝ) ^ 2) ∧
      frobNormSq A ≤
        (ε ^ 2 / (16 * (n₂ : ℝ) ^ 2)) *
          ((48 * Real.exp 2 * lam0 / ε - 1) ^ 2 + ((n₂ : ℝ) - 1)) ∧
      opNorm A ≤ max ((3 / 2) * γ) (ε / (4 * (n₂ : ℝ))) ∧
      (opNorm (M - 1) ≤ (4 / 3) * γ → ε ≤ (64 / 3) * Real.exp 2 * lam0 →
        opNorm A ≤ (ε / (4 * (n₂ : ℝ))) * (128 * Real.exp 2 * lam0 / (3 * ε) - 1)) := by
  have hn₂0 : (n₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn₂.ne'; intro γ A
  have hD_psd : (M - 1).PosSemidef := hM1
  have hM_symm : M.IsSymm := by
    simpa using (isHermitian_iff_isSymm.mp hD_psd.isHermitian).add isSymm_one
  have hD_tr_nn : 0 ≤ (M - 1).trace := hD_psd.trace_nonneg
  have hD_tr_le : (M - 1).trace ≤ (3 / 2) * γ := hD_psd.traceNorm_eq_trace_real ▸ htr
  have hA_tr : A.trace = (M - 1).trace - ε / 4 := trace_privPerturbMatrix hd hn₂ M ε
  have hA_frob : frobNormSq A =
      frobNormSq (M - 1) - (ε / (2 * (n₂ : ℝ))) * (M - 1).trace + ε ^ 2 / (16 * (n₂ : ℝ)) :=
    frobNormSq_privPerturbMatrix hd hn₂ hM_symm ε
  have hD_frob_le : frobNormSq (M - 1) ≤ (M - 1).trace ^ 2 :=
    frobNormSq_le_trace_sq_of_posSemidef hD_psd
  have hop_helper {B : ℝ} (hB : opNorm (M - 1) ≤ B) (hB_nn : 0 ≤ B) :
      opNorm A ≤ max (B - ε / (4 * (n₂ : ℝ))) (ε / (4 * (n₂ : ℝ))) := by
    have hSymmA := isSymm_privPerturbMatrix hM_symm n₂ ε; set c : ℝ := ε / (4 * (n₂ : ℝ))
    have hc_pos : 0 < c := by dsimp [c]; positivity
    refine opNorm_le_of_abs_dotProduct_mulVec_le hSymmA (le_max_of_le_right hc_pos.le) fun v ↦ ?_
    let w : EuclideanSpace ℝ (Fin d) := (projMatrix d n₂).toEuclideanLin v
    have hquad_A : v.ofLp ⬝ᵥ (A *ᵥ v.ofLp) = w.ofLp ⬝ᵥ ((M - 1) *ᵥ w.ofLp) - c * ‖v‖ ^ 2 := by
      dsimp [A, c]
      rw [privPerturbMatrix_def, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec,
        dotProduct_smul, smul_eq_mul]
      congr 1
      · change v.ofLp ⬝ᵥ (((projMatrix d n₂)ᵀ * (M - 1) * projMatrix d n₂) *ᵥ v.ofLp) = _
        rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
        rfl
      · rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    have hw_nn : 0 ≤ w.ofLp ⬝ᵥ ((M - 1) *ᵥ w.ofLp) := by
      simpa [star_trivial] using hD_psd.dotProduct_mulVec_nonneg w.ofLp
    have hw_ub : w.ofLp ⬝ᵥ ((M - 1) *ᵥ w.ofLp) ≤ B * ‖v‖ ^ 2 := by
      calc w.ofLp ⬝ᵥ ((M - 1) *ᵥ w.ofLp)
        _ ≤ |w.ofLp ⬝ᵥ ((M - 1) *ᵥ w.ofLp)| := le_abs_self _
        _ ≤ opNorm (M - 1) * ‖w‖ ^ 2 := abs_dotProduct_mulVec_le_opNorm_mul_norm_sq (M - 1) w
        _ ≤ B * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_right hB (sq_nonneg _)
        _ ≤ B * ‖v‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (norm_sq_projMatrix_toEuclideanLin_le hd v) hB_nn
    rw [hquad_A, abs_le]; have hmax1 : c ≤ max (B - c) c := le_max_right _ _
    have hmax2 : B - c ≤ max (B - c) c := le_max_left _ _
    refine ⟨?_, ?_⟩
    · have : -max (B - c) c * ‖v‖ ^ 2 ≤ -c * ‖v‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (neg_le_neg hmax1) (sq_nonneg _)
      linarith
    · have : (B - c) * ‖v‖ ^ 2 ≤ max (B - c) c * ‖v‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hmax2 (sq_nonneg _)
      linarith
  refine ⟨by linarith, ?_, ?_, ?_, ?_, ?_⟩
  · intro htr_d; rw [hA_tr]
    have h1 : (d : ℝ) * ε / (4 * (n₂ : ℝ)) - ε / 4 =
        -(((n₂ : ℝ) - (d : ℝ)) * ε / (4 * (n₂ : ℝ))) := by field_simp [hn₂0]; ring
    linarith
  · have h1 : (M - 1).trace ^ 2 ≤ (9 / 4) * γ ^ 2 := by
      have hsq := pow_le_pow_left₀ hD_tr_nn hD_tr_le 2; linarith
    have h2 : 0 ≤ (ε / (2 * (n₂ : ℝ))) * (M - 1).trace := by positivity
    have h3 : ε ^ 2 / (16 * (n₂ : ℝ)) = (n₂ : ℝ) * ε ^ 2 / (16 * (n₂ : ℝ) ^ 2) := by
      field_simp [hn₂0]
    linarith
  · set t : ℝ := (M - 1).trace
    set S : ℝ := (3 / 2) * γ; set c : ℝ := ε / (4 * (n₂ : ℝ))
    have hc_def : ε / (2 * (n₂ : ℝ)) = 2 * c := by dsimp [c]; ring
    have hc2_def : ε ^ 2 / (16 * (n₂ : ℝ)) = (n₂ : ℝ) * c ^ 2 := by
      dsimp [c]; field_simp [hn₂0]; ring
    have hS_ge_2c : 2 * c ≤ S := by
      have h1 : 2 * c = (ε / 2) / (n₂ : ℝ) := by dsimp [c]; ring
      have h2 : S = (12 * Real.exp 2 * lam0) / (n₂ : ℝ) := by dsimp [S, γ]; ring
      rw [h1, h2]; exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg n₂)
    have hquad_le : t ^ 2 - 2 * c * t ≤ S ^ 2 - 2 * c * S := by
      have hdiff : (S ^ 2 - 2 * c * S) - (t ^ 2 - 2 * c * t) = (S - t) * (S + t - 2 * c) := by ring
      have hnonneg : 0 ≤ (S - t) * (S + t - 2 * c) := mul_nonneg (by linarith) (by linarith)
      linarith
    have htarget : S ^ 2 - 2 * c * S + (n₂ : ℝ) * c ^ 2 = (ε ^ 2 / (16 * (n₂ : ℝ) ^ 2)) *
          ((48 * Real.exp 2 * lam0 / ε - 1) ^ 2 + ((n₂ : ℝ) - 1)) := by
      dsimp [S, γ, c]; field_simp [hn₂0, hε.ne']; ring
    calc frobNormSq A
      _ ≤ t ^ 2 - 2 * c * t + (n₂ : ℝ) * c ^ 2 := by rw [hA_frob, hc_def, hc2_def]; linarith
      _ ≤ S ^ 2 - 2 * c * S + (n₂ : ℝ) * c ^ 2 := by linarith
      _ = _ := htarget
  · have hB : opNorm (M - 1) ≤ (3 / 2) * γ := (opNorm_le_traceNorm (M - 1)).trans htr
    have hγ_nn : 0 ≤ (3 / 2) * γ := by dsimp [γ]; positivity
    refine (hop_helper hB hγ_nn).trans (max_le ?_ (le_max_right _ _))
    exact (sub_le_self _ (by positivity)).trans (le_max_left _ _)
  · intro hop_D hε64
    have hγ_nn : 0 ≤ (4 / 3) * γ := by dsimp [γ]; positivity
    refine (hop_helper hop_D hγ_nn).trans ?_
    set c : ℝ := ε / (4 * (n₂ : ℝ))
    have hc_le : c ≤ (4 / 3) * γ - c := by
      have h1 : 2 * c = (ε / 2) / (n₂ : ℝ) := by dsimp [c]; ring
      have h2 : (4 / 3) * γ = ((32 / 3) * Real.exp 2 * lam0) / (n₂ : ℝ) := by dsimp [γ]; ring
      have h3 : 2 * c ≤ (4 / 3) * γ := by
        rw [h1, h2]; exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg n₂)
      linarith
    have htarget_eq : (4 / 3) * γ - c = c * (128 * Real.exp 2 * lam0 / (3 * ε) - 1) := by
      dsimp [c, γ]; field_simp [hn₂0, hε.ne']; ring
    rw [← htarget_eq]; exact max_le le_rfl hc_le
/-- Pure real-algebraic helper for `matrix_bounds_supp`. -/
private theorem matrix_bounds_supp_aux {trA frobA opA ε L lam0 C₂ n2 : ℝ}
    (hn2 : 0 < n2) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hlam0 : 1 ≤ lam0)
    (hL : 1 ≤ L) (hC₂ : 2304 * Real.exp 4 ≤ C₂) (hn2_bound : C₂ * (lam0 * L) / ε ≤ n2)
    (hop_pos : 0 < opA) (hfrob_pos : 0 < frobA)
    (htrA : trA ≤ (3 / 2) * (8 * Real.exp 2 * lam0 / n2) - ε / 4) (hfrobA : frobA ≤
      (ε ^ 2 / (16 * n2 ^ 2)) * ((48 * Real.exp 2 * lam0 / ε - 1) ^ 2 + (n2 - 1)))
    (hopA : opA ≤ max ((3 / 2) * (8 * Real.exp 2 * lam0 / n2)) (ε / (4 * n2))) :
    (3 * C₂ / (256 * Real.exp 2)) * L ≤ min (-trA / opA) (trA ^ 2 / frobA) := by
  have hexp2_ge3 : 3 ≤ Real.exp 2 := by have h := Real.add_one_le_exp 2; linarith
  have hexp2_ge1 : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
  have hexp2_sq : Real.exp 2 ^ 2 = Real.exp 4 := by rw [sq, ← Real.exp_add]; norm_num
  have hC₂_pos : 0 < C₂ := by have := Real.exp_pos 4; linarith
  have hn2_0 : n2 ≠ 0 := hn2.ne'
  have hn2_mul : C₂ * (lam0 * L) ≤ n2 * ε := (div_le_iff₀ hε0).mp hn2_bound
  have h120 : 120 * Real.exp 2 ≤ C₂ := by
    have : 120 * Real.exp 2 ≤ 2304 * Real.exp 4 := by rw [← hexp2_sq]; nlinarith
    linarith
  have h120_mul : 120 * Real.exp 2 * lam0 ≤ n2 * ε := by
    have h1 : 120 * Real.exp 2 * lam0 ≤ C₂ * (lam0 * L) := by
      calc 120 * Real.exp 2 * lam0
        _ ≤ C₂ * lam0 := mul_le_mul_of_nonneg_right h120 (by linarith)
        _ ≤ C₂ * (lam0 * L) := mul_le_mul_of_nonneg_left (by nlinarith) hC₂_pos.le
    exact h1.trans hn2_mul
  have h96_mul : 96 * Real.exp 2 * lam0 ≤ n2 * ε := by
    have : 0 ≤ Real.exp 2 * lam0 := by positivity
    linarith
  have hn2_ge_96 : 96 * Real.exp 2 * lam0 / ε ≤ n2 := (div_le_iff₀ hε0).mpr h96_mul
  have hγ_le_eps10 : (3 / 2) * (8 * Real.exp 2 * lam0 / n2) ≤ ε / 10 := by
    have h1 : 12 * Real.exp 2 * lam0 / n2 ≤ ε / 10 := by rw [div_le_iff₀ hn2]; linarith
    have h2 : (3 / 2) * (8 * Real.exp 2 * lam0 / n2) = 12 * Real.exp 2 * lam0 / n2 := by ring
    linarith
  have hγ_le_eps : (3 / 2) * (8 * Real.exp 2 * lam0 / n2) ≤ ε / 8 := by linarith
  have hneg_tr_lb : (9 / 64) * ε ≤ -trA := by linarith
  refine le_min ?_ ?_
  · have hop_ub : opA ≤ 12 * Real.exp 2 * lam0 / n2 := by
      refine hopA.trans (max_le (le_of_eq (by ring)) ?_)
      rw [show ε / (4 * n2) = (ε / 4) / n2 by rw [div_div]]
      exact div_le_div_of_nonneg_right (by nlinarith) hn2.le
    have h1 : ((9 / 64) * ε) / (12 * Real.exp 2 * lam0 / n2) ≤ -trA / opA :=
      div_le_div₀ (by linarith) hneg_tr_lb hop_pos hop_ub
    have h2 : ((9 / 64) * ε) / (12 * Real.exp 2 * lam0 / n2) =
        (3 * (n2 * ε)) / (256 * Real.exp 2 * lam0) := by field_simp [hn2_0]; ring
    rw [h2] at h1
    have h3 : (3 * (C₂ * (lam0 * L))) / (256 * Real.exp 2 * lam0) ≤
        (3 * (n2 * ε)) / (256 * Real.exp 2 * lam0) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have h3_eq : (3 * (C₂ * (lam0 * L))) / (256 * Real.exp 2 * lam0) =
        (3 * C₂ / (256 * Real.exp 2)) * L := by
      have hlam_ne : lam0 ≠ 0 := by linarith
      have hexp_ne : Real.exp 2 ≠ 0 := (Real.exp_pos 2).ne'
      field_simp [hlam_ne, hexp_ne]
    rw [h3_eq] at h3
    exact h3.trans h1
  · have hnum_lb2 : (ε ^ 2 / (16 * n2 ^ 2)) * (n2 / 2) ^ 2 ≤ trA ^ 2 := by
      have hnum_lb : (ε / 4 - (3 / 2) * (8 * Real.exp 2 * lam0 / n2)) ^ 2 ≤ trA ^ 2 := by
        simpa using pow_le_pow_left₀ (by linarith)
          (by linarith : ε / 4 - (3 / 2) * (8 * Real.exp 2 * lam0 / n2) ≤ -trA) 2
      have h1 : ε / 4 - (3 / 2) * (8 * Real.exp 2 * lam0 / n2) =
          (ε / (4 * n2)) * (n2 - 48 * Real.exp 2 * lam0 / ε) := by
        field_simp [hn2_0, hε0.ne']; ring
      have h48_half : 48 * Real.exp 2 * lam0 / ε = (96 * Real.exp 2 * lam0 / ε) / 2 := by ring
      have h2 : n2 / 2 ≤ n2 - 48 * Real.exp 2 * lam0 / ε := by linarith
      have h3 : ((ε / (4 * n2)) * (n2 / 2)) ^ 2 ≤
          (ε / 4 - (3 / 2) * (8 * Real.exp 2 * lam0 / n2)) ^ 2 := by
        rw [h1]
        exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left h2 (by positivity)) 2
      have h4 : ((ε / (4 * n2)) * (n2 / 2)) ^ 2 = (ε ^ 2 / (16 * n2 ^ 2)) * (n2 / 2) ^ 2 := by
        ring
      linarith
    have h48_ge1 : 1 ≤ 48 * Real.exp 2 * lam0 / ε := by rw [le_div_iff₀ hε0]; nlinarith
    have hdenom_ub : frobA ≤
        (ε ^ 2 / (16 * n2 ^ 2)) * ((48 * Real.exp 2 * lam0 / ε) ^ 2 + n2) := by
      refine hfrobA.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)); nlinarith
    have hratio1 : (n2 / 2) ^ 2 / ((48 * Real.exp 2 * lam0 / ε) ^ 2 + n2) ≤ trA ^ 2 / frobA := by
      have hfac_pos : 0 < ε ^ 2 / (16 * n2 ^ 2) := by positivity
      have hrew : (n2 / 2) ^ 2 / ((48 * Real.exp 2 * lam0 / ε) ^ 2 + n2) =
          ((ε ^ 2 / (16 * n2 ^ 2)) * (n2 / 2) ^ 2) /
            ((ε ^ 2 / (16 * n2 ^ 2)) * ((48 * Real.exp 2 * lam0 / ε) ^ 2 + n2)) := by
        rw [mul_div_mul_left _ _ hfac_pos.ne']
      rw [hrew]; exact div_le_div₀ (by positivity) hnum_lb2 hfrob_pos hdenom_ub
    have hterm1 : 48 * Real.exp 2 * lam0 / ε ≤ (48 * Real.exp 2 / (C₂ * L)) * n2 := by
      have h1 : lam0 / ε ≤ n2 / (C₂ * L) := by rw [div_le_div_iff₀ hε0 (by positivity)]; linarith
      calc 48 * Real.exp 2 * lam0 / ε
        _ = 48 * Real.exp 2 * (lam0 / ε) := by ring
        _ ≤ 48 * Real.exp 2 * (n2 / (C₂ * L)) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (48 * Real.exp 2 / (C₂ * L)) * n2 := by ring
    have hterm1_sq : (48 * Real.exp 2 * lam0 / ε) ^ 2 ≤
        ((48 * Real.exp 2 / C₂) ^ 2 / L) * n2 ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hterm1 2
      have hlog_sq : L ≤ L ^ 2 := by nlinarith
      calc (48 * Real.exp 2 * lam0 / ε) ^ 2
        _ ≤ ((48 * Real.exp 2 / (C₂ * L)) * n2) ^ 2 := hsq
        _ = ((48 * Real.exp 2 / C₂) ^ 2 / L ^ 2) * n2 ^ 2 := by ring
        _ ≤ ((48 * Real.exp 2 / C₂) ^ 2 / L) * n2 ^ 2 := mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_left (by positivity) (by positivity) hlog_sq) (sq_nonneg _)
    have hterm2 : n2 ≤ ((1 / C₂) / L) * n2 ^ 2 := by
      have hn2_ge_C₂ : C₂ * L ≤ n2 := by
        have h1 : (C₂ * L) * ε ≤ C₂ * (lam0 * L) := by
          have : (C₂ * L) * 1 ≤ (C₂ * L) * lam0 := mul_le_mul_of_nonneg_left hlam0 (by positivity)
          have : (C₂ * L) * ε ≤ (C₂ * L) * 1 := mul_le_mul_of_nonneg_left hε1 (by positivity)
          linarith
        exact le_of_mul_le_mul_right (h1.trans hn2_mul) hε0
      have hmul_n2 : C₂ * L * n2 ≤ n2 ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_right hn2_ge_C₂ hn2.le
      rw [div_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
    have hcoeff : (48 * Real.exp 2 / C₂) ^ 2 + 1 / C₂ ≤ 2 / C₂ := by
      have h1 : (48 * Real.exp 2) ^ 2 = 2304 * Real.exp 4 := by rw [mul_pow, hexp2_sq]; norm_num
      rw [div_pow, h1]
      have h2 : 2304 * Real.exp 4 / C₂ ^ 2 ≤ 1 / C₂ := by
        rw [div_le_div_iff₀ (by positivity) hC₂_pos]
        have : 2304 * Real.exp 4 * C₂ ≤ C₂ * C₂ := mul_le_mul_of_nonneg_right hC₂ hC₂_pos.le
        linarith [sq C₂]
      have htwo : 1 / C₂ + 1 / C₂ = 2 / C₂ := by ring
      linarith
    have hdenom_n2 : (48 * Real.exp 2 * lam0 / ε) ^ 2 + n2 ≤ (2 / (C₂ * L)) * n2 ^ 2 := by
      have hadd := add_le_add hterm1_sq hterm2
      have hsum : ((48 * Real.exp 2 / C₂) ^ 2 / L) * n2 ^ 2 + ((1 / C₂) / L) * n2 ^ 2 =
          (((48 * Real.exp 2 / C₂) ^ 2 + 1 / C₂) / L) * n2 ^ 2 := by ring
      rw [hsum] at hadd
      have hle2 : (((48 * Real.exp 2 / C₂) ^ 2 + 1 / C₂) / L) * n2 ^ 2 ≤
          ((2 / C₂) / L) * n2 ^ 2 :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hcoeff (by linarith)) (sq_nonneg _)
      have hdiv : ((2 / C₂) / L) * n2 ^ 2 = (2 / (C₂ * L)) * n2 ^ 2 := by rw [div_div]
      exact hadd.trans (hle2.trans_eq hdiv)
    have hratio2 : (C₂ / 8) * L ≤ (n2 / 2) ^ 2 / ((48 * Real.exp 2 * lam0 / ε) ^ 2 + n2) := by
      have hEq : (C₂ / 8) * L = (n2 / 2) ^ 2 / ((2 / (C₂ * L)) * n2 ^ 2) := by
        have hlog_ne : L ≠ 0 := by linarith
        field_simp [hn2_0, hC₂_pos.ne', hlog_ne]; ring
      rw [hEq]; exact div_le_div_of_nonneg_left (by positivity) (by positivity) hdenom_n2
    have hratio3 : (3 * C₂ / (256 * Real.exp 2)) * L ≤ (C₂ / 8) * L := by
      refine mul_le_mul_of_nonneg_right ?_ (by linarith)
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : C₂ * 1 ≤ C₂ * Real.exp 2 := mul_le_mul_of_nonneg_left hexp2_ge1 hC₂_pos.le; linarith
    exact hratio3.trans (hratio2.trans hratio1)
/-- Hanson–Wright ratio lower bound for `A = privPerturbMatrix M n₂ ε` under the sample
complexity bound `n₂ ≥ C₂ * lam0 * log (1 / δ) / ε` with `C₂ ≥ 2304 * exp 4`. -/
theorem matrix_bounds_supp {d n₂ : ℕ} (hd : d ≤ n₂) (hn₂ : 0 < n₂)
    {M : Matrix (Fin d) (Fin d) ℝ} (hM1 : loewnerLE 1 M)
    {ε δ lam0 C₂ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hlam0 : 1 ≤ lam0)
    (hlog : 1 ≤ Real.log (1 / δ)) (hC₂ : 2304 * Real.exp 4 ≤ C₂)
    (hn₂_bound : C₂ * (lam0 * Real.log (1 / δ)) / ε ≤ (n₂ : ℝ))
    (htr : (M - 1).traceNorm ≤ (3 / 2) * (8 * Real.exp 2 * lam0 / (n₂ : ℝ))) :
    let A : Matrix (Fin n₂) (Fin n₂) ℝ := privPerturbMatrix M n₂ ε
    (3 * C₂ / (256 * Real.exp 2)) * Real.log (1 / δ) ≤
      min (-A.trace / opNorm A) (A.trace ^ 2 / frobNormSq A) := by
  intro A; have hexp2_ge1 : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
  have hexp2_sq : Real.exp 2 ^ 2 = Real.exp 4 := by rw [sq, ← Real.exp_add]; norm_num
  have hεlam0 : ε ≤ 24 * Real.exp 2 * lam0 := by nlinarith
  have hmb := matrix_bounds hd hn₂ hM1 hε0 (by linarith) hεlam0 htr; dsimp only at hmb
  rcases hmb with ⟨htrA, -, -, hfrobA, hopA, -⟩
  have hC₂_pos : 0 < C₂ := by have := Real.exp_pos 4; linarith
  have hn₂_rpos : (0 : ℝ) < (n₂ : ℝ) := Nat.cast_pos.mpr hn₂
  have h96 : 96 * Real.exp 2 ≤ C₂ := by
    have : (3 : ℝ) ≤ Real.exp 2 := by have := Real.add_one_le_exp 2; linarith
    have : 96 * Real.exp 2 ≤ 2304 * Real.exp 4 := by rw [← hexp2_sq]; nlinarith
    linarith
  have h96_bound : 96 * Real.exp 2 * lam0 / ε ≤ (n₂ : ℝ) := by
    have h1 : 96 * Real.exp 2 * lam0 ≤ C₂ * (lam0 * Real.log (1 / δ)) := by
      calc 96 * Real.exp 2 * lam0 ≤ C₂ * lam0 := mul_le_mul_of_nonneg_right h96 (by linarith)
        _ ≤ C₂ * (lam0 * Real.log (1 / δ)) :=
          mul_le_mul_of_nonneg_left (by nlinarith) hC₂_pos.le
    exact (div_le_div_of_nonneg_right h1 hε0.le).trans hn₂_bound
  have h96_mul : 96 * Real.exp 2 * lam0 ≤ (n₂ : ℝ) * ε := (div_le_iff₀ hε0).mp h96_bound
  have hγ_le_eps : (3 / 2) * (8 * Real.exp 2 * lam0 / (n₂ : ℝ)) ≤ ε / 8 := by
    rw [show (3 / 2 : ℝ) * (8 * Real.exp 2 * lam0 / (n₂ : ℝ)) =
        12 * Real.exp 2 * lam0 / (n₂ : ℝ) by ring, div_le_iff₀ hn₂_rpos]
    linarith
  have htr_neg : A.trace < 0 := by linarith
  have hA_ne : A ≠ 0 := fun h0 ↦ by rw [h0, trace_zero] at htr_neg; exact lt_irrefl 0 htr_neg
  have hop_pos : 0 < opNorm A := by
    rw [opNorm_def]; refine norm_pos_iff.mpr fun h0 ↦ hA_ne <| Matrix.ext fun i j ↦ ?_
    have h0' := congrFun (congrArg (fun (L : EuclideanSpace ℝ (Fin n₂) →L[ℝ] _) ↦
      (L (EuclideanSpace.single j 1)).ofLp) h0) i
    change (A.toEuclideanLin (EuclideanSpace.single j 1)).ofLp i = 0 at h0'
    rw [toLpLin_apply] at h0'
    simpa [mulVec_single] using h0'
  have hfrob_pos : 0 < frobNormSq A := by
    by_contra! hle
    have h0 := le_antisymm hle (frobNormSq_nonneg A); rw [frobNormSq_eq_sum_sq] at h0
    exact hA_ne (Matrix.ext fun i j ↦ sq_eq_zero_iff.mp <|
      (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ sq_nonneg (A i b)).mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
          Finset.sum_nonneg fun b _ ↦ sq_nonneg (A a b)).mp h0 i (Finset.mem_univ i))
        j (Finset.mem_univ j))
  exact matrix_bounds_supp_aux hn₂_rpos hε0 hε1 hlam0 hlog hC₂ hn₂_bound
    hop_pos hfrob_pos htrA hfrobA hopA
/-- Determinant and quadratic-form log-density ratio bound under trace-norm and quadratic bounds. -/
theorem priv_anal_multi1_suff_cond_log_ratio {d n₂ : ℕ} (hdn : d + 2 ≤ n₂)
    {M M' : Matrix (Fin d) (Fin d) ℝ} (hM' : M'.PosDef) {ε γ : ℝ} (hγ0 : 0 ≤ γ) (hγε : γ ≤ ε / 4)
    (hε1 : ε ≤ 1) (htrM' : (M' - 1).traceNorm ≤ (1 + 2 * γ) * γ)
    {s : EuclideanSpace ℝ (Fin d)} (hs_norm : ‖s‖ ^ 2 < 1)
    (hsM_half : s.ofLp ⬝ᵥ (M *ᵥ s.ofLp) ≤ 1 / 2)
    (hsM_diff : s.ofLp ⬝ᵥ ((M - 1) *ᵥ s.ofLp) ≤ ε / (4 * (n₂ : ℝ))) :
    (1 / 2 : ℝ) * Real.log M'.det ≤ (3 / 4) * γ ∧
      ((n₂ : ℝ) - (d : ℝ) - 2) / 2 *
          Real.log ((1 - ‖s‖ ^ 2) / (1 - s.ofLp ⬝ᵥ (M *ᵥ s.ofLp))) ≤ ε / 4 ∧
      (1 / 2 : ℝ) * Real.log M'.det +
          ((n₂ : ℝ) - (d : ℝ) - 2) / 2 *
            Real.log ((1 - ‖s‖ ^ 2) / (1 - s.ofLp ⬝ᵥ (M *ᵥ s.ofLp))) ≤ ε / 2 := by
  have hε0 : 0 ≤ ε := by linarith
  have hγ_quarter : γ ≤ 1 / 4 := by linarith
  have h12γ : (1 + 2 * γ) * γ ≤ (3 / 2) * γ := by nlinarith
  have hfirst : (1 / 2 : ℝ) * Real.log M'.det ≤ (3 / 4) * γ := by
    by_cases hd0 : d = 0
    · subst hd0; have hdet1 : M'.det = 1 := by simp
      rw [hdet1, Real.log_one, mul_zero]; positivity
    · have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)
      have hdet_pos : 0 < M'.det := hM'.det_pos
      have hamgm : M'.det ≤ (M'.trace / (d : ℝ)) ^ d := by
        simpa [Fintype.card_fin] using det_le_trace_div_card_pow_of_posDef hM'
      have htr_pos : 0 < M'.trace / (d : ℝ) := by
        by_contra! hle
        have hpow_le : (M'.trace / (d : ℝ)) ^ d ≤ 0 := by
          have htr_nn : 0 ≤ M'.trace := Finset.sum_nonneg fun i _ ↦ (hM'.diag_pos (i := i)).le
          have hzero : M'.trace / (d : ℝ) = 0 := le_antisymm hle (div_nonneg htr_nn hd_pos.le)
          rw [hzero, zero_pow hd0]
        linarith
      have htr_sub : M'.trace - (d : ℝ) ≤ (3 / 2) * γ := by
        have h1 : (M' - 1).trace = M'.trace - (d : ℝ) := by
          rw [trace_sub, trace_one, Fintype.card_fin]
        have h2 : (M' - 1).trace ≤ (M' - 1).traceNorm := trace_le_traceNorm (M' - 1); linarith
      have hlog_det : Real.log M'.det ≤ (d : ℝ) * (M'.trace / (d : ℝ) - 1) := by
        calc Real.log M'.det
          _ ≤ Real.log ((M'.trace / (d : ℝ)) ^ d) := Real.log_le_log hdet_pos hamgm
          _ = (d : ℝ) * Real.log (M'.trace / (d : ℝ)) := Real.log_pow _ d
          _ ≤ (d : ℝ) * (M'.trace / (d : ℝ) - 1) :=
            mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos htr_pos) hd_pos.le
      have hsimp : (d : ℝ) * (M'.trace / (d : ℝ) - 1) = M'.trace - (d : ℝ) := by
        field_simp [hd_pos.ne']
      rw [hsimp] at hlog_det; linarith
  have hsecond : ((n₂ : ℝ) - (d : ℝ) - 2) / 2 *
      Real.log ((1 - ‖s‖ ^ 2) / (1 - s.ofLp ⬝ᵥ (M *ᵥ s.ofLp))) ≤ ε / 4 := by
    have hn₂_pos : 0 < (n₂ : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcoeff_nn : 0 ≤ ((n₂ : ℝ) - (d : ℝ) - 2) / 2 := by
      have : (d : ℝ) + 2 ≤ (n₂ : ℝ) := by exact_mod_cast hdn
      linarith
    have hcoeff_le : ((n₂ : ℝ) - (d : ℝ) - 2) / 2 ≤ (n₂ : ℝ) / 2 := by
      have : 0 ≤ (d : ℝ) := Nat.cast_nonneg d; linarith
    have hnum_pos : 0 < 1 - ‖s‖ ^ 2 := by linarith
    have hdenom_half : 1 / 2 ≤ 1 - s.ofLp ⬝ᵥ (M *ᵥ s.ofLp) := by linarith
    have hdenom_pos : 0 < 1 - s.ofLp ⬝ᵥ (M *ᵥ s.ofLp) := by linarith
    have hlog_le : Real.log ((1 - ‖s‖ ^ 2) / (1 - s.ofLp ⬝ᵥ (M *ᵥ s.ofLp))) ≤
        (s.ofLp ⬝ᵥ ((M - 1) *ᵥ s.ofLp)) / (1 - s.ofLp ⬝ᵥ (M *ᵥ s.ofLp)) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hnum_pos hdenom_pos)
      have h2 : (1 - ‖s‖ ^ 2) / (1 - s.ofLp ⬝ᵥ (M *ᵥ s.ofLp)) - 1 =
          (s.ofLp ⬝ᵥ ((M - 1) *ᵥ s.ofLp)) / (1 - s.ofLp ⬝ᵥ (M *ᵥ s.ofLp)) := by
        have hnorm_eq : ‖s‖ ^ 2 = s.ofLp ⬝ᵥ s.ofLp := by
          rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
        have hsub_eq : s.ofLp ⬝ᵥ ((M - 1) *ᵥ s.ofLp) = s.ofLp ⬝ᵥ (M *ᵥ s.ofLp) - ‖s‖ ^ 2 := by
          rw [sub_mulVec, dotProduct_sub, one_mulVec, hnorm_eq]
        rw [hsub_eq, div_sub_one hdenom_pos.ne']; ring
      rwa [h2] at h1
    have hquot_ub : (s.ofLp ⬝ᵥ ((M - 1) *ᵥ s.ofLp)) / (1 - s.ofLp ⬝ᵥ (M *ᵥ s.ofLp)) ≤
        ε / (2 * (n₂ : ℝ)) := by
      rw [div_le_iff₀ hdenom_pos]
      have h1 := mul_le_mul_of_nonneg_left hdenom_half (by positivity : 0 ≤ ε / (2 * (n₂ : ℝ)))
      have h2 : (ε / (2 * (n₂ : ℝ))) * (1 / 2) = ε / (4 * (n₂ : ℝ)) := by ring
      linarith
    calc ((n₂ : ℝ) - (d : ℝ) - 2) / 2 *
          Real.log ((1 - ‖s‖ ^ 2) / (1 - s.ofLp ⬝ᵥ (M *ᵥ s.ofLp)))
      _ ≤ ((n₂ : ℝ) - (d : ℝ) - 2) / 2 * (ε / (2 * (n₂ : ℝ))) :=
        mul_le_mul_of_nonneg_left (hlog_le.trans hquot_ub) hcoeff_nn
      _ ≤ ((n₂ : ℝ) / 2) * (ε / (2 * (n₂ : ℝ))) :=
        mul_le_mul_of_nonneg_right hcoeff_le (by positivity)
      _ = ε / 4 := by field_simp [hn₂_pos.ne']; ring
  exact ⟨hfirst, hsecond, by linarith⟩
end MatrixBounds
end Papers.arxiv_2503_01766
end
