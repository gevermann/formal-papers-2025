module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jia-Mian Li, Jian-Yi Chen, Bing-Zhao Li, "A
   novel STAP algorithm via volume cross-correlation function on the Grassmann manifold",
   arXiv:2501.03255 (v1), https://arxiv.org/abs/2501.03255. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_03255.BrauerScreening
public import Papers.arxiv_2501_03255.GrassmannVCF
public import Papers.arxiv_2501_03255.SignalModel
public import Papers.arxiv_2501_03255.ToeplitzBurg
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# BGVCF-STAP Covariance Estimation, End-to-End Algorithm, and Non-Vacuity

This module formalizes Section 3.3 covariance estimation, Algorithm 1 (the end-to-end BGVCF-STAP
pipeline), the `4 × 4` errata bridges, and a joint intended-domain non-vacuity theorem on an
`M = 2, N = 2` (`MN = 4`) airborne ULA STAP radar configuration from `arXiv:2501.03255v1`, all
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2501_03255.euclideanMatrixDistSq`,
  `Papers.arxiv_2501_03255.weightedEuclideanMean`,
  `Papers.arxiv_2501_03255.weightedEuclideanObjective`: Frobenius squared distance, exact trace
  identity, weighted Euclidean Fréchet mean, strict uniqueness as global minimizer, span inclusion,
  and THPD cone preservation.
* `Papers.arxiv_2501_03255.sortedEigenvalues`,
  `Papers.arxiv_2501_03255.sortedEigenvectorUnitary`,
  `Papers.arxiv_2501_03255.sortedEigenvalueDiag`,
  `Papers.arxiv_2501_03255.topEigenvectorMatrix`,
  `Papers.arxiv_2501_03255.topEigenvalueDiag`,
  `Papers.arxiv_2501_03255.thpdGrassmannPoint`,
  `Papers.arxiv_2501_03255.thpdGrassmannDist`: spectral decomposition of Hermitian and THPD
  matrices ordered from largest to smallest eigenvalue, top-$s$ orthonormal eigenvector extraction,
  Grassmannian embedding, and exact Grassmann VCF / $2s$-volume / principal-angle identities.
* `Papers.arxiv_2501_03255.gradientStepMatrix`,
  `Papers.arxiv_2501_03255.reconstructFullCov`,
  `Papers.arxiv_2501_03255.reconstructSubspaceCov`,
  `Papers.arxiv_2501_03255.reconstructGrassmannCov`,
  `Papers.arxiv_2501_03255.bgvcfStapWeight`,
  `Papers.arxiv_2501_03255.bgvcfStapOutput`: gradient step update, full-rank and subspace
  covariance reconstruction, canonical positive-definite Grassmann completion preserving the top-$s$
  subspace, and end-to-end BGVCF-STAP MVDR filter assembly.
* `Papers.arxiv_2501_03255.not_posDef_printedMultToeplitz_four_witness`,
  `Papers.arxiv_2501_03255.isTHPD_errata2THPDMatrix`,
  `Papers.arxiv_2501_03255.bgvcf_stap_intended_domain_nonvacuity`: `4 × 4` errata bridges and
  joint `M = 2, N = 2` intended-domain non-vacuity theorem exercising every stage of Algorithm 1.

## Source correspondence

* `arXiv:2501.03255v1`, Section 3.3, Eqs. (26)–(28): `euclideanMatrixDistSq`,
  `euclideanMatrixDistSq_eq_re_trace`, `trace_sub_mul_conjTranspose_sub`, `weightedEuclideanMean`,
  `weightedEuclideanObjective`, `weightedEuclideanObjective_eq_min_add_distSq`,
  `weightedEuclideanMean_mem_span`, `weightedEuclideanMean_isUniqueGlobalMin`,
  `isTHPD_weightedEuclideanMean`.
* `arXiv:2501.03255v1`, Section 3.3, Eqs. (29)–(33): `sortedEigenvalues`,
  `sortedEigenvectorUnitary`, `sortedEigenvalueDiag`,
  `eq_sortedEigenvectorUnitary_mul_diag_mul_conjTranspose`, `topEigenvectorMatrix`,
  `topEigenvalueDiag`, `topEigenvectorMatrix_conjTranspose_mul_self`,
  `matrixVol_topEigenvectorMatrix`, `mul_topEigenvectorMatrix_eq`, `thpdGrassmannPoint`,
  `thpdGrassmannDist`, `thpdGrassmannDist_eq_grassmannVCF`, `thpdGrassmannDist_eq_matrixVol`,
  `thpdGrassmannDist_eq_prod_sin_principalAngles`.
* `arXiv:2501.03255v1`, Algorithm 1 (`\label{algorithm1}`, Steps 1–9): `gradientStepMatrix`,
  `reconstructFullCov`, `reconstructSubspaceCov`, `reconstructGrassmannCov`, `bgvcfStapWeight`,
  `bgvcfStapOutput`, and `bgvcf_stap_intended_domain_nonvacuity`.

## Formalization Notes

* Bridges the `3 × 3` multiplicative-lag counterexample in `ToeplitzBurg.lean` (from Section 3.1,
  Eq. (21)) to the `4 × 4` (`M = 2, N = 2`) ambient STAP dimension in
  `not_posDef_printedMultToeplitz_four_witness`, and links the `4 × 4` dominant-eigenvector
  counterexample for Section 3.3 Eq. (32) (`errata2THPDMatrix`) directly to `IsTHPD` in
  `isTHPD_errata2THPDMatrix`.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_03255

open Module Matrix Set Topology
open scoped BigOperators ComplexOrder ComplexConjugate Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. Euclidean Frobenius Distance and Weighted Fréchet Mean -/

/-- Squared Euclidean (Frobenius) distance $d_E^2(A, B) = \|A - B\|_F^2$ between complex
$K \times K$ matrices. -/
def euclideanMatrixDistSq {K : ℕ} (A B : Matrix (Fin K) (Fin K) ℂ) : ℝ :=
  ‖A - B‖ ^ 2

/-- Definitional expansion of `euclideanMatrixDistSq`. -/
theorem euclideanMatrixDistSq_def {K : ℕ} (A B : Matrix (Fin K) (Fin K) ℂ) :
    euclideanMatrixDistSq A B = ‖A - B‖ ^ 2 := by
  unfold euclideanMatrixDistSq; rfl

/-- `euclideanMatrixDistSq` is always nonnegative. -/
theorem euclideanMatrixDistSq_nonneg {K : ℕ} (A B : Matrix (Fin K) (Fin K) ℂ) :
    0 ≤ euclideanMatrixDistSq A B :=
  sq_nonneg _

/-- `euclideanMatrixDistSq A B = 0` if and only if `A = B`. -/
@[simp, grind =]
theorem euclideanMatrixDistSq_eq_zero_iff {K : ℕ} (A B : Matrix (Fin K) (Fin K) ℂ) :
    euclideanMatrixDistSq A B = 0 ↔ A = B := by
  rw [euclideanMatrixDistSq_def, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]

/-- Trace formula for the squared Euclidean distance: the trace of `(Rq - R) * (Rq - R)ᴴ` equals
the complex cast of `euclideanMatrixDistSq Rq R`. -/
theorem trace_sub_mul_conjTranspose_sub {K : ℕ} (Rq R : Matrix (Fin K) (Fin K) ℂ) :
    ((Rq - R) * (Rq - R)ᴴ).trace = (euclideanMatrixDistSq Rq R : ℂ) := by
  have hnorm : ((‖(Rq - R)ᴴ‖ ^ 2 : ℝ) : ℂ) = (((Rq - R)ᴴ)ᴴ * (Rq - R)ᴴ).trace := by
    rw [← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  rw [Matrix.frobenius_norm_conjTranspose, Matrix.conjTranspose_conjTranspose] at hnorm
  simpa [euclideanMatrixDistSq_def] using hnorm.symm

/-- Real-part trace identity $d_E^2(\mathbf{R}_q, \mathbf{R}) =
\mathrm{Re}\,\mathrm{Tr}((\mathbf{R}_q - \mathbf{R})(\mathbf{R}_q - \mathbf{R})^{\mathrm{H}})$. -/
theorem euclideanMatrixDistSq_eq_re_trace {K : ℕ} (Rq R : Matrix (Fin K) (Fin K) ℂ) :
    euclideanMatrixDistSq Rq R = ((Rq - R) * (Rq - R)ᴴ).trace.re := by
  rw [trace_sub_mul_conjTranspose_sub, Complex.ofReal_re]

/-- Weighted Euclidean Fréchet mean $\sum_q w_q \mathbf{R}_q$ of complex $K \times K$ matrices. -/
def weightedEuclideanMean {K Q : ℕ} (w : Fin Q → ℝ)
    (Rq : Fin Q → Matrix (Fin K) (Fin K) ℂ) : Matrix (Fin K) (Fin K) ℂ :=
  ∑ q : Fin Q, (w q : ℂ) • Rq q

/-- Definitional expansion of `weightedEuclideanMean`. -/
theorem weightedEuclideanMean_def {K Q : ℕ} (w : Fin Q → ℝ)
    (Rq : Fin Q → Matrix (Fin K) (Fin K) ℂ) :
    weightedEuclideanMean w Rq = ∑ q : Fin Q, (w q : ℂ) • Rq q := by
  unfold weightedEuclideanMean; rfl

/-- Real-scalar form of `weightedEuclideanMean`. -/
theorem weightedEuclideanMean_eq_real_smul {K Q : ℕ} (w : Fin Q → ℝ)
    (Rq : Fin Q → Matrix (Fin K) (Fin K) ℂ) :
    weightedEuclideanMean w Rq = ∑ q : Fin Q, w q • Rq q := by
  rw [weightedEuclideanMean_def]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  ext i j
  simp [Complex.real_smul]

/-- Weighted Euclidean objective $\sum_q w_q \|\mathbf{R}_q - \mathbf{R}\|_F^2$. -/
def weightedEuclideanObjective {K Q : ℕ} (w : Fin Q → ℝ)
    (Rq : Fin Q → Matrix (Fin K) (Fin K) ℂ) (R : Matrix (Fin K) (Fin K) ℂ) : ℝ :=
  ∑ q : Fin Q, w q * euclideanMatrixDistSq (Rq q) R

/-- Definitional expansion of `weightedEuclideanObjective`. -/
theorem weightedEuclideanObjective_def {K Q : ℕ} (w : Fin Q → ℝ)
    (Rq : Fin Q → Matrix (Fin K) (Fin K) ℂ) (R : Matrix (Fin K) (Fin K) ℂ) :
    weightedEuclideanObjective w Rq R = ∑ q : Fin Q, w q * euclideanMatrixDistSq (Rq q) R := by
  unfold weightedEuclideanObjective; rfl

/-- Exact Fréchet variance decomposition: when $\sum_q w_q = 1$,
$\sum_q w_q \|\mathbf{R}_q - \mathbf{R}\|_F^2 =
\sum_q w_q \|\mathbf{R}_q - \bar{\mathbf{R}}\|_F^2 + \|\bar{\mathbf{R}} - \mathbf{R}\|_F^2$. -/
theorem weightedEuclideanObjective_eq_min_add_distSq {K Q : ℕ} {w : Fin Q → ℝ}
    (hw_sum : ∑ q : Fin Q, w q = 1) (Rq : Fin Q → Matrix (Fin K) (Fin K) ℂ)
    (R : Matrix (Fin K) (Fin K) ℂ) :
    weightedEuclideanObjective w Rq R =
      weightedEuclideanObjective w Rq (weightedEuclideanMean w Rq) +
        euclideanMatrixDistSq (weightedEuclideanMean w Rq) R := by
  set M := weightedEuclideanMean w Rq
  have hterm (q : Fin Q) :
      euclideanMatrixDistSq (Rq q) R =
        euclideanMatrixDistSq (Rq q) M + euclideanMatrixDistSq M R +
          2 * ((Rq q - M) * (M - R)ᴴ).trace.re := by
    rw [euclideanMatrixDistSq_eq_re_trace, euclideanMatrixDistSq_eq_re_trace,
      euclideanMatrixDistSq_eq_re_trace]
    have hsub : Rq q - R = (Rq q - M) + (M - R) := by abel
    rw [hsub, conjTranspose_add, add_mul, mul_add, mul_add, trace_add, trace_add, trace_add,
      Complex.add_re, Complex.add_re, Complex.add_re]
    have hconj : ((M - R) * (Rq q - M)ᴴ).trace.re = ((Rq q - M) * (M - R)ᴴ).trace.re := by
      have hct : (((M - R) * (Rq q - M)ᴴ)ᴴ).trace =
          starRingEnd ℂ (((M - R) * (Rq q - M)ᴴ).trace) := trace_conjTranspose _
      rw [conjTranspose_mul, conjTranspose_conjTranspose] at hct
      have hre := congrArg Complex.re hct
      rw [Complex.conj_re] at hre
      exact hre.symm
    linarith
  have hcross : ∑ q : Fin Q, w q * (2 * ((Rq q - M) * (M - R)ᴴ).trace.re) = 0 := by
    have hlin : ∑ q : Fin Q, w q * (2 * ((Rq q - M) * (M - R)ᴴ).trace.re) =
        2 * (((∑ q : Fin Q, w q • (Rq q - M)) * (M - R)ᴴ).trace).re := by
      rw [Finset.sum_mul, trace_sum, Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Matrix.smul_mul, trace_smul]
      simp only [Complex.real_smul, Complex.re_ofReal_mul]
      ring
    have hzero : (∑ q : Fin Q, w q • (Rq q - M)) = 0 := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
      rw [← weightedEuclideanMean_eq_real_smul, hw_sum, one_smul]
      exact sub_self M
    rw [hlin, hzero, Matrix.zero_mul, trace_zero, Complex.zero_re, mul_zero]
  rw [weightedEuclideanObjective_def, weightedEuclideanObjective_def]
  calc
    ∑ q : Fin Q, w q * euclideanMatrixDistSq (Rq q) R
        = ∑ q : Fin Q, w q * (euclideanMatrixDistSq (Rq q) M +
            euclideanMatrixDistSq M R + 2 * ((Rq q - M) * (M - R)ᴴ).trace.re) :=
          Finset.sum_congr rfl fun q _ ↦ by rw [hterm q]
    _ = (∑ q : Fin Q, w q * euclideanMatrixDistSq (Rq q) M) +
          (∑ q : Fin Q, w q * euclideanMatrixDistSq M R) +
          ∑ q : Fin Q, w q * (2 * ((Rq q - M) * (M - R)ᴴ).trace.re) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
    _ = (∑ q : Fin Q, w q * euclideanMatrixDistSq (Rq q) M) +
          euclideanMatrixDistSq M R := by
          rw [← Finset.sum_mul, hw_sum, one_mul, hcross, add_zero]

/-- `weightedEuclideanMean w Rq` belongs to the real linear subspace spanned by `{Rq q}`. -/
theorem weightedEuclideanMean_mem_span {K Q : ℕ} (w : Fin Q → ℝ)
    (Rq : Fin Q → Matrix (Fin K) (Fin K) ℂ) :
    weightedEuclideanMean w Rq ∈ Submodule.span ℝ (Set.range Rq) := by
  rw [weightedEuclideanMean_eq_real_smul]
  exact Submodule.sum_mem _ fun q _ ↦
    Submodule.smul_mem _ (w q) (Submodule.subset_span (Set.mem_range_self q))

/-- `weightedEuclideanMean w Rq` is the strict unique global minimizer of
`weightedEuclideanObjective w Rq` whenever $\sum_q w_q = 1$. -/
theorem weightedEuclideanMean_isUniqueGlobalMin {K Q : ℕ} {w : Fin Q → ℝ}
    (hw_sum : ∑ q : Fin Q, w q = 1) (Rq : Fin Q → Matrix (Fin K) (Fin K) ℂ)
    (R : Matrix (Fin K) (Fin K) ℂ) :
    weightedEuclideanObjective w Rq (weightedEuclideanMean w Rq) ≤
        weightedEuclideanObjective w Rq R ∧
      (weightedEuclideanObjective w Rq R =
          weightedEuclideanObjective w Rq (weightedEuclideanMean w Rq) ↔
        R = weightedEuclideanMean w Rq) := by
  rw [weightedEuclideanObjective_eq_min_add_distSq hw_sum Rq R]
  refine ⟨le_add_of_nonneg_right (euclideanMatrixDistSq_nonneg _ _), ?_⟩
  constructor
  · intro heq
    have hzero : euclideanMatrixDistSq (weightedEuclideanMean w Rq) R = 0 := by linarith
    exact ((euclideanMatrixDistSq_eq_zero_iff _ _).mp hzero).symm
  · rintro rfl
    simp

private lemma posDef_finset_sum {K Q : ℕ} {s : Finset (Fin Q)} (hs : s.Nonempty)
    {A : Fin Q → Matrix (Fin K) (Fin K) ℂ} (hA : ∀ q ∈ s, (A q).PosDef) :
    (∑ q ∈ s, A q).PosDef := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simpa using hA a (Finset.mem_insert_self a _)
    · exact (hA a (Finset.mem_insert_self a t)).add
        (ih ht fun q hq ↦ hA q (Finset.mem_insert_of_mem hq))

/-- A weighted average with strictly positive weights summing to `1` (`0 < Q`) preserves
`IsTHPD`. -/
theorem isTHPD_weightedEuclideanMean {K Q : ℕ} (hQ : 0 < Q) {w : Fin Q → ℝ}
    (hw_pos : ∀ q, 0 < w q) (Rq : Fin Q → Matrix (Fin K) (Fin K) ℂ)
    (hTHPD : ∀ q, IsTHPD (Rq q)) :
    IsTHPD (weightedEuclideanMean w Rq) := by
  rw [weightedEuclideanMean_eq_real_smul]
  have hT : (∑ q : Fin Q, w q • Rq q).IsToeplitz := by
    intro i j i' j' h
    simp only [Matrix.sum_apply, Matrix.smul_apply]
    exact Finset.sum_congr rfl fun q _ ↦
      congrArg (w q • ·) ((hTHPD q).isToeplitz i j i' j' h)
  have huniv : (Finset.univ : Finset (Fin Q)).Nonempty := ⟨⟨0, hQ⟩, Finset.mem_univ _⟩
  have hPD : (∑ q : Fin Q, w q • Rq q).PosDef :=
    posDef_finset_sum huniv fun q _ ↦ (hTHPD q).posDef.smul (hw_pos q)
  exact IsTHPD.of_isToeplitz_posDef hT hPD

/-! ### 2. Spectral Decomposition of THPD Matrices and Top-$s$ Grassmann Subspace Extraction -/

private def sortedIdxEquiv (K : ℕ) : Fin K ≃ Fin (Fintype.card (Fin K)) :=
  finCongr (Fintype.card_fin K).symm

private noncomputable def mathlibEigEquiv (K : ℕ) : Fin K ≃ Fin (Fintype.card (Fin K)) :=
  (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin K)))).symm

private noncomputable def mathlibEigPerm (K : ℕ) : Fin K ≃ Fin K :=
  (sortedIdxEquiv K).trans (mathlibEigEquiv K).symm

private lemma mathlibEigEquiv_mathlibEigPerm {K : ℕ} (i : Fin K) :
    mathlibEigEquiv K (mathlibEigPerm K i) = sortedIdxEquiv K i :=
  Equiv.apply_symm_apply _ _

/-- Eigenvalues of a Hermitian matrix `R : Matrix (Fin K) (Fin K) ℂ` sorted in antitone
(nonincreasing) order $\lambda_0 \ge \lambda_1 \ge \dots \ge \lambda_{K-1}$. -/
def sortedEigenvalues {K : ℕ} (R : Matrix (Fin K) (Fin K) ℂ) (hH : R.IsHermitian) :
    Fin K → ℝ :=
  fun i ↦ hH.eigenvalues₀ (sortedIdxEquiv K i)

private lemma eigenvalues_mathlibEigPerm {K : ℕ} (R : Matrix (Fin K) (Fin K) ℂ)
    (hH : R.IsHermitian) (i : Fin K) :
    hH.eigenvalues (mathlibEigPerm K i) = sortedEigenvalues R hH i := by
  change hH.eigenvalues₀ (mathlibEigEquiv K (mathlibEigPerm K i)) =
    hH.eigenvalues₀ (sortedIdxEquiv K i)
  rw [mathlibEigEquiv_mathlibEigPerm]

/-- `sortedEigenvalues R hH` is antitone (sorted from largest to smallest eigenvalue). -/
theorem antitone_sortedEigenvalues {K : ℕ} (R : Matrix (Fin K) (Fin K) ℂ) (hH : R.IsHermitian) :
    Antitone (sortedEigenvalues R hH) := by
  intro i j hij
  exact hH.eigenvalues₀_antitone (Fin.le_def.mpr hij)

/-- For a positive definite Hermitian matrix (in particular any `IsTHPD` matrix), all
`sortedEigenvalues R hH i` are strictly positive. -/
theorem sortedEigenvalues_pos {K : ℕ} {R : Matrix (Fin K) (Fin K) ℂ} (hH : R.IsHermitian)
    (hPD : R.PosDef) (i : Fin K) :
    0 < sortedEigenvalues R hH i := by
  rw [← eigenvalues_mathlibEigPerm]
  exact hPD.eigenvalues_pos _

/-- Unitary matrix of eigenvectors $\mathbf{U}$ ordered to match `sortedEigenvalues R hH`. -/
def sortedEigenvectorUnitary {K : ℕ} (R : Matrix (Fin K) (Fin K) ℂ) (hH : R.IsHermitian) :
    Matrix.unitaryGroup (Fin K) ℂ :=
  ⟨(hH.eigenvectorUnitary : Matrix (Fin K) (Fin K) ℂ).submatrix id (mathlibEigPerm K), by
    rw [Matrix.mem_unitaryGroup_iff]
    set U : Matrix (Fin K) (Fin K) ℂ := (hH.eigenvectorUnitary : Matrix (Fin K) (Fin K) ℂ)
    have hUU : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
    ext i j
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.submatrix_apply, id_eq]
    rw [Equiv.sum_comp (mathlibEigPerm K) (fun k ↦ U i k * star (U j k))]
    have := congr_fun (congr_fun hUU i) j
    simpa [Matrix.mul_apply, Matrix.star_apply] using this⟩

/-- Diagonal matrix $\bm{\Lambda}$ of `sortedEigenvalues R hH`. -/
def sortedEigenvalueDiag {K : ℕ} (R : Matrix (Fin K) (Fin K) ℂ) (hH : R.IsHermitian) :
    Matrix (Fin K) (Fin K) ℂ :=
  Matrix.diagonal (fun i ↦ (sortedEigenvalues R hH i : ℂ))

/-- Definitional expansion of `sortedEigenvalueDiag`. -/
theorem sortedEigenvalueDiag_def {K : ℕ} (R : Matrix (Fin K) (Fin K) ℂ) (hH : R.IsHermitian) :
    sortedEigenvalueDiag R hH = Matrix.diagonal (fun i ↦ (sortedEigenvalues R hH i : ℂ)) := by
  unfold sortedEigenvalueDiag; rfl

/-- Spectral decomposition $\mathbf{R} = \mathbf{U} \bm{\Lambda} \mathbf{U}^{\mathrm{H}}$ for any
Hermitian (in particular THPD) matrix. -/
theorem eq_sortedEigenvectorUnitary_mul_diag_mul_conjTranspose {K : ℕ}
    (R : Matrix (Fin K) (Fin K) ℂ) (hH : R.IsHermitian) :
    R = (sortedEigenvectorUnitary R hH : Matrix (Fin K) (Fin K) ℂ) * sortedEigenvalueDiag R hH *
        (sortedEigenvectorUnitary R hH : Matrix (Fin K) (Fin K) ℂ)ᴴ := by
  have hspec := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  set U : Matrix (Fin K) (Fin K) ℂ := (hH.eigenvectorUnitary : Matrix (Fin K) (Fin K) ℂ)
  ext i j
  have hspec_ij := congr_fun (congr_fun hspec i) j
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_apply,
    RCLike.star_def, Function.comp_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte] at hspec_ij
  dsimp only [U] at hspec_ij
  simp only [sortedEigenvectorUnitary, sortedEigenvalueDiag_def, Matrix.mul_apply,
    Matrix.submatrix_apply, id_eq, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
    RCLike.star_def, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hspec_ij]
  refine Fintype.sum_equiv (mathlibEigPerm K).symm _ _ fun x ↦ ?_
  rw [← eigenvalues_mathlibEigPerm, Equiv.apply_symm_apply]
  rfl

/-- Matrix $\mathbf{U}_{q,s} \in \mathbb{C}^{K \times s}$ formed by the first `s` columns of
`sortedEigenvectorUnitary R hH` (corresponding to the `s` largest eigenvalues). -/
def topEigenvectorMatrix {K s : ℕ} (R : Matrix (Fin K) (Fin K) ℂ) (hH : R.IsHermitian)
    (hs : s ≤ K) : Matrix (Fin K) (Fin s) ℂ :=
  Matrix.of fun i j ↦ (sortedEigenvectorUnitary R hH : Matrix (Fin K) (Fin K) ℂ) i (Fin.castLE hs j)

/-- Definitional expansion of `topEigenvectorMatrix`. -/
theorem topEigenvectorMatrix_def {K s : ℕ} (R : Matrix (Fin K) (Fin K) ℂ) (hH : R.IsHermitian)
    (hs : s ≤ K) :
    topEigenvectorMatrix R hH hs =
      Matrix.of fun i j ↦
        (sortedEigenvectorUnitary R hH : Matrix (Fin K) (Fin K) ℂ) i (Fin.castLE hs j) := by
  unfold topEigenvectorMatrix; rfl

/-- Entrywise evaluation of `topEigenvectorMatrix`. -/
@[simp, grind =]
theorem topEigenvectorMatrix_apply {K s : ℕ} (R : Matrix (Fin K) (Fin K) ℂ) (hH : R.IsHermitian)
    (hs : s ≤ K) (i : Fin K) (j : Fin s) :
    topEigenvectorMatrix R hH hs i j =
      (sortedEigenvectorUnitary R hH : Matrix (Fin K) (Fin K) ℂ) i (Fin.castLE hs j) := by
  unfold topEigenvectorMatrix; rfl

/-- Diagonal matrix $\bm{\Lambda}_{q,s} \in \mathbb{C}^{s \times s}$ of the top `s` sorted
eigenvalues. -/
def topEigenvalueDiag {K s : ℕ} (R : Matrix (Fin K) (Fin K) ℂ) (hH : R.IsHermitian)
    (hs : s ≤ K) : Matrix (Fin s) (Fin s) ℂ :=
  Matrix.diagonal (fun j ↦ (sortedEigenvalues R hH (Fin.castLE hs j) : ℂ))

/-- Definitional expansion of `topEigenvalueDiag`. -/
theorem topEigenvalueDiag_def {K s : ℕ} (R : Matrix (Fin K) (Fin K) ℂ) (hH : R.IsHermitian)
    (hs : s ≤ K) :
    topEigenvalueDiag R hH hs =
      Matrix.diagonal (fun j ↦ (sortedEigenvalues R hH (Fin.castLE hs j) : ℂ)) := by
  unfold topEigenvalueDiag; rfl

/-- Orthonormality of the extracted top-$s$ eigenvectors:
$\mathbf{U}_{q,s}^{\mathrm{H}} \mathbf{U}_{q,s} = I_s$. -/
theorem topEigenvectorMatrix_conjTranspose_mul_self {K s : ℕ} (R : Matrix (Fin K) (Fin K) ℂ)
    (hH : R.IsHermitian) (hs : s ≤ K) :
    (topEigenvectorMatrix R hH hs)ᴴ * topEigenvectorMatrix R hH hs = 1 := by
  let U : Matrix (Fin K) (Fin K) ℂ := sortedEigenvectorUnitary R hH
  have hUU : Uᴴ * U = 1 := by
    simpa only [U, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff'.mp (sortedEigenvectorUnitary R hH).2)
  ext a b
  have hmul : (topEigenvectorMatrix R hH hs)ᴴ * topEigenvectorMatrix R hH hs =
      (Uᴴ * U).submatrix (Fin.castLE hs) (Fin.castLE hs) := by
    ext i j
    simp [topEigenvectorMatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, U]
  rw [hmul, Matrix.submatrix_apply, hUU, Matrix.one_apply, Matrix.one_apply]
  simp [Fin.ext_iff]

/-- Linear independence of the columns of `topEigenvectorMatrix R hH hs`. -/
theorem linearIndependent_topEigenvectorMatrix {K s : ℕ} (R : Matrix (Fin K) (Fin K) ℂ)
    (hH : R.IsHermitian) (hs : s ≤ K) :
    LinearIndependent ℂ fun j : Fin s ↦ fun i : Fin K ↦ topEigenvectorMatrix R hH hs i j :=
  linearIndependent_of_conjTranspose_mul_self_eq_one
    (topEigenvectorMatrix_conjTranspose_mul_self R hH hs)

/-- Unit $s$-volume of the orthonormal top-$s$ eigenvector matrix:
$\mathrm{vol}_s(\mathbf{U}_{q,s}) = 1$. -/
theorem matrixVol_topEigenvectorMatrix {K s : ℕ} (R : Matrix (Fin K) (Fin K) ℂ)
    (hH : R.IsHermitian) (hs : s ≤ K) :
    matrixVol (topEigenvectorMatrix R hH hs) = 1 :=
  matrixVol_eq_one_of_conjTranspose_mul_self_eq_one
    (topEigenvectorMatrix_conjTranspose_mul_self R hH hs)

/-- Invariant dominant subspace relation:
$\mathbf{R} \mathbf{U}_{q,s} = \mathbf{U}_{q,s} \bm{\Lambda}_{q,s}$. -/
theorem mul_topEigenvectorMatrix_eq {K s : ℕ} (R : Matrix (Fin K) (Fin K) ℂ)
    (hH : R.IsHermitian) (hs : s ≤ K) :
    R * topEigenvectorMatrix R hH hs =
      topEigenvectorMatrix R hH hs * topEigenvalueDiag R hH hs := by
  ext i j
  set k := mathlibEigPerm K (Fin.castLE hs j)
  have hk : mathlibEigPerm K (Fin.castLE hs j) = k := rfl
  have hcol : R *ᵥ (hH.eigenvectorUnitary : Matrix (Fin K) (Fin K) ℂ).col k =
      (hH.eigenvalues k) • (hH.eigenvectorUnitary : Matrix (Fin K) (Fin K) ℂ).col k := by
    rw [Matrix.IsHermitian.eigenvectorUnitary_col_eq]
    exact hH.mulVec_eigenvectorBasis k
  have hi := congr_fun hcol i
  have hL : (R * topEigenvectorMatrix R hH hs) i j =
      (R *ᵥ (hH.eigenvectorUnitary : Matrix (Fin K) (Fin K) ℂ).col k) i := by
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, topEigenvectorMatrix_apply,
      sortedEigenvectorUnitary, hk]
  have hR : (topEigenvectorMatrix R hH hs * topEigenvalueDiag R hH hs) i j =
      ((hH.eigenvalues k) • (hH.eigenvectorUnitary : Matrix (Fin K) (Fin K) ℂ).col k) i := by
    have heig : hH.eigenvalues k = sortedEigenvalues R hH (Fin.castLE hs j) :=
      eigenvalues_mathlibEigPerm R hH (Fin.castLE hs j)
    simp [topEigenvalueDiag_def, topEigenvectorMatrix_apply, sortedEigenvectorUnitary,
      heig, Complex.real_smul, mul_comm, hk]
  rw [hL, hR, hi]

/-- Orthonormal $s$-frame in `TauCeti.finiteOrthonormalFrame ℂ s K` formed by the columns of
`topEigenvectorMatrix R hH hs`. -/
def topEigenvectorFrame {K s : ℕ} (R : Matrix (Fin K) (Fin K) ℂ) (hH : R.IsHermitian)
    (hs : s ≤ K) : TauCeti.finiteOrthonormalFrame ℂ s K :=
  ⟨fun j i ↦ topEigenvectorMatrix R hH hs i j, by
    rw [← Matrix.gram_eq_one_iff_orthonormal]
    ext a b
    have hgram :
        Matrix.gram ℂ
          (fun j : Fin s ↦ WithLp.toLp 2 (fun i : Fin K ↦ topEigenvectorMatrix R hH hs i j)) =
        (topEigenvectorMatrix R hH hs)ᴴ * topEigenvectorMatrix R hH hs := by
      ext x y
      simp only [Matrix.gram_apply, PiLp.inner_apply, RCLike.inner_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, RCLike.star_def, mul_comm]
    rw [hgram, topEigenvectorMatrix_conjTranspose_mul_self R hH hs]⟩

/-- Maps a Hermitian (or THPD) matrix `R` to its top-$s$ dominant eigenspace as a point of
`TauCeti.finiteGrassmannian ℂ s K`. -/
def thpdGrassmannPoint {K s : ℕ} (R : Matrix (Fin K) (Fin K) ℂ) (hH : R.IsHermitian)
    (hs : s ≤ K) : TauCeti.finiteGrassmannian ℂ s K :=
  TauCeti.finiteGrassmannian.frameSpan (topEigenvectorFrame R hH hs).toFullRankFrame

/-- Definitional expansion of `thpdGrassmannPoint`. -/
theorem thpdGrassmannPoint_def {K s : ℕ} (R : Matrix (Fin K) (Fin K) ℂ) (hH : R.IsHermitian)
    (hs : s ≤ K) :
    thpdGrassmannPoint R hH hs =
      TauCeti.finiteGrassmannian.frameSpan (topEigenvectorFrame R hH hs).toFullRankFrame := by
  unfold thpdGrassmannPoint; rfl

/-- `frameToColMatrix (topEigenvectorFrame R hH hs).toFullRankFrame` equals
`topEigenvectorMatrix R hH hs`. -/
theorem frameToColMatrix_topEigenvectorFrame {K s : ℕ} (R : Matrix (Fin K) (Fin K) ℂ)
    (hH : R.IsHermitian) (hs : s ≤ K) :
    frameToColMatrix (topEigenvectorFrame R hH hs).toFullRankFrame =
      topEigenvectorMatrix R hH hs := by
  ext k j
  rw [frameToColMatrix_apply]
  exact congrFun (congrFun (TauCeti.finiteOrthonormalFrame.coe_toFullRankFrame _) j) k

/-- The Grassmannian similarity distance
$d_G(\mathbf{R}_1, \mathbf{R}_2) = \mathrm{VCF}_G(\mathbf{U}_{1,s}, \mathbf{U}_{2,s})$. -/
def thpdGrassmannDist {K s : ℕ} (R₁ R₂ : Matrix (Fin K) (Fin K) ℂ)
    (hH₁ : R₁.IsHermitian) (hH₂ : R₂.IsHermitian) (hs : s ≤ K) : ℝ :=
  vcf (topEigenvectorMatrix R₁ hH₁ hs) (topEigenvectorMatrix R₂ hH₂ hs)

/-- Definitional expansion of `thpdGrassmannDist`. -/
theorem thpdGrassmannDist_def {K s : ℕ} (R₁ R₂ : Matrix (Fin K) (Fin K) ℂ)
    (hH₁ : R₁.IsHermitian) (hH₂ : R₂.IsHermitian) (hs : s ≤ K) :
    thpdGrassmannDist R₁ R₂ hH₁ hH₂ hs =
      vcf (topEigenvectorMatrix R₁ hH₁ hs) (topEigenvectorMatrix R₂ hH₂ hs) := by
  unfold thpdGrassmannDist; rfl

/-- `thpdGrassmannDist` agrees with `grassmannVCF` on the induced Grassmann points. -/
theorem thpdGrassmannDist_eq_grassmannVCF {K s : ℕ} (R₁ R₂ : Matrix (Fin K) (Fin K) ℂ)
    (hH₁ : R₁.IsHermitian) (hH₂ : R₂.IsHermitian) (hs : s ≤ K) :
    thpdGrassmannDist R₁ R₂ hH₁ hH₂ hs =
      grassmannVCF (thpdGrassmannPoint R₁ hH₁ hs) (thpdGrassmannPoint R₂ hH₂ hs) := by
  rw [thpdGrassmannDist_def, thpdGrassmannPoint_def, thpdGrassmannPoint_def,
    grassmannVCF_frameSpan, frameToColMatrix_topEigenvectorFrame,
    frameToColMatrix_topEigenvectorFrame]

/-- Repaired Eq. (32): `thpdGrassmannDist` equals the $2s$-volume
$\mathrm{vol}_{2s}([\mathbf{U}_{1,s}, \mathbf{U}_{2,s}])$. -/
theorem thpdGrassmannDist_eq_matrixVol {K s : ℕ} (R₁ R₂ : Matrix (Fin K) (Fin K) ℂ)
    (hH₁ : R₁.IsHermitian) (hH₂ : R₂.IsHermitian) (hs : s ≤ K) :
    thpdGrassmannDist R₁ R₂ hH₁ hH₂ hs =
      matrixVol (hcatMatrices (topEigenvectorMatrix R₁ hH₁ hs) (topEigenvectorMatrix R₂ hH₂ hs)) :=
  vcf_orthonormal_eq_matrixVol_hcatMatrices
    (topEigenvectorMatrix_conjTranspose_mul_self R₁ hH₁ hs)
    (topEigenvectorMatrix_conjTranspose_mul_self R₂ hH₂ hs)

/-- Principal-angle product identity for `thpdGrassmannDist`. -/
theorem thpdGrassmannDist_eq_prod_sin_principalAngles {K s : ℕ}
    (R₁ R₂ : Matrix (Fin K) (Fin K) ℂ) (hH₁ : R₁.IsHermitian) (hH₂ : R₂.IsHermitian)
    (hs : s ≤ K) :
    thpdGrassmannDist R₁ R₂ hH₁ hH₂ hs =
      ∏ l ∈ Finset.range s,
        Real.sin
          ((colSpanEuclidean (topEigenvectorMatrix R₁ hH₁ hs)).principalAngles
            (colSpanEuclidean (topEigenvectorMatrix R₂ hH₂ hs)) l) :=
  vcf_eq_prod_sin_principalAngles
    (linearIndependent_topEigenvectorMatrix R₁ hH₁ hs)
    (linearIndependent_topEigenvectorMatrix R₂ hH₂ hs)

/-! ### 3. Algorithm 1 End-to-End BGVCF-STAP Pipeline -/

/-- Gradient descent matrix update $\mathbf{U} \leftarrow \mathbf{U} - \eta \mathbf{G}$ in
Algorithm 1 Step 6. -/
def gradientStepMatrix {K s : ℕ} (U : Matrix (Fin K) (Fin s) ℂ) (η : ℝ)
    (G : Matrix (Fin K) (Fin s) ℂ) : Matrix (Fin K) (Fin s) ℂ :=
  U - (η : ℂ) • G

/-- Definitional expansion of `gradientStepMatrix`. -/
theorem gradientStepMatrix_def {K s : ℕ} (U : Matrix (Fin K) (Fin s) ℂ) (η : ℝ)
    (G : Matrix (Fin K) (Fin s) ℂ) :
    gradientStepMatrix U η G = U - (η : ℂ) • G := by
  unfold gradientStepMatrix; rfl

/-- Zero step size leaves `U` unchanged under `gradientStepMatrix`. -/
@[simp, grind =]
theorem gradientStepMatrix_zero {K s : ℕ} (U : Matrix (Fin K) (Fin s) ℂ)
    (G : Matrix (Fin K) (Fin s) ℂ) :
    gradientStepMatrix U 0 G = U := by
  simp [gradientStepMatrix_def]

/-- Full-rank spectral covariance synthesis
$\hat{\mathbf{R}} = \mathbf{U} \mathrm{diag}(\bm{\Lambda}) \mathbf{U}^{\mathrm{H}}$. -/
def reconstructFullCov {K : ℕ} (U : Matrix.unitaryGroup (Fin K) ℂ) (Λ : Fin K → ℝ) :
    Matrix (Fin K) (Fin K) ℂ :=
  (U : Matrix (Fin K) (Fin K) ℂ) * Matrix.diagonal (fun i ↦ (Λ i : ℂ)) *
    (U : Matrix (Fin K) (Fin K) ℂ)ᴴ

/-- Definitional expansion of `reconstructFullCov`. -/
theorem reconstructFullCov_def {K : ℕ} (U : Matrix.unitaryGroup (Fin K) ℂ) (Λ : Fin K → ℝ) :
    reconstructFullCov U Λ =
      (U : Matrix (Fin K) (Fin K) ℂ) * Matrix.diagonal (fun i ↦ (Λ i : ℂ)) *
        (U : Matrix (Fin K) (Fin K) ℂ)ᴴ := by
  unfold reconstructFullCov; rfl

private lemma isHermitian_mul_diagonal_mul_conjTranspose {m n : ℕ}
    (B : Matrix (Fin m) (Fin n) ℂ) (d : Fin n → ℝ) :
    (B * Matrix.diagonal (fun j ↦ (d j : ℂ)) * Bᴴ).IsHermitian := by
  have hD : (Matrix.diagonal fun j : Fin n ↦ (d j : ℂ)).IsHermitian :=
    Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun j ↦ by simp)
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hD.eq, Matrix.mul_assoc]

private lemma posDef_mul_diagonal_mul_conjTranspose {K : ℕ}
    (B : Matrix (Fin K) (Fin K) ℂ) (hBB : B * Bᴴ = 1)
    {d : Fin K → ℝ} (hd : ∀ j, 0 < d j) :
    (B * Matrix.diagonal (fun j ↦ (d j : ℂ)) * Bᴴ).PosDef := by
  have hD : (Matrix.diagonal fun j : Fin K ↦ (d j : ℂ)).PosDef :=
    Matrix.PosDef.diagonal fun j ↦ Complex.pos_iff.mpr ⟨by simp [hd j], by simp⟩
  have hinj : Function.Injective fun v : Fin K → ℂ ↦ Matrix.vecMul v B := by
    intro v₁ v₂ h
    have h1 := congrArg (fun u ↦ Matrix.vecMul u Bᴴ) h
    simpa only [Matrix.vecMul_vecMul, hBB, Matrix.vecMul_one] using h1
  exact hD.mul_mul_conjTranspose_same hinj

/-- `reconstructFullCov U Λ` is Hermitian for any real eigenvalues `Λ`. -/
theorem isHermitian_reconstructFullCov {K : ℕ} (U : Matrix.unitaryGroup (Fin K) ℂ)
    (Λ : Fin K → ℝ) :
    (reconstructFullCov U Λ).IsHermitian :=
  isHermitian_mul_diagonal_mul_conjTranspose _ _

/-- `reconstructFullCov U Λ` is positive definite whenever every eigenvalue `Λ i` is strictly
positive. -/
theorem posDef_reconstructFullCov {K : ℕ} (U : Matrix.unitaryGroup (Fin K) ℂ)
    {Λ : Fin K → ℝ} (hΛ : ∀ i, 0 < Λ i) :
    (reconstructFullCov U Λ).PosDef := by
  have hUU : (U : Matrix (Fin K) (Fin K) ℂ) * (U : Matrix (Fin K) (Fin K) ℂ)ᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2
  exact posDef_mul_diagonal_mul_conjTranspose _ hUU hΛ

/-- `reconstructFullCov` recovers any Hermitian matrix `R` from its `sortedEigenvectorUnitary` and
`sortedEigenvalues`. -/
theorem reconstructFullCov_sorted {K : ℕ} (R : Matrix (Fin K) (Fin K) ℂ) (hH : R.IsHermitian) :
    reconstructFullCov (sortedEigenvectorUnitary R hH) (sortedEigenvalues R hH) = R :=
  (eq_sortedEigenvectorUnitary_mul_diag_mul_conjTranspose R hH).symm

/-- Subspace covariance synthesis
$\hat{\mathbf{R}}_s = \mathbf{U}_s \mathrm{diag}(\bm{\Lambda}_s) \mathbf{U}_s^{\mathrm{H}}$
(Algorithm 1 Step 7). -/
def reconstructSubspaceCov {K s : ℕ} (Us : Matrix (Fin K) (Fin s) ℂ) (Λs : Fin s → ℝ) :
    Matrix (Fin K) (Fin K) ℂ :=
  Us * Matrix.diagonal (fun j ↦ (Λs j : ℂ)) * Usᴴ

/-- Definitional expansion of `reconstructSubspaceCov`. -/
theorem reconstructSubspaceCov_def {K s : ℕ} (Us : Matrix (Fin K) (Fin s) ℂ) (Λs : Fin s → ℝ) :
    reconstructSubspaceCov Us Λs = Us * Matrix.diagonal (fun j ↦ (Λs j : ℂ)) * Usᴴ := by
  unfold reconstructSubspaceCov; rfl

/-- `reconstructSubspaceCov Us Λs` is Hermitian for any real diagonal weights `Λs`. -/
theorem isHermitian_reconstructSubspaceCov {K s : ℕ} (Us : Matrix (Fin K) (Fin s) ℂ)
    (Λs : Fin s → ℝ) :
    (reconstructSubspaceCov Us Λs).IsHermitian :=
  isHermitian_mul_diagonal_mul_conjTranspose _ _

/-- `reconstructSubspaceCov Us Λs` is positive semidefinite whenever `∀ j, 0 ≤ Λs j`. -/
theorem posSemidef_reconstructSubspaceCov {K s : ℕ} (Us : Matrix (Fin K) (Fin s) ℂ)
    {Λs : Fin s → ℝ} (hΛ : ∀ j, 0 ≤ Λs j) :
    (reconstructSubspaceCov Us Λs).PosSemidef := by
  rw [reconstructSubspaceCov_def]
  have hD : (Matrix.diagonal fun j : Fin s ↦ (Λs j : ℂ)).PosSemidef :=
    Matrix.PosSemidef.diagonal fun j ↦ Complex.nonneg_iff.mpr ⟨by simp [hΛ j], by simp⟩
  simpa [Matrix.mul_assoc] using hD.mul_mul_conjTranspose_same Us

/-- Rank of `reconstructSubspaceCov Us Λs` is at most `s`. -/
theorem rank_reconstructSubspaceCov_le {K s : ℕ} (Us : Matrix (Fin K) (Fin s) ℂ)
    (Λs : Fin s → ℝ) :
    (reconstructSubspaceCov Us Λs).rank ≤ s :=
  ((Us * Matrix.diagonal (fun j ↦ (Λs j : ℂ))).rank_mul_le_left Usᴴ).trans
    ((Us.rank_mul_le_left _).trans (Matrix.rank_le_width Us))

/-- When `s = K`, `Usᴴ * Us = 1`, and `∀ j, 0 < Λs j`, `reconstructSubspaceCov Us Λs` is positive
definite. -/
theorem posDef_reconstructSubspaceCov_of_eq {K : ℕ} (Us : Matrix (Fin K) (Fin K) ℂ)
    (hUs : Usᴴ * Us = 1) {Λs : Fin K → ℝ} (hΛ : ∀ j, 0 < Λs j) :
    (reconstructSubspaceCov Us Λs).PosDef := by
  have hdet : IsUnit Us.det :=
    IsUnit.of_mul_eq_one Usᴴ.det (by rw [mul_comm, ← Matrix.det_mul, hUs, Matrix.det_one])
  have hinv : Us⁻¹ = Usᴴ := Matrix.inv_eq_left_inv hUs
  have hUs_right : Us * Usᴴ = 1 := by
    rw [← hinv]
    exact Matrix.mul_nonsing_inv Us hdet
  exact posDef_mul_diagonal_mul_conjTranspose Us hUs_right hΛ

private noncomputable def chooseOrthonormalFrame {K s : ℕ}
    (W : TauCeti.finiteGrassmannian ℂ s K) : TauCeti.finiteOrthonormalFrame ℂ s K :=
  Classical.choose (TauCeti.finiteGrassmannian.frameSpan_toFullRankFrame_surjective W)

private lemma frameSpan_chooseOrthonormalFrame {K s : ℕ}
    (W : TauCeti.finiteGrassmannian ℂ s K) :
    TauCeti.finiteGrassmannian.frameSpan (chooseOrthonormalFrame W).toFullRankFrame = W :=
  Classical.choose_spec (TauCeti.finiteGrassmannian.frameSpan_toFullRankFrame_surjective W)

private noncomputable def extendFrameBasis {K s : ℕ}
    (f : TauCeti.finiteOrthonormalFrame ℂ s K) (hs : s ≤ K) :
    OrthonormalBasis (Fin K) ℂ (EuclideanSpace ℂ (Fin K)) :=
  let hv : Orthonormal ℂ
      ((Set.range (Fin.castLE hs)).domRestrict
        fun k : Fin K ↦ if hk : (k : ℕ) < s then WithLp.toLp 2 (f.1 ⟨k, hk⟩) else 0) := by
    let v : Fin K → EuclideanSpace ℂ (Fin K) := fun k ↦
      if hk : (k : ℕ) < s then WithLp.toLp 2 (f.1 ⟨k, hk⟩) else 0
    have hv_castLE : ∀ i : Fin s, v (Fin.castLE hs i) = WithLp.toLp 2 (f.1 i) := fun i ↦ by
      simp [v, i.isLt]
    rw [orthonormal_iff_ite]
    rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩
    by_cases hij : i = j
    · subst hij
      simp [Set.domRestrict, f.2.1 i]
    · have hne : (⟨Fin.castLE hs i, i, rfl⟩ : Set.range (Fin.castLE hs)) ≠
          ⟨Fin.castLE hs j, j, rfl⟩ :=
        fun e ↦ hij (Fin.castLE_injective hs (congrArg Subtype.val e))
      simp [Set.domRestrict, orthonormal_iff_ite.1 f.2 i j, hij, hne]
  Classical.choose (hv.exists_orthonormalBasis_extension_of_card_eq (by simp))

private lemma extendFrameBasis_castLE {K s : ℕ}
    (f : TauCeti.finiteOrthonormalFrame ℂ s K) (hs : s ≤ K) (j : Fin s) :
    extendFrameBasis f hs (Fin.castLE hs j) = WithLp.toLp 2 (f.1 j) := by
  let hv : Orthonormal ℂ
      ((Set.range (Fin.castLE hs)).domRestrict
        fun k : Fin K ↦ if hk : (k : ℕ) < s then WithLp.toLp 2 (f.1 ⟨k, hk⟩) else 0) := by
    let v : Fin K → EuclideanSpace ℂ (Fin K) := fun k ↦
      if hk : (k : ℕ) < s then WithLp.toLp 2 (f.1 ⟨k, hk⟩) else 0
    have hv_castLE : ∀ i : Fin s, v (Fin.castLE hs i) = WithLp.toLp 2 (f.1 i) := fun i ↦ by
      simp [v, i.isLt]
    rw [orthonormal_iff_ite]
    rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩
    by_cases hij : i = j
    · subst hij
      simp [Set.domRestrict, f.2.1 i]
    · have hne : (⟨Fin.castLE hs i, i, rfl⟩ : Set.range (Fin.castLE hs)) ≠
          ⟨Fin.castLE hs j, j, rfl⟩ :=
        fun e ↦ hij (Fin.castLE_injective hs (congrArg Subtype.val e))
      simp [Set.domRestrict, orthonormal_iff_ite.1 f.2 i j, hij, hne]
  have hb := Classical.choose_spec (hv.exists_orthonormalBasis_extension_of_card_eq (by simp))
  have h0 := hb (Fin.castLE hs j) ⟨j, rfl⟩
  simpa [extendFrameBasis, j.isLt] using h0

private noncomputable def extendedEigenUnitary {K s : ℕ}
    (W : TauCeti.finiteGrassmannian ℂ s K) : Matrix.unitaryGroup (Fin K) ℂ :=
  let hs := TauCeti.finiteGrassmannian.nonempty_iff_le.mp ⟨W⟩
  let b := extendFrameBasis (chooseOrthonormalFrame W) hs
  ⟨(EuclideanSpace.basisFun (Fin K) ℂ).toBasis.toMatrix b.toBasis,
    (EuclideanSpace.basisFun (Fin K) ℂ).toMatrix_orthonormalBasis_mem_unitary b⟩

private lemma extendedEigenUnitary_apply_castLE {K s : ℕ}
    (W : TauCeti.finiteGrassmannian ℂ s K) (hs : s ≤ K) (i : Fin K) (j : Fin s) :
    (extendedEigenUnitary W : Matrix (Fin K) (Fin K) ℂ) i (Fin.castLE hs j) =
      (chooseOrthonormalFrame W).1 j i := by
  have hU_eq : (extendedEigenUnitary W : Matrix (Fin K) (Fin K) ℂ) =
      (EuclideanSpace.basisFun (Fin K) ℂ).toBasis.toMatrix
        (extendFrameBasis (chooseOrthonormalFrame W) hs).toBasis :=
    rfl
  rw [hU_eq, Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    EuclideanSpace.basisFun_toBasis, PiLp.basisFun_repr, extendFrameBasis_castLE]

private lemma extendedEigenUnitary_mul_diag_mul_conjTranspose_eq_subspace {K s : ℕ}
    (W : TauCeti.finiteGrassmannian ℂ s K) (Λs : Fin s → ℝ) (σNoise : ℝ) :
    let U := extendedEigenUnitary W
    let hs := TauCeti.finiteGrassmannian.nonempty_iff_le.mp ⟨W⟩
    let Λext : Fin K → ℝ := fun k ↦ if hk : (k : ℕ) < s then Λs ⟨k, hk⟩ else σNoise
    reconstructFullCov U Λext =
      reconstructSubspaceCov
        (Matrix.of fun i (j : Fin s) ↦
          (U : Matrix (Fin K) (Fin K) ℂ) i (Fin.castLE hs j))
        Λs +
      σNoise • (1 - (Matrix.of fun i (j : Fin s) ↦
          (U : Matrix (Fin K) (Fin K) ℂ) i (Fin.castLE hs j)) *
        (Matrix.of fun i (j : Fin s) ↦
          (U : Matrix (Fin K) (Fin K) ℂ) i (Fin.castLE hs j))ᴴ) := by
  classical
  dsimp only
  set U := extendedEigenUnitary W
  set hs := TauCeti.finiteGrassmannian.nonempty_iff_le.mp ⟨W⟩
  set Us : Matrix (Fin K) (Fin s) ℂ :=
    Matrix.of fun i j ↦ (U : Matrix (Fin K) (Fin K) ℂ) i (Fin.castLE hs j)
  have hUU : (U : Matrix (Fin K) (Fin K) ℂ) * (U : Matrix (Fin K) (Fin K) ℂ)ᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2
  ext i j
  simp only [reconstructFullCov_def, reconstructSubspaceCov_def, Matrix.add_apply,
    Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, Complex.real_smul, Matrix.mul_apply,
    Matrix.diagonal_apply, Matrix.conjTranspose_apply, Us, Matrix.of_apply]
  have hsplit_left :
      (∑ x : Fin K, (∑ x_1 : Fin K, (U : Matrix (Fin K) (Fin K) ℂ) i x_1 *
          if x_1 = x then ((if hk : (x_1 : ℕ) < s then Λs ⟨x_1, hk⟩ else σNoise : ℝ) : ℂ) else 0) *
          star ((U : Matrix (Fin K) (Fin K) ℂ) j x)) =
        (∑ x : Fin K, (U : Matrix (Fin K) (Fin K) ℂ) i x *
          ((if hk : (x : ℕ) < s then Λs ⟨x, hk⟩ else σNoise : ℝ) : ℂ) *
          star ((U : Matrix (Fin K) (Fin K) ℂ) j x)) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hy
      simp [hy]
    · intro hx
      exact absurd (Finset.mem_univ x) hx
  have hsplit_sub :
      (∑ x : Fin s, (∑ x_1 : Fin s, (U : Matrix (Fin K) (Fin K) ℂ) i (Fin.castLE hs x_1) *
          if x_1 = x then (Λs x_1 : ℂ) else 0) *
          star ((U : Matrix (Fin K) (Fin K) ℂ) j (Fin.castLE hs x))) =
        (∑ x : Fin s, (U : Matrix (Fin K) (Fin K) ℂ) i (Fin.castLE hs x) * (Λs x : ℂ) *
          star ((U : Matrix (Fin K) (Fin K) ℂ) j (Fin.castLE hs x))) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hy
      simp [hy]
    · intro hx
      exact absurd (Finset.mem_univ x) hx
  have hU_entry : (∑ x : Fin K, (U : Matrix (Fin K) (Fin K) ℂ) i x *
      star ((U : Matrix (Fin K) (Fin K) ℂ) j x)) = if i = j then 1 else 0 := by
    have := congr_fun (congr_fun hUU i) j
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using this
  have hsum_split :
      (∑ x : Fin K, (U : Matrix (Fin K) (Fin K) ℂ) i x *
          ((if hk : (x : ℕ) < s then Λs ⟨x, hk⟩ else σNoise : ℝ) : ℂ) *
          star ((U : Matrix (Fin K) (Fin K) ℂ) j x)) =
        (∑ x : Fin s, (U : Matrix (Fin K) (Fin K) ℂ) i (Fin.castLE hs x) * (Λs x : ℂ) *
          star ((U : Matrix (Fin K) (Fin K) ℂ) j (Fin.castLE hs x))) +
        (σNoise : ℂ) * ((if i = j then 1 else 0) -
          ∑ x : Fin s, (U : Matrix (Fin K) (Fin K) ℂ) i (Fin.castLE hs x) *
            star ((U : Matrix (Fin K) (Fin K) ℂ) j (Fin.castLE hs x))) := by
    rw [← hU_entry]
    have hsplit_s :
        ∀ f : Fin K → ℂ,
          (∑ x : Fin K, f x) =
            (∑ x : Fin s, f (Fin.castLE hs x)) +
              ∑ x ∈ Finset.univ.filter (fun k : Fin K ↦ s ≤ (k : ℕ)), f x := by
      intro f
      have hdisj : Disjoint (Finset.image (Fin.castLE hs) Finset.univ)
          (Finset.univ.filter (fun k : Fin K ↦ s ≤ (k : ℕ))) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        rcases Finset.mem_image.mp hk1 with ⟨a, _, rfl⟩
        have h1 : (a : ℕ) < s := a.isLt
        have h2 : s ≤ (a : ℕ) := (Finset.mem_filter.mp hk2).2
        omega
      have hunion : Finset.image (Fin.castLE hs) Finset.univ ∪
          Finset.univ.filter (fun k : Fin K ↦ s ≤ (k : ℕ)) = Finset.univ := by
        ext k
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_filter, iff_true]
        by_cases hks : (k : ℕ) < s
        · exact Or.inl ⟨⟨k.1, hks⟩, Fin.ext rfl⟩
        · exact Or.inr (Nat.le_of_not_lt hks)
      calc
        ∑ x : Fin K, f x
            = ∑ x ∈ Finset.image (Fin.castLE hs) Finset.univ ∪
                Finset.univ.filter (fun k : Fin K ↦ s ≤ (k : ℕ)), f x := by rw [hunion]
        _ = (∑ x ∈ Finset.image (Fin.castLE hs) Finset.univ, f x) +
              ∑ x ∈ Finset.univ.filter (fun k : Fin K ↦ s ≤ (k : ℕ)), f x :=
            Finset.sum_union hdisj
        _ = (∑ x : Fin s, f (Fin.castLE hs x)) +
              ∑ x ∈ Finset.univ.filter (fun k : Fin K ↦ s ≤ (k : ℕ)), f x := by
            rw [Finset.sum_image (fun a _ b _ hab ↦ Fin.castLE_injective hs hab)]
    rw [hsplit_s (fun x ↦ (U : Matrix (Fin K) (Fin K) ℂ) i x *
        ((if hk : (x : ℕ) < s then Λs ⟨x, hk⟩ else σNoise : ℝ) : ℂ) *
        star ((U : Matrix (Fin K) (Fin K) ℂ) j x)),
      hsplit_s (fun x ↦ (U : Matrix (Fin K) (Fin K) ℂ) i x *
        star ((U : Matrix (Fin K) (Fin K) ℂ) j x))]
    have hL1 :
        (∑ x : Fin s, (U : Matrix (Fin K) (Fin K) ℂ) i (Fin.castLE hs x) *
          ((if hk : ((Fin.castLE hs x : Fin K) : ℕ) < s
              then Λs ⟨((Fin.castLE hs x : Fin K) : ℕ), hk⟩ else σNoise : ℝ) : ℂ) *
          star ((U : Matrix (Fin K) (Fin K) ℂ) j (Fin.castLE hs x))) =
        (∑ x : Fin s, (U : Matrix (Fin K) (Fin K) ℂ) i (Fin.castLE hs x) * (Λs x : ℂ) *
          star ((U : Matrix (Fin K) (Fin K) ℂ) j (Fin.castLE hs x))) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp [x.isLt]
    have hL2 :
        (∑ x ∈ Finset.univ.filter (fun k : Fin K ↦ s ≤ (k : ℕ)),
          (U : Matrix (Fin K) (Fin K) ℂ) i x *
          ((if hk : (x : ℕ) < s then Λs ⟨x, hk⟩ else σNoise : ℝ) : ℂ) *
          star ((U : Matrix (Fin K) (Fin K) ℂ) j x)) =
        (σNoise : ℂ) * ∑ x ∈ Finset.univ.filter (fun k : Fin K ↦ s ≤ (k : ℕ)),
          (U : Matrix (Fin K) (Fin K) ℂ) i x * star ((U : Matrix (Fin K) (Fin K) ℂ) j x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hnot : ¬ (x : ℕ) < s := not_lt.mpr (Finset.mem_filter.mp hx).2
      simp only [dite_eq_right hnot]
      ring
    rw [hL1, hL2]
    ring
  rw [hsplit_left, hsplit_sub, hsum_split]

/-- Canonical positive-definite Grassmann covariance completion placing subspace eigenvalues
`Λs` on `W` and isotropic noise floor `σNoise` on `Wᗮ`:
$\hat{\mathbf{R}} = \mathbf{U}_s \mathrm{diag}(\bm{\Lambda}_s) \mathbf{U}_s^{\mathrm{H}} +
\sigma_{\mathrm{noise}} (I_K - \mathbf{U}_s \mathbf{U}_s^{\mathrm{H}})$. -/
def reconstructGrassmannCov {K s : ℕ} (W : TauCeti.finiteGrassmannian ℂ s K) (Λs : Fin s → ℝ)
    (σNoise : ℝ) : Matrix (Fin K) (Fin K) ℂ :=
  let U := extendedEigenUnitary W
  let Λext : Fin K → ℝ := fun k ↦ if hk : (k : ℕ) < s then Λs ⟨k, hk⟩ else σNoise
  reconstructFullCov U Λext

/-- `reconstructGrassmannCov W Λs σNoise` is Hermitian. -/
theorem isHermitian_reconstructGrassmannCov {K s : ℕ} (W : TauCeti.finiteGrassmannian ℂ s K)
    (Λs : Fin s → ℝ) (σNoise : ℝ) :
    (reconstructGrassmannCov W Λs σNoise).IsHermitian :=
  isHermitian_reconstructFullCov _ _

/-- `reconstructGrassmannCov W Λs σNoise` is positive definite whenever `∀ j, 0 < Λs j` and
`0 < σNoise`. -/
theorem posDef_reconstructGrassmannCov {K s : ℕ} (W : TauCeti.finiteGrassmannian ℂ s K)
    {Λs : Fin s → ℝ} (hΛ : ∀ j, 0 < Λs j) {σNoise : ℝ} (hσ : 0 < σNoise) :
    (reconstructGrassmannCov W Λs σNoise).PosDef := by
  refine posDef_reconstructFullCov _ fun k ↦ ?_
  by_cases hk : (k : ℕ) < s
  · simp [hk, hΛ ⟨k, hk⟩]
  · simp [hk, hσ]

/-- Orthogonal-complement spectral action: on `(grassmannToEuclideanSubmodule W)ᗮ`,
`reconstructGrassmannCov W Λs σNoise` acts as isotropic noise scaling `σNoise • id`. -/
theorem reconstructGrassmannCov_mulVec_of_mem_orthogonal {K s : ℕ}
    (W : TauCeti.finiteGrassmannian ℂ s K) (Λs : Fin s → ℝ) (σNoise : ℝ)
    {x : EuclideanSpace ℂ (Fin K)} (hx : x ∈ (grassmannToEuclideanSubmodule W)ᗮ) :
    (reconstructGrassmannCov W Λs σNoise) *ᵥ x.ofLp = (σNoise : ℂ) • x.ofLp := by
  set U := extendedEigenUnitary W
  set hs := TauCeti.finiteGrassmannian.nonempty_iff_le.mp ⟨W⟩
  set Us : Matrix (Fin K) (Fin s) ℂ :=
    Matrix.of fun i j ↦ (U : Matrix (Fin K) (Fin K) ℂ) i (Fin.castLE hs j)
  have hcol_mem : ∀ j : Fin s,
      (WithLp.toLp 2 (fun i : Fin K ↦ Us i j) : EuclideanSpace ℂ (Fin K)) ∈
        grassmannToEuclideanSubmodule W := by
    intro j
    rw [mem_grassmannToEuclideanSubmodule_iff]
    have hbasis_eq : (fun i : Fin K ↦ Us i j) = (chooseOrthonormalFrame W).1 j := by
      ext i
      exact extendedEigenUnitary_apply_castLE W hs i j
    have hspan : (TauCeti.finiteGrassmannian.frameSpan (chooseOrthonormalFrame W).toFullRankFrame :
        Submodule ℂ (Fin K → ℂ)) = (W : Submodule ℂ (Fin K → ℂ)) := by
      rw [frameSpan_chooseOrthonormalFrame]
    rw [hbasis_eq, ← hspan, TauCeti.finiteGrassmannian.coe_frameSpan]
    have hcol_full : (chooseOrthonormalFrame W).toFullRankFrame.1 j =
        (chooseOrthonormalFrame W).1 j :=
      congrFun (TauCeti.finiteOrthonormalFrame.coe_toFullRankFrame (chooseOrthonormalFrame W)) j
    rw [← hcol_full]
    exact Submodule.subset_span (Set.mem_range_self j)
  have hUsH_mulVec : Usᴴ *ᵥ x.ofLp = 0 := by
    ext j
    have hperp := hx _ (hcol_mem j)
    rw [PiLp.inner_apply] at hperp
    simpa [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, RCLike.inner_apply,
      mul_comm] using hperp
  have hfull := extendedEigenUnitary_mul_diag_mul_conjTranspose_eq_subspace W Λs σNoise
  change reconstructGrassmannCov W Λs σNoise =
      reconstructSubspaceCov Us Λs + σNoise • (1 - Us * Usᴴ) at hfull
  rw [hfull, Matrix.add_mulVec, reconstructSubspaceCov_def, ← Matrix.mulVec_mulVec, hUsH_mulVec,
    Matrix.mulVec_zero, zero_add, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
    ← Matrix.mulVec_mulVec, hUsH_mulVec, Matrix.mulVec_zero, sub_zero]
  ext i
  simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul]

/-- Dominant-subspace spectral action: on `grassmannToEuclideanSubmodule W`,
`reconstructGrassmannCov W (fun _ ↦ lam0) σNoise` acts as scalar multiplication by `lam0`. -/
theorem reconstructGrassmannCov_top_action_const {K s : ℕ}
    (W : TauCeti.finiteGrassmannian ℂ s K) (lam0 σNoise : ℝ)
    {x : EuclideanSpace ℂ (Fin K)} (hx : x ∈ grassmannToEuclideanSubmodule W) :
    (reconstructGrassmannCov W (fun _ ↦ lam0) σNoise) *ᵥ x.ofLp = (lam0 : ℂ) • x.ofLp := by
  set U := extendedEigenUnitary W
  set hs := TauCeti.finiteGrassmannian.nonempty_iff_le.mp ⟨W⟩
  set Us : Matrix (Fin K) (Fin s) ℂ :=
    Matrix.of fun i j ↦ (U : Matrix (Fin K) (Fin K) ℂ) i (Fin.castLE hs j)
  have hbasis_eq : ∀ j : Fin s, (fun i : Fin K ↦ Us i j) = (chooseOrthonormalFrame W).1 j := by
    intro j
    ext i
    exact extendedEigenUnitary_apply_castLE W hs i j
  have hcol_span : Submodule.span ℂ (Set.range fun j : Fin s ↦
      (WithLp.toLp 2 (fun i : Fin K ↦ Us i j) : EuclideanSpace ℂ (Fin K))) =
      grassmannToEuclideanSubmodule W := by
    have hcol : colSpanEuclidean Us = grassmannToEuclideanSubmodule W := by
      rw [colSpanEuclidean_eq_span_cols, ← frameSpan_chooseOrthonormalFrame W,
        grassmannToEuclideanSubmodule_def, TauCeti.finiteGrassmannian.coe_frameSpan,
        Submodule.map_span, ← Set.range_comp]
      congr 1
      ext y
      have hfull : (chooseOrthonormalFrame W).toFullRankFrame.1 = (chooseOrthonormalFrame W).1 :=
        TauCeti.finiteOrthonormalFrame.coe_toFullRankFrame (chooseOrthonormalFrame W)
      simp [hbasis_eq]
    rwa [colSpanEuclidean_eq_span_cols] at hcol
  have hmem_col : x ∈ colSpanEuclidean Us := by
    rwa [colSpanEuclidean_eq_span_cols, hcol_span]
  rw [mem_colSpanEuclidean_iff] at hmem_col
  obtain ⟨a, ha⟩ := hmem_col
  have hUs_a : Us *ᵥ a.ofLp = x.ofLp := by
    have := congrArg WithLp.ofLp ha
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using this
  have hUsH_Us : Usᴴ * Us = 1 := by
    have hUU : (U : Matrix (Fin K) (Fin K) ℂ)ᴴ * (U : Matrix (Fin K) (Fin K) ℂ) = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2
    ext p q
    have hmul : Usᴴ * Us = ((U : Matrix (Fin K) (Fin K) ℂ)ᴴ *
        (U : Matrix (Fin K) (Fin K) ℂ)).submatrix (Fin.castLE hs) (Fin.castLE hs) := by
      ext r t
      simp [Us, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [hmul, Matrix.submatrix_apply, hUU, Matrix.one_apply, Matrix.one_apply]
    simp [Fin.ext_iff]
  have hP_fix : (Us * Usᴴ) *ᵥ x.ofLp = x.ofLp := by
    rw [← hUs_a, Matrix.mulVec_mulVec, Matrix.mul_assoc, hUsH_Us, Matrix.mul_one]
  have hsub_diag : reconstructSubspaceCov Us (fun _ ↦ lam0) = (lam0 : ℂ) • (Us * Usᴴ) := by
    ext p q
    simp only [reconstructSubspaceCov_def, Matrix.mul_apply, Matrix.diagonal_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  have hfull := extendedEigenUnitary_mul_diag_mul_conjTranspose_eq_subspace W (fun _ ↦ lam0) σNoise
  change reconstructGrassmannCov W (fun _ ↦ lam0) σNoise =
      reconstructSubspaceCov Us (fun _ ↦ lam0) + σNoise • (1 - Us * Usᴴ) at hfull
  rw [hfull, hsub_diag, Matrix.add_mulVec, Matrix.smul_mulVec, hP_fix, Matrix.smul_mulVec,
    Matrix.sub_mulVec, Matrix.one_mulVec, hP_fix, sub_self, smul_zero, add_zero]

/-- BGVCF-STAP optimal MVDR weight vector (Algorithm 1 Step 8) for estimated covariance `R_hat`
and target frequencies `(fdt, fst)`. -/
def bgvcfStapWeight {M N : ℕ} (R_hat : Matrix (Fin (M * N)) (Fin (M * N)) ℂ)
    (fdt fst : ℝ) : Fin (M * N) → ℂ :=
  stapOptWeight R_hat (spaceTimeSteeringVec M N fdt fst)

/-- Definitional expansion of `bgvcfStapWeight`. -/
theorem bgvcfStapWeight_def {M N : ℕ} (R_hat : Matrix (Fin (M * N)) (Fin (M * N)) ℂ)
    (fdt fst : ℝ) :
    bgvcfStapWeight R_hat fdt fst = stapOptWeight R_hat (spaceTimeSteeringVec M N fdt fst) := by
  unfold bgvcfStapWeight; rfl

/-- BGVCF-STAP filter scalar output (Algorithm 1 Step 9) $y = \mathbf{w}^H \mathbf{x}$. -/
def bgvcfStapOutput {M N : ℕ} (R_hat : Matrix (Fin (M * N)) (Fin (M * N)) ℂ)
    (fdt fst : ℝ) (x : Fin (M * N) → ℂ) : ℂ :=
  stapFilterOutput (bgvcfStapWeight R_hat fdt fst) x

/-- Definitional expansion of `bgvcfStapOutput`. -/
theorem bgvcfStapOutput_def {M N : ℕ} (R_hat : Matrix (Fin (M * N)) (Fin (M * N)) ℂ)
    (fdt fst : ℝ) (x : Fin (M * N) → ℂ) :
    bgvcfStapOutput R_hat fdt fst x = stapFilterOutput (bgvcfStapWeight R_hat fdt fst) x := by
  unfold bgvcfStapOutput; rfl

/-- Distortionless unit target response of `bgvcfStapWeight` on
`spaceTimeSteeringVec M N fdt fst`. -/
theorem bgvcfStapWeight_constraint {M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    {R_hat : Matrix (Fin (M * N)) (Fin (M * N)) ℂ} (hR : R_hat.PosDef) (fdt fst : ℝ) :
    stapFilterOutput (bgvcfStapWeight R_hat fdt fst) (spaceTimeSteeringVec M N fdt fst) = 1 :=
  stapOptWeight_spaceTimeSteeringVec_constraint hM hN hR fdt fst

/-- Exact target amplitude recovery when filtering `snapshotH1 - snapshotH0`. -/
theorem bgvcfStapOutput_snapshotH1_sub_snapshotH0 {M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    {R_hat : Matrix (Fin (M * N)) (Fin (M * N)) ℂ} (hR : R_hat.PosDef) (at_ : ℂ)
    (fdt fst : ℝ) (c n : Fin (M * N) → ℂ) :
    bgvcfStapOutput R_hat fdt fst (snapshotH1 (targetSnapshot M N at_ fdt fst) c n) -
      bgvcfStapOutput R_hat fdt fst (snapshotH0 c n) = at_ :=
  stapFilterOutput_snapshotH1_sub_snapshotH0 hR (spaceTimeSteeringVec_ne_zero hM hN fdt fst)
    at_ c n

/-- Strict unique global MVDR optimality of `bgvcfStapWeight`. -/
theorem bgvcfStapWeight_isUniqueGlobalMin {M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    {R_hat : Matrix (Fin (M * N)) (Fin (M * N)) ℂ} (hR : R_hat.PosDef) (fdt fst : ℝ)
    {w : Fin (M * N) → ℂ} (hw : stapFilterOutput w (spaceTimeSteeringVec M N fdt fst) = 1) :
    filterOutputPower R_hat (bgvcfStapWeight R_hat fdt fst) ≤ filterOutputPower R_hat w ∧
      (filterOutputPower R_hat w = filterOutputPower R_hat (bgvcfStapWeight R_hat fdt fst) ↔
        w = bgvcfStapWeight R_hat fdt fst) :=
  isUniqueGlobalMin_stapOptWeight_spaceTimeSteeringVec hM hN hR fdt fst hw

/-! ### 4. 4 × 4 Errata Bridges and Joint Intended-Domain Non-Vacuity -/

/-- **Errata 1 `4 × 4` ($M = 2, N = 2$) Bridge**: the `4 × 4` matrix produced by the printed
multiplicative lag formula on the `4`-sample snapshot `witnessSnapshot` fails positive definiteness
(and `IsTHPD`) because its leading `3 × 3` principal submatrix is `printedMultToeplitz 3`, while
`verblunskyToeplitz 4` on a 4-sample snapshot with contractive reflection coefficients produces a
genuine `4 × 4` `IsTHPD` matrix. -/
theorem not_posDef_printedMultToeplitz_four_witness :
    ¬ (printedMultToeplitz 4 (snapshotPower witnessSnapshot) witnessReflectionSeq).PosDef ∧
      ¬ IsTHPD (printedMultToeplitz 4 (snapshotPower witnessSnapshot) witnessReflectionSeq) ∧
      IsTHPD (verblunskyToeplitz 4 1 (fun _ ↦ (0 : ℂ))) := by
  have hnot3 :
      ¬ (printedMultToeplitz 3 (snapshotPower witnessSnapshot) witnessReflectionSeq).PosDef :=
    not_posDef_printedMultToeplitz_witness.2.2.2.2
  have hsub :
      (printedMultToeplitz 4 (snapshotPower witnessSnapshot) witnessReflectionSeq).submatrix
        (fun k : Fin 3 ↦ (⟨k.1, by omega⟩ : Fin 4))
        (fun k : Fin 3 ↦ (⟨k.1, by omega⟩ : Fin 4)) =
      printedMultToeplitz 3 (snapshotPower witnessSnapshot) witnessReflectionSeq := by
    rw [printedMultToeplitz_def, printedMultToeplitz_def]
    exact hermitianToeplitz_submatrix_add 3 4 0 (by omega)
      (snapshotPower witnessSnapshot)
      (printedMultLag (snapshotPower witnessSnapshot) witnessReflectionSeq)
  have hnot4 :
      ¬ (printedMultToeplitz 4 (snapshotPower witnessSnapshot) witnessReflectionSeq).PosDef := by
    intro hpd4
    have hinj : Function.Injective (fun k : Fin 3 ↦ (⟨k.1, by omega⟩ : Fin 4)) := by
      intro a b hab
      ext
      simpa using congrArg Fin.val hab
    have hpd3 := hpd4.submatrix hinj
    rw [hsub] at hpd3
    exact hnot3 hpd3
  refine ⟨hnot4, fun h ↦ hnot4 h.posDef, ?_⟩
  exact isTHPD_verblunskyToeplitz (n := 4) (by omega) one_pos fun j _ ↦ by simp

/-- **Errata 2 `IsTHPD` Bridge**: links `errata2THPDMatrix` from `GrassmannVCF.lean` directly to
`IsTHPD` from `ToeplitzBurg.lean`. -/
theorem isTHPD_errata2THPDMatrix : IsTHPD errata2THPDMatrix :=
  IsTHPD.of_isToeplitz_posDef errata2THPDMatrix_toeplitz errata2THPDMatrix_posDef

private lemma verblunskyToeplitz_diag_const (n : ℕ) {c : ℝ} (_hc : 0 < c) :
    verblunskyToeplitz n c (fun _ ↦ (0 : ℂ)) = (c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  ext i j
  rw [verblunskyToeplitz_def]
  rcases eq_or_ne i j with rfl | hij
  · simp
  · have hlag : ∀ k, 1 ≤ k → verblunskyLag c (fun _ ↦ (0 : ℂ)) k = 0 := by
      intro k hk
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        match k with
        | 0 => omega
        | 1 => rw [verblunskyLag_one]; simp
        | m + 2 =>
          rw [verblunskyLag_add_two]
          have hα : (fun a : Fin (m + 1) ↦ verblunskyLag c (fun _ ↦ (0 : ℂ)) (a.1 + 1)) = 0 := by
            ext a
            exact ih (a.1 + 1) (by omega) (by omega)
          rw [hα]
          simp
    rcases lt_trichotomy (i : ℕ) (j : ℕ) with hlt | heq | hgt
    · rw [hermitianToeplitz_apply_of_lt c _ hlt, hlag ((j : ℕ) - (i : ℕ)) (by omega)]
      simp [Matrix.one_apply_ne hij]
    · exact absurd (Fin.ext heq) hij
    · rw [hermitianToeplitz_apply_of_gt c _ hgt, hlag ((i : ℕ) - (j : ℕ)) (by omega)]
      simp [Matrix.one_apply_ne hij]

private def pathAdj4 : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j ↦ if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then 1 else 0

private def targetCov4 : Matrix (Fin 4) (Fin 4) ℂ :=
  (5 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) + pathAdj4

private lemma targetCov4_isToeplitz : targetCov4.IsToeplitz := by
  intro i j i' j' h
  simp only [targetCov4, pathAdj4, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.of_apply, smul_eq_mul]
  have hij : i = j ↔ i' = j' := by
    simp only [Fin.ext_iff]
    omega
  have hadj : ((i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ)) ↔
      ((i' : ℕ) + 1 = (j' : ℕ) ∨ (j' : ℕ) + 1 = (i' : ℕ)) := by
    omega
  simp [hij, hadj]

private lemma targetCov4_isHermitian : targetCov4.IsHermitian := by
  ext i j
  simp only [targetCov4, pathAdj4, Matrix.conjTranspose_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    have hadj : ((j : ℕ) + 1 = (i : ℕ) ∨ (i : ℕ) + 1 = (j : ℕ)) ↔
        ((i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ)) := or_comm
    by_cases h1 : (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ)
    · have h2 := hadj.mpr h1
      simp [hij, hji, h1, h2]
    · have h2 : ¬ ((j : ℕ) + 1 = (i : ℕ) ∨ (i : ℕ) + 1 = (j : ℕ)) := fun h ↦ h1 (hadj.mp h)
      simp [hij, hji, h1, h2]

private lemma neg_norm_sq_le_two_re_star_mul (a b : ℂ) :
    -(‖a‖ ^ 2 + ‖b‖ ^ 2) ≤ 2 * (star a * b).re := by
  have h0 : 0 ≤ ‖a + b‖ ^ 2 := sq_nonneg _
  have hexp : ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * (star a * b).re := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq]
    simp only [RCLike.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  linarith

private lemma targetCov4_posDef : targetCov4.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨targetCov4_isHermitian, fun x hx ↦ ?_⟩
  have hre : (star x ⬝ᵥ (targetCov4 *ᵥ x)).re =
      5 * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 + ‖x 2‖ ^ 2 + ‖x 3‖ ^ 2) +
        2 * (star (x 0) * x 1).re + 2 * (star (x 1) * x 2).re + 2 * (star (x 2) * x 3).re := by
    simp only [targetCov4, pathAdj4, dotProduct, Matrix.mulVec, Fin.sum_univ_four,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, Pi.star_apply,
      RCLike.star_def]
    simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    norm_num
    ring
  have h01 := neg_norm_sq_le_two_re_star_mul (x 0) (x 1)
  have h12 := neg_norm_sq_le_two_re_star_mul (x 1) (x 2)
  have h23 := neg_norm_sq_le_two_re_star_mul (x 2) (x 3)
  have hpos_sum : 0 < ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 + ‖x 2‖ ^ 2 + ‖x 3‖ ^ 2 := by
    by_contra hle
    push Not at hle
    set n0 := ‖x 0‖
    set n1 := ‖x 1‖
    set n2 := ‖x 2‖
    set n3 := ‖x 3‖
    have hn0 : n0 = 0 := by nlinarith [sq_nonneg n0, sq_nonneg n1, sq_nonneg n2, sq_nonneg n3]
    have hn1 : n1 = 0 := by nlinarith [sq_nonneg n0, sq_nonneg n1, sq_nonneg n2, sq_nonneg n3]
    have hn2 : n2 = 0 := by nlinarith [sq_nonneg n0, sq_nonneg n1, sq_nonneg n2, sq_nonneg n3]
    have hn3 : n3 = 0 := by nlinarith [sq_nonneg n0, sq_nonneg n1, sq_nonneg n2, sq_nonneg n3]
    have h0 : x 0 = 0 := norm_eq_zero.mp hn0
    have h1 : x 1 = 0 := norm_eq_zero.mp hn1
    have h2 : x 2 = 0 := norm_eq_zero.mp hn2
    have h3 : x 3 = 0 := norm_eq_zero.mp hn3
    apply hx
    ext i
    fin_cases i <;> simp [h0, h1, h2, h3]
  rw [Complex.pos_iff]
  have hlower : 3 * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 + ‖x 2‖ ^ 2 + ‖x 3‖ ^ 2) ≤
      (star x ⬝ᵥ (targetCov4 *ᵥ x)).re := by
    nlinarith [sq_nonneg ‖x 0‖, sq_nonneg ‖x 3‖]
  refine ⟨by linarith, ?_⟩
  exact (targetCov4_isHermitian.im_star_dotProduct_mulVec_self x).symm

private lemma targetCov4_isTHPD : IsTHPD targetCov4 :=
  IsTHPD.of_isToeplitz_posDef targetCov4_isToeplitz targetCov4_posDef

private lemma minEigenvalueBrauerRadius_targetCov4_gt :
    3 / 2 < minEigenvalueBrauerRadius targetCov4 targetCov4_isHermitian := by
  let φ : ℝ := (1 + Real.sqrt 5) / 2
  have hφ_sq : φ ^ 2 = φ + 1 := by
    dsimp [φ]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]
  have hφ_sqC : (φ : ℂ) ^ 2 = (φ : ℂ) + 1 := by exact_mod_cast hφ_sq
  let v : Fin 4 → ℂ := ![(1 : ℂ), (φ : ℂ), (φ : ℂ), (1 : ℂ)]
  have hv_ne : v ≠ 0 := fun h ↦ by simpa [v] using congr_fun h 0
  have hAv : targetCov4 *ᵥ v = ((5 : ℂ) + (φ : ℂ)) • v := by
    ext i
    fin_cases i
    · simp only [targetCov4, pathAdj4, v, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, Pi.smul_apply,
        smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three]
      norm_num
    · simp only [targetCov4, pathAdj4, v, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, Pi.smul_apply,
        smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three]
      norm_num
      linear_combination -hφ_sqC
    · simp only [targetCov4, pathAdj4, v, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, Pi.smul_apply,
        smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three]
      norm_num
      linear_combination -hφ_sqC
    · simp only [targetCov4, pathAdj4, v, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, Pi.smul_apply,
        smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three]
      norm_num
      ring
  have heig : Module.End.HasEigenvalue (Matrix.toLin' targetCov4) ((5 : ℂ) + (φ : ℂ)) :=
    Module.End.hasEigenvalue_of_hasEigenvector ⟨by simpa [Matrix.toLin'_apply] using hAv, hv_ne⟩
  have hmem : ((5 : ℂ) + (φ : ℂ)) ∈ spectrum ℂ targetCov4 :=
    Matrix.spectrum_toLin' targetCov4 ▸ heig.mem_spectrum
  have hball := spectrum_subset_closedBall_minEigenvalueBrauerRadius targetCov4
    targetCov4_isHermitian hmem
  rw [Metric.mem_closedBall, dist_eq_norm] at hball
  have h00 : targetCov4 0 0 = 5 := by simp [targetCov4, pathAdj4]
  have hφ_pos : 0 < φ := by
    dsimp [φ]
    positivity
  rw [h00, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hφ_pos.le] at hball
  have hsqrt5 : 2 < Real.sqrt 5 := by
    have hlt : (2 : ℝ) ^ 2 < Real.sqrt 5 ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]
      norm_num
    exact lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg 5) hlt
  have hφ_gt : 3 / 2 < φ := by
    dsimp [φ]
    linarith
  exact hφ_gt.trans_le hball

/-- End-to-end **intended-domain joint non-vacuity theorem** for BGVCF-STAP on an `M = 2` element,
`N = 2` pulse (`K = MN = 4`) airborne side-looking ULA radar configuration, subspace rank `s = 1`,
`Q = 3` training range cells (two clutter samples and one target-contaminated sample), positive Burg
regularization parameter `ψ₁ > 0`, and target steering vector `spaceTimeSteeringVec 2 2 (1/4) 0`. -/
theorem bgvcf_stap_intended_domain_nonvacuity :
    ∃ (ψ₁ ρ σNoise lam0 : ℝ) (a_t : ℂ)
      (R : Fin 3 → Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℂ)
      (hTHPD : ∀ q, IsTHPD (R q))
      (c_vec n_vec : Fin (2 * 2) → ℂ),
      0 < ψ₁ ∧ 0 < ρ ∧ 0 < σNoise ∧ σNoise < lam0 ∧
      (∀ q, spectrum ℂ (R q) ⊆ brauerUnionRegion (R q)) ∧
      let c : Fin 3 → ℝ := fun q ↦ brauerCenter (R q)
      let TB : ℝ := brauerClusterThreshold c ρ
      let rad : Fin 3 → ℝ := fun q ↦ minEigenvalueBrauerRadius (R q) (hTHPD q).isHermitian
      1 < TB ∧ TB < 3 / 2 ∧
      screenClutterIndices TB rad = {0, 1} ∧
      screenTargetIndices TB rad = {2} ∧
      let w : Fin 2 → ℝ := fun _ ↦ 1 / 2
      let Rclut : Fin 2 → Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℂ := ![R 0, R 1]
      let hRclut : ∀ q : Fin 2, IsTHPD (Rclut q) := fun q ↦ by
        fin_cases q
        · exact hTHPD 0
        · exact hTHPD 1
      let Wq : Fin 2 → TauCeti.finiteGrassmannian ℂ 1 (2 * 2) :=
        fun q ↦ thpdGrassmannPoint (Rclut q) (hRclut q).isHermitian (by omega)
      IsTHPD (weightedEuclideanMean w Rclut) ∧
      ∃ W_opt : TauCeti.finiteGrassmannian ℂ 1 (2 * 2),
        (∀ W, gvcfObjective w Wq W_opt ≤ gvcfObjective w Wq W) ∧
        let R_hat := reconstructGrassmannCov W_opt (fun _ ↦ lam0) σNoise
        R_hat.IsHermitian ∧ R_hat.PosDef ∧
        stapFilterOutput (bgvcfStapWeight R_hat (1 / 4) 0)
          (spaceTimeSteeringVec 2 2 (1 / 4) 0) = 1 ∧
        bgvcfStapOutput R_hat (1 / 4) 0
          (snapshotH1 (targetSnapshot 2 2 a_t (1 / 4) 0) c_vec n_vec) -
          bgvcfStapOutput R_hat (1 / 4) 0 (snapshotH0 c_vec n_vec) = a_t := by
  let x₀ : Fin 4 → ℂ := ![(2 : ℂ), 0, 0, 0]
  let x₁ : Fin 4 → ℂ := ![(4 : ℂ), 0, 0, 0]
  have hP₀ : snapshotPower x₀ = 1 := by
    rw [snapshotPower_def, Fin.sum_univ_four]
    simp [x₀]
    norm_num
  have hP₁ : snapshotPower x₁ = 4 := by
    rw [snapshotPower_def, Fin.sum_univ_four]
    simp [x₁]
    norm_num
  let R₀ : Matrix (Fin 4) (Fin 4) ℂ := verblunskyToeplitz 4 (snapshotPower x₀) (fun _ ↦ 0)
  let R₁ : Matrix (Fin 4) (Fin 4) ℂ := verblunskyToeplitz 4 (snapshotPower x₁) (fun _ ↦ 0)
  have hR₀_eq : R₀ = (1 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    dsimp [R₀]
    rw [hP₀]
    exact verblunskyToeplitz_diag_const 4 zero_lt_one
  have hR₁_eq : R₁ = (4 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    dsimp [R₁]
    rw [hP₁]
    exact verblunskyToeplitz_diag_const 4 (by norm_num)
  let R : Fin 3 → Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℂ := ![R₀, R₁, targetCov4]
  have hTHPD : ∀ q : Fin 3, IsTHPD (R q) := by
    intro q
    fin_cases q
    · exact isTHPD_verblunskyToeplitz (n := 4) (by omega) (by linarith) fun j _ ↦ by simp
    · exact isTHPD_verblunskyToeplitz (n := 4) (by omega) (by linarith) fun j _ ↦ by simp
    · exact targetCov4_isTHPD
  refine ⟨1 / (64 * Real.pi ^ 2), 1, 1, 5, 1, R, hTHPD, 0, 0, ?_, zero_lt_one, zero_lt_one,
    by norm_num, ?_, ?_⟩
  · positivity
  · intro q
    exact toeplitz_spectrum_subset_brauerUnionRegion (by omega) (hTHPD q).isToeplitz
  · dsimp only
    set c : Fin 3 → ℝ := fun q ↦ brauerCenter (R q)
    set TB : ℝ := brauerClusterThreshold c 1
    set rad : Fin 3 → ℝ := fun q ↦ minEigenvalueBrauerRadius (R q) (hTHPD q).isHermitian
    have hc0 : c 0 = 1 := by simp [c, R, hR₀_eq, brauerCenter_def]
    have hc1 : c 1 = 4 := by simp [c, R, hR₁_eq, brauerCenter_def]
    have hc2 : c 2 = 5 := by simp [c, R, targetCov4, pathAdj4, brauerCenter_def]
    have hc_pos : ∀ q, 0 < c q := fun q ↦ by
      fin_cases q <;> simp [hc0, hc1, hc2]
    have hgm_pos : 0 < geomMeanCenters c := geomMeanCenters_pos hc_pos
    have ham : arithMeanCenters c = 10 / 3 := by
      rw [arithMeanCenters_def, Fin.sum_univ_three, hc0, hc1, hc2]
      norm_num
    have hgm_cube : geomMeanCenters c ^ 3 = 20 := by
      rw [geomMeanCenters_def, Fin.prod_univ_three, hc0, hc1, hc2]
      norm_num
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by norm_num)]
      norm_num
    have hTB_eq : TB = (10 / 3) / geomMeanCenters c := by
      change brauerClusterThreshold c 1 = (10 / 3) / geomMeanCenters c
      rw [brauerClusterThreshold_def, ham, mul_one]
    have hTB_gt1 : 1 < TB := by
      rw [hTB_eq, one_lt_div hgm_pos]
      have hlt : geomMeanCenters c ^ 3 < (10 / 3 : ℝ) ^ 3 := by
        rw [hgm_cube]
        norm_num
      exact lt_of_pow_lt_pow_left₀ 3 (by norm_num) hlt
    have hTB_lt : TB < 3 / 2 := by
      rw [hTB_eq, div_lt_iff₀ hgm_pos]
      have hlt : (10 / 3 : ℝ) ^ 3 < (3 / 2 * geomMeanCenters c) ^ 3 := by
        rw [mul_pow, hgm_cube]
        norm_num
      exact lt_of_pow_lt_pow_left₀ 3 (mul_nonneg (by norm_num) hgm_pos.le) hlt
    have hrad0 : rad 0 = 0 := by
      apply le_antisymm _ (minEigenvalueBrauerRadius_nonneg _ _)
      have hle := minEigenvalueBrauerRadius_le_brauerDiskRadius (by omega)
        (hTHPD 0).isToeplitz (hTHPD 0).isHermitian
      refine hle.trans ((brauerDiskRadius_le_max_offDiagRowSum (R 0)).trans ?_)
      rw [Finset.sup'_le_iff]
      intro i _
      rw [Matrix.offDiagRowSum_def]
      have hzero : ∀ j ∈ Finset.univ.erase i, ‖R 0 i j‖ = 0 := fun j hj ↦ by
        simp [R, hR₀_eq, (Finset.ne_of_mem_erase hj).symm]
      rw [Finset.sum_eq_zero hzero]
    have hrad1 : rad 1 = 0 := by
      apply le_antisymm _ (minEigenvalueBrauerRadius_nonneg _ _)
      have hle := minEigenvalueBrauerRadius_le_brauerDiskRadius (by omega)
        (hTHPD 1).isToeplitz (hTHPD 1).isHermitian
      refine hle.trans ((brauerDiskRadius_le_max_offDiagRowSum (R 1)).trans ?_)
      rw [Finset.sup'_le_iff]
      intro i _
      rw [Matrix.offDiagRowSum_def]
      have hzero : ∀ j ∈ Finset.univ.erase i, ‖R 1 i j‖ = 0 := fun j hj ↦ by
        simp [R, hR₁_eq, (Finset.ne_of_mem_erase hj).symm]
      rw [Finset.sum_eq_zero hzero]
    have hrad2_gt : 3 / 2 < rad 2 := by
      have hR2 : R 2 = targetCov4 := rfl
      simpa [rad, hR2] using minEigenvalueBrauerRadius_targetCov4_gt
    have hclut : screenClutterIndices TB rad = {0, 1} := by
      ext q
      rw [mem_screenClutterIndices_iff, Finset.mem_insert, Finset.mem_singleton]
      fin_cases q
      · simp [hrad0, zero_lt_one.trans hTB_gt1]
      · simp [hrad1, zero_lt_one.trans hTB_gt1]
      · simp [not_lt.mpr (hTB_lt.le.trans hrad2_gt.le)]
    have htarg : screenTargetIndices TB rad = {2} := by
      ext q
      rw [mem_screenTargetIndices_iff, Finset.mem_singleton]
      fin_cases q
      · simp [not_le.mpr (by linarith : rad 0 < TB)]
      · simp [not_le.mpr (by linarith : rad 1 < TB)]
      · simp [hTB_lt.le.trans hrad2_gt.le]
    let w : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let Rclut : Fin 2 → Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℂ := ![R 0, R 1]
    let hRclut : ∀ q : Fin 2, IsTHPD (Rclut q) := fun q ↦ by
      fin_cases q
      · exact hTHPD 0
      · exact hTHPD 1
    let Wq : Fin 2 → TauCeti.finiteGrassmannian ℂ 1 (2 * 2) :=
      fun q ↦ thpdGrassmannPoint (Rclut q) (hRclut q).isHermitian (by omega)
    have hmean : IsTHPD (weightedEuclideanMean w Rclut) :=
      isTHPD_weightedEuclideanMean (by omega) (fun _ ↦ by norm_num) Rclut hRclut
    obtain ⟨W_opt, hW_opt⟩ := exists_isMinOn_gvcfObjective (by omega : 1 ≤ 2 * 2) w Wq
    let R_hat := reconstructGrassmannCov W_opt (fun _ ↦ (5 : ℝ)) 1
    have hR_hat_H : R_hat.IsHermitian := isHermitian_reconstructGrassmannCov _ _ _
    have hR_hat_PD : R_hat.PosDef :=
      posDef_reconstructGrassmannCov _ (fun _ ↦ by norm_num) zero_lt_one
    refine ⟨hTB_gt1, hTB_lt, hclut, htarg, hmean, W_opt, hW_opt, hR_hat_H, hR_hat_PD,
      bgvcfStapWeight_constraint (by omega) (by omega) hR_hat_PD (1 / 4) 0,
      bgvcfStapOutput_snapshotH1_sub_snapshotH0 (by omega) (by omega) hR_hat_PD 1 (1 / 4) 0 0 0⟩

end Papers.arxiv_2501_03255
