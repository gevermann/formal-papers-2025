module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Egor Shulgin, Sultan AlRashed (Alrashed),
   Francesco Orabona, and Peter Richtárik, "Beyond the Ideal: Analyzing the Inexact Muon Update",
   arXiv:2510.19933 (v1), https://arxiv.org/abs/2510.19933.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.NuclearNorm
public import Papers.arxiv_2510_19933.Defs
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.OpNorm
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Analysis.Matrix.Polar

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Spectral Steepest Descent, Trace Duality, and Newton–Schulz LMO Error Bounds

Matrix spectral-norm geometry underlying the idealized and inexact Muon updates under standard
Lean axioms: the spectral-norm / nuclear-norm dual pair on finite real matrices with respect to
the Frobenius inner product, the sharp nuclear-to-Frobenius norm compatibility bound with
constant $\rho = \sqrt{\min(m, n)}$, exact Linear Minimization Oracle (LMO) directions via
singular value decomposition and polar decomposition, and the quantitative quadratic convergence
error bound for iterates of the cubic Newton–Schulz polynomial justifying the additive inexact
LMO model.

## Main declarations

* `Papers.«arxiv-2510.19933».matrixOpNorm`, `Papers.«arxiv-2510.19933».matrixOpNorm_def`,
  `Papers.«arxiv-2510.19933».matrixOpNorm_zero`, `Papers.«arxiv-2510.19933».matrixOpNorm_nonneg`,
  `Papers.«arxiv-2510.19933».matrixOpNorm_smul`, `Papers.«arxiv-2510.19933».matrixOpNorm_neg`,
  `Papers.«arxiv-2510.19933».matrixOpNorm_add_le`,
  `Papers.«arxiv-2510.19933».matrixOpNorm_unitary_mul_mul_unitary`,
  `Papers.«arxiv-2510.19933».matrixOpNorm_diagonal_le`,
  `Papers.«arxiv-2510.19933».matrixOpNorm_le_frobenius`,
  `Papers.«arxiv-2510.19933».continuous_matrixOpNorm`: matrix spectral norm and its algebraic,
  unitary-invariance, Frobenius-comparison, and continuity properties.
* `Papers.«arxiv-2510.19933».isDualNormPair_matrixOpNorm_nuclear`,
  `Papers.«arxiv-2510.19933».matrixNuclearNorm_le_sqrt_min_mul_frobenius`: trace duality between
  `matrixOpNorm` and `Matrix.nuclearNorm`, and Frobenius norm compatibility with
  $\rho = \sqrt{\min(m, n)}$.
* `Papers.«arxiv-2510.19933».isExactLMO_matrixOpNorm_of_compactSVD`,
  `Papers.«arxiv-2510.19933».exists_isExactLMO_matrixOpNorm_rect`,
  `Papers.«arxiv-2510.19933».isExactLMO_matrixOpNorm_of_svd`,
  `Papers.«arxiv-2510.19933».isExactLMO_matrixOpNorm_svd`,
  `Papers.«arxiv-2510.19933».exists_isExactLMO_matrixOpNorm`,
  `Papers.«arxiv-2510.19933».isExactLMO_matrixOpNorm_polar`: exact spectral steepest descent
  directions for general rectangular matrices via compact SVD and for square matrices via full SVD
  and orthogonal polar factor.
* `Papers.«arxiv-2510.19933».newtonSchulzStep`, `Papers.«arxiv-2510.19933».newtonSchulzIter`,
  `Papers.«arxiv-2510.19933».newtonSchulzStepRect`,
  `Papers.«arxiv-2510.19933».newtonSchulzIterRect`,
  `Papers.«arxiv-2510.19933».newtonSchulzStep_unitary_mul_diagonal_mul_unitary`,
  `Papers.«arxiv-2510.19933».newtonSchulzIter_unitary_mul_diagonal_mul_unitary`,
  `Papers.«arxiv-2510.19933».newtonSchulzStepRect_isometric_mul_diagonal_mul_transpose`,
  `Papers.«arxiv-2510.19933».newtonSchulzIterRect_isometric_mul_diagonal_mul_transpose`,
  `Papers.«arxiv-2510.19933».one_sub_newtonSchulzScalar_sq`,
  `Papers.«arxiv-2510.19933».isInexactLMO_matrixOpNorm_newtonSchulzIter`,
  `Papers.«arxiv-2510.19933».isInexactLMO_matrixOpNorm_newtonSchulzIter_rect`,
  `Papers.«arxiv-2510.19933».newtonSchulz_error_lt_one`,
  `Papers.«arxiv-2510.19933».tendsto_newtonSchulz_error_atTop`,
  `Papers.«arxiv-2510.19933».inexactLMO_newtonSchulz_fin_two_witness`,
  `Papers.«arxiv-2510.19933».inexactLMO_newtonSchulz_rect_witness`: cubic Newton–Schulz
  iteration, two-sided unitary/isometric equivariance, exact scalar residual identity, quantitative
  `(1 - ℓ ^ 2) ^ (2 ^ t)` inexact LMO error bounds on square and rectangular matrices, and concrete
  `2 × 2` and `2 × 3` witnesses.

## Source correspondence

Read against `arxiv_submission.tex` (`arXiv:2510.19933v1`):
* Eq. (1) and surrounding spectral-norm / nuclear-norm LMO discussion
  (Section 2, lines 126–138; Section 3.2 norm compatibility, line 245):
  `matrixOpNorm`, `isDualNormPair_matrixOpNorm_nuclear`,
  `matrixNuclearNorm_le_sqrt_min_mul_frobenius`, `isExactLMO_matrixOpNorm_of_compactSVD`,
  `exists_isExactLMO_matrixOpNorm_rect`, `isExactLMO_matrixOpNorm_of_svd`,
  `isExactLMO_matrixOpNorm_svd`, `exists_isExactLMO_matrixOpNorm`,
  `isExactLMO_matrixOpNorm_polar`.
* Assumption 1 motivation (Section 2, lines 148–158) and
  Appendix A ("Justification of the Inexact LMO Error Model",
  lines 422–435): `newtonSchulzStep`, `newtonSchulzIter`, `newtonSchulzStepRect`,
  `newtonSchulzIterRect`, `newtonSchulzIter_unitary_mul_diagonal_mul_unitary`,
  `newtonSchulzIterRect_isometric_mul_diagonal_mul_transpose`, `one_sub_newtonSchulzScalar_sq`,
  `isInexactLMO_matrixOpNorm_newtonSchulzIter`, `isInexactLMO_matrixOpNorm_newtonSchulzIter_rect`,
  `newtonSchulz_error_lt_one`, `tendsto_newtonSchulz_error_atTop`.
-/

public section
noncomputable section

namespace Papers.arxiv_2510_19933

open Filter Finset Set Topology
open scoped BigOperators InnerProductSpace Matrix MatrixOrder Matrix.Norms.Frobenius

/-! ### Matrix spectral norm and unitary invariance -/

section MatrixOpNorm

/-- Spectral (operator) norm `‖A‖_op` of a finite real matrix `A : Matrix m n ℝ`. -/
def matrixOpNorm {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) : ℝ :=
  TauCeti.UnitarilyInvariantSeminorm.opNorm ℝ (EuclideanSpace ℝ n) (EuclideanSpace ℝ m)
    (((WithLp.linearEquiv 2 ℝ (n → ℝ)).symm.arrowCongr
      (WithLp.linearEquiv 2 ℝ (m → ℝ)).symm) A.mulVecLin)

/-- Defining formula of `matrixOpNorm` in terms of `Matrix.toEuclideanLin`. -/
theorem matrixOpNorm_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) :
    matrixOpNorm A =
      TauCeti.UnitarilyInvariantSeminorm.opNorm ℝ (EuclideanSpace ℝ n) (EuclideanSpace ℝ m)
        (Matrix.toEuclideanLin A) := by
  exact Eq.refl _

/-- The spectral norm of the zero matrix is `0`. -/
@[simp, grind =]
theorem matrixOpNorm_zero {m n : Type*} [Fintype m] [Fintype n] :
    matrixOpNorm (0 : Matrix m n ℝ) = 0 := by
  classical
  rw [matrixOpNorm_def, map_zero, map_zero]

/-- Nonnegativity of `matrixOpNorm`. -/
theorem matrixOpNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    0 ≤ matrixOpNorm A :=
  apply_nonneg _ _

/-- Absolute scalar homogeneity of `matrixOpNorm`. -/
@[simp, grind =]
theorem matrixOpNorm_smul {m n : Type*} [Fintype m] [Fintype n] (c : ℝ) (A : Matrix m n ℝ) :
    matrixOpNorm (c • A) = |c| * matrixOpNorm A := by
  classical
  rw [matrixOpNorm_def, matrixOpNorm_def, map_smul, map_smul_eq_mul, Real.norm_eq_abs]

/-- Negation invariance of `matrixOpNorm`. -/
@[simp, grind =]
theorem matrixOpNorm_neg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    matrixOpNorm (-A) = matrixOpNorm A := by
  rw [← neg_one_smul ℝ A, matrixOpNorm_smul, abs_neg, abs_one, one_mul]

/-- Subadditivity (triangle inequality) of `matrixOpNorm`. -/
theorem matrixOpNorm_add_le {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    matrixOpNorm (A + B) ≤ matrixOpNorm A + matrixOpNorm B := by
  classical
  rw [matrixOpNorm_def, matrixOpNorm_def, matrixOpNorm_def, map_add]
  exact map_add_le_add _ _ _

/-- Two-sided orthogonal (unitary) invariance of `matrixOpNorm`. -/
theorem matrixOpNorm_unitary_mul_mul_unitary {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (U : Matrix.unitaryGroup m ℝ) (V : Matrix.unitaryGroup n ℝ) (A : Matrix m n ℝ) :
    matrixOpNorm ((U : Matrix m m ℝ) * A * (V : Matrix n n ℝ)) = matrixOpNorm A := by
  rw [matrixOpNorm_def, matrixOpNorm_def]
  refine TauCeti.UnitarilyInvariantSeminorm.map_eq_of_singularValues_eq _ ?_
  rw [Matrix.singularValues_toEuclideanLin_mul_unitary,
    Matrix.singularValues_toEuclideanLin_unitary_mul]

/-- Upper bound `matrixOpNorm (Matrix.diagonal d) ≤ c` whenever `0 ≤ c` and `|d i| ≤ c` for every
diagonal entry `i`. -/
theorem matrixOpNorm_diagonal_le {n : Type*} [Fintype n] [DecidableEq n]
    (d : n → ℝ) {c : ℝ} (hc : 0 ≤ c) (hd : ∀ i, |d i| ≤ c) :
    matrixOpNorm (Matrix.diagonal d) ≤ c := by
  rw [matrixOpNorm_def, TauCeti.UnitarilyInvariantSeminorm.opNorm_apply]
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg x))).1 ?_
  change ‖Matrix.toEuclideanLin (Matrix.diagonal d) x‖ ^ 2 ≤ (c * ‖x‖) ^ 2
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hdi : Matrix.toEuclideanLin (Matrix.diagonal d) x i = d i * x i := by
    rw [← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply]
    simp [Matrix.diagonal]
  rw [hdi, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_pow]
  have hsq : d i ^ 2 ≤ c ^ 2 := by
    rw [← sq_abs (d i)]
    exact sq_le_sq' (by linarith [abs_nonneg (d i)]) (hd i)
  exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

end MatrixOpNorm

/-! ### Spectral / nuclear trace duality and Frobenius norm compatibility -/

section TraceDuality

private lemma abs_trace_transpose_mul_le_matrixOpNorm_mul_nuclear
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (A B : Matrix m n ℝ) :
    |(Aᵀ * B).trace| ≤ matrixOpNorm A * Matrix.nuclearNorm B := by
  open scoped Matrix.Norms.L2Operator in
  have heq : matrixOpNorm A = ‖A‖ := by
    rw [matrixOpNorm_def, TauCeti.UnitarilyInvariantSeminorm.opNorm_apply,
      Matrix.l2_opNorm_def, LinearEquiv.trans_apply]
  open scoped Matrix.Norms.L2Operator in
  exact heq ▸ Matrix.abs_trace_transpose_mul_le_opNorm_mul_nuclearNorm A B

private lemma matrixOpNorm_nuclear_inner_le
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (A B : Matrix m n ℝ) :
    ⟪A, B⟫_ℝ ≤ matrixOpNorm A * Matrix.nuclearNorm B := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (le_abs_self _).trans (abs_trace_transpose_mul_le_matrixOpNorm_mul_nuclear A B)

private lemma exists_matrixOpNorm_le_one_inner_eq
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (B : Matrix m n ℝ) :
    ∃ A : Matrix m n ℝ, matrixOpNorm A ≤ 1 ∧ ⟪A, B⟫_ℝ = Matrix.nuclearNorm B := by
  have hpolar : ∃ A : Matrix m n ℝ, matrixOpNorm A ≤ 1 ∧
      (Aᵀ * B).trace = Matrix.nuclearNorm B := by
    open scoped Matrix.Norms.L2Operator in
    obtain ⟨A, hA, htr⟩ := Matrix.exists_polar_factor_trace_eq B
    refine ⟨A, ?_, htr⟩
    rw [matrixOpNorm_def, TauCeti.UnitarilyInvariantSeminorm.opNorm_apply]
    rw [Matrix.l2_opNorm_def, LinearEquiv.trans_apply] at hA
    exact hA
  obtain ⟨A, hA, htr⟩ := hpolar
  refine ⟨A, hA, ?_⟩
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, htr]

private lemma exists_matrixNuclearNorm_le_one_inner_eq
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) :
    ∃ B : Matrix m n ℝ, Matrix.nuclearNorm B ≤ 1 ∧ ⟪A, B⟫_ℝ = matrixOpNorm A := by
  let T : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m :=
    LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)
  have hop : matrixOpNorm A = ‖T‖ := by
    rw [matrixOpNorm_def, TauCeti.UnitarilyInvariantSeminorm.opNorm_apply]
  by_cases hT0 : ‖T‖ = 0
  · refine ⟨0, by simp only [Matrix.nuclearNorm_zero, zero_le_one], ?_⟩
    rw [inner_zero_right, hop, hT0]
  · have hT_pos : 0 < ‖T‖ := lt_of_le_of_ne (norm_nonneg T) (Ne.symm hT0)
    have hEn : Nontrivial (EuclideanSpace ℝ n) := by
      rcases subsingleton_or_nontrivial (EuclideanSpace ℝ n) with hsub | hnt
      · exact False.elim (hT0 (by simp [Subsingleton.elim T 0]))
      · exact hnt
    have hs_ne : (Metric.sphere (0 : EuclideanSpace ℝ n) 1).Nonempty :=
      NormedSpace.sphere_nonempty.2 zero_le_one
    obtain ⟨v₀, hv₀_mem, hv₀_max⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℝ n) 1).exists_isMaxOn hs_ne
        (continuous_norm.comp T.continuous).continuousOn
    have hv₀_norm : ‖v₀‖ = 1 := by simpa using hv₀_mem
    have hTv₀_eq : ‖T v₀‖ = ‖T‖ := by
      refine le_antisymm (by simpa [hv₀_norm] using T.le_opNorm v₀) ?_
      refine T.opNorm_le_bound (norm_nonneg (T v₀)) fun x ↦ ?_
      by_cases hx0 : x = 0
      · simp [hx0]
      · have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx0
        have hx_mem : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : EuclideanSpace ℝ n) 1 := by
          simp [norm_smul, hx0]
        have hle : ‖T (‖x‖⁻¹ • x)‖ ≤ ‖T v₀‖ := hv₀_max hx_mem
        rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hx_pos.le)] at hle
        exact mul_comm ‖x‖ ‖T v₀‖ ▸ (inv_mul_le_iff₀ hx_pos).1 hle
    have hTv₀_ne : ‖T v₀‖ ≠ 0 := hTv₀_eq ▸ hT0
    let u₀ : EuclideanSpace ℝ m := (‖T v₀‖)⁻¹ • (T v₀)
    have hu₀_norm : ‖u₀‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)), inv_mul_cancel₀ hTv₀_ne]
    refine ⟨Matrix.vecMulVec u₀.ofLp v₀.ofLp, ?_, ?_⟩
    · rw [Matrix.nuclearNorm_vecMulVec, WithLp.toLp_ofLp, WithLp.toLp_ofLp, hu₀_norm, hv₀_norm,
        mul_one]
    · have hinner_eq : ⟪A, Matrix.vecMulVec u₀.ofLp v₀.ofLp⟫_ℝ = ⟪u₀, T v₀⟫_ℝ := by
        rw [Matrix.frobenius_real_inner_eq_sum_mul, PiLp.inner_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hTv_apply : (T v₀).ofLp i = ∑ j : n, A i j * v₀.ofLp j := by
          change (Matrix.toEuclideanLin A v₀).ofLp i = ∑ j : n, A i j * v₀.ofLp j
          simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
        simp only [RCLike.inner_apply, conj_trivial, hTv_apply, Matrix.vecMulVec_apply]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [hinner_eq, real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ hTv₀_ne, one_mul, hTv₀_eq, hop]

private lemma frobenius_smul_eq (c : ℝ) {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) :
    let inst := (inferInstance : InnerProductSpace ℝ (Matrix m n ℝ))
    @HSMul.hSMul ℝ (Matrix m n ℝ) (Matrix m n ℝ)
      (@instHSMul ℝ (Matrix m n ℝ)
        (@DistribMulAction.toDistribSMul ℝ (Matrix m n ℝ) _ _
          inst.toNormedSpace.toModule.toDistribMulAction).toSMul) c A =
      c • A := by
  intro inst
  apply ext_inner_right ℝ
  intro B
  rw [real_inner_smul_left, Matrix.frobenius_real_inner_eq_sum_mul,
    Matrix.frobenius_real_inner_eq_sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [mul_assoc]

/-- The spectral norm `matrixOpNorm` and canonical nuclear norm `Matrix.nuclearNorm` form a
dual-norm pair on `Matrix m n ℝ` equipped with the Frobenius inner product. -/
theorem isDualNormPair_matrixOpNorm_nuclear
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] :
    TauCeti.IsDualNormPair (matrixOpNorm (m := m) (n := n)) Matrix.nuclearNorm :=
  TauCeti.IsDualNormPair.of_exists_dual_eq matrixOpNorm_nonneg Matrix.nuclearNorm_nonneg
    (fun c A ↦ by rw [frobenius_smul_eq]; exact matrixOpNorm_smul c A)
    (fun c B ↦ by rw [frobenius_smul_eq]; exact Matrix.nuclearNorm_smul c B)
    matrixOpNorm_nuclear_inner_le
    exists_matrixNuclearNorm_le_one_inner_eq exists_matrixOpNorm_le_one_inner_eq

/-- The spectral norm is dominated by the Frobenius norm: `matrixOpNorm A ≤ ‖A‖`. -/
theorem matrixOpNorm_le_frobenius {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) :
    matrixOpNorm A ≤ ‖A‖ := by
  classical
  obtain ⟨B, hB, hinner⟩ := exists_matrixNuclearNorm_le_one_inner_eq A
  calc matrixOpNorm A = ⟪A, B⟫_ℝ := hinner.symm
    _ ≤ ‖A‖ * ‖B‖ := real_inner_le_norm A B
    _ ≤ ‖A‖ * Matrix.nuclearNorm B :=
        mul_le_mul_of_nonneg_left (Matrix.frobenius_norm_le_nuclearNorm B) (norm_nonneg A)
    _ ≤ ‖A‖ * 1 := mul_le_mul_of_nonneg_left hB (norm_nonneg A)
    _ = ‖A‖ := mul_one ‖A‖

/-- Continuity of `matrixOpNorm` on `Matrix m n ℝ`. -/
theorem continuous_matrixOpNorm {m n : Type*} [Fintype m] [Fintype n] :
    Continuous (matrixOpNorm (m := m) (n := n)) := by
  classical
  exact isDualNormPair_continuous_right_of_le_norm
    (isDualNormPair_matrixOpNorm_nuclear (m := m) (n := n)).symm zero_le_one
    fun A ↦ by simpa only [one_mul] using matrixOpNorm_le_frobenius A

/-- Norm compatibility bound `Matrix.nuclearNorm A ≤ √(min (card m) (card n)) * ‖A‖` comparing the
nuclear norm to the Frobenius norm on `Matrix m n ℝ` with
`ρ = √(min (card m) (card n))`. -/
theorem matrixNuclearNorm_le_sqrt_min_mul_frobenius
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) :
    Matrix.nuclearNorm A ≤ Real.sqrt (min (Fintype.card m) (Fintype.card n)) * ‖A‖ := by
  refine (Matrix.nuclearNorm_le_sqrt_rank_mul_frobenius A).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (norm_nonneg A))
  exact_mod_cast le_min A.rank_le_card_height A.rank_le_card_width

end TraceDuality

/-! ### Exact spectral steepest descent via SVD and polar decomposition -/

section ExactSpectralLMO

/-- **Steepest descent direction via compact SVD (general rectangular matrices)**: if
`G = U * diagonal σ * Vᵀ` for column-orthonormal matrices `U : Matrix m r ℝ` (`Uᵀ * U = 1`) and
`V : Matrix n r ℝ` (`Vᵀ * V = 1`) with nonnegative singular values `0 ≤ σ i`, then `-(U * Vᵀ)` is
an exact LMO solution for `G` under `matrixOpNorm`, achieving Frobenius inner product
`-Matrix.nuclearNorm G`. -/
theorem isExactLMO_matrixOpNorm_of_compactSVD {m n r : Type*}
    [Fintype m] [Fintype n] [Fintype r] [DecidableEq n] [DecidableEq r]
    (G : Matrix m n ℝ) (U : Matrix m r ℝ) (V : Matrix n r ℝ) (σ : r → ℝ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hσ : ∀ i, 0 ≤ σ i)
    (hSVD : G = U * Matrix.diagonal σ * Vᵀ) :
    IsExactLMO matrixOpNorm G (-(U * Vᵀ)) ∧ ⟪G, -(U * Vᵀ)⟫_ℝ = -Matrix.nuclearNorm G := by
  have hD_norm : matrixOpNorm (-(U * Vᵀ)) ≤ 1 := by
    open scoped Matrix.Norms.L2Operator in
    have hnorm : matrixOpNorm (U * Vᵀ) = ‖U * Vᵀ‖ := by
      rw [matrixOpNorm_def, TauCeti.UnitarilyInvariantSeminorm.opNorm_apply,
        Matrix.l2_opNorm_def, LinearEquiv.trans_apply]
    rw [matrixOpNorm_neg, hnorm]
    exact Matrix.l2_opNorm_mul_transpose_le_one_of_transpose_mul_self hU hV
  have hD_inner : ⟪G, -(U * Vᵀ)⟫_ℝ = -Matrix.nuclearNorm G := by
    rw [inner_neg_right, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.trace_transpose,
      Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.trace_transpose_mul_of_svd hU hV hσ hSVD]
  exact ⟨(isExactLMO_iff_inner_eq isDualNormPair_matrixOpNorm_nuclear).2 ⟨hD_norm, hD_inner⟩,
    hD_inner⟩

/-- Every finite real matrix (square or rectangular) admits an exact LMO solution under
`matrixOpNorm`. -/
theorem exists_isExactLMO_matrixOpNorm_rect {m n : Type*}
    [Fintype m] [Fintype n] (G : Matrix m n ℝ) :
    ∃ D : Matrix m n ℝ, IsExactLMO matrixOpNorm G D := by
  classical
  obtain ⟨U, V, σ, hU, hV, hσ, hSVD⟩ := Matrix.exists_compactSVD_pos G
  exact ⟨-(U * Vᵀ),
    (isExactLMO_matrixOpNorm_of_compactSVD G U V σ hU hV (fun i ↦ (hσ i).le) hSVD).1⟩

/-- **Steepest descent direction via general SVD**: if `G = U * diagonal σ * V` for orthogonal
matrices `U, V : Matrix.unitaryGroup (Fin n) ℝ` and nonnegative singular values `0 ≤ σ i`, then
`-(U : Matrix (Fin n) (Fin n) ℝ) * V` is an exact LMO solution for `G` under `matrixOpNorm`
achieving Frobenius inner product `-Matrix.nuclearNorm G`. -/
theorem isExactLMO_matrixOpNorm_of_svd {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (U V : Matrix.unitaryGroup (Fin n) ℝ) (σ : Fin n → ℝ) (hσ : ∀ i, 0 ≤ σ i)
    (hSVD : G = (U : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal σ * V) :
    IsExactLMO matrixOpNorm G (-(U : Matrix (Fin n) (Fin n) ℝ) * V) ∧
      ⟪G, -(U : Matrix (Fin n) (Fin n) ℝ) * V⟫_ℝ = -Matrix.nuclearNorm G := by
  let D : Matrix (Fin n) (Fin n) ℝ := -(U : Matrix (Fin n) (Fin n) ℝ) * V
  have hU_mul : (U : Matrix (Fin n) (Fin n) ℝ)ᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.star_mul_self_of_mem U.2
  have hV_mul : (V : Matrix (Fin n) (Fin n) ℝ) * (V : Matrix (Fin n) (Fin n) ℝ)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.mul_star_self_of_mem V.2
  have hD_norm : matrixOpNorm D ≤ 1 := by
    have hD_eq : D = -((U : Matrix (Fin n) (Fin n) ℝ) *
        Matrix.diagonal (fun _ : Fin n ↦ (1 : ℝ)) * V) := by
      simp [D, Matrix.diagonal_one, neg_mul]
    rw [hD_eq, matrixOpNorm_neg, matrixOpNorm_unitary_mul_mul_unitary]
    exact matrixOpNorm_diagonal_le _ zero_le_one fun _ ↦ by simp
  have hD_inner : ⟪G, D⟫_ℝ = -Matrix.nuclearNorm G := by
    have hD_eq : D = -((U : Matrix (Fin n) (Fin n) ℝ) * V) := neg_mul _ _
    rw [hD_eq, inner_neg_right, Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
    have hG_conj : Gᴴ = (V : Matrix (Fin n) (Fin n) ℝ)ᴴ * Matrix.diagonal σ *
        (U : Matrix (Fin n) (Fin n) ℝ)ᴴ := by
      rw [hSVD, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
      simp
    have htr : (Gᴴ * ((U : Matrix (Fin n) (Fin n) ℝ) * V)).trace = ∑ i : Fin n, σ i := by
      calc (Gᴴ * ((U : Matrix (Fin n) (Fin n) ℝ) * V)).trace
          = ((V : Matrix (Fin n) (Fin n) ℝ)ᴴ * Matrix.diagonal σ *
              ((U : Matrix (Fin n) (Fin n) ℝ)ᴴ * U) * V).trace := by
            rw [hG_conj]
            simp only [Matrix.mul_assoc]
        _ = ((V : Matrix (Fin n) (Fin n) ℝ)ᴴ * Matrix.diagonal σ * V).trace := by
            rw [hU_mul, Matrix.mul_one]
        _ = ((V : Matrix (Fin n) (Fin n) ℝ) * (V : Matrix (Fin n) (Fin n) ℝ)ᴴ *
              Matrix.diagonal σ).trace :=
            Matrix.trace_mul_cycle (V : Matrix (Fin n) (Fin n) ℝ)ᴴ (Matrix.diagonal σ) V
        _ = (Matrix.diagonal σ).trace := by
            rw [hV_mul, Matrix.one_mul]
        _ = ∑ i : Fin n, σ i := Matrix.trace_diagonal σ
    have hU_tr : (U : Matrix (Fin n) (Fin n) ℝ)ᵀ * U = 1 := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hU_mul
    have hVt_tr : ((V : Matrix (Fin n) (Fin n) ℝ)ᵀ)ᵀ * (V : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1 := by
      simpa [Matrix.transpose_transpose, Matrix.conjTranspose_eq_transpose_of_trivial]
        using hV_mul
    have hnuc : Matrix.nuclearNorm G = ∑ i : Fin n, σ i := by
      have hG' : G = (U : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal σ *
          ((V : Matrix (Fin n) (Fin n) ℝ)ᵀ)ᵀ := by
        simpa [Matrix.transpose_transpose] using hSVD
      rw [hG', Matrix.nuclearNorm_of_svd hU_tr hVt_tr hσ]
    rw [htr, hnuc]
  exact ⟨(isExactLMO_iff_inner_eq isDualNormPair_matrixOpNorm_nuclear).2 ⟨hD_norm, hD_inner⟩,
    hD_inner⟩

/-- **Steepest descent direction via canonical SVD**: if
`G = U * diagonal (toEuclideanLin G).singularValues * V`, then
`-(U : Matrix (Fin n) (Fin n) ℝ) * V` is an exact LMO solution for `G` under `matrixOpNorm`,
achieving inner product `-Matrix.nuclearNorm G`. -/
theorem isExactLMO_matrixOpNorm_svd {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (U V : Matrix.unitaryGroup (Fin n) ℝ)
    (hSVD : G = (U : Matrix (Fin n) (Fin n) ℝ) *
      Matrix.diagonal (fun i : Fin n ↦ (Matrix.toEuclideanLin G).singularValues i) * V) :
    IsExactLMO matrixOpNorm G (-(U : Matrix (Fin n) (Fin n) ℝ) * V) ∧
      ⟪G, -(U : Matrix (Fin n) (Fin n) ℝ) * V⟫_ℝ = -Matrix.nuclearNorm G :=
  isExactLMO_matrixOpNorm_of_svd G U V _
    (fun i ↦ (Matrix.toEuclideanLin G).singularValues_nonneg i) hSVD

/-- Every square real matrix admits an exact LMO solution under `matrixOpNorm`. -/
theorem exists_isExactLMO_matrixOpNorm (n : ℕ) (G : Matrix (Fin n) (Fin n) ℝ) :
    ∃ D, IsExactLMO matrixOpNorm G D := by
  obtain ⟨U, V, hSVD⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary G
  exact ⟨-(U : Matrix (Fin n) (Fin n) ℝ) * V,
    (isExactLMO_matrixOpNorm_svd G U V
      (by simpa only [RCLike.ofReal_real_eq_id, id_eq] using hSVD)).1⟩

/-- **Steepest descent direction via polar decomposition**: for an invertible real matrix
`G : Matrix.GeneralLinearGroup (Fin n) ℝ`, the negative orthogonal polar factor
`-(Units.polarUnitary G : Matrix (Fin n) (Fin n) ℝ)` is an exact LMO solution for `G` under
`matrixOpNorm`. -/
theorem isExactLMO_matrixOpNorm_polar {n : ℕ} (G : Matrix.GeneralLinearGroup (Fin n) ℝ) :
    IsExactLMO matrixOpNorm (G : Matrix (Fin n) (Fin n) ℝ)
      (-(Units.polarUnitary G : Matrix (Fin n) (Fin n) ℝ)) := by
  let Gm : Matrix (Fin n) (Fin n) ℝ := G
  obtain ⟨U, V, hSVD⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary Gm
  have hSVD' : Gm = (U : Matrix (Fin n) (Fin n) ℝ) *
      Matrix.diagonal (fun i : Fin n ↦ (Matrix.toEuclideanLin Gm).singularValues i) * V := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using hSVD
  let σ : Fin n → ℝ := fun i ↦ (Matrix.toEuclideanLin Gm).singularValues i
  have hdet_ne : Gm.det ≠ 0 := Matrix.GeneralLinearGroup.det_ne_zero G
  have hσ_ne : ∀ i : Fin n, σ i ≠ 0 := by
    intro i hi
    have hdet_eq : Gm.det = (U : Matrix (Fin n) (Fin n) ℝ).det *
        (∏ j : Fin n, σ j) * (V : Matrix (Fin n) (Fin n) ℝ).det := by
      rw [hSVD', Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    have hprod_zero : ∏ j : Fin n, σ j = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hi
    rw [hprod_zero, mul_zero, zero_mul] at hdet_eq
    exact hdet_ne hdet_eq
  have hσ_pos : ∀ i : Fin n, 0 < σ i := fun i ↦
    lt_of_le_of_ne ((Matrix.toEuclideanLin Gm).singularValues_nonneg i) (Ne.symm (hσ_ne i))
  let P : Matrix (Fin n) (Fin n) ℝ :=
    (U : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal σ * star (U : Matrix (Fin n) (Fin n) ℝ)
  have hP : P.PosDef :=
    (Matrix.IsUnit.posDef_star_right_conjugate_iff Unitary.isUnit_coe).2
      (Matrix.PosDef.diagonal hσ_pos)
  have hPUV : P * ((U * V : Matrix.unitaryGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = Gm := by
    calc P * ((U * V : Matrix.unitaryGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)
        = (U : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal σ *
            (star (U : Matrix (Fin n) (Fin n) ℝ) * U) * V := by
          simp only [P, Submonoid.coe_mul, Matrix.mul_assoc]
      _ = Gm := by
          rw [Unitary.star_mul_self_of_mem U.2, Matrix.mul_one, ← hSVD']
  obtain ⟨_, -, huniq⟩ := Matrix.GeneralLinearGroup.existsUnique_posDef_mul_unitary G
  have h1 := huniq ⟨_, Units.polarUnitary G⟩
    ⟨Matrix.GeneralLinearGroup.posDef_sqrt_mul_star G, Units.sqrt_mul_star_mul_polarUnitary G⟩
  have h2 := huniq ⟨P, U * V⟩ ⟨hP, hPUV⟩
  have hW : Units.polarUnitary G = U * V := congrArg Prod.snd (h1.trans h2.symm)
  have hD : -(Units.polarUnitary G : Matrix (Fin n) (Fin n) ℝ) =
      -(U : Matrix (Fin n) (Fin n) ℝ) * V := by
    rw [hW, Submonoid.coe_mul, neg_mul]
  rw [hD]
  exact (isExactLMO_matrixOpNorm_svd Gm U V hSVD').1

end ExactSpectralLMO

/-! ### Cubic Newton–Schulz iteration and quantitative inexact LMO error bound -/

section NewtonSchulz

/-- One step of the cubic Newton–Schulz polar-factor iteration
`X ↦ (3 / 2) • X - (1 / 2) • (X * Xᴴ * X)` on `n × n` real matrices. -/
def newtonSchulzStep {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (3 / 2 : ℝ) • X - (1 / 2 : ℝ) • (X * Xᴴ * X)

/-- Unapplied defining formula of `newtonSchulzStep`. -/
theorem newtonSchulzStep_def {n : ℕ} :
    newtonSchulzStep (n := n) = fun X ↦ (3 / 2 : ℝ) • X - (1 / 2 : ℝ) • (X * Xᴴ * X) := by
  exact Eq.refl _

/-- Pointwise evaluation formula of `newtonSchulzStep`. -/
@[simp, grind =]
theorem newtonSchulzStep_apply {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    newtonSchulzStep X = (3 / 2 : ℝ) • X - (1 / 2 : ℝ) • (X * Xᴴ * X) := by
  exact Eq.refl _

/-- `t`-step iterate `newtonSchulzStep^[t] X` of the cubic Newton–Schulz map. -/
def newtonSchulzIter {n : ℕ} (t : ℕ) (X : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  newtonSchulzStep^[t] X

/-- Defining formula of `newtonSchulzIter` in terms of `Function.iterate`. -/
theorem newtonSchulzIter_def {n : ℕ} (t : ℕ) (X : Matrix (Fin n) (Fin n) ℝ) :
    newtonSchulzIter t X = newtonSchulzStep^[t] X := by
  exact Eq.refl _

/-- Zero-step Newton–Schulz iterate is the identity. -/
@[simp, grind =]
theorem newtonSchulzIter_zero {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    newtonSchulzIter 0 X = X := by
  exact Eq.refl _

/-- Successor-step recursion
`newtonSchulzIter (t + 1) X = newtonSchulzStep (newtonSchulzIter t X)`. -/
@[simp, grind =]
theorem newtonSchulzIter_succ {n : ℕ} (t : ℕ) (X : Matrix (Fin n) (Fin n) ℝ) :
    newtonSchulzIter (t + 1) X = newtonSchulzStep (newtonSchulzIter t X) :=
  Function.iterate_succ_apply' newtonSchulzStep t X

/-- Single-step two-sided unitary equivariance of `newtonSchulzStep` on diagonal factorizations
`U * diagonal σ * V`. -/
theorem newtonSchulzStep_unitary_mul_diagonal_mul_unitary {n : ℕ}
    (U V : Matrix.unitaryGroup (Fin n) ℝ) (σ : Fin n → ℝ) :
    newtonSchulzStep
        ((U : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal σ * (V : Matrix (Fin n) (Fin n) ℝ)) =
      (U : Matrix (Fin n) (Fin n) ℝ) *
        Matrix.diagonal (fun i ↦ (3 / 2 : ℝ) * σ i - (1 / 2 : ℝ) * σ i ^ 3) *
        (V : Matrix (Fin n) (Fin n) ℝ) := by
  let Um : Matrix (Fin n) (Fin n) ℝ := U
  let Vm : Matrix (Fin n) (Fin n) ℝ := V
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal σ
  have hU : Umᴴ * Um = 1 := by
    simpa [Um, Matrix.star_eq_conjTranspose] using Unitary.star_mul_self_of_mem U.2
  have hV : Vm * Vmᴴ = 1 := by
    simpa [Vm, Matrix.star_eq_conjTranspose] using Unitary.mul_star_self_of_mem V.2
  have hD_conj : Dᴴ = D := by
    simp [D]
  have hD_cube : D * D * D = Matrix.diagonal (fun i ↦ σ i ^ 3) := by
    ext i j
    by_cases hij : i = j
    · simp [D, hij, pow_three, mul_assoc]
    · simp [D, hij]
  have hcube : (Um * D * Vm) * (Um * D * Vm)ᴴ * (Um * D * Vm) =
      Um * Matrix.diagonal (fun i ↦ σ i ^ 3) * Vm := by
    have hconj : (Um * D * Vm)ᴴ = Vmᴴ * D * Umᴴ := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hD_conj, Matrix.mul_assoc]
    calc (Um * D * Vm) * (Um * D * Vm)ᴴ * (Um * D * Vm)
        = Um * D * (Vm * Vmᴴ) * D * (Umᴴ * Um) * D * Vm := by
          rw [hconj]
          simp only [Matrix.mul_assoc]
      _ = Um * (D * D * D) * Vm := by
          rw [hV, hU]
          simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = Um * Matrix.diagonal (fun i ↦ σ i ^ 3) * Vm := by
          rw [hD_cube]
  rw [newtonSchulzStep_apply]
  change (3 / 2 : ℝ) • (Um * D * Vm) -
      (1 / 2 : ℝ) • ((Um * D * Vm) * (Um * D * Vm)ᴴ * (Um * D * Vm)) =
    Um * Matrix.diagonal (fun i ↦ (3 / 2 : ℝ) * σ i - (1 / 2 : ℝ) * σ i ^ 3) * Vm
  rw [hcube]
  have hlin : (3 / 2 : ℝ) • (Um * D * Vm) -
      (1 / 2 : ℝ) • (Um * Matrix.diagonal (fun i ↦ σ i ^ 3) * Vm) =
      Um * ((3 / 2 : ℝ) • D - (1 / 2 : ℝ) • Matrix.diagonal (fun i ↦ σ i ^ 3)) * Vm := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub]
  rw [hlin]
  congr 2
  ext i j
  by_cases hij : i = j <;> simp [D, hij]

/-- Iterated two-sided unitary equivariance of `newtonSchulzIter`: `t` steps of Newton–Schulz act
independently on each singular value via `(fun s ↦ (3 / 2) * s - (1 / 2) * s ^ 3)^[t]`. -/
theorem newtonSchulzIter_unitary_mul_diagonal_mul_unitary {n : ℕ} (t : ℕ)
    (U V : Matrix.unitaryGroup (Fin n) ℝ) (σ : Fin n → ℝ) :
    newtonSchulzIter t
        ((U : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal σ * (V : Matrix (Fin n) (Fin n) ℝ)) =
      (U : Matrix (Fin n) (Fin n) ℝ) *
        Matrix.diagonal
          (fun i ↦ (fun s : ℝ ↦ (3 / 2 : ℝ) * s - (1 / 2 : ℝ) * s ^ 3)^[t] (σ i)) *
        (V : Matrix (Fin n) (Fin n) ℝ) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [newtonSchulzIter_succ, ih, newtonSchulzStep_unitary_mul_diagonal_mul_unitary]
    congr 3
    ext i
    exact (Function.iterate_succ_apply'
      (fun s : ℝ ↦ (3 / 2 : ℝ) * s - (1 / 2 : ℝ) * s ^ 3) t (σ i)).symm

/-- Exact scalar residual polynomial identity for one step of the cubic Newton–Schulz map:
`1 - ((3 / 2) * s - (1 / 2) * s ^ 3) ^ 2 = (1 - s ^ 2) ^ 2 * (3 + (1 - s ^ 2)) / 4`. -/
theorem one_sub_newtonSchulzScalar_sq (s : ℝ) :
    1 - ((3 / 2 : ℝ) * s - (1 / 2 : ℝ) * s ^ 3) ^ 2 =
      (1 - s ^ 2) ^ 2 * (3 + (1 - s ^ 2)) / 4 := by
  ring

private lemma newtonSchulzScalar_mem_Icc {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (3 / 2 : ℝ) * s - (1 / 2 : ℝ) * s ^ 3 ∈ Set.Icc (0 : ℝ) 1 := by
  have hs0 : 0 ≤ s := hs.1
  have hs1 : s ≤ 1 := hs.2
  have hs2 : s ^ 2 ≤ 1 := by nlinarith
  refine ⟨?_, ?_⟩
  · have hfac : (3 / 2 : ℝ) * s - (1 / 2 : ℝ) * s ^ 3 = (s / 2) * (3 - s ^ 2) := by ring
    rw [hfac]
    exact mul_nonneg (by linarith) (by linarith)
  · have hfac : 1 - ((3 / 2 : ℝ) * s - (1 / 2 : ℝ) * s ^ 3) =
        (1 - s) ^ 2 * (2 + s) / 2 := by ring
    have hnn : 0 ≤ (1 - s) ^ 2 * (2 + s) / 2 :=
      div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by norm_num)
    linarith

private lemma newtonSchulzScalar_iterate_mem_Icc_and_sq_res_le
    (t : ℕ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (fun x : ℝ ↦ (3 / 2 : ℝ) * x - (1 / 2 : ℝ) * x ^ 3)^[t] s ∈ Set.Icc (0 : ℝ) 1 ∧
      1 - ((fun x : ℝ ↦ (3 / 2 : ℝ) * x - (1 / 2 : ℝ) * x ^ 3)^[t] s) ^ 2 ≤
        (1 - s ^ 2) ^ (2 ^ t) := by
  let g : ℝ → ℝ := fun x ↦ (3 / 2 : ℝ) * x - (1 / 2 : ℝ) * x ^ 3
  induction t with
  | zero =>
    simpa [g] using hs
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    have hmem : g (g^[t] s) ∈ Set.Icc (0 : ℝ) 1 := newtonSchulzScalar_mem_Icc ih.1
    refine ⟨hmem, ?_⟩
    have hstep : 1 - (g (g^[t] s)) ^ 2 ≤ (1 - (g^[t] s) ^ 2) ^ 2 := by
      rw [one_sub_newtonSchulzScalar_sq]
      have h3 : (3 + (1 - (g^[t] s) ^ 2)) / 4 ≤ 1 := by
        nlinarith [sq_nonneg (g^[t] s)]
      calc (1 - (g^[t] s) ^ 2) ^ 2 * (3 + (1 - (g^[t] s) ^ 2)) / 4
          = (1 - (g^[t] s) ^ 2) ^ 2 * ((3 + (1 - (g^[t] s) ^ 2)) / 4) := by ring
        _ ≤ (1 - (g^[t] s) ^ 2) ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
        _ = (1 - (g^[t] s) ^ 2) ^ 2 := mul_one _
    have hyt_sq_le : (g^[t] s) ^ 2 ≤ 1 := by
      nlinarith [ih.1.1, ih.1.2]
    have hres_nn : 0 ≤ 1 - (g^[t] s) ^ 2 := sub_nonneg.2 hyt_sq_le
    have hsq_mono : (1 - (g^[t] s) ^ 2) ^ 2 ≤ ((1 - s ^ 2) ^ (2 ^ t)) ^ 2 :=
      pow_le_pow_left₀ hres_nn ih.2 2
    calc 1 - (g (g^[t] s)) ^ 2
        ≤ (1 - (g^[t] s) ^ 2) ^ 2 := hstep
      _ ≤ ((1 - s ^ 2) ^ (2 ^ t)) ^ 2 := hsq_mono
      _ = (1 - s ^ 2) ^ (2 ^ (t + 1)) := by rw [← pow_mul, ← pow_succ]

/-- **Quantitative inexact LMO guarantee for cubic Newton–Schulz**: for any matrix
`G = U * diagonal σ * V` whose singular values lie in `Set.Icc ℓ 1` with `ℓ ∈ Set.Icc 0 1`, the
negated `t`-step Newton–Schulz iterate `-newtonSchulzIter t G` is a
`(1 - ℓ ^ 2) ^ (2 ^ t)`-inexact LMO solution for `G` under `matrixOpNorm`. -/
theorem isInexactLMO_matrixOpNorm_newtonSchulzIter {n : ℕ} (t : ℕ)
    (G : Matrix (Fin n) (Fin n) ℝ) (U V : Matrix.unitaryGroup (Fin n) ℝ) (σ : Fin n → ℝ)
    (hSVD : G = (U : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal σ * V)
    {ℓ : ℝ} (hℓ : ℓ ∈ Set.Icc (0 : ℝ) 1) (hσ : ∀ i, σ i ∈ Set.Icc ℓ 1) :
    IsInexactLMO matrixOpNorm G (-newtonSchulzIter t G) ((1 - ℓ ^ 2) ^ (2 ^ t)) := by
  let g : ℝ → ℝ := fun s ↦ (3 / 2 : ℝ) * s - (1 / 2 : ℝ) * s ^ 3
  have hℓ_sq : ℓ ^ 2 ≤ 1 := by nlinarith [hℓ.1, hℓ.2]
  have hδ_nn : 0 ≤ (1 - ℓ ^ 2) ^ (2 ^ t) := pow_nonneg (sub_nonneg.2 hℓ_sq) _
  have hσ_nn : ∀ i, 0 ≤ σ i := fun i ↦ hℓ.1.trans (hσ i).1
  have hexact : IsExactLMO matrixOpNorm G (-(U : Matrix (Fin n) (Fin n) ℝ) * V) :=
    (isExactLMO_matrixOpNorm_of_svd G U V σ hσ_nn hSVD).1
  rw [isInexactLMO_iff]
  refine ⟨hδ_nn, -(U : Matrix (Fin n) (Fin n) ℝ) * V, hexact, ?_⟩
  have hdiff : -newtonSchulzIter t G - (-(U : Matrix (Fin n) (Fin n) ℝ) * V) =
      (U : Matrix (Fin n) (Fin n) ℝ) *
        Matrix.diagonal (fun i ↦ 1 - g^[t] (σ i)) * V := by
    rw [hSVD, newtonSchulzIter_unitary_mul_diagonal_mul_unitary]
    have hUV : -(U : Matrix (Fin n) (Fin n) ℝ) * V =
        -((U : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal (fun _ : Fin n ↦ (1 : ℝ)) * V) := by
      simp [Matrix.diagonal_one, neg_mul]
    rw [hUV, sub_neg_eq_add, neg_add_eq_sub, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext i j
    by_cases hij : i = j <;> simp [g, hij]
  rw [hdiff, matrixOpNorm_unitary_mul_mul_unitary]
  refine matrixOpNorm_diagonal_le _ hδ_nn fun i ↦ ?_
  have hσi_Icc : σ i ∈ Set.Icc (0 : ℝ) 1 := ⟨hσ_nn i, (hσ i).2⟩
  obtain ⟨hy_Icc, hy_sq⟩ := newtonSchulzScalar_iterate_mem_Icc_and_sq_res_le t hσi_Icc
  have h1y_nn : 0 ≤ 1 - g^[t] (σ i) := sub_nonneg.2 hy_Icc.2
  have h1y_le_sq : 1 - g^[t] (σ i) ≤ 1 - (g^[t] (σ i)) ^ 2 := by
    have hmul : 0 ≤ g^[t] (σ i) * (1 - g^[t] (σ i)) := mul_nonneg hy_Icc.1 h1y_nn
    nlinarith
  have hσ_res_le : 1 - σ i ^ 2 ≤ 1 - ℓ ^ 2 := by
    have hsq_le : ℓ ^ 2 ≤ σ i ^ 2 := sq_le_sq' (by linarith [hℓ.1, hσ_nn i]) (hσ i).1
    linarith
  have hσ_res_nn : 0 ≤ 1 - σ i ^ 2 := by
    nlinarith [hσi_Icc.1, hσi_Icc.2]
  rw [abs_of_nonneg h1y_nn]
  exact (h1y_le_sq.trans hy_sq).trans (pow_le_pow_left₀ hσ_res_nn hσ_res_le (2 ^ t))

/-- Strict contraction `(1 - ℓ ^ 2) ^ (2 ^ t) < 1` of the Newton–Schulz error bound whenever
`0 < ℓ` and `ℓ ≤ 1`, ensuring `δ < 1` for every iteration count `t`. -/
theorem newtonSchulz_error_lt_one {ℓ : ℝ} (hℓ_pos : 0 < ℓ) (hℓ_le : ℓ ≤ 1) (t : ℕ) :
    (1 - ℓ ^ 2) ^ (2 ^ t) < 1 := by
  have hℓ_sq_le : ℓ ^ 2 ≤ 1 := by nlinarith
  have hℓ_sq_pos : 0 < ℓ ^ 2 := sq_pos_of_pos hℓ_pos
  exact pow_lt_one₀ (by linarith) (by linarith) (pow_ne_zero t two_ne_zero)

/-- Rapid convergence `(1 - ℓ ^ 2) ^ (2 ^ t) → 0` as `t → ∞` whenever `0 < ℓ` and `ℓ ≤ 1`. -/
theorem tendsto_newtonSchulz_error_atTop {ℓ : ℝ} (hℓ_pos : 0 < ℓ) (hℓ_le : ℓ ≤ 1) :
    Tendsto (fun t : ℕ ↦ (1 - ℓ ^ 2) ^ (2 ^ t)) atTop (𝓝 0) := by
  have hℓ_sq_le : ℓ ^ 2 ≤ 1 := by nlinarith
  have hℓ_sq_pos : 0 < ℓ ^ 2 := sq_pos_of_pos hℓ_pos
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)).comp
    (tendsto_pow_atTop_atTop_of_one_lt Nat.one_lt_two)

/-- Anisotropic `2 × 2` matrix witness instantiating `isInexactLMO_matrixOpNorm_newtonSchulzIter`
at `t = 1` with distinct singular values `1 / 2` and `1` and strict error bound `9 / 16 < 1`. -/
theorem inexactLMO_newtonSchulz_fin_two_witness :
    let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 2, 1]
    G 0 0 ≠ G 1 1 ∧ IsInexactLMO matrixOpNorm G (-newtonSchulzIter 1 G) (9 / 16) := by
  intro G
  refine ⟨by simp [G], ?_⟩
  have h := isInexactLMO_matrixOpNorm_newtonSchulzIter (n := 2) 1 G 1 1 ![1 / 2, 1]
    (by simp [G]) (ℓ := 1 / 2) ⟨by norm_num, by norm_num⟩
    (Fin.forall_fin_two.2 ⟨by simp; norm_num, by simp; norm_num⟩)
  simpa only [show ((1 : ℝ) - (1 / 2) ^ 2) ^ (2 ^ 1) = 9 / 16 by norm_num] using h

/-- One step of the cubic Newton–Schulz polar-factor iteration
`X ↦ (3 / 2) • X - (1 / 2) • (X * Xᴴ * X)` on general rectangular `m × n` real matrices. -/
def newtonSchulzStepRect {m n : Type*} [Fintype m] [Fintype n] (X : Matrix m n ℝ) :
    Matrix m n ℝ :=
  (3 / 2 : ℝ) • X - (1 / 2 : ℝ) • (X * Xᴴ * X)

/-- Unapplied defining formula of `newtonSchulzStepRect`. -/
theorem newtonSchulzStepRect_def {m n : Type*} [Fintype m] [Fintype n] :
    newtonSchulzStepRect (m := m) (n := n) =
      fun X ↦ (3 / 2 : ℝ) • X - (1 / 2 : ℝ) • (X * Xᴴ * X) := by
  exact Eq.refl _

/-- Pointwise evaluation formula of `newtonSchulzStepRect`. -/
@[simp, grind =]
theorem newtonSchulzStepRect_apply {m n : Type*} [Fintype m] [Fintype n] (X : Matrix m n ℝ) :
    newtonSchulzStepRect X = (3 / 2 : ℝ) • X - (1 / 2 : ℝ) • (X * Xᴴ * X) := by
  exact Eq.refl _

/-- `t`-step iterate `newtonSchulzStepRect^[t] X` on general rectangular `m × n` real matrices. -/
def newtonSchulzIterRect {m n : Type*} [Fintype m] [Fintype n] (t : ℕ) (X : Matrix m n ℝ) :
    Matrix m n ℝ :=
  newtonSchulzStepRect^[t] X

/-- Defining formula of `newtonSchulzIterRect` in terms of `Function.iterate`. -/
theorem newtonSchulzIterRect_def {m n : Type*} [Fintype m] [Fintype n]
    (t : ℕ) (X : Matrix m n ℝ) :
    newtonSchulzIterRect t X = newtonSchulzStepRect^[t] X := by
  exact Eq.refl _

/-- Zero-step rectangular Newton–Schulz iterate is the identity. -/
@[simp, grind =]
theorem newtonSchulzIterRect_zero {m n : Type*} [Fintype m] [Fintype n] (X : Matrix m n ℝ) :
    newtonSchulzIterRect 0 X = X := by
  exact Eq.refl _

/-- Successor-step recursion
`newtonSchulzIterRect (t + 1) X = newtonSchulzStepRect (newtonSchulzIterRect t X)`. -/
@[simp, grind =]
theorem newtonSchulzIterRect_succ {m n : Type*} [Fintype m] [Fintype n]
    (t : ℕ) (X : Matrix m n ℝ) :
    newtonSchulzIterRect (t + 1) X = newtonSchulzStepRect (newtonSchulzIterRect t X) :=
  Function.iterate_succ_apply' newtonSchulzStepRect t X

/-- Single-step isometric SVD equivariance of `newtonSchulzStepRect` on rectangular factorizations
`U * diagonal σ * Vᵀ` with `Uᵀ * U = 1` and `Vᵀ * V = 1`. -/
theorem newtonSchulzStepRect_isometric_mul_diagonal_mul_transpose
    {m n r : Type*} [Fintype m] [Fintype n] [Fintype r] [DecidableEq r]
    (U : Matrix m r ℝ) (V : Matrix n r ℝ) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (σ : r → ℝ) :
    newtonSchulzStepRect (U * Matrix.diagonal σ * Vᵀ) =
      U * Matrix.diagonal (fun i ↦ (3 / 2 : ℝ) * σ i - (1 / 2 : ℝ) * σ i ^ 3) * Vᵀ := by
  let D : Matrix r r ℝ := Matrix.diagonal σ
  have hD_cube : D * D * D = Matrix.diagonal (fun i ↦ σ i ^ 3) := by
    ext i j
    by_cases hij : i = j
    · simp [D, hij, pow_three, mul_assoc]
    · simp [D, hij]
  have hconj : (U * D * Vᵀ)ᴴ = V * D * Uᵀ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose]
    simp only [D, Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hcube : (U * D * Vᵀ) * (U * D * Vᵀ)ᴴ * (U * D * Vᵀ) =
      U * Matrix.diagonal (fun i ↦ σ i ^ 3) * Vᵀ := by
    calc (U * D * Vᵀ) * (U * D * Vᵀ)ᴴ * (U * D * Vᵀ)
        = U * D * (Vᵀ * V) * D * (Uᵀ * U) * D * Vᵀ := by
          rw [hconj]
          simp only [Matrix.mul_assoc]
      _ = U * (D * D * D) * Vᵀ := by
          rw [hV, hU]
          simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i ↦ σ i ^ 3) * Vᵀ := by rw [hD_cube]
  rw [newtonSchulzStepRect_apply]
  change (3 / 2 : ℝ) • (U * D * Vᵀ) -
      (1 / 2 : ℝ) • ((U * D * Vᵀ) * (U * D * Vᵀ)ᴴ * (U * D * Vᵀ)) =
    U * Matrix.diagonal (fun i ↦ (3 / 2 : ℝ) * σ i - (1 / 2 : ℝ) * σ i ^ 3) * Vᵀ
  rw [hcube]
  have hlin : (3 / 2 : ℝ) • (U * D * Vᵀ) -
      (1 / 2 : ℝ) • (U * Matrix.diagonal (fun i ↦ σ i ^ 3) * Vᵀ) =
      U * ((3 / 2 : ℝ) • D - (1 / 2 : ℝ) • Matrix.diagonal (fun i ↦ σ i ^ 3)) * Vᵀ := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub]
  rw [hlin]
  congr 2
  ext i j
  by_cases hij : i = j <;> simp [D, hij]

/-- Iterated isometric SVD equivariance of `newtonSchulzIterRect`: `t` steps act independently on
each singular value via `(fun s ↦ (3 / 2) * s - (1 / 2) * s ^ 3)^[t]`. -/
theorem newtonSchulzIterRect_isometric_mul_diagonal_mul_transpose
    {m n r : Type*} [Fintype m] [Fintype n] [Fintype r] [DecidableEq r] (t : ℕ)
    (U : Matrix m r ℝ) (V : Matrix n r ℝ) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (σ : r → ℝ) :
    newtonSchulzIterRect t (U * Matrix.diagonal σ * Vᵀ) =
      U * Matrix.diagonal
        (fun i ↦ (fun s : ℝ ↦ (3 / 2 : ℝ) * s - (1 / 2 : ℝ) * s ^ 3)^[t] (σ i)) * Vᵀ := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [newtonSchulzIterRect_succ, ih,
      newtonSchulzStepRect_isometric_mul_diagonal_mul_transpose U V hU hV]
    congr 3
    ext i
    exact (Function.iterate_succ_apply'
      (fun s : ℝ ↦ (3 / 2 : ℝ) * s - (1 / 2 : ℝ) * s ^ 3) t (σ i)).symm

private lemma matrixOpNorm_isometric_mul_diagonal_mul_transpose_le
    {m n r : Type*} [Fintype m] [Fintype n] [Fintype r] [DecidableEq r]
    (U : Matrix m r ℝ) (V : Matrix n r ℝ) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (d : r → ℝ) {c : ℝ} (hc : 0 ≤ c) (hd : ∀ i, |d i| ≤ c) :
    matrixOpNorm (U * Matrix.diagonal d * Vᵀ) ≤ c := by
  classical
  rw [matrixOpNorm_def, TauCeti.UnitarilyInvariantSeminorm.opNorm_apply]
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x ↦ ?_
  let y : EuclideanSpace ℝ r := Matrix.toEuclideanLin Vᵀ x
  have hy_norm : ‖y‖ ≤ ‖x‖ := by
    have hsq : ‖y‖ ^ 2 = ⟪x, Matrix.toEuclideanLin V y⟫_ℝ := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.inner_apply]
      have hdot : (∑ i : r, ‖y i‖ ^ 2) = y.ofLp ⬝ᵥ y.ofLp := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Real.norm_eq_abs, sq_abs, sq]
      have hy_vec : y.ofLp = Vᵀ *ᵥ x.ofLp := rfl
      have hV_vec : (Matrix.toEuclideanLin V y).ofLp = V *ᵥ y.ofLp := rfl
      rw [hdot]
      nth_rw 2 [hy_vec]
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, ← hV_vec]
      simp [dotProduct, mul_comm]
    have hV_iso : ‖Matrix.toEuclideanLin V y‖ = ‖y‖ := by
      rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
      congr 1
      have hdot : (∑ i : n, ‖(Matrix.toEuclideanLin V y) i‖ ^ 2) =
          (V *ᵥ y.ofLp) ⬝ᵥ (V *ᵥ y.ofLp) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Real.norm_eq_abs, sq_abs, sq]; rfl
      have hdot2 : (∑ i : r, ‖y i‖ ^ 2) = y.ofLp ⬝ᵥ y.ofLp := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Real.norm_eq_abs, sq_abs, sq]
      rw [hdot, hdot2, Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose,
        Matrix.vecMul_vecMul, hV, Matrix.vecMul_one]
    have hcs : ‖y‖ ^ 2 ≤ ‖x‖ * ‖y‖ := by
      rw [hsq, ← hV_iso]
      exact real_inner_le_norm x (Matrix.toEuclideanLin V y)
    by_cases hy0 : ‖y‖ = 0
    · rw [hy0]; exact norm_nonneg x
    · exact le_of_mul_le_mul_right (by simpa [sq] using hcs)
        (lt_of_le_of_ne (norm_nonneg y) (Ne.symm hy0))
  have hU_iso : ‖Matrix.toEuclideanLin U (Matrix.toEuclideanLin (Matrix.diagonal d) y)‖ =
      ‖Matrix.toEuclideanLin (Matrix.diagonal d) y‖ := by
    let z : EuclideanSpace ℝ r := Matrix.toEuclideanLin (Matrix.diagonal d) y
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
    congr 1
    have hdot : (∑ i : m, ‖(Matrix.toEuclideanLin U z) i‖ ^ 2) =
        (U *ᵥ z.ofLp) ⬝ᵥ (U *ᵥ z.ofLp) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs, sq]; rfl
    have hdot2 : (∑ i : r, ‖z i‖ ^ 2) = z.ofLp ⬝ᵥ z.ofLp := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs, sq]
    rw [hdot, hdot2, Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose,
      Matrix.vecMul_vecMul, hU, Matrix.vecMul_one]
  have hdiag : ‖Matrix.toEuclideanLin (Matrix.diagonal d) y‖ ≤ c * ‖y‖ := by
    have hop := matrixOpNorm_diagonal_le d hc hd
    rw [matrixOpNorm_def, TauCeti.UnitarilyInvariantSeminorm.opNorm_apply] at hop
    let f := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (Matrix.diagonal d))
    exact (f.le_opNorm y).trans (mul_le_mul_of_nonneg_right hop (norm_nonneg y))
  have hcomp : Matrix.toEuclideanLin (U * Matrix.diagonal d * Vᵀ) x =
      Matrix.toEuclideanLin U (Matrix.toEuclideanLin (Matrix.diagonal d) y) := by
    simp only [y, Matrix.toEuclideanLin, Matrix.toLpLin_mul (q := 2) (r := 2),
      LinearMap.comp_apply]
  change ‖Matrix.toEuclideanLin (U * Matrix.diagonal d * Vᵀ) x‖ ≤ c * ‖x‖
  rw [hcomp, hU_iso]
  exact hdiag.trans (mul_le_mul_of_nonneg_left hy_norm hc)

/-- **Quantitative inexact LMO guarantee for cubic Newton–Schulz on rectangular matrices**: for any
matrix `G = U * diagonal σ * Vᵀ` with column-orthonormal `U : Matrix m r ℝ` (`Uᵀ * U = 1`),
`V : Matrix n r ℝ` (`Vᵀ * V = 1`), and singular values in `Set.Icc ℓ 1` (`ℓ ∈ Set.Icc 0 1`), the
negated `t`-step Newton–Schulz iterate `-newtonSchulzIterRect t G` is a
`(1 - ℓ ^ 2) ^ (2 ^ t)`-inexact LMO solution for `G` under `matrixOpNorm`. -/
theorem isInexactLMO_matrixOpNorm_newtonSchulzIter_rect
    {m n r : Type*} [Fintype m] [Fintype n] [Fintype r] [DecidableEq r]
    (t : ℕ) (G : Matrix m n ℝ) (U : Matrix m r ℝ) (V : Matrix n r ℝ) (σ : r → ℝ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hSVD : G = U * Matrix.diagonal σ * Vᵀ)
    {ℓ : ℝ} (hℓ : ℓ ∈ Set.Icc (0 : ℝ) 1) (hσ : ∀ i, σ i ∈ Set.Icc ℓ 1) :
    IsInexactLMO matrixOpNorm G (-newtonSchulzIterRect t G) ((1 - ℓ ^ 2) ^ (2 ^ t)) := by
  classical
  let g : ℝ → ℝ := fun s ↦ (3 / 2 : ℝ) * s - (1 / 2 : ℝ) * s ^ 3
  have hℓ_sq : ℓ ^ 2 ≤ 1 := by nlinarith [hℓ.1, hℓ.2]
  have hδ_nn : 0 ≤ (1 - ℓ ^ 2) ^ (2 ^ t) := pow_nonneg (sub_nonneg.2 hℓ_sq) _
  have hσ_nn : ∀ i, 0 ≤ σ i := fun i ↦ hℓ.1.trans (hσ i).1
  have hexact : IsExactLMO matrixOpNorm G (-(U * Vᵀ)) :=
    (isExactLMO_matrixOpNorm_of_compactSVD G U V σ hU hV hσ_nn hSVD).1
  rw [isInexactLMO_iff]
  refine ⟨hδ_nn, -(U * Vᵀ), hexact, ?_⟩
  have hdiff : -newtonSchulzIterRect t G - (-(U * Vᵀ)) =
      U * Matrix.diagonal (fun i ↦ 1 - g^[t] (σ i)) * Vᵀ := by
    rw [hSVD, newtonSchulzIterRect_isometric_mul_diagonal_mul_transpose t U V hU hV]
    have hUV : -(U * Vᵀ) = -(U * Matrix.diagonal (fun _ : r ↦ (1 : ℝ)) * Vᵀ) := by
      simp [Matrix.diagonal_one]
    rw [hUV, sub_neg_eq_add, neg_add_eq_sub, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext i j
    by_cases hij : i = j <;> simp [g, hij]
  rw [hdiff]
  refine matrixOpNorm_isometric_mul_diagonal_mul_transpose_le U V hU hV _ hδ_nn fun i ↦ ?_
  have hσi_Icc : σ i ∈ Set.Icc (0 : ℝ) 1 := ⟨hσ_nn i, (hσ i).2⟩
  obtain ⟨hy_Icc, hy_sq⟩ := newtonSchulzScalar_iterate_mem_Icc_and_sq_res_le t hσi_Icc
  have h1y_nn : 0 ≤ 1 - g^[t] (σ i) := sub_nonneg.2 hy_Icc.2
  have h1y_le_sq : 1 - g^[t] (σ i) ≤ 1 - (g^[t] (σ i)) ^ 2 := by
    have hmul : 0 ≤ g^[t] (σ i) * (1 - g^[t] (σ i)) := mul_nonneg hy_Icc.1 h1y_nn
    nlinarith
  have hσ_res_le : 1 - σ i ^ 2 ≤ 1 - ℓ ^ 2 := by
    have hsq_le : ℓ ^ 2 ≤ σ i ^ 2 := sq_le_sq' (by linarith [hℓ.1, hσ_nn i]) (hσ i).1
    linarith
  have hσ_res_nn : 0 ≤ 1 - σ i ^ 2 := by
    nlinarith [hσi_Icc.1, hσi_Icc.2]
  rw [abs_of_nonneg h1y_nn]
  exact (h1y_le_sq.trans hy_sq).trans (pow_le_pow_left₀ hσ_res_nn hσ_res_le (2 ^ t))

/-- Non-square `2 × 3` matrix witness instantiating
`isInexactLMO_matrixOpNorm_newtonSchulzIter_rect` at `t = 1` with distinct singular values
`1 / 2` and `1` and strict error bound `9 / 16 < 1`. -/
theorem inexactLMO_newtonSchulz_rect_witness :
    let V : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
    let G : Matrix (Fin 2) (Fin 3) ℝ :=
      (1 : Matrix (Fin 2) (Fin 2) ℝ) * Matrix.diagonal ![1 / 2, 1] * Vᵀ
    G 0 0 ≠ G 1 1 ∧ IsInexactLMO matrixOpNorm G (-newtonSchulzIterRect 1 G) (9 / 16) := by
  intro V G
  have hU : (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * 1 = 1 := by simp
  have hV : Vᵀ * V = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [V, Matrix.mul_apply, Fin.sum_univ_three]
  refine ⟨?_, ?_⟩
  · simp [G, V, Matrix.mul_apply, Fin.sum_univ_two]
  · have h := isInexactLMO_matrixOpNorm_newtonSchulzIter_rect 1 G
      (1 : Matrix (Fin 2) (Fin 2) ℝ) V ![1 / 2, 1] hU hV rfl (ℓ := 1 / 2)
      ⟨by norm_num, by norm_num⟩ (Fin.forall_fin_two.2 ⟨by simp; norm_num, by simp; norm_num⟩)
    simpa only [show ((1 : ℝ) - (1 / 2) ^ 2) ^ (2 ^ 1) = 9 / 16 by norm_num] using h

end NewtonSchulz

end Papers.arxiv_2510_19933
