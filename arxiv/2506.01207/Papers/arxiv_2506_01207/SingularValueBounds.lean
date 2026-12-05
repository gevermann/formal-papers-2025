module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Irina-Beatrice Haas, Yuji Nakatsukasa,
   "Sharp error bounds for approximate eigenvalues and singular values from subspace methods",
   arXiv:2506.01207 (v2), https://arxiv.org/abs/2506.01207. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.JordanWielandtSpectrum
public import Papers.arxiv_2506_01207.ClusterBounds
public import TauCeti.Analysis.Matrix.L2OpNorm

import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Error Bounds for Singular Values via Jordan–Wielandt Reduction

Quadratic residual perturbation bounds for singular values of arbitrary `m × n` matrices over
`[RCLike 𝕜]`, end-to-end Petrov–Galerkin and Halko–Martinsson–Tropp (HMT) randomized SVD bounds,
and negative-`θ` counterexamples for `main.tex` (`arXiv:2506.01207v2`):

1. **Jordan–Wielandt permutation, Hadamard conjugation, and residual RMS**:
   `Papers.«arxiv-2506.01207».svdResidualRMS`, spectral-norm comparisons,
   `Papers.«arxiv-2506.01207».jwBlockPermEquiv`, `Papers.«arxiv-2506.01207».jwSignedRitz`,
   `Papers.«arxiv-2506.01207».jwPerturbCols`, `Papers.«arxiv-2506.01207».jwHadamardBlock`,
   `Papers.«arxiv-2506.01207».jwBlockUnitary`, exact unitary block similarity to a Hermitian
   Rayleigh–Ritz perturbation matrix, `eigenvalues₀` invariance, and exact column-norm RMS
   identities.
2. **Repaired and generalized singular value perturbation bounds**:
   `Papers.«arxiv-2506.01207».exists_singularValues_abs_sub_le_of_svd_weyl_gap` and
   `Papers.«arxiv-2506.01207».exists_singularValues_abs_sub_le_max_of_svd_weyl_gap` (valid across
   all dimensions `m₁, m₂`, both `card (k ⊕ m₁) ≠ card (k ⊕ m₂)` and
   `card (k ⊕ m₁) = card (k ⊕ m₂)`),
   `Papers.«arxiv-2506.01207».exists_singularValues_abs_sub_le_of_svd_inf'`
   (`0 < min (card m₁) (card m₂)`),
   `Papers.«arxiv-2506.01207».exists_singularValues_abs_sub_le_of_svd_card_eq`
   (`card m₁ = card m₂`, omitting the zero-eigenvalue gap), and
   `Papers.«arxiv-2506.01207».exists_singularValues_abs_sub_abs_le_of_svd_weyl_gap`
   (unconditional arbitrary-sign modulus bound via unitary row sign-flip equivalence).
3. **End-to-end Petrov–Galerkin and HMT randomized SVD bounds**:
   `Papers.«arxiv-2506.01207».exists_petrovGalerkin_singularValues_abs_sub_le` and
   `Papers.«arxiv-2506.01207».exists_hmt_singularValues_abs_sub_le` (factor-of-two HMT advantage
   when `E = 0`).
4. **Negative-`θ` counterexamples (`θ i < 0`) and active rectangular witness**:
   `Papers.«arxiv-2506.01207».svd_neg_theta_literal_counterexample`,
   `Papers.«arxiv-2506.01207».svd_neg_theta_modulus_resonance_counterexample`, and
   `Papers.«arxiv-2506.01207».exists_svd_pos_residual_strictly_sharper_fin_three_two`.

## Main declarations

- `Papers.«arxiv-2506.01207».svdResidualRMS`, `Papers.«arxiv-2506.01207».svdResidualRMS_def`,
  `Papers.«arxiv-2506.01207».svdResidualRMS_nonneg`, `Papers.«arxiv-2506.01207».sq_svdResidualRMS`,
  `Papers.«arxiv-2506.01207».svdResidualRMS_zero_left`,
  `Papers.«arxiv-2506.01207».svdResidualRMS_zero_right`,
  `Papers.«arxiv-2506.01207».svdResidualRMS_le_max`,
  `Papers.«arxiv-2506.01207».avg_col_norm_sq_le_avg_opNorm_sq`,
  `Papers.«arxiv-2506.01207».avg_opNorm_sq_le_max_opNorm_sq`.
- `Papers.«arxiv-2506.01207».jwBlockPermEquiv`, `Papers.«arxiv-2506.01207».jwSignedRitz`,
  `Papers.«arxiv-2506.01207».jwPerturbCols`, `Papers.«arxiv-2506.01207».jwHadamardBlock`,
  `Papers.«arxiv-2506.01207».jwBlockUnitary`,
  `Papers.«arxiv-2506.01207».jwHadamardBlock_mul_conjTranspose_self`,
  `Papers.«arxiv-2506.01207».conjTranspose_jwHadamardBlock_mul_self`,
  `Papers.«arxiv-2506.01207».jwBlockUnitary_mul_conjTranspose_self`,
  `Papers.«arxiv-2506.01207».conjTranspose_jwBlockUnitary_mul_self`,
  `Papers.«arxiv-2506.01207».jwBlockUnitary_unitary`,
  `Papers.«arxiv-2506.01207».jwBlockUnitary_conj_submatrix_blockDilation`,
  `Papers.«arxiv-2506.01207».eigenvalues₀_jwTransformed_eq_blockDilation`,
  `Papers.«arxiv-2506.01207».norm_sq_jwPerturbCols_col_inl`,
  `Papers.«arxiv-2506.01207».norm_sq_jwPerturbCols_col_inr`,
  `Papers.«arxiv-2506.01207».norm_jwPerturbCols_col_inl`,
  `Papers.«arxiv-2506.01207».norm_jwPerturbCols_col_inr`.
- `Papers.«arxiv-2506.01207».exists_singularValues_abs_sub_le_of_svd_weyl_gap`,
  `Papers.«arxiv-2506.01207».exists_singularValues_abs_sub_le_max_of_svd_weyl_gap`,
  `Papers.«arxiv-2506.01207».exists_singularValues_abs_sub_le_of_svd_inf'`,
  `Papers.«arxiv-2506.01207».exists_singularValues_abs_sub_le_of_svd_card_eq`,
  `Papers.«arxiv-2506.01207».exists_singularValues_abs_sub_abs_le_of_svd_weyl_gap`.
- `Papers.«arxiv-2506.01207».exists_petrovGalerkin_singularValues_abs_sub_le`,
  `Papers.«arxiv-2506.01207».exists_hmt_singularValues_abs_sub_le`.
- `Papers.«arxiv-2506.01207».svd_neg_theta_literal_counterexample`,
  `Papers.«arxiv-2506.01207».svd_neg_theta_modulus_resonance_counterexample`,
  `Papers.«arxiv-2506.01207».exists_svd_pos_residual_strictly_sharper_fin_three_two`.

## Source correspondence

`main.tex` (`arXiv:2506.01207v2`):
- Section 1: `Papers.«arxiv-2506.01207».svdResidualRMS_le_max`,
  `Papers.«arxiv-2506.01207».exists_singularValues_abs_sub_le_max_of_svd_weyl_gap`.
- Section 4, Theorem 3:
  `Papers.«arxiv-2506.01207».svdResidualRMS` through
  `Papers.«arxiv-2506.01207».exists_singularValues_abs_sub_abs_le_of_svd_weyl_gap`, plus Section 4
  witnesses.
- Section 5.2:
  `Papers.«arxiv-2506.01207».exists_petrovGalerkin_singularValues_abs_sub_le`,
  `Papers.«arxiv-2506.01207».exists_hmt_singularValues_abs_sub_le`.

## Formalization notes

1. **Missing nonnegativity hypothesis `0 ≤ θ i` in Theorem 3 (`main.tex`, Section 4)**:
   Theorem 3 omits `0 ≤ θ i` on $\widehat{\Sigma} = \mathrm{diag}(\theta_1, \ldots, \theta_k)$
   (satisfied automatically in Petrov–Galerkin and HMT SVD extraction, Section 1, Eq. (2),
   where $\widehat{\Sigma}$ is the SVD diagonal of $Q_1^* A Q_2$). Without `0 ≤ θ i`, the literal
   statement fails (`Papers.«arxiv-2506.01207».svd_neg_theta_literal_counterexample`: at `θ 0 = -2`,
   `E = 0`, `F = 0`, `A₂ = Matrix.jwRectangularWitness 𝕜`, `m ≠ n`, `δ₀ = 2 > 0`,
   `δ'_{0,0} = 4 > 0`, `d₀ = 1 / 2 > 0`, yet `|σ_r(A) - θ 0| ≥ 2 > 0`). Even replacing `θ_i` by
   `|θ_i|` in the conclusion while keeping `|θ_i - σ_j(A₂)|` in `δ_i` fails
   (`Papers.«arxiv-2506.01207».svd_neg_theta_modulus_resonance_counterexample`: at `θ 0 = -2`,
   `E = 0`, `F = ![![1 / 5], ![0]]`, `A₂ = ![![2], ![0]]`, `|θ 0 - σ_0(A₂)| = 4` hides exact
   resonance with `-σ_0(A₂) = -2`, causing first-order `O(‖F_0‖)` splitting). Adding `0 ≤ θ i`
   repairs Theorem 3
   (`Papers.«arxiv-2506.01207».exists_singularValues_abs_sub_le_of_svd_weyl_gap`), and replacing
   `θ i` by `|θ i|` in both `hgap₂` and the conclusion gives an unconditional arbitrary-sign bound
   (`Papers.«arxiv-2506.01207».exists_singularValues_abs_sub_abs_le_of_svd_weyl_gap`).
2. **Sign typo in proof of Theorem 3 (`main.tex`, Section 4)**:
   With $M = \frac{1}{\sqrt{2}} \begin{pmatrix} I_k & -I_k \\ I_k & I_k \end{pmatrix}$ and
   $E_{\mathrm{tot}} = \begin{pmatrix} 0 & F \\ E & 0 \end{pmatrix}$, $P \widetilde{A} P^*$ has
   $\widetilde{E} = E_{\mathrm{tot}} M^* = \frac{1}{\sqrt{2}} \begin{pmatrix} -F & F \\ E & E
   \end{pmatrix}$, whereas the proof writes $E_{\mathrm{tot}} M^T =
   \frac{1}{\sqrt{2}} \begin{pmatrix} F & F \\ E & -E \end{pmatrix}$; all column norms coincide.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_01207

open Matrix
open scoped InnerProductSpace Matrix

/-! ### Private Algebraic and Spectral Helpers -/
section PrivateHelpers

private lemma list_ofFn_comp_finCast {a b : ℕ} (hab : a = b) (g : Fin b → ℝ) :
    List.ofFn (g ∘ Fin.cast hab) = List.ofFn g := by subst hab; rfl

private lemma mul_inv_sqrt_two_sq :
    (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) = 1 / 2 := by
  rw [div_mul_div_comm, one_mul, ← sq, Real.sq_sqrt (by positivity)]

private lemma norm_inv_sqrt_two_sq : ‖(1 / Real.sqrt 2 : ℝ)‖ ^ 2 = 1 / 2 := by
  rw [Real.norm_eq_abs, sq_abs, div_pow, one_pow, Real.sq_sqrt (by positivity)]

private lemma sum_erase_inr_eq {k : Type*} [Fintype k] [DecidableEq k] (i : k) (f : k ⊕ k → ℝ) :
    ∑ s ∈ (Finset.univ : Finset (k ⊕ k)).erase (Sum.inr i), f s =
      (∑ j : k, f (Sum.inl j)) + ∑ j ∈ Finset.univ.erase i, f (Sum.inr j) := by
  have hset : (Finset.univ : Finset (k ⊕ k)).erase (Sum.inr i) =
      Finset.disjSum Finset.univ (Finset.univ.erase i) := by ext (j | j) <;> simp
  rw [hset, Finset.sum_disjSum]

private lemma inf'_fin_two_one_eq (hne :
    (Finset.univ : Finset (Fin (min (Fintype.card (Fin 2)) (Fintype.card (Fin 1))))).Nonempty)
    (g : Fin (min (Fintype.card (Fin 2)) (Fintype.card (Fin 1))) → ℝ) :
    Finset.univ.inf' hne g = g ⟨0, by simp⟩ := by
  let l₀ : Fin (min (Fintype.card (Fin 2)) (Fintype.card (Fin 1))) := ⟨0, by simp⟩
  have hsub : Subsingleton (Fin (min (Fintype.card (Fin 2)) (Fintype.card (Fin 1)))) := by
    have : min (Fintype.card (Fin 2)) (Fintype.card (Fin 1)) = 1 := by simp
    rw [this]; infer_instance
  have huniv : (Finset.univ :
      Finset (Fin (min (Fintype.card (Fin 2)) (Fintype.card (Fin 1))))) = {l₀} := by
    ext l; simp [Subsingleton.elim l l₀]
  simp [huniv, l₀]

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma norm_zero_col {m k : Type*} [Fintype m] (j : k) :
    ‖(WithLp.toLp 2 ((0 : Matrix m k 𝕜).col j) : EuclideanSpace 𝕜 m)‖ = 0 := by
  have h0 : (WithLp.toLp 2 ((0 : Matrix m k 𝕜).col j) : EuclideanSpace 𝕜 m) = 0 := by ext; rfl
  rw [h0, norm_zero]

private lemma card_eq_of_unitary_pair {n p : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] {P : Matrix n p 𝕜} (hP₁ : Pᴴ * P = 1) (hP₂ : P * Pᴴ = 1) :
    Fintype.card p = Fintype.card n := by
  let e : (p → 𝕜) ≃ₗ[𝕜] (n → 𝕜) := LinearEquiv.ofLinearMap P.mulVecLin Pᴴ.mulVecLin
    (by rw [← mulVecLin_mul, hP₂, mulVecLin_one]) (by rw [← mulVecLin_mul, hP₁, mulVecLin_one])
  simpa only [Module.finrank_fintype_fun_eq_card] using e.finrank_eq

private lemma isHermitian_diagonal_ofReal {k : Type*} [DecidableEq k] (θ : k → ℝ) :
    (diagonal (RCLike.ofReal ∘ θ : k → 𝕜)).IsHermitian := by
  ext i j; by_cases hij : i = j
  · subst hij; simp
  · simp [diagonal_apply_ne _ hij, diagonal_apply_ne _ (Ne.symm hij)]

private lemma two_smul_one_eq_add {k : Type*} [DecidableEq k] :
    (1 : Matrix k k 𝕜) + (1 : Matrix k k 𝕜) = (2 : ℝ) • (1 : Matrix k k 𝕜) := by
  rw [show (2 : ℝ) = 1 + 1 by norm_num, add_smul, one_smul]

private lemma singularValues_mul_left_of_unitary {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {U : Matrix m m 𝕜} (hU : Uᴴ * U = 1) (A : Matrix m n 𝕜) :
    (toEuclideanLin (U * A)).singularValues = (toEuclideanLin A).singularValues := by
  refine LinearMap.singularValues_eq_of_norm_apply_eq fun x ↦ ?_
  have hmul : Uᴴ.toEuclideanLin (U.toEuclideanLin (A.toEuclideanLin x)) =
      (Uᴴ * U).toEuclideanLin (A.toEuclideanLin x) := by
    ext r; exact congrFun (Matrix.mulVec_mulVec (A.toEuclideanLin x).ofLp Uᴴ U) r
  have hUA : (U * A).toEuclideanLin x = U.toEuclideanLin (A.toEuclideanLin x) := by
    ext r; exact (congrFun (Matrix.mulVec_mulVec x.ofLp U A) r).symm
  have hone : (1 : Matrix m m 𝕜).toEuclideanLin (A.toEuclideanLin x) = A.toEuclideanLin x := by
    ext r; exact congrFun (Matrix.one_mulVec (A.toEuclideanLin x).ofLp) r
  rw [hUA]; refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), ← LinearMap.adjoint_inner_right,
    ← toEuclideanLin_conjTranspose_eq_adjoint, hmul, hU, hone, inner_self_eq_norm_sq]

end PrivateHelpers

/-! ### 1. Jordan–Wielandt Block Permutation, Hadamard Conjugation, and Residual RMS -/
section JordanWielandtReduction

section ResidualRMS
variable {𝕜 m₁ m₂ k : Type*} [RCLike 𝕜] [Fintype m₁] [Fintype m₂]

/-- Root-mean-square $\sqrt{(\|E_j\|_2^2 + \|F_j\|_2^2) / 2}$ of the `j`-th left and right
off-diagonal residual columns `E : Matrix m₂ k 𝕜` and `F : Matrix m₁ k 𝕜`. -/
@[expose] def svdResidualRMS (E : Matrix m₂ k 𝕜) (F : Matrix m₁ k 𝕜) (j : k) : ℝ :=
  Real.sqrt ((‖WithLp.toLp 2 (E.col j)‖ ^ 2 + ‖WithLp.toLp 2 (F.col j)‖ ^ 2) / 2)

/-- Definitional expansion of `Papers.«arxiv-2506.01207».svdResidualRMS`. -/
theorem svdResidualRMS_def (E : Matrix m₂ k 𝕜) (F : Matrix m₁ k 𝕜) (j : k) :
    svdResidualRMS E F j =
      Real.sqrt ((‖WithLp.toLp 2 (E.col j)‖ ^ 2 + ‖WithLp.toLp 2 (F.col j)‖ ^ 2) / 2) := rfl

/-- `Papers.«arxiv-2506.01207».svdResidualRMS` is always nonnegative. -/
@[simp] theorem svdResidualRMS_nonneg (E : Matrix m₂ k 𝕜) (F : Matrix m₁ k 𝕜) (j : k) :
    0 ≤ svdResidualRMS E F j := Real.sqrt_nonneg _

/-- Squaring `Papers.«arxiv-2506.01207».svdResidualRMS` recovers the mean of the squared residual
column norms. -/
@[simp] theorem sq_svdResidualRMS (E : Matrix m₂ k 𝕜) (F : Matrix m₁ k 𝕜) (j : k) :
    svdResidualRMS E F j ^ 2 =
      (‖WithLp.toLp 2 (E.col j)‖ ^ 2 + ‖WithLp.toLp 2 (F.col j)‖ ^ 2) / 2 :=
  Real.sq_sqrt (by positivity)

/-- When the left residual `E` vanishes, `svdResidualRMS 0 F j` equals `‖F_j‖₂ / √2`. -/
@[simp, grind =] theorem svdResidualRMS_zero_left (F : Matrix m₁ k 𝕜) (j : k) :
    svdResidualRMS (0 : Matrix m₂ k 𝕜) F j = ‖WithLp.toLp 2 (F.col j)‖ / Real.sqrt 2 := by
  rw [svdResidualRMS_def, norm_zero_col, zero_pow two_ne_zero, zero_add,
    Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-- When the right residual `F` vanishes, `svdResidualRMS E 0 j` equals `‖E_j‖₂ / √2`. -/
@[simp, grind =] theorem svdResidualRMS_zero_right (E : Matrix m₂ k 𝕜) (j : k) :
    svdResidualRMS E (0 : Matrix m₁ k 𝕜) j = ‖WithLp.toLp 2 (E.col j)‖ / Real.sqrt 2 := by
  rw [svdResidualRMS_def, norm_zero_col, zero_pow two_ne_zero, add_zero,
    Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-- `svdResidualRMS E F j` never exceeds the maximum of the two `j`-th column Euclidean norms. -/
theorem svdResidualRMS_le_max (E : Matrix m₂ k 𝕜) (F : Matrix m₁ k 𝕜) (j : k) :
    svdResidualRMS E F j ≤ max ‖WithLp.toLp 2 (E.col j)‖ ‖WithLp.toLp 2 (F.col j)‖ := by
  set M := max ‖WithLp.toLp 2 (E.col j)‖ ‖WithLp.toLp 2 (F.col j)‖
  have hE : ‖WithLp.toLp 2 (E.col j)‖ ^ 2 ≤ M ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) 2
  have hF : ‖WithLp.toLp 2 (F.col j)‖ ^ 2 ≤ M ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) 2
  have hM : 0 ≤ M := (norm_nonneg _).trans (le_max_left _ _)
  rw [svdResidualRMS_def, ← Real.sqrt_sq hM]
  exact Real.sqrt_le_sqrt (by linarith)

section OpNormComparison
open scoped Matrix.Norms.L2Operator
variable [Fintype k] [DecidableEq k]

/-- The mean squared `j`-th column norm of `(E, F)` is at most `(‖E‖ ^ 2 + ‖F‖ ^ 2) / 2`. -/
theorem avg_col_norm_sq_le_avg_opNorm_sq (E : Matrix m₂ k 𝕜) (F : Matrix m₁ k 𝕜) (j : k) :
    (‖WithLp.toLp 2 (E.col j)‖ ^ 2 + ‖WithLp.toLp 2 (F.col j)‖ ^ 2) / 2 ≤
      (‖E‖ ^ 2 + ‖F‖ ^ 2) / 2 := by
  have hE := pow_le_pow_left₀ (norm_nonneg _) ((l2_opNorm_clusterSubmatrix_singleton E j
    ).symm.trans_le (l2_opNorm_clusterSubmatrix_le E {j})) 2
  have hF := pow_le_pow_left₀ (norm_nonneg _) ((l2_opNorm_clusterSubmatrix_singleton F j
    ).symm.trans_le (l2_opNorm_clusterSubmatrix_le F {j})) 2
  linarith

/-- The mean squared spectral norm `(‖E‖ ^ 2 + ‖F‖ ^ 2) / 2` is at most `max ‖E‖ ‖F‖ ^ 2`. -/
theorem avg_opNorm_sq_le_max_opNorm_sq (E : Matrix m₂ k 𝕜) (F : Matrix m₁ k 𝕜) :
    (‖E‖ ^ 2 + ‖F‖ ^ 2) / 2 ≤ max ‖E‖ ‖F‖ ^ 2 := by
  have hE : ‖E‖ ^ 2 ≤ max ‖E‖ ‖F‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg E) (le_max_left _ _) 2
  have hF : ‖F‖ ^ 2 ≤ max ‖E‖ ‖F‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg F) (le_max_right _ _) 2
  linarith

end OpNormComparison
end ResidualRMS

section BlockPermutationAndHadamard

/-- Block index permutation `(k ⊕ m₁) ⊕ (k ⊕ m₂) ≃ (k ⊕ k) ⊕ (m₁ ⊕ m₂)` swapping the second and
third summands in the Jordan–Wielandt dilation of a `2 × 2` block matrix. -/
@[expose] def jwBlockPermEquiv (k m₁ m₂ : Type*) : (k ⊕ m₁) ⊕ (k ⊕ m₂) ≃ (k ⊕ k) ⊕ (m₁ ⊕ m₂) :=
  Equiv.sumSumSumComm k m₁ k m₂

/-- Definitional expansion of `Papers.«arxiv-2506.01207».jwBlockPermEquiv`. -/
theorem jwBlockPermEquiv_def (k m₁ m₂ : Type*) :
    jwBlockPermEquiv k m₁ m₂ = Equiv.sumSumSumComm k m₁ k m₂ := rfl

@[simp, grind =] theorem jwBlockPermEquiv_apply_inl_inl (k m₁ m₂ : Type*) (a : k) :
    jwBlockPermEquiv k m₁ m₂ (Sum.inl (Sum.inl a)) = Sum.inl (Sum.inl a) := rfl
@[simp, grind =] theorem jwBlockPermEquiv_apply_inl_inr (k m₁ m₂ : Type*) (b : m₁) :
    jwBlockPermEquiv k m₁ m₂ (Sum.inl (Sum.inr b)) = Sum.inr (Sum.inl b) := rfl
@[simp, grind =] theorem jwBlockPermEquiv_apply_inr_inl (k m₁ m₂ : Type*) (c : k) :
    jwBlockPermEquiv k m₁ m₂ (Sum.inr (Sum.inl c)) = Sum.inl (Sum.inr c) := rfl
@[simp, grind =] theorem jwBlockPermEquiv_apply_inr_inr (k m₁ m₂ : Type*) (d : m₂) :
    jwBlockPermEquiv k m₁ m₂ (Sum.inr (Sum.inr d)) = Sum.inr (Sum.inr d) := rfl
@[simp, grind =] theorem jwBlockPermEquiv_symm_apply_inl_inl (k m₁ m₂ : Type*) (a : k) :
    (jwBlockPermEquiv k m₁ m₂).symm (Sum.inl (Sum.inl a)) = Sum.inl (Sum.inl a) := rfl
@[simp, grind =] theorem jwBlockPermEquiv_symm_apply_inl_inr (k m₁ m₂ : Type*) (c : k) :
    (jwBlockPermEquiv k m₁ m₂).symm (Sum.inl (Sum.inr c)) = Sum.inr (Sum.inl c) := rfl
@[simp, grind =] theorem jwBlockPermEquiv_symm_apply_inr_inl (k m₁ m₂ : Type*) (b : m₁) :
    (jwBlockPermEquiv k m₁ m₂).symm (Sum.inr (Sum.inl b)) = Sum.inl (Sum.inr b) := rfl
@[simp, grind =] theorem jwBlockPermEquiv_symm_apply_inr_inr (k m₁ m₂ : Type*) (d : m₂) :
    (jwBlockPermEquiv k m₁ m₂).symm (Sum.inr (Sum.inr d)) = Sum.inr (Sum.inr d) := rfl

/-- Signed Ritz value family `Sum.elim (-θ) θ : k ⊕ k → ℝ` placing `-θ` on `Sum.inl` and `θ` on
`Sum.inr`. -/
@[expose] def jwSignedRitz {k : Type*} (θ : k → ℝ) : k ⊕ k → ℝ := Sum.elim (-θ) θ

/-- Definitional expansion of `Papers.«arxiv-2506.01207».jwSignedRitz`. -/
theorem jwSignedRitz_def {k : Type*} (θ : k → ℝ) : jwSignedRitz θ = Sum.elim (-θ) θ := rfl
@[simp, grind =] theorem jwSignedRitz_inl {k : Type*} (θ : k → ℝ) (j : k) :
    jwSignedRitz θ (Sum.inl j) = -θ j := rfl
@[simp, grind =] theorem jwSignedRitz_inr {k : Type*} (θ : k → ℝ) (j : k) :
    jwSignedRitz θ (Sum.inr j) = θ j := rfl

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Transformed off-diagonal residual block `(1 / √2) • fromBlocks (-F) F E E` of shape
`(m₁ ⊕ m₂) × (k ⊕ k)` produced by Hadamard conjugation of the Jordan–Wielandt dilation. -/
@[expose] def jwPerturbCols {m₁ m₂ k : Type*} (E : Matrix m₂ k 𝕜) (F : Matrix m₁ k 𝕜) :
    Matrix (m₁ ⊕ m₂) (k ⊕ k) 𝕜 :=
  (1 / Real.sqrt 2 : ℝ) • fromBlocks (-F) F E E

/-- Definitional expansion of `Papers.«arxiv-2506.01207».jwPerturbCols`. -/
theorem jwPerturbCols_def {m₁ m₂ k : Type*} (E : Matrix m₂ k 𝕜) (F : Matrix m₁ k 𝕜) :
    jwPerturbCols E F = (1 / Real.sqrt 2 : ℝ) • fromBlocks (-F) F E E := rfl

@[simp, grind =] theorem jwPerturbCols_apply_inl_inl {m₁ m₂ k : Type*}
    (E : Matrix m₂ k 𝕜) (F : Matrix m₁ k 𝕜) (r₁ : m₁) (j : k) :
    jwPerturbCols E F (Sum.inl r₁) (Sum.inl j) = -(1 / Real.sqrt 2 : ℝ) • F r₁ j := by
  simp [jwPerturbCols_def]
@[simp, grind =] theorem jwPerturbCols_apply_inl_inr {m₁ m₂ k : Type*}
    (E : Matrix m₂ k 𝕜) (F : Matrix m₁ k 𝕜) (r₁ : m₁) (j : k) :
    jwPerturbCols E F (Sum.inl r₁) (Sum.inr j) = (1 / Real.sqrt 2 : ℝ) • F r₁ j := rfl
@[simp, grind =] theorem jwPerturbCols_apply_inr_inl {m₁ m₂ k : Type*}
    (E : Matrix m₂ k 𝕜) (F : Matrix m₁ k 𝕜) (r₂ : m₂) (j : k) :
    jwPerturbCols E F (Sum.inr r₂) (Sum.inl j) = (1 / Real.sqrt 2 : ℝ) • E r₂ j := rfl
@[simp, grind =] theorem jwPerturbCols_apply_inr_inr {m₁ m₂ k : Type*}
    (E : Matrix m₂ k 𝕜) (F : Matrix m₁ k 𝕜) (r₂ : m₂) (j : k) :
    jwPerturbCols E F (Sum.inr r₂) (Sum.inr j) = (1 / Real.sqrt 2 : ℝ) • E r₂ j := rfl

/-- Hadamard `2 × 2` block unitary matrix `(1 / √2) • fromBlocks 1 (-1) 1 1` on `k ⊕ k`. -/
@[expose] def jwHadamardBlock (k : Type*) [DecidableEq k] : Matrix (k ⊕ k) (k ⊕ k) 𝕜 :=
  (1 / Real.sqrt 2 : ℝ) • fromBlocks (1 : Matrix k k 𝕜) (-1) 1 1

/-- Definitional expansion of `Papers.«arxiv-2506.01207».jwHadamardBlock`. -/
theorem jwHadamardBlock_def (k : Type*) [DecidableEq k] :
    jwHadamardBlock (𝕜 := 𝕜) k =
      (1 / Real.sqrt 2 : ℝ) • fromBlocks (1 : Matrix k k 𝕜) (-1) 1 1 := rfl

@[simp, grind =] theorem jwHadamardBlock_apply_inl_inl {k : Type*} [DecidableEq k] (i j : k) :
    jwHadamardBlock (𝕜 := 𝕜) k (Sum.inl i) (Sum.inl j) =
      (1 / Real.sqrt 2 : ℝ) • (1 : Matrix k k 𝕜) i j := rfl
@[simp, grind =] theorem jwHadamardBlock_apply_inl_inr {k : Type*} [DecidableEq k] (i j : k) :
    jwHadamardBlock (𝕜 := 𝕜) k (Sum.inl i) (Sum.inr j) =
      -(1 / Real.sqrt 2 : ℝ) • (1 : Matrix k k 𝕜) i j := by simp [jwHadamardBlock_def]
@[simp, grind =] theorem jwHadamardBlock_apply_inr_inl {k : Type*} [DecidableEq k] (i j : k) :
    jwHadamardBlock (𝕜 := 𝕜) k (Sum.inr i) (Sum.inl j) =
      (1 / Real.sqrt 2 : ℝ) • (1 : Matrix k k 𝕜) i j := rfl
@[simp, grind =] theorem jwHadamardBlock_apply_inr_inr {k : Type*} [DecidableEq k] (i j : k) :
    jwHadamardBlock (𝕜 := 𝕜) k (Sum.inr i) (Sum.inr j) =
      (1 / Real.sqrt 2 : ℝ) • (1 : Matrix k k 𝕜) i j := rfl

/-- Block unitary `fromBlocks (jwHadamardBlock k) 0 0 1` on `(k ⊕ k) ⊕ (m₁ ⊕ m₂)`. -/
@[expose] def jwBlockUnitary (k m₁ m₂ : Type*) [DecidableEq k] [DecidableEq m₁] [DecidableEq m₂] :
    Matrix ((k ⊕ k) ⊕ (m₁ ⊕ m₂)) ((k ⊕ k) ⊕ (m₁ ⊕ m₂)) 𝕜 :=
  fromBlocks (jwHadamardBlock k) 0 0 1

/-- Definitional expansion of `Papers.«arxiv-2506.01207».jwBlockUnitary`. -/
theorem jwBlockUnitary_def (k m₁ m₂ : Type*) [DecidableEq k] [DecidableEq m₁] [DecidableEq m₂] :
    jwBlockUnitary (𝕜 := 𝕜) k m₁ m₂ = fromBlocks (jwHadamardBlock k) 0 0 1 := rfl

@[simp, grind =] theorem jwBlockUnitary_apply_inl_inl {k m₁ m₂ : Type*} [DecidableEq k]
    [DecidableEq m₁] [DecidableEq m₂] (x y : k ⊕ k) :
    jwBlockUnitary (𝕜 := 𝕜) k m₁ m₂ (Sum.inl x) (Sum.inl y) = jwHadamardBlock k x y := rfl
@[simp, grind =] theorem jwBlockUnitary_apply_inl_inr {k m₁ m₂ : Type*} [DecidableEq k]
    [DecidableEq m₁] [DecidableEq m₂] (x : k ⊕ k) (y : m₁ ⊕ m₂) :
    jwBlockUnitary (𝕜 := 𝕜) k m₁ m₂ (Sum.inl x) (Sum.inr y) = 0 := rfl
@[simp, grind =] theorem jwBlockUnitary_apply_inr_inl {k m₁ m₂ : Type*} [DecidableEq k]
    [DecidableEq m₁] [DecidableEq m₂] (x : m₁ ⊕ m₂) (y : k ⊕ k) :
    jwBlockUnitary (𝕜 := 𝕜) k m₁ m₂ (Sum.inr x) (Sum.inl y) = 0 := rfl
@[simp, grind =] theorem jwBlockUnitary_apply_inr_inr {k m₁ m₂ : Type*} [DecidableEq k]
    [DecidableEq m₁] [DecidableEq m₂] (x y : m₁ ⊕ m₂) :
    jwBlockUnitary (𝕜 := 𝕜) k m₁ m₂ (Sum.inr x) (Sum.inr y) =
      (1 : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) 𝕜) x y := rfl

/-- Right-unitarity of `jwHadamardBlock k`: `M * Mᴴ = 1`. -/
@[simp] theorem jwHadamardBlock_mul_conjTranspose_self (k : Type*) [Fintype k] [DecidableEq k] :
    jwHadamardBlock (𝕜 := 𝕜) k * (jwHadamardBlock (𝕜 := 𝕜) k)ᴴ = 1 := by
  rw [jwHadamardBlock_def, conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, mul_inv_sqrt_two_sq]
  simp only [fromBlocks_conjTranspose, conjTranspose_one, conjTranspose_neg, fromBlocks_multiply,
    Matrix.mul_one, Matrix.mul_neg, neg_neg, add_neg_cancel, two_smul_one_eq_add, fromBlocks_smul,
    smul_zero, smul_smul]
  norm_num [fromBlocks_one]

/-- Left-unitarity of `jwHadamardBlock k`: `Mᴴ * M = 1`. -/
@[simp] theorem conjTranspose_jwHadamardBlock_mul_self (k : Type*) [Fintype k] [DecidableEq k] :
    (jwHadamardBlock (𝕜 := 𝕜) k)ᴴ * jwHadamardBlock (𝕜 := 𝕜) k = 1 := by
  rw [jwHadamardBlock_def, conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, mul_inv_sqrt_two_sq]
  simp only [fromBlocks_conjTranspose, conjTranspose_one, conjTranspose_neg, fromBlocks_multiply,
    Matrix.mul_one, Matrix.mul_neg, neg_neg, neg_add_cancel, two_smul_one_eq_add, fromBlocks_smul,
    smul_zero, smul_smul]
  norm_num [fromBlocks_one]

/-- Right-unitarity of `jwBlockUnitary k m₁ m₂`: `P * Pᴴ = 1`. -/
@[simp] theorem jwBlockUnitary_mul_conjTranspose_self (k m₁ m₂ : Type*)
    [Fintype k] [DecidableEq k] [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂] :
    jwBlockUnitary (𝕜 := 𝕜) k m₁ m₂ * (jwBlockUnitary (𝕜 := 𝕜) k m₁ m₂)ᴴ = 1 := by
  simp [jwBlockUnitary_def, fromBlocks_conjTranspose, conjTranspose_zero, conjTranspose_one,
    fromBlocks_multiply, fromBlocks_one]

/-- Left-unitarity of `jwBlockUnitary k m₁ m₂`: `Pᴴ * P = 1`. -/
@[simp] theorem conjTranspose_jwBlockUnitary_mul_self (k m₁ m₂ : Type*)
    [Fintype k] [DecidableEq k] [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂] :
    (jwBlockUnitary (𝕜 := 𝕜) k m₁ m₂)ᴴ * jwBlockUnitary (𝕜 := 𝕜) k m₁ m₂ = 1 := by
  simp [jwBlockUnitary_def, fromBlocks_conjTranspose, conjTranspose_zero, conjTranspose_one,
    fromBlocks_multiply, fromBlocks_one]

/-- Membership of `jwBlockUnitary k m₁ m₂` in `unitaryGroup ((k ⊕ k) ⊕ (m₁ ⊕ m₂)) 𝕜`. -/
theorem jwBlockUnitary_unitary (k m₁ m₂ : Type*)
    [Fintype k] [DecidableEq k] [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂] :
    jwBlockUnitary (𝕜 := 𝕜) k m₁ m₂ ∈ unitaryGroup ((k ⊕ k) ⊕ (m₁ ⊕ m₂)) 𝕜 := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
  exact jwBlockUnitary_mul_conjTranspose_self k m₁ m₂

private lemma submatrix_jwBlockPermEquiv_blockDilation {k m₁ m₂ : Type*} [DecidableEq k]
    (θ : k → ℝ) (E : Matrix m₂ k 𝕜) (F : Matrix m₁ k 𝕜) (A₂ : Matrix m₁ m₂ 𝕜) :
    (blockDilation (fromBlocks (diagonal (RCLike.ofReal ∘ θ)) Eᴴ F A₂)).submatrix
        (jwBlockPermEquiv k m₁ m₂).symm (jwBlockPermEquiv k m₁ m₂).symm =
      fromBlocks (blockDilation (diagonal (RCLike.ofReal ∘ θ))) (fromBlocks 0 F E 0)ᴴ
        (fromBlocks 0 F E 0) (blockDilation A₂) := by
  ext ((i | i) | (r₁ | r₂)) ((j | j) | (s₁ | s₂)) <;> simp

private lemma jwHadamardBlock_conj_blockDilation_diagonal {k : Type*} [Fintype k] [DecidableEq k]
    (θ : k → ℝ) :
    jwHadamardBlock (𝕜 := 𝕜) k * blockDilation (diagonal (RCLike.ofReal ∘ θ)) *
        (jwHadamardBlock (𝕜 := 𝕜) k)ᴴ =
      diagonal (RCLike.ofReal ∘ jwSignedRitz θ) := by
  set D : Matrix k k 𝕜 := diagonal (RCLike.ofReal ∘ θ)
  have hD : Dᴴ = D := isHermitian_diagonal_ofReal θ
  rw [jwHadamardBlock_def, blockDilation_def, hD, conjTranspose_smul, star_trivial,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_inv_sqrt_two_sq]
  simp only [fromBlocks_conjTranspose, conjTranspose_one, conjTranspose_neg, fromBlocks_multiply,
    Matrix.one_mul, Matrix.neg_mul, Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg, zero_add,
    add_zero, neg_add_cancel]
  ext (i | i) (j | j)
  · by_cases hij : i = j
    · subst hij; simp only [D, fromBlocks_apply₁₁, Matrix.smul_apply, Matrix.add_apply,
        Matrix.neg_apply, diagonal_apply_eq, Function.comp_apply, jwSignedRitz_inl,
        RCLike.ofReal_neg, Algebra.smul_def, RCLike.algebraMap_eq_ofReal]
      push_cast; have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero; field_simp; ring
    · simp [D, diagonal_apply_ne _ (Sum.inl_injective.ne hij)]
  · simp
  · simp
  · by_cases hij : i = j
    · subst hij; simp only [D, fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.add_apply,
        diagonal_apply_eq, Function.comp_apply, jwSignedRitz_inr, Algebra.smul_def,
        RCLike.algebraMap_eq_ofReal]
      push_cast; have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero; field_simp; ring
    · simp [D, diagonal_apply_ne _ (Sum.inr_injective.ne hij)]

private lemma mul_conjTranspose_jwHadamardBlock_eq_jwPerturbCols {k m₁ m₂ : Type*}
    [Fintype k] [DecidableEq k] (E : Matrix m₂ k 𝕜) (F : Matrix m₁ k 𝕜) :
    fromBlocks (0 : Matrix m₁ k 𝕜) F E 0 * (jwHadamardBlock (𝕜 := 𝕜) k)ᴴ = jwPerturbCols E F := by
  rw [jwHadamardBlock_def, conjTranspose_smul, star_trivial, Matrix.mul_smul]
  simp [fromBlocks_conjTranspose, conjTranspose_one, conjTranspose_neg, fromBlocks_multiply,
    jwPerturbCols_def]

/-- **Exact Jordan–Wielandt block similarity identity**: permuting the `4 × 4` block dilation of
`fromBlocks (diagonal (RCLike.ofReal ∘ θ)) Eᴴ F A₂` by `jwBlockPermEquiv` and conjugating by
`jwBlockUnitary` yields the Hermitian Rayleigh–Ritz perturbation matrix with Ritz diagonal
`jwSignedRitz θ`, off-diagonal block `jwPerturbCols E F`, and complement `blockDilation A₂`. -/
theorem jwBlockUnitary_conj_submatrix_blockDilation {k m₁ m₂ : Type*}
    [Fintype k] [DecidableEq k] [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂]
    (θ : k → ℝ) (E : Matrix m₂ k 𝕜) (F : Matrix m₁ k 𝕜) (A₂ : Matrix m₁ m₂ 𝕜) :
    jwBlockUnitary (𝕜 := 𝕜) k m₁ m₂ *
        (blockDilation (fromBlocks (diagonal (RCLike.ofReal ∘ θ)) Eᴴ F A₂)).submatrix
          (jwBlockPermEquiv k m₁ m₂).symm (jwBlockPermEquiv k m₁ m₂).symm *
        (jwBlockUnitary (𝕜 := 𝕜) k m₁ m₂)ᴴ =
      fromBlocks (diagonal (RCLike.ofReal ∘ jwSignedRitz θ)) (jwPerturbCols E F)ᴴ
        (jwPerturbCols E F) (blockDilation A₂) := by
  have h₁₂ : jwHadamardBlock (𝕜 := 𝕜) k * (fromBlocks (0 : Matrix m₁ k 𝕜) F E 0)ᴴ =
      (jwPerturbCols E F)ᴴ := by
    rw [← mul_conjTranspose_jwHadamardBlock_eq_jwPerturbCols E F, conjTranspose_mul,
      conjTranspose_conjTranspose]
  have hPU : (jwBlockUnitary (𝕜 := 𝕜) k m₁ m₂)ᴴ = fromBlocks (jwHadamardBlock k)ᴴ 0 0 1 := by
    simp [jwBlockUnitary_def, fromBlocks_conjTranspose, conjTranspose_zero, conjTranspose_one]
  rw [submatrix_jwBlockPermEquiv_blockDilation, hPU, jwBlockUnitary_def, fromBlocks_multiply,
    fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul, Matrix.mul_one, add_zero, zero_add,
    jwHadamardBlock_conj_blockDilation_diagonal, mul_conjTranspose_jwHadamardBlock_eq_jwPerturbCols,
    h₁₂]

/-- **Sorted eigenvalue invariance under Jordan–Wielandt permutation and Hadamard conjugation**:
every sorted eigenvalue `eigenvalues₀` of the transformed Hermitian block matrix equals the
corresponding sorted eigenvalue of `blockDilation (fromBlocks (diagonal ...) Eᴴ F A₂)`. -/
theorem eigenvalues₀_jwTransformed_eq_blockDilation {k m₁ m₂ : Type*}
    [Fintype k] [DecidableEq k] [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂]
    (θ : k → ℝ) (E : Matrix m₂ k 𝕜) (F : Matrix m₁ k 𝕜) (A₂ : Matrix m₁ m₂ 𝕜)
    (q : Fin (Fintype.card ((k ⊕ k) ⊕ (m₁ ⊕ m₂)))) :
    (isHermitian_rayleighRitz_fromBlocks (jwSignedRitz θ) (jwPerturbCols E F)
        (isHermitian_blockDilation A₂)).eigenvalues₀ q =
      (isHermitian_blockDilation
        (fromBlocks (diagonal (RCLike.ofReal ∘ θ)) Eᴴ F A₂)).eigenvalues₀
        (Fin.cast (Fintype.card_congr (jwBlockPermEquiv k m₁ m₂).symm) q) := by
  let A := fromBlocks (diagonal (RCLike.ofReal ∘ θ)) Eᴴ F A₂
  let e := jwBlockPermEquiv k m₁ m₂
  let hB := isHermitian_rayleighRitz_fromBlocks (jwSignedRitz θ) (jwPerturbCols E F)
    (isHermitian_blockDilation A₂)
  let hDA := isHermitian_blockDilation A
  have hchar : (fromBlocks (diagonal (RCLike.ofReal ∘ jwSignedRitz θ)) (jwPerturbCols E F)ᴴ
      (jwPerturbCols E F) (blockDilation A₂)).charpoly = (blockDilation A).charpoly := by
    rw [← jwBlockUnitary_conj_submatrix_blockDilation, Matrix.mul_assoc, Matrix.charpoly_mul_comm,
      Matrix.mul_assoc, conjTranspose_jwBlockUnitary_mul_self, Matrix.mul_one]
    exact Matrix.charpoly_reindex e (blockDilation A)
  have hlist : List.ofFn hB.eigenvalues₀ =
      List.ofFn (hDA.eigenvalues₀ ∘ Fin.cast (Fintype.card_congr e.symm)) := by
    rw [list_ofFn_comp_finCast, ← hB.sort_roots_charpoly_eq_eigenvalues₀,
      ← hDA.sort_roots_charpoly_eq_eigenvalues₀, hchar]
  exact congrFun (List.ofFn_inj.mp hlist) q

/-- Squared Euclidean norm of the `Sum.inl j` column of `jwPerturbCols E F`. -/
theorem norm_sq_jwPerturbCols_col_inl {m₁ m₂ k : Type*} [Fintype m₁] [Fintype m₂]
    (E : Matrix m₂ k 𝕜) (F : Matrix m₁ k 𝕜) (j : k) :
    ‖WithLp.toLp 2 ((jwPerturbCols E F).col (Sum.inl j))‖ ^ 2 =
      (‖WithLp.toLp 2 (E.col j)‖ ^ 2 + ‖WithLp.toLp 2 (F.col j)‖ ^ 2) / 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  simp only [col_apply, jwPerturbCols_apply_inl_inl, jwPerturbCols_apply_inr_inl, norm_neg,
    norm_smul, mul_pow, norm_inv_sqrt_two_sq, ← Finset.mul_sum]
  ring

/-- Squared Euclidean norm of the `Sum.inr j` column of `jwPerturbCols E F`. -/
theorem norm_sq_jwPerturbCols_col_inr {m₁ m₂ k : Type*} [Fintype m₁] [Fintype m₂]
    (E : Matrix m₂ k 𝕜) (F : Matrix m₁ k 𝕜) (j : k) :
    ‖WithLp.toLp 2 ((jwPerturbCols E F).col (Sum.inr j))‖ ^ 2 =
      (‖WithLp.toLp 2 (E.col j)‖ ^ 2 + ‖WithLp.toLp 2 (F.col j)‖ ^ 2) / 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  simp only [col_apply, jwPerturbCols_apply_inl_inr, jwPerturbCols_apply_inr_inr,
    norm_smul, mul_pow, norm_inv_sqrt_two_sq, ← Finset.mul_sum]
  ring

/-- Every `Sum.inl j` column of `jwPerturbCols E F` has Euclidean norm `svdResidualRMS E F j`. -/
@[simp] theorem norm_jwPerturbCols_col_inl {m₁ m₂ k : Type*} [Fintype m₁] [Fintype m₂]
    (E : Matrix m₂ k 𝕜) (F : Matrix m₁ k 𝕜) (j : k) :
    ‖WithLp.toLp 2 ((jwPerturbCols E F).col (Sum.inl j))‖ = svdResidualRMS E F j :=
  (sq_eq_sq₀ (norm_nonneg _) (svdResidualRMS_nonneg E F j)).mp <| by
    rw [norm_sq_jwPerturbCols_col_inl, sq_svdResidualRMS]

/-- Every `Sum.inr j` column of `jwPerturbCols E F` has Euclidean norm `svdResidualRMS E F j`. -/
@[simp] theorem norm_jwPerturbCols_col_inr {m₁ m₂ k : Type*} [Fintype m₁] [Fintype m₂]
    (E : Matrix m₂ k 𝕜) (F : Matrix m₁ k 𝕜) (j : k) :
    ‖WithLp.toLp 2 ((jwPerturbCols E F).col (Sum.inr j))‖ = svdResidualRMS E F j :=
  (sq_eq_sq₀ (norm_nonneg _) (svdResidualRMS_nonneg E F j)).mp <| by
    rw [norm_sq_jwPerturbCols_col_inr, sq_svdResidualRMS]

end BlockPermutationAndHadamard
end JordanWielandtReduction

/-! ### 2. Repaired and Generalized Singular Value Perturbation Bounds -/
section SingularValuePerturbationBounds

private lemma jw_denom_eq {𝕜 k m₁ m₂ : Type*} [RCLike 𝕜] [Fintype k] [DecidableEq k]
    [Fintype m₁] [Fintype m₂] (E : Matrix m₂ k 𝕜) (F : Matrix m₁ k 𝕜) (i : k)
    (δi : ℝ) (δij δ'ij : k → ℝ) :
    δi - (∑ s ∈ (Finset.univ : Finset (k ⊕ k)).erase (Sum.inr i),
        ‖WithLp.toLp 2 ((jwPerturbCols E F).col s)‖ ^ 2 / Sum.elim δ'ij δij s) =
      δi - (∑ j ∈ Finset.univ.erase i,
          (‖WithLp.toLp 2 (E.col j)‖ ^ 2 + ‖WithLp.toLp 2 (F.col j)‖ ^ 2) / (2 * δij j)) -
        ∑ j : k,
          (‖WithLp.toLp 2 (E.col j)‖ ^ 2 + ‖WithLp.toLp 2 (F.col j)‖ ^ 2) / (2 * δ'ij j) := by
  rw [sum_erase_inr_eq]
  have h₁ : (∑ j : k, ‖WithLp.toLp 2 ((jwPerturbCols E F).col (Sum.inl j))‖ ^ 2 /
      Sum.elim δ'ij δij (Sum.inl j)) =
      ∑ j : k, (‖WithLp.toLp 2 (E.col j)‖ ^ 2 + ‖WithLp.toLp 2 (F.col j)‖ ^ 2) / (2 * δ'ij j) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [norm_sq_jwPerturbCols_col_inl, Sum.elim_inl, div_div]
  have h₂ : (∑ j ∈ Finset.univ.erase i,
      ‖WithLp.toLp 2 ((jwPerturbCols E F).col (Sum.inr j))‖ ^ 2 / Sum.elim δ'ij δij (Sum.inr j)) =
      ∑ j ∈ Finset.univ.erase i,
        (‖WithLp.toLp 2 (E.col j)‖ ^ 2 + ‖WithLp.toLp 2 (F.col j)‖ ^ 2) / (2 * δij j) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [norm_sq_jwPerturbCols_col_inr, Sum.elim_inr, div_div]
  rw [h₁, h₂]; ring

private lemma jw_off_singleton_gaps {𝕜 k m₁ m₂ : Type*} [RCLike 𝕜] [Fintype m₁] [Fintype m₂]
    {θ : k → ℝ} {E : Matrix m₂ k 𝕜} {F : Matrix m₁ k 𝕜} {i : k} {δij δ'ij : k → ℝ}
    (hgap_diff : ∀ j : k, j ≠ i → 0 < δij j ∧ δij j + svdResidualRMS E F i ≤ |θ i - θ j|)
    (hgap_sum : ∀ j : k, 0 < δ'ij j ∧ δ'ij j + svdResidualRMS E F i ≤ |θ i + θ j|) :
    ∀ s : k ⊕ k, s ≠ Sum.inr i → 0 < Sum.elim δ'ij δij s ∧
      Sum.elim δ'ij δij s + ‖WithLp.toLp 2 ((jwPerturbCols E F).col (Sum.inr i))‖ ≤
        |jwSignedRitz θ s - jwSignedRitz θ (Sum.inr i)| := by
  rintro (j | j) hs
  · refine ⟨(hgap_sum j).1, ?_⟩
    rw [Sum.elim_inl, norm_jwPerturbCols_col_inr, jwSignedRitz_inl, jwSignedRitz_inr,
      show -θ j - θ i = -(θ i + θ j) by ring, abs_neg]
    exact (hgap_sum j).2
  · have hji : j ≠ i := fun h ↦ hs (congrArg Sum.inr h)
    refine ⟨(hgap_diff j hji).1, ?_⟩
    rw [Sum.elim_inr, norm_jwPerturbCols_col_inr, jwSignedRitz_inr, jwSignedRitz_inr, abs_sub_comm]
    exact (hgap_diff j hji).2

variable {𝕜 k m₁ m₂ : Type*} [RCLike 𝕜] [Fintype k] [DecidableEq k]
  [Fintype m₁] [Fintype m₂] [DecidableEq m₂]

/-- **Repaired and dimension-generalized quadratic singular value perturbation bound**: for any
block matrix `A = fromBlocks (diagonal (RCLike.ofReal ∘ θ)) Eᴴ F A₂` (rectangular or square, empty
or nonempty `m₁, m₂`) and `i : k` with `0 ≤ θ i`, Weyl-deflated zero-eigenvalue gap `hgap₀`, `A₂`
singular-value gap `hgap₂`, difference and sum Ritz gaps `hgap_diff` and `hgap_sum`, and positive
denominator `hdenom`, `A` has a singular value at an index strictly below `min (card (k ⊕ m₁))
(card (k ⊕ m₂))` within both `di * ((‖E_i‖ ^ 2 + ‖F_i‖ ^ 2) / 2)` and `svdResidualRMS E F i` of
`θ i`. -/
theorem exists_singularValues_abs_sub_le_of_svd_weyl_gap
    (θ : k → ℝ) (E : Matrix m₂ k 𝕜) (F : Matrix m₁ k 𝕜) (A₂ : Matrix m₁ m₂ 𝕜) (i : k)
    {δi : ℝ} {δij δ'ij : k → ℝ} (hθi : 0 ≤ θ i) (hgap₀ : δi + svdResidualRMS E F i ≤ |θ i|)
    (hgap₂ : ∀ l : Fin (min (Fintype.card m₁) (Fintype.card m₂)),
      δi + svdResidualRMS E F i ≤ |θ i - (toEuclideanLin A₂).singularValues l|)
    (hgap_diff : ∀ j : k, j ≠ i → 0 < δij j ∧ δij j + svdResidualRMS E F i ≤ |θ i - θ j|)
    (hgap_sum : ∀ j : k, 0 < δ'ij j ∧ δ'ij j + svdResidualRMS E F i ≤ |θ i + θ j|)
    (hdenom : 0 < δi - (∑ j ∈ Finset.univ.erase i,
        (‖WithLp.toLp 2 (E.col j)‖ ^ 2 + ‖WithLp.toLp 2 (F.col j)‖ ^ 2) / (2 * δij j)) -
      ∑ j : k, (‖WithLp.toLp 2 (E.col j)‖ ^ 2 + ‖WithLp.toLp 2 (F.col j)‖ ^ 2) / (2 * δ'ij j)) :
    let A := fromBlocks (diagonal (RCLike.ofReal ∘ θ)) Eᴴ F A₂
    let di := (δi - (∑ j ∈ Finset.univ.erase i,
        (‖WithLp.toLp 2 (E.col j)‖ ^ 2 + ‖WithLp.toLp 2 (F.col j)‖ ^ 2) / (2 * δij j)) -
      ∑ j : k, (‖WithLp.toLp 2 (E.col j)‖ ^ 2 + ‖WithLp.toLp 2 (F.col j)‖ ^ 2) / (2 * δ'ij j))⁻¹
    ∃ r : Fin (min (Fintype.card (k ⊕ m₁)) (Fintype.card (k ⊕ m₂))),
      |(toEuclideanLin A).singularValues r - θ i| ≤
          di * ((‖WithLp.toLp 2 (E.col i)‖ ^ 2 + ‖WithLp.toLp 2 (F.col i)‖ ^ 2) / 2) ∧
        |(toEuclideanLin A).singularValues r - θ i| ≤ svdResidualRMS E F i := by
  classical
  intro A di
  have hgap₀' : δi + svdResidualRMS E F i ≤ θ i := by rwa [abs_of_nonneg hθi] at hgap₀
  have hdenom_jw : 0 < δi - ∑ s ∈ (Finset.univ : Finset (k ⊕ k)).erase (Sum.inr i),
      ‖WithLp.toLp 2 ((jwPerturbCols E F).col s)‖ ^ 2 / Sum.elim δ'ij δij s := by rwa [jw_denom_eq]
  have hsdiff : (Finset.univ : Finset (k ⊕ k)) \ ({Sum.inr i} : Finset (k ⊕ k)) =
      Finset.univ.erase (Sum.inr i) := by ext s; simp [and_comm]
  have hδi_pos : 0 < δi := cluster_gap_pos_of_denom_pos (ℐ := {Sum.inr i}) (jwPerturbCols E F)
    (fun s hs ↦ (jw_off_singleton_gaps hgap_diff hgap_sum s (Finset.notMem_singleton.mp hs)).1)
    (by rwa [hsdiff])
  obtain ⟨q, hq_quad, hq_rms⟩ := exists_eigenvalues₀_abs_sub_le_of_singleton_cluster
    (jwSignedRitz θ) (jwPerturbCols E F) (Sum.inr i) (isHermitian_blockDilation A₂)
    (δi := δi) (δij := Sum.elim δ'ij δij)
    (fun l ↦ by
      rw [jwSignedRitz_inr, norm_jwPerturbCols_col_inr]
      exact le_abs_sub_eigenvalues_blockDilation A₂ hθi hgap₀' hgap₂ l)
    (jw_off_singleton_gaps hgap_diff hgap_sum) hdenom_jw
  rw [jwSignedRitz_inr, norm_jwPerturbCols_col_inr, sq_svdResidualRMS, jw_denom_eq] at hq_quad
  rw [jwSignedRitz_inr, norm_jwPerturbCols_col_inr] at hq_rms
  let q' : Fin (Fintype.card ((k ⊕ m₁) ⊕ (k ⊕ m₂))) :=
    Fin.cast (Fintype.card_congr (jwBlockPermEquiv k m₁ m₂).symm) q
  rw [eigenvalues₀_jwTransformed_eq_blockDilation θ E F A₂ q] at hq_quad hq_rms
  have hpos : 0 < (isHermitian_blockDilation A).eigenvalues₀ q' := by
    linarith [(abs_sub_le_iff.mp hq_rms).2]
  obtain ⟨hlt, hval⟩ := lt_min_card_and_eigenvalues₀_blockDilation_eq_singularValues_of_pos A hpos
  exact ⟨⟨q', hlt⟩, hval ▸ hq_quad, hval ▸ hq_rms⟩

/-- Corollary of `exists_singularValues_abs_sub_le_of_svd_weyl_gap` recording both the quadratic
residual bound and the classical `max {‖E_i‖₂, ‖F_i‖₂}` Weyl column bound. -/
theorem exists_singularValues_abs_sub_le_max_of_svd_weyl_gap
    (θ : k → ℝ) (E : Matrix m₂ k 𝕜) (F : Matrix m₁ k 𝕜) (A₂ : Matrix m₁ m₂ 𝕜) (i : k)
    {δi : ℝ} {δij δ'ij : k → ℝ} (hθi : 0 ≤ θ i) (hgap₀ : δi + svdResidualRMS E F i ≤ |θ i|)
    (hgap₂ : ∀ l : Fin (min (Fintype.card m₁) (Fintype.card m₂)),
      δi + svdResidualRMS E F i ≤ |θ i - (toEuclideanLin A₂).singularValues l|)
    (hgap_diff : ∀ j : k, j ≠ i → 0 < δij j ∧ δij j + svdResidualRMS E F i ≤ |θ i - θ j|)
    (hgap_sum : ∀ j : k, 0 < δ'ij j ∧ δ'ij j + svdResidualRMS E F i ≤ |θ i + θ j|)
    (hdenom : 0 < δi - (∑ j ∈ Finset.univ.erase i,
        (‖WithLp.toLp 2 (E.col j)‖ ^ 2 + ‖WithLp.toLp 2 (F.col j)‖ ^ 2) / (2 * δij j)) -
      ∑ j : k, (‖WithLp.toLp 2 (E.col j)‖ ^ 2 + ‖WithLp.toLp 2 (F.col j)‖ ^ 2) / (2 * δ'ij j)) :
    ∃ r : Fin (min (Fintype.card (k ⊕ m₁)) (Fintype.card (k ⊕ m₂))),
      |(toEuclideanLin (fromBlocks (diagonal (RCLike.ofReal ∘ θ)) Eᴴ F A₂)).singularValues r -
          θ i| ≤
        (δi - (∑ j ∈ Finset.univ.erase i,
            (‖WithLp.toLp 2 (E.col j)‖ ^ 2 + ‖WithLp.toLp 2 (F.col j)‖ ^ 2) / (2 * δij j)) -
          ∑ j : k,
            (‖WithLp.toLp 2 (E.col j)‖ ^ 2 + ‖WithLp.toLp 2 (F.col j)‖ ^ 2) / (2 * δ'ij j))⁻¹ *
          ((‖WithLp.toLp 2 (E.col i)‖ ^ 2 + ‖WithLp.toLp 2 (F.col i)‖ ^ 2) / 2) ∧
      |(toEuclideanLin (fromBlocks (diagonal (RCLike.ofReal ∘ θ)) Eᴴ F A₂)).singularValues r -
          θ i| ≤
        max ‖WithLp.toLp 2 (E.col i)‖ ‖WithLp.toLp 2 (F.col i)‖ := by
  obtain ⟨r, hr₁, hr₂⟩ := exists_singularValues_abs_sub_le_of_svd_weyl_gap
    θ E F A₂ i hθi hgap₀ hgap₂ hgap_diff hgap_sum hdenom
  exact ⟨r, hr₁, hr₂.trans (svdResidualRMS_le_max E F i)⟩

/-- **Concrete `min` / `Finset.inf'` singular value perturbation bound**: when
`0 < min (Fintype.card m₁) (Fintype.card m₂)` and `0 ≤ θ i`, instantiating `δi`, `δij`, and `δ'ij`
with `min |θ i| (inf'_l |θ i - σ_l(A₂)|) - svdResidualRMS E F i` yields the quadratic error bound.
-/
theorem exists_singularValues_abs_sub_le_of_svd_inf'
    (θ : k → ℝ) (E : Matrix m₂ k 𝕜) (F : Matrix m₁ k 𝕜) (A₂ : Matrix m₁ m₂ 𝕜) (i : k)
    (hmin : 0 < min (Fintype.card m₁) (Fintype.card m₂)) (hθi : 0 ≤ θ i)
    (hδij : ∀ j : k, j ≠ i → 0 < |θ i - θ j| - svdResidualRMS E F i)
    (hδ'ij : ∀ j : k, 0 < |θ i + θ j| - svdResidualRMS E F i)
    (hdenom : 0 < (min |θ i|
        (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hmin))
          fun l : Fin (min (Fintype.card m₁) (Fintype.card m₂)) ↦
            |θ i - (toEuclideanLin A₂).singularValues l|) - svdResidualRMS E F i) -
      (∑ j ∈ Finset.univ.erase i,
        (‖WithLp.toLp 2 (E.col j)‖ ^ 2 + ‖WithLp.toLp 2 (F.col j)‖ ^ 2) /
          (2 * (|θ i - θ j| - svdResidualRMS E F i))) -
      ∑ j : k, (‖WithLp.toLp 2 (E.col j)‖ ^ 2 + ‖WithLp.toLp 2 (F.col j)‖ ^ 2) /
        (2 * (|θ i + θ j| - svdResidualRMS E F i))) :
    let A := fromBlocks (diagonal (RCLike.ofReal ∘ θ)) Eᴴ F A₂
    let δi := min |θ i|
      (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hmin))
        fun l : Fin (min (Fintype.card m₁) (Fintype.card m₂)) ↦
          |θ i - (toEuclideanLin A₂).singularValues l|) - svdResidualRMS E F i
    let di := (δi - (∑ j ∈ Finset.univ.erase i,
        (‖WithLp.toLp 2 (E.col j)‖ ^ 2 + ‖WithLp.toLp 2 (F.col j)‖ ^ 2) /
          (2 * (|θ i - θ j| - svdResidualRMS E F i))) -
      ∑ j : k, (‖WithLp.toLp 2 (E.col j)‖ ^ 2 + ‖WithLp.toLp 2 (F.col j)‖ ^ 2) /
        (2 * (|θ i + θ j| - svdResidualRMS E F i)))⁻¹
    ∃ r : Fin (min (Fintype.card (k ⊕ m₁)) (Fintype.card (k ⊕ m₂))),
      |(toEuclideanLin A).singularValues r - θ i| ≤
          di * ((‖WithLp.toLp 2 (E.col i)‖ ^ 2 + ‖WithLp.toLp 2 (F.col i)‖ ^ 2) / 2) ∧
        |(toEuclideanLin A).singularValues r - θ i| ≤ svdResidualRMS E F i :=
  exists_singularValues_abs_sub_le_of_svd_weyl_gap θ E F A₂ i hθi
    (by
      have hle₀ := min_le_left (|θ i|)
        (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hmin))
          fun l : Fin (min (Fintype.card m₁) (Fintype.card m₂)) ↦
            |θ i - (toEuclideanLin A₂).singularValues l|)
      linarith)
    (fun l ↦ by
      have hle₁ := min_le_right |θ i|
        (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hmin))
          fun l' : Fin (min (Fintype.card m₁) (Fintype.card m₂)) ↦
            |θ i - (toEuclideanLin A₂).singularValues l'|)
      have hle₂ := Finset.inf'_le
        (fun l' : Fin (min (Fintype.card m₁) (Fintype.card m₂)) ↦
          |θ i - (toEuclideanLin A₂).singularValues l'|) (Finset.mem_univ l)
      linarith)
    (fun j hji ↦ ⟨hδij j hji, by linarith⟩) (fun j ↦ ⟨hδ'ij j, by linarith⟩) hdenom

/-- **Square-complement singular value perturbation bound (`Fintype.card m₁ = Fintype.card m₂`)**:
when `A₂` is square, neither `blockDilation A₂` nor `blockDilation A` has forced rectangular zero
eigenvalues, so `δi + svdResidualRMS E F i ≤ |θ i|` can be omitted entirely. -/
theorem exists_singularValues_abs_sub_le_of_svd_card_eq
    (θ : k → ℝ) (E : Matrix m₂ k 𝕜) (F : Matrix m₁ k 𝕜) (A₂ : Matrix m₁ m₂ 𝕜)
    (hm : Fintype.card m₁ = Fintype.card m₂) (i : k) {δi : ℝ} {δij δ'ij : k → ℝ} (hθi : 0 ≤ θ i)
    (hgap₂ : ∀ l : Fin (Fintype.card m₁),
      δi + svdResidualRMS E F i ≤ |θ i - (toEuclideanLin A₂).singularValues l|)
    (hgap_diff : ∀ j : k, j ≠ i → 0 < δij j ∧ δij j + svdResidualRMS E F i ≤ |θ i - θ j|)
    (hgap_sum : ∀ j : k, 0 < δ'ij j ∧ δ'ij j + svdResidualRMS E F i ≤ |θ i + θ j|)
    (hdenom : 0 < δi - (∑ j ∈ Finset.univ.erase i,
        (‖WithLp.toLp 2 (E.col j)‖ ^ 2 + ‖WithLp.toLp 2 (F.col j)‖ ^ 2) / (2 * δij j)) -
      ∑ j : k, (‖WithLp.toLp 2 (E.col j)‖ ^ 2 + ‖WithLp.toLp 2 (F.col j)‖ ^ 2) / (2 * δ'ij j)) :
    ∃ r : Fin (Fintype.card (k ⊕ m₁)),
      |(toEuclideanLin (fromBlocks (diagonal (RCLike.ofReal ∘ θ)) Eᴴ F A₂)).singularValues r -
          θ i| ≤
        (δi - (∑ j ∈ Finset.univ.erase i,
            (‖WithLp.toLp 2 (E.col j)‖ ^ 2 + ‖WithLp.toLp 2 (F.col j)‖ ^ 2) / (2 * δij j)) -
          ∑ j : k,
            (‖WithLp.toLp 2 (E.col j)‖ ^ 2 + ‖WithLp.toLp 2 (F.col j)‖ ^ 2) / (2 * δ'ij j))⁻¹ *
          ((‖WithLp.toLp 2 (E.col i)‖ ^ 2 + ‖WithLp.toLp 2 (F.col i)‖ ^ 2) / 2) ∧
      |(toEuclideanLin (fromBlocks (diagonal (RCLike.ofReal ∘ θ)) Eᴴ F A₂)).singularValues r -
          θ i| ≤
        svdResidualRMS E F i := by
  classical
  let A := fromBlocks (diagonal (RCLike.ofReal ∘ θ)) Eᴴ F A₂
  obtain ⟨q, hq_quad, hq_rms⟩ := exists_eigenvalues₀_abs_sub_le_of_singleton_cluster
    (jwSignedRitz θ) (jwPerturbCols E F) (Sum.inr i) (isHermitian_blockDilation A₂)
    (δi := δi) (δij := Sum.elim δ'ij δij)
    (fun l ↦ by
      rw [jwSignedRitz_inr, norm_jwPerturbCols_col_inr]
      exact le_abs_sub_eigenvalues_blockDilation_of_card_eq A₂ hm hθi hgap₂ l)
    (jw_off_singleton_gaps hgap_diff hgap_sum) (by rwa [jw_denom_eq])
  rw [jwSignedRitz_inr, norm_jwPerturbCols_col_inr, sq_svdResidualRMS, jw_denom_eq] at hq_quad
  rw [jwSignedRitz_inr, norm_jwPerturbCols_col_inr] at hq_rms
  let q' : Fin (Fintype.card ((k ⊕ m₁) ⊕ (k ⊕ m₂))) :=
    Fin.cast (Fintype.card_congr (jwBlockPermEquiv k m₁ m₂).symm) q
  rw [eigenvalues₀_jwTransformed_eq_blockDilation θ E F A₂ q] at hq_quad hq_rms
  have hcardA : Fintype.card (k ⊕ m₁) = Fintype.card (k ⊕ m₂) := by
    rw [Fintype.card_sum, Fintype.card_sum, hm]
  have hmem : (isHermitian_blockDilation A).eigenvalues₀ q' ∈ spectrum ℝ (blockDilation A) := by
    rw [← (isHermitian_blockDilation A).eigenvalues_apply_equivOfCardEq q']
    exact (isHermitian_blockDilation A).eigenvalues_mem_spectrum_real _
  rw [spectrum_real_blockDilation_eq_of_card_eq A hcardA] at hmem
  rcases hmem with ⟨r, hr⟩ | ⟨r, hr⟩
  · dsimp only at hr; rw [← hr] at hq_quad hq_rms; exact ⟨r, hq_quad, hq_rms⟩
  · dsimp only at hr
    have hσ : 0 ≤ (toEuclideanLin A).singularValues r := (toEuclideanLin A).singularValues_nonneg r
    have hle : |(toEuclideanLin A).singularValues r - θ i| ≤
        |(isHermitian_blockDilation A).eigenvalues₀ q' - θ i| := by
      rw [← hr, show -(toEuclideanLin A).singularValues r - θ i =
        -((toEuclideanLin A).singularValues r + θ i) by ring, abs_neg,
        abs_of_nonneg (add_nonneg hσ hθi), abs_le]
      constructor <;> linarith
    exact ⟨r, hle.trans hq_quad, hle.trans hq_rms⟩

/-- **Unconditional arbitrary-sign modulus singular value perturbation bound**: for any real
diagonal entries `θ : k → ℝ` of arbitrary sign, if `|θ i|` is separated from `0` and from the
singular values of `A₂` by `δi + svdResidualRMS E F i`, then `A` possesses a singular value within
`di * ((‖E_i‖ ^ 2 + ‖F_i‖ ^ 2) / 2)` (and within `svdResidualRMS E F i`) of `|θ i|`. -/
theorem exists_singularValues_abs_sub_abs_le_of_svd_weyl_gap
    (θ : k → ℝ) (E : Matrix m₂ k 𝕜) (F : Matrix m₁ k 𝕜) (A₂ : Matrix m₁ m₂ 𝕜) (i : k)
    {δi : ℝ} {δij δ'ij : k → ℝ} (hgap₀ : δi + svdResidualRMS E F i ≤ |θ i|)
    (hgap₂ : ∀ l : Fin (min (Fintype.card m₁) (Fintype.card m₂)),
      δi + svdResidualRMS E F i ≤ |(|θ i| - (toEuclideanLin A₂).singularValues l)|)
    (hgap_diff : ∀ j : k, j ≠ i → 0 < δij j ∧ δij j + svdResidualRMS E F i ≤ |θ i - θ j|)
    (hgap_sum : ∀ j : k, 0 < δ'ij j ∧ δ'ij j + svdResidualRMS E F i ≤ |θ i + θ j|)
    (hdenom : 0 < δi - (∑ j ∈ Finset.univ.erase i,
        (‖WithLp.toLp 2 (E.col j)‖ ^ 2 + ‖WithLp.toLp 2 (F.col j)‖ ^ 2) / (2 * δij j)) -
      ∑ j : k, (‖WithLp.toLp 2 (E.col j)‖ ^ 2 + ‖WithLp.toLp 2 (F.col j)‖ ^ 2) / (2 * δ'ij j)) :
    ∃ r : Fin (min (Fintype.card (k ⊕ m₁)) (Fintype.card (k ⊕ m₂))),
      |(toEuclideanLin (fromBlocks (diagonal (RCLike.ofReal ∘ θ)) Eᴴ F A₂)).singularValues r -
          (|θ i|)| ≤
        (δi - (∑ j ∈ Finset.univ.erase i,
            (‖WithLp.toLp 2 (E.col j)‖ ^ 2 + ‖WithLp.toLp 2 (F.col j)‖ ^ 2) / (2 * δij j)) -
          ∑ j : k,
            (‖WithLp.toLp 2 (E.col j)‖ ^ 2 + ‖WithLp.toLp 2 (F.col j)‖ ^ 2) / (2 * δ'ij j))⁻¹ *
          ((‖WithLp.toLp 2 (E.col i)‖ ^ 2 + ‖WithLp.toLp 2 (F.col i)‖ ^ 2) / 2) ∧
      |(toEuclideanLin (fromBlocks (diagonal (RCLike.ofReal ∘ θ)) Eᴴ F A₂)).singularValues r -
          (|θ i|)| ≤ svdResidualRMS E F i := by
  classical
  rcases le_or_gt 0 (θ i) with hθi | hneg
  · simpa only [abs_of_nonneg hθi] using exists_singularValues_abs_sub_le_of_svd_weyl_gap
      θ E F A₂ i hθi hgap₀ (by simpa only [abs_of_nonneg hθi] using hgap₂) hgap_diff hgap_sum hdenom
  · let θ' : k → ℝ := fun j ↦ if j = i then -θ i else θ j
    let S : Matrix k k 𝕜 := diagonal fun j ↦ if j = i then (-1 : 𝕜) else 1
    let E' : Matrix m₂ k 𝕜 := E * S
    let U : Matrix (k ⊕ m₁) (k ⊕ m₁) 𝕜 := fromBlocks S 0 0 1
    have hSH : Sᴴ = S := by
      ext a b; by_cases hab : a = b
      · subst hab; by_cases hai : a = i <;> simp [S, hai]
      · simp [S, diagonal_apply_ne _ hab, diagonal_apply_ne _ (Ne.symm hab)]
    have hSS : Sᴴ * S = 1 := by
      rw [hSH, diagonal_mul_diagonal]; ext a b; by_cases hab : a = b
      · subst hab; by_cases hai : a = i <;> simp [hai]
      · simp [diagonal_apply_ne _ hab, Matrix.one_apply_ne hab]
    have hUU : Uᴴ * U = 1 := by
      rw [fromBlocks_conjTranspose, conjTranspose_zero, conjTranspose_one, fromBlocks_multiply]
      simp [hSS, fromBlocks_one]
    have hUA : U * fromBlocks (diagonal (RCLike.ofReal ∘ θ)) Eᴴ F A₂ =
        fromBlocks (diagonal (RCLike.ofReal ∘ θ')) E'ᴴ F A₂ := by
      have hdiag : S * diagonal (RCLike.ofReal ∘ θ) = diagonal (RCLike.ofReal ∘ θ') := by
        rw [diagonal_mul_diagonal]; congr 1; ext j; by_cases hji : j = i <;> simp [θ', hji]
      have hE' : S * Eᴴ = E'ᴴ := by rw [conjTranspose_mul, hSH]
      rw [fromBlocks_multiply]; simp [hdiag, hE']
    have hcol : ∀ j : k, ‖WithLp.toLp 2 (E'.col j)‖ = ‖WithLp.toLp 2 (E.col j)‖ := fun j ↦ by
      have hcol_eq : E'.col j = (if j = i then (-1 : 𝕜) else 1) • E.col j := by
        ext r₂; simp only [E', S, col_apply, Matrix.mul_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single j (fun l _ hlj ↦ by simp [diagonal_apply_ne _ hlj])
          (fun h ↦ absurd (Finset.mem_univ j) h)]; simp [mul_comm]
      rw [hcol_eq]; by_cases hji : j = i <;> simp [hji]
    have hrms : svdResidualRMS E' F i = svdResidualRMS E F i := by simp [svdResidualRMS_def, hcol]
    let δ'ij_new : k → ℝ := fun j ↦ if j = i then δ'ij i else δij j
    have hsum_swap :
        (∑ j ∈ Finset.univ.erase i,
          (‖WithLp.toLp 2 (E'.col j)‖ ^ 2 + ‖WithLp.toLp 2 (F.col j)‖ ^ 2) / (2 * δ'ij j)) +
        (∑ j : k,
          (‖WithLp.toLp 2 (E'.col j)‖ ^ 2 + ‖WithLp.toLp 2 (F.col j)‖ ^ 2) / (2 * δ'ij_new j)) =
        (∑ j ∈ Finset.univ.erase i,
          (‖WithLp.toLp 2 (E.col j)‖ ^ 2 + ‖WithLp.toLp 2 (F.col j)‖ ^ 2) / (2 * δij j)) +
        (∑ j : k,
          (‖WithLp.toLp 2 (E.col j)‖ ^ 2 + ‖WithLp.toLp 2 (F.col j)‖ ^ 2) / (2 * δ'ij j)) := by
      simp_rw [hcol]
      rw [← Finset.add_sum_erase Finset.univ
          (fun j ↦ (‖WithLp.toLp 2 (E.col j)‖ ^ 2 + ‖WithLp.toLp 2 (F.col j)‖ ^ 2) /
            (2 * δ'ij_new j)) (Finset.mem_univ i),
        ← Finset.add_sum_erase Finset.univ
          (fun j ↦ (‖WithLp.toLp 2 (E.col j)‖ ^ 2 + ‖WithLp.toLp 2 (F.col j)‖ ^ 2) /
            (2 * δ'ij j)) (Finset.mem_univ i)]
      have herase : (∑ j ∈ Finset.univ.erase i,
          (‖WithLp.toLp 2 (E.col j)‖ ^ 2 + ‖WithLp.toLp 2 (F.col j)‖ ^ 2) / (2 * δ'ij_new j)) =
          ∑ j ∈ Finset.univ.erase i,
            (‖WithLp.toLp 2 (E.col j)‖ ^ 2 + ‖WithLp.toLp 2 (F.col j)‖ ^ 2) / (2 * δij j) :=
        Finset.sum_congr rfl fun j hj ↦ by simp [δ'ij_new, Finset.ne_of_mem_erase hj]
      simp only [δ'ij_new, ite_true, herase]; ring
    have hθ'i : θ' i = |θ i| := by simp [θ', abs_of_neg hneg]
    obtain ⟨r, hr₁, hr₂⟩ := exists_singularValues_abs_sub_le_of_svd_weyl_gap
      θ' E' F A₂ i (δi := δi) (δij := δ'ij) (δ'ij := δ'ij_new)
      (by simp [θ']; linarith) (by rw [hrms, hθ'i, abs_abs]; exact hgap₀)
      (fun l ↦ by rw [hrms, hθ'i]; exact hgap₂ l)
      (fun j hji ↦ ⟨(hgap_sum j).1, by
        rw [hrms]; simp only [θ', hji, ↓reduceIte]
        rw [show -θ i - θ j = -(θ i + θ j) by ring, abs_neg]; exact (hgap_sum j).2⟩)
      (fun j ↦ by
        by_cases hji : j = i
        · subst hji; refine ⟨by simpa [δ'ij_new] using (hgap_sum j).1, ?_⟩
          rw [hrms]; simp only [δ'ij_new, θ', ↓reduceIte]
          rw [show -θ j + -θ j = -(θ j + θ j) by ring, abs_neg]; exact (hgap_sum j).2
        · refine ⟨by simpa [δ'ij_new, hji] using (hgap_diff j hji).1, ?_⟩
          rw [hrms]; simp only [δ'ij_new, θ', hji, ↓reduceIte]
          rw [show -θ i + θ j = -(θ i - θ j) by ring, abs_neg]; exact (hgap_diff j hji).2)
      (by linarith [hsum_swap])
    have hsv := singularValues_mul_left_of_unitary hUU
      (fromBlocks (diagonal (RCLike.ofReal ∘ θ)) Eᴴ F A₂)
    rw [hUA] at hsv
    refine ⟨r, ?_, ?_⟩
    · rw [← hsv, ← hθ'i, ← hcol i]; refine hr₁.trans_eq ?_; congr 2; linarith [hsum_swap]
    · rwa [← hsv, ← hθ'i, ← hrms]

end SingularValuePerturbationBounds

/-! ### 3. End-to-End Petrov–Galerkin and HMT Randomized SVD Error Bounds -/
section SubspaceSVDBounds

variable {𝕜 n₁ n₂ k d m₁ m₂ : Type*} [RCLike 𝕜]
  [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
  [Fintype k] [DecidableEq k] [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂]

/-- **End-to-end two-sided Petrov–Galerkin singular value perturbation bound**: given orthonormal
trial bases `Q₁ : Matrix n₁ k 𝕜` and `Q₂ : Matrix n₂ (k ⊕ d) 𝕜`, completions `Q₁_perp` and
`Q₂_perp`, and projected SVD `Q₁ᴴ * A * Q₂ = X * fromCols (diagonal (ofReal ∘ θ)) 0 * Yᴴ` with
`0 ≤ θ i`, bounds the singular value error via `‖Aᴴ û_j - θ_j v̂_j‖` and `‖A v̂_j - θ_j û_j‖`. -/
theorem exists_petrovGalerkin_singularValues_abs_sub_le [Fintype d] [DecidableEq d]
    (A : Matrix n₁ n₂ 𝕜) {Q₁ : Matrix n₁ k 𝕜} (hQ₁ : Q₁ᴴ * Q₁ = 1)
    {Q₁_perp : Matrix n₁ m₁ 𝕜} (hQ₁_perp : Q₁_perpᴴ * Q₁_perp = 1)
    (horth₁ : Q₁ᴴ * Q₁_perp = 0) (hsum₁ : Q₁ * Q₁ᴴ + Q₁_perp * Q₁_perpᴴ = 1)
    {Q₂ : Matrix n₂ (k ⊕ d) 𝕜} (hQ₂ : Q₂ᴴ * Q₂ = 1)
    {Q₂_perp : Matrix n₂ m₂ 𝕜} (hQ₂_perp : Q₂_perpᴴ * Q₂_perp = 1)
    (horth₂ : Q₂ᴴ * Q₂_perp = 0) (hsum₂ : Q₂ * Q₂ᴴ + Q₂_perp * Q₂_perpᴴ = 1)
    {X : Matrix k k 𝕜} (hX : X ∈ unitaryGroup k 𝕜)
    {Y : Matrix (k ⊕ d) (k ⊕ d) 𝕜} (hY : Y ∈ unitaryGroup (k ⊕ d) 𝕜)
    {θ : k → ℝ} (hPG : Q₁ᴴ * A * Q₂ = X * fromCols (diagonal (RCLike.ofReal ∘ θ)) 0 * Yᴴ)
    (i : k) {δi : ℝ} {δij δ'ij : k → ℝ} (hθi : 0 ≤ θ i)
    (hgap₀ : δi + Real.sqrt
        ((‖Aᴴ.toEuclideanLin (WithLp.toLp 2 ((Q₁ * X).col i)) -
            (θ i : 𝕜) • WithLp.toLp 2 (((Q₂ * Y).submatrix id Sum.inl).col i)‖ ^ 2 +
          ‖A.toEuclideanLin (WithLp.toLp 2 (((Q₂ * Y).submatrix id Sum.inl).col i)) -
            (θ i : 𝕜) • WithLp.toLp 2 ((Q₁ * X).col i)‖ ^ 2) / 2) ≤ |θ i|)
    (hgap₂ : ∀ l : Fin (min (Fintype.card m₁) (Fintype.card (d ⊕ m₂))),
      δi + Real.sqrt
        ((‖Aᴴ.toEuclideanLin (WithLp.toLp 2 ((Q₁ * X).col i)) -
            (θ i : 𝕜) • WithLp.toLp 2 (((Q₂ * Y).submatrix id Sum.inl).col i)‖ ^ 2 +
          ‖A.toEuclideanLin (WithLp.toLp 2 (((Q₂ * Y).submatrix id Sum.inl).col i)) -
            (θ i : 𝕜) • WithLp.toLp 2 ((Q₁ * X).col i)‖ ^ 2) / 2) ≤
        |θ i - (toEuclideanLin
          (Q₁_perpᴴ * A * fromCols ((Q₂ * Y).submatrix id Sum.inr) Q₂_perp)).singularValues l|)
    (hgap_diff : ∀ j : k, j ≠ i → 0 < δij j ∧ δij j + Real.sqrt
        ((‖Aᴴ.toEuclideanLin (WithLp.toLp 2 ((Q₁ * X).col i)) -
            (θ i : 𝕜) • WithLp.toLp 2 (((Q₂ * Y).submatrix id Sum.inl).col i)‖ ^ 2 +
          ‖A.toEuclideanLin (WithLp.toLp 2 (((Q₂ * Y).submatrix id Sum.inl).col i)) -
            (θ i : 𝕜) • WithLp.toLp 2 ((Q₁ * X).col i)‖ ^ 2) / 2) ≤ |θ i - θ j|)
    (hgap_sum : ∀ j : k, 0 < δ'ij j ∧ δ'ij j + Real.sqrt
        ((‖Aᴴ.toEuclideanLin (WithLp.toLp 2 ((Q₁ * X).col i)) -
            (θ i : 𝕜) • WithLp.toLp 2 (((Q₂ * Y).submatrix id Sum.inl).col i)‖ ^ 2 +
          ‖A.toEuclideanLin (WithLp.toLp 2 (((Q₂ * Y).submatrix id Sum.inl).col i)) -
            (θ i : 𝕜) • WithLp.toLp 2 ((Q₁ * X).col i)‖ ^ 2) / 2) ≤ |θ i + θ j|)
    (hdenom :
      let resSq : k → ℝ := fun j ↦
        ‖Aᴴ.toEuclideanLin (WithLp.toLp 2 ((Q₁ * X).col j)) -
            (θ j : 𝕜) • WithLp.toLp 2 (((Q₂ * Y).submatrix id Sum.inl).col j)‖ ^ 2 +
          ‖A.toEuclideanLin (WithLp.toLp 2 (((Q₂ * Y).submatrix id Sum.inl).col j)) -
            (θ j : 𝕜) • WithLp.toLp 2 ((Q₁ * X).col j)‖ ^ 2
      0 < δi - (∑ j ∈ Finset.univ.erase i, resSq j / (2 * δij j)) -
        ∑ j : k, resSq j / (2 * δ'ij j)) :
    let resSq : k → ℝ := fun j ↦
      ‖Aᴴ.toEuclideanLin (WithLp.toLp 2 ((Q₁ * X).col j)) -
          (θ j : 𝕜) • WithLp.toLp 2 (((Q₂ * Y).submatrix id Sum.inl).col j)‖ ^ 2 +
        ‖A.toEuclideanLin (WithLp.toLp 2 (((Q₂ * Y).submatrix id Sum.inl).col j)) -
          (θ j : 𝕜) • WithLp.toLp 2 ((Q₁ * X).col j)‖ ^ 2
    let di := (δi - (∑ j ∈ Finset.univ.erase i, resSq j / (2 * δij j)) -
      ∑ j : k, resSq j / (2 * δ'ij j))⁻¹
    ∃ r : Fin (min (Fintype.card n₁) (Fintype.card n₂)),
      |(toEuclideanLin A).singularValues r - θ i| ≤ di * (resSq i / 2) ∧
        |(toEuclideanLin A).singularValues r - θ i| ≤ Real.sqrt (resSq i / 2) := by
  intro resSq di
  let U_hat := Q₁ * X; let V_hat := (Q₂ * Y).submatrix id Sum.inl
  let W_perp := fromCols ((Q₂ * Y).submatrix id Sum.inr) Q₂_perp
  let E := W_perpᴴ * Aᴴ * U_hat; let F := Q₁_perpᴴ * A * V_hat; let A₂ := Q₁_perpᴴ * A * W_perp
  have hE := norm_petrovGalerkin_left_residual_col A hX hY hPG hQ₂ horth₂ hsum₂
  have hF := norm_petrovGalerkin_right_residual_col A hX hY hPG hQ₁ horth₁ hsum₁
  have hsq : ∀ j : k, ‖WithLp.toLp 2 (E.col j)‖ ^ 2 + ‖WithLp.toLp 2 (F.col j)‖ ^ 2 = resSq j :=
    fun j ↦ by rw [hE j, hF j]
  have hrms : svdResidualRMS E F i = Real.sqrt (resSq i / 2) := by rw [svdResidualRMS_def, hsq i]
  obtain ⟨r₀, hr₁, hr₂⟩ := exists_singularValues_abs_sub_le_of_svd_weyl_gap θ E F A₂ i hθi
    (by rwa [hrms]) (fun l ↦ by rw [hrms]; exact hgap₂ l)
    (fun j hji ↦ by rw [hrms]; exact hgap_diff j hji)
    (fun j ↦ by rw [hrms]; exact hgap_sum j) (by simp_rw [hsq]; exact hdenom)
  have hsv := singularValues_petrovGalerkin_fromBlocks A hX hY hPG hsum₁ hsum₂
  dsimp only at hsv
  have hL := petrovGalerkin_left_orthonormal_partition hQ₁ hQ₁_perp horth₁ hsum₁ hX
  have hR := petrovGalerkin_right_orthonormal_partition hQ₂ hQ₂_perp horth₂ hsum₂ hY
  have hmin_eq : min (Fintype.card (k ⊕ m₁)) (Fintype.card (k ⊕ (d ⊕ m₂))) =
      min (Fintype.card n₁) (Fintype.card n₂) := by
    rw [card_eq_of_unitary_pair hL.1 hL.2, card_eq_of_unitary_pair hR.1 hR.2]
  refine ⟨Fin.cast hmin_eq r₀, ?_, ?_⟩
  · simp_rw [hsq] at hr₁; simpa only [Fin.val_cast, ← hsv] using hr₁
  · rw [hrms] at hr₂; simpa only [Fin.val_cast, ← hsv] using hr₂

/-- **End-to-end HMT one-sided randomized SVD singular value perturbation bound**: for the full SVD
`Q₁ᴴ * A = U₀ * fromCols (diagonal (ofReal ∘ θ)) 0 * (fromCols V₀ V₀_perp)ᴴ` of a left projection,
the left residual vanishes identically (`Aᴴ (Q₁ * U₀)_i = θ_i (V₀)_i`) and `A` possesses an exact
singular value within `di * (‖A (V₀)_i - θ_i (Q₁ * U₀)_i‖ ^ 2 / 2)` (and within
`‖A (V₀)_i - θ_i (Q₁ * U₀)_i‖ / √2`) of `θ i`, establishing the factor-of-two quadratic residual
advantage of HMT over two-sided Petrov–Galerkin projection. -/
theorem exists_hmt_singularValues_abs_sub_le (A : Matrix n₁ n₂ 𝕜)
    {Q₁ : Matrix n₁ k 𝕜} (hQ₁ : Q₁ᴴ * Q₁ = 1) {Q₁_perp : Matrix n₁ m₁ 𝕜}
    (hQ₁_perp : Q₁_perpᴴ * Q₁_perp = 1) (horthQ : Q₁ᴴ * Q₁_perp = 0)
    (hsumQ : Q₁ * Q₁ᴴ + Q₁_perp * Q₁_perpᴴ = 1) {U₀ : Matrix k k 𝕜} (hU₀ : U₀ ∈ unitaryGroup k 𝕜)
    {V₀ : Matrix n₂ k 𝕜} (hV₀ : V₀ᴴ * V₀ = 1) {V₀_perp : Matrix n₂ m₂ 𝕜}
    (hV₀_perp : V₀_perpᴴ * V₀_perp = 1) (horthV : V₀ᴴ * V₀_perp = 0)
    (hsumV : V₀ * V₀ᴴ + V₀_perp * V₀_perpᴴ = 1) {θ : k → ℝ}
    (hSVD : Q₁ᴴ * A = U₀ * fromCols (diagonal (RCLike.ofReal ∘ θ)) 0 * (fromCols V₀ V₀_perp)ᴴ)
    (i : k) {δi : ℝ} {δij δ'ij : k → ℝ} (hθi : 0 ≤ θ i)
    (hgap₀ : δi + ‖A.toEuclideanLin (WithLp.toLp 2 (V₀.col i)) -
        (θ i : 𝕜) • WithLp.toLp 2 ((Q₁ * U₀).col i)‖ / Real.sqrt 2 ≤ |θ i|)
    (hgap₂ : ∀ l : Fin (min (Fintype.card m₁) (Fintype.card m₂)),
      δi + ‖A.toEuclideanLin (WithLp.toLp 2 (V₀.col i)) -
          (θ i : 𝕜) • WithLp.toLp 2 ((Q₁ * U₀).col i)‖ / Real.sqrt 2 ≤
        |θ i - (toEuclideanLin (Q₁_perpᴴ * A * V₀_perp)).singularValues l|)
    (hgap_diff : ∀ j : k, j ≠ i → 0 < δij j ∧ δij j +
        ‖A.toEuclideanLin (WithLp.toLp 2 (V₀.col i)) -
          (θ i : 𝕜) • WithLp.toLp 2 ((Q₁ * U₀).col i)‖ / Real.sqrt 2 ≤ |θ i - θ j|)
    (hgap_sum : ∀ j : k, 0 < δ'ij j ∧ δ'ij j +
        ‖A.toEuclideanLin (WithLp.toLp 2 (V₀.col i)) -
          (θ i : 𝕜) • WithLp.toLp 2 ((Q₁ * U₀).col i)‖ / Real.sqrt 2 ≤ |θ i + θ j|)
    (hdenom : 0 < δi -
      (∑ j ∈ Finset.univ.erase i,
        ‖A.toEuclideanLin (WithLp.toLp 2 (V₀.col j)) -
          (θ j : 𝕜) • WithLp.toLp 2 ((Q₁ * U₀).col j)‖ ^ 2 / (2 * δij j)) -
      ∑ j : k,
        ‖A.toEuclideanLin (WithLp.toLp 2 (V₀.col j)) -
          (θ j : 𝕜) • WithLp.toLp 2 ((Q₁ * U₀).col j)‖ ^ 2 / (2 * δ'ij j)) :
    let res : k → ℝ := fun j ↦
      ‖A.toEuclideanLin (WithLp.toLp 2 (V₀.col j)) - (θ j : 𝕜) • WithLp.toLp 2 ((Q₁ * U₀).col j)‖
    let di := (δi - (∑ j ∈ Finset.univ.erase i, res j ^ 2 / (2 * δij j)) -
      ∑ j : k, res j ^ 2 / (2 * δ'ij j))⁻¹
    Aᴴ.toEuclideanLin (WithLp.toLp 2 ((Q₁ * U₀).col i)) =
        (θ i : 𝕜) • WithLp.toLp 2 (V₀.col i) ∧
      ∃ r : Fin (min (Fintype.card n₁) (Fintype.card n₂)),
        |(toEuclideanLin A).singularValues r - θ i| ≤ di * (res i ^ 2 / 2) ∧
          |(toEuclideanLin A).singularValues r - θ i| ≤ res i / Real.sqrt 2 := by
  intro res di
  refine ⟨hmt_left_residual_eq_zero A hU₀ hV₀ hV₀_perp horthV hSVD hsumV i, ?_⟩
  let F := Q₁_perpᴴ * A * V₀; let A₂ := Q₁_perpᴴ * A * V₀_perp
  have hF : ∀ j : k, ‖WithLp.toLp 2 (F.col j)‖ = res j :=
    norm_hmt_right_residual_col A hU₀ hV₀ hV₀_perp horthV hSVD hQ₁ horthQ hsumQ
  have h0col : ∀ j : k,
      ‖(WithLp.toLp 2 ((0 : Matrix m₂ k 𝕜).col j) : EuclideanSpace 𝕜 m₂)‖ ^ 2 = 0 :=
    fun j ↦ by rw [norm_zero_col, zero_pow two_ne_zero]
  have hrms : svdResidualRMS (0 : Matrix m₂ k 𝕜) F i = res i / Real.sqrt 2 := by
    rw [svdResidualRMS_zero_left, hF i]
  obtain ⟨r₀, hr₁, hr₂⟩ := exists_singularValues_abs_sub_le_of_svd_weyl_gap
    θ (0 : Matrix m₂ k 𝕜) F A₂ i hθi
    (by rwa [hrms]) (fun l ↦ by rw [hrms]; exact hgap₂ l)
    (fun j hji ↦ by rw [hrms]; exact hgap_diff j hji)
    (fun j ↦ by rw [hrms]; exact hgap_sum j) (by simp_rw [h0col, zero_add, hF]; exact hdenom)
  have hsv : (toEuclideanLin (fromBlocks (diagonal (RCLike.ofReal ∘ θ))
      (0 : Matrix m₂ k 𝕜)ᴴ F A₂)).singularValues = (toEuclideanLin A).singularValues := by
    rw [conjTranspose_zero]
    exact singularValues_hmt_fromBlocks A hU₀ hV₀ hV₀_perp horthV hSVD hsumQ hsumV
  have hL := petrovGalerkin_left_orthonormal_partition hQ₁ hQ₁_perp horthQ hsumQ hU₀
  have hmin_eq : min (Fintype.card (k ⊕ m₁)) (Fintype.card (k ⊕ m₂)) =
      min (Fintype.card n₁) (Fintype.card n₂) := by
    rw [card_eq_of_unitary_pair hL.1 hL.2,
      card_sum_eq_of_orthonormal_partition hV₀ hV₀_perp horthV hsumV]
  refine ⟨Fin.cast hmin_eq r₀, ?_, ?_⟩
  · simp_rw [h0col, zero_add, hF] at hr₁; simpa only [Fin.val_cast, ← hsv] using hr₁
  · rw [hrms] at hr₂; simpa only [Fin.val_cast, ← hsv] using hr₂

end SubspaceSVDBounds

/-! ### 4. Negative-`θ` Counterexamples (`θ i < 0`) and Active Rectangular Witness -/
section CounterexamplesAndWitnesses

/-- **Negative-`θ` counterexample 1 (`θ 0 < 0` breaks the literal singular value bound)**: on
`(Fin 1 ⊕ Fin 2) × (Fin 1 ⊕ Fin 1)` over any `[RCLike 𝕜]`, setting `θ 0 = -2`, `E = 0`, `F = 0`,
and `A₂ = jwRectangularWitness 𝕜` (`σ_0(A₂) = 5`) satisfies every literal hypothesis of the source
singular value theorem (`m ≠ n`, `δ₀ = 2 > 0`, `δ'_{0,0} = 4 > 0`, `d₀ = 1 / 2 > 0`), yet no
singular value of `A` satisfies `|(toEuclideanLin A).singularValues r - θ 0| ≤ d₀ * ((‖E_0‖ ^ 2 +
‖F_0‖ ^ 2) / 2)`. -/
theorem svd_neg_theta_literal_counterexample (𝕜 : Type*) [RCLike 𝕜] :
    let θ : Fin 1 → ℝ := fun _ ↦ -2
    let E : Matrix (Fin 1) (Fin 1) 𝕜 := 0; let F : Matrix (Fin 2) (Fin 1) 𝕜 := 0
    let A₂ : Matrix (Fin 2) (Fin 1) 𝕜 := jwRectangularWitness 𝕜
    let A := fromBlocks (diagonal (RCLike.ofReal ∘ θ)) Eᴴ F A₂
    let hne : (Finset.univ : Finset (Fin (min (Fintype.card (Fin 2)) (Fintype.card (Fin 1))))
      ).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, by simp⟩⟩
    let δ₀ := min |θ 0| (Finset.univ.inf' hne fun l ↦ |θ 0 - (toEuclideanLin A₂).singularValues l|)
      - svdResidualRMS E F 0
    let δ'00 := |θ 0 + θ 0| - svdResidualRMS E F 0
    let d₀ := (δ₀ - (∑ j ∈ Finset.univ.erase (0 : Fin 1),
        (‖WithLp.toLp 2 (E.col j)‖ ^ 2 + ‖WithLp.toLp 2 (F.col j)‖ ^ 2) /
          (2 * (|θ 0 - θ j| - svdResidualRMS E F 0))) -
      ∑ j : Fin 1, (‖WithLp.toLp 2 (E.col j)‖ ^ 2 + ‖WithLp.toLp 2 (F.col j)‖ ^ 2) /
        (2 * (|θ 0 + θ j| - svdResidualRMS E F 0)))⁻¹
    Fintype.card (Fin 1 ⊕ Fin 2) ≠ Fintype.card (Fin 1 ⊕ Fin 1) ∧ 0 < δ₀ ∧
      (∀ j : Fin 1, j ≠ 0 → 0 < |θ 0 - θ j| - svdResidualRMS E F 0) ∧ 0 < δ'00 ∧ 0 < d₀ ∧
      ¬ ∃ r : ℕ, |(toEuclideanLin A).singularValues r - θ 0| ≤
        d₀ * ((‖WithLp.toLp 2 (E.col 0)‖ ^ 2 + ‖WithLp.toLp 2 (F.col 0)‖ ^ 2) / 2) := by
  intro θ E F A₂ A hne δ₀ δ'00 d₀
  have hE0 : ‖WithLp.toLp 2 (E.col 0)‖ = 0 := norm_zero_col 0
  have hF0 : ‖WithLp.toLp 2 (F.col 0)‖ = 0 := norm_zero_col 0
  have hrms : svdResidualRMS E F 0 = 0 := by simp [svdResidualRMS_def, hE0, hF0]
  have hδ₀ : δ₀ = 2 := by
    dsimp only [δ₀]; rw [inf'_fin_two_one_eq, hrms]
    simp only [A₂, singularValues_jwRectangularWitness_zero, θ]; norm_num
  have hd₀ : d₀ = 1 / 2 := by
    dsimp only [d₀]
    rw [hδ₀, show (Finset.univ : Finset (Fin 1)).erase 0 = ∅ by ext j; fin_cases j; simp,
      Finset.sum_empty, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hE0, hF0]
    norm_num
  refine ⟨by decide, by rw [hδ₀]; positivity, fun j hj ↦ absurd (Subsingleton.elim j 0) hj,
    by dsimp only [δ'00, θ]; rw [hrms]; norm_num, by rw [hd₀]; positivity, ?_⟩
  rintro ⟨r, hr⟩; rw [hd₀, hE0, hF0] at hr
  have hσ : 0 ≤ (toEuclideanLin A).singularValues r := (toEuclideanLin A).singularValues_nonneg r
  have habs : 2 ≤ |(toEuclideanLin A).singularValues r - θ 0| := by
    dsimp only [θ]; rw [abs_of_nonneg (by linarith)]; linarith
  linarith

/-- **Negative-`θ` counterexample 2 (`θ 0 < 0` resonance with `-σ_0(A₂)` breaks even the modulus
conclusion)**: on `(Fin 1 ⊕ Fin 2) × (Fin 1 ⊕ Fin 1)` over `ℝ`, setting `θ 0 = -2`, `E = 0`,
`F = ![![1 / 5], ![0]]`, and `A₂ = ![![2], ![0]]` (`σ_0(A₂) = 2`) satisfies every literal
hypothesis (`|θ 0 - σ_0(A₂)| = 4`, `δ₀ > 0`, `δ'_{0,0} > 0`, `d₀ > 0`), yet resonance with
`-σ_0(A₂) = -2` in `blockDilation A₂` causes even `|σ_r(A) - |θ 0|| ≤ d₀ * ((‖E_0‖ ^ 2 + ‖F_0‖ ^ 2)
/ 2)` to fail for all `r : ℕ`. -/
theorem svd_neg_theta_modulus_resonance_counterexample :
    let θ : Fin 1 → ℝ := fun _ ↦ -2; let E : Matrix (Fin 1) (Fin 1) ℝ := 0
    let F : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![(1 / 5 : ℝ)], ![0]]
    let A₂ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![(2 : ℝ)], ![0]]
    let A := fromBlocks (diagonal (RCLike.ofReal ∘ θ)) Eᴴ F A₂
    let hne : (Finset.univ : Finset (Fin (min (Fintype.card (Fin 2)) (Fintype.card (Fin 1))))
      ).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, by simp⟩⟩
    let δ₀ := min |θ 0| (Finset.univ.inf' hne fun l ↦ |θ 0 - (toEuclideanLin A₂).singularValues l|)
      - svdResidualRMS E F 0
    let δ'00 := |θ 0 + θ 0| - svdResidualRMS E F 0
    let denom := δ₀ - (∑ j ∈ Finset.univ.erase (0 : Fin 1),
        (‖WithLp.toLp 2 (E.col j)‖ ^ 2 + ‖WithLp.toLp 2 (F.col j)‖ ^ 2) /
          (2 * (|θ 0 - θ j| - svdResidualRMS E F 0))) -
      ∑ j : Fin 1, (‖WithLp.toLp 2 (E.col j)‖ ^ 2 + ‖WithLp.toLp 2 (F.col j)‖ ^ 2) /
        (2 * (|θ 0 + θ j| - svdResidualRMS E F 0))
    let d₀ := denom⁻¹
    Fintype.card (Fin 1 ⊕ Fin 2) ≠ Fintype.card (Fin 1 ⊕ Fin 1) ∧ 0 < δ₀ ∧
      (∀ j : Fin 1, j ≠ 0 → 0 < |θ 0 - θ j| - svdResidualRMS E F 0) ∧ 0 < δ'00 ∧
      0 < denom ∧ 0 < d₀ ∧
      ¬ ∃ r : ℕ, |(toEuclideanLin A).singularValues r - (|θ 0|)| ≤
        d₀ * ((‖WithLp.toLp 2 (E.col 0)‖ ^ 2 + ‖WithLp.toLp 2 (F.col 0)‖ ^ 2) / 2) := by
  intro θ E F A₂ A hne δ₀ δ'00 denom d₀
  have hE0 : ‖WithLp.toLp 2 (E.col 0)‖ = 0 := norm_zero_col 0
  have hF0 : ‖WithLp.toLp 2 (F.col 0)‖ = 1 / 5 := (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    (by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [F])
  have hnum : (‖WithLp.toLp 2 (E.col 0)‖ ^ 2 + ‖WithLp.toLp 2 (F.col 0)‖ ^ 2) / 2 = 1 / 50 := by
    rw [hE0, hF0]; norm_num
  have hrms_lt : svdResidualRMS E F 0 < 1 / 5 := by
    rw [svdResidualRMS_def, hnum, show (1 / 5 : ℝ) = Real.sqrt ((1 / 5 : ℝ) ^ 2) by
      rw [Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  have hsvA₂ : (toEuclideanLin A₂).singularValues 0 = 2 := by
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := by simp
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    have hnorm : ‖toEuclideanLin A₂ e₀‖ = 2 := (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp <| by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      have h0 : (toEuclideanLin A₂ e₀).ofLp 0 = 2 := by simp [A₂, e₀, toLpLin_apply]
      have h1 : (toEuclideanLin A₂ e₀).ofLp 1 = 0 := by simp [A₂, e₀, toLpLin_apply]
      rw [h0, h1]; norm_num
    rw [(toEuclideanLin A₂).singularValues_eq_single_of_finrank_eq_one hfin he₀, hnorm,
      Finsupp.single_eq_same]
  have hδ₀_gt : 9 / 5 < δ₀ := by
    dsimp only [δ₀]; rw [inf'_fin_two_one_eq]
    have hmin_val : min |θ 0| |θ 0 - (toEuclideanLin A₂).singularValues 0| = 2 := by
      rw [hsvA₂]; norm_num [θ]
    change 9 / 5 < min |θ 0| |θ 0 - (toEuclideanLin A₂).singularValues 0| - svdResidualRMS E F 0
    rw [hmin_val]; linarith
  have hδ'00_gt : 19 / 5 < δ'00 := by
    have hθ00 : |θ 0 + θ 0| = 4 := by norm_num [θ]
    dsimp only [δ'00]; rw [hθ00]; linarith
  have hdenom_gt : 8 / 5 < denom := by
    dsimp only [denom]
    rw [show (Finset.univ : Finset (Fin 1)).erase 0 = ∅ by ext j; fin_cases j; simp,
      Finset.sum_empty, sub_zero, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    have hpen : (‖WithLp.toLp 2 (E.col 0)‖ ^ 2 + ‖WithLp.toLp 2 (F.col 0)‖ ^ 2) /
        (2 * (|θ 0 + θ 0| - svdResidualRMS E F 0)) < 1 / 5 := by
      rw [← div_div, hnum]
      exact (div_lt_div_of_pos_left (by positivity) (by positivity) hδ'00_gt).trans (by norm_num)
    linarith
  have hd₀_lt : d₀ * ((‖WithLp.toLp 2 (E.col 0)‖ ^ 2 + ‖WithLp.toLp 2 (F.col 0)‖ ^ 2) / 2) <
      1 / 80 := by
    rw [hnum]
    have hd : d₀ < 5 / 8 := by
      dsimp only [d₀]; rw [inv_lt_comm₀ (by linarith) (by positivity)]
      exact (by norm_num : (8 / 5 : ℝ) = (5 / 8)⁻¹) ▸ hdenom_gt
    linarith
  refine ⟨by decide, by linarith, fun j hj ↦ absurd (Subsingleton.elim j 0) hj,
    by linarith, by linarith, inv_pos.mpr (by linarith), ?_⟩
  rintro ⟨r, hr⟩
  have hr_lt : |(toEuclideanLin A).singularValues r - 2| < 1 / 80 := by
    simpa only [θ, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2)] using hr.trans_lt hd₀_lt
  have hfin₂ : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) = 2 := by simp
  by_cases hr2 : 2 ≤ r
  · have h0 := (toEuclideanLin A).singularValues_of_finrank_le (hfin₂ ▸ hr2)
    rw [h0] at hr_lt; norm_num at hr_lt
  · let idx : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))) :=
      ⟨r, hfin₂ ▸ Nat.lt_of_not_ge hr2⟩
    let v := (toEuclideanLin A).rightSingularBasis idx
    have hv_norm : ‖v‖ = 1 := (toEuclideanLin A).rightSingularBasis.norm_eq_one idx
    have heig := (toEuclideanLin A).adjoint_comp_self_rightSingularBasis idx
    have hgram : (toEuclideanLin A).adjoint ((toEuclideanLin A) v) = (Aᴴ * A).toEuclideanLin v := by
      rw [← toEuclideanLin_conjTranspose_eq_adjoint]
      ext s; exact congrFun (Matrix.mulVec_mulVec v.ofLp Aᴴ A) s
    rw [LinearMap.comp_apply, hgram, RCLike.ofReal_real_eq_id, id_eq] at heig
    set x : ℝ := v.ofLp (Sum.inl 0); set y : ℝ := v.ofLp (Sum.inr 0)
    have hxy_sq : x ^ 2 + y ^ 2 = 1 := by
      have hsq : ‖v‖ ^ 2 = 1 := by rw [hv_norm, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, Finset.sum_singleton] at hsq
      simpa only [Real.norm_eq_abs, sq_abs] using hsq
    set σ := (toEuclideanLin A).singularValues r
    have heig_v : (Aᴴ * A).toEuclideanLin v = σ ^ 2 • v := heig
    have hrow₁ : (101 / 25 : ℝ) * x + (2 / 5 : ℝ) * y = σ ^ 2 * x := by
      have h1 : ((Aᴴ * A).toEuclideanLin v).ofLp (Sum.inl 0) = σ ^ 2 * x := by
        simpa only [PiLp.smul_apply, smul_eq_mul, x] using
          congrArg (fun w : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ w.ofLp (Sum.inl 0)) heig_v
      simp only [toLpLin_apply, mulVec, dotProduct, Fintype.sum_sum_type, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, Matrix.mul_apply, conjTranspose_apply,
        Fin.sum_univ_two, A, θ, E, F, A₂] at h1
      norm_num at h1; exact h1
    have hrow₂ : (2 / 5 : ℝ) * x + 4 * y = σ ^ 2 * y := by
      have h2 : ((Aᴴ * A).toEuclideanLin v).ofLp (Sum.inr 0) = σ ^ 2 * y := by
        simpa only [PiLp.smul_apply, smul_eq_mul, y] using
          congrArg (fun w : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ w.ofLp (Sum.inr 0)) heig_v
      simp only [toLpLin_apply, mulVec, dotProduct, Fintype.sum_sum_type, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, Matrix.mul_apply, conjTranspose_apply,
        Fin.sum_univ_two, A, θ, E, F, A₂] at h2
      norm_num at h2; exact h2
    have hdiff_sq : ((1 / 25 : ℝ) * x + (2 / 5 : ℝ) * y) ^ 2 + ((2 / 5 : ℝ) * x) ^ 2 =
        (σ ^ 2 - 4) ^ 2 * (x ^ 2 + y ^ 2) := by
      have hb₁ : (1 / 25 : ℝ) * x + (2 / 5 : ℝ) * y = (σ ^ 2 - 4) * x := by linarith
      have hb₂ : (2 / 5 : ℝ) * x = (σ ^ 2 - 4) * y := by linarith
      rw [hb₁, hb₂]; ring
    have hsos : (9 / 100 : ℝ) * (x ^ 2 + y ^ 2) ≤
        ((1 / 25 : ℝ) * x + (2 / 5 : ℝ) * y) ^ 2 + ((2 / 5 : ℝ) * x) ^ 2 := by
      have hnn : 0 ≤ (7 / 100 : ℝ) * (y + 8 / 35 * x) ^ 2 + 1189 / 17500 * x ^ 2 := by positivity
      linarith
    rw [hdiff_sq, hxy_sq, mul_one, mul_one] at hsos
    have hσ_nonneg : 0 ≤ σ := (toEuclideanLin A).singularValues_nonneg r
    have hup : σ < 2 + 1 / 80 := by linarith [(abs_lt.mp hr_lt).2]
    have hsq_lt : (σ ^ 2 - 4) ^ 2 < 9 / 100 := by
      have habs : |σ ^ 2 - 4| < 3 / 10 := by
        rw [show σ ^ 2 - 4 = (σ - 2) * (σ + 2) by ring, abs_mul,
          abs_of_nonneg (by linarith : 0 ≤ σ + 2)]
        calc |σ - 2| * (σ + 2) < (1 / 80) * (2 + 1 / 80 + 2) :=
              mul_lt_mul'' hr_lt (by linarith) (abs_nonneg _) (by positivity)
          _ < 3 / 10 := by norm_num
      have hsq' := pow_lt_pow_left₀ habs (abs_nonneg _) two_ne_zero
      rwa [sq_abs, show (3 / 10 : ℝ) ^ 2 = 9 / 100 by norm_num] at hsq'
    linarith

/-- **Positive active rectangular witness (`(Fin 1 ⊕ Fin 2) × (Fin 1 ⊕ Fin 1)`)**: over any
`[RCLike 𝕜]`, exhibits a concrete `3 × 2` block matrix with `0 < θ 0 = 2`, `F ≠ 0`, and
`A₂ = jwRectangularWitness 𝕜` satisfying all hypotheses of
`exists_singularValues_abs_sub_le_of_svd_inf'`, where the quadratic perturbation bound is strictly
sharper than `svdResidualRMS E F 0`. -/
theorem exists_svd_pos_residual_strictly_sharper_fin_three_two (𝕜 : Type*) [RCLike 𝕜] :
    ∃ (θ : Fin 1 → ℝ) (E : Matrix (Fin 1) (Fin 1) 𝕜) (F : Matrix (Fin 2) (Fin 1) 𝕜)
      (A₂ : Matrix (Fin 2) (Fin 1) 𝕜),
      let A := fromBlocks (diagonal (RCLike.ofReal ∘ θ)) Eᴴ F A₂
      let hmin : 0 < min (Fintype.card (Fin 2)) (Fintype.card (Fin 1)) := by simp
      let δ₀ := min |θ 0|
        (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hmin))
          fun l ↦ |θ 0 - (toEuclideanLin A₂).singularValues l|) - svdResidualRMS E F 0
      let d₀ := (δ₀ - (∑ j ∈ Finset.univ.erase (0 : Fin 1),
          (‖WithLp.toLp 2 (E.col j)‖ ^ 2 + ‖WithLp.toLp 2 (F.col j)‖ ^ 2) /
            (2 * (|θ 0 - θ j| - svdResidualRMS E F 0))) -
        ∑ j : Fin 1, (‖WithLp.toLp 2 (E.col j)‖ ^ 2 + ‖WithLp.toLp 2 (F.col j)‖ ^ 2) /
          (2 * (|θ 0 + θ j| - svdResidualRMS E F 0)))⁻¹
      Fintype.card (Fin 1 ⊕ Fin 2) ≠ Fintype.card (Fin 1 ⊕ Fin 1) ∧ 0 < θ 0 ∧ F ≠ 0 ∧
        d₀ * ((‖WithLp.toLp 2 (E.col 0)‖ ^ 2 + ‖WithLp.toLp 2 (F.col 0)‖ ^ 2) / 2) <
          svdResidualRMS E F 0 ∧
        ∃ r : Fin (min (Fintype.card (Fin 1 ⊕ Fin 2)) (Fintype.card (Fin 1 ⊕ Fin 1))),
          |(toEuclideanLin A).singularValues r - θ 0| ≤
            d₀ * ((‖WithLp.toLp 2 (E.col 0)‖ ^ 2 + ‖WithLp.toLp 2 (F.col 0)‖ ^ 2) / 2) := by
  let θ : Fin 1 → ℝ := fun _ ↦ 2; let E : Matrix (Fin 1) (Fin 1) 𝕜 := 0
  let F : Matrix (Fin 2) (Fin 1) 𝕜 := Matrix.of ![![(1 : 𝕜)], ![0]]
  let A₂ : Matrix (Fin 2) (Fin 1) 𝕜 := jwRectangularWitness 𝕜
  have hmin : 0 < min (Fintype.card (Fin 2)) (Fintype.card (Fin 1)) := by simp
  have hE0 : ‖WithLp.toLp 2 (E.col 0)‖ = 0 := norm_zero_col 0
  have hF0 : ‖WithLp.toLp 2 (F.col 0)‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    (by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [F])
  have hnum : (‖WithLp.toLp 2 (E.col 0)‖ ^ 2 + ‖WithLp.toLp 2 (F.col 0)‖ ^ 2) / 2 = 1 / 2 := by
    rw [hE0, hF0]; norm_num
  have hrms_lo : 7 / 10 < svdResidualRMS E F 0 := by
    rw [svdResidualRMS_def, hnum, show (7 / 10 : ℝ) = Real.sqrt ((7 / 10 : ℝ) ^ 2) by
      rw [Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  have hrms_hi : svdResidualRMS E F 0 < 4 / 5 := by
    rw [svdResidualRMS_def, hnum, show (4 / 5 : ℝ) = Real.sqrt ((4 / 5 : ℝ) ^ 2) by
      rw [Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  have hinf : (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hmin))
      fun l : Fin (min (Fintype.card (Fin 2)) (Fintype.card (Fin 1))) ↦
        |θ 0 - (toEuclideanLin A₂).singularValues l|) = 3 := by
    rw [inf'_fin_two_one_eq]; simp only [A₂, singularValues_jwRectangularWitness_zero, θ]; norm_num
  have hδ'00_gt : 16 / 5 < |θ 0 + θ 0| - svdResidualRMS E F 0 := by
    have hθ00 : |θ 0 + θ 0| = 4 := by norm_num [θ]
    rw [hθ00]; linarith
  set denom := (min |θ 0|
      (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hmin))
        fun l : Fin (min (Fintype.card (Fin 2)) (Fintype.card (Fin 1))) ↦
          |θ 0 - (toEuclideanLin A₂).singularValues l|) - svdResidualRMS E F 0) -
    (∑ j ∈ Finset.univ.erase (0 : Fin 1),
      (‖WithLp.toLp 2 (E.col j)‖ ^ 2 + ‖WithLp.toLp 2 (F.col j)‖ ^ 2) /
        (2 * (|θ 0 - θ j| - svdResidualRMS E F 0))) -
    ∑ j : Fin 1, (‖WithLp.toLp 2 (E.col j)‖ ^ 2 + ‖WithLp.toLp 2 (F.col j)‖ ^ 2) /
      (2 * (|θ 0 + θ j| - svdResidualRMS E F 0))
  have hdenom_gt : 1 < denom := by
    dsimp only [denom]
    rw [hinf, show (Finset.univ : Finset (Fin 1)).erase 0 = ∅ by ext j; fin_cases j; simp,
      Finset.sum_empty, sub_zero, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    have hpen : (‖WithLp.toLp 2 (E.col 0)‖ ^ 2 + ‖WithLp.toLp 2 (F.col 0)‖ ^ 2) /
        (2 * (|θ 0 + θ 0| - svdResidualRMS E F 0)) < 1 / 5 := by
      rw [← div_div, hnum]
      exact (div_lt_div_of_pos_left (by positivity) (by positivity) hδ'00_gt).trans (by norm_num)
    have hmin_val : min |θ 0| (3 : ℝ) = 2 := by norm_num [θ]
    rw [hmin_val]; linarith
  obtain ⟨r, hr₁, -⟩ := exists_singularValues_abs_sub_le_of_svd_inf' θ E F A₂ 0 hmin
    (by norm_num [θ]) (fun j hj ↦ absurd (Subsingleton.elim j 0) hj)
    (fun j ↦ by fin_cases j; exact lt_trans (by positivity) hδ'00_gt) (zero_lt_one.trans hdenom_gt)
  have hF_ne : F ≠ 0 := fun h ↦ one_ne_zero (α := 𝕜) (by simpa [F] using congrFun (congrFun h 0) 0)
  refine ⟨θ, E, F, A₂, by decide, by norm_num [θ], hF_ne, ?_, r, hr₁⟩
  have hd_lt : denom⁻¹ < 1 := inv_lt_one_of_one_lt₀ hdenom_gt
  change denom⁻¹ * _ < _; rw [hnum]; linarith

end CounterexamplesAndWitnesses

end Papers.arxiv_2506_01207

end
