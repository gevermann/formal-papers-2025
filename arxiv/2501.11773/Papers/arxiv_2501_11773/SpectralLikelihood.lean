module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katharine Fisher, Youssef Marzouk, "Can
   Bayesian Neural Networks Make Confident Predictions?", arXiv:2501.11773 (v1),
   https://arxiv.org/abs/2501.11773. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_11773.Defs
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Spectral Decomposition of Log Marginal Likelihood and Simplex Profile Optimization

This module formalizes the spectral decomposition of the Gaussian marginal likelihood and the
1D / simplex eigenvalue minimization arguments of Section 4 (`\label{constructed}`, Eq. (9)) and
Appendix D (`\label{D}`, Eqs. (19)–(20)) of Fisher and Marzouk (`arXiv:2501.11773v1`), *Can
Bayesian Neural Networks Make Confident Predictions?*:

* **Spectral decomposition of the log marginal likelihood (Appendix D, Eq. (20))**:
  `logMarginalLikelihood_eq_spectral` expresses `logMarginalLikelihood p γ X_L Y` in terms of the
  eigenvalues `λ_k ≥ 0` and orthonormal eigenbasis `{q_k}` of the sample-scaled feature Gram
  matrix `S = p⁻¹ X_Lᵀ X_L`, correcting the missing square `(q_kᵀ Y)²` in Eq. (20).
* **Noise-floor upper bound and relaxation bound (Section 4 Eq. (9), Appendix D)**:
  `scaledLogMarginalLikelihood_le_noiseFloor`, `shifted_scaledLogMarginalLikelihood_le_neg_log`,
  and `scaledLogMarginalLikelihood_forwardBatch_le_sSup`.
* **Scalar spectral minimization and piecewise concave profile (Appendix D)**:
  `scalarSpecObj`, `profileG`, `log_add_one_le_sum_profileG`, and `sum_profileG_eq_iff_of_one_lt`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Matrix RealInnerProductSpace

namespace Papers.arxiv_2501_11773

/-! ### Spectral Decomposition and Noise-Floor Bound -/

/-- Sample-scaled empirical feature Gram matrix `S = p⁻¹ X_Lᵀ X_L ∈ ℝ^{n × n}`. -/
def scaledFeatureGram {n : ℕ} (p : ℕ) (X_L : Matrix (Fin p) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (p : ℝ)⁻¹ • (X_Lᵀ * X_L)

theorem scaledFeatureGram_def {n : ℕ} (p : ℕ) (X_L : Matrix (Fin p) (Fin n) ℝ) :
    scaledFeatureGram p X_L = (p : ℝ)⁻¹ • (X_Lᵀ * X_L) := (rfl)

theorem scaledFeatureGram_posSemidef {n : ℕ} (p : ℕ) (X_L : Matrix (Fin p) (Fin n) ℝ) :
    (scaledFeatureGram p X_L).PosSemidef := by
  rw [scaledFeatureGram_def]
  exact (Matrix.posSemidef_conjTranspose_mul_self X_L).smul (inv_nonneg.mpr (Nat.cast_nonneg p))

theorem gramKernelN_eq_scaledFeatureGram_add {n : ℕ} (p : ℕ) (γ : ℝ)
    (X_L : Matrix (Fin p) (Fin n) ℝ) :
    gramKernelN p γ X_L = scaledFeatureGram p X_L + γ ^ 2 • 1 := by
  rw [gramKernelN_def, scaledFeatureGram_def]

private lemma unitary_mul_transpose_self {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℝ) :
    (U : Matrix (Fin n) (Fin n) ℝ) * (U : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1 :=
  Unitary.coe_mul_star_self U

private lemma unitary_transpose_mul_self {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℝ) :
    (U : Matrix (Fin n) (Fin n) ℝ)ᵀ * (U : Matrix (Fin n) (Fin n) ℝ) = 1 :=
  Unitary.coe_star_mul_self U

private lemma isHermitian_spectral_real {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.IsHermitian) :
    S = (hS.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
      Matrix.diagonal hS.eigenvalues *
      (hS.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
  simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hS.spectral_theorem

private lemma gramKernelN_eq_spectral_conj {n : ℕ} (p : ℕ) (γ : ℝ)
    (X_L : Matrix (Fin p) (Fin n) ℝ) :
    let hS := (scaledFeatureGram_posSemidef p X_L).isHermitian
    let U : Matrix (Fin n) (Fin n) ℝ := hS.eigenvectorUnitary
    gramKernelN p γ X_L =
      U * Matrix.diagonal (fun k => hS.eigenvalues k + γ ^ 2) * Uᵀ := by
  intro hS U
  have hspec : scaledFeatureGram p X_L =
      U * Matrix.diagonal hS.eigenvalues * Uᵀ :=
    isHermitian_spectral_real hS
  have hdiag : Matrix.diagonal (fun k => hS.eigenvalues k + γ ^ 2) =
      Matrix.diagonal hS.eigenvalues + γ ^ 2 • 1 := by
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    split_ifs <;> ring
  rw [gramKernelN_eq_scaledFeatureGram_add, hdiag, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, unitary_mul_transpose_self]
  conv_lhs => rw [hspec]

private lemma gramKernelN_det_eq_prod_eigenvalues {n : ℕ} (p : ℕ) (γ : ℝ)
    (X_L : Matrix (Fin p) (Fin n) ℝ) :
    let hS := (scaledFeatureGram_posSemidef p X_L).isHermitian
    (gramKernelN p γ X_L).det = ∏ k : Fin n, (hS.eigenvalues k + γ ^ 2) := by
  intro hS
  let U : Matrix (Fin n) (Fin n) ℝ := hS.eigenvectorUnitary
  have hK : gramKernelN p γ X_L =
      U * Matrix.diagonal (fun k => hS.eigenvalues k + γ ^ 2) * Uᵀ :=
    gramKernelN_eq_spectral_conj p γ X_L
  have hUU : U.det * Uᵀ.det = 1 := by
    rw [← Matrix.det_mul, unitary_mul_transpose_self, Matrix.det_one]
  rw [hK, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
  calc
    U.det * (∏ k : Fin n, (hS.eigenvalues k + γ ^ 2)) * Uᵀ.det
        = (U.det * Uᵀ.det) * ∏ k : Fin n, (hS.eigenvalues k + γ ^ 2) := by ring
    _ = ∏ k : Fin n, (hS.eigenvalues k + γ ^ 2) := by rw [hUU, one_mul]

private lemma gramKernelN_inv_eq_spectral_conj {n : ℕ} (p : ℕ) {γ : ℝ} (hγ : γ ≠ 0)
    (X_L : Matrix (Fin p) (Fin n) ℝ) :
    let hS := (scaledFeatureGram_posSemidef p X_L).isHermitian
    let U : Matrix (Fin n) (Fin n) ℝ := hS.eigenvectorUnitary
    (gramKernelN p γ X_L)⁻¹ =
      U * Matrix.diagonal (fun k => (hS.eigenvalues k + γ ^ 2)⁻¹) * Uᵀ := by
  intro hS U
  have hpos := scaledFeatureGram_posSemidef p X_L
  let K := gramKernelN p γ X_L
  let D := Matrix.diagonal (fun k => hS.eigenvalues k + γ ^ 2)
  let Dinv := Matrix.diagonal (fun k => (hS.eigenvalues k + γ ^ 2)⁻¹)
  have hK : K = U * D * Uᵀ := gramKernelN_eq_spectral_conj p γ X_L
  have hDD : D * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with hij
    · subst hij
      have hd : 0 < hS.eigenvalues i + γ ^ 2 := by
        have h0 : 0 ≤ hS.eigenvalues i := hpos.eigenvalues_nonneg i
        have hg : 0 < γ ^ 2 := sq_pos_of_ne_zero hγ
        linarith
      exact mul_inv_cancel₀ hd.ne'
    · rfl
  refine Matrix.inv_eq_right_inv ?_
  calc
    K * (U * Dinv * Uᵀ) = (U * D * Uᵀ) * (U * Dinv * Uᵀ) := by rw [hK]
    _ = U * D * (Uᵀ * U) * Dinv * Uᵀ := by simp [Matrix.mul_assoc]
    _ = U * (D * Dinv) * Uᵀ := by
      rw [unitary_transpose_mul_self]
      simp [Matrix.mul_assoc]
    _ = U * Uᵀ := by rw [hDD, Matrix.mul_one]
    _ = 1 := unitary_mul_transpose_self _

private lemma eigenvectorUnitary_transpose_mulVec_apply {n : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsHermitian) (Y : Fin n → ℝ) (k : Fin n) :
    ((hS.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ *ᵥ Y) k =
      ⇑(hS.eigenvectorBasis k) ⬝ᵥ Y := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Matrix.IsHermitian.eigenvectorUnitary_apply]

/-- Parseval identity for the orthonormal eigenbasis of a real symmetric matrix. -/
theorem parseval_eigenvectorBasis {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.IsHermitian) (Y : Fin n → ℝ) :
    ∑ k : Fin n, (⇑(hS.eigenvectorBasis k) ⬝ᵥ Y) ^ 2 = Y ⬝ᵥ Y := by
  let U : Matrix (Fin n) (Fin n) ℝ := hS.eigenvectorUnitary
  have h1 : ∑ k : Fin n, (⇑(hS.eigenvectorBasis k) ⬝ᵥ Y) ^ 2 = (Uᵀ *ᵥ Y) ⬝ᵥ (Uᵀ *ᵥ Y) := by
    simp only [dotProduct, sq, eigenvectorUnitary_transpose_mulVec_apply, U]
  rw [h1, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec,
    unitary_mul_transpose_self, Matrix.one_mulVec]

private lemma quadForm_gramKernelN_inv_eq {n : ℕ} (p : ℕ) {γ : ℝ} (hγ : γ ≠ 0)
    (X_L : Matrix (Fin p) (Fin n) ℝ) (Y : Fin n → ℝ) :
    let hS := (scaledFeatureGram_posSemidef p X_L).isHermitian
    Y ⬝ᵥ ((gramKernelN p γ X_L)⁻¹ *ᵥ Y) =
      ∑ k : Fin n, (⇑(hS.eigenvectorBasis k) ⬝ᵥ Y) ^ 2 / (hS.eigenvalues k + γ ^ 2) := by
  intro hS
  let U : Matrix (Fin n) (Fin n) ℝ := hS.eigenvectorUnitary
  let Dinv := Matrix.diagonal (fun k => (hS.eigenvalues k + γ ^ 2)⁻¹)
  have hinv : (gramKernelN p γ X_L)⁻¹ = U * Dinv * Uᵀ :=
    gramKernelN_inv_eq_spectral_conj p hγ X_L
  rw [hinv, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose]
  simp only [dotProduct, Matrix.mulVec_diagonal, Dinv,
    eigenvectorUnitary_transpose_mulVec_apply, U]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private lemma inner_toEuclideanLin_eq_dotProduct {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (Y : Fin n → ℝ) :
    ⟪WithLp.toLp 2 Y, M.toEuclideanLin (WithLp.toLp 2 Y)⟫ = Y ⬝ᵥ (M *ᵥ Y) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, dotProduct_comm]

/-- Exact spectral decomposition of the log marginal likelihood in terms of the eigenvalues and
orthonormal eigenbasis of `S = p⁻¹ X_Lᵀ X_L`. -/
theorem logMarginalLikelihood_eq_spectral {n : ℕ} (p : ℕ) {γ : ℝ} (hγ : γ ≠ 0)
    (X_L : Matrix (Fin p) (Fin n) ℝ) (Y : Fin n → ℝ) :
    let hS := (scaledFeatureGram_posSemidef p X_L).isHermitian
    logMarginalLikelihood p γ X_L Y =
      -(1 / 2 : ℝ) * ∑ k : Fin n,
        (Real.log (2 * Real.pi) + Real.log (hS.eigenvalues k + γ ^ 2) +
          (⇑(hS.eigenvectorBasis k) ⬝ᵥ Y) ^ 2 / (hS.eigenvalues k + γ ^ 2)) := by
  intro hS
  have hpos := scaledFeatureGram_posSemidef p X_L
  let K := gramKernelN p γ X_L
  have hKpos : K.PosDef := gramKernelN_posDef p hγ X_L
  have hdet_pos : 0 < K.det := hKpos.det_pos
  have hπ_pos : 0 < (2 * Real.pi) ^ (-(n : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
  have hdet_rpow_pos : 0 < K.det ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos hdet_pos _
  have hexp_pos : 0 < Real.exp (-⟪WithLp.toLp 2 Y, K⁻¹.toEuclideanLin (WithLp.toLp 2 Y)⟫ / 2) :=
    Real.exp_pos _
  rw [logMarginalLikelihood_def, marginalLikelihood_def,
    TauCeti.Probability.multivariateGaussianPDFReal_def]
  simp only [Fintype.card_fin, sub_zero]
  rw [Real.log_mul (mul_pos hπ_pos hdet_rpow_pos).ne' hexp_pos.ne',
    Real.log_mul hπ_pos.ne' hdet_rpow_pos.ne',
    Real.log_rpow (by positivity), Real.log_rpow hdet_pos, Real.log_exp,
    inner_toEuclideanLin_eq_dotProduct]
  have hdet_eq : K.det = ∏ k : Fin n, (hS.eigenvalues k + γ ^ 2) :=
    gramKernelN_det_eq_prod_eigenvalues p γ X_L
  have hlog_det : Real.log K.det = ∑ k : Fin n, Real.log (hS.eigenvalues k + γ ^ 2) := by
    rw [hdet_eq, Real.log_prod]
    intro k _
    have h0 : 0 ≤ hS.eigenvalues k := hpos.eigenvalues_nonneg k
    have hg : 0 < γ ^ 2 := sq_pos_of_ne_zero hγ
    linarith
  have hquad : Y ⬝ᵥ (K⁻¹ *ᵥ Y) =
      ∑ k : Fin n, (⇑(hS.eigenvectorBasis k) ⬝ᵥ Y) ^ 2 / (hS.eigenvalues k + γ ^ 2) :=
    quadForm_gramKernelN_inv_eq p hγ X_L Y
  rw [hlog_det, hquad, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Universal noise-floor upper bound on the log marginal likelihood for `γ > 0`. -/
theorem logMarginalLikelihood_le_noiseFloor {n : ℕ} (p : ℕ) {γ : ℝ} (hγ : 0 < γ)
    (X_L : Matrix (Fin p) (Fin n) ℝ) (Y : Fin n → ℝ) :
    logMarginalLikelihood p γ X_L Y ≤
      (n : ℝ) * (-(1 / 2 : ℝ) * Real.log (2 * Real.pi) - Real.log γ) := by
  have hpos := scaledFeatureGram_posSemidef p X_L
  let hS := hpos.isHermitian
  rw [logMarginalLikelihood_eq_spectral p hγ.ne' X_L Y]
  have hsum : ∑ k : Fin n, (Real.log (2 * Real.pi) + Real.log (γ ^ 2)) ≤
      ∑ k : Fin n,
        (Real.log (2 * Real.pi) + Real.log (hS.eigenvalues k + γ ^ 2) +
          (⇑(hS.eigenvectorBasis k) ⬝ᵥ Y) ^ 2 / (hS.eigenvalues k + γ ^ 2)) := by
    refine Finset.sum_le_sum fun k _ => ?_
    have h0 : 0 ≤ hS.eigenvalues k := hpos.eigenvalues_nonneg k
    have hg : 0 < γ ^ 2 := sq_pos_of_ne_zero hγ.ne'
    have hlog : Real.log (γ ^ 2) ≤ Real.log (hS.eigenvalues k + γ ^ 2) :=
      Real.log_le_log hg (by linarith)
    have hq : 0 ≤ (⇑(hS.eigenvectorBasis k) ⬝ᵥ Y) ^ 2 / (hS.eigenvalues k + γ ^ 2) :=
      div_nonneg (sq_nonneg _) (by linarith)
    linarith
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hlog_sq : Real.log (γ ^ 2) = 2 * Real.log γ := by
    simp [Nat.cast_ofNat]
  rw [hlog_sq] at hsum
  nlinarith

/-- Universal noise-floor upper bound on the sample-scaled log marginal likelihood `n⁻¹ log ℒ(X_L)`
for `n > 0` and `γ > 0`. -/
theorem scaledLogMarginalLikelihood_le_noiseFloor {n : ℕ} (hn : 0 < n) (p : ℕ)
    {γ : ℝ} (hγ : 0 < γ) (X_L : Matrix (Fin p) (Fin n) ℝ) (Y : Fin n → ℝ) :
    scaledLogMarginalLikelihood p γ X_L Y ≤
      -(1 / 2 : ℝ) * Real.log (2 * Real.pi) - Real.log γ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [scaledLogMarginalLikelihood_def]
  calc
    (n : ℝ)⁻¹ * logMarginalLikelihood p γ X_L Y
        ≤ (n : ℝ)⁻¹ * ((n : ℝ) * (-(1 / 2 : ℝ) * Real.log (2 * Real.pi) - Real.log γ)) :=
      mul_le_mul_of_nonneg_left (logMarginalLikelihood_le_noiseFloor p hγ X_L Y)
        (inv_nonneg.mpr hn_pos.le)
    _ = -(1 / 2 : ℝ) * Real.log (2 * Real.pi) - Real.log γ := by
      rw [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]

/-- Shifted sample-scaled log marginal likelihood bound `n⁻¹ log ℒ(X_L) + (1/2) log(2π) ≤ -log γ`
for `n > 0` and `γ > 0`. -/
theorem shifted_scaledLogMarginalLikelihood_le_neg_log {n : ℕ} (hn : 0 < n) (p : ℕ)
    {γ : ℝ} (hγ : 0 < γ) (X_L : Matrix (Fin p) (Fin n) ℝ) (Y : Fin n → ℝ) :
    (n : ℝ)⁻¹ * logMarginalLikelihood p γ X_L Y + (1 / 2 : ℝ) * Real.log (2 * Real.pi) ≤
      -Real.log γ := by
  have h := scaledLogMarginalLikelihood_le_noiseFloor hn p hγ X_L Y
  rw [scaledLogMarginalLikelihood_def] at h
  linarith

/-- Relaxation upper bound comparing any interior parameter realization `Θ` to the supremum over
unconstrained feature matrices `X_L ∈ ℝ^{p × n}`. -/
theorem scaledLogMarginalLikelihood_forwardBatch_le_sSup {L n : ℕ} (hn : 0 < n)
    (arch : BNNArchitecture L) (params : InteriorParams arch) {γ : ℝ} (hγ : 0 < γ)
    (X₁ : Matrix (Fin (arch.d 0)) (Fin n) ℝ) (Y : Fin n → ℝ) :
    scaledLogMarginalLikelihood (arch.d (Fin.last L)) γ (forwardBatch arch params X₁) Y ≤
      sSup (Set.range fun X_L : Matrix (Fin (arch.d (Fin.last L))) (Fin n) ℝ =>
        scaledLogMarginalLikelihood (arch.d (Fin.last L)) γ X_L Y) := by
  refine le_csSup ?_ (Set.mem_range_self _)
  refine ⟨-(1 / 2 : ℝ) * Real.log (2 * Real.pi) - Real.log γ, ?_⟩
  rintro _ ⟨X_L, rfl⟩
  exact scaledLogMarginalLikelihood_le_noiseFloor hn _ hγ X_L Y

/-! ### Scalar Spectral Minimization and Simplex Profile Inequality -/

/-- Scalar spectral objective `log(λ + γ²) + c / (λ + γ²)` for `λ ≥ 0`. -/
def scalarSpecObj (γ c lam : ℝ) : ℝ :=
  Real.log (lam + γ ^ 2) + c / (lam + γ ^ 2)

theorem scalarSpecObj_def (γ c lam : ℝ) :
    scalarSpecObj γ c lam = Real.log (lam + γ ^ 2) + c / (lam + γ ^ 2) := (rfl)

/-- High-SNR scalar spectral lower bound: when `c ≥ γ²`, `scalarSpecObj γ c λ ≥ log c + 1` for
all `λ ≥ 0`. -/
theorem scalarSpecObj_ge_of_sq_le {γ c lam : ℝ} (hγ : 0 < γ) (hc : γ ^ 2 ≤ c) (hlam : 0 ≤ lam) :
    Real.log c + 1 ≤ scalarSpecObj γ c lam := by
  have hg : 0 < γ ^ 2 := sq_pos_of_ne_zero hγ.ne'
  have hc_pos : 0 < c := lt_of_lt_of_le hg hc
  have hd_pos : 0 < lam + γ ^ 2 := by linarith
  have hx_pos : 0 < c / (lam + γ ^ 2) := div_pos hc_pos hd_pos
  have hlog := Real.log_le_sub_one_of_pos hx_pos
  rw [Real.log_div hc_pos.ne' hd_pos.ne'] at hlog
  rw [scalarSpecObj_def]
  linarith

/-- High-SNR scalar spectral uniqueness: when `c ≥ γ²` and `λ ≥ 0`, equality holds if and only
if `λ = c - γ²`. -/
theorem scalarSpecObj_eq_iff_of_sq_le {γ c lam : ℝ} (hγ : 0 < γ) (hc : γ ^ 2 ≤ c)
    (hlam : 0 ≤ lam) :
    scalarSpecObj γ c lam = Real.log c + 1 ↔ lam = c - γ ^ 2 := by
  constructor
  · intro heq
    have hg : 0 < γ ^ 2 := sq_pos_of_ne_zero hγ.ne'
    have hc_pos : 0 < c := lt_of_lt_of_le hg hc
    have hd_pos : 0 < lam + γ ^ 2 := by linarith
    have hx_pos : 0 < c / (lam + γ ^ 2) := div_pos hc_pos hd_pos
    have hlog_eq : Real.log (c / (lam + γ ^ 2)) = c / (lam + γ ^ 2) - 1 := by
      rw [Real.log_div hc_pos.ne' hd_pos.ne']
      rw [scalarSpecObj_def] at heq
      linarith
    have hx_one : c / (lam + γ ^ 2) = 1 := by
      by_contra hx_ne
      have := Real.log_lt_sub_one_of_pos hx_pos hx_ne
      linarith
    have hc_eq : c = lam + γ ^ 2 := (div_eq_one_iff_eq hd_pos.ne').mp hx_one
    linarith
  · intro hlam_eq
    subst hlam_eq
    have hg : 0 < γ ^ 2 := sq_pos_of_ne_zero hγ.ne'
    have hc_pos : 0 < c := lt_of_lt_of_le hg hc
    rw [scalarSpecObj_def, sub_add_cancel, div_self hc_pos.ne']

/-- Low-SNR scalar spectral lower bound: when `c ≤ γ²`, `scalarSpecObj γ c λ ≥ scalarSpecObj γ c 0`
for all `λ ≥ 0`. -/
theorem scalarSpecObj_ge_of_le_sq {γ c lam : ℝ} (hγ : 0 < γ) (hc : c ≤ γ ^ 2) (hlam : 0 ≤ lam) :
    scalarSpecObj γ c 0 ≤ scalarSpecObj γ c lam := by
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · exact le_rfl
  · have hg : 0 < γ ^ 2 := sq_pos_of_ne_zero hγ.ne'
    have hd : 0 < lam + γ ^ 2 := by linarith
    have hx_pos : 0 < γ ^ 2 / (lam + γ ^ 2) := div_pos hg hd
    have hx_lt : γ ^ 2 / (lam + γ ^ 2) < 1 := (div_lt_one hd).mpr (by linarith)
    have hlog := Real.log_lt_sub_one_of_pos hx_pos hx_lt.ne
    rw [Real.log_div hg.ne' hd.ne'] at hlog
    have hdiff : c / γ ^ 2 - c / (lam + γ ^ 2) ≤ lam / (lam + γ ^ 2) := by
      have hid1 : c / γ ^ 2 - c / (lam + γ ^ 2) = c * lam / (γ ^ 2 * (lam + γ ^ 2)) := by
        field_simp [hg.ne', hd.ne']
        ring
      have hid2 : lam / (lam + γ ^ 2) = γ ^ 2 * lam / (γ ^ 2 * (lam + γ ^ 2)) := by
        field_simp [hg.ne', hd.ne']
      rw [hid1, hid2]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc hlam_pos.le) (by positivity)
    have h1 : 1 - γ ^ 2 / (lam + γ ^ 2) = lam / (lam + γ ^ 2) := by
      field_simp [hd.ne']
      ring
    rw [scalarSpecObj_def, scalarSpecObj_def, zero_add]
    linarith

/-- Low-SNR scalar spectral uniqueness: when `c ≤ γ²` and `λ ≥ 0`, equality at `λ = 0` holds if
and only if `λ = 0`. -/
theorem scalarSpecObj_eq_zero_iff_of_le_sq {γ c lam : ℝ} (hγ : 0 < γ) (hc : c ≤ γ ^ 2)
    (hlam : 0 ≤ lam) :
    scalarSpecObj γ c lam = scalarSpecObj γ c 0 ↔ lam = 0 := by
  constructor
  · intro heq
    by_contra hne
    have hlam_pos : 0 < lam := lt_of_le_of_ne hlam (Ne.symm hne)
    have hg : 0 < γ ^ 2 := sq_pos_of_ne_zero hγ.ne'
    have hd : 0 < lam + γ ^ 2 := by linarith
    have hx_pos : 0 < γ ^ 2 / (lam + γ ^ 2) := div_pos hg hd
    have hx_lt : γ ^ 2 / (lam + γ ^ 2) < 1 := (div_lt_one hd).mpr (by linarith)
    have hlog := Real.log_lt_sub_one_of_pos hx_pos hx_lt.ne
    rw [Real.log_div hg.ne' hd.ne'] at hlog
    have hdiff : c / γ ^ 2 - c / (lam + γ ^ 2) ≤ lam / (lam + γ ^ 2) := by
      have hid1 : c / γ ^ 2 - c / (lam + γ ^ 2) = c * lam / (γ ^ 2 * (lam + γ ^ 2)) := by
        field_simp [hg.ne', hd.ne']
        ring
      have hid2 : lam / (lam + γ ^ 2) = γ ^ 2 * lam / (γ ^ 2 * (lam + γ ^ 2)) := by
        field_simp [hg.ne', hd.ne']
      rw [hid1, hid2]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc hlam_pos.le) (by positivity)
    have h1 : 1 - γ ^ 2 / (lam + γ ^ 2) = lam / (lam + γ ^ 2) := by
      field_simp [hd.ne']
      ring
    rw [scalarSpecObj_def, scalarSpecObj_def, zero_add] at heq
    linarith
  · rintro rfl
    rfl

/-- Piecewise concave spectral profile `g(v) = log v + 1` for `v ≥ 1` and `g(v) = v` for `v < 1`. -/
def profileG (v : ℝ) : ℝ :=
  if 1 ≤ v then Real.log v + 1 else v

theorem profileG_def (v : ℝ) :
    profileG v = if 1 ≤ v then Real.log v + 1 else v := (rfl)

theorem profileG_of_one_le {v : ℝ} (hv : 1 ≤ v) : profileG v = Real.log v + 1 := by
  simp [profileG_def, hv]

theorem profileG_of_le_one {v : ℝ} (hv : v ≤ 1) : profileG v = v := by
  rcases eq_or_lt_of_le hv with rfl | hlt
  · simp [profileG_def]
  · simp [profileG_def, not_le.mpr hlt]

/-- Pointwise lower bound `log(γ²) + profileG(c / γ²) ≤ scalarSpecObj γ c λ` for `λ ≥ 0`. -/
theorem log_gamma_sq_add_profileG_le_scalarSpecObj {γ c lam : ℝ} (hγ : 0 < γ)
    (hlam : 0 ≤ lam) :
    Real.log (γ ^ 2) + profileG (c / γ ^ 2) ≤ scalarSpecObj γ c lam := by
  have hg : 0 < γ ^ 2 := sq_pos_of_ne_zero hγ.ne'
  by_cases h1 : 1 ≤ c / γ ^ 2
  · have hc : γ ^ 2 ≤ c := (one_le_div hg).mp h1
    have hc_pos : 0 < c := lt_of_lt_of_le hg hc
    rw [profileG_of_one_le h1, Real.log_div hc_pos.ne' hg.ne']
    have hge := scalarSpecObj_ge_of_sq_le hγ hc hlam
    linarith
  · push Not at h1
    have hc : c ≤ γ ^ 2 := ((div_lt_one hg).mp h1).le
    rw [profileG_of_le_one h1.le]
    simpa [scalarSpecObj_def] using scalarSpecObj_ge_of_le_sq hγ hc hlam

/-- Characterization of equality in `log_gamma_sq_add_profileG_le_scalarSpecObj`: equality holds if
and only if `λ = max(c - γ², 0)`. -/
theorem log_gamma_sq_add_profileG_eq_scalarSpecObj_iff {γ c lam : ℝ} (hγ : 0 < γ)
    (hlam : 0 ≤ lam) :
    scalarSpecObj γ c lam = Real.log (γ ^ 2) + profileG (c / γ ^ 2) ↔
      lam = max (c - γ ^ 2) 0 := by
  have hg : 0 < γ ^ 2 := sq_pos_of_ne_zero hγ.ne'
  by_cases h1 : 1 ≤ c / γ ^ 2
  · have hc : γ ^ 2 ≤ c := (one_le_div hg).mp h1
    have hc_pos : 0 < c := lt_of_lt_of_le hg hc
    have hval : Real.log (γ ^ 2) + profileG (c / γ ^ 2) = Real.log c + 1 := by
      rw [profileG_of_one_le h1, Real.log_div hc_pos.ne' hg.ne']
      ring
    rw [hval, max_eq_left (sub_nonneg.mpr hc)]
    exact scalarSpecObj_eq_iff_of_sq_le hγ hc hlam
  · push Not at h1
    have hc_lt : c < γ ^ 2 := (div_lt_one hg).mp h1
    have hval : Real.log (γ ^ 2) + profileG (c / γ ^ 2) = scalarSpecObj γ c 0 := by
      rw [profileG_of_le_one h1.le, scalarSpecObj_def, zero_add]
    rw [hval, max_eq_right (sub_nonpos.mpr hc_lt.le)]
    exact scalarSpecObj_eq_zero_iff_of_le_sq hγ hc_lt.le hlam

private lemma log_add_lt_log_add_log_add_one {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Real.log (a + b) + 1 < (Real.log a + 1) + (Real.log b + 1) := by
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := by linarith
  have hab_pos : 0 < a * b := mul_pos ha_pos hb_pos
  have hsum_pos : 0 < a + b := by linarith
  have ha_le : a ≤ a * b := le_mul_of_one_le_right ha_pos.le hb
  have hb_le : b ≤ a * b := le_mul_of_one_le_left hb_pos.le ha
  have hexp : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hlt : a + b < Real.exp 1 * (a * b) := by
    nlinarith
  have hlog := Real.log_lt_log hsum_pos hlt
  rw [Real.log_mul (Real.exp_pos 1).ne' hab_pos.ne', Real.log_exp,
    Real.log_mul ha_pos.ne' hb_pos.ne'] at hlog
  linarith

private lemma sum_log_add_one_ge {ι : Type*} (A : Finset ι)
    (hA : A.Nonempty) {v : ι → ℝ} (hv : ∀ k ∈ A, 1 ≤ v k) :
    Real.log (∑ k ∈ A, v k) + 1 ≤ ∑ k ∈ A, (Real.log (v k) + 1) ∧
      (1 < A.card → Real.log (∑ k ∈ A, v k) + 1 < ∑ k ∈ A, (Real.log (v k) + 1)) := by
  classical
  induction hA using Finset.Nonempty.cons_induction with
  | singleton k₀ =>
    simp
  | cons a s ha hs ih =>
    have hva : 1 ≤ v a := hv a (Finset.mem_cons_self a s)
    have hvs : ∀ k ∈ s, 1 ≤ v k := fun k hk => hv k (Finset.mem_cons_of_mem hk)
    obtain ⟨ih_le, _⟩ := ih hvs
    have hs_sum : 1 ≤ ∑ k ∈ s, v k := by
      obtain ⟨k₁, hk₁⟩ := hs
      calc
        (1 : ℝ) ≤ v k₁ := hvs k₁ hk₁
        _ ≤ ∑ k ∈ s, v k := Finset.single_le_sum (fun k hk => by linarith [hvs k hk]) hk₁
    have hstrict := log_add_lt_log_add_log_add_one hva hs_sum
    rw [Finset.sum_cons, Finset.sum_cons]
    refine ⟨by linarith, fun _ => by linarith⟩

private lemma log_add_le_log_add_of_one_le {U W : ℝ} (hU : 1 ≤ U) (hW : 0 ≤ W) :
    Real.log (U + W) ≤ Real.log U + W ∧
      (0 < W → Real.log (U + W) < Real.log U + W) := by
  have hU_pos : 0 < U := by linarith
  have hUW_pos : 0 < U + W := by linarith
  have hdiv_pos : 0 < (U + W) / U := div_pos hUW_pos hU_pos
  have hdiv_le : W / U ≤ W := div_le_self hW hU
  have hsub : (U + W) / U - 1 = W / U := by
    field_simp [hU_pos.ne']
    ring
  refine ⟨?_, fun hW_pos => ?_⟩
  · have hlog := Real.log_le_sub_one_of_pos hdiv_pos
    rw [Real.log_div hUW_pos.ne' hU_pos.ne', hsub] at hlog
    linarith
  · have hne : (U + W) / U ≠ 1 := by
      rw [ne_eq, div_eq_one_iff_eq hU_pos.ne']
      linarith
    have hlog := Real.log_lt_sub_one_of_pos hdiv_pos hne
    rw [Real.log_div hUW_pos.ne' hU_pos.ne', hsub] at hlog
    linarith

/-- Simplex minimization inequality for the piecewise concave spectral profile `profileG`:
for any nonnegative `v` summing to `V ≥ 1`, `∑ k, profileG (v k) ≥ log V + 1`. -/
theorem log_add_one_le_sum_profileG {ι : Type*} [Fintype ι]
    {v : ι → ℝ} (hv : ∀ k, 0 ≤ v k) {V : ℝ} (hV : 1 ≤ V) (hsum : ∑ k, v k = V) :
    Real.log V + 1 ≤ ∑ k, profileG (v k) := by
  classical
  let A := Finset.univ.filter fun k : ι => 1 < v k
  let B := Finset.univ.filter fun k : ι => ¬ 1 < v k
  have hpart : ∀ f : ι → ℝ, ∑ k, f k = (∑ k ∈ A, f k) + ∑ k ∈ B, f k := fun f =>
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun k => 1 < v k) f).symm
  have hB_eq : ∑ k ∈ B, profileG (v k) = ∑ k ∈ B, v k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkB : v k ≤ 1 := not_lt.mp (Finset.mem_filter.mp hk).2
    exact profileG_of_le_one hkB
  by_cases hA : A.Nonempty
  · have hA_eq : ∑ k ∈ A, profileG (v k) = ∑ k ∈ A, (Real.log (v k) + 1) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkA : 1 ≤ v k := (Finset.mem_filter.mp hk).2.le
      exact profileG_of_one_le hkA
    let U := ∑ k ∈ A, v k
    let W := ∑ k ∈ B, v k
    have hUW : U + W = V := by rw [← hpart v, hsum]
    have hU : 1 ≤ U := by
      obtain ⟨k₀, hk₀⟩ := hA
      have hk₀_le : 1 ≤ v k₀ := (Finset.mem_filter.mp hk₀).2.le
      exact hk₀_le.trans (Finset.single_le_sum (fun k _ => hv k) hk₀)
    have hW : 0 ≤ W := Finset.sum_nonneg fun k _ => hv k
    obtain ⟨hA_ge, _⟩ := sum_log_add_one_ge A hA fun k hk => (Finset.mem_filter.mp hk).2.le
    obtain ⟨hUW_le, _⟩ := log_add_le_log_add_of_one_le hU hW
    rw [hpart (fun k => profileG (v k)), hA_eq, hB_eq, ← hUW]
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hA
    have hsum_prof : ∑ k, profileG (v k) = V := by
      rw [hpart (fun k => profileG (v k)), hA, Finset.sum_empty, zero_add, hB_eq]
      have hB_univ : B = Finset.univ := by
        ext k
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
        have hk : k ∉ A := by simp [hA]
        simpa [A] using hk
      rw [hB_univ, hsum]
    rw [hsum_prof]
    have hV_pos : 0 < V := by linarith
    linarith [Real.log_le_sub_one_of_pos hV_pos]

/-- Strict uniqueness of the simplex minimizer when `1 < V`: `∑ k, profileG (v k) = log V + 1`
holds if and only if all mass concentrates on a single coordinate. -/
theorem sum_profileG_eq_iff_of_one_lt {ι : Type*} [Fintype ι]
    {v : ι → ℝ} (hv : ∀ k, 0 ≤ v k) {V : ℝ} (hV : 1 < V) (hsum : ∑ k, v k = V) :
    ∑ k, profileG (v k) = Real.log V + 1 ↔ ∃ k₀, v k₀ = V ∧ ∀ k ≠ k₀, v k = 0 := by
  classical
  constructor
  · intro heq
    let A := Finset.univ.filter fun k : ι => 1 < v k
    let B := Finset.univ.filter fun k : ι => ¬ 1 < v k
    have hpart : ∀ f : ι → ℝ, ∑ k, f k = (∑ k ∈ A, f k) + ∑ k ∈ B, f k := fun f =>
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun k => 1 < v k) f).symm
    have hB_eq : ∑ k ∈ B, profileG (v k) = ∑ k ∈ B, v k := by
      refine Finset.sum_congr rfl fun k hk => ?_
      exact profileG_of_le_one (not_lt.mp (Finset.mem_filter.mp hk).2)
    have hA : A.Nonempty := by
      by_contra hA_empty
      rw [Finset.not_nonempty_iff_eq_empty] at hA_empty
      have hB_univ : B = Finset.univ := by
        ext k
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
        have hk : k ∉ A := by simp [hA_empty]
        simpa [A] using hk
      have hsum_prof : ∑ k, profileG (v k) = V := by
        rw [hpart (fun k => profileG (v k)), hA_empty, Finset.sum_empty, zero_add, hB_eq,
          hB_univ, hsum]
      have hV_pos : 0 < V := by linarith
      have hlt := Real.log_lt_sub_one_of_pos hV_pos hV.ne'
      linarith
    have hA_eq : ∑ k ∈ A, profileG (v k) = ∑ k ∈ A, (Real.log (v k) + 1) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      exact profileG_of_one_le (Finset.mem_filter.mp hk).2.le
    let U := ∑ k ∈ A, v k
    let W := ∑ k ∈ B, v k
    have hUW : U + W = V := by rw [← hpart v, hsum]
    have hU : 1 ≤ U := by
      obtain ⟨k₀, hk₀⟩ := hA
      exact (Finset.mem_filter.mp hk₀).2.le.trans (Finset.single_le_sum (fun k _ => hv k) hk₀)
    have hW : 0 ≤ W := Finset.sum_nonneg fun k _ => hv k
    obtain ⟨hA_ge, hA_lt⟩ := sum_log_add_one_ge A hA fun k hk => (Finset.mem_filter.mp hk).2.le
    obtain ⟨hUW_le, hUW_lt⟩ := log_add_le_log_add_of_one_le hU hW
    rw [hpart (fun k => profileG (v k)), hA_eq, hB_eq, ← hUW] at heq
    have hcard_not_gt : ¬ 1 < A.card := by
      intro hgt
      have := hA_lt hgt
      linarith
    have hcard_eq : A.card = 1 :=
      le_antisymm (not_lt.mp hcard_not_gt) (Finset.card_pos.mpr hA)
    obtain ⟨k₀, hk₀⟩ := Finset.card_eq_one.mp hcard_eq
    have hW_zero : W = 0 := by
      by_contra hW_ne
      have := hUW_lt (lt_of_le_of_ne hW (Ne.symm hW_ne))
      linarith
    have hv_zero : ∀ k ≠ k₀, v k = 0 := by
      intro k hne
      have hkB : k ∈ B := by
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
        have hkA : k ∉ A := by simp [hk₀, hne]
        simpa [A] using hkA
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hv i)).mp hW_zero k hkB
    refine ⟨k₀, ?_, hv_zero⟩
    rw [← hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
    have herase : ∑ k ∈ Finset.univ.erase k₀, v k = 0 :=
      Finset.sum_eq_zero fun k hk => hv_zero k (Finset.ne_of_mem_erase hk)
    linarith
  · rintro ⟨k₀, hk₀, hzero⟩
    have h1 : 1 ≤ v k₀ := by linarith
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀), profileG_of_one_le h1, hk₀]
    have herase : ∑ k ∈ Finset.univ.erase k₀, profileG (v k) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hvk : v k = 0 := hzero k (Finset.ne_of_mem_erase hk)
      rw [hvk, profileG_of_le_one zero_le_one]
    linarith

end Papers.arxiv_2501_11773
