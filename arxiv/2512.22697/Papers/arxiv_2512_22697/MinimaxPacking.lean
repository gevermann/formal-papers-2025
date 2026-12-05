module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac Meza, Rahul Singh, "Canonical
   correlation regression with noisy data", arXiv:2512.22697 (v1),
   https://arxiv.org/abs/2512.22697v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_22697.GaussianIVModel

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Singular-Direction Packings and Core Scale Minimax Lower Bound

This module formalizes the singular-direction hypercube packings (`oraclePackingBeta` and
`isoPackingBeta`), Parseval separation and KL divergence bounds, the minimax constants and rate
functional, and the core scale-parameterized lower bound `minimax_lower_bound_of_scale` covering
all positive oracle ranks ($r \ge 8$ via Gilbert-Varshamov + Fano and $1 \le r < 8$ via two-point
Le Cam) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2512_22697.colProj_mul_eq_oracle_svd`: SVD factorization of
  $\mathrm{proj}_{W_0} X_0$ through $\Delta_*$.
* `Papers.arxiv_2512_22697.oraclePackingBeta`,
  `Papers.arxiv_2512_22697.oraclePackingBeta_sep_ge`,
  `Papers.arxiv_2512_22697.oraclePackingBeta_proj_norm_sq_le`,
  `Papers.arxiv_2512_22697.oraclePackingBeta_klDiv_pairwise_le`: inverse-singular-value
  hypercube packing and pairwise KL bound.
* `Papers.arxiv_2512_22697.isoPackingBeta`,
  `Papers.arxiv_2512_22697.isoPackingBeta_norm_sq_le`,
  `Papers.arxiv_2512_22697.isoPackingBeta_sep_eq`,
  `Papers.arxiv_2512_22697.isoPackingBeta_proj_norm_sq_le`: isotropic singular-direction packing.
* `Papers.arxiv_2512_22697.minimaxNoiseConst`, `Papers.arxiv_2512_22697.minimaxLowerConst`,
  `Papers.arxiv_2512_22697.minimaxRate`, `Papers.arxiv_2512_22697.LowRankBoundedIVParam`,
  `Papers.arxiv_2512_22697.BoundedIVParam`, `Papers.arxiv_2512_22697.LowRankIVParam`,
  `Papers.arxiv_2512_22697.minimax_lower_bound_of_scale`: core scale-parameterized minimax
  lower bound.

## Source correspondence

Corresponds to `arXiv:2512.22697v1`, Appendix `\label{sec:lower-bound-proof}` (`A_proofs.tex:
499-593`, Steps 2–5 and Remark relaxing `\label{ass:rank8}`).
-/

public section

namespace Papers.arxiv_2512_22697

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal NNReal InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### 1. Singular-Direction Packings, Parseval Separation, and KL Bounds -/

private theorem mul_toEuclideanLin_eq {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (v : EuclideanSpace ℝ (Fin p)) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  ext i; exact (congrFun (Matrix.mulVec_mulVec v.ofLp A B) i).symm

private theorem isOrthonormalCols_mul {m k r : ℕ} {U₁ : Matrix (Fin m) (Fin k) ℝ}
    {U₂ : Matrix (Fin k) (Fin r) ℝ} (h₁ : U₁.IsOrthonormalCols) (h₂ : U₂.IsOrthonormalCols) :
    (U₁ * U₂).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff, Matrix.transpose_mul]
  calc U₂ᵀ * U₁ᵀ * (U₁ * U₂) = U₂ᵀ * (U₁ᵀ * U₁) * U₂ := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [Matrix.isOrthonormalCols_iff.mp h₁, Matrix.mul_one,
                  Matrix.isOrthonormalCols_iff.mp h₂]

private theorem hammingDist_eq_sum_ite {r : ℕ} (ω ω' : Fin r → Bool) :
    (hammingDist ω ω' : ℝ) = ∑ j : Fin r, if ω j = ω' j then 0 else 1 := by
  simp [hammingDist, Finset.card_filter]

/-- Exact SVD factorization $\mathrm{proj}_{W_0} X_0 = (\widetilde{U}_* Q_\Delta) \Sigma_\Delta
(V_* R_\Delta)^\top$ through the oracle weighted correlation matrix $\Delta_*$. -/
theorem colProj_mul_eq_oracle_svd {n p q k ℓ r : ℕ} {X₀ : Matrix (Fin n) (Fin p) ℝ}
    {W₀ : Matrix (Fin n) (Fin q) ℝ} {DX : Matrix.CompactSVD n p k}
    {DW : Matrix.CompactSVD n q ℓ} {DΔ : Matrix.CompactSVD ℓ k r}
    (hDX : IsRankCompactSVD DX X₀) (hDW : IsRankCompactSVD DW W₀)
    (hDΔ : IsRankCompactSVD DΔ (oracleWeightedCorr DX DW)) :
    colProj W₀ * X₀ = (DW.U * DΔ.U) * Matrix.diagonal DΔ.s * (DX.V * DΔ.V)ᵀ := by
  rw [hDW.colProj_eq]; nth_rw 1 [hDX.eq_eval]; rw [Matrix.CompactSVD.eval_def]
  calc DW.U * DW.Uᵀ * (DX.U * Matrix.diagonal DX.s * DX.Vᵀ)
      = DW.U * oracleWeightedCorr DX DW * DX.Vᵀ := by
        rw [oracleWeightedCorr_def]; simp only [Matrix.mul_assoc]
    _ = (DW.U * DΔ.U) * Matrix.diagonal DΔ.s * (DX.V * DΔ.V)ᵀ := by
        rw [hDΔ.eq_eval, Matrix.CompactSVD.eval_def, Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]

private theorem proj_weightedDir_norm_sq_eq {n p q k ℓ r : ℕ} {X₀ : Matrix (Fin n) (Fin p) ℝ}
    {W₀ : Matrix (Fin n) (Fin q) ℝ} {DX : Matrix.CompactSVD n p k}
    {DW : Matrix.CompactSVD n q ℓ} {DΔ : Matrix.CompactSVD ℓ k r}
    (hDX : IsRankCompactSVD DX X₀) (hDW : IsRankCompactSVD DW W₀)
    (hDΔ : IsRankCompactSVD DΔ (oracleWeightedCorr DX DW)) (c : ℝ) (v : Fin r → ℝ) :
    ‖(colProj W₀ * X₀).toEuclideanLin
        (c • (DX.V * DΔ.V).toEuclideanLin (WithLp.toLp 2 v))‖ ^ 2 =
      c ^ 2 * ∑ j : Fin r, (DΔ.s j * v j) ^ 2 := by
  have hVR := isOrthonormalCols_mul hDX.isOrthonormalCols_V hDΔ.isOrthonormalCols_V
  have hUQ := isOrthonormalCols_mul hDW.isOrthonormalCols_U hDΔ.isOrthonormalCols_U
  rw [colProj_mul_eq_oracle_svd hDX hDW hDΔ, map_smul, ← mul_toEuclideanLin_eq]
  have hcancel : ((DW.U * DΔ.U) * Matrix.diagonal DΔ.s * (DX.V * DΔ.V)ᵀ) * (DX.V * DΔ.V) =
      (DW.U * DΔ.U) * Matrix.diagonal DΔ.s := by
    rw [Matrix.mul_assoc, Matrix.isOrthonormalCols_iff.mp hVR, Matrix.mul_one]
  rw [hcancel, mul_toEuclideanLin_eq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    hUQ.norm_toEuclideanLin, EuclideanSpace.norm_sq_eq]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hc : ((Matrix.diagonal DΔ.s).toEuclideanLin (WithLp.toLp 2 v)).ofLp j = DΔ.s j * v j :=
    Matrix.mulVec_diagonal DΔ.s _ j
  rw [hc, Real.norm_eq_abs, sq_abs]

/-- Inverse-singular-value hypercube packing $\beta^{(\omega)} = h \sum_{j=1}^r
\frac{\omega_j}{\sigma_j(\Delta_*)} V_* R_\Delta e_j$ (`A_proofs.tex:500`). -/
noncomputable def oraclePackingBeta {n p k ℓ r : ℕ} (DX : Matrix.CompactSVD n p k)
    (DΔ : Matrix.CompactSVD ℓ k r) (h : ℝ) (ω : Fin r → Bool) : EuclideanSpace ℝ (Fin p) :=
  h • (DX.V * DΔ.V).toEuclideanLin (WithLp.toLp 2 fun j : Fin r ↦ if ω j then (DΔ.s j)⁻¹ else 0)

theorem oraclePackingBeta_def {n p k ℓ r : ℕ} (DX : Matrix.CompactSVD n p k)
    (DΔ : Matrix.CompactSVD ℓ k r) (h : ℝ) (ω : Fin r → Bool) :
    oraclePackingBeta DX DΔ h ω = h • (DX.V * DΔ.V).toEuclideanLin
      (WithLp.toLp 2 fun j : Fin r ↦ if ω j then (DΔ.s j)⁻¹ else 0) := by rfl

@[simp] theorem oraclePackingBeta_zero {n p k ℓ r : ℕ} (DX : Matrix.CompactSVD n p k)
    (DΔ : Matrix.CompactSVD ℓ k r) (h : ℝ) :
    oraclePackingBeta DX DΔ h (fun _ ↦ false) = 0 := by
  rw [oraclePackingBeta_def]
  have hz : (WithLp.toLp 2 fun j : Fin r ↦ if false then (DΔ.s j)⁻¹ else (0 : ℝ)) = 0 := by
    ext j; simp
  rw [hz, map_zero, smul_zero]

/-- **Parseval separation** (`A_proofs.tex:534-536`) for `oraclePackingBeta`:
$\|\beta^{(\omega)} - \beta^{(\omega')}\|_2^2 \ge \frac{h^2}{\sigma_1(\Delta_*)^2}
\|\omega - \omega'\|_0$. -/
theorem oraclePackingBeta_sep_ge {n p q k ℓ r : ℕ} {X₀ : Matrix (Fin n) (Fin p) ℝ}
    {DX : Matrix.CompactSVD n p k} {DW : Matrix.CompactSVD n q ℓ}
    {DΔ : Matrix.CompactSVD ℓ k r} (hDX : IsRankCompactSVD DX X₀)
    (hDΔ : IsRankCompactSVD DΔ (oracleWeightedCorr DX DW)) (hr : 1 ≤ r) (h : ℝ)
    (ω ω' : Fin r → Bool) :
    h ^ 2 * (hammingDist ω ω' : ℝ) / (oracleWeightedCorr DX DW).singularValue 0 ^ 2 ≤
      ‖oraclePackingBeta DX DΔ h ω - oraclePackingBeta DX DΔ h ω'‖ ^ 2 := by
  have hVR := isOrthonormalCols_mul hDX.isOrthonormalCols_V hDΔ.isOrthonormalCols_V
  rw [oraclePackingBeta_def, oraclePackingBeta_def, ← smul_sub, ← map_sub, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs, hVR.norm_toEuclideanLin, EuclideanSpace.norm_sq_eq,
    hammingDist_eq_sum_ite, mul_div_assoc, Finset.sum_div]
  have hs0 : DΔ.s ⟨0, hr⟩ = (oracleWeightedCorr DX DW).singularValue 0 :=
    hDΔ.s_eq_singularValue ⟨0, hr⟩
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (sq_nonneg h)
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  by_cases hne : ω j = ω' j
  · simp [hne]
  · have hdiff_sq : ((if ω j then (DΔ.s j)⁻¹ else 0) - (if ω' j then (DΔ.s j)⁻¹ else 0)) ^ 2 =
        (DΔ.s j)⁻¹ ^ 2 := by
      cases h1 : ω j <;> cases h2 : ω' j <;>
        first | exact False.elim (hne (h1.trans h2.symm)) | simp
    simp only [hne, ↓reduceIte]
    rw [hdiff_sq, one_div, inv_pow]
    have hle : DΔ.s j ≤ (oracleWeightedCorr DX DW).singularValue 0 :=
      hs0 ▸ hDΔ.antitone_s (show (⟨0, hr⟩ : Fin r) ≤ j from Nat.zero_le j.1)
    exact inv_anti₀ (sq_pos_of_pos (hDΔ.s_pos j)) (pow_le_pow_left₀ (hDΔ.s_pos j).le hle 2)

/-- **Projected signal bound** (`A_proofs.tex:552-559`) for `oraclePackingBeta`:
$\|\mathrm{proj}_{W_0} X_0 \beta^{(\omega)}\|_2^2 \le h^2 r$. -/
theorem oraclePackingBeta_proj_norm_sq_le {n p q k ℓ r : ℕ} {X₀ : Matrix (Fin n) (Fin p) ℝ}
    {W₀ : Matrix (Fin n) (Fin q) ℝ} {DX : Matrix.CompactSVD n p k}
    {DW : Matrix.CompactSVD n q ℓ} {DΔ : Matrix.CompactSVD ℓ k r}
    (hDX : IsRankCompactSVD DX X₀) (hDW : IsRankCompactSVD DW W₀)
    (hDΔ : IsRankCompactSVD DΔ (oracleWeightedCorr DX DW)) (h : ℝ) (ω : Fin r → Bool) :
    ‖(colProj W₀ * X₀).toEuclideanLin (oraclePackingBeta DX DΔ h ω)‖ ^ 2 ≤ h ^ 2 * (r : ℝ) := by
  rw [oraclePackingBeta_def, proj_weightedDir_norm_sq_eq hDX hDW hDΔ]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg h)
  calc ∑ j : Fin r, (DΔ.s j * if ω j then (DΔ.s j)⁻¹ else 0) ^ 2
      ≤ ∑ _j : Fin r, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
        split_ifs
        · rw [mul_inv_cancel₀ (hDΔ.s_pos j).ne']; norm_num
        · simp
    _ = (r : ℝ) := by simp

/-- **Pairwise KL bound** (`A_proofs.tex:562`) for `oraclePackingBeta` across any $\omega, \omega'$
in a $(r / 8)$-separated hypercube containing $0$. -/
theorem oraclePackingBeta_klDiv_pairwise_le {n p q k ℓ r : ℕ} {X₀ : Matrix (Fin n) (Fin p) ℝ}
    {W₀ : Matrix (Fin n) (Fin q) ℝ} {DX : Matrix.CompactSVD n p k}
    {DW : Matrix.CompactSVD n q ℓ} {DΔ : Matrix.CompactSVD ℓ k r}
    (hDX : IsRankCompactSVD DX X₀) (hDW : IsRankCompactSVD DW W₀)
    (hDΔ : IsRankCompactSVD DΔ (oracleWeightedCorr DX DW)) (hr : 1 ≤ r)
    {M : Finset (Fin r → Bool)} (hzero : (fun _ ↦ false) ∈ M)
    (hsep : ∀ ω ∈ M, ∀ ω' ∈ M, ω ≠ ω' → (r : ℝ) / 8 ≤ (hammingDist ω ω' : ℝ))
    {σ_ε σ_X σ_W : ℝ} (hε : 0 < σ_ε) (hX : 0 < σ_X) (hW : 0 < σ_W) (h : ℝ)
    {ω ω' : Fin r → Bool} (hω : ω ∈ M) (hω' : ω' ∈ M) :
    (klDiv (reducedFormGaussianIVMeasure
        (klOptCovariate X₀ W₀ (oraclePackingBeta DX DΔ h ω) σ_ε σ_X) W₀
        (oraclePackingBeta DX DΔ h ω) σ_ε σ_X σ_W)
      (reducedFormGaussianIVMeasure
        (klOptCovariate X₀ W₀ (oraclePackingBeta DX DΔ h ω') σ_ε σ_X) W₀
        (oraclePackingBeta DX DΔ h ω') σ_ε σ_X σ_W)).toReal ≤
      2 * ((h ^ 2 * (r : ℝ)) / (σ_ε ^ 2 + σ_X ^ 2 *
        (h ^ 2 * (r : ℝ) / (8 * (oracleWeightedCorr DX DW).singularValue 0 ^ 2)))) := by
  set P : (Fin r → Bool) → Measure (ObsIdx n p q → ℝ) := fun u ↦
    reducedFormGaussianIVMeasure (klOptCovariate X₀ W₀ (oraclePackingBeta DX DΔ h u) σ_ε σ_X) W₀
      (oraclePackingBeta DX DΔ h u) σ_ε σ_X σ_W
  set P₀ : Measure (ObsIdx n p q → ℝ) := gaussianIVMeasure X₀ W₀ 0 σ_ε σ_X σ_W
  have hP0_eq : P (fun _ ↦ false) = P₀ := by
    dsimp [P, P₀]
    rw [oraclePackingBeta_zero, klOptCovariate_def, klOptSignal_def, map_zero, smul_zero,
      reducedFormGaussianIVMeasure_def, map_zero]
    have hv0 : Matrix.vecMulVec (0 : EuclideanSpace ℝ (Fin n)).ofLp
        (0 : EuclideanSpace ℝ (Fin p)).ofLp = 0 := by ext i j; simp
    rw [hv0, smul_zero, sub_zero]
  have hanchor : ∀ u ∈ M, (klDiv (P u) P₀).toReal ≤ (1 / 2) * ((h ^ 2 * (r : ℝ)) /
      (σ_ε ^ 2 + σ_X ^ 2 *
        (h ^ 2 * (r : ℝ) / (8 * (oracleWeightedCorr DX DW).singularValue 0 ^ 2)))) := by
    intro u hu
    by_cases hu0 : u = fun _ ↦ false
    · subst hu0; rw [hP0_eq, klDiv_self]; positivity
    · dsimp [P, P₀]
      rw [(toReal_klDiv_klOptCovariate_eq_and_le X₀ X₀ W₀ _ hε hX hW).1]
      have h1 := oraclePackingBeta_sep_ge hDX hDΔ hr h u (fun _ ↦ false)
      rw [oraclePackingBeta_zero, sub_zero] at h1
      have hnorm_ge : h ^ 2 * (r : ℝ) / (8 * (oracleWeightedCorr DX DW).singularValue 0 ^ 2) ≤
          ‖oraclePackingBeta DX DΔ h u‖ ^ 2 := by
        refine le_trans ?_ h1
        rw [show h ^ 2 * (r : ℝ) / (8 * (oracleWeightedCorr DX DW).singularValue 0 ^ 2) =
            h ^ 2 * ((r : ℝ) / 8) / (oracleWeightedCorr DX DW).singularValue 0 ^ 2 by ring]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hsep u hu _ hzero hu0) (sq_nonneg h)) (sq_nonneg _)
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact div_le_div₀ (mul_nonneg (sq_nonneg h) (Nat.cast_nonneg r))
        (oraclePackingBeta_proj_norm_sq_le hDX hDW hDΔ h u) (by positivity)
        (by nlinarith [sq_pos_of_pos hX])
  have hdoub := toReal_klDiv_gaussianIVMeasure_le_two_mul_add
    (klOptCovariate X₀ W₀ (oraclePackingBeta DX DΔ h ω) σ_ε σ_X) X₀
    (klOptCovariate X₀ W₀ (oraclePackingBeta DX DΔ h ω') σ_ε σ_X) W₀ W₀ W₀
    ((colProj W₀ * klOptCovariate X₀ W₀ (oraclePackingBeta DX DΔ h ω) σ_ε σ_X).toEuclideanLin
      (oraclePackingBeta DX DΔ h ω)) 0
    ((colProj W₀ * klOptCovariate X₀ W₀ (oraclePackingBeta DX DΔ h ω') σ_ε σ_X).toEuclideanLin
      (oraclePackingBeta DX DΔ h ω')) hε hX hW
  have hsym := klDiv_gaussianIVMeasure_symm X₀
    (klOptCovariate X₀ W₀ (oraclePackingBeta DX DΔ h ω') σ_ε σ_X) W₀ W₀ 0
    ((colProj W₀ * klOptCovariate X₀ W₀ (oraclePackingBeta DX DΔ h ω') σ_ε σ_X).toEuclideanLin
      (oraclePackingBeta DX DΔ h ω')) hε hX hW
  change (klDiv (P ω) (P ω')).toReal ≤ _
  have h1 := hanchor ω hω; have h2 := hanchor ω' hω'
  dsimp [P, P₀] at h1 h2 ⊢
  simp only [reducedFormGaussianIVMeasure_def] at h1 h2 ⊢
  rw [hsym] at hdoub; linarith

/-- Isotropic singular-direction packing $\tilde\beta^{(\omega)} = \frac{h}{\sigma_1(\Delta_*)}
\sum_{j=1}^r \omega_j V_* R_\Delta e_j$ with sharp norm $\|\tilde\beta^{(\omega)}\|_2^2 \le
h^2 r / \sigma_1(\Delta_*)^2$. -/
noncomputable def isoPackingBeta {n p k ℓ r : ℕ} (DX : Matrix.CompactSVD n p k)
    (DΔ : Matrix.CompactSVD ℓ k r) (sMax h : ℝ) (ω : Fin r → Bool) : EuclideanSpace ℝ (Fin p) :=
  (h / sMax) • (DX.V * DΔ.V).toEuclideanLin (WithLp.toLp 2 fun j : Fin r ↦ if ω j then 1 else 0)

theorem isoPackingBeta_def {n p k ℓ r : ℕ} (DX : Matrix.CompactSVD n p k)
    (DΔ : Matrix.CompactSVD ℓ k r) (sMax h : ℝ) (ω : Fin r → Bool) :
    isoPackingBeta DX DΔ sMax h ω = (h / sMax) • (DX.V * DΔ.V).toEuclideanLin
      (WithLp.toLp 2 fun j : Fin r ↦ if ω j then 1 else 0) := by rfl

@[simp] theorem isoPackingBeta_zero {n p k ℓ r : ℕ} (DX : Matrix.CompactSVD n p k)
    (DΔ : Matrix.CompactSVD ℓ k r) (sMax h : ℝ) :
    isoPackingBeta DX DΔ sMax h (fun _ ↦ false) = 0 := by
  rw [isoPackingBeta_def]
  have hz : (WithLp.toLp 2 fun _ : Fin r ↦ if false then (1 : ℝ) else 0) = 0 := by ext j; simp
  rw [hz, map_zero, smul_zero]

theorem isoPackingBeta_norm_sq_le {n p k ℓ r : ℕ} {X₀ : Matrix (Fin n) (Fin p) ℝ}
    {A : Matrix (Fin ℓ) (Fin k) ℝ} {DX : Matrix.CompactSVD n p k}
    {DΔ : Matrix.CompactSVD ℓ k r} (hDX : IsRankCompactSVD DX X₀)
    (hDΔ : IsRankCompactSVD DΔ A) (sMax h : ℝ) (ω : Fin r → Bool) :
    ‖isoPackingBeta DX DΔ sMax h ω‖ ^ 2 ≤ h ^ 2 * (r : ℝ) / sMax ^ 2 := by
  have hVR := isOrthonormalCols_mul hDX.isOrthonormalCols_V hDΔ.isOrthonormalCols_V
  rw [isoPackingBeta_def, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hVR.norm_toEuclideanLin,
    EuclideanSpace.norm_sq_eq, div_pow, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (sq_nonneg h)) (sq_nonneg sMax)
  calc ∑ j : Fin r, ‖(WithLp.toLp 2 (fun j : Fin r ↦ if ω j then (1 : ℝ) else 0)).ofLp j‖ ^ 2
      ≤ ∑ _j : Fin r, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
        change ‖if ω j then (1 : ℝ) else 0‖ ^ 2 ≤ 1; split_ifs <;> simp
    _ = (r : ℝ) := by simp

theorem isoPackingBeta_sep_eq {n p k ℓ r : ℕ} {X₀ : Matrix (Fin n) (Fin p) ℝ}
    {A : Matrix (Fin ℓ) (Fin k) ℝ} {DX : Matrix.CompactSVD n p k}
    {DΔ : Matrix.CompactSVD ℓ k r} (hDX : IsRankCompactSVD DX X₀)
    (hDΔ : IsRankCompactSVD DΔ A) (sMax h : ℝ) (ω ω' : Fin r → Bool) :
    ‖isoPackingBeta DX DΔ sMax h ω - isoPackingBeta DX DΔ sMax h ω'‖ ^ 2 =
      h ^ 2 * (hammingDist ω ω' : ℝ) / sMax ^ 2 := by
  have hVR := isOrthonormalCols_mul hDX.isOrthonormalCols_V hDΔ.isOrthonormalCols_V
  rw [isoPackingBeta_def, isoPackingBeta_def, ← smul_sub, ← map_sub, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs, hVR.norm_toEuclideanLin, EuclideanSpace.norm_sq_eq, div_pow,
    div_mul_eq_mul_div, hammingDist_eq_sum_ite]
  congr 1; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]; cases ω j <;> cases ω' j <;> simp

theorem isoPackingBeta_proj_norm_sq_le {n p q k ℓ r : ℕ} {X₀ : Matrix (Fin n) (Fin p) ℝ}
    {W₀ : Matrix (Fin n) (Fin q) ℝ} {DX : Matrix.CompactSVD n p k}
    {DW : Matrix.CompactSVD n q ℓ} {DΔ : Matrix.CompactSVD ℓ k r}
    (hDX : IsRankCompactSVD DX X₀) (hDW : IsRankCompactSVD DW W₀)
    (hDΔ : IsRankCompactSVD DΔ (oracleWeightedCorr DX DW)) (hr : 1 ≤ r) (h : ℝ)
    (ω : Fin r → Bool) :
    ‖(colProj W₀ * X₀).toEuclideanLin
        (isoPackingBeta DX DΔ ((oracleWeightedCorr DX DW).singularValue 0) h ω)‖ ^ 2 ≤
      h ^ 2 * (r : ℝ) := by
  set s₁ := (oracleWeightedCorr DX DW).singularValue 0
  have hs0 : DΔ.s ⟨0, hr⟩ = s₁ := hDΔ.s_eq_singularValue ⟨0, hr⟩
  have hs1_pos : 0 < s₁ := hs0 ▸ hDΔ.s_pos ⟨0, hr⟩
  rw [isoPackingBeta_def, proj_weightedDir_norm_sq_eq hDX hDW hDΔ, div_pow]
  have hsum : ∑ j : Fin r, (DΔ.s j * if ω j then 1 else 0) ^ 2 ≤ (r : ℝ) * s₁ ^ 2 := by
    calc ∑ j : Fin r, (DΔ.s j * if ω j then 1 else 0) ^ 2
        ≤ ∑ _j : Fin r, s₁ ^ 2 := Finset.sum_le_sum fun j _ ↦ by
          split_ifs
          · rw [mul_one]; exact pow_le_pow_left₀ (hDΔ.s_pos j).le
              (hs0 ▸ hDΔ.antitone_s (show (⟨0, hr⟩ : Fin r) ≤ j from Nat.zero_le j.1)) 2
          · rw [mul_zero, zero_pow two_ne_zero]; exact sq_nonneg s₁
      _ = (r : ℝ) * s₁ ^ 2 := by simp
  calc h ^ 2 / s₁ ^ 2 * ∑ j : Fin r, (DΔ.s j * if ω j then 1 else 0) ^ 2
      ≤ h ^ 2 / s₁ ^ 2 * ((r : ℝ) * s₁ ^ 2) :=
        mul_le_mul_of_nonneg_left hsum (div_nonneg (sq_nonneg h) (sq_nonneg s₁))
    _ = h ^ 2 * (r : ℝ) := by field_simp [hs1_pos.ne']

/-! ### 2. Minimax Constants, Parameter Spaces, and Core Scale Lower Bound -/

/-- Universal noise-threshold constant $c_1 = \frac{\log 2}{64} < \frac{1}{8}$ in the minimax
denominator $\sigma_1(\Delta_*)^2 - c_1 r_* \sigma_X^2$. -/
noncomputable def minimaxNoiseConst : ℝ := Real.log 2 / 64

theorem minimaxNoiseConst_def : minimaxNoiseConst = Real.log 2 / 64 := by rfl
theorem minimaxNoiseConst_pos : 0 < minimaxNoiseConst :=
  div_pos (Real.log_pos (by norm_num)) (by norm_num)
theorem minimaxNoiseConst_lt_one_eighth : minimaxNoiseConst < 1 / 8 := by
  rw [minimaxNoiseConst_def]; linarith [Real.log_two_lt_d9]

/-- Universal prefactor $c_{\mathrm{lb}} = \frac{\log 2}{256} > 0$ in Theorem 3. -/
noncomputable def minimaxLowerConst : ℝ := Real.log 2 / 256

theorem minimaxLowerConst_def : minimaxLowerConst = Real.log 2 / 256 := by rfl
theorem minimaxLowerConst_pos : 0 < minimaxLowerConst :=
  div_pos (Real.log_pos (by norm_num)) (by norm_num)

/-- Two-term minimax variance rate functional $\max\!\left(\frac{\sigma_\varepsilon^2 r_*}{s_1^2 -
c_1 r_* \sigma_X^2}, \frac{\sigma_\varepsilon^2 r_*}{s_1^2}\right)$ in Theorem 3. -/
noncomputable def minimaxRate (rStar : ℕ) (s₁ σ_ε σ_X : ℝ) : ℝ :=
  max ((σ_ε ^ 2 * (rStar : ℝ)) / (s₁ ^ 2 - minimaxNoiseConst * (rStar : ℝ) * σ_X ^ 2))
    ((σ_ε ^ 2 * (rStar : ℝ)) / s₁ ^ 2)

theorem minimaxRate_def (rStar : ℕ) (s₁ σ_ε σ_X : ℝ) :
    minimaxRate rStar s₁ σ_ε σ_X =
      max ((σ_ε ^ 2 * (rStar : ℝ)) / (s₁ ^ 2 - minimaxNoiseConst * (rStar : ℝ) * σ_X ^ 2))
        ((σ_ε ^ 2 * (rStar : ℝ)) / s₁ ^ 2) := by rfl

theorem minimaxRate_eq_left {rStar : ℕ} {s₁ σ_ε σ_X : ℝ}
    (hlow : minimaxNoiseConst * (rStar : ℝ) * σ_X ^ 2 < s₁ ^ 2) :
    minimaxRate rStar s₁ σ_ε σ_X =
      (σ_ε ^ 2 * (rStar : ℝ)) / (s₁ ^ 2 - minimaxNoiseConst * (rStar : ℝ) * σ_X ^ 2) := by
  rw [minimaxRate_def]
  have hnn : 0 ≤ minimaxNoiseConst * (rStar : ℝ) * σ_X ^ 2 :=
    mul_nonneg (mul_nonneg minimaxNoiseConst_pos.le (Nat.cast_nonneg _)) (sq_nonneg _)
  exact max_eq_left (div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr hlow) (by linarith))

/-- Rank-$k$ norm-bounded parameter space $\{(X, \beta) : \mathrm{rank}(X) \le k,\; \|\beta\|_2 \le
B\}$. -/
abbrev LowRankBoundedIVParam (n p k : ℕ) (B : ℝ) : Type :=
  {θ : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin p) // θ.1.rank ≤ k ∧ ‖θ.2‖ ≤ B}

/-- Norm-bounded parameter space $\{(X, \beta) : \|\beta\|_2 \le B\}$. -/
abbrev BoundedIVParam (n p : ℕ) (B : ℝ) : Type :=
  {θ : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin p) // ‖θ.2‖ ≤ B}

/-- Rank-$k$ unbounded-$\beta$ parameter space $\{(X, \beta) : \mathrm{rank}(X) \le k\}$. -/
abbrev LowRankIVParam (n p k : ℕ) : Type :=
  {θ : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin p) // θ.1.rank ≤ k}

private abbrev ColLowRankBoundedIVParam (n p q k : ℕ) (W₀ : Matrix (Fin n) (Fin q) ℝ) (B : ℝ) :
    Type :=
  {θ : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin p) //
    colProj W₀ * θ.1 = θ.1 ∧ θ.1.rank ≤ k ∧ ‖θ.2‖ ≤ B}

/-- Core scale-parameterized lower bound (handling all $r \ge 1$ via Gilbert-Varshamov + Fano for
$r \ge 8$ and two-point Le Cam for $1 \le r < 8$) simultaneously under both the exogenous law
(`exogenousGaussianIVKernel`) and the endogenous reduced-form law (`reducedFormGaussianIVKernel`)
by centering the adversary at $X^{(0)} = \mathrm{proj}_{W_0} X_0 \in \mathrm{Col}(W_0)$. -/
theorem minimax_lower_bound_of_scale {n p q k ℓ r : ℕ} {X₀ : Matrix (Fin n) (Fin p) ℝ}
    {W₀ : Matrix (Fin n) (Fin q) ℝ} {DX : Matrix.CompactSVD n p k}
    {DW : Matrix.CompactSVD n q ℓ} {DΔ : Matrix.CompactSVD ℓ k r}
    (hDX : IsRankCompactSVD DX X₀) (hDW : IsRankCompactSVD DW W₀)
    (hDΔ : IsRankCompactSVD DΔ (oracleWeightedCorr DX DW)) (hr : 1 ≤ r)
    {σ_ε σ_X σ_W B u : ℝ} (hε : 0 < σ_ε) (hX : 0 < σ_X) (hW : 0 < σ_W) (hB : 0 ≤ B)
    (hu : 0 ≤ u) (huB : u ≤ B ^ 2)
    (hscale : u * ((oracleWeightedCorr DX DW).singularValue 0 ^ 2 -
        minimaxNoiseConst * (r : ℝ) * σ_X ^ 2) ≤ 8 * minimaxNoiseConst * σ_ε ^ 2 * (r : ℝ)) :
    ENNReal.ofReal (u / 32) ≤
      minimaxRisk (sqEuclideanLoss fun θ : LowRankBoundedIVParam n p k B ↦ θ.1.2)
        ((exogenousGaussianIVKernel W₀ σ_ε σ_X σ_W).comap
          Subtype.val measurable_subtype_coe) ∧
    ENNReal.ofReal (u / 32) ≤
      minimaxRisk (sqEuclideanLoss fun θ : LowRankBoundedIVParam n p k B ↦ θ.1.2)
        ((reducedFormGaussianIVKernel W₀ σ_ε σ_X σ_W).comap
          Subtype.val measurable_subtype_coe) := by
  classical
  let X_par : Matrix (Fin n) (Fin p) ℝ := colProj W₀ * X₀
  have hcol0 : colProj W₀ * X_par = X_par := by
    dsimp [X_par]; rw [← Matrix.mul_assoc, colProj_mul_colProj]
  let DX_par : Matrix.CompactSVD n p r :=
    { U := DW.U * DΔ.U, s := DΔ.s, V := DX.V * DΔ.V }
  have hDX_par : IsRankCompactSVD DX_par X_par := isRankCompactSVD_iff.mpr
    ⟨(Matrix.CompactSVD.isCompactSVD_def DX_par X_par).mpr
      ⟨isOrthonormalCols_mul hDW.isOrthonormalCols_U hDΔ.isOrthonormalCols_U,
       isOrthonormalCols_mul hDX.isOrthonormalCols_V hDΔ.isOrthonormalCols_V,
       fun i ↦ (hDΔ.s_pos i).le, colProj_mul_eq_oracle_svd hDX hDW hDΔ⟩,
     hDΔ.antitone_s, hDΔ.s_pos⟩
  have hr_le_k : r ≤ k := by
    rw [← hDΔ.rank_eq]; simpa using (oracleWeightedCorr DX DW).rank_le_width
  let K : Kernel (ColLowRankBoundedIVParam n p q k W₀ B) (ObsIdx n p q → ℝ) :=
    (reducedFormGaussianIVKernel W₀ σ_ε σ_X σ_W).comap Subtype.val measurable_subtype_coe
  have hK_eq_exog : K =
      (exogenousGaussianIVKernel W₀ σ_ε σ_X σ_W).comap Subtype.val measurable_subtype_coe :=
    Kernel.ext fun θ ↦ by
      simp [K, reducedFormGaussianIVMeasure_eq_exogenous_of_colProj_mul_eq θ.2.1]
  suffices hsub : ENNReal.ofReal (u / 32) ≤
      minimaxRisk (sqEuclideanLoss fun θ : ColLowRankBoundedIVParam n p q k W₀ B ↦ θ.1.2) K by
    have hred := hsub.trans (minimaxRisk_comap_subtype_le _ Prod.snd fun _ h ↦ h.2)
    rw [hK_eq_exog] at hsub
    exact ⟨hsub.trans (minimaxRisk_comap_subtype_le _ Prod.snd fun _ h ↦ h.2), hred⟩
  by_cases hu0 : u = 0
  · subst hu0; simp
  have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
  set s₁ := (oracleWeightedCorr DX DW).singularValue 0
  have hs0 : DΔ.s ⟨0, hr⟩ = s₁ := hDΔ.s_eq_singularValue ⟨0, hr⟩
  have hs1_pos : 0 < s₁ := hs0 ▸ hDΔ.s_pos ⟨0, hr⟩
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr
  have hK_apply : ∀ θ : ColLowRankBoundedIVParam n p q k W₀ B,
      K θ = reducedFormGaussianIVMeasure θ.1.1 W₀ θ.1.2 σ_ε σ_X σ_W := fun θ ↦ by simp [K]
  have hkl_target : (1 / 2) * (u * s₁ ^ 2 / (σ_ε ^ 2 + σ_X ^ 2 * (u / 8))) ≤
      4 * minimaxNoiseConst * (r : ℝ) := by
    rw [one_div, inv_mul_eq_div, div_div, div_le_iff₀ (by positivity)]; linarith
  let θ₀ : ColLowRankBoundedIVParam n p q k W₀ B :=
    ⟨(X_par, 0), hcol0, hDX_par.rank_eq.trans_le hr_le_k, by simpa using hB⟩
  have hK0 : K θ₀ = gaussianIVMeasure X_par W₀ 0 σ_ε σ_X σ_W := by
    rw [hK_apply]; simp [θ₀, reducedFormGaussianIVMeasure_def]
  by_cases hr8 : 8 ≤ r
  · obtain ⟨M, hzero_mem, hM2, -, hM_sep, hM_card, -⟩ := exists_gilbertVarshamov_hypercube hr
    let h : ℝ := s₁ * Real.sqrt (u / r)
    have hh_sq : h ^ 2 * (r : ℝ) = u * s₁ ^ 2 := by
      dsimp [h]; rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp [hr_pos.ne']
    let emb : (Fin r → Bool) → ColLowRankBoundedIVParam n p q k W₀ B := fun ω ↦
      ⟨(klOptCovariate X_par W₀ (isoPackingBeta DX DΔ s₁ h ω) σ_ε σ_X,
          isoPackingBeta DX DΔ s₁ h ω),
        colProj_mul_klOptCovariate_eq hcol0 _ σ_ε σ_X,
        by
          have hmem : isoPackingBeta DX DΔ s₁ h ω = DX_par.V.toEuclideanLin
              ((h / s₁) • WithLp.toLp 2 fun j : Fin r ↦ if ω j then 1 else 0) := by
            rw [isoPackingBeta_def, map_smul]
          rw [hmem]
          exact (klOptCovariate_rank_le_of_mem_col_V hDX_par W₀ σ_ε σ_X).trans hr_le_k,
        by
          have hnsq := isoPackingBeta_norm_sq_le hDX hDΔ s₁ h ω
          rw [hh_sq, mul_div_cancel_right₀ _ (sq_pos_of_pos hs1_pos).ne'] at hnsq
          exact nonneg_le_nonneg_of_sq_le_sq hB (by simpa only [sq] using hnsq.trans huB)⟩
    have hinj : Set.InjOn emb M := fun ω₁ hω₁ ω₂ hω₂ heq ↦ by
      by_contra hne
      have hβeq : isoPackingBeta DX DΔ s₁ h ω₁ = isoPackingBeta DX DΔ s₁ h ω₂ :=
        congrArg (fun z : ColLowRankBoundedIVParam n p q k W₀ B ↦ z.1.2) heq
      have hsep := isoPackingBeta_sep_eq hDX hDΔ s₁ h ω₁ ω₂
      rw [hβeq, sub_self, norm_zero, zero_pow two_ne_zero] at hsep
      have hhd : (0 : ℝ) < hammingDist ω₁ ω₂ := by linarith [hM_sep ω₁ hω₁ ω₂ hω₂ hne]
      have hh2_pos : 0 < h ^ 2 := by nlinarith [hh_sq, sq_pos_of_pos hs1_pos]
      linarith [div_pos (mul_pos hh2_pos hhd) (sq_pos_of_pos hs1_pos)]
    let M' : Finset (ColLowRankBoundedIVParam n p q k W₀ B) := M.image emb
    have hM'_card : M'.card = M.card := Finset.card_image_of_injOn hinj
    let d : ℝ := Real.sqrt (u / 8)
    have hd_sq : d ^ 2 = u / 8 := Real.sq_sqrt (by positivity)
    have hsep' : ∀ x ∈ M', ∀ y ∈ M', x ≠ y → d ^ 2 ≤ ‖x.1.2 - y.1.2‖ ^ 2 := by
      intro x hx y hy hxy
      obtain ⟨ω₁, hω₁, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨ω₂, hω₂, rfl⟩ := Finset.mem_image.mp hy
      have hne : ω₁ ≠ ω₂ := fun h ↦ hxy (h ▸ rfl)
      rw [hd_sq]; dsimp [emb]; rw [isoPackingBeta_sep_eq hDX hDΔ s₁ h ω₁ ω₂]
      calc u / 8 = (u * s₁ ^ 2 / (r : ℝ)) * ((r : ℝ) / 8) / s₁ ^ 2 := by
            field_simp [hr_pos.ne', hs1_pos.ne']
        _ = h ^ 2 * ((r : ℝ) / 8) / s₁ ^ 2 := by
            rw [← hh_sq, mul_div_cancel_right₀ _ hr_pos.ne']
        _ ≤ h ^ 2 * (hammingDist ω₁ ω₂ : ℝ) / s₁ ^ 2 := div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hM_sep ω₁ hω₁ ω₂ hω₂ hne) (sq_nonneg h)) (sq_nonneg s₁)
    set α : ℝ := 4 * minimaxNoiseConst * (r : ℝ)
    have hα_nn : 0 ≤ α := mul_nonneg (mul_nonneg (by norm_num) minimaxNoiseConst_pos.le) hr_pos.le
    have hkl' : ∀ x ∈ M', klDiv (K x) (K θ₀) ≤ ENNReal.ofReal α := by
      intro x hx; obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hx
      have hfin : klDiv (K (emb ω)) (K θ₀) ≠ ⊤ := by
        rw [hK_apply, hK0, reducedFormGaussianIVMeasure_def]
        exact klDiv_gaussianIVMeasure_ne_top _ _ _ _ _ _ hε hX hW
      rw [← ENNReal.ofReal_toReal hfin]; refine ENNReal.ofReal_le_ofReal ?_
      by_cases hω0 : ω = fun _ ↦ false
      · have hemb0 : emb ω = θ₀ := by
          subst hω0; apply Subtype.ext; apply Prod.ext
          · simp [emb, θ₀, klOptCovariate_def, klOptSignal_def]
          · simp [emb, θ₀]
        rw [hemb0, klDiv_self, ENNReal.toReal_zero]; exact hα_nn
      · rw [hK_apply, hK0]; dsimp [emb]
        rw [(toReal_klDiv_klOptCovariate_eq_and_le X_par X_par W₀ _ hε hX hW).1, hcol0]
        have hproj := isoPackingBeta_proj_norm_sq_le hDX hDW hDΔ hr h ω
        rw [hh_sq] at hproj
        have hnorm_ge : u / 8 ≤ ‖isoPackingBeta DX DΔ s₁ h ω‖ ^ 2 := by
          simpa [hd_sq, emb] using hsep' (emb ω) (Finset.mem_image_of_mem emb hω)
            (emb (fun _ ↦ false)) (Finset.mem_image_of_mem emb hzero_mem)
            (fun heq ↦ hω0 (hinj hω hzero_mem heq))
        refine (mul_le_mul_of_nonneg_left ?_ (by positivity)).trans hkl_target
        exact div_le_div₀ (by positivity) hproj (by positivity) (by nlinarith [sq_pos_of_pos hX])
    have hfano := fano_hilbert_sq_minimax_lower_bound (P := K)
      (β := fun θ : ColLowRankBoundedIVParam n p q k W₀ B ↦ θ.1.2) (M := M')
      (hM'_card ▸ hM2) hsep' hα_nn θ₀ hkl'
    have hlogM : 3 * (r : ℝ) / 8 * Real.log 2 ≤ Real.log M'.card := by
      rw [hM'_card]; have hlog := Real.log_le_log (by positivity) hM_card
      rwa [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog
    have hr8_real : (8 : ℝ) ≤ r := by exact_mod_cast hr8
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog_pos : 0 < Real.log M'.card := by nlinarith
    have hratio_le : (α + Real.log 2) / Real.log M'.card ≤ 1 / 2 := by
      rw [div_le_iff₀ hlog_pos]; dsimp [α]; rw [minimaxNoiseConst_def]; nlinarith
    refine (ENNReal.ofReal_le_ofReal ?_).trans hfano
    have hmax_ge : (1 / 2 : ℝ) ≤ max (1 - (α + Real.log 2) / Real.log M'.card) 0 :=
      (by linarith : (1 / 2 : ℝ) ≤ 1 - (α + Real.log 2) / Real.log M'.card).trans (le_max_left _ _)
    rw [hd_sq]; nlinarith
  · have hr_lt8 : (r : ℝ) < 8 := by exact_mod_cast (Nat.lt_of_not_ge hr8)
    have hVR := isOrthonormalCols_mul hDX.isOrthonormalCols_V hDΔ.isOrthonormalCols_V
    have hUQ := isOrthonormalCols_mul hDW.isOrthonormalCols_U hDΔ.isOrthonormalCols_U
    let e₀ : EuclideanSpace ℝ (Fin r) := EuclideanSpace.single ⟨0, hr⟩ 1
    let β₁ : EuclideanSpace ℝ (Fin p) := Real.sqrt u • (DX.V * DΔ.V).toEuclideanLin e₀
    have hβ1_norm_sq : ‖β₁‖ ^ 2 = u := by
      dsimp [β₁]
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hu, hVR.norm_toEuclideanLin]
      simp [e₀]
    have hβ1_le_B : ‖β₁‖ ≤ B :=
      nonneg_le_nonneg_of_sq_le_sq hB (by simpa only [sq] using hβ1_norm_sq.trans_le huB)
    let θ₁ : ColLowRankBoundedIVParam n p q k W₀ B :=
      ⟨(klOptCovariate X_par W₀ β₁ σ_ε σ_X, β₁), colProj_mul_klOptCovariate_eq hcol0 _ σ_ε σ_X,
        by
          have hmem : β₁ = DX_par.V.toEuclideanLin (Real.sqrt u • e₀) := by
            dsimp [β₁, DX_par]; rw [map_smul]
          rw [hmem]
          exact (klOptCovariate_rank_le_of_mem_col_V hDX_par W₀ σ_ε σ_X).trans hr_le_k,
        hβ1_le_B⟩
    have hsep_lc : IsLossSeparated
        (sqEuclideanLoss fun θ : ColLowRankBoundedIVParam n p q k W₀ B ↦ θ.1.2)
        (ENNReal.ofReal (u / 4)) θ₁ θ₀ := by
      rw [isLossSeparated_iff]; intro y
      simp only [sqEuclideanLoss_apply, θ₀, sub_zero, ← ENNReal.ofReal_max]
      refine ENNReal.ofReal_le_ofReal ?_
      have htri : Real.sqrt u ≤ ‖y - β₁‖ + ‖y‖ := by
        have h1 : ‖β₁‖ ≤ ‖y - β₁‖ + ‖y‖ := by
          calc ‖β₁‖ = ‖y - (y - β₁)‖ := by abel_nf
            _ ≤ ‖y‖ + ‖y - β₁‖ := norm_sub_le y (y - β₁)
            _ = ‖y - β₁‖ + ‖y‖ := add_comm _ _
        have hsqrt : ‖β₁‖ = Real.sqrt u := by rw [← hβ1_norm_sq, Real.sqrt_sq (norm_nonneg _)]
        linarith
      rcases le_total ‖y - β₁‖ ‖y‖ with hle | hle
      · refine (?_ : u / 4 ≤ ‖y‖ ^ 2).trans (le_max_right _ _)
        have hsq := pow_le_pow_left₀ (by positivity) (by linarith : Real.sqrt u / 2 ≤ ‖y‖) 2
        rwa [div_pow, Real.sq_sqrt hu, show (2 : ℝ) ^ 2 = 4 by norm_num] at hsq
      · refine (?_ : u / 4 ≤ ‖y - β₁‖ ^ 2).trans (le_max_left _ _)
        have hsq := pow_le_pow_left₀ (by positivity) (by linarith : Real.sqrt u / 2 ≤ ‖y - β₁‖) 2
        rwa [div_pow, Real.sq_sqrt hu, show (2 : ℝ) ^ 2 = 4 by norm_num] at hsq
    have hproj1 : ‖(colProj W₀ * X₀).toEuclideanLin β₁‖ ^ 2 = u * s₁ ^ 2 := by
      dsimp [β₁]; rw [colProj_mul_eq_oracle_svd hDX hDW hDΔ, map_smul, ← mul_toEuclideanLin_eq]
      have hcancel : ((DW.U * DΔ.U) * Matrix.diagonal DΔ.s * (DX.V * DΔ.V)ᵀ) * (DX.V * DΔ.V) =
          (DW.U * DΔ.U) * Matrix.diagonal DΔ.s := by
        rw [Matrix.mul_assoc, Matrix.isOrthonormalCols_iff.mp hVR, Matrix.mul_one]
      rw [hcancel, mul_toEuclideanLin_eq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt hu, hUQ.norm_toEuclideanLin, EuclideanSpace.norm_sq_eq]
      congr 1; rw [Fintype.sum_eq_single ⟨0, hr⟩]
      · have hc := Matrix.mulVec_diagonal DΔ.s e₀.ofLp ⟨0, hr⟩
        change ‖(Matrix.diagonal DΔ.s *ᵥ e₀.ofLp) ⟨0, hr⟩‖ ^ 2 = _; rw [hc, hs0]; simp [e₀]
      · intro j hj; have hc := Matrix.mulVec_diagonal DΔ.s e₀.ofLp j
        change ‖(Matrix.diagonal DΔ.s *ᵥ e₀.ofLp) j‖ ^ 2 = 0; rw [hc]; simp [e₀, hj]
    have hkl1 : klDiv (K θ₁) (K θ₀) ≤ ENNReal.ofReal (1 / 2) := by
      have hfin : klDiv (K θ₁) (K θ₀) ≠ ⊤ := by
        rw [hK_apply, hK0, reducedFormGaussianIVMeasure_def]
        exact klDiv_gaussianIVMeasure_ne_top _ _ _ _ _ _ hε hX hW
      rw [← ENNReal.ofReal_toReal hfin]; refine ENNReal.ofReal_le_ofReal ?_
      rw [hK_apply, hK0]; dsimp [θ₁]
      rw [(toReal_klDiv_klOptCovariate_eq_and_le X_par X_par W₀ _ hε hX hW).1, hcol0, hproj1,
        hβ1_norm_sq]
      have hle1 : (1 / 2) * (u * s₁ ^ 2 / (σ_ε ^ 2 + σ_X ^ 2 * u)) ≤
          (1 / 2) * (u * s₁ ^ 2 / (σ_ε ^ 2 + σ_X ^ 2 * (u / 8))) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left (by positivity) (by positivity)
            (by nlinarith [sq_pos_of_pos hX])) (by positivity)
      have hlt_half : 4 * minimaxNoiseConst * (r : ℝ) ≤ 1 / 2 := by
        rw [minimaxNoiseConst_def]; nlinarith [Real.log_two_lt_d9]
      exact hle1.trans (hkl_target.trans hlt_half)
    have hlc := le_cam_minimaxRisk_lower_bound_of_klDiv_le (P := K)
      (ℓ := sqEuclideanLoss fun θ : ColLowRankBoundedIVParam n p q k W₀ B ↦ θ.1.2)
      (by positivity : 0 ≤ u / 4) hsep_lc (measurable_sqEuclideanLoss _ θ₁)
      (by positivity : (0 : ℝ) ≤ 1 / 2) hkl1
    have hsqrt_quarter : Real.sqrt ((1 / 2 : ℝ) / 2) = 1 / 2 := by
      rw [show (1 / 2 : ℝ) / 2 = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt_quarter] at hlc
    refine (ENNReal.ofReal_le_ofReal ?_).trans hlc
    have : max (1 - (1 / 2 : ℝ)) 0 = 1 / 2 := by norm_num
    rw [this]; linarith

end Papers.arxiv_2512_22697
