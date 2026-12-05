module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruiming Guo, Ayush Bhandari, "USF Spectral
   Estimation: Prevalence of Gaussian Cramér-Rao Bounds Despite Modulo Folding",
   arXiv:2505.03098 (v1), https://arxiv.org/abs/2505.03098. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_03098.ConventionalCRB
public import Papers.arxiv_2505_03098.FisherMatrix
public import Papers.arxiv_2505_03098.HybridNoise
public import Papers.arxiv_2505_03098.ModuloFolding

/-!
# Asymptotic USF Cramér-Rao Bounds (Theorem 1) and Section IV Witnesses

Formalizes Theorem 1 (`\label{thm:2}`, `\eqref{eq:CRB}`), asymptotic ratios against the finite-`N`
conventional Gaussian Cramér-Rao bounds (`ConventionalCRB`), oversampling bridges, multi-sinusoid
scaling `\gamma_k`, and Section IV joint non-vacuity witnesses of `arXiv:2505.03098v1`.
-/

@[expose] public section

namespace Papers.arxiv_2505_03098

open scoped BigOperators Matrix fwdDiff
open Filter Asymptotics

/-! ## Section 1: USF CRB Matrix and Normalized Limits (`N` and `N - 1`) -/

/-- Peak Signal-to-Noise Ratio `\mathsf{PSNR} = a_1^2 / \sigma^2` (line 518). -/
noncomputable def psnr (a₁ σ : ℝ) : ℝ :=
  a₁ ^ 2 / σ ^ 2

/-- Whenever `\sin(\omega_1 T) \ne 0`, `\gamma = (1 - \cos(\omega_1 T))^{-1} > 0`. -/
theorem usfGamma_pos {ω₁ T : ℝ} (hω : Real.sin (ω₁ * T) ≠ 0) :
    0 < usfGamma ω₁ T := by
  rw [usfGamma_def]
  refine inv_pos.mpr (sub_pos.mpr ?_)
  refine lt_of_le_of_ne (Real.cos_le_one (ω₁ * T)) fun hcos ↦ hω ?_
  have hsq := Real.sin_sq_add_cos_sq (ω₁ * T)
  rw [hcos, one_pow] at hsq
  exact sq_eq_zero_iff.mp (by linarith)

/-- `\gamma^{-1} = 1 - \cos(\omega_1 T) > 0` whenever `\sin(\omega_1 T) \ne 0`. -/
theorem usfGamma_inv_pos {ω₁ T : ℝ} (hω : Real.sin (ω₁ * T) ≠ 0) :
    0 < (usfGamma ω₁ T)⁻¹ :=
  inv_pos.mpr (usfGamma_pos hω)

/-- The `3 × 3` USF Cramér-Rao lower bound matrix `2\sigma^2 \mathbf{R}(N)^{-1}` (line 646). -/
noncomputable def usfCRBMatrix (a₁ ω₁ φ₁ T σ : ℝ) (N : ℕ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (2 * σ ^ 2) • (gramMatrixR a₁ ω₁ φ₁ T N)⁻¹

/-- Identity `(\mathbf{I}(\underline{\theta}))^{-1} = 2\sigma^2 \mathbf{R}(N)^{-1}` (line 646). -/
theorem usfFisherMatrix_inv_eq_usfCRBMatrix (a₁ ω₁ φ₁ T σ : ℝ) (hσ : σ ≠ 0) (N : ℕ) :
    (usfFisherMatrix a₁ ω₁ φ₁ T σ N)⁻¹ = usfCRBMatrix a₁ ω₁ φ₁ T σ N := by
  rw [usfFisherMatrix_def, usfCRBMatrix]
  ext i j
  simp only [Matrix.inv_def, Matrix.det_smul, Matrix.adjugate_smul, Fintype.card_fin,
    Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  norm_num; field_simp [hσ]

/-- USF Cramér-Rao bound `\texttt{CRB}_\lambda(a_1)` for amplitude `a₁` (lines 508, 650). -/
noncomputable def usfCRB_a₁ (a₁ ω₁ φ₁ T σ : ℝ) (N : ℕ) : ℝ :=
  usfCRBMatrix a₁ ω₁ φ₁ T σ N 0 0

/-- USF Cramér-Rao bound `\texttt{CRB}_\lambda(\omega_1)` for continuous frequency `ω₁`
(line 651). -/
noncomputable def usfCRB_ω₁ (a₁ ω₁ φ₁ T σ : ℝ) (N : ℕ) : ℝ :=
  usfCRBMatrix a₁ ω₁ φ₁ T σ N 1 1

/-- USF Cramér-Rao bound `\texttt{CRB}_\lambda(\omega_1 T) = T^2 \texttt{CRB}_\lambda(\omega_1)`
(line 509). -/
noncomputable def usfCRB_ω₁T (a₁ ω₁ φ₁ T σ : ℝ) (N : ℕ) : ℝ :=
  T ^ 2 * usfCRB_ω₁ a₁ ω₁ φ₁ T σ N

/-- USF Cramér-Rao bound `\texttt{CRB}_\lambda(\varphi_1)` for phase `φ₁` (lines 510, 652). -/
noncomputable def usfCRB_φ₁ (a₁ ω₁ φ₁ T σ : ℝ) (N : ℕ) : ℝ :=
  usfCRBMatrix a₁ ω₁ φ₁ T σ N 2 2

/-- Cofactor-over-determinant formula for `\texttt{CRB}_\lambda(a_1)` (lines 650, 654). -/
theorem usfCRB_a₁_eq_adjugate_div_det (a₁ ω₁ φ₁ T σ : ℝ) (N : ℕ) :
    usfCRB_a₁ a₁ ω₁ φ₁ T σ N =
      2 * σ ^ 2 * (gramMatrixR a₁ ω₁ φ₁ T N).adjugate 0 0 / (gramMatrixR a₁ ω₁ φ₁ T N).det := by
  simp only [usfCRB_a₁, usfCRBMatrix, Matrix.smul_apply, Matrix.inv_def, Ring.inverse_eq_inv',
    smul_eq_mul]; ring

/-- Cofactor-over-determinant formula for `\texttt{CRB}_\lambda(\omega_1)` (lines 651, 655). -/
theorem usfCRB_ω₁_eq_adjugate_div_det (a₁ ω₁ φ₁ T σ : ℝ) (N : ℕ) :
    usfCRB_ω₁ a₁ ω₁ φ₁ T σ N =
      2 * σ ^ 2 * (gramMatrixR a₁ ω₁ φ₁ T N).adjugate 1 1 / (gramMatrixR a₁ ω₁ φ₁ T N).det := by
  simp only [usfCRB_ω₁, usfCRBMatrix, Matrix.smul_apply, Matrix.inv_def, Ring.inverse_eq_inv',
    smul_eq_mul]; ring

/-- Cofactor-over-determinant formula for `\texttt{CRB}_\lambda(\varphi_1)` (lines 652, 656). -/
theorem usfCRB_φ₁_eq_adjugate_div_det (a₁ ω₁ φ₁ T σ : ℝ) (N : ℕ) :
    usfCRB_φ₁ a₁ ω₁ φ₁ T σ N =
      2 * σ ^ 2 * (gramMatrixR a₁ ω₁ φ₁ T N).adjugate 2 2 / (gramMatrixR a₁ ω₁ φ₁ T N).det := by
  simp only [usfCRB_φ₁, usfCRBMatrix, Matrix.smul_apply, Matrix.inv_def, Ring.inverse_eq_inv',
    smul_eq_mul]; ring

private lemma tendsto_usfCRB_diag_scaled (idx : ℕ → ℕ) (i : Fin 3) (k p : ℕ)
    (a₁ ω₁ φ₁ T σ c_adj c_lim : ℝ)
    (ha₁ : a₁ ≠ 0) (hT : T ≠ 0) (hω : Real.sin (ω₁ * T) ≠ 0) (hk : p + k = 5)
    (hadj : Filter.Tendsto
      (fun N : ℕ ↦ (gramMatrixR a₁ ω₁ φ₁ T (idx N)).adjugate i i / (N : ℝ) ^ p)
      Filter.atTop (nhds c_adj))
    (hdet : Filter.Tendsto
      (fun N : ℕ ↦ (gramMatrixR a₁ ω₁ φ₁ T (idx N)).det / (N : ℝ) ^ 5)
      Filter.atTop (nhds ((usfGamma ω₁ T)⁻¹ ^ 3 * a₁ ^ 4 * T ^ 2 / 12)))
    (hval : 2 * σ ^ 2 * (c_adj / ((usfGamma ω₁ T)⁻¹ ^ 3 * a₁ ^ 4 * T ^ 2 / 12)) = c_lim) :
    Filter.Tendsto
      (fun N : ℕ ↦ (N : ℝ) ^ k *
        (2 * σ ^ 2 * (gramMatrixR a₁ ω₁ φ₁ T (idx N)).adjugate i i /
          (gramMatrixR a₁ ω₁ φ₁ T (idx N)).det))
      Filter.atTop (nhds c_lim) := by
  have hγ_ne : (usfGamma ω₁ T)⁻¹ ≠ 0 := (usfGamma_inv_pos hω).ne'
  have hdet_ne : (usfGamma ω₁ T)⁻¹ ^ 3 * a₁ ^ 4 * T ^ 2 / 12 ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hγ_ne) (pow_ne_zero 4 ha₁))
      (pow_ne_zero 2 hT)) (by norm_num)
  refine tendsto_congr_of_cast_ne_zero ((hadj.div hdet hdet_ne).const_mul (2 * σ ^ 2)) hval
    fun N hN0 ↦ ?_
  dsimp only [Pi.div_apply]
  have hp : (N : ℝ) ^ p ≠ 0 := pow_ne_zero p hN0
  have hpow : (N : ℝ) ^ p * (N : ℝ) ^ k = (N : ℝ) ^ 5 := by rw [← pow_add, hk]
  rw [div_div_div_eq, ← mul_div_assoc, ← mul_div_assoc]
  calc 2 * σ ^ 2 * ((gramMatrixR a₁ ω₁ φ₁ T (idx N)).adjugate i i * (N : ℝ) ^ 5) /
        ((N : ℝ) ^ p * (gramMatrixR a₁ ω₁ φ₁ T (idx N)).det)
      = ((N : ℝ) ^ k * (2 * σ ^ 2 * (gramMatrixR a₁ ω₁ φ₁ T (idx N)).adjugate i i)) *
          (N : ℝ) ^ p / ((gramMatrixR a₁ ω₁ φ₁ T (idx N)).det * (N : ℝ) ^ p) := by
        rw [← hpow]; ring
    _ = _ := mul_div_mul_right _ _ hp

/-- Normalized amplitude CRB limit:
`\lim_{N \to \infty} N \cdot \texttt{CRB}_\lambda(a_1) = \frac{2\gamma}{\mathsf{PSNR}} a_1^2`. -/
theorem tendsto_mul_usfCRB_a₁ (a₁ ω₁ φ₁ T σ : ℝ)
    (ha₁ : a₁ ≠ 0) (hT : T ≠ 0) (hσ : σ ≠ 0) (hω : Real.sin (ω₁ * T) ≠ 0) :
    Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) * usfCRB_a₁ a₁ ω₁ φ₁ T σ N)
      Filter.atTop (nhds ((2 * usfGamma ω₁ T / psnr a₁ σ) * a₁ ^ 2)) := by
  have hγ_ne : (usfGamma ω₁ T)⁻¹ ≠ 0 := (usfGamma_inv_pos hω).ne'
  simpa only [pow_one, ← usfCRB_a₁_eq_adjugate_div_det] using
    tendsto_usfCRB_diag_scaled (fun N ↦ N) 0 1 4 a₁ ω₁ φ₁ T σ _ _ ha₁ hT hω rfl
      (tendsto_adjugate_gramMatrixR_0_0_div a₁ ω₁ φ₁ T hω)
      (tendsto_det_gramMatrixR_div a₁ ω₁ φ₁ T hω)
      (by unfold psnr; field_simp [hγ_ne, ha₁, hT, hσ])

/-- Normalized continuous-frequency CRB limit:
`\lim_{N \to \infty} N^3 \cdot \texttt{CRB}_\lambda(\omega_1) =
\frac{2\gamma}{\mathsf{PSNR}} \frac{12}{T^2}`. -/
theorem tendsto_cube_mul_usfCRB_ω₁ (a₁ ω₁ φ₁ T σ : ℝ)
    (ha₁ : a₁ ≠ 0) (hT : T ≠ 0) (hσ : σ ≠ 0) (hω : Real.sin (ω₁ * T) ≠ 0) :
    Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) ^ 3 * usfCRB_ω₁ a₁ ω₁ φ₁ T σ N)
      Filter.atTop (nhds ((2 * usfGamma ω₁ T / psnr a₁ σ) * (12 / T ^ 2))) := by
  have hγ_ne : (usfGamma ω₁ T)⁻¹ ≠ 0 := (usfGamma_inv_pos hω).ne'
  simpa only [← usfCRB_ω₁_eq_adjugate_div_det] using
    tendsto_usfCRB_diag_scaled (fun N ↦ N) 1 3 2 a₁ ω₁ φ₁ T σ _ _ ha₁ hT hω rfl
      (tendsto_adjugate_gramMatrixR_1_1_div a₁ ω₁ φ₁ T hω)
      (tendsto_det_gramMatrixR_div a₁ ω₁ φ₁ T hω)
      (by unfold psnr; field_simp [hγ_ne, ha₁, hT, hσ])

/-- Normalized discrete-frequency CRB limit:
`\lim_{N \to \infty} N^3 \cdot \texttt{CRB}_\lambda(\omega_1 T) =
\frac{2\gamma}{\mathsf{PSNR}} (\sqrt{12})^2`. -/
theorem tendsto_cube_mul_usfCRB_ω₁T (a₁ ω₁ φ₁ T σ : ℝ)
    (ha₁ : a₁ ≠ 0) (hT : T ≠ 0) (hσ : σ ≠ 0) (hω : Real.sin (ω₁ * T) ≠ 0) :
    Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) ^ 3 * usfCRB_ω₁T a₁ ω₁ φ₁ T σ N)
      Filter.atTop (nhds ((2 * usfGamma ω₁ T / psnr a₁ σ) * (Real.sqrt 12) ^ 2)) := by
  have h1 := (tendsto_cube_mul_usfCRB_ω₁ a₁ ω₁ φ₁ T σ ha₁ hT hσ hω).const_mul (T ^ 2)
  have hval : T ^ 2 * ((2 * usfGamma ω₁ T / psnr a₁ σ) * (12 / T ^ 2)) =
      (2 * usfGamma ω₁ T / psnr a₁ σ) * (Real.sqrt 12) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num)]; field_simp [hT]
  rw [hval] at h1
  exact h1.congr fun N ↦ by unfold usfCRB_ω₁T; ring

/-- Normalized phase CRB limit:
`\lim_{N \to \infty} N \cdot \texttt{CRB}_\lambda(\varphi_1) = \frac{2\gamma}{\mathsf{PSNR}} 2^2`.
-/
theorem tendsto_mul_usfCRB_φ₁ (a₁ ω₁ φ₁ T σ : ℝ)
    (ha₁ : a₁ ≠ 0) (hT : T ≠ 0) (hσ : σ ≠ 0) (hω : Real.sin (ω₁ * T) ≠ 0) :
    Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) * usfCRB_φ₁ a₁ ω₁ φ₁ T σ N)
      Filter.atTop (nhds ((2 * usfGamma ω₁ T / psnr a₁ σ) * 2 ^ 2)) := by
  have hγ_ne : (usfGamma ω₁ T)⁻¹ ≠ 0 := (usfGamma_inv_pos hω).ne'
  simpa only [pow_one, ← usfCRB_φ₁_eq_adjugate_div_det] using
    tendsto_usfCRB_diag_scaled (fun N ↦ N) 2 1 4 a₁ ω₁ φ₁ T σ _ _ ha₁ hT hω rfl
      (tendsto_adjugate_gramMatrixR_2_2_div a₁ ω₁ φ₁ T hω)
      (tendsto_det_gramMatrixR_div a₁ ω₁ φ₁ T hω)
      (by unfold psnr; field_simp [hγ_ne, ha₁, hT, hσ]; ring)

/-- Differenced-sample (`N - 1`) normalized amplitude CRB limit (line 591). -/
theorem tendsto_mul_usfCRB_a₁_sub_one (a₁ ω₁ φ₁ T σ : ℝ)
    (ha₁ : a₁ ≠ 0) (hT : T ≠ 0) (hσ : σ ≠ 0) (hω : Real.sin (ω₁ * T) ≠ 0) :
    Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) * usfCRB_a₁ a₁ ω₁ φ₁ T σ (N - 1))
      Filter.atTop (nhds ((2 * usfGamma ω₁ T / psnr a₁ σ) * a₁ ^ 2)) := by
  have hγ_ne : (usfGamma ω₁ T)⁻¹ ≠ 0 := (usfGamma_inv_pos hω).ne'
  simpa only [pow_one, ← usfCRB_a₁_eq_adjugate_div_det] using
    tendsto_usfCRB_diag_scaled (· - 1) 0 1 4 a₁ ω₁ φ₁ T σ _ _ ha₁ hT hω rfl
      (tendsto_adjugate_gramMatrixR_0_0_sub_one_div a₁ ω₁ φ₁ T hω)
      (tendsto_det_gramMatrixR_sub_one_div a₁ ω₁ φ₁ T hω)
      (by unfold psnr; field_simp [hγ_ne, ha₁, hT, hσ])

/-- Differenced-sample (`N - 1`) normalized continuous-frequency CRB limit (line 591). -/
theorem tendsto_cube_mul_usfCRB_ω₁_sub_one (a₁ ω₁ φ₁ T σ : ℝ)
    (ha₁ : a₁ ≠ 0) (hT : T ≠ 0) (hσ : σ ≠ 0) (hω : Real.sin (ω₁ * T) ≠ 0) :
    Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) ^ 3 * usfCRB_ω₁ a₁ ω₁ φ₁ T σ (N - 1))
      Filter.atTop (nhds ((2 * usfGamma ω₁ T / psnr a₁ σ) * (12 / T ^ 2))) := by
  have hγ_ne : (usfGamma ω₁ T)⁻¹ ≠ 0 := (usfGamma_inv_pos hω).ne'
  simpa only [← usfCRB_ω₁_eq_adjugate_div_det] using
    tendsto_usfCRB_diag_scaled (· - 1) 1 3 2 a₁ ω₁ φ₁ T σ _ _ ha₁ hT hω rfl
      (tendsto_adjugate_gramMatrixR_1_1_sub_one_div a₁ ω₁ φ₁ T hω)
      (tendsto_det_gramMatrixR_sub_one_div a₁ ω₁ φ₁ T hω)
      (by unfold psnr; field_simp [hγ_ne, ha₁, hT, hσ])

/-- Differenced-sample (`N - 1`) normalized discrete-frequency CRB limit (line 591). -/
theorem tendsto_cube_mul_usfCRB_ω₁T_sub_one (a₁ ω₁ φ₁ T σ : ℝ)
    (ha₁ : a₁ ≠ 0) (hT : T ≠ 0) (hσ : σ ≠ 0) (hω : Real.sin (ω₁ * T) ≠ 0) :
    Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) ^ 3 * usfCRB_ω₁T a₁ ω₁ φ₁ T σ (N - 1))
      Filter.atTop (nhds ((2 * usfGamma ω₁ T / psnr a₁ σ) * (Real.sqrt 12) ^ 2)) := by
  have h1 := (tendsto_cube_mul_usfCRB_ω₁_sub_one a₁ ω₁ φ₁ T σ ha₁ hT hσ hω).const_mul (T ^ 2)
  have hval : T ^ 2 * ((2 * usfGamma ω₁ T / psnr a₁ σ) * (12 / T ^ 2)) =
      (2 * usfGamma ω₁ T / psnr a₁ σ) * (Real.sqrt 12) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num)]; field_simp [hT]
  rw [hval] at h1
  exact h1.congr fun N ↦ by unfold usfCRB_ω₁T; ring

/-- Differenced-sample (`N - 1`) normalized phase CRB limit (line 591). -/
theorem tendsto_mul_usfCRB_φ₁_sub_one (a₁ ω₁ φ₁ T σ : ℝ)
    (ha₁ : a₁ ≠ 0) (hT : T ≠ 0) (hσ : σ ≠ 0) (hω : Real.sin (ω₁ * T) ≠ 0) :
    Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) * usfCRB_φ₁ a₁ ω₁ φ₁ T σ (N - 1))
      Filter.atTop (nhds ((2 * usfGamma ω₁ T / psnr a₁ σ) * 2 ^ 2)) := by
  have hγ_ne : (usfGamma ω₁ T)⁻¹ ≠ 0 := (usfGamma_inv_pos hω).ne'
  simpa only [pow_one, ← usfCRB_φ₁_eq_adjugate_div_det] using
    tendsto_usfCRB_diag_scaled (· - 1) 2 1 4 a₁ ω₁ φ₁ T σ _ _ ha₁ hT hω rfl
      (tendsto_adjugate_gramMatrixR_2_2_sub_one_div a₁ ω₁ φ₁ T hω)
      (tendsto_det_gramMatrixR_sub_one_div a₁ ω₁ φ₁ T hω)
      (by unfold psnr; field_simp [hγ_ne, ha₁, hT, hσ]; ring)

/-! ## Section 2: Ratios Against Genuine Finite-`N` Conventional Gaussian CRB -/

private lemma tendsto_div_of_pow_mul_limits {f g : ℕ → ℝ} {c₁ c₂ r : ℝ} (k : ℕ)
    (hf : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) ^ k * f N) Filter.atTop (nhds c₁))
    (hg : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) ^ k * g N) Filter.atTop (nhds c₂))
    (hc₂ : c₂ ≠ 0) (hr : c₁ / c₂ = r) :
    Filter.Tendsto (fun N : ℕ ↦ f N / g N) Filter.atTop (nhds r) := by
  refine tendsto_congr_of_cast_ne_zero (hf.div hg hc₂) hr fun N hN0 ↦ ?_
  dsimp only [Pi.div_apply]; field_simp [pow_ne_zero k hN0]

/-- Asymptotic amplitude CRB ratio `\texttt{CRB}_\lambda(a_1; N) / \texttt{CRB}_w(a_1; N) \to
\gamma`. -/
theorem tendsto_usfCRB_a₁_div_convCRB_a₁ (a₁ ω₁ φ₁ T σ : ℝ)
    (ha₁ : a₁ ≠ 0) (hT : T ≠ 0) (hσ : σ ≠ 0) (hω : Real.sin (ω₁ * T) ≠ 0) :
    Filter.Tendsto (fun N : ℕ ↦ usfCRB_a₁ a₁ ω₁ φ₁ T σ N / convCRB_a₁ a₁ ω₁ φ₁ T σ N)
      Filter.atTop (nhds (usfGamma ω₁ T)) :=
  tendsto_div_of_pow_mul_limits 1
    (by simpa only [pow_one] using tendsto_mul_usfCRB_a₁ a₁ ω₁ φ₁ T σ ha₁ hT hσ hω)
    (by simpa only [pow_one] using tendsto_mul_convCRB_a₁ a₁ ω₁ φ₁ T σ ha₁ hT hσ hω)
    (by positivity) (by unfold psnr; field_simp [ha₁, hσ])

/-- Asymptotic continuous-frequency CRB ratio
`\texttt{CRB}_\lambda(\omega_1; N) / \texttt{CRB}_w(\omega_1; N) \to \gamma`. -/
theorem tendsto_usfCRB_ω₁_div_convCRB_ω₁ (a₁ ω₁ φ₁ T σ : ℝ)
    (ha₁ : a₁ ≠ 0) (hT : T ≠ 0) (hσ : σ ≠ 0) (hω : Real.sin (ω₁ * T) ≠ 0) :
    Filter.Tendsto (fun N : ℕ ↦ usfCRB_ω₁ a₁ ω₁ φ₁ T σ N / convCRB_ω₁ a₁ ω₁ φ₁ T σ N)
      Filter.atTop (nhds (usfGamma ω₁ T)) :=
  tendsto_div_of_pow_mul_limits 3
    (tendsto_cube_mul_usfCRB_ω₁ a₁ ω₁ φ₁ T σ ha₁ hT hσ hω)
    (tendsto_cube_mul_convCRB_ω₁ a₁ ω₁ φ₁ T σ ha₁ hT hσ hω)
    (by positivity) (by unfold psnr; field_simp [ha₁, hT, hσ]; ring)

/-- Asymptotic discrete-frequency CRB ratio
`\texttt{CRB}_\lambda(\omega_1 T; N) / \texttt{CRB}_w(\omega_1 T; N) \to \gamma`. -/
theorem tendsto_usfCRB_ω₁T_div_convCRB_ω₁T (a₁ ω₁ φ₁ T σ : ℝ)
    (ha₁ : a₁ ≠ 0) (hT : T ≠ 0) (hσ : σ ≠ 0) (hω : Real.sin (ω₁ * T) ≠ 0) :
    Filter.Tendsto (fun N : ℕ ↦ usfCRB_ω₁T a₁ ω₁ φ₁ T σ N / convCRB_ω₁T a₁ ω₁ φ₁ T σ N)
      Filter.atTop (nhds (usfGamma ω₁ T)) := by
  have h12 : (Real.sqrt 12) ^ 2 = 12 := Real.sq_sqrt (by norm_num)
  exact tendsto_div_of_pow_mul_limits 3
    (tendsto_cube_mul_usfCRB_ω₁T a₁ ω₁ φ₁ T σ ha₁ hT hσ hω)
    (tendsto_cube_mul_convCRB_ω₁T a₁ ω₁ φ₁ T σ ha₁ hT hσ hω)
    (by positivity) (by unfold psnr; rw [h12]; field_simp [ha₁, hσ]; ring)

/-- Asymptotic phase CRB ratio `\texttt{CRB}_\lambda(\varphi_1; N) / \texttt{CRB}_w(\varphi_1; N)
\to \gamma`. -/
theorem tendsto_usfCRB_φ₁_div_convCRB_φ₁ (a₁ ω₁ φ₁ T σ : ℝ)
    (ha₁ : a₁ ≠ 0) (hT : T ≠ 0) (hσ : σ ≠ 0) (hω : Real.sin (ω₁ * T) ≠ 0) :
    Filter.Tendsto (fun N : ℕ ↦ usfCRB_φ₁ a₁ ω₁ φ₁ T σ N / convCRB_φ₁ a₁ ω₁ φ₁ T σ N)
      Filter.atTop (nhds (usfGamma ω₁ T)) :=
  tendsto_div_of_pow_mul_limits 1
    (by simpa only [pow_one] using tendsto_mul_usfCRB_φ₁ a₁ ω₁ φ₁ T σ ha₁ hT hσ hω)
    (by simpa only [pow_one] using tendsto_mul_convCRB_φ₁ a₁ ω₁ φ₁ T σ ha₁ hT hσ hω)
    (by positivity) (by unfold psnr; field_simp [ha₁, hσ]; ring)

/-- Differenced-sample (`N - 1`) asymptotic amplitude CRB ratio against `convCRB_a₁`. -/
theorem tendsto_usfCRB_a₁_sub_one_div_convCRB_a₁ (a₁ ω₁ φ₁ T σ : ℝ)
    (ha₁ : a₁ ≠ 0) (hT : T ≠ 0) (hσ : σ ≠ 0) (hω : Real.sin (ω₁ * T) ≠ 0) :
    Filter.Tendsto (fun N : ℕ ↦ usfCRB_a₁ a₁ ω₁ φ₁ T σ (N - 1) / convCRB_a₁ a₁ ω₁ φ₁ T σ N)
      Filter.atTop (nhds (usfGamma ω₁ T)) :=
  tendsto_div_of_pow_mul_limits 1
    (by simpa only [pow_one] using tendsto_mul_usfCRB_a₁_sub_one a₁ ω₁ φ₁ T σ ha₁ hT hσ hω)
    (by simpa only [pow_one] using tendsto_mul_convCRB_a₁ a₁ ω₁ φ₁ T σ ha₁ hT hσ hω)
    (by positivity) (by unfold psnr; field_simp [ha₁, hσ])

/-- Differenced-sample (`N - 1`) asymptotic discrete-frequency CRB ratio against `convCRB_ω₁T`.
-/
theorem tendsto_usfCRB_ω₁T_sub_one_div_convCRB_ω₁T (a₁ ω₁ φ₁ T σ : ℝ)
    (ha₁ : a₁ ≠ 0) (hT : T ≠ 0) (hσ : σ ≠ 0) (hω : Real.sin (ω₁ * T) ≠ 0) :
    Filter.Tendsto (fun N : ℕ ↦ usfCRB_ω₁T a₁ ω₁ φ₁ T σ (N - 1) / convCRB_ω₁T a₁ ω₁ φ₁ T σ N)
      Filter.atTop (nhds (usfGamma ω₁ T)) := by
  have h12 : (Real.sqrt 12) ^ 2 = 12 := Real.sq_sqrt (by norm_num)
  exact tendsto_div_of_pow_mul_limits 3
    (tendsto_cube_mul_usfCRB_ω₁T_sub_one a₁ ω₁ φ₁ T σ ha₁ hT hσ hω)
    (tendsto_cube_mul_convCRB_ω₁T a₁ ω₁ φ₁ T σ ha₁ hT hσ hω)
    (by positivity) (by unfold psnr; rw [h12]; field_simp [ha₁, hσ]; ring)

/-- Differenced-sample (`N - 1`) asymptotic phase CRB ratio against `convCRB_φ₁`. -/
theorem tendsto_usfCRB_φ₁_sub_one_div_convCRB_φ₁ (a₁ ω₁ φ₁ T σ : ℝ)
    (ha₁ : a₁ ≠ 0) (hT : T ≠ 0) (hσ : σ ≠ 0) (hω : Real.sin (ω₁ * T) ≠ 0) :
    Filter.Tendsto (fun N : ℕ ↦ usfCRB_φ₁ a₁ ω₁ φ₁ T σ (N - 1) / convCRB_φ₁ a₁ ω₁ φ₁ T σ N)
      Filter.atTop (nhds (usfGamma ω₁ T)) :=
  tendsto_div_of_pow_mul_limits 1
    (by simpa only [pow_one] using tendsto_mul_usfCRB_φ₁_sub_one a₁ ω₁ φ₁ T σ ha₁ hT hσ hω)
    (by simpa only [pow_one] using tendsto_mul_convCRB_φ₁ a₁ ω₁ φ₁ T σ ha₁ hT hσ hω)
    (by positivity) (by unfold psnr; field_simp [ha₁, hσ]; ring)

/-! ## Section 3: Proof Box 3 / Oversampling Bridges & Full Theorem 1 -/

/-- Under `T \le (2 / |\omega_1|) \arcsin((|a_1| - \varepsilon) / (2|a_1|))`, we have
`|\omega_1 T| < \pi / 3 < \pi / 2` and `\cos(\omega_1 T) > 0`. -/
theorem cos_pos_of_oversampling_singleSinusoid {a₁ ω₁ T ε : ℝ}
    (hε : 0 < ε) (hlam : 0 < |a₁| - ε) (hT : 0 < T) (hω : ω₁ ≠ 0)
    (hT_le : T ≤ (2 / |ω₁|) * Real.arcsin ((|a₁| - ε) / (2 * |a₁|))) :
    0 < Real.cos (ω₁ * T) := by
  have ha₁ : 0 < |a₁| := by linarith
  have hratio_pos : 0 < (|a₁| - ε) / (2 * |a₁|) := by positivity
  have hratio_lt : (|a₁| - ε) / (2 * |a₁|) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have harcsin_lt : Real.arcsin ((|a₁| - ε) / (2 * |a₁|)) < Real.pi / 6 := by
    by_contra hge
    push Not at hge
    have hsin_le := Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [Real.pi_pos]) (Real.arcsin_le_pi_div_two _) hge
    rw [Real.sin_pi_div_six, Real.sin_arcsin (by linarith) (by linarith)] at hsin_le
    linarith
  have hω_abs : 0 < |ω₁| := abs_pos.mpr hω
  have hprod_lt : |ω₁ * T| < Real.pi / 2 := by
    calc |ω₁ * T|
        = |ω₁| * T := by rw [abs_mul, abs_of_pos hT]
      _ ≤ |ω₁| * ((2 / |ω₁|) * Real.arcsin ((|a₁| - ε) / (2 * |a₁|))) :=
          mul_le_mul_of_nonneg_left hT_le hω_abs.le
      _ = 2 * Real.arcsin ((|a₁| - ε) / (2 * |a₁|)) := by field_simp [hω_abs.ne']
      _ < 2 * (Real.pi / 6) := by linarith
      _ < Real.pi / 2 := by linarith [Real.pi_pos]
  rw [abs_lt] at hprod_lt
  exact Real.cos_pos_of_mem_Ioo ⟨hprod_lt.1, hprod_lt.2⟩

/-- For `(\omega_1 T, \varphi_1) \in \mathbb{Q}^2`, `a_1 \ne 0`, `T > 0`, and `N \in \mathbb{N}`,
there exists `\varepsilon' \in (0, |a_1|)` with zero folding spikes (Proof Box 3, line 574). -/
theorem exists_threshold_foldingSpikeCount_eq_zero (ω₁T_rat φ₁_rat : ℚ)
    {a₁ T : ℝ} (ha₁ : a₁ ≠ 0) (hT : 0 < T) (N : ℕ) :
    ∃ ε' : ℝ, 0 < ε' ∧ ε' < |a₁| ∧
      foldingSpikeCount (|a₁| - ε') T (fun _ : Fin 1 ↦ a₁)
        (fun _ ↦ (ω₁T_rat : ℝ) / T) (fun _ ↦ (φ₁_rat : ℝ)) N = 0 := by
  obtain ⟨ε, hε_pos, hε_lt, hall, _⟩ := exists_threshold_rat_freq_phase ω₁T_rat φ₁_rat ha₁ N
  refine ⟨ε / 2, half_pos hε_pos, by linarith, ?_⟩
  have hlam' : 0 < |a₁| - ε / 2 := by linarith
  have hsin_apply : ∀ a ω φ t : ℝ, singleSinusoid a ω φ t = a * Real.sin (ω * t + φ) :=
    fun a ω φ t ↦ by simpa using fwdDiff_iter_singleSinusoid 1 a ω φ 0 t
  have hres_zero : ∀ k ∈ Finset.Icc (1 : ℤ) (N : ℤ),
      moduloResidue (|a₁| - ε / 2)
        (sumOfSinusoids (fun _ : Fin 1 ↦ a₁) (fun _ ↦ (ω₁T_rat : ℝ) / T)
          (fun _ ↦ (φ₁_rat : ℝ)) ((k : ℝ) * T)) = 0 := by
    intro k hk
    have hsin_eq :
        sumOfSinusoids (fun _ : Fin 1 ↦ a₁) (fun _ ↦ (ω₁T_rat : ℝ) / T)
          (fun _ ↦ (φ₁_rat : ℝ)) ((k : ℝ) * T) =
        a₁ * Real.sin ((ω₁T_rat : ℝ) * (k : ℝ) + (φ₁_rat : ℝ)) := by
      rw [sumOfSinusoids_one, hsin_apply]; congr 2; field_simp [hT.ne']
    have habs_lt :
        |sumOfSinusoids (fun _ : Fin 1 ↦ a₁) (fun _ ↦ (ω₁T_rat : ℝ) / T)
          (fun _ ↦ (φ₁_rat : ℝ)) ((k : ℝ) * T)| < |a₁| - ε / 2 := by
      rw [hsin_eq]; exact (hall k hk).trans_lt (by linarith)
    rw [abs_lt] at habs_lt
    exact moduloResidue_eq_zero hlam' habs_lt.1.le habs_lt.2
  rw [foldingSpikeCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro n hn; rw [mem_foldingSpikeIndices] at hn; obtain ⟨hn1, hnN, hne⟩ := hn; apply hne
  simp only [fwdDiff]
  have h0 := hres_zero (n : ℤ) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have h1 := hres_zero ((n + 1 : ℕ) : ℤ) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  rw [Int.cast_natCast] at h0
  have harg : (((n + 1 : ℕ) : ℤ) : ℝ) * T = (n : ℝ) * T + T := by push_cast; ring
  rw [harg] at h1; rw [h0, h1, sub_zero]

/-- Bundled asymptotic USF CRB limits and ratios against the conventional Gaussian CRB for both
`N` samples and `N - 1` differenced samples (`\eqref{eq:CRB}`, lines 506–521 and 591). -/
def UsfCRBAsymptotics (a₁ ω₁ φ₁ T σ : ℝ) : Prop :=
  Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) * usfCRB_a₁ a₁ ω₁ φ₁ T σ N) Filter.atTop
    (nhds ((2 * usfGamma ω₁ T / psnr a₁ σ) * a₁ ^ 2)) ∧
  Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) ^ 3 * usfCRB_ω₁T a₁ ω₁ φ₁ T σ N) Filter.atTop
    (nhds ((2 * usfGamma ω₁ T / psnr a₁ σ) * (Real.sqrt 12) ^ 2)) ∧
  Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) * usfCRB_φ₁ a₁ ω₁ φ₁ T σ N) Filter.atTop
    (nhds ((2 * usfGamma ω₁ T / psnr a₁ σ) * 2 ^ 2)) ∧
  Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) * usfCRB_a₁ a₁ ω₁ φ₁ T σ (N - 1)) Filter.atTop
    (nhds ((2 * usfGamma ω₁ T / psnr a₁ σ) * a₁ ^ 2)) ∧
  Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) ^ 3 * usfCRB_ω₁T a₁ ω₁ φ₁ T σ (N - 1)) Filter.atTop
    (nhds ((2 * usfGamma ω₁ T / psnr a₁ σ) * (Real.sqrt 12) ^ 2)) ∧
  Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) * usfCRB_φ₁ a₁ ω₁ φ₁ T σ (N - 1)) Filter.atTop
    (nhds ((2 * usfGamma ω₁ T / psnr a₁ σ) * 2 ^ 2)) ∧
  Filter.Tendsto (fun N : ℕ ↦ usfCRB_a₁ a₁ ω₁ φ₁ T σ N / convCRB_a₁ a₁ ω₁ φ₁ T σ N)
    Filter.atTop (nhds (usfGamma ω₁ T)) ∧
  Filter.Tendsto (fun N : ℕ ↦ usfCRB_ω₁T a₁ ω₁ φ₁ T σ N / convCRB_ω₁T a₁ ω₁ φ₁ T σ N)
    Filter.atTop (nhds (usfGamma ω₁ T)) ∧
  Filter.Tendsto (fun N : ℕ ↦ usfCRB_φ₁ a₁ ω₁ φ₁ T σ N / convCRB_φ₁ a₁ ω₁ φ₁ T σ N)
    Filter.atTop (nhds (usfGamma ω₁ T)) ∧
  Filter.Tendsto (fun N : ℕ ↦ usfCRB_a₁ a₁ ω₁ φ₁ T σ (N - 1) / convCRB_a₁ a₁ ω₁ φ₁ T σ N)
    Filter.atTop (nhds (usfGamma ω₁ T)) ∧
  Filter.Tendsto (fun N : ℕ ↦ usfCRB_ω₁T a₁ ω₁ φ₁ T σ (N - 1) / convCRB_ω₁T a₁ ω₁ φ₁ T σ N)
    Filter.atTop (nhds (usfGamma ω₁ T)) ∧
  Filter.Tendsto (fun N : ℕ ↦ usfCRB_φ₁ a₁ ω₁ φ₁ T σ (N - 1) / convCRB_φ₁ a₁ ω₁ φ₁ T σ N)
    Filter.atTop (nhds (usfGamma ω₁ T))

/-- Verification of `UsfCRBAsymptotics` under non-degenerate parameters. -/
theorem usfCRBAsymptotics_of_params (a₁ ω₁ φ₁ T σ : ℝ)
    (ha₁ : a₁ ≠ 0) (hT : T ≠ 0) (hσ : σ ≠ 0) (hω : Real.sin (ω₁ * T) ≠ 0) :
    UsfCRBAsymptotics a₁ ω₁ φ₁ T σ :=
  ⟨tendsto_mul_usfCRB_a₁ a₁ ω₁ φ₁ T σ ha₁ hT hσ hω,
    tendsto_cube_mul_usfCRB_ω₁T a₁ ω₁ φ₁ T σ ha₁ hT hσ hω,
    tendsto_mul_usfCRB_φ₁ a₁ ω₁ φ₁ T σ ha₁ hT hσ hω,
    tendsto_mul_usfCRB_a₁_sub_one a₁ ω₁ φ₁ T σ ha₁ hT hσ hω,
    tendsto_cube_mul_usfCRB_ω₁T_sub_one a₁ ω₁ φ₁ T σ ha₁ hT hσ hω,
    tendsto_mul_usfCRB_φ₁_sub_one a₁ ω₁ φ₁ T σ ha₁ hT hσ hω,
    tendsto_usfCRB_a₁_div_convCRB_a₁ a₁ ω₁ φ₁ T σ ha₁ hT hσ hω,
    tendsto_usfCRB_ω₁T_div_convCRB_ω₁T a₁ ω₁ φ₁ T σ ha₁ hT hσ hω,
    tendsto_usfCRB_φ₁_div_convCRB_φ₁ a₁ ω₁ φ₁ T σ ha₁ hT hσ hω,
    tendsto_usfCRB_a₁_sub_one_div_convCRB_a₁ a₁ ω₁ φ₁ T σ ha₁ hT hσ hω,
    tendsto_usfCRB_ω₁T_sub_one_div_convCRB_ω₁T a₁ ω₁ φ₁ T σ ha₁ hT hσ hω,
    tendsto_usfCRB_φ₁_sub_one_div_convCRB_φ₁ a₁ ω₁ φ₁ T σ ha₁ hT hσ hω⟩

/-- **Theorem 1** (`\label{thm:2}`, `\eqref{eq:CRB}`, lines 500–522 of `arXiv:2505.03098v1`). -/
theorem theorem1_usf_cramer_rao_bounds (a₁ : ℝ) (ω₁T_rat φ₁_rat : ℚ) (T ε σ : ℝ)
    (hε : 0 < ε) (hlam : 0 < |a₁| - ε) (hT_pos : 0 < T)
    (hT_le : T ≤ (2 / |((ω₁T_rat : ℝ) / T)|) * Real.arcsin ((|a₁| - ε) / (2 * |a₁|)))
    (hω : Real.sin (ω₁T_rat : ℝ) ≠ 0) (hσ : 0 < σ) :
    let ω₁ : ℝ := (ω₁T_rat : ℝ) / T
    let φ₁ : ℝ := (φ₁_rat : ℝ)
    let lam : ℝ := |a₁| - ε
    (∀ t : ℝ, (Δ_[T] (fun s ↦ moduloResidue lam (singleSinusoid a₁ ω₁ φ₁ s))) t ∈
      ({-2 * lam, 0, 2 * lam} : Set ℝ)) ∧
    (peakIndexSolutions ω₁T_rat φ₁_rat).Subsingleton ∧
    (∀ N : ℕ, ∃ ε' : ℝ, 0 < ε' ∧ ε' < |a₁| ∧
      foldingSpikeCount (|a₁| - ε') T (fun _ : Fin 1 ↦ a₁)
        (fun _ ↦ ω₁) (fun _ ↦ φ₁) N = 0) ∧
    (∀ (M : ℕ → ℝ), M =o[Filter.atTop] (fun N : ℕ ↦ (N : ℝ)) →
      Filter.Tendsto (fun N : ℕ ↦ pdfApproxMSE lam σ (M N / (2 * (N : ℝ))))
        Filter.atTop (nhds 0)) ∧
    ((∀ᶠ N : ℕ in Filter.atTop, (usfFisherMatrix a₁ ω₁ φ₁ T σ N).PosDef) ∧
      (∀ᶠ N : ℕ in Filter.atTop, (convFisherMatrix a₁ ω₁ φ₁ T σ N).PosDef)) ∧
    UsfCRBAsymptotics a₁ ω₁ φ₁ T σ := by
  dsimp only
  have ha₁_ne : a₁ ≠ 0 := abs_pos.mp (by linarith)
  have hω₁T : ((ω₁T_rat : ℝ) / T) * T = (ω₁T_rat : ℝ) := div_mul_cancel₀ _ hT_pos.ne'
  have hω₁_ne : (ω₁T_rat : ℝ) / T ≠ 0 := fun h0 ↦
    hω (by rw [← hω₁T, h0, zero_mul, Real.sin_zero])
  have _ := cos_pos_of_oversampling_singleSinusoid hε hlam hT_pos hω₁_ne hT_le
  have hω_sin : Real.sin (((ω₁T_rat : ℝ) / T) * T) ≠ 0 := by rwa [hω₁T]
  let ω₁ : ℝ := (ω₁T_rat : ℝ) / T
  let φ₁ : ℝ := (φ₁_rat : ℝ)
  exact ⟨fun t ↦ singleSinusoid_fwdDiff_moduloResidue_mem hω₁_ne hlam hT_pos.le hT_le t,
    subsingleton_peakIndexSolutions_rat ω₁T_rat φ₁_rat,
    fun N ↦ exists_threshold_foldingSpikeCount_eq_zero ω₁T_rat φ₁_rat ha₁_ne hT_pos N,
    fun M hM ↦ tendsto_pdfApproxMSE_zero (|a₁| - ε) σ hM,
    ⟨eventually_usfFisherMatrix_posDef a₁ ω₁ φ₁ T σ ha₁_ne hT_pos.ne' hσ.ne' hω_sin,
      eventually_convFisherMatrix_posDef a₁ ω₁ φ₁ T σ ha₁_ne hT_pos.ne' hσ.ne' hω_sin⟩,
    usfCRBAsymptotics_of_params a₁ ω₁ φ₁ T σ ha₁_ne hT_pos.ne' hσ.ne' hω_sin⟩

/-! ## Section 4: Multi-Sinusoid Scaling `\gamma_k` and Section IV Joint Non-Vacuity Witnesses -/

/-- Multi-sinusoid USF CRB scaling factor `\gamma_k = (1 - \cos(\omega_k T))^{-1}` (lines 674–675).
-/
noncomputable def usfGammaMulti {K : ℕ} (ω : Fin K → ℝ) (T : ℝ) (k : Fin K) : ℝ :=
  usfGamma (ω k) T

/-- Higher frequency moduli `|\omega_k|` in `(0, \pi / T]` yield strictly smaller `\gamma_k`
(Section III, lines 675–676). -/
theorem usfGamma_strictAntiOn_Ioc_pi {ω₁ ω₂ T : ℝ} (hT : 0 < T)
    (h₁ : 0 < |ω₁| * T) (h₁₂ : |ω₁| * T < |ω₂| * T) (h₂ : |ω₂| * T ≤ Real.pi) :
    usfGamma ω₂ T < usfGamma ω₁ T := by
  have hcos_eq : ∀ ω : ℝ, Real.cos (ω * T) = Real.cos (|ω| * T) := fun ω ↦ by
    rw [← Real.cos_abs (ω * T), abs_mul, abs_of_pos hT]
  rw [usfGamma_def, usfGamma_def, hcos_eq ω₁, hcos_eq ω₂]
  have hcos_lt : Real.cos (|ω₂| * T) < Real.cos (|ω₁| * T) :=
    Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨h₁.le, h₁₂.le.trans h₂⟩)
      (Set.mem_Icc.mpr ⟨(h₁.trans h₁₂).le, h₂⟩) h₁₂
  have hcos1_lt : Real.cos (|ω₁| * T) < 1 := by
    have := Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨le_refl 0, Real.pi_pos.le⟩)
      (Set.mem_Icc.mpr ⟨h₁.le, h₁₂.le.trans h₂⟩) h₁
    rwa [Real.cos_zero] at this
  exact (inv_lt_inv₀ (by linarith) (by linarith)).mpr (by linarith)

/-- Concrete witness for the Section IV single-sinusoid experiment (Figure 1, lines 667, 696). -/
theorem section4_fig1_single_sinusoid_crb (σ : ℝ) (hσ : σ ≠ 0) :
    let a₁ : ℝ := 1
    let ω₁T_rat : ℚ := 21 / 20
    let φ₁_rat : ℚ := 0
    let T : ℝ := 1
    let ε : ℝ := 983 / 100000000
    let lam : ℝ := |a₁| - ε
    let ω₁ : ℝ := (ω₁T_rat : ℝ)
    let φ₁ : ℝ := (φ₁_rat : ℝ)
    0 < ε ∧ 0 < lam ∧ 0 < usfGamma ω₁ T ∧ (peakIndexSolutions ω₁T_rat φ₁_rat).Subsingleton ∧
      UsfCRBAsymptotics a₁ ω₁ φ₁ T σ := by
  dsimp only
  have h1 : |(1 : ℝ)| = 1 := abs_one
  have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hsin_pos : 0 < Real.sin (((21 / 20 : ℚ) : ℝ) * 1) :=
    Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by push_cast; linarith)
  let ω₁ : ℝ := ((21 / 20 : ℚ) : ℝ)
  let φ₁ : ℝ := ((0 : ℚ) : ℝ)
  exact ⟨by norm_num, by rw [h1]; norm_num, usfGamma_pos hsin_pos.ne',
    subsingleton_peakIndexSolutions_rat (21 / 20) 0,
    usfCRBAsymptotics_of_params 1 ω₁ φ₁ 1 σ one_ne_zero one_ne_zero hσ hsin_pos.ne'⟩

/-- Joint non-vacuity witness for **Theorem 1** (`theorem1_usf_cramer_rao_bounds`) on `a₁ = 1`,
`\omega_1 T = 63/100`, `\varphi_1 = 0`, `T = 1`, `\epsilon = 9.83 \times 10^{-6}`, `\sigma = 1`. -/
theorem section4_theorem1_joint_witness :
    let a₁ : ℝ := 1
    let ω₁T_rat : ℚ := 63 / 100
    let φ₁_rat : ℚ := 0
    let T : ℝ := 1
    let ε : ℝ := 983 / 100000000
    let σ : ℝ := 1
    let lam : ℝ := |a₁| - ε
    let ω₁ : ℝ := (ω₁T_rat : ℝ) / T
    let φ₁ : ℝ := (φ₁_rat : ℝ)
    0 < ε ∧ 0 < lam ∧ 0 < T ∧
      T ≤ (2 / |ω₁|) * Real.arcsin (lam / (2 * |a₁|)) ∧
      Real.sin (ω₁T_rat : ℝ) ≠ 0 ∧ 0 < σ ∧
      (∀ t : ℝ, (Δ_[T] (fun s ↦ moduloResidue lam (singleSinusoid a₁ ω₁ φ₁ s))) t ∈
        ({-2 * lam, 0, 2 * lam} : Set ℝ)) ∧
      (peakIndexSolutions ω₁T_rat φ₁_rat).Subsingleton ∧
      (∀ N : ℕ, ∃ ε' : ℝ, 0 < ε' ∧ ε' < |a₁| ∧
        foldingSpikeCount (|a₁| - ε') T (fun _ : Fin 1 ↦ a₁)
          (fun _ ↦ ω₁) (fun _ ↦ φ₁) N = 0) ∧
      (∀ (M : ℕ → ℝ), M =o[Filter.atTop] (fun N : ℕ ↦ (N : ℝ)) →
        Filter.Tendsto (fun N : ℕ ↦ pdfApproxMSE lam σ (M N / (2 * (N : ℝ))))
          Filter.atTop (nhds 0)) ∧
      ((∀ᶠ N : ℕ in Filter.atTop, (usfFisherMatrix a₁ ω₁ φ₁ T σ N).PosDef) ∧
        (∀ᶠ N : ℕ in Filter.atTop, (convFisherMatrix a₁ ω₁ φ₁ T σ N).PosDef)) ∧
      UsfCRBAsymptotics a₁ ω₁ φ₁ T σ := by
  dsimp only
  have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hε : (0 : ℝ) < 983 / 100000000 := by norm_num
  have hlam : (0 : ℝ) < |(1 : ℝ)| - 983 / 100000000 := by rw [abs_one]; norm_num
  have hT_pos : (0 : ℝ) < 1 := by norm_num
  have hT_le : (1 : ℝ) ≤ (2 / |((63 / 100 : ℚ) : ℝ) / 1|) *
      Real.arcsin ((|(1 : ℝ)| - 983 / 100000000) / (2 * |(1 : ℝ)|)) := by
    rw [abs_one, show |((63 / 100 : ℚ) : ℝ) / 1| = 63 / 100 by norm_num]
    have hsin_le : Real.sin (63 / 200 : ℝ) ≤ (1 - 983 / 100000000) / (2 * 1) :=
      (Real.sin_le (by norm_num : (0 : ℝ) ≤ 63 / 200)).trans (by norm_num)
    have harcsin : (63 / 200 : ℝ) ≤ Real.arcsin ((1 - 983 / 100000000) / (2 * 1)) :=
      (Real.le_arcsin_iff_sin_le' ⟨by linarith, by linarith⟩).mpr hsin_le
    linarith
  have hsin_pos : 0 < Real.sin ((63 / 100 : ℚ) : ℝ) :=
    Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by push_cast; linarith)
  exact ⟨hε, hlam, hT_pos, hT_le, hsin_pos.ne', zero_lt_one,
    theorem1_usf_cramer_rao_bounds 1 (63 / 100) 0 1 (983 / 100000000) 1
      hε hlam hT_pos hT_le hsin_pos.ne' zero_lt_one⟩

/-- Unconditional non-degenerate `K = 2` joint witness for **Lemma 1**
(`lemma1_oversampling_residue_bound_freqInfNorm`) on `a = ![1, 1]`, `\omega = ![63/100, 1]`,
`\varphi = ![0, 0]`, `L = 1`, `\lambda = 1`, `\kappa = 1`, `T = 1/2`. -/
theorem lemma1_joint_witness :
    let a : Fin 2 → ℝ := ![1, 1]
    let ω : Fin 2 → ℝ := ![63 / 100, 1]
    let φ : Fin 2 → ℝ := ![0, 0]
    let L : ℕ := 1
    let lam : ℝ := 1
    let κ : ℝ := 1
    let T : ℝ := 1 / 2
    0 < freqInfNorm ω ∧ 0 < ell1Norm a ∧
      T ≤ oversamplingThreshold L (freqInfNorm ω) (ell1Norm a) κ ∧
      ∀ t : ℝ,
        |Δ_[T] (fun u ↦ moduloResidue lam (Δ_[T]^[L - 1] (sumOfSinusoids a ω φ) u)) t| ≤
          2 * lam * (⌈κ / (2 * lam)⌉ : ℝ) := by
  dsimp only
  have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  let a : Fin 2 → ℝ := ![1, 1]; let ω : Fin 2 → ℝ := ![63 / 100, 1]; let φ : Fin 2 → ℝ := ![0, 0]
  have hω_eq : freqInfNorm ω = 1 := by
    refine le_antisymm ?_ ?_
    · rw [freqInfNorm_le_iff]
      refine ⟨by norm_num, fun k ↦ ?_⟩
      fin_cases k <;> norm_num [ω]
    · simpa [ω] using abs_le_freqInfNorm ω 1
  have ha_eq : ell1Norm a = 2 := by
    rw [ell1Norm_def, Fin.sum_univ_two]
    norm_num [a]
  have hω_pos : 0 < freqInfNorm ω := by rw [hω_eq]; norm_num
  have ha_pos : 0 < ell1Norm a := by rw [ha_eq]; norm_num
  have hT_le : (1 / 2 : ℝ) ≤ oversamplingThreshold 1 (freqInfNorm ω) (ell1Norm a) 1 := by
    rw [hω_eq, ha_eq, oversamplingThreshold_def, Nat.cast_one, div_one, div_one, Real.rpow_one]
    have hsin_le : Real.sin (1 / 4 : ℝ) ≤ (1 / 2 : ℝ) * (1 / 2) := by
      have hle := Real.sin_le (by norm_num : (0 : ℝ) ≤ 1 / 4)
      linarith
    have harcsin : (1 / 4 : ℝ) ≤ Real.arcsin ((1 / 2 : ℝ) * (1 / 2)) :=
      (Real.le_arcsin_iff_sin_le' ⟨by linarith, by linarith⟩).mpr hsin_le
    linarith
  exact ⟨hω_pos, ha_pos, hT_le, fun t ↦ lemma1_oversampling_residue_bound_freqInfNorm a ω φ
    Nat.one_pos zero_lt_one zero_lt_one hω_pos (by norm_num) hT_le t⟩

/-- Concrete witness for the Section IV two-sinusoid experiment (Figure 2, lines 689, 710). -/
theorem section4_fig2_two_sinusoid_witness :
    let ω : Fin 2 → ℝ := ![63 / 100, 1]
    let T : ℝ := 1
    0 < usfGammaMulti ω T 1 ∧ usfGammaMulti ω T 1 < usfGammaMulti ω T 0 := by
  dsimp only [usfGammaMulti]
  have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hsin1 : Real.sin ((![63 / 100, (1 : ℝ)] : Fin 2 → ℝ) 1 * 1) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by simp) (by simp; linarith)).ne'
  exact ⟨usfGamma_pos hsin1, by
    change usfGamma 1 1 < usfGamma (63 / 100) 1
    exact usfGamma_strictAntiOn_Ioc_pi zero_lt_one (by norm_num) (by norm_num)
      (by rw [abs_of_pos zero_lt_one, mul_one]; linarith)⟩
end Papers.arxiv_2505_03098
end
