module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Byung Gyu Chae, "Continuous-Time
   Homeostatic Dynamics for Reentrant Inference Models", arXiv:2512.05158,
   https://arxiv.org/abs/2512.05158. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_05158.JacobianStability
public import Papers.arxiv_2512_05158.LyapunovISS

import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Attractor Annulus Trapping, Symmetric Axis Dynamics, and Ring Spectral Contour

This module complements `Formulation`, `JacobianStability`, and `LyapunovISS` with the remaining
analytical statements from Sections 2.2 and 3 of Byung Gyu Chae, *"Continuous-Time Homeostatic
Dynamics for Reentrant Inference Models"* (`arXiv:2512.05158v1`):

* **Supremum-norm trajectory boundedness** (`bddAbove_norm_of_isFHRNSolutionFrom_lipschitz`,
  `bddAbove_norm_of_isFHRNSolutionFrom_lipschitz_small_gain`, Section 2.2, lines 254–261).
* **Compact positive annulus trapping under rotational reentry**
  (`norm_sq_inv_mem_uIcc_of_autonomous_skew`, `norm_mem_Icc_of_autonomous_skew`, Section 2.2,
  lines 262–264).
* **Symmetric reentry principal-axis stretching/compression and saddle instability**
  (`hasDerivAt_inner_eigenvector_of_symm`, `hasDerivAt_ray_autonomous_symm`,
  `not_isHurwitzStable_autonomous_symm_saddle`, Section 3, lines 337–340, 356–359).
* **Zero-spectral-abscissa contour on the invariant ring manifold**
  (`opSpectralAbscissa_fhrnJacobian_autonomous_skew_le_zero`,
  `opSpectralAbscissa_fhrnJacobian_ring_neutral_eq_zero`, Section 3, Fig. 2(b), lines 351–355).
* **Non-degenerate planar stationary-point witness for small-gain local exponential attraction**
  (`smallGain_stationary_planar_witness`).
-/

public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace Matrix RealInnerProductSpace

namespace Papers.arxiv_2512_05158

private lemma nontrivial_euclideanSpace_fin' (d : ℕ) [NeZero d] :
    Nontrivial (EuclideanSpace ℝ (Fin d)) :=
  ⟨0, EuclideanSpace.single ⟨0, NeZero.pos d⟩ 1, fun h ↦ by
    have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin d) ↦ u ⟨0, NeZero.pos d⟩) h
    norm_num at h0⟩

/-! ### 1. Supremum-norm trajectory boundedness under Lipschitz preactivation -/

section LipschitzSupBound

variable {Y Z X M : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Supremum-norm trajectory boundedness (`sup_{t ≥ t₀} ‖y t‖ < ∞`) for `0 < κ` under Lipschitz
preactivation and bounded drive on `[t₀, ∞)`. -/
theorem bddAbove_norm_of_isFHRNSolutionFrom_lipschitz {κ L_f M_d t₀ : ℝ} {W : Y →L[ℝ] Z}
    {f : Z → X → M → Y} {x : ℝ → X} {A : ℝ → M} {y : ℝ → Y}
    (hκ : 0 < κ) (hLf : 0 ≤ L_f)
    (hf_lip : ∀ z x₀ A₀, ‖f z x₀ A₀ - f 0 x₀ A₀‖ ≤ L_f * ‖z‖)
    (hdrive : ∀ t ∈ Ici t₀, ‖f 0 (x t) (A t)‖ ≤ M_d)
    (hy : IsFHRNSolutionFrom κ W f x A t₀ y) :
    BddAbove ((fun t : ℝ ↦ ‖y t‖) '' Ici t₀) :=
  ⟨max ‖y t₀‖ (Real.sqrt (1 + (L_f * ‖W‖ + M_d) / κ)), by
    rintro _ ⟨t, ht, rfl⟩
    exact norm_le_of_isFHRNSolutionFrom_lipschitz hκ hLf hf_lip hdrive hy ht⟩

/-- Supremum-norm trajectory boundedness (`sup_{t ≥ t₀} ‖y t‖ < ∞`) under the small-gain
condition `L_f * ‖W‖ < 1` for all `0 ≤ κ`. -/
theorem bddAbove_norm_of_isFHRNSolutionFrom_lipschitz_small_gain {κ L_f M_d t₀ : ℝ}
    {W : Y →L[ℝ] Z} {f : Z → X → M → Y} {x : ℝ → X} {A : ℝ → M} {y : ℝ → Y}
    (hκ : 0 ≤ κ) (hLf : 0 ≤ L_f) (hsg : L_f * ‖W‖ < 1)
    (hf_lip : ∀ z x₀ A₀, ‖f z x₀ A₀ - f 0 x₀ A₀‖ ≤ L_f * ‖z‖)
    (hdrive : ∀ t ∈ Ici t₀, ‖f 0 (x t) (A t)‖ ≤ M_d)
    (hy : IsFHRNSolutionFrom κ W f x A t₀ y) :
    BddAbove ((fun t : ℝ ↦ ‖y t‖) '' Ici t₀) :=
  ⟨max ‖y t₀‖ (max 1 (M_d / (1 - L_f * ‖W‖))), by
    rintro _ ⟨t, ht, rfl⟩
    exact norm_le_of_isFHRNSolutionFrom_lipschitz_small_gain hκ hLf hsg hf_lip hdrive hy ht⟩

end LipschitzSupBound

/-! ### 2. Compact positive annulus trapping under rotational reentry -/

section AnnulusTrapping

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

private lemma mem_uIcc_convex_comb {a b θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    (1 - θ) * a + θ * b ∈ uIcc a b := by
  rcases le_total a b with hab | hab
  · rw [uIcc_of_le hab]
    exact ⟨by nlinarith, by nlinarith⟩
  · rw [uIcc_of_ge hab]
    exact ⟨by nlinarith, by nlinarith⟩

/-- Along any nonzero trajectory of `autonomousReentryField γ κ W_a` (`1 < κ`, skew-symmetric
`W_a`), `(‖y t‖²)⁻¹` stays in `uIcc (‖y 0‖²)⁻¹ (intrinsicRingRadius κ ^ 2)⁻¹` for all `t ≥ 0`. -/
theorem norm_sq_inv_mem_uIcc_of_autonomous_skew {γ κ : ℝ} (hκ : 1 < κ)
    {W_a : Y →L[ℝ] Y} (hWa : ∀ v : Y, ⟪v, W_a v⟫_ℝ = 0)
    {y : ℝ → Y} (hy : ∀ t : ℝ, HasDerivAt y (autonomousReentryField γ κ W_a (y t)) t)
    (hy0 : y 0 ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    (‖y t‖ ^ 2)⁻¹ ∈ uIcc (‖y 0‖ ^ 2)⁻¹ (intrinsicRingRadius κ ^ 2)⁻¹ := by
  let θ : ℝ := 1 - Real.exp (-2 * κ * intrinsicRingRadius κ ^ 2 * t)
  have hκ_pos : 0 < κ := zero_lt_one.trans hκ
  have hr_pos : 0 < intrinsicRingRadius κ ^ 2 := sq_pos_of_pos (intrinsicRingRadius_pos hκ)
  have hprod_nn : 0 ≤ (2 * κ * intrinsicRingRadius κ ^ 2) * t := mul_nonneg (by positivity) ht
  have hexp_nn : 0 ≤ Real.exp (-2 * κ * intrinsicRingRadius κ ^ 2 * t) := (Real.exp_pos _).le
  have hexp_le : Real.exp (-2 * κ * intrinsicRingRadius κ ^ 2 * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  have hcomb : (‖y t‖ ^ 2)⁻¹ =
      (1 - θ) * (‖y 0‖ ^ 2)⁻¹ + θ * (intrinsicRingRadius κ ^ 2)⁻¹ := by
    rw [inv_norm_sq_autonomous_skew_eq hκ hWa hy hy0 ht]; dsimp [θ]; ring
  rw [hcomb]
  exact mem_uIcc_convex_comb (by dsimp [θ]; linarith) (by dsimp [θ]; linarith)

/-- **Compact positive annulus trapping**: for `1 < κ` and any skew-symmetric reentry operator
`W_a`, every nonzero trajectory of `autonomousReentryField γ κ W_a` remains for all `t ≥ 0` in the
compact positive annulus `[min ‖y 0‖ (intrinsicRingRadius κ), max ‖y 0‖ (intrinsicRingRadius κ)]`.
-/
theorem norm_mem_Icc_of_autonomous_skew {γ κ : ℝ} (hκ : 1 < κ)
    {W_a : Y →L[ℝ] Y} (hWa : ∀ v : Y, ⟪v, W_a v⟫_ℝ = 0)
    {y : ℝ → Y} (hy : ∀ t : ℝ, HasDerivAt y (autonomousReentryField γ κ W_a (y t)) t)
    (hy0 : y 0 ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    0 < min ‖y 0‖ (intrinsicRingRadius κ) ∧
      ‖y t‖ ∈ Icc (min ‖y 0‖ (intrinsicRingRadius κ)) (max ‖y 0‖ (intrinsicRingRadius κ)) := by
  have hy0_pos : 0 < ‖y 0‖ := norm_pos_iff.mpr hy0
  have hr_pos : 0 < intrinsicRingRadius κ := intrinsicRingRadius_pos hκ
  have hmin_pos : 0 < min ‖y 0‖ (intrinsicRingRadius κ) := lt_min hy0_pos hr_pos
  have hmem := norm_sq_inv_mem_uIcc_of_autonomous_skew hκ hWa hy hy0 ht
  have hinv_pos : 0 < (‖y t‖ ^ 2)⁻¹ := by
    rcases le_total (‖y 0‖ ^ 2)⁻¹ (intrinsicRingRadius κ ^ 2)⁻¹ with hle | hle
    · rw [uIcc_of_le hle] at hmem
      exact (inv_pos.mpr (sq_pos_of_pos hy0_pos)).trans_le hmem.1
    · rw [uIcc_of_ge hle] at hmem
      exact (inv_pos.mpr (sq_pos_of_pos hr_pos)).trans_le hmem.1
  have hyt_sq_pos : 0 < ‖y t‖ ^ 2 := inv_pos.mp hinv_pos
  have hyt_pos : 0 < ‖y t‖ := norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hyt_sq_pos
  refine ⟨hmin_pos, ?_, ?_⟩
  · by_cases hle : ‖y 0‖ ≤ intrinsicRingRadius κ
    · rw [min_eq_left hle]
      have hsq_le : ‖y 0‖ ^ 2 ≤ intrinsicRingRadius κ ^ 2 :=
        pow_le_pow_left₀ hy0_pos.le hle 2
      have hinv_ge : (intrinsicRingRadius κ ^ 2)⁻¹ ≤ (‖y 0‖ ^ 2)⁻¹ :=
        inv_anti₀ (sq_pos_of_pos hy0_pos) hsq_le
      rw [uIcc_of_ge hinv_ge] at hmem
      have hsq_ge : ‖y 0‖ ^ 2 ≤ ‖y t‖ ^ 2 :=
        (inv_le_inv₀ hyt_sq_pos (sq_pos_of_pos hy0_pos)).mp hmem.2
      exact (sq_le_sq₀ hy0_pos.le hyt_pos.le).mp hsq_ge
    · push Not at hle
      rw [min_eq_right hle.le]
      have hsq_le : intrinsicRingRadius κ ^ 2 ≤ ‖y 0‖ ^ 2 :=
        pow_le_pow_left₀ hr_pos.le hle.le 2
      have hinv_ge : (‖y 0‖ ^ 2)⁻¹ ≤ (intrinsicRingRadius κ ^ 2)⁻¹ :=
        inv_anti₀ (sq_pos_of_pos hr_pos) hsq_le
      rw [uIcc_of_le hinv_ge] at hmem
      have hsq_ge : intrinsicRingRadius κ ^ 2 ≤ ‖y t‖ ^ 2 :=
        (inv_le_inv₀ hyt_sq_pos (sq_pos_of_pos hr_pos)).mp hmem.2
      exact (sq_le_sq₀ hr_pos.le hyt_pos.le).mp hsq_ge
  · by_cases hle : ‖y 0‖ ≤ intrinsicRingRadius κ
    · rw [max_eq_right hle]
      have hsq_le : ‖y 0‖ ^ 2 ≤ intrinsicRingRadius κ ^ 2 :=
        pow_le_pow_left₀ hy0_pos.le hle 2
      have hinv_ge : (intrinsicRingRadius κ ^ 2)⁻¹ ≤ (‖y 0‖ ^ 2)⁻¹ :=
        inv_anti₀ (sq_pos_of_pos hy0_pos) hsq_le
      rw [uIcc_of_ge hinv_ge] at hmem
      have hsq_le' : ‖y t‖ ^ 2 ≤ intrinsicRingRadius κ ^ 2 :=
        (inv_le_inv₀ (sq_pos_of_pos hr_pos) hyt_sq_pos).mp hmem.1
      exact (sq_le_sq₀ hyt_pos.le hr_pos.le).mp hsq_le'
    · push Not at hle
      rw [max_eq_left hle.le]
      have hsq_le : intrinsicRingRadius κ ^ 2 ≤ ‖y 0‖ ^ 2 :=
        pow_le_pow_left₀ hr_pos.le hle.le 2
      have hinv_ge : (‖y 0‖ ^ 2)⁻¹ ≤ (intrinsicRingRadius κ ^ 2)⁻¹ :=
        inv_anti₀ (sq_pos_of_pos hr_pos) hsq_le
      rw [uIcc_of_le hinv_ge] at hmem
      have hsq_le' : ‖y t‖ ^ 2 ≤ ‖y 0‖ ^ 2 :=
        (inv_le_inv₀ (sq_pos_of_pos hy0_pos) hyt_sq_pos).mp hmem.1
      exact (sq_le_sq₀ hyt_pos.le hy0_pos.le).mp hsq_le'

end AnnulusTrapping

/-! ### 3. Symmetric reentry principal-axis dynamics and saddle instability -/

section SymmetricPrincipalAxes

/-- Along the linear symmetric flow `y' = toEuclideanCLM W_s y` (`W_s.IsSymm`), projection onto any
principal eigenvector `u` (`toEuclideanCLM W_s u = μ • u`) evolves exponentially at rate `μ`. -/
theorem hasDerivAt_inner_eigenvector_of_symm {d : ℕ} {W_s : Matrix (Fin d) (Fin d) ℝ}
    (hWs : W_s.IsSymm) {u : EuclideanSpace ℝ (Fin d)} {μ : ℝ}
    (hu : Matrix.toEuclideanCLM (𝕜 := ℝ) W_s u = μ • u)
    {y : ℝ → EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hy : HasDerivAt y (Matrix.toEuclideanCLM (𝕜 := ℝ) W_s (y t)) t) :
    HasDerivAt (fun s : ℝ ↦ ⟪u, y s⟫_ℝ) (μ * ⟪u, y t⟫_ℝ) t := by
  refine ((innerSL ℝ u).hasFDerivAt.comp_hasDerivAt t hy).congr_deriv ?_
  rw [innerSL_apply_apply]
  have hsymm : ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) W_s (y t)⟫_ℝ =
      ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) W_s u, y t⟫_ℝ := by
    rw [Matrix.inner_toEuclideanCLM, real_inner_comm (y t) (Matrix.toEuclideanCLM (𝕜 := ℝ) W_s u),
      Matrix.inner_toEuclideanCLM]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hij : W_s i j = W_s j i := by
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun hWs j) i
    rw [hij]; ring
  rw [hsymm, hu, inner_smul_left, conj_trivial]

/-- Invariance of a principal eigenvector ray `y(t) = a(t) • u` under the full nonlinear
autonomous FHRN dynamics `autonomousReentryField γ κ W_s`. -/
theorem hasDerivAt_ray_autonomous_symm {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {γ κ μ : ℝ} {W_s : Y →L[ℝ] Y} {u : Y} (hu : W_s u = μ • u) {a : ℝ → ℝ} {t : ℝ}
    (ha : HasDerivAt a ((-1 + γ * μ - κ * (a t ^ 2 * ‖u‖ ^ 2 - 1)) * a t) t) :
    HasDerivAt (fun s : ℝ ↦ a s • u)
      (autonomousReentryField γ κ W_s (a t • u)) t := by
  refine (ha.smul_const u).congr_deriv ?_
  rw [autonomousReentryField_def, homeostaticField_def, map_smul, hu, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
  module

/-- **Saddle instability at the origin under supercritical symmetric excitation**: if `W_s` has a
nonzero principal eigenvector `u` with eigenvalue `μ` satisfying `1 - κ < γ * μ`, then the FHRN
Jacobian at `0` has strictly positive spectral abscissa and is not Hurwitz stable. -/
theorem not_isHurwitzStable_autonomous_symm_saddle {d : ℕ} [NeZero d] {γ κ μ : ℝ}
    {W_s : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {u : EuclideanSpace ℝ (Fin d)} (hu0 : u ≠ 0) (hu : W_s u = μ • u)
    (hunstab : 1 - κ < γ * μ) :
    0 < opSpectralAbscissa
        (fhrnJacobian κ W_s (γ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) 0) ∧
      ¬ (fhrnJacobian κ W_s (γ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))
          0).IsHurwitzStable := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_fin' d
  let J := fhrnJacobian κ W_s (γ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) 0
  have hJu : J u = (-1 + γ * μ + κ) • u := by
    rw [fhrnJacobian_apply, smul_apply, ContinuousLinearMap.id_apply, hu,
      homeostaticFDeriv_zero_right, smul_apply, ContinuousLinearMap.id_apply, smul_smul,
      ← neg_one_smul ℝ u, ← add_smul, ← add_smul]
  have habsc_pos : 0 < opSpectralAbscissa J :=
    (by linarith : (0 : ℝ) < -1 + γ * μ + κ).trans_le
      (le_opSpectralAbscissa_of_apply_eq_smul hu0 hJu)
  refine ⟨habsc_pos, ?_⟩
  rw [← opSpectralAbscissa_lt_zero_iff_isHurwitzStable]
  linarith

end SymmetricPrincipalAxes

/-! ### 4. Zero-spectral-abscissa contour on the invariant ring manifold (Fig. 2(b)) -/

section RingSpectralContour

/-- Along the shifted equilibrium ring `‖y‖ = intrinsicRingRadius κ` (`1 < κ`, `2 ≤ d`), the
autonomous skew-reentrant Jacobian has nonpositive spectral abscissa `opSpectralAbscissa J ≤ 0`. -/
theorem opSpectralAbscissa_fhrnJacobian_autonomous_skew_le_zero {d : ℕ} [NeZero d]
    {γ κ : ℝ} (hκ : 1 < κ) (hd : 2 ≤ d)
    {W_a : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hWa : ∀ v : EuclideanSpace ℝ (Fin d), ⟪v, W_a v⟫_ℝ = 0)
    {y : EuclideanSpace ℝ (Fin d)} (hy : ‖y‖ = intrinsicRingRadius κ) :
    opSpectralAbscissa
      (fhrnJacobian κ W_a (γ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) y) ≤ 0 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_fin' d
  have hκ_nn : 0 ≤ κ := (zero_lt_one.trans hκ).le
  have hmin : minEigenvalueNegHomeostatic κ y = -1 := by
    rw [minEigenvalueNegHomeostatic_eq_of_two_le hκ_nn hd y, hy, sq_intrinsicRingRadius hκ.le]
    have hκ0 : κ ≠ 0 := (zero_lt_one.trans hκ).ne'
    field_simp [hκ0]; ring
  refine (opSpectralAbscissa_le_iff _ 0).mpr fun z hz ↦
    re_le_of_aeval_charpoly_of_inner_le (fun v ↦ ?_) hz
  have hquad :
      ⟪v, fhrnJacobian κ W_a (γ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) y v⟫_ℝ =
        -‖v‖ ^ 2 - ⟪v, -homeostaticFDeriv κ y v⟫_ℝ := by
    rw [fhrnJacobian_apply, inner_add_right, inner_add_right, inner_neg_right,
      real_inner_self_eq_norm_sq, smul_apply, ContinuousLinearMap.id_apply, inner_smul_right,
      hWa v, mul_zero, add_zero, inner_neg_right]; ring
  have hray := minEigenvalueNegHomeostatic_mul_norm_sq_le κ y v
  rw [hmin] at hray
  linarith

/-- **Zero-eigenvalue contour alignment on the ring manifold (Fig. 2(b))**: for `1 < κ` and
`2 ≤ d`, the pure leak-plus-homeostatic Jacobian `-I + D g_h(y)` has `opSpectralAbscissa = 0`
identically on the equilibrium ring `‖y‖ = intrinsicRingRadius κ`. -/
theorem opSpectralAbscissa_fhrnJacobian_ring_neutral_eq_zero {d : ℕ} [NeZero d]
    {κ : ℝ} (hκ : 1 < κ) (hd : 2 ≤ d)
    (W : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    {y : EuclideanSpace ℝ (Fin d)} (hy : ‖y‖ = intrinsicRingRadius κ) :
    opSpectralAbscissa
      (fhrnJacobian κ W (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) y) = 0 := by
  have hκ0 : κ ≠ 0 := (zero_lt_one.trans hκ).ne'
  have hle : opSpectralAbscissa
      (fhrnJacobian κ W (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) y) ≤ 0 := by
    have heq : fhrnJacobian κ W (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) y =
        fhrnJacobian κ (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
          ((0 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) y := by
      simp [fhrnJacobian_def]
    rw [heq]
    exact opSpectralAbscissa_fhrnJacobian_autonomous_skew_le_zero hκ hd
      (fun _ ↦ inner_zero_right _) hy
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := by simp [i₀, i₁]
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ 1
  let e₁ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₁ 1
  have he₀₁ : ⟪e₀, e₁⟫_ℝ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_right, hne]
  have he₁₀ : ⟪e₁, e₀⟫_ℝ = 0 := by rw [real_inner_comm, he₀₁]
  have hrad_val : -κ * (‖y‖ ^ 2 - 1) = 1 := by
    rw [hy, sq_intrinsicRingRadius hκ.le]; field_simp [hκ0]; ring
  suffices htan : ∃ v : EuclideanSpace ℝ (Fin d), v ≠ 0 ∧ ⟪y, v⟫_ℝ = 0 by
    obtain ⟨v, hv_ne, horth⟩ := htan
    have hJv : fhrnJacobian κ W (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) y v =
        (0 : ℝ) • v := by
      rw [fhrnJacobian_zero_gain, add_apply, neg_apply, ContinuousLinearMap.id_apply,
        homeostaticFDeriv_apply_of_ortho κ horth, hrad_val, one_smul, neg_add_cancel, zero_smul]
    exact le_antisymm hle (le_opSpectralAbscissa_of_apply_eq_smul hv_ne hJv)
  by_cases hy01 : y i₀ = 0 ∧ y i₁ = 0
  · refine ⟨e₀, fun h0 ↦ ?_, by simp [e₀, EuclideanSpace.inner_single_right, hy01.1]⟩
    have hc := congrArg (fun u : EuclideanSpace ℝ (Fin d) ↦ u i₀) h0; simp [e₀] at hc
  · let v : EuclideanSpace ℝ (Fin d) := y i₁ • e₀ - y i₀ • e₁
    refine ⟨v, fun hv0 ↦ hy01 ?_, ?_⟩
    · have h0 : ⟪v, e₀⟫_ℝ = 0 := by simp [hv0]
      have h1 : ⟪v, e₁⟫_ℝ = 0 := by simp [hv0]
      simp only [v, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, he₁₀, he₀₁,
        conj_trivial, show ‖e₀‖ = 1 by simp [e₀], show ‖e₁‖ = 1 by simp [e₁]] at h0 h1
      exact ⟨by linarith, by linarith⟩
    · simp only [v, e₀, e₁, inner_sub_right, inner_smul_right, EuclideanSpace.inner_single_right,
        conj_trivial]
      ring

end RingSpectralContour

/-! ### 5. Positive stationary-point witness for small-gain local exponential attraction -/

section SmallGainWitness

/-- **Positive stationary-point non-vacuity witness**: on `EuclideanSpace ℝ (Fin 2)` with `κ = 2`,
`W = id ≠ 0`, `f z x _ = (1 / 2 : ℝ) • z + x`, `x = (1 / 2 : ℝ) • e₀ ≠ 0`, and `y_star = e₀ ≠ 0`,
all joint hypotheses of `isHurwitzStable_fhrnJacobian_of_small_gain` and
`exists_ball_localExpDecay_fhrn_of_small_gain` hold simultaneously and produce local exponential
attraction toward `y_star`. -/
theorem smallGain_stationary_planar_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let W : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Unit → EuclideanSpace ℝ (Fin 2) :=
      fun z x _ ↦ (1 / 2 : ℝ) • z + x
    let F : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    let x : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • e₀
    let y_star : EuclideanSpace ℝ (Fin 2) := e₀
    (0 : ℝ) < 2 ∧
      W ≠ 0 ∧
      F ≠ 0 ∧
      x ≠ 0 ∧
      y_star ≠ 0 ∧
      fhrnField 2 W f x () y_star = 0 ∧
      HasFDerivAt (fun z ↦ f z x ()) F (W y_star) ∧
      ‖F.comp W‖ < 1 + minEigenvalueNegHomeostatic 2 y_star ∧
      (fhrnJacobian 2 W F y_star).IsHurwitzStable ∧
      ∀ r > (0 : ℝ), ∃ δ ∈ Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
        ∀ (t₀ : ℝ) (y : ℝ → EuclideanSpace ℝ (Fin 2)),
          IsFHRNSolutionFrom 2 W f (fun _ ↦ x) (fun _ ↦ ()) t₀ y →
          ‖y t₀ - y_star‖ < δ →
          ∀ t ≥ t₀, ‖y t - y_star‖ < r ∧
            ‖y t - y_star‖ ≤ K * Real.exp (-α * (t - t₀)) * ‖y t₀ - y_star‖ := by
  dsimp only
  set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  set W : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  set f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Unit → EuclideanSpace ℝ (Fin 2) :=
    fun z x _ ↦ (1 / 2 : ℝ) • z + x
  set F : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  set x : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • e₀
  set y_star : EuclideanSpace ℝ (Fin 2) := e₀
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at he₀_norm; norm_num at he₀_norm
  have hW_ne : W ≠ 0 := fun h0 ↦ he₀_ne (by simpa [W] using congrArg (fun T ↦ T e₀) h0)
  have hF_ne : F ≠ 0 := fun h0 ↦ by
    have happ := congrArg (fun T ↦ T e₀) h0
    simp only [F, smul_apply, ContinuousLinearMap.id_apply, zero_apply] at happ
    exact he₀_ne ((smul_eq_zero.mp happ).resolve_left (by norm_num))
  have hx_ne : x ≠ 0 := fun h0 ↦
    he₀_ne ((smul_eq_zero.mp h0).resolve_left (by norm_num))
  have hstat : fhrnField 2 W f x () y_star = 0 := by
    rw [fhrnField_def, homeostaticField_eq_zero_of_norm_eq_one 2 he₀_norm, add_zero]
    change -e₀ + ((1 / 2 : ℝ) • e₀ + (1 / 2 : ℝ) • e₀) = 0
    ext i; simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, PiLp.zero_apply,
      smul_eq_mul]; ring
  have hfderiv : HasFDerivAt (fun z ↦ f z x ()) F (W y_star) := by
    simpa [f, F] using ((hasFDerivAt_id (W y_star)).const_smul (1 / 2 : ℝ)).add_const x
  have hmin : minEigenvalueNegHomeostatic 2 y_star = 0 := by
    rw [minEigenvalueNegHomeostatic_eq_of_two_le (by norm_num : (0 : ℝ) ≤ 2) (le_rfl : 2 ≤ 2)
      y_star, he₀_norm]; norm_num
  have hnorm_F : ‖F‖ ≤ 1 / 2 :=
    ContinuousLinearMap.opNorm_le_bound F (by norm_num) fun v ↦ by simp [F, norm_smul]
  have hgain : ‖F.comp W‖ < 1 + minEigenvalueNegHomeostatic 2 y_star := by
    rw [show F.comp W = F by simp [F, W], hmin]; linarith
  exact ⟨by norm_num, hW_ne, hF_ne, hx_ne, he₀_ne, hstat, hfderiv, hgain,
    (isHurwitzStable_fhrnJacobian_of_small_gain hgain).2,
    fun r hr ↦ exists_ball_localExpDecay_fhrn_of_small_gain hr hstat hfderiv hgain⟩

end SmallGainWitness

end Papers.arxiv_2512_05158
