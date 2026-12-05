module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina M. Gottschling, David Iagaru, Jakob
   Gawlikowski, Ioannis Sgouralis, "Average Kernel Sizes -- Computable Sharp Accuracy Bounds for
   Inverse Problems", arXiv:2510.10229, https://arxiv.org/abs/2510.10229. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_10229.Defs
public import PaperLib.Analysis.InnerProductSpace.MoorePenrose
public import PaperLib.Analysis.InnerProductSpace.BlockOperator
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Seminorm.Norm

import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Fast Lower Bound for Linear Additive-Noise Inverse Problems and Applications

Formalization of the fast lower accuracy bound via the Moore--Penrose kernel projection,
symmetrized datasets, localization microscopy (`eq:forwardmicro`, `eq:illposedmicro`), satellite
super-resolution (`sec:satsr`), and a sharpness witness (`arXiv:2510.10229`), proved under
standard Lean axioms.

- Section 1: `linearAdditiveOp`, `kernelProjection`, `reflectedPair`.
- Section 2 (`lem:lemmasym`): `seminormReconError`, `symmetrizedDataset`,
  `symmetricAverageKernelSize`, `symmetricAverageKernelSize_le_seminormReconError`,
  `symmetricAverageKernelSize_accuracyLimit_bounds`, `feasibleAllocation_of_symmetrized`,
  `matrixAdditiveLowerBound`, `matrixAdditiveAccuracyLimit_bounds`.
- Section 3: `microscopySignalSet`, `microscopy_nonInjective_of_small_gap`,
  `satDownsampleCLM`, `satDownsample_nonInjective`, `sharpnessWitness_attains_exact_bounds`.
-/

public section

namespace Papers.arxiv_2510_10229

open scoped InnerProductSpace

/-! ### 1. Linear additive-noise operator and Moore--Penrose kernel projection -/

section LinearAdditiveOpBasic
variable {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]

/-- Joint linear forward operator $F(x, e) = A x + e$ on `WithLp 2 (H₁ × H₂)`. -/
noncomputable def linearAdditiveOp (A : H₁ →L[𝕜] H₂) : WithLp 2 (H₁ × H₂) →L[𝕜] H₂ :=
  A ∘L WithLp.fstL 2 𝕜 H₁ H₂ + WithLp.sndL 2 𝕜 H₁ H₂
theorem linearAdditiveOp_def (A : H₁ →L[𝕜] H₂) :
    linearAdditiveOp A = A ∘L WithLp.fstL 2 𝕜 H₁ H₂ + WithLp.sndL 2 𝕜 H₁ H₂ := by rfl
@[simp, grind =] theorem linearAdditiveOp_apply (A : H₁ →L[𝕜] H₂) (z : WithLp 2 (H₁ × H₂)) :
    linearAdditiveOp A z = A z.fst + z.snd := by rfl
theorem linearAdditiveOp_toLp (A : H₁ →L[𝕜] H₂) (x : H₁) (e : H₂) :
    linearAdditiveOp A (WithLp.toLp 2 (x, e)) = A x + e := by rfl
theorem linearAdditiveOp_toLp_eq_additiveNoiseForward (A : H₁ →L[𝕜] H₂) (x : H₁) (e : H₂) :
    linearAdditiveOp A (WithLp.toLp 2 (x, e)) = additiveNoiseForward A x e :=
  (linearAdditiveOp_toLp A x e).trans (additiveNoiseForward_apply A x e).symm

/-- `linearAdditiveOp A` is surjective with continuous right inverse `y ↦ (0, y)`. -/
theorem linearAdditiveOp_surjective (A : H₁ →L[𝕜] H₂) :
    Function.Surjective (linearAdditiveOp A) := fun y ↦ ⟨WithLp.toLp 2 (0, y), by simp⟩
theorem range_linearAdditiveOp (A : H₁ →L[𝕜] H₂) :
    LinearMap.range (linearAdditiveOp A : WithLp 2 (H₁ × H₂) →ₗ[𝕜] H₂) = ⊤ :=
  LinearMap.range_eq_top.mpr (linearAdditiveOp_surjective A)
/-- The range of `linearAdditiveOp A` is closed (in fact the whole space `H₂`). -/
theorem isClosed_range_linearAdditiveOp (A : H₁ →L[𝕜] H₂) : IsClosed
    ((LinearMap.range (linearAdditiveOp A : WithLp 2 (H₁ × H₂) →ₗ[𝕜] H₂)) : Set H₂) :=
  (range_linearAdditiveOp A).symm ▸ isClosed_univ
end LinearAdditiveOpBasic

section LinearAdditiveProjection
variable {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]

theorem apply_moorePenrose_linearAdditiveOp (A : H₁ →L[𝕜] H₂) (y : H₂) :
    linearAdditiveOp A ((linearAdditiveOp A).moorePenrose
      (isClosed_range_linearAdditiveOp A) y) = y :=
  (linearAdditiveOp A).apply_moorePenrose_of_mem_range _ (range_linearAdditiveOp A ▸ trivial)

/-- Moore--Penrose orthogonal projection $P_{\mathcal{N}(F)} = \mathrm{id} - F^{\dagger} F$
onto the kernel of `linearAdditiveOp A`. -/
noncomputable def kernelProjection (A : H₁ →L[𝕜] H₂) :
    WithLp 2 (H₁ × H₂) →L[𝕜] WithLp 2 (H₁ × H₂) :=
  ContinuousLinearMap.id 𝕜 (WithLp 2 (H₁ × H₂)) -
    (linearAdditiveOp A).moorePenrose (isClosed_range_linearAdditiveOp A) ∘L linearAdditiveOp A
theorem kernelProjection_def (A : H₁ →L[𝕜] H₂) : kernelProjection A =
    ContinuousLinearMap.id 𝕜 (WithLp 2 (H₁ × H₂)) -
      (linearAdditiveOp A).moorePenrose (isClosed_range_linearAdditiveOp A) ∘L
        linearAdditiveOp A := by rfl
theorem kernelProjection_apply (A : H₁ →L[𝕜] H₂) (z : WithLp 2 (H₁ × H₂)) :
    kernelProjection A z = z - (linearAdditiveOp A).moorePenrose
      (isClosed_range_linearAdditiveOp A) (linearAdditiveOp A z) := by rfl
theorem linearAdditiveOp_kernelProjection (A : H₁ →L[𝕜] H₂) (z : WithLp 2 (H₁ × H₂)) :
    linearAdditiveOp A (kernelProjection A z) = 0 := by
  rw [kernelProjection_apply, map_sub, apply_moorePenrose_linearAdditiveOp, sub_self]
theorem kernelProjection_apply_mem_ker (A : H₁ →L[𝕜] H₂) (z : WithLp 2 (H₁ × H₂)) :
    kernelProjection A z ∈ (linearAdditiveOp A).toLinearMap.ker := by
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]; exact linearAdditiveOp_kernelProjection A z
theorem sub_kernelProjection_apply_mem_ker_orthogonal (A : H₁ →L[𝕜] H₂)
    (z : WithLp 2 (H₁ × H₂)) :
    z - kernelProjection A z ∈ (linearAdditiveOp A).toLinearMap.kerᗮ := by
  rw [kernelProjection_apply, sub_sub_cancel]
  exact (linearAdditiveOp A).moorePenrose_apply_mem_ker_orthogonal _ _

/-- The kernel of `linearAdditiveOp A` is closed and hence admits orthogonal projection. -/
theorem hasOrthogonalProjection_ker_linearAdditiveOp (A : H₁ →L[𝕜] H₂) :
    (linearAdditiveOp A).toLinearMap.ker.HasOrthogonalProjection :=
  let _ : CompleteSpace (linearAdditiveOp A).toLinearMap.ker :=
    (isClosed_singleton.preimage (linearAdditiveOp A).continuous).completeSpace_coe
  inferInstance

/-- `kernelProjection A` coincides with the Hilbert-space orthogonal projection onto
`ker (linearAdditiveOp A)`. -/
theorem kernelProjection_eq_starProjection_ker (A : H₁ →L[𝕜] H₂)
    [(linearAdditiveOp A).toLinearMap.ker.HasOrthogonalProjection] :
    kernelProjection A = (linearAdditiveOp A).toLinearMap.ker.starProjection := by
  ext z; rw [kernelProjection_apply]
  have hcomp := DFunLike.congr_fun
    ((linearAdditiveOp A).moorePenrose_comp_eq_starProjection_ker_orthogonal
      (isClosed_range_linearAdditiveOp A)) z
  rw [ContinuousLinearMap.comp_apply] at hcomp
  rw [hcomp, Submodule.starProjection_orthogonal_val, sub_sub_cancel]

/-- Reflection $(x, e) - 2 P_{\mathcal{N}(F)}(x, e)$ of `(x, e)` across the orthogonal
complement of `ker (linearAdditiveOp A)` (`eq:reflected_null`). -/
noncomputable def reflectedPair (A : H₁ →L[𝕜] H₂) (x : H₁) (e : H₂) : WithLp 2 (H₁ × H₂) :=
  WithLp.toLp 2 (x, e) - (2 : 𝕜) • kernelProjection A (WithLp.toLp 2 (x, e))
theorem reflectedPair_def (A : H₁ →L[𝕜] H₂) (x : H₁) (e : H₂) : reflectedPair A x e =
    WithLp.toLp 2 (x, e) - (2 : 𝕜) • kernelProjection A (WithLp.toLp 2 (x, e)) := by rfl
theorem reflectedPair_apply (A : H₁ →L[𝕜] H₂) (x : H₁) (e : H₂) : reflectedPair A x e =
    WithLp.toLp 2 (x, e) - (2 : 𝕜) • kernelProjection A (WithLp.toLp 2 (x, e)) := by rfl

/-- The reflected pair produces the exact same noisy measurement `A x + e`. -/
theorem linearAdditiveOp_reflectedPair (A : H₁ →L[𝕜] H₂) (x : H₁) (e : H₂) :
    A (reflectedPair A x e).fst + (reflectedPair A x e).snd = A x + e := by
  rw [← linearAdditiveOp_apply A, reflectedPair_apply, map_sub, map_smul,
    linearAdditiveOp_kernelProjection, smul_zero, sub_zero, linearAdditiveOp_toLp]
theorem reflectedSignal_eq (A : H₁ →L[𝕜] H₂) (x : H₁) (e : H₂) : (reflectedPair A x e).fst =
    x - (2 : 𝕜) • (kernelProjection A (WithLp.toLp 2 (x, e))).fst := by
  rw [reflectedPair_apply, WithLp.sub_fst, WithLp.smul_fst, WithLp.toLp_fst]
theorem reflectedNoise_eq (A : H₁ →L[𝕜] H₂) (x : H₁) (e : H₂) : (reflectedPair A x e).snd =
    e - (2 : 𝕜) • (kernelProjection A (WithLp.toLp 2 (x, e))).snd := by
  rw [reflectedPair_apply, WithLp.sub_snd, WithLp.smul_snd, WithLp.toLp_snd]
theorem sub_reflectedSignal_eq (A : H₁ →L[𝕜] H₂) (x : H₁) (e : H₂) :
    x - (reflectedPair A x e).fst =
      (2 : 𝕜) • (kernelProjection A (WithLp.toLp 2 (x, e))).fst := by
  rw [reflectedSignal_eq, sub_sub_cancel]

/-- The midpoint `x - v` equals the first component of the Moore--Penrose reconstruction
`F†(A x + e)`. -/
theorem reflectedSignal_midpoint_moorePenrose (A : H₁ →L[𝕜] H₂) (x : H₁) (e : H₂) :
    x - (kernelProjection A (WithLp.toLp 2 (x, e))).fst =
      ((linearAdditiveOp A).moorePenrose (isClosed_range_linearAdditiveOp A) (A x + e)).fst := by
  rw [kernelProjection_apply, WithLp.sub_fst, WithLp.toLp_fst, sub_sub_cancel,
    linearAdditiveOp_toLp]

/-- The reflected residual `x' - π₁(F†(A x + e))` equals `-v`. -/
theorem reflectedSignal_sub_moorePenrose (A : H₁ →L[𝕜] H₂) (x : H₁) (e : H₂) :
    (reflectedPair A x e).fst -
      ((linearAdditiveOp A).moorePenrose (isClosed_range_linearAdditiveOp A) (A x + e)).fst =
      -(kernelProjection A (WithLp.toLp 2 (x, e))).fst := by
  rw [← reflectedSignal_midpoint_moorePenrose A x e, reflectedSignal_eq, two_smul]; abel
end LinearAdditiveProjection

/-! ### 2. Symmetrized dataset and fast lower bound (`lem:lemmasym`) -/

private lemma inv_sum_rpow_nonneg {M : ℕ} (f : Fin M → ℝ) (hf : ∀ m, 0 ≤ f m) (p : ℝ) :
    0 ≤ (M : ℝ)⁻¹ * ∑ m : Fin M, (f m) ^ p :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg M))
    (Finset.sum_nonneg fun m _ ↦ Real.rpow_nonneg (hf m) p)

section SeminormReconError
variable {𝕜 H₁ H₂ : Type*} [NormedField 𝕜] [NormedAddCommGroup H₁] [NormedSpace 𝕜 H₁]

private lemma seminorm_neg_eq (pNorm : Seminorm 𝕜 H₁) (z : H₁) : pNorm (-z) = pNorm z := by
  rw [← neg_one_smul 𝕜 z, map_smul_eq_mul, norm_neg, norm_one, one_mul]

/-- Empirical $L^p$ reconstruction error measured with an arbitrary pseudo-norm
`pNorm : Seminorm 𝕜 H₁`. -/
noncomputable def seminormReconError {M : ℕ} (pNorm : Seminorm 𝕜 H₁)
    (D : Fin M → H₁ × H₂) (φ : H₂ → H₁) (p : ℝ) : ℝ :=
  ((M : ℝ)⁻¹ * ∑ m : Fin M, (pNorm ((D m).1 - φ (D m).2)) ^ p) ^ (1 / p)
theorem seminormReconError_def {M : ℕ} (pNorm : Seminorm 𝕜 H₁) :
    seminormReconError (𝕜 := 𝕜) (H₁ := H₁) (H₂ := H₂) (M := M) pNorm = fun D φ p ↦
      ((M : ℝ)⁻¹ * ∑ m : Fin M, (pNorm ((D m).1 - φ (D m).2)) ^ p) ^ (1 / p) := by rfl
theorem seminormReconError_apply {M : ℕ} (pNorm : Seminorm 𝕜 H₁)
    (D : Fin M → H₁ × H₂) (φ : H₂ → H₁) (p : ℝ) : seminormReconError pNorm D φ p =
    ((M : ℝ)⁻¹ * ∑ m : Fin M, (pNorm ((D m).1 - φ (D m).2)) ^ p) ^ (1 / p) := by rfl
theorem seminormReconError_nonneg {M : ℕ} (pNorm : Seminorm 𝕜 H₁)
    (D : Fin M → H₁ × H₂) (φ : H₂ → H₁) (p : ℝ) : 0 ≤ seminormReconError pNorm D φ p :=
  Real.rpow_nonneg (inv_sum_rpow_nonneg _ (fun _ ↦ apply_nonneg pNorm _) p) _
theorem seminormReconError_rpow_eq {M : ℕ} (pNorm : Seminorm 𝕜 H₁)
    (D : Fin M → H₁ × H₂) (φ : H₂ → H₁) {p : ℝ} (hp : 0 < p) :
    (seminormReconError pNorm D φ p) ^ p =
      (M : ℝ)⁻¹ * ∑ m : Fin M, (pNorm ((D m).1 - φ (D m).2)) ^ p := by
  rw [seminormReconError_apply, one_div]
  exact Real.rpow_inv_rpow (inv_sum_rpow_nonneg _ (fun _ ↦ apply_nonneg pNorm _) p) hp.ne'

/-- When `pNorm = normSeminorm 𝕜 H₁`, `seminormReconError` agrees with
`singleEmpiricalReconError`. -/
@[simp, grind =] theorem seminormReconError_normSeminorm_eq_singleEmpiricalReconError {M : ℕ}
    (D : Fin M → H₁ × H₂) (φ : H₂ → H₁) (p : ℝ) :
    seminormReconError (normSeminorm 𝕜 H₁) D φ p = singleEmpiricalReconError D φ p := by
  rw [seminormReconError_apply, singleEmpiricalReconError_apply]
  simp_rw [coe_normSeminorm, ← dist_eq_norm]
end SeminormReconError

section SymmetrizedLowerBound
variable {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]

/-- Extended symmetrized dataset $\mathcal{D}_M$ of size `M' + M'` pairing each `(x_m, y_m)`
with its reflection `(x'_m, y_m)` (`eq:reflected_null`). -/
noncomputable def symmetrizedDataset {M' : ℕ} (A : H₁ →L[𝕜] H₂)
    (x : Fin M' → H₁) (e : Fin M' → H₂) : Fin (M' + M') → H₁ × H₂ :=
  Fin.addCases (fun m ↦ (x m, A (x m) + e m))
    (fun m ↦ ((reflectedPair A (x m) (e m)).fst, A (x m) + e m))
theorem symmetrizedDataset_def {M' : ℕ} (A : H₁ →L[𝕜] H₂) (x : Fin M' → H₁) (e : Fin M' → H₂) :
    symmetrizedDataset A x e = Fin.addCases (fun m ↦ (x m, A (x m) + e m))
      (fun m ↦ ((reflectedPair A (x m) (e m)).fst, A (x m) + e m)) := by rfl
theorem symmetrizedDataset_apply {M' : ℕ} (A : H₁ →L[𝕜] H₂) (x : Fin M' → H₁) (e : Fin M' → H₂)
    (i : Fin (M' + M')) : symmetrizedDataset A x e i = Fin.addCases (fun m ↦ (x m, A (x m) + e m))
      (fun m ↦ ((reflectedPair A (x m) (e m)).fst, A (x m) + e m)) i := by rfl
@[simp, grind =] theorem symmetrizedDataset_castAdd {M' : ℕ} (A : H₁ →L[𝕜] H₂)
    (x : Fin M' → H₁) (e : Fin M' → H₂) (m : Fin M') :
    symmetrizedDataset A x e (Fin.castAdd M' m) = (x m, A (x m) + e m) := by
  rw [symmetrizedDataset_apply, Fin.addCases_left]
@[simp, grind =] theorem symmetrizedDataset_natAdd {M' : ℕ} (A : H₁ →L[𝕜] H₂)
    (x : Fin M' → H₁) (e : Fin M' → H₂) (m : Fin M') :
    symmetrizedDataset A x e (m.addNat M') =
      ((reflectedPair A (x m) (e m)).fst, A (x m) + e m) := by
  rw [← Fin.natAdd_eq_addNat, symmetrizedDataset_apply, Fin.addCases_right]

/-- Average symmetric kernel size $\mathrm{SKersize}(F, \mathcal{M}_1, \mathcal{E}, p)_M$
(`lem:lemmasym`). -/
noncomputable def symmetricAverageKernelSize {M' : ℕ} (pNorm : Seminorm 𝕜 H₁)
    (A : H₁ →L[𝕜] H₂) (x : Fin M' → H₁) (e : Fin M' → H₂) (p : ℝ) : ℝ :=
  ((M' : ℝ)⁻¹ * ∑ m : Fin M',
    (pNorm (kernelProjection A (WithLp.toLp 2 (x m, e m))).fst) ^ p) ^ (1 / p)
theorem symmetricAverageKernelSize_def {M' : ℕ} (pNorm : Seminorm 𝕜 H₁) (A : H₁ →L[𝕜] H₂) :
    symmetricAverageKernelSize (M' := M') pNorm A = fun x e p ↦ ((M' : ℝ)⁻¹ * ∑ m : Fin M',
      (pNorm (kernelProjection A (WithLp.toLp 2 (x m, e m))).fst) ^ p) ^ (1 / p) := by rfl
theorem symmetricAverageKernelSize_apply {M' : ℕ} (pNorm : Seminorm 𝕜 H₁)
    (A : H₁ →L[𝕜] H₂) (x : Fin M' → H₁) (e : Fin M' → H₂) (p : ℝ) :
    symmetricAverageKernelSize pNorm A x e p = ((M' : ℝ)⁻¹ * ∑ m : Fin M',
      (pNorm (kernelProjection A (WithLp.toLp 2 (x m, e m))).fst) ^ p) ^ (1 / p) := by rfl
theorem symmetricAverageKernelSize_nonneg {M' : ℕ} (pNorm : Seminorm 𝕜 H₁)
    (A : H₁ →L[𝕜] H₂) (x : Fin M' → H₁) (e : Fin M' → H₂) (p : ℝ) :
    0 ≤ symmetricAverageKernelSize pNorm A x e p :=
  Real.rpow_nonneg (inv_sum_rpow_nonneg _ (fun _ ↦ apply_nonneg pNorm _) p) _
theorem symmetricAverageKernelSize_rpow_eq {M' : ℕ} (pNorm : Seminorm 𝕜 H₁)
    (A : H₁ →L[𝕜] H₂) (x : Fin M' → H₁) (e : Fin M' → H₂) {p : ℝ} (hp : 0 < p) :
    (symmetricAverageKernelSize pNorm A x e p) ^ p = (M' : ℝ)⁻¹ * ∑ m : Fin M',
      (pNorm (kernelProjection A (WithLp.toLp 2 (x m, e m))).fst) ^ p := by
  rw [symmetricAverageKernelSize_apply, one_div]
  exact Real.rpow_inv_rpow (inv_sum_rpow_nonneg _ (fun _ ↦ apply_nonneg pNorm _) p) hp.ne'

private lemma inv_double_mul_two (M' : ℕ) (s : ℝ) (hs : M' = 0 → s = 0) :
    ((M' + M' : ℕ) : ℝ)⁻¹ * (2 * s) = (M' : ℝ)⁻¹ * s := by
  rcases Nat.eq_zero_or_pos M' with rfl | hM'
  · simp [hs rfl]
  · have : (0 : ℝ) < M' := Nat.cast_pos.mpr hM'; rw [Nat.cast_add, ← two_mul]; field_simp

private lemma two_mul_seminorm_ker_rpow_le (pNorm : Seminorm 𝕜 H₁)
    (A : H₁ →L[𝕜] H₂) (x : H₁) (e : H₂) (z : H₁) {p : ℝ} (hp : 1 ≤ p) :
    2 * (pNorm (kernelProjection A (WithLp.toLp 2 (x, e))).fst) ^ p ≤
      (pNorm (x - z)) ^ p + (pNorm ((reflectedPair A x e).fst - z)) ^ p := by
  set v := (kernelProjection A (WithLp.toLp 2 (x, e))).fst
  set x' := (reflectedPair A x e).fst
  have hsmul : pNorm ((2 : 𝕜) • v) = 2 * pNorm v := by
    rw [map_smul_eq_mul]
    simpa only [Nat.cast_ofNat] using congrArg (· * pNorm v) (RCLike.norm_natCast (K := 𝕜) 2)
  have hnorm : 2 * pNorm v ≤ pNorm (x - z) + pNorm (x' - z) := by
    have hv : (2 : 𝕜) • v = (x - z) + (z - x') := by rw [← sub_reflectedSignal_eq A x e]; abel
    rw [← hsmul, hv, ← seminorm_neg_eq pNorm (x' - z), neg_sub]; exact map_add_le_add pNorm _ _
  have h12 : (2 : ℝ) ^ p * (pNorm v) ^ p ≤
      (2 : ℝ) ^ (p - 1) * ((pNorm (x - z)) ^ p + (pNorm (x' - z)) ^ p) := by
    rw [← Real.mul_rpow (by norm_num) (apply_nonneg pNorm v)]
    refine (Real.rpow_le_rpow (mul_nonneg (by norm_num) (apply_nonneg pNorm v))
      hnorm (by linarith)).trans ?_
    exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow
      ⟨pNorm (x - z), apply_nonneg pNorm _⟩ ⟨pNorm (x' - z), apply_nonneg pNorm _⟩ hp
  exact le_of_mul_le_mul_left (by
    have h2 : (2 : ℝ) ^ (p - 1) * 2 = (2 : ℝ) ^ p := by
      conv_rhs => rw [show p = (p - 1) + 1 by ring, Real.rpow_add (by norm_num), Real.rpow_one]
    rw [← mul_assoc, h2]; exact h12) (Real.rpow_pos_of_pos (by norm_num) _)

/-- Fast lower bound (`lem:lemmasym` (i)): for `1 ≤ p` and any decoder `φ : H₂ → H₁`, the
average symmetric kernel size bounds the empirical `pNorm`-reconstruction error on the
symmetrized dataset from below. -/
theorem symmetricAverageKernelSize_le_seminormReconError {M' : ℕ} (pNorm : Seminorm 𝕜 H₁)
    (A : H₁ →L[𝕜] H₂) (x : Fin M' → H₁) (e : Fin M' → H₂) (φ : H₂ → H₁) {p : ℝ} (hp : 1 ≤ p) :
    symmetricAverageKernelSize pNorm A x e p ≤
      seminormReconError pNorm (symmetrizedDataset A x e) φ p := by
  have hsum : 2 * ∑ m : Fin M', (pNorm (kernelProjection A (WithLp.toLp 2 (x m, e m))).fst) ^ p ≤
      ∑ m : Fin (M' + M'), (pNorm ((symmetrizedDataset A x e m).1 -
        φ (symmetrizedDataset A x e m).2)) ^ p := by
    rw [Fin.sum_univ_add, Finset.mul_sum]
    simp only [Fin.natAdd_eq_addNat, symmetrizedDataset_castAdd, symmetrizedDataset_natAdd,
      ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun m _ ↦
      two_mul_seminorm_ker_rpow_le pNorm A (x m) (e m) (φ (A (x m) + e m)) hp
  rw [symmetricAverageKernelSize_apply, seminormReconError_apply]
  refine Real.rpow_le_rpow (inv_sum_rpow_nonneg _ (fun _ ↦ apply_nonneg pNorm _) p) ?_
    (one_div_pos.mpr (by linarith)).le
  rw [← inv_double_mul_two M' _ (fun h ↦ by subst h; simp)]
  exact mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- Set-valued extension of `lem:lemmasym` (i) for `normSeminorm`: `symmetricAverageKernelSize`
also lower bounds the Hausdorff reconstruction error of any nonempty bounded set-valued decoder
on `symmetrizedDataset A x e`. -/
theorem symmetricAverageKernelSize_le_empiricalReconError {M' : ℕ}
    (A : H₁ →L[𝕜] H₂) (x : Fin M' → H₁) (e : Fin M' → H₂) (φ : H₂ → Set H₁) {p : ℝ} (hp : 1 ≤ p)
    (hφ : ∀ m : Fin M',
      (φ (A (x m) + e m)).Nonempty ∧ Bornology.IsBounded (φ (A (x m) + e m))) :
    symmetricAverageKernelSize (normSeminorm 𝕜 H₁) A x e p ≤
      empiricalReconError (symmetrizedDataset A x e) φ p := by
  choose z hz using fun m ↦ (hφ m).1
  classical
  let ψy : H₂ → H₁ := fun y ↦ if hy : ∃ m : Fin M', A (x m) + e m = y then z hy.choose else 0
  have hsingle := symmetricAverageKernelSize_le_seminormReconError (normSeminorm 𝕜 H₁) A x e ψy hp
  rw [seminormReconError_normSeminorm_eq_singleEmpiricalReconError,
    singleEmpiricalReconError_apply] at hsingle
  rw [empiricalReconError_apply]
  refine hsingle.trans (Real.rpow_le_rpow (inv_sum_rpow_nonneg _ (fun _ ↦ dist_nonneg) p)
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ ?_)
      (inv_nonneg.mpr (Nat.cast_nonneg _))) (one_div_pos.mpr (by linarith)).le)
  have hex : ∃ i : Fin M', A (x i) + e i = (symmetrizedDataset A x e m).2 := Fin.addCases
    (fun i ↦ ⟨i, by rw [symmetrizedDataset_castAdd]⟩)
    (fun i ↦ ⟨i, by rw [Fin.natAdd_eq_addNat, symmetrizedDataset_natAdd]⟩) m
  exact Real.rpow_le_rpow dist_nonneg (dist_le_hausdorffDist_of_mem
    (hex.choose_spec ▸ (hφ hex.choose).2)
    (by simpa only [ψy, hex, ↓reduceDIte, hex.choose_spec] using hz hex.choose)) (by linarith)

/-- The Moore--Penrose decoder `θ(y) = (F† y).fst` attains exact equality with
`symmetricAverageKernelSize` on `symmetrizedDataset A x e` for every `p : ℝ`. -/
theorem seminormReconError_symmetrizedDataset_moorePenrose {M' : ℕ} (pNorm : Seminorm 𝕜 H₁)
    (A : H₁ →L[𝕜] H₂) (x : Fin M' → H₁) (e : Fin M' → H₂) (p : ℝ) :
    seminormReconError pNorm (symmetrizedDataset A x e)
      (fun y ↦ ((linearAdditiveOp A).moorePenrose (isClosed_range_linearAdditiveOp A) y).fst) p =
      symmetricAverageKernelSize pNorm A x e p := by
  rw [seminormReconError_apply, symmetricAverageKernelSize_apply]
  have hsum : ∑ m : Fin (M' + M'), (pNorm ((symmetrizedDataset A x e m).1 -
      ((linearAdditiveOp A).moorePenrose (isClosed_range_linearAdditiveOp A)
        (symmetrizedDataset A x e m).2).fst)) ^ p =
      2 * ∑ m : Fin M', (pNorm (kernelProjection A (WithLp.toLp 2 (x m, e m))).fst) ^ p := by
    rw [Fin.sum_univ_add, Finset.mul_sum]
    simp only [Fin.natAdd_eq_addNat, symmetrizedDataset_castAdd, symmetrizedDataset_natAdd,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [reflectedSignal_sub_moorePenrose A (x m) (e m),
      ← reflectedSignal_midpoint_moorePenrose A (x m) (e m), sub_sub_cancel,
      seminorm_neg_eq, two_mul]
  rw [hsum, inv_double_mul_two M' _ (fun h ↦ by subst h; simp)]

/-- Exact characterization of the single-valued `pNorm`-accuracy limit on `symmetrizedDataset`
(`lem:lemmasym` (ii)). -/
theorem symmetricAverageKernelSize_accuracyLimit_eq {M' : ℕ} (pNorm : Seminorm 𝕜 H₁)
    (A : H₁ →L[𝕜] H₂) (x : Fin M' → H₁) (e : Fin M' → H₂) {p : ℝ} (hp : 1 ≤ p) :
    sInf {r : ℝ | ∃ φ : H₂ → H₁, r = seminormReconError pNorm (symmetrizedDataset A x e) φ p} =
      symmetricAverageKernelSize pNorm A x e p := by
  have hθ : symmetricAverageKernelSize pNorm A x e p ∈
      {r : ℝ | ∃ φ : H₂ → H₁, r = seminormReconError pNorm (symmetrizedDataset A x e) φ p} :=
    ⟨_, (seminormReconError_symmetrizedDataset_moorePenrose pNorm A x e p).symm⟩
  exact le_antisymm (csInf_le ⟨0, fun _ ⟨φ, hr⟩ ↦ hr ▸ seminormReconError_nonneg pNorm _ φ p⟩ hθ)
    (le_csInf ⟨_, hθ⟩ fun _ ⟨φ, hr⟩ ↦
      hr ▸ symmetricAverageKernelSize_le_seminormReconError pNorm A x e φ hp)

/-- Fast lower and upper bounds (`lem:lemmasym` (ii)) for the empirical `pNorm`-accuracy limit
on `symmetrizedDataset`, together with exact optimality via the Moore--Penrose decoder. -/
theorem symmetricAverageKernelSize_accuracyLimit_bounds {M' : ℕ} (pNorm : Seminorm 𝕜 H₁)
    (A : H₁ →L[𝕜] H₂) (x : Fin M' → H₁) (e : Fin M' → H₂) {p : ℝ} (hp : 1 ≤ p) :
    let L_inf := sInf {r : ℝ | ∃ φ : H₂ → H₁,
      r = seminormReconError pNorm (symmetrizedDataset A x e) φ p}
    symmetricAverageKernelSize pNorm A x e p ≤ L_inf ∧
      L_inf ≤ 2 * symmetricAverageKernelSize pNorm A x e p ∧
      L_inf = symmetricAverageKernelSize pNorm A x e p := by
  intro L_inf; have heq := symmetricAverageKernelSize_accuracyLimit_eq pNorm A x e hp
  exact ⟨heq.ge, heq ▸ by linarith [symmetricAverageKernelSize_nonneg pNorm A x e p], heq⟩

/-- Specialization of `lem:lemmasym` (ii) to `singleAccuracyLimit` under the Hilbert norm. -/
theorem symmetricAverageKernelSize_singleAccuracyLimit_eq {M' : ℕ}
    (A : H₁ →L[𝕜] H₂) (x : Fin M' → H₁) (e : Fin M' → H₂) {p : ℝ} (hp : 1 ≤ p) :
    singleAccuracyLimit (symmetrizedDataset A x e) p =
      symmetricAverageKernelSize (normSeminorm 𝕜 H₁) A x e p := by
  rw [singleAccuracyLimit_apply]
  simpa only [seminormReconError_normSeminorm_eq_singleEmpiricalReconError] using
    symmetricAverageKernelSize_accuracyLimit_eq (normSeminorm 𝕜 H₁) A x e hp

/-- Specialization of `lem:lemmasym` (ii) to the set-valued `accuracyLimit` under the Hilbert
norm. -/
theorem symmetricAverageKernelSize_setAccuracyLimit_bounds {M' : ℕ}
    (A : H₁ →L[𝕜] H₂) (x : Fin M' → H₁) (e : Fin M' → H₂) {p : ℝ} (hp : 1 ≤ p) :
    symmetricAverageKernelSize (normSeminorm 𝕜 H₁) A x e p ≤
      accuracyLimit (symmetrizedDataset A x e) p ∧
    accuracyLimit (symmetrizedDataset A x e) p ≤
      2 * symmetricAverageKernelSize (normSeminorm 𝕜 H₁) A x e p ∧
    accuracyLimit (symmetrizedDataset A x e) p =
      symmetricAverageKernelSize (normSeminorm 𝕜 H₁) A x e p := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hle : symmetricAverageKernelSize (normSeminorm 𝕜 H₁) A x e p ≤
      accuracyLimit (symmetrizedDataset A x e) p := by
    rw [accuracyLimit_apply]
    refine le_csInf ⟨_, fun _ ↦ ({0} : Set H₁),
      fun _ ↦ ⟨Set.singleton_nonempty _, Bornology.isBounded_singleton⟩, rfl⟩ ?_
    rintro _ ⟨φ, hφ, rfl⟩
    refine symmetricAverageKernelSize_le_empiricalReconError A x e φ hp fun m ↦ ?_
    simpa [symmetrizedDataset_castAdd] using hφ (Fin.castAdd M' m)
  have hge : accuracyLimit (symmetrizedDataset A x e) p ≤
      symmetricAverageKernelSize (normSeminorm 𝕜 H₁) A x e p :=
    (accuracyLimit_le_singleAccuracyLimit (symmetrizedDataset A x e) hp0).trans_eq
      (symmetricAverageKernelSize_singleAccuracyLimit_eq A x e hp)
  have heq : accuracyLimit (symmetrizedDataset A x e) p =
      symmetricAverageKernelSize (normSeminorm 𝕜 H₁) A x e p := le_antisymm hge hle
  exact ⟨heq.ge,
    heq ▸ by linarith [symmetricAverageKernelSize_nonneg (normSeminorm 𝕜 H₁) A x e p], heq⟩

/-- Bridge from a symmetrized sample collection to a `FeasibleAllocation` of block size `2`,
assuming each reflected signal and noise pair remains inside `M₁` and `E`. -/
noncomputable def feasibleAllocation_of_symmetrized {M' : ℕ} (A : H₁ →L[𝕜] H₂)
    {M₁ : Set H₁} {E : Set H₂} (x : Fin M' → H₁) (e : Fin M' → H₂)
    (hx_mem : ∀ m : Fin M', x m ∈ M₁) (he_mem : ∀ m : Fin M', e m ∈ E)
    (hx_refl : ∀ m : Fin M', (reflectedPair A (x m) (e m)).fst ∈ M₁)
    (he_refl : ∀ m : Fin M', (reflectedPair A (x m) (e m)).snd ∈ E) :
    FeasibleAllocation (additiveNoiseForward A) M₁ E M' (fun _ ↦ 2) where
  y m := A (x m) + e m
  x m i := if i = 0 then x m else (reflectedPair A (x m) (e m)).fst
  e m i := if i = 0 then e m else (reflectedPair A (x m) (e m)).snd
  hx_mem m i := by fin_cases i; exacts [hx_mem m, hx_refl m]
  he_mem m i := by fin_cases i; exacts [he_mem m, he_refl m]
  hF_eq m i := by
    fin_cases i
    · simp [additiveNoiseForward_apply]
    · simp [additiveNoiseForward_apply, linearAdditiveOp_reflectedPair]

private lemma sum_feasibleAllocation_of_symmetrized {M' : ℕ} (A : H₁ →L[𝕜] H₂)
    {M₁ : Set H₁} {E : Set H₂} (x : Fin M' → H₁) (e : Fin M' → H₂)
    (hx_mem : ∀ m, x m ∈ M₁) (he_mem : ∀ m, e m ∈ E)
    (hx_refl : ∀ m, (reflectedPair A (x m) (e m)).fst ∈ M₁)
    (he_refl : ∀ m, (reflectedPair A (x m) (e m)).snd ∈ E) (f : H₁ × H₂ → ℝ) :
    ∑ m : Fin
        (feasibleAllocation_of_symmetrized A x e hx_mem he_mem hx_refl he_refl).totalSamples,
        f ((feasibleAllocation_of_symmetrized A x e hx_mem he_mem hx_refl he_refl).dataset m) =
      ∑ m : Fin (M' + M'), f (symmetrizedDataset A x e m) := by
  rw [FeasibleAllocation.sum_dataset _ f, Fin.sum_univ_add]
  simp only [Fin.natAdd_eq_addNat, symmetrizedDataset_castAdd, symmetrizedDataset_natAdd,
    Fin.sum_univ_two]
  rw [Finset.sum_add_distrib]; rfl

/-- The average kernel size of `feasibleAllocation_of_symmetrized` equals twice the symmetric
average kernel size under the Hilbert norm. -/
theorem averageKernelSize_feasibleAllocation_of_symmetrized {M' : ℕ} (A : H₁ →L[𝕜] H₂)
    {M₁ : Set H₁} {E : Set H₂} (x : Fin M' → H₁) (e : Fin M' → H₂)
    (hx_mem : ∀ m : Fin M', x m ∈ M₁) (he_mem : ∀ m : Fin M', e m ∈ E)
    (hx_refl : ∀ m : Fin M', (reflectedPair A (x m) (e m)).fst ∈ M₁)
    (he_refl : ∀ m : Fin M', (reflectedPair A (x m) (e m)).snd ∈ E)
    {p : ℝ} (hp : 0 < p) :
    averageKernelSize
      (feasibleAllocation_of_symmetrized A x e hx_mem he_mem hx_refl he_refl) p =
      2 * symmetricAverageKernelSize (normSeminorm 𝕜 H₁) A x e p := by
  let alloc := feasibleAllocation_of_symmetrized A x e hx_mem he_mem hx_refl he_refl
  have hpair : ∀ m : Fin M', ∑ q ∈ Finset.univ.filter (fun q : Fin 2 × Fin 2 ↦ q.1 < q.2),
      (dist (alloc.x m q.1) (alloc.x m q.2)) ^ p = (2 : ℝ) ^ p * ((normSeminorm 𝕜 H₁)
        (kernelProjection A (WithLp.toLp 2 (x m, e m))).fst) ^ p := fun m ↦ by
    rw [show Finset.univ.filter (fun q : Fin 2 × Fin 2 ↦ q.1 < q.2) = {(0, 1)} by decide,
      Finset.sum_singleton]
    change (dist (x m) (reflectedPair A (x m) (e m)).fst) ^ p = _
    rw [dist_eq_norm, sub_reflectedSignal_eq, norm_smul, coe_normSeminorm,
      show ‖(2 : 𝕜)‖ = 2 by simp, Real.mul_rpow (by norm_num) (norm_nonneg _)]
  have hpow : (averageKernelSize alloc p) ^ p =
      (2 * symmetricAverageKernelSize (normSeminorm 𝕜 H₁) A x e p) ^ p := by
    rw [averageKernelSize_pow_eq_of_const (fun _ ↦ rfl) alloc hp,
      Real.mul_rpow (by norm_num) (symmetricAverageKernelSize_nonneg _ _ _ _ _),
      symmetricAverageKernelSize_rpow_eq _ _ _ _ hp]
    simp only [Nat.cast_ofNat, show (2 : ℝ) / (2 * (2 - 1)) = 1 by norm_num, one_mul,
      hpair, ← Finset.mul_sum]; ring
  have hb : 0 ≤ 2 * symmetricAverageKernelSize (normSeminorm 𝕜 H₁) A x e p :=
    mul_nonneg zero_le_two (symmetricAverageKernelSize_nonneg _ _ _ _ _)
  simpa only [Real.rpow_rpow_inv (averageKernelSize_nonneg alloc p) hp.ne',
    Real.rpow_rpow_inv hb hp.ne'] using congrArg (· ^ p⁻¹) hpow

/-- The single-valued empirical error on `alloc.dataset` equals the single-valued empirical
error on `symmetrizedDataset A x e`. -/
theorem singleEmpiricalReconError_feasibleAllocation_of_symmetrized {M' : ℕ} (A : H₁ →L[𝕜] H₂)
    {M₁ : Set H₁} {E : Set H₂} (x : Fin M' → H₁) (e : Fin M' → H₂)
    (hx_mem : ∀ m : Fin M', x m ∈ M₁) (he_mem : ∀ m : Fin M', e m ∈ E)
    (hx_refl : ∀ m : Fin M', (reflectedPair A (x m) (e m)).fst ∈ M₁)
    (he_refl : ∀ m : Fin M', (reflectedPair A (x m) (e m)).snd ∈ E) (φ : H₂ → H₁) (p : ℝ) :
    singleEmpiricalReconError
      (feasibleAllocation_of_symmetrized A x e hx_mem he_mem hx_refl he_refl).dataset φ p =
      singleEmpiricalReconError (symmetrizedDataset A x e) φ p := by
  let alloc := feasibleAllocation_of_symmetrized A x e hx_mem he_mem hx_refl he_refl
  rw [singleEmpiricalReconError_apply, singleEmpiricalReconError_apply]
  exact congrArg (· ^ (1 / p)) (congrArg₂ (· * ·)
    (congrArg (fun n : ℕ ↦ (n : ℝ)⁻¹) (by simp [mul_two]))
    (sum_feasibleAllocation_of_symmetrized A x e hx_mem he_mem hx_refl he_refl
      (fun q ↦ (dist q.1 (φ q.2)) ^ p)))

/-- Specialization of `lem:lemmasym` (i) to a complex matrix operator
`A : Matrix (Fin d₂) (Fin d₁) ℂ`. -/
theorem matrixAdditiveLowerBound {d₁ d₂ M' : ℕ} (pNorm : Seminorm ℂ (EuclideanSpace ℂ (Fin d₁)))
    (A : Matrix (Fin d₂) (Fin d₁) ℂ) (x : Fin M' → EuclideanSpace ℂ (Fin d₁))
    (e : Fin M' → EuclideanSpace ℂ (Fin d₂))
    (φ : EuclideanSpace ℂ (Fin d₂) → EuclideanSpace ℂ (Fin d₁)) {p : ℝ} (hp : 1 ≤ p) :
    symmetricAverageKernelSize pNorm A.toEuclideanLin.toContinuousLinearMap x e p ≤
      seminormReconError pNorm
        (symmetrizedDataset A.toEuclideanLin.toContinuousLinearMap x e) φ p :=
  symmetricAverageKernelSize_le_seminormReconError pNorm _ x e φ hp

/-- Specialization of `lem:lemmasym` (ii) to a complex matrix operator
`A : Matrix (Fin d₂) (Fin d₁) ℂ`. -/
theorem matrixAdditiveAccuracyLimit_bounds {d₁ d₂ M' : ℕ}
    (pNorm : Seminorm ℂ (EuclideanSpace ℂ (Fin d₁))) (A : Matrix (Fin d₂) (Fin d₁) ℂ)
    (x : Fin M' → EuclideanSpace ℂ (Fin d₁)) (e : Fin M' → EuclideanSpace ℂ (Fin d₂))
    {p : ℝ} (hp : 1 ≤ p) :
    let Aop := A.toEuclideanLin.toContinuousLinearMap
    let L_inf := sInf {r : ℝ | ∃ φ : EuclideanSpace ℂ (Fin d₂) → EuclideanSpace ℂ (Fin d₁),
      r = seminormReconError pNorm (symmetrizedDataset Aop x e) φ p}
    symmetricAverageKernelSize pNorm Aop x e p ≤ L_inf ∧
      L_inf ≤ 2 * symmetricAverageKernelSize pNorm Aop x e p ∧
      L_inf = symmetricAverageKernelSize pNorm Aop x e p :=
  symmetricAverageKernelSize_accuracyLimit_bounds pNorm _ x e hp
end SymmetrizedLowerBound

/-! ### 3. Applied forward models and linear-algebraic sharpness witness -/

section LocalizationMicroscopy

/-- Signal domain $\mathcal{M}_1 = \mathcal{V} \times [0, C_{\max}] \times [0, h_{\max}]
\subset \mathbb{R}^5$ for localization microscopy (`eq:forwardmicro`). -/
def microscopySignalSet (V : Set (EuclideanSpace ℝ (Fin 3))) (Cmax hmax : ℝ) :
    Set (EuclideanSpace ℝ (Fin 5)) :=
  {θ | (WithLp.toLp 2 (fun i : Fin 3 ↦ θ (Fin.castAdd 2 i))) ∈ V ∧
    θ 3 ∈ Set.Icc 0 Cmax ∧ θ 4 ∈ Set.Icc 0 hmax}
theorem microscopySignalSet_def (V : Set (EuclideanSpace ℝ (Fin 3))) (Cmax hmax : ℝ) :
    microscopySignalSet V Cmax hmax = {θ | (WithLp.toLp 2 (fun i : Fin 3 ↦
      θ (Fin.castAdd 2 i))) ∈ V ∧ θ 3 ∈ Set.Icc 0 Cmax ∧ θ 4 ∈ Set.Icc 0 hmax} := by rfl
@[simp, grind =] theorem mem_microscopySignalSet_iff {V : Set (EuclideanSpace ℝ (Fin 3))}
    {Cmax hmax : ℝ} {θ : EuclideanSpace ℝ (Fin 5)} : θ ∈ microscopySignalSet V Cmax hmax ↔
    (WithLp.toLp 2 (fun i : Fin 3 ↦ θ (Fin.castAdd 2 i))) ∈ V ∧
      θ 3 ∈ Set.Icc 0 Cmax ∧ θ 4 ∈ Set.Icc 0 hmax := by rfl

/-- Product noise domain $\mathcal{B}(0, \mathds{1}\epsilon_1) \times
\mathcal{B}(0, \mathds{1}\epsilon_2)$ on `Fin dx → Fin dy → ℝ` (`eq:forwardmicro`). -/
def microscopyNoiseSet (dx dy : ℕ) (ε₁ ε₂ : ℝ) :
    Set ((Fin dx → Fin dy → ℝ) × (Fin dx → Fin dy → ℝ)) :=
  Metric.closedBall 0 ε₁ ×ˢ Metric.closedBall 0 ε₂
theorem microscopyNoiseSet_def (dx dy : ℕ) (ε₁ ε₂ : ℝ) :
    microscopyNoiseSet dx dy ε₁ ε₂ = Metric.closedBall 0 ε₁ ×ˢ Metric.closedBall 0 ε₂ := by rfl
@[simp, grind =] theorem mem_microscopyNoiseSet_iff {dx dy : ℕ} {ε₁ ε₂ : ℝ}
    {e : (Fin dx → Fin dy → ℝ) × (Fin dx → Fin dy → ℝ)} : e ∈ microscopyNoiseSet dx dy ε₁ ε₂ ↔
    e.1 ∈ Metric.closedBall 0 ε₁ ∧ e.2 ∈ Metric.closedBall 0 ε₂ := by rfl

/-- Bounded pixel intensity box `[0, Imax]^(dx × dy)` (`eq:forwardmicro`). -/
def microscopyIntensityBox (dx dy : ℕ) (Imax : ℝ) : Set (Fin dx → Fin dy → ℝ) :=
  {w | ∀ px py, w px py ∈ Set.Icc 0 Imax}
theorem microscopyIntensityBox_def (dx dy : ℕ) (Imax : ℝ) :
    microscopyIntensityBox dx dy Imax = {w | ∀ px py, w px py ∈ Set.Icc 0 Imax} := by rfl
@[simp, grind =] theorem mem_microscopyIntensityBox_iff {dx dy : ℕ} {Imax : ℝ}
    {w : Fin dx → Fin dy → ℝ} :
    w ∈ microscopyIntensityBox dx dy Imax ↔ ∀ px py, w px py ∈ Set.Icc 0 Imax := by rfl

/-- Mixed multiplicative-additive forward model for localization microscopy (`eq:forwardmicro`,
`eq:samplingmicro`). -/
def microscopyForward {dx dy : ℕ} (G : EuclideanSpace ℝ (Fin 5) → (Fin dx → Fin dy → ℝ))
    (mul : (Fin dx → Fin dy → ℝ) → (Fin dx → Fin dy → ℝ) → (Fin dx → Fin dy → ℝ)) :
    EuclideanSpace ℝ (Fin 5) → (Fin dx → Fin dy → ℝ) × (Fin dx → Fin dy → ℝ) →
      (Fin dx → Fin dy → ℝ) := mixedNoiseForward G mul
theorem microscopyForward_def {dx dy : ℕ} (G : EuclideanSpace ℝ (Fin 5) → (Fin dx → Fin dy → ℝ))
    (mul : (Fin dx → Fin dy → ℝ) → (Fin dx → Fin dy → ℝ) → (Fin dx → Fin dy → ℝ)) :
    microscopyForward G mul = mixedNoiseForward G mul := by rfl
@[simp, grind =] theorem microscopyForward_apply {dx dy : ℕ}
    (G : EuclideanSpace ℝ (Fin 5) → (Fin dx → Fin dy → ℝ))
    (mul : (Fin dx → Fin dy → ℝ) → (Fin dx → Fin dy → ℝ) → (Fin dx → Fin dy → ℝ))
    (θ : EuclideanSpace ℝ (Fin 5)) (e : (Fin dx → Fin dy → ℝ) × (Fin dx → Fin dy → ℝ)) :
    microscopyForward G mul θ e = mul (G θ) e.1 + e.2 := by
  rw [microscopyForward_def, mixedNoiseForward_apply]

/-- Non-injectivity of localization microscopy (`eq:illposedmicro`): whenever `0 ≤ ε₁` and two
distinct valid signals `θ ≠ θ'` have noiseless images within `2 * ε₂`, they map to the same noisy
measurement (staying inside `microscopyIntensityBox` when `G θ, G θ'` do). -/
theorem microscopy_nonInjective_of_small_gap {dx dy : ℕ}
    {V : Set (EuclideanSpace ℝ (Fin 3))} {Cmax hmax Imax ε₁ ε₂ : ℝ}
    (G : EuclideanSpace ℝ (Fin 5) → (Fin dx → Fin dy → ℝ))
    (mul : (Fin dx → Fin dy → ℝ) → (Fin dx → Fin dy → ℝ) → (Fin dx → Fin dy → ℝ))
    (hmul₀ : ∀ w, mul w 0 = w) (hε₁ : 0 ≤ ε₁) {θ θ' : EuclideanSpace ℝ (Fin 5)}
    (hθ : θ ∈ microscopySignalSet V Cmax hmax) (hθ' : θ' ∈ microscopySignalSet V Cmax hmax)
    (hne : θ ≠ θ') (hgap : ‖G θ - G θ'‖ ≤ 2 * ε₂)
    (hGθ : G θ ∈ microscopyIntensityBox dx dy Imax)
    (hGθ' : G θ' ∈ microscopyIntensityBox dx dy Imax) :
    NonInjectiveForward (microscopyForward G mul) (microscopySignalSet V Cmax hmax)
      (microscopyNoiseSet dx dy ε₁ ε₂) ∧
      ∃ y ∈ microscopyIntensityBox dx dy Imax,
        θ ∈ feasibleSet (microscopyForward G mul) (microscopySignalSet V Cmax hmax)
          (microscopyNoiseSet dx dy ε₁ ε₂) y ∧
        θ' ∈ feasibleSet (microscopyForward G mul) (microscopySignalSet V Cmax hmax)
          (microscopyNoiseSet dx dy ε₁ ε₂) y := by
  let e₂ := (2 : ℝ)⁻¹ • (G θ' - G θ); let e'₂ := (2 : ℝ)⁻¹ • (G θ - G θ')
  let y := (2 : ℝ)⁻¹ • (G θ + G θ')
  have he₁ : (0 : Fin dx → Fin dy → ℝ) ∈ Metric.closedBall 0 ε₁ := by simpa using hε₁
  have hball : ∀ u : Fin dx → Fin dy → ℝ, ‖u‖ ≤ 2 * ε₂ →
      (2 : ℝ)⁻¹ • u ∈ Metric.closedBall 0 ε₂ := fun u hu ↦ Metric.mem_closedBall.mpr <| by
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]; linarith
  have he₂ := hball _ (by rwa [norm_sub_rev] : ‖G θ' - G θ‖ ≤ 2 * ε₂); have he'₂ := hball _ hgap
  have hy₁ : microscopyForward G mul θ (0, e₂) = y := by
    ext px py; simp [microscopyForward_apply, hmul₀, e₂, y]; ring
  have hy₂ : microscopyForward G mul θ' (0, e'₂) = y := by
    ext px py; simp [microscopyForward_apply, hmul₀, e'₂, y]; ring
  have hy_box : y ∈ microscopyIntensityBox dx dy Imax := fun px py ↦ by
    simp only [y, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Set.mem_Icc]
    exact ⟨by linarith [(hGθ px py).1, (hGθ' px py).1],
      by linarith [(hGθ px py).2, (hGθ' px py).2]⟩
  exact ⟨(nonInjectiveForward_iff_exists _ _ _).mpr
      ⟨θ, hθ, (0, e₂), ⟨he₁, he₂⟩, θ', hθ', (0, e'₂), ⟨he₁, he'₂⟩, hne, hy₁.trans hy₂.symm⟩,
    y, hy_box, mem_feasibleSet_iff.mpr ⟨hθ, (0, e₂), ⟨he₁, he₂⟩, hy₁⟩,
    mem_feasibleSet_iff.mpr ⟨hθ', (0, e'₂), ⟨he₁, he'₂⟩, hy₂⟩⟩

/-- Non-injectivity of localization microscopy (`eq:illposedmicro`) for any forward map `G`
continuous at a base configuration `(v, 0, 0)` whenever `0 < Cmax`, `0 ≤ hmax`, `0 ≤ ε₁`, and
`0 < ε₂`. -/
theorem microscopy_nonInjective_of_continuousAt {dx dy : ℕ}
    {V : Set (EuclideanSpace ℝ (Fin 3))} {Cmax hmax Imax ε₁ ε₂ : ℝ}
    (G : EuclideanSpace ℝ (Fin 5) → (Fin dx → Fin dy → ℝ))
    (mul : (Fin dx → Fin dy → ℝ) → (Fin dx → Fin dy → ℝ) → (Fin dx → Fin dy → ℝ))
    (hmul₀ : ∀ w, mul w 0 = w) {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ V)
    (hCmax : 0 < Cmax) (hhmax : 0 ≤ hmax) (hε₁ : 0 ≤ ε₁) (hε₂ : 0 < ε₂)
    (hG : ContinuousAt G (WithLp.toLp 2 ![v 0, v 1, v 2, 0, 0]))
    (hGbox : ∀ θ ∈ microscopySignalSet V Cmax hmax, G θ ∈ microscopyIntensityBox dx dy Imax) :
    NonInjectiveForward (microscopyForward G mul) (microscopySignalSet V Cmax hmax)
      (microscopyNoiseSet dx dy ε₁ ε₂) := by
  let θ : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![v 0, v 1, v 2, 0, 0]
  rcases Metric.continuousAt_iff.mp hG (2 * ε₂) (by positivity) with ⟨δ, hδ, hdist⟩
  let t := min Cmax (δ / 2); have ht : 0 < t := lt_min hCmax (half_pos hδ)
  let θ' : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![v 0, v 1, v 2, t, 0]
  have hmem : ∀ a ∈ Set.Icc 0 Cmax, (WithLp.toLp 2 ![v 0, v 1, v 2, a, 0] :
      EuclideanSpace ℝ (Fin 5)) ∈ microscopySignalSet V Cmax hmax := fun a ha ↦
    ⟨by convert hv using 1; ext i; fin_cases i <;> rfl, ha, ⟨le_rfl, hhmax⟩⟩
  have hθ := hmem 0 ⟨le_rfl, hCmax.le⟩; have hθ' := hmem t ⟨ht.le, min_le_left _ _⟩
  have hne : θ ≠ θ' := fun h ↦ ht.ne'
    (by simpa [θ, θ'] using congrArg (fun w : EuclideanSpace ℝ (Fin 5) ↦ w 3) h : 0 = t).symm
  have hgap : ‖G θ - G θ'‖ ≤ 2 * ε₂ := by
    have hdt : dist θ' θ = t := by
      nlinarith [dist_nonneg (x := θ') (y := θ), ht.le, show dist θ' θ ^ 2 = t ^ 2 by
        rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_five]
        simp [θ, θ', PiLp.sub_apply, Real.norm_eq_abs, sq_abs]]
    rw [← dist_eq_norm, dist_comm]
    exact (hdist (hdt.symm ▸ (min_le_right Cmax (δ / 2)).trans_lt (half_lt_self hδ))).le
  exact (microscopy_nonInjective_of_small_gap G mul hmul₀ hε₁ hθ hθ' hne hgap
    (hGbox θ hθ) (hGbox θ' hθ')).1

/-- Concrete rational 3D point-spread intensity model for localization microscopy. -/
noncomputable def microscopyRationalPSF (dx dy : ℕ) (θ : EuclideanSpace ℝ (Fin 5)) :
    Fin dx → Fin dy → ℝ := fun px py ↦
  θ 3 + θ 4 / (1 + (θ 0 - (px : ℝ)) ^ 2 + (θ 1 - (py : ℝ)) ^ 2 + (θ 2) ^ 2)
theorem microscopyRationalPSF_def (dx dy : ℕ) :
    microscopyRationalPSF dx dy = fun (θ : EuclideanSpace ℝ (Fin 5)) (px : Fin dx) (py : Fin dy) ↦
      θ 3 + θ 4 / (1 + (θ 0 - (px : ℝ)) ^ 2 + (θ 1 - (py : ℝ)) ^ 2 + (θ 2) ^ 2) := by rfl

theorem microscopyRationalPSF_mem_intensityBox {dx dy : ℕ}
    {V : Set (EuclideanSpace ℝ (Fin 3))} {Cmax hmax : ℝ} {θ : EuclideanSpace ℝ (Fin 5)}
    (hθ : θ ∈ microscopySignalSet V Cmax hmax) :
    microscopyRationalPSF dx dy θ ∈ microscopyIntensityBox dx dy (Cmax + hmax) := fun px py ↦ by
  have ⟨_, hC, hh⟩ := mem_microscopySignalSet_iff.mp hθ
  have hden : 1 ≤ 1 + (θ 0 - (px : ℝ)) ^ 2 + (θ 1 - (py : ℝ)) ^ 2 + (θ 2) ^ 2 := by
    nlinarith [sq_nonneg (θ 0 - (px : ℝ)), sq_nonneg (θ 1 - (py : ℝ)), sq_nonneg (θ 2)]
  have h0 : 0 ≤ θ 4 / (1 + (θ 0 - (px : ℝ)) ^ 2 + (θ 1 - (py : ℝ)) ^ 2 + (θ 2) ^ 2) :=
    div_nonneg hh.1 (by linarith)
  rw [microscopyRationalPSF_def]
  exact ⟨by linarith [hC.1], by linarith [hC.2, hh.2, div_le_self hh.1 hden]⟩

/-- Concrete non-injectivity witness for `microscopyRationalPSF` with gain-scaled multiplicative
noise `mul w e₁ = w * (1 + e₁)` and `z`-reflection symmetry `(0, 0, ±1/2, 1/2, 1/2)`. -/
theorem microscopy_concrete_nonInjective_witness {dx dy : ℕ} {ε₁ ε₂ : ℝ}
    (hε₁ : 0 ≤ ε₁) (hε₂ : 0 < ε₂) :
    NonInjectiveForward
      (microscopyForward (microscopyRationalPSF dx dy) (fun w e₁ ↦ w * (1 + e₁)))
      (microscopySignalSet (Metric.closedBall 0 1) 1 1) (microscopyNoiseSet dx dy ε₁ ε₂) := by
  let θ : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![0, 0, 1 / 2, 1 / 2, 1 / 2]
  let θ' : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![0, 0, -(1 / 2), 1 / 2, 1 / 2]
  have hmem : ∀ s : ℝ, s ^ 2 = 1 / 4 → WithLp.toLp 2 ![0, 0, s, 1 / 2, 1 / 2] ∈
      microscopySignalSet (Metric.closedBall 0 1) 1 1 := fun s hs ↦ ⟨by
    rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_one_iff₀ (norm_nonneg _),
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    change ‖(0 : ℝ)‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2 + ‖s‖ ^ 2 ≤ 1
    simp [Real.norm_eq_abs, sq_abs, hs]; norm_num,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  have hθ := hmem (1 / 2) (by norm_num); have hθ' := hmem (-(1 / 2)) (by norm_num)
  have hne : θ ≠ θ' := fun h ↦ by
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 5) ↦ v 2) h; norm_num [θ, θ'] at h2
  have hgap : ‖microscopyRationalPSF dx dy θ - microscopyRationalPSF dx dy θ'‖ ≤ 2 * ε₂ := by
    rw [show microscopyRationalPSF dx dy θ = microscopyRationalPSF dx dy θ' by
      ext px py; simp [microscopyRationalPSF, θ, θ'], sub_self, norm_zero]; linarith
  exact (microscopy_nonInjective_of_small_gap (microscopyRationalPSF dx dy)
    (fun w e₁ ↦ w * (1 + e₁)) (fun w ↦ by simp) hε₁ hθ hθ' hne hgap
    (microscopyRationalPSF_mem_intensityBox hθ) (microscopyRationalPSF_mem_intensityBox hθ')).1

/-- Linear projection $\pi_{1,2}(\Theta) = (x, y)$ onto the first two spatial coordinates of
$\mathbb{R}^5$ (`arxivedited.tex:1097`). -/
noncomputable def microscopySpatialProjLM :
    EuclideanSpace ℝ (Fin 5) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun θ := WithLp.toLp 2 ![θ 0, θ 1]
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' c x := by ext i; fin_cases i <;> rfl

/-- Continuous linear projection $\pi_{1,2}(\Theta) = (x, y)$ onto the first two spatial
coordinates (`arxivedited.tex:1097`). -/
noncomputable def microscopySpatialProjCLM :
    EuclideanSpace ℝ (Fin 5) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  microscopySpatialProjLM.toContinuousLinearMap

theorem microscopySpatialProjCLM_def :
    microscopySpatialProjCLM = microscopySpatialProjLM.toContinuousLinearMap := by rfl

@[simp, grind =] theorem microscopySpatialProjCLM_apply (θ : EuclideanSpace ℝ (Fin 5)) :
    microscopySpatialProjCLM θ = WithLp.toLp 2 ![θ 0, θ 1] := by rfl

/-- Spatial-projection pseudo-norm $\Theta \mapsto \|\pi_{1,2}(\Theta)\|_2$ on $\mathbb{R}^5$
(`arxivedited.tex:1097`). -/
noncomputable def microscopySpatialSeminorm : Seminorm ℝ (EuclideanSpace ℝ (Fin 5)) :=
  (normSeminorm ℝ (EuclideanSpace ℝ (Fin 2))).comp microscopySpatialProjCLM.toLinearMap

theorem microscopySpatialSeminorm_def :
    microscopySpatialSeminorm =
      (normSeminorm ℝ (EuclideanSpace ℝ (Fin 2))).comp microscopySpatialProjCLM.toLinearMap := by
  rfl

@[simp, grind =] theorem microscopySpatialSeminorm_apply (θ : EuclideanSpace ℝ (Fin 5)) :
    microscopySpatialSeminorm θ = ‖WithLp.toLp 2 ![θ 0, θ 1]‖ := by rfl

/-- Spatial-projection pseudo-metric on $\mathbb{R}^5$ induced by `microscopySpatialSeminorm`
(`arxivedited.tex:1097`). Kept as a `def` rather than a global `instance` to preserve the
standard Euclidean metric on `EuclideanSpace ℝ (Fin 5)`. -/
@[instance_reducible] noncomputable def microscopySpatialPseudoMetric :
    PseudoMetricSpace (EuclideanSpace ℝ (Fin 5)) :=
  microscopySpatialSeminorm.toSeminormedAddCommGroup.toPseudoMetricSpace

private lemma microscopySpatialPseudoMetric_dist (θ θ' : EuclideanSpace ℝ (Fin 5)) :
    @dist _ microscopySpatialPseudoMetric.toDist θ θ' =
      dist (microscopySpatialProjCLM θ) (microscopySpatialProjCLM θ') := by
  rw [@dist_eq_norm _ microscopySpatialSeminorm.toSeminormedAddCommGroup, dist_eq_norm,
    ← map_sub]; rfl

/-- The separation quotient of $\mathbb{R}^5$ under `microscopySpatialPseudoMetric` is a proper
metric space (isometric to $\mathbb{R}^2$ under the Euclidean metric). -/
theorem properSpace_separationQuotient_microscopySpatial :
    @ProperSpace
      (@SeparationQuotient (EuclideanSpace ℝ (Fin 5))
        microscopySpatialPseudoMetric.toUniformSpace.toTopologicalSpace)
      (@SeparationQuotient.instMetricSpace (EuclideanSpace ℝ (Fin 5))
        microscopySpatialPseudoMetric).toPseudoMetricSpace := by
  let t5 : TopologicalSpace (EuclideanSpace ℝ (Fin 5)) :=
    microscopySpatialPseudoMetric.toUniformSpace.toTopologicalSpace
  let mQ : MetricSpace (@SeparationQuotient (EuclideanSpace ℝ (Fin 5)) t5) :=
    @SeparationQuotient.instMetricSpace (EuclideanSpace ℝ (Fin 5)) microscopySpatialPseudoMetric
  refine @ProperSpace.mk (@SeparationQuotient (EuclideanSpace ℝ (Fin 5)) t5)
    mQ.toPseudoMetricSpace fun q r ↦ ?_
  rcases @SeparationQuotient.surjective_mk (EuclideanSpace ℝ (Fin 5)) t5 q with ⟨θ, rfl⟩
  let f : EuclideanSpace ℝ (Fin 2) → @SeparationQuotient (EuclideanSpace ℝ (Fin 5)) t5 :=
    fun v ↦ @SeparationQuotient.mk (EuclideanSpace ℝ (Fin 5)) t5
      (WithLp.toLp 2 ![v 0, v 1, 0, 0, 0])
  have hf_proj : ∀ v : EuclideanSpace ℝ (Fin 2),
      microscopySpatialProjCLM (WithLp.toLp 2 ![v 0, v 1, 0, 0, 0]) = v := fun v ↦ by
    ext i; fin_cases i <;> rfl
  have hf_isom : @Isometry (EuclideanSpace ℝ (Fin 2))
      (@SeparationQuotient (EuclideanSpace ℝ (Fin 5)) t5)
      inferInstance mQ.toPseudoEMetricSpace f :=
    @Isometry.of_dist_eq _ _ inferInstance mQ.toPseudoMetricSpace f fun v v' ↦ by
      rw [@SeparationQuotient.dist_mk (EuclideanSpace ℝ (Fin 5)) microscopySpatialPseudoMetric,
        microscopySpatialPseudoMetric_dist, hf_proj, hf_proj]
  have himg : @Metric.closedBall _ mQ.toPseudoMetricSpace
      (@SeparationQuotient.mk (EuclideanSpace ℝ (Fin 5)) t5 θ) r =
      f '' Metric.closedBall (microscopySpatialProjCLM θ) r := by
    ext q'
    rcases @SeparationQuotient.surjective_mk (EuclideanSpace ℝ (Fin 5)) t5 q' with ⟨θ', rfl⟩
    simp only [@Metric.mem_closedBall _ mQ.toPseudoMetricSpace,
      @SeparationQuotient.dist_mk (EuclideanSpace ℝ (Fin 5)) microscopySpatialPseudoMetric,
      microscopySpatialPseudoMetric_dist, Set.mem_image]
    refine ⟨fun h ↦ ⟨microscopySpatialProjCLM θ', h, ?_⟩, fun ⟨v, hv, hfv⟩ ↦ ?_⟩
    · rw [← @dist_eq_zero _ mQ,
        @SeparationQuotient.dist_mk (EuclideanSpace ℝ (Fin 5)) microscopySpatialPseudoMetric,
        microscopySpatialPseudoMetric_dist, hf_proj, dist_self]
    · have h0 : @dist _ microscopySpatialPseudoMetric.toDist
          (WithLp.toLp 2 ![v 0, v 1, 0, 0, 0]) θ' = 0 := by
        rw [← @SeparationQuotient.dist_mk (EuclideanSpace ℝ (Fin 5))
          microscopySpatialPseudoMetric]
        change @dist _ mQ.toPseudoMetricSpace.toDist (f v) (@SeparationQuotient.mk _ t5 θ') = 0
        rw [hfv, @dist_self _ mQ.toPseudoMetricSpace]
      rw [microscopySpatialPseudoMetric_dist, hf_proj, dist_eq_zero] at h0
      rwa [← h0]
  rw [himg]
  exact (isCompact_closedBall (microscopySpatialProjCLM θ) r).image hf_isom.continuous

private lemma two_mul_sum_lt_add_self {m : ℕ} (a : Fin m → ℝ) :
    2 * ∑ q ∈ Finset.univ.filter (fun q : Fin m × Fin m ↦ q.1 < q.2), (a q.1 + a q.2) =
      2 * ((m : ℝ) - 1) * ∑ i : Fin m, a i := by
  let S_lt := Finset.univ.filter (fun q : Fin m × Fin m ↦ q.1 < q.2)
  let S_gt := Finset.univ.filter (fun q : Fin m × Fin m ↦ q.2 < q.1)
  let S_eq := Finset.univ.filter (fun q : Fin m × Fin m ↦ q.1 = q.2)
  have hgt : ∑ q ∈ S_gt, (a q.1 + a q.2) = ∑ q ∈ S_lt, (a q.1 + a q.2) :=
    Finset.sum_bij (fun q _ ↦ (q.2, q.1)) (fun q hq ↦ by simpa [S_gt, S_lt] using hq)
      (fun _ _ _ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      (fun q hq ↦ ⟨(q.2, q.1), by simpa [S_gt, S_lt] using hq, rfl⟩)
      (fun q _ ↦ add_comm _ _)
  have heq : ∑ q ∈ S_eq, (a q.1 + a q.2) = ∑ i : Fin m, (a i + a i) :=
    Finset.sum_bij (fun q _ ↦ q.1) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ h₁ _ h₂ hij ↦ by
        simp only [S_eq, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
        exact Prod.ext hij (h₁.symm.trans (hij.trans h₂)))
      (fun i _ ↦ ⟨(i, i), by simp [S_eq], rfl⟩)
      (fun q hq ↦ by
        simp only [S_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hq; rw [hq])
  have hd1 : Disjoint S_lt S_gt := Finset.disjoint_left.mpr fun q h1 h2 ↦ by
    simp only [S_lt, S_gt, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact lt_asymm h1 h2
  have hd2 : Disjoint (S_lt ∪ S_gt) S_eq := Finset.disjoint_left.mpr fun q h1 h2 ↦ by
    simp only [S_lt, S_gt, S_eq, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and] at h1 h2
    rcases h1 with h1 | h1 <;> exact ne_of_lt h1 (by first | exact h2 | exact h2.symm)
  have huniv : (Finset.univ : Finset (Fin m × Fin m)) = (S_lt ∪ S_gt) ∪ S_eq := by
    ext q
    simp only [S_lt, S_gt, S_eq, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun _ ↦ by rcases lt_trichotomy q.1 q.2 with h | h | h <;> tauto, fun _ ↦ trivial⟩
  have hfull : ∑ q : Fin m × Fin m, (a q.1 + a q.2) = ∑ i : Fin m, ∑ j : Fin m, (a i + a j) :=
    Fintype.sum_prod_type _
  rw [huniv, Finset.sum_union hd2, Finset.sum_union hd1, hgt, heq] at hfull
  have hcalc : (∑ i : Fin m, ∑ j : Fin m, (a i + a j)) - ∑ i : Fin m, (a i + a i) =
      2 * ((m : ℝ) - 1) * ∑ i : Fin m, a i := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]; ring
  linarith

private lemma half_averageKernelSize_le_empiricalReconError_of_pseudoMetric
    {X Z Y : Type*} [PseudoMetricSpace X]
    {F : X → Z → Y} {M₁ : Set X} {E : Set Z} {K : ℕ} {N : Fin K → ℕ}
    (A : FeasibleAllocation F M₁ E K N) (φ : Y → Set X) {p : ℝ} (hp : 1 ≤ p)
    (hN : ∀ k : Fin K, 2 ≤ N k)
    (hφ : ∀ k : Fin K, (φ (A.y k)).Nonempty ∧ Bornology.IsBounded (φ (A.y k))) :
    (1 / 2 : ℝ) * averageKernelSize A p ≤ empiricalReconError A.dataset φ p := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hblock : ∀ k : Fin K, (2 / ((N k : ℝ) - 1)) *
      ∑ q ∈ Finset.univ.filter (fun q : Fin (N k) × Fin (N k) ↦ q.1 < q.2),
        (dist (A.x k q.1) (A.x k q.2)) ^ p ≤
      (2 : ℝ) ^ p *
        ∑ n : Fin (N k), (Metric.hausdorffDist ({A.x k n} : Set X) (φ (A.y k))) ^ p := by
    intro k
    rcases hφ k with ⟨⟨z, hz⟩, hbd⟩
    let a : Fin (N k) → ℝ := fun n ↦ (Metric.hausdorffDist ({A.x k n} : Set X) (φ (A.y k))) ^ p
    have hpair : ∀ n n' : Fin (N k),
        (dist (A.x k n) (A.x k n')) ^ p ≤ (2 : ℝ) ^ (p - 1) * (a n + a n') := fun n n' ↦ by
      refine (Real.rpow_le_rpow dist_nonneg ((dist_triangle (A.x k n) z (A.x k n')).trans
        (add_le_add (dist_le_hausdorffDist_of_mem hbd hz) (by
          simpa [dist_comm] using dist_le_hausdorffDist_of_mem (x := A.x k n') hbd hz)))
        hp0.le).trans ?_
      exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow
        ⟨_, Metric.hausdorffDist_nonneg⟩ ⟨_, Metric.hausdorffDist_nonneg⟩ hp
    have hNk_sub_pos : (0 : ℝ) < (N k : ℝ) - 1 := by
      have h2 : (2 : ℝ) ≤ (N k : ℝ) := by exact_mod_cast hN k
      linarith
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ ↦ hpair q.1 q.2)
      (div_nonneg (by norm_num) hNk_sub_pos.le)).trans_eq ?_
    rw [← Finset.mul_sum]
    have hhalf : ∑ q ∈ Finset.univ.filter (fun q : Fin (N k) × Fin (N k) ↦ q.1 < q.2),
        (a q.1 + a q.2) = ((N k : ℝ) - 1) * ∑ i : Fin (N k), a i := by
      linarith [two_mul_sum_lt_add_self a]
    have h2p : (2 : ℝ) * (2 : ℝ) ^ (p - 1) = (2 : ℝ) ^ p := by
      conv_lhs => lhs; rw [← Real.rpow_one 2]
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_sub_cancel]
    rw [hhalf]
    calc 2 / ((N k : ℝ) - 1) * ((2 : ℝ) ^ (p - 1) * (((N k : ℝ) - 1) * ∑ i : Fin (N k), a i))
        = (2 * (2 : ℝ) ^ (p - 1)) * (((N k : ℝ) - 1) / ((N k : ℝ) - 1)) *
            ∑ i : Fin (N k), a i := by ring
      _ = (2 : ℝ) ^ p * ∑ i : Fin (N k), a i := by rw [h2p, div_self hNk_sub_pos.ne', mul_one]
  have hpow : ((1 / 2 : ℝ) * averageKernelSize A p) ^ p ≤
      (empiricalReconError A.dataset φ p) ^ p := by
    have hsum : ∑ k : Fin K, (2 / ((N k : ℝ) - 1)) *
          ∑ q ∈ Finset.univ.filter (fun q : Fin (N k) × Fin (N k) ↦ q.1 < q.2),
            (dist (A.x k q.1) (A.x k q.2)) ^ p ≤
        (2 : ℝ) ^ p * ∑ k : Fin K, ∑ n : Fin (N k),
          (Metric.hausdorffDist ({A.x k n} : Set X) (φ (A.y k))) ^ p := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ ↦ hblock k
    rw [Real.mul_rpow (by norm_num) (averageKernelSize_nonneg A p),
      averageKernelSize_rpow_eq A hp0, empiricalReconError_rpow_eq A.dataset φ hp0,
      A.sum_dataset (fun q ↦ (Metric.hausdorffDist ({q.1} : Set X) (φ q.2)) ^ p),
      one_div, Real.inv_rpow (by norm_num)]
    have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg A.totalSamples))
    have h2p_ne : (2 : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) p).ne'
    refine (mul_le_mul_of_nonneg_left hmul
      (inv_nonneg.mpr (Real.rpow_nonneg (by norm_num) p))).trans_eq ?_
    field_simp [h2p_ne]
  have hroot := Real.rpow_le_rpow
    (Real.rpow_nonneg (mul_nonneg (by norm_num) (averageKernelSize_nonneg A p)) p)
    hpow (one_div_nonneg.mpr hp0.le)
  rw [show (1 / p : ℝ) = p⁻¹ from one_div p] at hroot
  rwa [Real.rpow_rpow_inv (mul_nonneg (by norm_num) (averageKernelSize_nonneg A p)) hp0.ne',
    Real.rpow_rpow_inv (empiricalReconError_nonneg A.dataset φ p) hp0.ne'] at hroot

/-- Spatial-projection lower bound (`arxivedited.tex:1097`): for any feasible allocation `A` on
$\mathbb{R}^5$ with `2 ≤ N k` and `1 ≤ p`, half the average kernel size under
`microscopySpatialPseudoMetric` bounds the empirical reconstruction error from below. -/
theorem microscopy_spatial_lowerBound {Z Y : Type*}
    {F : EuclideanSpace ℝ (Fin 5) → Z → Y}
    {M₁ : Set (EuclideanSpace ℝ (Fin 5))} {E : Set Z} {K : ℕ} {N : Fin K → ℕ}
    (A : FeasibleAllocation F M₁ E K N) (φ : Y → Set (EuclideanSpace ℝ (Fin 5)))
    {p : ℝ} (hp : 1 ≤ p) (hN : ∀ k : Fin K, 2 ≤ N k)
    (hφ : ∀ k : Fin K, (φ (A.y k)).Nonempty ∧
      @Bornology.IsBounded _ microscopySpatialPseudoMetric.toBornology (φ (A.y k))) :
    (1 / 2 : ℝ) *
        @averageKernelSize _ _ _ microscopySpatialPseudoMetric _ _ _ _ _ A p ≤
      @empiricalReconError _ _ microscopySpatialPseudoMetric _ A.dataset φ p :=
  @half_averageKernelSize_le_empiricalReconError_of_pseudoMetric _ _ _
    microscopySpatialPseudoMetric _ _ _ _ _ A φ p hp hN hφ
end LocalizationMicroscopy

section SatelliteSuperResolution

/-- Bounded reflectance signal box `[0, rmax]^(d_s × 4 d_x × 4 d_y)` for fourfold
multi-spectral satellite super-resolution (`sec:satsr`). -/
def satSignalSet (d_s d_x d_y : ℕ) (rmax : ℝ) :
    Set (EuclideanSpace ℝ (Fin d_s × Fin (4 * d_x) × Fin (4 * d_y))) :=
  {x | ∀ idx, x idx ∈ Set.Icc 0 rmax}
theorem satSignalSet_def (d_s d_x d_y : ℕ) (rmax : ℝ) :
    satSignalSet d_s d_x d_y rmax = {x | ∀ idx, x idx ∈ Set.Icc 0 rmax} := by rfl
@[simp, grind =] theorem mem_satSignalSet_iff {d_s d_x d_y : ℕ} {rmax : ℝ}
    {x : EuclideanSpace ℝ (Fin d_s × Fin (4 * d_x) × Fin (4 * d_y))} :
    x ∈ satSignalSet d_s d_x d_y rmax ↔ ∀ idx, x idx ∈ Set.Icc 0 rmax := by rfl

/-- Additive noise ball `Metric.closedBall 0 ε` on low-resolution multi-spectral imagery
(`sec:satsr`). -/
noncomputable def satNoiseSet (d_s d_x d_y : ℕ) (ε : ℝ) :
    Set (EuclideanSpace ℝ (Fin d_s × Fin d_x × Fin d_y)) := Metric.closedBall 0 ε
theorem satNoiseSet_def (d_s d_x d_y : ℕ) (ε : ℝ) :
    satNoiseSet d_s d_x d_y ε = Metric.closedBall 0 ε := by rfl
@[simp, grind =] theorem mem_satNoiseSet_iff {d_s d_x d_y : ℕ} {ε : ℝ}
    {e : EuclideanSpace ℝ (Fin d_s × Fin d_x × Fin d_y)} :
    e ∈ satNoiseSet d_s d_x d_y ε ↔ e ∈ Metric.closedBall 0 ε := by rfl

/-- Band-wise fourfold block-averaging downsampling linear map
$\mathrm{DS} : \mathbb{R}^{d_s \times 4 d_x \times 4 d_y} \to
\mathbb{R}^{d_s \times d_x \times d_y}$ (`sec:satsr`). -/
noncomputable def satDownsampleLM (d_s d_x d_y : ℕ) :
    EuclideanSpace ℝ (Fin d_s × Fin (4 * d_x) × Fin (4 * d_y)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin d_s × Fin d_x × Fin d_y) where
  toFun x := WithLp.toLp 2 fun ⟨s, px, py⟩ ↦ (16 : ℝ)⁻¹ * ∑ a : Fin 4, ∑ b : Fin 4,
    x (s, ⟨4 * px.val + a.val, by omega⟩, ⟨4 * py.val + b.val, by omega⟩)
  map_add' x y := by ext ⟨s, px, py⟩; simp only [PiLp.add_apply, Finset.sum_add_distrib, mul_add]
  map_smul' c x := by
    ext ⟨s, px, py⟩; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    simp_rw [← Finset.mul_sum]; ring

/-- Continuous linear fourfold band-wise downsampling operator `DS` (`sec:satsr`). -/
noncomputable def satDownsampleCLM (d_s d_x d_y : ℕ) :
    EuclideanSpace ℝ (Fin d_s × Fin (4 * d_x) × Fin (4 * d_y)) →L[ℝ]
      EuclideanSpace ℝ (Fin d_s × Fin d_x × Fin d_y) :=
  (satDownsampleLM d_s d_x d_y).toContinuousLinearMap
theorem satDownsampleCLM_def (d_s d_x d_y : ℕ) :
    satDownsampleCLM d_s d_x d_y = (satDownsampleLM d_s d_x d_y).toContinuousLinearMap := by rfl
@[simp, grind =] theorem satDownsampleCLM_apply (d_s d_x d_y : ℕ)
    (x : EuclideanSpace ℝ (Fin d_s × Fin (4 * d_x) × Fin (4 * d_y)))
    (s : Fin d_s) (px : Fin d_x) (py : Fin d_y) :
    satDownsampleCLM d_s d_x d_y x (s, px, py) = (16 : ℝ)⁻¹ * ∑ a : Fin 4, ∑ b : Fin 4,
      x (s, ⟨4 * px.val + a.val, by omega⟩, ⟨4 * py.val + b.val, by omega⟩) := by rfl

/-- Downsampling preserves the reflectance range `[0, rmax]`. -/
theorem satDownsampleCLM_mem_Icc {d_s d_x d_y : ℕ} {rmax : ℝ}
    {x : EuclideanSpace ℝ (Fin d_s × Fin (4 * d_x) × Fin (4 * d_y))}
    (hx : x ∈ satSignalSet d_s d_x d_y rmax) (s : Fin d_s) (px : Fin d_x) (py : Fin d_y) :
    satDownsampleCLM d_s d_x d_y x (s, px, py) ∈ Set.Icc 0 rmax := by
  rw [satDownsampleCLM_apply, Set.mem_Icc]
  refine ⟨mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ (hx _).1), ?_⟩
  have hle : ∑ a : Fin 4, ∑ b : Fin 4,
      x (s, ⟨4 * px.val + a.val, by omega⟩, ⟨4 * py.val + b.val, by omega⟩) ≤ 16 * rmax :=
    (Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ (hx _).2).trans_eq (by simp; ring)
  linarith

/-- Adding noise from `satNoiseSet d_s d_x d_y ε` yields output pixels in `[-ε, rmax + ε]`. -/
theorem satDownsample_additive_mem_Icc {d_s d_x d_y : ℕ} {rmax ε : ℝ}
    {x : EuclideanSpace ℝ (Fin d_s × Fin (4 * d_x) × Fin (4 * d_y))}
    {e : EuclideanSpace ℝ (Fin d_s × Fin d_x × Fin d_y)}
    (hx : x ∈ satSignalSet d_s d_x d_y rmax) (he : e ∈ satNoiseSet d_s d_x d_y ε)
    (s : Fin d_s) (px : Fin d_x) (py : Fin d_y) :
    additiveNoiseForward (satDownsampleCLM d_s d_x d_y) x e (s, px, py) ∈
      Set.Icc (-ε) (rmax + ε) := by
  have hds := satDownsampleCLM_mem_Icc hx s px py
  have habs := abs_le.mp <| by
    simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le e (s, px, py)).trans
      (by simpa [satNoiseSet_def, Metric.mem_closedBall, dist_zero_right] using he : ‖e‖ ≤ ε)
  simp only [additiveNoiseForward_apply, PiLp.add_apply, Set.mem_Icc]
  exact ⟨by linarith [hds.1, habs.1], by linarith [hds.2, habs.2]⟩

private noncomputable def satKernelWitnessVec (d_s d_x d_y : ℕ)
    (hs : 0 < d_s) (hx : 0 < d_x) (hy : 0 < d_y) :
    EuclideanSpace ℝ (Fin d_s × Fin (4 * d_x) × Fin (4 * d_y)) :=
  WithLp.toLp 2 fun idx ↦ if idx = (⟨0, hs⟩, ⟨0, by omega⟩, ⟨0, by omega⟩) then (1 : ℝ)
    else if idx = (⟨0, hs⟩, ⟨0, by omega⟩, ⟨1, by omega⟩) then -1 else 0

private lemma satKernelWitnessVec_ne_zero (d_s d_x d_y : ℕ)
    (hs : 0 < d_s) (hx : 0 < d_x) (hy : 0 < d_y) :
    satKernelWitnessVec d_s d_x d_y hs hx hy ≠ 0 := fun h ↦ by
  have := congrArg (fun v : EuclideanSpace ℝ (Fin d_s × Fin (4 * d_x) × Fin (4 * d_y)) ↦
    v (⟨0, hs⟩, ⟨0, by omega⟩, ⟨0, by omega⟩)) h; simp [satKernelWitnessVec] at this

private lemma satDownsampleCLM_kernelWitnessVec (d_s d_x d_y : ℕ)
    (hs : 0 < d_s) (hx : 0 < d_x) (hy : 0 < d_y) :
    satDownsampleCLM d_s d_x d_y (satKernelWitnessVec d_s d_x d_y hs hx hy) = 0 := by
  ext ⟨s, px, py⟩; rw [satDownsampleCLM_apply]
  simp only [PiLp.zero_apply, mul_eq_zero, inv_eq_zero, OfNat.ofNat_ne_zero, false_or]
  by_cases h0 : s = ⟨0, hs⟩ ∧ px = ⟨0, hx⟩ ∧ py = ⟨0, hy⟩
  · rcases h0 with ⟨rfl, rfl, rfl⟩
    exact Finset.sum_eq_zero fun a _ ↦ by
      fin_cases a <;> simp [Fin.sum_univ_four, satKernelWitnessVec]
  · refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
    simp only [satKernelWitnessVec, PiLp.toLp_apply]; split_ifs <;> [skip; skip; rfl]
    all_goals
      rcases Prod.mk.inj (by assumption) with ⟨rfl, h12⟩; rcases Prod.mk.inj h12 with ⟨hpx, hpy⟩
      simp only [Fin.ext_iff] at hpx hpy
      exact absurd ⟨rfl, Fin.ext (by simp only; omega), Fin.ext (by simp only; omega)⟩ h0

/-- The downsampling operator `satDownsampleCLM` has a nontrivial kernel whenever `0 < d_s`,
`0 < d_x`, and `0 < d_y` (`sec:satsr`). -/
theorem satDownsample_ker_ne_bot {d_s d_x d_y : ℕ} (hs : 0 < d_s) (hx : 0 < d_x) (hy : 0 < d_y) :
    (satDownsampleCLM d_s d_x d_y).toLinearMap.ker ≠ ⊥ := fun hbot ↦
  satKernelWitnessVec_ne_zero _ _ _ hs hx hy <| by
    have hmem : satKernelWitnessVec d_s d_x d_y hs hx hy ∈
        (satDownsampleCLM d_s d_x d_y).toLinearMap.ker :=
      LinearMap.mem_ker.mpr (satDownsampleCLM_kernelWitnessVec d_s d_x d_y hs hx hy)
    rw [hbot, Submodule.mem_bot] at hmem; exact hmem

/-- Non-injectivity of the multi-spectral satellite super-resolution forward problem
(`sec:satsr`) for all positive dimensions and positive maximum reflectance. -/
theorem satDownsample_nonInjective {d_s d_x d_y : ℕ} {rmax ε : ℝ}
    (hs : 0 < d_s) (hx : 0 < d_x) (hy : 0 < d_y) (hr : 0 < rmax) (hε : 0 ≤ ε) :
    NonInjectiveForward (additiveNoiseForward (satDownsampleCLM d_s d_x d_y))
      (satSignalSet d_s d_x d_y rmax) (satNoiseSet d_s d_x d_y ε) := by
  let p₀ : Fin d_s × Fin (4 * d_x) × Fin (4 * d_y) := (⟨0, hs⟩, ⟨0, by omega⟩, ⟨0, by omega⟩)
  let p₁ : Fin d_s × Fin (4 * d_x) × Fin (4 * d_y) := (⟨0, hs⟩, ⟨0, by omega⟩, ⟨1, by omega⟩)
  have hp01 : p₀ ≠ p₁ := fun heq ↦ by simp [p₀, p₁, Fin.ext_iff] at heq
  let mkVec := fun p ↦ (WithLp.toLp 2 fun idx ↦ if idx = p then rmax else 0 :
    EuclideanSpace ℝ (Fin d_s × Fin (4 * d_x) × Fin (4 * d_y)))
  have hmem : ∀ p, mkVec p ∈ satSignalSet d_s d_x d_y rmax := fun p idx ↦ by
    dsimp only [mkVec, PiLp.toLp_apply]; split_ifs <;> exact ⟨by positivity, by linarith⟩
  have he₀ : (0 : EuclideanSpace ℝ _) ∈ satNoiseSet d_s d_x d_y ε := by simpa using hε
  have hne : mkVec p₀ ≠ mkVec p₁ := fun h ↦ hr.ne' <| by
    simpa [mkVec, hp01] using congrArg (fun v : EuclideanSpace ℝ _ ↦ v p₀) h
  have hdiff : mkVec p₀ - mkVec p₁ = rmax • satKernelWitnessVec d_s d_x d_y hs hx hy := by
    ext idx; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, mkVec, satKernelWitnessVec]
    change (if idx = p₀ then rmax else 0) - (if idx = p₁ then rmax else 0) =
      rmax * (if idx = p₀ then 1 else if idx = p₁ then -1 else 0)
    by_cases h1 : idx = p₀ <;> by_cases h2 : idx = p₁ <;> simp [h1, h2, hp01, hp01.symm]
  exact (nonInjectiveForward_iff_exists _ _ _).mpr
    ⟨mkVec p₀, hmem p₀, 0, he₀, mkVec p₁, hmem p₁, 0, he₀, hne, by
      simp only [additiveNoiseForward_apply, add_zero]
      exact sub_eq_zero.mp (by
        rw [← map_sub, hdiff, map_smul, satDownsampleCLM_kernelWitnessVec, smul_zero])⟩

/-- Instantiation of `lem:lemmasym` (i) on the multi-spectral satellite downsampling model
(`sec:satsr`). -/
theorem satDownsample_fastLowerBound {d_s d_x d_y M' : ℕ}
    (pNorm : Seminorm ℝ (EuclideanSpace ℝ (Fin d_s × Fin (4 * d_x) × Fin (4 * d_y))))
    (x : Fin M' → EuclideanSpace ℝ (Fin d_s × Fin (4 * d_x) × Fin (4 * d_y)))
    (e : Fin M' → EuclideanSpace ℝ (Fin d_s × Fin d_x × Fin d_y))
    (φ : EuclideanSpace ℝ (Fin d_s × Fin d_x × Fin d_y) →
      EuclideanSpace ℝ (Fin d_s × Fin (4 * d_x) × Fin (4 * d_y))) {p : ℝ} (hp : 1 ≤ p) :
    symmetricAverageKernelSize pNorm (satDownsampleCLM d_s d_x d_y) x e p ≤
      seminormReconError pNorm (symmetrizedDataset (satDownsampleCLM d_s d_x d_y) x e) φ p :=
  symmetricAverageKernelSize_le_seminormReconError pNorm (satDownsampleCLM d_s d_x d_y) x e φ hp

/-- Strict positivity of `symmetricAverageKernelSize` on a nontrivial high-resolution image in
`satSignalSet` for the satellite super-resolution model (`sec:satsr`). -/
theorem satDownsample_pos_witness {d_s d_x d_y : ℕ} {rmax p : ℝ}
    (hs : 0 < d_s) (hx : 0 < d_x) (hy : 0 < d_y) (hr : 0 < rmax) (hp : 0 < p) :
    let x₀ : Fin 1 → EuclideanSpace ℝ (Fin d_s × Fin (4 * d_x) × Fin (4 * d_y)) := fun _ ↦
      WithLp.toLp 2 fun idx ↦
        if idx = (⟨0, hs⟩, ⟨0, by omega⟩, ⟨0, by omega⟩) then rmax else 0
    let e₀ : Fin 1 → EuclideanSpace ℝ (Fin d_s × Fin d_x × Fin d_y) := fun _ ↦ 0
    (∀ m, x₀ m ∈ satSignalSet d_s d_x d_y rmax) ∧
      0 < symmetricAverageKernelSize
        (normSeminorm ℝ (EuclideanSpace ℝ (Fin d_s × Fin (4 * d_x) × Fin (4 * d_y))))
        (satDownsampleCLM d_s d_x d_y) x₀ e₀ p := by
  intro x₀ e₀
  refine ⟨fun _ idx ↦ by
    dsimp only [x₀, PiLp.toLp_apply]; split_ifs <;> exact ⟨by positivity, by linarith⟩, ?_⟩
  let A := satDownsampleCLM d_s d_x d_y; let v := satKernelWitnessVec d_s d_x d_y hs hx hy
  let kv := (kernelProjection A (WithLp.toLp 2 (x₀ 0, e₀ 0))).fst
  have hinner_mp : ⟪v, ((linearAdditiveOp A).moorePenrose (isClosed_range_linearAdditiveOp A)
      (A (x₀ 0) + e₀ 0)).fst⟫_ℝ = 0 := by
    have hortho := (Submodule.mem_orthogonal' _ _).mp
      ((linearAdditiveOp A).moorePenrose_apply_mem_ker_orthogonal
        (isClosed_range_linearAdditiveOp A) (A (x₀ 0) + e₀ 0))
      (WithLp.toLp 2 (v, (0 : EuclideanSpace ℝ (Fin d_s × Fin d_x × Fin d_y)))) (by
        simpa [LinearMap.mem_ker, linearAdditiveOp_toLp] using
          satDownsampleCLM_kernelWitnessVec d_s d_x d_y hs hx hy)
    rw [WithLp.prod_inner_apply] at hortho; simpa [real_inner_comm] using hortho
  have hkv_inner : ⟪v, kv⟫_ℝ = rmax := by
    rw [show kv = x₀ 0 - ((linearAdditiveOp A).moorePenrose (isClosed_range_linearAdditiveOp A)
        (A (x₀ 0) + e₀ 0)).fst by
      rw [← reflectedSignal_midpoint_moorePenrose A (x₀ 0) (e₀ 0)]
      exact (sub_sub_self (x₀ 0) kv).symm, inner_sub_right, hinner_mp, sub_zero,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    exact (Finset.sum_eq_single_of_mem (⟨0, hs⟩, ⟨0, by omega⟩, ⟨0, by omega⟩) (Finset.mem_univ _)
      fun _ _ hb ↦ by simp [x₀, v, satKernelWitnessVec, hb]).trans
      (by simp [x₀, v, satKernelWitnessVec])
  rw [symmetricAverageKernelSize_apply]; simp only [Nat.cast_one, inv_one, one_mul,
    Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, coe_normSeminorm,
    ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one]
  exact norm_pos_iff.mpr fun h0 ↦ hr.ne' <| by
    rw [show kv = 0 from h0, inner_zero_right] at hkv_inner; exact hkv_inner.symm

/-- Every linear fourfold multi-spectral downsampling operator
`DS : EuclideanSpace ℝ (Fin d_s × Fin (4 * d_x) × Fin (4 * d_y)) →L[ℝ]
EuclideanSpace ℝ (Fin d_s × Fin d_x × Fin d_y)` with `0 < d_s, d_x, d_y` has a nontrivial
kernel (`sec:satsr`). -/
theorem satLinearDownsample_ker_ne_bot {d_s d_x d_y : ℕ}
    (hs : 0 < d_s) (hx : 0 < d_x) (hy : 0 < d_y)
    (DS : EuclideanSpace ℝ (Fin d_s × Fin (4 * d_x) × Fin (4 * d_y)) →L[ℝ]
      EuclideanSpace ℝ (Fin d_s × Fin d_x × Fin d_y)) :
    DS.toLinearMap.ker ≠ ⊥ := by
  intro hbot
  have hinj : Function.Injective DS.toLinearMap := LinearMap.ker_eq_bot.mp hbot
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [finrank_euclideanSpace, finrank_euclideanSpace] at hle
  simp only [Fintype.card_prod, Fintype.card_fin] at hle
  have hpos : 0 < d_s * (d_x * d_y) := Nat.mul_pos hs (Nat.mul_pos hx hy)
  nlinarith

/-- Every linear fourfold multi-spectral downsampling operator (including bilinear
interpolation) yields a non-injective forward problem on `satSignalSet` (`sec:satsr`). -/
theorem satLinearDownsample_nonInjective {d_s d_x d_y : ℕ} {rmax ε : ℝ}
    (hs : 0 < d_s) (hx : 0 < d_x) (hy : 0 < d_y) (hr : 0 < rmax) (hε : 0 ≤ ε)
    (DS : EuclideanSpace ℝ (Fin d_s × Fin (4 * d_x) × Fin (4 * d_y)) →L[ℝ]
      EuclideanSpace ℝ (Fin d_s × Fin d_x × Fin d_y)) :
    NonInjectiveForward (additiveNoiseForward DS)
      (satSignalSet d_s d_x d_y rmax) (satNoiseSet d_s d_x d_y ε) := by
  obtain ⟨v, hv_ker, hv_ne⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (satLinearDownsample_ker_ne_bot hs hx hy DS)
  have hv_norm : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let c : ℝ := (rmax / 2) / ‖v‖
  have hc_pos : 0 < c := div_pos (half_pos hr) hv_norm
  let x₀ : EuclideanSpace ℝ (Fin d_s × Fin (4 * d_x) × Fin (4 * d_y)) :=
    WithLp.toLp 2 (fun _ ↦ rmax / 2)
  let x₁ : EuclideanSpace ℝ (Fin d_s × Fin (4 * d_x) × Fin (4 * d_y)) := x₀ + c • v
  have hx₀_mem : x₀ ∈ satSignalSet d_s d_x d_y rmax := fun _ ↦ by
    dsimp only [x₀, PiLp.toLp_apply]; exact ⟨by linarith, by linarith⟩
  have hx₁_mem : x₁ ∈ satSignalSet d_s d_x d_y rmax := fun idx ↦ by
    have hcoord : |v idx| ≤ ‖v‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v idx
    have hcv : |c * v idx| ≤ rmax / 2 := by
      calc |c * v idx| = c * |v idx| := by rw [abs_mul, abs_of_pos hc_pos]
        _ ≤ c * ‖v‖ := mul_le_mul_of_nonneg_left hcoord hc_pos.le
        _ = rmax / 2 := by dsimp only [c]; field_simp [hv_norm.ne']
    have habs := abs_le.mp hcv
    change x₀ idx + c * v idx ∈ Set.Icc 0 rmax
    exact ⟨by dsimp [x₀]; linarith [habs.1], by dsimp [x₀]; linarith [habs.2]⟩
  have he₀ : (0 : EuclideanSpace ℝ _) ∈ satNoiseSet d_s d_x d_y ε := by simpa using hε
  have hne : x₀ ≠ x₁ := fun heq ↦ by
    have h0 : c • v = 0 := by simpa [x₁] using sub_eq_zero.mpr heq.symm
    exact hv_ne ((smul_eq_zero.mp h0).resolve_left hc_pos.ne')
  have hDSv : DS v = 0 := LinearMap.mem_ker.mp hv_ker
  exact (nonInjectiveForward_iff_exists _ _ _).mpr
    ⟨x₀, hx₀_mem, 0, he₀, x₁, hx₁_mem, 0, he₀, hne, by
      simp only [additiveNoiseForward_apply, add_zero, x₁, map_add, map_smul, hDSv, smul_zero]⟩

/-- Band-wise fourfold centered bilinear interpolation linear map (`sec:satsr`): each output
pixel averages the `2 × 2` central neighbors `(4 px + 1..2, 4 py + 1..2)` within radius 2. -/
noncomputable def satBilinearDownsampleLM (d_s d_x d_y : ℕ) :
    EuclideanSpace ℝ (Fin d_s × Fin (4 * d_x) × Fin (4 * d_y)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin d_s × Fin d_x × Fin d_y) where
  toFun x := WithLp.toLp 2 fun ⟨s, px, py⟩ ↦ (4 : ℝ)⁻¹ *
    (x (s, ⟨4 * px.val + 1, by omega⟩, ⟨4 * py.val + 1, by omega⟩) +
     x (s, ⟨4 * px.val + 1, by omega⟩, ⟨4 * py.val + 2, by omega⟩) +
     x (s, ⟨4 * px.val + 2, by omega⟩, ⟨4 * py.val + 1, by omega⟩) +
     x (s, ⟨4 * px.val + 2, by omega⟩, ⟨4 * py.val + 2, by omega⟩))
  map_add' x y := by ext ⟨s, px, py⟩; simp only [PiLp.add_apply]; ring
  map_smul' c x := by
    ext ⟨s, px, py⟩; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- Continuous linear fourfold band-wise bilinear downsampling operator `DS` (`sec:satsr`). -/
noncomputable def satBilinearDownsampleCLM (d_s d_x d_y : ℕ) :
    EuclideanSpace ℝ (Fin d_s × Fin (4 * d_x) × Fin (4 * d_y)) →L[ℝ]
      EuclideanSpace ℝ (Fin d_s × Fin d_x × Fin d_y) :=
  (satBilinearDownsampleLM d_s d_x d_y).toContinuousLinearMap

theorem satBilinearDownsampleCLM_def (d_s d_x d_y : ℕ) :
    satBilinearDownsampleCLM d_s d_x d_y =
      (satBilinearDownsampleLM d_s d_x d_y).toContinuousLinearMap := by rfl

@[simp, grind =] theorem satBilinearDownsampleCLM_apply (d_s d_x d_y : ℕ)
    (x : EuclideanSpace ℝ (Fin d_s × Fin (4 * d_x) × Fin (4 * d_y)))
    (s : Fin d_s) (px : Fin d_x) (py : Fin d_y) :
    satBilinearDownsampleCLM d_s d_x d_y x (s, px, py) = (4 : ℝ)⁻¹ *
      (x (s, ⟨4 * px.val + 1, by omega⟩, ⟨4 * py.val + 1, by omega⟩) +
       x (s, ⟨4 * px.val + 1, by omega⟩, ⟨4 * py.val + 2, by omega⟩) +
       x (s, ⟨4 * px.val + 2, by omega⟩, ⟨4 * py.val + 1, by omega⟩) +
       x (s, ⟨4 * px.val + 2, by omega⟩, ⟨4 * py.val + 2, by omega⟩)) := by rfl

/-- Bilinear downsampling preserves the reflectance range `[0, rmax]`. -/
theorem satBilinearDownsampleCLM_mem_Icc {d_s d_x d_y : ℕ} {rmax : ℝ}
    {x : EuclideanSpace ℝ (Fin d_s × Fin (4 * d_x) × Fin (4 * d_y))}
    (hx : x ∈ satSignalSet d_s d_x d_y rmax) (s : Fin d_s) (px : Fin d_x) (py : Fin d_y) :
    satBilinearDownsampleCLM d_s d_x d_y x (s, px, py) ∈ Set.Icc 0 rmax := by
  rw [satBilinearDownsampleCLM_apply, Set.mem_Icc]
  have h1 := hx (s, ⟨4 * px.val + 1, by omega⟩, ⟨4 * py.val + 1, by omega⟩)
  have h2 := hx (s, ⟨4 * px.val + 1, by omega⟩, ⟨4 * py.val + 2, by omega⟩)
  have h3 := hx (s, ⟨4 * px.val + 2, by omega⟩, ⟨4 * py.val + 1, by omega⟩)
  have h4 := hx (s, ⟨4 * px.val + 2, by omega⟩, ⟨4 * py.val + 2, by omega⟩)
  exact ⟨by linarith [h1.1, h2.1, h3.1, h4.1], by linarith [h1.2, h2.2, h3.2, h4.2]⟩

/-- The bilinear downsampling operator `satBilinearDownsampleCLM` has a nontrivial kernel and
yields a non-injective forward problem (`sec:satsr`). -/
theorem satBilinearDownsample_ker_ne_bot {d_s d_x d_y : ℕ}
    (hs : 0 < d_s) (hx : 0 < d_x) (hy : 0 < d_y) :
    (satBilinearDownsampleCLM d_s d_x d_y).toLinearMap.ker ≠ ⊥ :=
  satLinearDownsample_ker_ne_bot hs hx hy (satBilinearDownsampleCLM d_s d_x d_y)

theorem satBilinearDownsample_nonInjective {d_s d_x d_y : ℕ} {rmax ε : ℝ}
    (hs : 0 < d_s) (hx : 0 < d_x) (hy : 0 < d_y) (hr : 0 < rmax) (hε : 0 ≤ ε) :
    NonInjectiveForward (additiveNoiseForward (satBilinearDownsampleCLM d_s d_x d_y))
      (satSignalSet d_s d_x d_y rmax) (satNoiseSet d_s d_x d_y ε) :=
  satLinearDownsample_nonInjective hs hx hy hr hε (satBilinearDownsampleCLM d_s d_x d_y)

theorem satBilinearDownsample_fastLowerBound {d_s d_x d_y M' : ℕ}
    (pNorm : Seminorm ℝ (EuclideanSpace ℝ (Fin d_s × Fin (4 * d_x) × Fin (4 * d_y))))
    (x : Fin M' → EuclideanSpace ℝ (Fin d_s × Fin (4 * d_x) × Fin (4 * d_y)))
    (e : Fin M' → EuclideanSpace ℝ (Fin d_s × Fin d_x × Fin d_y))
    (φ : EuclideanSpace ℝ (Fin d_s × Fin d_x × Fin d_y) →
      EuclideanSpace ℝ (Fin d_s × Fin (4 * d_x) × Fin (4 * d_y))) {p : ℝ} (hp : 1 ≤ p) :
    symmetricAverageKernelSize pNorm (satBilinearDownsampleCLM d_s d_x d_y) x e p ≤
      seminormReconError pNorm
        (symmetrizedDataset (satBilinearDownsampleCLM d_s d_x d_y) x e) φ p :=
  symmetricAverageKernelSize_le_seminormReconError pNorm
    (satBilinearDownsampleCLM d_s d_x d_y) x e φ hp
end SatelliteSuperResolution

section LinearAlgebraicSharpnessWitness

/-- Concrete `1 × 2` projection matrix `[[1, 0]]` over `ℂ` for the sharpness witness. -/
def sharpnessWitnessMatrix : Matrix (Fin 1) (Fin 2) ℂ :=
  Matrix.of fun _ j ↦ if j = 0 then 1 else 0

/-- Continuous linear operator induced by `sharpnessWitnessMatrix`. -/
noncomputable def sharpnessWitnessOp :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 1) :=
  sharpnessWitnessMatrix.toEuclideanLin.toContinuousLinearMap

private lemma sharpnessWitnessOp_apply (x : EuclideanSpace ℂ (Fin 2)) :
    sharpnessWitnessOp x 0 = x 0 := by
  change (Matrix.toLpLin 2 2 sharpnessWitnessMatrix x) 0 = x 0
  rw [Matrix.toLpLin_apply, PiLp.toLp_apply]
  simp [sharpnessWitnessMatrix, Matrix.mulVec, dotProduct]

private lemma sharpnessWitness_moorePenrose_apply (y : EuclideanSpace ℂ (Fin 1)) :
    (linearAdditiveOp sharpnessWitnessOp).moorePenrose
      (isClosed_range_linearAdditiveOp sharpnessWitnessOp) y =
      WithLp.toLp 2 (WithLp.toLp 2 ![y 0 / 2, 0], WithLp.toLp 2 ![y 0 / 2]) := by
  let F := linearAdditiveOp sharpnessWitnessOp
  let w : WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 1)) :=
    WithLp.toLp 2 (WithLp.toLp 2 ![y 0 / 2, 0], WithLp.toLp 2 ![y 0 / 2])
  have hFw : F w = y := by ext i; fin_cases i; simp [F, sharpnessWitnessOp_apply, w]
  have hw_orth : w ∈ F.toLinearMap.kerᗮ := by
    rw [Submodule.mem_orthogonal']; intro u hu
    have hu0 : u.fst 0 + u.snd 0 = 0 := by
      simpa [F, sharpnessWitnessOp_apply] using
        congrArg (fun v : EuclideanSpace ℂ (Fin 1) ↦ v 0) (LinearMap.mem_ker.mp hu)
    rw [WithLp.prod_inner_apply]; simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two, Fin.sum_univ_one, w]
    change u.ofLp.1.ofLp 0 * star (y 0 / 2) + u.ofLp.1.ofLp 1 * star 0 +
      u.ofLp.2.ofLp 0 * star (y 0 / 2) = 0
    rw [eq_neg_of_add_eq_zero_right (a := u.ofLp.1.ofLp 0) (b := u.ofLp.2.ofLp 0) hu0]; simp
  have hcomp := DFunLike.congr_fun
    (F.moorePenrose_comp_eq_starProjection_ker_orthogonal (isClosed_range_linearAdditiveOp _)) w
  rw [ContinuousLinearMap.comp_apply] at hcomp
  conv_lhs => rw [← hFw, hcomp, Submodule.starProjection_eq_self_iff.mpr hw_orth]

/-- Exact sharpness witness (`Section SM 1`): on `A = [[1, 0]]`, `M' = 1`, `x = (1, 1)`, `e = 0`,
`M₁ = closedBall 0 2`, `E = closedBall 0 1`, the reflected pair stays in `M₁ × E` and for every
`1 ≤ p`, `(1 / 2) * averageKernelSize`, `symmetricAverageKernelSize`, the empirical error at
`θ(y) = (F† y).fst`, `singleAccuracyLimit`, and `accuracyLimit` all equal `√(5 / 4) > 0`. -/
theorem sharpnessWitness_attains_exact_bounds {p : ℝ} (hp : 1 ≤ p) :
    let A := sharpnessWitnessOp
    let M₁ : Set (EuclideanSpace ℂ (Fin 2)) := Metric.closedBall 0 2
    let E : Set (EuclideanSpace ℂ (Fin 1)) := Metric.closedBall 0 1
    let x : Fin 1 → EuclideanSpace ℂ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![1, 1]
    let e : Fin 1 → EuclideanSpace ℂ (Fin 1) := fun _ ↦ 0
    let θ : EuclideanSpace ℂ (Fin 1) → EuclideanSpace ℂ (Fin 2) := fun y ↦
      ((linearAdditiveOp A).moorePenrose (isClosed_range_linearAdditiveOp A) y).fst
    ∃ (hx_mem : ∀ m, x m ∈ M₁) (he_mem : ∀ m, e m ∈ E)
      (hx_refl : ∀ m, (reflectedPair A (x m) (e m)).fst ∈ M₁)
      (he_refl : ∀ m, (reflectedPair A (x m) (e m)).snd ∈ E),
      let alloc := feasibleAllocation_of_symmetrized A x e hx_mem he_mem hx_refl he_refl
      0 < symmetricAverageKernelSize (normSeminorm ℂ (EuclideanSpace ℂ (Fin 2))) A x e p ∧
      (1 / 2 : ℝ) * averageKernelSize alloc p =
        symmetricAverageKernelSize (normSeminorm ℂ (EuclideanSpace ℂ (Fin 2))) A x e p ∧
      symmetricAverageKernelSize (normSeminorm ℂ (EuclideanSpace ℂ (Fin 2))) A x e p =
        singleEmpiricalReconError alloc.dataset θ p ∧
      singleEmpiricalReconError alloc.dataset θ p = singleAccuracyLimit alloc.dataset p ∧
      singleAccuracyLimit alloc.dataset p = accuracyLimit alloc.dataset p ∧
      symmetricAverageKernelSize (normSeminorm ℂ (EuclideanSpace ℂ (Fin 2))) A x e p =
        Real.sqrt (5 / 4) := by
  intro A M₁ E x e θ
  have hmem2 : ∀ v : EuclideanSpace ℂ (Fin 2), ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 ≤ 4 → v ∈ M₁ := fun v hv ↦
    Metric.mem_closedBall.mpr <| by
      rw [dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) (by norm_num),
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; linarith
  have hx_mem : ∀ m, x m ∈ M₁ := fun _ ↦ hmem2 _ (by simp [x]; norm_num)
  have he_mem : ∀ m, e m ∈ E := fun _ ↦ by simp [E, e, Metric.mem_closedBall]
  have hy0 : (A (x 0) + e 0) 0 = 1 := by simp [A, e, x, sharpnessWitnessOp_apply]
  have hker_fst : (kernelProjection A (WithLp.toLp 2 (x 0, e 0))).fst =
      WithLp.toLp 2 ![1 / 2, 1] := by
    rw [kernelProjection_apply, linearAdditiveOp_toLp, sharpnessWitness_moorePenrose_apply,
      WithLp.sub_fst, WithLp.toLp_fst, WithLp.toLp_fst, hy0]
    ext i; fin_cases i <;> simp [x]; norm_num
  have hker_snd : (kernelProjection A (WithLp.toLp 2 (x 0, e 0))).snd =
      WithLp.toLp 2 ![-(1 / 2)] := by
    rw [kernelProjection_apply, linearAdditiveOp_toLp, sharpnessWitness_moorePenrose_apply,
      WithLp.sub_snd, WithLp.toLp_snd, WithLp.toLp_snd, hy0]
    ext i; fin_cases i; simp [e]
  have hx_refl : ∀ m, (reflectedPair A (x m) (e m)).fst ∈ M₁ := fun m ↦ by
    fin_cases m; refine hmem2 _ ?_
    rw [show (reflectedPair A (x 0) (e 0)).fst = WithLp.toLp 2 ![0, -1] by
      rw [reflectedSignal_eq, hker_fst]; ext i; fin_cases i <;> simp [x]; norm_num]; simp
  have he_refl : ∀ m, (reflectedPair A (x m) (e m)).snd ∈ E := fun m ↦ by
    fin_cases m; rw [reflectedNoise_eq, hker_snd, Metric.mem_closedBall, dist_zero_right,
      ← sq_le_one_iff₀ (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    simp [e]
  refine ⟨hx_mem, he_mem, hx_refl, he_refl, ?_⟩; dsimp only
  let alloc := feasibleAllocation_of_symmetrized A x e hx_mem he_mem hx_refl he_refl
  let sk := symmetricAverageKernelSize (normSeminorm ℂ (EuclideanSpace ℂ (Fin 2))) A x e p
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hSK : sk = Real.sqrt (5 / 4) := by
    have hnorm : ‖(kernelProjection A (WithLp.toLp 2 (x 0, e 0))).fst‖ = Real.sqrt (5 / 4) := by
      rw [hker_fst, ← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_div, norm_inv]; norm_num
    simp only [sk, symmetricAverageKernelSize_apply, Nat.cast_one, inv_one, one_mul,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, coe_normSeminorm, hnorm,
      ← Real.rpow_mul (Real.sqrt_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  have hhalf : (1 / 2 : ℝ) * averageKernelSize alloc p = sk := by
    rw [averageKernelSize_feasibleAllocation_of_symmetrized _ _ _ _ _ _ _ hp_pos]; ring
  have herr_eq : sk = singleEmpiricalReconError alloc.dataset θ p := by
    rw [singleEmpiricalReconError_feasibleAllocation_of_symmetrized,
      ← seminormReconError_normSeminorm_eq_singleEmpiricalReconError (𝕜 := ℂ),
      seminormReconError_symmetrizedDataset_moorePenrose _ A x e p]
  have hlim_single : singleEmpiricalReconError alloc.dataset θ p =
      singleAccuracyLimit alloc.dataset p := by
    refine le_antisymm ?_ (singleAccuracyLimit_le_singleEmpiricalReconError alloc.dataset θ p)
    rw [singleAccuracyLimit_apply]; refine le_csInf ⟨_, θ, rfl⟩ ?_; rintro _ ⟨φ, rfl⟩
    rw [← herr_eq, singleEmpiricalReconError_feasibleAllocation_of_symmetrized,
      ← seminormReconError_normSeminorm_eq_singleEmpiricalReconError (𝕜 := ℂ)]
    exact symmetricAverageKernelSize_le_seminormReconError _ A x e φ hp
  have hlim_set : singleAccuracyLimit alloc.dataset p = accuracyLimit alloc.dataset p := by
    refine le_antisymm ?_ (accuracyLimit_le_singleAccuracyLimit alloc.dataset hp_pos)
    rw [accuracyLimit_apply]; refine le_csInf ⟨_, fun y ↦ {θ y},
      fun _ ↦ ⟨Set.singleton_nonempty _, Bornology.isBounded_singleton⟩, rfl⟩ ?_
    rintro _ ⟨φ, hφ, rfl⟩; rw [← hlim_single, ← herr_eq]
    refine (symmetricAverageKernelSize_le_empiricalReconError A x e φ hp fun m ↦ by
      simpa [alloc.dataset_indexEquiv_symm,
        show alloc.y 0 = A (x m) + e m by fin_cases m; rfl] using
        hφ (alloc.indexEquiv.symm ⟨0, 0⟩)).trans_eq ?_
    rw [empiricalReconError_apply, empiricalReconError_apply]
    exact congrArg (· ^ (1 / p)) (congrArg₂ (· * ·) (congrArg (fun n : ℕ ↦ (n : ℝ)⁻¹)
      (by simp [alloc, FeasibleAllocation.totalSamples_eq]))
      (sum_feasibleAllocation_of_symmetrized A x e hx_mem he_mem hx_refl he_refl
        (fun q ↦ (Metric.hausdorffDist ({q.1} : Set _) (φ q.2)) ^ p)).symm)
  exact ⟨show 0 < sk from hSK ▸ Real.sqrt_pos.mpr (by norm_num),
    hhalf, herr_eq, hlim_single, hlim_set, hSK⟩

end LinearAlgebraicSharpnessWitness

end Papers.arxiv_2510_10229
