module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Giuliani, Michele Lombardi, "Robust
   Non-Linear Correlations via Polynomial Regression", arXiv:2509.09380 (v1),
   https://arxiv.org/abs/2509.09380. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_09380.Defs

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Single-Kernel HGR Reduction, Degree Monotonicity, and Separation Witnesses

This module proves degree monotonicity for `sampleHgrKb` and `sampleHgrSk`, bounds both
approximations between `|ProbabilityTheory.empiricalCorrelation a b|` and `sampleHgr a b`,
establishes exact equality with `|ProbabilityTheory.empiricalCorrelation a b|` at degree `1`,
characterizes `sampleHgrSk` via unconstrained linear least squares on centered polynomial
features (Equation (9) of `arXiv:2509.09380v1`), and verifies concrete quadratic (`Fin 3`)
and circular (`Fin 4`) separation witnesses.

## Source correspondence

* `\label{app:proof_monotonicity}` (`arXiv:2509.09380v1`): `zeroPadVec`,
  `polyFeatureMatrix_mulVec_zeroPadVec`, `sampleHgrKb_mono`, `sampleHgrSk_mono`.
* `\label{eq:hgr_kb}`, and Equation (9) (`arXiv:2509.09380v1`):
  `sampleHgrKb_one_one_eq_abs_empiricalCorrelation`, `singleKernel_constraint_iff`,
  `exists_singleKernel_lstsq_minimizer`, `sampleHgrKb_right_one_eq_of_lstsq_minimizer`,
  `sampleHgrSk_eq_max_of_lstsq_minimizers`.
* Sections 3.2, 3.3, and 4.1 (`arXiv:2509.09380v1`): `quadExampleA`, `quadExampleB`,
  `circleExampleA`, `circleExampleB`, and their correlation/HGR separation theorems.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_09380

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace

private lemma sampleHgrKb_le_of_forall {n : ℕ} {a b : Fin n → ℝ} {h k : ℕ} {c : ℝ}
    (hc : ∀ (α : Fin h → ℝ) (β : Fin k → ℝ),
      ProbabilityTheory.empiricalCorrelation (polyFeatureMatrix a h *ᵥ α)
        (polyFeatureMatrix b k *ᵥ β) ≤ c) :
    sampleHgrKb a b h k ≤ c := by
  rw [sampleHgrKb_def]
  refine csSup_le ⟨0, 0, 0, ?_⟩ ?_
  · rw [mulVec_zero, mulVec_zero, ProbabilityTheory.empiricalCorrelation_def,
      ProbabilityTheory.sampleCovariance_self, show (0 : Fin n → ℝ) = fun _ ↦ 0 from rfl,
      ProbabilityTheory.sampleVariance_const, ProbabilityTheory.sampleStdDev_const, mul_zero,
      div_zero]
  · rintro r ⟨α, β, rfl⟩; exact hc α β

private lemma centerVec_idem {n : ℕ} (x : Fin n → ℝ) :
    ProbabilityTheory.centerVec (ProbabilityTheory.centerVec x) =
      ProbabilityTheory.centerVec x := by
  ext i; rw [ProbabilityTheory.centerVec_apply, ProbabilityTheory.sampleMean_centerVec, sub_zero]

private lemma empiricalCorrelation_centerVec_both {n : ℕ} (x y : Fin n → ℝ) :
    ProbabilityTheory.empiricalCorrelation (ProbabilityTheory.centerVec x)
        (ProbabilityTheory.centerVec y) =
      ProbabilityTheory.empiricalCorrelation x y := by
  simp only [ProbabilityTheory.empiricalCorrelation_def, ProbabilityTheory.sampleCovariance_def,
    ProbabilityTheory.sampleStdDev_def, ProbabilityTheory.sampleVariance_def,
    ProbabilityTheory.sampleCentralMoment_def, ProbabilityTheory.centerVec_apply,
    ProbabilityTheory.sampleMean_centerVec, sub_zero]

private lemma empiricalCorrelation_centerVec_right {n : ℕ} (x y : Fin n → ℝ) :
    ProbabilityTheory.empiricalCorrelation x (ProbabilityTheory.centerVec y) =
      ProbabilityTheory.empiricalCorrelation x y := by
  rw [← empiricalCorrelation_centerVec_both, centerVec_idem, empiricalCorrelation_centerVec_both]

/-! ### 1. Zero-Padding and Degree Monotonicity -/

section DegreeMonotonicity
/-- Right-zero-padding a coefficient vector `α : Fin h → ℝ` to length `h'`. Indices `j` with
`j.val < h` retain `α ⟨j.val, hj⟩`, while indices with `h ≤ j.val` evaluate to `0`. -/
@[expose] def zeroPadVec {h h' : ℕ} (α : Fin h → ℝ) : Fin h' → ℝ :=
  fun j ↦ if hj : j.val < h then α ⟨j.val, hj⟩ else 0
@[simp] theorem zeroPadVec_apply_lt {h h' : ℕ} (α : Fin h → ℝ) (j : Fin h') (hj : j.val < h) :
    zeroPadVec α j = α ⟨j.val, hj⟩ := dite_eq_left hj
@[simp] theorem zeroPadVec_apply_ge {h h' : ℕ} (α : Fin h → ℝ) (j : Fin h') (hj : h ≤ j.val) :
    zeroPadVec α j = 0 := dite_eq_right (Nat.not_lt.mpr hj)
/-- Definitional unfolding of `zeroPadVec`. -/
theorem zeroPadVec_def {h h' : ℕ} (α : Fin h → ℝ) :
    (zeroPadVec α : Fin h' → ℝ) = fun j ↦ if hj : j.val < h then α ⟨j.val, hj⟩ else 0 := rfl
/-- Appending trailing zero weights (`zeroPadVec`) leaves `polyFeatureMatrix x _ *ᵥ _` unchanged
whenever `h ≤ h'`. -/
theorem polyFeatureMatrix_mulVec_zeroPadVec {n h h' : ℕ} (hh : h ≤ h') (x : Fin n → ℝ)
    (α : Fin h → ℝ) :
    polyFeatureMatrix x h' *ᵥ zeroPadVec α = polyFeatureMatrix x h *ᵥ α := by
  ext i; rw [polyFeatureMatrix_mulVec_apply, polyFeatureMatrix_mulVec_apply]
  let f : ℕ → ℝ := fun m ↦ if hm : m < h then x i ^ (m + 1) * α ⟨m, hm⟩ else 0
  have h1 : ∑ j : Fin h', x i ^ (j.val + 1) * zeroPadVec α j = ∑ m ∈ Finset.range h', f m := by
    rw [← Fin.sum_univ_eq_sum_range f]
    exact Finset.sum_congr rfl fun j _ ↦ by by_cases hj : j.val < h <;> simp [f, hj, Nat.not_lt.mp]
  have h2 : ∑ j : Fin h, x i ^ (j.val + 1) * α j = ∑ m ∈ Finset.range h, f m := by
    rw [← Fin.sum_univ_eq_sum_range f]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [f, j.isLt]
  rw [h1, h2]; symm
  refine Finset.sum_subset (Finset.range_mono hh) fun m _ hnot ↦ ?_
  simp [f, Nat.not_lt.mpr (Nat.not_lt.mp (by simpa [Finset.mem_range] using hnot))]
/-- `sampleHgrKb a b h k` is monotone nondecreasing in both kernel degrees `h` and `k`. -/
theorem sampleHgrKb_mono {n : ℕ} (a b : Fin n → ℝ) {h h' k k' : ℕ} (hh : h ≤ h') (hk : k ≤ k') :
    sampleHgrKb a b h k ≤ sampleHgrKb a b h' k' := by
  refine sampleHgrKb_le_of_forall fun α β ↦ ?_
  rw [← polyFeatureMatrix_mulVec_zeroPadVec hh a α, ← polyFeatureMatrix_mulVec_zeroPadVec hk b β]
  exact empiricalCorrelation_poly_le_sampleHgrKb a b (zeroPadVec α) (zeroPadVec β)
/-- `sampleHgrSk a b d` is monotone nondecreasing in the polynomial degree `d`. -/
theorem sampleHgrSk_mono {n : ℕ} (a b : Fin n → ℝ) {d d' : ℕ} (hd : d ≤ d') :
    sampleHgrSk a b d ≤ sampleHgrSk a b d' := by
  rw [sampleHgrSk_def, sampleHgrSk_def]
  exact max_le (le_max_of_le_left (sampleHgrKb_mono a b hd le_rfl))
    (le_max_of_le_right (sampleHgrKb_mono a b le_rfl hd))
end DegreeMonotonicity

/-! ### 2. Bounds, Pearson Domination, and Degree-(1, 1) Reduction -/

section BoundsAndDegreeOne
private lemma polyFeatureMatrix_one_mulVec {n : ℕ} (x : Fin n → ℝ) (w : Fin 1 → ℝ) :
    polyFeatureMatrix x 1 *ᵥ w = fun i ↦ w 0 * x i := by
  ext i; rw [polyFeatureMatrix_mulVec_apply, Fin.sum_univ_one]; simp [mul_comm]
private lemma abs_empiricalCorrelation_const_mul_le {n : ℕ} (c₁ c₂ : ℝ) (x y : Fin n → ℝ) :
    |ProbabilityTheory.empiricalCorrelation (fun i ↦ c₁ * x i) (fun i ↦ c₂ * y i)| ≤
      |ProbabilityTheory.empiricalCorrelation x y| := by
  have h1 : |ProbabilityTheory.empiricalCorrelation (fun i ↦ c₁ * x i) (fun i ↦ c₂ * y i)| ≤
      |ProbabilityTheory.empiricalCorrelation x (fun i ↦ c₂ * y i)| := by
    rcases lt_trichotomy c₁ 0 with hc1 | rfl | hc1
    · rw [ProbabilityTheory.empiricalCorrelation_const_mul_neg_left hc1, abs_neg]
    · simp [ProbabilityTheory.empiricalCorrelation_def,
        ProbabilityTheory.sampleCovariance_const_left]
    · rw [ProbabilityTheory.empiricalCorrelation_const_mul_pos_left hc1]
  refine h1.trans ?_
  rcases lt_trichotomy c₂ 0 with hc2 | rfl | hc2
  · rw [ProbabilityTheory.empiricalCorrelation_const_mul_neg_right hc2, abs_neg]
  · rw [ProbabilityTheory.empiricalCorrelation_comm]
    simp [ProbabilityTheory.empiricalCorrelation_def, ProbabilityTheory.sampleCovariance_const_left]
  · rw [ProbabilityTheory.empiricalCorrelation_const_mul_pos_right hc2]
/-- Kernel-based HGR approximation `sampleHgrKb a b h k` never exceeds empirical HGR maximal
correlation `sampleHgr a b`. -/
theorem sampleHgrKb_le_sampleHgr {n : ℕ} (a b : Fin n → ℝ) (h k : ℕ) :
    sampleHgrKb a b h k ≤ sampleHgr a b := by
  refine sampleHgrKb_le_of_forall fun α β ↦ ?_
  let f : ℝ → ℝ := fun t ↦ ∑ j : Fin h, t ^ (j.val + 1) * α j
  let g : ℝ → ℝ := fun t ↦ ∑ j : Fin k, t ^ (j.val + 1) * β j
  have hf_comp : f ∘ a = polyFeatureMatrix a h *ᵥ α := by
    ext i; simp [f, polyFeatureMatrix_mulVec_apply]
  have hg_comp : g ∘ b = polyFeatureMatrix b k *ᵥ β := by
    ext i; simp [g, polyFeatureMatrix_mulVec_apply]
  rw [← hf_comp, ← hg_comp, ← pearsonCorr_empiricalMeasure_eq_empiricalCorrelation,
    sampleHgr_def, ProbabilityTheory.hgrCorr_def]
  refine le_csSup ⟨1, ?_⟩ ⟨f, g, by fun_prop, by fun_prop, memLp_empiricalMeasure _,
    memLp_empiricalMeasure _, rfl⟩
  rintro s ⟨f', g', _, _, hf', hg', rfl⟩
  exact (abs_le.mp (ProbabilityTheory.abs_pearsonCorr_le_one hf' hg')).2
/-- For positive degrees `1 ≤ h` and `1 ≤ k`, `sampleHgrKb a b h k` dominates the magnitude of
sample Pearson correlation. -/
theorem abs_empiricalCorrelation_le_sampleHgrKb {n : ℕ} (a b : Fin n → ℝ) {h k : ℕ}
    (hh : 1 ≤ h) (hk : 1 ≤ k) :
    |ProbabilityTheory.empiricalCorrelation a b| ≤ sampleHgrKb a b h k := by
  have ha1 : polyFeatureMatrix a 1 *ᵥ (![1] : Fin 1 → ℝ) = a := by
    rw [polyFeatureMatrix_one_mulVec]; ext i; simp
  have hb1 : polyFeatureMatrix b 1 *ᵥ (![1] : Fin 1 → ℝ) = b := by
    rw [polyFeatureMatrix_one_mulVec]; ext i; simp
  calc |ProbabilityTheory.empiricalCorrelation a b|
      = |ProbabilityTheory.empiricalCorrelation
          (polyFeatureMatrix a 1 *ᵥ (![1] : Fin 1 → ℝ))
          (polyFeatureMatrix b 1 *ᵥ (![1] : Fin 1 → ℝ))| := by rw [ha1, hb1]
    _ ≤ sampleHgrKb a b 1 1 := abs_empiricalCorrelation_poly_le_sampleHgrKb a b ![1] ![1]
    _ ≤ sampleHgrKb a b h k := sampleHgrKb_mono a b hh hk
/-- At polynomial degrees `(1, 1)`, `sampleHgrKb a b 1 1` reduces exactly to the absolute sample
Pearson correlation `|ProbabilityTheory.empiricalCorrelation a b|`. -/
theorem sampleHgrKb_one_one_eq_abs_empiricalCorrelation {n : ℕ} (a b : Fin n → ℝ) :
    sampleHgrKb a b 1 1 = |ProbabilityTheory.empiricalCorrelation a b| := by
  refine le_antisymm ?_ (abs_empiricalCorrelation_le_sampleHgrKb a b le_rfl le_rfl)
  refine sampleHgrKb_le_of_forall fun α β ↦ ?_
  rw [polyFeatureMatrix_one_mulVec, polyFeatureMatrix_one_mulVec]
  exact (le_abs_self _).trans (abs_empiricalCorrelation_const_mul_le (α 0) (β 0) a b)
/-- For `1 ≤ d`, `sampleHgrSk a b d` dominates `|ProbabilityTheory.empiricalCorrelation a b|`. -/
theorem abs_empiricalCorrelation_le_sampleHgrSk {n : ℕ} (a b : Fin n → ℝ) {d : ℕ} (hd : 1 ≤ d) :
    |ProbabilityTheory.empiricalCorrelation a b| ≤ sampleHgrSk a b d := by
  rw [sampleHgrSk_def]
  exact le_max_of_le_left (abs_empiricalCorrelation_le_sampleHgrKb a b hd le_rfl)
/-- At degree `d = 1`, `sampleHgrSk a b 1` equals `|ProbabilityTheory.empiricalCorrelation a b|`. -/
theorem sampleHgrSk_one_eq_abs_empiricalCorrelation {n : ℕ} (a b : Fin n → ℝ) :
    sampleHgrSk a b 1 = |ProbabilityTheory.empiricalCorrelation a b| := by
  rw [sampleHgrSk_def, sampleHgrKb_one_one_eq_abs_empiricalCorrelation, max_self]
/-- For `1 ≤ d`, `sampleHgrSk a b d` is bounded above by `sampleHgrKb a b d d`. -/
theorem sampleHgrSk_le_sampleHgrKb {n : ℕ} (a b : Fin n → ℝ) {d : ℕ} (hd : 1 ≤ d) :
    sampleHgrSk a b d ≤ sampleHgrKb a b d d := by
  rw [sampleHgrSk_def]
  exact max_le (sampleHgrKb_mono a b le_rfl hd) (sampleHgrKb_mono a b hd le_rfl)
/-- Single-kernel HGR approximation `sampleHgrSk a b d` never exceeds `sampleHgr a b`. -/
theorem sampleHgrSk_le_sampleHgr {n : ℕ} (a b : Fin n → ℝ) (d : ℕ) :
    sampleHgrSk a b d ≤ sampleHgr a b := by
  rw [sampleHgrSk_def]
  exact max_le (sampleHgrKb_le_sampleHgr a b d 1) (sampleHgrKb_le_sampleHgr a b 1 d)
end BoundsAndDegreeOne

/-! ### 3. Single-Kernel Unconstrained Least-Squares Characterization -/

section SingleKernelLeastSquares
/-- In the single-kernel setting `k = 1`, the unit-variance constraint
`sampleVariance (centeredPolyFeatureMatrix b 1 *ᵥ β) = 1` uniquely fixes `β 0` up to sign as
`±(sampleStdDev b)⁻¹`. -/
theorem singleKernel_constraint_iff {n : ℕ} {b : Fin n → ℝ}
    (hb : 0 < ProbabilityTheory.sampleVariance b) (β : Fin 1 → ℝ) :
    ProbabilityTheory.sampleVariance (centeredPolyFeatureMatrix b 1 *ᵥ β) = 1 ↔
      β 0 = (ProbabilityTheory.sampleStdDev b)⁻¹ ∨
        β 0 = -(ProbabilityTheory.sampleStdDev b)⁻¹ := by
  have hsd_pos : 0 < ProbabilityTheory.sampleStdDev b :=
    (ProbabilityTheory.sampleStdDev_pos_iff_sampleVariance_pos b).mpr hb
  rw [sampleVariance_centeredPoly_mulVec, polyFeatureMatrix_one_mulVec,
    ProbabilityTheory.sampleVariance_const_mul, ← ProbabilityTheory.sampleStdDev_sq,
    ← mul_pow, show (1 : ℝ) = 1 ^ 2 by norm_num, sq_eq_sq_iff_eq_or_eq_neg]
  constructor
  · rintro (h1 | h2)
    · exact Or.inl (eq_inv_of_mul_eq_one_left h1)
    · have h3 : -β 0 * ProbabilityTheory.sampleStdDev b = 1 := by linarith
      exact Or.inr (by linarith [eq_inv_of_mul_eq_one_left h3])
  · rintro (hβ | hβ)
    · rw [hβ]; exact Or.inl (inv_mul_cancel₀ hsd_pos.ne')
    · rw [hβ]; exact Or.inr (by rw [neg_mul, inv_mul_cancel₀ hsd_pos.ne'])
private lemma toLp2_norm_sq_eq_mul_empiricalNormSq {n : ℕ} (x : Fin n → ℝ) :
    ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ ^ 2 = (n : ℝ) * empiricalNormSq x := by
  rw [EuclideanSpace.norm_sq_eq, empiricalNormSq_def]
  simp only [Real.norm_eq_abs, sq_abs]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_mul]
private noncomputable def centeredPolyToLp2Lin {n : ℕ} (a : Fin n → ℝ) (d : ℕ) :
    (Fin d → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun w := WithLp.toLp 2 (centeredPolyFeatureMatrix a d *ᵥ w)
  map_add' w₁ w₂ := by ext i; simp [mulVec_add]
  map_smul' c w := by ext i; simp [mulVec_smul]
/-- Every unconstrained polynomial least-squares problem
`α' ↦ empiricalNormSq (centeredPolyFeatureMatrix a d *ᵥ α' - standardizeByStd b)` attains its
global minimum over `Fin d → ℝ`. -/
theorem exists_singleKernel_lstsq_minimizer {n : ℕ} (a b : Fin n → ℝ) (d : ℕ) :
    ∃ α : Fin d → ℝ, ∀ α' : Fin d → ℝ,
      empiricalNormSq (centeredPolyFeatureMatrix a d *ᵥ α - standardizeByStd b) ≤
        empiricalNormSq (centeredPolyFeatureMatrix a d *ᵥ α' - standardizeByStd b) := by
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.range (centeredPolyToLp2Lin a d)
  have hcomplete : CompleteSpace K := FiniteDimensional.completeSpace ℝ K
  have : K.HasOrthogonalProjection :=
    @Submodule.HasOrthogonalProjection.ofCompleteSpace _ _ _ _ _ K hcomplete
  let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (standardizeByStd b)
  obtain ⟨α, hα⟩ := Submodule.starProjection_apply_mem K y
  refine ⟨α, fun α' ↦ ?_⟩
  have hsq : ‖y - centeredPolyToLp2Lin a d α‖ ^ 2 ≤ ‖y - centeredPolyToLp2Lin a d α'‖ ^ 2 := by
    let w := centeredPolyToLp2Lin a d α - centeredPolyToLp2Lin a d α'
    have hw : w ∈ K := K.sub_mem (LinearMap.mem_range_self _ α) (LinearMap.mem_range_self _ α')
    have hortho : ⟪y - centeredPolyToLp2Lin a d α, w⟫ = 0 := by
      have h0 := Submodule.starProjection_inner_eq_zero (K := K) y w hw; rwa [← hα] at h0
    rw [show y - centeredPolyToLp2Lin a d α' = (y - centeredPolyToLp2Lin a d α) + w by simp [w],
      norm_add_sq_real, hortho]
    nlinarith [sq_nonneg ‖w‖]
  have hsub (w : Fin d → ℝ) :
      ‖y - centeredPolyToLp2Lin a d w‖ ^ 2 = (n : ℝ) * empiricalNormSq
        (centeredPolyFeatureMatrix a d *ᵥ w - standardizeByStd b) := by
    have heq : y - centeredPolyToLp2Lin a d w =
        -(WithLp.toLp 2 (centeredPolyFeatureMatrix a d *ᵥ w - standardizeByStd b) :
          EuclideanSpace ℝ (Fin n)) := by ext i; simp [y, centeredPolyToLp2Lin]
    rw [heq, norm_neg, toLp2_norm_sq_eq_mul_empiricalNormSq]
  rw [hsub α, hsub α'] at hsq
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [empiricalNormSq_def]
  · exact (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hn)).mp hsq
private lemma empiricalNormSq_sub_of_sampleMean_eq_zero {n : ℕ} {v w : Fin n → ℝ}
    (hv : ProbabilityTheory.sampleMean v = 0) (hw : ProbabilityTheory.sampleMean w = 0) :
    empiricalNormSq (v - w) =
      ProbabilityTheory.sampleVariance v - 2 * ProbabilityTheory.sampleCovariance v w +
        ProbabilityTheory.sampleVariance w := by
  rw [← empiricalNormSq_eq_sampleVariance_of_sampleMean_eq_zero hv,
    ← empiricalNormSq_eq_sampleVariance_of_sampleMean_eq_zero hw,
    empiricalNormSq_def, empiricalNormSq_def, empiricalNormSq_def,
    ProbabilityTheory.sampleCovariance_def, hv, hw, Fintype.card_fin, div_eq_inv_mul]
  simp only [Pi.sub_apply, sub_zero]
  have hsum : ∑ i : Fin n, (v i - w i) ^ 2 =
      ∑ i : Fin n, v i ^ 2 - 2 * ∑ i : Fin n, v i * w i + ∑ i : Fin n, w i ^ 2 := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  rw [hsum]; ring
private lemma sampleCovariance_eq_empiricalCorrelation_mul_stdDev {n : ℕ} {v z : Fin n → ℝ}
    (hz : ProbabilityTheory.sampleStdDev z = 1) :
    ProbabilityTheory.sampleCovariance v z =
      ProbabilityTheory.empiricalCorrelation v z * ProbabilityTheory.sampleStdDev v := by
  rw [ProbabilityTheory.empiricalCorrelation_def, hz, mul_one]
  rcases eq_or_ne (ProbabilityTheory.sampleStdDev v) 0 with h0 | hne
  · rw [h0, mul_zero]
    have hconst : ∀ i j, v i = v j := (ProbabilityTheory.sampleStdDev_eq_zero_iff v).mp h0
    rcases isEmpty_or_nonempty (Fin n) with hempty | ⟨⟨i₀⟩⟩
    · exact ProbabilityTheory.sampleCovariance_of_isEmpty v z
    · rw [show v = fun _ ↦ v i₀ from funext fun i ↦ hconst i i₀,
        ProbabilityTheory.sampleCovariance_const_left]
  · exact (div_mul_cancel₀ _ hne).symm
private lemma empiricalNormSq_sub_standardizeByStd {n : ℕ} {b v : Fin n → ℝ}
    (hb : 0 < ProbabilityTheory.sampleVariance b) (hv : ProbabilityTheory.sampleMean v = 0) :
    empiricalNormSq (v - standardizeByStd b) =
      (ProbabilityTheory.sampleStdDev v -
          ProbabilityTheory.empiricalCorrelation v (standardizeByStd b)) ^ 2 +
        (1 - ProbabilityTheory.empiricalCorrelation v (standardizeByStd b) ^ 2) := by
  have hsdz : ProbabilityTheory.sampleStdDev (standardizeByStd b) = 1 := by
    rw [ProbabilityTheory.sampleStdDev_def, sampleVariance_standardizeByStd hb, Real.sqrt_one]
  rw [empiricalNormSq_sub_of_sampleMean_eq_zero hv (sampleMean_standardizeByStd b),
    sampleVariance_standardizeByStd hb, ← ProbabilityTheory.sampleStdDev_sq,
    sampleCovariance_eq_empiricalCorrelation_mul_stdDev hsdz]; ring
private lemma empiricalNormSq_smul_sub_standardizeByStd {n : ℕ} {b v : Fin n → ℝ}
    (hb : 0 < ProbabilityTheory.sampleVariance b) (hv : ProbabilityTheory.sampleMean v = 0)
    (hv_pos : 0 < ProbabilityTheory.sampleVariance v) :
    let s := ProbabilityTheory.empiricalCorrelation v (standardizeByStd b)
    let σ := ProbabilityTheory.sampleStdDev v
    empiricalNormSq ((s / σ) • v - standardizeByStd b) = 1 - s ^ 2 := by
  intro s σ
  have hσ_ne : σ ≠ 0 :=
    ((ProbabilityTheory.sampleStdDev_pos_iff_sampleVariance_pos v).mpr hv_pos).ne'
  have hsdz : ProbabilityTheory.sampleStdDev (standardizeByStd b) = 1 := by
    rw [ProbabilityTheory.sampleStdDev_def, sampleVariance_standardizeByStd hb, Real.sqrt_one]
  have hmean_smul : ProbabilityTheory.sampleMean (fun i ↦ (s / σ) * v i) = 0 := by
    rw [ProbabilityTheory.sampleMean_const_mul, hv, mul_zero]
  rw [show (s / σ) • v = fun i ↦ (s / σ) * v i from rfl,
    empiricalNormSq_sub_of_sampleMean_eq_zero hmean_smul (sampleMean_standardizeByStd b),
    sampleVariance_standardizeByStd hb, ProbabilityTheory.sampleVariance_const_mul,
    ← ProbabilityTheory.sampleStdDev_sq, ProbabilityTheory.sampleCovariance_const_mul_left,
    sampleCovariance_eq_empiricalCorrelation_mul_stdDev hsdz]
  change (s / σ) ^ 2 * σ ^ 2 - 2 * ((s / σ) * (s * σ)) + 1 = 1 - s ^ 2
  rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hσ_ne), div_mul_eq_mul_div, mul_div_assoc,
    mul_div_cancel_right₀ _ hσ_ne]; ring
private lemma empiricalCorrelation_right_standardizeByStd {n : ℕ} {b : Fin n → ℝ}
    (hb : 0 < ProbabilityTheory.sampleVariance b) (v : Fin n → ℝ) :
    ProbabilityTheory.empiricalCorrelation v (standardizeByStd b) =
      ProbabilityTheory.empiricalCorrelation v b := by
  have hsd_pos : 0 < (ProbabilityTheory.sampleStdDev b)⁻¹ :=
    inv_pos.mpr ((ProbabilityTheory.sampleStdDev_pos_iff_sampleVariance_pos b).mpr hb)
  have hz_eq : standardizeByStd b =
      fun i ↦ (ProbabilityTheory.sampleStdDev b)⁻¹ * ProbabilityTheory.centerVec b i := by
    ext i; simp [div_eq_inv_mul]
  rw [hz_eq, ProbabilityTheory.empiricalCorrelation_const_mul_pos_right hsd_pos,
    empiricalCorrelation_centerVec_right]
/-- Any unconstrained least-squares minimizer `α` of
`α' ↦ empiricalNormSq (centeredPolyFeatureMatrix a d *ᵥ α' - standardizeByStd b)` realizes
`sampleHgrKb a b d 1` as the empirical Pearson correlation between
`centeredPolyFeatureMatrix a d *ᵥ α` and `b`. -/
theorem sampleHgrKb_right_one_eq_of_lstsq_minimizer {n d : ℕ} {a b : Fin n → ℝ}
    (hb : 0 < ProbabilityTheory.sampleVariance b) {α : Fin d → ℝ}
    (hmin : ∀ α' : Fin d → ℝ,
      empiricalNormSq (centeredPolyFeatureMatrix a d *ᵥ α - standardizeByStd b) ≤
        empiricalNormSq (centeredPolyFeatureMatrix a d *ᵥ α' - standardizeByStd b)) :
    sampleHgrKb a b d 1 =
      ProbabilityTheory.empiricalCorrelation (centeredPolyFeatureMatrix a d *ᵥ α) b := by
  let z := standardizeByStd b
  let u := centeredPolyFeatureMatrix a d *ᵥ α
  let s₀ := ProbabilityTheory.empiricalCorrelation u z
  have hs₀_eq : s₀ = ProbabilityTheory.empiricalCorrelation u b :=
    empiricalCorrelation_right_standardizeByStd hb u
  have hu_mean : ProbabilityTheory.sampleMean u = 0 := sampleMean_centeredPoly_mulVec a d α
  have hopt_pair : 0 ≤ s₀ ∧ empiricalNormSq (u - z) = 1 - s₀ ^ 2 := by
    rcases eq_or_lt_of_le (ProbabilityTheory.sampleVariance_nonneg u) with hu0 | hu_pos
    · have hsd0 : ProbabilityTheory.sampleStdDev u = 0 := by
        rw [ProbabilityTheory.sampleStdDev_def, ← hu0, Real.sqrt_zero]
      have hs0_zero : s₀ = 0 := by simp [s₀, ProbabilityTheory.empiricalCorrelation_def, hsd0]
      refine ⟨hs0_zero.ge, ?_⟩
      rw [empiricalNormSq_sub_standardizeByStd hb hu_mean, hsd0, hs0_zero]; ring
    · let σ₀ := ProbabilityTheory.sampleStdDev u
      have hσ₀_pos : 0 < σ₀ :=
        (ProbabilityTheory.sampleStdDev_pos_iff_sampleVariance_pos u).mpr hu_pos
      have hle := hmin ((s₀ / σ₀) • α)
      rw [mulVec_smul] at hle
      change empiricalNormSq (u - z) ≤ empiricalNormSq ((s₀ / σ₀) • u - z) at hle
      rw [empiricalNormSq_sub_standardizeByStd hb hu_mean,
        empiricalNormSq_smul_sub_standardizeByStd hb hu_mean hu_pos] at hle
      have hdiff_zero : σ₀ - s₀ = 0 :=
        sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
      refine ⟨sub_eq_zero.mp hdiff_zero ▸ hσ₀_pos.le, ?_⟩
      rw [empiricalNormSq_sub_standardizeByStd hb hu_mean]
      change (σ₀ - s₀) ^ 2 + (1 - s₀ ^ 2) = 1 - s₀ ^ 2; rw [hdiff_zero]; ring
  rcases hopt_pair with ⟨hs₀_nonneg, hopt_norm⟩
  rw [← hs₀_eq]
  refine le_antisymm ?_ ?_
  · refine sampleHgrKb_le_of_forall fun α' β' ↦ ?_
    let v := centeredPolyFeatureMatrix a d *ᵥ α'
    have hv_mean : ProbabilityTheory.sampleMean v = 0 := sampleMean_centeredPoly_mulVec a d α'
    have hcorr_bound :
        |ProbabilityTheory.empiricalCorrelation (polyFeatureMatrix a d *ᵥ α')
            (polyFeatureMatrix b 1 *ᵥ β')| ≤
          |ProbabilityTheory.empiricalCorrelation v z| := by
      rw [← empiricalCorrelation_centerVec_both, ← centeredPolyFeatureMatrix_mulVec_eq_centerVec,
        polyFeatureMatrix_one_mulVec, empiricalCorrelation_centerVec_right,
        empiricalCorrelation_right_standardizeByStd hb]
      simpa using abs_empiricalCorrelation_const_mul_le 1 (β' 0) v b
    refine (le_abs_self _).trans (hcorr_bound.trans ?_)
    let s := ProbabilityTheory.empiricalCorrelation v z
    change |s| ≤ s₀
    rcases eq_or_lt_of_le (ProbabilityTheory.sampleVariance_nonneg v) with hv0 | hv_pos
    · have hsdv0 : ProbabilityTheory.sampleStdDev v = 0 := by
        rw [ProbabilityTheory.sampleStdDev_def, ← hv0, Real.sqrt_zero]
      have hs0 : s = 0 := by simp [s, ProbabilityTheory.empiricalCorrelation_def, hsdv0]
      rw [hs0, abs_zero]; exact hs₀_nonneg
    · let σ := ProbabilityTheory.sampleStdDev v
      have hle := hmin ((s / σ) • α')
      rw [mulVec_smul] at hle
      change empiricalNormSq (u - z) ≤ empiricalNormSq ((s / σ) • v - z) at hle
      rw [hopt_norm, empiricalNormSq_smul_sub_standardizeByStd hb hv_mean hv_pos] at hle
      have hsq : s ^ 2 ≤ s₀ ^ 2 := by linarith
      rwa [← abs_of_nonneg hs₀_nonneg, ← sq_le_sq]
  · have hb1 : polyFeatureMatrix b 1 *ᵥ (![1] : Fin 1 → ℝ) = b := by
      rw [polyFeatureMatrix_one_mulVec]; ext i; simp
    have hu_eq : u = ProbabilityTheory.centerVec (polyFeatureMatrix a d *ᵥ α) :=
      centeredPolyFeatureMatrix_mulVec_eq_centerVec a d α
    have hcorr1 : s₀ = ProbabilityTheory.empiricalCorrelation
        (polyFeatureMatrix a d *ᵥ α) (polyFeatureMatrix b 1 *ᵥ (![1] : Fin 1 → ℝ)) := by
      rw [hb1, hs₀_eq, hu_eq, ← empiricalCorrelation_centerVec_both, centerVec_idem,
        empiricalCorrelation_centerVec_both]
    rw [hcorr1]; exact empiricalCorrelation_poly_le_sampleHgrKb a b α ![1]
/-- Equation (9) of `arXiv:2509.09380v1`: when `a` and `b` have strictly positive sample variance,
`sampleHgrSk a b d` equals the maximum of the two directional Pearson correlations attained by the
unconstrained polynomial least-squares minimizers `α` and `β`. -/
theorem sampleHgrSk_eq_max_of_lstsq_minimizers {n d : ℕ} {a b : Fin n → ℝ}
    (ha : 0 < ProbabilityTheory.sampleVariance a) (hb : 0 < ProbabilityTheory.sampleVariance b)
    {α β : Fin d → ℝ}
    (hα : ∀ α' : Fin d → ℝ,
      empiricalNormSq (centeredPolyFeatureMatrix a d *ᵥ α - standardizeByStd b) ≤
        empiricalNormSq (centeredPolyFeatureMatrix a d *ᵥ α' - standardizeByStd b))
    (hβ : ∀ β' : Fin d → ℝ,
      empiricalNormSq (centeredPolyFeatureMatrix b d *ᵥ β - standardizeByStd a) ≤
        empiricalNormSq (centeredPolyFeatureMatrix b d *ᵥ β' - standardizeByStd a)) :
    sampleHgrSk a b d =
      max (ProbabilityTheory.empiricalCorrelation (centeredPolyFeatureMatrix a d *ᵥ α) b)
        (ProbabilityTheory.empiricalCorrelation a (centeredPolyFeatureMatrix b d *ᵥ β)) := by
  rw [sampleHgrSk_def, sampleHgrKb_right_one_eq_of_lstsq_minimizer hb hα,
    sampleHgrKb_comm a b 1 d, sampleHgrKb_right_one_eq_of_lstsq_minimizer ha hβ,
    ProbabilityTheory.empiricalCorrelation_comm a]
end SingleKernelLeastSquares

/-! ### 4. Concrete Quadratic (`Fin 3`) and Circular (`Fin 4`) Separation Witnesses -/

section SeparationWitnesses
/-- Three-point quadratic witness input vector `[-1, 0, 1]`. -/
@[expose] def quadExampleA : Fin 3 → ℝ := ![-1, 0, 1]
/-- Three-point quadratic witness output vector `[1, 0, 1]`. -/
@[expose] def quadExampleB : Fin 3 → ℝ := ![1, 0, 1]
/-- On `(quadExampleA, quadExampleB)`, linear Pearson correlation vanishes. -/
theorem quadExample_empiricalCorrelation_eq_zero :
    ProbabilityTheory.empiricalCorrelation quadExampleA quadExampleB = 0 := by
  have hmA : ProbabilityTheory.sampleMean quadExampleA = 0 := by
    rw [ProbabilityTheory.sampleMean_apply, Fin.sum_univ_three, Fintype.card_fin]
    norm_num [quadExampleA]
  have hmB : ProbabilityTheory.sampleMean quadExampleB = 2 / 3 := by
    rw [ProbabilityTheory.sampleMean_apply, Fin.sum_univ_three, Fintype.card_fin]
    norm_num [quadExampleB]
  have hcov : ProbabilityTheory.sampleCovariance quadExampleA quadExampleB = 0 := by
    rw [ProbabilityTheory.sampleCovariance_def, hmA, hmB, Fin.sum_univ_three, Fintype.card_fin]
    norm_num [quadExampleA, quadExampleB]
  rw [ProbabilityTheory.empiricalCorrelation_def, hcov, zero_div]
/-- Degree-1 single-kernel HGR vanishes on `(quadExampleA, quadExampleB)`. -/
theorem quadExample_hgrSk_one_eq_zero : sampleHgrSk quadExampleA quadExampleB 1 = 0 := by
  rw [sampleHgrSk_one_eq_abs_empiricalCorrelation, quadExample_empiricalCorrelation_eq_zero,
    abs_zero]
/-- Degree-`(2, 1)` kernel HGR detects the functional quadratic relation `b = a ^ 2` with
correlation `1`. -/
theorem quadExample_hgrKb_two_one_eq_one : sampleHgrKb quadExampleA quadExampleB 2 1 = 1 := by
  refine le_antisymm (sampleHgrKb_le_one _ _ _ _) ?_
  have hα : polyFeatureMatrix quadExampleA 2 *ᵥ (![0, 1] : Fin 2 → ℝ) = quadExampleB := by
    ext i; fin_cases i <;>
      simp [polyFeatureMatrix_mulVec_apply, Fin.sum_univ_two, quadExampleA, quadExampleB]
  have hβ : polyFeatureMatrix quadExampleB 1 *ᵥ (![1] : Fin 1 → ℝ) = quadExampleB := by
    ext i; fin_cases i <;> simp [polyFeatureMatrix_mulVec_apply, quadExampleB]
  have hvar : 0 < ProbabilityTheory.sampleVariance quadExampleB :=
    (ProbabilityTheory.sampleVariance_pos_iff quadExampleB).mpr ⟨0, 1, by norm_num [quadExampleB]⟩
  calc (1 : ℝ) = ProbabilityTheory.empiricalCorrelation quadExampleB quadExampleB :=
        (ProbabilityTheory.empiricalCorrelation_self hvar).symm
    _ = ProbabilityTheory.empiricalCorrelation
          (polyFeatureMatrix quadExampleA 2 *ᵥ (![0, 1] : Fin 2 → ℝ))
          (polyFeatureMatrix quadExampleB 1 *ᵥ (![1] : Fin 1 → ℝ)) := by rw [hα, hβ]
    _ ≤ sampleHgrKb quadExampleA quadExampleB 2 1 :=
        empiricalCorrelation_poly_le_sampleHgrKb quadExampleA quadExampleB ![0, 1] ![1]
/-- Degree-2 single-kernel HGR achieves `1` on `(quadExampleA, quadExampleB)`. -/
theorem quadExample_hgrSk_two_eq_one : sampleHgrSk quadExampleA quadExampleB 2 = 1 := by
  rw [sampleHgrSk_def]
  exact le_antisymm (max_le (sampleHgrKb_le_one _ _ _ _) (sampleHgrKb_le_one _ _ _ _))
    (quadExample_hgrKb_two_one_eq_one ▸ le_max_left _ _)
/-- Four-point symmetric circular witness input vector `[-1, 1, 0, 0]`. -/
@[expose] def circleExampleA : Fin 4 → ℝ := ![-1, 1, 0, 0]
/-- Four-point symmetric circular witness output vector `[0, 0, -1, 1]`. -/
@[expose] def circleExampleB : Fin 4 → ℝ := ![0, 0, -1, 1]
/-- Every point of `(circleExampleA, circleExampleB)` lies on the unit circle
`a_i ^ 2 + b_i ^ 2 = 1`. -/
theorem circleExample_unit_circle (i : Fin 4) :
    circleExampleA i ^ 2 + circleExampleB i ^ 2 = 1 := by
  fin_cases i <;> norm_num [circleExampleA, circleExampleB]
private lemma sampleHgrKb_right_one_eq_zero_of_cov_eq_zero {n : ℕ} {a b : Fin n → ℝ} {d : ℕ}
    (hcov : ∀ α : Fin d → ℝ,
      ProbabilityTheory.sampleCovariance (polyFeatureMatrix a d *ᵥ α) b = 0) :
    sampleHgrKb a b d 1 = 0 := by
  refine le_antisymm (sampleHgrKb_le_of_forall fun α β ↦ ?_) (sampleHgrKb_nonneg _ _ _ _)
  rw [polyFeatureMatrix_one_mulVec]
  rcases lt_trichotomy (β 0) 0 with hβ | hβ0 | hβ
  · rw [ProbabilityTheory.empiricalCorrelation_const_mul_neg_right hβ,
      ProbabilityTheory.empiricalCorrelation_def, hcov α]; simp
  · rw [hβ0, ProbabilityTheory.empiricalCorrelation_comm]
    simp [ProbabilityTheory.empiricalCorrelation_def, ProbabilityTheory.sampleCovariance_const_left]
  · rw [ProbabilityTheory.empiricalCorrelation_const_mul_pos_right hβ,
      ProbabilityTheory.empiricalCorrelation_def, hcov α]; simp
/-- Single-kernel HGR `sampleHgrSk circleExampleA circleExampleB d` vanishes for every degree
`d : ℕ`, illustrating its blindness to symmetric non-functional co-dependencies. -/
theorem circleExample_hgrSk_eq_zero (d : ℕ) : sampleHgrSk circleExampleA circleExampleB d = 0 := by
  have hmA : ProbabilityTheory.sampleMean circleExampleA = 0 := by
    rw [ProbabilityTheory.sampleMean_apply, Fin.sum_univ_four, Fintype.card_fin]
    norm_num [circleExampleA]
  have hmB : ProbabilityTheory.sampleMean circleExampleB = 0 := by
    rw [ProbabilityTheory.sampleMean_apply, Fin.sum_univ_four, Fintype.card_fin]
    norm_num [circleExampleB]
  have hleft : sampleHgrKb circleExampleA circleExampleB d 1 = 0 := by
    refine sampleHgrKb_right_one_eq_zero_of_cov_eq_zero fun α ↦ ?_
    have hu2 : (polyFeatureMatrix circleExampleA d *ᵥ α) 2 = 0 := by
      simp [polyFeatureMatrix_mulVec_apply, circleExampleA]
    have hu3 : (polyFeatureMatrix circleExampleA d *ᵥ α) 3 = 0 := by
      simp [polyFeatureMatrix_mulVec_apply, circleExampleA]
    rw [ProbabilityTheory.sampleCovariance_def, hmB, Fin.sum_univ_four, Fintype.card_fin, hu2, hu3]
    norm_num [circleExampleB]
  have hright : sampleHgrKb circleExampleA circleExampleB 1 d = 0 := by
    rw [sampleHgrKb_comm]
    refine sampleHgrKb_right_one_eq_zero_of_cov_eq_zero fun β ↦ ?_
    have hv0 : (polyFeatureMatrix circleExampleB d *ᵥ β) 0 = 0 := by
      simp [polyFeatureMatrix_mulVec_apply, circleExampleB]
    have hv1 : (polyFeatureMatrix circleExampleB d *ᵥ β) 1 = 0 := by
      simp [polyFeatureMatrix_mulVec_apply, circleExampleB]
    rw [ProbabilityTheory.sampleCovariance_def, hmA, Fin.sum_univ_four, Fintype.card_fin, hv0, hv1]
    norm_num [circleExampleA]
  rw [sampleHgrSk_def, hleft, hright, max_self]
/-- Dual-kernel degree-`(2, 2)` HGR detects the circular relationship `a ^ 2 = 1 - b ^ 2` with
exact correlation `1` via `α = ![0, 1]` and `β = ![0, -1]`. -/
theorem circleExample_hgrKb_two_two_eq_one : sampleHgrKb circleExampleA circleExampleB 2 2 = 1 := by
  refine le_antisymm (sampleHgrKb_le_one _ _ _ _) ?_
  let u := polyFeatureMatrix circleExampleA 2 *ᵥ (![0, 1] : Fin 2 → ℝ)
  let v := polyFeatureMatrix circleExampleB 2 *ᵥ (![0, -1] : Fin 2 → ℝ)
  have hu : u = ![1, 1, 0, 0] := by
    ext i; fin_cases i <;>
      norm_num [u, polyFeatureMatrix_mulVec_apply, Fin.sum_univ_two, circleExampleA]
  have hv : v = ![0, 0, -1, -1] := by
    ext i; fin_cases i <;>
      norm_num [v, polyFeatureMatrix_mulVec_apply, Fin.sum_univ_two, circleExampleB]
  have hmU : ProbabilityTheory.sampleMean u = 1 / 2 := by
    rw [hu, ProbabilityTheory.sampleMean_apply, Fin.sum_univ_four, Fintype.card_fin]; norm_num
  have hmV : ProbabilityTheory.sampleMean v = -1 / 2 := by
    rw [hv, ProbabilityTheory.sampleMean_apply, Fin.sum_univ_four, Fintype.card_fin]; norm_num
  have hcv : ProbabilityTheory.centerVec v = ProbabilityTheory.centerVec u := by
    ext i; simp only [ProbabilityTheory.centerVec_apply, hmU, hmV]
    fin_cases i <;> simp [hu, hv] <;> norm_num
  have hvar : 0 < ProbabilityTheory.sampleVariance (ProbabilityTheory.centerVec u) :=
    (ProbabilityTheory.sampleVariance_pos_iff _).mpr ⟨0, 2, by
      simp only [ProbabilityTheory.centerVec_apply, hmU]; norm_num [hu]⟩
  calc (1 : ℝ) = ProbabilityTheory.empiricalCorrelation
        (ProbabilityTheory.centerVec u) (ProbabilityTheory.centerVec u) :=
        (ProbabilityTheory.empiricalCorrelation_self hvar).symm
    _ = ProbabilityTheory.empiricalCorrelation
          (ProbabilityTheory.centerVec u) (ProbabilityTheory.centerVec v) := by rw [hcv]
    _ = ProbabilityTheory.empiricalCorrelation u v := empiricalCorrelation_centerVec_both u v
    _ ≤ sampleHgrKb circleExampleA circleExampleB 2 2 :=
        empiricalCorrelation_poly_le_sampleHgrKb circleExampleA circleExampleB ![0, 1] ![0, -1]
end SeparationWitnesses

end Papers.arxiv_2509_09380

end
