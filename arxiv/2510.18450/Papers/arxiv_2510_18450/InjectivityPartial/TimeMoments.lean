module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sombuddha Bhattacharyya, Tuhin Mondal,
   Suman Kumar Sahoo, "The Momentum Light Ray Transform", arXiv:2510.18450v1,
   https://arxiv.org/abs/2510.18450v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_18450.InjectivityFull.SpatialMRT
public import Papers.arxiv_2510_18450.TensorAlgebra
public import Papers.arxiv_2510_18450.TransformCalculus

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Time Moments, Partial Spatial Cone, and Great-Circle Analytic Continuation

This module defines the `r`-th time-moment tensor field `timeMomentTensor` and the open spatial
partial cone `partialConeVecs` (`C_n`), establishes smoothness, compact support, symmetry, and
`JOpSub`-preservation of `timeMomentTensor`, proves the partial-sphere vanishing orthogonality
relation `timeMoment_orth_vanish_partial`, and proves great-circle trigonometric-polynomial
analytic continuation (`spatialMomentFourier_eq_zero_of_sphere_orth`) for `n ≥ 3`.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_18450

open MeasureTheory Set
open scoped InnerProductSpace Topology

section TimeMomentsAndPartialCone

/-- The `r`-th time moment tensor `∫ t : ℝ, t^r • A (t, x)` of a spacetime `m`-tensor field `A`,
viewed as a spatial `m`-tensor-valued field on `SpaceVec n`. -/
def timeMomentTensor {n m : ℕ} (r : ℕ) (A : Spacetime n → (Spacetime n) [×m]→L[ℝ] ℂ)
    (x : SpaceVec n) : (Spacetime n) [×m]→L[ℝ] ℂ :=
  ∫ t : ℝ, (t : ℂ) ^ r • A (lightDir t x)

/-- Function-level unfolding of `timeMomentTensor`. -/
lemma timeMomentTensor_def {n m : ℕ} (r : ℕ)
    (A : Spacetime n → (Spacetime n) [×m]→L[ℝ] ℂ) :
    timeMomentTensor r A = fun x ↦ ∫ t : ℝ, (t : ℂ) ^ r • A (lightDir t x) := by rfl

@[simp]
theorem timeMomentTensor_apply {n m : ℕ} (r : ℕ)
    (A : Spacetime n → (Spacetime n) [×m]→L[ℝ] ℂ) (x : SpaceVec n) :
    timeMomentTensor r A x = ∫ t : ℝ, (t : ℂ) ^ r • A (lightDir t x) := by rfl

private lemma abs_gt_notMem_Icc_p {S s : ℝ} (hs : s ∉ Icc (-S) S) : S < |s| := by
  rw [mem_Icc, not_and_or, not_le, not_le] at hs
  rcases hs with h | h <;> [exact lt_abs.mpr (Or.inr (by linarith)); exact lt_abs.mpr (Or.inl h)]

/-- Existence of a common cutoff radius `R ≥ 0` bounding both time and space support of `A`. -/
theorem exists_time_and_space_cutoff {n m : ℕ} {A : Spacetime n → (Spacetime n) [×m]→L[ℝ] ℂ}
    (hA : IsSmoothCompactSymTensor n m A) :
    ∃ R ≥ 0, (∀ (x : SpaceVec n) (t : ℝ), R < |t| → A (lightDir t x) = 0) ∧
      (∀ (x : SpaceVec n) (t : ℝ), R < ‖x‖ → A (lightDir t x) = 0) := by
  obtain ⟨R₀, hR₀⟩ := hA.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : Spacetime n)
  refine ⟨max R₀ 0, le_max_right _ _, fun x t ht ↦ ?_, fun x t hx ↦ ?_⟩ <;>
    refine image_eq_zero_of_notMem_tsupport fun hm ↦ ?_ <;>
    have hb := hR₀ hm <;> rw [Metric.mem_closedBall, dist_zero_right] at hb
  · have hsq : |t| ^ 2 ≤ ‖lightDir t x‖ ^ 2 := by
      rw [norm_sq_lightDir, sq_abs]; linarith [sq_nonneg ‖x‖]
    nlinarith [abs_nonneg t, norm_nonneg (lightDir t x), le_max_left R₀ 0]
  · have hsq : ‖x‖ ^ 2 ≤ ‖lightDir t x‖ ^ 2 := by rw [norm_sq_lightDir]; linarith [sq_nonneg t]
    nlinarith [norm_nonneg x, norm_nonneg (lightDir t x), le_max_left R₀ 0]

private lemma lightDir_time_space_eq_p {n : ℕ} (t : ℝ) (x : SpaceVec n) :
    lightDir t x = t • EuclideanSpace.single 0 (1 : ℝ) + lightDirLinearCLM n x := by
  ext i; refine Fin.cases ?_ ?_ i <;> simp

private lemma continuous_lightDir_line_p {n : ℕ} (x : SpaceVec n) :
    Continuous (fun t : ℝ ↦ lightDir t x) := by
  simp_rw [lightDir_time_space_eq_p]
  exact (continuous_id.smul continuous_const).add continuous_const

/-- Smoothness (`C^∞`) of `timeMomentTensor r A` on `SpaceVec n`. -/
theorem contDiff_timeMomentTensor {n m : ℕ} (r : ℕ)
    {A : Spacetime n → (Spacetime n) [×m]→L[ℝ] ℂ}
    (hA : IsSmoothCompactSymTensor n m A) : ContDiff ℝ (⊤ : ℕ∞) (timeMomentTensor r A) := by
  obtain ⟨R, _, hvan, _⟩ := exists_time_and_space_cutoff hA
  let F : SpaceVec n → ℝ → (Spacetime n) [×m]→L[ℝ] ℂ :=
    fun x t ↦ (t : ℂ) ^ r • A (lightDir t x)
  have harg : ContDiff ℝ (⊤ : ℕ∞) (fun p : SpaceVec n × ℝ ↦ lightDir p.2 p.1) := by
    simp_rw [lightDir_time_space_eq_p]
    exact (contDiff_snd.smul contDiff_const).add
      ((lightDirLinearCLM n).contDiff.comp contDiff_fst)
  have hF : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry F) :=
    ((Complex.ofRealCLM.contDiff.comp contDiff_snd).pow r).smul (hA.contDiff.comp harg)
  have hparam := hF.contDiffOn.parametric_integral isOpen_univ (k := Icc (-R) R) (s₀ := Icc (-R) R)
    isCompact_Icc Subset.rfl (measure_Icc_lt_top (μ := volume)).ne
  rw [show timeMomentTensor r A = fun x : SpaceVec n ↦ ∫ t in Icc (-R) R, F x t from by
    ext x v; rw [timeMomentTensor_apply, ← setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro t ht; simp [hvan x t (abs_gt_notMem_Icc_p ht)]]
  exact contDiffOn_univ.mp hparam

/-- Compact support of `timeMomentTensor r A` on `SpaceVec n`. -/
theorem hasCompactSupport_timeMomentTensor {n m : ℕ} (r : ℕ)
    {A : Spacetime n → (Spacetime n) [×m]→L[ℝ] ℂ}
    (hA : IsSmoothCompactSymTensor n m A) : HasCompactSupport (timeMomentTensor r A) := by
  obtain ⟨R, _, _, hvan⟩ := exists_time_and_space_cutoff hA
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : SpaceVec n) R)
    fun x hx ↦ ?_
  rw [Function.mem_support] at hx; rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hlt; rw [not_le] at hlt; exact hx (by simp [timeMomentTensor_apply, hvan x _ hlt])

/-- Integrability of the `t`-integrand defining `timeMomentTensor r A x`. -/
theorem integrable_timeMoment_integrand {n m : ℕ} (r : ℕ)
    {A : Spacetime n → (Spacetime n) [×m]→L[ℝ] ℂ}
    (hA : IsSmoothCompactSymTensor n m A) (x : SpaceVec n) :
    Integrable (fun t : ℝ ↦ (t : ℂ) ^ r • A (lightDir t x)) volume := by
  obtain ⟨R, _, hvan, _⟩ := exists_time_and_space_cutoff hA
  refine ((Complex.continuous_ofReal.pow r).smul
    (hA.contDiff.continuous.comp (continuous_lightDir_line_p x))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R))
        fun t ht ↦ by_contra fun hnot ↦ ht (by simp [hvan x t (abs_gt_notMem_Icc_p hnot)]))

/-- Pointwise symmetry of `timeMomentTensor r A x` in `SymmetricTensorSpace (Spacetime n) m`. -/
theorem timeMomentTensor_mem_symmetricTensorSpace {n m : ℕ} (r : ℕ)
    {A : Spacetime n → (Spacetime n) [×m]→L[ℝ] ℂ}
    (hA : IsSmoothCompactSymTensor n m A) (x : SpaceVec n) :
    timeMomentTensor r A x ∈ SymmetricTensorSpace (Spacetime n) m := by
  rw [mem_symmetricTensorSpace_iff]; intro σ v
  let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ Spacetime n) ℂ
  have hint := integrable_timeMoment_integrand r hA x
  change L (v ∘ σ) (timeMomentTensor r A x) = L v (timeMomentTensor r A x)
  rw [timeMomentTensor_apply, ← (L (v ∘ σ)).integral_comp_comm hint,
    ← (L v).integral_comp_comm hint]
  congr 1 with t
  simp only [L, ContinuousMultilinearMap.apply_apply, smul_apply,
    (mem_symmetricTensorSpace_iff.mp (hA.sym (lightDir t x))) σ v]

/-- Preservation of `JOpSub n c hm · = 0` under `timeMomentTensor r`. -/
theorem JOpSub_timeMomentTensor {n m : ℕ} (c : ℝ) (hm : 2 ≤ m) (r : ℕ)
    {A : Spacetime n → (Spacetime n) [×m]→L[ℝ] ℂ} (hA : IsSmoothCompactSymTensor n m A)
    (hJA : ∀ tx : Spacetime n, JOpSub n c hm (A tx) = 0) (x : SpaceVec n) :
    JOpSub n c hm (timeMomentTensor r A x) = 0 := by
  let L := (JOpSubCLM n c hm).restrictScalars ℝ
  rw [← JOpSubCLM_apply]; change L (timeMomentTensor r A x) = 0
  rw [timeMomentTensor_apply, ← L.integral_comp_comm (integrable_timeMoment_integrand r hA x),
    show (fun t : ℝ ↦ L ((t : ℂ) ^ r • A (lightDir t x))) = fun _ ↦ 0 from funext fun t ↦ by
      simp [L, (JOpSubCLM n c hm).map_smul, JOpSubCLM_apply, hJA _], integral_zero]

/-- Spatial cone `C_n := { ξ ∈ ℝ^n | ξ ≠ 0 ∧ ∃ ω ∈ sphereBall ω₀ δ, ⟪ξ, ω⟫ = 0 }`. -/
def partialConeVecs {n : ℕ} (ω₀ : SpaceVec n) (δ : ℝ) : Set (SpaceVec n) :=
  { ξ | ξ ≠ 0 ∧ ∃ ω ∈ sphereBall ω₀ δ, ⟪ξ, ω⟫_ℝ = 0 }

/-- Function-level unfolding of `partialConeVecs`. -/
lemma partialConeVecs_def {n : ℕ} (ω₀ : SpaceVec n) (δ : ℝ) :
    partialConeVecs ω₀ δ = { ξ | ξ ≠ 0 ∧ ∃ ω ∈ sphereBall ω₀ δ, ⟪ξ, ω⟫_ℝ = 0 } := by rfl

@[simp]
theorem mem_partialConeVecs_iff {n : ℕ} (ω₀ : SpaceVec n) (δ : ℝ) (ξ : SpaceVec n) :
    ξ ∈ partialConeVecs ω₀ δ ↔ ξ ≠ 0 ∧ ∃ ω ∈ sphereBall ω₀ δ, ⟪ξ, ω⟫_ℝ = 0 := by rfl

/-- The spatial cone `partialConeVecs ω₀ δ` is open in `SpaceVec n`. -/
theorem isOpen_partialConeVecs {n : ℕ} (ω₀ : SpaceVec n) (δ : ℝ) :
    IsOpen (partialConeVecs ω₀ δ) := by
  rw [isOpen_iff_mem_nhds]
  intro ξ₀ hξ₀
  obtain ⟨hξ₀_ne, ω₁, hω₁_mem, hξ₀_orth⟩ := hξ₀
  obtain ⟨hω₁_norm, hω₁_dist⟩ := (mem_sphereBall_iff ω₀ δ ω₁).mp hω₁_mem
  let v : SpaceVec n → SpaceVec n := fun ξ ↦ ω₁ - (⟪ξ, ω₁⟫_ℝ / ‖ξ‖ ^ 2) • ξ
  let ωfun : SpaceVec n → SpaceVec n := fun ξ ↦ ‖v ξ‖⁻¹ • v ξ
  have hv₀ : v ξ₀ = ω₁ := by simp [v, hξ₀_orth]
  have hv₀_ne : v ξ₀ ≠ 0 := by
    rw [hv₀]; exact norm_ne_zero_iff.mp (by rw [hω₁_norm]; exact one_ne_zero)
  have hcont_den : ContinuousAt (fun ξ : SpaceVec n ↦ ‖ξ‖ ^ 2) ξ₀ :=
    continuousAt_id.norm.pow 2
  have hden₀ : ‖ξ₀‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hξ₀_ne)
  have hcont_v : ContinuousAt v ξ₀ :=
    continuousAt_const.sub (((continuousAt_id.inner continuousAt_const).div hcont_den hden₀).smul
      continuousAt_id)
  have hcont_ω : ContinuousAt ωfun ξ₀ :=
    (hcont_v.norm.inv₀ (norm_ne_zero_iff.mpr hv₀_ne)).smul hcont_v
  have hω_at_0 : ωfun ξ₀ = ω₁ := by simp [ωfun, hv₀, hω₁_norm]
  have h1 : ∀ᶠ ξ in 𝓝 ξ₀, ξ ≠ 0 := isOpen_ne.mem_nhds hξ₀_ne
  have h2 : ∀ᶠ ξ in 𝓝 ξ₀, v ξ ≠ 0 := hcont_v.eventually_ne hv₀_ne
  have h3 : ∀ᶠ ξ in 𝓝 ξ₀, ‖ωfun ξ - ω₀‖ < δ :=
    (hcont_ω.sub continuousAt_const).norm.eventually_lt continuousAt_const
      (by change ‖ωfun ξ₀ - ω₀‖ < δ; rwa [hω_at_0])
  filter_upwards [h1, h2, h3] with ξ hξ hvξ hdist
  have hnorm_v : ‖v ξ‖ ≠ 0 := norm_ne_zero_iff.mpr hvξ
  have hω_norm : ‖ωfun ξ‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnorm_v]
  have hv_orth : ⟪ξ, v ξ⟫_ℝ = 0 := by
    dsimp only [v]
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hξ)), sub_self]
  refine ⟨hξ, ωfun ξ, (mem_sphereBall_iff ω₀ δ _).mpr ⟨hω_norm, hdist⟩, ?_⟩
  rw [real_inner_comm, inner_smul_left, RCLike.conj_to_real, real_inner_comm, hv_orth, mul_zero]

/-- For `3 ≤ n`, `0 < δ`, `‖ω₀‖ = 1`, and any `ω : SpaceVec n`, `partialConeVecs ω₀ δ` has a
nonempty intersection with `orthogonalHyperplane ω`. -/
theorem nonempty_inter_orthogonalHyperplane_partialConeVecs {n : ℕ} (hn : 3 ≤ n) {δ : ℝ}
    (hδ : 0 < δ) {ω₀ : SpaceVec n} (hω₀ : ‖ω₀‖ = 1) (ω : SpaceVec n) :
    { ξ : ↥(orthogonalHyperplane ω) | ξ.1 ∈ partialConeVecs ω₀ δ }.Nonempty := by
  let S : Submodule ℝ (SpaceVec n) := Submodule.span ℝ ({ω, ω₀} : Set (SpaceVec n))
  have hle : Module.finrank ℝ ↥S ≤ 2 := by
    refine (finrank_span_le_card ({ω, ω₀} : Set (SpaceVec n))).trans ?_
    simpa [Set.toFinset_insert, Set.toFinset_singleton] using Finset.card_le_two
  have hsum := Submodule.finrank_add_finrank_orthogonal S
  rw [finrank_euclideanSpace_fin] at hsum
  have hpos : 0 < Module.finrank ℝ ↥Sᗮ := by omega
  have hnt : Nontrivial ↥Sᗮ := Module.finrank_pos_iff.mp hpos
  obtain ⟨y, hy⟩ := exists_ne (0 : ↥Sᗮ)
  have hy_ne : y.1 ≠ 0 := fun h ↦ hy (Subtype.ext h)
  have hy_ω : ⟪y.1, ω⟫_ℝ = 0 :=
    real_inner_comm ω y.1 ▸ y.2 ω (Submodule.subset_span (by simp))
  have hy_ω₀ : ⟪y.1, ω₀⟫_ℝ = 0 :=
    real_inner_comm ω₀ y.1 ▸ y.2 ω₀ (Submodule.subset_span (by simp))
  refine ⟨⟨y.1, (mem_orthogonalHyperplane_iff ω y.1).mpr hy_ω⟩, hy_ne, ω₀,
    (mem_sphereBall_iff ω₀ δ _).mpr ⟨hω₀, by simpa using hδ⟩, hy_ω₀⟩

end TimeMomentsAndPartialCone

section GreatCircleContinuation

private lemma lightDir_add_smul_p {n : ℕ} (t s c : ℝ) (x ω : SpaceVec n) :
    lightDir t x + s • lightDir c ω = lightDir (t + s * c) (x + s • ω) := by
  ext i; refine Fin.cases ?_ ?_ i <;> simp [smul_eq_mul]

/-- Time-moment orthogonality vanishing on `sphereBall ω₀ δ` from partial-sphere MLRT data. -/
theorem timeMoment_orth_vanish_partial {n m : ℕ} {c : ℝ} {ω₀ : SpaceVec n} {δ : ℝ}
    {A : Spacetime n → (Spacetime n) [×m]→L[ℝ] ℂ} (hA : IsSmoothCompactSymTensor n m A)
    (hmk : ∀ k ≤ m, ∀ (tx : Spacetime n), ∀ ω ∈ sphereBall ω₀ δ, mlrt c m k A tx ω = 0)
    (r : ℕ) (ih : ∀ q < r, ∀ y : SpaceVec n, timeMomentTensor q A y = 0)
    {k : ℕ} (hk : k ≤ m) (x : SpaceVec n) {ω : SpaceVec n} (hω : ω ∈ sphereBall ω₀ δ) :
    ∫ s : ℝ, (s : ℂ) ^ k * timeMomentTensor r A (x + s • ω) (fun _ ↦ lightDir c ω) = 0 := by
  obtain ⟨R, _, hvanT, hvanX⟩ := exists_time_and_space_cutoff hA
  have hω_norm : ‖ω‖ = 1 := ((mem_sphereBall_iff ω₀ δ ω).mp hω).1
  let B := timeMomentTensor r A
  let Φ : ℝ → ℝ → ℂ := fun t s ↦ (t : ℂ) ^ r *
    ((s : ℂ) ^ k * A (lightDir (t + s * c) (x + s • ω)) (fun _ ↦ lightDir c ω))
  have hΦ_cont : Continuous (Function.uncurry Φ) := by
    have harg : Continuous (fun p : ℝ × ℝ ↦ lightDir (p.1 + p.2 * c) (x + p.2 • ω)) := by
      simp_rw [lightDir_time_space_eq_p]
      exact ((continuous_fst.add (continuous_snd.mul continuous_const)).smul continuous_const).add
        ((lightDirLinearCLM n).continuous.comp
          (continuous_const.add (continuous_snd.smul continuous_const)))
    have hA_cont := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ Spacetime n) ℂ
      (fun _ ↦ lightDir c ω)).continuous.comp (hA.contDiff.continuous.comp harg)
    exact ((Complex.continuous_ofReal.comp continuous_fst).pow r).mul
      (((Complex.continuous_ofReal.comp continuous_snd).pow k).mul hA_cont)
  let S := R + ‖x‖ + 1; let T := R + |c| * S + 1
  have hΦ_int : Integrable (Function.uncurry Φ) (volume.prod volume) := by
    refine hΦ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
      ((isCompact_Icc (a := -T) (b := T)).prod (isCompact_Icc (a := -S) (b := S))) ?_)
    rintro ⟨t, s⟩ hts; rw [Function.mem_support] at hts; by_contra hnot
    rw [mem_prod, not_and_or] at hnot
    have hA0 : A (lightDir (t + s * c) (x + s • ω)) = 0 := by
      by_cases hs_gt : S < |s|
      · have h1 : |s| = ‖s • ω‖ := by rw [norm_smul, Real.norm_eq_abs, hω_norm, mul_one]
        have h2 : ‖s • ω‖ ≤ ‖x + s • ω‖ + ‖x‖ := by simpa using norm_sub_le (x + s • ω) x
        exact hvanX (x + s • ω) (t + s * c) (by linarith)
      · rw [not_lt] at hs_gt
        have ht_gt := abs_gt_notMem_Icc_p (hnot.elim id fun h ↦ absurd (abs_gt_notMem_Icc_p h)
          (not_lt.mpr hs_gt))
        have hsc : |s * c| ≤ |c| * S := by
          rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_left hs_gt (abs_nonneg c)
        have htri : |t| ≤ |t + s * c| + |s * c| := by
          simpa [add_sub_cancel_right] using abs_sub (t + s * c) (s * c)
        exact hvanT (x + s • ω) (t + s * c) (by linarith)
    simp [Φ, hA0] at hts
  have hfub : (∫ t : ℝ, (t : ℂ) ^ r * mlrt c m k A (lightDir t x) ω) =
      ∫ s : ℝ, (s : ℂ) ^ k * ∫ t : ℝ,
        (t : ℂ) ^ r * A (lightDir (t + s * c) (x + s • ω)) (fun _ ↦ lightDir c ω) := by
    rw [show (fun t : ℝ ↦ (t : ℂ) ^ r * mlrt c m k A (lightDir t x) ω) = fun t ↦ ∫ s : ℝ, Φ t s
        from funext fun t ↦ by
          rw [mlrt_apply, ← integral_const_mul]; congr 1 with s
          dsimp only [Φ]; rw [lightDir_add_smul_p],
      integral_integral_swap hΦ_int]
    congr 1 with s; dsimp only [Φ]; rw [← integral_const_mul]; congr 1 with t; ring
  have hinner : ∀ s : ℝ, (∫ t : ℝ,
      (t : ℂ) ^ r * A (lightDir (t + s * c) (x + s • ω)) (fun _ ↦ lightDir c ω)) =
      B (x + s • ω) (fun _ ↦ lightDir c ω) := fun s ↦ by
    let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ Spacetime n) ℂ
      (fun _ ↦ lightDir c ω)
    have hshift := integral_add_right_eq_self (μ := volume) (fun t : ℝ ↦ ((t - s * c : ℝ) : ℂ) ^ r
      * A (lightDir t (x + s • ω)) (fun _ ↦ lightDir c ω)) (s * c)
    simp only [add_sub_cancel_right] at hshift; rw [hshift]
    have hbin : (fun u : ℝ ↦ ((u - s * c : ℝ) : ℂ) ^ r *
        A (lightDir u (x + s • ω)) (fun _ ↦ lightDir c ω)) =
        fun u : ℝ ↦ ∑ j ∈ Finset.range (r + 1),
          (((-(s * c : ℂ)) ^ (r - j) * (Nat.choose r j : ℂ)) *
            ((u : ℂ) ^ j * A (lightDir u (x + s • ω)) (fun _ ↦ lightDir c ω))) := by
      ext u; rw [Complex.ofReal_sub, Complex.ofReal_mul, sub_eq_add_neg, add_pow, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
    rw [hbin, integral_finsetSum _ fun j _ ↦ by
      simpa [L, smul_apply] using (L.integrable_comp (integrable_timeMoment_integrand j hA
        (x + s • ω))).const_mul _]
    have hterm : ∀ j ∈ Finset.range (r + 1),
        (∫ u : ℝ, ((-(s * c : ℂ)) ^ (r - j) * (Nat.choose r j : ℂ)) *
          ((u : ℂ) ^ j * A (lightDir u (x + s • ω)) (fun _ ↦ lightDir c ω))) =
        if j = r then B (x + s • ω) (fun _ ↦ lightDir c ω) else 0 := fun j hj ↦ by
      rw [integral_const_mul]
      have htm : (∫ u : ℝ, (u : ℂ) ^ j *
          A (lightDir u (x + s • ω)) (fun _ ↦ lightDir c ω)) =
          timeMomentTensor j A (x + s • ω) (fun _ ↦ lightDir c ω) := by
        change _ = L (timeMomentTensor j A (x + s • ω))
        rw [timeMomentTensor_apply, ← L.integral_comp_comm (integrable_timeMoment_integrand j hA _)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by simp [L, smul_apply])
      rw [htm, Finset.mem_range] at *
      split_ifs with hjr
      · subst hjr; simp [B]
      · rw [ih j (by omega) (x + s • ω), zero_apply, mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self r)) h]
  simp_rw [hinner] at hfub
  exact hfub.symm.trans (by simp_rw [hmk k hk _ ω hω, mul_zero, integral_zero])

/-- Given `3 ≤ n`, `ξ ≠ 0`, and unit vectors `ω₁, ω₂ ⊥ ξ`, there exists a unit vector `u₂`
orthogonal to `ω₁` and `ξ` and an angle `θ₂ : ℝ` with `ω₂ = cos θ₂ • ω₁ + sin θ₂ • u₂`. -/
theorem exists_unit_orth_plane_and_angle {n : ℕ} (hn : 3 ≤ n) {ξ ω₁ ω₂ : SpaceVec n}
    (_hξ : ξ ≠ 0) (hω₁ : ‖ω₁‖ = 1) (hξω₁ : ⟪ξ, ω₁⟫_ℝ = 0)
    (hω₂ : ‖ω₂‖ = 1) (hξω₂ : ⟪ξ, ω₂⟫_ℝ = 0) :
    ∃ (u₂ : SpaceVec n) (θ₂ : ℝ), ‖u₂‖ = 1 ∧ ⟪u₂, ω₁⟫_ℝ = 0 ∧ ⟪u₂, ξ⟫_ℝ = 0 ∧
      ω₂ = Real.cos θ₂ • ω₁ + Real.sin θ₂ • u₂ := by
  let a : ℝ := ⟪ω₂, ω₁⟫_ℝ
  let v : SpaceVec n := ω₂ - a • ω₁
  by_cases hv : v = 0
  · let S : Submodule ℝ (SpaceVec n) := Submodule.span ℝ ({ξ, ω₁} : Set (SpaceVec n))
    have hle : Module.finrank ℝ ↥S ≤ 2 := by
      refine (finrank_span_le_card (R := ℝ) ({ξ, ω₁} : Set (SpaceVec n))).trans ?_
      simpa [Set.toFinset_insert, Set.toFinset_singleton] using Finset.card_le_two
    have hsum := Submodule.finrank_add_finrank_orthogonal S
    rw [finrank_euclideanSpace_fin] at hsum
    have hnt : Nontrivial ↥Sᗮ := (Module.finrank_pos_iff (R := ℝ)).mp (by omega)
    obtain ⟨y, hy⟩ := exists_ne (0 : ↥Sᗮ)
    have hy_ne : y.1 ≠ 0 := fun h ↦ hy (Subtype.ext h)
    let u₂ : SpaceVec n := ‖y.1‖⁻¹ • y.1
    have hu₂_norm : ‖u₂‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy_ne)]
    have hu₂_ω₁ : ⟪u₂, ω₁⟫_ℝ = 0 := by
      have hy_ω₁ : ⟪y.1, ω₁⟫_ℝ = 0 := by
        rw [real_inner_comm]; exact y.2 ω₁ (Submodule.subset_span (by simp))
      rw [inner_smul_left, RCLike.conj_to_real, hy_ω₁, mul_zero]
    have hu₂_ξ : ⟪u₂, ξ⟫_ℝ = 0 := by
      have hy_ξ : ⟪y.1, ξ⟫_ℝ = 0 := by
        rw [real_inner_comm]; exact y.2 ξ (Submodule.subset_span (by simp))
      rw [inner_smul_left, RCLike.conj_to_real, hy_ξ, mul_zero]
    have hω₂_eq : ω₂ = a • ω₁ := sub_eq_zero.mp hv
    have ha_sq : a ^ 2 = 1 := by
      have h1 := congrArg (fun z : SpaceVec n ↦ ‖z‖ ^ 2) hω₂_eq
      rw [hω₂, one_pow, norm_smul, Real.norm_eq_abs, hω₁, mul_one, sq_abs] at h1
      exact h1.symm
    rcases sq_eq_one_iff.mp ha_sq with ha1 | ha1
    · refine ⟨u₂, 0, hu₂_norm, hu₂_ω₁, hu₂_ξ, ?_⟩; simp [hω₂_eq, ha1]
    · refine ⟨u₂, Real.pi, hu₂_norm, hu₂_ω₁, hu₂_ξ, ?_⟩; simp [hω₂_eq, ha1]
  · let u₂ : SpaceVec n := ‖v‖⁻¹ • v
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hu₂_norm : ‖u₂‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv_pos.ne']
    have hv_ω₁ : ⟪v, ω₁⟫_ℝ = 0 := by
      dsimp only [v, a]
      rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hω₁,
        one_pow, mul_one, sub_self]
    have hu₂_ω₁ : ⟪u₂, ω₁⟫_ℝ = 0 := by
      rw [inner_smul_left, RCLike.conj_to_real, hv_ω₁, mul_zero]
    have hv_ξ : ⟪v, ξ⟫_ℝ = 0 := by
      dsimp only [v]
      rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_comm ξ ω₂,
        real_inner_comm ξ ω₁, hξω₂, hξω₁, mul_zero, sub_zero]
    have hu₂_ξ : ⟪u₂, ξ⟫_ℝ = 0 := by
      rw [inner_smul_left, RCLike.conj_to_real, hv_ξ, mul_zero]
    have hv_sq : ‖v‖ ^ 2 = 1 - a ^ 2 := by
      dsimp only [v, a]
      rw [norm_sub_sq_real, inner_smul_right, hω₂, one_pow, norm_smul, Real.norm_eq_abs, hω₁,
        mul_one, sq_abs]; ring
    have ha_le : -1 ≤ a ∧ a ≤ 1 := by
      have ha1 : |a| ≤ ‖ω₂‖ * ‖ω₁‖ := abs_real_inner_le_norm ω₂ ω₁
      rw [hω₂, hω₁, mul_one] at ha1; exact abs_le.mp ha1
    refine ⟨u₂, Real.arccos a, hu₂_norm, hu₂_ω₁, hu₂_ξ, ?_⟩
    rw [Real.cos_arccos ha_le.1 ha_le.2, Real.sin_arccos, ← hv_sq, Real.sqrt_sq hv_pos.le]
    dsimp only [u₂]; rw [smul_smul, mul_inv_cancel₀ hv_pos.ne', one_smul]; dsimp only [v]; abel

private lemma analyticOnNhd_cos_sin_poly {ι : Type*} (S : Finset ι) (coeff : ι → ℂ)
    (p q : ι → ℕ) :
    AnalyticOnNhd ℝ (fun θ : ℝ ↦ ∑ i ∈ S, coeff i * ((Real.cos θ : ℂ) ^ p i *
      (Real.sin θ : ℂ) ^ q i)) Set.univ := by
  have hcos : AnalyticOnNhd ℝ (fun θ : ℝ ↦ (Real.cos θ : ℂ)) Set.univ :=
    (Complex.ofRealCLM.analyticOnNhd Set.univ).comp Real.analyticOnNhd_cos (Set.mapsTo_univ _ _)
  have hsin : AnalyticOnNhd ℝ (fun θ : ℝ ↦ (Real.sin θ : ℂ)) Set.univ :=
    (Complex.ofRealCLM.analyticOnNhd Set.univ).comp Real.analyticOnNhd_sin (Set.mapsTo_univ _ _)
  exact Finset.analyticOnNhd_fun_sum S fun i _ ↦
    analyticOnNhd_const.mul ((hcos.pow (p i)).mul (hsin.pow (q i)))

private lemma cmm_linear_comb_trig {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {l : ℕ}
    (T : E [×l]→L[ℝ] ℂ) (a b : ℝ) (ω₁ u₂ : E) :
    T (fun _ ↦ a • ω₁ + b • u₂) = ∑ s : Finset (Fin l),
      ((a : ℂ) ^ s.card * (b : ℂ) ^ (l - s.card)) *
        T (s.piecewise (fun _ ↦ ω₁) (fun _ ↦ u₂)) := by
  have hsplit : (fun _ : Fin l ↦ a • ω₁ + b • u₂) =
      (fun _ ↦ a • ω₁) + (fun _ ↦ b • u₂) := rfl
  rw [hsplit, T.map_add_univ]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hvec : s.piecewise (fun _ ↦ a • ω₁) (fun _ ↦ b • u₂) =
      fun j ↦ (if j ∈ s then a else b) • s.piecewise (fun _ ↦ ω₁) (fun _ ↦ u₂) j := by
    ext j; by_cases hj : j ∈ s <;> simp [Finset.piecewise, hj]
  rw [hvec, T.map_smul_univ, Complex.real_smul]
  have hprod : (∏ j : Fin l, if j ∈ s then a else b) = a ^ s.card * b ^ (l - s.card) := by
    simp only [Finset.prod_ite, Finset.prod_const, Finset.filter_mem_eq_inter, Finset.univ_inter]
    congr 2
    rw [Finset.filter_not, Finset.card_sdiff]
    simp [Finset.card_univ, Fintype.card_fin]
  rw [hprod, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_pow]

/-- Spatial slice Fourier integral `∫ x, exp(-i ⟨x, ξ⟩) (⟨x, ω⟩^k ∑_l C(m, l) c^{m-l} g_l(x, ω))`
for `B : SpaceVec n → (Spacetime n) [×m]→L[ℝ] ℂ`. -/
def spatialMomentFourier {n m : ℕ} (c : ℝ) (k : ℕ)
    (B : SpaceVec n → (Spacetime n) [×m]→L[ℝ] ℂ) (ξ ω : SpaceVec n) : ℂ :=
  ∫ x : SpaceVec n, Complex.exp (-Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) *
    ((⟪x, ω⟫_ℝ : ℂ) ^ k * ∑ l : Fin (m + 1),
      ((Nat.choose m l.1 : ℝ) * c ^ (m - l.1) : ℂ) *
        spacetimeToSpatialSlice l.1 (Nat.le_of_lt_succ l.isLt) (B x) (fun _ ↦ ω))

/-- Integrability of a single trig-monomial spatial slice piece for `spatialMomentFourier`. -/
theorem integrable_spatialSlice_piece {n m : ℕ} (k j : ℕ) (l : ℕ) (hl : l ≤ m)
    {B : SpaceVec n → (Spacetime n) [×m]→L[ℝ] ℂ}
    (hB_cd : ContDiff ℝ (⊤ : ℕ∞) B) (hB_cpt : HasCompactSupport B)
    (ξ ω₁ u₂ : SpaceVec n) (v : Fin l → SpaceVec n) :
    Integrable (fun x : SpaceVec n ↦
      Complex.exp (-Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) *
        ((⟪x, ω₁⟫_ℝ : ℂ) ^ j * (⟪x, u₂⟫_ℝ : ℂ) ^ (k - j)) *
          spacetimeToSpatialSlice l hl (B x) v) volume := by
  let L₁ : ((Spacetime n) [×m]→L[ℝ] ℂ) →L[ℝ] ℂ :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin l ↦ SpaceVec n) ℂ v).comp
      ((spacetimeToSpatialSliceCLM n m l hl).restrictScalars ℝ)
  have hfun : (fun x : SpaceVec n ↦ spacetimeToSpatialSlice l hl (B x) v) = L₁ ∘ B := by
    ext x; simp [L₁, spacetimeToSpatialSliceCLM_apply]
  have hcont1 : Continuous (fun x : SpaceVec n ↦
      Complex.exp (-Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) *
        ((⟪x, ω₁⟫_ℝ : ℂ) ^ j * (⟪x, u₂⟫_ℝ : ℂ) ^ (k - j))) := by fun_prop
  have hcont2 : Continuous (fun x : SpaceVec n ↦ spacetimeToSpatialSlice l hl (B x) v) := by
    rw [hfun]; exact L₁.continuous.comp hB_cd.continuous
  have hcpt2 : HasCompactSupport (fun x : SpaceVec n ↦ spacetimeToSpatialSlice l hl (B x) v) := by
    rw [hfun]; exact hB_cpt.comp_left L₁.map_zero
  exact (hcont1.mul hcont2).integrable_of_hasCompactSupport hcpt2.mul_left

/-- Hyperplane representation of `spatialMomentFourier` along `orthogonalHyperplane ω`. -/
theorem spatialMomentFourier_eq_orthogonalHyperplane {n m : ℕ} (c : ℝ) (k : ℕ)
    {B : SpaceVec n → (Spacetime n) [×m]→L[ℝ] ℂ}
    (hB_cd : ContDiff ℝ (⊤ : ℕ∞) B) (hB_cpt : HasCompactSupport B)
    (hB_sym : ∀ x, B x ∈ SymmetricTensorSpace (Spacetime n) m)
    (ξ : SpaceVec n) {ω : SpaceVec n} (hω : ‖ω‖ = 1) (hξω : ⟪ξ, ω⟫_ℝ = 0) :
    spatialMomentFourier c k B ξ ω =
      ∫ y : ↥(orthogonalHyperplane ω), Complex.exp (-Complex.I * (⟪y.1, ξ⟫_ℝ : ℂ)) *
        ∑ l : Fin (m + 1), ((Nat.choose m l.1 : ℝ) * c ^ (m - l.1) : ℂ) *
          spatialMRT l.1 k (fun z ↦ spacetimeToSpatialSlice l.1 (Nat.le_of_lt_succ l.isLt) (B z))
            y.1 ω := by
  let g : (l : Fin (m + 1)) → SpaceVec n → (SpaceVec n) [×l.1]→L[ℝ] ℂ :=
    fun l z ↦ spacetimeToSpatialSlice l.1 (Nat.le_of_lt_succ l.isLt) (B z)
  have hg_sp : ∀ l : Fin (m + 1), IsSmoothCompactSpatialTensor n l.1 (g l) := fun l ↦ by
    have hfun : g l = fun z ↦ spacetimeToSpatialSliceCLM n m l.1 (Nat.le_of_lt_succ l.isLt) (B z) :=
      by ext z v; simp [g]
    exact ⟨hfun ▸ ((spacetimeToSpatialSliceCLM n m l.1 _).restrictScalars ℝ).contDiff.comp hB_cd,
      hfun ▸ hB_cpt.comp_left (spacetimeToSpatialSliceCLM n m l.1 _).map_zero,
      fun z ↦ spacetimeToSpatialSlice_mem_symmetricTensorSpace _ (hB_sym z)⟩
  let Φ : SpaceVec n → ℂ := fun x ↦ Complex.exp (-Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) *
    ((⟪x, ω⟫_ℝ : ℂ) ^ k * ∑ l : Fin (m + 1),
      ((Nat.choose m l.1 : ℝ) * c ^ (m - l.1) : ℂ) * g l x (fun _ ↦ ω))
  have hΦ_cont : Continuous Φ := by
    refine Continuous.mul (by fun_prop) (Continuous.mul (by fun_prop) (continuous_finsetSum _
      fun l _ ↦ continuous_const.mul ((ContinuousMultilinearMap.apply ℝ
        (fun _ : Fin l.1 ↦ SpaceVec n) ℂ (fun _ ↦ ω)).continuous.comp
          (hg_sp l).contDiff.continuous)))
  have hΦ_cpt : HasCompactSupport Φ := by
    obtain ⟨R, hR⟩ := hB_cpt.isCompact.isBounded.subset_closedBall (0 : SpaceVec n)
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : SpaceVec n) R)
      fun x hx ↦ ?_
    rw [Function.mem_support] at hx; rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hlt; rw [not_le] at hlt
    have hBx0 : B x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ by
      have hb := hR hm; rw [Metric.mem_closedBall, dist_zero_right] at hb; linarith
    simp [Φ, g, hBx0] at hx
  have hΦ_int : Integrable Φ volume := hΦ_cont.integrable_of_hasCompactSupport hΦ_cpt
  have hΦ_prod : Integrable (fun sy : ℝ × ↥(orthogonalHyperplane ω) ↦ Φ (sy.1 • ω + sy.2.1))
      (volume.prod volume) :=
    ((measurePreserving_orthogonalSliceMeasurableEquiv ω hω).integrable_comp_emb
      (orthogonalSliceMeasurableEquiv ω hω).measurableEmbedding).mpr hΦ_int
  have hω_ne : ω ≠ 0 := norm_ne_zero_iff.mp (by rw [hω]; exact one_ne_zero)
  have hinner_ωξ : ⟪ω, ξ⟫_ℝ = 0 := by rwa [real_inner_comm]
  rw [spatialMomentFourier]; change (∫ x : SpaceVec n, Φ x) = _
  rw [integral_comp_orthogonalSlice ω hω hΦ_int, integral_integral_swap hΦ_prod]
  congr 1 with y
  have hpt : (fun s : ℝ ↦ Φ (s • ω + y.1)) = fun s : ℝ ↦
      ∑ l : Fin (m + 1), (Complex.exp (-Complex.I * (⟪y.1, ξ⟫_ℝ : ℂ)) *
        ((Nat.choose m l.1 : ℝ) * c ^ (m - l.1) : ℂ)) *
        ((s : ℂ) ^ k * g l (y.1 + s • ω) (fun _ ↦ ω)) := by
    ext s; dsimp only [Φ]
    rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, hinner_ωξ, mul_zero, zero_add,
      inner_smul_add_orthogonalHyperplane ω hω, add_comm (s • ω) y.1, Finset.mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_; ring
  rw [hpt, integral_finsetSum _ fun l _ ↦
    (integrable_spatialMRT_integrand k (hg_sp l) y.1 hω_ne).const_mul _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [integral_const_mul, ← spatialMRT_apply]
  dsimp only [g]; ring

private lemma analyticOnNhd_spatialMomentFourier_circle {n m : ℕ} (c : ℝ) (k : ℕ)
    {B : SpaceVec n → (Spacetime n) [×m]→L[ℝ] ℂ}
    (hB_cd : ContDiff ℝ (⊤ : ℕ∞) B) (hB_cpt : HasCompactSupport B)
    (ξ ω₁ u₂ : SpaceVec n) :
    AnalyticOnNhd ℝ
      (fun θ : ℝ ↦ spatialMomentFourier c k B ξ (Real.cos θ • ω₁ + Real.sin θ • u₂)) Set.univ := by
  let ι := Σ l : Fin (m + 1), Fin (k + 1) × Finset (Fin l.1)
  let termCoeff : ι → ℂ := fun p ↦
    ((Nat.choose m p.1.1 : ℝ) * c ^ (m - p.1.1) : ℂ) * (Nat.choose k p.2.1.1 : ℂ) *
      ∫ x : SpaceVec n, Complex.exp (-Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) *
        ((⟪x, ω₁⟫_ℝ : ℂ) ^ p.2.1.1 * (⟪x, u₂⟫_ℝ : ℂ) ^ (k - p.2.1.1)) *
        spacetimeToSpatialSlice p.1.1 (Nat.le_of_lt_succ p.1.isLt) (B x)
          (p.2.2.piecewise (fun _ ↦ ω₁) (fun _ ↦ u₂))
  let pPow : ι → ℕ := fun p ↦ p.2.1.1 + p.2.2.card
  let qPow : ι → ℕ := fun p ↦ (k - p.2.1.1) + (p.1.1 - p.2.2.card)
  have hfun : (fun θ : ℝ ↦ spatialMomentFourier c k B ξ (Real.cos θ • ω₁ + Real.sin θ • u₂)) =
      fun θ : ℝ ↦ ∑ p : ι,
        termCoeff p * ((Real.cos θ : ℂ) ^ pPow p * (Real.sin θ : ℂ) ^ qPow p) := by
    ext θ; rw [spatialMomentFourier]
    let γ := Real.cos θ • ω₁ + Real.sin θ • u₂
    have hpt : (fun x : SpaceVec n ↦ Complex.exp (-Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) *
        ((⟪x, γ⟫_ℝ : ℂ) ^ k * ∑ l : Fin (m + 1),
          ((Nat.choose m l.1 : ℝ) * c ^ (m - l.1) : ℂ) *
            spacetimeToSpatialSlice l.1 (Nat.le_of_lt_succ l.isLt) (B x) (fun _ ↦ γ))) =
        fun x : SpaceVec n ↦ ∑ p : ι,
          (((Real.cos θ : ℂ) ^ pPow p * (Real.sin θ : ℂ) ^ qPow p) *
            (((Nat.choose m p.1.1 : ℝ) * c ^ (m - p.1.1) : ℂ) * (Nat.choose k p.2.1.1 : ℂ))) *
          (Complex.exp (-Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) *
            ((⟪x, ω₁⟫_ℝ : ℂ) ^ p.2.1.1 * (⟪x, u₂⟫_ℝ : ℂ) ^ (k - p.2.1.1)) *
            spacetimeToSpatialSlice p.1.1 (Nat.le_of_lt_succ p.1.isLt) (B x)
              (p.2.2.piecewise (fun _ ↦ ω₁) (fun _ ↦ u₂))) := by
      ext x
      have hpow : (⟪x, γ⟫_ℝ : ℂ) ^ k = ∑ j : Fin (k + 1),
          (Nat.choose k j.1 : ℂ) * ((Real.cos θ : ℂ) ^ j.1 * (Real.sin θ : ℂ) ^ (k - j.1)) *
            ((⟪x, ω₁⟫_ℝ : ℂ) ^ j.1 * (⟪x, u₂⟫_ℝ : ℂ) ^ (k - j.1)) := by
        have hlin : (⟪x, γ⟫_ℝ : ℂ) =
            (Real.cos θ : ℂ) * (⟪x, ω₁⟫_ℝ : ℂ) + (Real.sin θ : ℂ) * (⟪x, u₂⟫_ℝ : ℂ) := by
          dsimp only [γ]; rw [inner_add_right, inner_smul_right, inner_smul_right]; push_cast; rfl
        rw [hlin, add_pow, Fin.sum_univ_eq_sum_range (fun j ↦ (Nat.choose k j : ℂ) *
          ((Real.cos θ : ℂ) ^ j * (Real.sin θ : ℂ) ^ (k - j)) *
          ((⟪x, ω₁⟫_ℝ : ℂ) ^ j * (⟪x, u₂⟫_ℝ : ℂ) ^ (k - j)))]
        refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [mul_pow, mul_pow]; ring
      rw [hpow]
      conv_rhs => rw [Fintype.sum_sigma]; simp only [Fintype.sum_prod_type]
      dsimp only [γ]
      simp_rw [cmm_linear_comb_trig]
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      dsimp only [pPow, qPow]; rw [pow_add, pow_add]; ring
    rw [hpt, integral_finsetSum _ fun p _ ↦
      (integrable_spatialSlice_piece k p.2.1.1 p.1.1 (Nat.le_of_lt_succ p.1.isLt) hB_cd hB_cpt
        ξ ω₁ u₂ _).const_mul _]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [integral_const_mul]; dsimp only [termCoeff]; ring
  rw [hfun]
  exact analyticOnNhd_cos_sin_poly Finset.univ termCoeff pPow qPow

/-- Great-circle trigonometric-polynomial continuation: if the partial-sphere spatial MRT
combination vanishes on `sphereBall ω₀ δ`, then `spatialMomentFourier c k B ξ ω₂ = 0` for
all `ξ ∈ partialConeVecs ω₀ δ` and all unit vectors `ω₂ ⊥ ξ`. -/
theorem spatialMomentFourier_eq_zero_of_sphere_orth {n m : ℕ} (hn : 3 ≤ n) (c : ℝ)
    (k : ℕ) {ω₀ : SpaceVec n} {δ : ℝ} {B : SpaceVec n → (Spacetime n) [×m]→L[ℝ] ℂ}
    (hB_cd : ContDiff ℝ (⊤ : ℕ∞) B) (hB_cpt : HasCompactSupport B)
    (hB_sym : ∀ x, B x ∈ SymmetricTensorSpace (Spacetime n) m)
    (hpart : ∀ (x : SpaceVec n), ∀ ω ∈ sphereBall ω₀ δ,
      (∑ l : Fin (m + 1), ((Nat.choose m l.1 : ℝ) * c ^ (m - l.1) : ℂ) *
        spatialMRT l.1 k (fun z ↦ spacetimeToSpatialSlice l.1 (Nat.le_of_lt_succ l.isLt) (B z))
          x ω) = 0)
    {ξ : SpaceVec n} (hξ : ξ ∈ partialConeVecs ω₀ δ)
    {ω₂ : SpaceVec n} (hω₂ : ‖ω₂‖ = 1) (hξω₂ : ⟪ξ, ω₂⟫_ℝ = 0) :
    spatialMomentFourier c k B ξ ω₂ = 0 := by
  obtain ⟨hξ_ne, ω₁, hω₁_mem, hξω₁⟩ := (mem_partialConeVecs_iff ω₀ δ ξ).mp hξ
  obtain ⟨hω₁_norm, hω₁_dist⟩ := (mem_sphereBall_iff ω₀ δ ω₁).mp hω₁_mem
  obtain ⟨u₂, θ₂, hu₂_norm, hu₂_ω₁, hu₂_ξ, hω₂_eq⟩ :=
    exists_unit_orth_plane_and_angle hn hξ_ne hω₁_norm hξω₁ hω₂ hξω₂
  let γ : ℝ → SpaceVec n := fun θ ↦ Real.cos θ • ω₁ + Real.sin θ • u₂
  have hγ_norm : ∀ θ : ℝ, ‖γ θ‖ = 1 := fun θ ↦ by
    have hsq : ‖γ θ‖ ^ 2 = 1 := by
      dsimp only [γ]
      rw [norm_add_sq_real, inner_smul_left, inner_smul_right, real_inner_comm u₂ ω₁, hu₂_ω₁,
        mul_zero, mul_zero, mul_zero, add_zero, norm_smul, norm_smul, hω₁_norm, hu₂_norm, mul_one,
        mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, Real.cos_sq_add_sin_sq]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [hsq, one_pow])
  have hγ_orth : ∀ θ : ℝ, ⟪ξ, γ θ⟫_ℝ = 0 := fun θ ↦ by
    dsimp only [γ]; rw [inner_add_right, inner_smul_right, inner_smul_right, hξω₁,
      real_inner_comm u₂ ξ, hu₂_ξ, mul_zero, mul_zero, add_zero]
  have hγ_cont : Continuous γ :=
    (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)
  have hnhds : ∀ᶠ θ in 𝓝 (0 : ℝ), γ θ ∈ sphereBall ω₀ δ := by
    have hlt : ‖γ 0 - ω₀‖ < δ := by simpa [γ] using hω₁_dist
    filter_upwards [((hγ_cont.continuousAt.sub continuousAt_const).norm.eventually_lt
      continuousAt_const hlt)] with θ hθ
    exact (mem_sphereBall_iff ω₀ δ _).mpr ⟨hγ_norm θ, hθ⟩
  have hev : (fun θ : ℝ ↦ spatialMomentFourier c k B ξ (γ θ)) =ᶠ[𝓝 (0 : ℝ)] 0 := by
    filter_upwards [hnhds] with θ hθ
    rw [spatialMomentFourier_eq_orthogonalHyperplane c k hB_cd hB_cpt hB_sym ξ (hγ_norm θ)
      (hγ_orth θ)]
    simp_rw [hpart _ _ hθ, mul_zero, integral_zero]; rfl
  have han : AnalyticOnNhd ℝ (fun θ : ℝ ↦ spatialMomentFourier c k B ξ (γ θ)) Set.univ :=
    analyticOnNhd_spatialMomentFourier_circle c k hB_cd hB_cpt ξ ω₁ u₂
  have hzero : spatialMomentFourier c k B ξ (γ θ₂) = 0 :=
    han.eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_const (v := (0 : ℂ)))
      isPreconnected_univ (Set.mem_univ (0 : ℝ)) hev (Set.mem_univ θ₂)
  simpa [γ, hω₂_eq] using hzero

end GreatCircleContinuation

end Papers.arxiv_2510_18450
