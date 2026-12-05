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

public import Papers.arxiv_2510_18450.FourierSlice
public import Papers.arxiv_2510_18450.TensorAlgebraBase
public import Papers.arxiv_2510_18450.TransformSupport

import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Spatial Momentum Ray Transform Calculus and Spherical Injectivity

This module establishes the foundational analytic properties of the spatial Momentum Ray Transform
`spatialMRT` on smooth compactly supported symmetric spatial tensor fields on `ℝ^n`:

- Preservation of `IsSmoothCompactSpatialTensor` under `contractLast` and `tensorSlice`.
- Uniform compact support on spatial rays, smoothness, differentiation under the integral sign in
  spatial position and nonzero direction variables, directional lower-moment determination
  (`spatialMRT_eq_zero_of_top_moment_eq_zero`), homogeneity (`spatialMRT_homog_smul`), and
  rank reduction (`spatialMRT_rank_reducer`).
- Spatial Fourier slice identity (`spatialMRT_zero_fourier_slice`) and spherical injectivity
  (`spatialMRT_inj_sphere`) for `2 ≤ n`. All results use only standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_18450

open MeasureTheory Set
open scoped InnerProductSpace Topology

section SpatialSliceAndSupport

/-- Contracting the last slot of a smooth compactly supported symmetric spatial `(m + 1)`-tensor
field with a fixed spatial vector preserves smoothness, compact support, and symmetry. -/
theorem IsSmoothCompactSpatialTensor.contractLast {n m : ℕ}
    {g : SpaceVec n → (SpaceVec n) [×(m + 1)]→L[ℝ] ℂ}
    (hg : IsSmoothCompactSpatialTensor n (m + 1) g) (w : SpaceVec n) :
    IsSmoothCompactSpatialTensor n m
      (fun y ↦ Papers.arxiv_2510_18450.contractLast (g y) w) := by
  let L := (contractLastCLM (m := m) w).restrictScalars ℝ
  have hfun : (fun y ↦ Papers.arxiv_2510_18450.contractLast (g y) w) = L ∘ g := by
    ext y v; simp [L]
  exact ⟨hfun ▸ L.contDiff.comp hg.contDiff, hfun ▸ hg.hasCompactSupport.comp_left L.map_zero,
    fun x ↦ contractLast_mem_symmetricTensorSpace (hg.sym x) w⟩

/-- Every spatial coordinate slice `tensorSlice (g ·) p` of a smooth compactly supported symmetric
spatial `(m + 1)`-tensor field is a smooth compactly supported symmetric spatial `m`-tensor
field. -/
theorem IsSmoothCompactSpatialTensor.tensorSlice {n m : ℕ}
    {g : SpaceVec n → (SpaceVec n) [×(m + 1)]→L[ℝ] ℂ}
    (hg : IsSmoothCompactSpatialTensor n (m + 1) g) (p : Fin n) :
    IsSmoothCompactSpatialTensor n m
      (fun y ↦ Papers.arxiv_2510_18450.tensorSlice (g y) p) := by
  simpa only [tensorSlice_def] using hg.contractLast (EuclideanSpace.single p (1 : ℝ))

private lemma abs_gt_of_notMem_Icc {S s : ℝ} (hs : s ∉ Icc (-S) S) : S < |s| := by
  rw [mem_Icc, not_and_or, not_le, not_le] at hs
  rcases hs with h | h <;> [exact lt_abs.mpr (Or.inr (by linarith)); exact lt_abs.mpr (Or.inl h)]

private lemma norm_le_add_of_mem_ball {E : Type*} [NormedAddCommGroup E]
    {x y : E} (hy : y ∈ Metric.ball x 1) : ‖y‖ ≤ ‖x‖ + 1 := by
  rw [Metric.mem_ball, dist_eq_norm] at hy; linarith [norm_sub_norm_le y x]

/-- Uniform compact support along spatial rays over bounded sets `‖x‖ ≤ M` and directions
bounded away from zero (`δ ≤ ‖ξ‖`, `0 < δ`). -/
theorem exists_bound_spatialRay_vanish {n : ℕ} {F : Type*} [NormedAddCommGroup F] {δ : ℝ}
    (hδ : 0 < δ) {g : SpaceVec n → F} (hg : HasCompactSupport g) (M : ℝ) :
    ∃ S > 0, ∀ (x ξ : SpaceVec n) (s : ℝ),
      ‖x‖ ≤ M → δ ≤ ‖ξ‖ → S < |s| → g (x + s • ξ) = 0 := by
  obtain ⟨R, hR⟩ := hg.isCompact.isBounded.subset_closedBall (0 : SpaceVec n)
  refine ⟨(max R 0 + max M 0) / δ + 1, by positivity, fun x ξ s hx hξ hs ↦
    image_eq_zero_of_notMem_tsupport fun hm ↦ ?_⟩
  have hmul : max R 0 + max M 0 + δ < |s| * δ := by
    have := mul_lt_mul_of_pos_right hs hδ; rwa [add_mul, div_mul_cancel₀ _ hδ.ne', one_mul] at this
  have hsξ : |s| * δ ≤ ‖s • ξ‖ := by rw [norm_smul, Real.norm_eq_abs]; gcongr
  have htri : ‖s • ξ‖ ≤ ‖x + s • ξ‖ + ‖x‖ := by simpa using norm_sub_le (x + s • ξ) x
  have hball := hR hm; rw [Metric.mem_closedBall, dist_zero_right] at hball
  linarith [le_max_left R 0, le_max_left M 0]

/-- Existence of a ray cutoff for fixed `x` and `ξ ≠ 0`. -/
theorem spatialMRT_integrand_vanish_outside {n m : ℕ}
    {g : SpaceVec n → (SpaceVec n) [×m]→L[ℝ] ℂ}
    (hg : IsSmoothCompactSpatialTensor n m g) (x : SpaceVec n) {ξ : SpaceVec n} (hξ : ξ ≠ 0) :
    ∃ S > 0, ∀ s : ℝ, S < |s| → g (x + s • ξ) = 0 :=
  let ⟨S, hS, hvan⟩ := exists_bound_spatialRay_vanish (norm_pos_iff.mpr hξ) hg.hasCompactSupport ‖x‖
  ⟨S, hS, fun s hs ↦ hvan x ξ s le_rfl le_rfl hs⟩

/-- Compact support of the `s`-integrand defining `spatialMRT m k g x ξ` for `ξ ≠ 0`. -/
theorem spatialMRT_integrand_compactSupport {n m : ℕ} (k : ℕ)
    {g : SpaceVec n → (SpaceVec n) [×m]→L[ℝ] ℂ}
    (hg : IsSmoothCompactSpatialTensor n m g) (x : SpaceVec n) {ξ : SpaceVec n} (hξ : ξ ≠ 0) :
    HasCompactSupport (fun s : ℝ ↦ (s : ℂ) ^ k * g (x + s • ξ) (fun _ ↦ ξ)) := by
  obtain ⟨S, _, hvan⟩ := spatialMRT_integrand_vanish_outside hg x hξ
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -S) (b := S))
    fun s hs ↦ by_contra fun hnot ↦ hs (by simp [hvan s (abs_gt_of_notMem_Icc hnot)])

/-- Integrability of the `s`-integrand defining `spatialMRT m k g x ξ` for `ξ ≠ 0`. -/
theorem integrable_spatialMRT_integrand {n m : ℕ} (k : ℕ)
    {g : SpaceVec n → (SpaceVec n) [×m]→L[ℝ] ℂ}
    (hg : IsSmoothCompactSpatialTensor n m g) (x : SpaceVec n) {ξ : SpaceVec n} (hξ : ξ ≠ 0) :
    Integrable (fun s : ℝ ↦ (s : ℂ) ^ k * g (x + s • ξ) (fun _ ↦ ξ)) volume :=
  ((Complex.continuous_ofReal.pow k).mul
    ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ SpaceVec n) ℂ
      (fun _ ↦ ξ)).continuous.comp (hg.contDiff.continuous.comp (continuous_const.add
        (continuous_id.smul continuous_const))))).integrable_of_hasCompactSupport
    (spatialMRT_integrand_compactSupport k hg x hξ)

/-- Expressing `spatialMRT m k g x ξ` as an interval integral on `(-S)..S` whenever `g` vanishes
on the ray outside `[-S, S]`. -/
theorem spatialMRT_eq_intervalIntegral {n m : ℕ} (k : ℕ)
    {g : SpaceVec n → (SpaceVec n) [×m]→L[ℝ] ℂ}
    (x ξ : SpaceVec n) {S : ℝ} (hS : 0 ≤ S)
    (hvan : ∀ s : ℝ, S < |s| → g (x + s • ξ) = 0) :
    spatialMRT m k g x ξ =
      ∫ s in (-S)..S, (s : ℂ) ^ k * g (x + s • ξ) (fun _ ↦ ξ) := by
  rw [spatialMRT_apply, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (-S) S)
    fun s hs ↦ by simp [hvan s (abs_gt_of_notMem_Icc hs)],
    integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by linarith)]

end SpatialSliceAndSupport

section SpatialDifferentiationAndMoments

private lemma continuous_fderiv_spatialRay {n m : ℕ}
    {g : SpaceVec n → (SpaceVec n) [×m]→L[ℝ] ℂ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (x ξ : SpaceVec n) : Continuous (fun s : ℝ ↦ fderiv ℝ g (x + s • ξ)) :=
  (hg.continuous_fderiv (by simp)).comp (continuous_const.add (continuous_id.smul continuous_const))

private lemma contDiff_spatialMRT_integrand {n m : ℕ} (k : ℕ)
    {g : SpaceVec n → (SpaceVec n) [×m]→L[ℝ] ℂ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : (SpaceVec n × SpaceVec n) × ℝ ↦
      (p.2 : ℂ) ^ k * g (p.1.1 + p.2 • p.1.2) (fun _ ↦ p.1.2)) := by
  have hdir : ContDiff ℝ (⊤ : ℕ∞) (fun p : (SpaceVec n × SpaceVec n) × ℝ ↦ p.1.2) :=
    contDiff_snd.comp contDiff_fst
  let B := (ContinuousLinearMap.id ℝ ((SpaceVec n) [×m]→L[ℝ] ℂ)).continuousMultilinearMapOption
  exact ((Complex.ofRealCLM.contDiff.comp contDiff_snd).pow k).mul
    ((B.contDiff.comp (contDiff_pi' fun _ ↦ contDiff_id)).comp
      ((hg.comp ((contDiff_fst.comp contDiff_fst).add (contDiff_snd.smul hdir))).prodMk
        (contDiff_pi' fun _ ↦ hdir)))

private lemma continuous_lsmul_pow_spatial (k : ℕ) :
    Continuous (fun s : ℝ ↦
      ((ContinuousLinearMap.lsmul ℂ ℂ ((s : ℂ) ^ k)).restrictScalars ℝ : ℂ →L[ℝ] ℂ)) :=
  continuous_clm_apply.mpr fun _ ↦ by
    simp_rw [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    exact (Complex.continuous_ofReal.pow k).mul continuous_const

private lemma fderiv_integral_of_ball_Icc_rad {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {F : P → ℝ → ℂ} {p₀ v : P} {r S : ℝ} (hr : 0 < r)
    (hF : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry F))
    (hvan : ∀ p ∈ Metric.ball p₀ r, ∀ s ∉ Icc (-S) S, F p s = 0)
    (hgrad : ℝ → P →L[ℝ] ℂ) (hh : ∀ s : ℝ, HasFDerivAt (fun p ↦ F p s) (hgrad s) p₀)
    (hhc : Continuous hgrad) :
    fderiv ℝ (fun p ↦ ∫ s : ℝ, F p s) p₀ v = ∫ s : ℝ, hgrad s v := by
  have hparam := hasFDerivAt_integral_of_contDiffOn (𝕜 := ℝ) (k := Icc (-S) S) (s := Icc (-S) S)
    (Metric.ball_mem_nhds p₀ hr) isCompact_Icc (measure_Icc_lt_top (μ := volume)).ne
    Subset.rfl (hF.contDiffOn.of_le (by simp))
  have hcongr : (fun p ↦ ∫ s : ℝ, F p s) =ᶠ[𝓝 p₀] (fun p ↦ ∫ s in Icc (-S) S, F p s) :=
    Filter.Eventually.mono (Metric.ball_mem_nhds p₀ hr) fun p hp ↦
      (setIntegral_eq_integral_of_forall_compl_eq_zero (hvan p hp)).symm
  rw [(hparam.congr_of_eventuallyEq hcongr).fderiv,
    show (fun s : ℝ ↦ fderiv ℝ (fun p ↦ F p s) p₀) = hgrad from funext fun s ↦ (hh s).fderiv,
    ContinuousLinearMap.integral_apply hhc.continuousOn.integrableOn_Icc v]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦ ?_
  have hev : (fun p ↦ F p s) =ᶠ[𝓝 p₀] 0 :=
    Filter.Eventually.mono (Metric.ball_mem_nhds p₀ hr) fun p hp ↦ hvan p hp s hs
  simp [show hgrad s = 0 by rw [← (hh s).fderiv, hev.fderiv_eq]; simp]

/-- Smoothness (`C^∞`) of `x ↦ spatialMRT m k g x ξ` for `ξ ≠ 0`. -/
theorem contDiff_spatialMRT_space {n m : ℕ} (k : ℕ)
    {g : SpaceVec n → (SpaceVec n) [×m]→L[ℝ] ℂ}
    (hg : IsSmoothCompactSpatialTensor n m g) {ξ : SpaceVec n} (hξ : ξ ≠ 0) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : SpaceVec n ↦ spatialMRT m k g x ξ) := by
  rw [contDiff_iff_contDiffAt]; intro x₀
  obtain ⟨S, _, hvan⟩ := exists_bound_spatialRay_vanish (norm_pos_iff.mpr hξ)
    hg.hasCompactSupport (‖x₀‖ + 1)
  let F : SpaceVec n → ℝ → ℂ := fun x s ↦ (s : ℂ) ^ k * g (x + s • ξ) (fun _ ↦ ξ)
  have hparam : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : SpaceVec n ↦ ∫ s in Icc (-S) S, F x s)
      (Metric.ball x₀ 1) :=
    ((contDiff_spatialMRT_integrand k hg.contDiff).comp
      ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd)).contDiffOn.parametric_integral
      Metric.isOpen_ball isCompact_Icc Subset.rfl (measure_Icc_lt_top (μ := volume)).ne
  have hcongr : (fun x : SpaceVec n ↦ spatialMRT m k g x ξ) =ᶠ[𝓝 x₀]
      (fun x : SpaceVec n ↦ ∫ s in Icc (-S) S, F x s) := by
    filter_upwards [Metric.ball_mem_nhds x₀ zero_lt_one] with x hx
    rw [spatialMRT_apply, ← setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro s hs; simp [hvan x ξ s (norm_le_add_of_mem_ball hx) le_rfl (abs_gt_of_notMem_Icc hs)]
  exact (hparam.contDiffAt (Metric.ball_mem_nhds x₀ zero_lt_one)).congr_of_eventuallyEq hcongr

/-- Differentiability of `x ↦ spatialMRT m k g x ξ` for `ξ ≠ 0`. -/
theorem differentiable_spatialMRT_space {n m : ℕ} (k : ℕ)
    {g : SpaceVec n → (SpaceVec n) [×m]→L[ℝ] ℂ}
    (hg : IsSmoothCompactSpatialTensor n m g) {ξ : SpaceVec n} (hξ : ξ ≠ 0) :
    Differentiable ℝ (fun x : SpaceVec n ↦ spatialMRT m k g x ξ) :=
  (contDiff_spatialMRT_space k hg hξ).differentiable (by simp)

/-- Differentiation under the integral sign for `x ↦ spatialMRT m k g x ξ` when `ξ ≠ 0`. -/
theorem fderiv_spatialMRT_space_apply {n m : ℕ} (k : ℕ)
    {g : SpaceVec n → (SpaceVec n) [×m]→L[ℝ] ℂ}
    (hg : IsSmoothCompactSpatialTensor n m g) (x v : SpaceVec n) {ξ : SpaceVec n}
    (hξ : ξ ≠ 0) :
    fderiv ℝ (fun y ↦ spatialMRT m k g y ξ) x v =
      ∫ s : ℝ, (s : ℂ) ^ k * fderiv ℝ g (x + s • ξ) v (fun _ ↦ ξ) := by
  obtain ⟨S, _, hvan⟩ := exists_bound_spatialRay_vanish (norm_pos_iff.mpr hξ)
    hg.hasCompactSupport (‖x‖ + 1)
  let F : SpaceVec n → ℝ → ℂ := fun y s ↦ (s : ℂ) ^ k * g (y + s • ξ) (fun _ ↦ ξ)
  let grad : ℝ → SpaceVec n →L[ℝ] ℂ := fun s ↦
    (((ContinuousLinearMap.lsmul ℂ ℂ ((s : ℂ) ^ k)).restrictScalars ℝ).comp
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ SpaceVec n) ℂ
        (fun _ ↦ ξ))).comp (fderiv ℝ g (x + s • ξ))
  have hgrad : ∀ s : ℝ, HasFDerivAt (fun y ↦ F y s) (grad s) x := fun s ↦
    ((((ContinuousLinearMap.lsmul ℂ ℂ ((s : ℂ) ^ k)).restrictScalars ℝ).comp
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ SpaceVec n) ℂ
        (fun _ ↦ ξ))).hasFDerivAt.comp x (((hg.contDiff.differentiable (by simp)
          _).hasFDerivAt).comp x ((hasFDerivAt_id x).add_const (s • ξ)))).congr_fderiv
      (by ext u; simp [grad])
  have hgc : Continuous grad :=
    (ContinuousLinearMap.compL ℝ (SpaceVec n) ((SpaceVec n) [×m]→L[ℝ] ℂ) ℂ).continuous₂.comp₂
      ((ContinuousLinearMap.compL ℝ ((SpaceVec n) [×m]→L[ℝ] ℂ) ℂ ℂ).continuous₂.comp₂
        (continuous_lsmul_pow_spatial k) continuous_const)
      (continuous_fderiv_spatialRay hg.contDiff x ξ)
  simpa [spatialMRT_apply, F, grad] using fderiv_integral_of_ball_Icc_rad (F := F) (S := S)
    zero_lt_one ((contDiff_spatialMRT_integrand k hg.contDiff).comp
      ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd))
    (fun y hy s hs ↦ by
      simp [F, hvan y ξ s (norm_le_add_of_mem_ball hy) le_rfl (abs_gt_of_notMem_Icc hs)])
    grad hgrad hgc

/-- Integrability of the spatial directional-derivative integrand of `spatialMRT m k g`. -/
theorem integrable_spatialMRT_fderiv_integrand {n m : ℕ} (k : ℕ)
    {g : SpaceVec n → (SpaceVec n) [×m]→L[ℝ] ℂ}
    (hg : IsSmoothCompactSpatialTensor n m g) (x v : SpaceVec n) {ξ : SpaceVec n}
    (hξ : ξ ≠ 0) :
    Integrable (fun s : ℝ ↦ (s : ℂ) ^ k * fderiv ℝ g (x + s • ξ) v (fun _ ↦ ξ)) volume := by
  obtain ⟨S, _, hvan⟩ := exists_bound_spatialRay_vanish (norm_pos_iff.mpr hξ)
    hg.hasCompactSupport (‖x‖ + 1)
  refine ((Complex.continuous_ofReal.pow k).mul ((ContinuousMultilinearMap.apply ℝ
    (fun _ : Fin m ↦ SpaceVec n) ℂ (fun _ ↦ ξ)).continuous.comp ((ContinuousLinearMap.apply ℝ
      ((SpaceVec n) [×m]→L[ℝ] ℂ) v).continuous.comp
      (continuous_fderiv_spatialRay hg.contDiff x ξ)))).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -S) (b := S)) ?_)
  intro s hs; rw [Function.mem_support] at hs; by_contra hnot
  have hev : (fun y ↦ g (y + s • ξ)) =ᶠ[𝓝 x] 0 :=
    Filter.Eventually.mono (Metric.ball_mem_nhds x zero_lt_one) fun y hy ↦
      hvan y ξ s (norm_le_add_of_mem_ball hy) le_rfl (abs_gt_of_notMem_Icc hnot)
  have hcomp := ((hg.contDiff.differentiable (by simp) _).hasFDerivAt).comp x
    ((hasFDerivAt_id x).add_const (s • ξ))
  have h1 : fderiv ℝ g (x + s • ξ) = 0 := by
    rw [← (by simpa [Function.comp_def, ContinuousLinearMap.comp_id] using hcomp.fderiv :
      fderiv ℝ (fun y ↦ g (y + s • ξ)) x = fderiv ℝ g (x + s • ξ))]
    simpa using hev.fderiv_eq
  simp [h1] at hs

/-- Differentiation under the integral sign for `η ↦ spatialMRT m k g x η` at `ξ ≠ 0`. -/
theorem fderiv_spatialMRT_dir_apply {n m : ℕ} (k : ℕ)
    {g : SpaceVec n → (SpaceVec n) [×m]→L[ℝ] ℂ}
    (hg : IsSmoothCompactSpatialTensor n m g) (x : SpaceVec n) {ξ : SpaceVec n} (hξ : ξ ≠ 0)
    (v : SpaceVec n) :
    fderiv ℝ (fun η ↦ spatialMRT m k g x η) ξ v =
      ∫ s : ℝ, (s : ℂ) ^ k *
        ((s • fderiv ℝ g (x + s • ξ) v) (fun _ ↦ ξ) +
          ∑ j : Fin m, g (x + s • ξ) (Function.update (fun _ ↦ ξ) j v)) := by
  have hr : 0 < ‖ξ‖ / 2 := half_pos (norm_pos_iff.mpr hξ)
  obtain ⟨S, _, hvan⟩ := exists_bound_spatialRay_vanish hr hg.hasCompactSupport ‖x‖
  let F : SpaceVec n → ℝ → ℂ := fun η s ↦ (s : ℂ) ^ k * g (x + s • η) (fun _ ↦ η)
  let grad : ℝ → SpaceVec n →L[ℝ] ℂ := fun s ↦
    ((ContinuousLinearMap.lsmul ℂ ℂ ((s : ℂ) ^ k)).restrictScalars ℝ).comp
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ SpaceVec n) ℂ (fun _ ↦ ξ) ∘L
          (s • fderiv ℝ g (x + s • ξ)) +
        ∑ j : Fin m, (g (x + s • ξ)).toContinuousLinearMap (fun _ ↦ ξ) j)
  have hvanF : ∀ η ∈ Metric.ball ξ (‖ξ‖ / 2), ∀ s ∉ Icc (-S) S, F η s = 0 := fun η hη s hs ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hη
    have htri := norm_sub_norm_le ξ η; rw [norm_sub_rev] at htri
    simp [F, hvan x η s le_rfl (by linarith) (abs_gt_of_notMem_Icc hs)]
  have hgrad : ∀ s : ℝ, HasFDerivAt (fun η ↦ F η s) (grad s) ξ := fun s ↦ by
    have heval := (((hg.contDiff.differentiable (by simp) (x + s • ξ)).hasFDerivAt).comp ξ
      (((hasFDerivAt_id (𝕜 := ℝ) ξ).const_smul s).const_add x)).continuousMultilinearMap_apply
        (fun _ : Fin m ↦ hasFDerivAt_id (𝕜 := ℝ) ξ)
    exact (((ContinuousLinearMap.lsmul ℂ ℂ ((s : ℂ) ^ k)).restrictScalars ℝ).hasFDerivAt.comp
      ξ heval).congr_fderiv (by ext u; simp [grad])
  have hgc : Continuous grad := by
    have hcont_g : Continuous (fun s : ℝ ↦ g (x + s • ξ)) :=
      hg.contDiff.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
    have h1 : Continuous (fun s : ℝ ↦
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ SpaceVec n) ℂ (fun _ ↦ ξ) ∘L
          (s • fderiv ℝ g (x + s • ξ)))) :=
      (ContinuousLinearMap.compL ℝ (SpaceVec n) ((SpaceVec n) [×m]→L[ℝ] ℂ) ℂ).continuous₂.comp₂
        continuous_const (continuous_id.smul (continuous_fderiv_spatialRay hg.contDiff x ξ))
    have h2 : Continuous (fun s : ℝ ↦
        ∑ j : Fin m, (g (x + s • ξ)).toContinuousLinearMap (fun _ ↦ ξ) j) :=
      continuous_finsetSum _ fun j _ ↦ continuous_clm_apply.mpr fun w ↦
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ SpaceVec n) ℂ
          (Function.update (fun _ ↦ ξ) j w)).continuous.comp hcont_g
    exact (ContinuousLinearMap.compL ℝ (SpaceVec n) ℂ ℂ).continuous₂.comp₂
      (continuous_lsmul_pow_spatial k) (h1.add h2)
  rw [show (fun η ↦ spatialMRT m k g x η) = fun η ↦ ∫ s : ℝ, F η s from
    funext fun η ↦ spatialMRT_apply m k g x η]
  refine (fderiv_integral_of_ball_Icc_rad (F := F) hr
    ((contDiff_spatialMRT_integrand k hg.contDiff).comp
      ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd)) hvanF grad hgrad hgc).trans
    (integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_))
  simp only [grad, ContinuousLinearMap.comp_apply, add_apply, sum_apply,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.lsmul_apply, smul_eq_mul,
    smul_apply, ContinuousMultilinearMap.toContinuousLinearMap_apply,
    ContinuousMultilinearMap.apply_apply, map_smul]

private lemma hasDerivAt_spatialRay_eval {n m : ℕ}
    {g : SpaceVec n → (SpaceVec n) [×m]→L[ℝ] ℂ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (x ξ : SpaceVec n) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ g (x + r • ξ) (fun _ ↦ ξ))
      ((fderiv ℝ g (x + s • ξ) ξ) (fun _ ↦ ξ)) s := by
  have hline : HasDerivAt (fun r : ℝ ↦ x + r • ξ) ξ s := by
    simpa using ((hasDerivAt_id s).smul_const ξ).const_add x
  exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ SpaceVec n) ℂ
    (fun _ ↦ ξ)).hasFDerivAt.comp (x + s • ξ)
      (hg.differentiable (by simp) (x + s • ξ)).hasFDerivAt).comp_hasDerivAt s hline

private lemma spatialRay_eval_deriv_vanish {n m : ℕ}
    {g : SpaceVec n → (SpaceVec n) [×m]→L[ℝ] ℂ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (x ξ : SpaceVec n) {S : ℝ} (hvan : ∀ s : ℝ, S < |s| → g (x + s • ξ) = 0) :
    (∀ s ∉ Icc (-(S + 1)) (S + 1), (fderiv ℝ g (x + s • ξ) ξ) (fun _ ↦ ξ) = 0) ∧
      IntervalIntegrable
        (fun s ↦ (fderiv ℝ g (x + s • ξ) ξ) (fun _ ↦ ξ)) volume (-(S + 1)) (S + 1) ∧
      g (x + (S + 1) • ξ) (fun _ ↦ ξ) = 0 ∧ g (x + -(S + 1) • ξ) (fun _ ↦ ξ) = 0 := by
  refine ⟨fun s hs ↦ ?_, ?_, ?_, ?_⟩
  · have hev : (fun r ↦ g (x + r • ξ) (fun _ ↦ ξ)) =ᶠ[𝓝 s] 0 :=
      Filter.Eventually.mono (Metric.ball_mem_nhds s zero_lt_one) fun r hr ↦ by
        rw [Real.dist_eq] at hr
        have hlt : S < |r| := by
          linarith [abs_gt_of_notMem_Icc hs, abs_sub_abs_le_abs_sub s r, abs_sub_comm r s]
        simp [hvan r hlt]
    rw [← (hasDerivAt_spatialRay_eval hg x ξ s).deriv, hev.deriv_eq]; exact deriv_const s 0
  · exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ SpaceVec n) ℂ
      (fun _ ↦ ξ)).continuous.comp ((ContinuousLinearMap.apply ℝ ((SpaceVec n) [×m]→L[ℝ] ℂ)
        ξ).continuous.comp (continuous_fderiv_spatialRay hg x ξ))).intervalIntegrable _ _
  · rw [hvan (S + 1) (lt_abs.mpr (Or.inl (by linarith))), zero_apply]
  · rw [hvan (-(S + 1)) (lt_abs.mpr (Or.inr (by linarith))), zero_apply]

/-- Directional derivative along `ξ ≠ 0` of `spatialMRT m (k + 1) g · ξ` lowers the moment
order by one with factor `-(k + 1)`. -/
theorem directionalDeriv_spatialMRT_succ {n m : ℕ} (k : ℕ)
    {g : SpaceVec n → (SpaceVec n) [×m]→L[ℝ] ℂ}
    (hg : IsSmoothCompactSpatialTensor n m g) (x : SpaceVec n) {ξ : SpaceVec n} (hξ : ξ ≠ 0) :
    fderiv ℝ (fun y ↦ spatialMRT m (k + 1) g y ξ) x ξ =
      -((k + 1 : ℂ)) * spatialMRT m k g x ξ := by
  rw [fderiv_spatialMRT_space_apply (k + 1) hg x ξ hξ]
  obtain ⟨S, hS, hvan⟩ := spatialMRT_integrand_vanish_outside hg x hξ
  obtain ⟨hcompl0, hg'_int, hg_pos, hg_neg⟩ := spatialRay_eval_deriv_vanish hg.contDiff x ξ hvan
  let S' := S + 1; let h' : ℝ → ℂ := fun s ↦ (fderiv ℝ g (x + s • ξ) ξ) (fun _ ↦ ξ)
  have hint_eq : (∫ s : ℝ, (s : ℂ) ^ (k + 1) * h' s) =
      ∫ s in (-S')..S', (s : ℂ) ^ (k + 1) * h' s := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦ by simp [h', hcompl0 s hs],
      integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by linarith)]
  let u' : ℝ → ℂ := fun s ↦ (k + 1 : ℂ) * (s : ℂ) ^ k
  have hu : ∀ s, HasDerivAt (fun r : ℝ ↦ (r : ℂ) ^ (k + 1)) (u' s) s := fun s ↦ by
    convert (Complex.ofRealCLM.hasDerivAt (x := s)).pow (k + 1) using 1
    · ext r; simp
    · simp [u', mul_comm]
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun s _ ↦ hu s) (fun s _ ↦ hasDerivAt_spatialRay_eval hg.contDiff x ξ s)
    ((continuous_const.mul (Complex.continuous_ofReal.pow k)).intervalIntegrable _ _) hg'_int
  change (∫ s : ℝ, (s : ℂ) ^ (k + 1) * h' s) = -((k + 1 : ℂ)) * spatialMRT m k g x ξ
  rw [hint_eq, hibp, hg_pos, hg_neg, mul_zero, mul_zero, sub_self, zero_sub,
    spatialMRT_eq_intervalIntegral k x ξ (S := S') (by linarith) fun s hs ↦ hvan s (by linarith),
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_; dsimp only [u']; ring

/-- Iterated directional differentiation formula along `ξ ≠ 0` for `spatialMRT m k g · ξ` when
`p ≤ k`. -/
theorem iteratedDirectionalDeriv_spatialMRT {n m : ℕ} {p k : ℕ} (hp : p ≤ k)
    {g : SpaceVec n → (SpaceVec n) [×m]→L[ℝ] ℂ}
    (hg : IsSmoothCompactSpatialTensor n m g) (x : SpaceVec n) {ξ : SpaceVec n} (hξ : ξ ≠ 0) :
    (dirDeriv ξ)^[p] (fun y ↦ spatialMRT m k g y ξ) x =
      (-1 : ℂ) ^ p * (Nat.descFactorial k p : ℂ) * spatialMRT m (k - p) g x ξ := by
  induction p generalizing x with
  | zero => simp
  | succ p ih =>
    have hfun : (dirDeriv ξ)^[p] (fun y ↦ spatialMRT m k g y ξ) = fun y ↦
        (-1 : ℂ) ^ p * (Nat.descFactorial k p : ℂ) * spatialMRT m (k - p) g y ξ :=
      funext fun y ↦ ih (Nat.le_of_succ_le hp) y
    rw [Function.iterate_succ_apply', hfun,
      dirDeriv_const_mul _ _ _ x (differentiable_spatialMRT_space (k - p) hg hξ x)]
    have hk_eq : k - p = (k - (p + 1)) + 1 := by omega
    rw [dirDeriv_apply, hk_eq, directionalDeriv_spatialMRT_succ (k - (p + 1)) hg x hξ]
    have hdesc : (Nat.descFactorial k (p + 1) : ℂ) =
        (Nat.descFactorial k p : ℂ) * ((k - (p + 1) : ℕ) + 1 : ℂ) := by
      rw [Nat.descFactorial_succ, mul_comm, show k - p = k - (p + 1) + 1 from hk_eq]
      push_cast; ring
    rw [hdesc, pow_succ]; ring

/-- If `spatialMRT m k g · ω` vanishes identically for some `k` and `ω ≠ 0`, then all lower
moments `j ≤ k` vanish as well. -/
theorem spatialMRT_eq_zero_of_moment_eq_zero {n m : ℕ} {ω : SpaceVec n} (hω : ω ≠ 0) (k : ℕ)
    {g : SpaceVec n → (SpaceVec n) [×m]→L[ℝ] ℂ}
    (hg : IsSmoothCompactSpatialTensor n m g)
    (hk : ∀ x : SpaceVec n, spatialMRT m k g x ω = 0) :
    ∀ j ≤ k, ∀ x : SpaceVec n, spatialMRT m j g x ω = 0 := by
  intro j hj x
  have hiter0 : ∀ r : ℕ, (dirDeriv ω)^[r] (0 : SpaceVec n → ℂ) = 0 := Nat.rec rfl fun _ ih ↦ by
    rw [Function.iterate_succ_apply', ih]; ext y; simp [dirDeriv_apply]
  have hdesc := iteratedDirectionalDeriv_spatialMRT (p := k - j) (Nat.sub_le k j) hg x hω
  rw [show (fun y ↦ spatialMRT m k g y ω) = 0 from funext hk, hiter0 (k - j),
    Pi.zero_apply, Nat.sub_sub_self hj] at hdesc
  exact (mul_eq_zero.mp hdesc.symm).resolve_left (mul_ne_zero (pow_ne_zero _ (by norm_num))
    (by exact_mod_cast (Nat.descFactorial_pos.mpr (Nat.sub_le k j)).ne'))

/-- If the top moment `spatialMRT m m g · ω` vanishes on `SpaceVec n` for `ω ≠ 0`, then all
lower moments `k ≤ m` vanish as well. -/
theorem spatialMRT_eq_zero_of_top_moment_eq_zero {n m : ℕ} {ω : SpaceVec n} (hω : ω ≠ 0)
    {g : SpaceVec n → (SpaceVec n) [×m]→L[ℝ] ℂ}
    (hg : IsSmoothCompactSpatialTensor n m g)
    (hm : ∀ x : SpaceVec n, spatialMRT m m g x ω = 0) :
    ∀ k ≤ m, ∀ x : SpaceVec n, spatialMRT m k g x ω = 0 :=
  spatialMRT_eq_zero_of_moment_eq_zero hω m hg hm

/-- Positive homogeneity of `spatialMRT m k g` in the direction variable: for `0 < r`,
`spatialMRT m k g x (r • ω) = ((r : ℂ) ^ m / (r : ℂ) ^ (k + 1)) * spatialMRT m k g x ω`. -/
theorem spatialMRT_homog_smul {n m k : ℕ}
    {g : SpaceVec n → (SpaceVec n) [×m]→L[ℝ] ℂ} {x ω : SpaceVec n} {r : ℝ} (hr : 0 < r) :
    spatialMRT m k g x (r • ω) =
      ((r : ℂ) ^ m / (r : ℂ) ^ (k + 1)) * spatialMRT m k g x ω := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [spatialMRT_apply, spatialMRT_apply]
  let F : ℝ → ℂ := fun u ↦ (u : ℂ) ^ k * g (x + u • ω) (fun _ ↦ ω)
  have hcomp := Measure.integral_comp_smul_of_nonneg (μ := volume) F r (hR := hr.le)
  simp only [Module.finrank_self, pow_one, smul_eq_mul, Complex.real_smul] at hcomp
  have hint_eq : (fun s : ℝ ↦ (s : ℂ) ^ k * g (x + s • (r • ω)) (fun _ ↦ r • ω)) =
      fun s : ℝ ↦ ((r : ℂ) ^ m / (r : ℂ) ^ k) * F (r * s) := by
    ext s
    have hsmul : g (x + s • (r • ω)) (fun _ ↦ r • ω) =
        (r : ℂ) ^ m * g (x + (r * s) • ω) (fun _ ↦ ω) := by
      rw [smul_smul, mul_comm s r, (g _).map_smul_univ (fun _ : Fin m ↦ r) (fun _ ↦ ω),
        Finset.prod_const, Finset.card_fin, Complex.real_smul, Complex.ofReal_pow]
    rw [hsmul]; dsimp only [F]; push_cast; rw [mul_pow]; field_simp [hrC]
  rw [hint_eq, integral_const_mul, hcomp]; dsimp only [F]
  rw [Complex.ofReal_inv, pow_succ]; field_simp [hrC]

private lemma symmetric_update_const_eq_snoc_spatial {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m : ℕ} {T : E [×(m + 1)]→L[ℝ] ℂ}
    (hT : T ∈ SymmetricTensorSpace E (m + 1)) (w u : E) (j : Fin (m + 1)) :
    T (Function.update (fun _ ↦ w) j u) = T (Fin.snoc (fun _ ↦ w) u) := by
  let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap j (Fin.last m)
  have hvec : Function.update (fun _ ↦ w) j u = (Fin.snoc (fun _ ↦ w) u) ∘ σ := by
    ext i; rw [Function.comp_apply]
    by_cases hij : i = j
    · subst hij; simp [σ]
    · by_cases hil : i = Fin.last m
      · subst hil; obtain ⟨k, hk⟩ := Fin.exists_castSucc_eq.mpr (fun h ↦ hij h.symm)
        simp [σ, ← hk, Function.update_of_ne (Fin.castSucc_ne_last k).symm]
      · obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr hil
        simp [σ, Equiv.swap_apply_of_ne_of_ne hij hil, Function.update_of_ne hij]
  rw [hvec]; exact ((mem_symmetricTensorSpace_iff).mp hT) σ _

/-- Spatial rank-reduction identity relating `spatialMRT m k (tensorSlice (g ·) p)` to the
direction and position derivatives of `spatialMRT (m + 1)` at any `ξ ≠ 0`. -/
theorem spatialMRT_rank_reducer {n m : ℕ} (k : ℕ)
    {g : SpaceVec n → (SpaceVec n) [×(m + 1)]→L[ℝ] ℂ}
    (hg : IsSmoothCompactSpatialTensor n (m + 1) g) (p : Fin n)
    (x : SpaceVec n) {ξ : SpaceVec n} (hξ : ξ ≠ 0) :
    ((m + 1 : ℂ)) * spatialMRT m k (fun y ↦ tensorSlice (g y) p) x ξ =
      fderiv ℝ (fun η ↦ spatialMRT (m + 1) k g x η) ξ (EuclideanSpace.single p (1 : ℝ)) -
        fderiv ℝ (fun y ↦ spatialMRT (m + 1) (k + 1) g y ξ) x
          (EuclideanSpace.single p (1 : ℝ)) := by
  rw [fderiv_spatialMRT_dir_apply k hg x hξ (EuclideanSpace.single p (1 : ℝ)),
    fderiv_spatialMRT_space_apply (k + 1) hg x (EuclideanSpace.single p (1 : ℝ)) hξ]
  have hsum : ∀ s : ℝ, (s : ℂ) ^ k *
        ((s • fderiv ℝ g (x + s • ξ) (EuclideanSpace.single p (1 : ℝ))) (fun _ ↦ ξ) +
          ∑ j : Fin (m + 1), g (x + s • ξ)
            (Function.update (fun _ ↦ ξ) j (EuclideanSpace.single p (1 : ℝ)))) =
      ((m + 1 : ℂ) * ((s : ℂ) ^ k * tensorSlice (g (x + s • ξ)) p (fun _ ↦ ξ))) +
        ((s : ℂ) ^ (k + 1) *
          fderiv ℝ g (x + s • ξ) (EuclideanSpace.single p (1 : ℝ)) (fun _ ↦ ξ)) := fun s ↦ by
    have hsym (j : Fin (m + 1)) :
        g (x + s • ξ) (Function.update (fun _ ↦ ξ) j (EuclideanSpace.single p (1 : ℝ))) =
        tensorSlice (g (x + s • ξ)) p (fun _ ↦ ξ) := by
      rw [symmetric_update_const_eq_snoc_spatial (hg.sym _), tensorSlice_apply]
    simp_rw [hsym, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, smul_apply, Complex.real_smul]
    push_cast; ring
  simp_rw [hsum]
  rw [spatialMRT_apply, integral_add
    ((integrable_spatialMRT_integrand k (hg.tensorSlice p) x hξ).const_mul (m + 1 : ℂ))
    (integrable_spatialMRT_fderiv_integrand (k + 1) hg x (EuclideanSpace.single p (1 : ℝ)) hξ),
    integral_const_mul]; ring

end SpatialDifferentiationAndMoments

section SpatialInjectivity

/-- Spatial Fourier slice identity for scalar (`0`-tensor) fields: when `‖ω‖ = 1` and
`⟪ζ, ω⟫_ℝ = 0`, `unnormFourier (fun x ↦ g x ![]) ζ` equals the hyperplane Fourier integral of
`spatialMRT 0 0 g · ω` over `orthogonalHyperplane ω`. -/
theorem spatialMRT_zero_fourier_slice {n : ℕ}
    {g : SpaceVec n → (SpaceVec n) [×0]→L[ℝ] ℂ}
    (hg : IsSmoothCompactSpatialTensor n 0 g)
    {ω : SpaceVec n} (hω : ‖ω‖ = 1) {ζ : SpaceVec n} (hζ : ⟪ζ, ω⟫_ℝ = 0) :
    unnormFourier (fun x ↦ g x ![]) ζ =
      ∫ l : ↥(orthogonalHyperplane ω),
        Complex.exp (-Complex.I * (⟪l.1, ζ⟫_ℝ : ℂ)) * spatialMRT 0 0 g l.1 ω := by
  let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 ↦ SpaceVec n) ℂ ![]
  have hh_int : Integrable (fun x ↦ g x ![]) volume :=
    (L.continuous.comp hg.contDiff.continuous).integrable_of_hasCompactSupport
      (hg.hasCompactSupport.comp_left L.map_zero)
  let G : SpaceVec n → ℂ := fun x ↦ Complex.exp (-Complex.I * (⟪x, ζ⟫_ℝ : ℂ)) * g x ![]
  have hG_int : Integrable G volume :=
    hh_int.bdd_mul (Continuous.aestronglyMeasurable (by fun_prop))
      (Filter.Eventually.of_forall fun x ↦ by
        rw [show -Complex.I * (⟪x, ζ⟫_ℝ : ℂ) = (-⟪x, ζ⟫_ℝ : ℝ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I])
  have hG_prod : Integrable (fun sy : ℝ × ↥(orthogonalHyperplane ω) ↦ G (sy.1 • ω + sy.2.1))
      (volume.prod volume) :=
    ((measurePreserving_orthogonalSliceMeasurableEquiv ω hω).integrable_comp_emb
      (orthogonalSliceMeasurableEquiv ω hω).measurableEmbedding).mpr hG_int
  have hωζ : ⟪ω, ζ⟫_ℝ = 0 := by rwa [real_inner_comm]
  rw [unnormFourier_apply]; change (∫ x : SpaceVec n, G x) = _
  rw [integral_comp_orthogonalSlice ω hω hG_int, integral_integral_swap hG_prod]
  congr 1 with l
  have hG_eq : (fun s : ℝ ↦ G (s • ω + l.1)) = fun s : ℝ ↦
      Complex.exp (-Complex.I * (⟪l.1, ζ⟫_ℝ : ℂ)) *
        ((s : ℂ) ^ 0 * g (l.1 + s • ω) (fun _ ↦ ω)) := by
    ext s; dsimp only [G]
    rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, hωζ, mul_zero, zero_add,
      add_comm (s • ω) l.1, pow_zero, one_mul]
    exact congrArg _ (congrArg (g (l.1 + s • ω)) (funext fun i ↦ Fin.elim0 i))
  rw [hG_eq, integral_const_mul, spatialMRT_apply]

/-- Injectivity of the spatial Momentum Ray Transform `spatialMRT m m` on the unit sphere
`Metric.sphere 0 1` for `2 ≤ n` (`[Sharafutdinov_book, Theorem 2.17.2]` / `[krishnan2018momentum]`
in our setting, proved elementarily via directional lower-moment determination, homogeneity,
rank reduction, and the spatial Fourier slice theorem). -/
theorem spatialMRT_inj_sphere {n m : ℕ} (hn : 2 ≤ n)
    {g : SpaceVec n → (SpaceVec n) [×m]→L[ℝ] ℂ}
    (hg : IsSmoothCompactSpatialTensor n m g)
    (hzero : ∀ (x : SpaceVec n), ∀ ω ∈ Metric.sphere (0 : SpaceVec n) 1,
      spatialMRT m m g x ω = 0)
    (x : SpaceVec n) : g x = 0 := by
  induction m generalizing x with
  | zero =>
    let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 ↦ SpaceVec n) ℂ ![]
    have hh_cont : Continuous (fun y ↦ g y ![]) := L.continuous.comp hg.contDiff.continuous
    have hh_int : Integrable (fun y ↦ g y ![]) volume :=
      hh_cont.integrable_of_hasCompactSupport (hg.hasCompactSupport.comp_left L.map_zero)
    have hfour : ∀ ζ : SpaceVec n, unnormFourier (fun y ↦ g y ![]) ζ = 0 := fun ζ ↦ by
      have hex_orth : ∃ ω : SpaceVec n, ‖ω‖ = 1 ∧ ⟪ζ, ω⟫_ℝ = 0 := by
        by_cases hζ : ζ = 0
        · exact ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by simp, by simp [hζ]⟩
        · have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ ζ)
          rw [finrank_span_singleton (K := ℝ) hζ, finrank_euclideanSpace_fin] at hsum
          have : Nontrivial ↥(ℝ ∙ ζ)ᗮ := (Module.finrank_pos_iff (R := ℝ)).mp (by omega)
          obtain ⟨y, hy_ne⟩ := exists_ne (0 : ↥(ℝ ∙ ζ)ᗮ)
          refine ⟨‖y.1‖⁻¹ • y.1, ?_, ?_⟩
          · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr fun h0 ↦
              hy_ne (Subtype.ext h0))]
          · rw [real_inner_comm, inner_smul_left, RCLike.conj_to_real,
              Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.2, mul_zero]
      obtain ⟨ω, hω, hζω⟩ := hex_orth
      have hS := spatialMRT_zero_fourier_slice hg hω hζω
      simp_rw [hzero _ ω (by simpa using hω), mul_zero, integral_zero] at hS; exact hS
    have hx0 := eq_zero_of_continuous_of_unnormFourier_eq_zero hh_cont hh_int hfour x
    ext v; rw [show v = ![] from funext fun i ↦ Fin.elim0 i, hx0, zero_apply]
  | succ m ih =>
    have hlower : ∀ k ≤ m + 1, ∀ (y : SpaceVec n),
        ∀ ω ∈ Metric.sphere (0 : SpaceVec n) 1, spatialMRT (m + 1) k g y ω = 0 :=
      fun k hk y ω hω ↦ spatialMRT_eq_zero_of_top_moment_eq_zero
        (by rintro rfl; simp at hω) hg (fun z ↦ hzero z ω hω) k hk y
    have hfull : ∀ k ≤ m + 1, ∀ (y ξ : SpaceVec n), ξ ≠ 0 → spatialMRT (m + 1) k g y ξ = 0 :=
      fun k hk y ξ hξ ↦ by
        have hr : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
        have hω : ‖‖ξ‖⁻¹ • ξ‖ = 1 := by
          rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne']
        rw [show ξ = ‖ξ‖ • (‖ξ‖⁻¹ • ξ) by rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul],
          spatialMRT_homog_smul hr, hlower k hk y (‖ξ‖⁻¹ • ξ) (by simpa using hω), mul_zero]
    have hslice : ∀ (p : Fin n) (y : SpaceVec n), tensorSlice (g y) p = 0 := fun p ↦
      ih (hg.tensorSlice p) fun y ω hω ↦ by
        have hω_ne : ω ≠ 0 := by rintro rfl; simp at hω
        have hred := spatialMRT_rank_reducer m hg p y hω_ne
        have hev_dir : (fun η ↦ spatialMRT (m + 1) m g y η) =ᶠ[𝓝 ω] 0 :=
          Filter.Eventually.mono (isOpen_ne.mem_nhds hω_ne) (hfull m (by omega) y)
        rw [show fderiv ℝ (fun η ↦ spatialMRT (m + 1) m g y η) ω = 0 by
            simpa using hev_dir.fderiv_eq,
          show (fun z ↦ spatialMRT (m + 1) (m + 1) g z ω) = 0 from
            funext fun z ↦ hzero z ω hω] at hred
        simp only [fderiv_zero, Pi.zero_apply, zero_apply, sub_self] at hred
        exact (mul_eq_zero.mp hred).resolve_left (by norm_cast)
    refine tensorComp_ext (funext fun idx ↦ ?_)
    have hsnoc : Fin.snoc (Fin.init idx) (idx (Fin.last m)) = idx :=
      funext (Fin.lastCases (Fin.snoc_last _ _) (fun i ↦ Fin.snoc_castSucc _ _ i))
    rw [tensorComp_zero, Pi.zero_apply, tensorComp_apply,
      show (fun j : Fin (m + 1) ↦ EuclideanSpace.single (idx j) (1 : ℝ)) =
        Fin.snoc (fun j : Fin m ↦ EuclideanSpace.single (Fin.init idx j) (1 : ℝ))
          (EuclideanSpace.single (idx (Fin.last m)) (1 : ℝ)) from by rw [snoc_single_eq, hsnoc],
      ← tensorSlice_apply, hslice (idx (Fin.last m)) x, zero_apply]

end SpatialInjectivity

end Papers.arxiv_2510_18450
