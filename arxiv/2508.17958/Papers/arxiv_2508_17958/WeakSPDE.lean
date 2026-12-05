module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angelo Passariello, "Stochastic Backscatter
   Model for Unstructured Solvers", arXiv:2508.17958 (v1), https://arxiv.org/abs/2508.17958.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_17958.Defs
public import Papers.arxiv_2508_17958.FactoredGreen
public import Papers.arxiv_2508_17958.WhiteNoise

import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Spatial and Space-Time Weak SPDE Identities

Formalization of the spatial and space-time weak SPDE identities in `Lp ℝ 2 P` for both the
unstructured Laplacian smoothing operator `(1 - b² Δ)` and the structured factored Helmholtz
operator `(1 - b² ∂₂²)(1 - b² ∂₁²)(1 - b² ∂₀²)` in
*Stochastic Backscatter Model for Unstructured Solvers* (`arXiv:2508.17958v1`), under standard
Lean axioms.

## Main declarations

- `spatialTestKernel`, `spatialTestKernel_def`, `spatialTestKernel_apply`,
  `coeFn_spatialTestKernel_self`: spatial white-noise test element `x' ↦ φ(x') e_i` in
  `SpatialNoiseH` and its coordinate API.
- `smoothedDifferentialSpatial_weak_pde`, `factoredDifferentialSpatial_weak_pde`,
  `smoothedDifferential_weak_pde`, `factoredDifferential_weak_pde`: spatial and space-time weak
  SPDE identities for the unstructured Laplacian and structured factored operators in `Lp ℝ 2 P`.

## Source correspondence

Compiled source `template_Article.tex` (`arXiv:2508.17958v1`):

- Eq. (1) (`eq:smoothing1`, line 30) & Eq. (2) (`eq:smoothing2`, line 35):
  `smoothedDifferentialSpatial_weak_pde`, `factoredDifferentialSpatial_weak_pde`,
  `smoothedDifferential_weak_pde`, `factoredDifferential_weak_pde`.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_17958

open Asymptotics Filter InnerProductSpace MeasureTheory Metric ProbabilityTheory Real Set Topology
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

/-! ### 1. Spatial and Space-Time Weak SPDE Identities -/

section WeakSPDE

private lemma factoredGreen1D_neg (b x : ℝ) : factoredGreen1D b (-x) = factoredGreen1D b x := by
  simp [factoredGreen1D_def]

private lemma factoredGreen_neg (b : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    factoredGreen b (-x) = factoredGreen b x := by
  simp [factoredGreen_def, factoredGreen1D_neg]

private lemma continuous_factoredGreen1D (b : ℝ) : Continuous (factoredGreen1D b) := by
  have hfn : factoredGreen1D b = fun x ↦ (2 * b)⁻¹ * Real.exp (-|x| / b) :=
    funext (factoredGreen1D_def b)
  rw [hfn]; fun_prop

private lemma continuous_factoredGreen (b : ℝ) : Continuous (factoredGreen b) := by
  have hfn : factoredGreen b = fun x : EuclideanSpace ℝ (Fin 3) ↦
      factoredGreen1D b (x 0) * factoredGreen1D b (x 1) * factoredGreen1D b (x 2) := by
    ext x; rw [factoredGreen_def, Fin.prod_univ_three]
  rw [hfn]
  exact (((continuous_factoredGreen1D b).comp (PiLp.continuous_apply 2 _ 0)).mul
    ((continuous_factoredGreen1D b).comp (PiLp.continuous_apply 2 _ 1))).mul
    ((continuous_factoredGreen1D b).comp (PiLp.continuous_apply 2 _ 2))

private lemma contDiff_oneMinusSqDirDerivOp_local {k : Fin 3} {n : ℕ} (b : ℝ)
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} (hu : ContDiff ℝ (n + 2) u) :
    ContDiff ℝ n (oneMinusSqDirDerivOp k b u) := by
  have hfn : oneMinusSqDirDerivOp k b u = fun y ↦ u y - b ^ 2 * dirSecondDeriv k u y :=
    funext (oneMinusSqDirDerivOp_def k b u)
  rw [hfn]
  have hd1 : ContDiff ℝ (n + 1) (fun y ↦ fderiv ℝ u y (EuclideanSpace.basisFun (Fin 3) ℝ k)) :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun (Fin 3) ℝ k)).contDiff.comp
      (contDiff_succ_iff_fderiv.mp hu).2.2
  have hd2 : ContDiff ℝ n (dirSecondDeriv k u) := by
    rw [funext (dirSecondDeriv_def k u)]
    exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun (Fin 3) ℝ k)).contDiff.comp
      (contDiff_succ_iff_fderiv.mp hd1).2.2
  exact (hu.of_le (by exact_mod_cast Nat.le_add_right n 2)).sub (contDiff_const.mul hd2)

private lemma hasCompactSupport_oneMinusSqDirDerivOp {k : Fin 3} (b : ℝ)
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} (huc : HasCompactSupport u) :
    HasCompactSupport (oneMinusSqDirDerivOp k b u) := by
  obtain ⟨R, hR⟩ := huc.isBounded.subset_closedBall 0
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (max R 1)) ?_
  intro y hy
  rw [Function.mem_support] at hy
  by_contra hnot
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
  have hopen : IsOpen ({z : EuclideanSpace ℝ (Fin 3) | R < ‖z‖}) :=
    isOpen_lt continuous_const continuous_norm
  have hy_mem : y ∈ {z : EuclideanSpace ℝ (Fin 3) | R < ‖z‖} :=
    lt_of_le_of_lt (le_max_left R 1) hnot
  have hloc_of : ∀ w ∈ {z : EuclideanSpace ℝ (Fin 3) | R < ‖z‖}, u =ᶠ[𝓝 w] fun _ ↦ (0 : ℝ) := by
    intro w hw
    filter_upwards [hopen.mem_nhds hw] with z (hz : R < ‖z‖)
    exact image_eq_zero_of_notMem_tsupport fun hm ↦
      (by rw [Metric.mem_closedBall, dist_zero_right, not_le]; exact hz :
        z ∉ Metric.closedBall 0 R) (hR hm)
  have hloc1 : (fun z ↦ fderiv ℝ u z (EuclideanSpace.basisFun (Fin 3) ℝ k)) =ᶠ[𝓝 y]
      fun _ ↦ (0 : ℝ) := by
    filter_upwards [hopen.mem_nhds hy_mem] with z hz
    rw [(hloc_of z hz).fderiv_eq]
    simp
  have h2 : dirSecondDeriv k u y = 0 := by
    rw [dirSecondDeriv_def, hloc1.fderiv_eq]
    simp
  exact hy (by simp [oneMinusSqDirDerivOp_def, (hloc_of y hy_mem).eq_of_nhds, h2])

/-- Spatial white-noise test element `x' ↦ φ(x') e_i` in `SpatialNoiseH`. -/
def spatialTestKernel (i : Fin 3) (φ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hφ : MemLp φ 2 volume) : SpatialNoiseH :=
  WithLp.toLp 2 (Pi.single i (hφ.toLp φ))

/-- Definitional expansion of `spatialTestKernel`. -/
theorem spatialTestKernel_def (i : Fin 3) (φ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hφ : MemLp φ 2 volume) :
    spatialTestKernel i φ hφ =
      (WithLp.toLp 2 (Pi.single i (hφ.toLp φ)) : SpatialNoiseH) := by
  rw [spatialTestKernel]

/-- Coordinate evaluation of `spatialTestKernel`. -/
@[simp]
theorem spatialTestKernel_apply (i k : Fin 3) (φ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hφ : MemLp φ 2 volume) :
    spatialTestKernel i φ hφ k =
      if k = i then (hφ.toLp φ :
        Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) else 0 := by
  rw [spatialTestKernel_def]
  by_cases hki : k = i
  · subst hki; rw [PiLp.toLp_apply, Pi.single_eq_same]; simp only [↓reduceIte]
  · rw [PiLp.toLp_apply, Pi.single_eq_of_ne hki, ite_eq_right_iff.mpr fun h ↦ (hki h).elim]

/-- Almost-everywhere representative of the `i`-th coordinate of `spatialTestKernel`. -/
theorem coeFn_spatialTestKernel_self (i : Fin 3) (φ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hφ : MemLp φ 2 volume) :
    ⇑(spatialTestKernel i φ hφ i) =ᵐ[volume] φ := by
  rw [spatialTestKernel_apply]; simp only [↓reduceIte]
  exact hφ.coeFn_toLp

private lemma integral_abs_mul_le_norm_mul_norm {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {u : α → ℝ} (hu : MemLp u 2 μ) (v : Lp ℝ 2 μ) :
    ∫ a, |u a| * |v a| ∂μ ≤ ‖MemLp.toLp _ hu‖ * ‖v‖ := by
  have h2 : (ENNReal.ofReal (2 : ℝ) : ℝ≥0∞) = 2 := by norm_num
  have hu_abs : MemLp |u| (ENNReal.ofReal 2) μ := by rw [h2]; exact hu.abs
  have hv_abs : MemLp |⇑v| (ENNReal.ofReal 2) μ := by rw [h2]; exact (Lp.memLp v).abs
  have hcs0 := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
    (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) hu_abs hv_abs
  simp_rw [Real.rpow_two, sq_abs] at hcs0
  have h1 : (∫ a, u a ^ 2 ∂μ) ^ (1 / 2 : ℝ) = ‖MemLp.toLp _ hu‖ := by
    rw [← Real.sqrt_eq_rpow, norm_eq_sqrt_real_inner, L2.inner_def]
    congr 1; refine integral_congr_ae ?_
    filter_upwards [hu.coeFn_toLp] with a hp
    rw [hp, RCLike.inner_apply, starRingEnd_apply, star_trivial, sq]
  have h2' : (∫ a, v a ^ 2 ∂μ) ^ (1 / 2 : ℝ) = ‖v‖ := by
    rw [← Real.sqrt_eq_rpow, norm_eq_sqrt_real_inner, L2.inner_def]
    congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun a ↦ ?_)
    dsimp only
    rw [RCLike.inner_apply, starRingEnd_apply, star_trivial, sq]
  rwa [h1, h2'] at hcs0

private lemma spatial_shift_norm_eq
    {K : EuclideanSpace ℝ (Fin 3) → ℝ} (hK_lp : MemLp K 2 volume)
    (hK_neg : ∀ z, K (-z) = K z) (x : EuclideanSpace ℝ (Fin 3))
    (hKx : MemLp (fun x' : EuclideanSpace ℝ (Fin 3) ↦ K (x - x')) 2 volume) :
    ‖MemLp.toLp _ hKx‖ = ‖MemLp.toLp _ hK_lp‖ := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let g₀ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))) := hK_lp.toLp K
  have htrans : hKx.toLp (fun x' ↦ K (x - x')) =
      (volume : Measure (EuclideanSpace ℝ (Fin 3))).translateLp 2 (-x) g₀ := by
    rw [Lp.ext_iff]
    have h1 := hKx.coeFn_toLp
    have h2 := Measure.coeFn_translateLp
      (mu := (volume : Measure (EuclideanSpace ℝ (Fin 3)))) (p := 2) (-x) g₀
    have h3 := hK_lp.coeFn_toLp
    have h3' : (fun x' : EuclideanSpace ℝ (Fin 3) ↦ g₀ (x' + -x)) =ᵐ[volume]
        fun x' ↦ K (x' - x) := by
      have hmp := measurePreserving_add_right
        (volume : Measure (EuclideanSpace ℝ (Fin 3))) (-x)
      filter_upwards [hmp.quasiMeasurePreserving.ae h3] with x' hx'
      simpa [sub_eq_add_neg] using hx'
    filter_upwards [h1, h2, h3'] with x' hp1 hp2 hp3
    rw [hp1, hp2, Function.comp_apply, hp3, ← neg_sub x x', hK_neg (x - x')]
  rw [htrans, LinearIsometryEquiv.norm_map]

private lemma hilbert_weak_pde_spatial_kernel (b : ℝ) (i : Fin 3)
    {K : EuclideanSpace ℝ (Fin 3) → ℝ} (hK_meas : Measurable K) (hK_lp : MemLp K 2 volume)
    (hK_neg : ∀ z, K (-z) = K z)
    {κ : EuclideanSpace ℝ (Fin 3) → SpatialNoiseH}
    (hκ_other : ∀ x k, k ≠ i → κ x k = 0)
    (hκ_self : ∀ x, ⇑(κ x i) =ᵐ[volume]
      fun x' : EuclideanSpace ℝ (Fin 3) ↦ 8 * b ^ (3 / 2 : ℝ) * K (x - x'))
    {φ f : EuclideanSpace ℝ (Fin 3) → ℝ} (hφ_lp : MemLp φ 2 volume)
    (hf_cont : Continuous f) (hfc : HasCompactSupport f)
    (hfund : ∀ y, ∫ x, K (y - x) * f x = φ y) :
    (∫ x : EuclideanSpace ℝ (Fin 3), f x • κ x) =
      (8 * b ^ (3 / 2 : ℝ)) • spatialTestKernel i φ hφ_lp := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let f₀ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))) :=
    (hK_lp.const_mul (8 * b ^ (3 / 2 : ℝ))).toLp (fun x' ↦ 8 * b ^ (3 / 2 : ℝ) * K x')
  have hκ_trans : ∀ x : EuclideanSpace ℝ (Fin 3),
      κ x = WithLp.toLp 2 (Pi.single i
        ((volume : Measure (EuclideanSpace ℝ (Fin 3))).translateLp 2 (-x) f₀)) := by
    intro x; ext k
    by_cases hki : k = i
    · subst hki
      simp only [Pi.single_eq_same]
      have h1 := hκ_self x
      have h2 := Measure.coeFn_translateLp
        (mu := (volume : Measure (EuclideanSpace ℝ (Fin 3)))) (p := 2) (-x) f₀
      have h3 : ⇑f₀ =ᵐ[volume] fun x' : EuclideanSpace ℝ (Fin 3) ↦ 8 * b ^ (3 / 2 : ℝ) * K x' :=
        (hK_lp.const_mul (8 * b ^ (3 / 2 : ℝ))).coeFn_toLp
      have h3' : (fun x' : EuclideanSpace ℝ (Fin 3) ↦ f₀ (x' + -x)) =ᵐ[volume]
          fun x' ↦ 8 * b ^ (3 / 2 : ℝ) * K (x' - x) := by
        have hmp := measurePreserving_add_right
          (volume : Measure (EuclideanSpace ℝ (Fin 3))) (-x)
        filter_upwards [hmp.quasiMeasurePreserving.ae h3] with x' hx'
        simpa [sub_eq_add_neg] using hx'
      filter_upwards [h1, h2, h3'] with x' hp1 hp2 hp3
      rw [hp1, hp2, Function.comp_apply, hp3, ← neg_sub x x', hK_neg (x - x')]
    · rw [hκ_other x k hki, PiLp.toLp_apply, Pi.single_eq_of_ne hki]
  have hκ_cont : Continuous κ := by
    rw [show κ = fun x : EuclideanSpace ℝ (Fin 3) ↦ WithLp.toLp 2 (Pi.single i
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).translateLp 2 (-x) f₀)) from
      funext hκ_trans]
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦ ?_)
    by_cases hki : k = i
    · subst hki; simp only [Pi.single_eq_same]
      exact (Measure.continuous_translateLp (by norm_num) f₀).comp continuous_neg
    · simp only [Pi.single_eq_of_ne hki]; exact continuous_const
  have hκ_norm : ∀ x : EuclideanSpace ℝ (Fin 3), ‖κ x‖ = ‖f₀‖ := fun x ↦ by
    rw [hκ_trans x, PiLp.norm_eq_of_L2]
    have hsum : (∑ k : Fin 3, ‖(Pi.single i
        ((volume : Measure (EuclideanSpace ℝ (Fin 3))).translateLp 2 (-x) f₀) :
          Fin 3 → Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) k‖ ^ 2) =
        ‖(volume : Measure (EuclideanSpace ℝ (Fin 3))).translateLp 2 (-x) f₀‖ ^ 2 := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [hki]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    rw [hsum, LinearIsometryEquiv.norm_map, Real.sqrt_sq (norm_nonneg f₀)]
  have hf_int : Integrable f volume := hf_cont.integrable_of_hasCompactSupport hfc
  have hint_bochner : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ f x • κ x) volume :=
    (hf_int.norm.const_mul ‖f₀‖).mono'
      (hf_cont.aestronglyMeasurable.smul hκ_cont.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x ↦ by
        rw [norm_smul, Real.norm_eq_abs, hκ_norm x, mul_comm])
  refine ext_inner_right ℝ fun h ↦ ?_
  rw [real_inner_comm h _, ← integral_inner hint_bochner h, inner_smul_left]
  simp_rw [real_inner_comm (f _ • κ _) h, inner_smul_left]
  have hinner_x : ∀ x : EuclideanSpace ℝ (Fin 3),
      inner ℝ (κ x) h = (8 * b ^ (3 / 2 : ℝ)) *
        ∫ x' : EuclideanSpace ℝ (Fin 3), K (x - x') * h i x' := by
    intro x
    rw [PiLp.inner_apply, Finset.sum_eq_single i]
    · rw [L2.inner_def]
      have hae : (fun x' : EuclideanSpace ℝ (Fin 3) ↦ inner ℝ (κ x i x') (h i x')) =ᵐ[volume]
          fun x' ↦ (8 * b ^ (3 / 2 : ℝ)) * (K (x - x') * h i x') := by
        filter_upwards [hκ_self x] with x' hp
        rw [hp, RCLike.inner_apply, starRingEnd_apply, star_trivial]; ring
      rw [integral_congr_ae hae, integral_const_mul]
    · intro k _ hki; rw [hκ_other x k hki, inner_zero_left]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  simp_rw [hinner_x]
  let G : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ := fun q ↦
    f q.1 * (K (q.1 - q.2) * h i q.2)
  have hG_meas : AEStronglyMeasurable G (volume.prod volume) := by
    have hK_m : AEStronglyMeasurable (fun q : EuclideanSpace ℝ (Fin 3) ×
        EuclideanSpace ℝ (Fin 3) ↦ K (q.1 - q.2)) (volume.prod volume) :=
      (hK_meas.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable
    have hh_m : AEStronglyMeasurable (fun q : EuclideanSpace ℝ (Fin 3) ×
        EuclideanSpace ℝ (Fin 3) ↦ h i q.2) (volume.prod volume) :=
      (Lp.aestronglyMeasurable (h i)).comp_snd
    exact (hf_cont.aestronglyMeasurable.comp_fst).mul (hK_m.mul hh_m)
  have hslice_lp : ∀ x : EuclideanSpace ℝ (Fin 3),
      MemLp (fun x' : EuclideanSpace ℝ (Fin 3) ↦ K (x - x')) 2 volume := by
    intro x
    have heq : (fun x' : EuclideanSpace ℝ (Fin 3) ↦ K (x - x')) = fun x' ↦ K (x' - x) := by
      ext x'; rw [← hK_neg, neg_sub]
    rw [heq]; exact hK_lp.comp_measurePreserving (measurePreserving_sub_right volume x)
  have hslice_int : ∀ x : EuclideanSpace ℝ (Fin 3),
      Integrable (fun x' : EuclideanSpace ℝ (Fin 3) ↦ K (x - x') * h i x') volume :=
    fun x ↦ memLp_one_iff_integrable.mp ((hslice_lp x).fun_mul (Lp.memLp (h i)))
  have hG_int : Integrable G (volume.prod volume) := by
    let g₀ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))) := hK_lp.toLp K
    refine (integrable_prod_iff hG_meas).mpr ⟨Filter.Eventually.of_forall fun x ↦
      (hslice_int x).const_mul (f x), ?_⟩
    refine (hf_int.norm.const_mul (‖g₀‖ * ‖h i‖)).mono'
      (hG_meas.norm.integral_prod_right') (Filter.Eventually.of_forall fun x ↦ ?_)
    have hcs : ∫ x' : EuclideanSpace ℝ (Fin 3), |K (x - x')| * |h i x'| ≤
        ‖g₀‖ * ‖h i‖ := by
      have hnorm := spatial_shift_norm_eq hK_lp hK_neg x (hslice_lp x)
      simpa only [hnorm] using integral_abs_mul_le_norm_mul_norm (hslice_lp x) (h i)
    have hpt : (∫ x' : EuclideanSpace ℝ (Fin 3), ‖G (x, x')‖) =
        |f x| * ∫ x' : EuclideanSpace ℝ (Fin 3), |K (x - x')| * |h i x'| := by
      have heq : (fun x' : EuclideanSpace ℝ (Fin 3) ↦ ‖G (x, x')‖) =
          fun x' ↦ |f x| * (|K (x - x')| * |h i x'|) := by
        ext x'; dsimp only [G]; rw [Real.norm_eq_abs, abs_mul, abs_mul]
      rw [heq, integral_const_mul]
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), hpt,
      Real.norm_eq_abs]
    calc |f x| * (∫ x', |K (x - x')| * |h i x'|)
        ≤ |f x| * (‖g₀‖ * ‖h i‖) := mul_le_mul_of_nonneg_left hcs (abs_nonneg _)
      _ = ‖g₀‖ * ‖h i‖ * |f x| := by ring
  have hswap : (∫ x : EuclideanSpace ℝ (Fin 3),
        f x * ∫ x' : EuclideanSpace ℝ (Fin 3), K (x - x') * h i x') =
      ∫ x' : EuclideanSpace ℝ (Fin 3), φ x' * h i x' := by
    have hlhs : (∫ x : EuclideanSpace ℝ (Fin 3),
          f x * ∫ x' : EuclideanSpace ℝ (Fin 3), K (x - x') * h i x') =
        ∫ q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3), G q := by
      rw [Measure.volume_eq_prod, integral_prod G hG_int]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ (integral_const_mul _ _).symm)
    rw [hlhs, Measure.volume_eq_prod, integral_prod_symm G hG_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x' ↦ ?_)
    have hfactor : (fun x : EuclideanSpace ℝ (Fin 3) ↦ G (x, x')) =
        fun x ↦ (K (x' - x) * f x) * h i x' := by
      ext x; dsimp only [G]; rw [← neg_sub x' x, hK_neg (x' - x)]; ring
    dsimp only
    rw [hfactor, integral_mul_const, hfund x']
  have hrhs : inner ℝ (spatialTestKernel i φ hφ_lp) h =
      ∫ x' : EuclideanSpace ℝ (Fin 3), φ x' * h i x' := by
    rw [PiLp.inner_apply, Finset.sum_eq_single i]
    · rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_spatialTestKernel_self i φ hφ_lp] with x' hp
      rw [hp, RCLike.inner_apply, starRingEnd_apply, star_trivial]; ring
    · intro k _ hki; simp [spatialTestKernel_apply, hki]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  simp only [starRingEnd_apply, star_trivial]
  have hpull : (∫ x : EuclideanSpace ℝ (Fin 3),
        f x * (8 * b ^ (3 / 2 : ℝ) * ∫ x' : EuclideanSpace ℝ (Fin 3), K (x - x') * h i x')) =
      (8 * b ^ (3 / 2 : ℝ)) * ∫ x : EuclideanSpace ℝ (Fin 3),
        f x * ∫ x' : EuclideanSpace ℝ (Fin 3), K (x - x') * h i x' := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
  rw [hpull, hswap, hrhs]

/-- Spatial weak SPDE identity for the unstructured Laplacian smoothing operator:
`∫ x, (1 - b² Δ) φ(x) • W(smoothedSpatialKernel b hb i x) = 8 b^{3/2} W(φ e_i)` in
`Lp ℝ 2 P`. -/
theorem smoothedDifferentialSpatial_weak_pde
    {Ω : Type*} [MeasurableSpace Ω] {V : SpatialNoiseH →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hV : ProbabilityTheory.IsIsonormalProcess V P) {b : ℝ} (hb : 0 < b) (i : Fin 3)
    {φ : EuclideanSpace ℝ (Fin 3) → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) :
    (∫ x : EuclideanSpace ℝ (Fin 3),
        laplacianSmoothingOp b φ x • hV.toL2Isometry (smoothedSpatialKernel b hb i x)) =
      (8 * b ^ (3 / 2 : ℝ)) •
        hV.toL2Isometry (spatialTestKernel i φ (hφ.continuous.memLp_of_hasCompactSupport hφc)) := by
  have hL_cont : Continuous (laplacianSmoothingOp b φ) := by
    rw [laplacianSmoothingOp_def]
    exact hφ.continuous.sub (continuous_const.mul hφ.continuous_laplacian)
  have hL_supp : HasCompactSupport (laplacianSmoothingOp b φ) := by
    rw [laplacianSmoothingOp_def]; exact hφc.sub hφc.laplacian.mul_left
  have hker := hilbert_weak_pde_spatial_kernel b i (measurable_screenedGreen b)
    (memLp_two_screenedGreen hb) (screenedGreen_neg b)
    (fun x k hki ↦ by simp [smoothedSpatialKernel_apply, hki])
    (fun x ↦ coeFn_smoothedSpatialKernel_self b hb i x)
    (hφ.continuous.memLp_of_hasCompactSupport hφc) hL_cont hL_supp
    (screenedGreen_fundamental_solution_weak hb hφ hφc)
  rw [← map_smul, ← hker, ← hV.toL2Isometry.integral_comp_comm]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  exact (map_smul hV.toL2Isometry _ _).symm

/-- Spatial weak SPDE identity for the structured factored Helmholtz operator:
`∫ x, (1 - b² ∂₂²)(1 - b² ∂₁²)(1 - b² ∂₀²) φ(x) • W(factoredSpatialKernel b hb i x) =`
`8 b^{3/2} W(φ e_i)` in `Lp ℝ 2 P`. -/
theorem factoredDifferentialSpatial_weak_pde
    {Ω : Type*} [MeasurableSpace Ω] {V : SpatialNoiseH →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hV : ProbabilityTheory.IsIsonormalProcess V P) {b : ℝ} (hb : 0 < b) (i : Fin 3)
    {φ : EuclideanSpace ℝ (Fin 3) → ℝ} (hφ : ContDiff ℝ 6 φ) (hφc : HasCompactSupport φ) :
    (∫ x : EuclideanSpace ℝ (Fin 3),
        factoredHelmholtzOp b φ x • hV.toL2Isometry (factoredSpatialKernel b hb i x)) =
      (8 * b ^ (3 / 2 : ℝ)) •
        hV.toL2Isometry (spatialTestKernel i φ (hφ.continuous.memLp_of_hasCompactSupport hφc)) := by
  let φ₀ := oneMinusSqDirDerivOp 0 b φ
  let φ₁ := oneMinusSqDirDerivOp 1 b φ₀
  have hφ₀_cd : ContDiff ℝ 4 φ₀ := contDiff_oneMinusSqDirDerivOp_local (n := 4) b hφ
  have hφ₀_supp : HasCompactSupport φ₀ :=
    hasCompactSupport_oneMinusSqDirDerivOp b hφc
  have hφ₁_cd : ContDiff ℝ 2 φ₁ := contDiff_oneMinusSqDirDerivOp_local (n := 2) b hφ₀_cd
  have hφ₁_supp : HasCompactSupport φ₁ :=
    hasCompactSupport_oneMinusSqDirDerivOp b hφ₀_supp
  have hL_eq : factoredHelmholtzOp b φ = oneMinusSqDirDerivOp 2 b φ₁ := factoredHelmholtzOp_def b φ
  have hL_cont : Continuous (factoredHelmholtzOp b φ) :=
    (hL_eq ▸ contDiff_oneMinusSqDirDerivOp_local (n := 0) b hφ₁_cd).continuous
  have hL_supp : HasCompactSupport (factoredHelmholtzOp b φ) :=
    hL_eq ▸ hasCompactSupport_oneMinusSqDirDerivOp b hφ₁_supp
  have hker := hilbert_weak_pde_spatial_kernel b i (continuous_factoredGreen b).measurable
    (memLp_two_factoredGreen hb) (factoredGreen_neg b)
    (fun x k hki ↦ by simp [factoredSpatialKernel_apply, hki])
    (fun x ↦ coeFn_factoredSpatialKernel_self b hb i x)
    (hφ.continuous.memLp_of_hasCompactSupport hφc) hL_cont hL_supp
    (factoredGreen_fundamental_solution_weak hb hφ hφc)
  rw [← map_smul, ← hker, ← hV.toL2Isometry.integral_comp_comm]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  exact (map_smul hV.toL2Isometry _ _).symm

private lemma prod_volume_isAddRightInvariant :
    (volume : Measure (EuclideanSpace ℝ (Fin 3) × ℝ)).IsAddRightInvariant := by
  rw [Measure.volume_eq_prod]
  infer_instance

private lemma spaceTime_shift_norm_eq
    {K : EuclideanSpace ℝ (Fin 3) → ℝ} (hK_lp : MemLp K 2 volume)
    (hK_neg : ∀ z, K (-z) = K z) (ψ : Lp ℝ 2 (volume : Measure ℝ))
    (x : EuclideanSpace ℝ (Fin 3))
    (hslice : MemLp (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ K (x - p.1) * ψ p.2) 2 volume) :
    ‖MemLp.toLp _ hslice‖ = ‖MemLp.toLp _ (memLp_two_spaceTimeProdFun hK_lp ψ)‖ := by
  rw [Lp.norm_def, Lp.norm_def,
    eLpNorm_congr_ae hslice.coeFn_toLp,
    eLpNorm_congr_ae (memLp_two_spaceTimeProdFun hK_lp ψ).coeFn_toLp]
  have hmp : MeasurePreserving
      (Prod.map (fun z : EuclideanSpace ℝ (Fin 3) ↦ z - x) (id : ℝ → ℝ)) volume volume := by
    rw [Measure.volume_eq_prod]
    exact (measurePreserving_sub_right volume x).prod (MeasurePreserving.id volume)
  have hcomp : (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ K (x - p.1) * ψ p.2) =
      (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ K p.1 * ψ p.2) ∘
        Prod.map (fun z : EuclideanSpace ℝ (Fin 3) ↦ z - x) id := by
    ext p
    dsimp only [Function.comp_apply, Prod.map, id_eq]
    rw [← hK_neg (p.1 - x), neg_sub]
  rw [hcomp, eLpNorm_comp_measurePreserving
    (memLp_two_spaceTimeProdFun hK_lp ψ).aestronglyMeasurable hmp]

private lemma hilbert_weak_pde_kernel_bochner {b : ℝ} (i : Fin 3)
    {K : EuclideanSpace ℝ (Fin 3) → ℝ} (hK_lp : MemLp K 2 volume)
    (hK_neg : ∀ z, K (-z) = K z)
    {κ : EuclideanSpace ℝ (Fin 3) → SpaceTimeNoiseH}
    (ψ : Lp ℝ 2 (volume : Measure ℝ))
    (hκ_other : ∀ x k, k ≠ i → κ x k = 0)
    (hκ_self : ∀ x, ⇑(κ x i) =ᵐ[volume]
      fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ 8 * b ^ (3 / 2 : ℝ) * K (x - p.1) * ψ p.2)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf_cont : Continuous f) (hfc : HasCompactSupport f) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ f x • κ x) volume := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have := prod_volume_isAddRightInvariant
  let f₀ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3) × ℝ)) :=
    (memLp_two_spaceTimeProdFun (hK_lp.const_mul (8 * b ^ (3 / 2 : ℝ))) ψ).toLp
      (fun p ↦ (8 * b ^ (3 / 2 : ℝ) * K p.1) * ψ p.2)
  have hκ_trans : ∀ x : EuclideanSpace ℝ (Fin 3),
      κ x = WithLp.toLp 2 (Pi.single i
        ((volume : Measure (EuclideanSpace ℝ (Fin 3) × ℝ)).translateLp 2 (-x, (0 : ℝ)) f₀)) := by
    intro x; ext k
    by_cases hki : k = i
    · subst hki
      simp only [Pi.single_eq_same]
      have h1 := hκ_self x
      have h2 := Measure.coeFn_translateLp (mu := (volume : Measure (EuclideanSpace ℝ (Fin 3) × ℝ)))
        (p := 2) (-x, (0 : ℝ)) f₀
      have h3 : ⇑f₀ =ᵐ[volume] fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
          (8 * b ^ (3 / 2 : ℝ) * K p.1) * ψ p.2 :=
        (memLp_two_spaceTimeProdFun (hK_lp.const_mul (8 * b ^ (3 / 2 : ℝ))) ψ).coeFn_toLp
      have h3' : (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ f₀ (p + (-x, (0 : ℝ)))) =ᵐ[volume]
          fun p ↦ (8 * b ^ (3 / 2 : ℝ) * K (p.1 - x)) * ψ p.2 := by
        have hmp := measurePreserving_add_right
          (volume : Measure (EuclideanSpace ℝ (Fin 3) × ℝ)) (-x, (0 : ℝ))
        filter_upwards [hmp.quasiMeasurePreserving.ae h3] with p hp
        simpa [sub_eq_add_neg] using hp
      filter_upwards [h1, h2, h3'] with p hp1 hp2 hp3
      rw [hp1, hp2, Function.comp_apply, hp3, ← neg_sub x p.1, hK_neg (x - p.1)]
    · rw [hκ_other x k hki, PiLp.toLp_apply, Pi.single_eq_of_ne hki]
  have hκ_cont : Continuous κ := by
    rw [show κ = fun x : EuclideanSpace ℝ (Fin 3) ↦ WithLp.toLp 2 (Pi.single i
      ((volume : Measure (EuclideanSpace ℝ (Fin 3) × ℝ)).translateLp 2 (-x, (0 : ℝ)) f₀)) from
      funext hκ_trans]
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦ ?_)
    by_cases hki : k = i
    · subst hki; simp only [Pi.single_eq_same]
      exact (Measure.continuous_translateLp (by norm_num) f₀).comp
        (continuous_neg.prodMk continuous_const)
    · simp only [Pi.single_eq_of_ne hki]; exact continuous_const
  have hκ_norm : ∀ x : EuclideanSpace ℝ (Fin 3), ‖κ x‖ = ‖f₀‖ := fun x ↦ by
    rw [hκ_trans x, PiLp.norm_eq_of_L2]
    have hsum : (∑ k : Fin 3, ‖(Pi.single i
        ((volume : Measure (EuclideanSpace ℝ (Fin 3) × ℝ)).translateLp 2 (-x, (0 : ℝ)) f₀) :
          Fin 3 → Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3) × ℝ))) k‖ ^ 2) =
        ‖(volume : Measure (EuclideanSpace ℝ (Fin 3) × ℝ)).translateLp 2 (-x, (0 : ℝ)) f₀‖ ^ 2 := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [hki]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    rw [hsum, LinearIsometryEquiv.norm_map, Real.sqrt_sq (norm_nonneg f₀)]
  have hf_int : Integrable f volume := hf_cont.integrable_of_hasCompactSupport hfc
  exact (hf_int.norm.const_mul ‖f₀‖).mono'
    (hf_cont.aestronglyMeasurable.smul hκ_cont.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ by
      rw [norm_smul, Real.norm_eq_abs, hκ_norm x, mul_comm])

private lemma hilbert_weak_pde_kernel_G_int (i : Fin 3)
    {K : EuclideanSpace ℝ (Fin 3) → ℝ} (hK_meas : Measurable K) (hK_lp : MemLp K 2 volume)
    (hK_neg : ∀ z, K (-z) = K z) (ψ : Lp ℝ 2 (volume : Measure ℝ))
    (h : SpaceTimeNoiseH) {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf_cont : Continuous f) (hfc : HasCompactSupport f) :
    Integrable (fun q : EuclideanSpace ℝ (Fin 3) × (EuclideanSpace ℝ (Fin 3) × ℝ) ↦
      f q.1 * ((K (q.1 - q.2.1) * ψ q.2.2) * h i q.2)) (volume.prod volume) := by
  let G : EuclideanSpace ℝ (Fin 3) × (EuclideanSpace ℝ (Fin 3) × ℝ) → ℝ := fun q ↦
    f q.1 * ((K (q.1 - q.2.1) * ψ q.2.2) * h i q.2)
  have hG_meas : AEStronglyMeasurable G (volume.prod volume) := by
    have hK_m : AEStronglyMeasurable (fun q : EuclideanSpace ℝ (Fin 3) ×
        (EuclideanSpace ℝ (Fin 3) × ℝ) ↦ K (q.1 - q.2.1)) (volume.prod volume) :=
      (hK_meas.comp (measurable_fst.sub (measurable_fst.comp measurable_snd))).aestronglyMeasurable
    have hψ_m : AEStronglyMeasurable (fun q : EuclideanSpace ℝ (Fin 3) ×
        (EuclideanSpace ℝ (Fin 3) × ℝ) ↦ ψ q.2.2) (volume.prod volume) :=
      ((Lp.aestronglyMeasurable ψ).comp_snd).comp_snd
    have hh_m : AEStronglyMeasurable (fun q : EuclideanSpace ℝ (Fin 3) ×
        (EuclideanSpace ℝ (Fin 3) × ℝ) ↦ h i q.2) (volume.prod volume) :=
      (Lp.aestronglyMeasurable (h i)).comp_snd
    exact (hf_cont.aestronglyMeasurable.comp_fst).mul ((hK_m.mul hψ_m).mul hh_m)
  have hslice_lp : ∀ x : EuclideanSpace ℝ (Fin 3),
      MemLp (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ K (x - p.1) * ψ p.2) 2 volume := by
    intro x
    have hKx : MemLp (fun z : EuclideanSpace ℝ (Fin 3) ↦ K (x - z)) 2 volume := by
      have heq : (fun z : EuclideanSpace ℝ (Fin 3) ↦ K (x - z)) = fun z ↦ K (z - x) := by
        ext z; rw [← hK_neg, neg_sub]
      rw [heq]; exact hK_lp.comp_measurePreserving (measurePreserving_sub_right volume x)
    exact memLp_two_spaceTimeProdFun hKx ψ
  have hslice_int : ∀ x : EuclideanSpace ℝ (Fin 3),
      Integrable (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ (K (x - p.1) * ψ p.2) * h i p) volume :=
    fun x ↦ memLp_one_iff_integrable.mp ((hslice_lp x).fun_mul (Lp.memLp (h i)))
  let g₀ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3) × ℝ)) :=
    (memLp_two_spaceTimeProdFun hK_lp ψ).toLp (fun p ↦ K p.1 * ψ p.2)
  have hf_int : Integrable f volume := hf_cont.integrable_of_hasCompactSupport hfc
  refine (integrable_prod_iff hG_meas).mpr ⟨Filter.Eventually.of_forall fun x ↦
    (hslice_int x).const_mul (f x), ?_⟩
  refine (hf_int.norm.const_mul (‖g₀‖ * ‖h i‖)).mono'
    (hG_meas.norm.integral_prod_right') (Filter.Eventually.of_forall fun x ↦ ?_)
  have hcs : ∫ p : EuclideanSpace ℝ (Fin 3) × ℝ, |K (x - p.1) * ψ p.2| * |h i p| ≤
      ‖g₀‖ * ‖h i‖ := by
    have hnorm := spaceTime_shift_norm_eq hK_lp hK_neg ψ x (hslice_lp x)
    simpa only [hnorm] using integral_abs_mul_le_norm_mul_norm (hslice_lp x) (h i)
  have hpt : (∫ p : EuclideanSpace ℝ (Fin 3) × ℝ, ‖G (x, p)‖) =
      |f x| * ∫ p : EuclideanSpace ℝ (Fin 3) × ℝ, |K (x - p.1) * ψ p.2| * |h i p| := by
    have heq : (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ ‖G (x, p)‖) =
        fun p ↦ |f x| * (|K (x - p.1) * ψ p.2| * |h i p|) := by
      ext p; dsimp only [G]; rw [Real.norm_eq_abs, abs_mul, abs_mul]
    rw [heq, integral_const_mul]
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), hpt,
    Real.norm_eq_abs]
  calc |f x| * (∫ p, |K (x - p.1) * ψ p.2| * |h i p|)
      ≤ |f x| * (‖g₀‖ * ‖h i‖) := mul_le_mul_of_nonneg_left hcs (abs_nonneg _)
    _ = ‖g₀‖ * ‖h i‖ * |f x| := by ring

private lemma hilbert_weak_pde_kernel {b : ℝ} (i : Fin 3)
    {K : EuclideanSpace ℝ (Fin 3) → ℝ} (hK_meas : Measurable K) (hK_lp : MemLp K 2 volume)
    (hK_neg : ∀ z, K (-z) = K z)
    {κ : EuclideanSpace ℝ (Fin 3) → SpaceTimeNoiseH}
    (ψ : Lp ℝ 2 (volume : Measure ℝ))
    (hκ_other : ∀ x k, k ≠ i → κ x k = 0)
    (hκ_self : ∀ x, ⇑(κ x i) =ᵐ[volume]
      fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ 8 * b ^ (3 / 2 : ℝ) * K (x - p.1) * ψ p.2)
    {φ f : EuclideanSpace ℝ (Fin 3) → ℝ} (hφ_lp : MemLp φ 2 volume)
    (hf_cont : Continuous f) (hfc : HasCompactSupport f)
    (hfund : ∀ y, ∫ x, K (y - x) * f x = φ y) :
    (∫ x : EuclideanSpace ℝ (Fin 3), f x • κ x) =
      (8 * b ^ (3 / 2 : ℝ)) • spaceTimeTestKernel i φ hφ_lp ψ := by
  have hint_bochner := hilbert_weak_pde_kernel_bochner i hK_lp hK_neg ψ hκ_other hκ_self
    hf_cont hfc
  refine ext_inner_right ℝ fun h ↦ ?_
  rw [real_inner_comm h _, ← integral_inner hint_bochner h, inner_smul_left]
  simp_rw [real_inner_comm (f _ • κ _) h, inner_smul_left]
  have hinner_x : ∀ x : EuclideanSpace ℝ (Fin 3),
      inner ℝ (κ x) h = (8 * b ^ (3 / 2 : ℝ)) *
        ∫ p : EuclideanSpace ℝ (Fin 3) × ℝ, (K (x - p.1) * ψ p.2) * h i p := by
    intro x
    rw [PiLp.inner_apply, Finset.sum_eq_single i]
    · rw [L2.inner_def]
      have hae : (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ inner ℝ (κ x i p) (h i p)) =ᵐ[volume]
          fun p ↦ (8 * b ^ (3 / 2 : ℝ)) * ((K (x - p.1) * ψ p.2) * h i p) := by
        filter_upwards [hκ_self x] with p hp
        rw [hp, RCLike.inner_apply, starRingEnd_apply, star_trivial]; ring
      rw [integral_congr_ae hae, integral_const_mul]
    · intro k _ hki; rw [hκ_other x k hki, inner_zero_left]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  simp_rw [hinner_x]
  let G : EuclideanSpace ℝ (Fin 3) × (EuclideanSpace ℝ (Fin 3) × ℝ) → ℝ := fun q ↦
    f q.1 * ((K (q.1 - q.2.1) * ψ q.2.2) * h i q.2)
  have hG_int : Integrable G (volume.prod volume) :=
    hilbert_weak_pde_kernel_G_int i hK_meas hK_lp hK_neg ψ h hf_cont hfc
  have hswap : (∫ x : EuclideanSpace ℝ (Fin 3),
        f x * ∫ p : EuclideanSpace ℝ (Fin 3) × ℝ, (K (x - p.1) * ψ p.2) * h i p) =
      ∫ p : EuclideanSpace ℝ (Fin 3) × ℝ, (φ p.1 * ψ p.2) * h i p := by
    have hlhs : (∫ x : EuclideanSpace ℝ (Fin 3),
          f x * ∫ p : EuclideanSpace ℝ (Fin 3) × ℝ, (K (x - p.1) * ψ p.2) * h i p) =
        ∫ q : EuclideanSpace ℝ (Fin 3) × (EuclideanSpace ℝ (Fin 3) × ℝ), G q := by
      rw [Measure.volume_eq_prod (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3) × ℝ),
        integral_prod G hG_int]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ (integral_const_mul _ _).symm)
    rw [hlhs, Measure.volume_eq_prod (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3) × ℝ),
      integral_prod_symm G hG_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    have hfactor : (fun x : EuclideanSpace ℝ (Fin 3) ↦ G (x, p)) =
        fun x ↦ (K (p.1 - x) * f x) * (ψ p.2 * h i p) := by
      ext x; dsimp only [G]; rw [← neg_sub p.1 x, hK_neg (p.1 - x)]; ring
    dsimp only
    rw [hfactor, integral_mul_const, hfund p.1]; ring
  have hrhs : inner ℝ (spaceTimeTestKernel i φ hφ_lp ψ) h =
      ∫ p : EuclideanSpace ℝ (Fin 3) × ℝ, (φ p.1 * ψ p.2) * h i p := by
    rw [PiLp.inner_apply, Finset.sum_eq_single i]
    · rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_spaceTimeTestKernel_self i φ hφ_lp ψ] with p hp
      rw [hp, RCLike.inner_apply, starRingEnd_apply, star_trivial]; ring
    · intro k _ hki; simp [spaceTimeTestKernel_apply, hki]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  simp only [starRingEnd_apply, star_trivial]
  have hpull : (∫ x : EuclideanSpace ℝ (Fin 3),
        f x * (8 * b ^ (3 / 2 : ℝ) *
          ∫ p : EuclideanSpace ℝ (Fin 3) × ℝ, (K (x - p.1) * ψ p.2) * h i p)) =
      (8 * b ^ (3 / 2 : ℝ)) * ∫ x : EuclideanSpace ℝ (Fin 3),
        f x * ∫ p : EuclideanSpace ℝ (Fin 3) × ℝ, (K (x - p.1) * ψ p.2) * h i p := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
  rw [hpull, hswap, hrhs]

/-- Weak SPDE identity for the unstructured Laplacian smoothing operator:
`∫ x, (1 - b² Δ) φ(x) • W(smoothedTimeTestKernel b hb i x ψ) = 8 b^{3/2} W(φ ⊗ ψ e_i)`
in `Lp ℝ 2 P`. -/
theorem smoothedDifferential_weak_pde
    {Ω : Type*} [MeasurableSpace Ω] {V : SpaceTimeNoiseH →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hV : ProbabilityTheory.IsIsonormalProcess V P) {b : ℝ} (hb : 0 < b) (i : Fin 3)
    {φ : EuclideanSpace ℝ (Fin 3) → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    (ψ : Lp ℝ 2 (volume : Measure ℝ)) :
    (∫ x : EuclideanSpace ℝ (Fin 3),
        laplacianSmoothingOp b φ x • hV.toL2Isometry (smoothedTimeTestKernel b hb i x ψ)) =
      (8 * b ^ (3 / 2 : ℝ)) •
        hV.toL2Isometry (spaceTimeTestKernel i φ (hφ.continuous.memLp_of_hasCompactSupport hφc) ψ)
          := by
  have hL_cont : Continuous (laplacianSmoothingOp b φ) := by
    rw [laplacianSmoothingOp_def]
    exact hφ.continuous.sub (continuous_const.mul hφ.continuous_laplacian)
  have hL_supp : HasCompactSupport (laplacianSmoothingOp b φ) := by
    rw [laplacianSmoothingOp_def]; exact hφc.sub hφc.laplacian.mul_left
  have hker := hilbert_weak_pde_kernel i (measurable_screenedGreen b)
    (memLp_two_screenedGreen hb) (screenedGreen_neg b) ψ
    (fun x k hki ↦ by simp [smoothedTimeTestKernel_apply, hki])
    (fun x ↦ coeFn_smoothedTimeTestKernel_self b hb i x ψ)
    (hφ.continuous.memLp_of_hasCompactSupport hφc) hL_cont hL_supp
    (screenedGreen_fundamental_solution_weak hb hφ hφc)
  rw [← map_smul, ← hker, ← hV.toL2Isometry.integral_comp_comm]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  exact (map_smul hV.toL2Isometry _ _).symm

/-- Weak SPDE identity for the structured factored Helmholtz operator:
`∫ x, (1 - b² ∂₂²)(1 - b² ∂₁²)(1 - b² ∂₀²) φ(x) • W(factoredTimeTestKernel b hb i x ψ) =`
`8 b^{3/2} W(φ ⊗ ψ e_i)` in `Lp ℝ 2 P`. -/
theorem factoredDifferential_weak_pde
    {Ω : Type*} [MeasurableSpace Ω] {V : SpaceTimeNoiseH →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hV : ProbabilityTheory.IsIsonormalProcess V P) {b : ℝ} (hb : 0 < b) (i : Fin 3)
    {φ : EuclideanSpace ℝ (Fin 3) → ℝ} (hφ : ContDiff ℝ 6 φ) (hφc : HasCompactSupport φ)
    (ψ : Lp ℝ 2 (volume : Measure ℝ)) :
    (∫ x : EuclideanSpace ℝ (Fin 3),
        factoredHelmholtzOp b φ x • hV.toL2Isometry (factoredTimeTestKernel b hb i x ψ)) =
      (8 * b ^ (3 / 2 : ℝ)) •
        hV.toL2Isometry (spaceTimeTestKernel i φ (hφ.continuous.memLp_of_hasCompactSupport hφc) ψ)
          := by
  let φ₀ := oneMinusSqDirDerivOp 0 b φ
  let φ₁ := oneMinusSqDirDerivOp 1 b φ₀
  have hφ₀_cd : ContDiff ℝ 4 φ₀ := contDiff_oneMinusSqDirDerivOp_local (n := 4) b hφ
  have hφ₀_supp : HasCompactSupport φ₀ :=
    hasCompactSupport_oneMinusSqDirDerivOp b hφc
  have hφ₁_cd : ContDiff ℝ 2 φ₁ := contDiff_oneMinusSqDirDerivOp_local (n := 2) b hφ₀_cd
  have hφ₁_supp : HasCompactSupport φ₁ :=
    hasCompactSupport_oneMinusSqDirDerivOp b hφ₀_supp
  have hL_eq : factoredHelmholtzOp b φ = oneMinusSqDirDerivOp 2 b φ₁ := factoredHelmholtzOp_def b φ
  have hL_cont : Continuous (factoredHelmholtzOp b φ) :=
    (hL_eq ▸ contDiff_oneMinusSqDirDerivOp_local (n := 0) b hφ₁_cd).continuous
  have hL_supp : HasCompactSupport (factoredHelmholtzOp b φ) :=
    hL_eq ▸ hasCompactSupport_oneMinusSqDirDerivOp b hφ₁_supp
  have hker := hilbert_weak_pde_kernel i (continuous_factoredGreen b).measurable
    (memLp_two_factoredGreen hb) (factoredGreen_neg b) ψ
    (fun x k hki ↦ by simp [factoredTimeTestKernel_apply, hki])
    (fun x ↦ coeFn_factoredTimeTestKernel_self b hb i x ψ)
    (hφ.continuous.memLp_of_hasCompactSupport hφc) hL_cont hL_supp
    (factoredGreen_fundamental_solution_weak hb hφ hφc)
  rw [← map_smul, ← hker, ← hV.toL2Isometry.integral_comp_comm]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  exact (map_smul hV.toL2Isometry _ _).symm

end WeakSPDE

end Papers.arxiv_2508_17958

end
