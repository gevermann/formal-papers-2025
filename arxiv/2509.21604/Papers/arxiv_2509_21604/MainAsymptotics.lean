module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Elokhin, "Asymptotics for a class of
   singular integrals of quotients with highly degenerate denominators", arXiv:2509.21604 (v1),
   https://arxiv.org/abs/2509.21604. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2509_21604/README.md.
-/

public import Papers.arxiv_2509_21604.HypersurfaceChartBridge

import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Isometry

/-!
# Global Asymptotics: Theorem 1.1, `I^B_\nu`, and Fixed-`\Omega` Remark 1.2

Global asymptotic results for Alexey Elokhin, *Asymptotics for a class of singular integrals of
quotients with highly degenerate denominators* (`arXiv:2509.21604v1`), Sections 1.1–1.3:

* `Papers.arxiv_2509_21604.integrable_asymptoticIntegrand`: global integrability of
  `F / \|d\Omega\|_g` on the regular zero hypersurface `\Sigma_0`.
* `Papers.arxiv_2509_21604.remark_1_2_uniform_F`: fixed-`\Omega` special case of Remark 1.2 for
  a parameter family `F : K → M → ℝ` whose local `C^2` chart derivatives are uniformly bounded.
* `Papers.arxiv_2509_21604.theorem_1_1`: global asymptotic expansion (`\label{th_main}`,
  `\eqref{statement}`) for `I_\nu` on a closed Riemannian manifold.
* `Papers.arxiv_2509_21604.singularIntegralB_asymptotic`: asymptotic expansion for `I^B_\nu`.

## Source correspondence

* Section 1.1–1.3 (`\label{int_study}`, `\eqref{statement}`, Remark 1.2):
  `integrals_en_7_.tex` lines 53–169.
-/

public section

open Bundle Filter MeasureTheory Metric Module Riemannian.Tensor Set TauCeti
open scoped ContDiff ENNReal InnerProductSpace Manifold Matrix NNReal Topology

noncomputable section

namespace Papers.arxiv_2509_21604

section PartitionAndDerivativeHelpers

private lemma smoothBumpFunction_contMDiff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 5 M]
    {c : M} (f : SmoothBumpFunction I c) :
    ContMDiff I 𝓘(ℝ) 5 (f : M → ℝ) := by
  refine contMDiff_of_tsupport fun x hx ↦ ?_
  have hx_src : x ∈ (chartAt H c).source := f.tsupport_subset_chartAt_source hx
  refine ContMDiffAt.congr_of_eventuallyEq ?_ <|
    f.eqOn_source.eventuallyEq_of_mem ((chartAt H c).open_source.mem_nhds hx_src)
  exact f.contDiffAt.contMDiffAt.comp x
    (contMDiffAt_extChartAt' (I := I) (x := c) (n := 5) hx_src)

/-- Existence of a finite `C^5` partition of unity subordinate to an open neighborhood family on a
compact `C^5` manifold. -/
theorem exists_c5_partition_of_unity
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
    [IsManifold I 5 M]
    (U : M → Set M) (hU : ∀ x : M, U x ∈ 𝓝 x) :
    ∃ (n : ℕ) (c : Fin n → M) (ρ : Fin n → M → ℝ),
      (∀ i : Fin n, ContMDiff I 𝓘(ℝ) 5 (ρ i)) ∧
      (∀ i : Fin n, tsupport (ρ i) ⊆ U (c i)) ∧
      (∀ x : M, ∑ i : Fin n, ρ i x = 1) := by
  classical
  obtain ⟨ι, hfin, f, hf_sub⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set M)).exists_smoothBumpCovering_isSubordinate
      (I := I) fun x _ ↦ hU x
  let _ : Fintype ι := hfin
  have hf5 : ∀ i : ι, ContMDiff I 𝓘(ℝ) 5 (f i : M → ℝ) :=
    fun i ↦ smoothBumpFunction_contMDiff (f i)
  let bc : BumpCovering ι M Set.univ :=
    { toFun := fun i ↦ ⟨f i, (hf5 i).continuous⟩
      locallyFinite' := f.locallyFinite
      nonneg' := fun i _ ↦ (f i).nonneg
      le_one' := fun i _ ↦ (f i).le_one
      eventuallyEq_one' := f.eventuallyEq_one' }
  let pou := bc.toPartitionOfUnity
  have hpou5 : ∀ i : ι, ContMDiff I 𝓘(ℝ) 5 (pou i) := fun i x ↦ by
    obtain ⟨t, ht_ev⟩ := bc.exists_finset_toPartitionOfUnity_eventuallyEq i x
    have hprod_cd : ∀ s : Finset ι,
        ContMDiffAt I 𝓘(ℝ) 5 (fun y ↦ ∏ j ∈ s, (1 - (f j y : ℝ))) x := by
      intro s
      induction s using Finset.induction with
      | empty => simpa using contMDiffAt_const
      | @insert j s hj ih =>
          have heq : (fun y ↦ ∏ k ∈ insert j s, (1 - (f k y : ℝ))) =
              fun y ↦ (1 - (f j y : ℝ)) * ∏ k ∈ s, (1 - (f k y : ℝ)) :=
            funext fun y ↦ Finset.prod_insert hj
          exact heq ▸ (contMDiffAt_const.sub (hf5 j x)).mul ih
    let s₀ : Finset ι := t.filter (fun j ↦ WellOrderingRel j i)
    refine ((hf5 i x).mul (hprod_cd s₀)).congr_of_eventuallyEq ?_
    filter_upwards [ht_ev] with y hy
    change pou i y = (f i y : ℝ) * ∏ j ∈ s₀, (1 - (f j y : ℝ))
    exact hy.trans (by simp [bc, s₀]; rfl)
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  refine ⟨Fintype.card ι, f.c ∘ e.symm, fun k x ↦ pou (e.symm k) x,
    fun k ↦ hpou5 (e.symm k),
    fun k ↦ (closure_mono (bc.support_toPartitionOfUnity_subset (e.symm k))).trans (hf_sub _),
    fun x ↦ ?_⟩
  rw [Equiv.sum_comp e.symm (fun i ↦ pou i x)]
  simpa [pou] using pou.sum_finsupport' (mem_univ x) (Finset.subset_univ _)

private lemma norm_fderiv_two_mul_le
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {u w : X → ℝ} {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    {s : Set X} (hs : IsOpen s) (hu : ContDiffOn ℝ 2 u s) (hw : ContDiffOn ℝ 2 w s)
    {z : X} (hz : z ∈ s)
    (hu_bd : ‖u z‖ ≤ M₁ ∧ ‖fderiv ℝ u z‖ ≤ M₁ ∧ ‖fderiv ℝ (fderiv ℝ u) z‖ ≤ M₁)
    (hw_bd : ‖w z‖ ≤ M₂ ∧ ‖fderiv ℝ w z‖ ≤ M₂ ∧ ‖fderiv ℝ (fderiv ℝ w) z‖ ≤ M₂) :
    ‖(u * w) z‖ ≤ M₁ * M₂ ∧ ‖fderiv ℝ (u * w) z‖ ≤ 2 * M₁ * M₂ ∧
      ‖fderiv ℝ (fderiv ℝ (u * w)) z‖ ≤ 4 * M₁ * M₂ := by
  have h_nhds : s ∈ 𝓝 z := hs.mem_nhds hz
  have hu_at := hu.contDiffAt h_nhds
  have hw_at := hw.contDiffAt h_nhds
  have h0 : ‖(u * w) z‖ ≤ M₁ * M₂ :=
    (norm_mul (u z) (w z)).trans_le (mul_le_mul hu_bd.1 hw_bd.1 (norm_nonneg _) hM₁)
  have hfd_ev : fderiv ℝ (u * w) =ᶠ[𝓝 z] u • fderiv ℝ w + w • fderiv ℝ u := by
    filter_upwards [h_nhds] with y hy
    have hys := hs.mem_nhds hy
    exact (((hu.contDiffAt hys).differentiableAt (by decide)).hasFDerivAt.mul
      ((hw.contDiffAt hys).differentiableAt (by decide)).hasFDerivAt).fderiv
  have h1 : ‖fderiv ℝ (u * w) z‖ ≤ 2 * M₁ * M₂ := by
    rw [hfd_ev.eq_of_nhds]
    change ‖u z • fderiv ℝ w z + w z • fderiv ℝ u z‖ ≤ 2 * M₁ * M₂
    have htri : ‖u z • fderiv ℝ w z + w z • fderiv ℝ u z‖ ≤
        ‖u z‖ * ‖fderiv ℝ w z‖ + ‖w z‖ * ‖fderiv ℝ u z‖ :=
      (norm_add_le _ _).trans_eq (by rw [norm_smul, norm_smul])
    have ha := mul_le_mul hu_bd.1 hw_bd.2.1 (norm_nonneg _) hM₁
    have hb := mul_le_mul hw_bd.1 hu_bd.2.1 (norm_nonneg _) hM₂
    linarith
  have hu'_fd := ((hu_at.fderiv_right (by norm_cast : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt
    one_ne_zero).hasFDerivAt
  have hw'_fd := ((hw_at.fderiv_right (by norm_cast : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt
    one_ne_zero).hasFDerivAt
  have hprod_fd := ((hu_at.differentiableAt (by decide)).hasFDerivAt.smul hw'_fd).add
    ((hw_at.differentiableAt (by decide)).hasFDerivAt.smul hu'_fd)
  have hsmulR : ∀ L₁ L₂ : X →L[ℝ] ℝ, ‖L₁.smulRight L₂‖ ≤ ‖L₁‖ * ‖L₂‖ := fun L₁ L₂ ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ by
      rw [ContinuousLinearMap.smulRight_apply, norm_smul]
      nlinarith [L₁.le_opNorm x, norm_nonneg L₂]
  have h2 : ‖fderiv ℝ (fderiv ℝ (u * w)) z‖ ≤ 4 * M₁ * M₂ := by
    rw [hfd_ev.fderiv_eq, hprod_fd.fderiv]
    have htri := (norm_add_le _ _).trans (add_le_add
      (norm_add_le (u z • fderiv ℝ (fderiv ℝ w) z) ((fderiv ℝ u z).smulRight (fderiv ℝ w z)))
      (norm_add_le (w z • fderiv ℝ (fderiv ℝ u) z) ((fderiv ℝ w z).smulRight (fderiv ℝ u z))))
    rw [norm_smul, norm_smul] at htri
    have ha := mul_le_mul hu_bd.1 hw_bd.2.2 (norm_nonneg _) hM₁
    have hb := (hsmulR (fderiv ℝ u z) (fderiv ℝ w z)).trans
      (mul_le_mul hu_bd.2.1 hw_bd.2.1 (norm_nonneg _) hM₁)
    have hc := mul_le_mul hw_bd.1 hu_bd.2.2 (norm_nonneg _) hM₂
    have hd := (hsmulR (fderiv ℝ w z) (fderiv ℝ u z)).trans
      (mul_le_mul hw_bd.2.1 hu_bd.2.1 (norm_nonneg _) hM₂)
    linarith
  exact ⟨h0, h1, h2⟩

end PartitionAndDerivativeHelpers

section GlobalAsymptotics

private lemma isLocallyFiniteMeasure_euclideanHypersurface
    {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} (hD_open : IsOpen D)
    {Ω_loc : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ_loc : ContDiff ℝ 5 Ω_loc) :
    let _ := euclideanHypersurfaceChartedSpace hD_open hΩ_loc
    let _ : MeasurableSpace (regularZeroEuclidean D Ω_loc) := borel _
    IsLocallyFiniteMeasure (euclideanHypersurfaceMeasure hD_open hΩ_loc) := by
  let _ := euclideanHypersurfaceChartedSpace hD_open hΩ_loc
  have _ : IsManifold 𝓘(ℝ, Fin (d - 1) → ℝ) 1 (regularZeroEuclidean D Ω_loc) :=
    (isManifold_regularZeroEuclidean hD_open hΩ_loc).of_le (by norm_cast)
  let _ : MeasurableSpace (regularZeroEuclidean D Ω_loc) := borel _
  have _ : BorelSpace (regularZeroEuclidean D Ω_loc) := ⟨rfl⟩
  let _ : RiemannianBundle
      (fun y : regularZeroEuclidean D Ω_loc ↦ TangentSpace 𝓘(ℝ, Fin (d - 1) → ℝ) y) :=
    ⟨(euclideanHypersurfaceMetric hD_open hΩ_loc).toRiemannianMetric⟩
  have h2 : IsContMDiffRiemannianBundle 𝓘(ℝ, Fin (d - 1) → ℝ) 2 (Fin (d - 1) → ℝ)
      (fun y : regularZeroEuclidean D Ω_loc ↦ TangentSpace 𝓘(ℝ, Fin (d - 1) → ℝ) y) :=
    ⟨fun y ↦ (euclideanHypersurfaceMetric hD_open hΩ_loc).inner y,
      (euclideanHypersurfaceMetric hD_open hΩ_loc).contMDiff, fun _ _ _ ↦ rfl⟩
  have _ : IsContinuousRiemannianBundle (Fin (d - 1) → ℝ)
      (fun y : regularZeroEuclidean D Ω_loc ↦ TangentSpace 𝓘(ℝ, Fin (d - 1) → ℝ) y) :=
    (h2.of_le zero_le_two).toIsContinuousRiemannianBundle
  rw [euclideanHypersurfaceMeasure_eq_riemannianVolume hD_open hΩ_loc]
  exact TauCeti.isLocallyFiniteMeasure_riemannianVolume

private lemma localChart_critical_integrable_over_chart
    {d : ℕ} (hd1 : 1 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_open : IsOpen D) (hD_bdd : Bornology.IsBounded D)
    (hD_unit : ∀ x ∈ D, ‖x‖ < 1)
    {Ω_loc F_g : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ_loc : ContDiff ℝ 5 Ω_loc)
    (hFg : ContDiff ℝ 2 F_g)
    {r₀ : ℝ} (hr₀_pos : 0 < r₀) (hr₀_half : r₀ ≤ 1 / 2)
    (hK_sub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (r₀ / 4) ⊆ D)
    (hsupp : tsupport F_g ⊆ Metric.closedBall 0 (r₀ / 4))
    {q c_low c_up : ℝ} (hq : 1 ≤ q) (hc_low : 0 < c_low) (hc_up : 0 < c_up)
    (hdq : 4 * q ≤ (d : ℝ))
    (hgrad_lower : ∀ x ∈ D, c_low * ‖x‖ ^ q ≤ ‖gradient Ω_loc x‖)
    (hgrad_upper : ∀ x ∈ D, ‖gradient Ω_loc x‖ ≤ c_up * ‖x‖) :
    let _ := euclideanHypersurfaceChartedSpace hD_open hΩ_loc
    let _ : MeasurableSpace (regularZeroEuclidean D Ω_loc) := borel _
    Integrable (fun y : regularZeroEuclidean D Ω_loc ↦ F_g y.1 / ‖normalVec Ω_loc y.1‖)
      (euclideanHypersurfaceMeasure hD_open hΩ_loc) := by
  let _ := euclideanHypersurfaceChartedSpace hD_open hΩ_loc
  let _ : MeasurableSpace (regularZeroEuclidean D Ω_loc) := borel _
  have _ : BorelSpace (regularZeroEuclidean D Ω_loc) := ⟨rfl⟩
  let μ_S := euclideanHypersurfaceMeasure hD_open hΩ_loc
  let K : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 (r₀ / 4)
  have hK_comp : IsCompact K := isCompact_closedBall 0 (r₀ / 4)
  obtain ⟨M_F_raw, hM_F_raw⟩ := hK_comp.exists_bound_of_continuousOn hFg.continuous.continuousOn
  let M_F : ℝ := max M_F_raw 1
  have hM_F_pos : 0 < M_F := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hF_bd : ∀ x, |F_g x| ≤ M_F := fun x ↦ by
    by_cases hxK : x ∈ K
    · exact le_trans (hM_F_raw x hxK) (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hxK (hsupp h), abs_zero]; exact hM_F_pos.le
  obtain ⟨C₁, hC₁_pos, hinter⟩ := lintegral_regularZeroEuclidean_inter_ball_le
    hD_open hD_bdd hD_unit hΩ_loc hd1 hq hc_low hc_up hgrad_lower hgrad_upper hK_comp hK_sub
    (p := q) (by linarith only [hq, hdq])
  have hcont : Continuous (fun y : regularZeroEuclidean D Ω_loc ↦
      F_g y.1 / ‖normalVec Ω_loc y.1‖) :=
    (hFg.continuous.comp continuous_subtype_val).div
      (continuous_norm.comp ((continuous_normalVec hΩ_loc).comp continuous_subtype_val))
      fun y ↦ norm_ne_zero_iff.mpr y.2.2.2
  refine ⟨hcont.aestronglyMeasurable, ?_⟩
  let S_half : Set (regularZeroEuclidean D Ω_loc) := {y | y.1 ∈ K ∩ Metric.ball 0 (1 / 2)}
  have hS_half_meas : MeasurableSet S_half :=
    (hK_comp.isClosed.measurableSet.inter measurableSet_ball).preimage
      continuous_subtype_val.measurable
  have hK_sub_ball : K ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2) :=
    Metric.closedBall_subset_ball (by linarith)
  calc ∫⁻ y : regularZeroEuclidean D Ω_loc, ‖F_g y.1 / ‖normalVec Ω_loc y.1‖‖₊ ∂μ_S
      = ∫⁻ y in S_half, ‖F_g y.1 / ‖normalVec Ω_loc y.1‖‖₊ ∂μ_S := by
        symm
        refine setLIntegral_eq_of_support_subset fun y hy ↦ ?_
        by_contra hnot; apply hy
        have hyK : y.1 ∉ K := fun hyK ↦ hnot ⟨hyK, hK_sub_ball hyK⟩
        simp [image_eq_zero_of_notMem_tsupport fun h ↦ hyK (hsupp h)]
    _ ≤ ∫⁻ y in S_half, ENNReal.ofReal ((M_F * c_low⁻¹) * ‖y.1‖ ^ (-q)) ∂μ_S := by
        refine setLIntegral_mono' hS_half_meas fun y _ ↦ ?_
        have hen : (‖F_g y.1 / ‖normalVec Ω_loc y.1‖‖₊ : ℝ≥0∞) =
            ENNReal.ofReal |F_g y.1 / ‖normalVec Ω_loc y.1‖| := by
          rw [← Real.eNorm_eq_ofReal_abs]; rfl
        rw [hen]
        refine ENNReal.ofReal_le_ofReal ?_
        have hy_pos : 0 < ‖y.1‖ := norm_pos_iff.mpr fun h0 ↦
          y.2.2.2 (norm_le_zero_iff.mp ((hgrad_upper y.1 y.2.1).trans_eq (by simp [h0])))
        have hnorm_pos : 0 < ‖normalVec Ω_loc y.1‖ := by
          rw [normalVec_def]; exact norm_pos_iff.mpr y.2.2.2
        rw [abs_div, abs_of_pos hnorm_pos, Real.rpow_neg hy_pos.le]
        exact (div_le_div₀ hM_F_pos.le (hF_bd y.1) (by positivity)
          (hgrad_lower y.1 y.2.1)).trans_eq (by ring)
    _ = ENNReal.ofReal (M_F * c_low⁻¹) *
          ∫⁻ y in S_half, ENNReal.ofReal (‖y.1‖ ^ (-q)) ∂μ_S := by
        simp_rw [ENNReal.ofReal_mul (by positivity : 0 ≤ M_F * c_low⁻¹)]
        exact lintegral_const_mul _
          ((measurable_norm.comp continuous_subtype_val.measurable).pow_const _).ennreal_ofReal
    _ ≤ ENNReal.ofReal (M_F * c_low⁻¹) *
          ENNReal.ofReal (C₁ * (1 / 2 : ℝ) ^ ((d : ℝ) - q - q)) :=
        mul_le_mul_of_nonneg_left (hinter (1 / 2) ⟨by norm_num, le_rfl⟩) bot_le
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

private lemma localChart_noncritical_integrable_over_chart
    {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} (hD_open : IsOpen D)
    {Ω_loc F_g : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ_loc : ContDiff ℝ 5 Ω_loc)
    (hFg : ContDiff ℝ 2 F_g)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK_comp : IsCompact K) (hK_sub : K ⊆ D)
    (hsupp : tsupport F_g ⊆ K)
    (hnoncrit : ∀ x ∈ D, Ω_loc x = 0 → gradient Ω_loc x ≠ 0) :
    let _ := euclideanHypersurfaceChartedSpace hD_open hΩ_loc
    let _ : MeasurableSpace (regularZeroEuclidean D Ω_loc) := borel _
    Integrable (fun y : regularZeroEuclidean D Ω_loc ↦ F_g y.1 / ‖normalVec Ω_loc y.1‖)
      (euclideanHypersurfaceMeasure hD_open hΩ_loc) := by
  let _ := euclideanHypersurfaceChartedSpace hD_open hΩ_loc
  let _ : MeasurableSpace (regularZeroEuclidean D Ω_loc) := borel _
  have _ : BorelSpace (regularZeroEuclidean D Ω_loc) := ⟨rfl⟩
  have _ : IsLocallyFiniteMeasure (euclideanHypersurfaceMeasure hD_open hΩ_loc) :=
    isLocallyFiniteMeasure_euclideanHypersurface hD_open hΩ_loc
  have hS_comp : IsCompact {y : regularZeroEuclidean D Ω_loc | y.1 ∈ K} :=
    isCompact_regularZeroEuclidean_of_compact hD_open hΩ_loc hK_comp hK_sub
      fun x hx hΩx ↦ hnoncrit x (hK_sub hx) hΩx
  have hcont : Continuous (fun y : regularZeroEuclidean D Ω_loc ↦
      F_g y.1 / ‖normalVec Ω_loc y.1‖) :=
    (hFg.continuous.comp continuous_subtype_val).div
      (continuous_norm.comp ((continuous_normalVec hΩ_loc).comp continuous_subtype_val))
      fun y ↦ norm_ne_zero_iff.mpr y.2.2.2
  exact hcont.integrable_of_hasCompactSupport <|
    HasCompactSupport.of_support_subset_isCompact hS_comp fun y hy ↦
      hsupp (subset_tsupport F_g fun h0 ↦ hy (by simp [h0]))

/-- In a chart domain disjoint from the critical zero set, `\Omega_{\mathrm{loc}}` has no critical
zeros. -/
theorem localChart_noncritical_of_disjoint
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 5 M]
    (x₀ a : M) {D : Set (EuclideanSpace ℝ (Fin (finrank ℝ E)))}
    (hD_target : D ⊆ chartCoordTarget I x₀ a) (hD_open : IsOpen D)
    {Ω : M → ℝ} {Ω_loc : EuclideanSpace ℝ (Fin (finrank ℝ E)) → ℝ} (hΩ_loc : ContDiff ℝ 5 Ω_loc)
    (hΩ_agree : ∀ y ∈ D, Ω_loc y = Ω (chartCoordInv I x₀ a y))
    (hno_crit : ∀ y ∈ D, chartCoordInv I x₀ a y ∉ criticalZeroSet I Ω) :
    ∀ y ∈ D, Ω_loc y = 0 → gradient Ω_loc y ≠ 0 := by
  let d := finrank ℝ E; let ψ := chartCoordMap I x₀ a; let ψ_inv := chartCoordInv I x₀ a
  intro y hyD hΩloc0 hg0
  have hnot_crit := hno_crit y hyD
  rw [mem_criticalZeroSet, not_and] at hnot_crit
  apply hnot_crit (by rw [← hΩ_agree y hyD]; exact hΩloc0)
  have hfd0 : fderiv ℝ Ω_loc y = 0 := by
    simpa [gradient] using congrArg (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))) hg0
  have hx_src : ψ_inv y ∈ (extChartAt I x₀).source := chartCoordInv_mapsTo x₀ a (hD_target hyD)
  have hψ_at : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ψ (ψ_inv y) :=
    ((contMDiffOn_chartCoordMap x₀ a).contMDiffAt
      ((isOpen_extChartAt_source x₀).mem_nhds hx_src)).mdifferentiableAt (by decide)
  have hψ_cont_at : ContinuousAt ψ (ψ_inv y) :=
    (continuousOn_chartCoordMap x₀ a).continuousAt ((isOpen_extChartAt_source x₀).mem_nhds hx_src)
  have hy_eq : ψ (ψ_inv y) = y := chartCoordMap_rightInv (hD_target hyD)
  have hev : (Ω_loc ∘ ψ) =ᶠ[𝓝 (ψ_inv y)] Ω := by
    filter_upwards [(isOpen_extChartAt_source x₀).mem_nhds hx_src,
      hψ_cont_at.preimage_mem_nhds (hD_open.mem_nhds (by rw [hy_eq]; exact hyD))] with z hz_src hzD
    exact (hΩ_agree (ψ z) hzD).trans (congrArg Ω (chartCoordInv_leftInv hz_src))
  have hmv0 : mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) Ω_loc (ψ (ψ_inv y)) = 0 := by
    ext w; rw [mvfderiv_eq_fderiv, hy_eq, hfd0]; rfl
  rw [← hev.mvfderiv_eq, mvfderiv_comp (ψ_inv y)
    (((hΩ_loc.differentiable (by decide)).differentiableAt (x := ψ (ψ_inv y))).mdifferentiableAt)
    hψ_at, hmv0, ContinuousLinearMap.zero_comp]

/-- At a critical zero `a \in \Psi`, the chart pullback `\Omega_{\mathrm{loc}}` satisfies
`\Omega_{\mathrm{loc}}(0) = 0` and `\nabla \Omega_{\mathrm{loc}}(0) = 0`. -/
theorem localChart_critical_zero_and_grad0
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [I.Boundaryless] [IsManifold I 5 M]
    (a : M) (ha_src : a ∈ (extChartAt I a).source)
    {D : Set (EuclideanSpace ℝ (Fin (finrank ℝ E)))} (hD_open : IsOpen D) (h0D : 0 ∈ D)
    {Ω : M → ℝ} (hΩ : ContMDiff I 𝓘(ℝ) 5 Ω) (ha_crit : a ∈ criticalZeroSet I Ω)
    {Ω_loc : EuclideanSpace ℝ (Fin (finrank ℝ E)) → ℝ}
    (hΩ_agree : ∀ y ∈ D, Ω_loc y = Ω (chartCoordInv I a a y))
    (hD_target : D ⊆ chartCoordTarget I a a) :
    Ω_loc 0 = 0 ∧ gradient Ω_loc 0 = 0 := by
  let d := finrank ℝ E; let ψ_inv := chartCoordInv I a a
  refine ⟨by rw [hΩ_agree 0 h0D, chartCoordInv_zero ha_src]
             exact ((mem_criticalZeroSet I).mp ha_crit).1, ?_⟩
  have hcomp := mvfderiv_comp 0 ((hΩ (ψ_inv 0)).mdifferentiableAt (by decide))
    (((contMDiffOn_chartCoordInv a a).contMDiffAt
      ((isOpen_chartCoordTarget a a).mem_nhds (hD_target h0D))).mdifferentiableAt (by decide))
  have hev : (Ω ∘ ψ_inv) =ᶠ[𝓝 0] Ω_loc :=
    Filter.eventually_of_mem (hD_open.mem_nhds h0D) fun z hz ↦ (hΩ_agree z hz).symm
  have hmv_zero : mvfderiv I Ω (ψ_inv 0) = 0 := by
    dsimp only [ψ_inv]; rw [chartCoordInv_zero ha_src]; exact ((mem_criticalZeroSet I).mp ha_crit).2
  have hmv0 : mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) Ω_loc 0 = 0 := by
    rw [← hev.mvfderiv_eq, hcomp, hmv_zero, ContinuousLinearMap.zero_comp]
  have hfd0 : fderiv ℝ Ω_loc 0 = 0 := by
    ext w
    have h0 := congrArg
      (fun L ↦ L (w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (0 : EuclideanSpace ℝ (Fin d))))
      hmv0
    rwa [mvfderiv_eq_fderiv] at h0
  unfold gradient; rw [hfd0, map_zero]

/-- Open cover isolating each critical zero `a \in \Psi` from all other critical zeros and
isolating noncritical points from `\Psi`. -/
theorem exists_degenerate_open_cover
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M] [CompactSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {Ω : M → ℝ} (hΩ : ContMDiff I 𝓘(ℝ) 5 Ω)
    {C_deg q : ℝ} (hC_deg : 0 < C_deg)
    (hdeg : HasDegeneracyLowerBound (I := I) Ω C_deg q) :
    ∃ W_deg : M → Set M, (∀ a : M, IsOpen (W_deg a)) ∧ (∀ a : M, a ∈ W_deg a) ∧
      ∀ a : M,
        (a ∈ criticalZeroSet I Ω → ∃ U_deg : Set M, W_deg a ⊆ U_deg ∧
          ∀ b ∈ U_deg, C_deg * (edist a b).toReal ^ q ≤ covectorNormGrad (I := I) Ω b) ∧
        (a ∉ criticalZeroSet I Ω → ∀ b ∈ W_deg a, b ∉ criticalZeroSet I Ω) := by
  classical
  let Ψ := criticalZeroSet I Ω
  have hΨ_fin : Ψ.Finite := finite_criticalZeroSet hΩ hC_deg hdeg
  have h_ex : ∀ a : M, ∃ W : Set M, IsOpen W ∧ a ∈ W ∧
      (a ∈ Ψ → ∃ U_deg : Set M, W ⊆ U_deg ∧
        ∀ b ∈ U_deg, C_deg * (edist a b).toReal ^ q ≤ covectorNormGrad (I := I) Ω b) ∧
      (a ∉ Ψ → ∀ b ∈ W, b ∉ Ψ) := fun a ↦ by
    by_cases ha : a ∈ Ψ
    · obtain ⟨U_deg, hU_deg, hbound⟩ := hdeg a ha
      exact ⟨(Ψ \ {a})ᶜ ∩ interior U_deg,
        (hΨ_fin.subset Set.sdiff_subset).isClosed.isOpen_compl.inter isOpen_interior,
        ⟨fun h ↦ h.2 rfl, mem_interior_iff_mem_nhds.mpr hU_deg⟩,
        fun _ ↦ ⟨U_deg, inter_subset_right.trans interior_subset, hbound⟩,
        fun hnot ↦ absurd ha hnot⟩
    · exact ⟨Ψᶜ, hΨ_fin.isClosed.isOpen_compl, ha, fun hmem ↦ absurd hmem ha, fun _ _ hb ↦ hb⟩
  choose W_deg hW_open haW hW_crit hW_noncrit using h_ex
  exact ⟨W_deg, hW_open, haW, fun a ↦ ⟨hW_crit a, hW_noncrit a⟩⟩

/-- Integrability of `F_g / |\nabla \Omega_{\mathrm{loc}}|` on the local regular zero hypersurface
for both critical and noncritical charts. -/
theorem localChart_piece_integrable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [I.Boundaryless] [IsManifold I 1 M]
    [IsManifold I 5 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    (a : M) {W : Set M} {r₀ : ℝ}
    {D : Set (EuclideanSpace ℝ (Fin (finrank ℝ E)))} {hD_open : IsOpen D}
    {Ω : M → ℝ} (hΩ : ContMDiff I 𝓘(ℝ) 5 Ω)
    {Ω_loc : EuclideanSpace ℝ (Fin (finrank ℝ E)) → ℝ} (hΩ_loc : ContDiff ℝ 5 Ω_loc)
    {F_g : EuclideanSpace ℝ (Fin (finrank ℝ E)) → ℝ} (hFg_cd : ContDiff ℝ 2 F_g)
    (hr0_pos : 0 < r₀) (hr0_half : r₀ ≤ 1 / 2)
    (hDbdd : Bornology.IsBounded D) (hDunit : ∀ y ∈ D, ‖y‖ < 1)
    (hball_D : Metric.ball 0 (r₀ / 3) ⊆ D) (hK_D : Metric.closedBall 0 (r₀ / 4) ⊆ D)
    (hD_ball : D ⊆ Metric.ball 0 r₀)
    (hr0_targ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (finrank ℝ E))) (2 * r₀) ⊆
      chartCoordTarget I a a)
    (hr0_W : chartCoordInv I a a ''
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin (finrank ℝ E))) (2 * r₀) ⊆ W)
    (hΩ_agree : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (finrank ℝ E))) r₀,
      Ω_loc y = Ω (chartCoordInv I a a y))
    (hFg_supp : tsupport F_g ⊆ Metric.closedBall 0 (r₀ / 4))
    {q C_deg : ℝ} (hq : 1 ≤ q) (hC_deg : 0 < C_deg)
    (hdq : 4 * q ≤ (Module.finrank ℝ E : ℝ))
    (hW_crit : a ∈ criticalZeroSet I Ω → ∃ U_deg : Set M, W ⊆ U_deg ∧
      ∀ b ∈ U_deg, C_deg * (edist a b).toReal ^ q ≤ covectorNormGrad (I := I) Ω b)
    (hW_noncrit : a ∉ criticalZeroSet I Ω → ∀ b ∈ W, b ∉ criticalZeroSet I Ω) :
    let _ := euclideanHypersurfaceChartedSpace hD_open hΩ_loc
    let _ : MeasurableSpace (regularZeroEuclidean D Ω_loc) := borel _
    Integrable (fun y : regularZeroEuclidean D Ω_loc ↦ F_g y.1 / ‖normalVec Ω_loc y.1‖)
      (euclideanHypersurfaceMeasure hD_open hΩ_loc) := by
  have hd1 : 1 ≤ finrank ℝ E :=
    Nat.one_le_iff_ne_zero.mpr (Nat.cast_pos.mp (by linarith : (0 : ℝ) < finrank ℝ E)).ne'
  have hD_targ : D ⊆ chartCoordTarget I a a := hD_ball.trans (Metric.ball_subset_closedBall.trans
    ((Metric.closedBall_subset_closedBall (by linarith)).trans hr0_targ))
  have h0D : (0 : EuclideanSpace ℝ (Fin (finrank ℝ E))) ∈ D :=
    hball_D (Metric.mem_ball_self (by positivity))
  by_cases ha_crit : a ∈ criticalZeroSet I Ω
  · obtain ⟨U_deg, hW_Udeg, hdeg_local⟩ := hW_crit ha_crit
    obtain ⟨_, hgrad0⟩ := localChart_critical_zero_and_grad0 a (mem_extChartAt_source a)
      hD_open h0D hΩ ha_crit (fun y hy ↦ hΩ_agree y (hD_ball hy)) hD_targ
    obtain ⟨c_up, hc_up, hgrad_up⟩ := coord_grad_upper_bound hΩ_loc hgrad0 hr0_pos
    have hUdeg_ball : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (finrank ℝ E))) r₀,
        chartCoordInv I a a y ∈ U_deg := fun y hy ↦
      hW_Udeg (hr0_W ⟨y, Metric.ball_subset_closedBall
        (Metric.ball_subset_ball (by linarith) hy), rfl⟩)
    obtain ⟨c_low, hc_low, hgrad_lo⟩ := coord_grad_bounds_of_degeneracy a a
      (mem_extChartAt_source a) hr0_pos hr0_targ hΩ hΩ_agree hC_deg hq
      hUdeg_ball hdeg_local
    exact localChart_critical_integrable_over_chart hd1 hD_open hDbdd hDunit hΩ_loc hFg_cd
      hr0_pos hr0_half hK_D hFg_supp hq hc_low hc_up hdq
      (fun x hx ↦ hgrad_lo x (hD_ball hx)) (fun x hx ↦ hgrad_up x (hD_ball hx))
  · have hno_crit := hW_noncrit ha_crit
    have hnoncrit : ∀ y ∈ D, Ω_loc y = 0 → gradient Ω_loc y ≠ 0 :=
      localChart_noncritical_of_disjoint a a hD_targ hD_open hΩ_loc
        (fun y hy ↦ hΩ_agree y (hD_ball hy)) fun y hy ↦
        hno_crit _ (hr0_W ⟨y, Metric.ball_subset_closedBall
          (Metric.ball_subset_ball (by linarith) (hD_ball hy)), rfl⟩)
    exact localChart_noncritical_integrable_over_chart hD_open hΩ_loc hFg_cd
      (isCompact_closedBall 0 (r₀ / 4)) hK_D hFg_supp hnoncrit

section WithContinuousBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [I.Boundaryless] [IsManifold I 1 M]
  [IsManifold I 5 M] [CompactSpace M] [SecondCountableTopology M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- **Global integrability (`Section 1.1`)**: under the standing hypotheses of
Theorem 1.1, `F / \|d\Omega\|_g` is integrable with respect to the induced Riemannian volume
measure `regularZeroVolume` on `\Sigma_0`. -/
theorem integrable_asymptoticIntegrand
    {F Ω : M → ℝ} (hF : ContMDiff I 𝓘(ℝ) 2 F) (hΩ : ContMDiff I 𝓘(ℝ) 5 Ω)
    {q C_deg : ℝ} (hq : 1 ≤ q) (hC_deg : 0 < C_deg)
    (hdq : 4 * q ≤ (Module.finrank ℝ E : ℝ))
    (hdeg : HasDegeneracyLowerBound (I := I) Ω C_deg q) :
    Integrable (fun y : regularZeroSet I Ω ↦ F y.1 / covectorNormGrad (I := I) Ω y.1)
      (regularZeroVolume toContMDiffRiemannianMetric hΩ) := by
  classical
  obtain ⟨W_deg, hW_open, haW, hW_prop⟩ := exists_degenerate_open_cover hΩ hC_deg hdeg
  choose U_of hU_open haU _ r_of D_of hD_open_of Ωloc_of hΩloc_of hr0_pos hr0_half hDbdd
    hDunit hball_D hK_D hD_ball hr0_targ hr0_W hΩ_agree _ hrep using
    fun a : M ↦ exists_coord_representation_of_support_subset a a (mem_extChartAt_source a)
      (hW_open a) (haW a) hΩ
  obtain ⟨n, c, ρ, hρ5, hρ_sub, hρ_sum⟩ :=
    exists_c5_partition_of_unity I U_of fun a ↦ (hU_open a).mem_nhds (haU a)
  have hpiece_int : ∀ i : Fin n, Integrable (fun y : regularZeroSet I Ω ↦
      (F y.1 * ρ i y.1) / covectorNormGrad (I := I) Ω y.1)
      (regularZeroVolume toContMDiffRiemannianMetric hΩ) := by
    intro i
    let a := c i
    have hg : ContMDiff I 𝓘(ℝ) 2 (fun x ↦ F x * ρ i x) :=
      hF.mul ((hρ5 i).of_le (by norm_cast : (2 : ℕ∞ω) ≤ 5))
    have hg_supp : tsupport (fun x ↦ F x * ρ i x) ⊆ U_of a :=
      tsupport_mul_subset_right.trans (hρ_sub i)
    obtain ⟨F_g, hFg_cd, hFg_supp, _, _, hFg_asymp⟩ := hrep a hg hg_supp
    have hloc_int := localChart_piece_integrable a (hD_open := hD_open_of a) hΩ (hΩloc_of a)
      hFg_cd (hr0_pos a) (hr0_half a) (hDbdd a) (hDunit a) (hball_D a) (hK_D a) (hD_ball a)
      (hr0_targ a) (hr0_W a) (hΩ_agree a) hFg_supp hq hC_deg hdq
      (hW_prop a).1 (hW_prop a).2
    exact (hFg_asymp hloc_int).2
  have hsum_int : Integrable (fun y : regularZeroSet I Ω ↦
      ∑ i : Fin n, (F y.1 * ρ i y.1) / covectorNormGrad (I := I) Ω y.1)
      (regularZeroVolume toContMDiffRiemannianMetric hΩ) :=
    integrable_finsetSum Finset.univ fun i _ ↦ hpiece_int i
  refine hsum_int.congr (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [← Finset.sum_div, ← Finset.mul_sum, hρ_sum y.1, mul_one]

/-- **Fixed-`\Omega` special case of Remark 1.2 (`Section 1.1`, `integrals_en_7_.tex` lines
100–102)**: for fixed `\Omega` satisfying the hypotheses of Theorem 1.1 and any family
`F : K → M → ℝ` of `C^2` functions whose chart derivatives up to order `2` are locally uniformly
bounded in `k : K`, the asymptotic bound `\eqref{statement}` holds with a single constant `C > 0`
independent of `k`, `\nu`, and `\rho`. -/
theorem remark_1_2_uniform_F
    {K : Type*} {F : K → M → ℝ} {Ω : M → ℝ}
    (hF_smooth : ∀ k : K, ContMDiff I 𝓘(ℝ) 2 (F k))
    (hF_unif : ∀ x₀ : M, ∃ V ∈ 𝓝 x₀, V ⊆ (extChartAt I x₀).source ∧ ∃ B > 0,
      ∀ k : K, ∀ y ∈ extChartAt I x₀ '' V,
        ‖(F k ∘ (extChartAt I x₀).symm) y‖ ≤ B ∧
        ‖fderiv ℝ (F k ∘ (extChartAt I x₀).symm) y‖ ≤ B ∧
        ‖fderiv ℝ (fderiv ℝ (F k ∘ (extChartAt I x₀).symm)) y‖ ≤ B)
    (hΩ : ContMDiff I 𝓘(ℝ) 5 Ω)
    {q C_deg : ℝ} (hq : 1 ≤ q) (hC_deg : 0 < C_deg)
    (hdq : 4 * q ≤ (Module.finrank ℝ E : ℝ))
    (hdeg : HasDegeneracyLowerBound (I := I) Ω C_deg q) :
    ∃ C > 0, ∀ k : K, ∀ {ν ρ : ℝ}, 0 < ν → ν ≤ 1 / 2 →
      |singularIntegral I M (F k) Ω ρ ν -
        ν⁻¹ * Real.exp (-|ρ|) *
          asymptoticIntegral I M toContMDiffRiemannianMetric (F k) Ω hΩ| ≤
        C * chiFactor (Module.finrank ℝ E : ℝ) (4 * q) ν := by
  classical
  let d := finrank ℝ E
  obtain ⟨W_deg, hW_deg_open, haW_deg, hW_prop⟩ := exists_degenerate_open_cover hΩ hC_deg hdeg
  choose V_of hV_nhds hV_src B_of hB_pos hF_bd_of using hF_unif
  let W_of : M → Set M := fun a ↦ W_deg a ∩ interior (V_of a)
  choose U_of hU_open haU _ r_of D_of hD_open_of Ωloc_of hΩloc_of hr0_pos hr0_half hDbdd
    hDunit hball_D hK_D hD_ball hr0_targ hr0_W hΩ_agree hD_prop hrep using
    fun a : M ↦ exists_coord_representation_of_support_subset a a (mem_extChartAt_source a)
      ((hW_deg_open a).inter isOpen_interior)
      ⟨haW_deg a, mem_interior_iff_mem_nhds.mpr (hV_nhds a)⟩ hΩ
  obtain ⟨n, c, ρ, hρ5, hρ_sub, hρ_sum⟩ :=
    exists_c5_partition_of_unity I U_of fun a ↦ (hU_open a).mem_nhds (haU a)
  have hpiece_bound : ∀ i : Fin n, ∃ C_i > 0, ∀ k : K, ∀ {ν ρ_osc : ℝ}, 0 < ν → ν ≤ 1 / 2 →
      |singularIntegral I M (fun x ↦ F k x * ρ i x) Ω ρ_osc ν -
        ν⁻¹ * Real.exp (-|ρ_osc|) * asymptoticIntegral I M toContMDiffRiemannianMetric
          (fun x ↦ F k x * ρ i x) Ω hΩ| ≤ C_i * chiFactor (d : ℝ) (4 * q) ν := by
    intro i
    let a := c i
    let ψ_inv := chartCoordInv I a a
    let r₀ := r_of a
    let K_i : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 (r₀ / 4)
    have hK_i_comp : IsCompact K_i := isCompact_closedBall 0 (r₀ / 4)
    let c₀ : EuclideanSpace ℝ (Fin d) := chartEuclEquiv E (extChartAt I a a)
    let L_inv : EuclideanSpace ℝ (Fin d) ≃L[ℝ] E := (chartEuclEquiv E).symm
    let φ_E : EuclideanSpace ℝ (Fin d) → E := fun z ↦ L_inv (z + c₀)
    have hφ_E_fd : ∀ z, HasFDerivAt φ_E L_inv.toContinuousLinearMap z := fun z ↦ by
      rw [← ContinuousLinearMap.comp_id L_inv.toContinuousLinearMap]
      exact L_inv.hasFDerivAt.comp z ((hasFDerivAt_id z).add_const c₀)
    let P_comp : (E →L[ℝ] ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
      (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d)) E ℝ).flip
        L_inv.toContinuousLinearMap
    let B_u : ℝ := (1 + ‖L_inv.toContinuousLinearMap‖ +
      ‖P_comp‖ * ‖L_inv.toContinuousLinearMap‖) * B_of a
    have hB_u_nn : 0 ≤ B_u := mul_nonneg (by positivity) (hB_pos a).le
    let w_i : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
      if z ∈ chartCoordTarget I a a then ρ i (ψ_inv z) * chartVolumeDensity (I := I) a (ψ_inv z)
      else 0
    have hw_cd : ContDiffOn ℝ 2 w_i (Metric.ball 0 (r₀ / 2)) := by
      have _ : IsManifold I (2 + 1) M :=
        IsManifold.of_le (n := 5) (by norm_cast : (2 + 1 : ℕ∞ω) ≤ 5)
      have hsub_t : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r₀ / 2) ⊆
          chartCoordTarget I a a := fun z hz ↦
        hr0_targ a (Metric.ball_subset_closedBall
          (Metric.ball_subset_ball (by linarith [hr0_pos a]) hz))
      have hcd_on : ContDiffOn ℝ 2 (fun z ↦ ρ i (ψ_inv z) *
          chartVolumeDensity (I := I) a (ψ_inv z)) (Metric.ball 0 (r₀ / 2)) := by
        rw [← contMDiffOn_iff_contDiffOn]
        refine (((hρ5 i).of_le (by norm_cast : (2 : ℕ∞ω) ≤ 5)).comp_contMDiffOn
          (((contMDiffOn_chartCoordInv a a).of_le (by norm_cast : (2 : ℕ∞ω) ≤ 5)).mono
            hsub_t)).mul ?_
        refine (TauCeti.contMDiffOn_chartVolumeDensity (I := I) (n := 2) a).comp
          (((contMDiffOn_chartCoordInv (I := I) a a).of_le
            (by norm_cast : (2 : ℕ∞ω) ≤ 5)).mono hsub_t) fun z hz ↦ ?_
        rw [TangentBundle.trivializationAt_baseSet (I := I), ← extChartAt_source (I := I)]
        exact chartCoordInv_mapsTo a a (hsub_t hz)
      exact hcd_on.congr fun z hz ↦ by simp [w_i, hsub_t hz]
    have hK_sub_ball : K_i ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r₀ / 2) :=
      Metric.closedBall_subset_ball (by linarith [hr0_pos a])
    have hw_cd1 : ContDiffOn ℝ 1 (fderiv ℝ w_i) (Metric.ball 0 (r₀ / 2)) :=
      hw_cd.fderiv_of_isOpen Metric.isOpen_ball (by norm_cast : (1 : WithTop ℕ∞) + 1 ≤ 2)
    obtain ⟨B_w0, hB_w0⟩ :=
      hK_i_comp.exists_bound_of_continuousOn (hw_cd.continuousOn.mono hK_sub_ball)
    obtain ⟨B_w1, hB_w1⟩ :=
      hK_i_comp.exists_bound_of_continuousOn (hw_cd1.continuousOn.mono hK_sub_ball)
    obtain ⟨B_w2, hB_w2⟩ := hK_i_comp.exists_bound_of_continuousOn
      ((hw_cd1.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl).mono hK_sub_ball)
    let M_w : ℝ := max 0 (max B_w0 (max B_w1 B_w2))
    have hM_w_nn : 0 ≤ M_w := le_max_left _ _
    let B_i : ℝ := 4 * B_u * M_w + 1
    have hD_targ : D_of a ⊆ chartCoordTarget I a a := (hD_ball a).trans
      (Metric.ball_subset_closedBall.trans
        ((Metric.closedBall_subset_closedBall (by linarith [hr0_pos a])).trans (hr0_targ a)))
    have h0D : (0 : EuclideanSpace ℝ (Fin d)) ∈ D_of a :=
      hball_D a (Metric.mem_ball_self (by linarith [hr0_pos a]))
    obtain ⟨C_chart, hC_chart_pos, hchart_unif⟩ : ∃ C > 0,
        ∀ {F_g : EuclideanSpace ℝ (Fin d) → ℝ}, ContDiff ℝ 2 F_g → tsupport F_g ⊆ K_i →
          (∀ z, ‖F_g z‖ ≤ B_i ∧ ‖fderiv ℝ F_g z‖ ≤ B_i ∧
            ‖fderiv ℝ (fderiv ℝ F_g) z‖ ≤ B_i) →
          ∀ {ν ρ_osc : ℝ}, 0 < ν → ν ≤ 1 / 2 →
            |localChartSingularIntegral (D_of a) (Ωloc_of a) F_g ρ_osc ν -
              ν⁻¹ * Real.exp (-|ρ_osc|) *
                localChartAsymptoticIntegral (hD_open_of a) (hΩloc_of a) F_g| ≤
              C * chiFactor (d : ℝ) (4 * q) ν := by
      by_cases ha_crit : a ∈ criticalZeroSet I Ω
      · obtain ⟨U_deg, hW_Udeg, hdeg_local⟩ := (hW_prop a).1 ha_crit
        obtain ⟨hΩ0, hgrad0⟩ := localChart_critical_zero_and_grad0 a (mem_extChartAt_source a)
          (hD_open_of a) h0D hΩ ha_crit (fun y hy ↦ hΩ_agree a y (hD_ball a hy)) hD_targ
        obtain ⟨c_up, hc_up, hgrad_up⟩ := coord_grad_upper_bound (hΩloc_of a) hgrad0 (hr0_pos a)
        have hUdeg_ball : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r_of a),
            chartCoordInv I a a y ∈ U_deg := fun y hy ↦
          hW_Udeg (hr0_W a ⟨y, Metric.ball_subset_closedBall
            (Metric.ball_subset_ball (by linarith [hr0_pos a]) hy), rfl⟩).1
        obtain ⟨c_low, hc_low, hgrad_lo⟩ := coord_grad_bounds_of_degeneracy a a
          (mem_extChartAt_source a) (hr0_pos a) (hr0_targ a) hΩ (hΩ_agree a) hC_deg hq
          hUdeg_ball hdeg_local
        exact localChart_critical_asymptotic_bound_uniform (hD_open_of a) (hDbdd a)
          (hDunit a) h0D (hΩloc_of a) hΩ0 hK_i_comp (hK_D a) hq hc_low hc_up hdq
          (fun x hx ↦ hgrad_lo x (hD_ball a hx)) (fun x hx ↦ hgrad_up x (hD_ball a hx))
          (hD_prop a) B_i
      · have hno_crit := (hW_prop a).2 ha_crit
        have hnoncrit : ∀ y ∈ D_of a, Ωloc_of a y = 0 → gradient (Ωloc_of a) y ≠ 0 :=
          localChart_noncritical_of_disjoint a a hD_targ (hD_open_of a) (hΩloc_of a)
            (fun y hy ↦ hΩ_agree a y (hD_ball a hy)) fun y hy ↦
            hno_crit _ (hr0_W a ⟨y, Metric.ball_subset_closedBall
              (Metric.ball_subset_ball (by linarith [hr0_pos a]) (hD_ball a hy)), rfl⟩).1
        exact localChart_noncritical_asymptotic_bound_uniform (hD_open_of a) (hDbdd a)
          (hDunit a) (hΩloc_of a) hK_i_comp (hK_D a) hnoncrit q B_i
    refine ⟨C_chart, hC_chart_pos, fun k {ν ρ_osc} hν0 hν_half ↦ ?_⟩
    let g : M → ℝ := fun x ↦ F k x * ρ i x
    have hg : ContMDiff I 𝓘(ℝ) 2 g :=
      (hF_smooth k).mul ((hρ5 i).of_le (by norm_cast : (2 : ℕ∞ω) ≤ 5))
    have hg_supp : tsupport g ⊆ U_of a := tsupport_mul_subset_right.trans (hρ_sub i)
    obtain ⟨F_g, hFg_cd, hFg_supp, hFg_agree, hFg_sing, hFg_asymp⟩ := hrep a hg hg_supp
    let u_k : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ (F k ∘ (extChartAt I a).symm) (φ_E z)
    let O_E : Set E := (extChartAt I a).target ∩ (extChartAt I a).symm ⁻¹' interior (V_of a)
    have hO_E_open : IsOpen O_E :=
      (continuousOn_extChartAt_symm a).isOpen_inter_preimage (isOpen_extChartAt_target a)
        isOpen_interior
    have hball_maps : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r₀ / 2), φ_E z ∈ O_E := by
      intro z hz
      have hz_cl : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (2 * r₀) :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith [hr0_pos a]) hz)
      exact ⟨hr0_targ a hz_cl, (hr0_W a ⟨z, hz_cl, rfl⟩).2⟩
    have hO_E_sub_im : O_E ⊆ extChartAt I a '' V_of a := fun e ⟨he_targ, he_V⟩ ↦
      ⟨(extChartAt I a).symm e, interior_subset he_V, (extChartAt I a).right_inv he_targ⟩
    have hhk_cd : ContDiffOn ℝ 2 (F k ∘ (extChartAt I a).symm) O_E := by
      have _ : IsManifold I 2 M := IsManifold.of_le (n := 5) (by norm_cast : (2 : ℕ∞ω) ≤ 5)
      rw [← contMDiffOn_iff_contDiffOn]
      exact (hF_smooth k).comp_contMDiffOn
        ((contMDiffOn_extChartAt_symm (I := I) (x := a) (n := 2)).mono inter_subset_left)
    have hu_cd : ContDiffOn ℝ 2 u_k (Metric.ball 0 (r₀ / 2)) :=
      hhk_cd.comp (L_inv.contDiff.comp (contDiff_id.add contDiff_const)).contDiffOn hball_maps
    have hB_F : ∀ z, ‖F_g z‖ ≤ B_i ∧ ‖fderiv ℝ F_g z‖ ≤ B_i ∧
        ‖fderiv ℝ (fderiv ℝ F_g) z‖ ≤ B_i := fun z ↦ by
      by_cases hzK : z ∈ K_i
      · have hz_ball : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r₀ / 2) := hK_sub_ball hzK
        have hz_O : φ_E z ∈ O_E := hball_maps z hz_ball
        have hhk_bd := hF_bd_of a k (φ_E z) (hO_E_sub_im hz_O)
        have hhk_at : ContDiffAt ℝ 2 (F k ∘ (extChartAt I a).symm) (φ_E z) :=
          hhk_cd.contDiffAt (hO_E_open.mem_nhds hz_O)
        have hfd1_u_ev : fderiv ℝ u_k =ᶠ[𝓝 z]
            fun y ↦ P_comp (fderiv ℝ (F k ∘ (extChartAt I a).symm) (φ_E y)) := by
          filter_upwards [Metric.isOpen_ball.mem_nhds hz_ball] with y hy
          have hy_at : DifferentiableAt ℝ (F k ∘ (extChartAt I a).symm) (φ_E y) :=
            (hhk_cd.contDiffAt (hO_E_open.mem_nhds (hball_maps y hy))).differentiableAt (by decide)
          exact (hy_at.hasFDerivAt.comp y (hφ_E_fd y)).fderiv
        have hPnn : 0 ≤ ‖P_comp‖ := norm_nonneg _
        have hLnn : 0 ≤ ‖L_inv.toContinuousLinearMap‖ := norm_nonneg _
        have hBnn : 0 ≤ B_of a := (hB_pos a).le
        have hu_bd : ‖u_k z‖ ≤ B_u ∧ ‖fderiv ℝ u_k z‖ ≤ B_u ∧
            ‖fderiv ℝ (fderiv ℝ u_k) z‖ ≤ B_u := by
          refine ⟨hhk_bd.1.trans (by dsimp only [B_u]; nlinarith [mul_nonneg hPnn hLnn]), ?_, ?_⟩
          · rw [hfd1_u_ev.eq_of_nhds]
            exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul_of_nonneg_right hhk_bd.2.1 hLnn)).trans
              (by dsimp only [B_u]; nlinarith [mul_nonneg hPnn hLnn])
          · have hhk'_at : DifferentiableAt ℝ (fderiv ℝ (F k ∘ (extChartAt I a).symm)) (φ_E z) :=
              (hhk_at.fderiv_right (by norm_cast : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt
                one_ne_zero
            have h2_fd := P_comp.hasFDerivAt.comp z (hhk'_at.hasFDerivAt.comp z (hφ_E_fd z))
            rw [hfd1_u_ev.fderiv_eq]
            change ‖fderiv ℝ (⇑P_comp ∘ fderiv ℝ (F k ∘ (extChartAt I a).symm) ∘ φ_E) z‖ ≤ B_u
            rw [h2_fd.fderiv]
            exact (((ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) hPnn)).trans
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hhk_bd.2.2 hLnn) hPnn)).trans
              (by dsimp only [B_u]; nlinarith)
        have hw_bd : ‖w_i z‖ ≤ M_w ∧ ‖fderiv ℝ w_i z‖ ≤ M_w ∧
            ‖fderiv ℝ (fderiv ℝ w_i) z‖ ≤ M_w :=
          ⟨(hB_w0 z hzK).trans (le_trans (le_max_left _ _) (le_max_right _ _)),
            (hB_w1 z hzK).trans (le_trans (le_max_left _ _)
              (le_trans (le_max_right _ _) (le_max_right _ _))),
            (hB_w2 z hzK).trans (le_trans (le_max_right _ _)
              (le_trans (le_max_right _ _) (le_max_right _ _)))⟩
        have hmul_bd := norm_fderiv_two_mul_le hB_u_nn hM_w_nn Metric.isOpen_ball hu_cd hw_cd
          hz_ball hu_bd hw_bd
        have hFg_ev : F_g =ᶠ[𝓝 z] (u_k * w_i) := by
          filter_upwards [Metric.isOpen_ball.mem_nhds hz_ball] with y hy
          have hy_r0 : y ∈ Metric.ball 0 r₀ :=
            Metric.ball_subset_ball (by linarith [hr0_pos a]) hy
          have hyT : y ∈ chartCoordTarget I a a := hr0_targ a (Metric.ball_subset_closedBall
            (Metric.ball_subset_ball (by linarith [hr0_pos a]) hy))
          rw [hFg_agree y hy_r0]
          change F k (ψ_inv y) * ρ i (ψ_inv y) * chartVolumeDensity (I := I) a (ψ_inv y) =
            u_k y * w_i y
          simp only [u_k, w_i, hyT, ↓reduceIte, Function.comp_apply]
          change F k (ψ_inv y) * ρ i (ψ_inv y) * chartVolumeDensity (I := I) a (ψ_inv y) =
            F k (ψ_inv y) * (ρ i (ψ_inv y) * chartVolumeDensity (I := I) a (ψ_inv y))
          ring
        rw [hFg_ev.eq_of_nhds, hFg_ev.fderiv_eq, hFg_ev.fderiv.fderiv_eq]
        exact ⟨hmul_bd.1.trans (by dsimp [B_i]; nlinarith [mul_nonneg hB_u_nn hM_w_nn]),
          hmul_bd.2.1.trans (by dsimp [B_i]; nlinarith [mul_nonneg hB_u_nn hM_w_nn]),
          hmul_bd.2.2.trans (by dsimp [B_i]; linarith)⟩
      · have hev : F_g =ᶠ[𝓝 z] (0 : EuclideanSpace ℝ (Fin d) → ℝ) :=
          notMem_tsupport_iff_eventuallyEq.mp fun hmem ↦ hzK (hFg_supp hmem)
        have h1 : fderiv ℝ F_g =ᶠ[𝓝 z] (0 : EuclideanSpace ℝ (Fin d) →
            EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) := by
          rw [← fderiv_zero (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d)) (F := ℝ)]
          exact hev.fderiv
        rw [hev.eq_of_nhds, hev.fderiv_eq, h1.fderiv_eq]
        simp only [Pi.zero_apply, fderiv_zero, norm_zero]
        exact ⟨by positivity, by positivity, by positivity⟩
    have hloc_int := localChart_piece_integrable a (hD_open := hD_open_of a) hΩ (hΩloc_of a)
      hFg_cd (hr0_pos a) (hr0_half a) (hDbdd a) (hDunit a) (hball_D a) (hK_D a) (hD_ball a)
      (hr0_targ a) (hr0_W a) (hΩ_agree a) hFg_supp hq hC_deg hdq
      (fun hc ↦ ⟨(hW_prop a).1 hc |>.choose, inter_subset_left.trans
        ((hW_prop a).1 hc |>.choose_spec.1), (hW_prop a).1 hc |>.choose_spec.2⟩)
      (fun hnc b hb ↦ (hW_prop a).2 hnc b hb.1)
    rw [hFg_sing hν0, (hFg_asymp hloc_int).1]
    exact hchart_unif hFg_cd hFg_supp hB_F hν0 hν_half
  choose C_of hC_pos_of hC_bound_of using hpiece_bound
  refine ⟨(∑ i : Fin n, C_of i) + 1,
    by linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ (hC_pos_of i).le],
    fun k {ν ρ_osc} hν0 hν_half ↦ ?_⟩
  have hsing_split : singularIntegral I M (F k) Ω ρ_osc ν =
      ∑ i : Fin n, singularIntegral I M (fun x ↦ F k x * ρ i x) Ω ρ_osc ν := by
    have _ := TauCeti.isLocallyFiniteMeasure_riemannianVolume (I := I) (M := M)
    have _ : IsFiniteMeasure (TauCeti.riemannianVolume I M) := CompactSpace.isFiniteMeasure
    have hint_piece : ∀ i ∈ (Finset.univ : Finset (Fin n)), Integrable
        (fun x : M ↦ ((F k x * ρ i x) * Real.cos (ρ_osc * ν⁻¹ * Ω x)) / (Ω x ^ 2 + ν ^ 2))
        (TauCeti.riemannianVolume I M) := fun i _ ↦
      (Continuous.div
        (((hF_smooth k).continuous.mul (hρ5 i).continuous).mul
          (Real.continuous_cos.comp (continuous_const.mul hΩ.continuous)))
        ((hΩ.continuous.pow 2).add continuous_const) fun x ↦ by
          have hνsq : 0 < ν ^ 2 := sq_pos_of_pos hν0
          dsimp only [Pi.add_apply, Pi.pow_apply]
          linarith [sq_nonneg (Ω x)]).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    change (∫ x, (F k x * Real.cos (ρ_osc * ν⁻¹ * Ω x)) / (Ω x ^ 2 + ν ^ 2)
        ∂TauCeti.riemannianVolume I M) =
      ∑ i : Fin n, ∫ x, ((F k x * ρ i x) * Real.cos (ρ_osc * ν⁻¹ * Ω x)) / (Ω x ^ 2 + ν ^ 2)
        ∂TauCeti.riemannianVolume I M
    rw [← integral_finsetSum Finset.univ hint_piece]
    congr 1 with x
    simp_rw [← Finset.sum_div, ← Finset.sum_mul, ← Finset.mul_sum, hρ_sum x, mul_one]
  have hasymp_split : asymptoticIntegral I M toContMDiffRiemannianMetric (F k) Ω hΩ =
      ∑ i : Fin n, asymptoticIntegral I M toContMDiffRiemannianMetric
        (fun x ↦ F k x * ρ i x) Ω hΩ := by
    have hint_piece : ∀ i ∈ (Finset.univ : Finset (Fin n)), Integrable
        (fun y : regularZeroSet I Ω ↦ (F k y.1 * ρ i y.1) / covectorNormGrad (I := I) Ω y.1)
        (regularZeroVolume toContMDiffRiemannianMetric hΩ) := fun i _ ↦
      integrable_asymptoticIntegrand ((hF_smooth k).mul
        ((hρ5 i).of_le (by norm_cast : (2 : ℕ∞ω) ≤ 5))) hΩ hq hC_deg hdq hdeg
    change Real.pi * ∫ y : regularZeroSet I Ω, F k y.1 / covectorNormGrad (I := I) Ω y.1
        ∂regularZeroVolume toContMDiffRiemannianMetric hΩ =
      ∑ i : Fin n, Real.pi * ∫ y : regularZeroSet I Ω,
        (F k y.1 * ρ i y.1) / covectorNormGrad (I := I) Ω y.1
        ∂regularZeroVolume toContMDiffRiemannianMetric hΩ
    rw [← Finset.mul_sum, ← integral_finsetSum Finset.univ hint_piece]
    congr 2 with y
    rw [← Finset.sum_div, ← Finset.mul_sum, hρ_sum y.1, mul_one]
  rw [hsing_split, hasymp_split, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc |∑ i : Fin n, (singularIntegral I M (fun x ↦ F k x * ρ i x) Ω ρ_osc ν -
          ν⁻¹ * Real.exp (-|ρ_osc|) * asymptoticIntegral I M toContMDiffRiemannianMetric
            (fun x ↦ F k x * ρ i x) Ω hΩ)|
      ≤ ∑ i : Fin n, |singularIntegral I M (fun x ↦ F k x * ρ i x) Ω ρ_osc ν -
          ν⁻¹ * Real.exp (-|ρ_osc|) * asymptoticIntegral I M toContMDiffRiemannianMetric
            (fun x ↦ F k x * ρ i x) Ω hΩ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n, C_of i * chiFactor (d : ℝ) (4 * q) ν :=
        Finset.sum_le_sum fun i _ ↦ hC_bound_of i k hν0 hν_half
    _ ≤ ((∑ i : Fin n, C_of i) + 1) * chiFactor (Module.finrank ℝ E : ℝ) (4 * q) ν := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (by linarith) (chiFactor_nonneg _ _ _)

/-- **Theorem 1.1 (`Section 1.1`, `\eqref{statement}`)**: global asymptotic
approximation for `I_\nu` on a closed Riemannian manifold with `d \geq 4q` and degeneracy bound
`\eqref{grad_cond_manifold}`. -/
theorem theorem_1_1
    {F Ω : M → ℝ} (hF : ContMDiff I 𝓘(ℝ) 2 F) (hΩ : ContMDiff I 𝓘(ℝ) 5 Ω)
    {q C_deg : ℝ} (hq : 1 ≤ q) (hC_deg : 0 < C_deg)
    (hdq : 4 * q ≤ (Module.finrank ℝ E : ℝ))
    (hdeg : HasDegeneracyLowerBound (I := I) Ω C_deg q) :
    ∃ C > 0, ∀ {ν ρ : ℝ}, 0 < ν → ν ≤ 1 / 2 →
      |singularIntegral I M F Ω ρ ν -
        ν⁻¹ * Real.exp (-|ρ|) *
          asymptoticIntegral I M toContMDiffRiemannianMetric F Ω hΩ| ≤
        C * chiFactor (Module.finrank ℝ E : ℝ) (4 * q) ν := by
  have hF_unif : ∀ x₀ : M, ∃ V ∈ 𝓝 x₀, V ⊆ (extChartAt I x₀).source ∧ ∃ B > 0,
      ∀ _ : Unit, ∀ y ∈ extChartAt I x₀ '' V,
        ‖(F ∘ (extChartAt I x₀).symm) y‖ ≤ B ∧
        ‖fderiv ℝ (F ∘ (extChartAt I x₀).symm) y‖ ≤ B ∧
        ‖fderiv ℝ (fderiv ℝ (F ∘ (extChartAt I x₀).symm)) y‖ ≤ B := by
    intro x₀
    let e := extChartAt I x₀
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
      ((isOpen_extChartAt_target x₀).mem_nhds (e.map_source (mem_extChartAt_source x₀)))
    let V : Set M := e.source ∩ e ⁻¹' Metric.closedBall (e x₀) r
    have hcd : ContDiffOn ℝ 2 (F ∘ e.symm) e.target := by
      have _ : IsManifold I 2 M := IsManifold.of_le (n := 5) (by norm_cast : (2 : ℕ∞ω) ≤ 5)
      rw [← contMDiffOn_iff_contDiffOn]
      exact hF.comp_contMDiffOn (contMDiffOn_extChartAt_symm (I := I) (x := x₀) (n := 2))
    have hK_comp : IsCompact (Metric.closedBall (e x₀) r) := isCompact_closedBall _ _
    obtain ⟨B₀, hB₀⟩ := hK_comp.exists_bound_of_continuousOn (hcd.continuousOn.mono hr_sub)
    have hcd1 : ContDiffOn ℝ 1 (fderiv ℝ (F ∘ e.symm)) e.target :=
      hcd.fderiv_of_isOpen (isOpen_extChartAt_target x₀) (by norm_cast : (1 : WithTop ℕ∞) + 1 ≤ 2)
    obtain ⟨B₁, hB₁⟩ := hK_comp.exists_bound_of_continuousOn (hcd1.continuousOn.mono hr_sub)
    obtain ⟨B₂, hB₂⟩ := hK_comp.exists_bound_of_continuousOn
      ((hcd1.continuousOn_fderiv_of_isOpen (isOpen_extChartAt_target x₀) le_rfl).mono hr_sub)
    refine ⟨V, Filter.inter_mem (extChartAt_source_mem_nhds x₀)
      ((continuousAt_extChartAt x₀).preimage_mem_nhds (closedBall_mem_nhds (e x₀) hr_pos)),
      inter_subset_left, max (max B₀ B₁) (max B₂ 1),
      lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) (le_max_right _ _)),
      fun _ y hy ↦ ?_⟩
    obtain ⟨x, hxV, rfl⟩ := hy
    exact ⟨(hB₀ _ hxV.2).trans (le_trans (le_max_left _ _) (le_max_left _ _)),
      (hB₁ _ hxV.2).trans (le_trans (le_max_right _ _) (le_max_left _ _)),
      (hB₂ _ hxV.2).trans (le_trans (le_max_left _ _) (le_max_right _ _))⟩
  obtain ⟨C, hC_pos, hC⟩ :=
    remark_1_2_uniform_F (fun _ : Unit ↦ hF) hF_unif hΩ hq hC_deg hdq hdeg
  exact ⟨C, hC_pos, fun {ν ρ} hν0 hν_half ↦ hC () hν0 hν_half⟩

end WithContinuousBundle

section IsometryDivConst

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [I.Boundaryless] [IsManifold I 1 M]
  [IsManifold I 5 M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x)]

private lemma asymptoticIntegral_div_const
    {F Ω : M → ℝ} (hΩ : ContMDiff I 𝓘(ℝ) 5 Ω) {ΓB : ℝ} (hΓB : 0 < ΓB)
    (hΩ' : ContMDiff I 𝓘(ℝ) 5 (fun x ↦ Ω x / ΓB)) :
    asymptoticIntegral I M toContMDiffRiemannianMetric
        (fun x ↦ F x / ΓB ^ 2) (fun x ↦ Ω x / ΓB) hΩ' =
      ΓB⁻¹ * asymptoticIntegral I M toContMDiffRiemannianMetric F Ω hΩ := by
  let Ω' : M → ℝ := fun x ↦ Ω x / ΓB
  have hmv : ∀ x : M, mvfderiv I Ω' x = ΓB⁻¹ • mvfderiv I Ω x := fun x ↦ by
    rw [show Ω' = fun y ↦ ΓB⁻¹ • Ω y from funext fun y ↦ by dsimp [Ω']; ring]
    exact (((hΩ x).mdifferentiableAt (by decide)).hasMFDerivAt.const_smul ΓB⁻¹).mfderiv
  have hcov : ∀ x : M, covectorNormGrad (I := I) Ω' x = ΓB⁻¹ * covectorNormGrad (I := I) Ω x :=
    fun x ↦ by
      change ‖rieszDual (I := I) x (mvfderiv I Ω' x)‖ =
        ΓB⁻¹ * ‖rieszDual (I := I) x (mvfderiv I Ω x)‖
      rw [hmv x, map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hΓB.le)]
  have hset : ∀ x : M, x ∈ regularZeroSet I Ω' ↔ x ∈ regularZeroSet I Ω := fun x ↦ by
    simp only [mem_regularZeroSet, hmv x, Ω', div_eq_zero_iff, hΓB.ne', or_false, ne_eq,
      smul_eq_zero, inv_eq_zero, false_or]
  let N₁ := regularZeroSet I Ω'; let N₂ := regularZeroSet I Ω
  let FJ := Fin (finrank ℝ E - finrank ℝ ℝ) → ℝ; let J := 𝓘(ℝ, FJ)
  let _ := regularZeroChartedSpace hΩ'; let _ := regularZeroChartedSpace hΩ
  have _ : IsManifold J 1 N₁ := (isManifold_regularZeroSet hΩ').of_le (by norm_cast)
  have _ : IsManifold J 1 N₂ := (isManifold_regularZeroSet hΩ).of_le (by norm_cast)
  let _ : MeasurableSpace N₁ := borel N₁; let _ : MeasurableSpace N₂ := borel N₂
  have _ : BorelSpace N₁ := ⟨rfl⟩; have _ : BorelSpace N₂ := ⟨rfl⟩
  let g_met := toContMDiffRiemannianMetric (I := I) (E := E) (M := M)
  let _ : RiemannianBundle (fun y : N₁ ↦ TangentSpace J y) :=
    ⟨(regularZeroRiemannianMetric g_met hΩ').toRiemannianMetric⟩
  let _ : RiemannianBundle (fun y : N₂ ↦ TangentSpace J y) :=
    ⟨(regularZeroRiemannianMetric g_met hΩ).toRiemannianMetric⟩
  have h2_1 : IsContMDiffRiemannianBundle J 2 FJ (fun y : N₁ ↦ TangentSpace J y) :=
    ⟨_, (regularZeroRiemannianMetric g_met hΩ').contMDiff, fun _ _ _ ↦ rfl⟩
  have h2_2 : IsContMDiffRiemannianBundle J 2 FJ (fun y : N₂ ↦ TangentSpace J y) :=
    ⟨_, (regularZeroRiemannianMetric g_met hΩ).contMDiff, fun _ _ _ ↦ rfl⟩
  have _ : IsContinuousRiemannianBundle FJ (fun y : N₁ ↦ TangentSpace J y) :=
    (h2_1.of_le zero_le_two).toIsContinuousRiemannianBundle
  have _ : IsContinuousRiemannianBundle FJ (fun y : N₂ ↦ TangentSpace J y) :=
    (h2_2.of_le zero_le_two).toIsContinuousRiemannianBundle
  let Φ : N₁ → N₂ := fun y ↦ ⟨y.1, (hset y.1).mp y.2⟩
  let Ψ : N₂ → N₁ := fun y ↦ ⟨y.1, (hset y.1).mpr y.2⟩
  have hemb1 := isSmoothEmbedding_coe_regularZeroSet hΩ'
  have hemb2 := isSmoothEmbedding_coe_regularZeroSet hΩ
  have hΦ_diff : ContMDiff J J 1 Φ := by
    rw [(hemb2.of_le (by norm_cast : (1 : ℕ∞ω) ≤ 5)).contMDiff_iff_comp]
    exact hemb1.contMDiff.of_le (by norm_cast : (1 : ℕ∞ω) ≤ 5)
  have hΨ_diff : ContMDiff J J 1 Ψ := by
    rw [(hemb1.of_le (by norm_cast : (1 : ℕ∞ω) ≤ 5)).contMDiff_iff_comp]
    exact hemb2.contMDiff.of_le (by norm_cast : (1 : ℕ∞ω) ≤ 5)
  let e_hom : N₁ ≃ₜ N₂ := ⟨⟨Φ, Ψ, fun _ ↦ rfl, fun _ ↦ rfl⟩, hΦ_diff.continuous, hΨ_diff.continuous⟩
  have hΦ_iso : ∀ x : N₁, ∀ u v : TangentSpace J x,
      inner ℝ (mfderiv J J Φ x u) (mfderiv J J Φ x v) = inner ℝ u v := fun x u v ↦ by
    have hcomp := mfderiv_comp (I := J) (I' := J) (I'' := I) x
      ((hemb2.contMDiff (Φ x)).mdifferentiableAt (by decide))
      ((hΦ_diff x).mdifferentiableAt one_ne_zero)
    rw [show (Subtype.val : N₂ → M) ∘ Φ = (Subtype.val : N₁ → M) from rfl] at hcomp
    have hu := congrArg (fun L ↦ L u) hcomp; have hv := congrArg (fun L ↦ L v) hcomp
    simp only [ContinuousLinearMap.comp_apply] at hu hv
    change (g_met.pullback (Subtype.val : N₂ → M)
        (hemb2.contMDiff.of_le (by norm_cast : (2 + 1 : ℕ∞ω) ≤ 5))
        (fun y ↦ hemb2.isImmersion.mfderiv_injective (by norm_cast) y)).inner (Φ x)
        (mfderiv J J Φ x u) (mfderiv J J Φ x v) =
      (g_met.pullback (Subtype.val : N₁ → M)
        (hemb1.contMDiff.of_le (by norm_cast : (2 + 1 : ℕ∞ω) ≤ 5))
        (fun y ↦ hemb1.isImmersion.mfderiv_injective (by norm_cast) y)).inner x u v
    rw [ContMDiffRiemannianMetric.pullback_inner, ContMDiffRiemannianMetric.pullback_inner,
      ← hu, ← hv]
  have hmp := e_hom.measurePreserving_riemannianVolume (I := J) (I' := J) hΦ_iso
  have hint_eq := hmp.integral_comp e_hom.measurableEmbedding
    (fun y : N₂ ↦ ΓB⁻¹ * (F y.1 / covectorNormGrad (I := I) Ω y.1))
  have hlhs_congr : ∫ y : N₁, (F y.1 / ΓB ^ 2) / covectorNormGrad (I := I) Ω' y.1
        ∂regularZeroVolume g_met hΩ' =
      ∫ y : N₁, ΓB⁻¹ * (F (e_hom y).1 / covectorNormGrad (I := I) Ω (e_hom y).1)
        ∂TauCeti.riemannianVolume J N₁ := by
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    change (F y.1 / ΓB ^ 2) / covectorNormGrad (I := I) Ω' y.1 =
      ΓB⁻¹ * (F y.1 / covectorNormGrad (I := I) Ω y.1)
    rw [hcov y.1]; field_simp [hΓB.ne']
  change Real.pi * ∫ y : N₁, (F y.1 / ΓB ^ 2) / covectorNormGrad (I := I) Ω' y.1
      ∂regularZeroVolume g_met hΩ' =
    ΓB⁻¹ * (Real.pi * ∫ y : N₂, F y.1 / covectorNormGrad (I := I) Ω y.1
      ∂regularZeroVolume g_met hΩ)
  rw [hlhs_congr, hint_eq, integral_const_mul]
  change Real.pi * (ΓB⁻¹ * ∫ y : N₂, F y.1 / covectorNormGrad (I := I) Ω y.1
      ∂regularZeroVolume g_met hΩ) = _
  ring

end IsometryDivConst

section SingularIntegralB

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [I.Boundaryless] [IsManifold I 1 M]
  [IsManifold I 5 M] [CompactSpace M] [SecondCountableTopology M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- **Asymptotic expansion for `I^B_\nu` (`Section 1.1`)**: for constant
damping `\Gamma_B > 0`, `I^B_\nu(F, \Omega, \Gamma_B, \rho) = \nu^{-1} e^{-|\rho\Gamma_B|}
\Gamma_B^{-1} I_0(F, \Omega) + O(\chi_{d, 4q}(\nu))`. -/
theorem singularIntegralB_asymptotic
    {F Ω : M → ℝ} (hF : ContMDiff I 𝓘(ℝ) 2 F) (hΩ : ContMDiff I 𝓘(ℝ) 5 Ω)
    {ΓB : ℝ} (hΓB : 0 < ΓB)
    {q C_deg : ℝ} (hq : 1 ≤ q) (hC_deg : 0 < C_deg)
    (hdq : 4 * q ≤ (Module.finrank ℝ E : ℝ))
    (hdeg : HasDegeneracyLowerBound (I := I) Ω C_deg q) :
    ∃ C > 0, ∀ {ν ρ : ℝ}, 0 < ν → ν ≤ 1 / 2 →
      |singularIntegralB I M F Ω ΓB ρ ν -
        ν⁻¹ * Real.exp (-|ρ * ΓB|) *
          (ΓB⁻¹ * asymptoticIntegral I M toContMDiffRiemannianMetric F Ω hΩ)| ≤
        C * chiFactor (Module.finrank ℝ E : ℝ) (4 * q) ν := by
  let Ω' : M → ℝ := fun x ↦ Ω x / ΓB
  have hΩ' : ContMDiff I 𝓘(ℝ) 5 Ω' := hΩ.div_const ΓB
  have hmv : ∀ x : M, mvfderiv I Ω' x = ΓB⁻¹ • mvfderiv I Ω x := fun x ↦ by
    have heq : Ω' = fun y ↦ ΓB⁻¹ • Ω y := funext fun y ↦ by
      dsimp only [Ω']; rw [smul_eq_mul, div_eq_inv_mul]
    rw [heq]
    exact (((hΩ x).mdifferentiableAt (by decide)).hasMFDerivAt.const_smul ΓB⁻¹).mfderiv
  have hdeg' : HasDegeneracyLowerBound (I := I) Ω' (C_deg / ΓB) q := fun a ha ↦ by
    obtain ⟨U, hU, hbd⟩ := hdeg a (by simpa [mem_criticalZeroSet, hmv a, Ω', hΓB.ne'] using ha)
    refine ⟨U, hU, fun b hb ↦ ?_⟩
    have hcov : covectorNormGrad (I := I) Ω' b = ΓB⁻¹ * covectorNormGrad (I := I) Ω b := by
      change ‖rieszDual (I := I) b (mvfderiv I Ω' b)‖ =
        ΓB⁻¹ * ‖rieszDual (I := I) b (mvfderiv I Ω b)‖
      rw [hmv b, map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hΓB.le)]
    rw [hcov, div_eq_inv_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hbd b hb) (inv_nonneg.mpr hΓB.le)
  obtain ⟨C, hC_pos, hC⟩ :=
    theorem_1_1 (hF.div_const (ΓB ^ 2)) hΩ' hq (div_pos hC_deg hΓB) hdq hdeg'
  refine ⟨C, hC_pos, fun {ν ρ} hν0 hν_half ↦ ?_⟩
  rw [singularIntegralB_eq_singularIntegral hΓB.ne' ρ ν,
    ← asymptoticIntegral_div_const hΩ hΓB hΩ']
  exact hC hν0 hν_half

end SingularIntegralB

end GlobalAsymptotics

end Papers.arxiv_2509_21604
