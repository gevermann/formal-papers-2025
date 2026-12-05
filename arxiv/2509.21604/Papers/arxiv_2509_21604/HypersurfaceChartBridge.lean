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

public import Papers.arxiv_2509_21604.CoordinateChartBridge
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic

/-!
# Chart Cutoff Extensions and Hypersurface Measure Identification (`Section 1.3` & `Section 3.4`)

Section 1.3 (`\label{loc_coord}`–`\label{grad_upper}`) and Section 3.4 (`integrals_en_7_.tex`
lines 142–169 and 501–507) of Alexey Elokhin, *Asymptotics for a class of singular integrals of
quotients with highly degenerate denominators* (`arXiv:2509.21604v1`):

* `Papers.arxiv_2509_21604.toContMDiffRiemannianMetric`: packages a `C^2` Riemannian bundle on
  `M` as a `ContMDiffRiemannianMetric I 2 E (fun x : M ↦ TangentSpace I x)` for
  `asymptoticIntegral`.
* `Papers.arxiv_2509_21604.exists_open_D_property_any`: constructs an open domain `D` satisfying
  `\eqref{D_property}` around `0` whether `\Omega_{\mathrm{loc}}(0) = 0` or
  `\Omega_{\mathrm{loc}}(0) \neq 0`.
* `Papers.arxiv_2509_21604.exists_coord_representation_of_support_subset`: constructs a chart
  neighborhood `U_a \ni a`, a coordinate domain `D` satisfying `\eqref{D_property}`, a `C^5`
  cutoff extension `\Omega_{\mathrm{loc}}`, and for every `C^2` function `g` with
  `\mathrm{tsupport}(g) \subseteq U_a`, a `C^2_c(D)` function `F_g` matching both
  `singularIntegral` and `asymptoticIntegral` via `gram_det_orthogonal_hyperplane_eq` and
  `TauCeti.setLIntegral_riemannianVolume_image_of_subset_chart`.
-/

public section

open Bundle Filter MeasureTheory Metric Module Riemannian.Tensor Set TauCeti
open scoped ContDiff ENNReal InnerProductSpace Manifold Matrix NNReal Topology

noncomputable section

namespace Papers.arxiv_2509_21604

section RiemannianMetricPackage

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x)]

/-- Packages `[RiemannianBundle ...]` and `[IsContMDiffRiemannianBundle I 2 E ...]` on `M` as a
`ContMDiffRiemannianMetric I 2 E (fun x : M ↦ TangentSpace I x)`. -/
def toContMDiffRiemannianMetric :
    ContMDiffRiemannianMetric I 2 E (fun x : M ↦ TangentSpace I x) :=
  Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
    (IB := I) (n := 2) (F := E) (V := fun x : M ↦ TangentSpace I x)

end RiemannianMetricPackage

section DomainAnyCenter

variable {d : ℕ}

/-- Extension of `exists_open_D_property` to arbitrary continuous
`\Omega : \mathbb{R}^d \to \mathbb{R}` (handling both `\Omega(0) = 0` and `\Omega(0) \neq 0`). -/
theorem exists_open_D_property_any
    {Ω : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ : Continuous Ω)
    {r : ℝ} (hr : 0 < r) :
    ∃ r₀ > 0, r₀ ≤ r ∧ ∃ D : Set (EuclideanSpace ℝ (Fin d)),
      IsOpen D ∧
      Metric.ball 0 (r₀ / 3) ⊆ D ∧
      D ⊆ Metric.ball 0 r₀ ∧
      ∀ x ∈ D,
        zeroLevelSet Ω ∩ frontier D = ∅ ∨
        Metric.infDist x (zeroLevelSet Ω ∩ D) < Metric.infDist x (zeroLevelSet Ω ∩ frontier D) := by
  by_cases hΩ0 : Ω 0 = 0
  · obtain ⟨D, hD_open, hsub1, hsub2, hprop⟩ := exists_open_D_property hΩ hΩ0 hr
    exact ⟨r, hr, le_rfl, D, hD_open, hsub1, hsub2, hprop⟩
  · have hopen_ne : IsOpen {y : EuclideanSpace ℝ (Fin d) | Ω y ≠ 0} :=
      isOpen_ne_fun hΩ continuous_const
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hopen_ne 0 hΩ0
    let r₀ := min r (δ / 2)
    have hr₀_pos : 0 < r₀ := lt_min hr (by positivity)
    refine ⟨r₀, hr₀_pos, min_le_left _ _, Metric.ball 0 r₀, Metric.isOpen_ball,
      Metric.ball_subset_ball (by linarith), Subset.rfl, fun _ _ ↦ Or.inl ?_⟩
    rw [frontier_ball 0 hr₀_pos.ne']
    ext z
    simp only [Set.mem_inter_iff, mem_zeroLevelSet,
      Metric.mem_sphere, dist_zero_right, Set.mem_empty_iff_false, iff_false, not_and]
    intro hz0 hzr
    refine hδ_sub (Metric.mem_ball.mpr ?_) hz0
    rw [dist_zero_right, hzr]
    linarith [min_le_right r (δ / 2)]

end DomainAnyCenter

section ChartIntegralIdentities

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [I.Boundaryless] [IsManifold I 1 M]
  [IsManifold I 5 M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x)]

local instance instIsContinuousOfContMDiff2 :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 2)

omit [IsManifold I 5 M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] in
private lemma continuous_covectorNormGrad
    {Ω : M → ℝ} (hΩ : ContMDiff I 𝓘(ℝ) 5 Ω) :
    Continuous (covectorNormGrad (I := I) Ω) := by
  let d := finrank ℝ E
  have _ : IsManifold I (0 + 1) M := (inferInstance : IsManifold I 1 M)
  have _ : IsContMDiffRiemannianBundle I 0 E (fun z : M ↦ TangentSpace I z) :=
    IsContMDiffRiemannianBundle.of_le zero_le_two
  rw [continuous_iff_continuousAt]
  intro α
  have hα_base : α ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet (I := I)]
    exact mem_chart_source H α
  have h_eq : covectorNormGrad (I := I) Ω =ᶠ[𝓝 α] fun w ↦
      Real.sqrt ((fun j : Fin d ↦ mvfderiv I Ω w (chartLocalFrame (I := I) α j w)) ⬝ᵥ
        (chartInvGramMatrix (I := I) α w *ᵥ
          (fun j : Fin d ↦ mvfderiv I Ω w (chartLocalFrame (I := I) α j w)))) := by
    filter_upwards [(trivializationAt E (TangentSpace I) α).open_baseSet.mem_nhds hα_base]
      with w hw
    have hw_chart : w ∈ (chartAt H α).source := by
      rwa [← TangentBundle.trivializationAt_baseSet (I := I)]
    have hsq := norm_sq_eq_dotProduct_chartInvGramMatrix_mulVec α hw_chart
      (mvfderiv I Ω w)
    change ‖rieszDual (I := I) w (mvfderiv I Ω w)‖ = _
    rw [LinearIsometryEquiv.norm_map, ← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hw_cont : ∀ j : Fin d, ContinuousOn
      (fun w ↦ mvfderiv I Ω w (chartLocalFrame (I := I) α j w))
      (trivializationAt E (TangentSpace I) α).baseSet := by
    have hcd_chart : ContDiffOn ℝ 1 (Ω ∘ (extChartAt I α).symm) (extChartAt I α).target := by
      rw [← contMDiffOn_iff_contDiffOn]
      exact (hΩ.of_le (by norm_cast : (1 : ℕ∞ω) ≤ 5)).comp_contMDiffOn
        (contMDiffOn_extChartAt_symm (I := I) (x := α) (n := 1))
    have hfd_cont : ContinuousOn (fderiv ℝ (Ω ∘ (extChartAt I α).symm)) (extChartAt I α).target :=
      hcd_chart.continuousOn_fderiv_of_isOpen (isOpen_extChartAt_target α) le_rfl
    intro j
    have heq_on : EqOn (fun w ↦ mvfderiv I Ω w (chartLocalFrame (I := I) α j w))
        (fun w ↦ fderiv ℝ (Ω ∘ (extChartAt I α).symm) (extChartAt I α w)
          ((Module.finBasis ℝ E) j))
        (trivializationAt E (TangentSpace I) α).baseSet := by
      intro w hw
      have hw_chart : w ∈ (chartAt H α).source := by
        rwa [← TangentBundle.trivializationAt_baseSet (I := I)]
      exact mvfderiv_chartLocalFrame (I := I) α hw_chart
        ((hΩ w).mdifferentiableAt (by decide)) j
    refine ContinuousOn.congr ?_ heq_on
    have hsub_src : (trivializationAt E (TangentSpace I) α).baseSet ⊆ (extChartAt I α).source := by
      rw [TangentBundle.trivializationAt_baseSet (I := I), extChartAt_source]
    exact (hfd_cont.comp ((continuousOn_extChartAt α).mono hsub_src)
      fun w hw ↦ (extChartAt I α).map_source (hsub_src hw)).clm_apply continuousOn_const
  have hsum_cont : ∀ (f : Fin d → M → ℝ),
      (∀ i : Fin d, ContinuousOn (f i) (trivializationAt E (TangentSpace I) α).baseSet) →
      ContinuousOn (fun w ↦ ∑ i : Fin d, f i w)
        (trivializationAt E (TangentSpace I) α).baseSet := by
    intro f hf
    have : (fun w ↦ ∑ i : Fin d, f i w) = ∑ i : Fin d, f i := by ext w; simp
    rw [this]
    exact Finset.sum_induction f
      (fun g ↦ ContinuousOn g (trivializationAt E (TangentSpace I) α).baseSet)
      (fun _ _ hg₁ hg₂ ↦ hg₁.add hg₂) continuousOn_const fun i _ ↦ hf i
  have hdot_cont : ContinuousOn (fun w ↦
      (fun j : Fin d ↦ mvfderiv I Ω w (chartLocalFrame (I := I) α j w)) ⬝ᵥ
        (chartInvGramMatrix (I := I) α w *ᵥ
          (fun j : Fin d ↦ mvfderiv I Ω w (chartLocalFrame (I := I) α j w))))
      (trivializationAt E (TangentSpace I) α).baseSet := by
    simp only [dotProduct, Matrix.mulVec]
    refine hsum_cont _ fun i ↦ (hw_cont i).mul ?_
    refine hsum_cont _ fun j ↦ ?_
    exact (contMDiffOn_chartInvGramMatrix_entry (I := I) (n := 0) α i j).continuousOn.mul
      (hw_cont j)
  exact ((Real.continuous_sqrt.comp_continuousOn hdot_cont).continuousAt
    ((trivializationAt E (TangentSpace I) α).open_baseSet.mem_nhds hα_base)).congr h_eq.symm

omit [IsManifold I 5 M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x)] in
private lemma chartCoordInv_mfderiv_single
    (x₀ a : M) {y : EuclideanSpace ℝ (Fin (finrank ℝ E))}
    (hy_targ : y ∈ chartCoordTarget I x₀ a) (j : Fin (finrank ℝ E)) :
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ E))) I (chartCoordInv I x₀ a) y
      (EuclideanSpace.single j 1) =
      chartLocalFrame (I := I) x₀ j (chartCoordInv I x₀ a y) := by
  let ψ_inv := chartCoordInv I x₀ a
  let ej : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ E))) y := EuclideanSpace.single j 1
  change mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ E))) I (chartCoordInv I x₀ a) y ej = _
  have hx_src : ψ_inv y ∈ (extChartAt I x₀).source := chartCoordInv_mapsTo x₀ a hy_targ
  have hx_chart : ψ_inv y ∈ (chartAt H x₀).source := by rwa [← extChartAt_source (I := I)]
  rw [chartLocalFrame_eq_symmL (I := I) x₀ (ψ_inv y) j,
    TangentBundle.symmL_trivializationAt hx_chart, I.range_eq_univ, mfderivWithin_univ]
  let L_inv : EuclideanSpace ℝ (Fin (finrank ℝ E)) ≃L[ℝ] E := (chartEuclEquiv E).symm
  let c₀ : EuclideanSpace ℝ (Fin (finrank ℝ E)) := chartEuclEquiv E (extChartAt I x₀ a)
  have he_targ : L_inv (y + c₀) ∈ (extChartAt I x₀).target := hy_targ
  have hmd_symm : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I x₀).symm (L_inv (y + c₀)) :=
    ((contMDiffOn_extChartAt_symm (I := I) (x := x₀) (n := 1)).contMDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds he_targ)).mdifferentiableAt one_ne_zero
  have hmd_aff : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ E))) 𝓘(ℝ, E)
      (fun z ↦ L_inv (z + c₀)) y :=
    (L_inv.differentiableAt.comp y
      (differentiableAt_id.add (differentiableAt_const _))).mdifferentiableAt
  have hcomp : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ E))) I (chartCoordInv I x₀ a) y =
      (mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm (L_inv (y + c₀))).comp
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ E))) 𝓘(ℝ, E)
          (fun z ↦ L_inv (z + c₀)) y) :=
    mfderiv_comp (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ E))))
      (I' := 𝓘(ℝ, E)) (I'' := I) y hmd_symm hmd_aff
  have hbasis_eq : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ E))) 𝓘(ℝ, E)
      (fun z ↦ L_inv (z + c₀)) y ej = (Module.finBasis ℝ E) j := by
    have hfd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin (finrank ℝ E)) ↦ L_inv (z + c₀))
        L_inv.toContinuousLinearMap y := by
      rw [← ContinuousLinearMap.comp_id L_inv.toContinuousLinearMap]
      exact L_inv.hasFDerivAt.comp y ((hasFDerivAt_id y).add_const c₀)
    rw [mfderiv_eq_fderiv, hfd.fderiv]
    exact chartEuclEquiv_symm_single j
  have hright_inv : L_inv (y + c₀) = extChartAt I x₀ (ψ_inv y) :=
    ((extChartAt I x₀).right_inv he_targ).symm
  have h1 :
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ E))) I (chartCoordInv I x₀ a) y ej : E) =
        (mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm (L_inv (y + c₀))
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ E))) 𝓘(ℝ, E)
            (fun z ↦ L_inv (z + c₀)) y ej) : E) :=
    congrArg (fun f ↦ (f ej : E)) hcomp
  exact h1.trans (by rw [hbasis_eq, hright_inv]; rfl)

omit [IsManifold I 5 M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x)] in
private lemma chartCoordInv_inner_eq_gram
    (x₀ a : M) {y : EuclideanSpace ℝ (Fin (finrank ℝ E))}
    (hy_targ : y ∈ chartCoordTarget I x₀ a)
    (v₁ v₂ : EuclideanSpace ℝ (Fin (finrank ℝ E))) :
    inner ℝ
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ E))) I (chartCoordInv I x₀ a) y v₁)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ E))) I (chartCoordInv I x₀ a) y v₂) =
      v₁.ofLp ⬝ᵥ (chartGramMatrix (I := I) x₀ (chartCoordInv I x₀ a y) *ᵥ v₂.ofLp) := by
  let d := finrank ℝ E
  let Dφ := mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) I (chartCoordInv I x₀ a) y
  let ej : Fin d → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) y :=
    fun i ↦ EuclideanSpace.single i 1
  have hv1 : (v₁ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) y) =
      ∑ i : Fin d, v₁.ofLp i • ej i := by
    change v₁ = ∑ i : Fin d, v₁.ofLp i • EuclideanSpace.single i 1
    ext i
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    change v₁.ofLp i = ∑ k : Fin d, v₁.ofLp k * (Pi.single k (1 : ℝ) : Fin d → ℝ) i
    simp [Pi.single_apply]
  have hv2 : (v₂ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) y) =
      ∑ j : Fin d, v₂.ofLp j • ej j := by
    change v₂ = ∑ j : Fin d, v₂.ofLp j • EuclideanSpace.single j 1
    ext j
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    change v₂.ofLp j = ∑ k : Fin d, v₂.ofLp k * (Pi.single k (1 : ℝ) : Fin d → ℝ) j
    simp [Pi.single_apply]
  have hD1 : Dφ v₁ =
      ∑ i : Fin d, v₁.ofLp i • chartLocalFrame (I := I) x₀ i (chartCoordInv I x₀ a y) := by
    conv_lhs => rw [hv1]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, chartCoordInv_mfderiv_single x₀ a hy_targ i]
  have hD2 : Dφ v₂ =
      ∑ j : Fin d, v₂.ofLp j • chartLocalFrame (I := I) x₀ j (chartCoordInv I x₀ a y) := by
    conv_lhs => rw [hv2]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, chartCoordInv_mfderiv_single x₀ a hy_targ j]
  change inner ℝ (Dφ v₁) (Dφ v₂) = _
  rw [hD1, hD2, sum_inner]
  simp only [dotProduct, Matrix.mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_left, inner_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_smul_right, ← chartGramMatrix_apply]
  ring

omit [I.Boundaryless] [IsManifold I 5 M] in
private lemma ambient_singularIntegral_eq_localChart
    (x₀ a : M)
    {D : Set (EuclideanSpace ℝ (Fin (finrank ℝ E)))} (hD_open : IsOpen D)
    (hD_bdd : Bornology.IsBounded D)
    (hD_target : D ⊆ chartCoordTarget I x₀ a)
    {K_D : Set (EuclideanSpace ℝ (Fin (finrank ℝ E)))}
    (hK_D : IsCompact K_D) (hK_D_sub : K_D ⊆ D)
    {Ω : M → ℝ} (hΩ : ContMDiff I 𝓘(ℝ) 5 Ω)
    {Ω_loc : EuclideanSpace ℝ (Fin (finrank ℝ E)) → ℝ} (hΩ_loc : ContDiff ℝ 5 Ω_loc)
    (hΩ_agree : ∀ y ∈ D, Ω_loc y = Ω (chartCoordInv I x₀ a y))
    {g : M → ℝ} (hg : ContMDiff I 𝓘(ℝ) 2 g)
    (hg_supp : tsupport g ⊆ chartCoordInv I x₀ a '' K_D)
    {F_g : EuclideanSpace ℝ (Fin (finrank ℝ E)) → ℝ} (hFg_cont : Continuous F_g)
    (hFg_agree : ∀ y ∈ D,
      F_g y = g (chartCoordInv I x₀ a y) * chartVolumeDensity (I := I) x₀ (chartCoordInv I x₀ a y))
    (ρ ν : ℝ) (hν : ν ≠ 0) :
    singularIntegral I M g Ω ρ ν = localChartSingularIntegral D Ω_loc F_g ρ ν := by
  let d := finrank ℝ E
  let ψ_inv := chartCoordInv I x₀ a
  have _ : IsLocallyFiniteMeasure (TauCeti.riemannianVolume I M) :=
    TauCeti.isLocallyFiniteMeasure_riemannianVolume
  let c₀ : EuclideanSpace ℝ (Fin d) := chartEuclEquiv E (extChartAt I x₀ a)
  let A_aff : E → EuclideanSpace ℝ (Fin d) := fun e ↦ chartEuclEquiv E e - c₀
  let A_inv : EuclideanSpace ℝ (Fin d) → E := fun y ↦ (chartEuclEquiv E).symm (y + c₀)
  have hA_left : ∀ e : E, A_inv (A_aff e) = e := fun e ↦ by simp [A_inv, A_aff, sub_add_cancel]
  have hA_right : ∀ y : EuclideanSpace ℝ (Fin d), A_aff (A_inv y) = y := fun y ↦ by
    simp [A_inv, A_aff, add_sub_cancel_right]
  let Ω_E : Set E := A_inv '' D
  have hΩ_E_open : IsOpen Ω_E := by
    have heq : Ω_E = A_aff ⁻¹' D := by
      ext e
      simp only [Ω_E, Set.mem_image, Set.mem_preimage]
      exact ⟨fun ⟨y, hy, hey⟩ ↦ by rw [← hey, hA_right]; exact hy,
        fun he ↦ ⟨A_aff e, he, hA_left e⟩⟩
    rw [heq]
    exact hD_open.preimage ((chartEuclEquiv E).continuous.sub continuous_const)
  have hΩ_E_sub : Ω_E ⊆ (extChartAt I x₀).target := by
    rintro _ ⟨y, hy, rfl⟩
    exact hD_target hy
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  have hA_mp : MeasurePreserving A_aff (Module.finBasis ℝ E).addHaar volume := by
    have hcomp : A_aff = (fun y : EuclideanSpace ℝ (Fin d) ↦ y - c₀) ∘ chartEuclEquiv E := rfl
    rw [hcomp]
    refine MeasurePreserving.comp ?_
      ⟨(chartEuclEquiv E).continuous.measurable, map_chartEuclEquiv_addHaar⟩
    exact measurePreserving_sub_right volume c₀
  have hA_emb : MeasurableEmbedding A_aff :=
    ⟨fun e₁ e₂ h ↦ by simpa [hA_left] using congrArg A_inv h,
      ((chartEuclEquiv E).continuous.sub continuous_const).measurable, fun s hs ↦ by
        have him : A_aff '' s = A_inv ⁻¹' s := by
          ext y
          simp only [Set.mem_image, Set.mem_preimage]
          exact ⟨fun ⟨e, he, hey⟩ ↦ by rw [← hey, hA_left]; exact he,
            fun hy ↦ ⟨A_inv y, hy, hA_right y⟩⟩
        rw [him]
        exact hs.preimage
          ((chartEuclEquiv E).symm.continuous.comp (continuous_add_const _)).measurable⟩
  have hK_M_comp : IsCompact (ψ_inv '' K_D) :=
    hK_D.image_of_continuousOn
      ((continuousOn_chartCoordInv x₀ a).mono (hK_D_sub.trans hD_target))
  let f_M : M → ℝ := fun x ↦ (g x * Real.cos (ρ * ν⁻¹ * Ω x)) / (Ω x ^ 2 + ν ^ 2)
  have hf_M_cont : Continuous f_M := by
    refine ((hg.continuous.mul
      (Real.continuous_cos.comp (continuous_const.mul hΩ.continuous))).div
      ((hΩ.continuous.pow 2).add continuous_const) fun x ↦ ?_)
    have : 0 < ν ^ 2 := sq_pos_of_ne_zero hν
    linarith [sq_nonneg (Ω x)]
  have hf_M_tsupp_sub : tsupport f_M ⊆ ψ_inv '' K_D := by
    refine closure_minimal (Function.support_subset_iff'.mpr fun x hx ↦ ?_) hK_M_comp.isClosed
    have hg0 : g x = 0 :=
      image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (hg_supp hmem)
    simp [f_M, hg0]
  have hf_M_comp_supp : HasCompactSupport f_M :=
    hK_M_comp.of_isClosed_subset (isClosed_tsupport f_M) hf_M_tsupp_sub
  have hf_M_supp_chart : Function.support f_M ⊆
      (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' Ω_E := by
    intro x hx
    obtain ⟨y, hyK, rfl⟩ := hf_M_tsupp_sub (subset_tsupport f_M hx)
    have hyD : y ∈ D := hK_D_sub hyK
    refine ⟨chartCoordInv_mapsTo x₀ a (hD_target hyD), ?_⟩
    rw [Set.mem_preimage]
    refine ⟨y, hyD, ?_⟩
    change (chartEuclEquiv E).symm (y + chartEuclEquiv E (extChartAt I x₀ a)) =
      extChartAt I x₀ ((extChartAt I x₀).symm ((chartEuclEquiv E).symm
        (y + chartEuclEquiv E (extChartAt I x₀ a))))
    rw [(extChartAt I x₀).right_inv (hD_target hyD)]
  let f_loc : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
    (F_g y * Real.cos (ρ * ν⁻¹ * Ω_loc y)) / (Ω_loc y ^ 2 + ν ^ 2)
  have hf_loc_cont : Continuous f_loc := by
    refine ((hFg_cont.mul
      (Real.continuous_cos.comp (continuous_const.mul hΩ_loc.continuous))).div
      ((hΩ_loc.continuous.pow 2).add continuous_const) fun y ↦ ?_)
    have : 0 < ν ^ 2 := sq_pos_of_ne_zero hν
    linarith [sq_nonneg (Ω_loc y)]
  have hf_loc_int_D : IntegrableOn f_loc D :=
    (hf_loc_cont.continuousOn.integrableOn_compact hD_bdd.isCompact_closure).mono_set
      subset_closure
  have hpos_part : ∀ (hM : M → ℝ) (hloc : EuclideanSpace ℝ (Fin d) → ℝ),
      Continuous hM → Continuous hloc → HasCompactSupport hM →
      Function.support hM ⊆ (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' Ω_E →
      (∀ x, 0 ≤ hM x) → (∀ y, 0 ≤ hloc y) →
      (∀ y ∈ D, chartVolumeDensity (I := I) x₀ (ψ_inv y) * hM (ψ_inv y) = hloc y) →
      ∫ x, hM x ∂TauCeti.riemannianVolume I M = ∫ y in D, hloc y := by
    intro hM hloc hhM_cont hhloc_cont hhM_cs hhM_supp hhM_nn hhloc_nn hh_agree
    have hhM_int : Integrable hM (TauCeti.riemannianVolume I M) :=
      hhM_cont.integrable_of_hasCompactSupport hhM_cs
    have hhloc_int : IntegrableOn hloc D :=
      (hhloc_cont.continuousOn.integrableOn_compact hD_bdd.isCompact_closure).mono_set
        subset_closure
    have h1 := TauCeti.ofReal_integral_riemannianVolume_eq_of_support_subset (I := I) x₀
      hΩ_E_open hΩ_E_sub hhM_nn hhM_int hhM_supp
    have h2 : ∫⁻ e in Ω_E, ENNReal.ofReal (chartVolumeDensity (I := I) x₀
          ((extChartAt I x₀).symm e) * hM ((extChartAt I x₀).symm e))
          ∂(Module.finBasis ℝ E).addHaar =
        ∫⁻ y in D, ENNReal.ofReal (hloc y) := by
      have him : A_aff ⁻¹' D = Ω_E := by
        ext e
        simp only [Ω_E, Set.mem_image, Set.mem_preimage]
        exact ⟨fun he ↦ ⟨A_aff e, he, hA_left e⟩,
          fun ⟨y, hy, hey⟩ ↦ by rw [← hey, hA_right]; exact hy⟩
      rw [← hA_mp.map_eq,
        setLIntegral_map (f := fun y ↦ ENNReal.ofReal (hloc y)) hD_open.measurableSet
          (ENNReal.measurable_ofReal.comp hhloc_cont.measurable) hA_emb.measurable,
        him]
      refine setLIntegral_congr_fun hΩ_E_open.measurableSet fun e he ↦ ?_
      obtain ⟨y, hyD, rfl⟩ := he
      rw [hA_right y]
      have hsymm_eq : (extChartAt I x₀).symm (A_inv y) = ψ_inv y := rfl
      rw [hsymm_eq, hh_agree y hyD]
    rw [h2, ← ofReal_integral_eq_lintegral_ofReal hhloc_int (ae_of_all _ hhloc_nn)] at h1
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hhM_nn)
      (setIntegral_nonneg hD_open.measurableSet fun y _ ↦ hhloc_nn y)).mp h1
  have hM_split : ∀ x, f_M x = max (f_M x) 0 - max (-f_M x) 0 := by
    intro x
    rcases le_total 0 (f_M x) with h | h
    · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
  have hloc_split : ∀ y, f_loc y = max (f_loc y) 0 - max (-f_loc y) 0 := by
    intro y
    rcases le_total 0 (f_loc y) with h | h
    · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
  have hpos_int : ∫ x, max (f_M x) 0 ∂TauCeti.riemannianVolume I M =
      ∫ y in D, max (f_loc y) 0 := by
    refine hpos_part (fun x ↦ max (f_M x) 0) (fun y ↦ max (f_loc y) 0)
      (hf_M_cont.max continuous_const) (hf_loc_cont.max continuous_const)
      (hf_M_comp_supp.mono' (fun x hx ↦ by
        simp only [Function.mem_support, ne_eq, max_eq_right_iff, not_le] at hx
        exact subset_tsupport f_M (ne_of_gt hx)))
      (fun x hx ↦ hf_M_supp_chart (by
        simp only [Function.mem_support, ne_eq, max_eq_right_iff, not_le] at hx
        exact ne_of_gt hx))
      (fun _ ↦ le_max_right _ _) (fun _ ↦ le_max_right _ _) fun y hyD ↦ ?_
    rw [mul_max_of_nonneg _ _ (TauCeti.chartVolumeDensity_nonneg x₀ (ψ_inv y)), mul_zero]
    congr 1
    dsimp only [f_M, f_loc]
    rw [hFg_agree y hyD, hΩ_agree y hyD]
    ring
  have hneg_int : ∫ x, max (-f_M x) 0 ∂TauCeti.riemannianVolume I M =
      ∫ y in D, max (-f_loc y) 0 := by
    refine hpos_part (fun x ↦ max (-f_M x) 0) (fun y ↦ max (-f_loc y) 0)
      (hf_M_cont.neg.max continuous_const) (hf_loc_cont.neg.max continuous_const)
      (hf_M_comp_supp.mono' (fun x hx ↦ by
        simp only [Function.mem_support, ne_eq, max_eq_right_iff, not_le, neg_pos] at hx
        exact subset_tsupport f_M (ne_of_lt hx)))
      (fun x hx ↦ hf_M_supp_chart (by
        simp only [Function.mem_support, ne_eq, max_eq_right_iff, not_le, neg_pos] at hx
        exact ne_of_lt hx))
      (fun _ ↦ le_max_right _ _) (fun _ ↦ le_max_right _ _) fun y hyD ↦ ?_
    rw [mul_max_of_nonneg _ _ (TauCeti.chartVolumeDensity_nonneg x₀ (ψ_inv y)), mul_zero]
    congr 1
    dsimp only [f_M, f_loc]
    rw [hFg_agree y hyD, hΩ_agree y hyD]
    ring
  rw [localChartSingularIntegral_def]
  change ∫ x, f_M x ∂TauCeti.riemannianVolume I M = ∫ y in D, f_loc y
  have hfM_pos_int : Integrable (fun x ↦ max (f_M x) 0) (TauCeti.riemannianVolume I M) :=
    (hf_M_cont.max continuous_const).integrable_of_hasCompactSupport
      (hf_M_comp_supp.mono' (fun x hx ↦ by
        simp only [Function.mem_support, ne_eq, max_eq_right_iff, not_le] at hx
        exact subset_tsupport f_M (ne_of_gt hx)))
  have hfM_neg_int : Integrable (fun x ↦ max (-f_M x) 0) (TauCeti.riemannianVolume I M) :=
    (hf_M_cont.neg.max continuous_const).integrable_of_hasCompactSupport
      (hf_M_comp_supp.mono' (fun x hx ↦ by
        simp only [Function.mem_support, ne_eq, max_eq_right_iff, not_le, Pi.neg_apply,
          neg_pos] at hx
        exact subset_tsupport f_M (ne_of_lt hx)))
  have hD_vol : volume D ≠ ⊤ := hD_bdd.measure_lt_top.ne
  have hfloc_pos_int : IntegrableOn (fun y ↦ max (f_loc y) 0) D :=
    hf_loc_int_D.sup (integrableOn_const hD_vol)
  have hfloc_neg_int : IntegrableOn (fun y ↦ max (-f_loc y) 0) D :=
    hf_loc_int_D.neg.sup (integrableOn_const hD_vol)
  have hfM_eq : ∫ x, f_M x ∂TauCeti.riemannianVolume I M =
      ∫ x, (max (f_M x) 0 - max (-f_M x) 0) ∂TauCeti.riemannianVolume I M :=
    integral_congr_ae (ae_of_all _ hM_split)
  have hfloc_eq : ∫ y in D, f_loc y =
      ∫ y in D, (max (f_loc y) 0 - max (-f_loc y) 0) :=
    setIntegral_congr_ae hD_open.measurableSet (ae_of_all _ fun y _ ↦ hloc_split y)
  rw [hfM_eq, hfloc_eq,
    integral_sub hfM_pos_int hfM_neg_int,
    integral_sub hfloc_pos_int hfloc_neg_int,
    hpos_int, hneg_int]

omit [MeasurableSpace M] [BorelSpace M] in
private lemma hypersurface_asymptoticIntegral_eq_localChart
    (x₀ a : M)
    {D : Set (EuclideanSpace ℝ (Fin (finrank ℝ E)))} (hD_open : IsOpen D)
    (hD_target : D ⊆ chartCoordTarget I x₀ a)
    {Ω : M → ℝ} (hΩ : ContMDiff I 𝓘(ℝ) 5 Ω)
    {Ω_loc : EuclideanSpace ℝ (Fin (finrank ℝ E)) → ℝ} (hΩ_loc : ContDiff ℝ 5 Ω_loc)
    (hΩ_agree : ∀ y ∈ D, Ω_loc y = Ω (chartCoordInv I x₀ a y))
    {g : M → ℝ} (hg : ContMDiff I 𝓘(ℝ) 2 g)
    (hg_supp : tsupport g ⊆ chartCoordInv I x₀ a '' D)
    {F_g : EuclideanSpace ℝ (Fin (finrank ℝ E)) → ℝ}
    (hFg_agree : ∀ y ∈ D,
      F_g y = g (chartCoordInv I x₀ a y) *
        chartVolumeDensity (I := I) x₀ (chartCoordInv I x₀ a y))
    (hqloc_int : Integrable
      (fun y : regularZeroEuclidean D Ω_loc ↦ F_g y.1 / ‖normalVec Ω_loc y.1‖)
      (euclideanHypersurfaceMeasure hD_open hΩ_loc)) :
    asymptoticIntegral I M (toContMDiffRiemannianMetric) g Ω hΩ =
      localChartAsymptoticIntegral hD_open hΩ_loc F_g ∧
    Integrable (fun y : regularZeroSet I Ω ↦ g y.1 / covectorNormGrad (I := I) Ω y.1)
      (regularZeroVolume (toContMDiffRiemannianMetric) hΩ) := by
  let d := finrank ℝ E
  let ψ := chartCoordMap I x₀ a
  let ψ_inv := chartCoordInv I x₀ a
  let g_met := toContMDiffRiemannianMetric (I := I) (E := E) (M := M)
  let N_S := regularZeroSet I Ω
  let N_loc := regularZeroEuclidean D Ω_loc
  let _ := regularZeroChartedSpace hΩ
  have _ := isManifold_regularZeroSet hΩ
  have _ : IsManifold 𝓘(ℝ, Fin (finrank ℝ E - finrank ℝ ℝ) → ℝ) 1 N_S :=
    (isManifold_regularZeroSet hΩ).of_le (by norm_cast)
  let _ : MeasurableSpace N_S := borel N_S
  have _ : BorelSpace N_S := ⟨rfl⟩
  let _ : RiemannianBundle (fun x : N_S ↦
      TangentSpace 𝓘(ℝ, Fin (finrank ℝ E - finrank ℝ ℝ) → ℝ) x) :=
    ⟨(regularZeroRiemannianMetric g_met hΩ).toRiemannianMetric⟩
  have h2_S : IsContMDiffRiemannianBundle 𝓘(ℝ, Fin (finrank ℝ E - finrank ℝ ℝ) → ℝ) 2
      (Fin (finrank ℝ E - finrank ℝ ℝ) → ℝ)
      (fun x : N_S ↦ TangentSpace 𝓘(ℝ, Fin (finrank ℝ E - finrank ℝ ℝ) → ℝ) x) :=
    ⟨fun x ↦ (regularZeroRiemannianMetric g_met hΩ).inner x,
      (regularZeroRiemannianMetric g_met hΩ).contMDiff, fun _ _ _ ↦ rfl⟩
  have _ : IsContinuousRiemannianBundle (Fin (finrank ℝ E - finrank ℝ ℝ) → ℝ)
      (fun x : N_S ↦ TangentSpace 𝓘(ℝ, Fin (finrank ℝ E - finrank ℝ ℝ) → ℝ) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := 𝓘(ℝ, Fin (finrank ℝ E - finrank ℝ ℝ) → ℝ)) (n := 2)
  have _ : SecondCountableTopology N_S := inferInstance
  have _ : IsLocallyFiniteMeasure (regularZeroVolume g_met hΩ) := by
    change IsLocallyFiniteMeasure
      (TauCeti.riemannianVolume 𝓘(ℝ, Fin (finrank ℝ E - finrank ℝ ℝ) → ℝ) N_S)
    exact TauCeti.isLocallyFiniteMeasure_riemannianVolume
  let _ := euclideanHypersurfaceChartedSpace hD_open hΩ_loc
  have _ := isManifold_regularZeroEuclidean hD_open hΩ_loc
  have _ : IsManifold 𝓘(ℝ, Fin (d - 1) → ℝ) 1 N_loc :=
    (isManifold_regularZeroEuclidean hD_open hΩ_loc).of_le (by norm_cast)
  let _ : MeasurableSpace N_loc := borel N_loc
  have _ : BorelSpace N_loc := ⟨rfl⟩
  let _ : RiemannianBundle (fun y : N_loc ↦ TangentSpace 𝓘(ℝ, Fin (d - 1) → ℝ) y) :=
    ⟨(euclideanHypersurfaceMetric hD_open hΩ_loc).toRiemannianMetric⟩
  have h2_loc : IsContMDiffRiemannianBundle 𝓘(ℝ, Fin (d - 1) → ℝ) 2 (Fin (d - 1) → ℝ)
      (fun y : N_loc ↦ TangentSpace 𝓘(ℝ, Fin (d - 1) → ℝ) y) :=
    ⟨fun y ↦ (euclideanHypersurfaceMetric hD_open hΩ_loc).inner y,
      (euclideanHypersurfaceMetric hD_open hΩ_loc).contMDiff, fun _ _ _ ↦ rfl⟩
  have _ : IsContinuousRiemannianBundle (Fin (d - 1) → ℝ)
      (fun y : N_loc ↦ TangentSpace 𝓘(ℝ, Fin (d - 1) → ℝ) y) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := 𝓘(ℝ, Fin (d - 1) → ℝ)) (n := 2)
  have _ : SecondCountableTopology N_loc := inferInstance
  have _ : IsLocallyFiniteMeasure (euclideanHypersurfaceMeasure hD_open hΩ_loc) := by
    rw [euclideanHypersurfaceMeasure_eq_riemannianVolume hD_open hΩ_loc]
    exact TauCeti.isLocallyFiniteMeasure_riemannianVolume
  have hemb_S := isSmoothEmbedding_coe_regularZeroSet hΩ
  have hemb_loc := isSmoothEmbedding_coe_regularZeroEuclidean hD_open hΩ_loc
  have hι_mem : ∀ y : N_loc, ψ_inv y.1 ∈ N_S := by
    intro y
    rw [mem_regularZeroSet]
    refine ⟨?_, ?_⟩
    · rw [← hΩ_agree y.1 y.2.1]; exact y.2.2.1
    · intro hmv0
      apply y.2.2.2
      have hΩ_at : MDifferentiableAt I 𝓘(ℝ) Ω (ψ_inv y.1) :=
        (hΩ (ψ_inv y.1)).mdifferentiableAt (by decide)
      have hψinv_at : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) I ψ_inv y.1 :=
        ((contMDiffOn_chartCoordInv x₀ a).contMDiffAt
          ((isOpen_chartCoordTarget x₀ a).mem_nhds (hD_target y.2.1))).mdifferentiableAt
          (by decide)
      have hcomp := mvfderiv_comp y.1 hΩ_at hψinv_at
      have hev : (Ω ∘ ψ_inv) =ᶠ[𝓝 y.1] Ω_loc := by
        filter_upwards [hD_open.mem_nhds y.2.1] with z hz
        exact (hΩ_agree z hz).symm
      have hmv_loc : mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) Ω_loc y.1 = 0 := by
        rw [← hev.mvfderiv_eq, hcomp, hmv0]
        simp
      have hfd0 : fderiv ℝ Ω_loc y.1 = 0 := by
        ext w
        let wt : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) y.1 := w
        have h0 := congrArg (fun L ↦ L wt) hmv_loc
        rw [mvfderiv_eq_fderiv] at h0
        exact h0
      unfold gradient
      rw [hfd0, map_zero]
  let ι_chart : N_loc → N_S := fun y ↦ ⟨ψ_inv y.1, hι_mem y⟩
  have hι_inj : Function.Injective ι_chart := by
    intro y₁ y₂ h12
    have hval : ψ_inv y₁.1 = ψ_inv y₂.1 := congrArg Subtype.val h12
    have hy12 : y₁.1 = y₂.1 := by
      have hψ := congrArg ψ hval
      dsimp only [ψ, ψ_inv] at hψ
      rwa [chartCoordMap_rightInv (hD_target y₁.2.1),
        chartCoordMap_rightInv (hD_target y₂.2.1)] at hψ
    exact Subtype.ext hy12
  have hι_diff : ContMDiff 𝓘(ℝ, Fin (d - 1) → ℝ)
      𝓘(ℝ, Fin (finrank ℝ E - finrank ℝ ℝ) → ℝ) 1 ι_chart := by
    rw [(hemb_S.of_le (by norm_cast : (1 : ℕ∞ω) ≤ 5)).contMDiff_iff_comp]
    have hcomp : (Subtype.val : N_S → M) ∘ ι_chart =
        ψ_inv ∘ (Subtype.val : N_loc → EuclideanSpace ℝ (Fin d)) := rfl
    rw [hcomp]
    exact ((contMDiffOn_chartCoordInv x₀ a).of_le (by norm_cast : (1 : ℕ∞ω) ≤ 5)).comp_contMDiff
      (hemb_loc.contMDiff.of_le (by norm_cast : (1 : ℕ∞ω) ≤ 5))
      fun y ↦ hD_target y.2.1
  have hψD_open : IsOpen (ψ_inv '' D) := by
    have heq : ψ_inv '' D = (extChartAt I x₀).source ∩ ψ ⁻¹' D := by
      ext x
      simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
      refine ⟨?_, fun ⟨hx_src, hxD⟩ ↦ ⟨ψ x, hxD, chartCoordInv_leftInv hx_src⟩⟩
      rintro ⟨y, hyD, rfl⟩
      refine ⟨chartCoordInv_mapsTo x₀ a (hD_target hyD), ?_⟩
      dsimp only [ψ, ψ_inv]
      rwa [chartCoordMap_rightInv (hD_target hyD)]
    rw [heq]
    exact (continuousOn_chartCoordMap x₀ a).isOpen_inter_preimage
      (isOpen_extChartAt_source x₀) hD_open
  have hι_range : Set.range ι_chart = {x : N_S | x.1 ∈ ψ_inv '' D} := by
    ext x
    simp only [ι_chart, Set.mem_range, Set.mem_ofPred_eq, Set.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨y, rfl⟩
      exact ⟨y.1, y.2.1, rfl⟩
    · rintro ⟨y₁, hy₁D, hx_eq⟩
      have hx_src : x.1 ∈ (extChartAt I x₀).source :=
        hx_eq ▸ chartCoordInv_mapsTo x₀ a (hD_target hy₁D)
      have hy₁_eq : ψ x.1 = y₁ := by
        rw [← hx_eq]
        exact chartCoordMap_rightInv (hD_target hy₁D)
      have hΩloc0 : Ω_loc y₁ = 0 := by
        rw [hΩ_agree y₁ hy₁D]
        change Ω (ψ_inv y₁) = 0
        rw [hx_eq]
        exact ((mem_regularZeroSet I).mp x.2).1
      have hgrad_ne : gradient Ω_loc y₁ ≠ 0 := by
        intro hg0
        apply ((mem_regularZeroSet I).mp x.2).2
        have hfd0 : fderiv ℝ Ω_loc y₁ = 0 := by
          have := congrArg (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))) hg0
          simpa [gradient] using this
        have hψ_at : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ψ x.1 :=
          ((contMDiffOn_chartCoordMap x₀ a).contMDiffAt
            ((isOpen_extChartAt_source x₀).mem_nhds hx_src)).mdifferentiableAt (by decide)
        have hψ_cont_at : ContinuousAt ψ x.1 :=
          (continuousOn_chartCoordMap x₀ a).continuousAt
            ((isOpen_extChartAt_source x₀).mem_nhds hx_src)
        have hev : (Ω_loc ∘ ψ) =ᶠ[𝓝 x.1] Ω := by
          filter_upwards [(isOpen_extChartAt_source x₀).mem_nhds hx_src,
            hψ_cont_at.preimage_mem_nhds (hD_open.mem_nhds (hy₁_eq ▸ hy₁D))] with z hz_src hzD
          exact (hΩ_agree (ψ z) hzD).trans (congrArg Ω (chartCoordInv_leftInv hz_src))
        have hΩ_loc_at : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ) Ω_loc (ψ x.1) :=
          ((hΩ_loc.differentiable (by decide)).differentiableAt (x := ψ x.1)).mdifferentiableAt
        have hmv_zero : mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) Ω_loc (ψ x.1) = 0 := by
          ext w
          rw [mvfderiv_eq_fderiv, hy₁_eq, hfd0]
          rfl
        rw [← hev.mvfderiv_eq, mvfderiv_comp x.1 hΩ_loc_at hψ_at, hmv_zero,
          ContinuousLinearMap.zero_comp]
      exact ⟨⟨y₁, hy₁D, hΩloc0, hgrad_ne⟩, Subtype.ext hx_eq⟩
  have hι_open_emb : Topology.IsOpenEmbedding ι_chart := by
    have hrange_open : IsOpen (Set.range ι_chart) := by
      rw [hι_range]
      exact continuous_subtype_val.isOpen_preimage _ hψD_open
    let inv_R : Set.range ι_chart → N_loc := fun x ↦ ⟨ψ x.1.1, by
      obtain ⟨y₀, hy₀⟩ := x.2
      have hval : ψ_inv y₀.1 = x.1.1 := congrArg Subtype.val hy₀
      have hy_eq : ψ x.1.1 = y₀.1 := by
        rw [← hval]
        exact chartCoordMap_rightInv (hD_target y₀.2.1)
      rw [hy_eq]
      exact y₀.2⟩
    have hcont_inv : Continuous inv_R := by
      refine Continuous.subtype_mk ?_ _
      refine (continuousOn_chartCoordMap x₀ a).comp_continuous
        (continuous_subtype_val.comp continuous_subtype_val) fun x ↦ ?_
      obtain ⟨y₀, hy₀⟩ := x.2
      have hval : ψ_inv y₀.1 = x.1.1 := congrArg Subtype.val hy₀
      rw [← hval]
      exact chartCoordInv_mapsTo x₀ a (hD_target y₀.2.1)
    let h_homeo : N_loc ≃ₜ Set.range ι_chart :=
      { toFun := Set.rangeFactorization ι_chart
        invFun := inv_R
        left_inv := fun y ↦ Subtype.ext (chartCoordMap_rightInv (hD_target y.2.1))
        right_inv := fun x ↦ by
          obtain ⟨y₀, hy₀⟩ := x.2
          have hval : ψ_inv y₀.1 = x.1.1 := congrArg Subtype.val hy₀
          refine Subtype.ext (Subtype.ext ?_)
          change ψ_inv (ψ x.1.1) = x.1.1
          exact chartCoordInv_leftInv (hval ▸ chartCoordInv_mapsTo x₀ a (hD_target y₀.2.1))
        continuous_toFun := hι_diff.continuous.subtype_mk _
        continuous_invFun := hcont_inv }
    exact hrange_open.isOpenEmbedding_subtypeVal.comp h_homeo.isOpenEmbedding
  have hι_meas_emb : MeasurableEmbedding ι_chart := hι_open_emb.measurableEmbedding
  have hdim_eq : Module.finrank ℝ (Fin (d - 1) → ℝ) =
      Module.finrank ℝ (Fin (finrank ℝ E - finrank ℝ ℝ) → ℝ) := by
    simp [d, finrank_self]
  let b_param := Pi.basisFun ℝ (Fin (d - 1))
  have hjac_pt : ∀ (y₀ : N_loc) {u : Fin (d - 1) → ℝ},
      u ∈ (extChartAt 𝓘(ℝ, Fin (d - 1) → ℝ) y₀).target →
      let y := (extChartAt 𝓘(ℝ, Fin (d - 1) → ℝ) y₀).symm u
      TauCeti.riemannianJacobian (I := 𝓘(ℝ, Fin (finrank ℝ E - finrank ℝ ℝ) → ℝ))
        b_param (ι_chart ∘ (extChartAt 𝓘(ℝ, Fin (d - 1) → ℝ) y₀).symm) u *
        ‖normalVec Ω_loc y.1‖ =
      chartVolumeDensity (I := I) x₀ (ψ_inv y.1) *
        covectorNormGrad (I := I) Ω (ψ_inv y.1) *
        TauCeti.riemannianJacobian (I := 𝓘(ℝ, Fin (d - 1) → ℝ))
          b_param (extChartAt 𝓘(ℝ, Fin (d - 1) → ℝ) y₀).symm u := by
    intro y₀ u hu y
    let e_loc := extChartAt 𝓘(ℝ, Fin (d - 1) → ℝ) y₀
    let φ_val : (Fin (d - 1) → ℝ) → EuclideanSpace ℝ (Fin d) := fun w ↦ (e_loc.symm w).1
    have hφ_cd : ContDiffAt ℝ 1 φ_val u :=
      contMDiffAt_iff_contDiffAt.mp
        (((hemb_loc.contMDiff.of_le (by norm_cast : (1 : ℕ∞ω) ≤ 5)) (e_loc.symm u)).comp u
          ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, Fin (d - 1) → ℝ)) (n := 1) y₀).contMDiffAt
            ((isOpen_extChartAt_target y₀).mem_nhds hu)))
    have hsymm_inj : Function.Injective
        (mfderiv 𝓘(ℝ, Fin (d - 1) → ℝ) 𝓘(ℝ, Fin (d - 1) → ℝ) e_loc.symm u) := by
      have he_cd : ContMDiffOn 𝓘(ℝ, Fin (d - 1) → ℝ) 𝓘(ℝ, Fin (d - 1) → ℝ) 1 e_loc
          e_loc.source := by
        rw [extChartAt_source]
        exact contMDiffOn_extChartAt (I := 𝓘(ℝ, Fin (d - 1) → ℝ)) (x := y₀) (n := 1)
      have hmd_e : MDifferentiableAt 𝓘(ℝ, Fin (d - 1) → ℝ) 𝓘(ℝ, Fin (d - 1) → ℝ) e_loc
          (e_loc.symm u) :=
        (he_cd.contMDiffAt
          ((isOpen_extChartAt_source y₀).mem_nhds (e_loc.map_target hu))).mdifferentiableAt
            one_ne_zero
      have hmd_esymm : MDifferentiableAt 𝓘(ℝ, Fin (d - 1) → ℝ) 𝓘(ℝ, Fin (d - 1) → ℝ)
          e_loc.symm u :=
        ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, Fin (d - 1) → ℝ)) (n := 1) y₀).contMDiffAt
          ((isOpen_extChartAt_target y₀).mem_nhds hu)).mdifferentiableAt one_ne_zero
      have hev : e_loc ∘ e_loc.symm =ᶠ[𝓝 u] id := by
        filter_upwards [(isOpen_extChartAt_target y₀).mem_nhds hu] with w hw
        exact e_loc.right_inv hw
      have h1 := hmd_e.hasMFDerivAt.comp u hmd_esymm.hasMFDerivAt
      have hid := (h1.congr_of_eventuallyEq hev.symm).mfderiv
      rw [mfderiv_id] at hid
      exact Function.HasLeftInverse.injective ⟨_, fun w ↦ by
        have := congrArg (fun f ↦ f w) hid.symm
        exact this⟩
    let L₁ := mfderiv 𝓘(ℝ, Fin (d - 1) → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) φ_val u
    have hL₁_eq_fderiv : ∀ du : Fin (d - 1) → ℝ, L₁ du = fderiv ℝ φ_val u du := fun du ↦ by
      change mfderiv 𝓘(ℝ, Fin (d - 1) → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) φ_val u
        (du : TangentSpace 𝓘(ℝ, Fin (d - 1) → ℝ) u) = _
      rw [mfderiv_eq_fderiv]
      rfl
    have hL₁_inj : Function.Injective L₁ := by
      have hemb_inj := hemb_loc.isImmersion.mfderiv_injective (by decide : (5 : ℕ∞ω) ≠ 0) y
      have hcomp := mfderiv_comp (I := 𝓘(ℝ, Fin (d - 1) → ℝ))
        (I' := 𝓘(ℝ, Fin (d - 1) → ℝ)) (I'' := 𝓘(ℝ, EuclideanSpace ℝ (Fin d))) u
        ((hemb_loc.contMDiff (e_loc.symm u)).mdifferentiableAt (by decide))
        ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, Fin (d - 1) → ℝ)) (n := 1) y₀).contMDiffAt
          ((isOpen_extChartAt_target y₀).mem_nhds hu) |>.mdifferentiableAt one_ne_zero)
      have hL₁_eq : L₁ = mfderiv 𝓘(ℝ, Fin (d - 1) → ℝ)
          𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (Subtype.val ∘ e_loc.symm) u := rfl
      rw [hL₁_eq, hcomp]
      exact hemb_inj.comp hsymm_inj
    have hL₁_orth : ∀ du : Fin (d - 1) → ℝ, inner ℝ (normalVec Ω_loc y.1) (L₁ du) = 0 := by
      intro du
      rw [hL₁_eq_fderiv du]
      have hev : (Ω_loc ∘ φ_val) =ᶠ[𝓝 u] 0 := by
        filter_upwards [(isOpen_extChartAt_target y₀).mem_nhds hu] with w hw
        exact (e_loc.symm w).2.2.1
      have hfd0 : fderiv ℝ (Ω_loc ∘ φ_val) u = 0 := by rw [hev.fderiv_eq]; simp
      have hcomp := fderiv_comp u ((hΩ_loc.differentiable (by decide)).differentiableAt (x := y.1))
        (hφ_cd.differentiableAt one_ne_zero)
      have h0 := congrArg (fun f ↦ f du) (hcomp.symm.trans hfd0)
      simp only [ContinuousLinearMap.comp_apply, zero_apply] at h0
      rw [normalVec_def, gradient, InnerProductSpace.toDual_symm_apply]
      exact h0
    let K_tan := tangentHyperplane Ω_loc y.1
    have hdimK : Module.finrank ℝ K_tan = d - 1 := by
      have hN_ne : normalVec Ω_loc y.1 ≠ 0 := by rw [normalVec_def]; exact y.2.2.2
      have h := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {normalVec Ω_loc y.1})
      change Module.finrank ℝ (Submodule.span ℝ {normalVec Ω_loc y.1}) +
        Module.finrank ℝ K_tan = _ at h
      rw [finrank_span_singleton hN_ne, finrank_euclideanSpace_fin] at h
      omega
    let b_u : Fin (d - 1) → TangentSpace 𝓘(ℝ, Fin (d - 1) → ℝ) u := fun i ↦ b_param i
    let v_tan : Fin (d - 1) → K_tan := fun i ↦
      ⟨(L₁ (b_u i) : EuclideanSpace ℝ (Fin d)), by
        let w : EuclideanSpace ℝ (Fin d) := L₁ (b_u i)
        change w ∈ (Submodule.span ℝ {normalVec Ω_loc y.1})ᗮ
        intro z hz
        rw [Submodule.mem_span_singleton] at hz
        rcases hz with ⟨c, rfl⟩
        rw [real_inner_smul_left]
        change c * inner ℝ (normalVec Ω_loc y.1) (L₁ (b_u i)) = 0
        rw [hL₁_orth (b_u i), mul_zero]⟩
    have hli_tan : LinearIndependent ℝ v_tan := by
      have hli1 : LinearIndependent ℝ (fun i : Fin (d - 1) ↦ L₁ (b_u i)) :=
        b_param.linearIndependent.map' L₁.toLinearMap (LinearMap.ker_eq_bot.mpr hL₁_inj)
      exact hli1.of_comp K_tan.subtype
    let b_tang : Module.Basis (Fin (d - 1)) ℝ K_tan :=
      basisOfLinearIndependentOfCardEqFinrank' v_tan hli_tan (by simp [hdimK])
    have hb_tang_apply : ∀ i : Fin (d - 1), (b_tang i).1 = L₁ (b_u i) := fun i ↦
      congrArg Subtype.val
        (congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' v_tan hli_tan (by simp [hdimK])) i)
    have hjac_loc : TauCeti.riemannianJacobian (I := 𝓘(ℝ, Fin (d - 1) → ℝ))
        b_param e_loc.symm u =
        Real.sqrt (Matrix.gram ℝ (fun i : Fin (d - 1) ↦ (b_tang i).1)).det := by
      rw [TauCeti.riemannianJacobian_eq_sqrt_det_gram]
      congr 2
      ext i j
      simp only [Matrix.gram_apply]
      change (euclideanHypersurfaceMetric hD_open hΩ_loc).inner (e_loc.symm u)
        (mfderiv 𝓘(ℝ, Fin (d - 1) → ℝ) 𝓘(ℝ, Fin (d - 1) → ℝ) e_loc.symm u (b_u i))
        (mfderiv 𝓘(ℝ, Fin (d - 1) → ℝ) 𝓘(ℝ, Fin (d - 1) → ℝ) e_loc.symm u (b_u j)) =
        inner ℝ (b_tang i).1 (b_tang j).1
      rw [euclideanHypersurfaceMetric_inner hD_open hΩ_loc]
      change inner ℝ
        (mfderiv 𝓘(ℝ, Fin (d - 1) → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
          (Subtype.val : N_loc → EuclideanSpace ℝ (Fin d)) (e_loc.symm u)
          (mfderiv 𝓘(ℝ, Fin (d - 1) → ℝ) 𝓘(ℝ, Fin (d - 1) → ℝ) e_loc.symm u (b_u i)))
        (mfderiv 𝓘(ℝ, Fin (d - 1) → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
          (Subtype.val : N_loc → EuclideanSpace ℝ (Fin d)) (e_loc.symm u)
          (mfderiv 𝓘(ℝ, Fin (d - 1) → ℝ) 𝓘(ℝ, Fin (d - 1) → ℝ) e_loc.symm u (b_u j))) =
        inner ℝ (b_tang i).1 (b_tang j).1
      have hcomp := mfderiv_comp (I := 𝓘(ℝ, Fin (d - 1) → ℝ))
        (I' := 𝓘(ℝ, Fin (d - 1) → ℝ)) (I'' := 𝓘(ℝ, EuclideanSpace ℝ (Fin d))) u
        ((hemb_loc.contMDiff (e_loc.symm u)).mdifferentiableAt (by decide))
        ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, Fin (d - 1) → ℝ)) (n := 1) y₀).contMDiffAt
          ((isOpen_extChartAt_target y₀).mem_nhds hu) |>.mdifferentiableAt one_ne_zero)
      have h1_i : mfderiv 𝓘(ℝ, Fin (d - 1) → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
          (Subtype.val : N_loc → EuclideanSpace ℝ (Fin d)) (e_loc.symm u)
          (mfderiv 𝓘(ℝ, Fin (d - 1) → ℝ) 𝓘(ℝ, Fin (d - 1) → ℝ) e_loc.symm u (b_u i)) =
          (b_tang i).1 := by
        rw [hb_tang_apply i]
        exact (congrArg (fun f ↦ (f (b_u i) : EuclideanSpace ℝ (Fin d))) hcomp).symm
      have h1_j : mfderiv 𝓘(ℝ, Fin (d - 1) → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
          (Subtype.val : N_loc → EuclideanSpace ℝ (Fin d)) (e_loc.symm u)
          (mfderiv 𝓘(ℝ, Fin (d - 1) → ℝ) 𝓘(ℝ, Fin (d - 1) → ℝ) e_loc.symm u (b_u j)) =
          (b_tang j).1 := by
        rw [hb_tang_apply j]
        exact (congrArg (fun f ↦ (f (b_u j) : EuclideanSpace ℝ (Fin d))) hcomp).symm
      rw [h1_i, h1_j]
      rfl
    let G := chartGramMatrix (I := I) x₀ (ψ_inv y.1)
    have hjac_S : TauCeti.riemannianJacobian (I := 𝓘(ℝ, Fin (finrank ℝ E - finrank ℝ ℝ) → ℝ))
        b_param (ι_chart ∘ e_loc.symm) u =
        Real.sqrt (Matrix.of fun i j : Fin (d - 1) ↦
          (b_tang i).1.ofLp ⬝ᵥ (G *ᵥ (b_tang j).1.ofLp)).det := by
      rw [TauCeti.riemannianJacobian_eq_sqrt_det_gram]
      congr 2
      ext i j
      simp only [Matrix.gram_apply, Matrix.of_apply]
      change (g_met.pullback (Subtype.val : N_S → M)
        (hemb_S.contMDiff.of_le (by norm_cast : (2 + 1 : ℕ∞ω) ≤ 5))
        (fun z ↦ hemb_S.isImmersion.mfderiv_injective (by norm_cast) z)).inner
        ((ι_chart ∘ e_loc.symm) u)
        (mfderiv 𝓘(ℝ, Fin (d - 1) → ℝ) 𝓘(ℝ, Fin (finrank ℝ E - finrank ℝ ℝ) → ℝ)
          (ι_chart ∘ e_loc.symm) u (b_u i))
        (mfderiv 𝓘(ℝ, Fin (d - 1) → ℝ) 𝓘(ℝ, Fin (finrank ℝ E - finrank ℝ ℝ) → ℝ)
          (ι_chart ∘ e_loc.symm) u (b_u j)) = _
      rw [Bundle.ContMDiffRiemannianMetric.pullback_inner]
      dsimp only [g_met, toContMDiffRiemannianMetric]
      rw [Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner]
      change inner ℝ
        (mfderiv 𝓘(ℝ, Fin (finrank ℝ E - finrank ℝ ℝ) → ℝ) I (Subtype.val : N_S → M) (ι_chart y)
          (mfderiv 𝓘(ℝ, Fin (d - 1) → ℝ) 𝓘(ℝ, Fin (finrank ℝ E - finrank ℝ ℝ) → ℝ)
            (ι_chart ∘ e_loc.symm) u (b_u i)))
        (mfderiv 𝓘(ℝ, Fin (finrank ℝ E - finrank ℝ ℝ) → ℝ) I (Subtype.val : N_S → M) (ι_chart y)
          (mfderiv 𝓘(ℝ, Fin (d - 1) → ℝ) 𝓘(ℝ, Fin (finrank ℝ E - finrank ℝ ℝ) → ℝ)
            (ι_chart ∘ e_loc.symm) u (b_u j))) = _
      have hmd_val : MDifferentiableAt 𝓘(ℝ, Fin (finrank ℝ E - finrank ℝ ℝ) → ℝ) I
          (Subtype.val : N_S → M) (ι_chart y) :=
        (hemb_S.contMDiff (ι_chart y)).mdifferentiableAt (by decide)
      have hmd_ιe : MDifferentiableAt 𝓘(ℝ, Fin (d - 1) → ℝ)
          𝓘(ℝ, Fin (finrank ℝ E - finrank ℝ ℝ) → ℝ) (ι_chart ∘ e_loc.symm) u :=
        ((hι_diff.comp_contMDiffOn
          (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, Fin (d - 1) → ℝ)) (n := 1) y₀)).contMDiffAt
            ((isOpen_extChartAt_target y₀).mem_nhds hu)).mdifferentiableAt one_ne_zero
      have hcomp1 := mfderiv_comp u hmd_val hmd_ιe
      have hval_comp : (Subtype.val : N_S → M) ∘ (ι_chart ∘ e_loc.symm) = ψ_inv ∘ φ_val := rfl
      have hmd_ψinv : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) I ψ_inv y.1 :=
        ((contMDiffOn_chartCoordInv x₀ a).contMDiffAt
          ((isOpen_chartCoordTarget x₀ a).mem_nhds (hD_target y.2.1))).mdifferentiableAt
          (by decide)
      have hcomp2 := mfderiv_comp (I := 𝓘(ℝ, Fin (d - 1) → ℝ))
        (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin d))) (I'' := I) u hmd_ψinv
        ((contMDiffAt_iff_contDiffAt.mpr hφ_cd).mdifferentiableAt one_ne_zero)
      have hvec_eq : ∀ k : Fin (d - 1),
          (mfderiv 𝓘(ℝ, Fin (finrank ℝ E - finrank ℝ ℝ) → ℝ) I (Subtype.val : N_S → M) (ι_chart y)
            (mfderiv 𝓘(ℝ, Fin (d - 1) → ℝ) 𝓘(ℝ, Fin (finrank ℝ E - finrank ℝ ℝ) → ℝ)
              (ι_chart ∘ e_loc.symm) u (b_u k)) : TangentSpace I (ψ_inv y.1)) =
          mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) I ψ_inv y.1 (b_tang k).1 := fun k ↦ by
        have hc1 : (mfderiv 𝓘(ℝ, Fin (finrank ℝ E - finrank ℝ ℝ) → ℝ) I
            (Subtype.val : N_S → M) (ι_chart y)
            (mfderiv 𝓘(ℝ, Fin (d - 1) → ℝ) 𝓘(ℝ, Fin (finrank ℝ E - finrank ℝ ℝ) → ℝ)
              (ι_chart ∘ e_loc.symm) u (b_u k)) : E) =
            (mfderiv 𝓘(ℝ, Fin (d - 1) → ℝ) I ((Subtype.val : N_S → M) ∘ (ι_chart ∘ e_loc.symm)) u
              (b_u k) : E) :=
          (congrArg (fun f ↦ (f (b_u k) : E)) hcomp1).symm
        have hc2 : (mfderiv 𝓘(ℝ, Fin (d - 1) → ℝ) I (ψ_inv ∘ φ_val) u (b_u k) : E) =
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) I ψ_inv y.1 (L₁ (b_u k)) : E) :=
          congrArg (fun f ↦ (f (b_u k) : E)) hcomp2
        rw [hb_tang_apply k]
        exact hc1.trans hc2
      rw [hvec_eq i, hvec_eq j]
      exact chartCoordInv_inner_eq_gram x₀ a (hD_target y.2.1) (b_tang i).1 (b_tang j).1
    let v : Fin d → ℝ := (normalVec Ω_loc y.1).ofLp
    have hv_ne : v ≠ 0 := by
      intro h0
      apply y.2.2.2
      rw [← normalVec_def]
      ext k
      exact congrFun h0 k
    have hcov_eq : Real.sqrt (v ⬝ᵥ (G⁻¹ *ᵥ v)) = covectorNormGrad (I := I) Ω (ψ_inv y.1) := by
      have hx_chart : ψ_inv y.1 ∈ (chartAt H x₀).source := by
        rw [← extChartAt_source (I := I)]
        exact chartCoordInv_mapsTo x₀ a (hD_target y.2.1)
      have hsq := norm_sq_eq_dotProduct_chartInvGramMatrix_mulVec x₀ hx_chart
        (mvfderiv I Ω (ψ_inv y.1))
      have hw_eq : (fun j : Fin d ↦
          mvfderiv I Ω (ψ_inv y.1) (chartLocalFrame (I := I) x₀ j (ψ_inv y.1))) = v := by
        ext j
        rw [← chartCoordInv_mfderiv_single x₀ a (hD_target y.2.1) j]
        have hΩ_at : MDifferentiableAt I 𝓘(ℝ) Ω (ψ_inv y.1) :=
          (hΩ (ψ_inv y.1)).mdifferentiableAt (by decide)
        have hψinv_at : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) I ψ_inv y.1 :=
          ((contMDiffOn_chartCoordInv x₀ a).contMDiffAt
            ((isOpen_chartCoordTarget x₀ a).mem_nhds (hD_target y.2.1))).mdifferentiableAt
            (by decide)
        have hcomp := mvfderiv_comp y.1 hΩ_at hψinv_at
        have hev : (Ω ∘ ψ_inv) =ᶠ[𝓝 y.1] Ω_loc := by
          filter_upwards [hD_open.mem_nhds y.2.1] with z hz
          exact (hΩ_agree z hz).symm
        let ej : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) y.1 := EuclideanSpace.single j 1
        have h1 := congrArg (fun L ↦ L ej) (hcomp.symm.trans hev.mvfderiv_eq)
        dsimp only [ContinuousLinearMap.comp_apply] at h1
        rw [mvfderiv_eq_fderiv] at h1
        rw [h1]
        have hdual : (fderiv ℝ Ω_loc y.1) (EuclideanSpace.single j 1) =
            inner ℝ (normalVec Ω_loc y.1) (EuclideanSpace.single j 1) := by
          rw [normalVec_def]
          unfold gradient
          exact (InnerProductSpace.toDual_symm_apply (x := EuclideanSpace.single j 1)
            (y := fderiv ℝ Ω_loc y.1)).symm
        dsimp only [ContinuousLinearMap.comp_apply]
        change (fderiv ℝ Ω_loc y.1) (EuclideanSpace.single j 1) = v j
        rw [hdual, PiLp.inner_apply]
        change ∑ i : Fin d,
            (Pi.single j (1 : ℝ) : Fin d → ℝ) i * (normalVec Ω_loc y.1).ofLp i =
          (normalVec Ω_loc y.1).ofLp j
        simp [Pi.single_apply]
      rw [hw_eq, chartInvGramMatrix_def (I := I) x₀ (ψ_inv y.1)] at hsq
      change Real.sqrt (v ⬝ᵥ ((chartGramMatrix (I := I) x₀ (ψ_inv y.1))⁻¹ *ᵥ v)) =
        ‖rieszDual (I := I) (ψ_inv y.1) (mvfderiv I Ω (ψ_inv y.1))‖
      rw [LinearIsometryEquiv.norm_map, ← hsq, Real.sqrt_sq (norm_nonneg _)]
    have hx_triv : ψ_inv y.1 ∈ (trivializationAt E (TangentSpace I) x₀).baseSet := by
      rw [TangentBundle.trivializationAt_baseSet (I := I), ← extChartAt_source (I := I)]
      exact chartCoordInv_mapsTo x₀ a (hD_target y.2.1)
    have hgram := gram_det_orthogonal_hyperplane_eq
      (posDef_chartGramMatrix (I := I) x₀ hx_triv) hv_ne b_tang
    rw [← TauCeti.chartVolumeDensity_def (I := I) x₀ (ψ_inv y.1), hcov_eq] at hgram
    rw [hjac_S, hjac_loc]
    exact hgram
  -- Positive-part Tonelli identity between `N_S` and `N_loc`
  have hpos_surf : ∀ (hS : N_S → ℝ) (hloc : N_loc → ℝ),
      Continuous hS →
      Integrable hloc (euclideanHypersurfaceMeasure hD_open hΩ_loc) →
      (∀ x : N_S, x ∉ Set.range ι_chart → hS x = 0) →
      (∀ x, 0 ≤ hS x) → (∀ y, 0 ≤ hloc y) →
      (∀ y : N_loc, hloc y * ‖normalVec Ω_loc y.1‖ =
        hS (ι_chart y) * covectorNormGrad (I := I) Ω (ψ_inv y.1) *
          chartVolumeDensity (I := I) x₀ (ψ_inv y.1)) →
      Integrable hS (regularZeroVolume g_met hΩ) ∧
        ∫ x : N_S, hS x ∂regularZeroVolume g_met hΩ =
          ∫ y : N_loc, hloc y ∂euclideanHypersurfaceMeasure hD_open hΩ_loc := by
    intro hS hloc hhS_cont hhloc_int hhS_out hhS_nn hhloc_nn hh_agree
    let U_loc : N_loc → Set N_loc := fun y₀ ↦
      (extChartAt 𝓘(ℝ, Fin (d - 1) → ℝ) y₀).source ∩
        ι_chart ⁻¹' (chartAt (Fin (finrank ℝ E - finrank ℝ ℝ) → ℝ) (ι_chart y₀)).source
    have hU_open : ∀ y₀ : N_loc, IsOpen (U_loc y₀) := fun y₀ ↦
      (isOpen_extChartAt_source (I := 𝓘(ℝ, Fin (d - 1) → ℝ)) y₀).inter
        (hι_diff.continuous.isOpen_preimage _
          (chartAt (Fin (finrank ℝ E - finrank ℝ ℝ) → ℝ) (ι_chart y₀)).open_source)
    have hU_nhds : ∀ y₀ : N_loc, U_loc y₀ ∈ 𝓝 y₀ := fun y₀ ↦
      (hU_open y₀).mem_nhds ⟨mem_extChartAt_source y₀,
        mem_chart_source (Fin (finrank ℝ E - finrank ℝ ℝ) → ℝ) (ι_chart y₀)⟩
    obtain ⟨t_idx, ht_count, ht_cover⟩ := LindelofSpace.elim_nhds_subcover U_loc hU_nhds
    have hlint_eq : ∫⁻ x : N_S, ENNReal.ofReal (hS x) ∂regularZeroVolume g_met hΩ =
        ∫⁻ y : N_loc, ENNReal.ofReal (hloc y) ∂euclideanHypersurfaceMeasure hD_open hΩ_loc := by
      rcases t_idx.eq_empty_or_nonempty with hemp | hne
      · have hNloc_emp : IsEmpty N_loc := by
          refine ⟨fun y ↦ ?_⟩
          have : y ∈ (univ : Set N_loc) := mem_univ y
          rw [← ht_cover] at this
          simp [hemp] at this
        have _ : IsEmpty N_loc := hNloc_emp
        have hhS_zero : hS = 0 := funext fun x ↦ hhS_out x fun ⟨y, _⟩ ↦ hNloc_emp.false y
        have hlhs0 : ∫⁻ x : N_S, ENNReal.ofReal (hS x) ∂regularZeroVolume g_met hΩ = 0 := by
          have : (fun x : N_S ↦ ENNReal.ofReal (hS x)) = fun _ ↦ 0 := by
            ext x; simp [hhS_zero]
          rw [this, lintegral_zero]
        have hrhs0 :
            ∫⁻ y : N_loc, ENNReal.ofReal (hloc y)
              ∂euclideanHypersurfaceMeasure hD_open hΩ_loc = 0 := by
          have : (fun y : N_loc ↦ ENNReal.ofReal (hloc y)) = fun _ ↦ 0 :=
            funext fun y ↦ (hNloc_emp.false y).elim
          rw [this, lintegral_zero]
        exact hlhs0.trans hrhs0.symm
      · obtain ⟨c, hc_range⟩ := ht_count.exists_eq_range hne
        have hcover_nat : (⋃ n : ℕ, U_loc (c n)) = univ := by
          rw [← ht_cover, hc_range, Set.biUnion_range]
        let B : ℕ → Set N_loc := disjointed (fun n ↦ U_loc (c n))
        have hB_meas : ∀ n, MeasurableSet (B n) :=
          MeasurableSet.disjointed fun n ↦ (hU_open (c n)).measurableSet
        have hB_disj : Pairwise (Function.onFun Disjoint B) := disjoint_disjointed _
        have hB_union : (⋃ n : ℕ, B n) = univ := by rw [iUnion_disjointed, hcover_nat]
        have hB_sub : ∀ n, B n ⊆ U_loc (c n) := disjointed_subset _
        have hpiece_eq : ∀ n : ℕ,
            ∫⁻ x in ι_chart '' B n, ENNReal.ofReal (hS x) ∂regularZeroVolume g_met hΩ =
              ∫⁻ y in B n, ENNReal.ofReal (hloc y)
                ∂euclideanHypersurfaceMeasure hD_open hΩ_loc := by
          intro n
          let e_loc := extChartAt 𝓘(ℝ, Fin (d - 1) → ℝ) (c n)
          let u_set : Set (Fin (d - 1) → ℝ) := e_loc '' B n
          have hBn_eloc : B n ⊆ e_loc.source := (hB_sub n).trans Set.inter_subset_left
          have hu_sub : u_set ⊆ e_loc.target :=
            (Set.image_mono hBn_eloc).trans e_loc.image_source_eq_target.subset
          have hu_meas : MeasurableSet u_set := by
            have hu_eq : u_set = e_loc.target ∩ e_loc.symm ⁻¹' B n := by
              ext u
              simp only [u_set, Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
              refine ⟨?_, fun ⟨hu_t, hu_B⟩ ↦ ⟨e_loc.symm u, hu_B, e_loc.right_inv hu_t⟩⟩
              rintro ⟨y, hyB, rfl⟩
              refine ⟨e_loc.map_source (hBn_eloc hyB), ?_⟩
              rwa [e_loc.left_inv (hBn_eloc hyB)]
            rw [hu_eq]
            have hcont_symm : Continuous (e_loc.target.domRestrict e_loc.symm) :=
              continuousOn_iff_continuous_domRestrict.mp
                (continuousOn_extChartAt_symm (I := 𝓘(ℝ, Fin (d - 1) → ℝ)) (c n))
            have hpre_sub : MeasurableSet (e_loc.target.domRestrict e_loc.symm ⁻¹' B n) :=
              (hB_meas n).preimage hcont_symm.measurable
            have hsub_eq : (Subtype.val : e_loc.target → Fin (d - 1) → ℝ) ''
                (e_loc.target.domRestrict e_loc.symm ⁻¹' B n) =
                e_loc.target ∩ e_loc.symm ⁻¹' B n := by
              ext u
              simp [Set.mem_image, Set.mem_preimage, Set.domRestrict_apply, exists_prop, and_comm]
            rw [← hsub_eq]
            exact (isOpen_extChartAt_target (I := 𝓘(ℝ, Fin (d - 1) → ℝ))
              (c n)).isOpenEmbedding_subtypeVal.measurableEmbedding.measurableSet_image.mpr
              hpre_sub
          have him_loc : e_loc.symm '' u_set = B n := by
            ext y
            simp only [u_set, Set.mem_image, exists_exists_and_eq_and]
            refine ⟨fun ⟨z, hz, hzy⟩ ↦ ?_, fun hy ↦ ⟨y, hy, e_loc.left_inv (hBn_eloc hy)⟩⟩
            rw [e_loc.left_inv (hBn_eloc hz)] at hzy
            exact hzy ▸ hz
          have him_S : (ι_chart ∘ e_loc.symm) '' u_set = ι_chart '' B n := by
            rw [Set.image_comp, him_loc]
          have h1 := b_param.setLIntegral_riemannianVolume_image_of_injOn
            (I := 𝓘(ℝ, Fin (finrank ℝ E - finrank ℝ ℝ) → ℝ)) hdim_eq
            hu_meas
            (hι_inj.injOn.comp (e_loc.symm.injOn.mono hu_sub) (fun _ _ ↦ Set.mem_univ _))
            (fun u hu ↦
              ((hι_diff.comp_contMDiffOn
                (contMDiffOn_extChartAt_symm
                  (I := 𝓘(ℝ, Fin (d - 1) → ℝ)) (n := 1) (c n))).contMDiffAt
                  ((isOpen_extChartAt_target (c n)).mem_nhds (hu_sub hu))).mdifferentiableAt
                    one_ne_zero)
            (fun x ↦ ENNReal.ofReal (hS x))
          have hmd_esymm : ∀ u ∈ u_set, MDifferentiableAt 𝓘(ℝ, Fin (d - 1) → ℝ)
              𝓘(ℝ, Fin (d - 1) → ℝ) e_loc.symm u := fun u hu ↦
            ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, Fin (d - 1) → ℝ)) (n := 1) (c n)).contMDiffAt
              ((isOpen_extChartAt_target (c n)).mem_nhds (hu_sub hu))).mdifferentiableAt one_ne_zero
          have h2 := b_param.setLIntegral_riemannianVolume_image_of_injOn
            (I := 𝓘(ℝ, Fin (d - 1) → ℝ)) rfl
            hu_meas
            (e_loc.symm.injOn.mono hu_sub)
            hmd_esymm
            (fun y ↦ ENNReal.ofReal (hloc y))
          rw [him_S] at h1
          rw [him_loc] at h2
          rw [euclideanHypersurfaceMeasure_eq_riemannianVolume hD_open hΩ_loc]
          change ∫⁻ x in ι_chart '' B n, ENNReal.ofReal (hS x)
              ∂TauCeti.riemannianVolume 𝓘(ℝ, Fin (finrank ℝ E - finrank ℝ ℝ) → ℝ) N_S =
            ∫⁻ y in B n, ENNReal.ofReal (hloc y)
              ∂TauCeti.riemannianVolume 𝓘(ℝ, Fin (d - 1) → ℝ) N_loc
          rw [h1, h2]
          refine setLIntegral_congr_fun hu_meas fun u hu ↦ ?_
          let y := e_loc.symm u
          rw [← ENNReal.ofReal_mul (TauCeti.riemannianJacobian_nonneg _ _ _),
            ← ENNReal.ofReal_mul (TauCeti.riemannianJacobian_nonneg _ _ _)]
          congr 1
          have hN_pos : 0 < ‖normalVec Ω_loc y.1‖ := norm_pos_iff.mpr y.2.2.2
          have hjac := hjac_pt (c n) (hu_sub hu)
          have hmul := hh_agree y
          refine mul_right_cancel₀ hN_pos.ne' ?_
          calc (TauCeti.riemannianJacobian
                  (I := 𝓘(ℝ, Fin (finrank ℝ E - finrank ℝ ℝ) → ℝ))
                  b_param (ι_chart ∘ e_loc.symm) u * hS (ι_chart y)) * ‖normalVec Ω_loc y.1‖
              = (TauCeti.riemannianJacobian
                  (I := 𝓘(ℝ, Fin (finrank ℝ E - finrank ℝ ℝ) → ℝ))
                  b_param (ι_chart ∘ e_loc.symm) u * ‖normalVec Ω_loc y.1‖) * hS (ι_chart y) := by
                ring
            _ = (chartVolumeDensity (I := I) x₀ (ψ_inv y.1) *
                  covectorNormGrad (I := I) Ω (ψ_inv y.1) *
                  TauCeti.riemannianJacobian (I := 𝓘(ℝ, Fin (d - 1) → ℝ))
                    b_param e_loc.symm u) * hS (ι_chart y) := by rw [hjac]
            _ = TauCeti.riemannianJacobian (I := 𝓘(ℝ, Fin (d - 1) → ℝ))
                  b_param e_loc.symm u *
                (hS (ι_chart y) * covectorNormGrad (I := I) Ω (ψ_inv y.1) *
                  chartVolumeDensity (I := I) x₀ (ψ_inv y.1)) := by ring
            _ = (TauCeti.riemannianJacobian (I := 𝓘(ℝ, Fin (d - 1) → ℝ))
                  b_param e_loc.symm u * hloc y) * ‖normalVec Ω_loc y.1‖ := by
                rw [← hmul]; ring
        have hsupp_range : ∫⁻ x : N_S, ENNReal.ofReal (hS x) ∂regularZeroVolume g_met hΩ =
            ∫⁻ x in Set.range ι_chart, ENNReal.ofReal (hS x) ∂regularZeroVolume g_met hΩ := by
          symm
          refine setLIntegral_eq_of_support_subset fun x hx ↦ ?_
          by_contra hnot
          apply hx
          simp [hhS_out x hnot]
        have hrange_split : Set.range ι_chart = ⋃ n : ℕ, (ι_chart '' B n) := by
          rw [← Set.image_univ, ← hB_union, Set.image_iUnion]
        have hloc_split : (univ : Set N_loc) = ⋃ n : ℕ, B n := hB_union.symm
        rw [hsupp_range, hrange_split,
          lintegral_iUnion (fun n ↦ hι_meas_emb.measurableSet_image.mpr (hB_meas n))
            (hB_disj.mono fun _ _ h ↦ disjoint_image_of_injective hι_inj h),
          ← setLIntegral_univ, hloc_split,
          lintegral_iUnion hB_meas hB_disj]
        exact tsum_congr hpiece_eq
    have hhS_int : Integrable hS (regularZeroVolume g_met hΩ) := by
      refine ⟨hhS_cont.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hhS_nn), hlint_eq]
      exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ hhloc_nn)).mp hhloc_int.hasFiniteIntegral
    refine ⟨hhS_int, ?_⟩
    rw [← ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hhS_nn) (integral_nonneg hhloc_nn),
      ofReal_integral_eq_lintegral_ofReal hhS_int (ae_of_all _ hhS_nn),
      ofReal_integral_eq_lintegral_ofReal hhloc_int (ae_of_all _ hhloc_nn)]
    exact hlint_eq
  let q_S : N_S → ℝ := fun x ↦ g x.1 / covectorNormGrad (I := I) Ω x.1
  let q_loc : N_loc → ℝ := fun y ↦ F_g y.1 / ‖normalVec Ω_loc y.1‖
  have hqS_cont : Continuous q_S :=
    (hg.continuous.comp continuous_subtype_val).div
      ((continuous_covectorNormGrad hΩ).comp continuous_subtype_val) fun x ↦ by
        rw [ne_eq, covectorNormGrad_eq_zero_iff]
        exact ((mem_regularZeroSet I).mp x.2).2
  have hqS_out : ∀ x : N_S, x ∉ Set.range ι_chart → q_S x = 0 := by
    intro x hx
    have hgx0 : g x.1 = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦
      hx (hι_range.ge (hg_supp hmem))
    simp [q_S, hgx0]
  have hq_agree : ∀ y : N_loc,
      q_loc y * ‖normalVec Ω_loc y.1‖ =
        q_S (ι_chart y) * covectorNormGrad (I := I) Ω (ψ_inv y.1) *
          chartVolumeDensity (I := I) x₀ (ψ_inv y.1) := by
    intro y
    have hN_pos : 0 < ‖normalVec Ω_loc y.1‖ := norm_pos_iff.mpr y.2.2.2
    have hcov_pos : 0 < covectorNormGrad (I := I) Ω (ψ_inv y.1) :=
      lt_of_le_of_ne (covectorNormGrad_nonneg _ _) (Ne.symm (by
        rw [ne_eq, covectorNormGrad_eq_zero_iff]
        exact ((mem_regularZeroSet I).mp (ι_chart y).2).2))
    dsimp only [q_loc, q_S, ι_chart]
    rw [div_mul_cancel₀ _ hN_pos.ne', div_mul_cancel₀ _ hcov_pos.ne', hFg_agree y.1 y.2.1]
  obtain ⟨hqS_pos_int, hpos_int⟩ :
      Integrable (fun x : N_S ↦ max (q_S x) 0) (regularZeroVolume g_met hΩ) ∧
        ∫ x : N_S, max (q_S x) 0 ∂regularZeroVolume g_met hΩ =
          ∫ y : N_loc, max (q_loc y) 0 ∂euclideanHypersurfaceMeasure hD_open hΩ_loc := by
    refine hpos_surf (fun x ↦ max (q_S x) 0) (fun y ↦ max (q_loc y) 0)
      (hqS_cont.max continuous_const) hqloc_int.pos_part
      (fun x hx ↦ by simp [hqS_out x hx])
      (fun _ ↦ le_max_right _ _) (fun _ ↦ le_max_right _ _) fun y ↦ ?_
    have hN_nn : 0 ≤ ‖normalVec Ω_loc y.1‖ := norm_nonneg _
    have hcov_nn : 0 ≤ covectorNormGrad (I := I) Ω (ψ_inv y.1) := covectorNormGrad_nonneg _ _
    have hdens_nn : 0 ≤ chartVolumeDensity (I := I) x₀ (ψ_inv y.1) :=
      TauCeti.chartVolumeDensity_nonneg _ _
    rw [max_mul_of_nonneg _ _ hN_nn, zero_mul,
      max_mul_of_nonneg _ _ hcov_nn, zero_mul,
      max_mul_of_nonneg _ _ hdens_nn, zero_mul, hq_agree y]
  obtain ⟨hqS_neg_int, hneg_int⟩ :
      Integrable (fun x : N_S ↦ max (-q_S x) 0) (regularZeroVolume g_met hΩ) ∧
        ∫ x : N_S, max (-q_S x) 0 ∂regularZeroVolume g_met hΩ =
          ∫ y : N_loc, max (-q_loc y) 0 ∂euclideanHypersurfaceMeasure hD_open hΩ_loc := by
    refine hpos_surf (fun x ↦ max (-q_S x) 0) (fun y ↦ max (-q_loc y) 0)
      (hqS_cont.neg.max continuous_const) hqloc_int.neg_part
      (fun x hx ↦ by simp [hqS_out x hx])
      (fun _ ↦ le_max_right _ _) (fun _ ↦ le_max_right _ _) fun y ↦ ?_
    have hN_nn : 0 ≤ ‖normalVec Ω_loc y.1‖ := norm_nonneg _
    have hcov_nn : 0 ≤ covectorNormGrad (I := I) Ω (ψ_inv y.1) := covectorNormGrad_nonneg _ _
    have hdens_nn : 0 ≤ chartVolumeDensity (I := I) x₀ (ψ_inv y.1) :=
      TauCeti.chartVolumeDensity_nonneg _ _
    rw [max_mul_of_nonneg _ _ hN_nn, zero_mul,
      max_mul_of_nonneg _ _ hcov_nn, zero_mul,
      max_mul_of_nonneg _ _ hdens_nn, zero_mul]
    congr 1
    calc -q_loc y * ‖normalVec Ω_loc y.1‖ = -(q_loc y * ‖normalVec Ω_loc y.1‖) := by ring
      _ = -(q_S (ι_chart y) * covectorNormGrad (I := I) Ω (ψ_inv y.1) *
            chartVolumeDensity (I := I) x₀ (ψ_inv y.1)) := by rw [hq_agree y]
      _ = -q_S (ι_chart y) * covectorNormGrad (I := I) Ω (ψ_inv y.1) *
            chartVolumeDensity (I := I) x₀ (ψ_inv y.1) := by ring
  have hqS_split : ∀ x : N_S, q_S x = max (q_S x) 0 - max (-q_S x) 0 := by
    intro x
    rcases le_total 0 (q_S x) with h | h
    · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
  have hqloc_split : ∀ y : N_loc, q_loc y = max (q_loc y) 0 - max (-q_loc y) 0 := by
    intro y
    rcases le_total 0 (q_loc y) with h | h
    · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
  have hqloc_pos_int : Integrable (fun y : N_loc ↦ max (q_loc y) 0)
      (euclideanHypersurfaceMeasure hD_open hΩ_loc) := hqloc_int.pos_part
  have hqloc_neg_int : Integrable (fun y : N_loc ↦ max (-q_loc y) 0)
      (euclideanHypersurfaceMeasure hD_open hΩ_loc) := hqloc_int.neg_part
  refine ⟨?_, ?_⟩
  · rw [localChartAsymptoticIntegral_def]
    change Real.pi * ∫ x : N_S, q_S x ∂regularZeroVolume g_met hΩ =
      Real.pi * ∫ y : N_loc, q_loc y ∂euclideanHypersurfaceMeasure hD_open hΩ_loc
    congr 1
    have hqS_eq : ∫ x : N_S, q_S x ∂regularZeroVolume g_met hΩ =
        ∫ x : N_S, (max (q_S x) 0 - max (-q_S x) 0) ∂regularZeroVolume g_met hΩ :=
      integral_congr_ae (ae_of_all _ hqS_split)
    have hqloc_eq : ∫ y : N_loc, q_loc y ∂euclideanHypersurfaceMeasure hD_open hΩ_loc =
        ∫ y : N_loc, (max (q_loc y) 0 - max (-q_loc y) 0)
          ∂euclideanHypersurfaceMeasure hD_open hΩ_loc :=
      integral_congr_ae (ae_of_all _ hqloc_split)
    rw [hqS_eq, hqloc_eq,
      integral_sub hqS_pos_int hqS_neg_int,
      integral_sub hqloc_pos_int hqloc_neg_int,
      hpos_int, hneg_int]
  · change Integrable q_S (regularZeroVolume g_met hΩ)
    exact (hqS_pos_int.sub hqS_neg_int).congr (ae_of_all _ fun x ↦ (hqS_split x).symm)

/-- **Chart coordinate representation (`Section 1.3` & `Section 3.4`)**: around any point
`a \in (\mathrm{extChartAt}\,I\,x_0).\mathrm{source}` inside an open neighborhood `W \ni a`, there
exist an open neighborhood `U_a \subseteq W` containing `a`, a radius `r_0 \in (0, 1/2]`, an open
coordinate domain `D` satisfying `\eqref{D_property}`, and a `C^5` cutoff extension
`\Omega_{\mathrm{loc}}` agreeing with `\Omega \circ \psi^{-1}` on `Metric.ball 0 r_0`, such that
for every `C^2` function `g` with `\mathrm{tsupport}(g) \subseteq U_a`, the density-weighted
pullback `F_g` is `C^2_c(D)` and identifies `singularIntegral` and `asymptoticIntegral` with
`localChartSingularIntegral` and `localChartAsymptoticIntegral`. -/
theorem exists_coord_representation_of_support_subset
    (x₀ a : M) (ha_src : a ∈ (extChartAt I x₀).source)
    {W : Set M} (hW_open : IsOpen W) (haW : a ∈ W)
    {Ω : M → ℝ} (hΩ : ContMDiff I 𝓘(ℝ) 5 Ω) :
    ∃ U_a : Set M, IsOpen U_a ∧ a ∈ U_a ∧ U_a ⊆ W ∧
      ∃ (r₀ : ℝ) (D : Set (EuclideanSpace ℝ (Fin (finrank ℝ E))))
        (hD_open : IsOpen D)
        (Ω_loc : EuclideanSpace ℝ (Fin (finrank ℝ E)) → ℝ) (hΩ_loc : ContDiff ℝ 5 Ω_loc),
        0 < r₀ ∧ r₀ ≤ 1 / 2 ∧
        Bornology.IsBounded D ∧
        (∀ y ∈ D, ‖y‖ < 1) ∧
        Metric.ball 0 (r₀ / 3) ⊆ D ∧
        Metric.closedBall 0 (r₀ / 4) ⊆ D ∧
        D ⊆ Metric.ball 0 r₀ ∧
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin (finrank ℝ E))) (2 * r₀) ⊆
          chartCoordTarget I x₀ a ∧
        chartCoordInv I x₀ a ''
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin (finrank ℝ E))) (2 * r₀) ⊆ W ∧
        (∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (finrank ℝ E))) r₀,
          Ω_loc y = Ω (chartCoordInv I x₀ a y)) ∧
        (∀ x ∈ D,
          zeroLevelSet Ω_loc ∩ frontier D = ∅ ∨
          Metric.infDist x (zeroLevelSet Ω_loc ∩ D) <
            Metric.infDist x (zeroLevelSet Ω_loc ∩ frontier D)) ∧
        ∀ {g : M → ℝ}, ContMDiff I 𝓘(ℝ) 2 g → tsupport g ⊆ U_a →
          ∃ F_g : EuclideanSpace ℝ (Fin (finrank ℝ E)) → ℝ,
            ContDiff ℝ 2 F_g ∧
            tsupport F_g ⊆ Metric.closedBall 0 (r₀ / 4) ∧
            (∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (finrank ℝ E))) r₀,
              F_g y = g (chartCoordInv I x₀ a y) *
                chartVolumeDensity (I := I) x₀ (chartCoordInv I x₀ a y)) ∧
            (∀ {ρ ν : ℝ}, 0 < ν →
              singularIntegral I M g Ω ρ ν = localChartSingularIntegral D Ω_loc F_g ρ ν) ∧
            (Integrable
              (fun y : regularZeroEuclidean D Ω_loc ↦ F_g y.1 / ‖normalVec Ω_loc y.1‖)
              (euclideanHypersurfaceMeasure hD_open hΩ_loc) →
              asymptoticIntegral I M (toContMDiffRiemannianMetric) g Ω hΩ =
                localChartAsymptoticIntegral hD_open hΩ_loc F_g ∧
              Integrable (fun y : regularZeroSet I Ω ↦ g y.1 / covectorNormGrad (I := I) Ω y.1)
                (regularZeroVolume (toContMDiffRiemannianMetric) hΩ)) := by
  classical
  let d := finrank ℝ E
  let ψ := chartCoordMap I x₀ a
  let ψ_inv := chartCoordInv I x₀ a
  let V₀ := chartCoordTarget I x₀ a
  let V_W : Set (EuclideanSpace ℝ (Fin d)) := V₀ ∩ ψ_inv ⁻¹' W
  have hVW_open : IsOpen V_W :=
    (continuousOn_chartCoordInv x₀ a).isOpen_inter_preimage
      (isOpen_chartCoordTarget (I := I) x₀ a) hW_open
  have h0_VW : (0 : EuclideanSpace ℝ (Fin d)) ∈ V_W :=
    ⟨zero_mem_chartCoordTarget ha_src, by
      rw [Set.mem_preimage]; dsimp only [ψ_inv]; rw [chartCoordInv_zero ha_src]; exact haW⟩
  obtain ⟨r_V, hr_V_pos, hr_V_sub⟩ := Metric.isOpen_iff.mp hVW_open 0 h0_VW
  let r_max := min (1 / 2) (r_V / 4)
  have hr_max_pos : 0 < r_max := lt_min (by norm_num) (by positivity)
  have hr_max_ball_VW : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (2 * r_max) ⊆ V_W := by
    intro y hy
    apply hr_V_sub
    rw [Metric.mem_closedBall, dist_zero_right] at hy
    rw [Metric.mem_ball, dist_zero_right]
    linarith [min_le_right (1 / 2 : ℝ) (r_V / 4)]
  have hr_max_ball_V : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (2 * r_max) ⊆ V₀ :=
    fun _ hy ↦ (hr_max_ball_VW hy).1
  -- Smooth bump function `η = 1` on `closedBall 0 (r_max / 2)` with `tsupport η ⊆ ball 0 r_max`
  obtain ⟨η, hη_cd, hη_one, _, hη_supp, _⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d))
      (r_max / 2)).exists_contMDiff_one_nhds_tsupport_subset
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin d)))
      Metric.isOpen_ball (Metric.closedBall_subset_ball (by linarith : r_max / 2 < r_max))
  have hη_cd' : ContDiff ℝ 5 η := (contMDiff_iff_contDiff.mp hη_cd).of_le (by simp)
  -- Cutoff extension `Ω_loc` on all of `ℝ^d`
  let Ω_loc : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
    if y ∈ V₀ then η y * Ω (ψ_inv y) else 0
  have hΩ_loc_cd : ContDiff ℝ 5 Ω_loc := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r_max
    · have hyV : y ∈ V₀ := hr_max_ball_V (Metric.closedBall_subset_closedBall
        (by linarith) (Metric.ball_subset_closedBall hy))
      have hev : Ω_loc =ᶠ[𝓝 y] fun z ↦ η z * Ω (ψ_inv z) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
        have hzV : z ∈ V₀ := hr_max_ball_V (Metric.closedBall_subset_closedBall
          (by linarith) (Metric.ball_subset_closedBall hz))
        simp only [Ω_loc, hzV, ↓reduceIte]
      refine ((hη_cd'.contDiffAt).mul ?_).congr_of_eventuallyEq hev
      exact contMDiffAt_iff_contDiffAt.mp
        ((hΩ.comp_contMDiffOn (contMDiffOn_chartCoordInv x₀ a)).contMDiffAt
          ((isOpen_chartCoordTarget x₀ a).mem_nhds hyV))
    · have hnot_supp : y ∉ tsupport η := fun hmem ↦ hy (hη_supp hmem)
      have hev : Ω_loc =ᶠ[𝓝 y] (0 : EuclideanSpace ℝ (Fin d) → ℝ) := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hnot_supp] with z hz0
        change Ω_loc z = 0
        have hz0' : η z = 0 := hz0
        by_cases hzV : z ∈ V₀
        · simp only [Ω_loc, hzV, ↓reduceIte, hz0', zero_mul]
        · simp only [Ω_loc, hzV, ↓reduceIte]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hΩ_agree_half : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r_max / 2),
      Ω_loc y = Ω (ψ_inv y) := by
    intro y hy
    have hy_cl : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (r_max / 2) :=
      Metric.ball_subset_closedBall hy
    have hyV : y ∈ V₀ := hr_max_ball_V (Metric.closedBall_subset_closedBall (by linarith) hy_cl)
    have hη1 : η y = 1 := hη_one.self_of_nhdsSet y hy_cl
    simp only [Ω_loc, hyV, ↓reduceIte, hη1, one_mul]
  obtain ⟨r₀, hr₀_pos, hr₀_le, D, hD_open, hball_sub_D, hD_sub_ball, hD_prop⟩ :=
    exists_open_D_property_any hΩ_loc_cd.continuous (by positivity : 0 < r_max / 2)
  have hr₀_half : r₀ ≤ 1 / 2 := le_trans hr₀_le (by linarith [min_le_left (1 / 2 : ℝ) (r_V / 4)])
  have hr₀_VW : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (2 * r₀) ⊆ V_W :=
    (Metric.closedBall_subset_closedBall (by linarith)).trans hr_max_ball_VW
  have hr₀_target : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (2 * r₀) ⊆ V₀ :=
    fun _ hy ↦ (hr₀_VW hy).1
  have hr₀_W_sub : ψ_inv '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (2 * r₀) ⊆ W := by
    rintro _ ⟨y, hy, rfl⟩
    exact (hr₀_VW hy).2
  have hD_bdd : Bornology.IsBounded D :=
    (Metric.isBounded_ball (x := (0 : EuclideanSpace ℝ (Fin d))) (r := r₀)).subset hD_sub_ball
  have hD_unit : ∀ y ∈ D, ‖y‖ < 1 := fun y hy ↦ by
    have hy_norm : ‖y‖ < r₀ := by simpa [Metric.mem_ball, dist_zero_right] using hD_sub_ball hy
    linarith
  have hΩ_agree_r₀ : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r₀,
      Ω_loc y = Ω (ψ_inv y) := fun y hy ↦
    hΩ_agree_half y (Metric.ball_subset_ball hr₀_le hy)
  let U_a : Set M := ψ_inv '' Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r₀ / 4)
  let K_D : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 (r₀ / 4)
  have hK_D_comp : IsCompact K_D := isCompact_closedBall 0 (r₀ / 4)
  have hK_D_sub : K_D ⊆ D :=
    (Metric.closedBall_subset_ball (by linarith : r₀ / 4 < r₀ / 3)).trans hball_sub_D
  have hUa_sub_W : U_a ⊆ W :=
    (Set.image_mono (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by linarith)))).trans hr₀_W_sub
  have hUa_open : IsOpen U_a := by
    have heq : U_a = (extChartAt I x₀).source ∩ ψ ⁻¹' Metric.ball 0 (r₀ / 4) := by
      ext x
      simp only [U_a, Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
      refine ⟨?_, fun ⟨hx_src, hxB⟩ ↦ ⟨ψ x, hxB, chartCoordInv_leftInv hx_src⟩⟩
      rintro ⟨y, hyB, rfl⟩
      have hyV : y ∈ V₀ := hr₀_target (Metric.ball_subset_closedBall
        (Metric.ball_subset_ball (by linarith) hyB))
      refine ⟨chartCoordInv_mapsTo x₀ a hyV, ?_⟩
      dsimp only [ψ, ψ_inv]
      rwa [chartCoordMap_rightInv hyV]
    rw [heq]
    exact (continuousOn_chartCoordMap x₀ a).isOpen_inter_preimage
      (isOpen_extChartAt_source x₀) Metric.isOpen_ball
  have ha_Ua : a ∈ U_a :=
    ⟨0, Metric.mem_ball_self (by positivity), chartCoordInv_zero ha_src⟩
  refine ⟨U_a, hUa_open, ha_Ua, hUa_sub_W, r₀, D, hD_open, Ω_loc, hΩ_loc_cd, hr₀_pos, hr₀_half,
    hD_bdd, hD_unit, hball_sub_D, hK_D_sub, hD_sub_ball, hr₀_target, hr₀_W_sub,
    hΩ_agree_r₀, hD_prop, ?_⟩
  intro g hg hg_supp
  let F_g : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
    if y ∈ V₀ then
      g (ψ_inv y) * chartVolumeDensity (I := I) x₀ (ψ_inv y)
    else 0
  have hg_supp_KD : tsupport g ⊆ ψ_inv '' K_D :=
    hg_supp.trans (Set.image_mono Metric.ball_subset_closedBall)
  have hFg_supp_KD : tsupport F_g ⊆ K_D := by
    refine closure_minimal (Function.support_subset_iff'.mpr fun y hyK ↦ ?_) hK_D_comp.isClosed
    by_cases hyV : y ∈ V₀
    · have hnot_g : ψ_inv y ∉ tsupport g := by
        intro hmem
        obtain ⟨z, hzK, hzy⟩ := hg_supp_KD hmem
        have hzV : z ∈ V₀ := hr₀_target (Metric.closedBall_subset_closedBall
          (by linarith) hzK)
        have hzy_eq : z = y := by
          have hψ := congrArg ψ hzy
          dsimp only [ψ, ψ_inv] at hψ
          rwa [chartCoordMap_rightInv hzV, chartCoordMap_rightInv hyV] at hψ
        exact hyK (hzy_eq ▸ hzK)
      simp only [F_g, hyV, ↓reduceIte, image_eq_zero_of_notMem_tsupport hnot_g, zero_mul]
    · simp only [F_g, hyV, ↓reduceIte]
  have hFg_cd : ContDiff ℝ 2 F_g := by
    have _ : IsManifold I (2 + 1) M :=
      IsManifold.of_le (n := 5) (by norm_cast : (2 + 1 : ℕ∞ω) ≤ 5)
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r₀
    · have hyV : y ∈ V₀ := hr₀_target (Metric.closedBall_subset_closedBall
        (by linarith) (Metric.ball_subset_closedBall hy))
      have hev : F_g =ᶠ[𝓝 y] fun z ↦ g (ψ_inv z) * chartVolumeDensity (I := I) x₀ (ψ_inv z) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
        have hzV : z ∈ V₀ := hr₀_target (Metric.closedBall_subset_closedBall
          (by linarith) (Metric.ball_subset_closedBall hz))
        simp only [F_g, hzV, ↓reduceIte]
      refine (ContDiffAt.mul ?_ ?_).congr_of_eventuallyEq hev
      · exact contMDiffAt_iff_contDiffAt.mp
          ((hg.comp_contMDiffOn
            ((contMDiffOn_chartCoordInv (I := I) x₀ a).of_le
              (by norm_cast : (2 : ℕ∞ω) ≤ 5))).contMDiffAt
            ((isOpen_chartCoordTarget x₀ a).mem_nhds hyV))
      · have hdens_cd : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ) 2
            (chartVolumeDensity (I := I) x₀ ∘ ψ_inv) V₀ := by
          refine (TauCeti.contMDiffOn_chartVolumeDensity (I := I) (n := 2) x₀).comp
            ((contMDiffOn_chartCoordInv x₀ a).of_le (by norm_cast : (2 : ℕ∞ω) ≤ 5)) fun z hz ↦ ?_
          rw [TangentBundle.trivializationAt_baseSet (I := I), ← extChartAt_source (I := I)]
          exact chartCoordInv_mapsTo x₀ a hz
        exact contMDiffAt_iff_contDiffAt.mp
          (hdens_cd.contMDiffAt ((isOpen_chartCoordTarget x₀ a).mem_nhds hyV))
    · have hnot_supp : y ∉ tsupport F_g := fun hmem ↦ hy
        (Metric.ball_subset_ball (by linarith) (Metric.closedBall_subset_ball
          (by linarith : r₀ / 4 < r₀ / 2) (hFg_supp_KD hmem)))
      exact contDiffAt_const.congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp hnot_supp)
  have hFg_agree_r₀ : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r₀,
      F_g y = g (chartCoordInv I x₀ a y) * chartVolumeDensity (I := I) x₀ (ψ_inv y) := by
    intro y hy
    have hyV : y ∈ V₀ := hr₀_target (Metric.closedBall_subset_closedBall
      (by linarith) (Metric.ball_subset_closedBall hy))
    simp only [F_g, hyV, ↓reduceIte]
    rfl
  have hD_targ_sub : D ⊆ V₀ := hD_sub_ball.trans
    (Metric.ball_subset_closedBall.trans
      ((Metric.closedBall_subset_closedBall (by linarith)).trans hr₀_target))
  refine ⟨F_g, hFg_cd, hFg_supp_KD, hFg_agree_r₀, ?_, ?_⟩
  · intro ρ ν hν0
    exact ambient_singularIntegral_eq_localChart x₀ a hD_open hD_bdd hD_targ_sub
      hK_D_comp hK_D_sub hΩ hΩ_loc_cd (fun y hyD ↦ hΩ_agree_r₀ y (hD_sub_ball hyD))
      hg hg_supp_KD hFg_cd.continuous (fun y hyD ↦ hFg_agree_r₀ y (hD_sub_ball hyD))
      ρ ν hν0.ne'
  · intro hqloc_int
    exact hypersurface_asymptoticIntegral_eq_localChart x₀ a hD_open hD_targ_sub
      hΩ hΩ_loc_cd (fun y hyD ↦ hΩ_agree_r₀ y (hD_sub_ball hyD))
      hg (hg_supp_KD.trans (Set.image_mono hK_D_sub))
      (fun y hyD ↦ hFg_agree_r₀ y (hD_sub_ball hyD)) hqloc_int

end ChartIntegralIdentities

end Papers.arxiv_2509_21604
