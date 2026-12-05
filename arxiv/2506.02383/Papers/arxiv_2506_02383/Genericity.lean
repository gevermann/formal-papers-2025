module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Rego, C. Rojas, X. Wen, "Rescaled
   topological entropy", arXiv:2506.02383, https://arxiv.org/abs/2506.02383v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.GDelta.Basic
public import Papers.arxiv_2506_02383.HyperbolicIsolation

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Calculus.Sard.EqualDimension
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Topology

/-!
# $C^r$-Genericity of Hyperbolic Singularities and Periodic Orbit Growth (Corollary 2)

Establishes openness, density, and residuality of `{X | ∀ x ∈ singSet X,
IsHyperbolicSingularityAt X x}` in `crSectionTopology r` (`1 ≤ r`) on a closed boundaryless
manifold, and deduces Corollary 2 (`\eqref{precatorinho}` for $C^r$-generic rescaling expansive or
$k^*$-expansive vector fields).

## Main declarations

- `isOpen_setOf_forall_isHyperbolicSingularityAt`, `dense_setOf_forall_isHyperbolicSingularityAt`,
  `residual_setOf_forall_isHyperbolicSingularityAt`: openness, density, and residuality in
  `crSectionTopology r` (`1 ≤ r`).
- `eventually_residual_isDynamicallyIsolatedSing`,
  `eventually_residual_periodicOrbitCount_limsup_le`,
  `eventually_residual_periodicOrbitCount_toReal_limsup_le`,
  `eventually_residual_periodicOrbitCount_limsup_le_of_isKStarExpansive`,
  `eventually_residual_periodicOrbitCount_toReal_limsup_le_of_isKStarExpansive`: Corollary 2.

## Source correspondence & errata

Corresponds to `Rescaled_topological_entropy_arXiv1.tex`
(`arXiv:2506.02383v1`), Section 1, lines 261–271, and Corollary 2. Source discrepancies: none.
-/

public section

namespace Papers.arxiv_2506_02383

open Bundle Filter MeasureTheory Metric NormedSpace Set Topology
open scoped ContDiff ENNReal Manifold NNReal

noncomputable section

section EuclideanHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma exists_mem_ball_forall_isUnit_fderiv_of_add_eq_zero {F : E → E}
    (hF : Differentiable ℝ F) {δ : ℝ} (hδ : 0 < δ) :
    ∃ v ∈ Metric.ball (0 : E) δ, ∀ z : E, F z + v = 0 → IsUnit (fderiv ℝ F z) := by
  let _ : MeasurableSpace E := borel E; have : BorelSpace E := ⟨rfl⟩
  obtain ⟨y, hy_ball, hy_reg⟩ := (hF.dense_compl_image_criticalPoints rfl).inter_open_nonempty
    (Metric.ball (0 : E) δ) Metric.isOpen_ball ⟨0, Metric.mem_ball_self hδ⟩
  refine ⟨-y, by rw [mem_ball_zero_iff, norm_neg]; exact mem_ball_zero_iff.mp hy_ball,
    fun z hFz ↦ ?_⟩
  have hFzy : F z = y := by simpa using eq_neg_of_add_eq_zero_left hFz
  have hsurj : Function.Surjective (fderiv ℝ F z) := fun w ↦ by
    by_contra hnw; exact hy_reg ⟨z, fun hs ↦ hnw (hs w), hFzy⟩
  exact ContinuousLinearMap.isUnit_iff_bijective.mpr
    ⟨LinearMap.injective_iff_surjective.mpr hsurj, hsurj⟩

private lemma contDiffBump_eq_zero_of_notMem_closedBall {z₀ : E} (χ : ContDiffBump z₀) {z : E}
    (hz : z ∉ Metric.closedBall z₀ χ.rOut) : χ z = 0 := by
  by_contra hne
  exact hz (Metric.ball_subset_closedBall (χ.support_eq ▸ Function.mem_support.mpr hne))

end EuclideanHelpers

section ManifoldGenericity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]

section WhitneyOpenness

variable {r : WithTop ℕ∞} [IsManifold I r M] [IsManifold I.tangent r (TangentBundle I M)]

private lemma isOpen_preimage_chartJetSet_zero_section (c : M) (m : ℕ)
    (hm : (m : WithTop ℕ∞) ≤ r) {K₀ : Set E} (hK₀_comp : IsCompact K₀)
    (hK₀_sub : K₀ ⊆ (extChartAt I c).target) {W : Set (E [×m]→L[ℝ] (E × E))} (hW : IsOpen W) :
    IsOpen {X : Cₛ^r⟮I; E, fun x : M ↦ TangentSpace I x⟯ | ∀ w ∈ K₀,
      iteratedFDerivWithin ℝ m
        (extChartAt I.tangent (⟨c, 0⟩ : TangentBundle I M) ∘ sectionToContMDiffMap r X ∘
          (extChartAt I c).symm) (extChartAt I c).target w ∈ W} := by
  let _ : CompactSpace K₀ := isCompact_iff_compactSpace.mp hK₀_comp
  have hK_comp : IsCompact (range fun z : K₀ ↦ (⟨z.1, hK₀_sub z.2⟩ : (extChartAt I c).target)) :=
    isCompact_range (continuous_subtype_val.subtype_mk _)
  let _ : TopologicalSpace C^r⟮I, M; I.tangent, TangentBundle I M⟯ :=
    ContMDiffMap.manifoldWeakWhitneyTopology
  convert (ContMDiffMap.isOpen_chartJetSet c (⟨c, 0⟩ : TangentBundle I M) m hm hK_comp
    hW).preimage (f := sectionToContMDiffMap r) continuous_induced_dom using 1
  ext X; simp only [mem_ofPred_eq, mem_preimage, ContMDiffMap.mem_chartJetSet]
  refine ⟨fun h z ⟨⟨w, hw⟩, hw_eq⟩ ↦ ?_, fun h w hw ↦ (h ⟨w, hK₀_sub hw⟩ ⟨⟨w, hw⟩, rfl⟩).2⟩
  have hzw : w = z.1 := congrArg Subtype.val hw_eq; subst hzw
  exact ⟨(extChartAt_tangent_zero_sectionToContMDiffMap (r := r) c X (hK₀_sub hw)).1, h z.1 hw⟩

private lemma isOpen_forall_localCoordVecField_mem (c : M) {K₀ : Set E} (hK₀_comp : IsCompact K₀)
    (hK₀_sub : K₀ ⊆ (extChartAt I c).target) {U₀ : Set E} (hU₀ : IsOpen U₀) :
    IsOpen {X : Cₛ^r⟮I; E, fun x : M ↦ TangentSpace I x⟯ |
      ∀ z ∈ K₀, localCoordVecField c X z ∈ U₀} := by
  let π₀ (A : E [×0]→L[ℝ] (E × E)) : E := ((continuousMultilinearCurryFin0 ℝ E (E × E)) A).2
  convert isOpen_preimage_chartJetSet_zero_section (I := I) c 0 (by simp) hK₀_comp hK₀_sub
    (hU₀.preimage (continuous_snd.comp (continuousMultilinearCurryFin0 ℝ E (E × E)).continuous))
      using 1
  ext X; simp only [mem_ofPred_eq, mem_preimage]; refine forall₂_congr fun w hw ↦ ?_
  have h1 := (extChartAt_tangent_zero_sectionToContMDiffMap (r := r) c X (hK₀_sub hw)).2
  simp only [continuousMultilinearCurryFin0_apply, iteratedFDerivWithin_zero_apply,
    Function.comp_apply, h1]

variable [BoundarylessManifold I M]

private lemma contDiffOn_localCoordVecField_of_section (c : M)
    (X : Cₛ^r⟮I; E, fun w : M ↦ TangentSpace I w⟯) :
    ContDiffOn ℝ r (localCoordVecField c X) (extChartAt I c).target := by
  have hopen_tgt : IsOpen (extChartAt I c).target := isOpen_extChartAt_target_of_boundaryless c
  set p₀ : TangentBundle I M := ⟨c, 0⟩
  set G := extChartAt I.tangent p₀ ∘ sectionToContMDiffMap r X ∘ (extChartAt I c).symm
  intro w hw; have h1 := extChartAt_tangent_zero_sectionToContMDiffMap (r := r) c X hw
  have hext_at : ContMDiffAt I.tangent 𝓘(ℝ, E × E) r (extChartAt I.tangent p₀) _ :=
    contMDiffAt_extChartAt' (by rw [← extChartAt_source (I := I.tangent)]; exact h1.1)
  have hG_cd : ContDiffAt ℝ r G w := contMDiffAt_iff_contDiffAt.mp (hext_at.comp w
    ((X.contMDiff _).comp w ((contMDiffOn_extChartAt_symm c w hw).contMDiffAt
      (hopen_tgt.mem_nhds hw))))
  have hev : (ContinuousLinearMap.snd ℝ E E) ∘ G =ᶠ[𝓝 w] localCoordVecField c X := by
    filter_upwards [hopen_tgt.mem_nhds hw] with z hz
    exact congrArg Prod.snd (extChartAt_tangent_zero_sectionToContMDiffMap (r := r) c X hz).2
  exact (((ContinuousLinearMap.snd ℝ E E).contDiff.contDiffAt.comp w
    hG_cd).congr_of_eventuallyEq hev.symm).contDiffWithinAt

private lemma isOpen_forall_fderiv_localCoordVecField_mem (hr : 1 ≤ r) (c : M) {K₀ : Set E}
    (hK₀_comp : IsCompact K₀) (hK₀_sub : K₀ ⊆ (extChartAt I c).target) {U₁ : Set (E →L[ℝ] E)}
    (hU₁ : IsOpen U₁) :
    IsOpen {X : Cₛ^r⟮I; E, fun x : M ↦ TangentSpace I x⟯ |
      ∀ z ∈ K₀, fderiv ℝ (localCoordVecField c X) z ∈ U₁} := by
  let π₁ (A : E [×1]→L[ℝ] (E × E)) : E →L[ℝ] E :=
    (ContinuousLinearMap.snd ℝ E E).comp (continuousMultilinearCurryFin1 ℝ E (E × E) A)
  have hπ₁_cont : Continuous π₁ :=
    (ContinuousLinearMap.compL ℝ E (E × E) E (ContinuousLinearMap.snd ℝ E E)).continuous.comp
      (continuousMultilinearCurryFin1 ℝ E (E × E)).continuous
  have hopen_tgt : IsOpen (extChartAt I c).target := isOpen_extChartAt_target_of_boundaryless c
  convert isOpen_preimage_chartJetSet_zero_section (I := I) c 1 (by simpa using hr) hK₀_comp hK₀_sub
    (hU₁.preimage hπ₁_cont) using 1
  ext X; simp only [mem_ofPred_eq, mem_preimage]; refine forall₂_congr fun w hw ↦ ?_
  set G := extChartAt I.tangent (⟨c, 0⟩ : TangentBundle I M) ∘ sectionToContMDiffMap r X ∘
    (extChartAt I c).symm
  have hG_ev : G =ᶠ[𝓝 w] fun z ↦ (z, localCoordVecField c X z) := by
    filter_upwards [hopen_tgt.mem_nhds (hK₀_sub hw)] with z hz
    exact (extChartAt_tangent_zero_sectionToContMDiffMap (r := r) c X hz).2
  have hsnd_diff := (((contDiffOn_localCoordVecField_of_section c X).of_le hr w
    (hK₀_sub hw)).contDiffAt (hopen_tgt.mem_nhds (hK₀_sub hw))).differentiableAt one_ne_zero
  have hG_fderiv := (((hasFDerivAt_id w).prodMk hsnd_diff.hasFDerivAt).congr_of_eventuallyEq
    hG_ev).fderiv
  have heq : π₁ (iteratedFDerivWithin ℝ 1 G (extChartAt I c).target w) =
      fderiv ℝ (localCoordVecField c X) w := by
    rw [iteratedFDerivWithin_of_isOpen 1 hopen_tgt (hK₀_sub hw)]
    ext v; simp [π₁, iteratedFDeriv_one_apply, hG_fderiv]
  rw [heq]

private lemma tendsto_add_sum_smul_crSectionTopology {P : Type*} {l₀ : Filter P} {d : ℕ}
    (X : Cₛ^r⟮I; E, fun x : M ↦ TangentSpace I x⟯)
    (S : Fin d → Cₛ^r⟮I; E, fun x : M ↦ TangentSpace I x⟯)
    {φ : Fin d → P → ℝ} (hφ : ∀ l : Fin d, Tendsto (φ l) l₀ (𝓝 0)) :
    Tendsto (fun p : P ↦ X + ∑ l : Fin d, φ l p • S l) l₀ (𝓝 X) := by
  let _ : TopologicalSpace C^r⟮I, M; I.tangent, TangentBundle I M⟯ :=
    ContMDiffMap.manifoldWeakWhitneyTopology
  rw [nhds_induced, tendsto_comap_iff, ContMDiffMap.tendsto_manifoldWeakWhitney_iff]
  intro x y m hm K hK V hV hX_mem; have hX_jet := ContMDiffMap.mem_chartJetSet.mp hX_mem
  set y₀ := y.proj; set T := trivializationAt E (fun w : M ↦ TangentSpace I w) y₀
  have hopen_x : IsOpen (extChartAt I x).target := isOpen_extChartAt_target_of_boundaryless x
  set U_dom : Set E := (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' (chartAt H y₀).source
  have hU_open : IsOpen U_dom :=
    (continuousOn_extChartAt_symm x).isOpen_inter_preimage hopen_x (chartAt H y₀).open_source
  have hK_sub_U (z) (hz : z ∈ K) : (z : E) ∈ U_dom :=
    ⟨z.2, (extChartAt_tangent_sectionToContMDiffMap (r := r) y X _).1.mp (hX_jet z hz).1⟩
  let G (Y : Cₛ^r⟮I; E, fun w : M ↦ TangentSpace I w⟯) : E → E × E :=
    extChartAt I.tangent y ∘ sectionToContMDiffMap r Y ∘ (extChartAt I x).symm
  have hG_cd (Y : Cₛ^r⟮I; E, fun w : M ↦ TangentSpace I w⟯) : ContDiffOn ℝ m (G Y) U_dom := by
    intro w ⟨hw_t, hw_y⟩
    have hsrc_y := (extChartAt_tangent_sectionToContMDiffMap (r := r) y Y _).1.mpr hw_y
    have hext_at : ContMDiffAt I.tangent 𝓘(ℝ, E × E) r (extChartAt I.tangent y) _ :=
      contMDiffAt_extChartAt' (by rwa [← extChartAt_source (I := I.tangent)])
    exact ((contMDiffAt_iff_contDiffAt.mp (hext_at.comp w ((Y.contMDiff _).comp w
      ((contMDiffOn_extChartAt_symm x w hw_t).contMDiffAt
        (hopen_x.mem_nhds hw_t))))).of_le hm).contDiffWithinAt
  let F₀ : E → E × E := G X; let F (l : Fin d) (w : E) : E × E := G (X + S l) w - G X w
  have hF₀_cd : ContDiffOn ℝ m F₀ U_dom := hG_cd X
  have hF_cd (l : Fin d) : ContDiffOn ℝ m (F l) U_dom := (hG_cd (X + S l)).sub (hG_cd X)
  have hG_decomp (p : P) {w : E} (hw : w ∈ U_dom) :
      G (X + ∑ l : Fin d, φ l p • S l) w = F₀ w + ∑ l : Fin d, φ l p • F l w := by
    set u := (extChartAt I x).symm w
    have hY (Y : Cₛ^r⟮I; E, fun q : M ↦ TangentSpace I q⟯) :
        G Y w = (extChartAt I y₀ u, T.continuousLinearMapAt ℝ u (Y u)) :=
      (extChartAt_tangent_sectionToContMDiffMap (r := r) y Y u).2 hw.2
    have hFl (l : Fin d) : F l w = (0, T.continuousLinearMapAt ℝ u (S l u)) := by
      dsimp only [F]; rw [hY (X + S l), hY X]; refine Prod.ext (by simp) ?_
      change T.continuousLinearMapAt ℝ u (X u + S l u) - T.continuousLinearMapAt ℝ u (X u) = _
      rw [map_add, add_sub_cancel_left]
    dsimp only [F₀]; rw [hY (X + ∑ l : Fin d, φ l p • S l), hY X]
    have hval : (X + ∑ l : Fin d, φ l p • S l) u = X u + ∑ l : Fin d, φ l p • S l u := by
      simp [sum_section_apply]
    rw [hval, map_add, map_sum]; ext <;> simp [hFl, map_smul, Prod.fst_sum, Prod.snd_sum]
  set K₀_E : Set E := Subtype.val '' K; have hK₀_comp := hK.image continuous_subtype_val
  have hK₀_sub_U : K₀_E ⊆ U_dom := by rintro _ ⟨z, hz, rfl⟩; exact hK_sub_U z hz
  have hD0_cont : ContinuousOn (iteratedFDeriv ℝ m F₀) U_dom :=
    (hF₀_cd.continuousOn_iteratedFDerivWithin le_rfl hU_open.uniqueDiffOn).congr fun w hw ↦
      (iteratedFDerivWithin_of_isOpen m hU_open hw).symm
  have hDl_cont (l : Fin d) : ContinuousOn (iteratedFDeriv ℝ m (F l)) U_dom :=
    ((hF_cd l).continuousOn_iteratedFDerivWithin le_rfl hU_open.uniqueDiffOn).congr fun w hw ↦
      (iteratedFDerivWithin_of_isOpen m hU_open hw).symm
  obtain ⟨ε, hε_pos, hthick⟩ :=
    (hK₀_comp.image_of_continuousOn (hD0_cont.mono hK₀_sub_U)).exists_thickening_subset_open hV
      (by rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
          have hmem := (hX_jet z hz).2; rwa [iteratedFDerivWithin_of_isOpen m hopen_x z.2] at hmem)
  have hbound_l (l : Fin d) : ∃ M_l > 0, ∀ w ∈ K₀_E, ‖iteratedFDeriv ℝ m (F l) w‖ ≤ M_l := by
    obtain ⟨B, hB⟩ := (hK₀_comp.image_of_continuousOn
      (continuous_norm.comp_continuousOn ((hDl_cont l).mono hK₀_sub_U))).bddAbove
    exact ⟨max 1 B, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
      fun w hw ↦ (hB ⟨w, hw, rfl⟩).trans (le_max_right _ _)⟩
  choose M_l hM_pos hM_bound using hbound_l
  have hev_all : ∀ᶠ p in l₀, ∀ l : Fin d, |φ l p| < ε / (((d : ℝ) + 1) * M_l l) :=
    Filter.eventually_all.mpr fun l ↦ (Metric.tendsto_nhds.mp (hφ l) _
      (div_pos hε_pos (mul_pos (show 0 < (d : ℝ) + 1 by positivity) (hM_pos l)))).mono
      fun p hp ↦ by simpa only [Real.dist_eq, sub_zero] using hp
  filter_upwards [hev_all] with p hp; refine ContMDiffMap.mem_chartJetSet.mpr fun z hz ↦ ?_
  have hz_U : (z : E) ∈ U_dom := hK_sub_U z hz
  refine ⟨(extChartAt_tangent_sectionToContMDiffMap (r := r) y _ _).1.mpr hz_U.2, ?_⟩
  rw [iteratedFDerivWithin_of_isOpen m hopen_x z.2]
  have hev_z : G (X + ∑ l : Fin d, φ l p • S l) =ᶠ[𝓝 (z : E)]
      F₀ + fun w ↦ ∑ l : Fin d, φ l p • F l w :=
    Filter.mem_of_superset (hU_open.mem_nhds hz_U) fun w hw ↦ hG_decomp p hw
  have hF₀_at := (hF₀_cd _ hz_U).contDiffAt (hU_open.mem_nhds hz_U)
  have hFl_at (l : Fin d) := (hF_cd l _ hz_U).contDiffAt (hU_open.mem_nhds hz_U)
  have hsmul_at (l : Fin d) := (hFl_at l).const_smul (φ l p)
  have hjet_eq : iteratedFDeriv ℝ m (G (X + ∑ l : Fin d, φ l p • S l)) (z : E) =
      iteratedFDeriv ℝ m F₀ (z : E) + ∑ l : Fin d, φ l p • iteratedFDeriv ℝ m (F l) (z : E) := by
    rw [(hev_z.iteratedFDeriv ℝ m).eq_of_nhds,
      iteratedFDeriv_add_apply hF₀_at (ContDiffAt.sum fun l _ ↦ hsmul_at l),
      iteratedFDeriv_fun_sum_apply fun l _ ↦ hsmul_at l]
    congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [← iteratedFDerivWithin_univ (𝕜 := ℝ)]
    exact iteratedFDerivWithin_const_smul_apply (a := φ l p) (hFl_at l).contDiffWithinAt
      uniqueDiffOn_univ (mem_univ _)
  change iteratedFDeriv ℝ m (G (X + ∑ l : Fin d, φ l p • S l)) (z : E) ∈ V; rw [hjet_eq]
  refine hthick (Metric.mem_thickening_iff.mpr ⟨_, ⟨(z : E), ⟨z, hz, rfl⟩, rfl⟩, ?_⟩)
  rw [dist_eq_norm, add_sub_cancel_left]; have hdne : (d : ℝ) + 1 ≠ 0 := by positivity
  have hsum_norm : ‖∑ l : Fin d, φ l p • iteratedFDeriv ℝ m (F l) (z : E)‖ ≤
      ∑ _l : Fin d, (ε / ((d : ℝ) + 1)) :=
    (norm_sum_le _ _).trans <| Finset.sum_le_sum fun l _ ↦ by
      rw [norm_smul, Real.norm_eq_abs]
      calc |φ l p| * ‖iteratedFDeriv ℝ m (F l) (z : E)‖
          ≤ (ε / (((d : ℝ) + 1) * M_l l)) * M_l l :=
            mul_le_mul (hp l).le (hM_bound l (z : E) ⟨z, hz, rfl⟩) (norm_nonneg _)
              (div_pos hε_pos (mul_pos (by positivity) (hM_pos l))).le
        _ = ε / ((d : ℝ) + 1) := by have hmne := (hM_pos l).ne'; field_simp [hmne, hdne]
  calc ‖∑ l : Fin d, φ l p • iteratedFDeriv ℝ m (F l) (z : E)‖
      ≤ (d : ℝ) * (ε / ((d : ℝ) + 1)) := by simpa using hsum_norm
    _ < ((d : ℝ) + 1) * (ε / ((d : ℝ) + 1)) :=
        mul_lt_mul_of_pos_right (by linarith) (div_pos hε_pos (by positivity))
    _ = ε := by field_simp [hdne]

variable [CompactSpace M]

private lemma isOpen_setOf_forall_fderiv_prop_on_isCompact (hr : 1 ≤ r) {K : Set M}
    (hK : IsCompact K) {P : (E →L[ℝ] E) → Prop} (hP_open : IsOpen {A : E →L[ℝ] E | P A})
    (hP_conj : ∀ (e : E ≃L[ℝ] E) (A : E →L[ℝ] E),
      P ((e : E →L[ℝ] E).comp (A.comp (e.symm : E →L[ℝ] E))) ↔ P A) :
    IsOpen {X : Cₛ^r⟮I; E, fun x : M ↦ TangentSpace I x⟯ |
      ∀ x ∈ K, X x = 0 → P (fderiv ℝ (localCoordVecField x X) (extChartAt I x x))} := by
  rw [isOpen_iff_forall_mem_open]; intro X₀ hX₀
  have hloc (p : M) : ∃ (U_M : Set M) (W_sec : Set Cₛ^r⟮I; E, fun x : M ↦ TangentSpace I x⟯),
      p ∈ K → IsOpen U_M ∧ p ∈ U_M ∧ IsOpen W_sec ∧ X₀ ∈ W_sec ∧
        ∀ X ∈ W_sec, ∀ x ∈ U_M, X x = 0 →
          P (fderiv ℝ (localCoordVecField x X) (extChartAt I x x)) := by
    by_cases hpK : p ∈ K
    · have : FiniteDimensional ℝ E := finiteDimensional_model_of_point (I := I) p
      set φ_p := extChartAt I p; set z_p := φ_p p
      have hopen_p : IsOpen φ_p.target := isOpen_extChartAt_target_of_boundaryless p
      have hnhds_t := hopen_p.mem_nhds (mem_extChartAt_target p)
      by_cases hp0 : X₀ p = 0
      · have hf_cont :=
          ((contDiffOn_localCoordVecField_of_section p X₀).of_le hr).continuousOn_fderiv_of_isOpen
            hopen_p le_rfl
        obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hnhds_t
          ((hf_cont.continuousAt hnhds_t).preimage_mem_nhds (hP_open.mem_nhds (hX₀ p hpK hp0))))
        have hcb := Metric.closedBall_subset_ball (x := z_p) (half_lt_self hε)
        refine ⟨extChartAtOpenBall I p (ε / 2),
          {X | ∀ z ∈ Metric.closedBall z_p (ε / 2),
            fderiv ℝ (localCoordVecField p X) z ∈ {A | P A}},
          fun _ ↦ ⟨isOpen_extChartAtOpenBall I p _, self_mem_extChartAtOpenBall I p (half_pos hε),
            isOpen_forall_fderiv_localCoordVecField_mem hr p (isCompact_closedBall z_p _)
              (fun z hz ↦ (hball (hcb hz)).1) hP_open,
            fun z hz ↦ (hball (hcb hz)).2, fun X hX x hx hx0 ↦ ?_⟩⟩
        have hP_px := hX (φ_p x) (Metric.ball_subset_closedBall hx.2)
        obtain ⟨e, he_eq⟩ :=
          exists_conj_fderiv_localCoordVecField_at_zero (X.contMDiff.of_le hr) hx.1 hx0
        rw [he_eq] at hP_px; exact (hP_conj e _).mp hP_px
      · have hVz_ne : localCoordVecField p X₀ z_p ≠ 0 := fun h0 ↦ hp0 <| by
          set T := trivializationAt E (fun x : M ↦ TangentSpace I x) p
          have h1 : T.continuousLinearMapAt ℝ p (X₀ p) = 0 := by
            rwa [trivializationAt_continuousLinearMapAt_eq_localCoordVecField_apply p X₀
              (mem_extChartAt_source p)]
          simpa [h1] using (T.symmL_continuousLinearMapAt (R := ℝ)
            (FiberBundle.mem_baseSet_trivializationAt' p) (X₀ p)).symm
        obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hnhds_t
          (((continuousOn_localCoordVecField p X₀.contMDiff.continuous).continuousAt
            hnhds_t).preimage_mem_nhds (isClosed_singleton.isOpen_compl.mem_nhds hVz_ne)))
        have hcb := Metric.closedBall_subset_ball (x := z_p) (half_lt_self hε)
        refine ⟨extChartAtOpenBall I p (ε / 2),
          {X | ∀ z ∈ Metric.closedBall z_p (ε / 2), localCoordVecField p X z ∈ ({0}ᶜ : Set E)},
          fun _ ↦ ⟨isOpen_extChartAtOpenBall I p _, self_mem_extChartAtOpenBall I p (half_pos hε),
            isOpen_forall_localCoordVecField_mem p (isCompact_closedBall z_p _)
              (fun z hz ↦ (hball (hcb hz)).1) isClosed_singleton.isOpen_compl,
            fun z hz ↦ (hball (hcb hz)).2, fun X hX x hx hx0 ↦
              False.elim (hX (φ_p x) (Metric.ball_subset_closedBall hx.2)
                (localCoordVecField_eq_zero_of_eq_zero hx.1 hx0))⟩⟩
    · exact ⟨∅, univ, fun h ↦ False.elim (hpK h)⟩
  choose U_M W_sec hprops using hloc
  obtain ⟨F, hF_sub, hF_cov⟩ := hK.elim_nhds_subcover U_M
    (fun p hp ↦ (hprops p hp).1.mem_nhds (hprops p hp).2.1)
  refine ⟨⋂ p ∈ F, W_sec p, fun X hX x hxK hx0 ↦ ?_,
    isOpen_biInter_finset fun p hp ↦ (hprops p (hF_sub p hp)).2.2.1,
    mem_iInter₂.mpr fun p hp ↦ (hprops p (hF_sub p hp)).2.2.2.1⟩
  obtain ⟨p, hpF, hxU⟩ := mem_iUnion₂.mp (hF_cov hxK)
  exact (hprops p (hF_sub p hpF)).2.2.2.2 X (mem_iInter₂.mp hX p hpF) x hxU hx0

/-- **Openness of hyperbolic singularities in `crSectionTopology r`** (`1 ≤ r`). -/
theorem isOpen_setOf_forall_isHyperbolicSingularityAt (hr : 1 ≤ r) :
    IsOpen {X : Cₛ^r⟮I; E, fun x : M ↦ TangentSpace I x⟯ |
      ∀ x ∈ singSet X, IsHyperbolicSingularityAt X x} := by
  rcases isEmpty_or_nonempty M with hE | ⟨⟨p₀⟩⟩
  · convert isOpen_univ using 1; ext X; exact ⟨fun _ ↦ trivial, fun _ x ↦ hE.elim x⟩
  have : FiniteDimensional ℝ E := finiteDimensional_model_of_point (I := I) p₀
  have heq : {X : Cₛ^r⟮I; E, fun x : M ↦ TangentSpace I x⟯ |
      ∀ x ∈ singSet X, IsHyperbolicSingularityAt X x} =
    {X : Cₛ^r⟮I; E, fun x : M ↦ TangentSpace I x⟯ |
      ∀ x ∈ (univ : Set M), X x = 0 →
        (fderiv ℝ (localCoordVecField x X) (extChartAt I x x)).IsSpectrallyHyperbolic} := by
    ext X; simp only [mem_ofPred_eq, mem_univ, true_imp_iff, mem_singSet_iff,
      isHyperbolicSingularityAt_iff_localCoordVecField, Dynamics.isHyperbolicSingularity_iff]
    refine forall_congr' fun x ↦ ⟨fun h hx0 μ hμ ↦ (h hx0).2.2 μ
      ((Dynamics.mem_complexifiedSpectrum_iff_aeval_charpoly _ μ).mpr hμ), fun h hx0 ↦
      ⟨(contDiffAt_localCoordVecField_self x (X.contMDiff.of_le hr)).differentiableAt one_ne_zero,
        localCoordVecField_eq_zero_of_eq_zero (mem_extChartAt_source x) hx0, fun μ hμ ↦ h hx0 μ
          ((Dynamics.mem_complexifiedSpectrum_iff_aeval_charpoly _ μ).mp hμ)⟩⟩
  rw [heq]
  exact isOpen_setOf_forall_fderiv_prop_on_isCompact hr isCompact_univ
    isOpen_setOf_isSpectrallyHyperbolic_clm isSpectrallyHyperbolic_conj_equiv

end WhitneyOpenness

section BumpAndDensity

variable {r : ℕ∞} [IsManifold I r M]
  [ContMDiffVectorBundle r E (fun x : M ↦ TangentSpace I x) I]

private def chartBumpSection (c : M) (w : E → E) {K : Set E} (hK_comp : IsCompact K)
    (hK_sub : K ⊆ (extChartAt I c).target) (hw : ContDiff ℝ ∞ w) (hwK : ∀ z ∉ K, w z = 0) :
    Cₛ^r⟮I; E, fun x : M ↦ TangentSpace I x⟯ := by
  classical
  let T := trivializationAt E (fun x : M ↦ TangentSpace I x) c; let φ := extChartAt I c
  let s (x : M) : TangentSpace I x := if x ∈ φ.source then (T.symmL ℝ x) (w (φ x)) else 0
  refine ⟨s, ?_⟩; set K_M : Set M := φ.symm '' K
  have hK_M_comp := hK_comp.image_of_continuousOn ((continuousOn_extChartAt_symm c).mono hK_sub)
  have hbase_eq : T.baseSet = φ.source := by
    rw [TangentBundle.trivializationAt_baseSet, extChartAt_source]
  have hon_src : ContMDiffOn I I.tangent r (fun x ↦ TotalSpace.mk' E x (s x)) T.baseSet := by
    rw [T.contMDiffOn_section_baseSet_iff]
    have hw_comp : ContMDiffOn I 𝓘(ℝ, E) r (w ∘ φ) T.baseSet := by
      rw [TangentBundle.trivializationAt_baseSet]
      exact (hw.of_le (by exact_mod_cast le_top)).contMDiff.comp_contMDiffOn
        (contMDiffOn_extChartAt (x := c))
    refine hw_comp.congr fun x hx ↦ ?_; have hxs : x ∈ φ.source := hbase_eq ▸ hx
    dsimp only [s, Function.comp_apply]; simp [hxs, hx, T.symmL_apply hx]
  have hon_compl : ContMDiffOn I I.tangent r (fun x ↦ TotalSpace.mk' E x (s x)) K_Mᶜ := by
    refine ((contMDiff_zeroSection ℝ (TangentSpace I : M → Type _)).contMDiffOn
      (s := K_Mᶜ)).congr fun x hx ↦ ?_
    have hs0 : s x = 0 := by
      dsimp only [s]; split_ifs with hxs
      · rw [hwK (φ x) (fun hzK ↦ hx ⟨φ x, hzK, φ.left_inv hxs⟩), map_zero]
      · rfl
    simp [hs0, zeroSection]
  have hcov : T.baseSet ∪ K_Mᶜ = univ := by
    rw [hbase_eq]; exact compl_subset_iff_union.mp (compl_subset_compl.mpr <| by
      rintro _ ⟨z, hz, rfl⟩; exact φ.map_target (hK_sub hz))
  exact contMDiff_of_contMDiffOn_union_of_isOpen hon_src hon_compl hcov T.open_baseSet
    hK_M_comp.isClosed.isOpen_compl

private lemma localCoordVecField_chartBumpSection (c : M) (w : E → E) {K : Set E}
    (hK_comp : IsCompact K) (hK_sub : K ⊆ (extChartAt I c).target) (hw : ContDiff ℝ ∞ w)
    (hwK : ∀ z ∉ K, w z = 0) {z : E} (hz : z ∈ (extChartAt I c).target) :
    localCoordVecField c (chartBumpSection (r := r) c w hK_comp hK_sub hw hwK) z = w z := by
  classical
  set φ := extChartAt I c; set T := trivializationAt E (fun x : M ↦ TangentSpace I x) c
  set y := φ.symm z; have hy_src : y ∈ φ.source := φ.map_target hz
  have hy_base : y ∈ T.baseSet := by
    rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I := I)]; exact hy_src
  rw [← φ.right_inv hz,
    ← trivializationAt_continuousLinearMapAt_eq_localCoordVecField_apply c _ hy_src]
  change T.continuousLinearMapAt ℝ y (if y ∈ φ.source then (T.symmL ℝ y) (w (φ y)) else 0) = w (φ y)
  simp [hy_src, Trivialization.continuousLinearMapAt_apply, Trivialization.linearMapAt_apply,
    hy_base, T.symmL_apply hy_base]

private lemma chartBumpSection_eq_zero_of_notMem (c : M) (w : E → E) {K : Set E}
    (hK_comp : IsCompact K) (hK_sub : K ⊆ (extChartAt I c).target) (hw : ContDiff ℝ ∞ w)
    (hwK : ∀ z ∉ K, w z = 0) {x : M} (hx : x ∉ (extChartAt I c).symm '' K) :
    chartBumpSection (r := r) c w hK_comp hK_sub hw hwK x = 0 := by
  classical
  change (if x ∈ (extChartAt I c).source then _ else 0) = 0; split_ifs with hxs
  · rw [hwK _ (fun hzK ↦ hx ⟨extChartAt I c x, hzK, (extChartAt I c).left_inv hxs⟩), map_zero]
  · rfl

variable [BoundarylessManifold I M] [CompactSpace M]

private lemma exists_mem_open_forall_isUnit_fderiv (hr : 1 ≤ r)
    (X₀ : Cₛ^r⟮I; E, fun x : M ↦ TangentSpace I x⟯)
    {W : Set Cₛ^r⟮I; E, fun x : M ↦ TangentSpace I x⟯} (hW_open : IsOpen W) (hX₀W : X₀ ∈ W) :
    ∃ X₁ ∈ W, ∀ x ∈ singSet X₁,
      IsUnit (fderiv ℝ (localCoordVecField x X₁) (extChartAt I x x)) := by
  classical
  rcases isEmpty_or_nonempty M with hE | ⟨⟨p_ne⟩⟩
  · exact ⟨X₀, hX₀W, fun x ↦ hE.elim x⟩
  have : FiniteDimensional ℝ E := finiteDimensional_model_of_point (I := I) p_ne
  have hr_wt : (1 : WithTop ℕ∞) ≤ (r : WithTop ℕ∞) := by exact_mod_cast hr
  have hchart_balls (p : M) :
      ∃ ρ > 0, Metric.closedBall (extChartAt I p p) (3 * ρ) ⊆ (extChartAt I p).target := by
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
      ((isOpen_extChartAt_target_of_boundaryless (I := I) p).mem_nhds
        (mem_extChartAt_target (I := I) p))
    exact ⟨ε / 4, by positivity, (Metric.closedBall_subset_ball (by linarith)).trans hball⟩
  choose ρ hρ_pos hρ_sub using hchart_balls
  obtain ⟨F_pts, _, hF_cov⟩ := isCompact_univ.elim_nhds_subcover
    (fun p ↦ extChartAtOpenBall I p (ρ p)) fun p _ ↦
      (isOpen_extChartAtOpenBall I p _).mem_nhds (self_mem_extChartAtOpenBall I p (hρ_pos p))
  set k : ℕ := F_pts.card; let e_fin : Fin k ≃ F_pts := F_pts.equivFin.symm
  let c (i : Fin k) : M := (e_fin i).1
  let K_i (i : Fin k) : Set M :=
    (extChartAt I (c i)).symm '' Metric.closedBall (extChartAt I (c i) (c i)) (ρ (c i))
  have hK_i_comp (i : Fin k) : IsCompact (K_i i) :=
    (isCompact_closedBall _ _).image_of_continuousOn ((continuousOn_extChartAt_symm (c i)).mono
      ((Metric.closedBall_subset_closedBall (by linarith [hρ_pos (c i)])).trans (hρ_sub (c i))))
  have huniv_cov : (⋃ i : Fin k, K_i i) = univ := eq_univ_iff_forall.mpr fun x ↦ by
    obtain ⟨p, hpF, hxU⟩ := mem_iUnion₂.mp (hF_cov (mem_univ x))
    let i : Fin k := e_fin.symm ⟨p, hpF⟩; have hci : c i = p := by simp [c, i]
    refine mem_iUnion.mpr ⟨i, ?_⟩; dsimp only [K_i]; rw [hci]
    exact ⟨extChartAt I p x, Metric.ball_subset_closedBall hxU.2, (extChartAt I p).left_inv hxU.1⟩
  let C_m (m : ℕ) : Set M := ⋃ (i : Fin k) (_ : i.1 < m), K_i i
  have hC_comp (m : ℕ) : IsCompact (C_m m) :=
    isCompact_iUnion fun i ↦ isCompact_iUnion fun _ ↦ hK_i_comp i
  have hind (m : ℕ) : m ≤ k → ∃ X_m ∈ W, ∀ x ∈ C_m m, X_m x = 0 →
      IsUnit (fderiv ℝ (localCoordVecField x X_m) (extChartAt I x x)) := by
    induction m with
    | zero => exact fun _ ↦ ⟨X₀, hX₀W, fun _ hx ↦ False.elim (by simp [C_m] at hx)⟩
    | succ m ih =>
        intro hm_succ; obtain ⟨X_m, hXm_W, hXm_nd⟩ := ih (Nat.le_of_succ_le hm_succ)
        let i₀ : Fin k := ⟨m, hm_succ⟩
        set c₀ := c i₀; set φ₀ := extChartAt I c₀; set z₀ := φ₀ c₀; set ρ₀ := ρ c₀
        have hρ₀ : 0 < ρ₀ := hρ_pos c₀; have hsub3 := hρ_sub c₀
        set W' := W ∩ {X | ∀ x ∈ C_m m, X x = 0 →
          IsUnit (fderiv ℝ (localCoordVecField x X) (extChartAt I x x))}
        have hW'_open := hW_open.inter (isOpen_setOf_forall_fderiv_prop_on_isCompact hr_wt
          (hC_comp m) isOpen_setOf_isUnit_clm isUnit_conj_equiv)
        let χ₁ : ContDiffBump z₀ := ⟨3 * ρ₀ / 2, 2 * ρ₀, by linarith, by linarith⟩
        let χ₂ : ContDiffBump z₀ := ⟨2 * ρ₀, 5 * ρ₀ / 2, by linarith, by linarith⟩
        have hcb2_sub : Metric.closedBall z₀ (2 * ρ₀) ⊆ φ₀.target :=
          (Metric.closedBall_subset_closedBall (by linarith)).trans hsub3
        have hcb52_sub : Metric.closedBall z₀ (5 * ρ₀ / 2) ⊆ φ₀.target :=
          (Metric.closedBall_subset_closedBall (by linarith)).trans hsub3
        let F_ext (z : E) : E := if z ∈ φ₀.target then χ₂ z • localCoordVecField c₀ X_m z else 0
        have hF_diff : Differentiable ℝ F_ext := fun z ↦ by
          by_cases hz_t : z ∈ φ₀.target
          · have hopen_t : IsOpen φ₀.target := isOpen_extChartAt_target_of_boundaryless c₀
            have hcd : ContDiffAt ℝ 1 (fun w ↦ χ₂ w • localCoordVecField c₀ X_m w) z :=
              (χ₂.contDiff (n := 1)).contDiffAt.smul
                (((contDiffOn_localCoordVecField_of_section c₀ X_m).of_le hr_wt z hz_t).contDiffAt
                  (hopen_t.mem_nhds hz_t))
            refine (hcd.differentiableAt one_ne_zero).congr_of_eventuallyEq
              (Filter.mem_of_superset (hopen_t.mem_nhds hz_t) fun w hw ↦ ite_eq_left hw)
          · have hz_out : z ∈ (Metric.closedBall z₀ (5 * ρ₀ / 2))ᶜ := fun h ↦ hz_t (hcb52_sub h)
            refine (differentiableAt_const (0 : E)).congr_of_eventuallyEq
              (Filter.mem_of_superset (isClosed_closedBall.isOpen_compl.mem_nhds hz_out) fun w hw ↦
                ?_)
            have hχ0 := contDiffBump_eq_zero_of_notMem_closedBall χ₂ hw
            change F_ext w = 0; dsimp only [F_ext]; split_ifs <;> simp [hχ0]
        set d := Module.finrank ℝ E; let b := Module.finBasis ℝ E
        let S (l : Fin d) : Cₛ^r⟮I; E, fun x : M ↦ TangentSpace I x⟯ :=
          chartBumpSection (r := r) c₀ (fun z ↦ χ₁ z • b l) (isCompact_closedBall _ _) hcb2_sub
            (χ₁.contDiff.smul contDiff_const) (fun z hz ↦ by
              rw [contDiffBump_eq_zero_of_notMem_closedBall χ₁ hz, zero_smul])
        let Ψ (v : E) : Cₛ^r⟮I; E, fun x : M ↦ TangentSpace I x⟯ :=
          X_m + ∑ l : Fin d, (b.equivFun v l) • S l
        have hΨ_tendsto : Tendsto Ψ (𝓝 0) (𝓝 X_m) :=
          tendsto_add_sum_smul_crSectionTopology X_m S fun l ↦ by
            have hc : Continuous fun v : E ↦ b.equivFun v l :=
              (continuous_apply l).comp b.equivFun.toLinearMap.continuous_of_finiteDimensional
            simpa only [map_zero, Pi.zero_apply] using hc.tendsto 0
        obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
          Metric.eventually_nhds_iff.mp (hΨ_tendsto (hW'_open.mem_nhds ⟨hXm_W, hXm_nd⟩))
        obtain ⟨v, hv_ball, hv_reg⟩ :=
          exists_mem_ball_forall_isUnit_fderiv_of_add_eq_zero hF_diff hδ_pos
        set X_next := Ψ v; have hX_next_W' : X_next ∈ W' := hδ_ball (mem_ball.mp hv_ball)
        refine ⟨X_next, hX_next_W'.1, fun x hxC hx0 ↦ ?_⟩
        obtain ⟨i, hi_lt, hxi⟩ := mem_iUnion₂.mp hxC
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi_lt with hlt | heq
        · exact hX_next_W'.2 x (mem_iUnion₂.mpr ⟨i, hlt, hxi⟩) hx0
        · obtain ⟨z, hz_cb, rfl⟩ : x ∈ K_i i₀ := (Fin.ext heq : i = i₀) ▸ hxi
          have hz_t : z ∈ φ₀.target :=
            (Metric.closedBall_subset_closedBall (by linarith)).trans hsub3 hz_cb
          have hsrc_x : φ₀.symm z ∈ φ₀.source := φ₀.map_target hz_t
          have hev_coord : localCoordVecField c₀ X_next =ᶠ[𝓝 z] fun w ↦ F_ext w + v := by
            filter_upwards [Metric.isOpen_ball.mem_nhds
              (Metric.closedBall_subset_ball (by linarith : ρ₀ < 3 * ρ₀ / 2) hz_cb)] with w hw
            have hw_cb2 : w ∈ Metric.closedBall z₀ (2 * ρ₀) :=
              Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hw)
            have hw_t : w ∈ φ₀.target := hcb2_sub hw_cb2
            have hχ₁_w : χ₁ w = 1 := χ₁.one_of_mem_closedBall (Metric.ball_subset_closedBall hw)
            have hχ₂_w : χ₂ w = 1 := χ₂.one_of_mem_closedBall hw_cb2
            dsimp only [X_next, Ψ]
            rw [localCoordVecField_add c₀ _ _ hw_t, localCoordVecField_sum c₀ _ _ hw_t,
              Finset.sum_congr rfl fun l _ ↦ by
                rw [localCoordVecField_smul c₀ _ _ hw_t,
                  localCoordVecField_chartBumpSection c₀ _ _ _ _ _ hw_t, hχ₁_w, one_smul],
              b.sum_equivFun v]
            dsimp only [F_ext]; rw [ite_eq_left hw_t, hχ₂_w, one_smul]
          have hFz_zero : F_ext z + v = 0 := by
            have h0 : localCoordVecField c₀ X_next z = 0 := by
              rw [← φ₀.right_inv hz_t]; exact localCoordVecField_eq_zero_of_eq_zero hsrc_x hx0
            rwa [hev_coord.eq_of_nhds] at h0
          have hunit_c0 : IsUnit (fderiv ℝ (localCoordVecField c₀ X_next) (φ₀ (φ₀.symm z))) := by
            rw [φ₀.right_inv hz_t, hev_coord.fderiv_eq,
              ((hF_diff z).hasFDerivAt.add_const v).fderiv]
            exact hv_reg z hFz_zero
          obtain ⟨e, he_eq⟩ := exists_conj_fderiv_localCoordVecField_at_zero
            (X_next.contMDiff.of_le hr_wt) hsrc_x hx0
          rw [he_eq] at hunit_c0; exact (isUnit_conj_equiv e _).mp hunit_c0
  obtain ⟨X_k, hXk_W, hXk_nd⟩ := hind k le_rfl
  have hcov_k : C_m k = univ := by rw [← huniv_cov]; ext y; simp [C_m]
  exact ⟨X_k, hXk_W, fun x hx ↦ hXk_nd x (hcov_k ▸ mem_univ x) (mem_singSet_iff.mp hx)⟩

/-- **Density of hyperbolic singularities in `crSectionTopology r`** (`1 ≤ r`, `r : ℕ∞`). -/
theorem dense_setOf_forall_isHyperbolicSingularityAt (hr : 1 ≤ r) :
    Dense {X : Cₛ^r⟮I; E, fun x : M ↦ TangentSpace I x⟯ |
      ∀ x ∈ singSet X, IsHyperbolicSingularityAt X x} := by
  rw [dense_iff_inter_open]; intro W hW_open ⟨X₀, hX₀W⟩
  rcases isEmpty_or_nonempty M with hE | ⟨⟨p_ne⟩⟩
  · exact ⟨X₀, hX₀W, fun x ↦ hE.elim x⟩
  have : FiniteDimensional ℝ E := finiteDimensional_model_of_point (I := I) p_ne
  have hr_wt : (1 : WithTop ℕ∞) ≤ (r : WithTop ℕ∞) := by exact_mod_cast hr
  obtain ⟨X₁, hX₁W, hX₁_unit⟩ := exists_mem_open_forall_isUnit_fderiv hr X₀ hW_open hX₀W
  have hX₁_c1 : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X₁ y⟩ : TangentBundle I M)) :=
    X₁.contMDiff.of_le hr_wt
  have hfin := finite_singSet_of_forall_isUnit_fderiv_localCoordVecField X₁ hX₁_c1 hX₁_unit
  classical
  set F : Finset M := hfin.toFinset; set m : ℕ := F.card
  let eF : Fin m ≃ F := F.equivFin.symm; let p (j : Fin m) : M := (eF j).1
  have hp_sing (j : Fin m) : p j ∈ singSet X₁ := hfin.mem_toFinset.mp (eF j).2
  have hp_inj : Function.Injective p := fun i j hij ↦ eF.injective (Subtype.ext hij)
  have hsep : ∃ d_sep > 0, ∀ i j : Fin m, i ≠ j → 2 * d_sep ≤ dist (p i) (p j) := by
    let pairs := (Finset.univ : Finset (Fin m × Fin m)).filter fun q ↦ q.1 ≠ q.2
    by_cases hne : pairs.Nonempty
    · obtain ⟨q₀, hq₀, hmin⟩ := pairs.exists_min_image (fun q ↦ dist (p q.1) (p q.2)) hne
      exact ⟨dist (p q₀.1) (p q₀.2) / 2,
        half_pos (dist_pos.mpr (hp_inj.ne (Finset.mem_filter.mp hq₀).2)), fun i j hij ↦ by
          linarith [hmin (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)]⟩
    · exact ⟨1, zero_lt_one, fun i j hij ↦
        False.elim (hne ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩)⟩
  obtain ⟨d_sep, hd_sep_pos, hd_sep⟩ := hsep
  have hrad_each (j : Fin m) : ∃ r_j > 0, ∃ δ_j > 0,
      Metric.closedBall (extChartAt I (p j) (p j)) r_j ⊆ (extChartAt I (p j)).target ∧
      (extChartAt I (p j)).symm '' Metric.closedBall (extChartAt I (p j) (p j)) r_j ⊆
        Metric.ball (p j) d_sep ∧
      ∀ δ : ℝ, |δ| < δ_j → ∀ z ∈ Metric.ball (extChartAt I (p j) (p j)) r_j,
        localCoordVecField (p j) X₁ z + δ • (z - extChartAt I (p j) (p j)) = 0 →
          z = extChartAt I (p j) (p j) := by
    set pj := p j; set φj := extChartAt I pj; set zj := φj pj
    have hVj0 := localCoordVecField_eq_zero_of_eq_zero (mem_extChartAt_source pj)
      (mem_singSet_iff.mp (hp_sing j))
    obtain ⟨r₁, hr₁_pos, δ_j, hδ_j_pos, hshift⟩ := exists_ball_unique_zero_linearShift hVj0
      ((contDiffAt_localCoordVecField_self pj hX₁_c1).differentiableAt one_ne_zero).hasFDerivAt
      (hX₁_unit pj (hp_sing j))
    have hnhds_t : φj.target ∈ 𝓝 zj :=
      (isOpen_extChartAt_target_of_boundaryless pj).mem_nhds (mem_extChartAt_target pj)
    obtain ⟨r₂, hr₂_pos, hr₂_ball⟩ := Metric.mem_nhds_iff.mp <| Filter.inter_mem hnhds_t
      (((continuousOn_extChartAt_symm pj).continuousAt hnhds_t).preimage_mem_nhds (by
        rw [φj.left_inv (mem_extChartAt_source pj)]; exact Metric.ball_mem_nhds pj hd_sep_pos))
    set r_j := min (r₁ / 2) (r₂ / 2)
    have hcb_r2 := Metric.closedBall_subset_ball (x := zj)
      ((min_le_right (r₁ / 2) (r₂ / 2)).trans_lt (half_lt_self hr₂_pos))
    have hb_r1 := Metric.ball_subset_ball (x := zj)
      ((min_le_left (r₁ / 2) (r₂ / 2)).trans (half_lt_self hr₁_pos).le)
    refine ⟨r_j, lt_min (half_pos hr₁_pos) (half_pos hr₂_pos), δ_j, hδ_j_pos,
      fun z hz ↦ (hr₂_ball (hcb_r2 hz)).1, ?_, fun δ hδ z hz ↦ hshift δ hδ z (hb_r1 hz)⟩
    rintro _ ⟨z, hz, rfl⟩; exact (hr₂_ball (hcb_r2 hz)).2
  choose r_j hr_j_pos δ_j hδ_j_pos hcb_tgt hcb_dsep hshift_uniq using hrad_each
  let χ (j : Fin m) : ContDiffBump (extChartAt I (p j) (p j)) :=
    ⟨r_j j / 2, r_j j, half_pos (hr_j_pos j), half_lt_self (hr_j_pos j)⟩
  let Z_j (j : Fin m) : Cₛ^r⟮I; E, fun x : M ↦ TangentSpace I x⟯ :=
    chartBumpSection (r := r) (p j) (fun z ↦ χ j z • (z - extChartAt I (p j) (p j)))
      (isCompact_closedBall _ _) (hcb_tgt j)
      ((χ j).contDiff.smul (contDiff_id.sub contDiff_const)) (fun z hz ↦ by
        rw [contDiffBump_eq_zero_of_notMem_closedBall (χ j) hz, zero_smul])
  set Z : Cₛ^r⟮I; E, fun x : M ↦ TangentSpace I x⟯ := ∑ j : Fin m, Z_j j
  let U_half (j : Fin m) : Set M := extChartAtOpenBall I (p j) (r_j j / 2)
  set K_out : Set M := (⋃ j : Fin m, U_half j)ᶜ
  have hK_out_open : IsOpen {X : Cₛ^r⟮I; E, fun x : M ↦ TangentSpace I x⟯ |
      ∀ y ∈ K_out, X y ≠ 0} :=
    isOpen_setOf_forall_fderiv_prop_on_isCompact (I := I) hr_wt (K := K_out)
      (isOpen_iUnion fun j ↦
        isOpen_extChartAtOpenBall I (p j) (r_j j / 2)).isClosed_compl.isCompact
      (P := fun _ ↦ False) isOpen_empty (fun _ _ ↦ Iff.rfl)
  set W_good := W ∩ {X : Cₛ^r⟮I; E, fun x : M ↦ TangentSpace I x⟯ | ∀ y ∈ K_out, X y ≠ 0}
  have hX₁_good : X₁ ∈ W_good := ⟨hX₁W, fun y hy hy0 ↦ hy <| by
    have hyF : y ∈ F := hfin.mem_toFinset.mpr (mem_singSet_iff.mpr hy0)
    let j : Fin m := eF.symm ⟨y, hyF⟩; have hpjy : p j = y := by simp [p, j]
    exact mem_iUnion.mpr ⟨j, by
      dsimp only [U_half]; rw [hpjy]
      exact self_mem_extChartAtOpenBall I y (half_pos (hr_j_pos j))⟩⟩
  have htend_Z : Tendsto (fun δ : ℝ ↦ X₁ + δ • Z) (𝓝 0) (𝓝 X₁) := by
    simpa using tendsto_add_sum_smul_crSectionTopology (d := 1) X₁ (fun _ ↦ Z)
      (φ := fun _ δ ↦ δ) (fun _ ↦ tendsto_id)
  obtain ⟨δ_W, hδ_W_pos, hδ_W_ball⟩ :=
    Metric.eventually_nhds_iff.mp (htend_Z ((hW_open.inter hK_out_open).mem_nhds hX₁_good))
  have hδ₀_ex : ∃ δ₀ > 0, δ₀ ≤ δ_W ∧ ∀ j : Fin m, δ₀ ≤ δ_j j := by
    by_cases hm : (Finset.univ : Finset (Fin m)).Nonempty
    · obtain ⟨j₀, _, hmin⟩ := Finset.univ.exists_min_image δ_j hm
      exact ⟨min δ_W (δ_j j₀), lt_min hδ_W_pos (hδ_j_pos j₀), min_le_left _ _,
        fun j ↦ (min_le_right _ _).trans (hmin j (Finset.mem_univ j))⟩
    · exact ⟨δ_W, hδ_W_pos, le_rfl, fun j ↦ False.elim (hm ⟨j, Finset.mem_univ j⟩)⟩
  obtain ⟨δ₀, hδ₀_pos, hδ₀_W, hδ₀_j⟩ := hδ₀_ex
  let A_op (j : Fin m) := fderiv ℝ (localCoordVecField (p j) X₁) (extChartAt I (p j) (p j))
  obtain ⟨δ, hδ_lt, hδ_hyp⟩ := exists_small_shift_isSpectrallyHyperbolic A_op hδ₀_pos
  set X' := X₁ + δ • Z
  have hX'_good : X' ∈ W_good :=
    hδ_W_ball (by rw [Real.dist_eq, sub_zero]; exact hδ_lt.trans_le hδ₀_W)
  refine ⟨X', hX'_good.1, fun x hx_sing ↦ ?_⟩
  have hx0 : X' x = 0 := mem_singSet_iff.mp hx_sing
  obtain ⟨j, hx_Uj⟩ := mem_iUnion.mp (show x ∈ ⋃ j : Fin m, U_half j by
    by_contra hnot; exact hX'_good.2 x hnot hx0)
  set pj := p j; set φj := extChartAt I pj; set zj := φj pj
  have hev_coord (w : E) (hw : w ∈ Metric.ball zj (r_j j / 2)) :
      localCoordVecField pj X' w = localCoordVecField pj X₁ w + δ • (w - zj) := by
    have hw_cb := Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (half_lt_self (hr_j_pos j)).le hw)
    have hw_t : w ∈ φj.target := hcb_tgt j hw_cb
    set y := φj.symm w; have hy_ball_d : y ∈ Metric.ball pj d_sep := hcb_dsep j ⟨w, hw_cb, rfl⟩
    have hZ_other (i : Fin m) (hij : i ≠ j) : localCoordVecField pj (Z_j i) w = 0 := by
      have h0 : Z_j i y = 0 := chartBumpSection_eq_zero_of_notMem (p i) _ _ _ _ _ fun hmem ↦ by
        have htri : dist (p i) pj ≤ dist y (p i) + dist y pj := by
          simpa only [dist_comm] using dist_triangle (p i) y pj
        linarith [Metric.mem_ball.mp hy_ball_d, Metric.mem_ball.mp (hcb_dsep i hmem),
          hd_sep i j hij]
      rw [← φj.right_inv hw_t]; exact localCoordVecField_eq_zero_of_eq_zero (φj.map_target hw_t) h0
    dsimp only [X', Z]
    rw [localCoordVecField_add pj _ _ hw_t, localCoordVecField_smul pj _ _ hw_t,
      localCoordVecField_sum pj _ _ hw_t, Finset.sum_eq_single j (fun i _ hij ↦ hZ_other i hij)
        (fun hj ↦ False.elim (hj (Finset.mem_univ j))),
      localCoordVecField_chartBumpSection pj _ _ _ _ _ hw_t,
      (χ j).one_of_mem_closedBall (Metric.ball_subset_closedBall hw), one_smul]
  have hx_eq_pj : x = pj := by
    have h0 := localCoordVecField_eq_zero_of_eq_zero hx_Uj.1 hx0
    rw [hev_coord (φj x) hx_Uj.2] at h0
    exact φj.injOn hx_Uj.1 (mem_extChartAt_source pj) (hshift_uniq j δ (hδ_lt.trans_le (hδ₀_j j))
      (φj x) (Metric.ball_subset_ball (half_lt_self (hr_j_pos j)).le hx_Uj.2) h0)
  subst hx_eq_pj
  rw [isHyperbolicSingularityAt_iff_localCoordVecField, Dynamics.isHyperbolicSingularity_iff]
  have hev_nhds : localCoordVecField pj X' =ᶠ[𝓝 zj]
      fun w ↦ localCoordVecField pj X₁ w + δ • (w - zj) :=
    Filter.mem_of_superset (Metric.ball_mem_nhds zj (half_pos (hr_j_pos j))) hev_coord
  have hsum_deriv : HasFDerivAt (localCoordVecField pj X')
      (A_op j + δ • ContinuousLinearMap.id ℝ E) zj :=
    (((contDiffAt_localCoordVecField_self pj hX₁_c1).differentiableAt one_ne_zero).hasFDerivAt.add
      (((hasFDerivAt_id zj).sub_const zj).const_smul δ)).congr_of_eventuallyEq hev_nhds
  refine ⟨hsum_deriv.differentiableAt,
    localCoordVecField_eq_zero_of_eq_zero (mem_extChartAt_source pj) hx0, fun μ hμ ↦ ?_⟩
  rw [hsum_deriv.fderiv] at hμ
  exact hδ_hyp j μ ((Dynamics.mem_complexifiedSpectrum_iff_aeval_charpoly _ μ).mp hμ)

/-- **Residuality of hyperbolic singularities in `crSectionTopology r`** (`1 ≤ r`, `r : ℕ∞`). -/
theorem residual_setOf_forall_isHyperbolicSingularityAt (hr : 1 ≤ r) :
    {X : Cₛ^r⟮I; E, fun x : M ↦ TangentSpace I x⟯ |
      ∀ x ∈ singSet X, IsHyperbolicSingularityAt X x} ∈
      residual Cₛ^r⟮I; E, fun x : M ↦ TangentSpace I x⟯ :=
  residual_of_dense_open (isOpen_setOf_forall_isHyperbolicSingularityAt (by exact_mod_cast hr))
    (dense_setOf_forall_isHyperbolicSingularityAt hr)

end BumpAndDensity

section Corollary2

variable [BoundarylessManifold I M] [CompactSpace M] [CompleteSpace E] {r : ℕ∞}
  [IsManifold I r M] [ContMDiffVectorBundle r E (fun x : M ↦ TangentSpace I x) I]

/-- A $C^r$-generic vector field (`1 ≤ r`) on a compact boundaryless manifold has dynamically
isolated singular set (`Sing(X)`). -/
theorem eventually_residual_isDynamicallyIsolatedSing (hr : 1 ≤ r) :
    ∀ᶠ X : Cₛ^r⟮I; E, fun x : M ↦ TangentSpace I x⟯ in
      residual Cₛ^r⟮I; E, fun x : M ↦ TangentSpace I x⟯,
      IsDynamicallyIsolatedSing X (X.contMDiff.of_le (by exact_mod_cast hr)) :=
  Filter.Eventually.mono (residual_setOf_forall_isHyperbolicSingularityAt hr) fun X hX ↦
    isDynamicallyIsolatedSing_of_forall_isHyperbolicSingularityAt X
      (X.contMDiff.of_le (by exact_mod_cast hr)) hX

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]

/-- **Corollary 2 (`\eqref{precatorinho}`, rescaling expansive, `EReal` form)**. -/
theorem eventually_residual_periodicOrbitCount_limsup_le (hr : 1 ≤ r) :
    ∀ᶠ X : Cₛ^r⟮I; E, fun x : M ↦ TangentSpace I x⟯ in
      residual Cₛ^r⟮I; E, fun x : M ↦ TangentSpace I x⟯,
      let hv := X.contMDiff.of_le (by exact_mod_cast hr)
      IsRescalingExpansive X hv →
        Filter.limsup (fun t : ℝ ↦ enatLogRate (periodicOrbitCount (flowOfVecField X hv) t) t)
          atTop ≤ (rescaledTopEntropy X hv : EReal) :=
  (eventually_residual_isDynamicallyIsolatedSing hr).mono fun X hiso hexp ↦
    periodicOrbitCount_limsup_le_rescaledTopEntropy X _ hexp hiso

/-- **Corollary 2 (`\eqref{precatorinho}`, rescaling expansive, `ℝ`-valued form)**. -/
theorem eventually_residual_periodicOrbitCount_toReal_limsup_le (hr : 1 ≤ r) :
    ∀ᶠ X : Cₛ^r⟮I; E, fun x : M ↦ TangentSpace I x⟯ in
      residual Cₛ^r⟮I; E, fun x : M ↦ TangentSpace I x⟯,
      let hv := X.contMDiff.of_le (by exact_mod_cast hr)
      IsRescalingExpansive X hv →
        Filter.limsup (fun t : ℝ ↦ enatLogRate (periodicOrbitCount (flowOfVecField X hv) t) t)
            atTop < ⊤ ∧
          (Filter.limsup (fun t : ℝ ↦ enatLogRate (periodicOrbitCount (flowOfVecField X hv) t) t)
            atTop).toReal ≤ rescaledTopEntropy X hv :=
  (eventually_residual_isDynamicallyIsolatedSing hr).mono fun X hiso hexp ↦
    periodicOrbitCount_toReal_limsup_le_rescaledTopEntropy X _ hexp hiso

/-- **Corollary 2 (`\eqref{precatorinho}`, $k^*$-expansive, `EReal` form)**. -/
theorem eventually_residual_periodicOrbitCount_limsup_le_of_isKStarExpansive (hr : 1 ≤ r) :
    ∀ᶠ X : Cₛ^r⟮I; E, fun x : M ↦ TangentSpace I x⟯ in
      residual Cₛ^r⟮I; E, fun x : M ↦ TangentSpace I x⟯,
      let hv := X.contMDiff.of_le (by exact_mod_cast hr)
      IsKStarExpansive X hv →
        Filter.limsup (fun t : ℝ ↦ enatLogRate (periodicOrbitCount (flowOfVecField X hv) t) t)
          atTop ≤ (rescaledTopEntropy X hv : EReal) :=
  (eventually_residual_isDynamicallyIsolatedSing hr).mono fun X hiso hexp ↦
    periodicOrbitCount_limsup_le_rescaledTopEntropy_of_isKStarExpansive X _ hexp hiso

/-- **Corollary 2 (`\eqref{precatorinho}`, $k^*$-expansive, `ℝ`-valued form)**. -/
theorem eventually_residual_periodicOrbitCount_toReal_limsup_le_of_isKStarExpansive (hr : 1 ≤ r) :
    ∀ᶠ X : Cₛ^r⟮I; E, fun x : M ↦ TangentSpace I x⟯ in
      residual Cₛ^r⟮I; E, fun x : M ↦ TangentSpace I x⟯,
      let hv := X.contMDiff.of_le (by exact_mod_cast hr)
      IsKStarExpansive X hv →
        Filter.limsup (fun t : ℝ ↦ enatLogRate (periodicOrbitCount (flowOfVecField X hv) t) t)
            atTop < ⊤ ∧
          (Filter.limsup (fun t : ℝ ↦ enatLogRate (periodicOrbitCount (flowOfVecField X hv) t) t)
            atTop).toReal ≤ rescaledTopEntropy X hv :=
  (eventually_residual_isDynamicallyIsolatedSing hr).mono fun X hiso hexp ↦
    periodicOrbitCount_toReal_limsup_le_of_isKStarExpansive X _ hexp hiso

end Corollary2

end ManifoldGenericity

end

end Papers.arxiv_2506_02383
