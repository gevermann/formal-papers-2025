module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Kharitenko, Zebang Shen, Riccardo de
   Santi, Niao He, Florian Doerfler, "Landing with the Score: Riemannian Optimization through
   Denoising", arXiv:2509.23357 (v2), https://arxiv.org/abs/2509.23357. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_23357.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import TauCeti.Analysis.Calculus.InverseFunctionTheorem

/-!
# Embedded Submanifold Reach, Tubular Neighborhoods, Local Monge Graphs, and Tubular Separation

This module establishes the reach, tubular-neighborhood, local graph-chart, and tubular separation
foundations inside `namespace Papers.«arxiv-2509.23357»`.

## Main declarations

- `isBilateralTangentSubspace_of_isEmbeddedSubmanifold`,
  `federerNormalCone_of_isEmbeddedSubmanifold`: identification of Federer's contingent tangent and
  normal cones with $\mathrm{T}_p\mathcal{M}$ and $\mathrm{N}_p\mathcal{M}$.
- `federerReachEdist_pos_of_isCompact_isEmbeddedSubmanifold`: every compact $C^2$ embedded
  submanifold has strictly positive extended Federer reach $\tau_{\mathcal{M}} > 0$.
- `tubularNhbd_subset_unpSet`, `nearestPointProj_mem_of_mem_tubularNhbd`,
  `dist_nearestPointProj_lt_of_mem_tubularNhbd`, `sub_nearestPointProj_mem_normalSubspace`,
  `hasFDerivAt_sqDist_of_mem_tubularNhbd`, `hasGradientAt_sqDist`, `gradient_sqDist`,
  `nearestPointProj_add_normal_eq`, `tubularNhbd_eq_normalBundle_image`: unique closest-point
  projection $\pi$, normal-bundle parameterization of $\mathcal{T}(\tau)$, and $\nabla\mathrm{d}(x)
  = x - \pi(x)$.
- `exists_local_mongeGraph_at`, `exists_local_mongeGraph`, `norm_normalProj_sub_le`,
  `fderiv_local_mongeGraph_zero`, `norm_secondFDeriv_local_mongeGraph_zero`,
  `continuousOn_tangentProj`, `exists_angle_rate_at`, `eq_of_mongeProj_eq_of_angle`,
  `mongeCurve_lift`, `norm_tangentProj_sub_le`: local $C^r$ Monge graph charts, sharp reach bounds
  on normal components and second derivatives at the origin, tangent-projector Lipschitz estimates,
  fiber uniqueness, and ray continuation.
- `tubeDistance_bound_pos`, `one_sub_mul_invReach_div_eq`, `tubeDistance_pointwise`,
  `tubeDistance_infDist_ge`, `tubeDistance_sInf_ge`: uniform quadratic separation between points in
  $\mathcal{T}(\tau)$ and $\mathcal{M} \setminus B_\eta(\pi(x))$.

## Source correspondence

- Section 2.1 (`sec:manifoldsDistanceFunctions`), Appendix B (`sec:manifoldConcepts`), eq. (20)
  (`eq:derivativesChartProjection`), and Appendix B.1 Lemma 13 (`lem:tubeDistance`, lines
  1114–1141) of `arXiv:2509.23357v2`.
-/

public section

namespace Papers.arxiv_2509_23357

open Filter Function Manifold MeasureTheory Metric ProbabilityTheory Real Set
open scoped ContDiff ENNReal Gradient Manifold Matrix NNReal RealInnerProductSpace Topology

noncomputable section

/-! ### 1. Embedded Submanifolds, Bilateral Tangent Space, Positive Reach, Tubular Neighborhood -/

/-- At every point $p \in \mathcal{M}$ of a $k$-dimensional $C^r$ embedded submanifold ($1 \le r$)
in $\mathbb{R}^d$, the intrinsic tangent subspace $\mathrm{T}_p\mathcal{M}$ is a bilateral tangent
subspace in Federer's sense ($\mathrm{Tan}^+(\mathcal{M}, p) = \mathrm{T}_p\mathcal{M}$). -/
theorem isBilateralTangentSubspace_of_isEmbeddedSubmanifold {d k : ℕ} {r : ℕ∞ω}
    {M : Set (EuclideanSpace ℝ (Fin d))}
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) r k M)
    (hr : 1 ≤ r) {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ M) :
    Metric.IsBilateralTangentSubspace M p (tangentSubspace M p) := by
  have hr0 : r ≠ 0 := ENat.one_le_iff_ne_zero_withTop.mp hr
  obtain ⟨e, hp_src, hslice, he, hesymm⟩ :=
    ((Manifold.isEmbeddedSubmanifold_def _ _ _ _).mp hM).2 p hp
  let F := Fin k → ℝ
  let G := Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - k) → ℝ
  have he_cd : ContDiffAt ℝ r e p :=
    (contMDiffOn_iff_contDiffOn.mp he).contDiffAt (e.open_source.mem_nhds hp_src)
  have hesymm_cd : ContDiffAt ℝ r e.symm (e p) :=
    (contMDiffOn_iff_contDiffOn.mp hesymm).contDiffAt
      (e.open_target.mem_nhds (e.map_source hp_src))
  obtain ⟨A, hA⟩ := e.exists_hasFDerivAt_of_chart hp_src
    (he_cd.differentiableAt hr0) (hesymm_cd.differentiableAt hr0)
  have hAsymm : HasFDerivAt e.symm (A.symm : F × G →L[ℝ] EuclideanSpace ℝ (Fin d)) (e p) :=
    e.hasFDerivAt_symm (e.map_source hp_src) (by simpa [e.left_inv hp_src] using hA)
  have hep2 : (e p).2 = 0 := by
    simpa only [mem_prod, mem_univ, mem_singleton_iff, true_and] using
      (hslice.mem_iff hp_src).mp hp
  let u₀ : F := (e p).1
  have hu₀_eq : (u₀, (0 : G)) = e p := Prod.ext rfl hep2.symm
  let g : F → EuclideanSpace ℝ (Fin d) := fun u ↦ e.symm (u, 0)
  let L : F →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (A.symm : F × G →L[ℝ] EuclideanSpace ℝ (Fin d)).comp (ContinuousLinearMap.inl ℝ F G)
  have hg_fderiv : HasFDerivAt g L u₀ :=
    (hu₀_eq ▸ hAsymm).comp u₀ (ContinuousLinearMap.inl ℝ F G).hasFDerivAt
  have hg_p : g u₀ = p := by simp [g, hu₀_eq, e.left_inv hp_src]
  have hg_mem : ∀ᶠ u in 𝓝 u₀, g u ∈ M := by
    have hcont : Continuous (fun u : F ↦ (u, (0 : G))) := continuous_id.prodMk continuous_const
    have hev : ∀ᶠ u in 𝓝 u₀, (u, (0 : G)) ∈ e.target :=
      (hcont.tendsto u₀).eventually (e.open_target.mem_nhds (hu₀_eq ▸ e.map_source hp_src))
    filter_upwards [hev] with u hu
    exact (hslice.mem_iff (e.map_target hu)).mpr (by simp [e.right_inv hu])
  let ψ : EuclideanSpace ℝ (Fin d) → F := fun y ↦ (e y).1
  let Lψ : EuclideanSpace ℝ (Fin d) →L[ℝ] F :=
    (ContinuousLinearMap.fst ℝ F G).comp (A : EuclideanSpace ℝ (Fin d) →L[ℝ] F × G)
  have hψ_fderiv : HasFDerivAt ψ Lψ p :=
    (ContinuousLinearMap.fst ℝ F G).hasFDerivAt.comp p hA
  have hret : ∀ y ∈ M ∩ e.source, g (ψ y) = y := fun y ⟨hyM, hysrc⟩ ↦ by
    have hy2 : (e y).2 = 0 := by
      simpa only [mem_prod, mem_univ, mem_singleton_iff, true_and] using
        (hslice.mem_iff hysrc).mp hyM
    have hpair : ((e y).1, (0 : G)) = e y := Prod.ext rfl hy2.symm
    simp [g, ψ, hpair, e.left_inv hysrc]
  have hbilat := Metric.isBilateralTangentSubspace_of_hasFDerivAt_retraction
    hg_fderiv hg_p hg_mem hψ_fderiv rfl (e.open_source.mem_nhds hp_src) hret
  suffices hsub : LinearMap.range L.toLinearMap = tangentSubspace M p by rwa [← hsub]
  rw [tangentSubspace_def,
    Manifold.submanifoldTangentSubspace_eq_ker_snd_mfderiv hr hp_src hp hslice he hesymm]
  have hmf : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, F × G) e p =
      (A : EuclideanSpace ℝ (Fin d) →L[ℝ] F × G) := by
    rw [mfderiv_eq_fderiv]; exact hA.fderiv
  rw [hmf]
  ext v
  simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.comp_apply, L, ContinuousLinearMap.inl_apply]
  refine ⟨?_, fun hv ↦ ⟨(A v).1, ?_⟩⟩
  · rintro ⟨u, rfl⟩
    change (A (A.symm (u, 0))).2 = 0
    simp
  · change (A v).2 = 0 at hv
    have hpair : ((A v).1, (0 : G)) = A v := Prod.ext rfl hv.symm
    rw [hpair]; exact A.symm_apply_apply v

/-- At every point $p \in \mathcal{M}$ of a $k$-dimensional $C^r$ embedded submanifold ($1 \le r$),
Federer's contingent normal cone $N(\mathcal{M}, p)$ coincides with the normal subspace
$\mathrm{N}_p\mathcal{M}$. -/
theorem federerNormalCone_of_isEmbeddedSubmanifold {d k : ℕ} {r : ℕ∞ω}
    {M : Set (EuclideanSpace ℝ (Fin d))}
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) r k M)
    (hr : 1 ≤ r) {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ M) :
    Metric.federerNormalCone M p = (normalSubspace M p : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [normalSubspace_def]
  exact (isBilateralTangentSubspace_of_isEmbeddedSubmanifold hM hr hp).federerNormalCone_eq

/-- Orthogonal projection `mongeProj M p q` onto $\mathrm{T}_p\mathcal{M}$ has norm at most
$\|q - p\|$. -/
theorem norm_mongeProj_le {d : ℕ} (M : Set (EuclideanSpace ℝ (Fin d)))
    (p q : EuclideanSpace ℝ (Fin d)) : ‖mongeProj M p q‖ ≤ ‖q - p‖ := by
  change ‖(mongeProj M p q : EuclideanSpace ℝ (Fin d))‖ ≤ ‖q - p‖
  rw [coe_mongeProj_apply, tangentProj_def]
  exact (tangentSubspace M p).norm_starProjection_apply_le (q - p)

/-- Local $C^r$ Monge graph chart over $\mathrm{T}_p\mathcal{M}$ around any point
$q \in \mathcal{M}$ satisfying $\|\mathrm{P}_{\mathrm{T}_p\mathcal{M}} -
\mathrm{P}_{\mathrm{T}_q\mathcal{M}}\| < 1$, obtained by inverting `mongeProj M p` on a slice chart
at $q$ via the inverse function theorem. -/
theorem exists_local_mongeGraph_at {d k : ℕ} {r : ℕ∞ω}
    {M : Set (EuclideanSpace ℝ (Fin d))}
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) r k M)
    (hr : 1 ≤ r) {p q : EuclideanSpace ℝ (Fin d)} (hp : p ∈ M) (hq : q ∈ M)
    (hangle : ‖tangentProj M p - tangentProj M q‖ < 1) :
    ∃ (δ₀ δ₁ : ℝ) (γ : tangentSubspace M p → EuclideanSpace ℝ (Fin d)),
      0 < δ₀ ∧ 0 < δ₁ ∧
      ContDiffOn ℝ r γ (Metric.ball (mongeProj M p q) δ₁) ∧
      γ (mongeProj M p q) = q ∧
      (∀ z ∈ Metric.ball (mongeProj M p q) δ₁,
        γ z ∈ M ∧ mongeProj M p (γ z) = z ∧ γ z ∈ Metric.ball q δ₀) ∧
      (∀ q' ∈ M ∩ Metric.ball q δ₀, γ (mongeProj M p q') = q') := by
  have hr0 : r ≠ 0 := ENat.one_le_iff_ne_zero_withTop.mp hr
  obtain ⟨e, hq_src, hslice, he, hesymm⟩ :=
    ((Manifold.isEmbeddedSubmanifold_def _ _ _ _).mp hM).2 q hq
  let E := EuclideanSpace ℝ (Fin d)
  let F := Fin k → ℝ
  let G := Fin (Module.finrank ℝ E - k) → ℝ
  let T := tangentSubspace M p
  have he_cd_on : ContDiffOn ℝ r e e.source := contMDiffOn_iff_contDiffOn.mp he
  have he_cd : ContDiffAt ℝ r e q := he_cd_on.contDiffAt (e.open_source.mem_nhds hq_src)
  have hesymm_on : ContDiffOn ℝ r e.symm e.target := contMDiffOn_iff_contDiffOn.mp hesymm
  have hesymm_cd : ContDiffAt ℝ r e.symm (e q) :=
    hesymm_on.contDiffAt (e.open_target.mem_nhds (e.map_source hq_src))
  obtain ⟨A, hA⟩ := e.exists_hasFDerivAt_of_chart hq_src
    (he_cd.differentiableAt hr0) (hesymm_cd.differentiableAt hr0)
  have hAsymm : HasFDerivAt e.symm (A.symm : F × G →L[ℝ] E) (e q) :=
    e.hasFDerivAt_symm (e.map_source hq_src) (by simpa [e.left_inv hq_src] using hA)
  have heq2 : (e q).2 = 0 := by
    simpa only [mem_prod, mem_univ, mem_singleton_iff, true_and] using
      (hslice.mem_iff hq_src).mp hq
  let u₀ : F := (e q).1
  have hu₀_eq : (u₀, (0 : G)) = e q := Prod.ext rfl heq2.symm
  let g : F → E := fun u ↦ e.symm (u, 0)
  let Lg : F →L[ℝ] E := (A.symm : F × G →L[ℝ] E).comp (ContinuousLinearMap.inl ℝ F G)
  have hg_fderiv : HasFDerivAt g Lg u₀ :=
    (hu₀_eq ▸ hAsymm).comp u₀ (ContinuousLinearMap.inl ℝ F G).hasFDerivAt
  have hg_q : g u₀ = q := by simp [g, hu₀_eq, e.left_inv hq_src]
  let VF : Set F := {u : F | (u, (0 : G)) ∈ e.target}
  have hVF_open : IsOpen VF :=
    e.open_target.preimage (continuous_id.prodMk continuous_const)
  have hu₀_VF : u₀ ∈ VF := by
    change (u₀, (0 : G)) ∈ e.target; rw [hu₀_eq]; exact e.map_source hq_src
  have hg_cd_on : ContDiffOn ℝ r g VF :=
    hesymm_on.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun u hu ↦ hu
  have hg_mem_VF : ∀ u ∈ VF, g u ∈ M := fun u hu ↦
    (hslice.mem_iff (e.map_target hu)).mpr (by simp [e.right_inv hu])
  have hrange_Lg : (LinearMap.range Lg.toLinearMap : Set E) ⊆ (tangentSubspace M q : Set E) := by
    have hbilat := isBilateralTangentSubspace_of_isEmbeddedSubmanifold hM hr hq
    rw [← Metric.isBilateralTangentSubspace_iff.mp hbilat]
    refine Metric.range_fderiv_subset_posTangentConeAt hg_fderiv hg_q ?_
    filter_upwards [hVF_open.mem_nhds hu₀_VF] with u hu using hg_mem_VF u hu
  let α : F → T := fun u ↦ mongeProj M p (g u)
  have hα_fun : α = fun u ↦ T.orthogonalProjectionOnto (g u - p) :=
    funext fun u ↦ mongeProj_def M p (g u)
  have hα_cd_on : ContDiffOn ℝ r α VF := by
    rw [hα_fun]
    exact T.orthogonalProjectionOnto.contDiff.comp_contDiffOn (hg_cd_on.sub contDiffOn_const)
  have hα_cd : ContDiffAt ℝ r α u₀ := hα_cd_on.contDiffAt (hVF_open.mem_nhds hu₀_VF)
  have hα_u₀ : α u₀ = mongeProj M p q := by simp [α, hg_q]
  let Lα_clm : F →L[ℝ] T := T.orthogonalProjectionOnto.comp Lg
  have hα_fderiv : HasFDerivAt α Lα_clm u₀ := by
    rw [hα_fun]
    exact T.orthogonalProjectionOnto.hasFDerivAt.comp u₀ (hg_fderiv.sub_const p)
  have hLα_inj : Injective Lα_clm := by
    intro u₁ u₂ h
    set w : E := Lg (u₁ - u₂)
    have hw_Tq : w ∈ tangentSubspace M q := hrange_Lg ⟨u₁ - u₂, rfl⟩
    have hw_Tp : tangentProj M p w = 0 := by
      have hproj : T.orthogonalProjectionOnto w = 0 := by
        simpa [Lα_clm, w, map_sub] using sub_eq_zero.mpr h
      simpa [tangentProj_def, Submodule.coe_orthogonalProjectionOnto_apply] using
        congrArg (Subtype.val : T → E) hproj
    have hw_eq : w = (tangentProj M q - tangentProj M p) w := by
      rw [sub_apply, hw_Tp, sub_zero, tangentProj_def,
        Submodule.starProjection_eq_self_iff.mpr hw_Tq]
    have hw0 : w = 0 := by
      by_contra hw_ne
      have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
      have hle : ‖w‖ ≤ ‖tangentProj M p - tangentProj M q‖ * ‖w‖ := by
        calc ‖w‖ = ‖(tangentProj M q - tangentProj M p) w‖ := congrArg norm hw_eq
          _ = ‖(tangentProj M p - tangentProj M q) w‖ := by
              rw [← norm_neg, ← neg_apply, neg_sub]
          _ ≤ ‖tangentProj M p - tangentProj M q‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ w
      exact (lt_self_iff_false ‖w‖).mp (hle.trans_lt (mul_lt_of_lt_one_left hpos hangle))
    have hinl : (u₁ - u₂, (0 : G)) = 0 := A.symm.injective (by simpa [Lg, w] using hw0)
    exact sub_eq_zero.mp (congrArg Prod.fst hinl)
  have hdim_FT : Module.finrank ℝ F = Module.finrank ℝ T := by
    have hfr := hM.finrank_submanifoldTangentSubspace hr hp
    rw [← tangentSubspace_def] at hfr
    rw [Module.finrank_fin_fun]; exact hfr.symm
  let Lα : F ≃L[ℝ] T :=
    (LinearEquiv.ofBijective Lα_clm.toLinearMap
      ⟨hLα_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_FT).mp
        hLα_inj⟩).toContinuousLinearEquiv
  have hα_fderiv' : HasFDerivAt α (Lα : F →L[ℝ] T) u₀ := hα_fderiv
  have hstrict := hα_cd.hasStrictFDerivAt hα_fderiv' hr0
  let φ : OpenPartialHomeomorph F T := (hstrict.toOpenPartialHomeomorph α).restrOpen VF hVF_open
  have hu₀_φ : u₀ ∈ φ.source := ⟨hstrict.mem_toOpenPartialHomeomorph_source, hu₀_VF⟩
  have h0_φ : mongeProj M p q ∈ φ.target := by rw [← hα_u₀]; exact φ.map_source hu₀_φ
  have hφ_symm_0 : φ.symm (mongeProj M p q) = u₀ := by
    have h := φ.left_inv hu₀_φ
    simpa [φ, hα_u₀] using h
  have hφ_symm_cd : ContDiffOn ℝ r φ.symm φ.target := fun z hz ↦
    (hstrict.contDiffAt_toOpenPartialHomeomorph_symm hz.1
      (hα_cd_on.contDiffAt (hVF_open.mem_nhds hz.2))).contDiffWithinAt
  let γ : T → E := fun z ↦ g (φ.symm z)
  have hγ_0 : γ (mongeProj M p q) = q := by simp [γ, hφ_symm_0, hg_q]
  have hγ_cd_target : ContDiffOn ℝ r γ φ.target :=
    hg_cd_on.comp hφ_symm_cd fun z hz ↦ (φ.map_target hz).2
  have hpre_open : IsOpen (e.source ∩ (fun q' : E ↦ (e q').1) ⁻¹' φ.source) :=
    (continuous_fst.comp_continuousOn e.continuousOn).isOpen_inter_preimage
      e.open_source φ.open_source
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := Metric.isOpen_iff.mp hpre_open q ⟨hq_src, hu₀_φ⟩
  have hB_open : IsOpen (φ.target ∩ γ ⁻¹' Metric.ball q δ₀) :=
    hγ_cd_target.continuousOn.isOpen_inter_preimage φ.open_target Metric.isOpen_ball
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.isOpen_iff.mp hB_open (mongeProj M p q)
    ⟨h0_φ, by simp [hγ_0, hδ₀_pos]⟩
  refine ⟨δ₀, δ₁, γ, hδ₀_pos, hδ₁_pos, hγ_cd_target.mono (fun z hz ↦ (hδ₁_sub hz).1), hγ_0,
    fun z hz ↦ ?_, fun q' ⟨hq'M, hq'_ball⟩ ↦ ?_⟩
  · obtain ⟨hz_tgt, hz_ball⟩ := hδ₁_sub hz
    refine ⟨hg_mem_VF _ (φ.map_target hz_tgt).2, ?_, hz_ball⟩
    change α (φ.symm z) = z
    exact φ.right_inv hz_tgt
  · obtain ⟨hq'_src, hq'_φ⟩ := hδ₀_sub hq'_ball
    have hq'2 : (e q').2 = 0 := by
      simpa only [mem_prod, mem_univ, mem_singleton_iff, true_and] using
        (hslice.mem_iff hq'_src).mp hq'M
    have hgq' : g ((e q').1) = q' := by
      have hpair : ((e q').1, (0 : G)) = e q' := Prod.ext rfl hq'2.symm
      simp [g, hpair, e.left_inv hq'_src]
    have hproj_eq : mongeProj M p q' = φ ((e q').1) := by
      change mongeProj M p q' = α ((e q').1)
      exact congrArg (mongeProj M p) hgq'.symm
    rw [hproj_eq, show γ (φ ((e q').1)) = g (φ.symm (φ ((e q').1))) from rfl,
      φ.left_inv hq'_φ, hgq']

/-- Local $C^r$ Monge graph chart around $p \in \mathcal{M}$ over the origin of
$\mathrm{T}_p\mathcal{M}$. -/
theorem exists_local_mongeGraph {d k : ℕ} {r : ℕ∞ω}
    {M : Set (EuclideanSpace ℝ (Fin d))}
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) r k M)
    (hr : 1 ≤ r) {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ M) :
    ∃ (δ₀ δ₁ : ℝ) (γ : tangentSubspace M p → EuclideanSpace ℝ (Fin d)),
      0 < δ₀ ∧ 0 < δ₁ ∧
      ContDiffOn ℝ r γ (Metric.ball 0 δ₁) ∧
      γ 0 = p ∧
      (∀ z ∈ Metric.ball 0 δ₁, γ z ∈ M ∧ mongeProj M p (γ z) = z ∧ γ z ∈ Metric.ball p δ₀) ∧
      (∀ q ∈ M ∩ Metric.ball p δ₀, γ (mongeProj M p q) = q) := by
  have h0 : mongeProj M p p = 0 := by simp [mongeProj_def]
  simpa [h0] using exists_local_mongeGraph_at hM hr hp hp (by simp)

/-- Pythagorean decomposition $\|v\|^2 = \|\mathrm{P}_{\mathrm{T}_p\mathcal{M}} v\|^2 +
\|\mathrm{P}_{\mathrm{N}_p\mathcal{M}} v\|^2$ into tangent and normal components. -/
theorem norm_sq_eq_tangentProj_add_normalProj {d : ℕ} (M : Set (EuclideanSpace ℝ (Fin d)))
    (p v : EuclideanSpace ℝ (Fin d)) :
    ‖v‖ ^ 2 = ‖tangentProj M p v‖ ^ 2 + ‖normalProj M p v‖ ^ 2 := by
  nth_rw 1 [← tangentProj_add_normalProj_apply M p v]
  have horth : ⟪tangentProj M p v, normalProj M p v⟫ = 0 := by
    rw [real_inner_comm, tangentProj_def, normalProj_def, normalSubspace_def]
    exact (Submodule.mem_orthogonal' _ _).mp (Submodule.starProjection_apply_mem _ v) _
      (Submodule.starProjection_apply_mem _ v)
  rw [norm_add_sq_real, horth, mul_zero, add_zero]

/-- Any differentiable map locally taking values in a $C^r$ ($1 \le r$) embedded submanifold
$\mathcal{M}$ sends tangent vectors into `tangentSubspace M (γ z)`. -/
theorem fderiv_mem_tangentSubspace_of_mapsTo {d k : ℕ} {r : ℕ∞ω} {U : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] {M : Set (EuclideanSpace ℝ (Fin d))}
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) r k M) (hr : 1 ≤ r)
    {γ : U → EuclideanSpace ℝ (Fin d)} {z : U} (hγ_d : DifferentiableAt ℝ γ z)
    (hγ_mem : ∀ᶠ w in 𝓝 z, γ w ∈ M) (hγz : γ z ∈ M) (v : U) :
    fderiv ℝ γ z v ∈ tangentSubspace M (γ z) := by
  have hbilat := isBilateralTangentSubspace_of_isEmbeddedSubmanifold hM hr hγz
  rw [← SetLike.mem_coe, ← Metric.isBilateralTangentSubspace_iff.mp hbilat]
  exact Metric.range_fderiv_subset_posTangentConeAt hγ_d.hasFDerivAt rfl hγ_mem ⟨v, rfl⟩

/-- Second-order Taylor remainder bound on an open ball for a $C^2$ map between normed spaces. -/
private theorem norm_sub_fderiv_le_of_contDiffOn_two {U V : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : U → V} {c : U} {R B : ℝ} (hf : ContDiffOn ℝ 2 f (Metric.ball c R)) (hB : 0 ≤ B)
    {x y : U} (hx : x ∈ Metric.ball c R) (hy : y ∈ Metric.ball c R)
    (hbound : ∀ z ∈ segment ℝ x y, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ B) :
    ‖f y - f x - fderiv ℝ f x (y - x)‖ ≤ B * ‖y - x‖ ^ 2 := by
  have hseg : segment ℝ x y ⊆ Metric.ball c R := (convex_ball c R).segment_subset hx hy
  have hdf_d : ∀ z ∈ segment ℝ x y, DifferentiableAt ℝ (fderiv ℝ f) z := fun z hz ↦
    ((hf.contDiffAt (Metric.isOpen_ball.mem_nhds (hseg hz))).fderiv_right
      (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt one_ne_zero
  have hf_d : ∀ z ∈ segment ℝ x y, DifferentiableAt ℝ f z := fun z hz ↦
    (hf.contDiffAt (Metric.isOpen_ball.mem_nhds (hseg hz))).differentiableAt (by simp)
  let h : U → V := fun z ↦ f z - fderiv ℝ f x (z - x)
  have hh_d : ∀ z ∈ segment ℝ x y,
      HasFDerivWithinAt h (fderiv ℝ f z - fderiv ℝ f x) (segment ℝ x y) z := fun z hz ↦
    ((hf_d z hz).hasFDerivAt.sub
      ((fderiv ℝ f x).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const x))).hasFDerivWithinAt
  have hh_n : ∀ z ∈ segment ℝ x y, ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ B * ‖y - x‖ := fun z hz ↦ by
    have hsub : segment ℝ x z ⊆ segment ℝ x y :=
      (convex_segment x y).segment_subset (left_mem_segment ℝ x y) hz
    have hmv := (convex_segment x z).norm_image_sub_le_of_norm_hasFDerivWithin_le (f := fderiv ℝ f)
      (fun w hw ↦ (hdf_d w (hsub hw)).hasFDerivAt.hasFDerivWithinAt)
      (fun w hw ↦ hbound w (hsub hw)) (left_mem_segment ℝ x z) (right_mem_segment ℝ x z)
    rcases hz with ⟨a, b, ha, hb, hab, rfl⟩
    have hzx : ‖a • x + b • y - x‖ ≤ ‖y - x‖ := by
      have heq : a • x + b • y - x = b • (y - x) := by
        calc a • x + b • y - x = a • x + b • y - (a + b) • x := by rw [hab, one_smul]
          _ = b • (y - x) := by module
      rw [heq, norm_smul, Real.norm_of_nonneg hb]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
    exact hmv.trans (mul_le_mul_of_nonneg_left hzx hB)
  have hmain := (convex_segment x y).norm_image_sub_le_of_norm_hasFDerivWithin_le
    hh_d hh_n (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  have hdiff_eq : h y - h x = f y - f x - fderiv ℝ f x (y - x) := by
    simp only [h, sub_self, map_zero, sub_zero]; abel
  rwa [hdiff_eq, show B * ‖y - x‖ * ‖y - x‖ = B * ‖y - x‖ ^ 2 by ring] at hmain

/-- Every compact $C^2$ embedded submanifold $\mathcal{M} \subseteq \mathbb{R}^d$ has strictly
positive extended Federer reach $\tau_{\mathcal{M}} > 0$. -/
theorem federerReachEdist_pos_of_isCompact_isEmbeddedSubmanifold {d k : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM_comp : IsCompact M)
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 2 k M) :
    0 < Metric.federerReachEdist M := by
  rcases M.eq_empty_or_nonempty with rfl | _
  · simp
  have hr1 : (1 : ℕ∞ω) ≤ 2 := by norm_num
  have hex_C : ∃ C : ℝ, 0 < C ∧ ∀ p ∈ M, ∀ q ∈ M,
      ‖normalProj M p (q - p)‖ ≤ C * ‖q - p‖ ^ 2 := by
    by_contra! hbad
    have hseq : ∀ n : ℕ, ∃ pq : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        pq.1 ∈ M ∧ pq.2 ∈ M ∧
        ((n : ℝ) + 1) * ‖pq.2 - pq.1‖ ^ 2 < ‖normalProj M pq.1 (pq.2 - pq.1)‖ := fun n ↦ by
      obtain ⟨p, hp, q, hq, hlt⟩ := hbad (n + 1) (by positivity)
      exact ⟨(p, q), hp, hq, hlt⟩
    choose pq hpM hqM hgt using hseq
    have hnorm_le : ∀ n, ‖normalProj M (pq n).1 ((pq n).2 - (pq n).1)‖ ≤
        ‖(pq n).2 - (pq n).1‖ := fun n ↦ by
      rw [normalProj_def]; exact (normalSubspace M (pq n).1).norm_starProjection_apply_le _
    have hdiff_pos : ∀ n, 0 < ‖(pq n).2 - (pq n).1‖ := fun n ↦ by
      by_contra! h0
      have hz := le_antisymm h0 (norm_nonneg _)
      have hgt' := (hgt n).trans_le (hnorm_le n)
      rw [hz] at hgt'; norm_num at hgt'
    have hdiff_lt : ∀ n, ‖(pq n).2 - (pq n).1‖ < ((n : ℝ) + 1)⁻¹ := fun n ↦ by
      have hgt' := (hgt n).trans_le (hnorm_le n)
      rw [sq, ← mul_assoc] at hgt'
      have hmul := lt_of_mul_lt_mul_right (hgt'.trans_eq (one_mul _).symm) (hdiff_pos n).le
      rw [← one_div, lt_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
      simpa only [mul_comm] using hmul
    obtain ⟨p₀, hp₀M, φ, hφ_mono, hp_tend⟩ := hM_comp.tendsto_subseq hpM
    have hdiff_tend : Tendsto (fun n ↦ ‖(pq (φ n)).2 - (pq (φ n)).1‖) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (hdiff_lt (φ n)).le)
        (by simpa only [Function.comp_def, one_div] using
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ_mono.tendsto_atTop)
    have hq_tend : Tendsto (fun n ↦ (pq (φ n)).2) atTop (𝓝 p₀) := by
      simpa using hp_tend.add (tendsto_zero_iff_norm_tendsto_zero.mpr hdiff_tend)
    obtain ⟨δ₀, δ₁, γ, hδ₀_pos, hδ₁_pos, hγ_cd, _, hγ_ball, hγ_ret⟩ :=
      exists_local_mongeGraph hM hr1 hp₀M
    let T₀ := tangentSubspace M p₀
    let K : Set T₀ := Metric.closedBall 0 (δ₁ / 2)
    have hK_sub : K ⊆ Metric.ball 0 δ₁ := Metric.closedBall_subset_ball (half_lt_self hδ₁_pos)
    have hd2_cont : ContinuousOn (fun z : T₀ ↦ ‖fderiv ℝ (fderiv ℝ γ) z‖) K := fun z hz ↦
      (((hγ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (hK_sub hz))).fderiv_right
        (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).continuousAt_fderiv one_ne_zero).norm.continuousWithinAt
    obtain ⟨B₀, hB₀⟩ :=
      ((isCompact_closedBall (0 : T₀) (δ₁ / 2)).image_of_continuousOn hd2_cont).bddAbove
    set B : ℝ := max B₀ 0
    have hB_bound : ∀ z ∈ K, ‖fderiv ℝ (fderiv ℝ γ) z‖ ≤ B := fun z hz ↦
      (hB₀ ⟨z, hz, rfl⟩).trans (le_max_left _ _)
    have hr_in_pos : 0 < min δ₀ (δ₁ / 2) := lt_min hδ₀_pos (half_pos hδ₁_pos)
    have hev_N : ∀ᶠ n in atTop, B < (φ n : ℝ) + 1 :=
      ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add
        tendsto_const_nhds).eventually_gt_atTop B
    obtain ⟨n, hpn_in, hqn_in, hBn⟩ :=
      ((hp_tend.eventually (Metric.ball_mem_nhds p₀ hr_in_pos)).and
        ((hq_tend.eventually (Metric.ball_mem_nhds p₀ hr_in_pos)).and hev_N)).exists
    set p_n := (pq (φ n)).1; set q_n := (pq (φ n)).2
    have hpn_M : p_n ∈ M := hpM (φ n); have hqn_M : q_n ∈ M := hqM (φ n)
    set z_n : T₀ := mongeProj M p₀ p_n; set w_n : T₀ := mongeProj M p₀ q_n
    have hzn_K : z_n ∈ K := Metric.mem_closedBall.mpr <| (dist_zero_right _).trans_le <|
      (norm_mongeProj_le M p₀ p_n).trans ((Metric.mem_ball.mp hpn_in).le.trans (min_le_right _ _))
    have hwn_K : w_n ∈ K := Metric.mem_closedBall.mpr <| (dist_zero_right _).trans_le <|
      (norm_mongeProj_le M p₀ q_n).trans ((Metric.mem_ball.mp hqn_in).le.trans (min_le_right _ _))
    have hγ_zn : γ z_n = p_n :=
      hγ_ret p_n ⟨hpn_M, Metric.ball_subset_ball (min_le_left _ _) hpn_in⟩
    have hγ_wn : γ w_n = q_n :=
      hγ_ret q_n ⟨hqn_M, Metric.ball_subset_ball (min_le_left _ _) hqn_in⟩
    have hv_tan : fderiv ℝ γ z_n (w_n - z_n) ∈ tangentSubspace M p_n := by
      rw [← hγ_zn]
      refine fderiv_mem_tangentSubspace_of_mapsTo hM hr1
        ((hγ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (hK_sub hzn_K))).differentiableAt (by simp))
        ?_ (hγ_zn.symm ▸ hpn_M) (w_n - z_n)
      filter_upwards [Metric.isOpen_ball.mem_nhds (hK_sub hzn_K)] with u hu using (hγ_ball u hu).1
    have hproj_zero : normalProj M p_n (fderiv ℝ γ z_n (w_n - z_n)) = 0 := by
      rw [normalProj_def, normalSubspace_def, Submodule.starProjection_orthogonal_val,
        Submodule.starProjection_eq_self_iff.mpr hv_tan, sub_self]
    have hnorm_proj : ‖normalProj M p_n (q_n - p_n)‖ ≤ B * ‖q_n - p_n‖ ^ 2 := by
      have hsplit : normalProj M p_n (q_n - p_n) =
          normalProj M p_n (γ w_n - γ z_n - fderiv ℝ γ z_n (w_n - z_n)) := by
        rw [map_sub (normalProj M p_n) (γ w_n - γ z_n) _, hproj_zero, sub_zero, hγ_wn, hγ_zn,
          map_sub]
      rw [hsplit, normalProj_def]
      have hle_zw : ‖w_n - z_n‖ ≤ ‖q_n - p_n‖ := by
        change ‖(w_n : EuclideanSpace ℝ (Fin d)) - z_n‖ ≤ ‖q_n - p_n‖
        rw [coe_mongeProj_apply, coe_mongeProj_apply, ← map_sub,
          show (q_n - p₀) - (p_n - p₀) = q_n - p_n by abel, tangentProj_def]
        exact T₀.norm_starProjection_apply_le _
      calc ‖(normalSubspace M p_n).starProjection (γ w_n - γ z_n - fderiv ℝ γ z_n (w_n - z_n))‖
          ≤ ‖γ w_n - γ z_n - fderiv ℝ γ z_n (w_n - z_n)‖ :=
            (normalSubspace M p_n).norm_starProjection_apply_le _
        _ ≤ B * ‖w_n - z_n‖ ^ 2 :=
            norm_sub_fderiv_le_of_contDiffOn_two hγ_cd (le_max_right _ _) (hK_sub hzn_K)
              (hK_sub hwn_K) fun u hu ↦
                hB_bound u ((convex_closedBall 0 (δ₁ / 2)).segment_subset hzn_K hwn_K hu)
        _ ≤ B * ‖q_n - p_n‖ ^ 2 := by
            have : 0 ≤ B := le_max_right _ _; gcongr
    have hstrict := (hgt (φ n)).trans_le hnorm_proj
    exact not_lt_of_ge
      (le_of_lt (lt_of_mul_lt_mul_right hstrict (sq_pos_of_pos (hdiff_pos (φ n))).le)) hBn
  obtain ⟨C, hC_pos, hC_bound⟩ := hex_C
  set R : ℝ := (2 * C)⁻¹
  have hR_pos : 0 < R := by positivity
  refine (ENNReal.ofReal_pos.mpr hR_pos).trans_le
    ((Metric.ofReal_le_federerReachEdist_iff_inner_le hR_pos).mpr fun p hp q hq v hv ↦ ?_)
  rw [federerNormalCone_of_isEmbeddedSubmanifold hM hr1 hp, SetLike.mem_coe] at hv
  have horth : ⟪v, tangentProj M p (q - p)⟫ = 0 := by
    rw [real_inner_comm]
    exact mem_normalSubspace_iff.mp hv _
      (by rw [tangentProj_def]; exact Submodule.starProjection_apply_mem _ _)
  calc 2 * ⟪v, q - p⟫
      = 2 * ⟪v, tangentProj M p (q - p) + normalProj M p (q - p)⟫ := by
          rw [tangentProj_add_normalProj_apply]
    _ = 2 * ⟪v, normalProj M p (q - p)⟫ := by rw [inner_add_right, horth, zero_add]
    _ ≤ 2 * (‖v‖ * ‖normalProj M p (q - p)‖) := by gcongr; exact real_inner_le_norm _ _
    _ ≤ 2 * (‖v‖ * (C * ‖q - p‖ ^ 2)) := by gcongr; exact hC_bound p hp q hq
    _ = (‖v‖ / R) * ‖q - p‖ ^ 2 := by dsimp [R]; field_simp [hC_pos.ne']

/-- Every point of the open tubular neighborhood $\mathcal{T}(\tau)$ has a unique closest point on
$\mathcal{M}$ whenever $\mathcal{M}$ is nonempty and closed and $\tau \le \tau_{\mathcal{M}}$. -/
theorem tubularNhbd_subset_unpSet {d : ℕ} {M : Set (EuclideanSpace ℝ (Fin d))}
    (hM_ne : M.Nonempty) (hM_closed : IsClosed M) {τ : ℝ}
    (hreach : ENNReal.ofReal τ ≤ Metric.federerReachEdist M) :
    tubularNhbd M τ ⊆ Metric.unpSet M := fun _ hx ↦
  Metric.infDist_lt_subset_unpSet_of_le_federerReachEdist hM_ne hM_closed hreach
    ((mem_tubularNhbd_iff_infDist_lt hM_ne).mp hx)

/-- For $x \in \mathcal{T}(\tau)$ with $\tau \le \tau_{\mathcal{M}}$, the closest-point projection
$\pi(x)$ belongs to $\mathcal{M}$. -/
theorem nearestPointProj_mem_of_mem_tubularNhbd {d : ℕ} {M : Set (EuclideanSpace ℝ (Fin d))}
    (hM_ne : M.Nonempty) (hM_closed : IsClosed M) {τ : ℝ}
    (hreach : ENNReal.ofReal τ ≤ Metric.federerReachEdist M)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ tubularNhbd M τ) :
    Metric.nearestPointProj M x ∈ M :=
  Metric.nearestPointProj_mem_of_mem_unpSet (tubularNhbd_subset_unpSet hM_ne hM_closed hreach hx)

/-- For $x \in \mathcal{T}(\tau)$ with $\tau \le \tau_{\mathcal{M}}$, the Euclidean distance from
$x$ to $\pi(x)$ is strictly less than $\tau$. -/
theorem dist_nearestPointProj_lt_of_mem_tubularNhbd {d : ℕ} {M : Set (EuclideanSpace ℝ (Fin d))}
    (hM_ne : M.Nonempty) (hM_closed : IsClosed M) {τ : ℝ}
    (hreach : ENNReal.ofReal τ ≤ Metric.federerReachEdist M)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ tubularNhbd M τ) :
    dist x (Metric.nearestPointProj M x) < τ := by
  rw [Metric.dist_nearestPointProj_of_mem_unpSet
    (tubularNhbd_subset_unpSet hM_ne hM_closed hreach hx)]
  exact (mem_tubularNhbd_iff_infDist_lt hM_ne).mp hx

/-- For any nonempty closed $C^r$ ($1 \le r$) embedded submanifold $\mathcal{M} \subseteq
\mathbb{R}^d$ and any $x \in \mathbb{R}^d$, the residual $x - \pi(x)$ belongs to the normal
subspace $\mathrm{N}_{\pi(x)}\mathcal{M}$. -/
theorem sub_nearestPointProj_mem_normalSubspace {d k : ℕ} {r : ℕ∞ω}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM_ne : M.Nonempty) (hM_closed : IsClosed M)
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) r k M) (hr : 1 ≤ r)
    (x : EuclideanSpace ℝ (Fin d)) :
    x - Metric.nearestPointProj M x ∈ normalSubspace M (Metric.nearestPointProj M x) := by
  have hp_proj := Metric.nearestPointProj_mem_metricProjSet
    (Metric.metricProjSet_nonempty hM_ne hM_closed x)
  have hpM : Metric.nearestPointProj M x ∈ M := Metric.metricProjSet_subset M x hp_proj
  have hcone := Metric.sub_mem_federerNormalCone_of_mem_metricProjSet hp_proj
  rwa [federerNormalCone_of_isEmbeddedSubmanifold hM hr hpM, SetLike.mem_coe] at hcone

/-- Fréchet derivative of the half-squared distance function $\mathrm{d}(x) =
\frac{1}{2}\mathrm{dist}_{\mathcal{M}}(x)^2$ on $\mathcal{T}(\tau)$: $\mathrm{d}'(x)h =
\langle x - \pi(x), h\rangle$. -/
theorem hasFDerivAt_sqDist_of_mem_tubularNhbd {d : ℕ} {M : Set (EuclideanSpace ℝ (Fin d))}
    (hM_ne : M.Nonempty) (hM_closed : IsClosed M) {τ : ℝ}
    (hreach : ENNReal.ofReal τ ≤ Metric.federerReachEdist M)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ tubularNhbd M τ) :
    HasFDerivAt (sqDist M) (innerSL ℝ (x - Metric.nearestPointProj M x)) x := by
  have hx_unp : x ∈ Metric.unpSet M := tubularNhbd_subset_unpSet hM_ne hM_closed hreach hx
  have hf := (Metric.hasFDerivAt_infDist_sq hM_ne hM_closed hx_unp).const_smul (1 / 2 : ℝ)
  have hlin : (1 / 2 : ℝ) • ((2 : ℝ) • innerSL ℝ (x - Metric.nearestPointProj M x)) =
      innerSL ℝ (x - Metric.nearestPointProj M x) := by
    rw [smul_smul]; norm_num
  exact hf.congr_fderiv hlin

/-- On $\mathcal{T}(\tau)$, the half-squared distance function $\mathrm{d}$ has gradient
$\nabla \mathrm{d}(x) = x - \pi(x)$ (`HasGradientAt` form). -/
theorem hasGradientAt_sqDist {d : ℕ} {M : Set (EuclideanSpace ℝ (Fin d))}
    (hM_ne : M.Nonempty) (hM_closed : IsClosed M) {τ : ℝ}
    (hreach : ENNReal.ofReal τ ≤ Metric.federerReachEdist M)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ tubularNhbd M τ) :
    HasGradientAt (sqDist M) (x - Metric.nearestPointProj M x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hdual : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
      (x - Metric.nearestPointProj M x) = innerSL ℝ (x - Metric.nearestPointProj M x) := by
    ext v; simp
  rw [hdual]
  exact hasFDerivAt_sqDist_of_mem_tubularNhbd hM_ne hM_closed hreach hx

/-- Pointwise gradient identity $\nabla \mathrm{d}(x) = x - \pi(x)$ on $\mathcal{T}(\tau)$. -/
theorem gradient_sqDist {d : ℕ} {M : Set (EuclideanSpace ℝ (Fin d))}
    (hM_ne : M.Nonempty) (hM_closed : IsClosed M) {τ : ℝ}
    (hreach : ENNReal.ofReal τ ≤ Metric.federerReachEdist M)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ tubularNhbd M τ) :
    ∇ (sqDist M) x = x - Metric.nearestPointProj M x :=
  (hasGradientAt_sqDist hM_ne hM_closed hreach hx).gradient

/-- Normal-ray projection recovery: if $p \in \mathcal{M}$, $v \in \mathrm{N}_p\mathcal{M}$, and
$\|v\| < \tau$ with $0 < \tau \le \tau_{\mathcal{M}}$, then $\pi(p + v) = p$. -/
theorem nearestPointProj_add_normal_eq {d k : ℕ} {r : ℕ∞ω}
    {M : Set (EuclideanSpace ℝ (Fin d))}
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) r k M) (hr : 1 ≤ r)
    {τ : ℝ} (hτ : 0 < τ) (hreach : ENNReal.ofReal τ ≤ Metric.federerReachEdist M)
    {p v : EuclideanSpace ℝ (Fin d)} (hp : p ∈ M) (hv : v ∈ normalSubspace M p) (hv_lt : ‖v‖ < τ) :
    Metric.nearestPointProj M (p + v) = p := by
  have hv_cone : v ∈ Metric.federerNormalCone M p := by
    rw [federerNormalCone_of_isEmbeddedSubmanifold hM hr hp]; exact hv
  have hsingle :=
    Metric.metricProjSet_add_eq_singleton_of_le_federerReachEdist hτ hreach hp hv_cone hv_lt
  have hunp : p + v ∈ Metric.unpSet M := by
    rw [Metric.mem_unpSet_iff, Metric.hasUniqueNearestPoint_iff, hsingle]
    exact ⟨p, rfl, fun _ h ↦ h⟩
  exact (Metric.eq_nearestPointProj_of_mem_unpSet hunp (hsingle ▸ mem_singleton p)).symm

/-- Normal-bundle description of the open tubular neighborhood $\mathcal{T}(\tau) =
\{p + v \mid p \in \mathcal{M},\, v \in \mathrm{N}_p\mathcal{M},\, \|v\| < \tau\}$ for
$0 < \tau \le \tau_{\mathcal{M}}$, together with injectivity and explicit inverse
$x \mapsto (\pi(x), x - \pi(x))$ of the normal-bundle endpoint map $(p, v) \mapsto p + v$. -/
theorem tubularNhbd_eq_normalBundle_image {d k : ℕ} {r : ℕ∞ω}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM_closed : IsClosed M)
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) r k M) (hr : 1 ≤ r)
    {τ : ℝ} (hτ : 0 < τ) (hreach : ENNReal.ofReal τ ≤ Metric.federerReachEdist M) :
    tubularNhbd M τ = {x | ∃ p ∈ M, ∃ v ∈ normalSubspace M p, ‖v‖ < τ ∧ x = p + v} ∧
    Set.InjOn (fun pv : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ pv.1 + pv.2)
      {pv | pv.1 ∈ M ∧ pv.2 ∈ normalSubspace M pv.1 ∧ ‖pv.2‖ < τ} ∧
    Set.LeftInvOn
      (fun x ↦ (Metric.nearestPointProj M x, x - Metric.nearestPointProj M x))
      (fun pv : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ pv.1 + pv.2)
      {pv | pv.1 ∈ M ∧ pv.2 ∈ normalSubspace M pv.1 ∧ ‖pv.2‖ < τ} ∧
    Set.RightInvOn
      (fun x ↦ (Metric.nearestPointProj M x, x - Metric.nearestPointProj M x))
      (fun pv : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ pv.1 + pv.2)
      (tubularNhbd M τ) := by
  have hleft : Set.LeftInvOn
      (fun x ↦ (Metric.nearestPointProj M x, x - Metric.nearestPointProj M x))
      (fun pv : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ pv.1 + pv.2)
      {pv | pv.1 ∈ M ∧ pv.2 ∈ normalSubspace M pv.1 ∧ ‖pv.2‖ < τ} := by
    rintro ⟨p, v⟩ ⟨hp, hv, hv_lt⟩
    have hproj := nearestPointProj_add_normal_eq hM hr hτ hreach hp hv hv_lt
    ext <;> simp [hproj]
  have hright : Set.RightInvOn
      (fun x ↦ (Metric.nearestPointProj M x, x - Metric.nearestPointProj M x))
      (fun pv : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ pv.1 + pv.2)
      (tubularNhbd M τ) := fun x _ ↦ add_sub_cancel (Metric.nearestPointProj M x) x
  refine ⟨?_, hleft.injOn, hleft, hright⟩
  rcases M.eq_empty_or_nonempty with rfl | hM_ne
  · simp [tubularNhbd_eq_biUnion_ball]
  · refine Subset.antisymm (fun x hx ↦ ?_) ?_
    · have hx_unp := tubularNhbd_subset_unpSet hM_ne hM_closed hreach hx
      refine ⟨Metric.nearestPointProj M x, Metric.nearestPointProj_mem_of_mem_unpSet hx_unp,
        x - Metric.nearestPointProj M x,
        sub_nearestPointProj_mem_normalSubspace hM_ne hM_closed hM hr x, ?_,
        (add_sub_cancel _ _).symm⟩
      rw [← dist_eq_norm, Metric.dist_nearestPointProj_of_mem_unpSet hx_unp]
      exact (mem_tubularNhbd_iff_infDist_lt hM_ne).mp hx
    · rintro x ⟨p, hp, v, -, hv_lt, rfl⟩
      rw [tubularNhbd_eq_biUnion_ball, mem_iUnion₂]
      exact ⟨p, hp, by simpa [Metric.mem_ball, dist_eq_norm] using hv_lt⟩

/-! ### 2. Local Monge Graph Curvature, Tangent Projector Angle Rate, and Fiber Uniqueness -/

private theorem le_of_sq_le_sq_of_nonneg {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) (hb : 0 ≤ b) :
    a ≤ b := by
  nlinarith

/-- Operator-norm bound between orthogonal projections onto two subspaces of equal finite
dimension: if $\|(T_2^\perp)\text{-proj}(x)\| \le \varepsilon \|x\|$ on $T_1$ with
$0 \le \varepsilon < 1$, then $\|P_{T_1} - P_{T_2}\| \le \varepsilon$. -/
theorem starProjection_sub_starProjection_le {d : ℕ}
    {T₁ T₂ : Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    (hdim : Module.finrank ℝ T₁ = Module.finrank ℝ T₂) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hQ : ∀ x ∈ T₁, ‖(T₂ᗮ).starProjection x‖ ≤ ε * ‖x‖) :
    ‖T₁.starProjection - T₂.starProjection‖ ≤ ε := by
  let E := EuclideanSpace ℝ (Fin d)
  let L : T₁ →L[ℝ] T₂ := T₂.orthogonalProjectionOnto.comp T₁.subtypeL
  let M_adj : T₂ →L[ℝ] T₁ := T₁.orthogonalProjectionOnto.comp T₂.subtypeL
  have hL_sq : ∀ x : T₁, (1 - ε ^ 2) * ‖x‖ ^ 2 ≤ ‖L x‖ ^ 2 := fun x ↦ by
    have hx_norm : ‖(x : E)‖ = ‖x‖ := rfl
    have hpyth : ‖(x : E)‖ ^ 2 = ‖T₂.starProjection x.1‖ ^ 2 + ‖(T₂ᗮ).starProjection x.1‖ ^ 2 := by
      have hdecomp := (Submodule.starProjection_add_starProjection_orthogonal (K := T₂) x.1).symm
      have horth : ⟪T₂.starProjection x.1, (T₂ᗮ).starProjection x.1⟫ = 0 := by
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal' T₂ _).mp ((T₂ᗮ).starProjection_apply_mem x.1) _
          (T₂.starProjection_apply_mem x.1)
      nth_rw 1 [hdecomp]
      rw [norm_add_sq_real, horth, mul_zero, add_zero]
    have hQx : ‖(T₂ᗮ).starProjection x.1‖ ^ 2 ≤ (ε * ‖x‖) ^ 2 := by
      have h1 : ‖(T₂ᗮ).starProjection x.1‖ ≤ ε * ‖x‖ := hx_norm ▸ hQ x.1 x.2
      have hnn1 := norm_nonneg ((T₂ᗮ).starProjection x.1)
      have hnn2 := mul_nonneg hε0 (norm_nonneg x)
      exact sq_le_sq' (by linarith) h1
    have hLx : ‖L x‖ = ‖T₂.starProjection x.1‖ := by
      change ‖((T₂.orthogonalProjectionOnto x.1 : T₂) : E)‖ = _
      rw [Submodule.coe_orthogonalProjectionOnto_apply]
    rw [hx_norm, ← hLx] at hpyth
    linarith [show (ε * ‖x‖) ^ 2 = ε ^ 2 * ‖x‖ ^ 2 by ring]
  have h1m_pos : 0 < 1 - ε ^ 2 := by nlinarith
  have hL_inj : Injective L := fun x₁ x₂ h ↦ by
    have h0 : L (x₁ - x₂) = 0 := by rw [map_sub, h, sub_self]
    have hsq := hL_sq (x₁ - x₂)
    rw [h0, norm_zero] at hsq
    have hnx2 : ‖x₁ - x₂‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right (by linarith) h1m_pos
    have hnx : ‖x₁ - x₂‖ = 0 := sq_eq_zero_iff.mp (le_antisymm hnx2 (sq_nonneg _))
    exact sub_eq_zero.mp (norm_eq_zero.mp hnx)
  let eL : T₁ ≃L[ℝ] T₂ :=
    (LinearEquiv.ofBijective L.toLinearMap
      ⟨hL_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp
        hL_inj⟩).toContinuousLinearEquiv
  have hadj_eq : L.adjoint = M_adj := by
    refine ContinuousLinearMap.ext fun y ↦ ext_inner_right ℝ fun x ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    change ⟪y.1, (L x).1⟫ = ⟪(M_adj y).1, x.1⟫
    dsimp [L, M_adj]
    have h1 : ⟪y.1 - T₁.starProjection y.1, x.1⟫ = 0 :=
      T₁.starProjection_inner_eq_zero y.1 x.1 x.2
    have h2 : ⟪x.1 - T₂.starProjection x.1, y.1⟫ = 0 :=
      T₂.starProjection_inner_eq_zero x.1 y.1 y.2
    rw [inner_sub_left] at h1 h2
    rw [real_inner_comm, (sub_eq_zero.mp h2).symm, real_inner_comm, (sub_eq_zero.mp h1).symm]
  set s : ℝ := Real.sqrt (1 - ε ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr h1m_pos
  have hs_sq : s ^ 2 = 1 - ε ^ 2 := Real.sq_sqrt h1m_pos.le
  have hsymm_norm : ‖(eL.symm : T₂ →L[ℝ] T₁)‖ ≤ s⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hs_pos.le) fun z ↦ ?_
    have hsq := hL_sq (eL.symm z)
    have hLz : L (eL.symm z) = z := eL.apply_symm_apply z
    rw [hLz, ← hs_sq] at hsq
    have hle : s * ‖eL.symm z‖ ≤ ‖z‖ :=
      le_of_sq_le_sq_of_nonneg (by rwa [mul_pow]) (norm_nonneg z)
    rwa [inv_mul_eq_div, le_div_iff₀ hs_pos, mul_comm]
  have hQ₁ : ∀ y ∈ T₂, ‖(T₁ᗮ).starProjection y‖ ≤ ε * ‖y‖ := by
    intro y hy
    let y' : T₂ := ⟨y, hy⟩
    have hy'_norm : ‖y'‖ = ‖y‖ := rfl
    have hid : L.comp (eL.symm : T₂ →L[ℝ] T₁) = ContinuousLinearMap.id ℝ T₂ :=
      ContinuousLinearMap.ext fun z ↦ eL.apply_symm_apply z
    have hadj_id := congrArg ContinuousLinearMap.adjoint hid
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_id, hadj_eq] at hadj_id
    have hy_eq : ((eL.symm : T₂ →L[ℝ] T₁).adjoint) (M_adj y') = y' :=
      DFunLike.congr_fun hadj_id y'
    have hnorm_y : ‖y'‖ ≤ s⁻¹ * ‖M_adj y'‖ := by
      calc ‖y'‖ = ‖((eL.symm : T₂ →L[ℝ] T₁).adjoint) (M_adj y')‖ := by rw [hy_eq]
        _ ≤ ‖(eL.symm : T₂ →L[ℝ] T₁).adjoint‖ * ‖M_adj y'‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖(eL.symm : T₂ →L[ℝ] T₁)‖ * ‖M_adj y'‖ := by rw [LinearIsometryEquiv.norm_map]
        _ ≤ s⁻¹ * ‖M_adj y'‖ := mul_le_mul_of_nonneg_right hsymm_norm (norm_nonneg _)
    have hsy : s * ‖y‖ ≤ ‖T₁.starProjection y‖ := by
      have h1 : s * ‖y'‖ ≤ ‖M_adj y'‖ := by
        have := mul_le_mul_of_nonneg_left hnorm_y hs_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul] at this
      have hMy : ‖M_adj y'‖ = ‖T₁.starProjection y‖ := by
        change ‖((T₁.orthogonalProjectionOnto y : T₁) : E)‖ = _
        rw [Submodule.coe_orthogonalProjectionOnto_apply]
      rwa [hy'_norm, hMy] at h1
    have hpyth : ‖y‖ ^ 2 = ‖T₁.starProjection y‖ ^ 2 + ‖(T₁ᗮ).starProjection y‖ ^ 2 := by
      have hdecomp := (Submodule.starProjection_add_starProjection_orthogonal (K := T₁) y).symm
      have horth : ⟪T₁.starProjection y, (T₁ᗮ).starProjection y⟫ = 0 := by
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal' T₁ _).mp ((T₁ᗮ).starProjection_apply_mem y) _
          (T₁.starProjection_apply_mem y)
      nth_rw 1 [hdecomp]
      rw [norm_add_sq_real, horth, mul_zero, add_zero]
    have hsq_le : ‖(T₁ᗮ).starProjection y‖ ^ 2 ≤ (ε * ‖y‖) ^ 2 := by
      have hsy2 : s ^ 2 * ‖y‖ ^ 2 ≤ ‖T₁.starProjection y‖ ^ 2 := by
        rw [← mul_pow]
        have hnn1 := norm_nonneg (T₁.starProjection y)
        have hnn2 := mul_nonneg hs_pos.le (norm_nonneg y)
        exact sq_le_sq' (by linarith) hsy
      rw [hs_sq] at hsy2
      linarith [show (ε * ‖y‖) ^ 2 = ε ^ 2 * ‖y‖ ^ 2 by ring]
    exact le_of_sq_le_sq_of_nonneg hsq_le (mul_nonneg hε0 (norm_nonneg y))
  have hP₂ : ∀ z ∈ T₁ᗮ, ‖T₂.starProjection z‖ ≤ ε * ‖z‖ := by
    intro z hz
    by_cases h0 : ‖T₂.starProjection z‖ = 0
    · rw [h0]; positivity
    have hpos : 0 < ‖T₂.starProjection z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have hsq : ‖T₂.starProjection z‖ ^ 2 ≤ (ε * ‖z‖) * ‖T₂.starProjection z‖ := by
      calc ‖T₂.starProjection z‖ ^ 2
          = ⟪T₂.starProjection z, T₂.starProjection z⟫ := (real_inner_self_eq_norm_sq _).symm
        _ = ⟪z, T₂.starProjection z⟫ := by
            have h := T₂.starProjection_inner_eq_zero z (T₂.starProjection z)
              (T₂.starProjection_apply_mem z)
            rw [inner_sub_left] at h; linarith
        _ = ⟪(T₁ᗮ).starProjection z, T₂.starProjection z⟫ := by
            rw [Submodule.starProjection_eq_self_iff.mpr hz]
        _ = ⟪z, (T₁ᗮ).starProjection (T₂.starProjection z)⟫ := by
            rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
              (isSelfAdjoint_starProjection T₁ᗮ).star_eq]
        _ ≤ ‖z‖ * ‖(T₁ᗮ).starProjection (T₂.starProjection z)‖ := real_inner_le_norm _ _
        _ ≤ ‖z‖ * (ε * ‖T₂.starProjection z‖) :=
            mul_le_mul_of_nonneg_left (hQ₁ _ (T₂.starProjection_apply_mem z)) (norm_nonneg _)
        _ = (ε * ‖z‖) * ‖T₂.starProjection z‖ := by ring
    rw [sq] at hsq
    exact le_of_mul_le_mul_right hsq hpos
  refine ContinuousLinearMap.opNorm_le_bound _ hε0 fun v ↦ ?_
  set u₁ := T₁.starProjection v
  set u₂ := (T₁ᗮ).starProjection v
  have hv_eq : u₁ + u₂ = v := Submodule.starProjection_add_starProjection_orthogonal v
  have hdiff : (T₁.starProjection - T₂.starProjection) v =
      (T₂ᗮ).starProjection u₁ - T₂.starProjection u₂ := by
    rw [sub_apply]
    change u₁ - T₂.starProjection v = _
    rw [← hv_eq, map_add, Submodule.starProjection_orthogonal_val]
    abel
  have horth_out : ⟪(T₂ᗮ).starProjection u₁, T₂.starProjection u₂⟫ = 0 :=
    (Submodule.mem_orthogonal' T₂ _).mp ((T₂ᗮ).starProjection_apply_mem u₁) _
      (T₂.starProjection_apply_mem u₂)
  have horth_in : ⟪u₁, u₂⟫ = 0 := by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal' T₁ _).mp ((T₁ᗮ).starProjection_apply_mem v) _
      (T₁.starProjection_apply_mem v)
  have hpyth_v : ‖v‖ ^ 2 = ‖u₁‖ ^ 2 + ‖u₂‖ ^ 2 := by
    rw [← hv_eq, norm_add_sq_real, horth_in, mul_zero, add_zero]
  have hsq : ‖(T₁.starProjection - T₂.starProjection) v‖ ^ 2 ≤ (ε * ‖v‖) ^ 2 := by
    rw [hdiff, norm_sub_sq_real, horth_out, mul_zero, sub_zero]
    have hnn1 := norm_nonneg ((T₂ᗮ).starProjection u₁)
    have hnn2 := mul_nonneg hε0 (norm_nonneg u₁)
    have h1 : ‖(T₂ᗮ).starProjection u₁‖ ^ 2 ≤ (ε * ‖u₁‖) ^ 2 :=
      sq_le_sq' (by linarith) (hQ u₁ (T₁.starProjection_apply_mem v))
    have hnn3 := norm_nonneg (T₂.starProjection u₂)
    have hnn4 := mul_nonneg hε0 (norm_nonneg u₂)
    have h2 : ‖T₂.starProjection u₂‖ ^ 2 ≤ (ε * ‖u₂‖) ^ 2 :=
      sq_le_sq' (by linarith) (hP₂ u₂ ((T₁ᗮ).starProjection_apply_mem v))
    calc ‖(T₂ᗮ).starProjection u₁‖ ^ 2 + ‖T₂.starProjection u₂‖ ^ 2
        ≤ (ε * ‖u₁‖) ^ 2 + (ε * ‖u₂‖) ^ 2 := add_le_add h1 h2
      _ = ε ^ 2 * (‖u₁‖ ^ 2 + ‖u₂‖ ^ 2) := by ring
      _ = (ε * ‖v‖) ^ 2 := by rw [← hpyth_v]; ring
  exact le_of_sq_le_sq_of_nonneg hsq (mul_nonneg hε0 (norm_nonneg v))

/-- Quadratic normal-component bound from Federer's reach inequality: for $p, q \in \mathcal{M}$
and $0 < R$ with $\mathrm{ENNReal.ofReal}\,R \le \mathrm{reach}_{\mathrm{e}}(\mathcal{M})$,
$\|\mathrm{P}_{\mathrm{N}_p\mathcal{M}}(q - p)\| \le \|q - p\|^2 / (2 R)$. -/
theorem norm_normalProj_sub_le {d k : ℕ} {r : ℕ∞ω}
    {M : Set (EuclideanSpace ℝ (Fin d))}
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) r k M) (hr : 1 ≤ r)
    {R : ℝ} (hR : 0 < R) (hreach : ENNReal.ofReal R ≤ Metric.federerReachEdist M)
    {p q : EuclideanSpace ℝ (Fin d)} (hp : p ∈ M) (hq : q ∈ M) :
    ‖normalProj M p (q - p)‖ ≤ ‖q - p‖ ^ 2 / (2 * R) := by
  let v := normalProj M p (q - p)
  change ‖v‖ ≤ ‖q - p‖ ^ 2 / (2 * R)
  by_cases hv0 : ‖v‖ = 0
  · rw [hv0]; positivity
  have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0)
  have hv_mem : v ∈ normalSubspace M p := by
    dsimp [v]; rw [normalProj_def]; exact (normalSubspace M p).starProjection_apply_mem (q - p)
  have hv_cone : v ∈ Metric.federerNormalCone M p := by
    rw [federerNormalCone_of_isEmbeddedSubmanifold hM hr hp, SetLike.mem_coe]
    exact hv_mem
  have hfed := (Metric.ofReal_le_federerReachEdist_iff_inner_le hR).mp hreach p hp q hq v hv_cone
  have horth : ⟪v, tangentProj M p (q - p)⟫ = 0 := by
    rw [real_inner_comm]
    exact mem_normalSubspace_iff.mp hv_mem _
      (by rw [tangentProj_def]; exact (tangentSubspace M p).starProjection_apply_mem _)
  have hv_inner : ⟪v, q - p⟫ = ‖v‖ ^ 2 := by
    rw [← tangentProj_add_normalProj_apply M p (q - p), inner_add_right, horth, zero_add]
    exact real_inner_self_eq_norm_sq v
  rw [hv_inner] at hfed
  rw [le_div_iff₀ (by positivity : 0 < 2 * R)]
  have hmul := mul_le_mul_of_nonneg_right hfed hR.le
  rw [show (‖v‖ / R) * ‖q - p‖ ^ 2 * R = ‖v‖ * ‖q - p‖ ^ 2 by field_simp [hR.ne']] at hmul
  have h2v : ‖v‖ * (2 * R) * ‖v‖ ≤ ‖q - p‖ ^ 2 * ‖v‖ := by linarith
  exact le_of_mul_le_mul_right h2v hv_pos

/-- First derivative at $0$ of any local $C^r$ ($1 \le r$) graph $\gamma$ of $\mathcal{M}$ over
$\mathrm{T}_p\mathcal{M}$ satisfying $\gamma(0) = p$ and $\mathrm{pr}_p(\gamma(z)) = z$. -/
theorem fderiv_local_mongeGraph_zero {d k : ℕ} {r : ℕ∞ω}
    {M : Set (EuclideanSpace ℝ (Fin d))}
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) r k M) (hr : 1 ≤ r)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ M) {δ₁ : ℝ} (hδ₁ : 0 < δ₁)
    {γ : tangentSubspace M p → EuclideanSpace ℝ (Fin d)}
    (hγ_cd : ContDiffOn ℝ r γ (Metric.ball 0 δ₁)) (hγ0 : γ 0 = p)
    (hγ_mem : ∀ z ∈ Metric.ball 0 δ₁, γ z ∈ M ∧ mongeProj M p (γ z) = z) :
    fderiv ℝ γ 0 = (tangentSubspace M p).subtypeL := by
  have hr0 : r ≠ 0 := ENat.one_le_iff_ne_zero_withTop.mp hr
  let T := tangentSubspace M p
  have hγ_diff : DifferentiableAt ℝ γ 0 :=
    (hγ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ₁))).differentiableAt hr0
  have hcomp_deriv : HasFDerivAt (fun z : T ↦ mongeProj M p (γ z))
      (T.orthogonalProjectionOnto.comp (fderiv ℝ γ 0)) 0 := by
    have hfun : (fun z : T ↦ mongeProj M p (γ z)) =
        fun z : T ↦ T.orthogonalProjectionOnto (γ z - p) :=
      funext fun z ↦ mongeProj_def M p (γ z)
    rw [hfun]
    exact T.orthogonalProjectionOnto.hasFDerivAt.comp 0 (hγ_diff.hasFDerivAt.sub_const p)
  have hev : (fun z : T ↦ mongeProj M p (γ z)) =ᶠ[𝓝 0] id := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ₁)] with z hz
    exact (hγ_mem z hz).2
  have hleft := (hcomp_deriv.congr_of_eventuallyEq hev.symm).unique (hasFDerivAt_id 0)
  have hrange : ∀ v : T, fderiv ℝ γ 0 v ∈ T := fun v ↦ by
    have hbilat := isBilateralTangentSubspace_of_isEmbeddedSubmanifold hM hr hp
    rw [← SetLike.mem_coe, ← Metric.isBilateralTangentSubspace_iff.mp hbilat]
    refine Metric.range_fderiv_subset_posTangentConeAt hγ_diff.hasFDerivAt hγ0 ?_ ⟨v, rfl⟩
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ₁)] with z hz
    exact (hγ_mem z hz).1
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have hv_proj : (T.orthogonalProjectionOnto (fderiv ℝ γ 0 v) : EuclideanSpace ℝ (Fin d)) =
      (v : EuclideanSpace ℝ (Fin d)) :=
    congrArg Subtype.val (DFunLike.congr_fun hleft v)
  rw [Submodule.coe_orthogonalProjectionOnto_apply,
    Submodule.starProjection_eq_self_iff.mpr (hrange v)] at hv_proj
  exact hv_proj

/-- Sharp second-derivative operator-norm bound $\|\gamma''(0)\| \le R^{-1}$ for a local $C^2$
Monge graph $\gamma$ over $\mathrm{T}_p\mathcal{M}$ when $\mathcal{M}$ has Federer reach at least
$R > 0$, proved by second-order Taylor expansion along rays and polarization via the parallelogram
law. -/
theorem norm_secondFDeriv_local_mongeGraph_zero {d k : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin d))}
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 2 k M)
    {R : ℝ} (hR : 0 < R) (hreach : ENNReal.ofReal R ≤ Metric.federerReachEdist M)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ M) {δ₁ : ℝ} (hδ₁ : 0 < δ₁)
    {γ : tangentSubspace M p → EuclideanSpace ℝ (Fin d)}
    (hγ_cd : ContDiffOn ℝ 2 γ (Metric.ball 0 δ₁)) (hγ0 : γ 0 = p)
    (hγ_mem : ∀ z ∈ Metric.ball 0 δ₁, γ z ∈ M ∧ mongeProj M p (γ z) = z) :
    ‖fderiv ℝ (fderiv ℝ γ) 0‖ ≤ R⁻¹ := by
  have hr1 : (1 : ℕ∞ω) ≤ 2 := by norm_num
  let T := tangentSubspace M p
  set B := fderiv ℝ (fderiv ℝ γ) 0
  have hfderiv0 : fderiv ℝ γ 0 = T.subtypeL :=
    fderiv_local_mongeGraph_zero hM hr1 hp hδ₁ hγ_cd hγ0 hγ_mem
  have hγ_cd0 : ContDiffAt ℝ 2 γ 0 :=
    hγ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ₁))
  have hsymm : IsSymmSndFDerivAt ℝ γ 0 := hγ_cd0.isSymmSndFDerivAt (by simp)
  have hdiag : ∀ w : T, ‖B w w‖ ≤ R⁻¹ * ‖w‖ ^ 2 := by
    intro w
    by_cases hw0 : w = 0
    · simp [hw0]
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    set r₀ : ℝ := δ₁ / (2 * ‖w‖)
    have hr₀_pos : 0 < r₀ := div_pos hδ₁ (by positivity)
    set w₀ : T := r₀ • w
    have hw₀_norm : ‖w₀‖ = δ₁ / 2 := by
      rw [norm_smul, Real.norm_of_nonneg hr₀_pos.le]
      calc (δ₁ / (2 * ‖w‖)) * ‖w‖ = (δ₁ / 2) * (‖w‖⁻¹ * ‖w‖) := by ring
        _ = δ₁ / 2 := by rw [inv_mul_cancel₀ hw_pos.ne', mul_one]
    have hw₀_ball : w₀ ∈ Metric.ball (0 : T) δ₁ := by
      rw [Metric.mem_ball, dist_zero_right, hw₀_norm]; exact half_lt_self hδ₁
    have hf_in : ∀ z ∈ interior (Metric.ball (0 : T) δ₁), HasFDerivAt γ (fderiv ℝ γ z) z := by
      rw [Metric.isOpen_ball.interior_eq]
      exact fun z hz ↦
        ((hγ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
    have hdf0 : HasFDerivWithinAt (fderiv ℝ γ) B (interior (Metric.ball (0 : T) δ₁)) 0 :=
      ((hγ_cd0.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt
        one_ne_zero).hasFDerivAt.hasFDerivWithinAt
    have ho := Convex.taylor_approx_two_segment (convex_ball (0 : T) δ₁) hf_in
      (Metric.mem_ball_self hδ₁) hdf0
      (v := 0) (w := w₀)
      (by simp [Metric.isOpen_ball.interior_eq, hδ₁])
      (by simpa [Metric.isOpen_ball.interior_eq] using hw₀_ball)
    have hdiag_w₀ : ‖B w₀ w₀‖ ≤ R⁻¹ * ‖w₀‖ ^ 2 := by
      refine le_of_forall_pos_lt_add fun η hη ↦ ?_
      set ε : ℝ := min 1 (η / (4 * (R⁻¹ * (‖w₀‖ + 1) ^ 2 + 1)))
      have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos hη (by positivity))
      have hε1 : ε ≤ 1 := min_le_left _ _
      have hev1 := Asymptotics.isLittleO_iff.mp ho hε_pos
      have hγ_fderiv0 : HasFDerivAt γ T.subtypeL 0 := hfderiv0 ▸
        (hγ_cd0.differentiableAt (by simp)).hasFDerivAt
      have hev2_nhds := Asymptotics.isLittleO_iff.mp
        (hasFDerivAt_iff_isLittleO.mp hγ_fderiv0) hε_pos
      have hev2 : ∀ᶠ h : ℝ in 𝓝[>] 0, ‖γ (h • w₀) - p - h • w₀.1‖ ≤ ε * ‖h • w₀‖ := by
        have htend : Tendsto (fun h : ℝ ↦ h • w₀) (𝓝[>] 0) (𝓝 0) := by
          have hcont : Continuous (fun h : ℝ ↦ h • w₀) := continuous_id.smul continuous_const
          simpa only [zero_smul] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
        filter_upwards [htend.eventually hev2_nhds] with h hh
        simpa [hγ0] using hh
      obtain ⟨h, hh_Ioo, hh1, hh2⟩ :=
        Filter.nonempty_of_mem
          (Filter.inter_mem (Ioo_mem_nhdsGT zero_lt_one) (Filter.inter_mem hev1 hev2))
      rw [Set.mem_ofPred] at hh1 hh2
      have hh_pos : 0 < h := hh_Ioo.1
      have hhw₀_ball : h • w₀ ∈ Metric.ball (0 : T) δ₁ := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hh_pos.le, hw₀_norm]
        linarith [mul_lt_mul_of_pos_right hh_Ioo.2 (half_pos hδ₁)]
      obtain ⟨hγh_M, hγh_proj⟩ := hγ_mem (h • w₀) hhw₀_ball
      have htan_eq : tangentProj M p (γ (h • w₀) - p) = h • w₀.1 := by
        have hc := congrArg (Subtype.val : T → EuclideanSpace ℝ (Fin d)) hγh_proj
        rw [coe_mongeProj_apply] at hc
        exact hc
      have hnorm_eq : γ (h • w₀) - p - h • w₀.1 = normalProj M p (γ (h • w₀) - p) := by
        calc γ (h • w₀) - p - h • w₀.1
            = (tangentProj M p (γ (h • w₀) - p) + normalProj M p (γ (h • w₀) - p)) - h • w₀.1 := by
                rw [tangentProj_add_normalProj_apply]
          _ = normalProj M p (γ (h • w₀) - p) := by rw [htan_eq, add_sub_cancel_left]
      simp only [zero_add, smul_zero, hγ0, hfderiv0, map_zero, zero_apply,
        sub_zero, T.subtypeL_apply, Real.norm_of_nonneg (sq_nonneg h)] at hh1
      rw [hnorm_eq] at hh1
      have hh2_nonneg : 0 ≤ h ^ 2 / 2 := div_nonneg (sq_nonneg h) zero_le_two
      have hh2_pos : 0 < h ^ 2 / 2 := div_pos (sq_pos_of_pos hh_pos) zero_lt_two
      have htri : ‖(h ^ 2 / 2) • B w₀ w₀‖ ≤
          ‖normalProj M p (γ (h • w₀) - p)‖ + ε * h ^ 2 := by
        have := norm_sub_rev (normalProj M p (γ (h • w₀) - p)) ((h ^ 2 / 2) • B w₀ w₀)
        have hle := norm_sub_norm_le ((h ^ 2 / 2) • B w₀ w₀) (normalProj M p (γ (h • w₀) - p))
        linarith
      rw [norm_smul, Real.norm_of_nonneg hh2_nonneg] at htri
      set nw₀ : ℝ := ‖w₀‖
      have hnw₀_nonneg : 0 ≤ nw₀ := norm_nonneg w₀
      have hγ_lip : ‖γ (h • w₀) - p‖ ≤ h * (nw₀ + ε * nw₀) := by
        have h1 : ‖γ (h • w₀) - p‖ ≤ ‖h • w₀.1‖ + ‖γ (h • w₀) - p - h • w₀.1‖ := by
          simpa using norm_add_le (h • w₀.1) (γ (h • w₀) - p - h • w₀.1)
        rw [norm_smul, Real.norm_of_nonneg hh_pos.le] at hh2 h1
        change ‖γ (h • w₀) - p‖ ≤ h * nw₀ + ‖γ (h • w₀) - p - h • w₀.1‖ at h1
        linarith [show h * nw₀ + ε * (h * nw₀) = h * (nw₀ + ε * nw₀) by ring]
      have hfed := norm_normalProj_sub_le hM hr1 hR hreach hp hγh_M
      have hfed' : ‖normalProj M p (γ (h • w₀) - p)‖ ≤
          (h ^ 2 / 2) * (R⁻¹ * (nw₀ + ε * nw₀) ^ 2) := by
        calc ‖normalProj M p (γ (h • w₀) - p)‖
            ≤ ‖γ (h • w₀) - p‖ ^ 2 / (2 * R) := hfed
          _ ≤ (h * (nw₀ + ε * nw₀)) ^ 2 / (2 * R) :=
              div_le_div_of_nonneg_right
                (sq_le_sq' (by linarith [norm_nonneg (γ (h • w₀) - p)]) hγ_lip)
                (mul_nonneg zero_le_two hR.le)
          _ = (h ^ 2 / 2) * (R⁻¹ * (nw₀ + ε * nw₀) ^ 2) := by field_simp [hR.ne']
      have hB_le : ‖B w₀ w₀‖ ≤ R⁻¹ * (nw₀ + ε * nw₀) ^ 2 + 2 * ε := by
        have hcomb : (h ^ 2 / 2) * ‖B w₀ w₀‖ ≤
            (h ^ 2 / 2) * (R⁻¹ * (nw₀ + ε * nw₀) ^ 2 + 2 * ε) := by linarith
        exact le_of_mul_le_mul_left hcomb hh2_pos
      have hexp : (nw₀ + ε * nw₀) ^ 2 - nw₀ ^ 2 ≤ ε * (3 * (nw₀ + 1) ^ 2) := by
        have hfactor : (nw₀ + ε * nw₀) ^ 2 - nw₀ ^ 2 = ε * ((2 + ε) * nw₀ ^ 2) := by ring
        have hinner : (2 + ε) * nw₀ ^ 2 ≤ 3 * (nw₀ + 1) ^ 2 := by
          have : (2 + ε) * nw₀ ^ 2 ≤ 3 * nw₀ ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg nw₀)
          have : nw₀ ^ 2 ≤ (nw₀ + 1) ^ 2 := by nlinarith
          linarith
        rw [hfactor]
        exact mul_le_mul_of_nonneg_left hinner hε_pos.le
      have hden_pos : 0 < 4 * (R⁻¹ * (nw₀ + 1) ^ 2 + 1) := by
        have : 0 ≤ R⁻¹ * (nw₀ + 1) ^ 2 := mul_nonneg (inv_nonneg.mpr hR.le) (sq_nonneg _)
        linarith
      have hε2 : ε ≤ η / (4 * (R⁻¹ * (nw₀ + 1) ^ 2 + 1)) := min_le_right _ _
      have hmul_ε := (le_div_iff₀ hden_pos).mp hε2
      have hRinv_nonneg : 0 ≤ R⁻¹ := inv_nonneg.mpr hR.le
      have hR_step := mul_le_mul_of_nonneg_left hexp hRinv_nonneg
      linarith [mul_nonneg hε_pos.le (mul_nonneg hRinv_nonneg (sq_nonneg (nw₀ + 1))), hε_pos]
    have hB_scale : B w₀ w₀ = r₀ ^ 2 • B w w := by
      simp [w₀, map_smul, smul_apply, smul_smul, sq]
    have hnorm_scale : ‖w₀‖ ^ 2 = r₀ ^ 2 * ‖w‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg hr₀_pos.le, mul_pow]
    rw [hB_scale, norm_smul, Real.norm_of_nonneg (sq_nonneg r₀), hnorm_scale]
      at hdiag_w₀
    exact le_of_mul_le_mul_left (by linarith) (sq_pos_of_pos hr₀_pos)
  have hbilin : ∀ v w : T, ‖B v w‖ ≤ R⁻¹ * ‖v‖ * ‖w‖ := by
    intro v w
    by_cases hv0 : v = 0
    · simp [hv0]
    by_cases hw0 : w = 0
    · simp [hw0]
    set u₁ : T := ‖v‖⁻¹ • v
    set u₂ : T := ‖w‖⁻¹ • w
    have hu₁ : ‖u₁‖ = 1 := norm_smul_inv_norm hv0
    have hu₂ : ‖u₂‖ = 1 := norm_smul_inv_norm hw0
    have hpol : B (u₁ + u₂) (u₁ + u₂) - B (u₁ - u₂) (u₁ - u₂) = (4 : ℝ) • B u₁ u₂ := by
      simp only [map_add, map_sub, add_apply, sub_apply]
      rw [hsymm.eq u₂ u₁]
      module
    have h4 : 4 * ‖B u₁ u₂‖ ≤ 4 * R⁻¹ := by
      calc 4 * ‖B u₁ u₂‖
          = ‖(4 : ℝ) • B u₁ u₂‖ := by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        _ = ‖B (u₁ + u₂) (u₁ + u₂) - B (u₁ - u₂) (u₁ - u₂)‖ := by rw [← hpol]
        _ ≤ ‖B (u₁ + u₂) (u₁ + u₂)‖ + ‖B (u₁ - u₂) (u₁ - u₂)‖ := norm_sub_le _ _
        _ ≤ R⁻¹ * ‖u₁ + u₂‖ ^ 2 + R⁻¹ * ‖u₁ - u₂‖ ^ 2 := add_le_add (hdiag _) (hdiag _)
        _ = R⁻¹ * (‖u₁ + u₂‖ ^ 2 + ‖u₁ - u₂‖ ^ 2) := by ring
        _ = R⁻¹ * (2 * (‖u₁‖ ^ 2 + ‖u₂‖ ^ 2)) := by rw [parallelogram_law_with_norm ℝ]
        _ = 4 * R⁻¹ := by rw [hu₁, hu₂]; ring
    have hu_le : ‖B u₁ u₂‖ ≤ R⁻¹ := by linarith
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have hvw_nonneg : 0 ≤ ‖v‖ * ‖w‖ := mul_nonneg hv_pos.le hw_pos.le
    have hvw : B v w = (‖v‖ * ‖w‖) • B u₁ u₂ := by
      simp only [u₁, u₂, map_smul, smul_apply, smul_smul]
      have hsc : ‖v‖ * ‖w‖ * (‖w‖⁻¹ * ‖v‖⁻¹) = 1 := by field_simp [hv_pos.ne', hw_pos.ne']
      rw [hsc, one_smul]
    rw [hvw, norm_smul, Real.norm_of_nonneg hvw_nonneg]
    calc (‖v‖ * ‖w‖) * ‖B u₁ u₂‖ ≤ (‖v‖ * ‖w‖) * R⁻¹ :=
          mul_le_mul_of_nonneg_left hu_le hvw_nonneg
      _ = R⁻¹ * ‖v‖ * ‖w‖ := by ring
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hR.le) fun v ↦ ?_
  exact ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (inv_nonneg.mpr hR.le) (norm_nonneg v)) (hbilin v)

/-- Continuity of the tangent-projection map $q \mapsto \mathrm{P}_{\mathrm{T}_q\mathcal{M}}$ on a
$C^r$ ($1 \le r$) embedded submanifold $\mathcal{M}$. -/
theorem continuousOn_tangentProj {d k : ℕ} {r : ℕ∞ω}
    {M : Set (EuclideanSpace ℝ (Fin d))}
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) r k M) (hr : 1 ≤ r) :
    ContinuousOn (tangentProj M) M := by
  intro p hp
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  set η : ℝ := min (ε / 2) (1 / 2)
  have hη_pos : 0 < η := lt_min (half_pos hε) (by norm_num)
  have hη_lt1 : η < 1 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨δ₀, δ₁, γ, hδ₀_pos, hδ₁_pos, hγ_cd, hγ0, hγ_ball, hγ_ret⟩ :=
    exists_local_mongeGraph hM hr hp
  let T := tangentSubspace M p
  have hfderiv0 : fderiv ℝ γ 0 = T.subtypeL :=
    fderiv_local_mongeGraph_zero hM hr hp hδ₁_pos hγ_cd hγ0
      fun z hz ↦ ⟨(hγ_ball z hz).1, (hγ_ball z hz).2.1⟩
  have hcont_dγ : ContinuousAt (fderiv ℝ γ) 0 :=
    (hγ_cd.contDiffAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ₁_pos))).continuousAt_fderiv
      (ENat.one_le_iff_ne_zero_withTop.mp hr)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousAt_iff.mp hcont_dγ η hη_pos
  refine ⟨min δ₀ (min δ₁ δ₂), lt_min hδ₀_pos (lt_min hδ₁_pos hδ₂_pos), fun q hqM hqp ↦ ?_⟩
  have hqp_norm : ‖q - p‖ < min δ₀ (min δ₁ δ₂) := by simpa [dist_eq_norm] using hqp
  set z : T := mongeProj M p q
  have hz_lt1 : ‖z‖ < δ₁ := (norm_mongeProj_le M p q).trans_lt
    (hqp_norm.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hz_ball1 : z ∈ Metric.ball (0 : T) δ₁ := by rwa [Metric.mem_ball, dist_zero_right]
  have hz_lt2 : ‖z‖ < δ₂ := (norm_mongeProj_le M p q).trans_lt
    (hqp_norm.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have hz_ball2 : z ∈ Metric.ball (0 : T) δ₂ := by rwa [Metric.mem_ball, dist_zero_right]
  have hγz : γ z = q := hγ_ret q ⟨hqM, by
    rw [Metric.mem_ball, dist_eq_norm]; exact hqp_norm.trans_le (min_le_left _ _)⟩
  have hdiff_le : ‖fderiv ℝ γ z - T.subtypeL‖ ≤ η := by
    have := hδ₂ hz_ball2
    rw [dist_eq_norm, hfderiv0] at this; exact this.le
  have hγ_diffz : DifferentiableAt ℝ γ z :=
    (hγ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hz_ball1)).differentiableAt
      (ENat.one_le_iff_ne_zero_withTop.mp hr)
  have hQ : ∀ x ∈ T, ‖((tangentSubspace M q)ᗮ).starProjection x‖ ≤ η * ‖x‖ := fun x hx ↦ by
    have hv_tan : fderiv ℝ γ z ⟨x, hx⟩ ∈ tangentSubspace M q := by
      have hbilat := isBilateralTangentSubspace_of_isEmbeddedSubmanifold hM hr hqM
      rw [← SetLike.mem_coe, ← Metric.isBilateralTangentSubspace_iff.mp hbilat]
      refine Metric.range_fderiv_subset_posTangentConeAt hγ_diffz.hasFDerivAt hγz ?_ ⟨⟨x, hx⟩, rfl⟩
      filter_upwards [Metric.isOpen_ball.mem_nhds hz_ball1] with u hu
      exact (hγ_ball u hu).1
    have hkill : ((tangentSubspace M q)ᗮ).starProjection (fderiv ℝ γ z ⟨x, hx⟩) = 0 := by
      rw [Submodule.starProjection_orthogonal_val,
        Submodule.starProjection_eq_self_iff.mpr hv_tan, sub_self]
    calc ‖((tangentSubspace M q)ᗮ).starProjection x‖
        = ‖((tangentSubspace M q)ᗮ).starProjection (x - fderiv ℝ γ z ⟨x, hx⟩)‖ := by
            rw [map_sub, hkill, sub_zero]
      _ ≤ ‖x - fderiv ℝ γ z ⟨x, hx⟩‖ := Submodule.norm_starProjection_apply_le _ _
      _ = ‖(fderiv ℝ γ z - T.subtypeL) ⟨x, hx⟩‖ := by
            rw [norm_sub_rev, sub_apply, Submodule.subtypeL_apply]
      _ ≤ ‖fderiv ℝ γ z - T.subtypeL‖ * ‖(⟨x, hx⟩ : T)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ η * ‖x‖ := mul_le_mul_of_nonneg_right hdiff_le (norm_nonneg x)
  have hdim : Module.finrank ℝ T = Module.finrank ℝ (tangentSubspace M q) := by
    have h1 := hM.finrank_submanifoldTangentSubspace hr hp
    have h2 := hM.finrank_submanifoldTangentSubspace hr hqM
    rw [← tangentSubspace_def] at h1 h2; exact h1.trans h2.symm
  have hle := starProjection_sub_starProjection_le hdim hη_pos.le hη_lt1 hQ
  rw [dist_eq_norm, norm_sub_rev, tangentProj_def, tangentProj_def]
  exact hle.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε))

/-- Quantitative local Lipschitz rate $\|\mathrm{P}_{\mathrm{T}_p\mathcal{M}} -
\mathrm{P}_{\mathrm{T}_q\mathcal{M}}\| \le \frac{101}{100} R^{-1} \|q - p\|$ around any point
$p \in \mathcal{M}$ of a $C^2$ embedded submanifold with reach at least $R > 0$. -/
theorem exists_angle_rate_at {d k : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin d))}
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 2 k M)
    {R : ℝ} (hR : 0 < R) (hreach : ENNReal.ofReal R ≤ Metric.federerReachEdist M)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ M) :
    ∃ δ > 0, ∀ q ∈ M ∩ Metric.ball p δ,
      ‖tangentProj M p - tangentProj M q‖ ≤ (101 / 100 : ℝ) * R⁻¹ * ‖q - p‖ := by
  have hr1 : (1 : ℕ∞ω) ≤ 2 := by norm_num
  obtain ⟨δ₀, δ₁, γ, hδ₀_pos, hδ₁_pos, hγ_cd, hγ0, hγ_ball, hγ_ret⟩ :=
    exists_local_mongeGraph hM hr1 hp
  let T := tangentSubspace M p
  have hfderiv0 : fderiv ℝ γ 0 = T.subtypeL :=
    fderiv_local_mongeGraph_zero hM hr1 hp hδ₁_pos hγ_cd hγ0
      fun z hz ↦ ⟨(hγ_ball z hz).1, (hγ_ball z hz).2.1⟩
  have hd2_0 : ‖fderiv ℝ (fderiv ℝ γ) 0‖ ≤ R⁻¹ :=
    norm_secondFDeriv_local_mongeGraph_zero hM hR hreach hp hδ₁_pos hγ_cd hγ0
      fun z hz ↦ ⟨(hγ_ball z hz).1, (hγ_ball z hz).2.1⟩
  have hcont_d2 : ContinuousAt (fun z : T ↦ ‖fderiv ℝ (fderiv ℝ γ) z‖) 0 := by
    have hcd0 : ContDiffAt ℝ 2 γ 0 :=
      hγ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ₁_pos))
    exact ((hcd0.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).continuousAt_fderiv
      one_ne_zero).norm
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousAt_iff.mp hcont_d2 ((1 / 100 : ℝ) * R⁻¹)
    (by positivity)
  set δ : ℝ := min (min δ₀ (min δ₁ δ₂)) ((1 / 2 : ℝ) * R)
  have hδ_pos : 0 < δ := lt_min (lt_min hδ₀_pos (lt_min hδ₁_pos hδ₂_pos)) (by positivity)
  refine ⟨δ, hδ_pos, fun q ⟨hqM, hq_ball⟩ ↦ ?_⟩
  have hqp : ‖q - p‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hq_ball
  set z : T := mongeProj M p q
  have hz_le : ‖z‖ ≤ ‖q - p‖ := norm_mongeProj_le M p q
  have hz1 : ‖z‖ < δ₁ := hz_le.trans_lt
    (hqp.trans_le (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)))
  have hz_ball1 : z ∈ Metric.ball (0 : T) δ₁ := by rwa [Metric.mem_ball, dist_zero_right]
  have hz2 : ‖z‖ < δ₂ := hz_le.trans_lt
    (hqp.trans_le (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)))
  have hz_ball2 : z ∈ Metric.ball (0 : T) δ₂ := by rwa [Metric.mem_ball, dist_zero_right]
  have hγz : γ z = q := hγ_ret q ⟨hqM, by
    rw [Metric.mem_ball, dist_eq_norm]
    exact hqp.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hseg_d2 : ∀ u ∈ segment ℝ (0 : T) z,
      ‖fderiv ℝ (fderiv ℝ γ) u‖ ≤ (101 / 100 : ℝ) * R⁻¹ := by
    intro u hu
    have hu_in := (convex_ball (0 : T) δ₂).segment_subset (Metric.mem_ball_self hδ₂_pos) hz_ball2 hu
    have hd := hδ₂ hu_in
    rw [Real.dist_eq] at hd
    linarith [abs_lt.mp hd, hd2_0]
  have hdf_diff : ∀ u ∈ segment ℝ (0 : T) z, DifferentiableAt ℝ (fderiv ℝ γ) u := fun u hu ↦ by
    have hu_in := (convex_ball (0 : T) δ₁).segment_subset (Metric.mem_ball_self hδ₁_pos) hz_ball1 hu
    exact ((hγ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hu_in)).fderiv_right
      (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt one_ne_zero
  have hmv := (convex_segment (0 : T) z).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fderiv ℝ γ) (fun u hu ↦ (hdf_diff u hu).hasFDerivAt.hasFDerivWithinAt)
    hseg_d2 (left_mem_segment ℝ 0 z) (right_mem_segment ℝ 0 z)
  rw [hfderiv0, sub_zero] at hmv
  set ε : ℝ := (101 / 100 : ℝ) * R⁻¹ * ‖q - p‖
  have hε0 : 0 ≤ ε := by positivity
  have hε1 : ε < 1 := by
    have hqp_R : ‖q - p‖ < (1 / 2 : ℝ) * R := hqp.trans_le (min_le_right _ _)
    have : R⁻¹ * ‖q - p‖ < 1 / 2 := by
      calc R⁻¹ * ‖q - p‖ < R⁻¹ * ((1 / 2 : ℝ) * R) :=
            mul_lt_mul_of_pos_left hqp_R (inv_pos.mpr hR)
        _ = 1 / 2 := by field_simp [hR.ne']
    dsimp [ε]; linarith
  have hdiff_le : ‖fderiv ℝ γ z - T.subtypeL‖ ≤ ε :=
    hmv.trans (mul_le_mul_of_nonneg_left hz_le (by positivity))
  have hγ_diffz : DifferentiableAt ℝ γ z :=
    (hγ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hz_ball1)).differentiableAt (by simp)
  have hQ : ∀ x ∈ T, ‖((tangentSubspace M q)ᗮ).starProjection x‖ ≤ ε * ‖x‖ := fun x hx ↦ by
    have hv_tan : fderiv ℝ γ z ⟨x, hx⟩ ∈ tangentSubspace M q := by
      have hbilat := isBilateralTangentSubspace_of_isEmbeddedSubmanifold hM hr1 hqM
      rw [← SetLike.mem_coe, ← Metric.isBilateralTangentSubspace_iff.mp hbilat]
      refine Metric.range_fderiv_subset_posTangentConeAt hγ_diffz.hasFDerivAt hγz ?_ ⟨⟨x, hx⟩, rfl⟩
      filter_upwards [Metric.isOpen_ball.mem_nhds hz_ball1] with u hu
      exact (hγ_ball u hu).1
    have hkill : ((tangentSubspace M q)ᗮ).starProjection (fderiv ℝ γ z ⟨x, hx⟩) = 0 := by
      rw [Submodule.starProjection_orthogonal_val,
        Submodule.starProjection_eq_self_iff.mpr hv_tan, sub_self]
    calc ‖((tangentSubspace M q)ᗮ).starProjection x‖
        = ‖((tangentSubspace M q)ᗮ).starProjection (x - fderiv ℝ γ z ⟨x, hx⟩)‖ := by
            rw [map_sub, hkill, sub_zero]
      _ ≤ ‖x - fderiv ℝ γ z ⟨x, hx⟩‖ := Submodule.norm_starProjection_apply_le _ _
      _ = ‖(fderiv ℝ γ z - T.subtypeL) ⟨x, hx⟩‖ := by
            rw [norm_sub_rev, sub_apply, Submodule.subtypeL_apply]
      _ ≤ ‖fderiv ℝ γ z - T.subtypeL‖ * ‖(⟨x, hx⟩ : T)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ε * ‖x‖ := mul_le_mul_of_nonneg_right hdiff_le (norm_nonneg x)
  have hdim : Module.finrank ℝ T = Module.finrank ℝ (tangentSubspace M q) := by
    have h1 := hM.finrank_submanifoldTangentSubspace hr1 hp
    have h2 := hM.finrank_submanifoldTangentSubspace hr1 hqM
    rw [← tangentSubspace_def] at h1 h2; exact h1.trans h2.symm
  rw [tangentProj_def, tangentProj_def]
  exact starProjection_sub_starProjection_le hdim hε0 hε1 hQ

/-- Local fiber uniqueness of `mongeProj M p` on $\mathcal{M} \cap \overline{B}_{2R/5}(p)$ whenever
one fiber point has tangent-projection operator norm distance at most $5/12$ from
$\mathrm{P}_{\mathrm{T}_p\mathcal{M}}$. -/
theorem eq_of_mongeProj_eq_of_angle {d k : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin d))}
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 2 k M)
    {R : ℝ} (hR : 0 < R) (hreach : ENNReal.ofReal R ≤ Metric.federerReachEdist M)
    {p q₁ q₂ : EuclideanSpace ℝ (Fin d)} (hq₁ : q₁ ∈ M ∩ Metric.closedBall p (2 * R / 5))
    (hq₂ : q₂ ∈ M ∩ Metric.closedBall p (2 * R / 5))
    (hangle : ‖tangentProj M p - tangentProj M q₁‖ ≤ 5 / 12)
    (hproj : mongeProj M p q₁ = mongeProj M p q₂) : q₁ = q₂ := by
  have hr1 : (1 : ℕ∞ω) ≤ 2 := by norm_num
  set w := q₂ - q₁
  have hw_Tp : tangentProj M p w = 0 := by
    have hc := congrArg (Subtype.val : tangentSubspace M p → EuclideanSpace ℝ (Fin d)) hproj
    rw [coe_mongeProj_apply, coe_mongeProj_apply, map_sub, map_sub, sub_left_inj] at hc
    dsimp [w]
    rw [map_sub, hc, sub_self]
  have hw_Tq₁ : ‖tangentProj M q₁ w‖ ≤ (5 / 12 : ℝ) * ‖w‖ := by
    have heq : tangentProj M q₁ w = -(tangentProj M p - tangentProj M q₁) w := by
      rw [sub_apply, hw_Tp, zero_sub, neg_neg]
    rw [heq, norm_neg]
    exact (ContinuousLinearMap.le_opNorm _ w).trans
      (mul_le_mul_of_nonneg_right hangle (norm_nonneg w))
  have hpyth : ‖w‖ ^ 2 = ‖tangentProj M q₁ w‖ ^ 2 + ‖normalProj M q₁ w‖ ^ 2 := by
    nth_rw 1 [← tangentProj_add_normalProj_apply M q₁ w]
    have horth : ⟪tangentProj M q₁ w, normalProj M q₁ w⟫ = 0 := by
      rw [real_inner_comm, tangentProj_def, normalProj_def, normalSubspace_def]
      exact (Submodule.mem_orthogonal' _ _).mp (Submodule.starProjection_apply_mem _ w) _
        (Submodule.starProjection_apply_mem _ w)
    rw [norm_add_sq_real, horth, mul_zero, add_zero]
  have hnorm_low : (119 / 144 : ℝ) * ‖w‖ ^ 2 ≤ ‖normalProj M q₁ w‖ ^ 2 := by
    have hsq : ‖tangentProj M q₁ w‖ ^ 2 ≤ ((5 / 12 : ℝ) * ‖w‖) ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (tangentProj M q₁ w), norm_nonneg w]) hw_Tq₁
    linarith [show ((5 / 12 : ℝ) * ‖w‖) ^ 2 = (25 / 144 : ℝ) * ‖w‖ ^ 2 by ring]
  have hw_le : ‖w‖ ≤ 4 * R / 5 := by
    have h1 : ‖q₁ - p‖ ≤ 2 * R / 5 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hq₁.2
    have h2 : ‖q₂ - p‖ ≤ 2 * R / 5 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hq₂.2
    calc ‖q₂ - q₁‖ = ‖(q₂ - p) - (q₁ - p)‖ := by congr 1; abel
      _ ≤ ‖q₂ - p‖ + ‖q₁ - p‖ := norm_sub_le _ _
      _ ≤ 4 * R / 5 := by linarith
  have hfed := norm_normalProj_sub_le hM hr1 hR hreach hq₁.1 hq₂.1
  have hnorm_up : ‖normalProj M q₁ w‖ ≤ (2 / 5 : ℝ) * ‖w‖ := by
    calc ‖normalProj M q₁ w‖ ≤ ‖w‖ ^ 2 / (2 * R) := hfed
      _ = (‖w‖ / (2 * R)) * ‖w‖ := by ring
      _ ≤ ((4 * R / 5) / (2 * R)) * ‖w‖ := by gcongr
      _ = (2 / 5 : ℝ) * ‖w‖ := by field_simp [hR.ne']; ring
  have hnorm_up_sq : ‖normalProj M q₁ w‖ ^ 2 ≤ (4 / 25 : ℝ) * ‖w‖ ^ 2 := by
    have := mul_self_le_mul_self (norm_nonneg _) hnorm_up
    nlinarith
  have hw0 : ‖w‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖w‖]
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hw0))).symm

/-! ### 3. Tubular Separation Bounds -/

/-- When $0 \le \tau$ and $\mathrm{ENNReal.ofReal}\,\tau <
\mathrm{reach}_{\mathrm{e}}(\mathcal{M})$ with $\eta > 0$, the tubular separation constant
$\frac{1}{2}\frac{1 - \tau \cdot \mathrm{invReach}(\mathcal{M})}{1 + \tau \cdot
\mathrm{invReach}(\mathcal{M})}\eta^2$ is strictly positive. -/
theorem tubeDistance_bound_pos {d : ℕ} {M : Set (EuclideanSpace ℝ (Fin d))} {τ η : ℝ}
    (hτ_nonneg : 0 ≤ τ) (hτ_lt : ENNReal.ofReal τ < Metric.federerReachEdist M) (hη : 0 < η) :
    0 < (1 / 2 : ℝ) * ((1 - τ * invReach M) / (1 + τ * invReach M)) * η ^ 2 := by
  have hlt1 : τ * invReach M < 1 := mul_invReach_lt_one hτ_nonneg hτ_lt
  have hnonneg : 0 ≤ τ * invReach M := mul_nonneg hτ_nonneg (invReach_nonneg M)
  have hnum : 0 < 1 - τ * invReach M := sub_pos.mpr hlt1
  have hden : 0 < 1 + τ * invReach M := by linarith
  positivity

/-- When $\mathrm{reach}_{\mathrm{e}}(\mathcal{M}) \ne \infty$ and
$0 < \mathrm{reach}_{\mathrm{e}}(\mathcal{M})$, the reciprocal-reach ratio
$\frac{1 - \tau \cdot \mathrm{invReach}(\mathcal{M})}{1 + \tau \cdot
\mathrm{invReach}(\mathcal{M})}$ equals $\frac{\tau_{\mathcal{M}} - \tau}{\tau_{\mathcal{M}} +
\tau}$. -/
theorem one_sub_mul_invReach_div_eq {d : ℕ} {M : Set (EuclideanSpace ℝ (Fin d))} (τ : ℝ)
    (hpos : 0 < Metric.federerReachEdist M) (htop : Metric.federerReachEdist M ≠ ⊤) :
    (1 - τ * invReach M) / (1 + τ * invReach M) =
      (Metric.federerReach M - τ) / (Metric.federerReach M + τ) := by
  have hR_pos : 0 < Metric.federerReach M := by
    rw [Metric.federerReach_def]; exact ENNReal.toReal_pos hpos.ne' htop
  rw [invReach_eq_inv_federerReach]
  field_simp [hR_pos.ne']

/-- Pointwise tubular separation bound: for nonempty closed $\mathcal{M} \subseteq \mathbb{R}^d$,
$0 < \tau < \tau_{\mathcal{M}}$, $\eta > 0$, $x \in \mathcal{T}(\tau)$, and $q \in \mathcal{M}
\setminus B_\eta(\pi(x))$,
$$\frac{1}{2}\|x - q\|^2 - \frac{1}{2}\|x - \pi(x)\|^2 \ge
\frac{1}{2}\frac{1 - \tau \cdot \mathrm{invReach}(\mathcal{M})}{1 + \tau \cdot
\mathrm{invReach}(\mathcal{M})}\eta^2.$$ -/
theorem tubeDistance_pointwise {d : ℕ} {M : Set (EuclideanSpace ℝ (Fin d))}
    (hM_ne : M.Nonempty) (hM_closed : IsClosed M) {τ η : ℝ} (hτ : 0 < τ)
    (hτ_lt : ENNReal.ofReal τ < Metric.federerReachEdist M) (hη : 0 < η)
    {x q : EuclideanSpace ℝ (Fin d)} (hx : x ∈ tubularNhbd M τ)
    (hq : q ∈ M \ Metric.ball (Metric.nearestPointProj M x) η) :
    (1 / 2 : ℝ) * ((1 - τ * invReach M) / (1 + τ * invReach M)) * η ^ 2 ≤
      (1 / 2 : ℝ) * ‖x - q‖ ^ 2 - (1 / 2 : ℝ) * ‖x - Metric.nearestPointProj M x‖ ^ 2 := by
  set p := Metric.nearestPointProj M x
  have hx_unp : x ∈ Metric.unpSet M :=
    tubularNhbd_subset_unpSet hM_ne hM_closed hτ_lt.le hx
  have hp_proj : p ∈ Metric.metricProjSet M x :=
    Metric.nearestPointProj_mem_metricProjSet_of_mem_unpSet hx_unp
  have hpM : p ∈ M := Metric.metricProjSet_subset M x hp_proj
  have hxp_lt : ‖x - p‖ < τ := by
    rw [← dist_eq_norm, Metric.dist_nearestPointProj_of_mem_unpSet hx_unp]
    exact (mem_tubularNhbd_iff_infDist_lt hM_ne).mp hx
  obtain ⟨hqM, hq_not_ball⟩ := hq
  have hpq_ge : η ≤ ‖p - q‖ := by
    rw [Metric.mem_ball, dist_comm, dist_eq_norm, not_lt] at hq_not_ball
    exact hq_not_ball
  have hpq_sq : η ^ 2 ≤ ‖p - q‖ ^ 2 := by gcongr
  rcases eq_or_ne (Metric.federerReachEdist M) ⊤ with htop | htop
  · rw [invReach_of_eq_top htop]
    simp only [mul_zero, sub_zero, add_zero, div_one, mul_one]
    have hcone : x - p ∈ Metric.federerNormalCone M p :=
      Metric.sub_mem_federerNormalCone_of_mem_metricProjSet hp_proj
    have hinner_nonpos : ⟪x - p, q - p⟫ ≤ 0 := by
      by_contra! hpos
      set R : ℝ := (‖x - p‖ * ‖q - p‖ ^ 2) / ⟪x - p, q - p⟫ + 1
      have hR_pos : 0 < R := add_pos_of_nonneg_of_pos
        (div_nonneg (mul_nonneg (norm_nonneg _) (sq_nonneg _)) hpos.le) zero_lt_one
      have hfed := (Metric.ofReal_le_federerReachEdist_iff_inner_le hR_pos).mp
        (htop ▸ le_top) p hpM q hqM (x - p) hcone
      have hmul := mul_le_mul_of_nonneg_left hfed hR_pos.le
      rw [show R * ((‖x - p‖ / R) * ‖q - p‖ ^ 2) = ‖x - p‖ * ‖q - p‖ ^ 2 by
        field_simp [hR_pos.ne']] at hmul
      have hR_gt : ‖x - p‖ * ‖q - p‖ ^ 2 < R * ⟪x - p, q - p⟫ := by
        have h1 : (‖x - p‖ * ‖q - p‖ ^ 2) / ⟪x - p, q - p⟫ < R := by dsimp [R]; linarith
        exact (div_lt_iff₀ hpos).mp h1
      nlinarith
    have hexp : ‖x - q‖ ^ 2 = ‖x - p‖ ^ 2 - 2 * ⟪x - p, q - p⟫ + ‖p - q‖ ^ 2 := by
      rw [show x - q = (x - p) - (q - p) by abel, norm_sub_sq_real, norm_sub_rev p q]
    nlinarith
  · have hpos_edist : 0 < Metric.federerReachEdist M :=
      (bot_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal τ).trans_lt hτ_lt
    rw [one_sub_mul_invReach_div_eq τ hpos_edist htop]
    set R := Metric.federerReach M
    have hR_reach : ENNReal.ofReal R ≤ Metric.federerReachEdist M :=
      (Metric.ofReal_federerReach htop).le
    have hτ_lt_R : τ < R := by
      have h1 := (ENNReal.ofReal_lt_iff_lt_toReal hτ.le htop).mp hτ_lt
      rwa [← Metric.federerReach_def] at h1
    have hR_pos : 0 < R := hτ.trans hτ_lt_R
    have hfrac_le_one : (R - τ) / (R + τ) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    by_cases hxp0 : x = p
    · rw [hxp0, sub_self, norm_zero]
      nlinarith [mul_le_mul_of_nonneg_right hfrac_le_one (sq_nonneg η)]
    · have hxp_pos : 0 < ‖x - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxp0)
      set τ' : ℝ := (τ + R) / 2
      have hτ'_pos : 0 < τ' := by dsimp [τ']; linarith
      have hτ_lt_τ' : τ < τ' := by dsimp [τ']; linarith
      have hτ'_lt_R : τ' < R := by dsimp [τ']; linarith
      set nHat : EuclideanSpace ℝ (Fin d) := ‖x - p‖⁻¹ • (x - p)
      have hnHat_norm : ‖nHat‖ = 1 := norm_smul_inv_norm (sub_ne_zero.mpr hxp0)
      have hv_cone : τ' • nHat ∈ Metric.federerNormalCone M p := by
        have hxp_cone : x - p ∈ Metric.federerNormalCone M p :=
          Metric.sub_mem_federerNormalCone_of_mem_metricProjSet hp_proj
        rw [Metric.federerNormalCone_def] at hxp_cone ⊢
        exact Metric.smul_mem_polarCone hτ'_pos.le
          (Metric.smul_mem_polarCone (inv_nonneg.mpr hxp_pos.le) hxp_cone)
      have hv_norm : ‖τ' • nHat‖ = τ' := by
        rw [norm_smul, Real.norm_of_nonneg hτ'_pos.le, hnHat_norm, mul_one]
      set y : EuclideanSpace ℝ (Fin d) := p + τ' • nHat
      have hy_proj : Metric.metricProjSet M y = {p} :=
        Metric.metricProjSet_add_eq_singleton_of_le_federerReachEdist hR_pos hR_reach hpM
          hv_cone (by rw [hv_norm]; exact hτ'_lt_R)
      have hyp_mem : p ∈ Metric.metricProjSet M y := hy_proj ▸ mem_singleton p
      have hyp_norm : ‖y - p‖ = τ' := by simp [y, hv_norm]
      have hyq_ge : ‖y - p‖ ≤ ‖y - q‖ := (Metric.mem_metricProjSet_iff_norm.mp hyp_mem).2 q hqM
      have hyq_sq_ge : ‖y - p‖ ^ 2 ≤ ‖y - q‖ ^ 2 := by gcongr
      have hinner_pq_yq : ‖p - q‖ ^ 2 ≤ 2 * ⟪p - q, y - q⟫ := by
        have hexp : ‖y - p‖ ^ 2 = ‖y - q‖ ^ 2 - 2 * ⟪y - q, p - q⟫ + ‖p - q‖ ^ 2 := by
          rw [show y - p = (y - q) - (p - q) by abel, norm_sub_sq_real]
        rw [real_inner_comm]; linarith
      set t : ℝ := ‖x - p‖ / τ'
      have ht_pos : 0 < t := div_pos hxp_pos hτ'_pos
      have ht_lt_ratio : t < τ / τ' := (div_lt_div_iff_of_pos_right hτ'_pos).mpr hxp_lt
      have ht_lt_one : t < 1 := ht_lt_ratio.trans ((div_lt_one hτ'_pos).mpr hτ_lt_τ')
      have hx_combo : x - q = t • (y - q) + (1 - t) • (p - q) := by
        have hty : t • (y - p) = x - p := by
          simp only [t, y, add_sub_cancel_left, nHat, smul_smul]
          have hscalar : ‖x - p‖ / τ' * (τ' * ‖x - p‖⁻¹) = 1 := by
            field_simp [hτ'_pos.ne', hxp_pos.ne']
          rw [hscalar, one_smul]
        calc x - q = t • (y - p) + (p - q) := by rw [hty]; abel
          _ = t • (y - q) + (1 - t) • (p - q) := by module
      have hxp_sq : ‖x - p‖ ^ 2 = t ^ 2 * ‖y - p‖ ^ 2 := by
        rw [hyp_norm]; dsimp [t]; field_simp [hτ'_pos.ne']
      have hstep1 : (1 - t) ^ 2 * ‖p - q‖ ^ 2 + 2 * t * (1 - t) * ⟪p - q, y - q⟫ ≤
          ‖x - q‖ ^ 2 - ‖x - p‖ ^ 2 := by
        have hexp : ‖x - q‖ ^ 2 = t ^ 2 * ‖y - q‖ ^ 2 +
            2 * t * (1 - t) * ⟪p - q, y - q⟫ + (1 - t) ^ 2 * ‖p - q‖ ^ 2 := by
          rw [hx_combo, norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ht_pos.le,
            Real.norm_of_nonneg (sub_pos.mpr ht_lt_one).le, real_inner_smul_left,
            real_inner_smul_right, real_inner_comm (y - q) (p - q)]; ring
        rw [hexp, hxp_sq]; nlinarith [sq_nonneg t]
      have hstep2 : (1 - t) * ‖p - q‖ ^ 2 ≤ ‖x - q‖ ^ 2 - ‖x - p‖ ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left hinner_pq_yq
          (mul_nonneg ht_pos.le (sub_pos.mpr ht_lt_one).le)
        nlinarith
      have h1mt : (R - τ) / (R + τ) ≤ 1 - t := by
        have hratio : 1 - τ / τ' = (R - τ) / (R + τ) := by
          dsimp [τ']; field_simp [(by linarith : τ + R ≠ 0)]; ring
        linarith
      have hstep3 : ((R - τ) / (R + τ)) * η ^ 2 ≤ (1 - t) * ‖p - q‖ ^ 2 :=
        mul_le_mul h1mt hpq_sq (sq_nonneg η) (sub_pos.mpr ht_lt_one).le
      linarith

/-- Infimum-distance tubular separation bound at $x \in \mathcal{T}(\tau)$ whenever
$\mathcal{M} \setminus B_\eta(\pi(x))$ is nonempty. -/
theorem tubeDistance_infDist_ge {d : ℕ} {M : Set (EuclideanSpace ℝ (Fin d))}
    (hM_ne : M.Nonempty) (hM_closed : IsClosed M) {τ η : ℝ} (hτ : 0 < τ)
    (hτ_lt : ENNReal.ofReal τ < Metric.federerReachEdist M) (hη : 0 < η)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ tubularNhbd M τ)
    (hcompl_ne : (M \ Metric.ball (Metric.nearestPointProj M x) η).Nonempty) :
    (1 / 2 : ℝ) * ((1 - τ * invReach M) / (1 + τ * invReach M)) * η ^ 2 ≤
      (1 / 2 : ℝ) * Metric.infDist x (M \ Metric.ball (Metric.nearestPointProj M x) η) ^ 2 -
        sqDist M x := by
  set S := M \ Metric.ball (Metric.nearestPointProj M x) η
  have hS_closed : IsClosed S := hM_closed.sdiff Metric.isOpen_ball
  obtain ⟨q, hqS, hxq⟩ := hS_closed.exists_infDist_eq_dist hcompl_ne x
  have hx_unp : x ∈ Metric.unpSet M := tubularNhbd_subset_unpSet hM_ne hM_closed hτ_lt.le hx
  have hxp : ‖x - Metric.nearestPointProj M x‖ = Metric.infDist x M :=
    dist_eq_norm x _ ▸ Metric.dist_nearestPointProj_of_mem_unpSet hx_unp
  rw [sqDist_def, hxq, dist_eq_norm, ← hxp]
  exact tubeDistance_pointwise hM_ne hM_closed hτ hτ_lt hη hx hqS

/-- Uniform tubular infimum separation bound over $x \in \mathcal{T}(\tau)$ when $0 < \tau <
\tau_{\mathcal{M}}$, $\eta > 0$, and $\mathcal{M} \setminus B_\eta(p) \ne \emptyset$ for every
$p \in \mathcal{M}$. -/
theorem tubeDistance_sInf_ge {d : ℕ} {M : Set (EuclideanSpace ℝ (Fin d))}
    (hM_ne : M.Nonempty) (hM_closed : IsClosed M) {τ η : ℝ} (hτ : 0 < τ)
    (hτ_lt : ENNReal.ofReal τ < Metric.federerReachEdist M) (hη : 0 < η)
    (hη_ne : ∀ p ∈ M, (M \ Metric.ball p η).Nonempty) :
    (1 / 2 : ℝ) * ((1 - τ * invReach M) / (1 + τ * invReach M)) * η ^ 2 ≤
      ⨅ x : tubularNhbd M τ,
        ((1 / 2 : ℝ) *
            Metric.infDist x.1 (M \ Metric.ball (Metric.nearestPointProj M x.1) η) ^ 2 -
          sqDist M x.1) := by
  have ⟨p₀, hp₀⟩ := hM_ne
  have : Nonempty (tubularNhbd M τ) := ⟨⟨p₀, self_subset_tubularNhbd M hτ hp₀⟩⟩
  refine le_ciInf fun x ↦ tubeDistance_infDist_ge hM_ne hM_closed hτ hτ_lt hη x.2 (hη_ne _ ?_)
  exact nearestPointProj_mem_of_mem_tubularNhbd hM_ne hM_closed hτ_lt.le x.2

end

end Papers.arxiv_2509_23357
