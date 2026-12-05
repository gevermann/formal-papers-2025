module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anand Chavan, "Rigidity of Kobayashi
   isometries of a class of 2-dimensional Lempert manifolds", arXiv:2509.05480,
   https://arxiv.org/abs/2509.05480, DOI: https://doi.org/10.1007/s00013-026-02259-6. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_05480.WirtingerDichotomy
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure

import TauCeti.Analysis.Complex.Wirtinger.Holomorphic
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars

/-!
# Local-to-Global C¹ Radó–Wirtinger Dichotomy on Complex Manifolds

This module formalizes under standard Lean axioms the connected complex-manifold local-to-global
`C¹` holomorphic/antiholomorphic dichotomy from `arXiv:2509.05480`, transporting the coordinate
Radó–Wirtinger dichotomy of `Papers.arxiv_2509_05480.WirtingerDichotomy` across holomorphic
charts and propagating holomorphicity via a clopenness argument on `M`.

## Main declarations

* `Papers.arxiv_2509_05480.mdifferentiable_or_isPseudoholomorphic_neg_of_contMDiff_one`:
  almost-complex local-to-global dichotomy for `C¹` maps between complex manifolds with
  preconnected finite-dimensional domain `M`.
* `Papers.arxiv_2509_05480.mdifferentiable_or_mfderiv_antilinear_of_contMDiff_one`:
  differential-linearity form of the global dichotomy, concluding that either `F` is holomorphic
  on `M` (`MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E') F`) or `mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') F p` is
  conjugate-`ℂ`-linear at every `p : M`.

## Source correspondence

In `main.tex` (`arXiv:2509.05480`):

* Section 3 (manifold gluing of `\label{lemma:C}` and `\label{lemma:C^n}`, lines 283 and
  319–331): `mdifferentiable_or_isPseudoholomorphic_neg_of_contMDiff_one`,
  `mdifferentiable_or_mfderiv_antilinear_of_contMDiff_one`.

## Formalization Notes

None.
-/

public section

open Complex Filter Metric Set TauCeti TauCeti.SmoothAlmostComplexStructure
open scoped ComplexConjugate ContDiff Manifold TauCeti.ComplexManifold Topology

namespace Papers.arxiv_2509_05480

/-! ### Complex-manifold local-to-global dichotomy -/

section Manifold

/-- On self-modelled complex normed spaces `(E, E')`, pseudoholomorphicity of a
real-differentiable map `f : E → E'` for `(ofComplexManifold E E, ofComplexManifold E' E')` is
equivalent to `TauCeti.conjWirtingerDeriv f z = 0`. -/
private lemma isPseudoholomorphicAt_model_iff_conjWirtingerDeriv_eq_zero
    {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] {f : E → E'} {z : E}
    (hf : DifferentiableAt ℝ f z) :
    IsPseudoholomorphicAt (ofComplexManifold E E) (ofComplexManifold E' E') f z ↔
      TauCeti.conjWirtingerDeriv f z = 0 := by
  rw [isPseudoholomorphicAt_ofComplexManifold_iff, mdifferentiableAt_iff_differentiableAt,
    differentiableAt_iff_conjWirtingerDeriv_eq_zero hf]

/-- On self-modelled complex normed spaces `(E, E')`, anti-pseudoholomorphicity of a
real-differentiable map `f : E → E'` for `(ofComplexManifold E E, -ofComplexManifold E' E')` is
equivalent to `TauCeti.wirtingerDeriv f z = 0`. -/
private lemma isPseudoholomorphicAt_neg_model_iff_wirtingerDeriv_eq_zero
    {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] {f : E → E'} {z : E}
    (hf : DifferentiableAt ℝ f z) :
    IsPseudoholomorphicAt (ofComplexManifold E E) (-ofComplexManifold E' E') f z ↔
      TauCeti.wirtingerDeriv f z = 0 := by
  rw [isPseudoholomorphicAt_iff_mfderiv, mdifferentiableAt_iff_differentiableAt,
    wirtingerDeriv_eq_zero_iff_fderiv_conj_smul]
  have hsmul :
      (∀ (c : ℂ) (v : E), fderiv ℝ f z (c • v) = conj c • fderiv ℝ f z v) ↔
        ∀ v : E, fderiv ℝ f z (I • v) = -(I • fderiv ℝ f z v) :=
    map_complex_conj_smul_iff_map_I_smul (fderiv ℝ f z).toLinearMap
  rw [hsmul]
  refine ⟨fun h v ↦ ?_, fun h ↦ ⟨hf, fun v ↦ ?_⟩⟩
  · have hw := h.2 ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)
    have hL :
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f z)
            ((ofComplexManifold E E) z ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)) =
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f z)).symm (fderiv ℝ f z (I • v)) := by
      have hJ : (ofComplexManifold E E) z ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v) =
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (I • v) :=
        ofComplexManifold_apply (E := E) z ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)
      rw [hJ, mfderiv_eq_fderiv]
      rfl
    have hR : ((-ofComplexManifold E' E') (f z))
        ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f z)
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)) =
        -(NormedSpace.fromTangentSpace (𝕜 := ℝ) (f z)).symm (I • fderiv ℝ f z v) := by
      rw [SmoothAlmostComplexStructure.neg_apply]
      have hJ' := ofComplexManifold_apply (E := E') (f z)
        ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f z) ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v))
      rw [mfderiv_eq_fderiv] at hJ' ⊢
      exact congrArg Neg.neg hJ'
    rw [hL, hR] at hw
    have hw' := congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f z)) hw
    rwa [map_neg, ContinuousLinearEquiv.apply_symm_apply] at hw'
  · have hv := h (NormedSpace.fromTangentSpace (𝕜 := ℝ) z v)
    have hJ1 : (ofComplexManifold E E) z v =
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm
          (I • NormedSpace.fromTangentSpace (𝕜 := ℝ) z v) :=
      ofComplexManifold_apply (E := E) z v
    have hJ2 : ((-ofComplexManifold E' E') (f z)) ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f z) v) =
        -(NormedSpace.fromTangentSpace (𝕜 := ℝ) (f z)).symm
          (I • fderiv ℝ f z (NormedSpace.fromTangentSpace (𝕜 := ℝ) z v)) := by
      rw [SmoothAlmostComplexStructure.neg_apply]
      have hJ' := ofComplexManifold_apply (E := E') (f z) ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f z) v)
      rw [mfderiv_eq_fderiv] at hJ' ⊢
      exact congrArg Neg.neg hJ'
    rw [hJ1, hJ2, mfderiv_eq_fderiv]
    exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f z)).injective (by
      rw [map_neg, ContinuousLinearEquiv.apply_symm_apply]
      exact hv)

/-- Transporting `IsPseudoholomorphicAt` across holomorphic charts at `p` and `F p`: for any
`z` in `(chartAt E p).target` whose chart preimage `q = (chartAt E p).symm z` maps into
`(chartAt E' (F p)).source`, `(J_M, ±J_N)`-pseudoholomorphicity of `F` at `q` agrees with that
of the coordinate representative `chartAt E' (F p) ∘ F ∘ (chartAt E p).symm` at `z`. -/
private lemma isPseudoholomorphicAt_chart_rep_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
    {N : Type*} [TopologicalSpace N] [ChartedSpace E' N] [IsManifold 𝓘(ℂ, E') ∞ N]
    {F : M → N} (hF : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') 1 F) (p : M) {z : E}
    (hz : z ∈ (chartAt E p).target)
    (hFq : F ((chartAt E p).symm z) ∈ (chartAt E' (F p)).source) :
    let q := (chartAt E p).symm z
    let f_p : E → E' := chartAt E' (F p) ∘ F ∘ (chartAt E p).symm
    (IsPseudoholomorphicAt (ofComplexManifold E M) (ofComplexManifold E' N) F q ↔
        IsPseudoholomorphicAt (ofComplexManifold E E) (ofComplexManifold E' E') f_p z) ∧
      (IsPseudoholomorphicAt (ofComplexManifold E M) (-ofComplexManifold E' N) F q ↔
        IsPseudoholomorphicAt (ofComplexManifold E E) (-ofComplexManifold E' E') f_p z) := by
  intro q f_p
  have hq_src : q ∈ (chartAt E p).source := (chartAt E p).map_target hz
  have he_symm_holo : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) (chartAt E p).symm z :=
    mdifferentiableAt_atlas_symm (I := 𝓘(ℂ, E)) (chart_mem_atlas E p) hz
  have he_holo : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) (chartAt E p) q :=
    mdifferentiableAt_atlas (I := 𝓘(ℂ, E)) (chart_mem_atlas E p) hq_src
  have he'_holo : MDifferentiableAt 𝓘(ℂ, E') 𝓘(ℂ, E') (chartAt E' (F p)) (F q) :=
    mdifferentiableAt_atlas (I := 𝓘(ℂ, E')) (chart_mem_atlas E' (F p)) hFq
  have he'_inj :
      Function.Injective (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') (chartAt E' (F p)) (F q)) :=
    injective_mfderiv_restrictScalars ℝ (𝕜' := ℂ)
      (((mdifferentiable_chart (I := 𝓘(ℂ, E')) (F p)).mfderiv hFq).injective)
  have he_symm_J :
      IsPseudoholomorphicAt (ofComplexManifold E E) (ofComplexManifold E M)
        (chartAt E p).symm z :=
    isPseudoholomorphicAt_ofComplexManifold_iff.mpr he_symm_holo
  have he_J :
      IsPseudoholomorphicAt (ofComplexManifold E M) (ofComplexManifold E E) (chartAt E p) q :=
    isPseudoholomorphicAt_ofComplexManifold_iff.mpr he_holo
  have he'_J :
      IsPseudoholomorphicAt (ofComplexManifold E' N) (ofComplexManifold E' E')
        (chartAt E' (F p)) (F q) :=
    isPseudoholomorphicAt_ofComplexManifold_iff.mpr he'_holo
  have he'_negJ :
      IsPseudoholomorphicAt (-ofComplexManifold E' N) (-ofComplexManifold E' E')
        (chartAt E' (F p)) (F q) :=
    isPseudoholomorphicAt_neg_neg_iff.mpr he'_J
  have hF_diff_q : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E') F q :=
    (hF q).mdifferentiableAt one_ne_zero
  have hcomp_diff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E') (F ∘ (chartAt E p).symm) z :=
    hF_diff_q.comp z (he_symm_holo.restrictScalars ℝ)
  have hev_F : (F ∘ (chartAt E p).symm) ∘ chartAt E p =ᶠ[𝓝 q] F := by
    filter_upwards [(chartAt E p).open_source.mem_nhds hq_src] with y hy
    simp [Function.comp_apply, (chartAt E p).left_inv hy]
  have hz_eq : chartAt E p q = z := (chartAt E p).right_inv hz
  have hcongr {J' : SmoothAlmostComplexStructure 𝓘(ℝ, E') N}
      (hback : IsPseudoholomorphicAt (ofComplexManifold E M) J'
        ((F ∘ (chartAt E p).symm) ∘ chartAt E p) q) :
      IsPseudoholomorphicAt (ofComplexManifold E M) J' F q := by
    have hpt : ((F ∘ (chartAt E p).symm) ∘ chartAt E p) q = F q := by
      simp [Function.comp_apply, q, hz_eq]
    have hder_F : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E') F q
        ((tangentSpaceCast 𝓘(ℝ, E') (((F ∘ (chartAt E p).symm) ∘ chartAt E p) q) (F q)) ∘L
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ((F ∘ (chartAt E p).symm) ∘ chartAt E p) q) :=
      hback.mdifferentiableAt.hasMFDerivAt.congr_of_eventuallyEq hev_F.symm
    refine isPseudoholomorphicAt_iff_mfderiv.mpr ⟨hF_diff_q, fun w ↦ ?_⟩
    have hw := hback.mfderiv_apply_commute w
    rw [hder_F.mfderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe]
    have hpt' : F ((chartAt E p).symm (chartAt E p q)) = F q := hpt
    have hcast :
        ∀ v : TangentSpace 𝓘(ℝ, E') (F ((chartAt E p).symm (chartAt E p q))),
          (J'.toEndomorphism (F q))
              (tangentSpaceCast 𝓘(ℝ, E') (F ((chartAt E p).symm (chartAt E p q))) (F q) v) =
            tangentSpaceCast 𝓘(ℝ, E') (F ((chartAt E p).symm (chartAt E p q))) (F q)
              ((J'.toEndomorphism (F ((chartAt E p).symm (chartAt E p q)))) v) := by
      intro v
      rw [hpt']
      rfl
    exact
      (congrArg (tangentSpaceCast 𝓘(ℝ, E') (F ((chartAt E p).symm (chartAt E p q))) (F q))
        hw).trans (hcast _).symm
  constructor
  · constructor
    · intro hFq_J
      exact he'_J.comp (u := F ∘ (chartAt E p).symm)
        (hFq_J.comp (u := (chartAt E p).symm) he_symm_J)
    · intro hfp_J
      have hmid : IsPseudoholomorphicAt (ofComplexManifold E E) (ofComplexManifold E' N)
          (F ∘ (chartAt E p).symm) z :=
        IsPseudoholomorphicAt.of_comp hfp_J he'_J he'_inj hcomp_diff
      exact hcongr ((hz_eq ▸ hmid).comp he_J)
  · constructor
    · intro hFq_negJ
      exact he'_negJ.comp (u := F ∘ (chartAt E p).symm)
        (hFq_negJ.comp (u := (chartAt E p).symm) he_symm_J)
    · intro hfp_negJ
      have hmid : IsPseudoholomorphicAt (ofComplexManifold E E) (-ofComplexManifold E' N)
          (F ∘ (chartAt E p).symm) z :=
        IsPseudoholomorphicAt.of_comp hfp_negJ he'_negJ he'_inj hcomp_diff
      exact hcongr ((hz_eq ▸ hmid).comp he_J)

/-- **Manifold local-to-global `C¹` Radó–Wirtinger dichotomy** (almost-complex form): let `M`
and `N` be complex manifolds with `M` preconnected and finite-dimensional over `ℂ`, and let
`F : M → N` be `C¹` over `ℝ` (`ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') 1 F`). If at every `p : M` the real
differential `mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') F p` either intertwines or anti-intertwines the canonical
almost complex structures `ofComplexManifold E M` and `ofComplexManifold E' N`, then either `F`
is holomorphic everywhere on `M` (`MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E') F`) or `F` is
antiholomorphic everywhere on `M`
(`IsPseudoholomorphic (ofComplexManifold E M) (-ofComplexManifold E' N) F`). -/
theorem mdifferentiable_or_isPseudoholomorphic_neg_of_contMDiff_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    [PreconnectedSpace M]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
    {N : Type*} [TopologicalSpace N] [ChartedSpace E' N] [IsManifold 𝓘(ℂ, E') ∞ N]
    {F : M → N} (hF : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') 1 F)
    (hdich : ∀ p : M,
      (∀ v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') F p (ofComplexManifold E M p v) =
          ofComplexManifold E' N (F p) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') F p v)) ∨
        (∀ v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') F p (ofComplexManifold E M p v) =
          -ofComplexManifold E' N (F p) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') F p v))) :
    MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E') F ∨
      IsPseudoholomorphic (ofComplexManifold E M) (-ofComplexManifold E' N) F := by
  let j := ofComplexManifold E M
  let J := ofComplexManifold E' N
  have hpoint_dich (q : M) :
      IsPseudoholomorphicAt j J F q ∨ IsPseudoholomorphicAt j (-J) F q := by
    have hFq : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E') F q := (hF q).mdifferentiableAt one_ne_zero
    rcases hdich q with hlin | hanti
    · left
      exact isPseudoholomorphicAt_iff_mfderiv.mpr ⟨hFq, hlin⟩
    · right
      exact isPseudoholomorphicAt_iff_mfderiv.mpr ⟨hFq, fun v ↦ by
        rw [SmoothAlmostComplexStructure.neg_apply]
        exact hanti v⟩
  -- For each `p : M`, find an open ball `B_p = ball (chartAt E p p) r` whose preimage `U_p`
  -- maps into `(chartAt E' (F p)).source`, so the coordinate map `f_p` is `C¹` on `B_p`.
  have hlocal (p : M) :
      ∃ (r : ℝ), 0 < r ∧
        ball (chartAt E p p) r ⊆
          (chartAt E p).target ∩
            (chartAt E p).symm ⁻¹' (F ⁻¹' (chartAt E' (F p)).source) ∧
        ContDiffOn ℝ 1 (chartAt E' (F p) ∘ F ∘ (chartAt E p).symm)
          (ball (chartAt E p p) r) := by
    set T : Set E := (chartAt E p).target ∩
      (chartAt E p).symm ⁻¹' (F ⁻¹' (chartAt E' (F p)).source)
    have hT_open : IsOpen T :=
      (chartAt E p).continuousOn_symm.isOpen_inter_preimage (chartAt E p).open_target
        ((chartAt E' (F p)).open_source.preimage hF.continuous)
    have hp_T : chartAt E p p ∈ T :=
      ⟨(chartAt E p).map_source (mem_chart_source E p), by
        simp [(chartAt E p).left_inv (mem_chart_source E p), mem_chart_source E' (F p)]⟩
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hT_open (chartAt E p p) hp_T
    refine ⟨r, hr_pos, hr_sub, ?_⟩
    rw [← contMDiffOn_iff_contDiffOn]
    intro z hz
    obtain ⟨hz_tgt, hz_Fsrc⟩ := hr_sub hz
    have he_symm_holo : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) 1 (chartAt E p).symm z :=
      (contMDiffAt_symm_of_mem_maximalAtlas (I := 𝓘(ℂ, E)) (n := ∞)
        (IsManifold.subset_maximalAtlas (chart_mem_atlas E p)) hz_tgt).of_le (by simp)
    have he_symm_c1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 1 (chartAt E p).symm z := by
      simpa using he_symm_holo.restrictScalars ℝ
    have he'_holo :
        ContMDiffAt 𝓘(ℂ, E') 𝓘(ℂ, E') 1 (chartAt E' (F p)) (F ((chartAt E p).symm z)) :=
      (contMDiffAt_of_mem_maximalAtlas (I := 𝓘(ℂ, E')) (n := ∞)
        (IsManifold.subset_maximalAtlas (chart_mem_atlas E' (F p))) hz_Fsrc).of_le (by simp)
    have he'_c1 :
        ContMDiffAt 𝓘(ℝ, E') 𝓘(ℝ, E') 1 (chartAt E' (F p)) (F ((chartAt E p).symm z)) := by
      simpa using he'_holo.restrictScalars ℝ
    exact
      (he'_c1.comp z ((hF ((chartAt E p).symm z)).comp z he_symm_c1)).contMDiffWithinAt
  -- Either all points have a holomorphic neighborhood (`S_holo = univ`), or none do
  -- (`S_holo = ∅`).
  let S_holo : Set M :=
    {p : M | ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ ∀ q ∈ U, IsPseudoholomorphicAt j J F q}
  have hS_open : IsOpen S_holo := by
    rw [isOpen_iff_mem_nhds]
    rintro p ⟨U, hU_open, hpU, hU_holo⟩
    exact Filter.mem_of_superset (hU_open.mem_nhds hpU) fun q hqU ↦ ⟨U, hU_open, hqU, hU_holo⟩
  have hchart_dich (p : M) :
      (∃ U : Set M, IsOpen U ∧ p ∈ U ∧ ∀ q ∈ U, IsPseudoholomorphicAt j J F q) ∨
        (∃ (r : ℝ) (U : Set M), 0 < r ∧ IsOpen U ∧ p ∈ U ∧
          U = (chartAt E p).source ∩ (chartAt E p) ⁻¹' ball (chartAt E p p) r ∧
          ball (chartAt E p p) r ⊆
            (chartAt E p).target ∩
              (chartAt E p).symm ⁻¹' (F ⁻¹' (chartAt E' (F p)).source) ∧
          ContDiffOn ℝ 1 (chartAt E' (F p) ∘ F ∘ (chartAt E p).symm)
            (ball (chartAt E p p) r) ∧
          (∀ z ∈ ball (chartAt E p p) r,
            TauCeti.wirtingerDeriv (chartAt E' (F p) ∘ F ∘ (chartAt E p).symm) z = 0) ∧
          ∀ q ∈ U, IsPseudoholomorphicAt j (-J) F q) := by
    obtain ⟨r, hr_pos, hr_sub, hfp_c1⟩ := hlocal p
    set B := ball (chartAt E p p) r
    set f_p : E → E' := chartAt E' (F p) ∘ F ∘ (chartAt E p).symm
    set U : Set M := (chartAt E p).source ∩ (chartAt E p) ⁻¹' B
    have hU_open : IsOpen U :=
      (chartAt E p).continuousOn.isOpen_inter_preimage (chartAt E p).open_source isOpen_ball
    have hpU : p ∈ U := ⟨mem_chart_source E p, mem_ball_self hr_pos⟩
    have hB_conn : IsPreconnected B := (convex_ball (chartAt E p p) r).isPreconnected
    have hfp_dich : ∀ z ∈ B,
        TauCeti.wirtingerDeriv f_p z = 0 ∨ TauCeti.conjWirtingerDeriv f_p z = 0 := by
      intro z hz
      obtain ⟨hz_tgt, hz_Fsrc⟩ := hr_sub hz
      have hfpR : DifferentiableAt ℝ f_p z :=
        (hfp_c1.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt one_ne_zero
      rcases hpoint_dich ((chartAt E p).symm z) with hqJ | hqnegJ
      · right
        rw [← isPseudoholomorphicAt_model_iff_conjWirtingerDeriv_eq_zero hfpR]
        exact (isPseudoholomorphicAt_chart_rep_iff hF p hz_tgt hz_Fsrc).1.mp hqJ
      · left
        rw [← isPseudoholomorphicAt_neg_model_iff_wirtingerDeriv_eq_zero hfpR]
        exact (isPseudoholomorphicAt_chart_rep_iff hF p hz_tgt hz_Fsrc).2.mp hqnegJ
    rcases conjWirtingerDeriv_or_wirtingerDeriv_eq_zero_of_contDiffOn isOpen_ball hB_conn
        hfp_c1 hfp_dich with hcw | hw
    · left
      refine ⟨U, hU_open, hpU, fun q hq ↦ ?_⟩
      obtain ⟨hz_tgt, hz_Fsrc⟩ := hr_sub hq.2
      have hfpR : DifferentiableAt ℝ f_p (chartAt E p q) :=
        (hfp_c1.contDiffAt (isOpen_ball.mem_nhds hq.2)).differentiableAt one_ne_zero
      have hfp_J := (isPseudoholomorphicAt_model_iff_conjWirtingerDeriv_eq_zero hfpR).mpr
        (hcw (chartAt E p q) hq.2)
      have hq_eq : (chartAt E p).symm (chartAt E p q) = q := (chartAt E p).left_inv hq.1
      have hqJ := (isPseudoholomorphicAt_chart_rep_iff hF p hz_tgt hz_Fsrc).1.mpr hfp_J
      rwa [hq_eq] at hqJ
    · right
      refine ⟨r, U, hr_pos, hU_open, hpU, rfl, hr_sub, hfp_c1, hw, fun q hq ↦ ?_⟩
      obtain ⟨hz_tgt, hz_Fsrc⟩ := hr_sub hq.2
      have hfpR : DifferentiableAt ℝ f_p (chartAt E p q) :=
        (hfp_c1.contDiffAt (isOpen_ball.mem_nhds hq.2)).differentiableAt one_ne_zero
      have hfp_negJ := (isPseudoholomorphicAt_neg_model_iff_wirtingerDeriv_eq_zero hfpR).mpr
        (hw (chartAt E p q) hq.2)
      have hq_eq : (chartAt E p).symm (chartAt E p q) = q := (chartAt E p).left_inv hq.1
      have hqnegJ := (isPseudoholomorphicAt_chart_rep_iff hF p hz_tgt hz_Fsrc).2.mpr hfp_negJ
      rwa [hq_eq] at hqnegJ
  have hS_closed : IsClosed S_holo := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro p hp_not
    by_contra hp_not_mem
    have hp_cl : p ∈ closure S_holo := by
      rw [mem_closure_iff_nhds]
      intro W hW
      by_contra hdisj
      apply hp_not_mem
      refine Filter.mem_of_superset hW fun q hqW hqS ↦ hdisj ⟨q, hqW, hqS⟩
    rcases hchart_dich p with
      hpS | ⟨r, U, hr_pos, hU_open, hpU, hU_eq, hr_sub, hfp_c1, hw, _⟩
    · exact hp_not hpS
    · set B := ball (chartAt E p p) r
      set f_p : E → E' := chartAt E' (F p) ∘ F ∘ (chartAt E p).symm
      obtain ⟨q₀, hq₀U, hq₀S⟩ := mem_closure_iff_nhds.mp hp_cl U (hU_open.mem_nhds hpU)
      obtain ⟨W₀, hW₀_open, hq₀W₀, hW₀_holo⟩ := hq₀S
      have hq₀U' : q₀ ∈ (chartAt E p).source ∧ chartAt E p q₀ ∈ B := by
        simpa [hU_eq] using hq₀U
      set V : Set E := B ∩ (chartAt E p).symm ⁻¹' W₀
      have hV_open : IsOpen V := by
        have hBV : V = ((chartAt E p).target ∩ (chartAt E p).symm ⁻¹' W₀) ∩ B := by
          ext z
          exact ⟨fun ⟨hzB, hzW⟩ ↦ ⟨⟨(hr_sub hzB).1, hzW⟩, hzB⟩,
            fun ⟨⟨_, hzW⟩, hzB⟩ ↦ ⟨hzB, hzW⟩⟩
        rw [hBV]
        exact ((chartAt E p).continuousOn_symm.isOpen_inter_preimage
          (chartAt E p).open_target hW₀_open).inter isOpen_ball
      have hV_ne : V.Nonempty := ⟨chartAt E p q₀, hq₀U'.2, by
        rwa [mem_preimage, (chartAt E p).left_inv hq₀U'.1]⟩
      have hcw_V : ∀ z ∈ V, TauCeti.conjWirtingerDeriv f_p z = 0 := by
        intro z hz
        obtain ⟨hz_tgt, hz_Fsrc⟩ := hr_sub hz.1
        have hfpR : DifferentiableAt ℝ f_p z :=
          (hfp_c1.contDiffAt (isOpen_ball.mem_nhds hz.1)).differentiableAt one_ne_zero
        rw [← isPseudoholomorphicAt_model_iff_conjWirtingerDeriv_eq_zero hfpR]
        exact (isPseudoholomorphicAt_chart_rep_iff hF p hz_tgt hz_Fsrc).1.mp (hW₀_holo _ hz.2)
      have hcw_B := conjWirtingerDeriv_eq_zero_of_wirtingerDeriv_eq_zero_of_isOpen isOpen_ball
        (convex_ball (chartAt E p p) r).isPreconnected hfp_c1 hw hV_open hV_ne
        inter_subset_left hcw_V
      apply hp_not
      refine ⟨U, hU_open, hpU, fun q hq ↦ ?_⟩
      have hq' : q ∈ (chartAt E p).source ∧ chartAt E p q ∈ B := by simpa [hU_eq] using hq
      obtain ⟨hz_tgt, hz_Fsrc⟩ := hr_sub hq'.2
      have hfpR : DifferentiableAt ℝ f_p (chartAt E p q) :=
        (hfp_c1.contDiffAt (isOpen_ball.mem_nhds hq'.2)).differentiableAt one_ne_zero
      have hfp_J := (isPseudoholomorphicAt_model_iff_conjWirtingerDeriv_eq_zero hfpR).mpr
        (hcw_B (chartAt E p q) hq'.2)
      have hq_eq : (chartAt E p).symm (chartAt E p q) = q := (chartAt E p).left_inv hq'.1
      have hqJ := (isPseudoholomorphicAt_chart_rep_iff hF p hz_tgt hz_Fsrc).1.mpr hfp_J
      rwa [hq_eq] at hqJ
  have hclopen : S_holo = ∅ ∨ S_holo = Set.univ := by
    by_cases hne : S_holo.Nonempty
    · right
      exact eq_univ_of_univ_subset
        (isPreconnected_univ.subset_isClopen ⟨hS_closed, hS_open⟩ (by simpa using hne))
    · left
      exact not_nonempty_iff_eq_empty.mp hne
  rcases hclopen with hS_empty | hS_univ
  · right
    rw [isPseudoholomorphic_iff]
    intro p
    rcases hchart_dich p with hpS | ⟨_, _, _, _, hpU, _, _, _, _, hU_anti⟩
    · have hp_mem : p ∈ S_holo := hpS
      rw [hS_empty] at hp_mem
      exact hp_mem.elim
    · exact hU_anti p hpU
  · left
    intro p
    have hpS : p ∈ S_holo := by
      rw [hS_univ]
      exact mem_univ p
    obtain ⟨U, _, hpU, hU_holo⟩ := hpS
    exact isPseudoholomorphicAt_ofComplexManifold_iff.mp (hU_holo p hpU)

/-- **Manifold local-to-global `C¹` Radó–Wirtinger dichotomy** (differential-linearity form):
let `M` and `N` be complex manifolds with `M` preconnected and finite-dimensional over `ℂ`, and
let `F : M → N` be `C¹` over `ℝ` (`ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') 1 F`). If at every `p : M` the
real differential `mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') F p` is either `ℂ`-linear or conjugate-`ℂ`-linear,
then either `F` is holomorphic everywhere on `M` (`MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E') F`) or at
every `p : M`, `mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') F p` is conjugate-`ℂ`-linear. -/
theorem mdifferentiable_or_mfderiv_antilinear_of_contMDiff_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) 1 M]
    [PreconnectedSpace M]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E']
    {N : Type*} [TopologicalSpace N] [ChartedSpace E' N] [IsManifold 𝓘(ℂ, E') 1 N]
    {F : M → N} (hF : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') 1 F)
    (hdich : ∀ p : M,
      (∀ (c : ℂ) (v : TangentSpace 𝓘(ℝ, E) p),
          ((tangentSpaceCastModel 𝓘(ℝ, E') (F p) : _ →L[ℝ] E')
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') F p ((tangentSpaceCastModel 𝓘(ℝ, E) p).symm
              (c • (tangentSpaceCastModel 𝓘(ℝ, E) p v))))) =
            c • (tangentSpaceCastModel 𝓘(ℝ, E') (F p) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') F p v))) ∨
        (∀ (c : ℂ) (v : TangentSpace 𝓘(ℝ, E) p),
          ((tangentSpaceCastModel 𝓘(ℝ, E') (F p) : _ →L[ℝ] E')
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') F p ((tangentSpaceCastModel 𝓘(ℝ, E) p).symm
              (c • (tangentSpaceCastModel 𝓘(ℝ, E) p v))))) =
            conj c •
              (tangentSpaceCastModel 𝓘(ℝ, E') (F p) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') F p v)))) :
    MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E') F ∨
      ∀ (p : M) (c : ℂ) (v : TangentSpace 𝓘(ℝ, E) p),
        ((tangentSpaceCastModel 𝓘(ℝ, E') (F p) : _ →L[ℝ] E')
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') F p ((tangentSpaceCastModel 𝓘(ℝ, E) p).symm
            (c • (tangentSpaceCastModel 𝓘(ℝ, E) p v))))) =
          conj c •
            (tangentSpaceCastModel 𝓘(ℝ, E') (F p) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') F p v)) := by
  let hM : IsManifold 𝓘(ℂ, E) ∞ M :=
    IsManifold.of_ne_zero (m := 1) ∞ one_ne_zero inferInstance
  let hN : IsManifold 𝓘(ℂ, E') ∞ N :=
    IsManifold.of_ne_zero (m := 1) ∞ one_ne_zero inferInstance
  have hdichJ : ∀ p : M,
      (∀ v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') F p (ofComplexManifold E M p v) =
          ofComplexManifold E' N (F p) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') F p v)) ∨
        (∀ v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') F p (ofComplexManifold E M p v) =
          -ofComplexManifold E' N (F p) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') F p v)) := by
    intro p
    rcases hdich p with hlin | hanti
    · left
      intro v
      have hv := hlin I v
      have hcastE : (tangentSpaceCastModel 𝓘(ℝ, E) p).symm
          (I • tangentSpaceCastModel 𝓘(ℝ, E) p v) =
          ofComplexManifold E M p v :=
        (ofComplexManifold_apply (E := E) p v).symm
      have hcastE' : (tangentSpaceCastModel 𝓘(ℝ, E') (F p) : _ →L[ℝ] E')
          (ofComplexManifold E' N (F p) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') F p v)) =
          I • tangentSpaceCastModel 𝓘(ℝ, E') (F p) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') F p v) :=
        congrArg (tangentSpaceCastModel 𝓘(ℝ, E') (F p))
          (ofComplexManifold_apply (E := E') (F p) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') F p v))
      exact (tangentSpaceCastModel 𝓘(ℝ, E') (F p)).injective
        ((congrArg (fun w ↦ tangentSpaceCastModel 𝓘(ℝ, E') (F p)
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') F p w)) hcastE.symm).trans (hv.trans hcastE'.symm))
    · right
      intro v
      have hv := hanti I v
      have hcastE : (tangentSpaceCastModel 𝓘(ℝ, E) p).symm
          (I • tangentSpaceCastModel 𝓘(ℝ, E) p v) =
          ofComplexManifold E M p v :=
        (ofComplexManifold_apply (E := E) p v).symm
      have hcastE' : (tangentSpaceCastModel 𝓘(ℝ, E') (F p) : _ →L[ℝ] E')
          (-ofComplexManifold E' N (F p) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') F p v)) =
          conj I •
            tangentSpaceCastModel 𝓘(ℝ, E') (F p) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') F p v) := by
        rw [conj_I, neg_smul, map_neg]
        exact congrArg Neg.neg (congrArg (tangentSpaceCastModel 𝓘(ℝ, E') (F p))
          (ofComplexManifold_apply (E := E') (F p) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') F p v)))
      exact (tangentSpaceCastModel 𝓘(ℝ, E') (F p)).injective
        ((congrArg (fun w ↦ tangentSpaceCastModel 𝓘(ℝ, E') (F p)
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') F p w)) hcastE.symm).trans (hv.trans hcastE'.symm))
  rcases mdifferentiable_or_isPseudoholomorphic_neg_of_contMDiff_one hF hdichJ with hholo | hanti
  · exact Or.inl hholo
  · right
    intro p c v
    let dFp : E →L[ℝ] E' :=
      (tangentSpaceCastModel 𝓘(ℝ, E') (F p) : _ →L[ℝ] E') ∘L
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') F p ∘L
        ((tangentSpaceCastModel 𝓘(ℝ, E) p).symm : E →L[ℝ] _)
    have hI : ∀ w : E, dFp (I • w) = -(I • dFp w) := by
      intro w
      have hw := (hanti.isPseudoholomorphicAt p).mfderiv_apply_commute
        ((tangentSpaceCastModel 𝓘(ℝ, E) p).symm w)
      have hJ1 : (ofComplexManifold E M p) ((tangentSpaceCastModel 𝓘(ℝ, E) p).symm w) =
          (tangentSpaceCastModel 𝓘(ℝ, E) p).symm (I • w) :=
        ofComplexManifold_apply (E := E) p ((tangentSpaceCastModel 𝓘(ℝ, E) p).symm w)
      have hJ2 : (-ofComplexManifold E' N) (F p)
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') F p ((tangentSpaceCastModel 𝓘(ℝ, E) p).symm w)) =
          -(tangentSpaceCastModel 𝓘(ℝ, E') (F p)).symm (I • dFp w) := by
        rw [SmoothAlmostComplexStructure.neg_apply]
        exact congrArg Neg.neg
          (ofComplexManifold_apply (E := E') (F p)
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') F p ((tangentSpaceCastModel 𝓘(ℝ, E) p).symm w)))
      rw [hJ1, hJ2] at hw
      have hw' := congrArg (tangentSpaceCastModel 𝓘(ℝ, E') (F p)) hw
      simpa [dFp] using hw'
    exact (map_complex_conj_smul_iff_map_I_smul dFp.toLinearMap).mpr hI c
      (tangentSpaceCastModel 𝓘(ℝ, E) p v)

end Manifold

end Papers.arxiv_2509_05480
