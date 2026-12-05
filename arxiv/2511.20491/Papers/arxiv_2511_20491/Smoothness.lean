module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu. Sachkov, "Family of Riemannian problems
   on the Heisenberg group", arXiv:2511.20491, https://arxiv.org/abs/2511.20491. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import Papers.arxiv_2511_20491.CutAndOptimality
public import Papers.arxiv_2511_20491.SlabDiffeomorph

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Papers.arxiv_2511_20491.DistSmoothness

/-!
# Smoothness and Singularities of Riemannian Spheres (Proposition 3(2) & Remark 1)

Formalization of Proposition 3(2) and the Remark 1 sphere-membership bridge in Section 8
(lines 350–380) of Yu. Sachkov, *"Family of Riemannian problems on the Heisenberg group"*
(`arXiv:2511.20491v1`), under standard Lean axioms:

- **Proposition 3(2)** (lines 361–365 & 369): `C^∞` embedded-submanifold smoothness of the
  Riemannian sphere `S_ε(r)` globally for `r ∈ (0, 2π ε)` and away from `{x² + y² = 0}` for all
  `r > 0` (in particular `r = 2π ε` and `r > 2π ε`), local non-`C^1` (hence non-`C^∞`) singularity
  at both vertical-axis points when `r > 2π ε`, and compiling counterexamples at `(ε, r) = (2, 6π)`
  and `(ε, r) = (1/2, 3π/4)` refuting the printed threshold `2π ε²`.
- **Remark 1 bridge** (lines 372–379): sphere membership of `spherePoleParamPos` and
  `spherePoleParamNeg` on `{h₁² + h₂² ≤ 1}` and local surjectivity onto the `z > 0` and `z < 0`
  hemispheres of `S_ε(2π ε)` over the open unit disk `{h₁² + h₂² < 1}`.

## Main declarations

- `Papers.«arxiv-2511.20491».isEmbeddedSubmanifold_riemannianSphereSet_of_lt`,
  `Papers.«arxiv-2511.20491».isEmbeddedSubmanifold_sphere_heisenbergSpace_of_lt`,
  `Papers.«arxiv-2511.20491».isEmbeddedSubmanifold_riemannianSphereSet_away_axis`,
  `Papers.«arxiv-2511.20491».isEmbeddedSubmanifold_sphere_heisenbergSpace_away_axis`,
  `Papers.«arxiv-2511.20491».not_exists_open_isEmbeddedSubmanifold_riemannianSphereSet_at_axis`,
  `Papers.«arxiv-2511.20491».not_isEmbeddedSubmanifold_sphere_heisenbergSpace_of_gt`,
  `Papers.«arxiv-2511.20491».sphere_nonsmooth_counterexample_lt_two_pi_eps_sq`,
  `Papers.«arxiv-2511.20491».sphere_smooth_counterexample_gt_two_pi_eps_sq`.
- `Papers.«arxiv-2511.20491».spherePoleParamPos_mem_riemannianSphereSet`,
  `Papers.«arxiv-2511.20491».spherePoleParamNeg_mem_riemannianSphereSet`,
  `Papers.«arxiv-2511.20491».exists_spherePoleParamPos_eq_of_pos`,
  `Papers.«arxiv-2511.20491».exists_spherePoleParamNeg_eq_of_neg`.

## Source correspondence

- `riem_heis.tex`, Section 8 (Proposition 3(2) / *Предложение 3(2)* and Remark 1 / *Замечание 1*).

## Formalization notes

- Section 8, Proposition 3(2) prints the radius threshold as `2π ε²`, whereas the vertical-axis
  cut point `(0, 0, ±2π ε²)` lies at Riemannian distance `2π ε` (matching Remark 1 and the
  injectivity radius `r_i = 2π ε` in Corollary 1); see
  `sphere_nonsmooth_counterexample_lt_two_pi_eps_sq` and
  `sphere_smooth_counterexample_gt_two_pi_eps_sq`.
-/

public section

open Bundle Filter Function Manifold Metric Set TauCeti.Manifold
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2511_20491

/-! ### 1. Proposition 3(2): Smoothness and Non-Smoothness of Riemannian Spheres -/

private lemma isEmbeddedSubmanifold_image_diffeomorph {E M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace E N]
    (Ψ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ N) {n : ℕ∞ω} (hn : n ≤ (∞ : ℕ∞ω)) {d : ℕ} {Z : Set M}
    (hZ : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, E) n d Z) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, E) n d (Ψ '' Z) := by
  rw [Manifold.isEmbeddedSubmanifold_def] at hZ ⊢
  refine ⟨hZ.1, fun y ⟨x, hxZ, hxy⟩ ↦ ?_⟩
  subst hxy
  obtain ⟨e, hxsrc, hslice, he, hesymm⟩ := hZ.2 x hxZ
  let e' := Ψ.toHomeomorph.symm.toOpenPartialHomeomorph.trans e
  have he'_src : e'.source = Ψ.symm ⁻¹' e.source := by simp [e']
  have he'_tgt : e'.target = e.target := by simp [e']
  refine ⟨e', by rw [he'_src, mem_preimage, Ψ.symm_apply_apply]; exact hxsrc, ?_, ?_, ?_⟩
  · refine TauCeti.isSliceChart_iff.mpr fun z hz ↦ ?_
    rw [he'_src, mem_preimage] at hz
    have hmem : z ∈ Ψ '' Z ↔ Ψ.symm z ∈ Z :=
      ⟨by rintro ⟨w, hw, rfl⟩; rwa [Ψ.symm_apply_apply],
        fun h ↦ ⟨Ψ.symm z, h, Ψ.apply_symm_apply z⟩⟩
    rw [hmem]; exact hslice.mem_iff hz
  · have hfun : (e' : N → _) = e ∘ Ψ.symm := rfl
    rw [hfun, he'_src]
    exact he.comp (Ψ.symm.contMDiff.of_le hn).contMDiffOn fun z hz ↦ hz
  · have hfun : (e'.symm : _ → N) = Ψ ∘ e.symm := rfl
    rw [hfun, he'_tgt]
    exact (Ψ.contMDiff.of_le hn).comp_contMDiffOn hesymm

/-- Equivalence of `Manifold.IsEmbeddedSubmanifold` (`n ≤ ∞`) across `toHeisenberg ε hε` between
subsets of `ℝ × ℝ × ℝ` and subsets of `HeisenbergSpace ε hε`. -/
theorem isEmbeddedSubmanifold_image_toHeisenberg_iff {ε : ℝ} (hε : 0 < ε) {n : ℕ∞ω}
    (hn : n ≤ (∞ : ℕ∞ω)) (d : ℕ) (Z : Set (ℝ × ℝ × ℝ)) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ℝ × ℝ × ℝ) n d (toHeisenberg ε hε '' Z) ↔
      Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ℝ × ℝ × ℝ) n d Z := by
  let Φ := toHeisenbergDiffeomorph ε hε
  refine ⟨fun himg ↦ ?_, fun hZ ↦ ?_⟩
  · have hback := isEmbeddedSubmanifold_image_diffeomorph Φ.symm hn himg
    have heq : (Φ.symm '' (toHeisenberg ε hε '' Z)) = Z := by
      ext x; simp [Φ]
    rwa [heq] at hback
  · simpa [Φ] using isEmbeddedSubmanifold_image_diffeomorph Φ hn hZ

/-- Inside `cartSlabTargetSet ε`, every positive-radius sphere `riemannianSphereSet ε hε r` is a
`2`-dimensional `C^∞` embedded submanifold of `ℝ³`. -/
theorem isEmbeddedSubmanifold_riemannianSphereSet_inter_cartSlabTargetSet {ε r : ℝ}
    (hε : 0 < ε) (hr : 0 < r) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ 2
      (riemannianSphereSet ε hε r ∩ cartSlabTargetSet ε) := by
  let cod := Fin (Module.finrank ℝ (ℝ × ℝ × ℝ) - 2) → ℝ
  let ι : ℝ →L[ℝ] cod := ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ ℝ
  let Q : (ℝ × ℝ × ℝ) → ℝ := fun v ↦ v.1 ^ 2 + v.2.1 ^ 2 + (v.2.2 / ε) ^ 2 - r ^ 2
  let g : (ℝ × ℝ × ℝ) → cod := fun z ↦ ι (Q (cartLogTotal ε hε z))
  let U : Set (ℝ × ℝ × ℝ) := cartSlabTargetSet ε \ {0}
  have hU_open : IsOpen U := (isOpen_cartSlabTargetSet ε).sdiff isClosed_singleton
  have hQ_cd : ContDiff ℝ ∞ Q :=
    (((contDiff_fst.pow 2).add ((contDiff_fst.comp contDiff_snd).pow 2)).add
      (((contDiff_snd.comp contDiff_snd).div_const ε).pow 2)).sub contDiff_const
  have hg_cd : ContDiffOn ℝ ∞ g U :=
    (ι.contDiff.comp hQ_cd).comp_contDiffOn
      ((contDiffOn_cartLogTotal (hε := hε)).mono sdiff_subset)
  let i₀ : Fin (Module.finrank ℝ (ℝ × ℝ × ℝ) - 2) := ⟨0, by simp⟩
  have hZU : (riemannianSphereSet ε hε r ∩ cartSlabTargetSet ε) ∩ U = {z ∈ U | g z = 0} := by
    ext z; simp only [mem_inter_iff, mem_ofPred_eq, mem_riemannianSphereSet_iff]
    refine ⟨fun ⟨⟨hdist, hslab⟩, _, hzne⟩ ↦ ⟨⟨hslab, hzne⟩, ?_⟩,
      fun ⟨⟨hslab, hzne⟩, hgz⟩ ↦ ?_⟩
    · funext i
      change Q (cartLogTotal ε hε z) = 0
      have hsq : Real.sqrt ((cartLogTotal ε hε z).1 ^ 2 + (cartLogTotal ε hε z).2.1 ^ 2 +
          ((cartLogTotal ε hε z).2.2 / ε) ^ 2) = r := by
        rw [← distFromOrigin_eq_sqrt_cartLogTotal hε hslab, distFromOrigin_def, hdist]
      have hval := congrArg (· ^ 2) hsq
      rw [Real.sq_sqrt (by positivity)] at hval
      dsimp [Q]; linarith
    · have hQz : Q (cartLogTotal ε hε z) = 0 := congrFun hgz i₀
      have hsq : (cartLogTotal ε hε z).1 ^ 2 + (cartLogTotal ε hε z).2.1 ^ 2 +
          ((cartLogTotal ε hε z).2.2 / ε) ^ 2 = r ^ 2 := by dsimp [Q] at hQz; linarith
      have hdist : dist (toHeisenberg ε hε 0) (toHeisenberg ε hε z) = r := by
        rw [← distFromOrigin_def, distFromOrigin_eq_sqrt_cartLogTotal hε hslab, hsq,
          Real.sqrt_sq hr.le]
      exact ⟨⟨hdist, hslab⟩, hslab, hzne⟩
  refine Manifold.isEmbeddedSubmanifold_of_local_submersion (by simp) (by simp)
    fun y ⟨hyS, hyT⟩ ↦ ?_
  have hy_ne : y ≠ 0 := fun h0 ↦ hr.ne (by
    have h := mem_riemannianSphereSet_iff.mp hyS
    rw [h0, dist_self] at h
    exact h)
  refine ⟨U, g, hU_open, ⟨hyT, hy_ne⟩, hg_cd.contMDiffOn, hZU, ?_⟩
  rw [mfderiv_eq_fderiv]
  set v := cartLogTotal ε hε y
  have hv_sq : v.1 ^ 2 + v.2.1 ^ 2 + (v.2.2 / ε) ^ 2 = r ^ 2 := by
    have h := (distFromOrigin_eq_sqrt_cartLogTotal hε hyT).symm.trans
      ((distFromOrigin_def ε hε y).trans (mem_riemannianSphereSet_iff.mp hyS))
    have h2 := congrArg (· ^ 2) h
    rwa [Real.sq_sqrt (by positivity)] at h2
  obtain ⟨w, hw⟩ := surjective_fderiv_cartLogTotal (hε := hε) hyT v
  let L_Q : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (2 * v.1) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
      (2 * v.2.1) • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
      (2 * (v.2.2 / ε ^ 2)) •
        (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hQ_fd : HasFDerivAt Q L_Q v := by
    have h1 : HasFDerivAt (fun u : ℝ × ℝ × ℝ ↦ u.1 ^ 2)
        ((2 * v.1) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) v := by
      refine ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.pow 2).congr_fderiv
        (ContinuousLinearMap.ext fun u ↦ ?_)
      simp
    have h2 : HasFDerivAt (fun u : ℝ × ℝ × ℝ ↦ u.2.1 ^ 2)
        ((2 * v.2.1) •
          (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) v := by
      refine (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.pow 2).congr_fderiv
        (ContinuousLinearMap.ext fun u ↦ ?_)
      simp
    have h3 : HasFDerivAt (fun u : ℝ × ℝ × ℝ ↦ (u.2.2 / ε) ^ 2)
        ((2 * (v.2.2 / ε ^ 2)) •
          (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) v := by
      have hdiv : HasFDerivAt (fun u : ℝ × ℝ × ℝ ↦ u.2.2 / ε)
          (ε⁻¹ • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
          v := by
        refine ((((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt).const_mul ε⁻¹).congr_of_eventuallyEq
          (Eventually.of_forall fun u ↦ ?_)
        simp [div_eq_mul_inv, mul_comm]
      refine (hdiv.pow 2).congr_fderiv (ContinuousLinearMap.ext fun u ↦ ?_)
      simp [sq]; ring
    exact (((h1.add h2).add h3).sub (hasFDerivAt_const (r ^ 2) v)).congr_fderiv (by simp [L_Q])
  have hlog_fd : HasFDerivAt (cartLogTotal ε hε) (fderiv ℝ (cartLogTotal ε hε) y) y :=
    ((contDiffAt_cartLogTotal (hε := hε) hyT).differentiableAt (by simp)).hasFDerivAt
  have hg_fd : HasFDerivAt g (ι.comp (L_Q.comp (fderiv ℝ (cartLogTotal ε hε) y))) y :=
    ι.hasFDerivAt.comp y (hQ_fd.comp y hlog_fd)
  have hfderiv_surj : Function.Surjective (fderiv ℝ g y) := by
    intro ξ
    have hr2_ne : 2 * r ^ 2 ≠ 0 := by positivity
    refine ⟨(ξ i₀ / (2 * r ^ 2)) • w, ?_⟩
    rw [hg_fd.fderiv, map_smul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hw]
    have hval : L_Q v = 2 * r ^ 2 := by
      dsimp [L_Q]
      simp only [add_apply, smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
      rw [← hv_sq]; field_simp [hε.ne']
    rw [hval]
    funext i
    have hi : i = i₀ := Fin.ext (by
      have hfin : Module.finrank ℝ (ℝ × ℝ × ℝ) - 2 = 1 := by simp
      have hi_lt := i.2; dsimp [i₀]; omega)
    subst hi
    dsimp only [ι]
    rw [Pi.smul_apply, ContinuousLinearMap.pi_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      div_mul_cancel₀ _ hr2_ne]
  exact (NormedSpace.fromTangentSpace (g y)).symm.surjective.comp
    (hfderiv_surj.comp (NormedSpace.fromTangentSpace y).surjective)

private lemma riemannianSphereSet_subset_cartSlabTargetSet_of_lt {ε r : ℝ} (hε : 0 < ε)
    (hr : r < 2 * Real.pi * ε) :
    riemannianSphereSet ε hε r ⊆ cartSlabTargetSet ε := by
  intro q hq
  rw [mem_cartSlabTargetSet_iff]
  rintro ⟨hq1, hq2⟩
  by_contra hge; push Not at hge
  have hq_eq : q = (0, 0, q.2.2) := Prod.ext hq1 (Prod.ext hq2 rfl)
  have hdist := mem_riemannianSphereSet_iff.mp hq
  rw [hq_eq, dist_heisenbergSpace_vertical_of_ge hε hge] at hdist
  have hge_r : 2 * Real.pi * ε ≤ Real.sqrt (4 * Real.pi * |q.2.2| - 4 * Real.pi ^ 2 * ε ^ 2) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.pi * ε)]
    exact Real.sqrt_le_sqrt
      (by nlinarith [mul_le_mul_of_nonneg_left hge (by positivity : 0 ≤ 4 * Real.pi)])
  linarith

/-- **Proposition 3(2, case `r ∈ (0, 2π ε)`), coordinate form** (line 362 of `riem_heis.tex`,
with repaired threshold `2π ε`): `riemannianSphereSet ε hε r` is a `2`-dimensional `C^∞` embedded
submanifold of `ℝ³`. -/
theorem isEmbeddedSubmanifold_riemannianSphereSet_of_lt {ε r : ℝ} (hε : 0 < ε)
    (hr : r ∈ Ioo 0 (2 * Real.pi * ε)) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ 2 (riemannianSphereSet ε hε r) := by
  have heq : riemannianSphereSet ε hε r ∩ cartSlabTargetSet ε = riemannianSphereSet ε hε r :=
    inter_eq_left.mpr (riemannianSphereSet_subset_cartSlabTargetSet_of_lt hε hr.2)
  exact heq ▸ isEmbeddedSubmanifold_riemannianSphereSet_inter_cartSlabTargetSet hε hr.1

/-- **Proposition 3(2, case `r ∈ (0, 2π ε)`), intrinsic form**: the metric sphere
`Metric.sphere (toHeisenberg ε hε 0) r` in `HeisenbergSpace ε hε` is a `2`-dimensional `C^∞`
embedded submanifold. -/
theorem isEmbeddedSubmanifold_sphere_heisenbergSpace_of_lt {ε r : ℝ} (hε : 0 < ε)
    (hr : r ∈ Ioo 0 (2 * Real.pi * ε)) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ 2
      (Metric.sphere (toHeisenberg ε hε 0) r) := by
  rw [← image_toHeisenberg_riemannianSphereSet ε hε r,
    isEmbeddedSubmanifold_image_toHeisenberg_iff hε le_rfl]
  exact isEmbeddedSubmanifold_riemannianSphereSet_of_lt hε hr

/-- **Proposition 3(2, away from `{x² + y² = 0}`), coordinate form** (lines 363–364 of
`riem_heis.tex`): for every `r > 0`, `riemannianSphereSet ε hε r ∩ {q | q.1 ^ 2 + q.2.1 ^ 2 ≠ 0}`
is a `2`-dimensional `C^∞` embedded submanifold of `ℝ³`. -/
theorem isEmbeddedSubmanifold_riemannianSphereSet_away_axis {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ 2
      (riemannianSphereSet ε hε r ∩ {q | q.1 ^ 2 + q.2.1 ^ 2 ≠ 0}) := by
  let W : Set (ℝ × ℝ × ℝ) := {q | q.1 ^ 2 + q.2.1 ^ 2 ≠ 0}
  have hW_open : IsOpen W := isOpen_ne.preimage
    ((continuous_fst.pow 2).add ((continuous_fst.comp continuous_snd).pow 2))
  have hW_sub : W ⊆ cartSlabTargetSet ε := fun q hq ↦
    (mem_cartSlabTargetSet_iff).mpr fun ⟨hq1, hq2⟩ ↦ False.elim (hq (by rw [hq1, hq2]; ring))
  have heq : riemannianSphereSet ε hε r ∩ W =
      (riemannianSphereSet ε hε r ∩ cartSlabTargetSet ε) ∩ W := by
    ext q; simp only [mem_inter_iff]; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, hW_sub h2⟩, h2⟩,
      fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
  rw [heq]
  exact Manifold.isEmbeddedSubmanifold_inter_isOpen
    (isEmbeddedSubmanifold_riemannianSphereSet_inter_cartSlabTargetSet hε hr) hW_open

/-- **Proposition 3(2, away from `{x² + y² = 0}`), intrinsic form**: for every `r > 0`, the metric
sphere `Metric.sphere (toHeisenberg ε hε 0) r` restricted to `{x² + y² ≠ 0}` is a `2`-dimensional
`C^∞` embedded submanifold of `HeisenbergSpace ε hε`. -/
theorem isEmbeddedSubmanifold_sphere_heisenbergSpace_away_axis {ε r : ℝ} (hε : 0 < ε)
    (hr : 0 < r) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ 2
      (Metric.sphere (toHeisenberg ε hε 0) r ∩
        {p | (ofHeisenberg ε hε p).1 ^ 2 + (ofHeisenberg ε hε p).2.1 ^ 2 ≠ 0}) := by
  have himg : toHeisenberg ε hε ''
      (riemannianSphereSet ε hε r ∩ {q | q.1 ^ 2 + q.2.1 ^ 2 ≠ 0}) =
      Metric.sphere (toHeisenberg ε hε 0) r ∩
        {p | (ofHeisenberg ε hε p).1 ^ 2 + (ofHeisenberg ε hε p).2.1 ^ 2 ≠ 0} := by
    rw [← image_toHeisenberg_riemannianSphereSet ε hε r]
    ext p; simp only [mem_image, mem_inter_iff, mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · rintro ⟨q, ⟨hqS, hqA⟩, rfl⟩; exact ⟨⟨q, hqS, rfl⟩, by simpa using hqA⟩
    · rintro ⟨⟨q, hqS, rfl⟩, hpA⟩; exact ⟨q, ⟨hqS, by simpa using hpA⟩, rfl⟩
  rw [← himg, isEmbeddedSubmanifold_image_toHeisenberg_iff hε le_rfl]
  exact isEmbeddedSubmanifold_riemannianSphereSet_away_axis hε hr

/-- Critical-radius (`r = 2π ε`) smoothness of `riemannianSphereSet` on `{x² + y² ≠ 0}`. -/
theorem isEmbeddedSubmanifold_riemannianSphereSet_two_pi_eps_away_axis {ε : ℝ} (hε : 0 < ε) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ 2
      (riemannianSphereSet ε hε (2 * Real.pi * ε) ∩ {q | q.1 ^ 2 + q.2.1 ^ 2 ≠ 0}) :=
  isEmbeddedSubmanifold_riemannianSphereSet_away_axis hε (by positivity)

/-- Critical-radius (`r = 2π ε`) smoothness of `Metric.sphere` on `{x² + y² ≠ 0}`. -/
theorem isEmbeddedSubmanifold_sphere_heisenbergSpace_two_pi_eps_away_axis {ε : ℝ} (hε : 0 < ε) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ 2
      (Metric.sphere (toHeisenberg ε hε 0) (2 * Real.pi * ε) ∩
        {p | (ofHeisenberg ε hε p).1 ^ 2 + (ofHeisenberg ε hε p).2.1 ^ 2 ≠ 0}) :=
  isEmbeddedSubmanifold_sphere_heisenbergSpace_away_axis hε (by positivity)

/-- Supercritical (`r > 2π ε`) smoothness of `riemannianSphereSet` on `{x² + y² ≠ 0}`. -/
theorem isEmbeddedSubmanifold_riemannianSphereSet_away_axis_of_gt {ε r : ℝ} (hε : 0 < ε)
    (hr : 2 * Real.pi * ε < r) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ 2
      (riemannianSphereSet ε hε r ∩ {q | q.1 ^ 2 + q.2.1 ^ 2 ≠ 0}) :=
  isEmbeddedSubmanifold_riemannianSphereSet_away_axis hε (lt_trans (by positivity) hr)

/-- Supercritical (`r > 2π ε`) smoothness of `Metric.sphere` on `{x² + y² ≠ 0}`. -/
theorem isEmbeddedSubmanifold_sphere_heisenbergSpace_away_axis_of_gt {ε r : ℝ} (hε : 0 < ε)
    (hr : 2 * Real.pi * ε < r) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ 2
      (Metric.sphere (toHeisenberg ε hε 0) r ∩
        {p | (ofHeisenberg ε hε p).1 ^ 2 + (ofHeisenberg ε hε p).2.1 ^ 2 ≠ 0}) :=
  isEmbeddedSubmanifold_sphere_heisenbergSpace_away_axis hε (lt_trans (by positivity) hr)

/-- Exact vertical-axis intersection of `riemannianSphereSet ε hε r` when `r > 2π ε`. -/
theorem riemannianSphereSet_inter_axis_of_gt {ε r : ℝ} (hε : 0 < ε) (hr : 2 * Real.pi * ε < r) :
    {q ∈ riemannianSphereSet ε hε r | q.1 ^ 2 + q.2.1 ^ 2 = 0} =
      {(0, 0, (r ^ 2 + 4 * Real.pi ^ 2 * ε ^ 2) / (4 * Real.pi)),
       (0, 0, -((r ^ 2 + 4 * Real.pi ^ 2 * ε ^ 2) / (4 * Real.pi)))} := by
  have hr_pos : 0 < r := lt_trans (by positivity) hr
  set c := (r ^ 2 + 4 * Real.pi ^ 2 * ε ^ 2) / (4 * Real.pi)
  have hc_gt : 2 * Real.pi * ε ^ 2 < c := by
    dsimp [c]; rw [lt_div_iff₀ (by positivity)]
    nlinarith [mul_lt_mul_of_pos_left hr (by positivity : 0 < 2 * Real.pi * ε),
      sq_pos_of_pos (sub_pos.mpr hr)]
  have hc_pos : 0 < c := lt_trans (by positivity) hc_gt
  ext q; simp only [mem_riemannianSphereSet_iff, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hdist, haxis⟩
    have hq1 : q.1 = 0 := by nlinarith [sq_nonneg q.1, sq_nonneg q.2.1]
    have hq2 : q.2.1 = 0 := by nlinarith [sq_nonneg q.1, sq_nonneg q.2.1]
    have hq_eq : q = (0, 0, q.2.2) := Prod.ext hq1 (Prod.ext hq2 rfl)
    rw [hq_eq] at hdist
    have hge : 2 * Real.pi * ε ^ 2 ≤ |q.2.2| := by
      by_contra hlt; push Not at hlt
      rw [dist_heisenbergSpace_vertical_of_le hε hlt.le, div_eq_iff hε.ne'] at hdist
      nlinarith [mul_lt_mul_of_pos_right hr hε]
    rw [dist_heisenbergSpace_vertical_of_ge hε hge] at hdist
    have hsq := congrArg (· ^ 2) hdist
    rw [Real.sq_sqrt
      (by nlinarith [mul_le_mul_of_nonneg_left hge (by positivity : 0 ≤ 4 * Real.pi)])] at hsq
    have habs_c : |q.2.2| = c := by
      dsimp [c]; rw [eq_div_iff (by positivity : (4 * Real.pi : ℝ) ≠ 0)]; linarith
    rcases (abs_eq hc_pos.le).mp habs_c with hz | hz
    · exact Or.inl (hq_eq.trans (by rw [hz]))
    · exact Or.inr (hq_eq.trans (by rw [hz]))
  · rintro (rfl | rfl)
    · refine ⟨?_, by ring⟩
      rw [dist_heisenbergSpace_vertical_of_ge hε (by rw [abs_of_pos hc_pos]; exact hc_gt.le),
        abs_of_pos hc_pos,
        show 4 * Real.pi * c - 4 * Real.pi ^ 2 * ε ^ 2 = r ^ 2 by
          dsimp [c]; field_simp [Real.pi_pos.ne']; ring,
        Real.sqrt_sq hr_pos.le]
    · refine ⟨?_, by ring⟩
      rw [dist_heisenbergSpace_vertical_of_ge hε
          (by rw [abs_neg, abs_of_pos hc_pos]; exact hc_gt.le),
        abs_neg, abs_of_pos hc_pos,
        show 4 * Real.pi * c - 4 * Real.pi ^ 2 * ε ^ 2 = r ^ 2 by
          dsimp [c]; field_simp [Real.pi_pos.ne']; ring,
        Real.sqrt_sq hr_pos.le]

/-- **Proposition 3(2, local non-smoothness at `{x² + y² = 0}` for `r > 2π ε`)**
(line 364 & 369 of `riem_heis.tex`): at every vertical-axis point `q` of
`riemannianSphereSet ε hε r` (`r > 2π ε`), no open neighborhood `W` of `q` makes
`riemannianSphereSet ε hε r ∩ W` a `2`-dimensional `C^1` embedded submanifold of `ℝ³`. -/
theorem not_exists_open_isEmbeddedSubmanifold_riemannianSphereSet_at_axis {ε r : ℝ}
    (hε : 0 < ε) (hr : 2 * Real.pi * ε < r) {q : ℝ × ℝ × ℝ}
    (hq : q ∈ riemannianSphereSet ε hε r) (hq_axis : q.1 ^ 2 + q.2.1 ^ 2 = 0) :
    ¬ ∃ W : Set (ℝ × ℝ × ℝ), IsOpen W ∧ q ∈ W ∧
      Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ℝ × ℝ × ℝ) 1 2 (riemannianSphereSet ε hε r ∩ W) := by
  rintro ⟨W, hW_open, hqW, hsub⟩
  have hr_pos : 0 < r := lt_trans (by positivity) hr
  have hmem_axis : q ∈ {z ∈ riemannianSphereSet ε hε r | z.1 ^ 2 + z.2.1 ^ 2 = 0} := ⟨hq, hq_axis⟩
  rw [riemannianSphereSet_inter_axis_of_gt hε hr] at hmem_axis
  set z₀ := q.2.2
  have hq_eq : q = (0, 0, z₀) := by rcases hmem_axis with rfl | rfl <;> rfl
  have habs_z₀ : |z₀| = (r ^ 2 + 4 * Real.pi ^ 2 * ε ^ 2) / (4 * Real.pi) := by
    have hc_pos : 0 < (r ^ 2 + 4 * Real.pi ^ 2 * ε ^ 2) / (4 * Real.pi) := by positivity
    rcases hmem_axis with rfl | rfl
    · exact abs_of_pos hc_pos
    · dsimp [z₀]; rw [abs_neg, abs_of_pos hc_pos]
  have hz₀_gt : 2 * Real.pi * ε ^ 2 < |z₀| := by
    rw [habs_z₀, lt_div_iff₀ (by positivity)]
    nlinarith [mul_lt_mul_of_pos_left hr (by positivity : 0 < 2 * Real.pi * ε),
      sq_pos_of_pos (sub_pos.mpr hr)]
  have hr_eq : Real.sqrt (4 * Real.pi * |z₀| - 4 * Real.pi ^ 2 * ε ^ 2) = r := by
    rw [habs_z₀, show 4 * Real.pi * ((r ^ 2 + 4 * Real.pi ^ 2 * ε ^ 2) / (4 * Real.pi)) -
        4 * Real.pi ^ 2 * ε ^ 2 = r ^ 2 by field_simp [Real.pi_pos.ne']; ring,
      Real.sqrt_sq hr_pos.le]
  obtain ⟨-, hθ₀_mem, -, -, hr_sin, hexp⟩ := conjAxisAngle_spec hε hz₀_gt
  rw [hr_eq] at hθ₀_mem hr_sin hexp
  set θ₀ := Real.arcsin (Real.sign z₀ * (2 * Real.pi * ε / r))
  obtain ⟨U, g, hU_open, hqU, hg_cd, hZU, hsurj, -⟩ :=
    hsub.exists_local_submersion le_rfl ⟨hq, hqW⟩
  rw [mfderiv_eq_fderiv] at hsurj
  let e₀ : Fin (Module.finrank ℝ (ℝ × ℝ × ℝ) - 2) := ⟨0, by simp⟩
  let proj₀ : (Fin (Module.finrank ℝ (ℝ × ℝ × ℝ) - 2) → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj e₀
  let g₀ : (ℝ × ℝ × ℝ) → ℝ := proj₀ ∘ g
  have hg_diff : DifferentiableAt ℝ g q :=
    (contMDiffAt_iff_contDiffAt.mp (hg_cd.contMDiffAt (hU_open.mem_nhds hqU))).differentiableAt
      one_ne_zero
  let L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := proj₀.comp (fderiv ℝ g q)
  have hg₀_fd : HasFDerivAt g₀ L q := proj₀.hasFDerivAt.comp q hg_diff.hasFDerivAt
  have hL_ne : L ≠ 0 := by
    obtain ⟨v, hv⟩ := hsurj ((NormedSpace.fromTangentSpace (g q)).symm (fun _ ↦ 1))
    have hv' : fderiv ℝ g q (NormedSpace.fromTangentSpace q v) = fun _ ↦ 1 :=
      (NormedSpace.fromTangentSpace (g q)).symm.injective hv
    intro hL0
    have h1 : L (NormedSpace.fromTangentSpace q v) = 0 := by rw [hL0]; simp
    have h2 : L (NormedSpace.fromTangentSpace q v) = 1 := by simp [L, proj₀, hv']
    exact one_ne_zero (h2.symm.trans h1)
  have hL_vanish (φ : ℝ) : L (conicalRayVec ε θ₀ φ) = 0 := by
    have hγ_d := hasDerivAt_expEps_conjAngle hε hθ₀_mem hr_sin φ
    have hγ_end : expEps ε θ₀ φ r = q := (hexp φ).trans hq_eq.symm
    let S : Set ℝ := if 0 < z₀ then Ioc 0 θ₀ else Ico θ₀ 0
    have hS_props : θ₀ ∈ S ∧ UniqueDiffWithinAt ℝ S θ₀ ∧
        ∀ θ ∈ S, expEps ε θ φ r ∈ riemannianSphereSet ε hε r := by
      rcases hθ₀_mem with hneg | hpos
      · have hz_neg : ¬ 0 < z₀ := fun hz_pos ↦ by
          have hu_pos : 0 < Real.sign z₀ * (2 * Real.pi * ε / r) := by
            rw [Real.sign_of_pos hz_pos, one_mul]; positivity
          linarith [hneg.2, Real.arcsin_pos.mpr hu_pos]
        have hS_eq : S = Ico θ₀ 0 := by simp [S, hz_neg]
        rw [hS_eq]
        refine ⟨⟨le_rfl, hneg.2⟩, (uniqueDiffOn_Ico θ₀ 0) θ₀ ⟨le_rfl, hneg.2⟩, fun θ hθ ↦ ?_⟩
        rw [riemannianSphereSet_eq_sphereParamEps hε hr_pos, mem_sphereParamEps_iff]
        refine ⟨θ, ⟨by linarith [hneg.1, hθ.1], by linarith [hθ.2, Real.pi_pos]⟩,
          (φ : AddCircle (2 * Real.pi)), ?_, expEpsCircle_coe ε θ φ r⟩
        have hsin_le : Real.sin θ₀ ≤ Real.sin θ :=
          Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hneg.1, hθ.1])
            (by linarith [hθ.2, Real.pi_pos]) hθ.1
        have hsin_nonpos : Real.sin θ ≤ 0 := by
          simpa using Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hneg.1, hθ.1])
            (by positivity) hθ.2.le
        have hsin₀_nonpos : Real.sin θ₀ ≤ 0 := hsin_le.trans hsin_nonpos
        have habs_le : |Real.sin θ| ≤ |Real.sin θ₀| := by
          rw [abs_of_nonpos hsin_nonpos, abs_of_nonpos hsin₀_nonpos]; linarith
        exact (mul_le_mul_of_nonneg_left habs_le hr_pos.le).trans_eq hr_sin
      · have hz_pos : 0 < z₀ := by
          by_contra hz_le; push Not at hz_le
          have hz_lt : z₀ < 0 := lt_of_le_of_ne hz_le (abs_pos.mp (lt_trans (by positivity) hz₀_gt))
          have hu_neg : Real.sign z₀ * (2 * Real.pi * ε / r) < 0 := by
            rw [Real.sign_of_neg hz_lt, neg_one_mul]
            linarith [div_pos (by positivity : 0 < 2 * Real.pi * ε) hr_pos]
          linarith [hpos.1, Real.arcsin_lt_zero.mpr hu_neg]
        have hS_eq : S = Ioc 0 θ₀ := by simp [S, hz_pos]
        rw [hS_eq]
        refine ⟨⟨hpos.1, le_rfl⟩, (uniqueDiffOn_Ioc 0 θ₀) θ₀ ⟨hpos.1, le_rfl⟩, fun θ hθ ↦ ?_⟩
        rw [riemannianSphereSet_eq_sphereParamEps hε hr_pos, mem_sphereParamEps_iff]
        refine ⟨θ, ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, hpos.2]⟩,
          (φ : AddCircle (2 * Real.pi)), ?_, expEpsCircle_coe ε θ φ r⟩
        have hsin_nn : 0 ≤ Real.sin θ :=
          Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le (by linarith [hθ.2, hpos.2, Real.pi_pos])
        have hsin_le : Real.sin θ ≤ Real.sin θ₀ :=
          Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hθ.1, Real.pi_pos]) hpos.2.le hθ.2
        have habs_le : |Real.sin θ| ≤ |Real.sin θ₀| := by
          rw [abs_of_nonneg hsin_nn, abs_of_nonneg (hsin_nn.trans hsin_le)]; exact hsin_le
        exact (mul_le_mul_of_nonneg_left habs_le hr_pos.le).trans_eq hr_sin
    obtain ⟨hθ₀S, huniqS, hmemS⟩ := hS_props
    have hcomp : HasDerivWithinAt (g₀ ∘ fun θ ↦ expEps ε θ φ r) (L (conicalRayVec ε θ₀ φ)) S θ₀ :=
      ((show HasFDerivAt g₀ L (expEps ε θ₀ φ r) from by
        rw [hγ_end]; exact hg₀_fd).comp_hasDerivAt θ₀ hγ_d).hasDerivWithinAt
    have hq_mem : (fun θ ↦ expEps ε θ φ r) θ₀ ∈ W ∩ U := by
      dsimp only; rw [hγ_end]; exact ⟨hqW, hqU⟩
    have hev_nhds : ∀ᶠ θ in 𝓝 θ₀, expEps ε θ φ r ∈ W ∩ U :=
      hγ_d.continuousAt.eventually ((hW_open.inter hU_open).mem_nhds hq_mem)
    have hev_zero : (g₀ ∘ fun θ ↦ expEps ε θ φ r) =ᶠ[𝓝[S] θ₀] fun _ ↦ (0 : ℝ) := by
      filter_upwards [nhdsWithin_le_nhds hev_nhds, self_mem_nhdsWithin] with θ ⟨hθW, hθU⟩ hθS
      have hmemZ : expEps ε θ φ r ∈ (riemannianSphereSet ε hε r ∩ W) ∩ U :=
        ⟨⟨hmemS θ hθS, hθW⟩, hθU⟩
      rw [hZU] at hmemZ
      simp [Function.comp_def, g₀, proj₀, hmemZ.2]
    have hg₀_q : g₀ (expEps ε θ₀ φ r) = 0 := by
      have hqZ : q ∈ (riemannianSphereSet ε hε r ∩ W) ∩ U := ⟨⟨hq, hqW⟩, hqU⟩
      rw [hZU] at hqZ
      simp [g₀, proj₀, hγ_end, hqZ.2]
    have hzero_d : HasDerivWithinAt (g₀ ∘ fun θ ↦ expEps ε θ φ r) 0 S θ₀ :=
      (hasDerivWithinAt_const θ₀ S (0 : ℝ)).congr_of_eventuallyEq hev_zero hg₀_q
    exact UniqueDiffWithinAt.eq_deriv _ huniqS hcomp hzero_d
  exact hL_ne (eq_zero_of_apply_conicalRayVec_eq_zero hε hθ₀_mem
    (hL_vanish 0) (hL_vanish Real.pi) (hL_vanish (Real.pi / 2)))

/-- `C^∞` specialization of `not_exists_open_isEmbeddedSubmanifold_riemannianSphereSet_at_axis`. -/
theorem not_exists_open_isEmbeddedSubmanifold_top_riemannianSphereSet_at_axis {ε r : ℝ}
    (hε : 0 < ε) (hr : 2 * Real.pi * ε < r) {q : ℝ × ℝ × ℝ}
    (hq : q ∈ riemannianSphereSet ε hε r) (hq_axis : q.1 ^ 2 + q.2.1 ^ 2 = 0) :
    ¬ ∃ W : Set (ℝ × ℝ × ℝ), IsOpen W ∧ q ∈ W ∧
      Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ 2 (riemannianSphereSet ε hε r ∩ W) := by
  rintro ⟨W, hW, hqW, hsub⟩
  exact not_exists_open_isEmbeddedSubmanifold_riemannianSphereSet_at_axis hε hr hq hq_axis
    ⟨W, hW, hqW, Manifold.isEmbeddedSubmanifold_mono_regularity (by simp) hsub⟩

/-- Global non-smoothness of `riemannianSphereSet ε hε r` when `r > 2π ε`. -/
theorem not_isEmbeddedSubmanifold_riemannianSphereSet_of_gt {ε r : ℝ} (hε : 0 < ε)
    (hr : 2 * Real.pi * ε < r) :
    ¬ Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ 2 (riemannianSphereSet ε hε r) := by
  intro hsub
  let q : ℝ × ℝ × ℝ := (0, 0, (r ^ 2 + 4 * Real.pi ^ 2 * ε ^ 2) / (4 * Real.pi))
  have hmem : q ∈ {z ∈ riemannianSphereSet ε hε r | z.1 ^ 2 + z.2.1 ^ 2 = 0} := by
    rw [riemannianSphereSet_inter_axis_of_gt hε hr]; exact Or.inl rfl
  exact not_exists_open_isEmbeddedSubmanifold_top_riemannianSphereSet_at_axis hε hr hmem.1 hmem.2
    ⟨Set.univ, isOpen_univ, mem_univ q, by rwa [inter_univ]⟩

/-- **Proposition 3(2, global non-smoothness for `r > 2π ε`), intrinsic form**: the metric sphere
`Metric.sphere (toHeisenberg ε hε 0) r` in `HeisenbergSpace ε hε` is not a `2`-dimensional `C^∞`
embedded submanifold when `r > 2π ε`. -/
theorem not_isEmbeddedSubmanifold_sphere_heisenbergSpace_of_gt {ε r : ℝ} (hε : 0 < ε)
    (hr : 2 * Real.pi * ε < r) :
    ¬ Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ 2
      (Metric.sphere (toHeisenberg ε hε 0) r) := by
  rw [← image_toHeisenberg_riemannianSphereSet ε hε r,
    isEmbeddedSubmanifold_image_toHeisenberg_iff hε le_rfl]
  exact not_isEmbeddedSubmanifold_riemannianSphereSet_of_gt hε hr

/-- **Counterexample 1 to printed `2π ε²` in Proposition 3(2)** (`ε = 2`, `r = 6π`):
`6π ∈ (0, 2π · 2²)`, `(0, 0, 13π) ∈ S_2(6π)`, yet `S_2(6π)` is not a `C^∞` embedded submanifold
because `6π > 2π · 2 = 4π`. -/
theorem sphere_nonsmooth_counterexample_lt_two_pi_eps_sq :
    6 * Real.pi ∈ Ioo 0 (2 * Real.pi * (2 : ℝ) ^ 2) ∧
      (0, 0, 13 * Real.pi) ∈ riemannianSphereSet 2 zero_lt_two (6 * Real.pi) ∧
      ¬ Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ 2
        (Metric.sphere (toHeisenberg 2 zero_lt_two 0) (6 * Real.pi)) := by
  have hgt : 2 * Real.pi * 2 < 6 * Real.pi := by linarith [Real.pi_pos]
  refine ⟨⟨by positivity, by linarith [Real.pi_pos]⟩, ?_,
    not_isEmbeddedSubmanifold_sphere_heisenbergSpace_of_gt zero_lt_two hgt⟩
  have hmem :
      ((0, 0, ((6 * Real.pi) ^ 2 + 4 * Real.pi ^ 2 * (2 : ℝ) ^ 2) / (4 * Real.pi)) :
          ℝ × ℝ × ℝ) ∈
        {z ∈ riemannianSphereSet 2 zero_lt_two (6 * Real.pi) | z.1 ^ 2 + z.2.1 ^ 2 = 0} := by
    rw [riemannianSphereSet_inter_axis_of_gt zero_lt_two hgt]; exact Or.inl rfl
  have hz_eq : ((6 * Real.pi) ^ 2 + 4 * Real.pi ^ 2 * (2 : ℝ) ^ 2) / (4 * Real.pi) =
      13 * Real.pi := by
    field_simp [Real.pi_pos.ne']; ring
  simpa only [hz_eq] using hmem.1

/-- **Counterexample 2 to printed `2π ε²` in Proposition 3(2)** (`ε = 1/2`, `r = 3π / 4`):
`3π / 4 > 2π · (1/2)²`, `(0, 0, 3π / 8) ∈ S_{1/2}(3π / 4)` lies on `{x² + y² = 0}`, yet
`S_{1/2}(3π / 4)` is globally a `C^∞` embedded submanifold because `3π / 4 < 2π · (1/2) = π`. -/
theorem sphere_smooth_counterexample_gt_two_pi_eps_sq :
    2 * Real.pi * (1 / 2 : ℝ) ^ 2 < 3 * Real.pi / 4 ∧
      (0, 0, 3 * Real.pi / 8) ∈ riemannianSphereSet (1 / 2) (by norm_num) (3 * Real.pi / 4) ∧
      Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ 2
        (Metric.sphere (toHeisenberg (1 / 2) (by norm_num) 0) (3 * Real.pi / 4)) := by
  have hε : (0 : ℝ) < 1 / 2 := by norm_num
  refine ⟨by linarith [Real.pi_pos], ?_,
    isEmbeddedSubmanifold_sphere_heisenbergSpace_of_lt hε
      ⟨by positivity, by linarith [Real.pi_pos]⟩⟩
  rw [mem_riemannianSphereSet_iff, dist_heisenbergSpace_vertical_of_le hε
    (by rw [abs_of_pos (by positivity)]; linarith [Real.pi_pos]),
    abs_of_pos (by positivity)]
  ring

/-! ### 2. Remark 1: Critical-Sphere Membership and Local Hemisphere Parameterizations -/

/-- For `h₁² + h₂² ≤ 1`, `spherePoleParamPos ε h` lies on the critical sphere
`riemannianSphereSet ε hε (2 * Real.pi * ε)`. -/
theorem spherePoleParamPos_mem_riemannianSphereSet {ε : ℝ} (hε : 0 < ε) {h : ℝ × ℝ}
    (hh : h.1 ^ 2 + h.2 ^ 2 ≤ 1) :
    spherePoleParamPos ε h ∈ riemannianSphereSet ε hε (2 * Real.pi * ε) := by
  rw [mem_riemannianSphereSet_iff]
  rcases eq_or_lt_of_le (add_nonneg (sq_nonneg h.1) (sq_nonneg h.2)) with h0 | hpos
  · have hh0 : h = (0, 0) :=
      Prod.ext (by nlinarith [sq_nonneg h.1, sq_nonneg h.2])
        (by nlinarith [sq_nonneg h.1, sq_nonneg h.2])
    rw [hh0, spherePoleParamPos_zero,
      dist_heisenbergSpace_vertical_of_le hε (by rw [abs_of_pos (by positivity)]),
      abs_of_pos (by positivity)]
    field_simp [hε.ne']
  · obtain ⟨hm1, -, hn1, -⟩ := spherePoleVec_mem_cartSlabSet hε hpos hh
    rw [spherePoleParamPos_def, dist_heisenbergSpace_cartExpEps_eq_of_mem_cartSlabSet hε hm1, hn1]

/-- For `h₁² + h₂² ≤ 1`, `spherePoleParamNeg ε h` lies on the critical sphere
`riemannianSphereSet ε hε (2 * Real.pi * ε)`. -/
theorem spherePoleParamNeg_mem_riemannianSphereSet {ε : ℝ} (hε : 0 < ε) {h : ℝ × ℝ}
    (hh : h.1 ^ 2 + h.2 ^ 2 ≤ 1) :
    spherePoleParamNeg ε h ∈ riemannianSphereSet ε hε (2 * Real.pi * ε) := by
  rw [mem_riemannianSphereSet_iff]
  rcases eq_or_lt_of_le (add_nonneg (sq_nonneg h.1) (sq_nonneg h.2)) with h0 | hpos
  · have hh0 : h = (0, 0) :=
      Prod.ext (by nlinarith [sq_nonneg h.1, sq_nonneg h.2])
        (by nlinarith [sq_nonneg h.1, sq_nonneg h.2])
    rw [hh0, spherePoleParamNeg_zero,
      dist_heisenbergSpace_vertical_of_le hε (by rw [abs_neg, abs_of_pos (by positivity)]),
      abs_neg, abs_of_pos (by positivity)]
    field_simp [hε.ne']
  · obtain ⟨-, hm2, -, hn2⟩ := spherePoleVec_mem_cartSlabSet hε hpos hh
    rw [spherePoleParamNeg_def, dist_heisenbergSpace_cartExpEps_eq_of_mem_cartSlabSet hε hm2, hn2]

private lemma expEps_two_pi_eps_snd_snd_sign {ε θ φ : ℝ} (hε : 0 < ε) :
    (Real.sin θ ≤ 0 → (expEps ε θ φ (2 * Real.pi * ε)).2.2 ≤ 0) ∧
      (0 ≤ Real.sin θ → 0 ≤ (expEps ε θ φ (2 * Real.pi * ε)).2.2) := by
  rcases eq_or_ne (Real.sin θ) 0 with hsin0 | hsin
  · have hv3 : (unitTangent ε θ φ).2.2 = 0 := by rw [unitTangent_snd_snd, hsin0, mul_zero]
    rw [expEps_def, cartExpEps_smul_of_v3_eq_zero hv3]
    exact ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  · rw [expEps_of_sin_ne_zero hε.ne' hsin]
    dsimp only
    set h₃ := Real.sin θ / ε
    set τ := h₃ * (2 * Real.pi * ε)
    have hτ_eq : τ = 2 * Real.pi * Real.sin θ := by dsimp [τ, h₃]; field_simp [hε.ne']
    have hcoeff_nn : 0 ≤ (1 - ε ^ 2 * h₃ ^ 2) / (2 * h₃ ^ 2) := by
      refine div_nonneg ?_ (by positivity)
      have hs : ε ^ 2 * h₃ ^ 2 = Real.sin θ ^ 2 := by dsimp [h₃]; field_simp [hε.ne']
      linarith [Real.sin_sq_le_one θ]
    refine ⟨fun hle ↦ ?_, fun hge ↦ ?_⟩
    · have hs_neg : Real.sin θ < 0 := lt_of_le_of_ne hle hsin
      have hτ_neg : τ < 0 := by rw [hτ_eq]; nlinarith [Real.pi_pos]
      have hsub_neg : τ - Real.sin τ < 0 := by
        have hlt := Real.sin_lt (neg_pos.mpr hτ_neg)
        rw [Real.sin_neg] at hlt; linarith
      rw [mul_div_right_comm]
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hcoeff_nn hsub_neg.le,
        mul_neg_of_pos_of_neg (sq_pos_of_pos hε) hτ_neg]
    · have hs_pos : 0 < Real.sin θ := lt_of_le_of_ne hge hsin.symm
      have hτ_pos : 0 < τ := by rw [hτ_eq]; positivity
      have hsub_pos : 0 < τ - Real.sin τ := sub_pos.mpr (Real.sin_lt hτ_pos)
      rw [mul_div_right_comm]
      exact add_nonneg (mul_nonneg hcoeff_nn hsub_pos.le) (by positivity)

/-- **Remark 1 upper-hemisphere parameterization** (lines 373–374 of `riem_heis.tex`):
every point `q ∈ S_ε(2π ε)` with `q.2.2 > 0` is of the form `spherePoleParamPos ε h` for some
`h = (h₁⁰, h₂⁰)` in the open unit disk `{h₁² + h₂² < 1}`. -/
theorem exists_spherePoleParamPos_eq_of_pos {ε : ℝ} (hε : 0 < ε) {q : ℝ × ℝ × ℝ}
    (hq : q ∈ riemannianSphereSet ε hε (2 * Real.pi * ε)) (hz : 0 < q.2.2) :
    ∃ h : ℝ × ℝ, h.1 ^ 2 + h.2 ^ 2 < 1 ∧ spherePoleParamPos ε h = q := by
  rw [riemannianSphereSet_eq_sphereParamEps hε (by positivity), mem_sphereParamEps_iff] at hq
  obtain ⟨θ, _, φ_c, _, hexp⟩ := hq
  induction φ_c using QuotientAddGroup.induction_on with
  | H φ =>
    rw [expEpsCircle_coe] at hexp
    have hsin_pos : 0 < Real.sin θ := by
      by_contra hle; push Not at hle
      have hle_z := (expEps_two_pi_eps_snd_snd_sign (φ := φ) hε).1 hle
      rw [hexp] at hle_z; linarith
    let h : ℝ × ℝ := (Real.cos θ * Real.cos φ, Real.cos θ * Real.sin φ)
    have hh_sq : h.1 ^ 2 + h.2 ^ 2 = Real.cos θ ^ 2 := by
      dsimp [h]; linear_combination Real.cos θ ^ 2 * Real.cos_sq_add_sin_sq φ
    have hh_lt : h.1 ^ 2 + h.2 ^ 2 < 1 := by
      rw [hh_sq]; nlinarith [Real.cos_sq_add_sin_sq θ, sq_pos_of_pos hsin_pos]
    refine ⟨h, hh_lt, ?_⟩
    have hsqrt : Real.sqrt (1 - h.1 ^ 2 - h.2 ^ 2) = Real.sin θ := by
      have hrad : 1 - h.1 ^ 2 - h.2 ^ 2 = Real.sin θ ^ 2 := by
        linarith [hh_sq, Real.cos_sq_add_sin_sq θ]
      rw [hrad, Real.sqrt_sq hsin_pos.le]
    have hvec : (h.1, h.2, ε * Real.sqrt (1 - h.1 ^ 2 - h.2 ^ 2)) = unitTangent ε θ φ := by
      rw [hsqrt]; ext <;> simp [h]
    rw [spherePoleParamPos_def, hvec, ← expEps_def, hexp]

/-- **Remark 1 lower-hemisphere parameterization** (lines 373–374 of `riem_heis.tex`):
every point `q ∈ S_ε(2π ε)` with `q.2.2 < 0` is of the form `spherePoleParamNeg ε h` for some
`h = (h₁⁰, h₂⁰)` in the open unit disk `{h₁² + h₂² < 1}`. -/
theorem exists_spherePoleParamNeg_eq_of_neg {ε : ℝ} (hε : 0 < ε) {q : ℝ × ℝ × ℝ}
    (hq : q ∈ riemannianSphereSet ε hε (2 * Real.pi * ε)) (hz : q.2.2 < 0) :
    ∃ h : ℝ × ℝ, h.1 ^ 2 + h.2 ^ 2 < 1 ∧ spherePoleParamNeg ε h = q := by
  rw [riemannianSphereSet_eq_sphereParamEps hε (by positivity), mem_sphereParamEps_iff] at hq
  obtain ⟨θ, _, φ_c, _, hexp⟩ := hq
  induction φ_c using QuotientAddGroup.induction_on with
  | H φ =>
    rw [expEpsCircle_coe] at hexp
    have hsin_neg : Real.sin θ < 0 := by
      by_contra hge; push Not at hge
      have hge_z := (expEps_two_pi_eps_snd_snd_sign (φ := φ) hε).2 hge
      rw [hexp] at hge_z; linarith
    let h : ℝ × ℝ := (Real.cos θ * Real.cos φ, Real.cos θ * Real.sin φ)
    have hh_sq : h.1 ^ 2 + h.2 ^ 2 = Real.cos θ ^ 2 := by
      dsimp [h]; linear_combination Real.cos θ ^ 2 * Real.cos_sq_add_sin_sq φ
    have hh_lt : h.1 ^ 2 + h.2 ^ 2 < 1 := by
      rw [hh_sq]; nlinarith [Real.cos_sq_add_sin_sq θ, sq_pos_of_neg hsin_neg]
    refine ⟨h, hh_lt, ?_⟩
    have hsqrt : -(ε * Real.sqrt (1 - h.1 ^ 2 - h.2 ^ 2)) = ε * Real.sin θ := by
      have hrad : 1 - h.1 ^ 2 - h.2 ^ 2 = (-Real.sin θ) ^ 2 := by
        linarith [hh_sq, Real.cos_sq_add_sin_sq θ]
      rw [hrad, Real.sqrt_sq (neg_nonneg.mpr hsin_neg.le)]; ring
    have hvec : (h.1, h.2, -(ε * Real.sqrt (1 - h.1 ^ 2 - h.2 ^ 2))) = unitTangent ε θ φ := by
      rw [hsqrt]; ext <;> simp [h]
    rw [spherePoleParamNeg_def, hvec, ← expEps_def, hexp]

end Papers.arxiv_2511_20491
