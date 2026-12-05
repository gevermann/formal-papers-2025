module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Di Marco, Gianluca Somma, Davide
   Vittone, "A note on the diameter of small sub-Riemannian balls", arXiv:2505.02790,
   https://arxiv.org/abs/2505.02790, DOI: https://doi.org/10.1515/agms-2025-0037. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_02790.CCMetric

import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.Matrix
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Measurability of Minimal-Norm Horizontal Controls (ABB Lemma 3.68)

This module formalizes ABB Lemma 3.68 (`QUINQUIES.tex:196`) for `C^0` Carnot–Carathéodory
structures under standard Lean axioms: along any `C^0`-admissible curve `γ`, the canonical
pointwise minimal-norm selector `c0MinControl I X γ` reproduces `curveVelocity I γ` a.e., minimizes
length among all representing controls, and is `AEStronglyMeasurable` on `[a, b]` by Tikhonov
regularization converging to the Moore–Penrose pseudoinverse in local charts.

## Main declarations

- `Papers.arxiv_2505_02790.c0MinControl_ae_controlEval`
- `Papers.arxiv_2505_02790.c0Length_le_lintegral_of_ae_controlEval`
- `Papers.arxiv_2505_02790.c0MinControl_ae_stronglyMeasurable_of_continuous`
- `Papers.arxiv_2505_02790.IsC0CarnotCaratheodory.c0MinControl_ae_stronglyMeasurable`

## Source correspondence

- `QUINQUIES.tex:196` (citation of ABB Lemma 3.68)
-/

public section

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Module Set TauCeti
open TauCeti.Manifold
open scoped ContDiff ENNReal Manifold Matrix NNReal Real Topology

namespace Papers.arxiv_2505_02790

section MinControlMeasurability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The canonical minimal-norm control `c0MinControl` reproduces the velocity a.e. along any
`C^0`-admissible curve. -/
theorem c0MinControl_ae_controlEval {m : ℕ} {X : Fin m → (p : M) → TangentSpace I p}
    {γ : ℝ → M} {a b : ℝ} (hγ : IsC0AdmissibleCurveOn I X γ a b) :
    ∀ᵐ t ∂volume.restrict (Icc a b),
      controlEval I X (γ t) (c0MinControl I X γ t) = curveVelocity I γ t := by
  obtain ⟨h, _, hae⟩ := hγ.exists_control
  filter_upwards [hae] with t ⟨_, heq⟩
  have hmem : curveVelocity I γ t ∈ c0Dist I X (γ t) := by
    rw [← range_controlEval X (γ t)]; exact ⟨h t, heq.symm⟩
  rw [c0MinControl_def]
  exact (minNormControlAt_spec X hmem).1

/-- Any control `h` representing `curveVelocity I γ t` a.e. on `[a, b]` bounds `c0Length` from
above by `∫⁻ t in Icc a b, ‖h t‖ₑ`. -/
theorem c0Length_le_lintegral_of_ae_controlEval {m : ℕ}
    {X : Fin m → (p : M) → TangentSpace I p} {γ : ℝ → M} {a b : ℝ}
    {h : ℝ → EuclideanSpace ℝ (Fin m)}
    (hae : ∀ᵐ t ∂volume.restrict (Icc a b),
      curveVelocity I γ t = controlEval I X (γ t) (h t)) :
    c0Length I X γ a b ≤ ∫⁻ t in Icc a b, ‖h t‖ₑ := by
  rw [c0Length_def]
  refine lintegral_mono_ae ?_
  filter_upwards [hae] with t heq
  have hmem : curveVelocity I γ t ∈ c0Dist I X (γ t) := by
    rw [← range_controlEval X (γ t)]; exact ⟨h t, heq.symm⟩
  rw [c0MinControl_def, ← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal ((minNormControlAt_spec X hmem).2 (h t) heq.symm)

/-- Continuity of matrix adjugate on finite square real matrices. -/
private theorem continuous_matrix_adjugate {m : ℕ} :
    Continuous (Matrix.adjugate : Matrix (Fin m) (Fin m) ℝ → Matrix (Fin m) (Fin m) ℝ) := by
  refine continuous_matrix fun i j ↦ ?_
  have hfun : (fun A : Matrix (Fin m) (Fin m) ℝ ↦ A.adjugate i j) =
      fun A ↦ (A.updateRow j (Pi.single i 1)).det := by
    funext A; exact Matrix.adjugate_apply A i j
  rw [hfun]
  refine Continuous.matrix_det (continuous_matrix fun r c ↦ ?_)
  by_cases hr : r = j
  · subst hr; simp only [Matrix.updateRow_self]; exact continuous_const
  · simp only [Matrix.updateRow_ne hr]; exact (continuous_apply c).comp (continuous_apply r)

/-- Continuity of `A ↦ A.tikhonovMatrix lam` for `lam > 0`. -/
private theorem continuous_tikhonovMatrix {n m : ℕ} {lam : ℝ} (hlam : 0 < lam) :
    Continuous (fun A : Matrix (Fin n) (Fin m) ℝ ↦ A.tikhonovMatrix lam) := by
  have hfun : (fun A : Matrix (Fin n) (Fin m) ℝ ↦ A.tikhonovMatrix lam) =
      fun A ↦ ((Aᴴ * A + lam • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹) * Aᴴ := by
    funext A; exact Matrix.tikhonovMatrix_def A lam
  rw [hfun]
  have hct : Continuous (fun A : Matrix (Fin n) (Fin m) ℝ ↦ Aᴴ) :=
    continuous_matrix fun i j ↦ (continuous_apply i).comp (continuous_apply j)
  have hB : Continuous (fun A : Matrix (Fin n) (Fin m) ℝ ↦
      Aᴴ * A + lam • (1 : Matrix (Fin m) (Fin m) ℝ)) :=
    (hct.matrix_mul continuous_id).add continuous_const
  have hinv_eq : (fun A : Matrix (Fin n) (Fin m) ℝ ↦
      (Aᴴ * A + lam • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹) =
      fun A ↦ ((Aᴴ * A + lam • (1 : Matrix (Fin m) (Fin m) ℝ)).det)⁻¹ •
        (Aᴴ * A + lam • (1 : Matrix (Fin m) (Fin m) ℝ)).adjugate := by
    funext A; rw [Matrix.inv_def, Ring.inverse_eq_inv']
  have hinv : Continuous (fun A : Matrix (Fin n) (Fin m) ℝ ↦
      (Aᴴ * A + lam • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹) := by
    rw [hinv_eq]
    refine Continuous.smul ((hB.matrix_det).inv₀ fun A ↦ ?_)
      (continuous_matrix_adjugate.comp hB)
    exact ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.isUnit_conjTranspose_mul_self_add_smul_one A hlam)).ne_zero
  exact hinv.matrix_mul hct

/-- Continuity of `t ↦ mfderiv I 𝓘(ℝ, E) (e.extend I) (γ t) (X (γ t))` along a continuous curve
staying inside a chart source `e.source`. -/
private theorem continuousOn_mfderiv_extend_apply [IsManifold I ∞ M]
    {e : OpenPartialHomeomorph M H} (he : e ∈ atlas H M)
    {X : (p : M) → TangentSpace I p}
    (hX : Continuous (fun p : M ↦ (TotalSpace.mk' E p (X p) : TangentBundle I M)))
    {γ : ℝ → M} {c d : ℝ} (hγ : ContinuousOn γ (Icc c d))
    (hmaps : MapsTo γ (Icc c d) e.source) :
    ContinuousOn (fun t ↦ mfderiv I 𝓘(ℝ, E) (e.extend I) (γ t) (X (γ t))) (Icc c d) := by
  have he_cd : ContMDiffOn I 𝓘(ℝ, E) ∞ (e.extend I) (e.extend I).source := by
    rw [e.extend_source]
    exact e.contMDiffOn_extend (IsManifold.subset_maximalAtlas (n := ∞) he)
  have hopen_src : IsOpen (e.extend I).source := by rw [e.extend_source]; exact e.open_source
  have htm : ContinuousOn (tangentMapWithin I 𝓘(ℝ, E) (e.extend I) (e.extend I).source)
      (Bundle.TotalSpace.proj ⁻¹' (e.extend I).source) :=
    (he_cd.contMDiffOn_tangentMapWithin (m := 0) (by norm_num) hopen_src.uniqueMDiffOn).continuousOn
  have hcomp : ContinuousOn
      (fun t ↦ tangentMapWithin I 𝓘(ℝ, E) (e.extend I) (e.extend I).source
        (TotalSpace.mk' E (γ t) (X (γ t)))) (Icc c d) :=
    htm.comp (hX.comp_continuousOn hγ) fun t ht ↦ by
      rw [mem_preimage, e.extend_source]; exact hmaps ht
  have hsnd : Continuous (fun z : TangentBundle 𝓘(ℝ, E) E ↦ z.2) :=
    continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E)).continuous
  refine (hsnd.comp_continuousOn hcomp).congr fun t ht ↦ ?_
  have hsrc : γ t ∈ (e.extend I).source := by rw [e.extend_source]; exact hmaps ht
  change mfderiv I 𝓘(ℝ, E) (e.extend I) (γ t) (X (γ t)) =
    mfderivWithin I 𝓘(ℝ, E) (e.extend I) (e.extend I).source (γ t) (X (γ t))
  rw [mfderivWithin_eq_mfderiv (hopen_src.uniqueMDiffOn _ hsrc)
    ((he_cd.mdifferentiableOn (by norm_num)).mdifferentiableAt (hopen_src.mem_nhds hsrc))]

/-- Local chart case of ABB Lemma 3.68: if `γ` stays in `e.source` on `[c, d]`, then
`c0MinControl I X γ` is `AEStronglyMeasurable` on `Icc c d`. -/
private theorem c0MinControl_ae_stronglyMeasurable_chart [FiniteDimensional ℝ E] [I.Boundaryless]
    [IsManifold I ∞ M] {m : ℕ} {X : Fin m → (p : M) → TangentSpace I p}
    (hX : ∀ i : Fin m, Continuous (fun p : M ↦ (TotalSpace.mk' E p (X i p) : TangentBundle I M)))
    {γ : ℝ → M} {c d : ℝ} (hγ : IsC0AdmissibleCurveOn I X γ c d)
    {e : OpenPartialHomeomorph M H} (he : e ∈ atlas H M)
    (hmaps : MapsTo γ (Icc c d) e.source) :
    AEStronglyMeasurable (c0MinControl I X γ) (volume.restrict (Icc c d)) := by
  let n := Module.finrank ℝ E
  let eE : E ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ((Module.finBasis ℝ E).equivFun.trans
      (EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearEquiv).toContinuousLinearEquiv
  let A : ℝ → Matrix (Fin n) (Fin m) ℝ := fun t i j ↦
    eE (mfderiv I 𝓘(ℝ, E) (e.extend I) (γ t) (X j (γ t))) i
  let φ : ℝ → E := (e.extend I) ∘ γ
  let v : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ eE (deriv φ t)
  have hA_cont : ContinuousOn A (Icc c d) := by
    refine continuousOn_iff_continuous_domRestrict.mpr (continuous_matrix fun i j ↦ ?_)
    have hxj := continuousOn_mfderiv_extend_apply he (hX j) hγ.absCont.continuousOn hmaps
    have hij : ContinuousOn
        (fun t ↦ eE (mfderiv I 𝓘(ℝ, E) (e.extend I) (γ t) (X j (γ t))) i) (Icc c d) :=
      ((continuous_apply i).comp (EuclideanSpace.equiv (Fin n) ℝ).continuous).comp_continuousOn
        (eE.continuous.comp_continuousOn hxj)
    exact continuousOn_iff_continuous_domRestrict.mp hij
  have hac_φ : AbsolutelyContinuousOnInterval φ c d :=
    hγ.absCont.chart_absCont e he c d hγ.absCont.le Subset.rfl hmaps
  have hv_meas : AEStronglyMeasurable v (volume.restrict (Icc c d)) := by
    have hderiv_meas : AEStronglyMeasurable (deriv φ) (volume.restrict (Icc c d)) := by
      rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
      exact hac_φ.integrableOn_deriv_Ioc.aestronglyMeasurable
    exact eE.continuous.comp_aestronglyMeasurable hderiv_meas
  let uN : ℕ → ℝ → EuclideanSpace ℝ (Fin m) := fun N t ↦
    ((A t).tikhonovMatrix ((N : ℝ) + 1)⁻¹).toEuclideanLin (v t)
  have huN_meas : ∀ N : ℕ, AEStronglyMeasurable (uN N) (volume.restrict (Icc c d)) := fun N ↦ by
    have hM_cont : ContinuousOn (fun t ↦ (A t).tikhonovMatrix ((N : ℝ) + 1)⁻¹) (Icc c d) :=
      (continuous_tikhonovMatrix (by positivity : (0 : ℝ) < ((N : ℝ) + 1)⁻¹)).comp_continuousOn
        hA_cont
    have huN_eq : uN N = fun t ↦ ∑ i : Fin m,
        (∑ j : Fin n, ((A t).tikhonovMatrix ((N : ℝ) + 1)⁻¹) i j * v t j) •
          EuclideanSpace.single i (1 : ℝ) := by
      funext t
      ext i
      change (((A t).tikhonovMatrix ((N : ℝ) + 1)⁻¹).toEuclideanLin (v t)) i =
        (∑ k : Fin m, (∑ j : Fin n, ((A t).tikhonovMatrix ((N : ℝ) + 1)⁻¹) k j * v t j) •
          EuclideanSpace.single k (1 : ℝ)) i
      rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
      change (((A t).tikhonovMatrix ((N : ℝ) + 1)⁻¹) *ᵥ (v t).ofLp) i =
        PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin m ↦ ℝ) i
          (∑ k : Fin m, (∑ j : Fin n, ((A t).tikhonovMatrix ((N : ℝ) + 1)⁻¹) k j * v t j) •
            EuclideanSpace.single k (1 : ℝ))
      rw [map_sum]
      simp only [Matrix.mulVec, dotProduct, map_smul, smul_eq_mul, PiLp.proj_apply,
        PiLp.single_apply, mul_ite, mul_one, mul_zero]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [huN_eq]
    refine Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ ?_
    refine (Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦ ?_).smul_const _
    have hM_ij_cont : ContinuousOn
        (fun t ↦ ((A t).tikhonovMatrix ((N : ℝ) + 1)⁻¹) i j) (Icc c d) :=
      ((by change Continuous (fun M : Fin m → Fin n → ℝ ↦ M i j)
           exact (continuous_apply j).comp (continuous_apply i) :
        Continuous (fun M : Matrix (Fin m) (Fin n) ℝ ↦ M i j)).comp_continuousOn hM_cont)
    have hM_ij : AEStronglyMeasurable
        (fun t ↦ ((A t).tikhonovMatrix ((N : ℝ) + 1)⁻¹) i j) (volume.restrict (Icc c d)) :=
      hM_ij_cont.aestronglyMeasurable measurableSet_Icc
    have hv_j : AEStronglyMeasurable (fun t ↦ v t j) (volume.restrict (Icc c d)) :=
      (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin n ↦ ℝ)
        j).continuous.comp_aestronglyMeasurable hv_meas
    exact hM_ij.mul hv_j
  have he_cd : ContMDiffOn I 𝓘(ℝ, E) ∞ (e.extend I) (e.extend I).source := by
    rw [e.extend_source]
    exact e.contMDiffOn_extend (IsManifold.subset_maximalAtlas (n := ∞) he)
  have he_inv : ContMDiffOn 𝓘(ℝ, E) I ∞ (e.extend I).symm (e.extend I).target := by
    rw [e.extend_target, ← I.image_eq]
    exact contMDiffOn_extend_symm (IsManifold.subset_maximalAtlas (n := ∞) he)
  have hopen_src : IsOpen (e.extend I).source := by rw [e.extend_source]; exact e.open_source
  have hopen_targ : IsOpen (e.extend I).target := by
    rw [e.extend_target, I.range_eq_univ, inter_univ]
    exact e.open_target.preimage I.continuous_symm
  have hA_eval : ∀ t u, (A t).toEuclideanLin u =
      eE (mfderiv I 𝓘(ℝ, E) (e.extend I) (γ t) (controlEval I X (γ t) u)) := fun t u ↦ by
    ext i
    rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply, controlEval_apply]
    let L : TangentSpace I (γ t) →L[ℝ] ℝ :=
      (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin n ↦ ℝ) i).comp
        ((eE : E →L[ℝ] EuclideanSpace ℝ (Fin n)).comp (mfderiv I 𝓘(ℝ, E) (e.extend I) (γ t)))
    change (A t *ᵥ u.ofLp) i = L (∑ j : Fin m, u j • X j (γ t))
    rw [map_sum]
    simp only [Matrix.mulVec, dotProduct, A, L, ContinuousLinearMap.comp_apply, map_smul,
      smul_eq_mul, PiLp.proj_apply]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  obtain ⟨h, _, hae_ctrl⟩ := hγ.exists_control
  have htend : ∀ᵐ t ∂volume.restrict (Icc c d),
      Tendsto (fun N ↦ uN N t) atTop (𝓝 (c0MinControl I X γ t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hae_ctrl] with t ht ⟨hmd, heq⟩
    have hsrc : γ t ∈ (e.extend I).source := by rw [e.extend_source]; exact hmaps ht
    have he_md : MDifferentiableAt I 𝓘(ℝ, E) (e.extend I) (γ t) :=
      (he_cd.mdifferentiableOn (by norm_num)).mdifferentiableAt (hopen_src.mem_nhds hsrc)
    have hsymm_md : MDifferentiableAt 𝓘(ℝ, E) I (e.extend I).symm ((e.extend I) (γ t)) :=
      (he_inv.mdifferentiableOn (by norm_num)).mdifferentiableAt
        (hopen_targ.mem_nhds ((e.extend I).map_source hsrc))
    have hderiv_φ := hasDerivAt_comp_curve he_md (hasMFDerivAt_curveVelocity hmd)
    have hv_eq : v t = eE (mfderiv I 𝓘(ℝ, E) (e.extend I) (γ t) (curveVelocity I γ t)) := by
      change eE (deriv φ t) = _
      rw [hderiv_φ.deriv]
      rfl
    have hmf_inj : Function.Injective (mfderiv I 𝓘(ℝ, E) (e.extend I) (γ t)) := by
      let y₀ : E := (e.extend I) (γ t)
      have hleft : (e.extend I).symm y₀ = γ t := (e.extend I).left_inv hsrc
      have he_md' : MDifferentiableAt I 𝓘(ℝ, E) (e.extend I) ((e.extend I).symm y₀) :=
        hleft.symm ▸ he_md
      let L₁ : E →L[ℝ] E := mfderiv I 𝓘(ℝ, E) (e.extend I) ((e.extend I).symm y₀)
      let L₂ : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) I (e.extend I).symm y₀
      have hcomp : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) ((e.extend I) ∘ (e.extend I).symm) y₀
          (L₁.comp L₂) := he_md'.hasMFDerivAt.comp y₀ hsymm_md.hasMFDerivAt
      have heq_id : (e.extend I) ∘ (e.extend I).symm =ᶠ[𝓝 y₀] id := by
        filter_upwards [hopen_targ.mem_nhds ((e.extend I).map_source hsrc)] with z hz
        exact (e.extend I).right_inv hz
      have hid : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) ((e.extend I) ∘ (e.extend I).symm) y₀
          (ContinuousLinearMap.id ℝ E) :=
        (hasMFDerivAt_id (I := 𝓘(ℝ, E)) y₀).congr_of_eventuallyEq heq_id
      have hcomp_id : L₁.comp L₂ = ContinuousLinearMap.id ℝ E :=
        hcomp.mfderiv.symm.trans hid.mfderiv
      have hsurj : Function.Surjective L₁.toLinearMap := fun z ↦ by
        refine ⟨L₂ z, ?_⟩
        change L₁ (L₂ z) = z
        rw [← ContinuousLinearMap.comp_apply, hcomp_id, ContinuousLinearMap.id_apply]
      have hL₁_inj : Function.Injective L₁ := LinearMap.injective_iff_surjective.mpr hsurj
      have hfun : ⇑(mfderiv I 𝓘(ℝ, E) (e.extend I) (γ t)) = ⇑L₁ := by
        dsimp only [L₁]; rw [hleft]; rfl
      exact hfun ▸ hL₁_inj
    have hlin_iff : ∀ u, (A t).toEuclideanLin u = v t ↔
        controlEval I X (γ t) u = curveVelocity I γ t := fun u ↦ by
      rw [hA_eval t u, hv_eq]
      exact ⟨fun h ↦ hmf_inj (eE.injective h), fun h ↦ by rw [h]⟩
    have hpinv_eq : (A t).pinv.toEuclideanLin (v t) = c0MinControl I X γ t := by
      have hmem : curveVelocity I γ t ∈ c0Dist I X (γ t) := by
        rw [← range_controlEval X (γ t)]; exact ⟨h t, heq.symm⟩
      have hmin_sol : (A t).toEuclideanLin (c0MinControl I X γ t) = v t := by
        rw [hlin_iff, c0MinControl_def]; exact (minNormControlAt_spec X hmem).1
      have hnorm0 : ‖(A t).toEuclideanLin ((A t).pinv.toEuclideanLin (v t)) - v t‖ ≤ 0 := by
        have := (Matrix.isLeastSquaresSol_pinv (A t) (v t)) (c0MinControl I X γ t)
        rwa [hmin_sol, sub_self, norm_zero] at this
      have hpinv_ctrl : controlEval I X (γ t) ((A t).pinv.toEuclideanLin (v t)) =
          curveVelocity I γ t := (hlin_iff _).mp (sub_eq_zero.mp (norm_le_zero_iff.mp hnorm0))
      have hnorm_le : ‖(A t).pinv.toEuclideanLin (v t)‖ ≤ ‖c0MinControl I X γ t‖ :=
        Matrix.norm_pinv_toEuclideanLin_le (Matrix.isLeastSquaresSol_of_toEuclideanLin_eq hmin_sol)
      rw [c0MinControl_def] at hnorm_le ⊢
      exact eq_minNormControlAt_of_norm_le X hpinv_ctrl hnorm_le
    rw [← hpinv_eq]
    have hlam_tend : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1)⁻¹) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨tendsto_one_div_add_atTop_nhds_zero_nat.congr (fun N ↦ by simp),
          Filter.Eventually.of_forall fun N ↦
            (mem_Ioi.mpr (by positivity) : ((N : ℝ) + 1)⁻¹ ∈ Ioi 0)⟩
    exact (Matrix.tendsto_tikhonovMatrix_toEuclideanLin_nhdsWithin_zero (A t) (v t)).comp hlam_tend
  exact aestronglyMeasurable_of_tendsto_ae atTop huN_meas htend

/-- ABB Lemma 3.68: for any `C^0`-admissible curve `γ` on `[a, b]` with continuous generating
vector fields `X`, the canonical minimal-norm control `c0MinControl I X γ` is
`AEStronglyMeasurable` on `Icc a b`. -/
theorem c0MinControl_ae_stronglyMeasurable_of_continuous [FiniteDimensional ℝ E] [I.Boundaryless]
    [IsManifold I ∞ M] {m : ℕ} {X : Fin m → (p : M) → TangentSpace I p}
    (hX : ∀ i : Fin m, Continuous (fun p : M ↦ (TotalSpace.mk' E p (X i p) : TangentBundle I M)))
    {γ : ℝ → M} {a b : ℝ} (hγ : IsC0AdmissibleCurveOn I X γ a b) :
    AEStronglyMeasurable (c0MinControl I X γ) (volume.restrict (Icc a b)) := by
  rcases eq_or_lt_of_le hγ.absCont.le with rfl | hlt
  · rw [Measure.restrict_eq_zero.mpr (by simp : volume (Icc a a) = 0)]
    exact aestronglyMeasurable_zero_measure _
  · obtain ⟨N, s, hs0, hslast, hsmono, hcov⟩ :=
      exists_chart_subdivision I hγ.absCont.le hγ.absCont.continuousOn
    have hNpos : 0 < N := by
      by_contra h0
      have hN0 : N = 0 := Nat.eq_zero_of_not_pos h0
      subst hN0; linarith [hs0.symm.trans hslast]
    have hunion : Icc a b = ⋃ i : Fin N, Icc (s i.castSucc) (s i.succ) := by
      rw [← hs0, ← hslast]; exact (iUnion_subdivision_Icc hsmono hNpos).symm
    rw [hunion]
    refine aestronglyMeasurable_iUnion_iff.mpr fun i ↦ ?_
    obtain ⟨e, he, hsi_ab, hmaps⟩ := hcov i
    exact c0MinControl_ae_stronglyMeasurable_chart hX
      (hγ.mono (hsmono (Fin.castSucc_le_succ i)) hsi_ab) he hmaps

/-- Convenience form of ABB Lemma 3.68 taking `IsC0CarnotCaratheodory I X`. -/
theorem IsC0CarnotCaratheodory.c0MinControl_ae_stronglyMeasurable [FiniteDimensional ℝ E]
    [I.Boundaryless] [IsManifold I ∞ M] {m : ℕ} {X : Fin m → (p : M) → TangentSpace I p}
    (hX : IsC0CarnotCaratheodory I X) {γ : ℝ → M} {a b : ℝ}
    (hγ : IsC0AdmissibleCurveOn I X γ a b) :
    AEStronglyMeasurable (c0MinControl I X γ) (volume.restrict (Icc a b)) :=
  c0MinControl_ae_stronglyMeasurable_of_continuous hX.continuous hγ

end MinControlMeasurability

end Papers.arxiv_2505_02790
