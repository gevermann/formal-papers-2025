module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Huber, Rolf Clackdoyle, Laurent
   Desbat, "Determination of Range Conditions for General Projection Pair Operators",
   arXiv:2510.07480 (v1), https://arxiv.org/abs/2510.07480, DOI:
   https://doi.org/10.1088/1361-6420/ae4c03. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_07480.Defs
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Planar Jacobian Calculus and Single Projection Domain API (`arxiv-2510.07480`)

Planar Jacobian determinant identities, change-of-variables theorems on $\mathbb{R}^2$, and the
domain, coordinate, differentiability, and null-set pullback API for `SingleProjectionOperator`.
-/

public section

namespace Papers.arxiv_2510_07480

open MeasureTheory TopologicalSpace Set Filter
open scoped Topology ContDiff Distributions ENNReal NNReal

private lemma isAddHaarMeasure_volume_prod : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
  rw [← measurePreserving_planarEuclideanEquiv_symm.map_eq]
  exact (planarEuclideanEquiv.symm.toLinearEquiv.toAddEquiv).isAddHaarMeasure_map volume
    planarEuclideanEquiv.symm.continuous planarEuclideanEquiv.continuous

private lemma det_prod_linearMap (M : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) :
    LinearMap.det M = (M (1, 0)).1 * (M (0, 1)).2 - (M (0, 1)).1 * (M (1, 0)).2 := by
  rw [← LinearMap.det_conj M (LinearEquiv.finTwoArrow ℝ ℝ).symm, ← LinearMap.det_toMatrix',
    Matrix.det_fin_two]
  simp [LinearMap.toMatrix'_apply]

/-- Explicit $2 \times 2$ formula for `planarJacDet γ p` from a Fréchet derivative `L` of $\gamma$
at $p$. -/
theorem planarJacDet_eq_of_hasFDerivAt {γ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)}
    {L : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2)} {p : ℝ × ℝ} (hL : HasFDerivAt γ L p) :
    planarJacDet γ p = L (1, 0) 0 * L (0, 1) 1 - L (0, 1) 0 * L (1, 0) 1 := by
  rw [planarJacDet_def, hL.fderiv, det_prod_linearMap]; simp [planarEuclideanEquiv_symm_apply]

/-- Explicit $2 \times 2$ formula for `planarInvJacDet ψ x` from a Fréchet derivative `K` of $\psi$
at $x$. -/
theorem planarInvJacDet_eq_of_hasFDerivAt {ψ : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ}
    {K : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hK : HasFDerivAt ψ K x) : planarInvJacDet ψ x =
      (K (planarEuclideanEquiv (1, 0))).1 * (K (planarEuclideanEquiv (0, 1))).2 -
        (K (planarEuclideanEquiv (0, 1))).1 * (K (planarEuclideanEquiv (1, 0))).2 := by
  rw [planarInvJacDet_def, hK.fderiv, det_prod_linearMap]; rfl

/-- Bijectivity of `fderiv ℝ γ p` is equivalent to nonvanishing of `planarJacDet γ p`. -/
theorem bijective_fderiv_iff_planarJacDet_ne_zero
    (γ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) (p : ℝ × ℝ) :
    Function.Bijective (fderiv ℝ γ p) ↔ planarJacDet γ p ≠ 0 := by
  rw [planarJacDet_def, ← isUnit_iff_ne_zero, ← LinearMap.isUnit_iff_isUnit_det,
    Module.End.isUnit_iff]
  exact ⟨fun h ↦ planarEuclideanEquiv.symm.bijective.comp h,
    fun h ↦ (Function.Bijective.of_comp_iff' planarEuclideanEquiv.symm.bijective _).mp h⟩

/-- Bijectivity of `fderiv ℝ ψ x` is equivalent to nonvanishing of `planarInvJacDet ψ x`. -/
theorem bijective_fderiv_iff_planarInvJacDet_ne_zero
    (ψ : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Function.Bijective (fderiv ℝ ψ x) ↔ planarInvJacDet ψ x ≠ 0 := by
  rw [planarInvJacDet_def, ← isUnit_iff_ne_zero, ← LinearMap.isUnit_iff_isUnit_det,
    Module.End.isUnit_iff]
  exact ⟨fun h ↦ h.comp planarEuclideanEquiv.bijective,
    fun h ↦ (Function.Bijective.of_comp_iff _ planarEuclideanEquiv.bijective).mp h⟩

/-- Product of inverse and forward planar Jacobian determinants on an `OpenPartialHomeomorph` equals
$1$. -/
theorem planarInvJacDet_mul_planarJacDet
    (e : OpenPartialHomeomorph (ℝ × ℝ) (EuclideanSpace ℝ (Fin 2))) {p : ℝ × ℝ}
    (hp : p ∈ e.source) (hd : DifferentiableAt ℝ e p) (hds : DifferentiableAt ℝ e.symm (e p)) :
    planarInvJacDet e.symm (e p) * planarJacDet e p = 1 := by
  have hev : (e.symm ∘ e) =ᶠ[𝓝 p] id :=
    Filter.eventuallyEq_of_mem (e.open_source.mem_nhds hp) fun _ hq ↦ e.left_inv hq
  have hcomp : (fderiv ℝ e.symm (e p)).comp (fderiv ℝ e p) = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
    rw [← fderiv_comp p hds hd, hev.fderiv_eq, fderiv_id]
  rw [planarInvJacDet_def, planarJacDet_def, ← LinearMap.det_comp,
    ← LinearMap.det_id (A := ℝ) (M := ℝ × ℝ)]
  refine congrArg LinearMap.det (LinearMap.ext fun v ↦ ?_)
  change fderiv ℝ e.symm (e p)
    (planarEuclideanEquiv (planarEuclideanEquiv.symm (fderiv ℝ e p v))) = v
  rw [planarEuclideanEquiv.apply_symm_apply]; exact DFunLike.congr_fun hcomp v

/-- Forward planar Jacobian determinant of a differentiable `OpenPartialHomeomorph` is nonzero on
its source. -/
theorem planarJacDet_ne_zero_of_openPartialHomeomorph
    (e : OpenPartialHomeomorph (ℝ × ℝ) (EuclideanSpace ℝ (Fin 2))) {p : ℝ × ℝ}
    (hp : p ∈ e.source) (hd : DifferentiableAt ℝ e p) (hds : DifferentiableAt ℝ e.symm (e p)) :
    planarJacDet e p ≠ 0 :=
  right_ne_zero_of_mul_eq_one (planarInvJacDet_mul_planarJacDet e hp hd hds)

/-- Inverse planar Jacobian determinant at `e p` equals `(planarJacDet e p)⁻¹`. -/
theorem planarInvJacDet_symm_apply_eq_inv
    (e : OpenPartialHomeomorph (ℝ × ℝ) (EuclideanSpace ℝ (Fin 2))) {p : ℝ × ℝ}
    (hp : p ∈ e.source) (hd : DifferentiableAt ℝ e p) (hds : DifferentiableAt ℝ e.symm (e p)) :
    planarInvJacDet e.symm (e p) = (planarJacDet e p)⁻¹ :=
  eq_inv_of_mul_eq_one_left (planarInvJacDet_mul_planarJacDet e hp hd hds)

/-- Inverse planar Jacobian determinant at `x ∈ e.target` equals
`(planarJacDet e (e.symm x))⁻¹`. -/
theorem planarInvJacDet_symm_eq_inv
    (e : OpenPartialHomeomorph (ℝ × ℝ) (EuclideanSpace ℝ (Fin 2))) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ e.target) (hd : DifferentiableAt ℝ e (e.symm x)) (hds : DifferentiableAt ℝ e.symm x) :
    planarInvJacDet e.symm x = (planarJacDet e (e.symm x))⁻¹ := by
  simpa [e.right_inv hx] using
    planarInvJacDet_symm_apply_eq_inv e (e.map_target hx) hd (by rwa [e.right_inv hx])

/-- Inverse planar Jacobian determinant of a differentiable `OpenPartialHomeomorph` is nonzero on
its target. -/
theorem planarInvJacDet_symm_ne_zero
    (e : OpenPartialHomeomorph (ℝ × ℝ) (EuclideanSpace ℝ (Fin 2))) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ e.target) (hd : DifferentiableAt ℝ e (e.symm x))
    (hds : DifferentiableAt ℝ e.symm x) : planarInvJacDet e.symm x ≠ 0 := by
  rw [planarInvJacDet_symm_eq_inv e hx hd hds]
  exact inv_ne_zero (planarJacDet_ne_zero_of_openPartialHomeomorph e (e.map_target hx) hd
    (by rwa [e.right_inv hx]))

/-- Differentiable maps $\gamma \colon \mathbb{R} \times \mathbb{R} \to \mathbb{R}^2$ send Lebesgue
null sets to Lebesgue null sets. -/
theorem volume_image_eq_zero_of_differentiableOn_planar
    {γ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} {s : Set (ℝ × ℝ)}
    (hγ : DifferentiableOn ℝ γ s) (hs : volume s = 0) : volume (γ '' s) = 0 := by
  have := isAddHaarMeasure_volume_prod
  have h0 : volume ((planarEuclideanEquiv.symm ∘ γ) '' s) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (planarEuclideanEquiv.symm.differentiable.comp_differentiableOn hγ) hs
  have himg : γ '' s = planarEuclideanEquiv.symm ⁻¹' ((planarEuclideanEquiv.symm ∘ γ) '' s) := by
    rw [image_comp, planarEuclideanEquiv.symm.injective.preimage_image]
  rw [himg, measurePreserving_planarEuclideanEquiv_symm.measure_preimage_emb
    planarEuclideanEquiv.symm.toHomeomorph.measurableEmbedding, h0]

/-- Differentiable maps $\psi \colon \mathbb{R}^2 \to \mathbb{R} \times \mathbb{R}$ send Lebesgue
null sets to Lebesgue null sets. -/
theorem volume_image_eq_zero_of_differentiableOn_planar_inv
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ} {t : Set (EuclideanSpace ℝ (Fin 2))}
    (hψ : DifferentiableOn ℝ ψ t) (ht : volume t = 0) : volume (ψ '' t) = 0 := by
  have := isAddHaarMeasure_volume_prod
  have hpre : volume (planarEuclideanEquiv ⁻¹' t) = 0 := by
    rwa [measurePreserving_planarEuclideanEquiv.measure_preimage_emb
      planarEuclideanEquiv.toHomeomorph.measurableEmbedding]
  rw [show ψ '' t = (ψ ∘ planarEuclideanEquiv) '' (planarEuclideanEquiv ⁻¹' t) by
    rw [image_comp, planarEuclideanEquiv.surjective.image_preimage]]
  exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    (hψ.comp planarEuclideanEquiv.differentiable.differentiableOn (mapsTo_preimage _ _)) hpre

private lemma hasFDerivWithinAt_planarSymm_comp {γ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)}
    {s : Set (ℝ × ℝ)} (hγ : ∀ p ∈ s, DifferentiableAt ℝ γ p) :
    ∀ p ∈ s, HasFDerivWithinAt (planarEuclideanEquiv.symm ∘ γ)
      (planarEuclideanEquiv.symm.toContinuousLinearMap.comp (fderiv ℝ γ p)) s p :=
  fun p hp ↦
    (planarEuclideanEquiv.symm.hasFDerivAt.comp p (hγ p hp).hasFDerivAt).hasFDerivWithinAt

private lemma hasFDerivWithinAt_comp_planarEquiv {ψ : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ}
    {t : Set (EuclideanSpace ℝ (Fin 2))} (hψ : ∀ x ∈ t, DifferentiableAt ℝ ψ x) :
    ∀ p ∈ planarEuclideanEquiv ⁻¹' t, HasFDerivWithinAt (ψ ∘ planarEuclideanEquiv)
      ((fderiv ℝ ψ (planarEuclideanEquiv p)).comp planarEuclideanEquiv.toContinuousLinearMap)
      (planarEuclideanEquiv ⁻¹' t) p :=
  fun p hp ↦ ((hψ (planarEuclideanEquiv p) hp).hasFDerivAt.comp p
    planarEuclideanEquiv.hasFDerivAt).hasFDerivWithinAt

/-- Planar change-of-variables integrability criterion for $\gamma \colon \mathbb{R} \times
\mathbb{R} \to \mathbb{R}^2$. -/
theorem integrableOn_image_iff_planarJacDet {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {γ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} {s : Set (ℝ × ℝ)} (hs : MeasurableSet s)
    (hγ : ∀ p ∈ s, DifferentiableAt ℝ γ p) (hinj : Set.InjOn γ s)
    (g : EuclideanSpace ℝ (Fin 2) → F) :
    IntegrableOn g (γ '' s) volume ↔
      IntegrableOn (fun p ↦ |planarJacDet γ p| • g (γ p)) s volume := by
  have := isAddHaarMeasure_volume_prod
  let γ₀ : ℝ × ℝ → ℝ × ℝ := planarEuclideanEquiv.symm ∘ γ
  have hinj₀ : Set.InjOn γ₀ s := planarEuclideanEquiv.symm.injective.comp_injOn hinj
  have himg : planarEuclideanEquiv.symm ⁻¹' (γ₀ '' s) = γ '' s := by
    rw [image_comp, planarEuclideanEquiv.symm.injective.preimage_image]
  have hmp : IntegrableOn (g ∘ planarEuclideanEquiv) (γ₀ '' s) volume ↔
      IntegrableOn g (γ '' s) volume := by
    have h1 := measurePreserving_planarEuclideanEquiv_symm.integrableOn_comp_preimage
      planarEuclideanEquiv.symm.toHomeomorph.measurableEmbedding
      (f := g ∘ planarEuclideanEquiv) (s := γ₀ '' s)
    rw [show (g ∘ planarEuclideanEquiv) ∘ planarEuclideanEquiv.symm = g from
      funext fun x ↦ congrArg g (planarEuclideanEquiv.apply_symm_apply x), himg] at h1
    exact h1.symm
  rw [← hmp, integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hs
    (hasFDerivWithinAt_planarSymm_comp hγ) hinj₀]
  refine integrableOn_congr_fun (fun p _ ↦ ?_) hs
  change |(planarEuclideanEquiv.symm.toContinuousLinearMap.comp (fderiv ℝ γ p)).det| •
      g (planarEuclideanEquiv (planarEuclideanEquiv.symm (γ p))) = |planarJacDet γ p| • g (γ p)
  rw [ContinuousLinearEquiv.apply_symm_apply, planarJacDet_def]

/-- Planar change-of-variables formula for Bochner integrals under $\gamma \colon \mathbb{R} \times
\mathbb{R} \to \mathbb{R}^2$. -/
theorem integral_image_eq_planarJacDet {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {γ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} {s : Set (ℝ × ℝ)} (hs : MeasurableSet s)
    (hγ : ∀ p ∈ s, DifferentiableAt ℝ γ p) (hinj : Set.InjOn γ s)
    (g : EuclideanSpace ℝ (Fin 2) → F) :
    ∫ x in γ '' s, g x = ∫ p in s, |planarJacDet γ p| • g (γ p) := by
  have := isAddHaarMeasure_volume_prod
  let γ₀ : ℝ × ℝ → ℝ × ℝ := planarEuclideanEquiv.symm ∘ γ
  have hinj₀ : Set.InjOn γ₀ s := planarEuclideanEquiv.symm.injective.comp_injOn hinj
  have himg : planarEuclideanEquiv.symm ⁻¹' (γ₀ '' s) = γ '' s := by
    rw [image_comp, planarEuclideanEquiv.symm.injective.preimage_image]
  calc
    ∫ x in γ '' s, g x
        = ∫ x in planarEuclideanEquiv.symm ⁻¹' (γ₀ '' s),
            (g ∘ planarEuclideanEquiv) (planarEuclideanEquiv.symm x) := by
          rw [himg, show (fun x ↦ (g ∘ planarEuclideanEquiv) (planarEuclideanEquiv.symm x)) = g
            from funext fun x ↦ congrArg g (planarEuclideanEquiv.apply_symm_apply x)]
    _ = ∫ q in γ₀ '' s, (g ∘ planarEuclideanEquiv) q :=
          measurePreserving_planarEuclideanEquiv_symm.setIntegral_preimage_emb
            planarEuclideanEquiv.symm.toHomeomorph.measurableEmbedding _ _
    _ = ∫ p in s, |(planarEuclideanEquiv.symm.toContinuousLinearMap.comp (fderiv ℝ γ p)).det| •
            (g ∘ planarEuclideanEquiv) (γ₀ p) :=
          integral_image_eq_integral_abs_det_fderiv_smul volume hs
            (hasFDerivWithinAt_planarSymm_comp hγ) hinj₀ _
    _ = ∫ p in s, |planarJacDet γ p| • g (γ p) := by
          refine setIntegral_congr_fun hs fun p _ ↦ ?_
          change |(planarEuclideanEquiv.symm.toContinuousLinearMap.comp (fderiv ℝ γ p)).det| •
              g (planarEuclideanEquiv (planarEuclideanEquiv.symm (γ p))) =
                |planarJacDet γ p| • g (γ p)
          rw [ContinuousLinearEquiv.apply_symm_apply, planarJacDet_def]

/-- Planar change-of-variables integrability criterion for an inverse map $\psi \colon \mathbb{R}^2
\to \mathbb{R} \times \mathbb{R}$. -/
theorem integrableOn_image_iff_planarInvJacDet {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ} {t : Set (EuclideanSpace ℝ (Fin 2))}
    (ht : MeasurableSet t) (hψ : ∀ x ∈ t, DifferentiableAt ℝ ψ x) (hinj : Set.InjOn ψ t)
    (h : ℝ × ℝ → F) :
    IntegrableOn h (ψ '' t) volume ↔
      IntegrableOn (fun x ↦ |planarInvJacDet ψ x| • h (ψ x)) t volume := by
  have := isAddHaarMeasure_volume_prod
  let s : Set (ℝ × ℝ) := planarEuclideanEquiv ⁻¹' t
  have hs : MeasurableSet s := planarEuclideanEquiv.continuous.measurable ht
  have hinj₁ : Set.InjOn (ψ ∘ planarEuclideanEquiv) s :=
    hinj.comp planarEuclideanEquiv.injective.injOn (mapsTo_preimage _ _)
  have himg : (ψ ∘ planarEuclideanEquiv) '' s = ψ '' t := by
    rw [image_comp, planarEuclideanEquiv.surjective.image_preimage]
  rw [← himg, integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hs
    (hasFDerivWithinAt_comp_planarEquiv hψ) hinj₁]
  have hmp := measurePreserving_planarEuclideanEquiv.integrableOn_comp_preimage
    planarEuclideanEquiv.toHomeomorph.measurableEmbedding
    (f := fun x ↦ |planarInvJacDet ψ x| • h (ψ x)) (s := t)
  refine Iff.trans (integrableOn_congr_fun (fun p _ ↦ ?_) hs) hmp
  dsimp only [Function.comp_apply]; rw [planarInvJacDet_def]

/-- Planar change-of-variables formula for Bochner integrals under an inverse map $\psi \colon
\mathbb{R}^2 \to \mathbb{R} \times \mathbb{R}$. -/
theorem integral_image_eq_planarInvJacDet {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ} {t : Set (EuclideanSpace ℝ (Fin 2))}
    (ht : MeasurableSet t) (hψ : ∀ x ∈ t, DifferentiableAt ℝ ψ x) (hinj : Set.InjOn ψ t)
    (h : ℝ × ℝ → F) :
    ∫ p in ψ '' t, h p = ∫ x in t, |planarInvJacDet ψ x| • h (ψ x) := by
  have := isAddHaarMeasure_volume_prod
  let s : Set (ℝ × ℝ) := planarEuclideanEquiv ⁻¹' t
  have hs : MeasurableSet s := planarEuclideanEquiv.continuous.measurable ht
  have hinj₁ : Set.InjOn (ψ ∘ planarEuclideanEquiv) s :=
    hinj.comp planarEuclideanEquiv.injective.injOn (mapsTo_preimage _ _)
  have himg : (ψ ∘ planarEuclideanEquiv) '' s = ψ '' t := by
    rw [image_comp, planarEuclideanEquiv.surjective.image_preimage]
  calc
    ∫ p in ψ '' t, h p = ∫ p in (ψ ∘ planarEuclideanEquiv) '' s, h p := by rw [himg]
    _ = ∫ p in s, |planarInvJacDet ψ (planarEuclideanEquiv p)| •
          h (ψ (planarEuclideanEquiv p)) := by
          refine Eq.trans (integral_image_eq_integral_abs_det_fderiv_smul volume hs
            (hasFDerivWithinAt_comp_planarEquiv hψ) hinj₁ h)
            (setIntegral_congr_fun hs fun p _ ↦ ?_)
          rw [planarInvJacDet_def]; rfl
    _ = ∫ x in t, |planarInvJacDet ψ x| • h (ψ x) :=
          measurePreserving_planarEuclideanEquiv.setIntegral_preimage_emb
            planarEuclideanEquiv.toHomeomorph.measurableEmbedding
            (fun x ↦ |planarInvJacDet ψ x| • h (ψ x)) t

namespace SingleProjectionOperator

variable {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (P : SingleProjectionOperator Ω)

/-- Fiber decomposition $\Gamma = \{(r, t) \mid r \in R \text{ and } t \in T(r)\}$. -/
theorem mem_source_iff {p : ℝ × ℝ} :
    p ∈ P.curve.source ↔ p.1 ∈ P.rayDomain ∧ p.2 ∈ P.raySlice p.1 :=
  ⟨fun hp ↦ ⟨P.mem_rayDomain_iff.mpr ⟨p.2, hp⟩, P.mem_raySlice_iff.mpr hp⟩,
    fun ⟨_, hp⟩ ↦ P.mem_raySlice_iff.mp hp⟩

/-- The imaging domain $\Omega$ is nonempty. -/
theorem nonempty_domain (P : SingleProjectionOperator Ω) :
    (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty :=
  P.domain_isConnected.1

/-- `P.curve` maps `P.curve.source` onto $\Omega$. -/
theorem image_source_eq_domain :
    P.curve '' P.curve.source = (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [P.curve.image_source_eq_target, P.target_eq]

/-- `P.curve.symm` maps $\Omega$ onto `P.curve.source`. -/
theorem symm_image_domain_eq_source :
    P.curve.symm '' (Ω : Set (EuclideanSpace ℝ (Fin 2))) = P.curve.source := by
  rw [← P.target_eq, P.curve.symm_image_target_eq_source]

/-- `P.curve.symm` maps $\Omega$ into `P.curve.source`. -/
theorem symm_mapsTo_source :
    Set.MapsTo P.curve.symm (Ω : Set (EuclideanSpace ℝ (Fin 2))) P.curve.source :=
  fun _ hx ↦ P.curve.map_target (P.target_eq.symm ▸ hx)

/-- `P.curve.symm` is injective on $\Omega$. -/
theorem injOn_symm : Set.InjOn P.curve.symm (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
  P.curve.symm.injOn.mono (by rw [P.curve.symm_source, P.target_eq])

/-- The curve parameter domain $\Gamma = \mathrm{curve.source}$ is connected. -/
theorem isConnected_source : IsConnected P.curve.source := by
  rw [← P.symm_image_domain_eq_source]
  exact P.domain_isConnected.image P.curve.symm (P.target_eq ▸ P.curve.continuousOn_invFun)

/-- The curve parameter domain $\Gamma$ is nonempty. -/
theorem nonempty_source : P.curve.source.Nonempty := P.isConnected_source.1

/-- The ray domain $R$ is open in $\mathbb{R}$. -/
theorem isOpen_rayDomain : IsOpen P.rayDomain := by
  rw [rayDomain_def]; exact isOpenMap_fst _ P.curve.open_source

/-- The ray domain $R$ is bounded in $\mathbb{R}$. -/
theorem isBounded_rayDomain : Bornology.IsBounded P.rayDomain := by
  rw [rayDomain_def]; exact LipschitzWith.prod_fst.isBounded_image P.source_isBounded

/-- The ray domain $R$ is connected in $\mathbb{R}$. -/
theorem isConnected_rayDomain : IsConnected P.rayDomain := by
  rw [rayDomain_def]; exact P.isConnected_source.image Prod.fst continuous_fst.continuousOn

/-- The ray domain $R$ is nonempty. -/
theorem nonempty_rayDomain : P.rayDomain.Nonempty := P.isConnected_rayDomain.1

/-- The ray domain $R$ has finite Lebesgue measure. -/
theorem measure_rayDomain_lt_top : volume P.rayDomain < ⊤ := P.isBounded_rayDomain.measure_lt_top

/-- Lebesgue measure restricted to $R$ is finite. -/
instance instIsFiniteMeasureRestrictRayDomain : IsFiniteMeasure (volume.restrict P.rayDomain) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact P.measure_rayDomain_lt_top⟩

/-- Being an open bounded connected subset of $\mathbb{R}$, the ray domain $R$ is a nonempty open
interval $(a, b)$ with $a < b$. -/
theorem exists_Ioo_eq_rayDomain : ∃ a b : ℝ, a < b ∧ P.rayDomain = Set.Ioo a b := by
  have hb := P.isBounded_rayDomain.bddBelow; have ha := P.isBounded_rayDomain.bddAbove
  let a := sInf P.rayDomain; let b := sSup P.rayDomain
  have hsub : P.rayDomain ⊆ Set.Ioo a b := fun r hr ↦ by
    obtain ⟨ε, _, hball⟩ := Metric.isOpen_iff.mp P.isOpen_rayDomain r hr
    rw [Real.ball_eq_Ioo] at hball
    have h1 : r - ε / 2 ∈ P.rayDomain := hball (Set.mem_Ioo.mpr ⟨by linarith, by linarith⟩)
    have h2 : r + ε / 2 ∈ P.rayDomain := hball (Set.mem_Ioo.mpr ⟨by linarith, by linarith⟩)
    exact ⟨lt_of_le_of_lt (csInf_le hb h1) (by linarith),
      lt_of_lt_of_le (by linarith) (le_csSup ha h2)⟩
  obtain ⟨r₀, hr₀⟩ := P.nonempty_rayDomain
  exact ⟨a, b, lt_trans (hsub hr₀).1 (hsub hr₀).2,
    Subset.antisymm hsub (P.isConnected_rayDomain.Ioo_csInf_csSup_subset hb ha)⟩

/-- For every $r \in \mathbb{R}$, the ray slice $T(r)$ is open in $\mathbb{R}$. -/
theorem isOpen_raySlice (r : ℝ) : IsOpen (P.raySlice r) := by
  rw [raySlice_def]; exact P.curve.open_source.preimage (continuous_const.prodMk continuous_id)

/-- For every $r \in \mathbb{R}$, the ray slice $T(r)$ is bounded in $\mathbb{R}$. -/
theorem isBounded_raySlice (r : ℝ) : Bornology.IsBounded (P.raySlice r) := by
  rw [raySlice_def]
  exact (LipschitzWith.prod_snd.isBounded_image P.source_isBounded).subset
    fun t ht ↦ ⟨(r, t), ht, rfl⟩

/-- Every ray slice $T(r)$ has finite Lebesgue measure. -/
theorem measure_raySlice_lt_top (r : ℝ) : volume (P.raySlice r) < ⊤ :=
  (P.isBounded_raySlice r).measure_lt_top

/-- For $r \in R$, the ray slice $T(r)$ is nonempty. -/
theorem nonempty_raySlice {r : ℝ} (hr : r ∈ P.rayDomain) : (P.raySlice r).Nonempty := by
  rw [raySlice_def]; exact P.mem_rayDomain_iff.mp hr

/-- For $r \notin R$, the ray slice $T(r)$ is empty. -/
theorem raySlice_eq_empty_of_notMem_rayDomain {r : ℝ} (hr : r ∉ P.rayDomain) :
    P.raySlice r = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun t ht ↦
    hr (P.mem_rayDomain_iff.mpr ⟨t, P.mem_raySlice_iff.mp ht⟩)

/-- For $x \in \Omega$, $\rho(x) \in R$. -/
theorem rayInv_mem_rayDomain {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))) : P.rayInv x ∈ P.rayDomain := by
  rw [P.mem_rayDomain_iff, P.rayInv_apply]; exact ⟨(P.curve.symm x).2, P.symm_mapsTo_source hx⟩

/-- For $x \in \Omega$, $\tau(x) \in T(\rho(x))$. -/
theorem paramInv_mem_raySlice {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))) : P.paramInv x ∈ P.raySlice (P.rayInv x) :=
  P.mem_raySlice_iff.mpr (by rw [P.rayInv_apply, P.paramInv_apply]; exact P.symm_mapsTo_source hx)

/-- The image of $\Omega$ under $\rho$ equals $R$. -/
theorem image_rayInv_eq_rayDomain :
    P.rayInv '' (Ω : Set (EuclideanSpace ℝ (Fin 2))) = P.rayDomain := by
  rw [rayInv_def, ← Function.comp_def Prod.fst P.curve.symm, image_comp,
    P.symm_image_domain_eq_source, rayDomain_def]

/-- Reconstruction identity $\gamma(\rho(x), \tau(x)) = x$ for $x \in \Omega$. -/
theorem curve_rayInv_paramInv {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))) : P.curve (P.rayInv x, P.paramInv x) = x := by
  rw [P.rayInv_apply, P.paramInv_apply]; exact P.curve.right_inv (P.target_eq.symm ▸ hx)

/-- Left-inverse identity $\rho(\gamma(p)) = p_1$ for $p \in \Gamma$. -/
theorem rayInv_curve {p : ℝ × ℝ} (hp : p ∈ P.curve.source) : P.rayInv (P.curve p) = p.1 := by
  rw [rayInv_apply, P.curve.left_inv hp]

/-- Left-inverse identity $\tau(\gamma(p)) = p_2$ for $p \in \Gamma$. -/
theorem paramInv_curve {p : ℝ × ℝ} (hp : p ∈ P.curve.source) : P.paramInv (P.curve p) = p.2 := by
  rw [paramInv_apply, P.curve.left_inv hp]

/-- Spatial weight pullback identity $\widetilde{\zeta}(\gamma(p)) = \zeta(p)$ for $p \in
\Gamma$. -/
theorem spatialWeight_curve {p : ℝ × ℝ} (hp : p ∈ P.curve.source) :
    P.spatialWeight (P.curve p) = P.weight p := by
  rw [spatialWeight_apply, P.curve.left_inv hp]

/-- The inverse ray-index map $\rho$ is $\mathcal{C}^1$ on $\Omega$. -/
theorem contDiffOn_rayInv : ContDiffOn ℝ 1 P.rayInv (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [rayInv_def]; exact contDiff_fst.comp_contDiffOn P.contDiffOn_invFun

/-- The inverse curve-parameter map $\tau$ is $\mathcal{C}^1$ on $\Omega$. -/
theorem contDiffOn_paramInv : ContDiffOn ℝ 1 P.paramInv (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [paramInv_def]; exact contDiff_snd.comp_contDiffOn P.contDiffOn_invFun

/-- `P.curve` is differentiable at every $p \in \Gamma$. -/
theorem differentiableAt_curve {p : ℝ × ℝ} (hp : p ∈ P.curve.source) :
    DifferentiableAt ℝ P.curve p :=
  ((P.contDiffOn_toFun p hp).differentiableWithinAt one_ne_zero).differentiableAt
    (P.curve.open_source.mem_nhds hp)

/-- `P.curve.symm` is differentiable at every $x \in \Omega$. -/
theorem differentiableAt_curve_symm {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))) : DifferentiableAt ℝ P.curve.symm x :=
  ((P.contDiffOn_invFun x hx).differentiableWithinAt one_ne_zero).differentiableAt
    (Ω.isOpen.mem_nhds hx)

/-- `P.rayInv` is differentiable at every $x \in \Omega$. -/
theorem differentiableAt_rayInv {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))) : DifferentiableAt ℝ P.rayInv x := by
  rw [rayInv_def]; exact differentiableAt_fst.comp x (P.differentiableAt_curve_symm hx)

/-- `P.paramInv` is differentiable at every $x \in \Omega$. -/
theorem differentiableAt_paramInv {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))) : DifferentiableAt ℝ P.paramInv x := by
  rw [paramInv_def]; exact differentiableAt_snd.comp x (P.differentiableAt_curve_symm hx)

/-- Forward Jacobian determinant of `P.curve` is nonzero at every $p \in \Gamma$. -/
theorem planarJacDet_ne_zero {p : ℝ × ℝ} (hp : p ∈ P.curve.source) :
    planarJacDet P.curve p ≠ 0 :=
  planarJacDet_ne_zero_of_openPartialHomeomorph P.curve hp (P.differentiableAt_curve hp)
    (P.differentiableAt_curve_symm (P.target_eq ▸ P.curve.map_source hp))

/-- Inverse Jacobian determinant of `P.curve.symm` at $x \in \Omega$ equals
`(planarJacDet P.curve (P.curve.symm x))⁻¹`. -/
theorem planarInvJacDet_eq_inv {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    planarInvJacDet P.curve.symm x = (planarJacDet P.curve (P.curve.symm x))⁻¹ :=
  planarInvJacDet_symm_eq_inv P.curve (P.target_eq.symm ▸ hx)
    (P.differentiableAt_curve (P.symm_mapsTo_source hx)) (P.differentiableAt_curve_symm hx)

/-- Inverse Jacobian determinant of `P.curve.symm` is nonzero at every $x \in \Omega$. -/
theorem planarInvJacDet_ne_zero {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))) : planarInvJacDet P.curve.symm x ≠ 0 :=
  planarInvJacDet_symm_ne_zero P.curve (P.target_eq.symm ▸ hx)
    (P.differentiableAt_curve (P.symm_mapsTo_source hx)) (P.differentiableAt_curve_symm hx)

/-- Absolute value of the inverse Jacobian determinant is strictly positive on $\Omega$. -/
theorem abs_planarInvJacDet_pos {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))) : 0 < |planarInvJacDet P.curve.symm x| :=
  abs_pos.mpr (P.planarInvJacDet_ne_zero hx)

/-- Positive uniform lower and upper bounds on `|planarInvJacDet P.curve.symm x|` over $\Omega$. -/
theorem exists_abs_planarInvJacDet_bounds :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      |planarInvJacDet P.curve.symm x| ∈ Set.Icc c C := by
  obtain ⟨M₁, hM₁_pos, hM₁⟩ := P.jacDet_bdd; obtain ⟨M₂, _, hM₂⟩ := P.invJacDet_bdd
  refine ⟨M₁⁻¹, max M₁⁻¹ M₂, inv_pos.mpr hM₁_pos, le_max_left _ _, fun x hx ↦ ⟨?_, ?_⟩⟩
  · rw [P.planarInvJacDet_eq_inv hx, abs_inv]
    exact inv_anti₀ (abs_pos.mpr (P.planarJacDet_ne_zero (P.symm_mapsTo_source hx)))
      (hM₁ _ (P.symm_mapsTo_source hx))
  · exact (hM₂ x hx).trans (le_max_right _ _)

/-- Positive uniform lower and upper bounds on `P.spatialWeight` over $\Omega$. -/
theorem exists_spatialWeight_bounds :
    ∃ c C : ℝ, 0 < c ∧ c < C ∧ ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      P.spatialWeight x ∈ Set.Icc c C :=
  let ⟨c, C, hc, hC, hw⟩ := P.weight_bounds
  ⟨c, C, hc, hC, fun x hx ↦ P.spatialWeight_apply x ▸ hw _ (P.symm_mapsTo_source hx)⟩

/-- `P.spatialWeight x` is strictly positive for every $x \in \Omega$. -/
theorem spatialWeight_pos {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))) : 0 < P.spatialWeight x :=
  let ⟨_, _, hc, _, hw⟩ := P.exists_spatialWeight_bounds; lt_of_lt_of_le hc (hw x hx).1

/-- `P.spatialWeight` is almost everywhere strongly measurable on $\Omega$. -/
theorem aestronglyMeasurable_spatialWeight :
    AEStronglyMeasurable P.spatialWeight
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) := by
  rw [spatialWeight_def]
  exact (aemeasurable_restrict_of_measurable_subtype Ω.isOpen.measurableSet
    (P.weight_measurable.comp ((P.target_eq ▸ P.curve.continuousOn_invFun).mapsToRestrict
      P.symm_mapsTo_source).measurable)).aestronglyMeasurable

/-- Pulling back a function vanishing almost everywhere on $R$ along $\rho$ yields a function
vanishing almost everywhere on $\Omega$. -/
theorem pullback_ae_eq_zero_of_ae_eq_zero {g : ℝ → ℝ}
    (hg : g =ᵐ[volume.restrict P.rayDomain] 0) :
    (fun x ↦ g (P.rayInv x)) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))] 0 := by
  rw [Filter.EventuallyEq, ae_restrict_iff' P.isOpen_rayDomain.measurableSet, ae_iff] at hg
  obtain ⟨N, hN_sub, _, hN_zero⟩ := exists_measurable_superset_of_null hg
  have hprod : volume ((N ×ˢ (Set.univ : Set ℝ)) ∩ P.curve.source) = 0 :=
    measure_mono_null inter_subset_left
      (by rw [Measure.volume_eq_prod, Measure.prod_prod, hN_zero, zero_mul])
  have himg_zero : volume (P.curve '' ((N ×ˢ (Set.univ : Set ℝ)) ∩ P.curve.source)) = 0 :=
    volume_image_eq_zero_of_differentiableOn_planar
      (fun p hp ↦ (P.differentiableAt_curve hp.2).differentiableWithinAt) hprod
  rw [Filter.EventuallyEq, ae_restrict_iff' Ω.isOpen.measurableSet, ae_iff]
  refine measure_mono_null (fun x hx ↦ ?_) himg_zero
  obtain ⟨hxΩ, hxg⟩ := Classical.not_imp.mp hx
  exact ⟨P.curve.symm x, ⟨⟨hN_sub (P.rayInv_apply x ▸ fun h ↦
    hxg (h (P.rayInv_mem_rayDomain hxΩ))), mem_univ _⟩, P.symm_mapsTo_source hxΩ⟩,
    P.curve.right_inv (P.target_eq.symm ▸ hxΩ)⟩

/-- Almost-everywhere equality on $R$ pulls back along $\rho$ to almost-everywhere equality on
$\Omega$. -/
theorem pullback_ae_eq_of_ae_eq {g₁ g₂ : ℝ → ℝ} (hg : g₁ =ᵐ[volume.restrict P.rayDomain] g₂) :
    (fun x ↦ g₁ (P.rayInv x)) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))]
      (fun x ↦ g₂ (P.rayInv x)) :=
  (P.pullback_ae_eq_zero_of_ae_eq_zero (hg.mono fun _ hr ↦ sub_eq_zero.mpr hr)).mono
    fun _ hx ↦ sub_eq_zero.mp hx

/-- An almost-everywhere strongly measurable function $g$ on $R$ vanishes a.e. on $R$ if and only
if $g \circ \rho$ vanishes a.e. on $\Omega$. -/
theorem pullback_ae_eq_zero_iff {g : ℝ → ℝ}
    (hg : AEStronglyMeasurable g (volume.restrict P.rayDomain)) :
    (fun x ↦ g (P.rayInv x)) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))] 0 ↔
      g =ᵐ[volume.restrict P.rayDomain] 0 := by
  refine ⟨fun hpull ↦ ?_, P.pullback_ae_eq_zero_of_ae_eq_zero⟩
  let g₀ : ℝ → ℝ := hg.mk g
  have hpull₀ : (fun x ↦ g₀ (P.rayInv x)) =ᵐ[volume.restrict (Ω : Set _)] 0 :=
    (P.pullback_ae_eq_of_ae_eq hg.ae_eq_mk.symm).trans hpull
  rw [Filter.EventuallyEq, ae_restrict_iff' Ω.isOpen.measurableSet, ae_iff] at hpull₀
  let S₀ : Set (ℝ × ℝ) := {p ∈ P.curve.source | g₀ p.1 ≠ 0}
  have hS₀_meas : MeasurableSet S₀ := P.curve.open_source.measurableSet.inter
    ((hg.stronglyMeasurable_mk.measurable.comp measurable_fst)
      (measurableSet_singleton 0).compl)
  let Z : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | ¬(x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) → g₀ (P.rayInv x) = 0)}
  have hS₀_sub : S₀ ⊆ P.curve.symm '' Z := by
    rintro p ⟨hp, hgp⟩
    refine ⟨P.curve p, fun h ↦ hgp ?_, P.curve.left_inv hp⟩
    have h0 := h (P.target_eq ▸ P.curve.map_source hp); rwa [P.rayInv_curve hp] at h0
  have hS₀_zero : volume S₀ = 0 := measure_mono_null hS₀_sub
    (volume_image_eq_zero_of_differentiableOn_planar_inv (fun x hx ↦
      (P.differentiableAt_curve_symm (Classical.not_imp.mp hx).1).differentiableWithinAt) hpull₀)
  rw [Measure.volume_eq_prod, Measure.prod_apply hS₀_meas,
    lintegral_eq_zero_iff (measurable_measure_prodMk_left hS₀_meas)] at hS₀_zero
  refine hg.ae_eq_mk.trans ?_
  rw [Filter.EventuallyEq, ae_restrict_iff' P.isOpen_rayDomain.measurableSet]
  filter_upwards [hS₀_zero] with r hr hrR
  by_contra hne
  have hslice : Prod.mk r ⁻¹' S₀ = P.raySlice r := Set.ext fun t ↦
    ⟨fun h ↦ P.mem_raySlice_iff.mpr h.1, fun ht ↦ ⟨P.mem_raySlice_iff.mp ht, hne⟩⟩
  exact ((P.isOpen_raySlice r).measure_pos volume (P.nonempty_raySlice hrR)).ne' (hslice ▸ hr)

/-- Outside the ray domain $R$, $T(r) = \emptyset$ and $[\mathfrak{p} f](r) = 0$. -/
theorem eval_eq_zero_of_notMem_rayDomain (f : 𝓓(Ω, ℝ)) {r : ℝ} (hr : r ∉ P.rayDomain) :
    P.eval f r = 0 := by
  rw [P.eval_apply, P.raySlice_eq_empty_of_notMem_rayDomain hr, Measure.restrict_empty,
    integral_zero_measure]

end SingleProjectionOperator

end Papers.arxiv_2510_07480
