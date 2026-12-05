module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvester G. A. Borsboom, Hessel B.
   Posthuma, "Global Gauge Symmetries and Spatial Asymptotic Boundary Conditions in Yang-Mills
   Theory", arXiv:2502.16151, https://arxiv.org/abs/2502.16151v4, DOI:
   https://doi.org/10.21468/SciPostPhys.20.6.185. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_16151.FormHodgeConformal
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import TauCeti.Geometry.Manifold.Orientation.Pullback
public import TauCeti.Geometry.Manifold.Riemannian.Conformal

/-!
# Conformal Scaling of the Hodge Star

Formalization of the manifold conformal Hodge star scaling law in Section 4.2
(`SciPostversion2__1_.tex:483-490`) of Borsboom and Posthuma (`arXiv:2502.16151v4`):

* `hodgeStar_rescale`, `hodgeStar_rescale_zero_three`, `hodgeStar_rescale_one_three`:
  conformal scaling `*_{K² g} = K^{m - 2k} *_g` (`m = 3`, `k = 0, 1`).
-/

public section

noncomputable section

open Bundle Manifold Metric Module Set
open scoped ContDiff Manifold RealInnerProductSpace

namespace Papers.arxiv_2502_16151

section ConformalHodgeScaling

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Pull back a manifold orientation to `TauCeti.WithMetric g`. -/
abbrev withMetricOrientation [FiniteDimensional ℝ E]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) {m : ℕ}
    [Fact (Module.finrank ℝ E = m)] (o : TauCeti.Manifold.Orientation I M (Fin m)) :
    TauCeti.Manifold.Orientation I (TauCeti.WithMetric g) (Fin m) :=
  o.pullback TauCeti.WithMetric.contMDiff_ofWithMetric
    (fun y ↦ ⟨ContinuousLinearEquiv.refl ℝ _, (TauCeti.WithMetric.mfderiv_ofWithMetric y).symm⟩)
    ((Fintype.card_fin m).trans (Fact.out : Module.finrank ℝ E = m).symm)

/-- Pull back a smooth `k`-form on `M` to `TauCeti.WithMetric g`. -/
abbrev toWithMetricForm
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) {k : ℕ}
    (φ : TauCeti.SmoothForm I M ℝ k) : TauCeti.SmoothForm I (TauCeti.WithMetric g) ℝ k :=
  TauCeti.SmoothForm.mpullback TauCeti.WithMetric.ofWithMetric
    TauCeti.WithMetric.contMDiff_ofWithMetric φ

/-- **Manifold conformal scaling of the Hodge star**: for a smooth positive conformal factor `K`
and rescaled metric `g' = K² g`, on `k`-forms (`k + l = m`), `*_{K² g} φ = K^(m - 2k) • *_g φ`. -/
theorem hodgeStar_rescale [FiniteDimensional ℝ E]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (K : M → ℝ) (hK : ContMDiff I 𝓘(ℝ) ∞ K) (hK_pos : ∀ x, 0 < K x)
    {m k l : ℕ} [Fact (Module.finrank ℝ E = m)] (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (φ : TauCeti.SmoothForm I M ℝ k) (x : M) :
    let g' := g.rescale (fun y ↦ K y ^ 2) (hK.pow 2) (fun y ↦ sq_pos_of_pos (hK_pos y))
    (TauCeti.RoughForm.hodgeStar (withMetricOrientation g' o) hkl (toWithMetricForm g' φ).1)
        (TauCeti.WithMetric.toWithMetric g' x) = (K x) ^ ((m : ℤ) - 2 * (k : ℤ)) •
      (TauCeti.RoughForm.hodgeStar (withMetricOrientation g o) hkl (toWithMetricForm g φ).1)
        (TauCeti.WithMetric.toWithMetric g x) := by
  dsimp only; set g' := g.rescale (fun y ↦ K y ^ 2) (hK.pow 2) (fun y ↦ sq_pos_of_pos (hK_pos y))
  have hdim : Fintype.card (Fin m) = Module.finrank ℝ E :=
    (Fintype.card_fin m).trans (Fact.out : Module.finrank ℝ E = m).symm
  set o₁ := withMetricOrientation g o; set o₂ := withMetricOrientation g' o
  set x₁ := TauCeti.WithMetric.toWithMetric g x; set x₂ := TauCeti.WithMetric.toWithMetric g' x
  have : Fact (m = m) := ⟨rfl⟩
  have : Fact (Module.finrank ℝ (TangentSpace I x₁) = m) :=
    ⟨(o₁.fact_finrank_tangentSpace x₁).out.trans Fact.out⟩
  have : Fact (Module.finrank ℝ (TangentSpace I x₂) = m) :=
    ⟨(o₂.fact_finrank_tangentSpace x₂).out.trans Fact.out⟩
  let Φ := TauCeti.WithMetric.diffeomorphWithMetric g g' ∞
  let e : TangentSpace I x₁ ≃L[ℝ] TangentSpace I x₂ := Φ.mfderivToContinuousLinearEquiv (by simp) x₁
  have he_apply (u : TangentSpace I x₁) : e u = u :=
    (DFunLike.congr_fun (Diffeomorph.mfderivToContinuousLinearEquiv_coe Φ (by simp)) u).trans
      (DFunLike.congr_fun (TauCeti.WithMetric.mfderiv_diffeomorphWithMetric (g := g) g' ∞ x₁) u)
  have he_inner (u v : TangentSpace I x₁) : ⟪e u, e v⟫ = K x ^ 2 * ⟪u, v⟫ := by
    rw [TauCeti.WithMetric.inner_rescale x₂ (e u) (e v), TauCeti.WithMetric.inner_def x₁ u v]
    have hmf (w : TangentSpace I x₁) : mfderiv I I TauCeti.WithMetric.ofWithMetric x₂ (e w) =
        mfderiv I I TauCeti.WithMetric.ofWithMetric x₁ w := by
      rw [TauCeti.WithMetric.mfderiv_ofWithMetric, TauCeti.WithMetric.mfderiv_ofWithMetric,
        he_apply]; rfl
    rw [hmf u, hmf v]
  have ho_map : Orientation.map (Fin m) e.toLinearEquiv (o₁.orientationAt x₁) =
      o₂.orientationAt x₂ := by
    have h1 := TauCeti.Manifold.Orientation.map_orientationAt_pullback o
      TauCeti.WithMetric.contMDiff_ofWithMetric (fun y ↦ ⟨ContinuousLinearEquiv.refl ℝ _,
        (TauCeti.WithMetric.mfderiv_ofWithMetric (g := g) y).symm⟩) hdim x₁
      (ContinuousLinearEquiv.refl ℝ _) (TauCeti.WithMetric.mfderiv_ofWithMetric (g := g) x₁).symm
    have h2 := TauCeti.Manifold.Orientation.map_orientationAt_pullback o
      TauCeti.WithMetric.contMDiff_ofWithMetric (fun y ↦ ⟨ContinuousLinearEquiv.refl ℝ _,
        (TauCeti.WithMetric.mfderiv_ofWithMetric (g := g') y).symm⟩) hdim x₂
      (ContinuousLinearEquiv.refl ℝ _) (TauCeti.WithMetric.mfderiv_ofWithMetric (g := g') x₂).symm
    exact (congrArg (fun L ↦ Orientation.map (Fin m) L (o₁.orientationAt x₁))
      (LinearEquiv.ext he_apply)).trans
      (h1.trans (h2.symm.trans (Equiv.congr_fun (Orientation.map_refl (Fin m)) _)))
  have hφ_eq : ((toWithMetricForm g' φ).1 x₂).compContinuousLinearMap e.toContinuousLinearMap =
      (toWithMetricForm g φ).1 x₁ := by
    ext w; rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,
      TauCeti.SmoothForm.mpullback_apply, TauCeti.SmoothForm.mpullback_apply]
    simp only [TauCeti.WithMetric.mfderiv_ofWithMetric, Function.comp_apply]
    exact congrArg _ (funext fun i ↦ he_apply (w i))
  rw [TauCeti.RoughForm.hodgeStar_apply, TauCeti.RoughForm.hodgeStar_apply,
    formHodgeStar_conformal_rescale (hkl.trans (o₁.fact_finrank_tangentSpace x₁).out.symm)
      (hkl.trans (o₂.fact_finrank_tangentSpace x₂).out.symm)
      (o₁.orientationAt x₁) (o₂.orientationAt x₂) e (hK_pos x) he_inner ho_map, hφ_eq]
  ext v; simp only [ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, smul_eq_mul]
  exact congrArg (_ * ·) (congrArg _ (funext fun i ↦
    ((e.apply_symm_apply (v i)).symm.trans (he_apply (e.symm (v i)))).symm))

/-- Conformal volume-form scaling in dimension `3`: `*_{K² g} f = K³ • *_g f`. -/
theorem hodgeStar_rescale_zero_three [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (K : M → ℝ) (hK : ContMDiff I 𝓘(ℝ) ∞ K) (hK_pos : ∀ x, 0 < K x)
    (o : TauCeti.Manifold.Orientation I M (Fin 3)) (φ : TauCeti.SmoothForm I M ℝ 0) (x : M) :
    let g' := g.rescale (fun y ↦ K y ^ 2) (hK.pow 2) (fun y ↦ sq_pos_of_pos (hK_pos y))
    (TauCeti.RoughForm.hodgeStar (withMetricOrientation g' o) (by norm_num : 0 + 3 = 3)
        (toWithMetricForm g' φ).1) (TauCeti.WithMetric.toWithMetric g' x) =
      (K x) ^ (3 : ℕ) • (TauCeti.RoughForm.hodgeStar (withMetricOrientation g o)
        (by norm_num : 0 + 3 = 3) (toWithMetricForm g φ).1) (TauCeti.WithMetric.toWithMetric g x) :=
  by simpa using hodgeStar_rescale g K hK hK_pos o (by norm_num : 0 + 3 = 3) φ x

/-- Conformal 1-form Hodge star scaling in dimension `3`: `*_{K² g} ℰ = K • *_g ℰ`, so
`E = *_g ℰ` and `Ê = *_{K² g} ℰ` satisfy `Ê = K⁻¹ E` when `g` is the compactified metric and
`K² g` is the physical metric. -/
theorem hodgeStar_rescale_one_three [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (K : M → ℝ) (hK : ContMDiff I 𝓘(ℝ) ∞ K) (hK_pos : ∀ x, 0 < K x)
    (o : TauCeti.Manifold.Orientation I M (Fin 3)) (φ : TauCeti.SmoothForm I M ℝ 1) (x : M) :
    let g' := g.rescale (fun y ↦ K y ^ 2) (hK.pow 2) (fun y ↦ sq_pos_of_pos (hK_pos y))
    (TauCeti.RoughForm.hodgeStar (withMetricOrientation g' o) (by norm_num : 1 + 2 = 3)
        (toWithMetricForm g' φ).1) (TauCeti.WithMetric.toWithMetric g' x) =
      K x • (TauCeti.RoughForm.hodgeStar (withMetricOrientation g o) (by norm_num : 1 + 2 = 3)
        (toWithMetricForm g φ).1) (TauCeti.WithMetric.toWithMetric g x) := by
  simpa using hodgeStar_rescale g K hK hK_pos o (by norm_num : 1 + 2 = 3) φ x
end ConformalHodgeScaling

end Papers.arxiv_2502_16151
