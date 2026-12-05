module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis J. Alias, Josue Melendez, Matias
   Navarro, Didier A. Solis, "Codimension two spacelike submanifolds into null hypersurfaces of
   generalized Robertson-Walker spacetimes", arXiv:2508.13852, https://arxiv.org/abs/2508.13852v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.ConformalCompleteness
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2508_13852.LightlikeCylinder
public import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
public import TauCeti.Geometry.Manifold.Riemannian.WarpedProd
public import TauCeti.Geometry.Sphere.Connected

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Prod

/-!
# Warped-Product Realizations in the Lightlike Cylinder (`arXiv:2508.13852`, Section 5)

Completeness and isometric immersion of warped products `ℝ ×_f 𝕊^{n-1}` into the lightlike
cylinder `Λ⁺ × ℝ ⊂ L^{n+2}` (`Example 5.2`), sharpness of the Aviles–McOwen growth bound at
`f(t) = t² + 1`, and global conformal triviality for bounded `f` (`Remark 5.3`).

## Main declarations

- `warpedRealSphereMetric`, `properSpace_withMetric_warpedProd_real_sphere`,
  `completeSpace_withMetric_warpedProd_real_sphere`.
- `lightlikeCylinderWarpedMap`, `lightlikeCylinderWarpedMap_mem_lightlikeCylinder`,
  `ex_5_2_isSpacelikeIsometricImmersion`, `ex_5_2_conformal_of_growth`,
  `ex_5_2_sharpness_sq_add_one`.
- `rem_5_3_bounded_above`: global conformal diffeomorphism onto `𝕊^{n-1} × ℝ` when `f` is
  bounded above.
-/

public section

noncomputable section

open Bundle Filter Function Manifold MeasureTheory Module Set TauCeti TauCeti.Manifold
  TopologicalSpace
open scoped ContDiff ENNReal EuclideanSpace InnerProductSpace Manifold NNReal TauCeti Topology

namespace Papers.arxiv_2508_13852

section Example52

private lemma isRiemannianManifold_withMetric
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [T3Space M] [PreconnectedSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    [instM : MetricSpace (WithMetric g)]
    (hM : instM = RiemannianGeometry.withMetricMetricSpace (I := I) g) :
    IsRiemannianManifold I (WithMetric g) := by
  refine ⟨fun x y ↦ ?_⟩
  rw [hM]
  rfl

/-- The warped product Riemannian metric `dt² + f(t)² g_{𝕊^m}` on `ℝ × 𝕊^m`. -/
def warpedRealSphereMetric (m : ℕ) (f : ℝ → ℝ)
    (hf : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ t : ℝ, 0 < f t) :
    ContMDiffRiemannianMetric (𝓘(ℝ, ℝ).prod (𝓡 m)) ∞
      (ℝ × EuclideanSpace ℝ (Fin m))
      (fun p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ↦
        TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) p) :=
  ((riemannianMetricVectorSpace ℝ).ofLE (n := ω) le_top).warpedProdTangentSpace
    f hf (fun t ↦ (hf_pos t).ne')
    ((TauCeti.sphereRoundMetric (E := EuclideanSpace ℝ (Fin (m + 1))) (n := m)).ofLE
      (n := ω) le_top)

/-- Unfolding lemma for `warpedRealSphereMetric`. -/
lemma warpedRealSphereMetric_def (m : ℕ) (f : ℝ → ℝ)
    (hf : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ t : ℝ, 0 < f t) :
    warpedRealSphereMetric m f hf hf_pos =
      ((riemannianMetricVectorSpace ℝ).ofLE (n := ω) le_top).warpedProdTangentSpace
        f hf (fun t ↦ (hf_pos t).ne')
        ((TauCeti.sphereRoundMetric (E := EuclideanSpace ℝ (Fin (m + 1))) (n := m)).ofLE
          (n := ω) le_top) := by
  rfl

/-- Fiberwise inner product evaluation for `warpedRealSphereMetric`. -/
@[simp, grind =]
lemma warpedRealSphereMetric_inner (m : ℕ) (f : ℝ → ℝ)
    (hf : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ t : ℝ, 0 < f t)
    (p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
    (v w : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) p) :
    (warpedRealSphereMetric m f hf hf_pos).inner p v w =
      NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p v).1 *
          NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p w).1 +
        f p.1 ^ 2 *
          inner ℝ (mvfderiv (𝓡 m) ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 →
            EuclideanSpace ℝ (Fin (m + 1))) p.2 (tangentSpaceProdEquiv p v).2)
            (mvfderiv (𝓡 m) ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 →
              EuclideanSpace ℝ (Fin (m + 1))) p.2 (tangentSpaceProdEquiv p w).2) := by
  rw [warpedRealSphereMetric_def, Bundle.ContMDiffRiemannianMetric.warpedProdTangentSpace_inner,
    Bundle.ContMDiffRiemannianMetric.ofLE_inner, Bundle.ContMDiffRiemannianMetric.ofLE_inner,
    TauCeti.sphereRoundMetric_inner]
  have h1 : (riemannianMetricVectorSpace ℝ).inner p.1
      (tangentSpaceProdEquiv p v).1 (tangentSpaceProdEquiv p w).1 =
      NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p v).1 *
        NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p w).1 := by
    change inner ℝ (NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p v).1)
      (NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p w).1) = _
    rw [Real.inner_apply]
  rw [h1]

private lemma norm_mvfderiv_fst_ofWithMetric_le (m : ℕ)
    (g : ContMDiffRiemannianMetric (𝓘(ℝ, ℝ).prod (𝓡 m)) ∞ (ℝ × EuclideanSpace ℝ (Fin m))
      (fun p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ↦
        TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) p))
    (hg_lb : ∀ (p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
      (v : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) p),
      NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p v).1 ^ 2 ≤ g.inner p v v)
    (p : WithMetric g) (v : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) p) :
    ‖mvfderiv (𝓘(ℝ, ℝ).prod (𝓡 m))
      (Prod.fst ∘ (WithMetric.ofWithMetric : WithMetric g → _)) p v‖ₑ ≤
      (1 : ℝ≥0) * ‖v‖ₑ := by
  rw [ENNReal.coe_one, one_mul, ← ofReal_norm, ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have hmv : mvfderiv (𝓘(ℝ, ℝ).prod (𝓡 m))
      (Prod.fst ∘ (WithMetric.ofWithMetric : WithMetric g → _)) p v =
      NormedSpace.fromTangentSpace p.ofWithMetric.1
        (tangentSpaceProdEquiv p.ofWithMetric
          (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓘(ℝ, ℝ).prod (𝓡 m))
            WithMetric.ofWithMetric p v)).1 := by
    rw [WithMetric.mvfderiv_comp_ofWithMetric_apply]
    change mvfderiv (𝓘(ℝ, ℝ).prod (𝓡 m)) (id ∘ Prod.fst) p.ofWithMetric _ = _
    rw [(hasDerivAt_id p.ofWithMetric.1).mvfderiv_comp_fst_apply (J := 𝓡 m), smul_eq_mul, mul_one,
      TauCeti.Manifold.tangentSpaceProdEquiv_apply]
  rw [hmv, ← real_inner_self_eq_norm_sq v, WithMetric.inner_def, Real.norm_eq_abs, sq_abs]
  exact hg_lb p.ofWithMetric
    (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓘(ℝ, ℝ).prod (𝓡 m)) WithMetric.ofWithMetric p v)

private theorem properSpace_withMetric_warpedProd_real_sphere_aux (m : ℕ) (hm : 1 ≤ m)
    (g : ContMDiffRiemannianMetric (𝓘(ℝ, ℝ).prod (𝓡 m)) ∞ (ℝ × EuclideanSpace ℝ (Fin m))
      (fun p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ↦
        TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) p))
    (hg_lb : ∀ (p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
      (v : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) p),
      NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p v).1 ^ 2 ≤ g.inner p v v) :
    let _ : NeZero m := ⟨by omega⟩
    let _ : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :=
      TauCeti.connectedSpace_sphere m
    let _ : MetricSpace (WithMetric g) :=
      RiemannianGeometry.withMetricMetricSpace (I := 𝓘(ℝ, ℝ).prod (𝓡 m)) g
    ProperSpace (WithMetric g) := by
  intro _ _ _
  have _ : IsRiemannianManifold (𝓘(ℝ, ℝ).prod (𝓡 m)) (WithMetric g) :=
    isRiemannianManifold_withMetric g rfl
  have h_fst_sm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 m)) 𝓘(ℝ, ℝ) 1
      (Prod.fst ∘ (WithMetric.ofWithMetric : WithMetric g → _)) :=
    contMDiff_fst.comp (WithMetric.contMDiff_ofWithMetric (g := g))
  have h_lip : ∀ (x y : WithMetric g),
      edist x.ofWithMetric.1 y.ofWithMetric.1 ≤ edist x y := fun x y ↦ by
    rw [IsRiemannianManifold.out (I := 𝓘(ℝ, ℝ).prod (𝓡 m)) x y]
    have hle := TauCeti.Manifold.edist_le_mul_riemannianEDist h_fst_sm one_ne_zero
      (norm_mvfderiv_fst_ofWithMetric_le m g hg_lb) x y
    simpa only [Function.comp_apply, ENNReal.coe_one, one_mul] using hle
  refine ⟨fun p r ↦ ?_⟩
  have _ : CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
  have hK : IsCompact ((WithMetric.homeomorph g).symm ''
      (Metric.closedBall p.ofWithMetric.1 r ×ˢ Set.univ)) :=
    ((isCompact_closedBall p.ofWithMetric.1 r).prod isCompact_univ).image
      (WithMetric.homeomorph g).symm.continuous
  refine hK.of_isClosed_subset Metric.isClosed_closedBall fun q hq ↦ ?_
  refine ⟨q.ofWithMetric, ⟨?_, mem_univ _⟩, by simp only [WithMetric.coe_homeomorph_symm,
    WithMetric.toWithMetric_ofWithMetric]⟩
  rw [Metric.mem_closedBall, dist_comm, dist_edist] at hq ⊢
  exact (ENNReal.toReal_mono (edist_ne_top p q)
    (by simpa only [edist_comm] using h_lip q p)).trans hq

/-- Canonical `MetricSpace` structure on `WithMetric (warpedRealSphereMetric m f hf hf_pos)` for
`1 ≤ m`. -/
@[reducible]
def warpedRealSphereMetricSpace (m : ℕ) (hm : 1 ≤ m) (f : ℝ → ℝ)
    (hf : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ t : ℝ, 0 < f t) :
    MetricSpace (WithMetric (warpedRealSphereMetric m f hf hf_pos)) :=
  let _ : NeZero m := ⟨by omega⟩
  let _ : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :=
    TauCeti.connectedSpace_sphere m
  RiemannianGeometry.withMetricMetricSpace (I := 𝓘(ℝ, ℝ).prod (𝓡 m))
    (warpedRealSphereMetric m f hf hf_pos)

/-- **O'Neill Lemma 7.40 (properness)**: `WithMetric (warpedRealSphereMetric m f hf hf_pos)`
is a proper metric space for `m ≥ 1` and any smooth positive warping function `f`. -/
theorem properSpace_withMetric_warpedProd_real_sphere (m : ℕ) (hm : 1 ≤ m)
    (f : ℝ → ℝ) (hf : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ t : ℝ, 0 < f t) :
    let _ : MetricSpace (WithMetric (warpedRealSphereMetric m f hf hf_pos)) :=
      warpedRealSphereMetricSpace m hm f hf hf_pos
    ProperSpace (WithMetric (warpedRealSphereMetric m f hf hf_pos)) := by
  intro _
  let _ : NeZero m := ⟨by omega⟩
  let _ : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :=
    TauCeti.connectedSpace_sphere m
  refine properSpace_withMetric_warpedProd_real_sphere_aux m hm _ fun p v ↦ ?_
  rw [warpedRealSphereMetric_inner]
  have hnonneg : 0 ≤ f p.1 ^ 2 *
      inner ℝ (mvfderiv (𝓡 m) ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 →
        EuclideanSpace ℝ (Fin (m + 1))) p.2 (tangentSpaceProdEquiv p v).2)
        (mvfderiv (𝓡 m) ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 →
          EuclideanSpace ℝ (Fin (m + 1))) p.2 (tangentSpaceProdEquiv p v).2) :=
    mul_nonneg (sq_nonneg _) real_inner_self_nonneg
  nlinarith

/-- **O'Neill Lemma 7.40 (completeness)**: `WithMetric (warpedRealSphereMetric m f hf hf_pos)`
is complete for `m ≥ 1` and every smooth positive warping function `f`. -/
theorem completeSpace_withMetric_warpedProd_real_sphere (m : ℕ) (hm : 1 ≤ m)
    (f : ℝ → ℝ) (hf : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ t : ℝ, 0 < f t) :
    let _ : MetricSpace (WithMetric (warpedRealSphereMetric m f hf hf_pos)) :=
      warpedRealSphereMetricSpace m hm f hf hf_pos
    CompleteSpace (WithMetric (warpedRealSphereMetric m f hf hf_pos)) := by
  intro _
  have _ : ProperSpace (WithMetric (warpedRealSphereMetric m f hf hf_pos)) :=
    properSpace_withMetric_warpedProd_real_sphere m hm f hf hf_pos
  infer_instance

/-- The Example 5.2 immersion `(t, q) ↦ (f t, f t * q, t)` from `ℝ × 𝕊^m` into
`ℝ × EuclideanSpace ℝ (Fin (m + 2))`. -/
def lightlikeCylinderWarpedMap (m : ℕ) (f : ℝ → ℝ)
    (p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    ℝ × EuclideanSpace ℝ (Fin (m + 2)) :=
  (f p.1, WithLp.toLp 2 (Fin.snoc (fun k : Fin (m + 1) ↦
    f p.1 * (p.2 : EuclideanSpace ℝ (Fin (m + 1))) k) p.1))

/-- Unfolding lemma for `lightlikeCylinderWarpedMap`. -/
lemma lightlikeCylinderWarpedMap_def (m : ℕ) (f : ℝ → ℝ)
    (p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    lightlikeCylinderWarpedMap m f p =
      (f p.1, WithLp.toLp 2 (Fin.snoc (fun k : Fin (m + 1) ↦
        f p.1 * (p.2 : EuclideanSpace ℝ (Fin (m + 1))) k) p.1)) := by rfl

/-- Evaluation lemma for `lightlikeCylinderWarpedMap`. -/
@[simp, grind =]
lemma lightlikeCylinderWarpedMap_apply (m : ℕ) (f : ℝ → ℝ)
    (t : ℝ) (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    lightlikeCylinderWarpedMap m f (t, q) =
      (f t, WithLp.toLp 2 (Fin.snoc (fun k : Fin (m + 1) ↦
        f t * (q : EuclideanSpace ℝ (Fin (m + 1))) k) t)) := by rfl

/-- `lightlikeCylinderWarpedMap m f` lands in `lightlikeCylinder (m + 1)` whenever `f > 0`. -/
theorem lightlikeCylinderWarpedMap_mem_lightlikeCylinder (m : ℕ) (f : ℝ → ℝ)
    (hf_pos : ∀ t : ℝ, 0 < f t)
    (p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    lightlikeCylinderWarpedMap m f p ∈ lightlikeCylinder (m + 1) := by
  rw [lightlikeCylinderWarpedMap_def, mem_lightlikeCylinder]
  refine ⟨?_, hf_pos p.1⟩
  have hnorm : ∑ i : Fin (m + 1), ((p.2 : EuclideanSpace ℝ (Fin (m + 1))) i) ^ 2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, ← dist_zero_right, Metric.mem_sphere.mp p.2.2]
    norm_num
  simp only [Fin.snoc_castSucc, mul_pow, ← Finset.mul_sum, hnorm, mul_one]

private lemma lightlikeCylinderWarpedMap_eq_snoc (m : ℕ) (f : ℝ → ℝ) :
    lightlikeCylinderWarpedMap m f = fun p ↦
      (f p.1, snocCLE (m + 1) (f p.1 • (p.2 : EuclideanSpace ℝ (Fin (m + 1))), p.1)) := by
  funext p
  rw [lightlikeCylinderWarpedMap_def, snocCLE_def]
  rfl

private lemma lightlikeCylinderWarpedMap_contMDiff (m : ℕ)
    (f : ℝ → ℝ) (hf : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ f) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 m)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (m + 2))) ∞
      (lightlikeCylinderWarpedMap m f) := by
  let E_S := EuclideanSpace ℝ (Fin (m + 1))
  have hq_sm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 m)) 𝓘(ℝ, E_S) ∞
      (fun p : ℝ × Metric.sphere (0 : E_S) 1 ↦ (p.2 : E_S)) :=
    contMDiff_coe_sphere.comp contMDiff_snd
  have hf_fst_sm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 m)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × Metric.sphere (0 : E_S) 1 ↦ f p.1) :=
    hf.comp contMDiff_fst
  rw [lightlikeCylinderWarpedMap_eq_snoc]
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 m)) 𝓘(ℝ, E_S × ℝ) ∞
      (fun p : ℝ × Metric.sphere (0 : E_S) 1 ↦ (f p.1 • (p.2 : E_S), p.1)) :=
    (hf_fst_sm.smul hq_sm).prodMk_space contMDiff_fst
  exact hf_fst_sm.prodMk_space
    ((snocCLE (m + 1)).toContinuousLinearMap.contDiff.contMDiff.comp h1)

private lemma lightlikeCylinderWarpedMap_eval_mfderiv (m : ℕ)
    (f : ℝ → ℝ) (hf : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ f)
    (p₀ : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
    (w : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) p₀) :
    let s := NormedSpace.fromTangentSpace p₀.1 (tangentSpaceProdEquiv p₀ w).1
    let dq := mvfderiv (𝓡 m)
      ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 →
        EuclideanSpace ℝ (Fin (m + 1))) p₀.2 (tangentSpaceProdEquiv p₀ w).2
    (mvfderiv (𝓘(ℝ, ℝ).prod (𝓡 m)) (lightlikeCylinderWarpedMap m f) p₀ w).1 =
      s * deriv f p₀.1 ∧
    (snocCLE (m + 1)).symm
      (mvfderiv (𝓘(ℝ, ℝ).prod (𝓡 m)) (lightlikeCylinderWarpedMap m f) p₀ w).2 =
      ((s * deriv f p₀.1) • (p₀.2 : EuclideanSpace ℝ (Fin (m + 1))) + f p₀.1 • dq, s) := by
  intro s dq
  let E_S := EuclideanSpace ℝ (Fin (m + 1))
  let E_n := EuclideanSpace ℝ (Fin (m + 2))
  have hfd : HasDerivAt f (deriv f p₀.1) p₀.1 :=
    ((contMDiffAt_iff_contDiffAt.mp (hf p₀.1)).differentiableAt (by simp)).hasDerivAt
  have hfst_d : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 m)) 𝓘(ℝ)
      (fun y : ℝ × Metric.sphere (0 : E_S) 1 ↦ f y.1) p₀ :=
    ((hf.comp contMDiff_fst) p₀).mdifferentiableAt (by simp)
  have hq_d : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 m)) 𝓘(ℝ, E_S)
      (fun y : ℝ × Metric.sphere (0 : E_S) 1 ↦ (y.2 : E_S)) p₀ :=
    ((contMDiff_coe_sphere (m := ∞).comp contMDiff_snd) p₀).mdifferentiableAt (by simp)
  have hpair_d : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 m)) 𝓘(ℝ, E_S × ℝ)
      (fun y : ℝ × Metric.sphere (0 : E_S) 1 ↦ (f y.1 • (y.2 : E_S), y.1)) p₀ :=
    (hfst_d.smul hq_d).prodMk_space mdifferentiableAt_fst
  have hraw_d : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 m)) 𝓘(ℝ, ℝ × E_n)
      (lightlikeCylinderWarpedMap m f) p₀ :=
    ((lightlikeCylinderWarpedMap_contMDiff m f hf) p₀).mdifferentiableAt (by simp)
  have h1 : mvfderiv (𝓘(ℝ, ℝ).prod (𝓡 m)) (fun y : ℝ × Metric.sphere (0 : E_S) 1 ↦ f y.1) p₀ w =
      s * deriv f p₀.1 := by
    change mvfderiv (𝓘(ℝ, ℝ).prod (𝓡 m)) (f ∘ Prod.fst) p₀ w = _
    rw [hfd.mvfderiv_comp_fst_apply (J := 𝓡 m) w, smul_eq_mul]
    dsimp only [s]; rw [TauCeti.Manifold.tangentSpaceProdEquiv_apply]
  have h2 : mvfderiv (𝓘(ℝ, ℝ).prod (𝓡 m))
      (fun y : ℝ × Metric.sphere (0 : E_S) 1 ↦ (y.2 : E_S)) p₀ w = dq := by
    change mvfderiv (𝓘(ℝ, ℝ).prod (𝓡 m))
      (((↑) : Metric.sphere (0 : E_S) 1 → E_S) ∘ Prod.snd) p₀ w = _
    rw [TauCeti.mvfderiv_comp_snd_apply]
    dsimp only [dq]; rw [TauCeti.Manifold.tangentSpaceProdEquiv_apply]
  have h3 : mvfderiv (𝓘(ℝ, ℝ).prod (𝓡 m))
      (fun y : ℝ × Metric.sphere (0 : E_S) 1 ↦ f y.1 • (y.2 : E_S)) p₀ w =
      (s * deriv f p₀.1) • (p₀.2 : E_S) + f p₀.1 • dq := by
    change mvfderiv (𝓘(ℝ, ℝ).prod (𝓡 m))
      ((fun y : ℝ × Metric.sphere (0 : E_S) 1 ↦ f y.1) •
        (fun y : ℝ × Metric.sphere (0 : E_S) 1 ↦ (y.2 : E_S))) p₀ w = _
    rw [mvfderiv_smul hfst_d hq_d, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      h1, h2, add_comm]
  have h4 : mvfderiv (𝓘(ℝ, ℝ).prod (𝓡 m))
      (Prod.fst : ℝ × Metric.sphere (0 : E_S) 1 → ℝ) p₀ w = s := by
    change mvfderiv (𝓘(ℝ, ℝ).prod (𝓡 m)) (id ∘ Prod.fst) p₀ w = _
    rw [(hasDerivAt_id p₀.1).mvfderiv_comp_fst_apply (J := 𝓡 m) w, smul_eq_mul, mul_one]
    dsimp only [s]; rw [TauCeti.Manifold.tangentSpaceProdEquiv_apply]
  have ha : (mvfderiv (𝓘(ℝ, ℝ).prod (𝓡 m))
      (lightlikeCylinderWarpedMap m f) p₀ w).1 = s * deriv f p₀.1 := by
    have hc := (ContinuousLinearMap.fst ℝ ℝ E_n).mvfderiv_comp_apply hraw_d w
    have hfeq : ((ContinuousLinearMap.fst ℝ ℝ E_n) ∘ lightlikeCylinderWarpedMap m f) =
        fun y ↦ f y.1 := funext fun y ↦ by rw [lightlikeCylinderWarpedMap_eq_snoc]; rfl
    rw [hfeq] at hc
    exact hc.symm.trans h1
  have hb : (snocCLE (m + 1)).symm (mvfderiv (𝓘(ℝ, ℝ).prod (𝓡 m))
      (lightlikeCylinderWarpedMap m f) p₀ w).2 =
      ((s * deriv f p₀.1) • (p₀.2 : E_S) + f p₀.1 • dq, s) := by
    have hsnd : (mvfderiv (𝓘(ℝ, ℝ).prod (𝓡 m))
        (lightlikeCylinderWarpedMap m f) p₀ w).2 =
        mvfderiv (𝓘(ℝ, ℝ).prod (𝓡 m))
          (fun y ↦ snocCLE (m + 1) (f y.1 • (y.2 : E_S), y.1)) p₀ w := by
      have hc := (ContinuousLinearMap.snd ℝ ℝ E_n).mvfderiv_comp_apply hraw_d w
      have hfeq : ((ContinuousLinearMap.snd ℝ ℝ E_n) ∘ lightlikeCylinderWarpedMap m f) =
          fun y ↦ snocCLE (m + 1) (f y.1 • (y.2 : E_S), y.1) :=
        funext fun y ↦ by rw [lightlikeCylinderWarpedMap_eq_snoc]; rfl
      rw [hfeq] at hc
      exact hc.symm
    rw [hsnd]
    have hcomp2 : (snocCLE (m + 1)).symm (mvfderiv (𝓘(ℝ, ℝ).prod (𝓡 m))
        (fun y ↦ snocCLE (m + 1) (f y.1 • (y.2 : E_S), y.1)) p₀ w) =
        mvfderiv (𝓘(ℝ, ℝ).prod (𝓡 m)) (fun y ↦ (f y.1 • (y.2 : E_S), y.1)) p₀ w := by
      have hcomp := (snocCLE (m + 1)).toContinuousLinearMap.mvfderiv_comp_apply hpair_d w
      have hcomp' : (snocCLE (m + 1)) (mvfderiv (𝓘(ℝ, ℝ).prod (𝓡 m))
          (fun y ↦ (f y.1 • (y.2 : E_S), y.1)) p₀ w) =
          mvfderiv (𝓘(ℝ, ℝ).prod (𝓡 m))
            (fun y ↦ snocCLE (m + 1) (f y.1 • (y.2 : E_S), y.1)) p₀ w := by
        simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe] using hcomp.symm
      exact (congrArg (snocCLE (m + 1)).symm hcomp'.symm).trans
        ((snocCLE (m + 1)).symm_apply_apply _)
    rw [hcomp2]
    exact Prod.ext
      ((ContinuousLinearMap.fst ℝ E_S ℝ).mvfderiv_comp_apply hpair_d w |>.symm.trans h3)
      ((ContinuousLinearMap.snd ℝ E_S ℝ).mvfderiv_comp_apply hpair_d w |>.symm.trans h4)
  exact ⟨ha, hb⟩

private lemma lightlikeCylinderWarpedMap_inner_eq (m : ℕ)
    (f : ℝ → ℝ) (hf : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ t : ℝ, 0 < f t)
    (p₀ : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
    (w₁ w₂ : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) p₀) :
    (minkowskiMetric (EuclideanSpace ℝ (Fin (m + 2)))).toContMDiffSection
      (lightlikeCylinderWarpedMap m f p₀)
      (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 m)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (m + 2)))
        (lightlikeCylinderWarpedMap m f) p₀ w₁)
      (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 m)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (m + 2)))
        (lightlikeCylinderWarpedMap m f) p₀ w₂) =
      (warpedRealSphereMetric m f hf hf_pos).inner p₀ w₁ w₂ := by
  let E_S := EuclideanSpace ℝ (Fin (m + 1))
  let E_n := EuclideanSpace ℝ (Fin (m + 2))
  obtain ⟨ha1, hb1⟩ := lightlikeCylinderWarpedMap_eval_mfderiv m f hf p₀ w₁
  obtain ⟨ha2, hb2⟩ := lightlikeCylinderWarpedMap_eval_mfderiv m f hf p₀ w₂
  rw [minkowskiMetric_apply]
  change minkowskiBilinCLM E_n
    (mvfderiv (𝓘(ℝ, ℝ).prod (𝓡 m)) (lightlikeCylinderWarpedMap m f) p₀ w₁)
    (mvfderiv (𝓘(ℝ, ℝ).prod (𝓡 m)) (lightlikeCylinderWarpedMap m f) p₀ w₂) = _
  rw [minkowskiBilinCLM_apply, inner_snocCLE_symm (m + 1), hb1, hb2, ha1, ha2]
  dsimp only
  rw [warpedRealSphereMetric_inner]
  have hqq : inner ℝ (p₀.2 : E_S) (p₀.2 : E_S) = 1 := by
    rw [real_inner_self_eq_norm_sq, ← dist_zero_right, Metric.mem_sphere.mp p₀.2.2]
    norm_num
  have hqdq1 : inner ℝ (p₀.2 : E_S) (mvfderiv (𝓡 m) ((↑) : Metric.sphere (0 : E_S) 1 → E_S)
      p₀.2 (tangentSpaceProdEquiv p₀ w₁).2) = 0 :=
    TauCeti.inner_coe_mvfderiv_subtypeVal_sphere p₀.2 _
  have hqdq2 : inner ℝ (p₀.2 : E_S) (mvfderiv (𝓡 m) ((↑) : Metric.sphere (0 : E_S) 1 → E_S)
      p₀.2 (tangentSpaceProdEquiv p₀ w₂).2) = 0 :=
    TauCeti.inner_coe_mvfderiv_subtypeVal_sphere p₀.2 _
  have hdq1q : inner ℝ (mvfderiv (𝓡 m) ((↑) : Metric.sphere (0 : E_S) 1 → E_S)
      p₀.2 (tangentSpaceProdEquiv p₀ w₁).2) (p₀.2 : E_S) = 0 :=
    (real_inner_comm _ _).trans hqdq1
  generalize mvfderiv (𝓡 m) ((↑) : Metric.sphere (0 : E_S) 1 → E_S) p₀.2
    (tangentSpaceProdEquiv p₀ w₁).2 = dq₁ at hdq1q ⊢
  generalize mvfderiv (𝓡 m) ((↑) : Metric.sphere (0 : E_S) 1 → E_S) p₀.2
    (tangentSpaceProdEquiv p₀ w₂).2 = dq₂ at hqdq2 ⊢
  generalize (p₀.2 : E_S) = q₀ at hqq hqdq2 hdq1q ⊢
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, hqq, hqdq2, hdq1q]
  ring

/-- **Example 5.2 (`ex_5_2_isSpacelikeIsometricImmersion`)**:
`ψ(t, q) = (f(t), f(t) q, t)` is a spacelike isometric immersion from `ℝ ×_f 𝕊^m` into
`(ℝ × ℝ^{m+2}, minkowskiMetric)` factoring through `lightlikeCylinder (m + 1)`. -/
theorem ex_5_2_isSpacelikeIsometricImmersion (m : ℕ)
    (f : ℝ → ℝ) (hf : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ t : ℝ, 0 < f t) :
    let g := warpedRealSphereMetric m f hf hf_pos
    IsSpacelikeIsometricImmersion (𝓘(ℝ, ℝ).prod (𝓡 m))
      (minkowskiMetric (EuclideanSpace ℝ (Fin (m + 2))))
      (lightlikeCylinderWarpedMap m f ∘ (WithMetric.ofWithMetric : WithMetric g → _)) := by
  intro g
  rw [isSpacelikeIsometricImmersion_iff]
  refine ⟨(lightlikeCylinderWarpedMap_contMDiff m f hf).comp WithMetric.contMDiff_ofWithMetric,
    fun p v₁ v₂ ↦ ?_⟩
  rw [WithMetric.mfderiv_comp_ofWithMetric, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, WithMetric.inner_def]
  exact lightlikeCylinderWarpedMap_inner_eq m f hf hf_pos p.ofWithMetric _ _

private lemma hasDerivAt_integral_inv {t₀ : ℝ} {f : ℝ → ℝ}
    (hf : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ t : ℝ, 0 < f t) (t : ℝ) :
    HasDerivAt (fun s ↦ ∫ τ in t₀..s, (f τ)⁻¹) (f t)⁻¹ t := by
  have hcont : Continuous (fun τ : ℝ ↦ (f τ)⁻¹) :=
    hf.continuous.inv₀ fun τ ↦ (hf_pos τ).ne'
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable _ _)
    (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt

private lemma contDiff_integral_inv {t₀ : ℝ} {f : ℝ → ℝ}
    (hf : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ t : ℝ, 0 < f t) :
    ContDiff ℝ ∞ (fun t ↦ ∫ τ in t₀..t, (f τ)⁻¹) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_integral_inv hf hf_pos t).differentiableAt, ?_⟩
  have hderiv_eq : deriv (fun t ↦ ∫ τ in t₀..t, (f τ)⁻¹) = fun t ↦ (f t)⁻¹ :=
    funext fun t ↦ (hasDerivAt_integral_inv hf hf_pos t).deriv
  rw [hderiv_eq]
  exact contMDiff_iff_contDiff.mp (hf.inv₀ fun t ↦ (hf_pos t).ne')

/-- **Example 5.2 (conformal diffeomorphism under growth)**: For `m ≥ 2` (`n ≥ 3`),
if `f` satisfies `f(t) ≤ C dist(o, (t, q)) log(dist(o, (t, q)))` for large distance in `ℝ ×_f 𝕊^m`,
then `ℝ ×_f 𝕊^m` is conformally diffeomorphic to `𝕊^m × ℝ` with conformal factor `f⁻²`. -/
theorem ex_5_2_conformal_of_growth (m : ℕ) (hm : 2 ≤ m)
    (f : ℝ → ℝ) (hf : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ t : ℝ, 0 < f t) :
    let g := warpedRealSphereMetric m f hf hf_pos
    let _ : MetricSpace (WithMetric g) :=
      warpedRealSphereMetricSpace m (by omega) f hf hf_pos
    ∀ (o : WithMetric g) {C R₀ : ℝ}, 0 < C → 1 < R₀ →
      (∀ p : WithMetric g, R₀ ≤ dist o p →
        f p.ofWithMetric.1 ≤ C * dist o p * Real.log (dist o p)) →
      ∃ Φ : WithMetric g ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 m), (𝓡 m).prod 𝓘(ℝ, ℝ)⟯
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 × ℝ),
        ∀ (p : WithMetric g) (ξ₁ ξ₂ : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) p),
          inner ℝ (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 m)) ((𝓡 m).prod 𝓘(ℝ, ℝ)) Φ p ξ₁)
            (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 m)) ((𝓡 m).prod 𝓘(ℝ, ℝ)) Φ p ξ₂) =
            (f p.ofWithMetric.1)⁻¹ ^ 2 * inner ℝ ξ₁ ξ₂ := by
  intro g _ o C R₀ hC hR₀ hbound
  have _ : NeZero m := ⟨by omega⟩
  have _ : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :=
    TauCeti.connectedSpace_sphere m
  have _ : IsRiemannianManifold (𝓘(ℝ, ℝ).prod (𝓡 m)) (WithMetric g) :=
    isRiemannianManifold_withMetric g rfl
  have _ : ConnectedSpace (WithMetric g) :=
    { isPreconnected_univ := (WithMetric.homeomorph g).symm.surjective.range_eq ▸
        isPreconnected_range (WithMetric.homeomorph g).symm.continuous
      toNonempty := ⟨o⟩ }
  have _ : CompleteSpace (WithMetric g) :=
    completeSpace_withMetric_warpedProd_real_sphere m (by omega) f hf hf_pos
  have hdim : Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin m)) = m + 1 := by
    rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin, add_comm]
  let ψ : WithMetric g → ℝ × EuclideanSpace ℝ (Fin (m + 2)) :=
    lightlikeCylinderWarpedMap m f ∘ WithMetric.ofWithMetric
  have hψ : IsSpacelikeIsometricImmersion (𝓘(ℝ, ℝ).prod (𝓡 m))
      (minkowskiMetric (EuclideanSpace ℝ (Fin (m + 2)))) ψ :=
    ex_5_2_isSpacelikeIsometricImmersion m f hf hf_pos
  have hcyl : ∀ p : WithMetric g, ψ p ∈ lightlikeCylinder (m + 1) := fun p ↦
    lightlikeCylinderWarpedMap_mem_lightlikeCylinder m f hf_pos p.ofWithMetric
  let g_int : ℝ → ℝ := fun t ↦ ∫ τ in (0 : ℝ)..t, (f τ)⁻¹
  have hg_deriv : ∀ t : ℝ, HasDerivAt g_int (f t)⁻¹ t := hasDerivAt_integral_inv hf hf_pos
  have hg_cd : ContDiff ℝ ∞ g_int := contDiff_integral_inv hf hf_pos
  let g_S : WithMetric g → ℝ := fun p ↦ g_int p.ofWithMetric.1
  have hg_S_sm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 m)) 𝓘(ℝ) ∞ g_S :=
    hg_cd.contMDiff.comp (contMDiff_fst.comp WithMetric.contMDiff_ofWithMetric)
  have hex : ∃ g' : WithMetric g → ℝ, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 m)) 𝓘(ℝ) ∞ g' ∧
      ∀ (p : WithMetric g) (ξ : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) p),
        mvfderiv (𝓘(ℝ, ℝ).prod (𝓡 m)) g' p ξ =
          ((ψ p).1)⁻¹ * mvfderiv (𝓘(ℝ, ℝ).prod (𝓡 m))
            (fun q ↦ (ψ q).2 (Fin.last (m + 1))) p ξ := by
    refine ⟨g_S, hg_S_sm, fun p ξ ↦ ?_⟩
    have hw_eq : (fun q : WithMetric g ↦ (ψ q).2 (Fin.last (m + 1))) =
        Prod.fst ∘ WithMetric.ofWithMetric := funext fun q ↦ by
      simp [ψ, lightlikeCylinderWarpedMap_def]
    change mvfderiv (𝓘(ℝ, ℝ).prod (𝓡 m))
      ((g_int ∘ Prod.fst) ∘ WithMetric.ofWithMetric) p ξ = _
    rw [hw_eq, WithMetric.mvfderiv_comp_ofWithMetric_apply (g_int ∘ Prod.fst),
      WithMetric.mvfderiv_comp_ofWithMetric_apply Prod.fst,
      (hg_deriv p.ofWithMetric.1).mvfderiv_comp_fst_apply]
    have hfst_id : mvfderiv (𝓘(ℝ, ℝ).prod (𝓡 m))
        (Prod.fst : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → ℝ)
        p.ofWithMetric
        (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓘(ℝ, ℝ).prod (𝓡 m)) WithMetric.ofWithMetric p ξ) =
        NormedSpace.fromTangentSpace p.ofWithMetric.1
          (tangentSpaceProdEquiv p.ofWithMetric
            (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓘(ℝ, ℝ).prod (𝓡 m))
              WithMetric.ofWithMetric p ξ)).1 := by
      simpa using TauCeti.mvfderiv_comp_fst_apply (id : ℝ → ℝ) p.ofWithMetric
        (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓘(ℝ, ℝ).prod (𝓡 m)) WithMetric.ofWithMetric p ξ)
    rw [hfst_id, smul_eq_mul, mul_comm, TauCeti.Manifold.tangentSpaceProdEquiv_apply]
    simp [ψ, lightlikeCylinderWarpedMap_def]
  exact thm_5_1_lightlikeCylinder_conformal_sphere_prod_real m hm hdim hψ hcyl o hC hR₀
    hbound hex

private lemma ex_5_2_sharpness_conformal (m : ℕ) :
    let f : ℝ → ℝ := fun t ↦ t ^ 2 + 1
    let hf : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ f :=
      contMDiff_iff_contDiff.mpr ((contDiff_id.pow 2).add contDiff_const)
    let hf_pos : ∀ t : ℝ, 0 < f t := fun t ↦ by positivity
    let g_warp := warpedRealSphereMetric m f hf hf_pos
    let I_open : Opens ℝ := ⟨Set.Ioo (-Real.pi / 2) (Real.pi / 2), isOpen_Ioo⟩
    ∃ Φ : (ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) ≃ₘ^∞⟮
        𝓘(ℝ, ℝ).prod (𝓡 m), (𝓡 m).prod 𝓘(ℝ, ℝ)⟯
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 × I_open),
      (∀ t q, (Φ (t, q)).1 = q ∧ ((Φ (t, q)).2 : ℝ) = Real.arctan t) ∧
      (∀ (p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
        (v₁ v₂ : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) p),
        inner ℝ (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 m)) ((𝓡 m).prod 𝓘(ℝ, ℝ)) Φ p v₁)
          (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 m)) ((𝓡 m).prod 𝓘(ℝ, ℝ)) Φ p v₂) =
          (f p.1)⁻¹ ^ 2 * g_warp.inner p v₁ v₂) := by
  intro f hf hf_pos g_warp I_open
  have harc_mem : ∀ p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
      Real.arctan p.1 ∈ I_open := fun p ↦ by
    have h1 := Real.neg_pi_div_two_lt_arctan p.1
    have h2 := Real.arctan_lt_pi_div_two p.1
    exact ⟨by linarith, h2⟩
  have hto_sm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 m)) ((𝓡 m).prod 𝓘(ℝ, ℝ)) ∞
      (fun p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ↦
        (p.2, (⟨Real.arctan p.1, harc_mem p⟩ : I_open))) := by
    refine contMDiff_snd.prodMk ?_
    rw [← ContMDiff.subtypeVal_comp_iff I_open]
    exact Real.contDiff_arctan.contMDiff.comp contMDiff_fst
  have hinv_sm : ContMDiff ((𝓡 m).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod (𝓡 m)) ∞
      (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 × I_open ↦
        (Real.tan q.2.1, q.1)) := by
    refine ContMDiff.prodMk ?_ contMDiff_fst
    intro q
    have hmem : q.2.1 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [q.2.2.1], q.2.2.2⟩
    have htan_at : ContDiffAt ℝ ∞ Real.tan q.2.1 :=
      Real.contDiffAt_tan.mpr (Real.cos_pos_of_mem_Ioo hmem).ne'
    exact (htan_at.contMDiffAt.comp q.2 (contMDiff_subtype_val q.2)).comp q contMDiffAt_snd
  let Φ : (ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) ≃ₘ^∞⟮
      𝓘(ℝ, ℝ).prod (𝓡 m), (𝓡 m).prod 𝓘(ℝ, ℝ)⟯
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 × I_open) :=
    { toFun := fun p ↦ (p.2, ⟨Real.arctan p.1, harc_mem p⟩)
      invFun := fun q ↦ (Real.tan q.2.1, q.1)
      left_inv := fun p ↦ by ext <;> simp [Real.tan_arctan]
      right_inv := fun q ↦ by
        refine Prod.ext rfl (Subtype.ext ?_)
        exact Real.arctan_tan (by linarith [q.2.2.1]) q.2.2.2
      contMDiff_toFun := hto_sm
      contMDiff_invFun := hinv_sm }
  refine ⟨Φ, fun t q ↦ ⟨rfl, rfl⟩, fun p v₁ v₂ ↦ ?_⟩
  have hΦ_d : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 m)) ((𝓡 m).prod 𝓘(ℝ, ℝ)) Φ p :=
    (Φ.contMDiff p).mdifferentiableAt (by simp)
  have h1 : ∀ v : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) p,
      (tangentSpaceProdEquiv (Φ p)
        (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 m)) ((𝓡 m).prod 𝓘(ℝ, ℝ)) Φ p v)).1 =
        (tangentSpaceProdEquiv p v).2 := fun v ↦ by
    have hfst := hΦ_d.mfderiv_fst_apply v
    have heq : (fun y : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ↦ (Φ y).1) =
        Prod.snd := rfl
    rw [TauCeti.Manifold.tangentSpaceProdEquiv_apply, ← hfst, heq, TauCeti.mfderiv_snd_apply]
    exact congrArg Prod.snd (TauCeti.Manifold.tangentSpaceProdEquiv_apply p v).symm
  have h2 : ∀ v : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) p,
      NormedSpace.fromTangentSpace ((Φ p).2 : ℝ)
        (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) (Φ p).2
          (tangentSpaceProdEquiv (Φ p)
            (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 m)) ((𝓡 m).prod 𝓘(ℝ, ℝ)) Φ p v)).2) =
        NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p v).1 * (f p.1)⁻¹ := fun v ↦ by
    have hsnd := hΦ_d.mfderiv_snd_apply v
    have hopen : NormedSpace.fromTangentSpace ((Φ p).2 : ℝ)
        (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) (Φ p).2
          (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 m)) 𝓘(ℝ, ℝ) (fun y ↦ (Φ y).2) p v)) =
        mvfderiv (𝓘(ℝ, ℝ).prod (𝓡 m)) (fun y ↦ ((Φ y).2 : ℝ)) p v := by
      have hsub_d : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Subtype.val : I_open → ℝ) (Φ p).2 :=
        (contMDiff_subtype_val (n := 1) (Φ p).2).mdifferentiableAt one_ne_zero
      have h2_d : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 m)) 𝓘(ℝ, ℝ) (fun y ↦ (Φ y).2) p :=
        (contMDiff_snd.comp Φ.contMDiff p).mdifferentiableAt (by simp)
      have hc := mfderiv_comp_apply p hsub_d h2_d v
      rw [TauCeti.Manifold.mfderiv_subtype_val] at hc
      exact congrArg (NormedSpace.fromTangentSpace ((Φ p).2 : ℝ)) hc.symm
    rw [TauCeti.Manifold.tangentSpaceProdEquiv_apply, ← hsnd, hopen]
    have harc : (fun y : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ↦
        ((Φ y).2 : ℝ)) = Real.arctan ∘ Prod.fst := rfl
    rw [harc, (Real.hasDerivAt_arctan p.1).mvfderiv_comp_fst_apply (J := 𝓡 m) v, smul_eq_mul]
    simp [f, add_comm]
  rw [TauCeti.Manifold.inner_tangentSpace_prod]
  rw [h1 v₁, h1 v₂]
  rw [TauCeti.Manifold.inner_tangentSpace_open I_open, TauCeti.inner_tangentSpace_sphere]
  have hreal : RiemannianBundle.g.inner ((Φ p).2 : ℝ)
      (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) (Φ p).2
        (tangentSpaceProdEquiv (Φ p)
          (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 m)) ((𝓡 m).prod 𝓘(ℝ, ℝ)) Φ p v₁)).2)
      (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) (Φ p).2
        (tangentSpaceProdEquiv (Φ p)
          (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 m)) ((𝓡 m).prod 𝓘(ℝ, ℝ)) Φ p v₂)).2) =
      ((f p.1)⁻¹) ^ 2 *
        (NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p v₁).1 *
          NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p v₂).1) := by
    have hg_eq : ∀ a b : TangentSpace 𝓘(ℝ, ℝ) ((Φ p).2 : ℝ),
        RiemannianBundle.g.inner ((Φ p).2 : ℝ) a b =
          NormedSpace.fromTangentSpace ((Φ p).2 : ℝ) a *
            NormedSpace.fromTangentSpace ((Φ p).2 : ℝ) b := fun a b ↦
      Real.inner_apply (NormedSpace.fromTangentSpace ((Φ p).2 : ℝ) a)
        (NormedSpace.fromTangentSpace ((Φ p).2 : ℝ) b)
    rw [hg_eq, h2 v₁, h2 v₂]
    ring
  rw [hreal, warpedRealSphereMetric_inner]
  have hf0 : f p.1 ≠ 0 := (hf_pos p.1).ne'
  field_simp [hf0]
  ring

private lemma not_completeSpace_withMetric_of_radial_speed (m : ℕ) (hm : 1 ≤ m)
    (g : ContMDiffRiemannianMetric (𝓘(ℝ, ℝ).prod (𝓡 m)) ∞ (ℝ × EuclideanSpace ℝ (Fin m))
      (fun p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ↦
        TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) p))
    (hg_speed : ∀ (s : ℝ) (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
      (v : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) (s, q)),
      (tangentSpaceProdEquiv (s, q) v).2 = 0 →
        g.inner (s, q) v v =
          ((1 + s ^ 2)⁻¹ * NormedSpace.fromTangentSpace s (tangentSpaceProdEquiv (s, q) v).1) ^ 2) :
    let _ : NeZero m := ⟨by omega⟩
    let _ : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :=
      TauCeti.connectedSpace_sphere m
    let _ : MetricSpace (WithMetric g) :=
      RiemannianGeometry.withMetricMetricSpace (I := 𝓘(ℝ, ℝ).prod (𝓡 m)) g
    ¬ CompleteSpace (WithMetric g) := by
  intro _ _ _ hcomp
  have _ : IsRiemannianManifold (𝓘(ℝ, ℝ).prod (𝓡 m)) (WithMetric g) :=
    isRiemannianManifold_withMetric g rfl
  let q₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 :=
    ⟨EuclideanSpace.single 0 1, by
      rw [Metric.mem_sphere, dist_zero_right]
      simp [PiLp.norm_single]⟩
  let γ : ℝ → WithMetric g := fun s ↦ WithMetric.toWithMetric g (s, q₀)
  have hγ_sm : ContMDiff 𝓘(ℝ) (𝓘(ℝ, ℝ).prod (𝓡 m)) 1 γ :=
    (WithMetric.contMDiff_toWithMetric (g := g) (k := 1)).comp
      (contMDiff_id.prodMk contMDiff_const)
  have hspeed : ∀ s : ℝ,
      ‖mfderiv 𝓘(ℝ) (𝓘(ℝ, ℝ).prod (𝓡 m)) γ s (1 : TangentSpace 𝓘(ℝ) s)‖ₑ =
        ENNReal.ofReal ((1 + s ^ 2)⁻¹) := fun s ↦ by
    rw [← ofReal_norm]
    congr 1
    have hsq : ‖mfderiv 𝓘(ℝ) (𝓘(ℝ, ℝ).prod (𝓡 m)) γ s 1‖ ^ 2 = ((1 + s ^ 2)⁻¹) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, WithMetric.inner_def]
      have hcomp_v : mfderiv (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓘(ℝ, ℝ).prod (𝓡 m))
          WithMetric.ofWithMetric (γ s)
          (mfderiv 𝓘(ℝ) (𝓘(ℝ, ℝ).prod (𝓡 m)) γ s 1) =
          mfderiv 𝓘(ℝ) (𝓘(ℝ, ℝ).prod (𝓡 m)) (fun t : ℝ ↦ (t, q₀)) s 1 := by
        have h1 := mfderiv_comp_apply (I := 𝓘(ℝ)) (I' := 𝓘(ℝ, ℝ).prod (𝓡 m))
          (I'' := 𝓘(ℝ, ℝ).prod (𝓡 m)) s
          (WithMetric.contMDiff_ofWithMetric (g := g) (k := 1) (γ s) |>.mdifferentiableAt
            one_ne_zero)
          ((hγ_sm s).mdifferentiableAt one_ne_zero) 1
        simpa only [Function.comp_def, WithMetric.ofWithMetric_toWithMetric] using h1.symm
      have hline_d : MDifferentiableAt 𝓘(ℝ) (𝓘(ℝ, ℝ).prod (𝓡 m))
          (fun t : ℝ ↦ (t, q₀)) s :=
        mdifferentiableAt_id.prodMk mdifferentiableAt_const
      have hf1 : NormedSpace.fromTangentSpace s (tangentSpaceProdEquiv (s, q₀)
          (mfderiv 𝓘(ℝ) (𝓘(ℝ, ℝ).prod (𝓡 m)) (fun t : ℝ ↦ (t, q₀)) s 1)).1 = 1 := by
        rw [TauCeti.Manifold.tangentSpaceProdEquiv_apply, ← hline_d.mfderiv_fst_apply 1]
        change NormedSpace.fromTangentSpace s (mfderiv 𝓘(ℝ) 𝓘(ℝ) id s 1) = 1
        rw [mfderiv_id, ContinuousLinearMap.id_apply]
        rfl
      have hf2 : (tangentSpaceProdEquiv (s, q₀)
          (mfderiv 𝓘(ℝ) (𝓘(ℝ, ℝ).prod (𝓡 m)) (fun t : ℝ ↦ (t, q₀)) s 1)).2 = 0 := by
        rw [TauCeti.Manifold.tangentSpaceProdEquiv_apply, ← hline_d.mfderiv_snd_apply 1,
          mfderiv_const, zero_apply]
      rw [show (γ s).ofWithMetric = (s, q₀) from rfl, hcomp_v, hg_speed s q₀ _ hf2, hf1, mul_one]
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hdist_le : ∀ k l : ℕ, k ≤ l →
      dist (γ k) (γ l) ≤ Real.arctan l - Real.arctan k := fun k l hkl ↦ by
    have hkl' : (k : ℝ) ≤ l := Nat.cast_le.mpr hkl
    have hed := TauCeti.IsRiemannianManifold.edist_le_pathELength hγ_sm.contMDiffOn hkl'
    rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc] at hed
    have hcongr : ∀ t ∈ Icc (k : ℝ) l,
        ‖mfderiv 𝓘(ℝ) (𝓘(ℝ, ℝ).prod (𝓡 m)) γ t (1 : TangentSpace 𝓘(ℝ) t)‖ₑ =
          ENNReal.ofReal ((1 + t ^ 2)⁻¹) := fun t _ ↦ hspeed t
    rw [setLIntegral_congr_fun measurableSet_Icc hcongr, ← restrict_Ioc_eq_restrict_Icc] at hed
    have hcont : Continuous (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) :=
      (continuous_const.add (continuous_id.pow 2)).inv₀ fun t ↦ by dsimp; positivity
    have hint : IntegrableOn (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) (Ioc (k : ℝ) l) :=
      (hcont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun t ↦ inv_nonneg.mpr (by positivity)),
      ← intervalIntegral.integral_of_le hkl', integral_inv_one_add_sq] at hed
    rw [dist_edist]
    exact ENNReal.toReal_le_of_le_ofReal (sub_nonneg.mpr (Real.arctan_mono hkl')) hed
  have h_cauchy : CauchySeq (fun k : ℕ ↦ γ k) := by
    have harc_cau : CauchySeq (fun k : ℕ ↦ Real.arctan k) :=
      ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
        tendsto_natCast_atTop_atTop).cauchySeq
    rw [Metric.cauchySeq_iff] at harc_cau ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := harc_cau ε hε
    refine ⟨N, fun k hk l hl ↦ ?_⟩
    rcases le_total k l with hkl | hlk
    · have hd1 := hdist_le k l hkl
      have hd2 : Real.arctan l - Real.arctan k < ε := by
        have h := hN l hl k hk
        rwa [Real.dist_eq,
          abs_of_nonneg (sub_nonneg.mpr (Real.arctan_mono (Nat.cast_le.mpr hkl)))] at h
      exact hd1.trans_lt hd2
    · rw [dist_comm]
      have hd1 := hdist_le l k hlk
      have hd2 : Real.arctan k - Real.arctan l < ε := by
        have h := hN k hk l hl
        rwa [Real.dist_eq,
          abs_of_nonneg (sub_nonneg.mpr (Real.arctan_mono (Nat.cast_le.mpr hlk)))] at h
      exact hd1.trans_lt hd2
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete h_cauchy
  have htend_real : Tendsto (fun k : ℕ ↦ ((γ k).ofWithMetric.1 : ℝ)) atTop
      (𝓝 z.ofWithMetric.1) :=
    ((continuous_fst.comp (WithMetric.continuous_ofWithMetric (g := g))).tendsto z).comp hz
  have hnat_eq : (fun k : ℕ ↦ ((γ k).ofWithMetric.1 : ℝ)) = fun k : ℕ ↦ (k : ℝ) := rfl
  rw [hnat_eq] at htend_real
  exact not_tendsto_atTop_of_tendsto_nhds htend_real tendsto_natCast_atTop_atTop

/-- **Example 5.2 (sharpness at `f(t) = t² + 1`)**: For `f(t) = t² + 1`, the map
`(t, q) ↦ (q, arctan t)` is a smooth conformal diffeomorphism from `ℝ ×_f 𝕊^m` onto the open
cylinder `𝕊^m × (-π/2, π/2)` pulling back the product metric to `f⁻² g_warp`, while the
conformally rescaled metric `f⁻² g_warp` on `ℝ × 𝕊^m` is NOT complete. -/
theorem ex_5_2_sharpness_sq_add_one (m : ℕ) (hm : 1 ≤ m) :
    let f : ℝ → ℝ := fun t ↦ t ^ 2 + 1
    let hf : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ f :=
      contMDiff_iff_contDiff.mpr ((contDiff_id.pow 2).add contDiff_const)
    let hf_pos : ∀ t : ℝ, 0 < f t := fun t ↦ by positivity
    let g_warp := warpedRealSphereMetric m f hf hf_pos
    let ρ : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → ℝ := fun p ↦ (f p.1)⁻¹
    let hρ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 m)) 𝓘(ℝ) ∞ ρ :=
      (hf.comp contMDiff_fst).inv₀ fun p ↦ (hf_pos p.1).ne'
    let g_tilde := g_warp.rescale (fun p ↦ ρ p ^ 2) (hρ.pow 2)
      fun p ↦ sq_pos_of_pos (inv_pos.mpr (hf_pos p.1))
    let I_open : Opens ℝ := ⟨Set.Ioo (-Real.pi / 2) (Real.pi / 2), isOpen_Ioo⟩
    let _ : NeZero m := ⟨by omega⟩
    let _ : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :=
      TauCeti.connectedSpace_sphere m
    let _ : MetricSpace (WithMetric g_tilde) :=
      RiemannianGeometry.withMetricMetricSpace (I := 𝓘(ℝ, ℝ).prod (𝓡 m)) g_tilde
    (∃ Φ : (ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) ≃ₘ^∞⟮
          𝓘(ℝ, ℝ).prod (𝓡 m), (𝓡 m).prod 𝓘(ℝ, ℝ)⟯
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 × I_open),
        (∀ t q, (Φ (t, q)).1 = q ∧ ((Φ (t, q)).2 : ℝ) = Real.arctan t) ∧
        (∀ (p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
          (v₁ v₂ : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) p),
          inner ℝ (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 m)) ((𝓡 m).prod 𝓘(ℝ, ℝ)) Φ p v₁)
            (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 m)) ((𝓡 m).prod 𝓘(ℝ, ℝ)) Φ p v₂) =
            (f p.1)⁻¹ ^ 2 * g_warp.inner p v₁ v₂)) ∧
      ¬ CompleteSpace (WithMetric g_tilde) := by
  intro f hf hf_pos g_warp ρ hρ g_tilde I_open _ _ _
  refine ⟨ex_5_2_sharpness_conformal m, not_completeSpace_withMetric_of_radial_speed m hm g_tilde
    fun s q v hv ↦ ?_⟩
  rw [Bundle.ContMDiffRiemannianMetric.rescale_inner, warpedRealSphereMetric_inner, hv]
  simp only [map_zero, inner_zero_right, mul_zero, ρ, f, add_comm]
  ring

end Example52

section Remark53

/-- **Remark 5.3**: If `f : ℝ → ℝ` is smooth, strictly positive, and bounded above
(`BddAbove (Set.range f)`), then `Φ(t, q) = (q, ∫_{t₀}^t dτ / f(τ))` is a global conformal
diffeomorphism from `ℝ ×_f 𝕊^m` onto `𝕊^m × ℝ` with conformal factor `f⁻²`. -/
theorem rem_5_3_bounded_above (m : ℕ) (t₀ : ℝ)
    (f : ℝ → ℝ) (hf : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ t : ℝ, 0 < f t)
    (hf_bdd : BddAbove (Set.range f)) :
    let g_warp := warpedRealSphereMetric m f hf hf_pos
    let g_int : ℝ → ℝ := fun t ↦ ∫ τ in t₀..t, (f τ)⁻¹
    ∃ Φ : (ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) ≃ₘ^∞⟮
        𝓘(ℝ, ℝ).prod (𝓡 m), (𝓡 m).prod 𝓘(ℝ, ℝ)⟯
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 × ℝ),
      (∀ t q, Φ (t, q) = (q, g_int t)) ∧
      (∀ (p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
        (v₁ v₂ : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) p),
        inner ℝ (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 m)) ((𝓡 m).prod 𝓘(ℝ, ℝ)) Φ p v₁)
          (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 m)) ((𝓡 m).prod 𝓘(ℝ, ℝ)) Φ p v₂) =
          (f p.1)⁻¹ ^ 2 * g_warp.inner p v₁ v₂) := by
  intro g_warp g_int
  obtain ⟨M, hM⟩ := hf_bdd
  have hM_le : ∀ t : ℝ, f t ≤ M := fun t ↦ hM (mem_range_self t)
  have hM_pos : 0 < M := lt_of_lt_of_le (hf_pos 0) (hM_le 0)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g_int (f t)⁻¹ t := hasDerivAt_integral_inv hf hf_pos
  have hg_sm : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ g_int :=
    contMDiff_iff_contDiff.mpr (contDiff_integral_inv hf hf_pos)
  have hg_conf : ∀ (t : ℝ) (v₁ v₂ : TangentSpace 𝓘(ℝ) t),
      inner ℝ (mfderiv 𝓘(ℝ) 𝓘(ℝ) g_int t v₁) (mfderiv 𝓘(ℝ) 𝓘(ℝ) g_int t v₂) =
        (f t)⁻¹ ^ 2 * inner ℝ v₁ v₂ := fun t v₁ v₂ ↦ by
    have hmf : ∀ v : TangentSpace 𝓘(ℝ) t,
        NormedSpace.fromTangentSpace (g_int t) (mfderiv 𝓘(ℝ) 𝓘(ℝ) g_int t v) =
          (f t)⁻¹ * NormedSpace.fromTangentSpace t v := fun v ↦ by
      rw [← mvfderiv_apply_eq_mfderiv_apply, TauCeti.mvfderiv_eq_fderiv_apply,
        (hg_deriv t).hasFDerivAt.fderiv]
      exact mul_comm _ (f t)⁻¹
    change inner ℝ (NormedSpace.fromTangentSpace (g_int t) (mfderiv 𝓘(ℝ) 𝓘(ℝ) g_int t v₁))
        (NormedSpace.fromTangentSpace (g_int t) (mfderiv 𝓘(ℝ) 𝓘(ℝ) g_int t v₂)) =
      (f t)⁻¹ ^ 2 * inner ℝ (NormedSpace.fromTangentSpace t v₁)
        (NormedSpace.fromTangentSpace t v₂)
    rw [Real.inner_apply, Real.inner_apply, hmf v₁, hmf v₂]
    ring
  have hinv_sm : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (fun t : ℝ ↦ (f t)⁻¹) :=
    hf.inv₀ fun t ↦ (hf_pos t).ne'
  obtain ⟨g_diff, hg_eq⟩ := RiemannianGeometry.conformalDiffeomorph_of_pullback_eq_sq_of_le
    rfl hg_sm hinv_sm (fun t ↦ inv_pos.mpr (hf_pos t)) hg_conf (inv_pos.mpr hM_pos)
    (fun t ↦ inv_anti₀ (hf_pos t) (hM_le t))
  let Φ : (ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) ≃ₘ^∞⟮
      𝓘(ℝ, ℝ).prod (𝓡 m), (𝓡 m).prod 𝓘(ℝ, ℝ)⟯
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 × ℝ) :=
    (Diffeomorph.prodComm 𝓘(ℝ, ℝ) (𝓡 m) ℝ
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) (∞ : ℕ∞ω)).trans
      ((Diffeomorph.refl (𝓡 m) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
        (∞ : ℕ∞ω)).prodCongr g_diff)
  refine ⟨Φ, fun t q ↦ ?_, fun p v₁ v₂ ↦ ?_⟩
  · dsimp [Φ]
    rw [hg_eq]
  · have hΦ_fun : (Φ : (ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) →
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 × ℝ)) =
        fun y ↦ (y.2, g_int y.1) := funext fun y ↦ by dsimp [Φ]; rw [hg_eq]; rfl
    have hΦ_d : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 m)) ((𝓡 m).prod 𝓘(ℝ, ℝ)) Φ p :=
      (Φ.contMDiff p).mdifferentiableAt (by simp)
    have h1_coe : ∀ v : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) p,
        mvfderiv (𝓡 m) ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 →
            EuclideanSpace ℝ (Fin (m + 1))) (Φ p).1
          (tangentSpaceProdEquiv (Φ p)
            (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 m)) ((𝓡 m).prod 𝓘(ℝ, ℝ)) Φ p v)).1 =
          mvfderiv (𝓡 m) ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 →
              EuclideanSpace ℝ (Fin (m + 1))) p.2
            (tangentSpaceProdEquiv p v).2 := fun v ↦ by
      have hfst := hΦ_d.mfderiv_fst_apply v
      have hΦ1_d : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡 m) (fun y ↦ (Φ y).1) p :=
        mdifferentiableAt_fst.comp p hΦ_d
      have hval1_d : MDifferentiableAt (𝓡 m) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1)))
          ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 →
            EuclideanSpace ℝ (Fin (m + 1))) (Φ p).1 :=
        (contMDiff_coe_sphere (m := 1) (Φ p).1).mdifferentiableAt one_ne_zero
      have heq_val : (((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 →
          EuclideanSpace ℝ (Fin (m + 1))) ∘ fun y ↦ (Φ y).1) =
          ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 →
            EuclideanSpace ℝ (Fin (m + 1))) ∘ Prod.snd := by
        ext y; simp [hΦ_fun]
      rw [TauCeti.Manifold.tangentSpaceProdEquiv_apply, ← hfst, mvfderiv_apply_eq_mfderiv_apply,
        ← mfderiv_comp_apply p hval1_d hΦ1_d v, ← mvfderiv_apply_eq_mfderiv_apply]
      have hc := DFunLike.congr_fun (congrArg (mvfderiv (𝓘(ℝ, ℝ).prod (𝓡 m)) · p) heq_val) v
      refine hc.trans ?_
      rw [TauCeti.mvfderiv_comp_snd_apply, TauCeti.Manifold.tangentSpaceProdEquiv_apply]
    have h2 : ∀ v : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) p,
        NormedSpace.fromTangentSpace (Φ p).2
          (tangentSpaceProdEquiv (Φ p)
            (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 m)) ((𝓡 m).prod 𝓘(ℝ, ℝ)) Φ p v)).2 =
          NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p v).1 * (f p.1)⁻¹ := fun v ↦ by
      have hsnd := hΦ_d.mfderiv_snd_apply v
      have heq : (fun y : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ↦
          (Φ y).2) = g_int ∘ Prod.fst := by
        ext y; simp [hΦ_fun]
      rw [TauCeti.Manifold.tangentSpaceProdEquiv_apply, ← hsnd]
      change mvfderiv (𝓘(ℝ, ℝ).prod (𝓡 m)) (fun y ↦ (Φ y).2) p v = _
      rw [heq, (hg_deriv p.1).mvfderiv_comp_fst_apply (J := 𝓡 m) v, smul_eq_mul,
        TauCeti.Manifold.tangentSpaceProdEquiv_apply]
    rw [TauCeti.Manifold.inner_tangentSpace_prod, TauCeti.inner_tangentSpace_sphere (Φ p).1,
      h1_coe v₁, h1_coe v₂]
    have hreal : inner ℝ
        (tangentSpaceProdEquiv (Φ p)
          (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 m)) ((𝓡 m).prod 𝓘(ℝ, ℝ)) Φ p v₁)).2
        (tangentSpaceProdEquiv (Φ p)
          (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 m)) ((𝓡 m).prod 𝓘(ℝ, ℝ)) Φ p v₂)).2 =
        ((f p.1)⁻¹) ^ 2 *
          (NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p v₁).1 *
            NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p v₂).1) := by
      have hg_eq : ∀ a b : TangentSpace 𝓘(ℝ, ℝ) (Φ p).2,
          inner ℝ a b =
            NormedSpace.fromTangentSpace (Φ p).2 a * NormedSpace.fromTangentSpace (Φ p).2 b :=
        fun a b ↦
          Real.inner_apply (NormedSpace.fromTangentSpace (Φ p).2 a)
            (NormedSpace.fromTangentSpace (Φ p).2 b)
      rw [hg_eq, h2 v₁, h2 v₂]
      ring
    rw [hreal, warpedRealSphereMetric_inner]
    have hf0 : f p.1 ≠ 0 := (hf_pos p.1).ne'
    field_simp [hf0]
    ring

end Remark53

end Papers.arxiv_2508_13852

end
