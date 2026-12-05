module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jongmin Lee, Sungkyu Jung, "General
   M-estimators of location on Riemannian manifolds: existence and uniqueness",
   arXiv:2508.16149, https://arxiv.org/abs/2508.16149, DOI:
   https://doi.org/10.1016/j.spl.2026.110670. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_16149.Uniqueness

import PaperLib.Geometry.Riemannian.SpaceForm
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Exponential
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Tangent
import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

/-!
# Uniqueness of Sample M-Estimators (Corollary 2) and Concrete Geometric Witnesses

Formalizes in Lean with standard axioms Corollary 2 from Jongmin Lee
and Sungkyu Jung, *General M-estimators of location on Riemannian manifolds: existence and
uniqueness* (`arXiv:2508.16149`), together with non-degenerate two-dimensional concrete manifold
witnesses verifying joint hypothesis satisfiability for both `(C2)` and `(C3)` (flat non-compact
and compact strictly positively curved) without vacuous assumptions.

## Main declarations

- `Papers.arxiv_2508_16149.unique_sampleMEstimator_of_isLossC2`:
  Corollary 2(a) (`\label{cor:unique:sam}`(a)), uniqueness of the sample M-estimator under `(C1)`,
  `(C2)`, non-geodesic finite sample points, and ball containment within `supportRadiusC2 I M`.
- `Papers.arxiv_2508_16149.unique_sampleMEstimator_of_isLossC3`:
  Corollary 2(b) (`\label{cor:unique:sam}`(b)), uniqueness of the sample M-estimator under `(C1)`,
  `(C3)`, and ball containment within `supportRadiusC3 I M`.
- `Papers.arxiv_2508_16149.unique_sampleMEstimator`:
  unified Corollary 2.
- `Papers.arxiv_2508_16149.unique_sampleMEstimator_euclideanSpace_huberLoss_and_lpLoss`:
  concrete non-compact 2D Hadamard witness (`EuclideanSpace ℝ (Fin 2)`) with non-collinear sample
  instantiating Theorem 2 / Corollary 2 for both `huberLoss 1` (`(C2)`) and `lpLoss 3` (`(C3)`).
- `Papers.arxiv_2508_16149.unique_sampleMEstimator_sphereTwo_lpLoss`:
  concrete compact positive-curvature 2-sphere witness (`WithMetric (sphereModelMetric 1 one_pos)`)
  instantiating Theorem 2(b) Case II (`Δ = 1 > 0`) and Corollary 2(b) for `lpLoss 3`.

## Source correspondence

Corresponds to `main.tex`:
- Section 3, Corollary 2 (`\label{cor:unique:sam}`, lines 803–812):
  `unique_sampleMEstimator_of_isLossC2`, `unique_sampleMEstimator_of_isLossC3`,
  `unique_sampleMEstimator`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_16149

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Set TauCeti
  TauCeti.Manifold Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold Matrix NNReal RealInnerProductSpace
  Topology

noncomputable section

/-! ### 1. Uniqueness of Sample M-Estimators (Corollary 2) -/

section SampleUniqueness

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

variable (I) in
/-- **Corollary 2(a) (`\label{cor:unique:sam}`(a))**: Under `(C1)` and `(C2)`, if a nonempty
finite sample `x : Fin n → M` lies in an open ball of radius `r₀ ≤ supportRadiusC2 I M` and does
not lie on any single geodesic, then the sample M-estimator `sampleMEstimatorSet ρ x` is unique. -/
theorem unique_sampleMEstimator_of_isLossC2 [CompleteSpace M] [IsRiemannianManifold I M]
    [I.Boundaryless] {ρ : ℝ → ℝ} (hC1 : IsLossC1 ρ) (hC2 : IsLossC2 ρ)
    {n : ℕ} [NeZero n] {x : Fin n → M} {r₀ : ℝ≥0∞} (hr₀_le : r₀ ≤ supportRadiusC2 I M)
    (hA2 : ∃ p₀ : M, Set.range x ⊆ Metric.eball p₀ r₀)
    (hnot_geo : ¬ ∃ γ : ℝ → M, IsGeodesicCurve I γ ∧ Set.range x ⊆ Set.range γ) :
    ∃! m : M, m ∈ sampleMEstimatorSet ρ x := by
  let _ : MeasurableSpace M := borel M
  have _ : OpensMeasurableSpace M := ⟨le_rfl⟩
  rw [sampleMEstimatorSet_eq_populationMEstimatorSet hC1 x]
  exact unique_populationMEstimator_of_isLossC2 hC1 hC2
    (isIntegrableLoss_empiricalFiniteMeasure hC1 x) hr₀_le
    ((isSupportedInBall_empiricalFiniteMeasure_iff x r₀).mpr hA2)
    ((isSupportedOnGeodesic_empiricalFiniteMeasure_iff x).not.mpr hnot_geo)

variable (I) in
/-- **Corollary 2(b) (`\label{cor:unique:sam}`(b))**: Under `(C1)` and `(C3)`, if a nonempty
finite sample `x : Fin n → M` lies in an open ball of radius `r₀ ≤ supportRadiusC3 I M`, then the
sample M-estimator `sampleMEstimatorSet ρ x` is unique. -/
theorem unique_sampleMEstimator_of_isLossC3 [CompleteSpace M] [IsRiemannianManifold I M]
    [I.Boundaryless] {ρ : ℝ → ℝ} (hC1 : IsLossC1 ρ) (hC3 : IsLossC3 ρ)
    {n : ℕ} [NeZero n] {x : Fin n → M} {r₀ : ℝ≥0∞} (hr₀_le : r₀ ≤ supportRadiusC3 I M)
    (hA2 : ∃ p₀ : M, Set.range x ⊆ Metric.eball p₀ r₀) :
    ∃! m : M, m ∈ sampleMEstimatorSet ρ x := by
  let _ : MeasurableSpace M := borel M
  have _ : OpensMeasurableSpace M := ⟨le_rfl⟩
  rw [sampleMEstimatorSet_eq_populationMEstimatorSet hC1 x]
  exact unique_populationMEstimator_of_isLossC3 hC1 hC3
    (isIntegrableLoss_empiricalFiniteMeasure hC1 x) hr₀_le
    ((isSupportedInBall_empiricalFiniteMeasure_iff x r₀).mpr hA2)

variable (I) in
/-- **Corollary 2 (`\label{cor:unique:sam}`, Uniqueness of sample M-estimators)**: Under `(C1)`,
for any nonempty finite sample `x : Fin n → M`, `sampleMEstimatorSet ρ x` is a singleton whenever
either:
- **(a)** `(C2)` holds, `Set.range x` lies in an open ball of radius `r₀ ≤ supportRadiusC2 I M`,
  and `Set.range x` does not lie in the image of any single geodesic, or
- **(b)** `(C3)` holds and `Set.range x` lies in an open ball of radius
  `r₀ ≤ supportRadiusC3 I M`. -/
theorem unique_sampleMEstimator [CompleteSpace M] [IsRiemannianManifold I M] [I.Boundaryless]
    {ρ : ℝ → ℝ} (hC1 : IsLossC1 ρ) {n : ℕ} [NeZero n] {x : Fin n → M}
    (h_cond :
      (IsLossC2 ρ ∧ ∃ r₀ : ℝ≥0∞, r₀ ≤ supportRadiusC2 I M ∧
        (∃ p₀ : M, Set.range x ⊆ Metric.eball p₀ r₀) ∧
        ¬ ∃ γ : ℝ → M, IsGeodesicCurve I γ ∧ Set.range x ⊆ Set.range γ) ∨
      (IsLossC3 ρ ∧ ∃ r₀ : ℝ≥0∞, r₀ ≤ supportRadiusC3 I M ∧
        (∃ p₀ : M, Set.range x ⊆ Metric.eball p₀ r₀))) :
    ∃! m : M, m ∈ sampleMEstimatorSet ρ x := by
  rcases h_cond with ⟨hC2, r₀, hr₀_le, hA2, hnot_geo⟩ | ⟨hC3, r₀, hr₀_le, hA2⟩
  · exact unique_sampleMEstimator_of_isLossC2 I hC1 hC2 hr₀_le hA2 hnot_geo
  · exact unique_sampleMEstimator_of_isLossC3 I hC1 hC3 hr₀_le hA2

end SampleUniqueness

/-! ### 2. Concrete Non-Degenerate Two-Dimensional Manifold Witnesses -/

section ConcreteWitnesses

/-- **Concrete 2D non-compact flat witness (`EuclideanSpace ℝ (Fin 2)`)**:
On the complete non-compact Hadamard manifold `EuclideanSpace ℝ (Fin 2)`:
- sectional curvature satisfies `sectionalCurvatureSup ≤ 0`;
- `injectivityRadius = ⊤`, `supportRadiusC2 = ⊤`, and `supportRadiusC3 = ⊤`;
- the non-collinear 3-point sample `![0, e₀, e₁]` does not lie on any single geodesic;
- hence Corollary 2(a) (`huberLoss 1`) and Corollary 2(b) (`lpLoss 3`) both yield a unique
  sample M-estimator. -/
theorem unique_sampleMEstimator_euclideanSpace_huberLoss_and_lpLoss :
    let V₂ := EuclideanSpace ℝ (Fin 2)
    let x : Fin 3 → V₂ := ![0, EuclideanSpace.single 0 1, EuclideanSpace.single 1 1]
    sectionalCurvatureSup 𝓘(ℝ, V₂) V₂ ≤ 0 ∧
    injectivityRadius 𝓘(ℝ, V₂) V₂ = ⊤ ∧
    supportRadiusC2 𝓘(ℝ, V₂) V₂ = ⊤ ∧
    supportRadiusC3 𝓘(ℝ, V₂) V₂ = ⊤ ∧
    (¬ ∃ γ : ℝ → V₂, IsGeodesicCurve 𝓘(ℝ, V₂) γ ∧ Set.range x ⊆ Set.range γ) ∧
    (∃! m : V₂, m ∈ sampleMEstimatorSet (huberLoss 1) x) ∧
    (∃! m : V₂, m ∈ sampleMEstimatorSet (lpLoss 3) x) := by
  intro V₂ x
  have hcurv : sectionalCurvatureSup 𝓘(ℝ, V₂) V₂ ≤ 0 := by
    rw [show (0 : EReal) = ((0 : ℝ) : EReal) from rfl, sectionalCurvatureSup_le_coe_iff]
    intro p u v huv
    exact ((hasConstantSectionalCurvature_euclideanSpace 1).hasSectionalCurvatureAt
      p).sectionalCurvature_eq u v huv |>.le
  have hinj : injectivityRadius 𝓘(ℝ, V₂) V₂ = ⊤ := by
    rw [injectivityRadius_def, iInf_eq_top]
    intro p
    rw [injectivityRadiusAt_def, iInf_eq_top]
    rintro ⟨v, hv⟩
    rw [Metric.mem_sphere, dist_zero_right] at hv
    refine eq_top_iff.mpr (le_of_forall_lt fun c hc ↦ ?_)
    induction c using ENNReal.recTopCoe with
    | top => exact absurd hc (lt_irrefl ⊤)
    | coe c =>
        set t : ℝ := (c : ℝ) + 1
        have ht_pos : 0 < t := by positivity
        have hU : IsNormalDomain 𝓘(ℝ, V₂) V₂ p (Metric.ball 0 (t + 1)) :=
          isNormalDomain_ball_model_space p (by linarith)
        have hmem : t • v ∈ Metric.ball (0 : TangentSpace 𝓘(ℝ, V₂) p) (t + 1) := by
          rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht_pos.le, hv,
            mul_one]
          linarith
        have hdist : dist p (riemannianExp 𝓘(ℝ, V₂) V₂ p (t • v)) = t := by
          rw [hU.dist_riemannianExp_eq_of_mem_ball Subset.rfl hmem, norm_smul,
            Real.norm_of_nonneg ht_pos.le, hv, mul_one]
        have hle := le_cutTime_of_dist_eq (I := 𝓘(ℝ, V₂)) (M := V₂) ht_pos.le hdist
        have hlt : (c : ℝ≥0∞) < ENNReal.ofReal t := by
          rw [ENNReal.ofReal_eq_coe_nnreal ht_pos.le]
          exact_mod_cast (lt_add_one (c : ℝ))
        exact hlt.trans_le hle
  have hsup2 : supportRadiusC2 𝓘(ℝ, V₂) V₂ = ⊤ := by
    have hlt_top : sectionalCurvatureSup 𝓘(ℝ, V₂) V₂ < ⊤ :=
      hcurv.trans_lt (EReal.coe_lt_top 0)
    have hnonpos : ¬ 0 < (sectionalCurvatureSup 𝓘(ℝ, V₂) V₂).toReal := by
      intro hpos
      by_cases hbot : sectionalCurvatureSup 𝓘(ℝ, V₂) V₂ = ⊥
      · rw [hbot, EReal.toReal_bot] at hpos; linarith
      · have hcoe : (0 : EReal) < (sectionalCurvatureSup 𝓘(ℝ, V₂) V₂).toReal :=
          EReal.coe_pos.mpr hpos
        rw [EReal.coe_toReal hlt_top.ne hbot] at hcoe
        exact (hcoe.trans_le hcurv).false
    simp [supportRadiusC2_def, hlt_top.ne, supportRadiusC2OfBound_def, hnonpos, hinj]
  have hsup3 : supportRadiusC3 𝓘(ℝ, V₂) V₂ = ⊤ :=
    top_le_iff.mp (hsup2 ▸ supportRadiusC2_le_supportRadiusC3)
  have hnot_geo : ¬ ∃ γ : ℝ → V₂, IsGeodesicCurve 𝓘(ℝ, V₂) γ ∧
      Set.range x ⊆ Set.range γ := by
    rintro ⟨γ, hγ, hsub⟩
    obtain ⟨p, v, rfl⟩ := isGeodesicCurve_iff_exists_eq_add_smul.mp hγ
    obtain ⟨t₀, ht₀⟩ := hsub ⟨0, rfl⟩
    obtain ⟨t₁, ht₁⟩ := hsub ⟨1, rfl⟩
    obtain ⟨t₂, ht₂⟩ := hsub ⟨2, rfl⟩
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons] at ht₀ ht₁ ht₂
    have hv1 : (t₁ - t₀) • v = EuclideanSpace.single 0 1 := by
      calc (t₁ - t₀) • v
          = (p + t₁ • v) - (p + t₀ • v) := by rw [sub_smul]; abel
        _ = EuclideanSpace.single 0 1 - 0 := by rw [ht₁, ht₀]
        _ = EuclideanSpace.single 0 1 := sub_zero _
    have hv2 : (t₂ - t₀) • v = EuclideanSpace.single 1 1 := by
      calc (t₂ - t₀) • v
          = (p + t₂ • v) - (p + t₀ • v) := by rw [sub_smul]; abel
        _ = EuclideanSpace.single 1 1 - 0 := by rw [ht₂, ht₀]
        _ = EuclideanSpace.single 1 1 := sub_zero _
    have hc10 := congrArg (fun z : V₂ ↦ z.ofLp 0) hv1
    simp only [EuclideanSpace.single] at hc10
    change (t₁ - t₀) * v.ofLp 0 = 1 at hc10
    have hc11 := congrArg (fun z : V₂ ↦ z.ofLp 1) hv1
    simp only [EuclideanSpace.single] at hc11
    change (t₁ - t₀) * v.ofLp 1 = 0 at hc11
    have hc21 := congrArg (fun z : V₂ ↦ z.ofLp 1) hv2
    simp only [EuclideanSpace.single] at hc21
    change (t₂ - t₀) * v.ofLp 1 = 1 at hc21
    rcases mul_eq_zero.mp hc11 with ht_zero | hv_zero
    · rw [ht_zero, zero_mul] at hc10; exact zero_ne_one hc10
    · rw [hv_zero, mul_zero] at hc21; exact zero_ne_one hc21
  have hA2_top : ∃ p₀ : V₂, Set.range x ⊆ Metric.eball p₀ ⊤ :=
    ⟨0, fun z _ ↦ by rw [Metric.mem_eball]; exact edist_lt_top z 0⟩
  refine ⟨hcurv, hinj, hsup2, hsup3, hnot_geo, ?_, ?_⟩
  · exact unique_sampleMEstimator_of_isLossC2 𝓘(ℝ, V₂) (isLossC1_huberLoss one_pos)
      (isLossC2_huberLoss one_pos) hsup2.symm.le hA2_top hnot_geo
  · exact unique_sampleMEstimator_of_isLossC3 𝓘(ℝ, V₂) (isLossC1_lpLoss (by norm_num))
      (isLossC3_lpLoss (by norm_num)) hsup3.symm.le hA2_top

/-- `WithMetric.ofWithMetric : WithMetric g → M` as a `RiemannianIsometry` when `M` carries `g`. -/
private def withMetricRiemannianIsometry
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hg : RiemannianBundle.g (E := fun x : M ↦ TangentSpace I x) = g.toRiemannianMetric) :
    RiemannianIsometry I I (WithMetric g) M where
  toDiffeomorph := WithMetric.diffeomorph g ∞
  inner_mfderiv' x v w := by
    rw [show ⇑(WithMetric.diffeomorph g ∞) = WithMetric.ofWithMetric from
      WithMetric.coe_diffeomorph ∞, WithMetric.inner_def]
    change RiemannianBundle.g.inner x.ofWithMetric _ _ = _
    rw [hg]
    rfl

/-- Transport a normal ball along a `RiemannianIsometry` `Φ : M → N`. -/
private theorem isNormalDomain_ball_of_riemannianIsometry
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [I.Boundaryless] [T2Space M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]
    (Φ : RiemannianIsometry I J M N) {p : M} {r : ℝ}
    (hU : Manifold.IsNormalDomain J N (Φ p) (Metric.ball 0 r)) :
    Manifold.IsNormalDomain I M p (Metric.ball 0 r) := by
  have hr : 0 < r := by simpa [mem_ball_zero_iff] using hU.zero_mem
  have hmaps : MapsTo (mfderiv I J Φ p) (Metric.ball (0 : TangentSpace I p) r)
      (Metric.ball (0 : TangentSpace J (Φ p)) r) := fun v hv ↦ by
    rw [mem_ball_zero_iff, Φ.norm_mfderiv]
    exact mem_ball_zero_iff.1 hv
  refine ⟨Metric.isOpen_ball, Metric.mem_ball_self hr,
    (convex_ball (0 : TangentSpace I p) r).starConvex (Metric.mem_ball_self hr),
    fun v hv ↦ Φ.mfderiv_mem_expDomain_iff.1 (hU.subset_expDomain (hmaps hv)),
    fun v hv w hw hvw ↦ Φ.mfderiv_injective p (hU.injOn (hmaps hv) (hmaps hw) (by
      rw [Φ.riemannianExp_mfderiv, Φ.riemannianExp_mfderiv, hvw])),
    fun ⟨v, hv⟩ ↦ ?_⟩
  let dΦ : TangentSpace I p ≃L[ℝ] TangentSpace J (Φ p) :=
    Φ.toDiffeomorph.mfderivToContinuousLinearEquiv (by simp) p
  have hdΦ_apply (w : TangentSpace I p) : dΦ w = mfderiv I J Φ p w :=
    DFunLike.congr_fun (Φ.toDiffeomorph.mfderivToContinuousLinearEquiv_coe (by simp)) w
  have hcomp : Manifold.riemannianExp I M p =
      Φ.symm ∘ (Manifold.riemannianExp J N (Φ p) ∘ dΦ) := by
    funext w
    simp only [Function.comp_apply, hdΦ_apply, Φ.riemannianExp_mfderiv, Φ.symm_apply_apply]
  have hld1 : IsLocalDiffeomorphAt 𝓘(ℝ, TangentSpace I p) 𝓘(ℝ, TangentSpace J (Φ p)) ∞ dΦ v := by
    have h := dΦ.toDiffeomorph.isLocalDiffeomorph v
    rwa [ContinuousLinearEquiv.coe_toDiffeomorph] at h
  have hld2 : IsLocalDiffeomorphAt 𝓘(ℝ, TangentSpace J (Φ p)) J ∞
      (Manifold.riemannianExp J N (Φ p)) (dΦ v) :=
    hU.isLocalDiffeomorphOn ⟨dΦ v, by rw [hdΦ_apply]; exact hmaps hv⟩
  have hld3 : IsLocalDiffeomorphAt J I ∞ Φ.symm (Manifold.riemannianExp J N (Φ p) (dΦ v)) :=
    Φ.symm.toDiffeomorph.isLocalDiffeomorph _
  rw [hcomp]
  exact IsLocalDiffeomorphAt.comp I M (IsLocalDiffeomorphAt.comp J N hld1 hld2) hld3

/-- Abstract two-dimensional constant-curvature-1 sphere witness avoiding reducible
`MetricSpace.ofRiemannianMetric` unfolding during typeclass unification. -/
private theorem sphereTwo_witness_abstract
    {N : Type} [MetricSpace N] [CompleteSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) N]
    [IsManifold (𝓡 2) ∞ N]
    [RiemannianBundle (fun y : N ↦ TangentSpace (𝓡 2) y)]
    [IsContMDiffRiemannianBundle (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun y : N ↦ TangentSpace (𝓡 2) y)]
    [IsRiemannianManifold (𝓡 2) N]
    (hconst : (leviCivitaConnection (𝓡 2) N).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection (𝓡 2)) 1)
    (hnormal : ∀ q : N, IsNormalDomain (𝓡 2) N q (Metric.ball 0 Real.pi))
    (p₀ : N) :
    ∃ x : Fin 3 → N,
      (x 0 ≠ x 1 ∧ x 1 ≠ x 2 ∧ x 0 ≠ x 2) ∧
      sectionalCurvatureSup (𝓡 2) N = 1 ∧
      ¬ sectionalCurvatureSup (𝓡 2) N ≤ 0 ∧
      ENNReal.ofReal Real.pi ≤ injectivityRadius (𝓡 2) N ∧
      ENNReal.ofReal (Real.pi / 2) ≤ supportRadiusC3 (𝓡 2) N ∧
      (∃! m : N, m ∈ sampleMEstimatorSet (lpLoss 3) x) := by
  have hdim : Module.finrank ℝ (TangentSpace (𝓡 2) p₀) = 2 := by
    rw [TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin]
  obtain ⟨b⟩ : Nonempty (OrthonormalBasis (Fin 2) ℝ (TangentSpace (𝓡 2) p₀)) :=
    ⟨(stdOrthonormalBasis ℝ (TangentSpace (𝓡 2) p₀)).reindex (finCongr hdim)⟩
  let u₀ : TangentSpace (𝓡 2) p₀ := b 0
  let u₁ : TangentSpace (𝓡 2) p₀ := b 1
  have hu₀_norm : ‖u₀‖ = 1 := b.orthonormal.1 0
  have hu₁_norm : ‖u₁‖ = 1 := b.orthonormal.1 1
  have hu₀₁_ne : u₀ ≠ u₁ := by
    intro h
    have h01 : inner ℝ u₀ u₁ = 0 := b.orthonormal.2 (by decide)
    rw [← h, real_inner_self_eq_norm_sq, hu₀_norm] at h01
    norm_num at h01
  let v₁ : TangentSpace (𝓡 2) p₀ := (1 / 2 : ℝ) • u₀
  let v₂ : TangentSpace (𝓡 2) p₀ := (1 / 2 : ℝ) • u₁
  have hv₁_norm : ‖v₁‖ = 1 / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), hu₀_norm, mul_one]
  have hv₂_norm : ‖v₂‖ = 1 / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), hu₁_norm, mul_one]
  have hhalf_lt : (1 / 2 : ℝ) < Real.pi / 2 := by linarith [Real.two_le_pi]
  have hhalf_pi : (1 / 2 : ℝ) < Real.pi := by linarith [Real.two_le_pi]
  have hv₁_pi : v₁ ∈ Metric.ball (0 : TangentSpace (𝓡 2) p₀) Real.pi := by
    rw [Metric.mem_ball, dist_zero_right, hv₁_norm]; exact hhalf_pi
  have hv₂_pi : v₂ ∈ Metric.ball (0 : TangentSpace (𝓡 2) p₀) Real.pi := by
    rw [Metric.mem_ball, dist_zero_right, hv₂_norm]; exact hhalf_pi
  let x : Fin 3 → N := ![p₀, riemannianExp (𝓡 2) N p₀ v₁, riemannianExp (𝓡 2) N p₀ v₂]
  have hcurv_le : sectionalCurvatureSup (𝓡 2) N ≤ 1 := by
    rw [show (1 : EReal) = ((1 : ℝ) : EReal) from rfl, sectionalCurvatureSup_le_coe_iff]
    intro p u v huv
    exact ((hconst.hasSectionalCurvatureAt p).sectionalCurvature_eq u v huv).le
  have hcurv_ge : (1 : EReal) ≤ sectionalCurvatureSup (𝓡 2) N := by
    have heq : ![u₀, u₁] = b := by
      funext i
      fin_cases i <;> rfl
    have huv : LinearIndependent ℝ ![u₀, u₁] := heq ▸ b.orthonormal.linearIndependent
    have hval := (hconst.hasSectionalCurvatureAt p₀).sectionalCurvature_eq u₀ u₁ huv
    exact le_sSup ⟨1, ⟨p₀, u₀, u₁, huv, hval⟩, rfl⟩
  have hcurv_eq : sectionalCurvatureSup (𝓡 2) N = 1 := le_antisymm hcurv_le hcurv_ge
  have hcurv_not_nonpos : ¬ sectionalCurvatureSup (𝓡 2) N ≤ 0 := by
    rw [hcurv_eq]; norm_num
  have hinj_ge : ENNReal.ofReal Real.pi ≤ injectivityRadius (𝓡 2) N := by
    rw [injectivityRadius_def, le_iInf_iff]
    intro p
    rw [injectivityRadiusAt_def, le_iInf_iff]
    rintro ⟨v, hv⟩
    rw [Metric.mem_sphere, dist_zero_right] at hv
    refine le_of_forall_lt fun c hc ↦ ?_
    have hlt_real : c.toReal < Real.pi := ENNReal.toReal_lt_of_lt_ofReal hc
    set t : ℝ := max 0 ((c.toReal + Real.pi) / 2)
    have ht_nonneg : 0 ≤ t := le_max_left _ _
    have ht_lt_pi : t < Real.pi := max_lt Real.pi_pos (by linarith)
    have hmem : t • v ∈ Metric.ball (0 : TangentSpace (𝓡 2) p) Real.pi := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht_nonneg, hv, mul_one]
      exact ht_lt_pi
    have hdist : dist p (riemannianExp (𝓡 2) N p (t • v)) = t := by
      rw [(hnormal p).dist_riemannianExp_eq_of_mem_ball Subset.rfl hmem, norm_smul,
        Real.norm_of_nonneg ht_nonneg, hv, mul_one]
    have hle := le_cutTime_of_dist_eq (I := 𝓡 2) (M := N) ht_nonneg hdist
    have hc_lt_t : c < ENNReal.ofReal t := by
      have hne_top : c ≠ ⊤ := (hc.trans_le le_top).ne
      have ht_pos : 0 < t :=
        lt_of_lt_of_le (by linarith [ENNReal.toReal_nonneg (a := c), Real.pi_pos])
          (le_max_right _ _)
      rw [← ENNReal.ofReal_toReal hne_top]
      exact (ENNReal.ofReal_lt_ofReal_iff ht_pos).mpr (lt_max_of_lt_right (by linarith))
    exact hc_lt_t.trans_le hle
  have hsup3_ge : ENNReal.ofReal (Real.pi / 2) ≤ supportRadiusC3 (𝓡 2) N := by
    simp only [supportRadiusC3_def, ↓reduceIte, hcurv_eq, EReal.toReal_one,
      supportRadiusC3OfBound_def, zero_lt_one, ↓reduceIte, Real.sqrt_one, div_one]
    have hmin : ENNReal.ofReal Real.pi ≤
        min (ENNReal.ofReal Real.pi) (injectivityRadius (𝓡 2) N) :=
      le_min le_rfl hinj_ge
    calc ENNReal.ofReal (Real.pi / 2)
        = (2⁻¹ : ℝ≥0∞) * ENNReal.ofReal Real.pi := by
          rw [div_eq_inv_mul, ENNReal.ofReal_mul (by norm_num),
            ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
      _ ≤ (2⁻¹ : ℝ≥0∞) * min (ENNReal.ofReal Real.pi) (injectivityRadius (𝓡 2) N) :=
          mul_le_mul_right hmin _
  have hUp₀ := hnormal p₀
  have h0_pi : (0 : TangentSpace (𝓡 2) p₀) ∈ Metric.ball 0 Real.pi :=
    Metric.mem_ball_self Real.pi_pos
  have hv₁_ne0 : (0 : TangentSpace (𝓡 2) p₀) ≠ v₁ := by
    intro h
    have h0 := congrArg norm h
    rw [norm_zero, hv₁_norm] at h0
    norm_num at h0
  have hv₂_ne0 : (0 : TangentSpace (𝓡 2) p₀) ≠ v₂ := by
    intro h
    have h0 := congrArg norm h
    rw [norm_zero, hv₂_norm] at h0
    norm_num at h0
  have hv₁₂_ne : v₁ ≠ v₂ := fun h ↦ hu₀₁_ne (smul_right_injective _ (by norm_num) h)
  have hx01 : x 0 ≠ x 1 := by
    change p₀ ≠ riemannianExp (𝓡 2) N p₀ v₁
    nth_rw 1 [← riemannianExp_zero (I := 𝓡 2) p₀]
    exact fun h ↦ hv₁_ne0 (hUp₀.injOn h0_pi hv₁_pi h)
  have hx12 : x 1 ≠ x 2 := by
    change riemannianExp (𝓡 2) N p₀ v₁ ≠ riemannianExp (𝓡 2) N p₀ v₂
    exact fun h ↦ hv₁₂_ne (hUp₀.injOn hv₁_pi hv₂_pi h)
  have hx02 : x 0 ≠ x 2 := by
    change p₀ ≠ riemannianExp (𝓡 2) N p₀ v₂
    nth_rw 1 [← riemannianExp_zero (I := 𝓡 2) p₀]
    exact fun h ↦ hv₂_ne0 (hUp₀.injOn h0_pi hv₂_pi h)
  have hA2_ball : Set.range x ⊆ Metric.eball p₀ (ENNReal.ofReal (Real.pi / 2)) := by
    rintro y ⟨i, rfl⟩
    rw [Metric.mem_eball, edist_dist]
    refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_
    fin_cases i
    · change dist p₀ p₀ < Real.pi / 2
      rw [dist_self]
      exact Real.pi_div_two_pos
    · change dist (riemannianExp (𝓡 2) N p₀ v₁) p₀ < Real.pi / 2
      rw [dist_comm, hUp₀.dist_riemannianExp_eq_of_mem_ball Subset.rfl hv₁_pi, hv₁_norm]
      exact hhalf_lt
    · change dist (riemannianExp (𝓡 2) N p₀ v₂) p₀ < Real.pi / 2
      rw [dist_comm, hUp₀.dist_riemannianExp_eq_of_mem_ball Subset.rfl hv₂_pi, hv₂_norm]
      exact hhalf_lt
  refine ⟨x, ⟨hx01, hx12, hx02⟩, hcurv_eq, hcurv_not_nonpos, hinj_ge, hsup3_ge, ?_⟩
  exact unique_sampleMEstimator_of_isLossC3 (𝓡 2) (isLossC1_lpLoss (by norm_num))
    (isLossC3_lpLoss (by norm_num)) hsup3_ge ⟨p₀, hA2_ball⟩

/-- **Concrete 2D positive-curvature compact witness (round unit 2-sphere `S²`)**:
On the compact 2-dimensional round unit sphere `N = WithMetric (sphereModelMetric 1 one_pos)`
equipped with its intrinsic Riemannian metric `MetricSpace.ofRiemannianMetric (𝓡 2) N`:
- `CompactSpace N`, `CompleteSpace N`, and `IsRiemannianManifold (𝓡 2) N` hold;
- `sectionalCurvatureSup (𝓡 2) N = 1` (in particular `¬ sectionalCurvatureSup (𝓡 2) N ≤ 0`);
- `ENNReal.ofReal Real.pi ≤ injectivityRadius (𝓡 2) N`, hence
  `ENNReal.ofReal (Real.pi / 2) ≤ supportRadiusC3 (𝓡 2) N`;
- there exists a pairwise distinct 3-point sample `x : Fin 3 → N` contained in an intrinsic open
  ball of radius `π / 2 ≤ supportRadiusC3 (𝓡 2) N`;
- hence Theorem 2(b) Case II (`Δ = 1 > 0`) and Corollary 2(b) yield a unique sample M-estimator
  for the `(C3)` loss `lpLoss 3`. -/
theorem unique_sampleMEstimator_sphereTwo_lpLoss :
    ∃ (N : Type) (_ : MetricSpace N) (_ : CompleteSpace N) (_ : CompactSpace N)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) N)
      (_ : IsManifold (𝓡 2) ∞ N)
      (_ : RiemannianBundle (fun y : N ↦ TangentSpace (𝓡 2) y))
      (_ : IsContMDiffRiemannianBundle (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
        (fun y : N ↦ TangentSpace (𝓡 2) y))
      (_ : IsRiemannianManifold (𝓡 2) N)
      (x : Fin 3 → N),
      (x 0 ≠ x 1 ∧ x 1 ≠ x 2 ∧ x 0 ≠ x 2) ∧
      sectionalCurvatureSup (𝓡 2) N = 1 ∧
      ¬ sectionalCurvatureSup (𝓡 2) N ≤ 0 ∧
      ENNReal.ofReal Real.pi ≤ injectivityRadius (𝓡 2) N ∧
      ENNReal.ofReal (Real.pi / 2) ≤ supportRadiusC3 (𝓡 2) N ∧
      (∃! m : N, m ∈ sampleMEstimatorSet (lpLoss 3) x) := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let gS := sphereModelMetric 1 one_pos
  let N := WithMetric gS
  have hT3 : T3Space N := (WithMetric.homeomorph gS).isEmbedding.t3Space
  have hT2 : T2Space N := inferInstance
  have hPre : PreconnectedSpace N := by
    have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_cast
    have _ : PreconnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      Subtype.preconnectedSpace (isPathConnected_sphere
        (E := EuclideanSpace ℝ (Fin 3)) hrank 0 zero_le_one).isConnected.isPreconnected
    exact DenseRange.preconnectedSpace (WithMetric.homeomorph gS).symm.surjective.denseRange
      (WithMetric.homeomorph gS).symm.continuous
  let _ : RiemannianBundle (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      TangentSpace (𝓡 2) x) := ⟨gS.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        TangentSpace (𝓡 2) x) := Bundle.instIsContMDiffRiemannianBundle gS
  let Φ : RiemannianIsometry (𝓡 2) (𝓡 2) N
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    withMetricRiemannianIsometry gS rfl
  have hconst : (leviCivitaConnection (𝓡 2) N).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection (𝓡 2)) 1 :=
    (Φ.hasConstantSectionalCurvature_iff 1).1 (hasConstantSectionalCurvature_sphereModel 1 one_pos)
  have hnormal : ∀ q : N, IsNormalDomain (𝓡 2) N q (Metric.ball 0 Real.pi) := fun q ↦
    isNormalDomain_ball_of_riemannianIsometry Φ
      (isNormalDomain_ball_sphereModel 1 one_pos Real.pi_pos
        (by rw [Real.sqrt_one, div_one]) (Φ q))
  let p₀ : N := WithMetric.toWithMetric gS ⟨EuclideanSpace.single 0 1, by simp⟩
  let _ : MetricSpace N := MetricSpace.ofRiemannianMetric (𝓡 2) N
  have hcomp : CompleteSpace N := complete_of_compact
  refine ⟨N, inferInstance, hcomp, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, ?_⟩
  exact sphereTwo_witness_abstract hconst hnormal p₀

end ConcreteWitnesses

end

end Papers.arxiv_2508_16149
