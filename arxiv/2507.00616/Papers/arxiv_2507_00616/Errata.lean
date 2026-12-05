module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathaël Da Costa, Bálint Mucsányi, Philipp
   Hennig, "Geometric Gaussian Approximations of Probability Distributions", arXiv:2507.00616v1,
   https://arxiv.org/abs/2507.00616. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Papers.arxiv_2507_00616.Defs
public import Papers.arxiv_2507_00616.Relationship
public import Papers.arxiv_2507_00616.Rosenblatt
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Geodesic
import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic

/-!
# Counterexamples for Compiled Claims in `arXiv:2507.00616v1`

This module constructs three explicit genuine-carrier counterexamples documenting mathematical gaps
in Nathaël Da Costa, Bálint Mucsányi, and Philipp Hennig, *Geometric Gaussian Approximations of
Probability Distributions* (`arXiv:2507.00616v1`):

1. **Incomplete flat metric on $\mathbb{R}^1$ (`main.tex:131-134`, Theorem 2)**:
   Pulling back the Euclidean metric on $\mathbb{R}^1$ along $x \mapsto \arctan x$ defines a smooth
   flat Riemannian metric `arctanMetric` on $\mathbb{R}^1$ that is not geodesically complete and
   whose exponential domain at $0$ is a proper subset of $T_0\mathbb{R}^1$
   (`isFlatMetric_arctanMetric`, `not_isGeodesicallyCompleteMetric_arctanMetric`,
   `expDomain_arctanMetric_ne_univ`).
2. **Divergent marginal slice integral in the Rosenblatt proof for $d = 2$ (`main.tex:150-154`,
   Lemma 1)**:
   The smooth strictly positive probability density `spikeDensity` on $\mathbb{R}^2$ integrates to
   $1$ over $\mathbb{R}^2$, yet its vertical slice $y \mapsto f(0, y)$ is not Lebesgue integrable
   (`contDiff_spikeDensity`, `spikeDensity_pos`, `integrable_spikeDensity`,
   `integral_spikeDensity`, `isProbabilityMeasure_spikeMeasure`,
   `not_integrable_spikeDensity_slice_zero`, `not_isRosenblattRegular_spikeDensity`).
3. **Failure of $C^k \to C^{k+1}$ Rosenblatt regularity for $d = 2$ (`main.tex:181`)**:
   The strictly positive $C^1$ probability density `shiftedGaussianDensity` on $\mathbb{R}^2$
   defined via `shiftFn t = t * |t|` has a Rosenblatt transformation whose second coordinate is
   not $C^2$ (`contDiff_one_shiftedGaussianDensity`, `shiftedGaussianDensity_pos`,
   `integrable_shiftedGaussianDensity`, `integral_shiftedGaussianDensity`,
   `rosenblattCoord_one_shiftedGaussianDensity`,
   `not_contDiff_two_rosenblattMap_shiftedGaussianDensity`).

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2507_00616

open Bundle CovariantDerivative Filter Manifold MeasureTheory ProbabilityTheory Real Set TauCeti
  Topology
open scoped ContDiff ENNReal Manifold RealInnerProductSpace

noncomputable section

/-! ### Shared Measure-Preserving Equivalence $\mathbb{R} \times \mathbb{R} \simeq \mathbb{R}^2$ -/

private def prodEquivEuclideanTwo : ℝ × ℝ ≃ᵐ EuclideanSpaceD 2 :=
  (MeasurableEquiv.finTwoArrow (α := ℝ)).symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

private theorem prodEquivEuclideanTwo_apply (p : ℝ × ℝ) :
    prodEquivEuclideanTwo p = WithLp.toLp 2 ![p.1, p.2] := by
  ext i
  fin_cases i <;> rfl

private theorem volume_preserving_prodEquivEuclideanTwo :
    MeasurePreserving prodEquivEuclideanTwo volume volume := by
  have h1 : MeasurePreserving (MeasurableEquiv.finTwoArrow (α := ℝ)).symm volume volume :=
    (volume_preserving_finTwoArrow ℝ).symm (MeasurableEquiv.finTwoArrow (α := ℝ))
  have h2 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)) volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm
  exact h2.comp h1

/-! ### Counterexample 1: Incomplete Flat Metric on $\mathbb{R}^1$ (`main.tex:131-134`) -/

section Counterexample1

/-- The smooth immersion $\mathbb{R}^1 \to \mathbb{R}^1$ given by $x \mapsto \arctan(x_0)$. -/
def arctanMap (x : EuclideanSpaceD 1) : EuclideanSpaceD 1 :=
  WithLp.toLp 2 ![Real.arctan (x 0)]

/-- Unfolding lemma for `arctanMap`. -/
theorem arctanMap_def (x : EuclideanSpaceD 1) :
    arctanMap x = WithLp.toLp 2 ![Real.arctan (x 0)] := by
  rfl

/-- Coordinate evaluation of `arctanMap`. -/
@[simp]
theorem arctanMap_apply (x : EuclideanSpaceD 1) (i : Fin 1) :
    arctanMap x i = Real.arctan (x 0) := by
  fin_cases i
  rfl

private def realToEuclideanOneCLM : ℝ →L[ℝ] EuclideanSpaceD 1 :=
  (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ ℝ)

private theorem realToEuclideanOneCLM_apply (t : ℝ) :
    realToEuclideanOneCLM t = WithLp.toLp 2 ![t] := by
  ext i
  fin_cases i
  rfl

private theorem realToEuclideanOneCLM_proj (v : EuclideanSpaceD 1) :
    realToEuclideanOneCLM (v 0) = v := by
  ext i
  fin_cases i
  rfl

private theorem contDiff_arctanMap : ContDiff ℝ ∞ arctanMap := by
  have hEq : arctanMap = fun x ↦ realToEuclideanOneCLM (Real.arctan (EuclideanSpace.proj 0 x)) := by
    funext x
    rw [arctanMap_def, realToEuclideanOneCLM_apply]
    rfl
  rw [hEq]
  exact (realToEuclideanOneCLM.contDiff.of_le le_top).comp
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).contDiff.of_le le_top).arctan

private theorem hasFDerivAt_arctanMap (x : EuclideanSpaceD 1) :
    HasFDerivAt arctanMap
      ((1 / (1 + (x 0) ^ 2)) • ContinuousLinearMap.id ℝ (EuclideanSpaceD 1)) x := by
  have h1 : HasFDerivAt (fun y : EuclideanSpaceD 1 ↦ Real.arctan (y 0))
      ((1 / (1 + (x 0) ^ 2)) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).hasFDerivAt.arctan
  have h2 := realToEuclideanOneCLM.hasFDerivAt.comp x h1
  have hEq : (⇑realToEuclideanOneCLM ∘ fun y : EuclideanSpaceD 1 ↦ Real.arctan (y 0)) =
      arctanMap := by
    funext y
    rw [Function.comp_apply, arctanMap_def, realToEuclideanOneCLM_apply]
  rw [hEq] at h2
  convert h2 using 1
  ext v i
  simp [realToEuclideanOneCLM_proj]

private theorem mfderiv_arctanMap_apply (x : EuclideanSpaceD 1)
    (v : TangentSpace (EuclideanModel 1) x) :
    mfderiv (EuclideanModel 1) (EuclideanModel 1) arctanMap x v =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (arctanMap x)).symm
        ((1 / (1 + (x 0) ^ 2)) • NormedSpace.fromTangentSpace (𝕜 := ℝ) x v) := by
  rw [mfderiv_eq_fderiv, (hasFDerivAt_arctanMap x).fderiv]
  simp

private theorem mfderiv_arctanMap_injective (x : EuclideanSpaceD 1) :
    Function.Injective (mfderiv (EuclideanModel 1) (EuclideanModel 1) arctanMap x) := by
  intro v w hEq
  rw [mfderiv_arctanMap_apply, mfderiv_arctanMap_apply] at hEq
  have hEq' := (NormedSpace.fromTangentSpace (𝕜 := ℝ) (arctanMap x)).symm.injective hEq
  have hc : (1 / (1 + (x 0) ^ 2) : ℝ) ≠ 0 := by positivity
  exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).injective
    (smul_right_injective (EuclideanSpaceD 1) hc hEq')

/-- The smooth Riemannian metric on $\mathbb{R}^1$ obtained by pulling back the standard Euclidean
metric along `arctanMap`. It is isometric to the bounded open interval $(-\pi/2, \pi/2)$ and hence
flat but geodesically incomplete (`main.tex:131-134`). -/
def arctanMetric : EuclideanRiemannianMetric 1 :=
  (euclideanMetric 1).pullback arctanMap
    (contDiff_arctanMap.contMDiff.of_le (by simp))
    mfderiv_arctanMap_injective

/-- The fiberwise inner product of `arctanMetric`. -/
@[simp]
theorem arctanMetric_inner (x : EuclideanSpaceD 1)
    (v w : TangentSpace (EuclideanModel 1) x) :
    arctanMetric.inner x v w =
      inner ℝ (mfderiv (EuclideanModel 1) (EuclideanModel 1) arctanMap x v)
        (mfderiv (EuclideanModel 1) (EuclideanModel 1) arctanMap x w) := by
  rw [arctanMetric, Bundle.ContMDiffRiemannianMetric.pullback_inner, euclideanMetric_inner]
  rfl

/-- `arctanMetric` is a flat Riemannian metric on $\mathbb{R}^1$ (every 1-dimensional Riemannian
manifold has vanishing sectional curvature). -/
theorem isFlatMetric_arctanMetric : IsFlatMetric arctanMetric := by
  rw [isFlatMetric_def]
  have : T2Space (TauCeti.WithMetric arctanMetric) :=
    (TauCeti.WithMetric.homeomorph arctanMetric).symm.t2Space
  rw [CovariantDerivative.hasConstantSectionalCurvature_iff]
  intro x
  have hfin : Module.finrank ℝ (TangentSpace (EuclideanModel 1) x) ≤ 1 := by
    have h1 : Module.finrank ℝ (EuclideanSpaceD 1) = 1 := finrank_euclideanSpace_fin
    have h2 : Module.finrank ℝ (TangentSpace (EuclideanModel 1) x) =
        Module.finrank ℝ (EuclideanSpaceD 1) := rfl
    omega
  exact CovariantDerivative.hasSectionalCurvatureAt_of_finrank_le_one
    (CovariantDerivative.leviCivitaConnection (EuclideanModel 1)
      (TauCeti.WithMetric arctanMetric))
    (CovariantDerivative.isMetricCompatible_leviCivitaConnection (EuclideanModel 1))
    x 0 hfin

/-- `arctanMap ∘ WithMetric.ofWithMetric` is a local Riemannian isometry from
`WithMetric arctanMetric` to `EuclideanSpaceD 1`. -/
private theorem isLocalRiemannianIsometry_arctanMap :
    TauCeti.IsLocalRiemannianIsometry (EuclideanModel 1) (EuclideanModel 1)
      (arctanMap ∘ TauCeti.WithMetric.ofWithMetric (g := arctanMetric)) := by
  let Φ : TauCeti.WithMetric arctanMetric → EuclideanSpaceD 1 :=
    arctanMap ∘ TauCeti.WithMetric.ofWithMetric (g := arctanMetric)
  have hsmooth : ContMDiff (EuclideanModel 1) (EuclideanModel 1) ∞ Φ :=
    contDiff_arctanMap.contMDiff.comp
      (TauCeti.WithMetric.contMDiff_ofWithMetric (g := arctanMetric) (k := ∞))
  have hinner : ∀ (x : TauCeti.WithMetric arctanMetric)
      (v w : TangentSpace (EuclideanModel 1) x),
      inner ℝ (mfderiv (EuclideanModel 1) (EuclideanModel 1) Φ x v)
        (mfderiv (EuclideanModel 1) (EuclideanModel 1) Φ x w) = inner ℝ v w := by
    intro x v w
    have hcomp : mfderiv (EuclideanModel 1) (EuclideanModel 1) Φ x =
        (mfderiv (EuclideanModel 1) (EuclideanModel 1) arctanMap x.ofWithMetric).comp
          (mfderiv (EuclideanModel 1) (EuclideanModel 1)
            (TauCeti.WithMetric.ofWithMetric (g := arctanMetric)) x) :=
      mfderiv_comp x (contDiff_arctanMap.contMDiff.mdifferentiableAt (by simp))
        ((TauCeti.WithMetric.contMDiff_ofWithMetric (g := arctanMetric) (k := ∞)).mdifferentiableAt
          (by simp))
    rw [hcomp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      TauCeti.WithMetric.inner_def, arctanMetric_inner]
  refine ⟨hsmooth, fun x ↦ ?_, hinner⟩
  set L := mfderiv (EuclideanModel 1) (EuclideanModel 1) Φ x
  have hinj : Function.Injective L := by
    intro v w hEq
    have hsub : L (v - w) = 0 := by rw [map_sub, hEq, sub_self]
    have h0 : inner ℝ (v - w) (v - w) = 0 := by
      rw [← hinner x (v - w) (v - w), hsub, inner_zero_right]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)
  have hdim : Module.finrank ℝ (TangentSpace (EuclideanModel 1) x) =
      Module.finrank ℝ (TangentSpace (EuclideanModel 1) (Φ x)) := rfl
  have hbij : Function.Bijective L.toLinearMap :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩
  exact ⟨(LinearEquiv.ofBijective L.toLinearMap hbij).toContinuousLinearEquiv, rfl⟩

/-- The unit tangent vector $2 e_0$ at $0 \in (\mathbb{R}^1, \mathrm{arctanMetric})$ does not lie in
the exponential domain, because its geodesic escapes to infinity at time $\pi / 4 < 1$. -/
private theorem two_smul_notMem_expDomain_arctanMetric :
    let p₀ : TauCeti.WithMetric arctanMetric := TauCeti.WithMetric.toWithMetric arctanMetric 0
    let e₀ : EuclideanSpaceD 1 := WithLp.toLp 2 ![1]
    let v₀ : TangentSpace (EuclideanModel 1) p₀ :=
      mfderiv (EuclideanModel 1) (EuclideanModel 1)
        (TauCeti.WithMetric.toWithMetric arctanMetric) 0
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : EuclideanSpaceD 1)).symm (2 • e₀))
    v₀ ∉ TauCeti.Manifold.expDomain (EuclideanModel 1) (TauCeti.WithMetric arctanMetric) p₀ := by
  have : T2Space (TauCeti.WithMetric arctanMetric) :=
    (TauCeti.WithMetric.homeomorph arctanMetric).symm.t2Space
  intro p₀ e₀ v₀ hv₀
  let Φ : TauCeti.WithMetric arctanMetric → EuclideanSpaceD 1 :=
    arctanMap ∘ TauCeti.WithMetric.ofWithMetric (g := arctanMetric)
  have hLoc := isLocalRiemannianIsometry_arctanMap
  let I := TauCeti.Manifold.geodesicInterval (EuclideanModel 1)
    (TauCeti.WithMetric arctanMetric) p₀ v₀
  let γ := TauCeti.Manifold.maximalGeodesic (EuclideanModel 1)
    (TauCeti.WithMetric arctanMetric) p₀ v₀
  have h1_mem : (1 : ℝ) ∈ I := TauCeti.Manifold.mem_expDomain_iff.mp hv₀
  have h0_mem : (0 : ℝ) ∈ I := by
    rw [TauCeti.Manifold.mem_geodesicInterval_iff_smul_mem_expDomain, zero_smul]
    exact TauCeti.Manifold.zero_mem_expDomain p₀
  have hI_open : IsOpen I := by
    rw [show I = (fun t : ℝ ↦ t • v₀) ⁻¹'
        TauCeti.Manifold.expDomain (EuclideanModel 1) (TauCeti.WithMetric arctanMetric) p₀ from
      TauCeti.Manifold.geodesicInterval_eq_preimage_expDomain p₀ v₀]
    exact (TauCeti.Manifold.isOpen_expDomain p₀).preimage (continuous_id.smul continuous_const)
  have hI_conv : Convex ℝ I := by
    have hstar := TauCeti.Manifold.starConvex_expDomain (I := EuclideanModel 1)
      (M := TauCeti.WithMetric arctanMetric) p₀
    have hbtw : ∀ {x y t : ℝ}, x ∈ I → y ∈ I → x ≤ t → t ≤ y → t ∈ I := by
      intro x y t hx hy hxt hty
      rw [TauCeti.Manifold.mem_geodesicInterval_iff_smul_mem_expDomain] at hx hy ⊢
      by_cases ht0 : 0 ≤ t
      · by_cases hy0 : y = 0
        · have hz : t = 0 := by linarith
          rw [hz, zero_smul]
          exact TauCeti.Manifold.zero_mem_expDomain p₀
        · have hy_pos : 0 < y := lt_of_le_of_ne (le_trans ht0 hty) (Ne.symm hy0)
          have hmem := hstar hy (sub_nonneg.mpr ((div_le_one hy_pos).mpr hty))
            (div_nonneg ht0 hy_pos.le) (sub_add_cancel 1 _)
          simpa [smul_smul, div_mul_cancel₀ _ hy_pos.ne'] using hmem
      · have ht_neg : t < 0 := lt_of_not_ge ht0
        have hx_neg : x < 0 := lt_of_le_of_lt hxt ht_neg
        have hmem := hstar hx (sub_nonneg.mpr ((div_le_one_of_neg hx_neg).mpr hxt))
          (div_nonneg_of_nonpos ht_neg.le hx_neg.le) (sub_add_cancel 1 _)
        simpa [smul_smul, div_mul_cancel₀ _ hx_neg.ne] using hmem
    intro a ha b hb c d hc hd hcd
    simp only [smul_eq_mul]
    rcases le_total a b with hab | hba
    · exact hbtw ha hb
        (by calc a = c * a + d * a := by rw [← add_mul, hcd, one_mul]
              _ ≤ c * a + d * b := by gcongr)
        (by calc c * a + d * b ≤ c * b + d * b := by gcongr
              _ = b := by rw [← add_mul, hcd, one_mul])
    · exact hbtw hb ha
        (by calc b = c * b + d * b := by rw [← add_mul, hcd, one_mul]
              _ ≤ c * a + d * b := by gcongr)
        (by calc c * a + d * b ≤ c * a + d * a := by gcongr
              _ = a := by rw [← add_mul, hcd, one_mul])
  have hγ_from : TauCeti.Manifold.IsGeodesicCurveOnFrom (EuclideanModel 1) γ I p₀ v₀ :=
    TauCeti.Manifold.isGeodesicCurveOnFrom_maximalGeodesic p₀ v₀
  have hΦγ : TauCeti.Manifold.IsGeodesicCurveOn (EuclideanModel 1) (Φ ∘ γ) I :=
    hLoc.isGeodesicCurveOn_comp hγ_from.isGeodesicCurveOn
  obtain ⟨p, v, hline⟩ :=
    (TauCeti.Manifold.isGeodesicCurveOn_iff_exists_eqOn_add_smul hI_open.uniqueDiffOn
      hI_conv.isPreconnected).mp hΦγ
  have hγ0 : γ 0 = p₀ := TauCeti.Manifold.maximalGeodesic_zero p₀ v₀
  have hp : p = 0 := by
    have h0eq := hline h0_mem
    simp only [Function.comp_apply, zero_smul, add_zero] at h0eq
    rw [← h0eq, hγ0]
    ext i
    simp [Φ, p₀]
  have hγ_eq : ∀ t ∈ I, γ t =
      TauCeti.Manifold.riemannianExp (EuclideanModel 1) (TauCeti.WithMetric arctanMetric) p₀
        (t • v₀) :=
    fun t _ ↦ (TauCeti.Manifold.riemannianExp_smul p₀ v₀ t).symm
  let γExp : ℝ → TauCeti.WithMetric arctanMetric :=
    fun s ↦ TauCeti.Manifold.riemannianExp (EuclideanModel 1)
      (TauCeti.WithMetric arctanMetric) p₀ (s • v₀)
  have hevγ : γ =ᶠ[𝓝 0] γExp :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨I, hI_open.mem_nhds h0_mem, hγ_eq⟩
  have hγ_mdiff : MDifferentiableAt 𝓘(ℝ) (EuclideanModel 1) γ 0 :=
    ((TauCeti.Manifold.contMDiffAt_riemannianExp_smul_zero p₀ v₀).congr_of_eventuallyEq
      hevγ).mdifferentiableAt (by simp)
  have hliftγ : TauCeti.Manifold.curveVelocityLift (EuclideanModel 1) γ 0 =
      Bundle.TotalSpace.mk' (EuclideanSpaceD 1) p₀ v₀ := by
    have h1 : TauCeti.Manifold.curveVelocityLift (EuclideanModel 1) γ 0 =
        TauCeti.Manifold.curveVelocityLift (EuclideanModel 1) γExp 0 := by
      rw [← TauCeti.Manifold.curveVelocityLiftWithin_univ,
        ← TauCeti.Manifold.curveVelocityLiftWithin_univ]
      exact (hevγ.filter_mono nhdsWithin_le_nhds).curveVelocityLiftWithin_eq
        (by rw [hγ0]; simp [γExp])
    rw [h1, TauCeti.Manifold.curveVelocityLift_apply]
    have hcv : TauCeti.Manifold.curveVelocity (EuclideanModel 1) γExp 0 = v₀ :=
      TauCeti.Manifold.curveVelocity_riemannianExp_smul_zero p₀ v₀
    have h0 : γExp 0 = p₀ := by simp [γExp]
    rw [hcv, h0]
  have hΦ_mf : NormedSpace.fromTangentSpace (𝕜 := ℝ) (Φ p₀)
      (mfderiv (EuclideanModel 1) (EuclideanModel 1) Φ p₀ v₀) = 2 • e₀ := by
    have hcomp : mfderiv (EuclideanModel 1) (EuclideanModel 1) Φ p₀ =
        (mfderiv (EuclideanModel 1) (EuclideanModel 1) arctanMap p₀.ofWithMetric).comp
          (mfderiv (EuclideanModel 1) (EuclideanModel 1)
            (TauCeti.WithMetric.ofWithMetric (g := arctanMetric)) p₀) :=
      mfderiv_comp p₀ (contDiff_arctanMap.contMDiff.mdifferentiableAt (by simp))
        ((TauCeti.WithMetric.contMDiff_ofWithMetric (g := arctanMetric) (k := ∞)).mdifferentiableAt
          (by simp))
    rw [hcomp, ContinuousLinearMap.comp_apply]
    have hof : mfderiv (EuclideanModel 1) (EuclideanModel 1)
        (TauCeti.WithMetric.ofWithMetric (g := arctanMetric)) p₀ v₀ =
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : EuclideanSpaceD 1)).symm (2 • e₀) :=
      TauCeti.WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric (0 : EuclideanSpaceD 1) _
    have hp₀ : p₀.ofWithMetric = 0 := TauCeti.WithMetric.ofWithMetric_toWithMetric arctanMetric 0
    have hcast : ∀ (q : EuclideanSpaceD 1) (hq : p₀.ofWithMetric = q)
        (u : TangentSpace (EuclideanModel 1) p₀.ofWithMetric),
        NormedSpace.fromTangentSpace (𝕜 := ℝ) (arctanMap p₀.ofWithMetric)
          (mfderiv (EuclideanModel 1) (EuclideanModel 1) arctanMap p₀.ofWithMetric u) =
          NormedSpace.fromTangentSpace (𝕜 := ℝ) (arctanMap q)
            (mfderiv (EuclideanModel 1) (EuclideanModel 1) arctanMap q (hq ▸ u)) := by
      intro q hq u; subst hq; rfl
    change NormedSpace.fromTangentSpace (𝕜 := ℝ) (arctanMap p₀.ofWithMetric) _ = 2 • e₀
    rw [hcast 0 hp₀, mfderiv_arctanMap_apply, ContinuousLinearEquiv.apply_symm_apply]
    have hof' : hp₀ ▸ mfderiv (EuclideanModel 1) (EuclideanModel 1)
        (TauCeti.WithMetric.ofWithMetric (g := arctanMetric)) p₀ v₀ =
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : EuclideanSpaceD 1)).symm (2 • e₀) := by
      simpa [p₀] using hof
    rw [hof', ContinuousLinearEquiv.apply_symm_apply]
    simp
  have hv : v = 2 • e₀ := by
    have hev : (Φ ∘ γ) =ᶠ[𝓝 0] (fun t : ℝ ↦ p + t • v) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨I, hI_open.mem_nhds h0_mem, hline⟩
    have hlift_eq : TauCeti.Manifold.curveVelocityLift (EuclideanModel 1) (Φ ∘ γ) 0 =
        TauCeti.Manifold.curveVelocityLift (EuclideanModel 1) (fun t : ℝ ↦ p + t • v) 0 := by
      rw [← TauCeti.Manifold.curveVelocityLiftWithin_univ,
        ← TauCeti.Manifold.curveVelocityLiftWithin_univ]
      exact (hev.filter_mono nhdsWithin_le_nhds).curveVelocityLiftWithin_eq (hline h0_mem)
    have htan := TauCeti.Manifold.tangentMap_curveVelocityLift (hLoc.mdifferentiableAt (γ 0))
      hγ_mdiff
    have hboth : TauCeti.Manifold.curveVelocityLift (EuclideanModel 1) (fun t : ℝ ↦ p + t • v) 0 =
        tangentMap (EuclideanModel 1) (EuclideanModel 1) Φ
          (Bundle.TotalSpace.mk' (EuclideanSpaceD 1) p₀ v₀) := by
      rw [← hlift_eq, ← htan, hliftγ]
    have hproj := congrArg (fun z : TangentBundle (EuclideanModel 1) (EuclideanSpaceD 1) ↦
      NormedSpace.fromTangentSpace (𝕜 := ℝ) z.proj z.2) hboth
    have hlhs : NormedSpace.fromTangentSpace (𝕜 := ℝ)
        (TauCeti.Manifold.curveVelocityLift (EuclideanModel 1) (fun t : ℝ ↦ p + t • v) 0).proj
        (TauCeti.Manifold.curveVelocityLift (EuclideanModel 1) (fun t : ℝ ↦ p + t • v) 0).2 =
        v := by
      rw [TauCeti.Manifold.curveVelocityLift_apply,
        TauCeti.Manifold.curveVelocity_eq_deriv]
      have hd : HasDerivAt (fun t : ℝ ↦ p + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
      rw [hd.deriv]
      rfl
    have hrhs : NormedSpace.fromTangentSpace (𝕜 := ℝ)
        (tangentMap (EuclideanModel 1) (EuclideanModel 1) Φ
          (Bundle.TotalSpace.mk' (EuclideanSpaceD 1) p₀ v₀)).proj
        (tangentMap (EuclideanModel 1) (EuclideanModel 1) Φ
          (Bundle.TotalSpace.mk' (EuclideanSpaceD 1) p₀ v₀)).2 = 2 • e₀ := by
      exact hΦ_mf
    rw [hlhs, hrhs] at hproj
    exact hproj
  have h1eq := hline h1_mem
  dsimp only [Function.comp_apply] at h1eq
  rw [hp, hv, zero_add, one_smul] at h1eq
  have hcoord : Real.arctan ((γ 1).ofWithMetric 0) = 2 := by
    have hc := congrArg (fun z : EuclideanSpaceD 1 ↦ z 0) h1eq
    simpa [Φ, e₀] using hc
  have hlt : Real.arctan ((γ 1).ofWithMetric 0) < π / 2 := Real.arctan_lt_pi_div_two _
  have hpi : π / 2 < 2 := by linarith [Real.pi_lt_four]
  linarith

/-- **Counterexample 1 (`main.tex:131-134`, Theorem 2)**: `arctanMetric` is a smooth flat Riemannian
metric on $\mathbb{R}^1$ that is not geodesically complete, showing that flatness alone does not
imply geodesic completeness. -/
theorem not_isGeodesicallyCompleteMetric_arctanMetric :
    ¬ IsGeodesicallyCompleteMetric arctanMetric := by
  intro hcomp
  rw [isGeodesicallyCompleteMetric_def] at hcomp
  have hdom : TauCeti.Manifold.expDomain (EuclideanModel 1)
      (TauCeti.WithMetric arctanMetric) (TauCeti.WithMetric.toWithMetric arctanMetric 0) = univ :=
    TauCeti.Manifold.expDomain_eq_univ_iff.mpr (hcomp 0)
  have hnot := two_smul_notMem_expDomain_arctanMetric
  dsimp only at hnot
  exact hnot (hdom ▸ mem_univ _)

/-- Under the flat metric `arctanMetric` on $\mathbb{R}^1$, the domain of definition of the
exponential map at $0$ is strictly smaller than the full tangent space $T_0 \mathbb{R}^1$, so
$\boldsymbol{\exp}_0$ is not a globally defined diffeomorphism $T_0 \mathbb{R}^1 \to \mathbb{R}^1$
(`main.tex:131`). -/
theorem expDomain_arctanMetric_ne_univ :
    TauCeti.Manifold.expDomain (EuclideanModel 1) (TauCeti.WithMetric arctanMetric)
      (TauCeti.WithMetric.toWithMetric arctanMetric 0) ≠ Set.univ := by
  intro hdom
  have hnot := two_smul_notMem_expDomain_arctanMetric
  dsimp only at hnot
  exact hnot (hdom ▸ mem_univ _)

end Counterexample1

/-! ### Counterexample 2: Divergent Slice Integral in Rosenblatt Proof (`main.tex:150-154`) -/

section Counterexample2

/-- A smooth compactly supported bump function on $\mathbb{R}$ equal to $1$ on $[-1/4, 1/4]$ and
supported inside $(-1/2, 1/2)$. -/
def spikeBump : ContDiffBump (0 : ℝ) where
  rIn := 1 / 4
  rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private theorem spikeBump_zero : spikeBump 0 = 1 :=
  spikeBump.one_of_mem_closedBall (by simp [spikeBump])

private theorem spikeBump_zero_of_half_le {t : ℝ} (ht : 1 / 2 ≤ |t|) : spikeBump t = 0 := by
  apply spikeBump.zero_of_le_dist
  simpa [spikeBump, Real.dist_eq] using ht

private theorem integrable_spikeBump : Integrable (spikeBump : ℝ → ℝ) volume :=
  spikeBump.continuous.integrable_of_hasCompactSupport spikeBump.hasCompactSupport

private theorem integral_spikeBump_pos : 0 < ∫ t : ℝ, spikeBump t :=
  integral_pos_of_integrable_nonneg_ne_zero spikeBump.continuous integrable_spikeBump
    spikeBump.nonneg' (by simp [spikeBump_zero]) (x := 0)

/-- The $n$-th smooth localized spike centered at $(0, 2(n+1)) \in \mathbb{R}^2$ with horizontal
width $2^{-n}$ and vertical width $1$. -/
def spikeTerm (n : ℕ) (x : EuclideanSpaceD 2) : ℝ :=
  spikeBump ((2 : ℝ) ^ n * x 0) * spikeBump (x 1 - 2 * (n + 1 : ℝ))

/-- Unfolding lemma for `spikeTerm`. -/
theorem spikeTerm_def (n : ℕ) (x : EuclideanSpaceD 2) :
    spikeTerm n x = spikeBump ((2 : ℝ) ^ n * x 0) * spikeBump (x 1 - 2 * (n + 1 : ℝ)) := by
  rfl

private theorem spikeTerm_nonneg (n : ℕ) (x : EuclideanSpaceD 2) : 0 ≤ spikeTerm n x :=
  mul_nonneg spikeBump.nonneg spikeBump.nonneg

private theorem contDiff_spikeTerm (n : ℕ) : ContDiff ℝ ∞ (spikeTerm n) := by
  have hx0 : ContDiff ℝ ∞ (fun x : EuclideanSpaceD 2 ↦ (2 : ℝ) ^ n * x 0) :=
    contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff.of_le le_top)
  have hx1 : ContDiff ℝ ∞ (fun x : EuclideanSpaceD 2 ↦ x 1 - 2 * (n + 1 : ℝ)) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff.of_le le_top).sub contDiff_const
  exact (spikeBump.contDiff.comp hx0).mul (spikeBump.contDiff.comp hx1)

/-- Infinite sum of horizontally narrowing, vertically separated smooth spikes along the vertical
axis $x_0 = 0$. -/
def spikeSum (x : EuclideanSpaceD 2) : ℝ :=
  ∑' n : ℕ, spikeTerm n x

/-- Unfolding lemma for `spikeSum`. -/
theorem spikeSum_def (x : EuclideanSpaceD 2) :
    spikeSum x = ∑' n : ℕ, spikeTerm n x := by
  rfl

private theorem spikeTerm_unique_near (x : EuclideanSpaceD 2) :
    ∃ n₀ : ℕ, ∀ y : EuclideanSpaceD 2, |y 1 - x 1| < 1 / 4 →
      ∀ n : ℕ, n ≠ n₀ → spikeTerm n y = 0 := by
  by_cases h : ∃ n₀ : ℕ, ∃ y₀ : EuclideanSpaceD 2,
      |y₀ 1 - x 1| < 1 / 4 ∧ |y₀ 1 - 2 * (n₀ + 1 : ℝ)| < 1 / 2
  · rcases h with ⟨n₀, y₀, hy₀x, hy₀n⟩
    refine ⟨n₀, fun y hyx n hne ↦ ?_⟩
    have hge : (1 / 2 : ℝ) ≤ |y 1 - 2 * (n + 1 : ℝ)| := by
      by_contra hlt
      push Not at hlt
      have h1 : |2 * (n₀ + 1 : ℝ) - x 1| < 3 / 4 := by
        have htri := abs_sub_le (2 * (n₀ + 1 : ℝ)) (y₀ 1) (x 1)
        rw [abs_sub_comm (2 * (n₀ + 1 : ℝ)) (y₀ 1)] at htri
        linarith
      have h2 : |2 * (n + 1 : ℝ) - x 1| < 3 / 4 := by
        have htri := abs_sub_le (2 * (n + 1 : ℝ)) (y 1) (x 1)
        rw [abs_sub_comm (2 * (n + 1 : ℝ)) (y 1)] at htri
        linarith
      have hdiff : |2 * (n₀ + 1 : ℝ) - 2 * (n + 1 : ℝ)| < 3 / 2 := by
        have htri := abs_sub_le (2 * (n₀ + 1 : ℝ)) (x 1) (2 * (n + 1 : ℝ))
        rw [abs_sub_comm (x 1) (2 * (n + 1 : ℝ))] at htri
        linarith
      have hnat : (2 : ℝ) ≤ |2 * (n₀ + 1 : ℝ) - 2 * (n + 1 : ℝ)| := by
        have hne_lt : n < n₀ ∨ n₀ < n := Nat.lt_or_gt.mp hne
        rcases hne_lt with hlt' | hgt'
        · have : (n : ℝ) + 1 ≤ n₀ := by exact_mod_cast hlt'
          rw [abs_of_nonneg (by linarith)]
          linarith
        · have : (n₀ : ℝ) + 1 ≤ n := by exact_mod_cast hgt'
          rw [abs_of_nonpos (by linarith)]
          linarith
      linarith
    rw [spikeTerm_def, spikeBump_zero_of_half_le hge, mul_zero]
  · push Not at h
    refine ⟨0, fun y hyx n _ ↦ ?_⟩
    rw [spikeTerm_def, spikeBump_zero_of_half_le (h n y hyx), mul_zero]

private theorem spikeSum_nonneg (x : EuclideanSpaceD 2) : 0 ≤ spikeSum x := by
  obtain ⟨n₀, hn₀⟩ := spikeTerm_unique_near x
  have hsingle : spikeSum x = spikeTerm n₀ x := by
    rw [spikeSum_def]
    exact tsum_eq_single n₀ fun n hne ↦ hn₀ x (by norm_num) n hne
  rw [hsingle]
  exact spikeTerm_nonneg n₀ x

private theorem contDiff_spikeSum : ContDiff ℝ ∞ spikeSum := by
  rw [contDiff_iff_contDiffAt]
  intro x
  obtain ⟨n₀, hn₀⟩ := spikeTerm_unique_near x
  let U : Set (EuclideanSpaceD 2) := {y | |y 1 - x 1| < 1 / 4}
  have hU_open : IsOpen U :=
    isOpen_lt ((continuous_abs.comp ((EuclideanSpace.proj (1 : Fin 2)).continuous.sub
      continuous_const))) continuous_const
  have hxU : x ∈ U := by simp [U]
  have hev : spikeSum =ᶠ[𝓝 x] spikeTerm n₀ := by
    refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU_open.mem_nhds hxU, fun y hy ↦ ?_⟩
    rw [spikeSum_def]
    exact tsum_eq_single n₀ fun n hne ↦ hn₀ y hy n hne
  exact (contDiff_spikeTerm n₀).contDiffAt.congr_of_eventuallyEq hev

private theorem ofReal_spikeSum_eq_tsum (x : EuclideanSpaceD 2) :
    ENNReal.ofReal (spikeSum x) = ∑' n : ℕ, ENNReal.ofReal (spikeTerm n x) := by
  obtain ⟨n₀, hn₀⟩ := spikeTerm_unique_near x
  have h1 : spikeSum x = spikeTerm n₀ x := by
    rw [spikeSum_def]
    exact tsum_eq_single n₀ fun n hne ↦ hn₀ x (by norm_num) n hne
  have h2 : ∑' n : ℕ, ENNReal.ofReal (spikeTerm n x) = ENNReal.ofReal (spikeTerm n₀ x) :=
    tsum_eq_single n₀ fun n hne ↦ by rw [hn₀ x (by norm_num) n hne, ENNReal.ofReal_zero]
  rw [h1, h2]

private theorem integrable_spikeSum : Integrable spikeSum volume := by
  refine ⟨contDiff_spikeSum.continuous.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hnorm : ∀ x : EuclideanSpaceD 2, ‖spikeSum x‖ₑ = ENNReal.ofReal (spikeSum x) := fun x ↦ by
    rw [Real.eNorm_eq_ofReal (spikeSum_nonneg x)]
  simp_rw [hnorm, ofReal_spikeSum_eq_tsum]
  rw [lintegral_tsum (f := fun n x ↦ ENNReal.ofReal (spikeTerm n x)) (fun n ↦
    (ENNReal.continuous_ofReal.comp (contDiff_spikeTerm n).continuous).measurable.aemeasurable)]
  set I : ℝ := ∫ t : ℝ, spikeBump t
  have hterm : ∀ n : ℕ,
      (∫⁻ x : EuclideanSpaceD 2, ENNReal.ofReal (spikeTerm n x)) =
        ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n) * (ENNReal.ofReal I * ENNReal.ofReal I) := by
    intro n
    have hcomp : ∫⁻ x : EuclideanSpaceD 2, ENNReal.ofReal (spikeTerm n x) =
        ∫⁻ p : ℝ × ℝ,
          ENNReal.ofReal (spikeBump ((2 : ℝ) ^ n * p.1)) *
            ENNReal.ofReal (spikeBump (p.2 - 2 * (n + 1 : ℝ))) := by
      rw [← volume_preserving_prodEquivEuclideanTwo.lintegral_comp_emb
        prodEquivEuclideanTwo.measurableEmbedding]
      refine lintegral_congr fun p ↦ ?_
      rw [prodEquivEuclideanTwo_apply, spikeTerm_def,
        ENNReal.ofReal_mul spikeBump.nonneg]
      rfl
    rw [hcomp, Measure.volume_eq_prod,
      lintegral_prod_mul
        (f := fun u ↦ ENNReal.ofReal (spikeBump ((2 : ℝ) ^ n * u)))
        (g := fun v ↦ ENNReal.ofReal (spikeBump (v - 2 * (n + 1 : ℝ))))
        (ENNReal.continuous_ofReal.comp
          (spikeBump.continuous.comp (continuous_const.mul continuous_id))).measurable.aemeasurable
        (ENNReal.continuous_ofReal.comp
          (spikeBump.continuous.comp (continuous_id.sub continuous_const))).measurable.aemeasurable]
    have h1 : (∫⁻ u : ℝ, ENNReal.ofReal (spikeBump ((2 : ℝ) ^ n * u))) =
        ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n) * ENNReal.ofReal I := by
      have hint_mul : Integrable (fun u : ℝ ↦ spikeBump ((2 : ℝ) ^ n * u)) volume :=
        integrable_spikeBump.comp_mul_left' (by positivity)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_mul
          (Filter.Eventually.of_forall fun _ ↦ spikeBump.nonneg),
        Measure.integral_comp_mul_left (spikeBump : ℝ → ℝ) ((2 : ℝ) ^ n),
        smul_eq_mul, abs_of_pos (by positivity : (0 : ℝ) < ((2 : ℝ) ^ n)⁻¹),
        inv_pow, ENNReal.ofReal_mul (by positivity)]
    have h2 : (∫⁻ v : ℝ, ENNReal.ofReal (spikeBump (v - 2 * (n + 1 : ℝ)))) =
        ENNReal.ofReal I := by
      have hsub : (fun v : ℝ ↦ ENNReal.ofReal (spikeBump (v - 2 * (n + 1 : ℝ)))) =
          fun v : ℝ ↦ ENNReal.ofReal (spikeBump (v + -(2 * (n + 1 : ℝ)))) := by
        funext v; rw [sub_eq_add_neg]
      rw [hsub, lintegral_add_right_eq_self (fun v : ℝ ↦ ENNReal.ofReal (spikeBump v)),
        ← ofReal_integral_eq_lintegral_ofReal integrable_spikeBump
          (Filter.Eventually.of_forall fun _ ↦ spikeBump.nonneg)]
    rw [h1, h2, mul_assoc]
  simp_rw [hterm, ENNReal.tsum_mul_right]
  have hgeom : (∑' n : ℕ, ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n)) = 2 := by
    have hpow : ∀ n : ℕ, ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n) = ((2 : ℝ≥0∞)⁻¹) ^ n := fun n ↦ by
      rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by norm_num),
        ENNReal.ofReal_ofNat]
    simp_rw [hpow, ENNReal.tsum_geometric]
    rw [show (1 - (2 : ℝ≥0∞)⁻¹) = (2 : ℝ≥0∞)⁻¹ by
        rw [ENNReal.sub_eq_of_eq_add (by simp)]
        norm_num [ENNReal.inv_two_add_inv_two],
      inv_inv]
  rw [hgeom]
  exact ENNReal.mul_lt_top (by simp)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)

/-- Unnormalized $C^\infty$ strictly positive density on $\mathbb{R}^2$ obtained by adding
`spikeSum` to the Gaussian envelope $e^{-\|x\|^2}$. -/
def unnormSpike (x : EuclideanSpaceD 2) : ℝ :=
  Real.exp (-(‖x‖ ^ 2)) + spikeSum x

/-- Unfolding lemma for `unnormSpike`. -/
theorem unnormSpike_def (x : EuclideanSpaceD 2) :
    unnormSpike x = Real.exp (-(‖x‖ ^ 2)) + spikeSum x := by
  rfl

private theorem contDiff_unnormSpike : ContDiff ℝ ∞ unnormSpike := by
  have hnorm : ContDiff ℝ ∞ (fun x : EuclideanSpaceD 2 ↦ -(‖x‖ ^ 2)) := by
    have hsq : (fun x : EuclideanSpaceD 2 ↦ -(‖x‖ ^ 2)) = fun x ↦ -⟪x, x⟫ := by
      funext x
      rw [real_inner_self_eq_norm_sq]
    rw [hsq]
    exact (contDiff_id.inner ℝ contDiff_id).neg
  exact ((contDiff_exp.of_le le_top).comp hnorm).add contDiff_spikeSum

private theorem unnormSpike_pos (x : EuclideanSpaceD 2) : 0 < unnormSpike x :=
  add_pos_of_pos_of_nonneg (Real.exp_pos _) (spikeSum_nonneg x)

private theorem integrable_exp_neg_norm_sq_two :
    Integrable (fun x : EuclideanSpaceD 2 ↦ Real.exp (-(‖x‖ ^ 2))) volume := by
  rw [← volume_preserving_prodEquivEuclideanTwo.integrable_comp_emb
    prodEquivEuclideanTwo.measurableEmbedding]
  have hEq : ((fun x : EuclideanSpaceD 2 ↦ Real.exp (-(‖x‖ ^ 2))) ∘ prodEquivEuclideanTwo) =
      fun p : ℝ × ℝ ↦ Real.exp (-(1 : ℝ) * p.1 ^ 2) * Real.exp (-(1 : ℝ) * p.2 ^ 2) := by
    funext p
    rw [Function.comp_apply, prodEquivEuclideanTwo_apply, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, Real.exp_add]
    ring_nf
  rw [hEq]
  exact (integrable_exp_neg_mul_sq zero_lt_one).mul_prod (integrable_exp_neg_mul_sq zero_lt_one)

private theorem integrable_unnormSpike : Integrable unnormSpike volume :=
  integrable_exp_neg_norm_sq_two.add integrable_spikeSum

private theorem integral_unnormSpike_pos : 0 < ∫ y : EuclideanSpaceD 2, unnormSpike y :=
  integral_pos_of_integrable_nonneg_ne_zero contDiff_unnormSpike.continuous integrable_unnormSpike
    (fun x ↦ (unnormSpike_pos x).le) (unnormSpike_pos 0).ne' (x := 0)

/-- **Counterexample 2 (`main.tex:150-154`, Lemma 1 proof)**: Normalized $C^\infty$ strictly
positive probability density on $\mathbb{R}^2$ whose vertical slice at $x_0 = 0$ is not Lebesgue
integrable. -/
def spikeDensity (x : EuclideanSpaceD 2) : ℝ :=
  (∫ y : EuclideanSpaceD 2, unnormSpike y)⁻¹ * unnormSpike x

/-- Unfolding lemma for `spikeDensity`. -/
theorem spikeDensity_def (x : EuclideanSpaceD 2) :
    spikeDensity x = (∫ y : EuclideanSpaceD 2, unnormSpike y)⁻¹ * unnormSpike x := by
  rfl

/-- `spikeDensity` is $C^\infty$ on $\mathbb{R}^2$. -/
theorem contDiff_spikeDensity : ContDiff ℝ ∞ spikeDensity :=
  contDiff_const.mul contDiff_unnormSpike

/-- `spikeDensity` is strictly positive everywhere on $\mathbb{R}^2$. -/
theorem spikeDensity_pos (x : EuclideanSpaceD 2) : 0 < spikeDensity x :=
  mul_pos (inv_pos.mpr integral_unnormSpike_pos) (unnormSpike_pos x)

/-- `spikeDensity` is Lebesgue integrable on $\mathbb{R}^2$. -/
theorem integrable_spikeDensity : Integrable spikeDensity volume :=
  integrable_unnormSpike.const_mul _

/-- `spikeDensity` integrates to $1$ on $\mathbb{R}^2$. -/
theorem integral_spikeDensity : ∫ x : EuclideanSpaceD 2, spikeDensity x = 1 := by
  rw [show spikeDensity = fun x ↦ (∫ y : EuclideanSpaceD 2, unnormSpike y)⁻¹ * unnormSpike x from
      funext spikeDensity_def,
    integral_const_mul, inv_mul_cancel₀ integral_unnormSpike_pos.ne']

/-- The measure on $\mathbb{R}^2$ with density `spikeDensity` is a probability measure. -/
theorem isProbabilityMeasure_spikeMeasure :
    IsProbabilityMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal (spikeDensity x))) := ⟨by
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal integrable_spikeDensity
      (Filter.Eventually.of_forall fun x ↦ (spikeDensity_pos x).le),
    integral_spikeDensity, ENNReal.ofReal_one]⟩

private theorem continuous_sliceZero :
    Continuous (fun y : ℝ ↦ (WithLp.toLp 2 ![0, y] : EuclideanSpaceD 2)) :=
  (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.continuous.comp
    (continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_const; exact continuous_id])

/-- **Counterexample 2 (`main.tex:150-154`)**: The vertical slice $y \mapsto
\mathrm{spikeDensity}(0, y)$ at $x_0 = 0$ is not Lebesgue integrable on $\mathbb{R}$, so the
conditional CDF formula in the proof of Lemma 1 diverges at $x_0 = 0$. -/
theorem not_integrable_spikeDensity_slice_zero :
    ¬ Integrable (fun y : ℝ ↦ spikeDensity (WithLp.toLp 2 ![0, y])) volume := by
  intro hint
  have hfin : (∫⁻ y : ℝ, ENNReal.ofReal (spikeDensity (WithLp.toLp 2 ![0, y]))) < ⊤ := by
    have h2 := hint.2
    rw [HasFiniteIntegral] at h2
    have hEq : (fun y : ℝ ↦ ‖spikeDensity (WithLp.toLp 2 ![0, y])‖ₑ) =
        fun y : ℝ ↦ ENNReal.ofReal (spikeDensity (WithLp.toLp 2 ![0, y])) :=
      funext fun y ↦ Real.eNorm_eq_ofReal (spikeDensity_pos _).le
    rwa [← hEq]
  set c : ℝ := (∫ z : EuclideanSpaceD 2, unnormSpike z)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr integral_unnormSpike_pos
  have hge : ∀ y : ℝ,
      ENNReal.ofReal c * ENNReal.ofReal (spikeSum (WithLp.toLp 2 ![0, y])) ≤
        ENNReal.ofReal (spikeDensity (WithLp.toLp 2 ![0, y])) := fun y ↦ by
    rw [← ENNReal.ofReal_mul hc_pos.le]
    apply ENNReal.ofReal_le_ofReal
    rw [spikeDensity_def, unnormSpike_def]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.exp_pos _).le) hc_pos.le
  have hsum_top : (∫⁻ y : ℝ, ENNReal.ofReal (spikeSum (WithLp.toLp 2 ![0, y]))) = ⊤ := by
    simp_rw [ofReal_spikeSum_eq_tsum]
    rw [lintegral_tsum (f := fun n y ↦ ENNReal.ofReal (spikeTerm n (WithLp.toLp 2 ![0, y])))
      (fun n ↦ (ENNReal.continuous_ofReal.comp
        ((contDiff_spikeTerm n).continuous.comp continuous_sliceZero)).measurable.aemeasurable)]
    have hterm : ∀ n : ℕ,
        (∫⁻ y : ℝ, ENNReal.ofReal (spikeTerm n (WithLp.toLp 2 ![0, y]))) =
          ENNReal.ofReal (∫ t : ℝ, spikeBump t) := fun n ↦ by
      have hEq : (fun y : ℝ ↦ ENNReal.ofReal (spikeTerm n (WithLp.toLp 2 ![0, y]))) =
          fun y : ℝ ↦ ENNReal.ofReal (spikeBump (y + -(2 * (n + 1 : ℝ)))) := by
        funext y
        simp [spikeTerm_def, spikeBump_zero, sub_eq_add_neg]
      rw [hEq, lintegral_add_right_eq_self (fun y : ℝ ↦ ENNReal.ofReal (spikeBump y)),
        ← ofReal_integral_eq_lintegral_ofReal integrable_spikeBump
          (Filter.Eventually.of_forall fun _ ↦ spikeBump.nonneg)]
    simp_rw [hterm]
    exact ENNReal.tsum_const_eq_top_of_ne_zero
      (ENNReal.ofReal_pos.mpr integral_spikeBump_pos).ne'
  have htop_le : ⊤ ≤ ∫⁻ y : ℝ, ENNReal.ofReal (spikeDensity (WithLp.toLp 2 ![0, y])) := by
    calc
      ⊤ = ENNReal.ofReal c * ⊤ := by
            rw [ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc_pos).ne']
      _ = ENNReal.ofReal c * ∫⁻ y : ℝ, ENNReal.ofReal (spikeSum (WithLp.toLp 2 ![0, y])) := by
            rw [hsum_top]
      _ = ∫⁻ y : ℝ, ENNReal.ofReal c * ENNReal.ofReal (spikeSum (WithLp.toLp 2 ![0, y])) := by
            rw [lintegral_const_mul (f := fun y ↦ ENNReal.ofReal (spikeSum (WithLp.toLp 2 ![0, y])))
              _ (ENNReal.continuous_ofReal.comp
                (contDiff_spikeSum.continuous.comp continuous_sliceZero)).measurable]
      _ ≤ ∫⁻ y : ℝ, ENNReal.ofReal (spikeDensity (WithLp.toLp 2 ![0, y])) :=
            lintegral_mono hge
  exact not_lt_of_ge htop_le hfin

/-- `spikeDensity` does not satisfy `IsRosenblattRegular ∞` despite being a $C^\infty$ strictly
positive probability density on $\mathbb{R}^2$. -/
theorem not_isRosenblattRegular_spikeDensity : ¬ IsRosenblattRegular ∞ spikeDensity := by
  intro hreg
  have hslice : Integrable (fun y : Fin 1 → ℝ ↦
      spikeDensity (WithLp.toLp 2 (splitMeasurableEquiv 1 (by omega : 1 ≤ 2) (fun _ ↦ 0, y))))
      volume := hreg.integrable_slice 1 (by omega) (fun _ ↦ 0)
  have hmp : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ).symm volume volume :=
    (volume_preserving_funUnique (Fin 1) ℝ).symm (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have hint : Integrable (fun y : ℝ ↦ spikeDensity (WithLp.toLp 2 ![0, y])) volume := by
    have hcomp := (hmp.integrable_comp_emb
      (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.measurableEmbedding).mpr hslice
    refine hcomp.congr (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only [Function.comp_apply]
    congr 1
    ext i
    fin_cases i
    · change splitMeasurableEquiv 1 (by omega : 1 ≤ 2) _ 0 = 0
      rw [splitMeasurableEquiv_apply_lt 1 (by omega : 1 ≤ 2) _ _ 0 (by omega)]
    · change splitMeasurableEquiv 1 (by omega : 1 ≤ 2) _ 1 = y
      rw [splitMeasurableEquiv_apply_ge 1 (by omega : 1 ≤ 2) _ _ 1 (by omega)]
      rfl
  exact not_integrable_spikeDensity_slice_zero hint

end Counterexample2

/-! ### Counterexample 3: Failure of $C^k \to C^{k+1}$ Rosenblatt Regularity (`main.tex:181`) -/

section Counterexample3

/-- The $C^1 \setminus C^2$ function $t \mapsto t|t|$ on $\mathbb{R}$. -/
def shiftFn (t : ℝ) : ℝ :=
  t * |t|

/-- Unfolding lemma for `shiftFn`. -/
theorem shiftFn_def (t : ℝ) : shiftFn t = t * |t| := by
  rfl

/-- `shiftFn` has derivative $2|t|$ everywhere on $\mathbb{R}$. -/
theorem hasDerivAt_shiftFn (t : ℝ) : HasDerivAt shiftFn (2 * |t|) t := by
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · have hsq : HasDerivAt (fun s : ℝ ↦ -(s ^ 2)) (-(2 * t)) t := by
      convert (hasDerivAt_pow 2 t).neg using 1
      ring
    have hev : shiftFn =ᶠ[𝓝 t] fun s : ℝ ↦ -(s ^ 2) := by
      filter_upwards [isOpen_Iio.mem_nhds hlt] with s hs
      rw [shiftFn_def, abs_of_neg hs]
      ring
    have hderiv := hsq.congr_of_eventuallyEq hev
    rw [abs_of_neg hlt]
    simpa [mul_neg] using hderiv
  · rw [abs_zero, mul_zero, hasDerivAt_iff_isLittleO]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with s hs
    simp only [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
    simp only [shiftFn_def, abs_zero, mul_zero, sub_zero, smul_zero, Real.norm_eq_abs, abs_mul,
      abs_abs]
    nlinarith [abs_nonneg s]
  · have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    have hev : shiftFn =ᶠ[𝓝 t] fun s : ℝ ↦ s ^ 2 := by
      filter_upwards [isOpen_Ioi.mem_nhds hgt] with s hs
      rw [shiftFn_def, abs_of_pos hs]
      ring
    have hderiv := hsq.congr_of_eventuallyEq hev
    rw [abs_of_pos hgt]
    exact hderiv

/-- `shiftFn` is continuously differentiable ($C^1$) on $\mathbb{R}$. -/
theorem contDiff_one_shiftFn : ContDiff ℝ 1 shiftFn := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_shiftFn t).differentiableAt, ?_⟩
  rw [show deriv shiftFn = fun t ↦ 2 * |t| from funext fun t ↦ (hasDerivAt_shiftFn t).deriv]
  exact continuous_const.mul continuous_abs

/-- `shiftFn` is not twice continuously differentiable ($C^2$) on $\mathbb{R}$. -/
theorem not_contDiff_two_shiftFn : ¬ ContDiff ℝ 2 shiftFn := by
  intro h2
  have hcast : (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 := by decide
  rw [hcast, contDiff_succ_iff_deriv] at h2
  have h1 : ContDiff ℝ 1 (deriv shiftFn) := h2.2.2
  have hdiff : DifferentiableAt ℝ (deriv shiftFn) 0 :=
    (h1.differentiable (by simp)).differentiableAt
  rw [show deriv shiftFn = fun t ↦ 2 * |t| from
      funext fun t ↦ (hasDerivAt_shiftFn t).deriv] at hdiff
  have habs : DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := by
    have hmul := hdiff.const_mul (2⁻¹ : ℝ)
    convert hmul using 1
    funext t
    ring
  exact not_differentiableAt_abs_zero habs

/-- **Counterexample 3 (`main.tex:181`)**: A strictly positive $C^1$ probability density on
$\mathbb{R}^2$ given by $f(x_0, x_1) = \phi(x_0)\,\phi(x_1 - x_0|x_0|)$, where $\phi$ is the
1D standard Gaussian density. -/
def shiftedGaussianDensity (x : EuclideanSpaceD 2) : ℝ :=
  (2 * Real.pi)⁻¹ * Real.exp (-(x 0) ^ 2 / 2) * Real.exp (-(x 1 - shiftFn (x 0)) ^ 2 / 2)

/-- Unfolding lemma for `shiftedGaussianDensity`. -/
theorem shiftedGaussianDensity_def (x : EuclideanSpaceD 2) :
    shiftedGaussianDensity x =
      (2 * Real.pi)⁻¹ * Real.exp (-(x 0) ^ 2 / 2) * Real.exp (-(x 1 - shiftFn (x 0)) ^ 2 / 2) := by
  rfl

/-- Factorization of `shiftedGaussianDensity` into 1D standard normal densities. -/
theorem shiftedGaussianDensity_eq_mul_gaussianPDFReal (x : EuclideanSpaceD 2) :
    shiftedGaussianDensity x =
      gaussianPDFReal 0 1 (x 0) * gaussianPDFReal 0 1 (x 1 - shiftFn (x 0)) := by
  rw [shiftedGaussianDensity_def, gaussianPDFReal_def]
  have hsqrt : (√(2 * π))⁻¹ * (√(2 * π))⁻¹ = (2 * π)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  rw [← hsqrt]
  ring

/-- `shiftedGaussianDensity` is $C^1$ on $\mathbb{R}^2$. -/
theorem contDiff_one_shiftedGaussianDensity : ContDiff ℝ 1 shiftedGaussianDensity := by
  have hx0 : ContDiff ℝ 1 (fun x : EuclideanSpaceD 2 ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff.of_le le_top
  have hx1 : ContDiff ℝ 1 (fun x : EuclideanSpaceD 2 ↦ x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff.of_le le_top
  have hshift : ContDiff ℝ 1 (fun x : EuclideanSpaceD 2 ↦ shiftFn (x 0)) :=
    contDiff_one_shiftFn.comp hx0
  have he1 : ContDiff ℝ 1 (fun x : EuclideanSpaceD 2 ↦ Real.exp (-(x 0) ^ 2 / 2)) :=
    (contDiff_exp.of_le le_top).comp (((hx0.pow 2).neg).div_const 2)
  have he2 : ContDiff ℝ 1
      (fun x : EuclideanSpaceD 2 ↦ Real.exp (-(x 1 - shiftFn (x 0)) ^ 2 / 2)) :=
    (contDiff_exp.of_le le_top).comp ((((hx1.sub hshift).pow 2).neg).div_const 2)
  exact (contDiff_const.mul he1).mul he2

/-- `shiftedGaussianDensity` is strictly positive everywhere on $\mathbb{R}^2$. -/
theorem shiftedGaussianDensity_pos (x : EuclideanSpaceD 2) : 0 < shiftedGaussianDensity x := by
  rw [shiftedGaussianDensity_eq_mul_gaussianPDFReal]
  exact mul_pos (gaussianPDFReal_pos 0 1 _ one_ne_zero) (gaussianPDFReal_pos 0 1 _ one_ne_zero)

private theorem integrable_shiftedGaussian_prod :
    Integrable (fun p : ℝ × ℝ ↦
      gaussianPDFReal 0 1 p.1 * gaussianPDFReal 0 1 (p.2 - shiftFn p.1))
      (volume.prod volume) := by
  have hcont : Continuous (fun p : ℝ × ℝ ↦
      gaussianPDFReal 0 1 p.1 * gaussianPDFReal 0 1 (p.2 - shiftFn p.1)) := by
    have hEq : (fun p : ℝ × ℝ ↦
        gaussianPDFReal 0 1 p.1 * gaussianPDFReal 0 1 (p.2 - shiftFn p.1)) =
        shiftedGaussianDensity ∘ prodEquivEuclideanTwo := by
      funext p
      rw [Function.comp_apply, prodEquivEuclideanTwo_apply,
        shiftedGaussianDensity_eq_mul_gaussianPDFReal]
      rfl
    rw [hEq]
    exact contDiff_one_shiftedGaussianDensity.continuous.comp
      ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.continuous.comp
        (continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_fst; exact continuous_snd]))
  rw [integrable_prod_iff hcont.aestronglyMeasurable]
  refine ⟨Filter.Eventually.of_forall fun u ↦ ?_, ?_⟩
  · dsimp only
    exact ((integrable_gaussianPDFReal 0 1).comp_sub_right (shiftFn u)).const_mul _
  · have hEq : (fun u : ℝ ↦
        ∫ v : ℝ, ‖gaussianPDFReal 0 1 u * gaussianPDFReal 0 1 (v - shiftFn u)‖) =
        fun u : ℝ ↦ gaussianPDFReal 0 1 u := by
      funext u
      have hnorm : ∀ v : ℝ,
          ‖gaussianPDFReal 0 1 u * gaussianPDFReal 0 1 (v - shiftFn u)‖ =
            gaussianPDFReal 0 1 u * gaussianPDFReal 0 1 (v - shiftFn u) := fun v ↦
        Real.norm_of_nonneg (mul_nonneg (gaussianPDFReal_nonneg _ _ _)
          (gaussianPDFReal_nonneg _ _ _))
      simp_rw [hnorm]
      rw [integral_const_mul, integral_sub_right_eq_self (gaussianPDFReal 0 1),
        integral_gaussianPDFReal_eq_one 0 one_ne_zero, mul_one]
    rw [hEq]
    exact integrable_gaussianPDFReal 0 1

/-- `shiftedGaussianDensity` is Lebesgue integrable on $\mathbb{R}^2$. -/
theorem integrable_shiftedGaussianDensity : Integrable shiftedGaussianDensity volume := by
  rw [← volume_preserving_prodEquivEuclideanTwo.integrable_comp_emb
    prodEquivEuclideanTwo.measurableEmbedding]
  have hEq : shiftedGaussianDensity ∘ prodEquivEuclideanTwo = fun p : ℝ × ℝ ↦
      gaussianPDFReal 0 1 p.1 * gaussianPDFReal 0 1 (p.2 - shiftFn p.1) := by
    funext p
    rw [Function.comp_apply, prodEquivEuclideanTwo_apply,
      shiftedGaussianDensity_eq_mul_gaussianPDFReal]
    rfl
  rw [hEq]
  exact integrable_shiftedGaussian_prod

/-- `shiftedGaussianDensity` integrates to $1$ on $\mathbb{R}^2$. -/
theorem integral_shiftedGaussianDensity :
    ∫ x : EuclideanSpaceD 2, shiftedGaussianDensity x = 1 := by
  rw [← volume_preserving_prodEquivEuclideanTwo.integral_comp' (g := shiftedGaussianDensity)]
  have hEq : (fun p : ℝ × ℝ ↦ shiftedGaussianDensity (prodEquivEuclideanTwo p)) =
      fun p : ℝ × ℝ ↦ gaussianPDFReal 0 1 p.1 * gaussianPDFReal 0 1 (p.2 - shiftFn p.1) := by
    funext p
    rw [prodEquivEuclideanTwo_apply, shiftedGaussianDensity_eq_mul_gaussianPDFReal]
    rfl
  rw [hEq, Measure.volume_eq_prod, integral_prod _ integrable_shiftedGaussian_prod]
  simp_rw [integral_const_mul, integral_sub_right_eq_self (gaussianPDFReal 0 1),
    integral_gaussianPDFReal_eq_one 0 one_ne_zero, mul_one]
  exact integral_gaussianPDFReal_eq_one 0 one_ne_zero

/-- The measure on $\mathbb{R}^2$ with density `shiftedGaussianDensity` is a probability measure. -/
theorem isProbabilityMeasure_shiftedGaussianMeasure :
    IsProbabilityMeasure
      (volume.withDensity (fun x ↦ ENNReal.ofReal (shiftedGaussianDensity x))) := ⟨by
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal integrable_shiftedGaussianDensity
      (Filter.Eventually.of_forall fun x ↦ (shiftedGaussianDensity_pos x).le),
    integral_shiftedGaussianDensity, ENNReal.ofReal_one]⟩

/-- Explicit evaluation of the second Rosenblatt coordinate of `shiftedGaussianDensity`:
$\varphi_2(x_0, x_1) = \Phi(x_1 - x_0|x_0|)$, where $\Phi$ is the standard normal CDF. -/
theorem rosenblattCoord_one_shiftedGaussianDensity (x : Fin 2 → ℝ) :
    rosenblattCoord shiftedGaussianDensity ⟨1, by omega⟩ x =
      ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (x 1 - shiftFn (x 0)) := by
  rw [rosenblattCoord_def]
  have hmarg : marginalDensity shiftedGaussianDensity 1 (by omega)
      (prefixOf x ⟨1, by omega⟩) = gaussianPDFReal 0 1 (x 0) := by
    rw [marginalDensity_def]
    have hmp : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ).symm volume volume :=
      (volume_preserving_funUnique (Fin 1) ℝ).symm (MeasurableEquiv.funUnique (Fin 1) ℝ)
    rw [← hmp.integral_comp' (g := fun y : Fin 1 → ℝ ↦
      shiftedGaussianDensity (WithLp.toLp 2 (splitMeasurableEquiv 1 (by omega : 1 ≤ 2)
        (prefixOf x ⟨1, by omega⟩, y))))]
    have hEq : (fun t : ℝ ↦ shiftedGaussianDensity (WithLp.toLp 2
        (splitMeasurableEquiv 1 (by omega : 1 ≤ 2)
          (prefixOf x ⟨1, by omega⟩, (MeasurableEquiv.funUnique (Fin 1) ℝ).symm t)))) =
        fun t : ℝ ↦ gaussianPDFReal 0 1 (x 0) * gaussianPDFReal 0 1 (t - shiftFn (x 0)) := by
      funext t
      rw [shiftedGaussianDensity_eq_mul_gaussianPDFReal]
      have h0 : (WithLp.toLp 2 (splitMeasurableEquiv 1 (by omega : 1 ≤ 2)
          (prefixOf x ⟨1, by omega⟩, (MeasurableEquiv.funUnique (Fin 1) ℝ).symm t))) 0 =
          x 0 := by
        change splitMeasurableEquiv 1 (by omega : 1 ≤ 2) _ 0 = x 0
        rw [splitMeasurableEquiv_apply_lt 1 (by omega : 1 ≤ 2) _ _ 0 (by omega)]
        simp
      have h1 : (WithLp.toLp 2 (splitMeasurableEquiv 1 (by omega : 1 ≤ 2)
          (prefixOf x ⟨1, by omega⟩, (MeasurableEquiv.funUnique (Fin 1) ℝ).symm t))) 1 =
          t := by
        change splitMeasurableEquiv 1 (by omega : 1 ≤ 2) _ 1 = t
        rw [splitMeasurableEquiv_apply_ge 1 (by omega : 1 ≤ 2) _ _ 1 (by omega)]
        rfl
      rw [h0, h1]
    rw [hEq, integral_const_mul, integral_sub_right_eq_self (gaussianPDFReal 0 1),
      integral_gaussianPDFReal_eq_one 0 one_ne_zero, mul_one]
  have hnum : condCdfNum shiftedGaussianDensity ⟨1, by omega⟩ x =
      gaussianPDFReal 0 1 (x 0) *
        ∫ t in Set.Iic (x 1), gaussianPDFReal 0 1 (t - shiftFn (x 0)) := by
    rw [condCdfNum_def]
    have hEq : (fun t : ℝ ↦ marginalDensity shiftedGaussianDensity 2 (by omega)
        (prefixUpdate x ⟨1, by omega⟩ t)) =
        fun t : ℝ ↦ gaussianPDFReal 0 1 (x 0) * gaussianPDFReal 0 1 (t - shiftFn (x 0)) := by
      funext t
      rw [marginalDensity_self, shiftedGaussianDensity_eq_mul_gaussianPDFReal]
      have h0 : (WithLp.toLp 2 (prefixUpdate x ⟨1, by omega⟩ t)) 0 = x 0 := by
        change prefixUpdate x ⟨1, by omega⟩ t (Fin.castSucc 0) = x 0
        rw [prefixUpdate_def, Fin.snoc_castSucc (α := fun _ ↦ ℝ)]
        simp
      have h1 : (WithLp.toLp 2 (prefixUpdate x ⟨1, by omega⟩ t)) 1 = t := by
        change prefixUpdate x ⟨1, by omega⟩ t (Fin.last 1) = t
        rw [prefixUpdate_def, Fin.snoc_last (α := fun _ ↦ ℝ)]
      rw [h0, h1]
    rw [hEq, integral_const_mul]
    rfl
  rw [hmarg, hnum, mul_div_cancel_left₀ _ (gaussianPDFReal_pos 0 1 (x 0) one_ne_zero).ne']
  have hshift_int : (∫ t in Set.Iic (x 1), gaussianPDFReal 0 1 (t - shiftFn (x 0))) =
      ∫ u in Set.Iic (x 1 - shiftFn (x 0)), gaussianPDFReal 0 1 u := by
    have hmp : MeasurePreserving (fun t : ℝ ↦ t + -(shiftFn (x 0))) volume volume :=
      measurePreserving_add_right volume (-(shiftFn (x 0)))
    have hpre : (fun t : ℝ ↦ t + -(shiftFn (x 0))) ⁻¹' Set.Iic (x 1 - shiftFn (x 0)) =
        Set.Iic (x 1) := by
      ext t
      simp only [Set.mem_preimage, Set.mem_Iic]
      constructor <;> intro h <;> linarith
    have heq := hmp.setIntegral_preimage_emb (measurableEmbedding_addRight (-(shiftFn (x 0))))
      (gaussianPDFReal 0 1) (Set.Iic (x 1 - shiftFn (x 0)))
    rw [hpre] at heq
    simpa [sub_eq_add_neg] using heq
  rw [hshift_int, cdf_eq_real, Measure.real,
    gaussianReal_apply_eq_integral 0 one_ne_zero (Set.Iic (x 1 - shiftFn (x 0))),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ gaussianPDFReal_nonneg _ _ _)]

/-- **Counterexample 3 (`main.tex:181`)**: Despite `shiftedGaussianDensity` being $C^1$ and strictly
positive on $\mathbb{R}^2$, its Rosenblatt transformation is not $C^2$, refuting the remark that a
$C^k$ density always yields a $C^{k+1}$ Rosenblatt diffeomorphism in dimension $d \ge 2$. -/
theorem not_contDiff_two_rosenblattMap_shiftedGaussianDensity :
    ¬ ContDiff ℝ 2 (rosenblattMap shiftedGaussianDensity) := by
  intro h2
  let line : ℝ → EuclideanSpaceD 2 := fun t ↦ WithLp.toLp 2 ![t, 0]
  have hline_cd : ContDiff ℝ 2 line :=
    ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.contDiff.of_le le_top).comp
      (contDiff_pi.mpr fun i ↦ by fin_cases i <;> [exact contDiff_id; exact contDiff_const])
  let ψ : ℝ → ℝ := fun t ↦ rosenblattMap shiftedGaussianDensity (line t) 1
  have hψ_cd : ContDiff ℝ 2 ψ :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff.of_le le_top).comp (h2.comp hline_cd)
  have hψ_eq : ∀ t : ℝ, ψ t = cdf (gaussianReal 0 1) (-shiftFn t) := fun t ↦ by
    dsimp only [ψ, line]
    rw [rosenblattMap_apply]
    change rosenblattCoord shiftedGaussianDensity ⟨1, by omega⟩ ![t, 0] = _
    rw [rosenblattCoord_one_shiftedGaussianDensity]
    simp
  have hg_cd : ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) (gaussianPDFReal 0 1) := by
    rw [gaussianPDFReal_def]
    have hpoly : ContDiff ℝ ∞ (fun t : ℝ ↦ -(t - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ))) :=
      (((contDiff_id.sub contDiff_const).pow 2).neg).div_const _
    exact contDiff_const.mul ((contDiff_exp.of_le le_top).comp hpoly)
  have hg_pos : ∀ t : ℝ, 0 < gaussianPDFReal 0 1 t := fun t ↦
    gaussianPDFReal_pos 0 1 t one_ne_zero
  have hg_meas : (gaussianReal 0 1 : Measure ℝ) =
      volume.withDensity (fun t ↦ ENNReal.ofReal (gaussianPDFReal 0 1 t)) :=
    gaussianReal_of_var_ne_zero 0 one_ne_zero
  have hq_cd : ContDiffOn ℝ ∞ (gaussianReal 0 1).quantile (Set.Ioo (0 : ℝ) 1) := by
    simpa using contDiffOn_quantile_of_density (n := (⊤ : ℕ∞)) hg_cd hg_pos hg_meas
  have hneg_cd : ContDiff ℝ 2 (fun t : ℝ ↦ -shiftFn t) := by
    have hcomp_eq : (fun t : ℝ ↦ -shiftFn t) = (gaussianReal 0 1).quantile ∘ ψ := by
      funext t
      rw [Function.comp_apply, hψ_eq,
        quantile_cdf_of_density (n := (⊤ : ℕ∞)) hg_cd hg_pos hg_meas (-shiftFn t)]
    rw [hcomp_eq, contDiff_iff_contDiffAt]
    intro t
    have hmem : ψ t ∈ Set.Ioo (0 : ℝ) 1 := by
      rw [hψ_eq]
      exact cdf_mem_Ioo_of_density (n := (⊤ : ℕ∞)) hg_cd hg_pos hg_meas (-shiftFn t)
    exact ((hq_cd.of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).contDiffAt
      (isOpen_Ioo.mem_nhds hmem)).comp t hψ_cd.contDiffAt
  have hshift_cd : ContDiff ℝ 2 shiftFn := by
    have hEq : shiftFn = fun t ↦ -(-shiftFn t) := by
      funext t
      ring
    rw [hEq]
    exact hneg_cd.neg
  exact not_contDiff_two_shiftFn hshift_cd

end Counterexample3

end

end Papers.arxiv_2507_00616
