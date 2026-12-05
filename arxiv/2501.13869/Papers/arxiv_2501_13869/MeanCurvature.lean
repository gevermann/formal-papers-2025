module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Engelstein, Ignasi Guillén-Mola,
   "Unique continuation for locally uniformly distributed measures", arXiv:2501.13869,
   https://arxiv.org/abs/2501.13869v2, DOI: https://doi.org/10.1007/s12220-025-01978-6. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_13869.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.InnerProductSpace.SecondFundamentalForm
import Mathlib.Analysis.Normed.Operator.LinearIsometry

/-!
# Mean Curvature at Flat Points, Rigid-Motion Invariance, and Chart Independence

Proves Eq. `(e:MCflat)` (`normalizedMeanCurvature_graphImmersionCodim_flat`), rigid-motion and
domain reparameterization invariance of extrinsic mean curvature and local $C^2$ submanifolds,
local flat-ball criteria, and local graph chart uniqueness/independence (`arXiv:2501.13869v2`,
Section 3 L490–518, L550; Section 2 L430). Source discrepancies: none.
-/

public section

namespace Papers.arxiv_2501_13869

open Function Metric Set
open scoped ContDiff RealInnerProductSpace Topology

section GraphLaplacianAndFlatPoint

/-- Coordinatewise Euclidean Laplacian $\Delta\varphi(x') \in \mathbb{R}^m$ of
$\varphi : \mathbb{R}^k \to \mathbb{R}^m$. -/
noncomputable def graphLaplacian {k m : ℕ}
    (φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m))
    (x' : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun j ↦ ∑ p : Fin k,
    fderiv ℝ (fderiv ℝ (fun y ↦ φ y j)) x' (EuclideanSpace.single p 1) (EuclideanSpace.single p 1)

theorem graphLaplacian_def {k m : ℕ} (φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m))
    (x' : EuclideanSpace ℝ (Fin k)) :
    graphLaplacian φ x' = WithLp.toLp 2 fun j ↦ ∑ p : Fin k, fderiv ℝ (fderiv ℝ (fun y ↦ φ y j))
      x' (EuclideanSpace.single p 1) (EuclideanSpace.single p 1) := by rw [graphLaplacian]

@[simp] theorem graphLaplacian_apply {k m : ℕ}
    (φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m))
    (x' : EuclideanSpace ℝ (Fin k)) (j : Fin m) :
    graphLaplacian φ x' j = ∑ p : Fin k, fderiv ℝ (fderiv ℝ (fun y ↦ φ y j)) x'
      (EuclideanSpace.single p 1) (EuclideanSpace.single p 1) := by rw [graphLaplacian]

theorem fderiv_fderiv_coord_apply {k m : ℕ}
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)} {x' : EuclideanSpace ℝ (Fin k)}
    (hφ : ContDiffAt ℝ 2 φ x') (j : Fin m) (v w : EuclideanSpace ℝ (Fin k)) :
    fderiv ℝ (fderiv ℝ (fun y ↦ φ y j)) x' v w = fderiv ℝ (fderiv ℝ φ) x' v w j := by
  let π : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin m ↦ ℝ) j
  let Ψ := ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin m)) ℝ π
  have hfd_eq : fderiv ℝ (fun y ↦ φ y j) =ᶠ[𝓝 x'] Ψ ∘ fderiv ℝ φ := (hφ.eventually (by simp)).mono
    fun y hy ↦ (π.hasFDerivAt.comp y (hy.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  rw [hfd_eq.fderiv_eq, (Ψ.hasFDerivAt.comp x' (hφ.hasFDerivAt_fderiv le_rfl)).fderiv]; rfl

theorem graphLaplacian_eq_sum_fderiv {k m : ℕ}
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)} {x' : EuclideanSpace ℝ (Fin k)}
    (hφ : ContDiffAt ℝ 2 φ x') :
    graphLaplacian φ x' = ∑ p : Fin k,
      fderiv ℝ (fderiv ℝ φ) x' (EuclideanSpace.single p 1) (EuclideanSpace.single p 1) := by
  ext j; simp [fderiv_fderiv_coord_apply hφ j]

@[simp] theorem graphLaplacian_const {k m : ℕ} (c : EuclideanSpace ℝ (Fin m))
    (x' : EuclideanSpace ℝ (Fin k)) :
    graphLaplacian (fun _ : EuclideanSpace ℝ (Fin k) ↦ c) x' = 0 := by ext j; simp

theorem graphLaplacian_eq_zero_of_zero_dim {m : ℕ}
    (φ : EuclideanSpace ℝ (Fin 0) → EuclideanSpace ℝ (Fin m)) (x' : EuclideanSpace ℝ (Fin 0)) :
    graphLaplacian φ x' = 0 := by ext j; simp

private noncomputable def baseImmersion {k m N : ℕ} (hkm : k + m = N) :
    EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  (ambientPair hkm).comp (ContinuousLinearMap.inl ℝ _ _)

private noncomputable def vertImmersion {k m N : ℕ} (hkm : k + m = N) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  (ambientPair hkm).comp (ContinuousLinearMap.inr ℝ _ _)

private theorem graphImmersionCodim_eq_add {k m N : ℕ} (hkm : k + m = N)
    (φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)) (x' : EuclideanSpace ℝ (Fin k)) :
    graphImmersionCodim hkm φ x' = baseImmersion hkm x' + vertImmersion hkm (φ x') := by
  rw [graphImmersionCodim_apply, baseImmersion, vertImmersion]; simp [← map_add]

private theorem differentiableAt_graphImmersionCodim {k m N : ℕ} (hkm : k + m = N)
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)} {x' : EuclideanSpace ℝ (Fin k)}
    (hφ : DifferentiableAt ℝ φ x') : DifferentiableAt ℝ (graphImmersionCodim hkm φ) x' := by
  rw [show graphImmersionCodim hkm φ = fun y ↦ baseImmersion hkm y + vertImmersion hkm (φ y) from
    funext (graphImmersionCodim_eq_add hkm φ)]
  exact (baseImmersion hkm).differentiableAt.add ((vertImmersion hkm).differentiableAt.comp x' hφ)

theorem fderiv_graphImmersionCodim {k m N : ℕ} (hkm : k + m = N)
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)} {x' : EuclideanSpace ℝ (Fin k)}
    (hφ : DifferentiableAt ℝ φ x') :
    fderiv ℝ (graphImmersionCodim hkm φ) x' =
      (ambientPair hkm).comp (ContinuousLinearMap.inl ℝ _ _) +
        ((ambientPair hkm).comp (ContinuousLinearMap.inr ℝ _ _)).comp (fderiv ℝ φ x') := by
  rw [show graphImmersionCodim hkm φ = fun y ↦ baseImmersion hkm y + vertImmersion hkm (φ y) from
    funext (graphImmersionCodim_eq_add hkm φ)]
  exact ((baseImmersion hkm).hasFDerivAt.add
    ((vertImmersion hkm).hasFDerivAt.comp x' hφ.hasFDerivAt)).fderiv

theorem fderiv_graphImmersionCodim_apply {k m N : ℕ} (hkm : k + m = N)
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)} {x' : EuclideanSpace ℝ (Fin k)}
    (hφ : DifferentiableAt ℝ φ x') (v : EuclideanSpace ℝ (Fin k)) :
    fderiv ℝ (graphImmersionCodim hkm φ) x' v = ambientPair hkm (v, fderiv ℝ φ x' v) := by
  rw [fderiv_graphImmersionCodim hkm hφ]; simp [← map_add]

theorem injective_fderiv_graphImmersionCodim {k m N : ℕ} (hkm : k + m = N)
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)} {x' : EuclideanSpace ℝ (Fin k)}
    (hφ : DifferentiableAt ℝ φ x') : Injective (fderiv ℝ (graphImmersionCodim hkm φ) x') := by
  intro _ _ hvw; simpa [fderiv_graphImmersionCodim_apply hkm hφ] using congrArg (splitFirst hkm) hvw

theorem fderiv_fderiv_graphImmersionCodim_apply {k m N : ℕ} (hkm : k + m = N)
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)} {x' : EuclideanSpace ℝ (Fin k)}
    (hφ : ContDiffAt ℝ 2 φ x') (v w : EuclideanSpace ℝ (Fin k)) :
    fderiv ℝ (fderiv ℝ (graphImmersionCodim hkm φ)) x' v w =
      ambientPair hkm (0, fderiv ℝ (fderiv ℝ φ) x' v w) := by
  have hev : ∀ᶠ y in 𝓝 x', ContDiffAt ℝ 2 φ y := hφ.eventually (by simp)
  have hev_diff : ∀ᶠ y in 𝓝 x', DifferentiableAt ℝ (graphImmersionCodim hkm φ) y :=
    hev.mono fun y hy ↦ differentiableAt_graphImmersionCodim hkm (hy.differentiableAt (by norm_num))
  rw [← TauCeti.fderiv_fderiv_sub_clm hev_diff (baseImmersion hkm),
    show (fun y ↦ graphImmersionCodim hkm φ y - baseImmersion hkm y) = (vertImmersion hkm) ∘ φ
      from by ext y p; rw [graphImmersionCodim_eq_add hkm φ y]; simp]
  let Ψ := ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin m))
    (EuclideanSpace ℝ (Fin N)) (vertImmersion hkm)
  have hfd_eq : fderiv ℝ ((vertImmersion hkm) ∘ φ) =ᶠ[𝓝 x'] Ψ ∘ fderiv ℝ φ := hev.mono fun y hy ↦
    ((vertImmersion hkm).hasFDerivAt.comp y (hy.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  rw [hfd_eq.fderiv_eq, (Ψ.hasFDerivAt.comp x' (hφ.hasFDerivAt_fderiv le_rfl)).fderiv]; rfl

theorem secondFundamentalForm_graphImmersionCodim_of_fderiv_eq_zero {k m N : ℕ} (hkm : k + m = N)
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)} {x' : EuclideanSpace ℝ (Fin k)}
    (hφ : ContDiffAt ℝ 2 φ x') (hfd : fderiv ℝ φ x' = 0) (v w : EuclideanSpace ℝ (Fin k)) :
    TauCeti.secondFundamentalForm ℝ (graphImmersionCodim hkm φ) x' v w =
      ambientPair hkm (0, fderiv ℝ (fderiv ℝ φ) x' v w) := by
  have horth : ambientPair hkm (0, fderiv ℝ (fderiv ℝ φ) x' v w) ∈
      (fderiv ℝ (graphImmersionCodim hkm φ) x').rangeᗮ := by
    rw [Submodule.mem_orthogonal']; rintro _ ⟨u, rfl⟩
    change ⟪ambientPair hkm (0, _), fderiv ℝ (graphImmersionCodim hkm φ) x' u⟫ = 0
    rw [fderiv_graphImmersionCodim_apply hkm (hφ.differentiableAt (by norm_num)),
      hfd, zero_apply, inner_ambientPair]; simp
  rw [TauCeti.secondFundamentalForm_apply, fderiv_fderiv_graphImmersionCodim_apply hkm hφ v w,
    Submodule.starProjection_eq_self_iff.mpr horth]

theorem meanCurvatureVector_graphImmersionCodim_of_fderiv_eq_zero {k m N : ℕ} (hkm : k + m = N)
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)} {x' : EuclideanSpace ℝ (Fin k)}
    (hφ : ContDiffAt ℝ 2 φ x') (hfd : fderiv ℝ φ x' = 0) :
    TauCeti.meanCurvatureVector (graphImmersionCodim hkm φ) x' =
      ambientPair hkm (0, graphLaplacian φ x') := by
  have hdiff : DifferentiableAt ℝ φ x' := hφ.differentiableAt (by norm_num)
  let i := graphImmersionCodim hkm φ
  let L : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] (fderiv ℝ i x').range :=
    { toFun := fun u ↦ ⟨fderiv ℝ i x' u, u, rfl⟩, invFun := fun z ↦ splitFirst hkm z.1
      left_inv := fun u ↦ by simp [i, fderiv_graphImmersionCodim_apply hkm hdiff, hfd]
      right_inv := by rintro ⟨_, u, rfl⟩; exact Subtype.ext (by
        simp [i, fderiv_graphImmersionCodim_apply hkm hdiff, hfd])
      map_add' := fun u v ↦ Subtype.ext (map_add _ u v)
      map_smul' := fun c u ↦ Subtype.ext (map_smul _ c u)
      norm_map' := fun u ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        change ‖fderiv ℝ i x' u‖ ^ 2 = ‖u‖ ^ 2
        simp [i, fderiv_graphImmersionCodim_apply hkm hdiff u, hfd, norm_sq_ambientPair] }
  let b := (EuclideanSpace.basisFun (Fin k) ℝ).map L
  rw [TauCeti.meanCurvatureVector_eq_sum (injective_fderiv_graphImmersionCodim hkm hdiff) b
    fun p ↦ by rw [show b p = L (EuclideanSpace.basisFun (Fin k) ℝ p) from rfl,
      EuclideanSpace.basisFun_apply]; rfl,
    Finset.sum_congr rfl fun _ _ ↦
      secondFundamentalForm_graphImmersionCodim_of_fderiv_eq_zero hkm hφ hfd _ _, ← map_sum]
  congr 1; exact Prod.ext (by rw [Prod.fst_sum, Finset.sum_const_zero])
    (by rw [Prod.snd_sum, graphLaplacian_eq_sum_fderiv hφ])

theorem normalizedMeanCurvature_graphImmersionCodim_of_fderiv_eq_zero {k m N : ℕ} (hkm : k + m = N)
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)} {x' : EuclideanSpace ℝ (Fin k)}
    (hφ : ContDiffAt ℝ 2 φ x') (hfd : fderiv ℝ φ x' = 0) :
    normalizedMeanCurvature (graphImmersionCodim hkm φ) x' =
      ambientPair hkm (0, (k : ℝ)⁻¹ • graphLaplacian φ x') := by
  rw [normalizedMeanCurvature_apply,
    meanCurvatureVector_graphImmersionCodim_of_fderiv_eq_zero hkm hφ hfd,
    finrank_euclideanSpace_fin, ← map_smul, Prod.smul_mk, smul_zero]

/-- **Flat-point codimension-$m$ mean curvature identity** (`e:MCflat`): if $\varphi$ is $C^2$ at
$0$ with $D\varphi(0) = 0$ (so $T_{\mathcal{M}}(0) = \mathbb{R}^k \times \{0\}^m$), then
$H_{\mathcal{M}}(0) = \frac{1}{k}(0, \Delta\varphi(0))$. -/
theorem normalizedMeanCurvature_graphImmersionCodim_flat {k m N : ℕ} (hkm : k + m = N)
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)}
    (hφ : ContDiffAt ℝ 2 φ 0) (hfd : fderiv ℝ φ 0 = 0) :
    normalizedMeanCurvature (graphImmersionCodim hkm φ) 0 =
      ambientPair hkm (0, (k : ℝ)⁻¹ • graphLaplacian φ 0) :=
  normalizedMeanCurvature_graphImmersionCodim_of_fderiv_eq_zero hkm hφ hfd

/-- At a flat point (`fderiv ℝ φ 0 = 0`) with `0 < k`, normalized mean curvature vanishes iff
`graphLaplacian φ 0 = 0`. -/
theorem normalizedMeanCurvature_graphImmersionCodim_flat_eq_zero_iff {k m N : ℕ} (hkm : k + m = N)
    (hk : 0 < k) {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)}
    (hφ : ContDiffAt ℝ 2 φ 0) (hfd : fderiv ℝ φ 0 = 0) :
    normalizedMeanCurvature (graphImmersionCodim hkm φ) 0 = 0 ↔ graphLaplacian φ 0 = 0 := by
  rw [normalizedMeanCurvature_graphImmersionCodim_flat hkm hφ hfd]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, smul_zero, Prod.mk_zero_zero, map_zero]⟩
  have h2 := congrArg (splitSecond hkm) h; rw [splitSecond_ambientPair, map_zero] at h2
  exact (smul_eq_zero.mp h2).resolve_left (inv_ne_zero (Nat.cast_ne_zero.mpr hk.ne'))

/-- Coordinatewise characterization of vanishing mean curvature at a flat point with `0 < k`. -/
theorem normalizedMeanCurvature_graphImmersionCodim_flat_eq_zero_iff_forall {k m N : ℕ}
    (hkm : k + m = N) (hk : 0 < k) {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)}
    (hφ : ContDiffAt ℝ 2 φ 0) (hfd : fderiv ℝ φ 0 = 0) :
    normalizedMeanCurvature (graphImmersionCodim hkm φ) 0 = 0 ↔
      ∀ j : Fin m, graphLaplacian φ 0 j = 0 := by
  rw [normalizedMeanCurvature_graphImmersionCodim_flat_eq_zero_iff hkm hk hφ hfd, PiLp.ext_iff]; rfl

theorem normalizedMeanCurvature_graphImmersionCodim_zero_dim {m N : ℕ} (hkm : 0 + m = N)
    (φ : EuclideanSpace ℝ (Fin 0) → EuclideanSpace ℝ (Fin m)) (x' : EuclideanSpace ℝ (Fin 0)) :
    normalizedMeanCurvature (graphImmersionCodim hkm φ) x' = 0 := by
  rw [normalizedMeanCurvature_apply, finrank_euclideanSpace_fin, Nat.cast_zero, inv_zero, zero_smul]

theorem isMinimalAt_graphImmersionCodim_zero_dim {m N : ℕ} (hkm : 0 + m = N)
    (φ : EuclideanSpace ℝ (Fin 0) → EuclideanSpace ℝ (Fin m)) (x' : EuclideanSpace ℝ (Fin 0)) :
    TauCeti.IsMinimalAt (graphImmersionCodim hkm φ) x' := by
  refine TauCeti.isMinimalAt_iff.mpr ⟨fun v w _ ↦ Subsingleton.elim v w,
    (TauCeti.eq_meanCurvatureVector_iff.mpr fun ν ↦ ?_).symm⟩
  have hS : TauCeti.shapeOperator (graphImmersionCodim hkm φ) x' ν = 0 :=
    LinearMap.ext fun _ ↦ Subsingleton.elim _ _
  rw [hS, map_zero, inner_zero_right]

theorem isMinimalAt_graphImmersionCodim_iff {k m N : ℕ} (hkm : k + m = N)
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)} {x' : EuclideanSpace ℝ (Fin k)}
    (hφ : DifferentiableAt ℝ φ x') :
    TauCeti.IsMinimalAt (graphImmersionCodim hkm φ) x' ↔
      normalizedMeanCurvature (graphImmersionCodim hkm φ) x' = 0 := by
  by_cases hk : k = 0
  · subst hk; simp only [isMinimalAt_graphImmersionCodim_zero_dim,
      normalizedMeanCurvature_graphImmersionCodim_zero_dim]
  · have hkpos : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) := by
      simpa [finrank_euclideanSpace_fin] using Nat.pos_of_ne_zero hk
    rw [TauCeti.isMinimalAt_iff, and_iff_right (injective_fderiv_graphImmersionCodim hkm hφ),
      ← normalizedMeanCurvature_eq_zero_iff hkpos]

theorem normalizedMeanCurvature_graphImmersionCodim_eq_zero_of_isMinimalAt {k m N : ℕ}
    (hkm : k + m = N) {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)}
    {x' : EuclideanSpace ℝ (Fin k)} (hmin : TauCeti.IsMinimalAt (graphImmersionCodim hkm φ) x') :
    normalizedMeanCurvature (graphImmersionCodim hkm φ) x' = 0 := by
  rw [normalizedMeanCurvature_apply, (TauCeti.isMinimalAt_iff.mp hmin).2, smul_zero]

end GraphLaplacianAndFlatPoint

section ExtrinsicInvariance

private theorem starProjection_orthogonal_eq_of_sub_mem {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (K : Submodule ℝ E) [K.HasOrthogonalProjection] {z n : E}
    (hT : z - n ∈ K) (hN : n ∈ Kᗮ) : Kᗮ.starProjection z = n := by
  rw [show z = (z - n) + n from (sub_add_cancel z n).symm, map_add,
    (Submodule.starProjection_apply_eq_zero_iff Kᗮ).mpr (Submodule.le_orthogonal_orthogonal K hT),
    Submodule.starProjection_eq_self_iff.mpr hN, zero_add]

section GermCongr
variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem secondFundamentalForm_congr_of_eventuallyEq {i j : V → E} {x : V} (hij : i =ᶠ[𝓝 x] j) :
    TauCeti.secondFundamentalForm ℝ i x = TauCeti.secondFundamentalForm ℝ j x := by
  ext v w; rw [TauCeti.secondFundamentalForm_apply, TauCeti.secondFundamentalForm_apply,
    hij.fderiv_eq, hij.fderiv.fderiv_eq]

theorem shapeOperator_congr_of_eventuallyEq {i j : V → E} {x : V} (hij : i =ᶠ[𝓝 x] j) :
    TauCeti.shapeOperator i x = TauCeti.shapeOperator j x := by
  have hfd_eq : fderiv ℝ i x = fderiv ℝ j x := hij.fderiv_eq
  ext ν v; by_cases h : Injective (fderiv ℝ i x)
  · exact ((TauCeti.eq_shapeOperator_iff h).mpr fun a b ↦ by
      rw [hfd_eq, TauCeti.inner_fderiv_shapeOperator_apply (hfd_eq ▸ h),
        secondFundamentalForm_congr_of_eventuallyEq hij]).symm ▸ rfl
  · rw [TauCeti.shapeOperator_of_not_injective h,
      TauCeti.shapeOperator_of_not_injective (hfd_eq ▸ h)]

theorem meanCurvatureVector_congr_of_eventuallyEq {i j : V → E} {x : V} (hij : i =ᶠ[𝓝 x] j) :
    TauCeti.meanCurvatureVector i x = TauCeti.meanCurvatureVector j x :=
  TauCeti.eq_meanCurvatureVector_iff.mpr fun ν ↦ by
    rw [TauCeti.inner_meanCurvatureVector, shapeOperator_congr_of_eventuallyEq hij]

theorem normalizedMeanCurvature_congr_of_eventuallyEq {i j : V → E} {x : V} (hij : i =ᶠ[𝓝 x] j) :
    normalizedMeanCurvature i x = normalizedMeanCurvature j x := by
  rw [normalizedMeanCurvature_apply, normalizedMeanCurvature_apply,
    meanCurvatureVector_congr_of_eventuallyEq hij]

end GermCongr

section AmbientRigidMotion
variable {V E F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem secondFundamentalForm_comp_linearIsometryEquiv (Φ : E ≃ₗᵢ[ℝ] F) (i : V → E)
    (x v w : V) :
    TauCeti.secondFundamentalForm ℝ (Φ ∘ i) x v w =
      Φ (TauCeti.secondFundamentalForm ℝ i x v w) := by
  have hfd (y : V) : fderiv ℝ (Φ ∘ i) y =
      (Φ.toContinuousLinearEquiv : E →L[ℝ] F).comp (fderiv ℝ i y) :=
    Φ.toContinuousLinearEquiv.comp_fderiv
  have hf2 : fderiv ℝ (fderiv ℝ (Φ ∘ i)) x v w = Φ (fderiv ℝ (fderiv ℝ i) x v w) := by
    let Ψ : (V →L[ℝ] E) ≃L[ℝ] (V →L[ℝ] F) := ContinuousLinearEquiv.equivOfInverse
      (ContinuousLinearMap.compL ℝ V E F (Φ.toContinuousLinearEquiv : E →L[ℝ] F))
      (ContinuousLinearMap.compL ℝ V F E (Φ.symm.toContinuousLinearEquiv : F →L[ℝ] E))
      (fun L ↦ by ext u; simp) (fun L ↦ by ext u; simp)
    rw [funext hfd, (show (fun y ↦ (Φ.toContinuousLinearEquiv : E →L[ℝ] F).comp (fderiv ℝ i y)) =
      Ψ ∘ fderiv ℝ i from rfl), Ψ.comp_fderiv]; rfl
  rw [TauCeti.secondFundamentalForm_apply, hf2]
  refine starProjection_orthogonal_eq_of_sub_mem _ ?_ ?_
  · rw [← map_sub, TauCeti.secondFundamentalForm_apply, Submodule.starProjection_orthogonal_val,
      sub_sub_cancel]
    obtain ⟨u, hu⟩ := Submodule.starProjection_apply_mem (fderiv ℝ i x).range
      (fderiv ℝ (fderiv ℝ i) x v w)
    exact ⟨u, by simpa [hfd x] using congrArg Φ hu⟩
  · rw [Submodule.mem_orthogonal']; rintro _ ⟨u, rfl⟩
    rw [show (fderiv ℝ (Φ ∘ i) x : V →ₗ[ℝ] F) u = Φ (fderiv ℝ i x u) from by simp [hfd x],
      Φ.inner_map_map]
    exact (Submodule.mem_orthogonal' _ _).mp
      (TauCeti.secondFundamentalForm_apply_mem_orthogonal i x v w) _ ⟨u, rfl⟩

theorem shapeOperator_comp_linearIsometryEquiv (Φ : E ≃ₗᵢ[ℝ] F) (i : V → E) (x : V) (ν : F) :
    TauCeti.shapeOperator (Φ ∘ i) x ν = TauCeti.shapeOperator i x (Φ.symm ν) := by
  have hfd : fderiv ℝ (Φ ∘ i) x = (Φ.toContinuousLinearEquiv : E →L[ℝ] F).comp (fderiv ℝ i x) :=
    Φ.toContinuousLinearEquiv.comp_fderiv
  have hinj_iff : Injective (fderiv ℝ (Φ ∘ i) x) ↔ Injective (fderiv ℝ i x) := by
    rw [hfd, ContinuousLinearMap.coe_comp]; exact Φ.injective.of_comp_iff (fderiv ℝ i x)
  by_cases h : Injective (fderiv ℝ i x)
  · refine ((TauCeti.eq_shapeOperator_iff (hinj_iff.mpr h)).mpr fun v w ↦ ?_).symm
    have happ (u : V) : fderiv ℝ (Φ ∘ i) x u = Φ (fderiv ℝ i x u) := by simp [hfd]
    rw [happ, happ, Φ.inner_map_map, TauCeti.inner_fderiv_shapeOperator_apply h,
      secondFundamentalForm_comp_linearIsometryEquiv, ← Φ.inner_map_map, Φ.apply_symm_apply]
  · rw [TauCeti.shapeOperator_of_not_injective (fun hc ↦ h (hinj_iff.mp hc)),
      TauCeti.shapeOperator_of_not_injective h]

/-- Orthogonal equivariance of `TauCeti.meanCurvatureVector` under ambient linear isometries. -/
theorem meanCurvatureVector_comp_linearIsometryEquiv (Φ : E ≃ₗᵢ[ℝ] F) (i : V → E) (x : V) :
    TauCeti.meanCurvatureVector (Φ ∘ i) x = Φ (TauCeti.meanCurvatureVector i x) :=
  (TauCeti.eq_meanCurvatureVector_iff.mpr fun ν ↦ by
    rw [real_inner_comm, Φ.inner_map_eq_flip, real_inner_comm, TauCeti.inner_meanCurvatureVector,
      shapeOperator_comp_linearIsometryEquiv]).symm

/-- Orthogonal equivariance of `normalizedMeanCurvature` under ambient linear isometries. -/
theorem normalizedMeanCurvature_comp_linearIsometryEquiv (Φ : E ≃ₗᵢ[ℝ] F) (i : V → E) (x : V) :
    normalizedMeanCurvature (Φ ∘ i) x = Φ (normalizedMeanCurvature i x) := by
  rw [normalizedMeanCurvature_apply, normalizedMeanCurvature_apply,
    meanCurvatureVector_comp_linearIsometryEquiv, map_smul]

theorem secondFundamentalForm_comp_add_const (i : V → E) (c : E) (x v w : V) :
    TauCeti.secondFundamentalForm ℝ (fun y ↦ i y + c) x v w =
      TauCeti.secondFundamentalForm ℝ i x v w := by
  have hfd : fderiv ℝ (fun y ↦ i y + c) = fderiv ℝ i := by ext y u; rw [fderiv_add_const]
  rw [TauCeti.secondFundamentalForm_apply, TauCeti.secondFundamentalForm_apply, hfd]

theorem meanCurvatureVector_comp_add_const (i : V → E) (c : E) (x : V) :
    TauCeti.meanCurvatureVector (fun y ↦ i y + c) x = TauCeti.meanCurvatureVector i x := by
  refine TauCeti.eq_meanCurvatureVector_iff.mpr fun ν ↦ ?_
  have hfd : fderiv ℝ (fun y ↦ i y + c) x = fderiv ℝ i x := fderiv_add_const _
  rw [TauCeti.inner_meanCurvatureVector]
  by_cases h : Injective (fderiv ℝ i x)
  · have hS : TauCeti.shapeOperator (fun y ↦ i y + c) x ν = TauCeti.shapeOperator i x ν :=
      ((TauCeti.eq_shapeOperator_iff (hfd ▸ h)).mpr fun v w ↦ by
        rw [hfd, TauCeti.inner_fderiv_shapeOperator_apply h,
          secondFundamentalForm_comp_add_const]).symm
    rw [hS]
  · rw [TauCeti.shapeOperator_of_not_injective (hfd ▸ h),
      TauCeti.shapeOperator_of_not_injective h, map_zero]

theorem normalizedMeanCurvature_comp_add_const (i : V → E) (c : E) (x : V) :
    normalizedMeanCurvature (fun y ↦ i y + c) x = normalizedMeanCurvature i x := by
  rw [normalizedMeanCurvature_apply, normalizedMeanCurvature_apply,
    meanCurvatureVector_comp_add_const]

theorem meanCurvatureVector_comp_sub_const (i : V → E) (c : E) (x : V) :
    TauCeti.meanCurvatureVector (fun y ↦ i y - c) x = TauCeti.meanCurvatureVector i x := by
  simpa [sub_eq_add_neg] using meanCurvatureVector_comp_add_const i (-c) x

theorem normalizedMeanCurvature_comp_sub_const (i : V → E) (c : E) (x : V) :
    normalizedMeanCurvature (fun y ↦ i y - c) x = normalizedMeanCurvature i x := by
  simpa [sub_eq_add_neg] using normalizedMeanCurvature_comp_add_const i (-c) x

theorem meanCurvatureVector_comp_vsub (i : V → E) (c : E) (x : V) :
    TauCeti.meanCurvatureVector (fun y ↦ i y -ᵥ c) x = TauCeti.meanCurvatureVector i x := by
  simpa [vsub_eq_sub] using meanCurvatureVector_comp_sub_const i c x

theorem normalizedMeanCurvature_comp_vsub (i : V → E) (c : E) (x : V) :
    normalizedMeanCurvature (fun y ↦ i y -ᵥ c) x = normalizedMeanCurvature i x := by
  simpa [vsub_eq_sub] using normalizedMeanCurvature_comp_sub_const i c x

end AmbientRigidMotion

section DomainReparameterization

private theorem fderiv_comp_continuousLinearEquiv {W V G : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (e : W ≃L[ℝ] V) (g : V → G) (y : W) :
    fderiv ℝ (g ∘ e) y = (fderiv ℝ g (e y)).comp (e : W →L[ℝ] V) := by
  by_cases hg : DifferentiableAt ℝ g (e y)
  · exact (hg.hasFDerivAt.comp y e.hasFDerivAt).fderiv
  · have hge : ¬ DifferentiableAt ℝ (g ∘ e) y := fun h ↦ hg <| by
      have hcomp := (by simpa using h : DifferentiableAt ℝ (g ∘ e) (e.symm (e y))).comp
        (e y) e.symm.differentiableAt
      simpa [Function.comp_def] using hcomp
    rw [fderiv_zero_of_not_differentiableAt hge, fderiv_zero_of_not_differentiableAt hg,
      ContinuousLinearMap.zero_comp]

variable {W V E : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem secondFundamentalForm_comp_domain_linearIsometryEquiv (Θ : W ≃ₗᵢ[ℝ] V)
    (i : V → E) (x v w : W) :
    TauCeti.secondFundamentalForm ℝ (i ∘ Θ) x v w =
      TauCeti.secondFundamentalForm ℝ i (Θ x) (Θ v) (Θ w) := by
  let e : W ≃L[ℝ] V := Θ.toContinuousLinearEquiv
  have hfd (y : W) : fderiv ℝ (i ∘ Θ) y = (fderiv ℝ i (Θ y)).comp (e : W →L[ℝ] V) :=
    fderiv_comp_continuousLinearEquiv e i y
  let Ψ : (V →L[ℝ] E) ≃L[ℝ] (W →L[ℝ] E) := ContinuousLinearEquiv.equivOfInverse
    ((ContinuousLinearMap.compL ℝ W V E).flip (e : W →L[ℝ] V))
    ((ContinuousLinearMap.compL ℝ V W E).flip (e.symm : V →L[ℝ] W))
    (fun L ↦ by ext u; simp) (fun M ↦ by ext u; simp)
  have hf2 : fderiv ℝ (fderiv ℝ (i ∘ Θ)) x v w = fderiv ℝ (fderiv ℝ i) (Θ x) (Θ v) (Θ w) := by
    rw [funext hfd, (show (fun y ↦ (fderiv ℝ i (Θ y)).comp (e : W →L[ℝ] V)) =
      Ψ ∘ (fderiv ℝ i ∘ e) from rfl), Ψ.comp_fderiv]
    change (fderiv ℝ (fderiv ℝ i ∘ e) x v).comp (e : W →L[ℝ] V) w = _
    rw [fderiv_comp_continuousLinearEquiv e (fderiv ℝ i) x]; rfl
  have hrange : (fderiv ℝ (i ∘ Θ) x).range = (fderiv ℝ i (Θ x)).range := by
    ext z; simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe]
    exact ⟨fun ⟨u, hu⟩ ↦ ⟨Θ u, by simpa [hfd x, e] using hu⟩,
      fun ⟨u, hu⟩ ↦ ⟨Θ.symm u, by simpa [hfd x, e] using hu⟩⟩
  rw [TauCeti.secondFundamentalForm_apply]
  refine starProjection_orthogonal_eq_of_sub_mem _ ?_
    (hrange ▸ TauCeti.secondFundamentalForm_apply_mem_orthogonal i (Θ x) (Θ v) (Θ w))
  rw [hf2, hrange, TauCeti.secondFundamentalForm_apply, Submodule.starProjection_orthogonal_val,
    sub_sub_cancel]; exact Submodule.starProjection_apply_mem _ _

theorem meanCurvatureVector_comp_domain_linearIsometryEquiv (Θ : W ≃ₗᵢ[ℝ] V) (i : V → E)
    (x : W) : TauCeti.meanCurvatureVector (i ∘ Θ) x = TauCeti.meanCurvatureVector i (Θ x) := by
  have hfd : fderiv ℝ (i ∘ Θ) x =
      (fderiv ℝ i (Θ x)).comp (Θ.toContinuousLinearEquiv : W →L[ℝ] V) :=
    fderiv_comp_continuousLinearEquiv Θ.toContinuousLinearEquiv i x
  have hinj_iff : Injective (fderiv ℝ (i ∘ Θ) x) ↔ Injective (fderiv ℝ i (Θ x)) :=
    ⟨fun h u v huv ↦ by simpa using congrArg Θ (h (show (fderiv ℝ (i ∘ Θ) x) (Θ.symm u) =
      (fderiv ℝ (i ∘ Θ) x) (Θ.symm v) by simp [hfd, huv])),
      fun h u v huv ↦ Θ.injective (h (by simpa [hfd] using huv))⟩
  refine TauCeti.eq_meanCurvatureVector_iff.mpr fun ν ↦ ?_
  rw [TauCeti.inner_meanCurvatureVector]
  by_cases h : Injective (fderiv ℝ i (Θ x))
  · have hS : TauCeti.shapeOperator (i ∘ Θ) x ν =
        Θ.symm.toLinearEquiv.conj (TauCeti.shapeOperator i (Θ x) ν) := by
      refine ((TauCeti.eq_shapeOperator_iff (hinj_iff.mpr h)).mpr fun v w ↦ ?_).symm
      have happ (u : W) : fderiv ℝ (i ∘ Θ) x u = fderiv ℝ i (Θ x) (Θ u) := by simp [hfd]
      simp only [happ, LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearIsometryEquiv.coe_symm_toLinearEquiv, LinearIsometryEquiv.coe_toLinearEquiv,
        LinearIsometryEquiv.symm_symm, Θ.apply_symm_apply,
        TauCeti.inner_fderiv_shapeOperator_apply h,
        secondFundamentalForm_comp_domain_linearIsometryEquiv]
    rw [hS, LinearMap.trace_conj']
  · rw [TauCeti.shapeOperator_of_not_injective (fun hc ↦ h (hinj_iff.mp hc)),
      TauCeti.shapeOperator_of_not_injective h]; simp

theorem normalizedMeanCurvature_comp_domain_linearIsometryEquiv (Θ : W ≃ₗᵢ[ℝ] V) (i : V → E)
    (x : W) : normalizedMeanCurvature (i ∘ Θ) x = normalizedMeanCurvature i (Θ x) := by
  rw [normalizedMeanCurvature_apply, normalizedMeanCurvature_apply,
    meanCurvatureVector_comp_domain_linearIsometryEquiv, Θ.toLinearEquiv.finrank_eq]

end DomainReparameterization

section SubmanifoldRigidMotion

private theorem rigidMotion_comp_image {N : ℕ}
    (Ψ Φ : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N))
    (z z₀ : EuclideanSpace ℝ (Fin N)) (S : Set (EuclideanSpace ℝ (Fin N))) :
    Φ '' ((fun y ↦ y - Ψ (z - z₀)) '' (Ψ '' ((fun x ↦ x - z₀) '' S))) =
      (Ψ.trans Φ) '' ((fun x ↦ x - z) '' S) := by
  ext w; simp only [Set.mem_image, LinearIsometryEquiv.trans_apply]; constructor
  · rintro ⟨_, ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    exact ⟨x - z, ⟨x, hx, rfl⟩, by simp only [← map_sub]; congr 2; abel⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨_, ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩, by simp only [← map_sub]; congr 2; abel⟩

/-- Rigid-motion invariance of `IsLocallyC2SubmanifoldAt`. -/
theorem isLocallyC2SubmanifoldAt_rigidMotion_iff {n k : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (z₀ z : EuclideanSpace ℝ (Fin (n + 1))) (S : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    IsLocallyC2SubmanifoldAt k (Ψ '' ((fun x ↦ x - z₀) '' S)) (Ψ (z - z₀)) ↔
      IsLocallyC2SubmanifoldAt k S z := by
  rw [isLocallyC2SubmanifoldAt_iff, isLocallyC2SubmanifoldAt_iff]
  refine ⟨fun ⟨m, hkm, Φ, r₀, φ, h⟩ ↦ ⟨m, hkm, Ψ.trans Φ, r₀, φ,
    by rwa [← rigidMotion_comp_image Ψ Φ z z₀ S]⟩, fun ⟨m, hkm, Φ, r₀, φ, h⟩ ↦
    ⟨m, hkm, Ψ.symm.trans Φ, r₀, φ,
      by rw [rigidMotion_comp_image]; simpa [LinearIsometryEquiv.ext_iff] using h⟩⟩

/-- Rigid-motion invariance of `HasVanishingMeanCurvatureAt`. -/
theorem hasVanishingMeanCurvatureAt_rigidMotion_iff {n k : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (z₀ z : EuclideanSpace ℝ (Fin (n + 1))) (S : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    HasVanishingMeanCurvatureAt k (Ψ '' ((fun x ↦ x - z₀) '' S)) (Ψ (z - z₀)) ↔
      HasVanishingMeanCurvatureAt k S z := by
  rw [hasVanishingMeanCurvatureAt_iff, hasVanishingMeanCurvatureAt_iff]
  refine ⟨fun ⟨m, hkm, Φ, r₀, φ, h, hH⟩ ↦ ⟨m, hkm, Ψ.trans Φ, r₀, φ,
    by rwa [← rigidMotion_comp_image Ψ Φ z z₀ S], hH⟩, fun ⟨m, hkm, Φ, r₀, φ, h, hH⟩ ↦
    ⟨m, hkm, Ψ.symm.trans Φ, r₀, φ,
      by rw [rigidMotion_comp_image]; simpa [LinearIsometryEquiv.ext_iff] using h, hH⟩⟩

theorem isLocallyC2SubmanifoldAt_translate_iff {n k : ℕ} (z₀ z : EuclideanSpace ℝ (Fin (n + 1)))
    (S : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    IsLocallyC2SubmanifoldAt k ((fun x ↦ x - z₀) '' S) (z - z₀) ↔ IsLocallyC2SubmanifoldAt k S z :=
  by simpa using isLocallyC2SubmanifoldAt_rigidMotion_iff (LinearIsometryEquiv.refl ℝ _) z₀ z S

theorem hasVanishingMeanCurvatureAt_translate_iff {n k : ℕ} (z₀ z : EuclideanSpace ℝ (Fin (n + 1)))
    (S : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    HasVanishingMeanCurvatureAt k ((fun x ↦ x - z₀) '' S) (z - z₀) ↔
      HasVanishingMeanCurvatureAt k S z := by
  simpa using hasVanishingMeanCurvatureAt_rigidMotion_iff (LinearIsometryEquiv.refl ℝ _) z₀ z S

theorem isLocallyC2SubmanifoldAt_vsub_iff {n k : ℕ} (z₀ z : EuclideanSpace ℝ (Fin (n + 1)))
    (S : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    IsLocallyC2SubmanifoldAt k ((· -ᵥ z₀) '' S) (z -ᵥ z₀) ↔ IsLocallyC2SubmanifoldAt k S z := by
  simpa [vsub_eq_sub] using isLocallyC2SubmanifoldAt_translate_iff z₀ z S

theorem hasVanishingMeanCurvatureAt_vsub_iff {n k : ℕ} (z₀ z : EuclideanSpace ℝ (Fin (n + 1)))
    (S : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    HasVanishingMeanCurvatureAt k ((· -ᵥ z₀) '' S) (z -ᵥ z₀) ↔ HasVanishingMeanCurvatureAt k S z :=
  by simpa [vsub_eq_sub] using hasVanishingMeanCurvatureAt_translate_iff z₀ z S

theorem isLocallyC2SubmanifoldAt_add_iff {n k : ℕ} (c z : EuclideanSpace ℝ (Fin (n + 1)))
    (S : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    IsLocallyC2SubmanifoldAt k ((fun x ↦ x + c) '' S) (z + c) ↔ IsLocallyC2SubmanifoldAt k S z := by
  simpa [sub_neg_eq_add] using isLocallyC2SubmanifoldAt_translate_iff (-c) z S

theorem hasVanishingMeanCurvatureAt_add_iff {n k : ℕ} (c z : EuclideanSpace ℝ (Fin (n + 1)))
    (S : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    HasVanishingMeanCurvatureAt k ((fun x ↦ x + c) '' S) (z + c) ↔
      HasVanishingMeanCurvatureAt k S z := by
  simpa [sub_neg_eq_add] using hasVanishingMeanCurvatureAt_translate_iff (-c) z S

theorem isLocallyC2SubmanifoldAt_linearIsometryEquiv_iff {n k : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (z : EuclideanSpace ℝ (Fin (n + 1))) (S : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    IsLocallyC2SubmanifoldAt k (Ψ '' S) (Ψ z) ↔ IsLocallyC2SubmanifoldAt k S z := by
  simpa using isLocallyC2SubmanifoldAt_rigidMotion_iff Ψ 0 z S

theorem hasVanishingMeanCurvatureAt_linearIsometryEquiv_iff {n k : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (z : EuclideanSpace ℝ (Fin (n + 1))) (S : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    HasVanishingMeanCurvatureAt k (Ψ '' S) (Ψ z) ↔ HasVanishingMeanCurvatureAt k S z := by
  simpa using hasVanishingMeanCurvatureAt_rigidMotion_iff Ψ 0 z S

end SubmanifoldRigidMotion

end ExtrinsicInvariance

section FlatBallCriteria

/-- Any $k$-dimensional affine subspace $P \subseteq \mathbb{R}^{n+1}$ with $k + m = n + 1$ can
be carried onto `horizontalSubplane hkm` by an ambient linear isometry equivalence. -/
theorem exists_linearIsometryEquiv_affineSubspace {n k m : ℕ} (hkm : k + m = n + 1)
    (P : AffineSubspace ℝ (EuclideanSpace ℝ (Fin (n + 1))))
    (hk : Module.finrank ℝ P.direction = k) :
    ∃ Ψ : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)),
      Ψ '' (P.direction : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
        (horizontalSubplane hkm : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
  have hm : Module.finrank ℝ P.directionᗮ = m := by
    have := P.direction.finrank_add_finrank_orthogonal
    rw [hk, finrank_euclideanSpace_fin] at this; omega
  let b₁ := ((stdOrthonormalBasis ℝ P.direction).reindex (finCongr hk)).repr.symm
  let b₂ := ((stdOrthonormalBasis ℝ P.directionᗮ).reindex (finCongr hm)).repr.symm
  let T : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    { toFun := fun v ↦ (b₁ (splitFirst hkm v) : _) + (b₂ (splitSecond hkm v) : _)
      map_add' := fun u v ↦ by simp only [map_add, Submodule.coe_add]; abel
      map_smul' := fun c u ↦ by simp only [map_smul, SetLike.val_smul, RingHom.id_apply, smul_add] }
  have hnorm : ∀ v, ‖T v‖ = ‖v‖ := fun v ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    change ‖(b₁ _ : EuclideanSpace ℝ (Fin (n + 1))) + (b₂ _ : _)‖ ^ 2 = _
    rw [norm_add_sq_real, Submodule.inner_right_of_mem_orthogonal (b₁ _).2 (b₂ _).2,
      mul_zero, add_zero, Submodule.norm_coe, Submodule.norm_coe, b₁.norm_map, b₂.norm_map,
      ← norm_sq_eq_split hkm v]
  have hinj : Injective T := fun u v huv ↦ by
    rw [← sub_eq_zero, ← norm_eq_zero, ← hnorm (u - v), map_sub, huv, sub_self, norm_zero]
  let Φinv : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    { LinearEquiv.ofBijective T ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩ with
      norm_map' := hnorm }
  have hT_hor (x' : EuclideanSpace ℝ (Fin k)) :
      Φinv (ambientPair hkm (x', 0)) = (b₁ x' : EuclideanSpace ℝ (Fin (n + 1))) := by
    change (b₁ (splitFirst hkm _) : EuclideanSpace ℝ (Fin (n + 1))) + (b₂ _ : _) = _; simp
  have himg : Φinv '' (horizontalSubplane hkm : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
      (P.direction : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    rw [horizontalSubplane_eq_range_ambientPair]; ext y
    simp only [Set.mem_image, Set.mem_range, SetLike.mem_coe]; constructor
    · rintro ⟨_, ⟨x', rfl⟩, rfl⟩; rw [hT_hor]; exact (b₁ x').2
    · intro hy; refine ⟨ambientPair hkm (b₁.symm ⟨y, hy⟩, 0), ⟨_, rfl⟩, ?_⟩
      rw [hT_hor]; exact congrArg Subtype.val (b₁.apply_symm_apply ⟨y, hy⟩)
  refine ⟨Φinv.symm, ?_⟩; rw [← himg]; ext x; simp [Set.mem_image, Φinv.symm_apply_eq]

private theorem ball_inter_rigidMotion {N : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N))
    (z₀ : EuclideanSpace ℝ (Fin N)) (r₀ : ℝ) (S P : Set (EuclideanSpace ℝ (Fin N)))
    (hS : S ∩ Metric.ball z₀ r₀ = P ∩ Metric.ball z₀ r₀) :
    (Ψ '' ((fun x ↦ x - z₀) '' S)) ∩ Metric.ball 0 r₀ =
      (Ψ '' ((fun x ↦ x - z₀) '' P)) ∩ Metric.ball 0 r₀ := by
  ext y
  have hy_ball : Ψ.symm y + z₀ ∈ Metric.ball z₀ r₀ ↔ y ∈ Metric.ball 0 r₀ := by
    simp [Metric.mem_ball, dist_eq_norm, Ψ.symm.norm_map]
  have hy_set (A : Set (EuclideanSpace ℝ (Fin N))) :
      y ∈ Ψ '' ((fun x ↦ x - z₀) '' A) ↔ Ψ.symm y + z₀ ∈ A := by
    simp only [Set.mem_image]
    exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, hy⟩ ↦ by subst hy; simpa using hx,
      fun hyA ↦ ⟨Ψ.symm y, ⟨Ψ.symm y + z₀, hyA, by simp⟩, by simp⟩⟩
  simp only [Set.mem_inter_iff, hy_set, ← hy_ball]
  simpa [Set.mem_inter_iff] using congrArg (fun T : Set _ ↦ Ψ.symm y + z₀ ∈ T) hS

/-- Local flat-ball criterion (horizontal plane). -/
theorem hasVanishingMeanCurvatureAt_of_inter_ball_eq_horizontalSubplane {k m n : ℕ}
    (hkm : k + m = n + 1) {S : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {z₀ : EuclideanSpace ℝ (Fin (n + 1))} {r₀ : ℝ}
    (hz₀ : z₀ ∈ horizontalSubplane hkm) (hr₀ : 0 < r₀)
    (hS : S ∩ Metric.ball z₀ r₀ =
      (horizontalSubplane hkm : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∩ Metric.ball z₀ r₀) :
    HasVanishingMeanCurvatureAt k S z₀ := by
  rw [hasVanishingMeanCurvatureAt_iff]
  refine ⟨m, hkm, LinearIsometryEquiv.refl ℝ _, r₀, fun _ ↦ 0, ?_, ?_⟩
  · rw [isLocallyC2GraphAt_iff]; refine ⟨hr₀, contDiff_const, rfl, fderiv_const_apply _, ?_⟩
    have himg : (fun x ↦ x - z₀) '' (horizontalSubplane hkm : Set _) =
        (horizontalSubplane hkm : Set _) := by
      have hz := (mem_horizontalSubplane_iff hkm z₀).mp hz₀
      ext y; simp only [Set.mem_image, SetLike.mem_coe, mem_horizontalSubplane_iff]
      exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ by rw [map_sub, hx, hz, sub_zero],
        fun hy ↦ ⟨y + z₀, by rw [map_add, hy, hz, add_zero], by simp⟩⟩
    rw [ball_inter_rigidMotion _ z₀ r₀ S _ hS, LinearIsometryEquiv.coe_refl, Set.image_id, himg,
      horizontalSubplane_eq_range_ambientPair]; simp [graphImmersionCodim_def]
  · rw [normalizedMeanCurvature_graphImmersionCodim_flat hkm contDiffAt_const
      (fderiv_const_apply _)]; simp [Prod.mk_zero_zero]

theorem isLocallyC2SubmanifoldAt_of_inter_ball_eq_horizontalSubplane {k m n : ℕ}
    (hkm : k + m = n + 1) {S : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {z₀ : EuclideanSpace ℝ (Fin (n + 1))} {r₀ : ℝ}
    (hz₀ : z₀ ∈ horizontalSubplane hkm) (hr₀ : 0 < r₀)
    (hS : S ∩ Metric.ball z₀ r₀ =
      (horizontalSubplane hkm : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∩ Metric.ball z₀ r₀) :
    IsLocallyC2SubmanifoldAt k S z₀ :=
  (hasVanishingMeanCurvatureAt_of_inter_ball_eq_horizontalSubplane hkm hz₀ hr₀
    hS).isLocallyC2SubmanifoldAt

/-- Local flat-ball criterion (arbitrary $k$-plane). -/
theorem hasVanishingMeanCurvatureAt_of_inter_ball_eq_affineSubspace {k n : ℕ}
    {P : AffineSubspace ℝ (EuclideanSpace ℝ (Fin (n + 1)))}
    (hk : Module.finrank ℝ P.direction = k) {S : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {z₀ : EuclideanSpace ℝ (Fin (n + 1))} {r₀ : ℝ} (hz₀ : z₀ ∈ P) (hr₀ : 0 < r₀)
    (hS : S ∩ Metric.ball z₀ r₀ = (P : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∩ Metric.ball z₀ r₀) :
    HasVanishingMeanCurvatureAt k S z₀ := by
  have hk_le : k ≤ n + 1 := by
    have hle := Submodule.finrank_le P.direction; rwa [hk, finrank_euclideanSpace_fin] at hle
  obtain ⟨Ψ, hΨ⟩ := exists_linearIsometryEquiv_affineSubspace (Nat.add_sub_of_le hk_le) P hk
  have htrans : (fun x ↦ x - z₀) '' (P : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
      (P.direction : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    ext v; simp only [Set.mem_image, SetLike.mem_coe]
    exact ⟨fun ⟨x, hx, hxv⟩ ↦ hxv ▸ by
        simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hx hz₀,
      fun hv ↦ ⟨v +ᵥ z₀, AffineSubspace.vadd_mem_of_mem_direction hv hz₀, by simp [vadd_eq_add]⟩⟩
  exact (hasVanishingMeanCurvatureAt_rigidMotion_iff Ψ z₀ z₀ S).mp <| by
    simpa using hasVanishingMeanCurvatureAt_of_inter_ball_eq_horizontalSubplane
      (Nat.add_sub_of_le hk_le) (z₀ := 0) (by simp) hr₀
      (by rw [ball_inter_rigidMotion Ψ z₀ r₀ S _ hS, htrans, hΨ])

theorem isLocallyC2SubmanifoldAt_of_inter_ball_eq_affineSubspace {k n : ℕ}
    {P : AffineSubspace ℝ (EuclideanSpace ℝ (Fin (n + 1)))}
    (hk : Module.finrank ℝ P.direction = k) {S : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {z₀ : EuclideanSpace ℝ (Fin (n + 1))} {r₀ : ℝ} (hz₀ : z₀ ∈ P) (hr₀ : 0 < r₀)
    (hS : S ∩ Metric.ball z₀ r₀ = (P : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∩ Metric.ball z₀ r₀) :
    IsLocallyC2SubmanifoldAt k S z₀ :=
  (hasVanishingMeanCurvatureAt_of_inter_ball_eq_affineSubspace hk hz₀ hr₀
    hS).isLocallyC2SubmanifoldAt

end FlatBallCriteria

section ChartUniquenessAndIndependence

theorem hasVanishingMeanCurvatureAt_of_rigidMotion_graph {k m n : ℕ} (hkm : k + m = n + 1)
    {Φ : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))}
    {S : Set (EuclideanSpace ℝ (Fin (n + 1)))} {z₀ : EuclideanSpace ℝ (Fin (n + 1))} {r₀ : ℝ}
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)}
    (hgraph : IsLocallyC2GraphAt hkm (Φ '' ((fun x ↦ x - z₀) '' S)) r₀ φ)
    (hH : normalizedMeanCurvature (graphImmersionCodim hkm φ) 0 = 0) :
    HasVanishingMeanCurvatureAt k S z₀ :=
  (hasVanishingMeanCurvatureAt_iff).mpr ⟨m, hkm, Φ, r₀, φ, hgraph, hH⟩

theorem hasVanishingMeanCurvatureAt_of_isLocallyC2GraphAt {k m n : ℕ} (hkm : k + m = n + 1)
    {S : Set (EuclideanSpace ℝ (Fin (n + 1)))} {r₀ : ℝ}
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)}
    (hgraph : IsLocallyC2GraphAt hkm S r₀ φ)
    (hH : normalizedMeanCurvature (graphImmersionCodim hkm φ) 0 = 0) :
    HasVanishingMeanCurvatureAt k S 0 :=
  hasVanishingMeanCurvatureAt_of_rigidMotion_graph hkm (Φ := LinearIsometryEquiv.refl ℝ _)
    (by simpa using hgraph) hH

theorem hasVanishingMeanCurvatureAt_of_isLocallyC2GraphAt_laplacian {k m n : ℕ}
    (hkm : k + m = n + 1) {S : Set (EuclideanSpace ℝ (Fin (n + 1)))} {r₀ : ℝ}
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)}
    (hgraph : IsLocallyC2GraphAt hkm S r₀ φ) (hlap : 0 < k → graphLaplacian φ 0 = 0) :
    HasVanishingMeanCurvatureAt k S 0 := by
  refine hasVanishingMeanCurvatureAt_of_isLocallyC2GraphAt hkm hgraph ?_
  rcases (isLocallyC2GraphAt_iff hkm).mp hgraph with ⟨_, hC2, _, hfd, _⟩
  by_cases hk : k = 0
  · subst hk; exact normalizedMeanCurvature_graphImmersionCodim_zero_dim hkm φ 0
  · exact (normalizedMeanCurvature_graphImmersionCodim_flat_eq_zero_iff hkm
      (Nat.pos_of_ne_zero hk) hC2.contDiffAt hfd).mpr (hlap (Nat.pos_of_ne_zero hk))

/-- Two local $C^2$ graph charts at the origin with the same horizontal tangent space
$\mathbb{R}^k \times \{0\}^m$ agree on a neighborhood of $0 \in \mathbb{R}^k$. -/
theorem eventuallyEq_of_isLocallyC2GraphAt {k m n : ℕ} (hkm : k + m = n + 1)
    {S : Set (EuclideanSpace ℝ (Fin (n + 1)))} {r₁ r₂ : ℝ}
    {φ₁ φ₂ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)}
    (h1 : IsLocallyC2GraphAt hkm S r₁ φ₁) (h2 : IsLocallyC2GraphAt hkm S r₂ φ₂) :
    φ₁ =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin k))] φ₂ := by
  rcases (isLocallyC2GraphAt_iff hkm).mp h1 with ⟨hr₁, hC2₁, hφ₁0, _, hS₁⟩
  rcases (isLocallyC2GraphAt_iff hkm).mp h2 with ⟨hr₂, _, _, _, hS₂⟩
  have hi0 : graphImmersionCodim hkm φ₁ 0 = 0 := by
    rw [graphImmersionCodim_apply, hφ₁0, Prod.mk_zero_zero, map_zero]
  have hball : ∀ᶠ x' in 𝓝 (0 : EuclideanSpace ℝ (Fin k)),
      graphImmersionCodim hkm φ₁ x' ∈ Metric.ball 0 (min r₁ r₂) :=
    (differentiableAt_graphImmersionCodim hkm
      (hC2₁.contDiffAt.differentiableAt (by norm_num))).continuousAt.tendsto
        (by rw [hi0]; exact Metric.ball_mem_nhds 0 (lt_min hr₁ hr₂))
  refine hball.mono fun x' hx' ↦ ?_
  rw [Metric.mem_ball, dist_zero_right, lt_min_iff] at hx'
  have hx1 : graphImmersionCodim hkm φ₁ x' ∈ S ∩ Metric.ball 0 r₁ := by
    rw [hS₁]; exact ⟨⟨x', rfl⟩, by simpa [Metric.mem_ball, dist_zero_right] using hx'.1⟩
  have hx2 : graphImmersionCodim hkm φ₁ x' ∈
      Set.range (graphImmersionCodim hkm φ₂) ∩ Metric.ball 0 r₂ := by
    rw [← hS₂]; exact ⟨hx1.1, by simpa [Metric.mem_ball, dist_zero_right] using hx'.2⟩
  rcases hx2.1 with ⟨y', hy'⟩
  have hxy : x' = y' := by
    simpa [graphImmersionCodim_apply] using (congrArg (splitFirst hkm) hy').symm
  simpa [graphImmersionCodim_apply, hxy] using (congrArg (splitSecond hkm) hy').symm

theorem graphLaplacian_eq_of_isLocallyC2GraphAt {k m n : ℕ} (hkm : k + m = n + 1)
    {S : Set (EuclideanSpace ℝ (Fin (n + 1)))} {r₁ r₂ : ℝ}
    {φ₁ φ₂ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)}
    (h1 : IsLocallyC2GraphAt hkm S r₁ φ₁) (h2 : IsLocallyC2GraphAt hkm S r₂ φ₂) :
    graphLaplacian φ₁ 0 = graphLaplacian φ₂ 0 := by
  have hfd2 : fderiv ℝ (fderiv ℝ φ₁) 0 = fderiv ℝ (fderiv ℝ φ₂) 0 :=
    (eventuallyEq_of_isLocallyC2GraphAt hkm h1 h2).fderiv.fderiv_eq
  rcases (isLocallyC2GraphAt_iff hkm).mp h1 with ⟨_, hC2₁, _, _, _⟩
  rcases (isLocallyC2GraphAt_iff hkm).mp h2 with ⟨_, hC2₂, _, _, _⟩
  rw [graphLaplacian_eq_sum_fderiv hC2₁.contDiffAt,
    graphLaplacian_eq_sum_fderiv hC2₂.contDiffAt, hfd2]

/-- **Chart independence of the normalized mean curvature vector**: any two local $C^2$ graph
charts for `S` around `z₀` yield the same ambient normal vector at `z₀` after pulling back by
their chart rotations. -/
theorem normalizedMeanCurvature_chart_indep {k m₁ m₂ n : ℕ} (hkm₁ : k + m₁ = n + 1)
    (hkm₂ : k + m₂ = n + 1) {S : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {z₀ : EuclideanSpace ℝ (Fin (n + 1))}
    {Φ₁ Φ₂ : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))} {r₁ r₂ : ℝ}
    {φ₁ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m₁)}
    {φ₂ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m₂)}
    (h1 : IsLocallyC2GraphAt hkm₁ (Φ₁ '' ((fun x ↦ x - z₀) '' S)) r₁ φ₁)
    (h2 : IsLocallyC2GraphAt hkm₂ (Φ₂ '' ((fun x ↦ x - z₀) '' S)) r₂ φ₂) :
    Φ₁.symm (normalizedMeanCurvature (graphImmersionCodim hkm₁ φ₁) 0) =
      Φ₂.symm (normalizedMeanCurvature (graphImmersionCodim hkm₂ φ₂) 0) := by
  rcases (isLocallyC2GraphAt_iff hkm₁).mp h1 with ⟨hr₁, hC2₁, hφ₁0, hfd₁, hS₁⟩
  rcases (isLocallyC2GraphAt_iff hkm₂).mp h2 with ⟨hr₂, hC2₂, _, hfd₂, hS₂⟩
  let i₁ := graphImmersionCodim hkm₁ φ₁; let i₂ := graphImmersionCodim hkm₂ φ₂
  let Ψ := Φ₁.symm.trans Φ₂
  have hi1_0 : i₁ 0 = 0 := by simp [i₁, graphImmersionCodim_apply, hφ₁0, Prod.mk_zero_zero]
  have hdiff1 : DifferentiableAt ℝ φ₁ 0 := hC2₁.contDiffAt.differentiableAt (by norm_num)
  have hi1_diff : DifferentiableAt ℝ i₁ 0 := differentiableAt_graphImmersionCodim hkm₁ hdiff1
  have hball : ∀ᶠ x' in 𝓝 (0 : EuclideanSpace ℝ (Fin k)), i₁ x' ∈ Metric.ball 0 (min r₁ r₂) :=
    hi1_diff.continuousAt.tendsto (by rw [hi1_0]; exact Metric.ball_mem_nhds 0 (lt_min hr₁ hr₂))
  have hev_eq : ∀ᶠ x' in 𝓝 (0 : EuclideanSpace ℝ (Fin k)),
      Ψ (i₁ x') = i₂ (splitFirst hkm₂ (Ψ (i₁ x'))) := hball.mono fun x' hx' ↦ by
    rw [Metric.mem_ball, dist_zero_right, lt_min_iff] at hx'
    have hmem1 : i₁ x' ∈ (Φ₁ '' ((fun x ↦ x - z₀) '' S)) ∩ Metric.ball 0 r₁ := by
      rw [hS₁]; exact ⟨⟨x', rfl⟩, by simpa [Metric.mem_ball, dist_zero_right] using hx'.1⟩
    have hmem2 : Ψ (i₁ x') ∈ (Φ₂ '' ((fun x ↦ x - z₀) '' S)) ∩ Metric.ball 0 r₂ := by
      rw [show Φ₂ '' ((fun x ↦ x - z₀) '' S) = Ψ '' (Φ₁ '' ((fun x ↦ x - z₀) '' S)) from by
        ext w; simp [Ψ, Set.mem_image]]
      exact ⟨⟨i₁ x', hmem1.1, rfl⟩, by
        simpa [Metric.mem_ball, dist_zero_right, Ψ.norm_map] using hx'.2⟩
    rw [hS₂] at hmem2; rcases hmem2.1 with ⟨u, hu⟩
    rw [← hu]; simp [i₂, graphImmersionCodim_apply]
  have hsec_zero : ∀ v : EuclideanSpace ℝ (Fin k),
      splitSecond hkm₂ (Ψ (ambientPair hkm₁ (v, 0))) = 0 := fun v ↦ by
    let g : ℝ → EuclideanSpace ℝ (Fin (n + 1)) := fun t ↦ Ψ (i₁ (t • v))
    have hg_tend : Filter.Tendsto (fun t : ℝ ↦ t • v) (𝓝 0) (𝓝 0) := by
      have hcont : Continuous (fun t : ℝ ↦ t • v) := continuous_id.smul continuous_const
      simpa using hcont.continuousAt.tendsto (x := (0 : ℝ))
    have hev_t : ∀ᶠ t in 𝓝 (0 : ℝ), splitSecond hkm₂ (g t) = φ₂ (splitFirst hkm₂ (g t)) :=
      (hg_tend.eventually hev_eq).mono fun t ht ↦ by
        simpa [g, i₂, graphImmersionCodim_apply] using congrArg (splitSecond hkm₂) ht
    have hsmul : HasDerivAt (fun t : ℝ ↦ t • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
    have hΨi1 : HasFDerivAt (Ψ ∘ i₁) ((Ψ : _ →L[ℝ] _).comp (fderiv ℝ i₁ 0)) ((0 : ℝ) • v) := by
      simpa using Ψ.hasFDerivAt.comp 0 hi1_diff.hasFDerivAt
    have hg_deriv : HasDerivAt g (Ψ (ambientPair hkm₁ (v, 0))) 0 := by
      simpa [Function.comp_def, g, i₁, fderiv_graphImmersionCodim_apply hkm₁ hdiff1, hfd₁] using
        hΨi1.comp_hasDerivAt 0 hsmul
    have hR : HasDerivAt (fun t ↦ φ₂ (splitFirst hkm₂ (g t))) 0 0 := by
      have hφ2 : HasFDerivAt φ₂ (0 : _ →L[ℝ] _) (splitFirst hkm₂ (g 0)) := by
        rw [show splitFirst hkm₂ (g 0) = 0 from by simp [g, hi1_0], ← hfd₂]
        exact (hC2₂.contDiffAt.differentiableAt (by norm_num)).hasFDerivAt
      simpa [Function.comp_def] using
        hφ2.comp_hasDerivAt 0 ((splitFirst hkm₂).hasFDerivAt.comp_hasDerivAt 0 hg_deriv)
    exact ((splitSecond hkm₂).hasFDerivAt.comp_hasDerivAt 0 hg_deriv).unique
      (hR.congr_of_eventuallyEq hev_t)
  let Θ₀ : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) :=
    { toFun := fun v ↦ splitFirst hkm₂ (Ψ (ambientPair hkm₁ (v, 0)))
      map_add' := fun u v ↦ by rw [← map_add, ← map_add, ← map_add]; simp
      map_smul' := fun c v ↦ by rw [RingHom.id_apply, ← map_smul, ← map_smul, ← map_smul]; simp }
  have hΘ₀_norm (v) : ‖Θ₀ v‖ = ‖v‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    simpa [Θ₀, hsec_zero v, Ψ.norm_map, norm_sq_ambientPair] using
      (norm_sq_eq_split hkm₂ (Ψ (ambientPair hkm₁ (v, 0)))).symm
  have hΘ₀_inj : Injective Θ₀ := fun u v huv ↦ by
    rw [← sub_eq_zero, ← norm_eq_zero, ← hΘ₀_norm (u - v), map_sub, huv, sub_self, norm_zero]
  let Θ : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k) :=
    { LinearEquiv.ofBijective Θ₀ ⟨hΘ₀_inj, LinearMap.injective_iff_surjective.mp hΘ₀_inj⟩ with
      norm_map' := hΘ₀_norm }
  have hΘ_pair (v : EuclideanSpace ℝ (Fin k)) :
      Ψ (ambientPair hkm₁ (v, 0)) = ambientPair hkm₂ (Θ v, 0) := by
    conv_lhs => rw [← ambientPair_split hkm₂ (Ψ (ambientPair hkm₁ (v, 0))), hsec_zero v]
    rfl
  have hfirst_vert (y' : EuclideanSpace ℝ (Fin m₁)) :
      splitFirst hkm₂ (Ψ (ambientPair hkm₁ (0, y'))) = 0 := by
    let x'' := splitFirst hkm₂ (Ψ (ambientPair hkm₁ (0, y')))
    obtain ⟨w, hw⟩ := Θ.surjective x''
    have hnorm0 : ‖x''‖ ^ 2 = 0 := calc
      ‖x''‖ ^ 2 = ⟪x'', Θ w⟫ := by rw [hw, real_inner_self_eq_norm_sq]
      _ = ⟪ambientPair hkm₁ (0, y'), ambientPair hkm₁ (w, 0)⟫ := by
        rw [← add_zero ⟪x'', Θ w⟫, ← inner_zero_right (splitSecond hkm₂
          (Ψ (ambientPair hkm₁ (0, y')))), ← inner_ambientPair hkm₂, ambientPair_split,
          ← hΘ_pair w, Ψ.inner_map_map]
      _ = 0 := by rw [inner_ambientPair]; simp
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
  have hfun_ev : (Ψ ∘ i₁) =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin k))] (i₂ ∘ Θ) :=
    hev_eq.mono fun x' hx' ↦ by
      have hsplit : splitFirst hkm₂ (Ψ (i₁ x')) = Θ x' := by
        have hi_split : i₁ x' = ambientPair hkm₁ (x', 0) + ambientPair hkm₁ (0, φ₁ x') := by
          rw [show i₁ x' = ambientPair hkm₁ (x', φ₁ x') from graphImmersionCodim_apply _ _ _,
            ← map_add, Prod.mk_add_mk, add_zero, zero_add]
        rw [hi_split, map_add, map_add, hfirst_vert (φ₁ x'), add_zero]; rfl
      change Ψ (i₁ x') = i₂ (Θ x'); rwa [← hsplit]
  have hH_eq := normalizedMeanCurvature_congr_of_eventuallyEq hfun_ev
  rw [normalizedMeanCurvature_comp_linearIsometryEquiv,
    normalizedMeanCurvature_comp_domain_linearIsometryEquiv, map_zero] at hH_eq
  simpa [Ψ] using congrArg Φ₂.symm hH_eq

theorem normalizedMeanCurvature_eq_zero_of_hasVanishingMeanCurvatureAt {k m n : ℕ}
    (hkm : k + m = n + 1) {S : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {z₀ : EuclideanSpace ℝ (Fin (n + 1))}
    {Φ : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))} {r₀ : ℝ}
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)}
    (hH : HasVanishingMeanCurvatureAt k S z₀)
    (hgraph : IsLocallyC2GraphAt hkm (Φ '' ((fun x ↦ x - z₀) '' S)) r₀ φ) :
    normalizedMeanCurvature (graphImmersionCodim hkm φ) 0 = 0 := by
  rcases (hasVanishingMeanCurvatureAt_iff).mp hH with ⟨m', hkm', Φ', r₀', φ', hgraph', hH'⟩
  have hindep := normalizedMeanCurvature_chart_indep hkm hkm' hgraph hgraph'
  rw [hH', map_zero] at hindep; exact Φ.symm.injective (hindep.trans (map_zero Φ.symm).symm)

theorem graphLaplacian_eq_zero_of_hasVanishingMeanCurvatureAt {k m n : ℕ} (hkm : k + m = n + 1)
    {S : Set (EuclideanSpace ℝ (Fin (n + 1)))} {z₀ : EuclideanSpace ℝ (Fin (n + 1))}
    {Φ : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))} {r₀ : ℝ}
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)}
    (hH : HasVanishingMeanCurvatureAt k S z₀)
    (hgraph : IsLocallyC2GraphAt hkm (Φ '' ((fun x ↦ x - z₀) '' S)) r₀ φ) :
    graphLaplacian φ 0 = 0 := by
  by_cases hk : k = 0
  · subst hk; exact graphLaplacian_eq_zero_of_zero_dim φ 0
  · have hnorm0 := normalizedMeanCurvature_eq_zero_of_hasVanishingMeanCurvatureAt hkm hH hgraph
    rcases (isLocallyC2GraphAt_iff hkm).mp hgraph with ⟨_, hC2, _, hfd, _⟩
    exact (normalizedMeanCurvature_graphImmersionCodim_flat_eq_zero_iff hkm
      (Nat.pos_of_ne_zero hk) hC2.contDiffAt hfd).mp hnorm0

/-- Given any local $C^2$ graph chart for `S` around `z₀`, `HasVanishingMeanCurvatureAt k S z₀`
holds if and only if the normalized mean curvature vanishes in that chart. -/
theorem hasVanishingMeanCurvatureAt_iff_of_chart {k m n : ℕ} (hkm : k + m = n + 1)
    {S : Set (EuclideanSpace ℝ (Fin (n + 1)))} {z₀ : EuclideanSpace ℝ (Fin (n + 1))}
    {Φ : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))} {r₀ : ℝ}
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)}
    (hgraph : IsLocallyC2GraphAt hkm (Φ '' ((fun x ↦ x - z₀) '' S)) r₀ φ) :
    HasVanishingMeanCurvatureAt k S z₀ ↔
      normalizedMeanCurvature (graphImmersionCodim hkm φ) 0 = 0 :=
  ⟨fun hH ↦ normalizedMeanCurvature_eq_zero_of_hasVanishingMeanCurvatureAt hkm hH hgraph,
    fun hH ↦ hasVanishingMeanCurvatureAt_of_rigidMotion_graph hkm hgraph hH⟩

end ChartUniquenessAndIndependence

end Papers.arxiv_2501_13869
