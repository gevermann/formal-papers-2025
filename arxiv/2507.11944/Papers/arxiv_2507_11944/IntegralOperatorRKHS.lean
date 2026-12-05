module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haibo Li, Fei Lu, "Automatic reproducing
   kernel and regularization for learning convolution kernels", arXiv:2507.11944 (v1),
   https://arxiv.org/abs/2507.11944v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.LinearMap.FiniteRange
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Papers.arxiv_2507_11944.Defs
public import TauCeti.Analysis.PositiveDefinite.Kernel.Kolmogorov

import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.NhdsWithin
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank

/-!
# Integral Operator, Spectral Decomposition, and Data-Adaptive RKHS

Formalization of Lemma 1 (`thm:FSOI`) of Li and Lu (`arXiv:2507.11944`) under standard Lean
axioms: (a) `L^2_{ρ ⊗ ρ}` integrability of `autoKernel` and compactness, self-adjointness,
positivity, and spectral decomposition of `integralOp`; (b) quadratic expansion of `empiricalLoss`
via `rieszDataElement` and uniqueness of the noiseless minimizer in `identifiableSpace`;
(c) positive square root `integralOpSqrt`, data-adaptive RKHS `AutoRKHS`, its inner product
identities, its `RKHS` structure with kernel `autoKernel`, and its isometric equivalence with
`(autoKernel_posSemidef g).KolmogorovSpace`.
-/

public section

namespace Papers.arxiv_2507_11944

open MeasureTheory
open scoped BigOperators InnerProductSpace ENNReal

variable {n₀ J : ℕ} {g : Fin n₀ → Fin J → ℝ → ℝ}

private lemma ae_explorationMeasure_mem_Icc :
    ∀ᵐ s ∂explorationMeasure g, s ∈ Set.Icc (0 : ℝ) 1 := by
  rw [ae_iff]; change explorationMeasure g (Set.Icc (0 : ℝ) 1)ᶜ = 0
  rw [explorationMeasure_def, withDensity_apply _ measurableSet_Icc.compl,
    Measure.restrict_restrict measurableSet_Icc.compl, Set.compl_inter_self,
    Measure.restrict_empty, lintegral_zero_measure]

private noncomputable def featureVec (g : Fin n₀ → Fin J → ℝ → ℝ) (s : Set.Icc (0 : ℝ) 1) :
    EuclideanSpace ℝ (Fin n₀ × Fin J) :=
  WithLp.toLp 2 fun p : Fin n₀ × Fin J ↦
    (1 / Real.sqrt ((n₀ : ℝ) * (J : ℝ))) * normalizedFeature g p.1 p.2 s.1

private lemma inner_featureVec_eq (c : EuclideanSpace ℝ (Fin n₀ × Fin J)) (s : Set.Icc (0 : ℝ) 1) :
    ⟪c, featureVec g s⟫_ℝ = (1 / Real.sqrt ((n₀ : ℝ) * (J : ℝ))) *
      ∑ p : Fin n₀ × Fin J, c p * normalizedFeature g p.1 p.2 s.1 := by
  rw [PiLp.inner_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by
    simp only [RCLike.inner_apply, conj_trivial, featureVec]; ring

private lemma inner_featureVec_featureVec (s s' : Set.Icc (0 : ℝ) 1) :
    ⟪featureVec g s', featureVec g s⟫_ℝ = autoKernel g s.1 s'.1 := by
  have hsq : (1 / Real.sqrt ((n₀ : ℝ) * (J : ℝ))) * (1 / Real.sqrt ((n₀ : ℝ) * (J : ℝ))) =
      1 / ((n₀ : ℝ) * (J : ℝ)) := by rw [one_div_mul_one_div, Real.mul_self_sqrt (by positivity)]
  rw [PiLp.inner_apply, autoKernel_eq_sum_normalizedFeature, ← Fintype.sum_prod_type',
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by
    simp only [RCLike.inner_apply, conj_trivial, featureVec]; rw [mul_mul_mul_comm, hsq]

private lemma continuousOn_sum_real {ι : Type*} (u : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ u, ContinuousOn (f i) (Set.Icc (0 : ℝ) 1)) :
    ContinuousOn (fun t ↦ ∑ i ∈ u, f i t) (Set.Icc (0 : ℝ) 1) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    rw [show (fun t ↦ ∑ i ∈ insert a s, f i t) = fun t ↦ f a t + ∑ i ∈ s, f i t from
      funext fun t ↦ Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

variable [NeZero n₀] [NeZero J]

/-! ### 1. Lemma 1(a): Properties and spectral decomposition of `L_{Ḡ}` -/

/-- Uniform pointwise bound `|Ḡ(s, s')| ≤ (n₀ J Z)^2`. -/
theorem abs_autoKernel_le (hZ : 0 < normalizationConst g) (s s' : ℝ) :
    |autoKernel g s s'| ≤ ((n₀ : ℝ) * (J : ℝ) * normalizationConst g) ^ 2 := by
  have hn₀ : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n₀))
  have hJ : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne J))
  rw [autoKernel_eq_sum_normalizedFeature, ← Fintype.sum_prod_type', abs_mul,
    abs_of_pos (by positivity : 0 < 1 / ((n₀ : ℝ) * (J : ℝ)))]
  have hsum : |∑ p : Fin n₀ × Fin J,
      normalizedFeature g p.1 p.2 s * normalizedFeature g p.1 p.2 s'| ≤
      (n₀ : ℝ) * (J : ℝ) * ((n₀ : ℝ) * (J : ℝ) * normalizationConst g) ^ 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hle : ∑ p : Fin n₀ × Fin J,
        |normalizedFeature g p.1 p.2 s * normalizedFeature g p.1 p.2 s'| ≤
        ∑ _p : Fin n₀ × Fin J, ((n₀ : ℝ) * (J : ℝ) * normalizationConst g) ^ 2 :=
      Finset.sum_le_sum fun p _ ↦ by
        rw [abs_mul, sq]
        exact mul_le_mul (abs_normalizedFeature_le hZ p.1 p.2 s)
          (abs_normalizedFeature_le hZ p.1 p.2 s') (abs_nonneg _) (by positivity)
    simpa [Finset.sum_const, nsmul_eq_mul, mul_assoc] using hle
  calc
    1 / ((n₀ : ℝ) * (J : ℝ)) * _ ≤ 1 / ((n₀ : ℝ) * (J : ℝ)) *
        ((n₀ : ℝ) * (J : ℝ) * ((n₀ : ℝ) * (J : ℝ) * normalizationConst g) ^ 2) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = ((n₀ : ℝ) * (J : ℝ) * normalizationConst g) ^ 2 := by field_simp [hn₀.ne', hJ.ne']

variable (hg : IsUniformlyBounded g) (hZ : 0 < normalizationConst g)

/-- Square-integrability of `Ḡ` in `L^2_{ρ ⊗ ρ}` (Lemma 1(a)). -/
theorem autoKernel_memLp_prod (hg : IsUniformlyBounded g) (hZ : 0 < normalizationConst g) :
    MemLp (Function.uncurry (autoKernel g)) 2
      ((explorationMeasure g).prod (explorationMeasure g)) := by
  have _ : IsProbabilityMeasure (explorationMeasure g) :=
    isProbabilityMeasure_explorationMeasure hg hZ
  have hmeas : Measurable (Function.uncurry (autoKernel g)) := by
    rw [show Function.uncurry (autoKernel g) = fun p : ℝ × ℝ ↦ (1 / ((n₀ : ℝ) * (J : ℝ))) *
        ∑ k : Fin n₀, ∑ j : Fin J, normalizedFeature g k j p.1 * normalizedFeature g k j p.2 from
      funext fun ⟨s, s'⟩ ↦ autoKernel_eq_sum_normalizedFeature g s s']
    exact measurable_const.mul (Finset.measurable_sum _ fun k _ ↦ Finset.measurable_sum _ fun j _ ↦
      ((measurable_normalizedFeature hg k j).comp measurable_fst).mul
        ((measurable_normalizedFeature hg k j).comp measurable_snd))
  refine MemLp.of_bound hmeas.aestronglyMeasurable
    (((n₀ : ℝ) * (J : ℝ) * normalizationConst g) ^ 2) (ae_of_all _ fun ⟨s, s'⟩ ↦ ?_)
  simpa [Real.norm_eq_abs] using abs_autoKernel_le hZ s s'

/-- `L_{Ḡ}` has finite-dimensional range (at most `n₀ J`). -/
theorem integralOp_hasFiniteRange : (integralOp hg hZ).toLinearMap.HasFiniteRange := by
  have hle : LinearMap.range (integralOp hg hZ).toLinearMap ≤
      LinearMap.range (featureSynthesisOp hg hZ).toLinearMap := by
    rintro _ ⟨φ, rfl⟩; exact ⟨(featureSynthesisOp hg hZ).adjoint φ, by rw [integralOp_def]; rfl⟩
  exact (Submodule.fg_iff_finiteDimensional _).mpr (Submodule.finiteDimensional_of_le hle)

/-- Compactness of `L_{Ḡ}` (Lemma 1(a)). -/
theorem integralOp_isCompactOperator : IsCompactOperator (integralOp hg hZ) :=
  (integralOp_hasFiniteRange hg hZ).isCompactOperator

/-- Self-adjointness of `L_{Ḡ}` (Lemma 1(a)). -/
theorem integralOp_isSelfAdjoint : IsSelfAdjoint (integralOp hg hZ) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, integralOp_def,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]

/-- Symmetry of `L_{Ḡ}` as a linear map on `L^2_ρ`. -/
theorem integralOp_isSymmetric : (integralOp hg hZ).toLinearMap.IsSymmetric := fun φ ψ ↦ by
  change ⟪integralOp hg hZ φ, ψ⟫_ℝ = ⟪φ, integralOp hg hZ ψ⟫_ℝ
  rw [integralOp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_left]

/-- Quadratic form identity `⟨L_{Ḡ} φ, φ⟩ = (1 / (n₀ J)) ∑_{k,j} R_φ[u_k](x_j)^2`. -/
theorem integralOp_inner_eq_sum_forwardOp_sq (φ : Lp ℝ 2 (explorationMeasure g)) :
    ⟪integralOp hg hZ φ, φ⟫_ℝ = (1 / ((n₀ : ℝ) * (J : ℝ))) *
      ∑ k : Fin n₀, ∑ j : Fin J, (forwardOp g (φ : ℝ → ℝ) k j) ^ 2 := by
  have hsq : (1 / Real.sqrt ((n₀ : ℝ) * (J : ℝ))) * (1 / Real.sqrt ((n₀ : ℝ) * (J : ℝ))) =
      1 / ((n₀ : ℝ) * (J : ℝ)) := by rw [one_div_mul_one_div, Real.mul_self_sqrt (by positivity)]
  rw [integralOp_def, ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_right,
    PiLp.inner_apply, Fintype.sum_prod_type]
  simp_rw [featureSynthesisOp_adjoint_apply, RCLike.inner_apply, conj_trivial,
    ← forwardOp_eq_inner_normalizedFeatureLp hg hZ φ]
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_mul_mul_comm, hsq, sq]

/-- Positivity `⟨L_{Ḡ} φ, φ⟩ ≥ 0` (Lemma 1(a)). -/
theorem integralOp_inner_nonneg (φ : Lp ℝ 2 (explorationMeasure g)) :
    0 ≤ ⟪integralOp hg hZ φ, φ⟫_ℝ := by
  rw [integralOp_inner_eq_sum_forwardOp_sq hg hZ φ]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- `ker L_{Ḡ} = ker E*`. -/
theorem ker_integralOp_eq_ker_adjoint :
    LinearMap.ker (integralOp hg hZ).toLinearMap =
      LinearMap.ker (featureSynthesisOp hg hZ).adjoint.toLinearMap := by
  ext φ; simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  refine ⟨fun hφ ↦ inner_self_eq_zero (𝕜 := ℝ) |>.mp ?_, fun hφ ↦ ?_⟩
  · rw [ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply,
      ← integralOp_def, hφ, inner_zero_left]
  · rw [integralOp_def, ContinuousLinearMap.comp_apply, hφ, map_zero]

/-- `range E* = (ker E)ᗮ` in `ℝ^{n₀ J}`. -/
theorem range_adjoint_eq_ker_orthogonal :
    LinearMap.range (featureSynthesisOp hg hZ).adjoint.toLinearMap =
      (LinearMap.ker (featureSynthesisOp hg hZ).toLinearMap)ᗮ := by
  have horth : (LinearMap.range (featureSynthesisOp hg hZ).adjoint.toLinearMap)ᗮ =
      LinearMap.ker (featureSynthesisOp hg hZ).toLinearMap := by
    ext c; simp only [Submodule.mem_orthogonal, LinearMap.mem_range, LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe]
    exact ⟨fun hc ↦ inner_self_eq_zero (𝕜 := ℝ) |>.mp (by
        rw [← ContinuousLinearMap.adjoint_inner_left]
        exact hc _ ⟨featureSynthesisOp hg hZ c, rfl⟩),
      fun hc _ ⟨φ, hφ⟩ ↦ by rw [← hφ, ContinuousLinearMap.adjoint_inner_left, hc, inner_zero_right]⟩
  have _ : CompleteSpace (LinearMap.range (featureSynthesisOp hg hZ).adjoint.toLinearMap) :=
    (Submodule.isClosed_of_finiteDimensional _).completeSpace_coe
  rw [← horth, Submodule.orthogonal_orthogonal]

/-- `range L_{Ḡ} = range E`. -/
theorem range_integralOp_eq_range_synthesis :
    LinearMap.range (integralOp hg hZ).toLinearMap =
      LinearMap.range (featureSynthesisOp hg hZ).toLinearMap := by
  refine le_antisymm (by rintro _ ⟨φ, rfl⟩; exact ⟨(featureSynthesisOp hg hZ).adjoint φ,
    by rw [integralOp_def]; rfl⟩) ?_
  rintro _ ⟨c, rfl⟩
  let K := LinearMap.ker (featureSynthesisOp hg hZ).toLinearMap
  have _ : CompleteSpace K := (Submodule.isClosed_of_finiteDimensional K).completeSpace_coe
  have hc₁ : c - K.starProjection c ∈ Kᗮ := Submodule.sub_starProjection_mem_orthogonal c
  rw [← range_adjoint_eq_ker_orthogonal hg hZ] at hc₁
  obtain ⟨φ, hφ⟩ := hc₁
  refine ⟨φ, ?_⟩; change integralOp hg hZ φ = featureSynthesisOp hg hZ c
  have hproj : featureSynthesisOp hg hZ (K.starProjection c) = 0 :=
    Submodule.starProjection_apply_mem K c
  rw [integralOp_def, ContinuousLinearMap.comp_apply,
    show (featureSynthesisOp hg hZ).adjoint φ = c - K.starProjection c from hφ,
    map_sub, hproj, sub_zero]

/-- The identifiable subspace `H := N(L_{Ḡ})ᗮ ⊂ L^2_ρ` (Lemma 1(b)). -/
noncomputable def identifiableSpace : Submodule ℝ (Lp ℝ 2 (explorationMeasure g)) :=
  (LinearMap.ker (integralOp hg hZ).toLinearMap)ᗮ

/-- Definitional expansion of `identifiableSpace`. -/
theorem identifiableSpace_def :
    identifiableSpace hg hZ = (LinearMap.ker (integralOp hg hZ).toLinearMap)ᗮ := by rfl

/-- `H = range L_{Ḡ}`. -/
theorem identifiableSpace_eq_range :
    identifiableSpace hg hZ = LinearMap.range (integralOp hg hZ).toLinearMap := by
  have _ : FiniteDimensional ℝ (LinearMap.range (integralOp hg hZ).toLinearMap) :=
    (Submodule.fg_iff_finiteDimensional _).mp (integralOp_hasFiniteRange hg hZ)
  have hsym : ∀ a b, ⟪integralOp hg hZ a, b⟫_ℝ = ⟪a, integralOp hg hZ b⟫_ℝ :=
    integralOp_isSymmetric hg hZ
  have horth : (LinearMap.range (integralOp hg hZ).toLinearMap)ᗮ =
      LinearMap.ker (integralOp hg hZ).toLinearMap := by
    ext φ; simp only [Submodule.mem_orthogonal, LinearMap.mem_range, LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe]
    exact ⟨fun hφ ↦ inner_self_eq_zero (𝕜 := ℝ) |>.mp
        (by rw [← hsym (integralOp hg hZ φ) φ]; exact hφ _ ⟨integralOp hg hZ φ, rfl⟩),
      fun hφ _ ⟨ψ, hψ⟩ ↦ by rw [← hψ, hsym ψ φ, hφ, inner_zero_right]⟩
  have _ : CompleteSpace (LinearMap.range (integralOp hg hZ).toLinearMap) :=
    (Submodule.isClosed_of_finiteDimensional _).completeSpace_coe
  rw [identifiableSpace_def, ← horth, Submodule.orthogonal_orthogonal]

/-- `identifiableSpace` is finite-dimensional. -/
theorem finiteDimensional_identifiableSpace : FiniteDimensional ℝ (identifiableSpace hg hZ) := by
  rw [identifiableSpace_eq_range hg hZ]
  exact (Submodule.fg_iff_finiteDimensional _).mp (integralOp_hasFiniteRange hg hZ)

/-- `identifiableSpace` is closed in `L^2_ρ`. -/
theorem isClosed_identifiableSpace :
    IsClosed (identifiableSpace hg hZ : Set (Lp ℝ 2 (explorationMeasure g))) := by
  have _ := finiteDimensional_identifiableSpace hg hZ; exact Submodule.isClosed_of_finiteDimensional
    _

/-- `identifiableSpace` admits an orthogonal projection. -/
theorem hasOrthogonalProjection_identifiableSpace :
    (identifiableSpace hg hZ).HasOrthogonalProjection := by
  have _ : CompleteSpace (identifiableSpace hg hZ) :=
    (isClosed_identifiableSpace hg hZ).completeSpace_coe
  infer_instance

private noncomputable def integralOpRestrict :
    identifiableSpace hg hZ →ₗ[ℝ] identifiableSpace hg hZ :=
  (integralOp hg hZ).toLinearMap.restrict fun φ _ ↦ by
    rw [identifiableSpace_eq_range hg hZ]; exact ⟨φ, rfl⟩

private lemma integralOpRestrict_isSymmetric : (integralOpRestrict hg hZ).IsSymmetric :=
  fun u v ↦ integralOp_isSymmetric hg hZ u.1 v.1

private lemma integralOpRestrict_pos (v : identifiableSpace hg hZ) (hv : v ≠ 0) :
    0 < ⟪v, integralOpRestrict hg hZ v⟫_ℝ := by
  have hnn : 0 ≤ ⟪v, integralOpRestrict hg hZ v⟫_ℝ := by
    change 0 ≤ ⟪v.1, integralOp hg hZ v.1⟫_ℝ
    rw [real_inner_comm]; exact integralOp_inner_nonneg hg hZ v.1
  refine lt_of_le_of_ne hnn fun heq ↦ hv (Subtype.ext ?_)
  have hker : v.1 ∈ LinearMap.ker (integralOp hg hZ).toLinearMap := by
    rw [ker_integralOp_eq_ker_adjoint hg hZ]
    exact inner_self_eq_zero (𝕜 := ℝ) |>.mp (by
      change ⟪(featureSynthesisOp hg hZ).adjoint v.1, (featureSynthesisOp hg hZ).adjoint v.1⟫_ℝ = 0
      rw [ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply,
        ← integralOp_def, real_inner_comm]; exact heq.symm)
  exact inner_self_eq_zero (𝕜 := ℝ) |>.mp (v.2 _ hker)

/-- Positive orthonormal eigenbasis of `L_{Ḡ}` on `identifiableSpace`. -/
noncomputable def posEigenbasis :
    OrthonormalBasis (Fin (Module.finrank ℝ (identifiableSpace hg hZ))) ℝ
      (identifiableSpace hg hZ) :=
  let _ := finiteDimensional_identifiableSpace hg hZ
  (integralOpRestrict_isSymmetric hg hZ).eigenvectorBasis rfl

/-- Strictly positive eigenvalues of `L_{Ḡ}` on `identifiableSpace`. -/
noncomputable def posEigenvalues : Fin (Module.finrank ℝ (identifiableSpace hg hZ)) → ℝ :=
  let _ := finiteDimensional_identifiableSpace hg hZ
  (integralOpRestrict_isSymmetric hg hZ).eigenvalues rfl

/-- Every eigenvalue in `posEigenvalues` is strictly positive. -/
theorem posEigenvalues_pos (i : Fin (Module.finrank ℝ (identifiableSpace hg hZ))) :
    0 < posEigenvalues hg hZ i := by
  let _ := finiteDimensional_identifiableSpace hg hZ
  exact eigenvalue_pos_of_pos ((integralOpRestrict_isSymmetric hg hZ).hasEigenvalue_eigenvalues
    rfl i) fun v hv ↦ by simpa using integralOpRestrict_pos hg hZ v hv

/-- Eigenvalue equation `L_{Ḡ} ψ_i = λ_i ψ_i` for `posEigenbasis`. -/
theorem integralOp_posEigenbasis (i : Fin (Module.finrank ℝ (identifiableSpace hg hZ))) :
    integralOp hg hZ (posEigenbasis hg hZ i : Lp ℝ 2 (explorationMeasure g)) =
      posEigenvalues hg hZ i • (posEigenbasis hg hZ i : Lp ℝ 2 (explorationMeasure g)) := by
  let _ := finiteDimensional_identifiableSpace hg hZ
  exact congrArg Subtype.val ((integralOpRestrict_isSymmetric hg hZ).apply_eigenvectorBasis rfl i)

/-- Spectral decomposition of `L_{Ḡ}`: positive orthonormal eigenbasis spanning
`identifiableSpace` and complete Hilbert basis of eigenfunctions of `L^2_ρ` with nonnegative
eigenvalues (Lemma 1(a)). -/
theorem exists_hilbertBasis_eigenfunctions :
    (identifiableSpace hg hZ = (Submodule.span ℝ (Set.range fun i ↦
        (posEigenbasis hg hZ i : Lp ℝ 2 (explorationMeasure g)))).topologicalClosure) ∧
    ∃ (s : Set (Lp ℝ 2 (explorationMeasure g)))
      (b : HilbertBasis s ℝ (Lp ℝ 2 (explorationMeasure g))) (μ : s → ℝ),
      (∀ x, 0 ≤ μ x) ∧ ∀ x, integralOp hg hZ (b x) = μ x • b x := by
  constructor
  · have hspan : Submodule.span ℝ (Set.range fun i ↦
        (posEigenbasis hg hZ i : Lp ℝ 2 (explorationMeasure g))) = identifiableSpace hg hZ := by
      refine le_antisymm (Submodule.span_le.mpr ?_) fun φ hφ ↦ ?_
      · rintro _ ⟨i, rfl⟩; exact (posEigenbasis hg hZ i).2
      · have hval := congrArg Subtype.val ((posEigenbasis hg hZ).sum_repr ⟨φ, hφ⟩)
        rw [show φ = ∑ i, (posEigenbasis hg hZ).repr ⟨φ, hφ⟩ i •
            (posEigenbasis hg hZ i : Lp ℝ 2 (explorationMeasure g)) by simpa using hval.symm]
        exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    rw [hspan, (isClosed_identifiableSpace hg hZ).submodule_topologicalClosure_eq]
  · obtain ⟨s, b, μ, hb, hev⟩ := ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector
      (integralOp_isCompactOperator hg hZ) (integralOp_isSymmetric hg hZ)
    exact ⟨s, b, μ, fun x ↦ eigenvalue_nonneg_of_nonneg
        (Module.End.hasEigenvalue_of_hasEigenvector (hev x)) fun φ ↦ by
          simpa [real_inner_comm] using integralOp_inner_nonneg hg hZ φ,
      fun x ↦ by simpa [hb] using Module.End.HasEigenvector.apply_eq_smul (hev x)⟩

/-! ### 2. Lemma 1(b): Quadratic loss decomposition and noiseless unique minimizer -/

/-- Riesz data element `φ^D = (1 / (n₀ J)) ∑_{k,j} f_k(x_j) g̃_{kj} ∈ L^2_ρ` (Lemma 1(b)). -/
noncomputable def rieszDataElement (f : Fin n₀ → Fin J → ℝ) : Lp ℝ 2 (explorationMeasure g) :=
  (1 / ((n₀ : ℝ) * (J : ℝ))) •
    ∑ k : Fin n₀, ∑ j : Fin J, f k j • normalizedFeatureLp hg hZ k j

/-- Definitional expansion of `rieszDataElement`. -/
theorem rieszDataElement_def (f : Fin n₀ → Fin J → ℝ) :
    rieszDataElement hg hZ f = (1 / ((n₀ : ℝ) * (J : ℝ))) •
      ∑ k : Fin n₀, ∑ j : Fin J, f k j • normalizedFeatureLp hg hZ k j := by rfl

/-- Riesz inner product identity `⟨φ^D, φ⟩ = (1 / (n₀ J)) ∑_{k,j} R_φ[u_k](x_j) f_k(x_j)`. -/
theorem inner_rieszDataElement (f : Fin n₀ → Fin J → ℝ) (φ : Lp ℝ 2 (explorationMeasure g)) :
    ⟪rieszDataElement hg hZ f, φ⟫_ℝ = (1 / ((n₀ : ℝ) * (J : ℝ))) *
      ∑ k : Fin n₀, ∑ j : Fin J, forwardOp g (φ : ℝ → ℝ) k j * f k j := by
  rw [rieszDataElement_def, real_inner_smul_left, sum_inner]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [sum_inner]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [real_inner_smul_left, real_inner_comm, forwardOp_eq_inner_normalizedFeatureLp hg hZ φ k j,
      mul_comm]

/-- Quadratic decomposition of the empirical loss (eq. (6), Lemma 1(b)). -/
theorem empiricalLoss_eq_quadratic (f : Fin n₀ → Fin J → ℝ) (φ : Lp ℝ 2 (explorationMeasure g)) :
    empiricalLoss g f (φ : ℝ → ℝ) = ⟪integralOp hg hZ φ, φ⟫_ℝ -
      2 * ⟪rieszDataElement hg hZ f, φ⟫_ℝ +
        (1 / ((n₀ : ℝ) * (J : ℝ))) * ∑ k : Fin n₀, ∑ j : Fin J, (f k j) ^ 2 := by
  rw [empiricalLoss_def, integralOp_inner_eq_sum_forwardOp_sq hg hZ φ,
    inner_rieszDataElement hg hZ f φ]
  have hsub : ∀ k j, (forwardOp g (φ : ℝ → ℝ) k j - f k j) ^ 2 =
      (forwardOp g (φ : ℝ → ℝ) k j) ^ 2 - 2 * (forwardOp g (φ : ℝ → ℝ) k j * f k j) +
        (f k j) ^ 2 := fun _ _ ↦ by ring
  simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring

/-- In the noiseless regime `f_{kj} = R_{φ_*}[u_k](x_j)`, we have `φ^D = L_{Ḡ} φ_*`. -/
theorem rieszDataElement_noiseless {f : Fin n₀ → Fin J → ℝ}
    {φ_star : Lp ℝ 2 (explorationMeasure g)}
    (hf : ∀ k j, f k j = forwardOp g (φ_star : ℝ → ℝ) k j) :
    rieszDataElement hg hZ f = integralOp hg hZ φ_star := by
  rw [rieszDataElement_def, integralOp_apply, Fintype.sum_prod_type]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [hf k j, forwardOp_eq_inner_normalizedFeatureLp hg hZ φ_star k j]

/-- `L_{Ḡ} (P_H φ) = L_{Ḡ} φ` for the orthogonal projection `P_H` onto `identifiableSpace`. -/
theorem integralOp_starProjection_identifiableSpace (φ : Lp ℝ 2 (explorationMeasure g)) :
    let _ := hasOrthogonalProjection_identifiableSpace hg hZ
    integralOp hg hZ ((identifiableSpace hg hZ).starProjection φ) = integralOp hg hZ φ := by
  let _ := hasOrthogonalProjection_identifiableSpace hg hZ
  have hker_cl : IsClosed (LinearMap.ker (integralOp hg hZ).toLinearMap :
      Set (Lp ℝ 2 (explorationMeasure g))) :=
    isClosed_eq (integralOp hg hZ).continuous continuous_const
  have _ : CompleteSpace (LinearMap.ker (integralOp hg hZ).toLinearMap) := hker_cl.completeSpace_coe
  have hsub : φ - (identifiableSpace hg hZ).starProjection φ ∈
      ((LinearMap.ker (integralOp hg hZ).toLinearMap)ᗮ)ᗮ :=
    Submodule.sub_starProjection_mem_orthogonal φ
  rw [Submodule.orthogonal_orthogonal] at hsub
  have h0 : integralOp hg hZ (φ - (identifiableSpace hg hZ).starProjection φ) = 0 := hsub
  rw [map_sub, sub_eq_zero] at h0; exact h0.symm

/-- Existence and uniqueness of the noiseless minimizer `φ̂ = P_H(φ_*)` in `identifiableSpace`
(Lemma 1(b)). -/
theorem existsUnique_minimizer_identifiableSpace_noiseless {f : Fin n₀ → Fin J → ℝ}
    {φ_star : Lp ℝ 2 (explorationMeasure g)}
    (hf : ∀ k j, f k j = forwardOp g (φ_star : ℝ → ℝ) k j) :
    let _ := hasOrthogonalProjection_identifiableSpace hg hZ
    let φ_hat := (identifiableSpace hg hZ).starProjection φ_star
    φ_hat ∈ identifiableSpace hg hZ ∧
      integralOp hg hZ φ_hat = rieszDataElement hg hZ f ∧
      (∀ φ ∈ identifiableSpace hg hZ,
        empiricalLoss g f (φ_hat : ℝ → ℝ) ≤ empiricalLoss g f (φ : ℝ → ℝ)) ∧
      (∀ φ ∈ identifiableSpace hg hZ,
        (∀ ψ ∈ identifiableSpace hg hZ,
          empiricalLoss g f (φ : ℝ → ℝ) ≤ empiricalLoss g f (ψ : ℝ → ℝ)) → φ = φ_hat) := by
  let _ := hasOrthogonalProjection_identifiableSpace hg hZ
  let φ_hat := (identifiableSpace hg hZ).starProjection φ_star
  have hmem := Submodule.starProjection_apply_mem (identifiableSpace hg hZ) φ_star
  have hLhat : integralOp hg hZ φ_hat = rieszDataElement hg hZ f := by
    rw [rieszDataElement_noiseless hg hZ hf]
    exact integralOp_starProjection_identifiableSpace hg hZ φ_star
  have hdiff : ∀ φ : Lp ℝ 2 (explorationMeasure g),
      empiricalLoss g f (φ : ℝ → ℝ) - empiricalLoss g f (φ_hat : ℝ → ℝ) =
        ⟪integralOp hg hZ (φ - φ_hat), φ - φ_hat⟫_ℝ := fun φ ↦ by
    rw [empiricalLoss_eq_quadratic hg hZ f φ, empiricalLoss_eq_quadratic hg hZ f φ_hat, ← hLhat]
    have hsymm : ⟪integralOp hg hZ φ, φ_hat⟫_ℝ = ⟪integralOp hg hZ φ_hat, φ⟫_ℝ := by
      have h : ⟪integralOp hg hZ φ, φ_hat⟫_ℝ = ⟪φ, integralOp hg hZ φ_hat⟫_ℝ :=
        integralOp_isSymmetric hg hZ φ φ_hat
      rw [h, real_inner_comm]
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hsymm]; ring
  refine ⟨hmem, hLhat, fun φ _ ↦ by linarith [hdiff φ, integralOp_inner_nonneg hg hZ (φ - φ_hat)],
    fun φ hφ hmin ↦ ?_⟩
  have h0 : ⟪integralOp hg hZ (φ - φ_hat), φ - φ_hat⟫_ℝ = 0 := by
    linarith [hdiff φ, hmin φ_hat hmem, integralOp_inner_nonneg hg hZ (φ - φ_hat)]
  have hker : φ - φ_hat ∈ LinearMap.ker (integralOp hg hZ).toLinearMap := by
    rw [ker_integralOp_eq_ker_adjoint hg hZ]
    exact inner_self_eq_zero (𝕜 := ℝ) |>.mp (by
      change ⟪(featureSynthesisOp hg hZ).adjoint (φ - φ_hat),
        (featureSynthesisOp hg hZ).adjoint (φ - φ_hat)⟫_ℝ = 0
      rw [ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply,
        ← integralOp_def]; exact h0)
  exact sub_eq_zero.mp (inner_self_eq_zero (𝕜 := ℝ) |>.mp
    (((identifiableSpace hg hZ).sub_mem hφ hmem) _ hker))

/-! ### 3. Lemma 1(c): Square root `L_{Ḡ}^{1/2}` and data-adaptive RKHS `H_{Ḡ}` -/

/-- Positive self-adjoint square root `L_{Ḡ}^{1/2} : L^2_ρ →L[ℝ] L^2_ρ`. -/
noncomputable def integralOpSqrt :
    Lp ℝ 2 (explorationMeasure g) →L[ℝ] Lp ℝ 2 (explorationMeasure g) :=
  ∑ i : Fin (Module.finrank ℝ (identifiableSpace hg hZ)), Real.sqrt (posEigenvalues hg hZ i) •
    InnerProductSpace.rankOne ℝ (posEigenbasis hg hZ i : Lp ℝ 2 (explorationMeasure g))
      (posEigenbasis hg hZ i : Lp ℝ 2 (explorationMeasure g))

/-- Evaluation of `integralOpSqrt`. -/
theorem integralOpSqrt_apply (φ : Lp ℝ 2 (explorationMeasure g)) :
    integralOpSqrt hg hZ φ = ∑ i : Fin (Module.finrank ℝ (identifiableSpace hg hZ)),
      (Real.sqrt (posEigenvalues hg hZ i) *
        ⟪(posEigenbasis hg hZ i : Lp ℝ 2 (explorationMeasure g)), φ⟫_ℝ) •
        (posEigenbasis hg hZ i : Lp ℝ 2 (explorationMeasure g)) := by
  simp [integralOpSqrt, InnerProductSpace.rankOne_apply, smul_smul]

/-- Self-adjointness of `L_{Ḡ}^{1/2}`. -/
theorem integralOpSqrt_isSelfAdjoint : IsSelfAdjoint (integralOpSqrt hg hZ) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, integralOpSqrt, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smulₛₗ, starRingEnd_apply, star_trivial]; congr 1
  refine ContinuousLinearMap.ext fun x ↦ ext_inner_left ℝ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, InnerProductSpace.rankOne_apply,
    InnerProductSpace.rankOne_apply, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm x, real_inner_comm y, mul_comm]

/-- Positivity `⟨L_{Ḡ}^{1/2} φ, φ⟩ ≥ 0`. -/
theorem integralOpSqrt_inner_nonneg (φ : Lp ℝ 2 (explorationMeasure g)) :
    0 ≤ ⟪integralOpSqrt hg hZ φ, φ⟫_ℝ := by
  rw [integralOpSqrt_apply, sum_inner]
  exact Finset.sum_nonneg fun i _ ↦ by
    rw [real_inner_smul_left, mul_assoc]; exact mul_nonneg (Real.sqrt_nonneg _) (mul_self_nonneg _)

private lemma inner_posEigenbasis_sum (c : Fin (Module.finrank ℝ (identifiableSpace hg hZ)) → ℝ)
    (i : Fin (Module.finrank ℝ (identifiableSpace hg hZ))) :
    ⟪(posEigenbasis hg hZ i : Lp ℝ 2 (explorationMeasure g)),
      ∑ j, c j • (posEigenbasis hg hZ j : Lp ℝ 2 (explorationMeasure g))⟫_ℝ = c i := by
  have horth : ∀ j, ⟪(posEigenbasis hg hZ i : Lp ℝ 2 (explorationMeasure g)),
      (posEigenbasis hg hZ j : Lp ℝ 2 (explorationMeasure g))⟫_ℝ = if i = j then 1 else 0 :=
    fun j ↦ orthonormal_iff_ite.mp (posEigenbasis hg hZ).orthonormal i j
  rw [inner_sum, Finset.sum_eq_single i]
  · rw [real_inner_smul_right, horth i, ite_eq_left_iff.mpr (by tauto), mul_one]
  · intro j _ hji
    rw [real_inner_smul_right, horth j, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hji, mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Square root identity `L_{Ḡ}^{1/2} ∘ L_{Ḡ}^{1/2} = L_{Ḡ}`. -/
theorem integralOpSqrt_comp_self :
    (integralOpSqrt hg hZ).comp (integralOpSqrt hg hZ) = integralOp hg hZ := by
  let _ := hasOrthogonalProjection_identifiableSpace hg hZ
  refine ContinuousLinearMap.ext fun φ ↦ ?_
  rw [ContinuousLinearMap.comp_apply, integralOpSqrt_apply]
  have hinner : ∀ i, ⟪(posEigenbasis hg hZ i : Lp ℝ 2 (explorationMeasure g)),
      integralOpSqrt hg hZ φ⟫_ℝ = Real.sqrt (posEigenvalues hg hZ i) *
        ⟪(posEigenbasis hg hZ i : Lp ℝ 2 (explorationMeasure g)), φ⟫_ℝ := fun i ↦ by
    rw [integralOpSqrt_apply]; exact inner_posEigenbasis_sum hg hZ _ i
  simp_rw [hinner, ← mul_assoc, Real.mul_self_sqrt (posEigenvalues_pos hg hZ _).le]
  let Pφ : identifiableSpace hg hZ :=
    ⟨(identifiableSpace hg hZ).starProjection φ,
      Submodule.starProjection_apply_mem (identifiableSpace hg hZ) φ⟩
  have hPφ_eq : (Pφ : Lp ℝ 2 (explorationMeasure g)) =
      ∑ i, ⟪(posEigenbasis hg hZ i : Lp ℝ 2 (explorationMeasure g)), φ⟫_ℝ •
        (posEigenbasis hg hZ i : Lp ℝ 2 (explorationMeasure g)) := by
    rw [← congrArg Subtype.val ((posEigenbasis hg hZ).sum_repr Pφ), Submodule.coe_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [SetLike.val_smul, OrthonormalBasis.repr_apply_apply]; congr 1
    have horth : ⟪(posEigenbasis hg hZ i : Lp ℝ 2 (explorationMeasure g)),
        φ - (identifiableSpace hg hZ).starProjection φ⟫_ℝ = 0 :=
      Submodule.sub_starProjection_mem_orthogonal (K := identifiableSpace hg hZ) φ _
        (posEigenbasis hg hZ i).2
    rw [inner_sub_right, sub_eq_zero] at horth; exact horth.symm
  rw [← integralOp_starProjection_identifiableSpace hg hZ φ]
  change _ = integralOp hg hZ (Pφ : Lp ℝ 2 (explorationMeasure g))
  rw [hPφ_eq, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [map_smul, integralOp_posEigenbasis hg hZ i, smul_smul, mul_comm]

/-- `range L_{Ḡ}^{1/2} = identifiableSpace`. -/
theorem range_integralOpSqrt :
    LinearMap.range (integralOpSqrt hg hZ).toLinearMap = identifiableSpace hg hZ := by
  refine le_antisymm ?_ fun φ hφ ↦ ?_
  · rintro _ ⟨φ, rfl⟩; change integralOpSqrt hg hZ φ ∈ identifiableSpace hg hZ
    rw [integralOpSqrt_apply]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (posEigenbasis hg hZ i).2
  · let w : Lp ℝ 2 (explorationMeasure g) :=
      ∑ i, ((posEigenbasis hg hZ).repr ⟨φ, hφ⟩ i / Real.sqrt (posEigenvalues hg hZ i)) •
        (posEigenbasis hg hZ i : Lp ℝ 2 (explorationMeasure g))
    refine ⟨w, ?_⟩; change integralOpSqrt hg hZ w = φ; rw [integralOpSqrt_apply]
    have hcoeff : ∀ i, Real.sqrt (posEigenvalues hg hZ i) *
        ⟪(posEigenbasis hg hZ i : Lp ℝ 2 (explorationMeasure g)), w⟫_ℝ =
        (posEigenbasis hg hZ).repr ⟨φ, hφ⟩ i := fun i ↦ by
      rw [inner_posEigenbasis_sum hg hZ _ i]
      exact mul_div_cancel₀ _ (Real.sqrt_pos.mpr (posEigenvalues_pos hg hZ i)).ne'
    simp_rw [hcoeff]; simpa using congrArg Subtype.val ((posEigenbasis hg hZ).sum_repr ⟨φ, hφ⟩)

/-- Data-adaptive reproducing kernel Hilbert space `H_{Ḡ} = L_{Ḡ}^{1/2}(L^2_ρ)` parameterized
isometrically by coordinates in `(ker E)ᗮ ⊆ ℝ^{n₀ J}`. -/
structure AutoRKHS where
  /-- Coordinate in `(ker E)ᗮ` uniquely identifying the element of `H_{Ḡ}`. -/
  coord : ↥((LinearMap.ker (featureSynthesisOp hg hZ).toLinearMap)ᗮ)

namespace AutoRKHS

variable {hg : IsUniformlyBounded g} {hZ : 0 < normalizationConst g}

@[ext] theorem ext {φ ψ : AutoRKHS hg hZ} (h : φ.coord = ψ.coord) : φ = ψ := by
  cases φ; cases ψ; congr

noncomputable instance instAddCommGroup : AddCommGroup (AutoRKHS hg hZ) where
  zero := ⟨0⟩
  add φ ψ := ⟨φ.coord + ψ.coord⟩
  neg φ := ⟨-φ.coord⟩
  sub φ ψ := ⟨φ.coord - ψ.coord⟩
  nsmul n φ := ⟨n • φ.coord⟩
  zsmul n φ := ⟨n • φ.coord⟩
  add_assoc a b c := ext (add_assoc a.coord b.coord c.coord)
  zero_add a := ext (zero_add a.coord)
  add_zero a := ext (add_zero a.coord)
  nsmul_zero a := ext (zero_nsmul a.coord)
  nsmul_succ n a := ext (succ_nsmul a.coord n)
  zsmul_zero' a := ext (zero_zsmul a.coord)
  zsmul_succ' n a := ext (SubNegMonoid.zsmul_succ' n a.coord)
  zsmul_neg' n a := ext (SubNegMonoid.zsmul_neg' n a.coord)
  neg_add_cancel a := ext (neg_add_cancel a.coord)
  add_comm a b := ext (add_comm a.coord b.coord)
  sub_eq_add_neg a b := ext (sub_eq_add_neg a.coord b.coord)

noncomputable instance instModule : Module ℝ (AutoRKHS hg hZ) where
  smul r φ := ⟨r • φ.coord⟩
  one_smul a := ext (one_smul ℝ a.coord)
  mul_smul r s a := ext (mul_smul r s a.coord)
  smul_zero r := ext (smul_zero r)
  smul_add r a b := ext (smul_add r a.coord b.coord)
  add_smul r s a := ext (add_smul r s a.coord)
  zero_smul a := ext (zero_smul ℝ a.coord)

noncomputable instance instInner : Inner ℝ (AutoRKHS hg hZ) := ⟨fun φ ψ ↦ ⟪φ.coord, ψ.coord⟫_ℝ⟩

noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (AutoRKHS hg hZ) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun φ ↦ ‖φ.coord‖, map_zero' := norm_zero
      add_le' := fun a b ↦ norm_add_le a.coord b.coord, neg' := fun a ↦ norm_neg a.coord
      eq_zero_of_map_eq_zero' := fun _ h ↦ ext (norm_eq_zero.mp h) }

noncomputable instance instInnerProductSpace : InnerProductSpace ℝ (AutoRKHS hg hZ) where
  norm_smul_le r a := norm_smul_le r a.coord
  norm_sq_eq_re_inner a := norm_sq_eq_re_inner a.coord
  conj_inner_symm a b := InnerProductSpace.conj_inner_symm a.coord b.coord
  add_left a b c := inner_add_left a.coord b.coord c.coord
  smul_left a b r := inner_smul_left a.coord b.coord r

@[simp] theorem coord_zero : (0 : AutoRKHS hg hZ).coord = 0 := rfl
@[simp] theorem coord_add (φ ψ : AutoRKHS hg hZ) : (φ + ψ).coord = φ.coord + ψ.coord := rfl
@[simp] theorem coord_neg (φ : AutoRKHS hg hZ) : (-φ).coord = -φ.coord := rfl
@[simp] theorem coord_sub (φ ψ : AutoRKHS hg hZ) : (φ - ψ).coord = φ.coord - ψ.coord := rfl
@[simp] theorem coord_smul (r : ℝ) (φ : AutoRKHS hg hZ) : (r • φ).coord = r • φ.coord := rfl
@[simp] theorem norm_eq (φ : AutoRKHS hg hZ) : ‖φ‖ = ‖φ.coord‖ := rfl
@[simp] theorem inner_eq (φ ψ : AutoRKHS hg hZ) : ⟪φ, ψ⟫_ℝ = ⟪φ.coord, ψ.coord⟫_ℝ := rfl

end AutoRKHS

/-- Linear isometric equivalence `AutoRKHS ≃ₗᵢ[ℝ] (ker E)ᗮ`. -/
noncomputable def autoRKHSEquiv :
    AutoRKHS hg hZ ≃ₗᵢ[ℝ] ↥((LinearMap.ker (featureSynthesisOp hg hZ).toLinearMap)ᗮ) where
  toFun φ := φ.coord
  invFun c := ⟨c⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

noncomputable instance AutoRKHS.instCompleteSpace {hg : IsUniformlyBounded g}
    {hZ : 0 < normalizationConst g} : CompleteSpace (AutoRKHS hg hZ) := by
  have _ : CompleteSpace ↥((LinearMap.ker (featureSynthesisOp hg hZ).toLinearMap)ᗮ) :=
    (Submodule.isClosed_of_finiteDimensional _).completeSpace_coe
  exact (autoRKHSEquiv hg hZ).toIsometryEquiv.completeSpace_iff.mpr inferInstance

/-- Continuous linear inclusion `H_{Ḡ} →L[ℝ] L^2_ρ` given by `φ ↦ E(φ.coord)`. -/
noncomputable def AutoRKHS.toLp : AutoRKHS hg hZ →L[ℝ] Lp ℝ 2 (explorationMeasure g) :=
  (featureSynthesisOp hg hZ).comp
    (((LinearMap.ker (featureSynthesisOp hg hZ).toLinearMap)ᗮ).subtypeL.comp
      (autoRKHSEquiv hg hZ).toContinuousLinearEquiv.toContinuousLinearMap)

/-- Evaluation of `AutoRKHS.toLp`. -/
@[simp] theorem AutoRKHS.toLp_apply (φ : AutoRKHS hg hZ) :
    AutoRKHS.toLp hg hZ φ = featureSynthesisOp hg hZ φ.coord.1 := by rfl

/-- `AutoRKHS.toLp` is injective. -/
theorem toLp_injective : Function.Injective (AutoRKHS.toLp hg hZ) := fun φ ψ h ↦ by
  have hker : φ.coord.1 - ψ.coord.1 ∈ LinearMap.ker (featureSynthesisOp hg hZ).toLinearMap := by
    change featureSynthesisOp hg hZ (φ.coord.1 - ψ.coord.1) = 0; rw [map_sub, sub_eq_zero]; exact h
  exact AutoRKHS.ext (Subtype.ext (sub_eq_zero.mp (inner_self_eq_zero (𝕜 := ℝ) |>.mp
    ((Submodule.sub_mem _ φ.coord.2 ψ.coord.2) _ hker))))

/-- `range (AutoRKHS.toLp) = range (L_{Ḡ}^{1/2}) = identifiableSpace` (Lemma 1(c)). -/
theorem range_toLp_eq_range_integralOpSqrt :
    LinearMap.range (AutoRKHS.toLp hg hZ).toLinearMap =
      LinearMap.range (integralOpSqrt hg hZ).toLinearMap := by
  rw [range_integralOpSqrt hg hZ, identifiableSpace_eq_range hg hZ,
    range_integralOp_eq_range_synthesis hg hZ]
  refine le_antisymm (by rintro _ ⟨φ, rfl⟩; exact ⟨φ.coord.1, rfl⟩) ?_
  rintro _ ⟨c, rfl⟩
  let K := LinearMap.ker (featureSynthesisOp hg hZ).toLinearMap
  have _ : CompleteSpace K := (Submodule.isClosed_of_finiteDimensional K).completeSpace_coe
  refine ⟨⟨⟨c - K.starProjection c, Submodule.sub_starProjection_mem_orthogonal c⟩⟩, ?_⟩
  change featureSynthesisOp hg hZ (c - K.starProjection c) = featureSynthesisOp hg hZ c
  have hproj : featureSynthesisOp hg hZ (K.starProjection c) = 0 :=
    Submodule.starProjection_apply_mem K c
  rw [map_sub, hproj, sub_zero]

/-- The `L^2_ρ`-closure of `H_{Ḡ}` equals `identifiableSpace` (Lemma 1(c)). -/
theorem closure_range_toLp_eq_identifiableSpace :
    (LinearMap.range (AutoRKHS.toLp hg hZ).toLinearMap).topologicalClosure =
      identifiableSpace hg hZ := by
  rw [range_toLp_eq_range_integralOpSqrt hg hZ, range_integralOpSqrt hg hZ]
  exact (isClosed_identifiableSpace hg hZ).submodule_topologicalClosure_eq

/-- Characterization of the `H_{Ḡ}` inner product via `L_{Ḡ}^{-1/2}` (Lemma 1(c)). -/
theorem inner_autoRKHS_eq_sqrtInv (φ ψ : AutoRKHS hg hZ)
    {u v : Lp ℝ 2 (explorationMeasure g)}
    (hu_mem : u ∈ identifiableSpace hg hZ) (hv_mem : v ∈ identifiableSpace hg hZ)
    (hu : integralOpSqrt hg hZ u = AutoRKHS.toLp hg hZ φ)
    (hv : integralOpSqrt hg hZ v = AutoRKHS.toLp hg hZ ψ) :
    ⟪φ, ψ⟫_ℝ = ⟪u, v⟫_ℝ := by
  have hpre : ∀ {w : Lp ℝ 2 (explorationMeasure g)} {ξ : AutoRKHS hg hZ},
      w ∈ identifiableSpace hg hZ → integralOpSqrt hg hZ w = AutoRKHS.toLp hg hZ ξ →
      ∃ x, (featureSynthesisOp hg hZ).adjoint x = ξ.coord.1 ∧ w = integralOpSqrt hg hZ x := by
    intro w ξ hw_mem hw
    obtain ⟨x, hx⟩ :
        ξ.coord.1 ∈ LinearMap.range (featureSynthesisOp hg hZ).adjoint.toLinearMap := by
      rw [range_adjoint_eq_ker_orthogonal hg hZ]; exact ξ.coord.2
    have hx' : (featureSynthesisOp hg hZ).adjoint x = ξ.coord.1 := hx
    refine ⟨x, hx', sub_eq_zero.mp (inner_self_eq_zero (𝕜 := ℝ) |>.mp ?_)⟩
    have h0 : integralOp hg hZ (w - integralOpSqrt hg hZ x) = 0 := by
      rw [← integralOpSqrt_comp_self hg hZ, ContinuousLinearMap.comp_apply, map_sub, hw,
        ← ContinuousLinearMap.comp_apply, integralOpSqrt_comp_self hg hZ, AutoRKHS.toLp_apply,
        integralOp_def, ContinuousLinearMap.comp_apply, hx', sub_self, map_zero]
    have hx_mem : integralOpSqrt hg hZ x ∈ identifiableSpace hg hZ := by
      rw [← range_integralOpSqrt hg hZ]; exact ⟨x, rfl⟩
    exact ((identifiableSpace hg hZ).sub_mem hw_mem hx_mem) _ h0
  obtain ⟨x, hx, hu_eq⟩ := hpre hu_mem hu
  obtain ⟨y, hy, hv_eq⟩ := hpre hv_mem hv
  have hsa : (integralOpSqrt hg hZ).adjoint = integralOpSqrt hg hZ := by
    simpa [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint] using
      integralOpSqrt_isSelfAdjoint hg hZ
  calc
    ⟪φ, ψ⟫_ℝ = ⟪(featureSynthesisOp hg hZ).adjoint x, (featureSynthesisOp hg hZ).adjoint y⟫_ℝ := by
          change ⟪φ.coord.1, ψ.coord.1⟫_ℝ = _; rw [← hx, ← hy]
    _ = ⟪integralOp hg hZ x, y⟫_ℝ := by
          rw [ContinuousLinearMap.adjoint_inner_right, integralOp_def,
            ContinuousLinearMap.comp_apply]
    _ = ⟪integralOpSqrt hg hZ x, integralOpSqrt hg hZ y⟫_ℝ := by
          rw [← integralOpSqrt_comp_self hg hZ, ContinuousLinearMap.comp_apply, ← hsa,
            ContinuousLinearMap.adjoint_inner_right, hsa]
    _ = ⟪u, v⟫_ℝ := by rw [← hu_eq, ← hv_eq]

/-- Lift `L_{Ḡ} ψ` into `AutoRKHS` via its coordinate `E* ψ ∈ (ker E)ᗮ`. -/
noncomputable def ofIntegralOp (ψ : Lp ℝ 2 (explorationMeasure g)) : AutoRKHS hg hZ :=
  ⟨⟨(featureSynthesisOp hg hZ).adjoint ψ, by
    rw [← range_adjoint_eq_ker_orthogonal hg hZ]; exact ⟨ψ, rfl⟩⟩⟩

/-- `toLp (ofIntegralOp ψ) = L_{Ḡ} ψ`. -/
theorem toLp_ofIntegralOp (ψ : Lp ℝ 2 (explorationMeasure g)) :
    AutoRKHS.toLp hg hZ (ofIntegralOp hg hZ ψ) = integralOp hg hZ ψ := by
  rw [AutoRKHS.toLp_apply, integralOp_def, ContinuousLinearMap.comp_apply]; rfl

/-- Key RKHS-operator duality `⟨φ, L_{Ḡ} ψ⟩_{H_{Ḡ}} = ⟨φ, ψ⟩_{L^2_ρ}` (Lemma 1(c)). -/
theorem inner_autoRKHS_ofIntegralOp (φ : AutoRKHS hg hZ) (ψ : Lp ℝ 2 (explorationMeasure g)) :
    ⟪φ, ofIntegralOp hg hZ ψ⟫_ℝ = ⟪AutoRKHS.toLp hg hZ φ, ψ⟫_ℝ :=
  ContinuousLinearMap.adjoint_inner_right (featureSynthesisOp hg hZ) φ.coord.1 ψ

/-- Pointwise evaluation `φ(s) = (n₀ J)^{-1/2} ∑_{k,j} c_{kj} g̃_{kj}(s)` on `S = [0, 1]`. -/
noncomputable def evalPt (φ : AutoRKHS hg hZ) (s : Set.Icc (0 : ℝ) 1) : ℝ :=
  (1 / Real.sqrt ((n₀ : ℝ) * (J : ℝ))) *
    ∑ p : Fin n₀ × Fin J, φ.coord.1 p * normalizedFeature g p.1 p.2 s.1

/-- Definitional expansion of `evalPt`. -/
theorem evalPt_def (φ : AutoRKHS hg hZ) (s : Set.Icc (0 : ℝ) 1) :
    evalPt hg hZ φ s = (1 / Real.sqrt ((n₀ : ℝ) * (J : ℝ))) *
      ∑ p : Fin n₀ × Fin J, φ.coord.1 p * normalizedFeature g p.1 p.2 s.1 := by rfl

private lemma featureSynthesisOp_coeFn_ae (c : EuclideanSpace ℝ (Fin n₀ × Fin J)) :
    (featureSynthesisOp hg hZ c : ℝ → ℝ) =ᵐ[explorationMeasure g]
      fun s ↦ (1 / Real.sqrt ((n₀ : ℝ) * (J : ℝ))) *
        ∑ p : Fin n₀ × Fin J, c p * normalizedFeature g p.1 p.2 s := by
  rw [featureSynthesisOp_apply]
  have h2 : ∀ (t : Finset (Fin n₀ × Fin J)),
      ((∑ p ∈ t, c p • normalizedFeatureLp hg hZ p.1 p.2 :
          Lp ℝ 2 (explorationMeasure g)) : ℝ → ℝ) =ᵐ[explorationMeasure g]
        fun s ↦ ∑ p ∈ t, c p * normalizedFeature g p.1 p.2 s := fun t ↦ by
    classical
    induction t using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      filter_upwards [Lp.coeFn_zero ℝ 2 (explorationMeasure g)] with s hs; simpa using hs
    | insert a u ha ih =>
      rw [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (c a • normalizedFeatureLp hg hZ a.1 a.2)
          (∑ p ∈ u, c p • normalizedFeatureLp hg hZ p.1 p.2),
        Lp.coeFn_smul (c a) (normalizedFeatureLp hg hZ a.1 a.2),
        normalizedFeatureLp_coeFn_ae hg hZ a.1 a.2, ih] with s hsadd hssmul hsfeat hsih
      rw [hsadd, Pi.add_apply, hssmul, Pi.smul_apply, smul_eq_mul, hsfeat, hsih,
        Finset.sum_insert ha]
  filter_upwards [Lp.coeFn_smul (1 / Real.sqrt ((n₀ : ℝ) * (J : ℝ)))
      (∑ p : Fin n₀ × Fin J, c p • normalizedFeatureLp hg hZ p.1 p.2), h2 Finset.univ]
    with s hs1 hs2
  rw [hs1, Pi.smul_apply, smul_eq_mul, hs2]

/-- `evalPt` agrees `ρ`-a.e. with the `L^2_ρ` representative `AutoRKHS.toLp`. -/
theorem evalPt_ae_eq_toLp (φ : AutoRKHS hg hZ) :
    ∀ᵐ s ∂explorationMeasure g, (AutoRKHS.toLp hg hZ φ : ℝ → ℝ) s =
      (1 / Real.sqrt ((n₀ : ℝ) * (J : ℝ))) *
        ∑ p : Fin n₀ × Fin J, φ.coord.1 p * normalizedFeature g p.1 p.2 s :=
  featureSynthesisOp_coeFn_ae hg hZ φ.coord.1

/-- Injectivity of pointwise evaluation on `[0, 1]`. -/
theorem evalPt_injective : Function.Injective (evalPt hg hZ) := fun φ ψ h ↦ by
  refine toLp_injective hg hZ (Lp.ext ?_)
  filter_upwards [evalPt_ae_eq_toLp hg hZ φ, evalPt_ae_eq_toLp hg hZ ψ,
    ae_explorationMeasure_mem_Icc (g := g)] with s hsφ hsψ hsIcc
  rw [hsφ, hsψ]; exact congrFun h ⟨s, hsIcc⟩

private lemma featureVec_mem_ker_orthogonal
    (hcont : ∀ k j, ContinuousOn (g k j) (Set.Icc (0 : ℝ) 1)) (s : Set.Icc (0 : ℝ) 1) :
    featureVec g s ∈ (LinearMap.ker (featureSynthesisOp hg hZ).toLinearMap)ᗮ := by
  intro c hc; rw [inner_featureVec_eq]
  by_cases hρ : 0 < explorationDensity g s.1
  · let F : ℝ → ℝ := fun t ↦ (1 / Real.sqrt ((n₀ : ℝ) * (J : ℝ))) *
      ∑ p : Fin n₀ × Fin J, c p * normalizedFeature g p.1 p.2 t
    let G : ℝ → ℝ := fun t ↦ (1 / Real.sqrt ((n₀ : ℝ) * (J : ℝ))) *
      ∑ p : Fin n₀ × Fin J, c p * g p.1 p.2 t
    have hGF : ∀ t, G t = explorationDensity g t * F t := fun t ↦ by
      simp only [G, F]; rw [mul_left_comm (explorationDensity g t)]; congr 1
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [← normalizedFeature_mul_explorationDensity hZ p.1 p.2 t]; ring
    have hF_null : explorationMeasure g {t | F t ≠ 0} = 0 := by
      have hc0 : featureSynthesisOp hg hZ c = 0 := hc
      have hae : F =ᵐ[explorationMeasure g] 0 := by
        filter_upwards [featureSynthesisOp_coeFn_ae hg hZ c,
          Lp.coeFn_zero ℝ 2 (explorationMeasure g)] with t ht h0
        change (1 / Real.sqrt ((n₀ : ℝ) * (J : ℝ))) *
          ∑ p : Fin n₀ × Fin J, c p * normalizedFeature g p.1 p.2 t = (0 : ℝ)
        rw [← ht, hc0, h0]; rfl
      rw [Filter.EventuallyEq, ae_iff] at hae; exact hae
    have hG_cont : ContinuousOn G (Set.Icc (0 : ℝ) 1) :=
      continuousOn_const.mul (continuousOn_sum_real _ fun p _ ↦
        continuousOn_const.mul (hcont p.1 p.2))
    have hρ_cont : ContinuousOn (explorationDensity g) (Set.Icc (0 : ℝ) 1) := by
      rw [show explorationDensity g = fun t ↦ (1 / ((n₀ : ℝ) * (J : ℝ) * normalizationConst g)) *
          ∑ k : Fin n₀, ∑ j : Fin J, |g k j t| from funext (explorationDensity_def g)]
      exact continuousOn_const.mul (continuousOn_sum_real _ fun k _ ↦
        continuousOn_sum_real _ fun j _ ↦ continuous_abs.comp_continuousOn (hcont k j))
    by_contra hFs
    have hGs : G s.1 ≠ 0 := by rw [hGF s.1]; exact mul_ne_zero hρ.ne' hFs
    obtain ⟨δ₁, hδ₁, hGδ⟩ := Metric.eventually_nhds_iff.mp
      (eventually_nhdsWithin_iff.mp ((hG_cont s.1 s.2).eventually_ne hGs))
    obtain ⟨δ₂, hδ₂, hρδ⟩ := Metric.eventually_nhds_iff.mp
      (eventually_nhdsWithin_iff.mp ((hρ_cont s.1 s.2).eventually (Ioi_mem_nhds hρ)))
    let δ := min δ₁ δ₂; let a := max (0 : ℝ) (s.1 - δ / 2); let b := min (1 : ℝ) (s.1 + δ / 2)
    have hδ : 0 < δ := lt_min hδ₁ hδ₂
    have hab : a < b := max_lt (lt_min (by norm_num) (by linarith [s.2.1]))
      (lt_min (by linarith [s.2.2]) (by linarith))
    have hsub : Set.Ioo a b ⊆ Set.Icc (0 : ℝ) 1 := fun t ht ↦
      ⟨le_trans (le_max_left _ _) ht.1.le, le_trans ht.2.le (min_le_left _ _)⟩
    have hball : ∀ t ∈ Set.Ioo a b, dist t s.1 < δ := fun t ht ↦ by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [le_max_right (0 : ℝ) (s.1 - δ / 2),
        min_le_right (1 : ℝ) (s.1 + δ / 2), ht.1, ht.2]
    have hmeas0 : explorationMeasure g (Set.Ioo a b) = 0 :=
      measure_mono_null (fun t ht ↦ show F t ≠ 0 from fun hFt ↦ by
        have hGt := hGδ (lt_of_lt_of_le (hball t ht) (min_le_left _ _)) (hsub ht)
        rw [hGF t, hFt, mul_zero] at hGt; exact hGt rfl) hF_null
    rw [explorationMeasure_def, withDensity_apply _ measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo, Set.inter_eq_left.mpr hsub,
      lintegral_eq_zero_iff (measurable_explorationDensity hg).ennreal_ofReal] at hmeas0
    have hempty : ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), False := by
      filter_upwards [hmeas0, ae_restrict_mem measurableSet_Ioo] with t ht1 ht2
      exact (ENNReal.ofReal_pos.mpr
        (hρδ (lt_of_lt_of_le (hball t ht2) (min_le_right _ _)) (hsub ht2))).ne' ht1
    rw [ae_iff] at hempty
    have hvol0 : volume (Set.Ioo a b) = 0 := by simpa [Measure.restrict_apply_univ] using hempty
    rw [Real.volume_Ioo] at hvol0
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' hvol0
  · simp [normalizedFeature_def, hρ]

/-- Continuous linear map `AutoRKHS →L[ℝ] ([0, 1] → ℝ)` given by `evalPt`. -/
noncomputable def evalPtCLM : AutoRKHS hg hZ →L[ℝ] (Set.Icc (0 : ℝ) 1 → ℝ) :=
  { toFun := evalPt hg hZ
    map_add' := fun φ ψ ↦ funext fun s ↦ by
      simp only [evalPt_def, AutoRKHS.coord_add, Submodule.coe_add, PiLp.add_apply, add_mul,
        Finset.sum_add_distrib, mul_add, Pi.add_apply]
    map_smul' := fun r φ ↦ funext fun s ↦ by
      simp only [evalPt_def, AutoRKHS.coord_smul, SetLike.val_smul, PiLp.smul_apply, smul_eq_mul,
        RingHom.id_apply, Pi.smul_apply, mul_assoc, ← Finset.mul_sum]; ring
    cont := continuous_pi fun s ↦ by
      let emb := ((LinearMap.ker (featureSynthesisOp hg hZ).toLinearMap)ᗮ).subtypeL.comp
        (autoRKHSEquiv hg hZ).toContinuousLinearEquiv.toContinuousLinearMap
      rw [show (fun φ : AutoRKHS hg hZ ↦ evalPt hg hZ φ s) =
          ⇑(innerSL ℝ (featureVec g s)) ∘ emb from funext fun φ ↦ by
            rw [Function.comp_apply, innerSL_apply_apply, real_inner_comm, inner_featureVec_eq,
              evalPt_def]; rfl]
      exact (innerSL ℝ (featureVec g s)).continuous.comp emb.continuous }

/-- Reproducing kernel Hilbert space structure on `AutoRKHS` (Lemma 1(c)). -/
@[instance_reducible]
noncomputable def autoRKHS_instRKHS : RKHS ℝ (AutoRKHS hg hZ) (Set.Icc (0 : ℝ) 1) ℝ where
  coeCLM := evalPtCLM hg hZ
  coeCLM_injective := evalPt_injective hg hZ

/-- The reproducing kernel of `AutoRKHS` equals `autoKernel` everywhere on `[0, 1] × [0, 1]`
under continuity of `g` on `[0, 1]` (Lemma 1(c)). -/
theorem autoRKHS_kernel_eq (hcont : ∀ k j, ContinuousOn (g k j) (Set.Icc (0 : ℝ) 1))
    (s s' : Set.Icc (0 : ℝ) 1) :
    let _ := autoRKHS_instRKHS hg hZ
    RKHS.kernel (AutoRKHS hg hZ) s s' (1 : ℝ) = autoKernel g s.1 s'.1 := by
  let _ := autoRKHS_instRKHS hg hZ
  let kFun : Set.Icc (0 : ℝ) 1 → AutoRKHS hg hZ :=
    fun t ↦ ⟨⟨featureVec g t, featureVec_mem_ker_orthogonal hg hZ hcont t⟩⟩
  have hker : ∀ t, RKHS.kerFun (AutoRKHS hg hZ) t (1 : ℝ) = kFun t := fun t ↦
    ext_inner_left ℝ fun φ ↦ by
      rw [RKHS.inner_kerFun]
      change ⟪evalPt hg hZ φ t, (1 : ℝ)⟫_ℝ = ⟪φ.coord.1, featureVec g t⟫_ℝ
      rw [inner_featureVec_eq, evalPt_def, RCLike.inner_apply, conj_trivial, one_mul]
  have h1 := RKHS.kernel_inner (H := AutoRKHS hg hZ) s s' (1 : ℝ) (1 : ℝ)
  rw [hker s', hker s] at h1
  simpa [RCLike.inner_apply, conj_trivial, kFun, inner_featureVec_featureVec] using h1

/-- Isometric equivalence `AutoRKHS ≃ₗᵢ[ℝ] (autoKernel_posSemidef g).KolmogorovSpace`
under continuity of `g` on `[0, 1]` (Lemma 1(c)). -/
noncomputable def autoRKHS_equiv_kolmogorov
    (hcont : ∀ k j, ContinuousOn (g k j) (Set.Icc (0 : ℝ) 1)) :
    AutoRKHS hg hZ ≃ₗᵢ[ℝ] (autoKernel_posSemidef g).KolmogorovSpace := by
  let kFun : Set.Icc (0 : ℝ) 1 → AutoRKHS hg hZ :=
    fun t ↦ ⟨⟨featureVec g t, featureVec_mem_ker_orthogonal hg hZ hcont t⟩⟩
  have hinner : ∀ s s' : Set.Icc (0 : ℝ) 1, ⟪kFun s, kFun s'⟫_ℝ =
      (Matrix.of fun s s' : Set.Icc (0 : ℝ) 1 ↦ autoKernel g s.1 s'.1) s s' := fun s s' ↦ by
    change ⟪featureVec g s, featureVec g s'⟫_ℝ = autoKernel g s.1 s'.1
    rw [inner_featureVec_featureVec, autoKernel_symm]
  have hdense : (Submodule.span ℝ (Set.range kFun)).topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, eq_bot_iff]
    intro φ hφ; rw [Submodule.mem_bot]
    refine evalPt_injective hg hZ (funext fun s ↦ ?_)
    have h0 : ⟪kFun s, φ⟫_ℝ = 0 := hφ (kFun s) (Submodule.subset_span ⟨s, rfl⟩)
    rw [real_inner_comm] at h0
    change ⟪φ.coord.1, featureVec g s⟫_ℝ = 0 at h0
    rw [inner_featureVec_eq] at h0; simpa [evalPt_def] using h0
  exact ((autoKernel_posSemidef g).kolmogorovEquiv kFun hinner hdense).symm

end Papers.arxiv_2507_11944
