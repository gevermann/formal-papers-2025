module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Hanke and Otmar Scherzer,
   "Addendum on data driven regularization by projection", arXiv:2508.07709 (v1),
   https://arxiv.org/abs/2508.07709. Original paper copyright (c) 2025 Martin Hanke and
   Otmar Scherzer, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (Section 5 of CC BY 4.0, see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Analysis.InnerProductSpace.MoorePenrose
public import PaperLib.Analysis.InnerProductSpace.OperatorCameronMartin
public import PaperLib.Analysis.InnerProductSpace.OperatorTikhonov
public import PaperLib.NumericalAnalysis.LinearAlgebra.Quasimatrix
public import PaperLib.NumericalAnalysis.LinearAlgebra.QuasimatrixSVD
public import TauCeti.Analysis.InnerProductSpace.CenteredScatter

/-!
# Core Definitions for Data-Driven Regularization by Projection

Shared definitions and immediate simp/definitional API for the formalization of Martin Hanke and
Otmar Scherzer, *Addendum on data driven regularization by projection* (`arXiv:2508.07709v1`),
built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`HilbertQuasimatrix`,
`ContinuousLinearMap.moorePenrose`, `ContinuousLinearMap.cameronMartinSpace`,
`ContinuousLinearMap.tikhonovOp`, and `TauCeti.centeredScatter`).
-/

public section

open HilbertQuasimatrix
open scoped BigOperators ENNReal InnerProductSpace

namespace Papers.arxiv_2508_07709

section SampleAndSVD

variable {X : Type*}

/-- Prefix `(seq 0, ..., seq (n - 1))` of length `n` extracted from `seq : ℕ → X`. -/
@[nolint defsWithUnderscore]
def samplePrefix (n : ℕ) (seq : ℕ → X) : Fin n → X := fun i ↦ seq i

theorem samplePrefix_def (n : ℕ) (seq : ℕ → X) :
    samplePrefix n seq = fun i : Fin n ↦ seq i := by rfl

@[simp, grind =]
theorem samplePrefix_apply (n : ℕ) (seq : ℕ → X) (i : Fin n) :
    samplePrefix n seq i = seq i := by rfl

/-- Diagonal continuous linear operator on `EuclideanSpace ℝ (Fin p)`. -/
@[nolint defsWithUnderscore]
noncomputable abbrev diagEuclideanCLM := @HilbertQuasimatrix.diagEuclideanCLM

/-- Compact singular value decomposition `X_n = U_n Λ Ξ*` of `synthesisCLM x`. -/
@[nolint defsWithUnderscore]
abbrev CompactSVD := @HilbertQuasimatrix.CompactSVD

/-- Canonical sorted compact singular value decomposition of `synthesisCLM x`. -/
@[nolint defsWithUnderscore]
noncomputable abbrev canonicalCompactSVD := @HilbertQuasimatrix.canonicalCompactSVD

end SampleAndSVD

section SampleStatistics

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Empirical mean `(n : ℝ)⁻¹ • ∑ k, x k` of an `n`-element sample `x : Fin n → X`. -/
@[nolint defsWithUnderscore]
noncomputable def sampleMean {n : ℕ} (x : Fin n → X) : X :=
  (n : ℝ)⁻¹ • ∑ k, x k

theorem sampleMean_def {n : ℕ} (x : Fin n → X) :
    sampleMean x = (n : ℝ)⁻¹ • ∑ k, x k := by rfl

/-- Centered sample family `fun k ↦ x k - sampleMean x`. -/
@[nolint defsWithUnderscore]
noncomputable def centeredSample {n : ℕ} (x : Fin n → X) : Fin n → X :=
  fun k ↦ x k - sampleMean x

theorem centeredSample_def {n : ℕ} (x : Fin n → X) :
    centeredSample x = fun k ↦ x k - sampleMean x := by rfl

@[simp, grind =]
theorem centeredSample_apply {n : ℕ} (x : Fin n → X) (k : Fin n) :
    centeredSample x k = x k - sampleMean x := by rfl

/-- Finite-dimensional subspace `colSpan (centeredSample x)` spanned by centered vectors. -/
@[nolint defsWithUnderscore]
noncomputable def centeredSubspace {n : ℕ} (x : Fin n → X) : Submodule ℝ X :=
  colSpan (centeredSample x)

theorem centeredSubspace_def {n : ℕ} (x : Fin n → X) :
    centeredSubspace x = colSpan (centeredSample x) := by rfl

theorem centeredSubspace_eq_span {n : ℕ} (x : Fin n → X) :
    centeredSubspace x = Submodule.span ℝ (Set.range (centeredSample x)) := by
  rw [centeredSubspace_def, colSpan_def]

/-- The centered subspace of a finite sample is finite-dimensional. -/
instance instFiniteDimensionalCenteredSubspace {n : ℕ} (x : Fin n → X) :
    FiniteDimensional ℝ (centeredSubspace x) := by
  rw [centeredSubspace_def]
  exact finiteDimensional_colSpan (centeredSample x)

/-- Each centered sample vector `centeredSample x k` belongs to `centeredSubspace x`. -/
theorem mem_centeredSubspace_centeredSample {n : ℕ} (x : Fin n → X) (k : Fin n) :
    centeredSample x k ∈ centeredSubspace x := by
  rw [centeredSubspace_def]
  exact mem_colSpan_self (centeredSample x) k

/-- Empirical sample covariance operator
`Γ_n = (n : ℝ)⁻¹ • ∑ k, rankOne ℝ (x k - sampleMean x) (x k - sampleMean x)`. -/
@[nolint defsWithUnderscore]
noncomputable def sampleCovariance {n : ℕ} (x : Fin n → X) : X →L[ℝ] X :=
  (n : ℝ)⁻¹ • ∑ k, InnerProductSpace.rankOne ℝ (centeredSample x k) (centeredSample x k)

theorem sampleCovariance_def {n : ℕ} (x : Fin n → X) :
    sampleCovariance x =
      (n : ℝ)⁻¹ • ∑ k,
        InnerProductSpace.rankOne ℝ (centeredSample x k) (centeredSample x k) := by rfl

@[simp, grind =]
theorem sampleCovariance_apply {n : ℕ} (x : Fin n → X) (u : X) :
    sampleCovariance x u =
      (n : ℝ)⁻¹ • ∑ k, ⟪centeredSample x k, u⟫_ℝ • centeredSample x k := by
  simp only [sampleCovariance_def, smul_apply, sum_apply, InnerProductSpace.rankOne_apply]

/-- The range of `sampleCovariance x` is always contained in `centeredSubspace x`. -/
theorem range_sampleCovariance_le {n : ℕ} (x : Fin n → X) :
    LinearMap.range (sampleCovariance x : X →ₗ[ℝ] X) ≤ centeredSubspace x := by
  rintro _ ⟨u, rfl⟩
  rw [ContinuousLinearMap.coe_coe, sampleCovariance_apply]
  exact Submodule.smul_mem _ _
    (Submodule.sum_mem _ fun k _ ↦
      Submodule.smul_mem _ _ (mem_centeredSubspace_centeredSample x k))

/-- The sample covariance operator has finite-dimensional, hence closed, range in `X`. -/
theorem isClosed_range_sampleCovariance {n : ℕ} (x : Fin n → X) :
    IsClosed ((sampleCovariance x).range : Set X) := by
  have : FiniteDimensional ℝ (sampleCovariance x).range :=
    Submodule.finiteDimensional_of_le (range_sampleCovariance_le x)
  exact Submodule.isClosed_of_finiteDimensional _

/-- Dimension `p = finrank ℝ (colSpan x)` of the sample span `X_n`. -/
@[nolint defsWithUnderscore]
noncomputable def sampleRank {n : ℕ} (x : Fin n → X) : ℕ :=
  Module.finrank ℝ (colSpan x)

theorem sampleRank_def {n : ℕ} (x : Fin n → X) :
    sampleRank x = Module.finrank ℝ (colSpan x) := by rfl

/-- Rank `p' = finrank ℝ (range (sampleCovariance x))` of `Γ_n`. -/
@[nolint defsWithUnderscore]
noncomputable def covarianceRank {n : ℕ} (x : Fin n → X) : ℕ :=
  Module.finrank ℝ (LinearMap.range (sampleCovariance x : X →ₗ[ℝ] X))

theorem covarianceRank_def {n : ℕ} (x : Fin n → X) :
    covarianceRank x = Module.finrank ℝ (LinearMap.range (sampleCovariance x : X →ₗ[ℝ] X)) := by
  rfl

/-- Empirical affine subspace `sampleMean x +ᵥ centeredSubspace x` (`x_n° + E_n`). -/
@[nolint defsWithUnderscore]
noncomputable def empiricalAffineSubspace {n : ℕ} (x : Fin n → X) : AffineSubspace ℝ X :=
  AffineSubspace.mk' (sampleMean x) (centeredSubspace x)

theorem empiricalAffineSubspace_def {n : ℕ} (x : Fin n → X) :
    empiricalAffineSubspace x = AffineSubspace.mk' (sampleMean x) (centeredSubspace x) := by rfl

@[simp, grind =]
theorem direction_empiricalAffineSubspace {n : ℕ} (x : Fin n → X) :
    (empiricalAffineSubspace x).direction = centeredSubspace x := by
  rw [empiricalAffineSubspace_def]
  exact AffineSubspace.direction_mk' (sampleMean x) (centeredSubspace x)

@[simp, grind =]
theorem mem_empiricalAffineSubspace_iff {n : ℕ} (x : Fin n → X) (u : X) :
    u ∈ empiricalAffineSubspace x ↔ u - sampleMean x ∈ centeredSubspace x := by
  rw [empiricalAffineSubspace_def]
  exact AffineSubspace.mem_mk'

/-- All-ones vector `𝟏 = (1, ..., 1)` in `EuclideanSpace ℝ (Fin n)`. -/
@[nolint defsWithUnderscore]
noncomputable def allOnesEuclidean (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))

theorem allOnesEuclidean_def (n : ℕ) :
    allOnesEuclidean n = WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ)) := by rfl

@[simp, grind =]
theorem allOnesEuclidean_apply (n : ℕ) (k : Fin n) : allOnesEuclidean n k = 1 := by rfl

end SampleStatistics

section EmpiricalAndCameronMartin

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Data-driven empirical operator `K_n = Y_n X_n^\dagger : X →L[ℝ] Y`. -/
@[nolint defsWithUnderscore]
noncomputable def empiricalOp {n : ℕ} (x : Fin n → X) (yData : Fin n → Y) : X →L[ℝ] Y :=
  synthesisCLM yData ∘L (synthesisCLM x).moorePenrose (isClosed_range_synthesisCLM x)

theorem empiricalOp_def {n : ℕ} (x : Fin n → X) (yData : Fin n → Y) :
    empiricalOp x yData =
      synthesisCLM yData ∘L (synthesisCLM x).moorePenrose (isClosed_range_synthesisCLM x) := by
  rfl

/-- The range of `empiricalOp x yData` is contained in `colSpan yData`. -/
theorem range_empiricalOp_le {n : ℕ} (x : Fin n → X) (yData : Fin n → Y) :
    (empiricalOp x yData).range ≤ colSpan yData := by
  rw [empiricalOp_def, colSpan_eq_range_synthesisCLM]
  exact LinearMap.range_comp_le_range _ _

/-- The range of `empiricalOp x yData` is finite-dimensional. -/
instance finiteDimensional_range_empiricalOp {n : ℕ} (x : Fin n → X) (yData : Fin n → Y) :
    FiniteDimensional ℝ (empiricalOp x yData).range :=
  Submodule.finiteDimensional_of_le (range_empiricalOp_le x yData)

/-- The range of `empiricalOp x yData` is closed in `Y`. -/
theorem isClosed_range_empiricalOp {n : ℕ} (x : Fin n → X) (yData : Fin n → Y) :
    IsClosed ((empiricalOp x yData).range : Set Y) :=
  Submodule.isClosed_of_finiteDimensional _

/-- Discrete Cameron–Martin inner product `⟪u, Γ_n^\dagger v⟫_X` induced by `sampleCovariance x`. -/
@[nolint defsWithUnderscore]
noncomputable def cameronMartinInner {n : ℕ} (x : Fin n → X) (u v : X) : ℝ :=
  ⟪u, (sampleCovariance x).moorePenrose (isClosed_range_sampleCovariance x) v⟫_ℝ

theorem cameronMartinInner_def {n : ℕ} (x : Fin n → X) (u v : X) :
    cameronMartinInner x u v =
      ⟪u, (sampleCovariance x).moorePenrose (isClosed_range_sampleCovariance x) v⟫_ℝ := by rfl

/-- Squared Cameron–Martin seminorm `‖u‖_{E_n}^2 = ⟪u, Γ_n^\dagger u⟫_X`. -/
@[nolint defsWithUnderscore]
noncomputable def cameronMartinNormSq {n : ℕ} (x : Fin n → X) (u : X) : ℝ :=
  cameronMartinInner x u u

theorem cameronMartinNormSq_def {n : ℕ} (x : Fin n → X) (u : X) :
    cameronMartinNormSq x u = cameronMartinInner x u u := by rfl

/-- Extended `ℝ≥0∞`-valued squared Cameron–Martin norm (`+∞` outside `centeredSubspace x`). -/
@[nolint defsWithUnderscore]
noncomputable def cameronMartinENormSq {n : ℕ} (x : Fin n → X) (u : X) : ℝ≥0∞ := by
  classical
  exact if u ∈ centeredSubspace x then ENNReal.ofReal (cameronMartinNormSq x u) else ⊤

theorem cameronMartinENormSq_def {n : ℕ} (x : Fin n → X) (u : X) :
    cameronMartinENormSq x u = by
      classical
      exact if u ∈ centeredSubspace x then ENNReal.ofReal (cameronMartinNormSq x u) else ⊤ := by
  rfl

@[simp]
theorem cameronMartinENormSq_of_mem {n : ℕ} {x : Fin n → X} {u : X}
    (hu : u ∈ centeredSubspace x) :
    cameronMartinENormSq x u = ENNReal.ofReal (cameronMartinNormSq x u) := by
  classical
  simp [cameronMartinENormSq_def, hu]

@[simp]
theorem cameronMartinENormSq_of_not_mem {n : ℕ} {x : Fin n → X} {u : X}
    (hu : u ∉ centeredSubspace x) :
    cameronMartinENormSq x u = ⊤ := by
  classical
  simp [cameronMartinENormSq_def, hu]

/-- Centered empirical operator `K_n = (Y_n - Y°_n)(X_n - X°_n)^\dagger` on `E_n`. -/
@[nolint defsWithUnderscore]
noncomputable def centeredEmpiricalOp {n : ℕ} (x : Fin n → X) (yData : Fin n → Y) :
    X →L[ℝ] Y :=
  empiricalOp (centeredSample x) (centeredSample yData)

theorem centeredEmpiricalOp_def {n : ℕ} (x : Fin n → X) (yData : Fin n → Y) :
    centeredEmpiricalOp x yData = empiricalOp (centeredSample x) (centeredSample yData) := by rfl

/-- The range of `centeredEmpiricalOp x yData` is contained in `centeredSubspace yData`. -/
theorem range_centeredEmpiricalOp_le {n : ℕ} (x : Fin n → X) (yData : Fin n → Y) :
    (centeredEmpiricalOp x yData).range ≤ centeredSubspace yData := by
  rw [centeredEmpiricalOp_def, centeredSubspace_def]
  exact range_empiricalOp_le (centeredSample x) (centeredSample yData)

/-- The range of `centeredEmpiricalOp x yData` is finite-dimensional. -/
instance finiteDimensional_range_centeredEmpiricalOp {n : ℕ} (x : Fin n → X)
    (yData : Fin n → Y) :
    FiniteDimensional ℝ (centeredEmpiricalOp x yData).range :=
  Submodule.finiteDimensional_of_le (range_centeredEmpiricalOp_le x yData)

/-- The range of `centeredEmpiricalOp x yData` is closed in `Y`. -/
theorem isClosed_range_centeredEmpiricalOp {n : ℕ} (x : Fin n → X) (yData : Fin n → Y) :
    IsClosed ((centeredEmpiricalOp x yData).range : Set Y) :=
  Submodule.isClosed_of_finiteDimensional _

end EmpiricalAndCameronMartin

end Papers.arxiv_2508_07709
