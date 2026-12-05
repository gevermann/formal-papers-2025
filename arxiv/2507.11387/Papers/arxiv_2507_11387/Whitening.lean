module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennaro Auricchio, Giovanni Brigati, Paolo
   Giudici, Giuseppe Toscani, "From Kinetic Theory to AI: a Rediscovery of High-Dimensional
   Divergences and Their Properties", arXiv:2507.11387 (v1), https://arxiv.org/abs/2507.11387v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.SparseSphere.Basic
public import PaperLib.Statistics.Asymptotic.WaldWilks.Basic
public import PaperLib.Statistics.Whitening.Basic
public import PaperLib.Statistics.Whitening.Procedures
public import Papers.arxiv_2507_11387.Desiderata
public import Papers.arxiv_2507_11387.Divergences

import PaperLib.Statistics.Whitening.RotationalFreedom
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Moments.Covariance

/-!
# Scale-Invariant Divergences via Whitening

Formalization of Section 8 of Auricchio, Brigati, Giudici, and Toscani, `"From Kinetic Theory to
AI: a Rediscovery of High-Dimensional Divergences and Their Properties"` (`arXiv:2507.11387v1`),
under standard Lean axioms.

## Main declarations

- Covariance laws: `covMatrix_probLinearMap`, `hasPosDefCov_probLinearMap`,
  `hasPosDefCov_probDiagScale`, `covMatrix_probConv_eq_add`, `covToCorr_diagonal_conj`,
  `varDiagInvSqrt_diagonal_conj_mul_diagonal`.
- Whitening & scale invariance: `WhiteningProc`, `linearWhitenProc`, `choleskyWhitenMat`,
  `zcaCorrWhitenMat`, `choleskyWhitenProc`, `zcaCorrWhitenProc`, `IsWhiteningOn`,
  `IsScaleStableOn`, `IsIdFixedOnProbIdCov`, `isScaleStableOn_choleskyWhitenProc`,
  `isScaleStableOn_zcaCorrWhitenProc`, `whitenedDiv`, `isScaleInvariantOn_whitenedDiv`,
  `exists_nonSymm_sqrt_one_not_isWhiteningMatrix`.
- Multivariate Gini bridges: `giniMeanDiffVec`, `mahalanobisGiniIndex`,
  `energyCrossL1Integral`, `rawEnergyL1QuadForm`, `coordMarginal`, `l1GiniIndex`, and repaired
  bridges for `rawEnergyQuadForm 1` and `rawEnergyL1QuadForm 1` (using canonical
  `ProbabilityTheory.mahalanobisForm` and `EuclideanSpace.l1Norm`).
- Quotient metric & Zolotarev sub-additivity: `whitenSetoid`, `whitenQuotientEquiv`,
  `whitenedQuotientDist`, `whitenQuotientMetricSpace`, `isDivEquivOn_whitenedDiv`, and
  `isConvSubadditiveOn_whitenedDiv_of_probScale_probConv`.
- Unbiased gradients, regularity & 2D witness: `popWhitenedDiv`,
  `popWhitenedDiv_hasUnbiasedGradient`, `posDef_of_posSemidef_of_norm_det_inv_ge`,
  `continuousOn_zcaCorrWhiten_posDef`, `gaussian2DWitness`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace Topology BigOperators Matrix

namespace Papers.arxiv_2507_11387

/-! ### Covariance transformation and diagonal-scaling laws -/

section CovarianceTransformationLaws

private lemma probDiagScale_eq_probLinearMap {n : ℕ} (q : Fin n → ℝ) (μ : ProbMeasure n) :
    probDiagScale q μ = probLinearMap (Matrix.diagonal q) μ :=
  ProbabilityMeasure.toMeasure_injective
    (by simp [probDiagScale_toMeasure, probLinearMap_toMeasure])

private lemma hasRealMoment_two_iff_memLp_id {n : ℕ} {μ : ProbMeasure n} :
    HasRealMoment 2 μ ↔ MemLp id 2 (μ : Measure (EuclidVec n)) := by
  rw [hasRealMoment_iff_hasFiniteMoment zero_lt_two, hasFiniteMoment_iff_memLp_id]; norm_num

/-- Linear pushforward preserves second-moment integrability (`MemLp id 2`). -/
theorem memLp_probLinearMap {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {μ : ProbMeasure n}
    (hμ : MemLp id 2 (μ : Measure (EuclidVec n))) :
    MemLp id 2 (probLinearMap A μ : Measure (EuclidVec n)) := by
  rw [probLinearMap_toMeasure, memLp_map_measure_iff aestronglyMeasurable_id
    (Matrix.toEuclideanCLM (𝕜 := ℝ) A).continuous.aemeasurable]
  exact (Matrix.toEuclideanCLM (𝕜 := ℝ) A).comp_memLp' hμ

/-- Covariance matrix of `probLinearMap A μ` equals `A * Σ_μ * Aᵀ`. -/
theorem covMatrix_probLinearMap {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {μ : ProbMeasure n}
    (hμ : MemLp id 2 (μ : Measure (EuclidVec n))) :
    TauCeti.covMatrix (probLinearMap A μ : Measure (EuclidVec n)) =
      A * TauCeti.covMatrix (μ : Measure (EuclidVec n)) * Aᵀ := by
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  have hmem := memLp_probLinearMap A hμ
  have hbilin (x y : EuclidVec n) :
      ⟪x, (TauCeti.covMatrix (probLinearMap A μ : Measure (EuclidVec n))).toEuclideanLin y⟫ =
        ⟪x, (A * TauCeti.covMatrix (μ : Measure (EuclidVec n)) * Aᵀ).toEuclideanLin y⟫ := by
    rw [← TauCeti.covarianceBilin_eq_covMatrix _ hmem, probLinearMap_toMeasure,
      ProbabilityTheory.covarianceBilin_map hμ L, TauCeti.covarianceBilin_eq_covMatrix _ hμ]
    simp only [L, Matrix.adjoint_toEuclideanCLM, ← Matrix.toEuclideanCLM_apply]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.inner_toEuclideanCLM_mul_mul_conjTranspose A
        (TauCeti.covMatrix (μ : Measure (EuclidVec n))) x y).symm
  exact Matrix.toEuclideanLin.injective
    (LinearMap.ext fun y ↦ ext_inner_left ℝ fun x ↦ hbilin x y)

/-- Invertible linear maps preserve positive-definite covariance (`HasPosDefCov`). -/
theorem hasPosDefCov_probLinearMap {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A)
    {μ : ProbMeasure n} (hμ : HasPosDefCov μ) : HasPosDefCov (probLinearMap A μ) := by
  refine ⟨memLp_probLinearMap A hμ.1, ?_⟩
  rw [covMatrix_probLinearMap A hμ.1,
    show A * TauCeti.covMatrix (μ : Measure (EuclidVec n)) * Aᵀ =
        A * TauCeti.covMatrix (μ : Measure (EuclidVec n)) * star A by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]]
  exact (Matrix.IsUnit.posDef_star_right_conjugate_iff hA
    (x := TauCeti.covMatrix (μ : Measure (EuclidVec n)))).mpr hμ.2

/-- Linear maps with nonzero determinant preserve `HasPosDefCov`. -/
theorem hasPosDefCov_probLinearMap_of_det_ne_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.det ≠ 0) {μ : ProbMeasure n} (hμ : HasPosDefCov μ) :
    HasPosDefCov (probLinearMap A μ) :=
  hasPosDefCov_probLinearMap ((Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hA)) hμ

/-- Pushing forward by a whitening matrix `A` maps `μ` into `ProbIdCov n`. -/
theorem probLinearMap_mem_probIdCov_of_isWhiteningMatrix {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {μ : ProbMeasure n}
    (hμ : MemLp id 2 (μ : Measure (EuclidVec n)))
    (hA : Matrix.IsWhiteningMatrix (TauCeti.covMatrix (μ : Measure (EuclidVec n))) A) :
    probLinearMap A μ ∈ ProbIdCov n :=
  mem_probIdCov_iff.mpr ⟨memLp_probLinearMap A hμ, by rw [covMatrix_probLinearMap A hμ]; exact hA⟩

/-- Covariance matrix of `probDiagScale q μ` equals `diagonal q * Σ_μ * diagonal q`. -/
theorem covMatrix_probDiagScale {n : ℕ} (q : Fin n → ℝ) {μ : ProbMeasure n}
    (hμ : MemLp id 2 (μ : Measure (EuclidVec n))) :
    TauCeti.covMatrix (probDiagScale q μ : Measure (EuclidVec n)) =
      Matrix.diagonal q * TauCeti.covMatrix (μ : Measure (EuclidVec n)) * Matrix.diagonal q := by
  rw [probDiagScale_eq_probLinearMap]
  simpa only [Matrix.diagonal_transpose] using covMatrix_probLinearMap (Matrix.diagonal q) hμ

/-- Positive diagonal coordinate scaling preserves `HasPosDefCov`. -/
theorem hasPosDefCov_probDiagScale {n : ℕ} {q : Fin n → ℝ} (hq : IsPosDiag q)
    {μ : ProbMeasure n} (hμ : HasPosDefCov μ) : HasPosDefCov (probDiagScale q μ) := by
  rw [probDiagScale_eq_probLinearMap]
  exact hasPosDefCov_probLinearMap (Matrix.PosDef.diagonal hq).isUnit hμ

/-- Convolution of two measures in `L²` remains in `L²` (`MemLp id 2`). -/
theorem memLp_probConv {n : ℕ} {μ ν : ProbMeasure n}
    (hμ : MemLp id 2 (μ : Measure (EuclidVec n)))
    (hν : MemLp id 2 (ν : Measure (EuclidVec n))) :
    MemLp id 2 (probConv μ ν : Measure (EuclidVec n)) :=
  hasRealMoment_two_iff_memLp_id.mp ((hasRealMoment_two_iff_memLp_id.mpr hμ).conv zero_le_two
    (hasRealMoment_two_iff_memLp_id.mpr hν))

/-- Covariance matrix of independent convolution `probConv μ ν` is `Σ_μ + Σ_ν`. -/
theorem covMatrix_probConv_eq_add {n : ℕ} {μ ν : ProbMeasure n}
    (hμ : MemLp id 2 (μ : Measure (EuclidVec n))) (hν : MemLp id 2 (ν : Measure (EuclidVec n))) :
    TauCeti.covMatrix (probConv μ ν : Measure (EuclidVec n)) =
      TauCeti.covMatrix (μ : Measure (EuclidVec n)) +
        TauCeti.covMatrix (ν : Measure (EuclidVec n)) := by
  let P := (μ : Measure (EuclidVec n)).prod (ν : Measure (EuclidVec n))
  have hc (ρ : ProbMeasure n) (hρ : MemLp id 2 (ρ : Measure (EuclidVec n))) (i : Fin n) :
      MemLp (fun z : EuclidVec n ↦ z i) 2 (ρ : Measure (EuclidVec n)) := by
    simpa only [id_eq, EuclideanSpace.coe_proj] using
      hρ.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj i)
  have hp1 (i : Fin n) : MemLp (fun p : EuclidVec n × EuclidVec n ↦ p.1 i) 2 P :=
    (memLp_two_iff_integrable_sq_norm (by fun_prop)).2 (((memLp_two_iff_integrable_sq_norm
      (by fun_prop)).1 (hc μ hμ i)).comp_fst (ν := (ν : Measure (EuclidVec n))))
  have hp2 (i : Fin n) : MemLp (fun p : EuclidVec n × EuclidVec n ↦ p.2 i) 2 P :=
    (memLp_two_iff_integrable_sq_norm (by fun_prop)).2 (((memLp_two_iff_integrable_sq_norm
      (by fun_prop)).1 (hc ν hν i)).comp_snd (μ := (μ : Measure (EuclidVec n))))
  ext i j
  simp only [TauCeti.covMatrix_apply, Matrix.add_apply, probConv_toMeasure, Measure.conv]
  rw [ProbabilityTheory.covariance_map (by fun_prop) (by fun_prop) measurable_add.aemeasurable]
  change cov[(fun p : EuclidVec n × EuclidVec n ↦ p.1 i) + (fun p ↦ p.2 i),
      (fun p : EuclidVec n × EuclidVec n ↦ p.1 j) + (fun p ↦ p.2 j); P] = _
  rw [ProbabilityTheory.covariance_add_left (hp1 i) (hp2 i) ((hp1 j).add (hp2 j)),
    ProbabilityTheory.covariance_add_right (hp1 i) (hp1 j) (hp2 j),
    ProbabilityTheory.covariance_add_right (hp2 i) (hp1 j) (hp2 j)]
  have h12 : cov[fun p : EuclidVec n × EuclidVec n ↦ p.1 i, fun p ↦ p.2 j; P] = 0 :=
    ProbabilityTheory.covariance_fst_snd_prod (hc μ hμ i) (hc ν hν j)
  have h21 : cov[fun p : EuclidVec n × EuclidVec n ↦ p.2 i, fun p ↦ p.1 j; P] = 0 := by
    rw [ProbabilityTheory.covariance_comm]
    exact ProbabilityTheory.covariance_fst_snd_prod (hc μ hμ j) (hc ν hν i)
  have h11 : cov[fun p : EuclidVec n × EuclidVec n ↦ p.1 i, fun p ↦ p.1 j; P] =
      cov[fun z : EuclidVec n ↦ z i, fun z ↦ z j; (μ : Measure (EuclidVec n))] := by
    have hf : P.map Prod.fst = (μ : Measure (EuclidVec n)) := Measure.fst_prod
    rw [← hf, ProbabilityTheory.covariance_map (by fun_prop) (by fun_prop)
      measurable_fst.aemeasurable]; rfl
  have h22 : cov[fun p : EuclidVec n × EuclidVec n ↦ p.2 i, fun p ↦ p.2 j; P] =
      cov[fun z : EuclidVec n ↦ z i, fun z ↦ z j; (ν : Measure (EuclidVec n))] := by
    have hs : P.map Prod.snd = (ν : Measure (EuclidVec n)) := Measure.snd_prod
    rw [← hs, ProbabilityTheory.covariance_map (by fun_prop) (by fun_prop)
      measurable_snd.aemeasurable]; rfl
  rw [h11, h12, h21, h22]; ring

/-- Convolution preserves positive-definite covariance (`HasPosDefCov`). -/
theorem hasPosDefCov_probConv {n : ℕ} {μ ν : ProbMeasure n}
    (hμ : HasPosDefCov μ) (hν : HasPosDefCov ν) : HasPosDefCov (probConv μ ν) :=
  ⟨memLp_probConv hμ.1 hν.1, by rw [covMatrix_probConv_eq_add hμ.1 hν.1]; exact hμ.2.add hν.2⟩
/-- Convolution of two measures in `ProbIdCov n` has covariance `2 • 1`. -/
theorem covMatrix_probConv_of_mem_probIdCov {n : ℕ} {μ ν : ProbMeasure n}
    (hμ : μ ∈ ProbIdCov n) (hν : ν ∈ ProbIdCov n) :
    TauCeti.covMatrix (probConv μ ν : Measure (EuclidVec n)) = (2 : ℝ) • 1 := by
  rw [covMatrix_probConv_eq_add hμ.1 hν.1, hμ.2, hν.2, two_smul]
/-- Convolution of two measures in `ProbIdCov n` has positive-definite covariance. -/
theorem hasPosDefCov_probConv_of_mem_probIdCov {n : ℕ} {μ ν : ProbMeasure n}
    (hμ : μ ∈ ProbIdCov n) (hν : ν ∈ ProbIdCov n) : HasPosDefCov (probConv μ ν) :=
  hasPosDefCov_probConv (hasPosDefCov_of_mem_probIdCov hμ) (hasPosDefCov_of_mem_probIdCov hν)
/-- Diagonal entries of a positive-definite covariance matrix are strictly positive. -/
theorem isPosDiag_covMatrix_diag {n : ℕ} {μ : ProbMeasure n} (hμ : HasPosDefCov μ) :
    IsPosDiag (TauCeti.covMatrix (μ : Measure (EuclidVec n))).diag := fun _ ↦ hμ.2.diag_pos

private lemma inv_sqrt_diagonal_conj {n : ℕ} {q : Fin n → ℝ} (hq : IsPosDiag q)
    (S : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    (Real.sqrt ((Matrix.diagonal q * S * Matrix.diagonal q) i i))⁻¹ =
      (q i)⁻¹ * (Real.sqrt (S i i))⁻¹ := by
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, mul_ite, mul_zero, Finset.sum_ite_eq', ite_mul, zero_mul]
  rw [show q i * S i i * q i = q i ^ 2 * S i i by ring, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (hq i).le, mul_inv]

/-- Right-multiplication identity `V_{Q S Q} * Q = V_S` for positive diagonal `Q`. -/
theorem varDiagInvSqrt_diagonal_conj_mul_diagonal {n : ℕ} {q : Fin n → ℝ} (hq : IsPosDiag q)
    (S : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.varDiagInvSqrt (Matrix.diagonal q * S * Matrix.diagonal q) * Matrix.diagonal q =
      Matrix.varDiagInvSqrt S := by
  ext i j; by_cases hij : i = j
  · subst hij; rw [Matrix.mul_diagonal, Matrix.varDiagInvSqrt_apply_same,
      Matrix.varDiagInvSqrt_apply_same, inv_sqrt_diagonal_conj hq S i, mul_right_comm,
      inv_mul_cancel₀ (hq i).ne', one_mul]
  · simp [Matrix.mul_diagonal, hij]

/-- Left-multiplication identity `Q * V_{Q S Q} = V_S` for positive diagonal `Q`. -/
theorem diagonal_mul_varDiagInvSqrt_diagonal_conj {n : ℕ} {q : Fin n → ℝ} (hq : IsPosDiag q)
    (S : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.diagonal q * Matrix.varDiagInvSqrt (Matrix.diagonal q * S * Matrix.diagonal q) =
      Matrix.varDiagInvSqrt S := by
  ext i j; by_cases hij : i = j
  · subst hij; rw [Matrix.diagonal_mul, Matrix.varDiagInvSqrt_apply_same,
      Matrix.varDiagInvSqrt_apply_same, inv_sqrt_diagonal_conj hq S i, ← mul_assoc,
      mul_inv_cancel₀ (hq i).ne', one_mul]
  · simp [Matrix.diagonal_mul, hij]

/-- Correlation matrix invariance under positive diagonal congruence `Q * S * Q`. -/
theorem covToCorr_diagonal_conj {n : ℕ} {q : Fin n → ℝ} (hq : IsPosDiag q)
    (S : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.covToCorr (Matrix.diagonal q * S * Matrix.diagonal q) = Matrix.covToCorr S := by
  let D := Matrix.diagonal q; let V := Matrix.varDiagInvSqrt (D * S * D)
  rw [Matrix.covToCorr_def, Matrix.covToCorr_def,
    show V * (D * S * D) * V = (V * D) * S * (D * V) by simp only [Matrix.mul_assoc],
    varDiagInvSqrt_diagonal_conj_mul_diagonal hq S,
    diagonal_mul_varDiagInvSqrt_diagonal_conj hq S]

end CovarianceTransformationLaws

/-! ### Whitening processes, Cholesky and ZCA-cor scale stability, and whitened divergences -/

section WhiteningProcesses

/-- A whitening process `S : 𝒫(ℝⁿ) → 𝒫(ℝⁿ)`. -/
abbrev WhiteningProc (n : ℕ) : Type := ProbMeasure n → ProbMeasure n

/-- Linear whitening process induced by a state-dependent whitening matrix selector `W`. -/
def linearWhitenProc {n : ℕ} (W : ProbMeasure n → Matrix (Fin n) (Fin n) ℝ) : WhiteningProc n :=
  fun μ ↦ probLinearMap (W μ) μ
/-- Definitional unfolding of `linearWhitenProc`. -/
theorem linearWhitenProc_def {n : ℕ} (W : ProbMeasure n → Matrix (Fin n) (Fin n) ℝ) :
    linearWhitenProc W = fun μ ↦ probLinearMap (W μ) μ := by rfl
/-- Application formula for `linearWhitenProc`. -/
@[grind =] theorem linearWhitenProc_apply {n : ℕ}
    (W : ProbMeasure n → Matrix (Fin n) (Fin n) ℝ) (μ : ProbMeasure n) :
    linearWhitenProc W μ = probLinearMap (W μ) μ := by rfl

/-- Predicate stating that `S` spheres every measure in `D` to identity covariance. -/
@[expose] def IsWhiteningOn {n : ℕ} (S : WhiteningProc n) (D : Set (ProbMeasure n)) : Prop :=
  ∀ μ ∈ D, S μ ∈ ProbIdCov n
/-- Definitional unfolding of `IsWhiteningOn`. -/
theorem isWhiteningOn_def {n : ℕ} (S : WhiteningProc n) (D : Set (ProbMeasure n)) :
    IsWhiteningOn S D = (∀ μ ∈ D, S μ ∈ ProbIdCov n) := rfl
/-- Equivalence characterizing `IsWhiteningOn S D`. -/
@[grind =] theorem isWhiteningOn_iff {n : ℕ} {S : WhiteningProc n}
    {D : Set (ProbMeasure n)} : IsWhiteningOn S D ↔ ∀ μ ∈ D, S μ ∈ ProbIdCov n := Iff.rfl

/-- Scale stability of a whitening process on `D`: `S(Q X) = S(X)` for positive diagonal `Q`. -/
@[expose] def IsScaleStableOn {n : ℕ} (S : WhiteningProc n) (D : Set (ProbMeasure n)) : Prop :=
  ∀ ⦃q : Fin n → ℝ⦄, IsPosDiag q → ∀ μ ∈ D, S (probDiagScale q μ) = S μ
/-- Definitional unfolding of `IsScaleStableOn`. -/
theorem isScaleStableOn_def {n : ℕ} (S : WhiteningProc n) (D : Set (ProbMeasure n)) :
    IsScaleStableOn S D =
      (∀ ⦃q : Fin n → ℝ⦄, IsPosDiag q → ∀ μ ∈ D, S (probDiagScale q μ) = S μ) := rfl
/-- Equivalence characterizing `IsScaleStableOn S D`. -/
@[grind =] theorem isScaleStableOn_iff {n : ℕ} {S : WhiteningProc n}
    {D : Set (ProbMeasure n)} : IsScaleStableOn S D ↔
      ∀ ⦃q : Fin n → ℝ⦄, IsPosDiag q → ∀ μ ∈ D, S (probDiagScale q μ) = S μ := Iff.rfl

/-- Idempotence / identity-covariance preservation: `S μ = μ` whenever `μ ∈ 𝒫_Id(ℝⁿ)`. -/
@[expose]
def IsIdFixedOnProbIdCov {n : ℕ} (S : WhiteningProc n) : Prop := ∀ μ ∈ ProbIdCov n, S μ = μ
/-- Definitional unfolding of `IsIdFixedOnProbIdCov`. -/
theorem isIdFixedOnProbIdCov_def {n : ℕ} (S : WhiteningProc n) :
    IsIdFixedOnProbIdCov S = (∀ μ ∈ ProbIdCov n, S μ = μ) := rfl
/-- Equivalence characterizing `IsIdFixedOnProbIdCov S`. -/
@[grind =] theorem isIdFixedOnProbIdCov_iff {n : ℕ} {S : WhiteningProc n} :
    IsIdFixedOnProbIdCov S ↔ ∀ μ ∈ ProbIdCov n, S μ = μ := Iff.rfl

private lemma probMeasure_zero_eq (μ ν : ProbMeasure 0) : μ = ν := by
  refine ProbabilityMeasure.toMeasure_injective (Measure.ext fun s _ ↦ ?_)
  rcases Set.eq_empty_or_nonempty s with rfl | hne
  · simp
  · rw [Subsingleton.eq_univ_of_nonempty hne, measure_univ, measure_univ]

/-- Cholesky whitening matrix `W^{Chol}_μ = Lᵀ` when `HasPosDefCov μ` and `n ≥ 1`, else `1`. -/
def choleskyWhitenMat {n : ℕ} (μ : ProbMeasure n) : Matrix (Fin n) (Fin n) ℝ :=
  let _ := Classical.propDecidable (HasPosDefCov μ)
  if hn : n = 0 then 1 else if hμ : HasPosDefCov μ then
    let _ : NeZero n := ⟨hn⟩; Matrix.choleskyWhiten hμ.2 else 1
/-- Definitional unfolding of `choleskyWhitenMat`. -/
theorem choleskyWhitenMat_def {n : ℕ} (μ : ProbMeasure n) : choleskyWhitenMat μ =
    (let _ := Classical.propDecidable (HasPosDefCov μ); if hn : n = 0 then 1
    else if hμ : HasPosDefCov μ then let _ : NeZero n := ⟨hn⟩; Matrix.choleskyWhiten hμ.2
    else 1) := by rfl
/-- Formula for `choleskyWhitenMat μ` when `n ≠ 0` and `HasPosDefCov μ`. -/
theorem choleskyWhitenMat_eq_choleskyWhiten {n : ℕ} [NeZero n] {μ : ProbMeasure n}
    (hμ : HasPosDefCov μ) : choleskyWhitenMat μ = Matrix.choleskyWhiten hμ.2 := by
  rw [choleskyWhitenMat_def]; dsimp only; split_ifs with hn
  · exact absurd hn (NeZero.ne n)
  · rfl
/-- Default fallback `choleskyWhitenMat μ = 1` when `¬ HasPosDefCov μ`. -/
theorem choleskyWhitenMat_eq_one_of_not {n : ℕ} {μ : ProbMeasure n} (hμ : ¬ HasPosDefCov μ) :
    choleskyWhitenMat μ = 1 := by
  rw [choleskyWhitenMat_def]; dsimp only; split_ifs <;> rfl

/-- Cholesky whitening process `S^{Chol}(μ) = W^{Chol}_μ # μ`. -/
def choleskyWhitenProc (n : ℕ) : WhiteningProc n :=
  linearWhitenProc (choleskyWhitenMat (n := n))
/-- Definitional unfolding of `choleskyWhitenProc`. -/
theorem choleskyWhitenProc_def (n : ℕ) :
    choleskyWhitenProc n = linearWhitenProc (choleskyWhitenMat (n := n)) := by rfl
/-- Application formula for `choleskyWhitenProc`. -/
@[grind =] theorem choleskyWhitenProc_apply {n : ℕ} (μ : ProbMeasure n) :
    choleskyWhitenProc n μ = probLinearMap (choleskyWhitenMat μ) μ := by rfl

/-- ZCA-cor whitening matrix `W^{ZCA-cor}_μ = P_μ^{-1/2} V_μ^{-1/2}`. -/
def zcaCorrWhitenMat {n : ℕ} (μ : ProbMeasure n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.zcaCorrWhiten (TauCeti.covMatrix (μ : Measure (EuclidVec n)))
/-- Definitional unfolding of `zcaCorrWhitenMat`. -/
theorem zcaCorrWhitenMat_def {n : ℕ} (μ : ProbMeasure n) : zcaCorrWhitenMat μ =
    Matrix.zcaCorrWhiten (TauCeti.covMatrix (μ : Measure (EuclidVec n))) := by rfl

/-- ZCA-cor whitening process `S^{ZCA-cor}(μ) = W^{ZCA-cor}_μ # μ`. -/
def zcaCorrWhitenProc (n : ℕ) : WhiteningProc n :=
  linearWhitenProc (zcaCorrWhitenMat (n := n))
/-- Definitional unfolding of `zcaCorrWhitenProc`. -/
theorem zcaCorrWhitenProc_def (n : ℕ) :
    zcaCorrWhitenProc n = linearWhitenProc (zcaCorrWhitenMat (n := n)) := by rfl
/-- Application formula for `zcaCorrWhitenProc`. -/
@[grind =] theorem zcaCorrWhitenProc_apply {n : ℕ} (μ : ProbMeasure n) :
    zcaCorrWhitenProc n μ = probLinearMap (zcaCorrWhitenMat μ) μ := by rfl

/-- Cholesky whitening maps `{μ | HasPosDefCov μ}` into `ProbIdCov n`. -/
theorem isWhiteningOn_choleskyWhitenProc (n : ℕ) :
    IsWhiteningOn (choleskyWhitenProc n) {μ | HasPosDefCov μ} := by
  intro μ hμ; rw [choleskyWhitenProc_apply]
  by_cases hn : n = 0
  · subst hn; exact ⟨memLp_probLinearMap _ hμ.1, Subsingleton.elim _ _⟩
  · have : NeZero n := ⟨hn⟩
    rw [choleskyWhitenMat_eq_choleskyWhiten hμ]
    exact probLinearMap_mem_probIdCov_of_isWhiteningMatrix hμ.1 (hμ.2.choleskyWhiten_spec).1

/-- ZCA-cor whitening maps `{μ | HasPosDefCov μ}` into `ProbIdCov n`. -/
theorem isWhiteningOn_zcaCorrWhitenProc (n : ℕ) :
    IsWhiteningOn (zcaCorrWhitenProc n) {μ | HasPosDefCov μ} := fun _ hμ ↦ by
  rw [zcaCorrWhitenProc_apply, zcaCorrWhitenMat_def]
  exact probLinearMap_mem_probIdCov_of_isWhiteningMatrix hμ.1 (hμ.2.zcaCorrWhiten_spec).1

private lemma choleskyWhiten_congr {n : ℕ} {S₁ S₂ : Matrix (Fin n) (Fin n) ℝ}
    (heq : S₁ = S₂) (h₁ : S₁.PosDef) (h₂ : S₂.PosDef) :
    Matrix.choleskyWhiten h₁ = Matrix.choleskyWhiten h₂ := by subst heq; rfl

/-- Theorem `thm:CholSS`: Cholesky whitening is scale stable on `{μ | HasPosDefCov μ}`. -/
theorem isScaleStableOn_choleskyWhitenProc (n : ℕ) :
    IsScaleStableOn (choleskyWhitenProc n) {μ | HasPosDefCov μ} := by
  intro q hq μ hμ; by_cases hn : n = 0
  · subst hn; exact probMeasure_zero_eq _ _
  have : NeZero n := ⟨hn⟩; have hqμ := hasPosDefCov_probDiagScale hq hμ
  let S := TauCeti.covMatrix (μ : Measure (EuclidVec n))
  let S_Q := TauCeti.covMatrix (probDiagScale q μ : Measure (EuclidVec n))
  have hSQ : S_Q = Matrix.diagonal q * S * Matrix.diagonal q := covMatrix_probDiagScale q hμ.1
  have hcorr : Matrix.covToCorr S_Q = Matrix.covToCorr S := hSQ ▸ covToCorr_diagonal_conj hq S
  have hmat : Matrix.choleskyWhiten hqμ.2 * Matrix.diagonal q = Matrix.choleskyWhiten hμ.2 := by
    calc Matrix.choleskyWhiten hqμ.2 * Matrix.diagonal q
      _ = (Matrix.choleskyWhiten hqμ.2.posDef_covToCorr * Matrix.varDiagInvSqrt S_Q) *
            Matrix.diagonal q := by rw [hqμ.2.choleskyWhiten_scale_invariant.2]
      _ = Matrix.choleskyWhiten hqμ.2.posDef_covToCorr *
            (Matrix.varDiagInvSqrt S_Q * Matrix.diagonal q) := by rw [Matrix.mul_assoc]
      _ = Matrix.choleskyWhiten hμ.2.posDef_covToCorr * Matrix.varDiagInvSqrt S := by
          rw [choleskyWhiten_congr hcorr hqμ.2.posDef_covToCorr hμ.2.posDef_covToCorr,
            hSQ, varDiagInvSqrt_diagonal_conj_mul_diagonal hq S]
      _ = Matrix.choleskyWhiten hμ.2 := hμ.2.choleskyWhiten_scale_invariant.2
  rw [choleskyWhitenProc_apply, choleskyWhitenProc_apply, choleskyWhitenMat_eq_choleskyWhiten hμ]
  conv_lhs => arg 1; rw [choleskyWhitenMat_eq_choleskyWhiten hqμ]
  conv_lhs => arg 2; rw [probDiagScale_eq_probLinearMap]
  rw [← probLinearMap_mul, hmat]

/-- Cholesky whitening matrix of the identity matrix is the identity. -/
theorem choleskyWhiten_one {n : ℕ} :
    Matrix.choleskyWhiten (Matrix.PosDef.one : (1 : Matrix (Fin n) (Fin n) ℝ).PosDef) = 1 := by
  have hprec : (1 : Matrix (Fin n) (Fin n) ℝ) =
      Matrix.choleskyPrecFactor (Matrix.PosDef.one : (1 : Matrix (Fin n) (Fin n) ℝ).PosDef) :=
    (Matrix.eq_choleskyPrecFactor_iff Matrix.PosDef.one).mpr
      ⟨Matrix.blockTriangular_diagonal _, fun _ ↦ by simp, by simp⟩
  rw [Matrix.choleskyWhiten_def, ← hprec, Matrix.transpose_one]

/-- Cholesky whitening fixes every measure in `ProbIdCov n`. -/
theorem isIdFixed_choleskyWhitenProc (n : ℕ) : IsIdFixedOnProbIdCov (choleskyWhitenProc n) := by
  intro μ hμ; rw [choleskyWhitenProc_apply]; by_cases hn : n = 0
  · subst hn; exact probMeasure_zero_eq _ _
  have : NeZero n := ⟨hn⟩; have hμpd := hasPosDefCov_of_mem_probIdCov hμ
  rw [choleskyWhitenMat_eq_choleskyWhiten hμpd,
    choleskyWhiten_congr hμ.2 hμpd.2 Matrix.PosDef.one, choleskyWhiten_one, probLinearMap_one]

/-- Scale stability of any linear whitening process of the form `F(P_μ) V_μ^{-1/2}`. -/
theorem isScaleStableOn_corrSelector {n : ℕ}
    (F : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) :
    IsScaleStableOn
      (linearWhitenProc fun μ ↦
        F (Matrix.covToCorr (TauCeti.covMatrix (μ : Measure (EuclidVec n)))) *
          Matrix.varDiagInvSqrt (TauCeti.covMatrix (μ : Measure (EuclidVec n))))
      {μ | MemLp id 2 (μ : Measure (EuclidVec n))} := fun q hq μ hμ ↦ by
  rw [linearWhitenProc_apply, linearWhitenProc_apply, covMatrix_probDiagScale q hμ,
    covToCorr_diagonal_conj hq, probDiagScale_eq_probLinearMap, ← probLinearMap_mul,
    Matrix.mul_assoc, varDiagInvSqrt_diagonal_conj_mul_diagonal hq]

/-- Repaired Theorem `thm:ZCAcorrSS`: canonical ZCA-cor whitening is scale stable on
`{μ | HasPosDefCov μ}` (using the canonical positive-definite inverse square root `P^{-1/2}`). -/
theorem isScaleStableOn_zcaCorrWhitenProc (n : ℕ) :
    IsScaleStableOn (zcaCorrWhitenProc n) {μ | HasPosDefCov μ} :=
  fun _ hq μ hμ ↦ isScaleStableOn_corrSelector (n := n) Matrix.posDefInvSqrt hq μ hμ.1

/-- Inverse-square-root diagonal scaling matrix of `1` is `1`. -/
theorem varDiagInvSqrt_one (n : ℕ) :
    Matrix.varDiagInvSqrt (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  ext i j; by_cases hij : i = j
  · subst hij; simp
  · simp [hij]
/-- Correlation matrix of the identity covariance matrix `1` is `1`. -/
theorem covToCorr_one (n : ℕ) :
    Matrix.covToCorr (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  simp [Matrix.covToCorr_def, varDiagInvSqrt_one]
/-- Positive-definite inverse square root of the identity matrix is `1`. -/
theorem posDefInvSqrt_one (n : ℕ) :
    Matrix.posDefInvSqrt (1 : Matrix (Fin n) (Fin n) ℝ) = 1 :=
  ((Matrix.PosDef.one.eq_posDefInvSqrt_iff Matrix.PosSemidef.one).mpr (by simp)).symm
/-- ZCA-cor whitening matrix of the identity matrix is `1`. -/
theorem zcaCorrWhiten_one (n : ℕ) :
    Matrix.zcaCorrWhiten (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  simp [Matrix.zcaCorrWhiten_def, covToCorr_one, posDefInvSqrt_one, varDiagInvSqrt_one]

/-- ZCA-cor whitening fixes every measure in `ProbIdCov n`. -/
theorem isIdFixed_zcaCorrWhitenProc (n : ℕ) : IsIdFixedOnProbIdCov (zcaCorrWhitenProc n) := by
  intro μ hμ
  rw [zcaCorrWhitenProc_apply, zcaCorrWhitenMat_def, hμ.2, zcaCorrWhiten_one, probLinearMap_one]

/-- Non-symmetric square roots `B` with `B * B = 1` need not satisfy the whitening condition
`B * 1 * Bᵀ = 1` and may map `stdGaussianProb 2` outside `ProbIdCov 2`. -/
theorem exists_nonSymm_sqrt_one_not_isWhiteningMatrix :
    ∃ B : Matrix (Fin 2) (Fin 2) ℝ, B * B = 1 ∧ ¬ Matrix.IsWhiteningMatrix 1 B ∧
        probLinearMap B (stdGaussianProb 2) ∉ ProbIdCov 2 := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 1 else if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then 0 else -1
  have hBB : B * B = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply, Fin.sum_univ_two]
  have hnotW : ¬ Matrix.IsWhiteningMatrix 1 B := fun hW ↦ by
    rw [Matrix.isWhiteningMatrix_iff, mul_one] at hW
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hW
    simp [B, Matrix.mul_apply, Fin.sum_univ_two] at h00
  refine ⟨B, hBB, hnotW, fun hmem ↦ hnotW ?_⟩
  have hcov := (mem_probIdCov_iff.mp hmem).2
  rwa [covMatrix_probLinearMap B (stdGaussianProb_mem_probIdCov 2).1,
    (stdGaussianProb_mem_probIdCov 2).2] at hcov

/-- Whitened divergence `D_S(μ, ν) = D(S(μ), S(ν))`. -/
def whitenedDiv {n : ℕ} (D : ProbDiv n) (S : WhiteningProc n) : ProbDiv n :=
  fun μ ν ↦ D (S μ) (S ν)
/-- Definitional unfolding of `whitenedDiv`. -/
theorem whitenedDiv_def {n : ℕ} (D : ProbDiv n) (S : WhiteningProc n) :
    whitenedDiv D S = fun μ ν ↦ D (S μ) (S ν) := by rfl
/-- Application formula for `whitenedDiv`. -/
@[grind =] theorem whitenedDiv_apply {n : ℕ} (D : ProbDiv n) (S : WhiteningProc n)
    (μ ν : ProbMeasure n) : whitenedDiv D S μ ν = D (S μ) (S ν) := by rfl

/-- Theorem `thm:scale_invariance_via_whitening`: any scale-stable whitening process `S` yields
a scale-invariant whitened divergence `D_S`. -/
theorem isScaleInvariantOn_whitenedDiv {n : ℕ} (D : ProbDiv n) {S : WhiteningProc n}
    {T : Set (ProbMeasure n)} (hS : IsScaleStableOn S T) :
    IsScaleInvariantOn (whitenedDiv D S) T := fun _ _ hq hq' μ hμ ν hν ↦ by
  rw [whitenedDiv_apply, whitenedDiv_apply, hS hq μ hμ, hS hq' ν hν]
/-- Cholesky-whitened divergences are scale invariant on `{μ | HasPosDefCov μ}`. -/
theorem isScaleInvariantOn_whitenedDiv_cholesky (n : ℕ) (D : ProbDiv n) :
    IsScaleInvariantOn (whitenedDiv D (choleskyWhitenProc n)) {μ | HasPosDefCov μ} :=
  isScaleInvariantOn_whitenedDiv D (isScaleStableOn_choleskyWhitenProc n)
/-- ZCA-cor-whitened divergences are scale invariant on `{μ | HasPosDefCov μ}`. -/
theorem isScaleInvariantOn_whitenedDiv_zcaCorr (n : ℕ) (D : ProbDiv n) :
    IsScaleInvariantOn (whitenedDiv D (zcaCorrWhitenProc n)) {μ | HasPosDefCov μ} :=
  isScaleInvariantOn_whitenedDiv D (isScaleStableOn_zcaCorrWhitenProc n)

end WhiteningProcesses

/-! ### Multivariate Gini bridges (Remark on `ℰ_1` and `ℰ^{l_1}_1`) -/

section MultivariateGiniBridges

/-- Multivariate Gini Mean Difference `GMD(μ, ν) = ∫ ‖x - y‖ dμ(x) dν(y)`. -/
def giniMeanDiffVec {n : ℕ} (μ ν : ProbMeasure n) : ℝ := energyCrossIntegral 1 μ ν
/-- Definitional unfolding of `giniMeanDiffVec`. -/
theorem giniMeanDiffVec_def {n : ℕ} (μ ν : ProbMeasure n) :
    giniMeanDiffVec μ ν = energyCrossIntegral 1 μ ν := by rfl

/-- Multivariate Mahalanobis Gini index `𝒢_T(μ)` (with Euclidean mean `m_μ` and `Σ_μ⁻¹`). -/
def mahalanobisGiniIndex {n : ℕ} (μ : ProbMeasure n) : ℝ :=
  (∫ p : EuclidVec n × EuclidVec n,
      Real.sqrt (ProbabilityTheory.mahalanobisForm
        (TauCeti.covMatrix (μ : Measure (EuclidVec n))) (p.1 - p.2))
      ∂((μ : Measure (EuclidVec n)).prod (μ : Measure (EuclidVec n)))) /
    (2 * Real.sqrt (ProbabilityTheory.mahalanobisForm
      (TauCeti.covMatrix (μ : Measure (EuclidVec n)))
      (∫ x, x ∂(μ : Measure (EuclidVec n)))))
/-- Definitional unfolding of `mahalanobisGiniIndex`. -/
theorem mahalanobisGiniIndex_def {n : ℕ} (μ : ProbMeasure n) : mahalanobisGiniIndex μ =
    (∫ p : EuclidVec n × EuclidVec n,
        Real.sqrt (ProbabilityTheory.mahalanobisForm
          (TauCeti.covMatrix (μ : Measure (EuclidVec n))) (p.1 - p.2))
        ∂((μ : Measure (EuclidVec n)).prod (μ : Measure (EuclidVec n)))) /
      (2 * Real.sqrt (ProbabilityTheory.mahalanobisForm
        (TauCeti.covMatrix (μ : Measure (EuclidVec n)))
        (∫ x, x ∂(μ : Measure (EuclidVec n))))) := by rfl

private lemma norm_toEuclideanCLM_eq_mahalanobis {n : ℕ}
    {S W : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (hW : Matrix.IsWhiteningMatrix S W)
    (x : EuclidVec n) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) W x‖ =
      Real.sqrt (ProbabilityTheory.mahalanobisForm S x) := by
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) W
  have hsq : ‖L x‖ ^ 2 = ProbabilityTheory.mahalanobisForm S x := by
    calc ‖L x‖ ^ 2 = ⟪L x, L x⟫ := (real_inner_self_eq_norm_sq _).symm
      _ = ⟪x, L.adjoint (L x)⟫ := (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
      _ = ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) (Wᵀ * W) x⟫ := by
          rw [Matrix.adjoint_toEuclideanCLM, Matrix.conjTranspose_eq_transpose_of_trivial,
            map_mul, mul_apply_eq_comp]
      _ = ProbabilityTheory.mahalanobisForm S x := by
          rw [(hS.isWhiteningMatrix_iff_transpose_mul_self_eq_inv).mp hW,
            Matrix.toEuclideanCLM_apply, ProbabilityTheory.mahalanobisForm_def]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

private lemma mahalanobis_mean_pos {n : ℕ} {μ : ProbMeasure n} (hμ : HasPosDefCov μ)
    (hm : ∫ x, x ∂(μ : Measure (EuclidVec n)) ≠ 0) :
    0 < Real.sqrt (ProbabilityTheory.mahalanobisForm
      (TauCeti.covMatrix (μ : Measure (EuclidVec n)))
      (∫ x, x ∂(μ : Measure (EuclidVec n)))) :=
  Real.sqrt_pos.mpr (ProbabilityTheory.mahalanobisForm_pos_of_ne_zero hμ.2 hm)

private lemma energyCrossIntegral_one_probLinearMap_self {n : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} {μ : ProbMeasure n} (hμ : HasPosDefCov μ)
    (hW : Matrix.IsWhiteningMatrix (TauCeti.covMatrix (μ : Measure (EuclidVec n))) W) :
    energyCrossIntegral 1 (probLinearMap W μ) (probLinearMap W μ) =
      ∫ p : EuclidVec n × EuclidVec n,
          Real.sqrt (ProbabilityTheory.mahalanobisForm
            (TauCeti.covMatrix (μ : Measure (EuclidVec n))) (p.1 - p.2))
        ∂((μ : Measure (EuclidVec n)).prod (μ : Measure (EuclidVec n))) := by
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) W
  have hm : AEStronglyMeasurable (fun p : EuclidVec n × EuclidVec n ↦ ‖p.1 - p.2‖ ^ (1 : ℝ))
      (((μ : Measure (EuclidVec n)).prod (μ : Measure (EuclidVec n))).map (Prod.map L L)) :=
    ((measurable_fst.sub measurable_snd).norm.pow_const 1).aestronglyMeasurable
  rw [energyCrossIntegral_def, probLinearMap_toMeasure,
    Measure.map_prod_map _ _ L.continuous.measurable L.continuous.measurable,
    integral_map (by fun_prop) hm]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  simp only [Prod.map_fst, Prod.map_snd, Real.rpow_one, ← L.map_sub]
  exact norm_toEuclideanCLM_eq_mahalanobis hμ.2 hW (p.1 - p.2)

/-- Repaired Multivariate Gini bridge for `rawEnergyQuadForm 1` (= squared whitened `ℰ_1`
energy distance) under any linear whitening selector `W` (with single whitening `S μ`, `S ν`
and nonzero-mean guards avoiding division by zero). -/
theorem rawEnergyQuadForm_one_linearWhitenProc_eq_mahalanobisGiniIndex {n : ℕ}
    (W : ProbMeasure n → Matrix (Fin n) (Fin n) ℝ) {μ ν : ProbMeasure n}
    (hμ : HasPosDefCov μ) (hν : HasPosDefCov ν)
    (hWμ : Matrix.IsWhiteningMatrix (TauCeti.covMatrix (μ : Measure (EuclidVec n))) (W μ))
    (hWν : Matrix.IsWhiteningMatrix (TauCeti.covMatrix (ν : Measure (EuclidVec n))) (W ν))
    (hmμ : ∫ x, x ∂(μ : Measure (EuclidVec n)) ≠ 0)
    (hmν : ∫ x, x ∂(ν : Measure (EuclidVec n)) ≠ 0) :
    rawEnergyQuadForm 1 (linearWhitenProc W μ) (linearWhitenProc W ν) =
      2 * giniMeanDiffVec (linearWhitenProc W μ) (linearWhitenProc W ν) -
        2 * Real.sqrt (ProbabilityTheory.mahalanobisForm
          (TauCeti.covMatrix (μ : Measure (EuclidVec n)))
          (∫ x, x ∂(μ : Measure (EuclidVec n)))) * mahalanobisGiniIndex μ -
        2 * Real.sqrt (ProbabilityTheory.mahalanobisForm
          (TauCeti.covMatrix (ν : Measure (EuclidVec n)))
          (∫ x, x ∂(ν : Measure (EuclidVec n)))) * mahalanobisGiniIndex ν := by
  have hdenμ : 2 * Real.sqrt _ ≠ 0 := mul_ne_zero two_ne_zero (mahalanobis_mean_pos hμ hmμ).ne'
  have hdenν : 2 * Real.sqrt _ ≠ 0 := mul_ne_zero two_ne_zero (mahalanobis_mean_pos hν hmν).ne'
  rw [rawEnergyQuadForm_def, energySign_one, one_mul, giniMeanDiffVec_def, linearWhitenProc_apply,
    linearWhitenProc_apply, energyCrossIntegral_one_probLinearMap_self hμ hWμ,
    energyCrossIntegral_one_probLinearMap_self hν hWν, mahalanobisGiniIndex_def,
    mahalanobisGiniIndex_def, mul_div_cancel₀ _ hdenμ, mul_div_cancel₀ _ hdenν]

/-- Multivariate Gini bridge for `rawEnergyQuadForm 1` under ZCA-cor whitening. -/
theorem rawEnergyQuadForm_one_zcaCorr_eq_mahalanobisGiniIndex {n : ℕ}
    {μ ν : ProbMeasure n} (hμ : HasPosDefCov μ) (hν : HasPosDefCov ν)
    (hmμ : ∫ x, x ∂(μ : Measure (EuclidVec n)) ≠ 0)
    (hmν : ∫ x, x ∂(ν : Measure (EuclidVec n)) ≠ 0) :
    rawEnergyQuadForm 1 (zcaCorrWhitenProc n μ) (zcaCorrWhitenProc n ν) =
      2 * giniMeanDiffVec (zcaCorrWhitenProc n μ) (zcaCorrWhitenProc n ν) -
        2 * Real.sqrt (ProbabilityTheory.mahalanobisForm
          (TauCeti.covMatrix (μ : Measure (EuclidVec n)))
          (∫ x, x ∂(μ : Measure (EuclidVec n)))) * mahalanobisGiniIndex μ -
        2 * Real.sqrt (ProbabilityTheory.mahalanobisForm
          (TauCeti.covMatrix (ν : Measure (EuclidVec n)))
          (∫ x, x ∂(ν : Measure (EuclidVec n)))) * mahalanobisGiniIndex ν :=
  rawEnergyQuadForm_one_linearWhitenProc_eq_mahalanobisGiniIndex zcaCorrWhitenMat hμ hν
    (hμ.2.zcaCorrWhiten_spec).1 (hν.2.zcaCorrWhiten_spec).1 hmμ hmν

/-- Multivariate Gini bridge for `rawEnergyQuadForm 1` under Cholesky whitening. -/
theorem rawEnergyQuadForm_one_cholesky_eq_mahalanobisGiniIndex {n : ℕ} [NeZero n]
    {μ ν : ProbMeasure n} (hμ : HasPosDefCov μ) (hν : HasPosDefCov ν)
    (hmμ : ∫ x, x ∂(μ : Measure (EuclidVec n)) ≠ 0)
    (hmν : ∫ x, x ∂(ν : Measure (EuclidVec n)) ≠ 0) :
    rawEnergyQuadForm 1 (choleskyWhitenProc n μ) (choleskyWhitenProc n ν) =
      2 * giniMeanDiffVec (choleskyWhitenProc n μ) (choleskyWhitenProc n ν) -
        2 * Real.sqrt (ProbabilityTheory.mahalanobisForm
          (TauCeti.covMatrix (μ : Measure (EuclidVec n)))
          (∫ x, x ∂(μ : Measure (EuclidVec n)))) * mahalanobisGiniIndex μ -
        2 * Real.sqrt (ProbabilityTheory.mahalanobisForm
          (TauCeti.covMatrix (ν : Measure (EuclidVec n)))
          (∫ x, x ∂(ν : Measure (EuclidVec n)))) * mahalanobisGiniIndex ν :=
  rawEnergyQuadForm_one_linearWhitenProc_eq_mahalanobisGiniIndex choleskyWhitenMat hμ hν
    (by rw [choleskyWhitenMat_eq_choleskyWhiten hμ]; exact (hμ.2.choleskyWhiten_spec).1)
    (by rw [choleskyWhitenMat_eq_choleskyWhiten hν]; exact (hν.2.choleskyWhiten_spec).1) hmμ hmν

/-- Cross `l₁`-energy integral `∫ |x - y|_{l_1}^α dμ(x) dν(y)`. -/
def energyCrossL1Integral {n : ℕ} (α : ℝ) (μ ν : ProbMeasure n) : ℝ :=
  ∫ p : EuclidVec n × EuclidVec n, EuclideanSpace.l1Norm (p.1 - p.2) ^ α
    ∂((μ : Measure (EuclidVec n)).prod (ν : Measure (EuclidVec n)))
/-- Definitional unfolding of `energyCrossL1Integral`. -/
theorem energyCrossL1Integral_def {n : ℕ} (α : ℝ) (μ ν : ProbMeasure n) :
    energyCrossL1Integral α μ ν =
      ∫ p : EuclidVec n × EuclidVec n, EuclideanSpace.l1Norm (p.1 - p.2) ^ α
        ∂((μ : Measure (EuclidVec n)).prod (ν : Measure (EuclidVec n))) := by rfl

/-- Signed `l₁`-energy quadratic form `ℰ^{l_1}_α`. -/
def rawEnergyL1QuadForm {n : ℕ} (α : ℝ) (μ ν : ProbMeasure n) : ℝ :=
  energySign α * (2 * energyCrossL1Integral α μ ν -
    energyCrossL1Integral α μ μ - energyCrossL1Integral α ν ν)
/-- Definitional unfolding of `rawEnergyL1QuadForm`. -/
theorem rawEnergyL1QuadForm_def {n : ℕ} (α : ℝ) (μ ν : ProbMeasure n) :
    rawEnergyL1QuadForm α μ ν = energySign α * (2 * energyCrossL1Integral α μ ν -
      energyCrossL1Integral α μ μ - energyCrossL1Integral α ν ν) := by rfl

/-- Coordinate marginal `μ_i ∈ 𝒫(ℝ)` obtained by projecting onto the `i`-th coordinate. -/
def coordMarginal {n : ℕ} (i : Fin n) (μ : ProbMeasure n) : ProbMeasure 1 :=
  ⟨(μ : Measure (EuclidVec n)).map (fun x ↦ x i • EuclideanSpace.single (0 : Fin 1) 1),
    (Measure.isProbabilityMeasure_map_iff (Continuous.aemeasurable (by fun_prop))).mpr
      inferInstance⟩
/-- Underlying measure of the `i`-th coordinate marginal `coordMarginal i μ`. -/
@[simp, grind =]
theorem coordMarginal_toMeasure {n : ℕ} (i : Fin n) (μ : ProbMeasure n) :
    (coordMarginal i μ : Measure (EuclidVec 1)) = (μ : Measure (EuclidVec n)).map
      (fun x : EuclidVec n ↦ x i • EuclideanSpace.single (0 : Fin 1) 1) := by rfl

/-- Multivariate `l₁` Gini index `𝒢_{l_1}(S, μ)` associated to a whitening process `S`. -/
def l1GiniIndex {n : ℕ} (S : WhiteningProc n) (μ : ProbMeasure n) : ℝ :=
  energyCrossL1Integral 1 (S μ) (S μ) /
    (2 * EuclideanSpace.l1Norm (∫ x, x ∂(S μ : Measure (EuclidVec n))))
/-- Definitional unfolding of `l1GiniIndex`. -/
theorem l1GiniIndex_def {n : ℕ} (S : WhiteningProc n) (μ : ProbMeasure n) :
    l1GiniIndex S μ = energyCrossL1Integral 1 (S μ) (S μ) /
      (2 * EuclideanSpace.l1Norm (∫ x, x ∂(S μ : Measure (EuclidVec n)))) := by rfl

/-- Positivity of whitened `l₁`-mean and integral formula for `l1GiniIndex`. -/
theorem l1GiniIndex_linearWhitenProc_eq {n : ℕ}
    (W : ProbMeasure n → Matrix (Fin n) (Fin n) ℝ) {μ : ProbMeasure n} (hμ : HasRealMoment 1 μ)
    (hW : IsUnit (W μ)) (hm_ne : ∫ x, x ∂(μ : Measure (EuclidVec n)) ≠ 0) :
    0 < EuclideanSpace.l1Norm
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (W μ) (∫ x, x ∂(μ : Measure (EuclidVec n)))) ∧
      l1GiniIndex (linearWhitenProc W) μ =
        (∫ p : EuclidVec n × EuclidVec n,
            EuclideanSpace.l1Norm (Matrix.toEuclideanCLM (𝕜 := ℝ) (W μ) (p.1 - p.2))
            ∂((μ : Measure (EuclidVec n)).prod (μ : Measure (EuclidVec n)))) /
          (2 * EuclideanSpace.l1Norm (Matrix.toEuclideanCLM (𝕜 := ℝ) (W μ)
            (∫ x, x ∂(μ : Measure (EuclidVec n))))) := by
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) (W μ)
  have hint_id : Integrable (fun x : EuclidVec n ↦ x) (μ : Measure (EuclidVec n)) :=
    (integrable_norm_iff aestronglyMeasurable_id).mp (by simpa using hasRealMoment_iff.mp hμ)
  have hmean : ∫ y, y ∂(linearWhitenProc W μ : Measure (EuclidVec n)) =
      L (∫ x, x ∂(μ : Measure (EuclidVec n))) := by
    rw [linearWhitenProc_apply, probLinearMap_toMeasure,
      integral_map (f := fun y : EuclidVec n ↦ y) L.continuous.aemeasurable
        aestronglyMeasurable_id, L.integral_comp_comm hint_id]
  have hdet : (W μ).det ≠ 0 := (Matrix.isUnit_iff_isUnit_det (W μ)).mp hW |>.ne_zero
  have hne : L (∫ x, x ∂(μ : Measure (EuclidVec n))) ≠ 0 := fun hz ↦
    hm_ne ((Matrix.toEuclideanCLE (W μ) hdet).map_eq_zero_iff.mp (by
      simpa only [Matrix.toEuclideanCLE_apply, ← Matrix.toEuclideanCLM_apply] using hz))
  have hl1_pos : 0 < EuclideanSpace.l1Norm (L (∫ x, x ∂(μ : Measure (EuclidVec n)))) :=
    lt_of_le_of_ne (EuclideanSpace.l1Norm_nonneg _)
      (fun h ↦ hne ((EuclideanSpace.l1Norm_eq_zero_iff _).mp h.symm))
  have hm : AEStronglyMeasurable
      (fun p : EuclidVec n × EuclidVec n ↦ EuclideanSpace.l1Norm (p.1 - p.2) ^ (1 : ℝ))
      (((μ : Measure (EuclidVec n)).prod (μ : Measure (EuclidVec n))).map (Prod.map L L)) :=
    (Continuous.rpow (by fun_prop) continuous_const
      (fun _ ↦ Or.inr zero_lt_one)).aestronglyMeasurable
  have hcross : energyCrossL1Integral 1 (linearWhitenProc W μ) (linearWhitenProc W μ) =
      ∫ p : EuclidVec n × EuclidVec n, EuclideanSpace.l1Norm (L (p.1 - p.2))
        ∂((μ : Measure (EuclidVec n)).prod (μ : Measure (EuclidVec n))) := by
    rw [energyCrossL1Integral_def, linearWhitenProc_apply, probLinearMap_toMeasure,
      Measure.map_prod_map _ _ L.continuous.measurable L.continuous.measurable,
      integral_map (by fun_prop) hm]
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    simp only [Prod.map_fst, Prod.map_snd, Real.rpow_one, ← L.map_sub]
  exact ⟨hl1_pos, by rw [l1GiniIndex_def, hmean, hcross]⟩

/-- Decomposition of `energyCrossL1Integral 1` as a sum of 1D Gini mean differences. -/
theorem energyCrossL1Integral_one_eq_sum_giniMeanDiff1D {n : ℕ} {μ ν : ProbMeasure n}
    (hμ : HasRealMoment 1 μ) (hν : HasRealMoment 1 ν) : energyCrossL1Integral 1 μ ν =
      ∑ i : Fin n, giniMeanDiff1D (coordMarginal i μ) (coordMarginal i ν) := by
  have hint_coord (ρ : ProbMeasure n) (hρ : HasRealMoment 1 ρ) (i : Fin n) :
      Integrable (fun x : EuclidVec n ↦ x i) (ρ : Measure (EuclidVec n)) :=
    (hasRealMoment_iff.mp hρ).mono' (by fun_prop) (.of_forall fun x ↦ by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i)
  have hint_diff (i : Fin n) : Integrable (fun p : EuclidVec n × EuclidVec n ↦ |p.1 i - p.2 i|)
      ((μ : Measure (EuclidVec n)).prod (ν : Measure (EuclidVec n))) :=
    (((hint_coord μ hμ i).comp_fst (ν := (ν : Measure (EuclidVec n)))).sub
      ((hint_coord ν hν i).comp_snd (μ := (μ : Measure (EuclidVec n))))).norm
  have hterm (i : Fin n) : giniMeanDiff1D (coordMarginal i μ) (coordMarginal i ν) =
      ∫ p : EuclidVec n × EuclidVec n, |p.1 i - p.2 i|
        ∂((μ : Measure (EuclidVec n)).prod (ν : Measure (EuclidVec n))) := by
    let e0 : EuclidVec 1 := EuclideanSpace.single (0 : Fin 1) 1
    let πi : EuclidVec n → EuclidVec 1 := fun x ↦ x i • e0
    have hm : AEStronglyMeasurable (fun p : EuclidVec 1 × EuclidVec 1 ↦ ‖p.1 - p.2‖ ^ (1 : ℝ))
        (((μ : Measure (EuclidVec n)).prod (ν : Measure (EuclidVec n))).map (Prod.map πi πi)) :=
      ((measurable_fst.sub measurable_snd).norm.pow_const 1).aestronglyMeasurable
    rw [giniMeanDiff1D_def, energyCrossIntegral_def, coordMarginal_toMeasure,
      coordMarginal_toMeasure, Measure.map_prod_map _ _ (by fun_prop : Continuous πi).measurable
        (by fun_prop : Continuous πi).measurable, integral_map (by fun_prop) hm]
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    simp only [Prod.map_fst, Prod.map_snd, Real.rpow_one, πi, ← sub_smul, norm_smul,
      Real.norm_eq_abs, show ‖e0‖ = 1 by simp [e0], mul_one]
  simp_rw [hterm]
  rw [energyCrossL1Integral_def,
    ← integral_finsetSum (Finset.univ : Finset (Fin n)) fun i _ ↦ hint_diff i]
  exact integral_congr_ae (.of_forall fun p ↦ by simp [EuclideanSpace.l1Norm_def])

/-- Bridge relating whitened `rawEnergyL1QuadForm 1` to 1D Gini terms and `l1GiniIndex`. -/
theorem rawEnergyL1QuadForm_one_whitened_eq_l1GiniIndex {n : ℕ} (S : WhiteningProc n)
    {μ ν : ProbMeasure n} (hSμ : HasRealMoment 1 (S μ)) (hSν : HasRealMoment 1 (S ν))
    (hmμ : ∫ x, x ∂(S μ : Measure (EuclidVec n)) ≠ 0)
    (hmν : ∫ x, x ∂(S ν : Measure (EuclidVec n)) ≠ 0) : rawEnergyL1QuadForm 1 (S μ) (S ν) =
      2 * ∑ i : Fin n, giniMeanDiff1D (coordMarginal i (S μ)) (coordMarginal i (S ν)) -
        2 * EuclideanSpace.l1Norm (∫ x, x ∂(S μ : Measure (EuclidVec n))) * l1GiniIndex S μ -
        2 * EuclideanSpace.l1Norm (∫ x, x ∂(S ν : Measure (EuclidVec n))) * l1GiniIndex S ν := by
  have hdenμ : 2 * EuclideanSpace.l1Norm _ ≠ 0 :=
    mul_ne_zero two_ne_zero (fun h ↦ hmμ ((EuclideanSpace.l1Norm_eq_zero_iff _).mp h))
  have hdenν : 2 * EuclideanSpace.l1Norm _ ≠ 0 :=
    mul_ne_zero two_ne_zero (fun h ↦ hmν ((EuclideanSpace.l1Norm_eq_zero_iff _).mp h))
  rw [rawEnergyL1QuadForm_def, energySign_one, one_mul,
    energyCrossL1Integral_one_eq_sum_giniMeanDiff1D hSμ hSν,
    l1GiniIndex_def, l1GiniIndex_def, mul_div_cancel₀ _ hdenμ, mul_div_cancel₀ _ hdenν]

private lemma hasRealMoment_one_of_mem_probIdCov {n : ℕ} {ρ : ProbMeasure n}
    (hρ : ρ ∈ ProbIdCov n) : HasRealMoment 1 ρ :=
  (hasRealMoment_two_iff_memLp_id.mpr hρ.1).mono zero_le_one (by norm_num)

private lemma integral_linearWhitenProc_ne_zero {n : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} {μ : ProbMeasure n} (hμ : HasPosDefCov μ)
    (hW : Matrix.IsWhiteningMatrix (TauCeti.covMatrix (μ : Measure (EuclidVec n))) W)
    (hm : ∫ x, x ∂(μ : Measure (EuclidVec n)) ≠ 0) :
    ∫ x, x ∂(probLinearMap W μ : Measure (EuclidVec n)) ≠ 0 := by
  have hint : Integrable (fun x : EuclidVec n ↦ x) (μ : Measure (EuclidVec n)) :=
    hμ.1.integrable one_le_two
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) W
  rw [probLinearMap_toMeasure, integral_map (f := fun y : EuclidVec n ↦ y)
      L.continuous.aemeasurable aestronglyMeasurable_id, L.integral_comp_comm hint]
  have hdet : W.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det W).mp hW.isUnit_left |>.ne_zero
  intro hz
  exact hm ((Matrix.toEuclideanCLE W hdet).map_eq_zero_iff.mp (by
    simpa only [Matrix.toEuclideanCLE_apply, ← Matrix.toEuclideanCLM_apply] using hz))

/-- Multivariate `l₁` Gini bridge for `rawEnergyL1QuadForm 1` under linear whitening. -/
theorem rawEnergyL1QuadForm_one_linearWhitenProc_eq_l1GiniIndex {n : ℕ}
    (W : ProbMeasure n → Matrix (Fin n) (Fin n) ℝ) {μ ν : ProbMeasure n}
    (hμ : HasPosDefCov μ) (hν : HasPosDefCov ν)
    (hWμ : Matrix.IsWhiteningMatrix (TauCeti.covMatrix (μ : Measure (EuclidVec n))) (W μ))
    (hWν : Matrix.IsWhiteningMatrix (TauCeti.covMatrix (ν : Measure (EuclidVec n))) (W ν))
    (hmμ : ∫ x, x ∂(μ : Measure (EuclidVec n)) ≠ 0)
    (hmν : ∫ x, x ∂(ν : Measure (EuclidVec n)) ≠ 0) :
    rawEnergyL1QuadForm 1 (linearWhitenProc W μ) (linearWhitenProc W ν) =
      2 * ∑ i : Fin n, giniMeanDiff1D (coordMarginal i (linearWhitenProc W μ))
          (coordMarginal i (linearWhitenProc W ν)) -
        2 * EuclideanSpace.l1Norm
            (∫ x, x ∂(linearWhitenProc W μ : Measure (EuclidVec n))) *
          l1GiniIndex (linearWhitenProc W) μ -
        2 * EuclideanSpace.l1Norm
            (∫ x, x ∂(linearWhitenProc W ν : Measure (EuclidVec n))) *
          l1GiniIndex (linearWhitenProc W) ν :=
  rawEnergyL1QuadForm_one_whitened_eq_l1GiniIndex (linearWhitenProc W)
    (hasRealMoment_one_of_mem_probIdCov
      (probLinearMap_mem_probIdCov_of_isWhiteningMatrix hμ.1 hWμ))
    (hasRealMoment_one_of_mem_probIdCov
      (probLinearMap_mem_probIdCov_of_isWhiteningMatrix hν.1 hWν))
    (integral_linearWhitenProc_ne_zero hμ hWμ hmμ) (integral_linearWhitenProc_ne_zero hν hWν hmν)

/-- Multivariate `l₁` Gini bridge for `rawEnergyL1QuadForm 1` under ZCA-cor whitening. -/
theorem rawEnergyL1QuadForm_one_zcaCorr_eq_l1GiniIndex {n : ℕ} {μ ν : ProbMeasure n}
    (hμ : HasPosDefCov μ) (hν : HasPosDefCov ν)
    (hmμ : ∫ x, x ∂(μ : Measure (EuclidVec n)) ≠ 0)
    (hmν : ∫ x, x ∂(ν : Measure (EuclidVec n)) ≠ 0) :
    rawEnergyL1QuadForm 1 (zcaCorrWhitenProc n μ) (zcaCorrWhitenProc n ν) =
      2 * ∑ i : Fin n, giniMeanDiff1D (coordMarginal i (zcaCorrWhitenProc n μ))
          (coordMarginal i (zcaCorrWhitenProc n ν)) -
        2 * EuclideanSpace.l1Norm
            (∫ x, x ∂(zcaCorrWhitenProc n μ : Measure (EuclidVec n))) *
          l1GiniIndex (zcaCorrWhitenProc n) μ -
        2 * EuclideanSpace.l1Norm
            (∫ x, x ∂(zcaCorrWhitenProc n ν : Measure (EuclidVec n))) *
          l1GiniIndex (zcaCorrWhitenProc n) ν :=
  rawEnergyL1QuadForm_one_linearWhitenProc_eq_l1GiniIndex zcaCorrWhitenMat hμ hν
    (hμ.2.zcaCorrWhiten_spec).1 (hν.2.zcaCorrWhiten_spec).1 hmμ hmν

/-- Multivariate `l₁` Gini bridge for `rawEnergyL1QuadForm 1` under Cholesky whitening. -/
theorem rawEnergyL1QuadForm_one_cholesky_eq_l1GiniIndex {n : ℕ} [NeZero n]
    {μ ν : ProbMeasure n} (hμ : HasPosDefCov μ) (hν : HasPosDefCov ν)
    (hmμ : ∫ x, x ∂(μ : Measure (EuclidVec n)) ≠ 0)
    (hmν : ∫ x, x ∂(ν : Measure (EuclidVec n)) ≠ 0) :
    rawEnergyL1QuadForm 1 (choleskyWhitenProc n μ) (choleskyWhitenProc n ν) =
      2 * ∑ i : Fin n, giniMeanDiff1D (coordMarginal i (choleskyWhitenProc n μ))
          (coordMarginal i (choleskyWhitenProc n ν)) -
        2 * EuclideanSpace.l1Norm
            (∫ x, x ∂(choleskyWhitenProc n μ : Measure (EuclidVec n))) *
          l1GiniIndex (choleskyWhitenProc n) μ -
        2 * EuclideanSpace.l1Norm
            (∫ x, x ∂(choleskyWhitenProc n ν : Measure (EuclidVec n))) *
          l1GiniIndex (choleskyWhitenProc n) ν :=
  rawEnergyL1QuadForm_one_linearWhitenProc_eq_l1GiniIndex choleskyWhitenMat hμ hν
    (by rw [choleskyWhitenMat_eq_choleskyWhiten hμ]; exact (hμ.2.choleskyWhiten_spec).1)
    (by rw [choleskyWhitenMat_eq_choleskyWhiten hν]; exact (hν.2.choleskyWhiten_spec).1) hmμ hmν

end MultivariateGiniBridges

/-! ### Quotient space, metric, equivalence preservation, and Zolotarev sub-additivity -/

section QuotientMetricAndZolotarev

/-- Equivalence relation `μ ~_S ν ↔ S μ = S ν` on positive-definite covariance measures. -/
def whitenSetoid {n : ℕ} (S : WhiteningProc n) :
    Setoid {μ : ProbMeasure n // HasPosDefCov μ} where
  r μ ν := S μ.1 = S ν.1
  iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩
/-- Characterization of the whitening equivalence relation `whitenSetoid S`. -/
@[simp] theorem whitenSetoid_r {n : ℕ} (S : WhiteningProc n)
    (μ ν : {μ : ProbMeasure n // HasPosDefCov μ}) : (whitenSetoid S).r μ ν ↔ S μ.1 = S ν.1 :=
  Iff.rfl

/-- Theorem `thm:equivsims`: canonical bijection `𝒫₊(ℝⁿ) / ~_S ≃ 𝒫_Id(ℝⁿ)` whenever `S` maps
into `ProbIdCov n` and fixes `ProbIdCov n` pointwise. -/
def whitenQuotientEquiv {n : ℕ} {S : WhiteningProc n}
    (hW : IsWhiteningOn S {μ | HasPosDefCov μ}) (hId : IsIdFixedOnProbIdCov S) :
    Quotient (whitenSetoid S) ≃ ProbIdCov n where
  toFun := Quotient.lift (fun μ ↦ ⟨S μ.1, hW μ.1 μ.2⟩) fun _ _ h ↦ Subtype.ext h
  invFun μ := Quotient.mk (whitenSetoid S) ⟨μ.1, hasPosDefCov_of_mem_probIdCov μ.2⟩
  left_inv x := Quotient.inductionOn x fun μ ↦ Quotient.sound (hId (S μ.1) (hW μ.1 μ.2))
  right_inv μ := Subtype.ext (hId μ.1 μ.2)
/-- Forward evaluation of `whitenQuotientEquiv` on quotient classes. -/
@[simp] theorem whitenQuotientEquiv_mk {n : ℕ} {S : WhiteningProc n}
    (hW : IsWhiteningOn S {μ | HasPosDefCov μ}) (hId : IsIdFixedOnProbIdCov S)
    (μ : {μ : ProbMeasure n // HasPosDefCov μ}) :
    whitenQuotientEquiv hW hId (Quotient.mk (whitenSetoid S) μ) = ⟨S μ.1, hW μ.1 μ.2⟩ := by rfl
/-- Inverse evaluation of `whitenQuotientEquiv` on `ProbIdCov n`. -/
@[simp] theorem whitenQuotientEquiv_symm_apply {n : ℕ} {S : WhiteningProc n}
    (hW : IsWhiteningOn S {μ | HasPosDefCov μ}) (hId : IsIdFixedOnProbIdCov S)
    (μ : ProbIdCov n) : (whitenQuotientEquiv hW hId).symm μ =
      Quotient.mk (whitenSetoid S) ⟨μ.1, hasPosDefCov_of_mem_probIdCov μ.2⟩ := by rfl

/-- Quotient distance induced by `whitenedDiv D S` on `Quotient (whitenSetoid S)`. -/
def whitenedQuotientDist {n : ℕ} (D : ProbDiv n) (S : WhiteningProc n) :
    Quotient (whitenSetoid S) → Quotient (whitenSetoid S) → ℝ :=
  Quotient.lift₂ (fun μ ν ↦ whitenedDiv D S μ.1 ν.1) fun _ _ _ _ h₁ h₂ ↦ by
    rw [whitenedDiv_apply, whitenedDiv_apply, h₁, h₂]
/-- Quotient distance `whitenedQuotientDist D S` evaluated on equivalence classes. -/
@[simp] theorem whitenedQuotientDist_mk {n : ℕ} (D : ProbDiv n) (S : WhiteningProc n)
    (μ ν : {μ : ProbMeasure n // HasPosDefCov μ}) : whitenedQuotientDist D S
      (Quotient.mk (whitenSetoid S) μ) (Quotient.mk (whitenSetoid S) ν) =
      whitenedDiv D S μ.1 ν.1 := by rfl
/-- Quotient distance agrees with `D` on `ProbIdCov n` when `S` fixes `ProbIdCov n`. -/
theorem whitenedQuotientDist_eq_div_on_probIdCov {n : ℕ} {D : ProbDiv n} {S : WhiteningProc n}
    (hId : IsIdFixedOnProbIdCov S) {μ ν : ProbMeasure n} (hμ : μ ∈ ProbIdCov n)
    (hν : ν ∈ ProbIdCov n) : whitenedQuotientDist D S
      (Quotient.mk (whitenSetoid S) ⟨μ, hasPosDefCov_of_mem_probIdCov hμ⟩)
      (Quotient.mk (whitenSetoid S) ⟨ν, hasPosDefCov_of_mem_probIdCov hν⟩) = D μ ν := by
  rw [whitenedQuotientDist_mk, whitenedDiv_apply, hId μ hμ, hId ν hν]
/-- Nonnegativity of `whitenedQuotientDist D S` when `D` is a metric on `ProbIdCov n`. -/
theorem whitenedQuotientDist_nonneg {n : ℕ} {D : ProbDiv n} {S : WhiteningProc n}
    (hD : IsDivMetricOn D (ProbIdCov n)) (hW : IsWhiteningOn S {μ | HasPosDefCov μ})
    (x y : Quotient (whitenSetoid S)) : 0 ≤ whitenedQuotientDist D S x y :=
  Quotient.inductionOn₂ x y fun μ ν ↦ hD.nonneg _ (hW μ.1 μ.2) _ (hW ν.1 ν.2)
/-- Reflexivity (`dist x x = 0`) of `whitenedQuotientDist D S`. -/
theorem whitenedQuotientDist_self {n : ℕ} {D : ProbDiv n} {S : WhiteningProc n}
    (hD : IsDivMetricOn D (ProbIdCov n)) (hW : IsWhiteningOn S {μ | HasPosDefCov μ})
    (x : Quotient (whitenSetoid S)) : whitenedQuotientDist D S x x = 0 :=
  Quotient.inductionOn x fun μ ↦ (hD.eq_zero_iff _ (hW μ.1 μ.2) _ (hW μ.1 μ.2)).mpr rfl
/-- Symmetry of `whitenedQuotientDist D S`. -/
theorem whitenedQuotientDist_symm {n : ℕ} {D : ProbDiv n} {S : WhiteningProc n}
    (hD : IsDivMetricOn D (ProbIdCov n)) (hW : IsWhiteningOn S {μ | HasPosDefCov μ})
    (x y : Quotient (whitenSetoid S)) :
    whitenedQuotientDist D S x y = whitenedQuotientDist D S y x :=
  Quotient.inductionOn₂ x y fun μ ν ↦ hD.symm _ (hW μ.1 μ.2) _ (hW ν.1 ν.2)
/-- Triangle inequality for `whitenedQuotientDist D S`. -/
theorem whitenedQuotientDist_triangle {n : ℕ} {D : ProbDiv n} {S : WhiteningProc n}
    (hD : IsDivMetricOn D (ProbIdCov n)) (hW : IsWhiteningOn S {μ | HasPosDefCov μ})
    (x y z : Quotient (whitenSetoid S)) :
    whitenedQuotientDist D S x z ≤ whitenedQuotientDist D S x y + whitenedQuotientDist D S y z :=
  Quotient.inductionOn₃ x y z fun μ ν ζ ↦
    hD.triangle _ (hW μ.1 μ.2) _ (hW ζ.1 ζ.2) _ (hW ν.1 ν.2)
/-- Definiteness (`dist x y = 0 ↔ x = y`) of `whitenedQuotientDist D S`. -/
theorem whitenedQuotientDist_eq_zero_iff {n : ℕ} {D : ProbDiv n} {S : WhiteningProc n}
    (hD : IsDivMetricOn D (ProbIdCov n)) (hW : IsWhiteningOn S {μ | HasPosDefCov μ})
    {x y : Quotient (whitenSetoid S)} : whitenedQuotientDist D S x y = 0 ↔ x = y := by
  refine Quotient.inductionOn₂ x y fun μ ν ↦ ?_
  rw [whitenedQuotientDist_mk, whitenedDiv_apply, hD.eq_zero_iff _ (hW μ.1 μ.2) _ (hW ν.1 ν.2),
    Quotient.eq]; rfl

/-- Explicit `MetricSpace` on `Quotient (whitenSetoid S)` induced by a metric `D` on
`ProbIdCov n` (kept as a `def` rather than a global `instance`). -/
@[instance_reducible]
def whitenQuotientMetricSpace {n : ℕ} {D : ProbDiv n} {S : WhiteningProc n}
    (hD : IsDivMetricOn D (ProbIdCov n)) (hW : IsWhiteningOn S {μ | HasPosDefCov μ}) :
    MetricSpace (Quotient (whitenSetoid S)) where
  dist := whitenedQuotientDist D S
  dist_self := whitenedQuotientDist_self hD hW
  dist_comm := whitenedQuotientDist_symm hD hW
  dist_triangle := whitenedQuotientDist_triangle hD hW
  eq_of_dist_eq_zero h := (whitenedQuotientDist_eq_zero_iff hD hW).mp h

/-- Equivalence preservation (Theorem L2920): if `D` and `D'` are power-law equivalent on
`ProbIdCov n`, then `whitenedDiv D S` and `whitenedDiv D' S` are equivalent on any domain `T`
mapped into `ProbIdCov n` by `S`. -/
theorem isDivEquivOn_whitenedDiv {n : ℕ} {D D' : ProbDiv n} {S : WhiteningProc n}
    {T : Set (ProbMeasure n)} (heq : IsDivEquivOn D D' (ProbIdCov n))
    (hW : IsWhiteningOn S T) : IsDivEquivOn (whitenedDiv D S) (whitenedDiv D' S) T := by
  rcases heq with ⟨c_l, c_u, r, s, hcl, hcu, hr, hs, hbd⟩
  exact ⟨c_l, c_u, r, s, hcl, hcu, hr, hs, fun μ hμ ν hν ↦ hbd (S μ) (hW μ hμ) (S ν) (hW ν hν)⟩
/-- Cholesky whitening preserves power-law divergence equivalence on `{μ | HasPosDefCov μ}`. -/
theorem isDivEquivOn_whitenedDiv_cholesky {n : ℕ} {D D' : ProbDiv n}
    (heq : IsDivEquivOn D D' (ProbIdCov n)) : IsDivEquivOn
      (whitenedDiv D (choleskyWhitenProc n)) (whitenedDiv D' (choleskyWhitenProc n))
      {μ | HasPosDefCov μ} := isDivEquivOn_whitenedDiv heq (isWhiteningOn_choleskyWhitenProc n)
/-- ZCA-cor whitening preserves power-law divergence equivalence on `{μ | HasPosDefCov μ}`. -/
theorem isDivEquivOn_whitenedDiv_zcaCorr {n : ℕ} {D D' : ProbDiv n}
    (heq : IsDivEquivOn D D' (ProbIdCov n)) : IsDivEquivOn
      (whitenedDiv D (zcaCorrWhitenProc n)) (whitenedDiv D' (zcaCorrWhitenProc n))
      {μ | HasPosDefCov μ} := isDivEquivOn_whitenedDiv heq (isWhiteningOn_zcaCorrWhitenProc n)

/-- Cholesky whitening matrix of `c • 1` (`c > 0`) equals `(√c)⁻¹ • 1`. -/
theorem choleskyWhiten_smul_one {n : ℕ} {c : ℝ} (hc : 0 < c) :
    Matrix.choleskyWhiten (Matrix.PosDef.one.smul hc :
        (c • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef) =
      (√c)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  let L : Matrix (Fin n) (Fin n) ℝ := (√c)⁻¹ • 1
  have hinv : (c • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ = c⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) :=
    Matrix.inv_eq_right_inv (by
      rw [Matrix.smul_mul, Matrix.mul_smul, mul_one, smul_smul, mul_inv_cancel₀ hc.ne', one_smul])
  have hLtri : L.IsLowerTriangular := (show L = Matrix.diagonal (fun _ : Fin n ↦ (√c)⁻¹) by
    simpa [L] using Matrix.smul_one_eq_diagonal ((√c)⁻¹)) ▸ Matrix.blockTriangular_diagonal _
  have hLLt : L * Lᵀ = (c • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ := by
    rw [hinv]
    simp only [L, Matrix.transpose_smul, Matrix.transpose_one, Matrix.mul_smul, mul_one]
    rw [smul_smul, ← mul_inv, Real.mul_self_sqrt hc.le]
  have hprec : L = Matrix.choleskyPrecFactor (Matrix.PosDef.one.smul hc :
      (c • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef) := (Matrix.eq_choleskyPrecFactor_iff _).mpr
    ⟨hLtri, fun i ↦ by simp [L, inv_pos.mpr (Real.sqrt_pos.mpr hc)], hLLt⟩
  rw [Matrix.choleskyWhiten_def, ← hprec]; simp [L]

/-- ZCA-cor whitening matrix of `c • 1` (`c > 0`) equals `(√c)⁻¹ • 1`. -/
theorem zcaCorrWhiten_smul_one (n : ℕ) {c : ℝ} (hc : 0 < c) :
    Matrix.zcaCorrWhiten (c • (1 : Matrix (Fin n) (Fin n) ℝ)) =
      (√c)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  have hV : Matrix.varDiagInvSqrt (c • (1 : Matrix (Fin n) (Fin n) ℝ)) = (√c)⁻¹ • 1 := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hP : Matrix.covToCorr (c • (1 : Matrix (Fin n) (Fin n) ℝ)) = 1 := by
    ext i j; by_cases hij : i = j
    · subst hij; simp only [Matrix.covToCorr_apply, Matrix.smul_apply, Matrix.one_apply_eq,
        smul_eq_mul, mul_one]
      rw [mul_right_comm, ← mul_inv, Real.mul_self_sqrt hc.le, inv_mul_cancel₀ hc.ne']
    · simp [hij]
  rw [Matrix.zcaCorrWhiten_def, hP, hV, posDefInvSqrt_one, one_mul]

/-- Cholesky whitening matrix of `2 • 1` equals `(√2)⁻¹ • 1`. -/
theorem choleskyWhiten_two_smul_one {n : ℕ} : Matrix.choleskyWhiten
    (Matrix.PosDef.one.smul zero_lt_two : ((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef) =
      (√2 : ℝ)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := choleskyWhiten_smul_one zero_lt_two
/-- ZCA-cor whitening matrix of `2 • 1` equals `(√2)⁻¹ • 1`. -/
theorem zcaCorrWhiten_two_smul_one (n : ℕ) :
    Matrix.zcaCorrWhiten ((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) =
      (√2 : ℝ)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := zcaCorrWhiten_smul_one n zero_lt_two

/-- Cholesky whitening scales convolutions of `ProbIdCov n` measures by `(√2)⁻¹`. -/
theorem choleskyWhitenProc_probConv_of_mem_probIdCov {n : ℕ} {μ ν : ProbMeasure n}
    (hμ : μ ∈ ProbIdCov n) (hν : ν ∈ ProbIdCov n) :
    choleskyWhitenProc n (probConv μ ν) = probScale (√2)⁻¹ (probConv μ ν) := by
  by_cases hn : n = 0
  · subst hn; exact probMeasure_zero_eq _ _
  have : NeZero n := ⟨hn⟩; have hpd := hasPosDefCov_probConv_of_mem_probIdCov hμ hν
  rw [choleskyWhitenProc_apply, choleskyWhitenMat_eq_choleskyWhiten hpd,
    choleskyWhiten_congr (covMatrix_probConv_of_mem_probIdCov hμ hν) hpd.2
      (Matrix.PosDef.one.smul zero_lt_two),
    choleskyWhiten_two_smul_one, probLinearMap_smul_one]
/-- ZCA-cor whitening scales convolutions of `ProbIdCov n` measures by `(√2)⁻¹`. -/
theorem zcaCorrWhitenProc_probConv_of_mem_probIdCov {n : ℕ} {μ ν : ProbMeasure n}
    (hμ : μ ∈ ProbIdCov n) (hν : ν ∈ ProbIdCov n) :
    zcaCorrWhitenProc n (probConv μ ν) = probScale (√2)⁻¹ (probConv μ ν) := by
  rw [zcaCorrWhitenProc_apply, zcaCorrWhitenMat_def, covMatrix_probConv_of_mem_probIdCov hμ hν,
    zcaCorrWhiten_two_smul_one, probLinearMap_smul_one]

/-- General Zolotarev / `p`-scale-sensitive convolution sub-additivity preservation
(Theorem `thm:ZI` and Remark L2974). -/
theorem isConvSubadditiveOn_whitenedDiv_of_probScale_probConv {n : ℕ} {D : ProbDiv n}
    {S : WhiteningProc n} {U : Set (ProbMeasure n)} {p : ℝ} (hp : 0 ≤ p)
    (hId : IsIdFixedOnProbIdCov S) (hconvS : ∀ ⦃μ ν : ProbMeasure n⦄,
      μ ∈ ProbIdCov n → ν ∈ ProbIdCov n → S (probConv μ ν) = probScale (√2)⁻¹ (probConv μ ν))
    (hDnn : ∀ μ ∈ U, ∀ ν ∈ U, 0 ≤ D μ ν) (hSub : ProbIdCov n ⊆ U)
    (hScaleU : ∀ μ ∈ ProbIdCov n, probScale (√2)⁻¹ μ ∈ U) (hConv : IsConvSubadditiveOn D U)
    (hSens : IsScaleSensitiveOn D p U) : IsConvSubadditiveOn (whitenedDiv D S) (ProbIdCov n) := by
  intro μ hμ ν hν ρ hρ η hη
  have hpow : |(√2 : ℝ)⁻¹| ^ p ≤ 1 := by
    rw [abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr zero_lt_two))]
    exact Real.rpow_le_one (by positivity)
      (inv_le_one_of_one_le₀ (Real.lt_sqrt_of_sq_lt (by norm_num)).le) hp
  calc whitenedDiv D S (probConv μ ρ) (probConv ν η)
    _ = D (probConv (probScale (√2)⁻¹ μ) (probScale (√2)⁻¹ ρ))
          (probConv (probScale (√2)⁻¹ ν) (probScale (√2)⁻¹ η)) := by
        rw [whitenedDiv_apply, hconvS hμ hρ, hconvS hν hη, probScale_probConv, probScale_probConv]
    _ ≤ D (probScale (√2)⁻¹ μ) (probScale (√2)⁻¹ ν) +
          D (probScale (√2)⁻¹ ρ) (probScale (√2)⁻¹ η) :=
        hConv _ (hScaleU μ hμ) _ (hScaleU ν hν) _ (hScaleU ρ hρ) _ (hScaleU η hη)
    _ ≤ 1 * D μ ν + 1 * D ρ η := by
        rw [hSens (√2)⁻¹ μ (hSub hμ) ν (hSub hν), hSens (√2)⁻¹ ρ (hSub hρ) η (hSub hη)]
        gcongr; exacts [hDnn μ (hSub hμ) ν (hSub hν), hDnn ρ (hSub hρ) η (hSub hη)]
    _ = whitenedDiv D S μ ν + whitenedDiv D S ρ η := by
        rw [one_mul, one_mul, whitenedDiv_apply, whitenedDiv_apply, hId μ hμ, hId ν hν,
          hId ρ hρ, hId η hη]

/-- Cholesky-whitened `p`-scale-sensitive `D` is convolution sub-additive on `ProbIdCov n`. -/
theorem isConvSubadditiveOn_whitenedDiv_cholesky_of_isScaleSensitiveOn {n : ℕ} {D : ProbDiv n}
    {U : Set (ProbMeasure n)} {p : ℝ} (hp : 0 ≤ p) (hDnn : ∀ μ ∈ U, ∀ ν ∈ U, 0 ≤ D μ ν)
    (hSub : ProbIdCov n ⊆ U) (hScaleU : ∀ μ ∈ ProbIdCov n, probScale (√2)⁻¹ μ ∈ U)
    (hConv : IsConvSubadditiveOn D U) (hSens : IsScaleSensitiveOn D p U) :
    IsConvSubadditiveOn (whitenedDiv D (choleskyWhitenProc n)) (ProbIdCov n) :=
  isConvSubadditiveOn_whitenedDiv_of_probScale_probConv hp (isIdFixed_choleskyWhitenProc n)
    (fun _ _ h₁ h₂ ↦ choleskyWhitenProc_probConv_of_mem_probIdCov h₁ h₂)
    hDnn hSub hScaleU hConv hSens
/-- ZCA-cor-whitened `p`-scale-sensitive `D` is convolution sub-additive on `ProbIdCov n`. -/
theorem isConvSubadditiveOn_whitenedDiv_zcaCorr_of_isScaleSensitiveOn {n : ℕ} {D : ProbDiv n}
    {U : Set (ProbMeasure n)} {p : ℝ} (hp : 0 ≤ p) (hDnn : ∀ μ ∈ U, ∀ ν ∈ U, 0 ≤ D μ ν)
    (hSub : ProbIdCov n ⊆ U) (hScaleU : ∀ μ ∈ ProbIdCov n, probScale (√2)⁻¹ μ ∈ U)
    (hConv : IsConvSubadditiveOn D U) (hSens : IsScaleSensitiveOn D p U) :
    IsConvSubadditiveOn (whitenedDiv D (zcaCorrWhitenProc n)) (ProbIdCov n) :=
  isConvSubadditiveOn_whitenedDiv_of_probScale_probConv hp (isIdFixed_zcaCorrWhitenProc n)
    (fun _ _ h₁ h₂ ↦ zcaCorrWhitenProc_probConv_of_mem_probIdCov h₁ h₂)
    hDnn hSub hScaleU hConv hSens

/-- Theorem `thm:ZI` (Cholesky): if `D` is Zolotarev ideal, then
`whitenedDiv D (choleskyWhitenProc n)` is sub-additive by convolution on `ProbIdCov n`. -/
theorem isConvSubadditiveOn_whitenedDiv_cholesky_of_isZolotarevIdealOn {n : ℕ} {D : ProbDiv n}
    {U : Set (ProbMeasure n)} (hDnn : ∀ μ ∈ U, ∀ ν ∈ U, 0 ≤ D μ ν) (hSub : ProbIdCov n ⊆ U)
    (hScaleU : ∀ μ ∈ ProbIdCov n, probScale (√2)⁻¹ μ ∈ U) (hZ : IsZolotarevIdealOn D U) :
    IsConvSubadditiveOn (whitenedDiv D (choleskyWhitenProc n)) (ProbIdCov n) :=
  isConvSubadditiveOn_whitenedDiv_cholesky_of_isScaleSensitiveOn zero_le_one hDnn hSub hScaleU
    hZ.1 hZ.2
/-- Theorem `thm:ZI` (ZCA-cor): if `D` is Zolotarev ideal, then
`whitenedDiv D (zcaCorrWhitenProc n)` is sub-additive by convolution on `ProbIdCov n`. -/
theorem isConvSubadditiveOn_whitenedDiv_zcaCorr_of_isZolotarevIdealOn {n : ℕ} {D : ProbDiv n}
    {U : Set (ProbMeasure n)} (hDnn : ∀ μ ∈ U, ∀ ν ∈ U, 0 ≤ D μ ν) (hSub : ProbIdCov n ⊆ U)
    (hScaleU : ∀ μ ∈ ProbIdCov n, probScale (√2)⁻¹ μ ∈ U) (hZ : IsZolotarevIdealOn D U) :
    IsConvSubadditiveOn (whitenedDiv D (zcaCorrWhitenProc n)) (ProbIdCov n) :=
  isConvSubadditiveOn_whitenedDiv_zcaCorr_of_isScaleSensitiveOn zero_le_one hDnn hSub hScaleU
    hZ.1 hZ.2

/-- Random-vector form of Theorem `thm:ZI` / Remark L2974 (`eq:simple_subadd`) for any
idempotent whitening process scaling `(μ ∗ ν)` by `(√2)⁻¹` (covering Cholesky and ZCA-cor). -/
theorem whitenedDiv_indepFun_le_of_isScaleSensitiveOn {n : ℕ} {D : ProbDiv n}
    {S : WhiteningProc n} {U : Set (ProbMeasure n)} {p : ℝ} (hp : 0 ≤ p)
    (hId : IsIdFixedOnProbIdCov S) (hconvS : ∀ ⦃μ ν : ProbMeasure n⦄,
      μ ∈ ProbIdCov n → ν ∈ ProbIdCov n → S (probConv μ ν) = probScale (√2)⁻¹ (probConv μ ν))
    (hDnn : ∀ μ ∈ U, ∀ ν ∈ U, 0 ≤ D μ ν) (hSub : ProbIdCov n ⊆ U)
    (hScaleU : ∀ μ ∈ ProbIdCov n, probScale (√2)⁻¹ μ ∈ U) (hConv : IsConvSubadditiveOn D U)
    (hSens : IsScaleSensitiveOn D p U) {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {X Z : Ω₁ → EuclidVec n} {Y W : Ω₂ → EuclidVec n}
    (hX : AEMeasurable X P₁) (hZ' : AEMeasurable Z P₁) (hY : AEMeasurable Y P₂)
    (hW : AEMeasurable W P₂) (hXZ : IndepFun X Z P₁) (hYW : IndepFun Y W P₂)
    (hX_id : (⟨P₁.map X, (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance⟩ :
      ProbMeasure n) ∈ ProbIdCov n)
    (hY_id : (⟨P₂.map Y, (Measure.isProbabilityMeasure_map_iff hY).mpr inferInstance⟩ :
      ProbMeasure n) ∈ ProbIdCov n)
    (hZ_id : (⟨P₁.map Z, (Measure.isProbabilityMeasure_map_iff hZ').mpr inferInstance⟩ :
      ProbMeasure n) ∈ ProbIdCov n)
    (hW_id : (⟨P₂.map W, (Measure.isProbabilityMeasure_map_iff hW).mpr inferInstance⟩ :
      ProbMeasure n) ∈ ProbIdCov n) :
    whitenedDiv D S
        ⟨P₁.map (X + Z), (Measure.isProbabilityMeasure_map_iff (hX.add hZ')).mpr inferInstance⟩
        ⟨P₂.map (Y + W), (Measure.isProbabilityMeasure_map_iff (hY.add hW)).mpr inferInstance⟩ ≤
      whitenedDiv D S
          ⟨P₁.map X, (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance⟩
          ⟨P₂.map Y, (Measure.isProbabilityMeasure_map_iff hY).mpr inferInstance⟩ +
        whitenedDiv D S
          ⟨P₁.map Z, (Measure.isProbabilityMeasure_map_iff hZ').mpr inferInstance⟩
          ⟨P₂.map W, (Measure.isProbabilityMeasure_map_iff hW).mpr inferInstance⟩ :=
  (isConvSubadditiveOn_whitenedDiv_of_probScale_probConv hp hId hconvS hDnn hSub hScaleU hConv
    hSens).indepFun hX hZ' hY hW hXZ hYW hX_id hY_id hZ_id hW_id

end QuotientMetricAndZolotarev

/-! ### Unbiased gradients, regularity, complexity, and 2D non-vacuity witness -/

section ComputationalAndWitnesses

/-- Population-whitened divergence freezing the population whitening matrix `W μ₀` on the first
argument while whitening the parametric model argument `ν` by `W ν`. -/
def popWhitenedDiv {n : ℕ} (W : ProbMeasure n → Matrix (Fin n) (Fin n) ℝ) (D : ProbDiv n)
    (μ₀ : ProbMeasure n) : ProbDiv n :=
  fun μ ν ↦ D (probLinearMap (W μ₀) μ) (probLinearMap (W ν) ν)
/-- Definitional unfolding of `popWhitenedDiv`. -/
theorem popWhitenedDiv_def {n : ℕ} (W : ProbMeasure n → Matrix (Fin n) (Fin n) ℝ)
    (D : ProbDiv n) (μ₀ : ProbMeasure n) :
    popWhitenedDiv W D μ₀ = fun μ ν ↦ D (probLinearMap (W μ₀) μ) (probLinearMap (W ν) ν) := by rfl
/-- Evaluation `popWhitenedDiv W D μ₀ μ₀ ν = whitenedDiv D (linearWhitenProc W) μ₀ ν`. -/
theorem popWhitenedDiv_apply_self {n : ℕ} (W : ProbMeasure n → Matrix (Fin n) (Fin n) ℝ)
    (D : ProbDiv n) (μ₀ ν : ProbMeasure n) :
    popWhitenedDiv W D μ₀ μ₀ ν = whitenedDiv D (linearWhitenProc W) μ₀ ν := by rfl

/-- Repaired Theorem `thm:preserveunbiasedgrad`: freezing the population whitening matrix `W μ₀`
(when `IsUnit (W μ₀)`) preserves `HasUnbiasedGradientOn` under linear image pushforward. -/
theorem popWhitenedDiv_hasUnbiasedGradientOn {n : ℕ}
    (W : ProbMeasure n → Matrix (Fin n) (Fin n) ℝ) {D : ProbDiv n}
    {S T : Set (ProbMeasure n)} {μ₀ : ProbMeasure n} (hW₀ : IsUnit (W μ₀))
    (hD : HasUnbiasedGradientOn D T) (hS_map : ∀ μ ∈ S, probLinearMap (W μ₀) μ ∈ T)
    (hW_map : ∀ ν ∈ S, probLinearMap (W ν) ν ∈ T)
    (hEmp : ∀ (N : ℕ) [NeZero N] (x : Fin N → EuclidVec n), empiricalMeasureN x ∈ T) :
    HasUnbiasedGradientOn (popWhitenedDiv W D μ₀) S := by
  intro N _ μ hμ ν I θ hθ hνI _ hx_diff hμ_diff hint
  have hdet : (W μ₀).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det (W μ₀)).mp hW₀).ne_zero
  let Φ : (Fin N → EuclidVec n) ≃ₜ (Fin N → EuclidVec n) :=
    Homeomorph.piCongrRight fun _ ↦ (Matrix.toEuclideanCLE (W μ₀) hdet).toHomeomorph
  have hΦ_fun : (Φ : (Fin N → EuclidVec n) → (Fin N → EuclidVec n)) =
      fun x i ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (W μ₀) (x i) :=
    funext fun x ↦ funext fun i ↦ by simp [Φ, Matrix.toEuclideanCLE_apply]
  have hemp_map (x : Fin N → EuclidVec n) :
      probLinearMap (W μ₀) (empiricalMeasureN x) = empiricalMeasureN (Φ x) := by
    apply ProbabilityMeasure.toMeasure_injective
    have h1 := congrArg (fun ρ : ProbabilityMeasure (EuclidVec n) ↦
      (ρ : Measure (EuclidVec n))) (TauCeti.Probability.map_empiricalMeasureOfFintype
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (W μ₀)).continuous.measurable x)
    rw [ProbabilityMeasure.toMeasure_map] at h1
    have h2 (y : Fin N → EuclidVec n) : (empiricalMeasureN y : Measure (EuclidVec n)) =
        (TauCeti.Probability.empiricalMeasureOfFintype y : Measure (EuclidVec n)) := by
      rw [empiricalMeasureN_toMeasure, TauCeti.Probability.empiricalMeasureOfFintype_toMeasure,
        Fintype.card_fin, Finset.smul_sum]
    rw [probLinearMap_toMeasure, h2 x, h1, show Matrix.toEuclideanCLM (𝕜 := ℝ) (W μ₀) ∘ x = Φ x
      from funext fun i ↦ by simp [Φ, Matrix.toEuclideanCLE_apply], ← h2 (Φ x)]
  let μ' : ProbMeasure n := probLinearMap (W μ₀) μ
  let ν' : ℝ → ProbMeasure n := fun t ↦ probLinearMap (W (ν t)) (ν t)
  let Ppi := Measure.pi fun _ : Fin N ↦ (μ : Measure (EuclidVec n))
  let Ppi' := Measure.pi fun _ : Fin N ↦ (μ' : Measure (EuclidVec n))
  have hpi_map : Ppi.map Φ = Ppi' := by
    have hmap := Measure.pi_map_pi (μ := fun _ : Fin N ↦ (μ : Measure (EuclidVec n)))
      (f := fun _ ↦ (Matrix.toEuclideanCLM (𝕜 := ℝ) (W μ₀) : EuclidVec n → EuclidVec n))
      fun _ ↦ (Matrix.toEuclideanCLM (𝕜 := ℝ) (W μ₀)).continuous.aemeasurable
    rw [← hΦ_fun] at hmap; simpa only [Ppi, Ppi', μ', probLinearMap_toMeasure] using hmap
  let g : (Fin N → EuclidVec n) → ℝ :=
    fun y ↦ derivWithin (fun t ↦ D (empiricalMeasureN y) (ν' t)) I θ
  have hgΦ (x : Fin N → EuclidVec n) :
      derivWithin (fun t ↦ popWhitenedDiv W D μ₀ (empiricalMeasureN x) (ν t)) I θ = g (Φ x) := by
    simp only [popWhitenedDiv_def, hemp_map x, g, ν']
  have hdiff_emp' (y : Fin N → EuclidVec n) :
      DifferentiableWithinAt ℝ (fun t ↦ D (empiricalMeasureN y) (ν' t)) I θ := by
    simpa [popWhitenedDiv_def, hemp_map (Φ.symm y), ν'] using hx_diff (Φ.symm y)
  have hint' : Integrable g Ppi' := by
    rw [← hpi_map, Φ.measurableEmbedding.integrable_map_iff]; exact hint.congr (.of_forall hgΦ)
  have hinteq : ∫ x : Fin N → EuclidVec n, g (Φ x) ∂Ppi = ∫ y, g y ∂Ppi' := by
    rw [← hpi_map, Φ.measurableEmbedding.integral_map]
  rw [integral_congr_ae (.of_forall hgΦ), hinteq]
  exact hD N μ' (hS_map μ hμ) ν' I θ hθ (fun t ht ↦ hW_map (ν t) (hνI t ht))
    (hEmp N) hdiff_emp' hμ_diff hint'

/-- Global unbiasedness of stochastic gradients for `popWhitenedDiv W D μ₀`. -/
theorem popWhitenedDiv_hasUnbiasedGradient {n : ℕ}
    (W : ProbMeasure n → Matrix (Fin n) (Fin n) ℝ) {D : ProbDiv n}
    {μ₀ : ProbMeasure n} (hW₀ : IsUnit (W μ₀)) (hD : HasUnbiasedGradient D) :
    HasUnbiasedGradient (popWhitenedDiv W D μ₀) :=
  popWhitenedDiv_hasUnbiasedGradientOn W hW₀ hD (fun _ _ ↦ mem_univ _)
    (fun _ _ ↦ mem_univ _) (fun _ _ _ ↦ mem_univ _)
/-- Unbiased stochastic gradients for Cholesky-frozen `popWhitenedDiv`. -/
theorem popWhitenedDiv_cholesky_hasUnbiasedGradient {n : ℕ} [NeZero n] {D : ProbDiv n}
    {μ₀ : ProbMeasure n} (hμ₀ : HasPosDefCov μ₀) (hD : HasUnbiasedGradient D) :
    HasUnbiasedGradient (popWhitenedDiv choleskyWhitenMat D μ₀) :=
  popWhitenedDiv_hasUnbiasedGradient choleskyWhitenMat
    (choleskyWhitenMat_eq_choleskyWhiten hμ₀ ▸ (hμ₀.2.choleskyWhiten_spec).1).isUnit_left hD
/-- Unbiased stochastic gradients for ZCA-cor-frozen `popWhitenedDiv`. -/
theorem popWhitenedDiv_zcaCorr_hasUnbiasedGradient {n : ℕ} {D : ProbDiv n}
    {μ₀ : ProbMeasure n} (hμ₀ : HasPosDefCov μ₀) (hD : HasUnbiasedGradient D) :
    HasUnbiasedGradient (popWhitenedDiv zcaCorrWhitenMat D μ₀) :=
  popWhitenedDiv_hasUnbiasedGradient zcaCorrWhitenMat (hμ₀.2.zcaCorrWhiten_spec).1.isUnit_left hD

/-! #### Remark on `|det Σ⁻¹|`, invertibility, and continuity of `zcaCorrWhiten` -/

/-- A positive-semidefinite matrix with `|(S⁻¹).det| ≥ ε > 0` is positive definite. -/
theorem posDef_of_posSemidef_of_norm_det_inv_ge {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) {ε : ℝ} (hε : 0 < ε) (hdet : ε ≤ |(S⁻¹).det|) : S.PosDef := by
  have hinv_ne : (S⁻¹).det ≠ 0 := fun h ↦ by rw [h, abs_zero] at hdet; linarith
  exact hS.posDef_iff_det_ne_zero.mpr fun h0 ↦ by
    rw [Matrix.det_nonsing_inv, h0, Ring.inverse_zero] at hinv_ne; exact hinv_ne rfl

/-- Invertibility and determinant bound for `Matrix.zcaCorrWhiten S` when `ε ≤ |(S⁻¹).det|`. -/
theorem isUnit_zcaCorrWhiten_of_norm_det_inv_ge {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) {ε : ℝ} (hε : 0 < ε) (hdet : ε ≤ |(S⁻¹).det|) :
    IsUnit (Matrix.zcaCorrWhiten S) ∧ Real.sqrt ε ≤ |(Matrix.zcaCorrWhiten S).det| := by
  have hpd := posDef_of_posSemidef_of_norm_det_inv_ge hS hε hdet
  have hW := (hpd.zcaCorrWhiten_spec).1
  have hdet_eq : (Matrix.zcaCorrWhiten S).det * S.det * (Matrix.zcaCorrWhiten S).det = 1 := by
    simpa [Matrix.isWhiteningMatrix_iff, Matrix.det_mul, Matrix.det_transpose] using
      congrArg Matrix.det hW
  have hsq : (Matrix.zcaCorrWhiten S).det ^ 2 = (S⁻¹).det := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    field_simp [hpd.det_pos.ne']; nlinarith [hdet_eq]
  refine ⟨hW.isUnit_left, ?_⟩
  rw [← Real.sqrt_sq_eq_abs, hsq, ← abs_of_nonneg hpd.inv.det_pos.le]
  exact Real.sqrt_le_sqrt hdet

open scoped MatrixOrder Matrix.Norms.L2Operator in
/-- Continuity of `Matrix.covSqrt` on the set of positive-semidefinite matrices. -/
theorem continuousOn_covSqrt_posSemidef (n : ℕ) :
    ContinuousOn (Matrix.covSqrt : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
      {P | P.PosSemidef} := by
  by_cases hn : n = 0
  · subst hn; exact continuous_of_discreteTopology.continuousOn
  have : Nontrivial (Matrix (Fin n) (Fin n) ℝ) := have : NeZero n := ⟨hn⟩; inferInstance
  let t : Set (Matrix (Fin n) (Fin n) ℝ) := {P | P.PosSemidef}
  have ha (P₀ : Matrix (Fin n) (Fin n) ℝ) (_ : P₀ ∈ t) :
      ∀ᶠ P in 𝓝[t] P₀, spectrum ℝ≥0 P ⊆ Set.Icc 0 (‖P₀‖₊ + 1) := by
    filter_upwards [Metric.tendsto_nhds.mp continuousWithinAt_id 1 zero_lt_one,
      eventually_nhdsWithin_of_forall fun _ h ↦ h] with P hdist hP x hx
    dsimp only [id_eq] at hdist
    have hxle := IsometricContinuousFunctionalCalculus.spectrum_le P hx
      (Matrix.nonneg_iff_posSemidef.mpr hP)
    have h1 : ‖P‖ ≤ ‖P₀‖ + 1 := by
      have hsub := norm_sub_norm_le P P₀; rw [← dist_eq_norm] at hsub; linarith
    exact ⟨bot_le, hxle.trans (by exact_mod_cast h1)⟩
  have hc := ContinuousOn.cfc_nnreal NNReal.sqrt (fun _ _ ↦ isCompact_Icc) continuousOn_id ha
    (fun _ hP ↦ Matrix.nonneg_iff_posSemidef.mpr hP) fun _ _ ↦ NNReal.continuous_sqrt.continuousOn
  refine hc.congr fun P hP ↦ ?_
  have hcfc : Matrix.covSqrt P = CFC.sqrt P :=
    ((hP.eq_covSqrt_iff (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P))).mpr
      (CFC.sqrt_mul_sqrt_self P (Matrix.nonneg_iff_posSemidef.mpr hP))).symm
  dsimp only [id_eq]; rw [hcfc, CFC.sqrt_eq_cfc]

/-- Continuity of `Matrix.posDefInvSqrt` on the set of positive-definite matrices. -/
theorem continuousOn_posDefInvSqrt_posDef (n : ℕ) :
    ContinuousOn (Matrix.posDefInvSqrt : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
      {P | P.PosDef} := fun P₀ hP₀ ↦ by
  have hsqrt : ContinuousWithinAt
      (Matrix.covSqrt : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) {P | P.PosDef} P₀ :=
    (continuousOn_covSqrt_posSemidef n P₀ hP₀.posSemidef).mono fun _ h ↦ h.posSemidef
  have hu : IsUnit (Matrix.covSqrt P₀).det :=
    isUnit_iff_ne_zero.mpr hP₀.posDef_covSqrt.det_pos.ne'
  have hinv := continuousAt_matrix_inv _ (NormedRing.inverse_continuousAt hu.unit)
  exact (show Inv.inv ∘ (Matrix.covSqrt : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) =
      Matrix.posDefInvSqrt from funext fun P ↦ (Matrix.posDefInvSqrt_def P).symm) ▸
    hinv.comp_continuousWithinAt hsqrt

private lemma continuousAt_varDiagInvSqrt_of_posDef {n : ℕ}
    {S₀ : Matrix (Fin n) (Fin n) ℝ} (hS₀ : S₀.PosDef) : ContinuousAt
      (Matrix.varDiagInvSqrt : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) S₀ := by
  refine continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦ ?_
  by_cases hij : i = j
  · subst hij
    rw [show (fun S : Matrix (Fin n) (Fin n) ℝ ↦ Matrix.varDiagInvSqrt S i i) =
        fun S ↦ (Real.sqrt (S i i))⁻¹ from funext fun S ↦ Matrix.varDiagInvSqrt_apply_same S i]
    exact (Real.continuous_sqrt.comp ((continuous_apply i).comp
      (continuous_apply i))).continuousAt.inv₀ (Real.sqrt_pos.mpr hS₀.diag_pos).ne'
  · rw [show (fun S : Matrix (Fin n) (Fin n) ℝ ↦ Matrix.varDiagInvSqrt S i j) = fun _ ↦ (0 : ℝ)
        from funext fun S ↦ Matrix.varDiagInvSqrt_apply_of_ne S hij]
    exact continuousAt_const

/-- Continuity of `Matrix.zcaCorrWhiten` on the set of positive-definite matrices. -/
theorem continuousOn_zcaCorrWhiten_posDef (n : ℕ) :
    ContinuousOn (Matrix.zcaCorrWhiten : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
      {S | S.PosDef} := fun S₀ hS₀ ↦ by
  have hV := continuousAt_varDiagInvSqrt_of_posDef hS₀
  have hP : ContinuousAt
      (Matrix.covToCorr : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) S₀ :=
    (show (fun S : Matrix (Fin n) (Fin n) ℝ ↦
        Matrix.varDiagInvSqrt S * S * Matrix.varDiagInvSqrt S) = Matrix.covToCorr from
      funext fun S ↦ (Matrix.covToCorr_def S).symm) ▸ (hV.mul continuousAt_id).mul hV
  have hPinv : ContinuousWithinAt
      (fun S : Matrix (Fin n) (Fin n) ℝ ↦ Matrix.posDefInvSqrt (Matrix.covToCorr S))
      {S | S.PosDef} S₀ :=
    (continuousOn_posDefInvSqrt_posDef n (Matrix.covToCorr S₀) hS₀.posDef_covToCorr).comp
      hP.continuousWithinAt fun _ hS ↦ hS.posDef_covToCorr
  exact (show (fun S : Matrix (Fin n) (Fin n) ℝ ↦
      Matrix.posDefInvSqrt (Matrix.covToCorr S) * Matrix.varDiagInvSqrt S) =
      Matrix.zcaCorrWhiten from funext fun S ↦ (Matrix.zcaCorrWhiten_def S).symm) ▸
    hPinv.mul hV.continuousWithinAt

/-- Continuity of `t ↦ zcaCorrWhitenMat (ν t)` along continuous positive-definite covariances. -/
theorem continuousOn_zcaCorrWhitenMat_of_continuousOn {n : ℕ} {I : Set ℝ}
    {ν : ℝ → ProbMeasure n} (hpd : ∀ t ∈ I, HasPosDefCov (ν t))
    (hcov : ContinuousOn (fun t ↦ TauCeti.covMatrix (ν t : Measure (EuclidVec n))) I) :
    ContinuousOn (fun t ↦ zcaCorrWhitenMat (ν t)) I :=
  (continuousOn_zcaCorrWhiten_posDef n).comp hcov fun t ht ↦ (hpd t ht).2

/-- Non-diagonal 2D covariance matrix `[[2, 1], [1, 2]]` constructed via `Matrix.of`. -/
def witnessCov2D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else 1

/-- The 2D non-diagonal witness covariance matrix `witnessCov2D` is positive definite. -/
theorem witnessCov2D_posDef : witnessCov2D.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp [witnessCov2D]
  · intro x hx
    have hq : star x ⬝ᵥ witnessCov2D *ᵥ x = (x 0 + x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, witnessCov2D,
        Matrix.of_apply]; norm_num; ring
    rw [hq]; by_cases h0 : x 0 = 0
    · have h1 : x 1 ≠ 0 := fun h1 ↦ hx (funext fun i ↦ by fin_cases i <;> assumption)
      nlinarith [sq_nonneg (x 0 + x 1), sq_pos_iff.mpr h1]
    · nlinarith [sq_nonneg (x 0 + x 1), sq_pos_iff.mpr h0, sq_nonneg (x 1)]

/-- Explicit 2D non-diagonal Gaussian non-vacuity witness `N(0, witnessCov2D)`. -/
def gaussian2DWitness : ProbMeasure 2 :=
  ⟨ProbabilityTheory.multivariateGaussian 0 witnessCov2D, inferInstance⟩

/-- The 2D Gaussian witness `gaussian2DWitness` has positive-definite covariance. -/
theorem gaussian2DWitness_hasPosDefCov : HasPosDefCov gaussian2DWitness := by
  have hg : (gaussian2DWitness : Measure (EuclidVec 2)) =
      ProbabilityTheory.multivariateGaussian 0 witnessCov2D := rfl
  refine ⟨hg ▸ ProbabilityTheory.IsGaussian.memLp_two_id, ?_⟩
  rw [hg, TauCeti.Probability.covMatrix_multivariateGaussian 0 witnessCov2D_posDef.posSemidef]
  exact witnessCov2D_posDef

/-- The 2D Gaussian witness `gaussian2DWitness` does not belong to `ProbIdCov 2`. -/
theorem gaussian2DWitness_not_mem_probIdCov : gaussian2DWitness ∉ ProbIdCov 2 := by
  intro hmem; have hcov := hmem.2
  change TauCeti.covMatrix (ProbabilityTheory.multivariateGaussian 0 witnessCov2D) = 1 at hcov
  rw [TauCeti.Probability.covMatrix_multivariateGaussian 0 witnessCov2D_posDef.posSemidef] at hcov
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hcov
  norm_num [witnessCov2D] at h00

/-- Cholesky whitening is scale stable and maps `gaussian2DWitness` into `ProbIdCov 2`. -/
theorem choleskyWhitenProc_gaussian2DWitness_scale_stable {q : Fin 2 → ℝ} (hq : IsPosDiag q) :
    choleskyWhitenProc 2 (probDiagScale q gaussian2DWitness) =
        choleskyWhitenProc 2 gaussian2DWitness ∧
      choleskyWhitenProc 2 gaussian2DWitness ∈ ProbIdCov 2 :=
  ⟨isScaleStableOn_choleskyWhitenProc 2 hq gaussian2DWitness gaussian2DWitness_hasPosDefCov,
    isWhiteningOn_choleskyWhitenProc 2 gaussian2DWitness gaussian2DWitness_hasPosDefCov⟩

/-- ZCA-cor whitening is scale stable and maps `gaussian2DWitness` into `ProbIdCov 2`. -/
theorem zcaCorrWhitenProc_gaussian2DWitness_scale_stable {q : Fin 2 → ℝ} (hq : IsPosDiag q) :
    zcaCorrWhitenProc 2 (probDiagScale q gaussian2DWitness) =
        zcaCorrWhitenProc 2 gaussian2DWitness ∧
      zcaCorrWhitenProc 2 gaussian2DWitness ∈ ProbIdCov 2 :=
  ⟨isScaleStableOn_zcaCorrWhitenProc 2 hq gaussian2DWitness gaussian2DWitness_hasPosDefCov,
    isWhiteningOn_zcaCorrWhitenProc 2 gaussian2DWitness gaussian2DWitness_hasPosDefCov⟩

end ComputationalAndWitnesses

end Papers.arxiv_2507_11387
