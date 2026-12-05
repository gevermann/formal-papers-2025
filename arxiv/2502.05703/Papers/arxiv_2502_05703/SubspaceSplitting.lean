module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniela Calvetti, Erkki Somersalo,
   "Subspace Splitting Fast Sampling from Gaussian Posterior Distributions of Linear Inverse
   Problems", arXiv:2502.05703, https://arxiv.org/abs/2502.05703. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_05703.FundamentalSubspaces

/-!
# Perturbed Normal Splitting, Two-Regime Posterior Sampler, and SVD Cancellation

This module formalizes the second half of Section 2.1 ("Splitting-based sampling and adjoint
problem", lines 364–451) of Daniela Calvetti and Erkki Somersalo, *Subspace Splitting Fast
Sampling from Gaussian Posterior Distributions of Linear Inverse Problems* (`arXiv:2502.05703v1`,
2025):

1. **Perturbed normal splitting**: equivalence `(Aᵀ * A + 1) (x₁ + x₂) = Aᵀ (b + η) + ν ↔`
   `(Aᵀ * A + 1) x₁ = Aᵀ (b + η + δ) ∧ x₂ = h` and adjoint-space solution representation
   `x = Aᵀ z + h` solving `(A * Aᵀ + 1) z = b + η + δ`.
2. **Two-regime i.i.d. posterior sampler**: `splittingSample` and `twoRegimeSample`, equivalence
   to the whitened RTO minimizer, regime-wise equation verification, single-draw posterior law, and
   mutual independence (`iIndepFun`) of i.i.d. draws.
3. **Reduced SVD & conditioning cancellation**: existence of reduced SVD for full-row-rank
   matrices (`A.rank = m`) and exact singular-value cancellation in `Aᵀ δ` and
   `Aᵀ (A * Aᵀ + 1)⁻¹ δ`.
4. **Concrete non-vacuity witness**: `exists_subspaceSplitting_fin_two_three_witness` on `Fin 2 ×
   Fin 3` with `σ = ![√3, 1]`.

## Main declarations

* `Papers.«arxiv-2502.05703».{normalMatrix_mulVec_add_ker, perturbedNormal_split_iff,
  perturbedNormal_split_euclidean_iff, perturbedNormal_sol_eq_transpose_mulVec_add_ker,
  perturbedNormal_euclidean_sol_eq_transpose_add_ker}`
* `Papers.«arxiv-2502.05703».{splittingSample, twoRegimeSample, splittingSample_eq_stdRto,
  isMin_stdRtoObjective_splittingSample, hasLaw_splittingSample,
  iIndepFun_splittingSample_and_hasLaw, twoRegimeSample_eq_stdRto,
  twoRegimeSample_solves_equations, hasLaw_twoRegimeSample,
  iIndepFun_twoRegimeSample_and_hasLaw}`
* `Papers.«arxiv-2502.05703».{exists_reduced_svd_of_rank_eq, rank_eq_of_reduced_svd,
  transpose_toEuclideanLin_eq_of_reduced_svd, toEuclideanLin_rightSingular_of_reduced_svd,
  transpose_toEuclideanLin_leftSingular_of_reduced_svd,
  self_mul_transpose_toEuclideanLin_leftSingular_of_reduced_svd,
  splittingDelta_eq_sum_reduced_svd, transpose_splittingDelta_eq_sum_reduced_svd,
  transpose_splittingDelta_eq_starProjection_of_reduced_svd,
  transpose_inv_adjoint_splittingDelta_eq_sum_reduced_svd}`
* `Papers.«arxiv-2502.05703».exists_subspaceSplitting_fin_two_three_witness`

## Source correspondence

Corresponds to Section 2.1 (`FastGaussianSampler.tex`, lines 364–451) of `arXiv:2502.05703v1`:
* `\label{normal x1}`, `\label{th:split}`, `\label{get z}`: `normalMatrix_mulVec_add_ker`,
  `perturbedNormal_split_iff`, `perturbedNormal_split_euclidean_iff`,
  `perturbedNormal_sol_eq_transpose_mulVec_add_ker`,
  `perturbedNormal_euclidean_sol_eq_transpose_add_ker`.
* Lines 396–428 (`\label{normal n}`, `\label{get delta}`, `\label{adjoint m}`):
  `splittingSample`, `twoRegimeSample`, `twoRegimeSample_eq_stdRto`,
  `twoRegimeSample_solves_equations`, `iIndepFun_splittingSample_and_hasLaw`,
  `iIndepFun_twoRegimeSample_and_hasLaw`.
* Lines 432–448 (reduced SVD conditioning cancellation): `exists_reduced_svd_of_rank_eq`,
  `splittingDelta_eq_sum_reduced_svd`, `transpose_splittingDelta_eq_sum_reduced_svd`,
  `transpose_splittingDelta_eq_starProjection_of_reduced_svd`,
  `transpose_inv_adjoint_splittingDelta_eq_sum_reduced_svd`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace Real

namespace Papers.arxiv_2502_05703

/-! ### 1. Subspace splitting of the perturbed normal equations -/

section PerturbedNormalSplitting

variable {m n : ℕ}

private lemma toEuclideanLin_ofLp_eq_mulVec {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ)
    (x : EuclideanSpace ℝ (Fin q)) : (M.toEuclideanLin x).ofLp = M *ᵥ x.ofLp := by
  simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) M x

private lemma isUnit_det_stdNormal (A : Matrix (Fin m) (Fin n) ℝ) : IsUnit (Aᵀ * A + 1).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp <| by
    simpa only [one_smul] using (posDef_transpose_mul_self_add_smul_one A one_pos).isUnit

private lemma isUnit_det_stdAdjoint (A : Matrix (Fin m) (Fin n) ℝ) : IsUnit (A * Aᵀ + 1).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp <| by
    simpa only [one_smul] using (posDef_self_mul_transpose_add_smul_one A one_pos).isUnit

/-- Action of `Aᵀ * A + 1` on `x₁ + x₂` when `A *ᵥ x₂ = 0`. -/
theorem normalMatrix_mulVec_add_ker (A : Matrix (Fin m) (Fin n) ℝ)
    (x₁ : Fin n → ℝ) {x₂ : Fin n → ℝ} (hx₂ : A *ᵥ x₂ = 0) :
    (Aᵀ * A + 1) *ᵥ (x₁ + x₂) = (Aᵀ * A + 1) *ᵥ x₁ + x₂ := by
  have hx₂' : (Aᵀ * A + 1) *ᵥ x₂ = x₂ := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hx₂, Matrix.mulVec_zero,
      zero_add]
  rw [Matrix.mulVec_add, hx₂']

private lemma eq_add_unique_of_isCompl {V : Type*} [AddCommGroup V] [Module ℝ V]
    {K R : Submodule ℝ V} (hKR : IsCompl K R) {r₁ r₂ k₁ k₂ : V}
    (hr₁ : r₁ ∈ R) (hr₂ : r₂ ∈ R) (hk₁ : k₁ ∈ K) (hk₂ : k₂ ∈ K)
    (heq : r₁ + k₁ = r₂ + k₂) : r₁ = r₂ ∧ k₁ = k₂ := by
  have hdiff : r₁ - r₂ = k₂ - k₁ := by
    calc r₁ - r₂ = (r₁ + k₁) - r₂ - k₁ := by abel
      _ = (r₂ + k₂) - r₂ - k₁ := by rw [heq]
      _ = k₂ - k₁ := by abel
  have hr : r₁ = r₂ := sub_eq_zero.mp
    ((Submodule.mem_bot ℝ).mp (hKR.disjoint.le_bot ⟨hdiff ▸ sub_mem hk₂ hk₁, sub_mem hr₁ hr₂⟩))
  exact ⟨hr, by rw [hr] at heq; exact add_left_cancel heq⟩

/-- **Subspace-splitting equivalence for the perturbed normal equations** (`Fin n → ℝ`). -/
theorem perturbedNormal_split_iff (A : Matrix (Fin m) (Fin n) ℝ)
    {b η δ : Fin m → ℝ} {ν h x₁ x₂ : Fin n → ℝ}
    (hν : ν = Aᵀ *ᵥ δ + h) (hh : h ∈ LinearMap.ker A.mulVecLin)
    (hx₁ : x₁ ∈ LinearMap.range Aᵀ.mulVecLin) (hx₂ : x₂ ∈ LinearMap.ker A.mulVecLin) :
    (Aᵀ * A + 1) *ᵥ (x₁ + x₂) = Aᵀ *ᵥ (b + η) + ν ↔
      (Aᵀ * A + 1) *ᵥ x₁ = Aᵀ *ᵥ (b + η + δ) ∧ x₂ = h := by
  have hsplit := normalMatrix_mulVec_add_ker A x₁ (LinearMap.mem_ker.mp hx₂)
  have hrhs : Aᵀ *ᵥ (b + η) + ν = Aᵀ *ᵥ (b + η + δ) + h := by
    rw [hν, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_add]; abel
  rw [hsplit, hrhs]
  obtain ⟨w, hw⟩ := hx₁
  have hlhs : (Aᵀ * A + 1) *ᵥ x₁ ∈ LinearMap.range Aᵀ.mulVecLin := by
    refine ⟨A *ᵥ x₁ + w, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.mulVec_add]
    change Aᵀ *ᵥ (A *ᵥ x₁) + Aᵀ.mulVecLin w = _
    rw [hw]
  exact ⟨fun heq ↦ eq_add_unique_of_isCompl (isCompl_ker_mulVecLin_range_transpose A)
      hlhs ⟨b + η + δ, rfl⟩ hx₂ hh heq, fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩

/-- Euclidean-space subspace-splitting equivalence for the perturbed normal equations. -/
theorem perturbedNormal_split_euclidean_iff (A : Matrix (Fin m) (Fin n) ℝ)
    {b η δ : EuclideanSpace ℝ (Fin m)} {ν h x₁ x₂ : EuclideanSpace ℝ (Fin n)}
    (hν : ν = Aᵀ.toEuclideanLin δ + h) (hh : h ∈ LinearMap.ker A.toEuclideanLin)
    (hx₁ : x₁ ∈ LinearMap.range Aᵀ.toEuclideanLin) (hx₂ : x₂ ∈ LinearMap.ker A.toEuclideanLin) :
    (Aᵀ * A + 1).toEuclideanLin (x₁ + x₂) = Aᵀ.toEuclideanLin (b + η) + ν ↔
      (Aᵀ * A + 1).toEuclideanLin x₁ = Aᵀ.toEuclideanLin (b + η + δ) ∧ x₂ = h := by
  have hx₁' : x₁.ofLp ∈ LinearMap.range Aᵀ.mulVecLin := by
    obtain ⟨w, hw⟩ := hx₁
    refine ⟨w.ofLp, ?_⟩
    simpa only [Matrix.mulVecLin_apply, toEuclideanLin_ofLp_eq_mulVec] using
      congrArg WithLp.ofLp hw
  have hx₂' : x₂.ofLp ∈ LinearMap.ker A.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← toEuclideanLin_ofLp_eq_mulVec,
      LinearMap.mem_ker.mp hx₂, WithLp.ofLp_zero]
  have hh' : h.ofLp ∈ LinearMap.ker A.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← toEuclideanLin_ofLp_eq_mulVec,
      LinearMap.mem_ker.mp hh, WithLp.ofLp_zero]
  have hν' : ν.ofLp = Aᵀ *ᵥ δ.ofLp + h.ofLp := by
    simpa only [WithLp.ofLp_add, toEuclideanLin_ofLp_eq_mulVec] using congrArg WithLp.ofLp hν
  have heq := perturbedNormal_split_iff A (b := b.ofLp) (η := η.ofLp) hν' hh' hx₁' hx₂'
  rw [← (WithLp.ofLp_injective 2).eq_iff, ← (WithLp.ofLp_injective 2).eq_iff,
    ← (WithLp.ofLp_injective 2).eq_iff]
  simpa only [toEuclideanLin_ofLp_eq_mulVec, WithLp.ofLp_add] using heq

/-- **Adjoint solution representation for the perturbed normal equations**: given `ν = Aᵀ *ᵥ δ + h`
with `A *ᵥ h = 0` and `(A * Aᵀ + 1) *ᵥ z = b + η + δ`, `Aᵀ *ᵥ z + h` uniquely solves
`(Aᵀ * A + 1) *ᵥ x = Aᵀ *ᵥ (b + η) + ν`. -/
theorem perturbedNormal_sol_eq_transpose_mulVec_add_ker (A : Matrix (Fin m) (Fin n) ℝ)
    {b η δ : Fin m → ℝ} {ν h : Fin n → ℝ} {z : Fin m → ℝ}
    (hν : ν = Aᵀ *ᵥ δ + h) (hh : A *ᵥ h = 0) (hz : (A * Aᵀ + 1) *ᵥ z = b + η + δ) :
    (Aᵀ * A + 1) *ᵥ (Aᵀ *ᵥ z + h) = Aᵀ *ᵥ (b + η) + ν ∧
      ∀ x : Fin n → ℝ, (Aᵀ * A + 1) *ᵥ x = Aᵀ *ᵥ (b + η) + ν ↔ x = Aᵀ *ᵥ z + h := by
  have hx₁ : (Aᵀ * A + 1) *ᵥ (Aᵀ *ᵥ z) = Aᵀ *ᵥ (b + η + δ) := by
    calc (Aᵀ * A + 1) *ᵥ (Aᵀ *ᵥ z) = ((Aᵀ * A + 1) * Aᵀ) *ᵥ z := Matrix.mulVec_mulVec z _ _
      _ = (Aᵀ * (A * Aᵀ + 1)) *ᵥ z := by
            congr 1; simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
              Matrix.mul_assoc]
      _ = Aᵀ *ᵥ ((A * Aᵀ + 1) *ᵥ z) := (Matrix.mulVec_mulVec z _ _).symm
      _ = Aᵀ *ᵥ (b + η + δ) := by rw [hz]
  have hsol : (Aᵀ * A + 1) *ᵥ (Aᵀ *ᵥ z + h) = Aᵀ *ᵥ (b + η) + ν := by
    rw [normalMatrix_mulVec_add_ker A (Aᵀ *ᵥ z) hh, hx₁, hν, Matrix.mulVec_add, add_assoc]
  have hdet := isUnit_det_stdNormal A
  refine ⟨hsol, fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ hsol⟩⟩
  calc x = ((Aᵀ * A + 1)⁻¹ * (Aᵀ * A + 1)) *ᵥ x := by
          rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
    _ = (Aᵀ * A + 1)⁻¹ *ᵥ ((Aᵀ * A + 1) *ᵥ x) := by rw [Matrix.mulVec_mulVec]
    _ = (Aᵀ * A + 1)⁻¹ *ᵥ ((Aᵀ * A + 1) *ᵥ (Aᵀ *ᵥ z + h)) := by rw [hx, hsol]
    _ = ((Aᵀ * A + 1)⁻¹ * (Aᵀ * A + 1)) *ᵥ (Aᵀ *ᵥ z + h) := by rw [Matrix.mulVec_mulVec]
    _ = Aᵀ *ᵥ z + h := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- **Euclidean adjoint splitting and RTO equivalence**: given `ν = Aᵀ δ + h` with `h ∈ ker A`
and `(A * Aᵀ + 1) z = b + η + δ`, `Aᵀ z + h` equals the whitened RTO minimizer
`stdPosteriorMean A (b + η) + (stdPosteriorCov A).toEuclideanLin ν` and globally minimizes
`‖b + η - A x‖² + ‖x - ν‖²`. -/
theorem perturbedNormal_euclidean_sol_eq_transpose_add_ker (A : Matrix (Fin m) (Fin n) ℝ)
    {b η δ : EuclideanSpace ℝ (Fin m)} {ν h : EuclideanSpace ℝ (Fin n)}
    {z : EuclideanSpace ℝ (Fin m)}
    (hν : ν = Aᵀ.toEuclideanLin δ + h) (hh : h ∈ LinearMap.ker A.toEuclideanLin)
    (hz : (A * Aᵀ + 1).toEuclideanLin z = b + η + δ) :
    Aᵀ.toEuclideanLin z + h = stdPosteriorMean A (b + η) + (stdPosteriorCov A).toEuclideanLin ν ∧
      ∀ y : EuclideanSpace ℝ (Fin n),
        ‖b + η - A.toEuclideanLin (Aᵀ.toEuclideanLin z + h)‖ ^ 2 +
            ‖Aᵀ.toEuclideanLin z + h - ν‖ ^ 2 ≤
          ‖b + η - A.toEuclideanLin y‖ ^ 2 + ‖y - ν‖ ^ 2 := by
  have hν' : ν.ofLp = Aᵀ *ᵥ δ.ofLp + h.ofLp := by
    simpa only [WithLp.ofLp_add, toEuclideanLin_ofLp_eq_mulVec] using congrArg WithLp.ofLp hν
  have hh' : A *ᵥ h.ofLp = 0 := by
    rw [← toEuclideanLin_ofLp_eq_mulVec, LinearMap.mem_ker.mp hh, WithLp.ofLp_zero]
  have hz' : (A * Aᵀ + 1) *ᵥ z.ofLp = b.ofLp + η.ofLp + δ.ofLp := by
    simpa only [toEuclideanLin_ofLp_eq_mulVec, WithLp.ofLp_add] using congrArg WithLp.ofLp hz
  have hsol' : (Aᵀ * A + 1) *ᵥ (Aᵀ.toEuclideanLin z + h).ofLp = Aᵀ *ᵥ (b + η).ofLp + ν.ofLp := by
    simpa only [WithLp.ofLp_add, toEuclideanLin_ofLp_eq_mulVec] using
      (perturbedNormal_sol_eq_transpose_mulVec_add_ker A hν' hh' hz').1
  exact ⟨((stdRtoObjective_min_tfae A b η ν _).out 3 4).mp hsol',
    ((stdRtoObjective_min_tfae A b η ν _).out 3 1).mp hsol'⟩

end PerturbedNormalSplitting

/-! ### 2. Two-regime i.i.d. splitting posterior sampling algorithm -/

section TwoRegimeSampler

variable {m n : ℕ}

/-- Splitting-based posterior sampler: computes `δ = (A * Aᵀ)⁻¹ A ν`, `h = ν - Aᵀ δ`, solves
`(A * Aᵀ + 1) z = b + η + δ`, and returns `Aᵀ z + h`. -/
def splittingSample (A : Matrix (Fin m) (Fin n) ℝ)
    (b η : EuclideanSpace ℝ (Fin m)) (ν : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  let δ := splittingDelta A ν
  let h := splittingNull A ν
  Aᵀ.toEuclideanLin ((A * Aᵀ + 1)⁻¹.toEuclideanLin (b + η + δ)) + h

/-- Definitional formula for `splittingSample`. -/
theorem splittingSample_def (A : Matrix (Fin m) (Fin n) ℝ)
    (b η : EuclideanSpace ℝ (Fin m)) (ν : EuclideanSpace ℝ (Fin n)) :
    splittingSample A b η ν =
      Aᵀ.toEuclideanLin ((A * Aᵀ + 1)⁻¹.toEuclideanLin (b + η + splittingDelta A ν)) +
        splittingNull A ν := rfl

@[simp, grind =] theorem splittingSample_zero_left (b η : EuclideanSpace ℝ (Fin m))
    (ν : EuclideanSpace ℝ (Fin n)) :
    splittingSample (0 : Matrix (Fin m) (Fin n) ℝ) b η ν = ν := by simp [splittingSample]

@[simp, grind =] theorem splittingSample_zero_rhs (A : Matrix (Fin m) (Fin n) ℝ) :
    splittingSample A 0 0 0 = 0 := by simp [splittingSample]

/-- Under full row rank `A.rank = m`, `splittingSample A b η ν` equals the whitened RTO minimizer
`stdPosteriorMean A (b + η) + (stdPosteriorCov A).toEuclideanLin ν`. -/
theorem splittingSample_eq_stdRto (A : Matrix (Fin m) (Fin n) ℝ) (hA : A.rank = m)
    (b η : EuclideanSpace ℝ (Fin m)) (ν : EuclideanSpace ℝ (Fin n)) :
    splittingSample A b η ν =
      stdPosteriorMean A (b + η) + (stdPosteriorCov A).toEuclideanLin ν := by
  have hz : (A * Aᵀ + 1).toEuclideanLin
      ((A * Aᵀ + 1)⁻¹.toEuclideanLin (b + η + splittingDelta A ν)) =
      b + η + splittingDelta A ν := by
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      Matrix.mul_nonsing_inv _ (isUnit_det_stdAdjoint A), Matrix.toLpLin_one, LinearMap.id_apply]
  rw [splittingSample_def]
  exact (perturbedNormal_euclidean_sol_eq_transpose_add_ker A
    (eq_transpose_splittingDelta_add_splittingNull A ν)
    (splittingNull_mem_ker_of_rank_eq A hA ν) hz).1

/-- Under full row rank `A.rank = m`, `splittingSample A b η ν` globally minimizes the whitened
RTO quadratic objective `‖b + η - A x‖² + ‖x - ν‖²`. -/
theorem isMin_stdRtoObjective_splittingSample (A : Matrix (Fin m) (Fin n) ℝ) (hA : A.rank = m)
    (b η : EuclideanSpace ℝ (Fin m)) (ν y : EuclideanSpace ℝ (Fin n)) :
    ‖b + η - A.toEuclideanLin (splittingSample A b η ν)‖ ^ 2 +
        ‖splittingSample A b η ν - ν‖ ^ 2 ≤
      ‖b + η - A.toEuclideanLin y‖ ^ 2 + ‖y - ν‖ ^ 2 := by
  rw [splittingSample_eq_stdRto A hA b η ν]
  have h41 := (stdRtoObjective_min_tfae A b η ν
    (stdPosteriorMean A (b + η) + (stdPosteriorCov A).toEuclideanLin ν)).out 4 1
  exact h41.mp rfl y

private lemma iIndepFun_and_hasLaw_of_eq_stdRto {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (samp : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hsamp : ∀ η₀ ν₀,
      samp η₀ ν₀ = stdPosteriorMean A (b + η₀) + (stdPosteriorCov A).toEuclideanLin ν₀)
    (η : ι → Ω → EuclideanSpace ℝ (Fin m)) (ν : ι → Ω → EuclideanSpace ℝ (Fin n))
    (hind : iIndepFun (fun j ω ↦ (η j ω, ν j ω)) P)
    (hην : ∀ j, IndepFun (η j) (ν j) P)
    (hη : ∀ j, HasLaw (η j) (multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) 1) P)
    (hν : ∀ j, HasLaw (ν j) (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) 1) P) :
    iIndepFun (fun j ω ↦ samp (η j ω) (ν j ω)) P ∧
      ∀ j, HasLaw (fun ω ↦ samp (η j ω) (ν j ω))
        (multivariateGaussian (stdPosteriorMean A b) (stdPosteriorCov A)) P := by
  have hrto := iIndepFun_rtoSample_and_hasLaw A Matrix.PosDef.one Matrix.PosDef.one 0 b η ν
    hind hην hη hν
  simp only [posteriorMean_one_one_zero, posteriorCov_one_one] at hrto
  have hfun : ∀ j ω, samp (η j ω) (ν j ω) =
      posteriorMean A (1 : Matrix (Fin n) (Fin n) ℝ) (1 : Matrix (Fin m) (Fin m) ℝ)
        (0 + ν j ω) (b + η j ω) := fun j ω ↦ by
    rw [hsamp (η j ω) (ν j ω), zero_add, posteriorMean_def, posteriorCov_one_one,
      Matrix.inv_eq_left_inv (Matrix.one_mul (1 : Matrix (Fin n) (Fin n) ℝ)),
      Matrix.inv_eq_left_inv (Matrix.one_mul (1 : Matrix (Fin m) (Fin m) ℝ))]
    simp only [Matrix.toLpLin_one, LinearMap.id_apply, map_add, stdPosteriorMean_def]
  simp_rw [hfun]
  exact hrto

/-- **Single-draw posterior law of the splitting sampler**: if `A.rank = m` and `η ~ N(0, I_m)`
and `ν ~ N(0, I_n)` are independent, `splittingSample A b η ν` has the posterior law. -/
theorem hasLaw_splittingSample (A : Matrix (Fin m) (Fin n) ℝ) (hA : A.rank = m)
    (b : EuclideanSpace ℝ (Fin m)) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : Ω → EuclideanSpace ℝ (Fin m)} {ν : Ω → EuclideanSpace ℝ (Fin n)}
    (hην : IndepFun η ν P)
    (hη : HasLaw η (multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) 1) P)
    (hν : HasLaw ν (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) 1) P) :
    HasLaw (fun ω ↦ splittingSample A b (η ω) (ν ω))
      (multivariateGaussian (stdPosteriorMean A b) (stdPosteriorCov A)) P := by
  rw [show (fun ω ↦ splittingSample A b (η ω) (ν ω)) =
      fun ω ↦ stdPosteriorMean A (b + η ω) + (stdPosteriorCov A).toEuclideanLin (ν ω) from
    funext fun ω ↦ splittingSample_eq_stdRto A hA b (η ω) (ν ω)]
  exact hasLaw_stdRtoSample A b hην hη hν

/-- **Mutually independent i.i.d. sampling for the splitting sampler** when `A.rank = m`. -/
theorem iIndepFun_splittingSample_and_hasLaw {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : A.rank = m) (b : EuclideanSpace ℝ (Fin m))
    (η : ι → Ω → EuclideanSpace ℝ (Fin m)) (ν : ι → Ω → EuclideanSpace ℝ (Fin n))
    (hind : iIndepFun (fun j ω ↦ (η j ω, ν j ω)) P)
    (hην : ∀ j, IndepFun (η j) (ν j) P)
    (hη : ∀ j, HasLaw (η j) (multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) 1) P)
    (hν : ∀ j, HasLaw (ν j) (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) 1) P) :
    iIndepFun (fun j ω ↦ splittingSample A b (η j ω) (ν j ω)) P ∧
      ∀ j, HasLaw (fun ω ↦ splittingSample A b (η j ω) (ν j ω))
        (multivariateGaussian (stdPosteriorMean A b) (stdPosteriorCov A)) P :=
  iIndepFun_and_hasLaw_of_eq_stdRto A b (splittingSample A b)
    (splittingSample_eq_stdRto A hA b) η ν hind hην hη hν

/-- Two-regime posterior sampler switching between the direct `n × n` normal equations (`n ≤ m`)
and the `m × m` subspace-splitting adjoint algorithm (`m < n`). -/
def twoRegimeSample (A : Matrix (Fin m) (Fin n) ℝ)
    (b η : EuclideanSpace ℝ (Fin m)) (ν : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  if n ≤ m then (Aᵀ * A + 1)⁻¹.toEuclideanLin (Aᵀ.toEuclideanLin (b + η) + ν)
  else splittingSample A b η ν

/-- Definitional formula for `twoRegimeSample`. -/
theorem twoRegimeSample_def (A : Matrix (Fin m) (Fin n) ℝ)
    (b η : EuclideanSpace ℝ (Fin m)) (ν : EuclideanSpace ℝ (Fin n)) :
    twoRegimeSample A b η ν =
      if n ≤ m then (Aᵀ * A + 1)⁻¹.toEuclideanLin (Aᵀ.toEuclideanLin (b + η) + ν)
      else splittingSample A b η ν := rfl

/-- Overdetermined/square branch `n ≤ m` of `twoRegimeSample`. -/
theorem twoRegimeSample_of_le (A : Matrix (Fin m) (Fin n) ℝ) (hle : n ≤ m)
    (b η : EuclideanSpace ℝ (Fin m)) (ν : EuclideanSpace ℝ (Fin n)) :
    twoRegimeSample A b η ν = (Aᵀ * A + 1)⁻¹.toEuclideanLin (Aᵀ.toEuclideanLin (b + η) + ν) := by
  rw [twoRegimeSample_def, ite_eq_left hle]

/-- Underdetermined branch `m < n` of `twoRegimeSample`. -/
theorem twoRegimeSample_of_lt (A : Matrix (Fin m) (Fin n) ℝ) (hlt : m < n)
    (b η : EuclideanSpace ℝ (Fin m)) (ν : EuclideanSpace ℝ (Fin n)) :
    twoRegimeSample A b η ν = splittingSample A b η ν := by
  rw [twoRegimeSample_def, ite_eq_right (Nat.not_le.mpr hlt)]

@[simp, grind =] theorem twoRegimeSample_zero_left (b η : EuclideanSpace ℝ (Fin m))
    (ν : EuclideanSpace ℝ (Fin n)) :
    twoRegimeSample (0 : Matrix (Fin m) (Fin n) ℝ) b η ν = ν := by
  by_cases hle : n ≤ m <;> simp [twoRegimeSample_def, hle]

@[simp, grind =] theorem twoRegimeSample_zero_rhs (A : Matrix (Fin m) (Fin n) ℝ) :
    twoRegimeSample A 0 0 0 = 0 := by
  by_cases hle : n ≤ m <;> simp [twoRegimeSample_def, hle]

/-- Under full rank `A.rank = min m n`, `twoRegimeSample A b η ν` equals the whitened RTO
minimizer in both `n ≤ m` and `m < n` regimes. -/
theorem twoRegimeSample_eq_stdRto (A : Matrix (Fin m) (Fin n) ℝ) (hA : A.rank = min m n)
    (b η : EuclideanSpace ℝ (Fin m)) (ν : EuclideanSpace ℝ (Fin n)) :
    twoRegimeSample A b η ν =
      stdPosteriorMean A (b + η) + (stdPosteriorCov A).toEuclideanLin ν := by
  by_cases hle : n ≤ m
  · rw [twoRegimeSample_of_le A hle, map_add, stdPosteriorMean_def, stdPosteriorCov_def]
  · have hlt : m < n := Nat.lt_of_not_ge hle
    rw [twoRegimeSample_of_lt A hlt,
      splittingSample_eq_stdRto A (rank_eq_of_le_of_rank_eq_min A hlt.le hA) b η ν]

/-- Explicit regime-wise equation verification for `twoRegimeSample` when `A.rank = min m n`. -/
theorem twoRegimeSample_solves_equations (A : Matrix (Fin m) (Fin n) ℝ) (hA : A.rank = min m n)
    (b η : EuclideanSpace ℝ (Fin m)) (ν : EuclideanSpace ℝ (Fin n)) :
    (n ≤ m → (Aᵀ * A + 1) *ᵥ (twoRegimeSample A b η ν).ofLp = Aᵀ *ᵥ (b + η).ofLp + ν.ofLp) ∧
      (m < n →
        let δ := splittingDelta A ν
        let h := splittingNull A ν
        let z := (A * Aᵀ + 1)⁻¹.toEuclideanLin (b + η + δ)
        (A * Aᵀ) *ᵥ δ.ofLp = A *ᵥ ν.ofLp ∧ h = ν - Aᵀ.toEuclideanLin δ ∧
          (A * Aᵀ + 1) *ᵥ z.ofLp = (b + η + δ).ofLp ∧
          twoRegimeSample A b η ν = Aᵀ.toEuclideanLin z + h) := by
  refine ⟨fun hle ↦ ?_, fun hlt ↦ ?_⟩
  · rw [twoRegimeSample_of_le A hle, toEuclideanLin_ofLp_eq_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_det_stdNormal A), Matrix.one_mulVec, WithLp.ofLp_add,
      toEuclideanLin_ofLp_eq_mulVec]
  · have hAm := rank_eq_of_le_of_rank_eq_min A hlt.le hA
    refine ⟨self_mul_transpose_mulVec_splittingDelta A hAm ν, splittingNull_def A ν, ?_, ?_⟩
    · rw [toEuclideanLin_ofLp_eq_mulVec, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ (isUnit_det_stdAdjoint A), Matrix.one_mulVec]
    · rw [twoRegimeSample_of_lt A hlt, splittingSample_def]

/-- **Single-draw posterior law of `twoRegimeSample`** under full rank `A.rank = min m n`. -/
theorem hasLaw_twoRegimeSample (A : Matrix (Fin m) (Fin n) ℝ) (hA : A.rank = min m n)
    (b : EuclideanSpace ℝ (Fin m)) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : Ω → EuclideanSpace ℝ (Fin m)} {ν : Ω → EuclideanSpace ℝ (Fin n)}
    (hην : IndepFun η ν P)
    (hη : HasLaw η (multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) 1) P)
    (hν : HasLaw ν (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) 1) P) :
    HasLaw (fun ω ↦ twoRegimeSample A b (η ω) (ν ω))
      (multivariateGaussian (stdPosteriorMean A b) (stdPosteriorCov A)) P := by
  rw [show (fun ω ↦ twoRegimeSample A b (η ω) (ν ω)) =
      fun ω ↦ stdPosteriorMean A (b + η ω) + (stdPosteriorCov A).toEuclideanLin (ν ω) from
    funext fun ω ↦ twoRegimeSample_eq_stdRto A hA b (η ω) (ν ω)]
  exact hasLaw_stdRtoSample A b hην hη hν

/-- **Two-regime i.i.d. posterior sampling theorem**: under full rank `A.rank = min m n`,
independent standard-normal perturbation pairs `(η j, ν j)` produce mutually independent
posterior draws `twoRegimeSample A b (η j) (ν j)` in both `n ≤ m` and `m < n` regimes. -/
theorem iIndepFun_twoRegimeSample_and_hasLaw {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : A.rank = min m n) (b : EuclideanSpace ℝ (Fin m))
    (η : ι → Ω → EuclideanSpace ℝ (Fin m)) (ν : ι → Ω → EuclideanSpace ℝ (Fin n))
    (hind : iIndepFun (fun j ω ↦ (η j ω, ν j ω)) P)
    (hην : ∀ j, IndepFun (η j) (ν j) P)
    (hη : ∀ j, HasLaw (η j) (multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) 1) P)
    (hν : ∀ j, HasLaw (ν j) (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) 1) P) :
    iIndepFun (fun j ω ↦ twoRegimeSample A b (η j ω) (ν j ω)) P ∧
      ∀ j, HasLaw (fun ω ↦ twoRegimeSample A b (η j ω) (ν j ω))
        (multivariateGaussian (stdPosteriorMean A b) (stdPosteriorCov A)) P :=
  iIndepFun_and_hasLaw_of_eq_stdRto A b (twoRegimeSample A b)
    (twoRegimeSample_eq_stdRto A hA b) η ν hind hην hη hν

end TwoRegimeSampler

/-! ### 3. Reduced SVD representation and conditioning cancellation -/

section ReducedSVD

variable {m n : ℕ}

/-- Full row rank `A.rank = m` implies `m ≤ n`. -/
private lemma le_of_rank_eq (A : Matrix (Fin m) (Fin n) ℝ) (hA : A.rank = m) : m ≤ n := by
  simpa only [Fintype.card_fin, hA] using A.rank_le_card_width

/-- **Reduced SVD existence** for full-row-rank matrices `A.rank = m`. -/
theorem exists_reduced_svd_of_rank_eq (A : Matrix (Fin m) (Fin n) ℝ) (hA : A.rank = m) :
    ∃ (u : Fin m → EuclideanSpace ℝ (Fin m)) (v : Fin m → EuclideanSpace ℝ (Fin n))
      (σ : Fin m → ℝ),
      Orthonormal ℝ u ∧ Orthonormal ℝ v ∧ (∀ k : Fin m, 0 < σ k) ∧
        A.toEuclideanLin =
          ∑ k : Fin m, σ k • (InnerProductSpace.rankOne ℝ (u k) (v k)).toLinearMap := by
  have hmin : min (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin m))) = m := by
    rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin, min_eq_right (le_of_rank_eq A hA)]
  obtain ⟨v₀, u₀, hv₀, hu₀, hsvd⟩ :=
    LinearMap.exists_orthonormal_eq_sum_singularValues_smul_rankOne A.toEuclideanLin
  let e : Fin m ≃ Fin (min (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin m)))) := finCongr hmin.symm
  refine ⟨u₀ ∘ e, v₀ ∘ e, fun k ↦ A.toEuclideanLin.singularValues k,
    hu₀.comp e e.injective, hv₀.comp e e.injective, fun k ↦ ?_, ?_⟩
  · refine lt_of_le_of_ne (A.toEuclideanLin.singularValues_nonneg k) fun h0 ↦ ?_
    have hle_rank := (A.toEuclideanLin.singularValues_eq_zero_iff_le_finrank_range).mp h0.symm
    rw [← Matrix.rank_eq_finrank_range_toEuclideanLin, hA] at hle_rank
    exact absurd (lt_of_lt_of_le k.isLt hle_rank) (lt_irrefl _)
  · conv_lhs => rw [hsvd]
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [e, Function.comp_apply, Fin.val_cast]
    rfl

/-- A reduced SVD `(u, v, σ)` with orthonormal `u`, `v` and positive `σ` implies `A.rank = m`. -/
theorem rank_eq_of_reduced_svd {A : Matrix (Fin m) (Fin n) ℝ}
    {u : Fin m → EuclideanSpace ℝ (Fin m)} {v : Fin m → EuclideanSpace ℝ (Fin n)}
    {σ : Fin m → ℝ} (hu : Orthonormal ℝ u) (hv : Orthonormal ℝ v) (hσ : ∀ k, 0 < σ k)
    (hsvd : A.toEuclideanLin =
      ∑ k : Fin m, σ k • (InnerProductSpace.rankOne ℝ (u k) (v k)).toLinearMap) :
    A.rank = m := by
  have hsub : Submodule.span ℝ (Set.range u) ≤ LinearMap.range A.toEuclideanLin := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    refine ⟨(σ k)⁻¹ • v k, ?_⟩
    rw [hsvd, LinearMap.sum_apply]
    simp only [LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
      InnerProductSpace.rankOne_apply, inner_smul_right, orthonormal_iff_ite.mp hv]
    rw [Finset.sum_eq_single k (fun j _ hj ↦ by simp [hj]) (by simp)]
    simp only [ite_true, mul_one, smul_smul, mul_inv_cancel₀ (hσ k).ne', one_smul]
  have hle : m ≤ Module.finrank ℝ (LinearMap.range A.toEuclideanLin) := by
    calc m = Fintype.card (Fin m) := (Fintype.card_fin m).symm
      _ = Module.finrank ℝ (Submodule.span ℝ (Set.range u)) :=
          (finrank_span_eq_card hu.linearIndependent).symm
      _ ≤ Module.finrank ℝ (LinearMap.range A.toEuclideanLin) := Submodule.finrank_mono hsub
  rw [Matrix.rank_eq_finrank_range_toEuclideanLin]
  exact le_antisymm (by simpa only [← Matrix.rank_eq_finrank_range_toEuclideanLin, Fintype.card_fin]
    using A.rank_le_card_height) hle

/-- Adjoint reduced SVD expansion `Aᵀ = ∑ k, σ k • rankOne (v k) (u k)`. -/
theorem transpose_toEuclideanLin_eq_of_reduced_svd {A : Matrix (Fin m) (Fin n) ℝ}
    {u : Fin m → EuclideanSpace ℝ (Fin m)} {v : Fin m → EuclideanSpace ℝ (Fin n)}
    {σ : Fin m → ℝ}
    (hsvd : A.toEuclideanLin =
      ∑ k : Fin m, σ k • (InnerProductSpace.rankOne ℝ (u k) (v k)).toLinearMap) :
    Aᵀ.toEuclideanLin =
      ∑ k : Fin m, σ k • (InnerProductSpace.rankOne ℝ (v k) (u k)).toLinearMap := by
  refine LinearMap.ext fun x ↦ ext_inner_right ℝ fun y ↦ ?_
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial A,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left, hsvd]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
    InnerProductSpace.rankOne_apply, inner_sum, sum_inner, inner_smul_right, inner_smul_left,
    RCLike.conj_to_real]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [real_inner_comm x (u k), real_inner_comm y (v k)]; ring

/-- Action of `A.toEuclideanLin` on `v k`: `A.toEuclideanLin (v k) = σ k • u k`. -/
theorem toEuclideanLin_rightSingular_of_reduced_svd {A : Matrix (Fin m) (Fin n) ℝ}
    {u : Fin m → EuclideanSpace ℝ (Fin m)} {v : Fin m → EuclideanSpace ℝ (Fin n)}
    {σ : Fin m → ℝ} (hv : Orthonormal ℝ v)
    (hsvd : A.toEuclideanLin =
      ∑ k : Fin m, σ k • (InnerProductSpace.rankOne ℝ (u k) (v k)).toLinearMap) (k : Fin m) :
    A.toEuclideanLin (v k) = σ k • u k := by
  rw [hsvd, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
    InnerProductSpace.rankOne_apply, orthonormal_iff_ite.mp hv, ite_smul, one_smul, zero_smul]
  rw [Finset.sum_eq_single k (fun j _ hj ↦ by simp [hj]) (by simp)]
  simp

/-- Action of `Aᵀ.toEuclideanLin` on `u k`: `Aᵀ.toEuclideanLin (u k) = σ k • v k`. -/
theorem transpose_toEuclideanLin_leftSingular_of_reduced_svd {A : Matrix (Fin m) (Fin n) ℝ}
    {u : Fin m → EuclideanSpace ℝ (Fin m)} {v : Fin m → EuclideanSpace ℝ (Fin n)}
    {σ : Fin m → ℝ} (hu : Orthonormal ℝ u)
    (hsvd : A.toEuclideanLin =
      ∑ k : Fin m, σ k • (InnerProductSpace.rankOne ℝ (u k) (v k)).toLinearMap) (k : Fin m) :
    Aᵀ.toEuclideanLin (u k) = σ k • v k := by
  rw [transpose_toEuclideanLin_eq_of_reduced_svd hsvd, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
    InnerProductSpace.rankOne_apply, orthonormal_iff_ite.mp hu, ite_smul, one_smul, zero_smul]
  rw [Finset.sum_eq_single k (fun j _ hj ↦ by simp [hj]) (by simp)]
  simp

/-- Eigenvector identity `(A * Aᵀ).toEuclideanLin (u k) = (σ k ^ 2) • u k`. -/
theorem self_mul_transpose_toEuclideanLin_leftSingular_of_reduced_svd
    {A : Matrix (Fin m) (Fin n) ℝ} {u : Fin m → EuclideanSpace ℝ (Fin m)}
    {v : Fin m → EuclideanSpace ℝ (Fin n)} {σ : Fin m → ℝ}
    (hu : Orthonormal ℝ u) (hv : Orthonormal ℝ v)
    (hsvd : A.toEuclideanLin =
      ∑ k : Fin m, σ k • (InnerProductSpace.rankOne ℝ (u k) (v k)).toLinearMap) (k : Fin m) :
    (A * Aᵀ).toEuclideanLin (u k) = (σ k ^ 2) • u k := by
  rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply,
    transpose_toEuclideanLin_leftSingular_of_reduced_svd hu hsvd k, map_smul,
    toEuclideanLin_rightSingular_of_reduced_svd hv hsvd k, smul_smul, ← sq]

/-- **Reduced SVD formula for `δ`**:
`(A * Aᵀ)⁻¹.toEuclideanLin (A.toEuclideanLin ν) = ∑ k : Fin m, (⟪v k, ν⟫ / σ k) • u k`. -/
theorem splittingDelta_eq_sum_reduced_svd {A : Matrix (Fin m) (Fin n) ℝ}
    {u : Fin m → EuclideanSpace ℝ (Fin m)} {v : Fin m → EuclideanSpace ℝ (Fin n)}
    {σ : Fin m → ℝ} (hu : Orthonormal ℝ u) (hv : Orthonormal ℝ v) (hσ : ∀ k, 0 < σ k)
    (hsvd : A.toEuclideanLin =
      ∑ k : Fin m, σ k • (InnerProductSpace.rankOne ℝ (u k) (v k)).toLinearMap)
    (ν : EuclideanSpace ℝ (Fin n)) :
    (A * Aᵀ)⁻¹.toEuclideanLin (A.toEuclideanLin ν) =
      ∑ k : Fin m, (⟪v k, ν⟫ / σ k) • u k := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp
    (isUnit_self_mul_transpose_of_rank_eq A (rank_eq_of_reduced_svd hu hv hσ hsvd))
  let δ₀ : EuclideanSpace ℝ (Fin m) := ∑ k : Fin m, (⟪v k, ν⟫ / σ k) • u k
  have hAAt : (A * Aᵀ).toEuclideanLin δ₀ = A.toEuclideanLin ν := by
    have hlhs : (A * Aᵀ).toEuclideanLin δ₀ = ∑ k : Fin m, (σ k * ⟪v k, ν⟫) • u k := by
      simp only [δ₀, map_sum, map_smul,
        self_mul_transpose_toEuclideanLin_leftSingular_of_reduced_svd hu hv hsvd, smul_smul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [div_mul_eq_mul_div, mul_div_assoc, sq, mul_div_cancel_left₀ _ (hσ k).ne']
      ring_nf
    have hrhs : A.toEuclideanLin ν = ∑ k : Fin m, (σ k * ⟪v k, ν⟫) • u k := by
      rw [hsvd, LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [smul_smul]
    rw [hlhs, hrhs]
  calc (A * Aᵀ)⁻¹.toEuclideanLin (A.toEuclideanLin ν)
      = ((A * Aᵀ)⁻¹ * (A * Aᵀ)).toEuclideanLin δ₀ := by
          rw [← hAAt, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
    _ = δ₀ := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.toLpLin_one, LinearMap.id_apply]

/-- **Condition-number cancellation in `Aᵀ δ`**:
`Aᵀ.toEuclideanLin ((A * Aᵀ)⁻¹.toEuclideanLin (A.toEuclideanLin ν)) = ∑ k : Fin m, ⟪v k, ν⟫ • v k`.
-/
theorem transpose_splittingDelta_eq_sum_reduced_svd {A : Matrix (Fin m) (Fin n) ℝ}
    {u : Fin m → EuclideanSpace ℝ (Fin m)} {v : Fin m → EuclideanSpace ℝ (Fin n)}
    {σ : Fin m → ℝ} (hu : Orthonormal ℝ u) (hv : Orthonormal ℝ v) (hσ : ∀ k, 0 < σ k)
    (hsvd : A.toEuclideanLin =
      ∑ k : Fin m, σ k • (InnerProductSpace.rankOne ℝ (u k) (v k)).toLinearMap)
    (ν : EuclideanSpace ℝ (Fin n)) :
    Aᵀ.toEuclideanLin ((A * Aᵀ)⁻¹.toEuclideanLin (A.toEuclideanLin ν)) =
      ∑ k : Fin m, ⟪v k, ν⟫ • v k := by
  rw [splittingDelta_eq_sum_reduced_svd hu hv hσ hsvd ν, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, transpose_toEuclideanLin_leftSingular_of_reduced_svd hu hsvd k, smul_smul,
    div_mul_cancel₀ _ (hσ k).ne']

/-- Orthogonal-projection form of the reduced-SVD cancellation:
`∑ k : Fin m, ⟪v k, ν⟫ • v k = (LinearMap.range Aᵀ.toEuclideanLin).starProjection ν`. -/
theorem transpose_splittingDelta_eq_starProjection_of_reduced_svd {A : Matrix (Fin m) (Fin n) ℝ}
    {u : Fin m → EuclideanSpace ℝ (Fin m)} {v : Fin m → EuclideanSpace ℝ (Fin n)}
    {σ : Fin m → ℝ} (hu : Orthonormal ℝ u) (hv : Orthonormal ℝ v) (hσ : ∀ k, 0 < σ k)
    (hsvd : A.toEuclideanLin =
      ∑ k : Fin m, σ k • (InnerProductSpace.rankOne ℝ (u k) (v k)).toLinearMap)
    (ν : EuclideanSpace ℝ (Fin n)) :
    ∑ k : Fin m, ⟪v k, ν⟫ • v k = (LinearMap.range Aᵀ.toEuclideanLin).starProjection ν := by
  rw [← transpose_splittingDelta_eq_sum_reduced_svd hu hv hσ hsvd ν]
  exact transpose_splittingDelta_eq_starProjection A (rank_eq_of_reduced_svd hu hv hσ hsvd) ν

/-- **Condition-number cancellation in `Aᵀ (A * Aᵀ + 1)⁻¹ δ`**:
`(Aᵀ * (A * Aᵀ + 1)⁻¹).toEuclideanLin ((A * Aᵀ)⁻¹.toEuclideanLin (A.toEuclideanLin ν)) =`
`∑ k : Fin m, (⟪v k, ν⟫ / (1 + σ k ^ 2)) • v k`. -/
theorem transpose_inv_adjoint_splittingDelta_eq_sum_reduced_svd {A : Matrix (Fin m) (Fin n) ℝ}
    {u : Fin m → EuclideanSpace ℝ (Fin m)} {v : Fin m → EuclideanSpace ℝ (Fin n)}
    {σ : Fin m → ℝ} (hu : Orthonormal ℝ u) (hv : Orthonormal ℝ v) (hσ : ∀ k, 0 < σ k)
    (hsvd : A.toEuclideanLin =
      ∑ k : Fin m, σ k • (InnerProductSpace.rankOne ℝ (u k) (v k)).toLinearMap)
    (ν : EuclideanSpace ℝ (Fin n)) :
    (Aᵀ * (A * Aᵀ + 1)⁻¹).toEuclideanLin ((A * Aᵀ)⁻¹.toEuclideanLin (A.toEuclideanLin ν)) =
      ∑ k : Fin m, (⟪v k, ν⟫ / (1 + σ k ^ 2)) • v k := by
  let z₀ : EuclideanSpace ℝ (Fin m) :=
    ∑ k : Fin m, (⟪v k, ν⟫ / (σ k * (1 + σ k ^ 2))) • u k
  have hz₀ : (A * Aᵀ + 1).toEuclideanLin z₀ =
      (A * Aᵀ)⁻¹.toEuclideanLin (A.toEuclideanLin ν) := by
    rw [splittingDelta_eq_sum_reduced_svd hu hv hσ hsvd ν]
    simp only [z₀, map_add, LinearMap.add_apply, Matrix.toLpLin_one, LinearMap.id_apply,
      map_sum, map_smul,
      self_mul_transpose_toEuclideanLin_leftSingular_of_reduced_svd hu hv hsvd]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show σ k ^ 2 • u k + u k = (σ k ^ 2 + 1) • u k by rw [add_smul, one_smul], smul_smul]
    congr 1
    have hne1 : σ k ≠ 0 := (hσ k).ne'
    have hne2 : 1 + σ k ^ 2 ≠ 0 := by positivity
    field_simp [hne1, hne2]
    ring
  have hinv_z₀ : (A * Aᵀ + 1)⁻¹.toEuclideanLin ((A * Aᵀ)⁻¹.toEuclideanLin (A.toEuclideanLin ν)) =
      z₀ := by
    rw [← hz₀, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      Matrix.nonsing_inv_mul _ (isUnit_det_stdAdjoint A), Matrix.toLpLin_one, LinearMap.id_apply]
  rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply, hinv_z₀]
  simp only [z₀, map_sum, map_smul,
    transpose_toEuclideanLin_leftSingular_of_reduced_svd hu hsvd, smul_smul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  have hne1 : σ k ≠ 0 := (hσ k).ne'
  have hne2 : 1 + σ k ^ 2 ≠ 0 := by positivity
  field_simp [hne1, hne2]

end ReducedSVD

/-! ### 4. Non-vacuity witness -/

section Witness

private lemma inner_fin2 (x y : EuclideanSpace ℝ (Fin 2)) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [star_trivial]; ring

private lemma inner_fin3 (x y : EuclideanSpace ℝ (Fin 3)) :
    ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  simp only [star_trivial]; ring

/-- **Concrete `Fin 2 × Fin 3` full-row-rank witness** verifying `A.rank = 2`,
`(A * Aᵀ).PosDef`, exact subspace splitting `(δ, h)`, agreement with `stdPosteriorMean` +
`stdPosteriorCov`, `IndepFun δ h` under `multivariateGaussian 0 1`, single-sample and 2-sample
i.i.d. posterior laws for `twoRegimeSample`, and all three reduced-SVD formulas with `σ = ![√3, 1]`.
-/
theorem exists_subspaceSplitting_fin_two_three_witness :
    let A : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 0, 1], ![0, 1, 1]]
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
    let η₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
    let ν₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 2, 0]
    let u : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![1 / √2, 1 / √2], WithLp.toLp 2 ![1 / √2, -(1 / √2)]]
    let v : Fin 2 → EuclideanSpace ℝ (Fin 3) :=
      ![WithLp.toLp 2 ![1 / √6, 1 / √6, 2 / √6], WithLp.toLp 2 ![1 / √2, -(1 / √2), 0]]
    let σ : Fin 2 → ℝ := ![√3, 1]
    let P₀ : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3)) :=
      (multivariateGaussian 0 1).prod (multivariateGaussian 0 1)
    let P₂ : Measure (Fin 2 → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3)) :=
      Measure.pi fun _ : Fin 2 ↦ P₀
    A.rank = 2 ∧ (A * Aᵀ).PosDef ∧
      splittingDelta A ν₀ = WithLp.toLp 2 ![0, 1] ∧
      splittingNull A ν₀ = WithLp.toLp 2 ![1, 1, -1] ∧
      splittingNull A ν₀ ∈ LinearMap.ker A.toEuclideanLin ∧
      ⟪Aᵀ.toEuclideanLin (splittingDelta A ν₀), splittingNull A ν₀⟫ = 0 ∧
      twoRegimeSample A b η₀ ν₀ = WithLp.toLp 2 ![2, 1, 0] ∧
      twoRegimeSample A b η₀ ν₀ =
        stdPosteriorMean A (b + η₀) + (stdPosteriorCov A).toEuclideanLin ν₀ ∧
      IndepFun (splittingDelta A) (splittingNull A)
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      HasLaw (fun ω ↦ twoRegimeSample A b ω.1 ω.2)
        (multivariateGaussian (stdPosteriorMean A b) (stdPosteriorCov A)) P₀ ∧
      iIndepFun (fun j ω ↦ twoRegimeSample A b (ω j).1 (ω j).2) P₂ ∧
      (∀ j : Fin 2, HasLaw (fun ω ↦ twoRegimeSample A b (ω j).1 (ω j).2)
        (multivariateGaussian (stdPosteriorMean A b) (stdPosteriorCov A)) P₂) ∧
      Orthonormal ℝ u ∧ Orthonormal ℝ v ∧ (∀ k : Fin 2, 0 < σ k) ∧
      A.toEuclideanLin =
        ∑ k : Fin 2, σ k • (InnerProductSpace.rankOne ℝ (u k) (v k)).toLinearMap ∧
      (A * Aᵀ)⁻¹.toEuclideanLin (A.toEuclideanLin ν₀) = ∑ k : Fin 2, (⟪v k, ν₀⟫ / σ k) • u k ∧
      Aᵀ.toEuclideanLin ((A * Aᵀ)⁻¹.toEuclideanLin (A.toEuclideanLin ν₀)) =
        ∑ k : Fin 2, ⟪v k, ν₀⟫ • v k ∧
      (Aᵀ * (A * Aᵀ + 1)⁻¹).toEuclideanLin ((A * Aᵀ)⁻¹.toEuclideanLin (A.toEuclideanLin ν₀)) =
        ∑ k : Fin 2, (⟪v k, ν₀⟫ / (1 + σ k ^ 2)) • v k := by
  intro A b η₀ ν₀ u v σ P₀ P₂
  have hAAt : A * Aᵀ = Matrix.of ![![(2 : ℝ), 1], ![1, 2]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hAAt_pos : (A * Aᵀ).PosDef := by
    rw [hAAt]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.IsHermitian.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp) fun x hx ↦ ?_
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra hzero; push Not at hzero
      exact hx (funext fun i ↦ by fin_cases i <;> [exact hzero.1; exact hzero.2])
    have hpos_sq : 0 < x 0 ^ 2 + x 1 ^ 2 := by
      rcases hne with h0 | h1
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (sq_nonneg _)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1)
    nlinarith [sq_nonneg (x 0 + x 1)]
  have hrank : A.rank = 2 := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Fintype.card_fin] using
      (Matrix.isUnit_self_mul_conjTranspose_iff_rank_eq_card A).mp hAAt_pos.isUnit
  have hAAt_inv : (A * Aᵀ)⁻¹ = Matrix.of ![![(2 / 3 : ℝ), -(1 / 3)], ![-(1 / 3), 2 / 3]] := by
    rw [hAAt]; refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hAAt_one_inv :
      (A * Aᵀ + 1)⁻¹ = Matrix.of ![![(3 / 8 : ℝ), -(1 / 8)], ![-(1 / 8), 3 / 8]] := by
    rw [hAAt]; refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hδ : splittingDelta A ν₀ = WithLp.toLp 2 ![0, 1] := by
    rw [splittingDelta_def, hAAt_inv]; ext i
    fin_cases i <;> simp [A, ν₀, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hh : splittingNull A ν₀ = WithLp.toLp 2 ![1, 1, -1] := by
    rw [splittingNull_def, hδ]; ext i
    fin_cases i <;>
      simp [A, ν₀, Matrix.toLpLin_apply]; norm_num
  have hh_ker := splittingNull_mem_ker_of_rank_eq A hrank ν₀
  have hx : twoRegimeSample A b η₀ ν₀ = WithLp.toLp 2 ![2, 1, 0] := by
    rw [twoRegimeSample_of_lt A (by decide : 2 < 3), splittingSample_def, hδ, hh, hAAt_one_inv]
    ext i; fin_cases i <;>
      simp [A, b, η₀, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
      norm_num
  have hη₀ : HasLaw (Prod.fst : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3) → _)
      (multivariateGaussian 0 1) P₀ := measurePreserving_fst.hasLaw
  have hν₀ : HasLaw (Prod.snd : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3) → _)
      (multivariateGaussian 0 1) P₀ := measurePreserving_snd.hasLaw
  have hpair₂ (j : Fin 2) : HasLaw (fun ω ↦ ω j) P₀ P₂ :=
    (measurePreserving_eval (fun _ : Fin 2 ↦ P₀) j).hasLaw
  have hη₂ (j : Fin 2) := hη₀.fun_comp (hpair₂ j)
  have hν₂ (j : Fin 2) := hν₀.fun_comp (hpair₂ j)
  have htwo₂ := iIndepFun_twoRegimeSample_and_hasLaw
    (Ω := Fin 2 → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3)) (P := P₂)
    A (by simp [hrank]) b (fun j ω ↦ (ω j).1) (fun j ω ↦ (ω j).2)
    (iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable))
    (fun j ↦ (indepFun_iff_hasLaw_prodMk_prod (hη₂ j) (hν₂ j)).mpr (hpair₂ j)) hη₂ hν₂
  have hsq2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq6 : (√6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h2pos : √2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h6pos : √6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h26 : √2 * √6 = 2 * √3 := by
    have hmul : √2 * √6 = √12 := by rw [← Real.sqrt_mul (by norm_num)]; norm_num
    rw [hmul, show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hcoef0 : √3 * (1 / √2) * (1 / √6) = 1 / 2 := by field_simp [h2pos, h6pos]; rw [h26]; ring
  have hcoef1 : (1 / √2) * (1 / √2) = 1 / 2 := by field_simp [h2pos]; rw [hsq2]
  have hu_orth : Orthonormal ℝ u := orthonormal_iff_ite.mpr fun i j ↦ by
    fin_cases i <;> fin_cases j
    · rw [ite_eq_left rfl, inner_fin2]; simp [u]; field_simp [h2pos]; norm_num [hsq2]
    · rw [ite_eq_right (by decide), inner_fin2]; simp [u]
    · rw [ite_eq_right (by decide), inner_fin2]; simp [u]
    · rw [ite_eq_left rfl, inner_fin2]; simp [u]; field_simp [h2pos]; norm_num [hsq2]
  have hv_orth : Orthonormal ℝ v := orthonormal_iff_ite.mpr fun i j ↦ by
    fin_cases i <;> fin_cases j
    · rw [ite_eq_left rfl, inner_fin3]; simp [v]; field_simp [h6pos]; norm_num [hsq6]
    · rw [ite_eq_right (by decide), inner_fin3]; simp [v]
    · rw [ite_eq_right (by decide), inner_fin3]; simp [v]
    · rw [ite_eq_left rfl, inner_fin3]; simp [v]; field_simp [h2pos]; norm_num [hsq2]
  have hσ_pos : ∀ k : Fin 2, 0 < σ k := fun k ↦ by
    fin_cases k <;> simp only [σ] <;> [exact Real.sqrt_pos.mpr (by norm_num); norm_num]
  have hsvd : A.toEuclideanLin =
      ∑ k : Fin 2, σ k • (InnerProductSpace.rankOne ℝ (u k) (v k)).toLinearMap := by
    ext x i
    simp only [Fin.sum_univ_two, LinearMap.add_apply, LinearMap.smul_apply,
      ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]
    fin_cases i
    · have h0 : x.ofLp 0 * 1 + x.ofLp 1 * 0 + x.ofLp 2 * 1 =
          √3 * ((1 / √6 * x.ofLp 0 + 1 / √6 * x.ofLp 1 + 2 / √6 * x.ofLp 2) * (1 / √2)) +
            1 * ((1 / √2 * x.ofLp 0 + -(1 / √2) * x.ofLp 1 + 0 * x.ofLp 2) * (1 / √2)) := by
        calc x.ofLp 0 * 1 + x.ofLp 1 * 0 + x.ofLp 2 * 1 = x.ofLp 0 + x.ofLp 2 := by ring
          _ = (√3 * (1 / √2) * (1 / √6)) * (x.ofLp 0 + x.ofLp 1 + 2 * x.ofLp 2) +
                ((1 / √2) * (1 / √2)) * (x.ofLp 0 - x.ofLp 1) := by rw [hcoef0, hcoef1]; ring
          _ = _ := by ring
      simpa [A, u, v, σ, inner_fin3, Fin.isValue] using h0
    · have h1 : x.ofLp 0 * 0 + x.ofLp 1 * 1 + x.ofLp 2 * 1 =
          √3 * ((1 / √6 * x.ofLp 0 + 1 / √6 * x.ofLp 1 + 2 / √6 * x.ofLp 2) * (1 / √2)) +
            1 * ((1 / √2 * x.ofLp 0 + -(1 / √2) * x.ofLp 1 + 0 * x.ofLp 2) * -(1 / √2)) := by
        calc x.ofLp 0 * 0 + x.ofLp 1 * 1 + x.ofLp 2 * 1 = x.ofLp 1 + x.ofLp 2 := by ring
          _ = (√3 * (1 / √2) * (1 / √6)) * (x.ofLp 0 + x.ofLp 1 + 2 * x.ofLp 2) -
                ((1 / √2) * (1 / √2)) * (x.ofLp 0 - x.ofLp 1) := by rw [hcoef0, hcoef1]; ring
          _ = _ := by ring
      simpa [A, u, v, σ, inner_fin3, Fin.isValue] using h1
  exact ⟨hrank, hAAt_pos, hδ, hh, hh_ker, inner_transpose_ker A (splittingDelta A ν₀) hh_ker,
    hx, twoRegimeSample_eq_stdRto A (by simp [hrank]) b η₀ ν₀,
    indepFun_splittingDelta_splittingNull_gaussian A hrank,
    hasLaw_twoRegimeSample A (by simp [hrank]) b
      (indepFun_prod measurable_id measurable_id) hη₀ hν₀,
    htwo₂.1, htwo₂.2, hu_orth, hv_orth, hσ_pos, hsvd,
    splittingDelta_eq_sum_reduced_svd hu_orth hv_orth hσ_pos hsvd ν₀,
    transpose_splittingDelta_eq_sum_reduced_svd hu_orth hv_orth hσ_pos hsvd ν₀,
    transpose_inv_adjoint_splittingDelta_eq_sum_reduced_svd hu_orth hv_orth hσ_pos hsvd ν₀⟩

end Witness

end Papers.arxiv_2502_05703

end
