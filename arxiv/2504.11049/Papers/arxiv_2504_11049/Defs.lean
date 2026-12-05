module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vittorio Giovannetti, Seth Lloyd, Lorenzo
   Maccone, "A quantum algorithm for estimating the determinant", arXiv:2504.11049,
   https://arxiv.org/abs/2504.11049. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Core Spectral Definitions and Rescaling for Quantum Log-Determinant Estimation

This module formalizes the spectral definitions, sparsity and entrywise-norm bounds, condition
number, and rescaling properties from Appendix A (`\label{notation}`, `main.tex:361-390`) and
the main text (`main.tex:63-80, 113-118, 225-250`) of Vittorio Giovannetti, Seth Lloyd, and
Lorenzo Maccone, *"A quantum algorithm for estimating the determinant"* (`arXiv:2504.11049`).

## Main definitions

- `Papers.arxiv_2504_11049.IsSparse`: row- and column-sparsity bound (`≤ s` nonzero entries).
- `Papers.arxiv_2504_11049.maxEntryNorm`: entrywise maximum modulus `‖A‖ₘ = max_{i,j} ‖A i j‖`.
- `Papers.arxiv_2504_11049.spectralSum`, `spectralMean`, `spectralVariance`, `spectralStdDev`:
  spectral sum `F = ∑ j, f (λ j)`, mean `μ_f`, variance `Δ_f^2`, and standard deviation `Δ_f`.
- `Papers.arxiv_2504_11049.logDet`, `logSpecMean`, `logSpecVar`, `logSpecStdDev`:
  specializations to `f = Real.log`, corresponding to `α`, `μ`, `Δ^2`, and `Δ`.
- `Papers.arxiv_2504_11049.maxEigenvalue`, `minEigenvalue`, `conditionNumber`,
  `HasRescaledSpectrum`, `rescaleMatrix`: extremal eigenvalues, condition number `K(A)`,
  rescaled spectrum `[1 / (2 * κ), 1 / 2]`, and the rescaled matrix `(1 / (2 * λ_max)) • A`.

## Main results

- `det_eq_ofReal_prod_eigenvalues`, `re_det_eq_prod_eigenvalues`, `log_re_det_eq_logDet`:
  determinant product identity `det A = ∏ j, λ j` and `log (Re (det A)) = ∑ j, log (λ j)` for
  every positive definite matrix `A`.
- `HasRescaledSpectrum.posDef`, `HasRescaledSpectrum.conditionNumber_le`: rescaled spectral bounds
  imply positive definiteness and `K(A) ≤ κ`.
- `maxEntryNorm_le_of_abs_eigenvalues_le`, `HasRescaledSpectrum.maxEntryNorm_le_half`:
  entrywise modulus bound `‖A‖ₘ ≤ 1 / 2` for rescaled positive Hermitian matrices.
- `abs_eigenvalue_le_sparsity_mul_maxEntryNorm`: Gershgorin bound `|λ_j| ≤ s * ‖A‖ₘ` for
  `s`-sparse Hermitian matrices.
- `hasRescaledSpectrum_rescaleMatrix`, `logDet_eq_logDet_rescaleMatrix_add`: exact spectral
  rescaling into `[1 / (2 * κ), 1 / 2]` and log-determinant shift identity.
-/

public section

namespace Papers.arxiv_2504_11049

open scoped BigOperators Matrix ComplexOrder

section SparsityAndEntryNorm

variable {ι 𝕜 : Type*}

/-- A matrix `A` is `s`-sparse if every row and every column contains at most `s` nonzero entries
(`main.tex:78-80, 363`). -/
def IsSparse [Zero 𝕜] (s : ℕ) (A : Matrix ι ι 𝕜) : Prop :=
  (∀ i : ι, Nat.card {j : ι // A i j ≠ 0} ≤ s) ∧
  (∀ j : ι, Nat.card {i : ι // A i j ≠ 0} ≤ s)

/-- Equivalence between `IsSparse` and `Finset.filter` cardinalities on finite index types. -/
theorem isSparse_iff_card_filter [Fintype ι] [Zero 𝕜] [DecidableEq 𝕜]
    {s : ℕ} {A : Matrix ι ι 𝕜} :
    IsSparse s A ↔
      (∀ i : ι, (Finset.univ.filter fun j : ι ↦ A i j ≠ 0).card ≤ s) ∧
      (∀ j : ι, (Finset.univ.filter fun i : ι ↦ A i j ≠ 0).card ≤ s) := by
  unfold IsSparse
  have hrow (i : ι) :
      Nat.card {j : ι // A i j ≠ 0} = (Finset.univ.filter fun j : ι ↦ A i j ≠ 0).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hcol (j : ι) :
      Nat.card {i : ι // A i j ≠ 0} = (Finset.univ.filter fun i : ι ↦ A i j ≠ 0).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [hrow, hcol]

/-- For Hermitian matrices, row-sparsity alone is equivalent to `IsSparse`. -/
theorem isSparse_of_isHermitian_of_row [NonUnitalNonAssocSemiring 𝕜] [StarRing 𝕜]
    {s : ℕ} {A : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) (hrow : ∀ i : ι, Nat.card {j : ι // A i j ≠ 0} ≤ s) :
    IsSparse s A := by
  refine ⟨hrow, fun j ↦ ?_⟩
  have heq : {i : ι // A i j ≠ 0} ≃ {i : ι // A j i ≠ 0} :=
    { toFun := fun ⟨i, hi⟩ ↦ ⟨i, by
        have hji : A j i = star (A i j) := by
          have := congrFun (congrFun hA j) i
          simpa [Matrix.conjTranspose_apply] using this.symm
        rw [hji]
        exact star_ne_zero.mpr hi⟩
      invFun := fun ⟨i, hi⟩ ↦ ⟨i, by
        have hji : A j i = star (A i j) := by
          have := congrFun (congrFun hA j) i
          simpa [Matrix.conjTranspose_apply] using this.symm
        rw [hji] at hi
        exact star_ne_zero.mp hi⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Nat.card_congr heq]
  exact hrow j

/-- Entrywise maximum modulus `‖A‖ₘ := max_{i, j} ‖A i j‖` of a nonempty finite matrix
(`main.tex:115, 446`). -/
noncomputable def maxEntryNorm [Fintype ι] [Nonempty ι] [Norm 𝕜] (A : Matrix ι ι 𝕜) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun p : ι × ι ↦ ‖A p.1 p.2‖

/-- Every entry modulus is bounded by `maxEntryNorm A`. -/
theorem norm_entry_le_maxEntryNorm [Fintype ι] [Nonempty ι] [Norm 𝕜]
    (A : Matrix ι ι 𝕜) (i j : ι) :
    ‖A i j‖ ≤ maxEntryNorm A :=
  Finset.le_sup' (f := fun p : ι × ι ↦ ‖A p.1 p.2‖) (Finset.mem_univ (i, j))

/-- `maxEntryNorm A` is nonnegative for any normed entry type. -/
theorem maxEntryNorm_nonneg [Fintype ι] [Nonempty ι] [SeminormedAddCommGroup 𝕜]
    (A : Matrix ι ι 𝕜) :
    0 ≤ maxEntryNorm A := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact le_trans (norm_nonneg (A i i)) (norm_entry_le_maxEntryNorm A i i)

/-- Characterization of upper bounds on `maxEntryNorm A`. -/
theorem maxEntryNorm_le_iff [Fintype ι] [Nonempty ι] [Norm 𝕜]
    {A : Matrix ι ι 𝕜} {M : ℝ} :
    maxEntryNorm A ≤ M ↔ ∀ i j : ι, ‖A i j‖ ≤ M := by
  unfold maxEntryNorm
  rw [Finset.sup'_le_iff]
  constructor
  · intro h i j
    exact h (i, j) (Finset.mem_univ _)
  · intro h p _
    exact h p.1 p.2

/-- Entrywise bound for a Hermitian matrix whose eigenvalues satisfy `|λ_j| ≤ B`:
every entry satisfies `‖A i j‖ ≤ B`, hence `maxEntryNorm A ≤ B`. -/
theorem maxEntryNorm_le_of_abs_eigenvalues_le [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [RCLike 𝕜] {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) {B : ℝ} (hB : 0 ≤ B)
    (heig : ∀ k : ι, |hA.eigenvalues k| ≤ B) :
    maxEntryNorm A ≤ B := by
  rw [maxEntryNorm_le_iff]
  intro i j
  let U : Matrix ι ι 𝕜 := (hA.eigenvectorUnitary : Matrix ι ι 𝕜)
  have hspec : A i j = ∑ k : ι, U i k * (RCLike.ofReal (hA.eigenvalues k) : 𝕜) * star (U j k) := by
    have hst := hA.spectral_theorem
    have hmul : A = U * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) * Uᴴ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hst
    conv_lhs => rw [hmul]
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Function.comp_apply]
  have hnorm_sum :
      ‖A i j‖ ≤ ∑ k : ι, B * (‖U i k‖ * ‖U j k‖) := by
    rw [hspec]
    calc ‖∑ k : ι, U i k * (RCLike.ofReal (hA.eigenvalues k) : 𝕜) * star (U j k)‖
        ≤ ∑ k : ι, ‖U i k * (RCLike.ofReal (hA.eigenvalues k) : 𝕜) * star (U j k)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k : ι, B * (‖U i k‖ * ‖U j k‖) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [norm_mul, norm_mul, RCLike.norm_ofReal, norm_star]
          have hnn : 0 ≤ ‖U i k‖ * ‖U j k‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
          have h1 : ‖U i k‖ * |hA.eigenvalues k| * ‖U j k‖ =
              |hA.eigenvalues k| * (‖U i k‖ * ‖U j k‖) := by ring
          rw [h1]
          exact mul_le_mul_of_nonneg_right (heig k) hnn
  have hrow_norm (r : ι) : ∑ k : ι, ‖U r k‖ ^ 2 = 1 := by
    have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.property
    have hdiag : (U * Uᴴ) r r = (1 : Matrix ι ι 𝕜) r r := congrFun (congrFun hUU r) r
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hdiag
    have hre := congrArg RCLike.re hdiag
    simp only [map_sum, RCLike.one_re] at hre
    rw [← hre]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hmul : U r k * star (U r k) = RCLike.ofReal (‖U r k‖ ^ 2) := by
      rw [mul_comm, RCLike.star_def, RCLike.conj_mul]
      norm_cast
    rw [hmul, RCLike.ofReal_re]
  have hcs : ∑ k : ι, ‖U i k‖ * ‖U j k‖ ≤ 1 := by
    have hsq : (∑ k : ι, ‖U i k‖ * ‖U j k‖) ^ 2 ≤
        (∑ k : ι, ‖U i k‖ ^ 2) * (∑ k : ι, ‖U j k‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k ↦ ‖U i k‖) (fun k ↦ ‖U j k‖)
    rw [hrow_norm i, hrow_norm j, mul_one] at hsq
    have hnn : 0 ≤ ∑ k : ι, ‖U i k‖ * ‖U j k‖ :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
    nlinarith
  calc ‖A i j‖ ≤ ∑ k : ι, B * (‖U i k‖ * ‖U j k‖) := hnorm_sum
    _ = B * ∑ k : ι, ‖U i k‖ * ‖U j k‖ := (Finset.mul_sum _ _ _).symm
    _ ≤ B * 1 := mul_le_mul_of_nonneg_left hcs hB
    _ = B := mul_one B

/-- Gershgorin / sparsity spectral bound: every eigenvalue of an `s`-sparse Hermitian matrix `A`
satisfies `|λ_k| ≤ s * maxEntryNorm A`. -/
theorem abs_eigenvalue_le_sparsity_mul_maxEntryNorm [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [RCLike 𝕜] {s : ℕ} {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) (hs : IsSparse s A) (k : ι) :
    |hA.eigenvalues k| ≤ (s : ℝ) * maxEntryNorm A := by
  classical
  let v : ι → 𝕜 := ⇑(hA.eigenvectorBasis k)
  have hv_ne : v ≠ 0 := by
    intro h0
    have hnorm : ‖hA.eigenvectorBasis k‖ = 1 := hA.eigenvectorBasis.orthonormal.1 k
    have hzero : hA.eigenvectorBasis k = 0 := by
      ext i
      exact congrFun h0 i
    rw [hzero, norm_zero] at hnorm
    norm_num at hnorm
  obtain ⟨i₀, _, hi₀_max⟩ :=
    Finset.exists_max_image Finset.univ (fun i : ι ↦ ‖v i‖) Finset.univ_nonempty
  have hvi₀_pos : 0 < ‖v i₀‖ := by
    by_contra hle
    push Not at hle
    apply hv_ne
    ext i
    have hi_le : ‖v i‖ ≤ 0 := le_trans (hi₀_max i (Finset.mem_univ i)) hle
    exact norm_eq_zero.mp (le_antisymm hi_le (norm_nonneg _))
  have heig_vec : A *ᵥ v = (hA.eigenvalues k) • v := hA.mulVec_eigenvectorBasis k
  have hcomp : ∑ j : ι, A i₀ j * v j = (RCLike.ofReal (hA.eigenvalues k) : 𝕜) * v i₀ := by
    have h := congrFun heig_vec i₀
    simpa [Matrix.mulVec, dotProduct, Pi.smul_apply, RCLike.real_smul_eq_coe_mul] using h
  have hsupp : ∑ j : ι, A i₀ j * v j =
      ∑ j ∈ Finset.univ.filter (fun j : ι ↦ A i₀ j ≠ 0), A i₀ j * v j := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
    simp [hj]
  have hnorm_lhs :
      |hA.eigenvalues k| * ‖v i₀‖ ≤ (s : ℝ) * maxEntryNorm A * ‖v i₀‖ := by
    have h1 : |hA.eigenvalues k| * ‖v i₀‖ = ‖∑ j : ι, A i₀ j * v j‖ := by
      rw [hcomp, norm_mul, RCLike.norm_ofReal]
    rw [h1, hsupp]
    calc ‖∑ j ∈ Finset.univ.filter (fun j : ι ↦ A i₀ j ≠ 0), A i₀ j * v j‖
        ≤ ∑ j ∈ Finset.univ.filter (fun j : ι ↦ A i₀ j ≠ 0), ‖A i₀ j * v j‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.univ.filter (fun j : ι ↦ A i₀ j ≠ 0), maxEntryNorm A * ‖v i₀‖ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [norm_mul]
          exact mul_le_mul (norm_entry_le_maxEntryNorm A i₀ j)
            (hi₀_max j (Finset.mem_univ j)) (norm_nonneg _) (maxEntryNorm_nonneg A)
      _ = ((Finset.univ.filter (fun j : ι ↦ A i₀ j ≠ 0)).card : ℝ) *
            (maxEntryNorm A * ‖v i₀‖) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (s : ℝ) * (maxEntryNorm A * ‖v i₀‖) := by
          have hcard : (Finset.univ.filter (fun j : ι ↦ A i₀ j ≠ 0)).card ≤ s :=
            (isSparse_iff_card_filter.mp hs).1 i₀
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard)
            (mul_nonneg (maxEntryNorm_nonneg A) hvi₀_pos.le)
      _ = (s : ℝ) * maxEntryNorm A * ‖v i₀‖ := by ring
  exact le_of_mul_le_mul_right hnorm_lhs hvi₀_pos

end SparsityAndEntryNorm

section SpectralStatistics

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]

/-- General spectral sum `F := ∑_j f(λ_j)` of a Hermitian matrix `A` (`main.tex:37, 92, 225`). -/
noncomputable def spectralSum {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) (f : ℝ → ℝ) : ℝ :=
  ∑ j : ι, f (hA.eigenvalues j)

/-- Expansion of `spectralSum` as a sum over eigenvalues. -/
theorem spectralSum_eq_sum {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    spectralSum hA f = ∑ j : ι, f (hA.eigenvalues j) := by
  rfl

/-- Spectral arithmetic mean `μ_f := (1 / n) ∑_j f(λ_j)` (`main.tex:247`). -/
noncomputable def spectralMean {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) (f : ℝ → ℝ) : ℝ :=
  spectralSum hA f / (Fintype.card ι : ℝ)

/-- Spectral variance `Δ_f^2 := (1 / n) ∑_j (f(λ_j) - μ_f)^2` (`main.tex:248`). -/
noncomputable def spectralVariance {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) (f : ℝ → ℝ) : ℝ :=
  (∑ j : ι, (f (hA.eigenvalues j) - spectralMean hA f) ^ 2) / (Fintype.card ι : ℝ)

/-- Expansion of `spectralVariance` as the mean squared deviation from `spectralMean`. -/
theorem spectralVariance_eq_sum_div {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    spectralVariance hA f =
      (∑ j : ι, (f (hA.eigenvalues j) - spectralMean hA f) ^ 2) / (Fintype.card ι : ℝ) := by
  rfl

/-- Spectral standard deviation `Δ_f := √(Δ_f^2)`. -/
noncomputable def spectralStdDev {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) (f : ℝ → ℝ) : ℝ :=
  Real.sqrt (spectralVariance hA f)

/-- Relation `Δ_f = √(Δ_f^2)`. -/
theorem spectralStdDev_eq_sqrt {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    spectralStdDev hA f = Real.sqrt (spectralVariance hA f) := by
  rfl

/-- Log-determinant spectral sum `α := ∑_j log λ_j` (`main.tex:70, 366`). -/
noncomputable def logDet {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) : ℝ :=
  spectralSum hA Real.log

/-- Specialization identity `logDet hA = spectralSum hA Real.log`. -/
theorem logDet_eq_spectralSum {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) :
    logDet hA = spectralSum hA Real.log := by
  rfl

/-- Mean of the log-spectrum `μ := (1 / n) ∑_j log λ_j = α / n` (Eq. `\label{MU}`,
`main.tex:178, 371`). -/
noncomputable def logSpecMean {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) : ℝ :=
  spectralMean hA Real.log

/-- Specialization identity `logSpecMean hA = spectralMean hA Real.log`. -/
theorem logSpecMean_eq_spectralMean {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) :
    logSpecMean hA = spectralMean hA Real.log := by
  rfl

/-- Variance of the log-spectrum `Δ^2 := (1 / n) ∑_j (log λ_j - μ)^2` (Eq. `\label{DELTA2}`,
`main.tex:180, 372`). -/
noncomputable def logSpecVar {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) : ℝ :=
  spectralVariance hA Real.log

/-- Specialization identity `logSpecVar hA = spectralVariance hA Real.log`. -/
theorem logSpecVar_eq_spectralVariance {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) :
    logSpecVar hA = spectralVariance hA Real.log := by
  rfl

/-- Standard deviation of the log-spectrum `Δ := √(Δ^2)` (`main.tex:180, 388`). -/
noncomputable def logSpecStdDev {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) : ℝ :=
  spectralStdDev hA Real.log

/-- Specialization identity `logSpecStdDev hA = spectralStdDev hA Real.log`. -/
theorem logSpecStdDev_eq_spectralStdDev {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) :
    logSpecStdDev hA = spectralStdDev hA Real.log := by
  rfl

/-- Relation `Δ = √(Δ^2)` for the log-spectrum. -/
theorem logSpecStdDev_eq_sqrt {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) :
    logSpecStdDev hA = Real.sqrt (logSpecVar hA) := by
  rfl

/-- Relation `μ_f = F / n`. -/
theorem spectralMean_eq_spectralSum_div {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    spectralMean hA f = spectralSum hA f / (Fintype.card ι : ℝ) := by
  rfl

/-- Relation `F = n * μ_f` for nonempty `ι`. -/
theorem spectralSum_eq_card_mul_spectralMean [Nonempty ι] {A : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) (f : ℝ → ℝ) :
    spectralSum hA f = (Fintype.card ι : ℝ) * spectralMean hA f := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold spectralMean
  field_simp [hcard]

/-- Relation `μ = α / n` (Eq. `\label{MU}`, `main.tex:371`). -/
theorem logSpecMean_eq_logDet_div {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) :
    logSpecMean hA = logDet hA / (Fintype.card ι : ℝ) := by
  rfl

/-- Relation `α = n * μ` for nonempty `ι`. -/
theorem logDet_eq_card_mul_logSpecMean [Nonempty ι] {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) :
    logDet hA = (Fintype.card ι : ℝ) * logSpecMean hA :=
  spectralSum_eq_card_mul_spectralMean hA Real.log

/-- Nonnegativity of `spectralVariance`. -/
theorem spectralVariance_nonneg {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    0 ≤ spectralVariance hA f :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

/-- Nonnegativity of `logSpecVar`. -/
theorem logSpecVar_nonneg {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) :
    0 ≤ logSpecVar hA :=
  spectralVariance_nonneg hA Real.log

/-- Nonnegativity of `spectralStdDev`. -/
theorem spectralStdDev_nonneg {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    0 ≤ spectralStdDev hA f :=
  Real.sqrt_nonneg _

/-- Nonnegativity of `logSpecStdDev`. -/
theorem logSpecStdDev_nonneg {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) :
    0 ≤ logSpecStdDev hA :=
  Real.sqrt_nonneg _

/-- `(spectralStdDev hA f) ^ 2 = spectralVariance hA f`. -/
theorem sq_spectralStdDev {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    spectralStdDev hA f ^ 2 = spectralVariance hA f :=
  Real.sq_sqrt (spectralVariance_nonneg hA f)

/-- `(logSpecStdDev hA) ^ 2 = logSpecVar hA`. -/
theorem sq_logSpecStdDev {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) :
    logSpecStdDev hA ^ 2 = logSpecVar hA :=
  sq_spectralStdDev hA Real.log

/-- Standard algebraic variance identity `Δ_f^2 = (1 / n) ∑_j f(λ_j)^2 - μ_f^2`. -/
theorem spectralVariance_eq_mean_sq_sub_sq_mean [Nonempty ι] {A : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) (f : ℝ → ℝ) :
    spectralVariance hA f =
      (∑ j : ι, f (hA.eigenvalues j) ^ 2) / (Fintype.card ι : ℝ) - spectralMean hA f ^ 2 := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold spectralVariance
  have hexp : ∑ j : ι, (f (hA.eigenvalues j) - spectralMean hA f) ^ 2 =
      (∑ j : ι, f (hA.eigenvalues j) ^ 2) -
        2 * spectralMean hA f * (∑ j : ι, f (hA.eigenvalues j)) +
        (Fintype.card ι : ℝ) * spectralMean hA f ^ 2 := by
    calc ∑ j : ι, (f (hA.eigenvalues j) - spectralMean hA f) ^ 2
        = ∑ j : ι, (f (hA.eigenvalues j) ^ 2 - 2 * spectralMean hA f * f (hA.eigenvalues j) +
            spectralMean hA f ^ 2) := by
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (∑ j : ι, f (hA.eigenvalues j) ^ 2) -
            (∑ j : ι, 2 * spectralMean hA f * f (hA.eigenvalues j)) +
            (∑ _j : ι, spectralMean hA f ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = (∑ j : ι, f (hA.eigenvalues j) ^ 2) -
            2 * spectralMean hA f * (∑ j : ι, f (hA.eigenvalues j)) +
            (Fintype.card ι : ℝ) * spectralMean hA f ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hexp]
  have hsum : ∑ j : ι, f (hA.eigenvalues j) = (Fintype.card ι : ℝ) * spectralMean hA f :=
    spectralSum_eq_card_mul_spectralMean hA f
  rw [hsum]
  field_simp [hcard]
  ring

/-- The determinant of a Hermitian matrix is the real embedding of the product of its
eigenvalues. -/
theorem det_eq_ofReal_prod_eigenvalues {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) :
    A.det = (RCLike.ofReal (∏ j : ι, hA.eigenvalues j) : 𝕜) := by
  rw [hA.det_eq_prod_eigenvalues, ← map_prod]

/-- The real part of the determinant of a Hermitian matrix equals the product of its
eigenvalues. -/
theorem re_det_eq_prod_eigenvalues {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) :
    RCLike.re A.det = ∏ j : ι, hA.eigenvalues j := by
  rw [det_eq_ofReal_prod_eigenvalues hA, RCLike.ofReal_re]

/-- For a positive definite matrix `A`, `RCLike.re A.det > 0`. -/
theorem re_det_pos_of_posDef {A : Matrix ι ι 𝕜} (hA : A.PosDef) :
    0 < RCLike.re A.det := by
  rw [re_det_eq_prod_eigenvalues hA.isHermitian]
  exact Finset.prod_pos fun j _ ↦ hA.eigenvalues_pos j

/-- Log-determinant identity `log(det A) = ∑_j log λ_j` for positive definite matrices
(`main.tex:70, 366`). -/
theorem log_re_det_eq_logDet {A : Matrix ι ι 𝕜} (hA : A.PosDef) :
    Real.log (RCLike.re A.det) = logDet hA.isHermitian := by
  rw [re_det_eq_prod_eigenvalues hA.isHermitian,
    Real.log_prod fun j _ ↦ (hA.eigenvalues_pos j).ne']
  rfl

/-- Real-matrix specialization: `Real.log A.det = logDet hA.isHermitian` for real positive
definite matrices. -/
theorem log_det_eq_logDet_real {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    Real.log A.det = logDet hA.isHermitian := by
  simpa using log_re_det_eq_logDet (𝕜 := ℝ) hA

end SpectralStatistics

section ConditionNumberAndRescaling

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]

/-- Largest eigenvalue `max_j λ_j` of a nonempty Hermitian matrix (`main.tex:382`). -/
noncomputable def maxEigenvalue [Nonempty ι] {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty hA.eigenvalues

/-- Smallest eigenvalue `min_j λ_j` of a nonempty Hermitian matrix (`main.tex:382`). -/
noncomputable def minEigenvalue [Nonempty ι] {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty hA.eigenvalues

/-- Condition number `K(A) := (max_j λ_j) / (min_j λ_j)` of a nonempty positive Hermitian matrix
(Eq. `\label{KAPPA}`, `main.tex:382`). -/
noncomputable def conditionNumber [Nonempty ι] {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) : ℝ :=
  maxEigenvalue hA / minEigenvalue hA

/-- Standing spectral rescaling condition (Eqs. `\label{SPE}`–`\label{defLAMBDA}`,
`main.tex:68-69, 375-379`): `κ ≥ 1` and `1 / (2 * κ) ≤ λ_j ≤ 1 / 2` for every eigenvalue `λ_j`. -/
structure HasRescaledSpectrum {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) (κ : ℝ) : Prop where
  /-- Condition-number upper bound satisfies `κ ≥ 1`. -/
  one_le_kappa : 1 ≤ κ
  /-- Every eigenvalue lies in `[1 / (2 * κ), 1 / 2]`. -/
  eigenvalues_mem_Icc : ∀ j : ι, 1 / (2 * κ) ≤ hA.eigenvalues j ∧ hA.eigenvalues j ≤ 1 / 2

/-- Every eigenvalue is bounded above by `maxEigenvalue`. -/
theorem eigenvalue_le_maxEigenvalue [Nonempty ι] {A : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) (j : ι) :
    hA.eigenvalues j ≤ maxEigenvalue hA :=
  Finset.le_sup' hA.eigenvalues (Finset.mem_univ j)

/-- Every eigenvalue is bounded below by `minEigenvalue`. -/
theorem minEigenvalue_le_eigenvalue [Nonempty ι] {A : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) (j : ι) :
    minEigenvalue hA ≤ hA.eigenvalues j :=
  Finset.inf'_le hA.eigenvalues (Finset.mem_univ j)

/-- `maxEigenvalue hA ≤ c` iff every eigenvalue is `≤ c`. -/
theorem maxEigenvalue_le_iff [Nonempty ι] {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) {c : ℝ} :
    maxEigenvalue hA ≤ c ↔ ∀ j : ι, hA.eigenvalues j ≤ c := by
  unfold maxEigenvalue
  simp [Finset.sup'_le_iff]

/-- `c ≤ minEigenvalue hA` iff every eigenvalue is `≥ c`. -/
theorem le_minEigenvalue_iff [Nonempty ι] {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) {c : ℝ} :
    c ≤ minEigenvalue hA ↔ ∀ j : ι, c ≤ hA.eigenvalues j := by
  unfold minEigenvalue
  simp [Finset.le_inf'_iff]

/-- Quotient formula `conditionNumber hA = maxEigenvalue hA / minEigenvalue hA`. -/
theorem conditionNumber_eq_div [Nonempty ι] {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) :
    conditionNumber hA = maxEigenvalue hA / minEigenvalue hA := by
  rfl

/-- `minEigenvalue hA > 0` for positive definite `A`. -/
theorem minEigenvalue_pos [Nonempty ι] {A : Matrix ι ι 𝕜} (hA : A.PosDef) :
    0 < minEigenvalue hA.isHermitian := by
  unfold minEigenvalue
  rw [Finset.lt_inf'_iff]
  exact fun j _ ↦ hA.eigenvalues_pos j

/-- `1 ≤ conditionNumber hA` for positive definite `A`. -/
theorem one_le_conditionNumber [Nonempty ι] {A : Matrix ι ι 𝕜} (hA : A.PosDef) :
    1 ≤ conditionNumber hA.isHermitian := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  have hmin_pos : 0 < minEigenvalue hA.isHermitian := minEigenvalue_pos hA
  have hle : minEigenvalue hA.isHermitian ≤ maxEigenvalue hA.isHermitian :=
    le_trans (minEigenvalue_le_eigenvalue hA.isHermitian j)
      (eigenvalue_le_maxEigenvalue hA.isHermitian j)
  unfold conditionNumber
  rwa [one_le_div hmin_pos]

/-- Rescaled spectral bounds imply strict positive definiteness. -/
theorem HasRescaledSpectrum.posDef {A : Matrix ι ι 𝕜} {hA : A.IsHermitian} {κ : ℝ}
    (h : HasRescaledSpectrum hA κ) :
    A.PosDef := by
  rw [hA.posDef_iff_eigenvalues_pos]
  intro j
  have hκ_pos : 0 < κ := by linarith [h.one_le_kappa]
  exact lt_of_lt_of_le (by positivity) (h.eigenvalues_mem_Icc j).1

/-- Under `HasRescaledSpectrum hA κ`, every eigenvalue is strictly positive. -/
theorem HasRescaledSpectrum.eigenvalues_pos {A : Matrix ι ι 𝕜} {hA : A.IsHermitian} {κ : ℝ}
    (h : HasRescaledSpectrum hA κ) (j : ι) :
    0 < hA.eigenvalues j :=
  h.posDef.eigenvalues_pos j

/-- Under `HasRescaledSpectrum hA κ`, the condition number satisfies `K(A) ≤ κ`
(Eq. `\label{KAPPA}`, `main.tex:382`). -/
theorem HasRescaledSpectrum.conditionNumber_le [Nonempty ι] {A : Matrix ι ι 𝕜}
    {hA : A.IsHermitian} {κ : ℝ} (h : HasRescaledSpectrum hA κ) :
    conditionNumber hA ≤ κ := by
  have hκ_pos : 0 < κ := by linarith [h.one_le_kappa]
  have hmax : maxEigenvalue hA ≤ 1 / 2 :=
    Finset.sup'_le _ _ fun j _ ↦ (h.eigenvalues_mem_Icc j).2
  have hmin : 1 / (2 * κ) ≤ minEigenvalue hA :=
    Finset.le_inf' _ _ fun j _ ↦ (h.eigenvalues_mem_Icc j).1
  have hmin_pos : 0 < minEigenvalue hA := lt_of_lt_of_le (by positivity) hmin
  unfold conditionNumber
  rw [div_le_iff₀ hmin_pos]
  have h1 : (1 / 2 : ℝ) = κ * (1 / (2 * κ)) := by field_simp
  calc maxEigenvalue hA ≤ 1 / 2 := hmax
    _ = κ * (1 / (2 * κ)) := h1
    _ ≤ κ * minEigenvalue hA := mul_le_mul_of_nonneg_left hmin hκ_pos.le

/-- Under `HasRescaledSpectrum hA κ`, the entrywise max norm satisfies `‖A‖ₘ ≤ 1 / 2`
(`main.tex:116-117`). -/
theorem HasRescaledSpectrum.maxEntryNorm_le_half [Nonempty ι] {A : Matrix ι ι 𝕜}
    {hA : A.IsHermitian} {κ : ℝ} (h : HasRescaledSpectrum hA κ) :
    maxEntryNorm A ≤ 1 / 2 := by
  refine maxEntryNorm_le_of_abs_eigenvalues_le hA (by norm_num) fun j ↦ ?_
  rw [abs_of_pos (h.eigenvalues_pos j)]
  exact (h.eigenvalues_mem_Icc j).2

omit [Fintype ι] [DecidableEq ι] in
/-- Rescaled matrix `Ã := (1 / (2 * λ_max)) • A` mapping `[λ_min, λ_max]` into
`[1 / (2 * κ), 1 / 2]` (`main.tex:68-69, 373-379`). -/
noncomputable def rescaleMatrix (lmax : ℝ) (A : Matrix ι ι 𝕜) : Matrix ι ι 𝕜 :=
  (RCLike.ofReal (1 / (2 * lmax)) : 𝕜) • A

omit [Fintype ι] [DecidableEq ι] in
/-- `rescaleMatrix lmax A` is Hermitian whenever `A` is Hermitian. -/
theorem isHermitian_rescaleMatrix {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) (lmax : ℝ) :
    (rescaleMatrix lmax A).IsHermitian := by
  unfold rescaleMatrix Matrix.IsHermitian
  rw [Matrix.conjTranspose_smul, RCLike.star_def, RCLike.conj_ofReal, hA.eq]

/-- Rescaling a positive definite matrix with eigenvalues in `[lmin, lmax]` and `κ ≥ lmax / lmin`
places all eigenvalues of `rescaleMatrix lmax A` in `[1 / (2 * κ), 1 / 2]`
(`main.tex:68-69, 373-383`). -/
theorem hasRescaledSpectrum_rescaleMatrix {A : Matrix ι ι 𝕜} (hA : A.IsHermitian)
    {lmin lmax κ : ℝ} (hlmin : 0 < lmin) (hle : lmin ≤ lmax) (hκ : lmax / lmin ≤ κ)
    (hspec : ∀ j : ι, lmin ≤ hA.eigenvalues j ∧ hA.eigenvalues j ≤ lmax) :
    HasRescaledSpectrum (isHermitian_rescaleMatrix hA lmax) κ := by
  have hlmax : 0 < lmax := lt_of_lt_of_le hlmin hle
  have hκ_ge : 1 ≤ κ := le_trans ((one_le_div hlmin).mpr hle) hκ
  refine ⟨hκ_ge, fun j ↦ ?_⟩
  let B := rescaleMatrix lmax A
  have hB : B.IsHermitian := isHermitian_rescaleMatrix hA lmax
  let c : ℝ := 1 / (2 * lmax)
  have hc_pos : 0 < c := by positivity
  -- Use the Rayleigh quotient of eigenvector `v` of `B` to sandwich `hB.eigenvalues j`.
  let v : ι → 𝕜 := ⇑(hB.eigenvectorBasis j)
  have hv_norm : ∑ i : ι, ‖v i‖ ^ 2 = 1 := by
    have h1 : ‖hB.eigenvectorBasis j‖ = 1 := hB.eigenvectorBasis.orthonormal.1 j
    have h2 : ‖hB.eigenvectorBasis j‖ ^ 2 = ∑ i : ι, ‖v i‖ ^ 2 :=
      EuclideanSpace.norm_sq_eq (hB.eigenvectorBasis j)
    rw [h1, one_pow] at h2
    exact h2.symm
  have hrayleigh : hB.eigenvalues j = c * RCLike.re (star v ⬝ᵥ (A *ᵥ v)) := by
    have heq := hB.eigenvalues_eq j
    have hBv : B *ᵥ v = (RCLike.ofReal c : 𝕜) • (A *ᵥ v) := by
      simp [B, rescaleMatrix, c, Matrix.smul_mulVec]
    rw [heq, hBv, dotProduct_smul, smul_eq_mul, RCLike.mul_re, RCLike.ofReal_re,
      RCLike.ofReal_im, zero_mul, sub_zero]
  -- Express `RCLike.re (star v ⬝ᵥ (A *ᵥ v))` in the eigenbasis of `A`.
  let U : Matrix ι ι 𝕜 := (hA.eigenvectorUnitary : Matrix ι ι 𝕜)
  let w : ι → 𝕜 := Uᴴ *ᵥ v
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.property
  have hw_norm : ∑ k : ι, ‖w k‖ ^ 2 = 1 := by
    have hdot : star w ⬝ᵥ w = star v ⬝ᵥ v := by
      dsimp only [w]
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
        Matrix.conjTranspose_conjTranspose, hUU, Matrix.vecMul_one]
    have hre := congrArg RCLike.re hdot
    have hsum_norm (u : ι → 𝕜) : RCLike.re (star u ⬝ᵥ u) = ∑ k : ι, ‖u k‖ ^ 2 := by
      simp only [dotProduct, Pi.star_apply, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [RCLike.star_def, RCLike.conj_mul]
      norm_cast
    rw [hsum_norm w, hsum_norm v, hv_norm] at hre
    exact hre
  have hquad : RCLike.re (star v ⬝ᵥ (A *ᵥ v)) = ∑ k : ι, hA.eigenvalues k * ‖w k‖ ^ 2 := by
    have hst : A = U * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) * Uᴴ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
        hA.spectral_theorem
    have hdot : star v ⬝ᵥ (A *ᵥ v) =
        star w ⬝ᵥ (Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) *ᵥ w) := by
      conv_lhs => rw [hst]
      dsimp only [w]
      rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.dotProduct_mulVec,
        Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Matrix.dotProduct_mulVec,
        Matrix.vecMul_vecMul]
    rw [hdot]
    simp only [dotProduct, Matrix.mulVec_diagonal, Function.comp_apply, Pi.star_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcomm : star (w k) * ((RCLike.ofReal (hA.eigenvalues k) : 𝕜) * w k) =
        (RCLike.ofReal (hA.eigenvalues k) : 𝕜) * (star (w k) * w k) := by ring
    rw [hcomm, RCLike.star_def, RCLike.conj_mul]
    norm_cast
  have hquad_ge : lmin ≤ RCLike.re (star v ⬝ᵥ (A *ᵥ v)) := by
    rw [hquad]
    calc lmin = lmin * ∑ k : ι, ‖w k‖ ^ 2 := by rw [hw_norm, mul_one]
      _ = ∑ k : ι, lmin * ‖w k‖ ^ 2 := Finset.mul_sum _ _ _
      _ ≤ ∑ k : ι, hA.eigenvalues k * ‖w k‖ ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hspec k).1 (sq_nonneg _)
  have hquad_le : RCLike.re (star v ⬝ᵥ (A *ᵥ v)) ≤ lmax := by
    rw [hquad]
    calc ∑ k : ι, hA.eigenvalues k * ‖w k‖ ^ 2
        ≤ ∑ k : ι, lmax * ‖w k‖ ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hspec k).2 (sq_nonneg _)
      _ = lmax * ∑ k : ι, ‖w k‖ ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = lmax := by rw [hw_norm, mul_one]
  rw [hrayleigh]
  constructor
  · have h1 : 1 / (2 * κ) ≤ c * lmin := by
      have hκ_pos : 0 < κ := by linarith
      have hdiv : lmin / lmax ≥ 1 / κ := by
        rw [ge_iff_le, div_le_div_iff₀ hκ_pos hlmax]
        have := (div_le_iff₀ hlmin).mp hκ
        linarith
      have hcl : c * lmin = (lmin / lmax) / 2 := by simp [c]; ring
      rw [hcl]
      have : 1 / (2 * κ) = (1 / κ) / 2 := by ring
      rw [this]
      linarith
    exact le_trans h1 (mul_le_mul_of_nonneg_left hquad_ge hc_pos.le)
  · have h2 : c * lmax = 1 / 2 := by simp [c]; field_simp
    calc c * RCLike.re (star v ⬝ᵥ (A *ᵥ v)) ≤ c * lmax :=
          mul_le_mul_of_nonneg_left hquad_le hc_pos.le
      _ = 1 / 2 := h2

/-- Exact log-determinant shift under rescaling:
`logDet A = logDet (rescaleMatrix lmax A) + n * log (2 * lmax)` (`main.tex:68-70`). -/
theorem logDet_eq_logDet_rescaleMatrix_add {A : Matrix ι ι 𝕜} (hA : A.PosDef)
    {lmax : ℝ} (hlmax : 0 < lmax) :
    logDet hA.isHermitian =
      logDet (isHermitian_rescaleMatrix hA.isHermitian lmax) +
        (Fintype.card ι : ℝ) * Real.log (2 * lmax) := by
  let c : ℝ := 1 / (2 * lmax)
  have hc_pos : 0 < c := by positivity
  have hB_pos : (rescaleMatrix lmax A).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨isHermitian_rescaleMatrix hA.isHermitian lmax, fun x hx ↦ ?_⟩
    have hA_dot := (Matrix.posDef_iff_dotProduct_mulVec.mp hA).2 hx
    have hval : star x ⬝ᵥ (rescaleMatrix lmax A *ᵥ x) =
        (RCLike.ofReal c : 𝕜) * (star x ⬝ᵥ (A *ᵥ x)) := by
      simp [rescaleMatrix, c, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [hval]
    have hre_pos : 0 < RCLike.re (star x ⬝ᵥ (A *ᵥ x)) := by
      simpa using (RCLike.lt_iff_re_im.mp hA_dot).1
    have him_zero : RCLike.im (star x ⬝ᵥ (A *ᵥ x)) = 0 := by
      simpa using (RCLike.lt_iff_re_im.mp hA_dot).2.symm
    rw [RCLike.lt_iff_re_im]
    refine ⟨?_, ?_⟩
    · rw [RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im, zero_mul, sub_zero, map_zero]
      exact mul_pos hc_pos hre_pos
    · rw [RCLike.mul_im, RCLike.ofReal_re, RCLike.ofReal_im, zero_mul, him_zero, mul_zero,
        add_zero, map_zero]
  rw [← log_re_det_eq_logDet hA, ← log_re_det_eq_logDet hB_pos]
  have hdet : RCLike.re (rescaleMatrix lmax A).det =
      c ^ Fintype.card ι * RCLike.re A.det := by
    unfold rescaleMatrix
    rw [Matrix.det_smul, ← map_pow, RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im,
      zero_mul, sub_zero]
  rw [hdet, Real.log_mul (pow_pos hc_pos _).ne' (re_det_pos_of_posDef hA).ne',
    Real.log_pow, show c = (2 * lmax)⁻¹ by simp [c], Real.log_inv]
  ring

end ConditionNumberAndRescaling

end Papers.arxiv_2504_11049

end
