module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Seung Roh, Joo-Young Kim, Jin-Duk Park,
   Won-Yong Shin, "Training-free Adjustable Polynomial Graph Filtering for Ultra-fast Multimodal
   Recommendation", arXiv:2503.04406 (v1), https://arxiv.org/abs/2503.04406. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_04406.GraphFiltering
public import Papers.arxiv_2503_04406.SimilarityGraphs

import PaperLib.Analysis.Matrix.RayleighBound
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Spectral-Span Shifted Polynomial Graph Filters

This module formalizes Section 4.2.3 and Theorem 1 of `arXiv:2503.04406v1` ("Training-free
Adjustable Polynomial Graph Filtering for Ultra-fast Multimodal Recommendation" by Roh, Kim, Park,
and Shin) under standard Lean axioms.

## Main Contents
1. **Extremal eigenvalues and shifted graph Laplacian**: `minEigenvalue`, `maxEigenvalue`,
   `spectralSpan`, and `shiftedLaplacian` (`λ_max • 1 - P`) for a real Hermitian similarity matrix
   `P` on a nonempty finite index type `ι`, together with Rayleigh/spectral enclosure in
   `[0, spectralSpan hP]` and positivity of `spectralSpan hP` whenever `P` is not a scalar matrix.
2. **Polynomial graph filter and frequency response**: `polyFilterBasisTerm`, `polyFilterMatrix`,
   `polyBasisResponse`, and `polyFilterResponse`, proved equivalent to `graphFilter` and `cfc` on
   `shiftedLaplacian hP`, together with spectral mapping and eigenvector action.
3. **Monotonicity, boundedness, and weighted spectral bounds**: antitone `[0, spectralSpan hP]`
   enclosure for each polynomial basis response and convex/nonnegative sub-unit combinations, the
   general `∑ |a_k| * spectralSpan hP` spectral bound, and an explicit counterexample showing that
   boundedness in `[0, spectralSpan hP]` fails when the coefficients `a_k` do not sum to at most
   `1`.
-/

public section

namespace Papers.arxiv_2503_04406

open Matrix
open scoped BigOperators InnerProductSpace

/-! ### 1. Extremal Eigenvalues and Shifted Graph Laplacian -/

section ExtremalEigenvaluesAndShiftedLaplacian

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {P : Matrix ι ι ℝ} (hP : P.IsHermitian)

/-- Minimum eigenvalue `λ_min` of a real Hermitian matrix `P` on a nonempty finite index type. -/
noncomputable def minEigenvalue : ℝ :=
  hP.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩

/-- Definitional expansion of `minEigenvalue`. -/
theorem minEigenvalue_def :
    minEigenvalue hP =
      hP.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  rfl

/-- Maximum eigenvalue `λ_max` of a real Hermitian matrix `P` on a nonempty finite index type. -/
noncomputable def maxEigenvalue : ℝ :=
  hP.eigenvalues₀ ⟨0, Fintype.card_pos⟩

/-- Definitional expansion of `maxEigenvalue`. -/
theorem maxEigenvalue_def :
    maxEigenvalue hP = hP.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  rfl

/-- Spectral span `λ_max - λ_min` of a real Hermitian matrix `P`. -/
noncomputable def spectralSpan : ℝ :=
  maxEigenvalue hP - minEigenvalue hP

/-- Definitional expansion of `spectralSpan`. -/
theorem spectralSpan_def :
    spectralSpan hP = maxEigenvalue hP - minEigenvalue hP := by
  rfl

/-- `minEigenvalue hP` bounds every sorted eigenvalue `hP.eigenvalues₀ k` from below. -/
theorem minEigenvalue_le_eigenvalues₀ (k : Fin (Fintype.card ι)) :
    minEigenvalue hP ≤ hP.eigenvalues₀ k := by
  rw [minEigenvalue_def]
  exact hP.eigenvalues₀_antitone (by rw [Fin.le_def]; dsimp; have := k.isLt; omega)

/-- `maxEigenvalue hP` bounds every sorted eigenvalue `hP.eigenvalues₀ k` from above. -/
theorem eigenvalues₀_le_maxEigenvalue (k : Fin (Fintype.card ι)) :
    hP.eigenvalues₀ k ≤ maxEigenvalue hP := by
  rw [maxEigenvalue_def]
  exact hP.eigenvalues₀_antitone (Fin.zero_le k)

/-- `minEigenvalue hP` bounds every indexed eigenvalue `hP.eigenvalues i` from below. -/
theorem minEigenvalue_le_eigenvalues (i : ι) :
    minEigenvalue hP ≤ hP.eigenvalues i :=
  minEigenvalue_le_eigenvalues₀ hP
    ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))).symm i)

/-- `maxEigenvalue hP` bounds every indexed eigenvalue `hP.eigenvalues i` from above. -/
theorem eigenvalues_le_maxEigenvalue (i : ι) :
    hP.eigenvalues i ≤ maxEigenvalue hP :=
  eigenvalues₀_le_maxEigenvalue hP
    ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))).symm i)

/-- `minEigenvalue hP` is the least element of the real spectrum `spectrum ℝ P`. -/
theorem isLeast_spectrum_minEigenvalue :
    IsLeast (spectrum ℝ P) (minEigenvalue hP) := by
  refine ⟨?_, ?_⟩
  · let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
    let k : Fin (Fintype.card ι) := ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    have heq : minEigenvalue hP = hP.eigenvalues (e k) := by
      rw [minEigenvalue_def]
      change hP.eigenvalues₀ k = hP.eigenvalues₀ (e.symm (e k))
      rw [e.symm_apply_apply]
    rw [heq]
    exact hP.eigenvalues_mem_spectrum_real (e k)
  · intro t ht
    rw [hP.spectrum_real_eq_range_eigenvalues] at ht
    obtain ⟨i, rfl⟩ := ht
    exact minEigenvalue_le_eigenvalues hP i

/-- `maxEigenvalue hP` is the greatest element of the real spectrum `spectrum ℝ P`. -/
theorem isGreatest_spectrum_maxEigenvalue :
    IsGreatest (spectrum ℝ P) (maxEigenvalue hP) := by
  refine ⟨?_, ?_⟩
  · let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
    let k : Fin (Fintype.card ι) := ⟨0, Fintype.card_pos⟩
    have heq : maxEigenvalue hP = hP.eigenvalues (e k) := by
      rw [maxEigenvalue_def]
      change hP.eigenvalues₀ k = hP.eigenvalues₀ (e.symm (e k))
      rw [e.symm_apply_apply]
    rw [heq]
    exact hP.eigenvalues_mem_spectrum_real (e k)
  · intro t ht
    rw [hP.spectrum_real_eq_range_eigenvalues] at ht
    obtain ⟨i, rfl⟩ := ht
    exact eigenvalues_le_maxEigenvalue hP i

/-- The minimum eigenvalue of `P` is at most its maximum eigenvalue. -/
theorem minEigenvalue_le_maxEigenvalue :
    minEigenvalue hP ≤ maxEigenvalue hP :=
  eigenvalues₀_le_maxEigenvalue hP ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩

/-- The spectral span `maxEigenvalue hP - minEigenvalue hP` is nonnegative. -/
theorem spectralSpan_nonneg : 0 ≤ spectralSpan hP := by
  rw [spectralSpan_def]
  exact sub_nonneg.mpr (minEigenvalue_le_maxEigenvalue hP)

private theorem eq_smul_one_of_spectralSpan_eq_zero (h0 : spectralSpan hP = 0) :
    P = maxEigenvalue hP • (1 : Matrix ι ι ℝ) := by
  have hmin_eq : minEigenvalue hP = maxEigenvalue hP := by
    rw [spectralSpan_def] at h0
    linarith
  have hspec : ∀ t ∈ spectrum ℝ P, (id : ℝ → ℝ) t = maxEigenvalue hP := by
    intro t ht
    have hlo : minEigenvalue hP ≤ t := (isLeast_spectrum_minEigenvalue hP).2 ht
    have hhi : t ≤ maxEigenvalue hP := (isGreatest_spectrum_maxEigenvalue hP).2 ht
    change t = maxEigenvalue hP
    linarith
  calc
    P = cfc (id : ℝ → ℝ) P := (cfc_id ℝ P hP.isSelfAdjoint).symm
    _ = cfc (fun _ : ℝ ↦ maxEigenvalue hP) P := cfc_congr hspec
    _ = maxEigenvalue hP • (1 : Matrix ι ι ℝ) := by
      rw [cfc_const (maxEigenvalue hP) P hP.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]

/-- If `P` has a nonzero off-diagonal entry, then its spectral span is strictly positive. -/
theorem spectralSpan_pos_of_offDiag_ne_zero {i j : ι} (hij : i ≠ j) (hPij : P i j ≠ 0) :
    0 < spectralSpan hP := by
  refine lt_of_le_of_ne (spectralSpan_nonneg hP) ?_
  intro h0
  have hPeq := eq_smul_one_of_spectralSpan_eq_zero hP h0.symm
  have hzero : P i j = 0 := by
    rw [hPeq, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero]
  exact hPij hzero

/-- If `P` has two distinct diagonal entries, then its spectral span is strictly positive. -/
theorem spectralSpan_pos_of_diag_ne {i j : ι} (hdiag : P i i ≠ P j j) :
    0 < spectralSpan hP := by
  refine lt_of_le_of_ne (spectralSpan_nonneg hP) ?_
  intro h0
  have hPeq := eq_smul_one_of_spectralSpan_eq_zero hP h0.symm
  have hii : P i i = maxEigenvalue hP := by
    simpa using congrArg (fun M : Matrix ι ι ℝ ↦ M i i) hPeq
  have hjj : P j j = maxEigenvalue hP := by
    simpa using congrArg (fun M : Matrix ι ι ℝ ↦ M j j) hPeq
  exact hdiag (hii.trans hjj.symm)

/-- Shifted graph Laplacian `λ_max • 1 - P` associated with a real Hermitian matrix `P`. -/
noncomputable def shiftedLaplacian : Matrix ι ι ℝ :=
  maxEigenvalue hP • (1 : Matrix ι ι ℝ) - P

/-- Definitional expansion of `shiftedLaplacian`. -/
theorem shiftedLaplacian_def :
    shiftedLaplacian hP = maxEigenvalue hP • (1 : Matrix ι ι ℝ) - P := by
  rfl

/-- Entrywise formula for `shiftedLaplacian`. -/
@[simp]
theorem shiftedLaplacian_apply (i j : ι) :
    shiftedLaplacian hP i j = (if i = j then maxEigenvalue hP else 0) - P i j := by
  simp [shiftedLaplacian_def, Matrix.one_apply]

/-- The shifted graph Laplacian `shiftedLaplacian hP` is symmetric. -/
theorem isSymm_shiftedLaplacian : (shiftedLaplacian hP).IsSymm := by
  rw [Matrix.IsSymm, shiftedLaplacian_def, Matrix.transpose_sub, Matrix.transpose_smul,
    Matrix.transpose_one, hP.isSymm]

/-- The shifted graph Laplacian `shiftedLaplacian hP` is Hermitian. -/
theorem isHermitian_shiftedLaplacian : (shiftedLaplacian hP).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_shiftedLaplacian hP

/-- Continuous functional calculus expression `cfc (fun t ↦ maxEigenvalue hP - t) P` for
`shiftedLaplacian hP`. -/
theorem shiftedLaplacian_eq_cfc :
    shiftedLaplacian hP = cfc (fun t ↦ maxEigenvalue hP - t) P := by
  rw [← graphFilter_eq_cfc hP, graphFilter_sub hP, graphFilter_const hP, graphFilter_id' hP,
    shiftedLaplacian_def]

/-- The real spectrum of `shiftedLaplacian hP` is the image of `spectrum ℝ P` under
`t ↦ maxEigenvalue hP - t`. -/
theorem spectrum_shiftedLaplacian :
    spectrum ℝ (shiftedLaplacian hP) = (fun t ↦ maxEigenvalue hP - t) '' spectrum ℝ P := by
  rw [shiftedLaplacian_eq_cfc]
  exact cfc_map_spectrum (ha := hP.isSelfAdjoint) (hf := P.finite_real_spectrum.continuousOn _)

/-- Every element of `spectrum ℝ (shiftedLaplacian hP)` lies in `[0, spectralSpan hP]`. -/
theorem spectrum_shiftedLaplacian_subset_Icc :
    spectrum ℝ (shiftedLaplacian hP) ⊆ Set.Icc 0 (spectralSpan hP) := by
  rw [spectrum_shiftedLaplacian]
  rintro _ ⟨t, ht, rfl⟩
  refine ⟨?_, ?_⟩
  · exact sub_nonneg.mpr ((isGreatest_spectrum_maxEigenvalue hP).2 ht)
  · rw [spectralSpan_def]
    exact sub_le_sub_left ((isLeast_spectrum_minEigenvalue hP).2 ht) _

/-- Every eigenvalue of `shiftedLaplacian hP` lies in `[0, spectralSpan hP]`. -/
theorem eigenvalues_shiftedLaplacian_mem_Icc (i : ι) :
    (isHermitian_shiftedLaplacian hP).eigenvalues i ∈ Set.Icc 0 (spectralSpan hP) :=
  spectrum_shiftedLaplacian_subset_Icc hP
    ((isHermitian_shiftedLaplacian hP).eigenvalues_mem_spectrum_real i)

/-- The shifted graph Laplacian `shiftedLaplacian hP` is positive semidefinite. -/
theorem posSemidef_shiftedLaplacian : (shiftedLaplacian hP).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_shiftedLaplacian hP, fun x ↦ ?_⟩
  let y : EuclideanSpace ℝ ι := WithLp.toLp 2 x
  have hray := hP.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq y
  have hnorm : y.ofLp ⬝ᵥ y.ofLp = ‖y‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  have hquad : ⟪y, P.toEuclideanLin y⟫_ℝ = y.ofLp ⬝ᵥ (P *ᵥ y.ofLp) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    rfl
  rw [star_trivial, shiftedLaplacian_def, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  change 0 ≤ maxEigenvalue hP * (y.ofLp ⬝ᵥ y.ofLp) - y.ofLp ⬝ᵥ (P *ᵥ y.ofLp)
  rw [hnorm, ← hquad, maxEigenvalue_def]
  exact sub_nonneg.mpr hray

/-- Zero belongs to `spectrum ℝ (shiftedLaplacian hP)`. -/
theorem zero_mem_spectrum_shiftedLaplacian :
    (0 : ℝ) ∈ spectrum ℝ (shiftedLaplacian hP) := by
  rw [spectrum_shiftedLaplacian]
  exact ⟨maxEigenvalue hP, (isGreatest_spectrum_maxEigenvalue hP).1, sub_self _⟩

/-- The spectral span `spectralSpan hP` belongs to `spectrum ℝ (shiftedLaplacian hP)`. -/
theorem spectralSpan_mem_spectrum_shiftedLaplacian :
    spectralSpan hP ∈ spectrum ℝ (shiftedLaplacian hP) := by
  rw [spectrum_shiftedLaplacian, spectralSpan_def]
  exact ⟨minEigenvalue hP, (isLeast_spectrum_minEigenvalue hP).1, rfl⟩

/-- Identity rewriting `P - minEigenvalue hP • 1` as `spectralSpan hP • 1 - shiftedLaplacian hP`. -/
theorem sub_minEigenvalue_eq_spectralSpan_sub_shiftedLaplacian :
    P - minEigenvalue hP • (1 : Matrix ι ι ℝ) =
      spectralSpan hP • (1 : Matrix ι ι ℝ) - shiftedLaplacian hP := by
  rw [shiftedLaplacian_def, spectralSpan_def, sub_smul]
  abel

/-- Spectral graph filter realization of `P - minEigenvalue hP • 1` on `shiftedLaplacian hP`. -/
theorem sub_minEigenvalue_eq_graphFilter :
    P - minEigenvalue hP • (1 : Matrix ι ι ℝ) =
      graphFilter (isHermitian_shiftedLaplacian hP) (fun lam ↦ spectralSpan hP - lam) := by
  symm
  rw [graphFilter_sub, graphFilter_const, graphFilter_id',
    ← sub_minEigenvalue_eq_spectralSpan_sub_shiftedLaplacian]

end ExtremalEigenvaluesAndShiftedLaplacian

/-! ### 2. Polynomial Graph Filter Matrix and Frequency Response -/

section PolynomialGraphFilter

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {P : Matrix ι ι ℝ} (hP : P.IsHermitian)

/-- Normalized `k`-th order polynomial graph filter basis matrix
`((spectralSpan hP) ^ (k - 1))⁻¹ • (P - minEigenvalue hP • 1) ^ k`. -/
noncomputable def polyFilterBasisTerm (k : ℕ) : Matrix ι ι ℝ :=
  ((spectralSpan hP) ^ (k - 1))⁻¹ • (P - minEigenvalue hP • (1 : Matrix ι ι ℝ)) ^ k

/-- Definitional expansion of `polyFilterBasisTerm`. -/
theorem polyFilterBasisTerm_def (k : ℕ) :
    polyFilterBasisTerm hP k =
      ((spectralSpan hP) ^ (k - 1))⁻¹ • (P - minEigenvalue hP • (1 : Matrix ι ι ℝ)) ^ k := by
  rfl

/-- Adjustable polynomial graph filter matrix of order `K` with coefficients `a : ℕ → ℝ`. -/
noncomputable def polyFilterMatrix (K : ℕ) (a : ℕ → ℝ) : Matrix ι ι ℝ :=
  ∑ k ∈ Finset.Icc 1 K,
    (a k / (spectralSpan hP) ^ (k - 1)) • (P - minEigenvalue hP • (1 : Matrix ι ι ℝ)) ^ k

/-- Definitional expansion of `polyFilterMatrix`. -/
theorem polyFilterMatrix_def (K : ℕ) (a : ℕ → ℝ) :
    polyFilterMatrix hP K a =
      ∑ k ∈ Finset.Icc 1 K,
        (a k / (spectralSpan hP) ^ (k - 1)) • (P - minEigenvalue hP • (1 : Matrix ι ι ℝ)) ^ k := by
  rfl

/-- Expansion of `polyFilterMatrix` as a weighted sum of `polyFilterBasisTerm`. -/
theorem polyFilterMatrix_eq_sum_basis (K : ℕ) (a : ℕ → ℝ) :
    polyFilterMatrix hP K a = ∑ k ∈ Finset.Icc 1 K, a k • polyFilterBasisTerm hP k := by
  rw [polyFilterMatrix_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [polyFilterBasisTerm_def, smul_smul, div_eq_mul_inv]

/-- Order-`0` polynomial graph filter matrix vanishes. -/
@[simp]
theorem polyFilterMatrix_zero (a : ℕ → ℝ) :
    polyFilterMatrix hP 0 a = 0 := by
  rw [polyFilterMatrix_def]
  simp

/-- Order-`1` polynomial graph filter matrix equals `a 1 • (P - minEigenvalue hP • 1)`. -/
@[simp]
theorem polyFilterMatrix_one (a : ℕ → ℝ) :
    polyFilterMatrix hP 1 a = a 1 • (P - minEigenvalue hP • (1 : Matrix ι ι ℝ)) := by
  rw [polyFilterMatrix_def]
  simp

/-- Scalar frequency response `(lstar - lam) ^ k / lstar ^ (k - 1)` of a normalized `k`-th order
polynomial graph filter term over spectral span `lstar`. -/
noncomputable def polyBasisResponse (lstar : ℝ) (k : ℕ) (lam : ℝ) : ℝ :=
  (lstar - lam) ^ k / lstar ^ (k - 1)

/-- Definitional expansion of `polyBasisResponse`. -/
theorem polyBasisResponse_def (lstar : ℝ) (k : ℕ) (lam : ℝ) :
    polyBasisResponse lstar k lam = (lstar - lam) ^ k / lstar ^ (k - 1) := by
  rfl

/-- Scalar frequency response `∑ k ∈ Finset.Icc 1 K, (a k / lstar ^ (k - 1)) * (lstar - lam) ^ k`
of an order-`K` polynomial graph filter with weights `a`. -/
noncomputable def polyFilterResponse (lstar : ℝ) (K : ℕ) (a : ℕ → ℝ) (lam : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 K, (a k / lstar ^ (k - 1)) * (lstar - lam) ^ k

/-- Definitional expansion of `polyFilterResponse`. -/
theorem polyFilterResponse_def (lstar : ℝ) (K : ℕ) (a : ℕ → ℝ) (lam : ℝ) :
    polyFilterResponse lstar K a lam =
      ∑ k ∈ Finset.Icc 1 K, (a k / lstar ^ (k - 1)) * (lstar - lam) ^ k := by
  rfl

/-- Expansion of `polyFilterResponse` as a weighted sum of `polyBasisResponse`. -/
theorem polyFilterResponse_eq_sum (lstar : ℝ) (K : ℕ) (a : ℕ → ℝ) (lam : ℝ) :
    polyFilterResponse lstar K a lam =
      ∑ k ∈ Finset.Icc 1 K, a k * polyBasisResponse lstar k lam := by
  rw [polyFilterResponse_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [polyBasisResponse_def]
  ring

/-- Spectral graph filter realization of `polyFilterBasisTerm hP k` on `shiftedLaplacian hP` for
`1 ≤ k`, handling both `spectralSpan hP = 0` and `0 < spectralSpan hP`. -/
theorem polyFilterBasisTerm_eq_graphFilter {k : ℕ} (hk : 1 ≤ k) :
    polyFilterBasisTerm hP k =
      graphFilter (isHermitian_shiftedLaplacian hP)
        (polyBasisResponse (spectralSpan hP) k) := by
  rw [polyFilterBasisTerm_def]
  by_cases hzero : spectralSpan hP = 0
  · have hPeq : P = minEigenvalue hP • (1 : Matrix ι ι ℝ) := by
      have hmin : minEigenvalue hP = maxEigenvalue hP := by
        rw [spectralSpan_def] at hzero
        linarith
      rw [hmin]
      exact eq_smul_one_of_spectralSpan_eq_zero hP hzero
    have hPdiff : P - minEigenvalue hP • (1 : Matrix ι ι ℝ) = 0 := sub_eq_zero.mpr hPeq
    rw [hPdiff, zero_pow (by omega), smul_zero]
    symm
    rw [← graphFilter_zero (isHermitian_shiftedLaplacian hP)]
    refine graphFilter_congr (isHermitian_shiftedLaplacian hP) fun t ht ↦ ?_
    have ht_mem := spectrum_shiftedLaplacian_subset_Icc hP ht
    rw [hzero, Set.Icc_self, Set.mem_singleton_iff] at ht_mem
    rw [ht_mem, hzero, polyBasisResponse_def, sub_self, zero_pow (by omega), zero_div]
  · rw [sub_minEigenvalue_eq_graphFilter hP, graphFilter_pow, ← graphFilter_smul]
    refine graphFilter_congr (isHermitian_shiftedLaplacian hP) fun t _ ↦ ?_
    rw [polyBasisResponse_def, inv_mul_eq_div]

/-- Spectral graph filter realization of `polyFilterMatrix hP K a` on `shiftedLaplacian hP`. -/
theorem polyFilterMatrix_eq_graphFilter (K : ℕ) (a : ℕ → ℝ) :
    polyFilterMatrix hP K a =
      graphFilter (isHermitian_shiftedLaplacian hP)
        (polyFilterResponse (spectralSpan hP) K a) := by
  rw [polyFilterMatrix_eq_sum_basis]
  have hterm : ∀ k ∈ Finset.Icc 1 K,
      a k • polyFilterBasisTerm hP k =
        graphFilter (isHermitian_shiftedLaplacian hP)
          (fun lam ↦ a k * polyBasisResponse (spectralSpan hP) k lam) := by
    intro k hk
    rw [polyFilterBasisTerm_eq_graphFilter hP (Finset.mem_Icc.mp hk).1, graphFilter_smul]
  rw [Finset.sum_congr rfl hterm, graphFilter_finset_sum]
  refine graphFilter_congr (isHermitian_shiftedLaplacian hP) fun lam _ ↦ ?_
  rw [polyFilterResponse_eq_sum]

/-- Continuous functional calculus representation of `polyFilterMatrix hP K a` on
`shiftedLaplacian hP`. -/
theorem polyFilterMatrix_eq_cfc (K : ℕ) (a : ℕ → ℝ) :
    polyFilterMatrix hP K a =
      cfc (polyFilterResponse (spectralSpan hP) K a) (shiftedLaplacian hP) := by
  rw [polyFilterMatrix_eq_graphFilter, graphFilter_eq_cfc]

/-- The polynomial graph filter matrix `polyFilterMatrix hP K a` is Hermitian. -/
theorem isHermitian_polyFilterMatrix (K : ℕ) (a : ℕ → ℝ) :
    (polyFilterMatrix hP K a).IsHermitian := by
  rw [polyFilterMatrix_eq_graphFilter]
  exact isHermitian_graphFilter (isHermitian_shiftedLaplacian hP) _

/-- The polynomial graph filter matrix `polyFilterMatrix hP K a` is symmetric. -/
theorem isSymm_polyFilterMatrix (K : ℕ) (a : ℕ → ℝ) :
    (polyFilterMatrix hP K a).IsSymm :=
  (isHermitian_polyFilterMatrix hP K a).isSymm

/-- The real spectrum of `polyFilterMatrix hP K a` is the image of
`spectrum ℝ (shiftedLaplacian hP)` under `polyFilterResponse (spectralSpan hP) K a`. -/
theorem spectrum_polyFilterMatrix (K : ℕ) (a : ℕ → ℝ) :
    spectrum ℝ (polyFilterMatrix hP K a) =
      (polyFilterResponse (spectralSpan hP) K a) '' spectrum ℝ (shiftedLaplacian hP) := by
  rw [polyFilterMatrix_eq_graphFilter, spectrum_graphFilter]

/-- Action of `polyFilterMatrix hP K a` on an orthonormal eigenvector of `shiftedLaplacian hP`. -/
theorem polyFilterMatrix_mulVec_eigenvectorBasis (K : ℕ) (a : ℕ → ℝ) (i : ι) :
    polyFilterMatrix hP K a *ᵥ ⇑((isHermitian_shiftedLaplacian hP).eigenvectorBasis i) =
      polyFilterResponse (spectralSpan hP) K a
          ((isHermitian_shiftedLaplacian hP).eigenvalues i) •
        ⇑((isHermitian_shiftedLaplacian hP).eigenvectorBasis i) := by
  rw [polyFilterMatrix_eq_graphFilter]
  exact graphFilter_mulVec_eigenvectorBasis (isHermitian_shiftedLaplacian hP) _ i

end PolynomialGraphFilter

/-! ### 3. Basis Monotonicity, Boundedness, and Weighted Spectral Bounds -/

section SpectralBoundedness

/-- Value of the normalized basis response `polyBasisResponse` at `0` for `0 < lstar` and
`1 ≤ k`. -/
theorem polyBasisResponse_zero {lstar : ℝ} {k : ℕ} (hl : 0 < lstar) (hk : 1 ≤ k) :
    polyBasisResponse lstar k 0 = lstar := by
  rw [polyBasisResponse_def, sub_zero]
  have hk1 : k = (k - 1) + 1 := by omega
  conv_lhs => rw [hk1, pow_succ]
  exact mul_div_cancel_left₀ _ (pow_ne_zero _ hl.ne')

/-- Value of the normalized basis response `polyBasisResponse` at `lstar` for `1 ≤ k`. -/
theorem polyBasisResponse_self (lstar : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    polyBasisResponse lstar k lstar = 0 := by
  rw [polyBasisResponse_def, sub_self, zero_pow (by omega), zero_div]

/-- For `0 ≤ lstar`, `polyBasisResponse lstar k` is antitone on `[0, lstar]`. -/
theorem polyBasisResponse_antitoneOn {lstar : ℝ} (hl : 0 ≤ lstar) (k : ℕ) :
    AntitoneOn (polyBasisResponse lstar k) (Set.Icc 0 lstar) := by
  intro x _ y hy hxy
  rw [polyBasisResponse_def, polyBasisResponse_def]
  refine div_le_div_of_nonneg_right ?_ (pow_nonneg hl _)
  exact pow_le_pow_left₀ (sub_nonneg.mpr hy.2) (sub_le_sub_left hxy lstar) k

/-- For `0 ≤ lstar` and `1 ≤ k`, `polyBasisResponse lstar k` maps `[0, lstar]` into
`[0, lstar]`. -/
theorem polyBasisResponse_mem_Icc {lstar : ℝ} {k : ℕ} {lam : ℝ}
    (hl : 0 ≤ lstar) (hk : 1 ≤ k) (hlam : lam ∈ Set.Icc 0 lstar) :
    polyBasisResponse lstar k lam ∈ Set.Icc 0 lstar := by
  rcases eq_or_lt_of_le hl with rfl | hl_pos
  · rw [Set.Icc_self, Set.mem_singleton_iff] at hlam
    rw [hlam, polyBasisResponse_self 0 hk]
    exact ⟨le_rfl, le_rfl⟩
  · have hanti := polyBasisResponse_antitoneOn hl k
    refine ⟨?_, ?_⟩
    · calc
        (0 : ℝ) = polyBasisResponse lstar k lstar := (polyBasisResponse_self lstar hk).symm
        _ ≤ polyBasisResponse lstar k lam := hanti hlam ⟨hl, le_rfl⟩ hlam.2
    · calc
        polyBasisResponse lstar k lam ≤ polyBasisResponse lstar k 0 :=
          hanti ⟨le_rfl, hl⟩ hlam hlam.1
        _ = lstar := polyBasisResponse_zero hl_pos hk

/-- For `1 ≤ k`, the real spectrum of the `k`-th order basis filter matrix
`polyFilterBasisTerm hP k` lies in `[0, spectralSpan hP]`. -/
theorem spectrum_polyFilterBasisTerm_subset_Icc {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {P : Matrix ι ι ℝ} (hP : P.IsHermitian) {k : ℕ} (hk : 1 ≤ k) :
    spectrum ℝ (polyFilterBasisTerm hP k) ⊆ Set.Icc 0 (spectralSpan hP) := by
  rw [polyFilterBasisTerm_eq_graphFilter hP hk, spectrum_graphFilter]
  rintro _ ⟨lam, hlam, rfl⟩
  exact polyBasisResponse_mem_Icc (spectralSpan_nonneg hP) hk
    (spectrum_shiftedLaplacian_subset_Icc hP hlam)

/-- A nonnegative linear combination of basis responses is antitone on `[0, lstar]`. -/
theorem polyFilterResponse_antitoneOn_of_nonneg {lstar : ℝ} (hl : 0 ≤ lstar) (K : ℕ)
    {a : ℕ → ℝ} (ha : ∀ k ∈ Finset.Icc 1 K, 0 ≤ a k) :
    AntitoneOn (polyFilterResponse lstar K a) (Set.Icc 0 lstar) := by
  intro x hx y hy hxy
  rw [polyFilterResponse_eq_sum, polyFilterResponse_eq_sum]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  exact mul_le_mul_of_nonneg_left (polyBasisResponse_antitoneOn hl k hx hy hxy) (ha k hk)

/-- A subconvex nonnegative linear combination of basis responses maps `[0, lstar]` into
`[0, lstar]`. -/
theorem polyFilterResponse_mem_Icc_of_nonneg_sum_le_one {lstar : ℝ} (hl : 0 ≤ lstar)
    {K : ℕ} {a : ℕ → ℝ} (ha : ∀ k ∈ Finset.Icc 1 K, 0 ≤ a k)
    (hsum : ∑ k ∈ Finset.Icc 1 K, a k ≤ 1) {lam : ℝ} (hlam : lam ∈ Set.Icc 0 lstar) :
    polyFilterResponse lstar K a lam ∈ Set.Icc 0 lstar := by
  rw [polyFilterResponse_eq_sum]
  refine ⟨?_, ?_⟩
  · refine Finset.sum_nonneg fun k hk ↦ mul_nonneg (ha k hk) ?_
    exact (polyBasisResponse_mem_Icc hl (Finset.mem_Icc.mp hk).1 hlam).1
  · calc
      ∑ k ∈ Finset.Icc 1 K, a k * polyBasisResponse lstar k lam
          ≤ ∑ k ∈ Finset.Icc 1 K, a k * lstar := by
            refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left ?_ (ha k hk)
            exact (polyBasisResponse_mem_Icc hl (Finset.mem_Icc.mp hk).1 hlam).2
      _ = (∑ k ∈ Finset.Icc 1 K, a k) * lstar := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * lstar := mul_le_mul_of_nonneg_right hsum hl
      _ = lstar := one_mul lstar

/-- When the filter coefficients are nonnegative and sum to at most `1`, the real spectrum of
`polyFilterMatrix hP K a` is contained in `[0, spectralSpan hP]`. -/
theorem spectrum_polyFilterMatrix_subset_Icc_of_nonneg_sum_le_one
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {P : Matrix ι ι ℝ} (hP : P.IsHermitian)
    {K : ℕ} {a : ℕ → ℝ} (ha : ∀ k ∈ Finset.Icc 1 K, 0 ≤ a k)
    (hsum : ∑ k ∈ Finset.Icc 1 K, a k ≤ 1) :
    spectrum ℝ (polyFilterMatrix hP K a) ⊆ Set.Icc 0 (spectralSpan hP) := by
  rw [spectrum_polyFilterMatrix]
  rintro _ ⟨lam, hlam, rfl⟩
  exact polyFilterResponse_mem_Icc_of_nonneg_sum_le_one (spectralSpan_nonneg hP) ha hsum
    (spectrum_shiftedLaplacian_subset_Icc hP hlam)

/-- General magnitude bound for `polyFilterResponse` on `[0, lstar]`. -/
theorem abs_polyFilterResponse_le {lstar : ℝ} (hl : 0 ≤ lstar) (K : ℕ) (a : ℕ → ℝ)
    {lam : ℝ} (hlam : lam ∈ Set.Icc 0 lstar) :
    |polyFilterResponse lstar K a lam| ≤ (∑ k ∈ Finset.Icc 1 K, |a k|) * lstar := by
  rw [polyFilterResponse_eq_sum]
  calc
    |∑ k ∈ Finset.Icc 1 K, a k * polyBasisResponse lstar k lam|
        ≤ ∑ k ∈ Finset.Icc 1 K, |a k * polyBasisResponse lstar k lam| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k ∈ Finset.Icc 1 K, |a k| * |polyBasisResponse lstar k lam| := by
        refine Finset.sum_congr rfl fun k _ ↦ abs_mul _ _
    _ ≤ ∑ k ∈ Finset.Icc 1 K, |a k| * lstar := by
        refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have hmem := polyBasisResponse_mem_Icc hl (Finset.mem_Icc.mp hk).1 hlam
        rw [abs_of_nonneg hmem.1]
        exact hmem.2
    _ = (∑ k ∈ Finset.Icc 1 K, |a k|) * lstar := (Finset.sum_mul _ _ _).symm

/-- For arbitrary weights `a`, every spectral value `μ` of `polyFilterMatrix hP K a` satisfies
`|μ| ≤ (∑ k ∈ Finset.Icc 1 K, |a k|) * spectralSpan hP`. -/
theorem spectrum_polyFilterMatrix_abs_le
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {P : Matrix ι ι ℝ} (hP : P.IsHermitian)
    (K : ℕ) (a : ℕ → ℝ) :
    ∀ μ ∈ spectrum ℝ (polyFilterMatrix hP K a),
      |μ| ≤ (∑ k ∈ Finset.Icc 1 K, |a k|) * spectralSpan hP := by
  rw [spectrum_polyFilterMatrix]
  rintro _ ⟨lam, hlam, rfl⟩
  exact abs_polyFilterResponse_le (spectralSpan_nonneg hP) K a
    (spectrum_shiftedLaplacian_subset_Icc hP hlam)

/-- Explicit counterexample showing that when the coefficients `a` are nonnegative with sum
exceeding `1`, the spectrum of `polyFilterMatrix hP K a` need not stay bounded by
`spectralSpan hP`. -/
theorem polyFilterMatrix_spectral_bound_counterexample :
    let P := interactionGraph escapeRatingMatrix (1 / 2) 1
    let hP : P.IsHermitian := isHermitian_interactionGraph escapeRatingMatrix (1 / 2) 1
    let a : ℕ → ℝ := fun k ↦
      if k = 1 then (7 / 10 : ℝ) else if k = 2 then 9 / 5 else if k = 3 then 3 / 2 else 0
    0 < spectralSpan hP ∧
      ∃ μ ∈ spectrum ℝ (polyFilterMatrix hP 3 a), spectralSpan hP < μ := by
  intro P hP a
  have hP01_pos : 0 < P 0 1 := by
    change 0 < interactionGraph escapeRatingMatrix (1 / 2) 1 0 1
    rw [interactionGraph_one, interactionRawGraph_apply, Fin.sum_univ_two]
    have h00 : escapeRatingMatrix 0 0 = 1 := by rw [escapeRatingMatrix_apply]; rfl
    have h01 : escapeRatingMatrix 0 1 = 1 := by rw [escapeRatingMatrix_apply]; rfl
    have h10 : escapeRatingMatrix 1 0 = 1 := by rw [escapeRatingMatrix_apply]; rfl
    have h11 : escapeRatingMatrix 1 1 = 0 := by rw [escapeRatingMatrix_apply]; rfl
    have hterm1 : asymNorm escapeRatingMatrix (1 / 2) 1 1 = 0 := by
      rw [asymNorm_apply, h11, mul_zero, zero_mul]
    have hterm0 : 0 < asymNorm escapeRatingMatrix (1 / 2) 0 0 *
        asymNorm escapeRatingMatrix (1 / 2) 0 1 := by
      rw [asymNorm_apply, asymNorm_apply]
      have hrow0 : rowDegree escapeRatingMatrix 0 = 2 := by
        rw [rowDegree_apply, Fin.sum_univ_two, h00, h01]
        norm_num
      have hcol0 : colDegree escapeRatingMatrix 0 = 2 := by
        rw [colDegree_apply, Fin.sum_univ_two, h00, h10]
        norm_num
      have hcol1 : colDegree escapeRatingMatrix 1 = 1 := by
        rw [colDegree_apply, Fin.sum_univ_two, h01, h11, add_zero]
      rw [hrow0, hcol0, hcol1, h00, h01]
      positivity
    rw [hterm1, mul_zero, add_zero]
    exact hterm0
  have hspan_pos : 0 < spectralSpan hP :=
    spectralSpan_pos_of_offDiag_ne_zero hP (by decide : (0 : Fin 2) ≠ 1) hP01_pos.ne'
  refine ⟨hspan_pos, polyFilterResponse (spectralSpan hP) 3 a 0, ?_, ?_⟩
  · rw [spectrum_polyFilterMatrix]
    exact ⟨0, zero_mem_spectrum_shiftedLaplacian hP, rfl⟩
  · have hresp : polyFilterResponse (spectralSpan hP) 3 a 0 = 4 * spectralSpan hP := by
      rw [polyFilterResponse_eq_sum]
      have hIcc : (Finset.Icc 1 3 : Finset ℕ) = {1, 2, 3} := by decide
      rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      rw [polyBasisResponse_zero hspan_pos (by decide : 1 ≤ 1),
        polyBasisResponse_zero hspan_pos (by decide : 1 ≤ 2),
        polyBasisResponse_zero hspan_pos (by decide : 1 ≤ 3)]
      dsimp only [a]
      norm_num
      ring
    rw [hresp]
    linarith

end SpectralBoundedness

end Papers.arxiv_2503_04406

end
