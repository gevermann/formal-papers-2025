module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin K. Edmondson, "Quantum Resource
   Complementarity in Finite-Dimensional Systems", arXiv:2506.11741 (v1),
   https://arxiv.org/abs/2506.11741. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_11741.States

import TauCeti.Analysis.Matrix.Spectrum

/-!
# Pure-State Schmidt Entropy, Purification Duality, and Mutual Information Tradeoff

This module formalizes bipartite Schmidt marginal entropy equality, tripartite pure-state
purification entropy dualities, canonical density-matrix purifications, the Araki–Lieb triangle
inequality, the pure-state quantum mutual information identity `I(A : B) + I(A : C) = 2 S(ρ_A)`,
and canonical Bell, GHZ, and W state entropic evaluations from Justin K. Edmondson's *Quantum
Resource Complementarity in Finite-Dimensional Systems* (`arXiv:2506.11741v1`) under standard Lean
axioms.

## Main declarations

- **Spectral and Gram-matrix entropy invariance**: `vonNeumannEntropy_transpose_of_isHermitian`,
  `vonNeumannEntropy_mul_conjTranspose_eq`, `vonNeumannEntropy_partialTraceLeft_ketVec`,
  `vonNeumannEntropy_partialTraceRight_ketVec_le_min_log_card`, `quantumMutualInfo_ketVec`, and
  `quantumMutualInfo_ketVec_le_two_mul_log_card`.
- **Tripartite pure-state purification entropies and mutual information tradeoff**:
  `vonNeumannEntropy_marginalAB_eq_marginalC`, `vonNeumannEntropy_marginalAC_eq_marginalB`,
  `vonNeumannEntropy_marginalA_eq_marginalBC`,
  `quantumMutualInfo_marginalAB_add_marginalAC_ketVec`,
  `quantumMutualInfo_marginalAB_add_marginalAC_ketVec_le`,
  `quantumMutualInfo_marginalAB_add_marginalAC_ketVec_le_two_mul_log_card`, and
  `quantumMutualInfo_eq_zero_of_vonNeumannEntropy_marginalA_eq_zero`.
- **Canonical purification and Araki–Lieb triangle inequality**:
  `exists_ketVec_purification_of_isDensityMatrix` and
  `abs_vonNeumannEntropy_partialTraceRight_sub_partialTraceLeft_le`.
- **Canonical Bell, GHZ, and W state benchmarks**: `quantumMutualInfo_bellState`,
  `marginalB_ghzState`, `marginalC_ghzState`, `vonNeumannEntropy_marginalA_ghzState`,
  `vonNeumannEntropy_marginalAB_ghzState`, `vonNeumannEntropy_marginalAC_ghzState`,
  `vonNeumannEntropy_marginalBC_ghzState`, `quantumMutualInfo_marginalAB_ghzState`,
  `quantumMutualInfo_marginalAC_ghzState`, `quantumMutualInfo_ghzState`,
  `vonNeumannEntropy_marginalA_wState`, and `quantumMutualInfo_wState`.

## Source correspondence

Corresponds to `QRC_Finite_Dimensional_Case.tex`:
- Section 3 (`\label{S3}`, purification identity `S(ρ_A) = S(ρ_BC)` and pure-state mutual
  information bound `I(A : B) + I(A : C) ≤ 2 S(ρ_A)`):
  `vonNeumannEntropy_partialTraceLeft_ketVec`, `vonNeumannEntropy_marginalA_eq_marginalBC`,
  `quantumMutualInfo_marginalAB_add_marginalAC_ketVec`,
  `quantumMutualInfo_marginalAB_add_marginalAC_ketVec_le`, and
  `quantumMutualInfo_eq_zero_of_vonNeumannEntropy_marginalA_eq_zero`.
- Appendix A:
  `exists_ketVec_purification_of_isDensityMatrix`,
  `abs_vonNeumannEntropy_partialTraceRight_sub_partialTraceLeft_le`,
  `quantumMutualInfo_bellState`, `quantumMutualInfo_ghzState`, and `quantumMutualInfo_wState`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ComplexOrder InnerProductSpace Kronecker Matrix

namespace Papers.arxiv_2506_11741

/-! ### Section 1: Transpose and Gram-Matrix Entropy Symmetry and Bipartite Schmidt Equality -/

section BipartiteSchmidtEntropy

private lemma partialTraceRight_ketVec_eq {m n : Type*} [Fintype n] (φ : m × n → ℂ) :
    (ketVec φ).partialTraceRight =
      (Matrix.of fun i j ↦ φ (i, j)) * (Matrix.of fun i j ↦ φ (i, j))ᴴ := by
  ext i₁ i₂
  simp [Matrix.partialTraceRight_apply, Matrix.mul_apply]

private lemma partialTraceLeft_ketVec_eq {m n : Type*} [Fintype m] (φ : m × n → ℂ) :
    (ketVec φ).partialTraceLeft =
      ((Matrix.of fun i j ↦ φ (i, j))ᴴ * Matrix.of fun i j ↦ φ (i, j))ᵀ := by
  ext j₁ j₂
  simp [Matrix.partialTraceLeft_apply, Matrix.mul_apply, mul_comm]

/-- Transpose invariance of von Neumann entropy for Hermitian complex matrices. -/
theorem vonNeumannEntropy_transpose_of_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    Aᵀ.vonNeumannEntropy = A.vonNeumannEntropy := by
  let U : Matrix n n ℂ := hA.eigenvectorUnitary
  let D : Matrix n n ℂ := Matrix.diagonal fun i ↦ (hA.eigenvalues i : ℂ)
  have hUU : Uᴴ * U = 1 := by
    simpa only [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hspec : A = U * D * Uᴴ := by
    simpa only [U, D, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using hA.spectral_theorem
  let W : Matrix n n ℂ := Uᴴᵀ
  have hWH : Wᴴ = Uᵀ := by
    ext i j
    simp [W]
  have hWW : Wᴴ * W = 1 := by
    rw [hWH, ← Matrix.transpose_mul, hUU, Matrix.transpose_one]
  have hspecT : Aᵀ = W * D * Wᴴ := by
    rw [hspec, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose, hWH,
      Matrix.mul_assoc]
  rw [hspecT, Matrix.vonNeumannEntropy_conj_of_conjTranspose_mul_self hWW, hspec,
    Matrix.vonNeumannEntropy_conj_of_conjTranspose_mul_self hUU]

/-- Singular-value symmetry of von Neumann entropy: for any rectangular complex matrix `M`, the
positive semidefinite Gram matrices `M * Mᴴ` and `Mᴴ * M` have equal von Neumann entropies. -/
theorem vonNeumannEntropy_mul_conjTranspose_eq {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (M : Matrix m n ℂ) :
    (M * Mᴴ).vonNeumannEntropy = (Mᴴ * M).vonNeumannEntropy := by
  let hL : (M * Mᴴ).IsHermitian := Matrix.isHermitian_mul_conjTranspose_self M
  let hR : (Mᴴ * M).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self M
  rw [hL.vonNeumannEntropy_eq_sum_negMulLog, hR.vonNeumannEntropy_eq_sum_negMulLog]
  rcases le_total (Fintype.card m) (Fintype.card n) with hle | hle
  · rw [hR.sum_comp_eigenvalues_of_charpoly_eq_X_pow_mul hL
      (Matrix.charpoly_mul_comm_of_le Mᴴ M hle) Real.negMulLog]
    simp [Real.negMulLog_zero]
  · rw [hL.sum_comp_eigenvalues_of_charpoly_eq_X_pow_mul hR
      (Matrix.charpoly_mul_comm_of_le M Mᴴ hle) Real.negMulLog]
    simp [Real.negMulLog_zero]

/-- **Bipartite Schmidt Marginal Entropy Equality**: for any bipartite vector `φ : m × n → ℂ`
(without requiring unit norm), the left and right partial traces of `ketVec φ = |φ⟩⟨φ|` have equal
von Neumann entropies. -/
theorem vonNeumannEntropy_partialTraceLeft_ketVec {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (φ : m × n → ℂ) :
    (ketVec φ).partialTraceLeft.vonNeumannEntropy =
      (ketVec φ).partialTraceRight.vonNeumannEntropy := by
  let M : Matrix m n ℂ := Matrix.of fun i j ↦ φ (i, j)
  rw [partialTraceLeft_ketVec_eq φ, partialTraceRight_ketVec_eq φ,
    vonNeumannEntropy_transpose_of_isHermitian (Matrix.isHermitian_conjTranspose_mul_self M),
    vonNeumannEntropy_mul_conjTranspose_eq M]

/-- For a unit-norm bipartite vector `φ : m × n → ℂ`, the reduced von Neumann entropy of either
marginal is bounded above by `min (log |m|) (log |n|)`. -/
theorem vonNeumannEntropy_partialTraceRight_ketVec_le_min_log_card {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] {φ : m × n → ℂ}
    (hφ : ∑ x : m × n, ‖φ x‖ ^ 2 = 1) :
    (ketVec φ).partialTraceRight.vonNeumannEntropy ≤
      min (Real.log (Fintype.card m)) (Real.log (Fintype.card n)) := by
  classical
  have hdm : (ketVec φ).IsDensityMatrix := isDensityMatrix_ketVec hφ
  refine le_min (IsDensityMatrix.partialTraceRight hdm).vonNeumannEntropy_le_log_card ?_
  rw [← vonNeumannEntropy_partialTraceLeft_ketVec φ]
  exact (IsDensityMatrix.partialTraceLeft hdm).vonNeumannEntropy_le_log_card

/-- For any unit-norm bipartite vector `φ : dA × dB → ℂ`, the quantum mutual information of the
pure state `ketVec φ` equals twice its reduced marginal entropy `2 S(ρ_A)`. -/
theorem quantumMutualInfo_ketVec {dA dB : Type*} [Fintype dA] [DecidableEq dA]
    [Fintype dB] [DecidableEq dB] {φ : dA × dB → ℂ} (hφ : ∑ x : dA × dB, ‖φ x‖ ^ 2 = 1) :
    quantumMutualInfo (ketVec φ) = 2 * (ketVec φ).partialTraceRight.vonNeumannEntropy := by
  rw [quantumMutualInfo_def, vonNeumannEntropy_partialTraceLeft_ketVec,
    vonNeumannEntropy_ketVec hφ]
  ring

/-- For any unit-norm bipartite vector `φ : dA × dB → ℂ`, the quantum mutual information of
`ketVec φ` is bounded above by `2 log |dA|`. -/
theorem quantumMutualInfo_ketVec_le_two_mul_log_card {dA dB : Type*}
    [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB] {φ : dA × dB → ℂ}
    (hφ : ∑ x : dA × dB, ‖φ x‖ ^ 2 = 1) :
    quantumMutualInfo (ketVec φ) ≤ 2 * Real.log (Fintype.card dA) := by
  rw [quantumMutualInfo_ketVec hφ]
  gcongr
  exact
    (IsDensityMatrix.partialTraceRight (isDensityMatrix_ketVec hφ)).vonNeumannEntropy_le_log_card

end BipartiteSchmidtEntropy

/-! ### Section 2: Tripartite Pure-State Purification Entropies and Mutual Information Identity -/

section TripartiteMutualInfo

private lemma submatrix_ketVec {α β : Type*} (e : α → β) (ψ : β → ℂ) :
    (ketVec ψ).submatrix e e = ketVec (ψ ∘ e) := by
  ext i j
  simp [ketVec_apply]

private lemma partialTraceLeft_submatrix_swapBCequiv {dA dB dC : Type*} [Fintype dA] [Fintype dC]
    (ρ : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ) :
    (ρ.submatrix (swapBCequiv dA dB dC).symm (swapBCequiv dA dB dC).symm).partialTraceLeft =
      marginalB ρ := by
  ext b₁ b₂
  rw [Matrix.partialTraceLeft_apply, marginalB_apply, Fintype.sum_prod_type]
  rfl

private lemma partialTraceRight_submatrix_prodAssoc {dA dB dC : Type*} [Fintype dB] [Fintype dC]
    (ρ : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ) :
    (ρ.submatrix (Equiv.prodAssoc dA dB dC).symm
      (Equiv.prodAssoc dA dB dC).symm).partialTraceRight = marginalA ρ := by
  ext a₁ a₂
  rw [Matrix.partialTraceRight_apply, marginalA_apply, Fintype.sum_prod_type]
  rfl

/-- For any tripartite vector `ψ : (dA × dB) × dC → ℂ`, the bipartite marginal
`marginalAB (ketVec ψ)` and its complementary marginal `marginalC (ketVec ψ)` have equal von
Neumann entropies. -/
theorem vonNeumannEntropy_marginalAB_eq_marginalC {dA dB dC : Type*}
    [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
    [Fintype dC] [DecidableEq dC] (ψ : (dA × dB) × dC → ℂ) :
    (marginalAB (ketVec ψ)).vonNeumannEntropy = (marginalC (ketVec ψ)).vonNeumannEntropy := by
  rw [marginalAB_def, marginalC_def]
  exact (vonNeumannEntropy_partialTraceLeft_ketVec ψ).symm

/-- For any tripartite vector `ψ : (dA × dB) × dC → ℂ`, the bipartite marginal
`marginalAC (ketVec ψ)` and its complementary marginal `marginalB (ketVec ψ)` have equal von
Neumann entropies. -/
theorem vonNeumannEntropy_marginalAC_eq_marginalB {dA dB dC : Type*}
    [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
    [Fintype dC] [DecidableEq dC] (ψ : (dA × dB) × dC → ℂ) :
    (marginalAC (ketVec ψ)).vonNeumannEntropy = (marginalB (ketVec ψ)).vonNeumannEntropy := by
  rw [marginalAC_def, ← partialTraceLeft_submatrix_swapBCequiv (ketVec ψ), submatrix_ketVec]
  exact (vonNeumannEntropy_partialTraceLeft_ketVec (ψ ∘ (swapBCequiv dA dB dC).symm)).symm

/-- **Purification Entropy Equality (`S(ρ_A) = S(ρ_BC)`)**: for any tripartite vector
`ψ : (dA × dB) × dC → ℂ`, the single-system marginal `marginalA (ketVec ψ)` and its purifying
complementary marginal `marginalBC (ketVec ψ)` have equal von Neumann entropies. -/
theorem vonNeumannEntropy_marginalA_eq_marginalBC {dA dB dC : Type*}
    [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
    [Fintype dC] [DecidableEq dC] (ψ : (dA × dB) × dC → ℂ) :
    (marginalA (ketVec ψ)).vonNeumannEntropy = (marginalBC (ketVec ψ)).vonNeumannEntropy := by
  rw [marginalBC_def, ← partialTraceRight_submatrix_prodAssoc (ketVec ψ), submatrix_ketVec]
  exact (vonNeumannEntropy_partialTraceLeft_ketVec (ψ ∘ (Equiv.prodAssoc dA dB dC).symm)).symm

/-- **Tripartite Pure-State Mutual Information Identity**: for any tripartite vector
`ψ : (dA × dB) × dC → ℂ`, the sum of the bipartite quantum mutual informations `I(A : B)` and
`I(A : C)` equals `2 S(ρ_A)`. -/
theorem quantumMutualInfo_marginalAB_add_marginalAC_ketVec {dA dB dC : Type*}
    [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
    [Fintype dC] [DecidableEq dC] (ψ : (dA × dB) × dC → ℂ) :
    quantumMutualInfo (marginalAB (ketVec ψ)) + quantumMutualInfo (marginalAC (ketVec ψ)) =
      2 * (marginalA (ketVec ψ)).vonNeumannEntropy := by
  rw [quantumMutualInfo_def, quantumMutualInfo_def, ← marginalA_def, ← marginalB_def,
    partialTraceRight_marginalAC, partialTraceLeft_marginalAC,
    vonNeumannEntropy_marginalAB_eq_marginalC, vonNeumannEntropy_marginalAC_eq_marginalB]
  ring

/-- **Tripartite Pure-State Mutual Information Bound**: for any tripartite vector
`ψ : (dA × dB) × dC → ℂ`, the bipartite quantum mutual informations satisfy
`I(A : B) + I(A : C) ≤ 2 S(ρ_A)`. -/
theorem quantumMutualInfo_marginalAB_add_marginalAC_ketVec_le {dA dB dC : Type*}
    [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
    [Fintype dC] [DecidableEq dC] (ψ : (dA × dB) × dC → ℂ) :
    quantumMutualInfo (marginalAB (ketVec ψ)) + quantumMutualInfo (marginalAC (ketVec ψ)) ≤
      2 * (marginalA (ketVec ψ)).vonNeumannEntropy :=
  (quantumMutualInfo_marginalAB_add_marginalAC_ketVec ψ).le

/-- For any unit-norm tripartite vector `ψ : (dA × dB) × dC → ℂ`, the total correlation of
subsystem `A` with `B` and `C` satisfies `I(A : B) + I(A : C) ≤ 2 log |dA|`. -/
theorem quantumMutualInfo_marginalAB_add_marginalAC_ketVec_le_two_mul_log_card
    {dA dB dC : Type*} [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
    [Fintype dC] [DecidableEq dC] {ψ : (dA × dB) × dC → ℂ}
    (hψ : ∑ x : (dA × dB) × dC, ‖ψ x‖ ^ 2 = 1) :
    quantumMutualInfo (marginalAB (ketVec ψ)) + quantumMutualInfo (marginalAC (ketVec ψ)) ≤
      2 * Real.log (Fintype.card dA) := by
  rw [quantumMutualInfo_marginalAB_add_marginalAC_ketVec ψ]
  gcongr
  exact (IsDensityMatrix.marginalA (isDensityMatrix_ketVec hψ)).vonNeumannEntropy_le_log_card

/-- **Entropic Decoupling of Pure Marginals**: if a unit-norm tripartite vector `ψ` has vanishing
marginal entropy `S(ρ_A) = 0`, then both bipartite mutual informations `I(A : B)` and `I(A : C)`
vanish. -/
theorem quantumMutualInfo_eq_zero_of_vonNeumannEntropy_marginalA_eq_zero
    {dA dB dC : Type*} [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
    [Fintype dC] [DecidableEq dC] {ψ : (dA × dB) × dC → ℂ}
    (hψ : ∑ x : (dA × dB) × dC, ‖ψ x‖ ^ 2 = 1)
    (hSA : (marginalA (ketVec ψ)).vonNeumannEntropy = 0) :
    quantumMutualInfo (marginalAB (ketVec ψ)) = 0 ∧
      quantumMutualInfo (marginalAC (ketVec ψ)) = 0 := by
  have hdm : (ketVec ψ).IsDensityMatrix := isDensityMatrix_ketVec hψ
  have hAB : 0 ≤ quantumMutualInfo (marginalAB (ketVec ψ)) :=
    quantumMutualInfo_nonneg (IsDensityMatrix.marginalAB hdm)
  have hAC : 0 ≤ quantumMutualInfo (marginalAC (ketVec ψ)) :=
    quantumMutualInfo_nonneg (IsDensityMatrix.marginalAC hdm)
  have hsum := quantumMutualInfo_marginalAB_add_marginalAC_ketVec ψ
  rw [hSA, mul_zero] at hsum
  exact ⟨by linarith, by linarith⟩

end TripartiteMutualInfo

/-! ### Section 3: Canonical Purification and the Araki–Lieb Triangle Inequality -/

section PurificationAndArakiLieb

/-- **Canonical Spectral Purification**: every finite-dimensional density matrix `ρ` on `m` admits
a unit-norm bipartite vector `ψ : m × m → ℂ` whose right partial trace is `ρ` and whose purifying
left partial trace has von Neumann entropy equal to `S(ρ)`. -/
theorem exists_ketVec_purification_of_isDensityMatrix {m : Type*} [Fintype m] [DecidableEq m]
    {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) :
    ∃ ψ : m × m → ℂ, (∑ x : m × m, ‖ψ x‖ ^ 2 = 1) ∧ (ketVec ψ).partialTraceRight = ρ ∧
      (ketVec ψ).partialTraceLeft.vonNeumannEntropy = ρ.vonNeumannEntropy := by
  have hρH : ρ.IsHermitian := hρ.isHermitian
  let u := hρH.eigenvectorBasis
  let lam := hρH.eigenvalues
  let ψ : m × m → ℂ := fun p ↦ (Real.sqrt (lam p.2) : ℂ) * (u p.2).ofLp p.1
  have hlam_nn : ∀ k : m, 0 ≤ lam k := fun k ↦ hρ.posSemidef.eigenvalues_nonneg k
  have hsum_lam : ∑ k : m, lam k = 1 := by
    have htr : ρ.trace = ∑ k : m, (lam k : ℂ) := by
      conv_lhs => rw [hρH.spectral_theorem]
      rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self,
        Matrix.one_mul, Matrix.trace_diagonal]
      rfl
    have hre := congrArg RCLike.re (hρ.trace.symm.trans htr)
    simpa only [RCLike.one_re, map_sum, RCLike.re_to_complex, Complex.ofReal_re] using hre.symm
  have hψ_norm : ∑ x : m × m, ‖ψ x‖ ^ 2 = 1 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hk : ∀ k : m, (∑ i : m, ‖ψ (i, k)‖ ^ 2) = lam k := fun k ↦ by
      have hu : ∑ i : m, ‖(u k).ofLp i‖ ^ 2 = 1 := by
        rw [← EuclideanSpace.norm_sq_eq (u k), u.orthonormal.norm_eq_one k, one_pow]
      have hterm : ∀ i : m, ‖ψ (i, k)‖ ^ 2 = lam k * ‖(u k).ofLp i‖ ^ 2 := fun i ↦ by
        simp only [ψ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          mul_pow, Real.sq_sqrt (hlam_nn k)]
      simp_rw [hterm, ← Finset.mul_sum, hu, mul_one]
    simp_rw [hk, hsum_lam]
  have hψ_right : (ketVec ψ).partialTraceRight = ρ := by
    ext i j
    rw [Matrix.partialTraceRight_apply, hρH.apply_eq_sum_eigenvalues i j]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hui : (hρH.eigenvectorUnitary : Matrix m m ℂ) i k = (u k).ofLp i := rfl
    have huj : (hρH.eigenvectorUnitary : Matrix m m ℂ) j k = (u k).ofLp j := rfl
    have hsq : ((Real.sqrt (lam k) : ℂ) * (Real.sqrt (lam k) : ℂ)) = (lam k : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hlam_nn k)]
    rw [ketVec_apply, hui, huj]
    simp only [ψ, star_mul', Complex.star_def, Complex.conj_ofReal]
    calc
      (Real.sqrt (lam k) : ℂ) * (u k).ofLp i *
          ((Real.sqrt (lam k) : ℂ) * (starRingEnd ℂ) ((u k).ofLp j))
        = ((Real.sqrt (lam k) : ℂ) * (Real.sqrt (lam k) : ℂ)) * (u k).ofLp i *
            (starRingEnd ℂ) ((u k).ofLp j) := by ring
      _ = (lam k : ℂ) * (u k).ofLp i * (starRingEnd ℂ) ((u k).ofLp j) := by rw [hsq]
  exact ⟨ψ, hψ_norm, hψ_right, (vonNeumannEntropy_partialTraceLeft_ketVec ψ).trans
    (congrArg Matrix.vonNeumannEntropy hψ_right)⟩

/-- **Araki–Lieb Triangle Inequality**: for every bipartite density matrix `ρ` on `dA × dB`,
`|S(ρ_A) - S(ρ_B)| ≤ S(ρ_AB)`. -/
theorem abs_vonNeumannEntropy_partialTraceRight_sub_partialTraceLeft_le {dA dB : Type*}
    [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
    {ρ : Matrix (dA × dB) (dA × dB) ℂ} (hρ : ρ.IsDensityMatrix) :
    |ρ.partialTraceRight.vonNeumannEntropy - ρ.partialTraceLeft.vonNeumannEntropy| ≤
      ρ.vonNeumannEntropy := by
  obtain ⟨ψ, hψ_norm, hψ_right, hψ_left⟩ := exists_ketVec_purification_of_isDensityMatrix hρ
  have hdm : (ketVec ψ).IsDensityMatrix := isDensityMatrix_ketVec hψ_norm
  have hA : marginalA (ketVec ψ) = ρ.partialTraceRight := by
    rw [marginalA_def, marginalAB_def, hψ_right]
  have hB : marginalB (ketVec ψ) = ρ.partialTraceLeft := by
    rw [marginalB_def, marginalAB_def, hψ_right]
  have hC : (marginalC (ketVec ψ)).vonNeumannEntropy = ρ.vonNeumannEntropy := by
    rw [marginalC_def, hψ_left]
  have hBC_dm : (marginalBC (ketVec ψ)).IsDensityMatrix := IsDensityMatrix.marginalBC hdm
  have hAC_dm : (marginalAC (ketVec ψ)).IsDensityMatrix := IsDensityMatrix.marginalAC hdm
  have h1 : ρ.partialTraceRight.vonNeumannEntropy ≤
      ρ.partialTraceLeft.vonNeumannEntropy + ρ.vonNeumannEntropy := by
    have hsub :=
      hBC_dm.posSemidef.vonNeumannEntropy_le_partialTraceRight_add_partialTraceLeft hBC_dm.trace
    rwa [← vonNeumannEntropy_marginalA_eq_marginalBC ψ, partialTraceRight_marginalBC,
      partialTraceLeft_marginalBC, hA, hB, hC] at hsub
  have h2 : ρ.partialTraceLeft.vonNeumannEntropy ≤
      ρ.partialTraceRight.vonNeumannEntropy + ρ.vonNeumannEntropy := by
    have hsub :=
      hAC_dm.posSemidef.vonNeumannEntropy_le_partialTraceRight_add_partialTraceLeft hAC_dm.trace
    rwa [vonNeumannEntropy_marginalAC_eq_marginalB ψ, partialTraceRight_marginalAC,
      partialTraceLeft_marginalAC, hA, hB, hC] at hsub
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

end PurificationAndArakiLieb

/-! ### Section 4: Canonical Bell, GHZ, and W State Entropy and Mutual Information Benchmarks -/

section CanonicalBenchmarks

private lemma inv_sqrt_two_mul_self :
    ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = 2⁻¹ := by
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
    Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), Complex.ofReal_inv, Complex.ofReal_ofNat]

private lemma vonNeumannEntropy_half_smul_one_fin2 :
    ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).vonNeumannEntropy = Real.log 2 := by
  simpa using (Matrix.vonNeumannEntropy_inv_card_smul_one (𝕜 := ℂ) (m := Fin 2))

private lemma vonNeumannEntropy_diagonal_ofReal {n : Type*} [Fintype n] [DecidableEq n]
    (a : n → ℝ) :
    (Matrix.diagonal fun i ↦ (a i : ℂ)).vonNeumannEntropy = ∑ i, Real.negMulLog (a i) := by
  let D : Matrix n n ℂ := Matrix.diagonal fun i ↦ (a i : ℂ)
  have hD : D.IsHermitian := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [D]
    · simp [D, hij, Ne.symm hij]
  have hcfc : cfc Real.negMulLog D = Matrix.diagonal fun i ↦ (Real.negMulLog (a i) : ℂ) := by
    ext i j
    have heig : D.toEuclideanLin (EuclideanSpace.single j (1 : ℂ)) =
        (a j : ℂ) • EuclideanSpace.single j (1 : ℂ) := by
      ext k
      simp only [Matrix.toLpLin_apply, PiLp.smul_apply, smul_eq_mul, D, Matrix.mulVec_diagonal,
        PiLp.single_apply]
      by_cases hkj : k = j
      · subst hkj; simp
      · simp [hkj]
    have h1 := hD.toEuclideanLin_cfc_apply_of_apply_eq_smul Real.negMulLog heig
    have h2 : cfc Real.negMulLog D i j =
        (cfc Real.negMulLog D).toEuclideanLin (EuclideanSpace.single j (1 : ℂ)) i := by
      simp [Matrix.toLpLin_apply, Matrix.mulVec_single]
    rw [h2, h1]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [Matrix.vonNeumannEntropy_def, hcfc, Matrix.trace_diagonal, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ RCLike.ofReal_re _

/-- The maximally entangled two-qubit Bell state `bellState` has quantum mutual information
`2 log 2`. -/
theorem quantumMutualInfo_bellState :
    quantumMutualInfo bellState = 2 * Real.log 2 := by
  have hnorm : ∑ x : Fin 2 × Fin 2, ‖bellKet x‖ ^ 2 = 1 := by
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, bellKet_apply]
    norm_num
  rw [bellState_def, quantumMutualInfo_ketVec hnorm, ← bellState_def, partialTraceRight_bellState,
    vonNeumannEntropy_half_smul_one_fin2]

@[simp]
theorem marginalB_ghzState :
    marginalB ghzState = (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext b₁ b₂
  fin_cases b₁ <;> fin_cases b₂ <;>
    simp [marginalB_apply, ghzState_def, ketVec_apply, ghzKet_apply, inv_sqrt_two_mul_self]

@[simp]
theorem marginalC_ghzState :
    marginalC ghzState = (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext c₁ c₂
  fin_cases c₁ <;> fin_cases c₂ <;>
    simp [marginalC_apply, ghzState_def, ketVec_apply, ghzKet_apply, inv_sqrt_two_mul_self]

/-- Single-qubit `A`-marginal von Neumann entropy of `ghzState`: `S(ρ_A) = log 2`. -/
theorem vonNeumannEntropy_marginalA_ghzState :
    (marginalA ghzState).vonNeumannEntropy = Real.log 2 := by
  rw [marginalA_ghzState, vonNeumannEntropy_half_smul_one_fin2]

/-- Two-qubit `AB`-marginal von Neumann entropy of `ghzState`: `S(ρ_AB) = log 2`. -/
theorem vonNeumannEntropy_marginalAB_ghzState :
    (marginalAB ghzState).vonNeumannEntropy = Real.log 2 := by
  rw [ghzState_def, vonNeumannEntropy_marginalAB_eq_marginalC, ← ghzState_def, marginalC_ghzState,
    vonNeumannEntropy_half_smul_one_fin2]

/-- Two-qubit `AC`-marginal von Neumann entropy of `ghzState`: `S(ρ_AC) = log 2`. -/
theorem vonNeumannEntropy_marginalAC_ghzState :
    (marginalAC ghzState).vonNeumannEntropy = Real.log 2 := by
  rw [ghzState_def, vonNeumannEntropy_marginalAC_eq_marginalB, ← ghzState_def, marginalB_ghzState,
    vonNeumannEntropy_half_smul_one_fin2]

/-- Two-qubit `BC`-marginal von Neumann entropy of `ghzState`: `S(ρ_BC) = log 2`. -/
theorem vonNeumannEntropy_marginalBC_ghzState :
    (marginalBC ghzState).vonNeumannEntropy = Real.log 2 := by
  rw [ghzState_def, ← vonNeumannEntropy_marginalA_eq_marginalBC, ← ghzState_def,
    vonNeumannEntropy_marginalA_ghzState]

/-- Bipartite `AB` quantum mutual information of `ghzState`: `I(A : B) = log 2`. -/
theorem quantumMutualInfo_marginalAB_ghzState :
    quantumMutualInfo (marginalAB ghzState) = Real.log 2 := by
  rw [quantumMutualInfo_def, ← marginalA_def, ← marginalB_def, vonNeumannEntropy_marginalA_ghzState,
    marginalB_ghzState, vonNeumannEntropy_half_smul_one_fin2, vonNeumannEntropy_marginalAB_ghzState]
  ring

/-- Bipartite `AC` quantum mutual information of `ghzState`: `I(A : C) = log 2`. -/
theorem quantumMutualInfo_marginalAC_ghzState :
    quantumMutualInfo (marginalAC ghzState) = Real.log 2 := by
  rw [quantumMutualInfo_def, partialTraceRight_marginalAC, partialTraceLeft_marginalAC,
    vonNeumannEntropy_marginalA_ghzState, marginalC_ghzState, vonNeumannEntropy_half_smul_one_fin2,
    vonNeumannEntropy_marginalAC_ghzState]
  ring

/-- Joint bipartite mutual information of the three-qubit `ghzState`:
`I(A : B) + I(A : C) = 2 log 2`. -/
theorem quantumMutualInfo_ghzState :
    quantumMutualInfo (marginalAB ghzState) + quantumMutualInfo (marginalAC ghzState) =
      2 * Real.log 2 := by
  rw [ghzState_def, quantumMutualInfo_marginalAB_add_marginalAC_ketVec, ← ghzState_def,
    vonNeumannEntropy_marginalA_ghzState]

/-- Single-qubit `A`-marginal von Neumann entropy of the three-qubit `wState`:
`S(ρ_A) = -(2 / 3) log (2 / 3) - (1 / 3) log (1 / 3)`. -/
theorem vonNeumannEntropy_marginalA_wState :
    (marginalA wState).vonNeumannEntropy = Real.negMulLog (2 / 3) + Real.negMulLog (1 / 3) := by
  have hdiag :
      marginalA wState = Matrix.diagonal fun i : Fin 2 ↦ (![(2 / 3 : ℝ), 1 / 3] i : ℂ) := by
    rw [marginalA_wState]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hdiag, vonNeumannEntropy_diagonal_ofReal, Fin.sum_univ_two]
  simp

/-- Joint bipartite mutual information of the three-qubit `wState`:
`I(A : B) + I(A : C) = 2 (negMulLog (2 / 3) + negMulLog (1 / 3))`. -/
theorem quantumMutualInfo_wState :
    quantumMutualInfo (marginalAB wState) + quantumMutualInfo (marginalAC wState) =
      2 * (Real.negMulLog (2 / 3) + Real.negMulLog (1 / 3)) := by
  rw [wState_def, quantumMutualInfo_marginalAB_add_marginalAC_ketVec, ← wState_def,
    vonNeumannEntropy_marginalA_wState]

end CanonicalBenchmarks

end Papers.arxiv_2506_11741
