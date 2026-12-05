module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachariah Malik, Quinn Langfitt, Zain
   Saleem, "Coherence Response in Noisy Quantum Measurements", arXiv:2512.13949 (v2),
   https://arxiv.org/abs/2512.13949. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2512_13949.Framework

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.Compact

/-!
# Implications for Readout Modeling: Superoperator and Variational Theory

This module formalizes Sections 5 and 7 of Zachariah Malik, Quinn Langfitt, and Zain Saleem,
*Coherence Response in Noisy Quantum Measurements* (`arXiv:2512.13949v2`), comparing the
augmented readout system $z = B v$ with the Liouville superoperator representation
$\mathrm{vec}(\rho') = H\,\mathrm{vec}(\tilde{\rho})$, proving underdeterminedness and
infinitude of both affine and physical solutions for $N \ge 2$, establishing nonemptiness,
convexity, and compactness of the physical parameter set $\mathcal{P}$, and solving the
constrained variational formulation.

## Main declarations

- `Papers.arxiv_2512_13949.vecCol`, `Papers.arxiv_2512_13949.vecColLinearEquiv`,
  `Papers.arxiv_2512_13949.superoperatorMatrix`,
  `Papers.arxiv_2512_13949.vecCol_channel_eq_superoperator_mulVec`,
  `Papers.arxiv_2512_13949.superoperatorMatrix_eq_opKernel`,
  `Papers.arxiv_2512_13949.effectivePOVM_eq_superoperatorMatrix`,
  `Papers.arxiv_2512_13949.assignmentMatrix_eq_superoperatorMatrix`,
  `Papers.arxiv_2512_13949.coherenceMatrix_eq_superoperatorMatrix`: column-stacked vectorization,
  superoperator matrix representation $\mathrm{vec}(\Phi(\tilde{\rho})) =
  H\,\mathrm{vec}(\tilde{\rho})$, and direct extraction of $K(s, t)$, $F_k$, $A$, and $C$ from
  $H$.
- `Papers.arxiv_2512_13949.augColEquiv`, `Papers.arxiv_2512_13949.augmentedMatrix`,
  `Papers.arxiv_2512_13949.stateParamVec`,
  `Papers.arxiv_2512_13949.observedProb_eq_augmentedMatrix_mulVec`,
  `Papers.arxiv_2512_13949.stateParamVec_linearEquiv`,
  `Papers.arxiv_2512_13949.finrank_selfAdjoint_eq`,
  `Papers.arxiv_2512_13949.finrank_selfAdjoint_eq_four_pow`,
  `Papers.arxiv_2512_13949.selfAdjointTraceLinearMap`,
  `Papers.arxiv_2512_13949.finrank_ker_selfAdjointTrace`,
  `Papers.arxiv_2512_13949.finrank_ker_selfAdjointTrace_eq_four_pow_sub_one`,
  `Papers.arxiv_2512_13949.card_densityMatrix_entries`,
  `Papers.arxiv_2512_13949.card_observedProb_entries`,
  `Papers.arxiv_2512_13949.card_superoperatorMatrix_entries`,
  `Papers.arxiv_2512_13949.card_augmentedMatrix_entries`,
  `Papers.arxiv_2512_13949.card_superoperator_eq_two_pow_mul_augmented`,
  `Papers.arxiv_2512_13949.card_augmented_lt_superoperator`: augmented system $B = [A \mid C]$,
  $v = [x; y]$, $z = B v$, Hermitian ($4^n$) and traceless Hermitian ($4^n - 1$) parameter
  dimensions, state ($4^n$) vs probability ($2^n$) entry counts, and $16^n$ vs $8^n$ ($2^n$
  ratio) operator entry counts.
- `Papers.arxiv_2512_13949.physicalParamSet`,
  `Papers.arxiv_2512_13949.physicalParamSet_nonempty`,
  `Papers.arxiv_2512_13949.convex_physicalParamSet`,
  `Papers.arxiv_2512_13949.isCompact_setOf_isDensityMatrix`,
  `Papers.arxiv_2512_13949.isCompact_physicalParamSet`: geometry and compactness of the
  physical parameter set $\mathcal{P}$.
- `Papers.arxiv_2512_13949.finrank_range_augmentedMatrix_le`,
  `Papers.arxiv_2512_13949.finrank_ker_augmentedMatrix_ge`,
  `Papers.arxiv_2512_13949.infinite_mulVec_solutions_of_two_le`,
  `Papers.arxiv_2512_13949.infinite_physical_solutions_of_two_le`: underdeterminedness and
  infinite affine and physical solution sets for $N \ge 2$.
- `Papers.arxiv_2512_13949.exists_isMinOn_physicalParamSet`,
  `Papers.arxiv_2512_13949.variational_zero_of_isDensityMatrix`: existence of minimizers for
  $\inf \{ \|z - B v\| : v \in \mathcal{P} \}$ and exact zero attainment on physical states.

## Source correspondence

Compiled source: `AndC_matrix.tex` (`arXiv:2512.13949v2`):

- Section 1 & Section 5.1: `vecCol`,
  `vecColLinearEquiv`, `superoperatorMatrix`, `vecCol_channel_eq_superoperator_mulVec`,
  `superoperatorMatrix_eq_opKernel`, `effectivePOVM_eq_superoperatorMatrix`,
  `assignmentMatrix_eq_superoperatorMatrix`, `coherenceMatrix_eq_superoperatorMatrix`,
  `finrank_selfAdjoint_eq`, `finrank_selfAdjoint_eq_four_pow`, `selfAdjointTraceLinearMap`,
  `finrank_ker_selfAdjointTrace`, `finrank_ker_selfAdjointTrace_eq_four_pow_sub_one`,
  `card_densityMatrix_entries`, `card_observedProb_entries`, `card_superoperatorMatrix_entries`,
  `card_assignment_add_coherence_entries`, `card_augmentedMatrix_entries`,
  `card_superoperator_eq_two_pow_mul_augmented`, `card_augmented_lt_superoperator`,
  `dim_lt_dim_sq_of_one_le`.
- Section 5.2 & Section 7: `augColEquiv`,
  `augmentedMatrix`, `stateParamVec`, `observedProb_eq_augmentedMatrix_mulVec`,
  `stateParamVec_linearEquiv`, `finrank_range_augmentedMatrix_le`,
  `finrank_ker_augmentedMatrix_ge`, `infinite_mulVec_solutions_of_two_le`,
  `infinite_physical_solutions_of_two_le`, `physicalParamSet`, `physicalParamSet_nonempty`,
  `convex_physicalParamSet`, `isCompact_setOf_isDensityMatrix`, `isCompact_physicalParamSet`,
  `exists_isMinOn_physicalParamSet`, `variational_zero_of_isDensityMatrix`.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_13949

open scoped ComplexOrder Matrix MatrixOrder

section VectorizationAndSuperoperator

variable {N : ℕ}

/-- Column-stacked vectorization $\mathrm{vec}(M) \in \mathbb{C}^{N^2}$ of an $N \times N$
complex matrix $M$, ordering entries by column then row via `finProdFinEquiv.symm`. -/
def vecCol (M : Matrix (Fin N) (Fin N) ℂ) : Fin (N * N) → ℂ :=
  fun k ↦
    let p := finProdFinEquiv.symm k
    M p.2 p.1

/-- Definitional expansion of `vecCol`. -/
theorem vecCol_def (M : Matrix (Fin N) (Fin N) ℂ) :
    vecCol M = fun k ↦ M (finProdFinEquiv.symm k).2 (finProdFinEquiv.symm k).1 := by
  unfold vecCol
  rfl

/-- Entrywise evaluation of `vecCol`. -/
@[simp, grind =]
theorem vecCol_apply (M : Matrix (Fin N) (Fin N) ℂ) (k : Fin (N * N)) :
    vecCol M k = M (finProdFinEquiv.symm k).2 (finProdFinEquiv.symm k).1 := by
  unfold vecCol
  rfl

/-- Evaluation of `vecCol` at the column-row index `finProdFinEquiv (col, row)`. -/
theorem vecCol_finProdFinEquiv (M : Matrix (Fin N) (Fin N) ℂ) (col row : Fin N) :
    vecCol M (finProdFinEquiv (col, row)) = M row col := by
  simp [vecCol_apply]

/-- Column-stacked vectorization as a `ℂ`-linear equivalence
$\mathbb{C}^{N \times N} \simeq_{\mathbb{C}} \mathbb{C}^{N^2}$. -/
def vecColLinearEquiv (N : ℕ) : Matrix (Fin N) (Fin N) ℂ ≃ₗ[ℂ] (Fin (N * N) → ℂ) where
  toFun := vecCol
  invFun v := Matrix.of fun row col ↦ v (finProdFinEquiv (col, row))
  left_inv M := by
    ext row col
    simp [vecCol_apply]
  right_inv v := by
    ext k
    rw [vecCol_apply]
    exact congrArg v (finProdFinEquiv.apply_symm_apply k)
  map_add' M₁ M₂ := by
    ext k
    simp [vecCol_apply]
  map_smul' c M := by
    ext k
    simp [vecCol_apply]

/-- Definitional expansion of `vecColLinearEquiv`. -/
theorem vecColLinearEquiv_def (N : ℕ) :
    (vecColLinearEquiv N : Matrix (Fin N) (Fin N) ℂ → Fin (N * N) → ℂ) = vecCol := by
  unfold vecColLinearEquiv
  rfl

/-- Forward application of `vecColLinearEquiv`. -/
@[simp]
theorem vecColLinearEquiv_apply (M : Matrix (Fin N) (Fin N) ℂ) :
    vecColLinearEquiv N M = vecCol M := by
  unfold vecColLinearEquiv
  rfl

/-- Inverse application of `vecColLinearEquiv`. -/
@[simp]
theorem vecColLinearEquiv_symm_apply (v : Fin (N * N) → ℂ) :
    (vecColLinearEquiv N).symm v = Matrix.of fun row col ↦ v (finProdFinEquiv (col, row)) := by
  unfold vecColLinearEquiv
  rfl

/-- Liouville superoperator matrix $H \in \mathbb{C}^{N^2 \times N^2}$ representing a linear map
$\Phi : \mathbb{C}^{N \times N} \to \mathbb{C}^{N \times N}$ in column-stacked coordinates. -/
def superoperatorMatrix
    (Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin (N * N)) (Fin (N * N)) ℂ :=
  Matrix.of fun r c ↦ vecCol (Φ ((vecColLinearEquiv N).symm (Pi.single c 1))) r

/-- Definitional expansion of `superoperatorMatrix`. -/
theorem superoperatorMatrix_def
    (Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ) :
    superoperatorMatrix Φ =
      Matrix.of fun r c ↦ vecCol (Φ ((vecColLinearEquiv N).symm (Pi.single c 1))) r := by
  unfold superoperatorMatrix
  rfl

/-- Entrywise evaluation of `superoperatorMatrix`. -/
@[simp, grind =]
theorem superoperatorMatrix_apply
    (Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ)
    (r c : Fin (N * N)) :
    superoperatorMatrix Φ r c = vecCol (Φ ((vecColLinearEquiv N).symm (Pi.single c 1))) r := by
  unfold superoperatorMatrix
  rfl

/-- **Superoperator Representation** (`\eqref{eq:superoperator}`): for every linear map $\Phi$
and matrix $\rho$, $\mathrm{vec}(\Phi(\rho)) = H\,\mathrm{vec}(\rho)$. -/
theorem vecCol_channel_eq_superoperator_mulVec
    (Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ)
    (ρ : Matrix (Fin N) (Fin N) ℂ) :
    vecCol (Φ ρ) = superoperatorMatrix Φ *ᵥ vecCol ρ := by
  let f : (Fin (N * N) → ℂ) →ₗ[ℂ] (Fin (N * N) → ℂ) :=
    (vecColLinearEquiv N).toLinearMap ∘ₗ Φ ∘ₗ (vecColLinearEquiv N).symm.toLinearMap
  have hmat : superoperatorMatrix Φ = LinearMap.toMatrix' f := by
    ext r c
    simp [f]
  have hf : LinearMap.toMatrix' f *ᵥ vecCol ρ = f (vecCol ρ) := by
    rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  rw [hmat, hf]
  simp only [f, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, vecColLinearEquiv_apply,
    vecColLinearEquiv_symm_apply]
  have hρ : (Matrix.of fun row col ↦ vecCol ρ (finProdFinEquiv (col, row))) = ρ := by
    ext row col
    simp [vecCol_apply]
  rw [hρ]

private lemma vecColLinearEquiv_symm_single (s t : Fin N) :
    (vecColLinearEquiv N).symm (Pi.single (finProdFinEquiv (t, s)) 1) = ketBra N s t := by
  ext row col
  simp only [vecColLinearEquiv_symm_apply, Matrix.of_apply, Pi.single_apply, ketBra_apply,
    Equiv.apply_eq_iff_eq, Prod.ext_iff]
  by_cases hs : s = row <;> by_cases ht : t = col <;> simp [hs, ht, eq_comm]

/-- Direct extraction of the operator-valued kernel $K(s, t)_{ij}$ from entries of the
Liouville superoperator matrix $H$:
$H_{(j, i), (t, s)} = K(s, t)_{ij} = \Phi(\lvert s \rangle \langle t \rvert)_{ij}$. -/
theorem superoperatorMatrix_eq_opKernel
    (Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ)
    (s t i j : Fin N) :
    superoperatorMatrix Φ (finProdFinEquiv (j, i)) (finProdFinEquiv (t, s)) =
      opKernel Φ s t i j := by
  rw [superoperatorMatrix_apply, vecColLinearEquiv_symm_single, vecCol_finProdFinEquiv,
    opKernel_apply]

/-- Extraction of the effective POVM entry $(F_k)_{\ell r}$ from the superoperator matrix $H$:
$(F_k)_{\ell r} = H_{(k, k), (\ell, r)}$. -/
theorem effectivePOVM_eq_superoperatorMatrix
    (Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ)
    (k ℓ r : Fin N) :
    effectivePOVM Φ k ℓ r =
      superoperatorMatrix Φ (finProdFinEquiv (k, k)) (finProdFinEquiv (ℓ, r)) := by
  rw [superoperatorMatrix_eq_opKernel, opKernel_apply, effectivePOVM_apply]

/-- Extraction of the classical assignment matrix $A_{k\ell}$ from the superoperator matrix $H$:
$A_{k\ell} = \mathrm{Re}(H_{(k, k), (\ell, \ell)})$. -/
theorem assignmentMatrix_eq_superoperatorMatrix
    (Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ)
    (k ℓ : Fin N) :
    assignmentMatrix Φ k ℓ =
      (superoperatorMatrix Φ (finProdFinEquiv (k, k)) (finProdFinEquiv (ℓ, ℓ))).re := by
  rw [assignmentMatrix_apply, alphaCoeff_apply, effectivePOVM_eq_superoperatorMatrix]

/-- Extraction of the coherence-response matrix $C$ from the superoperator matrix $H$: each
column indexed by `((ℓ, r), t)` with $\ell < r$ equals $2\,\mathrm{Re}(H_{(k,k),(\ell,r)})$ for
$t = 0$ and $2\,\mathrm{Im}(H_{(k,k),(\ell,r)})$ for $t = 1$. -/
theorem coherenceMatrix_eq_superoperatorMatrix
    (Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ)
    (k : Fin N) (p : UpperPair N) (t : Fin 2) :
    coherenceMatrix Φ k (cohIdxEquiv N (p, t)) =
      if t = 0 then
        2 * (superoperatorMatrix Φ (finProdFinEquiv (k, k))
          (finProdFinEquiv (p.1.1, p.1.2))).re
      else
        2 * (superoperatorMatrix Φ (finProdFinEquiv (k, k))
          (finProdFinEquiv (p.1.1, p.1.2))).im := by
  rw [coherenceMatrix_apply_cohIdxEquiv, betaRe_apply, betaIm_apply,
    effectivePOVM_eq_superoperatorMatrix]

end VectorizationAndSuperoperator

section AugmentedSystemAndParameterCounts

variable {N : ℕ}

/-- Arithmetic dimension identity $N + N(N - 1) = N^2$. -/
theorem add_mul_pred (N : ℕ) : N + N * (N - 1) = N * N := by
  rcases N with _ | n
  · rfl
  · simp [Nat.mul_succ]
    ring

/-- Column equivalence gluing the $N$ population columns and $N(N-1)$ coherence columns into
$\mathrm{Fin}\,(N^2)$. -/
def augColEquiv (N : ℕ) : Fin N ⊕ Fin (N * (N - 1)) ≃ Fin (N * N) :=
  finSumFinEquiv.trans (finCongr (add_mul_pred N))

/-- Augmented readout matrix $B = [A \mid C] \in \mathbb{R}^{N \times N^2}$. -/
def augmentedMatrix
    (Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin (N * N)) ℝ :=
  Matrix.of fun k j ↦
    Sum.elim (assignmentMatrix Φ k) (coherenceMatrix Φ k) ((augColEquiv N).symm j)

/-- Definitional expansion of `augmentedMatrix`. -/
theorem augmentedMatrix_def
    (Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ) :
    augmentedMatrix Φ = Matrix.of fun k j ↦
      Sum.elim (assignmentMatrix Φ k) (coherenceMatrix Φ k) ((augColEquiv N).symm j) := by
  unfold augmentedMatrix
  rfl

/-- Left block of `augmentedMatrix` equals `assignmentMatrix`. -/
@[simp]
theorem augmentedMatrix_inl
    (Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ) (k ℓ : Fin N) :
    augmentedMatrix Φ k (augColEquiv N (Sum.inl ℓ)) = assignmentMatrix Φ k ℓ := by
  simp [augmentedMatrix]

/-- Right block of `augmentedMatrix` equals `coherenceMatrix`. -/
@[simp]
theorem augmentedMatrix_inr
    (Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ)
    (k : Fin N) (j : Fin (N * (N - 1))) :
    augmentedMatrix Φ k (augColEquiv N (Sum.inr j)) = coherenceMatrix Φ k j := by
  simp [augmentedMatrix]

/-- Augmented state parameter vector $v = [x; y] \in \mathbb{R}^{N^2}$ stacking populations $x$
and coherences $y$. -/
def stateParamVec (ρ : Matrix (Fin N) (Fin N) ℂ) : Fin (N * N) → ℝ :=
  fun j ↦ Sum.elim (popVec ρ) (cohVec ρ) ((augColEquiv N).symm j)

/-- Definitional expansion of `stateParamVec`. -/
theorem stateParamVec_def (ρ : Matrix (Fin N) (Fin N) ℂ) :
    stateParamVec ρ = fun j ↦ Sum.elim (popVec ρ) (cohVec ρ) ((augColEquiv N).symm j) := by
  unfold stateParamVec
  rfl

/-- Left block of `stateParamVec` equals `popVec`. -/
@[simp]
theorem stateParamVec_inl (ρ : Matrix (Fin N) (Fin N) ℂ) (ℓ : Fin N) :
    stateParamVec ρ (augColEquiv N (Sum.inl ℓ)) = popVec ρ ℓ := by
  simp [stateParamVec]

/-- Right block of `stateParamVec` equals `cohVec`. -/
@[simp]
theorem stateParamVec_inr (ρ : Matrix (Fin N) (Fin N) ℂ) (j : Fin (N * (N - 1))) :
    stateParamVec ρ (augColEquiv N (Sum.inr j)) = cohVec ρ j := by
  simp [stateParamVec]

/-- `stateParamVec` vanishes on the zero matrix. -/
@[simp]
theorem stateParamVec_zero : stateParamVec (0 : Matrix (Fin N) (Fin N) ℂ) = 0 := by
  ext j
  obtain ⟨s, rfl⟩ := (augColEquiv N).surjective j
  rcases s with ℓ | j'
  · simp
  · obtain ⟨⟨p, t⟩, rfl⟩ := (cohIdxEquiv N).surjective j'
    simp only [stateParamVec_inr, Pi.zero_apply, cohVec_cohIdxEquiv, cohRe_apply, cohIm_apply,
      Matrix.zero_apply, Complex.zero_re, Complex.zero_im, ite_self]

/-- `stateParamVec` is additive in the matrix argument. -/
@[simp]
theorem stateParamVec_add (A B : Matrix (Fin N) (Fin N) ℂ) :
    stateParamVec (A + B) = stateParamVec A + stateParamVec B := by
  ext j
  obtain ⟨s, rfl⟩ := (augColEquiv N).surjective j
  rcases s with ℓ | j'
  · simp
  · obtain ⟨⟨p, t⟩, rfl⟩ := (cohIdxEquiv N).surjective j'
    simp only [stateParamVec_inr, Pi.add_apply, cohVec_cohIdxEquiv, cohRe_apply, cohIm_apply,
      Matrix.add_apply, Complex.add_re, Complex.add_im]
    split_ifs <;> rfl

/-- `stateParamVec` is homogeneous with respect to real scalar multiplication. -/
@[simp]
theorem stateParamVec_smul (r : ℝ) (A : Matrix (Fin N) (Fin N) ℂ) :
    stateParamVec (r • A) = r • stateParamVec A := by
  ext j
  obtain ⟨s, rfl⟩ := (augColEquiv N).surjective j
  rcases s with ℓ | j'
  · simp [Complex.real_smul]
  · obtain ⟨⟨p, t⟩, rfl⟩ := (cohIdxEquiv N).surjective j'
    simp only [stateParamVec_inr, Pi.smul_apply, smul_eq_mul, cohVec_cohIdxEquiv, cohRe_apply,
      cohIm_apply, Matrix.smul_apply, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.mul_im, add_zero]
    split_ifs <;> rfl

/-- Action of the augmented matrix $B = [A \mid C]$ splits into assignment and coherence-response
contributions on the two blocks of a vector $v \in \mathbb{R}^{N^2}$. -/
theorem augmentedMatrix_mulVec_eq
    (Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ) (v : Fin (N * N) → ℝ) :
    augmentedMatrix Φ *ᵥ v =
      assignmentMatrix Φ *ᵥ (fun ℓ ↦ v (augColEquiv N (Sum.inl ℓ))) +
        coherenceMatrix Φ *ᵥ (fun j ↦ v (augColEquiv N (Sum.inr j))) := by
  ext k
  rw [Pi.add_apply, Matrix.mulVec, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct,
    dotProduct, ← Equiv.sum_comp (augColEquiv N), Fintype.sum_sum_type]
  simp

/-- **Augmented System Master Identity** (`\eqref{Eq: What we actually need to solve}`):
$z = B v$ for every quantum channel $\Phi$ and Hermitian state $\tilde{\rho}$. -/
theorem observedProb_eq_augmentedMatrix_mulVec
    {Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ}
    (hΦ : Matrix.IsQuantumChannel Φ) {ρ : Matrix (Fin N) (Fin N) ℂ} (hρ : ρ.IsHermitian) :
    observedProb Φ ρ = augmentedMatrix Φ *ᵥ stateParamVec ρ := by
  rw [observedProb_eq_assignment_add_coherence hΦ hρ, augmentedMatrix_mulVec_eq]
  simp only [stateParamVec_inl, stateParamVec_inr]

private def reconstructHermitian (N : ℕ) (v : Fin (N * N) → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  ∑ ℓ : Fin N, (v (augColEquiv N (Sum.inl ℓ)) : ℂ) • ketBra N ℓ ℓ +
    ∑ p : UpperPair N,
      ((v (augColEquiv N (Sum.inr (cohIdxEquiv N (p, 0)))) : ℂ) • symBasisOp N p.1.1 p.1.2 +
       (v (augColEquiv N (Sum.inr (cohIdxEquiv N (p, 1)))) : ℂ) • asymBasisOp N p.1.1 p.1.2)

private lemma isHermitian_ketBra_self (ℓ : Fin N) : (ketBra N ℓ ℓ).IsHermitian := by
  rw [Matrix.IsHermitian, ketBra_conjTranspose]

private lemma isHermitian_real_smul {r : ℝ} {H : Matrix (Fin N) (Fin N) ℂ}
    (hH : H.IsHermitian) : ((r : ℂ) • H).IsHermitian :=
  Matrix.IsHermitian.ext fun i j ↦ by simp [hH.apply i j]

private lemma isHermitian_reconstructHermitian (N : ℕ) (v : Fin (N * N) → ℝ) :
    (reconstructHermitian N v).IsHermitian := by
  unfold reconstructHermitian
  refine Matrix.IsHermitian.add ?_ ?_
  · exact isSelfAdjoint_sum Finset.univ fun ℓ _ ↦
      isHermitian_real_smul (isHermitian_ketBra_self ℓ)
  · refine isSelfAdjoint_sum Finset.univ fun p _ ↦ Matrix.IsHermitian.add ?_ ?_
    · exact isHermitian_real_smul (isHermitian_symBasisOp p.1.1 p.1.2)
    · exact isHermitian_real_smul (isHermitian_asymBasisOp p.1.1 p.1.2)

private lemma symBasisOp_diag_zero (p : UpperPair N) (ℓ : Fin N) :
    symBasisOp N p.1.1 p.1.2 ℓ ℓ = 0 := by
  have h1 : ¬(p.1.1 = ℓ ∧ p.1.2 = ℓ) := fun h ↦ ne_of_lt p.2 (h.1.trans h.2.symm)
  have h2 : ¬(p.1.2 = ℓ ∧ p.1.1 = ℓ) := fun h ↦ ne_of_lt p.2 (h.2.trans h.1.symm)
  simp [h1, h2]

private lemma asymBasisOp_diag_zero (p : UpperPair N) (ℓ : Fin N) :
    asymBasisOp N p.1.1 p.1.2 ℓ ℓ = 0 := by
  have h1 : ¬(p.1.1 = ℓ ∧ p.1.2 = ℓ) := fun h ↦ ne_of_lt p.2 (h.1.trans h.2.symm)
  have h2 : ¬(p.1.2 = ℓ ∧ p.1.1 = ℓ) := fun h ↦ ne_of_lt p.2 (h.2.trans h.1.symm)
  simp [h1, h2]

private lemma offDiag_basis_at_upperPair_ne {p q : UpperPair N} (hpq : p ≠ q) :
    symBasisOp N p.1.1 p.1.2 q.1.1 q.1.2 = 0 ∧
      asymBasisOp N p.1.1 p.1.2 q.1.1 q.1.2 = 0 := by
  have h1 : ¬(p.1.1 = q.1.1 ∧ p.1.2 = q.1.2) := fun h ↦ hpq (Subtype.ext (Prod.ext h.1 h.2))
  have h2 : ¬(p.1.2 = q.1.1 ∧ p.1.1 = q.1.2) := fun h ↦
    lt_asymm p.2 (h.1.symm ▸ h.2.symm ▸ q.2)
  simp [h1, h2]

private lemma reconstructHermitian_diag (v : Fin (N * N) → ℝ) (ℓ : Fin N) :
    reconstructHermitian N v ℓ ℓ = (v (augColEquiv N (Sum.inl ℓ)) : ℂ) := by
  unfold reconstructHermitian
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    symBasisOp_diag_zero, asymBasisOp_diag_zero, mul_zero, add_zero, Finset.sum_const_zero]
  rw [Finset.sum_eq_single ℓ]
  · simp
  · intro m _ hmℓ
    simp [hmℓ]
  · simp

private lemma reconstructHermitian_upperPair (v : Fin (N * N) → ℝ) (q : UpperPair N) :
    reconstructHermitian N v q.1.1 q.1.2 =
      (v (augColEquiv N (Sum.inr (cohIdxEquiv N (q, 0)))) : ℂ) +
        (v (augColEquiv N (Sum.inr (cohIdxEquiv N (q, 1)))) : ℂ) * Complex.I := by
  unfold reconstructHermitian
  have hne : q.1.1 ≠ q.1.2 := ne_of_lt q.2
  have hdiag :
      (∑ ℓ : Fin N, (v (augColEquiv N (Sum.inl ℓ)) : ℂ) • ketBra N ℓ ℓ) q.1.1 q.1.2 = 0 := by
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, ketBra_apply]
    refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
    split_ifs with h
    · exact absurd (h.1.symm.trans h.2) hne
    · ring
  rw [Matrix.add_apply, hdiag, zero_add, Matrix.sum_apply, Finset.sum_eq_single q]
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, symBasisOp_apply,
      asymBasisOp_apply, ↓reduceIte, and_self]
    have hno : ¬(q.1.2 = q.1.1 ∧ q.1.1 = q.1.2) := fun h ↦ hne h.2
    simp only [hno, ↓reduceIte, add_zero, sub_zero, mul_one]
  · intro p _ hpq
    obtain ⟨hs, ha⟩ := offDiag_basis_at_upperPair_ne hpq
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, hs, ha]
    ring
  · simp

/-- Real-linear isomorphism `selfAdjoint (Matrix (Fin N) (Fin N) ℂ) ≃ₗ[ℝ] (Fin (N * N) → ℝ)`
identifying Hermitian matrices with their population-coherence parameter vectors $v = [x; y]$. -/
def stateParamVec_linearEquiv (N : ℕ) :
    selfAdjoint (Matrix (Fin N) (Fin N) ℂ) ≃ₗ[ℝ] (Fin (N * N) → ℝ) where
  toFun ρ := stateParamVec (ρ : Matrix (Fin N) (Fin N) ℂ)
  invFun v := ⟨reconstructHermitian N v,
    Matrix.isHermitian_iff_isSelfAdjoint.mp (isHermitian_reconstructHermitian N v)⟩
  left_inv ρ := by
    apply Subtype.ext
    have hρ : (ρ : Matrix (Fin N) (Fin N) ℂ).IsHermitian :=
      Matrix.isHermitian_iff_isSelfAdjoint.mpr ρ.2
    calc
      reconstructHermitian N (stateParamVec (ρ : Matrix (Fin N) (Fin N) ℂ))
          = ∑ ℓ : Fin N, ((ρ : Matrix (Fin N) (Fin N) ℂ) ℓ ℓ).re • ketBra N ℓ ℓ +
              ∑ p : UpperPair N,
                ((((ρ : Matrix (Fin N) (Fin N) ℂ) p.1.1 p.1.2).re : ℂ) •
                    symBasisOp N p.1.1 p.1.2 +
                  (((ρ : Matrix (Fin N) (Fin N) ℂ) p.1.1 p.1.2).im : ℂ) •
                    asymBasisOp N p.1.1 p.1.2) := by
        simp [reconstructHermitian]
      _ = (ρ : Matrix (Fin N) (Fin N) ℂ) := (hermitian_decomp hρ).symm
  right_inv v := by
    ext k
    obtain ⟨s, rfl⟩ := (augColEquiv N).surjective k
    rcases s with ℓ | j
    · simp [reconstructHermitian_diag]
    · obtain ⟨⟨p, t⟩, rfl⟩ := (cohIdxEquiv N).surjective j
      simp only [stateParamVec_inr, cohVec_cohIdxEquiv, cohRe_apply, cohIm_apply,
        reconstructHermitian_upperPair]
      fin_cases t <;> simp
  map_add' A B := by
    change stateParamVec ((A : Matrix (Fin N) (Fin N) ℂ) + (B : Matrix (Fin N) (Fin N) ℂ)) = _
    exact stateParamVec_add _ _
  map_smul' r A := by
    change stateParamVec (r • (A : Matrix (Fin N) (Fin N) ℂ)) = _
    exact stateParamVec_smul r _

/-- Forward evaluation of `stateParamVec_linearEquiv`. -/
@[simp]
theorem stateParamVec_linearEquiv_apply (N : ℕ)
    (ρ : selfAdjoint (Matrix (Fin N) (Fin N) ℂ)) :
    stateParamVec_linearEquiv N ρ = stateParamVec (ρ : Matrix (Fin N) (Fin N) ℂ) := by
  unfold stateParamVec_linearEquiv
  rfl

/-- Real dimension of the space of $N \times N$ complex Hermitian matrices is $N^2$. -/
theorem finrank_selfAdjoint_eq (N : ℕ) :
    Module.finrank ℝ (selfAdjoint (Matrix (Fin N) (Fin N) ℂ)) = N * N := by
  rw [(stateParamVec_linearEquiv N).finrank_eq, Module.finrank_fin_fun ℝ]

/-- On $n$ qubits ($N = 2^n$), the real vector space of Hermitian matrices has dimension
$4^n$. -/
theorem finrank_selfAdjoint_eq_four_pow {n N : ℕ} (hN : N = 2 ^ n) :
    Module.finrank ℝ (selfAdjoint (Matrix (Fin N) (Fin N) ℂ)) = 4 ^ n := by
  rw [finrank_selfAdjoint_eq N, hN, ← mul_pow]
  norm_num

/-- Real-linear trace functional `H ↦ (H : Matrix (Fin N) (Fin N) ℂ).trace.re` on $N \times N$
Hermitian matrices. -/
def selfAdjointTraceLinearMap (N : ℕ) :
    selfAdjoint (Matrix (Fin N) (Fin N) ℂ) →ₗ[ℝ] ℝ where
  toFun H := (H : Matrix (Fin N) (Fin N) ℂ).trace.re
  map_add' A B := by
    change ((A : Matrix (Fin N) (Fin N) ℂ) + (B : Matrix (Fin N) (Fin N) ℂ)).trace.re = _
    rw [Matrix.trace_add, Complex.add_re]
  map_smul' r A := by
    change (r • (A : Matrix (Fin N) (Fin N) ℂ)).trace.re = _
    rw [Matrix.trace_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, smul_eq_mul]
    rfl

/-- Definitional expansion of `selfAdjointTraceLinearMap`. -/
theorem selfAdjointTraceLinearMap_def (N : ℕ) :
    (selfAdjointTraceLinearMap N : selfAdjoint (Matrix (Fin N) (Fin N) ℂ) → ℝ) =
      fun H : selfAdjoint (Matrix (Fin N) (Fin N) ℂ) ↦
        (H : Matrix (Fin N) (Fin N) ℂ).trace.re := by
  unfold selfAdjointTraceLinearMap
  rfl

/-- Evaluation of `selfAdjointTraceLinearMap`. -/
@[simp, grind =]
theorem selfAdjointTraceLinearMap_apply (N : ℕ)
    (H : selfAdjoint (Matrix (Fin N) (Fin N) ℂ)) :
    selfAdjointTraceLinearMap N H = (H : Matrix (Fin N) (Fin N) ℂ).trace.re := by
  unfold selfAdjointTraceLinearMap
  rfl

/-- For `0 < N`, the real subspace of traceless $N \times N$ complex Hermitian matrices has
dimension $N^2 - 1$. -/
theorem finrank_ker_selfAdjointTrace {N : ℕ} (hN : 0 < N) :
    Module.finrank ℝ (LinearMap.ker (selfAdjointTraceLinearMap N)) = N * N - 1 := by
  have : FiniteDimensional ℝ (selfAdjoint (Matrix (Fin N) (Fin N) ℂ)) :=
    (stateParamVec_linearEquiv N).symm.finiteDimensional
  have hsurj : Function.Surjective (selfAdjointTraceLinearMap N) := by
    intro r
    let i₀ : Fin N := ⟨0, hN⟩
    refine ⟨⟨(r : ℂ) • ketBra N i₀ i₀,
      Matrix.isHermitian_iff_isSelfAdjoint.mp
        (isHermitian_real_smul (isHermitian_ketBra_self i₀))⟩, ?_⟩
    simp [Matrix.trace_smul]
  have hrange : LinearMap.range (selfAdjointTraceLinearMap N) = ⊤ :=
    LinearMap.range_eq_top_of_surjective _ hsurj
  have hrank : Module.finrank ℝ (LinearMap.range (selfAdjointTraceLinearMap N)) = 1 := by
    rw [hrange, finrank_top, Module.finrank_self]
  have hrk := LinearMap.finrank_range_add_finrank_ker (selfAdjointTraceLinearMap N)
  rw [hrank, finrank_selfAdjoint_eq N] at hrk
  omega

/-- On $n$ qubits ($N = 2^n$), the real space of traceless Hermitian matrices has dimension
$4^n - 1$, matching the minimum tomographic measurement count for quantum state tomography. -/
theorem finrank_ker_selfAdjointTrace_eq_four_pow_sub_one {n N : ℕ} (hN : N = 2 ^ n) :
    Module.finrank ℝ (LinearMap.ker (selfAdjointTraceLinearMap N)) = 4 ^ n - 1 := by
  have hpos : 0 < N := hN ▸ pow_pos (by norm_num) n
  rw [finrank_ker_selfAdjointTrace hpos, hN, ← mul_pow]
  norm_num

/-- Entry count of the noisy density matrix $\rho' \in \mathbb{C}^{N \times N}$ on $n$ qubits
($N = 2^n$): $N^2 = 4^n$. -/
theorem card_densityMatrix_entries {n N : ℕ} (hN : N = 2 ^ n) :
    Fintype.card (Fin N × Fin N) = 4 ^ n := by
  subst hN
  simp only [Fintype.card_prod, Fintype.card_fin]
  rw [← mul_pow]
  norm_num

/-- Entry count of the observed computational-basis probability vector $z \in \mathbb{R}^N$ on $n$
qubits ($N = 2^n$): $N = 2^n$. -/
theorem card_observedProb_entries {n N : ℕ} (hN : N = 2 ^ n) :
    Fintype.card (Fin N) = 2 ^ n := by
  subst hN
  exact Fintype.card_fin (2 ^ n)

/-- Parameter count for the Liouville superoperator matrix $H \in \mathbb{C}^{N^2 \times N^2}$
on $n$ qubits ($N = 2^n$): $N^4 = 16^n$. -/
theorem card_superoperatorMatrix_entries {n N : ℕ} (hN : N = 2 ^ n) :
    Fintype.card (Fin (N * N) × Fin (N * N)) = 16 ^ n := by
  subst hN
  simp only [Fintype.card_prod, Fintype.card_fin]
  calc
    (2 ^ n * 2 ^ n) * (2 ^ n * 2 ^ n) = (2 * 2) ^ n * (2 * 2) ^ n := by rw [← mul_pow]
    _ = (2 * 2 * (2 * 2)) ^ n := by rw [← mul_pow]
    _ = 16 ^ n := by norm_num

/-- Total scalar parameter count of $A \in \mathbb{R}^{N \times N}$ and
$C \in \mathbb{R}^{N \times N(N-1)}$ on $n$ qubits ($N = 2^n$): $N^2 + N^2(N-1) = 8^n$. -/
theorem card_assignment_add_coherence_entries {n N : ℕ} (hN : N = 2 ^ n) :
    Fintype.card (Fin N × Fin N) + Fintype.card (Fin N × Fin (N * (N - 1))) = 8 ^ n := by
  subst hN
  simp only [Fintype.card_prod, Fintype.card_fin]
  calc
    2 ^ n * 2 ^ n + 2 ^ n * (2 ^ n * (2 ^ n - 1))
        = 2 ^ n * (2 ^ n + 2 ^ n * (2 ^ n - 1)) := by ring
    _ = 2 ^ n * (2 ^ n * 2 ^ n) := by rw [add_mul_pred]
    _ = (2 * (2 * 2)) ^ n := by rw [← mul_pow, ← mul_pow]
    _ = 8 ^ n := by norm_num

/-- Entry count of the augmented matrix $B \in \mathbb{R}^{N \times N^2}$ on $n$ qubits
($N = 2^n$): $N^3 = 8^n$. -/
theorem card_augmentedMatrix_entries {n N : ℕ} (hN : N = 2 ^ n) :
    Fintype.card (Fin N × Fin (N * N)) = 8 ^ n := by
  subst hN
  simp only [Fintype.card_prod, Fintype.card_fin]
  calc
    2 ^ n * (2 ^ n * 2 ^ n) = (2 * (2 * 2)) ^ n := by rw [← mul_pow, ← mul_pow]
    _ = 8 ^ n := by norm_num

/-- Ratio between superoperator parameters and augmented readout parameters:
$16^n = 2^n \cdot 8^n$. -/
theorem card_superoperator_eq_two_pow_mul_augmented (n : ℕ) :
    16 ^ n = 2 ^ n * 8 ^ n := by
  rw [← mul_pow]
  norm_num

/-- Exponential $2^n$ parameter-count ratio between the superoperator matrix $H$ and the
augmented readout matrix $B = [A \mid C]$ for $N = 2^n$. -/
theorem card_superoperatorMatrix_eq_two_pow_mul_augmentedMatrix {n N : ℕ} (hN : N = 2 ^ n) :
    Fintype.card (Fin (N * N) × Fin (N * N)) =
      2 ^ n * Fintype.card (Fin N × Fin (N * N)) := by
  rw [card_superoperatorMatrix_entries hN, card_augmentedMatrix_entries hN,
    card_superoperator_eq_two_pow_mul_augmented]

/-- For at least one qubit ($n \ge 1$), $8^n < 16^n$. -/
theorem card_augmented_lt_superoperator {n : ℕ} (hn : 1 ≤ n) :
    8 ^ n < 16 ^ n :=
  Nat.pow_lt_pow_left (by norm_num) (by omega)

/-- For $n \ge 1$ qubits ($N = 2^n$), the augmented readout matrix $B$ has strictly fewer entries
than the superoperator matrix $H$. -/
theorem card_augmentedMatrix_lt_superoperatorMatrix {n N : ℕ} (hn : 1 ≤ n) (hN : N = 2 ^ n) :
    Fintype.card (Fin N × Fin (N * N)) < Fintype.card (Fin (N * N) × Fin (N * N)) := by
  rw [card_augmentedMatrix_entries hN, card_superoperatorMatrix_entries hN]
  exact card_augmented_lt_superoperator hn

/-- For $n \ge 1$ qubits ($N = 2^n$), $N < N^2$. -/
theorem dim_lt_dim_sq_of_one_le {n N : ℕ} (hn : 1 ≤ n) (hN : N = 2 ^ n) :
    N < N * N := by
  have h2 : 2 ≤ N := by
    subst hN
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  nlinarith

end AugmentedSystemAndParameterCounts

section PhysicalSetAndCompactness

variable {N : ℕ}

/-- Set $\mathcal{P} \subset \mathbb{R}^{N^2}$ of physically acceptable parameter vectors
$v = [x; y]$ arising from valid density matrices $\tilde{\rho}$. -/
def physicalParamSet (N : ℕ) : Set (Fin (N * N) → ℝ) :=
  { v | ∃ ρ : Matrix (Fin N) (Fin N) ℂ, ρ.IsDensityMatrix ∧ stateParamVec ρ = v }

/-- Definitional expansion of `physicalParamSet`. -/
theorem physicalParamSet_def (N : ℕ) :
    physicalParamSet N =
      { v | ∃ ρ : Matrix (Fin N) (Fin N) ℂ, ρ.IsDensityMatrix ∧ stateParamVec ρ = v } := by
  unfold physicalParamSet
  rfl

/-- Membership characterization for `physicalParamSet`. -/
@[simp]
theorem mem_physicalParamSet_iff {v : Fin (N * N) → ℝ} :
    v ∈ physicalParamSet N ↔
      ∃ ρ : Matrix (Fin N) (Fin N) ℂ, ρ.IsDensityMatrix ∧ stateParamVec ρ = v := by
  rw [physicalParamSet_def]
  rfl

/-- Any density matrix maps into `physicalParamSet N`. -/
theorem stateParamVec_mem_physicalParamSet {ρ : Matrix (Fin N) (Fin N) ℂ}
    (hρ : ρ.IsDensityMatrix) :
    stateParamVec ρ ∈ physicalParamSet N :=
  ⟨ρ, hρ, rfl⟩

/-- `stateParamVec` as an `ℝ`-linear map `Matrix (Fin N) (Fin N) ℂ →ₗ[ℝ] (Fin (N * N) → ℝ)`. -/
def stateParamVecLinearMap (N : ℕ) :
    Matrix (Fin N) (Fin N) ℂ →ₗ[ℝ] (Fin (N * N) → ℝ) where
  toFun := stateParamVec
  map_add' := stateParamVec_add
  map_smul' := stateParamVec_smul

private lemma continuous_matrix_entry (i j : Fin N) :
    Continuous (fun ρ : Matrix (Fin N) (Fin N) ℂ ↦ ρ i j) :=
  (continuous_apply j).comp (continuous_apply (A := fun _ : Fin N ↦ Fin N → ℂ) i)

/-- Continuity of `stateParamVec` in the product topology on `Matrix (Fin N) (Fin N) ℂ`. -/
theorem continuous_stateParamVec : Continuous (stateParamVec (N := N)) := by
  refine continuous_pi fun j ↦ ?_
  obtain ⟨s, rfl⟩ := (augColEquiv N).surjective j
  rcases s with ℓ | j'
  · simp only [stateParamVec_inl, popVec_apply]
    exact Complex.continuous_re.comp (continuous_matrix_entry ℓ ℓ)
  · obtain ⟨⟨p, t⟩, rfl⟩ := (cohIdxEquiv N).surjective j'
    simp only [stateParamVec_inr, cohVec_cohIdxEquiv, cohRe_apply, cohIm_apply]
    split_ifs
    · exact Complex.continuous_re.comp (continuous_matrix_entry p.1.1 p.1.2)
    · exact Complex.continuous_im.comp (continuous_matrix_entry p.1.1 p.1.2)

/-- For `0 < N`, `physicalParamSet N` is nonempty (witnessed by the maximally mixed state). -/
theorem physicalParamSet_nonempty (hN : 0 < N) : (physicalParamSet N).Nonempty := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  exact ⟨_, stateParamVec_mem_physicalParamSet Matrix.isDensityMatrix_inv_card_smul_one⟩

/-- `physicalParamSet N` is convex. -/
theorem convex_physicalParamSet (N : ℕ) : Convex ℝ (physicalParamSet N) := by
  have him :
      physicalParamSet N =
        stateParamVecLinearMap N '' { ρ : Matrix (Fin N) (Fin N) ℂ | ρ.IsDensityMatrix } := by
    ext v
    simp [stateParamVecLinearMap]
  rw [him]
  exact Matrix.convex_setOf_isDensityMatrix.linear_image (stateParamVecLinearMap N)

private lemma isClosed_setOf_posSemidef (N : ℕ) :
    IsClosed { ρ : Matrix (Fin N) (Fin N) ℂ | ρ.PosSemidef } := by
  have heq :
      { ρ : Matrix (Fin N) (Fin N) ℂ | ρ.PosSemidef } =
        { ρ | ρ.IsHermitian } ∩
          ⋂ x : Fin N → ℂ,
            { ρ | 0 ≤ (star x ⬝ᵥ ρ *ᵥ x).re } ∩ { ρ | (star x ⬝ᵥ ρ *ᵥ x).im = 0 } := by
    ext ρ
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
      Matrix.posSemidef_iff_dotProduct_mulVec, Complex.nonneg_iff, forall_and]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun x ↦ (h3 x).symm⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun x ↦ (h3 x).symm⟩⟩
  rw [heq]
  refine Matrix.isClosed_setOfPred_isHermitian.inter (isClosed_iInter fun x ↦ ?_)
  have hcont : Continuous (fun ρ : Matrix (Fin N) (Fin N) ℂ ↦ star x ⬝ᵥ ρ *ᵥ x) := by
    simp only [dotProduct, Matrix.mulVec]
    refine continuous_finsetSum _ fun i _ ↦ ?_
    refine continuous_const.mul (continuous_finsetSum _ fun j _ ↦ ?_)
    exact (continuous_matrix_entry i j).mul continuous_const
  exact (isClosed_le continuous_const (Complex.continuous_re.comp hcont)).inter
    (isClosed_eq (Complex.continuous_im.comp hcont) continuous_const)

private lemma isClosed_setOf_isDensityMatrix (N : ℕ) :
    IsClosed { ρ : Matrix (Fin N) (Fin N) ℂ | ρ.IsDensityMatrix } := by
  have heq :
      { ρ : Matrix (Fin N) (Fin N) ℂ | ρ.IsDensityMatrix } =
        { ρ | ρ.PosSemidef } ∩ { ρ | ρ.trace = 1 } := by
    ext ρ
    exact Matrix.isDensityMatrix_iff
  rw [heq]
  refine (isClosed_setOf_posSemidef N).inter ?_
  have htr : Continuous (fun ρ : Matrix (Fin N) (Fin N) ℂ ↦ ρ.trace) := by
    simp only [Matrix.trace, Matrix.diag_apply]
    exact continuous_finsetSum _ fun i _ ↦ continuous_matrix_entry i i
  exact isClosed_singleton.preimage htr

private lemma diag_re_nonneg_of_isDensityMatrix {ρ : Matrix (Fin N) (Fin N) ℂ}
    (hρ : ρ.IsDensityMatrix) (k : Fin N) :
    0 ≤ (ρ k k).re ∧ (ρ k k).im = 0 :=
  let h := Complex.nonneg_iff.mp (hρ.posSemidef.diag_nonneg (i := k))
  ⟨h.1, h.2.symm⟩

private lemma diag_re_le_one_of_isDensityMatrix {ρ : Matrix (Fin N) (Fin N) ℂ}
    (hρ : ρ.IsDensityMatrix) (k : Fin N) :
    (ρ k k).re ≤ 1 := by
  have hsum : ∑ i : Fin N, (ρ i i).re = 1 := by
    simpa [Matrix.trace, Complex.re_sum] using congrArg Complex.re hρ.trace
  calc
    (ρ k k).re ≤ ∑ i : Fin N, (ρ i i).re :=
      Finset.single_le_sum (fun i _ ↦ (diag_re_nonneg_of_isDensityMatrix hρ i).1)
        (Finset.mem_univ k)
    _ = 1 := hsum

private lemma entry_norm_le_one_of_isDensityMatrix {ρ : Matrix (Fin N) (Fin N) ℂ}
    (hρ : ρ.IsDensityMatrix) (i j : Fin N) :
    ‖ρ i j‖ ≤ 1 := by
  by_cases hij : i = j
  · subst hij
    have ⟨hre, him⟩ := diag_re_nonneg_of_isDensityMatrix hρ i
    have hle := diag_re_le_one_of_isDensityMatrix hρ i
    have hEq : ρ i i = ((ρ i i).re : ℂ) := Complex.ext rfl (by simp [him])
    rw [hEq, Complex.norm_real, Real.norm_of_nonneg hre]
    exact hle
  · let v : Fin N → ℂ := Pi.single i (1 : ℂ) - star (ρ i j) • Pi.single j (1 : ℂ)
    have hquad := (Complex.nonneg_iff.mp (hρ.posSemidef.dotProduct_mulVec_nonneg v)).1
    have hH : ρ j i = star (ρ i j) := (hρ.isHermitian.apply j i).symm
    have hval :
        star v ⬝ᵥ ρ *ᵥ v =
          ρ i i - 2 * (Complex.normSq (ρ i j) : ℂ) +
            (Complex.normSq (ρ i j) : ℂ) * ρ j j := by
      have hsingle : ∀ a b : Fin N,
          star (Pi.single a (1 : ℂ)) ⬝ᵥ ρ *ᵥ Pi.single b (1 : ℂ) = ρ a b := by
        intro a b
        simp [dotProduct, Matrix.mulVec, Pi.single_apply]
      have hv_expand :
          star v ⬝ᵥ ρ *ᵥ v =
            ρ i i - star (ρ i j) * ρ i j - ρ i j * ρ j i +
              (ρ i j * star (ρ i j)) * ρ j j := by
        simp only [v, star_sub, star_smul, star_star, Matrix.mulVec_sub, Matrix.mulVec_smul,
          sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
        rw [hsingle i i, hsingle i j, hsingle j i, hsingle j j]
        ring
      rw [hv_expand, hH]
      have hns : (Complex.normSq (ρ i j) : ℂ) = ρ i j * star (ρ i j) := by
        rw [Complex.star_def, Complex.mul_conj]
      rw [hns]
      ring
    rw [hval] at hquad
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero] at hquad
    have hns_nn : 0 ≤ Complex.normSq (ρ i j) := Complex.normSq_nonneg _
    have hjj : (ρ j j).re ≤ 1 := diag_re_le_one_of_isDensityMatrix hρ j
    have hii : (ρ i i).re ≤ 1 := diag_re_le_one_of_isDensityMatrix hρ i
    have hmul : Complex.normSq (ρ i j) * (ρ j j).re ≤ Complex.normSq (ρ i j) := by
      nlinarith
    have hns_le : Complex.normSq (ρ i j) ≤ 1 := by linarith
    rw [Complex.normSq_eq_norm_sq] at hns_le
    exact (sq_le_one_iff₀ (norm_nonneg _)).mp hns_le

/-- The set of all $N \times N$ complex density matrices is compact. -/
theorem isCompact_setOf_isDensityMatrix (N : ℕ) :
    IsCompact { ρ : Matrix (Fin N) (Fin N) ℂ | ρ.IsDensityMatrix } := by
  refine (isCompact_closedBall (0 : ℂ) 1).matrix.of_isClosed_subset
    (isClosed_setOf_isDensityMatrix N) fun ρ hρ i j ↦ ?_
  exact Metric.mem_closedBall.mpr (by
    rw [dist_zero_right]
    exact entry_norm_le_one_of_isDensityMatrix hρ i j)

/-- **Compactness of $\mathcal{P}$**: `physicalParamSet N` is compact. -/
theorem isCompact_physicalParamSet (N : ℕ) : IsCompact (physicalParamSet N) := by
  have him :
      physicalParamSet N = stateParamVec '' { ρ : Matrix (Fin N) (Fin N) ℂ | ρ.IsDensityMatrix } :=
    rfl
  rw [him]
  exact (isCompact_setOf_isDensityMatrix N).image continuous_stateParamVec

end PhysicalSetAndCompactness

section Underdeterminedness

variable {N : ℕ}

/-- Rank bound for the augmented readout matrix $B \in \mathbb{R}^{N \times N^2}$:
$\mathrm{rank}(B) \le N$. -/
theorem finrank_range_augmentedMatrix_le
    (Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ) :
    Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin (augmentedMatrix Φ))) ≤ N := by
  calc
    Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin (augmentedMatrix Φ)))
        ≤ Module.finrank ℝ (Fin N → ℝ) := Submodule.finrank_le _
    _ = N := Module.finrank_fin_fun ℝ

/-- Nullity lower bound for the augmented readout matrix $B \in \mathbb{R}^{N \times N^2}$:
$N(N - 1) \le \dim \ker(B)$. -/
theorem finrank_ker_augmentedMatrix_ge
    (Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ) :
    N * (N - 1) ≤ Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin (augmentedMatrix Φ))) := by
  have hrk := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (augmentedMatrix Φ))
  rw [Module.finrank_fin_fun ℝ] at hrk
  have hle := finrank_range_augmentedMatrix_le Φ
  have hadd := add_mul_pred N
  omega

private lemma ker_mulVecLin_ne_bot_of_two_le (hN : 2 ≤ N)
    (B : Matrix (Fin N) (Fin (N * N)) ℝ) :
    LinearMap.ker (Matrix.mulVecLin B) ≠ ⊥ := by
  refine LinearMap.ker_ne_bot_of_finrank_lt ?_
  rw [Module.finrank_fin_fun ℝ, Module.finrank_fin_fun ℝ]
  nlinarith

private lemma injective_add_smul (v₀ : Fin (N * N) → ℝ) {w : Fin (N * N) → ℝ} (hw : w ≠ 0) :
    Function.Injective (fun t : ℝ ↦ v₀ + t • w) := by
  intro t₁ t₂ h
  have hsub : (t₁ - t₂) • w = 0 := by
    rw [sub_smul, sub_eq_zero]
    exact add_left_cancel h
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hw)

/-- For any $N \ge 2$ and any $N \times N^2$ real matrix $B$, every consistent linear system
$B v = B v_0$ admits infinitely many solutions in $\mathbb{R}^{N^2}$. -/
theorem infinite_mulVec_solutions_of_two_le_matrix (hN : 2 ≤ N)
    (B : Matrix (Fin N) (Fin (N * N)) ℝ) (v₀ : Fin (N * N) → ℝ) :
    Set.Infinite { v : Fin (N * N) → ℝ | B *ᵥ v = B *ᵥ v₀ } := by
  obtain ⟨w, hw_ker, hw_ne⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (ker_mulVecLin_ne_bot_of_two_le hN B)
  have hw0 : B *ᵥ w = 0 := by simpa [LinearMap.mem_ker] using hw_ker
  refine (Set.infinite_range_of_injective (injective_add_smul v₀ hw_ne)).mono ?_
  rintro - ⟨t, rfl⟩
  simp [Matrix.mulVec_add, Matrix.mulVec_smul, hw0]

/-- For $N \ge 2$, the augmented readout system $B v = B v_0$ has infinitely many solutions. -/
theorem infinite_mulVec_solutions_of_two_le (hN : 2 ≤ N)
    (Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ)
    (v₀ : Fin (N * N) → ℝ) :
    Set.Infinite { v : Fin (N * N) → ℝ | augmentedMatrix Φ *ᵥ v = augmentedMatrix Φ *ᵥ v₀ } :=
  infinite_mulVec_solutions_of_two_le_matrix hN (augmentedMatrix Φ) v₀

/-- Any Hermitian perturbation $\Delta$ whose parameter vector lies in $\ker(B)$ has zero
diagonal sum $\sum_\ell \Delta_{\ell\ell} = 0$ and zero trace. -/
theorem sum_popVec_eq_zero_of_ker_augmentedMatrix
    {Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ}
    (hΦ : Matrix.IsQuantumChannel Φ) {Δ : Matrix (Fin N) (Fin N) ℂ}
    (hker : stateParamVec Δ ∈ LinearMap.ker (Matrix.mulVecLin (augmentedMatrix Φ))) :
    ∑ ℓ : Fin N, popVec Δ ℓ = 0 := by
  have hmul : augmentedMatrix Φ *ᵥ stateParamVec Δ = 0 := by
    simpa [LinearMap.mem_ker] using hker
  rw [augmentedMatrix_mulVec_eq] at hmul
  simp only [stateParamVec_inl, stateParamVec_inr] at hmul
  have hsum :
      ∑ k : Fin N, (assignmentMatrix Φ *ᵥ popVec Δ + coherenceMatrix Φ *ᵥ cohVec Δ) k = 0 := by
    rw [hmul]
    simp
  simp only [Pi.add_apply, Finset.sum_add_distrib, Matrix.mulVec, dotProduct] at hsum
  have hA :
      ∑ k : Fin N, ∑ ℓ : Fin N, assignmentMatrix Φ k ℓ * popVec Δ ℓ = ∑ ℓ : Fin N, popVec Δ ℓ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [← Finset.sum_mul]
    simp only [assignmentMatrix_apply, sum_alphaCoeff_eq_one hΦ ℓ, one_mul]
  have hC :
      ∑ k : Fin N, ∑ j : Fin (N * (N - 1)), coherenceMatrix Φ k j * cohVec Δ j = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← Finset.sum_mul, sum_coherenceMatrix_col_eq_zero hΦ j, zero_mul]
  linarith

/-- Any Hermitian perturbation $\Delta$ in $\ker(B)$ is traceless. -/
theorem trace_eq_zero_of_ker_augmentedMatrix
    {Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ}
    (hΦ : Matrix.IsQuantumChannel Φ) {Δ : Matrix (Fin N) (Fin N) ℂ} (hΔ : Δ.IsHermitian)
    (hker : stateParamVec Δ ∈ LinearMap.ker (Matrix.mulVecLin (augmentedMatrix Φ))) :
    Δ.trace = 0 := by
  have hdiag : ∀ ℓ : Fin N, Δ ℓ ℓ = ((popVec Δ ℓ : ℝ) : ℂ) := fun ℓ ↦ by
    rw [popVec_apply]
    exact (Complex.conj_eq_iff_re.mp (by simpa [Complex.star_def] using hΔ.apply ℓ ℓ)).symm
  simp only [Matrix.trace, Matrix.diag_apply, hdiag, ← Complex.ofReal_sum,
    sum_popVec_eq_zero_of_ker_augmentedMatrix hΦ hker, Complex.ofReal_zero]

private lemma norm_star_dotProduct_mulVec_le (Δ : Matrix (Fin N) (Fin N) ℂ) (x : Fin N → ℂ) :
    ‖star x ⬝ᵥ (Δ *ᵥ x)‖ ≤ (∑ i : Fin N, ∑ j : Fin N, ‖Δ i j‖) * ∑ k : Fin N, ‖x k‖ ^ 2 := by
  have hterm : ∀ i j : Fin N, ‖star (x i) * Δ i j * x j‖ ≤ ‖Δ i j‖ * ∑ k : Fin N, ‖x k‖ ^ 2 := by
    intro i j
    have hi : ‖x i‖ ^ 2 ≤ ∑ k : Fin N, ‖x k‖ ^ 2 :=
      Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖x k‖) (Finset.mem_univ i)
    have hj : ‖x j‖ ^ 2 ≤ ∑ k : Fin N, ‖x k‖ ^ 2 :=
      Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖x k‖) (Finset.mem_univ j)
    have hij : ‖x i‖ * ‖x j‖ ≤ ∑ k : Fin N, ‖x k‖ ^ 2 := by
      have hsq : 2 * (‖x i‖ * ‖x j‖) ≤ ‖x i‖ ^ 2 + ‖x j‖ ^ 2 := by
        linarith [sq_nonneg (‖x i‖ - ‖x j‖)]
      linarith
    calc
      ‖star (x i) * Δ i j * x j‖ = ‖Δ i j‖ * (‖x i‖ * ‖x j‖) := by
        simp only [norm_mul, norm_star]
        ring
      _ ≤ ‖Δ i j‖ * ∑ k : Fin N, ‖x k‖ ^ 2 := mul_le_mul_of_nonneg_left hij (norm_nonneg _)
  calc
    ‖star x ⬝ᵥ (Δ *ᵥ x)‖ = ‖∑ i : Fin N, ∑ j : Fin N, star (x i) * Δ i j * x j‖ := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    _ ≤ ∑ i : Fin N, ‖∑ j : Fin N, star (x i) * Δ i j * x j‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin N, ∑ j : Fin N, ‖star (x i) * Δ i j * x j‖ :=
      Finset.sum_le_sum fun i _ ↦ norm_sum_le _ _
    _ ≤ ∑ i : Fin N, ∑ j : Fin N, ‖Δ i j‖ * ∑ k : Fin N, ‖x k‖ ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
    _ = (∑ i : Fin N, ∑ j : Fin N, ‖Δ i j‖) * ∑ k : Fin N, ‖x k‖ ^ 2 := by
      simp only [← Finset.sum_mul]

private lemma posSemidef_c_smul_one_add_smul {c : ℝ} (hc : 0 < c)
    {Δ : Matrix (Fin N) (Fin N) ℂ} (hΔ : Δ.IsHermitian) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, |t| ≤ ε →
      (c • (1 : Matrix (Fin N) (Fin N) ℂ) + t • Δ).PosSemidef := by
  let M : ℝ := 1 + ∑ i : Fin N, ∑ j : Fin N, ‖Δ i j‖
  have hM : 0 < M := by
    have hnn : 0 ≤ ∑ i : Fin N, ∑ j : Fin N, ‖Δ i j‖ :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith
  refine ⟨c / M, div_pos hc hM, fun t ht ↦ ?_⟩
  have hc1 : (c • (1 : Matrix (Fin N) (Fin N) ℂ)).IsHermitian :=
    isHermitian_real_smul Matrix.isHermitian_one
  have htΔ : (t • Δ).IsHermitian := isHermitian_real_smul hΔ
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hc1.add htΔ) fun x ↦ ?_
  have hH_im :
      (star x ⬝ᵥ ((c • (1 : Matrix (Fin N) (Fin N) ℂ) + t • Δ) *ᵥ x)).im = 0 :=
    (hc1.add htΔ).im_star_dotProduct_mulVec_self x
  have hone :
      (star x ⬝ᵥ ((c • (1 : Matrix (Fin N) (Fin N) ℂ)) *ᵥ x)).re =
        c * ∑ k : Fin N, ‖x k‖ ^ 2 := by
    simp only [Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul, Matrix.one_mulVec,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    congr 1
    simp only [dotProduct, Complex.re_sum, Pi.star_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hΔ_bound :
      |(star x ⬝ᵥ (Δ *ᵥ x)).re| ≤ M * ∑ k : Fin N, ‖x k‖ ^ 2 := by
    have h1 : |(star x ⬝ᵥ (Δ *ᵥ x)).re| ≤ ‖star x ⬝ᵥ (Δ *ᵥ x)‖ := Complex.abs_re_le_norm _
    have h2 := norm_star_dotProduct_mulVec_le Δ x
    have h3 : (∑ i : Fin N, ∑ j : Fin N, ‖Δ i j‖) * ∑ k : Fin N, ‖x k‖ ^ 2 ≤
        M * ∑ k : Fin N, ‖x k‖ ^ 2 := by
      refine mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) ?_
      exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  have ht_mul : |t| * M ≤ c := (le_div_iff₀ hM).mp ht
  have hsum_nn : 0 ≤ ∑ k : Fin N, ‖x k‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have htΔ_bound :
      -(t * (star x ⬝ᵥ (Δ *ᵥ x)).re) ≤ c * ∑ k : Fin N, ‖x k‖ ^ 2 := by
    calc
      -(t * (star x ⬝ᵥ (Δ *ᵥ x)).re) ≤ |t * (star x ⬝ᵥ (Δ *ᵥ x)).re| := neg_le_abs _
      _ = |t| * |(star x ⬝ᵥ (Δ *ᵥ x)).re| := abs_mul _ _
      _ ≤ |t| * (M * ∑ k : Fin N, ‖x k‖ ^ 2) := mul_le_mul_of_nonneg_left hΔ_bound (abs_nonneg _)
      _ = (|t| * M) * ∑ k : Fin N, ‖x k‖ ^ 2 := by ring
      _ ≤ c * ∑ k : Fin N, ‖x k‖ ^ 2 := mul_le_mul_of_nonneg_right ht_mul hsum_nn
  have hre : 0 ≤ (star x ⬝ᵥ ((c • (1 : Matrix (Fin N) (Fin N) ℂ) + t • Δ) *ᵥ x)).re := by
    rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re, hone, Matrix.smul_mulVec,
      dotProduct_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    linarith
  exact Complex.nonneg_iff.mpr ⟨hre, hH_im.symm⟩

private lemma exists_pos_sub_smul_one_posSemidef [Nonempty (Fin N)]
    {ρ₀ : Matrix (Fin N) (Fin N) ℂ} (hρ₀ : ρ₀.PosDef) :
    ∃ c : ℝ, 0 < c ∧ (ρ₀ - c • (1 : Matrix (Fin N) (Fin N) ℂ)).PosSemidef := by
  let c : ℝ := Finset.univ.inf' Finset.univ_nonempty hρ₀.1.eigenvalues
  have hc : 0 < c :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hρ₀.eigenvalues_pos i
  refine ⟨c, hc, ?_⟩
  have hspec := hρ₀.1.spectral_theorem
  have hc_conj :
      c • (1 : Matrix (Fin N) (Fin N) ℂ) =
        Unitary.conjStarAlgAut ℂ (Matrix (Fin N) (Fin N) ℂ) hρ₀.1.eigenvectorUnitary
          (Matrix.diagonal fun _ ↦ (c : ℂ)) := by
    have hdiag : Matrix.diagonal (fun _ : Fin N ↦ (c : ℂ)) = (c : ℂ) • 1 := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    rw [hdiag, map_smul, map_one]
    ext i j
    simp [Complex.real_smul]
  rw [hspec, hc_conj, ← map_sub]
  have hdiff :
      Matrix.diagonal (RCLike.ofReal ∘ hρ₀.1.eigenvalues) - Matrix.diagonal (fun _ ↦ (c : ℂ)) =
        Matrix.diagonal (fun i ↦ ((hρ₀.1.eigenvalues i - c : ℝ) : ℂ)) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hdiff, Unitary.conjStarAlgAut_apply]
  refine (Matrix.IsUnit.posSemidef_star_right_conjugate_iff (Unitary.isUnit_coe)).mpr ?_
  rw [Matrix.posSemidef_diagonal_iff]
  intro i
  have hle : c ≤ hρ₀.1.eigenvalues i := Finset.inf'_le _ (Finset.mem_univ i)
  exact Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr hle, rfl⟩

/-- For $N \ge 2$, any quantum channel $\Phi$, and any positive-definite density matrix $\rho_0$,
the physical solution set $\mathcal{P} \cap \{v \mid B v = z(\rho_0)\}$ is infinite. -/
theorem infinite_physical_solutions_of_posDef (hN : 2 ≤ N)
    {Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ}
    (hΦ : Matrix.IsQuantumChannel Φ) {ρ₀ : Matrix (Fin N) (Fin N) ℂ}
    (hρ₀ : ρ₀.IsDensityMatrix) (hρ₀_pd : ρ₀.PosDef) :
    Set.Infinite
      (physicalParamSet N ∩
        { v : Fin (N * N) → ℝ | augmentedMatrix Φ *ᵥ v = observedProb Φ ρ₀ }) := by
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  obtain ⟨w, hw_ker, hw_ne⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (ker_mulVecLin_ne_bot_of_two_le hN (augmentedMatrix Φ))
  let Δ_sa := (stateParamVec_linearEquiv N).symm w
  let Δ : Matrix (Fin N) (Fin N) ℂ := (Δ_sa : Matrix (Fin N) (Fin N) ℂ)
  have hΔ : Δ.IsHermitian := Matrix.isHermitian_iff_isSelfAdjoint.mpr Δ_sa.2
  have hΔ_vec : stateParamVec Δ = w := (stateParamVec_linearEquiv N).apply_symm_apply w
  have hΔ_ker : stateParamVec Δ ∈ LinearMap.ker (Matrix.mulVecLin (augmentedMatrix Φ)) := by
    rwa [hΔ_vec]
  have hΔ_tr : Δ.trace = 0 := trace_eq_zero_of_ker_augmentedMatrix hΦ hΔ hΔ_ker
  obtain ⟨c, hc, hρ₀_sub⟩ := exists_pos_sub_smul_one_posSemidef hρ₀_pd
  obtain ⟨ε, hε, hpert⟩ := posSemidef_c_smul_one_add_smul hc hΔ
  let f : ℝ → Fin (N * N) → ℝ := fun t ↦ stateParamVec ρ₀ + t • w
  have hinj : Function.Injective f := injective_add_smul (stateParamVec ρ₀) hw_ne
  have hIcc : (Set.Icc (-ε) ε).Infinite := Set.Icc_infinite (by linarith)
  refine (hIcc.image hinj.injOn).mono ?_
  rintro - ⟨t, ht, rfl⟩
  have ht_abs : |t| ≤ ε := abs_le.mpr ⟨ht.1, ht.2⟩
  have hpsd : (ρ₀ + t • Δ).PosSemidef := by
    have hsplit : ρ₀ + t • Δ = (ρ₀ - c • (1 : Matrix (Fin N) (Fin N) ℂ)) +
        (c • (1 : Matrix (Fin N) (Fin N) ℂ) + t • Δ) := by
      abel
    rw [hsplit]
    exact hρ₀_sub.add (hpert t ht_abs)
  have htr : (ρ₀ + t • Δ).trace = 1 := by
    rw [Matrix.trace_add, Matrix.trace_smul, hρ₀.trace, hΔ_tr, smul_zero, add_zero]
  have hdm : (ρ₀ + t • Δ).IsDensityMatrix := Matrix.isDensityMatrix_iff.mpr ⟨hpsd, htr⟩
  have hf_eq : f t = stateParamVec (ρ₀ + t • Δ) := by
    simp [f, stateParamVec_add, stateParamVec_smul, hΔ_vec]
  refine ⟨?_, ?_⟩
  · rw [hf_eq]
    exact stateParamVec_mem_physicalParamSet hdm
  · have hw0 : augmentedMatrix Φ *ᵥ w = 0 := by simpa [LinearMap.mem_ker] using hw_ker
    simp only [Set.mem_ofPred_eq, f, Matrix.mulVec_add, Matrix.mulVec_smul, hw0, smul_zero,
      add_zero]
    exact (observedProb_eq_augmentedMatrix_mulVec hΦ hρ₀.isHermitian).symm

/-- **Physical Underdeterminedness inside $\mathcal{P}$**: for $N \ge 2$ and any quantum channel
$\Phi$, there are infinitely many physical parameter vectors in $\mathcal{P}$ reproducing the
measurement probabilities of the maximally mixed state $N^{-1} \mathbb{1}$. -/
theorem infinite_physical_solutions_of_two_le (hN : 2 ≤ N)
    {Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ}
    (hΦ : Matrix.IsQuantumChannel Φ) :
    Set.Infinite
      (physicalParamSet N ∩
        { v : Fin (N * N) → ℝ |
          augmentedMatrix Φ *ᵥ v =
            observedProb Φ ((N : ℝ)⁻¹ • (1 : Matrix (Fin N) (Fin N) ℂ)) }) := by
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hdm : ((N : ℝ)⁻¹ • (1 : Matrix (Fin N) (Fin N) ℂ)).IsDensityMatrix := by
    simpa only [Fintype.card_fin] using
      (Matrix.isDensityMatrix_inv_card_smul_one (m := Fin N) (𝕜 := ℂ))
  have hpd : ((N : ℝ)⁻¹ • (1 : Matrix (Fin N) (Fin N) ℂ)).PosDef := by
    simpa only [Fintype.card_fin] using
      (Matrix.posDef_inv_card_smul_one (m := Fin N) (𝕜 := ℂ))
  exact infinite_physical_solutions_of_posDef hN hΦ hdm hpd

end Underdeterminedness

section VariationalProblem

variable {N : ℕ}

/-- **Existence of Variational Minimizers (General Norm)** (`\eqref{More tangible problem}`): for
any $N > 0$, vector $z \in \mathbb{R}^N$, matrix $B \in \mathbb{R}^{N \times N^2}$, and continuous
functional $\mathrm{nrm} : \mathbb{R}^N \to \mathbb{R}$, the problem
$\inf \{\mathrm{nrm}(z - B v) : v \in \mathcal{P}\}$ attains its minimum on $\mathcal{P}$. -/
theorem exists_isMinOn_physicalParamSet_of_continuous (hN : 0 < N)
    (z : Fin N → ℝ) (B : Matrix (Fin N) (Fin (N * N)) ℝ)
    {nrm : (Fin N → ℝ) → ℝ} (hnrm : Continuous nrm) :
    ∃ v ∈ physicalParamSet N,
      IsMinOn (fun w ↦ nrm (z - B *ᵥ w)) (physicalParamSet N) v := by
  have hres : Continuous (fun w : Fin (N * N) → ℝ ↦ z - B *ᵥ w) := by
    refine continuous_const.sub (continuous_pi fun k ↦ ?_)
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_apply j)
  exact (isCompact_physicalParamSet N).exists_isMinOn (physicalParamSet_nonempty hN)
    (hnrm.comp hres).continuousOn

/-- **Existence of Euclidean Least-Squares Minimizers** (`\eqref{More tangible problem}`): for any
$N > 0$, vector $z \in \mathbb{R}^N$, and matrix $B \in \mathbb{R}^{N \times N^2}$, there exists
$v^* \in \mathcal{P}$ minimizing the $\ell^2$ residual $\|z - B v\|_2$ on $\mathcal{P}$. -/
theorem exists_isMinOn_physicalParamSet (hN : 0 < N)
    (z : Fin N → ℝ) (B : Matrix (Fin N) (Fin (N * N)) ℝ) :
    ∃ v ∈ physicalParamSet N,
      IsMinOn (fun w ↦ ‖(WithLp.equiv 2 (Fin N → ℝ)).symm (z - B *ᵥ w)‖)
        (physicalParamSet N) v := by
  have hnrm : Continuous (fun x : Fin N → ℝ ↦ ‖(WithLp.equiv 2 (Fin N → ℝ)).symm x‖) := by
    simp_rw [WithLp.equiv_symm_apply]
    exact continuous_norm.comp (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin N ↦ ℝ))
  exact exists_isMinOn_physicalParamSet_of_continuous hN z B hnrm

/-- **Existence of Sup-Norm Minimizers** (`\eqref{More tangible problem}`): for any $N > 0$,
vector $z \in \mathbb{R}^N$, and matrix $B \in \mathbb{R}^{N \times N^2}$, there exists $v^* \in
\mathcal{P}$ minimizing the $\ell^\infty$ residual $\|z - B v\|_\infty$ on $\mathcal{P}$. -/
theorem exists_isMinOn_physicalParamSet_pi (hN : 0 < N)
    (z : Fin N → ℝ) (B : Matrix (Fin N) (Fin (N * N)) ℝ) :
    ∃ v ∈ physicalParamSet N,
      IsMinOn (fun w ↦ ‖z - B *ᵥ w‖) (physicalParamSet N) v :=
  exists_isMinOn_physicalParamSet_of_continuous hN z B continuous_norm

/-- On observed probabilities $z = \mathrm{observedProb}\,\Phi\,\rho$ from a Hermitian state $\rho$,
the Euclidean residual at $v^* = \mathrm{stateParamVec}\,\rho$ vanishes identically. -/
theorem euclidean_residual_stateParamVec_eq_zero
    {Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ}
    (hΦ : Matrix.IsQuantumChannel Φ) {ρ : Matrix (Fin N) (Fin N) ℂ} (hρ : ρ.IsHermitian) :
    ‖(WithLp.equiv 2 (Fin N → ℝ)).symm
      (observedProb Φ ρ - augmentedMatrix Φ *ᵥ stateParamVec ρ)‖ = 0 := by
  rw [← observedProb_eq_augmentedMatrix_mulVec hΦ hρ, sub_self, WithLp.equiv_symm_apply,
    WithLp.toLp_zero, norm_zero]

/-- On observed probabilities $z = \mathrm{observedProb}\,\Phi\,\rho$ from a physical state
$\rho$, $v^* = \mathrm{stateParamVec}\,\rho \in \mathcal{P}$ attains exact zero residual. -/
theorem isMinOn_stateParamVec_of_isDensityMatrix
    {Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ}
    (hΦ : Matrix.IsQuantumChannel Φ) {ρ : Matrix (Fin N) (Fin N) ℂ}
    (hρ : ρ.IsDensityMatrix) :
    IsMinOn
      (fun v ↦
        ‖(WithLp.equiv 2 (Fin N → ℝ)).symm (observedProb Φ ρ - augmentedMatrix Φ *ᵥ v)‖)
      (physicalParamSet N) (stateParamVec ρ) := by
  intro v _
  dsimp only
  rw [euclidean_residual_stateParamVec_eq_zero hΦ hρ.isHermitian]
  exact norm_nonneg _

/-- **Zero Attainment of the Variational Problem**: when $z = \mathrm{observedProb}\,\Phi\,\rho$
for a quantum channel $\Phi$ and density matrix $\rho$, the constrained infimum
$\inf \{ \|z - B v\|_2 : v \in \mathcal{P} \}$ equals $0$. -/
theorem variational_zero_of_isDensityMatrix
    {Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ}
    (hΦ : Matrix.IsQuantumChannel Φ) {ρ : Matrix (Fin N) (Fin N) ℂ}
    (hρ : ρ.IsDensityMatrix) :
    sInf { d : ℝ | ∃ v ∈ physicalParamSet N,
      d = ‖(WithLp.equiv 2 (Fin N → ℝ)).symm
        (observedProb Φ ρ - augmentedMatrix Φ *ᵥ v)‖ } = 0 := by
  let S : Set ℝ :=
    { d : ℝ | ∃ v ∈ physicalParamSet N,
      d = ‖(WithLp.equiv 2 (Fin N → ℝ)).symm (observedProb Φ ρ - augmentedMatrix Φ *ᵥ v)‖ }
  have hmem0 : (0 : ℝ) ∈ S :=
    ⟨stateParamVec ρ, stateParamVec_mem_physicalParamSet hρ,
      (euclidean_residual_stateParamVec_eq_zero hΦ hρ.isHermitian).symm⟩
  have hlb : ∀ d ∈ S, 0 ≤ d := by
    rintro d ⟨v, _, rfl⟩
    exact norm_nonneg _
  exact le_antisymm (csInf_le ⟨0, hlb⟩ hmem0) (le_csInf ⟨0, hmem0⟩ hlb)

end VariationalProblem

end Papers.arxiv_2512_13949
