module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oumarou Oumarou, Pauline J. Ollitrault,
   Cristian L. Cortes, Maximilian Scheurer, Robert M. Parrish, Christian Gogolin, "Molecular
   Properties from Quantum Krylov Subspace Diagonalization", arXiv:2501.05286,
   https://arxiv.org/abs/2501.05286, DOI: https://doi.org/10.1021/acs.jctc.5c00194. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_05286.Defs
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Quantum Krylov Subspaces, Hankel Structure, and Löwdin Orthonormalization

Formalization of Section 2.1 (`main.tex:160-239`), the Chebyshev-basis equivalence in Section 4
(`main.tex:513`), and the spectral-threshold overlap regularization in Section 5 (`main.tex:683`)
of *Molecular Properties from Quantum Krylov Subspace Diagonalization* (`arXiv:2501.05286`).

## Main results

* `polyKrylovSubspace_eq_krylovSubspace` and `chebyshevKrylovSubspace_eq_krylovSubspace`:
  any degree-graded polynomial basis (in particular Chebyshev polynomials `T_k`) spans the same
  Krylov subspace as the monomial basis (`main.tex:169`, `main.tex:513`).
* `krylovHam_eq_moment`, `krylovOverlap_eq_moment`, `krylovOverlap_eq_krylovHam_shift`,
  `krylovHam_isHankel`, `krylovOverlap_isHankel`, `card_hankel_index_sums`,
  `card_hankel_nonzero_index_sums`: moment representation, shift identity, Hankel structure,
  and linear `(2D - 1)` / `(2D - 2)` distinct entry counts (`main.tex:197-199`, `main.tex:226-237`).
* `overlapMatrix_posSemidef` and `overlapMatrix_posDef_iff_linearIndependent`: positivity and
  positive definiteness of the Krylov overlap matrix (`main.tex:200-201`).
* `lowdinSqrt_mul_conjTranspose`, `lowdinTransform_conjTranspose_mul_overlap_mul`,
  `canonical_eigenpair_iff_generalized`, `canonical_eigenvalue_eq_krylov_expectation`,
  `canonical_lowest_eigenvalue_le_rayleigh`: Löwdin canonical orthonormalization, equivalence
  of Eq. `eq:gen_eigen` and Eq. `eq:can_eig`, energy formula, and variational optimality
  (`main.tex:200-218`).
* `basisChange_generalizedEigenpair_iff`: congruence equivalence of generalized eigenproblems
  under invertible basis changes such as monomial-to-Chebyshev (`main.tex:513`).
* `thresholdRegularizedOverlap_posDef`: spectral-threshold regularization of `S̃` with cutoff
  `s > 0` yields a strictly positive definite overlap matrix (`main.tex:683`).
-/

public section

namespace Papers.arxiv_2501_05286

open Matrix Finset
open scoped ComplexOrder

/-! ### Polynomial and Chebyshev Krylov Basis Equivalence (`main.tex:169`, `main.tex:513`) -/

section BasisEquivalence

/-- Helper: every polynomial of degree `< D` lies in the span of any degree-graded family
`{p_k : k < D}` with `natDegree (p k) = k` and `p k ≠ 0`. -/
private lemma mem_span_of_natDegree_lt {D : ℕ} (p : Fin D → Polynomial ℂ)
    (hdeg : ∀ k : Fin D, (p k).natDegree = k.1) (hne : ∀ k : Fin D, p k ≠ 0) :
    ∀ m : ℕ, ∀ q : Polynomial ℂ, q.natDegree < m → m ≤ D →
      q ∈ Submodule.span ℂ (Set.range p) := by
  intro m
  induction m with
  | zero =>
    intro q hq _
    exact (Nat.not_lt_zero _ hq).elim
  | succ m ih =>
    intro q hq hmD
    by_cases hqm : q.natDegree < m
    · exact ih q hqm (Nat.le_of_succ_le hmD)
    · have hqeq : q.natDegree = m := by omega
      let k : Fin D := ⟨m, hmD⟩
      have hpk_ne : p k ≠ 0 := hne k
      have hpk_deg : (p k).natDegree = m := hdeg k
      have hlc_ne : (p k).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hpk_ne
      let c : ℂ := q.leadingCoeff / (p k).leadingCoeff
      let r : Polynomial ℂ := q - c • p k
      have hr_deg : r.natDegree < m ∨ r = 0 := by
        by_cases hr0 : r = 0
        · exact Or.inr hr0
        · left
          have hle : r.natDegree ≤ m := by
            refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
            exact max_le (le_of_eq hqeq)
              (le_trans (Polynomial.natDegree_smul_le _ _) (le_of_eq hpk_deg))
          have hqcoeff : q.coeff m = q.leadingCoeff := by
            rw [← hqeq, Polynomial.coeff_natDegree]
          have hpcoeff : (p k).coeff m = (p k).leadingCoeff := by
            rw [← hpk_deg, Polynomial.coeff_natDegree]
          have hcoeff : r.coeff m = 0 := by
            simp only [r, Polynomial.coeff_sub, Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul,
              c, hqcoeff, hpcoeff]
            field_simp [hlc_ne]
            ring
          have hne_deg : r.natDegree ≠ m := by
            intro heq
            have hlc0 : r.leadingCoeff = 0 := by
              rw [Polynomial.leadingCoeff, heq, hcoeff]
            exact Polynomial.leadingCoeff_ne_zero.mpr hr0 hlc0
          omega
      have hr_mem : r ∈ Submodule.span ℂ (Set.range p) := by
        rcases hr_deg with hlt | hr0
        · exact ih r hlt (Nat.le_of_succ_le hmD)
        · rw [hr0]; exact Submodule.zero_mem _
      have hpk_mem : p k ∈ Submodule.span ℂ (Set.range p) :=
        Submodule.subset_span ⟨k, rfl⟩
      have hsum : q = r + c • p k := by simp [r]
      rw [hsum]
      exact Submodule.add_mem _ hr_mem (Submodule.smul_mem _ c hpk_mem)

/-- Any degree-graded polynomial family `{p_k : 0 ≤ k < D}` with `deg(p_k) = k` spans the same
polynomial subspace as the monomials `{1, X, ..., X^{D-1}}`. -/
theorem span_poly_eq_span_monomials {D : ℕ} (p : Fin D → Polynomial ℂ)
    (hdeg : ∀ k : Fin D, (p k).natDegree = k.1) (hne : ∀ k : Fin D, p k ≠ 0) :
    Submodule.span ℂ (Set.range p) =
      Submodule.span ℂ (Set.range fun k : Fin D ↦ (Polynomial.X : Polynomial ℂ) ^ k.1) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    rw [Polynomial.as_sum_range_C_mul_X_pow (p k)]
    refine Submodule.sum_mem _ fun j hj ↦ ?_
    have hjlt : j < D := by
      have : j < (p k).natDegree + 1 := Finset.mem_range.mp hj
      have := hdeg k
      omega
    have hmem : (Polynomial.X : Polynomial ℂ) ^ j ∈
        Submodule.span ℂ (Set.range fun i : Fin D ↦ (Polynomial.X : Polynomial ℂ) ^ i.1) :=
      Submodule.subset_span ⟨⟨j, hjlt⟩, rfl⟩
    rw [← Polynomial.smul_eq_C_mul]
    exact Submodule.smul_mem _ _ hmem
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact mem_span_of_natDegree_lt p hdeg hne D (Polynomial.X ^ k.1) (by simp) le_rfl

/-- Applying a polynomial basis of increasing degree `deg(p_k) = k` to `H` and `|ψ₀⟩` spans the
exact same Krylov subspace as the monomial basis (`main.tex:169`). -/
theorem polyKrylovSubspace_eq_krylovSubspace {n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix n n ℂ) (ψ₀ : EuclideanSpace ℂ n) {D : ℕ} (p : Fin D → Polynomial ℂ)
    (hdeg : ∀ k : Fin D, (p k).natDegree = k.1) (hne : ∀ k : Fin D, p k ≠ 0) :
    polyKrylovSubspace H ψ₀ D p = krylovSubspace H ψ₀ D := by
  let L : Polynomial ℂ →ₗ[ℂ] EuclideanSpace ℂ n :=
    { toFun := polyKrylovState H ψ₀
      map_add' := polyKrylovState_add H ψ₀
      map_smul' := fun a q ↦ by simpa using polyKrylovState_smul H ψ₀ a q }
  have h1 : polyKrylovSubspace H ψ₀ D p = (Submodule.span ℂ (Set.range p)).map L := by
    rw [polyKrylovSubspace_eq_span, Submodule.map_span, ← Set.range_comp]
    rfl
  have h2 : krylovSubspace H ψ₀ D =
      (Submodule.span ℂ (Set.range fun k : Fin D ↦ (Polynomial.X : Polynomial ℂ) ^ k.1)).map L := by
    rw [krylovSubspace_eq_span, Submodule.map_span, ← Set.range_comp]
    congr 1
    ext v
    simp [L, polyKrylovState_X_pow]
  rw [h1, h2, span_poly_eq_span_monomials p hdeg hne]

/-- The Chebyshev Krylov basis `{T_k(H) |ψ₀⟩ : 0 ≤ k < D}` spans the same Krylov subspace as
the monomial basis `{H^k |ψ₀⟩ : 0 ≤ k < D}` (`main.tex:169`, `main.tex:513`). -/
theorem chebyshevKrylovSubspace_eq_krylovSubspace {n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix n n ℂ) (ψ₀ : EuclideanSpace ℂ n) (D : ℕ) :
    polyKrylovSubspace H ψ₀ D (fun k : Fin D ↦ Polynomial.Chebyshev.T ℂ (k.1 : ℤ)) =
      krylovSubspace H ψ₀ D := by
  apply polyKrylovSubspace_eq_krylovSubspace
  · intro k
    simp [Polynomial.Chebyshev.natDegree_T]
  · intro k
    exact Polynomial.Chebyshev.T_ne_zero (R := ℂ) (k.1 : ℤ)

end BasisEquivalence

/-! ### Overlap Matrix Positivity and Quadratic Forms (`main.tex:197-201`) -/

section OverlapPositivity

variable {n : Type*} [Fintype n]

/-- Quadratic form identity `⟨∑ c_i ψ_i, ∑ d_j ψ_j⟩ = cᴴ S̃ d`. -/
theorem inner_krylovCombination_eq_quadForm {D : ℕ} (ψ : Fin D → EuclideanSpace ℂ n)
    (c d : Fin D → ℂ) :
    inner ℂ (krylovCombination ψ c) (krylovCombination ψ d) =
      star c ⬝ᵥ (overlapMatrix ψ *ᵥ d) := by
  simp only [krylovCombination_eq_sum, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    dotProduct, Matrix.mulVec, Pi.star_apply, overlapMatrix_apply, mul_sum, Complex.star_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- The overlap matrix `S̃` is Hermitian. -/
theorem overlapMatrix_isHermitian {D : ℕ} (ψ : Fin D → EuclideanSpace ℂ n) :
    (overlapMatrix ψ).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, overlapMatrix_apply, RCLike.star_def]
  rw [inner_conj_symm]

/-- The overlap matrix `S̃` is positive semidefinite (`main.tex:201`). -/
theorem overlapMatrix_posSemidef {D : ℕ} (ψ : Fin D → EuclideanSpace ℂ n) :
    (overlapMatrix ψ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨overlapMatrix_isHermitian ψ, fun c ↦ ?_⟩
  rw [← inner_krylovCombination_eq_quadForm ψ c c, inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.le_def,
    Complex.zero_re, Complex.zero_im, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨sq_nonneg _, rfl⟩

/-- The overlap matrix `S̃` is positive definite if and only if the Krylov basis vectors `{ψ_i}`
are linearly independent (`main.tex:201`). -/
theorem overlapMatrix_posDef_iff_linearIndependent {D : ℕ} (ψ : Fin D → EuclideanSpace ℂ n) :
    (overlapMatrix ψ).PosDef ↔ LinearIndependent ℂ ψ := by
  constructor
  · intro hPos
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hne
    have hc_ne : c ≠ 0 := by
      intro h0
      exact hne fun i ↦ congrFun h0 i
    have hpos := hPos.re_dotProduct_pos hc_ne
    have hzero : star c ⬝ᵥ (overlapMatrix ψ *ᵥ c) = 0 := by
      rw [← inner_krylovCombination_eq_quadForm ψ c c, krylovCombination_eq_sum, hc,
        inner_zero_left]
    rw [hzero] at hpos
    simp at hpos
  · intro hli
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨overlapMatrix_isHermitian ψ, fun c hc ↦ ?_⟩
    rw [← inner_krylovCombination_eq_quadForm ψ c c, inner_self_eq_norm_sq_to_K,
      RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow]
    have hvne : krylovCombination ψ c ≠ 0 := by
      intro hzero
      rw [krylovCombination_eq_sum] at hzero
      exact hc (funext (Fintype.linearIndependent_iff.mp hli c hzero))
    have hnorm : 0 < ‖krylovCombination ψ c‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hvne)
    rw [Complex.lt_def, Complex.zero_re, Complex.zero_im, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨hnorm, rfl⟩

end OverlapPositivity

/-! ### Moment Identities, Hermiticity, and Hankel Structure (`main.tex:197-237`) -/

section MomentAndHankel

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Helper: adjoint of `toEuclideanCLM H` for Hermitian `H`. -/
private lemma inner_toEuclideanCLM_hermitian {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (x y : EuclideanSpace ℂ n) :
    inner ℂ (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H x) y =
      inner ℂ x (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H y) := by
  rw [← ContinuousLinearMap.adjoint_inner_right, Matrix.adjoint_toEuclideanCLM, hH.eq]

/-- Helper: `H^k` is Hermitian whenever `H` is Hermitian. -/
private lemma isHermitian_pow {H : Matrix n n ℂ} (hH : H.IsHermitian) (k : ℕ) :
    (H ^ k).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_pow, hH.eq]

/-- Moment identity `H̃_{ij} = ⟨ψ₀ | H^{i+j+1} | ψ₀⟩` for a Hermitian Hamiltonian
(`main.tex:197`). -/
theorem krylovHam_eq_moment {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (ψ₀ : EuclideanSpace ℂ n) (D : ℕ) (i j : Fin D) :
    krylovHam H ψ₀ D i j =
      inner ℂ ψ₀ (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (H ^ (i.1 + j.1 + 1)) ψ₀) := by
  rw [krylovHam_apply, krylovState_eq_pow_apply, krylovState_eq_pow_apply,
    inner_toEuclideanCLM_hermitian (isHermitian_pow hH i.1)]
  have hmul : Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (H ^ i.1)
      (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H
        (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (H ^ j.1) ψ₀)) =
      Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (H ^ (i.1 + j.1 + 1)) ψ₀ := by
    have hpow : H ^ i.1 * H * H ^ j.1 = H ^ (i.1 + j.1 + 1) := by
      rw [← pow_succ, ← pow_add]
      congr 1
      omega
    rw [← hpow, map_mul, map_mul]
    rfl
  rw [hmul]

/-- Moment identity `S̃_{ij} = ⟨ψ₀ | H^{i+j} | ψ₀⟩` for a Hermitian Hamiltonian
(`main.tex:198`). -/
theorem krylovOverlap_eq_moment {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (ψ₀ : EuclideanSpace ℂ n) (D : ℕ) (i j : Fin D) :
    krylovOverlap H ψ₀ D i j =
      inner ℂ ψ₀ (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (H ^ (i.1 + j.1)) ψ₀) := by
  rw [krylovOverlap_apply, krylovState_eq_pow_apply, krylovState_eq_pow_apply,
    inner_toEuclideanCLM_hermitian (isHermitian_pow hH i.1)]
  have hmul : Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (H ^ i.1)
      (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (H ^ j.1) ψ₀) =
      Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (H ^ (i.1 + j.1)) ψ₀ := by
    rw [pow_add, map_mul]
    rfl
  rw [hmul]

/-- Shift relation `S̃_{i, j} = H̃_{i, j - 1}` for `j ≥ 1` (`main.tex:198`). -/
theorem krylovOverlap_eq_krylovHam_shift {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (ψ₀ : EuclideanSpace ℂ n) (D : ℕ) (i j : Fin D) (hj : 0 < j.1) :
    krylovOverlap H ψ₀ D i j = krylovHam H ψ₀ D i ⟨j.1 - 1, by omega⟩ := by
  rw [krylovOverlap_eq_moment hH, krylovHam_eq_moment hH]
  have hexp : i.1 + j.1 = i.1 + (j.1 - 1) + 1 := by omega
  dsimp only
  rw [hexp]

/-- Entry `S̃_{0,0} = ‖ψ₀‖²` (and `1` for normalized `ψ₀`, `main.tex:236`). -/
theorem krylovOverlap_zero_zero (H : Matrix n n ℂ) (ψ₀ : EuclideanSpace ℂ n) {D : ℕ}
    (hD : 0 < D) :
    krylovOverlap H ψ₀ D ⟨0, hD⟩ ⟨0, hD⟩ = ((‖ψ₀‖ ^ 2 : ℝ) : ℂ) := by
  rw [krylovOverlap_apply]
  simp [krylovState_zero]

/-- For a Hermitian Hamiltonian, `H̃` is a Hankel matrix (`main.tex:226`). -/
theorem krylovHam_isHankel {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (ψ₀ : EuclideanSpace ℂ n) (D : ℕ) :
    IsHankel (krylovHam H ψ₀ D) := by
  rw [isHankel_iff]
  intro i₁ j₁ i₂ j₂ hij
  rw [krylovHam_eq_moment hH, krylovHam_eq_moment hH, hij]

/-- The monomial Krylov overlap matrix `S̃` is a Hankel matrix (`main.tex:226`). -/
theorem krylovOverlap_isHankel {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (ψ₀ : EuclideanSpace ℂ n) (D : ℕ) :
    IsHankel (krylovOverlap H ψ₀ D) := by
  rw [isHankel_iff]
  intro i₁ j₁ i₂ j₂ hij
  rw [krylovOverlap_eq_moment hH, krylovOverlap_eq_moment hH, hij]

/-- A `D × D` Hankel matrix (`D ≥ 1`) is completely determined by `2D - 1` distinct anti-diagonal
sums `i + j ∈ {0, ..., 2D - 2}` (`main.tex:236`). -/
theorem card_hankel_index_sums {D : ℕ} (hD : 0 < D) :
    (Finset.univ.image fun p : Fin D × Fin D ↦ p.1.1 + p.2.1).card = 2 * D - 1 := by
  have hEq : (Finset.univ.image fun p : Fin D × Fin D ↦ p.1.1 + p.2.1) =
      Finset.range (2 * D - 1) := by
    ext k
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range, Prod.exists]
    constructor
    · rintro ⟨i, j, rfl⟩
      omega
    · intro hk
      by_cases hkD : k < D
      · exact ⟨⟨k, hkD⟩, ⟨0, hD⟩, by simp⟩
      · exact ⟨⟨D - 1, by omega⟩, ⟨k - (D - 1), by omega⟩, by dsimp; omega⟩
  rw [hEq, Finset.card_range]

/-- Fixing `S̃_{0,0} = 1`, the remaining entries of `S̃` are determined by `2D - 2` distinct
nonzero sums `i + j ∈ {1, ..., 2D - 2}` (`main.tex:236`). -/
theorem card_hankel_nonzero_index_sums {D : ℕ} (hD : 0 < D) :
    ((Finset.univ.image fun p : Fin D × Fin D ↦ p.1.1 + p.2.1).erase 0).card = 2 * D - 2 := by
  have hmem : (0 : ℕ) ∈ Finset.univ.image fun p : Fin D × Fin D ↦ p.1.1 + p.2.1 :=
    Finset.mem_image.mpr ⟨(⟨0, hD⟩, ⟨0, hD⟩), Finset.mem_univ _, by simp⟩
  rw [Finset.card_erase_of_mem hmem, card_hankel_index_sums hD]
  omega

/-- Every moment `⟨ψ₀ | H^k | ψ₀⟩` of a Hermitian Hamiltonian is real, so `H̃` and `S̃` have real
entries (`main.tex:197-198`, `main.tex:442`). -/
theorem krylovMoment_im_eq_zero {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (ψ₀ : EuclideanSpace ℂ n) (k : ℕ) :
    (inner ℂ ψ₀ (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (H ^ k) ψ₀)).im = 0 := by
  have hconj : starRingEnd ℂ (inner ℂ ψ₀ (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (H ^ k) ψ₀)) =
      inner ℂ ψ₀ (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (H ^ k) ψ₀) := by
    rw [inner_conj_symm, inner_toEuclideanCLM_hermitian (isHermitian_pow hH k)]
  have := congrArg Complex.im hconj
  simp only [Complex.conj_im] at this
  linarith

/-- Quadratic form identity `⟨∑ c_i ψ_i, H (∑ d_j ψ_j)⟩ = cᴴ H̃ d`. -/
theorem inner_krylovCombination_ham_eq_quadForm {D : ℕ} (H : Matrix n n ℂ)
    (ψ : Fin D → EuclideanSpace ℂ n) (c d : Fin D → ℂ) :
    inner ℂ (krylovCombination ψ c)
        (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H (krylovCombination ψ d)) =
      star c ⬝ᵥ (projectedHam H ψ *ᵥ d) := by
  simp only [krylovCombination_eq_sum, map_sum, map_smul, sum_inner, inner_sum, inner_smul_left,
    inner_smul_right, dotProduct, Matrix.mulVec, Pi.star_apply, projectedHam_apply, mul_sum,
    Complex.star_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- The projected Hamiltonian `H̃` of a Hermitian operator `H` is Hermitian. -/
theorem projectedHam_isHermitian {D : ℕ} {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (ψ : Fin D → EuclideanSpace ℂ n) :
    (projectedHam H ψ).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, projectedHam_apply, RCLike.star_def]
  rw [inner_conj_symm, inner_toEuclideanCLM_hermitian hH]

/-- Ritz-Galerkin characterization of generalized eigenpairs of `(H̃, S̃)` (`main.tex:192`). -/
theorem isGeneralizedEigenpair_iff_ritz {D : ℕ} (H : Matrix n n ℂ)
    (ψ : Fin D → EuclideanSpace ℂ n) (E : ℝ) (c : Fin D → ℂ) :
    IsGeneralizedEigenpair (projectedHam H ψ) (overlapMatrix ψ) E c ↔
      ∀ i : Fin D,
        inner ℂ (ψ i)
          (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H (krylovCombination ψ c) -
            (E : ℂ) • krylovCombination ψ c) = 0 := by
  rw [isGeneralizedEigenpair_iff, funext_iff]
  refine forall_congr' fun i ↦ ?_
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, projectedHam_apply,
    overlapMatrix_apply, krylovCombination_eq_sum, map_sum, map_smul, inner_sub_right,
    inner_smul_right, inner_sum, mul_sum, sub_eq_zero]
  simp only [mul_comm]

/-- Energy expectation formula `E_m = cᴴ H̃ c = ∑_{i,j} (c_i)* c_j H̃_{ij}` for a normalized
generalized eigenpair (`main.tex:216`). -/
theorem eigenvalue_eq_quadForm {m : Type*} [Fintype m] {H S : Matrix m m ℂ} {E : ℝ} {c : m → ℂ}
    (heig : IsGeneralizedEigenpair H S E c) (hnorm : star c ⬝ᵥ (S *ᵥ c) = 1) :
    (E : ℂ) = ∑ i : m, ∑ j : m, star (c i) * c j * H i j := by
  have heig' : H *ᵥ c = (E : ℂ) • (S *ᵥ c) := (isGeneralizedEigenpair_iff H S E c).mp heig
  have h1 : star c ⬝ᵥ (H *ᵥ c) = (E : ℂ) := by
    rw [heig', dotProduct_smul, hnorm, smul_eq_mul, mul_one]
  rw [← h1]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Real-coefficient specialization of Eq. (`main.tex:216`): `E_m = ∑_{i,j} c_i c_j Re(H̃_{ij})`. -/
theorem eigenvalue_eq_real_quadForm {m : Type*} [Fintype m] {H S : Matrix m m ℂ} {E : ℝ}
    {c : m → ℝ}
    (heig : IsGeneralizedEigenpair H S E (fun i ↦ (c i : ℂ)))
    (hnorm : star (fun i ↦ (c i : ℂ)) ⬝ᵥ (S *ᵥ (fun i ↦ (c i : ℂ))) = 1) :
    E = ∑ i : m, ∑ j : m, c i * c j * (H i j).re := by
  have h := congrArg Complex.re (eigenvalue_eq_quadForm heig hnorm)
  simpa [Complex.ofReal_re, Complex.re_sum, Complex.star_def, mul_assoc] using h

end MomentAndHankel

/-! ### Löwdin Canonical Orthonormalization and Variational Optimality (`main.tex:200-218`) -/

section Lowdin

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Helper: right inverse of a square matrix implies `IsUnit`. -/
private lemma isUnit_of_mul_eq_one_matrix {A B : Matrix m m ℂ} (h : A * B = 1) : IsUnit A := by
  rw [Matrix.isUnit_iff_isUnit_det]
  exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one
    (by rw [← Matrix.det_mul, h, Matrix.det_one]))

/-- Helper: left inverse of a square matrix implies `IsUnit`. -/
private lemma isUnit_of_mul_eq_one_right_matrix {A B : Matrix m m ℂ} (h : A * B = 1) :
    IsUnit B := by
  rw [Matrix.isUnit_iff_isUnit_det]
  exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul_eq_one
    (by rw [← Matrix.det_mul, h, Matrix.det_one]))

/-- Spectral square-root factorization `S = (U √Λ)(U √Λ)ᴴ` for positive semidefinite `S`
(`main.tex:201`). -/
theorem lowdinSqrt_mul_conjTranspose {S : Matrix m m ℂ} (hS : S.PosSemidef) :
    lowdinSqrt hS.isHermitian * (lowdinSqrt hS.isHermitian)ᴴ = S := by
  have hnonneg : ∀ i, 0 ≤ hS.isHermitian.eigenvalues i := hS.eigenvalues_nonneg
  rw [lowdinSqrt_eq, Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose]
  have hdiag :
      Matrix.diagonal (fun i ↦ (Real.sqrt (hS.isHermitian.eigenvalues i) : ℂ)) *
        Matrix.diagonal (star fun i ↦ (Real.sqrt (hS.isHermitian.eigenvalues i) : ℂ)) =
      Matrix.diagonal (RCLike.ofReal ∘ hS.isHermitian.eigenvalues) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    simp only [Pi.star_apply, RCLike.star_def, Complex.conj_ofReal, Function.comp_apply,
      RCLike.ofReal_eq_complex_ofReal]
    norm_cast
    exact Real.mul_self_sqrt (hnonneg i)
  calc
    (hS.isHermitian.eigenvectorUnitary : Matrix m m ℂ) *
        Matrix.diagonal (fun i ↦ (Real.sqrt (hS.isHermitian.eigenvalues i) : ℂ)) *
        (Matrix.diagonal (star fun i ↦ (Real.sqrt (hS.isHermitian.eigenvalues i) : ℂ)) *
          (hS.isHermitian.eigenvectorUnitary : Matrix m m ℂ)ᴴ)
      = (hS.isHermitian.eigenvectorUnitary : Matrix m m ℂ) *
          (Matrix.diagonal (fun i ↦ (Real.sqrt (hS.isHermitian.eigenvalues i) : ℂ)) *
            Matrix.diagonal (star fun i ↦ (Real.sqrt (hS.isHermitian.eigenvalues i) : ℂ))) *
          (hS.isHermitian.eigenvectorUnitary : Matrix m m ℂ)ᴴ := by
          simp only [Matrix.mul_assoc]
    _ = (hS.isHermitian.eigenvectorUnitary : Matrix m m ℂ) *
          Matrix.diagonal (RCLike.ofReal ∘ hS.isHermitian.eigenvalues) *
          (hS.isHermitian.eigenvectorUnitary : Matrix m m ℂ)ᴴ := by rw [hdiag]
    _ = S := by
      have hspec := hS.isHermitian.spectral_theorem
      simpa [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using hspec.symm

/-- Canonical orthonormalization identity `Xᴴ S X = I` for `X = U √Λ⁻¹` when `S` is positive
definite (`main.tex:201-204`). -/
theorem lowdinTransform_conjTranspose_mul_overlap_mul {S : Matrix m m ℂ} (hS : S.PosDef) :
    (lowdinTransform hS.isHermitian)ᴴ * S * lowdinTransform hS.isHermitian = 1 := by
  have hpos : ∀ i, 0 < hS.isHermitian.eigenvalues i := hS.eigenvalues_pos
  have hU_mul : (hS.isHermitian.eigenvectorUnitary : Matrix m m ℂ)ᴴ *
      (hS.isHermitian.eigenvectorUnitary : Matrix m m ℂ) = 1 := by
    have := Unitary.coe_star_mul_self hS.isHermitian.eigenvectorUnitary
    simpa [star_eq_conjTranspose] using this
  have hSspec : S = (hS.isHermitian.eigenvectorUnitary : Matrix m m ℂ) *
      Matrix.diagonal (RCLike.ofReal ∘ hS.isHermitian.eigenvalues) *
      (hS.isHermitian.eigenvectorUnitary : Matrix m m ℂ)ᴴ := by
    simpa [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using
      hS.isHermitian.spectral_theorem
  rw [lowdinTransform_eq, Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose]
  let Dinv : Matrix m m ℂ :=
    Matrix.diagonal (fun i ↦ ((Real.sqrt (hS.isHermitian.eigenvalues i))⁻¹ : ℂ))
  let DinvStar : Matrix m m ℂ :=
    Matrix.diagonal (star fun i ↦ ((Real.sqrt (hS.isHermitian.eigenvalues i))⁻¹ : ℂ))
  let Umat : Matrix m m ℂ := hS.isHermitian.eigenvectorUnitary
  have hsub : DinvStar * Umatᴴ * S * (Umat * Dinv) =
      DinvStar * Umatᴴ *
        (Umat * Matrix.diagonal (RCLike.ofReal ∘ hS.isHermitian.eigenvalues) * Umatᴴ) *
        (Umat * Dinv) := by
    exact congrArg (fun M ↦ DinvStar * Umatᴴ * M * (Umat * Dinv)) hSspec
  change DinvStar * Umatᴴ * S * (Umat * Dinv) = 1
  rw [hsub]
  have hmid :
      DinvStar * Umatᴴ *
          (Umat * Matrix.diagonal (RCLike.ofReal ∘ hS.isHermitian.eigenvalues) * Umatᴴ) *
          (Umat * Dinv) =
        DinvStar * Matrix.diagonal (RCLike.ofReal ∘ hS.isHermitian.eigenvalues) * Dinv := by
    calc
      _ = DinvStar * (Umatᴴ * Umat) *
            Matrix.diagonal (RCLike.ofReal ∘ hS.isHermitian.eigenvalues) *
            (Umatᴴ * Umat) * Dinv := by
              simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU_mul, Matrix.mul_one, Matrix.mul_one]
  rw [hmid]
  dsimp only [DinvStar, Dinv]
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  rw [← Matrix.diagonal_one]
  congr 1
  ext i
  simp only [Pi.star_apply, RCLike.star_def, Function.comp_apply,
    RCLike.ofReal_eq_complex_ofReal]
  rw [← Complex.ofReal_inv, Complex.conj_ofReal]
  have hsq : Real.sqrt (hS.isHermitian.eigenvalues i) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (hpos i))
  have hmul : (Real.sqrt (hS.isHermitian.eigenvalues i))⁻¹ * hS.isHermitian.eigenvalues i *
      (Real.sqrt (hS.isHermitian.eigenvalues i))⁻¹ = 1 := by
    have h1 : (Real.sqrt (hS.isHermitian.eigenvalues i))⁻¹ *
        (Real.sqrt (hS.isHermitian.eigenvalues i) * Real.sqrt (hS.isHermitian.eigenvalues i)) *
        (Real.sqrt (hS.isHermitian.eigenvalues i))⁻¹ = 1 := by
      field_simp [hsq]
    rwa [Real.mul_self_sqrt (le_of_lt (hpos i))] at h1
  exact_mod_cast hmul

/-- Invertibility of `(lowdinTransform hS.isHermitian)ᴴ` when `S` is positive definite. -/
theorem lowdinTransform_conjTranspose_isUnit {S : Matrix m m ℂ} (hS : S.PosDef) :
    IsUnit (lowdinTransform hS.isHermitian)ᴴ :=
  isUnit_of_mul_eq_one_matrix (B := S * lowdinTransform hS.isHermitian) (by
    rw [← Matrix.mul_assoc]
    exact lowdinTransform_conjTranspose_mul_overlap_mul hS)

/-- Invertibility of `lowdinTransform hS.isHermitian` when `S` is positive definite. -/
theorem lowdinTransform_isUnit {S : Matrix m m ℂ} (hS : S.PosDef) :
    IsUnit (lowdinTransform hS.isHermitian) :=
  isUnit_of_mul_eq_one_right_matrix (A := (lowdinTransform hS.isHermitian)ᴴ * S)
    (lowdinTransform_conjTranspose_mul_overlap_mul hS)

/-- The canonical orthonormalized Hamiltonian `Xᴴ H X` is Hermitian whenever `H` is Hermitian. -/
theorem canonicalKrylovHam_isHermitian {H S : Matrix m m ℂ} (hH : H.IsHermitian)
    (hS : S.IsHermitian) :
    (canonicalKrylovHam H hS).IsHermitian := by
  rw [canonicalKrylovHam_eq, Matrix.IsHermitian, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hH.eq, Matrix.mul_assoc]

/-- Equivalence between the canonical eigenvalue problem Eq. `eq:can_eig` (`main.tex:204`) and the
generalized eigenvalue problem Eq. `eq:gen_eigen` (`main.tex:192`) via `c = X y`
(`main.tex:214`). -/
theorem canonical_eigenpair_iff_generalized {H S : Matrix m m ℂ} (hS : S.PosDef)
    (E : ℝ) (y : m → ℂ) :
    canonicalKrylovHam H hS.isHermitian *ᵥ y = (E : ℂ) • y ↔
      IsGeneralizedEigenpair H S E (lowdinTransform hS.isHermitian *ᵥ y) := by
  rw [isGeneralizedEigenpair_iff, canonicalKrylovHam_eq]
  have hXunit := lowdinTransform_conjTranspose_isUnit hS
  have hXSX := lowdinTransform_conjTranspose_mul_overlap_mul hS
  have hmul_eq : ∀ u v : m → ℂ,
      (lowdinTransform hS.isHermitian)ᴴ *ᵥ u = (lowdinTransform hS.isHermitian)ᴴ *ᵥ v ↔
        u = v := by
    intro u v
    constructor
    · intro h
      rcases hXunit with ⟨U, hU⟩
      have h' : (U : Matrix m m ℂ) *ᵥ u = (U : Matrix m m ℂ) *ᵥ v := by simpa [hU] using h
      have h'' := congrArg (fun w ↦ ((U⁻¹ : (Matrix m m ℂ)ˣ) : Matrix m m ℂ) *ᵥ w) h'
      simpa [Matrix.mulVec_mulVec] using h''
    · intro h; rw [h]
  have hLHS :
      ((lowdinTransform hS.isHermitian)ᴴ * H * lowdinTransform hS.isHermitian) *ᵥ y =
        (lowdinTransform hS.isHermitian)ᴴ *ᵥ (H *ᵥ (lowdinTransform hS.isHermitian *ᵥ y)) := by
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hRHS :
      (lowdinTransform hS.isHermitian)ᴴ *ᵥ
          ((E : ℂ) • (S *ᵥ (lowdinTransform hS.isHermitian *ᵥ y))) =
        (E : ℂ) • y := by
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hXSX, Matrix.one_mulVec]
  rw [hLHS, ← hRHS, hmul_eq]

/-- For a unit eigenvector `y` of the canonical Hamiltonian `Xᴴ H X`, the transformed vector
`c = X y` satisfies `cᴴ S c = 1` and `E = ∑_{i,j} (c_i)* c_j H_{ij}` (`main.tex:214-217`). -/
theorem canonical_eigenvalue_eq_krylov_expectation {H S : Matrix m m ℂ} (hS : S.PosDef)
    {E : ℝ} {y : m → ℂ}
    (hy : canonicalKrylovHam H hS.isHermitian *ᵥ y = (E : ℂ) • y)
    (hynorm : star y ⬝ᵥ y = 1) :
    let c := lowdinTransform hS.isHermitian *ᵥ y
    star c ⬝ᵥ (S *ᵥ c) = 1 ∧ (E : ℂ) = ∑ i : m, ∑ j : m, star (c i) * c j * H i j := by
  intro c
  have hc_norm : star c ⬝ᵥ (S *ᵥ c) = 1 := by
    simp only [c]
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      lowdinTransform_conjTranspose_mul_overlap_mul hS, Matrix.vecMul_one]
    exact hynorm
  have heig : IsGeneralizedEigenpair H S E c :=
    (canonical_eigenpair_iff_generalized hS E y).mp hy
  exact ⟨hc_norm, eigenvalue_eq_quadForm heig hc_norm⟩

/-- Variational characterization: every eigenvalue lower bound `E₀` on the canonical Hamiltonian
`Xᴴ H̃ X` satisfies `E₀ ≤ Re ⟨v, H v⟩ / ‖v‖²` for every nonzero vector `v = ∑ c_i ψ_i` in the
Krylov subspace (`main.tex:201`). -/
theorem canonical_lowest_eigenvalue_le_rayleigh {n : Type*} [Fintype n] [DecidableEq n] {D : ℕ}
    {H : Matrix n n ℂ} (hH : H.IsHermitian) {ψ : Fin D → EuclideanSpace ℂ n}
    (hS : (overlapMatrix ψ).PosDef)
    {E₀ : ℝ}
    (hE₀ : ∀ i : Fin D,
      E₀ ≤ (canonicalKrylovHam_isHermitian (projectedHam_isHermitian hH ψ)
        hS.isHermitian).eigenvalues i)
    (c : Fin D → ℂ) (hc : c ≠ 0) :
    E₀ ≤ (inner ℂ (krylovCombination ψ c)
        (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H (krylovCombination ψ c))).re /
      ‖krylovCombination ψ c‖ ^ 2 := by
  let Hcan := canonicalKrylovHam (projectedHam H ψ) hS.isHermitian
  have hHcan : Hcan.IsHermitian :=
    canonicalKrylovHam_isHermitian (projectedHam_isHermitian hH ψ) hS.isHermitian
  let X := lowdinTransform hS.isHermitian
  rcases lowdinTransform_isUnit hS with ⟨U, hU⟩
  let y : Fin D → ℂ := ((U⁻¹ : (Matrix (Fin D) (Fin D) ℂ)ˣ) : Matrix (Fin D) (Fin D) ℂ) *ᵥ c
  have hXy : X *ᵥ y = c := by
    simp only [X, y, ← hU, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
  have hnorm_c : ((‖krylovCombination ψ c‖ ^ 2 : ℝ) : ℂ) = star c ⬝ᵥ (overlapMatrix ψ *ᵥ c) := by
    rw [← inner_krylovCombination_eq_quadForm, inner_self_eq_norm_sq_to_K,
      RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]
  have hnorm_eq : ‖krylovCombination ψ c‖ ^ 2 = (star y ⬝ᵥ y).re := by
    have h2 : star c ⬝ᵥ (overlapMatrix ψ *ᵥ c) = star y ⬝ᵥ y := by
      rw [← hXy, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
        Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
        lowdinTransform_conjTranspose_mul_overlap_mul hS, Matrix.vecMul_one]
    have hre := congrArg Complex.re (hnorm_c.trans h2)
    rw [Complex.ofReal_re] at hre
    exact hre
  have hnum_eq :
      (inner ℂ (krylovCombination ψ c)
          (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H (krylovCombination ψ c))).re =
        (star y ⬝ᵥ (Hcan *ᵥ y)).re := by
    rw [inner_krylovCombination_ham_eq_quadForm]
    congr 1
    rw [← hXy, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
    simp only [Hcan, canonicalKrylovHam_eq, X, Matrix.dotProduct_mulVec]
  have hvpos : 0 < ‖krylovCombination ψ c‖ ^ 2 := by
    have hpos := hS.re_dotProduct_pos hc
    have hre := congrArg Complex.re hnorm_c
    rw [Complex.ofReal_re] at hre
    rw [hre]
    exact hpos
  rw [le_div_iff₀ hvpos, hnum_eq, hnorm_eq]
  let V : Matrix (Fin D) (Fin D) ℂ := hHcan.eigenvectorUnitary
  let z : Fin D → ℂ := Vᴴ *ᵥ y
  have hVz : V *ᵥ z = y := by
    simp only [z, Matrix.mulVec_mulVec]
    have hVV : V * Vᴴ = 1 := by
      simpa [V, star_eq_conjTranspose] using Unitary.coe_mul_star_self hHcan.eigenvectorUnitary
    rw [hVV, Matrix.one_mulVec]
  have hspec : Hcan = V * Matrix.diagonal (RCLike.ofReal ∘ hHcan.eigenvalues) * Vᴴ := by
    simpa [V, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using hHcan.spectral_theorem
  have hquad_z :
      star y ⬝ᵥ (Hcan *ᵥ y) = ∑ i : Fin D, (hHcan.eigenvalues i : ℂ) * (star (z i) * z i) := by
    conv_lhs => rw [hspec]
    calc
      star y ⬝ᵥ ((V * Matrix.diagonal (RCLike.ofReal ∘ hHcan.eigenvalues) * Vᴴ) *ᵥ y)
        = star y ⬝ᵥ (V *ᵥ (Matrix.diagonal (RCLike.ofReal ∘ hHcan.eigenvalues) *ᵥ z)) := by
            simp only [z, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = (star y ᵥ* V) ⬝ᵥ (Matrix.diagonal (RCLike.ofReal ∘ hHcan.eigenvalues) *ᵥ z) := by
            rw [Matrix.dotProduct_mulVec]
      _ = star z ⬝ᵥ (Matrix.diagonal (RCLike.ofReal ∘ hHcan.eigenvalues) *ᵥ z) := by
            congr 1
            simp only [z, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
      _ = ∑ i : Fin D, (hHcan.eigenvalues i : ℂ) * (star (z i) * z i) := by
            simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Function.comp_apply,
              RCLike.ofReal_eq_complex_ofReal]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hnorm_z : star y ⬝ᵥ y = ∑ i : Fin D, star (z i) * z i := by
    conv_lhs => rw [← hVz]
    have hVV : Vᴴ * V = 1 := by
      simpa [V, star_eq_conjTranspose] using Unitary.coe_star_mul_self hHcan.eigenvectorUnitary
    calc
      star (V *ᵥ z) ⬝ᵥ (V *ᵥ z)
        = (star z ᵥ* Vᴴ) ⬝ᵥ (V *ᵥ z) := by rw [Matrix.star_mulVec]
      _ = star z ⬝ᵥ ((Vᴴ * V) *ᵥ z) := by
            rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
      _ = ∑ i : Fin D, star (z i) * z i := by
            rw [hVV, Matrix.one_mulVec]; rfl
  rw [hquad_z, hnorm_z]
  simp only [Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hzz : (star (z i) * z i).re = Complex.normSq (z i) := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj]
    simp
  have hterm : ((hHcan.eigenvalues i : ℂ) * (star (z i) * z i)).re =
      hHcan.eigenvalues i * Complex.normSq (z i) := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hzz]
  rw [hterm, hzz]
  exact mul_le_mul_of_nonneg_right (hE₀ i) (Complex.normSq_nonneg _)

end Lowdin

/-! ### Congruence Equivalence Under Basis Change (`main.tex:513`) -/

section BasisChange

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Under a basis change `ψ'_j = ∑_k M_{k,j} ψ_k`, the projected Hamiltonian and overlap matrix
transform by congruence `Mᴴ H̃ M` and `Mᴴ S̃ M`. -/
theorem projectedHam_basisChange {D : ℕ} (H : Matrix n n ℂ)
    (ψ ψ' : Fin D → EuclideanSpace ℂ n) (M : Matrix (Fin D) (Fin D) ℂ)
    (hchange : ∀ j : Fin D, ψ' j = ∑ k : Fin D, M k j • ψ k) :
    projectedHam H ψ' = Mᴴ * projectedHam H ψ * M ∧
      overlapMatrix ψ' = Mᴴ * overlapMatrix ψ * M := by
  constructor
  · ext i j
    rw [projectedHam_apply, hchange i, hchange j, map_sum, sum_inner]
    simp only [map_smul, inner_sum, inner_smul_left, inner_smul_right, Matrix.mul_apply,
      Matrix.conjTranspose_apply, projectedHam_apply, Complex.star_def, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  · ext i j
    rw [overlapMatrix_apply, hchange i, hchange j, sum_inner]
    simp only [inner_sum, inner_smul_left, inner_smul_right, Matrix.mul_apply,
      Matrix.conjTranspose_apply, overlapMatrix_apply, Complex.star_def, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

/-- Under an invertible basis change `ψ'_j = ∑_k M_{k,j} ψ_k` (such as monomial-to-Chebyshev),
`(E, c')` is a generalized eigenpair in the `ψ'`-basis if and only if `(E, M *ᵥ c')` is a
generalized eigenpair in the `ψ`-basis, yielding the identical Krylov eigenstate
(`main.tex:513`). -/
theorem basisChange_generalizedEigenpair_iff {D : ℕ} (H : Matrix n n ℂ)
    (ψ ψ' : Fin D → EuclideanSpace ℂ n) (M : Matrix (Fin D) (Fin D) ℂ)
    (hM : IsUnit M) (hchange : ∀ j : Fin D, ψ' j = ∑ k : Fin D, M k j • ψ k)
    (E : ℝ) (c' : Fin D → ℂ) :
    (IsGeneralizedEigenpair (projectedHam H ψ') (overlapMatrix ψ') E c' ↔
      IsGeneralizedEigenpair (projectedHam H ψ) (overlapMatrix ψ) E (M *ᵥ c')) ∧
      krylovCombination ψ' c' = krylovCombination ψ (M *ᵥ c') := by
  rcases projectedHam_basisChange H ψ ψ' M hchange with ⟨hH', hS'⟩
  have hMstar : IsUnit Mᴴ := by
    rcases hM with ⟨U, rfl⟩
    have hmul : (U : Matrix (Fin D) (Fin D) ℂ)ᴴ * ((U⁻¹ : _) : Matrix (Fin D) (Fin D) ℂ)ᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, Units.inv_mul, Matrix.conjTranspose_one]
    exact isUnit_of_mul_eq_one_matrix hmul
  constructor
  · rw [isGeneralizedEigenpair_iff, isGeneralizedEigenpair_iff, hH', hS']
    have hmul_eq : ∀ u v : Fin D → ℂ, Mᴴ *ᵥ u = Mᴴ *ᵥ v ↔ u = v := by
      intro u v
      constructor
      · intro h
        rcases hMstar with ⟨U, hU⟩
        have h' : (U : Matrix (Fin D) (Fin D) ℂ) *ᵥ u = (U : Matrix (Fin D) (Fin D) ℂ) *ᵥ v := by
          simpa [hU] using h
        have h'' := congrArg (fun w ↦ ((U⁻¹ : _) : Matrix (Fin D) (Fin D) ℂ) *ᵥ w) h'
        simpa [Matrix.mulVec_mulVec] using h''
      · intro h; rw [h]
    have h1 : (Mᴴ * projectedHam H ψ * M) *ᵥ c' = Mᴴ *ᵥ (projectedHam H ψ *ᵥ (M *ᵥ c')) := by
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have h2 : (E : ℂ) • ((Mᴴ * overlapMatrix ψ * M) *ᵥ c') =
        Mᴴ *ᵥ ((E : ℂ) • (overlapMatrix ψ *ᵥ (M *ᵥ c'))) := by
      rw [Matrix.mulVec_smul]
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [h1, h2, hmul_eq]
  · simp only [krylovCombination_eq_sum, hchange, Finset.smul_sum, smul_smul, Matrix.mulVec,
      dotProduct, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_comm]

end BasisChange

/-! ### Spectral-Threshold Regularization of the Overlap Matrix (`main.tex:683`) -/

section ThresholdRegularization

/-- Projecting a Hermitian overlap matrix `S` onto the eigenspace with eigenvalues `≥ s` (for a
cutoff `s > 0`) produces a diagonal strictly positive definite regularized overlap matrix
(`main.tex:683`). -/
theorem thresholdRegularizedOverlap_posDef {m : Type*} [Fintype m] [DecidableEq m]
    {S : Matrix m m ℂ} (hS : S.IsHermitian) {s : ℝ} (hs : 0 < s) :
    let Usub : Matrix m {i : m // s ≤ hS.eigenvalues i} ℂ :=
      Matrix.of fun r j ↦ (hS.eigenvectorUnitary : Matrix m m ℂ) r j.1
    Usubᴴ * S * Usub = Matrix.diagonal (fun j : {i : m // s ≤ hS.eigenvalues i} ↦
      (hS.eigenvalues j.1 : ℂ)) ∧
      (Usubᴴ * S * Usub).PosDef := by
  intro Usub
  have hdiag_eq : Usubᴴ * S * Usub =
      Matrix.diagonal (fun j : {i : m // s ≤ hS.eigenvalues i} ↦ (hS.eigenvalues j.1 : ℂ)) := by
    have hU : (hS.eigenvectorUnitary : Matrix m m ℂ)ᴴ * S *
        (hS.eigenvectorUnitary : Matrix m m ℂ) =
        Matrix.diagonal (RCLike.ofReal ∘ hS.eigenvalues) := by
      have h := hS.conjStarAlgAut_star_eigenvectorUnitary
      simpa [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Matrix.mul_assoc] using h
    ext a b
    have hab := congrArg (fun M : Matrix m m ℂ ↦ M a.1 b.1) hU
    simpa [Usub, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
      Subtype.ext_iff] using hab
  refine ⟨hdiag_eq, ?_⟩
  rw [hdiag_eq, Matrix.posDef_diagonal_iff]
  intro j
  have hpos : 0 < hS.eigenvalues j.1 := lt_of_lt_of_le hs j.2
  exact_mod_cast hpos

end ThresholdRegularization

end Papers.arxiv_2501_05286

end
