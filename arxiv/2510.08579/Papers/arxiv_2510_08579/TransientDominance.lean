module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shih-Yu Chang, "Spectral and Nilpotent
   Matrix Orderings: Comparison and Applications in Dynamic Systems", arXiv:2510.08579 (v1),
   https://arxiv.org/abs/2510.08579v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2510_08579.AsymptoticStability

import PaperLib.LinearAlgebra.Matrix.ShiftMatrix.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# Jordan Block Exponentials and Transient Dominance

This module formalizes the positive transient-dominance theory in Section 5 (SNO Applications)
of Shih-Yu Chang, *Spectral and Nilpotent Matrix Orderings: Comparison and Applications in Dynamic
Systems* (`arXiv:2510.08579v1`, `OperatorCompare_SNO_v3.tex`, lines 1022–1144), proved under
standard Lean axioms:

1. **Jordan block exponentials and abscissa block-size invariant**
   (`exp_smul_upperJordanBlock_apply`, `maxJordanBlockSizeAtAbscissa`,
   `transient_eventual_dominance_of_maxBlock_lt`,
   `transient_eventual_dominance_of_inStabilityClass`): explicit entrywise formula for
   $\exp(t J(\mu, m))$, polynomial-exponential upper and lower envelope bounds via Jordan normal
   form, and eventual strict dominance $\Gamma_{A_1}(t) < \Gamma_{A_2}(t)$ (hence density in
   $(T_1, \infty)$) when the maximal Jordan block size on the spectral abscissa is strictly
   smaller.
2. **Unitary-Jordan transient dominance and peak supremum comparison** (`IsUnitaryJordan`,
   `l2OpNorm_exp_smul_upperJordanBlock_lt`, `l2OpNorm_sigmaBlockDiag`,
   `transient_dominance_of_isUnitaryJordan`, `transient_sup_lt_of_isUnitaryJordan`,
   `transient_sup_lt_witness`): strict block-size monotonicity of $\|e^{t J(\mu, m)}\|_2$ for all
   $t > 0$, global-in-time envelope dominance $\Gamma_{A_1}(t) < \Gamma_{A_2}(t)$ for all $t > 0$
   and strict peak supremum inequality $\sup_{t \ge 0} \Gamma_{A_1}(t) < \sup_{t \ge 0}
   \Gamma_{A_2}(t)$ for unitarily Jordanizable matrices, together with a $3 \times 3$
   non-diagonal witness.

## Main declarations

* `Papers.arxiv_2510_08579.exp_smul_upperJordanBlock_apply`,
  `Papers.arxiv_2510_08579.maxJordanBlockSizeAtAbscissa`,
  `Papers.arxiv_2510_08579.maxJordanBlockSizeAtAbscissa_def`,
  `Papers.arxiv_2510_08579.maxJordanBlockSizeAtAbscissa_of_isSimilar_jordanNormalMatrix`.
* `Papers.arxiv_2510_08579.transient_eventual_dominance_of_maxBlock_lt`,
  `Papers.arxiv_2510_08579.transient_eventual_dominance_of_inStabilityClass`,
  `Papers.arxiv_2510_08579.transient_eventual_dominance_of_maxBlock_lt_of_inducedNorm`,
  `Papers.arxiv_2510_08579.transient_eventual_dominance_of_inducedNorm`.
* `Papers.arxiv_2510_08579.IsUnitaryJordan`,
  `Papers.arxiv_2510_08579.isUnitaryJordan_def`,
  `Papers.arxiv_2510_08579.isUnitaryJordan_iff`,
  `Papers.arxiv_2510_08579.isUnitaryJordan_jordanNormalMatrix`,
  `Papers.arxiv_2510_08579.l2OpNorm_exp_smul_upperJordanBlock_lt`,
  `Papers.arxiv_2510_08579.l2OpNorm_sigmaBlockDiag`,
  `Papers.arxiv_2510_08579.transient_dominance_of_isUnitaryJordan`,
  `Papers.arxiv_2510_08579.transient_sup_lt_of_isUnitaryJordan`,
  `Papers.arxiv_2510_08579.transient_sup_lt_witness`.

## Source correspondence

Corresponds to `OperatorCompare_SNO_v3.tex`,
Section 5 (SNO Applications):
* Theorem 5 (Eqs. (14)–(17)):
  `exp_smul_upperJordanBlock_apply`, `maxJordanBlockSizeAtAbscissa`,
  `transient_eventual_dominance_of_maxBlock_lt`,
  `transient_eventual_dominance_of_inStabilityClass`,
  `transient_eventual_dominance_of_maxBlock_lt_of_inducedNorm`,
  `transient_eventual_dominance_of_inducedNorm`,
  `IsUnitaryJordan`, `l2OpNorm_exp_smul_upperJordanBlock_lt`,
  `transient_dominance_of_isUnitaryJordan`, `transient_sup_lt_of_isUnitaryJordan`,
  `transient_sup_lt_witness`.

## Formalization Notes

* In Theorem 5 (line 1023), part (1) holds for every matrix norm induced by a
  vector norm `ν : ComplexVectorNorm n` (including every `ν.IsMonotonic`) by finite-dimensional
  norm equivalence (`transient_eventual_dominance_of_maxBlock_lt_of_inducedNorm`,
  `transient_eventual_dominance_of_inducedNorm`). Part (2) (`transient_sup_lt_of_isUnitaryJordan`)
  is stated for `Matrix.l2OpNorm` (`solutionNormEnvelope`), because `IsUnitaryJordan` uses
  unitary invariance `‖U * M * star U‖ = ‖M‖`, which holds for `Matrix.l2OpNorm` but fails in
  general for arbitrary monotonic vector norms (such as weighted `ℓ²` or `ℓ¹`).
-/

public section

open Filter NormedSpace Set
open scoped Matrix Polynomial Topology

namespace Papers.arxiv_2510_08579

/-! ### 1. Jordan Block Exponentials and Abscissa Block-Size Invariant -/

/-- Explicit entrywise formula for `exp (t • upperJordanBlock m μ)`: entry `(i, j)` is
`Complex.exp ((t : ℂ) * μ) * (t : ℂ) ^ (j.1 - i.1) / ((j.1 - i.1).factorial : ℂ)` for `i ≤ j`,
and `0` for `j < i`. -/
theorem exp_smul_upperJordanBlock_apply (m : ℕ) (μ : ℂ) (t : ℝ) (i j : Fin m) :
    NormedSpace.exp (t • Matrix.upperJordanBlock m μ) i j =
      if (i : ℕ) ≤ j then
        Complex.exp ((t : ℂ) * μ) * ((t : ℂ) ^ ((j : ℕ) - i)) /
          (((j : ℕ) - i).factorial : ℂ)
      else 0 := by
  let S : Matrix (Fin m) (Fin m) ℂ := Matrix.scalar (Fin m) ((t : ℂ) * μ)
  let N : Matrix (Fin m) (Fin m) ℂ := TauCeti.superdiagonalShift m
  have hsplit : t • Matrix.upperJordanBlock m μ = S + (t : ℂ) • N := by
    ext a b
    simp [S, N, Matrix.upperJordanBlock_def, Matrix.scalar_apply, Matrix.diagonal_apply,
      Complex.real_smul]
  have hcomm : Commute S ((t : ℂ) • N) := by
    change S * ((t : ℂ) • N) = ((t : ℂ) • N) * S
    rw [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    ext a b
    simp only [S, Matrix.scalar_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
    ring
  have hexpS : NormedSpace.exp S = Matrix.scalar (Fin m) (Complex.exp ((t : ℂ) * μ)) := by
    have hdiag : S = Matrix.diagonal (fun _ : Fin m ↦ (t : ℂ) * μ) := by
      ext a b
      simp [S, Matrix.scalar_apply]
    rw [hdiag, Matrix.exp_diagonal]
    ext a b
    simp [Matrix.scalar_apply, Matrix.diagonal_apply, Complex.exp_eq_exp_ℂ]
  have hexpN : NormedSpace.exp ((t : ℂ) • N) =
      ∑ k ∈ Finset.range m, (((t : ℂ) ^ k) / (k.factorial : ℂ)) • N ^ k := by
    rw [exp_eq_tsum (𝕂 := ℂ)]
    dsimp only
    rw [tsum_eq_sum (s := Finset.range m)]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [PaperLib.Matrix.smul_superdiagonalShift_pow, smul_smul, div_eq_inv_mul]
    · intro k hk
      rw [Finset.mem_range, not_lt] at hk
      rw [PaperLib.Matrix.smul_superdiagonalShift_pow,
        PaperLib.Matrix.superdiagonalShift_pow_eq_zero_of_le (R := ℂ) hk, smul_zero, smul_zero]
  rw [hsplit, Matrix.exp_add_of_commute S ((t : ℂ) • N) hcomm, hexpS, hexpN]
  have hmul : Matrix.scalar (Fin m) (Complex.exp ((t : ℂ) * μ)) *
      (∑ k ∈ Finset.range m, (((t : ℂ) ^ k) / (k.factorial : ℂ)) • N ^ k) =
      Complex.exp ((t : ℂ) * μ) •
        (∑ k ∈ Finset.range m, (((t : ℂ) ^ k) / (k.factorial : ℂ)) • N ^ k) := by
    ext a b
    simp [Matrix.scalar_apply]
  rw [hmul, Matrix.smul_apply, smul_eq_mul,
    PaperLib.Matrix.sum_range_smul_superdiagonalShift_pow_apply]
  by_cases hij : (i : ℕ) ≤ j
  · have hlt : (j : ℕ) - i < m := by have := j.isLt; omega
    simp [hij, hlt, mul_div_assoc]
  · simp [hij]

/-- Maximum Jordan block size of `A` among eigenvalues `μ ∈ A.charpoly.roots` lying on the
spectral abscissa (`μ.re = A.spectralAbscissa`), returning `0` if none exist. -/
noncomputable def maxJordanBlockSizeAtAbscissa {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : ℕ :=
  ((A.charpoly.roots.toFinset.filter (fun μ : ℂ ↦ μ.re = A.spectralAbscissa)).biUnion
    (fun μ ↦ (eigenJordanPartition A μ).parts.toFinset)).sup id

/-- Definitional expansion of `maxJordanBlockSizeAtAbscissa`. -/
theorem maxJordanBlockSizeAtAbscissa_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    maxJordanBlockSizeAtAbscissa A =
      ((A.charpoly.roots.toFinset.filter (fun μ : ℂ ↦ μ.re = A.spectralAbscissa)).biUnion
        (fun μ ↦ (eigenJordanPartition A μ).parts.toFinset)).sup id := by
  rfl

/-- Matrix exponential commutes blockwise with `Matrix.sigmaBlockDiag`. -/
theorem exp_smul_sigmaBlockDiag {p n : ℕ} (r : Fin p → ℕ) (hsum : ∑ i, r i = n)
    (B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℂ) (t : ℝ) :
    NormedSpace.exp (t • Matrix.sigmaBlockDiag r hsum B) =
      Matrix.sigmaBlockDiag r hsum (fun i ↦ NormedSpace.exp (t • B i)) := by
  have h1 : HasSum
      (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • ((t • Matrix.sigmaBlockDiag r hsum B) ^ k))
      (NormedSpace.exp (t • Matrix.sigmaBlockDiag r hsum B)) := by
    open scoped Matrix.Norms.Operator in
    exact exp_series_hasSum_exp' (𝕂 := ℚ) (t • Matrix.sigmaBlockDiag r hsum B)
  have h2 : HasSum
      (fun k : ℕ ↦ fun i : Fin p ↦ (k.factorial⁻¹ : ℚ) • ((t • B i) ^ k))
      (fun i ↦ NormedSpace.exp (t • B i)) :=
    Pi.hasSum.mpr fun i ↦ by
      open scoped Matrix.Norms.Operator in
      exact exp_series_hasSum_exp' (𝕂 := ℚ) (t • B i)
  let fAdd : (∀ i, Matrix (Fin (r i)) (Fin (r i)) ℂ) →+ Matrix (Fin n) (Fin n) ℂ :=
    { toFun := Matrix.sigmaBlockDiag r hsum
      map_zero' := Matrix.sigmaBlockDiag_zero r hsum
      map_add' := Matrix.sigmaBlockDiag_add r hsum }
  have hcont : Continuous fAdd := by
    have hfn : (fAdd : (∀ i, Matrix (Fin (r i)) (Fin (r i)) ℂ) → Matrix (Fin n) (Fin n) ℂ) =
        fun B ↦ Matrix.reindex (finSigmaFinEquiv.trans (finCongr hsum))
          (finSigmaFinEquiv.trans (finCongr hsum)) (Matrix.blockDiagonal' B) := by
      ext B a b
      change Matrix.sigmaBlockDiag r hsum B a b = _
      rw [Matrix.sigmaBlockDiag_def]
    rw [hfn]
    refine continuous_matrix fun a b ↦ ?_
    dsimp only [Matrix.reindex_apply, Matrix.submatrix_apply]
    rcases (finSigmaFinEquiv.trans (finCongr hsum)).symm a with ⟨ia, ja⟩
    rcases (finSigmaFinEquiv.trans (finCongr hsum)).symm b with ⟨ib, jb⟩
    simp only [Matrix.blockDiagonal'_apply]
    split_ifs with h
    · subst h
      exact (continuous_apply_apply _ _).comp (continuous_apply _)
    · exact continuous_const
  have h3 : HasSum
      (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • ((t • Matrix.sigmaBlockDiag r hsum B) ^ k))
      (Matrix.sigmaBlockDiag r hsum (fun i ↦ NormedSpace.exp (t • B i))) := by
    refine (h2.map fAdd hcont).congr_fun fun k ↦ ?_
    symm
    change Matrix.sigmaBlockDiag r hsum (fun i ↦ (k.factorial⁻¹ : ℚ) • ((t • B i) ^ k)) =
      (k.factorial⁻¹ : ℚ) • ((t • Matrix.sigmaBlockDiag r hsum B) ^ k)
    have hsmul_q : (fun i : Fin p ↦ (k.factorial⁻¹ : ℚ) • ((t • B i) ^ k)) =
        (k.factorial⁻¹ : ℚ) • (fun i : Fin p ↦ (t • B i) ^ k) := rfl
    have hsmul_r : (fun i : Fin p ↦ t • B i) = t • B := rfl
    rw [hsmul_q, Matrix.sigmaBlockDiag_smul, Matrix.sigmaBlockDiag_pow, hsmul_r,
      Matrix.sigmaBlockDiag_smul]
  exact h1.unique h3

/-- Matrix exponential of `t • Matrix.jordanNormalMatrix r ν hsum` decomposes blockwise into
Jordan block exponentials. -/
theorem exp_smul_jordanNormalMatrix {p n : ℕ} (r : Fin p → ℕ) (ν : Fin p → ℂ)
    (hsum : ∑ i, r i = n) (t : ℝ) :
    NormedSpace.exp (t • Matrix.jordanNormalMatrix r ν hsum) =
      Matrix.sigmaBlockDiag r hsum
        (fun i ↦ NormedSpace.exp (t • Matrix.upperJordanBlock (r i) (ν i))) := by
  rw [Matrix.jordanNormalMatrix_def]
  exact exp_smul_sigmaBlockDiag r hsum _ t

/-- The characteristic polynomial roots of `Matrix.jordanNormalMatrix r ν hsum` equal the sum of
`Multiset.replicate (r i) (ν i)` over all blocks `i : Fin p`. -/
theorem charpoly_roots_jordanNormalMatrix {p n : ℕ} (r : Fin p → ℕ) (ν : Fin p → ℂ)
    (hsum : ∑ i, r i = n) :
    (Matrix.jordanNormalMatrix r ν hsum).charpoly.roots =
      ∑ i : Fin p, Multiset.replicate (r i) (ν i) := by
  let J := Matrix.jordanNormalMatrix r ν hsum
  have htri : J.IsUpperTriangular := Matrix.isUpperTriangular_jordanNormalMatrix r ν hsum
  rw [Matrix.charpoly_of_isUpperTriangular J htri]
  have hroots : (∏ a : Fin n, (Polynomial.X - Polynomial.C (J a a))).roots =
      ∑ a : Fin n, {J a a} := by
    rw [Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun a _ ↦
      Polynomial.X_sub_C_ne_zero (J a a))]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Polynomial.roots_X_sub_C]
  rw [hroots]
  let e : (Σ i : Fin p, Fin (r i)) ≃ Fin n := finSigmaFinEquiv.trans (finCongr hsum)
  have hsum_e : (∑ a : Fin n, ({J a a} : Multiset ℂ)) =
      ∑ x : Σ i : Fin p, Fin (r i), {J (e x) (e x)} :=
    Fintype.sum_equiv e.symm _ _ fun a ↦ by simp
  rw [hsum_e, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hdiag : ∀ j : Fin (r i), J (e ⟨i, j⟩) (e ⟨i, j⟩) = ν i := fun j ↦ by
    dsimp only [J, e]
    rw [Equiv.trans_apply, finCongr_apply, Matrix.jordanNormalMatrix_apply_same,
      Matrix.upperJordanBlock_apply_diag]
  simp_rw [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Multiset.nsmul_singleton]

/-- Algebraic sum formula for `(eigenJordanPartition A μ).parts` when `A` is similar to a Jordan
normal matrix with positive block sizes. -/
theorem eigenJordanPartition_parts_eq_sum_of_isSimilar_jordanNormalMatrix {p n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} {r : Fin p → ℕ} {ν : Fin p → ℂ} {hsum : ∑ i, r i = n}
    (hr : ∀ i, 0 < r i) (hsim : Matrix.IsSimilar A (Matrix.jordanNormalMatrix r ν hsum))
    (μ : ℂ) :
    (eigenJordanPartition A μ).parts =
      ∑ i : Fin p, @ite _ (ν i = μ) (Classical.propDecidable _) {r i} 0 := by
  classical
  rw [eigenJordanPartition_parts_of_isSimilar_jordanNormalMatrix hr hsim μ]
  have haux : ∀ s : Finset (Fin p),
      (s.filter (fun i : Fin p ↦ ν i = μ)).val.map r =
        ∑ i ∈ s, if ν i = μ then ({r i} : Multiset ℕ) else 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.filter_insert, Finset.sum_insert ha]
      by_cases hν : ν a = μ
      · have ha' : a ∉ s.filter (fun i : Fin p ↦ ν i = μ) :=
          fun hm ↦ ha (Finset.mem_filter.mp hm).1
        simp only [hν, ↓reduceIte]
        rw [Finset.insert_val, Multiset.ndinsert_of_notMem ha', Multiset.map_cons, ih,
          Multiset.singleton_add]
      · simp only [hν, ↓reduceIte, zero_add]
        exact ih
  refine (haux Finset.univ).trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  by_cases h : ν i = μ <;> simp [h]

/-- When `A` is similar to `Matrix.jordanNormalMatrix r ν hsum` with positive block sizes,
`maxJordanBlockSizeAtAbscissa A` is the supremum of `r i` over blocks on the spectral abscissa. -/
theorem maxJordanBlockSizeAtAbscissa_of_isSimilar_jordanNormalMatrix {p n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} {r : Fin p → ℕ} {ν : Fin p → ℂ} {hsum : ∑ i, r i = n}
    (hr : ∀ i, 0 < r i) (hsim : Matrix.IsSimilar A (Matrix.jordanNormalMatrix r ν hsum)) :
    maxJordanBlockSizeAtAbscissa A =
      (Finset.univ.filter (fun i : Fin p ↦ (ν i).re = A.spectralAbscissa)).sup r := by
  rw [maxJordanBlockSizeAtAbscissa_def]
  have hroots : A.charpoly.roots = ∑ i : Fin p, Multiset.replicate (r i) (ν i) := by
    rw [hsim.charpoly_eq, charpoly_roots_jordanNormalMatrix]
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun m hm ↦ ?_
    rw [Finset.mem_biUnion] at hm
    obtain ⟨μ, hμ_filt, hm_part⟩ := hm
    rw [Finset.mem_filter, Multiset.mem_toFinset] at hμ_filt
    rw [Multiset.mem_toFinset,
      eigenJordanPartition_parts_of_isSimilar_jordanNormalMatrix hr hsim μ,
      Multiset.mem_map] at hm_part
    obtain ⟨i, hi_filt, rfl⟩ := hm_part
    rw [Finset.mem_val, Finset.mem_filter] at hi_filt
    exact Finset.le_sup (f := r)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_filt.2.symm ▸ hμ_filt.2⟩)
  · refine Finset.sup_le fun i hi ↦ ?_
    rw [Finset.mem_filter] at hi
    have hmem_roots : ν i ∈ A.charpoly.roots := by
      rw [hroots, Multiset.mem_sum]
      exact ⟨i, Finset.mem_univ i, Multiset.mem_replicate.mpr ⟨(hr i).ne', rfl⟩⟩
    have hmem_part : r i ∈ (eigenJordanPartition A (ν i)).parts := by
      rw [eigenJordanPartition_parts_of_isSimilar_jordanNormalMatrix hr hsim (ν i),
        Multiset.mem_map]
      exact ⟨i, Finset.mem_val.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩), rfl⟩
    apply Finset.le_sup (f := id)
    rw [Finset.mem_biUnion]
    exact ⟨ν i, Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hmem_roots, hi.2⟩,
      Multiset.mem_toFinset.mpr hmem_part⟩

private lemma jordanNormalMatrix_block_specs {p n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℂ} {r : Fin p → ℕ} {ν : Fin p → ℂ} {hsum : ∑ i, r i = n}
    (hr : ∀ i, 0 < r i) (hsim : Matrix.IsSimilar A (Matrix.jordanNormalMatrix r ν hsum)) :
    (∀ i : Fin p, ν i ∈ A.charpoly.roots) ∧
      (∀ i : Fin p, (ν i).re ≤ A.spectralAbscissa) ∧
      (∀ i : Fin p, (ν i).re = A.spectralAbscissa → r i ≤ maxJordanBlockSizeAtAbscissa A) ∧
      (∃ i₀ : Fin p, (ν i₀).re = A.spectralAbscissa ∧ r i₀ = maxJordanBlockSizeAtAbscissa A) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hroots : A.charpoly.roots = ∑ i : Fin p, Multiset.replicate (r i) (ν i) := by
    rw [hsim.charpoly_eq, charpoly_roots_jordanNormalMatrix]
  have hmem_roots : ∀ i : Fin p, ν i ∈ A.charpoly.roots := fun i ↦ by
    rw [hroots, Multiset.mem_sum]
    exact ⟨i, Finset.mem_univ i, Multiset.mem_replicate.mpr ⟨(hr i).ne', rfl⟩⟩
  have hre_le : ∀ i : Fin p, (ν i).re ≤ A.spectralAbscissa := fun i ↦ by
    apply Matrix.re_le_spectralAbscissa
    rw [Matrix.toComplex_complex, Matrix.mem_spectrum_iff_charpoly_eval_eq_zero]
    exact Polynomial.IsRoot.eq_zero (Polynomial.isRoot_of_mem_roots (hmem_roots i))
  have hmax_eq := maxJordanBlockSizeAtAbscissa_of_isSimilar_jordanNormalMatrix hr hsim
  have hle_max : ∀ i : Fin p, (ν i).re = A.spectralAbscissa →
      r i ≤ maxJordanBlockSizeAtAbscissa A := fun i hre ↦ by
    rw [hmax_eq]
    exact Finset.le_sup (f := r) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hre⟩)
  obtain ⟨μ₀, hμ₀_spec, hμ₀_re⟩ := Matrix.exists_mem_spectrum_re_eq_spectralAbscissa A
  rw [Matrix.toComplex_complex, Matrix.mem_spectrum_iff_charpoly_eval_eq_zero] at hμ₀_spec
  have hμ₀_root : μ₀ ∈ A.charpoly.roots :=
    (Polynomial.mem_roots (Matrix.charpoly_monic A).ne_zero).mpr hμ₀_spec
  rw [hroots, Multiset.mem_sum] at hμ₀_root
  obtain ⟨i₁, _, hi₁_rep⟩ := hμ₀_root
  have hν_i₁ : ν i₁ = μ₀ := (Multiset.mem_replicate.mp hi₁_rep).2.symm
  have hne_filt : (Finset.univ.filter (fun i : Fin p ↦ (ν i).re = A.spectralAbscissa)).Nonempty :=
    ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ i₁, hν_i₁ ▸ hμ₀_re⟩⟩
  obtain ⟨i₀, hi₀_mem, hi₀_max⟩ := Finset.exists_max_image _ r hne_filt
  have hi₀_re : (ν i₀).re = A.spectralAbscissa := (Finset.mem_filter.mp hi₀_mem).2
  have hr_i₀ : r i₀ = maxJordanBlockSizeAtAbscissa A := by
    rw [hmax_eq]
    exact le_antisymm (Finset.le_sup hi₀_mem) (Finset.sup_le fun j hj ↦ hi₀_max j hj)
  exact ⟨hmem_roots, hre_le, hle_max, ⟨i₀, hi₀_re, hr_i₀⟩⟩

/-- Every matrix’s Euclidean operator norm is bounded by the sum of the norms of its entries. -/
theorem l2OpNorm_le_sum_norm_entries {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.l2OpNorm M ≤ ∑ a : Fin n, ∑ b : Fin n, ‖M a b‖ := by
  rw [Matrix.l2OpNorm_def, LinearEquiv.trans_apply]
  set T := (Matrix.toEuclideanLin M).toContinuousLinearMap
  set S : ℝ := ∑ a : Fin n, ∑ b : Fin n, ‖M a b‖
  have hrow_nn : ∀ a : Fin n, 0 ≤ ∑ b : Fin n, ‖M a b‖ :=
    fun _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hS : 0 ≤ S := Finset.sum_nonneg fun a _ ↦ hrow_nn a
  have hsum_sq_le : ∀ (s : Finset (Fin n)) (f : Fin n → ℝ),
      (∀ a ∈ s, 0 ≤ f a) → ∑ a ∈ s, f a ^ 2 ≤ (∑ a ∈ s, f a) ^ 2 := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
      have hfs : 0 ≤ ∑ x ∈ s, f x :=
        Finset.sum_nonneg fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)
      have hih := ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)
      nlinarith
  refine ContinuousLinearMap.opNorm_le_bound T hS fun x ↦ ?_
  have hrow : ∀ a : Fin n, ‖(T x).ofLp a‖ ≤
      (∑ b : Fin n, ‖M a b‖) * ‖x‖ := fun a ↦ by
    have happ : (T x).ofLp a = (M *ᵥ x.ofLp) a := by
      simp only [T, LinearMap.coe_toContinuousLinearMap', Matrix.toEuclideanLin,
        Matrix.toLpLin_apply]
    rw [happ, Matrix.mulVec, dotProduct, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x b) (norm_nonneg _)
  have hsq : ‖T x‖ ^ 2 ≤ (S * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ a : Fin n, ‖(T x).ofLp a‖ ^ 2
      _ ≤ ∑ a : Fin n, ((∑ b : Fin n, ‖M a b‖) * ‖x‖) ^ 2 :=
          Finset.sum_le_sum fun a _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hrow a) 2
      _ = (∑ a : Fin n, (∑ b : Fin n, ‖M a b‖) ^ 2) * ‖x‖ ^ 2 := by
          simp_rw [mul_pow, ← Finset.sum_mul]
      _ ≤ S ^ 2 * ‖x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (hsum_sq_le Finset.univ _ fun a _ ↦ hrow_nn a) (sq_nonneg _)
      _ = (S * ‖x‖) ^ 2 := by ring
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hS (norm_nonneg _))).mp hsq

private lemma solutionNormEnvelope_asymptotic_bounds {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    let m := maxJordanBlockSizeAtAbscissa A
    ∃ c₁ C₂ T₀ : ℝ, 0 < c₁ ∧ 0 < C₂ ∧ 1 ≤ T₀ ∧
      (∀ t : ℝ, 0 ≤ t →
        c₁ * (t ^ (m - 1) * Real.exp (t * A.spectralAbscissa)) ≤ solutionNormEnvelope A t) ∧
      (∀ t : ℝ, T₀ ≤ t →
        solutionNormEnvelope A t ≤ C₂ * (t ^ (m - 1) * Real.exp (t * A.spectralAbscissa))) := by
  intro m
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨p, r, ν, hsum, hr, hsim⟩ := Matrix.exists_isSimilar_jordanNormalMatrix A
  obtain ⟨P, hP⟩ := Matrix.isSimilar_iff.mp hsim
  let J := Matrix.jordanNormalMatrix r ν hsum
  obtain ⟨_, hre_le, hle_max, ⟨i₀, hre_i₀, hr_i₀⟩⟩ :=
    jordanNormalMatrix_block_specs hn hr hsim
  have hP_pos : 0 < Matrix.l2OpNorm P.val * Matrix.l2OpNorm P.inv := by
    have h1 : (1 : ℝ) ≤ Matrix.l2OpNorm P.val * Matrix.l2OpNorm P.inv := by
      calc (1 : ℝ) = Matrix.l2OpNorm (1 : Matrix (Fin n) (Fin n) ℂ) := Matrix.l2OpNorm_one.symm
        _ = Matrix.l2OpNorm (P.val * P.inv) := by rw [P.val_inv]
        _ ≤ Matrix.l2OpNorm P.val * Matrix.l2OpNorm P.inv := Matrix.l2OpNorm_mul_le _ _
    linarith
  have hconj_t : ∀ t : ℝ,
      NormedSpace.exp (t • J) = P.val * NormedSpace.exp (t • A) * P.inv ∧
      NormedSpace.exp (t • A) = P.inv * NormedSpace.exp (t • J) * P.val := by
    intro t
    have hreal : ∀ X : Matrix (Fin n) (Fin n) ℂ, t • X = (t : ℂ) • X := fun X ↦ by
      ext i j; simp [Complex.real_smul]
    have h1 : t • J =
        (P : Matrix (Fin n) (Fin n) ℂ) * (t • A) *
          ((P⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) := by
      change t • Matrix.jordanNormalMatrix r ν hsum = P.val * (t • A) * P.inv
      rw [hreal, hreal, ← hP, ← Matrix.smul_mul, ← Matrix.mul_smul]
    have h2 : t • A =
        ((P⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) * (t • J) *
          (((P⁻¹)⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) := by
      rw [h1]
      simp [mul_assoc]
    refine ⟨?_, ?_⟩
    · rw [h1, Matrix.exp_units_conj P (t • A)]; rfl
    · rw [h2, Matrix.exp_units_conj P⁻¹ (t • J)]; rfl
  let c₁ : ℝ :=
    (Matrix.l2OpNorm P.val * Matrix.l2OpNorm P.inv)⁻¹ / (((m - 1).factorial : ℕ) : ℝ)
  have hc₁ : 0 < c₁ := by
    have hfac : (0 : ℝ) < ((m - 1).factorial : ℕ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    exact div_pos (inv_pos.mpr hP_pos) hfac
  have hlower : ∀ t : ℝ, 0 ≤ t →
      c₁ * (t ^ (m - 1) * Real.exp (t * A.spectralAbscissa)) ≤ solutionNormEnvelope A t := by
    intro t ht
    let a : Fin n := Fin.cast hsum (finSigmaFinEquiv ⟨i₀, ⟨0, hr i₀⟩⟩)
    let b : Fin n :=
      Fin.cast hsum (finSigmaFinEquiv ⟨i₀, ⟨r i₀ - 1, Nat.sub_lt (hr i₀) zero_lt_one⟩⟩)
    have hentry : (NormedSpace.exp (t • J)) a b =
        Complex.exp ((t : ℂ) * ν i₀) * ((t : ℂ) ^ (m - 1)) /
          (((m - 1).factorial : ℕ) : ℂ) := by
      dsimp only [J, a, b, m]
      rw [exp_smul_jordanNormalMatrix, Matrix.sigmaBlockDiag_apply_same,
        exp_smul_upperJordanBlock_apply]
      simp [hr_i₀]
    have hnorm_entry : ‖(NormedSpace.exp (t • J)) a b‖ =
        Real.exp (t * A.spectralAbscissa) * t ^ (m - 1) / (((m - 1).factorial : ℕ) : ℝ) := by
      rw [hentry, norm_div, norm_mul, Complex.norm_exp, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hre_i₀, norm_pow,
        Complex.norm_real, Real.norm_of_nonneg ht, Complex.norm_natCast]
    have hJ_le : Matrix.l2OpNorm (NormedSpace.exp (t • J)) ≤
        (Matrix.l2OpNorm P.val * Matrix.l2OpNorm P.inv) * solutionNormEnvelope A t := by
      rw [(hconj_t t).1]
      calc Matrix.l2OpNorm (P.val * NormedSpace.exp (t • A) * P.inv)
        _ ≤ Matrix.l2OpNorm (P.val * NormedSpace.exp (t • A)) * Matrix.l2OpNorm P.inv :=
            Matrix.l2OpNorm_mul_le _ _
        _ ≤ (Matrix.l2OpNorm P.val * Matrix.l2OpNorm (NormedSpace.exp (t • A))) *
              Matrix.l2OpNorm P.inv :=
            mul_le_mul_of_nonneg_right (Matrix.l2OpNorm_mul_le _ _) (Matrix.l2OpNorm_nonneg _)
        _ = (Matrix.l2OpNorm P.val * Matrix.l2OpNorm P.inv) * solutionNormEnvelope A t := by
            rw [solutionNormEnvelope_def]; ring
    have h1 := (Matrix.norm_entry_le_l2OpNorm (NormedSpace.exp (t • J)) a b).trans hJ_le
    rw [hnorm_entry] at h1
    calc c₁ * (t ^ (m - 1) * Real.exp (t * A.spectralAbscissa))
      _ = (Matrix.l2OpNorm P.val * Matrix.l2OpNorm P.inv)⁻¹ *
            (Real.exp (t * A.spectralAbscissa) * t ^ (m - 1) /
              (((m - 1).factorial : ℕ) : ℝ)) := by
          dsimp [c₁]; ring
      _ ≤ (Matrix.l2OpNorm P.val * Matrix.l2OpNorm P.inv)⁻¹ *
            ((Matrix.l2OpNorm P.val * Matrix.l2OpNorm P.inv) * solutionNormEnvelope A t) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hP_pos.le)
      _ = solutionNormEnvelope A t := inv_mul_cancel_left₀ hP_pos.ne' _
  let e : (Σ i : Fin p, Fin (r i)) ≃ Fin n := finSigmaFinEquiv.trans (finCongr hsum)
  have hsubdom_bound : ∀ k : Fin p, ∃ Tk : ℝ, 1 ≤ Tk ∧
      ∀ d : ℕ, d < r k → ∀ t : ℝ, Tk ≤ t →
        ‖Complex.exp ((t : ℂ) * ν k) * ((t : ℂ) ^ d) / ((d.factorial : ℕ) : ℂ)‖ ≤
          t ^ (m - 1) * Real.exp (t * A.spectralAbscissa) := by
    intro k
    rcases lt_or_eq_of_le (hre_le k) with hlt | heq
    · let δ : ℝ := A.spectralAbscissa - (ν k).re
      have hδ : 0 < δ := sub_pos.mpr hlt
      have hlim_all : ∀ d : ℕ, ∃ Tkd : ℝ, ∀ t ≥ Tkd, t ^ d * Real.exp (-δ * t) ≤ 1 := by
        intro d
        have hlim := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero d).comp
          (tendsto_id.const_mul_atTop hδ)
        have hpos_δ : 0 < δ ^ d := pow_pos hδ d
        have hev : ∀ᶠ t : ℝ in atTop, t ^ d * Real.exp (-δ * t) ≤ 1 := by
          filter_upwards [eventually_gt_atTop (0 : ℝ),
            hlim.eventually (Iio_mem_nhds (lt_min zero_lt_one hpos_δ))] with t ht hlt_min
          have heq_arg : (δ * t) ^ d * Real.exp (-(δ * t)) =
              δ ^ d * (t ^ d * Real.exp (-δ * t)) := by
            rw [mul_pow, neg_mul]; ring
          by_cases hδ1 : 1 ≤ δ ^ d
          · have hlt1 : (δ * t) ^ d * Real.exp (-(δ * t)) < 1 :=
              lt_of_lt_of_le hlt_min (min_le_left _ _)
            have hle1 : t ^ d * Real.exp (-δ * t) ≤ δ ^ d * (t ^ d * Real.exp (-δ * t)) :=
              le_mul_of_one_le_left (mul_nonneg (pow_nonneg ht.le d) (Real.exp_pos _).le) hδ1
            linarith [heq_arg ▸ hlt1]
          · have hltδ : (δ * t) ^ d * Real.exp (-(δ * t)) < δ ^ d :=
              lt_of_lt_of_le hlt_min (min_le_right _ _)
            rw [heq_arg] at hltδ
            exact le_of_lt ((mul_lt_iff_lt_one_right hpos_δ).mp hltδ)
        exact eventually_atTop.mp hev
      choose Tkd hTkd using hlim_all
      let Tk : ℝ := 1 + ∑ d ∈ Finset.range (r k), max 0 (Tkd d)
      have hTk1 : 1 ≤ Tk :=
        le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ le_max_left 0 _)
      refine ⟨Tk, hTk1, fun d hd t ht ↦ ?_⟩
      have ht1 : 1 ≤ t := hTk1.trans ht
      have htd : Tkd d ≤ t := by
        have hle_sum : max 0 (Tkd d) ≤ ∑ d' ∈ Finset.range (r k), max 0 (Tkd d') :=
          Finset.single_le_sum (f := fun d' ↦ max 0 (Tkd d')) (fun _ _ ↦ le_max_left 0 _)
            (Finset.mem_range.mpr hd)
        have hle_Tk : Tkd d ≤ Tk := by dsimp [Tk]; linarith [le_max_right 0 (Tkd d)]
        exact hle_Tk.trans ht
      have hfac1 : (1 : ℝ) ≤ ((d.factorial : ℕ) : ℝ) :=
        Nat.one_le_cast.mpr (Nat.factorial_pos d)
      have hnorm : ‖Complex.exp ((t : ℂ) * ν k) * ((t : ℂ) ^ d) / ((d.factorial : ℕ) : ℂ)‖ ≤
          Real.exp (t * (ν k).re) * t ^ d := by
        rw [norm_div, norm_mul, Complex.norm_exp, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg (zero_le_one.trans ht1), Complex.norm_natCast]
        exact div_le_self (mul_nonneg (Real.exp_pos _).le (pow_nonneg (zero_le_one.trans ht1) _))
          hfac1
      have hsplit_exp : Real.exp (t * (ν k).re) * t ^ d =
          (t ^ d * Real.exp (-δ * t)) * Real.exp (t * A.spectralAbscissa) := by
        rw [mul_comm (Real.exp (t * (ν k).re)), mul_assoc, ← Real.exp_add]
        congr 2; dsimp [δ]; ring
      have hpow1 : (1 : ℝ) ≤ t ^ (m - 1) := one_le_pow₀ ht1
      calc ‖Complex.exp ((t : ℂ) * ν k) * ((t : ℂ) ^ d) / ((d.factorial : ℕ) : ℂ)‖
        _ ≤ (t ^ d * Real.exp (-δ * t)) * Real.exp (t * A.spectralAbscissa) := hsplit_exp ▸ hnorm
        _ ≤ 1 * Real.exp (t * A.spectralAbscissa) :=
            mul_le_mul_of_nonneg_right (hTkd d t htd) (Real.exp_pos _).le
        _ ≤ t ^ (m - 1) * Real.exp (t * A.spectralAbscissa) :=
            mul_le_mul_of_nonneg_right hpow1 (Real.exp_pos _).le
    · refine ⟨1, le_rfl, fun d hd t ht ↦ ?_⟩
      have hrm : r k ≤ m := hle_max k heq
      have hdm : d ≤ m - 1 := by omega
      have hfac1 : (1 : ℝ) ≤ ((d.factorial : ℕ) : ℝ) :=
        Nat.one_le_cast.mpr (Nat.factorial_pos d)
      have hnorm : ‖Complex.exp ((t : ℂ) * ν k) * ((t : ℂ) ^ d) / ((d.factorial : ℕ) : ℂ)‖ ≤
          Real.exp (t * A.spectralAbscissa) * t ^ d := by
        rw [norm_div, norm_mul, Complex.norm_exp, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, heq, norm_pow,
          Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans ht), Complex.norm_natCast]
        exact div_le_self (mul_nonneg (Real.exp_pos _).le (pow_nonneg (zero_le_one.trans ht) _))
          hfac1
      calc ‖Complex.exp ((t : ℂ) * ν k) * ((t : ℂ) ^ d) / ((d.factorial : ℕ) : ℂ)‖
        _ ≤ Real.exp (t * A.spectralAbscissa) * t ^ d := hnorm
        _ ≤ Real.exp (t * A.spectralAbscissa) * t ^ (m - 1) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht hdm) (Real.exp_pos _).le
        _ = t ^ (m - 1) * Real.exp (t * A.spectralAbscissa) := mul_comm _ _
  choose Tk hTk1_all hTk_bound using hsubdom_bound
  let T₀ : ℝ := 1 + ∑ k : Fin p, Tk k
  have hT₀1 : 1 ≤ T₀ :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun k _ ↦ zero_le_one.trans (hTk1_all k))
  let C₂ : ℝ := (Matrix.l2OpNorm P.inv * Matrix.l2OpNorm P.val) * (n * n : ℕ)
  have hC₂ : 0 < C₂ := by
    have hn2 : (0 : ℝ) < (n * n : ℕ) := Nat.cast_pos.mpr (Nat.mul_pos hn hn)
    exact mul_pos (by linarith [mul_comm (Matrix.l2OpNorm P.inv) (Matrix.l2OpNorm P.val)]) hn2
  refine ⟨c₁, C₂, T₀, hc₁, hC₂, hT₀1, hlower, fun t ht ↦ ?_⟩
  have ht1 : 1 ≤ t := hT₀1.trans ht
  have hentry_ub : ∀ a b : Fin n,
      ‖(NormedSpace.exp (t • J)) a b‖ ≤ t ^ (m - 1) * Real.exp (t * A.spectralAbscissa) := by
    intro a b
    obtain ⟨⟨k₁, i₁⟩, rfl⟩ := e.surjective a
    obtain ⟨⟨k₂, i₂⟩, rfl⟩ := e.surjective b
    by_cases hk : k₁ = k₂
    · subst hk
      have hval : (NormedSpace.exp (t • J)) (e ⟨k₁, i₁⟩) (e ⟨k₁, i₂⟩) =
          NormedSpace.exp (t • Matrix.upperJordanBlock (r k₁) (ν k₁)) i₁ i₂ := by
        dsimp only [J, e]
        rw [Equiv.trans_apply, Equiv.trans_apply, finCongr_apply, finCongr_apply,
          exp_smul_jordanNormalMatrix, Matrix.sigmaBlockDiag_apply_same]
      rw [hval, exp_smul_upperJordanBlock_apply]
      split_ifs with hij
      · have hd : (i₂ : ℕ) - i₁ < r k₁ := by have := i₂.isLt; omega
        have htk : Tk k₁ ≤ t := by
          have hle_sum : Tk k₁ ≤ ∑ k : Fin p, Tk k :=
            Finset.single_le_sum (f := Tk) (fun k _ ↦ zero_le_one.trans (hTk1_all k))
              (Finset.mem_univ k₁)
          dsimp [T₀] at ht
          linarith
        exact hTk_bound k₁ ((i₂ : ℕ) - i₁) hd t htk
      · rw [norm_zero]
        exact mul_nonneg (pow_nonneg (zero_le_one.trans ht1) _) (Real.exp_pos _).le
    · have hval : (NormedSpace.exp (t • J)) (e ⟨k₁, i₁⟩) (e ⟨k₂, i₂⟩) = 0 := by
        dsimp only [J, e]
        rw [Equiv.trans_apply, Equiv.trans_apply, finCongr_apply, finCongr_apply,
          exp_smul_jordanNormalMatrix, Matrix.sigmaBlockDiag_apply_ne _ _ _ hk]
      rw [hval, norm_zero]
      exact mul_nonneg (pow_nonneg (zero_le_one.trans ht1) _) (Real.exp_pos _).le
  have hJ_ub : Matrix.l2OpNorm (NormedSpace.exp (t • J)) ≤
      ((n * n : ℕ) : ℝ) * (t ^ (m - 1) * Real.exp (t * A.spectralAbscissa)) := by
    refine (l2OpNorm_le_sum_norm_entries _).trans ?_
    calc ∑ a : Fin n, ∑ b : Fin n, ‖(NormedSpace.exp (t • J)) a b‖
      _ ≤ ∑ _a : Fin n, ∑ _b : Fin n, (t ^ (m - 1) * Real.exp (t * A.spectralAbscissa)) :=
          Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ hentry_ub a b
      _ = ((n * n : ℕ) : ℝ) * (t ^ (m - 1) * Real.exp (t * A.spectralAbscissa)) := by
          simp [Nat.cast_mul, mul_assoc]
  rw [solutionNormEnvelope_def, (hconj_t t).2]
  calc Matrix.l2OpNorm (P.inv * NormedSpace.exp (t • J) * P.val)
    _ ≤ Matrix.l2OpNorm (P.inv * NormedSpace.exp (t • J)) * Matrix.l2OpNorm P.val :=
        Matrix.l2OpNorm_mul_le _ _
    _ ≤ (Matrix.l2OpNorm P.inv * Matrix.l2OpNorm (NormedSpace.exp (t • J))) *
          Matrix.l2OpNorm P.val :=
        mul_le_mul_of_nonneg_right (Matrix.l2OpNorm_mul_le _ _) (Matrix.l2OpNorm_nonneg _)
    _ = (Matrix.l2OpNorm P.inv * Matrix.l2OpNorm P.val) *
          Matrix.l2OpNorm (NormedSpace.exp (t • J)) := by ring
    _ ≤ (Matrix.l2OpNorm P.inv * Matrix.l2OpNorm P.val) *
          (((n * n : ℕ) : ℝ) * (t ^ (m - 1) * Real.exp (t * A.spectralAbscissa))) :=
        mul_le_mul_of_nonneg_left hJ_ub (mul_nonneg (Matrix.l2OpNorm_nonneg _)
          (Matrix.l2OpNorm_nonneg _))
    _ = C₂ * (t ^ (m - 1) * Real.exp (t * A.spectralAbscissa)) := by
        dsimp [C₂]; ring

/-- **Transient Dominance (eventual envelope dominance)**: if `0 < n`, `A₁` and `A₂` have the
same spectral abscissa, and `maxJordanBlockSizeAtAbscissa A₁ < maxJordanBlockSizeAtAbscissa A₂`,
then there exists `T₁ > 0` such that `solutionNormEnvelope A₁ t < solutionNormEnvelope A₂ t` for
all `t > T₁` (and hence on a dense subset of `Set.Ioi T₁`). -/
theorem transient_eventual_dominance_of_maxBlock_lt {n : ℕ} (hn : 0 < n)
    {A₁ A₂ : Matrix (Fin n) (Fin n) ℂ} (hα : A₁.spectralAbscissa = A₂.spectralAbscissa)
    (hm : maxJordanBlockSizeAtAbscissa A₁ < maxJordanBlockSizeAtAbscissa A₂) :
    ∃ T₁ > 0, (∀ t > T₁, solutionNormEnvelope A₁ t < solutionNormEnvelope A₂ t) ∧
      Set.Ioi T₁ ⊆
        closure {t ∈ Set.Ioi T₁ | solutionNormEnvelope A₁ t < solutionNormEnvelope A₂ t} := by
  obtain ⟨_, C₁, T₀₁, _, _, hT₀₁, _, hub₁⟩ := solutionNormEnvelope_asymptotic_bounds hn A₁
  obtain ⟨c₂, _, T₀₂, hc₂, _, _, hlb₂, _⟩ := solutionNormEnvelope_asymptotic_bounds hn A₂
  have hm₁ : 1 ≤ maxJordanBlockSizeAtAbscissa A₁ := by
    obtain ⟨p, r, ν, hsum, hr, hsim⟩ := Matrix.exists_isSimilar_jordanNormalMatrix A₁
    obtain ⟨_, _, _, ⟨i₀, _, hr_i₀⟩⟩ := jordanNormalMatrix_block_specs hn hr hsim
    rw [← hr_i₀]; exact hr i₀
  let m₁ := maxJordanBlockSizeAtAbscissa A₁
  let m₂ := maxJordanBlockSizeAtAbscissa A₂
  have hdeg : m₁ - 1 < m₂ - 1 := by omega
  let T₁ : ℝ := max (max T₀₁ T₀₂) (C₁ / c₂ + 1)
  have hT₁ : 0 < T₁ := lt_of_lt_of_le (zero_lt_one.trans_le hT₀₁)
    ((le_max_left _ _).trans (le_max_left _ _))
  have hall : ∀ t > T₁, solutionNormEnvelope A₁ t < solutionNormEnvelope A₂ t := by
    intro t ht
    have ht1 : 1 < t :=
      lt_of_le_of_lt (hT₀₁.trans ((le_max_left _ _).trans (le_max_left _ _))) ht
    have htT₀₁ : T₀₁ ≤ t := ((le_max_left _ _).trans (le_max_left _ _)).trans ht.le
    have ht0 : 0 ≤ t := (zero_lt_one.trans ht1).le
    have ht_ratio : C₁ / c₂ < t := by
      have h1 : C₁ / c₂ + 1 < t := lt_of_le_of_lt (le_max_right _ _) ht
      linarith
    have hk_pos : 1 ≤ (m₂ - 1) - (m₁ - 1) := by omega
    have hpow_diff : C₁ / c₂ < t ^ ((m₂ - 1) - (m₁ - 1)) := by
      calc C₁ / c₂ < t := ht_ratio
        _ = t ^ 1 := (pow_one t).symm
        _ ≤ t ^ ((m₂ - 1) - (m₁ - 1)) := pow_le_pow_right₀ ht1.le hk_pos
    have hcoeff : C₁ * t ^ (m₁ - 1) < c₂ * t ^ (m₂ - 1) := by
      have h1 : C₁ < c₂ * t ^ ((m₂ - 1) - (m₁ - 1)) := by
        linarith [(div_lt_iff₀ hc₂).mp hpow_diff]
      have h2 := mul_lt_mul_of_pos_right h1 (pow_pos (zero_lt_one.trans ht1) (m₁ - 1))
      rwa [mul_assoc, ← pow_add, Nat.sub_add_cancel hdeg.le] at h2
    calc solutionNormEnvelope A₁ t
      _ ≤ C₁ * (t ^ (m₁ - 1) * Real.exp (t * A₁.spectralAbscissa)) := hub₁ t htT₀₁
      _ = (C₁ * t ^ (m₁ - 1)) * Real.exp (t * A₂.spectralAbscissa) := by rw [hα]; ring
      _ < (c₂ * t ^ (m₂ - 1)) * Real.exp (t * A₂.spectralAbscissa) :=
          mul_lt_mul_of_pos_right hcoeff (Real.exp_pos _)
      _ = c₂ * (t ^ (m₂ - 1) * Real.exp (t * A₂.spectralAbscissa)) := by ring
      _ ≤ solutionNormEnvelope A₂ t := hlb₂ t ht0
  have heq_set : {t ∈ Set.Ioi T₁ | solutionNormEnvelope A₁ t < solutionNormEnvelope A₂ t} =
      Set.Ioi T₁ := by
    ext t; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hall t h⟩⟩
  refine ⟨T₁, hT₁, hall, ?_⟩
  rw [heq_set]
  exact subset_closure

/-- **Transient Dominance under Equal Spectra in `InStabilityClass`**: if `A₁, A₂` belong to
`InStabilityClass`, share identical sorted spectra `sortedEigenvalues A₁ = sortedEigenvalues A₂`,
and satisfy `maxJordanBlockSizeAtAbscissa A₁ < maxJordanBlockSizeAtAbscissa A₂`, then their
spectral abscissas coincide, both envelopes decay to `0` as `t → +∞`, and there exists `T₁ > 0`
above which `solutionNormEnvelope A₁ t < solutionNormEnvelope A₂ t` everywhere (hence densely on
`Set.Ioi T₁`). -/
theorem transient_eventual_dominance_of_inStabilityClass {n : ℕ}
    {A₁ A₂ : Matrix (Fin n) (Fin n) ℂ}
    (h₁ : InStabilityClass A₁) (h₂ : InStabilityClass A₂)
    (hspec : sortedEigenvalues A₁ = sortedEigenvalues A₂)
    (hm : maxJordanBlockSizeAtAbscissa A₁ < maxJordanBlockSizeAtAbscissa A₂) :
    A₁.spectralAbscissa = A₂.spectralAbscissa ∧
      Tendsto (solutionNormEnvelope A₁) atTop (𝓝 0) ∧
      Tendsto (solutionNormEnvelope A₂) atTop (𝓝 0) ∧
      ∃ T₁ > 0, (∀ t > T₁, solutionNormEnvelope A₁ t < solutionNormEnvelope A₂ t) ∧
        Set.Ioi T₁ ⊆
          closure {t ∈ Set.Ioi T₁ | solutionNormEnvelope A₁ t < solutionNormEnvelope A₂ t} := by
  have hn : 0 < n := pos_of_inStabilityClass h₁
  have hα : A₁.spectralAbscissa = A₂.spectralAbscissa := by
    rw [← sortedEigenvalues_zero_re_eq_spectralAbscissa hn A₁,
      ← sortedEigenvalues_zero_re_eq_spectralAbscissa hn A₂, hspec]
  exact ⟨hα,
    tendsto_solutionNormEnvelope_zero_of_inStabilityClass h₁,
    tendsto_solutionNormEnvelope_zero_of_inStabilityClass h₂,
    transient_eventual_dominance_of_maxBlock_lt hn hα hm⟩

/-- **Transient Dominance for arbitrary induced matrix norms (eventual envelope dominance)**:
if `0 < n`, `A₁` and `A₂` have the same spectral abscissa, and
`maxJordanBlockSizeAtAbscissa A₁ < maxJordanBlockSizeAtAbscissa A₂`, then for any vector norm
`ν : ComplexVectorNorm n` (in particular any `ν.IsMonotonic`), there exists `T₁ > 0` such that
`inducedSolutionNormEnvelope ν A₁ t < inducedSolutionNormEnvelope ν A₂ t` for all `t > T₁` (and
hence on a dense subset of `Set.Ioi T₁`). -/
theorem transient_eventual_dominance_of_maxBlock_lt_of_inducedNorm {n : ℕ} (hn : 0 < n)
    (ν : ComplexVectorNorm n) {A₁ A₂ : Matrix (Fin n) (Fin n) ℂ}
    (hα : A₁.spectralAbscissa = A₂.spectralAbscissa)
    (hm : maxJordanBlockSizeAtAbscissa A₁ < maxJordanBlockSizeAtAbscissa A₂) :
    ∃ T₁ > 0,
      (∀ t > T₁, inducedSolutionNormEnvelope ν A₁ t < inducedSolutionNormEnvelope ν A₂ t) ∧
      Set.Ioi T₁ ⊆
        closure {t ∈ Set.Ioi T₁ |
          inducedSolutionNormEnvelope ν A₁ t < inducedSolutionNormEnvelope ν A₂ t} := by
  obtain ⟨c, C, hc, hC, hequiv⟩ := exists_pos_equiv_l2OpNorm ν
  obtain ⟨_, C₁, T₀₁, _, hC₁, hT₀₁, _, hub₁⟩ := solutionNormEnvelope_asymptotic_bounds hn A₁
  obtain ⟨c₂, _, T₀₂, hc₂, _, _, hlb₂, _⟩ := solutionNormEnvelope_asymptotic_bounds hn A₂
  have hm₁ : 1 ≤ maxJordanBlockSizeAtAbscissa A₁ := by
    obtain ⟨p, r, ν', hsum, hr, hsim⟩ := Matrix.exists_isSimilar_jordanNormalMatrix A₁
    obtain ⟨_, _, _, ⟨i₀, _, hr_i₀⟩⟩ := jordanNormalMatrix_block_specs hn hr hsim
    rw [← hr_i₀]; exact hr i₀
  let m₁ := maxJordanBlockSizeAtAbscissa A₁
  let m₂ := maxJordanBlockSizeAtAbscissa A₂
  have hdeg : m₁ - 1 < m₂ - 1 := by omega
  let T₁ : ℝ := max (max T₀₁ T₀₂) ((C * C₁) / (c * c₂) + 1)
  have hT₁ : 0 < T₁ := lt_of_lt_of_le (zero_lt_one.trans_le hT₀₁)
    ((le_max_left _ _).trans (le_max_left _ _))
  have hall : ∀ t > T₁,
      inducedSolutionNormEnvelope ν A₁ t < inducedSolutionNormEnvelope ν A₂ t := by
    intro t ht
    have ht1 : 1 < t :=
      lt_of_le_of_lt (hT₀₁.trans ((le_max_left _ _).trans (le_max_left _ _))) ht
    have htT₀₁ : T₀₁ ≤ t := ((le_max_left _ _).trans (le_max_left _ _)).trans ht.le
    have ht0 : 0 ≤ t := (zero_lt_one.trans ht1).le
    have hcc : 0 < c * c₂ := mul_pos hc hc₂
    have ht_ratio : (C * C₁) / (c * c₂) < t := by
      have h1 : (C * C₁) / (c * c₂) + 1 < t := lt_of_le_of_lt (le_max_right _ _) ht
      linarith
    have hk_pos : 1 ≤ (m₂ - 1) - (m₁ - 1) := by omega
    have hpow_diff : (C * C₁) / (c * c₂) < t ^ ((m₂ - 1) - (m₁ - 1)) := by
      calc (C * C₁) / (c * c₂) < t := ht_ratio
        _ = t ^ 1 := (pow_one t).symm
        _ ≤ t ^ ((m₂ - 1) - (m₁ - 1)) := pow_le_pow_right₀ ht1.le hk_pos
    have hcoeff : (C * C₁) * t ^ (m₁ - 1) < (c * c₂) * t ^ (m₂ - 1) := by
      have h1 : C * C₁ < (c * c₂) * t ^ ((m₂ - 1) - (m₁ - 1)) := by
        linarith [(div_lt_iff₀ hcc).mp hpow_diff]
      have h2 := mul_lt_mul_of_pos_right h1 (pow_pos (zero_lt_one.trans ht1) (m₁ - 1))
      calc (C * C₁) * t ^ (m₁ - 1)
          < (c * c₂) * t ^ ((m₂ - 1) - (m₁ - 1)) * t ^ (m₁ - 1) := h2
        _ = (c * c₂) * (t ^ ((m₂ - 1) - (m₁ - 1)) * t ^ (m₁ - 1)) := by ring
        _ = (c * c₂) * t ^ (m₂ - 1) := by rw [← pow_add, Nat.sub_add_cancel hdeg.le]
    calc inducedSolutionNormEnvelope ν A₁ t
        = inducedMatNorm ν (NormedSpace.exp (t • A₁)) := inducedSolutionNormEnvelope_def ν A₁ t
      _ ≤ C * Matrix.l2OpNorm (NormedSpace.exp (t • A₁)) := (hequiv _).2
      _ = C * solutionNormEnvelope A₁ t := by rw [solutionNormEnvelope_def]
      _ ≤ C * (C₁ * (t ^ (m₁ - 1) * Real.exp (t * A₁.spectralAbscissa))) :=
          mul_le_mul_of_nonneg_left (hub₁ t htT₀₁) hC.le
      _ = ((C * C₁) * t ^ (m₁ - 1)) * Real.exp (t * A₂.spectralAbscissa) := by rw [hα]; ring
      _ < ((c * c₂) * t ^ (m₂ - 1)) * Real.exp (t * A₂.spectralAbscissa) :=
          mul_lt_mul_of_pos_right hcoeff (Real.exp_pos _)
      _ = c * (c₂ * (t ^ (m₂ - 1) * Real.exp (t * A₂.spectralAbscissa))) := by ring
      _ ≤ c * solutionNormEnvelope A₂ t := mul_le_mul_of_nonneg_left (hlb₂ t ht0) hc.le
      _ = c * Matrix.l2OpNorm (NormedSpace.exp (t • A₂)) := by rw [solutionNormEnvelope_def]
      _ ≤ inducedMatNorm ν (NormedSpace.exp (t • A₂)) := (hequiv _).1
      _ = inducedSolutionNormEnvelope ν A₂ t := (inducedSolutionNormEnvelope_def ν A₂ t).symm
  have heq_set : {t ∈ Set.Ioi T₁ |
      inducedSolutionNormEnvelope ν A₁ t < inducedSolutionNormEnvelope ν A₂ t} = Set.Ioi T₁ := by
    ext t; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hall t h⟩⟩
  refine ⟨T₁, hT₁, hall, ?_⟩
  rw [heq_set]
  exact subset_closure

/-- **Transient Dominance under Equal Spectra for arbitrary induced matrix norms**:
if `A₁, A₂` belong to `InStabilityClass`, share identical sorted spectra
`sortedEigenvalues A₁ = sortedEigenvalues A₂`, and satisfy
`maxJordanBlockSizeAtAbscissa A₁ < maxJordanBlockSizeAtAbscissa A₂`, then for any vector norm
`ν : ComplexVectorNorm n` (in particular any `ν.IsMonotonic`), both envelopes decay to `0` as
`t → +∞` and there exists `T₁ > 0` above which
`inducedSolutionNormEnvelope ν A₁ t < inducedSolutionNormEnvelope ν A₂ t` everywhere (hence densely
on `Set.Ioi T₁`). -/
theorem transient_eventual_dominance_of_inducedNorm {n : ℕ} (ν : ComplexVectorNorm n)
    {A₁ A₂ : Matrix (Fin n) (Fin n) ℂ}
    (h₁ : InStabilityClass A₁) (h₂ : InStabilityClass A₂)
    (hspec : sortedEigenvalues A₁ = sortedEigenvalues A₂)
    (hm : maxJordanBlockSizeAtAbscissa A₁ < maxJordanBlockSizeAtAbscissa A₂) :
    A₁.spectralAbscissa = A₂.spectralAbscissa ∧
      Tendsto (inducedSolutionNormEnvelope ν A₁) atTop (𝓝 0) ∧
      Tendsto (inducedSolutionNormEnvelope ν A₂) atTop (𝓝 0) ∧
      ∃ T₁ > 0,
        (∀ t > T₁, inducedSolutionNormEnvelope ν A₁ t < inducedSolutionNormEnvelope ν A₂ t) ∧
        Set.Ioi T₁ ⊆
          closure {t ∈ Set.Ioi T₁ |
            inducedSolutionNormEnvelope ν A₁ t < inducedSolutionNormEnvelope ν A₂ t} := by
  have hn : 0 < n := pos_of_inStabilityClass h₁
  have hα : A₁.spectralAbscissa = A₂.spectralAbscissa := by
    rw [← sortedEigenvalues_zero_re_eq_spectralAbscissa hn A₁,
      ← sortedEigenvalues_zero_re_eq_spectralAbscissa hn A₂, hspec]
  exact ⟨hα,
    tendsto_inducedSolutionNormEnvelope_zero_of_inStabilityClass ν h₁,
    tendsto_inducedSolutionNormEnvelope_zero_of_inStabilityClass ν h₂,
    transient_eventual_dominance_of_maxBlock_lt_of_inducedNorm hn ν hα hm⟩

/-! ### 2. Unitary-Jordan Transient Dominance and Peak Supremum Comparison -/

/-- A square complex matrix `A` admits a unitary Jordan normal form when `A` is unitarily
conjugate (`U * J * star U` for `U ∈ Matrix.unitaryGroup (Fin n) ℂ`) to a
`Matrix.jordanNormalMatrix` with positive block sizes. -/
def IsUnitaryJordan {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ (p : ℕ) (r : Fin p → ℕ) (ν : Fin p → ℂ) (hsum : ∑ i, r i = n)
    (U : Matrix.unitaryGroup (Fin n) ℂ),
    (∀ i, 0 < r i) ∧ A = U.1 * Matrix.jordanNormalMatrix r ν hsum * star U.1

/-- Definitional expansion of `IsUnitaryJordan`. -/
theorem isUnitaryJordan_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    IsUnitaryJordan A =
      ∃ (p : ℕ) (r : Fin p → ℕ) (ν : Fin p → ℂ) (hsum : ∑ i, r i = n)
        (U : Matrix.unitaryGroup (Fin n) ℂ),
        (∀ i, 0 < r i) ∧ A = U.1 * Matrix.jordanNormalMatrix r ν hsum * star U.1 := by
  rfl

/-- Characterization of `IsUnitaryJordan`. -/
@[grind =]
theorem isUnitaryJordan_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} :
    IsUnitaryJordan A ↔
      ∃ (p : ℕ) (r : Fin p → ℕ) (ν : Fin p → ℂ) (hsum : ∑ i, r i = n)
        (U : Matrix.unitaryGroup (Fin n) ℂ),
        (∀ i, 0 < r i) ∧ A = U.1 * Matrix.jordanNormalMatrix r ν hsum * star U.1 :=
  Iff.rfl

/-- Every `Matrix.jordanNormalMatrix` with positive block sizes satisfies `IsUnitaryJordan`. -/
theorem isUnitaryJordan_jordanNormalMatrix {p n : ℕ} (r : Fin p → ℕ) (ν : Fin p → ℂ)
    (hsum : ∑ i, r i = n) (hr : ∀ i, 0 < r i) :
    IsUnitaryJordan (Matrix.jordanNormalMatrix r ν hsum) :=
  ⟨p, r, ν, hsum, 1, hr, by simp⟩

private lemma l2OpNorm_unitary_conj {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (M : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.l2OpNorm (U.1 * M * star U.1) = Matrix.l2OpNorm M := by
  obtain ⟨hstar_mul, _⟩ := Unitary.mem_iff.mp U.2
  have hU_le : Matrix.l2OpNorm U.1 ≤ 1 :=
    Matrix.l2OpNorm_le_one_of_conjTranspose_mul_self
      (by rwa [← Matrix.star_eq_conjTranspose])
  have hUstar_le : Matrix.l2OpNorm (star U.1) ≤ 1 := by
    rw [Matrix.star_eq_conjTranspose, Matrix.l2OpNorm_conjTranspose]
    exact hU_le
  have hconj_le : ∀ (V W : Matrix (Fin n) (Fin n) ℂ) (X : Matrix (Fin n) (Fin n) ℂ),
      Matrix.l2OpNorm V ≤ 1 → Matrix.l2OpNorm W ≤ 1 →
      Matrix.l2OpNorm (V * X * W) ≤ Matrix.l2OpNorm X := fun V W X hV hW ↦ by
    calc Matrix.l2OpNorm (V * X * W)
      _ ≤ Matrix.l2OpNorm (V * X) * Matrix.l2OpNorm W := Matrix.l2OpNorm_mul_le _ _
      _ ≤ (Matrix.l2OpNorm V * Matrix.l2OpNorm X) * Matrix.l2OpNorm W :=
          mul_le_mul_of_nonneg_right (Matrix.l2OpNorm_mul_le _ _) (Matrix.l2OpNorm_nonneg _)
      _ ≤ (1 * Matrix.l2OpNorm X) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hV (Matrix.l2OpNorm_nonneg _)) hW
            (Matrix.l2OpNorm_nonneg _) (mul_nonneg zero_le_one (Matrix.l2OpNorm_nonneg X))
      _ = Matrix.l2OpNorm X := by ring
  refine le_antisymm (hconj_le U.1 (star U.1) M hU_le hUstar_le) ?_
  have hinv : star U.1 * (U.1 * M * star U.1) * U.1 = M := by
    calc star U.1 * (U.1 * M * star U.1) * U.1
      _ = (star U.1 * U.1) * M * (star U.1 * U.1) := by simp only [mul_assoc]
      _ = M := by rw [hstar_mul, one_mul, mul_one]
  simpa [hinv] using hconj_le (star U.1) U.1 (U.1 * M * star U.1) hUstar_le hU_le

private lemma isSimilar_and_envelope_eq_of_unitary_conj {n : ℕ}
    {A J : Matrix (Fin n) (Fin n) ℂ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (hA : A = U.1 * J * star U.1) :
    Matrix.IsSimilar A J ∧
      ∀ t : ℝ, solutionNormEnvelope A t = Matrix.l2OpNorm (NormedSpace.exp (t • J)) := by
  obtain ⟨hstar_mul, hmul_star⟩ := Unitary.mem_iff.mp U.2
  let uUnit : (Matrix (Fin n) (Fin n) ℂ)ˣ := ⟨U.1, star U.1, hmul_star, hstar_mul⟩
  have hsim : Matrix.IsSimilar A J := by
    rw [Matrix.isSimilar_iff]
    refine ⟨uUnit⁻¹, ?_⟩
    change star U.1 * A * U.1 = J
    rw [hA]
    calc star U.1 * (U.1 * J * star U.1) * U.1
      _ = (star U.1 * U.1) * J * (star U.1 * U.1) := by simp only [mul_assoc]
      _ = J := by rw [hstar_mul, one_mul, mul_one]
  refine ⟨hsim, fun t ↦ ?_⟩
  have hsmul : t • A =
      (uUnit : Matrix (Fin n) (Fin n) ℂ) * (t • J) *
        ((uUnit⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) := by
    change t • A = U.1 * (t • J) * star U.1
    rw [hA, Matrix.mul_smul, Matrix.smul_mul]
  rw [solutionNormEnvelope_def, hsmul, Matrix.exp_units_conj uUnit (t • J)]
  exact l2OpNorm_unitary_conj U (NormedSpace.exp (t • J))

/-- Strict block-size monotonicity of the Euclidean operator norm of Jordan block exponentials:
if `0 < t`, `m₁ < m₂`, and `μ₁.re ≤ μ₂.re`, then
`l2OpNorm (exp (t • upperJordanBlock m₁ μ₁)) < l2OpNorm (exp (t • upperJordanBlock m₂ μ₂))`. -/
theorem l2OpNorm_exp_smul_upperJordanBlock_lt {m₁ m₂ : ℕ} {μ₁ μ₂ : ℂ} {t : ℝ}
    (ht : 0 < t) (hm : m₁ < m₂) (hμ : μ₁.re ≤ μ₂.re) :
    Matrix.l2OpNorm (NormedSpace.exp (t • Matrix.upperJordanBlock m₁ μ₁)) <
      Matrix.l2OpNorm (NormedSpace.exp (t • Matrix.upperJordanBlock m₂ μ₂)) := by
  have hfactor : ∀ (m : ℕ) (μ : ℂ),
      Matrix.l2OpNorm (NormedSpace.exp (t • Matrix.upperJordanBlock m μ)) =
        Real.exp (t * μ.re) *
          Matrix.l2OpNorm (NormedSpace.exp (t • Matrix.upperJordanBlock m (0 : ℂ))) := by
    intro m μ
    have hmat : NormedSpace.exp (t • Matrix.upperJordanBlock m μ) =
        Complex.exp ((t : ℂ) * μ) •
          NormedSpace.exp (t • Matrix.upperJordanBlock m (0 : ℂ)) := by
      ext i j
      rw [exp_smul_upperJordanBlock_apply, Matrix.smul_apply, smul_eq_mul,
        exp_smul_upperJordanBlock_apply]
      split_ifs <;> simp [mul_div_assoc]
    rw [hmat, Matrix.l2OpNorm_smul, Complex.norm_exp, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hfactor m₁ μ₁, hfactor m₂ μ₂]
  let U : ∀ m : ℕ, Matrix (Fin m) (Fin m) ℂ :=
    fun m ↦ NormedSpace.exp (t • Matrix.upperJordanBlock m (0 : ℂ))
  suffices hU_lt : Matrix.l2OpNorm (U m₁) < Matrix.l2OpNorm (U m₂) by
    have hexp_le : Real.exp (t * μ₁.re) ≤ Real.exp (t * μ₂.re) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hμ ht.le)
    have hU₂_pos : 0 < Matrix.l2OpNorm (U m₂) :=
      lt_of_le_of_lt (Matrix.l2OpNorm_nonneg _) hU_lt
    calc Real.exp (t * μ₁.re) * Matrix.l2OpNorm (U m₁)
      _ < Real.exp (t * μ₁.re) * Matrix.l2OpNorm (U m₂) :=
          mul_lt_mul_of_pos_left hU_lt (Real.exp_pos _)
      _ ≤ Real.exp (t * μ₂.re) * Matrix.l2OpNorm (U m₂) :=
          mul_le_mul_of_nonneg_right hexp_le hU₂_pos.le
  rcases Nat.eq_zero_or_pos m₁ with rfl | hm₁
  · have hzero : U 0 = 0 := Subsingleton.elim _ _
    rw [hzero, Matrix.l2OpNorm_zero]
    have hentry : U m₂ ⟨0, hm⟩ ⟨0, hm⟩ = 1 := by
      dsimp [U]
      rw [exp_smul_upperJordanBlock_apply]
      simp
    have h1 := Matrix.norm_entry_le_l2OpNorm (U m₂) ⟨0, hm⟩ ⟨0, hm⟩
    rw [hentry, norm_one] at h1
    linarith
  · have hm₂ : 0 < m₂ := lt_trans hm₁ hm
    let c : ℕ → ℝ := fun r ↦ t ^ r / (r.factorial : ℝ)
    have hc_pos : ∀ r : ℕ, 0 < c r := fun r ↦
      div_pos (pow_pos ht r) (Nat.cast_pos.mpr (Nat.factorial_pos r))
    have hU_entry : ∀ (m : ℕ) (i j : Fin m),
        U m i j = if (i : ℕ) ≤ j then (c ((j : ℕ) - i) : ℂ) else 0 := by
      intro m i j
      dsimp [U, c]
      rw [exp_smul_upperJordanBlock_apply]
      split_ifs <;> simp
    let T₁ : EuclideanSpace ℂ (Fin m₁) →L[ℂ] EuclideanSpace ℂ (Fin m₁) :=
      (Matrix.toEuclideanLin (U m₁)).toContinuousLinearMap
    let T₂ : EuclideanSpace ℂ (Fin m₂) →L[ℂ] EuclideanSpace ℂ (Fin m₂) :=
      (Matrix.toEuclideanLin (U m₂)).toContinuousLinearMap
    let S : Set (EuclideanSpace ℂ (Fin m₁)) := Metric.sphere 0 1
    have hS_ne : S.Nonempty := by
      refine ⟨PiLp.single 2 (⟨0, hm₁⟩ : Fin m₁) (1 : ℂ), ?_⟩
      simp [S, PiLp.norm_single]
    obtain ⟨v₀, hv₀_mem, hv₀_max⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℂ (Fin m₁)) 1).exists_isMaxOn hS_ne
        T₁.continuous.norm.continuousOn
    have hv₀_norm : ‖v₀‖ = 1 := by simpa [S] using hv₀_mem
    have hT₁_le : ‖T₁‖ ≤ ‖T₁ v₀‖ := by
      refine ContinuousLinearMap.opNorm_le_bound T₁ (norm_nonneg (T₁ v₀)) fun x ↦ ?_
      by_cases hx : x = 0
      · simp [hx]
      · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
        let u : EuclideanSpace ℂ (Fin m₁) := (‖x‖⁻¹ : ℂ) • x
        have hu_mem : u ∈ S := by
          simp [S, u, norm_smul, inv_mul_cancel₀ hx_pos.ne']
        have hle : ‖T₁ u‖ ≤ ‖T₁ v₀‖ := hv₀_max hu_mem
        have hTu : ‖T₁ u‖ = ‖x‖⁻¹ * ‖T₁ x‖ := by
          simp [u, map_smul, norm_smul]
        rw [hTu] at hle
        have hm' := mul_le_mul_of_nonneg_right hle hx_pos.le
        rwa [mul_right_comm, inv_mul_cancel₀ hx_pos.ne', one_mul] at hm'
    let w : EuclideanSpace ℂ (Fin m₁) := WithLp.toLp 2 (fun k : Fin m₁ ↦ (‖v₀.ofLp k‖ : ℂ))
    have hw_norm_sq : ‖w‖ ^ 2 = 1 := by
      have hv_sq : ‖v₀‖ ^ 2 = 1 := by rw [hv₀_norm, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hv_sq ⊢
      simpa [w] using hv_sq
    have hk₀_ex : ∃ k₀ : Fin m₁, 0 < ‖v₀.ofLp k₀‖ := by
      have hsum_ne : ∑ k : Fin m₁, ‖v₀.ofLp k‖ ^ 2 ≠ 0 := by
        rw [← EuclideanSpace.norm_sq_eq, hv₀_norm]; norm_num
      obtain ⟨k₀, _, hk₀_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
      exact ⟨k₀, lt_of_le_of_ne (norm_nonneg _) (Ne.symm (fun h0 ↦ hk₀_ne (by simp [h0])))⟩
    obtain ⟨k₀, hk₀_pos⟩ := hk₀_ex
    have hw_dom : ‖T₁ v₀‖ ^ 2 ≤ ‖T₁ w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [T₁, LinearMap.coe_toContinuousLinearMap', Matrix.toEuclideanLin,
        Matrix.toLpLin_apply]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      have hw_i : (U m₁ *ᵥ w.ofLp) i =
          ((∑ j : Fin m₁, (if (i : ℕ) ≤ j then c ((j : ℕ) - i) else 0) * ‖v₀.ofLp j‖ : ℝ) :
            ℂ) := by
        simp only [Matrix.mulVec, dotProduct, hU_entry, w, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs <;> simp
      have hnonneg_sum :
          0 ≤ ∑ j : Fin m₁, (if (i : ℕ) ≤ j then c ((j : ℕ) - i) else 0) * ‖v₀.ofLp j‖ :=
        Finset.sum_nonneg fun j _ ↦ by
          split_ifs
          · exact mul_nonneg (hc_pos _).le (norm_nonneg _)
          · simp
      rw [hw_i, Complex.norm_real, Real.norm_of_nonneg hnonneg_sum]
      calc ‖(U m₁ *ᵥ v₀.ofLp) i‖
        _ = ‖∑ j : Fin m₁, U m₁ i j * v₀.ofLp j‖ := rfl
        _ ≤ ∑ j : Fin m₁, ‖U m₁ i j * v₀.ofLp j‖ := norm_sum_le _ _
        _ = ∑ j : Fin m₁, (if (i : ℕ) ≤ j then c ((j : ℕ) - i) else 0) * ‖v₀.ofLp j‖ := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [norm_mul, hU_entry]
            split_ifs with hij
            · rw [Complex.norm_real, Real.norm_of_nonneg (hc_pos _).le]
            · simp
    let d : ℕ := m₂ - m₁
    have hd_pos : 0 < d := Nat.sub_pos_of_lt hm
    let emb : Fin m₁ → Fin m₂ := fun k ↦ ⟨d + k.1, by omega⟩
    have hemb_inj : Set.InjOn emb ↑(Finset.univ : Finset (Fin m₁)) := fun k₁ _ k₂ _ h ↦ by
      have hv : d + k₁.1 = d + k₂.1 := congrArg Fin.val h
      exact Fin.ext (by omega)
    let w' : EuclideanSpace ℂ (Fin m₂) :=
      WithLp.toLp 2 (fun j : Fin m₂ ↦
        if hj : d ≤ j.1 then w.ofLp ⟨j.1 - d, by omega⟩ else 0)
    have hw'_emb : ∀ k : Fin m₁, w'.ofLp (emb k) = w.ofLp k := by
      intro k
      have hdk : d ≤ (emb k).1 := Nat.le_add_right d k.1
      have hsub : (⟨(emb k).1 - d, by omega⟩ : Fin m₁) = k :=
        Fin.ext (Nat.add_sub_cancel_left d k.1)
      simp [w', hdk, hsub]
    have hw'_outside : ∀ j : Fin m₂, j ∉ Finset.univ.image emb → w'.ofLp j = 0 := by
      intro j hj
      have hlt_d : ¬ d ≤ j.1 := by
        intro hle
        apply hj
        rw [Finset.mem_image]
        refine ⟨⟨j.1 - d, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
        dsimp [emb]
        omega
      simp [w', hlt_d]
    have hw'_norm : ‖w'‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [one_pow, ← hw_norm_sq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
      · rw [Finset.sum_image hemb_inj]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [hw'_emb]
      · intro j _ hj
        simp [hw'_outside j hj]
    have hT₂_emb : ∀ i : Fin m₁, (T₂ w').ofLp (emb i) = (T₁ w).ofLp i := by
      intro i
      simp only [T₁, T₂, LinearMap.coe_toContinuousLinearMap', Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
      · rw [Finset.sum_image hemb_inj]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hw'_emb, hU_entry, hU_entry]
        have hle_iff : ((emb i : ℕ) ≤ (emb k : ℕ)) ↔ ((i : ℕ) ≤ (k : ℕ)) := by
          dsimp [emb]; omega
        have hsub_eq : (emb k : ℕ) - (emb i : ℕ) = (k : ℕ) - (i : ℕ) := by
          dsimp [emb]; omega
        simp [hle_iff, hsub_eq]
      · intro j _ hj
        simp [hw'_outside j hj]
    let z₀ : Fin m₂ := ⟨0, hm₂⟩
    have hz₀_notMem : z₀ ∉ Finset.univ.image emb := by
      rw [Finset.mem_image]
      rintro ⟨k, _, hk⟩
      have hval : d + k.1 = 0 := congrArg Fin.val hk
      omega
    have hz₀_pos : 0 < ‖(T₂ w').ofLp z₀‖ ^ 2 := by
      have hz₀_val : (T₂ w').ofLp z₀ =
          ((∑ k : Fin m₁, c (d + k.1) * ‖v₀.ofLp k‖ : ℝ) : ℂ) := by
        simp only [T₂, LinearMap.coe_toContinuousLinearMap', Matrix.toEuclideanLin,
          Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
        · rw [Finset.sum_image hemb_inj, Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hw'_emb, hU_entry]
          dsimp [z₀, emb, w]
          simp
        · intro j _ hj
          simp [hw'_outside j hj]
      have hsum_pos : 0 < ∑ k : Fin m₁, c (d + k.1) * ‖v₀.ofLp k‖ := by
        refine lt_of_lt_of_le (mul_pos (hc_pos (d + k₀.1)) hk₀_pos) ?_
        exact Finset.single_le_sum (f := fun k : Fin m₁ ↦ c (d + k.1) * ‖v₀.ofLp k‖)
          (fun k _ ↦ mul_nonneg (hc_pos (d + k.1)).le (norm_nonneg _))
          (Finset.mem_univ k₀)
      rw [hz₀_val, Complex.norm_real, Real.norm_of_nonneg hsum_pos.le]
      exact pow_pos hsum_pos 2
    have hT₂_ub : ‖T₂ w'‖ ≤ ‖T₂‖ := by
      simpa [hw'_norm] using T₂.le_opNorm w'
    have hsq_lt : ‖T₁‖ ^ 2 < ‖T₂‖ ^ 2 := by
      calc ‖T₁‖ ^ 2
        _ ≤ ‖T₁ v₀‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hT₁_le 2
        _ ≤ ‖T₁ w‖ ^ 2 := hw_dom
        _ < ‖(T₂ w').ofLp z₀‖ ^ 2 + ‖T₁ w‖ ^ 2 := by linarith
        _ = ‖(T₂ w').ofLp z₀‖ ^ 2 + ∑ i : Fin m₁, ‖(T₂ w').ofLp (emb i)‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            congr 1
            exact Finset.sum_congr rfl fun i _ ↦ by rw [hT₂_emb]
        _ = ∑ j ∈ insert z₀ (Finset.univ.image emb), ‖(T₂ w').ofLp j‖ ^ 2 := by
            rw [Finset.sum_insert hz₀_notMem, Finset.sum_image hemb_inj]
        _ ≤ ∑ j : Fin m₂, ‖(T₂ w').ofLp j‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
        _ = ‖T₂ w'‖ ^ 2 := (EuclideanSpace.norm_sq_eq (T₂ w')).symm
        _ ≤ ‖T₂‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hT₂_ub 2
    rw [Matrix.l2OpNorm_def, Matrix.l2OpNorm_def, LinearEquiv.trans_apply,
      LinearEquiv.trans_apply]
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg T₂) hsq_lt

private lemma l2OpNorm_blockDiagonal' : ∀ {p : ℕ} (hp : 0 < p) (r : Fin p → ℕ)
    (B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℂ),
    Matrix.l2OpNorm (Matrix.blockDiagonal' B) =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hp⟩⟩)
        (fun i ↦ Matrix.l2OpNorm (B i))
  | 0, hp, _, _ => absurd hp (Nat.not_lt_zero 0)
  | 1, _, r, B => by
    let e₁ : (Σ i : Fin 1, Fin (r i)) ≃ Fin (r 0) :=
      { toFun := fun ⟨i, j⟩ ↦ Fin.cast (congrArg r (Fin.eq_zero i)) j
        invFun := fun j ↦ ⟨0, j⟩
        left_inv := fun ⟨i, j⟩ ↦ by
          have hi : i = 0 := Fin.eq_zero i
          subst hi; rfl
        right_inv := fun _ ↦ rfl }
    have hre : (Matrix.blockDiagonal' B).reindex e₁ e₁ = B 0 := by
      ext a b
      simp [e₁, Matrix.blockDiagonal'_apply]
    rw [← Matrix.l2OpNorm_reindex e₁ e₁, hre]
    simp
  | q + 2, _, r, B => by
    let toF : (Σ i : Fin (q + 2), Fin (r i)) →
        (Σ k : Fin (q + 1), Fin (r k.castSucc)) ⊕ Fin (r (Fin.last (q + 1))) :=
      fun ⟨i, j⟩ ↦
        Fin.lastCases (motive := fun i ↦ Fin (r i) →
          (Σ k : Fin (q + 1), Fin (r k.castSucc)) ⊕ Fin (r (Fin.last (q + 1))))
          (fun j ↦ Sum.inr j) (fun k j ↦ Sum.inl ⟨k, j⟩) i j
    let invF : (Σ k : Fin (q + 1), Fin (r k.castSucc)) ⊕ Fin (r (Fin.last (q + 1))) →
        (Σ i : Fin (q + 2), Fin (r i)) :=
      Sum.elim (fun ⟨k, j⟩ ↦ ⟨k.castSucc, j⟩) (fun j ↦ ⟨Fin.last (q + 1), j⟩)
    let e : (Σ i : Fin (q + 2), Fin (r i)) ≃
        (Σ k : Fin (q + 1), Fin (r k.castSucc)) ⊕ Fin (r (Fin.last (q + 1))) :=
      { toFun := toF
        invFun := invF
        left_inv := fun ⟨i, j⟩ ↦ by
          revert j
          refine Fin.lastCases ?_ ?_ i
          · intro j; simp [toF, invF]
          · intro k j; simp [toF, invF]
        right_inv := fun s ↦ by
          rcases s with ⟨k, j⟩ | j <;> simp [toF, invF] }
    have hre : (Matrix.blockDiagonal' B).reindex e e =
        Matrix.fromBlocks (Matrix.blockDiagonal' (fun k : Fin (q + 1) ↦ B k.castSucc)) 0 0
          (B (Fin.last (q + 1))) := by
      ext a b
      rcases a with ⟨ka, ja⟩ | ja <;> rcases b with ⟨kb, jb⟩ | jb
      · by_cases h : ka = kb
        · subst h; simp [e, invF, Matrix.blockDiagonal'_apply]
        · simp [e, invF, Matrix.blockDiagonal'_apply, Fin.castSucc_inj, h]
      · simp [e, invF, Matrix.blockDiagonal'_apply]
      · have hne : Fin.last (q + 1) ≠ kb.castSucc := (Fin.castSucc_ne_last kb).symm
        simp [e, invF, Matrix.blockDiagonal'_apply, hne]
      · simp [e, invF, Matrix.blockDiagonal'_apply]
    rw [← Matrix.l2OpNorm_reindex e e, hre, Matrix.l2OpNorm_fromBlocks_zero,
      l2OpNorm_blockDiagonal' (Nat.succ_pos q) (fun k ↦ r k.castSucc) (fun k ↦ B k.castSucc)]
    let f : Fin (q + 2) → ℝ := fun i ↦ Matrix.l2OpNorm (B i)
    refine le_antisymm ?_ ?_
    · refine max_le ?_ (Finset.le_sup' f (Finset.mem_univ (Fin.last (q + 1))))
      refine Finset.sup'_le _ _ fun k _ ↦ ?_
      exact Finset.le_sup' f (Finset.mem_univ k.castSucc)
    · refine Finset.sup'_le _ _ fun i _ ↦ ?_
      refine Fin.lastCases ?_ ?_ i
      · exact le_max_right _ _
      · intro k
        exact le_trans
          (Finset.le_sup' (fun k : Fin (q + 1) ↦ f k.castSucc) (Finset.mem_univ k))
          (le_max_left _ _)

/-- For `0 < p`, the Euclidean operator norm of `Matrix.sigmaBlockDiag r hsum B` equals the
maximum of `Matrix.l2OpNorm (B i)` across `i : Fin p`. -/
theorem l2OpNorm_sigmaBlockDiag {p n : ℕ} (hp : 0 < p) (r : Fin p → ℕ) (hsum : ∑ i, r i = n)
    (B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℂ) :
    Matrix.l2OpNorm (Matrix.sigmaBlockDiag r hsum B) =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hp⟩⟩)
        (fun i ↦ Matrix.l2OpNorm (B i)) := by
  rw [Matrix.sigmaBlockDiag_def, Matrix.l2OpNorm_reindex]
  exact l2OpNorm_blockDiagonal' hp r B

/-- If `A ∈ InStabilityClass`, the range of `t ↦ solutionNormEnvelope A t` on `Set.Ici 0` is
bounded above. -/
theorem bddAbove_range_solutionNormEnvelope_of_inStabilityClass {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : InStabilityClass A) :
    BddAbove (Set.range fun t : Set.Ici (0 : ℝ) ↦ solutionNormEnvelope A t) := by
  obtain ⟨Tb, hTb⟩ := eventually_atTop.mp
    ((tendsto_solutionNormEnvelope_zero_of_inStabilityClass hA).eventually
      (Iio_mem_nhds zero_lt_one))
  let T' : ℝ := max 0 Tb
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image
    (continuous_solutionNormEnvelope A).continuousOn
  refine ⟨max M 1, ?_⟩
  rintro _ ⟨⟨t, ht0⟩, rfl⟩
  by_cases ht : t ≤ T'
  · exact (hM ⟨t, ⟨ht0, ht⟩, rfl⟩).trans (le_max_left _ _)
  · push Not at ht
    have htb : Tb ≤ t := (le_max_right 0 Tb).trans ht.le
    exact (hTb t htb).le.trans (le_max_right _ _)

/-- **Unitary-Jordan Transient Dominance (global-in-time strict inequality)**: if `0 < n`,
`A₁` and `A₂` satisfy `IsUnitaryJordan` with equal spectral abscissa, and every Jordan block size
of `A₁` is strictly smaller than `maxJordanBlockSizeAtAbscissa A₂`, then
`solutionNormEnvelope A₁ t < solutionNormEnvelope A₂ t` for all `t > 0`. -/
theorem transient_dominance_of_isUnitaryJordan {n : ℕ} (hn : 0 < n)
    {A₁ A₂ : Matrix (Fin n) (Fin n) ℂ}
    (hU₁ : IsUnitaryJordan A₁) (hU₂ : IsUnitaryJordan A₂)
    (hα : A₁.spectralAbscissa = A₂.spectralAbscissa)
    (hm : ∀ μ ∈ A₁.charpoly.roots, ∀ m ∈ (eigenJordanPartition A₁ μ).parts,
      m < maxJordanBlockSizeAtAbscissa A₂) :
    ∀ t > 0, solutionNormEnvelope A₁ t < solutionNormEnvelope A₂ t := by
  obtain ⟨p₁, r₁, ν₁, hsum₁, U₁, hr₁, hA₁⟩ := isUnitaryJordan_iff.mp hU₁
  obtain ⟨p₂, r₂, ν₂, hsum₂, U₂, hr₂, hA₂⟩ := isUnitaryJordan_iff.mp hU₂
  have hp₁ : 0 < p₁ := by
    by_contra hp0
    have h0 : p₁ = 0 := Nat.eq_zero_of_not_pos hp0
    subst h0; simp at hsum₁; omega
  have hp₂ : 0 < p₂ := by
    by_contra hp0
    have h0 : p₂ = 0 := Nat.eq_zero_of_not_pos hp0
    subst h0; simp at hsum₂; omega
  obtain ⟨hsim₁, henv₁⟩ := isSimilar_and_envelope_eq_of_unitary_conj U₁ hA₁
  obtain ⟨hsim₂, henv₂⟩ := isSimilar_and_envelope_eq_of_unitary_conj U₂ hA₂
  obtain ⟨hmem_roots₁, hre_le₁, _, _⟩ := jordanNormalMatrix_block_specs hn hr₁ hsim₁
  obtain ⟨_, _, _, ⟨i₀, hre_i₀, hr_i₀⟩⟩ := jordanNormalMatrix_block_specs hn hr₂ hsim₂
  intro t ht
  rw [henv₁ t, henv₂ t, exp_smul_jordanNormalMatrix, exp_smul_jordanNormalMatrix,
    l2OpNorm_sigmaBlockDiag hp₁, l2OpNorm_sigmaBlockDiag hp₂, Finset.sup'_lt_iff]
  intro i _
  have hpart_i : r₁ i ∈ (eigenJordanPartition A₁ (ν₁ i)).parts := by
    rw [eigenJordanPartition_parts_of_isSimilar_jordanNormalMatrix hr₁ hsim₁ (ν₁ i),
      Multiset.mem_map]
    exact ⟨i, Finset.mem_val.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩), rfl⟩
  have hri_lt : r₁ i < r₂ i₀ := by
    rw [hr_i₀]
    exact hm (ν₁ i) (hmem_roots₁ i) (r₁ i) hpart_i
  have hνi_le : (ν₁ i).re ≤ (ν₂ i₀).re := by
    rw [hre_i₀, ← hα]
    exact hre_le₁ i
  exact lt_of_lt_of_le (l2OpNorm_exp_smul_upperJordanBlock_lt ht hri_lt hνi_le)
    (Finset.le_sup'
      (fun k ↦ Matrix.l2OpNorm (NormedSpace.exp (t • Matrix.upperJordanBlock (r₂ k) (ν₂ k))))
      (Finset.mem_univ i₀))

/-- **Unitary-Jordan Transient Peak Supremum Dominance**: for `A₁, A₂ ∈ InStabilityClass`
satisfying `IsUnitaryJordan` with equal spectral abscissa, if every Jordan block size of `A₁` is
strictly smaller than `maxJordanBlockSizeAtAbscissa A₂` and `1 < sSup_{t ≥ 0} Γ_{A₂}(t)`, then
`Γ_{A₁}(t) < Γ_{A₂}(t)` for all `t > 0` and `sSup_{t ≥ 0} Γ_{A₁}(t) < sSup_{t ≥ 0} Γ_{A₂}(t)`. -/
theorem transient_sup_lt_of_isUnitaryJordan {n : ℕ}
    {A₁ A₂ : Matrix (Fin n) (Fin n) ℂ}
    (h₁ : InStabilityClass A₁) (h₂ : InStabilityClass A₂)
    (hU₁ : IsUnitaryJordan A₁) (hU₂ : IsUnitaryJordan A₂)
    (hα : A₁.spectralAbscissa = A₂.spectralAbscissa)
    (hm : ∀ μ ∈ A₁.charpoly.roots, ∀ m ∈ (eigenJordanPartition A₁ μ).parts,
      m < maxJordanBlockSizeAtAbscissa A₂)
    (hpeak : 1 < sSup (Set.range fun t : Set.Ici (0 : ℝ) ↦ solutionNormEnvelope A₂ t)) :
    (∀ t > 0, solutionNormEnvelope A₁ t < solutionNormEnvelope A₂ t) ∧
      sSup (Set.range fun t : Set.Ici (0 : ℝ) ↦ solutionNormEnvelope A₁ t) <
        sSup (Set.range fun t : Set.Ici (0 : ℝ) ↦ solutionNormEnvelope A₂ t) := by
  have hn : 0 < n := pos_of_inStabilityClass h₁
  have hdom := transient_dominance_of_isUnitaryJordan hn hU₁ hU₂ hα hm
  refine ⟨hdom, ?_⟩
  have hbdd₂ := bddAbove_range_solutionNormEnvelope_of_inStabilityClass h₂
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp
    ((tendsto_solutionNormEnvelope_zero_of_inStabilityClass h₁).eventually
      (Iio_mem_nhds zero_lt_one))
  let Tmax : ℝ := max 1 T₂
  have hTmax0 : 0 ≤ Tmax := le_trans zero_le_one (le_max_left 1 T₂)
  obtain ⟨t₁, ht₁_mem, ht₁_max⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr hTmax0) (continuous_solutionNormEnvelope A₁).continuousOn
  have hsup₁_le :
      sSup (Set.range fun t : Set.Ici (0 : ℝ) ↦ solutionNormEnvelope A₁ t) ≤
        solutionNormEnvelope A₁ t₁ := by
    refine csSup_le ⟨solutionNormEnvelope A₁ 0, ⟨⟨0, le_rfl⟩, rfl⟩⟩ ?_
    rintro _ ⟨⟨t, ht0⟩, rfl⟩
    by_cases ht : t ≤ Tmax
    · exact ht₁_max ⟨ht0, ht⟩
    · push Not at ht
      have htT₂ : T₂ ≤ t := (le_max_right 1 T₂).trans ht.le
      have h0_mem : (0 : ℝ) ∈ Set.Icc 0 Tmax := ⟨le_rfl, hTmax0⟩
      have h1_le : (1 : ℝ) ≤ solutionNormEnvelope A₁ t₁ := by
        simpa [solutionNormEnvelope_zero hn] using ht₁_max h0_mem
      exact (hT₂ t htT₂).le.trans h1_le
  refine lt_of_le_of_lt hsup₁_le ?_
  rcases eq_or_lt_of_le ht₁_mem.1 with ht₁0 | ht₁_pos
  · rw [← ht₁0, solutionNormEnvelope_zero hn]
    exact hpeak
  · exact lt_of_lt_of_le (hdom t₁ ht₁_pos) (le_csSup hbdd₂ ⟨⟨t₁, ht₁_mem.1⟩, rfl⟩)

/-- Criterion for `NilpotentLt A₁ A₂` when `distinctEigenvalues A₁ = l = distinctEigenvalues A₂`
and the decreasingly sorted Jordan block size lists `l₁, l₂` at index `k < l.length` satisfy
partial-sum dominance with equality at all earlier indices. -/
theorem nilpotentLt_of_distinctEigenvalues_eq {n : ℕ} {A₁ A₂ : Matrix (Fin n) (Fin n) ℂ}
    (l : List ℂ) (hd₁ : distinctEigenvalues A₁ = l) (hd₂ : distinctEigenvalues A₂ = l)
    {k : ℕ} (hk : k < l.length) (l₁ l₂ : List ℕ)
    (hbefore : ∀ j (hj : j < k),
      (eigenJordanPartition A₁ (l[j]'(hj.trans hk))).parts =
        (eigenJordanPartition A₂ (l[j]'(hj.trans hk))).parts)
    (hl₁_sort : l₁.Pairwise (· ≥ ·))
    (hl₂_sort : l₂.Pairwise (· ≥ ·))
    (hp₁ : (eigenJordanPartition A₁ (l[k]'hk)).parts = (l₁ : Multiset ℕ))
    (hp₂ : (eigenJordanPartition A₂ (l[k]'hk)).parts = (l₂ : Multiset ℕ))
    (hdom : ∀ m : ℕ, (l₁.take m).sum ≤ (l₂.take m).sum)
    (hne : l₁ ≠ l₂) :
    NilpotentLt A₁ A₂ := by
  have hsigma : ∀ {m₁ m₂ : ℕ} {q₁ : Nat.Partition m₁} {q₂ : Nat.Partition m₂},
      m₁ = m₂ → q₁.parts = q₂.parts → (⟨m₁, q₁⟩ : Σ m, Nat.Partition m) = ⟨m₂, q₂⟩ := by
    rintro m _ q₁ q₂ rfl hq
    exact congrArg (Sigma.mk m) (Nat.Partition.ext hq)
  rw [nilpotentLt_iff]
  refine ⟨k, fun j hj ↦ ?_, ?_⟩
  · have hj₁ : j < (distinctEigenvalues A₁).length := by rw [hd₁]; exact hj.trans hk
    have hj₂ : j < (distinctEigenvalues A₂).length := by rw [hd₂]; exact hj.trans hk
    rw [jordanPartitionAt_of_lt A₁ hj₁, jordanPartitionAt_of_lt A₂ hj₂]
    have hget₁ : (distinctEigenvalues A₁)[j]'hj₁ = l[j]'(hj.trans hk) := by simp [hd₁]
    have hget₂ : (distinctEigenvalues A₂)[j]'hj₂ = l[j]'(hj.trans hk) := by simp [hd₂]
    let μ := l[j]'(hj.trans hk)
    have hparts : (eigenJordanPartition A₁ μ).parts = (eigenJordanPartition A₂ μ).parts :=
      hbefore j hj
    have hmult : A₁.charpoly.rootMultiplicity μ = A₂.charpoly.rootMultiplicity μ := by
      rw [← (eigenJordanPartition A₁ μ).parts_sum, ← (eigenJordanPartition A₂ μ).parts_sum,
        hparts]
    have h1 : (⟨A₁.charpoly.rootMultiplicity ((distinctEigenvalues A₁)[j]'hj₁),
        eigenJordanPartition A₁ ((distinctEigenvalues A₁)[j]'hj₁)⟩ : Σ m, Nat.Partition m) =
        ⟨A₁.charpoly.rootMultiplicity μ, eigenJordanPartition A₁ μ⟩ := by
      rw [hget₁]
    have h2 : (⟨A₂.charpoly.rootMultiplicity ((distinctEigenvalues A₂)[j]'hj₂),
        eigenJordanPartition A₂ ((distinctEigenvalues A₂)[j]'hj₂)⟩ : Σ m, Nat.Partition m) =
        ⟨A₂.charpoly.rootMultiplicity μ, eigenJordanPartition A₂ μ⟩ := by
      rw [hget₂]
    rw [h1, h2]
    exact hsigma hmult hparts
  · have hk₁ : k < (distinctEigenvalues A₁).length := by rw [hd₁]; exact hk
    have hk₂ : k < (distinctEigenvalues A₂).length := by rw [hd₂]; exact hk
    rw [sigmaPartitionDomLt_iff, partitionDominanceLt_iff, partitionDominanceLe_iff,
      jordanPartitionAt_of_lt A₁ hk₁, jordanPartitionAt_of_lt A₂ hk₂]
    have hget₁ : (distinctEigenvalues A₁)[k]'hk₁ = l[k]'hk := by simp [hd₁]
    have hget₂ : (distinctEigenvalues A₂)[k]'hk₂ = l[k]'hk := by simp [hd₂]
    let μ := l[k]'hk
    have h1 : (⟨A₁.charpoly.rootMultiplicity ((distinctEigenvalues A₁)[k]'hk₁),
        eigenJordanPartition A₁ ((distinctEigenvalues A₁)[k]'hk₁)⟩ : Σ m, Nat.Partition m) =
        ⟨A₁.charpoly.rootMultiplicity μ, eigenJordanPartition A₁ μ⟩ := by
      rw [hget₁]
    have h2 : (⟨A₂.charpoly.rootMultiplicity ((distinctEigenvalues A₂)[k]'hk₂),
        eigenJordanPartition A₂ ((distinctEigenvalues A₂)[k]'hk₂)⟩ : Σ m, Nat.Partition m) =
        ⟨A₂.charpoly.rootMultiplicity μ, eigenJordanPartition A₂ μ⟩ := by
      rw [hget₂]
    rw [h1, h2]
    dsimp only
    have hs₁ : partitionSortedParts (eigenJordanPartition A₁ μ) = l₁ :=
      (eq_partitionSortedParts_of_perm _ l₁ hl₁_sort hp₁.symm).symm
    have hs₂ : partitionSortedParts (eigenJordanPartition A₂ μ) = l₂ :=
      (eq_partitionSortedParts_of_perm _ l₂ hl₂_sort hp₂.symm).symm
    refine ⟨fun m ↦ ?_, fun hparts_eq ↦ hne ?_⟩
    · rw [partitionPartialSum_def, partitionPartialSum_def, hs₁, hs₂]
      exact hdom m
    · rw [← hs₁, ← hs₂]
      exact eq_partitionSortedParts_of_perm _ _ (pairwise_partitionSortedParts _)
        ((coe_partitionSortedParts _).trans hparts_eq)

/-- Non-diagonal $3 \times 3$ positive witness for `transient_sup_lt_of_isUnitaryJordan`:
`A₁ = diag(J₂(-1/10), J₁(-1/10))` and `A₂ = J₃(-1/10)` jointly satisfy all hypotheses and both
strict transient conclusions. -/
theorem transient_sup_lt_witness :
    let A₁ : Matrix (Fin 3) (Fin 3) ℂ :=
      Matrix.jordanNormalMatrix ![2, 1] ![-1 / 10, -1 / 10] (by decide)
    let A₂ : Matrix (Fin 3) (Fin 3) ℂ :=
      Matrix.jordanNormalMatrix ![3] ![-1 / 10] (by decide)
    InStabilityClass A₁ ∧ InStabilityClass A₂ ∧
      IsUnitaryJordan A₁ ∧ IsUnitaryJordan A₂ ∧
      sortedEigenvalues A₁ = sortedEigenvalues A₂ ∧
      NilpotentLt A₁ A₂ ∧ StabLt A₁ A₂ ∧
      (∀ μ ∈ A₁.charpoly.roots, ∀ m ∈ (eigenJordanPartition A₁ μ).parts,
        m < maxJordanBlockSizeAtAbscissa A₂) ∧
      1 < sSup (Set.range fun t : Set.Ici (0 : ℝ) ↦ solutionNormEnvelope A₂ t) ∧
      (∀ t > 0, solutionNormEnvelope A₁ t < solutionNormEnvelope A₂ t) ∧
      sSup (Set.range fun t : Set.Ici (0 : ℝ) ↦ solutionNormEnvelope A₁ t) <
        sSup (Set.range fun t : Set.Ici (0 : ℝ) ↦ solutionNormEnvelope A₂ t) := by
  intro A₁ A₂
  have hr₁ : ∀ i : Fin 2, 0 < (![2, 1] : Fin 2 → ℕ) i := fun i ↦ by fin_cases i <;> decide
  have hr₂ : ∀ i : Fin 1, 0 < (![3] : Fin 1 → ℕ) i := fun i ↦ by fin_cases i; decide
  have hU₁ : IsUnitaryJordan A₁ := isUnitaryJordan_jordanNormalMatrix _ _ _ hr₁
  have hU₂ : IsUnitaryJordan A₂ := isUnitaryJordan_jordanNormalMatrix _ _ _ hr₂
  have hroots₁ : A₁.charpoly.roots = {-1 / 10, -1 / 10, -1 / 10} := by
    rw [charpoly_roots_jordanNormalMatrix, Fin.sum_univ_two]
    simp [Multiset.replicate_succ]
  have hroots₂ : A₂.charpoly.roots = {-1 / 10, -1 / 10, -1 / 10} := by
    rw [charpoly_roots_jordanNormalMatrix, Fin.sum_univ_one]
    simp [Multiset.replicate_succ]
  have hs_list : ∀ M : Matrix (Fin 3) (Fin 3) ℂ,
      M.charpoly.roots = {-1 / 10, -1 / 10, -1 / 10} →
      sortedEigenvalueList M = [-1 / 10, -1 / 10, -1 / 10] := by
    intro M hm
    refine (eq_sortedEigenvalueList_of_perm_roots M (List.replicate 3 (-1 / 10)) ?_ ?_).symm
    · exact List.pairwise_replicate.mpr (Or.inr (lexLe_refl (-1 / 10)))
    · rw [hm]; rfl
  have hs₁ : sortedEigenvalues A₁ = ![-1 / 10, -1 / 10, -1 / 10] := by
    ext i; fin_cases i <;> simp [sortedEigenvalues_apply, hs_list A₁ hroots₁]
  have hs₂ : sortedEigenvalues A₂ = ![-1 / 10, -1 / 10, -1 / 10] := by
    ext i; fin_cases i <;> simp [sortedEigenvalues_apply, hs_list A₂ hroots₂]
  have hspec : sortedEigenvalues A₁ = sortedEigenvalues A₂ := hs₁.trans hs₂.symm
  have hα₁ : A₁.spectralAbscissa = -1 / 10 := by
    rw [← sortedEigenvalues_zero_re_eq_spectralAbscissa (by decide : 0 < 3) A₁, hs₁]
    simp
  have hα₂ : A₂.spectralAbscissa = -1 / 10 := by
    rw [← sortedEigenvalues_zero_re_eq_spectralAbscissa (by decide : 0 < 3) A₂, hs₂]
    simp
  have hst₁ : InStabilityClass A₁ := by rw [inStabilityClass_iff, hα₁]; norm_num
  have hst₂ : InStabilityClass A₂ := by rw [inStabilityClass_iff, hα₂]; norm_num
  have hdist₁ : distinctEigenvalues A₁ = [-1 / 10] := by
    refine (eq_distinctEigenvalues_of_pairwise_lexLt A₁ [-1 / 10] (List.pairwise_singleton _ _)
      fun μ ↦ ?_).symm
    rw [hroots₁]; simp
  have hdist₂ : distinctEigenvalues A₂ = [-1 / 10] := by
    refine (eq_distinctEigenvalues_of_pairwise_lexLt A₂ [-1 / 10] (List.pairwise_singleton _ _)
      fun μ ↦ ?_).symm
    rw [hroots₂]; simp
  have hparts₁ : (eigenJordanPartition A₁ (-1 / 10)).parts = ([2, 1] : List ℕ) := by
    rw [eigenJordanPartition_parts_eq_sum_of_isSimilar_jordanNormalMatrix hr₁
      (Matrix.IsSimilar.refl A₁) (-1 / 10), Fin.sum_univ_two]
    simp; rfl
  have hparts₂ : (eigenJordanPartition A₂ (-1 / 10)).parts = ([3] : List ℕ) := by
    rw [eigenJordanPartition_parts_eq_sum_of_isSimilar_jordanNormalMatrix hr₂
      (Matrix.IsSimilar.refl A₂) (-1 / 10), Fin.sum_univ_one]
    simp
  have hnil : NilpotentLt A₁ A₂ := by
    refine nilpotentLt_of_distinctEigenvalues_eq [-1 / 10] hdist₁ hdist₂
      (by simp : 0 < ([-1 / 10] : List ℂ).length) [2, 1] [3]
      (fun j hj ↦ by omega) (by decide) (by decide) hparts₁ hparts₂ (fun m ↦ ?_) (by decide)
    rcases m with _ | _ | m <;> simp
  have hstab : StabLt A₁ A₂ :=
    stabLt_iff.mpr ⟨hst₁, hst₂, snoLt_iff.mpr (Or.inr ⟨hspec, hnil⟩)⟩
  have hm₂_eq : maxJordanBlockSizeAtAbscissa A₂ = 3 := by
    rw [maxJordanBlockSizeAtAbscissa_of_isSimilar_jordanNormalMatrix hr₂
      (Matrix.IsSimilar.refl A₂), hα₂]
    have hfilt : (Finset.univ.filter fun i : Fin 1 ↦
        ((![-1 / 10] : Fin 1 → ℂ) i).re = -1 / 10) = Finset.univ := by
      ext i; fin_cases i; simp
    rw [hfilt]
    decide
  have hblocks : ∀ μ ∈ A₁.charpoly.roots, ∀ m ∈ (eigenJordanPartition A₁ μ).parts,
      m < maxJordanBlockSizeAtAbscissa A₂ := by
    intro μ hμ m hm
    rw [hroots₁] at hμ
    have hμ_eq : μ = -1 / 10 := by simpa using hμ
    subst hμ_eq
    rw [hparts₁] at hm
    rw [hm₂_eq]
    rcases (by simpa using hm : m = 2 ∨ m = 1) with rfl | rfl <;> omega
  have hpeak₂ : 1 < sSup (Set.range fun t : Set.Ici (0 : ℝ) ↦ solutionNormEnvelope A₂ t) := by
    have hA₂_eq : A₂ = Matrix.upperJordanBlock 3 (-1 / 10) :=
      Matrix.jordanNormalMatrix_fin_one ![3] ![-1 / 10] (by decide)
    have hentry : ‖NormedSpace.exp ((10 : ℝ) • A₂) 0 2‖ = 50 * Real.exp (-1) := by
      rw [hA₂_eq, exp_smul_upperJordanBlock_apply]
      simp only [Fin.val_zero, Fin.val_two, zero_le, ↓reduceIte, Nat.sub_zero]
      rw [norm_div, norm_mul, Complex.norm_exp]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      norm_num
      ring
    have he_inv : (1 : ℝ) / 4 ≤ Real.exp (-1) := by
      have hhalf : (1 : ℝ) / 2 ≤ Real.exp (-1 / 2) := by
        linarith [Real.add_one_le_exp (-1 / 2)]
      have hsq : Real.exp (-1) = Real.exp (-1 / 2) * Real.exp (-1 / 2) := by
        rw [← Real.exp_add]; ring_nf
      rw [hsq]; nlinarith
    have hgt1 : 1 < solutionNormEnvelope A₂ 10 := by
      have hle := Matrix.norm_entry_le_l2OpNorm (NormedSpace.exp ((10 : ℝ) • A₂)) 0 2
      rw [hentry, ← solutionNormEnvelope_def] at hle
      linarith
    exact lt_of_lt_of_le hgt1
      (le_csSup (bddAbove_range_solutionNormEnvelope_of_inStabilityClass hst₂)
        ⟨⟨10, by norm_num⟩, rfl⟩)
  obtain ⟨hdom, hsup_lt⟩ :=
    transient_sup_lt_of_isUnitaryJordan hst₁ hst₂ hU₁ hU₂ (hα₁.trans hα₂.symm) hblocks hpeak₂
  exact ⟨hst₁, hst₂, hU₁, hU₂, hspec, hnil, hstab, hblocks, hpeak₂, hdom, hsup_lt⟩

end Papers.arxiv_2510_08579
