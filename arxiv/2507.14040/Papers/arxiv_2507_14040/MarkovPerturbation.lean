module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Santos Gutierrez, Niccolo Zagli,
   Giulia Carigi, "Markov matrix perturbations to optimize dynamical and entropy functionals",
   arXiv:2507.14040, https://arxiv.org/abs/2507.14040. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Matrix.Stochastic

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Complex.Conformal.Hurwitz
import TauCeti.Topology.LocallyConstant.Preconnected

/-!
# Column-Stochastic Markov Matrices, Bauer–Fike Stability, and Reversible Conditioning

Formalization of Section 2 (`\label{sec:pert_markov}`, lines 252–343 and Remark on diagonalizable
matrices, lines 418–427) of `revised_arxiv.tex`
(`arXiv:2507.14040v2`), proved under standard Lean axioms:

1. Column-stochastic Markov matrices, transpose bridge to `IsStochasticMatrix`, zero-column-sum
   perturbations, unit complex eigenvalue existence, and diagonal bound `M j j < 1` under
   strictly positive stationary probability vectors.
2. Complexification invariance of `L2Operator` norm and `Matrix.l2CondNumber`, Bauer–Fike
   eigenvalue localization and empty spectral annulus around `1`, algebraic simplicity and isolation
   of `1`, symmetric similarity `symmetrizeCol`, reversible orthogonal diagonalization with exact
   `ℓ₂` condition number `√(max u / min u)`, and the reversible Bauer–Fike stability theorem.

## Main declarations

* `constCol_mulVec_eq_zero`, `constCol_mul_eq_zero_of_colSum_eq_zero`,
  `one_vecMul_eq_zero_of_colSum_eq_zero`, `sum_mulVec_eq_zero_of_colSum_eq_zero`,
  `mulVec_eq_iff_isStationaryMeasure_transpose`, `colStochastic_transpose_iff_isStochasticMatrix`,
  `sum_col_eq_zero_of_mem_colStochastic_add`, `one_mem_spectrum_complex_of_mem_colStochastic`,
  `diag_lt_one_of_pos_stationary`
* `univ_erase_nonempty`, `l2_opNorm_map_ofReal`, `l2CondNumber_map_ofReal`,
  `bauerFike_eigenvalue_near_one`, `bauerFike_annulus_empty`,
  `bauerFike_unit_eigenvalue_simple_isolated`,
  `bauerFike_unit_eigenvalue_simple_isolated_of_mem_colStochastic`, `symmetrizeCol`,
  `symmetrizeCol_def`, `symmetrizeCol_apply`, `isSymm_symmetrizeCol_of_reversible`,
  `exists_orthogonal_diag_and_l2CondNumber_of_reversible`, `reversible_bauerFike_stability`,
  `finTwoBauerFikeWitness`

## Source correspondence

Corresponds to `arXiv:2507.14040v2` (`revised_arxiv.tex`),
Section 2:
* Lines 263–297 (`\label{assum:markov}`, `\eqref{eq:inv_mes}`): column-stochastic basics, unit
  eigenvalue, zero-column-sum perturbations, and diagonal entry bound `M j j < 1`.
* Lines 418–427 (Remark: Diagonalizable matrices, citing Mitrophanov 2003): Bauer–Fike spectral
  localization, algebraic simplicity and isolation of `1`, and the reversible `ℓ₂` condition
  number `√(max_i u_i / min_i u_i)`.
-/

public section

open Filter ProbabilityTheory
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2507_14040

/-! ### 1. Column-stochastic Markov matrices and zero-column-sum perturbations -/

section ColumnStochasticBasics

variable {ι : Type*} [Fintype ι]

/-- Applying the rank-one constant-column matrix `u 1ᵀ` to a zero-sum vector yields `0`. -/
theorem constCol_mulVec_eq_zero {u w : ι → ℝ} (hw : ∑ j : ι, w j = 0) :
    (Matrix.of fun i (_ : ι) => u i) *ᵥ w = 0 := by
  ext i; simp [Matrix.mulVec, dotProduct, ← Finset.mul_sum, hw]

/-- Left multiplication of a zero-column-sum matrix by `u 1ᵀ` yields `0`. -/
theorem constCol_mul_eq_zero_of_colSum_eq_zero {u : ι → ℝ} {P : Matrix ι ι ℝ}
    (hP : ∀ j : ι, ∑ i : ι, P i j = 0) : (Matrix.of fun i (_ : ι) => u i) * P = 0 := by
  ext i j; simp [Matrix.mul_apply, ← Finset.mul_sum, hP j]

/-- If every column of `P` sums to `0`, then `1 ᵥ* P = 0`. -/
theorem one_vecMul_eq_zero_of_colSum_eq_zero {P : Matrix ι ι ℝ}
    (hP : ∀ j : ι, ∑ i : ι, P i j = 0) : (1 : ι → ℝ) ᵥ* P = 0 := by
  ext j; simp [Matrix.vecMul, dotProduct, hP j]

/-- If every column of `P` sums to `0`, then `∑ i, (P *ᵥ x) i = 0`. -/
theorem sum_mulVec_eq_zero_of_colSum_eq_zero {P : Matrix ι ι ℝ}
    (hP : ∀ j : ι, ∑ i : ι, P i j = 0) (x : ι → ℝ) : ∑ i : ι, (P *ᵥ x) i = 0 := by
  calc ∑ i : ι, (P *ᵥ x) i
      = ((1 : ι → ℝ) ᵥ* P) ⬝ᵥ x := by simpa [dotProduct] using Matrix.dotProduct_mulVec 1 P x
    _ = 0 := by rw [one_vecMul_eq_zero_of_colSum_eq_zero hP, zero_dotProduct]

/-- Fixed-vector equation `M *ᵥ u = u` is equivalent to `IsStationaryMeasure Mᵀ u`. -/
theorem mulVec_eq_iff_isStationaryMeasure_transpose (M : Matrix ι ι ℝ) (u : ι → ℝ) :
    M *ᵥ u = u ↔ IsStationaryMeasure Mᵀ u := by
  rw [isStationaryMeasure_iff, Matrix.vecMul_transpose]

private lemma map_ofReal_mul (A B : Matrix ι ι ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j; simp [Matrix.mul_apply]

variable [DecidableEq ι]

omit [Fintype ι] in
private lemma map_ofReal_diagonal (f : ι → ℝ) :
    (Matrix.diagonal f).map Complex.ofReal = Matrix.diagonal (fun i => (f i : ℂ)) := by
  ext i j; by_cases hij : i = j <;> simp [hij]

/-- A square matrix is column-stochastic iff its transpose satisfies `IsStochasticMatrix`. -/
theorem colStochastic_transpose_iff_isStochasticMatrix (M : Matrix ι ι ℝ) :
    M ∈ Matrix.colStochastic ℝ ι ↔ IsStochasticMatrix Mᵀ := by
  rw [← Matrix.transpose_mem_rowStochastic_iff_mem_colStochastic,
    isStochasticMatrix_iff_mem_rowStochastic]

/-- If both `M` and `M + P` are column-stochastic, then every column of `P` sums to `0`. -/
theorem sum_col_eq_zero_of_mem_colStochastic_add {M P : Matrix ι ι ℝ}
    (hM : M ∈ Matrix.colStochastic ℝ ι) (hMP : M + P ∈ Matrix.colStochastic ℝ ι) (j : ι) :
    ∑ i : ι, P i j = 0 := by
  have h1 := Matrix.sum_col_of_mem_colStochastic hM j
  have h2 := Matrix.sum_col_of_mem_colStochastic hMP j
  simp only [Matrix.add_apply, Finset.sum_add_distrib] at h2; linarith

private lemma det_map_ofReal (A : Matrix ι ι ℝ) : (A.map Complex.ofReal).det = (A.det : ℂ) := by
  change (Complex.ofRealHom.mapMatrix A).det = Complex.ofRealHom A.det
  rw [RingHom.map_det]

private lemma inv_map_ofReal {X : Matrix ι ι ℝ} (hX : IsUnit X.det) :
    (X.map Complex.ofReal)⁻¹ = X⁻¹.map Complex.ofReal := by
  refine Matrix.inv_eq_right_inv ?_
  rw [← map_ofReal_mul, Matrix.mul_nonsing_inv X hX]
  ext i j; rw [Matrix.map_apply, Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp

/-- Every column-stochastic matrix on a nonempty finite space has `1` in its complex spectrum. -/
theorem one_mem_spectrum_complex_of_mem_colStochastic [Nonempty ι] {M : Matrix ι ι ℝ}
    (hM : M ∈ Matrix.colStochastic ℝ ι) : (1 : ℂ) ∈ spectrum ℂ (M.map Complex.ofReal) := by
  rw [spectrum.mem_iff]
  have hzero : (1 - Mᵀ) *ᵥ (1 : ι → ℝ) = 0 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_transpose,
      Matrix.one_vecMul_of_mem_colStochastic hM, sub_self]
  have hdetT : (1 - Mᵀ).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨1, fun h => by simp at h, hzero⟩
  have hdet : (1 - M).det = 0 := by
    have htr : (1 - M)ᵀ = 1 - Mᵀ := by simp
    rw [← Matrix.det_transpose, htr, hdetT]
  have hmap : algebraMap ℂ (Matrix ι ι ℂ) 1 - M.map Complex.ofReal =
      (1 - M).map Complex.ofReal := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.map_apply, Algebra.algebraMap_eq_smul_one,
      Matrix.smul_apply, smul_eq_mul, Complex.ofReal_sub]
    rw [Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
  intro hu
  exact absurd (by rw [hmap, det_map_ofReal, hdet, Complex.ofReal_zero])
    ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero

/-- On a nontrivial finite space, if `M ∈ Matrix.colStochastic ℝ ι` and every stationary
probability vector `u` satisfies `∀ i, 0 < u i`, then every diagonal entry satisfies `M j j < 1`.
-/
theorem diag_lt_one_of_pos_stationary [Nontrivial ι] {M : Matrix ι ι ℝ}
    (hM : M ∈ Matrix.colStochastic ℝ ι)
    (hpos : ∀ u : ι → ℝ, IsProbDist u → M *ᵥ u = u → ∀ i : ι, 0 < u i) (j₀ : ι) :
    M j₀ j₀ < 1 := by
  by_contra hnot
  have heq : M j₀ j₀ = 1 := le_antisymm (Matrix.le_one_of_mem_colStochastic hM) (not_lt.mp hnot)
  have hzero_sum : ∑ x ∈ Finset.univ.erase j₀, M x j₀ = 0 := by
    have htot := Matrix.sum_col_of_mem_colStochastic hM j₀
    rw [← Finset.add_sum_erase Finset.univ (fun i => M i j₀) (Finset.mem_univ j₀), heq] at htot
    linarith
  have hcol_zero : ∀ i : ι, i ≠ j₀ → M i j₀ = 0 := fun i hi =>
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
      Matrix.nonneg_of_mem_colStochastic (i := k) (j := j₀) hM).mp hzero_sum i
      (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
  let e : ι → ℝ := Pi.single j₀ (1 : ℝ)
  have he_fix : M *ᵥ e = e := by
    ext i
    simp only [e, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    by_cases hij : i = j₀ <;> simp [hij, heq, hcol_zero i]
  obtain ⟨k, hk⟩ := exists_ne j₀
  have hk_pos : 0 < e k := hpos e (isProbDist_pi_single j₀) he_fix k
  simp [e, hk] at hk_pos

end ColumnStochasticBasics

/-! ### 2. Bauer–Fike stability and reversible `ℓ₂` condition number -/

section BauerFikeAndReversible

open scoped Matrix.Norms.L2Operator InnerProductSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- On a nontrivial finite type `ι`, removing any single index leaves a nonempty finset. -/
theorem univ_erase_nonempty [Nontrivial ι] (i₁ : ι) : (Finset.univ.erase i₁).Nonempty := by
  obtain ⟨j, hj⟩ := exists_ne i₁; exact ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩⟩

/-- Under the `L2Operator` norm, complexification `P ↦ P.map Complex.ofReal` preserves operator
norm. -/
theorem l2_opNorm_map_ofReal (P : Matrix ι ι ℝ) : ‖P.map Complex.ofReal‖ = ‖P‖ := by
  refine le_antisymm ?_ ?_
  · rw [Matrix.cstar_norm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg P) fun z => ?_
    let xr : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i => (z.ofLp i).re)
    let xi : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i => (z.ofLp i).im)
    have hzx : ‖z‖ ^ 2 = ‖xr‖ ^ 2 + ‖xi‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, xr, xi, Real.norm_eq_abs, sq_abs,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
    have hwx : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (P.map Complex.ofReal) z‖ ^ 2 =
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) P xr‖ ^ 2 +
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) P xi‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Matrix.ofLp_toEuclideanCLM, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hre : ((P.map Complex.ofReal *ᵥ z.ofLp) i).re = (P *ᵥ xr.ofLp) i := by
        simp [Matrix.mulVec, dotProduct, xr]
      have him : ((P.map Complex.ofReal *ᵥ z.ofLp) i).im = (P *ᵥ xi.ofLp) i := by
        simp [Matrix.mulVec, dotProduct, xi]
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him, Real.norm_eq_abs,
        Real.norm_eq_abs, sq_abs, sq_abs, sq, sq]
    have hbx : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) P xr‖ ≤ ‖P‖ * ‖xr‖ := by
      simpa [Matrix.cstar_norm_def] using (Matrix.toEuclideanCLM (𝕜 := ℝ) P).le_opNorm xr
    have hby : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) P xi‖ ≤ ‖P‖ * ‖xi‖ := by
      simpa [Matrix.cstar_norm_def] using (Matrix.toEuclideanCLM (𝕜 := ℝ) P).le_opNorm xi
    have hsq :
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (P.map Complex.ofReal) z‖ ^ 2 ≤ (‖P‖ * ‖z‖) ^ 2 := by
      calc ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (P.map Complex.ofReal) z‖ ^ 2
          = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) P xr‖ ^ 2 +
              ‖Matrix.toEuclideanCLM (𝕜 := ℝ) P xi‖ ^ 2 := hwx
        _ ≤ (‖P‖ * ‖xr‖) ^ 2 + (‖P‖ * ‖xi‖) ^ 2 := add_le_add
            (pow_le_pow_left₀ (norm_nonneg _) hbx 2) (pow_le_pow_left₀ (norm_nonneg _) hby 2)
        _ = ‖P‖ ^ 2 * (‖xr‖ ^ 2 + ‖xi‖ ^ 2) := by ring
        _ = (‖P‖ * ‖z‖) ^ 2 := by rw [← hzx]; ring
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq
  · rw [Matrix.cstar_norm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (P.map Complex.ofReal)) fun x => ?_
    let xc : EuclideanSpace ℂ ι := WithLp.toLp 2 (fun i => (x.ofLp i : ℂ))
    have hxc : ‖xc‖ = ‖x‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
      simp [EuclideanSpace.norm_sq_eq, xc])
    have hwc : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) P x‖ =
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (P.map Complex.ofReal) xc‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      simp only [EuclideanSpace.norm_sq_eq, Matrix.ofLp_toEuclideanCLM]
      refine Finset.sum_congr rfl fun i _ => ?_
      have heq : (P.map Complex.ofReal *ᵥ xc.ofLp) i = ((P *ᵥ x.ofLp) i : ℂ) := by
        simp [Matrix.mulVec, dotProduct, xc]
      rw [heq, Complex.norm_real]
    rw [hwc, ← hxc, Matrix.cstar_norm_def (P.map Complex.ofReal)]
    exact (Matrix.toEuclideanCLM (𝕜 := ℂ) (P.map Complex.ofReal)).le_opNorm xc

/-- Under `L2Operator`, complexification preserves `Matrix.l2CondNumber`. -/
theorem l2CondNumber_map_ofReal (X : Matrix ι ι ℝ) :
    (X.map Complex.ofReal).l2CondNumber = X.l2CondNumber := by
  rw [Matrix.l2CondNumber_def, Matrix.l2CondNumber_def, l2_opNorm_map_ofReal]
  by_cases hX : IsUnit X
  · rw [inv_map_ofReal ((Matrix.isUnit_iff_isUnit_det _).mp hX), l2_opNorm_map_ofReal]
  · have hnotX : ¬ IsUnit X.det := mt (Matrix.isUnit_iff_isUnit_det _).mpr hX
    have hdet0 : X.det = 0 := by by_contra hne; exact hnotX (Ne.isUnit hne)
    have hnotC : ¬ IsUnit (X.map Complex.ofReal).det := by
      rw [det_map_ofReal, hdet0, Complex.ofReal_zero]; exact not_isUnit_zero
    simp [Matrix.nonsing_inv_apply_not_isUnit _ hnotC,
      Matrix.nonsing_inv_apply_not_isUnit _ hnotX]

private lemma bauerFike_one_or_gap [Nontrivial ι] {M E : Matrix ι ι ℝ} {X : Matrix ι ι ℂ}
    {lam : ι → ℂ} {i₁ : ι} (hX : IsUnit X)
    (hM : M.map Complex.ofReal = X * Matrix.diagonal lam * X⁻¹) (hlam1 : lam i₁ = 1)
    {μ : ℂ} (hμ : Module.End.HasEigenvalue (Matrix.toLin' ((M + E).map Complex.ofReal)) μ) :
    ‖μ - 1‖ ≤ X.l2CondNumber * ‖E‖ ∨
      (Finset.univ.erase i₁).inf' (univ_erase_nonempty i₁) (fun j => ‖1 - lam j‖) -
        X.l2CondNumber * ‖E‖ ≤ ‖μ - 1‖ := by
  rw [show (M + E).map Complex.ofReal = M.map Complex.ofReal + E.map Complex.ofReal by
    ext i j; simp] at hμ
  obtain ⟨j, hj⟩ := Matrix.exists_norm_sub_le_l2CondNumber_mul_of_hasEigenvalue hX hM hμ
  rw [l2_opNorm_map_ofReal] at hj
  by_cases hji : j = i₁
  · left; subst hji; rwa [hlam1] at hj
  · right
    have hgj := Finset.inf'_le (fun k => ‖1 - lam k‖)
      (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
    have htri : ‖1 - lam j‖ ≤ ‖μ - 1‖ + ‖μ - lam j‖ := by
      calc ‖1 - lam j‖ = ‖(1 - μ) + (μ - lam j)‖ := by ring_nf
        _ ≤ ‖1 - μ‖ + ‖μ - lam j‖ := norm_add_le _ _
        _ = ‖μ - 1‖ + ‖μ - lam j‖ := by rw [norm_sub_rev]
    linarith

/-- Bauer–Fike eigenvalue localization near `1` when excluding the Perron index `i₁`. -/
theorem bauerFike_eigenvalue_near_one [Nontrivial ι] {M P : Matrix ι ι ℝ} {X : Matrix ι ι ℂ}
    {lam : ι → ℂ} {i₁ : ι} (hX : IsUnit X)
    (hM : M.map Complex.ofReal = X * Matrix.diagonal lam * X⁻¹) (hlam1 : lam i₁ = 1)
    (hP : X.l2CondNumber * ‖P‖ < (1 / 2 : ℝ) *
      (Finset.univ.erase i₁).inf' (univ_erase_nonempty i₁) (fun j => ‖1 - lam j‖))
    {μ : ℂ} (hμ : Module.End.HasEigenvalue (Matrix.toLin' ((M + P).map Complex.ofReal)) μ)
    (hnear : ‖μ - 1‖ < (1 / 2 : ℝ) *
      (Finset.univ.erase i₁).inf' (univ_erase_nonempty i₁) (fun j => ‖1 - lam j‖)) :
    ‖μ - 1‖ ≤ X.l2CondNumber * ‖P‖ := by
  rcases bauerFike_one_or_gap hX hM hlam1 hμ with h | h <;> [exact h; linarith]

/-- Bauer–Fike empty spectral annulus excluding eigenvalues between `κ * ‖P‖` and `g - κ * ‖P‖`
around `1`. -/
theorem bauerFike_annulus_empty [Nontrivial ι] {M P : Matrix ι ι ℝ} {X : Matrix ι ι ℂ}
    {lam : ι → ℂ} {i₁ : ι} (hX : IsUnit X)
    (hM : M.map Complex.ofReal = X * Matrix.diagonal lam * X⁻¹) (hlam1 : lam i₁ = 1)
    {μ : ℂ} (hμ : Module.End.HasEigenvalue (Matrix.toLin' ((M + P).map Complex.ofReal)) μ)
    (hlo : X.l2CondNumber * ‖P‖ < ‖μ - 1‖) :
    (Finset.univ.erase i₁).inf' (univ_erase_nonempty i₁) (fun j => ‖1 - lam j‖) -
        X.l2CondNumber * ‖P‖ ≤ ‖μ - 1‖ := by
  rcases bauerFike_one_or_gap hX hM hlam1 hμ with h | h <;> [linarith; exact h]

private lemma analyticAt_polynomial_eval (p : Polynomial ℂ) (z : ℂ) :
    AnalyticAt ℂ (fun w => p.eval w) z :=
  Differentiable.analyticAt (fun w => by convert p.differentiableAt (𝕜 := ℂ) (x := w)) z

private lemma rootMultiplicity_eq_analyticOrderNatAt_eval {p : Polynomial ℂ} (hp : p ≠ 0)
    (c : ℂ) : p.rootMultiplicity c = analyticOrderNatAt (fun z => p.eval z) c := by
  classical
  obtain ⟨q, hq_eq, hq_ndvd⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp c
  have hqc : q.eval c ≠ 0 := fun h => hq_ndvd (Polynomial.dvd_iff_isRoot.mpr h)
  have hev : (fun z => p.eval z) =
      ((fun z => z - c) ^ p.rootMultiplicity c) * (fun z => q.eval z) := by
    ext z; conv_lhs => rw [hq_eq]
    simp [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]
  have ha1 : AnalyticAt ℂ (fun z : ℂ => z - c) c := analyticAt_id.sub analyticAt_const
  have ha2 : AnalyticAt ℂ (fun z : ℂ => q.eval z) c := analyticAt_polynomial_eval q c
  have hord_lin : analyticOrderAt (fun z : ℂ => z - c) c = 1 :=
    ha1.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (sub_self c)
      (by rw [((hasDerivAt_id' c).sub_const c).deriv]; exact one_ne_zero)
  have hord_pow : analyticOrderNatAt ((fun z : ℂ => z - c) ^ p.rootMultiplicity c) c =
      p.rootMultiplicity c := by
    rw [analyticOrderNatAt_pow ha1, show analyticOrderNatAt (fun z : ℂ => z - c) c = 1 from by
      simp [analyticOrderNatAt, hord_lin], smul_eq_mul, mul_one]
  have hord_q : analyticOrderNatAt (fun z : ℂ => q.eval z) c = 0 := by
    simp [analyticOrderNatAt, ha2.analyticOrderAt_eq_zero.mpr hqc]
  rw [hev, analyticOrderNatAt_mul (ha1.pow _) ha2]
  · rw [hord_pow, hord_q, add_zero]
  · simp [analyticOrderAt_pow ha1, hord_lin]
  · simp [ha2.analyticOrderAt_eq_zero.mpr hqc]

private lemma tendstoUniformlyOn_charpoly_eval (M P : Matrix ι ι ℝ) (t : ℝ) (K : Set ℂ)
    (hK : IsCompact K) :
    TendstoUniformlyOn (fun s z => ((M + s • P).map Complex.ofReal).charpoly.eval z)
      (fun z => ((M + t • P).map Complex.ofReal).charpoly.eval z) (𝓝 t) K := by
  let F : ℝ × ℂ → ℂ := fun p => (Matrix.scalar ι p.2 - ((M + p.1 • P).map Complex.ofReal)).det
  have hFeq : ∀ s z, ((M + s • P).map Complex.ofReal).charpoly.eval z = F (s, z) := fun s z => by
    have hmat : (((Matrix.charmatrix ((M + s • P).map Complex.ofReal)).map
        (Polynomial.evalRingHom z))) =
        Matrix.scalar ι z - ((M + s • P).map Complex.ofReal) := by
      ext i j; simp only [Matrix.map_apply, Matrix.charmatrix_apply, Matrix.sub_apply,
        Matrix.scalar_apply, Matrix.diagonal_apply, Polynomial.coe_evalRingHom,
        Polynomial.eval_sub, Polynomial.eval_C]; by_cases hij : i = j <;> simp [hij]
    rw [Matrix.charpoly, ← Polynomial.coe_evalRingHom, RingHom.map_det,
      RingHom.mapMatrix_apply, hmat]
  have hcont : Continuous F :=
    Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => by
    simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.map_apply,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hreal : Continuous (fun p : ℝ × ℂ => ((M i j + p.1 * P i j : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_const.add (continuous_fst.mul continuous_const))
    split_ifs <;> [exact continuous_snd.sub hreal; exact continuous_zero.sub hreal])
  have huc := ((isCompact_Icc (a := t - 1) (b := t + 1)).prod hK).uniformContinuousOn_of_continuous
    hcont.continuousOn
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, hucδ⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  refine Filter.eventually_of_mem (Metric.ball_mem_nhds t (lt_min hδ zero_lt_one))
    fun s hs z hz => ?_
  have hs_one : dist s t < 1 := lt_of_lt_of_le hs (min_le_right _ _)
  rw [Real.dist_eq, abs_sub_lt_iff] at hs_one
  rw [hFeq s z, hFeq t z, dist_comm]
  exact hucδ (s, z) ⟨⟨by linarith, by linarith⟩, hz⟩ (t, z) ⟨⟨by linarith, by linarith⟩, hz⟩
    (by simpa [Prod.dist_eq] using lt_of_lt_of_le hs (min_le_left _ _))

/-- Algebraic simplicity and spectral isolation of the perturbed unit eigenvalue `1` under the
Bauer–Fike separation condition. -/
theorem bauerFike_unit_eigenvalue_simple_isolated [Nontrivial ι] {M P : Matrix ι ι ℝ}
    {X : Matrix ι ι ℂ} {lam : ι → ℂ} {i₁ : ι} (hX : IsUnit X)
    (hM : M.map Complex.ofReal = X * Matrix.diagonal lam * X⁻¹)
    (hlam1 : lam i₁ = 1)
    (hP : X.l2CondNumber * ‖P‖ < (1 / 2 : ℝ) *
      (Finset.univ.erase i₁).inf' (univ_erase_nonempty i₁) (fun j => ‖1 - lam j‖))
    (h1 : (1 : ℂ) ∈ spectrum ℂ ((M + P).map Complex.ofReal)) :
    ((M + P).map Complex.ofReal).charpoly.rootMultiplicity 1 = 1 ∧
      ∀ μ ∈ spectrum ℂ ((M + P).map Complex.ofReal), ‖μ - 1‖ <
        (Finset.univ.erase i₁).inf' (univ_erase_nonempty i₁) (fun j => ‖1 - lam j‖) -
          X.l2CondNumber * ‖P‖ → μ = 1 := by
  classical
  set g := (Finset.univ.erase i₁).inf' (univ_erase_nonempty i₁) (fun j => ‖1 - lam j‖)
  have hXP_nonneg : 0 ≤ X.l2CondNumber * ‖P‖ :=
    mul_nonneg X.l2CondNumber_nonneg (norm_nonneg P)
  have hg_pos : 0 < g := by
    have hP' : X.l2CondNumber * ‖P‖ < (1 / 2 : ℝ) * g := hP
    linarith
  have hlam_ne : ∀ j : ι, j ≠ i₁ → lam j ≠ 1 := fun j hj => by
    have hle : g ≤ ‖1 - lam j‖ :=
      Finset.inf'_le (fun k => ‖1 - lam k‖) (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
    exact (sub_ne_zero.mp (norm_pos_iff.mp (hg_pos.trans_le hle))).symm
  set R : ℝ := g / 2
  have hR_pos : 0 < R := half_pos hg_pos
  let f : ℝ → ℂ → ℂ := fun t z => ((M + t • P).map Complex.ofReal).charpoly.eval z
  let N : ℝ → ℕ := fun t => ∑ᶠ z ∈ Metric.ball (1 : ℂ) R, analyticOrderNatAt (f t) z
  have hno_sphere : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ Metric.sphere (1 : ℂ) R, f t z ≠ 0 := by
    intro t ht z hz hfz
    obtain ⟨v, hv, hev⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp
      (Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hfz)
    have hev' : Matrix.toLin' ((M + t • P).map Complex.ofReal) v = z • v := by
      rw [Matrix.toLin'_apply']; exact hev
    have hEig := Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr hev', hv⟩
    have hnorm_tP : ‖t • P‖ ≤ ‖P‖ := by
      rw [norm_smul, Real.norm_of_nonneg ht.1]; exact mul_le_of_le_one_left (norm_nonneg P) ht.2
    have hPt : X.l2CondNumber * ‖t • P‖ < R :=
      (mul_le_mul_of_nonneg_left hnorm_tP X.l2CondNumber_nonneg).trans_lt
        ((show R = 1 / 2 * g by dsimp [R]; ring) ▸ hP)
    have hzR : ‖z - 1‖ = R := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
    rcases bauerFike_one_or_gap hX hM hlam1 hEig with h | h
    · linarith
    · change g - X.l2CondNumber * ‖t • P‖ ≤ ‖z - 1‖ at h; dsimp [R] at hPt hzR; linarith
  have hloc : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ᶠ s in 𝓝[Set.Icc (0 : ℝ) 1] t, N s = N t := fun t ht =>
    Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (TauCeti.eventually_finsum_analyticOrderNatAt_ball_eq
        (fun z _ => analyticAt_polynomial_eval _ z)
        (Filter.Eventually.of_forall fun s z _ => analyticAt_polynomial_eval _ z)
        (tendstoUniformlyOn_charpoly_eval M P t (Metric.sphere 1 R) (isCompact_sphere 1 R))
        (hno_sphere t ht))
  have hN0 : N 0 = 1 := by
    have hcp0 : (M.map Complex.ofReal).charpoly =
        ∏ j : ι, (Polynomial.X - Polynomial.C (lam j)) := by
      rw [hM, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
        Matrix.nonsing_inv_mul X ((Matrix.isUnit_iff_isUnit_det _).mp hX), Matrix.one_mul,
        Matrix.charpoly_diagonal]
    have hcp0_ne : (M.map Complex.ofReal).charpoly ≠ 0 := (Matrix.charpoly_monic _).ne_zero
    have hf0 : f 0 = fun z => ∏ j : ι, (z - lam j) := by ext z; simp [f, hcp0, Polynomial.eval_prod]
    have hord1 : analyticOrderNatAt (f 0) 1 = 1 := by
      rw [show f 0 = fun z => (M.map Complex.ofReal).charpoly.eval z by ext z; simp [f],
        ← rootMultiplicity_eq_analyticOrderNatAt_eval hcp0_ne 1, hcp0,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₁), hlam1,
        Polynomial.rootMultiplicity_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
          (Finset.prod_ne_zero_iff.mpr fun _ _ => Polynomial.X_sub_C_ne_zero _))]
      have hne0 : (∏ j ∈ Finset.univ.erase i₁,
          (Polynomial.X - Polynomial.C (lam j))).eval 1 ≠ 0 := by
        rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
        exact fun j hj => by simp [sub_ne_zero.mpr (hlam_ne j (Finset.mem_erase.mp hj).1).symm]
      rw [show (Polynomial.X - Polynomial.C (1 : ℂ)) = Polynomial.X - Polynomial.C 1 from rfl,
        Polynomial.rootMultiplicity_X_sub_C, Polynomial.rootMultiplicity_eq_zero hne0]
      simp
    have hspec_eq : ∀ z, (if z ∈ Metric.ball (1 : ℂ) R then analyticOrderNatAt (f 0) z else 0) =
        if z = 1 then analyticOrderNatAt (f 0) 1 else 0 := fun z => by
      by_cases hz1 : z = 1
      · subst hz1; simp [Metric.mem_ball_self hR_pos]
      · by_cases hzb : z ∈ Metric.ball (1 : ℂ) R
        · have hfz : f 0 z ≠ 0 := by
            rw [hf0, Finset.prod_ne_zero_iff]
            intro j _; by_cases hji : j = i₁
            · subst hji; rw [hlam1]; exact sub_ne_zero.mpr hz1
            · have hgj : g ≤ ‖1 - lam j‖ := Finset.inf'_le (fun k => ‖1 - lam k‖)
                (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
              have hzR : ‖z - 1‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hzb
              intro heq; have hzx : z = lam j := sub_eq_zero.mp heq; subst hzx
              rw [norm_sub_rev] at hzR; dsimp [R] at hzR; linarith
          simp [hz1, hzb, analyticOrderNatAt, analyticOrderAt_eq_zero.mpr (.inr hfz)]
        · simp [hz1, hzb]
    change (∑ᶠ z ∈ Metric.ball (1 : ℂ) R, analyticOrderNatAt (f 0) z) = 1
    simp_rw [finsum_mem_def, Set.indicator_apply, hspec_eq]
    have hsum_single :
        (∑ᶠ z : ℂ, if z = 1 then analyticOrderNatAt (f 0) 1 else 0) =
          if (1 : ℂ) = 1 then analyticOrderNatAt (f 0) 1 else 0 :=
      finsum_eq_single (fun z => if z = 1 then analyticOrderNatAt (f 0) 1 else 0) 1
        fun z hz => ite_eq_right_iff.mpr fun h => absurd h hz
    exact hsum_single.trans (by simp [hord1])
  have hN1 : N 1 = 1 :=
    (isPreconnected_Icc.apply_eq_of_eventually_eq hloc ⟨zero_le_one, le_rfl⟩
      ⟨le_rfl, zero_le_one⟩).trans hN0
  have hcp1_ne : ((M + P).map Complex.ofReal).charpoly ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  have hf1_eq : (fun z => ((M + P).map Complex.ofReal).charpoly.eval z) = f 1 := by
    ext z; simp [f]
  have h1_pos : 1 ≤ ((M + P).map Complex.ofReal).charpoly.rootMultiplicity 1 := by
    rw [Nat.succ_le_iff, Polynomial.rootMultiplicity_pos hcp1_ne]
    exact Matrix.mem_spectrum_iff_isRoot_charpoly.mp h1
  have h1_le : ((M + P).map Complex.ofReal).charpoly.rootMultiplicity 1 ≤ 1 := by
    rw [rootMultiplicity_eq_analyticOrderNatAt_eval hcp1_ne 1, hf1_eq]
    have hana1 : AnalyticOnNhd ℂ (f 1) (Metric.closedBall (1 : ℂ) R) :=
      fun z _ => analyticAt_polynomial_eval _ z
    exact (hana1.meromorphicOn.analyticOrderNatAt_le_finsum_ball
      (Metric.mem_ball_self hR_pos)).trans_eq hN1
  have h1_ord : analyticOrderNatAt (f 1) 1 = 1 := by
    rw [← hf1_eq, ← rootMultiplicity_eq_analyticOrderNatAt_eval hcp1_ne 1]
    exact le_antisymm h1_le h1_pos
  refine ⟨le_antisymm h1_le h1_pos, fun μ hμ hdist => ?_⟩
  have hμ_eig : Module.End.HasEigenvalue (Matrix.toLin' ((M + P).map Complex.ofReal)) μ := by
    obtain ⟨v, hv, hev⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
    have hev' : Matrix.toLin' ((M + P).map Complex.ofReal) v = μ • v := by
      rw [Matrix.toLin'_apply']; exact hev
    exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr hev', hv⟩
  have hμ_near : ‖μ - 1‖ < R := by
    by_contra hge
    dsimp [R] at hge
    have hge_ann := bauerFike_annulus_empty hX hM hlam1 hμ_eig (by linarith [not_lt.mp hge])
    linarith
  by_contra hne
  have hμ_ball : μ ∈ Metric.ball (1 : ℂ) R := by simpa [Metric.mem_ball, dist_eq_norm] using hμ_near
  have hμ_ord : 1 ≤ analyticOrderNatAt (f 1) μ := by
    rw [← hf1_eq, ← rootMultiplicity_eq_analyticOrderNatAt_eval hcp1_ne μ,
      Nat.succ_le_iff, Polynomial.rootMultiplicity_pos hcp1_ne]
    exact Matrix.mem_spectrum_iff_isRoot_charpoly.mp hμ
  let S₀ : Finset ℂ := ((M + P).map Complex.ofReal).charpoly.roots.toFinset
  have hsupp : Function.support (fun z => if z ∈ Metric.ball (1 : ℂ) R then
      analyticOrderNatAt (f 1) z else 0) ⊆ S₀ := fun z hz => by
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hz
    have hroot : ((M + P).map Complex.ofReal).charpoly.IsRoot z := by
      rw [Polynomial.IsRoot.def, show ((M + P).map Complex.ofReal).charpoly.eval z = f 1 z from
        congrFun hf1_eq z]
      by_contra hnz
      exact hz.2 (by simp [analyticOrderNatAt, analyticOrderAt_eq_zero.mpr (.inr hnz)])
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hcp1_ne).mpr hroot)
  have hN1_sum : N 1 = ∑ z ∈ S₀, if z ∈ Metric.ball (1 : ℂ) R then
      analyticOrderNatAt (f 1) z else 0 := by
    change (∑ᶠ z ∈ Metric.ball (1 : ℂ) R, analyticOrderNatAt (f 1) z) = _
    rw [finsum_mem_def]; exact finsum_eq_sum_of_support_subset _ hsupp
  have hle_sub : ({1, μ} : Finset ℂ) ⊆ S₀ := fun z hz => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> exact Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots hcp1_ne).mpr
        (Matrix.mem_spectrum_iff_isRoot_charpoly.mp (by assumption)))
  have hsum2 : 2 ≤ N 1 := by
    rw [hN1_sum]
    calc 2 ≤ analyticOrderNatAt (f 1) 1 + analyticOrderNatAt (f 1) μ := by omega
      _ = ∑ z ∈ ({1, μ} : Finset ℂ),
            (if z ∈ Metric.ball (1 : ℂ) R then analyticOrderNatAt (f 1) z else 0) := by
          rw [Finset.sum_pair (fun h => hne h.symm)]
          simp only [Metric.mem_ball_self hR_pos, hμ_ball, ↓reduceIte]
      _ ≤ ∑ z ∈ S₀, (if z ∈ Metric.ball (1 : ℂ) R then analyticOrderNatAt (f 1) z else 0) :=
          Finset.sum_le_sum_of_subset hle_sub
  linarith

/-- Algebraic simplicity and spectral isolation of the perturbed unit eigenvalue `1` when
`M + P` is column-stochastic under the Bauer–Fike separation condition. -/
theorem bauerFike_unit_eigenvalue_simple_isolated_of_mem_colStochastic [Nontrivial ι]
    {M P : Matrix ι ι ℝ} {X : Matrix ι ι ℂ} {lam : ι → ℂ} {i₁ : ι} (hX : IsUnit X)
    (hM : M.map Complex.ofReal = X * Matrix.diagonal lam * X⁻¹)
    (hlam1 : lam i₁ = 1)
    (hP : X.l2CondNumber * ‖P‖ < (1 / 2 : ℝ) *
      (Finset.univ.erase i₁).inf' (univ_erase_nonempty i₁) (fun j => ‖1 - lam j‖))
    (hMP : M + P ∈ Matrix.colStochastic ℝ ι) :
    ((M + P).map Complex.ofReal).charpoly.rootMultiplicity 1 = 1 ∧
      ∀ μ ∈ spectrum ℂ ((M + P).map Complex.ofReal), ‖μ - 1‖ <
        (Finset.univ.erase i₁).inf' (univ_erase_nonempty i₁) (fun j => ‖1 - lam j‖) -
          X.l2CondNumber * ‖P‖ → μ = 1 :=
  bauerFike_unit_eigenvalue_simple_isolated hX hM hlam1 hP
    (one_mem_spectrum_complex_of_mem_colStochastic hMP)

/-- Symmetric similarity transform `D⁻¹ * M * D` with `D = diagonal (fun i => √(u i))`. -/
noncomputable def symmetrizeCol (M : Matrix ι ι ℝ) (u : ι → ℝ) : Matrix ι ι ℝ :=
  (Matrix.diagonal fun i => √(u i))⁻¹ * M * Matrix.diagonal fun i => √(u i)

/-- Definitional equality for `symmetrizeCol`. -/
theorem symmetrizeCol_def (M : Matrix ι ι ℝ) (u : ι → ℝ) :
    symmetrizeCol M u =
      (Matrix.diagonal fun i => √(u i))⁻¹ * M * Matrix.diagonal fun i => √(u i) := by
  rfl

private lemma inv_diagonal_sqrt {u : ι → ℝ} (hu : ∀ i : ι, 0 < u i) :
    (Matrix.diagonal fun i => √(u i))⁻¹ = Matrix.diagonal fun i => (√(u i))⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.diagonal_mul_diagonal]
  ext i j; by_cases hij : i = j
  · subst hij; simp [mul_inv_cancel₀ (Real.sqrt_pos.mpr (hu i)).ne']
  · simp [hij]

/-- Entrywise formula for `symmetrizeCol` when `∀ i, 0 < u i`. -/
@[simp, grind =]
theorem symmetrizeCol_apply {M : Matrix ι ι ℝ} {u : ι → ℝ} (hu : ∀ i : ι, 0 < u i) (i j : ι) :
    symmetrizeCol M u i j = (√(u i))⁻¹ * M i j * √(u j) := by
  rw [symmetrizeCol_def, inv_diagonal_sqrt hu, Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- If `M` satisfies detailed balance wrt `u > 0`, then `symmetrizeCol M u` is symmetric. -/
theorem isSymm_symmetrizeCol_of_reversible {M : Matrix ι ι ℝ} {u : ι → ℝ}
    (hu : ∀ i : ι, 0 < u i) (hrev : ∀ i j : ι, u j * M i j = u i * M j i) :
    (symmetrizeCol M u).IsSymm := by
  ext i j; rw [Matrix.transpose_apply, symmetrizeCol_apply hu j i, symmetrizeCol_apply hu i j]
  have hsi : 0 < √(u i) := Real.sqrt_pos.mpr (hu i)
  have hsj : 0 < √(u j) := Real.sqrt_pos.mpr (hu j)
  have hij := hrev i j
  field_simp [hsi.ne', hsj.ne']; rw [Real.sq_sqrt (hu i).le, Real.sq_sqrt (hu j).le]; linarith

/-- Diagonalization of a `u`-reversible column-stochastic matrix with `X = diag(√u) * Q` and
exact `ℓ₂` condition number `√(max_i u_i / min_i u_i)`. -/
theorem exists_orthogonal_diag_and_l2CondNumber_of_reversible [Nonempty ι] {M : Matrix ι ι ℝ}
    {u : ι → ℝ} (hu : ∀ i : ι, 0 < u i) (hrev : ∀ i j : ι, u j * M i j = u i * M j i) :
    ∃ (Q : Matrix ι ι ℝ) (d : ι → ℝ),
      Q ∈ Matrix.orthogonalGroup ι ℝ ∧
      let X := Matrix.diagonal (fun i => √(u i)) * Q
      IsUnit X ∧ M = X * Matrix.diagonal d * X⁻¹ ∧
        X.l2CondNumber = √((Finset.univ.sup' Finset.univ_nonempty u) /
            (Finset.univ.inf' Finset.univ_nonempty u)) := by
  have hS : (symmetrizeCol M u).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (isSymm_symmetrizeCol_of_reversible hu hrev)
  let Q : Matrix ι ι ℝ := (hS.eigenvectorUnitary : Matrix ι ι ℝ)
  let d : ι → ℝ := hS.eigenvalues
  have hQ_orth : Q ∈ Matrix.orthogonalGroup ι ℝ := hS.eigenvectorUnitary.2
  have hQQ : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff ι ℝ).mp hQ_orth
  let D : Matrix ι ι ℝ := Matrix.diagonal fun i => √(u i)
  have hD_inv : D⁻¹ = Matrix.diagonal fun i => (√(u i))⁻¹ := inv_diagonal_sqrt hu
  have hD_mul_inv : D * D⁻¹ = 1 := by
    rw [hD_inv, Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j
    · subst hij; simp [mul_inv_cancel₀ (Real.sqrt_pos.mpr (hu i)).ne']
    · simp [hij]
  let X : Matrix ι ι ℝ := D * Q
  have hX_inv : X⁻¹ = Qᵀ * D⁻¹ := Matrix.inv_eq_right_inv (by
    calc (D * Q) * (Qᵀ * D⁻¹) = D * (Q * Qᵀ) * D⁻¹ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hQQ, Matrix.mul_one, hD_mul_inv])
  have hS_spec : symmetrizeCol M u = Q * Matrix.diagonal d * Qᵀ := by
    simpa [Unitary.conjStarAlgAut_apply, Q, d, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hS.spectral_theorem
  have hM_eq : M = X * Matrix.diagonal d * X⁻¹ := by
    calc M = (D * D⁻¹) * M * (D * D⁻¹) := by rw [hD_mul_inv, Matrix.one_mul, Matrix.mul_one]
      _ = D * (D⁻¹ * M * D) * D⁻¹ := by simp only [Matrix.mul_assoc]
      _ = D * (Q * Matrix.diagonal d * Qᵀ) * D⁻¹ := by rw [← hS_spec, symmetrizeCol_def]
      _ = X * Matrix.diagonal d * X⁻¹ := by rw [hX_inv]; simp only [X, Matrix.mul_assoc]
  have hcond_eq : X.l2CondNumber = D.l2CondNumber := by
    have hQ_unit : Q ∈ Matrix.unitaryGroup ι ℝ := Matrix.mem_unitaryGroup_iff.mpr
      (by simpa [Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial] using hQQ)
    have hc := Matrix.l2CondNumber_unitary_mul_mul D (U₁ := (1 : Matrix ι ι ℝ)) (U₂ := Q)
      (Submonoid.one_mem _) hQ_unit
    rwa [Matrix.one_mul] at hc
  have hnorm_pos_sup : ∀ f : ι → ℝ, (∀ i, 0 < f i) →
      ‖f‖ = Finset.univ.sup' Finset.univ_nonempty f := fun f hf => by
    refine le_antisymm ?_ ?_
    · refine (pi_norm_le_iff_of_nonneg (Finset.le_sup'_of_le f
        (Finset.mem_univ (Classical.arbitrary ι)) (hf _).le)).mpr fun i => ?_
      rw [Real.norm_eq_abs, abs_of_pos (hf i)]; exact Finset.le_sup' f (Finset.mem_univ i)
    · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ => ?_
      simpa [Real.norm_eq_abs, abs_of_pos (hf i)] using norm_le_pi_norm f i
  have hD_norm : ‖D‖ = √(Finset.univ.sup' Finset.univ_nonempty u) := by
    rw [Matrix.l2_opNorm_diagonal, hnorm_pos_sup _ fun i => Real.sqrt_pos.mpr (hu i)]
    refine le_antisymm (Finset.sup'_le _ _ fun i _ =>
      Real.sqrt_le_sqrt (Finset.le_sup' u (Finset.mem_univ i))) ?_
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty u
    rw [hi₀]; exact Finset.le_sup' (fun i => √(u i)) (Finset.mem_univ i₀)
  have hDinv_norm : ‖D⁻¹‖ = (√(Finset.univ.inf' Finset.univ_nonempty u))⁻¹ := by
    rw [hD_inv, Matrix.l2_opNorm_diagonal,
      hnorm_pos_sup _ fun i => inv_pos.mpr (Real.sqrt_pos.mpr (hu i))]
    have hinf_pos : 0 < Finset.univ.inf' Finset.univ_nonempty u :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ => hu i
    refine le_antisymm (Finset.sup'_le _ _ fun i _ =>
      inv_anti₀ (Real.sqrt_pos.mpr hinf_pos)
        (Real.sqrt_le_sqrt (Finset.inf'_le u (Finset.mem_univ i)))) ?_
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty u
    rw [hi₀]; exact Finset.le_sup' (fun i => (√(u i))⁻¹) (Finset.mem_univ i₀)
  have hD_cond : D.l2CondNumber =
      √((Finset.univ.sup' Finset.univ_nonempty u) /
        (Finset.univ.inf' Finset.univ_nonempty u)) := by
    rw [Matrix.l2CondNumber_def, hD_norm, hDinv_norm, Real.sqrt_div' _
      (Finset.le_inf' Finset.univ_nonempty u fun i _ => (hu i).le), div_eq_mul_inv]
  exact ⟨Q, d, hQ_orth, (isUnit_iff_exists_inv.mpr ⟨D⁻¹, hD_mul_inv⟩).mul
    (isUnit_iff_exists_inv.mpr ⟨Qᵀ, hQQ⟩), hM_eq, hcond_eq.trans hD_cond⟩

/-- Reversible Bauer–Fike perturbation theorem: detailed balance wrt `u > 0` yields real
eigenvalues `d` and simplicity/isolation of `1` for `M + P` when
`√(max u / min u) * ‖P‖ < (1 / 2) * min_{j ≠ i₁} |1 - d j|`. -/
theorem reversible_bauerFike_stability [Nontrivial ι] {M P : Matrix ι ι ℝ} {u : ι → ℝ}
    (hu : ∀ i : ι, 0 < u i) (hrev : ∀ i j : ι, u j * M i j = u i * M j i)
    (hMP_col : M + P ∈ Matrix.colStochastic ℝ ι) :
    ∃ (d : ι → ℝ), (M.map Complex.ofReal).charpoly =
        ∏ j : ι, (Polynomial.X - Polynomial.C (d j : ℂ)) ∧
      ∀ (i₁ : ι), d i₁ = 1 →
        √((Finset.univ.sup' Finset.univ_nonempty u) /
            (Finset.univ.inf' Finset.univ_nonempty u)) * ‖P‖ <
          (1 / 2 : ℝ) * (Finset.univ.erase i₁).inf' (univ_erase_nonempty i₁)
            (fun j => |1 - d j|) →
        ((M + P).map Complex.ofReal).charpoly.rootMultiplicity 1 = 1 ∧
          ∀ μ ∈ spectrum ℂ ((M + P).map Complex.ofReal),
            ‖μ - 1‖ < (Finset.univ.erase i₁).inf' (univ_erase_nonempty i₁) (fun j => |1 - d j|) -
              √((Finset.univ.sup' Finset.univ_nonempty u) /
                  (Finset.univ.inf' Finset.univ_nonempty u)) * ‖P‖ →
              μ = 1 := by
  obtain ⟨Q, d, -, hX_unit, hM_eq, hX_cond⟩ :=
    exists_orthogonal_diag_and_l2CondNumber_of_reversible hu hrev
  let X := Matrix.diagonal (fun i => √(u i)) * Q
  have hX_det : IsUnit X.det := (Matrix.isUnit_iff_isUnit_det _).mp hX_unit
  have hXC_unit : IsUnit (X.map Complex.ofReal) := by
    rw [Matrix.isUnit_iff_isUnit_det, det_map_ofReal]; exact hX_det.map Complex.ofRealHom
  have hMC_eq : M.map Complex.ofReal =
      (X.map Complex.ofReal) * Matrix.diagonal (fun i => (d i : ℂ)) * (X.map Complex.ofReal)⁻¹ := by
    rw [inv_map_ofReal hX_det]; conv_lhs => rw [hM_eq]
    rw [map_ofReal_mul, map_ofReal_mul, map_ofReal_diagonal]
  have hcp : (M.map Complex.ofReal).charpoly =
      ∏ j : ι, (Polynomial.X - Polynomial.C (d j : ℂ)) := by
    rw [hMC_eq, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul (X.map Complex.ofReal) ((Matrix.isUnit_iff_isUnit_det _).mp hXC_unit),
      Matrix.one_mul, Matrix.charpoly_diagonal]
  refine ⟨d, hcp, fun i₁ hd1 hP => ?_⟩
  have hlam_eq : ∀ j : ι, ‖(1 : ℂ) - (d j : ℂ)‖ = |1 - d j| := fun j => by
    rw [show (1 : ℂ) - (d j : ℂ) = ((1 - d j : ℝ) : ℂ) by simp, Complex.norm_real,
      Real.norm_eq_abs]
  have hP' : (X.map Complex.ofReal).l2CondNumber * ‖P‖ < (1 / 2 : ℝ) *
      (Finset.univ.erase i₁).inf' (univ_erase_nonempty i₁) (fun j => ‖(1 : ℂ) - (d j : ℂ)‖) := by
    simp_rw [hlam_eq]; rwa [l2CondNumber_map_ofReal, hX_cond]
  have hres := bauerFike_unit_eigenvalue_simple_isolated_of_mem_colStochastic
    hXC_unit hMC_eq (by simp [hd1]) hP' hMP_col
  refine ⟨hres.1, fun μ hμ hdist => hres.2 μ hμ ?_⟩
  simp_rw [hlam_eq]; rwa [l2CondNumber_map_ofReal, hX_cond]

private lemma l2_opNorm_symm_antiDiag_finTwo (c : ℝ) (hc : 0 ≤ c) :
    ‖(Matrix.of ![![-c, c], ![c, -c]] : Matrix (Fin 2) (Fin 2) ℝ)‖ = 2 * c := by
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-c, c], ![c, -c]]
  have h1 : ‖P‖ ≤ 2 * c := by
    rw [Matrix.cstar_norm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun x =>
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fin.sum_univ_two, P,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (c * (x.ofLp 0 + x.ofLp 1))]
  have h2 : 2 * c ≤ ‖P‖ := by
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
    have hx_sq : ‖x‖ ^ 2 = 2 := by
      simp [EuclideanSpace.norm_sq_eq, x, Fin.sum_univ_two]; norm_num
    have hPx_sq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) P x‖ ^ 2 = (2 * c) ^ 2 * 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Matrix.ofLp_toEuclideanCLM,
        Matrix.mulVec, dotProduct, P, x, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      ring
    have hle := (Matrix.toEuclideanCLM (𝕜 := ℝ) P).le_opNorm x
    rw [← Matrix.cstar_norm_def] at hle
    have hsq : (2 * c) ^ 2 * 2 ≤ ‖P‖ ^ 2 * 2 := by
      rw [← hPx_sq, ← hx_sq, ← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hle 2
    exact (sq_le_sq₀ (by linarith) (norm_nonneg P)).mp (by linarith)
  exact le_antisymm h1 h2

/-- Non-degenerate `Fin 2` witness instantiating `diag_lt_one_of_pos_stationary`,
`exists_orthogonal_diag_and_l2CondNumber_of_reversible`, and `reversible_bauerFike_stability`
on the symmetric reversible chain `M = !![3 / 4, 1 / 4; 1 / 4, 3 / 4]`, uniform stationary
distribution `u = fun _ => 1 / 2`, and small perturbation
`P = !![-1 / 16, 1 / 16; 1 / 16, -1 / 16]`. -/
theorem finTwoBauerFikeWitness :
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![(3 / 4 : ℝ), 1 / 4; 1 / 4, 3 / 4]
    let u : Fin 2 → ℝ := fun _ => 1 / 2
    let P : Matrix (Fin 2) (Fin 2) ℝ := !![(-1 / 16 : ℝ), 1 / 16; 1 / 16, -1 / 16]
    M ∈ Matrix.colStochastic ℝ (Fin 2) ∧ M + P ∈ Matrix.colStochastic ℝ (Fin 2) ∧ P ≠ 0 ∧
      IsProbDist u ∧ M *ᵥ u = u ∧ (∀ i : Fin 2, 0 < u i) ∧
      (∀ i j : Fin 2, u j * M i j = u i * M j i) ∧
      (∀ j₀ : Fin 2, M j₀ j₀ < 1) ∧
      (∃ (Q : Matrix (Fin 2) (Fin 2) ℝ) (d : Fin 2 → ℝ),
        Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
        let X := Matrix.diagonal (fun i => √(u i)) * Q
        IsUnit X ∧ M = X * Matrix.diagonal d * X⁻¹ ∧ X.l2CondNumber = 1) ∧
      ((M + P).map Complex.ofReal).charpoly.rootMultiplicity 1 = 1 ∧
      ∀ μ ∈ spectrum ℂ ((M + P).map Complex.ofReal), ‖μ - 1‖ < (3 / 8 : ℝ) → μ = 1 := by
  dsimp only
  set M : Matrix (Fin 2) (Fin 2) ℝ := !![(3 / 4 : ℝ), 1 / 4; 1 / 4, 3 / 4]
  set u : Fin 2 → ℝ := fun _ => 1 / 2
  set P : Matrix (Fin 2) (Fin 2) ℝ := !![(-1 / 16 : ℝ), 1 / 16; 1 / 16, -1 / 16]
  have hM_col : M ∈ Matrix.colStochastic ℝ (Fin 2) :=
    Matrix.mem_colStochastic_iff_sum.mpr
      ⟨fun i j => by fin_cases i <;> fin_cases j <;> norm_num [M],
       fun j => by fin_cases j <;> norm_num [M, Fin.sum_univ_two]⟩
  have hMP_col : M + P ∈ Matrix.colStochastic ℝ (Fin 2) :=
    Matrix.mem_colStochastic_iff_sum.mpr
      ⟨fun i j => by fin_cases i <;> fin_cases j <;> norm_num [M, P],
       fun j => by fin_cases j <;> norm_num [M, P, Fin.sum_univ_two]⟩
  have hP_ne : P ≠ 0 := fun h => by
    have h00 := congr_fun (congr_fun h 0) 0
    norm_num [P] at h00
  have hu_pos : ∀ i : Fin 2, 0 < u i := fun _ => by norm_num [u]
  have hu_prob : IsProbDist u :=
    isProbDist_iff.mpr ⟨fun i => (hu_pos i).le, by norm_num [u, Fin.sum_univ_two]⟩
  have hMu : M *ᵥ u = u := by
    ext i; fin_cases i <;> norm_num [M, u, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hrev : ∀ i j : Fin 2, u j * M i j = u i * M j i := fun i j => by
    fin_cases i <;> fin_cases j <;> norm_num [M, u]
  have hpos_stat : ∀ v : Fin 2 → ℝ, IsProbDist v → M *ᵥ v = v → ∀ i : Fin 2, 0 < v i := by
    intro v hv_prob hv_fix i
    have hv0 : (3 / 4 : ℝ) * v 0 + (1 / 4 : ℝ) * v 1 = v 0 := by
      simpa [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hv_fix 0
    have hvsum : v 0 + v 1 = 1 := by simpa [Fin.sum_univ_two] using hv_prob.sum_eq_one
    fin_cases i <;> simp <;> linarith
  have hdiag_lt : ∀ j₀ : Fin 2, M j₀ j₀ < 1 :=
    diag_lt_one_of_pos_stationary hM_col hpos_stat
  have hsup : Finset.univ.sup' Finset.univ_nonempty u = 1 / 2 :=
    le_antisymm (Finset.sup'_le _ _ fun _ _ => by norm_num [u])
      (le_trans (by norm_num [u]) (Finset.le_sup' u (Finset.mem_univ 0)))
  have hinf : Finset.univ.inf' Finset.univ_nonempty u = 1 / 2 :=
    le_antisymm (le_trans (Finset.inf'_le u (Finset.mem_univ 0)) (by norm_num [u]))
      (Finset.le_inf' _ _ fun _ _ => by norm_num [u])
  have hkappa : √((Finset.univ.sup' Finset.univ_nonempty u) /
      (Finset.univ.inf' Finset.univ_nonempty u)) = 1 := by
    rw [hsup, hinf]; norm_num
  obtain ⟨Q, d₀, hQ_orth, hX_unit, hM_diag, hX_cond⟩ :=
    exists_orthogonal_diag_and_l2CondNumber_of_reversible hu_pos hrev
  have hdiag_witness :
      ∃ (Q : Matrix (Fin 2) (Fin 2) ℝ) (d : Fin 2 → ℝ),
        Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
        let X := Matrix.diagonal (fun i => √(u i)) * Q
        IsUnit X ∧ M = X * Matrix.diagonal d * X⁻¹ ∧ X.l2CondNumber = 1 :=
    ⟨Q, d₀, hQ_orth, hX_unit, hM_diag, hX_cond.trans hkappa⟩
  obtain ⟨d, hcp, hstab⟩ := reversible_bauerFike_stability hu_pos hrev hMP_col
  have hcp_M : (M.map Complex.ofReal).charpoly =
      (Polynomial.X - Polynomial.C (1 : ℂ)) * (Polynomial.X - Polynomial.C (1 / 2 : ℂ)) := by
    rw [Matrix.charpoly, Matrix.det_fin_two]
    simp only [Matrix.charmatrix_apply, Matrix.map_apply, Matrix.diagonal_apply,
      M, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    conv_lhs => norm_num
    rw [show Polynomial.C (1 : ℂ) = Polynomial.C (3 / 4 + 1 / 4) by norm_num,
      show Polynomial.C (1 / 2 : ℂ) = Polynomial.C (3 / 4 - 1 / 4) by norm_num,
      map_add, map_sub]
    ring
  have hprod : (Polynomial.X - Polynomial.C (d 0 : ℂ)) *
      (Polynomial.X - Polynomial.C (d 1 : ℂ)) =
      (Polynomial.X - Polynomial.C (1 : ℂ)) * (Polynomial.X - Polynomial.C (1 / 2 : ℂ)) := by
    simpa [Fin.prod_univ_two] using hcp.symm.trans hcp_M
  have hev1 : ((1 : ℂ) - d 0) * ((1 : ℂ) - d 1) = 0 := by
    have h := congrArg (Polynomial.eval (1 : ℂ)) hprod
    simpa using h
  have hi₁ : ∃ i₁ : Fin 2, d i₁ = 1 ∧
      (Finset.univ.erase i₁).inf' (univ_erase_nonempty i₁) (fun j => |1 - d j|) = 1 / 2 := by
    rcases mul_eq_zero.mp hev1 with h0 | h1
    · have hd0C : (d 0 : ℂ) = 1 := (sub_eq_zero.mp h0).symm
      have hd0 : d 0 = 1 := Complex.ofReal_injective (by simpa using hd0C)
      have hlin : Polynomial.X - Polynomial.C (d 1 : ℂ) =
          Polynomial.X - Polynomial.C (1 / 2 : ℂ) := by
        apply mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero (1 : ℂ))
        simpa [hd0] using hprod
      have hd1C : (d 1 : ℂ) = 1 / 2 := by
        have h0' := congrArg (Polynomial.eval (0 : ℂ)) hlin
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub,
          neg_inj] at h0'
        exact h0'
      have hd1 : d 1 = 1 / 2 := Complex.ofReal_injective (by simpa using hd1C)
      refine ⟨0, hd0, ?_⟩
      have herase : Finset.univ.erase (0 : Fin 2) = {(1 : Fin 2)} := by decide
      simp_rw [herase, Finset.inf'_singleton, hd1]
      norm_num
    · have hd1C : (d 1 : ℂ) = 1 := (sub_eq_zero.mp h1).symm
      have hd1 : d 1 = 1 := Complex.ofReal_injective (by simpa using hd1C)
      have hlin : Polynomial.X - Polynomial.C (d 0 : ℂ) =
          Polynomial.X - Polynomial.C (1 / 2 : ℂ) := by
        apply mul_right_cancel₀ (Polynomial.X_sub_C_ne_zero (1 : ℂ))
        have hprod' : (Polynomial.X - Polynomial.C (d 0 : ℂ)) *
            (Polynomial.X - Polynomial.C (1 : ℂ)) =
            (Polynomial.X - Polynomial.C (1 / 2 : ℂ)) *
            (Polynomial.X - Polynomial.C (1 : ℂ)) := by
          simpa [hd1, mul_comm] using hprod
        exact hprod'
      have hd0C : (d 0 : ℂ) = 1 / 2 := by
        have h0' := congrArg (Polynomial.eval (0 : ℂ)) hlin
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub,
          neg_inj] at h0'
        exact h0'
      have hd0 : d 0 = 1 / 2 := Complex.ofReal_injective (by simpa using hd0C)
      refine ⟨1, hd1, ?_⟩
      have herase : Finset.univ.erase (1 : Fin 2) = {(0 : Fin 2)} := by decide
      simp_rw [herase, Finset.inf'_singleton, hd0]
      norm_num
  obtain ⟨i₁, hdi₁, hgap⟩ := hi₁
  have hP_norm : ‖P‖ = 1 / 8 := by
    have hP_eq : P = Matrix.of ![![-(1 / 16 : ℝ), 1 / 16], ![1 / 16, -(1 / 16 : ℝ)]] := by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [P]
    rw [hP_eq, l2_opNorm_symm_antiDiag_finTwo (1 / 16) (by norm_num)]
    norm_num
  have hbf_cond : √((Finset.univ.sup' Finset.univ_nonempty u) /
      (Finset.univ.inf' Finset.univ_nonempty u)) * ‖P‖ <
      (1 / 2 : ℝ) * (Finset.univ.erase i₁).inf' (univ_erase_nonempty i₁)
        (fun j => |1 - d j|) := by
    rw [hkappa, hP_norm, hgap]; norm_num
  obtain ⟨hmult, hiso⟩ := hstab i₁ hdi₁ hbf_cond
  have hiso' : ∀ μ ∈ spectrum ℂ ((M + P).map Complex.ofReal), ‖μ - 1‖ < (3 / 8 : ℝ) → μ = 1 :=
    fun μ hμ hlt => hiso μ hμ (by rw [hgap, hkappa, hP_norm]; linarith)
  exact ⟨hM_col, hMP_col, hP_ne, hu_prob, hMu, hu_pos, hrev, hdiag_lt, hdiag_witness, hmult,
    hiso'⟩

end BauerFikeAndReversible

end Papers.arxiv_2507_14040
