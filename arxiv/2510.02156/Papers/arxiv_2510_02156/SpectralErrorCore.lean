module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suvendu Kar, Murugesan Venkatapathi, "A
   fast solver for ill-conditioned linear systems using randomized stable solutions of its
   blocks", arXiv:2510.02156, https://arxiv.org/abs/2510.02156. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_02156.BlockRegularization

import Mathlib.Order.ConditionallyCompleteLattice.Finset
import TauCeti.Analysis.InnerProductSpace.RangeProjection
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Spectral Extrema, Resolvent Error Propagation, and Eigenbasis Helpers for ROR-BK

This module formalizes under standard Lean axioms the spectral extrema carriers, exact damped
error-propagation identities, and Hermitian eigenbasis / resolvent coercion APIs underlying the
Regularized Orthogonality and Residue based Block-Kaczmarz (ROR-BK) convergence analysis:

1. **Smallest and largest nonzero eigenvalues on spectral carriers**: `minPosEigenvalue`,
   `maxPosEigenvalue`, and `minBlockEigenvalue`, with `IsLeast` / `IsGreatest` attainment on
   nonzero positive semidefinite matrices and exact singular-value / spectral-norm bridges
   `minPosEigenvalue (Bᵀ * B) = B.minPosSingularValue ^ 2` and
   `maxPosEigenvalue (Bᵀ * B) = ‖B‖ ^ 2`.
2. **Exact damped error-propagation identities**: resolvent error equations
   `regBlockStep B b_B lam x - x_star = lam • (Bᵀ * B + lam • 1)⁻¹.toEuclideanLin (x - x_star)`
   and specialization to `minNormSol A b` on consistent row-partitioned systems.
3. **Hermitian eigenbasis and resolvent coercion helpers**: diagonal eigenvalue characterization,
   resolvent eigenvector action `(H + lam • 1)⁻¹ v_j = (μ_j + lam)⁻¹ v_j`, Parseval norm and
   quadratic-form identities, coercivity `minPosEigenvalue H * ‖v‖^2 ≤ ⟪v, H v⟫`, and resolvent
   contraction `‖lam (H + lam • 1)⁻¹ v‖ ≤ (lam / (minPosEigenvalue H + lam)) ‖v‖` on `(ker H)ᗮ`.

## Main declarations

- `Papers.«arxiv-2510.02156».minPosEigenvalue`, `Papers.«arxiv-2510.02156».maxPosEigenvalue`,
  `Papers.«arxiv-2510.02156».isLeast_minPosEigenvalue_of_posSemidef`,
  `Papers.«arxiv-2510.02156».isGreatest_maxPosEigenvalue_of_posSemidef`,
  `Papers.«arxiv-2510.02156».minPosEigenvalue_transpose_mul_self`,
  `Papers.«arxiv-2510.02156».maxPosEigenvalue_transpose_mul_self`,
  `Papers.«arxiv-2510.02156».minBlockEigenvalue`.
- `Papers.«arxiv-2510.02156».regBlockStep_sub_eq_smul_gram_inv`,
  `Papers.«arxiv-2510.02156».regBlockStep_rowSubmatrix_sub_minNormSol`.
- `Papers.«arxiv-2510.02156».minPosEigenvalue_mul_norm_sq_le_inner_of_mem_orthogonal_ker`,
  `Papers.«arxiv-2510.02156».norm_smul_inv_add_smul_one_le_of_mem_orthogonal_ker`,
  `Papers.«arxiv-2510.02156».ker_transpose_mul_self_toEuclideanLin`.

## Source correspondence

- `manuscript.tex`, Section 2 (`\label{sec:methods}`),
  `\label{thm:err_bound}` (`\label{eq:errbound0}`, `\label{eq:errbound1}`,
  `\label{eq:errbound2}`, lines 261–295) and `\label{thm:convergence_boost}` (lines 304–332):
  `minPosEigenvalue`, `maxPosEigenvalue`, `minBlockEigenvalue`, `regBlockStep_sub_eq_smul_gram_inv`,
  `regBlockStep_rowSubmatrix_sub_minNormSol`, and the spectral resolvent helpers.
-/

@[expose] public section

namespace Papers.arxiv_2510_02156

open scoped Matrix InnerProductSpace Matrix.Norms.L2Operator

/-! ### 1. Smallest and Largest Nonzero Eigenvalues on Spectral Carriers -/

section SpectralExtrema

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Smallest nonzero real eigenvalue $\lambda_{\min}^+(H)$ of `H.toEuclideanLin` (evaluating to `0`
when `H.toEuclideanLin` has no nonzero real eigenvalues). -/
noncomputable def minPosEigenvalue (H : Matrix n n ℝ) : ℝ :=
  sInf {μ : ℝ | Module.End.HasEigenvalue H.toEuclideanLin μ ∧ μ ≠ 0}

/-- Definitional expansion of `minPosEigenvalue`. -/
theorem minPosEigenvalue_def (H : Matrix n n ℝ) :
    minPosEigenvalue H = sInf {μ : ℝ | Module.End.HasEigenvalue H.toEuclideanLin μ ∧ μ ≠ 0} := rfl

/-- Largest nonzero real eigenvalue $\lambda_{\max}^+(H)$ of `H.toEuclideanLin` (evaluating to `0`
when `H.toEuclideanLin` has no nonzero real eigenvalues). -/
noncomputable def maxPosEigenvalue (H : Matrix n n ℝ) : ℝ :=
  sSup {μ : ℝ | Module.End.HasEigenvalue H.toEuclideanLin μ ∧ μ ≠ 0}

/-- Definitional expansion of `maxPosEigenvalue`. -/
theorem maxPosEigenvalue_def (H : Matrix n n ℝ) :
    maxPosEigenvalue H = sSup {μ : ℝ | Module.End.HasEigenvalue H.toEuclideanLin μ ∧ μ ≠ 0} := rfl

private lemma nonzeroEigenvalueSet_zero_eq_empty :
    {μ : ℝ | Module.End.HasEigenvalue (0 : Matrix n n ℝ).toEuclideanLin μ ∧ μ ≠ 0} = ∅ := by
  ext μ
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro hμ hne
  obtain ⟨v, hv_mem, hv_ne⟩ := hμ.exists_hasEigenvector
  rw [Module.End.mem_eigenspace_iff, map_zero, LinearMap.zero_apply] at hv_mem
  rcases smul_eq_zero.mp hv_mem.symm with rfl | rfl
  · exact hne rfl
  · exact hv_ne rfl

/-- The smallest nonzero eigenvalue of the zero matrix is `0`. -/
@[simp, grind =] theorem minPosEigenvalue_zero : minPosEigenvalue (0 : Matrix n n ℝ) = 0 := by
  rw [minPosEigenvalue_def, nonzeroEigenvalueSet_zero_eq_empty, Real.sInf_empty]

/-- The largest nonzero eigenvalue of the zero matrix is `0`. -/
@[simp, grind =] theorem maxPosEigenvalue_zero : maxPosEigenvalue (0 : Matrix n n ℝ) = 0 := by
  rw [maxPosEigenvalue_def, nonzeroEigenvalueSet_zero_eq_empty, Real.sSup_empty]

/-- Over `ℝ`, real eigenvalues of `H.toEuclideanLin` for Hermitian `H` coincide with the range of
`hH.eigenvalues`. -/
theorem hasEigenvalue_toEuclideanLin_iff_of_isHermitian {H : Matrix n n ℝ}
    (hH : H.IsHermitian) {μ : ℝ} :
    Module.End.HasEigenvalue H.toEuclideanLin μ ↔ ∃ i : n, hH.eigenvalues i = μ := by
  have hSymm : H.toEuclideanLin.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  refine ⟨fun hμ ↦ ?_, ?_⟩
  · obtain ⟨k, hk⟩ := hSymm.exists_eigenvalues_eq finrank_euclideanSpace hμ
    refine ⟨e k, ?_⟩
    change hH.eigenvalues₀ (e.symm (e k)) = μ
    simpa [Matrix.IsHermitian.eigenvalues₀] using hk
  · rintro ⟨i, rfl⟩
    change Module.End.HasEigenvalue H.toEuclideanLin (hH.eigenvalues₀ (e.symm i))
    exact hSymm.hasEigenvalue_eigenvalues finrank_euclideanSpace (e.symm i)

private lemma nonzeroEigenvalueSet_eq_image_of_isHermitian {H : Matrix n n ℝ}
    (hH : H.IsHermitian) :
    {μ : ℝ | Module.End.HasEigenvalue H.toEuclideanLin μ ∧ μ ≠ 0} =
      hH.eigenvalues '' {i : n | hH.eigenvalues i ≠ 0} := by
  ext μ
  simp only [Set.mem_ofPred_eq, hasEigenvalue_toEuclideanLin_iff_of_isHermitian hH, Set.mem_image]
  exact ⟨fun ⟨⟨i, hi⟩, hne⟩ ↦ ⟨i, hi.symm ▸ hne, hi⟩, fun ⟨i, hne, hi⟩ ↦ ⟨⟨i, hi⟩, hi ▸ hne⟩⟩

private lemma nonzeroEigenvalueSet_finite_of_isHermitian {H : Matrix n n ℝ} (hH : H.IsHermitian) :
    {μ : ℝ | Module.End.HasEigenvalue H.toEuclideanLin μ ∧ μ ≠ 0}.Finite := by
  rw [nonzeroEigenvalueSet_eq_image_of_isHermitian hH]
  exact (Set.toFinite _).image _

private lemma nonzeroEigenvalueSet_nonempty_of_isHermitian {H : Matrix n n ℝ}
    (hH : H.IsHermitian) (hH0 : H ≠ 0) :
    {μ : ℝ | Module.End.HasEigenvalue H.toEuclideanLin μ ∧ μ ≠ 0}.Nonempty := by
  have hne : hH.eigenvalues ≠ 0 := mt hH.eigenvalues_eq_zero_iff.mp hH0
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  rw [nonzeroEigenvalueSet_eq_image_of_isHermitian hH]
  exact ⟨hH.eigenvalues i, ⟨i, hi, rfl⟩⟩

/-- For a nonzero positive semidefinite matrix `H`, `minPosEigenvalue H` is the least nonzero
eigenvalue of `H.toEuclideanLin`. -/
theorem isLeast_minPosEigenvalue_of_posSemidef {H : Matrix n n ℝ} (hH : H.PosSemidef)
    (hH0 : H ≠ 0) :
    IsLeast {μ : ℝ | Module.End.HasEigenvalue H.toEuclideanLin μ ∧ μ ≠ 0}
      (minPosEigenvalue H) := by
  rw [minPosEigenvalue_def]
  exact (nonzeroEigenvalueSet_nonempty_of_isHermitian hH.isHermitian hH0).isLeast_csInf
    (nonzeroEigenvalueSet_finite_of_isHermitian hH.isHermitian)

/-- For a nonzero positive semidefinite matrix `H`, `maxPosEigenvalue H` is the greatest nonzero
eigenvalue of `H.toEuclideanLin`. -/
theorem isGreatest_maxPosEigenvalue_of_posSemidef {H : Matrix n n ℝ} (hH : H.PosSemidef)
    (hH0 : H ≠ 0) :
    IsGreatest {μ : ℝ | Module.End.HasEigenvalue H.toEuclideanLin μ ∧ μ ≠ 0}
      (maxPosEigenvalue H) := by
  rw [maxPosEigenvalue_def]
  exact (nonzeroEigenvalueSet_nonempty_of_isHermitian hH.isHermitian hH0).isGreatest_csSup
    (nonzeroEigenvalueSet_finite_of_isHermitian hH.isHermitian)

/-- On a positive semidefinite matrix `H`, every nonzero eigenvalue of `H.toEuclideanLin` is
strictly positive. -/
theorem eigenvalue_pos_of_posSemidef {H : Matrix n n ℝ} (hH : H.PosSemidef) {μ : ℝ}
    (hμ : Module.End.HasEigenvalue H.toEuclideanLin μ) (hne : μ ≠ 0) : 0 < μ := by
  obtain ⟨i, rfl⟩ := (hasEigenvalue_toEuclideanLin_iff_of_isHermitian hH.isHermitian).mp hμ
  exact lt_of_le_of_ne (hH.eigenvalues_nonneg i) hne.symm

/-- `minPosEigenvalue H` is nonnegative whenever `H` is positive semidefinite. -/
theorem minPosEigenvalue_nonneg_of_posSemidef {H : Matrix n n ℝ} (hH : H.PosSemidef) :
    0 ≤ minPosEigenvalue H := by
  rcases eq_or_ne H 0 with rfl | hH0
  · simp
  · have hm := (isLeast_minPosEigenvalue_of_posSemidef hH hH0).1
    exact (eigenvalue_pos_of_posSemidef hH hm.1 hm.2).le

/-- `maxPosEigenvalue H` is nonnegative whenever `H` is positive semidefinite. -/
theorem maxPosEigenvalue_nonneg_of_posSemidef {H : Matrix n n ℝ} (hH : H.PosSemidef) :
    0 ≤ maxPosEigenvalue H := by
  rcases eq_or_ne H 0 with rfl | hH0
  · simp
  · have hm := (isGreatest_maxPosEigenvalue_of_posSemidef hH hH0).1
    exact (eigenvalue_pos_of_posSemidef hH hm.1 hm.2).le

/-- For a positive semidefinite matrix `H`, `0 < minPosEigenvalue H` iff `H ≠ 0`. -/
theorem minPosEigenvalue_pos_iff_of_posSemidef {H : Matrix n n ℝ} (hH : H.PosSemidef) :
    0 < minPosEigenvalue H ↔ H ≠ 0 := by
  refine ⟨fun hpos h0 ↦ by simp [h0] at hpos, fun hH0 ↦ ?_⟩
  have hm := (isLeast_minPosEigenvalue_of_posSemidef hH hH0).1
  exact eigenvalue_pos_of_posSemidef hH hm.1 hm.2

/-- For a positive semidefinite matrix `H`, `0 < maxPosEigenvalue H` iff `H ≠ 0`. -/
theorem maxPosEigenvalue_pos_iff_of_posSemidef {H : Matrix n n ℝ} (hH : H.PosSemidef) :
    0 < maxPosEigenvalue H ↔ H ≠ 0 := by
  refine ⟨fun hpos h0 ↦ by simp [h0] at hpos, fun hH0 ↦ ?_⟩
  have hm := (isGreatest_maxPosEigenvalue_of_posSemidef hH hH0).1
  exact eigenvalue_pos_of_posSemidef hH hm.1 hm.2

/-- For any positive semidefinite matrix `H`, `minPosEigenvalue H ≤ maxPosEigenvalue H`. -/
theorem minPosEigenvalue_le_maxPosEigenvalue_of_posSemidef {H : Matrix n n ℝ}
    (hH : H.PosSemidef) : minPosEigenvalue H ≤ maxPosEigenvalue H := by
  rcases eq_or_ne H 0 with rfl | hH0
  · simp
  · exact (isLeast_minPosEigenvalue_of_posSemidef hH hH0).2
      (isGreatest_maxPosEigenvalue_of_posSemidef hH hH0).1

end SpectralExtrema

/-- Over `ℝ`, `Bᵀ * B` is positive semidefinite for any matrix `B`. -/
theorem posSemidef_transpose_mul_self_real {r n : Type*} [Fintype r] [Finite n]
    (B : Matrix r n ℝ) : (Bᵀ * B).PosSemidef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self B

/-- Over `ℝ`, `Bᵀ * B ≠ 0` if and only if `B ≠ 0`. -/
theorem transpose_mul_self_ne_zero_iff {r n : Type*} [Fintype r] (B : Matrix r n ℝ) :
    Bᵀ * B ≠ 0 ↔ B ≠ 0 := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.conjTranspose_mul_self_eq_zero (A := B)).not

section GramSpectralBridges

variable {r n : Type*} [Fintype r] [Fintype n] [DecidableEq n]

private lemma toEuclideanLin_transpose_mul_self_eq_adjoint_comp (B : Matrix r n ℝ) :
    (Bᵀ * B).toEuclideanLin = LinearMap.adjoint B.toEuclideanLin ∘ₗ B.toEuclideanLin := by
  classical
  ext x
  have hmul : (Bᵀ * B).toEuclideanLin x = Bᵀ.toEuclideanLin (B.toEuclideanLin x) := by
    apply WithLp.ofLp_injective 2
    change (Bᵀ * B) *ᵥ x.ofLp = Bᵀ *ᵥ (B *ᵥ x.ofLp)
    exact (Matrix.mulVec_mulVec x.ofLp Bᵀ B).symm
  rw [hmul, ← Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.comp_apply]

private lemma hasEigenvalue_transpose_mul_self_iff (B : Matrix r n ℝ) {μ : ℝ} :
    Module.End.HasEigenvalue (Bᵀ * B).toEuclideanLin μ ↔
      ∃ k : Fin (Fintype.card n), B.toEuclideanLin.singularValues k ^ 2 = μ := by
  classical
  have hpsd := posSemidef_transpose_mul_self_real B
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  have heig (k : Fin (Fintype.card n)) :
      hpsd.isHermitian.eigenvalues₀ k = B.toEuclideanLin.singularValues k ^ 2 := by
    have hSymm : (Bᵀ * B).toEuclideanLin.IsSymmetric :=
      Matrix.isSymmetric_toEuclideanLin_iff.mpr hpsd.isHermitian
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ n) = Fintype.card n := finrank_euclideanSpace
    let w := B.toEuclideanLin.rightSingularBasis.reindex (finCongr hfin)
    let ν : Fin (Fintype.card n) → ℝ := fun j ↦ B.toEuclideanLin.singularValues j ^ 2
    have hν : Antitone ν := fun i j hij ↦ B.toEuclideanLin.sq_singularValues_antitone hij
    have hw (j : Fin (Fintype.card n)) :
        (Bᵀ * B).toEuclideanLin (w j) = (ν j : ℝ) • w j := by
      rw [toEuclideanLin_transpose_mul_self_eq_adjoint_comp]
      simpa [w, ν] using
        B.toEuclideanLin.adjoint_comp_self_rightSingularBasis ((finCongr hfin).symm j)
    exact congr_fun (hSymm.eigenvalues_eq_of_eigenbasis hfin w hν hw) k
  rw [hasEigenvalue_toEuclideanLin_iff_of_isHermitian hpsd.isHermitian]
  refine ⟨fun ⟨i, hi⟩ ↦ ⟨e.symm i, ?_⟩, fun ⟨k, hk⟩ ↦ ⟨e k, ?_⟩⟩
  · rw [← heig]; exact hi
  · change hpsd.isHermitian.eigenvalues₀ (e.symm (e k)) = μ
    rw [Equiv.symm_apply_apply, heig, hk]

/-- **Smallest nonzero Gram eigenvalue bridge**: for every `B : Matrix r n ℝ` (including `B = 0`),
`minPosEigenvalue (Bᵀ * B) = B.minPosSingularValue ^ 2`. -/
theorem minPosEigenvalue_transpose_mul_self (B : Matrix r n ℝ) :
    minPosEigenvalue (Bᵀ * B) = B.minPosSingularValue ^ 2 := by
  rcases eq_or_ne B 0 with rfl | hB
  · simp
  · have hpsd := posSemidef_transpose_mul_self_real B
    have hBB : Bᵀ * B ≠ 0 := (transpose_mul_self_ne_zero_iff B).mpr hB
    have hLeast_eig := isLeast_minPosEigenvalue_of_posSemidef hpsd hBB
    have hLeast_sv := B.isLeast_minPosSingularValue hB
    refine hLeast_eig.unique ⟨⟨?_, pow_ne_zero 2 hLeast_sv.1.2.ne'⟩, ?_⟩
    · obtain ⟨⟨i, hi⟩, hpos⟩ := hLeast_sv.1
      have hlt : i < Fintype.card n := by
        by_contra hge
        have hle : Module.finrank ℝ (EuclideanSpace ℝ n) ≤ i := by
          rw [finrank_euclideanSpace]; exact Nat.le_of_not_lt hge
        have h0 : B.toEuclideanLin.singularValues i = 0 :=
          B.toEuclideanLin.singularValues_of_finrank_le hle
        exact hpos.ne' (hi ▸ h0)
      exact (hasEigenvalue_transpose_mul_self_iff B).mpr
        ⟨⟨i, hlt⟩, by simpa using congrArg (· ^ 2) hi⟩
    · rintro μ ⟨hμ, hne⟩
      obtain ⟨k, rfl⟩ := (hasEigenvalue_transpose_mul_self_iff B).mp hμ
      have hpos : 0 < B.toEuclideanLin.singularValues k :=
        lt_of_le_of_ne (B.toEuclideanLin.singularValues_nonneg k)
          (Ne.symm (fun h0 ↦ hne (by simp [h0])))
      exact pow_le_pow_left₀ B.minPosSingularValue_nonneg (hLeast_sv.2 ⟨⟨k, rfl⟩, hpos⟩) 2

/-- **Largest nonzero Gram eigenvalue bridge**: for every `B : Matrix r n ℝ` (including `B = 0`),
`maxPosEigenvalue (Bᵀ * B) = ‖B‖ ^ 2`. -/
theorem maxPosEigenvalue_transpose_mul_self (B : Matrix r n ℝ) :
    maxPosEigenvalue (Bᵀ * B) = ‖B‖ ^ 2 := by
  rcases eq_or_ne B 0 with rfl | hB
  · simp
  · have hpsd := posSemidef_transpose_mul_self_real B
    have hBB : Bᵀ * B ≠ 0 := (transpose_mul_self_ne_zero_iff B).mpr hB
    have hGreat := isGreatest_maxPosEigenvalue_of_posSemidef hpsd hBB
    have hnorm_pos : 0 < ‖B‖ := norm_pos_iff.mpr hB
    have hn_pos : 0 < Fintype.card n := by
      by_contra h0
      have hge : Module.finrank ℝ (EuclideanSpace ℝ n) ≤ 0 := by
        rw [finrank_euclideanSpace]; omega
      have hsv0 : B.toEuclideanLin.singularValues 0 = 0 :=
        B.toEuclideanLin.singularValues_of_finrank_le hge
      rw [Matrix.l2_opNorm_eq_singularValues_zero] at hnorm_pos
      exact hnorm_pos.ne' hsv0
    refine hGreat.unique ⟨⟨?_, pow_ne_zero 2 hnorm_pos.ne'⟩, ?_⟩
    · refine (hasEigenvalue_transpose_mul_self_iff B).mpr ⟨⟨0, hn_pos⟩, ?_⟩
      rw [Matrix.l2_opNorm_eq_singularValues_zero]
    · rintro μ ⟨hμ, -⟩
      obtain ⟨k, rfl⟩ := (hasEigenvalue_transpose_mul_self_iff B).mp hμ
      rw [Matrix.l2_opNorm_eq_singularValues_zero]
      exact B.toEuclideanLin.sq_singularValues_antitone (Nat.zero_le k)

/-- Strict positivity of `minPosEigenvalue (Bᵀ * B)` characterizes `B ≠ 0`. -/
@[simp, grind =] theorem minPosEigenvalue_transpose_mul_self_pos_iff {B : Matrix r n ℝ} :
    0 < minPosEigenvalue (Bᵀ * B) ↔ B ≠ 0 := by
  rw [minPosEigenvalue_pos_iff_of_posSemidef (posSemidef_transpose_mul_self_real B),
    transpose_mul_self_ne_zero_iff]

/-- Strict positivity of `maxPosEigenvalue (Bᵀ * B)` characterizes `B ≠ 0`. -/
@[simp, grind =] theorem maxPosEigenvalue_transpose_mul_self_pos_iff {B : Matrix r n ℝ} :
    0 < maxPosEigenvalue (Bᵀ * B) ↔ B ≠ 0 := by
  rw [maxPosEigenvalue_pos_iff_of_posSemidef (posSemidef_transpose_mul_self_real B),
    transpose_mul_self_ne_zero_iff]

end GramSpectralBridges

section BlockSpectralMin

variable {m n τ : Type*} [Fintype n] [DecidableEq n]
  {r : τ → Type*} [∀ t, Fintype (r t)]

/-- Minimum block Gram eigenvalue
$\lambda_{\min}^{\mathrm{block}} = \inf_{t \in \tau} \lambda_{\min}^+(A_t^T A_t)$ across a family
of row blocks `ι : ∀ t : τ, r t ↪ m`. -/
noncomputable def minBlockEigenvalue (A : Matrix m n ℝ) (ι : ∀ t : τ, r t ↪ m) : ℝ :=
  sInf (Set.range fun t : τ ↦ minPosEigenvalue ((A.rowSubmatrix (ι t))ᵀ * A.rowSubmatrix (ι t)))

/-- Definitional expansion of `minBlockEigenvalue`. -/
theorem minBlockEigenvalue_def (A : Matrix m n ℝ) (ι : ∀ t : τ, r t ↪ m) :
    minBlockEigenvalue A ι =
      sInf (Set.range fun t : τ ↦
        minPosEigenvalue ((A.rowSubmatrix (ι t))ᵀ * A.rowSubmatrix (ι t))) := rfl

/-- On `[Finite τ]` and `[Nonempty τ]`, `minBlockEigenvalue A ι` is the least element of the block
`minPosEigenvalue` family. -/
theorem isLeast_minBlockEigenvalue [Finite τ] [Nonempty τ] (A : Matrix m n ℝ)
    (ι : ∀ t : τ, r t ↪ m) :
    IsLeast
      (Set.range fun t : τ ↦ minPosEigenvalue ((A.rowSubmatrix (ι t))ᵀ * A.rowSubmatrix (ι t)))
      (minBlockEigenvalue A ι) := by
  rw [minBlockEigenvalue_def]
  exact (Set.range_nonempty _).isLeast_csInf (Set.finite_range _)

/-- On `[Finite τ]`, `minBlockEigenvalue A ι` bounds below `minPosEigenvalue (A_tᵀ * A_t)` for
every block `t : τ`. -/
theorem minBlockEigenvalue_le [Finite τ] (A : Matrix m n ℝ) (ι : ∀ t : τ, r t ↪ m) (t : τ) :
    minBlockEigenvalue A ι ≤ minPosEigenvalue ((A.rowSubmatrix (ι t))ᵀ * A.rowSubmatrix (ι t)) := by
  let _ : Nonempty τ := ⟨t⟩
  exact (isLeast_minBlockEigenvalue A ι).2 ⟨t, rfl⟩

/-- On `[Finite τ]`, `minBlockEigenvalue A ι` is unconditionally nonnegative. -/
theorem minBlockEigenvalue_nonneg [Finite τ] (A : Matrix m n ℝ) (ι : ∀ t : τ, r t ↪ m) :
    0 ≤ minBlockEigenvalue A ι := by
  rcases isEmpty_or_nonempty τ with hEmpty | hNe
  · rw [minBlockEigenvalue_def, Set.range_eq_empty, Real.sInf_empty]
  · obtain ⟨t, ht⟩ := (isLeast_minBlockEigenvalue A ι).1
    rw [← ht]
    exact minPosEigenvalue_nonneg_of_posSemidef
      (posSemidef_transpose_mul_self_real (A.rowSubmatrix (ι t)))

/-- When `[Finite τ]`, `[Nonempty τ]`, and every block `A.rowSubmatrix (ι t)` is nonzero,
`0 < minBlockEigenvalue A ι`. -/
theorem minBlockEigenvalue_pos [Finite τ] [Nonempty τ] {A : Matrix m n ℝ}
    {ι : ∀ t : τ, r t ↪ m} (hblocks : ∀ t : τ, A.rowSubmatrix (ι t) ≠ 0) :
    0 < minBlockEigenvalue A ι := by
  obtain ⟨t, ht⟩ := (isLeast_minBlockEigenvalue A ι).1
  rw [← ht]
  exact minPosEigenvalue_transpose_mul_self_pos_iff.mpr (hblocks t)

/-- When `[Finite τ]`, `[Nonempty τ]`, and every block `A.rowSubmatrix (ι t)` is nonzero,
`minBlockEigenvalue A ι` is the least element of the union of all nonzero eigenvalues of
`A_tᵀ * A_t` across `t : τ`. -/
theorem isLeast_iUnion_minBlockEigenvalue [Finite τ] [Nonempty τ] {A : Matrix m n ℝ}
    {ι : ∀ t : τ, r t ↪ m} (hblocks : ∀ t : τ, A.rowSubmatrix (ι t) ≠ 0) :
    IsLeast
      (⋃ t : τ,
        {μ : ℝ |
          Module.End.HasEigenvalue ((A.rowSubmatrix (ι t))ᵀ * A.rowSubmatrix (ι t)).toEuclideanLin
            μ ∧ μ ≠ 0})
      (minBlockEigenvalue A ι) := by
  obtain ⟨t₀, ht₀⟩ := (isLeast_minBlockEigenvalue A ι).1
  have hLeast₀ := isLeast_minPosEigenvalue_of_posSemidef
    (posSemidef_transpose_mul_self_real (A.rowSubmatrix (ι t₀)))
    ((transpose_mul_self_ne_zero_iff _).mpr (hblocks t₀))
  refine ⟨Set.mem_iUnion.mpr ⟨t₀, ht₀ ▸ hLeast₀.1⟩, ?_⟩
  intro μ hμ
  obtain ⟨t, ht⟩ := Set.mem_iUnion.mp hμ
  have hLeast_t := isLeast_minPosEigenvalue_of_posSemidef
    (posSemidef_transpose_mul_self_real (A.rowSubmatrix (ι t)))
    ((transpose_mul_self_ne_zero_iff _).mpr (hblocks t))
  exact (minBlockEigenvalue_le A ι t).trans (hLeast_t.2 ht)

end BlockSpectralMin

/-! ### 2. Exact Damped Error-Propagation Identities -/

section ErrorPropagation

variable {m n r : Type*} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]

/-- Unregularized-parameter error propagation for `regBlockStep`: when `B x_star = b_B`,
`regBlockStep B b_B lam x - x_star = (1 - Bᵀ * (B * Bᵀ + lam • 1)⁻¹ * B) (x - x_star)`. -/
theorem regBlockStep_sub_eq_one_sub {B : Matrix r n ℝ} {b_B : EuclideanSpace ℝ r} (lam : ℝ)
    (x : EuclideanSpace ℝ n) {x_star : EuclideanSpace ℝ n}
    (hx_star : B.toEuclideanLin x_star = b_B) :
    regBlockStep B b_B lam x - x_star =
      ((1 : Matrix n n ℝ) - Bᵀ * (B * Bᵀ + lam • (1 : Matrix r r ℝ))⁻¹ * B).toEuclideanLin
        (x - x_star) := by
  have hres : b_B - B.toEuclideanLin x = -B.toEuclideanLin (x - x_star) := by
    rw [← hx_star, map_sub, neg_sub]
  rw [regBlockStep_def, hres, map_neg]
  apply WithLp.ofLp_injective 2
  ext j
  simp [Matrix.toEuclideanLin, Matrix.mulVec_mulVec]
  ring

/-- **Exact damped Gram-resolvent error propagation**: whenever `B.toEuclideanLin x_star = b_B`
and `0 < lam`,
`regBlockStep B b_B lam x - x_star = lam • (Bᵀ * B + lam • 1)⁻¹.toEuclideanLin (x - x_star)`. -/
theorem regBlockStep_sub_eq_smul_gram_inv {B : Matrix r n ℝ} {b_B : EuclideanSpace ℝ r} {lam : ℝ}
    (hlam : 0 < lam) (x : EuclideanSpace ℝ n) {x_star : EuclideanSpace ℝ n}
    (hx_star : B.toEuclideanLin x_star = b_B) :
    regBlockStep B b_B lam x - x_star =
      lam • (Bᵀ * B + lam • (1 : Matrix n n ℝ))⁻¹.toEuclideanLin (x - x_star) := by
  rw [regBlockStep_sub_eq_one_sub lam x hx_star, one_sub_transpose_mul_inv_mul_eq B hlam, map_smul,
    LinearMap.smul_apply]

/-- Specialization of damped Gram-resolvent error propagation to `x_star = minNormSol A b` for any
consistent system `b ∈ LinearMap.range A.toEuclideanLin` and row block `ι : r ↪ m`. -/
theorem regBlockStep_rowSubmatrix_sub_minNormSol [Fintype m] [DecidableEq m]
    {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m} (hb : b ∈ LinearMap.range A.toEuclideanLin)
    (ι : r ↪ m) {lam : ℝ} (hlam : 0 < lam) (x : EuclideanSpace ℝ n) :
    regBlockStep (A.rowSubmatrix ι) (rowSubvec b ι) lam x - minNormSol A b =
      lam • ((A.rowSubmatrix ι)ᵀ * A.rowSubmatrix ι + lam • (1 : Matrix n n ℝ))⁻¹.toEuclideanLin
        (x - minNormSol A b) := by
  refine regBlockStep_sub_eq_smul_gram_inv hlam x ?_
  rw [toEuclideanLin_rowSubmatrix, toEuclideanLin_minNormSol_of_consistent hb]

end ErrorPropagation

/-! ### 3. Spectral Resolvent & Eigenbasis Helpers -/

section SpectralResolventHelpers

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Spectral characterization of eigenvalues of a real diagonal matrix on `EuclideanSpace ℝ n`. -/
theorem hasEigenvalue_diagonal_toEuclideanLin_iff (d : n → ℝ) {μ : ℝ} :
    Module.End.HasEigenvalue (Matrix.diagonal d).toEuclideanLin μ ↔ ∃ i : n, d i = μ := by
  refine ⟨fun hμ ↦ ?_, ?_⟩
  · obtain ⟨v, hv_mem, hv_ne⟩ := hμ.exists_hasEigenvector
    rw [Module.End.mem_eigenspace_iff] at hv_mem
    have hv_ofLp : v.ofLp ≠ 0 := fun h0 ↦ hv_ne (WithLp.ofLp_injective 2 h0)
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv_ofLp
    have hcoord := congr_fun (congr_arg (WithLp.ofLp (p := 2)) hv_mem) i
    change ((Matrix.diagonal d) *ᵥ v.ofLp) i = (μ • v.ofLp) i at hcoord
    rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hcoord
    exact ⟨i, mul_right_cancel₀ hi hcoord⟩
  · rintro ⟨i, rfl⟩
    let v : EuclideanSpace ℝ n := EuclideanSpace.single i 1
    have hv_ne : v ≠ 0 := by
      intro h0
      have h1 := congr_fun (congr_arg (WithLp.ofLp (p := 2)) h0) i
      simp [v, EuclideanSpace.single] at h1
    refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, hv_ne⟩
    rw [Module.End.mem_eigenspace_iff]
    apply WithLp.ofLp_injective 2
    ext j
    change ((Matrix.diagonal d) *ᵥ v.ofLp) j = (d i • v.ofLp) j
    rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    simp only [v, EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply]
    split_ifs with hji
    · subst hji; ring
    · ring

/-- Eigenvector action of `H.toEuclideanLin` on `hH.eigenvectorBasis j`. -/
theorem toEuclideanLin_eigenvectorBasis_of_isHermitian {H : Matrix n n ℝ}
    (hH : H.IsHermitian) (j : n) :
    H.toEuclideanLin (hH.eigenvectorBasis j) = (hH.eigenvalues j) • hH.eigenvectorBasis j := by
  apply WithLp.ofLp_injective 2
  exact hH.mulVec_eigenvectorBasis j

/-- Resolvent eigenvector action of `(H + lam • 1)⁻¹.toEuclideanLin` on `hH.eigenvectorBasis j`
for positive semidefinite `H` and `0 < lam`. -/
theorem inv_add_smul_one_toEuclideanLin_eigenvectorBasis {H : Matrix n n ℝ}
    (hH : H.PosSemidef) {lam : ℝ} (hlam : 0 < lam) (j : n) :
    (H + lam • (1 : Matrix n n ℝ))⁻¹.toEuclideanLin (hH.isHermitian.eigenvectorBasis j) =
      (hH.isHermitian.eigenvalues j + lam)⁻¹ • hH.isHermitian.eigenvectorBasis j := by
  have hpd : (H + lam • (1 : Matrix n n ℝ)).PosDef :=
    Matrix.PosDef.posSemidef_add hH (Matrix.PosDef.one.smul hlam)
  have hdet : IsUnit (H + lam • (1 : Matrix n n ℝ)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hpd.isUnit
  have hne : hH.isHermitian.eigenvalues j + lam ≠ 0 :=
    (add_pos_of_nonneg_of_pos (hH.eigenvalues_nonneg j) hlam).ne'
  let v := hH.isHermitian.eigenvectorBasis j
  have hshift : (H + lam • (1 : Matrix n n ℝ)).toEuclideanLin
      ((hH.isHermitian.eigenvalues j + lam)⁻¹ • v) = v := by
    rw [map_smul, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
      Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply,
      ← Matrix.toEuclideanLin, toEuclideanLin_eigenvectorBasis_of_isHermitian hH.isHermitian j,
      ← add_smul, smul_smul, inv_mul_cancel₀ hne, one_smul]
  calc (H + lam • (1 : Matrix n n ℝ))⁻¹.toEuclideanLin v
      = (H + lam • (1 : Matrix n n ℝ))⁻¹.toEuclideanLin
          ((H + lam • (1 : Matrix n n ℝ)).toEuclideanLin
            ((hH.isHermitian.eigenvalues j + lam)⁻¹ • v)) := by rw [hshift]
    _ = (hH.isHermitian.eigenvalues j + lam)⁻¹ • v := by
        apply WithLp.ofLp_injective 2
        change (H + lam • 1)⁻¹ *ᵥ
          ((H + lam • 1) *ᵥ ((hH.isHermitian.eigenvalues j + lam)⁻¹ • v).ofLp) =
          ((hH.isHermitian.eigenvalues j + lam)⁻¹ • v).ofLp
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

omit [DecidableEq n] in
/-- Diagonal action on orthonormal basis coordinates. -/
theorem eigenbasis_repr_diag_apply {w : OrthonormalBasis n ℝ (EuclideanSpace ℝ n)}
    {L : EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n} {f : n → ℝ}
    (hL : ∀ j : n, L (w j) = (f j) • w j) (v : EuclideanSpace ℝ n) (k : n) :
    (w.repr (L v)).ofLp k = f k * (w.repr v).ofLp k := by
  classical
  have hk_inner : (w.repr (L v)).ofLp k = ⟪w k, L v⟫_ℝ := w.repr_apply_apply (L v) k
  have hk_v : (w.repr v).ofLp k = ⟪w k, v⟫_ℝ := w.repr_apply_apply v k
  rw [hk_inner, hk_v]
  conv_lhs => rw [← w.sum_repr v]
  rw [map_sum, inner_sum]
  have hterm (j : n) : ⟪w k, L ((w.repr v).ofLp j • w j)⟫_ℝ =
      if j = k then f k * (w.repr v).ofLp k else 0 := by
    rw [map_smul, hL, smul_smul, inner_smul_right]
    split_ifs with hjk
    · subst hjk
      rw [real_inner_self_eq_norm_sq, w.orthonormal.1, one_pow, mul_one, mul_comm]
    · rw [w.orthonormal.2 (Ne.symm hjk), mul_zero]
  simp_rw [hterm]
  simp [hk_v]

omit [DecidableEq n] in
/-- Squared norm in an orthonormal eigenbasis of `L`. -/
theorem eigenbasis_diag_norm_sq {w : OrthonormalBasis n ℝ (EuclideanSpace ℝ n)}
    {L : EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n} {f : n → ℝ}
    (hL : ∀ j : n, L (w j) = (f j) • w j) (v : EuclideanSpace ℝ n) :
    ‖L v‖ ^ 2 = ∑ k : n, (f k) ^ 2 * ((w.repr v).ofLp k) ^ 2 := by
  rw [← w.repr.norm_map (L v), EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change ‖(w.repr (L v)).ofLp k‖ ^ 2 = (f k) ^ 2 * ((w.repr v).ofLp k) ^ 2
  rw [eigenbasis_repr_diag_apply hL v k, Real.norm_eq_abs, sq_abs]
  ring

omit [DecidableEq n] in
/-- Quadratic form in an orthonormal eigenbasis of `L`. -/
theorem eigenbasis_diag_inner {w : OrthonormalBasis n ℝ (EuclideanSpace ℝ n)}
    {L : EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n} {f : n → ℝ}
    (hL : ∀ j : n, L (w j) = (f j) • w j) (v : EuclideanSpace ℝ n) :
    ⟪v, L v⟫_ℝ = ∑ k : n, f k * ((w.repr v).ofLp k) ^ 2 := by
  rw [← w.repr.inner_map_map v (L v), PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change (w.repr (L v)).ofLp k * (w.repr v).ofLp k = f k * ((w.repr v).ofLp k) ^ 2
  rw [eigenbasis_repr_diag_apply hL v k]
  ring

omit [DecidableEq n] in
/-- Parseval squared-norm formula in an orthonormal basis. -/
theorem eigenbasis_norm_sq (w : OrthonormalBasis n ℝ (EuclideanSpace ℝ n))
    (v : EuclideanSpace ℝ n) : ‖v‖ ^ 2 = ∑ k : n, ((w.repr v).ofLp k) ^ 2 := by
  rw [← w.repr.norm_map v, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [Real.norm_eq_abs, sq_abs]

/-- Any vector orthogonal to `ker H` has zero coordinate along zero-eigenvalue basis vectors. -/
theorem repr_eq_zero_of_mem_orthogonal_ker {H : Matrix n n ℝ} (hH : H.IsHermitian)
    {v : EuclideanSpace ℝ n} (hv : v ∈ (LinearMap.ker H.toEuclideanLin)ᗮ) {k : n}
    (hk : hH.eigenvalues k = 0) : (hH.eigenvectorBasis.repr v).ofLp k = 0 := by
  have hker : hH.eigenvectorBasis k ∈ LinearMap.ker H.toEuclideanLin := by
    rw [LinearMap.mem_ker, toEuclideanLin_eigenvectorBasis_of_isHermitian hH k, hk, zero_smul]
  change (hH.eigenvectorBasis.repr v) k = 0
  rw [hH.eigenvectorBasis.repr_apply_apply]
  exact (Submodule.mem_orthogonal _ _).mp hv _ hker

/-- Coercive lower bound `minPosEigenvalue H * ‖v‖^2 ≤ ⟪v, H v⟫` on `(ker H)ᗮ`. -/
theorem minPosEigenvalue_mul_norm_sq_le_inner_of_mem_orthogonal_ker {H : Matrix n n ℝ}
    (hH : H.PosSemidef) {v : EuclideanSpace ℝ n}
    (hv : v ∈ (LinearMap.ker H.toEuclideanLin)ᗮ) :
    minPosEigenvalue H * ‖v‖ ^ 2 ≤ ⟪v, H.toEuclideanLin v⟫_ℝ := by
  rcases eq_or_ne H 0 with rfl | hH0
  · simp
  · let w := hH.isHermitian.eigenvectorBasis
    let μ := hH.isHermitian.eigenvalues
    have hL : ∀ j : n, H.toEuclideanLin (w j) = (μ j) • w j :=
      toEuclideanLin_eigenvectorBasis_of_isHermitian hH.isHermitian
    rw [eigenbasis_diag_inner hL v, eigenbasis_norm_sq w v, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rcases eq_or_ne (μ k) 0 with hk0 | hkne
    · rw [repr_eq_zero_of_mem_orthogonal_ker hH.isHermitian hv hk0]; simp
    · have hLeast := isLeast_minPosEigenvalue_of_posSemidef hH hH0
      have hk_eig : Module.End.HasEigenvalue H.toEuclideanLin (μ k) :=
        (hasEigenvalue_toEuclideanLin_iff_of_isHermitian hH.isHermitian).mpr ⟨k, rfl⟩
      exact mul_le_mul_of_nonneg_right (hLeast.2 ⟨hk_eig, hkne⟩) (sq_nonneg _)

/-- Resolvent norm contraction `‖lam (H + lam I)⁻¹ v‖ ≤ (lam / (minPosEigenvalue H + lam)) ‖v‖`
on `(ker H)ᗮ`. -/
theorem norm_smul_inv_add_smul_one_le_of_mem_orthogonal_ker {H : Matrix n n ℝ}
    (hH : H.PosSemidef) {lam : ℝ} (hlam : 0 < lam) {v : EuclideanSpace ℝ n}
    (hv : v ∈ (LinearMap.ker H.toEuclideanLin)ᗮ) :
    ‖lam • (H + lam • (1 : Matrix n n ℝ))⁻¹.toEuclideanLin v‖ ≤
      (lam / (minPosEigenvalue H + lam)) * ‖v‖ := by
  rcases eq_or_ne H 0 with rfl | hH0
  · have hv0 : v = 0 := by
      have hker : LinearMap.ker (0 : Matrix n n ℝ).toEuclideanLin = ⊤ := by simp
      rw [hker, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at hv
      exact hv
    simp [hv0]
  · let w := hH.isHermitian.eigenvectorBasis
    let μ := hH.isHermitian.eigenvalues
    let c := lam / (minPosEigenvalue H + lam)
    have hmin_nn := minPosEigenvalue_nonneg_of_posSemidef hH
    have hc_nn : 0 ≤ c := div_nonneg hlam.le (add_pos_of_nonneg_of_pos hmin_nn hlam).le
    let L : EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n :=
      lam • (H + lam • (1 : Matrix n n ℝ))⁻¹.toEuclideanLin
    have hL : ∀ j : n, L (w j) = (lam / (μ j + lam)) • w j := fun j ↦ by
      change lam • (H + lam • (1 : Matrix n n ℝ))⁻¹.toEuclideanLin (w j) = _
      rw [inv_add_smul_one_toEuclideanLin_eigenvectorBasis hH hlam j, smul_smul, div_eq_mul_inv]
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc_nn (norm_nonneg _))).mp ?_
    change ‖L v‖ ^ 2 ≤ (c * ‖v‖) ^ 2
    rw [eigenbasis_diag_norm_sq hL v, mul_pow, eigenbasis_norm_sq w v, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rcases eq_or_ne (μ k) 0 with hk0 | hkne
    · rw [repr_eq_zero_of_mem_orthogonal_ker hH.isHermitian hv hk0]; simp
    · have hLeast := isLeast_minPosEigenvalue_of_posSemidef hH hH0
      have hk_eig : Module.End.HasEigenvalue H.toEuclideanLin (μ k) :=
        (hasEigenvalue_toEuclideanLin_iff_of_isHermitian hH.isHermitian).mpr ⟨k, rfl⟩
      have hle_μ : minPosEigenvalue H ≤ μ k := hLeast.2 ⟨hk_eig, hkne⟩
      have hpos_min : 0 < minPosEigenvalue H + lam := add_pos_of_nonneg_of_pos hmin_nn hlam
      have hpos_k : 0 < μ k + lam := add_pos_of_nonneg_of_pos (hH.eigenvalues_nonneg k) hlam
      have hfrac : lam / (μ k + lam) ≤ c :=
        div_le_div_of_nonneg_left hlam.le hpos_min (by linarith)
      have hsq : (lam / (μ k + lam)) ^ 2 ≤ c ^ 2 :=
        pow_le_pow_left₀ (div_nonneg hlam.le hpos_k.le) hfrac 2
      exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

/-- Kernel equality `ker (Bᵀ * B) = ker B`. -/
theorem ker_transpose_mul_self_toEuclideanLin {r : Type*} [Fintype r] (B : Matrix r n ℝ) :
    LinearMap.ker (Bᵀ * B).toEuclideanLin = LinearMap.ker B.toEuclideanLin := by
  classical
  ext v
  simp only [LinearMap.mem_ker]
  refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
  · have hq := B.inner_toEuclideanLin_toEuclideanLin (1 : Matrix r r ℝ) v
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply, Matrix.mul_one,
      Matrix.conjTranspose_eq_transpose_of_trivial] at hq
    rw [← Matrix.toEuclideanLin, hv, inner_zero_right, real_inner_self_eq_norm_sq,
      sq_eq_zero_iff, norm_eq_zero] at hq
    exact hq
  · apply WithLp.ofLp_injective 2
    change (Bᵀ * B) *ᵥ v.ofLp = 0
    have hv0 : B *ᵥ v.ofLp = 0 := congr_arg (WithLp.ofLp (p := 2)) hv
    rw [← Matrix.mulVec_mulVec, hv0, Matrix.mulVec_zero]

end SpectralResolventHelpers

end Papers.arxiv_2510_02156

end
