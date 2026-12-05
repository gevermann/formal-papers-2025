module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Kuang, Alexis Montoison, Vishwas Rao,
   François Pacaud, Mihai Anitescu, "Recovering sparse DFT from missing signals via interior
   point method on GPU", arXiv:2502.04217 (v1), https://arxiv.org/abs/2502.04217v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.ConjugateGradient
public import Papers.arxiv_2502_04217.PreconditionedLimit

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Spectral Conditioning, Preconditioned Conjugate Gradient Rate, and RIP Comparison

This module formalizes the spectral condition number $\kappa(A)$, its equivalence to $\kappa_2(A)$
on symmetric positive definite matrices, the symmetric split-preconditioned KKT operator
$P^{-1/2} K P^{-1/2}$, the $n \times n$ symmetric similarity reduction of $(P^{-1} K)_{11}$, the
asymptotic limit and uniform central-path boundedness of $\kappa(P^{-1} K)$ as $\mu \to 0$, the
Chebyshev preconditioned Conjugate Gradient convergence estimate, the Restricted Isometry Property
(RIP) eigenvalue comparison, and a 4-point missing-observation sparse-DFT non-vacuity witness from
Wei Kuang, Alexis Montoison, Vishwas Rao, François Pacaud, and Mihai Anitescu, *Recovering sparse
DFT from missing signals via interior point method on GPU* (`arXiv:2502.04217v1`), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2502_04217.spectralCondNumber`, `Papers.arxiv_2502_04217.activeGramMinEig`,
  `Papers.arxiv_2502_04217.activeGramMaxEig`, `Papers.arxiv_2502_04217.activeGramEig_bounds`,
  `Papers.arxiv_2502_04217.spectralCondNumber_eq_l2CondNumber_of_posDef`: spectral condition
  number $\kappa(A)$, extremal eigenvalues $\lambda_1, \lambda_\ell$ of $Q^\star$, and identity
  $\kappa(A) = \kappa_2(A) \ge 1$ on symmetric positive definite matrices.
* `Papers.arxiv_2502_04217.symmPrecondKKT`, `Papers.arxiv_2502_04217.posDef_symmPrecondKKT`,
  `Papers.arxiv_2502_04217.spectrum_precondKKTMatrix_eq_symmPrecondKKT`,
  `Papers.arxiv_2502_04217.spectralCondNumber_precondKKTMatrix_eq_l2CondNumber`: split
  preconditioned operator $P^{-1/2} K P^{-1/2}$ and spectral equivalence with $P^{-1} K$.
* `Papers.arxiv_2502_04217.symmPrecondBlock11`, `Papers.arxiv_2502_04217.symmLimitBlock11`,
  `Papers.arxiv_2502_04217.tendsto_spectralCondNumber_precondKKT`,
  `Papers.arxiv_2502_04217.tendsto_spectralCondNumber_precondKKT_of_nonempty`,
  `Papers.arxiv_2502_04217.tendsto_spectralCondNumber_precondKKT_of_empty`,
  `Papers.arxiv_2502_04217.exists_spectralCondNumber_precondKKT_bound`: $O(\sqrt{\mu})$ Weyl
  bounds, asymptotic limit $\max\{1, \lambda_\ell\} / \min\{1, \lambda_1\}$, and neighborhood bound.
* `Papers.arxiv_2502_04217.precondCG_error_bound_precondKKT`,
  `Papers.arxiv_2502_04217.exists_precondCG_uniform_bound_centralPath`,
  `Papers.arxiv_2502_04217.limitCond_le_of_rip_activeGram`,
  `Papers.arxiv_2502_04217.fountoulakisBound`,
  `Papers.arxiv_2502_04217.tendsto_fountoulakis_bound`,
  `Papers.arxiv_2502_04217.sparseDFT_intended_domain_nonvacuity`: PCG rate, RIP bounds, and
  4-point missing-signal sparse-DFT witness ($\lim_{\mu \to 0^+} \kappa_\mu = 4 / 3 > 1$).

## Source correspondence

* Section 3.5, lines 1019–1021: `spectralCondNumber`, `activeGramMinEig`, `activeGramMaxEig`,
  `activeGramEig_bounds`, `spectralCondNumber_eq_l2CondNumber_of_posDef`.
* Section 3.5, Proposition 3.12 (`\label{prop:boundskappa}`, Eq. (3.46) `\label{eq:limitcond}`):
  `symmPrecondBlock11`, `symmLimitBlock11`, `tendsto_sSup_spectrum_precondKKTMatrix`,
  `tendsto_sInf_spectrum_precondKKTMatrix`, `tendsto_spectralCondNumber_precondKKT`,
  `tendsto_spectralCondNumber_precondKKT_of_nonempty`,
  `tendsto_spectralCondNumber_precondKKT_of_empty`, `exists_spectralCondNumber_precondKKT_bound`.
* Section 3.5, Remark 1 (Eq. (3.47)) & Remark 2 (`\label{r:jacek}`, Eqs. (3.48)–(3.50)):
  `symmPrecondKKT`, `precondCG_error_bound_precondKKT`, `limitCond_le_of_rip_activeGram`,
  `fountoulakisBound`, `tendsto_fountoulakis_bound`, `tendsto_fountoulakis_cond_ratio`.

## Formalization Notes

* Proposition 3.12 (line 1034) in `arXiv:2502.04217v1` inherits "full row rank" for
  $N_{\mathcal{A}}$ from Propositions 3.4, 3.6, and 3.11; per `KKTWellPosedness.lean` and
  `CentralPathSpeed.lean` (`errata_prop34_observedSubmatrix_four_fullRowRank`,
  `errata_def35_swapped_signs_counterexample`), we assume full column rank
  `Function.Injective (activeSubmatrix Mperp (activeVarSet βStar)).mulVecLin` and
  `SatisfiesCentrality`.
-/

public section

open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2502_04217

/-! ### Part 1: Spectral Condition Number, Active Gram Eigenvalues, and Split Preconditioning -/

/-- Spectral condition number $\kappa(A) = \sup \mathrm{spec}_{\mathbb{R}}(A) /
\inf \mathrm{spec}_{\mathbb{R}}(A)$ of a real square matrix $A$. -/
noncomputable def spectralCondNumber {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) : ℝ :=
  sSup (spectrum ℝ A) / sInf (spectrum ℝ A)

/-- Unfolding equation for `spectralCondNumber`. -/
theorem spectralCondNumber_def {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    spectralCondNumber A = sSup (spectrum ℝ A) / sInf (spectrum ℝ A) := by rfl

section EigenvalueHelpers
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma spectrum_eq_range_eigenvalues₀ {B : Matrix ι ι ℝ} (hB : B.IsHermitian) :
    spectrum ℝ B = Set.range hB.eigenvalues₀ := by
  rw [hB.spectrum_real_eq_range_eigenvalues]
  ext x; simp only [Set.mem_range]
  refine ⟨fun ⟨i, hi⟩ ↦ ⟨(Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))).symm i, ?_⟩,
    fun ⟨k, hk⟩ ↦ ⟨Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι)) k, ?_⟩⟩
  · rw [← hB.eigenvalues_apply_equivOfCardEq, Equiv.apply_symm_apply]; exact hi
  · rw [hB.eigenvalues_apply_equivOfCardEq]; exact hk

private lemma isGreatest_spectrum_of_isHermitian [Nonempty ι] {B : Matrix ι ι ℝ}
    (hB : B.IsHermitian) :
    IsGreatest (spectrum ℝ B) (hB.eigenvalues₀ ⟨0, Fintype.card_pos⟩) := by
  rw [spectrum_eq_range_eigenvalues₀ hB]
  exact ⟨⟨⟨0, Fintype.card_pos⟩, rfl⟩,
    fun _ ⟨k, hk⟩ ↦ hk ▸ hB.eigenvalues₀_antitone (Fin.zero_le k)⟩

private lemma isLeast_spectrum_of_isHermitian [Nonempty ι] {B : Matrix ι ι ℝ}
    (hB : B.IsHermitian) :
    IsLeast (spectrum ℝ B)
      (hB.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩) := by
  rw [spectrum_eq_range_eigenvalues₀ hB]
  refine ⟨⟨⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩, rfl⟩, ?_⟩
  rintro _ ⟨k, rfl⟩
  exact hB.eigenvalues₀_antitone (show k.1 ≤ Fintype.card ι - 1 by omega)

private lemma csSup_spectrum_eq_eigenvalues₀ [Nonempty ι] {B : Matrix ι ι ℝ} (hB : B.IsHermitian) :
    sSup (spectrum ℝ B) = hB.eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
  (isGreatest_spectrum_of_isHermitian hB).csSup_eq

private lemma csInf_spectrum_eq_eigenvalues₀ [Nonempty ι] {B : Matrix ι ι ℝ} (hB : B.IsHermitian) :
    sInf (spectrum ℝ B) =
      hB.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩ :=
  (isLeast_spectrum_of_isHermitian hB).csInf_eq

private lemma spectrum_conj_of_isUnit (A : Matrix ι ι ℝ) {V : Matrix ι ι ℝ} (hV : IsUnit V) :
    spectrum ℝ (V * A * V⁻¹) = spectrum ℝ A := by
  have hdet : IsUnit V.det := V.isUnit_iff_isUnit_det.mp hV
  have hVinv : IsUnit V⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hV
  ext μ
  simp only [spectrum.mem_iff, not_iff_not]
  have hconj : algebraMap ℝ (Matrix ι ι ℝ) μ - V * A * V⁻¹ =
      V * (algebraMap ℝ (Matrix ι ι ℝ) μ - A) * V⁻¹ := by
    rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.mul_one, Matrix.smul_mul, Matrix.mul_nonsing_inv V hdet]
  rw [hconj]
  refine ⟨fun hu ↦ ?_, fun hu ↦ (hV.mul hu).mul hVinv⟩
  have hmid : V⁻¹ * ((V * (algebraMap ℝ (Matrix ι ι ℝ) μ - A) * V⁻¹) * V) =
      algebraMap ℝ (Matrix ι ι ℝ) μ - A := by
    simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul V hdet, Matrix.mul_one]
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul V hdet, Matrix.one_mul]
  exact hmid ▸ hVinv.mul (hu.mul hV)

end EigenvalueHelpers

section ActiveGramEigenvalues
variable {obs : Type*} [Fintype obs] {n : ℕ}

/-- Minimum eigenvalue $\lambda_1 = \inf \mathrm{spec}_{\mathbb{R}}(Q^\star)$ of the active Gram
matrix `activeGramMatrix Mperp βStar`. -/
noncomputable def activeGramMinEig (Mperp : Matrix obs (Fin n) ℝ) (βStar : Fin n → ℝ) : ℝ :=
  sInf (spectrum ℝ (activeGramMatrix Mperp βStar))

/-- Unfolding equation for `activeGramMinEig`. -/
theorem activeGramMinEig_def (Mperp : Matrix obs (Fin n) ℝ) (βStar : Fin n → ℝ) :
    activeGramMinEig Mperp βStar = sInf (spectrum ℝ (activeGramMatrix Mperp βStar)) := by rfl

/-- Maximum eigenvalue $\lambda_\ell = \sup \mathrm{spec}_{\mathbb{R}}(Q^\star)$ of the active Gram
matrix `activeGramMatrix Mperp βStar`. -/
noncomputable def activeGramMaxEig (Mperp : Matrix obs (Fin n) ℝ) (βStar : Fin n → ℝ) : ℝ :=
  sSup (spectrum ℝ (activeGramMatrix Mperp βStar))

/-- Unfolding equation for `activeGramMaxEig`. -/
theorem activeGramMaxEig_def (Mperp : Matrix obs (Fin n) ℝ) (βStar : Fin n → ℝ) :
    activeGramMaxEig Mperp βStar = sSup (spectrum ℝ (activeGramMatrix Mperp βStar)) := by rfl

/-- When `activeVarSet βStar` is nonempty, `activeGramMinEig Mperp βStar` belongs to
`spectrum ℝ (activeGramMatrix Mperp βStar)`. -/
theorem activeGramMinEig_mem_spectrum (Mperp : Matrix obs (Fin n) ℝ) {βStar : Fin n → ℝ}
    (hAct : (activeVarSet βStar).Nonempty) :
    activeGramMinEig Mperp βStar ∈ spectrum ℝ (activeGramMatrix Mperp βStar) := by
  let : Nonempty {j : Fin n // j ∈ activeVarSet βStar} := hAct.to_subtype
  have hLeast := isLeast_spectrum_of_isHermitian (isHermitian_activeGramMatrix Mperp βStar)
  exact activeGramMinEig_def Mperp βStar ▸ hLeast.csInf_eq ▸ hLeast.1

/-- When `activeVarSet βStar` is nonempty, `activeGramMaxEig Mperp βStar` belongs to
`spectrum ℝ (activeGramMatrix Mperp βStar)`. -/
theorem activeGramMaxEig_mem_spectrum (Mperp : Matrix obs (Fin n) ℝ) {βStar : Fin n → ℝ}
    (hAct : (activeVarSet βStar).Nonempty) :
    activeGramMaxEig Mperp βStar ∈ spectrum ℝ (activeGramMatrix Mperp βStar) := by
  let : Nonempty {j : Fin n // j ∈ activeVarSet βStar} := hAct.to_subtype
  have hGreat := isGreatest_spectrum_of_isHermitian (isHermitian_activeGramMatrix Mperp βStar)
  exact activeGramMaxEig_def Mperp βStar ▸ hGreat.csSup_eq ▸ hGreat.1

/-- When `activeVarSet βStar` is nonempty, `activeGramMinEig Mperp βStar ≤
activeGramMaxEig Mperp βStar`. -/
theorem activeGramMinEig_le_activeGramMaxEig (Mperp : Matrix obs (Fin n) ℝ) {βStar : Fin n → ℝ}
    (hAct : (activeVarSet βStar).Nonempty) :
    activeGramMinEig Mperp βStar ≤ activeGramMaxEig Mperp βStar := by
  let : Nonempty {j : Fin n // j ∈ activeVarSet βStar} := hAct.to_subtype
  have hGreat := isGreatest_spectrum_of_isHermitian (isHermitian_activeGramMatrix Mperp βStar)
  rw [activeGramMaxEig_def, hGreat.csSup_eq]
  exact hGreat.2 (activeGramMinEig_mem_spectrum Mperp hAct)

/-- When `activeVarSet βStar` is nonempty and `activeSubmatrix Mperp (activeVarSet βStar)` has full
column rank, `0 < activeGramMinEig Mperp βStar`, `activeGramMinEig ≤ activeGramMaxEig`, and both
belong to `spectrum ℝ (activeGramMatrix Mperp βStar)`. -/
theorem activeGramEig_bounds {Mperp : Matrix obs (Fin n) ℝ} {βStar : Fin n → ℝ}
    (hAct : (activeVarSet βStar).Nonempty)
    (hRank : Function.Injective (activeSubmatrix Mperp (activeVarSet βStar)).mulVecLin) :
    0 < activeGramMinEig Mperp βStar ∧
      activeGramMinEig Mperp βStar ≤ activeGramMaxEig Mperp βStar ∧
      activeGramMinEig Mperp βStar ∈ spectrum ℝ (activeGramMatrix Mperp βStar) ∧
      activeGramMaxEig Mperp βStar ∈ spectrum ℝ (activeGramMatrix Mperp βStar) := by
  have hmin_mem := activeGramMinEig_mem_spectrum Mperp hAct
  exact ⟨pos_of_mem_spectrum_activeGramMatrix hRank hmin_mem,
    activeGramMinEig_le_activeGramMaxEig Mperp hAct,
    hmin_mem, activeGramMaxEig_mem_spectrum Mperp hAct⟩

end ActiveGramEigenvalues

section PosDefCondNumber
open scoped Matrix.Norms.L2Operator

/-- For any symmetric positive definite matrix $A$ on a nonempty finite index type, the spectral
condition number `spectralCondNumber A` equals the Euclidean condition number `A.l2CondNumber` and
satisfies `1 ≤ spectralCondNumber A`. -/
theorem spectralCondNumber_eq_l2CondNumber_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    spectralCondNumber A = A.l2CondNumber ∧ 1 ≤ spectralCondNumber A := by
  let lam := hA.isHermitian.eigenvalues
  let U := hA.isHermitian.eigenvectorUnitary
  have hLeast := isLeast_spectrum_of_isHermitian hA.isHermitian
  have hmin_pos : 0 < sInf (spectrum ℝ A) := by
    have hmem : sInf (spectrum ℝ A) ∈ Set.range lam := by
      rw [← hA.isHermitian.spectrum_real_eq_range_eigenvalues, hLeast.csInf_eq]; exact hLeast.1
    rcases hmem with ⟨i, hi⟩
    rw [← hi]; exact hA.eigenvalues_pos i
  have hnormA : ‖A‖ = sSup (spectrum ℝ A) := by
    rw [hA.posSemidef.l2_opNorm_eq_eigenvalues₀_zero, csSup_spectrum_eq_eigenvalues₀]
  have hU_star_mul : ((star U : Matrix.unitaryGroup ι ℝ) : Matrix ι ι ℝ) *
      (U : Matrix ι ι ℝ) = 1 := Unitary.coe_star_mul_self U
  have hspec : A = (U : Matrix ι ι ℝ) * Matrix.diagonal lam *
      ((star U : Matrix.unitaryGroup ι ℝ) : Matrix ι ι ℝ) :=
    hA.isHermitian.spectral_theorem.trans rfl
  have hA_inv : A⁻¹ = (U : Matrix ι ι ℝ) * Matrix.diagonal (fun i ↦ (lam i)⁻¹) *
      ((star U : Matrix.unitaryGroup ι ℝ) : Matrix ι ι ℝ) := by
    apply Matrix.inv_eq_right_inv
    have hmul : A * ((U : Matrix ι ι ℝ) * Matrix.diagonal (fun i ↦ (lam i)⁻¹) *
        ((star U : Matrix.unitaryGroup ι ℝ) : Matrix ι ι ℝ)) =
        (U : Matrix ι ι ℝ) * (Matrix.diagonal lam *
          (((star U : Matrix.unitaryGroup ι ℝ) : Matrix ι ι ℝ) * (U : Matrix ι ι ℝ)) *
          Matrix.diagonal (fun i ↦ (lam i)⁻¹)) *
          ((star U : Matrix.unitaryGroup ι ℝ) : Matrix ι ι ℝ) := by
      conv_lhs => rw [hspec]
      simp only [Matrix.mul_assoc]
    have hdiag_inv : (Matrix.diagonal fun i ↦ lam i * (lam i)⁻¹) = 1 := by
      rw [← Matrix.diagonal_one]; congr 1; ext i; exact mul_inv_cancel₀ (hA.eigenvalues_pos i).ne'
    rw [hmul, hU_star_mul, Matrix.mul_one, Matrix.diagonal_mul_diagonal, hdiag_inv,
      Matrix.mul_one, Unitary.coe_mul_star_self]
  have hnormAinv : ‖A⁻¹‖ = (sInf (spectrum ℝ A))⁻¹ := by
    rw [hA_inv, CStarRing.norm_mul_coe_unitary _ (star U), CStarRing.norm_coe_unitary_mul U,
      Matrix.l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hmin_pos.le)).mpr fun i ↦ ?_) ?_
    · rw [Real.norm_of_nonneg (inv_nonneg.mpr (hA.posSemidef.eigenvalues_nonneg i))]
      exact inv_anti₀ hmin_pos (hLeast.csInf_eq ▸
        hLeast.2 (hA.isHermitian.spectrum_real_eq_range_eigenvalues ▸ ⟨i, rfl⟩))
    · have hmem : sInf (spectrum ℝ A) ∈ Set.range lam := by
        rw [← hA.isHermitian.spectrum_real_eq_range_eigenvalues, hLeast.csInf_eq]; exact hLeast.1
      rcases hmem with ⟨j, hj⟩
      rw [← hj, ← Real.norm_of_nonneg (inv_nonneg.mpr (hA.posSemidef.eigenvalues_nonneg j))]
      exact norm_le_pi_norm (fun i : ι ↦ (lam i)⁻¹) j
  have heq : spectralCondNumber A = A.l2CondNumber := by
    rw [spectralCondNumber_def, Matrix.l2CondNumber_def, hnormA, hnormAinv, div_eq_mul_inv]
  exact ⟨heq, heq ▸ Matrix.one_le_l2CondNumber hA.isUnit⟩

end PosDefCondNumber

section SplitPreconditioned
open scoped MatrixOrder Matrix.Norms.L2Operator

variable {obs : Type*} [Fintype obs] {n : ℕ}

/-- Symmetric split-preconditioned condensed KKT matrix $P^{-1/2} K P^{-1/2}$ on
`Fin n ⊕ Fin n`. -/
noncomputable def symmPrecondKKT (Mperp : Matrix obs (Fin n) ℝ) (s₁ ν₁ s₂ ν₂ : Fin n → ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  (CFC.sqrt (kktPreconditioner s₁ ν₁ s₂ ν₂))⁻¹ * condensedKKTMatrix Mperp s₁ ν₁ s₂ ν₂ *
    (CFC.sqrt (kktPreconditioner s₁ ν₁ s₂ ν₂))⁻¹

/-- Unfolding equation for `symmPrecondKKT`. -/
theorem symmPrecondKKT_def (Mperp : Matrix obs (Fin n) ℝ) (s₁ ν₁ s₂ ν₂ : Fin n → ℝ) :
    symmPrecondKKT Mperp s₁ ν₁ s₂ ν₂ =
      (CFC.sqrt (kktPreconditioner s₁ ν₁ s₂ ν₂))⁻¹ * condensedKKTMatrix Mperp s₁ ν₁ s₂ ν₂ *
        (CFC.sqrt (kktPreconditioner s₁ ν₁ s₂ ν₂))⁻¹ := by rfl

private lemma isSymm_sqrt_kktPreconditioner (s₁ ν₁ s₂ ν₂ : Fin n → ℝ) :
    (CFC.sqrt (kktPreconditioner s₁ ν₁ s₂ ν₂)).IsSymm := by
  have h0 : 0 ≤ CFC.sqrt (kktPreconditioner s₁ ν₁ s₂ ν₂) :=
    CFC.sqrt_nonneg (kktPreconditioner s₁ ν₁ s₂ ν₂)
  exact Matrix.isHermitian_iff_isSymm.mp (Matrix.nonneg_iff_posSemidef.mp h0).isHermitian

private lemma sq_sqrt_kktPreconditioner_and_isUnit {s₁ ν₁ s₂ ν₂ : Fin n → ℝ}
    (hs₁ : ∀ i, 0 < s₁ i) (hν₁ : ∀ i, 0 < ν₁ i) (hs₂ : ∀ i, 0 < s₂ i) (hν₂ : ∀ i, 0 < ν₂ i) :
    CFC.sqrt (kktPreconditioner s₁ ν₁ s₂ ν₂) * CFC.sqrt (kktPreconditioner s₁ ν₁ s₂ ν₂) =
      kktPreconditioner s₁ ν₁ s₂ ν₂ ∧
    IsUnit (CFC.sqrt (kktPreconditioner s₁ ν₁ s₂ ν₂)) := by
  set P := kktPreconditioner s₁ ν₁ s₂ ν₂
  set S := CFC.sqrt P
  have hP : P.PosDef := posDef_kktPreconditioner hs₁ hν₁ hs₂ hν₂
  have hnn : 0 ≤ P := Matrix.nonneg_iff_posSemidef.mpr hP.posSemidef
  have hsq : S * S = P := by rw [← sq, CFC.sq_sqrt P]
  have hdetP : P.det ≠ 0 := hP.det_pos.ne'
  have hdetS : S.det ≠ 0 := fun h0 ↦ hdetP (by rw [← hsq, Matrix.det_mul, h0, zero_mul])
  exact ⟨hsq, S.isUnit_iff_isUnit_det.mpr hdetS.isUnit⟩

/-- Symmetry of the split-preconditioned KKT matrix `symmPrecondKKT`. -/
theorem isSymm_symmPrecondKKT (Mperp : Matrix obs (Fin n) ℝ) (s₁ ν₁ s₂ ν₂ : Fin n → ℝ) :
    (symmPrecondKKT Mperp s₁ ν₁ s₂ ν₂).IsSymm := by
  rw [symmPrecondKKT_def, Matrix.IsSymm]
  have hSinv : ((CFC.sqrt (kktPreconditioner s₁ ν₁ s₂ ν₂))⁻¹)ᵀ =
      (CFC.sqrt (kktPreconditioner s₁ ν₁ s₂ ν₂))⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, (isSymm_sqrt_kktPreconditioner s₁ ν₁ s₂ ν₂).eq]
  rw [Matrix.transpose_mul, Matrix.transpose_mul, hSinv,
    (isSymm_condensedKKTMatrix Mperp s₁ ν₁ s₂ ν₂).eq, Matrix.mul_assoc]

/-- Real Hermitian property of `symmPrecondKKT`. -/
theorem isHermitian_symmPrecondKKT (Mperp : Matrix obs (Fin n) ℝ) (s₁ ν₁ s₂ ν₂ : Fin n → ℝ) :
    (symmPrecondKKT Mperp s₁ ν₁ s₂ ν₂).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_symmPrecondKKT Mperp s₁ ν₁ s₂ ν₂)

/-- Strict positive definiteness of `symmPrecondKKT` when $s_1, \nu_1, s_2, \nu_2 > 0$. -/
theorem posDef_symmPrecondKKT (Mperp : Matrix obs (Fin n) ℝ) {s₁ ν₁ s₂ ν₂ : Fin n → ℝ}
    (hs₁ : ∀ i, 0 < s₁ i) (hν₁ : ∀ i, 0 < ν₁ i) (hs₂ : ∀ i, 0 < s₂ i) (hν₂ : ∀ i, 0 < ν₂ i) :
    (symmPrecondKKT Mperp s₁ ν₁ s₂ ν₂).PosDef := by
  let S := CFC.sqrt (kktPreconditioner s₁ ν₁ s₂ ν₂)
  let K := condensedKKTMatrix Mperp s₁ ν₁ s₂ ν₂
  have hK : K.PosDef := posDef_condensedKKTMatrix Mperp hs₁ hν₁ hs₂ hν₂
  obtain ⟨-, hUnitS⟩ := sq_sqrt_kktPreconditioner_and_isUnit hs₁ hν₁ hs₂ hν₂
  have hdetS : IsUnit S.det := S.isUnit_iff_isUnit_det.mp hUnitS
  have hSinv_symm : (S⁻¹)ᵀ = S⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, (isSymm_sqrt_kktPreconditioner s₁ ν₁ s₂ ν₂).eq]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (isHermitian_symmPrecondKKT Mperp s₁ ν₁ s₂ ν₂) fun x hx ↦ ?_
  rw [star_trivial, symmPrecondKKT_def]
  let y := S⁻¹ *ᵥ x
  have hy : y ≠ 0 := fun hy0 ↦ hx <| by
    have hx_eq : S *ᵥ y = x := by
      simp only [y, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv S hdetS, Matrix.one_mulVec]
    rw [← hx_eq, hy0, Matrix.mulVec_zero]
  have hquad : x ⬝ᵥ ((S⁻¹ * K * S⁻¹) *ᵥ x) = y ⬝ᵥ (K *ᵥ y) := by
    change x ⬝ᵥ ((S⁻¹ * K * S⁻¹) *ᵥ x) = (S⁻¹ *ᵥ x) ⬝ᵥ (K *ᵥ (S⁻¹ *ᵥ x))
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, hSinv_symm, ← Matrix.mulVec_mulVec]
  rw [hquad]
  simpa only [star_trivial] using hK.dotProduct_mulVec_pos hy

/-- Similarity identity relating `precondKKTMatrix` ($P^{-1} K$) and `symmPrecondKKT`
($P^{-1/2} K P^{-1/2}$) yields identical real spectra for $s_1, \nu_1, s_2, \nu_2 > 0$. -/
theorem spectrum_precondKKTMatrix_eq_symmPrecondKKT (Mperp : Matrix obs (Fin n) ℝ)
    {s₁ ν₁ s₂ ν₂ : Fin n → ℝ}
    (hs₁ : ∀ i, 0 < s₁ i) (hν₁ : ∀ i, 0 < ν₁ i) (hs₂ : ∀ i, 0 < s₂ i) (hν₂ : ∀ i, 0 < ν₂ i) :
    spectrum ℝ (precondKKTMatrix Mperp s₁ ν₁ s₂ ν₂) =
      spectrum ℝ (symmPrecondKKT Mperp s₁ ν₁ s₂ ν₂) := by
  obtain ⟨hsq, hUnitS⟩ := sq_sqrt_kktPreconditioner_and_isUnit hs₁ hν₁ hs₂ hν₂
  let P := kktPreconditioner s₁ ν₁ s₂ ν₂
  let S := CFC.sqrt P
  have hdetS : IsUnit S.det := S.isUnit_iff_isUnit_det.mp hUnitS
  have hPinv : P⁻¹ = S⁻¹ * S⁻¹ := by
    change (kktPreconditioner s₁ ν₁ s₂ ν₂)⁻¹ = S⁻¹ * S⁻¹; rw [← hsq, Matrix.mul_inv_rev]
  have hconj : S * precondKKTMatrix Mperp s₁ ν₁ s₂ ν₂ * S⁻¹ =
      symmPrecondKKT Mperp s₁ ν₁ s₂ ν₂ := by
    rw [precondKKTMatrix_def, symmPrecondKKT_def]
    change S * (P⁻¹ * condensedKKTMatrix Mperp s₁ ν₁ s₂ ν₂) * S⁻¹ =
      S⁻¹ * condensedKKTMatrix Mperp s₁ ν₁ s₂ ν₂ * S⁻¹
    rw [hPinv]; simp only [← Matrix.mul_assoc, Matrix.mul_nonsing_inv S hdetS, Matrix.one_mul]
  rw [← hconj, spectrum_conj_of_isUnit _ hUnitS]

/-- In positive dimension (`[NeZero n]`) for $s_1, \nu_1, s_2, \nu_2 > 0$, the spectral condition
number of `precondKKTMatrix` equals the Euclidean condition number of `symmPrecondKKT` and is at
least $1$. -/
theorem spectralCondNumber_precondKKTMatrix_eq_l2CondNumber [NeZero n]
    (Mperp : Matrix obs (Fin n) ℝ) {s₁ ν₁ s₂ ν₂ : Fin n → ℝ}
    (hs₁ : ∀ i, 0 < s₁ i) (hν₁ : ∀ i, 0 < ν₁ i) (hs₂ : ∀ i, 0 < s₂ i) (hν₂ : ∀ i, 0 < ν₂ i) :
    spectralCondNumber (precondKKTMatrix Mperp s₁ ν₁ s₂ ν₂) =
        (symmPrecondKKT Mperp s₁ ν₁ s₂ ν₂).l2CondNumber ∧
      1 ≤ spectralCondNumber (precondKKTMatrix Mperp s₁ ν₁ s₂ ν₂) := by
  let : Nonempty (Fin n ⊕ Fin n) := ⟨Sum.inl ⟨0, NeZero.pos n⟩⟩
  have hspec : spectralCondNumber (precondKKTMatrix Mperp s₁ ν₁ s₂ ν₂) =
      spectralCondNumber (symmPrecondKKT Mperp s₁ ν₁ s₂ ν₂) := by
    rw [spectralCondNumber_def, spectralCondNumber_def,
      spectrum_precondKKTMatrix_eq_symmPrecondKKT Mperp hs₁ hν₁ hs₂ hν₂]
  rw [hspec]
  exact spectralCondNumber_eq_l2CondNumber_of_posDef (posDef_symmPrecondKKT Mperp hs₁ hν₁ hs₂ hν₂)

end SplitPreconditioned

/-! ### Part 2: Symmetric $n \times n$ Similarity Reduction, Eigenvalue Convergence, and
Central-Path Condition-Number Bounds -/

section Block11
variable {obs : Type*} [Fintype obs] {n : ℕ}

/-- Symmetric $n \times n$ matrix
$I + (\Lambda_1 D^{-1})^{1/2} (M_\perp^\top M_\perp - I) (\Lambda_1 D^{-1})^{1/2}$ diagonally
similar to the $(1, 1)$ block of `precondKKTMatrix`. -/
noncomputable def symmPrecondBlock11 (Mperp : Matrix obs (Fin n) ℝ)
    (s₁ ν₁ s₂ ν₂ : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 + Matrix.diagonal (fun i ↦
        Real.sqrt ((lambdaOneDiag s₁ ν₁ s₂ ν₂ * (precondDiagD s₁ ν₁ s₂ ν₂)⁻¹) i i)) *
      (Mperpᵀ * Mperp - 1) *
      Matrix.diagonal (fun i ↦
        Real.sqrt ((lambdaOneDiag s₁ ν₁ s₂ ν₂ * (precondDiagD s₁ ν₁ s₂ ν₂)⁻¹) i i))

/-- Unfolding equation for `symmPrecondBlock11`. -/
theorem symmPrecondBlock11_def (Mperp : Matrix obs (Fin n) ℝ) (s₁ ν₁ s₂ ν₂ : Fin n → ℝ) :
    symmPrecondBlock11 Mperp s₁ ν₁ s₂ ν₂ =
      1 + Matrix.diagonal (fun i ↦
            Real.sqrt ((lambdaOneDiag s₁ ν₁ s₂ ν₂ * (precondDiagD s₁ ν₁ s₂ ν₂)⁻¹) i i)) *
          (Mperpᵀ * Mperp - 1) *
          Matrix.diagonal (fun i ↦
            Real.sqrt ((lambdaOneDiag s₁ ν₁ s₂ ν₂ * (precondDiagD s₁ ν₁ s₂ ν₂)⁻¹) i i)) := by rfl

/-- Symmetric $n \times n$ limiting block
$I + \mathrm{diag}(\mathbf{1}_{\mathcal{A}}) (M_\perp^\top M_\perp - I)
\mathrm{diag}(\mathbf{1}_{\mathcal{A}})$ as $\mu \to 0$. -/
noncomputable def symmLimitBlock11 (Mperp : Matrix obs (Fin n) ℝ) (βStar : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  1 + Matrix.diagonal (activeIndVec βStar) * (Mperpᵀ * Mperp - 1) *
      Matrix.diagonal (activeIndVec βStar)

/-- Unfolding equation for `symmLimitBlock11`. -/
theorem symmLimitBlock11_def (Mperp : Matrix obs (Fin n) ℝ) (βStar : Fin n → ℝ) :
    symmLimitBlock11 Mperp βStar =
      1 + Matrix.diagonal (activeIndVec βStar) * (Mperpᵀ * Mperp - 1) *
          Matrix.diagonal (activeIndVec βStar) := by rfl

private lemma isSymm_one_add_diag_mul_gram_sub_one_mul_diag
    (Mperp : Matrix obs (Fin n) ℝ) (d : Fin n → ℝ) :
    (1 + Matrix.diagonal d * (Mperpᵀ * Mperp - 1) * Matrix.diagonal d).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.transpose_sub, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_one, Matrix.mul_assoc]

/-- Symmetry of `symmPrecondBlock11`. -/
theorem isSymm_symmPrecondBlock11 (Mperp : Matrix obs (Fin n) ℝ) (s₁ ν₁ s₂ ν₂ : Fin n → ℝ) :
    (symmPrecondBlock11 Mperp s₁ ν₁ s₂ ν₂).IsSymm :=
  symmPrecondBlock11_def Mperp s₁ ν₁ s₂ ν₂ ▸ isSymm_one_add_diag_mul_gram_sub_one_mul_diag Mperp _

/-- Real Hermitian property of `symmPrecondBlock11`. -/
theorem isHermitian_symmPrecondBlock11 (Mperp : Matrix obs (Fin n) ℝ) (s₁ ν₁ s₂ ν₂ : Fin n → ℝ) :
    (symmPrecondBlock11 Mperp s₁ ν₁ s₂ ν₂).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_symmPrecondBlock11 Mperp s₁ ν₁ s₂ ν₂)

/-- Symmetry of `symmLimitBlock11`. -/
theorem isSymm_symmLimitBlock11 (Mperp : Matrix obs (Fin n) ℝ) (βStar : Fin n → ℝ) :
    (symmLimitBlock11 Mperp βStar).IsSymm :=
  symmLimitBlock11_def Mperp βStar ▸ isSymm_one_add_diag_mul_gram_sub_one_mul_diag Mperp _

/-- Real Hermitian property of `symmLimitBlock11`. -/
theorem isHermitian_symmLimitBlock11 (Mperp : Matrix obs (Fin n) ℝ) (βStar : Fin n → ℝ) :
    (symmLimitBlock11 Mperp βStar).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_symmLimitBlock11 Mperp βStar)

/-- Strict positive definiteness of `symmPrecondBlock11` when $s_1, \nu_1, s_2, \nu_2 > 0$. -/
theorem posDef_symmPrecondBlock11 (Mperp : Matrix obs (Fin n) ℝ) {s₁ ν₁ s₂ ν₂ : Fin n → ℝ}
    (hs₁ : ∀ i, 0 < s₁ i) (hν₁ : ∀ i, 0 < ν₁ i) (hs₂ : ∀ i, 0 < s₂ i) (hν₂ : ∀ i, 0 < ν₂ i) :
    (symmPrecondBlock11 Mperp s₁ ν₁ s₂ ν₂).PosDef := by
  let w : Fin n → ℝ := fun i ↦ (lambdaOneDiag s₁ ν₁ s₂ ν₂ * (precondDiagD s₁ ν₁ s₂ ν₂)⁻¹) i i
  let WSqrt : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun i ↦ Real.sqrt (w i)
  have hw := lambdaOne_mul_precondDiagD_inv_diag_mem_Ioo hs₁ hν₁ hs₂ hν₂
  have hWSqrt_sq : WSqrt * WSqrt = Matrix.diagonal w := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i; exact Real.mul_self_sqrt (hw i).1.le
  have hdecomp : symmPrecondBlock11 Mperp s₁ ν₁ s₂ ν₂ =
      Matrix.diagonal (fun i ↦ 1 - w i) + (Mperp * WSqrt)ᵀ * (Mperp * WSqrt) := by
    rw [symmPrecondBlock11_def]
    change 1 + WSqrt * (Mperpᵀ * Mperp - 1) * WSqrt =
      Matrix.diagonal (fun i ↦ 1 - w i) + (Mperp * WSqrt)ᵀ * (Mperp * WSqrt)
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hWSqrt_sq, Matrix.transpose_mul,
      Matrix.diagonal_transpose]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_assoc, ← Matrix.diagonal_one]
    by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply_eq]; ring
    · simp only [Matrix.diagonal_apply_ne _ hij]; ring
  have hDiagPD : (Matrix.diagonal fun i ↦ 1 - w i).PosDef :=
    Matrix.posDef_diagonal_iff.mpr fun i ↦ sub_pos.mpr (hw i).2
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (isHermitian_symmPrecondBlock11 Mperp s₁ ν₁ s₂ ν₂) fun x hx ↦ ?_
  rw [star_trivial, hdecomp, Matrix.add_mulVec, dotProduct_add]
  have h1 : 0 < x ⬝ᵥ (Matrix.diagonal (fun i ↦ 1 - w i) *ᵥ x) := by
    simpa only [star_trivial] using hDiagPD.dotProduct_mulVec_pos hx
  have h2 : 0 ≤ x ⬝ᵥ (((Mperp * WSqrt)ᵀ * (Mperp * WSqrt)) *ᵥ x) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    simpa only [dotProduct, ← sq] using
      Finset.sum_nonneg fun r (_ : r ∈ Finset.univ) ↦ sq_nonneg (((Mperp * WSqrt) *ᵥ x) r)
  linarith

/-- In positive dimension (`[NeZero n]`) for $s_1, \nu_1, s_2, \nu_2 > 0$, the real spectrum of
`precondKKTMatrix` decomposes as `insert 1 (spectrum ℝ (symmPrecondBlock11 ...))`. -/
theorem spectrum_precondKKTMatrix_eq_insert_symmPrecondBlock11 [NeZero n]
    (Mperp : Matrix obs (Fin n) ℝ) {s₁ ν₁ s₂ ν₂ : Fin n → ℝ}
    (hs₁ : ∀ i, 0 < s₁ i) (hν₁ : ∀ i, 0 < ν₁ i) (hs₂ : ∀ i, 0 < s₂ i) (hν₂ : ∀ i, 0 < ν₂ i) :
    spectrum ℝ (precondKKTMatrix Mperp s₁ ν₁ s₂ ν₂) =
      insert (1 : ℝ) (spectrum ℝ (symmPrecondBlock11 Mperp s₁ ν₁ s₂ ν₂)) := by
  let w : Fin n → ℝ := fun i ↦ (lambdaOneDiag s₁ ν₁ s₂ ν₂ * (precondDiagD s₁ ν₁ s₂ ν₂)⁻¹) i i
  let WSqrt : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun i ↦ Real.sqrt (w i)
  let WSqrtInv : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun i ↦ (Real.sqrt (w i))⁻¹
  let B₁₁ : Matrix (Fin n) (Fin n) ℝ :=
    1 + lambdaOneDiag s₁ ν₁ s₂ ν₂ * (precondDiagD s₁ ν₁ s₂ ν₂)⁻¹ * (Mperpᵀ * Mperp - 1)
  have hw := lambdaOne_mul_precondDiagD_inv_diag_mem_Ioo hs₁ hν₁ hs₂ hν₂
  have hsqrt_ne : ∀ i : Fin n, Real.sqrt (w i) ≠ 0 := fun i ↦ (Real.sqrt_pos.mpr (hw i).1).ne'
  have hInvMul : WSqrtInv * WSqrt = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext i
    exact inv_mul_cancel₀ (hsqrt_ne i)
  have hMulInv : WSqrt * WSqrtInv = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext i
    exact mul_inv_cancel₀ (hsqrt_ne i)
  have hUnitInv : IsUnit WSqrtInv := ⟨⟨WSqrtInv, WSqrt, hInvMul, hMulInv⟩, rfl⟩
  have hW_eq : lambdaOneDiag s₁ ν₁ s₂ ν₂ * (precondDiagD s₁ ν₁ s₂ ν₂)⁻¹ = Matrix.diagonal w := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [w]
    · rw [lambdaOne_mul_precondDiagD_inv_apply_of_ne hs₁ hν₁ hs₂ hν₂ hij,
        Matrix.diagonal_apply_ne _ hij]
  have hInvW : WSqrtInv * Matrix.diagonal w = WSqrt := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i
    have hwi : 0 ≤ w i := (hw i).1.le
    calc (Real.sqrt (w i))⁻¹ * w i
        = (Real.sqrt (w i))⁻¹ * (Real.sqrt (w i) * Real.sqrt (w i)) := by
          rw [Real.mul_self_sqrt hwi]
      _ = Real.sqrt (w i) := inv_mul_cancel_left₀ (hsqrt_ne i) _
  have hSim : WSqrtInv * B₁₁ * WSqrtInv⁻¹ = symmPrecondBlock11 Mperp s₁ ν₁ s₂ ν₂ := by
    rw [Matrix.inv_eq_right_inv hInvMul, symmPrecondBlock11_def]
    change WSqrtInv * (1 + _ * (Mperpᵀ * Mperp - 1)) * WSqrt =
      1 + WSqrt * (Mperpᵀ * Mperp - 1) * WSqrt
    rw [hW_eq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hInvMul,
      ← Matrix.mul_assoc WSqrtInv (Matrix.diagonal w), hInvW]
  have hSpecB₁₁ : spectrum ℝ B₁₁ = spectrum ℝ (symmPrecondBlock11 Mperp s₁ ν₁ s₂ ν₂) := by
    rw [← hSim, spectrum_conj_of_isUnit B₁₁ hUnitInv]
  rw [← hSpecB₁₁, precondKKT_eq_fromBlocks Mperp hs₁ hν₁ hs₂ hν₂]
  ext μ
  simp only [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def,
    Matrix.charpoly_fromBlocks_zero₁₂, Matrix.charpoly_one, Fintype.card_fin,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_one, mul_eq_zero, pow_eq_zero_iff (NeZero.ne n), sub_eq_zero,
    Set.mem_insert_iff]
  exact or_comm

/-- Characteristic polynomial factorization of `symmLimitBlock11`:
`(symmLimitBlock11 Mperp βStar).charpoly = (activeGramMatrix Mperp βStar).charpoly *
(Polynomial.X - 1) ^ (n - (activeVarSet βStar).card)`. -/
theorem charpoly_symmLimitBlock11 (Mperp : Matrix obs (Fin n) ℝ) (βStar : Fin n → ℝ) :
    (symmLimitBlock11 Mperp βStar).charpoly =
      (activeGramMatrix Mperp βStar).charpoly *
        (Polynomial.X - 1) ^ (n - (activeVarSet βStar).card) := by
  let e : {i : Fin n // i ∈ activeVarSet βStar} ⊕ {i : Fin n // i ∉ activeVarSet βStar} ≃ Fin n :=
    Equiv.sumCompl (· ∈ activeVarSet βStar)
  have hreind : Matrix.reindex e.symm e.symm (symmLimitBlock11 Mperp βStar) =
      Matrix.fromBlocks (activeGramMatrix Mperp βStar) 0 0
        (1 : Matrix {i : Fin n // i ∉ activeVarSet βStar}
          {i : Fin n // i ∉ activeVarSet βStar} ℝ) := by
    ext (j | j) (k | k)
    · change symmLimitBlock11 Mperp βStar j.1 k.1 = activeGramMatrix Mperp βStar j k
      rw [symmLimitBlock11_def, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
        activeIndVec_of_mem_activeVarSet j.2, activeIndVec_of_mem_activeVarSet k.2,
        Matrix.sub_apply, activeGramMatrix_apply]; ring
    · change symmLimitBlock11 Mperp βStar j.1 k.1 = 0
      rw [symmLimitBlock11_def, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
        activeIndVec_of_mem_zeroVarSet (notMem_activeVarSet_iff.1 k.2),
        Matrix.one_apply_ne (show j.1 ≠ k.1 from fun h ↦ k.2 (h ▸ j.2))]; ring
    · change symmLimitBlock11 Mperp βStar j.1 k.1 = 0
      rw [symmLimitBlock11_def, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
        activeIndVec_of_mem_zeroVarSet (notMem_activeVarSet_iff.1 j.2),
        Matrix.one_apply_ne (show j.1 ≠ k.1 from fun h ↦ j.2 (h ▸ k.2))]; ring
    · change symmLimitBlock11 Mperp βStar j.1 k.1 =
        (1 : Matrix {i : Fin n // i ∉ activeVarSet βStar}
          {i : Fin n // i ∉ activeVarSet βStar} ℝ) j k
      rw [symmLimitBlock11_def, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
        activeIndVec_of_mem_zeroVarSet (notMem_activeVarSet_iff.1 j.2), zero_mul, zero_mul,
        add_zero]
      simp [Matrix.one_apply, Subtype.ext_iff]
  have hcard : Fintype.card {i : Fin n // i ∉ activeVarSet βStar} =
      n - (activeVarSet βStar).card := by
    have hsum := Fintype.card_congr e
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin] at hsum; omega
  rw [← Matrix.charpoly_reindex e.symm (symmLimitBlock11 Mperp βStar), hreind,
    Matrix.charpoly_fromBlocks_zero₁₂, Matrix.charpoly_one, hcard]

/-- Adjoining $1$ to `spectrum ℝ (symmLimitBlock11 Mperp βStar)` yields
`insert 1 (spectrum ℝ (activeGramMatrix Mperp βStar))`. -/
theorem insert_spectrum_symmLimitBlock11_eq_insert_activeGramMatrix
    (Mperp : Matrix obs (Fin n) ℝ) (βStar : Fin n → ℝ) :
    insert (1 : ℝ) (spectrum ℝ (symmLimitBlock11 Mperp βStar)) =
      insert (1 : ℝ) (spectrum ℝ (activeGramMatrix Mperp βStar)) := by
  ext μ
  simp only [Set.mem_insert_iff, Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def,
    charpoly_symmLimitBlock11, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_one, mul_eq_zero]
  by_cases hexp : n - (activeVarSet βStar).card = 0
  · simp [hexp]
  · rw [pow_eq_zero_iff hexp, sub_eq_zero]; tauto

/-- In positive dimension (`[NeZero n]`), `insert 1 (spectrum ℝ (symmLimitBlock11 Mperp βStar))`
coincides with `spectrum ℝ (limitPrecondMatrix Mperp βStar)`. -/
theorem insert_spectrum_symmLimitBlock11_eq_limitPrecondMatrix [NeZero n]
    (Mperp : Matrix obs (Fin n) ℝ) (βStar : Fin n → ℝ) :
    insert (1 : ℝ) (spectrum ℝ (symmLimitBlock11 Mperp βStar)) =
      spectrum ℝ (limitPrecondMatrix Mperp βStar) := by
  rw [insert_spectrum_symmLimitBlock11_eq_insert_activeGramMatrix,
    spectrum_limitPrecondMatrix_eq, Set.singleton_union]

end Block11

private lemma isGreatest_insert {S : Set ℝ} {m : ℝ} (hm : IsGreatest S m) (a : ℝ) :
    IsGreatest (insert a S) (max a m) :=
  ⟨by rcases max_choice a m with h | h <;> rw [h]
      · exact Set.mem_insert a S
      · exact Set.mem_insert_of_mem a hm.1,
   fun x hx ↦ (Set.mem_insert_iff.mp hx).elim (fun h ↦ h ▸ le_max_left a m)
     fun h ↦ (hm.2 h).trans (le_max_right a m)⟩

private lemma isLeast_insert {S : Set ℝ} {m : ℝ} (hm : IsLeast S m) (a : ℝ) :
    IsLeast (insert a S) (min a m) :=
  ⟨by rcases min_choice a m with h | h <;> rw [h]
      · exact Set.mem_insert a S
      · exact Set.mem_insert_of_mem a hm.1,
   fun x hx ↦ (Set.mem_insert_iff.mp hx).elim (fun h ↦ h ▸ min_le_left a m)
     fun h ↦ (min_le_right a m).trans (hm.2 h)⟩

private lemma csSup_insert_spectrum_eq_max_eigenvalues₀ {n : ℕ} [NeZero n]
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsHermitian) :
    sSup (insert (1 : ℝ) (spectrum ℝ B)) = max 1 (hB.eigenvalues₀ ⟨0, Fintype.card_pos⟩) :=
  (isGreatest_insert (isGreatest_spectrum_of_isHermitian hB) 1).csSup_eq

private lemma csInf_insert_spectrum_eq_min_eigenvalues₀ {n : ℕ} [NeZero n]
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsHermitian) :
    sInf (insert (1 : ℝ) (spectrum ℝ B)) =
      min 1 (hB.eigenvalues₀ ⟨Fintype.card (Fin n) - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩) :=
  (isLeast_insert (isLeast_spectrum_of_isHermitian hB) 1).csInf_eq

private lemma abs_max_sub_max_le (c a b : ℝ) : |max c a - max c b| ≤ |a - b| := by
  obtain ⟨h1, h2⟩ := abs_le.mp (le_rfl : |a - b| ≤ |a - b|)
  rw [max_def, max_def]; split_ifs <;> rw [abs_le] <;> constructor <;> linarith [abs_nonneg (a - b)]

private lemma abs_min_sub_min_le (c a b : ℝ) : |min c a - min c b| ≤ |a - b| := by
  obtain ⟨h1, h2⟩ := abs_le.mp (le_rfl : |a - b| ≤ |a - b|)
  rw [min_def, min_def]; split_ifs <;> rw [abs_le] <;> constructor <;> linarith [abs_nonneg (a - b)]

/-- Under full column rank of `activeSubmatrix Mperp (activeVarSet βStar)` in positive dimension,
the minimum eigenvalue `sInf (spectrum ℝ (limitPrecondMatrix Mperp βStar))` is strictly positive
and belongs to `spectrum ℝ (limitPrecondMatrix Mperp βStar)`. -/
theorem csInf_spectrum_limitPrecondMatrix_pos {obs : Type*} [Fintype obs] {n : ℕ} [NeZero n]
    {Mperp : Matrix obs (Fin n) ℝ} {βStar : Fin n → ℝ}
    (hRank : Function.Injective (activeSubmatrix Mperp (activeVarSet βStar)).mulVecLin) :
    0 < sInf (spectrum ℝ (limitPrecondMatrix Mperp βStar)) ∧
      sInf (spectrum ℝ (limitPrecondMatrix Mperp βStar)) ∈
        spectrum ℝ (limitPrecondMatrix Mperp βStar) := by
  have hLeast := isLeast_insert
    (isLeast_spectrum_of_isHermitian (isHermitian_symmLimitBlock11 Mperp βStar)) 1
  have hmem : sInf (spectrum ℝ (limitPrecondMatrix Mperp βStar)) ∈
      spectrum ℝ (limitPrecondMatrix Mperp βStar) := by
    rw [← insert_spectrum_symmLimitBlock11_eq_limitPrecondMatrix, hLeast.csInf_eq]; exact hLeast.1
  exact ⟨pos_of_mem_spectrum_limitPrecondMatrix hRank hmem, hmem⟩

/-- Closed-form spectral condition number of `limitPrecondMatrix` when `activeVarSet βStar` is
nonempty: $\kappa(L) = \max\{1, \lambda_\ell\} / \min\{1, \lambda_1\}$. -/
theorem spectralCondNumber_limitPrecondMatrix_of_nonempty {obs : Type*} [Fintype obs] {n : ℕ}
    [NeZero n] (Mperp : Matrix obs (Fin n) ℝ) {βStar : Fin n → ℝ}
    (hAct : (activeVarSet βStar).Nonempty) :
    sSup (spectrum ℝ (limitPrecondMatrix Mperp βStar)) =
        max 1 (activeGramMaxEig Mperp βStar) ∧
      sInf (spectrum ℝ (limitPrecondMatrix Mperp βStar)) =
        min 1 (activeGramMinEig Mperp βStar) ∧
      spectralCondNumber (limitPrecondMatrix Mperp βStar) =
        max 1 (activeGramMaxEig Mperp βStar) / min 1 (activeGramMinEig Mperp βStar) := by
  let : Nonempty {j : Fin n // j ∈ activeVarSet βStar} := hAct.to_subtype
  have hQ := isHermitian_activeGramMatrix Mperp βStar
  have hGreatQ := isGreatest_spectrum_of_isHermitian hQ
  have hLeastQ := isLeast_spectrum_of_isHermitian hQ
  have hSup : sSup (spectrum ℝ (limitPrecondMatrix Mperp βStar)) =
      max 1 (activeGramMaxEig Mperp βStar) := by
    rw [spectrum_limitPrecondMatrix_eq, Set.singleton_union,
      (isGreatest_insert hGreatQ 1).csSup_eq, activeGramMaxEig_def, hGreatQ.csSup_eq]
  have hInf : sInf (spectrum ℝ (limitPrecondMatrix Mperp βStar)) =
      min 1 (activeGramMinEig Mperp βStar) := by
    rw [spectrum_limitPrecondMatrix_eq, Set.singleton_union,
      (isLeast_insert hLeastQ 1).csInf_eq, activeGramMinEig_def, hLeastQ.csInf_eq]
  exact ⟨hSup, hInf, by rw [spectralCondNumber_def, hSup, hInf]⟩

/-- When `activeVarSet βStar = ∅`, `spectrum ℝ (limitPrecondMatrix Mperp βStar) = {1}` and
`spectralCondNumber (limitPrecondMatrix Mperp βStar) = 1`. -/
theorem spectralCondNumber_limitPrecondMatrix_of_empty {obs : Type*} [Fintype obs] {n : ℕ}
    [NeZero n] (Mperp : Matrix obs (Fin n) ℝ) {βStar : Fin n → ℝ}
    (hEmp : activeVarSet βStar = ∅) :
    spectrum ℝ (limitPrecondMatrix Mperp βStar) = {1} ∧
      spectralCondNumber (limitPrecondMatrix Mperp βStar) = 1 := by
  have : IsEmpty {j : Fin n // j ∈ activeVarSet βStar} :=
    ⟨fun ⟨j, hj⟩ ↦ Finset.notMem_empty j (hEmp ▸ hj)⟩
  have hSpecQ : spectrum ℝ (activeGramMatrix Mperp βStar) = ∅ :=
    spectrum.of_subsingleton (activeGramMatrix Mperp βStar)
  have hSpecL : spectrum ℝ (limitPrecondMatrix Mperp βStar) = {1} := by
    rw [spectrum_limitPrecondMatrix_eq, hSpecQ, Set.union_empty]
  exact ⟨hSpecL, by rw [spectralCondNumber_def, hSpecL, csSup_singleton, csInf_singleton, div_one]⟩

/-- Uniform $O(\sqrt{\mu})$ entrywise and extreme-eigenvalue perturbation bounds between
`symmPrecondBlock11` / `precondKKTMatrix` and `symmLimitBlock11` / `limitPrecondMatrix` along
central-path iterates. -/
theorem centralPath_symmPrecondBlock11_spectrum_error_bounds {obs : Type*} [Fintype obs]
    {n : ℕ} [NeZero n] {Mperp : Matrix obs (Fin n) ℝ} {b : obs → ℝ} {lam C γ : ℝ}
    (hlam : 0 < lam) (hC : 0 < C) (hγ : γ ∈ Set.Ioo 0 1)
    {βStar zStar s₁Star s₂Star y₁Star y₂Star ν₁Star ν₂Star : Fin n → ℝ}
    (hKKT : IsKKTSolution Mperp b lam βStar zStar s₁Star s₂Star y₁Star y₂Star ν₁Star ν₂Star)
    (hSCS : HoldsSCS s₁Star s₂Star ν₁Star ν₂Star)
    (hRank : Function.Injective (activeSubmatrix Mperp (activeVarSet βStar)).mulVecLin) :
    ∃ (μBar K_eig : ℝ), 0 < μBar ∧ 0 < K_eig ∧
      ∀ (β z s₁ s₂ y₁ y₂ ν₁ ν₂ : Fin n → ℝ),
        SatisfiesCentrality Mperp b lam C γ β z s₁ s₂ y₁ y₂ ν₁ ν₂ →
        dualityMeasure s₁ s₂ ν₁ ν₂ ≤ μBar →
        let μ := dualityMeasure s₁ s₂ ν₁ ν₂
        (∀ i j : Fin n,
          |symmPrecondBlock11 Mperp s₁ ν₁ s₂ ν₂ i j -
              symmLimitBlock11 Mperp βStar i j| ≤ K_eig * Real.sqrt μ) ∧
        |sSup (spectrum ℝ (precondKKTMatrix Mperp s₁ ν₁ s₂ ν₂)) -
            sSup (spectrum ℝ (limitPrecondMatrix Mperp βStar))| ≤ K_eig * Real.sqrt μ ∧
        |sInf (spectrum ℝ (precondKKTMatrix Mperp s₁ ν₁ s₂ ν₂)) -
            sInf (spectrum ℝ (limitPrecondMatrix Mperp βStar))| ≤ K_eig * Real.sqrt μ := by
  obtain ⟨μBar, K_diag, hμBar, hK_diag, hErr⟩ :=
    centralPath_precondDiag_error_bounds hlam hC hγ hKKT hSCS hRank
  let G : Matrix (Fin n) (Fin n) ℝ := Mperpᵀ * Mperp - 1
  let G_max : ℝ := (∑ i : Fin n, ∑ j : Fin n, |G i j|) + 1
  have hG_pos : 0 < G_max := add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) zero_lt_one
  have hG_bound : ∀ i j : Fin n, |G i j| ≤ G_max := fun i j ↦ by
    have h1 : |G i j| ≤ ∑ j' : Fin n, |G i j'| :=
      Finset.single_le_sum (fun j' _ ↦ abs_nonneg (G i j')) (Finset.mem_univ j)
    have h2 : (∑ j' : Fin n, |G i j'|) ≤ ∑ i' : Fin n, ∑ j' : Fin n, |G i' j'| :=
      Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ abs_nonneg (G i' j'))
        (Finset.mem_univ i)
    simp only [G_max]; linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hn_ge1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (NeZero.pos n)
  let K_blk : ℝ := 2 * K_diag * G_max
  let K_eig : ℝ := (n : ℝ) * K_blk
  refine ⟨μBar, K_eig, hμBar, by positivity, ?_⟩
  intro β z s₁ s₂ y₁ y₂ ν₁ ν₂ hCent hμ_le
  dsimp only
  set μ : ℝ := dualityMeasure s₁ s₂ ν₁ ν₂
  have hp := ((satisfiesCentrality_def _ _ _ _ _ _ _ _ _ _ _ _ _).1 hCent).2.2.2.1
  have hs₁ : ∀ k, 0 < s₁ k := fun k ↦ (hp k).1
  have hs₂ : ∀ k, 0 < s₂ k := fun k ↦ (hp k).2.1
  have hν₁ : ∀ k, 0 < ν₁ k := fun k ↦ (hp k).2.2.1
  have hν₂ : ∀ k, 0 < ν₂ k := fun k ↦ (hp k).2.2.2
  let d : Fin n → ℝ := fun k ↦
    Real.sqrt ((lambdaOneDiag s₁ ν₁ s₂ ν₂ * (precondDiagD s₁ ν₁ s₂ ν₂)⁻¹) k k)
  let a : Fin n → ℝ := activeIndVec βStar
  have hd_le1 : ∀ k : Fin n, |d k| ≤ 1 := fun k ↦ by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_one.mpr (lambdaOne_mul_precondDiagD_inv_diag_mem_Ioo hs₁ hν₁ hs₂ hν₂ k).2.le
  have ha_le1 : ∀ k : Fin n, |a k| ≤ 1 := fun k ↦ by
    simp only [a, activeIndVec_apply]; split_ifs <;> norm_num
  have hentry_blk : ∀ i j : Fin n,
      ‖symmPrecondBlock11 Mperp s₁ ν₁ s₂ ν₂ i j - symmLimitBlock11 Mperp βStar i j‖ ≤
        K_blk * Real.sqrt μ := fun i j ↦ by
    rw [Real.norm_eq_abs]
    have hdiff : symmPrecondBlock11 Mperp s₁ ν₁ s₂ ν₂ i j - symmLimitBlock11 Mperp βStar i j =
        ((d i - a i) * d j + a i * (d j - a j)) * G i j := by
      rw [symmPrecondBlock11_def, symmLimitBlock11_def]
      simp only [Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
      dsimp only [d, a, G]; ring
    rw [hdiff, abs_mul]
    have hdi := (hErr β z s₁ s₂ y₁ y₂ ν₁ ν₂ hCent hμ_le i).2.2
    have hdj := (hErr β z s₁ s₂ y₁ y₂ ν₁ ν₂ hCent hμ_le j).2.2
    have hsum : |(d i - a i) * d j + a i * (d j - a j)| ≤ 2 * K_diag * Real.sqrt μ := calc
      |(d i - a i) * d j + a i * (d j - a j)|
          ≤ |d i - a i| * |d j| + |a i| * |d j - a j| := by
            simpa only [abs_mul] using abs_add_le ((d i - a i) * d j) (a i * (d j - a j))
        _ ≤ (K_diag * Real.sqrt μ) * 1 + 1 * (K_diag * Real.sqrt μ) :=
          add_le_add (mul_le_mul hdi (hd_le1 j) (abs_nonneg _) (by positivity))
            (mul_le_mul (ha_le1 i) hdj (abs_nonneg _) zero_le_one)
        _ = 2 * K_diag * Real.sqrt μ := by ring
    calc |(d i - a i) * d j + a i * (d j - a j)| * |G i j|
        ≤ (2 * K_diag * Real.sqrt μ) * G_max :=
          mul_le_mul hsum (hG_bound i j) (abs_nonneg _) (by positivity)
      _ = K_blk * Real.sqrt μ := by simp only [K_blk]; ring
  have hentry : ∀ i j : Fin n,
      |symmPrecondBlock11 Mperp s₁ ν₁ s₂ ν₂ i j - symmLimitBlock11 Mperp βStar i j| ≤
        K_eig * Real.sqrt μ := fun i j ↦ by
    have hb := Real.norm_eq_abs _ ▸ hentry_blk i j
    refine hb.trans ?_
    calc K_blk * Real.sqrt μ = 1 * (K_blk * Real.sqrt μ) := (one_mul _).symm
      _ ≤ (n : ℝ) * (K_blk * Real.sqrt μ) := mul_le_mul_of_nonneg_right hn_ge1 (by positivity)
      _ = K_eig * Real.sqrt μ := (mul_assoc _ _ _).symm
  have hS := isHermitian_symmPrecondBlock11 Mperp s₁ ν₁ s₂ ν₂
  have hL := isHermitian_symmLimitBlock11 Mperp βStar
  have hweyl := fun k ↦ hS.abs_eigenvalues₀_sub_le_of_entry_le hL hentry_blk k
  simp only [Fintype.card_fin] at hweyl
  have hSup : |sSup (spectrum ℝ (precondKKTMatrix Mperp s₁ ν₁ s₂ ν₂)) -
      sSup (spectrum ℝ (limitPrecondMatrix Mperp βStar))| ≤ K_eig * Real.sqrt μ := by
    rw [spectrum_precondKKTMatrix_eq_insert_symmPrecondBlock11 Mperp hs₁ hν₁ hs₂ hν₂,
      ← insert_spectrum_symmLimitBlock11_eq_limitPrecondMatrix,
      csSup_insert_spectrum_eq_max_eigenvalues₀ hS, csSup_insert_spectrum_eq_max_eigenvalues₀ hL]
    exact (abs_max_sub_max_le 1 _ _).trans
      (by simpa only [K_eig, mul_assoc] using hweyl ⟨0, Fintype.card_pos⟩)
  have hInf : |sInf (spectrum ℝ (precondKKTMatrix Mperp s₁ ν₁ s₂ ν₂)) -
      sInf (spectrum ℝ (limitPrecondMatrix Mperp βStar))| ≤ K_eig * Real.sqrt μ := by
    rw [spectrum_precondKKTMatrix_eq_insert_symmPrecondBlock11 Mperp hs₁ hν₁ hs₂ hν₂,
      ← insert_spectrum_symmLimitBlock11_eq_limitPrecondMatrix,
      csInf_insert_spectrum_eq_min_eigenvalues₀ hS, csInf_insert_spectrum_eq_min_eigenvalues₀ hL]
    have hwMin := hweyl ⟨Fintype.card (Fin n) - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩
    exact (abs_min_sub_min_le 1 _ _).trans (by simpa only [K_eig, mul_assoc] using hwMin)
  exact ⟨hentry, hSup, hInf⟩

private lemma tendsto_of_eventually_abs_sub_le_sqrt {ι : Type*} {F : Filter ι}
    {f μ : ι → ℝ} {L K : ℝ} (hμ : Filter.Tendsto μ F (𝓝 0))
    (hbd : ∀ᶠ t in F, |f t - L| ≤ K * Real.sqrt (μ t)) :
    Filter.Tendsto f F (𝓝 L) := by
  have hsqrt : Filter.Tendsto (fun t ↦ Real.sqrt (μ t)) F (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hμ
  have hzero : Filter.Tendsto (fun t ↦ |f t - L|) F (𝓝 0) :=
    squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) hbd
      (by simpa only [mul_zero] using hsqrt.const_mul K)
  simpa only [zero_add, sub_add_cancel] using
    (tendsto_zero_iff_norm_tendsto_zero.2 hzero).add_const L

section CentralPathConvergence
variable {ι obs : Type*} [Fintype obs] {n : ℕ} [NeZero n] {F : Filter ι}
  {Mperp : Matrix obs (Fin n) ℝ} {b : obs → ℝ} {lam C γ : ℝ}
  {βStar zStar s₁Star s₂Star y₁Star y₂Star ν₁Star ν₂Star : Fin n → ℝ}
  {β z s₁ s₂ y₁ y₂ ν₁ ν₂ : ι → Fin n → ℝ}

/-- Along any filter `F` of central-path iterates with `dualityMeasure → 0`, the maximum eigenvalue
`sSup (spectrum ℝ (precondKKTMatrix ...))` converges to
`sSup (spectrum ℝ (limitPrecondMatrix Mperp βStar))`. -/
theorem tendsto_sSup_spectrum_precondKKTMatrix (hlam : 0 < lam) (hC : 0 < C) (hγ : γ ∈ Set.Ioo 0 1)
    (hKKT : IsKKTSolution Mperp b lam βStar zStar s₁Star s₂Star y₁Star y₂Star ν₁Star ν₂Star)
    (hSCS : HoldsSCS s₁Star s₂Star ν₁Star ν₂Star)
    (hRank : Function.Injective (activeSubmatrix Mperp (activeVarSet βStar)).mulVecLin)
    (hCent : ∀ᶠ t in F,
      SatisfiesCentrality Mperp b lam C γ (β t) (z t) (s₁ t) (s₂ t) (y₁ t) (y₂ t) (ν₁ t) (ν₂ t))
    (hμ : Filter.Tendsto (fun t ↦ dualityMeasure (s₁ t) (s₂ t) (ν₁ t) (ν₂ t)) F (𝓝 0)) :
    Filter.Tendsto
      (fun t ↦ sSup (spectrum ℝ (precondKKTMatrix Mperp (s₁ t) (ν₁ t) (s₂ t) (ν₂ t))))
      F (𝓝 (sSup (spectrum ℝ (limitPrecondMatrix Mperp βStar)))) := by
  obtain ⟨μBar, _, hμBar, -, hErr⟩ :=
    centralPath_symmPrecondBlock11_spectrum_error_bounds hlam hC hγ hKKT hSCS hRank
  have hμ_ev : ∀ᶠ t in F, dualityMeasure (s₁ t) (s₂ t) (ν₁ t) (ν₂ t) ≤ μBar :=
    (hμ.eventually (gt_mem_nhds hμBar)).mono fun _ ht ↦ ht.le
  exact tendsto_of_eventually_abs_sub_le_sqrt hμ ((hCent.and hμ_ev).mono fun t ⟨hc, hm⟩ ↦
    (hErr (β t) (z t) (s₁ t) (s₂ t) (y₁ t) (y₂ t) (ν₁ t) (ν₂ t) hc hm).2.1)

/-- Along any filter `F` of central-path iterates with `dualityMeasure → 0`, the minimum eigenvalue
`sInf (spectrum ℝ (precondKKTMatrix ...))` converges to the strictly positive limit
`sInf (spectrum ℝ (limitPrecondMatrix Mperp βStar))`. -/
theorem tendsto_sInf_spectrum_precondKKTMatrix (hlam : 0 < lam) (hC : 0 < C) (hγ : γ ∈ Set.Ioo 0 1)
    (hKKT : IsKKTSolution Mperp b lam βStar zStar s₁Star s₂Star y₁Star y₂Star ν₁Star ν₂Star)
    (hSCS : HoldsSCS s₁Star s₂Star ν₁Star ν₂Star)
    (hRank : Function.Injective (activeSubmatrix Mperp (activeVarSet βStar)).mulVecLin)
    (hCent : ∀ᶠ t in F,
      SatisfiesCentrality Mperp b lam C γ (β t) (z t) (s₁ t) (s₂ t) (y₁ t) (y₂ t) (ν₁ t) (ν₂ t))
    (hμ : Filter.Tendsto (fun t ↦ dualityMeasure (s₁ t) (s₂ t) (ν₁ t) (ν₂ t)) F (𝓝 0)) :
    Filter.Tendsto
      (fun t ↦ sInf (spectrum ℝ (precondKKTMatrix Mperp (s₁ t) (ν₁ t) (s₂ t) (ν₂ t))))
      F (𝓝 (sInf (spectrum ℝ (limitPrecondMatrix Mperp βStar)))) ∧
    0 < sInf (spectrum ℝ (limitPrecondMatrix Mperp βStar)) := by
  obtain ⟨μBar, _, hμBar, -, hErr⟩ :=
    centralPath_symmPrecondBlock11_spectrum_error_bounds hlam hC hγ hKKT hSCS hRank
  have hμ_ev : ∀ᶠ t in F, dualityMeasure (s₁ t) (s₂ t) (ν₁ t) (ν₂ t) ≤ μBar :=
    (hμ.eventually (gt_mem_nhds hμBar)).mono fun _ ht ↦ ht.le
  exact ⟨tendsto_of_eventually_abs_sub_le_sqrt hμ ((hCent.and hμ_ev).mono fun t ⟨hc, hm⟩ ↦
    (hErr (β t) (z t) (s₁ t) (s₂ t) (y₁ t) (y₂ t) (ν₁ t) (ν₂ t) hc hm).2.2),
    (csInf_spectrum_limitPrecondMatrix_pos hRank).1⟩

/-- Asymptotic convergence of the preconditioned spectral condition number
$\kappa_\mu = \kappa(P^{-1} K)$ as $\mu \to 0$ along any filter `F` of central-path iterates:
(1) unconditionally to `spectralCondNumber (limitPrecondMatrix Mperp βStar)`;
(2) when `(activeVarSet βStar).Nonempty`, to $\max\{1, \lambda_\ell\} / \min\{1, \lambda_1\}$; and
(3) when `activeVarSet βStar = ∅`, to $1$. -/
theorem tendsto_spectralCondNumber_precondKKT (hlam : 0 < lam) (hC : 0 < C) (hγ : γ ∈ Set.Ioo 0 1)
    (hKKT : IsKKTSolution Mperp b lam βStar zStar s₁Star s₂Star y₁Star y₂Star ν₁Star ν₂Star)
    (hSCS : HoldsSCS s₁Star s₂Star ν₁Star ν₂Star)
    (hRank : Function.Injective (activeSubmatrix Mperp (activeVarSet βStar)).mulVecLin)
    (hCent : ∀ᶠ t in F,
      SatisfiesCentrality Mperp b lam C γ (β t) (z t) (s₁ t) (s₂ t) (y₁ t) (y₂ t) (ν₁ t) (ν₂ t))
    (hμ : Filter.Tendsto (fun t ↦ dualityMeasure (s₁ t) (s₂ t) (ν₁ t) (ν₂ t)) F (𝓝 0)) :
    Filter.Tendsto
        (fun t ↦ spectralCondNumber (precondKKTMatrix Mperp (s₁ t) (ν₁ t) (s₂ t) (ν₂ t)))
        F (𝓝 (spectralCondNumber (limitPrecondMatrix Mperp βStar))) ∧
      ((activeVarSet βStar).Nonempty →
        Filter.Tendsto
          (fun t ↦ spectralCondNumber (precondKKTMatrix Mperp (s₁ t) (ν₁ t) (s₂ t) (ν₂ t)))
          F (𝓝 (max 1 (activeGramMaxEig Mperp βStar) / min 1 (activeGramMinEig Mperp βStar)))) ∧
      (activeVarSet βStar = ∅ →
        Filter.Tendsto
          (fun t ↦ spectralCondNumber (precondKKTMatrix Mperp (s₁ t) (ν₁ t) (s₂ t) (ν₂ t)))
          F (𝓝 1)) := by
  have hSup := tendsto_sSup_spectrum_precondKKTMatrix hlam hC hγ hKKT hSCS hRank hCent hμ
  obtain ⟨hInf, hInf_pos⟩ :=
    tendsto_sInf_spectrum_precondKKTMatrix hlam hC hγ hKKT hSCS hRank hCent hμ
  have hLim : Filter.Tendsto
      (fun t ↦ spectralCondNumber (precondKKTMatrix Mperp (s₁ t) (ν₁ t) (s₂ t) (ν₂ t)))
      F (𝓝 (spectralCondNumber (limitPrecondMatrix Mperp βStar))) := by
    simp only [spectralCondNumber_def]; exact hSup.div hInf hInf_pos.ne'
  exact ⟨hLim, fun hAct ↦ (spectralCondNumber_limitPrecondMatrix_of_nonempty Mperp hAct).2.2 ▸ hLim,
    fun hEmp ↦ (spectralCondNumber_limitPrecondMatrix_of_empty Mperp hEmp).2 ▸ hLim⟩

/-- Nonempty-active-set specialization of `tendsto_spectralCondNumber_precondKKT`:
$\lim_{\mu \to 0} \kappa(P^{-1} K) = \max\{1, \lambda_\ell\} / \min\{1, \lambda_1\}$. -/
theorem tendsto_spectralCondNumber_precondKKT_of_nonempty
    (hlam : 0 < lam) (hC : 0 < C) (hγ : γ ∈ Set.Ioo 0 1)
    (hKKT : IsKKTSolution Mperp b lam βStar zStar s₁Star s₂Star y₁Star y₂Star ν₁Star ν₂Star)
    (hSCS : HoldsSCS s₁Star s₂Star ν₁Star ν₂Star)
    (hRank : Function.Injective (activeSubmatrix Mperp (activeVarSet βStar)).mulVecLin)
    (hAct : (activeVarSet βStar).Nonempty)
    (hCent : ∀ᶠ t in F,
      SatisfiesCentrality Mperp b lam C γ (β t) (z t) (s₁ t) (s₂ t) (y₁ t) (y₂ t) (ν₁ t) (ν₂ t))
    (hμ : Filter.Tendsto (fun t ↦ dualityMeasure (s₁ t) (s₂ t) (ν₁ t) (ν₂ t)) F (𝓝 0)) :
    Filter.Tendsto
      (fun t ↦ spectralCondNumber (precondKKTMatrix Mperp (s₁ t) (ν₁ t) (s₂ t) (ν₂ t)))
      F (𝓝 (max 1 (activeGramMaxEig Mperp βStar) / min 1 (activeGramMinEig Mperp βStar))) :=
  (tendsto_spectralCondNumber_precondKKT hlam hC hγ hKKT hSCS hRank hCent hμ).2.1 hAct

/-- Empty-active-set specialization of `tendsto_spectralCondNumber_precondKKT`: when
$\beta^\star = 0$ (`activeVarSet βStar = ∅`), $\lim_{\mu \to 0} \kappa(P^{-1} K) = 1$. -/
theorem tendsto_spectralCondNumber_precondKKT_of_empty
    (hlam : 0 < lam) (hC : 0 < C) (hγ : γ ∈ Set.Ioo 0 1)
    (hKKT : IsKKTSolution Mperp b lam βStar zStar s₁Star s₂Star y₁Star y₂Star ν₁Star ν₂Star)
    (hSCS : HoldsSCS s₁Star s₂Star ν₁Star ν₂Star)
    (hRank : Function.Injective (activeSubmatrix Mperp (activeVarSet βStar)).mulVecLin)
    (hEmp : activeVarSet βStar = ∅)
    (hCent : ∀ᶠ t in F,
      SatisfiesCentrality Mperp b lam C γ (β t) (z t) (s₁ t) (s₂ t) (y₁ t) (y₂ t) (ν₁ t) (ν₂ t))
    (hμ : Filter.Tendsto (fun t ↦ dualityMeasure (s₁ t) (s₂ t) (ν₁ t) (ν₂ t)) F (𝓝 0)) :
    Filter.Tendsto
      (fun t ↦ spectralCondNumber (precondKKTMatrix Mperp (s₁ t) (ν₁ t) (s₂ t) (ν₂ t)))
      F (𝓝 1) :=
  (tendsto_spectralCondNumber_precondKKT hlam hC hγ hKKT hSCS hRank hCent hμ).2.2 hEmp

/-- Uniform condition-number boundedness on the central-path neighborhood: under strict
complementarity and full column rank of `activeSubmatrix`, there exist $\bar{\mu} > 0$ and
$K_{\max} \ge 1$ such that $1 \le \kappa(P^{-1} K) \le K_{\max}$ for every central-path iterate with
$\mu \le \bar{\mu}$. -/
theorem exists_spectralCondNumber_precondKKT_bound
    (hlam : 0 < lam) (hC : 0 < C) (hγ : γ ∈ Set.Ioo 0 1)
    (hKKT : IsKKTSolution Mperp b lam βStar zStar s₁Star s₂Star y₁Star y₂Star ν₁Star ν₂Star)
    (hSCS : HoldsSCS s₁Star s₂Star ν₁Star ν₂Star)
    (hRank : Function.Injective (activeSubmatrix Mperp (activeVarSet βStar)).mulVecLin) :
    ∃ (μBar KMax : ℝ), 0 < μBar ∧ 1 ≤ KMax ∧
      ∀ (β₀ z₀ s₁₀ s₂₀ y₁₀ y₂₀ ν₁₀ ν₂₀ : Fin n → ℝ),
        SatisfiesCentrality Mperp b lam C γ β₀ z₀ s₁₀ s₂₀ y₁₀ y₂₀ ν₁₀ ν₂₀ →
        dualityMeasure s₁₀ s₂₀ ν₁₀ ν₂₀ ≤ μBar →
        1 ≤ spectralCondNumber (precondKKTMatrix Mperp s₁₀ ν₁₀ s₂₀ ν₂₀) ∧
          spectralCondNumber (precondKKTMatrix Mperp s₁₀ ν₁₀ s₂₀ ν₂₀) ≤ KMax := by
  obtain ⟨μBar₀, K_eig, hμBar₀, hK_eig, hErr⟩ :=
    centralPath_symmPrecondBlock11_spectrum_error_bounds hlam hC hγ hKKT hSCS hRank
  let L_min := sInf (spectrum ℝ (limitPrecondMatrix Mperp βStar))
  let L_max := sSup (spectrum ℝ (limitPrecondMatrix Mperp βStar))
  have hL_min_pos : 0 < L_min := (csInf_spectrum_limitPrecondMatrix_pos hRank).1
  have hL_max_ge1 : 1 ≤ L_max := by
    have hL := isHermitian_symmLimitBlock11 Mperp βStar
    change 1 ≤ sSup (spectrum ℝ (limitPrecondMatrix Mperp βStar))
    rw [← insert_spectrum_symmLimitBlock11_eq_limitPrecondMatrix,
      csSup_insert_spectrum_eq_max_eigenvalues₀ hL]
    exact le_max_left 1 _
  let μBar : ℝ := min μBar₀ ((L_min / (2 * K_eig)) ^ 2)
  let KMax : ℝ := max 1 ((L_max + L_min / 2) / (L_min / 2))
  refine ⟨μBar, KMax, lt_min hμBar₀ (sq_pos_of_pos (by positivity)), le_max_left 1 _, ?_⟩
  intro β₀ z₀ s₁₀ s₂₀ y₁₀ y₂₀ ν₁₀ ν₂₀ hCent hμ_le
  have hp := ((satisfiesCentrality_def _ _ _ _ _ _ _ _ _ _ _ _ _).1 hCent).2.2.2.1
  have h1_le := (spectralCondNumber_precondKKTMatrix_eq_l2CondNumber Mperp
    (fun k ↦ (hp k).1) (fun k ↦ (hp k).2.2.1) (fun k ↦ (hp k).2.1) (fun k ↦ (hp k).2.2.2)).2
  obtain ⟨-, hSup_err, hInf_err⟩ :=
    hErr β₀ z₀ s₁₀ s₂₀ y₁₀ y₂₀ ν₁₀ ν₂₀ hCent (hμ_le.trans (min_le_left _ _))
  have hsqrt_le : Real.sqrt (dualityMeasure s₁₀ s₂₀ ν₁₀ ν₂₀) ≤ L_min / (2 * K_eig) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ L_min / (2 * K_eig))]
    exact Real.sqrt_le_sqrt (hμ_le.trans (min_le_right _ _))
  have hKsqrt_le : K_eig * Real.sqrt (dualityMeasure s₁₀ s₂₀ ν₁₀ ν₂₀) ≤ L_min / 2 := by
    calc K_eig * Real.sqrt (dualityMeasure s₁₀ s₂₀ ν₁₀ ν₂₀)
        ≤ K_eig * (L_min / (2 * K_eig)) := mul_le_mul_of_nonneg_left hsqrt_le hK_eig.le
      _ = L_min / 2 := by field_simp [hK_eig.ne']
  have hSup_le : sSup (spectrum ℝ (precondKKTMatrix Mperp s₁₀ ν₁₀ s₂₀ ν₂₀)) ≤ L_max + L_min / 2 :=
    by linarith [(abs_le.mp hSup_err).2]
  have hInf_ge : L_min / 2 ≤ sInf (spectrum ℝ (precondKKTMatrix Mperp s₁₀ ν₁₀ s₂₀ ν₂₀)) :=
    by linarith [(abs_le.mp hInf_err).1]
  refine ⟨h1_le, ?_⟩
  rw [spectralCondNumber_def]
  exact (div_le_div₀ (by linarith) hSup_le (half_pos hL_min_pos) hInf_ge).trans (le_max_right 1 _)

/-! ### Part 3: Preconditioned Conjugate Gradient Chebyshev Bound and RIP Comparison -/

/-- Chebyshev energy-norm convergence bound for Conjugate Gradients applied to the symmetric
split-preconditioned condensed KKT system $S_\mu x = b_{\mathrm{rhs}}$
($S_\mu = P^{-1/2} K P^{-1/2}$), expressed in terms of the preconditioned spectral condition number
$\kappa_\mu = \kappa(P^{-1} K)$. -/
theorem precondCG_error_bound_precondKKT
    (Mperp : Matrix obs (Fin n) ℝ) {s₁₀ ν₁₀ s₂₀ ν₂₀ : Fin n → ℝ}
    (hs₁ : ∀ i, 0 < s₁₀ i) (hν₁ : ∀ i, 0 < ν₁₀ i) (hs₂ : ∀ i, 0 < s₂₀ i) (hν₂ : ∀ i, 0 < ν₂₀ i)
    (bRhs x₀ : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (k : ℕ) :
    let S_μ := symmPrecondKKT Mperp s₁₀ ν₁₀ s₂₀ ν₂₀
    let κ_μ := spectralCondNumber (precondKKTMatrix Mperp s₁₀ ν₁₀ s₂₀ ν₂₀)
    let xStar := S_μ⁻¹.toEuclideanLin bRhs
    S_μ.energyNorm (S_μ.cgIterate bRhs x₀ k - xStar) ≤
      2 * ((Real.sqrt κ_μ - 1) / (Real.sqrt κ_μ + 1)) ^ k *
        S_μ.energyNorm (x₀ - xStar) := by
  let : Nonempty (Fin n ⊕ Fin n) := ⟨Sum.inl ⟨0, NeZero.pos n⟩⟩
  have hPD := posDef_symmPrecondKKT Mperp hs₁ hν₁ hs₂ hν₂
  have hκ := (spectralCondNumber_precondKKTMatrix_eq_l2CondNumber Mperp hs₁ hν₁ hs₂ hν₂).1
  simpa only [← hκ] using Matrix.energyNorm_cgIterate_sub_le_l2CondNumber hPD bRhs x₀ k

/-- Uniform preconditioned Conjugate Gradient convergence rate across the central-path neighborhood:
under strict complementarity and full column rank of `activeSubmatrix`, there exist $\bar{\mu} > 0$
and $K_{\max} \ge 1$ such that for every central-path iterate with $\mu \le \bar{\mu}$, the
Chebyshev error factor is bounded uniformly by
$2 ((\sqrt{K_{\max}} - 1) / (\sqrt{K_{\max}} + 1))^k$. -/
theorem exists_precondCG_uniform_bound_centralPath
    (hlam : 0 < lam) (hC : 0 < C) (hγ : γ ∈ Set.Ioo 0 1)
    (hKKT : IsKKTSolution Mperp b lam βStar zStar s₁Star s₂Star y₁Star y₂Star ν₁Star ν₂Star)
    (hSCS : HoldsSCS s₁Star s₂Star ν₁Star ν₂Star)
    (hRank : Function.Injective (activeSubmatrix Mperp (activeVarSet βStar)).mulVecLin) :
    ∃ (μBar KMax : ℝ), 0 < μBar ∧ 1 ≤ KMax ∧
      ∀ (β₀ z₀ s₁₀ s₂₀ y₁₀ y₂₀ ν₁₀ ν₂₀ : Fin n → ℝ),
        SatisfiesCentrality Mperp b lam C γ β₀ z₀ s₁₀ s₂₀ y₁₀ y₂₀ ν₁₀ ν₂₀ →
        dualityMeasure s₁₀ s₂₀ ν₁₀ ν₂₀ ≤ μBar →
        ∀ (bRhs x₀ : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (k : ℕ),
          let S_μ := symmPrecondKKT Mperp s₁₀ ν₁₀ s₂₀ ν₂₀
          let xStar := S_μ⁻¹.toEuclideanLin bRhs
          S_μ.energyNorm (S_μ.cgIterate bRhs x₀ k - xStar) ≤
            2 * ((Real.sqrt KMax - 1) / (Real.sqrt KMax + 1)) ^ k *
              S_μ.energyNorm (x₀ - xStar) := by
  obtain ⟨μBar, KMax, hμBar, hKMax, hCond⟩ :=
    exists_spectralCondNumber_precondKKT_bound hlam hC hγ hKKT hSCS hRank
  refine ⟨μBar, KMax, hμBar, hKMax, fun β₀ z₀ s₁₀ s₂₀ y₁₀ y₂₀ ν₁₀ ν₂₀ hCent hμ_le bRhs x₀ k ↦ ?_⟩
  have hp := ((satisfiesCentrality_def _ _ _ _ _ _ _ _ _ _ _ _ _).1 hCent).2.2.2.1
  obtain ⟨h1_κ, hκ_le⟩ := hCond β₀ z₀ s₁₀ s₂₀ y₁₀ y₂₀ ν₁₀ ν₂₀ hCent hμ_le
  set κ_μ := spectralCondNumber (precondKKTMatrix Mperp s₁₀ ν₁₀ s₂₀ ν₂₀)
  have hcg := precondCG_error_bound_precondKKT Mperp (fun i ↦ (hp i).1)
    (fun i ↦ (hp i).2.2.1) (fun i ↦ (hp i).2.1) (fun i ↦ (hp i).2.2.2) bRhs x₀ k
  have hsq1 : 1 ≤ Real.sqrt κ_μ := Real.one_le_sqrt.mpr h1_κ
  have hsq_le : Real.sqrt κ_μ ≤ Real.sqrt KMax := Real.sqrt_le_sqrt hκ_le
  have hrat_le : (Real.sqrt κ_μ - 1) / (Real.sqrt κ_μ + 1) ≤
      (Real.sqrt KMax - 1) / (Real.sqrt KMax + 1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hpow_le := pow_le_pow_left₀ (div_nonneg (by linarith) (by positivity)) hrat_le k
  exact hcg.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hpow_le zero_le_two) (Matrix.energyNorm_nonneg _ _))

end CentralPathConvergence

section RIPComparison
open scoped Matrix.Norms.L2Operator

private lemma eigenvalues₀_one_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : Fin (Fintype.card ι)) :
    (Matrix.isHermitian_one (n := ι) (α := ℝ)).eigenvalues₀ k = 1 := by
  set μ := (Matrix.isHermitian_one (n := ι) (α := ℝ)).eigenvalues₀ k
  have hmem : μ ∈ spectrum ℝ (1 : Matrix ι ι ℝ) := by
    rw [spectrum_eq_range_eigenvalues₀ Matrix.isHermitian_one]; exact ⟨k, rfl⟩
  by_contra hne
  rw [spectrum.mem_iff] at hmem
  have hsmul : algebraMap ℝ (Matrix ι ι ℝ) μ - 1 = (μ - 1) • (1 : Matrix ι ι ℝ) := by
    rw [Algebra.algebraMap_eq_smul_one, sub_smul, one_smul]
  rw [hsmul] at hmem
  have hsub_ne : μ - 1 ≠ 0 := sub_ne_zero.mpr hne
  exact hmem ⟨⟨(μ - 1) • 1, (μ - 1)⁻¹ • 1,
    by rw [smul_mul_smul_comm, mul_inv_cancel₀ hsub_ne, one_mul, one_smul],
    by rw [smul_mul_smul_comm, inv_mul_cancel₀ hsub_ne, one_mul, one_smul]⟩, rfl⟩

/-- Restricted-isometry comparison on `activeGramMatrix`: if `(activeVarSet βStar).Nonempty` and
`‖activeGramMatrix Mperp βStar - 1‖ ≤ δ` with `δ < 1`, then `activeSubmatrix` has full column rank,
`1 - δ ≤ activeGramMinEig Mperp βStar`, `activeGramMaxEig Mperp βStar ≤ 1 + δ`, and the limiting
spectral condition number $\max\{1, \lambda_\ell\} / \min\{1, \lambda_1\}$ is bounded above by
$(1 + \delta) / (1 - \delta)$. -/
theorem limitCond_le_of_rip_activeGram {obs : Type*} [Fintype obs] {n : ℕ}
    {Mperp : Matrix obs (Fin n) ℝ} {βStar : Fin n → ℝ}
    (hAct : (activeVarSet βStar).Nonempty) {δ : ℝ} (hδ1 : δ < 1)
    (hRIP : ‖activeGramMatrix Mperp βStar - 1‖ ≤ δ) :
    Function.Injective (activeSubmatrix Mperp (activeVarSet βStar)).mulVecLin ∧
      1 - δ ≤ activeGramMinEig Mperp βStar ∧
      activeGramMaxEig Mperp βStar ≤ 1 + δ ∧
      max 1 (activeGramMaxEig Mperp βStar) / min 1 (activeGramMinEig Mperp βStar) ≤
        (1 + δ) / (1 - δ) := by
  let : Nonempty {j : Fin n // j ∈ activeVarSet βStar} := hAct.to_subtype
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hRIP
  have hQ := isHermitian_activeGramMatrix Mperp βStar
  have hI : (1 : Matrix {j : Fin n // j ∈ activeVarSet βStar}
      {j : Fin n // j ∈ activeVarSet βStar} ℝ).IsHermitian := Matrix.isHermitian_one
  have heig_bd : ∀ k : Fin (Fintype.card {j : Fin n // j ∈ activeVarSet βStar}),
      |hQ.eigenvalues₀ k - 1| ≤ δ := fun k ↦ by
    have hw := (hQ.abs_eigenvalues₀_sub_le_norm hI k).trans hRIP
    rwa [eigenvalues₀_one_eq_one k] at hw
  have hmin_ge : 1 - δ ≤ activeGramMinEig Mperp βStar := by
    rw [activeGramMinEig_def, csInf_spectrum_eq_eigenvalues₀ hQ]
    linarith [(abs_le.mp (heig_bd ⟨Fintype.card _ - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩)).1]
  have hmax_le : activeGramMaxEig Mperp βStar ≤ 1 + δ := by
    rw [activeGramMaxEig_def, csSup_spectrum_eq_eigenvalues₀ hQ]
    linarith [(abs_le.mp (heig_bd ⟨0, Fintype.card_pos⟩)).2]
  have hInj : Function.Injective (activeSubmatrix Mperp (activeVarSet βStar)).mulVecLin := by
    have h0_not_mem : (0 : ℝ) ∉ spectrum ℝ (activeGramMatrix Mperp βStar) := fun h0 ↦ by
      have hle := (isLeast_spectrum_of_isHermitian hQ).2 h0
      rw [← csInf_spectrum_eq_eigenvalues₀ hQ, ← activeGramMinEig_def] at hle; linarith
    have hUnitQ : IsUnit (activeGramMatrix Mperp βStar) := by
      rw [spectrum.mem_iff, not_not, map_zero, zero_sub] at h0_not_mem
      simpa only [neg_mul_neg, one_mul] using isUnit_one.neg.mul h0_not_mem
    intro u v huv
    have hdiff : activeSubmatrix Mperp (activeVarSet βStar) *ᵥ (u - v) = 0 := by
      simpa only [Matrix.mulVecLin_apply, Matrix.mulVec_sub] using sub_eq_zero.mpr huv
    have hQdiff : activeGramMatrix Mperp βStar *ᵥ (u - v) = 0 := by
      rw [activeGramMatrix_def, ← Matrix.mulVec_mulVec, hdiff, Matrix.mulVec_zero]
    exact sub_eq_zero.mp
      ((Matrix.mulVec_injective_iff_isUnit.mpr hUnitQ) (hQdiff.trans (Matrix.mulVec_zero _).symm))
  exact ⟨hInj, hmin_ge, hmax_le, div_le_div₀ (by linarith)
    (max_le (by linarith) hmax_le) (sub_pos.mpr hδ1) (le_min (by linarith) hmin_ge)⟩

end RIPComparison

/-- Eigenvalue clustering radius
$\delta_l + \frac{1}{4} \frac{(1 + \delta - \rho + 2\sqrt{1 + \delta})^2}{\rho \delta_l C}$ from the
RIP-based analysis of Fountoulakis and Gondzio. -/
noncomputable def fountoulakisBound (δ ρ δ_l C : ℝ) : ℝ :=
  δ_l + (1 / 4 : ℝ) * ((1 + δ - ρ + 2 * Real.sqrt (1 + δ)) ^ 2 / (ρ * δ_l * C))

/-- Unfolding equation for `fountoulakisBound`. -/
theorem fountoulakisBound_def (δ ρ δ_l C : ℝ) :
    fountoulakisBound δ ρ δ_l C =
      δ_l + (1 / 4 : ℝ) * ((1 + δ - ρ + 2 * Real.sqrt (1 + δ)) ^ 2 / (ρ * δ_l * C)) := by rfl

/-- Under row-orthonormality ($\delta = 0$), `fountoulakisBound 0 ρ δ_l C` simplifies to
$\delta_l + \frac{1}{4} \frac{(1 - \rho + 2)^2}{\rho \delta_l C}$. -/
@[simp, grind =]
theorem fountoulakisBound_zero_delta (ρ δ_l C : ℝ) :
    fountoulakisBound 0 ρ δ_l C = δ_l + (1 / 4 : ℝ) * ((1 - ρ + 2) ^ 2 / (ρ * δ_l * C)) := by
  rw [fountoulakisBound_def, add_zero, Real.sqrt_one, mul_one]

/-- For $0 \le \delta$, $1 + \delta = (\sqrt{1 + \delta})^2$ rewrites `fountoulakisBound` via
$((1 + \sqrt{1 + \delta})^2 - 1 - \rho)^2$. -/
theorem fountoulakisBound_eq_of_nonneg {δ : ℝ} (hδ : 0 ≤ δ) (ρ δ_l C : ℝ) :
    fountoulakisBound δ ρ δ_l C =
      δ_l + (1 / 4 : ℝ) * (((1 + Real.sqrt (1 + δ)) ^ 2 - 1 - ρ) ^ 2 / (ρ * δ_l * C)) := by
  have hsq : Real.sqrt (1 + δ) ^ 2 = 1 + δ := Real.sq_sqrt (by linarith)
  rw [fountoulakisBound_def]; congr 4; linear_combination -hsq

/-- For $0 \le \delta$, $0 < \rho$, and $0 < \delta_l$, `fountoulakisBound δ ρ δ_l C` converges to
$\delta_l$ as $C \to +\infty$. -/
theorem tendsto_fountoulakisBound_atTop {δ ρ δ_l : ℝ} (hδ : 0 ≤ δ) (hρ : 0 < ρ) (hδ_l : 0 < δ_l) :
    Filter.Tendsto (fun C : ℝ ↦ fountoulakisBound δ ρ δ_l C) Filter.atTop (𝓝 δ_l) := by
  simp_rw [fountoulakisBound_eq_of_nonneg hδ]
  have hdiv : Filter.Tendsto
      (fun C : ℝ ↦ ((1 + Real.sqrt (1 + δ)) ^ 2 - 1 - ρ) ^ 2 / (ρ * δ_l * C)) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.Tendsto.const_mul_atTop (mul_pos hρ hδ_l) Filter.tendsto_id)
  simpa only [mul_zero, add_zero] using tendsto_const_nhds.add (hdiv.const_mul (1 / 4 : ℝ))

/-- Row-orthonormal ($\delta = 0$) specialization ($0 < \rho$, $0 < \delta_l$):
$\delta_l + \frac{1}{4} \frac{(1 - \rho + 2)^2}{\rho \delta_l C} \to \delta_l$ as $C \to \infty$. -/
theorem tendsto_fountoulakis_bound {ρ δ_l : ℝ} (hρ : 0 < ρ) (hδ_l : 0 < δ_l) :
    Filter.Tendsto (fun C : ℝ ↦ δ_l + (1 / 4 : ℝ) * ((1 - ρ + 2) ^ 2 / (ρ * δ_l * C)))
      Filter.atTop (𝓝 δ_l) := by
  simpa only [fountoulakisBound_zero_delta] using tendsto_fountoulakisBound_atTop le_rfl hρ hδ_l

/-- For $0 \le \delta$, $0 < \rho$, and $0 < \delta_l < 1$, $(1 + \varepsilon(C)) /
(1 - \varepsilon(C))$ for $\varepsilon(C) = \mathrm{fountoulakisBound}(\delta, \rho, \delta_l, C)$
converges to $(1 + \delta_l) / (1 - \delta_l)$ as $C \to +\infty$. -/
theorem tendsto_fountoulakis_cond_ratio {δ ρ δ_l : ℝ}
    (hδ : 0 ≤ δ) (hρ : 0 < ρ) (hδ_l : 0 < δ_l) (hδ_l1 : δ_l < 1) :
    Filter.Tendsto
      (fun C : ℝ ↦ (1 + fountoulakisBound δ ρ δ_l C) / (1 - fountoulakisBound δ ρ δ_l C))
      Filter.atTop (𝓝 ((1 + δ_l) / (1 - δ_l))) := by
  have ht := tendsto_fountoulakisBound_atTop hδ hρ hδ_l
  exact (tendsto_const_nhds.add ht).div (tendsto_const_nhds.sub ht) (sub_ne_zero.mpr hδ_l1.ne')

/-! ### Part 4: End-to-End Intended-Domain Non-Vacuity on 4-Point Missing-Signal Sparse DFT -/

private lemma sqrt_two_lt_three_halves : Real.sqrt 2 < 3 / 2 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

private lemma fin4_cases (P : Fin 4 → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ j : Fin 4, P j := fun j ↦ by fin_cases j <;> assumption

/-- End-to-end intended-domain non-vacuity witness on 4-point missing-observation sparse DFT
($n = 4$, missing observation set $\mathcal{M} = \{3\}$, `Mperp = observedSubmatrix 4 (by decide)
{3}`, $\lambda = 1 / 2$, sparse ground truth $\beta^\star = [2, 0, 0, 0]^\top$, and observed signal
$b = [4 / 3, 4 / 3, 4 / 3]^\top$):
1. Both $\mathcal{M}$, `activeVarSet βStar` ($|\mathcal{A}| = 1$), and `zeroVarSet βStar`
   ($|\mathcal{I}_0| = 3$) are nonempty, and the explicit primal-dual tuple satisfies
   `IsKKTSolution`, `HoldsSCS`, and full column rank of `activeSubmatrix`;
2. `activeGramMinEig Mperp βStar = 3 / 4` and `activeGramMaxEig Mperp βStar = 3 / 4`;
3. An explicit central-path iterate family satisfies `SatisfiesCentrality Mperp b (1 / 2) 8 (1 / 2)`
   with `dualityMeasure = μ` for all $\mu \in (0, 1)$, and along the nontrivial filter
   $\mathcal{N}_{>0}(0)$ its preconditioned spectral condition number converges to
   $\max\{1, 3 / 4\} / \min\{1, 3 / 4\} = 4 / 3 > 1$. -/
theorem sparseDFT_intended_domain_nonvacuity :
    let hn : Even 4 := by decide
    let ℳ : Finset (Fin 4) := {3}
    let Mperp := observedSubmatrix 4 hn ℳ
    let lam : ℝ := 1 / 2
    let βStar : Fin 4 → ℝ := ![2, 0, 0, 0]
    let b : {i : Fin 4 // i ∉ ℳ} → ℝ := fun _ ↦ 4 / 3
    ∃ (zStar s₁Star s₂Star y₁Star y₂Star ν₁Star ν₂Star : Fin 4 → ℝ)
      (βFam zFam s₁Fam s₂Fam y₁Fam y₂Fam ν₁Fam ν₂Fam : ℝ → Fin 4 → ℝ),
      ℳ.Nonempty ∧
      (activeVarSet βStar).Nonempty ∧ (activeVarSet βStar).card = 1 ∧
      (zeroVarSet βStar).Nonempty ∧ (zeroVarSet βStar).card = 3 ∧
      IsKKTSolution Mperp b lam βStar zStar s₁Star s₂Star y₁Star y₂Star ν₁Star ν₂Star ∧
      HoldsSCS s₁Star s₂Star ν₁Star ν₂Star ∧
      Function.Injective (activeSubmatrix Mperp (activeVarSet βStar)).mulVecLin ∧
      activeGramMinEig Mperp βStar = 3 / 4 ∧
      activeGramMaxEig Mperp βStar = 3 / 4 ∧
      (∀ μ ∈ Set.Ioo (0 : ℝ) 1,
        SatisfiesCentrality Mperp b lam 8 (1 / 2)
          (βFam μ) (zFam μ) (s₁Fam μ) (s₂Fam μ) (y₁Fam μ) (y₂Fam μ) (ν₁Fam μ) (ν₂Fam μ) ∧
        dualityMeasure (s₁Fam μ) (s₂Fam μ) (ν₁Fam μ) (ν₂Fam μ) = μ) ∧
      (𝓝[>] (0 : ℝ)).NeBot ∧
      Filter.Tendsto
        (fun μ ↦ spectralCondNumber
          (precondKKTMatrix Mperp (s₁Fam μ) (ν₁Fam μ) (s₂Fam μ) (ν₂Fam μ)))
        (𝓝[>] (0 : ℝ)) (𝓝 (4 / 3)) ∧
      max 1 (activeGramMaxEig Mperp βStar) / min 1 (activeGramMinEig Mperp βStar) = 4 / 3 := by
  dsimp only
  set hn : Even 4 := (by decide)
  set ℳ : Finset (Fin 4) := {3}
  set Mperp := observedSubmatrix 4 hn ℳ
  set lam : ℝ := 1 / 2
  set βStar : Fin 4 → ℝ := ![2, 0, 0, 0]
  set b : {i : Fin 4 // i ∉ ℳ} → ℝ := fun _ ↦ 4 / 3
  let zStar : Fin 4 → ℝ := ![2, 0, 0, 0]
  let s₁Star : Fin 4 → ℝ := ![4, 0, 0, 0]
  let s₂Star : Fin 4 → ℝ := ![0, 0, 0, 0]
  let ν₁Star : Fin 4 → ℝ := ![0, 1 / 6, 1 / 4, 1 / 4 + Real.sqrt 2 / 12]
  let ν₂Star : Fin 4 → ℝ := ![1 / 2, 1 / 3, 1 / 4, 1 / 4 - Real.sqrt 2 / 12]
  let r₀ : {i : Fin 4 // i ∉ ℳ} := ⟨0, by decide⟩
  let r₁ : {i : Fin 4 // i ∉ ℳ} := ⟨1, by decide⟩
  let r₂ : {i : Fin 4 // i ∉ ℳ} := ⟨2, by decide⟩
  have hobs_cases : ∀ r : {i : Fin 4 // i ∉ ℳ}, r = r₀ ∨ r = r₁ ∨ r = r₂ := by
    rintro ⟨i, hi⟩; fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact absurd (by decide : (3 : Fin 4) ∈ ℳ) hi
  have hsum_obs : ∀ f : {i : Fin 4 // i ∉ ℳ} → ℝ, ∑ r, f r = f r₀ + f r₁ + f r₂ := fun f ↦ by
    have huniv : (Finset.univ : Finset {i : Fin 4 // i ∉ ℳ}) = {r₀, r₁, r₂} := by
      ext r; simp [hobs_cases r]
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_pair (by decide), add_assoc]
  have hM_r0 : ∀ j : Fin 4,
      Mperp r₀ j = (![(1 / 2 : ℝ), 1 / 2, Real.sqrt 2 / 2, 0] : Fin 4 → ℝ) j := fun j ↦ by
    rw [show Mperp r₀ j = observedSubmatrix 4 hn ℳ r₀ j from rfl, observedSubmatrix_apply,
      realIdftMatrix_four_eq hn]; fin_cases j <;> rfl
  have hM_r1 : ∀ j : Fin 4,
      Mperp r₁ j = (![(1 / 2 : ℝ), -(1 / 2), 0, -(Real.sqrt 2 / 2)] : Fin 4 → ℝ) j := fun j ↦ by
    rw [show Mperp r₁ j = observedSubmatrix 4 hn ℳ r₁ j from rfl, observedSubmatrix_apply,
      realIdftMatrix_four_eq hn]; fin_cases j <;> rfl
  have hM_r2 : ∀ j : Fin 4,
      Mperp r₂ j = (![(1 / 2 : ℝ), 1 / 2, -(Real.sqrt 2 / 2), 0] : Fin 4 → ℝ) j := fun j ↦ by
    rw [show Mperp r₂ j = observedSubmatrix 4 hn ℳ r₂ j from rfl, observedSubmatrix_apply,
      realIdftMatrix_four_eq hn]; fin_cases j <;> rfl
  have hM_col0 : ∀ r : {i : Fin 4 // i ∉ ℳ}, Mperp r 0 = 1 / 2 := fun r ↦ by
    rcases hobs_cases r with rfl | rfl | rfl <;> [exact hM_r0 0; exact hM_r1 0; exact hM_r2 0]
  have hv0 : ∀ a b c d : ℝ, (![a, b, c, d] : Fin 4 → ℝ) 0 = a := fun _ _ _ _ ↦ rfl
  have hv1 : ∀ a b c d : ℝ, (![a, b, c, d] : Fin 4 → ℝ) 1 = b := fun _ _ _ _ ↦ rfl
  have hv2 : ∀ a b c d : ℝ, (![a, b, c, d] : Fin 4 → ℝ) 2 = c := fun _ _ _ _ ↦ rfl
  have hv3 : ∀ a b c d : ℝ, (![a, b, c, d] : Fin 4 → ℝ) 3 = d := fun _ _ _ _ ↦ rfl
  have hAct_eq : activeVarSet βStar = {0} := by
    ext j; fin_cases j <;> simp [βStar, mem_activeVarSet]
  have hZero_eq : zeroVarSet βStar = {1, 2, 3} := by
    ext j; fin_cases j <;> simp [βStar, mem_zeroVarSet]
  have hMβStar : ∀ r : {i : Fin 4 // i ∉ ℳ}, (Mperp *ᵥ βStar - b) r = -(1 / 3 : ℝ) := fun r ↦ by
    simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four, βStar, b, hM_col0 r]
    norm_num
  have hMt_const : ∀ c : ℝ, Mperpᵀ *ᵥ (fun _ : {i : Fin 4 // i ∉ ℳ} ↦ c) =
      ![(3 / 2 : ℝ) * c, (1 / 2) * c, 0, -(Real.sqrt 2 / 2) * c] := fun c ↦ by
    ext j; rw [Matrix.mulVec, dotProduct, hsum_obs]
    simp only [Matrix.transpose_apply, hM_r0, hM_r1, hM_r2]; fin_cases j <;> simp; ring
  have hgStar : Mperpᵀ *ᵥ (Mperp *ᵥ βStar - b) = ![-(1 / 2 : ℝ), -(1 / 6), 0, Real.sqrt 2 / 6] := by
    rw [show Mperp *ᵥ βStar - b = fun _ ↦ -(1 / 3 : ℝ) from funext hMβStar, hMt_const]
    ext j; fin_cases j <;> simp <;> ring
  have hsqrt2_lt := sqrt_two_lt_three_halves
  have hsqrt2_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hν_ge_eighth : ∀ j : Fin 4, j ≠ 0 → 1 / 8 ≤ ν₁Star j ∧ 1 / 8 ≤ ν₂Star j :=
    fin4_cases _ (fun h ↦ absurd rfl h)
      (by intro _; dsimp only [ν₁Star, ν₂Star]; (repeat rw [hv1]); norm_num)
      (by intro _; dsimp only [ν₁Star, ν₂Star]; (repeat rw [hv2]); norm_num)
      (by intro _; dsimp only [ν₁Star, ν₂Star]; (repeat rw [hv3]); exact ⟨by linarith, by linarith⟩)
  have hKKT1 : Mperpᵀ *ᵥ (Mperp *ᵥ βStar - b) - ν₁Star + ν₂Star = 0 := by
    rw [hgStar]; ext j; revert j; refine fin4_cases _ ?_ ?_ ?_ ?_ <;>
      · dsimp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, ν₁Star, ν₂Star]
        (repeat (first | rw [hv0] | rw [hv1] | rw [hv2] | rw [hv3])); ring
  have hKKT2 : (fun _ : Fin 4 ↦ lam) - ν₁Star - ν₂Star = 0 := by
    ext j; revert j; refine fin4_cases _ ?_ ?_ ?_ ?_ <;>
      · dsimp only [Pi.sub_apply, Pi.zero_apply, lam, ν₁Star, ν₂Star]
        (repeat (first | rw [hv0] | rw [hv1] | rw [hv2] | rw [hv3])); ring
  have hKKT : IsKKTSolution Mperp b lam βStar zStar s₁Star s₂Star ν₁Star ν₂Star ν₁Star ν₂Star := by
    rw [isKKTSolution_def]
    refine ⟨hKKT1, hKKT2, sub_self _, sub_self _, ?_, ?_,
      fin4_cases _ (by dsimp only [s₁Star]; rw [hv0]; norm_num) (by dsimp only [s₁Star]; rw [hv1])
        (by dsimp only [s₁Star]; rw [hv2]) (by dsimp only [s₁Star]; rw [hv3]),
      fin4_cases _ (by dsimp only [ν₁Star]; rw [hv0]) (by dsimp only [ν₁Star]; rw [hv1]; norm_num)
        (by dsimp only [ν₁Star]; rw [hv2]; norm_num) (by dsimp only [ν₁Star]; rw [hv3]; linarith),
      by dsimp only [dotProduct, s₁Star, ν₁Star]
         rw [Fin.sum_univ_four, hv0, hv0, hv1, hv1, hv2, hv2, hv3, hv3]; ring,
      fin4_cases _ (by dsimp only [s₂Star]; rw [hv0]) (by dsimp only [s₂Star]; rw [hv1])
        (by dsimp only [s₂Star]; rw [hv2]) (by dsimp only [s₂Star]; rw [hv3]),
      fin4_cases _ (by dsimp only [ν₂Star]; rw [hv0]; norm_num)
        (by dsimp only [ν₂Star]; rw [hv1]; norm_num) (by dsimp only [ν₂Star]; rw [hv2]; norm_num)
        (by dsimp only [ν₂Star]; rw [hv3]; linarith),
      by dsimp only [dotProduct, s₂Star, ν₂Star]
         rw [Fin.sum_univ_four, hv0, hv0, hv1, hv1, hv2, hv2, hv3, hv3]; ring⟩
    · ext j; revert j; refine fin4_cases _ ?_ ?_ ?_ ?_ <;>
        · dsimp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, zStar, βStar, s₁Star]
          (repeat (first | rw [hv0] | rw [hv1] | rw [hv2] | rw [hv3])); norm_num
    · ext j; revert j; refine fin4_cases _ ?_ ?_ ?_ ?_ <;>
        · dsimp only [Pi.sub_apply, Pi.zero_apply, zStar, βStar, s₂Star]
          (repeat (first | rw [hv0] | rw [hv1] | rw [hv2] | rw [hv3])); norm_num
  have hSCS : HoldsSCS s₁Star s₂Star ν₁Star ν₂Star := by
    rw [holdsSCS_def]; refine fin4_cases _ ?_ ?_ ?_ ?_ <;>
      · dsimp only [s₁Star, s₂Star, ν₁Star, ν₂Star]
        (repeat (first | rw [hv0] | rw [hv1] | rw [hv2] | rw [hv3]))
        exact ⟨by linarith, by linarith⟩
  let c₀ : {j : Fin 4 // j ∈ activeVarSet βStar} := ⟨0, by rw [hAct_eq]; simp⟩
  have hc_eq : ∀ c : {j : Fin 4 // j ∈ activeVarSet βStar}, c = c₀ := fun ⟨j, hj⟩ ↦ by
    rw [hAct_eq, Finset.mem_singleton] at hj; subst hj; rfl
  have huniv_c : (Finset.univ : Finset {j : Fin 4 // j ∈ activeVarSet βStar}) = {c₀} := by
    ext c; simp [hc_eq c]
  have hRank : Function.Injective (activeSubmatrix Mperp (activeVarSet βStar)).mulVecLin := by
    intro u v huv; have h0 := congr_fun huv r₀
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, huniv_c, Finset.sum_singleton,
      activeSubmatrix_apply, c₀, hM_col0 r₀] at h0
    ext c; rw [hc_eq c]; linarith
  have hSpecQ : spectrum ℝ (activeGramMatrix Mperp βStar) = {3 / 4} := by
    have hQ00 : activeGramMatrix Mperp βStar c₀ c₀ = 3 / 4 := by
      rw [activeGramMatrix_apply, Matrix.mul_apply, hsum_obs]
      simp only [Matrix.transpose_apply, c₀, hM_col0]; norm_num
    have hQ_eq : activeGramMatrix Mperp βStar = (3 / 4 : ℝ) • 1 := by
      ext c₁ c₂; rw [hc_eq c₁, hc_eq c₂, hQ00]; simp
    ext μ
    rw [hQ_eq, spectrum.mem_iff, Set.mem_singleton_iff, Algebra.algebraMap_eq_smul_one, ← sub_smul]
    refine ⟨fun hnot ↦ ?_, fun hμ ↦ ?_⟩
    · by_contra hne; have hd : μ - 3 / 4 ≠ 0 := sub_ne_zero.mpr hne
      exact hnot ⟨⟨(μ - 3 / 4) • 1, (μ - 3 / 4)⁻¹ • 1,
        by rw [smul_mul_smul_comm, mul_inv_cancel₀ hd, one_mul, one_smul],
        by rw [smul_mul_smul_comm, inv_mul_cancel₀ hd, one_mul, one_smul]⟩, rfl⟩
    · subst hμ; rw [sub_self, zero_smul]; intro hu
      have h10 := congr_fun (congr_fun (Matrix.mul_nonsing_inv 0
        ((Matrix.isUnit_iff_isUnit_det _).mp hu)) c₀) c₀; simp at h10
  have hMinEig : activeGramMinEig Mperp βStar = 3 / 4 := by
    rw [activeGramMinEig_def, hSpecQ, csInf_singleton]
  have hMaxEig : activeGramMaxEig Mperp βStar = 3 / 4 := by
    rw [activeGramMaxEig_def, hSpecQ, csSup_singleton]
  let ν₁Fam : ℝ → Fin 4 → ℝ := fun μ i ↦ if i = 0 then μ / 4 else ν₁Star i
  let ν₂Fam : ℝ → Fin 4 → ℝ := fun μ i ↦ if i = 0 then (2 - μ) / 4 else ν₂Star i
  let s₁Fam : ℝ → Fin 4 → ℝ := fun μ i ↦ if i = 0 then 4 else μ / ν₁Star i
  let s₂Fam : ℝ → Fin 4 → ℝ := fun μ i ↦ if i = 0 then 4 * μ / (2 - μ) else μ / ν₂Star i
  let βFam : ℝ → Fin 4 → ℝ := fun μ i ↦ if i = 0 then 2 - 2 * μ / (2 - μ) else 0
  let zFam : ℝ → Fin 4 → ℝ := fun μ i ↦ (s₁Fam μ i + s₂Fam μ i) / 2
  have hIter : ∀ μ ∈ Set.Ioo (0 : ℝ) 1,
      SatisfiesCentrality Mperp b lam 8 (1 / 2)
        (βFam μ) (zFam μ) (s₁Fam μ) (s₂Fam μ) (ν₁Fam μ) (ν₂Fam μ) (ν₁Fam μ) (ν₂Fam μ) ∧
      dualityMeasure (s₁Fam μ) (s₂Fam μ) (ν₁Fam μ) (ν₂Fam μ) = μ := by
    intro μ ⟨hμ0, hμ1⟩
    have h2μ_gt1 : 1 < 2 - μ := by linarith
    have h2μ_pos : 0 < 2 - μ := by linarith
    have hprod1 : ∀ i : Fin 4, s₁Fam μ i * ν₁Fam μ i = μ := fun i ↦ by
      by_cases hi0 : i = 0
      · subst hi0; simp only [s₁Fam, ν₁Fam, ↓reduceIte]; ring
      · simp only [s₁Fam, ν₁Fam, hi0, ↓reduceIte]
        exact div_mul_cancel₀ μ (by linarith [(hν_ge_eighth i hi0).1])
    have hprod2 : ∀ i : Fin 4, s₂Fam μ i * ν₂Fam μ i = μ := fun i ↦ by
      by_cases hi0 : i = 0
      · subst hi0; simp only [s₂Fam, ν₂Fam, ↓reduceIte]; field_simp [h2μ_pos.ne']
      · simp only [s₂Fam, ν₂Fam, hi0, ↓reduceIte]
        exact div_mul_cancel₀ μ (by linarith [(hν_ge_eighth i hi0).2])
    have hdm : dualityMeasure (s₁Fam μ) (s₂Fam μ) (ν₁Fam μ) (ν₂Fam μ) = μ := by
      rw [dualityMeasure_def]
      have hd1 : ν₁Fam μ ⬝ᵥ s₁Fam μ = 4 * μ := by
        simp only [dotProduct]; rw [Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm, hprod1 i]]; simp
      have hd2 : ν₂Fam μ ⬝ᵥ s₂Fam μ = 4 * μ := by
        simp only [dotProduct]; rw [Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm, hprod2 i]]; simp
      rw [hd1, hd2]; norm_num; ring
    refine ⟨?_, hdm⟩
    rw [satisfiesCentrality_def, hdm]
    have hpos_all : ∀ i : Fin 4,
        0 < s₁Fam μ i ∧ 0 < s₂Fam μ i ∧ 0 < ν₁Fam μ i ∧ 0 < ν₂Fam μ i := fun i ↦ by
      by_cases hi0 : i = 0
      · subst hi0; simp only [s₁Fam, s₂Fam, ν₁Fam, ν₂Fam, ↓reduceIte]
        exact ⟨by norm_num, by positivity, by positivity, by positivity⟩
      · simp only [s₁Fam, s₂Fam, ν₁Fam, ν₂Fam, hi0, ↓reduceIte]
        have h1 : 0 < ν₁Star i := by linarith [(hν_ge_eighth i hi0).1]
        have h2 : 0 < ν₂Star i := by linarith [(hν_ge_eighth i hi0).2]
        exact ⟨div_pos hμ0 h1, div_pos hμ0 h2, h1, h2⟩
    have hg2 : (fun _ : Fin 4 ↦ lam) - ν₁Fam μ - ν₂Fam μ = 0 := by
      ext i; by_cases hi0 : i = 0
      · subst hi0; simp only [Pi.sub_apply, Pi.zero_apply, lam, ν₁Fam, ν₂Fam, ↓reduceIte]; ring
      · simp only [Pi.sub_apply, Pi.zero_apply, ν₁Fam, ν₂Fam, hi0, ↓reduceIte]
        simpa only [Pi.sub_apply, Pi.zero_apply] using congr_fun hKKT2 i
    have hMdiff : Mperp *ᵥ βFam μ - b = fun _ ↦ -(1 / 3 : ℝ) - μ / (2 - μ) := by
      ext r; simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four, βFam,
        ↓reduceIte, Fin.reduceEq, mul_zero, add_zero, hM_col0 r, b]; ring
    have hg1_bd : ∀ j : Fin 4,
        |(Mperpᵀ *ᵥ (Mperp *ᵥ βFam μ - b) - ν₁Fam μ + ν₂Fam μ) j| ≤ 4 * μ := by
      have hdecomp : Mperpᵀ *ᵥ (Mperp *ᵥ βFam μ - b) - ν₁Fam μ + ν₂Fam μ =
          Mperpᵀ *ᵥ (fun _ ↦ -(μ / (2 - μ))) - (ν₁Fam μ - ν₁Star) + (ν₂Fam μ - ν₂Star) := by
        have hsub : (fun _ : {i : Fin 4 // i ∉ ℳ} ↦ -(1 / 3 : ℝ) - μ / (2 - μ)) =
            (Mperp *ᵥ βStar - b) + fun _ ↦ -(μ / (2 - μ)) := by
          ext r; simp only [Pi.add_apply, hMβStar r]; ring
        rw [hMdiff, hsub, Matrix.mulVec_add]; ext k; have hk := congr_fun hKKT1 k
        simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hk ⊢; linarith
      rw [hdecomp, hMt_const (-(μ / (2 - μ)))]
      have hq_le : μ / (2 - μ) ≤ μ := div_le_self hμ0.le h2μ_gt1.le
      have hq_nn : 0 ≤ μ / (2 - μ) := by positivity
      refine fin4_cases _ ?_ ?_ ?_ ?_
      · dsimp only [Pi.add_apply, Pi.sub_apply, ν₁Fam, ν₂Fam, ν₁Star, ν₂Star]
        simp only [↓reduceIte, hv0]; rw [abs_le]; constructor <;> linarith
      · dsimp only [Pi.add_apply, Pi.sub_apply, ν₁Fam, ν₂Fam, ν₁Star, ν₂Star]
        simp only [Fin.reduceEq, ↓reduceIte, hv1]; rw [abs_le]; constructor <;> linarith
      · dsimp only [Pi.add_apply, Pi.sub_apply, ν₁Fam, ν₂Fam, ν₁Star, ν₂Star]
        simp only [Fin.reduceEq, ↓reduceIte, hv2]; rw [abs_le]; constructor <;> linarith
      · dsimp only [Pi.add_apply, Pi.sub_apply, ν₁Fam, ν₂Fam, ν₁Star, ν₂Star]
        simp only [Fin.reduceEq, ↓reduceIte, hv3]; rw [abs_le]; constructor <;> nlinarith
    have hsum_sq4 : ∀ v : Fin 4 → ℝ, (∀ j, |v j| ≤ 4 * μ) → ∑ j, v j ^ 2 ≤ (8 * μ) ^ 2 :=
      fun v hv ↦ calc ∑ j : Fin 4, v j ^ 2
          ≤ ∑ _j : Fin 4, (4 * μ) ^ 2 :=
            Finset.sum_le_sum fun j _ ↦ sq_abs (v j) ▸ pow_le_pow_left₀ (abs_nonneg _) (hv j) 2
        _ = (8 * μ) ^ 2 := by simp; ring
    have hgrad_le : primalGradNorm Mperp b lam (βFam μ) (zFam μ) (s₁Fam μ) (s₂Fam μ)
        (ν₁Fam μ) (ν₂Fam μ) (ν₁Fam μ) (ν₂Fam μ) ≤ 8 * μ := by
      have hsq : primalGradNorm Mperp b lam (βFam μ) (zFam μ) (s₁Fam μ) (s₂Fam μ)
          (ν₁Fam μ) (ν₂Fam μ) (ν₁Fam μ) (ν₂Fam μ) ^ 2 ≤ (8 * μ) ^ 2 := by
        rw [sq_primalGradNorm, hg2, sub_self, sub_self]
        have hzeros : (∑ _i : Fin 4, (0 : Fin 4 → ℝ) _i ^ 2) = 0 := by simp
        rw [hzeros, add_zero, add_zero, add_zero]; exact hsum_sq4 _ hg1_bd
      by_contra! hlt
      nlinarith [primalGradNorm_nonneg Mperp b lam (βFam μ) (zFam μ) (s₁Fam μ) (s₂Fam μ)
        (ν₁Fam μ) (ν₂Fam μ) (ν₁Fam μ) (ν₂Fam μ)]
    have hs_le_8 : ∀ j : Fin 4, j ≠ 0 → s₁Fam μ j ≤ 8 * μ ∧ s₂Fam μ j ≤ 8 * μ := fun j hj ↦ by
      simp only [s₁Fam, s₂Fam, hj, ↓reduceIte]; obtain ⟨h1, h2⟩ := hν_ge_eighth j hj
      exact ⟨(div_le_iff₀ (by linarith)).mpr (by nlinarith),
        (div_le_iff₀ (by linarith)).mpr (by nlinarith)⟩
    have hrp_bd : ∀ j : Fin 4, |(zFam μ + βFam μ - s₁Fam μ) j| ≤ 4 * μ ∧
        |(zFam μ - βFam μ - s₂Fam μ) j| ≤ 4 * μ := fun j ↦ by
      by_cases hj0 : j = 0
      · subst hj0
        have h10 : (zFam μ + βFam μ - s₁Fam μ) 0 = 0 := by
          simp only [Pi.add_apply, Pi.sub_apply, zFam, βFam, s₁Fam, s₂Fam, ↓reduceIte]; ring
        have h20 : (zFam μ - βFam μ - s₂Fam μ) 0 = 0 := by
          simp only [Pi.sub_apply, zFam, βFam, s₁Fam, s₂Fam, ↓reduceIte]; ring
        rw [h10, h20, abs_zero]; exact ⟨by positivity, by positivity⟩
      · have heq1 : (zFam μ + βFam μ - s₁Fam μ) j = (s₂Fam μ j - s₁Fam μ j) / 2 := by
          simp only [Pi.add_apply, Pi.sub_apply, zFam, βFam, hj0, ↓reduceIte]; ring
        have heq2 : (zFam μ - βFam μ - s₂Fam μ) j = (s₁Fam μ j - s₂Fam μ j) / 2 := by
          simp only [Pi.sub_apply, zFam, βFam, hj0, ↓reduceIte]; ring
        obtain ⟨hs1_le, hs2_le⟩ := hs_le_8 j hj0; obtain ⟨hs1_pos, hs2_pos, -, -⟩ := hpos_all j
        rw [heq1, heq2, abs_le, abs_le]
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have heuc_le : ∀ v : Fin 4 → ℝ, (∀ j, |v j| ≤ 4 * μ) → eucNorm v ≤ 8 * μ := fun v hv ↦ by
      rw [eucNorm_def, ← Real.sqrt_sq (by positivity : 0 ≤ 8 * μ)]
      exact Real.sqrt_le_sqrt (hsum_sq4 v hv)
    refine ⟨hgrad_le, heuc_le _ (fun j ↦ (hrp_bd j).1), heuc_le _ (fun j ↦ (hrp_bd j).2),
      hpos_all, fun i ↦ ?_⟩
    rw [hprod1 i, hprod2 i]; exact ⟨by linarith, by linarith⟩
  have hIoo_ev : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
  have hCent_ev : ∀ᶠ μ in 𝓝[>] (0 : ℝ),
      SatisfiesCentrality Mperp b lam 8 (1 / 2)
        (βFam μ) (zFam μ) (s₁Fam μ) (s₂Fam μ) (ν₁Fam μ) (ν₂Fam μ) (ν₁Fam μ) (ν₂Fam μ) :=
    Filter.Eventually.mono hIoo_ev fun μ hμ ↦ (hIter μ hμ).1
  have hμ_tendsto : Filter.Tendsto
      (fun μ ↦ dualityMeasure (s₁Fam μ) (s₂Fam μ) (ν₁Fam μ) (ν₂Fam μ)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    (tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id).congr'
      (Filter.Eventually.mono hIoo_ev fun μ hμ ↦ ((hIter μ hμ).2).symm)
  have hAct_ne : (activeVarSet βStar).Nonempty := by rw [hAct_eq]; simp
  have hRatio : max 1 (activeGramMaxEig Mperp βStar) / min 1 (activeGramMinEig Mperp βStar) =
      4 / 3 := by rw [hMaxEig, hMinEig]; norm_num
  have hLim := tendsto_spectralCondNumber_precondKKT_of_nonempty
    (by norm_num : (0 : ℝ) < lam) (by norm_num : (0 : ℝ) < 8)
    (by constructor <;> norm_num : (1 / 2 : ℝ) ∈ Set.Ioo 0 1)
    hKKT hSCS hRank hAct_ne hCent_ev hμ_tendsto
  rw [hRatio] at hLim
  exact ⟨zStar, s₁Star, s₂Star, ν₁Star, ν₂Star, ν₁Star, ν₂Star,
    βFam, zFam, s₁Fam, s₂Fam, ν₁Fam, ν₂Fam, ν₁Fam, ν₂Fam,
    ⟨3, by simp [ℳ]⟩, hAct_ne, by rw [hAct_eq]; simp,
    ⟨1, by rw [hZero_eq]; simp⟩, by rw [hZero_eq]; decide,
    hKKT, hSCS, hRank, hMinEig, hMaxEig, hIter, inferInstance, hLim, hRatio⟩

end Papers.arxiv_2502_04217
