module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiuhua Hu, Daniel Appelö, and Yingda Cheng,
   "Arbitrary High Order Low-rank Completely Positive and Trace Preserving (CPTP) Schemes for
   Lindblad Equations with Time-dependent Hamiltonian", arXiv:2511.12012 (v1),
   https://arxiv.org/abs/2511.12012. Original paper copyright (c) 2025 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/; legal code:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5
   of CC BY 4.0). Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied.
   See README.md. -/

public import Papers.arxiv_2511_12012.NestedPicardScheme
public import PaperLib.NumericalAnalysis.LinearAlgebra.RankReduction.UnitarySVD
public import PaperLib.LinearAlgebra.QuantumInformation.BosonicLadder
public import PaperLib.InformationTheory.QuantumEntropy.Multipartite

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Low-Rank SVD Truncation, Multi-Transmon Hamiltonians, and Exact Two-Qubit Solution

This module formalizes the converse homogeneous factor equivalence of Section 2.0 (lines 84–90),
Section 4 (`\label{sec:lowrank}`), and the analytical model and exact two-qubit benchmark solution
of Section 5 (`\label{sec: numeric}`, `\label{sec:test1}`, Section 5.2) of Hu, Appelö, and Cheng
(`arXiv:2511.12012v1`):

1. **Low-rank factor representation, converse homogeneous equivalence, and NPI factor
   concatenation (`Section 2.0`, `Section 4`)**: for rectangular factors
   $V \in M_{n \times r}(\mathbb{C})$ representing $\rho = V V^*$ (`factorGram`), we prove
   positive semidefiniteness (`posSemidef_factorGram`), rank bound $\mathrm{rank}(V V^*) \le |r|$
   (`rank_factorGram_le`), and the converse homogeneous factor equivalence
   (`exists_factor_of_posSemidef_homogeneous`) showing every positive semidefinite initial state
   $\rho_0$ admits a factor $V_0$ with $V_0 V_0^* = \rho_0$ and a factor trajectory solving
   $V'(t) = J(t) V(t)$ whose Gram matrix reproduces $U(t, t_0) \rho_0 U(t, t_0)^*$. We construct
   the heterogeneous-column horizontal block concatenation `npiFactorConcat` for the factored NPI
   update (`\eqref{eq:trunckp1}`) using canonical `Quadrature.UnitRule` rules and prove the exact
   Gram identity `factorGram_npiFactorConcat`.
2. **Truncated SVD complete positivity, rank bound, and hierarchical column-group truncation
   (`Section 4`)**: using `Matrix.exists_unitary_full_svd` and `Matrix.rectDiagMatrix`, we
   establish unitary rectangular SVD $V = U \Sigma W^*$ (`exists_unitary_full_svd_reindex`), define
   spectral truncation `svdTruncateFactor` at tolerance $\tau$, express the density-matrix
   truncation map `svdTruncationMap` as a finite Kraus sum of orthogonal rank-one projectors
   (`svdTruncationMap_apply_factorGram`), prove complete positivity
   (`isCompletelyPositive_svdTruncationMap`), compute the discarded trace
   (`trace_sub_svdTruncationMap`), prove the truncated rank bound
   (`rank_factorGram_svdTruncateFactor_le`), combine these into `exists_cp_svdTruncation` and the
   full SVD-coupled NPI truncation theorem `exists_cp_npiFactor_svdTruncation`, and establish
   heterogeneous horizontal block-column grouping (`blockRowConcat`, `factorGram_blockRowConcat`,
   `hierarchicalSVDTruncation_apply_factorGram`, `isCompletelyPositive_hierarchicalSVDTruncation`,
   `isCompletelyPositive_comp_hierarchicalSVDTruncation`,
   `isDensityMatrix_traceRenormalize_hierarchicalSVD`,
   `isDensityMatrix_traceRenormalize_comp_hierarchicalSVD`, and
   `exists_cp_hierarchicalSVDTruncation_svdWitness`).
3. **Multi-transmon / cavity composite Hamiltonians, rotating-frame transform, Section 5.0–5.2
   bridge, and exact two-qubit analytical trajectory (`Section 5`, `\label{sec:test1}`)**: for
   arbitrary heterogeneous subsystem dimensions $d : \mathrm{Fin}\,Q \to \mathbb{N}$, we lift
   canonical `QuantumInformation.bosonAnnihilate` and `QuantumInformation.transmonHamiltonian` via
   `Matrix.subsystemLift` to define `subsystemLowering`, prove distinct-subsystem commutation
   (`subsystemLowering_comm`, `subsystemLowering_conjTranspose_comm`), construct the drift, control,
   and rotating-frame Hamiltonians and jump operators (`transmonDriftHam`, `transmonControlHam`,
   `transmonDecayOp`, `transmonDephaseOp`, `transmonRotatingDriftHam`,
   `transmonRotatingControlHam`), prove ladder expansions (`transmonDriftHam_eq_ladder`,
   `transmonRotatingDriftHam_eq_ladder`) and Hermiticity (`isHermitian_transmonDriftHam`,
   `isHermitian_transmonControlHam`, `isHermitian_transmonRotatingDriftHam`,
   `isHermitian_transmonRotatingControlHam`), identify the $Q = 2, d = ![2, 2]$ specialization with
   Section 5.1's operators via `twoQubitEquiv` (`reindex_subsystemLowering_zero`,
   `reindex_subsystemLowering_one`, `reindex_transmonDriftHam_eq_twoQubitDipoleHam`,
   `reindex_transmonDecayOp_zero`, `reindex_transmonDecayOp_one`), verify a concrete heterogeneous
   $d = ![3, 20]$ qudit-cavity witness from Section 5.2 (`quditCavity_heterogeneous_witness`), and
   prove that `twoQubitExactSol` solves the Lindblad ODE (`hasDerivAt_twoQubitExactSol`), remains a
   density matrix (`isDensityMatrix_twoQubitExactSol`), and has rank at most $2$
   (`rank_twoQubitExactSol_le_two`).

## Main declarations

- `factorGram`, `posSemidef_factorGram`, `rank_factorGram_le`,
  `exists_factor_of_posSemidef_homogeneous`, `npiFactorConcat`, `factorGram_npiFactorConcat`
- `exists_unitary_full_svd_reindex`, `svdTruncateFactor`, `svdTruncationMap`,
  `isCompletelyPositive_svdTruncationMap`, `svdTruncationMap_apply_factorGram`,
  `trace_sub_svdTruncationMap`, `rank_factorGram_svdTruncateFactor_le`, `exists_cp_svdTruncation`,
  `exists_cp_npiFactor_svdTruncation`, `blockRowConcat`, `factorGram_blockRowConcat`,
  `hierarchicalSVDTruncation`, `hierarchicalSVDTruncation_apply_factorGram`,
  `isCompletelyPositive_hierarchicalSVDTruncation`,
  `isCompletelyPositive_comp_hierarchicalSVDTruncation`,
  `isDensityMatrix_traceRenormalize_hierarchicalSVD`,
  `isDensityMatrix_traceRenormalize_comp_hierarchicalSVD`,
  `exists_cp_hierarchicalSVDTruncation_svdWitness`
- `subsystemLowering`, `subsystemLowering_comm`, `subsystemLowering_conjTranspose_comm`,
  `transmonDriftHam`, `transmonDriftHam_eq_ladder`, `transmonControlHam`, `transmonDecayOp`,
  `transmonDephaseOp`, `transmonRotatingDriftHam`, `transmonRotatingDriftHam_eq_ladder`,
  `transmonRotatingControlHam`, `isHermitian_transmonDriftHam`, `isHermitian_transmonControlHam`,
  `isHermitian_transmonRotatingDriftHam`, `isHermitian_transmonRotatingControlHam`
- `twoQubitEquiv`, `twoQubitLowering0`, `twoQubitLowering1`, `twoQubitDipoleHam`,
  `isHermitian_twoQubitDipoleHam`, `twoQubitDecay0`, `twoQubitDecay1`,
  `reindex_subsystemLowering_zero`, `reindex_subsystemLowering_one`,
  `reindex_transmonDriftHam_eq_twoQubitDipoleHam`, `reindex_transmonDecayOp_zero`,
  `reindex_transmonDecayOp_one`, `quditCavity_heterogeneous_witness`, `twoQubitState10`,
  `twoQubitExactSol`, `twoQubitExactSol_zero`, `hasDerivAt_twoQubitExactSol`,
  `isDensityMatrix_twoQubitExactSol`, `rank_twoQubitExactSol_le_two`

## Source correspondence

Cites `KrausKing_NestedPicardIteration.tex`:
- Section 2.0 (`\label{model: rho_homogene}`, `\label{eqn: homogeneous}`, lines 84–90):
  `exists_factor_of_posSemidef_homogeneous`.
- Section 4 (`\label{sec:lowrank}`, `\label{eq:trunckp1}`, lines 536–551): `factorGram`,
  `posSemidef_factorGram`, `rank_factorGram_le`, `npiFactorConcat`, `factorGram_npiFactorConcat`,
  `exists_unitary_full_svd_reindex`, `svdTruncateFactor`, `svdTruncationMap`,
  `isCompletelyPositive_svdTruncationMap`, `svdTruncationMap_apply_factorGram`,
  `trace_sub_svdTruncationMap`, `rank_factorGram_svdTruncateFactor_le`, `exists_cp_svdTruncation`,
  `exists_cp_npiFactor_svdTruncation`, `blockRowConcat`, `factorGram_blockRowConcat`,
  `hierarchicalSVDTruncation`, `hierarchicalSVDTruncation_apply_factorGram`,
  `isCompletelyPositive_hierarchicalSVDTruncation`,
  `isCompletelyPositive_comp_hierarchicalSVDTruncation`,
  `isDensityMatrix_traceRenormalize_hierarchicalSVD`,
  `isDensityMatrix_traceRenormalize_comp_hierarchicalSVD`,
  `exists_cp_hierarchicalSVDTruncation_svdWitness`.
- Section 5.0 (`\label{sec: numeric}`, lines 552–589): `subsystemLowering`,
  `subsystemLowering_comm`, `subsystemLowering_conjTranspose_comm`, `transmonDriftHam`,
  `transmonDriftHam_eq_ladder`, `transmonControlHam`, `transmonDecayOp`, `transmonDephaseOp`,
  `transmonRotatingDriftHam`, `transmonRotatingDriftHam_eq_ladder`, `transmonRotatingControlHam`,
  `isHermitian_transmonDriftHam`, `isHermitian_transmonControlHam`,
  `isHermitian_transmonRotatingDriftHam`, `isHermitian_transmonRotatingControlHam`.
- Section 5.1 (`\label{sec:test1}`, lines 598–608): `twoQubitEquiv`, `twoQubitLowering0`,
  `twoQubitLowering1`, `twoQubitDipoleHam`, `isHermitian_twoQubitDipoleHam`, `twoQubitDecay0`,
  `twoQubitDecay1`, `reindex_subsystemLowering_zero`, `reindex_subsystemLowering_one`,
  `reindex_transmonDriftHam_eq_twoQubitDipoleHam`, `reindex_transmonDecayOp_zero`,
  `reindex_transmonDecayOp_one`, `twoQubitState10`, `twoQubitExactSol`, `twoQubitExactSol_zero`,
  `hasDerivAt_twoQubitExactSol`, `isDensityMatrix_twoQubitExactSol`,
  `rank_twoQubitExactSol_le_two`.
- Section 5.2 (lines 645–664, Table `table:parameters_exp_1`):
  `quditCavity_heterogeneous_witness`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped ComplexOrder Matrix

namespace Papers.arxiv_2511_12012

/-! ### Section 4: Low-Rank Factorization and Block-Concatenated NPI Updates -/

section LowRankFactors

/-- Gram density-matrix reconstruction $\rho = V V^*$ from a rectangular low-rank factor
$V \in M_{n \times r}(\mathbb{C})$. -/
def factorGram {n r : Type*} [Fintype r] (V : Matrix n r ℂ) : Matrix n n ℂ :=
  V * Vᴴ

theorem factorGram_def {n r : Type*} [Fintype r] (V : Matrix n r ℂ) :
    factorGram V = V * Vᴴ := rfl

/-- Every low-rank factor product $V V^*$ is positive semidefinite. -/
theorem posSemidef_factorGram {n r : Type*} [Finite n] [Fintype r] (V : Matrix n r ℂ) :
    (factorGram V).PosSemidef := by
  let _ := Fintype.ofFinite n
  exact posSemidef_self_mul_conjTranspose V

/-- A matrix factored as $V V^*$ with $V \in M_{n \times r}(\mathbb{C})$ has rank at most
$|r|$. -/
theorem rank_factorGram_le {n r : Type*} [Fintype n] [Fintype r] (V : Matrix n r ℂ) :
    (factorGram V).rank ≤ Fintype.card r := by
  classical
  exact (rank_mul_le V Vᴴ).trans (min_le_of_left_le V.rank_le_card_width)

open scoped Matrix.Norms.Operator in
/-- **Converse homogeneous factor equivalence (`Section 2.0`, lines 84–90)**: for any continuous
generator path $J : \mathbb{R} \to M_n(\mathbb{C})$ and positive semidefinite initial matrix
$\rho_0 \succeq 0$, there exist an initial factor $V_0 \in M_n(\mathbb{C})$ with
$V_0 V_0^* = \rho_0$ and a global factor trajectory $V : \mathbb{R} \to M_n(\mathbb{C})$ solving
$V(t_0) = V_0$ and $V'(t) = J(t) V(t)$ whose Gram matrix reproduces the exact homogeneous flow
$V(t) V(t)^* = U(t, t_0) \rho_0 U(t, t_0)^*$ at every $t \in \mathbb{R}$. -/
theorem exists_factor_of_posSemidef_homogeneous {n : Type*} [Fintype n] [DecidableEq n]
    {J : ℝ → Matrix n n ℂ} (hJ : Continuous J) (t₀ : ℝ)
    {ρ₀ : Matrix n n ℂ} (hρ₀ : ρ₀.PosSemidef) :
    ∃ (V₀ : Matrix n n ℂ) (V : ℝ → Matrix n n ℂ),
      factorGram V₀ = ρ₀ ∧
      V t₀ = V₀ ∧
      (∀ t, HasDerivAt V (J t * V t) t) ∧
      ∀ t, factorGram (V t) =
        TauCeti.linearPropagator J t t₀ * ρ₀ * (TauCeti.linearPropagator J t t₀)ᴴ := by
  have hH : ρ₀.IsHermitian := hρ₀.isHermitian
  let U : Matrix n n ℂ := hH.eigenvectorUnitary
  let D : Matrix n n ℂ :=
    diagonal fun i : n ↦ ((Real.sqrt (hH.eigenvalues i) : ℝ) : ℂ)
  let V₀ : Matrix n n ℂ := U * D
  have hDD : D * Dᴴ = diagonal (RCLike.ofReal ∘ hH.eigenvalues) := by
    ext i j
    simp only [D, diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_apply,
      Function.comp_apply, Pi.star_apply, RCLike.star_def, RCLike.ofReal_eq_complex_ofReal,
      Complex.conj_ofReal]
    split_ifs with hij
    · rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hρ₀.eigenvalues_nonneg i)]
    · rfl
  have hV₀ : factorGram V₀ = ρ₀ := by
    calc factorGram V₀
        = U * (D * Dᴴ) * Uᴴ := by
            simp only [factorGram_def, V₀, conjTranspose_mul, Matrix.mul_assoc]
      _ = U * diagonal (RCLike.ofReal ∘ hH.eigenvalues) * star U := by rw [hDD]; rfl
      _ = ρ₀ := hH.spectral_theorem.symm
  let V : ℝ → Matrix n n ℂ := fun t ↦ TauCeti.linearPropagator J t t₀ * V₀
  refine ⟨V₀, V, hV₀, by simp [V, TauCeti.linearPropagator_self hJ t₀], fun t ↦ ?_, fun t ↦ ?_⟩
  · exact ((TauCeti.hasDerivAt_linearPropagator_left hJ t t₀).mul_const V₀).congr_deriv
      (Matrix.mul_assoc _ _ _)
  · rw [factorGram_def, ← hV₀, factorGram_def]
    simp only [V, conjTranspose_mul, Matrix.mul_assoc]

/-- Horizontal block concatenation
$V^{n+1, k+1} = [U_{\mathrm{hom}} V_0 \mid \cdots \sqrt{\omega_j \Delta t}\,
U_{\mathrm{quad}, j} L_\alpha V_{\mathrm{stage}, j} \cdots]$ in Section 4 (`\label{eq:trunckp1}`),
supporting heterogeneous stage factor column index types $r_{\mathrm{stage}}(j)$. -/
def npiFactorConcat {n ι r₀ : Type*} [Fintype n] {Nq : ℕ} {rStage : Fin Nq → Type*}
    (dt : ℝ) (Q : Quadrature.UnitRule Nq) (L : ι → Matrix n n ℂ)
    (Uhom : Matrix n n ℂ) (Uquad : Fin Nq → Matrix n n ℂ)
    (V₀ : Matrix n r₀ ℂ) (Vstage : (j : Fin Nq) → Matrix n (rStage j) ℂ) :
    Matrix n (r₀ ⊕ Σ j : Fin Nq, ι × rStage j) ℂ :=
  Matrix.of fun i col ↦
    match col with
    | Sum.inl k => (Uhom * V₀) i k
    | Sum.inr ⟨j, α, c⟩ =>
        ((Real.sqrt (dt * Q.weights j) : ℝ) : ℂ) * (Uquad j * L α * Vstage j) i c

/-- **Factored NPI Gram identity**: for $\Delta t \ge 0$ and nonnegative quadrature weights,
reconstructing $\rho^{n+1, k+1} = V^{n+1, k+1} (V^{n+1, k+1})^*$ from the horizontal block
concatenation `npiFactorConcat` reproduces the exact matrix NPI update `npiStageUpdate`. -/
theorem factorGram_npiFactorConcat {n ι r₀ : Type*} [Fintype n] [Fintype ι]
    [Fintype r₀] {Nq : ℕ} {rStage : Fin Nq → Type*} [∀ j, Fintype (rStage j)]
    {dt : ℝ} (hdt : 0 ≤ dt) (Q : Quadrature.UnitRule Nq)
    (hQ : ∀ j : Fin Nq, 0 ≤ Q.weights j)
    (L : ι → Matrix n n ℂ) (Uhom : Matrix n n ℂ) (Uquad : Fin Nq → Matrix n n ℂ)
    (V₀ : Matrix n r₀ ℂ) (Vstage : (j : Fin Nq) → Matrix n (rStage j) ℂ) :
    factorGram (npiFactorConcat dt Q L Uhom Uquad V₀ Vstage) =
      npiStageUpdate dt Q L Uhom Uquad (fun j ↦ factorGram (Vstage j)) (factorGram V₀) := by
  rw [npiStageUpdate_eq_sum_kraus hdt Q hQ, factorGram_def, npiFactorConcat]
  ext i k
  simp only [Matrix.mul_apply, conjTranspose_apply, Fintype.sum_sum_type, Fintype.sum_sigma,
    Fintype.sum_prod_type, Matrix.of_apply, Matrix.add_apply, Matrix.sum_apply]
  congr 1
  · have heq : (Uhom * V₀) * (Uhom * V₀)ᴴ = Uhom * factorGram V₀ * Uhomᴴ := by
      simp only [factorGram_def, conjTranspose_mul, Matrix.mul_assoc]
    simpa only [Matrix.mul_apply, conjTranspose_apply] using congrFun (congrFun heq i) k
  · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
    let A : Matrix n n ℂ := Real.sqrt (dt * Q.weights j) • (Uquad j * L α)
    have heq : (A * Vstage j) * (A * Vstage j)ᴴ = A * factorGram (Vstage j) * Aᴴ := by
      simp only [factorGram_def, conjTranspose_mul, Matrix.mul_assoc]
    have hA : ∀ u v, (A * Vstage j) u v =
        ((Real.sqrt (dt * Q.weights j) : ℝ) : ℂ) * (Uquad j * L α * Vstage j) u v := by
      intro u v
      simp [A, Matrix.smul_mul, Complex.real_smul]
    simpa only [Matrix.mul_apply, conjTranspose_apply, hA] using congrFun (congrFun heq i) k

end LowRankFactors

/-! ### Section 4: Truncated SVD Complete Positivity and Hierarchical Group Truncation -/

section TruncatedSVD

private def reindexUnitary {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (U : Matrix.unitaryGroup α ℂ) :
    Matrix.unitaryGroup β ℂ :=
  ⟨Matrix.reindex e e (U : Matrix α α ℂ), by
    rw [mem_unitaryGroup_iff]
    have hU : (U : Matrix α α ℂ) * (U : Matrix α α ℂ)ᴴ = 1 :=
      mem_unitaryGroup_iff.mp U.2
    calc Matrix.reindex e e (U : Matrix α α ℂ) *
            star (Matrix.reindex e e (U : Matrix α α ℂ))
        = (U : Matrix α α ℂ).submatrix e.symm e.symm *
            ((U : Matrix α α ℂ)ᴴ).submatrix e.symm e.symm := by
          simp only [Matrix.reindex_apply, star_eq_conjTranspose, Matrix.conjTranspose_submatrix]
      _ = ((U : Matrix α α ℂ) * (U : Matrix α α ℂ)ᴴ).submatrix e.symm e.symm :=
          Matrix.submatrix_mul_equiv (U : Matrix α α ℂ) (U : Matrix α α ℂ)ᴴ e.symm e.symm e.symm
      _ = 1 := by rw [hU, Matrix.submatrix_one _ e.symm.injective]⟩

/-- **Unitary rectangular singular value decomposition via `Matrix.exists_unitary_full_svd`**:
every complex rectangular matrix $V \in M_{n \times r}(\mathbb{C})$ admits unitary matrices
$U \in \mathcal{U}(n)$, $W \in \mathcal{U}(r)$, index equivalences $e_n, e_r$, and
nonnegative nonincreasing singular values $\sigma$ matching
`(Matrix.toEuclideanLin (Matrix.reindex en er V)).singularValues` such that
$V = U \, \Sigma \, W^*$ with $\Sigma$ reindexed from `Matrix.rectDiagMatrix`. -/
theorem exists_unitary_full_svd_reindex {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r] (V : Matrix n r ℂ) :
    ∃ (U : Matrix.unitaryGroup n ℂ) (W : Matrix.unitaryGroup r ℂ)
      (en : n ≃ Fin (Fintype.card n)) (er : r ≃ Fin (Fintype.card r))
      (σ : Fin (min (Fintype.card n) (Fintype.card r)) → ℝ),
      (∀ i, 0 ≤ σ i) ∧ Antitone σ ∧
      (∀ i, σ i = (Matrix.toEuclideanLin (Matrix.reindex en er V)).singularValues i) ∧
      V = (U : Matrix n n ℂ) *
        Matrix.reindex en.symm er.symm (Matrix.rectDiagMatrix (fun i ↦ (σ i : ℂ))) *
        (W : Matrix r r ℂ)ᴴ := by
  let m := Fintype.card n
  let k := Fintype.card r
  let en : n ≃ Fin m := Fintype.equivFin n
  let er : r ≃ Fin k := Fintype.equivFin r
  obtain ⟨U₀, W₀, σ, hFull, hσ⟩ := Matrix.exists_unitary_full_svd (Matrix.reindex en er V)
  obtain ⟨hnonneg, hanti, hV'⟩ := (Matrix.isUnitaryFullSVD_iff).mp hFull
  refine ⟨reindexUnitary en.symm U₀, reindexUnitary er.symm W₀, en, er, σ,
    hnonneg, hanti, hσ, ?_⟩
  have hV_re : V = Matrix.reindex en.symm er.symm (Matrix.reindex en er V) := by
    ext i j; simp [Matrix.reindex_apply]
  have hU₀ : (U₀ : Matrix (Fin m) (Fin m) ℂ) * Matrix.rectDiagMatrix (fun i ↦ (σ i : ℂ)) *
      (W₀ : Matrix (Fin k) (Fin k) ℂ)ᴴ = Matrix.reindex en er V := hV'.symm
  calc V
      = Matrix.reindex en.symm er.symm (Matrix.reindex en er V) := hV_re
    _ = (((U₀ : Matrix (Fin m) (Fin m) ℂ) * Matrix.rectDiagMatrix (fun i ↦ (σ i : ℂ))) *
          (W₀ : Matrix (Fin k) (Fin k) ℂ)ᴴ).submatrix en er := by
        rw [← hU₀, Matrix.reindex_apply]; rfl
    _ = ((U₀ : Matrix (Fin m) (Fin m) ℂ) *
          Matrix.rectDiagMatrix (fun i ↦ (σ i : ℂ))).submatrix en er *
          ((W₀ : Matrix (Fin k) (Fin k) ℂ)ᴴ).submatrix er er :=
        (Matrix.submatrix_mul_equiv ((U₀ : Matrix (Fin m) (Fin m) ℂ) *
          Matrix.rectDiagMatrix (fun i ↦ (σ i : ℂ)))
          (W₀ : Matrix (Fin k) (Fin k) ℂ)ᴴ en er er).symm
    _ = (U₀ : Matrix (Fin m) (Fin m) ℂ).submatrix en en *
          (Matrix.rectDiagMatrix (fun i ↦ (σ i : ℂ))).submatrix en er *
          ((W₀ : Matrix (Fin k) (Fin k) ℂ).submatrix er er)ᴴ := by
        rw [← Matrix.submatrix_mul_equiv (U₀ : Matrix (Fin m) (Fin m) ℂ)
          (Matrix.rectDiagMatrix (fun i ↦ (σ i : ℂ))) en en er, Matrix.conjTranspose_submatrix]
    _ = (reindexUnitary en.symm U₀ : Matrix n n ℂ) *
          Matrix.reindex en.symm er.symm (Matrix.rectDiagMatrix (fun i ↦ (σ i : ℂ))) *
          (reindexUnitary er.symm W₀ : Matrix r r ℂ)ᴴ := by
        simp only [reindexUnitary, Matrix.reindex_apply, Equiv.symm_symm]

/-- Truncated rectangular factor $V_\tau = U \, \Sigma_\tau \, W^*$ obtained by retaining only
singular values strictly exceeding threshold $\tau \ge 0$. -/
def svdTruncateFactor {n r : Type*} [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    (U : Matrix.unitaryGroup n ℂ) (W : Matrix.unitaryGroup r ℂ)
    (en : n ≃ Fin (Fintype.card n)) (er : r ≃ Fin (Fintype.card r))
    (σ : Fin (min (Fintype.card n) (Fintype.card r)) → ℝ) (τ : ℝ) : Matrix n r ℂ :=
  (U : Matrix n n ℂ) *
    Matrix.reindex en.symm er.symm
      (Matrix.rectDiagMatrix (fun i ↦ ((if τ < σ i then σ i else 0 : ℝ) : ℂ))) *
    (W : Matrix r r ℂ)ᴴ

/-- Spectral projector Kraus superoperator $\mathcal{T}_\tau(\rho) =
\sum_{i : e_n(i) < \min(|n|, |r|) \wedge \tau < \sigma(e_n(i))} P_i \rho P_i^*$ where
$P_i = U E_{ii} U^*$ are rank-1 orthogonal singular-vector projectors. -/
def svdTruncationMap {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (en : n ≃ Fin (Fintype.card n))
    (cardR : ℕ) (σ : Fin (min (Fintype.card n) cardR) → ℝ) (τ : ℝ) :
    Module.End ℂ (Matrix n n ℂ) :=
  krausJumpMap fun i : n ↦
    if h : (en i : ℕ) < min (Fintype.card n) cardR then
      if τ < σ ⟨(en i : ℕ), h⟩ then
        (U : Matrix n n ℂ) * Matrix.single i i 1 * (U : Matrix n n ℂ)ᴴ
      else 0
    else 0

/-- **Complete positivity of truncated SVD**: for every unitary frame $U$ and threshold $\tau$,
`svdTruncationMap` is a finite Kraus superoperator and hence completely positive. -/
theorem isCompletelyPositive_svdTruncationMap {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (en : n ≃ Fin (Fintype.card n))
    (cardR : ℕ) (σ : Fin (min (Fintype.card n) cardR) → ℝ) (τ : ℝ) :
    IsCompletelyPositive (svdTruncationMap U en cardR σ τ) :=
  isCompletelyPositive_krausJumpMap _

private theorem single_mul_diagonal_mul_single_conjTranspose {n : Type*} [Fintype n]
    [DecidableEq n] (i : n) (g : n → ℂ) :
    Matrix.single i i (1 : ℂ) * diagonal g * (Matrix.single i i (1 : ℂ))ᴴ =
      Matrix.single i i (g i) := by
  ext a b
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.single_apply, diagonal_apply]
  by_cases hai : a = i
  · subst hai
    rw [Finset.sum_eq_single a]
    · by_cases hbi : b = a <;> simp [hbi]
    · intro c _ hca; simp [Ne.symm hca]
    · exact fun hf ↦ absurd (Finset.mem_univ _) hf
  · simp [Ne.symm hai]

private theorem factorGram_unitary_mul_rectDiagMatrix {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r]
    (U : Matrix.unitaryGroup n ℂ) (W : Matrix.unitaryGroup r ℂ)
    (en : n ≃ Fin (Fintype.card n)) (er : r ≃ Fin (Fintype.card r))
    (s : Fin (min (Fintype.card n) (Fintype.card r)) → ℝ) :
    factorGram ((U : Matrix n n ℂ) *
        Matrix.reindex en.symm er.symm (Matrix.rectDiagMatrix (fun i ↦ (s i : ℂ))) *
        (W : Matrix r r ℂ)ᴴ) =
      (U : Matrix n n ℂ) *
        diagonal (fun i : n ↦
          if h : (en i : ℕ) < min (Fintype.card n) (Fintype.card r) then
            ((s ⟨(en i : ℕ), h⟩ ^ 2 : ℝ) : ℂ)
          else 0) *
        (U : Matrix n n ℂ)ᴴ := by
  have hW_unit : (W : Matrix r r ℂ)ᴴ * (W : Matrix r r ℂ) = 1 :=
    mem_unitaryGroup_iff'.mp W.2
  let S : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card r)) ℂ :=
    Matrix.rectDiagMatrix (fun i ↦ (s i : ℂ))
  have hmid :
      Matrix.reindex en.symm er.symm S * ((W : Matrix r r ℂ)ᴴ * (W : Matrix r r ℂ)) *
        (Matrix.reindex en.symm er.symm S)ᴴ =
      diagonal (fun i : n ↦
        if h : (en i : ℕ) < min (Fintype.card n) (Fintype.card r) then
          ((s ⟨(en i : ℕ), h⟩ ^ 2 : ℝ) : ℂ)
        else 0) := by
    rw [hW_unit, Matrix.mul_one, Matrix.reindex_apply, Matrix.conjTranspose_submatrix]
    change S.submatrix en er * Sᴴ.submatrix er en = _
    rw [Matrix.submatrix_mul_equiv S Sᴴ en er en]
    dsimp only [S]
    rw [Matrix.rectDiagMatrix_mul_conjTranspose, Matrix.submatrix_diagonal _ _ en.injective]
    congr 1; funext i; dsimp only [Function.comp_apply]
    by_cases h : (en i : ℕ) < min (Fintype.card n) (Fintype.card r)
    · rw [dite_eq_left h, dite_eq_left h]
      simp [RCLike.star_def, sq, ← Complex.ofReal_mul]
    · rw [dite_eq_right h, dite_eq_right h]
  rw [factorGram_def]
  calc ((U : Matrix n n ℂ) * Matrix.reindex en.symm er.symm S * (W : Matrix r r ℂ)ᴴ) *
          ((U : Matrix n n ℂ) * Matrix.reindex en.symm er.symm S * (W : Matrix r r ℂ)ᴴ)ᴴ
      = (U : Matrix n n ℂ) *
          (Matrix.reindex en.symm er.symm S * ((W : Matrix r r ℂ)ᴴ * (W : Matrix r r ℂ)) *
            (Matrix.reindex en.symm er.symm S)ᴴ) * (U : Matrix n n ℂ)ᴴ := by
        simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = _ := by rw [hmid]

private theorem unitary_conj_single_mul_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (i : n) (d : n → ℂ) :
    ((U : Matrix n n ℂ) * Matrix.single i i 1 * (U : Matrix n n ℂ)ᴴ) *
        ((U : Matrix n n ℂ) * diagonal d * (U : Matrix n n ℂ)ᴴ) *
        ((U : Matrix n n ℂ) * Matrix.single i i 1 * (U : Matrix n n ℂ)ᴴ)ᴴ =
      (U : Matrix n n ℂ) * Matrix.single i i (d i) * (U : Matrix n n ℂ)ᴴ := by
  have hU : (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 := mem_unitaryGroup_iff'.mp U.2
  calc _ = (U : Matrix n n ℂ) *
        (Matrix.single i i 1 * ((U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) *
          diagonal d * ((U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) *
          (Matrix.single i i 1)ᴴ) * (U : Matrix n n ℂ)ᴴ := by
        simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = (U : Matrix n n ℂ) * Matrix.single i i (d i) * (U : Matrix n n ℂ)ᴴ := by
        rw [hU, Matrix.mul_one, Matrix.mul_one, single_mul_diagonal_mul_single_conjTranspose]

/-- **Truncated SVD acts as a CP Kraus map on low-rank factors**: for $V = U \Sigma W^*$,
applying `svdTruncationMap` to $\rho = V V^*$ equals the truncated Gram matrix
$V_\tau V_\tau^*$. -/
theorem svdTruncationMap_apply_factorGram {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r]
    (U : Matrix.unitaryGroup n ℂ) (W : Matrix.unitaryGroup r ℂ)
    (en : n ≃ Fin (Fintype.card n)) (er : r ≃ Fin (Fintype.card r))
    (σ : Fin (min (Fintype.card n) (Fintype.card r)) → ℝ) (τ : ℝ) :
    svdTruncationMap U en (Fintype.card r) σ τ
        (factorGram ((U : Matrix n n ℂ) *
          Matrix.reindex en.symm er.symm (Matrix.rectDiagMatrix (fun i ↦ (σ i : ℂ))) *
          (W : Matrix r r ℂ)ᴴ)) =
      factorGram (svdTruncateFactor U W en er σ τ) := by
  rw [svdTruncationMap, svdTruncateFactor]
  change krausJumpMap _ (factorGram ((U : Matrix n n ℂ) *
      Matrix.reindex en.symm er.symm (Matrix.rectDiagMatrix (fun i ↦ (σ i : ℂ))) *
      (W : Matrix r r ℂ)ᴴ)) =
    factorGram ((U : Matrix n n ℂ) *
      Matrix.reindex en.symm er.symm (Matrix.rectDiagMatrix
        (fun i ↦ ((fun j ↦ if τ < σ j then σ j else 0) i : ℂ))) *
      (W : Matrix r r ℂ)ᴴ)
  rw [krausJumpMap_apply,
    factorGram_unitary_mul_rectDiagMatrix U W en er σ,
    factorGram_unitary_mul_rectDiagMatrix U W en er (fun j ↦ if τ < σ j then σ j else 0)]
  let d : n → ℂ := fun a ↦
    if ha : (en a : ℕ) < min (Fintype.card n) (Fintype.card r) then
      ((σ ⟨(en a : ℕ), ha⟩ ^ 2 : ℝ) : ℂ)
    else 0
  have hsum :
      (∑ i : n,
        (if h : (en i : ℕ) < min (Fintype.card n) (Fintype.card r) then
          if τ < σ ⟨(en i : ℕ), h⟩ then
            (U : Matrix n n ℂ) * Matrix.single i i 1 * (U : Matrix n n ℂ)ᴴ
          else 0
        else 0) *
        ((U : Matrix n n ℂ) * diagonal d * (U : Matrix n n ℂ)ᴴ) *
        (if h : (en i : ℕ) < min (Fintype.card n) (Fintype.card r) then
          if τ < σ ⟨(en i : ℕ), h⟩ then
            (U : Matrix n n ℂ) * Matrix.single i i 1 * (U : Matrix n n ℂ)ᴴ
          else 0
        else 0)ᴴ) =
      (U : Matrix n n ℂ) *
        (∑ i : n,
          if h : (en i : ℕ) < min (Fintype.card n) (Fintype.card r) then
            if τ < σ ⟨(en i : ℕ), h⟩ then
              Matrix.single i i (((σ ⟨(en i : ℕ), h⟩ ^ 2 : ℝ) : ℂ))
            else 0
          else 0) *
        (U : Matrix n n ℂ)ᴴ := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : (en i : ℕ) < min (Fintype.card n) (Fintype.card r)
    · rw [dite_eq_left h, dite_eq_left h]
      by_cases hτ : τ < σ ⟨(en i : ℕ), h⟩
      · simp only [hτ, ↓reduceIte, unitary_conj_single_mul_diagonal]
        dsimp only [d]; rw [dite_eq_left h]
      · simp [hτ]
    · simp [h]
  rw [hsum]
  congr 1; congr 1
  ext a b
  simp only [Matrix.sum_apply, diagonal_apply]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single a]
    · by_cases hlt : (en a : ℕ) < min (Fintype.card n) (Fintype.card r)
      · by_cases hτ : τ < σ ⟨(en a : ℕ), hlt⟩ <;> simp [hlt, hτ]
      · simp [hlt]
    · intro i _ hi
      split_ifs <;> simp [hi]
    · exact fun hf ↦ absurd (Finset.mem_univ _) hf
  · simp only [hab, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    split_ifs <;> simp [show ¬ (i = a ∧ i = b) from fun ⟨h1, h2⟩ ↦ hab (h1.symm.trans h2)]

/-- Discarded trace (nuclear-norm truncation error) $\mathrm{Tr}(\rho - \mathcal{T}_\tau(\rho))$
for a diagonalized positive semidefinite state $\rho = U D U^*$ with $D = \mathrm{diag}(\sigma_i^2)$
equals the sum of discarded squared singular values $\sum_{\sigma_i \le \tau} \sigma_i^2$. -/
theorem trace_sub_svdTruncationMap {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (en : n ≃ Fin (Fintype.card n))
    (cardR : ℕ) (σ : Fin (min (Fintype.card n) cardR) → ℝ) (τ : ℝ) :
    let D : Matrix n n ℂ :=
      diagonal fun i : n ↦
        if h : (en i : ℕ) < min (Fintype.card n) cardR then
          ((σ ⟨(en i : ℕ), h⟩ ^ 2 : ℝ) : ℂ)
        else 0
    let ρ : Matrix n n ℂ := (U : Matrix n n ℂ) * D * (U : Matrix n n ℂ)ᴴ
    (ρ - svdTruncationMap U en cardR σ τ ρ).trace =
      ∑ i : Fin (min (Fintype.card n) cardR),
        if ¬ (τ < σ i) then ((σ i ^ 2 : ℝ) : ℂ) else 0 := by
  dsimp only
  have hU_unit : (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 := mem_unitaryGroup_iff'.mp U.2
  let d : n → ℂ := fun i ↦
    if h : (en i : ℕ) < min (Fintype.card n) cardR then ((σ ⟨(en i : ℕ), h⟩ ^ 2 : ℝ) : ℂ) else 0
  have htr2 :
      (svdTruncationMap U en cardR σ τ
        ((U : Matrix n n ℂ) * diagonal d * (U : Matrix n n ℂ)ᴴ)).trace =
      ∑ i : n, if h : (en i : ℕ) < min (Fintype.card n) cardR then
          if τ < σ ⟨(en i : ℕ), h⟩ then ((σ ⟨(en i : ℕ), h⟩ ^ 2 : ℝ) : ℂ) else 0
        else 0 := by
    rw [svdTruncationMap, krausJumpMap_apply, trace_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hlt : (en i : ℕ) < min (Fintype.card n) cardR
    · rw [dite_eq_left hlt, dite_eq_left hlt]
      by_cases hτ : τ < σ ⟨(en i : ℕ), hlt⟩
      · simp only [hτ, ↓reduceIte, unitary_conj_single_mul_diagonal, trace_mul_cycle, hU_unit,
          Matrix.one_mul]
        dsimp only [d]; rw [dite_eq_left hlt]
        simp [Matrix.trace, Matrix.diag, Matrix.single_apply]
      · simp [hτ]
    · simp [hlt]
  rw [trace_sub, trace_mul_cycle, hU_unit, Matrix.one_mul, trace_diagonal]
  change (∑ i : n, d i) - _ = _
  rw [htr2, ← Finset.sum_sub_distrib, Fintype.sum_equiv en _ (fun j : Fin (Fintype.card n) ↦
      if h : (j : ℕ) < min (Fintype.card n) cardR then
        if ¬ (τ < σ ⟨(j : ℕ), h⟩) then ((σ ⟨(j : ℕ), h⟩ ^ 2 : ℝ) : ℂ) else 0
      else 0) (fun i ↦ by
        dsimp only [d]
        by_cases h : (en i : ℕ) < min (Fintype.card n) cardR
        · by_cases hτ : τ < σ ⟨(en i : ℕ), h⟩ <;> simp [h, hτ]
        · simp [h]),
    ← Finset.sum_subset (Finset.filter_subset
      (fun j : Fin (Fintype.card n) ↦ (j : ℕ) < min (Fintype.card n) cardR) Finset.univ)
      (fun j _ hj ↦ dite_eq_right
        (by simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hj))]
  exact Finset.sum_bij (fun j hj ↦ ⟨(j : ℕ), (Finset.mem_filter.mp hj).2⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ heq ↦ Fin.ext (Fin.mk.inj heq))
    (fun i _ ↦ ⟨Fin.castLE (min_le_left (Fintype.card n) cardR) i,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)
    (fun j hj ↦ dite_eq_left (Finset.mem_filter.mp hj).2)

/-- **Rank bound for SVD-truncated Gram matrices**: the truncated density matrix
$V_\tau V_\tau^*$ has rank at most the number of retained singular values strictly exceeding
$\tau$. -/
theorem rank_factorGram_svdTruncateFactor_le {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r]
    (U : Matrix.unitaryGroup n ℂ) (W : Matrix.unitaryGroup r ℂ)
    (en : n ≃ Fin (Fintype.card n)) (er : r ≃ Fin (Fintype.card r))
    (σ : Fin (min (Fintype.card n) (Fintype.card r)) → ℝ) (τ : ℝ) :
    (factorGram (svdTruncateFactor U W en er σ τ)).rank ≤
      (Finset.univ.filter
        (fun i : Fin (min (Fintype.card n) (Fintype.card r)) ↦ τ < σ i)).card := by
  classical
  rw [svdTruncateFactor]
  change (factorGram ((U : Matrix n n ℂ) *
      Matrix.reindex en.symm er.symm (Matrix.rectDiagMatrix
        (fun i ↦ ((fun j ↦ if τ < σ j then σ j else 0) i : ℂ))) *
      (W : Matrix r r ℂ)ᴴ)).rank ≤ _
  rw [factorGram_unitary_mul_rectDiagMatrix]
  let w : n → ℂ := fun i ↦
    if h : (en i : ℕ) < min (Fintype.card n) (Fintype.card r) then
      (((if τ < σ ⟨(en i : ℕ), h⟩ then σ ⟨(en i : ℕ), h⟩ else 0) ^ 2 : ℝ) : ℂ)
    else 0
  have hinj : Function.Injective (fun x : {i : n // w i ≠ 0} ↦
      (⟨⟨(en x.1 : ℕ), by
          by_contra h
          exact x.2 (by dsimp only [w]; exact dite_eq_right h)⟩,
        by
          have hxlt : (en x.1 : ℕ) < min (Fintype.card n) (Fintype.card r) := by
            by_contra h
            exact x.2 (by dsimp only [w]; exact dite_eq_right h)
          by_contra hτ
          exact x.2 (by dsimp only [w]; rw [dite_eq_left hxlt]; simp [hτ])⟩ :
        {j : Fin (min (Fintype.card n) (Fintype.card r)) // τ < σ j})) := by
    intro x y hxy
    have hval : (en x.1 : ℕ) = (en y.1 : ℕ) :=
      congrArg (fun z : {j : Fin (min (Fintype.card n) (Fintype.card r)) // τ < σ j} ↦
        (z.1 : ℕ)) hxy
    exact Subtype.ext (en.injective (Fin.ext hval))
  calc ((U : Matrix n n ℂ) * diagonal w * (U : Matrix n n ℂ)ᴴ).rank
      ≤ ((U : Matrix n n ℂ) * diagonal w).rank := rank_mul_le_left _ _
    _ ≤ (diagonal w).rank := rank_mul_le_right _ _
    _ = Fintype.card {i : n // w i ≠ 0} := rank_diagonal w
    _ ≤ Fintype.card {j : Fin (min (Fintype.card n) (Fintype.card r)) // τ < σ j} :=
        Fintype.card_le_of_injective _ hinj
    _ = (Finset.univ.filter
          (fun j : Fin (min (Fintype.card n) (Fintype.card r)) ↦ τ < σ j)).card :=
        Fintype.card_subtype _

/-- **Combined completely positive SVD truncation theorem (`Section 4`)**: for any rectangular
factor $V \in M_{n \times r}(\mathbb{C})$ and tolerance $\tau \in \mathbb{R}$, there exist a
unitary SVD $V = U \Sigma W^*$ with nonnegative nonincreasing singular values $\sigma$ matching
`(Matrix.toEuclideanLin (Matrix.reindex en er V)).singularValues`, a completely positive Kraus
superoperator $\mathcal{T}$, and a truncated factor $V_\tau \in M_{n \times r}(\mathbb{C})$
such that $\mathcal{T}(V V^*) = V_\tau V_\tau^*$, the discarded trace equals the sum of discarded
squared singular values, and $\mathrm{rank}(V_\tau V_\tau^*)$ is bounded by the count of retained
singular values strictly exceeding $\tau$. -/
theorem exists_cp_svdTruncation {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r] (V : Matrix n r ℂ) (τ : ℝ) :
    ∃ (U : Matrix.unitaryGroup n ℂ) (W : Matrix.unitaryGroup r ℂ)
      (en : n ≃ Fin (Fintype.card n)) (er : r ≃ Fin (Fintype.card r))
      (σ : Fin (min (Fintype.card n) (Fintype.card r)) → ℝ)
      (T : Module.End ℂ (Matrix n n ℂ)) (V_trunc : Matrix n r ℂ),
      (∀ i, 0 ≤ σ i) ∧ Antitone σ ∧
      (∀ i, σ i = (Matrix.toEuclideanLin (Matrix.reindex en er V)).singularValues i) ∧
      V = (U : Matrix n n ℂ) *
        Matrix.reindex en.symm er.symm (Matrix.rectDiagMatrix (fun i ↦ (σ i : ℂ))) *
        (W : Matrix r r ℂ)ᴴ ∧
      IsCompletelyPositive T ∧
      T (factorGram V) = factorGram V_trunc ∧
      (factorGram V - factorGram V_trunc).trace =
        (∑ i : Fin (min (Fintype.card n) (Fintype.card r)),
          if ¬ (τ < σ i) then ((σ i ^ 2 : ℝ) : ℂ) else 0) ∧
      (factorGram V_trunc).rank ≤
        (Finset.univ.filter
          (fun i : Fin (min (Fintype.card n) (Fintype.card r)) ↦ τ < σ i)).card := by
  obtain ⟨U, W, en, er, σ, hσ, hanti, hsing, hV⟩ := exists_unitary_full_svd_reindex V
  refine ⟨U, W, en, er, σ, svdTruncationMap U en (Fintype.card r) σ τ,
    svdTruncateFactor U W en er σ τ, hσ, hanti, hsing, hV,
    isCompletelyPositive_svdTruncationMap U en (Fintype.card r) σ τ, ?_, ?_,
    rank_factorGram_svdTruncateFactor_le U W en er σ τ⟩
  · rw [hV]
    exact svdTruncationMap_apply_factorGram U W en er σ τ
  · rw [hV, ← svdTruncationMap_apply_factorGram U W en er σ τ,
      factorGram_unitary_mul_rectDiagMatrix U W en er σ]
    exact trace_sub_svdTruncationMap U en (Fintype.card r) σ τ

/-- **Completely positive SVD truncation of factored NPI iterates (`Section 4`, eq. 548)**:
truncating the horizontally concatenated NPI factor $V^{n+1, k+1}$ at tolerance
$\tau = (\kappa \Delta t)^{k+2}$ yields a unitary SVD $V = U \Sigma W^*$ matching the singular
values of $V$, a completely positive superoperator $\mathcal{T}$, and a low-rank truncated factor
$V_{\mathrm{trunc}}$ satisfying $\mathcal{T}(\rho^{n+1, k+1}) = V_{\mathrm{trunc}}
V_{\mathrm{trunc}}^*$, the exact discarded-trace identity, positive semidefiniteness, and the
retained-singular-value rank bound. -/
theorem exists_cp_npiFactor_svdTruncation {n ι r₀ : Type*} [Fintype n] [DecidableEq n]
    [Fintype ι] [DecidableEq ι] [Fintype r₀] [DecidableEq r₀]
    {Nq : ℕ} {rStage : Fin Nq → Type*} [∀ j, Fintype (rStage j)] [∀ j, DecidableEq (rStage j)]
    {dt : ℝ} (hdt : 0 ≤ dt) (Q : Quadrature.UnitRule Nq)
    (hQ : ∀ j : Fin Nq, 0 ≤ Q.weights j) (L : ι → Matrix n n ℂ)
    (Uhom : Matrix n n ℂ) (Uquad : Fin Nq → Matrix n n ℂ)
    (V₀ : Matrix n r₀ ℂ) (Vstage : (j : Fin Nq) → Matrix n (rStage j) ℂ) (κ : ℝ) (k : ℕ) :
    let colIdx := r₀ ⊕ Σ j : Fin Nq, ι × rStage j
    let V := npiFactorConcat dt Q L Uhom Uquad V₀ Vstage
    let τ : ℝ := (κ * dt) ^ (k + 2)
    ∃ (U : Matrix.unitaryGroup n ℂ) (W : Matrix.unitaryGroup colIdx ℂ)
      (en : n ≃ Fin (Fintype.card n)) (er : colIdx ≃ Fin (Fintype.card colIdx))
      (σ : Fin (min (Fintype.card n) (Fintype.card colIdx)) → ℝ)
      (T : Module.End ℂ (Matrix n n ℂ)) (V_trunc : Matrix n colIdx ℂ),
      (∀ i, 0 ≤ σ i) ∧ Antitone σ ∧
      (∀ i, σ i = (Matrix.toEuclideanLin (Matrix.reindex en er V)).singularValues i) ∧
      V = (U : Matrix n n ℂ) *
        Matrix.reindex en.symm er.symm (Matrix.rectDiagMatrix (fun i ↦ (σ i : ℂ))) *
        (W : Matrix colIdx colIdx ℂ)ᴴ ∧
      IsCompletelyPositive T ∧
      T (factorGram V) = factorGram V_trunc ∧
      T (npiStageUpdate dt Q L Uhom Uquad (fun j ↦ factorGram (Vstage j)) (factorGram V₀)) =
        factorGram V_trunc ∧
      (factorGram V - factorGram V_trunc).trace =
        (∑ i : Fin (min (Fintype.card n) (Fintype.card colIdx)),
          if ¬ (τ < σ i) then ((σ i ^ 2 : ℝ) : ℂ) else 0) ∧
      (factorGram V_trunc).PosSemidef ∧
      (factorGram V_trunc).rank ≤
        (Finset.univ.filter
          (fun i : Fin (min (Fintype.card n) (Fintype.card colIdx)) ↦ τ < σ i)).card := by
  dsimp only
  obtain ⟨U, W, en, er, σ, T, V_trunc, hσ, hanti, hsing, hV, hCP, hGram, hTr, hRank⟩ :=
    exists_cp_svdTruncation (npiFactorConcat dt Q L Uhom Uquad V₀ Vstage) ((κ * dt) ^ (k + 2))
  refine ⟨U, W, en, er, σ, T, V_trunc, hσ, hanti, hsing, hV, hCP, hGram, ?_, hTr,
    posSemidef_factorGram V_trunc, hRank⟩
  rwa [← factorGram_npiFactorConcat hdt Q hQ]

/-- Horizontal block concatenation
$[V_0 \mid \cdots \mid V_{G-1}] \in M_{n \times \Sigma_g r(g)}(\mathbb{C})$ of $G$
heterogeneous rectangular column-group factors $V_g \in M_{n \times r(g)}(\mathbb{C})$. -/
def blockRowConcat {n : Type*} {G : ℕ} {r : Fin G → Type*}
    (V : (g : Fin G) → Matrix n (r g) ℂ) :
    Matrix n (Σ g : Fin G, r g) ℂ :=
  Matrix.of fun i p ↦ V p.1 i p.2

/-- **Column-grouped factor Gram identity**: the Gram matrix of a horizontal block concatenation
$[V_0 \mid \cdots \mid V_{G-1}]$ is the sum of the group Gram matrices $\sum_g V_g V_g^*$. -/
theorem factorGram_blockRowConcat {n : Type*} {G : ℕ} {r : Fin G → Type*}
    [∀ g, Fintype (r g)] (V : (g : Fin G) → Matrix n (r g) ℂ) :
    factorGram (blockRowConcat V) = ∑ g : Fin G, factorGram (V g) := by
  ext i k
  simp [factorGram_def, blockRowConcat, Matrix.mul_apply, conjTranspose_apply,
    Matrix.sum_apply, Fintype.sum_sigma]

/-- **Hierarchical / grouped truncated SVD superoperator** (Section 4, line 550): given a
decomposition into $G$ column-group CP maps $\Phi_g$ and group SVD truncation maps
$\mathcal{T}_g$, the combined map $\rho \mapsto \sum_{g=1}^G \mathcal{T}_g(\Phi_g(\rho))$
remains completely positive. -/
def hierarchicalSVDTruncation {n : Type*} {G : ℕ}
    (T : Fin G → Module.End ℂ (Matrix n n ℂ))
    (Φ : Fin G → Module.End ℂ (Matrix n n ℂ)) :
    Module.End ℂ (Matrix n n ℂ) :=
  ∑ g : Fin G, T g ∘ₗ Φ g

/-- Applying `hierarchicalSVDTruncation T Φ` to a state $\rho$ whose group-wise CP updates satisfy
$\Phi_g(\rho) = V_g V_g^*$ agrees with summing the group-wise truncations $\mathcal{T}_g(V_g
V_g^*)$, while the un-truncated sum equals the Gram matrix of the horizontally concatenated block
factor `blockRowConcat V`. -/
theorem hierarchicalSVDTruncation_apply_factorGram {n : Type*} {G : ℕ} {r : Fin G → Type*}
    [∀ g, Fintype (r g)] (T Φ : Fin G → Module.End ℂ (Matrix n n ℂ))
    (V : (g : Fin G) → Matrix n (r g) ℂ) (ρ : Matrix n n ℂ)
    (hΦV : ∀ g, Φ g ρ = factorGram (V g)) :
    (∑ g : Fin G, Φ g ρ = factorGram (blockRowConcat V)) ∧
      hierarchicalSVDTruncation T Φ ρ = ∑ g : Fin G, T g (factorGram (V g)) := by
  refine ⟨?_, ?_⟩
  · rw [factorGram_blockRowConcat]
    exact Finset.sum_congr rfl fun g _ ↦ hΦV g
  · simp only [hierarchicalSVDTruncation, LinearMap.sum_apply, LinearMap.comp_apply]
    exact Finset.sum_congr rfl fun g _ ↦ by rw [hΦV g]

/-- **Complete positivity of hierarchical column-group SVD truncation**: if every group map
$\Phi_g$ and group truncation superoperator $\mathcal{T}_g$ is completely positive, then
`hierarchicalSVDTruncation T Φ` is completely positive. -/
theorem isCompletelyPositive_hierarchicalSVDTruncation {n : Type*} [Fintype n] {G : ℕ}
    {T Φ : Fin G → Module.End ℂ (Matrix n n ℂ)}
    (hT : ∀ g, IsCompletelyPositive (T g))
    (hΦ : ∀ g, IsCompletelyPositive (Φ g)) :
    IsCompletelyPositive (hierarchicalSVDTruncation T Φ) := by
  rw [hierarchicalSVDTruncation]
  refine Finset.sum_induction _ IsCompletelyPositive (fun _ _ h₁ h₂ ↦ h₁.add h₂)
    isCompletelyPositive_zero fun g _ ↦ (hT g).comp (hΦ g)

/-- Composing a hierarchical group-wise SVD truncation with a final outer completely positive
truncation map $\mathcal{T}_{\mathrm{outer}}$ preserves complete positivity. -/
theorem isCompletelyPositive_comp_hierarchicalSVDTruncation {n : Type*} [Fintype n] {G : ℕ}
    {T_outer : Module.End ℂ (Matrix n n ℂ)} {T Φ : Fin G → Module.End ℂ (Matrix n n ℂ)}
    (hT_outer : IsCompletelyPositive T_outer)
    (hT : ∀ g, IsCompletelyPositive (T g))
    (hΦ : ∀ g, IsCompletelyPositive (Φ g)) :
    IsCompletelyPositive (T_outer ∘ₗ hierarchicalSVDTruncation T Φ) :=
  hT_outer.comp (isCompletelyPositive_hierarchicalSVDTruncation hT hΦ)

/-- **CPTP density-matrix preservation under trace renormalization of hierarchical SVD**:
applying `traceRenormalize` to any nonzero output of `hierarchicalSVDTruncation T Φ` on a
positive semidefinite state yields a valid quantum density matrix. -/
theorem isDensityMatrix_traceRenormalize_hierarchicalSVD {n : Type*} [Fintype n] {G : ℕ}
    {T Φ : Fin G → Module.End ℂ (Matrix n n ℂ)}
    (hT : ∀ g, IsCompletelyPositive (T g))
    (hΦ : ∀ g, IsCompletelyPositive (Φ g))
    {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef)
    (hne : hierarchicalSVDTruncation T Φ ρ ≠ 0) :
    (traceRenormalize (hierarchicalSVDTruncation T Φ ρ)).IsDensityMatrix :=
  isDensityMatrix_traceRenormalize
    ((isCompletelyPositive_hierarchicalSVDTruncation hT hΦ).posSemidef hρ) hne

/-- **CPTP density-matrix preservation after outer SVD truncation and trace renormalization**:
composing `hierarchicalSVDTruncation T Φ` with an outer completely positive truncation map
$\mathcal{T}_{\mathrm{outer}}$ and trace-renormalizing any nonzero output produces a valid quantum
density matrix. -/
theorem isDensityMatrix_traceRenormalize_comp_hierarchicalSVD {n : Type*} [Fintype n] {G : ℕ}
    {T_outer : Module.End ℂ (Matrix n n ℂ)} {T Φ : Fin G → Module.End ℂ (Matrix n n ℂ)}
    (hT_outer : IsCompletelyPositive T_outer)
    (hT : ∀ g, IsCompletelyPositive (T g))
    (hΦ : ∀ g, IsCompletelyPositive (Φ g))
    {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef)
    (hne : T_outer (hierarchicalSVDTruncation T Φ ρ) ≠ 0) :
    (traceRenormalize (T_outer (hierarchicalSVDTruncation T Φ ρ))).IsDensityMatrix :=
  isDensityMatrix_traceRenormalize
    ((isCompletelyPositive_comp_hierarchicalSVDTruncation hT_outer hT hΦ).posSemidef hρ) hne

private theorem rank_add_le {n m : Type*} [Fintype m] (A B : Matrix n m ℂ) :
    (A + B).rank ≤ A.rank + B.rank := by
  change Module.finrank ℂ (LinearMap.range (A + B).mulVecLin) ≤
    Module.finrank ℂ (LinearMap.range A.mulVecLin) +
      Module.finrank ℂ (LinearMap.range B.mulVecLin)
  rw [Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le A.mulVecLin B.mulVecLin)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

private theorem rank_sum_le {n m ι : Type*} [Fintype m] (s : Finset ι)
    (A : ι → Matrix n m ℂ) :
    (∑ g ∈ s, A g).rank ≤ ∑ g ∈ s, (A g).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert g s hgs ih =>
      rw [Finset.sum_insert hgs, Finset.sum_insert hgs]
      exact (rank_add_le (A g) (∑ x ∈ s, A x)).trans (Nat.add_le_add_left ih _)

/-- **Concrete SVD-operator instantiation of hierarchical column-group truncation (`Section 4`)**:
given completely positive group maps $\Phi_g$ satisfying $\Phi_g(\rho) = V_g V_g^*$ for
heterogeneous column blocks $V_g \in M_{n \times r(g)}(\mathbb{C})$ and group tolerances
$\tau_g$, instantiating `hierarchicalSVDTruncation` with the concrete spectral Kraus maps
`svdTruncationMap` preserves complete positivity, reproduces the concatenated truncated Gram matrix
`factorGram (blockRowConcat V_trunc)`, and satisfies both per-group and summed rank bounds. -/
theorem exists_cp_hierarchicalSVDTruncation_svdWitness {n : Type*} [Fintype n] [DecidableEq n]
    {G : ℕ} {r : Fin G → Type*} [∀ g, Fintype (r g)] [∀ g, DecidableEq (r g)]
    {Φ : Fin G → Module.End ℂ (Matrix n n ℂ)} (hΦ : ∀ g, IsCompletelyPositive (Φ g))
    (ρ : Matrix n n ℂ) (V : (g : Fin G) → Matrix n (r g) ℂ)
    (hΦV : ∀ g, Φ g ρ = factorGram (V g)) (τ : Fin G → ℝ) :
    ∃ (U : (g : Fin G) → Matrix.unitaryGroup n ℂ)
      (W : (g : Fin G) → Matrix.unitaryGroup (r g) ℂ)
      (en : (g : Fin G) → n ≃ Fin (Fintype.card n))
      (er : (g : Fin G) → r g ≃ Fin (Fintype.card (r g)))
      (σ : (g : Fin G) → Fin (min (Fintype.card n) (Fintype.card (r g))) → ℝ)
      (V_trunc : (g : Fin G) → Matrix n (r g) ℂ),
      let T : Fin G → Module.End ℂ (Matrix n n ℂ) :=
        fun g ↦ svdTruncationMap (U g) (en g) (Fintype.card (r g)) (σ g) (τ g)
      (∀ g i, 0 ≤ σ g i) ∧ (∀ g, Antitone (σ g)) ∧
      (∀ g i, σ g i =
        (Matrix.toEuclideanLin (Matrix.reindex (en g) (er g) (V g))).singularValues i) ∧
      (∀ g, V g = (U g : Matrix n n ℂ) *
        Matrix.reindex (en g).symm (er g).symm
          (Matrix.rectDiagMatrix (fun i ↦ (σ g i : ℂ))) *
        (W g : Matrix (r g) (r g) ℂ)ᴴ) ∧
      (∀ g, IsCompletelyPositive (T g)) ∧
      IsCompletelyPositive (hierarchicalSVDTruncation T Φ) ∧
      (∑ g : Fin G, Φ g ρ = factorGram (blockRowConcat V)) ∧
      hierarchicalSVDTruncation T Φ ρ = factorGram (blockRowConcat V_trunc) ∧
      (factorGram (blockRowConcat V_trunc)).PosSemidef ∧
      (∀ g, (factorGram (V_trunc g)).rank ≤
        (Finset.univ.filter
          (fun i : Fin (min (Fintype.card n) (Fintype.card (r g))) ↦ τ g < σ g i)).card) ∧
      (factorGram (blockRowConcat V_trunc)).rank ≤
        ∑ g : Fin G, (Finset.univ.filter
          (fun i : Fin (min (Fintype.card n) (Fintype.card (r g))) ↦ τ g < σ g i)).card := by
  choose U W en er σ hσ_nonneg hσ_anti hσ_eq hV using
    fun g ↦ exists_unitary_full_svd_reindex (V g)
  let V_trunc : (g : Fin G) → Matrix n (r g) ℂ :=
    fun g ↦ svdTruncateFactor (U g) (W g) (en g) (er g) (σ g) (τ g)
  let T : Fin G → Module.End ℂ (Matrix n n ℂ) :=
    fun g ↦ svdTruncationMap (U g) (en g) (Fintype.card (r g)) (σ g) (τ g)
  have hT : ∀ g, IsCompletelyPositive (T g) := fun g ↦
    isCompletelyPositive_svdTruncationMap (U g) (en g) (Fintype.card (r g)) (σ g) (τ g)
  have hRank_g : ∀ g, (factorGram (V_trunc g)).rank ≤
      (Finset.univ.filter
        (fun i : Fin (min (Fintype.card n) (Fintype.card (r g))) ↦ τ g < σ g i)).card :=
    fun g ↦ rank_factorGram_svdTruncateFactor_le (U g) (W g) (en g) (er g) (σ g) (τ g)
  refine ⟨U, W, en, er, σ, V_trunc, hσ_nonneg, hσ_anti, hσ_eq, hV, hT,
    isCompletelyPositive_hierarchicalSVDTruncation hT hΦ, ?_, ?_,
    posSemidef_factorGram (blockRowConcat V_trunc), hRank_g, ?_⟩
  · exact (hierarchicalSVDTruncation_apply_factorGram T Φ V ρ hΦV).1
  · rw [(hierarchicalSVDTruncation_apply_factorGram T Φ V ρ hΦV).2, factorGram_blockRowConcat]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [hV g]
    exact svdTruncationMap_apply_factorGram (U g) (W g) (en g) (er g) (σ g) (τ g)
  · rw [factorGram_blockRowConcat]
    exact (rank_sum_le Finset.univ (fun g ↦ factorGram (V_trunc g))).trans
      (Finset.sum_le_sum fun g _ ↦ hRank_g g)

end TruncatedSVD

/-! ### Section 5: Multi-Transmon / Cavity Models and Exact Two-Qubit Analytical Solution -/

section CompositeTransmonAndTwoQubit

/-- Subsystem lowering operator $a_k$ acting on subsystem $k \in \mathrm{Fin}\,Q$ of a
heterogeneous $Q$-oscillator composite Hilbert space $(\forall m : \mathrm{Fin}\,Q,\,
\mathrm{Fin}\,d_m)$, lifted from `QuantumInformation.bosonAnnihilate (d k)`. -/
def subsystemLowering {Q : ℕ} (d : Fin Q → ℕ) (k : Fin Q) :
    Matrix (∀ m : Fin Q, Fin (d m)) (∀ m : Fin Q, Fin (d m)) ℂ :=
  Matrix.subsystemLift (α := fun m ↦ Fin (d m)) k (QuantumInformation.bosonAnnihilate (d k))

theorem subsystemLowering_def {Q : ℕ} (d : Fin Q → ℕ) (k : Fin Q) :
    subsystemLowering d k =
      Matrix.subsystemLift (α := fun m ↦ Fin (d m)) k
        (QuantumInformation.bosonAnnihilate (d k)) := rfl

/-- Distinct-subsystem lowering operators commute: $a_k a_l = a_l a_k$ for $k \ne l$. -/
theorem subsystemLowering_comm {Q : ℕ} (d : Fin Q → ℕ) {k l : Fin Q} (hkl : k ≠ l) :
    subsystemLowering d k * subsystemLowering d l =
      subsystemLowering d l * subsystemLowering d k :=
  (Matrix.commute_subsystemLift_of_ne (α := fun m ↦ Fin (d m)) hkl
    (QuantumInformation.bosonAnnihilate (d k))
    (QuantumInformation.bosonAnnihilate (d l))).eq

/-- Distinct-subsystem raising and lowering operators commute: $a_k^* a_l = a_l a_k^*$ for
$k \ne l$. -/
theorem subsystemLowering_conjTranspose_comm {Q : ℕ} (d : Fin Q → ℕ) {k l : Fin Q} (hkl : k ≠ l) :
    (subsystemLowering d k)ᴴ * subsystemLowering d l =
      subsystemLowering d l * (subsystemLowering d k)ᴴ := by
  simp only [subsystemLowering, ← Matrix.subsystemLift_conjTranspose]
  exact (Matrix.commute_subsystemLift_of_ne (α := fun m ↦ Fin (d m)) hkl
    (QuantumInformation.bosonAnnihilate (d k))ᴴ
    (QuantumInformation.bosonAnnihilate (d l))).eq

private theorem subsystemLift_transmonHamiltonian_eq_ladder {Q : ℕ} (d : Fin Q → ℕ)
    (k : Fin Q) (ωk ξk : ℝ) :
    let ak := subsystemLowering d k
    let nk := akᴴ * ak
    Matrix.subsystemLift (α := fun m ↦ Fin (d m)) k
        (QuantumInformation.transmonHamiltonian (d k) ωk ξk) =
      (ωk : ℂ) • nk - ((ξk / 2 : ℝ) : ℂ) • (akᴴ * akᴴ * ak * ak) := by
  dsimp only
  rw [QuantumInformation.transmonHamiltonian_def, Matrix.subsystemLift_sub,
    Matrix.subsystemLift_smul, Matrix.subsystemLift_smul,
    QuantumInformation.bosonNumber_def, QuantumInformation.bosonSelfKerr_def,
    ← QuantumInformation.conjTranspose_bosonAnnihilate]
  simp only [subsystemLowering, Matrix.subsystemLift_mul, Matrix.subsystemLift_conjTranspose]

/-- Time-independent multi-transmon / cavity drift Hamiltonian $H_d$ in Section 5 (eq. 555)
with heterogeneous subsystem dimensions $d : \mathrm{Fin}\,Q \to \mathbb{N}$ and canonical on-site
terms lifted from `QuantumInformation.transmonHamiltonian`. -/
def transmonDriftHam {Q : ℕ} (d : Fin Q → ℕ) (ω ξ : Fin Q → ℝ)
    (J χ : Fin Q → Fin Q → ℝ) :
    Matrix (∀ m : Fin Q, Fin (d m)) (∀ m : Fin Q, Fin (d m)) ℂ :=
  ∑ k : Fin Q,
    let ak := subsystemLowering d k
    let nk := akᴴ * ak
    Matrix.subsystemLift (α := fun m ↦ Fin (d m)) k
        (QuantumInformation.transmonHamiltonian (d k) (ω k) (ξ k)) +
      ∑ l ∈ Finset.univ.filter (fun l : Fin Q ↦ k < l),
        let al := subsystemLowering d l
        ((J k l : ℝ) : ℂ) • (akᴴ * al + ak * alᴴ) -
          ((χ k l : ℝ) : ℂ) • (nk * (alᴴ * al))

/-- Ladder expansion of `transmonDriftHam`: the lifted `QuantumInformation.transmonHamiltonian`
on-site terms agree identically with
$\omega_k a_k^* a_k - \frac{\xi_k}{2} a_k^* a_k^* a_k a_k$. -/
theorem transmonDriftHam_eq_ladder {Q : ℕ} (d : Fin Q → ℕ) (ω ξ : Fin Q → ℝ)
    (J χ : Fin Q → Fin Q → ℝ) :
    transmonDriftHam d ω ξ J χ =
      ∑ k : Fin Q,
        let ak := subsystemLowering d k
        let nk := akᴴ * ak
        (ω k : ℂ) • nk - ((ξ k / 2 : ℝ) : ℂ) • (akᴴ * akᴴ * ak * ak) +
          ∑ l ∈ Finset.univ.filter (fun l : Fin Q ↦ k < l),
            let al := subsystemLowering d l
            ((J k l : ℝ) : ℂ) • (akᴴ * al + ak * alᴴ) -
              ((χ k l : ℝ) : ℂ) • (nk * (alᴴ * al)) := by
  rw [transmonDriftHam]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [subsystemLift_transmonHamiltonian_eq_ladder]

/-- External control Hamiltonian $H_c(t) = \sum_{k=0}^{Q-1} f^k(t)(a_k + a_k^*)$ in Section 5
(eq. 563). -/
def transmonControlHam {Q : ℕ} (d : Fin Q → ℕ) (f : Fin Q → ℝ → ℝ) (t : ℝ) :
    Matrix (∀ m : Fin Q, Fin (d m)) (∀ m : Fin Q, Fin (d m)) ℂ :=
  ∑ k : Fin Q,
    let ak := subsystemLowering d k
    ((f k t : ℝ) : ℂ) • (ak + akᴴ)

/-- Subsystem decay jump operator $\mathcal{L}_{1,k} = \frac{1}{\sqrt{T_1^k}} a_k$ (eq. 571). -/
def transmonDecayOp {Q : ℕ} (d : Fin Q → ℕ) (T₁ : Fin Q → ℝ) (k : Fin Q) :
    Matrix (∀ m : Fin Q, Fin (d m)) (∀ m : Fin Q, Fin (d m)) ℂ :=
  ((1 / Real.sqrt (T₁ k) : ℝ) : ℂ) • subsystemLowering d k

/-- Subsystem dephasing jump operator $\mathcal{L}_{2,k} = \frac{1}{\sqrt{T_2^k}} a_k^* a_k$
(eq. 571). -/
def transmonDephaseOp {Q : ℕ} (d : Fin Q → ℕ) (T₂ : Fin Q → ℝ) (k : Fin Q) :
    Matrix (∀ m : Fin Q, Fin (d m)) (∀ m : Fin Q, Fin (d m)) ℂ :=
  let ak := subsystemLowering d k
  ((1 / Real.sqrt (T₂ k) : ℝ) : ℂ) • (akᴴ * ak)

/-- Rotating-frame drift Hamiltonian $\tilde{H}_d(t)$ with rotation frequencies $\omega_k^r$ and
frequency differences $\eta_{kl} = \omega_k^r - \omega_l^r$ in Section 5 (eqs. 577–582). -/
def transmonRotatingDriftHam {Q : ℕ} (d : Fin Q → ℕ) (ω ωr ξ : Fin Q → ℝ)
    (J χ : Fin Q → Fin Q → ℝ) (t : ℝ) :
    Matrix (∀ m : Fin Q, Fin (d m)) (∀ m : Fin Q, Fin (d m)) ℂ :=
  ∑ k : Fin Q,
    let ak := subsystemLowering d k
    let nk := akᴴ * ak
    Matrix.subsystemLift (α := fun m ↦ Fin (d m)) k
        (QuantumInformation.transmonHamiltonian (d k) (ω k - ωr k) (ξ k)) -
      (∑ l ∈ Finset.univ.filter (fun l : Fin Q ↦ k < l),
        let al := subsystemLowering d l
        ((χ k l : ℝ) : ℂ) • (nk * (alᴴ * al))) +
      ∑ l ∈ Finset.univ.filter (fun l : Fin Q ↦ k < l),
        let al := subsystemLowering d l
        let ηkl := ωr k - ωr l
        ((J k l : ℝ) : ℂ) •
          (((Real.cos (ηkl * t) : ℝ) : ℂ) • (akᴴ * al + ak * alᴴ) +
            (Complex.I * ((Real.sin (ηkl * t) : ℝ) : ℂ)) • (akᴴ * al - ak * alᴴ))

/-- Ladder expansion of `transmonRotatingDriftHam`: the lifted
`QuantumInformation.transmonHamiltonian` on-site terms agree identically with
$(\omega_k - \omega_k^r) a_k^* a_k - \frac{\xi_k}{2} a_k^* a_k^* a_k a_k$. -/
theorem transmonRotatingDriftHam_eq_ladder {Q : ℕ} (d : Fin Q → ℕ) (ω ωr ξ : Fin Q → ℝ)
    (J χ : Fin Q → Fin Q → ℝ) (t : ℝ) :
    transmonRotatingDriftHam d ω ωr ξ J χ t =
      ∑ k : Fin Q,
        let ak := subsystemLowering d k
        let nk := akᴴ * ak
        ((ω k - ωr k : ℝ) : ℂ) • nk - ((ξ k / 2 : ℝ) : ℂ) • (akᴴ * akᴴ * ak * ak) -
          (∑ l ∈ Finset.univ.filter (fun l : Fin Q ↦ k < l),
            let al := subsystemLowering d l
            ((χ k l : ℝ) : ℂ) • (nk * (alᴴ * al))) +
          ∑ l ∈ Finset.univ.filter (fun l : Fin Q ↦ k < l),
            let al := subsystemLowering d l
            let ηkl := ωr k - ωr l
            ((J k l : ℝ) : ℂ) •
              (((Real.cos (ηkl * t) : ℝ) : ℂ) • (akᴴ * al + ak * alᴴ) +
                (Complex.I * ((Real.sin (ηkl * t) : ℝ) : ℂ)) • (akᴴ * al - ak * alᴴ)) := by
  rw [transmonRotatingDriftHam]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [subsystemLift_transmonHamiltonian_eq_ladder]

/-- Rotating-frame control Hamiltonian $\tilde{H}_c(t) =
\sum_{k=0}^{Q-1} (p^k(t)(a_k + a_k^*) + \mathrm{i} q^k(t)(a_k - a_k^*))$ in Section 5
(eq. 583). -/
def transmonRotatingControlHam {Q : ℕ} (d : Fin Q → ℕ) (p q : Fin Q → ℝ → ℝ) (t : ℝ) :
    Matrix (∀ m : Fin Q, Fin (d m)) (∀ m : Fin Q, Fin (d m)) ℂ :=
  ∑ k : Fin Q,
    let ak := subsystemLowering d k
    ((p k t : ℝ) : ℂ) • (ak + akᴴ) +
      (Complex.I * ((q k t : ℝ) : ℂ)) • (ak - akᴴ)

private theorem isHermitian_real_smul {ι : Type*} (c : ℝ) {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) : ((c : ℂ) • A).IsHermitian := by
  simp only [Matrix.IsHermitian, conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal]
  rw [hA.eq]

private theorem isHermitian_I_real_smul_skew {ι : Type*} (c : ℝ) {A : Matrix ι ι ℂ}
    (hA : Aᴴ = -A) : ((Complex.I * (c : ℂ)) • A).IsHermitian := by
  simp only [Matrix.IsHermitian, conjTranspose_smul, hA, star_mul', RCLike.star_def,
    Complex.conj_ofReal, Complex.conj_I, smul_neg, mul_neg, neg_smul, neg_neg, mul_comm]

private theorem isHermitian_sum {ι α : Type*} (s : Finset α) (f : α → Matrix ι ι ℂ)
    (hf : ∀ a ∈ s, (f a).IsHermitian) : (∑ a ∈ s, f a).IsHermitian := by
  simp only [Matrix.IsHermitian, conjTranspose_sum]
  exact Finset.sum_congr rfl fun a ha ↦ (hf a ha).eq

private theorem isHermitian_dipole_pair {Q : ℕ} (d : Fin Q → ℕ) {k l : Fin Q} (hkl : k ≠ l) :
    let ak := subsystemLowering d k
    let al := subsystemLowering d l
    (akᴴ * al + ak * alᴴ).IsHermitian := by
  dsimp only
  simp only [Matrix.IsHermitian, conjTranspose_add, conjTranspose_mul, conjTranspose_conjTranspose]
  rw [subsystemLowering_conjTranspose_comm d hkl.symm,
    ← subsystemLowering_conjTranspose_comm d hkl, add_comm]

private theorem conjTranspose_dipole_diff {Q : ℕ} (d : Fin Q → ℕ) {k l : Fin Q} (hkl : k ≠ l) :
    let ak := subsystemLowering d k
    let al := subsystemLowering d l
    (akᴴ * al - ak * alᴴ)ᴴ = -(akᴴ * al - ak * alᴴ) := by
  dsimp only
  simp only [conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose]
  rw [subsystemLowering_conjTranspose_comm d hkl.symm,
    ← subsystemLowering_conjTranspose_comm d hkl, neg_sub]

private theorem isHermitian_crossKerr {Q : ℕ} (d : Fin Q → ℕ) {k l : Fin Q} (hkl : k ≠ l) :
    let ak := subsystemLowering d k
    let al := subsystemLowering d l
    (akᴴ * ak * (alᴴ * al)).IsHermitian := by
  dsimp only
  have hn (m : Fin Q) : (subsystemLowering d m)ᴴ * subsystemLowering d m =
      Matrix.subsystemLift (α := fun j ↦ Fin (d j)) m
        (QuantumInformation.bosonNumber (d m)) := by
    simp only [subsystemLowering, QuantumInformation.bosonNumber_def,
      ← QuantumInformation.conjTranspose_bosonAnnihilate, Matrix.subsystemLift_mul,
      Matrix.subsystemLift_conjTranspose]
  rw [hn k, hn l, Matrix.IsHermitian, Matrix.conjTranspose_mul,
    ((QuantumInformation.bosonNumber_isHermitian (d k)).subsystemLift k).eq,
    ((QuantumInformation.bosonNumber_isHermitian (d l)).subsystemLift l).eq]
  exact (Matrix.commute_subsystemLift_of_ne (α := fun j ↦ Fin (d j)) hkl
    (QuantumInformation.bosonNumber (d k)) (QuantumInformation.bosonNumber (d l))).symm.eq

/-- The multi-transmon / cavity drift Hamiltonian `transmonDriftHam` is Hermitian for all real
parameters and heterogeneous subsystem dimensions `d : Fin Q → ℕ`. -/
theorem isHermitian_transmonDriftHam {Q : ℕ} (d : Fin Q → ℕ) (ω ξ : Fin Q → ℝ)
    (J χ : Fin Q → Fin Q → ℝ) :
    (transmonDriftHam d ω ξ J χ).IsHermitian := by
  refine isHermitian_sum Finset.univ _ fun k _ ↦ ?_
  refine ((QuantumInformation.transmonHamiltonian_isHermitian (d k) (ω k)
    (ξ k)).subsystemLift (α := fun m ↦ Fin (d m)) k).add ?_
  refine isHermitian_sum _ _ fun l hl ↦ ?_
  have hkl : k ≠ l := ne_of_lt (Finset.mem_filter.mp hl).2
  exact (isHermitian_real_smul (J k l) (isHermitian_dipole_pair d hkl)).sub
    (isHermitian_real_smul (χ k l) (isHermitian_crossKerr d hkl))

/-- The external control Hamiltonian `transmonControlHam` is Hermitian for all real control
functions, times, and heterogeneous subsystem dimensions `d : Fin Q → ℕ`. -/
theorem isHermitian_transmonControlHam {Q : ℕ} (d : Fin Q → ℕ) (f : Fin Q → ℝ → ℝ) (t : ℝ) :
    (transmonControlHam d f t).IsHermitian := by
  refine isHermitian_sum Finset.univ _ fun k _ ↦ isHermitian_real_smul (f k t) ?_
  simp [Matrix.IsHermitian, add_comm]

/-- The rotating-frame drift Hamiltonian `transmonRotatingDriftHam` is Hermitian for all real
parameters, times, and heterogeneous subsystem dimensions `d : Fin Q → ℕ`. -/
theorem isHermitian_transmonRotatingDriftHam {Q : ℕ} (d : Fin Q → ℕ) (ω ωr ξ : Fin Q → ℝ)
    (J χ : Fin Q → Fin Q → ℝ) (t : ℝ) :
    (transmonRotatingDriftHam d ω ωr ξ J χ t).IsHermitian := by
  refine isHermitian_sum Finset.univ _ fun k _ ↦ ?_
  refine (((QuantumInformation.transmonHamiltonian_isHermitian (d k) (ω k - ωr k)
    (ξ k)).subsystemLift (α := fun m ↦ Fin (d m)) k).sub ?_).add ?_
  · refine isHermitian_sum _ _ fun l hl ↦ ?_
    have hkl : k ≠ l := ne_of_lt (Finset.mem_filter.mp hl).2
    exact isHermitian_real_smul (χ k l) (isHermitian_crossKerr d hkl)
  · refine isHermitian_sum _ _ fun l hl ↦ ?_
    have hkl : k ≠ l := ne_of_lt (Finset.mem_filter.mp hl).2
    exact isHermitian_real_smul (J k l)
      ((isHermitian_real_smul _ (isHermitian_dipole_pair d hkl)).add
        (isHermitian_I_real_smul_skew _ (conjTranspose_dipole_diff d hkl)))

/-- The rotating-frame control Hamiltonian `transmonRotatingControlHam` is Hermitian for all real
quadrature controls, times, and heterogeneous subsystem dimensions `d : Fin Q → ℕ`. -/
theorem isHermitian_transmonRotatingControlHam {Q : ℕ} (d : Fin Q → ℕ) (p q : Fin Q → ℝ → ℝ)
    (t : ℝ) :
    (transmonRotatingControlHam d p q t).IsHermitian := by
  refine isHermitian_sum Finset.univ _ fun k _ ↦
    (isHermitian_real_smul (p k t) (by simp [Matrix.IsHermitian, add_comm])).add
      (isHermitian_I_real_smul_skew (q k t) (by simp))

/-! #### Section 5.1–5.2: Two-Qubit System and Heterogeneous Qudit-Cavity Witness -/

/-- Canonical binary index equivalence `(Fin 2 → Fin 2) ≃ Fin 4` mapping $|b_0 b_1\rangle$ to
$2 b_0 + b_1$. -/
def twoQubitEquiv : (Fin 2 → Fin 2) ≃ Fin 4 where
  toFun x := ⟨2 * (x 0).val + (x 1).val, by omega⟩
  invFun i := ![⟨i.val / 2, by omega⟩, ⟨i.val % 2, by omega⟩]
  left_inv x := by funext k; fin_cases k <;> ext <;> dsimp <;> omega
  right_inv i := by ext; dsimp; omega

/-- Two-qubit lowering operator $a_0 = a \otimes I$ on $\mathbb{C}^4$ (basis
$|00\rangle, |01\rangle, |10\rangle, |11\rangle$). -/
def twoQubitLowering0 : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of ![![0, 0, 1, 0], ![0, 0, 0, 1], ![0, 0, 0, 0], ![0, 0, 0, 0]]

/-- Two-qubit lowering operator $a_1 = I \otimes a$ on $\mathbb{C}^4$. -/
def twoQubitLowering1 : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of ![![0, 1, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, 0, 0]]

/-- Two-qubit dipole-dipole interaction Hamiltonian $H = J(a_0^* a_1 + a_0 a_1^*)$ in
Section 5.1 (`\label{sec:test1}`). -/
def twoQubitDipoleHam (J : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (J : ℂ) • (twoQubitLowering0ᴴ * twoQubitLowering1 + twoQubitLowering0 * twoQubitLowering1ᴴ)

/-- `twoQubitDipoleHam J` is Hermitian for every real coupling $J \in \mathbb{R}$. -/
theorem isHermitian_twoQubitDipoleHam (J : ℝ) : (twoQubitDipoleHam J).IsHermitian := by
  simp only [Matrix.IsHermitian, twoQubitDipoleHam, conjTranspose_smul, RCLike.star_def,
    Complex.conj_ofReal]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [twoQubitLowering0, twoQubitLowering1, Matrix.mul_apply, conjTranspose_apply,
      vecMul, dotProduct, Fin.sum_univ_four]

/-- Two-qubit decay jump operator $L_0 = \sqrt{\gamma} a_0$. -/
def twoQubitDecay0 (γ : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  ((Real.sqrt γ : ℝ) : ℂ) • twoQubitLowering0

/-- Two-qubit decay jump operator $L_1 = \sqrt{\gamma} a_1$. -/
def twoQubitDecay1 (γ : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  ((Real.sqrt γ : ℝ) : ℂ) • twoQubitLowering1

/-- **Section 5.0–5.1 bridge (`a_0`)**: under `twoQubitEquiv`, the $Q = 2, d = ![2, 2]$ subsystem
lowering operator `subsystemLowering (fun _ : Fin 2 ↦ 2) 0` coincides with `twoQubitLowering0`. -/
theorem reindex_subsystemLowering_zero :
    Matrix.reindex twoQubitEquiv twoQubitEquiv (subsystemLowering (fun _ : Fin 2 ↦ 2) 0) =
      twoQubitLowering0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.reindex_apply, twoQubitEquiv, subsystemLowering, Matrix.subsystemLift_apply,
      QuantumInformation.bosonAnnihilate_apply, twoQubitLowering0, Fin.forall_fin_two]

/-- **Section 5.0–5.1 bridge (`a_1`)**: under `twoQubitEquiv`, the $Q = 2, d = ![2, 2]$ subsystem
lowering operator `subsystemLowering (fun _ : Fin 2 ↦ 2) 1` coincides with `twoQubitLowering1`. -/
theorem reindex_subsystemLowering_one :
    Matrix.reindex twoQubitEquiv twoQubitEquiv (subsystemLowering (fun _ : Fin 2 ↦ 2) 1) =
      twoQubitLowering1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.reindex_apply, twoQubitEquiv, subsystemLowering, Matrix.subsystemLift_apply,
      QuantumInformation.bosonAnnihilate_apply, twoQubitLowering1, Fin.forall_fin_two]

/-- **Section 5.0–5.1 bridge (`H_d`)**: specializing the general multi-transmon drift Hamiltonian
`transmonDriftHam` to $Q = 2, d = ![2, 2]$, zero detuning and Kerr coefficients, and dipole
coupling $J$ recovers `twoQubitDipoleHam J` under `twoQubitEquiv`. -/
theorem reindex_transmonDriftHam_eq_twoQubitDipoleHam (J : ℝ) :
    Matrix.reindex twoQubitEquiv twoQubitEquiv
        (transmonDriftHam (fun _ : Fin 2 ↦ 2) 0 0 (fun _ _ ↦ J) 0) =
      twoQubitDipoleHam J := by
  have hdrift :
      transmonDriftHam (fun _ : Fin 2 ↦ 2) 0 0 (fun _ _ ↦ J) 0 =
        (J : ℂ) • ((subsystemLowering (fun _ : Fin 2 ↦ 2) 0)ᴴ *
            subsystemLowering (fun _ : Fin 2 ↦ 2) 1 +
          subsystemLowering (fun _ : Fin 2 ↦ 2) 0 *
            (subsystemLowering (fun _ : Fin 2 ↦ 2) 1)ᴴ) := by
    have hfilt0 : Finset.univ.filter (fun l : Fin 2 ↦ (0 : Fin 2) < l) = {1} := by decide
    have hfilt1 : Finset.univ.filter (fun l : Fin 2 ↦ (1 : Fin 2) < l) = ∅ := by decide
    simp [transmonDriftHam_eq_ladder, Fin.sum_univ_two, hfilt0, hfilt1]
  have hmul : ∀ A B : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ,
      Matrix.reindex twoQubitEquiv twoQubitEquiv (A * B) =
        Matrix.reindex twoQubitEquiv twoQubitEquiv A *
          Matrix.reindex twoQubitEquiv twoQubitEquiv B := fun A B ↦
    (Matrix.submatrix_mul_equiv A B twoQubitEquiv.symm twoQubitEquiv.symm
      twoQubitEquiv.symm).symm
  rw [hdrift, twoQubitDipoleHam]
  simp only [Matrix.reindex_apply, Matrix.submatrix_smul, Matrix.submatrix_add]
  change (J : ℂ) • (Matrix.reindex twoQubitEquiv twoQubitEquiv
      ((subsystemLowering (fun _ : Fin 2 ↦ 2) 0)ᴴ * subsystemLowering (fun _ : Fin 2 ↦ 2) 1) +
    Matrix.reindex twoQubitEquiv twoQubitEquiv
      (subsystemLowering (fun _ : Fin 2 ↦ 2) 0 * (subsystemLowering (fun _ : Fin 2 ↦ 2) 1)ᴴ)) = _
  rw [hmul, hmul]
  simp only [Matrix.reindex_apply, ← Matrix.conjTranspose_submatrix]
  change (J : ℂ) • ((Matrix.reindex twoQubitEquiv twoQubitEquiv
      (subsystemLowering (fun _ : Fin 2 ↦ 2) 0))ᴴ *
    Matrix.reindex twoQubitEquiv twoQubitEquiv (subsystemLowering (fun _ : Fin 2 ↦ 2) 1) +
    Matrix.reindex twoQubitEquiv twoQubitEquiv (subsystemLowering (fun _ : Fin 2 ↦ 2) 0) *
      (Matrix.reindex twoQubitEquiv twoQubitEquiv
        (subsystemLowering (fun _ : Fin 2 ↦ 2) 1))ᴴ) = _
  rw [reindex_subsystemLowering_zero, reindex_subsystemLowering_one]

/-- **Section 5.0–5.1 bridge (`L_0`)**: specializing `transmonDecayOp` to $Q = 2, d = ![2, 2]$
and half-life $T_1 = 1 / \gamma$ recovers `twoQubitDecay0 γ` under `twoQubitEquiv`. -/
theorem reindex_transmonDecayOp_zero (γ : ℝ) :
    Matrix.reindex twoQubitEquiv twoQubitEquiv
        (transmonDecayOp (fun _ : Fin 2 ↦ 2) (fun _ ↦ 1 / γ) 0) =
      twoQubitDecay0 γ := by
  simp only [transmonDecayOp, twoQubitDecay0, one_div, Real.sqrt_inv, inv_inv,
    Matrix.reindex_apply, submatrix_smul]
  exact congrArg (((Real.sqrt γ : ℝ) : ℂ) • ·) reindex_subsystemLowering_zero

/-- **Section 5.0–5.1 bridge (`L_1`)**: specializing `transmonDecayOp` to $Q = 2, d = ![2, 2]$
and half-life $T_1 = 1 / \gamma$ recovers `twoQubitDecay1 γ` under `twoQubitEquiv`. -/
theorem reindex_transmonDecayOp_one (γ : ℝ) :
    Matrix.reindex twoQubitEquiv twoQubitEquiv
        (transmonDecayOp (fun _ : Fin 2 ↦ 2) (fun _ ↦ 1 / γ) 1) =
      twoQubitDecay1 γ := by
  simp only [transmonDecayOp, twoQubitDecay1, one_div, Real.sqrt_inv, inv_inv,
    Matrix.reindex_apply, submatrix_smul]
  exact congrArg (((Real.sqrt γ : ℝ) : ℂ) • ·) reindex_subsystemLowering_one

/-- **Section 5.2 heterogeneous qudit-cavity witness (`d := ![3, 20]`)**: for the $3$-level qutrit
and $20$-level cavity system in Section 5.2 (Table `table:parameters_exp_1`), the distinct-subsystem
lowering operators commute, the cavity lowering operator acts nontrivially on level $|3\rangle$
(beyond the qubit/qutrit cutoff), and the drift and rotating-frame drift Hamiltonians are
Hermitian. -/
theorem quditCavity_heterogeneous_witness :
    let d : Fin 2 → ℕ := ![3, 20]
    let ω : Fin 2 → ℝ := ![4.41666, 6.84081]
    let ξ : Fin 2 → ℝ := ![0.23056, 0]
    let J : Fin 2 → Fin 2 → ℝ := 0
    let χ : Fin 2 → Fin 2 → ℝ := fun k l ↦ if k = 0 ∧ l = 1 then 0.001176 else 0
    let x₀ : ∀ m : Fin 2, Fin (d m) := fun m ↦ ⟨![0, 2] m, by fin_cases m <;> simp [d]⟩
    let x₁ : ∀ m : Fin 2, Fin (d m) := fun m ↦ ⟨![0, 3] m, by fin_cases m <;> simp [d]⟩
    d 0 ≠ d 1 ∧
    subsystemLowering d 0 * subsystemLowering d 1 =
      subsystemLowering d 1 * subsystemLowering d 0 ∧
    (subsystemLowering d 0)ᴴ * subsystemLowering d 1 =
      subsystemLowering d 1 * (subsystemLowering d 0)ᴴ ∧
    subsystemLowering d 1 x₀ x₁ = ((Real.sqrt 3 : ℝ) : ℂ) ∧
    (transmonDriftHam d ω ξ J χ).IsHermitian ∧
    (∀ t : ℝ, (transmonRotatingDriftHam d ω ω ξ J χ t).IsHermitian) := by
  dsimp only
  refine ⟨by decide, subsystemLowering_comm ![3, 20] (by decide : (0 : Fin 2) ≠ 1),
    subsystemLowering_conjTranspose_comm ![3, 20] (by decide : (0 : Fin 2) ≠ 1), ?_,
    isHermitian_transmonDriftHam ![3, 20] ![4.41666, 6.84081] ![0.23056, 0] 0
      (fun k l ↦ if k = 0 ∧ l = 1 then 0.001176 else 0),
    fun t ↦ isHermitian_transmonRotatingDriftHam ![3, 20] ![4.41666, 6.84081]
      ![4.41666, 6.84081] ![0.23056, 0] 0
      (fun k l ↦ if k = 0 ∧ l = 1 then 0.001176 else 0) t⟩
  rw [subsystemLowering, Matrix.subsystemLift_apply]
  split_ifs with h
  · simp [QuantumInformation.bosonAnnihilate_apply]
  · exact absurd (fun m hm ↦ by fin_cases m <;> first | exact absurd rfl hm | rfl) h

/-- Initial two-qubit pure excited state $\rho(0) = |10\rangle\langle 10|$. -/
def twoQubitState10 : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 0]]

/-- **Exact closed-form two-qubit analytical solution** $\rho(t)$ in Section 5.1
(`\label{sec:test1}`, lines 602–607). -/
def twoQubitExactSol (γ J t : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  let e : ℂ := ((Real.exp (-γ * t) : ℝ) : ℂ)
  let c : ℂ := ((Real.cos (2 * J * t) : ℝ) : ℂ)
  let s : ℂ := ((Real.sin (2 * J * t) : ℝ) : ℂ)
  Matrix.of ![
    ![1 - e, 0, 0, 0],
    ![0, e / 2 * (1 - c), -Complex.I * e / 2 * s, 0],
    ![0, Complex.I * e / 2 * s, e / 2 * (1 + c), 0],
    ![0, 0, 0, 0]]

/-- At $t = 0$, `twoQubitExactSol γ J 0 = twoQubitState10`. -/
@[simp]
theorem twoQubitExactSol_zero (γ J : ℝ) :
    twoQubitExactSol γ J 0 = twoQubitState10 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [twoQubitExactSol, twoQubitState10]; norm_num

private theorem gklsGenerator_twoQubitExactSol_eq {γ : ℝ} (hγ : 0 ≤ γ) (J t : ℝ) :
    let e : ℂ := ((Real.exp (-γ * t) : ℝ) : ℂ)
    let c : ℂ := ((Real.cos (2 * J * t) : ℝ) : ℂ)
    let s : ℂ := ((Real.sin (2 * J * t) : ℝ) : ℂ)
    gklsGenerator (twoQubitDipoleHam J) ![twoQubitDecay0 γ, twoQubitDecay1 γ]
        (twoQubitExactSol γ J t) =
      Matrix.of ![
        ![(γ : ℂ) * e, 0, 0, 0],
        ![0, -((γ : ℂ) * e) / 2 * (1 - c) + (J : ℂ) * e * s,
          Complex.I * (γ : ℂ) * e / 2 * s - Complex.I * (J : ℂ) * e * c, 0],
        ![0, -Complex.I * (γ : ℂ) * e / 2 * s + Complex.I * (J : ℂ) * e * c,
          -((γ : ℂ) * e) / 2 * (1 + c) - (J : ℂ) * e * s, 0],
        ![0, 0, 0, 0]] := by
  have hsq : ((Real.sqrt γ : ℝ) : ℂ) * ((Real.sqrt γ : ℝ) : ℂ) = (γ : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hγ]
  dsimp only
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [gklsGenerator_apply, twoQubitDipoleHam, twoQubitDecay0, twoQubitDecay1,
      twoQubitLowering0, twoQubitLowering1, twoQubitExactSol, Fin.sum_univ_two, Fin.sum_univ_four,
      Matrix.mul_apply, conjTranspose_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.reduceFinMk, Fin.isValue,
      RCLike.star_def, map_mul, map_zero, map_one, Complex.conj_ofReal,
      smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, sub_zero, zero_sub]
  · simp only [mul_assoc, mul_left_comm, mul_comm, hsq]; ring
  · simp only [mul_assoc, mul_left_comm, mul_comm, hsq]; ring_nf; rw [Complex.I_sq]; ring
  · simp only [mul_assoc, mul_left_comm, mul_comm, hsq]; ring
  · simp only [mul_assoc, mul_left_comm, mul_comm, hsq]; ring
  · simp only [mul_assoc, mul_left_comm, mul_comm, hsq]; ring_nf; rw [Complex.I_sq]; ring

/-- **Exact Lindblad ODE verification for the two-qubit benchmark (`Section 5.1`)**: for any
$\gamma \ge 0$ and $J \in \mathbb{R}$, `twoQubitExactSol γ J` solves the Lindblad master equation
$\rho'(t) = \mathcal{L}_{H, L}(\rho(t))$ at every $t \in \mathbb{R}$. -/
theorem hasDerivAt_twoQubitExactSol {γ : ℝ} (hγ : 0 ≤ γ) (J t : ℝ) :
    HasDerivAt (twoQubitExactSol γ J)
      (gklsGenerator (twoQubitDipoleHam J) ![twoQubitDecay0 γ, twoQubitDecay1 γ]
        (twoQubitExactSol γ J t)) t := by
  rw [gklsGenerator_twoQubitExactSol_eq hγ J t]
  have he : HasDerivAt (fun τ : ℝ ↦ ((Real.exp (-γ * τ) : ℝ) : ℂ))
      (((-γ) * Real.exp (-γ * t) : ℝ) : ℂ) t := by
    refine HasDerivAt.ofReal_comp ?_
    simpa only [neg_mul] using
      (((hasDerivAt_id' t).const_mul (-γ)).exp.congr_deriv (by ring) :
        HasDerivAt (fun τ : ℝ ↦ Real.exp ((-γ) * τ)) ((-γ) * Real.exp ((-γ) * t)) t)
  have hc : HasDerivAt (fun τ : ℝ ↦ ((Real.cos (2 * J * τ) : ℝ) : ℂ))
      (((-(2 * J)) * Real.sin (2 * J * t) : ℝ) : ℂ) t := by
    refine HasDerivAt.ofReal_comp ?_
    exact ((hasDerivAt_id' t).const_mul (2 * J)).cos.congr_deriv (by ring)
  have hs : HasDerivAt (fun τ : ℝ ↦ ((Real.sin (2 * J * τ) : ℝ) : ℂ))
      (((2 * J) * Real.cos (2 * J * t) : ℝ) : ℂ) t := by
    refine HasDerivAt.ofReal_comp ?_
    exact ((hasDerivAt_id' t).const_mul (2 * J)).sin.congr_deriv (by ring)
  refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
  fin_cases i <;> fin_cases j <;> try exact hasDerivAt_const t (0 : ℂ)
  · exact ((hasDerivAt_const t (1 : ℂ)).sub he).congr_deriv
      (by simp only [Matrix.of_apply]; push_cast; ring)
  · exact ((he.div_const 2).mul ((hasDerivAt_const t (1 : ℂ)).sub hc)).congr_deriv
      (by simp only [Matrix.of_apply, Pi.sub_apply]; push_cast; ring)
  · exact (((he.const_mul (-Complex.I)).div_const 2).mul hs).congr_deriv
      (by simp only [Matrix.of_apply]; push_cast; ring)
  · exact (((he.const_mul Complex.I).div_const 2).mul hs).congr_deriv
      (by simp only [Matrix.of_apply]; push_cast; ring)
  · exact ((he.div_const 2).mul ((hasDerivAt_const t (1 : ℂ)).add hc)).congr_deriv
      (by simp only [Matrix.of_apply, Pi.add_apply]; push_cast; ring)

/-- For all $\gamma \ge 0$, $J \in \mathbb{R}$, and $t \ge 0$, `twoQubitExactSol γ J t` is a
valid quantum density matrix. -/
theorem isDensityMatrix_twoQubitExactSol {γ : ℝ} (hγ : 0 ≤ γ) (J : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (twoQubitExactSol γ J t).IsDensityMatrix := by
  have hρ₀ : (twoQubitExactSol γ J 0).IsDensityMatrix := by
    rw [twoQubitExactSol_zero]
    have hpsd : twoQubitState10.PosSemidef := by
      have hsq : twoQubitState10 = twoQubitState10 * twoQubitState10ᴴ := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [twoQubitState10, Matrix.mul_apply, Fin.sum_univ_four]
      rw [hsq]
      exact posSemidef_self_mul_conjTranspose _
    exact isDensityMatrix_iff.mpr ⟨hpsd, by
      simp [twoQubitState10, Matrix.trace, Matrix.diag, Fin.sum_univ_four]⟩
  exact isDensityMatrix_of_hasDerivAt_gklsGenerator continuous_const
    (fun _ ↦ isHermitian_twoQubitDipoleHam J) ![twoQubitDecay0 γ, twoQubitDecay1 γ]
    (hasDerivAt_twoQubitExactSol hγ J) ht hρ₀

/-- **Low-rank property of the exact two-qubit solution**: for all $\gamma \ge 0$,
$J \in \mathbb{R}$, and $t \ge 0$, `twoQubitExactSol γ J t` factors explicitly as $V(t) V(t)^*$
with $V(t) \in M_{4 \times 2}(\mathbb{C})$ and hence has matrix rank at most $2$. -/
theorem rank_twoQubitExactSol_le_two {γ : ℝ} (hγ : 0 ≤ γ) (J : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (twoQubitExactSol γ J t).rank ≤ 2 := by
  let v₀ : ℂ := ((Real.sqrt (1 - Real.exp (-(γ * t))) : ℝ) : ℂ)
  let V : Matrix (Fin 4) (Fin 2) ℂ :=
    Matrix.of ![
      ![v₀, 0],
      ![0, ((Real.exp (-(γ * t) / 2) : ℝ) : ℂ) * ((Real.sin (J * t) : ℝ) : ℂ)],
      ![0, Complex.I * ((Real.exp (-(γ * t) / 2) : ℝ) : ℂ) * ((Real.cos (J * t) : ℝ) : ℂ)],
      ![0, 0]]
  have hv₀ : v₀ * (starRingEnd ℂ) v₀ = 1 - ((Real.exp (-(γ * t)) : ℝ) : ℂ) := by
    have hnonneg : 0 ≤ 1 - Real.exp (-(γ * t)) := by
      rw [sub_nonneg, Real.exp_le_one_iff]; nlinarith
    dsimp only [v₀]
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hnonneg,
      Complex.ofReal_sub, Complex.ofReal_one]
  have hexp : ((Real.exp (-(γ * t) / 2) : ℝ) : ℂ) * ((Real.exp (-(γ * t) / 2) : ℝ) : ℂ) =
      ((Real.exp (-(γ * t)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
  have hcos1 : 1 - ((Real.cos (2 * J * t) : ℝ) : ℂ) =
      2 * ((Real.sin (J * t) : ℝ) : ℂ) ^ 2 := by
    rw [show 2 * J * t = 2 * (J * t) by ring, Real.cos_two_mul', Complex.ofReal_sub,
      Complex.ofReal_pow, Complex.ofReal_pow]
    have hsc : ((Real.cos (J * t) : ℝ) : ℂ) ^ 2 + ((Real.sin (J * t) : ℝ) : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq (J * t)
    linear_combination -hsc
  have hcos2 : 1 + ((Real.cos (2 * J * t) : ℝ) : ℂ) =
      2 * ((Real.cos (J * t) : ℝ) : ℂ) ^ 2 := by
    rw [show 2 * J * t = 2 * (J * t) by ring, Real.cos_two_mul, Complex.ofReal_sub,
      Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow, Complex.ofReal_one]
    ring
  have hsin : ((Real.sin (2 * J * t) : ℝ) : ℂ) =
      2 * ((Real.sin (J * t) : ℝ) : ℂ) * ((Real.cos (J * t) : ℝ) : ℂ) := by
    rw [show 2 * J * t = 2 * (J * t) by ring, Real.sin_two_mul, Complex.ofReal_mul,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hfac : factorGram V = twoQubitExactSol γ J t := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, factorGram_def, V,
        twoQubitExactSol, Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
        Fin.succ_one_eq_two, RCLike.star_def, map_mul, map_zero, Complex.conj_ofReal,
        Complex.conj_I, zero_mul, mul_zero, add_zero, zero_add, neg_mul]
    · exact hv₀
    · linear_combination
        ((Real.sin (J * t) : ℝ) : ℂ) ^ 2 * hexp -
          ((Real.exp (-(γ * t)) : ℝ) : ℂ) / 2 * hcos1
    · linear_combination
        -Complex.I * ((Real.sin (J * t) : ℝ) : ℂ) * ((Real.cos (J * t) : ℝ) : ℂ) * hexp +
          Complex.I * ((Real.exp (-(γ * t)) : ℝ) : ℂ) / 2 * hsin
    · linear_combination
        Complex.I * ((Real.sin (J * t) : ℝ) : ℂ) * ((Real.cos (J * t) : ℝ) : ℂ) * hexp -
          Complex.I * ((Real.exp (-(γ * t)) : ℝ) : ℂ) / 2 * hsin
    · linear_combination
        ((Real.cos (J * t) : ℝ) : ℂ) ^ 2 * hexp -
          ((Real.exp (-(γ * t)) : ℝ) : ℂ) / 2 * hcos2 -
          ((Real.exp (-(γ * t) / 2) : ℝ) : ℂ) ^ 2 * ((Real.cos (J * t) : ℝ) : ℂ) ^ 2 *
            Complex.I_sq
  rw [← hfac]
  exact rank_factorGram_le V

end CompositeTransmonAndTwoQubit

end Papers.arxiv_2511_12012
