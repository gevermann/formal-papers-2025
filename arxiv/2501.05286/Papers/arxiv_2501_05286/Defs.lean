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

public import CslibFrontier.Foundations.Quantum.Bipartite
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import TauCeti.LinearAlgebra.Matrix.Pauli

/-!
# Shared Definitions for Quantum Krylov Subspace Diagonalization and Molecular Properties

Core mathematical definitions and basic interface lemmas for the Lean 4 formalization of
*Molecular Properties from Quantum Krylov Subspace Diagonalization* (`arXiv:2501.05286`).

## Main definitions

* Krylov states, subspaces, projected Hamiltonians, overlap matrices, and Löwdin canonical
  orthonormalization (`krylovState`, `polyKrylovState`, `chebyshevKrylovState`,
  `krylovSubspace`, `polyKrylovSubspace`, `krylovCombination`, `projectedHam`,
  `overlapMatrix`, `krylovHam`, `krylovOverlap`, `chebyshevKrylovHam`,
  `chebyshevKrylovOverlap`, `IsGeneralizedEigenpair`, `lowdinSqrt`, `lowdinTransform`,
  `canonicalKrylovHam`, `IsHankel`) corresponding to Section 2.1 (`main.tex:160-239`).
* Molecular electronic-structure Hamiltonian (`molecularHam`, Eq. `eq:est_hamiltonian`,
  `main.tex:264-266`).
* LCU block encoding and qubitization operators (`lcuLambda`, `lcuHam`, `normalizedLcuHam`,
  `lcuPrepareState`, `lcuSelect`, `lcuBlockEncoding`, `ketBraReflection`,
  `ancillaReflection`, `qubitizationIterate`) corresponding to Section 3.1
  (`main.tex:331-380`).
* Pauli rotations, Quantum Signal Processing (QSP) unitaries, parity predicate, and
  Hadamard-controlled LCU circuits (`pauliX2`, `pauliY2`, `pauliZ2`, `pauliZRot`, `pauliYRot`,
  `ryGate`, `qspSignalY`, `qspSignalX`, `qspChain`, `qspUnitaryY`, `qspLiteralEq401`,
  `HasParity`, `hadamard2`, `controlledPair`, `hadamardLcu`) corresponding to Section 3.2
  (`main.tex:381-468`).
* Polynomial infinity norm on `[-1, 1]`, normalized Krylov polynomial, and coherent RDM
  measurement observables (`chebyshevCombo`, `polyInfNorm`, `normalizedPoly`,
  `coherentObs1`, `coherentObs2`) corresponding to Section 4 and Appendix B
  (`main.tex:508-601`, `main.tex:826-845`).
-/

public section

namespace Papers.arxiv_2501_05286

open Matrix
open scoped ComplexOrder Kronecker

/-! ### Section 2.1: Krylov Subspace, Projected Matrices, and Löwdin Orthonormalization -/

section KrylovBasic

variable {n : Type*}

/-- Linear combination `∑ i, c_i |ψ_i⟩` of a finite family of states. -/
noncomputable def krylovCombination {D : ℕ} (ψ : Fin D → EuclideanSpace ℂ n) (c : Fin D → ℂ) :
    EuclideanSpace ℂ n :=
  ∑ i : Fin D, c i • ψ i

/-- Overlap (Gram) matrix `S̃_{ij} := ⟨ψ_i | ψ_j⟩` (`main.tex:198`, `main.tex:680`). -/
noncomputable def overlapMatrix [Fintype n] {D : ℕ} (ψ : Fin D → EuclideanSpace ℂ n) :
    Matrix (Fin D) (Fin D) ℂ :=
  Matrix.of fun i j ↦ inner ℂ (ψ i) (ψ j)

/-- A `D × D` matrix is Hankel if its entries depend only on the index sum `i + j`
(`main.tex:226-235`). -/
def IsHankel {D : ℕ} (A : Matrix (Fin D) (Fin D) ℂ) : Prop :=
  ∀ i₁ j₁ i₂ j₂ : Fin D, i₁.1 + j₁.1 = i₂.1 + j₂.1 → A i₁ j₁ = A i₂ j₂

/-- Expansion of `krylovCombination` as a finite sum. -/
theorem krylovCombination_eq_sum {D : ℕ} (ψ : Fin D → EuclideanSpace ℂ n) (c : Fin D → ℂ) :
    krylovCombination ψ c = ∑ i : Fin D, c i • ψ i := by
  rfl

/-- Coordinate entry of `overlapMatrix`. -/
theorem overlapMatrix_apply [Fintype n] {D : ℕ} (ψ : Fin D → EuclideanSpace ℂ n)
    (i j : Fin D) :
    overlapMatrix ψ i j = inner ℂ (ψ i) (ψ j) := by
  rfl

/-- Characterization of the Hankel property. -/
theorem isHankel_iff {D : ℕ} (A : Matrix (Fin D) (Fin D) ℂ) :
    IsHankel A ↔ ∀ i₁ j₁ i₂ j₂ : Fin D, i₁.1 + j₁.1 = i₂.1 + j₂.1 → A i₁ j₁ = A i₂ j₂ := by
  rfl

end KrylovBasic

section KrylovDefs

variable {n m : Type*} [Fintype n] [DecidableEq n]

/-- The `k`-th monomial Krylov state `|ψ_k⟩ := H^k |ψ₀⟩` (Eq. `eq:monomials`, `main.tex:166`). -/
noncomputable def krylovState (H : Matrix n n ℂ) (ψ₀ : EuclideanSpace ℂ n) (k : ℕ) :
    EuclideanSpace ℂ n :=
  Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (H ^ k) ψ₀

/-- The polynomial Krylov state `p(H) |ψ₀⟩` for a complex polynomial `p`. -/
noncomputable def polyKrylovState (H : Matrix n n ℂ) (ψ₀ : EuclideanSpace ℂ n)
    (p : Polynomial ℂ) : EuclideanSpace ℂ n :=
  Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (Polynomial.aeval H p) ψ₀

/-- The `k`-th Chebyshev Krylov state `T_k(H) |ψ₀⟩` (`main.tex:518`, `main.tex:680`). -/
noncomputable def chebyshevKrylovState (H : Matrix n n ℂ) (ψ₀ : EuclideanSpace ℂ n) (k : ℕ) :
    EuclideanSpace ℂ n :=
  polyKrylovState H ψ₀ (Polynomial.Chebyshev.T ℂ (k : ℤ))

/-- The `D`-dimensional monomial Krylov subspace `span {H^k |ψ₀⟩ : 0 ≤ k < D}`
(Eq. `eq:monomials`, `main.tex:167`). -/
noncomputable def krylovSubspace (H : Matrix n n ℂ) (ψ₀ : EuclideanSpace ℂ n) (D : ℕ) :
    Submodule ℂ (EuclideanSpace ℂ n) :=
  Submodule.span ℂ (Set.range fun k : Fin D ↦ krylovState H ψ₀ k.1)

/-- The polynomial Krylov subspace `span {p_k(H) |ψ₀⟩ : 0 ≤ k < D}` (`main.tex:169`). -/
noncomputable def polyKrylovSubspace (H : Matrix n n ℂ) (ψ₀ : EuclideanSpace ℂ n) (D : ℕ)
    (p : Fin D → Polynomial ℂ) : Submodule ℂ (EuclideanSpace ℂ n) :=
  Submodule.span ℂ (Set.range fun k : Fin D ↦ polyKrylovState H ψ₀ (p k))

/-- Projected Hamiltonian matrix `H̃_{ij} := ⟨ψ_i | H | ψ_j⟩` (`main.tex:197`, `main.tex:680`). -/
noncomputable def projectedHam {D : ℕ} (H : Matrix n n ℂ) (ψ : Fin D → EuclideanSpace ℂ n) :
    Matrix (Fin D) (Fin D) ℂ :=
  Matrix.of fun i j ↦ inner ℂ (ψ i) (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H (ψ j))

/-- Monomial-basis Krylov projected Hamiltonian `H̃_{ij} = ⟨ψ_i | H | ψ_j⟩` (`main.tex:197`). -/
noncomputable def krylovHam (H : Matrix n n ℂ) (ψ₀ : EuclideanSpace ℂ n) (D : ℕ) :
    Matrix (Fin D) (Fin D) ℂ :=
  projectedHam H (fun k : Fin D ↦ krylovState H ψ₀ k.1)

/-- Monomial-basis Krylov overlap matrix `S̃_{ij} = ⟨ψ_i | ψ_j⟩` (`main.tex:198`). -/
noncomputable def krylovOverlap (H : Matrix n n ℂ) (ψ₀ : EuclideanSpace ℂ n) (D : ℕ) :
    Matrix (Fin D) (Fin D) ℂ :=
  overlapMatrix (fun k : Fin D ↦ krylovState H ψ₀ k.1)

/-- Chebyshev-basis Krylov projected Hamiltonian `⟨T_i(H) ψ₀ | H | T_j(H) ψ₀⟩`
(`main.tex:680`). -/
noncomputable def chebyshevKrylovHam (H : Matrix n n ℂ) (ψ₀ : EuclideanSpace ℂ n) (D : ℕ) :
    Matrix (Fin D) (Fin D) ℂ :=
  projectedHam H (fun k : Fin D ↦ chebyshevKrylovState H ψ₀ k.1)

/-- Chebyshev-basis Krylov overlap matrix `⟨T_i(H) ψ₀ | T_j(H) ψ₀⟩` (`main.tex:680`). -/
noncomputable def chebyshevKrylovOverlap (H : Matrix n n ℂ) (ψ₀ : EuclideanSpace ℂ n) (D : ℕ) :
    Matrix (Fin D) (Fin D) ℂ :=
  overlapMatrix (fun k : Fin D ↦ chebyshevKrylovState H ψ₀ k.1)

/-- A generalized eigenpair `(E, c)` for `(H, S)` satisfies `H *ᵥ c = E • (S *ᵥ c)`
(Eq. `eq:gen_eigen`, `main.tex:192`; Eq. `eq:app1`, `main.tex:813`). -/
def IsGeneralizedEigenpair [Fintype m] (H S : Matrix m m ℂ) (E : ℝ) (c : m → ℂ) : Prop :=
  H *ᵥ c = (E : ℂ) • (S *ᵥ c)

/-- The square-root factor `U √Λ` from the spectral decomposition `S = U Λ Uᴴ`
(`main.tex:201`). -/
noncomputable def lowdinSqrt [Fintype m] [DecidableEq m] {S : Matrix m m ℂ}
    (hS : S.IsHermitian) : Matrix m m ℂ :=
  (hS.eigenvectorUnitary : Matrix m m ℂ) *
    Matrix.diagonal (fun i ↦ (Real.sqrt (hS.eigenvalues i) : ℂ))

/-- The Löwdin canonical orthonormalization matrix `X = U √Λ⁻¹` (`main.tex:204`, `main.tex:214`). -/
noncomputable def lowdinTransform [Fintype m] [DecidableEq m] {S : Matrix m m ℂ}
    (hS : S.IsHermitian) : Matrix m m ℂ :=
  (hS.eigenvectorUnitary : Matrix m m ℂ) *
    Matrix.diagonal (fun i ↦ ((Real.sqrt (hS.eigenvalues i))⁻¹ : ℂ))

/-- The canonical orthonormalized Hamiltonian `(U √Λ⁻¹)ᴴ H (U √Λ⁻¹)` (Eq. `eq:can_eig`,
`main.tex:204`). -/
noncomputable def canonicalKrylovHam [Fintype m] [DecidableEq m] (H : Matrix m m ℂ)
    {S : Matrix m m ℂ} (hS : S.IsHermitian) : Matrix m m ℂ :=
  (lowdinTransform hS)ᴴ * H * lowdinTransform hS

/-- Action formula for `krylovState`. -/
theorem krylovState_eq_pow_apply (H : Matrix n n ℂ) (ψ₀ : EuclideanSpace ℂ n) (k : ℕ) :
    krylovState H ψ₀ k = Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (H ^ k) ψ₀ := by
  rfl

/-- Action formula for `polyKrylovState`. -/
theorem polyKrylovState_eq_aeval_apply (H : Matrix n n ℂ) (ψ₀ : EuclideanSpace ℂ n)
    (p : Polynomial ℂ) :
    polyKrylovState H ψ₀ p = Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (Polynomial.aeval H p) ψ₀ := by
  rfl

/-- `chebyshevKrylovState` as a `polyKrylovState` for `Polynomial.Chebyshev.T`. -/
theorem chebyshevKrylovState_eq (H : Matrix n n ℂ) (ψ₀ : EuclideanSpace ℂ n) (k : ℕ) :
    chebyshevKrylovState H ψ₀ k = polyKrylovState H ψ₀ (Polynomial.Chebyshev.T ℂ (k : ℤ)) := by
  rfl

/-- The `0`-th monomial Krylov state is the reference state `|ψ₀⟩`. -/
@[simp]
theorem krylovState_zero (H : Matrix n n ℂ) (ψ₀ : EuclideanSpace ℂ n) :
    krylovState H ψ₀ 0 = ψ₀ := by
  simp [krylovState]

/-- Recurrence `|ψ_{k+1}⟩ = H |ψ_k⟩`. -/
theorem krylovState_succ (H : Matrix n n ℂ) (ψ₀ : EuclideanSpace ℂ n) (k : ℕ) :
    krylovState H ψ₀ (k + 1) =
      Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H (krylovState H ψ₀ k) := by
  simp [krylovState, pow_succ', map_mul]

/-- Monomial polynomial Krylov state agrees with `krylovState`. -/
theorem polyKrylovState_X_pow (H : Matrix n n ℂ) (ψ₀ : EuclideanSpace ℂ n) (k : ℕ) :
    polyKrylovState H ψ₀ (Polynomial.X ^ k) = krylovState H ψ₀ k := by
  simp [polyKrylovState, krylovState]

/-- Additivity of `polyKrylovState` in the polynomial argument. -/
theorem polyKrylovState_add (H : Matrix n n ℂ) (ψ₀ : EuclideanSpace ℂ n)
    (p q : Polynomial ℂ) :
    polyKrylovState H ψ₀ (p + q) = polyKrylovState H ψ₀ p + polyKrylovState H ψ₀ q := by
  simp [polyKrylovState, map_add]

/-- Scalar homogeneity of `polyKrylovState` in the polynomial argument. -/
theorem polyKrylovState_smul (H : Matrix n n ℂ) (ψ₀ : EuclideanSpace ℂ n)
    (a : ℂ) (p : Polynomial ℂ) :
    polyKrylovState H ψ₀ (a • p) = a • polyKrylovState H ψ₀ p := by
  simp [polyKrylovState, map_smul]

/-- Span characterization of `krylovSubspace`. -/
theorem krylovSubspace_eq_span (H : Matrix n n ℂ) (ψ₀ : EuclideanSpace ℂ n) (D : ℕ) :
    krylovSubspace H ψ₀ D =
      Submodule.span ℂ (Set.range fun k : Fin D ↦ krylovState H ψ₀ k.1) := by
  rfl

/-- Span characterization of `polyKrylovSubspace`. -/
theorem polyKrylovSubspace_eq_span (H : Matrix n n ℂ) (ψ₀ : EuclideanSpace ℂ n) (D : ℕ)
    (p : Fin D → Polynomial ℂ) :
    polyKrylovSubspace H ψ₀ D p =
      Submodule.span ℂ (Set.range fun k : Fin D ↦ polyKrylovState H ψ₀ (p k)) := by
  rfl

/-- Entry formula for `projectedHam`. -/
theorem projectedHam_apply {D : ℕ} (H : Matrix n n ℂ) (ψ : Fin D → EuclideanSpace ℂ n)
    (i j : Fin D) :
    projectedHam H ψ i j =
      inner ℂ (ψ i) (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H (ψ j)) := by
  rfl

/-- `krylovHam` as `projectedHam` on the monomial Krylov states. -/
theorem krylovHam_eq_projectedHam (H : Matrix n n ℂ) (ψ₀ : EuclideanSpace ℂ n) (D : ℕ) :
    krylovHam H ψ₀ D = projectedHam H (fun k : Fin D ↦ krylovState H ψ₀ k.1) := by
  rfl

/-- `krylovOverlap` as `overlapMatrix` on the monomial Krylov states. -/
theorem krylovOverlap_eq_overlapMatrix (H : Matrix n n ℂ) (ψ₀ : EuclideanSpace ℂ n) (D : ℕ) :
    krylovOverlap H ψ₀ D = overlapMatrix (fun k : Fin D ↦ krylovState H ψ₀ k.1) := by
  rfl

/-- Entry formula for `krylovHam`. -/
theorem krylovHam_apply (H : Matrix n n ℂ) (ψ₀ : EuclideanSpace ℂ n) (D : ℕ) (i j : Fin D) :
    krylovHam H ψ₀ D i j =
      inner ℂ (krylovState H ψ₀ i.1)
        (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H (krylovState H ψ₀ j.1)) := by
  rfl

/-- Entry formula for `krylovOverlap`. -/
theorem krylovOverlap_apply (H : Matrix n n ℂ) (ψ₀ : EuclideanSpace ℂ n) (D : ℕ) (i j : Fin D) :
    krylovOverlap H ψ₀ D i j = inner ℂ (krylovState H ψ₀ i.1) (krylovState H ψ₀ j.1) := by
  rfl

/-- Entry formula for `chebyshevKrylovHam`. -/
theorem chebyshevKrylovHam_apply (H : Matrix n n ℂ) (ψ₀ : EuclideanSpace ℂ n) (D : ℕ)
    (i j : Fin D) :
    chebyshevKrylovHam H ψ₀ D i j =
      inner ℂ (chebyshevKrylovState H ψ₀ i.1)
        (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H (chebyshevKrylovState H ψ₀ j.1)) := by
  rfl

/-- Entry formula for `chebyshevKrylovOverlap`. -/
theorem chebyshevKrylovOverlap_apply (H : Matrix n n ℂ) (ψ₀ : EuclideanSpace ℂ n) (D : ℕ)
    (i j : Fin D) :
    chebyshevKrylovOverlap H ψ₀ D i j =
      inner ℂ (chebyshevKrylovState H ψ₀ i.1) (chebyshevKrylovState H ψ₀ j.1) := by
  rfl

/-- Equivalence characterizing `IsGeneralizedEigenpair`. -/
theorem isGeneralizedEigenpair_iff [Fintype m] (H S : Matrix m m ℂ) (E : ℝ) (c : m → ℂ) :
    IsGeneralizedEigenpair H S E c ↔ H *ᵥ c = (E : ℂ) • (S *ᵥ c) := by
  rfl

/-- Explicit product formula for `lowdinSqrt`. -/
theorem lowdinSqrt_eq [Fintype m] [DecidableEq m] {S : Matrix m m ℂ} (hS : S.IsHermitian) :
    lowdinSqrt hS =
      (hS.eigenvectorUnitary : Matrix m m ℂ) *
        Matrix.diagonal (fun i ↦ (Real.sqrt (hS.eigenvalues i) : ℂ)) := by
  rfl

/-- Explicit product formula for `lowdinTransform`. -/
theorem lowdinTransform_eq [Fintype m] [DecidableEq m] {S : Matrix m m ℂ} (hS : S.IsHermitian) :
    lowdinTransform hS =
      (hS.eigenvectorUnitary : Matrix m m ℂ) *
        Matrix.diagonal (fun i ↦ ((Real.sqrt (hS.eigenvalues i))⁻¹ : ℂ)) := by
  rfl

/-- Explicit conjugation formula for `canonicalKrylovHam`. -/
theorem canonicalKrylovHam_eq [Fintype m] [DecidableEq m] (H : Matrix m m ℂ)
    {S : Matrix m m ℂ} (hS : S.IsHermitian) :
    canonicalKrylovHam H hS = (lowdinTransform hS)ᴴ * H * lowdinTransform hS := by
  rfl

end KrylovDefs

/-! ### Section 2.2: Electronic-Structure Molecular Hamiltonian -/

section MolecularDefs

variable {n σ : Type*} [Fintype n] [DecidableEq n] [Fintype σ]

/-- Electronic-structure Hamiltonian
`H_mol := E_nuc · I + ∑_{p,q} k_{pq} E_{pq} + (1/2) ∑_{p,q,r,s} g_{pqrs} E_{pq} E_{rs}`
(Eq. `eq:est_hamiltonian`, `main.tex:264-266`). -/
noncomputable def molecularHam (eNuc : ℝ) (k : σ → σ → ℝ)
    (g : σ → σ → σ → σ → ℝ) (E : σ → σ → Matrix n n ℂ) : Matrix n n ℂ :=
  (eNuc : ℂ) • (1 : Matrix n n ℂ) +
    (∑ p : σ, ∑ q : σ, (k p q : ℂ) • E p q) +
    ((1 / 2 : ℝ) : ℂ) •
      (∑ p : σ, ∑ q : σ, ∑ r : σ, ∑ s : σ, (g p q r s : ℂ) • (E p q * E r s))

/-- Explicit sum expansion of `molecularHam`. -/
theorem molecularHam_eq (eNuc : ℝ) (k : σ → σ → ℝ) (g : σ → σ → σ → σ → ℝ)
    (E : σ → σ → Matrix n n ℂ) :
    molecularHam eNuc k g E =
      (eNuc : ℂ) • (1 : Matrix n n ℂ) +
        (∑ p : σ, ∑ q : σ, (k p q : ℂ) • E p q) +
        ((1 / 2 : ℝ) : ℂ) •
          (∑ p : σ, ∑ q : σ, ∑ r : σ, ∑ s : σ, (g p q r s : ℂ) • (E p q * E r s)) := by
  rfl

end MolecularDefs

/-! ### Section 3.1: LCU Block Encoding and Qubitization -/

section LcuDefs

variable {ι n : Type*}

/-- The LCU 1-norm `λ_LCU := ∑_k α_k` (`main.tex:343`). -/
def lcuLambda [Fintype ι] (α : ι → ℝ) : ℝ :=
  ∑ k, α k

/-- The unnormalized LCU Hamiltonian `H_LCU := ∑_k α_k P_k` (`main.tex:335`). -/
def lcuHam [Fintype ι] (α : ι → ℝ) (P : ι → Matrix n n ℂ) : Matrix n n ℂ :=
  ∑ k, (α k : ℂ) • P k

/-- The normalized LCU Hamiltonian `H := H_LCU / λ_LCU` (`main.tex:349`). -/
noncomputable def normalizedLcuHam [Fintype ι] (α : ι → ℝ) (P : ι → Matrix n n ℂ) :
    Matrix n n ℂ :=
  ((lcuLambda α)⁻¹ : ℂ) • lcuHam α P

/-- The LCU prepare state `|G⟩_a := ∑_k √(α_k / λ_LCU) |k⟩_a` (`main.tex:341`). -/
noncomputable def lcuPrepareState [Fintype ι] (α : ι → ℝ) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 fun k ↦ (Real.sqrt (α k / lcuLambda α) : ℂ)

/-- The LCU select operator `U |k⟩_a |ψ⟩_s = |k⟩_a (P_k |ψ⟩_s)` (`main.tex:347`). -/
def lcuSelect [DecidableEq ι] (P : ι → Matrix n n ℂ) : Matrix (ι × n) (ι × n) ℂ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then P p.1 p.2 q.2 else 0

/-- The block-encoding unitary `U_H := (Gᴴ ⊗ I) U (G ⊗ I)` (`main.tex:354`). -/
def lcuBlockEncoding [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
    (G : Matrix ι ι ℂ) (P : ι → Matrix n n ℂ) : Matrix (ι × n) (ι × n) ℂ :=
  (Gᴴ ⊗ₖ (1 : Matrix n n ℂ)) * lcuSelect P * (G ⊗ₖ (1 : Matrix n n ℂ))

/-- The reflection `2 |v⟩⟨v| - I` about a state `v` on the ancilla register. -/
noncomputable def ketBraReflection [DecidableEq ι] (v : EuclideanSpace ℂ ι) : Matrix ι ι ℂ :=
  (2 : ℂ) • Matrix.vecMulVec v.ofLp (star v.ofLp) - 1

/-- The ancilla reflection `R_v := (2 |v⟩⟨v| - I_a) ⊗ I_s` (Eq. `eq:reflection`, `main.tex:368`;
also `R_0` for `v = |0⟩_a` in `main.tex:593`, `main.tex:828`). -/
noncomputable def ancillaReflection [DecidableEq ι] [DecidableEq n] (v : EuclideanSpace ℂ ι) :
    Matrix (ι × n) (ι × n) ℂ :=
  ketBraReflection v ⊗ₖ (1 : Matrix n n ℂ)

/-- The qubitization walk iterate `W := R_G U` (`main.tex:370`). -/
noncomputable def qubitizationIterate [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
    (α : ι → ℝ) (P : ι → Matrix n n ℂ) : Matrix (ι × n) (ι × n) ℂ :=
  ancillaReflection (lcuPrepareState α) * lcuSelect P

/-- Sum formula for `lcuLambda`. -/
theorem lcuLambda_eq_sum [Fintype ι] (α : ι → ℝ) :
    lcuLambda α = ∑ k, α k := by
  rfl

/-- Sum formula for `lcuHam`. -/
theorem lcuHam_eq_sum [Fintype ι] (α : ι → ℝ) (P : ι → Matrix n n ℂ) :
    lcuHam α P = ∑ k, (α k : ℂ) • P k := by
  rfl

/-- Scaling formula for `normalizedLcuHam`. -/
theorem normalizedLcuHam_eq [Fintype ι] (α : ι → ℝ) (P : ι → Matrix n n ℂ) :
    normalizedLcuHam α P = ((lcuLambda α)⁻¹ : ℂ) • lcuHam α P := by
  rfl

/-- Coordinate entry of `lcuPrepareState`. -/
theorem lcuPrepareState_apply [Fintype ι] (α : ι → ℝ) (k : ι) :
    (lcuPrepareState α).ofLp k = (Real.sqrt (α k / lcuLambda α) : ℂ) := by
  rfl

/-- Matrix entry of `lcuSelect`. -/
theorem lcuSelect_apply [DecidableEq ι] (P : ι → Matrix n n ℂ) (p q : ι × n) :
    lcuSelect P p q = if p.1 = q.1 then P p.1 p.2 q.2 else 0 := by
  rfl

/-- Product formula for `lcuBlockEncoding`. -/
theorem lcuBlockEncoding_eq [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
    (G : Matrix ι ι ℂ) (P : ι → Matrix n n ℂ) :
    lcuBlockEncoding G P =
      (Gᴴ ⊗ₖ (1 : Matrix n n ℂ)) * lcuSelect P * (G ⊗ₖ (1 : Matrix n n ℂ)) := by
  rfl

/-- Entry formula for `ketBraReflection`. -/
theorem ketBraReflection_apply [DecidableEq ι] (v : EuclideanSpace ℂ ι) (i j : ι) :
    ketBraReflection v i j =
      2 * (v.ofLp i * star (v.ofLp j)) - (if i = j then 1 else 0) := by
  simp [ketBraReflection, Matrix.vecMulVec_apply, Matrix.one_apply]

/-- Kronecker product formula for `ancillaReflection`. -/
theorem ancillaReflection_eq [DecidableEq ι] [DecidableEq n] (v : EuclideanSpace ℂ ι) :
    ancillaReflection (n := n) v = ketBraReflection v ⊗ₖ (1 : Matrix n n ℂ) := by
  rfl

/-- Product formula for `qubitizationIterate`. -/
theorem qubitizationIterate_eq [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
    (α : ι → ℝ) (P : ι → Matrix n n ℂ) :
    qubitizationIterate α P = ancillaReflection (lcuPrepareState α) * lcuSelect P := by
  rfl

end LcuDefs

/-! ### Section 3.2: Pauli Rotations, QSP Sequences, and Hadamard-Controlled LCU -/

section QspDefs

/-- Single-qubit Pauli `X` matrix via `TauCeti.pauli`. -/
noncomputable def pauliX2 : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli ![1, 0, 0]

/-- Single-qubit Pauli `Y` matrix via `TauCeti.pauli`. -/
noncomputable def pauliY2 : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli ![0, 1, 0]

/-- Single-qubit Pauli `Z` matrix via `TauCeti.pauli`. -/
noncomputable def pauliZ2 : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli ![0, 0, 1]

/-- Single-qubit `Z`-rotation `exp(i φ σ_Z)` (`main.tex:401`). -/
noncomputable def pauliZRot (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  NormedSpace.exp ((Complex.I * (φ : ℂ)) • pauliZ2)

/-- Single-qubit `Y`-exponential `exp(i θ σ_Y)` (`main.tex:378`, `main.tex:384`). -/
noncomputable def pauliYRot (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  NormedSpace.exp ((Complex.I * (θ : ℂ)) • pauliY2)

/-- Standard quantum `R_Y(α) = exp(-i (α / 2) σ_Y)` rotation gate (`main.tex:378`). -/
noncomputable def ryGate (α : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  NormedSpace.exp ((-(Complex.I * ((α / 2 : ℝ) : ℂ))) • pauliY2)

/-- The real 2D qubitization rotation matrix `[[x, -√(1-x²)], [√(1-x²), x]]`
(`main.tex:373-376`). -/
noncomputable def qspSignalY (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun (i j : Fin 2) ↦ match i, j with
    | 0, 0 => (x : ℂ)
    | 0, 1 => -(Real.sqrt (1 - x ^ 2) : ℂ)
    | 1, 0 => (Real.sqrt (1 - x ^ 2) : ℂ)
    | 1, 1 => (x : ℂ)

/-- The standard `W_X`-convention QSP signal matrix `[[x, i√(1-x²)], [i√(1-x²), x]]`. -/
noncomputable def qspSignalX (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun (i j : Fin 2) ↦ match i, j with
    | 0, 0 => (x : ℂ)
    | 0, 1 => Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ)
    | 1, 0 => Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ)
    | 1, 1 => (x : ℂ)

/-- Recursive QSP phase-rotation chain `e^{i φ_0 σ_Z} ∏_{k=1}^d (W e^{i φ_k σ_Z})`
containing `d` copies of the signal unitary `W` and `d + 1` phase rotations. -/
noncomputable def qspChain (W : Matrix (Fin 2) (Fin 2) ℂ) :
    (d : ℕ) → (Fin (d + 1) → ℝ) → Matrix (Fin 2) (Fin 2) ℂ
  | 0, Φ => pauliZRot (Φ 0)
  | d + 1, Φ =>
      qspChain W d (fun k ↦ Φ k.castSucc) * W * pauliZRot (Φ (Fin.last (d + 1)))

/-- The Figure 1 QSP unitary in the `R_Y(2 arccos x)` convention with boundary `±π/4` shifts
(`main.tex:408`, Figure 1 `main.tex:429-431`). -/
noncomputable def qspUnitaryY (d : ℕ) (Φ : Fin (d + 1) → ℝ) (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  pauliZRot (-(Real.pi / 4)) * qspChain (qspSignalY x) d Φ * pauliZRot (Real.pi / 4)

/-- The literal product written in Eq. `eq:qsp` (`main.tex:401`), which multiplies only `d - 1`
factors of `W(x)` between the outer phase rotations `φ_0 - π/4` and `φ_d + π/4`. -/
noncomputable def qspLiteralEq401 (d : ℕ) (Φ : Fin (d + 1) → ℝ) (x : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  pauliZRot (Φ 0 - Real.pi / 4) *
    ((List.finRange (d - 1)).foldl
      (fun acc k ↦ acc * qspSignalY x * pauliZRot (Φ ⟨k.1 + 1, by omega⟩)) 1) *
    pauliZRot (Φ (Fin.last d) + Real.pi / 4)

/-- A polynomial `p` has definite parity `k mod 2` if all coefficients of opposite parity vanish
(`main.tex:388`). -/
def HasParity {R : Type*} [Semiring R] (p : Polynomial R) (k : ℕ) : Prop :=
  ∀ n : ℕ, n % 2 ≠ k % 2 → p.coeff n = 0

/-- Single-qubit Hadamard gate `H = (1 / √2) [[1, 1], [1, -1]]` (Figure 2, `main.tex:458`). -/
noncomputable def hadamard2 : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.sqrt 2)⁻¹ : ℂ) • Matrix.of fun (i j : Fin 2) ↦ match i, j with
    | 0, 0 => (1 : ℂ)
    | 0, 1 => (1 : ℂ)
    | 1, 0 => (1 : ℂ)
    | 1, 1 => (-1 : ℂ)

/-- Block-diagonal controlled operator `|0⟩⟨0| ⊗ U₀ + |1⟩⟨1| ⊗ U₁` (Figure 2,
`main.tex:458-460`). -/
def controlledPair {n : Type*} (U₀ U₁ : Matrix n n ℂ) : Matrix (Fin 2 × n) (Fin 2 × n) ℂ :=
  Matrix.of fun p q ↦
    if p.1 = q.1 then
      match p.1 with
      | 0 => U₀ p.2 q.2
      | 1 => U₁ p.2 q.2
    else 0

/-- Hadamard-controlled LCU circuit `(H ⊗ I) (|0⟩⟨0| ⊗ U₀ + |1⟩⟨1| ⊗ U₁) (H ⊗ I)`
(Figure 2, `main.tex:451-466`). -/
noncomputable def hadamardLcu {n : Type*} [Fintype n] [DecidableEq n]
    (U₀ U₁ : Matrix n n ℂ) : Matrix (Fin 2 × n) (Fin 2 × n) ℂ :=
  (hadamard2 ⊗ₖ (1 : Matrix n n ℂ)) * controlledPair U₀ U₁ * (hadamard2 ⊗ₖ (1 : Matrix n n ℂ))

/-- `pauliX2` equals `TauCeti.pauli ![1, 0, 0]`. -/
theorem pauliX2_eq : pauliX2 = TauCeti.pauli ![1, 0, 0] := by
  rfl

/-- `pauliY2` equals `TauCeti.pauli ![0, 1, 0]`. -/
theorem pauliY2_eq : pauliY2 = TauCeti.pauli ![0, 1, 0] := by
  rfl

/-- `pauliZ2` equals `TauCeti.pauli ![0, 0, 1]`. -/
theorem pauliZ2_eq : pauliZ2 = TauCeti.pauli ![0, 0, 1] := by
  rfl

/-- Exponential formula for `pauliZRot`. -/
theorem pauliZRot_eq_exp (φ : ℝ) :
    pauliZRot φ = NormedSpace.exp ((Complex.I * (φ : ℂ)) • pauliZ2) := by
  rfl

/-- Exponential formula for `pauliYRot`. -/
theorem pauliYRot_eq_exp (θ : ℝ) :
    pauliYRot θ = NormedSpace.exp ((Complex.I * (θ : ℂ)) • pauliY2) := by
  rfl

/-- Exponential formula for `ryGate`. -/
theorem ryGate_eq_exp (α : ℝ) :
    ryGate α = NormedSpace.exp ((-(Complex.I * ((α / 2 : ℝ) : ℂ))) • pauliY2) := by
  rfl

/-- Base case `d = 0` of `qspChain`. -/
@[simp]
theorem qspChain_zero (W : Matrix (Fin 2) (Fin 2) ℂ) (Φ : Fin 1 → ℝ) :
    qspChain W 0 Φ = pauliZRot (Φ 0) := by
  rfl

/-- Inductive step of `qspChain`. -/
@[simp]
theorem qspChain_succ (W : Matrix (Fin 2) (Fin 2) ℂ) (d : ℕ) (Φ : Fin (d + 2) → ℝ) :
    qspChain W (d + 1) Φ =
      qspChain W d (fun k ↦ Φ k.castSucc) * W * pauliZRot (Φ (Fin.last (d + 1))) := by
  rfl

/-- Conjugation formula for `qspUnitaryY`. -/
theorem qspUnitaryY_eq (d : ℕ) (Φ : Fin (d + 1) → ℝ) (x : ℝ) :
    qspUnitaryY d Φ x =
      pauliZRot (-(Real.pi / 4)) * qspChain (qspSignalY x) d Φ * pauliZRot (Real.pi / 4) := by
  rfl

/-- Evaluation of `qspLiteralEq401` at `d = 1` (independent of `x`). -/
theorem qspLiteralEq401_one (Φ : Fin 2 → ℝ) (x : ℝ) :
    qspLiteralEq401 1 Φ x =
      pauliZRot (Φ 0 - Real.pi / 4) * pauliZRot (Φ 1 + Real.pi / 4) := by
  simp [qspLiteralEq401]

/-- Entry formula for `qspSignalY`. -/
theorem qspSignalY_apply (x : ℝ) (i j : Fin 2) :
    qspSignalY x i j = match i, j with
      | 0, 0 => (x : ℂ)
      | 0, 1 => -(Real.sqrt (1 - x ^ 2) : ℂ)
      | 1, 0 => (Real.sqrt (1 - x ^ 2) : ℂ)
      | 1, 1 => (x : ℂ) := by
  rfl

/-- Entry formula for `qspSignalX`. -/
theorem qspSignalX_apply (x : ℝ) (i j : Fin 2) :
    qspSignalX x i j = match i, j with
      | 0, 0 => (x : ℂ)
      | 0, 1 => Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ)
      | 1, 0 => Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ)
      | 1, 1 => (x : ℂ) := by
  rfl

/-- Characterization of `HasParity`. -/
theorem hasParity_iff {R : Type*} [Semiring R] (p : Polynomial R) (k : ℕ) :
    HasParity p k ↔ ∀ n : ℕ, n % 2 ≠ k % 2 → p.coeff n = 0 := by
  rfl

/-- Entry formula for `hadamard2`. -/
theorem hadamard2_apply (i j : Fin 2) :
    hadamard2 i j = ((Real.sqrt 2)⁻¹ : ℂ) * match i, j with
      | 0, 0 => (1 : ℂ)
      | 0, 1 => (1 : ℂ)
      | 1, 0 => (1 : ℂ)
      | 1, 1 => (-1 : ℂ) := by
  rfl

/-- Entry formula for `controlledPair`. -/
theorem controlledPair_apply {n : Type*} (U₀ U₁ : Matrix n n ℂ) (p q : Fin 2 × n) :
    controlledPair U₀ U₁ p q =
      if p.1 = q.1 then
        match p.1 with
        | 0 => U₀ p.2 q.2
        | 1 => U₁ p.2 q.2
      else 0 := by
  rfl

/-- Product formula for `hadamardLcu`. -/
theorem hadamardLcu_eq {n : Type*} [Fintype n] [DecidableEq n] (U₀ U₁ : Matrix n n ℂ) :
    hadamardLcu U₀ U₁ =
      (hadamard2 ⊗ₖ (1 : Matrix n n ℂ)) * controlledPair U₀ U₁ *
        (hadamard2 ⊗ₖ (1 : Matrix n n ℂ)) := by
  rfl

end QspDefs

/-! ### Section 4 & Appendix B: Normalization and Coherent RDM Observables -/

section CoherentDefs

/-- Real Chebyshev linear combination `∑_{i=0}^{D-1} c_i T_i(x)` (`main.tex:523`). -/
noncomputable def chebyshevCombo (D : ℕ) (c : Fin D → ℝ) : Polynomial ℝ :=
  ∑ i : Fin D, Polynomial.C (c i) * Polynomial.Chebyshev.T ℝ (i.1 : ℤ)

/-- Infinity norm `η := sup_{|x| ≤ 1} |p(x)|` of a real polynomial on `[-1, 1]`
(`main.tex:523`). -/
noncomputable def polyInfNorm (p : Polynomial ℝ) : ℝ :=
  sSup ((fun x ↦ |p.eval x|) '' Set.Icc (-1 : ℝ) 1)

/-- Normalized polynomial `f(x) := p(x) / η` (Eq. `eq:normalized_f`, `main.tex:528`). -/
noncomputable def normalizedPoly (p : Polynomial ℝ) : Polynomial ℝ :=
  Polynomial.C ((polyInfNorm p)⁻¹) * p

/-- First coherent observable expectation value
`o₁ := ⟨ψ₀|_s ⟨a₀|_a Uᴴ (I_a ⊗ P) U |a₀⟩_a |ψ₀⟩_s` (Eq. `eq:hadamard_test_1`,
`main.tex:588`). -/
noncomputable def coherentObs1 {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n]
    [DecidableEq n] (U : Matrix (ι × n) (ι × n) ℂ) (P : Matrix n n ℂ) (a₀ : ι)
    (ψ₀ : EuclideanSpace ℂ n) : ℂ :=
  let Φ := Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) U
    (Cslib.Quantum.prodState (Cslib.Quantum.ket a₀) ψ₀)
  inner ℂ Φ (Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) ((1 : Matrix ι ι ℂ) ⊗ₖ P) Φ)

/-- Second coherent observable expectation value
`o₂ := ⟨ψ₀|_s ⟨a₀|_a Uᴴ (R_{a₀} (I_a ⊗ P)) U |a₀⟩_a |ψ₀⟩_s` (Eq. `eq:hadamard_test_2`,
`main.tex:593`). -/
noncomputable def coherentObs2 {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n]
    [DecidableEq n] (U : Matrix (ι × n) (ι × n) ℂ) (P : Matrix n n ℂ) (a₀ : ι)
    (ψ₀ : EuclideanSpace ℂ n) : ℂ :=
  let Φ := Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) U
    (Cslib.Quantum.prodState (Cslib.Quantum.ket a₀) ψ₀)
  inner ℂ Φ
    (Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ)
      (ancillaReflection (Cslib.Quantum.ket a₀) * ((1 : Matrix ι ι ℂ) ⊗ₖ P)) Φ)

/-- Sum formula for `chebyshevCombo`. -/
theorem chebyshevCombo_eq_sum (D : ℕ) (c : Fin D → ℝ) :
    chebyshevCombo D c = ∑ i : Fin D, Polynomial.C (c i) * Polynomial.Chebyshev.T ℝ (i.1 : ℤ) := by
  rfl

/-- Supremum formula for `polyInfNorm`. -/
theorem polyInfNorm_eq_sSup (p : Polynomial ℝ) :
    polyInfNorm p = sSup ((fun x ↦ |p.eval x|) '' Set.Icc (-1 : ℝ) 1) := by
  rfl

/-- Scaling formula for `normalizedPoly`. -/
theorem normalizedPoly_eq (p : Polynomial ℝ) :
    normalizedPoly p = Polynomial.C ((polyInfNorm p)⁻¹) * p := by
  rfl

/-- Inner-product expansion of `coherentObs1`. -/
theorem coherentObs1_eq {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
    (U : Matrix (ι × n) (ι × n) ℂ) (P : Matrix n n ℂ) (a₀ : ι) (ψ₀ : EuclideanSpace ℂ n) :
    coherentObs1 U P a₀ ψ₀ =
      inner ℂ
        (Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) U
          (Cslib.Quantum.prodState (Cslib.Quantum.ket a₀) ψ₀))
        (Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) ((1 : Matrix ι ι ℂ) ⊗ₖ P)
          (Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) U
            (Cslib.Quantum.prodState (Cslib.Quantum.ket a₀) ψ₀))) := by
  rfl

/-- Inner-product expansion of `coherentObs2`. -/
theorem coherentObs2_eq {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
    (U : Matrix (ι × n) (ι × n) ℂ) (P : Matrix n n ℂ) (a₀ : ι) (ψ₀ : EuclideanSpace ℂ n) :
    coherentObs2 U P a₀ ψ₀ =
      inner ℂ
        (Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) U
          (Cslib.Quantum.prodState (Cslib.Quantum.ket a₀) ψ₀))
        (Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ)
          (ancillaReflection (Cslib.Quantum.ket a₀) * ((1 : Matrix ι ι ℂ) ⊗ₖ P))
          (Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) U
            (Cslib.Quantum.prodState (Cslib.Quantum.ket a₀) ψ₀))) := by
  rfl

end CoherentDefs

end Papers.arxiv_2501_05286

end
