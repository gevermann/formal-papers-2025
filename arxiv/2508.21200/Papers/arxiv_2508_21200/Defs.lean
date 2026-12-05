module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davoud Mirzaei, Behnam Hashemi, and Vahid
   Azimi-Mousolou, "LREI: A fast numerical solver for quantum Landau–Lifshitz equations",
   arXiv:2508.21200 (v1), https://arxiv.org/abs/2508.21200v1 (DOI: 10.1137/25m1792852). Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.InformationTheory.QuantumEntropy.Bipartite
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import PaperLib.LinearAlgebra.QuantumInformation.ProjectiveMeasurement
public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# Quantum Landau–Lifshitz Foundations, Low-Rank Density Matrices, and Spin Axes

Core definitions, canonical density-matrix and pure-state bridges, partial low-rank
eigendecompositions, componentwise matrix/vector division, q-LL and q-LLG generators, and spatial
spin-axis indexing for Mirzaei, Hashemi, and Azimi-Mousolou, *LREI: A fast numerical solver for
quantum Landau–Lifshitz equations* (`arXiv:2508.21200`). Continuous-time trajectories and
conservation laws live in `Papers.arxiv_2508_21200.ContinuousDynamics`.

- **Density matrices & low-rank decompositions**: `IsDensityMatrix`, `pureStateDensity`,
  `IsPureDensityMatrix`, `IsLowRankEigenDecomp`, `exists_isLowRankEigenDecomp_of_posSemidef`.
- **Componentwise division**: `cwd`, `vecCwd`, `hadamard_eq_iff_eq_cwd`, `cwd_col_eq_vecCwd`.
- **Commutator calculus & q-LL / q-LLG generators**: `conjTranspose_lie`, `trace_lie_eq_zero`,
  `qLLRHS`, `qLLGenerator`, `qLLGGenerator`, `IsQLLGVelocity`, `IsQLLGVelocity.unique`,
  `IsQLLGVelocity.eq_qLLRHS_sub_sq_damping`, `isQLLGVelocity_iff_eq_smul_qLLRHS_of_idempotent`.
- **Spatial spin axes**: `SpinAxis`, `SpinAxis.sum_univ`, `SpinAxis.card`.
-/

public section

namespace Papers.arxiv_2508_21200

open Matrix
open scoped Matrix ComplexOrder InnerProductSpace Matrix.Norms.Frobenius

/-! ### 1. Density Matrices, Pure-State Projectors, and Partial Low-Rank Eigendecomposition -/

section DensityAndLowRank

section DensityAndPure

variable {n : Type*} [Fintype n]

/-- A square complex matrix $\rho \in M_n(\mathbb{C})$ is a density matrix if it is positive
semidefinite and has unit trace $\mathrm{Tr}(\rho) = 1$. -/
abbrev IsDensityMatrix (ρ : Matrix n n ℂ) : Prop := Matrix.IsDensityMatrix ρ
/-- Definitional unfolding of `IsDensityMatrix`. -/
lemma isDensityMatrix_def (ρ : Matrix n n ℂ) : IsDensityMatrix ρ ↔ ρ.PosSemidef ∧ ρ.trace = 1 :=
  Matrix.isDensityMatrix_iff
/-- Characterization of `IsDensityMatrix` via positive semidefiniteness and unit trace. -/
lemma isDensityMatrix_iff {ρ : Matrix n n ℂ} : IsDensityMatrix ρ ↔ ρ.PosSemidef ∧ ρ.trace = 1 :=
  Matrix.isDensityMatrix_iff
/-- Every density matrix is positive semidefinite. -/
lemma IsDensityMatrix.posSemidef {ρ : Matrix n n ℂ} (hρ : IsDensityMatrix ρ) : ρ.PosSemidef :=
  Matrix.IsDensityMatrix.posSemidef hρ
/-- Every density matrix is Hermitian ($\rho^{\mathrm{H}} = \rho$). -/
lemma IsDensityMatrix.isHermitian {ρ : Matrix n n ℂ} (hρ : IsDensityMatrix ρ) : ρ.IsHermitian :=
  Matrix.IsDensityMatrix.isHermitian hρ
/-- Every density matrix has unit trace $\mathrm{Tr}(\rho) = 1$. -/
lemma IsDensityMatrix.trace_eq_one {ρ : Matrix n n ℂ} (hρ : IsDensityMatrix ρ) : ρ.trace = 1 :=
  Matrix.IsDensityMatrix.trace hρ
/-- Every density matrix is nonzero. -/
lemma IsDensityMatrix.ne_zero {ρ : Matrix n n ℂ} (hρ : IsDensityMatrix ρ) : ρ ≠ 0 := by
  rintro rfl; exact zero_ne_one (α := ℂ) (by simpa using hρ.trace)
/-- The index type of any density matrix is nonempty. -/
lemma IsDensityMatrix.nonempty {ρ : Matrix n n ℂ} (hρ : IsDensityMatrix ρ) : Nonempty n :=
  Matrix.IsDensityMatrix.nonempty hρ
/-- The zero matrix is never a density matrix. -/
lemma not_isDensityMatrix_zero : ¬ IsDensityMatrix (0 : Matrix n n ℂ) :=
  fun h ↦ IsDensityMatrix.ne_zero h rfl
/-- Bridge identifying `IsDensityMatrix` with `QuantumInformation.IsDensityOperator`. -/
theorem isDensityMatrix_iff_isDensityOperator_toEuclideanLin [DecidableEq n] (ρ : Matrix n n ℂ) :
    IsDensityMatrix ρ ↔ QuantumInformation.IsDensityOperator ρ.toEuclideanLin := by
  rw [isDensityMatrix_iff, QuantumInformation.isDensityOperator_iff,
    Matrix.isPositive_toEuclideanLin_iff, Matrix.toEuclideanLin_eq_toLin_orthonormal,
    Matrix.trace_toLin_eq]

end DensityAndPure

/-- Rank-one outer-product matrix $|\psi\rangle\langle\psi| = \psi \psi^{\mathrm{H}}$. -/
noncomputable abbrev pureStateDensity {n : Type*} (ψ : EuclideanSpace ℂ n) : Matrix n n ℂ :=
  Matrix.pureStateDensity ψ
/-- Definitional formula for `pureStateDensity`. -/
lemma pureStateDensity_def {n : Type*} (ψ : EuclideanSpace ℂ n) :
    pureStateDensity ψ = vecMulVec ψ.ofLp (star ψ.ofLp) := by rfl
/-- Entrywise evaluation of `pureStateDensity`. -/
lemma pureStateDensity_apply {n : Type*} (ψ : EuclideanSpace ℂ n) (i j : n) :
    pureStateDensity ψ i j = ψ.ofLp i * star (ψ.ofLp j) := by rfl
/-- The outer product of the zero vector vanishes. -/
lemma pureStateDensity_zero {n : Type*} :
    pureStateDensity (0 : EuclideanSpace ℂ n) = 0 := by ext i j; simp
/-- For any $\psi \in \mathbb{C}^n$, $|\psi\rangle\langle\psi|$ is Hermitian. -/
theorem isHermitian_pureStateDensity {n : Type*} (ψ : EuclideanSpace ℂ n) :
    (pureStateDensity ψ).IsHermitian := Matrix.pureStateDensity_isHermitian ψ
/-- For any $\psi \in \mathbb{C}^n$, $|\psi\rangle\langle\psi|$ is positive semidefinite. -/
theorem posSemidef_pureStateDensity {n : Type*} (ψ : EuclideanSpace ℂ n) :
    (pureStateDensity ψ).PosSemidef := Matrix.pureStateDensity_posSemidef ψ
/-- The trace of $|\psi\rangle\langle\psi|$ equals $\|\psi\|^2$. -/
theorem trace_pureStateDensity {n : Type*} [Fintype n] (ψ : EuclideanSpace ℂ n) :
    (pureStateDensity ψ).trace = (‖ψ‖ ^ 2 : ℂ) := by
  simpa using Matrix.trace_pureStateDensity (𝕜 := ℂ) ψ

/-- Rank-one sandwich identity $|\psi\rangle\langle\psi|\,A\,|\psi\rangle\langle\psi| =
\mathrm{Tr}(A\,|\psi\rangle\langle\psi|)\,|\psi\rangle\langle\psi|$. -/
theorem pureStateDensity_mul_mul_self {n : Type*} [Fintype n]
    (ψ : EuclideanSpace ℂ n) (A : Matrix n n ℂ) :
    pureStateDensity ψ * A * pureStateDensity ψ =
      (A * pureStateDensity ψ).trace • pureStateDensity ψ := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.trace, Matrix.diag_apply, Matrix.smul_apply,
    Matrix.pureStateDensity_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

/-- Squaring $|\psi\rangle\langle\psi|$ multiplies it by $\|\psi\|^2$. -/
theorem pureStateDensity_mul_pureStateDensity {n : Type*} [Fintype n] (ψ : EuclideanSpace ℂ n) :
    pureStateDensity ψ * pureStateDensity ψ = (‖ψ‖ ^ 2 : ℂ) • pureStateDensity ψ := by
  simpa using Matrix.pureStateDensity_mul_self (𝕜 := ℂ) ψ

/-- $|\psi\rangle\langle\psi|$ is a density matrix if and only if $\|\psi\| = 1$. -/
theorem isDensityMatrix_pureStateDensity_iff {n : Type*} [Fintype n] (ψ : EuclideanSpace ℂ n) :
    IsDensityMatrix (pureStateDensity ψ) ↔ ‖ψ‖ = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ Matrix.isDensityMatrix_pureStateDensity h⟩
  have hnorm : ‖ψ‖ ^ 2 = 1 := by
    exact_mod_cast (trace_pureStateDensity ψ ▸ h.trace : (‖ψ‖ ^ 2 : ℂ) = 1)
  nlinarith [norm_nonneg ψ]

/-- Bridge characterizing `IsDensityMatrix (pureStateDensity ψ)` via `IsNormalizedState ψ`. -/
theorem isDensityMatrix_pureStateDensity_iff_isNormalizedState {n : Type*} [Fintype n]
    (ψ : EuclideanSpace ℂ n) :
    IsDensityMatrix (pureStateDensity ψ) ↔ QuantumInformation.IsNormalizedState ψ := by
  rw [isDensityMatrix_pureStateDensity_iff, QuantumInformation.isNormalizedState_iff]

/-- A square complex matrix $\rho \in M_n(\mathbb{C})$ is a pure density matrix if $\rho^2 = \rho$
and $\rho$ is a density matrix. -/
def IsPureDensityMatrix {n : Type*} [Fintype n] (ρ : Matrix n n ℂ) : Prop :=
  IsDensityMatrix ρ ∧ ρ * ρ = ρ
/-- Definitional unfolding of `IsPureDensityMatrix`. -/
lemma isPureDensityMatrix_def {n : Type*} [Fintype n] (ρ : Matrix n n ℂ) :
    IsPureDensityMatrix ρ ↔ IsDensityMatrix ρ ∧ ρ * ρ = ρ := by rfl
/-- Characterization of `IsPureDensityMatrix` via `IsDensityMatrix` and idempotence. -/
@[simp, grind =] lemma isPureDensityMatrix_iff {n : Type*} [Fintype n] {ρ : Matrix n n ℂ} :
    IsPureDensityMatrix ρ ↔ IsDensityMatrix ρ ∧ ρ * ρ = ρ := by rfl
/-- Every pure density matrix is a density matrix. -/
lemma IsPureDensityMatrix.isDensityMatrix {n : Type*} [Fintype n] {ρ : Matrix n n ℂ}
    (hρ : IsPureDensityMatrix ρ) : IsDensityMatrix ρ := hρ.1
/-- Every pure density matrix is idempotent ($\rho * \rho = \rho$). -/
lemma IsPureDensityMatrix.mul_self {n : Type*} [Fintype n] {ρ : Matrix n n ℂ}
    (hρ : IsPureDensityMatrix ρ) : ρ * ρ = ρ := hρ.2
/-- Every pure density matrix is positive semidefinite. -/
lemma IsPureDensityMatrix.posSemidef {n : Type*} [Fintype n] {ρ : Matrix n n ℂ}
    (hρ : IsPureDensityMatrix ρ) : ρ.PosSemidef := hρ.1.posSemidef
/-- Every pure density matrix is Hermitian. -/
lemma IsPureDensityMatrix.isHermitian {n : Type*} [Fintype n] {ρ : Matrix n n ℂ}
    (hρ : IsPureDensityMatrix ρ) : ρ.IsHermitian := hρ.1.isHermitian
/-- Every pure density matrix has unit trace. -/
lemma IsPureDensityMatrix.trace_eq_one {n : Type*} [Fintype n] {ρ : Matrix n n ℂ}
    (hρ : IsPureDensityMatrix ρ) : ρ.trace = 1 := hρ.1.trace
/-- For any unit vector $\psi \in \mathbb{C}^n$, $|\psi\rangle\langle\psi|$ is pure. -/
theorem isPureDensityMatrix_pureStateDensity {n : Type*} [Fintype n] {ψ : EuclideanSpace ℂ n}
    (hψ : ‖ψ‖ = 1) : IsPureDensityMatrix (pureStateDensity ψ) :=
  ⟨Matrix.isDensityMatrix_pureStateDensity hψ, Matrix.pureStateDensity_mul_self_of_norm_eq_one hψ⟩
/-- $|\psi\rangle\langle\psi|$ is a pure density matrix if and only if $\|\psi\| = 1$. -/
@[grind =] theorem isPureDensityMatrix_pureStateDensity_iff {n : Type*} [Fintype n]
    (ψ : EuclideanSpace ℂ n) : IsPureDensityMatrix (pureStateDensity ψ) ↔ ‖ψ‖ = 1 :=
  ⟨fun h ↦ (isDensityMatrix_pureStateDensity_iff ψ).mp h.1, isPureDensityMatrix_pureStateDensity⟩

private lemma isHermitian_mul_self_iff_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    A * A = A ↔ ∀ i : n, hA.eigenvalues i ^ 2 = hA.eigenvalues i := by
  refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
  · have hu : A *ᵥ ⇑(hA.eigenvectorBasis i) = (hA.eigenvalues i : ℂ) • ⇑(hA.eigenvectorBasis i) :=
      by simpa [RCLike.real_smul_eq_coe_smul] using hA.mulVec_eigenvectorBasis i
    have hu2 : (hA.eigenvalues i : ℂ) • ⇑(hA.eigenvectorBasis i) =
        ((hA.eigenvalues i : ℂ) ^ 2) • ⇑(hA.eigenvectorBasis i) := by
      calc (hA.eigenvalues i : ℂ) • ⇑(hA.eigenvectorBasis i)
          = (A * A) *ᵥ ⇑(hA.eigenvectorBasis i) := by rw [h, hu]
        _ = ((hA.eigenvalues i : ℂ) ^ 2) • ⇑(hA.eigenvectorBasis i) := by
            rw [← mulVec_mulVec, hu, mulVec_smul, hu, smul_smul, sq]
    exact_mod_cast (smul_left_injective ℂ ((WithLp.equiv 2 (n → ℂ)).injective.ne
      (hA.eigenvectorBasis.orthonormal.ne_zero i)) hu2).symm
  · let U : Matrix n n ℂ := hA.eigenvectorUnitary.1
    let D : Matrix n n ℂ := diagonal (fun i ↦ (hA.eigenvalues i : ℂ))
    have hU1 : Uᴴ * U = 1 := by
      simpa only [U, star_eq_conjTranspose] using Unitary.coe_star_mul_self hA.eigenvectorUnitary
    have hspec : A = U * D * Uᴴ := by
      simpa [U, D, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def] using
        hA.spectral_theorem
    have hDD : D * D = D := by
      rw [diagonal_mul_diagonal]; congr 1; ext i
      exact_mod_cast (sq (hA.eigenvalues i)).symm.trans (h i)
    calc A * A
        = U * (D * ((Uᴴ * U) * D)) * Uᴴ := by
          conv_lhs => rw [hspec]
          simp only [Matrix.mul_assoc]
      _ = A := by rw [hU1, Matrix.one_mul, hDD, ← hspec]

/-- $\rho \in M_n(\mathbb{C})$ is a pure density matrix iff $\rho = |\psi\rangle\langle\psi|$ for
some unit vector $\psi \in \mathbb{C}^n$. -/
theorem IsPureDensityMatrix.exists_unit_pureStateDensity {n : Type*} [Fintype n]
    {ρ : Matrix n n ℂ} :
    IsPureDensityMatrix ρ ↔ ∃ ψ : EuclideanSpace ℂ n, ‖ψ‖ = 1 ∧ ρ = pureStateDensity ψ := by
  refine ⟨fun hρ ↦ ?_, fun ⟨ψ, hψ, hρ⟩ ↦ hρ ▸ isPureDensityMatrix_pureStateDensity hψ⟩
  classical
  have hH := hρ.isHermitian
  have heig_sq := (isHermitian_mul_self_iff_eigenvalues hH).mp hρ.mul_self
  have heig_idem : ∀ i : n, hH.eigenvalues i = 0 ∨ hH.eigenvalues i = 1 := fun i ↦
    (mul_eq_zero.mp (by linarith [heig_sq i] :
      hH.eigenvalues i * (hH.eigenvalues i - 1) = 0)).imp_right sub_eq_zero.mp
  have hsum : ∑ i : n, hH.eigenvalues i = 1 := by
    simpa using congr_arg Complex.re (hH.trace_eq_sum_eigenvalues.symm.trans hρ.trace_eq_one)
  obtain ⟨i₀, hi₀_ne⟩ : ∃ i : n, hH.eigenvalues i ≠ 0 := by
    by_contra! hall; simp [hall] at hsum
  have hi₀ : hH.eigenvalues i₀ = 1 := (heig_idem i₀).resolve_left hi₀_ne
  have hother : ∀ i : n, i ≠ i₀ → hH.eigenvalues i = 0 := fun i hi ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hρ.posSemidef.eigenvalues_nonneg j).mp
      (by linarith [Finset.add_sum_erase Finset.univ hH.eigenvalues (Finset.mem_univ i₀)])
      i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
  refine ⟨hH.eigenvectorBasis i₀, hH.eigenvectorBasis.orthonormal.1 i₀, ?_⟩
  have hspec : ρ = hH.eigenvectorUnitary.1 *
      diagonal (fun j ↦ (hH.eigenvalues j : ℂ)) * hH.eigenvectorUnitary.1ᴴ := by
    simpa [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def] using
      hH.spectral_theorem
  refine hspec.trans ?_; ext a b
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, conjTranspose_apply,
    Matrix.pureStateDensity_apply,
    show ∀ c j : n, (hH.eigenvectorUnitary.1 : Matrix n n ℂ) c j =
      (hH.eigenvectorBasis j).ofLp c from fun _ _ ↦ rfl,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact (Finset.sum_eq_single i₀ (fun k _ hki ↦ by simp [hother k hki])
    (fun hmem ↦ absurd (Finset.mem_univ i₀) hmem)).trans (by simp [hi₀])

/-- Rank-one sandwich identity $\rho A \rho = \mathrm{Tr}(A\rho)\,\rho$ for pure $\rho$. -/
theorem IsPureDensityMatrix.mul_mul_self {n : Type*} [Fintype n] {ρ : Matrix n n ℂ}
    (hρ : IsPureDensityMatrix ρ) (A : Matrix n n ℂ) : ρ * A * ρ = (A * ρ).trace • ρ := by
  obtain ⟨ψ, -, rfl⟩ := IsPureDensityMatrix.exists_unit_pureStateDensity.mp hρ
  exact pureStateDensity_mul_mul_self ψ A

/-- Every pure density matrix has purity $\mathrm{Tr}(\rho^2) = 1$. -/
theorem IsPureDensityMatrix.purity_eq_one {n : Type*} [Fintype n] {ρ : Matrix n n ℂ}
    (hρ : IsPureDensityMatrix ρ) : ρ.purity = 1 := by
  rw [Matrix.purity_apply, hρ.mul_self, hρ.trace_eq_one, RCLike.one_re]

/-- Every pure density matrix has rank $1$. -/
theorem IsPureDensityMatrix.rank_eq_one {n : Type*} [Fintype n] {ρ : Matrix n n ℂ}
    (hρ : IsPureDensityMatrix ρ) : ρ.rank = 1 := by
  obtain ⟨ψ, hψ, rfl⟩ := IsPureDensityMatrix.exists_unit_pureStateDensity.mp hρ
  have hnorm : ∑ i : n, star (ψ.ofLp i) * ψ.ofLp i = (1 : ℂ) := by
    have h1 : ∑ i : n, ‖ψ.ofLp i‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, hψ, one_pow]
    have h2 : ∑ i : n, ((‖ψ.ofLp i‖ ^ 2 : ℝ) : ℂ) = 1 := by exact_mod_cast h1
    simpa [Complex.star_def, Complex.conj_mul'] using h2
  let V₁ : Matrix n (Fin 1) ℂ := of fun i _ ↦ ψ.ofLp i
  have hV₁ : V₁ᴴ * V₁ = 1 := by
    ext i j; fin_cases i; fin_cases j
    simpa [V₁, Matrix.mul_apply, conjTranspose_apply] using hnorm
  have hfac : pureStateDensity ψ = V₁ * V₁ᴴ := by
    ext a b; simp [V₁, Matrix.mul_apply, conjTranspose_apply]
  have hr_le : (pureStateDensity ψ).rank ≤ 1 := by
    rw [hfac]
    exact (Matrix.rank_mul_le_left V₁ V₁ᴴ).trans
      (by simpa using Matrix.rank_le_card_width V₁)
  have hr_ge : 1 ≤ (pureStateDensity ψ).rank := by
    have h1 : V₁ᴴ * pureStateDensity ψ * V₁ = 1 := by
      rw [hfac]
      calc V₁ᴴ * (V₁ * V₁ᴴ) * V₁
          = (V₁ᴴ * V₁) * (V₁ᴴ * V₁) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hV₁, Matrix.mul_one]
    have hcard : (1 : Matrix (Fin 1) (Fin 1) ℂ).rank = 1 := by
      rw [Matrix.rank_one, Fintype.card_fin]
    exact hcard.symm.trans_le
      (h1 ▸ (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _))
  exact le_antisymm hr_le hr_ge

/-- Partial low-rank eigendecomposition $\rho = V_1 \mathrm{diag}(\lambda) V_1^{\mathrm{H}}$ with
orthonormal columns $V_1^{\mathrm{H}} V_1 = I_r$ and positive eigenvalues $\lambda_k > 0$. -/
def IsLowRankEigenDecomp {N r : Type*} [Fintype N] [Fintype r] [DecidableEq r]
    (ρ : Matrix N N ℂ) (V₁ : Matrix N r ℂ) (lam : r → ℝ) : Prop :=
  V₁.IsUnitaryCols ∧ (∀ k, 0 < lam k) ∧ ρ = V₁ * diagonal (fun k ↦ (lam k : ℂ)) * V₁ᴴ
/-- Definitional unfolding of `IsLowRankEigenDecomp`. -/
lemma isLowRankEigenDecomp_def {N r : Type*} [Fintype N] [Fintype r] [DecidableEq r]
    (ρ : Matrix N N ℂ) (V₁ : Matrix N r ℂ) (lam : r → ℝ) :
    IsLowRankEigenDecomp ρ V₁ lam ↔
      V₁.IsUnitaryCols ∧ (∀ k, 0 < lam k) ∧ ρ = V₁ * diagonal (fun k ↦ (lam k : ℂ)) * V₁ᴴ := by
  rfl
/-- Characterization of `IsLowRankEigenDecomp`. -/
@[simp, grind =]
lemma isLowRankEigenDecomp_iff {N r : Type*} [Fintype N] [Fintype r] [DecidableEq r]
    {ρ : Matrix N N ℂ} {V₁ : Matrix N r ℂ} {lam : r → ℝ} :
    IsLowRankEigenDecomp ρ V₁ lam ↔
      V₁.IsUnitaryCols ∧ (∀ k, 0 < lam k) ∧ ρ = V₁ * diagonal (fun k ↦ (lam k : ℂ)) * V₁ᴴ := by
  rfl

section LowRankProps

variable {N r : Type*} [Fintype N] [Fintype r] [DecidableEq r]
  {ρ : Matrix N N ℂ} {V₁ : Matrix N r ℂ} {lam : r → ℝ}

/-- The support factor $V_1$ in a partial low-rank eigendecomposition has orthonormal columns. -/
lemma IsLowRankEigenDecomp.isUnitaryCols (h : IsLowRankEigenDecomp ρ V₁ lam) : V₁.IsUnitaryCols :=
  h.1
/-- Every active eigenvalue $\lambda_k$ in a partial low-rank eigendecomposition is positive. -/
lemma IsLowRankEigenDecomp.lam_pos (h : IsLowRankEigenDecomp ρ V₁ lam) (k : r) : 0 < lam k :=
    h.2.1 k
/-- Matrix factorization identity $\rho = V_1 \mathrm{diag}(\lambda) V_1^{\mathrm{H}}$. -/
lemma IsLowRankEigenDecomp.eq_mul_diagonal_mul_conjTranspose (h : IsLowRankEigenDecomp ρ V₁ lam) :
    ρ = V₁ * diagonal (fun k ↦ (lam k : ℂ)) * V₁ᴴ := h.2.2

/-- Any matrix admitting a partial low-rank eigendecomposition is Hermitian. -/
theorem IsLowRankEigenDecomp.isHermitian (h : IsLowRankEigenDecomp ρ V₁ lam) : ρ.IsHermitian := by
  rw [h.2.2, IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    diagonal_conjTranspose, show star (fun k : r ↦ (lam k : ℂ)) = fun k ↦ (lam k : ℂ) from
      funext fun k ↦ Complex.conj_ofReal (lam k), Matrix.mul_assoc]

/-- Any matrix admitting a partial low-rank eigendecomposition is positive semidefinite. -/
theorem IsLowRankEigenDecomp.posSemidef (h : IsLowRankEigenDecomp ρ V₁ lam) : ρ.PosSemidef := by
  let S : Matrix r r ℂ := diagonal (fun k ↦ (Real.sqrt (lam k) : ℂ))
  have hS : Sᴴ * S = diagonal (fun k ↦ (lam k : ℂ)) := by
    rw [diagonal_conjTranspose,
      diagonal_mul_diagonal]; refine congr_arg diagonal (funext fun k ↦ ?_)
    simp only [Pi.star_apply, RCLike.star_def, Complex.conj_ofReal]
    norm_cast; exact Real.mul_self_sqrt (h.lam_pos k).le
  have hfac : (S * V₁ᴴ)ᴴ * (S * V₁ᴴ) = ρ := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc Sᴴ S V₁ᴴ, hS, ← Matrix.mul_assoc, ← h.2.2]
  exact hfac ▸ posSemidef_conjTranspose_mul_self (S * V₁ᴴ)

/-- For every $m \ge 1$, $\rho^m = V_1 \mathrm{diag}(\lambda^m) V_1^{\mathrm{H}}$. -/
theorem IsLowRankEigenDecomp.pow_eq [DecidableEq N] (h : IsLowRankEigenDecomp ρ V₁ lam) :
    ∀ m : ℕ, 1 ≤ m → ρ ^ m = V₁ * diagonal (fun k ↦ ((lam k : ℂ) ^ m)) * V₁ᴴ := by
  intro m hm; induction m with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hm with h0 | hlt
    · obtain rfl : m = 0 := by omega
      simpa using h.2.2
    · rw [pow_succ, ih (by omega)]; conv_lhs => rw [h.2.2]
      calc (V₁ * diagonal (fun k ↦ (lam k : ℂ) ^ m) * V₁ᴴ) *
          (V₁ * diagonal (fun k ↦ (lam k : ℂ)) * V₁ᴴ)
        = V₁ * ((diagonal (fun k ↦ (lam k : ℂ) ^ m) * (V₁ᴴ * V₁)) *
            diagonal (fun k ↦ (lam k : ℂ))) * V₁ᴴ := by simp only [Matrix.mul_assoc]
      _ = V₁ * diagonal (fun k ↦ (lam k : ℂ) ^ (m + 1)) * V₁ᴴ := by
          rw [isUnitaryCols_iff.mp h.1, Matrix.mul_one, diagonal_mul_diagonal]
          simp only [pow_succ]

/-- The trace of $\rho = V_1 \mathrm{diag}(\lambda) V_1^{\mathrm{H}}$ equals $\sum_k \lambda_k$. -/
theorem IsLowRankEigenDecomp.trace_eq (h : IsLowRankEigenDecomp ρ V₁ lam) :
    ρ.trace = ∑ k : r, (lam k : ℂ) := by
  rw [h.2.2, Matrix.trace_mul_cycle, isUnitaryCols_iff.mp h.1, Matrix.one_mul, trace_diagonal]
/-- For every $m \ge 1$, $\mathrm{Tr}(\rho^m) = \sum_k \lambda_k^m$. -/
theorem IsLowRankEigenDecomp.trace_pow_eq [DecidableEq N] (h : IsLowRankEigenDecomp ρ V₁ lam)
    (m : ℕ) (hm : 1 ≤ m) : (ρ ^ m).trace = ∑ k : r, ((lam k : ℂ) ^ m) := by
  rw [h.pow_eq m hm, Matrix.trace_mul_cycle, isUnitaryCols_iff.mp h.1, Matrix.one_mul,
    trace_diagonal]

/-- Exact rank $\mathrm{rank}(\rho) = |r|$ for a partial low-rank eigendecomposition. -/
theorem IsLowRankEigenDecomp.rank_eq_card (h : IsLowRankEigenDecomp ρ V₁ lam) :
    ρ.rank = Fintype.card r := by
  apply le_antisymm
  · rw [h.2.2, Matrix.mul_assoc]; exact (rank_mul_le_left _ _).trans h.1.rank_eq_card.le
  · have hD : V₁ᴴ * ρ * V₁ = diagonal (fun k ↦ (lam k : ℂ)) := by
      rw [h.2.2]; simp only [Matrix.mul_assoc, isUnitaryCols_iff.mp h.1, Matrix.mul_one]
      rw [← Matrix.mul_assoc, isUnitaryCols_iff.mp h.1, Matrix.one_mul]
    have hD_rank : (diagonal (fun k ↦ (lam k : ℂ))).rank = Fintype.card r := by
      rw [Matrix.rank_diagonal]
      exact Fintype.card_congr ⟨fun x ↦ x.1,
        fun k ↦ ⟨k, Complex.ofReal_ne_zero.mpr (h.lam_pos k).ne'⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    exact (hD_rank.symm.trans (congr_arg Matrix.rank hD.symm)).trans_le
      ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _))

/-- $\rho = V_1 \mathrm{diag}(\lambda) V_1^{\mathrm{H}}$ is a density matrix iff
$\sum_k \lambda_k = 1$. -/
theorem IsLowRankEigenDecomp.isDensityMatrix_iff (h : IsLowRankEigenDecomp ρ V₁ lam) :
    IsDensityMatrix ρ ↔ ∑ k : r, lam k = 1 := by
  rw [Papers.arxiv_2508_21200.isDensityMatrix_iff, and_iff_right h.posSemidef, h.trace_eq,
    ← Complex.ofReal_sum, Complex.ofReal_eq_one]

end LowRankProps

/-- Every positive-semidefinite matrix $\rho \in M_N(\mathbb{C})$ admits a canonical partial
low-rank eigendecomposition over `Fin ρ.rank` with antitone positive eigenvalues. -/
theorem exists_isLowRankEigenDecomp_of_posSemidef {N : Type*} [Fintype N]
    {ρ : Matrix N N ℂ} (hρ : ρ.PosSemidef) :
    ∃ (V₁ : Matrix N (Fin ρ.rank) ℂ) (lam : Fin ρ.rank → ℝ),
      Antitone lam ∧ IsLowRankEigenDecomp ρ V₁ lam := by
  classical
  let hH := hρ.isHermitian
  let eN : Fin (Fintype.card N) ≃ N := Fintype.equivOfCardEq (Fintype.card_fin _)
  have heig : ∀ j, hH.eigenvalues (eN j) = hH.eigenvalues₀ j := fun j ↦ by
    simp [IsHermitian.eigenvalues, eN]
  have hcard : Fintype.card {j : Fin (Fintype.card N) // hH.eigenvalues₀ j ≠ 0} = ρ.rank := by
    rw [hH.rank_eq_card_non_zero_eigs]
    exact Fintype.card_congr ⟨fun x ↦ ⟨eN x.1, by rw [heig]; exact x.2⟩,
      fun y ↦ ⟨eN.symm y.1, by simpa only [← heig, eN.apply_symm_apply] using y.2⟩,
      fun x ↦ Subtype.ext (eN.symm_apply_apply x.1), fun y ↦ Subtype.ext (eN.apply_symm_apply y.1)⟩
  let er := Fintype.orderIsoFinOfCardEq _ hcard
  let idx : Fin ρ.rank → N := fun k ↦ eN (er k).1
  have hidx : Function.Injective idx := fun _ _ hk ↦ er.injective (Subtype.ext (eN.injective hk))
  let U : Matrix N N ℂ := hH.eigenvectorUnitary.1
  refine ⟨U.submatrix id idx, fun k ↦ hH.eigenvalues₀ (er k).1,
    fun _ _ hab ↦ hH.eigenvalues₀_antitone (er.monotone hab), ?_, fun k ↦ ?_, ?_⟩
  · rw [isUnitaryCols_iff]
    have hU : Uᴴ * U = 1 := by
      simpa only [U, star_eq_conjTranspose] using Unitary.coe_star_mul_self hH.eigenvectorUnitary
    ext k₁ k₂; simpa [Matrix.mul_apply, Matrix.one_apply, hidx.eq_iff] using
      congr_fun (congr_fun hU (idx k₁)) (idx k₂)
  · exact lt_of_le_of_ne
      (by simpa only [← heig] using hρ.eigenvalues_nonneg (eN (er k).1)) (er k).2.symm
  · have hspec : ρ = U * diagonal (fun j ↦ (hH.eigenvalues j : ℂ)) * Uᴴ := by
      simpa [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def] using
        hH.spectral_theorem
    refine hspec.trans ?_; ext a b
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, conjTranspose_apply, submatrix_apply, id_eq,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← heig]
    symm
    rw [← Finset.sum_image (f := fun x : N ↦ U a x * (hH.eigenvalues x : ℂ) * star (U b x))
      (fun _ _ _ _ hk ↦ hidx hk)]
    refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ ?_
    have hx0 : hH.eigenvalues x = 0 := by
      by_contra hne
      exact hx (Finset.mem_image.mpr
        ⟨er.symm ⟨eN.symm x, by rwa [← heig (eN.symm x), eN.apply_symm_apply]⟩,
          Finset.mem_univ _, by simp [idx]⟩)
    simp [hx0]

/-- Concrete pure density matrix witness $\mathrm{diag}(1, 0)$ on `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem isPureDensityMatrix_single_zero_fin_two :
    IsPureDensityMatrix (pureStateDensity (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))) :=
  isPureDensityMatrix_pureStateDensity (by simp)
/-- Concrete positive witness for `IsPureDensityMatrix` on `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem exists_isPureDensityMatrix_fin_two : ∃ ρ : Matrix (Fin 2) (Fin 2) ℂ,
    IsPureDensityMatrix ρ :=
  ⟨_, isPureDensityMatrix_single_zero_fin_two⟩
/-- Concrete positive witness for `IsDensityMatrix` on `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem exists_isDensityMatrix_fin_two : ∃ ρ : Matrix (Fin 2) (Fin 2) ℂ, IsDensityMatrix ρ :=
  ⟨_, isPureDensityMatrix_single_zero_fin_two.isDensityMatrix⟩
/-- Concrete negative witness for `IsDensityMatrix` on `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem exists_not_isDensityMatrix_fin_two : ∃ ρ : Matrix (Fin 2) (Fin 2) ℂ, ¬ IsDensityMatrix ρ :=
  ⟨0, not_isDensityMatrix_zero⟩
/-- The maximally mixed state $\frac{1}{2} I_2$ is a density matrix that is not pure. -/
theorem exists_isDensityMatrix_not_isPureDensityMatrix_fin_two :
    ∃ ρ : Matrix (Fin 2) (Fin 2) ℂ, IsDensityMatrix ρ ∧ ¬ IsPureDensityMatrix ρ := by
  refine ⟨(1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ),
    isDensityMatrix_iff.mpr ⟨PosSemidef.one.smul (by positivity), by simp [Matrix.trace]⟩, ?_⟩
  rw [isPureDensityMatrix_iff, not_and_or]; right; intro hsq
  have h00 := congr_fun (congr_fun hsq 0) 0
  simp only [smul_mul_smul_comm, mul_one, Matrix.smul_apply, Matrix.one_apply_eq,
    RCLike.real_smul_eq_coe_mul] at h00; norm_num at h00
/-- Concrete negative witness for `IsPureDensityMatrix` on `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem exists_not_isPureDensityMatrix_fin_two :
    ∃ ρ : Matrix (Fin 2) (Fin 2) ℂ, ¬ IsPureDensityMatrix ρ :=
  let ⟨ρ, _, hnp⟩ := exists_isDensityMatrix_not_isPureDensityMatrix_fin_two; ⟨ρ, hnp⟩
/-- Concrete positive witness for `IsLowRankEigenDecomp` on `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem exists_isLowRankEigenDecomp_fin_two :
    ∃ (ρ : Matrix (Fin 2) (Fin 2) ℂ) (V₁ : Matrix (Fin 2) (Fin 1) ℂ) (lam : Fin 1 → ℝ),
      IsLowRankEigenDecomp ρ V₁ lam := by
  let V₁ : Matrix (Fin 2) (Fin 1) ℂ := of fun i _ ↦ if i = 0 then 1 else 0
  refine ⟨V₁ * diagonal (fun _ : Fin 1 ↦ (1 : ℂ)) * V₁ᴴ, V₁, fun _ ↦ 1, ?_, fun _ ↦ one_pos, rfl⟩
  rw [isUnitaryCols_iff]; ext i j; fin_cases i; fin_cases j; simp [V₁, Matrix.mul_apply]
/-- Concrete negative witness for `IsLowRankEigenDecomp` on `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem exists_not_isLowRankEigenDecomp_fin_two :
    ∃ (ρ : Matrix (Fin 2) (Fin 2) ℂ) (V₁ : Matrix (Fin 2) (Fin 1) ℂ) (lam : Fin 1 → ℝ),
      ¬ IsLowRankEigenDecomp ρ V₁ lam :=
  ⟨0, 0, fun _ ↦ 1, fun h ↦ not_isUnitaryCols_zero h.isUnitaryCols⟩

end DensityAndLowRank

/-! ### 2. Componentwise Matrix Division (`cwd`) and Vector Division (`vecCwd`) -/

section ComponentwiseDivision

/-- Componentwise (Hadamard) division $\mathrm{cwd}(A, B)_{i j} = A_{i j} / B_{i j}$. -/
def cwd {m n α : Type*} [Div α] (A B : Matrix m n α) : Matrix m n α :=
  of fun i j ↦ A i j / B i j
/-- Definitional formula for `cwd`. -/
lemma cwd_def {m n α : Type*} [Div α] (A B : Matrix m n α) :
    cwd A B = of fun i j ↦ A i j / B i j := by rfl
/-- Entrywise evaluation of `cwd`. -/
@[simp, grind =] lemma cwd_apply {m n α : Type*} [Div α] (A B : Matrix m n α) (i : m) (j : n) :
    cwd A B i j = A i j / B i j := by rfl
/-- Componentwise division with zero numerator vanishes. -/
@[simp] lemma cwd_zero_left {m n α : Type*} [GroupWithZero α] (B : Matrix m n α) :
    cwd (0 : Matrix m n α) B = 0 := by ext i j; simp
/-- Componentwise division distributes over matrix addition in the numerator. -/
theorem cwd_add_left {m n α : Type*} [DivisionSemiring α] (A₁ A₂ B : Matrix m n α) :
    cwd (A₁ + A₂) B = cwd A₁ B + cwd A₂ B := by ext i j; simp [add_div]
/-- Componentwise division commutes with scalar multiplication in the numerator. -/
theorem cwd_smul_left {m n α : Type*} [Semifield α] (c : α) (A B : Matrix m n α) :
    cwd (c • A) B = c • cwd A B := by ext i j; simp [mul_div_assoc]
/-- Componentwise division commutes with matrix transposition. -/
theorem cwd_transpose {m n α : Type*} [Div α] (A B : Matrix m n α) :
    (cwd A B)ᵀ = cwd Aᵀ Bᵀ := by rfl
/-- Conjugate transposition distributes over componentwise division. -/
theorem cwd_conjTranspose {m n α : Type*} [CommGroupWithZero α] [StarMul α]
    (A B : Matrix m n α) : (cwd A B)ᴴ = cwd Aᴴ Bᴴ := by ext i j; simp [star_div₀]
/-- Left Hadamard cancellation $B \odot \mathrm{cwd}(A, B) = A$ when entries of $B$ are nonzero. -/
theorem hadamard_cwd_cancel {m n α : Type*} [CommGroupWithZero α]
    {B : Matrix m n α} (hB : ∀ i j, B i j ≠ 0) (A : Matrix m n α) :
    hadamard B (cwd A B) = A := by ext i j; exact mul_div_cancel₀ (A i j) (hB i j)
/-- Right Hadamard cancellation $\mathrm{cwd}(B \odot A, B) = A$ when entries of $B$ are nonzero. -/
theorem cwd_hadamard_cancel {m n α : Type*} [CommGroupWithZero α]
    {B : Matrix m n α} (hB : ∀ i j, B i j ≠ 0) (A : Matrix m n α) :
    cwd (hadamard B A) B = A := by ext i j; exact mul_div_cancel_left₀ (A i j) (hB i j)
/-- Unique Hadamard equation characterization $B \odot X = A \iff X = \mathrm{cwd}(A, B)$. -/
theorem hadamard_eq_iff_eq_cwd {m n α : Type*} [CommGroupWithZero α]
    {B : Matrix m n α} (hB : ∀ i j, B i j ≠ 0) (A X : Matrix m n α) :
    hadamard B X = A ↔ X = cwd A B :=
  ⟨fun h ↦ by rw [← h, cwd_hadamard_cancel hB], fun h ↦ by rw [h, hadamard_cwd_cancel hB]⟩

/-- Componentwise division $\mathrm{vecCwd}(x, y)_i = x_i / y_i$ of two vectors. -/
def vecCwd {m α : Type*} [Div α] (x y : m → α) : m → α := fun i ↦ x i / y i
/-- Definitional formula for `vecCwd`. -/
lemma vecCwd_def {m α : Type*} [Div α] (x y : m → α) : vecCwd x y = fun i ↦ x i / y i := by rfl
/-- Entrywise evaluation of `vecCwd`. -/
@[simp, grind =] lemma vecCwd_apply {m α : Type*} [Div α] (x y : m → α) (i : m) :
    vecCwd x y i = x i / y i := by rfl
/-- Columnwise compatibility between `cwd` and `vecCwd`. -/
theorem cwd_col_eq_vecCwd {m n α : Type*} [Div α] (A B : Matrix m n α) (j : n) :
    (fun i ↦ cwd A B i j) = vecCwd (fun i ↦ A i j) (fun i ↦ B i j) := by rfl

end ComponentwiseDivision

/-! ### 3. Commutator Calculus, q-LL and q-LLG Generators, and Picard Truncation -/

section QLLAndQLLGGenerators

/-- Universal idempotent triple-commutator identity $[e, [e, [e, a]]] = [e, a]$ when $e^2 = e$. -/
theorem lie_lie_lie_of_idempotent {R : Type*} [Ring R] {e : R} (he : e * e = e) (a : R) :
    ⁅e, ⁅e, ⁅e, a⁆⁆⁆ = ⁅e, a⁆ := by
  have he_left : ∀ x : R, e * (e * x) = e * x := fun x ↦ by rw [← mul_assoc, he]
  simp only [Ring.lie_def, mul_sub, sub_mul, mul_assoc, he_left, he]; abel

private lemma matrix_lie_lie_lie_of_mul_self {n R : Type*} [Fintype n] [Ring R]
    {e : Matrix n n R} (he : e * e = e) (a : Matrix n n R) :
    ⁅e, ⁅e, ⁅e, a⁆⁆⁆ = ⁅e, a⁆ := by classical exact lie_lie_lie_of_idempotent he a
private lemma matrix_lie_add {n R : Type*} [Fintype n] [Ring R] (A B C : Matrix n n R) :
    ⁅A, B + C⁆ = ⁅A, B⁆ + ⁅A, C⁆ := by
      simp only [Ring.lie_def, Matrix.mul_add, Matrix.add_mul]; abel
private lemma matrix_lie_sub {n R : Type*} [Fintype n] [Ring R] (A B C : Matrix n n R) :
    ⁅A, B - C⁆ = ⁅A, B⁆ - ⁅A, C⁆ := by
      simp only [Ring.lie_def, Matrix.mul_sub, Matrix.sub_mul]; abel
private lemma matrix_lie_smul {n R : Type*} [Fintype n] [CommRing R]
    (c : R) (A B : Matrix n n R) : ⁅A, c • B⁆ = c • ⁅A, B⁆ := by
  simp only [Ring.lie_def, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
/-- Conjugate transposition negates the matrix commutator. -/
theorem conjTranspose_lie {n R : Type*} [Fintype n] [Ring R] [StarRing R]
    (A B : Matrix n n R) : ⁅A, B⁆ᴴ = -⁅Aᴴ, Bᴴ⁆ := by
  simp only [Ring.lie_def, conjTranspose_sub, conjTranspose_mul, neg_sub]
/-- Over a commutative ring, every matrix commutator has trace zero. -/
theorem trace_lie_eq_zero {n R : Type*} [Fintype n] [CommRing R] (A B : Matrix n n R) :
    ⁅A, B⁆.trace = 0 := by rw [Ring.lie_def, trace_sub, trace_mul_comm A B, sub_self]
/-- Bridge identifying `(⁅A, B⁆).toEuclideanLin` with `QuantumInformation.commutatorOp`. -/
theorem toEuclideanLin_lie {n : Type*} [Fintype n] [DecidableEq n] (A B : Matrix n n ℂ) :
    (⁅A, B⁆).toEuclideanLin =
      QuantumInformation.commutatorOp A.toEuclideanLin B.toEuclideanLin := by
  rw [QuantumInformation.commutatorOp_eq_lie, Ring.lie_def, Ring.lie_def, map_sub,
    Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same]; rfl

private lemma star_I_div_ofReal (hbar : ℝ) :
    star (Complex.I / (hbar : ℂ)) = -(Complex.I / (hbar : ℂ)) := by
  rw [star_div₀, Complex.star_def, Complex.conj_I, Complex.conj_ofReal, neg_div]
private lemma star_ofReal_div_ofReal (kappa hbar : ℝ) :
    star ((kappa : ℂ) / (hbar : ℂ)) = (kappa : ℂ) / (hbar : ℂ) := by
  rw [star_div₀, Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal]
private lemma star_I_mul_ofReal (kappa : ℝ) :
    star (Complex.I * (kappa : ℂ)) = -(Complex.I * (kappa : ℂ)) := by simp [mul_comm]

/-- Effective Lax commutator generator $K_{\mathrm{qLLG}}(v) =
\frac{\mathrm{i}}{\hslash} H + \mathrm{i}\kappa v$ of the q-LLG equation. -/
noncomputable def qLLGGenerator {n : Type*} (hbar kappa : ℝ) (H v : Matrix n n ℂ) :
    Matrix n n ℂ := (Complex.I / (hbar : ℂ)) • H + (Complex.I * (kappa : ℂ)) • v
/-- Definitional formula for `qLLGGenerator`. -/
lemma qLLGGenerator_def {n : Type*} (hbar kappa : ℝ) (H v : Matrix n n ℂ) :
    qLLGGenerator hbar kappa H v = (Complex.I / (hbar : ℂ)) • H + (Complex.I * (kappa : ℂ)) • v :=
  by rfl
/-- Entrywise evaluation of `qLLGGenerator`. -/
@[simp, grind =]
lemma qLLGGenerator_apply {n : Type*} (hbar kappa : ℝ) (H v : Matrix n n ℂ) (i j : n) :
    qLLGGenerator hbar kappa H v i j =
      (Complex.I / (hbar : ℂ)) * H i j + (Complex.I * (kappa : ℂ)) * v i j := by rfl

variable {n : Type*} [Fintype n]

/-- Right-hand side $\frac{\mathrm{i}}{\hslash}[\rho, H] - \frac{\kappa}{\hslash}[\rho, [\rho, H]]$
of the quantum Landau–Lifshitz (q-LL) equation. -/
noncomputable def qLLRHS (hbar kappa : ℝ) (H ρ : Matrix n n ℂ) : Matrix n n ℂ :=
  (Complex.I / (hbar : ℂ)) • ⁅ρ, H⁆ - ((kappa : ℂ) / (hbar : ℂ)) • ⁅ρ, ⁅ρ, H⁆⁆
/-- Definitional formula for `qLLRHS`. -/
lemma qLLRHS_def (hbar kappa : ℝ) (H ρ : Matrix n n ℂ) : qLLRHS hbar kappa H ρ =
    (Complex.I / (hbar : ℂ)) • ⁅ρ, H⁆ - ((kappa : ℂ) / (hbar : ℂ)) • ⁅ρ, ⁅ρ, H⁆⁆ := by rfl
/-- Entrywise evaluation of `qLLRHS`. -/
@[simp, grind =] lemma qLLRHS_apply (hbar kappa : ℝ) (H ρ : Matrix n n ℂ) (i j : n) :
    qLLRHS hbar kappa H ρ i j =
      (Complex.I / (hbar : ℂ)) * ⁅ρ, H⁆ i j -
        ((kappa : ℂ) / (hbar : ℂ)) * ⁅ρ, ⁅ρ, H⁆⁆ i j := by rfl

/-- Effective Lax commutator generator $K_{\mathrm{qLL}}(\rho) =
\frac{\mathrm{i}}{\hslash} H - \frac{\kappa}{\hslash}[\rho, H]$ of the q-LL equation. -/
noncomputable def qLLGenerator (hbar kappa : ℝ) (H ρ : Matrix n n ℂ) : Matrix n n ℂ :=
  (Complex.I / (hbar : ℂ)) • H - ((kappa : ℂ) / (hbar : ℂ)) • ⁅ρ, H⁆
/-- Definitional formula for `qLLGenerator`. -/
lemma qLLGenerator_def (hbar kappa : ℝ) (H ρ : Matrix n n ℂ) : qLLGenerator hbar kappa H ρ =
    (Complex.I / (hbar : ℂ)) • H - ((kappa : ℂ) / (hbar : ℂ)) • ⁅ρ, H⁆ := by rfl
/-- Entrywise evaluation of `qLLGenerator`. -/
@[simp, grind =] lemma qLLGenerator_apply (hbar kappa : ℝ) (H ρ : Matrix n n ℂ) (i j : n) :
    qLLGenerator hbar kappa H ρ i j =
      (Complex.I / (hbar : ℂ)) * H i j - ((kappa : ℂ) / (hbar : ℂ)) * ⁅ρ, H⁆ i j := by rfl

/-- The q-LL right-hand side equals the Lax commutator $[\rho, K_{\mathrm{qLL}}(\rho)]$. -/
theorem qLLRHS_eq_lie_qLLGenerator (hbar kappa : ℝ) (H ρ : Matrix n n ℂ) :
    qLLRHS hbar kappa H ρ = ⁅ρ, qLLGenerator hbar kappa H ρ⁆ := by
  rw [qLLRHS_def, qLLGenerator_def, matrix_lie_sub, matrix_lie_smul, matrix_lie_smul]
/-- When $H$ and $\rho$ are Hermitian, `qLLGenerator hbar kappa H ρ` is skew-Hermitian. -/
theorem conjTranspose_qLLGenerator_of_isHermitian {hbar kappa : ℝ} {H ρ : Matrix n n ℂ}
    (hH : H.IsHermitian) (hρ : ρ.IsHermitian) :
    (qLLGenerator hbar kappa H ρ)ᴴ = -qLLGenerator hbar kappa H ρ := by
  rw [qLLGenerator_def, conjTranspose_sub, conjTranspose_smul, conjTranspose_smul,
    conjTranspose_lie, hH.eq, hρ.eq, star_I_div_ofReal, star_ofReal_div_ofReal, smul_neg,
    neg_smul, sub_neg_eq_add, neg_sub]; abel
/-- Skew-Hermitian Lax commutator representation of `qLLRHS` when $H$ and $\rho$ are Hermitian. -/
theorem qLLRHS_eq_lie_skewHermitian {hbar kappa : ℝ} {H ρ : Matrix n n ℂ}
    (hH : H.IsHermitian) (hρ : ρ.IsHermitian) :
    ∃ K : Matrix n n ℂ, Kᴴ = -K ∧ qLLRHS hbar kappa H ρ = ⁅ρ, K⁆ :=
  ⟨qLLGenerator hbar kappa H ρ, conjTranspose_qLLGenerator_of_isHermitian hH hρ,
    qLLRHS_eq_lie_qLLGenerator hbar kappa H ρ⟩
/-- Adjoint equivariance of `qLLRHS` when $H$ is Hermitian. -/
theorem conjTranspose_qLLRHS {hbar kappa : ℝ} {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (ρ : Matrix n n ℂ) : (qLLRHS hbar kappa H ρ)ᴴ = qLLRHS hbar kappa H ρᴴ := by
  have hneg : ∀ A B : Matrix n n ℂ, ⁅A, -B⁆ = -⁅A, B⁆ := fun A B ↦ by
    simp only [Ring.lie_def, Matrix.mul_neg, Matrix.neg_mul]; abel
  rw [qLLRHS_def, qLLRHS_def, conjTranspose_sub, conjTranspose_smul, conjTranspose_smul,
    conjTranspose_lie ρ H, conjTranspose_lie ρ ⁅ρ, H⁆, conjTranspose_lie ρ H,
    hneg, neg_neg, hH.eq, star_I_div_ofReal, star_ofReal_div_ofReal, neg_smul, smul_neg, neg_neg]
/-- When $H$ and $\rho$ are Hermitian, `qLLRHS hbar kappa H ρ` is Hermitian. -/
theorem isHermitian_qLLRHS {hbar kappa : ℝ} {H ρ : Matrix n n ℂ}
    (hH : H.IsHermitian) (hρ : ρ.IsHermitian) : (qLLRHS hbar kappa H ρ).IsHermitian := by
  rw [IsHermitian, conjTranspose_qLLRHS hH, hρ.eq]
/-- The trace of `qLLRHS hbar kappa H ρ` always vanishes. -/
@[simp] theorem trace_qLLRHS_eq_zero (hbar kappa : ℝ) (H ρ : Matrix n n ℂ) :
    (qLLRHS hbar kappa H ρ).trace = 0 := by
  rw [qLLRHS_eq_lie_qLLGenerator, trace_lie_eq_zero]

/-- Implicit velocity relation $v = \frac{\mathrm{i}}{\hslash}[\rho, H] +
\mathrm{i}\kappa [\rho, v]$ of the quantum Landau–Lifshitz–Gilbert (q-LLG) equation. -/
def IsQLLGVelocity (hbar kappa : ℝ) (H ρ v : Matrix n n ℂ) : Prop :=
  v = (Complex.I / (hbar : ℂ)) • ⁅ρ, H⁆ + (Complex.I * (kappa : ℂ)) • ⁅ρ, v⁆
/-- Definitional unfolding of `IsQLLGVelocity`. -/
lemma isQLLGVelocity_def (hbar kappa : ℝ) (H ρ v : Matrix n n ℂ) : IsQLLGVelocity hbar kappa H ρ v ↔
    v = (Complex.I / (hbar : ℂ)) • ⁅ρ, H⁆ + (Complex.I * (kappa : ℂ)) • ⁅ρ, v⁆ := by rfl
/-- Characterization of `IsQLLGVelocity`. -/
@[simp, grind =] lemma isQLLGVelocity_iff {hbar kappa : ℝ} {H ρ v : Matrix n n ℂ} :
    IsQLLGVelocity hbar kappa H ρ v ↔
      v = (Complex.I / (hbar : ℂ)) • ⁅ρ, H⁆ + (Complex.I * (kappa : ℂ)) • ⁅ρ, v⁆ := by rfl

private lemma IsQLLGVelocity.sub_lie {hbar kappa : ℝ} {H ρ v : Matrix n n ℂ}
    (hv : IsQLLGVelocity hbar kappa H ρ v) :
    v - (Complex.I * (kappa : ℂ)) • ⁅ρ, v⁆ = (Complex.I / (hbar : ℂ)) • ⁅ρ, H⁆ := by
  conv_lhs => enter [1]; rw [isQLLGVelocity_iff.mp hv]
  exact add_sub_cancel_right _ _

/-- Any q-LLG velocity $v$ equals the Lax commutator $[\rho, K_{\mathrm{qLLG}}(v)]$. -/
theorem IsQLLGVelocity.eq_lie_qLLGGenerator {hbar kappa : ℝ} {H ρ v : Matrix n n ℂ}
    (hv : IsQLLGVelocity hbar kappa H ρ v) : v = ⁅ρ, qLLGGenerator hbar kappa H v⁆ := by
  rw [qLLGGenerator_def, matrix_lie_add, matrix_lie_smul, matrix_lie_smul,
    ← isQLLGVelocity_iff.mp hv]
/-- Every velocity $v$ satisfying `IsQLLGVelocity` has trace zero. -/
theorem IsQLLGVelocity.trace_eq_zero {hbar kappa : ℝ} {H ρ v : Matrix n n ℂ}
    (hv : IsQLLGVelocity hbar kappa H ρ v) : v.trace = 0 := by
  rw [hv.eq_lie_qLLGGenerator, trace_lie_eq_zero]
/-- Adjoint equivariance of `IsQLLGVelocity` when $H$ is Hermitian. -/
theorem IsQLLGVelocity.conjTranspose {hbar kappa : ℝ} {H ρ v : Matrix n n ℂ}
    (hH : H.IsHermitian) (hv : IsQLLGVelocity hbar kappa H ρ v) :
    IsQLLGVelocity hbar kappa H ρᴴ vᴴ := by
  rw [isQLLGVelocity_iff]
  have hv_adj := congr_arg Matrix.conjTranspose (isQLLGVelocity_iff.mp hv)
  rwa [conjTranspose_add, conjTranspose_smul, conjTranspose_smul, conjTranspose_lie,
    conjTranspose_lie, hH.eq, star_I_div_ofReal, star_I_mul_ofReal, neg_smul, smul_neg, neg_neg,
    neg_smul, smul_neg, neg_neg] at hv_adj

private lemma frobenius_norm_le_sub_I_mul_lie_of_isHermitian {M : Matrix n n ℂ}
    (hM : M.IsHermitian) (kappa : ℝ) (X : Matrix n n ℂ) :
    ‖X‖ ≤ ‖X - (Complex.I * (kappa : ℂ)) • ⁅M, X⁆‖ := by
  set Y : Matrix n n ℂ := (Complex.I * (kappa : ℂ)) • ⁅M, X⁆
  have him : ((Xᴴ * ⁅M, X⁆).trace).im = 0 := by
    refine Complex.conj_eq_iff_im.mp ?_
    rw [← Complex.star_def, ← trace_conjTranspose, Ring.lie_def]
    simp only [Matrix.mul_sub, conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose,
      hM.eq, Matrix.trace_sub, Matrix.mul_assoc]
    congr 1; rw [Matrix.trace_mul_comm M (Xᴴ * X), Matrix.mul_assoc]
  have hre : RCLike.re ⟪X, Y⟫_ℂ = 0 := by
    rw [frobenius_inner_eq_trace_conjTranspose_mul]
    simp [Y, Matrix.mul_smul, trace_smul, him]
  have hsq : ‖X‖ ^ 2 ≤ ‖X - Y‖ ^ 2 := by rw [@norm_sub_sq ℂ, hre]; nlinarith [sq_nonneg ‖Y‖]
  nlinarith [norm_nonneg X, norm_nonneg (X - Y)]

/-- For any Hermitian state $\rho \in M_n(\mathbb{C})$, the q-LLG velocity is unique. -/
theorem IsQLLGVelocity.unique {hbar kappa : ℝ} {H ρ v₁ v₂ : Matrix n n ℂ}
    (hρ : ρ.IsHermitian) (hv₁ : IsQLLGVelocity hbar kappa H ρ v₁)
    (hv₂ : IsQLLGVelocity hbar kappa H ρ v₂) : v₁ = v₂ := by
  have hsub : (v₁ - v₂) - (Complex.I * (kappa : ℂ)) • ⁅ρ, v₁ - v₂⁆ = 0 := by
    rw [matrix_lie_sub, smul_sub, sub_sub_sub_comm, hv₁.sub_lie, hv₂.sub_lie, sub_self]
  exact sub_eq_zero.mp (norm_le_zero_iff.mp
    (by simpa only [hsub, norm_zero] using
      frobenius_norm_le_sub_I_mul_lie_of_isHermitian hρ kappa (v₁ - v₂)))
/-- When $H$ and $\rho$ are Hermitian, any q-LLG velocity $v$ is automatically Hermitian. -/
theorem IsQLLGVelocity.isHermitian {hbar kappa : ℝ} {H ρ v : Matrix n n ℂ}
    (hH : H.IsHermitian) (hρ : ρ.IsHermitian) (hv : IsQLLGVelocity hbar kappa H ρ v) :
    v.IsHermitian := (hρ.eq ▸ hv.conjTranspose hH).unique hρ hv
/-- Skew-Hermitian Lax commutator representation of any q-LLG velocity for Hermitian $H, \rho$. -/
theorem IsQLLGVelocity.eq_lie_skewHermitian {hbar kappa : ℝ} {H ρ v : Matrix n n ℂ}
    (hH : H.IsHermitian) (hρ : ρ.IsHermitian) (hv : IsQLLGVelocity hbar kappa H ρ v) :
    ∃ K : Matrix n n ℂ, Kᴴ = -K ∧ v = ⁅ρ, K⁆ := by
  refine ⟨qLLGGenerator hbar kappa H v, ?_, hv.eq_lie_qLLGGenerator⟩
  rw [qLLGGenerator_def, conjTranspose_add, conjTranspose_smul, conjTranspose_smul, hH.eq,
    (hv.isHermitian hH hρ).eq, star_I_div_ofReal, star_I_mul_ofReal, neg_smul, neg_smul, neg_add]

/-- First-order Picard truncation identity $v = \mathrm{qLLRHS}(\hslash, \kappa, H, \rho) -
\kappa^2 [\rho, [\rho, v]]$ when $\hslash \ne 0$. -/
theorem IsQLLGVelocity.eq_qLLRHS_sub_sq_damping {hbar kappa : ℝ} {H ρ v : Matrix n n ℂ}
    (hhbar : hbar ≠ 0) (hv : IsQLLGVelocity hbar kappa H ρ v) :
    v = qLLRHS hbar kappa H ρ - ((kappa : ℂ) ^ 2) • ⁅ρ, ⁅ρ, v⁆⁆ := by
  have hhbarC : (hbar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hhbar
  have hc1 : (Complex.I * (kappa : ℂ)) * (Complex.I / (hbar : ℂ)) =
      -((kappa : ℂ) / (hbar : ℂ)) := by field_simp [hhbarC]; ring_nf; simp
  have hc2 : (Complex.I * (kappa : ℂ)) * (Complex.I * (kappa : ℂ)) = -((kappa : ℂ) ^ 2) := by
    ring_nf; simp
  conv_lhs => rw [isQLLGVelocity_iff.mp hv]
  conv_lhs => enter [2, 2]; rw [isQLLGVelocity_iff.mp hv, matrix_lie_add, matrix_lie_smul,
    matrix_lie_smul]
  rw [smul_add, smul_smul, smul_smul, hc1, hc2, neg_smul, neg_smul, qLLRHS_def]; abel

/-- Pure-state (idempotent) velocity equivalence between q-LLG and q-LL when $\hslash \ne 0$. -/
theorem isQLLGVelocity_iff_eq_smul_qLLRHS_of_idempotent {hbar kappa : ℝ} {H ρ v : Matrix n n ℂ}
    (hhbar : hbar ≠ 0) (hidem : ρ * ρ = ρ) :
    IsQLLGVelocity hbar kappa H ρ v ↔
      v = ((1 + kappa ^ 2)⁻¹ : ℝ) • qLLRHS hbar kappa H ρ := by
  let c : ℂ := ((1 + kappa ^ 2 : ℝ) : ℂ)
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hc_inv : (((1 + kappa ^ 2)⁻¹ : ℝ) : ℂ) = c⁻¹ := by simp [c]
  have hrsmul : ∀ (r : ℝ) (M : Matrix n n ℂ), r • M = (r : ℂ) • M := fun r M ↦ by ext i j; simp
  have hhbarC : (hbar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hhbar
  refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
  · have htriple : ⁅ρ, ⁅ρ, v⁆⁆ = v := by
      conv_lhs => rw [hv.eq_lie_qLLGGenerator]
      rw [matrix_lie_lie_lie_of_mul_self hidem, ← hv.eq_lie_qLLGGenerator]
    have hpic := hv.eq_qLLRHS_sub_sq_damping hhbar; rw [htriple] at hpic
    have hcv : c • v = qLLRHS hbar kappa H ρ := by
      rw [show c = 1 + (kappa : ℂ) ^ 2 by simp [c], add_smul, one_smul]
      exact eq_sub_iff_add_eq.mp hpic
    rw [hrsmul, hc_inv, ← hcv, inv_smul_smul₀ hc]
  · rw [isQLLGVelocity_iff, hv, hrsmul, hc_inv, qLLRHS_def, matrix_lie_smul,
      matrix_lie_sub, matrix_lie_smul, matrix_lie_smul, matrix_lie_lie_lie_of_mul_self hidem]
    have hc1 : c⁻¹ * (Complex.I / (hbar : ℂ)) = (Complex.I / (hbar : ℂ)) -
        (Complex.I * (kappa : ℂ)) * (c⁻¹ * ((kappa : ℂ) / (hbar : ℂ))) := by
      field_simp [hc, hhbarC]; rw [show c = 1 + (kappa : ℂ) ^ 2 by simp [c]]; ring_nf
    have hc2 : -(c⁻¹ * ((kappa : ℂ) / (hbar : ℂ))) =
        (Complex.I * (kappa : ℂ)) * (c⁻¹ * (Complex.I / (hbar : ℂ))) := by
      field_simp [hc, hhbarC]; ring_nf; simp
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination congr_arg (· * ⁅ρ, H⁆ i j) hc1 + congr_arg (· * ⁅ρ, ⁅ρ, H⁆⁆ i j) hc2

end QLLAndQLLGGenerators

/-! ### 4. Spatial Spin Axes -/

section SpinAxes

/-- Spatial spin axes $x$, $y$, and $z$ indexing Pauli and spin-$\frac{1}{2}$ operators. -/
inductive SpinAxis : Type | x | y | z deriving DecidableEq
/-- Default spatial spin axis `z`. -/
instance instInhabitedSpinAxis : Inhabited SpinAxis := ⟨.z⟩
/-- Finite enumeration `{x, y, z}` of the three spatial spin axes. -/
instance instFintypeSpinAxis : Fintype SpinAxis where
  elems := {.x, .y, .z}
  complete := by rintro (_ | _ | _) <;> simp
/-- Explicit expansion of a sum over `SpinAxis` into its $x$, $y$, and $z$ terms. -/
lemma SpinAxis.sum_univ {M : Type*} [AddCommMonoid M] (f : SpinAxis → M) :
    (∑ v : SpinAxis, f v) = f .x + f .y + f .z := by
  change (∑ v ∈ ({.x, .y, .z} : Finset SpinAxis), f v) = f .x + f .y + f .z; simp [add_assoc]
/-- There are exactly $3$ spatial spin axes. -/
@[simp, grind =] lemma SpinAxis.card : Fintype.card SpinAxis = 3 := by rfl

end SpinAxes

end Papers.arxiv_2508_21200
