module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ankit Srivastava, Victor Jimenez-Fernandez,
   Louis Cattafesta, Scott Dawson, "Operator theoretic causality analysis of fluid flows using
   linearized dynamics", arXiv:2506.08118 (v3), https://arxiv.org/abs/2506.08118. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Prestability
public import PaperLib.LinearAlgebra.Matrix.HMatrix
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.RingTheory.Nilpotent.Exp
public import TauCeti.Analysis.InnerProductSpace.MoorePenrose

/-!
# Linear Operator Causality Analysis: Definitions and Fundamental Properties

Core definitions and Section 2 properties for Linear Operator Causality Analysis (LOCA) on
linearized dynamical systems $\dot{\mathbf{c}} = \mathsfbi{A}\mathbf{c}$ from
Srivastava, Jimenez-Fernandez, Cattafesta, and Dawson (`arXiv:2506.08118v3`).

## Main declarations

- `Papers.arxiv_2506_08118.immediateCausality`: immediate causal coupling $A_{ij}$ from mode $j$
  to mode $i$.
- `Papers.arxiv_2506_08118.delayedCausality`: finite-horizon delayed causal sensitivity
  $G^\tau_{j\to i} = [\exp(\tau\mathsfbi{A})]_{ij}$.
- `Papers.arxiv_2506_08118.locaFStat`: operator-theoretic $F$-statistic
  $F_{j\to i} = [\exp(\tau\mathsfbi{A})]_{ij}^2 \sigma_j^2 / \sigma_{\epsilon,i}^2$.
- `Papers.arxiv_2506_08118.IsDiscreteLyapunovSolution`: discrete-time Lyapunov covariance
  relation
  $\exp(\tau\mathsfbi{A})\mathsfbi{R}\exp(\tau\mathsfbi{A})^* - \mathsfbi{R} + \mathsfbi{Q} = 0$.
- `Papers.arxiv_2506_08118.globalCausalityMatrix`: resolvent global causality indicator
  $\mathsfbi{M}(\alpha) = (\alpha\mathsfbi{I} - |\mathsfbi{A}|)^{-1}$ built on
  `Matrix.entrywiseAbs` from `PaperLib.LinearAlgebra.Matrix.HMatrix`.
- `Papers.arxiv_2506_08118.dmdOperator`: Dynamic Mode Decomposition linear propagator estimate
  $\mathsfbi{A}_{\mathrm{DMD}} = \mathsfbi{X}_2 \mathsfbi{X}_1^\dagger$.
- `Papers.arxiv_2506_08118.exp_conj_propagator`: invariance of the matrix exponential propagator
  under invertible coordinate transformations
  $\tilde{\mathsfbi{A}} = \mathsfbi{U}^{-1}\mathsfbi{A}\mathsfbi{U}$.
- `Papers.arxiv_2506_08118.blockDiagonal_globalCausalityMatrix_eq_zero`: preservation of
  block-diagonal structure (causally disconnected modes) across powers, matrix exponentials,
  entrywise modulus, and $\mathsfbi{M}(\alpha)$.

## Source correspondence

- `sec:causality` (`eq:caus1`–`eq:dlyap`, `eq:xtoc`, `main.tex`): definitions of immediate,
  delayed, and global causality, the modified $F$-statistic, the discrete-time Lyapunov equation,
  and orthogonal/invertible basis transformations.
- Section 2.1 (`sec:causality`, `main.tex`): three-mode complex upper-triangular immediate
  causality example.
- Section 2.3 (`sec:causality`, `main.tex`): three-mode nilpotent delayed-causality examples
  showing vanishing of $[\exp(t\mathsfbi{A})]_{31}$ at isolated times despite nonzero global
  causality, and block-diagonal invariance for causally disconnected modes.
- `sec:causal-inference` (`eq:DMD`, `main.tex`): Moore–Penrose DMD estimator
  $\mathsfbi{A}_{\mathrm{DMD}}$.
-/

namespace Papers.arxiv_2506_08118

open Matrix NormedSpace

public section

/-- Immediate causal influence from mode `j` to mode `i` in
$\dot{\mathbf{c}} = \mathsfbi{A}\mathbf{c}$, given by the matrix entry $A_{ij}$. -/
def immediateCausality {n R : Type*} (A : Matrix n n R) (j i : n) : R :=
  A i j

theorem immediateCausality_def {n R : Type*} (A : Matrix n n R) (j i : n) :
    immediateCausality A j i = A i j := by
  unfold immediateCausality
  rfl

/-- Predicate asserting immediate causal coupling from mode `j` to mode `i` ($A_{ij} \neq 0$). -/
def HasImmediateCausality {n R : Type*} [Zero R] (A : Matrix n n R) (j i : n) : Prop :=
  immediateCausality A j i ≠ 0

@[simp]
theorem hasImmediateCausality_iff {n R : Type*} [Zero R] (A : Matrix n n R) (j i : n) :
    HasImmediateCausality A j i ↔ A i j ≠ 0 := by
  unfold HasImmediateCausality immediateCausality
  rfl

/-- Finite-horizon delayed causal sensitivity $G^\tau_{j\to i} = [\exp(\tau\mathsfbi{A})]_{ij}$
quantifying $\partial c_i^\tau / \partial c_j^0$ over horizon $\tau$. -/
noncomputable def delayedCausality {n 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [RCLike 𝕜] (A : Matrix n n 𝕜) (τ : 𝕜) (j i : n) : 𝕜 :=
  exp (τ • A) i j

theorem delayedCausality_def {n 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [RCLike 𝕜] (A : Matrix n n 𝕜) (τ : 𝕜) (j i : n) :
    delayedCausality A τ j i = exp (τ • A) i j := by
  unfold delayedCausality
  rfl

/-- Operator-theoretic $F$-statistic $F_{j\to i} = [\exp(\tau\mathsfbi{A})]_{ij}^2 \sigma_j^2 /
\sigma_{\epsilon,i}^2$ weighting delayed causal sensitivity by state variance $\sigma_j^2$ and
error variance $\sigma_{\epsilon,i}^2$. -/
noncomputable def locaFStat {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (τ σSq_j σEpsSq_i : ℝ) (j i : n) : ℝ :=
  (delayedCausality A τ j i) ^ 2 * σSq_j / σEpsSq_i

theorem locaFStat_def {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (τ σSq_j σEpsSq_i : ℝ) (j i : n) :
    locaFStat A τ σSq_j σEpsSq_i j i = (exp (τ • A) i j) ^ 2 * σSq_j / σEpsSq_i := by
  unfold locaFStat delayedCausality
  rfl

/-- Log-likelihood causality statistic $\log(1 + F_{j\to i})$ associated with `locaFStat`. -/
noncomputable def logLikelihoodCausality {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (τ σSq_j σEpsSq_i : ℝ) (j i : n) : ℝ :=
  Real.log (1 + locaFStat A τ σSq_j σEpsSq_i j i)

theorem logLikelihoodCausality_def {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (τ σSq_j σEpsSq_i : ℝ) (j i : n) :
    logLikelihoodCausality A τ σSq_j σEpsSq_i j i =
      Real.log (1 + locaFStat A τ σSq_j σEpsSq_i j i) := by
  unfold logLikelihoodCausality
  rfl

/-- Discrete-time Lyapunov covariance equation
$\exp(\tau\mathsfbi{A})\mathsfbi{R}\exp(\tau\mathsfbi{A})^* - \mathsfbi{R} + \mathsfbi{Q} = 0$
for the discrete propagator $\exp(\tau\mathsfbi{A})$ with error covariance $\mathsfbi{Q}$. -/
def IsDiscreteLyapunovSolution {n 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [RCLike 𝕜] (A R Q : Matrix n n 𝕜) (τ : 𝕜) : Prop :=
  exp (τ • A) * R * (exp (τ • A))ᴴ - R + Q = 0

theorem isDiscreteLyapunovSolution_iff {n 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [RCLike 𝕜] (A R Q : Matrix n n 𝕜) (τ : 𝕜) :
    IsDiscreteLyapunovSolution A R Q τ ↔
      exp (τ • A) * R * (exp (τ • A))ᴴ - R + Q = 0 := by
  unfold IsDiscreteLyapunovSolution
  rfl

/-- Global causality matrix $\mathsfbi{M}(\alpha) = (\alpha\mathsfbi{I} - |\mathsfbi{A}|)^{-1}$
parameterized by a spectral-radius upper bound $\alpha > \rho(|\mathsfbi{A}|)$. -/
noncomputable def globalCausalityMatrix {n α : Type*} [Fintype n] [DecidableEq n]
    [Norm α] (A : Matrix n n α) (r : ℝ) : Matrix n n ℝ :=
  (r • (1 : Matrix n n ℝ) - entrywiseAbs A)⁻¹

theorem globalCausalityMatrix_def {n α : Type*} [Fintype n] [DecidableEq n]
    [Norm α] (A : Matrix n n α) (r : ℝ) :
    globalCausalityMatrix A r = (r • (1 : Matrix n n ℝ) - entrywiseAbs A)⁻¹ := by
  unfold globalCausalityMatrix
  rfl

/-- Partial sum $\sum_{k < N} \alpha^{-(k+1)} |\mathsfbi{A}^k|$ of entrywise moduli of powers. -/
noncomputable def absPowerSeriesPartial {n α : Type*} [Fintype n] [DecidableEq n]
    [Semiring α] [Norm α] (A : Matrix n n α) (r : ℝ) (N : ℕ) : Matrix n n ℝ :=
  ∑ k ∈ Finset.range N, (r ^ (k + 1))⁻¹ • entrywiseAbs (A ^ k)

theorem absPowerSeriesPartial_def {n α : Type*} [Fintype n] [DecidableEq n]
    [Semiring α] [Norm α] (A : Matrix n n α) (r : ℝ) (N : ℕ) :
    absPowerSeriesPartial A r N =
      ∑ k ∈ Finset.range N, (r ^ (k + 1))⁻¹ • entrywiseAbs (A ^ k) := by
  unfold absPowerSeriesPartial
  rfl

/-- Dynamic Mode Decomposition (DMD) linear operator $\mathsfbi{A}_{\mathrm{DMD}} =
\mathsfbi{X}_2 \mathsfbi{X}_1^\dagger$ constructed via the Moore–Penrose pseudoinverse of the
Euclidean linear operator associated with $\mathsfbi{X}_1$. -/
noncomputable def dmdOperator {m N 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    [Fintype N] [DecidableEq N] (X₁ X₂ : Matrix m N 𝕜) : Matrix m m 𝕜 :=
  Matrix.of fun i j ↦
    (X₂.toEuclideanLin (X₁.toEuclideanLin.moorePenroseInverse (EuclideanSpace.single j 1))) i

theorem dmdOperator_apply {m N 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    [Fintype N] [DecidableEq N] (X₁ X₂ : Matrix m N 𝕜) (i j : m) :
    dmdOperator X₁ X₂ i j =
      (X₂.toEuclideanLin
        (X₁.toEuclideanLin.moorePenroseInverse (EuclideanSpace.single j 1))) i := by
  unfold dmdOperator
  rfl

/-- First-order continuous-time generator estimate
$\mathsfbi{A}_{\mathrm{est}} = (\mathsfbi{A}_{\mathrm{DMD}} - \mathsfbi{I})/\Delta t$. -/
noncomputable def dmdGeneratorEst {m N 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    [Fintype N] [DecidableEq N] (X₁ X₂ : Matrix m N 𝕜) (dt : 𝕜) : Matrix m m 𝕜 :=
  dt⁻¹ • (dmdOperator X₁ X₂ - 1)

theorem dmdGeneratorEst_def {m N 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    [Fintype N] [DecidableEq N] (X₁ X₂ : Matrix m N 𝕜) (dt : 𝕜) :
    dmdGeneratorEst X₁ X₂ dt = dt⁻¹ • (dmdOperator X₁ X₂ - 1) := by
  unfold dmdGeneratorEst
  rfl

/-- Similarity covariance of the finite-horizon propagator: if $\tilde{\mathsfbi{A}} =
\mathsfbi{U}^{-1}\mathsfbi{A}\mathsfbi{U}$ for an invertible change of basis $\mathsfbi{U}$, then
$\exp(\tau\tilde{\mathsfbi{A}}) = \mathsfbi{U}^{-1}\exp(\tau\mathsfbi{A})\mathsfbi{U}$. -/
theorem exp_conj_propagator {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
    (U A : Matrix n n 𝕜) (hU : IsUnit U) (τ : 𝕜) :
    exp (τ • (U⁻¹ * A * U)) = U⁻¹ * exp (τ • A) * U := by
  have hsmul : τ • (U⁻¹ * A * U) = U⁻¹ * (τ • A) * U := by
    simp
  rw [hsmul, Matrix.exp_conj' U (τ • A) hU]

/-- Orthogonal/unitary basis transformation covariance: if $\mathsfbi{U}^* \mathsfbi{U} = 1$
and $\mathsfbi{U} \mathsfbi{U}^* = 1$, then $\exp(\tau(\mathsfbi{U}^* \mathsfbi{A} \mathsfbi{U})) =
\mathsfbi{U}^* \exp(\tau\mathsfbi{A}) \mathsfbi{U}$. -/
theorem exp_unitary_propagator {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
    (U A : Matrix n n 𝕜) (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1) (τ : 𝕜) :
    exp (τ • (Uᴴ * A * U)) = Uᴴ * exp (τ • A) * U := by
  have hU : IsUnit U := ⟨⟨U, Uᴴ, hUr, hUl⟩, rfl⟩
  have hinv : U⁻¹ = Uᴴ := Matrix.inv_eq_left_inv hUl
  rw [← hinv]
  exact exp_conj_propagator U A hU τ

/-- Section 2.1 complex $3 \times 3$ matrix illustrating asymmetric immediate causality. -/
noncomputable def immediateExampleMatrix : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => -1
    | 0, 1 => 1
    | 0, 2 => -1
    | 1, 1 => -2
    | 1, 2 => 2
    | 2, 2 => -(1 / 50 : ℂ) + Complex.I
    | _, _ => 0

/-- In `immediateExampleMatrix`, immediate causal links exist in directions $2\to 1$, $3\to 1$,
and $3\to 2$ (0-indexed: $1\to 0$, $2\to 0$, $2\to 1$), while all reverse entries vanish. -/
theorem immediateExampleMatrix_causality :
    HasImmediateCausality immediateExampleMatrix 1 0 ∧
    HasImmediateCausality immediateExampleMatrix 2 0 ∧
    HasImmediateCausality immediateExampleMatrix 2 1 ∧
    ¬ HasImmediateCausality immediateExampleMatrix 0 1 ∧
    ¬ HasImmediateCausality immediateExampleMatrix 0 2 ∧
    ¬ HasImmediateCausality immediateExampleMatrix 1 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [HasImmediateCausality, immediateCausality, immediateExampleMatrix]

/-- First nilpotent $3\times 3$ matrix from Section 2.3 (`A^3 = 0`, purely indirect
$1\to 2\to 3$). -/
def nilpotentExampleOne : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 1, 0 => 1
    | 2, 1 => 1
    | _, _ => 0

/-- Second nilpotent $3\times 3$ matrix from Section 2.3 (`A^3 = 0`, competing direct and indirect
pathways from mode $1$ to mode $3$). -/
def nilpotentExampleTwo : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 1, 0 => 1
    | 2, 0 => -1
    | 2, 1 => 1
    | _, _ => 0

theorem nilpotentExampleOne_pow_three : nilpotentExampleOne ^ 3 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_three, nilpotentExampleOne, Matrix.mul_apply, Fin.sum_univ_three]

theorem nilpotentExampleTwo_pow_three : nilpotentExampleTwo ^ 3 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_three, nilpotentExampleTwo, Matrix.mul_apply, Fin.sum_univ_three]

private lemma exp_eq_sum_range_three {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℝ} (hB : B ^ 3 = 0) :
    exp B = ∑ k ∈ Finset.range 3, ((k.factorial : ℝ)⁻¹ • B ^ k) := by
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
  dsimp only
  rw [tsum_eq_sum]
  intro k hk
  simp only [Finset.mem_range, not_lt] at hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm, pow_add, hB, mul_zero, smul_zero]

/-- Exact delayed causality $[\exp(t\mathsfbi{A})]_{31} = t^2 / 2$ for `nilpotentExampleOne`,
vanishing at $t = 0$ and strictly positive for $t > 0$. -/
theorem delayedCausality_nilpotentExampleOne (t : ℝ) :
    delayedCausality nilpotentExampleOne t 0 2 = t ^ 2 / 2 := by
  have hnil : (t • nilpotentExampleOne) ^ 3 = 0 := by
    rw [smul_pow, nilpotentExampleOne_pow_three, smul_zero]
  rw [delayedCausality_def, exp_eq_sum_range_three hnil]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_smul]
  have h2 : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num
  rw [h2]
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, sq,
    Matrix.mul_apply, Fin.sum_univ_three, nilpotentExampleOne, Matrix.of_apply]
  norm_num
  ring

/-- Exact delayed causality $[\exp(t\mathsfbi{A})]_{31} = \frac{1}{2}t(t - 2)$ for
`nilpotentExampleTwo`, which vanishes at both $t = 0$ and $t = 2$. -/
theorem delayedCausality_nilpotentExampleTwo (t : ℝ) :
    delayedCausality nilpotentExampleTwo t 0 2 = t * (t - 2) / 2 := by
  have hnil : (t • nilpotentExampleTwo) ^ 3 = 0 := by
    rw [smul_pow, nilpotentExampleTwo_pow_three, smul_zero]
  rw [delayedCausality_def, exp_eq_sum_range_three hnil]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_smul]
  have h2 : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num
  rw [h2]
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, sq,
    Matrix.mul_apply, Fin.sum_univ_three, nilpotentExampleTwo, Matrix.of_apply]
  norm_num
  ring

theorem delayedCausality_nilpotentExampleTwo_roots :
    delayedCausality nilpotentExampleTwo 0 0 2 = 0 ∧
    delayedCausality nilpotentExampleTwo 2 0 2 = 0 := by
  simp [delayedCausality_nilpotentExampleTwo]

/-- Section 2.3 (`sec:causality`): If $\mathsfbi{A} = \mathrm{blockDiagonal}(v)$ is block diagonal,
then for every $k \in \mathbb{N}$, $\mathsfbi{A}^k$ is block diagonal, so modes in distinct blocks
have zero coupling. -/
theorem blockDiagonal_pow_off_block {m n α : Type*} [DecidableEq m] [DecidableEq n]
    [Fintype m] [Fintype n] [Semiring α] (v : m → Matrix n n α) (k : ℕ)
    {i j : n} {b₁ b₂ : m} (hb : b₁ ≠ b₂) :
    (blockDiagonal v ^ k) (i, b₁) (j, b₂) = 0 := by
  rw [← Matrix.blockDiagonal_pow]
  simp [Matrix.blockDiagonal_apply, hb]

/-- Section 2.3 (`sec:causality`): If $\mathsfbi{A} = \mathrm{blockDiagonal}(v)$ is block diagonal,
then for every time horizon $\tau$, $\exp(\tau\mathsfbi{A})$ is block diagonal, so modes in
distinct blocks have zero delayed causal influence. -/
theorem blockDiagonal_delayedCausality_eq_zero {m n 𝕜 : Type*} [DecidableEq m] [DecidableEq n]
    [Fintype m] [Fintype n] [RCLike 𝕜] (v : m → Matrix n n 𝕜) (τ : 𝕜)
    {i j : n} {b₁ b₂ : m} (hb : b₁ ≠ b₂) :
    delayedCausality (blockDiagonal v) τ (j, b₂) (i, b₁) = 0 := by
  rw [delayedCausality_def, ← Matrix.blockDiagonal_smul, Matrix.exp_blockDiagonal]
  simp [Matrix.blockDiagonal_apply, hb]

/-- Section 2.3 (`sec:causality`): Entrywise modulus of a block-diagonal matrix is block diagonal.
-/
theorem entrywiseAbs_blockDiagonal {m n α : Type*} [DecidableEq m] [SeminormedAddCommGroup α]
    (v : m → Matrix n n α) :
    entrywiseAbs (blockDiagonal v) = blockDiagonal (fun b ↦ entrywiseAbs (v b)) := by
  ext ⟨i, b₁⟩ ⟨j, b₂⟩
  by_cases hb : b₁ = b₂
  · subst hb
    simp [Matrix.entrywiseAbs_apply, Matrix.blockDiagonal_apply]
  · simp [Matrix.entrywiseAbs_apply, Matrix.blockDiagonal_apply, hb]

/-- Section 2.3 (`sec:causality`): If $\mathsfbi{A} = \mathrm{blockDiagonal}(v)$ is block diagonal
and each diagonal
block $r\mathsfbi{I} - |v_b|$ is invertible, then the global causality matrix
$\mathsfbi{M}(r) = (r\mathsfbi{I} - |\mathsfbi{A}|)^{-1}$ is block diagonal and vanishes on all
off-diagonal blocks. -/
theorem blockDiagonal_globalCausalityMatrix_eq_zero {m n α : Type*} [DecidableEq m]
    [DecidableEq n] [Fintype m] [Fintype n] [SeminormedAddCommGroup α]
    (v : m → Matrix n n α) (r : ℝ)
    (hinv : ∀ b : m, IsUnit (r • (1 : Matrix n n ℝ) - entrywiseAbs (v b)))
    {i j : n} {b₁ b₂ : m} (hb : b₁ ≠ b₂) :
    globalCausalityMatrix (blockDiagonal v) r (i, b₁) (j, b₂) = 0 := by
  rw [globalCausalityMatrix_def, entrywiseAbs_blockDiagonal]
  have h1 :
      r • (1 : Matrix (n × m) (n × m) ℝ) =
        blockDiagonal (fun _ : m ↦ r • (1 : Matrix n n ℝ)) := by
    ext ⟨a₁, c₁⟩ ⟨a₂, c₂⟩
    by_cases hc : c₁ = c₂
    · subst hc
      simp [Matrix.blockDiagonal_apply, Matrix.one_apply]
    · simp [Matrix.blockDiagonal_apply, hc]
  rw [h1, ← Matrix.blockDiagonal_sub]
  change (blockDiagonal fun b ↦ r • (1 : Matrix n n ℝ) - entrywiseAbs (v b))⁻¹ (i, b₁) (j, b₂) = 0
  rw [Matrix.inv_blockDiagonal_of_isUnit hinv]
  simp [Matrix.blockDiagonal_apply, hb]

end

end Papers.arxiv_2506_08118
