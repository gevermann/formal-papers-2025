module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sunmook Choi, Yahya Sattar, Yassir Jedra,
   Maryam Fazel, Sarah Dean, "Explore-then-Commit for Nonstationary Linear Bandits with Latent
   Dynamics", arXiv:2510.16208 (v1), https://arxiv.org/abs/2510.16208. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
public import PaperLib.Probability.Concentration.MatrixChernoff
public import PaperLib.Probability.RandomMatrix.RandomRoundingNet
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Core Definitions for Nonstationary Linear Bandits with Latent Dynamics

This module defines the mathematical objects of Sunmook Choi, Yahya Sattar, Yassir Jedra,
Maryam Fazel, and Sarah Dean, *Explore-then-Commit for Nonstationary Linear Bandits with Latent
Dynamics* (`arXiv:2510.16208v1`):

1. Controlled linear latent state dynamics `x_{t+1} = A x_t + B u_t + w_t` with `x_0 = 0` and
   bilinear scalar reward `r_t = u_tᵀ C x_t + z_t` (`latentState`, `banditReward`).
2. Continuous hypercube action set `[-1, 1]^p` (`hypercubeActions`), combinatorial vertex action
   set `{-1, +1}^p` (`vertexActions`), reverse-time stacked action vectors `stackActions` and
   `stackCommitActions`, and quadratic form `quadForm`.
3. Markov parameter blocks `C A^k B` (`markovBlock`), strictly upper block-Toeplitz matrices `M_T`
   (`blockToeplitzM`) and symmetrized benchmark matrices `S_T = M_T + M_Tᵀ` (`symmToeplitzS`),
   truncated estimated Toeplitz matrices `estToeplitzM` and `estSymmToeplitzS`, and the regret
   decomposition terms `openLoopRegret`, `regretR1`, `regretR2`, `regretR3`.
4. First-`L` Markov parameter matrix `G = [CB, CAB, ..., CA^{L-1}B]` (`markovParamMatrix`),
   vectorization equivalence `vecMarkov` / `unvecMarkov`, past-`L` window vectors `pastWindowVec`,
   Kronecker covariates `ũ_t = ū_{t-1} ⊗ u_t` (`covariateVec`), effective regression noise
   `effectiveNoise`, sample Gram matrix `gramUtil`, and ordinary least-squares objective and
   normal-equation estimator `leastSquaresObj` / `leastSquaresEst`.
5. Finite Gelfand stability factor `phiGelfand`, persistence-of-excitation definitions and
   sample-complexity threshold `peSampleComplexity`, sub-Gaussian vector proxy and system-ID
   assumptions, rank-one and relaxed semidefinite programs, and sign-iteration updates.

## Main declarations

* `Papers.arxiv_2510_16208.latentState`, `Papers.arxiv_2510_16208.banditReward`
* `Papers.arxiv_2510_16208.hypercubeActions`, `Papers.arxiv_2510_16208.vertexActions`
* `Papers.arxiv_2510_16208.blockToeplitzM`, `Papers.arxiv_2510_16208.symmToeplitzS`
* `Papers.arxiv_2510_16208.estToeplitzM`, `Papers.arxiv_2510_16208.estSymmToeplitzS`
* `Papers.arxiv_2510_16208.markovParamMatrix`, `Papers.arxiv_2510_16208.covariateVec`
* `Papers.arxiv_2510_16208.gramUtil`, `Papers.arxiv_2510_16208.leastSquaresEst`
* `Papers.arxiv_2510_16208.phiGelfand`, `Papers.arxiv_2510_16208.peSampleComplexity`
* `Papers.arxiv_2510_16208.openLoopRegret`, `Papers.arxiv_2510_16208.regretR1`,
  `Papers.arxiv_2510_16208.regretR2`, `Papers.arxiv_2510_16208.regretR3`
* `Papers.arxiv_2510_16208.signIterStep`, `Papers.arxiv_2510_16208.signIter`

## Source correspondence

* `main.tex` (`arXiv:2510.16208v1`): Equations `\label{eqn:sys}`, and Section
  `\label{subsec:sign-iter}`.
* `supplement.tex`: Persistence of Excitation Definition (lines
  90–96), and `\label{supp:eqn:sample-complexity}`.

## Formalization Notes

None in definitions; note that Algorithm 1 line 3 writes `1/2 (M̂ + M̂ᵀ)` whereas all mathematical
derivations (`main.tex` lines 160, 245, 356–358 and `supplement.tex` line 806) define
`Ŝ_{T-H-1} = M̂_{T-H-1} + M̂_{T-H-1}ᵀ` with the `1/2` factor placed in front of the quadratic
objective `1/2 uᵀ Ŝ u`. We follow the consistent mathematical definition `estSymmToeplitzS`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators Kronecker Matrix Matrix.Norms.L2Operator MatrixOrder NNReal ENNReal

namespace Papers.arxiv_2510_16208

/-! ### Quadratic forms and hypercube / vertex action sets -/

/-- The quadratic form `xᵀ M x = x ⬝ᵥ (M *ᵥ x)` associated with a real square matrix `M`. -/
def quadForm {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ :=
  dotProduct x (M.mulVec x)

theorem quadForm_def {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (x : ι → ℝ) :
    quadForm M x = dotProduct x (M.mulVec x) := by rfl

theorem quadForm_eq_sum {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (x : ι → ℝ) :
    quadForm M x = ∑ i : ι, ∑ j : ι, x i * M i j * x j := by
  simp only [quadForm, dotProduct, Matrix.mulVec, mul_sum, mul_assoc]

@[simp]
theorem quadForm_zero_left {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    quadForm (0 : Matrix ι ι ℝ) x = 0 := by
  simp [quadForm]

@[simp]
theorem quadForm_zero_right {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) :
    quadForm M (0 : ι → ℝ) = 0 := by
  simp [quadForm]

theorem quadForm_add_left {ι : Type*} [Fintype ι] (M₁ M₂ : Matrix ι ι ℝ) (x : ι → ℝ) :
    quadForm (M₁ + M₂) x = quadForm M₁ x + quadForm M₂ x := by
  simp [quadForm, Matrix.add_mulVec, dotProduct_add]

theorem quadForm_sub_left {ι : Type*} [Fintype ι] (M₁ M₂ : Matrix ι ι ℝ) (x : ι → ℝ) :
    quadForm (M₁ - M₂) x = quadForm M₁ x - quadForm M₂ x := by
  simp [quadForm, Matrix.sub_mulVec, dotProduct_sub]

theorem quadForm_transpose {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (x : ι → ℝ) :
    quadForm Mᵀ x = quadForm M x := by
  rw [quadForm_eq_sum, quadForm_eq_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.transpose_apply]
  ring

/-- The centered `ℓ_∞` unit hypercube `[-1, 1]^ι = {x : ι → ℝ | ∀ i, x i ∈ [-1, 1]}`. -/
def hypercubeSet (ι : Type*) : Set (ι → ℝ) :=
  {x | ∀ i : ι, x i ∈ Icc (-1 : ℝ) 1}

theorem hypercubeSet_def (ι : Type*) :
    hypercubeSet ι = {x | ∀ i : ι, x i ∈ Icc (-1 : ℝ) 1} := by rfl

@[simp]
theorem mem_hypercubeSet_iff {ι : Type*} {x : ι → ℝ} :
    x ∈ hypercubeSet ι ↔ ∀ i : ι, -1 ≤ x i ∧ x i ≤ 1 := by rfl

/-- The discrete hypercube vertex set `{-1, +1}^ι = {s : ι → ℝ | ∀ i, s i = -1 ∨ s i = 1}`. -/
def vertexSet (ι : Type*) : Set (ι → ℝ) :=
  {s | ∀ i : ι, s i = -1 ∨ s i = 1}

theorem vertexSet_def (ι : Type*) :
    vertexSet ι = {s | ∀ i : ι, s i = -1 ∨ s i = 1} := by rfl

@[simp]
theorem mem_vertexSet_iff {ι : Type*} {s : ι → ℝ} :
    s ∈ vertexSet ι ↔ ∀ i : ι, s i = -1 ∨ s i = 1 := by rfl

/-- Continuous `p`-dimensional action set `𝒰 = [-1, 1]^p`. -/
abbrev hypercubeActions (p : ℕ) : Set (Fin p → ℝ) := hypercubeSet (Fin p)

/-- Combinatorial `p`-dimensional vertex action set `{-1, +1}^p`. -/
abbrev vertexActions (p : ℕ) : Set (Fin p → ℝ) := vertexSet (Fin p)

theorem vertexSet_subset_hypercubeSet (ι : Type*) :
    vertexSet ι ⊆ hypercubeSet ι := by
  intro s hs i
  rcases hs i with h | h <;> simp [h]

theorem mem_vertexSet_sq_eq_one {ι : Type*} {s : ι → ℝ} (hs : s ∈ vertexSet ι) (i : ι) :
    s i ^ 2 = 1 := by
  rcases hs i with h | h <;> simp [h]

/-! ### Controlled latent linear dynamics and bilinear rewards -/

/-- Latent state trajectory `x_t ∈ ℝ^n` governed by `x_0 = x₀` and
`x_{t+1} = A x_t + B u_t + w_t`. In the bandit model `x₀ = 0`. -/
def latentState {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (x₀ : Fin n → ℝ) (u : ℕ → Fin p → ℝ) (w : ℕ → Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0 => x₀
  | t + 1 => A.mulVec (latentState A B x₀ u w t) + B.mulVec (u t) + w t

@[simp]
theorem latentState_zero {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (x₀ : Fin n → ℝ) (u : ℕ → Fin p → ℝ) (w : ℕ → Fin n → ℝ) :
    latentState A B x₀ u w 0 = x₀ := by rfl

@[simp]
theorem latentState_succ {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (x₀ : Fin n → ℝ) (u : ℕ → Fin p → ℝ) (w : ℕ → Fin n → ℝ) (t : ℕ) :
    latentState A B x₀ u w (t + 1) =
      A.mulVec (latentState A B x₀ u w t) + B.mulVec (u t) + w t := by rfl

/-- Bilinear reward `r_t = u_tᵀ C x_t + z_t` at round `t`. -/
def banditReward {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (x₀ : Fin n → ℝ) (u : ℕ → Fin p → ℝ)
    (w : ℕ → Fin n → ℝ) (z : ℕ → ℝ) (t : ℕ) : ℝ :=
  dotProduct (u t) (C.mulVec (latentState A B x₀ u w t)) + z t

theorem banditReward_def {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (x₀ : Fin n → ℝ) (u : ℕ → Fin p → ℝ)
    (w : ℕ → Fin n → ℝ) (z : ℕ → ℝ) (t : ℕ) :
    banditReward A B C x₀ u w z t =
      dotProduct (u t) (C.mulVec (latentState A B x₀ u w t)) + z t := by rfl

@[simp]
theorem banditReward_zero_init {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (u : ℕ → Fin p → ℝ) (w : ℕ → Fin n → ℝ) (z : ℕ → ℝ) :
    banditReward A B C 0 u w z 0 = z 0 := by
  simp [banditReward]

/-- Cumulative reward `∑_{t=0}^T r_t` from `t = 0` up to horizon `T`. -/
def cumulativeReward {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (x₀ : Fin n → ℝ) (u : ℕ → Fin p → ℝ)
    (w : ℕ → Fin n → ℝ) (z : ℕ → ℝ) (T : ℕ) : ℝ :=
  ∑ t ∈ range (T + 1), banditReward A B C x₀ u w z t

theorem cumulativeReward_def {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (x₀ : Fin n → ℝ)
    (u : ℕ → Fin p → ℝ) (w : ℕ → Fin n → ℝ) (z : ℕ → ℝ) (T : ℕ) :
    cumulativeReward A B C x₀ u w z T =
      ∑ t ∈ range (T + 1), banditReward A B C x₀ u w z t := by rfl

/-! ### Markov parameters and block-Toeplitz matrices -/

/-- The `k`-th Markov parameter `C A^k B ∈ ℝ^{p × p}` of the system `(A, B, C)`. -/
def markovBlock {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (k : ℕ) : Matrix (Fin p) (Fin p) ℝ :=
  C * (A ^ k) * B

theorem markovBlock_def {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (k : ℕ) :
    markovBlock A B C k = C * (A ^ k) * B := by rfl

@[simp]
theorem markovBlock_zero {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) :
    markovBlock A B C 0 = C * B := by
  simp [markovBlock]

/-- Reverse-time stacked action vector `u_{0:T} = [u_Tᵀ, u_{T-1}ᵀ, ..., u_0ᵀ]ᵀ` indexed by
`Fin (T + 1) × Fin p`, where block `i` stores `u_{T - i}`. -/
def stackActions {p : ℕ} (T : ℕ) (u : ℕ → Fin p → ℝ) : Fin (T + 1) × Fin p → ℝ :=
  fun ia ↦ u (T - ia.1.1) ia.2

@[simp]
theorem stackActions_apply {p : ℕ} (T : ℕ) (u : ℕ → Fin p → ℝ) (i : Fin (T + 1)) (a : Fin p) :
    stackActions T u (i, a) = u (T - i.1) a := by rfl

/-- Reverse-time stacked commit-phase action vector `u_{H+1:T} = [u_Tᵀ, u_{T-1}ᵀ, ..., u_{H+1}ᵀ]ᵀ`
of block length `K = T - H`, indexed by `Fin K × Fin p`. -/
def stackCommitActions {p : ℕ} (H K : ℕ) (u : ℕ → Fin p → ℝ) : Fin K × Fin p → ℝ :=
  fun ia ↦ u (H + K - ia.1.1) ia.2

@[simp]
theorem stackCommitActions_apply {p : ℕ} (H K : ℕ) (u : ℕ → Fin p → ℝ)
    (i : Fin K) (a : Fin p) :
    stackCommitActions H K u (i, a) = u (H + K - i.1) a := by rfl

/-- Strictly upper block-Toeplitz matrix `M` of block size `N × N` (where `N = T + 1` for `M_T` and
`N = T - H` for `M_{T-H-1}`), with `(i, j)`-th `p × p` block equal to `C A^{j - i - 1} B` for
`i < j` and `0` otherwise. -/
def blockToeplitzM {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (N : ℕ) :
    Matrix (Fin N × Fin p) (Fin N × Fin p) ℝ :=
  Matrix.of fun ia jb ↦
    if (ia.1 : ℕ) < (jb.1 : ℕ) then
      markovBlock A B C ((jb.1 : ℕ) - (ia.1 : ℕ) - 1) ia.2 jb.2
    else 0

@[simp]
theorem blockToeplitzM_apply {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (N : ℕ)
    (i j : Fin N) (a b : Fin p) :
    blockToeplitzM A B C N (i, a) (j, b) =
      if (i : ℕ) < (j : ℕ) then markovBlock A B C ((j : ℕ) - (i : ℕ) - 1) a b else 0 := by rfl

/-- Symmetrized block-Toeplitz benchmark matrix `S = M + Mᵀ` (`\label{prop:regret-benchmark}`,
where `S_T` has `N = T + 1` blocks and `S_{T-H-1}` has `N = T - H` blocks). -/
def symmToeplitzS {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (N : ℕ) :
    Matrix (Fin N × Fin p) (Fin N × Fin p) ℝ :=
  blockToeplitzM A B C N + (blockToeplitzM A B C N)ᵀ

theorem symmToeplitzS_def {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (N : ℕ) :
    symmToeplitzS A B C N = blockToeplitzM A B C N + (blockToeplitzM A B C N)ᵀ := by rfl

theorem isSymm_symmToeplitzS {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (N : ℕ) :
    (symmToeplitzS A B C N).IsSymm := by
  ext ia jb
  simp only [symmToeplitzS, Matrix.transpose_apply, Matrix.add_apply]
  ring

@[simp]
theorem symmToeplitzS_diag {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (N : ℕ)
    (ia : Fin N × Fin p) :
    symmToeplitzS A B C N ia ia = 0 := by
  rcases ia with ⟨i, a⟩
  simp [symmToeplitzS]

/-! ### Concatenated Markov parameter matrix, regression covariates, and OLS estimator -/

/-- Concatenated first-`L` Markov parameter matrix `G = [CB, CAB, ..., CA^{L-1}B] ∈ ℝ^{p × pL}`,
indexed by `Fin p` and `Fin L × Fin p`. -/
def markovParamMatrix {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (L : ℕ) :
    Matrix (Fin p) (Fin L × Fin p) ℝ :=
  Matrix.of fun a kb ↦ markovBlock A B C kb.1.1 a kb.2

@[simp]
theorem markovParamMatrix_apply {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (L : ℕ)
    (a : Fin p) (k : Fin L) (b : Fin p) :
    markovParamMatrix A B C L a (k, b) = markovBlock A B C k.1 a b := by rfl

/-- Truncated strictly upper block-Toeplitz matrix `M̂` of block size `N × N` constructed from an
estimated Markov parameter matrix `Ĝ ∈ ℝ^{p × pL}` by placing the `k`-th `p × p` block of `Ĝ` at
superdiagonal lag `k = j - i - 1 < L` and `0` for lags `≥ L`. -/
def estToeplitzM {p L : ℕ} (Ghat : Matrix (Fin p) (Fin L × Fin p) ℝ) (N : ℕ) :
    Matrix (Fin N × Fin p) (Fin N × Fin p) ℝ :=
  Matrix.of fun ia jb ↦
    if (ia.1 : ℕ) < (jb.1 : ℕ) then
      if hlag : (jb.1 : ℕ) - (ia.1 : ℕ) - 1 < L then
        Ghat ia.2 (⟨(jb.1 : ℕ) - (ia.1 : ℕ) - 1, hlag⟩, jb.2)
      else 0
    else 0

@[simp]
theorem estToeplitzM_apply {p L : ℕ} (Ghat : Matrix (Fin p) (Fin L × Fin p) ℝ) (N : ℕ)
    (i j : Fin N) (a b : Fin p) :
    estToeplitzM Ghat N (i, a) (j, b) =
      if (i : ℕ) < (j : ℕ) then
        if hlag : (j : ℕ) - (i : ℕ) - 1 < L then
          Ghat a (⟨(j : ℕ) - (i : ℕ) - 1, hlag⟩, b)
        else 0
      else 0 := by rfl

/-- Estimated symmetrized commit-phase matrix `Ŝ = M̂ + M̂ᵀ` (`supplement.tex` line 806). -/
def estSymmToeplitzS {p L : ℕ} (Ghat : Matrix (Fin p) (Fin L × Fin p) ℝ) (N : ℕ) :
    Matrix (Fin N × Fin p) (Fin N × Fin p) ℝ :=
  estToeplitzM Ghat N + (estToeplitzM Ghat N)ᵀ

theorem estSymmToeplitzS_def {p L : ℕ} (Ghat : Matrix (Fin p) (Fin L × Fin p) ℝ) (N : ℕ) :
    estSymmToeplitzS Ghat N = estToeplitzM Ghat N + (estToeplitzM Ghat N)ᵀ := by rfl

theorem isSymm_estSymmToeplitzS {p L : ℕ} (Ghat : Matrix (Fin p) (Fin L × Fin p) ℝ) (N : ℕ) :
    (estSymmToeplitzS Ghat N).IsSymm := by
  ext ia jb
  simp only [estSymmToeplitzS, Matrix.transpose_apply, Matrix.add_apply]
  ring

@[simp]
theorem estSymmToeplitzS_diag {p L : ℕ} (Ghat : Matrix (Fin p) (Fin L × Fin p) ℝ) (N : ℕ)
    (ia : Fin N × Fin p) :
    estSymmToeplitzS Ghat N ia ia = 0 := by
  rcases ia with ⟨i, a⟩
  simp [estSymmToeplitzS]

/-- Column-major vectorization `vec(G)` of `G ∈ ℝ^{p × pL}`, indexed by `(Fin L × Fin p) × Fin p`.
Matches `vec(G)ᵀ (ū_{t-1} ⊗ u_t) = u_tᵀ G ū_{t-1}`. -/
def vecMarkov {p L : ℕ} (G : Matrix (Fin p) (Fin L × Fin p) ℝ) :
    (Fin L × Fin p) × Fin p → ℝ :=
  fun kba ↦ G kba.2 kba.1

@[simp]
theorem vecMarkov_apply {p L : ℕ} (G : Matrix (Fin p) (Fin L × Fin p) ℝ)
    (kb : Fin L × Fin p) (a : Fin p) :
    vecMarkov G (kb, a) = G a kb := by rfl

/-- Inverse of `vecMarkov`, reshaping `(Fin L × Fin p) × Fin p → ℝ` into a `p × pL` matrix. -/
def unvecMarkov {p L : ℕ} (v : (Fin L × Fin p) × Fin p → ℝ) :
    Matrix (Fin p) (Fin L × Fin p) ℝ :=
  Matrix.of fun a kb ↦ v (kb, a)

@[simp]
theorem unvecMarkov_apply {p L : ℕ} (v : (Fin L × Fin p) × Fin p → ℝ)
    (a : Fin p) (kb : Fin L × Fin p) :
    unvecMarkov v a kb = v (kb, a) := by rfl

@[simp]
theorem unvecMarkov_vecMarkov {p L : ℕ} (G : Matrix (Fin p) (Fin L × Fin p) ℝ) :
    unvecMarkov (vecMarkov G) = G := by
  ext a kb; rfl

@[simp]
theorem vecMarkov_unvecMarkov {p L : ℕ} (v : (Fin L × Fin p) × Fin p → ℝ) :
    vecMarkov (unvecMarkov v) = v := by
  ext ⟨kb, a⟩; rfl

/-- Stacked past-`L` vector `ū_{t-1} = [u_{t-1}ᵀ, u_{t-2}ᵀ, ..., u_{t-L}ᵀ]ᵀ`
(`supplement.tex` line 107). -/
def pastWindowVec {d : ℕ} (L : ℕ) (q : ℕ → Fin d → ℝ) (t : ℕ) : Fin L × Fin d → ℝ :=
  fun kb ↦ q (t - 1 - kb.1.1) kb.2

@[simp]
theorem pastWindowVec_apply {d : ℕ} (L : ℕ) (q : ℕ → Fin d → ℝ) (t : ℕ)
    (k : Fin L) (b : Fin d) :
    pastWindowVec L q t (k, b) = q (t - 1 - k.1) b := by rfl

/-- Regression covariate `ũ_t = ū_{t-1} ⊗ u_t ∈ ℝ^{p^2 L}`. -/
def covariateVec {p : ℕ} (L : ℕ) (u : ℕ → Fin p → ℝ) (t : ℕ) :
    (Fin L × Fin p) × Fin p → ℝ :=
  fun kba ↦ pastWindowVec L u t kba.1 * u t kba.2

@[simp]
theorem covariateVec_apply {p : ℕ} (L : ℕ) (u : ℕ → Fin p → ℝ) (t : ℕ)
    (k : Fin L) (b a : Fin p) :
    covariateVec L u t ((k, b), a) = u (t - 1 - k.1) b * u t a := by rfl

/-- Kronecker-product characterization of `covariateVec` via `Matrix.kroneckerMap (*)`. -/
theorem covariateVec_eq_kronecker {p : ℕ} (L : ℕ) (u : ℕ → Fin p → ℝ) (t : ℕ)
    (kb : Fin L × Fin p) (a : Fin p) :
    covariateVec L u t (kb, a) =
      (Matrix.replicateCol Unit (pastWindowVec L u t) ⊗ₖ
        Matrix.replicateCol Unit (u t)) (kb, a) ((), ()) := by
  rfl

/-- Noise propagation block row `F = [C, CA, ..., CA^{L-1}] ∈ ℝ^{p × nL}`. -/
def noiseRowF {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (L : ℕ) :
    Matrix (Fin p) (Fin L × Fin n) ℝ :=
  Matrix.of fun a kj ↦ (C * (A ^ kj.1.1)) a kj.2

@[simp]
theorem noiseRowF_apply {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (L : ℕ) (a : Fin p) (k : Fin L) (j : Fin n) :
    noiseRowF A C L a (k, j) = (C * (A ^ k.1)) a j := by rfl

/-- Effective regression noise `ζ_t = u_tᵀ C A^L x_{t-L} + u_tᵀ F w̄_{t-1} + z_t`. -/
def effectiveNoise {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (L : ℕ) (x₀ : Fin n → ℝ)
    (u : ℕ → Fin p → ℝ) (w : ℕ → Fin n → ℝ) (z : ℕ → ℝ) (t : ℕ) : ℝ :=
  dotProduct (u t) ((C * (A ^ L)).mulVec (latentState A B x₀ u w (t - L))) +
    dotProduct (u t) ((noiseRowF A C L).mulVec (pastWindowVec L w t)) + z t

theorem effectiveNoise_def {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (L : ℕ) (x₀ : Fin n → ℝ)
    (u : ℕ → Fin p → ℝ) (w : ℕ → Fin n → ℝ) (z : ℕ → ℝ) (t : ℕ) :
    effectiveNoise A B C L x₀ u w z t =
      dotProduct (u t) ((C * (A ^ L)).mulVec (latentState A B x₀ u w (t - L))) +
        dotProduct (u t) ((noiseRowF A C L).mulVec (pastWindowVec L w t)) + z t := by rfl

/-- Sample Gram matrix `Ũ = ∑_{t=L+1}^H ũ_t ũ_tᵀ`. -/
def gramUtil {p : ℕ} (L H : ℕ) (u : ℕ → Fin p → ℝ) :
    Matrix ((Fin L × Fin p) × Fin p) ((Fin L × Fin p) × Fin p) ℝ :=
  ∑ t ∈ Icc (L + 1) H, Matrix.vecMulVec (covariateVec L u t) (covariateVec L u t)

theorem gramUtil_def {p : ℕ} (L H : ℕ) (u : ℕ → Fin p → ℝ) :
    gramUtil L H u =
      ∑ t ∈ Icc (L + 1) H, Matrix.vecMulVec (covariateVec L u t) (covariateVec L u t) := by rfl

/-- Right-hand side cross-moment vector `∑_{t=L+1}^H r_t ũ_t` of the normal equations. -/
def leastSquaresRhs {p : ℕ} (L H : ℕ) (u : ℕ → Fin p → ℝ) (r : ℕ → ℝ) :
    (Fin L × Fin p) × Fin p → ℝ :=
  ∑ t ∈ Icc (L + 1) H, r t • covariateVec L u t

theorem leastSquaresRhs_def {p : ℕ} (L H : ℕ) (u : ℕ → Fin p → ℝ) (r : ℕ → ℝ) :
    leastSquaresRhs L H u r = ∑ t ∈ Icc (L + 1) H, r t • covariateVec L u t := by rfl

/-- Sum-of-squares regression objective `∑_{t=L+1}^H (r_t - vec(G)ᵀ ũ_t)^2`. -/
def leastSquaresObj {p : ℕ} (L H : ℕ) (u : ℕ → Fin p → ℝ) (r : ℕ → ℝ)
    (G : Matrix (Fin p) (Fin L × Fin p) ℝ) : ℝ :=
  ∑ t ∈ Icc (L + 1) H, (r t - dotProduct (vecMarkov G) (covariateVec L u t)) ^ 2

theorem leastSquaresObj_def {p : ℕ} (L H : ℕ) (u : ℕ → Fin p → ℝ) (r : ℕ → ℝ)
    (G : Matrix (Fin p) (Fin L × Fin p) ℝ) :
    leastSquaresObj L H u r G =
      ∑ t ∈ Icc (L + 1) H, (r t - dotProduct (vecMarkov G) (covariateVec L u t)) ^ 2 := by rfl

/-- Normal-equation least-squares Markov parameter estimator
`vec(Ĝ) = Ũ⁻¹ ∑_{t=L+1}^H ũ_t r_t`. -/
noncomputable def leastSquaresEst {p : ℕ} (L H : ℕ) (u : ℕ → Fin p → ℝ) (r : ℕ → ℝ) :
    Matrix (Fin p) (Fin L × Fin p) ℝ :=
  unvecMarkov ((gramUtil L H u)⁻¹.mulVec (leastSquaresRhs L H u r))

theorem leastSquaresEst_def {p : ℕ} (L H : ℕ) (u : ℕ → Fin p → ℝ) (r : ℕ → ℝ) :
    leastSquaresEst L H u r =
      unvecMarkov ((gramUtil L H u)⁻¹.mulVec (leastSquaresRhs L H u r)) := by rfl

@[simp]
theorem vecMarkov_leastSquaresEst {p : ℕ} (L H : ℕ) (u : ℕ → Fin p → ℝ) (r : ℕ → ℝ) :
    vecMarkov (leastSquaresEst L H u r) =
      (gramUtil L H u)⁻¹.mulVec (leastSquaresRhs L H u r) := by
  simp [leastSquaresEst]

/-! ### Spectral radius, finite Gelfand constant, and noise / excitation assumptions -/

/-- Real-valued spectral radius `ρ(A)` of a real square matrix `A`, defined via its complexification
`spectralRadius ℂ (A.map Complex.ofRealHom)`. -/
noncomputable def realSpectralRadius {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (spectralRadius ℂ (A.map Complex.ofRealHom)).toReal

theorem realSpectralRadius_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    realSpectralRadius A = (spectralRadius ℂ (A.map Complex.ofRealHom)).toReal := by rfl

/-- Finite Gelfand stability factor `φ(A, ρ) = sup_{k ∈ ℤ_+} (‖A^k‖ / ρ^k)`
(`\label{lem:finite-gelfand}`, `supplement.tex` line 542). -/
noncomputable def phiGelfand {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (ρ : ℝ) : ℝ :=
  sSup {y : ℝ | ∃ k : ℕ, 1 ≤ k ∧ y = ‖A ^ k‖ / ρ ^ k}

theorem phiGelfand_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (ρ : ℝ) :
    phiGelfand A ρ = sSup {y : ℝ | ∃ k : ℕ, 1 ≤ k ∧ y = ‖A ^ k‖ / ρ ^ k} := by rfl

/-- Cumulative weighted state-noise spectral factor
`Λ_w^{(L)} = ∑_{k=0}^{L-1} √(λ_max(C A^k Σ_w (A^k)ᵀ Cᵀ))`. -/
noncomputable def noiseSpectralSum {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (SigmaW : Matrix (Fin n) (Fin n) ℝ) (L : ℕ) : ℝ :=
  ∑ k ∈ range L, Real.sqrt ((C * (A ^ k) * SigmaW * (A ^ k)ᵀ * Cᵀ).lambdaMax)

theorem noiseSpectralSum_def {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (SigmaW : Matrix (Fin n) (Fin n) ℝ) (L : ℕ) :
    noiseSpectralSum A C SigmaW L =
      ∑ k ∈ range L, Real.sqrt ((C * (A ^ k) * SigmaW * (A ^ k)ᵀ * Cᵀ).lambdaMax) := by rfl

/-- Persistence of excitation of a regressor sequence `φ_k ∈ ℝ^d` (`supplement.tex` Definition 1,
lines 90–96): there exist a positive definite matrix `U` and a threshold `N₀` such that for all
`m ≥ N₀`, `(1 / m) ∑_{k=0}^{m-1} φ_k φ_kᵀ ⪰ U` in the Loewner order. -/
def IsPersistentlyExciting {d : Type*} (φ : ℕ → d → ℝ) : Prop :=
  ∃ U : Matrix d d ℝ, U.PosDef ∧ ∃ N₀ : ℕ, 1 ≤ N₀ ∧
    ∀ m : ℕ, N₀ ≤ m →
      U ≤ ((m : ℝ)⁻¹ • ∑ k ∈ range m, Matrix.vecMulVec (φ k) (φ k))

theorem isPersistentlyExciting_def {d : Type*} (φ : ℕ → d → ℝ) :
    IsPersistentlyExciting φ ↔
      ∃ U : Matrix d d ℝ, U.PosDef ∧ ∃ N₀ : ℕ, 1 ≤ N₀ ∧
        ∀ m : ℕ, N₀ ≤ m →
          U ≤ ((m : ℝ)⁻¹ • ∑ k ∈ range m, Matrix.vecMulVec (φ k) (φ k)) := by rfl

/-- Centered isotropic random vector `u : Ω → Fin p → ℝ`: zero mean `𝔼[u_i] = 0` and identity
second-moment matrix `𝔼[u uᵀ] = I_p`. -/
def IsCenteredIsotropic {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    (u : Ω → Fin p → ℝ) (μ : Measure Ω) : Prop :=
  (∀ i : Fin p, Integrable (fun ω ↦ u ω i) μ ∧ ∫ ω, u ω i ∂μ = 0) ∧
    (∀ i j : Fin p, Integrable (fun ω ↦ u ω i * u ω j) μ ∧
      ∫ ω, u ω i * u ω j ∂μ = if i = j then 1 else 0)

theorem isCenteredIsotropic_def {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    (u : Ω → Fin p → ℝ) (μ : Measure Ω) :
    IsCenteredIsotropic u μ ↔
      (∀ i : Fin p, Integrable (fun ω ↦ u ω i) μ ∧ ∫ ω, u ω i ∂μ = 0) ∧
        (∀ i j : Fin p, Integrable (fun ω ↦ u ω i * u ω j) μ ∧
          ∫ ω, u ω i * u ω j ∂μ = if i = j then 1 else 0) := by rfl

/-- Improved Rademacher persistence-of-excitation sample-complexity threshold
`N(p, L, δ) = 32 (L + 1) m_4 (log(2(L + 1)/δ) + p^2 L log(1 + 16 p^2 L))`. -/
noncomputable def peSampleComplexity (p L : ℕ) (m4 δ : ℝ) : ℝ :=
  32 * ((L : ℝ) + 1) * m4 *
    (Real.log (2 * ((L : ℝ) + 1) / δ) +
      ((p : ℝ) ^ 2 * (L : ℝ)) * Real.log (1 + 16 * (p : ℝ) ^ 2 * (L : ℝ)))

theorem peSampleComplexity_def (p L : ℕ) (m4 δ : ℝ) :
    peSampleComplexity p L m4 δ =
      32 * ((L : ℝ) + 1) * m4 *
        (Real.log (2 * ((L : ℝ) + 1) / δ) +
          ((p : ℝ) ^ 2 * (L : ℝ)) * Real.log (1 + 16 * (p : ℝ) ^ 2 * (L : ℝ))) := by rfl

/-- Centered sub-Gaussian random vector `w : Ω → Fin n → ℝ` with positive-semidefinite covariance
proxy `SigmaW`: for every `v ∈ ℝ^n`, `vᵀ w` has sub-Gaussian MGF parameter `vᵀ SigmaW v`. -/
def HasSubgaussianCovProxy {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (w : Ω → Fin n → ℝ) (SigmaW : Matrix (Fin n) (Fin n) ℝ) (μ : Measure Ω) : Prop :=
  SigmaW.PosSemidef ∧ AEMeasurable w μ ∧
    ∀ v : Fin n → ℝ,
      HasSubgaussianMGF (fun ω ↦ dotProduct v (w ω)) (Real.toNNReal (quadForm SigmaW v)) μ

theorem hasSubgaussianCovProxy_def {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (w : Ω → Fin n → ℝ) (SigmaW : Matrix (Fin n) (Fin n) ℝ) (μ : Measure Ω) :
    HasSubgaussianCovProxy w SigmaW μ ↔
      SigmaW.PosSemidef ∧ AEMeasurable w μ ∧
        ∀ v : Fin n → ℝ,
          HasSubgaussianMGF (fun ω ↦ dotProduct v (w ω)) (Real.toNNReal (quadForm SigmaW v)) μ := by
  rfl

/-- Product Rademacher distribution `Unif({-1, +1}^p)` on `Fin p → ℝ`. -/
noncomputable def rademacherVecMeasure (p : ℕ) : Measure (Fin p → ℝ) :=
  Measure.pi fun _ : Fin p ↦ TauCeti.Probability.rademacherMeasure

theorem rademacherVecMeasure_def (p : ℕ) :
    rademacherVecMeasure p = Measure.pi fun _ : Fin p ↦ TauCeti.Probability.rademacherMeasure := by
  rfl

instance instIsProbabilityMeasureRademacherVecMeasure (p : ℕ) :
    IsProbabilityMeasure (rademacherVecMeasure p) := by
  rw [rademacherVecMeasure_def]
  infer_instance

/-- Standing system-identification hypotheses of Assumption 1 over horizon
`0, ..., H`: (a) `A` is Schur-stable; (b) `{w_t}` and `{z_t}` are mutually independent i.i.d.
centered sub-Gaussian sequences with proxies `SigmaW` and `σz^2`; (c) `{u_t}` are i.i.d. uniform
Rademacher vectors on `{-1, +1}^p`, mutually independent of `{w_t}` and `{z_t}`. -/
def IsSysIdTrajectory {Ω : Type*} [MeasurableSpace Ω] {n p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (SigmaW : Matrix (Fin n) (Fin n) ℝ) (σz : ℝ≥0) (H : ℕ)
    (u : ℕ → Ω → Fin p → ℝ) (w : ℕ → Ω → Fin n → ℝ) (z : ℕ → Ω → ℝ)
    (μ : Measure Ω) : Prop :=
  A.IsSchurStable ∧
    (∀ t ≤ H, Measurable (u t) ∧ HasLaw (u t) (rademacherVecMeasure p) μ) ∧
    (∀ t ≤ H, Measurable (w t) ∧ HasSubgaussianCovProxy (w t) SigmaW μ) ∧
    (∀ t ≤ H, Measurable (z t) ∧ HasSubgaussianMGF (z t) (σz ^ 2) μ) ∧
    iIndepFun (fun t : Fin (H + 1) ↦ u t.1) μ ∧
    iIndepFun (fun t : Fin (H + 1) ↦ w t.1) μ ∧
    iIndepFun (fun t : Fin (H + 1) ↦ z t.1) μ ∧
    iIndepFun (fun t : Fin (H + 1) ↦ fun ω ↦ (u t.1 ω, w t.1 ω)) μ ∧
    (∀ t ≤ H, IndepFun (u t) (w t) μ) ∧
    IndepFun (fun ω (t : Fin (H + 1)) ↦ u t.1 ω)
      (fun ω (t : Fin (H + 1)) ↦ (w t.1 ω, z t.1 ω)) μ ∧
    IndepFun (fun ω (t : Fin (H + 1)) ↦ w t.1 ω)
      (fun ω (t : Fin (H + 1)) ↦ z t.1 ω) μ

theorem isSysIdTrajectory_def {Ω : Type*} [MeasurableSpace Ω] {n p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (SigmaW : Matrix (Fin n) (Fin n) ℝ) (σz : ℝ≥0) (H : ℕ)
    (u : ℕ → Ω → Fin p → ℝ) (w : ℕ → Ω → Fin n → ℝ) (z : ℕ → Ω → ℝ)
    (μ : Measure Ω) :
    IsSysIdTrajectory A SigmaW σz H u w z μ ↔
      A.IsSchurStable ∧
        (∀ t ≤ H, Measurable (u t) ∧ HasLaw (u t) (rademacherVecMeasure p) μ) ∧
        (∀ t ≤ H, Measurable (w t) ∧ HasSubgaussianCovProxy (w t) SigmaW μ) ∧
        (∀ t ≤ H, Measurable (z t) ∧ HasSubgaussianMGF (z t) (σz ^ 2) μ) ∧
        iIndepFun (fun t : Fin (H + 1) ↦ u t.1) μ ∧
        iIndepFun (fun t : Fin (H + 1) ↦ w t.1) μ ∧
        iIndepFun (fun t : Fin (H + 1) ↦ z t.1) μ ∧
        iIndepFun (fun t : Fin (H + 1) ↦ fun ω ↦ (u t.1 ω, w t.1 ω)) μ ∧
        (∀ t ≤ H, IndepFun (u t) (w t) μ) ∧
        IndepFun (fun ω (t : Fin (H + 1)) ↦ u t.1 ω)
          (fun ω (t : Fin (H + 1)) ↦ (w t.1 ω, z t.1 ω)) μ ∧
        IndepFun (fun ω (t : Fin (H + 1)) ↦ w t.1 ω)
          (fun ω (t : Fin (H + 1)) ↦ z t.1 ω) μ := by rfl

/-! ### Regret benchmark and regret decomposition (`main.tex` Sections 2 & 5) -/

/-- Open-loop commit-phase regret
`1/2 (u*_{0:T})ᵀ S_T u*_{0:T} - 1/2 (u^π_{H+1:T})ᵀ S_{T-H-1} u^π_{H+1:T}`
(`\label{sec:regret-analysis}`, `main.tex` lines 344–346). -/
noncomputable def openLoopRegret {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (T H : ℕ)
    (uStar : Fin (T + 1) × Fin p → ℝ) (uPi : Fin (T - H) × Fin p → ℝ) : ℝ :=
  (1 / 2 : ℝ) * quadForm (symmToeplitzS A B C (T + 1)) uStar -
    (1 / 2 : ℝ) * quadForm (symmToeplitzS A B C (T - H)) uPi

theorem openLoopRegret_def {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (T H : ℕ)
    (uStar : Fin (T + 1) × Fin p → ℝ) (uPi : Fin (T - H) × Fin p → ℝ) :
    openLoopRegret A B C T H uStar uPi =
      (1 / 2 : ℝ) * quadForm (symmToeplitzS A B C (T + 1)) uStar -
        (1 / 2 : ℝ) * quadForm (symmToeplitzS A B C (T - H)) uPi := by rfl

/-- First regret decomposition term
`R_{1,T} = (u*_{0:T})ᵀ S_T u*_{0:T} - ũ_{H+1:T}ᵀ S_{T-H-1} ũ_{H+1:T}` (`main.tex` line 355). -/
def regretR1 {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (T H : ℕ)
    (uStar : Fin (T + 1) × Fin p → ℝ) (uTilde : Fin (T - H) × Fin p → ℝ) : ℝ :=
  quadForm (symmToeplitzS A B C (T + 1)) uStar -
    quadForm (symmToeplitzS A B C (T - H)) uTilde

theorem regretR1_def {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (T H : ℕ)
    (uStar : Fin (T + 1) × Fin p → ℝ) (uTilde : Fin (T - H) × Fin p → ℝ) :
    regretR1 A B C T H uStar uTilde =
      quadForm (symmToeplitzS A B C (T + 1)) uStar -
        quadForm (symmToeplitzS A B C (T - H)) uTilde := by rfl

/-- Second regret decomposition term
`R_{2,T} = ũ_{H+1:T}ᵀ S_{T-H-1} ũ_{H+1:T} - (u^π_{H+1:T})ᵀ Ŝ_{T-H-1} u^π_{H+1:T}`
(`main.tex` lines 356–357). -/
def regretR2 {n p L : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (Ghat : Matrix (Fin p) (Fin L × Fin p) ℝ) (T H : ℕ)
    (uTilde uPi : Fin (T - H) × Fin p → ℝ) : ℝ :=
  quadForm (symmToeplitzS A B C (T - H)) uTilde -
    quadForm (estSymmToeplitzS Ghat (T - H)) uPi

theorem regretR2_def {n p L : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (Ghat : Matrix (Fin p) (Fin L × Fin p) ℝ) (T H : ℕ)
    (uTilde uPi : Fin (T - H) × Fin p → ℝ) :
    regretR2 A B C Ghat T H uTilde uPi =
      quadForm (symmToeplitzS A B C (T - H)) uTilde -
        quadForm (estSymmToeplitzS Ghat (T - H)) uPi := by rfl

/-- Third regret decomposition term
`R_{3,T} = (u^π_{H+1:T})ᵀ (Ŝ_{T-H-1} - S_{T-H-1}) u^π_{H+1:T}` (`main.tex` line 358). -/
def regretR3 {n p L : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (Ghat : Matrix (Fin p) (Fin L × Fin p) ℝ) (T H : ℕ)
    (uPi : Fin (T - H) × Fin p → ℝ) : ℝ :=
  quadForm (estSymmToeplitzS Ghat (T - H) - symmToeplitzS A B C (T - H)) uPi

theorem regretR3_def {n p L : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (Ghat : Matrix (Fin p) (Fin L × Fin p) ℝ) (T H : ℕ)
    (uPi : Fin (T - H) × Fin p → ℝ) :
    regretR3 A B C Ghat T H uPi =
      quadForm (estSymmToeplitzS Ghat (T - H) - symmToeplitzS A B C (T - H)) uPi := by rfl

/-! ### Semidefinite relaxation and Sign-Iteration (`main.tex` Section 6) -/

/-- Feasible set of the semidefinite relaxation of binary quadratic maximization:
`{X ∈ ℝ^{m × m} | X ⪰ 0 ∧ ∀ i, X_{ii} = 1}`. -/
def sdpRelaxedSet (ι : Type*) : Set (Matrix ι ι ℝ) :=
  {X | X.PosSemidef ∧ ∀ i : ι, X i i = 1}

theorem sdpRelaxedSet_def (ι : Type*) :
    sdpRelaxedSet ι = {X | X.PosSemidef ∧ ∀ i : ι, X i i = 1} := by rfl

@[simp]
theorem mem_sdpRelaxedSet_iff {ι : Type*} {X : Matrix ι ι ℝ} :
    X ∈ sdpRelaxedSet ι ↔ X.PosSemidef ∧ ∀ i : ι, X i i = 1 := by rfl

/-- Exact rank-one binary semidefinite feasible set
`{X ∈ ℝ^{m × m} | X ⪰ 0 ∧ rank(X) = 1 ∧ ∀ i, X_{ii} = 1}`. -/
def sdpRankOneSet (ι : Type*) [Fintype ι] : Set (Matrix ι ι ℝ) :=
  {X | X.PosSemidef ∧ X.rank = 1 ∧ ∀ i : ι, X i i = 1}

theorem sdpRankOneSet_def (ι : Type*) [Fintype ι] :
    sdpRankOneSet ι = {X | X.PosSemidef ∧ X.rank = 1 ∧ ∀ i : ι, X i i = 1} := by rfl

@[simp]
theorem mem_sdpRankOneSet_iff {ι : Type*} [Fintype ι] {X : Matrix ι ι ℝ} :
    X ∈ sdpRankOneSet ι ↔ X.PosSemidef ∧ X.rank = 1 ∧ ∀ i : ι, X i i = 1 := by rfl

/-- One synchronous step of the Sign-Iteration method (`\label{subsec:sign-iter}`,
`main.tex` lines 483–489): updates `x_i` to `+1` if `(W x)_i > 0`, `-1` if `(W x)_i < 0`, and
retains `x_i` if `(W x)_i = 0`. -/
noncomputable def signIterStep {ι : Type*} [Fintype ι] (W : Matrix ι ι ℝ) (x : ι → ℝ) : ι → ℝ :=
  fun i ↦
    if 0 < W.mulVec x i then 1
    else if W.mulVec x i < 0 then -1
    else x i

@[simp]
theorem signIterStep_apply {ι : Type*} [Fintype ι] (W : Matrix ι ι ℝ) (x : ι → ℝ) (i : ι) :
    signIterStep W x i =
      if 0 < W.mulVec x i then 1
      else if W.mulVec x i < 0 then -1
      else x i := by rfl

/-- `k`-step synchronous Sign-Iteration trajectory starting at `x₀`. -/
noncomputable def signIter {ι : Type*} [Fintype ι] (W : Matrix ι ι ℝ) (x₀ : ι → ℝ) :
    ℕ → ι → ℝ
  | 0 => x₀
  | k + 1 => signIterStep W (signIter W x₀ k)

@[simp]
theorem signIter_zero {ι : Type*} [Fintype ι] (W : Matrix ι ι ℝ) (x₀ : ι → ℝ) :
    signIter W x₀ 0 = x₀ := by rfl

@[simp]
theorem signIter_succ {ι : Type*} [Fintype ι] (W : Matrix ι ι ℝ) (x₀ : ι → ℝ) (k : ℕ) :
    signIter W x₀ (k + 1) = signIterStep W (signIter W x₀ k) := by rfl

/-- Single-coordinate greedy sign-flip update at coordinate `i` (asynchronous coordinate ascent on
`xᵀ W x`). -/
noncomputable def signCoordStep {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Matrix ι ι ℝ) (i : ι) (x : ι → ℝ) : ι → ℝ :=
  Function.update x i
    (if 0 < ∑ j ≠ i, W i j * x j then 1
     else if ∑ j ≠ i, W i j * x j < 0 then -1
     else x i)

theorem signCoordStep_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Matrix ι ι ℝ) (i : ι) (x : ι → ℝ) :
    signCoordStep W i x =
      Function.update x i
        (if 0 < ∑ j ≠ i, W i j * x j then 1
         else if ∑ j ≠ i, W i j * x j < 0 then -1
         else x i) := by rfl

@[simp]
theorem signCoordStep_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Matrix ι ι ℝ) (i : ι) (x : ι → ℝ) (k : ι) :
    signCoordStep W i x k =
      Function.update x i
        (if 0 < ∑ j ≠ i, W i j * x j then 1
         else if ∑ j ≠ i, W i j * x j < 0 then -1
         else x i) k := by rfl

end Papers.arxiv_2510_16208
