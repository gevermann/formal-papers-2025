module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ke Ren, Peyman Mohajerin Esfahani, Angelos
   Georghiou, "Inverse Optimization via Learning Feasible Regions", arXiv:2505.15025 (v1,
   arXiv:2505.15025v1), https://arxiv.org/abs/2505.15025. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.KroneckerGradient
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2505_15025.ExactReformulation

/-!
# Predictability Gradient Formula and Smoothed Risk Programs

Formalizes Sections 3.1--3.2 (`\label{alg:vanilla}`, `\eqref{smoothed_formulation}`,
`\label{Alg:smooth}`) and Appendix D (`\label{Section_adaptive_smoothing}`,
`\eqref{smoothed_formulation1}`) of *Inverse Optimization via Learning Feasible Regions*
(`arXiv:2505.15025v1`) under standard Lean axioms:

1. **Predictability Lagrangian gradient and Algorithm 1 step (Section 3.1)**: full per-sample
   Lagrangian `predLagrangian` (including multiplier `ν` on `⟪c(s), x + γ - b_θ(s)⟫ - ⟪λ, h⟫ ≤ 0`),
   consistency `predLagrangian = ‖γ‖` under feasibility and complementary slackness, Fréchet
   derivatives in `A₀` and `A_k` via `Matrix.frobeniusReInnerCLM` and `Matrix.vecMulVec`, and
   step operators `algVanillaStepA0`, `algVanillaStepA1`.
2. **Smoothed programs (`\eqref{smoothed_formulation}`, `\eqref{smoothed_formulation1}`,
   `\label{Alg:smooth}`)**: feasibility predicates, optimal values, nonnegativity, monotonicity in
   `(ε₁, ε₂)`, relaxation bounds `smoothed ≤ exact`, and adaptive penalty update
   `algSmoothPenaltyStep`.

## Main declarations

- `Papers.«arxiv-2505.15025».predLagrangian`,
  `Papers.«arxiv-2505.15025».predLagrangian_eq_norm_of_feasible_complSlack`,
  `Papers.«arxiv-2505.15025».predMatrixGrad`, `Papers.«arxiv-2505.15025».algVanillaStepA0`,
  `Papers.«arxiv-2505.15025».algVanillaStepA1`,
  `Papers.«arxiv-2505.15025».hasFDerivAt_predLagrangian_A0`,
  `Papers.«arxiv-2505.15025».hasFDerivAt_predLagrangian_A1`,
  `Papers.«arxiv-2505.15025».hasFDerivAt_sum_predLagrangian_A0`,
  `Papers.«arxiv-2505.15025».hasFDerivAt_sum_predLagrangian_A1`.
- `Papers.«arxiv-2505.15025».SmoothedPredSampleFeasible`,
  `Papers.«arxiv-2505.15025».smoothedPredOptVal`,
  `Papers.«arxiv-2505.15025».smoothedPredEmpiricalObj`,
  `Papers.«arxiv-2505.15025».smoothedPredOptVal_le_smoothedPredEmpiricalObj`,
  `Papers.«arxiv-2505.15025».SmoothedSuboptSampleFeasible`,
  `Papers.«arxiv-2505.15025».smoothedSuboptOptValWith`,
  `Papers.«arxiv-2505.15025».smoothedPredOptVal_le_reformPredOptVal`,
  `Papers.«arxiv-2505.15025».smoothedSuboptOptValWith_le_reformSuboptOptValWith`,
  `Papers.«arxiv-2505.15025».algSmoothPenaltyStep`,
  `Papers.«arxiv-2505.15025».algSmoothPenaltyStep_le`.

## Source correspondence

Anchored to `ICML_2025_CameraReady.tex`:
- Section 3.1 (lines 449--468, `\label{alg:vanilla}`): `predLagrangian`,
  `predLagrangian_eq_norm_of_feasible_complSlack`, `predMatrixGrad`,
  `hasFDerivAt_predLagrangian_A0`, `hasFDerivAt_predLagrangian_A1`, `algVanillaStepA0`,
  `algVanillaStepA1`, `hasFDerivAt_sum_predLagrangian_A0`, `hasFDerivAt_sum_predLagrangian_A1`.
- Section 3.2 (lines 480--517, `\eqref{smoothed_formulation}`, `\label{Alg:smooth}`) and
  Appendix D (`\label{Section_adaptive_smoothing}`, `\eqref{smoothed_formulation1}`,
  lines 916--955): `SmoothedPredSampleFeasible`, `smoothedPredOptVal`,
  `smoothedPredEmpiricalObj`, `smoothedPredOptVal_le_smoothedPredEmpiricalObj`,
  `SmoothedSuboptSampleFeasible`, `smoothedSuboptOptValWith`,
  `smoothedPredOptVal_le_reformPredOptVal`, `smoothedSuboptOptValWith_le_reformSuboptOptValWith`,
  `algSmoothPenaltyStep`, `algSmoothPenaltyStep_le`.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2505_15025

/-! ### 1. Predictability Loss Lagrangian Gradient Formula -/

section GradientFormula
open scoped Matrix.Norms.Frobenius

private lemma inner_matMulCLM_eq_sum_mul {n p : ℕ} (v : EuclideanSpace ℝ (Fin n))
    (M : Matrix (Fin n) (Fin p) ℝ) (u : EuclideanSpace ℝ (Fin p)) :
    inner ℝ v (matMulCLM M u) = ∑ i : Fin n, ∑ j : Fin p, v.ofLp i * u.ofLp j * M i j := by
  rw [inner_eq_dotProduct, dotProduct]; simp only [matMulCLM_ofLp_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Per-sample Lagrangian of the dualized predictability program for fixed `(A0, A1, b0, b1)` and
primal-dual point `(γ, z, lam, beta, mu, nu)` at sample `(x, s)`, including the scalar multiplier
`nu` on the primal-dual optimality inequality `⟪c, x + γ - b_θ(s)⟫ - ⟪λ, h⟫ ≤ 0`. -/
noncomputable def predLagrangian {n l p K : ℕ} (H : Matrix (Fin l) (Fin p) ℝ)
    (h : EuclideanSpace ℝ (Fin l)) (c x : EuclideanSpace ℝ (Fin n)) (s : EuclideanSpace ℝ (Fin K))
    (A0 : Matrix (Fin n) (Fin p) ℝ) (A1 : Fin K → Matrix (Fin n) (Fin p) ℝ)
    (b0 : EuclideanSpace ℝ (Fin n)) (b1 : Fin K → EuclideanSpace ℝ (Fin n))
    (γ : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin p)) (lam : EuclideanSpace ℝ (Fin l))
    (beta : EuclideanSpace ℝ (Fin n)) (mu : EuclideanSpace ℝ (Fin p)) (nu : ℝ) : ℝ :=
  ‖γ‖ + inner ℝ beta (x + γ - matMulCLM (affineMatrixParam A0 A1 s) z - affineVecParam b0 b1 s) +
    inner ℝ (matMulCLM (affineMatrixParam A0 A1 s)ᵀ c - matMulCLM Hᵀ lam) mu +
    nu * (inner ℝ c (x + γ - affineVecParam b0 b1 s) - inner ℝ lam h)

/-- At any primal-dual feasible point satisfying complementary slackness on the scalar inequality
constraint, `predLagrangian` evaluates identically to the forward residual norm `‖γ‖`. -/
theorem predLagrangian_eq_norm_of_feasible_complSlack {n l p K : ℕ}
    {H : Matrix (Fin l) (Fin p) ℝ} {h : EuclideanSpace ℝ (Fin l)}
    {Kcone : ProperCone ℝ (EuclideanSpace ℝ (Fin l))} {c x : EuclideanSpace ℝ (Fin n)}
    {s : EuclideanSpace ℝ (Fin K)} {A0 : Matrix (Fin n) (Fin p) ℝ}
    {A1 : Fin K → Matrix (Fin n) (Fin p) ℝ} {b0 : EuclideanSpace ℝ (Fin n)}
    {b1 : Fin K → EuclideanSpace ℝ (Fin n)} {γ : EuclideanSpace ℝ (Fin n)}
    {z : EuclideanSpace ℝ (Fin p)} {lam : EuclideanSpace ℝ (Fin l)}
    {beta : EuclideanSpace ℝ (Fin n)} {mu : EuclideanSpace ℝ (Fin p)} {nu : ℝ}
    (hfeas : PredReformFeasible H h Kcone c x (affineMatrixParam A0 A1 s)
      (affineVecParam b0 b1 s) γ z lam)
    (hcs : nu * (inner ℝ c (x + γ - affineVecParam b0 b1 s) - inner ℝ lam h) = 0) :
    predLagrangian H h c x s A0 A1 b0 b1 γ z lam beta mu nu = ‖γ‖ := by
  rcases hfeas with ⟨_, _, heq, hstat, _⟩
  have h1 : x + γ - matMulCLM (affineMatrixParam A0 A1 s) z - affineVecParam b0 b1 s = 0 := by
    rw [heq]; abel
  rw [predLagrangian, h1, hstat, hcs, inner_zero_right, inner_zero_left]; ring

/-- Scaled rank-two matrix gradient `scale • (c μᵀ - β zᵀ)` (`scale = 1` for `A₀` and `scale = s_k`
for `A_k`), defined via `Matrix.vecMulVec`. -/
def predMatrixGrad {n p : ℕ} (scale : ℝ) (c beta : EuclideanSpace ℝ (Fin n))
    (z mu : EuclideanSpace ℝ (Fin p)) : Matrix (Fin n) (Fin p) ℝ :=
  scale • (Matrix.vecMulVec c.ofLp mu.ofLp - Matrix.vecMulVec beta.ofLp z.ofLp)

lemma predMatrixGrad_def {n p : ℕ} (scale : ℝ) (c beta : EuclideanSpace ℝ (Fin n))
    (z mu : EuclideanSpace ℝ (Fin p)) :
    predMatrixGrad scale c beta z mu =
      scale • (Matrix.vecMulVec c.ofLp mu.ofLp - Matrix.vecMulVec beta.ofLp z.ofLp) := rfl

@[simp, grind =] lemma predMatrixGrad_apply {n p : ℕ} (scale : ℝ)
    (c beta : EuclideanSpace ℝ (Fin n)) (z mu : EuclideanSpace ℝ (Fin p)) (i : Fin n) (j : Fin p) :
    predMatrixGrad scale c beta z mu i j =
      scale * (c.ofLp i * mu.ofLp j - beta.ofLp i * z.ofLp j) := rfl

private lemma frobeniusReInnerCLM_predMatrixGrad {n p : ℕ} (scale : ℝ)
    (c beta : EuclideanSpace ℝ (Fin n)) (z mu : EuclideanSpace ℝ (Fin p))
    (M : Matrix (Fin n) (Fin p) ℝ) :
    Matrix.frobeniusReInnerCLM (predMatrixGrad scale c beta z mu) M =
      scale * (inner ℝ (matMulCLM Mᵀ c) mu - inner ℝ beta (matMulCLM M z)) := by
  rw [Matrix.frobeniusReInnerCLM_apply, RCLike.re_to_real, Matrix.frobenius_real_inner_eq_sum_mul,
    ← inner_matMulCLM_right, inner_matMulCLM_eq_sum_mul, inner_matMulCLM_eq_sum_mul]
  simp only [predMatrixGrad_apply, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, mul_assoc]

/-- Fréchet derivative of `A₀ ↦ predLagrangian ...` given by Frobenius pairing
`Matrix.frobeniusReInnerCLM` with `predMatrixGrad 1 c beta z mu = c μᵀ - β zᵀ`. -/
theorem hasFDerivAt_predLagrangian_A0 {n l p K : ℕ} (H : Matrix (Fin l) (Fin p) ℝ)
    (h : EuclideanSpace ℝ (Fin l)) (c x : EuclideanSpace ℝ (Fin n)) (s : EuclideanSpace ℝ (Fin K))
    (A0 : Matrix (Fin n) (Fin p) ℝ) (A1 : Fin K → Matrix (Fin n) (Fin p) ℝ)
    (b0 : EuclideanSpace ℝ (Fin n)) (b1 : Fin K → EuclideanSpace ℝ (Fin n))
    (γ : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin p)) (lam : EuclideanSpace ℝ (Fin l))
    (beta : EuclideanSpace ℝ (Fin n)) (mu : EuclideanSpace ℝ (Fin p)) (nu : ℝ) :
    HasFDerivAt (fun M ↦ predLagrangian H h c x s M A1 b0 b1 γ z lam beta mu nu)
      (Matrix.frobeniusReInnerCLM (predMatrixGrad 1 c beta z mu)) A0 := by
  let Asum : Matrix (Fin n) (Fin p) ℝ := ∑ k : Fin K, s.ofLp k • A1 k
  let C : ℝ := ‖γ‖ + inner ℝ beta (x + γ - matMulCLM Asum z - affineVecParam b0 b1 s) +
    inner ℝ (matMulCLM Asumᵀ c - matMulCLM Hᵀ lam) mu +
    nu * (inner ℝ c (x + γ - affineVecParam b0 b1 s) - inner ℝ lam h)
  have heq : (fun M ↦ predLagrangian H h c x s M A1 b0 b1 γ z lam beta mu nu) =
      fun M ↦ Matrix.frobeniusReInnerCLM (predMatrixGrad 1 c beta z mu) M + C := by
    ext M
    have hA : affineMatrixParam M A1 s = M + Asum := rfl
    have hm1 : matMulCLM (affineMatrixParam M A1 s) z = matMulCLM M z + matMulCLM Asum z := by
      rw [hA, matMulCLM_add]; rfl
    have hm2 : matMulCLM (affineMatrixParam M A1 s)ᵀ c = matMulCLM Mᵀ c + matMulCLM Asumᵀ c := by
      rw [hA, Matrix.transpose_add, matMulCLM_add]; rfl
    rw [predLagrangian, hm1, hm2, frobeniusReInnerCLM_predMatrixGrad, one_mul]
    rw [show x + γ - (matMulCLM M z + matMulCLM Asum z) - affineVecParam b0 b1 s =
        (x + γ - matMulCLM Asum z - affineVecParam b0 b1 s) - matMulCLM M z by abel,
      show (matMulCLM Mᵀ c + matMulCLM Asumᵀ c) - matMulCLM Hᵀ lam =
        matMulCLM Mᵀ c + (matMulCLM Asumᵀ c - matMulCLM Hᵀ lam) by abel,
      inner_sub_right, inner_add_left]
    dsimp [C]; ring
  rw [heq]
  exact (Matrix.frobeniusReInnerCLM (predMatrixGrad 1 c beta z mu)).hasFDerivAt.add_const C

/-- Fréchet derivative of `M ↦ predLagrangian ... (Function.update A1 k₀ M)` given by Frobenius
pairing `Matrix.frobeniusReInnerCLM` with `predMatrixGrad (s.ofLp k₀) c beta z mu`. -/
theorem hasFDerivAt_predLagrangian_A1 {n l p K : ℕ} (H : Matrix (Fin l) (Fin p) ℝ)
    (h : EuclideanSpace ℝ (Fin l)) (c x : EuclideanSpace ℝ (Fin n)) (s : EuclideanSpace ℝ (Fin K))
    (A0 : Matrix (Fin n) (Fin p) ℝ) (A1 : Fin K → Matrix (Fin n) (Fin p) ℝ) (k₀ : Fin K)
    (b0 : EuclideanSpace ℝ (Fin n)) (b1 : Fin K → EuclideanSpace ℝ (Fin n))
    (γ : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin p)) (lam : EuclideanSpace ℝ (Fin l))
    (beta : EuclideanSpace ℝ (Fin n)) (mu : EuclideanSpace ℝ (Fin p)) (nu : ℝ) :
    HasFDerivAt (fun M ↦ predLagrangian H h c x s A0 (Function.update A1 k₀ M) b0 b1 γ z lam beta
      mu nu) (Matrix.frobeniusReInnerCLM (predMatrixGrad (s.ofLp k₀) c beta z mu)) (A1 k₀) := by
  let Arest : Matrix (Fin n) (Fin p) ℝ := A0 + ∑ k ∈ Finset.univ.erase k₀, s.ofLp k • A1 k
  let C : ℝ := ‖γ‖ + inner ℝ beta (x + γ - matMulCLM Arest z - affineVecParam b0 b1 s) +
    inner ℝ (matMulCLM Arestᵀ c - matMulCLM Hᵀ lam) mu +
    nu * (inner ℝ c (x + γ - affineVecParam b0 b1 s) - inner ℝ lam h)
  have heq : (fun M ↦ predLagrangian H h c x s A0 (Function.update A1 k₀ M) b0 b1 γ z lam beta
        mu nu) =
      fun M ↦ Matrix.frobeniusReInnerCLM (predMatrixGrad (s.ofLp k₀) c beta z mu) M + C := by
    ext M
    have hA : affineMatrixParam A0 (Function.update A1 k₀ M) s = Arest + s.ofLp k₀ • M := by
      have hsum := Finset.add_sum_erase Finset.univ
        (fun k ↦ s.ofLp k • Function.update A1 k₀ M k) (Finset.mem_univ k₀)
      have herase : ∑ k ∈ Finset.univ.erase k₀, s.ofLp k • Function.update A1 k₀ M k =
          ∑ k ∈ Finset.univ.erase k₀, s.ofLp k • A1 k :=
        Finset.sum_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
      rw [affineMatrixParam_def, ← hsum, Function.update_self, herase]; dsimp [Arest]; abel
    have hm1 : matMulCLM (affineMatrixParam A0 (Function.update A1 k₀ M) s) z =
        matMulCLM Arest z + s.ofLp k₀ • matMulCLM M z := by
      rw [hA, matMulCLM_add, matMulCLM_smul]; rfl
    have hm2 : matMulCLM (affineMatrixParam A0 (Function.update A1 k₀ M) s)ᵀ c =
        matMulCLM Arestᵀ c + s.ofLp k₀ • matMulCLM Mᵀ c := by
      rw [hA, Matrix.transpose_add, Matrix.transpose_smul, matMulCLM_add, matMulCLM_smul]; rfl
    rw [predLagrangian, hm1, hm2, frobeniusReInnerCLM_predMatrixGrad]
    rw [show x + γ - (matMulCLM Arest z + s.ofLp k₀ • matMulCLM M z) - affineVecParam b0 b1 s =
        (x + γ - matMulCLM Arest z - affineVecParam b0 b1 s) - s.ofLp k₀ • matMulCLM M z by abel,
      show (matMulCLM Arestᵀ c + s.ofLp k₀ • matMulCLM Mᵀ c) - matMulCLM Hᵀ lam =
        s.ofLp k₀ • matMulCLM Mᵀ c + (matMulCLM Arestᵀ c - matMulCLM Hᵀ lam) by abel,
      inner_sub_right, inner_add_left, inner_smul_right, inner_smul_left]
    simp only [starRingEnd_apply, star_trivial, C]; ring
  rw [heq]
  exact (Matrix.frobeniusReInnerCLM
    (predMatrixGrad (s.ofLp k₀) c beta z mu)).hasFDerivAt.add_const C

/-- Single-iteration gradient-step update of the intercept matrix `A₀`:
`A₀^{t+1} = A₀^t - η • ∑ i, (c(s_i) μ_iᵀ - β_i z_iᵀ)`. -/
def algVanillaStepA0 {n p K N : ℕ} (η : ℝ)
    (c : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin n))
    (sData : Fin N → EuclideanSpace ℝ (Fin K)) (beta : Fin N → EuclideanSpace ℝ (Fin n))
    (z mu : Fin N → EuclideanSpace ℝ (Fin p)) (A0 : Matrix (Fin n) (Fin p) ℝ) :
    Matrix (Fin n) (Fin p) ℝ :=
  A0 - η • ∑ i : Fin N, predMatrixGrad 1 (c (sData i)) (beta i) (z i) (mu i)

@[simp, grind =] lemma algVanillaStepA0_eq {n p K N : ℕ} (η : ℝ)
    (c : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin n))
    (sData : Fin N → EuclideanSpace ℝ (Fin K)) (beta : Fin N → EuclideanSpace ℝ (Fin n))
    (z mu : Fin N → EuclideanSpace ℝ (Fin p)) (A0 : Matrix (Fin n) (Fin p) ℝ) :
    algVanillaStepA0 η c sData beta z mu A0 =
      A0 - η • ∑ i : Fin N, predMatrixGrad 1 (c (sData i)) (beta i) (z i) (mu i) := rfl

/-- Single-iteration gradient-step update of the signal-weighted matrices `(A_k)_{k=1}^K`:
`A_k^{t+1} = A_k^t - η • ∑ i, s_{i,k} (c(s_i) μ_iᵀ - β_i z_iᵀ)`. -/
def algVanillaStepA1 {n p K N : ℕ} (η : ℝ)
    (c : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin n))
    (sData : Fin N → EuclideanSpace ℝ (Fin K)) (beta : Fin N → EuclideanSpace ℝ (Fin n))
    (z mu : Fin N → EuclideanSpace ℝ (Fin p))
    (A1 : Fin K → Matrix (Fin n) (Fin p) ℝ) : Fin K → Matrix (Fin n) (Fin p) ℝ :=
  fun k ↦ A1 k - η • ∑ i : Fin N,
    predMatrixGrad ((sData i).ofLp k) (c (sData i)) (beta i) (z i) (mu i)

lemma algVanillaStepA1_def {n p K N : ℕ} (η : ℝ)
    (c : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin n))
    (sData : Fin N → EuclideanSpace ℝ (Fin K)) (beta : Fin N → EuclideanSpace ℝ (Fin n))
    (z mu : Fin N → EuclideanSpace ℝ (Fin p)) (A1 : Fin K → Matrix (Fin n) (Fin p) ℝ) :
    algVanillaStepA1 η c sData beta z mu A1 = fun k ↦ A1 k - η • ∑ i : Fin N,
      predMatrixGrad ((sData i).ofLp k) (c (sData i)) (beta i) (z i) (mu i) := rfl

@[simp, grind =] lemma algVanillaStepA1_apply {n p K N : ℕ} (η : ℝ)
    (c : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin n))
    (sData : Fin N → EuclideanSpace ℝ (Fin K)) (beta : Fin N → EuclideanSpace ℝ (Fin n))
    (z mu : Fin N → EuclideanSpace ℝ (Fin p)) (A1 : Fin K → Matrix (Fin n) (Fin p) ℝ) (k : Fin K) :
    algVanillaStepA1 η c sData beta z mu A1 k = A1 k - η • ∑ i : Fin N,
      predMatrixGrad ((sData i).ofLp k) (c (sData i)) (beta i) (z i) (mu i) := rfl

/-- Fréchet derivative with respect to `A₀` of `(1 : ℝ) • ∑ i, predLagrangian ...`. -/
theorem hasFDerivAt_sum_predLagrangian_A0 {n l p K N : ℕ} (H : Matrix (Fin l) (Fin p) ℝ)
    (h : EuclideanSpace ℝ (Fin l)) (c : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin n))
    (xData : Fin N → EuclideanSpace ℝ (Fin n)) (sData : Fin N → EuclideanSpace ℝ (Fin K))
    (A0 : Matrix (Fin n) (Fin p) ℝ) (A1 : Fin K → Matrix (Fin n) (Fin p) ℝ)
    (b0 : EuclideanSpace ℝ (Fin n)) (b1 : Fin K → EuclideanSpace ℝ (Fin n))
    (γ : Fin N → EuclideanSpace ℝ (Fin n)) (z : Fin N → EuclideanSpace ℝ (Fin p))
    (lam : Fin N → EuclideanSpace ℝ (Fin l)) (beta : Fin N → EuclideanSpace ℝ (Fin n))
    (mu : Fin N → EuclideanSpace ℝ (Fin p)) (nu : Fin N → ℝ) :
    HasFDerivAt (fun M ↦ (1 : ℝ) • ∑ i : Fin N,
        predLagrangian H h (c (sData i)) (xData i) (sData i) M A1 b0 b1
          (γ i) (z i) (lam i) (beta i) (mu i) (nu i))
      (∑ i : Fin N, Matrix.frobeniusReInnerCLM
        (predMatrixGrad 1 (c (sData i)) (beta i) (z i) (mu i))) A0 := by
  rw [show (fun M ↦ (1 : ℝ) • ∑ i : Fin N, predLagrangian H h (c (sData i)) (xData i) (sData i)
        M A1 b0 b1 (γ i) (z i) (lam i) (beta i) (mu i) (nu i)) =
      ∑ i : Fin N, fun M ↦ predLagrangian H h (c (sData i)) (xData i) (sData i) M A1 b0 b1
        (γ i) (z i) (lam i) (beta i) (mu i) (nu i) by ext M; simp]
  exact HasFDerivAt.sum fun i (_ : i ∈ (Finset.univ : Finset (Fin N))) ↦
    hasFDerivAt_predLagrangian_A0 H h (c (sData i)) (xData i) (sData i) A0 A1 b0 b1
      (γ i) (z i) (lam i) (beta i) (mu i) (nu i)

/-- Fréchet derivative with respect to `A₁ k₀` of `(1 : ℝ) • ∑ i, predLagrangian ...`. -/
theorem hasFDerivAt_sum_predLagrangian_A1 {n l p K N : ℕ} (H : Matrix (Fin l) (Fin p) ℝ)
    (h : EuclideanSpace ℝ (Fin l)) (c : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin n))
    (xData : Fin N → EuclideanSpace ℝ (Fin n)) (sData : Fin N → EuclideanSpace ℝ (Fin K))
    (A0 : Matrix (Fin n) (Fin p) ℝ) (A1 : Fin K → Matrix (Fin n) (Fin p) ℝ) (k₀ : Fin K)
    (b0 : EuclideanSpace ℝ (Fin n)) (b1 : Fin K → EuclideanSpace ℝ (Fin n))
    (γ : Fin N → EuclideanSpace ℝ (Fin n)) (z : Fin N → EuclideanSpace ℝ (Fin p))
    (lam : Fin N → EuclideanSpace ℝ (Fin l)) (beta : Fin N → EuclideanSpace ℝ (Fin n))
    (mu : Fin N → EuclideanSpace ℝ (Fin p)) (nu : Fin N → ℝ) :
    HasFDerivAt (fun M ↦ (1 : ℝ) • ∑ i : Fin N,
        predLagrangian H h (c (sData i)) (xData i) (sData i) A0 (Function.update A1 k₀ M) b0 b1
          (γ i) (z i) (lam i) (beta i) (mu i) (nu i))
      (∑ i : Fin N, Matrix.frobeniusReInnerCLM
        (predMatrixGrad ((sData i).ofLp k₀) (c (sData i)) (beta i) (z i) (mu i))) (A1 k₀) := by
  rw [show (fun M ↦ (1 : ℝ) • ∑ i : Fin N, predLagrangian H h (c (sData i)) (xData i) (sData i)
        A0 (Function.update A1 k₀ M) b0 b1 (γ i) (z i) (lam i) (beta i) (mu i) (nu i)) =
      ∑ i : Fin N, fun M ↦ predLagrangian H h (c (sData i)) (xData i) (sData i) A0
        (Function.update A1 k₀ M) b0 b1 (γ i) (z i) (lam i) (beta i) (mu i) (nu i) by ext M; simp]
  exact HasFDerivAt.sum fun i (_ : i ∈ (Finset.univ : Finset (Fin N))) ↦
    hasFDerivAt_predLagrangian_A1 H h (c (sData i)) (xData i) (sData i) A0 A1 k₀ b0 b1
      (γ i) (z i) (lam i) (beta i) (mu i) (nu i)

end GradientFormula

/-! ### 2. Smoothed Predictability and Suboptimality Programs -/

section SmoothedPrograms

/-- Per-sample feasibility of the smoothed predictability program with affine-image slack `γs1`
and dual-stationarity slack `γs2`. -/
def SmoothedPredSampleFeasible {n l p : ℕ} (H : Matrix (Fin l) (Fin p) ℝ)
    (h : EuclideanSpace ℝ (Fin l)) (Kcone : ProperCone ℝ (EuclideanSpace ℝ (Fin l)))
    (c x : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin n) (Fin p) ℝ)
    (b γ γs1 : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin p))
    (lam : EuclideanSpace ℝ (Fin l)) (γs2 : EuclideanSpace ℝ (Fin p)) : Prop :=
  z ∈ conicPrimitiveSet H h Kcone ∧
    lam ∈ ProperCone.innerDual (Kcone : Set (EuclideanSpace ℝ (Fin l))) ∧
    x + γ = matMulCLM A z + b + γs1 ∧
    inner ℝ c (x + γ - b) - inner ℝ lam h ≤ 0 ∧
    matMulCLM Aᵀ c - matMulCLM Hᵀ lam + γs2 = 0

@[simp, grind =] lemma smoothedPredSampleFeasible_iff {n l p : ℕ}
    {H : Matrix (Fin l) (Fin p) ℝ} {h : EuclideanSpace ℝ (Fin l)}
    {Kcone : ProperCone ℝ (EuclideanSpace ℝ (Fin l))}
    {c x : EuclideanSpace ℝ (Fin n)} {A : Matrix (Fin n) (Fin p) ℝ}
    {b γ γs1 : EuclideanSpace ℝ (Fin n)} {z : EuclideanSpace ℝ (Fin p)}
    {lam : EuclideanSpace ℝ (Fin l)} {γs2 : EuclideanSpace ℝ (Fin p)} :
    SmoothedPredSampleFeasible H h Kcone c x A b γ γs1 z lam γs2 ↔
      z ∈ conicPrimitiveSet H h Kcone ∧
        lam ∈ ProperCone.innerDual (Kcone : Set (EuclideanSpace ℝ (Fin l))) ∧
        x + γ = matMulCLM A z + b + γs1 ∧
        inner ℝ c (x + γ - b) - inner ℝ lam h ≤ 0 ∧
        matMulCLM Aᵀ c - matMulCLM Hᵀ lam + γs2 = 0 := .rfl

/-- Optimal value of the smoothed predictability program with penalty weights `(ε₁, ε₂)`. -/
noncomputable def smoothedPredOptVal {n l p K N : ℕ} (H : Matrix (Fin l) (Fin p) ℝ)
    (h : EuclideanSpace ℝ (Fin l)) (Kcone : ProperCone ℝ (EuclideanSpace ℝ (Fin l)))
    (c : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin n))
    (xData : Fin N → EuclideanSpace ℝ (Fin n)) (sData : Fin N → EuclideanSpace ℝ (Fin K))
    (eps1 eps2 : ℝ) : EReal :=
  sInf {v : EReal | ∃ (A0 : Matrix (Fin n) (Fin p) ℝ) (A1 : Fin K → Matrix (Fin n) (Fin p) ℝ)
    (b0 : EuclideanSpace ℝ (Fin n)) (b1 : Fin K → EuclideanSpace ℝ (Fin n))
    (γ γs1 : Fin N → EuclideanSpace ℝ (Fin n)) (z : Fin N → EuclideanSpace ℝ (Fin p))
    (lam : Fin N → EuclideanSpace ℝ (Fin l)) (γs2 : Fin N → EuclideanSpace ℝ (Fin p)),
      (∀ i, SmoothedPredSampleFeasible H h Kcone (c (sData i)) (xData i)
        (affineMatrixParam A0 A1 (sData i)) (affineVecParam b0 b1 (sData i))
        (γ i) (γs1 i) (z i) (lam i) (γs2 i)) ∧
      v = ((N : ℝ)⁻¹ : EReal) * ∑ i : Fin N, (‖γ i‖ : EReal) +
        (eps1 : EReal) * ∑ i : Fin N, (‖γs1 i‖ : EReal) +
        (eps2 : EReal) * ∑ i : Fin N, (‖γs2 i‖ : EReal)}

/-- Empirical smoothed predictability objective at parameters `(A0, A1, b0, b1)` and fixed penalty
weights `(eps1, eps2)`, infimizing in `EReal` over per-sample primal-dual and slack variables
`(γ, γs1, z, lam, γs2)` satisfying `SmoothedPredSampleFeasible`. -/
noncomputable def smoothedPredEmpiricalObj {n l p K N : ℕ} (H : Matrix (Fin l) (Fin p) ℝ)
    (h : EuclideanSpace ℝ (Fin l)) (Kcone : ProperCone ℝ (EuclideanSpace ℝ (Fin l)))
    (c : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin n))
    (xData : Fin N → EuclideanSpace ℝ (Fin n)) (sData : Fin N → EuclideanSpace ℝ (Fin K))
    (eps1 eps2 : ℝ) (A0 : Matrix (Fin n) (Fin p) ℝ) (A1 : Fin K → Matrix (Fin n) (Fin p) ℝ)
    (b0 : EuclideanSpace ℝ (Fin n)) (b1 : Fin K → EuclideanSpace ℝ (Fin n)) : EReal :=
  sInf {v : EReal | ∃ (γ γs1 : Fin N → EuclideanSpace ℝ (Fin n))
    (z : Fin N → EuclideanSpace ℝ (Fin p)) (lam : Fin N → EuclideanSpace ℝ (Fin l))
    (γs2 : Fin N → EuclideanSpace ℝ (Fin p)),
      (∀ i, SmoothedPredSampleFeasible H h Kcone (c (sData i)) (xData i)
        (affineMatrixParam A0 A1 (sData i)) (affineVecParam b0 b1 (sData i))
        (γ i) (γs1 i) (z i) (lam i) (γs2 i)) ∧
      v = ((N : ℝ)⁻¹ : EReal) * ∑ i : Fin N, (‖γ i‖ : EReal) +
        (eps1 : EReal) * ∑ i : Fin N, (‖γs1 i‖ : EReal) +
        (eps2 : EReal) * ∑ i : Fin N, (‖γs2 i‖ : EReal)}

/-- Every parameter choice `(A0, A1, b0, b1)` upper-bounds `smoothedPredOptVal` via
`smoothedPredEmpiricalObj`. -/
theorem smoothedPredOptVal_le_smoothedPredEmpiricalObj {n l p K N : ℕ}
    (H : Matrix (Fin l) (Fin p) ℝ) (h : EuclideanSpace ℝ (Fin l))
    (Kcone : ProperCone ℝ (EuclideanSpace ℝ (Fin l)))
    (c : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin n))
    (xData : Fin N → EuclideanSpace ℝ (Fin n)) (sData : Fin N → EuclideanSpace ℝ (Fin K))
    (eps1 eps2 : ℝ) (A0 : Matrix (Fin n) (Fin p) ℝ) (A1 : Fin K → Matrix (Fin n) (Fin p) ℝ)
    (b0 : EuclideanSpace ℝ (Fin n)) (b1 : Fin K → EuclideanSpace ℝ (Fin n)) :
    smoothedPredOptVal H h Kcone c xData sData eps1 eps2 ≤
      smoothedPredEmpiricalObj H h Kcone c xData sData eps1 eps2 A0 A1 b0 b1 :=
  le_sInf fun _ ⟨γ, γs1, z, lam, γs2, hfeas, hv⟩ ↦
    sInf_le ⟨A0, A1, b0, b1, γ, γs1, z, lam, γs2, hfeas, hv⟩

/-- Per-sample feasibility of the smoothed suboptimality program (`γf, γo ∈ ℝ₊`, `x + γ = A z + b`,
`‖γ‖ ≤ γf`, `H z - h ∈ K`, `λ ∈ K*`, `⟪c, x - b⟫ - ⟪λ, h⟫ ≤ γo`, `Aᵀ c - Hᵀ λ + γs1 = 0`). -/
def SmoothedSuboptSampleFeasible {n l p : ℕ} (H : Matrix (Fin l) (Fin p) ℝ)
    (h : EuclideanSpace ℝ (Fin l)) (Kcone : ProperCone ℝ (EuclideanSpace ℝ (Fin l)))
    (c x : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin n) (Fin p) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (γf γo : ℝ) (γ : EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin p)) (lam : EuclideanSpace ℝ (Fin l))
    (γs1 : EuclideanSpace ℝ (Fin p)) : Prop :=
  0 ≤ γf ∧ 0 ≤ γo ∧ x + γ = matMulCLM A z + b ∧ ‖γ‖ ≤ γf ∧
    z ∈ conicPrimitiveSet H h Kcone ∧
    lam ∈ ProperCone.innerDual (Kcone : Set (EuclideanSpace ℝ (Fin l))) ∧
    inner ℝ c (x - b) - inner ℝ lam h ≤ γo ∧
    matMulCLM Aᵀ c - matMulCLM Hᵀ lam + γs1 = 0

@[simp, grind =] lemma smoothedSuboptSampleFeasible_iff {n l p : ℕ}
    {H : Matrix (Fin l) (Fin p) ℝ} {h : EuclideanSpace ℝ (Fin l)}
    {Kcone : ProperCone ℝ (EuclideanSpace ℝ (Fin l))}
    {c x : EuclideanSpace ℝ (Fin n)} {A : Matrix (Fin n) (Fin p) ℝ}
    {b : EuclideanSpace ℝ (Fin n)} {γf γo : ℝ} {γ : EuclideanSpace ℝ (Fin n)}
    {z : EuclideanSpace ℝ (Fin p)} {lam : EuclideanSpace ℝ (Fin l)}
    {γs1 : EuclideanSpace ℝ (Fin p)} :
    SmoothedSuboptSampleFeasible H h Kcone c x A b γf γo γ z lam γs1 ↔
      0 ≤ γf ∧ 0 ≤ γo ∧ x + γ = matMulCLM A z + b ∧ ‖γ‖ ≤ γf ∧
        z ∈ conicPrimitiveSet H h Kcone ∧
        lam ∈ ProperCone.innerDual (Kcone : Set (EuclideanSpace ℝ (Fin l))) ∧
        inner ℝ c (x - b) - inner ℝ lam h ≤ γo ∧
        matMulCLM Aᵀ c - matMulCLM Hᵀ lam + γs1 = 0 := .rfl

/-- Optimal value of the smoothed suboptimality program parameterized by `pairNorm : ℝ × ℝ → ℝ`
and dual-stationarity penalty weight `ε₁`. -/
noncomputable def smoothedSuboptOptValWith {n l p K N : ℕ} (pairNorm : ℝ × ℝ → ℝ)
    (H : Matrix (Fin l) (Fin p) ℝ) (h : EuclideanSpace ℝ (Fin l))
    (Kcone : ProperCone ℝ (EuclideanSpace ℝ (Fin l)))
    (c : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin n))
    (xData : Fin N → EuclideanSpace ℝ (Fin n)) (sData : Fin N → EuclideanSpace ℝ (Fin K))
    (eps1 : ℝ) : EReal :=
  sInf {v : EReal | ∃ (A0 : Matrix (Fin n) (Fin p) ℝ) (A1 : Fin K → Matrix (Fin n) (Fin p) ℝ)
    (b0 : EuclideanSpace ℝ (Fin n)) (b1 : Fin K → EuclideanSpace ℝ (Fin n))
    (γf γo : Fin N → ℝ) (γ : Fin N → EuclideanSpace ℝ (Fin n))
    (z : Fin N → EuclideanSpace ℝ (Fin p)) (lam : Fin N → EuclideanSpace ℝ (Fin l))
    (γs1 : Fin N → EuclideanSpace ℝ (Fin p)),
      (∀ i, SmoothedSuboptSampleFeasible H h Kcone (c (sData i)) (xData i)
        (affineMatrixParam A0 A1 (sData i)) (affineVecParam b0 b1 (sData i))
        (γf i) (γo i) (γ i) (z i) (lam i) (γs1 i)) ∧
      v = ((N : ℝ)⁻¹ : EReal) * ∑ i : Fin N, (pairNorm (γf i, γo i) : EReal) +
        (eps1 : EReal) * ∑ i : Fin N, (‖γs1 i‖ : EReal)}

/-- Nonnegativity of `smoothedPredOptVal` whenever `0 ≤ ε₁` and `0 ≤ ε₂`. -/
theorem smoothedPredOptVal_nonneg {n l p K N : ℕ} (H : Matrix (Fin l) (Fin p) ℝ)
    (h : EuclideanSpace ℝ (Fin l)) (Kcone : ProperCone ℝ (EuclideanSpace ℝ (Fin l)))
    (c : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin n))
    (xData : Fin N → EuclideanSpace ℝ (Fin n)) (sData : Fin N → EuclideanSpace ℝ (Fin K))
    {eps1 eps2 : ℝ} (h1 : 0 ≤ eps1) (h2 : 0 ≤ eps2) :
    0 ≤ smoothedPredOptVal H h Kcone c xData sData eps1 eps2 := by
  refine le_sInf ?_
  rintro _ ⟨_, _, _, _, γ, γs1, _, _, γs2, _, rfl⟩
  exact add_nonneg (add_nonneg
    (EReal.mul_nonneg (EReal.coe_nonneg.mpr (inv_nonneg.mpr (Nat.cast_nonneg N)))
      (Finset.sum_nonneg fun _ _ ↦ EReal.coe_nonneg.mpr (norm_nonneg _)))
    (EReal.mul_nonneg (EReal.coe_nonneg.mpr h1)
      (Finset.sum_nonneg fun _ _ ↦ EReal.coe_nonneg.mpr (norm_nonneg _))))
    (EReal.mul_nonneg (EReal.coe_nonneg.mpr h2)
      (Finset.sum_nonneg fun _ _ ↦ EReal.coe_nonneg.mpr (norm_nonneg _)))

/-- Monotonicity of `smoothedPredOptVal` in the penalty weights `(ε₁, ε₂)`. -/
theorem smoothedPredOptVal_mono_eps {n l p K N : ℕ} (H : Matrix (Fin l) (Fin p) ℝ)
    (h : EuclideanSpace ℝ (Fin l)) (Kcone : ProperCone ℝ (EuclideanSpace ℝ (Fin l)))
    (c : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin n))
    (xData : Fin N → EuclideanSpace ℝ (Fin n)) (sData : Fin N → EuclideanSpace ℝ (Fin K))
    {eps1 eps1' eps2 eps2' : ℝ} (h1 : eps1 ≤ eps1') (h2 : eps2 ≤ eps2') :
    smoothedPredOptVal H h Kcone c xData sData eps1 eps2 ≤
      smoothedPredOptVal H h Kcone c xData sData eps1' eps2' := by
  refine le_sInf ?_
  rintro _ ⟨A0, A1, b0, b1, γ, γs1, z, lam, γs2, hfeas, hv⟩
  rw [hv]
  have hs1 : (0 : EReal) ≤ ∑ i : Fin N, (‖γs1 i‖ : EReal) :=
    Finset.sum_nonneg fun _ _ ↦ EReal.coe_nonneg.mpr (norm_nonneg _)
  have hs2 : (0 : EReal) ≤ ∑ i : Fin N, (‖γs2 i‖ : EReal) :=
    Finset.sum_nonneg fun _ _ ↦ EReal.coe_nonneg.mpr (norm_nonneg _)
  have hle :
      ((N : ℝ)⁻¹ : EReal) * ∑ i : Fin N, (‖γ i‖ : EReal) +
          (eps1 : EReal) * ∑ i : Fin N, (‖γs1 i‖ : EReal) +
          (eps2 : EReal) * ∑ i : Fin N, (‖γs2 i‖ : EReal) ≤
        ((N : ℝ)⁻¹ : EReal) * ∑ i : Fin N, (‖γ i‖ : EReal) +
          (eps1' : EReal) * ∑ i : Fin N, (‖γs1 i‖ : EReal) +
          (eps2' : EReal) * ∑ i : Fin N, (‖γs2 i‖ : EReal) :=
    add_le_add
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right (EReal.coe_le_coe_iff.mpr h1) hs1))
      (mul_le_mul_of_nonneg_right (EReal.coe_le_coe_iff.mpr h2) hs2)
  refine (sInf_le ?_).trans hle
  exact ⟨A0, A1, b0, b1, γ, γs1, z, lam, γs2, hfeas, rfl⟩

/-- Relaxation bound `smoothedPredOptVal ≤ reformPredOptVal` for every `(ε₁, ε₂)`. -/
theorem smoothedPredOptVal_le_reformPredOptVal {n l p K N : ℕ} (H : Matrix (Fin l) (Fin p) ℝ)
    (h : EuclideanSpace ℝ (Fin l)) (Kcone : ProperCone ℝ (EuclideanSpace ℝ (Fin l)))
    (c : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin n))
    (xData : Fin N → EuclideanSpace ℝ (Fin n)) (sData : Fin N → EuclideanSpace ℝ (Fin K))
    (eps1 eps2 : ℝ) :
    smoothedPredOptVal H h Kcone c xData sData eps1 eps2 ≤
      reformPredOptVal c H h Kcone xData sData := by
  refine le_sInf ?_
  rintro _ ⟨A0, A1, b0, b1, γ, z, lam, hfeas, hv⟩
  rw [hv]
  have hsm : ∀ i, SmoothedPredSampleFeasible H h Kcone (c (sData i)) (xData i)
      (affineMatrixParam A0 A1 (sData i)) (affineVecParam b0 b1 (sData i))
      (γ i) 0 (z i) (lam i) 0 := fun i ↦ by
    rcases hfeas i with ⟨hz, hlam, heq, hstat, hineq⟩
    exact ⟨hz, hlam, by rw [heq, add_zero], hineq, by rw [hstat, add_zero]⟩
  have heq : ((N : ℝ)⁻¹ : EReal) * ∑ i : Fin N, (‖γ i‖ : EReal) =
      ((N : ℝ)⁻¹ : EReal) * ∑ i : Fin N, (‖γ i‖ : EReal) +
        (eps1 : EReal) * ∑ i : Fin N, (‖(0 : EuclideanSpace ℝ (Fin n))‖ : EReal) +
        (eps2 : EReal) * ∑ i : Fin N, (‖(0 : EuclideanSpace ℝ (Fin p))‖ : EReal) := by simp
  rw [heq]; refine sInf_le ?_; exact ⟨A0, A1, b0, b1, γ, 0, z, lam, 0, hsm, rfl⟩

/-- Nonnegativity of `smoothedSuboptOptValWith` for nonnegative `pairNorm` and `0 ≤ ε₁`. -/
theorem smoothedSuboptOptValWith_nonneg {n l p K N : ℕ} {pairNorm : ℝ × ℝ → ℝ}
    (hpnn : ∀ q, 0 ≤ pairNorm q) (H : Matrix (Fin l) (Fin p) ℝ)
    (h : EuclideanSpace ℝ (Fin l)) (Kcone : ProperCone ℝ (EuclideanSpace ℝ (Fin l)))
    (c : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin n))
    (xData : Fin N → EuclideanSpace ℝ (Fin n)) (sData : Fin N → EuclideanSpace ℝ (Fin K))
    {eps1 : ℝ} (h1 : 0 ≤ eps1) :
    0 ≤ smoothedSuboptOptValWith pairNorm H h Kcone c xData sData eps1 := by
  refine le_sInf fun _ ⟨_, _, _, _, γf, γo, _, _, _, γs1, _, hv⟩ ↦ hv ▸ add_nonneg
    (EReal.mul_nonneg (EReal.coe_nonneg.mpr (inv_nonneg.mpr (Nat.cast_nonneg N)))
      (Finset.sum_nonneg fun i _ ↦ EReal.coe_nonneg.mpr (hpnn (γf i, γo i))))
    (EReal.mul_nonneg (EReal.coe_nonneg.mpr h1)
      (Finset.sum_nonneg fun i _ ↦ EReal.coe_nonneg.mpr (norm_nonneg (γs1 i))))

/-- Monotonicity of `smoothedSuboptOptValWith` in the penalty weight `ε₁`. -/
theorem smoothedSuboptOptValWith_mono_eps {n l p K N : ℕ} (pairNorm : ℝ × ℝ → ℝ)
    (H : Matrix (Fin l) (Fin p) ℝ) (h : EuclideanSpace ℝ (Fin l))
    (Kcone : ProperCone ℝ (EuclideanSpace ℝ (Fin l)))
    (c : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin n))
    (xData : Fin N → EuclideanSpace ℝ (Fin n)) (sData : Fin N → EuclideanSpace ℝ (Fin K))
    {eps1 eps1' : ℝ} (h1 : eps1 ≤ eps1') :
    smoothedSuboptOptValWith pairNorm H h Kcone c xData sData eps1 ≤
      smoothedSuboptOptValWith pairNorm H h Kcone c xData sData eps1' := by
  refine le_sInf ?_
  rintro _ ⟨A0, A1, b0, b1, γf, γo, γ, z, lam, γs1, hfeas, hv⟩
  rw [hv]
  have hs1 : (0 : EReal) ≤ ∑ i : Fin N, (‖γs1 i‖ : EReal) :=
    Finset.sum_nonneg fun _ _ ↦ EReal.coe_nonneg.mpr (norm_nonneg _)
  refine (sInf_le ?_).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (EReal.coe_le_coe_iff.mpr h1) hs1))
  exact ⟨A0, A1, b0, b1, γf, γo, γ, z, lam, γs1, hfeas, rfl⟩

/-- Relaxation bound `smoothedSuboptOptValWith ≤ reformSuboptOptValWith` unconditionally for every
`pairNorm` and every `ε₁`. -/
theorem smoothedSuboptOptValWith_le_reformSuboptOptValWith {n l p K N : ℕ}
    (pairNorm : ℝ × ℝ → ℝ) (H : Matrix (Fin l) (Fin p) ℝ) (h : EuclideanSpace ℝ (Fin l))
    (Kcone : ProperCone ℝ (EuclideanSpace ℝ (Fin l)))
    (c : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin n))
    (xData : Fin N → EuclideanSpace ℝ (Fin n)) (sData : Fin N → EuclideanSpace ℝ (Fin K))
    (eps1 : ℝ) :
    smoothedSuboptOptValWith pairNorm H h Kcone c xData sData eps1 ≤
      reformSuboptOptValWith pairNorm c H h Kcone xData sData := by
  refine le_sInf ?_
  rintro _ ⟨A0, A1, b0, b1, γf, γo, γ, z, lam, hfeas, hv⟩
  rw [hv]
  have hsm : ∀ i, SmoothedSuboptSampleFeasible H h Kcone (c (sData i)) (xData i)
      (affineMatrixParam A0 A1 (sData i)) (affineVecParam b0 b1 (sData i))
      (γf i) (γo i) (γ i) (z i) (lam i) 0 := fun i ↦ by
    rcases hfeas i with ⟨hγf, hγo, heq, hnorm, hz, hlam, hstat, hineq⟩
    exact ⟨hγf, hγo, heq, hnorm, hz, hlam, hineq, by rw [hstat, add_zero]⟩
  have heq : ((N : ℝ)⁻¹ : EReal) * ∑ i : Fin N, (pairNorm (γf i, γo i) : EReal) =
      ((N : ℝ)⁻¹ : EReal) * ∑ i : Fin N, (pairNorm (γf i, γo i) : EReal) +
        (eps1 : EReal) * ∑ i : Fin N, (‖(0 : EuclideanSpace ℝ (Fin p))‖ : EReal) := by simp
  rw [heq]; refine sInf_le ?_; exact ⟨A0, A1, b0, b1, γf, γo, γ, z, lam, 0, hsm, rfl⟩

/-- Adaptive penalty update rule for `(ε₁, ε₂)`: doubles `(ε₁, ε₂)` whenever both squared
slack-norm changes `deltaSq1` and `deltaSq2` are strictly less than `0.01 / 10 ^ (log₂ ε₁ + 1)`. -/
noncomputable def algSmoothPenaltyStep (eps1 eps2 deltaSq1 deltaSq2 : ℝ) : ℝ × ℝ := by
  classical
  exact if deltaSq1 < 0.01 / (10 : ℝ) ^ (Real.logb 2 eps1 + 1) ∧
      deltaSq2 < 0.01 / (10 : ℝ) ^ (Real.logb 2 eps1 + 1) then
    (2 * eps1, 2 * eps2)
  else (eps1, eps2)

lemma algSmoothPenaltyStep_def (eps1 eps2 deltaSq1 deltaSq2 : ℝ) :
    algSmoothPenaltyStep eps1 eps2 deltaSq1 deltaSq2 =
      if deltaSq1 < 0.01 / (10 : ℝ) ^ (Real.logb 2 eps1 + 1) ∧
          deltaSq2 < 0.01 / (10 : ℝ) ^ (Real.logb 2 eps1 + 1) then
        (2 * eps1, 2 * eps2)
      else (eps1, eps2) := rfl

/-- Nondecreasing penalty property of `algSmoothPenaltyStep` for `0 ≤ ε₁, ε₂`. -/
theorem algSmoothPenaltyStep_le {eps1 eps2 : ℝ} (h1 : 0 ≤ eps1) (h2 : 0 ≤ eps2)
    (deltaSq1 deltaSq2 : ℝ) :
    eps1 ≤ (algSmoothPenaltyStep eps1 eps2 deltaSq1 deltaSq2).1 ∧
      eps2 ≤ (algSmoothPenaltyStep eps1 eps2 deltaSq1 deltaSq2).2 := by
  rw [algSmoothPenaltyStep_def]
  split_ifs <;> exact ⟨by linarith, by linarith⟩

end SmoothedPrograms

end Papers.arxiv_2505_15025
