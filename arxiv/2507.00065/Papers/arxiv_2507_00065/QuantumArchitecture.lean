module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James C. Hateley, "Segmentation-Based
   Regression for Quantum Neural Networks", arXiv:2507.00065 (v1),
   https://arxiv.org/abs/2507.00065. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Log
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.SubGaussian
public import Papers.arxiv_2507_00065.DigitLattice

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Quantum Architecture, Noise MSE, Majority Voting, Hybrid Loop, and Entropy Policy

Formalizes Section 5 of *Segmentation-Based Regression for Quantum Neural Networks* (James C.
Hateley, `arXiv:2507.00065v1`) under standard Lean axioms on canonical `Mathlib`/`PaperLib`
carriers (`5.tex:4-42, 46-120, 122-127, 139-168, 195-304`, Fig. 6).

Includes Shannon-entropy upper-bound and uniform-maximizer characterizations
(`digitDistribution_shannonEntropy_le_log`, `digitDistribution_shannonEntropy_eq_log_iff`)
for the entropy-aware refinement policy.
-/

public section
namespace Papers.arxiv_2507_00065
open ProbabilityTheory InformationTheory MeasureTheory
open scoped InnerProductSpace

/-! ### 1. VQC Register Encoding, Qubit Width, and Born-Rule Projectors -/

/-- Minimum number of qubits `⌈log₂ b⌉` per register to encode `b` digit values. -/
def registerQubitWidth (b : ℕ) : ℕ := Nat.clog 2 b
theorem registerQubitWidth_def (b : ℕ) : registerQubitWidth b = Nat.clog 2 b := by rfl
theorem card_qubitSpace_ge (b : ℕ) : b ≤ Fintype.card (Fin (registerQubitWidth b) → Bool) := by
  rw [registerQubitWidth_def, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  exact Nat.le_pow_clog Nat.one_lt_two b

section BornRule
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Born-rule measurement probability `‖U.starProjection ψ‖²` for subspace `U`. -/
noncomputable def bornSubspaceProb (U : Submodule ℂ H) [U.HasOrthogonalProjection] (ψ : H) : ℝ :=
  ‖U.starProjection ψ‖ ^ 2
theorem bornSubspaceProb_def (U : Submodule ℂ H) [U.HasOrthogonalProjection] :
    bornSubspaceProb U = fun ψ ↦ ‖U.starProjection ψ‖ ^ 2 := by rfl
@[simp, grind =] theorem bornSubspaceProb_apply (U : Submodule ℂ H) [U.HasOrthogonalProjection]
    (ψ : H) : bornSubspaceProb U ψ = ‖U.starProjection ψ‖ ^ 2 := by rfl
theorem bornSubspaceProb_nonneg (U : Submodule ℂ H) [U.HasOrthogonalProjection] (ψ : H) :
    0 ≤ bornSubspaceProb U ψ := sq_nonneg _

private theorem norm_sum_sq_of_pairwise_orthogonal (v : ℕ → H) (s : Finset ℕ)
    (h_orth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪v i, v j⟫_ℂ = 0) :
    ‖∑ j ∈ s, v j‖ ^ 2 = ∑ j ∈ s, ‖v j‖ ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h0 : ⟪v a, ∑ j ∈ s, v j⟫_ℂ = 0 := by
      rw [inner_sum]; exact Finset.sum_eq_zero fun j hj ↦ h_orth a (Finset.mem_insert_self a s)
        j (Finset.mem_insert_of_mem hj) fun h ↦ ha (h ▸ hj)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, sq,
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h0, ← sq, ← sq,
      ih fun i hi j hj ↦ h_orth i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)]

/-- Complete mutually orthogonal subspaces decompose a normalized state with probabilities `1`. -/
theorem sum_bornSubspaceProb_eq_one (b : ℕ) (U : ℕ → Submodule ℂ H)
    [∀ j, (U j).HasOrthogonalProjection] (ψ : H) (hψ : QuantumInformation.IsNormalizedState ψ)
    (h_orth : ∀ i ∈ Finset.range b, ∀ j ∈ Finset.range b, i ≠ j → U i ≤ (U j)ᗮ)
    (h_complete : ∑ j ∈ Finset.range b, (U j).starProjection ψ = ψ) :
    ∑ j ∈ Finset.range b, bornSubspaceProb (U j) ψ = 1 := by
  have hp : ∀ i ∈ Finset.range b, ∀ j ∈ Finset.range b, i ≠ j →
      ⟪(U i).starProjection ψ, (U j).starProjection ψ⟫_ℂ = 0 := fun i hi j hj hij ↦
    (Submodule.mem_orthogonal' (U j) _).mp (h_orth i hi j hj hij
      ((U i).starProjection_apply_mem ψ)) _ ((U j).starProjection_apply_mem ψ)
  simp_rw [bornSubspaceProb_apply]; rw [← norm_sum_sq_of_pairwise_orthogonal _ _ hp, h_complete,
    (QuantumInformation.isNormalizedState_iff ψ).mp hψ, one_pow]
end BornRule

/-- One-dimensional computational-basis subspace `ℂ ∙ |x⟩` inside `QubitSpace q`. -/
noncomputable def computationalBasisSubspace (q : ℕ) (x : Fin q → Bool) :
    Submodule ℂ (QuantumInformation.QubitSpace q) := ℂ ∙ QuantumInformation.ket x
theorem computationalBasisSubspace_def (q : ℕ) (x : Fin q → Bool) :
    computationalBasisSubspace q x = ℂ ∙ QuantumInformation.ket x := by rfl
theorem computationalBasisSubspace_le_orthogonal {q : ℕ} {x y : Fin q → Bool} (hxy : x ≠ y) :
    computationalBasisSubspace q x ≤ (computationalBasisSubspace q y)ᗮ := by
  simp [computationalBasisSubspace_def, Submodule.span_singleton_le_iff_mem,
    Submodule.mem_orthogonal_singleton_iff_inner_left, QuantumInformation.inner_ket_left,
    QuantumInformation.ket_apply, hxy]
@[grind =] theorem bornSubspaceProb_computationalBasisSubspace (q : ℕ) (x : Fin q → Bool)
    (ψ : QuantumInformation.QubitSpace q) :
    bornSubspaceProb (computationalBasisSubspace q x) ψ = ‖ψ.ofLp x‖ ^ 2 := by
  have hk : ‖QuantumInformation.ket x‖ = 1 :=
    QuantumInformation.ket_def x ▸ by rw [PiLp.norm_single, norm_one]
  rw [bornSubspaceProb_apply, computationalBasisSubspace_def,
    Submodule.starProjection_unit_singleton ℂ hk ψ, QuantumInformation.inner_ket_left, norm_smul,
    hk, mul_one]

/-! ### 2. Correlated and Adaptive Digitwise Noise MSE via `ProbabilityTheory.covariance` -/

private theorem zpow_mul_self_eq_two_mul (x : ℝ) (i : ℤ) : x ^ i * x ^ i = x ^ (2 * i) := by
  rcases eq_or_ne x 0 with rfl | hx
  · rcases eq_or_ne i 0 with rfl | hi <;> [simp; simp [zero_zpow, hi]]
  · rw [← zpow_add₀ hx, ← two_mul]

private theorem integral_sq_sum_eq_diag_add_offDiag {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (s : Finset ℤ) (δ : ℤ → Ω → ℝ) (w : ℤ → ℝ)
    (hp : ∀ i ∈ s, ∀ j ∈ s, Integrable (fun ω ↦ δ i ω * δ j ω) μ) :
    (∫ ω, (∑ i ∈ s, δ i ω * w i) ^ 2 ∂μ) = (∑ i ∈ s, (∫ ω, (δ i ω) ^ 2 ∂μ) * (w i * w i)) +
      ∑ i ∈ s, ∑ j ∈ s.erase i, (∫ ω, δ i ω * δ j ω ∂μ) * (w i * w j) := by
  have h_pt : (fun ω ↦ (∑ i ∈ s, δ i ω * w i) ^ 2) =
      fun ω ↦ ∑ i ∈ s, ∑ j ∈ s, (δ i ω * δ j ω) * (w i * w j) := by
    ext ω; simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h_pt, integral_finsetSum s fun i hi ↦ integrable_finsetSum s fun j hj ↦
    (hp i hi j hj).mul_const _, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [integral_finsetSum s fun j hj ↦ (hp i hi j hj).mul_const _]; simp_rw [integral_mul_const]
  rw [← Finset.add_sum_erase s (fun j ↦ (∫ ω, δ i ω * δ j ω ∂μ) * (w i * w j)) hi]; simp_rw [← sq]

section NoiseMSE
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
  (n m : ℕ) (δ : ℤ → Ω → ℝ) (hδ : ∀ i ∈ digitIndices n m, MemLp (δ i) 2 μ)
include hδ

/-- Unconditional second-moment decomposition of mixed-base expected squared error. -/
theorem expected_sq_error_mixed_general (bk : ℤ → ℕ) :
    (∫ ω, (∑ i ∈ digitIndices n m, δ i ω * (bk i : ℝ) ^ i) ^ 2 ∂μ) =
      (∑ i ∈ digitIndices n m, (∫ ω, (δ i ω) ^ 2 ∂μ) * (bk i : ℝ) ^ (2 * i)) +
        ∑ i ∈ digitIndices n m, ∑ j ∈ (digitIndices n m).erase i,
          (cov[δ i, δ j; μ] + (∫ ω, δ i ω ∂μ) * (∫ ω, δ j ω ∂μ)) *
            ((bk i : ℝ) ^ i * (bk j : ℝ) ^ j) := by
  rw [integral_sq_sum_eq_diag_add_offDiag μ (digitIndices n m) δ (fun i ↦ (bk i : ℝ) ^ i)
    fun i hi j hj ↦ (hδ i hi).integrable_mul (hδ j hj)]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ by rw [zpow_mul_self_eq_two_mul])
    (Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_)
  rw [show (∫ ω, δ i ω * δ j ω ∂μ) = cov[δ i, δ j; μ] + (∫ ω, δ i ω ∂μ) * ∫ ω, δ j ω ∂μ by
    linarith [covariance_eq_sub (hδ i hi) (hδ j (Finset.mem_of_mem_erase hj)),
      show μ[δ i * δ j] = ∫ ω, δ i ω * δ j ω ∂μ from rfl]]

section ZeroMean
variable (h0 : ∀ i ∈ digitIndices n m, ∫ ω, δ i ω ∂μ = 0)
include h0

/-- Mixed-base expected squared error under zero-mean correlated digit noise. -/
theorem expected_sq_error_mixed_zero_mean (bk : ℤ → ℕ) :
    (∫ ω, (∑ i ∈ digitIndices n m, δ i ω * (bk i : ℝ) ^ i) ^ 2 ∂μ) =
      (∑ i ∈ digitIndices n m, (∫ ω, (δ i ω) ^ 2 ∂μ) * (bk i : ℝ) ^ (2 * i)) +
        ∑ i ∈ digitIndices n m, ∑ j ∈ (digitIndices n m).erase i,
          cov[δ i, δ j; μ] * ((bk i : ℝ) ^ i * (bk j : ℝ) ^ j) := by
  rw [expected_sq_error_mixed_general μ n m δ hδ bk]; congr 1
  exact Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ by
    rw [h0 i hi, h0 j (Finset.mem_of_mem_erase hj), mul_zero, add_zero]

/-- Uniform-base expected squared error under zero-mean correlated digit noise. -/
theorem expected_sq_error_uniform_zero_mean {b : ℕ} (hb : 1 ≤ b) :
    (∫ ω, (∑ i ∈ digitIndices n m, δ i ω * (b : ℝ) ^ i) ^ 2 ∂μ) =
      (∑ i ∈ digitIndices n m, (∫ ω, (δ i ω) ^ 2 ∂μ) * (b : ℝ) ^ (2 * i)) +
        ∑ i ∈ digitIndices n m, ∑ j ∈ (digitIndices n m).erase i,
          cov[δ i, δ j; μ] * (b : ℝ) ^ (i + j) := by
  rw [expected_sq_error_mixed_zero_mean μ n m δ hδ h0 (fun _ ↦ b)]
  simp_rw [← zpow_add₀ (by positivity : (b : ℝ) ≠ 0)]

/-- Mixed-base MSE upper bound under bounded second moments and covariances. -/
theorem expected_sq_error_mixed_le_of_bounds (bk : ℤ → ℕ) {σ_sq ρ : ℝ}
    (hσ : ∀ i ∈ digitIndices n m, (∫ ω, (δ i ω) ^ 2 ∂μ) ≤ σ_sq)
    (hρ : ∀ i ∈ digitIndices n m, ∀ j ∈ (digitIndices n m).erase i, |cov[δ i, δ j; μ]| ≤ ρ) :
    (∫ ω, (∑ i ∈ digitIndices n m, δ i ω * (bk i : ℝ) ^ i) ^ 2 ∂μ) ≤
      σ_sq * (∑ i ∈ digitIndices n m, (bk i : ℝ) ^ (2 * i)) +
        ρ * ∑ i ∈ digitIndices n m, ∑ j ∈ (digitIndices n m).erase i,
          (bk i : ℝ) ^ i * (bk j : ℝ) ^ j := by
  rw [expected_sq_error_mixed_zero_mean μ n m δ hδ h0 bk, Finset.mul_sum, Finset.mul_sum]
  refine add_le_add (Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_right (hσ i hi)
    (by positivity)) (Finset.sum_le_sum fun i hi ↦ ?_)
  rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j hj ↦
    mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hρ i hi j hj)) (by positivity)

/-- Uniform-base MSE upper bound under bounded second moments and covariances. -/
theorem expected_sq_error_uniform_le_of_bounds {b : ℕ} (hb : 1 ≤ b) {σ_sq ρ : ℝ}
    (hσ : ∀ i ∈ digitIndices n m, (∫ ω, (δ i ω) ^ 2 ∂μ) ≤ σ_sq)
    (hρ : ∀ i ∈ digitIndices n m, ∀ j ∈ (digitIndices n m).erase i, |cov[δ i, δ j; μ]| ≤ ρ) :
    (∫ ω, (∑ i ∈ digitIndices n m, δ i ω * (b : ℝ) ^ i) ^ 2 ∂μ) ≤
      σ_sq * (∑ i ∈ digitIndices n m, (b : ℝ) ^ (2 * i)) +
        ρ * ∑ i ∈ digitIndices n m, ∑ j ∈ (digitIndices n m).erase i, (b : ℝ) ^ (i + j) := by
  refine (expected_sq_error_mixed_le_of_bounds μ n m δ hδ h0 (fun _ ↦ b) hσ hρ).trans_eq ?_
  simp_rw [← zpow_add₀ (by positivity : (b : ℝ) ≠ 0)]

/-- Adaptive mixed-base MSE bound for uncorrelated zero-mean noise. -/
theorem expected_sq_error_adaptive_uncorrelated_le (bk : ℤ → ℕ) (ε : ℤ → ℝ)
    (hu : ∀ i ∈ digitIndices n m, ∀ j ∈ (digitIndices n m).erase i, cov[δ i, δ j; μ] = 0)
    (hε : ∀ i ∈ digitIndices n m, (∫ ω, (δ i ω) ^ 2 ∂μ) ≤ ε i) :
    (∫ ω, (∑ i ∈ digitIndices n m, δ i ω * (bk i : ℝ) ^ i) ^ 2 ∂μ) ≤
      ∑ i ∈ digitIndices n m, ε i * (bk i : ℝ) ^ (2 * i) := by
  rw [expected_sq_error_mixed_zero_mean μ n m δ hδ h0 bk, Finset.sum_eq_zero fun i hi ↦
    Finset.sum_eq_zero fun j hj ↦ by rw [hu i hi j hj, zero_mul], add_zero]
  exact Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_right (hε i hi) (by positivity)

/-- Uniform-base uncorrelated MSE bound when `E[δ_i²] ≤ ε_max`. -/
theorem expected_sq_error_uniform_uncorrelated_le (b : ℕ) (ε_max : ℝ)
    (hu : ∀ i ∈ digitIndices n m, ∀ j ∈ (digitIndices n m).erase i, cov[δ i, δ j; μ] = 0)
    (hε : ∀ i ∈ digitIndices n m, (∫ ω, (δ i ω) ^ 2 ∂μ) ≤ ε_max) :
    (∫ ω, (∑ i ∈ digitIndices n m, δ i ω * (b : ℝ) ^ i) ^ 2 ∂μ) ≤
      ε_max * ∑ i ∈ digitIndices n m, (b : ℝ) ^ (2 * i) := by
  rw [Finset.mul_sum]; exact expected_sq_error_adaptive_uncorrelated_le μ n m δ hδ h0 _ _ hu hε
end ZeroMean
end NoiseMSE

/-- Zero-mean noise necessity witness: for `b = 2, n = 1, m = 0` and `δ_0 = δ_1 = 1`, `9 ≠ 5`. -/
theorem biased_digit_noise_covariance_counterexample :
    let μ : Measure Unit := Measure.dirac ()
    let δ : ℤ → Unit → ℝ := fun _ _ ↦ 1
    let lhs := ∫ ω, (∑ i ∈ digitIndices 1 0, δ i ω * (2 : ℝ) ^ i) ^ 2 ∂μ
    let rhs := (∑ i ∈ digitIndices 1 0, (∫ ω, (δ i ω) ^ 2 ∂μ) * (2 : ℝ) ^ (2 * i)) +
      ∑ i ∈ digitIndices 1 0, ∑ j ∈ (digitIndices 1 0).erase i,
        cov[δ i, δ j; μ] * (2 : ℝ) ^ (i + j)
    lhs = 9 ∧ rhs = 5 ∧ lhs ≠ rhs := by
  dsimp only; rw [show digitIndices 1 0 = {0, 1} by ext i; simp [mem_digitIndices]; omega]
  simp only [covariance_const_left, integral_dirac, zero_mul, Finset.sum_const_zero, add_zero]
  norm_num

/-- Counterexample showing error-rate bounds `P(δ ≠ 0) ≤ ε` do not bound `E[δ²]`. -/
theorem adaptive_config_error_rate_counterexample :
    ∃ (p : Fin 3 → ℝ) (hp : IsProbDist p),
      let μ : Measure (Fin 3) := hp.toPMF.toMeasure
      let δ : ℤ → Fin 3 → ℝ := fun _ k ↦ if k = 0 then -2 else if k = 2 then 2 else 0
      (∀ i ∈ digitIndices 0 0, MemLp (δ i) 2 μ) ∧ (∀ i ∈ digitIndices 0 0, ∫ ω, δ i ω ∂μ = 0) ∧
      (∀ i ∈ digitIndices 0 0, μ.real {ω | δ i ω ≠ 0} = 1 / 4) ∧ (1 / 4 : ℝ) < 1 / 2 ∧
      (1 / 4 : ℝ) * ∑ i ∈ digitIndices 0 0, (3 : ℝ) ^ (2 * i) <
        ∫ ω, (∑ i ∈ digitIndices 0 0, δ i ω * (3 : ℝ) ^ i) ^ 2 ∂μ := by
  let p : Fin 3 → ℝ := fun k ↦ if k = 1 then 3 / 4 else 1 / 8
  have hp : IsProbDist p := (isProbDist_iff).mpr
    ⟨fun k ↦ by fin_cases k <;> norm_num [p], by rw [Fin.sum_univ_three]; norm_num [p]⟩
  refine ⟨p, hp, fun _ _ ↦ MemLp.of_discrete, fun _ _ ↦ ?_, fun _ _ ↦ ?_, by norm_num, ?_⟩
  · rw [PMF.integral_eq_sum]; simp only [hp.toReal_toPMF_apply, smul_eq_mul, Fin.sum_univ_three]
    norm_num [p]
  · rw [Measure.real, hp.toPMF.toMeasure_apply_fintype, ENNReal.toReal_sum fun _ _ ↦ by
      rw [Set.indicator_apply]; split_ifs <;> simp, Fin.sum_univ_three]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, apply_ite ENNReal.toReal,
      ENNReal.toReal_zero, hp.toReal_toPMF_apply]; norm_num [p]
  · rw [show digitIndices 0 0 = {0} by ext i; simp [mem_digitIndices]; omega,
      Finset.sum_singleton, PMF.integral_eq_sum]
    simp only [hp.toReal_toPMF_apply, smul_eq_mul, Fin.sum_univ_three]; norm_num [p]

/-! ### 3. Majority-Vote Hoeffding Sample Complexity -/

/-- Vote count for digit `j : Fin b` across `N` register measurements `X 0, ..., X (N - 1)`. -/
def digitVoteCount {Ω : Type*} {b : ℕ} (N : ℕ) (X : ℕ → Ω → Fin b) (j : Fin b) (ω : Ω) : ℕ :=
  ((Finset.range N).filter (fun r ↦ X r ω = j)).card
theorem digitVoteCount_def {Ω : Type*} {b : ℕ} (N : ℕ) (X : ℕ → Ω → Fin b) (j : Fin b) (ω : Ω) :
    digitVoteCount N X j ω = ((Finset.range N).filter (fun r ↦ X r ω = j)).card := by rfl

private theorem digitVoteCount_cast_eq_sum {Ω : Type*} {b : ℕ} (N : ℕ) (X : ℕ → Ω → Fin b)
    (j : Fin b) (ω : Ω) :
    (digitVoteCount N X j ω : ℝ) = ∑ r ∈ Finset.range N, if X r ω = j then (1 : ℝ) else 0 := by
  rw [digitVoteCount_def, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by split_ifs <;> simp

/-- Majority-vote digit error bound via `ProbabilityTheory.HasSubgaussianMGF`. -/
theorem majority_vote_error_le_of_hoeffding {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {b : ℕ} (hb : 2 ≤ b) (y_star : Fin b) (N : ℕ)
    (X : ℕ → Ω → Fin b) (h_meas : ∀ r, Measurable (X r)) (h_indep : iIndepFun X μ)
    {δ : ℝ} (hδ : 0 < δ) (h_margin : ∀ r < N, ∀ j : Fin b, j ≠ y_star →
      μ.real {ω | X r ω = y_star} - μ.real {ω | X r ω = j} ≥ δ) :
    μ.real {ω | ∃ j ≠ y_star, digitVoteCount N X y_star ω ≤ digitVoteCount N X j ω} ≤
      ((b : ℝ) - 1) * Real.exp (-(N : ℝ) * δ ^ 2 / 2) := by
  have h_ms (r c) : MeasurableSet {ω | X r ω = c} := h_meas r (measurableSet_singleton c)
  have h_single : ∀ j : Fin b, j ≠ y_star →
      μ.real {ω | digitVoteCount N X y_star ω ≤ digitVoteCount N X j ω} ≤
        Real.exp (-(N : ℝ) * δ ^ 2 / 2) := fun j hj ↦ by
    let W : ℕ → Ω → ℝ := fun r ω ↦
      (if X r ω = j then (1 : ℝ) else 0) - if X r ω = y_star then 1 else 0
    let Z : ℕ → Ω → ℝ := fun r ω ↦ W r ω - μ[W r]
    have hZ_subG : ∀ r < N, HasSubgaussianMGF (Z r) 1 μ := fun r _ ↦ by
      refine (show ((‖(1 : ℝ) - (-1 : ℝ)‖₊ / 2) ^ 2 : NNReal) = 1 by ext; norm_num) ▸
        hasSubgaussianMGF_of_mem_Icc (μ := μ) ((measurable_const.ite (h_ms r j)
          measurable_const).sub (measurable_const.ite (h_ms r y_star)
          measurable_const)).aemeasurable (Filter.Eventually.of_forall fun ω ↦ by
            dsimp [W]; split_ifs with h1 h2
            · exact absurd (h1.symm.trans h2) hj
            all_goals norm_num)
    let g : ℕ → Fin b → ℝ := fun r y ↦
      ((if y = j then (1 : ℝ) else 0) - if y = y_star then 1 else 0) - μ[W r]
    have hZ_indep : iIndepFun Z μ :=
      (rfl : Z = fun r ↦ g r ∘ X r) ▸ h_indep.comp g fun _ ↦ measurable_of_countable _
    have h_exp_W : ∀ r < N, μ[W r] ≤ -δ := fun r hr ↦ by
      have h_eq : ∫ ω, W r ω ∂μ = μ.real {ω | X r ω = j} - μ.real {ω | X r ω = y_star} := by
        simp_rw [W, show ∀ c ω, (if X r ω = c then (1 : ℝ) else 0) =
          {ω' | X r ω' = c}.indicator (fun _ ↦ 1) ω from fun _ _ ↦ by simp [Set.indicator_apply]]
        rw [integral_sub ((integrable_const _).indicator (h_ms r j))
          ((integrable_const _).indicator (h_ms r y_star)), integral_indicator_const _
          (h_ms r j), integral_indicator_const _ (h_ms r y_star)]; simp
      linarith [h_margin r hr j hj, show μ[W r] = ∫ ω, W r ω ∂μ from rfl]
    have h_sub : {ω | digitVoteCount N X y_star ω ≤ digitVoteCount N X j ω} ⊆
        {ω | (N : ℝ) * δ ≤ ∑ r ∈ Finset.range N, Z r ω} := fun ω hω ↦ by
      have hc := Nat.cast_le (α := ℝ).mpr hω
      rw [digitVoteCount_cast_eq_sum, digitVoteCount_cast_eq_sum] at hc
      change (N : ℝ) * δ ≤ ∑ r ∈ Finset.range N, Z r ω; simp_rw [Z, Finset.sum_sub_distrib]
      have hEW := (Finset.sum_le_sum fun r hr ↦ h_exp_W r (Finset.mem_range.mp hr)).trans_eq
        (by simp [neg_mul] : ∑ _ ∈ Finset.range N, (-δ) = -(N : ℝ) * δ)
      linarith [show 0 ≤ ∑ r ∈ Finset.range N, W r ω by
        dsimp [W]; rw [Finset.sum_sub_distrib]; linarith]
    refine (measureReal_mono h_sub).trans ((HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun
      hZ_indep hZ_subG (mul_nonneg (Nat.cast_nonneg N) hδ.le)).trans_eq ?_)
    rcases eq_or_ne N 0 with rfl | hN <;> [simp; (congr 1; push_cast; field_simp)]
  rw [show {ω | ∃ j ≠ y_star, digitVoteCount N X y_star ω ≤ digitVoteCount N X j ω} =
    ⋃ j ∈ (Finset.univ : Finset (Fin b)).erase y_star,
      {ω | digitVoteCount N X y_star ω ≤ digitVoteCount N X j ω} by ext ω; simp [and_comm]]
  refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun j hj ↦
    h_single j (Finset.ne_of_mem_erase hj)).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ y_star), Finset.card_fin,
    nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]

/-- Majority-vote sample complexity: `(2 / δ²) log ((b - 1) / ε) ≤ N` yields error `≤ ε`. -/
theorem majority_vote_sample_complexity {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {b : ℕ} (hb : 2 ≤ b) (y_star : Fin b) (N : ℕ)
    (X : ℕ → Ω → Fin b) (h_meas : ∀ r, Measurable (X r)) (h_indep : iIndepFun X μ)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (h_margin : ∀ r < N, ∀ j : Fin b, j ≠ y_star →
      μ.real {ω | X r ω = y_star} - μ.real {ω | X r ω = j} ≥ δ)
    (hN_bound : (2 / δ ^ 2) * Real.log (((b : ℝ) - 1) / ε) ≤ (N : ℝ)) :
    μ.real {ω | ∃ j ≠ y_star, digitVoteCount N X y_star ω ≤ digitVoteCount N X j ω} ≤ ε := by
  have hb1 : (0 : ℝ) < (b : ℝ) - 1 := by have : (2 : ℝ) ≤ b := mod_cast hb; linarith
  have h_log_le : Real.log (((b : ℝ) - 1) / ε) ≤ (N : ℝ) * δ ^ 2 / 2 := by
    have hm := mul_le_mul_of_nonneg_left hN_bound (by positivity : 0 ≤ δ ^ 2 / 2)
    linarith [show (δ ^ 2 / 2) * ((2 / δ ^ 2) * Real.log (((b : ℝ) - 1) / ε)) =
      Real.log (((b : ℝ) - 1) / ε) by field_simp [hδ.ne']]
  have h_exp : Real.exp (-(N : ℝ) * δ ^ 2 / 2) ≤ ε / ((b : ℝ) - 1) :=
    (Real.exp_le_exp.mpr (by rw [← inv_div ((b : ℝ) - 1) ε, Real.log_inv]; linarith)).trans_eq
      (Real.exp_log (div_pos hε hb1))
  exact (majority_vote_error_le_of_hoeffding μ hb y_star N X h_meas h_indep hδ h_margin).trans
    ((mul_le_mul_of_nonneg_left h_exp hb1.le).trans_eq (mul_div_cancel₀ ε hb1.ne'))

/-- Witness for the factor-`4` sample-complexity gap at `b = 2, δ = 1/2, ε = 1/10, N = 5`. -/
theorem majority_vote_paper_threshold_counterexample :
    ∃ (p : (Fin 5 → Fin 2) → ℝ) (hp : IsProbDist p),
      let μ : Measure (Fin 5 → Fin 2) := hp.toPMF.toMeasure
      let X : ℕ → (Fin 5 → Fin 2) → Fin 2 := fun r ω ↦ if h : r < 5 then ω ⟨r, h⟩ else 0
      iIndepFun X μ ∧ (∀ r, Measurable (X r)) ∧
      (∀ r < 5, ∀ j : Fin 2, j ≠ 0 →
        μ.real {ω | X r ω = 0} - μ.real {ω | X r ω = j} ≥ (1 / 2 : ℝ)) ∧
      (1 / (2 * ((1 / 2 : ℝ) ^ 2))) * Real.log (((2 : ℝ) - 1) / (1 / 10)) < (5 : ℝ) ∧
      μ.real {ω | digitVoteCount 5 X 0 ω ≤ digitVoteCount 5 X 1 ω} = 53 / 512 ∧
      (1 / 10 : ℝ) < μ.real {ω | digitVoteCount 5 X 0 ω ≤ digitVoteCount 5 X 1 ω} := by
  let qQ : Fin 2 → ℚ := fun c ↦ if c = 0 then 3 / 4 else 1 / 4
  let pQ : (Fin 5 → Fin 2) → ℚ := fun ω ↦ ∏ r : Fin 5, qQ (ω r)
  let p : (Fin 5 → Fin 2) → ℝ := fun ω ↦ (pQ ω : ℝ)
  have h_sum_qQ : ∑ c : Fin 2, qQ c = 1 := by rw [Fin.sum_univ_two]; norm_num [qQ]
  have hqQ_nn : ∀ c : Fin 2, 0 ≤ qQ c := fun c ↦ by dsimp [qQ]; split_ifs <;> norm_num
  have hp : IsProbDist p := (isProbDist_iff).mpr
    ⟨fun ω ↦ by dsimp [p, pQ]; exact_mod_cast Finset.prod_nonneg fun r _ ↦ hqQ_nn _,
      by rw [show ∑ ω : Fin 5 → Fin 2, p ω = ((∑ ω, pQ ω : ℚ) : ℝ) by simp [p],
        show (∑ ω : Fin 5 → Fin 2, pQ ω) = ∏ _r : Fin 5, ∑ c : Fin 2, qQ c from
          (Fintype.prod_sum (fun _ c ↦ qQ c)).symm, h_sum_qQ, Finset.prod_const_one]; norm_num⟩
  refine ⟨p, hp, ?_⟩; dsimp only
  set μ : Measure (Fin 5 → Fin 2) := hp.toPMF.toMeasure
  let X : ℕ → (Fin 5 → Fin 2) → Fin 2 := fun r ω ↦ if h : r < 5 then ω ⟨r, h⟩ else 0
  have h_meas_real : ∀ (P : (Fin 5 → Fin 2) → Prop) [DecidablePred P],
      μ.real {ω | P ω} = ((∑ ω : Fin 5 → Fin 2, if P ω then pQ ω else 0 : ℚ) : ℝ) := by
    intro P _
    rw [Measure.real, hp.toPMF.toMeasure_apply_fintype, ENNReal.toReal_sum fun _ _ ↦ by
      rw [Set.indicator_apply]; split_ifs <;> simp]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, apply_ite ENNReal.toReal,
      ENNReal.toReal_zero, hp.toReal_toPMF_apply, p, Rat.cast_sum, apply_ite Rat.cast]; simp
  have h_rect_and_indep : iIndepFun X μ ∧ ∀ r < 5, ∀ j : Fin 2, j ≠ 0 →
      μ.real {ω | X r ω = 0} - μ.real {ω | X r ω = j} ≥ (1 / 2 : ℝ) := by
    classical
    let factorQ : ℕ → Set (Fin 2) → ℚ := fun r A ↦
      if r < 5 then ∑ c : Fin 2, if c ∈ A then qQ c else 0 else if (0 : Fin 2) ∈ A then 1 else 0
    have h_fac_nn : ∀ r A, 0 ≤ factorQ r A := fun r A ↦ by
      dsimp [factorQ]; split_ifs; exacts [Finset.sum_nonneg fun c _ ↦ by
        split_ifs <;> [exact hqQ_nn c; exact le_rfl], zero_le_one, le_rfl]
    have h_inter_real : ∀ (S : Finset ℕ) (sets : ℕ → Set (Fin 2)),
        μ.real (⋂ r ∈ S, X r ⁻¹' sets r) = ((∏ r ∈ S, factorQ r (sets r) : ℚ) : ℝ) := by
      intro S sets
      by_cases h_empty : ∃ r ∈ S, ¬ r < 5 ∧ (0 : Fin 2) ∉ sets r
      · rcases h_empty with ⟨r₀, hr₀, hr₀_lt, hr₀_mem⟩
        have he : (⋂ r ∈ S, X r ⁻¹' sets r) = ∅ := Set.eq_empty_of_forall_notMem fun ω hω ↦
          hr₀_mem (by simpa [X, hr₀_lt] using Set.mem_iInter₂.mp hω r₀ hr₀)
        rw [he, measureReal_empty, Finset.prod_eq_zero hr₀ (by simp [factorQ, hr₀_lt, hr₀_mem]),
          Rat.cast_zero]
      · push Not at h_empty
        let U : Fin 5 → Set (Fin 2) := fun k ↦ if k.1 ∈ S then sets k.1 else Set.univ
        have h_ieq : (⋂ r ∈ S, X r ⁻¹' sets r) = {ω | ∀ k : Fin 5, ω k ∈ U k} := by
          ext ω; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq, U]
          refine ⟨fun h k ↦ ?_, fun h r hr ↦ ?_⟩
          · split_ifs with hk; exacts [by simpa [X, k.2] using h k.1 hk, trivial]
          · by_cases h5 : r < 5
            · have hk := h ⟨r, h5⟩; simp only [hr, ↓reduceIte] at hk; simpa [X, h5] using hk
            · simpa [X, h5] using h_empty r hr (Nat.le_of_not_lt h5)
        rw [h_ieq, h_meas_real (fun ω ↦ ∀ k, ω k ∈ U k)]; congr 1
        have h_prod : (∑ ω : Fin 5 → Fin 2, if ∀ k, ω k ∈ U k then pQ ω else 0) =
            ∏ r ∈ Finset.range 5, if r ∈ S then factorQ r (sets r) else 1 := by
          rw [← Fin.prod_univ_eq_prod_range, show (∏ k : Fin 5, if k.1 ∈ S then
              factorQ k.1 (sets k.1) else 1) = ∏ k : Fin 5, ∑ c : Fin 2,
              if c ∈ U k then qQ c else 0 from Finset.prod_congr rfl fun k _ ↦ by
            by_cases hk : k.1 ∈ S <;> simp [U, factorQ, hk, k.2, h_sum_qQ], Fintype.prod_sum]
          refine Finset.sum_congr rfl fun ω _ ↦ ?_; by_cases h : ∀ k, ω k ∈ U k
          · simp [h, pQ]
          · obtain ⟨k₀, hk₀⟩ := not_forall.mp h
            rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h,
              Finset.prod_eq_zero (Finset.mem_univ k₀) (by simp [hk₀])]
        rw [h_prod, Finset.prod_ite_mem, Finset.inter_comm]
        exact Finset.prod_subset Finset.inter_subset_left fun r hr hnr ↦ by
          have h5 : ¬ r < 5 := fun hlt ↦ hnr (Finset.mem_inter.mpr ⟨hr, Finset.mem_range.mpr hlt⟩)
          simp [factorQ, h5, h_empty r hr (Nat.le_of_not_lt h5)]
    have h_eq_m : ∀ s : Set (Fin 5 → Fin 2), μ s = ENNReal.ofReal (μ.real s) :=
      fun s ↦ (ENNReal.ofReal_toReal (measure_ne_top μ s)).symm
    refine ⟨?_, fun r hr j hj ↦ ?_⟩
    · rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets _
      rw [h_eq_m, h_inter_real S sets, Rat.cast_prod, ENNReal.ofReal_prod_of_nonneg fun r _ ↦ by
        exact_mod_cast h_fac_nn r (sets r)]
      exact Finset.prod_congr rfl fun r _ ↦ by
        rw [h_eq_m]; congr 1; simpa using (h_inter_real {r} (fun _ ↦ sets r)).symm
    · have hc : ∀ c : Fin 2, μ.real {ω | X r ω = c} = (qQ c : ℝ) := fun c ↦ by
        have hi := h_inter_real {r} (fun _ ↦ {c})
        simp only [Finset.mem_singleton, Set.iInter_iInter_eq_left, Finset.prod_singleton] at hi
        change μ.real (X r ⁻¹' {c}) = (qQ c : ℝ); rw [hi]
        fin_cases c <;> simp [factorQ, hr, Fin.sum_univ_two, qQ]
      rw [show j = 1 by omega, hc 0, hc 1]; norm_num [qQ]
  have h_thresh : (1 / (2 * ((1 / 2 : ℝ) ^ 2))) * Real.log (((2 : ℝ) - 1) / (1 / 10)) < 5 := by
    have h2 := pow_lt_pow_left₀ (lt_trans (by norm_num) Real.exp_one_gt_d9 :
      (27 / 10 : ℝ) < Real.exp 1) (by norm_num) (by norm_num : 5 ≠ 0)
    rw [← Real.exp_nat_mul] at h2
    have h_half : (10 : ℝ) < Real.exp (5 / 2) := by
      nlinarith [Real.exp_pos (5 / 2),
        show Real.exp (5 / 2) ^ 2 = Real.exp 5 by rw [sq, ← Real.exp_add]; norm_num]
    have h_log := (Real.log_lt_iff_lt_exp (by norm_num)).mpr h_half; norm_num at h2 ⊢; linarith
  have h_fail : μ.real {ω | digitVoteCount 5 X 0 ω ≤ digitVoteCount 5 X 1 ω} = 53 / 512 := by
    rw [h_meas_real]
    let e : (Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2) ≃ (Fin 5 → Fin 2) :=
      ⟨fun ⟨a, b, c, d, f⟩ i ↦ match i with | 0 => a | 1 => b | 2 => c | 3 => d | 4 => f,
        fun ω ↦ (ω 0, ω 1, ω 2, ω 3, ω 4), fun ⟨_, _, _, _, _⟩ ↦ rfl,
        fun ω ↦ funext fun i ↦ by fin_cases i <;> rfl⟩
    have h_cnt : ∀ (j : Fin 2) (ω : Fin 5 → Fin 2), digitVoteCount 5 X j ω =
        ∑ r : Fin 5, if ω r = j then 1 else 0 := fun j ω ↦ by
      rw [digitVoteCount_def, Finset.card_filter, ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun r _ ↦ by simp [X, r.isLt]
    have h_rat : (∑ ω : Fin 5 → Fin 2,
        if digitVoteCount 5 X 0 ω ≤ digitVoteCount 5 X 1 ω then pQ ω else 0) = 53 / 512 := by
      rw [← Equiv.sum_comp e]; simp only [e, Equiv.coe_fn_mk, h_cnt, pQ, Fin.sum_univ_five,
        Fin.prod_univ_five, Fintype.sum_prod_type, Fin.sum_univ_two]; norm_num [qQ]
    rw [h_rat]; norm_num
  exact ⟨h_rect_and_indep.1, fun _ ↦ measurable_of_countable _, h_rect_and_indep.2, h_thresh,
    h_fail, by rw [h_fail]; norm_num⟩

/-! ### 4. Hybrid Quantum-Classical 5-Step Segmentation Loop -/

private abbrev freqDescRel (freq : ℕ → ℝ) (j₁ j₂ : ℕ) : Prop :=
  toLex (OrderDual.toDual (freq j₁), j₁) ≤ toLex (OrderDual.toDual (freq j₂), j₂)
private instance instAntisymmFreqDescRel (freq : ℕ → ℝ) : Std.Antisymm (freqDescRel freq) :=
  ⟨fun _ _ h₁ h₂ ↦ congrArg (Prod.snd ∘ ofLex) (le_antisymm h₁ h₂)⟩

/-- Top-`r` candidate extraction over `{0, ..., b - 1}` sorted descending by `freq`. -/
noncomputable def topRCandidates (b r : ℕ) (freq : ℕ → ℝ) : Finset ℕ :=
  (((Finset.range b).sort (freqDescRel freq)).take r).toFinset
theorem topRCandidates_subset_range (b r : ℕ) (freq : ℕ → ℝ) :
    topRCandidates b r freq ⊆ Finset.range b := fun _ hj ↦
  (Finset.mem_sort (freqDescRel freq)).mp (List.mem_of_mem_take (List.mem_toFinset.mp hj))
theorem card_topRCandidates_le (b r : ℕ) (freq : ℕ → ℝ) : (topRCandidates b r freq).card ≤ r := by
  rw [topRCandidates]; exact (List.toFinset_card_le _).trans (List.length_take_le _ _)
theorem freq_le_of_mem_topRCandidates {b r : ℕ} {freq : ℕ → ℝ} {j k : ℕ}
    (hj : j ∈ topRCandidates b r freq) (hk : k ∈ Finset.range b)
    (hk_not : k ∉ topRCandidates b r freq) : freq k ≤ freq j := by
  let l := (Finset.range b).sort (freqDescRel freq)
  have h_mem : k ∈ l.take r ++ l.drop r := by
    rw [List.take_append_drop]; exact (Finset.mem_sort (freqDescRel freq)).mpr hk
  have h_pw : l.Pairwise (freqDescRel freq) := Finset.pairwise_sort _ _
  rw [← List.take_append_drop r l] at h_pw
  rcases Prod.Lex.le_iff.mp ((List.pairwise_append.mp h_pw).2.2 j
    (by simpa [topRCandidates, l] using hj) k ((List.mem_append.mp h_mem).resolve_left
      (by simpa [topRCandidates, l] using hk_not))) with hlt | ⟨heq, _⟩
  exacts [le_of_lt hlt, le_of_eq (congrArg OrderDual.ofDual heq.symm)]

/-- Candidate extraction policy (top-`r` or probability threshold). -/
inductive CandidateExtractionMode | topR (r : ℕ) | threshold (τ : ℝ)

/-- Candidate set `C_{k,i} ⊆ {0, ..., b - 1}` extracted by top-`r` or probability thresholding. -/
noncomputable def extractCandidates (b : ℕ) (mode : CandidateExtractionMode)
    (freq : ℕ → ℝ) : Finset ℕ :=
  match mode with
  | .topR r => topRCandidates b r freq
  | .threshold τ => thresholdCandidates b freq τ
@[simp, grind =] theorem extractCandidates_topR (b r : ℕ) (freq : ℕ → ℝ) :
    extractCandidates b (.topR r) freq = topRCandidates b r freq := by rfl
@[simp, grind =] theorem extractCandidates_threshold (b : ℕ) (τ : ℝ) (freq : ℕ → ℝ) :
    extractCandidates b (.threshold τ) freq = thresholdCandidates b freq τ := by rfl
theorem extractCandidates_subset_range (b : ℕ) (mode : CandidateExtractionMode) (freq : ℕ → ℝ) :
    extractCandidates b mode freq ⊆ Finset.range b := by
  cases mode
  exacts [topRCandidates_subset_range b _ freq, thresholdCandidates_subset_range b freq _]

section HybridLoop
variable {M L : ℕ} (b n m : ℕ) (F : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin L))
  (x_obs : EuclideanSpace ℝ (Fin L)) (mode : CandidateExtractionMode) (freq : Fin M → ℤ → ℕ → ℝ)

/-- Single digit update of the hybrid quantum-classical segmentation loop. -/
noncomputable def hybridStep (k : Fin M) (i : ℤ) (y : Fin M → ℤ → ℕ) : Fin M → ℤ → ℕ :=
  let C := extractCandidates b mode (freq k i)
  if hC : C.Nonempty then perturbDigitTable k i (Finset.exists_min_image C (fun j ↦
    forwardError F x_obs (vecDigitEval M b n m (perturbDigitTable k i j y))) hC).choose y
  else y
theorem hybridStep_def (k : Fin M) (i : ℤ) (y : Fin M → ℤ → ℕ) :
    hybridStep b n m F x_obs mode freq k i y =
      let C := extractCandidates b mode (freq k i)
      if hC : C.Nonempty then perturbDigitTable k i (Finset.exists_min_image C (fun j ↦
        forwardError F x_obs (vecDigitEval M b n m (perturbDigitTable k i j y))) hC).choose y
      else y := by rfl
theorem isValidVecDigits_hybridStep (k : Fin M) {i : ℤ} (hi : i ∈ digitIndices n m)
    {y : Fin M → ℤ → ℕ} (hy : IsValidVecDigits M b n m y) :
    IsValidVecDigits M b n m (hybridStep b n m F x_obs mode freq k i y) := by
  rw [hybridStep_def]; dsimp only; split_ifs with hC
  exacts [hy.perturbDigitTable k hi (Finset.mem_range.mp (extractCandidates_subset_range b mode
    (freq k i) (Finset.exists_min_image _ _ hC).choose_spec.1)), hy]
theorem forwardError_hybridStep_le (k : Fin M) (i : ℤ) (y : Fin M → ℤ → ℕ)
    (hy_mem : y k i ∈ extractCandidates b mode (freq k i)) :
    forwardError F x_obs (vecDigitEval M b n m (hybridStep b n m F x_obs mode freq k i y)) ≤
      forwardError F x_obs (vecDigitEval M b n m y) := by
  have hC : (extractCandidates b mode (freq k i)).Nonempty := ⟨y k i, hy_mem⟩
  rw [hybridStep_def]; dsimp only; split_ifs
  simpa [perturbDigitTable_self] using (Finset.exists_min_image
    (extractCandidates b mode (freq k i)) (fun j ↦ forwardError F x_obs
      (vecDigitEval M b n m (perturbDigitTable k i j y))) hC).choose_spec.2 (y k i) hy_mem

/-- Iterated hybrid segmentation loop over a digit schedule `schedule : List (Fin M × ℤ)`. -/
noncomputable def hybridSegmentationLoop (schedule : List (Fin M × ℤ)) (y₀ : Fin M → ℤ → ℕ) :
    Fin M → ℤ → ℕ :=
  schedule.foldl (fun y p ↦ hybridStep b n m F x_obs mode freq p.1 p.2 y) y₀
theorem hybridSegmentationLoop_def (schedule : List (Fin M × ℤ)) (y₀ : Fin M → ℤ → ℕ) :
    hybridSegmentationLoop b n m F x_obs mode freq schedule y₀ =
      schedule.foldl (fun y p ↦ hybridStep b n m F x_obs mode freq p.1 p.2 y) y₀ := by rfl
@[simp, grind =] theorem hybridSegmentationLoop_nil (y₀ : Fin M → ℤ → ℕ) :
    hybridSegmentationLoop b n m F x_obs mode freq [] y₀ = y₀ := by rfl
@[simp, grind =] theorem hybridSegmentationLoop_cons (p : Fin M × ℤ) (schedule : List (Fin M × ℤ))
    (y₀ : Fin M → ℤ → ℕ) :
    hybridSegmentationLoop b n m F x_obs mode freq (p :: schedule) y₀ =
      hybridSegmentationLoop b n m F x_obs mode freq schedule
        (hybridStep b n m F x_obs mode freq p.1 p.2 y₀) := by rfl
theorem isValidVecDigits_hybridSegmentationLoop (schedule : List (Fin M × ℤ))
    (h_sched : ∀ p ∈ schedule, p.2 ∈ digitIndices n m) {y₀ : Fin M → ℤ → ℕ}
    (hy₀ : IsValidVecDigits M b n m y₀) :
    IsValidVecDigits M b n m (hybridSegmentationLoop b n m F x_obs mode freq schedule y₀) := by
  induction schedule generalizing y₀ with
  | nil => simpa using hy₀
  | cons p _ ih =>
    rw [hybridSegmentationLoop_cons]; exact ih (fun _ h ↦ h_sched _ (.tail _ h))
      (isValidVecDigits_hybridStep b n m F x_obs mode freq p.1 (h_sched p List.mem_cons_self) hy₀)
theorem forwardError_hybridSegmentationLoop_le (schedule : List (Fin M × ℤ))
    (h_nodup : schedule.Nodup) {y₀ : Fin M → ℤ → ℕ}
    (h_mem : ∀ p ∈ schedule, y₀ p.1 p.2 ∈ extractCandidates b mode (freq p.1 p.2)) :
    forwardError F x_obs (vecDigitEval M b n m
        (hybridSegmentationLoop b n m F x_obs mode freq schedule y₀)) ≤
      forwardError F x_obs (vecDigitEval M b n m y₀) := by
  induction schedule generalizing y₀ with
  | nil => simp
  | cons p rest ih =>
    rw [List.nodup_cons] at h_nodup; rw [hybridSegmentationLoop_cons]
    refine (ih h_nodup.2 fun q hq ↦ ?_).trans (forwardError_hybridStep_le b n m F x_obs mode
      freq p.1 p.2 y₀ (h_mem p List.mem_cons_self))
    have hne : q ≠ p := fun h ↦ h_nodup.1 (h ▸ hq)
    rw [hybridStep_def]; dsimp only
    split_ifs <;> [by_cases hk : q.1 = p.1 <;> [rw [hk, perturbDigitTable_of_ne_idx p.1
        fun h ↦ hne (Prod.ext hk h), ← hk]; rw [perturbDigitTable_of_ne_comp hk]]; skip] <;>
      exact h_mem q (.tail p hq)
end HybridLoop

/-! ### 5. Mixed-Base Quantization and Shannon Entropy Refinement Policy -/

/-- Quantization error in mixed-base expansions: `|y_i - ŷ_i| ≤ 1/2` gives `≤ ∑ b_k(i)^i / 2`. -/
theorem mixedBaseQuantization_error_bound (n m : ℕ) (bk : ℤ → ℕ) (y y_hat : ℤ → ℝ)
    (h_err : ∀ i ∈ digitIndices n m, |y i - y_hat i| ≤ 1 / 2) :
    |(∑ i ∈ digitIndices n m, y i * (bk i : ℝ) ^ i) -
        (∑ i ∈ digitIndices n m, y_hat i * (bk i : ℝ) ^ i)| ≤
      ∑ i ∈ digitIndices n m, (bk i : ℝ) ^ i / 2 := by
  rw [← Finset.sum_sub_distrib]; refine (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i hi ↦ ?_); have hbi : (0 : ℝ) ≤ (bk i : ℝ) ^ i := by positivity
  rw [← sub_mul, abs_mul, abs_of_nonneg hbi]
  linarith [mul_le_mul_of_nonneg_right (h_err i hi) hbi]

/-- Half-unit digit errors `y_i - ŷ_i = 1 / 2` attain the quantization bound `∑ b_k(i)^i / 2`. -/
theorem mixedBaseQuantization_error_eq_bound_of_half (n m : ℕ) (bk : ℤ → ℕ) (y y_hat : ℤ → ℝ)
    (h_half : ∀ i ∈ digitIndices n m, y i - y_hat i = 1 / 2) :
    |(∑ i ∈ digitIndices n m, y i * (bk i : ℝ) ^ i) -
        (∑ i ∈ digitIndices n m, y_hat i * (bk i : ℝ) ^ i)| =
      ∑ i ∈ digitIndices n m, (bk i : ℝ) ^ i / 2 := by
  rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun i hi ↦ show y i * (bk i : ℝ) ^ i -
      y_hat i * (bk i : ℝ) ^ i = (bk i : ℝ) ^ i / 2 by rw [← sub_mul, h_half i hi]; ring,
    abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ by positivity)]

/-- A unit error in the least significant digit `i = -m` yields exact error `b_k(-m)^{-m}`. -/
theorem mixedBaseQuantization_error_single_lsb_unit (n m : ℕ) (bk : ℤ → ℕ) (y y_hat : ℤ → ℝ)
    (h_agree : ∀ i ∈ (digitIndices n m).erase (-(m : ℤ)), y i = y_hat i)
    (h_lsb : |y (-(m : ℤ)) - y_hat (-(m : ℤ))| = 1) :
    |(∑ i ∈ digitIndices n m, y i * (bk i : ℝ) ^ i) -
        (∑ i ∈ digitIndices n m, y_hat i * (bk i : ℝ) ^ i)| =
      (bk (-(m : ℤ)) : ℝ) ^ (-(m : ℤ)) := by
  rw [← Finset.sum_sub_distrib]; simp_rw [← sub_mul]
  rw [Finset.sum_eq_single (-(m : ℤ)) (fun i hi hne ↦ by rw [h_agree i
      (Finset.mem_erase.mpr ⟨hne, hi⟩), sub_self, zero_mul]) (fun h_not ↦ absurd
      (neg_mem_digitIndices n m) h_not), abs_mul, h_lsb, one_mul, abs_of_nonneg (by positivity)]

/-- Witness that the unit LSB discrepancy `b_k(-m)^{-m}` differs from `∑ b_k(i)^i / 2`. -/
theorem mixedBaseQuantization_lsb_unit_ne_half_sum :
    let bk : ℤ → ℕ := fun _ ↦ 2
    ((bk (-(0 : ℤ)) : ℝ) ^ (-(0 : ℤ))) ≠ ∑ i ∈ digitIndices 0 0, (bk i : ℝ) ^ i / 2 := by
  rw [show digitIndices 0 0 = {0} by ext i; simp [mem_digitIndices]; omega]; norm_num

/-- Empirical digit frequency distribution over `Fin b` satisfies `IsProbDist`. -/
theorem empiricalFreqFin_isProbDist {R b : ℕ} (hR : 0 < R) (samples : Fin R → Fin b) :
    IsProbDist (fun j : Fin b ↦ empiricalFreq R (fun r ↦ (samples r).1) j.1) :=
  (isProbDist_iff).mpr ⟨fun j ↦ empiricalFreq_nonneg R _ j.1,
    (Fin.sum_univ_eq_sum_range (fun j ↦ empiricalFreq R (fun r ↦ (samples r).1) j) b).trans
      (sum_empiricalFreq_eq_one hR _ fun r ↦ (samples r).2)⟩

/-- The canonical `PMF (Fin b)` induced by `R` empirical measurements of a quantum register. -/
noncomputable def digitEntropyPMF {R b : ℕ} (hR : 0 < R) (samples : Fin R → Fin b) :
    PMF (Fin b) := (empiricalFreqFin_isProbDist hR samples).toPMF
theorem digitEntropyPMF_def {R b : ℕ} (hR : 0 < R) (samples : Fin R → Fin b) :
    digitEntropyPMF hR samples = (empiricalFreqFin_isProbDist hR samples).toPMF := by rfl
@[simp, grind =] theorem digitEntropyPMF_toReal_apply {R b : ℕ} (hR : 0 < R)
    (samples : Fin R → Fin b) (j : Fin b) :
    (digitEntropyPMF hR samples j).toReal = empiricalFreq R (fun r ↦ (samples r).1) j.1 :=
  (empiricalFreqFin_isProbDist hR samples).toReal_toPMF_apply j
theorem pmfShannonEntropyReal_toPMF_eq_neg_sum {X : Type*} [Fintype X] {p : X → ℝ}
    (hp : IsProbDist p) : pmfShannonEntropyReal hp.toPMF = - ∑ x : X, p x * Real.log (p x) := by
  rw [pmfShannonEntropyReal_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [hp.toReal_toPMF_apply x, Real.negMulLog]; ring

/-- Entropy-aware refinement policy trigger `H_{k,i} ≥ η` using `pmfShannonEntropyReal`. -/
def IsEntropyAwareRefinement (η : ℝ) {X : Type*} [Fintype X] (p : PMF X) : Prop :=
  η ≤ pmfShannonEntropyReal p
@[simp, grind =] theorem isEntropyAwareRefinement_iff
    {η : ℝ} {X : Type*} [Fintype X] {p : PMF X} :
    IsEntropyAwareRefinement η p ↔ η ≤ pmfShannonEntropyReal p := Iff.rfl
theorem digitDistribution_shannonEntropy_nonneg {b : ℕ} (p : PMF (Fin b)) :
    0 ≤ pmfShannonEntropyReal p := pmfShannonEntropyReal_nonneg p
theorem digitDistribution_shannonEntropy_le_log {b : ℕ} (p : PMF (Fin b)) :
    pmfShannonEntropyReal p ≤ Real.log (b : ℝ) := by
  simpa using pmfShannonEntropyReal_le_log_card p
theorem digitDistribution_shannonEntropy_eq_log_iff {b : ℕ} [NeZero b] (p : PMF (Fin b)) :
    pmfShannonEntropyReal p = Real.log (b : ℝ) ↔ p = PMF.uniformFintype (Fin b) := by
  simpa using pmfShannonEntropyReal_eq_log_card_iff p

end Papers.arxiv_2507_00065
