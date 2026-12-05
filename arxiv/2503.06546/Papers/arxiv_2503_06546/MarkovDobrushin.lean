module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdessatar Souissi, Amenallah Andolsi,
   "Dynamics of Matrix Product States in the Heisenberg Picture: Projectivity, Ergodicity, and
   Mixing", arXiv:2503.06546 (v1), https://arxiv.org/abs/2503.06546. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.PosSemidefProjection
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.InformationTheory.QuantumEntropy.QuantumChannels
public import PaperLib.LinearAlgebra.TraceNorm.DaySo

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Matrix.GramFactorization

/-!
# Ergodic and Mixing Quantum Channels and the Quantum Markov–Dobrushin Inequality

This module formalizes the quantum-channel ergodicity, mixing, total variation norm, quantum
Markov–Dobrushin contraction, exponential convergence, and stationary channel limit theory from
Section 5 of Abdessatar Souissi and Amenallah Andolsi, *Dynamics of
Matrix Product States in the Heisenberg Picture: Projectivity, Ergodicity, and Mixing*,
`arXiv:2503.06546v1`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2503_06546.IsErgodicChannel`, `Papers.arxiv_2503_06546.IsMixingChannel`,
  `Papers.arxiv_2503_06546.IsMixingChannel.isErgodicChannel`: ergodic and mixing quantum
  channels on `Matrix D D ℂ` and the implication from mixing to ergodicity.
- `Papers.arxiv_2503_06546.matrixRe`, `Papers.arxiv_2503_06546.matrixIm`,
  `Papers.arxiv_2503_06546.matrixTVNorm`, `Papers.arxiv_2503_06546.isRealNorm_matrixTVNorm`:
  Cartesian decomposition $M = \Re(M) + i\Im(M)$, Jordan trace formula for the total variation
  norm, agreement with `Matrix.traceNorm` on Hermitian matrices, and real norm axioms.
- `Papers.arxiv_2503_06546.unitVecProj`,
  `Papers.arxiv_2503_06546.IsMarkovDobrushinLowerBound`,
  `Papers.arxiv_2503_06546.IsMarkovDobrushinOperatorInf`,
  `Papers.arxiv_2503_06546.markovDobrushinTrace`,
  `Papers.arxiv_2503_06546.exists_quantumChannel_not_exists_markovDobrushinOperatorInf`:
  rank-one pure-state projections, Loewner lower bounds, operator infima, the scalar
  Markov–Dobrushin trace constant, and a `Fin 2` Kadison anti-lattice counterexample.
- `Papers.arxiv_2503_06546.matrixTVNorm_apply_sub_le_of_lowerBound`,
  `Papers.arxiv_2503_06546.matrixTVNorm_apply_sub_le_markovDobrushin`,
  `Papers.arxiv_2503_06546.isMixingChannel_of_markovDobrushinTrace_pos`,
  `Papers.arxiv_2503_06546.markovDobrushinRate`,
`Papers.arxiv_2503_06546.existsUnique_fixedPoint_and_exp_rate_of_markovDobrushinTrace_pos_lt_one`,
  `Papers.arxiv_2503_06546.exists_quantumChannel_markovDobrushinTrace_eq_one`:
  quantum Markov–Dobrushin contraction, unique fixed point, geometric and exponential
  convergence bounds, and the unit-trace replacement-channel boundary witness.
- `Papers.arxiv_2503_06546.stationaryChannel`,
  `Papers.arxiv_2503_06546.existsUnique_stationary_and_tendsto_pow_of_isMixingChannel`,
  `Papers.arxiv_2503_06546.not_forall_quantumChannel_exists_tendsto_stationaryChannel`,
  `Papers.arxiv_2503_06546.exists_isErgodicChannel_not_isMixingChannel`:
  convergence $\Phi^n(M) \to \mathrm{Tr}(M)\rho_*$ for mixing channels and counterexamples when
  mixing is omitted.

## Source correspondence

- Section 5, Definition 5.1 (`main.tex` lines 481–489):
  `IsErgodicChannel`, `IsMixingChannel`, `IsMixingChannel.isErgodicChannel`.
- Section 5, Lemma 5.3 (`\label{df-q-tot-var-nrm}`, lines 504–519): `matrixRe`, `matrixIm`,
  `re_trace_posSemidefPart_add_neg`, `matrixTVNorm`, `matrixTVNorm_eq_traceNorm_re_add_im`,
  `IsHermitian.matrixTVNorm_eq_traceNorm`, `isRealNorm_matrixTVNorm`.
- Section 5, eq. (17) (`\label{definition-kappa-q}`, lines 521–531): `unitVecProj`,
  `IsMarkovDobrushinLowerBound`, `IsMarkovDobrushinOperatorInf`, `markovDobrushinTrace`,
  `IsMarkovDobrushinOperatorInf.re_trace_eq_markovDobrushinTrace`.
- Section 5, Theorem 5.4 (`\label{thm_MD}`, eqs. `\label{q-MD-ineq}` and `\label{eq-cv-rate}`,
  lines 533–546): `posSemidef_apply_sub_of_lowerBound`,
  `matrixTVNorm_apply_sub_le_of_lowerBound`, `matrixTVNorm_apply_sub_le_markovDobrushin`,
  `isMixingChannel_of_markovDobrushinTrace_pos`, `markovDobrushinRate`,
  `existsUnique_fixedPoint_and_exp_rate_of_markovDobrushinTrace_pos_lt_one`.
- Section 5, Lemma 5.5 (`\label{lem_limPhin}`, eq. `\label{eq_limMn}`, lines 580–587):
  `stationaryChannel`, `existsUnique_stationary_and_tendsto_pow_of_isMixingChannel`.

## Formalization Notes

1. **Kadison anti-lattice non-existence of greatest Loewner lower bounds (`arXiv:2503.06546v1`
   Section 5, eq. (17) `\label{definition-kappa-q}`)**: For $D \ge 2$, the self-adjoint matrices
   do not form a lattice under the Loewner order, so $\{\Phi(\xi\xi^\dagger) : \|\xi\| = 1\}$
   need not possess a greatest Hermitian or positive semidefinite lower bound
   (`exists_quantumChannel_not_exists_markovDobrushinOperatorInf`). Defining
   `markovDobrushinTrace` as the supremum of $\mathrm{Re}\,\mathrm{Tr}(K)$ over all positive
   semidefinite lower bounds makes Theorem 5.4 well-defined for all channels and agrees with
   $\mathrm{Re}\,\mathrm{Tr}(\kappa_\Phi)$ whenever an operator infimum exists.
2. **Unit-trace boundary $\mathrm{Tr}(\kappa_\Phi) = 1$ in Theorem 5.4 (`arXiv:2503.06546v1`
   Section 5, eq. (20))**: Replacement channels $\Phi(M) = \mathrm{Tr}(M)\rho_*$
   with $\rho_* > 0$ satisfy $\kappa_\Phi = \rho_* > 0$ and $\mathrm{Tr}(\kappa_\Phi) = 1$,
   where $-\ln(1 - \mathrm{Tr}(\kappa_\Phi))$ is singular (evaluating to $0$ under totalized
   `Real.log`, `exists_quantumChannel_markovDobrushinTrace_eq_one`) while convergence gives
   $\|\Phi^n(\rho) - \rho_*\|_{\mathrm{TV}} \le 2(1 - \mathrm{Tr}(\kappa_\Phi))^n = 0$ for
   $n \ge 1$. Strict positivity $\theta_\Phi > 0$ holds when $0 < \mathrm{Tr}(\kappa_\Phi) < 1$.
3. **Omitted `IsMixingChannel` hypothesis in Lemma 5.5 (`arXiv:2503.06546v1` Section 5)**:
Iterates of a general quantum channel need not converge to a
   stationary channel (`not_forall_quantumChannel_exists_tendsto_stationaryChannel`), even when
   the channel is ergodic (`exists_isErgodicChannel_not_isMixingChannel`). Requiring
   `IsMixingChannel Φ` matches its invocation in the proof of Theorem 5.6 (`main.tex` line 604)
   and yields `existsUnique_stationary_and_tendsto_pow_of_isMixingChannel`.
-/

public section

namespace Papers.arxiv_2503_06546

open Matrix
open scoped ComplexOrder Matrix

/-! ### 1. Ergodic and Mixing Quantum Channels -/

private theorem pow_apply_eq_self_of_fixed {D : Type*}
    {Φ : Matrix D D ℂ →ₗ[ℂ] Matrix D D ℂ} {σ : Matrix D D ℂ} (hσ : Φ σ = σ) (n : ℕ) :
    (Φ ^ n) σ = σ := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, hσ]

section ErgodicMixing

variable {D : Type*} [Fintype D]

/-- A quantum channel `Φ` on `Matrix D D ℂ` is *ergodic* if it is a completely positive
trace-preserving map admitting a unique invariant density matrix. -/
def IsErgodicChannel (Φ : Matrix D D ℂ →ₗ[ℂ] Matrix D D ℂ) : Prop :=
  IsQuantumChannel Φ ∧ ∃! ρ : Matrix D D ℂ, ρ.IsDensityMatrix ∧ Φ ρ = ρ

theorem isErgodicChannel_def (Φ : Matrix D D ℂ →ₗ[ℂ] Matrix D D ℂ) :
    IsErgodicChannel Φ =
      (IsQuantumChannel Φ ∧ ∃! ρ : Matrix D D ℂ, ρ.IsDensityMatrix ∧ Φ ρ = ρ) := by rfl

@[simp]
theorem isErgodicChannel_iff {Φ : Matrix D D ℂ →ₗ[ℂ] Matrix D D ℂ} :
    IsErgodicChannel Φ ↔
      IsQuantumChannel Φ ∧ ∃! ρ : Matrix D D ℂ, ρ.IsDensityMatrix ∧ Φ ρ = ρ := by rfl

/-- A quantum channel `Φ` on `Matrix D D ℂ` is *mixing* if there exists a density matrix `ρ_star`
such that `(Φ ^ n) ρ` converges to `ρ_star` for every density matrix `ρ`. -/
def IsMixingChannel (Φ : Matrix D D ℂ →ₗ[ℂ] Matrix D D ℂ) : Prop :=
  IsQuantumChannel Φ ∧ ∃ ρ_star : Matrix D D ℂ, ρ_star.IsDensityMatrix ∧
    ∀ ρ : Matrix D D ℂ, ρ.IsDensityMatrix →
      Filter.Tendsto (fun n : ℕ ↦ (Φ ^ n) ρ) Filter.atTop (nhds ρ_star)

theorem isMixingChannel_def (Φ : Matrix D D ℂ →ₗ[ℂ] Matrix D D ℂ) :
    IsMixingChannel Φ = (IsQuantumChannel Φ ∧ ∃ ρ_star : Matrix D D ℂ, ρ_star.IsDensityMatrix ∧
      ∀ ρ : Matrix D D ℂ, ρ.IsDensityMatrix →
        Filter.Tendsto (fun n : ℕ ↦ (Φ ^ n) ρ) Filter.atTop (nhds ρ_star)) := by rfl

@[simp]
theorem isMixingChannel_iff {Φ : Matrix D D ℂ →ₗ[ℂ] Matrix D D ℂ} :
    IsMixingChannel Φ ↔ IsQuantumChannel Φ ∧ ∃ ρ_star : Matrix D D ℂ, ρ_star.IsDensityMatrix ∧
      ∀ ρ : Matrix D D ℂ, ρ.IsDensityMatrix →
        Filter.Tendsto (fun n : ℕ ↦ (Φ ^ n) ρ) Filter.atTop (nhds ρ_star) := by rfl

/-- Every mixing quantum channel is ergodic. -/
theorem IsMixingChannel.isErgodicChannel {Φ : Matrix D D ℂ →ₗ[ℂ] Matrix D D ℂ}
    (hΦ : IsMixingChannel Φ) : IsErgodicChannel Φ := by
  classical
  rcases hΦ with ⟨hqc, ρ_star, hρ_star, hconv⟩
  refine ⟨hqc, ρ_star, ⟨hρ_star, ?_⟩, ?_⟩
  · have h1 := ((LinearMap.continuous_of_finiteDimensional Φ).tendsto ρ_star).comp
      (hconv ρ_star hρ_star)
    have h2 : Filter.Tendsto (fun n : ℕ ↦ (Φ ^ (n + 1)) ρ_star) Filter.atTop (nhds ρ_star) :=
      (Filter.tendsto_add_atTop_iff_nat 1).mpr (hconv ρ_star hρ_star)
    have heq : (fun n : ℕ ↦ Φ ((Φ ^ n) ρ_star)) = fun n : ℕ ↦ (Φ ^ (n + 1)) ρ_star :=
      funext fun n ↦ by rw [pow_succ', mul_apply_eq_comp]
    exact tendsto_nhds_unique (heq ▸ h1) h2
  · rintro σ ⟨hσ, hfix⟩
    have hconst : (fun n : ℕ ↦ (Φ ^ n) σ) = fun _ : ℕ ↦ σ :=
      funext fun n ↦ pow_apply_eq_self_of_fixed hfix n
    exact tendsto_nhds_unique tendsto_const_nhds (hconst ▸ hconv σ hσ)

end ErgodicMixing

/-! ### 2. Cartesian Decomposition and Total Variation Norm -/

section CartesianDecomposition

variable {D : Type*}

/-- Self-adjoint real part $\Re(M) = \frac{1}{2}(M + M^\dagger)$ of a complex matrix. -/
noncomputable def matrixRe (M : Matrix D D ℂ) : Matrix D D ℂ := (2⁻¹ : ℂ) • (M + Mᴴ)

theorem matrixRe_def (M : Matrix D D ℂ) : matrixRe M = (2⁻¹ : ℂ) • (M + Mᴴ) := by rfl

@[simp]
theorem matrixRe_apply (M : Matrix D D ℂ) (i j : D) :
    matrixRe M i j = (2⁻¹ : ℂ) * (M i j + star (M j i)) := by rfl

/-- Self-adjoint imaginary part $\Im(M) = \frac{1}{2i}(M - M^\dagger)$ of a complex matrix. -/
noncomputable def matrixIm (M : Matrix D D ℂ) : Matrix D D ℂ :=
  ((2 * Complex.I)⁻¹ : ℂ) • (M - Mᴴ)

theorem matrixIm_def (M : Matrix D D ℂ) :
    matrixIm M = ((2 * Complex.I)⁻¹ : ℂ) • (M - Mᴴ) := by rfl

@[simp]
theorem matrixIm_apply (M : Matrix D D ℂ) (i j : D) :
    matrixIm M i j = (2 * Complex.I)⁻¹ * (M i j - star (M j i)) := by rfl

theorem isHermitian_matrixRe (M : Matrix D D ℂ) : (matrixRe M).IsHermitian := by
  ext i j; simp [matrixRe_apply, add_comm]

theorem isHermitian_matrixIm (M : Matrix D D ℂ) : (matrixIm M).IsHermitian := by
  rw [IsHermitian, matrixIm_def, conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose]
  have hI : star ((2 * Complex.I)⁻¹ : ℂ) = -((2 * Complex.I)⁻¹ : ℂ) := by
    rw [star_inv₀]; simp [inv_neg]
  rw [hI, neg_smul, ← smul_neg, neg_sub]

theorem matrixRe_add_I_smul_matrixIm (M : Matrix D D ℂ) :
    matrixRe M + Complex.I • matrixIm M = M := by
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, matrixRe_apply, matrixIm_apply]
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  field_simp [hI]; ring

@[simp]
theorem matrixRe_of_isHermitian {M : Matrix D D ℂ} (hM : M.IsHermitian) : matrixRe M = M := by
  ext i j; simp only [matrixRe_apply, ← conjTranspose_apply, hM.eq]; ring

@[simp]
theorem matrixIm_of_isHermitian {M : Matrix D D ℂ} (hM : M.IsHermitian) : matrixIm M = 0 := by
  rw [matrixIm_def, hM.eq, sub_self, smul_zero]

theorem matrixRe_zero : matrixRe (0 : Matrix D D ℂ) = 0 := by rw [matrixRe_def]; simp

theorem matrixIm_zero : matrixIm (0 : Matrix D D ℂ) = 0 := by rw [matrixIm_def]; simp

theorem matrixRe_neg (M : Matrix D D ℂ) : matrixRe (-M) = -matrixRe M := by
  rw [matrixRe_def, matrixRe_def, conjTranspose_neg, ← neg_add, smul_neg]

theorem matrixIm_neg (M : Matrix D D ℂ) : matrixIm (-M) = -matrixIm M := by
  rw [matrixIm_def, matrixIm_def, conjTranspose_neg, neg_sub_neg, ← neg_sub, smul_neg]

theorem matrixRe_add (M N : Matrix D D ℂ) : matrixRe (M + N) = matrixRe M + matrixRe N := by
  rw [matrixRe_def, matrixRe_def, matrixRe_def, conjTranspose_add, add_add_add_comm, smul_add]

theorem matrixIm_add (M N : Matrix D D ℂ) : matrixIm (M + N) = matrixIm M + matrixIm N := by
  rw [matrixIm_def, matrixIm_def, matrixIm_def, conjTranspose_add, add_sub_add_comm, smul_add]

theorem matrixRe_smul_real (c : ℝ) (M : Matrix D D ℂ) : matrixRe (c • M) = c • matrixRe M := by
  rw [← algebraMap_smul ℂ c M, ← algebraMap_smul ℂ c (matrixRe M), matrixRe_def, matrixRe_def,
    conjTranspose_smul]
  have hc : star (algebraMap ℝ ℂ c) = algebraMap ℝ ℂ c := Complex.conj_ofReal c
  rw [hc, ← smul_add, smul_comm]

theorem matrixIm_smul_real (c : ℝ) (M : Matrix D D ℂ) : matrixIm (c • M) = c • matrixIm M := by
  rw [← algebraMap_smul ℂ c M, ← algebraMap_smul ℂ c (matrixIm M), matrixIm_def, matrixIm_def,
    conjTranspose_smul]
  have hc : star (algebraMap ℝ ℂ c) = algebraMap ℝ ℂ c := Complex.conj_ofReal c
  rw [hc, ← smul_sub, smul_comm]

end CartesianDecomposition

section TotalVariationNorm

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- For Hermitian `H`, `re (H⁺ + H⁻).trace` equals `H.traceNorm`. -/
theorem re_trace_posSemidefPart_add_neg {H : Matrix D D ℂ} (hH : H.IsHermitian) :
    RCLike.re (hH.posSemidefPart + hH.neg.posSemidefPart).trace = H.traceNorm := by
  have htr : RCLike.re hH.posSemidefPart.trace = ∑ i, max (hH.eigenvalues i) 0 := by
    rw [← Matrix.posPartTrace_eq hH, hH.posPartTrace_eq_sum_eigenvalues]
  have htrH : RCLike.re H.trace = ∑ i, hH.eigenvalues i := by
    rw [hH.trace_eq_sum_eigenvalues]; simp
  rw [← hH.posSemidefPart_sub_self, trace_add, trace_sub, map_add, map_sub, htr, htrH,
    hH.traceNorm_eq_sum_abs_eigenvalues, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases le_total 0 (hH.eigenvalues i) with hi | hi
  · rw [max_eq_left hi, abs_of_nonneg hi]; ring
  · rw [max_eq_right hi, abs_of_nonpos hi]; ring

/-- Quantum total variation norm $\|M\|_{\mathrm{TV}} = \mathrm{Tr}(\Re(M)_+ + \Re(M)_-) +
\mathrm{Tr}(\Im(M)_+ + \Im(M)_-)$ on `Matrix D D ℂ`. -/
noncomputable def matrixTVNorm (M : Matrix D D ℂ) : ℝ :=
  RCLike.re ((isHermitian_matrixRe M).posSemidefPart +
      (isHermitian_matrixRe M).neg.posSemidefPart).trace +
    RCLike.re ((isHermitian_matrixIm M).posSemidefPart +
      (isHermitian_matrixIm M).neg.posSemidefPart).trace

theorem matrixTVNorm_def (M : Matrix D D ℂ) :
    matrixTVNorm M =
      RCLike.re ((isHermitian_matrixRe M).posSemidefPart +
          (isHermitian_matrixRe M).neg.posSemidefPart).trace +
        RCLike.re ((isHermitian_matrixIm M).posSemidefPart +
          (isHermitian_matrixIm M).neg.posSemidefPart).trace := by rfl

theorem matrixTVNorm_eq_traceNorm_re_add_im (M : Matrix D D ℂ) :
    matrixTVNorm M = (matrixRe M).traceNorm + (matrixIm M).traceNorm := by
  rw [matrixTVNorm_def, re_trace_posSemidefPart_add_neg, re_trace_posSemidefPart_add_neg]

theorem IsHermitian.matrixTVNorm_eq_traceNorm {M : Matrix D D ℂ} (hM : M.IsHermitian) :
    matrixTVNorm M = M.traceNorm := by
  rw [matrixTVNorm_eq_traceNorm_re_add_im, matrixRe_of_isHermitian hM,
    matrixIm_of_isHermitian hM, Matrix.traceNorm_zero, add_zero]

@[simp]
theorem matrixTVNorm_zero : matrixTVNorm (0 : Matrix D D ℂ) = 0 := by
  rw [matrixTVNorm_eq_traceNorm_re_add_im, matrixRe_zero, matrixIm_zero, Matrix.traceNorm_zero,
    add_zero]

theorem matrixTVNorm_nonneg (M : Matrix D D ℂ) : 0 ≤ matrixTVNorm M := by
  rw [matrixTVNorm_eq_traceNorm_re_add_im]
  exact add_nonneg (Matrix.traceNorm_nonneg _) (Matrix.traceNorm_nonneg _)

@[simp]
theorem matrixTVNorm_eq_zero_iff {M : Matrix D D ℂ} : matrixTVNorm M = 0 ↔ M = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ matrixTVNorm_zero⟩
  rw [matrixTVNorm_eq_traceNorm_re_add_im] at h
  have hre_nn := Matrix.traceNorm_nonneg (matrixRe M)
  have him_nn := Matrix.traceNorm_nonneg (matrixIm M)
  have hre : matrixRe M = 0 := Matrix.traceNorm_eq_zero_iff.mp (by linarith)
  have him : matrixIm M = 0 := Matrix.traceNorm_eq_zero_iff.mp (by linarith)
  rw [← matrixRe_add_I_smul_matrixIm M, hre, him, smul_zero, add_zero]

@[simp]
theorem matrixTVNorm_neg (M : Matrix D D ℂ) : matrixTVNorm (-M) = matrixTVNorm M := by
  rw [matrixTVNorm_eq_traceNorm_re_add_im, matrixRe_neg, matrixIm_neg, Matrix.traceNorm_neg,
    Matrix.traceNorm_neg, ← matrixTVNorm_eq_traceNorm_re_add_im]

theorem matrixTVNorm_smul_real (c : ℝ) (M : Matrix D D ℂ) :
    matrixTVNorm (c • M) = |c| * matrixTVNorm M := by
  have hc : ∀ X : Matrix D D ℂ, (c • X).traceNorm = |c| * X.traceNorm := fun X ↦ by
    rw [← algebraMap_smul ℂ c X, Matrix.traceNorm_smul]
    simp
  rw [matrixTVNorm_eq_traceNorm_re_add_im, matrixRe_smul_real, matrixIm_smul_real, hc, hc,
    ← mul_add, ← matrixTVNorm_eq_traceNorm_re_add_im]

theorem matrixTVNorm_add_le (M N : Matrix D D ℂ) :
    matrixTVNorm (M + N) ≤ matrixTVNorm M + matrixTVNorm N := by
  rw [matrixTVNorm_eq_traceNorm_re_add_im, matrixTVNorm_eq_traceNorm_re_add_im,
    matrixTVNorm_eq_traceNorm_re_add_im, matrixRe_add, matrixIm_add]
  linarith [Matrix.traceNorm_add_le (matrixRe M) (matrixRe N),
    Matrix.traceNorm_add_le (matrixIm M) (matrixIm N)]

theorem matrixTVNorm_sub_le (M N : Matrix D D ℂ) :
    matrixTVNorm (M - N) ≤ matrixTVNorm M + matrixTVNorm N := by
  simpa [sub_eq_add_neg] using matrixTVNorm_add_le M (-N)

/-- Real vector space norm properties of `matrixTVNorm` on `Matrix D D ℂ`. -/
theorem isRealNorm_matrixTVNorm :
    (∀ M : Matrix D D ℂ, 0 ≤ matrixTVNorm M) ∧
      (∀ M : Matrix D D ℂ, matrixTVNorm M = 0 ↔ M = 0) ∧
      (∀ (c : ℝ) (M : Matrix D D ℂ), matrixTVNorm (c • M) = |c| * matrixTVNorm M) ∧
      (∀ M N : Matrix D D ℂ, matrixTVNorm (M + N) ≤ matrixTVNorm M + matrixTVNorm N) :=
  ⟨matrixTVNorm_nonneg, fun _ ↦ matrixTVNorm_eq_zero_iff, matrixTVNorm_smul_real,
    matrixTVNorm_add_le⟩

omit [DecidableEq D] in
private theorem norm_apply_le_traceNorm_of_posSemidef
    {P : Matrix D D ℂ} (hP : P.PosSemidef) (i j : D) : ‖P i j‖ ≤ P.traceNorm := by
  classical
  rcases Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hP with ⟨B, rfl⟩
  have hterm : ∀ z : ℂ, (star z * z).re = ‖z‖ ^ 2 := fun z ↦ by
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hdiag : ∀ a : D, RCLike.re ((Bᴴ * B) a a) = ∑ k : D, ‖B k a‖ ^ 2 := fun a ↦ by
    rw [Matrix.mul_apply, RCLike.re_eq_complex_re, Complex.re_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [conjTranspose_apply]
      exact hterm (B k a)
  have hle_tr : ∀ a : D, (∑ k : D, ‖B k a‖ ^ 2) ≤ (Bᴴ * B).traceNorm := fun a ↦ by
    rw [hP.traceNorm_eq_re_trace]
    have htr : RCLike.re (Bᴴ * B).trace = ∑ b : D, ∑ k : D, ‖B k b‖ ^ 2 := by
      simp [Matrix.trace, hdiag]
    rw [htr]
    exact Finset.single_le_sum (f := fun b : D ↦ ∑ k : D, ‖B k b‖ ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ a)
  have h2 : 2 * ‖(Bᴴ * B) i j‖ ≤ (∑ k : D, ‖B k i‖ ^ 2) + ∑ k : D, ‖B k j‖ ^ 2 := by
    calc
      2 * ‖(Bᴴ * B) i j‖ ≤ 2 * ∑ k : D, ‖star (B k i) * B k j‖ := by
        rw [Matrix.mul_apply]
        exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ = ∑ k : D, 2 * (‖B k i‖ * ‖B k j‖) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [norm_mul, norm_star]
      _ ≤ ∑ k : D, (‖B k i‖ ^ 2 + ‖B k j‖ ^ 2) :=
        Finset.sum_le_sum fun k _ ↦ by nlinarith [sq_nonneg (‖B k i‖ - ‖B k j‖)]
      _ = (∑ k : D, ‖B k i‖ ^ 2) + ∑ k : D, ‖B k j‖ ^ 2 := Finset.sum_add_distrib
  linarith [hle_tr i, hle_tr j]

/-- Entrywise modulus bound in terms of `matrixTVNorm`. -/
theorem norm_apply_le_matrixTVNorm (M : Matrix D D ℂ) (i j : D) :
    ‖M i j‖ ≤ matrixTVNorm M := by
  have hherm : ∀ {H : Matrix D D ℂ} (hH : H.IsHermitian), ‖H i j‖ ≤ H.traceNorm := by
    intro H hH
    have h1 := norm_apply_le_traceNorm_of_posSemidef hH.posSemidef_posSemidefPart i j
    have h2 := norm_apply_le_traceNorm_of_posSemidef hH.neg.posSemidef_posSemidefPart i j
    have hsum : hH.posSemidefPart.traceNorm + hH.neg.posSemidefPart.traceNorm = H.traceNorm := by
      rw [hH.posSemidef_posSemidefPart.traceNorm_eq_re_trace,
        hH.neg.posSemidef_posSemidefPart.traceNorm_eq_re_trace, ← map_add, ← trace_add,
        re_trace_posSemidefPart_add_neg hH]
    have hij : H i j = hH.posSemidefPart i j - hH.neg.posSemidefPart i j := by
      rw [← Matrix.sub_apply, hH.posSemidefPart_sub_neg]
    linarith [hij ▸ norm_sub_le (hH.posSemidefPart i j) (hH.neg.posSemidefPart i j)]
  have hij : M i j = matrixRe M i j + Complex.I * matrixIm M i j := by
    conv_lhs => rw [← matrixRe_add_I_smul_matrixIm M]
    simp [Matrix.add_apply, Matrix.smul_apply]
  have htri : ‖M i j‖ ≤ ‖matrixRe M i j‖ + ‖matrixIm M i j‖ := by
    rw [hij]
    simpa using norm_add_le (matrixRe M i j) (Complex.I * matrixIm M i j)
  rw [matrixTVNorm_eq_traceNorm_re_add_im]
  linarith [hherm (isHermitian_matrixRe M), hherm (isHermitian_matrixIm M)]

end TotalVariationNorm

/-! ### 3. Pure-Vector Projections and Markov–Dobrushin Lower Bounds -/

/-- The rank-one operator $\xi \xi^\dagger$ associated to $\xi \in \mathbb{C}^D$. -/
def unitVecProj {D : Type*} (ξ : EuclideanSpace ℂ D) : Matrix D D ℂ :=
  Matrix.of fun i j ↦ ξ.ofLp i * star (ξ.ofLp j)

theorem unitVecProj_def {D : Type*} (ξ : EuclideanSpace ℂ D) :
    unitVecProj ξ = Matrix.of fun i j ↦ ξ.ofLp i * star (ξ.ofLp j) := by rfl

@[simp]
theorem unitVecProj_apply {D : Type*} (ξ : EuclideanSpace ℂ D) (i j : D) :
    unitVecProj ξ i j = ξ.ofLp i * star (ξ.ofLp j) := by rfl

theorem isHermitian_unitVecProj {D : Type*} (ξ : EuclideanSpace ℂ D) :
    (unitVecProj ξ).IsHermitian := by ext i j; simp [mul_comm]

theorem posSemidef_unitVecProj {D : Type*} [Finite D] (ξ : EuclideanSpace ℂ D) :
    (unitVecProj ξ).PosSemidef := by
  have : Fintype D := Fintype.ofFinite D
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_unitVecProj ξ) fun x ↦ ?_
  let z : ℂ := ∑ i : D, star (x i) * ξ.ofLp i
  have hEq : star x ⬝ᵥ (unitVecProj ξ *ᵥ x) = z * star z := by
    simp only [z, dotProduct, mulVec, unitVecProj_apply, Pi.star_apply, Finset.mul_sum,
      Finset.sum_mul, star_sum, star_mul', star_star]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hEq]
  exact mul_star_self_nonneg z

section MarkovDobrushinDefs

variable {D : Type*} [Fintype D]

theorem trace_unitVecProj (ξ : EuclideanSpace ℂ D) :
    (unitVecProj ξ).trace = ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
  have hnorm : ‖ξ‖ ^ 2 = ∑ i : D, ‖ξ.ofLp i‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  rw [hnorm]
  simp [Matrix.trace, unitVecProj_apply, Complex.mul_conj']

theorem isDensityMatrix_unitVecProj {ξ : EuclideanSpace ℂ D} (hξ : ‖ξ‖ = 1) :
    (unitVecProj ξ).IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff, trace_unitVecProj, hξ]
  exact ⟨posSemidef_unitVecProj ξ, by simp⟩

/-- A matrix `K` is a *Markov–Dobrushin Loewner lower bound* for `Φ` if $K \ge 0$ and
$K \le \Phi(\xi\xi^\dagger)$ for all unit vectors $\xi$. -/
def IsMarkovDobrushinLowerBound (Φ : Matrix D D ℂ →ₗ[ℂ] Matrix D D ℂ)
    (K : Matrix D D ℂ) : Prop :=
  K.PosSemidef ∧ ∀ ξ : EuclideanSpace ℂ D, ‖ξ‖ = 1 → (Φ (unitVecProj ξ) - K).PosSemidef

theorem isMarkovDobrushinLowerBound_def (Φ : Matrix D D ℂ →ₗ[ℂ] Matrix D D ℂ)
    (K : Matrix D D ℂ) :
    IsMarkovDobrushinLowerBound Φ K =
      (K.PosSemidef ∧ ∀ ξ : EuclideanSpace ℂ D, ‖ξ‖ = 1 →
        (Φ (unitVecProj ξ) - K).PosSemidef) := by rfl

@[simp]
theorem isMarkovDobrushinLowerBound_iff {Φ : Matrix D D ℂ →ₗ[ℂ] Matrix D D ℂ}
    {K : Matrix D D ℂ} :
    IsMarkovDobrushinLowerBound Φ K ↔
      K.PosSemidef ∧ ∀ ξ : EuclideanSpace ℂ D, ‖ξ‖ = 1 →
        (Φ (unitVecProj ξ) - K).PosSemidef := by rfl

/-- Greatest Hermitian Loewner lower bound `κ` of $\{\Phi(\xi\xi^\dagger) : \|\xi\| = 1\}$. -/
def IsMarkovDobrushinOperatorInf (Φ : Matrix D D ℂ →ₗ[ℂ] Matrix D D ℂ)
    (κ : Matrix D D ℂ) : Prop :=
  κ.IsHermitian ∧ (∀ ξ : EuclideanSpace ℂ D, ‖ξ‖ = 1 → (Φ (unitVecProj ξ) - κ).PosSemidef) ∧
    ∀ B : Matrix D D ℂ, B.IsHermitian →
      (∀ ξ : EuclideanSpace ℂ D, ‖ξ‖ = 1 → (Φ (unitVecProj ξ) - B).PosSemidef) →
        (κ - B).PosSemidef

theorem isMarkovDobrushinOperatorInf_def (Φ : Matrix D D ℂ →ₗ[ℂ] Matrix D D ℂ)
    (κ : Matrix D D ℂ) :
    IsMarkovDobrushinOperatorInf Φ κ =
      (κ.IsHermitian ∧
        (∀ ξ : EuclideanSpace ℂ D, ‖ξ‖ = 1 → (Φ (unitVecProj ξ) - κ).PosSemidef) ∧
        ∀ B : Matrix D D ℂ, B.IsHermitian →
          (∀ ξ : EuclideanSpace ℂ D, ‖ξ‖ = 1 → (Φ (unitVecProj ξ) - B).PosSemidef) →
            (κ - B).PosSemidef) := by rfl

@[simp]
theorem isMarkovDobrushinOperatorInf_iff {Φ : Matrix D D ℂ →ₗ[ℂ] Matrix D D ℂ}
    {κ : Matrix D D ℂ} :
    IsMarkovDobrushinOperatorInf Φ κ ↔
      κ.IsHermitian ∧
        (∀ ξ : EuclideanSpace ℂ D, ‖ξ‖ = 1 → (Φ (unitVecProj ξ) - κ).PosSemidef) ∧
        ∀ B : Matrix D D ℂ, B.IsHermitian →
          (∀ ξ : EuclideanSpace ℂ D, ‖ξ‖ = 1 → (Φ (unitVecProj ξ) - B).PosSemidef) →
            (κ - B).PosSemidef := by rfl

theorem isMarkovDobrushinLowerBound_zero {Φ : Matrix D D ℂ →ₗ[ℂ] Matrix D D ℂ}
    (hΦ : IsPositiveMap Φ) : IsMarkovDobrushinLowerBound Φ 0 :=
  ⟨PosSemidef.zero, fun ξ _ ↦ by simpa using hΦ (posSemidef_unitVecProj ξ)⟩

theorem IsMarkovDobrushinOperatorInf.isMarkovDobrushinLowerBound
    {Φ : Matrix D D ℂ →ₗ[ℂ] Matrix D D ℂ} {κ : Matrix D D ℂ}
    (hκ : IsMarkovDobrushinOperatorInf Φ κ) (hΦ : IsPositiveMap Φ) :
    IsMarkovDobrushinLowerBound Φ κ :=
  ⟨by simpa using hκ.2.2 0 isHermitian_zero fun ξ _ ↦ by simpa using hΦ (posSemidef_unitVecProj ξ),
    hκ.2.1⟩

/-- Canonical scalar Markov–Dobrushin trace constant
$\sup\{\mathrm{Re}\,\mathrm{Tr}(K) : K \in \mathcal{L}_+(\Phi)\}$. -/
noncomputable def markovDobrushinTrace (Φ : Matrix D D ℂ →ₗ[ℂ] Matrix D D ℂ) : ℝ :=
  sSup ((fun K : Matrix D D ℂ ↦ RCLike.re K.trace) '' {K | IsMarkovDobrushinLowerBound Φ K})

theorem markovDobrushinTrace_def (Φ : Matrix D D ℂ →ₗ[ℂ] Matrix D D ℂ) :
    markovDobrushinTrace Φ =
      sSup ((fun K : Matrix D D ℂ ↦ RCLike.re K.trace) ''
        {K | IsMarkovDobrushinLowerBound Φ K}) := by rfl

private theorem posSemidef_re_trace_nonneg {P : Matrix D D ℂ} (hP : P.PosSemidef) :
    0 ≤ RCLike.re P.trace := by
  rw [← hP.traceNorm_eq_re_trace]; exact Matrix.traceNorm_nonneg P

theorem re_trace_le_one_of_isMarkovDobrushinLowerBound [Nonempty D]
    {Φ : Matrix D D ℂ →ₗ[ℂ] Matrix D D ℂ} (hΦ : IsQuantumChannel Φ)
    {K : Matrix D D ℂ} (hK : IsMarkovDobrushinLowerBound Φ K) : RCLike.re K.trace ≤ 1 := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty D›
  let ξ : EuclideanSpace ℂ D := EuclideanSpace.single i₀ (1 : ℂ)
  have hξ : ‖ξ‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := D)).1 i₀
  have hnn := posSemidef_re_trace_nonneg (hK.2 ξ hξ)
  have htr : (Φ (unitVecProj ξ)).trace = 1 := by
    rw [hΦ.isTracePreservingMap, (isDensityMatrix_unitVecProj hξ).trace]
  rw [trace_sub, map_sub, htr] at hnn
  simp only [RCLike.re_eq_complex_re, Complex.one_re, sub_nonneg] at hnn ⊢
  exact hnn

theorem bddAbove_markovDobrushinTrace [Nonempty D]
    {Φ : Matrix D D ℂ →ₗ[ℂ] Matrix D D ℂ} (hΦ : IsQuantumChannel Φ) :
    BddAbove ((fun K : Matrix D D ℂ ↦ RCLike.re K.trace) ''
      {K | IsMarkovDobrushinLowerBound Φ K}) :=
  ⟨1, by rintro _ ⟨K, hK, rfl⟩; exact re_trace_le_one_of_isMarkovDobrushinLowerBound hΦ hK⟩

theorem markovDobrushinTrace_nonneg (Φ : Matrix D D ℂ →ₗ[ℂ] Matrix D D ℂ) :
    0 ≤ markovDobrushinTrace Φ := by
  rw [markovDobrushinTrace_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨K, hK, rfl⟩; exact posSemidef_re_trace_nonneg hK.1

theorem markovDobrushinTrace_le_one [Nonempty D]
    {Φ : Matrix D D ℂ →ₗ[ℂ] Matrix D D ℂ} (hΦ : IsQuantumChannel Φ) :
    markovDobrushinTrace Φ ≤ 1 := by
  rw [markovDobrushinTrace_def]
  refine csSup_le ⟨0, ⟨0, isMarkovDobrushinLowerBound_zero hΦ.isPositiveMap, by simp⟩⟩ ?_
  rintro _ ⟨K, hK, rfl⟩; exact re_trace_le_one_of_isMarkovDobrushinLowerBound hΦ hK

theorem IsMarkovDobrushinOperatorInf.re_trace_eq_markovDobrushinTrace
    {Φ : Matrix D D ℂ →ₗ[ℂ] Matrix D D ℂ} {κ : Matrix D D ℂ}
    (hκ : IsMarkovDobrushinOperatorInf Φ κ) (hΦ : IsPositiveMap Φ) :
    RCLike.re κ.trace = markovDobrushinTrace Φ := by
  symm; rw [markovDobrushinTrace_def]
  refine IsGreatest.csSup_eq ⟨⟨κ, hκ.isMarkovDobrushinLowerBound hΦ, rfl⟩, ?_⟩
  rintro _ ⟨K, hK, rfl⟩
  have hdiff := posSemidef_re_trace_nonneg (hκ.2.2 K hK.1.isHermitian hK.2)
  rw [trace_sub, map_sub] at hdiff; linarith

theorem markovDobrushinTrace_pos_iff [Nonempty D]
    {Φ : Matrix D D ℂ →ₗ[ℂ] Matrix D D ℂ} (hΦ : IsQuantumChannel Φ) :
    0 < markovDobrushinTrace Φ ↔ ∃ K, IsMarkovDobrushinLowerBound Φ K ∧ K ≠ 0 := by
  have h0 : (0 : ℝ) ∈ (fun K : Matrix D D ℂ ↦ RCLike.re K.trace) ''
      {K | IsMarkovDobrushinLowerBound Φ K} :=
    ⟨0, isMarkovDobrushinLowerBound_zero hΦ.isPositiveMap, by simp⟩
  refine ⟨fun hpos ↦ ?_, ?_⟩
  · rw [markovDobrushinTrace_def,
      lt_csSup_iff (bddAbove_markovDobrushinTrace hΦ) ⟨0, h0⟩] at hpos
    rcases hpos with ⟨_, ⟨K, hK, rfl⟩, htr⟩
    exact ⟨K, hK, fun hZ ↦ by simp [hZ] at htr⟩
  · rintro ⟨K, hK, hKne⟩
    have htr : 0 < RCLike.re K.trace := hK.1.re_trace_pos_of_ne_zero hKne
    have hle : RCLike.re K.trace ≤ markovDobrushinTrace Φ := by
      rw [markovDobrushinTrace_def]
      exact le_csSup (bddAbove_markovDobrushinTrace hΦ) ⟨K, hK, rfl⟩
    linarith

theorem markovDobrushinTrace_pos_of_posDef_lowerBound [Nonempty D]
    {Φ : Matrix D D ℂ →ₗ[ℂ] Matrix D D ℂ} (hΦ : IsQuantumChannel Φ)
    {K : Matrix D D ℂ} (hK : IsMarkovDobrushinLowerBound Φ K) (hKpd : K.PosDef) :
    0 < markovDobrushinTrace Φ := by
  classical
  rw [markovDobrushinTrace_pos_iff hΦ]
  obtain ⟨i₀⟩ := ‹Nonempty D›
  refine ⟨K, hK, fun hzero ↦ ?_⟩
  have hne : (Pi.single i₀ (1 : ℂ) : D → ℂ) ≠ 0 := fun h ↦ by
    simpa using congr_fun h i₀
  have hpos := hKpd.dotProduct_mulVec_pos hne
  simp [hzero] at hpos

end MarkovDobrushinDefs

/-! ### 4. Quantum Markov–Dobrushin Inequality and Exponential Convergence -/

private theorem posSemidef_sum {D ι : Type*} (s : Finset ι) {f : ι → Matrix D D ℂ}
    (hf : ∀ i ∈ s, (f i).PosSemidef) : (∑ i ∈ s, f i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [PosSemidef.zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- Spectral convexity extension: any Markov–Dobrushin lower bound `K` satisfies
$K \le \Phi(\rho)$ for all density matrices `ρ`. -/
theorem posSemidef_apply_sub_of_lowerBound {D : Type*} [Fintype D]
    {Φ : Matrix D D ℂ →ₗ[ℂ] Matrix D D ℂ} {K : Matrix D D ℂ}
    (hK : IsMarkovDobrushinLowerBound Φ K) {ρ : Matrix D D ℂ} (hρ : ρ.IsDensityMatrix) :
    (Φ ρ - K).PosSemidef := by
  classical
  have hH := hρ.isHermitian
  have hspec : ρ = ∑ k : D, (hH.eigenvalues k : ℝ) • unitVecProj (hH.eigenvectorBasis k) := by
    ext i j
    conv_lhs => rw [hH.spectral_theorem]
    simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.star_eq_conjTranspose,
      conjTranspose_apply, IsHermitian.eigenvectorUnitary_apply, Matrix.sum_apply,
      Matrix.smul_apply, Complex.real_smul, unitVecProj_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsum1 : ∑ k : D, hH.eigenvalues k = 1 := by
    have htr := hρ.re_trace; rw [hH.trace_eq_sum_eigenvalues] at htr; simpa using htr
  have hKsum : K = ∑ k : D, (hH.eigenvalues k : ℝ) • K := by
    rw [← Finset.sum_smul, hsum1, one_smul]
  have hΦρ : Φ ρ = ∑ k : D, (hH.eigenvalues k : ℝ) • Φ (unitVecProj (hH.eigenvectorBasis k)) := by
    conv_lhs => rw [hspec]
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [← algebraMap_smul ℂ (hH.eigenvalues k), map_smul, algebraMap_smul]
  rw [hΦρ, hKsum, ← Finset.sum_sub_distrib]
  refine posSemidef_sum Finset.univ fun k _ ↦ ?_
  rw [← smul_sub]
  exact (hK.2 (hH.eigenvectorBasis k) (hH.eigenvectorBasis.norm_eq_one k)).smul
    (hρ.posSemidef.eigenvalues_nonneg k)

private theorem posSemidef_trace_eq_ofReal_re {D : Type*} [Fintype D] {P : Matrix D D ℂ}
    (hP : P.PosSemidef) : P.trace = ((RCLike.re P.trace : ℝ) : ℂ) := by
  have hconj : star P.trace = P.trace := by rw [← Matrix.trace_conjTranspose, hP.isHermitian.eq]
  apply Complex.ext
  · simp
  · have him := congr_arg Complex.im hconj; simp at him ⊢; linarith

private theorem tendsto_sum_atTop {ι α : Type*} [TopologicalSpace α] [AddCommMonoid α]
    [ContinuousAdd α] (s : Finset ι) {f : ι → ℕ → α} {g : ι → α}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (g i))) :
    Filter.Tendsto (fun n ↦ ∑ i ∈ s, f i n) Filter.atTop (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private theorem isDensityMatrix_of_tendsto {D : Type*} [Fintype D] {a : ℕ → Matrix D D ℂ}
    {ρ_star : Matrix D D ℂ} (ha : ∀ n, (a n).IsDensityMatrix)
    (hlim : Filter.Tendsto a Filter.atTop (nhds ρ_star)) : ρ_star.IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff]
  have hentry : ∀ i j : D, Filter.Tendsto (fun n ↦ a n i j) Filter.atTop (nhds (ρ_star i j)) :=
    fun i j ↦ (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlim i)) j
  have hHerm : ρ_star.IsHermitian := by
    ext i j
    have h1 := (continuous_star.tendsto _).comp (hentry j i)
    have h2 : (fun n ↦ star (a n j i)) = fun n ↦ a n i j :=
      funext fun n ↦ congr_fun (congr_fun (ha n).isHermitian.eq i) j
    exact tendsto_nhds_unique (h2 ▸ h1) (hentry i j)
  refine ⟨PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun v ↦ ?_, ?_⟩
  · have hquad : Filter.Tendsto (fun n ↦ star v ⬝ᵥ (a n *ᵥ v)) Filter.atTop
        (nhds (star v ⬝ᵥ (ρ_star *ᵥ v))) := by
      simp only [dotProduct, mulVec]
      refine tendsto_sum_atTop _ fun i _ ↦ Filter.Tendsto.const_mul _ ?_
      exact tendsto_sum_atTop _ fun j _ ↦ (hentry i j).mul_const _
    have hre := (Complex.continuous_re.tendsto _).comp hquad
    have him := (Complex.continuous_im.tendsto _).comp hquad
    have hnn := fun n ↦ RCLike.nonneg_iff.mp ((ha n).posSemidef.dotProduct_mulVec_nonneg v)
    rw [RCLike.nonneg_iff]
    refine ⟨?_, ?_⟩
    · exact ge_of_tendsto hre (Filter.Eventually.of_forall fun n ↦ by simpa using (hnn n).1)
    · have him0 : Complex.im ∘ (fun n : ℕ ↦ star v ⬝ᵥ (a n *ᵥ v)) = fun _ ↦ 0 :=
        funext fun n ↦ (hnn n).2
      exact tendsto_nhds_unique (him0 ▸ him) tendsto_const_nhds
  · have htr := tendsto_sum_atTop Finset.univ fun i _ ↦ hentry i i
    have htr1 : (fun n ↦ ∑ i : D, a n i i) = fun _ ↦ (1 : ℂ) := funext fun n ↦ (ha n).trace
    exact tendsto_nhds_unique (htr1 ▸ htr) tendsto_const_nhds

/-- Logarithmic Markov–Dobrushin convergence rate parameter
$\theta_\Phi = -\ln(1 - \mathrm{markovDobrushinTrace}(\Phi))$. -/
noncomputable def markovDobrushinRate {D : Type*} [Fintype D]
    (Φ : Matrix D D ℂ →ₗ[ℂ] Matrix D D ℂ) : ℝ :=
  -Real.log (1 - markovDobrushinTrace Φ)

theorem markovDobrushinRate_def {D : Type*} [Fintype D]
    (Φ : Matrix D D ℂ →ₗ[ℂ] Matrix D D ℂ) :
    markovDobrushinRate Φ = -Real.log (1 - markovDobrushinTrace Φ) := by rfl

theorem markovDobrushinRate_pos {D : Type*} [Fintype D]
    {Φ : Matrix D D ℂ →ₗ[ℂ] Matrix D D ℂ}
    (hpos : 0 < markovDobrushinTrace Φ) (hlt : markovDobrushinTrace Φ < 1) :
    0 < markovDobrushinRate Φ := by
  rw [markovDobrushinRate_def, Left.neg_pos_iff]
  exact Real.log_neg (by linarith) (by linarith)

private theorem isQuantumChannel_pow {D : Type*} [Fintype D]
    {Φ : Matrix D D ℂ →ₗ[ℂ] Matrix D D ℂ}
    (hΦ : IsQuantumChannel Φ) (n : ℕ) : IsQuantumChannel (Φ ^ n) := by
  induction n with
  | zero => exact Matrix.IsQuantumChannel.id
  | succ n ih => rw [pow_succ']; exact hΦ.comp ih

section MarkovDobrushinContraction

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- Quantum Markov–Dobrushin contraction inequality for a Loewner lower bound `K`. -/
theorem matrixTVNorm_apply_sub_le_of_lowerBound
    {Φ : Matrix D D ℂ →ₗ[ℂ] Matrix D D ℂ} (hΦ : IsQuantumChannel Φ)
    {K : Matrix D D ℂ} (hK : IsMarkovDobrushinLowerBound Φ K)
    {ρ σ : Matrix D D ℂ} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    matrixTVNorm (Φ ρ - Φ σ) ≤ (1 - RCLike.re K.trace) * matrixTVNorm (ρ - σ) := by
  let Δ := ρ - σ
  have hΔ : Δ.IsHermitian := hρ.isHermitian.sub hσ.isHermitian
  let Δp := hΔ.posSemidefPart
  let Δm := hΔ.neg.posSemidefPart
  have hΔp : Δp.PosSemidef := hΔ.posSemidef_posSemidefPart
  have hΔm : Δm.PosSemidef := hΔ.neg.posSemidef_posSemidefPart
  have hsub : Δp - Δm = Δ := hΔ.posSemidefPart_sub_neg
  have htr_eq : Δp.trace = Δm.trace := by
    have h0 : (Δp - Δm).trace = 0 := by rw [hsub, trace_sub, hρ.trace, hσ.trace, sub_self]
    exact sub_eq_zero.mp (by rwa [trace_sub] at h0)
  let lam : ℝ := RCLike.re Δp.trace
  have hlam_m : RCLike.re Δm.trace = lam := by rw [← htr_eq]
  have hnormΔ : matrixTVNorm (ρ - σ) = 2 * lam := by
    change matrixTVNorm Δ = 2 * lam
    rw [IsHermitian.matrixTVNorm_eq_traceNorm hΔ, ← re_trace_posSemidefPart_add_neg hΔ,
      trace_add, map_add]
    change lam + RCLike.re Δm.trace = 2 * lam
    rw [hlam_m]; ring
  rcases eq_or_lt_of_le (posSemidef_re_trace_nonneg hΔp) with hlam0 | hlam_pos
  · have hlam0' : lam = 0 := hlam0.symm
    have htv0 : matrixTVNorm (ρ - σ) = 0 := by rw [hnormΔ, hlam0', mul_zero]
    have hρσ : ρ = σ := sub_eq_zero.mp (matrixTVNorm_eq_zero_iff.mp htv0)
    simp [hρσ]
  · change 0 < lam at hlam_pos
    let τp : Matrix D D ℂ := ((lam⁻¹ : ℝ) : ℂ) • Δp
    let τm : Matrix D D ℂ := ((lam⁻¹ : ℝ) : ℂ) • Δm
    have hτp_psd : τp.PosSemidef := by
      have h := hΔp.smul (inv_nonneg.mpr hlam_pos.le)
      rwa [← algebraMap_smul ℂ lam⁻¹ Δp] at h
    have hτm_psd : τm.PosSemidef := by
      have h := hΔm.smul (inv_nonneg.mpr hlam_pos.le)
      rwa [← algebraMap_smul ℂ lam⁻¹ Δm] at h
    have hτp : τp.IsDensityMatrix := by
      rw [Matrix.isDensityMatrix_iff]
      refine ⟨hτp_psd, ?_⟩
      dsimp only [τp]
      rw [trace_smul, posSemidef_trace_eq_ofReal_re hΔp, smul_eq_mul]
      change ((lam⁻¹ : ℝ) : ℂ) * (lam : ℂ) = 1
      exact_mod_cast inv_mul_cancel₀ hlam_pos.ne'
    have hτm : τm.IsDensityMatrix := by
      rw [Matrix.isDensityMatrix_iff]
      refine ⟨hτm_psd, ?_⟩
      dsimp only [τm]
      rw [trace_smul, posSemidef_trace_eq_ofReal_re hΔm, hlam_m, smul_eq_mul]
      exact_mod_cast inv_mul_cancel₀ hlam_pos.ne'
    have hΔ_tau : ρ - σ = lam • (τp - τm) := by
      dsimp only [τp, τm]
      have hmul : (lam : ℂ) * ((lam⁻¹ : ℝ) : ℂ) = 1 := by
        exact_mod_cast mul_inv_cancel₀ hlam_pos.ne'
      rw [← smul_sub, ← algebraMap_smul ℂ lam, smul_smul, Complex.coe_algebraMap, hmul,
        one_smul]
      exact hsub.symm
    have hΦ_diff : Φ ρ - Φ σ = lam • ((Φ τp - K) - (Φ τm - K)) := by
      rw [← map_sub, hΔ_tau, ← algebraMap_smul ℂ lam (τp - τm), map_smul, algebraMap_smul,
        map_sub, sub_sub_sub_cancel_right]
    have hAp := posSemidef_apply_sub_of_lowerBound hK hτp
    have hAm := posSemidef_apply_sub_of_lowerBound hK hτm
    have hAp_tv : matrixTVNorm (Φ τp - K) = 1 - RCLike.re K.trace := by
      rw [IsHermitian.matrixTVNorm_eq_traceNorm hAp.isHermitian, hAp.traceNorm_eq_re_trace,
        trace_sub, map_sub, (hΦ.isDensityMatrix hτp).re_trace]
    have hAm_tv : matrixTVNorm (Φ τm - K) = 1 - RCLike.re K.trace := by
      rw [IsHermitian.matrixTVNorm_eq_traceNorm hAm.isHermitian, hAm.traceNorm_eq_re_trace,
        trace_sub, map_sub, (hΦ.isDensityMatrix hτm).re_trace]
    rw [hΦ_diff, matrixTVNorm_smul_real, abs_of_pos hlam_pos, hnormΔ]
    have htri := matrixTVNorm_sub_le (Φ τp - K) (Φ τm - K)
    rw [hAp_tv, hAm_tv] at htri; nlinarith

/-- Quantum Markov–Dobrushin contraction inequality for `markovDobrushinTrace Φ`. -/
theorem matrixTVNorm_apply_sub_le_markovDobrushin
    {Φ : Matrix D D ℂ →ₗ[ℂ] Matrix D D ℂ} (hΦ : IsQuantumChannel Φ)
    {ρ σ : Matrix D D ℂ} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    matrixTVNorm (Φ ρ - Φ σ) ≤ (1 - markovDobrushinTrace Φ) * matrixTVNorm (ρ - σ) := by
  have : Nonempty D := hρ.nonempty
  rcases eq_or_lt_of_le (matrixTVNorm_nonneg (ρ - σ)) with hd0 | hd_pos
  · have hρσ : ρ = σ := sub_eq_zero.mp (matrixTVNorm_eq_zero_iff.mp hd0.symm)
    simp [hρσ]
  · have hsup : markovDobrushinTrace Φ ≤ 1 - matrixTVNorm (Φ ρ - Φ σ) / matrixTVNorm (ρ - σ) := by
      rw [markovDobrushinTrace_def]
      refine csSup_le ⟨0, ⟨0, isMarkovDobrushinLowerBound_zero hΦ.isPositiveMap, by simp⟩⟩ ?_
      rintro _ ⟨K, hK, rfl⟩
      linarith [(div_le_iff₀ hd_pos).mpr (matrixTVNorm_apply_sub_le_of_lowerBound hΦ hK hρ hσ)]
    exact (div_le_iff₀ hd_pos).mp (by linarith)

private theorem matrixTVNorm_density_sub_le_two {ρ σ : Matrix D D ℂ}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) : matrixTVNorm (ρ - σ) ≤ 2 := by
  have h1 : matrixTVNorm ρ = 1 := by
    rw [IsHermitian.matrixTVNorm_eq_traceNorm hρ.isHermitian,
      hρ.posSemidef.traceNorm_eq_re_trace, hρ.re_trace]
  have h2 : matrixTVNorm σ = 1 := by
    rw [IsHermitian.matrixTVNorm_eq_traceNorm hσ.isHermitian,
      hσ.posSemidef.traceNorm_eq_re_trace, hσ.re_trace]
  linarith [matrixTVNorm_sub_le ρ σ]

/-- Iterated Markov–Dobrushin contraction along `Φ ^ n`. -/
theorem matrixTVNorm_pow_apply_sub_le_markovDobrushin
    {Φ : Matrix D D ℂ →ₗ[ℂ] Matrix D D ℂ} (hΦ : IsQuantumChannel Φ)
    {ρ σ : Matrix D D ℂ} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) (n : ℕ) :
    matrixTVNorm ((Φ ^ n) ρ - (Φ ^ n) σ) ≤
      (1 - markovDobrushinTrace Φ) ^ n * matrixTVNorm (ρ - σ) := by
  have : Nonempty D := hρ.nonempty
  have hq_nn : 0 ≤ 1 - markovDobrushinTrace Φ := sub_nonneg.mpr (markovDobrushinTrace_le_one hΦ)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, pow_succ']
    have hstep := matrixTVNorm_apply_sub_le_markovDobrushin hΦ
      ((isQuantumChannel_pow hΦ n).isDensityMatrix hρ)
      ((isQuantumChannel_pow hΦ n).isDensityMatrix hσ)
    linarith [mul_le_mul_of_nonneg_left ih hq_nn]

/-- Geometric convergence to the unique fixed point when `0 < markovDobrushinTrace Φ`. -/
theorem existsUnique_fixedPoint_and_pow_sub_le_of_markovDobrushinTrace_pos [Nonempty D]
    {Φ : Matrix D D ℂ →ₗ[ℂ] Matrix D D ℂ} (hΦ : IsQuantumChannel Φ)
    (hpos : 0 < markovDobrushinTrace Φ) :
    ∃! ρ_star : Matrix D D ℂ,
      (ρ_star.IsDensityMatrix ∧ Φ ρ_star = ρ_star) ∧
        ∀ ρ : Matrix D D ℂ, ρ.IsDensityMatrix → ∀ n : ℕ,
          matrixTVNorm ((Φ ^ n) ρ - ρ_star) ≤ 2 * (1 - markovDobrushinTrace Φ) ^ n := by
  have hmix : IsMixingChannel Φ := by
    let q : ℝ := 1 - markovDobrushinTrace Φ
    have hq_nn : 0 ≤ q := sub_nonneg.mpr (markovDobrushinTrace_le_one hΦ)
    have hq_lt : q < 1 := by linarith
    let ρ₀ : Matrix D D ℂ := (Fintype.card D : ℝ)⁻¹ • 1
    have hρ₀ : ρ₀.IsDensityMatrix := Matrix.isDensityMatrix_inv_card_smul_one
    let a : ℕ → Matrix D D ℂ := fun n ↦ (Φ ^ n) ρ₀
    have hbound : ∀ (ρ σ : Matrix D D ℂ), ρ.IsDensityMatrix → σ.IsDensityMatrix → ∀ n : ℕ,
        matrixTVNorm ((Φ ^ n) ρ - (Φ ^ n) σ) ≤ 2 * q ^ n := fun ρ σ hρ hσ n ↦ by
      have h1 := matrixTVNorm_pow_apply_sub_le_markovDobrushin hΦ hρ hσ n
      have h2 := mul_le_mul_of_nonneg_left (matrixTVNorm_density_sub_le_two hρ hσ)
        (pow_nonneg hq_nn n)
      linarith
    have hcauchy : ∀ i j : D, CauchySeq (fun n ↦ a n i j) := fun i j ↦ by
      refine cauchySeq_of_le_geometric q 2 hq_lt fun n ↦ ?_
      rw [dist_eq_norm]
      have han : a (n + 1) = (Φ ^ n) (Φ ρ₀) := by simp [a, pow_succ]
      calc
        ‖a n i j - a (n + 1) i j‖ ≤ matrixTVNorm (a n - a (n + 1)) :=
          norm_apply_le_matrixTVNorm (a n - a (n + 1)) i j
        _ = matrixTVNorm ((Φ ^ n) ρ₀ - (Φ ^ n) (Φ ρ₀)) := by rw [han]
        _ ≤ 2 * q ^ n := hbound ρ₀ (Φ ρ₀) hρ₀ (hΦ.isDensityMatrix hρ₀) n
    choose L hL using fun i j ↦ cauchySeq_tendsto_of_complete (hcauchy i j)
    let ρ_star : Matrix D D ℂ := Matrix.of L
    have ha_lim : Filter.Tendsto a Filter.atTop (nhds ρ_star) :=
      tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ hL i j
    have hρ_star := isDensityMatrix_of_tendsto
      (fun n ↦ (isQuantumChannel_pow hΦ n).isDensityMatrix hρ₀) ha_lim
    refine ⟨hΦ, ρ_star, hρ_star, fun ρ hρ ↦ ?_⟩
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    have hzero : Filter.Tendsto (fun n ↦ (2 : ℝ) * q ^ n) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt).const_mul 2
    have hdiff : Filter.Tendsto (fun n ↦ (Φ ^ n) ρ i j - a n i j) Filter.atTop (nhds 0) :=
      squeeze_zero_norm (fun n ↦ (norm_apply_le_matrixTVNorm ((Φ ^ n) ρ - a n) i j).trans
        (hbound ρ ρ₀ hρ hρ₀ n)) hzero
    simpa [ρ_star] using hdiff.add (hL i j)
  have herg := hmix.isErgodicChannel
  rw [isErgodicChannel_iff] at herg
  rcases herg with ⟨_, ρ_star, ⟨hρ_star, hfix⟩, huniq⟩
  refine ⟨ρ_star, ⟨⟨hρ_star, hfix⟩, fun ρ hρ n ↦ ?_⟩, fun σ hσ ↦ huniq σ hσ.1⟩
  have h1 := matrixTVNorm_pow_apply_sub_le_markovDobrushin hΦ hρ hρ_star n
  have hq_nn := pow_nonneg (sub_nonneg.mpr (markovDobrushinTrace_le_one hΦ)) n
  have h2 := mul_le_mul_of_nonneg_left (matrixTVNorm_density_sub_le_two hρ hρ_star) hq_nn
  rw [← pow_apply_eq_self_of_fixed hfix n]
  linarith

/-- Exponential convergence bound $\|\Phi^n(\rho) - \rho_*\|_{\mathrm{TV}} \le
2 e^{-n \theta_\Phi}$ with $\theta_\Phi > 0$ when $0 < \mathrm{markovDobrushinTrace}(\Phi) < 1$. -/
theorem existsUnique_fixedPoint_and_exp_rate_of_markovDobrushinTrace_pos_lt_one [Nonempty D]
    {Φ : Matrix D D ℂ →ₗ[ℂ] Matrix D D ℂ} (hΦ : IsQuantumChannel Φ)
    (hpos : 0 < markovDobrushinTrace Φ) (hlt : markovDobrushinTrace Φ < 1) :
    0 < markovDobrushinRate Φ ∧
      ∃! ρ_star : Matrix D D ℂ,
        (ρ_star.IsDensityMatrix ∧ Φ ρ_star = ρ_star) ∧
          ∀ ρ : Matrix D D ℂ, ρ.IsDensityMatrix → ∀ n : ℕ,
            matrixTVNorm ((Φ ^ n) ρ - ρ_star) ≤
              2 * Real.exp (-(n : ℝ) * markovDobrushinRate Φ) := by
  refine ⟨markovDobrushinRate_pos hpos hlt, ?_⟩
  rcases existsUnique_fixedPoint_and_pow_sub_le_of_markovDobrushinTrace_pos hΦ hpos with
    ⟨ρ_star, ⟨hfix, hgeom⟩, huniq⟩
  have hq_pos : 0 < 1 - markovDobrushinTrace Φ := by linarith
  have hexp : ∀ n : ℕ,
      (1 - markovDobrushinTrace Φ) ^ n = Real.exp (-(n : ℝ) * markovDobrushinRate Φ) := fun n ↦ by
    have hmul : -(n : ℝ) * markovDobrushinRate Φ =
        (n : ℝ) * Real.log (1 - markovDobrushinTrace Φ) := by rw [markovDobrushinRate_def]; ring
    rw [hmul, Real.exp_nat_mul, Real.exp_log hq_pos]
  exact ⟨ρ_star, ⟨hfix, fun ρ hρ n ↦ hexp n ▸ hgeom ρ hρ n⟩,
    fun y hy ↦ huniq y ⟨hy.1, fun ρ hρ n ↦ (hexp n).symm ▸ hy.2 ρ hρ n⟩⟩

end MarkovDobrushinContraction

section MarkovDobrushinConvergence

variable {D : Type*} [Fintype D]

/-- Every quantum channel on a nonempty finite space with `0 < markovDobrushinTrace Φ` is
mixing. -/
theorem isMixingChannel_of_markovDobrushinTrace_pos [Nonempty D]
    {Φ : Matrix D D ℂ →ₗ[ℂ] Matrix D D ℂ} (hΦ : IsQuantumChannel Φ)
    (hpos : 0 < markovDobrushinTrace Φ) : IsMixingChannel Φ := by
  classical
  let q : ℝ := 1 - markovDobrushinTrace Φ
  have hq_nn : 0 ≤ q := sub_nonneg.mpr (markovDobrushinTrace_le_one hΦ)
  have hq_lt : q < 1 := by linarith
  let ρ₀ : Matrix D D ℂ := (Fintype.card D : ℝ)⁻¹ • 1
  have hρ₀ : ρ₀.IsDensityMatrix := Matrix.isDensityMatrix_inv_card_smul_one
  let a : ℕ → Matrix D D ℂ := fun n ↦ (Φ ^ n) ρ₀
  have hbound : ∀ (ρ σ : Matrix D D ℂ), ρ.IsDensityMatrix → σ.IsDensityMatrix → ∀ n : ℕ,
      matrixTVNorm ((Φ ^ n) ρ - (Φ ^ n) σ) ≤ 2 * q ^ n := fun ρ σ hρ hσ n ↦ by
    have h1 := matrixTVNorm_pow_apply_sub_le_markovDobrushin hΦ hρ hσ n
    have h2 := mul_le_mul_of_nonneg_left (matrixTVNorm_density_sub_le_two hρ hσ)
      (pow_nonneg hq_nn n)
    linarith
  have hcauchy : ∀ i j : D, CauchySeq (fun n ↦ a n i j) := fun i j ↦ by
    refine cauchySeq_of_le_geometric q 2 hq_lt fun n ↦ ?_
    rw [dist_eq_norm]
    have han : a (n + 1) = (Φ ^ n) (Φ ρ₀) := by simp [a, pow_succ]
    calc
      ‖a n i j - a (n + 1) i j‖ ≤ matrixTVNorm (a n - a (n + 1)) :=
        norm_apply_le_matrixTVNorm (a n - a (n + 1)) i j
      _ = matrixTVNorm ((Φ ^ n) ρ₀ - (Φ ^ n) (Φ ρ₀)) := by rw [han]
      _ ≤ 2 * q ^ n := hbound ρ₀ (Φ ρ₀) hρ₀ (hΦ.isDensityMatrix hρ₀) n
  choose L hL using fun i j ↦ cauchySeq_tendsto_of_complete (hcauchy i j)
  let ρ_star : Matrix D D ℂ := Matrix.of L
  have ha_lim : Filter.Tendsto a Filter.atTop (nhds ρ_star) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ hL i j
  have hρ_star := isDensityMatrix_of_tendsto
    (fun n ↦ (isQuantumChannel_pow hΦ n).isDensityMatrix hρ₀) ha_lim
  refine ⟨hΦ, ρ_star, hρ_star, fun ρ hρ ↦ ?_⟩
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  have hzero : Filter.Tendsto (fun n ↦ (2 : ℝ) * q ^ n) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt).const_mul 2
  have hdiff : Filter.Tendsto (fun n ↦ (Φ ^ n) ρ i j - a n i j) Filter.atTop (nhds 0) :=
    squeeze_zero_norm (fun n ↦ (norm_apply_le_matrixTVNorm ((Φ ^ n) ρ - a n) i j).trans
      (hbound ρ ρ₀ hρ hρ₀ n)) hzero
  simpa [ρ_star] using hdiff.add (hL i j)

end MarkovDobrushinConvergence

/-! ### 5. Stationary Channel Limit and Boundary/Errata Witnesses -/

section StationaryLimit

variable {D : Type*} [Fintype D]

/-- Stationary replacement map $M \mapsto \mathrm{Tr}(M)\rho_*$. -/
def stationaryChannel (ρ_star : Matrix D D ℂ) : Matrix D D ℂ →ₗ[ℂ] Matrix D D ℂ where
  toFun M := M.trace • ρ_star
  map_add' M N := by simp [Matrix.trace_add, add_smul]
  map_smul' c M := by simp [Matrix.trace_smul, mul_smul]

theorem stationaryChannel_def (ρ_star : Matrix D D ℂ) :
    stationaryChannel ρ_star =
      { toFun := fun M ↦ M.trace • ρ_star
        map_add' := fun M N ↦ by simp [Matrix.trace_add, add_smul]
        map_smul' := fun c M ↦ by simp [Matrix.trace_smul, mul_smul] } := by rfl

@[simp]
theorem stationaryChannel_apply (ρ_star M : Matrix D D ℂ) :
    stationaryChannel ρ_star M = M.trace • ρ_star := by rfl

theorem isQuantumChannel_stationaryChannel {ρ_star : Matrix D D ℂ}
    (hρ : ρ_star.IsDensityMatrix) : IsQuantumChannel (stationaryChannel ρ_star) := by
  classical
  rcases Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hρ.posSemidef with ⟨B, hB⟩
  let K : D × D → Matrix D D ℂ := fun p ↦
    Matrix.of fun a b ↦ if b = p.2 then star (B p.1 a) else 0
  have hkraus_eq : stationaryChannel ρ_star = Matrix.krausChannel K := by
    ext M a c
    simp only [stationaryChannel_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.krausChannel_apply, Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, K,
      of_apply, Fintype.sum_prod_type]
    have hinner : ∀ x y : D,
        (∑ b : D, (∑ d : D, (if d = y then star (B x a) else 0) * M d b) *
          star (if b = y then star (B x c) else 0)) =
          M y y * (star (B x a) * B x c) := fun x y ↦ by
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        apply_ite star, star_star, star_zero, mul_ite, mul_zero]; ring
    simp_rw [hinner, ← Finset.sum_mul, ← Finset.mul_sum]
    have hBC : ∑ x : D, star (B x a) * B x c = ρ_star a c := by rw [hB]; simp [Matrix.mul_apply]
    rw [hBC, Matrix.trace]
    rfl
  rw [hkraus_eq]
  refine Matrix.isQuantumChannel_krausChannel ?_
  ext b d
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, K, of_apply,
    Fintype.sum_prod_type, Matrix.one_apply]
  by_cases hbd : b = d
  · subst hbd
    simp only [↓reduceIte, apply_ite star, star_star, star_zero, ite_mul, zero_mul,
      mul_ite, mul_zero]
    have h1 : (B * Bᴴ).trace = 1 := by rw [Matrix.trace_mul_comm, ← hB, hρ.trace]
    rw [Finset.sum_comm]
    simpa [Matrix.trace, Matrix.mul_apply] using h1
  · simp only [hbd, ↓reduceIte]
    refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦
      Finset.sum_eq_zero fun a _ ↦ ?_
    by_cases hby : b = y
    · subst hby; simp [Ne.symm hbd]
    · simp [hby]

/-- Stationary channel limit of a mixing channel: `(Φ ^ n) M → M.trace • ρ_star` for all `M`. -/
theorem existsUnique_stationary_and_tendsto_pow_of_isMixingChannel
    {Φ : Matrix D D ℂ →ₗ[ℂ] Matrix D D ℂ} (hΦ : IsMixingChannel Φ) :
    ∃! ρ_star : Matrix D D ℂ,
      (ρ_star.IsDensityMatrix ∧ Φ ρ_star = ρ_star) ∧
        ∀ M : Matrix D D ℂ,
          Filter.Tendsto (fun n : ℕ ↦ (Φ ^ n) M) Filter.atTop
            (nhds (stationaryChannel ρ_star M)) := by
  classical
  have herg := hΦ.isErgodicChannel
  rw [isMixingChannel_iff] at hΦ; rw [isErgodicChannel_iff] at herg
  rcases hΦ with ⟨_, ρ₀, _, hconv⟩
  rcases herg with ⟨_, ρ_star, ⟨hρ_star, hfix⟩, huniq⟩
  have hρ_eq : ρ_star = ρ₀ := by
    have hconst : (fun n : ℕ ↦ (Φ ^ n) ρ_star) = fun _ : ℕ ↦ ρ_star :=
      funext fun n ↦ pow_apply_eq_self_of_fixed hfix n
    exact tendsto_nhds_unique tendsto_const_nhds (hconst ▸ hconv ρ_star hρ_star)
  subst hρ_eq
  have hpsd : ∀ P : Matrix D D ℂ, P.PosSemidef →
      Filter.Tendsto (fun n : ℕ ↦ (Φ ^ n) P) Filter.atTop (nhds (P.trace • ρ_star)) := by
    intro P hP
    by_cases hP0 : P = 0
    · subst hP0; simp
    · let t : ℝ := RCLike.re P.trace
      have ht : 0 < t := hP.re_trace_pos_of_ne_zero hP0
      have hPtr : P.trace = (t : ℂ) := posSemidef_trace_eq_ofReal_re hP
      let σ : Matrix D D ℂ := ((t⁻¹ : ℝ) : ℂ) • P
      have hσ : σ.IsDensityMatrix := by
        rw [Matrix.isDensityMatrix_iff]
        refine ⟨?_, ?_⟩
        · simpa [σ, Complex.real_smul] using hP.smul (inv_nonneg.mpr ht.le)
        · dsimp only [σ]
          rw [trace_smul, hPtr, smul_eq_mul]
          exact_mod_cast inv_mul_cancel₀ ht.ne'
      have hlim := (hconv σ hσ).const_smul (t : ℂ)
      have heq : (fun n : ℕ ↦ (t : ℂ) • (Φ ^ n) σ) = fun n : ℕ ↦ (Φ ^ n) P := funext fun n ↦ by
        dsimp only [σ]
        rw [map_smul, smul_smul]
        have hmul : (t : ℂ) * ((t⁻¹ : ℝ) : ℂ) = 1 := by exact_mod_cast mul_inv_cancel₀ ht.ne'
        rw [hmul, one_smul]
      rw [heq, ← hPtr] at hlim; exact hlim
  have hherm : ∀ H : Matrix D D ℂ, H.IsHermitian →
      Filter.Tendsto (fun n : ℕ ↦ (Φ ^ n) H) Filter.atTop (nhds (H.trace • ρ_star)) := by
    intro H hH
    have hsub := (hpsd hH.posSemidefPart hH.posSemidef_posSemidefPart).sub
      (hpsd hH.neg.posSemidefPart hH.neg.posSemidef_posSemidefPart)
    have heq : (fun n : ℕ ↦ (Φ ^ n) hH.posSemidefPart - (Φ ^ n) hH.neg.posSemidefPart) =
        fun n : ℕ ↦ (Φ ^ n) H := funext fun n ↦ by rw [← map_sub, hH.posSemidefPart_sub_neg]
    rw [heq, ← sub_smul, ← trace_sub, hH.posSemidefPart_sub_neg] at hsub; exact hsub
  refine ⟨ρ_star, ⟨⟨hρ_star, hfix⟩, fun M ↦ ?_⟩, fun σ hσ ↦ huniq σ hσ.1⟩
  have hadd := (hherm (matrixRe M) (isHermitian_matrixRe M)).add
    ((hherm (matrixIm M) (isHermitian_matrixIm M)).const_smul Complex.I)
  have heq : (fun n : ℕ ↦ (Φ ^ n) (matrixRe M) + Complex.I • (Φ ^ n) (matrixIm M)) =
      fun n : ℕ ↦ (Φ ^ n) M :=
    funext fun n ↦ by rw [← map_smul, ← map_add, matrixRe_add_I_smul_matrixIm]
  have hrhs : (matrixRe M).trace • ρ_star + Complex.I • ((matrixIm M).trace • ρ_star) =
      stationaryChannel ρ_star M := by
    rw [stationaryChannel_apply, smul_smul, ← add_smul]
    congr 1
    rw [← smul_eq_mul, ← Matrix.trace_smul, ← Matrix.trace_add, matrixRe_add_I_smul_matrixIm]
  rw [heq, hrhs] at hadd; exact hadd

end StationaryLimit

section Counterexamples

private theorem isQuantumChannel_half_add {D : Type*} [Fintype D]
    {Φ₁ Φ₂ : Matrix D D ℂ →ₗ[ℂ] Matrix D D ℂ}
    (h₁ : IsQuantumChannel Φ₁) (h₂ : IsQuantumChannel Φ₂) :
    IsQuantumChannel ((2⁻¹ : ℂ) • Φ₁ + (2⁻¹ : ℂ) • Φ₂) := by
  rw [Matrix.isQuantumChannel_iff, Matrix.isCompletelyPositiveMap_iff,
    Matrix.isTracePreservingMap_iff]
  refine ⟨fun k ↦ ?_, fun A ↦ ?_⟩
  · rw [Matrix.isPositiveMap_iff]
    intro X hX
    have heq : idTensorMap (Fin k) ((2⁻¹ : ℂ) • Φ₁ + (2⁻¹ : ℂ) • Φ₂) X =
        (2⁻¹ : ℝ) • idTensorMap (Fin k) Φ₁ X + (2⁻¹ : ℝ) • idTensorMap (Fin k) Φ₂ X := by
      ext p q
      simp [Matrix.idTensorMap_apply, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
    rw [heq]
    exact ((h₁.isCompletelyPositiveMap.isPositiveMap_idTensorMap (Fin k) hX).smul
      (by positivity)).add
      ((h₂.isCompletelyPositiveMap.isPositiveMap_idTensorMap (Fin k) hX).smul (by positivity))
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, trace_add, trace_smul,
      h₁.isTracePreservingMap A, h₂.isTracePreservingMap A, smul_eq_mul]
    ring

/-- Kadison anti-lattice counterexample on `Fin 2`: there exists a quantum channel admitting
neither a greatest Hermitian lower bound (`IsMarkovDobrushinOperatorInf`) nor a greatest
positive semidefinite lower bound in `{K | IsMarkovDobrushinLowerBound Φ K}`. -/
theorem exists_quantumChannel_not_exists_markovDobrushinOperatorInf :
    ∃ Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ,
      IsQuantumChannel Φ ∧ (¬ ∃ κ, IsMarkovDobrushinOperatorInf Φ κ) ∧
        (¬ ∃ κ, IsMarkovDobrushinLowerBound Φ κ ∧
          ∀ K, IsMarkovDobrushinLowerBound Φ K → (κ - K).PosSemidef) := by
  have hsq : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (2⁻¹ : ℂ) := by
    have h2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    rw [inv_pow, h2]
  let K₀ : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
    ![Matrix.of ![![1, 0], ![0, 0]], (Real.sqrt 2 : ℂ)⁻¹ • Matrix.of ![![0, 1], ![0, 1]]]
  let Φ₀ := Matrix.krausChannel K₀
  have hΦ₀_qc : IsQuantumChannel Φ₀ := by
    refine Matrix.isQuantumChannel_krausChannel ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [K₀, Fin.sum_univ_two, Matrix.mul_apply, Complex.conj_ofReal, ← sq];
      linear_combination (2 : ℂ) * hsq
  have hΦ₀_eq : ∀ M : Matrix (Fin 2) (Fin 2) ℂ,
      Φ₀ M = M 0 0 • Matrix.of ![![1, 0], ![0, 0]] +
        M 1 1 • ((2⁻¹ : ℂ) • Matrix.of ![![1, 1], ![1, 1]]) := fun M ↦ by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Φ₀, Matrix.krausChannel_apply, K₀, Fin.sum_univ_two, Matrix.mul_apply,
        Complex.conj_ofReal] <;>
      linear_combination M 1 1 * (by simpa [sq] using hsq :
        ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = 2⁻¹)
  let ρm : Matrix (Fin 2) (Fin 2) ℂ := (2⁻¹ : ℝ) • 1
  have hρm : ρm.IsDensityMatrix := by
    simpa [ρm] using (Matrix.isDensityMatrix_inv_card_smul_one (m := Fin 2) (𝕜 := ℂ))
  let Φ := (2⁻¹ : ℂ) • Φ₀ + (2⁻¹ : ℂ) • stationaryChannel ρm
  have hΦqc : IsQuantumChannel Φ :=
    isQuantumChannel_half_add hΦ₀_qc (isQuantumChannel_stationaryChannel hρm)
  let e₀ := unitVecProj (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))
  let e₁ := unitVecProj (EuclideanSpace.single (1 : Fin 2) (1 : ℂ))
  let K₁ : Matrix (Fin 2) (Fin 2) ℂ := (4⁻¹ : ℝ) • 1
  let K₂ : Matrix (Fin 2) (Fin 2) ℂ := (5 / 16 : ℝ) • e₀
  have hK₁ : IsMarkovDobrushinLowerBound Φ K₁ := by
    refine ⟨PosSemidef.one.smul (by positivity), fun ξ hξ ↦ ?_⟩
    have htr : (unitVecProj ξ).trace = 1 := (isDensityMatrix_unitVecProj hξ).trace
    have hsub : Φ (unitVecProj ξ) - K₁ = (2⁻¹ : ℝ) • Φ₀ (unitVecProj ξ) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Φ, K₁, ρm, htr, Complex.real_smul] <;> ring
    rw [hsub]
    exact (hΦ₀_qc.isPositiveMap (posSemidef_unitVecProj ξ)).smul (by positivity)
  have hK₂ : IsMarkovDobrushinLowerBound Φ K₂ := by
    refine ⟨(posSemidef_unitVecProj _).smul (by positivity), fun ξ hξ ↦ ?_⟩
    -- Split `Φ (ξξ†) - K₂` as `|ξ₀|² M₀ + |ξ₁|² (Lᴴ * L + (1/8) e₁)` using `|ξ₀|² + |ξ₁|² = 1`.
    let M₀ : Matrix (Fin 2) (Fin 2) ℂ := (7 / 16 : ℝ) • e₀ + (4⁻¹ : ℝ) • e₁
    let L : Matrix (Fin 2) (Fin 2) ℂ :=
      (4⁻¹ : ℝ) • Matrix.of ![![1, 2], ![(Real.sqrt 2 : ℂ), (Real.sqrt 2 : ℂ)]]
    have hM₀ : M₀.PosSemidef :=
      ((posSemidef_unitVecProj _).smul (by positivity)).add
        ((posSemidef_unitVecProj _).smul (by positivity))
    have hL : (Lᴴ * L).PosSemidef := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mpr ⟨L, rfl⟩
    have htr : (unitVecProj ξ).trace = 1 := (isDensityMatrix_unitVecProj hξ).trace
    have hnorm : ((‖ξ.ofLp 0‖ : ℂ) ^ 2) + ((‖ξ.ofLp 1‖ : ℂ) ^ 2) = 1 := by
      have h := trace_unitVecProj ξ; rw [hξ] at h
      have h' : (unitVecProj ξ).trace = 1 := by simpa using h
      simpa [Matrix.trace, Fin.sum_univ_two, unitVecProj_apply, Complex.mul_conj'] using h'
    have hlin : Φ (unitVecProj ξ) - K₂ =
        (‖ξ.ofLp 0‖ ^ 2) • M₀ + (‖ξ.ofLp 1‖ ^ 2) • (Lᴴ * L + (8⁻¹ : ℝ) • e₁) := by
      have h2' : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
        exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      have hc4 : (starRingEnd ℂ) (4 : ℂ) = 4 := by
        simpa using (Complex.conj_ofReal 4)
      have hc2 : (starRingEnd ℂ) (2 : ℂ) = 2 := by
        simpa using (Complex.conj_ofReal 2)
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Φ, K₂, M₀, L, e₀, e₁, ρm, htr, hΦ₀_eq, unitVecProj_apply, Matrix.mul_apply,
          Fin.sum_univ_two, Complex.real_smul, Complex.conj_ofReal, Complex.mul_conj',
          Complex.ofReal_pow, hc4, hc2]
      · linear_combination (1 / 16 : ℂ) * hnorm -
          (16⁻¹ : ℂ) * ((‖ξ.ofLp 1‖ : ℂ) ^ 2) * h2'
      · linear_combination -(1 / 16 : ℂ) * ((‖ξ.ofLp 1‖ : ℂ) ^ 2) * h2'
      · linear_combination -(1 / 16 : ℂ) * ((‖ξ.ofLp 1‖ : ℂ) ^ 2) * h2'
      · linear_combination -(1 / 4 : ℂ) * hnorm -
          (16⁻¹ : ℂ) * ((‖ξ.ofLp 1‖ : ℂ) ^ 2) * h2'
    rw [hlin]
    exact (hM₀.smul (sq_nonneg _)).add
      ((hL.add ((posSemidef_unitVecProj _).smul (by positivity))).smul (sq_nonneg _))
  have hno_upper : ∀ κ : Matrix (Fin 2) (Fin 2) ℂ,
      (∀ ξ : EuclideanSpace ℂ (Fin 2), ‖ξ‖ = 1 → (Φ (unitVecProj ξ) - κ).PosSemidef) →
      (κ - K₁).PosSemidef → (κ - K₂).PosSemidef → False := by
    intro κ hlow hge₁ hge₂
    let Δ := κ - K₁
    let ξ₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 (1 : ℂ)
    have hξ₀ : ‖ξ₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).1 0
    have hΔ_11 := RCLike.nonneg_iff.mp (hge₁.diag_nonneg (i := 1))
    have hev0 : (Φ (unitVecProj ξ₀) - κ) 1 1 = -Δ 1 1 := by
      have htr : (unitVecProj ξ₀).trace = 1 := (isDensityMatrix_unitVecProj hξ₀).trace
      simp [Φ, Δ, K₁, ρm, ξ₀, htr, hΦ₀_eq, unitVecProj_apply, Complex.real_smul]
      norm_num
    have h0_re : 0 ≤ ((Φ (unitVecProj ξ₀) - κ) 1 1).re :=
      (RCLike.nonneg_iff.mp ((hlow ξ₀ hξ₀).diag_nonneg (i := 1))).1
    rw [hev0, Complex.neg_re] at h0_re
    have hΔ11_re : (Δ 1 1).re ≤ 0 := by linarith
    have hΔ11_zero : Δ 1 1 = 0 := Complex.ext (le_antisymm hΔ11_re hΔ_11.1) hΔ_11.2
    have hΔ01 : Δ 0 1 = 0 := hge₁.apply_eq_zero_of_diag_eq_zero_right hΔ11_zero 0
    have hΔ10 : Δ 1 0 = 0 := hge₁.apply_eq_zero_of_diag_eq_zero_left hΔ11_zero 0
    let ξ₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 (1 : ℂ)
    have hξ₁ : ‖ξ₁‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).1 1
    let v : Fin 2 → ℂ := ![1, -1]
    have hv := (RCLike.nonneg_iff.mp ((hlow ξ₁ hξ₁).dotProduct_mulVec_nonneg v)).1
    have hquad : star v ⬝ᵥ ((Φ (unitVecProj ξ₁) - κ) *ᵥ v) = -Δ 0 0 := by
      have htr : (unitVecProj ξ₁).trace = 1 := (isDensityMatrix_unitVecProj hξ₁).trace
      have hmat : Φ (unitVecProj ξ₁) - κ = (4⁻¹ : ℂ) • Matrix.of ![![1, 1], ![1, 1]] - Δ := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Φ, Δ, K₁, ρm, ξ₁, htr, hΦ₀_eq, unitVecProj_apply, Complex.real_smul] <;> ring
      rw [hmat]
      simp [v, dotProduct, mulVec, Fin.sum_univ_two, hΔ11_zero, hΔ01, hΔ10]
    rw [hquad] at hv
    have hge₂_00 := (RCLike.nonneg_iff.mp (hge₂.diag_nonneg (i := 0))).1
    have hcalc : (κ - K₂) 0 0 = Δ 0 0 - (1 / 16 : ℂ) := by
      simp [Δ, K₁, K₂, e₀, unitVecProj_apply, Complex.real_smul]; ring
    rw [hcalc] at hge₂_00
    simp only [RCLike.re_eq_complex_re, Complex.neg_re, Complex.sub_re] at hv hge₂_00
    norm_num at hv hge₂_00; linarith
  exact ⟨Φ, hΦqc, fun ⟨κ, hκ⟩ ↦ hno_upper κ hκ.2.1 (hκ.2.2 K₁ hK₁.1.isHermitian hK₁.2)
    (hκ.2.2 K₂ hK₂.1.isHermitian hK₂.2),
    fun ⟨κ, hκ, hmax⟩ ↦ hno_upper κ hκ.2 (hmax K₁ hK₁) (hmax K₂ hK₂)⟩

/-- Boundary witness at `markovDobrushinTrace Φ = 1`: the qubit replacement channel has positive
definite operator infimum `κ = (2⁻¹ : ℝ) • 1`, yet `markovDobrushinRate Φ = 0`. -/
theorem exists_quantumChannel_markovDobrushinTrace_eq_one :
    ∃ (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
      (κ : Matrix (Fin 2) (Fin 2) ℂ),
      IsQuantumChannel Φ ∧ IsMarkovDobrushinOperatorInf Φ κ ∧ κ.PosDef ∧
        markovDobrushinTrace Φ = 1 ∧ markovDobrushinRate Φ = 0 ∧ ¬ 0 < markovDobrushinRate Φ := by
  let κ : Matrix (Fin 2) (Fin 2) ℂ := (2⁻¹ : ℝ) • 1
  have hκ_pd : κ.PosDef := by
    simpa [κ] using (Matrix.posDef_inv_card_smul_one (m := Fin 2) (𝕜 := ℂ))
  have hκ_dens : κ.IsDensityMatrix := by
    simpa [κ] using (Matrix.isDensityMatrix_inv_card_smul_one (m := Fin 2) (𝕜 := ℂ))
  let Φ := stationaryChannel κ
  have hΦ : IsQuantumChannel Φ := isQuantumChannel_stationaryChannel hκ_dens
  have hΦ_unit : ∀ ξ : EuclideanSpace ℂ (Fin 2), ‖ξ‖ = 1 → Φ (unitVecProj ξ) = κ :=
    fun ξ hξ ↦ by simp [Φ, (isDensityMatrix_unitVecProj hξ).trace]
  have hκ_inf : IsMarkovDobrushinOperatorInf Φ κ := by
    refine ⟨hκ_dens.isHermitian, fun ξ hξ ↦ by rw [hΦ_unit ξ hξ, sub_self]; exact PosSemidef.zero,
      fun B _ hB ↦ ?_⟩
    let ξ₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 (1 : ℂ)
    have hξ₀ : ‖ξ₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).1 0
    simpa [hΦ_unit ξ₀ hξ₀] using hB ξ₀ hξ₀
  have htr1 : markovDobrushinTrace Φ = 1 := by
    rw [← hκ_inf.re_trace_eq_markovDobrushinTrace hΦ.isPositiveMap, hκ_dens.re_trace]
  have hrate0 : markovDobrushinRate Φ = 0 := by
    rw [markovDobrushinRate_def, htr1, sub_self, Real.log_zero, neg_zero]
  exact ⟨Φ, κ, hΦ, hκ_inf, hκ_pd, htr1, hrate0, by rw [hrate0]; exact lt_irrefl 0⟩

/-- `LinearMap.id` on `Fin 2` is a quantum channel that is not ergodic and fails stationary
channel convergence. -/
theorem not_forall_quantumChannel_exists_tendsto_stationaryChannel :
    let idChan : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ := LinearMap.id
    IsQuantumChannel idChan ∧ ¬ IsErgodicChannel idChan ∧
      ¬ ∃ ρ_star : Matrix (Fin 2) (Fin 2) ℂ, ρ_star.IsDensityMatrix ∧
        ∀ M : Matrix (Fin 2) (Fin 2) ℂ,
          Filter.Tendsto (fun n : ℕ ↦ (idChan ^ n) M) Filter.atTop
            (nhds (stationaryChannel ρ_star M)) := by
  dsimp only
  let e₀ := unitVecProj (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))
  let e₁ := unitVecProj (EuclideanSpace.single (1 : Fin 2) (1 : ℂ))
  have he₀ := isDensityMatrix_unitVecProj
    ((EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).1 0)
  have he₁ := isDensityMatrix_unitVecProj
    ((EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).1 1)
  have hne : e₀ ≠ e₁ := fun h ↦ by simpa [e₀, e₁] using congr_fun (congr_fun h 0) 0
  have hpow : ∀ (M : Matrix (Fin 2) (Fin 2) ℂ) (n : ℕ),
      ((LinearMap.id : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) ^ n) M = M :=
    fun M n ↦ pow_apply_eq_self_of_fixed rfl n
  refine ⟨Matrix.IsQuantumChannel.id, ?_, ?_⟩
  · rintro ⟨_, ρ_star, _, huniq⟩
    exact hne ((huniq e₀ ⟨he₀, rfl⟩).trans (huniq e₁ ⟨he₁, rfl⟩).symm)
  · rintro ⟨ρ_star, _, hlim⟩
    have hl0 := hlim e₀; have hl1 := hlim e₁
    simp only [hpow] at hl0 hl1
    have h0' : ρ_star = e₀ := by
      have h := tendsto_nhds_unique hl0 tendsto_const_nhds
      rw [stationaryChannel_apply, he₀.trace, one_smul] at h
      exact h
    have h1' : ρ_star = e₁ := by
      have h := tendsto_nhds_unique hl1 tendsto_const_nhds
      rw [stationaryChannel_apply, he₁.trace, one_smul] at h
      exact h
    exact hne (h0'.symm.trans h1')

/-- The classical bit-flip diagonal channel on `Fin 2` is ergodic yet periodic and not mixing. -/
theorem exists_isErgodicChannel_not_isMixingChannel :
    ∃ Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ,
      IsErgodicChannel Φ ∧ ¬ IsMixingChannel Φ ∧
        ¬ ∃ ρ_star : Matrix (Fin 2) (Fin 2) ℂ, ρ_star.IsDensityMatrix ∧
          ∀ M : Matrix (Fin 2) (Fin 2) ℂ,
            Filter.Tendsto (fun n : ℕ ↦ (Φ ^ n) M) Filter.atTop
              (nhds (stationaryChannel ρ_star M)) := by
  let K : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
    ![Matrix.of ![![0, 1], ![0, 0]], Matrix.of ![![0, 0], ![1, 0]]]
  let Φ := Matrix.krausChannel K
  have hΦqc : IsQuantumChannel Φ := by
    refine Matrix.isQuantumChannel_krausChannel ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [K, Fin.sum_univ_two, Matrix.mul_apply]
  have hΦ_eq : ∀ M : Matrix (Fin 2) (Fin 2) ℂ,
      Φ M = Matrix.of ![![M 1 1, 0], ![0, M 0 0]] := fun M ↦ by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Φ, Matrix.krausChannel_apply, K, Fin.sum_univ_two, Matrix.mul_apply]
  let ρ_star : Matrix (Fin 2) (Fin 2) ℂ := (2⁻¹ : ℝ) • 1
  have hρ_star : ρ_star.IsDensityMatrix := by
    simpa [ρ_star] using (Matrix.isDensityMatrix_inv_card_smul_one (m := Fin 2) (𝕜 := ℂ))
  have hfix : Φ ρ_star = ρ_star := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hΦ_eq, ρ_star, Complex.real_smul]
  have herg : IsErgodicChannel Φ := by
    refine ⟨hΦqc, ρ_star, ⟨hρ_star, hfix⟩, ?_⟩
    rintro σ ⟨hσ, hσfix⟩
    have h00 : σ 1 1 = σ 0 0 := by simpa [hΦ_eq] using congr_fun (congr_fun hσfix 0) 0
    have h01 : σ 0 1 = 0 := by simpa [hΦ_eq] using (congr_fun (congr_fun hσfix 0) 1).symm
    have h10 : σ 1 0 = 0 := by simpa [hΦ_eq] using (congr_fun (congr_fun hσfix 1) 0).symm
    have htr : σ 0 0 + σ 1 1 = 1 := by simpa [Matrix.trace, Fin.sum_univ_two] using hσ.trace
    have hdiag : σ 0 0 = (2⁻¹ : ℂ) := by linear_combination (2⁻¹ : ℂ) * htr - (2⁻¹ : ℂ) * h00
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [ρ_star, Complex.real_smul, hdiag, h00, h01, h10]
  let e₀ := unitVecProj (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))
  have he₀ := isDensityMatrix_unitVecProj
    ((EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).1 0)
  have heven : ∀ k : ℕ, (Φ ^ (2 * k)) e₀ = e₀ := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih,
        hΦ_eq, hΦ_eq]
      ext i j; fin_cases i <;> fin_cases j <;> simp [e₀, unitVecProj_apply]
  have hno : ∀ L : Matrix (Fin 2) (Fin 2) ℂ,
      ¬ Filter.Tendsto (fun n : ℕ ↦ (Φ ^ n) e₀) Filter.atTop (nhds L) := by
    intro L hlim
    have hent := (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlim 0)) 0
    have h2k : Filter.Tendsto (fun k : ℕ ↦ 2 * k) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩
    have h2k1 : Filter.Tendsto (fun k : ℕ ↦ 2 * k + 1) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩
    have he : Filter.Tendsto (fun k : ℕ ↦ ((Φ ^ (2 * k)) e₀) 0 0) Filter.atTop (nhds (L 0 0)) :=
      hent.comp h2k
    have ho : Filter.Tendsto (fun k : ℕ ↦ ((Φ ^ (2 * k + 1)) e₀) 0 0)
        Filter.atTop (nhds (L 0 0)) :=
      hent.comp h2k1
    have hc1 : (fun k : ℕ ↦ ((Φ ^ (2 * k)) e₀) 0 0) = fun _ : ℕ ↦ (1 : ℂ) :=
      funext fun k ↦ by rw [heven k]; simp [e₀]
    have hc0 : (fun k : ℕ ↦ ((Φ ^ (2 * k + 1)) e₀) 0 0) = fun _ : ℕ ↦ (0 : ℂ) :=
      funext fun k ↦ by
        rw [pow_succ', mul_apply_eq_comp, heven k, hΦ_eq]
        simp [e₀]
    have hL1 := tendsto_nhds_unique tendsto_const_nhds (hc1 ▸ he)
    have hL0 := tendsto_nhds_unique tendsto_const_nhds (hc0 ▸ ho)
    exact one_ne_zero (hL1.trans hL0.symm)
  exact ⟨Φ, herg, fun ⟨_, L, _, hc⟩ ↦ hno L (hc e₀ he₀),
    fun ⟨L, _, hc⟩ ↦ hno (stationaryChannel L e₀) (hc e₀)⟩

end Counterexamples

end Papers.arxiv_2503_06546
