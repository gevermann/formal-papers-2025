module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lev Stambler, "Quantum One-Time Memories
   from Stateless Hardware, Random Access Codes, and Simple Nonconvex Optimization",
   arXiv:2501.04168, https://arxiv.org/abs/2501.04168. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Crypto.Negligible
public import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
public import CslibFrontier.Foundations.Quantum.Naimark
public import CslibFrontier.Foundations.Quantum.POVM
public import CslibFrontier.Foundations.Quantum.POVM.Density
public import CslibFrontier.Foundations.Quantum.POVM.OutcomeVector
public import CslibFrontier.Foundations.Quantum.Pauli
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preliminaries, $2 \mapsto 1$ QRAC, Quantum Instruments, and One-Time Memory Definitions

This module formalizes Section 2 (`sec:prelims`, `main.tex:365-495`) of Lev Stambler,
*Quantum One-Time Memories from Stateless Hardware, Random Access Codes, and Simple Nonconvex
Optimization* (`arXiv:2501.04168`), reusing canonical quantum information, statistical distance,
and negligible-function definitions from `Cslib` and `CslibFrontier`.

## Main definitions

* `Papers.arxiv_2501_04168.POVM`, `Papers.arxiv_2501_04168.traceDistance`: canonical
  abbreviations for `Cslib.Quantum.POVM` and `Cslib.Quantum.traceDistance`
  (`main.tex:405-407`, `432-438`).
* `Papers.arxiv_2501_04168.QRAC2to1`, `Papers.arxiv_2501_04168.optimalQRAC`,
  `Papers.arxiv_2501_04168.literalQRAC`: $2 \mapsto 1$ quantum random access codes
  (`def:qrac`, `main.tex:374-397`), including both the standard Ambainis optimal encoding and the
  literal table from `main.tex:384-387` (whose `10`/`11` entries are swapped).
* `Papers.arxiv_2501_04168.QuantumInstrument`: finite-dimensional CPTP quantum instruments
  producing a classical outcome and a post-measurement quantum state.
* `Papers.arxiv_2501_04168.OneTimeMemory`, `Papers.arxiv_2501_04168.OneQuerySimulator`:
  one-time memory protocols and type-enforced at-most-one-query simulators (`def:otmcorr`,
  `def:otmSound`, `main.tex:476-494`).

## Main results

* `Papers.arxiv_2501_04168.povm_of_measurement_operators`,
  `Papers.arxiv_2501_04168.povm_of_projective_measurement`: POVMs capture all quantum and
  projective measurements (`main.tex:411-413`).
* `Papers.arxiv_2501_04168.naimark_dilation`, `Papers.arxiv_2501_04168.naimark_kraus_form`:
  Naimark's dilation theorem and its isometric square-root Kraus form (`main.tex:417-428`).
* `Papers.arxiv_2501_04168.distinguish_prob_le`,
  `Papers.arxiv_2501_04168.distinguish_prob_attained`: trace distance and Helstrom
  distinguishability (`main.tex:442-447`).
* `Papers.arxiv_2501_04168.optimalQRAC_prob0`, `Papers.arxiv_2501_04168.optimalQRAC_prob1`,
  `Papers.arxiv_2501_04168.qrac_single_qubit_opt_bound`,
  `Papers.arxiv_2501_04168.literalQRAC_prob1_true`,
  `Papers.arxiv_2501_04168.literalQRAC_avg_prob1`: success probabilities, optimality
  `cos²(π/8) < 0.854`, and the counterexamples to the literal `main.tex:386-387` table.
-/

public section

namespace Papers.arxiv_2501_04168

open Matrix Finset Cslib.Quantum
open scoped ComplexOrder Kronecker NNReal

/-! ### Section 2.2: POVMs, Naimark's Dilation, and Trace Distance -/

/-- Positive Operator-Valued Measure (POVM) on `ℂ^ι` with outcomes `A` (`main.tex:405-407`). -/
public abbrev POVM (A ι : Type*) [Fintype A] [Fintype ι] [DecidableEq ι] :=
  Cslib.Quantum.POVM A ι

/-- Trace distance `T(ρ, σ) = (1/2) ‖ρ - σ‖₁` between density matrices (`main.tex:432-438`). -/
public noncomputable abbrev traceDistance {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ σ : Matrix ι ι ℂ) : ℝ :=
  Cslib.Quantum.traceDistance ρ σ

/-- Trace-norm formula `T(ρ, σ) = ‖ρ - σ‖₁ / 2` for `traceDistance`. -/
theorem traceDistance_eq_traceNorm_div_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ σ : Matrix ι ι ℂ) :
    traceDistance ρ σ = (ρ - σ).traceNorm / 2 :=
  rfl

/-- The POVM induced by a complete family of measurement (Kraus) operators `{K_i}` satisfying
`∑_i K_i† K_i = I` (`main.tex:411-413`). -/
noncomputable def povmOfMeasurementOperators {A ι ι' : Type*} [Fintype A] [Fintype ι]
    [DecidableEq ι] [Fintype ι'] (K : A → Matrix ι' ι ℂ)
    (hK : ∑ a : A, (K a)ᴴ * K a = 1) : POVM A ι where
  effect a := (K a)ᴴ * K a
  posSemidef a := Matrix.posSemidef_conjTranspose_mul_self (K a)
  sum_effect := hK

/-- Proposition (POVMs Capture All Measurements, `main.tex:411-413`): every complete collection
of measurement operators `{K_i}` (`∑_i K_i† K_i = I`) is represented by a POVM `{M_i}` with
`M_i = K_i† K_i`. -/
theorem povm_of_measurement_operators {A ι ι' : Type*} [Fintype A] [Fintype ι]
    [DecidableEq ι] [Fintype ι'] (K : A → Matrix ι' ι ℂ)
    (hK : ∑ a : A, (K a)ᴴ * K a = 1) :
    ∃ M : POVM A ι, ∀ a : A, M.effect a = (K a)ᴴ * K a :=
  ⟨povmOfMeasurementOperators K hK, fun _ ↦ rfl⟩

/-- Projective specialization of `povm_of_measurement_operators` (`main.tex:411-413`): any
projective measurement `{P_i}` (`P_i† = P_i`, `P_i² = P_i`, `∑_i P_i = I`) is represented by a
POVM `{M_i}` with `M_i = P_i† P_i = P_i`. -/
theorem povm_of_projective_measurement {A ι : Type*} [Fintype A] [Fintype ι] [DecidableEq ι]
    (P : A → Matrix ι ι ℂ) (hHerm : ∀ a, (P a).IsHermitian)
    (hIdem : ∀ a, P a * P a = P a) (hSum : ∑ a : A, P a = 1) :
    ∃ M : POVM A ι, ∀ a : A, M.effect a = (P a)ᴴ * P a ∧ M.effect a = P a := by
  have hK : ∑ a : A, (P a)ᴴ * P a = 1 := by
    convert hSum using 1
    exact Finset.sum_congr rfl fun a _ ↦ by rw [(hHerm a).eq, hIdem a]
  refine ⟨povmOfMeasurementOperators P hK, fun a ↦ ⟨rfl, ?_⟩⟩
  change (P a)ᴴ * P a = P a
  rw [(hHerm a).eq, hIdem a]

/-- Theorem (Naimark's Dilation Theorem, `main.tex:417-422`): every POVM `{M_i}` on `ℂ^ι` with
nonempty outcome set `A` is realized as a projective measurement `{P_i}` on `ℂ^ι ⊗ ℂ^A` via an
isometry `V : ℂ^ι → ℂ^ι ⊗ ℂ^A` satisfying `V† V = I` and `M_i = V† P_i V`. -/
theorem naimark_dilation {A ι : Type*} [Fintype A] [DecidableEq A] [Fintype ι] [DecidableEq ι]
    (M : POVM A ι) (a₀ : A) :
    ∃ (V : Matrix (ι × A) ι ℂ) (P : POVM A (ι × A)),
      Vᴴ * V = 1 ∧
      (∀ a : A, (P.effect a).IsHermitian ∧ P.effect a * P.effect a = P.effect a) ∧
      ∀ a : A, Vᴴ * P.effect a * V = M.effect a :=
  ⟨ancillaEmbed a₀, M.dilate a₀, conjTranspose_ancillaEmbed_mul a₀,
    fun a ↦ ⟨((M.dilate a₀).posSemidef a).isHermitian, M.dilate_effect_mul_self a₀ a⟩,
    fun a ↦ M.compress_dilate a₀ a⟩

/-- Square-root measurement-operator realization of a POVM (`main.tex:423-428`, `568-571`):
for any isometry `U : ℂ^ι → ℂ^{ι'}` (`U† U = I`), the operators `K_i = U √M_i` satisfy
`K_i† K_i = M_i` and `∑_i K_i† K_i = I`. -/
theorem naimark_kraus_form {A ι ι' : Type*} [Fintype A] [Fintype ι] [DecidableEq ι]
    [Fintype ι'] (M : POVM A ι) (U : Matrix ι' ι ℂ) (hU : Uᴴ * U = 1) :
    (∀ a : A, (U * M.sqrtEffect a)ᴴ * (U * M.sqrtEffect a) = M.effect a) ∧
      ∑ a : A, (U * M.sqrtEffect a)ᴴ * (U * M.sqrtEffect a) = 1 := by
  have h1 : ∀ a : A, (U * M.sqrtEffect a)ᴴ * (U * M.sqrtEffect a) = M.effect a := by
    intro a
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, hU,
      Matrix.one_mul, M.conjTranspose_sqrtEffect a, M.sqrtEffect_mul_self a]
  exact ⟨h1, by simp_rw [h1, M.sum_effect]⟩

/-- Proposition (Trace Distance and Distinguishability — upper bound, `main.tex:442-447`): for any
two-outcome POVM `M` and density matrices `ρ, σ`, the equal-prior distinguishing probability is
at most `(1 + T(ρ, σ)) / 2`. -/
theorem distinguish_prob_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : POVM Bool ι) {ρ σ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    (1 / 2 : ℝ) * (M.densityProb ρ false + M.densityProb σ true) ≤
      (1 / 2 : ℝ) * (1 + traceDistance ρ σ) := by
  linarith [helstrom_success_le M hρ hσ]

/-- Multi-outcome POVM distinguishing bound (`main.tex:442-447`): for any finite-outcome POVM `M`
and decision set `S` guessing `ρ`, the equal-prior distinguishing probability is at most
`(1 + T(ρ, σ)) / 2`. -/
theorem distinguish_prob_povm_le {A ι : Type*} [Fintype A] [DecidableEq A] [Fintype ι]
    [DecidableEq ι] (M : POVM A ι) (S : Finset A) {ρ σ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    (1 / 2 : ℝ) * ((∑ a ∈ S, M.densityProb ρ a) + (∑ a ∈ Sᶜ, M.densityProb σ a)) ≤
      (1 / 2 : ℝ) * (1 + traceDistance ρ σ) := by
  have hsum : (∑ a ∈ S, M.densityProb σ a) + (∑ a ∈ Sᶜ, M.densityProb σ a) = 1 := by
    rw [Finset.sum_add_sum_compl, M.sum_densityProb, hσ.trace_eq_one, Complex.one_re]
  have hdiff := M.abs_sum_densityProb_sub_le_traceDistance S hρ hσ
  have hle := (le_abs_self _).trans hdiff
  linarith

/-- Proposition (Trace Distance and Distinguishability — attainment, `main.tex:442-447`): the
Helstrom POVM attains the maximum equal-prior distinguishing probability `(1 + T(ρ, σ)) / 2`. -/
theorem distinguish_prob_attained {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ σ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    ∃ M : POVM Bool ι,
      (1 / 2 : ℝ) * (M.densityProb ρ false + M.densityProb σ true) =
        (1 / 2 : ℝ) * (1 + traceDistance ρ σ) := by
  let hΔ := hρ.posSemidef.isHermitian.sub hσ.posSemidef.isHermitian
  refine ⟨helstromPOVM hΔ, ?_⟩
  linarith [helstromPOVM_success hρ hσ]

/-! ### Section 2.1: $2 \mapsto 1$ Quantum Random Access Code (QRAC) -/

/-- A $2 \mapsto 1$ Quantum Random Access Code (QRAC) (`def:qrac`, `main.tex:374-377`): a pure-state
encoding `enc : Bool × Bool → ℂ²` of two classical bits into one qubit together with two
orthonormal projective measurements `meas0`, `meas1`. -/
@[ext]
structure QRAC2to1 where
  /-- Pure-state encoding of two classical bits `(b₀, b₁)` into `ℂ²`. -/
  enc : Bool × Bool → EuclideanSpace ℂ Bool
  /-- Each encoded state is a unit vector. -/
  enc_norm : ∀ b, ‖enc b‖ = 1
  /-- Orthonormal projective measurement for decoding bit `0`. -/
  meas0 : POVM Bool Bool
  /-- Projectivity of `meas0`. -/
  meas0_proj : ∀ c, meas0.effect c * meas0.effect c = meas0.effect c
  /-- Orthonormal projective measurement for decoding bit `1`. -/
  meas1 : POVM Bool Bool
  /-- Projectivity of `meas1`. -/
  meas1_proj : ∀ c, meas1.effect c * meas1.effect c = meas1.effect c

/-- The real-amplitude qubit state `|ψ_θ⟩ = cos θ |0⟩ + sin θ |1⟩` (`main.tex:381`). -/
noncomputable def psiTheta (θ : ℝ) : EuclideanSpace ℂ Bool :=
  WithLp.toLp 2 fun b ↦ if b then (Real.sin θ : ℂ) else (Real.cos θ : ℂ)

/-- Coordinate evaluation of `psiTheta`. -/
@[simp] theorem psiTheta_apply (θ : ℝ) (b : Bool) :
    (psiTheta θ).ofLp b = if b then (Real.sin θ : ℂ) else (Real.cos θ : ℂ) := by
  unfold psiTheta
  rfl

/-- `|ψ_θ⟩` is a unit vector in `ℂ²`. -/
theorem norm_psiTheta (θ : ℝ) : ‖psiTheta θ‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq,
    Fintype.sum_bool]
  simp only [psiTheta_apply, ↓reduceIte, Bool.false_eq_true, Complex.norm_real, Real.norm_eq_abs,
    sq_abs]
  exact Real.sin_sq_add_cos_sq θ

/-- Pauli decomposition of `|ψ_θ⟩⟨ψ_θ|`:
`|ψ_θ⟩⟨ψ_θ| = (1/2) (I + cos(2θ) Z + sin(2θ) X)`. -/
theorem pureState_psiTheta_eq (θ : ℝ) :
    pureState (psiTheta θ) =
      (2⁻¹ : ℂ) • (1 + (Real.cos (2 * θ) : ℂ) • pauliZ + (Real.sin (2 * θ) : ℂ) • pauliX) := by
  have hcos : (Real.cos (2 * θ) : ℂ) = 2 * (Real.cos θ : ℂ) ^ 2 - 1 := by
    exact_mod_cast Real.cos_two_mul θ
  have hsin : (Real.sin (2 * θ) : ℂ) = 2 * (Real.sin θ : ℂ) * (Real.cos θ : ℂ) := by
    exact_mod_cast Real.sin_two_mul θ
  have hsc : (Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq θ
  ext i j
  cases i <;> cases j <;>
    simp only [pureState_apply, psiTheta_apply, Matrix.smul_apply, Matrix.add_apply,
      Matrix.one_apply, pauliZ_apply, pauliX_apply, smul_eq_mul, Bool.false_eq_true,
      Bool.true_eq_false, ↓reduceIte, Bool.not_false, Bool.not_true, Complex.star_def,
      Complex.conj_ofReal, hcos, hsin, mul_zero, add_zero, zero_add, mul_one, mul_neg]
  · ring
  · ring
  · ring
  · linear_combination hsc

/-- Sign `(-1)^b ∈ {1, -1}` of a bit `b : Bool`. -/
def bitSign (b : Bool) : ℝ := if b then -1 else 1

@[simp] theorem bitSign_false : bitSign false = 1 := by unfold bitSign; rfl
@[simp] theorem bitSign_true : bitSign true = -1 := by unfold bitSign; rfl

/-- Standard Ambainis $2 \mapsto 1$ QRAC angles (`π/8, -π/8, 3π/8, -3π/8`), repairing the swapped
`10`/`11` entries of `main.tex:386-387`. -/
noncomputable def qracAngle : Bool × Bool → ℝ
  | (false, false) => Real.pi / 8
  | (false, true)  => -(Real.pi / 8)
  | (true, false)  => 3 * Real.pi / 8
  | (true, true)   => -(3 * Real.pi / 8)

/-- Literal angles from `main.tex:384-387` (`π/8, -π/8, 5π/8, -5π/8`). -/
noncomputable def qracAngleLiteral : Bool × Bool → ℝ
  | (false, false) => Real.pi / 8
  | (false, true)  => -(Real.pi / 8)
  | (true, false)  => 5 * Real.pi / 8
  | (true, true)   => -(5 * Real.pi / 8)

/-- Density matrix `E(b₀, b₁) = |ψ_{θ(b₀, b₁)}⟩⟨ψ_{θ(b₀, b₁)}|` of the optimal $2 \mapsto 1$ QRAC
(Ambainis encoding). -/
noncomputable def qracEnc (b : Bool × Bool) : Matrix Bool Bool ℂ :=
  pureState (psiTheta (qracAngle b))

/-- Density matrix of the literal `main.tex:384-387` encoding. -/
noncomputable def qracEncLiteral (b : Bool × Bool) : Matrix Bool Bool ℂ :=
  pureState (psiTheta (qracAngleLiteral b))

/-- Each QRAC codeword `qracEnc b` is a density matrix. -/
theorem isDensityMatrix_qracEnc (b : Bool × Bool) : IsDensityMatrix (qracEnc b) :=
  isDensityMatrix_pureState (norm_psiTheta (qracAngle b))

/-- Each literal QRAC codeword `qracEncLiteral b` is a density matrix. -/
theorem isDensityMatrix_qracEncLiteral (b : Bool × Bool) : IsDensityMatrix (qracEncLiteral b) :=
  isDensityMatrix_pureState (norm_psiTheta (qracAngleLiteral b))

/-- The $Z$-basis measurement `μ₀ = {|0⟩⟨0|, |1⟩⟨1|}` (`main.tex:389`). -/
noncomputable def qracMeas0 : POVM Bool Bool :=
  POVM.ofObservable pauliZ pauliZ_isHermitian pauliZ_mul_self

/-- The $X$-basis measurement `μ₁ = {|ψ_{π/4}⟩⟨ψ_{π/4}|, |ψ_{-π/4}⟩⟨ψ_{-π/4}|}`
(`main.tex:390`). -/
noncomputable def qracMeas1 : POVM Bool Bool :=
  POVM.ofObservable pauliX pauliX_isHermitian pauliX_mul_self

/-- `qracMeas0` has projective effects. -/
theorem qracMeas0_proj (c : Bool) :
    qracMeas0.effect c * qracMeas0.effect c = qracMeas0.effect c := by
  simp only [qracMeas0, POVM.ofObservable_effect]
  cases c <;> simp only [Bool.cond_false, Bool.cond_true] <;>
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  · rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      pauliZ_mul_self]
    ext i j; cases i <;> cases j <;> simp; ring
  · rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      pauliZ_mul_self]
    ext i j; cases i <;> cases j <;> simp; ring

/-- `qracMeas1` has projective effects. -/
theorem qracMeas1_proj (c : Bool) :
    qracMeas1.effect c * qracMeas1.effect c = qracMeas1.effect c := by
  simp only [qracMeas1, POVM.ofObservable_effect]
  cases c <;> simp only [Bool.cond_false, Bool.cond_true] <;>
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  · rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      pauliX_mul_self]
    ext i j; cases i <;> cases j <;> simp <;> norm_num
  · rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      pauliX_mul_self]
    ext i j; cases i <;> cases j <;> simp <;> norm_num

/-- `qracMeas0` agrees with the projectors `|0⟩⟨0|` and `|1⟩⟨1|` (`main.tex:389`). -/
theorem qracMeas0_effect_eq (c : Bool) :
    qracMeas0.effect c = pureState (psiTheta (if c then Real.pi / 2 else 0)) := by
  rw [pureState_psiTheta_eq]
  cases c
  · simp [qracMeas0, POVM.ofObservable_effect]
  · simp only [↓reduceIte, show 2 * (Real.pi / 2) = Real.pi by ring, Real.cos_pi, Real.sin_pi,
      Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_zero, neg_smul, one_smul, zero_smul,
      add_zero, qracMeas0, POVM.ofObservable_effect, Bool.cond_true, sub_eq_add_neg]

/-- `qracMeas1` agrees with the projectors `|ψ_{π/4}⟩⟨ψ_{π/4}|` and `|ψ_{-π/4}⟩⟨ψ_{-π/4}|`
(`main.tex:390`). -/
theorem qracMeas1_effect_eq (c : Bool) :
    qracMeas1.effect c = pureState (psiTheta (if c then -(Real.pi / 4) else Real.pi / 4)) := by
  rw [pureState_psiTheta_eq]
  cases c
  · simp only [Bool.false_eq_true, ↓reduceIte, show 2 * (Real.pi / 4) = Real.pi / 2 by ring,
      Real.cos_pi_div_two, Real.sin_pi_div_two, Complex.ofReal_zero, Complex.ofReal_one,
      zero_smul, add_zero, one_smul, qracMeas1, POVM.ofObservable_effect, Bool.cond_false]
  · simp only [↓reduceIte, show 2 * -(Real.pi / 4) = -(Real.pi / 2) by ring, Real.cos_neg,
      Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two, Complex.ofReal_zero,
      Complex.ofReal_neg, Complex.ofReal_one, zero_smul, add_zero, neg_smul, one_smul,
      qracMeas1, POVM.ofObservable_effect, Bool.cond_true, sub_eq_add_neg]

/-- The optimal $2 \mapsto 1$ QRAC of Ambainis et al. (`main.tex:379-397`, repaired `10`/`11`
entries). -/
noncomputable def optimalQRAC : QRAC2to1 where
  enc b := psiTheta (qracAngle b)
  enc_norm b := norm_psiTheta (qracAngle b)
  meas0 := qracMeas0
  meas0_proj := qracMeas0_proj
  meas1 := qracMeas1
  meas1_proj := qracMeas1_proj

/-- The literal $2 \mapsto 1$ QRAC from `main.tex:384-390` (retained to document the `10`/`11`
angle swap). -/
noncomputable def literalQRAC : QRAC2to1 where
  enc b := psiTheta (qracAngleLiteral b)
  enc_norm b := norm_psiTheta (qracAngleLiteral b)
  meas0 := qracMeas0
  meas0_proj := qracMeas0_proj
  meas1 := qracMeas1
  meas1_proj := qracMeas1_proj

/-- Exact Pauli expansion of `qracEnc (b₀, b₁)`:
`E(b₀, b₁) = (1/2) (I + (-1)^{b₀} (√2/2) Z + (-1)^{b₁} (√2/2) X)`. -/
theorem qracEnc_pauli_form (b₀ b₁ : Bool) :
    qracEnc (b₀, b₁) =
      (2⁻¹ : ℂ) • (1 + ((bitSign b₀ * (Real.sqrt 2 / 2) : ℝ) : ℂ) • pauliZ +
        ((bitSign b₁ * (Real.sqrt 2 / 2) : ℝ) : ℂ) • pauliX) := by
  unfold qracEnc
  rw [pureState_psiTheta_eq]
  cases b₀ <;> cases b₁ <;> simp only [qracAngle, bitSign_false, bitSign_true, one_mul, neg_mul]
  · rw [show 2 * (Real.pi / 8) = Real.pi / 4 by ring, Real.cos_pi_div_four, Real.sin_pi_div_four]
  · rw [show 2 * -(Real.pi / 8) = -(Real.pi / 4) by ring, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
  · rw [show 2 * (3 * Real.pi / 8) = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
      Real.sin_pi_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
  · rw [show 2 * -(3 * Real.pi / 8) = -(Real.pi - Real.pi / 4) by ring, Real.cos_neg,
      Real.sin_neg, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]

/-- Exact Pauli expansion of `qracEncLiteral (b₀, b₁)` (`main.tex:384-387`), showing the sign flip
on `pauliX` when `b₀ = true`. -/
theorem qracEncLiteral_pauli_form (b₀ b₁ : Bool) :
    qracEncLiteral (b₀, b₁) =
      (2⁻¹ : ℂ) • (1 + ((bitSign b₀ * (Real.sqrt 2 / 2) : ℝ) : ℂ) • pauliZ +
        ((bitSign (xor b₀ b₁) * (Real.sqrt 2 / 2) : ℝ) : ℂ) • pauliX) := by
  unfold qracEncLiteral
  rw [pureState_psiTheta_eq]
  cases b₀ <;> cases b₁ <;>
    simp only [qracAngleLiteral, Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
      bitSign_false, bitSign_true, one_mul, neg_mul]
  · rw [show 2 * (Real.pi / 8) = Real.pi / 4 by ring, Real.cos_pi_div_four, Real.sin_pi_div_four]
  · rw [show 2 * -(Real.pi / 8) = -(Real.pi / 4) by ring, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
  · rw [show 2 * (5 * Real.pi / 8) = Real.pi / 4 + Real.pi by ring, Real.cos_add_pi,
      Real.sin_add_pi, Real.cos_pi_div_four, Real.sin_pi_div_four]
  · rw [show 2 * -(5 * Real.pi / 8) = -(Real.pi / 4 + Real.pi) by ring, Real.cos_neg,
      Real.sin_neg, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_four, Real.sin_pi_div_four,
      neg_neg]

/-- Exact half-angle value `cos²(π/8) = (2 + √2) / 4`. -/
theorem cos_sq_pi_div_eight :
    Real.cos (Real.pi / 8) ^ 2 = (2 + Real.sqrt 2) / 4 := by
  have h := Real.cos_two_mul (Real.pi / 8)
  rw [show 2 * (Real.pi / 8) = Real.pi / 4 by ring, Real.cos_pi_div_four] at h
  linarith

/-- Exact half-angle value `sin²(π/8) = (2 - √2) / 4`. -/
private theorem sin_sq_pi_div_eight :
    Real.sin (Real.pi / 8) ^ 2 = (2 - Real.sqrt 2) / 4 := by
  linarith [Real.sin_sq_add_cos_sq (Real.pi / 8), cos_sq_pi_div_eight]

/-- Numerical lower bound `0.85 < cos²(π/8)` (`main.tex:690`). -/
theorem pAcc_lt_cos_sq_pi_div_eight : (85 / 100 : ℝ) < Real.cos (Real.pi / 8) ^ 2 := by
  rw [cos_sq_pi_div_eight]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  nlinarith

/-- Numerical upper bound `cos²(π/8) < 0.854` (`main.tex:397`, `503`). -/
theorem cos_sq_pi_div_eight_lt_pMax : Real.cos (Real.pi / 8) ^ 2 < (854 / 1000 : ℝ) := by
  rw [cos_sq_pi_div_eight]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  nlinarith

/-- Measuring `qracEnc (b₀, b₁)` in `μ₀` recovers `b₀` with probability `cos²(π/8)` for every
`(b₀, b₁) ∈ {0, 1}²` (`main.tex:397`, `690`). -/
theorem optimalQRAC_prob0 (b₀ b₁ : Bool) :
    qracMeas0.densityProb (qracEnc (b₀, b₁)) b₀ = Real.cos (Real.pi / 8) ^ 2 := by
  rw [cos_sq_pi_div_eight, POVM.densityProb, qracEnc_pauli_form, qracMeas0,
    POVM.ofObservable_effect]
  cases b₀ <;> cases b₁ <;>
    simp only [Bool.cond_false, Bool.cond_true, bitSign_false, bitSign_true, one_mul, neg_mul,
      Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_bool, Matrix.smul_apply,
      Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, pauliZ_apply, pauliX_apply,
      smul_eq_mul, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true] <;>
    norm_num [Complex.add_re, Complex.sub_re, Complex.mul_re] <;> ring

/-- Measuring `qracEnc (b₀, b₁)` in `μ₁` recovers `b₁` with probability `cos²(π/8)` for every
`(b₀, b₁) ∈ {0, 1}²` (`main.tex:397`, `690`). -/
theorem optimalQRAC_prob1 (b₀ b₁ : Bool) :
    qracMeas1.densityProb (qracEnc (b₀, b₁)) b₁ = Real.cos (Real.pi / 8) ^ 2 := by
  rw [cos_sq_pi_div_eight, POVM.densityProb, qracEnc_pauli_form, qracMeas1,
    POVM.ofObservable_effect]
  cases b₀ <;> cases b₁ <;>
    simp only [Bool.cond_false, Bool.cond_true, bitSign_false, bitSign_true, one_mul, neg_mul,
      Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_bool, Matrix.smul_apply,
      Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, pauliZ_apply, pauliX_apply,
      smul_eq_mul, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true] <;>
    norm_num [Complex.add_re, Complex.sub_re, Complex.mul_re] <;> ring

/-- Counterexample for the literal `main.tex:384-387` encoding: when `b₀ = true` (`10` or `11`),
measuring `qracEncLiteral (true, b₁)` in `μ₁` recovers `b₁` only with probability
`sin²(π/8) < 0.15` rather than `cos²(π/8) > 0.85`. -/
theorem literalQRAC_prob1_true (b₁ : Bool) :
    qracMeas1.densityProb (qracEncLiteral (true, b₁)) b₁ = Real.sin (Real.pi / 8) ^ 2 := by
  rw [sin_sq_pi_div_eight, POVM.densityProb, qracEncLiteral_pauli_form, qracMeas1,
    POVM.ofObservable_effect]
  cases b₁ <;>
    simp only [Bool.cond_false, Bool.cond_true, Bool.true_xor, Bool.not_false, Bool.not_true,
      bitSign_false, bitSign_true, one_mul, neg_mul, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, Fintype.sum_bool, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.one_apply, pauliZ_apply, pauliX_apply, smul_eq_mul, Bool.false_eq_true, ↓reduceIte] <;>
    norm_num [Complex.add_re, Complex.sub_re, Complex.mul_re] <;> ring

/-- Under the literal `main.tex:384-387` encoding, the uniform-average probability of recovering
`b₁` with `μ₁` is `1 / 2`, strictly below `0.85`. -/
theorem literalQRAC_avg_prob1 :
    (1 / 4 : ℝ) * ∑ b : Bool × Bool, qracMeas1.densityProb (qracEncLiteral b) b.2 = 1 / 2 := by
  have hfalse : ∀ b₁ : Bool,
      qracMeas1.densityProb (qracEncLiteral (false, b₁)) b₁ = Real.cos (Real.pi / 8) ^ 2 := by
    intro b₁
    have heq : qracEncLiteral (false, b₁) = qracEnc (false, b₁) := by
      cases b₁ <;> rfl
    rw [heq, optimalQRAC_prob1]
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  simp only [hfalse, literalQRAC_prob1_true]
  linarith [Real.sin_sq_add_cos_sq (Real.pi / 8)]

/-- Single-qubit Hadamard matrix `H = (1/√2) (X + Z)`. -/
noncomputable def hadamardMat : Matrix Bool Bool ℂ :=
  ((Real.sqrt 2 / 2 : ℝ) : ℂ) • (pauliX + pauliZ)

/-- `hadamardMat` is Hermitian. -/
theorem hadamardMat_isHermitian : hadamardMat.IsHermitian := by
  ext i j
  cases i <;> cases j <;>
    simp [hadamardMat, Matrix.conjTranspose_apply, pauliX_apply, pauliZ_apply]

/-- `hadamardMat` squares to the identity. -/
theorem hadamardMat_mul_self : hadamardMat * hadamardMat = 1 := by
  have hsq : ((Real.sqrt 2 / 2 : ℝ) : ℂ) ^ 2 = (2⁻¹ : ℂ) := by
    rw [sq, ← Complex.ofReal_mul]
    have h : (Real.sqrt 2 / 2 : ℝ) * (Real.sqrt 2 / 2) = 1 / 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [h]; norm_num
  ext i j
  cases i <;> cases j <;>
    simp only [hadamardMat, Matrix.mul_apply, Fintype.sum_bool, Matrix.smul_apply,
      Matrix.add_apply, Matrix.one_apply, pauliX_apply, pauliZ_apply, smul_eq_mul,
      Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, Bool.not_false, Bool.not_true]
  · linear_combination 2 * hsq
  · ring
  · ring
  · linear_combination 2 * hsq

/-- `hadamardMat` is unitary. -/
theorem hadamardMat_mem_unitaryGroup : hadamardMat ∈ unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, hadamardMat_isHermitian.eq,
    hadamardMat_mul_self]

/-- Conjugating `qracEnc (b₀, b₁)` by the Hadamard matrix swaps the two encoded bits `b₀` and
`b₁`. -/
theorem hadamardMat_conj_qracEnc (b₀ b₁ : Bool) :
    hadamardMat * qracEnc (b₀, b₁) * hadamardMatᴴ = qracEnc (b₁, b₀) := by
  rw [hadamardMat_isHermitian.eq, qracEnc_pauli_form b₀ b₁, qracEnc_pauli_form b₁ b₀]
  have hsq : ((Real.sqrt 2 / 2 : ℝ) : ℂ) ^ 2 = (2⁻¹ : ℂ) := by
    rw [sq, ← Complex.ofReal_mul]
    have h : (Real.sqrt 2 / 2 : ℝ) * (Real.sqrt 2 / 2) = 1 / 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [h]; norm_num
  have hHZ : hadamardMat * pauliZ * hadamardMat = pauliX := by
    ext i j
    cases i <;> cases j <;>
      simp only [hadamardMat, Matrix.mul_apply, Fintype.sum_bool, Matrix.smul_apply,
        Matrix.add_apply, pauliX_apply, pauliZ_apply, smul_eq_mul, Bool.false_eq_true,
        Bool.true_eq_false, ↓reduceIte, Bool.not_false, Bool.not_true]
    · ring
    · linear_combination 2 * hsq
    · linear_combination 2 * hsq
    · ring
  have hHX : hadamardMat * pauliX * hadamardMat = pauliZ := by
    ext i j
    cases i <;> cases j <;>
      simp only [hadamardMat, Matrix.mul_apply, Fintype.sum_bool, Matrix.smul_apply,
        Matrix.add_apply, pauliX_apply, pauliZ_apply, smul_eq_mul, Bool.false_eq_true,
        Bool.true_eq_false, ↓reduceIte, Bool.not_false, Bool.not_true]
    · linear_combination 2 * hsq
    · ring
    · ring
    · linear_combination -2 * hsq
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
    hadamardMat_mul_self, hHZ, hHX]
  congr 1
  abel

/-- Average QRAC state `ρ_{b₀} = (1/2) (E(b₀, 0) + E(b₀, 1))` (`main.tex:526`). -/
noncomputable def qracRho (b₀ : Bool) : Matrix Bool Bool ℂ :=
  (2⁻¹ : ℂ) • (qracEnc (b₀, false) + qracEnc (b₀, true))

/-- Average expansion of `qracRho`. -/
theorem qracRho_eq_avg (b₀ : Bool) :
    qracRho b₀ = (2⁻¹ : ℂ) • (qracEnc (b₀, false) + qracEnc (b₀, true)) := by
  unfold qracRho
  rfl

/-- Closed Pauli form of `qracRho b₀ = (1/2) (I + (-1)^{b₀} (√2/2) Z)`. -/
theorem qracRho_eq (b₀ : Bool) :
    qracRho b₀ =
      (2⁻¹ : ℂ) • (1 + ((bitSign b₀ * (Real.sqrt 2 / 2) : ℝ) : ℂ) • pauliZ) := by
  unfold qracRho
  rw [qracEnc_pauli_form b₀ false, qracEnc_pauli_form b₀ true]
  ext i j
  cases b₀ <;> cases i <;> cases j <;>
    simp only [bitSign_false, bitSign_true, one_mul, neg_mul, Matrix.smul_apply, Matrix.add_apply,
      Matrix.one_apply, pauliZ_apply, pauliX_apply, smul_eq_mul, Bool.false_eq_true, ↓reduceIte,
      Bool.not_false, Bool.not_true, Complex.ofReal_neg] <;>
    ring

/-- Each marginal QRAC state `qracRho b₀` is a density matrix. -/
theorem isDensityMatrix_qracRho (b₀ : Bool) : IsDensityMatrix (qracRho b₀) := by
  unfold qracRho
  have h0 := isDensityMatrix_qracEnc (b₀, false)
  have h1 := isDensityMatrix_qracEnc (b₀, true)
  refine ⟨?_, ?_⟩
  · have hhalf : (0 : ℂ) ≤ (2⁻¹ : ℂ) :=
      Complex.nonneg_iff.mpr ⟨by norm_num, by simp⟩
    exact (h0.posSemidef.add h1.posSemidef).smul hhalf
  · rw [Matrix.trace_smul, Matrix.trace_add, h0.trace_eq_one, h1.trace_eq_one, smul_eq_mul]
    norm_num

/-- Optimality of `cos²(π/8)` for decoding `b₀` from the optimal $2 \mapsto 1$ QRAC
(`main.tex:397`, `724`): no single-qubit POVM `E` recovers `b₀` with average probability exceeding
`cos²(π/8)`. -/
theorem qrac_single_qubit_opt_bound (E : POVM Bool Bool) :
    (1 / 2 : ℝ) * (E.densityProb (qracRho false) false + E.densityProb (qracRho true) true) ≤
      Real.cos (Real.pi / 8) ^ 2 := by
  have hsum := E.sum_densityProb (qracRho true)
  rw [Fintype.sum_bool, (isDensityMatrix_qracRho true).trace_eq_one, Complex.one_re] at hsum
  have hE0 := E.posSemidef false
  have hE1 := E.posSemidef true
  have hadd := congrArg (fun M : Matrix Bool Bool ℂ ↦ M) E.sum_effect
  rw [Fintype.sum_bool] at hadd
  have h00_nn : 0 ≤ (E.effect false false false).re := by
    have h := (Complex.nonneg_iff.mp (hE0.diag_nonneg (i := false))).1
    exact h
  have h11_nn : 0 ≤ (E.effect false true true).re := by
    have h := (Complex.nonneg_iff.mp (hE0.diag_nonneg (i := true))).1
    exact h
  have h00_le : (E.effect false false false).re ≤ 1 := by
    have h := (Complex.nonneg_iff.mp (hE1.diag_nonneg (i := false))).1
    have hsum0 := congrArg (fun M : Matrix Bool Bool ℂ ↦ (M false false).re) hadd
    simp only [Matrix.add_apply, Matrix.one_apply_eq, Complex.add_re, Complex.one_re] at hsum0
    linarith
  have h11_le : (E.effect false true true).re ≤ 1 := by
    have h := (Complex.nonneg_iff.mp (hE1.diag_nonneg (i := true))).1
    have hsum1 := congrArg (fun M : Matrix Bool Bool ℂ ↦ (M true true).re) hadd
    simp only [Matrix.add_apply, Matrix.one_apply_eq, Complex.add_re, Complex.one_re] at hsum1
    linarith
  have hdiff : E.densityProb (qracRho false) false - E.densityProb (qracRho true) false =
      (Real.sqrt 2 / 2) * ((E.effect false false false).re - (E.effect false true true).re) := by
    simp only [POVM.densityProb, qracRho_eq, bitSign_false, bitSign_true, one_mul, neg_mul,
      Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_bool, Matrix.smul_apply,
      Matrix.add_apply, Matrix.one_apply, pauliZ_apply, smul_eq_mul, Bool.false_eq_true, ↓reduceIte,
      Complex.ofReal_neg, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im]
    norm_num
    ring
  rw [cos_sq_pi_div_eight]
  have hsqrt : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  nlinarith

/-! ### Quantum Instruments -/

/-- A finite-dimensional **quantum instrument** with classical outcomes `A`, input register `ι`,
output register `ι'`, and Kraus index `κ`: a family of Kraus operators `{K_{a, k}}` satisfying
`∑_{a, k} K_{a, k}† K_{a, k} = I_ι`. -/
@[ext]
structure QuantumInstrument (A ι ι' κ : Type*) [Fintype A] [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [Fintype κ] where
  /-- Kraus operator `K_{a, k}` for classical outcome `a` and branch `k`. -/
  kraus : A → κ → Matrix ι' ι ℂ
  /-- Trace-preservation (completeness) condition `∑_{a, k} K_{a, k}† K_{a, k} = I`. -/
  sum_kraus : ∑ a : A, ∑ k : κ, (kraus a k)ᴴ * kraus a k = 1

namespace QuantumInstrument

variable {A ι ι' κ : Type*} [Fintype A] [Fintype ι] [DecidableEq ι] [Fintype ι'] [Fintype κ]

/-- Unnormalized post-measurement sub-state `I_a(ρ) = ∑_k K_{a, k} ρ K_{a, k}†` for outcome `a`. -/
noncomputable def apply (I : QuantumInstrument A ι ι' κ) (a : A) (ρ : Matrix ι ι ℂ) :
    Matrix ι' ι' ℂ :=
  ∑ k : κ, I.kraus a k * ρ * (I.kraus a k)ᴴ

/-- Marginal quantum channel `∑_a I_a(ρ)` obtained by discarding the classical outcome `a`. -/
noncomputable def marginalChannel (I : QuantumInstrument A ι ι' κ) (ρ : Matrix ι ι ℂ) :
    Matrix ι' ι' ℂ :=
  ∑ a : A, I.apply a ρ

/-- Classical-quantum channel `∑_a |a⟩⟨a| ⊗ I_a(ρ)` retaining both the classical outcome `a` and
the post-measurement quantum state. -/
noncomputable def cqChannel [DecidableEq A] (I : QuantumInstrument A ι ι' κ) (ρ : Matrix ι ι ℂ) :
    Matrix (A × ι') (A × ι') ℂ :=
  ∑ a : A, Matrix.single a a (1 : ℂ) ⊗ₖ I.apply a ρ

/-- The POVM `{E_a}` induced by a quantum instrument, with effects
`E_a = ∑_k K_{a, k}† K_{a, k}`. -/
noncomputable def toPOVM (I : QuantumInstrument A ι ι' κ) : POVM A ι where
  effect a := ∑ k : κ, (I.kraus a k)ᴴ * I.kraus a k
  posSemidef a := Matrix.posSemidef_sum _ fun k _ ↦
    Matrix.posSemidef_conjTranspose_mul_self (I.kraus a k)
  sum_effect := I.sum_kraus

/-- Dual (Heisenberg-picture) branch map `I_a^*(B) = ∑_k K_{a, k}† B K_{a, k}`. -/
noncomputable def dualApply (I : QuantumInstrument A ι ι' κ) (a : A) (B : Matrix ι' ι' ℂ) :
    Matrix ι ι ℂ :=
  ∑ k : κ, (I.kraus a k)ᴴ * B * I.kraus a k

/-- `apply` is additive in the state matrix. -/
theorem apply_add (I : QuantumInstrument A ι ι' κ) (a : A) (ρ σ : Matrix ι ι ℂ) :
    I.apply a (ρ + σ) = I.apply a ρ + I.apply a σ := by
  simp only [apply, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]

/-- `apply` preserves subtraction. -/
theorem apply_sub (I : QuantumInstrument A ι ι' κ) (a : A) (ρ σ : Matrix ι ι ℂ) :
    I.apply a (ρ - σ) = I.apply a ρ - I.apply a σ := by
  simp only [apply, Matrix.mul_sub, Matrix.sub_mul, Finset.sum_sub_distrib]

/-- `apply` is `ℂ`-homogeneous in the state matrix. -/
theorem apply_smul (I : QuantumInstrument A ι ι' κ) (a : A) (c : ℂ) (ρ : Matrix ι ι ℂ) :
    I.apply a (c • ρ) = c • I.apply a ρ := by
  simp only [apply, Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum]

/-- Branch expansion of `apply` as a Kraus sum. -/
theorem apply_eq_sum (I : QuantumInstrument A ι ι' κ) (a : A) (ρ : Matrix ι ι ℂ) :
    I.apply a ρ = ∑ k : κ, I.kraus a k * ρ * (I.kraus a k)ᴴ := by
  unfold apply
  rfl

/-- Effect formula for `I.toPOVM`. -/
theorem toPOVM_effect (I : QuantumInstrument A ι ι' κ) (a : A) :
    I.toPOVM.effect a = ∑ k : κ, (I.kraus a k)ᴴ * I.kraus a k := by
  unfold toPOVM
  rfl

/-- `cqChannel` expansion as a block-diagonal sum over classical outcomes. -/
theorem cqChannel_eq_sum [DecidableEq A] (I : QuantumInstrument A ι ι' κ) (ρ : Matrix ι ι ℂ) :
    I.cqChannel ρ = ∑ a : A, Matrix.single a a (1 : ℂ) ⊗ₖ I.apply a ρ := by
  unfold cqChannel
  rfl

/-- `cqChannel` preserves subtraction. -/
theorem cqChannel_sub [DecidableEq A] (I : QuantumInstrument A ι ι' κ) (ρ σ : Matrix ι ι ℂ) :
    I.cqChannel (ρ - σ) = I.cqChannel ρ - I.cqChannel σ := by
  ext ⟨a₁, i₁⟩ ⟨a₂, i₂⟩
  simp [cqChannel, apply_sub, Matrix.kroneckerMap_apply, mul_sub, Finset.sum_sub_distrib]

/-- `cqChannel` is `ℂ`-homogeneous in the state matrix. -/
theorem cqChannel_smul [DecidableEq A] (I : QuantumInstrument A ι ι' κ) (c : ℂ)
    (ρ : Matrix ι ι ℂ) : I.cqChannel (c • ρ) = c • I.cqChannel ρ := by
  ext ⟨a₁, i₁⟩ ⟨a₂, i₂⟩
  simp [cqChannel, apply_smul, Matrix.kroneckerMap_apply, Finset.mul_sum, mul_left_comm]

/-- `apply` preserves positive semidefiniteness. -/
theorem apply_posSemidef (I : QuantumInstrument A ι ι' κ) (a : A) {ρ : Matrix ι ι ℂ}
    (hρ : ρ.PosSemidef) : (I.apply a ρ).PosSemidef :=
  Matrix.posSemidef_sum _ fun k _ ↦ hρ.mul_mul_conjTranspose_same (I.kraus a k)

/-- `dualApply` preserves positive semidefiniteness. -/
theorem dualApply_posSemidef (I : QuantumInstrument A ι ι' κ) (a : A) {B : Matrix ι' ι' ℂ}
    (hB : B.PosSemidef) : (I.dualApply a B).PosSemidef :=
  Matrix.posSemidef_sum _ fun k _ ↦ hB.conjTranspose_mul_mul_same (I.kraus a k)

/-- Adjointness of `dualApply` and `apply` under trace pairing. -/
theorem trace_mul_apply (I : QuantumInstrument A ι ι' κ) (a : A)
    (B : Matrix ι' ι' ℂ) (ρ : Matrix ι ι ℂ) :
    (B * I.apply a ρ).trace = (I.dualApply a B * ρ).trace := by
  simp only [apply, dualApply, Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Matrix.mul_assoc B, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]

/-- The trace of `I.apply a ρ` equals `Tr(E_a ρ)`. -/
theorem trace_apply (I : QuantumInstrument A ι ι' κ) (a : A) (ρ : Matrix ι ι ℂ) :
    (I.apply a ρ).trace = (I.toPOVM.effect a * ρ).trace := by
  simp only [apply, toPOVM, Matrix.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.trace_mul_cycle]

/-- Real part of `Tr(I.apply a ρ)` equals `I.toPOVM.densityProb ρ a`. -/
theorem re_trace_apply (I : QuantumInstrument A ι ι' κ) (a : A) (ρ : Matrix ι ι ℂ) :
    (I.apply a ρ).trace.re = I.toPOVM.densityProb ρ a :=
  congrArg Complex.re (I.trace_apply a ρ)

/-- The traces of `I.apply a ρ` sum to `Tr(ρ)`. -/
theorem sum_trace_apply (I : QuantumInstrument A ι ι' κ) (ρ : Matrix ι ι ℂ) :
    ∑ a : A, (I.apply a ρ).trace = ρ.trace := by
  simp_rw [I.trace_apply]
  rw [← Matrix.trace_sum, ← Finset.sum_mul, I.toPOVM.sum_effect, Matrix.one_mul]

/-- The marginal channel preserves density matrices. -/
theorem marginalChannel_isDensityMatrix (I : QuantumInstrument A ι ι' κ) {ρ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) : IsDensityMatrix (I.marginalChannel ρ) := by
  refine ⟨Matrix.posSemidef_sum _ fun a _ ↦ I.apply_posSemidef a hρ.posSemidef, ?_⟩
  rw [marginalChannel, Matrix.trace_sum, I.sum_trace_apply, hρ.trace_eq_one]

/-- The classical-quantum channel preserves density matrices. -/
theorem cqChannel_isDensityMatrix [DecidableEq A] (I : QuantumInstrument A ι ι' κ)
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) : IsDensityMatrix (I.cqChannel ρ) := by
  refine ⟨Matrix.posSemidef_sum _ fun a _ ↦ ?_, ?_⟩
  · have hsing : (Matrix.single a a (1 : ℂ)).PosSemidef := by
      have h : Matrix.single a a (1 : ℂ) =
          (Matrix.single a a (1 : ℂ))ᴴ * Matrix.single a a (1 : ℂ) := by
        rw [Matrix.conjTranspose_single, star_one, Matrix.single_mul_single_same, one_mul]
      rw [h]
      exact Matrix.posSemidef_conjTranspose_mul_self _
    exact hsing.kronecker (I.apply_posSemidef a hρ.posSemidef)
  · rw [cqChannel, Matrix.trace_sum]
    have htr : ∀ a : A, (Matrix.single a a (1 : ℂ) ⊗ₖ I.apply a ρ).trace = (I.apply a ρ).trace := by
      intro a
      rw [Matrix.trace_kronecker, Matrix.trace_single_eq_same, one_mul]
    simp_rw [htr, I.sum_trace_apply, hρ.trace_eq_one]

/-- The marginal channel is obtained from `cqChannel` by tracing out the classical register. -/
theorem partialTraceLeft_cqChannel [DecidableEq A] (I : QuantumInstrument A ι ι' κ)
    (ρ : Matrix ι ι ℂ) : partialTraceLeft (I.cqChannel ρ) = I.marginalChannel ρ := by
  rw [cqChannel, partialTraceLeft_sum, marginalChannel]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [partialTraceLeft_kronecker, Matrix.trace_single_eq_same, one_smul]

/-- `dualApply` sums to `toPOVM.effect` when evaluated at the identity. -/
theorem dualApply_one [DecidableEq ι'] (I : QuantumInstrument A ι ι' κ) (a : A) :
    I.dualApply a 1 = I.toPOVM.effect a := by
  simp only [dualApply, Matrix.mul_one, toPOVM]

/-- `dualApply` is additive in the observable matrix. -/
theorem dualApply_add (I : QuantumInstrument A ι ι' κ) (a : A) (B C : Matrix ι' ι' ℂ) :
    I.dualApply a (B + C) = I.dualApply a B + I.dualApply a C := by
  simp only [dualApply, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]

/-- `dualApply` preserves subtraction. -/
theorem dualApply_sub (I : QuantumInstrument A ι ι' κ) (a : A) (B C : Matrix ι' ι' ℂ) :
    I.dualApply a (B - C) = I.dualApply a B - I.dualApply a C := by
  simp only [dualApply, Matrix.mul_sub, Matrix.sub_mul, Finset.sum_sub_distrib]

/-- `dualApply` is `ℂ`-homogeneous in the observable matrix. -/
theorem dualApply_smul (I : QuantumInstrument A ι ι' κ) (a : A) (c : ℂ) (B : Matrix ι' ι' ℂ) :
    I.dualApply a (c • B) = c • I.dualApply a B := by
  simp only [dualApply, Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum]

/-- `dualApply` maps zero to zero. -/
theorem dualApply_zero (I : QuantumInstrument A ι ι' κ) (a : A) :
    I.dualApply a 0 = 0 := by
  simp only [dualApply, Matrix.mul_zero, Matrix.zero_mul, Finset.sum_const_zero]

/-- `apply` maps zero to zero. -/
theorem apply_zero (I : QuantumInstrument A ι ι' κ) (a : A) :
    I.apply a 0 = 0 := by
  simp only [apply, Matrix.mul_zero, Matrix.zero_mul, Finset.sum_const_zero]

/-- Summing `I.dualApply a 1` over all outcomes `a` yields the identity (unitality). -/
theorem sum_dualApply_one [DecidableEq ι'] (I : QuantumInstrument A ι ι' κ) :
    ∑ a : A, I.dualApply a 1 = 1 := by
  simp_rw [I.dualApply_one]
  exact I.toPOVM.sum_effect

end QuantumInstrument

/-! ### Section 2.3: One-Time Memories and At-Most-One-Query Simulators -/

/-- A **One-Time Memory (OTM)** protocol (`def:otmcorr`, `main.tex:476-483`) parameterized by
security parameter `n : ℕ`, message space `Msg`, classical auxiliary/oracle type `Aux n`, and
quantum register basis `Reg n`. -/
@[ext]
structure OneTimeMemory (Msg : Type*) (Aux : ℕ → Type*) (Reg : ℕ → Type*)
    [∀ n, Fintype (Reg n)] where
  /-- Preparation algorithm `OTMPrep(n, m₀, m₁)` outputting `(aux, ρ)`. -/
  prep : (n : ℕ) → Msg → Msg → PMF (Aux n × Matrix (Reg n) (Reg n) ℂ)
  /-- Every state output by `prep` is a valid density matrix. -/
  prep_isDensityMatrix : ∀ n m₀ m₁ pair, pair ∈ (prep n m₀ m₁).support →
    IsDensityMatrix pair.2
  /-- Reading algorithm `OTMRead(aux, ρ, α)` returning `some m` or failure `none` (`⊥`). -/
  read : (n : ℕ) → Aux n → Matrix (Reg n) (Reg n) ℂ → Bool → PMF (Option Msg)

/-- The output distribution of `OTMRead(OTMPrep(n, m₀, m₁), α)`. -/
noncomputable def OneTimeMemory.eval {Msg : Type*} {Aux Reg : ℕ → Type*} [∀ n, Fintype (Reg n)]
    (otm : OneTimeMemory Msg Aux Reg) (n : ℕ) (m₀ m₁ : Msg) (α : Bool) : PMF (Option Msg) :=
  (otm.prep n m₀ m₁).bind fun pair ↦ otm.read n pair.1 pair.2 α

/-- Bind characterization of `OneTimeMemory.eval`. -/
theorem OneTimeMemory.eval_eq {Msg : Type*} {Aux Reg : ℕ → Type*} [∀ n, Fintype (Reg n)]
    (otm : OneTimeMemory Msg Aux Reg) (n : ℕ) (m₀ m₁ : Msg) (α : Bool) :
    otm.eval n m₀ m₁ α = (otm.prep n m₀ m₁).bind fun pair ↦ otm.read n pair.1 pair.2 α := by
  unfold OneTimeMemory.eval
  rfl

/-- Failure probability `1 - Pr[OTMRead(OTMPrep(n, m₀, m₁), α) = m_α]` as a nonnegative real. -/
noncomputable def OneTimeMemory.failProb {Msg : Type*} {Aux Reg : ℕ → Type*}
    [∀ n, Fintype (Reg n)] (otm : OneTimeMemory Msg Aux Reg) (n : ℕ) (m₀ m₁ : Msg)
    (α : Bool) : ℝ≥0 :=
  Real.toNNReal (1 - (otm.eval n m₀ m₁ α (some (if α then m₁ else m₀))).toReal)

/-- Explicit formula for `OneTimeMemory.failProb`. -/
theorem OneTimeMemory.failProb_eq {Msg : Type*} {Aux Reg : ℕ → Type*} [∀ n, Fintype (Reg n)]
    (otm : OneTimeMemory Msg Aux Reg) (n : ℕ) (m₀ m₁ : Msg) (α : Bool) :
    otm.failProb n m₀ m₁ α =
      Real.toNNReal (1 - (otm.eval n m₀ m₁ α (some (if α then m₁ else m₀))).toReal) := by
  unfold OneTimeMemory.failProb
  rfl

/-- Correctness of an OTM protocol (`def:otmcorr`, `thm:otmCorrect`, `main.tex:481`, `677-687`):
for all `m₀, m₁` and `α ∈ {0, 1}`, the failure probability is negligible in `n`. -/
def OneTimeMemory.IsCorrect {Msg : Type*} {Aux Reg : ℕ → Type*} [∀ n, Fintype (Reg n)]
    (otm : OneTimeMemory Msg Aux Reg) : Prop :=
  ∀ m₀ m₁ : Msg, ∀ α : Bool, Cslib.Crypto.Negligible (fun n ↦ otm.failProb n m₀ m₁ α)

/-- Characterization of `OneTimeMemory.IsCorrect`. -/
theorem OneTimeMemory.isCorrect_iff {Msg : Type*} {Aux Reg : ℕ → Type*} [∀ n, Fintype (Reg n)]
    (otm : OneTimeMemory Msg Aux Reg) :
    otm.IsCorrect ↔
      ∀ m₀ m₁ : Msg, ∀ α : Bool, Cslib.Crypto.Negligible (fun n ↦ otm.failProb n m₀ m₁ α) := by
  unfold OneTimeMemory.IsCorrect
  rfl

/-- A simulator that makes **at most one** classical query to the ideal OTM oracle
`g : Bool → Msg` (`def:otmSound`, `main.tex:485-494`). Phase 1 makes zero queries to `g` and
either terminates directly (`Sum.inl out`) or emits a single query bit `α : Bool` together with
saved state `st : State`; Phase 2 receives `g α` and produces the final output distribution. -/
@[ext]
structure OneQuerySimulator (Msg Out State : Type*) where
  /-- Zero-query phase returning either a final output or a single oracle query `α` and state. -/
  phase1 : PMF (Out ⊕ (Bool × State))
  /-- Post-query phase producing the final output distribution from `(α, st, g α)`. -/
  phase2 : Bool → State → Msg → PMF Out

/-- Execution of a `OneQuerySimulator` with oracle access to `g : Bool → Msg`. -/
noncomputable def OneQuerySimulator.run {Msg Out State : Type*}
    (sim : OneQuerySimulator Msg Out State) (g : Bool → Msg) : PMF Out :=
  sim.phase1.bind fun
    | Sum.inl out => PMF.pure out
    | Sum.inr (α, st) => sim.phase2 α st (g α)

/-- Bind characterization of `OneQuerySimulator.run`. -/
theorem OneQuerySimulator.run_eq {Msg Out State : Type*}
    (sim : OneQuerySimulator Msg Out State) (g : Bool → Msg) :
    sim.run g = sim.phase1.bind fun
      | Sum.inl out => PMF.pure out
      | Sum.inr (α, st) => sim.phase2 α st (g α) := by
  unfold OneQuerySimulator.run
  rfl

/-- Ideal one-time-memory oracle `g^{m₀, m₁}(α) = m_α` (`main.tex:487`). -/
def idealOTMOracle {Msg : Type*} (m₀ m₁ : Msg) (α : Bool) : Msg :=
  if α then m₁ else m₀

@[simp] theorem idealOTMOracle_false {Msg : Type*} (m₀ m₁ : Msg) :
    idealOTMOracle m₀ m₁ false = m₀ := by
  unfold idealOTMOracle
  rfl

@[simp] theorem idealOTMOracle_true {Msg : Type*} (m₀ m₁ : Msg) :
    idealOTMOracle m₀ m₁ true = m₁ := by
  unfold idealOTMOracle
  rfl

end Papers.arxiv_2501_04168
