module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrii Kurkin, Kevin Shen, Susanne Pielawa,
   Hao Wang, Vedran Dunjko, "Note on the Universality of Parameterized IQP Circuits with Hidden
   Units for Generating Probability Distributions", arXiv:2504.05997,
   https://arxiv.org/abs/2504.05997. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2504_05997.Defs
public import Papers.arxiv_2504_05997.SparseDecomposition

import CslibFrontier.Foundations.BooleanAnalysis.HadamardRectangles
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Universality of Parameterized IQP Circuits with Hidden Qubits (Lemmas 2–3 and Theorem 1)

This module formalizes Section 3.2 (`Exact universality`) and the non-universality remark in
Section 3.3 (`main.tex:182-270, 331-351`, `arXiv:2504.05997`):

* **Lemma 2** (`main.tex:184-206`): the reduced density
  matrix `ρ₂` on the final `n` qubits (with the final Hadamard layer omitted) decomposes as the
  uniform mixture `(1 / 2^m) ∑_k |ψ_k⟩⟨ψ_k|` of `2^m` phase-parameterized UMA states
  (`lemma2_reduced_density_decomposition`), and after the final Hadamard layer the marginal output
  distribution is the uniform mixture of the `2^m` component IQP distributions
  (`iqpHiddenMarginal_eq_uniform_mixture`).
* **Lemma 3** (`main.tex:210-270`): UMA
  properties of Pauli-`X` basis states and two-state superpositions (`isUMA_pauliXBasisKet`,
  `isUMA_two_pauliXBasisKet`), encoding any normalized two-state measurement distribution
  (`lemma3_encode_two_sparse_superposition`), and encoding any 2-sparse probability distribution
  `q : PMF (Fin n → Bool)` exactly in `umaState θ` (`lemma3_encode_two_sparse_pmf`). Also includes
  compiling witnesses documenting two minor statement slips in `main.tex:211-212`
  (`not_isUMA_equal_plus_minus` and `lemma3_equal_strings_discrepancy`).
* **Theorem 1** (`main.tex:333-343`, *Exact universality of IQP-circuits with hidden qubits*):
  every probability distribution `p` over `{0,1}^n` is generated exactly by an IQP circuit with
  `n` visible qubits and `m = n + 1` hidden qubits (`theorem1_exact_universality` and its
  Pauli-`X` gate-sequence form `theorem1_exact_universality_pauliX`).
* **Optimality remark witness** (`main.tex:87, 349-350`): the 2-qubit distribution
  `(1/3, 1/3, 1/3, 0)` cannot be produced by any 2-qubit IQP circuit with `0` hidden units
  (`iqpOutputDist_two_qubit_not_universal`), demonstrating non-vacuity and necessity of hidden
  qubits.
-/

public section

namespace Papers.arxiv_2504_05997

open Cslib.Quantum Cslib.BitString Matrix Finset
open scoped Kronecker

/-! ### Lemma 2: Reduced density matrix decomposition -/

/-- **Lemma 2** (`main.tex:184-206`): for an `(m + n)`-qubit
IQP circuit with diagonal phase matrix `D(θ)` and the final layer of Hadamard gates omitted, the
reduced density matrix `ρ₂` of the final `n`-qubit subsystem equals the uniform mixture
`2^{-m} ∑_{k ∈ {0,1}^m} |ψ_k⟩⟨ψ_k|` of `n`-qubit phase-parameterized UMA states. -/
theorem lemma2_reduced_density_decomposition (m n : ℕ)
    (θ : (Fin m → Bool) → (Fin n → Bool) → ℝ) :
    iqpPreHadamardReducedDensity m n θ =
      (((2 : ℝ) ^ m)⁻¹ : ℂ) • ∑ k : Fin m → Bool, pureState (umaState (θ k)) := by
  ext y y'
  simp only [iqpPreHadamardReducedDensity_apply, iqpPreHadamardDensity_apply,
    pureState_apply, iqpPreHadamardState_apply_append, umaState_apply,
    Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, star_mul', Complex.star_def,
    Complex.conj_ofReal, Finset.mul_sum]
  have hscale :
      (((Real.sqrt (2 ^ (m + n)))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (2 ^ (m + n)))⁻¹ : ℝ) : ℂ) =
        (((2 : ℝ) ^ m)⁻¹ : ℂ) *
          ((((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ)) := by
    have hreal :
        (Real.sqrt (2 ^ (m + n)))⁻¹ * (Real.sqrt (2 ^ (m + n)))⁻¹ =
          ((2 : ℝ) ^ m)⁻¹ * ((Real.sqrt (2 ^ n))⁻¹ * (Real.sqrt (2 ^ n))⁻¹) := by
      rw [← mul_inv, ← mul_inv, Real.mul_self_sqrt (by positivity),
        Real.mul_self_sqrt (by positivity), pow_add, mul_inv]
    exact_mod_cast hreal
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  calc
    (((Real.sqrt (2 ^ (m + n)))⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ k y : ℂ)) *
        ((((Real.sqrt (2 ^ (m + n)))⁻¹ : ℝ) : ℂ) *
          (starRingEnd ℂ) (Complex.exp (Complex.I * (θ k y' : ℂ))))
      = ((((Real.sqrt (2 ^ (m + n)))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (2 ^ (m + n)))⁻¹ : ℝ) : ℂ)) *
          (Complex.exp (Complex.I * (θ k y : ℂ)) *
            (starRingEnd ℂ) (Complex.exp (Complex.I * (θ k y' : ℂ)))) := by ring
    _ = (((2 : ℝ) ^ m)⁻¹ : ℂ) *
          ((((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ k y : ℂ)) *
            ((((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) *
              (starRingEnd ℂ) (Complex.exp (Complex.I * (θ k y' : ℂ))))) := by
          rw [hscale]; ring

/-- The reduced density matrix on the final `n` visible qubits after the complete IQP circuit is
the uniform mixture `2^{-m} ∑_k |H^{⊗ n} ψ_k⟩⟨H^{⊗ n} ψ_k|` (`main.tex:337-338`). -/
theorem iqpHiddenReducedDensity_eq_uniform_mixture (m n : ℕ)
    (θ : (Fin m → Bool) → (Fin n → Bool) → ℝ) :
    iqpHiddenReducedDensity m n θ =
      (((2 : ℝ) ^ m)⁻¹ : ℂ) •
        ∑ k : Fin m → Bool, pureState ((hadamardLayer n).eval (umaState (θ k))) := by
  have hfactor :
      ((hadamardLayer m).matrix.val ⊗ₖ (hadamardLayer n).matrix.val) =
        ((hadamardLayer m).matrix.val ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) *
          ((1 : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) ⊗ₖ (hadamardLayer n).matrix.val) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have hconj :
      iqpHiddenReducedDensity m n θ =
        (hadamardLayer n).matrix.val *
          iqpPreHadamardReducedDensity m n θ *
          (hadamardLayer n).matrix.valᴴ := by
    rw [iqpHiddenReducedDensity_eq_partialTraceLeft, iqpFullDensity_eq_conj, hfactor,
      conjTranspose_mul]
    have hassoc :
        ((hadamardLayer m).matrix.val ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) *
          ((1 : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) ⊗ₖ (hadamardLayer n).matrix.val) *
          iqpPreHadamardDensity m n θ *
          (((1 : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) ⊗ₖ (hadamardLayer n).matrix.val)ᴴ *
            ((hadamardLayer m).matrix.val ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ))ᴴ) =
        ((hadamardLayer m).matrix.val ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) *
          (((1 : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) ⊗ₖ (hadamardLayer n).matrix.val) *
            iqpPreHadamardDensity m n θ *
            ((1 : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) ⊗ₖ (hadamardLayer n).matrix.val)ᴴ) *
          ((hadamardLayer m).matrix.val ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ))ᴴ := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, partialTraceLeft_conj_unitary (hadamardLayer m).matrix.2]
    let I_m : Matrix (Fin m → Bool) (Fin m → Bool) ℂ := 1
    let U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := (hadamardLayer n).matrix.val
    let ρ : Matrix ((Fin m → Bool) × (Fin n → Bool)) ((Fin m → Bool) × (Fin n → Bool)) ℂ :=
      iqpPreHadamardDensity m n θ
    have hleft : ∀ x y c d,
        ((I_m ⊗ₖ U) * ρ) (x, y) (c, d) =
          ∑ b : Fin n → Bool, U y b * ρ (x, b) (c, d) := by
      intro x y c d
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single x]
      · refine Finset.sum_congr rfl fun b _ ↦ ?_
        simp [I_m, Matrix.kroneckerMap_apply]
      · intro a _ hax
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        simp [I_m, Matrix.kroneckerMap_apply, hax.symm]
      · simp
    ext y y'
    rw [partialTraceLeft_apply]
    have hterm : ∀ x : Fin m → Bool,
        ((I_m ⊗ₖ U) * ρ * (I_m ⊗ₖ U)ᴴ) (x, y) (x, y') =
          ∑ d : Fin n → Bool, (∑ b : Fin n → Bool, U y b * ρ (x, b) (x, d)) * Uᴴ d y' := by
      intro x
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single x]
      · refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [hleft, conjTranspose_kronecker]
        simp [I_m, Matrix.kroneckerMap_apply]
      · intro c _ hcx
        refine Finset.sum_eq_zero fun d _ ↦ ?_
        rw [conjTranspose_kronecker]
        simp [I_m, Matrix.kroneckerMap_apply, hcx]
      · simp
    change ∑ x : Fin m → Bool, ((I_m ⊗ₖ U) * ρ * (I_m ⊗ₖ U)ᴴ) (x, y) (x, y') =
      (U * iqpPreHadamardReducedDensity m n θ * Uᴴ) y y'
    simp_rw [hterm]
    simp only [Matrix.mul_apply, iqpPreHadamardReducedDensity_apply, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Finset.sum_comm]
  rw [hconj, lemma2_reduced_density_decomposition, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_sum, Matrix.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ (pureState_hadamard_eq_conj (umaState (θ k))).symm

/-- Corollary of **Lemma 2** (`main.tex:338-340`): the marginal output distribution on the final
`n` qubits of an `(m + n)`-qubit IQP circuit is the uniform mixture of the `2^m` component
distributions `iqpOutputDist n (θ k)`. -/
theorem iqpHiddenMarginal_eq_uniform_mixture (m n : ℕ)
    (θ : (Fin m → Bool) → (Fin n → Bool) → ℝ) :
    iqpHiddenMarginal m n θ =
      (Cslib.Probability.PMF.uniformOfFintype (Fin m → Bool)).bind fun k ↦
        iqpOutputDist n (θ k) := by
  ext b
  rw [iqpHiddenMarginal_eq_measureDensity_reduced, POVM.measureDensity_apply,
    POVM.densityProb_basis, iqpHiddenReducedDensity_eq_uniform_mixture, PMF.bind_apply,
    tsum_fintype]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hre :
      (((((2 : ℝ) ^ m)⁻¹ : ℂ) •
          ∑ k : Fin m → Bool, pureState ((hadamardLayer n).eval (umaState (θ k)))) b b).re =
        ((2 : ℝ) ^ m)⁻¹ *
          ∑ k : Fin m → Bool, ‖((hadamardLayer n).eval (umaState (θ k))).ofLp b‖ ^ 2 := by
    simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, pureState_apply,
      Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hcast : (((2 : ℝ) ^ m)⁻¹ : ℂ) = ((((2 : ℝ) ^ m)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, ← Complex.ofReal_sum, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hre, Finset.mul_sum,
    ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by positivity]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, iqpOutputDist_apply, ENNReal.ofReal_mul (inv_nonneg.mpr h2pos.le),
    ENNReal.ofReal_inv_of_pos h2pos]
  simp

/-! ### Lemma 3: Encoding 2-sparse distributions in phase-parameterized UMA states -/

/-- Every Pauli-`X` basis state `|s̃⟩ = H^{⊗ n} |s⟩` is UMA (`main.tex:216`). -/
theorem isUMA_pauliXBasisKet {n : ℕ} (s : Fin n → Bool) : IsUMA (pauliXBasisKet s) := by
  rw [isUMA_iff]
  intro y
  rw [pauliXBasisKet_apply, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_signVal, mul_one, abs_of_nonneg (by positivity)]

/-- Orthonormality of the Pauli-`X` basis `{|s̃⟩}` (`main.tex:339-340`). -/
theorem inner_pauliXBasisKet {n : ℕ} (s₁ s₂ : Fin n → Bool) :
    @inner ℂ _ _ (pauliXBasisKet s₁) (pauliXBasisKet s₂) = if s₁ = s₂ then 1 else 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change ∑ y : Fin n → Bool, (pauliXBasisKet s₂).ofLp y * star ((pauliXBasisKet s₁).ofLp y) = _
  simp only [pauliXBasisKet_apply, star_mul', Complex.star_def, Complex.conj_ofReal]
  have hscale :
      (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) =
        (((2 : ℝ) ^ n)⁻¹ : ℂ) := by
    have hreal : (Real.sqrt (2 ^ n))⁻¹ * (Real.sqrt (2 ^ n))⁻¹ = ((2 : ℝ) ^ n)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
    exact_mod_cast hreal
  have hterm : ∀ y : Fin n → Bool,
      (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) * (signVal (y ⬝ᵥ s₂) : ℂ) *
        ((((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) * (signVal (y ⬝ᵥ s₁) : ℂ)) =
      (((2 : ℝ) ^ n)⁻¹ : ℂ) * ((signVal (s₁ ⬝ᵥ y) : ℂ) * (signVal (s₂ ⬝ᵥ y) : ℂ)) := by
    intro y
    rw [dotProduct_comm y s₁, dotProduct_comm y s₂, ← hscale]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  have horth := sum_signVal_dotProduct_mul_signVal_dotProduct s₁ s₂
  have hcast :
      (∑ y : Fin n → Bool, (signVal (s₁ ⬝ᵥ y) : ℂ) * (signVal (s₂ ⬝ᵥ y) : ℂ)) =
        ((∑ y : Fin n → Bool, signVal (s₁ ⬝ᵥ y) * signVal (s₂ ⬝ᵥ y) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast, horth, Fintype.card_fin]
  have h2ne : ((2 : ℂ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
  split_ifs
  · push_cast
    exact inv_mul_cancel₀ h2ne
  · simp

/-- Explicit phase assignment encoding the two-state UMA superposition
`((1 + e^{i φ}) / 2) |s̃₁⟩ + ((1 - e^{i φ}) / 2) |s̃₂⟩` (`main.tex:217-270`). -/
noncomputable def twoSparsePhase {n : ℕ} (s₁ s₂ : Fin n → Bool) (φ : ℝ) :
    (Fin n → Bool) → ℝ :=
  fun y ↦ (if y ⬝ᵥ s₁ then Real.pi else 0) + (if y ⬝ᵥ (s₁ + s₂) then φ else 0)

/-- The phase-parameterized state `umaState (twoSparsePhase s₁ s₂ φ)` equals the exact two-state
Pauli-`X` superposition `((1 + e^{i φ}) / 2) |s̃₁⟩ + ((1 - e^{i φ}) / 2) |s̃₂⟩`. -/
theorem umaState_twoSparsePhase {n : ℕ} (s₁ s₂ : Fin n → Bool) (φ : ℝ) :
    umaState (twoSparsePhase s₁ s₂ φ) =
      ((1 + Complex.exp (Complex.I * (φ : ℂ))) / 2) • pauliXBasisKet s₁ +
        ((1 - Complex.exp (Complex.I * (φ : ℂ))) / 2) • pauliXBasisKet s₂ := by
  ext y
  simp only [umaState_apply, twoSparsePhase, WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul,
    Pi.smul_apply, smul_eq_mul, pauliXBasisKet_apply]
  have hexp1 :
      Complex.exp (Complex.I * ((if y ⬝ᵥ s₁ then Real.pi else 0 : ℝ) : ℂ)) =
        (signVal (y ⬝ᵥ s₁) : ℂ) := by
    cases h : y ⬝ᵥ s₁
    · simp [signVal_false]
    · simp [signVal_true, mul_comm Complex.I, Complex.exp_pi_mul_I]
  have hdot : y ⬝ᵥ (s₁ + s₂) = (y ⬝ᵥ s₁ ^^ y ⬝ᵥ s₂) := by
    rw [dotProduct_add]; rfl
  have hsign2 : (signVal (y ⬝ᵥ s₂) : ℂ) =
      (signVal (y ⬝ᵥ s₁) : ℂ) * (signVal (y ⬝ᵥ (s₁ + s₂)) : ℂ) := by
    rw [hdot]
    have hreal : signVal (y ⬝ᵥ s₂) = signVal (y ⬝ᵥ s₁) * signVal (y ⬝ᵥ s₁ ^^ y ⬝ᵥ s₂) := by
      rw [signVal_xor, ← mul_assoc, signVal_mul_self, one_mul]
    exact_mod_cast hreal
  push_cast
  rw [mul_add, Complex.exp_add, hexp1, hsign2]
  cases h : y ⬝ᵥ (s₁ + s₂)
  · simp [signVal_false]
    ring
  · simp [signVal_true]
    ring

/-- The two-state superposition `((1 + e^{i φ}) / 2) |s̃₁⟩ + ((1 - e^{i φ}) / 2) |s̃₂⟩` is UMA for
all `s₁, s₂ ∈ {0,1}^n` and all `φ ∈ ℝ` (`main.tex:228-270`). -/
theorem isUMA_two_pauliXBasisKet {n : ℕ} (s₁ s₂ : Fin n → Bool) (φ : ℝ) :
    IsUMA (((1 + Complex.exp (Complex.I * (φ : ℂ))) / 2) • pauliXBasisKet s₁ +
      ((1 - Complex.exp (Complex.I * (φ : ℂ))) / 2) • pauliXBasisKet s₂) := by
  rw [← umaState_twoSparsePhase]
  exact isUMA_umaState _

private lemma norm_sq_one_add_exp_I_div_two (φ : ℝ) :
    ‖(1 + Complex.exp (Complex.I * (φ : ℂ))) / 2‖ ^ 2 = Real.cos (φ / 2) ^ 2 := by
  have hexp : Complex.exp (Complex.I * (φ : ℂ)) = Complex.cos φ + Complex.sin φ * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I]
  have hnormsq : ‖1 + Complex.exp (Complex.I * (φ : ℂ))‖ ^ 2 =
      (1 + Real.cos φ) ^ 2 + Real.sin φ ^ 2 := by
    rw [hexp, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im, Complex.one_im,
      Complex.mul_im]
    ring
  have hcos : 1 + Real.cos φ = 2 * Real.cos (φ / 2) ^ 2 := by
    have h2 := Real.cos_two_mul (φ / 2)
    have hmul : 2 * (φ / 2) = φ := by ring
    rw [hmul] at h2
    linarith
  have hsin : Real.sin φ ^ 2 = 1 - Real.cos φ ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq φ]
  rw [norm_div, div_pow, Complex.norm_ofNat, hnormsq, hsin]
  nlinarith [hcos]

private lemma norm_sq_one_sub_exp_I_div_two (φ : ℝ) :
    ‖(1 - Complex.exp (Complex.I * (φ : ℂ))) / 2‖ ^ 2 = Real.sin (φ / 2) ^ 2 := by
  have hexp : Complex.exp (Complex.I * (φ : ℂ)) = Complex.cos φ + Complex.sin φ * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I]
  have hnormsq : ‖1 - Complex.exp (Complex.I * (φ : ℂ))‖ ^ 2 =
      (1 - Real.cos φ) ^ 2 + Real.sin φ ^ 2 := by
    rw [hexp, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_im, Complex.add_im,
      Complex.one_im, Complex.mul_im]
    ring
  have hcos : 1 - Real.cos φ = 2 * Real.sin (φ / 2) ^ 2 := by
    have h2 := Real.cos_two_mul' (φ / 2)
    have hmul : 2 * (φ / 2) = φ := by ring
    rw [hmul] at h2
    linarith [Real.sin_sq_add_cos_sq (φ / 2)]
  have hsin : Real.sin φ ^ 2 = 1 - Real.cos φ ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq φ]
  rw [norm_div, div_pow, Complex.norm_ofNat, hnormsq, hsin]
  nlinarith [hcos]

/-- **Lemma 3 (two-state superposition form)** (`main.tex:210-270`): for any two distinct
Pauli-`X` basis states
`|s̃₁⟩, |s̃₂⟩` and any normalized superposition `α |s̃₁⟩ + β |s̃₂⟩` (so `‖α‖^2 + ‖β‖^2 = 1`), there
exists a phase setting `θ : (Fin n → Bool) → ℝ` such that `|ψ_θ⟩ = umaState θ` reproduces the
exact Pauli-`X` measurement probabilities `|⟨s̃₁ | ψ_θ⟩|^2 = |α|^2`, `|⟨s̃₂ | ψ_θ⟩|^2 = |β|^2`, and
`|⟨b̃ | ψ_θ⟩|^2 = 0` for all `b ∉ {s₁, s₂}`. -/
theorem lemma3_encode_two_sparse_superposition {n : ℕ} {s₁ s₂ : Fin n → Bool} (hne : s₁ ≠ s₂)
    {α β : ℂ} (hnorm : ‖α • pauliXBasisKet s₁ + β • pauliXBasisKet s₂‖ = 1) :
    ∃ θ : (Fin n → Bool) → ℝ,
      ‖@inner ℂ _ _ (pauliXBasisKet s₁) (umaState θ)‖ ^ 2 = ‖α‖ ^ 2 ∧
      ‖@inner ℂ _ _ (pauliXBasisKet s₂) (umaState θ)‖ ^ 2 = ‖β‖ ^ 2 ∧
      ∀ b : Fin n → Bool, b ≠ s₁ → b ≠ s₂ →
        ‖@inner ℂ _ _ (pauliXBasisKet b) (umaState θ)‖ ^ 2 = 0 := by
  have hsum_sq : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 := by
    have h1 : (@inner ℂ _ _ (α • pauliXBasisKet s₁ + β • pauliXBasisKet s₂)
        (α • pauliXBasisKet s₁ + β • pauliXBasisKet s₂)).re = 1 := by
      rw [inner_self_eq_norm_sq_to_K]
      simp [hnorm]
    have h2 : @inner ℂ _ _ (α • pauliXBasisKet s₁ + β • pauliXBasisKet s₂)
        (α • pauliXBasisKet s₁ + β • pauliXBasisKet s₂) =
        ((‖α‖ ^ 2 + ‖β‖ ^ 2 : ℝ) : ℂ) := by
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        inner_pauliXBasisKet, hne, hne.symm, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add]
      rw [Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
      push_cast
      rfl
    rw [h2, Complex.ofReal_re] at h1
    exact h1
  have hα_nonneg : 0 ≤ ‖α‖ ^ 2 := by positivity
  have hα_le_one : ‖α‖ ^ 2 ≤ 1 := by linarith [sq_nonneg ‖β‖]
  let φ : ℝ := 2 * Real.arccos ‖α‖
  refine ⟨twoSparsePhase s₁ s₂ φ, ?_, ?_, ?_⟩
  · rw [umaState_twoSparsePhase, inner_add_right, inner_smul_right, inner_smul_right,
      inner_pauliXBasisKet, inner_pauliXBasisKet]
    simp only [hne, ↓reduceIte, mul_one, mul_zero, add_zero, norm_sq_one_add_exp_I_div_two]
    have hdiv : φ / 2 = Real.arccos ‖α‖ := by simp [φ]
    rw [hdiv, Real.cos_arccos (by linarith [norm_nonneg α])
      (by nlinarith [norm_nonneg α])]
  · rw [umaState_twoSparsePhase, inner_add_right, inner_smul_right, inner_smul_right,
      inner_pauliXBasisKet, inner_pauliXBasisKet]
    simp only [hne.symm, ↓reduceIte, mul_zero, mul_one, zero_add, norm_sq_one_sub_exp_I_div_two]
    have hdiv : φ / 2 = Real.arccos ‖α‖ := by simp [φ]
    have hcos : Real.cos (φ / 2) = ‖α‖ := by
      rw [hdiv, Real.cos_arccos (by linarith [norm_nonneg α]) (by nlinarith [norm_nonneg α])]
    have hcos_sq : Real.cos (φ / 2) ^ 2 = ‖α‖ ^ 2 := by rw [hcos]
    linarith [Real.sin_sq_add_cos_sq (φ / 2), hcos_sq, hsum_sq]
  · intro b hb1 hb2
    rw [umaState_twoSparsePhase, inner_add_right, inner_smul_right, inner_smul_right,
      inner_pauliXBasisKet, inner_pauliXBasisKet]
    simp only [hb1, hb2, ↓reduceIte, mul_zero, add_zero, norm_zero, zero_pow two_ne_zero]

/-- **Lemma 3 (2-sparse distribution form)** (`main.tex:210-270, 341`): every 2-sparse probability
distribution `q` over `{0,1}^n` is generated exactly by measuring `H^{⊗ n} |ψ_θ⟩` in the
computational basis (`iqpOutputDist n θ = q`) for an explicit phase assignment `θ`. -/
theorem lemma3_encode_two_sparse_pmf {n : ℕ} {q : PMF (Fin n → Bool)} (hq : IsKSparse 2 q) :
    ∃ θ : (Fin n → Bool) → ℝ, iqpOutputDist n θ = q := by
  let S : Finset (Fin n → Bool) := Finset.univ.filter fun b ↦ (0 : ENNReal) < q b
  have hS_le : S.card ≤ 2 := (isKSparse_iff_card_filter_pos 2 q).mp hq
  have hS_nonempty : S.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hzero : ∀ b : Fin n → Bool, q b = 0 := by
      intro b
      by_contra hne
      have hb : b ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact pos_iff_ne_zero.mpr hne
      rw [hempty] at hb
      exact Finset.notMem_empty b hb
    have hsum := q.tsum_coe
    simp [hzero] at hsum
  have hcard_cases : S.card = 1 ∨ S.card = 2 := by
    have hpos : 0 < S.card := hS_nonempty.card_pos
    omega
  rcases hcard_cases with h1 | h2
  · obtain ⟨s₁, hS1⟩ := Finset.card_eq_one.mp h1
    let θ : (Fin n → Bool) → ℝ := twoSparsePhase s₁ s₁ 0
    refine ⟨θ, ?_⟩
    have hq_eq : q = PMF.pure s₁ := by
      have hzero : ∀ b, b ≠ s₁ → q b = 0 := by
        intro b hb
        by_contra hne
        have hmem : b ∈ S := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          exact pos_iff_ne_zero.mpr hne
        rw [hS1, Finset.mem_singleton] at hmem
        exact hb hmem
      have hs1 : q s₁ = 1 := by
        have hsum : ∑ b : Fin n → Bool, q b = 1 := by
          simpa [tsum_fintype] using q.tsum_coe
        rw [Finset.sum_eq_single s₁ (fun b _ hb ↦ hzero b hb) (by simp)] at hsum
        exact hsum
      ext b
      by_cases hb : b = s₁
      · subst hb; simp [hs1]
      · simp [hzero b hb, hb]
    rw [hq_eq]
    ext b
    rw [iqpOutputDist_apply, ← inner_pauliXBasisKet_eq_hadamard_apply]
    have huma : umaState θ = pauliXBasisKet s₁ := by
      simp [θ, umaState_twoSparsePhase]
    rw [huma, inner_pauliXBasisKet]
    by_cases hb : b = s₁
    · subst hb; simp
    · simp [hb]
  · obtain ⟨s₁, s₂, hne, hS2⟩ := Finset.card_eq_two.mp h2
    have hzero : ∀ b, b ≠ s₁ → b ≠ s₂ → q b = 0 := by
      intro b hb1 hb2
      by_contra hne0
      have hmem : b ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact pos_iff_ne_zero.mpr hne0
      rw [hS2, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl
      · exact hb1 rfl
      · exact hb2 rfl
    have hsum1 : (q s₁).toReal + (q s₂).toReal = 1 := by
      have hsum : ∑ b : Fin n → Bool, q b = 1 := by
        simpa [tsum_fintype] using q.tsum_coe
      have hsub : ∑ b : Fin n → Bool, q b = ∑ b ∈ S, q b := by
        rw [Finset.sum_subset (Finset.subset_univ S)]
        intro b _ hbS
        by_contra hne0
        exact hbS (by simp [S, pos_iff_ne_zero.mpr hne0])
      rw [hsub, hS2, Finset.sum_insert (by simp [hne]), Finset.sum_singleton] at hsum
      have hreal := congrArg ENNReal.toReal hsum
      rw [ENNReal.toReal_add (q.apply_ne_top s₁) (q.apply_ne_top s₂), ENNReal.toReal_one] at hreal
      exact hreal
    let p₁ : ℝ := (q s₁).toReal
    let p₂ : ℝ := (q s₂).toReal
    have hp₁_nn : 0 ≤ p₁ := ENNReal.toReal_nonneg
    have hp₂_nn : 0 ≤ p₂ := ENNReal.toReal_nonneg
    let α : ℂ := ((Real.sqrt p₁ : ℝ) : ℂ)
    let β : ℂ := ((Real.sqrt p₂ : ℝ) : ℂ)
    have hα_sq : ‖α‖ ^ 2 = p₁ := by
      simp [α, Real.sq_sqrt hp₁_nn]
    have hβ_sq : ‖β‖ ^ 2 = p₂ := by
      simp [β, Real.sq_sqrt hp₂_nn]
    have hnorm : ‖α • pauliXBasisKet s₁ + β • pauliXBasisKet s₂‖ = 1 := by
      have hsq : ‖α • pauliXBasisKet s₁ + β • pauliXBasisKet s₂‖ ^ 2 = 1 := by
        have hinner :
            @inner ℂ _ _ (α • pauliXBasisKet s₁ + β • pauliXBasisKet s₂)
              (α • pauliXBasisKet s₁ + β • pauliXBasisKet s₂) =
            ((‖α‖ ^ 2 + ‖β‖ ^ 2 : ℝ) : ℂ) := by
          simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
            inner_pauliXBasisKet, hne, hne.symm, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add]
          rw [Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq,
            Complex.normSq_eq_norm_sq]
          push_cast
          rfl
        rw [inner_self_eq_norm_sq_to_K] at hinner
        simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow] at hinner
        exact (Complex.ofReal_injective hinner).trans (by rw [hα_sq, hβ_sq, hsum1])
      nlinarith [norm_nonneg (α • pauliXBasisKet s₁ + β • pauliXBasisKet s₂)]
    obtain ⟨θ, hθ1, hθ2, hθ0⟩ := lemma3_encode_two_sparse_superposition hne hnorm
    refine ⟨θ, ?_⟩
    ext b
    rw [iqpOutputDist_apply, ← inner_pauliXBasisKet_eq_hadamard_apply]
    by_cases hb1 : b = s₁
    · subst hb1
      rw [hθ1, hα_sq, ENNReal.ofReal_toReal (q.apply_ne_top _)]
    · by_cases hb2 : b = s₂
      · subst hb2
        rw [hθ2, hβ_sq, ENNReal.ofReal_toReal (q.apply_ne_top _)]
      · rw [hθ0 b hb1 hb2, hzero b hb1 hb2, ENNReal.ofReal_zero]

/-! ### Formalization Note witnesses for Lemma 3 (`main.tex:211-212`) -/

/-- Formalization Note witness 1 (`main.tex:211-212`): for `n = 1`, the normalized superposition
`ψ = (1/√2)|+⟩ + (1/√2)|-⟩ = |0⟩` is NOT uniform-magnitude (and therefore does not equal
`umaState θ` for any phase vector `θ`), showing that Lemma 3 constructs a phase-parameterized UMA
state matching the squared-modulus measurement probabilities rather than the literal state vector
with arbitrary relative phase. -/
theorem not_isUMA_equal_plus_minus :
    let s₁ : Fin 1 → Bool := fun _ ↦ false
    let s₂ : Fin 1 → Bool := fun _ ↦ true
    let c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
    let ψ : Qubits 1 := c • pauliXBasisKet s₁ + c • pauliXBasisKet s₂
    ‖ψ‖ = 1 ∧ ¬ IsUMA ψ ∧ ∀ θ : (Fin 1 → Bool) → ℝ, umaState θ ≠ ψ := by
  intro s₁ s₂ c ψ
  have hket : ψ = ket (fun _ : Fin 1 ↦ false) := by
    ext y
    have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
      have hreal : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
      rw [← Complex.ofReal_mul, hreal, Complex.ofReal_inv, Complex.ofReal_ofNat]
    simp only [ψ, c, s₁, s₂, WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul, pauliXBasisKet_apply, ket_apply, pow_one]
    have hy : y = (fun _ ↦ false) ∨ y = (fun _ ↦ true) := by
      cases h : y 0
      · left; funext i; fin_cases i; exact h
      · right; funext i; fin_cases i; exact h
    rcases hy with rfl | rfl
    · have hdot0 : (fun _ : Fin 1 ↦ false) ⬝ᵥ (fun _ : Fin 1 ↦ false) = false := by decide
      have hdot1 : (fun _ : Fin 1 ↦ false) ⬝ᵥ (fun _ : Fin 1 ↦ true) = false := by decide
      rw [hdot0, hdot1, signVal_false]
      simp only [Complex.ofReal_one, mul_one, ↓reduceIte, h2]
      norm_num
    · have hne : (fun _ : Fin 1 ↦ true) ≠ (fun _ : Fin 1 ↦ false) := by
        intro hEq
        have := congrFun hEq 0
        simp at this
      have hdot0 : (fun _ : Fin 1 ↦ true) ⬝ᵥ (fun _ : Fin 1 ↦ false) = false := by decide
      have hdot1 : (fun _ : Fin 1 ↦ true) ⬝ᵥ (fun _ : Fin 1 ↦ true) = true := by decide
      rw [hdot0, hdot1, signVal_false, signVal_true]
      simp only [hne, ↓reduceIte, Complex.ofReal_one, Complex.ofReal_neg]
      ring
  have hnorm : ‖ψ‖ = 1 := by rw [hket, norm_ket]
  have hnotUMA : ¬ IsUMA ψ := by
    intro huma
    have h1 := (isUMA_iff.mp huma) (fun _ ↦ true)
    have hne : (fun _ : Fin 1 ↦ true) ≠ (fun _ ↦ false) := by
      intro h; simpa using congrFun h 0
    rw [hket, ket_apply] at h1
    simp only [hne, ↓reduceIte, norm_zero, pow_one] at h1
    have hpos : (0 : ℝ) < (Real.sqrt 2)⁻¹ := by positivity
    linarith
  refine ⟨hnorm, hnotUMA, fun θ hEq ↦ hnotUMA (hEq ▸ isUMA_umaState θ)⟩

/-- Formalization Note witness 2 (`main.tex:211-212`): when `s₁ = s₂`, the normalized state
`ψ = (1/2) |s̃₁⟩ + (1/2) |s̃₁⟩ = |s̃₁⟩` satisfies `|⟨s̃₁ | ψ⟩|^2 = 1 ≠ 1/4 = |1/2|^2`, illustrating
why `s₁ ≠ s₂` is required in `lemma3_encode_two_sparse_superposition`. -/
theorem lemma3_equal_strings_discrepancy :
    let s : Fin 1 → Bool := fun _ ↦ false
    let α : ℂ := (1 / 2 : ℂ)
    let ψ : Qubits 1 := α • pauliXBasisKet s + α • pauliXBasisKet s
    ‖ψ‖ = 1 ∧ ‖@inner ℂ _ _ (pauliXBasisKet s) ψ‖ ^ 2 ≠ ‖α‖ ^ 2 := by
  intro s α ψ
  have hψ : ψ = pauliXBasisKet s := by
    simp only [ψ, α, ← add_smul]
    norm_num
  refine ⟨by rw [hψ, norm_pauliXBasisKet], ?_⟩
  rw [hψ, inner_pauliXBasisKet]
  simp only [↓reduceIte, α, norm_one, one_pow, norm_div, Complex.norm_ofNat]
  norm_num

/-! ### Theorem 1: Exact universality of IQP circuits with `n + 1` hidden qubits -/

/-- **Theorem 1** (`main.tex:333-343`, *Exact universality of IQP-circuits with hidden qubits*):
for any target probability distribution `p` over `{0,1}^n`, there exists a phase parameter
setting `θ` of an IQP circuit acting on `n` visible qubits and `m = n + 1` hidden qubits that
produces `p` exactly when measuring the final `n` qubits. -/
theorem theorem1_exact_universality (n : ℕ) (p : PMF (Fin n → Bool)) :
    ∃ θ : (Fin (n + 1) → Bool) → (Fin n → Bool) → ℝ,
      iqpHiddenMarginal (n + 1) n θ = p := by
  classical
  obtain ⟨q, hqSparse, hqMix⟩ := lemma5_bitstring_uniform_mixture_two_sparse n p
  let θ : (Fin (n + 1) → Bool) → (Fin n → Bool) → ℝ :=
    fun k ↦ Classical.choose (lemma3_encode_two_sparse_pmf (hqSparse k))
  have hθ : ∀ k, iqpOutputDist n (θ k) = q k :=
    fun k ↦ Classical.choose_spec (lemma3_encode_two_sparse_pmf (hqSparse k))
  refine ⟨θ, ?_⟩
  rw [iqpHiddenMarginal_eq_uniform_mixture]
  simp_rw [hθ]
  exact hqMix.symm

/-- Pauli-`X` gate-sequence form of **Theorem 1** (`main.tex:97-105, 333-343`): every target
probability distribution `p` over `{0,1}^n` is produced exactly on the final `n` visible qubits by
a parameterized IQP circuit built from nonempty Pauli-`X` exponential gates `exp(i α_j X_j)` on
`m = n + 1` hidden qubits and `n` visible qubits. -/
theorem theorem1_exact_universality_pauliX (n : ℕ) (p : PMF (Fin n → Bool)) :
    ∃ gates : List ((Fin ((n + 1) + n) → Bool) × ℝ),
      (∀ g ∈ gates, g.1 ≠ 0) ∧
      iqpSubsetMarginal (iqpPauliXCircuit gates)
        ⟨Fin.natAdd (n + 1), Fin.natAdd_injective n (n + 1)⟩ = p := by
  obtain ⟨θ, hθ⟩ := theorem1_exact_universality n p
  obtain ⟨gates, hne, hmeas⟩ :=
    exists_iqpPauliXCircuit_nonempty_measure_eq (combinePhases θ)
  refine ⟨gates, hne, ?_⟩
  rw [iqpSubsetMarginal_congr_measure _ hmeas, ← iqpHiddenMarginal_eq_subsetMarginal]
  exact hθ

/-! ### Optimality remark witness: 2-qubit non-universality without hidden units -/

/-- The 2-qubit target distribution assigning probability `1/3` to `00`, `01`, `10` and `0` to
`11`, witnessing non-universality of `0`-hidden-unit IQP circuits (`main.tex:87, 349-350`). -/
noncomputable def twoQubitThreeUniform : PMF (Fin 2 → Bool) :=
  PMF.ofFintype (fun b ↦ if b = fun _ ↦ true then 0 else ENNReal.ofReal (1 / 3)) <| by
    have hcard : (Finset.univ.filter fun b : Fin 2 → Bool ↦ b ≠ fun _ ↦ true).card = 3 := by
      decide
    have hsum :
        ∑ b : Fin 2 → Bool, (if b = fun _ ↦ true then (0 : ENNReal) else ENNReal.ofReal (1 / 3)) =
          ∑ _b ∈ Finset.univ.filter (fun b : Fin 2 → Bool ↦ b ≠ fun _ ↦ true),
            ENNReal.ofReal (1 / 3) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      by_cases hb : b = fun _ ↦ true <;> simp [hb]
    rw [hsum, Finset.sum_const, hcard, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity)]
    norm_num

/-- **Non-universality without hidden units (`n = 2`)** (`main.tex:87, 349-350`): no 2-qubit
parameterized IQP circuit without hidden qubits can generate `twoQubitThreeUniform`, whereas
`theorem1_exact_universality 2 twoQubitThreeUniform` generates it exactly with `m = 3` hidden
qubits. -/
theorem iqpOutputDist_two_qubit_not_universal :
    (∀ θ : (Fin 2 → Bool) → ℝ, iqpOutputDist 2 θ ≠ twoQubitThreeUniform) ∧
    (∃ θ : (Fin 3 → Bool) → (Fin 2 → Bool) → ℝ,
      iqpHiddenMarginal 3 2 θ = twoQubitThreeUniform) := by
  refine ⟨fun θ hEq ↦ ?_, theorem1_exact_universality 2 twoQubitThreeUniform⟩
  let b00 : Fin 2 → Bool := ![false, false]
  let b01 : Fin 2 → Bool := ![false, true]
  let b10 : Fin 2 → Bool := ![true, false]
  let b11 : Fin 2 → Bool := ![true, true]
  have hprob : ∀ b : Fin 2 → Bool,
      ‖∑ y : Fin 2 → Bool,
          (signVal (b ⬝ᵥ y) : ℂ) * Complex.exp (Complex.I * (θ y : ℂ))‖ ^ 2 / 16 =
        (twoQubitThreeUniform b).toReal := by
    intro b
    have happly := congrArg (fun μ : PMF (Fin 2 → Bool) ↦ (μ b).toReal) hEq
    rw [iqpOutputDist_apply, ENNReal.toReal_ofReal (by positivity)] at happly
    rw [← happly]
    have hamp :
        ((hadamardLayer 2).eval (umaState θ)).ofLp b =
          (4 : ℂ)⁻¹ *
            ∑ y : Fin 2 → Bool, (signVal (b ⬝ᵥ y) : ℂ) * Complex.exp (Complex.I * (θ y : ℂ)) := by
      change ∑ y : Fin 2 → Bool, (hadamardLayer 2).matrix.val b y * (umaState θ).ofLp y = _
      simp only [hadamardLayer_matrix_apply, umaState_apply]
      have hsqrt2 : (Real.sqrt (2 ^ 2))⁻¹ * (Real.sqrt (2 ^ 2))⁻¹ = (4 : ℝ)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
        norm_num
      have hsqrtC :
          (((Real.sqrt (2 ^ 2))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (2 ^ 2))⁻¹ : ℝ) : ℂ) = (4 : ℂ)⁻¹ := by
        rw [← Complex.ofReal_mul, hsqrt2, Complex.ofReal_inv, Complex.ofReal_ofNat]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [← hsqrtC]
      ring
    rw [hamp, norm_mul, norm_inv, Complex.norm_ofNat, mul_pow, inv_pow]
    ring
  have huniv : (Finset.univ : Finset (Fin 2 → Bool)) = {b00, b01, b10, b11} := by decide
  let u00 : ℂ := Complex.exp (Complex.I * (θ b00 : ℂ))
  let u01 : ℂ := Complex.exp (Complex.I * (θ b01 : ℂ))
  let u10 : ℂ := Complex.exp (Complex.I * (θ b10 : ℂ))
  let u11 : ℂ := Complex.exp (Complex.I * (θ b11 : ℂ))
  have hu00 : ‖u00‖ = 1 := Complex.norm_exp_I_mul_ofReal (θ b00)
  have hu01 : ‖u01‖ = 1 := Complex.norm_exp_I_mul_ofReal (θ b01)
  have hu10 : ‖u10‖ = 1 := Complex.norm_exp_I_mul_ofReal (θ b10)
  have hu11 : ‖u11‖ = 1 := Complex.norm_exp_I_mul_ofReal (θ b11)
  let z₁ : ℂ := u01 / u00
  let z₂ : ℂ := u10 / u00
  let z₃ : ℂ := u11 / u00
  have hu00_ne : u00 ≠ 0 := by intro h; simp [h] at hu00
  have hz₁ : ‖z₁‖ = 1 := by simp [z₁, hu01, hu00]
  have hz₂ : ‖z₂‖ = 1 := by simp [z₂, hu10, hu00]
  have hsum_expand : ∀ b : Fin 2 → Bool,
      ‖∑ y : Fin 2 → Bool, (signVal (b ⬝ᵥ y) : ℂ) * Complex.exp (Complex.I * (θ y : ℂ))‖ =
        ‖(signVal (b ⬝ᵥ b00) : ℂ) + (signVal (b ⬝ᵥ b01) : ℂ) * z₁ +
          (signVal (b ⬝ᵥ b10) : ℂ) * z₂ + (signVal (b ⬝ᵥ b11) : ℂ) * z₃‖ := by
    intro b
    have heq :
        (∑ y : Fin 2 → Bool, (signVal (b ⬝ᵥ y) : ℂ) * Complex.exp (Complex.I * (θ y : ℂ))) =
          u00 * ((signVal (b ⬝ᵥ b00) : ℂ) + (signVal (b ⬝ᵥ b01) : ℂ) * z₁ +
            (signVal (b ⬝ᵥ b10) : ℂ) * z₂ + (signVal (b ⬝ᵥ b11) : ℂ) * z₃) := by
      have hmem : ∀ s : Fin 2 → Bool, s ∈ ({b00, b01, b10, b11} : Finset (Fin 2 → Bool)) := by
        intro s; rw [← huniv]; exact Finset.mem_univ s
      rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [z₁, z₂, z₃, u00, u01, u10, u11]
      field_simp [hu00_ne]
      ring
    rw [heq, norm_mul, hu00, one_mul]
  have hp00 := hprob b00
  have hp01 := hprob b01
  have hp10 := hprob b10
  have hp11 := hprob b11
  rw [hsum_expand] at hp00 hp01 hp10 hp11
  have hval00 : (twoQubitThreeUniform b00).toReal = 1 / 3 := by
    have hne : b00 ≠ fun _ ↦ true := by decide
    simp [twoQubitThreeUniform, hne]
  have hval01 : (twoQubitThreeUniform b01).toReal = 1 / 3 := by
    have hne : b01 ≠ fun _ ↦ true := by decide
    simp [twoQubitThreeUniform, hne]
  have hval10 : (twoQubitThreeUniform b10).toReal = 1 / 3 := by
    have hne : b10 ≠ fun _ ↦ true := by decide
    simp [twoQubitThreeUniform, hne]
  have hval11 : (twoQubitThreeUniform b11).toReal = 0 := by
    have heq : b11 = fun _ ↦ true := by decide
    simp [twoQubitThreeUniform, heq]
  have hdots :
      (b00 ⬝ᵥ b00 = false ∧ b00 ⬝ᵥ b01 = false ∧ b00 ⬝ᵥ b10 = false ∧ b00 ⬝ᵥ b11 = false) ∧
      (b01 ⬝ᵥ b00 = false ∧ b01 ⬝ᵥ b01 = true ∧ b01 ⬝ᵥ b10 = false ∧ b01 ⬝ᵥ b11 = true) ∧
      (b10 ⬝ᵥ b00 = false ∧ b10 ⬝ᵥ b01 = false ∧ b10 ⬝ᵥ b10 = true ∧ b10 ⬝ᵥ b11 = true) ∧
      (b11 ⬝ᵥ b00 = false ∧ b11 ⬝ᵥ b01 = true ∧ b11 ⬝ᵥ b10 = true ∧ b11 ⬝ᵥ b11 = false) := by
    decide
  rcases hdots with ⟨⟨d00, d01, d02, d03⟩, ⟨d10, d11, d12, d13⟩,
    ⟨d20, d21, d22, d23⟩, ⟨d30, d31, d32, d33⟩⟩
  rw [d00, d01, d02, d03, hval00] at hp00
  rw [d10, d11, d12, d13, hval01] at hp01
  rw [d20, d21, d22, d23, hval10] at hp10
  rw [d30, d31, d32, d33, hval11] at hp11
  simp only [signVal_false, signVal_true, Complex.ofReal_one, Complex.ofReal_neg,
    one_mul, neg_mul] at hp00 hp01 hp10 hp11
  have hz3 : z₃ = z₁ + z₂ - 1 := by
    have h0 : ‖1 + -z₁ + -z₂ + z₃‖ = 0 := by nlinarith [norm_nonneg (1 + -z₁ + -z₂ + z₃)]
    have hzero : 1 + -z₁ + -z₂ + z₃ = 0 := norm_eq_zero.mp h0
    linear_combination hzero
  rw [hz3] at hp00 hp01 hp10
  have hsq_add : ‖z₁ + z₂‖ ^ 2 = 4 / 3 := by
    have heq : 1 + z₁ + z₂ + (z₁ + z₂ - 1) = (2 : ℂ) * (z₁ + z₂) := by ring
    rw [heq, norm_mul, Complex.norm_ofNat, mul_pow] at hp00
    linarith
  have hsq_sub1 : ‖1 - z₁‖ ^ 2 = 4 / 3 := by
    have heq : 1 + -z₁ + z₂ + -(z₁ + z₂ - 1) = (2 : ℂ) * (1 - z₁) := by ring
    rw [heq, norm_mul, Complex.norm_ofNat, mul_pow] at hp01
    linarith
  have hsq_sub2 : ‖1 - z₂‖ ^ 2 = 4 / 3 := by
    have heq : 1 + z₁ + -z₂ + -(z₁ + z₂ - 1) = (2 : ℂ) * (1 - z₂) := by ring
    rw [heq, norm_mul, Complex.norm_ofNat, mul_pow] at hp10
    linarith
  have hre_im1 : z₁.re ^ 2 + z₁.im ^ 2 = 1 := by
    have h := congrArg (fun x : ℝ ↦ x ^ 2) hz₁
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h
    linarith only [h]
  have hre_im2 : z₂.re ^ 2 + z₂.im ^ 2 = 1 := by
    have h := congrArg (fun x : ℝ ↦ x ^ 2) hz₂
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h
    linarith only [h]
  have hre_sub1 : (1 - z₁.re) ^ 2 + z₁.im ^ 2 = 4 / 3 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hsq_sub1
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub] at hsq_sub1
    linarith only [hsq_sub1]
  have hre_sub2 : (1 - z₂.re) ^ 2 + z₂.im ^ 2 = 4 / 3 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hsq_sub2
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub] at hsq_sub2
    linarith only [hsq_sub2]
  have hre_sum : (z₁.re + z₂.re) ^ 2 + (z₁.im + z₂.im) ^ 2 = 4 / 3 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hsq_add
    simp only [Complex.add_re, Complex.add_im] at hsq_add
    linarith only [hsq_add]
  have ha1 : z₁.re = 1 / 3 := by linarith only [hre_im1, hre_sub1]
  have ha2 : z₂.re = 1 / 3 := by linarith only [hre_im2, hre_sub2]
  have hb1 : z₁.im ^ 2 = 8 / 9 := by nlinarith only [hre_im1, ha1]
  have hb2 : z₂.im ^ 2 = 8 / 9 := by nlinarith only [hre_im2, ha2]
  have hcases : z₁.im = z₂.im ∨ z₁.im = -z₂.im := sq_eq_sq_iff_eq_or_eq_neg.mp (hb1.trans hb2.symm)
  rcases hcases with heq | hneg
  · rw [ha1, ha2, ← heq] at hre_sum
    ring_nf at hre_sum
    linarith only [hre_sum, hb1]
  · rw [ha1, ha2, hneg] at hre_sum
    norm_num at hre_sum

end Papers.arxiv_2504_05997
