module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Bohac, "Bias-Class Discrimination
   of Universal QRAM Boolean Memories", arXiv:2512.17503, https://arxiv.org/abs/2512.17503.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.KroneckerRank
public import CslibFrontier.Foundations.Quantum.DensityMatrix.FidelityTraceDistance
public import CslibFrontier.Foundations.Quantum.POVM
public import CslibFrontier.Foundations.Quantum.POVM.Density
public import Papers.arxiv_2512_17503.Ensemble
public import Papers.arxiv_2512_17503.Model
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PolarDecomposition
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# Optimal Single-Copy Binary Discrimination Between Bias Classes

Formalization of Section 4 of *Bias-Class Discrimination of Universal QRAM Boolean Memories*
(`arXiv:2512.17503` by Leonardo Bohac).

## Main definitions

* `Papers.arxiv_2512_17503.biasDelta`: phase-bias-squared gap `Δ = |μ₀² - μ₁²|`.
* `Papers.arxiv_2512_17503.plusPerpPOVM`: two-outcome projective POVM `{|+⟩⟨+|, Π_⊥}`
  (`true ↦ |+⟩⟨+|`, `false ↦ Π_⊥`).
* `Papers.arxiv_2512_17503.optimalBiasPOVM`: Helstrom-optimal binary decision POVM assigning
  outcome `|+⟩` to the hypothesis with larger `μ²` and outcome `⊥` to the other.
* `Papers.arxiv_2512_17503.hadamardN` and
  `Papers.arxiv_2512_17503.hadamardZeroTestPOVM`: `n`-qubit Hadamard transform `H^{⊗ n}` and
  the equivalent computational-basis `0^n`-vs-nonzero test POVM.

## Main results

* `Papers.arxiv_2512_17503.traceDistance_ensembleState`:
  `D(ρ_{p₀}, ρ_{p₁}) = Δ = |μ₀² - μ₁²|` (Theorem `thm:discrimination`(a)).
* `Papers.arxiv_2512_17503.hadamardZeroTestPOVM_eq_plusPerpPOVM`: exact equivalence between
  `{|+⟩⟨+|, Π_⊥}` and applying `H^{⊗ n}` followed by computational-basis `0^n` detection
  (Theorem `thm:discrimination`(b)).
* `Papers.arxiv_2512_17503.optimalBiasPOVM_success_prob`,
  `Papers.arxiv_2512_17503.singleCopy_discrimination_success_le`, and
  `Papers.arxiv_2512_17503.optimal_single_copy_discrimination`: Helstrom optimality and exact
  success probability `P_succ = (1 + Δ) / 2` (Theorem `thm:discrimination`(a)-(c)).
* `Papers.arxiv_2512_17503.deutschJozsa_special_case` and
  `Papers.arxiv_2512_17503.symmetricBias_special_case`: Deutsch--Jozsa (`Δ = 1`, `P_succ = 1`)
  and complement-symmetric (`Δ = 0`, `P_succ = 1/2`) special cases (Remark in Section 4).
-/

public section

namespace Papers.arxiv_2512_17503

open Matrix Cslib.Quantum
open scoped ComplexOrder MatrixOrder

section DiscriminationDefs

variable {α : Type*}

/-- Phase-bias-squared separation `Δ := |μ₀² - μ₁²| = |(1 - 2p₀)² - (1 - 2p₁)²|`
(Theorem `thm:discrimination`(a)). -/
noncomputable def biasDelta (N m₀ m₁ : ℕ) : ℝ :=
  |lambdaPlus N m₀ - lambdaPlus N m₁|

theorem biasDelta_eq_abs_sub (N m₀ m₁ : ℕ) :
    biasDelta N m₀ m₁ = |lambdaPlus N m₀ - lambdaPlus N m₁| := by rfl

theorem biasDelta_nonneg (N m₀ m₁ : ℕ) : 0 ≤ biasDelta N m₀ m₁ :=
  abs_nonneg _

theorem biasDelta_comm (N m₀ m₁ : ℕ) : biasDelta N m₀ m₁ = biasDelta N m₁ m₀ :=
  abs_sub_comm _ _

/-- The two-outcome projective POVM `{|+⟩⟨+|, Π_⊥}` (`true` corresponds to `|+⟩⟨+|` and `false`
to `Π_⊥ = I - |+⟩⟨+|`). -/
noncomputable def plusPerpPOVM (α : Type*) [Fintype α] [DecidableEq α] :
    POVM Bool α where
  effect b := if b then plusProj α else perpProj α
  posSemidef b := by
    cases b
    · simpa using perpProj_posSemidef (α := α)
    · simpa using plusProj_posSemidef (α := α)
  sum_effect := by
    rw [Fintype.sum_bool]
    simpa using plusProj_add_perpProj (α := α)

@[simp]
theorem plusPerpPOVM_effect_true [Fintype α] [DecidableEq α] :
    (plusPerpPOVM α).effect true = plusProj α := by rfl

@[simp]
theorem plusPerpPOVM_effect_false [Fintype α] [DecidableEq α] :
    (plusPerpPOVM α).effect false = perpProj α := by rfl

/-- Single-shot outcome probability of `|+⟩` on `|ψ_f⟩` is `μ(f)²`. -/
theorem plusPerpPOVM_prob_addressState_true [Fintype α] [DecidableEq α]
    (f : α → Bool) :
    (plusPerpPOVM α).prob (addressState f) true = (phaseBias f) ^ 2 := by
  have h1 : (plusPerpPOVM α).prob (addressState f) true =
      (star (addressState f).ofLp ⬝ᵥ (plusProj α *ᵥ (addressState f).ofLp)).re := rfl
  rw [h1]
  have hinner :
      star (addressState f).ofLp ⬝ᵥ (plusProj α *ᵥ (addressState f).ofLp) =
        inner ℂ (addressState f) (plusState α) * inner ℂ (plusState α) (addressState f) := by
    rw [plusProj_eq_pureState]
    simp only [dotProduct, mulVec, pureState_apply, Pi.star_apply, PiLp.inner_apply,
      RCLike.inner_apply, Finset.mul_sum, Finset.sum_mul, Complex.star_def]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  rw [hinner, ← inner_conj_symm (addressState f), inner_plusState_addressState]
  simp only [Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re, sq]

/-- Single-shot outcome probability of `⊥` on `|ψ_f⟩` is `1 - μ(f)²`. -/
theorem plusPerpPOVM_prob_addressState_false [Fintype α] [DecidableEq α] [Nonempty α]
    (f : α → Bool) :
    (plusPerpPOVM α).prob (addressState f) false = 1 - (phaseBias f) ^ 2 := by
  have hsum := (plusPerpPOVM α).sum_prob (addressState f)
  rw [Fintype.sum_bool, norm_addressState, one_pow, plusPerpPOVM_prob_addressState_true] at hsum
  linarith

/-- Probability of outcome `|+⟩` when measuring `ρ_p` with `{|+⟩⟨+|, Π_⊥}` is `μ²`. -/
theorem plusPerpPOVM_densityProb_ensembleState_true [Fintype α] [DecidableEq α] {m : ℕ}
    (hN : 2 ≤ Fintype.card α) (hm : m ≤ Fintype.card α) :
    (plusPerpPOVM α).densityProb (ensembleState α m) true = lambdaPlus (Fintype.card α) m := by
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  simp only [POVM.densityProb, plusPerpPOVM_effect_true, ensembleState_eq_two_eigenspace hN hm,
    mul_add, mul_smul_comm, plusProj_mul_self, plusProj_mul_perpProj, smul_zero, add_zero,
    trace_smul, trace_plusProj, smul_eq_mul, mul_one, Complex.ofReal_re]

/-- Probability of outcome `⊥` when measuring `ρ_p` with `{|+⟩⟨+|, Π_⊥}` is `1 - μ²`. -/
theorem plusPerpPOVM_densityProb_ensembleState_false [Fintype α] [DecidableEq α] {m : ℕ}
    (hN : 2 ≤ Fintype.card α) (hm : m ≤ Fintype.card α) :
    (plusPerpPOVM α).densityProb (ensembleState α m) false = 1 - lambdaPlus (Fintype.card α) m := by
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  have hsum := (plusPerpPOVM α).sum_densityProb (ensembleState α m)
  rw [Fintype.sum_bool, (isDensityMatrix_ensembleState hm).trace_eq_one, Complex.one_re,
    plusPerpPOVM_densityProb_ensembleState_true hN hm] at hsum
  linarith

/-- Helstrom-optimal binary decision POVM between `ρ_{p₀}` (`false`) and `ρ_{p₁}` (`true`):
outputs the hypothesis with larger `μ²` upon outcome `|+⟩`, and the other upon outcome `⊥`
(Theorem `thm:discrimination`(b)). -/
noncomputable def optimalBiasPOVM (α : Type*) [Fintype α] [DecidableEq α]
    (m₀ m₁ : ℕ) : POVM Bool α where
  effect b :=
    if lambdaPlus (Fintype.card α) m₁ ≤ lambdaPlus (Fintype.card α) m₀ then
      if b then perpProj α else plusProj α
    else
      if b then plusProj α else perpProj α
  posSemidef b := by
    split_ifs
    · exact perpProj_posSemidef
    · exact plusProj_posSemidef
    · exact plusProj_posSemidef
    · exact perpProj_posSemidef
  sum_effect := by
    rw [Fintype.sum_bool]
    by_cases h : lambdaPlus (Fintype.card α) m₁ ≤ lambdaPlus (Fintype.card α) m₀
    · simpa [h] using perpProj_add_plusProj (α := α)
    · simpa [h] using plusProj_add_perpProj (α := α)

end DiscriminationDefs

section HadamardEquivalence

/-- The `n`-qubit Walsh--Hadamard unitary `H^{⊗ n}` on `Fin n → Bool`, built as the `n`-fold
Kronecker power of `Cslib.Quantum.Gate.hadamardMatrix`. -/
noncomputable def hadamardN (n : ℕ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.kroneckerPow Cslib.Quantum.Gate.hadamardMatrix n

theorem hadamardN_isHermitian (n : ℕ) : (hadamardN n).IsHermitian := by
  rw [IsHermitian]
  ext x y
  simp only [hadamardN, conjTranspose_apply, Matrix.kroneckerPow_apply, star_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hstar := congrFun (congrFun Cslib.Quantum.Gate.star_hadamardMatrix (x i)) (y i)
  simpa [star_eq_conjTranspose, conjTranspose_apply] using hstar

theorem hadamardN_mul_self (n : ℕ) : hadamardN n * hadamardN n = 1 := by
  have h1 : Cslib.Quantum.Gate.hadamardMatrix * Cslib.Quantum.Gate.hadamardMatrix = 1 := by
    have h := Cslib.Quantum.Gate.hadamardMatrix_mem_unitaryGroup.2
    rwa [Cslib.Quantum.Gate.star_hadamardMatrix] at h
  rw [hadamardN, ← Matrix.kroneckerPow_mul, h1, Matrix.kroneckerPow_one_matrix]

theorem hadamardN_mem_unitaryGroup (n : ℕ) :
    hadamardN n ∈ unitaryGroup (Fin n → Bool) ℂ :=
  (hadamardN_isHermitian n).mem_unitaryGroup_of_mul_self (hadamardN_mul_self n)

/-- Entries of the `0^n` row and column of `H^{⊗ n}` equal `1 / √(2^n) = (|+⟩)_y`. -/
theorem hadamardN_apply_zero_left (n : ℕ) (y : Fin n → Bool) :
    hadamardN n (fun _ ↦ false) y = (plusState (Fin n → Bool)).ofLp y := by
  simp only [hadamardN, Matrix.kroneckerPow_apply, Cslib.Quantum.Gate.hadamardMatrix,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte, one_mul, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, plusState_apply, Fintype.card_fun, Fintype.card_bool]
  have hsqrt : Real.sqrt 2 ^ n = Real.sqrt (2 ^ n : ℕ) := by
    rw [← Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg 2) n), ← pow_mul, mul_comm n 2, pow_mul,
      Real.sq_sqrt (by norm_num)]
    push_cast
    rfl
  rw [← Complex.ofReal_pow, inv_pow, hsqrt, Complex.ofReal_inv]

theorem hadamardN_apply_zero_right (n : ℕ) (x : Fin n → Bool) :
    hadamardN n x (fun _ ↦ false) = (plusState (Fin n → Bool)).ofLp x := by
  have hH := congrFun (congrFun (hadamardN_isHermitian n).eq x) (fun _ ↦ false)
  rw [conjTranspose_apply, hadamardN_apply_zero_left] at hH
  simpa [plusState_apply, Complex.star_def, Complex.conj_inv, Complex.conj_ofReal] using hH.symm

/-- `H^{⊗ n} |0^n⟩ = |+⟩`. -/
theorem hadamardN_mulVec_ket_zero (n : ℕ) :
    hadamardN n *ᵥ (ket (fun _ : Fin n ↦ false)).ofLp = (plusState (Fin n → Bool)).ofLp := by
  funext x
  simp only [mulVec, dotProduct, ket_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hadamardN_apply_zero_right]

/-- `H^{⊗ n} |+⟩ = |0^n⟩`. -/
theorem hadamardN_mulVec_plusState (n : ℕ) :
    hadamardN n *ᵥ (plusState (Fin n → Bool)).ofLp = (ket (fun _ : Fin n ↦ false)).ofLp := by
  rw [← hadamardN_mulVec_ket_zero, mulVec_mulVec, hadamardN_mul_self, one_mulVec]

/-- Two-outcome POVM obtained by applying `H^{⊗ n}`, measuring in the computational basis, and
recording whether the outcome is `0^n` (`true`) or nonzero (`false`)
(Theorem `thm:discrimination`(b)). -/
noncomputable def hadamardZeroTestPOVM (n : ℕ) : POVM Bool (Fin n → Bool) where
  effect b :=
    if b then
      (POVM.basis.comap (hadamardN n) (hadamardN_mem_unitaryGroup n)).effect (fun _ ↦ false)
    else
      ∑ x ∈ Finset.univ.erase (fun _ : Fin n ↦ false),
        (POVM.basis.comap (hadamardN n) (hadamardN_mem_unitaryGroup n)).effect x
  posSemidef b := by
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      induction (Finset.univ.erase (fun _ : Fin n ↦ false)) using Finset.cons_induction with
      | empty => simpa using Matrix.PosSemidef.zero
      | cons x s hxs ih =>
        rw [Finset.sum_cons]
        exact ((POVM.basis.comap (hadamardN n) (hadamardN_mem_unitaryGroup n)).posSemidef x).add ih
    · simpa using (POVM.basis.comap (hadamardN n) (hadamardN_mem_unitaryGroup n)).posSemidef
        (fun _ ↦ false)
  sum_effect := by
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ _)]
    exact (POVM.basis.comap (hadamardN n) (hadamardN_mem_unitaryGroup n)).sum_effect

/-- **Theorem 4.1(b) (Circuit equivalence)**: applying `H^{⊗ n}`, measuring in the computational
basis, and testing whether the outcome is `0^n` is the exact same POVM as `{|+⟩⟨+|, Π_⊥}`. -/
theorem hadamardZeroTestPOVM_eq_plusPerpPOVM (n : ℕ) :
    hadamardZeroTestPOVM n = plusPerpPOVM (Fin n → Bool) := by
  have htrue : (hadamardZeroTestPOVM n).effect true = plusProj (Fin n → Bool) := by
    ext x y
    simp only [hadamardZeroTestPOVM, ↓reduceIte, POVM.comap, POVM.basis_effect,
      (hadamardN_isHermitian n).eq]
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    have hmul : ∀ z : Fin n → Bool,
        (single (fun _ : Fin n ↦ false) (fun _ : Fin n ↦ false) (1 : ℂ) * hadamardN n) z y =
          if z = (fun _ ↦ false) then hadamardN n (fun _ ↦ false) y else 0 := fun z ↦ by
      rw [Matrix.mul_apply]
      simp only [Matrix.single_apply, ite_mul, one_mul, zero_mul]
      by_cases hz : z = (fun _ ↦ false)
      · subst hz
        simp
      · simp [hz, Ne.symm hz]
    simp_rw [hmul]
    rw [Finset.sum_eq_single (fun _ ↦ false)]
    · simp only [↓reduceIte, hadamardN_apply_zero_right, hadamardN_apply_zero_left,
        plusProj_eq_pureState, pureState_apply, plusState_apply, Complex.star_def,
        Complex.conj_inv, Complex.conj_ofReal]
    · intro z _ hz
      simp [hz]
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  refine POVM.ext fun b ↦ ?_
  cases b
  · have hsum := (hadamardZeroTestPOVM n).sum_effect
    rw [Fintype.sum_bool, htrue] at hsum
    have hfalse : (hadamardZeroTestPOVM n).effect false = 1 - plusProj (Fin n → Bool) := by
      exact eq_sub_of_add_eq' hsum
    rw [hfalse, ← perpProj_eq_one_sub_plusProj, plusPerpPOVM_effect_false]
  · simpa using htrue

/-- Equivalent probability-level statement of Theorem 4.1(b): measuring `H^{⊗ n} ρ H^{⊗ n}` in
the computational basis outputs `0^n` with probability `Tr(|+⟩⟨+| ρ)`. -/
theorem hadamardBasisPOVM_densityProb_zero (n : ℕ) (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    (POVM.basis.comap (hadamardN n) (hadamardN_mem_unitaryGroup n)).densityProb ρ
        (fun _ ↦ false) =
      (plusPerpPOVM (Fin n → Bool)).densityProb ρ true := by
  have heff := congrArg (fun M ↦ M.effect true) (hadamardZeroTestPOVM_eq_plusPerpPOVM n)
  simpa [POVM.densityProb, hadamardZeroTestPOVM] using
    congrArg (fun E ↦ (E * ρ).trace.re) heff

end HadamardEquivalence

section OptimalDiscrimination

variable {α : Type*}

/-- **Theorem 4.1(a) (Trace distance, `thm:discrimination`)**:
`D(ρ_{p₀}, ρ_{p₁}) = Δ = |μ₀² - μ₁²|`. -/
theorem traceDistance_ensembleState [Fintype α] [DecidableEq α] {m₀ m₁ : ℕ}
    (hN : 2 ≤ Fintype.card α) (hm₀ : m₀ ≤ Fintype.card α) (hm₁ : m₁ ≤ Fintype.card α) :
    traceDistance (ensembleState α m₀) (ensembleState α m₁) =
      biasDelta (Fintype.card α) m₀ m₁ := by
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  let N : ℕ := Fintype.card α
  let d : ℝ := lambdaPlus N m₀ - lambdaPlus N m₁
  let Δ : ℝ := |d|
  let N₁ : ℝ := (N : ℝ) - 1
  have hN₁pos : 0 < N₁ := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    dsimp [N₁]
    linarith
  have hdiff :
      ensembleState α m₀ - ensembleState α m₁ =
        (d : ℂ) • plusProj α - ((d / N₁ : ℝ) : ℂ) • perpProj α := by
    rw [ensembleState_eq_two_eigenspace hN hm₀, ensembleState_eq_two_eigenspace hN hm₁]
    have hlam : lambdaPerp N m₀ - lambdaPerp N m₁ = -(d / N₁) :=
      lambdaPerp_sub_lambdaPerp N m₀ m₁
    ext a b
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have h1 : ((lambdaPlus N m₀ : ℝ) : ℂ) - ((lambdaPlus N m₁ : ℝ) : ℂ) = (d : ℂ) := by
      dsimp [d]; push_cast; rfl
    have h2 : ((lambdaPerp N m₀ : ℝ) : ℂ) - ((lambdaPerp N m₁ : ℝ) : ℂ) =
        -((d / N₁ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_sub, hlam, Complex.ofReal_neg]
    calc
      ((lambdaPlus N m₀ : ℝ) : ℂ) * plusProj α a b +
          ((lambdaPerp N m₀ : ℝ) : ℂ) * perpProj α a b -
        (((lambdaPlus N m₁ : ℝ) : ℂ) * plusProj α a b +
          ((lambdaPerp N m₁ : ℝ) : ℂ) * perpProj α a b)
        = (((lambdaPlus N m₀ : ℝ) : ℂ) - ((lambdaPlus N m₁ : ℝ) : ℂ)) * plusProj α a b +
          (((lambdaPerp N m₀ : ℝ) : ℂ) - ((lambdaPerp N m₁ : ℝ) : ℂ)) * perpProj α a b := by ring
      _ = (d : ℂ) * plusProj α a b - ((d / N₁ : ℝ) : ℂ) * perpProj α a b := by
        rw [h1, h2]; ring
  let A : Matrix α α ℂ := ensembleState α m₀ - ensembleState α m₁
  have hAH : A.IsHermitian :=
    (isDensityMatrix_ensembleState hm₀).posSemidef.isHermitian.sub
      (isDensityMatrix_ensembleState hm₁).posSemidef.isHermitian
  let B : Matrix α α ℂ := (Δ : ℂ) • plusProj α + ((Δ / N₁ : ℝ) : ℂ) • perpProj α
  have hB_psd : B.PosSemidef := by
    have h1 : ((Δ : ℂ) • plusProj α).PosSemidef := by
      have heq : (Δ : ℂ) • plusProj α = Δ • plusProj α := by
        ext i j; simp [Complex.real_smul]
      rw [heq]
      exact plusProj_posSemidef.smul (abs_nonneg d)
    have h2 : (((Δ / N₁ : ℝ) : ℂ) • perpProj α).PosSemidef := by
      have heq : ((Δ / N₁ : ℝ) : ℂ) • perpProj α = (Δ / N₁) • perpProj α := by
        ext i j; simp [Complex.real_smul]
      rw [heq]
      exact perpProj_posSemidef.smul (div_nonneg (abs_nonneg d) hN₁pos.le)
    exact h1.add h2
  have hBsq : B * B = Aᴴ * A := by
    rw [hAH.eq]
    dsimp only [A, B]
    rw [hdiff]
    simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_smul,
      plusProj_mul_self, perpProj_mul_self, plusProj_mul_perpProj, perpProj_mul_plusProj,
      smul_zero, add_zero, zero_add, sub_zero, zero_sub, smul_neg, sub_neg_eq_add]
    have hsq1 : (Δ : ℂ) * (Δ : ℂ) = (d : ℂ) * (d : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← sq, ← sq]
      exact congrArg Complex.ofReal (sq_abs d)
    have hsq2 : ((Δ / N₁ : ℝ) : ℂ) * ((Δ / N₁ : ℝ) : ℂ) =
        ((d / N₁ : ℝ) : ℂ) * ((d / N₁ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← sq, ← sq, div_pow, div_pow, sq_abs]
    rw [hsq1, hsq2]
  have hsqrt : CFC.sqrt (Aᴴ * A) = B := by
    rw [CFC.sqrt_eq_iff (Aᴴ * A) B
      (Matrix.nonneg_iff_posSemidef.mpr (posSemidef_conjTranspose_mul_self A))
      (Matrix.nonneg_iff_posSemidef.mpr hB_psd)]
    exact hBsq
  have htn : A.traceNorm = 2 * Δ := by
    unfold Matrix.traceNorm
    rw [hsqrt]
    dsimp only [B]
    rw [trace_add, trace_smul, trace_smul, trace_plusProj, trace_perpProj]
    simp only [smul_eq_mul, mul_one, Complex.add_re, Complex.ofReal_re]
    have hre : (((Δ / N₁ : ℝ) : ℂ) * ((Fintype.card α : ℂ) - 1)).re = Δ := by
      have hcast : ((Fintype.card α : ℂ) - 1) = (N₁ : ℂ) := by
        dsimp [N₁, N]; push_cast; rfl
      rw [hcast, ← Complex.ofReal_mul, Complex.ofReal_re, div_mul_cancel₀ _ hN₁pos.ne']
    rw [hre]
    ring
  change A.traceNorm / 2 = biasDelta N m₀ m₁
  rw [htn]
  dsimp [Δ, d, biasDelta]
  ring

/-- **Theorem 4.1(c) (Helstrom upper bound)**: no two-outcome POVM can exceed equal-prior success
probability `(1 + Δ) / 2`. -/
theorem singleCopy_discrimination_success_le [Fintype α] [DecidableEq α] {m₀ m₁ : ℕ}
    (hN : 2 ≤ Fintype.card α) (hm₀ : m₀ ≤ Fintype.card α) (hm₁ : m₁ ≤ Fintype.card α)
    (M : POVM Bool α) :
    (1 / 2 : ℝ) * (M.densityProb (ensembleState α m₀) false +
        M.densityProb (ensembleState α m₁) true) ≤
      (1 + biasDelta (Fintype.card α) m₀ m₁) / 2 := by
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  have hbound := helstrom_success_le M
    (isDensityMatrix_ensembleState hm₀) (isDensityMatrix_ensembleState hm₁)
  rw [traceDistance_ensembleState hN hm₀ hm₁] at hbound
  linarith

/-- **Theorem 4.1(b)-(c) (Attainment by `{|+⟩⟨+|, Π_⊥}`)**: `optimalBiasPOVM` attains the exact
Helstrom success probability `(1 + Δ) / 2`. -/
theorem optimalBiasPOVM_success_prob [Fintype α] [DecidableEq α] {m₀ m₁ : ℕ}
    (hN : 2 ≤ Fintype.card α) (hm₀ : m₀ ≤ Fintype.card α) (hm₁ : m₁ ≤ Fintype.card α) :
    (1 / 2 : ℝ) * ((optimalBiasPOVM α m₀ m₁).densityProb (ensembleState α m₀) false +
        (optimalBiasPOVM α m₀ m₁).densityProb (ensembleState α m₁) true) =
      (1 + biasDelta (Fintype.card α) m₀ m₁) / 2 := by
  by_cases hle : lambdaPlus (Fintype.card α) m₁ ≤ lambdaPlus (Fintype.card α) m₀
  · have h0 : (optimalBiasPOVM α m₀ m₁).densityProb (ensembleState α m₀) false =
        (plusPerpPOVM α).densityProb (ensembleState α m₀) true := by
      simp [POVM.densityProb, optimalBiasPOVM, hle]
    have h1 : (optimalBiasPOVM α m₀ m₁).densityProb (ensembleState α m₁) true =
        (plusPerpPOVM α).densityProb (ensembleState α m₁) false := by
      simp [POVM.densityProb, optimalBiasPOVM, hle]
    rw [h0, h1, plusPerpPOVM_densityProb_ensembleState_true hN hm₀,
      plusPerpPOVM_densityProb_ensembleState_false hN hm₁, biasDelta,
      abs_of_nonneg (sub_nonneg.mpr hle)]
    ring
  · have hlt : lambdaPlus (Fintype.card α) m₀ < lambdaPlus (Fintype.card α) m₁ :=
      lt_of_not_ge hle
    have h0 : (optimalBiasPOVM α m₀ m₁).densityProb (ensembleState α m₀) false =
        (plusPerpPOVM α).densityProb (ensembleState α m₀) false := by
      simp [POVM.densityProb, optimalBiasPOVM, hle]
    have h1 : (optimalBiasPOVM α m₀ m₁).densityProb (ensembleState α m₁) true =
        (plusPerpPOVM α).densityProb (ensembleState α m₁) true := by
      simp [POVM.densityProb, optimalBiasPOVM, hle]
    rw [h0, h1, plusPerpPOVM_densityProb_ensembleState_false hN hm₀,
      plusPerpPOVM_densityProb_ensembleState_true hN hm₁, biasDelta,
      abs_of_neg (sub_neg.mpr hlt)]
    ring

/-- **Theorem 4.1 (Optimal single-copy discrimination, `thm:discrimination`)**:
packages (a) trace distance `D(ρ_{p₀}, ρ_{p₁}) = Δ`, (b) Helstrom optimality of `{|+⟩⟨+|, Π_⊥}`,
and (c) exact Helstrom success probability `P_succ = (1 + Δ) / 2`. -/
theorem optimal_single_copy_discrimination [Fintype α] [DecidableEq α] {m₀ m₁ : ℕ}
    (hN : 2 ≤ Fintype.card α) (hm₀ : m₀ ≤ Fintype.card α) (hm₁ : m₁ ≤ Fintype.card α) :
    traceDistance (ensembleState α m₀) (ensembleState α m₁) = biasDelta (Fintype.card α) m₀ m₁ ∧
      (∀ M : POVM Bool α,
        (1 / 2 : ℝ) * (M.densityProb (ensembleState α m₀) false +
          M.densityProb (ensembleState α m₁) true) ≤
        (1 + biasDelta (Fintype.card α) m₀ m₁) / 2) ∧
      (1 / 2 : ℝ) * ((optimalBiasPOVM α m₀ m₁).densityProb (ensembleState α m₀) false +
          (optimalBiasPOVM α m₀ m₁).densityProb (ensembleState α m₁) true) =
        (1 + biasDelta (Fintype.card α) m₀ m₁) / 2 :=
  ⟨traceDistance_ensembleState hN hm₀ hm₁,
    fun M ↦ singleCopy_discrimination_success_le hN hm₀ hm₁ M,
    optimalBiasPOVM_success_prob hN hm₀ hm₁⟩

/-- Remark (Special cases 1: Deutsch--Jozsa, Section 4): constant (`m₀ = 0`, `p₀ = 0`) vs.
balanced (`m₁ = N / 2`, `p₁ = 1/2`, for even `N ≥ 2`) achieves `Δ = 1` and `P_succ = 1`. -/
theorem deutschJozsa_special_case [Fintype α] [DecidableEq α]
    (hN : 2 ≤ Fintype.card α) (heven : Even (Fintype.card α)) :
    biasDelta (Fintype.card α) 0 (Fintype.card α / 2) = 1 ∧
      traceDistance (ensembleState α 0) (ensembleState α (Fintype.card α / 2)) = 1 ∧
      (1 / 2 : ℝ) * ((optimalBiasPOVM α 0 (Fintype.card α / 2)).densityProb
          (ensembleState α 0) false +
        (optimalBiasPOVM α 0 (Fintype.card α / 2)).densityProb
          (ensembleState α (Fintype.card α / 2)) true) = 1 := by
  have hhalf_le : Fintype.card α / 2 ≤ Fintype.card α := Nat.div_le_self _ _
  have hμ0 : lambdaPlus (Fintype.card α) 0 = 1 := lambdaPlus_zero (Fintype.card α)
  have hμ1 : lambdaPlus (Fintype.card α) (Fintype.card α / 2) = 0 :=
    lambdaPlus_half_of_even hN heven
  have hΔ : biasDelta (Fintype.card α) 0 (Fintype.card α / 2) = 1 := by
    rw [biasDelta, hμ0, hμ1]
    norm_num
  refine ⟨hΔ, ?_, ?_⟩
  · rw [traceDistance_ensembleState hN (Nat.zero_le _) hhalf_le, hΔ]
  · rw [optimalBiasPOVM_success_prob hN (Nat.zero_le _) hhalf_le, hΔ]
    norm_num

/-- Remark (Special cases 2: Symmetric biases, Section 4): `p₀ = m / N` vs. `p₁ = 1 - p₀`
(`m₁ = N - m`) gives `Δ = 0`, `D = 0`, and `P_succ = 1/2`. -/
theorem symmetricBias_special_case [Fintype α] [DecidableEq α] {m : ℕ}
    (hN : 2 ≤ Fintype.card α) (hm : m ≤ Fintype.card α) :
    biasDelta (Fintype.card α) m (Fintype.card α - m) = 0 ∧
      traceDistance (ensembleState α m) (ensembleState α (Fintype.card α - m)) = 0 ∧
      (1 / 2 : ℝ) * ((optimalBiasPOVM α m (Fintype.card α - m)).densityProb
          (ensembleState α m) false +
        (optimalBiasPOVM α m (Fintype.card α - m)).densityProb
          (ensembleState α (Fintype.card α - m)) true) = 1 / 2 := by
  have hΔ : biasDelta (Fintype.card α) m (Fintype.card α - m) = 0 := by
    rw [biasDelta, lambdaPlus_compl (by omega) hm, sub_self, abs_zero]
  refine ⟨hΔ, ?_, ?_⟩
  · rw [traceDistance_ensembleState hN hm (Nat.sub_le _ _), hΔ]
  · rw [optimalBiasPOVM_success_prob hN hm (Nat.sub_le _ _), hΔ]
    norm_num

end OptimalDiscrimination

end Papers.arxiv_2512_17503
