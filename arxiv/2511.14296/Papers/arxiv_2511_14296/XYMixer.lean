module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chinonso Onah, Roman Firt, Kristel
   Michielsen, "Empirical Quantum Advantage in Constrained Optimization from Encoded Unitary
   Designs", arXiv:2511.14296 (v1), https://arxiv.org/abs/2511.14296. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Papers.arxiv_2511_14296.Kernel
public import TauCeti.Analysis.Normed.Algebra.MatrixExponential

import PaperLib.LinearAlgebra.QuantumInformation.Basic
import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup

/-!
# Block-XY Mixer Operator, Quditization, Spectral Gap, and Angle-Averaged Ergodicity

This module formalizes the Pauli ladder and excitation-conserving structure of the block-XY mixer
Hamiltonian, two-qubit $\mathrm{RXX}/\mathrm{RYY}$ pair-gate synthesis, the quditization
intertwining isometry onto $A(K_n)$, the spectral decomposition and constant rescaled spectral gap
on $\mathcal{H}_1$, and the angle-averaged Markov transition matrix ergodicity from
`arXiv:2511.14296v1` under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2511_14296

open QuantumInformation
open scoped BigOperators InnerProductSpace Matrix MatrixGroups

/-! ### 1. Pauli ladder operators, hopping on one-hot kets, and excitation conservation -/

section LadderAndExcitation

private lemma linearMap_sum_apply {ι R M N : Type*} [Semiring R] [AddCommMonoid M]
    [AddCommMonoid N] [Module R M] [Module R N] (s : Finset ι) (f : ι → M →ₗ[R] N) (v : M) :
    (∑ a ∈ s, f a) v = ∑ a ∈ s, f a v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ ha ih => simp [Finset.sum_insert ha, ih]

private lemma ofLp_sum {ι α : Type*} (s : Finset ι) (f : ι → EuclideanSpace ℂ α) (x : α) :
    (∑ a ∈ s, f a).ofLp x = ∑ a ∈ s, (f a).ofLp x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert _ _ ha ih => simp [Finset.sum_insert ha, ih]

private lemma bitFlip_comm_of_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j) (x : Fin n → Bool) :
    bitFlip i (bitFlip j x) = bitFlip j (bitFlip i x) := by
  ext k; rcases eq_or_ne k i with rfl | hki
  · simp [bitFlip_eval, hij]
  · rcases eq_or_ne k j with rfl | hkj <;> simp [bitFlip_eval, *]

private lemma hasSum_finset_sum {ι α β : Type*} [AddCommMonoid β] [TopologicalSpace β]
    [ContinuousAdd β] (s : Finset ι) {f : ι → α → β} {g : ι → β}
    (h : ∀ i ∈ s, HasSum (f i) (g i)) :
    HasSum (fun a ↦ ∑ i ∈ s, f i a) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Single-qubit Pauli raising operator $\sigma_i^+ = \frac{1}{2}(X_i - i Y_i)$. -/
noncomputable def sigmaPlusOp {n : ℕ} (i : Fin n) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  (2 : ℂ)⁻¹ • (pauliXOp i - Complex.I • pauliYOp i)
lemma sigmaPlusOp_def {n : ℕ} (i : Fin n) :
    sigmaPlusOp i = (2 : ℂ)⁻¹ • (pauliXOp i - Complex.I • pauliYOp i) := rfl

/-- Single-qubit Pauli lowering operator $\sigma_i^- = \frac{1}{2}(X_i + i Y_i)$. -/
noncomputable def sigmaMinusOp {n : ℕ} (i : Fin n) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  (2 : ℂ)⁻¹ • (pauliXOp i + Complex.I • pauliYOp i)
lemma sigmaMinusOp_def {n : ℕ} (i : Fin n) :
    sigmaMinusOp i = (2 : ℂ)⁻¹ • (pauliXOp i + Complex.I • pauliYOp i) := rfl

private lemma sigmaPlusOp_ofLp {n : ℕ} (i : Fin n) (ψ : QubitSpace n) (x : Fin n → Bool) :
    (sigmaPlusOp i ψ).ofLp x = if x i then ψ.ofLp (bitFlip i x) else 0 := by
  rw [sigmaPlusOp_def, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    PiLp.smul_apply, PiLp.sub_apply, PiLp.smul_apply, pauliXOp_apply, pauliYOp_apply]
  cases x i <;> simp only [bitSpin_false, bitSpin_true, Complex.ofReal_one, Complex.ofReal_neg,
    Bool.false_eq_true, ↓reduceIte, smul_eq_mul]
  · linear_combination (2 : ℂ)⁻¹ * ψ.ofLp (bitFlip i x) * Complex.I_mul_I
  · linear_combination -(2 : ℂ)⁻¹ * ψ.ofLp (bitFlip i x) * Complex.I_mul_I

private lemma sigmaMinusOp_ofLp {n : ℕ} (i : Fin n) (ψ : QubitSpace n) (x : Fin n → Bool) :
    (sigmaMinusOp i ψ).ofLp x = if x i then 0 else ψ.ofLp (bitFlip i x) := by
  rw [sigmaMinusOp_def, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.smul_apply,
    PiLp.smul_apply, PiLp.add_apply, PiLp.smul_apply, pauliXOp_apply, pauliYOp_apply]
  cases x i <;> simp only [bitSpin_false, bitSpin_true, Complex.ofReal_one, Complex.ofReal_neg,
    Bool.false_eq_true, ↓reduceIte, smul_eq_mul]
  · linear_combination -(2 : ℂ)⁻¹ * ψ.ofLp (bitFlip i x) * Complex.I_mul_I
  · linear_combination (2 : ℂ)⁻¹ * ψ.ofLp (bitFlip i x) * Complex.I_mul_I

@[simp] theorem sigmaPlusOp_ket {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    sigmaPlusOp i (ket x) = if x i then 0 else ket (bitFlip i x) := by
  rw [sigmaPlusOp_def, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    pauliXOp_ket, pauliYOp_ket, smul_smul]
  cases x i
  · simp only [bitSpin_false, Complex.ofReal_one, mul_one, Complex.I_mul_I, neg_one_smul,
      sub_neg_eq_add, Bool.false_eq_true, ↓reduceIte, ← two_smul ℂ, smul_smul]; norm_num
  · simp [bitSpin_true, Complex.I_mul_I]

@[simp] theorem sigmaMinusOp_ket {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    sigmaMinusOp i (ket x) = if x i then ket (bitFlip i x) else 0 := by
  rw [sigmaMinusOp_def, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.smul_apply,
    pauliXOp_ket, pauliYOp_ket, smul_smul]
  cases x i
  · simp [bitSpin_false, Complex.I_mul_I]
  · simp only [bitSpin_true, Complex.ofReal_neg, Complex.ofReal_one, mul_neg, mul_one,
      Complex.I_mul_I, neg_neg, one_smul, ↓reduceIte, ← two_smul ℂ, smul_smul]; norm_num

theorem sigmaPlusOp_comp_sigmaMinusOp (n : ℕ) (i : Fin n) :
    sigmaPlusOp i ∘ₗ sigmaMinusOp i = binaryProjectorOp i := by
  ext ψ x; rw [LinearMap.comp_apply, sigmaPlusOp_ofLp, binaryProjectorOp_apply]
  cases hxi : x i <;> simp [hxi, sigmaMinusOp_ofLp, bitFlip_same, bitFlip_bitFlip]

/-- Single-block excitation-number operator $\hat{N} = \sum_{i=0}^{n-1} \sigma_i^+ \sigma_i^-$. -/
noncomputable def excitationNumberOp (n : ℕ) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  ∑ i : Fin n, sigmaPlusOp i ∘ₗ sigmaMinusOp i
lemma excitationNumberOp_def (n : ℕ) :
    excitationNumberOp n = ∑ i : Fin n, sigmaPlusOp i ∘ₗ sigmaMinusOp i := rfl

theorem excitationNumberOp_eq_diagBasisOp (n : ℕ) :
    excitationNumberOp n =
      diagBasisOp (fun x : Fin n → Bool ↦ ((Finset.univ.filter fun i ↦ x i).card : ℝ)) := by
  rw [excitationNumberOp_def]
  simp_rw [sigmaPlusOp_comp_sigmaMinusOp, binaryProjectorOp_eq_diagBasisOp, sum_diagBasisOp]
  congr 1; ext x; simp [Finset.sum_boole]

@[simp] theorem excitationNumberOp_ket {n : ℕ} (x : Fin n → Bool) :
    excitationNumberOp n (ket x) =
      (((Finset.univ.filter fun i : Fin n ↦ x i).card : ℕ) : ℂ) • ket x := by
  rw [excitationNumberOp_eq_diagBasisOp, diagBasisOp_ket, Complex.ofReal_natCast]

/-- Local excitation-number operator $\hat{N}^{(b)}$ acting on block $b$ of `QubitSpace (m * n)`. -/
noncomputable def blockExcitationNumberOp (m n : ℕ) (b : Fin m) :
    QubitSpace (m * n) →ₗ[ℂ] QubitSpace (m * n) :=
  ∑ i : Fin n, sigmaPlusOp (blockWireEquiv m n (b, i)) ∘ₗ sigmaMinusOp (blockWireEquiv m n (b, i))
lemma blockExcitationNumberOp_def (m n : ℕ) (b : Fin m) :
    blockExcitationNumberOp m n b = ∑ i : Fin n,
      sigmaPlusOp (blockWireEquiv m n (b, i)) ∘ₗ sigmaMinusOp (blockWireEquiv m n (b, i)) := rfl

theorem blockExcitationNumberOp_eq_diagBasisOp (m n : ℕ) (b : Fin m) :
    blockExcitationNumberOp m n b = diagBasisOp (fun x : Fin (m * n) → Bool ↦
      ((Finset.univ.filter fun i : Fin n ↦ x (blockWireEquiv m n (b, i))).card : ℝ)) := by
  rw [blockExcitationNumberOp_def]
  simp_rw [sigmaPlusOp_comp_sigmaMinusOp, binaryProjectorOp_eq_diagBasisOp, sum_diagBasisOp]
  congr 1; ext x; simp [Finset.sum_boole]

@[simp] theorem blockExcitationNumberOp_ket {m n : ℕ} (b : Fin m) (x : Fin (m * n) → Bool) :
    blockExcitationNumberOp m n b (ket x) =
      (((Finset.univ.filter fun i : Fin n ↦ x (blockWireEquiv m n (b, i))).card : ℕ) : ℂ) •
        ket x := by
  rw [blockExcitationNumberOp_eq_diagBasisOp, diagBasisOp_ket, Complex.ofReal_natCast]

private lemma xyPairOp_ofLp {n : ℕ} (i j : Fin n) (ψ : QubitSpace n) (x : Fin n → Bool) :
    (xyPairOp i j ψ).ofLp x =
      (1 - (bitSpin (x i) : ℂ) * (bitSpin (bitFlip i x j) : ℂ)) *
        ψ.ofLp (bitFlip j (bitFlip i x)) := by
  rw [xyPairOp_apply, PiLp.add_apply, pauliXOp_apply, pauliXOp_apply, pauliYOp_apply,
    pauliYOp_apply]
  linear_combination (bitSpin (x i) : ℂ) * (bitSpin (bitFlip i x j) : ℂ) *
    ψ.ofLp (bitFlip j (bitFlip i x)) * Complex.I_mul_I

private lemma xyPairOp_ofLp_of_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (ψ : QubitSpace n) (x : Fin n → Bool) :
    (xyPairOp i j ψ).ofLp x =
      if x i ≠ x j then 2 * ψ.ofLp (bitFlip j (bitFlip i x)) else 0 := by
  rw [xyPairOp_ofLp, bitFlip_ne x hij.symm]
  cases x i <;> cases x j <;> simp [bitSpin_false, bitSpin_true] <;> norm_num

/-- Ladder identity $X_i X_j + Y_i Y_j = 2(\sigma_i^+ \sigma_j^- + \sigma_i^- \sigma_j^+)$. -/
theorem xyPairOp_eq_two_smul_sigmaPlus_sigmaMinus {n : ℕ} (i j : Fin n) :
    xyPairOp i j =
      (2 : ℂ) • (sigmaPlusOp i ∘ₗ sigmaMinusOp j + sigmaMinusOp i ∘ₗ sigmaPlusOp j) := by
  ext ψ x
  simp only [xyPairOp_def, sigmaPlusOp_def, sigmaMinusOp_def, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply, map_add, map_sub, map_smul,
    PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination (pauliYOp i (pauliYOp j ψ)).ofLp x * Complex.I_sq

/-- Block-XY mixer Hamiltonian expressed via Pauli raising and lowering operators. -/
theorem blockXYMixerOp_eq_two_smul_sum_ladder (n : ℕ) :
    blockXYMixerOp n = (2 : ℂ) • ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
      (sigmaPlusOp p.1 ∘ₗ sigmaMinusOp p.2 + sigmaMinusOp p.1 ∘ₗ sigmaPlusOp p.2) := by
  rw [blockXYMixerOp_def, Finset.smul_sum]
  exact Finset.sum_congr rfl fun p _ ↦ xyPairOp_eq_two_smul_sigmaPlus_sigmaMinus p.1 p.2

private lemma bitFlip_bitFlip_oneHotBitstring {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    bitFlip i (bitFlip j (oneHotBitstring i)) = oneHotBitstring j := by
  ext k; rcases eq_or_ne k i with rfl | hki
  · simp [bitFlip_eval, oneHotBitstring_apply, hij]
  · rcases eq_or_ne k j with rfl | hkj <;> simp [bitFlip_eval, oneHotBitstring_apply, *]

/-- For $i \ne j$, $\sigma_i^- \sigma_j^+$ hops $|e_i\rangle \mapsto |e_j\rangle$. -/
theorem sigmaMinusOp_comp_sigmaPlusOp_oneHotKet {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (sigmaMinusOp i ∘ₗ sigmaPlusOp j) (oneHotKet i) = oneHotKet j := by
  rw [LinearMap.comp_apply, oneHotKet_def, oneHotKet_def, sigmaPlusOp_ket]
  have hji : oneHotBitstring i j = false := by simp [oneHotBitstring_apply, hij.symm]
  rw [hji]; simp [bitFlip_eval, oneHotBitstring_apply, hij, bitFlip_bitFlip_oneHotBitstring hij]

/-- For $i \ne j$, $\sigma_i^+ \sigma_j^-$ annihilates $|e_i\rangle$. -/
theorem sigmaPlusOp_comp_sigmaMinusOp_oneHotKet_of_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (sigmaPlusOp i ∘ₗ sigmaMinusOp j) (oneHotKet i) = 0 := by
  rw [LinearMap.comp_apply, oneHotKet_def, sigmaMinusOp_ket]
  have hji : oneHotBitstring i j = false := by simp [oneHotBitstring_apply, hij.symm]
  rw [hji]; simp

/-- Symmetry of the two-local XY pair operator: $X_i X_j + Y_i Y_j = X_j X_i + Y_j Y_i$. -/
theorem xyPairOp_comm {n : ℕ} (i j : Fin n) : xyPairOp i j = xyPairOp j i := by
  rw [xyPairOp_def, xyPairOp_def, (commutatorOp_eq_zero_iff _ _).mp (commutatorOp_pauliXOp i j),
    (commutatorOp_eq_zero_iff _ _).mp (commutatorOp_pauliYOp i j)]

/-- Two-local XY hopping identity $(X_i X_j + Y_i Y_j)|e_i\rangle = 2|e_j\rangle$. -/
theorem xyPairOp_oneHotKet_left {n : ℕ} (i j : Fin n) :
    xyPairOp i j (oneHotKet i) = (2 : ℂ) • oneHotKet j := by
  rcases eq_or_ne i j with rfl | hij
  · rw [xyPairOp_def, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      pauliXOp_apply_pauliXOp, pauliYOp_apply_pauliYOp, two_smul]
  · rw [xyPairOp_eq_two_smul_sigmaPlus_sigmaMinus, LinearMap.smul_apply, LinearMap.add_apply,
      sigmaPlusOp_comp_sigmaMinusOp_oneHotKet_of_ne hij,
      sigmaMinusOp_comp_sigmaPlusOp_oneHotKet hij, zero_add]

/-- Symmetric XY hopping identity $(X_i X_j + Y_i Y_j)|e_j\rangle = 2|e_i\rangle$. -/
theorem xyPairOp_oneHotKet_right {n : ℕ} (i j : Fin n) :
    xyPairOp i j (oneHotKet j) = (2 : ℂ) • oneHotKet i := by
  rw [xyPairOp_comm, xyPairOp_oneHotKet_left]

/-- For distinct sites $i \ne j$ and $k \notin \{i, j\}$, $(X_i X_j + Y_i Y_j)|e_k\rangle = 0$. -/
theorem xyPairOp_oneHotKet_of_ne {n : ℕ} {i j k : Fin n} (hij : i ≠ j)
    (hki : k ≠ i) (hkj : k ≠ j) : xyPairOp i j (oneHotKet k) = 0 := by
  ext x; rw [xyPairOp_ofLp_of_ne hij, PiLp.zero_apply]
  split_ifs with hne
  · have hneq : bitFlip j (bitFlip i x) ≠ oneHotBitstring k := fun heq ↦ by
      have h1 := congrFun heq i; have h2 := congrFun heq j
      simp only [bitFlip_eval, hij, hij.symm, ↓reduceIte, oneHotBitstring_apply,
        hki.symm, hkj.symm, decide_false] at h1 h2
      exact hne ((Bool.not_eq_false' _).mp h1 |>.trans ((Bool.not_eq_false' _).mp h2).symm)
    simp [oneHotKet_apply, hneq]
  · rfl

/-- Action $H_M^{(b)} |e_i\rangle = 2 \sum_{j \ne i} |e_j\rangle$ on one-hot basis states. -/
theorem blockXYMixerOp_oneHotKet {n : ℕ} (i : Fin n) :
    blockXYMixerOp n (oneHotKet i) = (2 : ℂ) • ∑ j ∈ Finset.univ.erase i, oneHotKet j := by
  rw [blockXYMixerOp_def, linearMap_sum_apply, Finset.smul_sum]
  have hsub : Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ (p.1 = i ∨ p.2 = i)) ⊆
      Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2) :=
    fun _ hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.1⟩
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_bij (fun p _ ↦ if p.1 = i then p.2 else p.1) ?_ ?_ ?_ ?_
    · rintro ⟨a, b⟩ hp; rcases (Finset.mem_filter.mp hp).2 with ⟨hab, rfl | rfl⟩
      · simp [hab.ne']
      · simp [hab.ne]
    · rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ heq
      rcases (Finset.mem_filter.mp hp₁).2 with ⟨h1, rfl | rfl⟩ <;>
        rcases (Finset.mem_filter.mp hp₂).2 with ⟨h2, rfl | rfl⟩
      · simp only [↓reduceIte] at heq; exact Prod.ext rfl heq
      · simp only [↓reduceIte, h2.ne] at heq; subst heq; exact (lt_asymm h1 h2).elim
      · simp only [h1.ne, ↓reduceIte] at heq; subst heq; exact (lt_asymm h1 h2).elim
      · simp only [h1.ne, h2.ne, ↓reduceIte] at heq; exact Prod.ext heq rfl
    · intro j hj; rcases lt_or_gt_of_ne (Finset.mem_erase.mp hj).1 with hlt | hgt
      · exact ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, Or.inr rfl⟩,
          by simp [hlt.ne]⟩
      · exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, Or.inl rfl⟩, by simp⟩
    · rintro ⟨a, b⟩ hp; rcases (Finset.mem_filter.mp hp).2 with ⟨hab, rfl | rfl⟩
      · simp only [↓reduceIte]; exact xyPairOp_oneHotKet_left a b
      · simp only [hab.ne, ↓reduceIte]; exact xyPairOp_oneHotKet_right a b
  · rintro ⟨a, b⟩ hp hnot
    have hab : a < b := (Finset.mem_filter.mp hp).2
    have hnor : ¬ (a = i ∨ b = i) :=
      fun hor ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, hor⟩)
    push Not at hnor; exact xyPairOp_oneHotKet_of_ne hab.ne hnor.1.symm hnor.2.symm

private lemma commutatorOp_xyPairOp_binaryProjectorOp_of_ne {N : ℕ} {u v w : Fin N}
    (hwu : w ≠ u) (hwv : w ≠ v) : commutatorOp (xyPairOp u v) (binaryProjectorOp w) = 0 := by
  ext ψ x
  rw [commutatorOp_apply, LinearMap.zero_apply, PiLp.sub_apply, PiLp.zero_apply, sub_eq_zero,
    xyPairOp_ofLp, binaryProjectorOp_apply, binaryProjectorOp_apply, xyPairOp_ofLp,
    bitFlip_ne _ hwv, bitFlip_ne _ hwu]
  cases x w <;> simp

private lemma commutatorOp_xyPairOp_binaryProjectorOp_pair {N : ℕ} {u v : Fin N} (huv : u ≠ v) :
    commutatorOp (xyPairOp u v) (binaryProjectorOp u + binaryProjectorOp v) = 0 := by
  ext ψ x
  rw [commutatorOp_apply, LinearMap.zero_apply, PiLp.sub_apply, PiLp.zero_apply, sub_eq_zero,
    xyPairOp_ofLp_of_ne huv, LinearMap.add_apply, PiLp.add_apply, binaryProjectorOp_apply,
    binaryProjectorOp_apply, LinearMap.add_apply, PiLp.add_apply, binaryProjectorOp_apply,
    binaryProjectorOp_apply, xyPairOp_ofLp_of_ne huv, bitFlip_same, bitFlip_ne _ huv,
    bitFlip_same, bitFlip_ne _ huv.symm]
  cases x u <;> cases x v <;> simp

theorem commutatorOp_xyPairOp_excitationNumberOp {n : ℕ} (i j : Fin n) :
    commutatorOp (xyPairOp i j) (excitationNumberOp n) = 0 := by
  rw [excitationNumberOp_def]; simp_rw [sigmaPlusOp_comp_sigmaMinusOp]
  rcases eq_or_ne i j with rfl | hij
  · rw [xyPairOp_def, pauliXOp_comp_self, pauliYOp_comp_self, ← two_smul ℂ,
      commutatorOp_smul_left, commutatorOp_id_left, smul_zero]
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
      ← add_assoc, commutatorOp_add_right, commutatorOp_xyPairOp_binaryProjectorOp_pair hij,
      zero_add]
    ext1 ψ; rw [commutatorOp_apply, linearMap_sum_apply, linearMap_sum_apply, map_sum,
      ← Finset.sum_sub_distrib, LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rcases Finset.mem_erase.mp hk with ⟨hkj, hki⟩
    simpa [commutatorOp_apply] using DFunLike.congr_fun
      (commutatorOp_xyPairOp_binaryProjectorOp_of_ne (Finset.mem_erase.mp hki).1 hkj) ψ

/-- Single-block excitation conservation: $[H_M^{(b)}, \hat{N}] = 0$. -/
theorem commutatorOp_blockXYMixerOp_excitationNumberOp (n : ℕ) :
    commutatorOp (blockXYMixerOp n) (excitationNumberOp n) = 0 := by
  ext1 ψ; rw [commutatorOp_apply, blockXYMixerOp_def, linearMap_sum_apply, linearMap_sum_apply,
    map_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_eq_zero fun p _ ↦ by
    simpa [commutatorOp_apply] using
      DFunLike.congr_fun (commutatorOp_xyPairOp_excitationNumberOp p.1 p.2) ψ

/-- Multi-block excitation conservation `[multiBlockXYMixerOp m n, blockExcitationNumberOp m n b] =
0`. -/
theorem commutatorOp_multiBlockXYMixerOp_blockExcitationNumberOp (m n : ℕ) (b : Fin m) :
    commutatorOp (multiBlockXYMixerOp m n) (blockExcitationNumberOp m n b) = 0 := by
  suffices hpair : ∀ (b' : Fin m) (i j : Fin n), i < j →
      commutatorOp (xyPairOp (blockWireEquiv m n (b', i)) (blockWireEquiv m n (b', j)))
        (blockExcitationNumberOp m n b) = 0 by
    ext1 ψ; rw [commutatorOp_apply, multiBlockXYMixerOp_def, linearMap_sum_apply,
      linearMap_sum_apply]
    simp_rw [linearMap_sum_apply, map_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_eq_zero fun b' _ ↦ Finset.sum_eq_zero fun p hp ↦ by
      simpa [commutatorOp_apply] using
        DFunLike.congr_fun (hpair b' p.1 p.2 (Finset.mem_filter.mp hp).2) ψ
  intro b' i j hij; rw [blockExcitationNumberOp_def]; simp_rw [sigmaPlusOp_comp_sigmaMinusOp]
  rcases eq_or_ne b' b with rfl | hbb
  · have hwij : blockWireEquiv m n (b', i) ≠ blockWireEquiv m n (b', j) :=
      fun h ↦ hij.ne (Prod.mk.inj ((blockWireEquiv m n).injective h)).2
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.ne.symm, Finset.mem_univ j⟩),
      ← add_assoc, commutatorOp_add_right, commutatorOp_xyPairOp_binaryProjectorOp_pair hwij,
      zero_add]
    ext1 ψ; rw [commutatorOp_apply, linearMap_sum_apply, linearMap_sum_apply, map_sum,
      ← Finset.sum_sub_distrib, LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rcases Finset.mem_erase.mp hk with ⟨hkj, hki⟩
    have h1 : blockWireEquiv m n (b', k) ≠ blockWireEquiv m n (b', i) :=
      fun h ↦ (Finset.mem_erase.mp hki).1 (Prod.mk.inj ((blockWireEquiv m n).injective h)).2
    have h2 : blockWireEquiv m n (b', k) ≠ blockWireEquiv m n (b', j) :=
      fun h ↦ hkj (Prod.mk.inj ((blockWireEquiv m n).injective h)).2
    simpa [commutatorOp_apply] using
      DFunLike.congr_fun (commutatorOp_xyPairOp_binaryProjectorOp_of_ne h1 h2) ψ
  · ext1 ψ; rw [commutatorOp_apply, linearMap_sum_apply, linearMap_sum_apply, map_sum,
      ← Finset.sum_sub_distrib, LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hne : ∀ r : Fin n, blockWireEquiv m n (b, k) ≠ blockWireEquiv m n (b', r) :=
      fun r h ↦ hbb (Prod.mk.inj ((blockWireEquiv m n).injective h)).1.symm
    simpa [commutatorOp_apply] using
      DFunLike.congr_fun (commutatorOp_xyPairOp_binaryProjectorOp_of_ne (hne i) (hne j)) ψ

/-- The single-block one-hot subspace $\mathcal{H}_1$ is invariant under `blockXYMixerOp n`. -/
theorem blockXYMixerOp_mem_oneHotSubspace {n : ℕ} {ψ : QubitSpace n}
    (hψ : ψ ∈ oneHotSubspace n) : blockXYMixerOp n ψ ∈ oneHotSubspace n := by
  rw [eq_sum_oneHotKet_of_mem_oneHotSubspace hψ, map_sum]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [map_smul, blockXYMixerOp_oneHotKet]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
    (Submodule.sum_mem _ fun j _ ↦ oneHotKet_mem_oneHotSubspace j))

/-- The single-block one-hot subspace $\mathcal{H}_1$ is invariant under `hoppingXYMixerOp n`. -/
theorem hoppingXYMixerOp_mem_oneHotSubspace {n : ℕ} {ψ : QubitSpace n}
    (hψ : ψ ∈ oneHotSubspace n) : hoppingXYMixerOp n ψ ∈ oneHotSubspace n :=
  Submodule.smul_mem _ _ (blockXYMixerOp_mem_oneHotSubspace hψ)

/-- Membership in `encodedOneHotSubspace m n` iff every block excitation operator acts as `id`. -/
theorem mem_encodedOneHotSubspace_iff_blockExcitationNumberOp {m n : ℕ}
    (ψ : QubitSpace (m * n)) :
    ψ ∈ encodedOneHotSubspace m n ↔ ∀ b : Fin m, blockExcitationNumberOp m n b ψ = ψ := by
  rw [mem_encodedOneHotSubspace_iff]
  refine ⟨fun h b ↦ ?_, fun h x hx ↦ ?_⟩
  · ext x; rw [blockExcitationNumberOp_eq_diagBasisOp, diagBasisOp_apply]
    by_cases hex : ∃ z : Fin m → Fin n, x = blockOneHotBitstring z
    · obtain ⟨z, rfl⟩ := hex
      rw [(forall_card_filter_block_eq_one_iff_exists_blockOneHotBitstring
        (blockOneHotBitstring z)).mpr ⟨z, rfl⟩ b]; simp
    · push Not at hex; simp [h x hex]
  · have hnot : ¬ ∀ b : Fin m,
        (Finset.univ.filter fun i : Fin n ↦ x (blockWireEquiv m n (b, i))).card = 1 := by
      rw [forall_card_filter_block_eq_one_iff_exists_blockOneHotBitstring]
      rintro ⟨z, rfl⟩; exact hx z rfl
    push Not at hnot; obtain ⟨b, hb⟩ := hnot
    have heq := congrArg (fun v : QubitSpace (m * n) ↦ v.ofLp x) (h b)
    rw [blockExcitationNumberOp_eq_diagBasisOp, diagBasisOp_apply] at heq
    rcases mul_eq_zero.mp (show ((((Finset.univ.filter fun i : Fin n ↦
        x (blockWireEquiv m n (b, i))).card : ℝ) : ℂ) - 1) * ψ.ofLp x = 0 by
      linear_combination heq) with hc | h0
    · exact (hb (Nat.cast_injective (R := ℂ) (by simpa using sub_eq_zero.mp hc))).elim
    · exact h0

/-- `encodedOneHotSubspace m n` is invariant under `multiBlockXYMixerOp m n`. -/
theorem multiBlockXYMixerOp_mem_encodedOneHotSubspace {m n : ℕ} {ψ : QubitSpace (m * n)}
    (hψ : ψ ∈ encodedOneHotSubspace m n) :
    multiBlockXYMixerOp m n ψ ∈ encodedOneHotSubspace m n := by
  rw [mem_encodedOneHotSubspace_iff_blockExcitationNumberOp] at hψ ⊢
  intro b
  have hcomm := DFunLike.congr_fun
    (commutatorOp_multiBlockXYMixerOp_blockExcitationNumberOp m n b) ψ
  rw [commutatorOp_apply, LinearMap.zero_apply, sub_eq_zero, hψ b] at hcomm
  exact hcomm.symm

end LadderAndExcitation

/-! ### 2. Two-qubit RXX/RYY rotations, pair synthesis, and pair commutativity -/

section PairGateSynthesis

private lemma toEuclideanLin_ofLp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) (i : ι) :
    (Matrix.toEuclideanLin M ψ).ofLp i = (M *ᵥ ψ.ofLp) i := by rw [Matrix.toLpLin_apply]

private lemma toEuclideanLin_symm_comp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι) :
    Matrix.toEuclideanLin.symm (A ∘ₗ B) =
      Matrix.toEuclideanLin.symm A * Matrix.toEuclideanLin.symm B := by
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toEuclideanLin.apply_symm_apply, Matrix.toLpLin_mul_same,
    Matrix.toEuclideanLin.apply_symm_apply, Matrix.toEuclideanLin.apply_symm_apply]

private lemma hasSum_complex_exp (z : ℂ) :
    HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • z ^ k) (Complex.exp z) := by
  rw [Complex.exp_eq_exp_ℂ]
  convert NormedSpace.expSeries_div_hasSum_exp z using 1
  ext k; rw [div_eq_inv_mul, Rat.smul_def, Rat.cast_inv, Rat.cast_natCast]

private lemma matrix_idempotent_pow {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    {P : Matrix ι ι R} (hP : P * P = P) (c₁ c₂ : R) (k : ℕ) :
    (c₁ • P + c₂ • (1 - P)) ^ k = c₁ ^ k • P + c₂ ^ k • (1 - P) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hP1 : P * (1 - P) = 0 := by rw [mul_sub, mul_one, hP, sub_self]
    have h1P : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hP, sub_self]
    have h11 : (1 - P) * (1 - P) = 1 - P := by rw [sub_mul, one_mul, hP1, sub_zero]
    rw [pow_succ, ih]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hP, hP1, h1P, h11, smul_zero,
      add_zero, zero_add, smul_smul, ← pow_succ']

private lemma matrix_exp_of_idempotent {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP : P * P = P) (c₁ c₂ : ℂ) :
    NormedSpace.exp (c₁ • P + c₂ • (1 - P)) = Complex.exp c₁ • P + Complex.exp c₂ • (1 - P) := by
  ext r s
  have hpow : ∀ k : ℕ, (k.factorial⁻¹ : ℚ) • ((c₁ • P + c₂ • (1 - P)) ^ k) r s =
      ((k.factorial⁻¹ : ℚ) • c₁ ^ k) * P r s +
        ((k.factorial⁻¹ : ℚ) • c₂ ^ k) * (1 - P) r s := fun k ↦ by
    rw [matrix_idempotent_pow hP c₁ c₂ k]; simp [Rat.smul_def, mul_assoc]
  have hsum := ((hasSum_complex_exp c₁).mul_right (P r s)).add
    ((hasSum_complex_exp c₂).mul_right ((1 - P) r s))
  simp_rw [← hpow] at hsum
  exact (Matrix.exp_series_hasSum_exp_apply (c₁ • P + c₂ • (1 - P)) r s).unique hsum

lemma matrix_exp_neg_I_smul_of_mul_self_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M * M = 1) (θ : ℝ) :
    NormedSpace.exp (-Complex.I • (θ : ℂ) • M) =
      Complex.cos θ • (1 : Matrix ι ι ℂ) - (Complex.I * Complex.sin θ) • M := by
  let P : Matrix ι ι ℂ := (2 : ℂ)⁻¹ • (1 + M)
  have hP : P * P = P := by
    have hmul : (1 + M) * (1 + M) = (2 : ℂ) • (1 + M) := by
      rw [add_mul, mul_add, mul_add, one_mul, mul_one, hM]; ext a b; simp; ring
    ext a b; simp only [P, smul_mul_assoc, mul_smul_comm, hmul, smul_smul, Matrix.smul_apply,
      smul_eq_mul]; ring
  have h1P : 1 - P = (2 : ℂ)⁻¹ • (1 - M) := by ext i j; simp [P]; ring
  have hdecomp : -Complex.I • (θ : ℂ) • M =
      (-(θ : ℂ) * Complex.I) • P + ((θ : ℂ) * Complex.I) • (1 - P) := by
    rw [h1P]; ext i j; simp [P]; ring
  rw [hdecomp, matrix_exp_of_idempotent hP, h1P,
    show -(θ : ℂ) * Complex.I = (-(θ : ℂ)) * Complex.I by ring, Complex.exp_mul_I,
    Complex.cos_neg, Complex.sin_neg, Complex.exp_mul_I]
  ext i j; simp only [P, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- Operator exponential $\exp(-i\beta H)$ on `QubitSpace n`. -/
noncomputable def qubitHamiltonianExp {n : ℕ} (β : ℝ) (H : QubitSpace n →ₗ[ℂ] QubitSpace n) :
    QubitSpace n →ₗ[ℂ] QubitSpace n :=
  Matrix.toEuclideanLin (NormedSpace.exp (-Complex.I • (β : ℂ) • Matrix.toEuclideanLin.symm H))
lemma qubitHamiltonianExp_def {n : ℕ} (β : ℝ) (H : QubitSpace n →ₗ[ℂ] QubitSpace n) :
    qubitHamiltonianExp β H = Matrix.toEuclideanLin
      (NormedSpace.exp (-Complex.I • (β : ℂ) • Matrix.toEuclideanLin.symm H)) := rfl

@[simp] theorem qubitHamiltonianExp_zero_left {n : ℕ} (H : QubitSpace n →ₗ[ℂ] QubitSpace n) :
    qubitHamiltonianExp 0 H = LinearMap.id := by simp [qubitHamiltonianExp_def, Matrix.toLpLin_one]

/-- Two-qubit $\mathrm{RXX}_{ij}(\theta) = \exp(-i\frac{\theta}{2} X_i X_j)$ gate. -/
noncomputable def pauliXXRotOp {n : ℕ} (θ : ℝ) (i j : Fin n) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  Complex.cos (θ / 2 : ℝ) • LinearMap.id -
    (Complex.I * Complex.sin (θ / 2 : ℝ)) • (pauliXOp i ∘ₗ pauliXOp j)
lemma pauliXXRotOp_def {n : ℕ} (θ : ℝ) (i j : Fin n) :
    pauliXXRotOp θ i j = Complex.cos (θ / 2 : ℝ) • LinearMap.id -
      (Complex.I * Complex.sin (θ / 2 : ℝ)) • (pauliXOp i ∘ₗ pauliXOp j) := rfl

/-- Two-qubit $\mathrm{RYY}_{ij}(\theta) = \exp(-i\frac{\theta}{2} Y_i Y_j)$ gate. -/
noncomputable def pauliYYRotOp {n : ℕ} (θ : ℝ) (i j : Fin n) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  Complex.cos (θ / 2 : ℝ) • LinearMap.id -
    (Complex.I * Complex.sin (θ / 2 : ℝ)) • (pauliYOp i ∘ₗ pauliYOp j)
lemma pauliYYRotOp_def {n : ℕ} (θ : ℝ) (i j : Fin n) :
    pauliYYRotOp θ i j = Complex.cos (θ / 2 : ℝ) • LinearMap.id -
      (Complex.I * Complex.sin (θ / 2 : ℝ)) • (pauliYOp i ∘ₗ pauliYOp j) := rfl

private lemma pauliXX_comp_self {n : ℕ} (i j : Fin n) :
    (pauliXOp i ∘ₗ pauliXOp j) ∘ₗ (pauliXOp i ∘ₗ pauliXOp j) = LinearMap.id := by
  have hcomm := (commutatorOp_eq_zero_iff _ _).mp (commutatorOp_pauliXOp j i)
  calc (pauliXOp i ∘ₗ pauliXOp j) ∘ₗ (pauliXOp i ∘ₗ pauliXOp j)
      = pauliXOp i ∘ₗ (pauliXOp j ∘ₗ pauliXOp i) ∘ₗ pauliXOp j := rfl
    _ = (pauliXOp i ∘ₗ pauliXOp i) ∘ₗ (pauliXOp j ∘ₗ pauliXOp j) := by rw [hcomm]; rfl
    _ = LinearMap.id := by rw [pauliXOp_comp_self, pauliXOp_comp_self, LinearMap.id_comp]

private lemma pauliYY_comp_self {n : ℕ} (i j : Fin n) :
    (pauliYOp i ∘ₗ pauliYOp j) ∘ₗ (pauliYOp i ∘ₗ pauliYOp j) = LinearMap.id := by
  have hcomm := (commutatorOp_eq_zero_iff _ _).mp (commutatorOp_pauliYOp j i)
  calc (pauliYOp i ∘ₗ pauliYOp j) ∘ₗ (pauliYOp i ∘ₗ pauliYOp j)
      = pauliYOp i ∘ₗ (pauliYOp j ∘ₗ pauliYOp i) ∘ₗ pauliYOp j := rfl
    _ = (pauliYOp i ∘ₗ pauliYOp i) ∘ₗ (pauliYOp j ∘ₗ pauliYOp j) := by rw [hcomm]; rfl
    _ = LinearMap.id := by rw [pauliYOp_comp_self, pauliYOp_comp_self, LinearMap.id_comp]

/-- Two-qubit Pauli operators $X_i X_j$ and $Y_i Y_j$ commute for all sites $i, j$. -/
theorem commutatorOp_pauliXX_pauliYY {n : ℕ} (i j : Fin n) :
    commutatorOp (pauliXOp i ∘ₗ pauliXOp j) (pauliYOp i ∘ₗ pauliYOp j) = 0 := by
  rcases eq_or_ne i j with rfl | hij
  · rw [pauliXOp_comp_self, commutatorOp_id_left]
  · rw [commutatorOp_eq_zero_iff]
    have hXY_ij := (commutatorOp_eq_zero_iff _ _).mp (commutatorOp_pauliXOp_pauliYOp_of_ne hij)
    have hXY_ji :=
      (commutatorOp_eq_zero_iff _ _).mp (commutatorOp_pauliXOp_pauliYOp_of_ne hij.symm)
    have hanti : ∀ k : Fin n, pauliXOp k ∘ₗ pauliYOp k = -(pauliYOp k ∘ₗ pauliXOp k) :=
      fun k ↦ eq_neg_of_add_eq_zero_left (anticommutatorOp_pauliXOp_pauliYOp_same k)
    calc (pauliXOp i ∘ₗ pauliXOp j) ∘ₗ (pauliYOp i ∘ₗ pauliYOp j)
        = pauliXOp i ∘ₗ (pauliXOp j ∘ₗ pauliYOp i) ∘ₗ pauliYOp j := rfl
      _ = (pauliXOp i ∘ₗ pauliYOp i) ∘ₗ (pauliXOp j ∘ₗ pauliYOp j) := by rw [hXY_ji]; rfl
      _ = (-(pauliYOp i ∘ₗ pauliXOp i)) ∘ₗ (-(pauliYOp j ∘ₗ pauliXOp j)) := by rw [hanti i, hanti j]
      _ = pauliYOp i ∘ₗ (pauliXOp i ∘ₗ pauliYOp j) ∘ₗ pauliXOp j := by
          simp only [LinearMap.neg_comp, LinearMap.comp_neg, neg_neg]; rfl
      _ = (pauliYOp i ∘ₗ pauliYOp j) ∘ₗ (pauliXOp i ∘ₗ pauliXOp j) := by rw [hXY_ij]; rfl

theorem pauliXXRotOp_eq_qubitHamiltonianExp {n : ℕ} (θ : ℝ) (i j : Fin n) :
    pauliXXRotOp θ i j = qubitHamiltonianExp (θ / 2) (pauliXOp i ∘ₗ pauliXOp j) := by
  have hsq : Matrix.toEuclideanLin.symm (pauliXOp i ∘ₗ pauliXOp j) *
      Matrix.toEuclideanLin.symm (pauliXOp i ∘ₗ pauliXOp j) = 1 := by
    rw [← toEuclideanLin_symm_comp, pauliXX_comp_self, Matrix.toLpLin_symm_id]
  rw [qubitHamiltonianExp_def, matrix_exp_neg_I_smul_of_mul_self_eq_one hsq, map_sub, map_smul,
    map_smul, Matrix.toLpLin_one, LinearEquiv.apply_symm_apply, pauliXXRotOp_def]

theorem pauliYYRotOp_eq_qubitHamiltonianExp {n : ℕ} (θ : ℝ) (i j : Fin n) :
    pauliYYRotOp θ i j = qubitHamiltonianExp (θ / 2) (pauliYOp i ∘ₗ pauliYOp j) := by
  have hsq : Matrix.toEuclideanLin.symm (pauliYOp i ∘ₗ pauliYOp j) *
      Matrix.toEuclideanLin.symm (pauliYOp i ∘ₗ pauliYOp j) = 1 := by
    rw [← toEuclideanLin_symm_comp, pauliYY_comp_self, Matrix.toLpLin_symm_id]
  rw [qubitHamiltonianExp_def, matrix_exp_neg_I_smul_of_mul_self_eq_one hsq, map_sub, map_smul,
    map_smul, Matrix.toLpLin_one, LinearEquiv.apply_symm_apply, pauliYYRotOp_def]

/-- Pair synthesis $\mathrm{RXX}_{ij}(2\beta) \circ \mathrm{RYY}_{ij}(2\beta) = \exp(-i\beta
(X_i X_j + Y_i Y_j))$. -/
theorem pauliXXRotOp_comp_pauliYYRotOp_two_mul {n : ℕ} (β : ℝ) (i j : Fin n) :
    pauliXXRotOp (2 * β) i j ∘ₗ pauliYYRotOp (2 * β) i j =
      qubitHamiltonianExp β (xyPairOp i j) := by
  rw [pauliXXRotOp_eq_qubitHamiltonianExp, pauliYYRotOp_eq_qubitHamiltonianExp,
    show (2 * β) / 2 = β by ring, qubitHamiltonianExp_def, qubitHamiltonianExp_def,
    qubitHamiltonianExp_def, ← Matrix.toLpLin_mul_same]
  congr 1
  have hcomm : Commute (Matrix.toEuclideanLin.symm (pauliXOp i ∘ₗ pauliXOp j))
      (Matrix.toEuclideanLin.symm (pauliYOp i ∘ₗ pauliYOp j)) := by
    rw [commute_iff_eq, ← toEuclideanLin_symm_comp, ← toEuclideanLin_symm_comp]; congr 1
    exact sub_eq_zero.mp (by simpa [commutatorOp_def] using commutatorOp_pauliXX_pauliYY i j)
  rw [← Matrix.exp_add_of_commute _ _
    (hcomm.smul_left _ |>.smul_left _ |>.smul_right _ |>.smul_right _),
    xyPairOp_def, map_add, smul_add, smul_add]

private lemma commutatorOp_comp_comp_of_zero {R V : Type*} [Ring R] [AddCommGroup V]
    [Module R V] {A B C D : V →ₗ[R] V} (hAC : commutatorOp A C = 0)
    (hAD : commutatorOp A D = 0) (hBC : commutatorOp B C = 0) (hBD : commutatorOp B D = 0) :
    commutatorOp (A ∘ₗ B) (C ∘ₗ D) = 0 := by
  rw [commutatorOp_comp_left, commutatorOp_comp_right, commutatorOp_comp_right,
    hBC, hBD, hAC, hAD]; simp

/-- Two-local XY pair Hamiltonians on disjoint wire pairs $(u_1, v_1)$ and $(u_2, v_2)$ commute. -/
theorem commutatorOp_xyPairOp_of_disjoint {n : ℕ} {u₁ v₁ u₂ v₂ : Fin n}
    (h11 : u₁ ≠ u₂) (h12 : u₁ ≠ v₂) (h21 : v₁ ≠ u₂) (h22 : v₁ ≠ v₂) :
    commutatorOp (xyPairOp u₁ v₁) (xyPairOp u₂ v₂) = 0 := by
  have hYX : ∀ {a b : Fin n}, a ≠ b → commutatorOp (pauliYOp a) (pauliXOp b) = 0 :=
    fun hab ↦ by rw [commutatorOp_skew, commutatorOp_pauliXOp_pauliYOp_of_ne hab.symm, neg_zero]
  rw [xyPairOp_def, xyPairOp_def, commutatorOp_add_left, commutatorOp_add_right,
    commutatorOp_add_right,
    commutatorOp_comp_comp_of_zero (commutatorOp_pauliXOp _ _) (commutatorOp_pauliXOp _ _)
      (commutatorOp_pauliXOp _ _) (commutatorOp_pauliXOp _ _),
    commutatorOp_comp_comp_of_zero (commutatorOp_pauliXOp_pauliYOp_of_ne h11)
      (commutatorOp_pauliXOp_pauliYOp_of_ne h12) (commutatorOp_pauliXOp_pauliYOp_of_ne h21)
      (commutatorOp_pauliXOp_pauliYOp_of_ne h22),
    commutatorOp_comp_comp_of_zero (hYX h11) (hYX h12) (hYX h21) (hYX h22),
    commutatorOp_comp_comp_of_zero (commutatorOp_pauliYOp _ _) (commutatorOp_pauliYOp _ _)
      (commutatorOp_pauliYOp _ _) (commutatorOp_pauliYOp _ _)]; simp

/-- Pair Hamiltonians acting on distinct blocks $b \ne b'$ commute. -/
theorem commutatorOp_blockWire_xyPairOp_of_ne {m n : ℕ} {b b' : Fin m} (hbb : b ≠ b')
    (i j i' j' : Fin n) :
    commutatorOp (xyPairOp (blockWireEquiv m n (b, i)) (blockWireEquiv m n (b, j)))
      (xyPairOp (blockWireEquiv m n (b', i')) (blockWireEquiv m n (b', j'))) = 0 := by
  have hne : ∀ u v : Fin n, blockWireEquiv m n (b, u) ≠ blockWireEquiv m n (b', v) :=
    fun u v h ↦ hbb (Prod.mk.inj ((blockWireEquiv m n).injective h)).1
  exact commutatorOp_xyPairOp_of_disjoint (hne i i') (hne i j') (hne j i') (hne j j')

/-- Overlapping XY pair Hamiltonians $H_{01}$ and $H_{12}$ on $n = 3$ qubits do not commute. -/
theorem commutatorOp_xyPairOp_fin_three_ne_zero :
    commutatorOp (xyPairOp (0 : Fin 3) 1) (xyPairOp (1 : Fin 3) 2) ≠ 0 := by
  intro h
  have h0 := DFunLike.congr_fun h (oneHotKet (0 : Fin 3))
  rw [commutatorOp_apply, LinearMap.zero_apply,
    xyPairOp_oneHotKet_of_ne (by decide) (by decide) (by decide), map_zero,
    xyPairOp_oneHotKet_left, map_smul, xyPairOp_oneHotKet_left, zero_sub, smul_smul] at h0
  have hc := congrArg (fun v : QubitSpace 3 ↦ v.ofLp (oneHotBitstring (2 : Fin 3))) h0
  simp at hc

private lemma qubitHamiltonianExp_xyPairOp_oneHotKet_left {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (β : ℝ) :
    qubitHamiltonianExp β (xyPairOp i j) (oneHotKet i) =
      Complex.cos (2 * β : ℝ) • oneHotKet i -
        (Complex.I * Complex.sin (2 * β : ℝ)) • oneHotKet j := by
  rw [← pauliXXRotOp_comp_pauliYYRotOp_two_mul, LinearMap.comp_apply, pauliYYRotOp_def,
    pauliXXRotOp_def, show (2 * β) / 2 = β by ring]
  have hX : (pauliXOp i ∘ₗ pauliXOp j) (oneHotKet i) = oneHotKet j := by
    rw [LinearMap.comp_apply, oneHotKet_def, oneHotKet_def, pauliXOp_ket, pauliXOp_ket,
      bitFlip_bitFlip_oneHotBitstring hij]
  have hX' : (pauliXOp i ∘ₗ pauliXOp j) (oneHotKet j) = oneHotKet i := by
    rw [LinearMap.comp_apply, oneHotKet_def, oneHotKet_def, pauliXOp_ket, pauliXOp_ket,
      bitFlip_comm_of_ne hij, bitFlip_bitFlip_oneHotBitstring hij.symm]
  have hY : (pauliYOp i ∘ₗ pauliYOp j) (oneHotKet i) = oneHotKet j := by
    calc (pauliYOp i ∘ₗ pauliYOp j) (oneHotKet i)
        = xyPairOp i j (oneHotKet i) - (pauliXOp i ∘ₗ pauliXOp j) (oneHotKet i) := by
          simp [xyPairOp_def]
      _ = (2 : ℂ) • oneHotKet j - oneHotKet j := by rw [xyPairOp_oneHotKet_left, hX]
      _ = oneHotKet j := by rw [two_smul, add_sub_cancel_left]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, hY, map_sub, map_smul,
    hX, hX']
  have hcos : Complex.cos (2 * β : ℝ) = Complex.cos (β : ℂ) ^ 2 - Complex.sin (β : ℂ) ^ 2 := by
    push_cast; rw [show (2 : ℂ) * β = β + β by ring, Complex.cos_add]; ring
  have hsin : Complex.sin (2 * β : ℝ) = 2 * Complex.sin (β : ℂ) * Complex.cos (β : ℂ) := by
    push_cast; rw [show (2 : ℂ) * β = β + β by ring, Complex.sin_add]; ring
  rw [hcos, hsin]; ext x; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination (Complex.sin (β : ℂ) ^ 2 * (oneHotKet i).ofLp x) * Complex.I_sq

private lemma qubitHamiltonianExp_xyPairOp_oneHotKet_of_ne {n : ℕ} {i j k : Fin n} (hij : i ≠ j)
    (hki : k ≠ i) (hkj : k ≠ j) (β : ℝ) :
    qubitHamiltonianExp β (xyPairOp i j) (oneHotKet k) = oneHotKet k := by
  rw [← pauliXXRotOp_comp_pauliYYRotOp_two_mul, LinearMap.comp_apply, pauliYYRotOp_def,
    pauliXXRotOp_def, show (2 * β) / 2 = β by ring]
  have hY : (pauliYOp i ∘ₗ pauliYOp j) (oneHotKet k) =
      -((pauliXOp i ∘ₗ pauliXOp j) (oneHotKet k)) :=
    eq_neg_of_add_eq_zero_right (xyPairOp_oneHotKet_of_ne hij hki hkj)
  have hXX : (pauliXOp i ∘ₗ pauliXOp j) ((pauliXOp i ∘ₗ pauliXOp j) (oneHotKet k)) = oneHotKet k :=
    by simpa [LinearMap.comp_apply] using DFunLike.congr_fun (pauliXX_comp_self i j) (oneHotKet k)
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, hY, smul_neg,
    sub_neg_eq_add, map_add, map_smul, hXX]
  ext x; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination ((oneHotKet k).ofLp x) * Complex.cos_sq_add_sin_sq β -
    (Complex.sin (β : ℂ) ^ 2 * (oneHotKet k).ofLp x) * Complex.I_sq

end PairGateSynthesis

/-! ### 3. Quditization and unitary intertwining on the one-hot subspace -/

section Quditization

/-- Qudit conjugation of the unnormalized block-XY mixer: $V^\dagger H_M^{(b)} V = 2 A(K_n)$. -/
theorem quditEncodingIsometry_conj_blockXYMixerOp (n : ℕ) :
    (quditEncodingIsometry n).toLinearMap.adjoint ∘ₗ blockXYMixerOp n ∘ₗ
      (quditEncodingIsometry n).toLinearMap =
      (2 : ℂ) • Matrix.toEuclideanLin ((SimpleGraph.completeGraph (Fin n)).adjMatrix ℂ) := by
  ext φ j; have hexp : φ = ∑ i : Fin n, φ.ofLp i • quditKet i := by ext k; simp [quditKet_apply]
  conv_lhs => rw [hexp]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, map_sum, map_sum, map_sum]
  simp only [LinearIsometry.coe_toLinearMap, map_smul, quditEncodingIsometry_quditKet,
    blockXYMixerOp_oneHotKet, map_sum, quditEncodingIsometry_adjoint_oneHotKet]
  rw [ofLp_sum, LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul, toEuclideanLin_ofLp,
    Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PiLp.smul_apply, PiLp.smul_apply, ofLp_sum, smul_eq_mul, smul_eq_mul]
  simp only [quditKet_apply, Finset.sum_ite_eq, Finset.mem_erase, Finset.mem_univ, and_true,
    SimpleGraph.adjMatrix_apply, SimpleGraph.completeGraph_eq_top, SimpleGraph.top_adj]
  by_cases hij : j = i
  · subst hij; simp
  · simp [hij]; ring

/-- Qudit conjugation of `hoppingXYMixerOp n`: $V^\dagger (\frac{1}{2} H_M^{(b)}) V = A(K_n)$. -/
theorem quditEncodingIsometry_conj_hoppingXYMixerOp (n : ℕ) :
    (quditEncodingIsometry n).toLinearMap.adjoint ∘ₗ hoppingXYMixerOp n ∘ₗ
      (quditEncodingIsometry n).toLinearMap =
      Matrix.toEuclideanLin ((SimpleGraph.completeGraph (Fin n)).adjMatrix ℂ) := by
  ext1 φ; simp only [hoppingXYMixerOp_def, LinearMap.comp_apply, LinearMap.smul_apply]
  have h := DFunLike.congr_fun (quditEncodingIsometry_conj_blockXYMixerOp n) φ
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at h
  rw [map_smul, h, smul_smul]; norm_num

/-- Intertwining identity $H_M^{(b)} V = 2 V A(K_n)$. -/
theorem blockXYMixerOp_quditEncodingIsometry {n : ℕ} (φ : EuclideanSpace ℂ (Fin n)) :
    blockXYMixerOp n (quditEncodingIsometry n φ) = quditEncodingIsometry n
      ((2 : ℂ) • Matrix.toEuclideanLin ((SimpleGraph.completeGraph (Fin n)).adjMatrix ℂ) φ) := by
  have hmem : blockXYMixerOp n (quditEncodingIsometry n φ) ∈ oneHotSubspace n :=
    blockXYMixerOp_mem_oneHotSubspace (by rw [← range_quditEncodingIsometry]; exact ⟨φ, rfl⟩)
  have hproj : quditEncodingIsometry n ((quditEncodingIsometry n).toLinearMap.adjoint
      (blockXYMixerOp n (quditEncodingIsometry n φ))) =
      blockXYMixerOp n (quditEncodingIsometry n φ) := by
    simpa [Submodule.starProjection_eq_self_iff.mpr hmem] using
      DFunLike.congr_fun (quditEncodingIsometry_comp_adjoint n)
        (blockXYMixerOp n (quditEncodingIsometry n φ))
  rw [← hproj]; congr 1
  simpa [LinearMap.comp_apply] using
    DFunLike.congr_fun (quditEncodingIsometry_conj_blockXYMixerOp n) φ

/-- Intertwining identity $(\frac{1}{2} H_M^{(b)}) V = V A(K_n)$. -/
theorem hoppingXYMixerOp_quditEncodingIsometry {n : ℕ} (φ : EuclideanSpace ℂ (Fin n)) :
    hoppingXYMixerOp n (quditEncodingIsometry n φ) = quditEncodingIsometry n
      (Matrix.toEuclideanLin ((SimpleGraph.completeGraph (Fin n)).adjMatrix ℂ) φ) := by
  rw [hoppingXYMixerOp_def, LinearMap.smul_apply, blockXYMixerOp_quditEncodingIsometry, map_smul,
    smul_smul]; norm_num

/-- Counterexample for $n = 2$: raw `blockXYMixerOp 2` restricted via `quditEncodingIsometry 2`
differs from $A(K_2)$ and maps `wState 2` to $2 \cdot \mathrm{wState}\,2$. -/
theorem quditEncodingIsometry_conj_blockXYMixerOp_two_ne_adjMatrix :
    (quditEncodingIsometry 2).toLinearMap.adjoint ∘ₗ blockXYMixerOp 2 ∘ₗ
        (quditEncodingIsometry 2).toLinearMap ≠
      Matrix.toEuclideanLin ((SimpleGraph.completeGraph (Fin 2)).adjMatrix ℂ) ∧
    blockXYMixerOp 2 (wState 2) = (2 : ℂ) • wState 2 ∧
    blockXYMixerOp 2 (wState 2) ≠ wState 2 := by
  have hw2 : blockXYMixerOp 2 (wState 2) = (2 : ℂ) • wState 2 := by
    rw [wState_def, map_smul, Fin.sum_univ_two, map_add, blockXYMixerOp_oneHotKet,
      blockXYMixerOp_oneHotKet, show Finset.univ.erase (0 : Fin 2) = {1} by decide,
      show Finset.univ.erase (1 : Fin 2) = {0} by decide, Finset.sum_singleton,
      Finset.sum_singleton, ← smul_add, add_comm, smul_comm]
  refine ⟨fun h ↦ ?_, hw2, fun h ↦ ?_⟩
  · have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v.ofLp 1)
      (DFunLike.congr_fun h (quditKet 0))
    rw [quditEncodingIsometry_conj_blockXYMixerOp, LinearMap.smul_apply, PiLp.smul_apply,
      smul_eq_mul, toEuclideanLin_ofLp, Matrix.mulVec, dotProduct] at h0
    simp [quditKet_apply] at h0
  · rw [hw2] at h; have hnorm := congrArg norm h
    rw [norm_smul, (isNormalizedState_iff _).mp (isNormalizedState_wState (by decide))] at hnorm
    norm_num at hnorm

private lemma hasSum_toEuclideanLin_exp_ofLp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) (i : ι) :
    HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • (Matrix.toEuclideanLin (M ^ k) v).ofLp i)
      ((Matrix.toEuclideanLin (NormedSpace.exp M) v).ofLp i) := by
  simp_rw [toEuclideanLin_ofLp, Matrix.mulVec, dotProduct]
  convert hasSum_finset_sum Finset.univ (fun j _ ↦
    (Matrix.exp_series_hasSum_exp_apply M i j).mul_right (v.ofLp j)) using 1
  ext k; simp [Rat.smul_def, Finset.mul_sum, mul_assoc]

theorem qubitHamiltonianExp_intertwine {n : ℕ}
    {H : QubitSpace n →ₗ[ℂ] QubitSpace n} {A : Matrix (Fin n) (Fin n) ℂ}
    (hinter : ∀ φ : EuclideanSpace ℂ (Fin n),
      H (quditEncodingIsometry n φ) = quditEncodingIsometry n (Matrix.toEuclideanLin A φ))
    (β : ℝ) (φ : EuclideanSpace ℂ (Fin n)) :
    qubitHamiltonianExp β H (quditEncodingIsometry n φ) = quditEncodingIsometry n
      (Matrix.toEuclideanLin (NormedSpace.exp (-Complex.I • (β : ℂ) • A)) φ) := by
  set c : ℂ := -Complex.I * (β : ℂ)
  set MH := c • Matrix.toEuclideanLin.symm H; set MA := c • A
  have hpow : ∀ (k : ℕ) (v : EuclideanSpace ℂ (Fin n)),
      Matrix.toEuclideanLin (MH ^ k) (quditEncodingIsometry n v) =
        quditEncodingIsometry n (Matrix.toEuclideanLin (MA ^ k) v) := by
    intro k; induction k with
    | zero => intro v; simp
    | succ k ih =>
      intro v; rw [pow_succ', Matrix.toLpLin_mul_same, LinearMap.comp_apply, ih, pow_succ',
        Matrix.toLpLin_mul_same, LinearMap.comp_apply]
      have hMH : Matrix.toEuclideanLin MH = c • H := by
        rw [LinearEquiv.map_smul, Matrix.toEuclideanLin.apply_symm_apply]
      rw [hMH, LinearEquiv.map_smul, LinearMap.smul_apply, LinearMap.smul_apply, hinter, map_smul]
  rw [qubitHamiltonianExp_def, show -Complex.I • (β : ℂ) • Matrix.toEuclideanLin.symm H = MH from
    smul_smul _ _ _, show -Complex.I • (β : ℂ) • A = MA from smul_smul _ _ _]
  ext x; have hsum_lhs := hasSum_toEuclideanLin_exp_ofLp MH (quditEncodingIsometry n φ) x
  by_cases hx : ∃ j : Fin n, x = oneHotBitstring j
  · obtain ⟨j, rfl⟩ := hx; rw [quditEncodingIsometry_ofLp_oneHotBitstring]
    have heq_terms : (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) •
          (Matrix.toEuclideanLin (MH ^ k) (quditEncodingIsometry n φ)).ofLp (oneHotBitstring j)) =
        (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • (Matrix.toEuclideanLin (MA ^ k) φ).ofLp j) := by
      ext k; rw [hpow k φ, quditEncodingIsometry_ofLp_oneHotBitstring]
    rw [heq_terms] at hsum_lhs; exact hsum_lhs.unique (hasSum_toEuclideanLin_exp_ofLp MA φ j)
  · push Not at hx; rw [quditEncodingIsometry_ofLp_of_ne _ hx]
    have heq_zero : (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) •
          (Matrix.toEuclideanLin (MH ^ k) (quditEncodingIsometry n φ)).ofLp x) = 0 := by
      ext k; rw [hpow k φ, quditEncodingIsometry_ofLp_of_ne _ hx, smul_zero]; rfl
    rw [heq_zero] at hsum_lhs; exact hsum_lhs.unique hasSum_zero

/-- Unitary intertwining on $\mathcal{H}_1$ for `hoppingXYMixerOp n`. -/
theorem qubitHamiltonianExp_hoppingXYMixerOp_oneHotSubspace {n : ℕ} (β : ℝ) {ψ : QubitSpace n}
    (hψ : ψ ∈ oneHotSubspace n) :
    qubitHamiltonianExp β (hoppingXYMixerOp n) ψ ∈ oneHotSubspace n ∧
    qubitHamiltonianExp β (hoppingXYMixerOp n) ψ = quditEncodingIsometry n
      (Matrix.toEuclideanLin (encodedBlockMixerMatrix n β)
        ((quditEncodingIsometry n).toLinearMap.adjoint ψ)) := by
  have hproj : quditEncodingIsometry n ((quditEncodingIsometry n).toLinearMap.adjoint ψ) = ψ := by
    simpa [Submodule.starProjection_eq_self_iff.mpr hψ] using
      DFunLike.congr_fun (quditEncodingIsometry_comp_adjoint n) ψ
  have heq : qubitHamiltonianExp β (hoppingXYMixerOp n) ψ = quditEncodingIsometry n
      (Matrix.toEuclideanLin (encodedBlockMixerMatrix n β)
        ((quditEncodingIsometry n).toLinearMap.adjoint ψ)) := by
    conv_lhs => rw [← hproj]
    exact qubitHamiltonianExp_intertwine (fun φ ↦ hoppingXYMixerOp_quditEncodingIsometry φ) β _
  exact ⟨by rw [heq, ← range_quditEncodingIsometry]; exact ⟨_, rfl⟩, heq⟩

/-- Unitary intertwining for raw `blockXYMixerOp n` at angle $\beta / 2$. -/
theorem qubitHamiltonianExp_blockXYMixerOp_div_two_oneHotSubspace {n : ℕ} (β : ℝ)
    {ψ : QubitSpace n} (hψ : ψ ∈ oneHotSubspace n) :
    qubitHamiltonianExp (β / 2) (blockXYMixerOp n) ψ = quditEncodingIsometry n
      (Matrix.toEuclideanLin (encodedBlockMixerMatrix n β)
        ((quditEncodingIsometry n).toLinearMap.adjoint ψ)) := by
  have hscale : qubitHamiltonianExp (β / 2) (blockXYMixerOp n) =
      qubitHamiltonianExp β (hoppingXYMixerOp n) := by
    rw [qubitHamiltonianExp_def, qubitHamiltonianExp_def, hoppingXYMixerOp_def, map_smul]
    congr 2; ext x y
    simp only [Matrix.smul_apply, smul_eq_mul, Complex.ofReal_div, Complex.ofReal_ofNat]; ring
  rw [hscale]; exact (qubitHamiltonianExp_hoppingXYMixerOp_oneHotSubspace β hψ).2

end Quditization

/-! ### 4. Spectral decomposition and spectral gap of the block-XY mixer -/

section SpectralGap

/-- Rank-one projector $\Pi_s = |s\rangle\langle s|$ onto `uniformQuditState n`. -/
noncomputable def uniformQuditProjector (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun _ _ ↦ (n : ℂ)⁻¹
lemma uniformQuditProjector_def (n : ℕ) :
    uniformQuditProjector n = Matrix.of fun _ _ ↦ (n : ℂ)⁻¹ := rfl

@[simp] lemma uniformQuditProjector_apply (n : ℕ) (i j : Fin n) :
    uniformQuditProjector n i j = (n : ℂ)⁻¹ := rfl

theorem uniformQuditProjector_mul_self (n : ℕ) :
    uniformQuditProjector n * uniformQuditProjector n = uniformQuditProjector n := by
  by_cases hn : n = 0
  · subst hn; ext i; exact Fin.elim0 i
  · ext i j
    simp only [Matrix.mul_apply, uniformQuditProjector_apply, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn), one_mul]

theorem isHermitian_uniformQuditProjector (n : ℕ) : (uniformQuditProjector n).IsHermitian := by
  ext i j; simp [Matrix.conjTranspose_apply]

theorem toEuclideanLin_uniformQuditProjector {n : ℕ} (_hn : 0 < n)
    (v : EuclideanSpace ℂ (Fin n)) :
    Matrix.toEuclideanLin (uniformQuditProjector n) v =
      ⟪uniformQuditState n, v⟫_ℂ • uniformQuditState n := by
  ext i; rw [toEuclideanLin_ofLp, Matrix.mulVec, dotProduct, PiLp.smul_apply,
    uniformQuditState_apply, PiLp.inner_apply, smul_eq_mul]
  simp only [uniformQuditProjector_apply, uniformQuditState_apply, RCLike.inner_apply]
  rw [← Finset.mul_sum, Finset.sum_mul]
  have hstar : (starRingEnd ℂ) (((Real.sqrt n : ℝ) : ℂ)⁻¹) = ((Real.sqrt n : ℝ) : ℂ)⁻¹ := by simp
  have hsq : ((Real.sqrt n : ℝ) : ℂ) * ((Real.sqrt n : ℝ) : ℂ) = (n : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg n)
  have hinv : ((Real.sqrt n : ℝ) : ℂ)⁻¹ * ((Real.sqrt n : ℝ) : ℂ)⁻¹ = (n : ℂ)⁻¹ := by
    rw [← mul_inv, hsq]
  simp_rw [hstar, mul_assoc, hinv]; rw [← Finset.sum_mul, mul_comm]

/-- Spectral decomposition $A(K_n) = (n - 1)\Pi_s + (-1)(I - \Pi_s)$ for $n \ge 1$. -/
theorem completeGraph_adjMatrix_eq_proj {n : ℕ} (hn : 0 < n) :
    (SimpleGraph.completeGraph (Fin n)).adjMatrix ℂ =
      ((n : ℂ) - 1) • uniformQuditProjector n + (-1 : ℂ) • (1 - uniformQuditProjector n) := by
  have hne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  ext i j
  simp only [SimpleGraph.adjMatrix_apply, SimpleGraph.completeGraph_eq_top, SimpleGraph.top_adj,
    Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
    uniformQuditProjector_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij; simp; field_simp; ring
  · simp [hij]; field_simp; ring

/-- Principal eigenvalue equation $A(K_n)|s\rangle = (n - 1)|s\rangle$ for $n \ge 1$. -/
theorem completeGraph_adjMatrix_uniformQuditState {n : ℕ} (hn : 0 < n) :
    Matrix.toEuclideanLin ((SimpleGraph.completeGraph (Fin n)).adjMatrix ℂ) (uniformQuditState n) =
      ((n : ℂ) - 1) • uniformQuditState n := by
  rw [completeGraph_adjMatrix_eq_proj hn, map_add, map_smul, map_smul, map_sub,
    Matrix.toLpLin_one, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    LinearMap.sub_apply, LinearMap.id_apply, toEuclideanLin_uniformQuditProjector hn]
  have hinner : ⟪uniformQuditState n, uniformQuditState n⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K,
      (isNormalizedState_iff _).mp (isNormalizedState_uniformQuditState hn)]; simp
  rw [hinner, one_smul, sub_self, smul_zero, add_zero]

/-- On $\{v \mid \langle s, v \rangle = 0\}$, $A(K_n)$ acts with eigenvalue $-1$. -/
theorem completeGraph_adjMatrix_of_inner_eq_zero {n : ℕ} (hn : 0 < n)
    {v : EuclideanSpace ℂ (Fin n)} (hv : ⟪uniformQuditState n, v⟫_ℂ = 0) :
    Matrix.toEuclideanLin ((SimpleGraph.completeGraph (Fin n)).adjMatrix ℂ) v = (-1 : ℂ) • v := by
  rw [completeGraph_adjMatrix_eq_proj hn, map_add, map_smul, map_smul, map_sub,
    Matrix.toLpLin_one, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    LinearMap.sub_apply, LinearMap.id_apply, toEuclideanLin_uniformQuditProjector hn, hv,
    zero_smul, smul_zero, zero_add, sub_zero]

/-- For $n \ge 1$, the $(-1)$-eigenspace $\{v \mid \langle s, v \rangle = 0\}$ has dimension
$n - 1$. -/
theorem finrank_orthogonal_uniformQuditState {n : ℕ} (hn : 0 < n) :
    Module.finrank ℂ ((ℂ ∙ uniformQuditState n)ᗮ : Submodule ℂ (EuclideanSpace ℂ (Fin n))) =
      n - 1 := by
  have hadd := Submodule.finrank_add_finrank_orthogonal (ℂ ∙ uniformQuditState n)
  have hne : uniformQuditState n ≠ 0 := fun h0 ↦ by
    have := (isNormalizedState_iff _).mp (isNormalizedState_uniformQuditState hn); simp [h0] at this
  rw [finrank_span_singleton hne, finrank_euclideanSpace_fin] at hadd; omega

/-- Spectral gap of $A(K_n)$ for $n \ge 2$ equals $(n - 1) - (-1) = n$. -/
theorem completeGraph_spectral_gap {n : ℕ} (hn : 2 ≤ n) :
    (∃ u : EuclideanSpace ℂ (Fin n), IsNormalizedState u ∧
      Matrix.toEuclideanLin ((SimpleGraph.completeGraph (Fin n)).adjMatrix ℂ) u =
        ((n : ℂ) - 1) • u) ∧
    (∃ v : EuclideanSpace ℂ (Fin n), IsNormalizedState v ∧ ⟪uniformQuditState n, v⟫_ℂ = 0 ∧
      Matrix.toEuclideanLin ((SimpleGraph.completeGraph (Fin n)).adjMatrix ℂ) v = (-1 : ℂ) • v) ∧
    ((n : ℝ) - 1) - (-1 : ℝ) = (n : ℝ) := by
  have hn0 : 0 < n := by omega
  refine ⟨⟨uniformQuditState n, isNormalizedState_uniformQuditState hn0,
      completeGraph_adjMatrix_uniformQuditState hn0⟩, ?_, by ring⟩
  let f0 : Fin n := ⟨0, by omega⟩; let f1 : Fin n := ⟨1, by omega⟩
  have hf01 : f0 ≠ f1 := by simp [f0, f1]
  let v : EuclideanSpace ℂ (Fin n) := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (quditKet f0 - quditKet f1)
  have hv_norm : IsNormalizedState v := by
    rw [isNormalizedState_iff]
    have hinner : ⟪quditKet f0 - quditKet f1, quditKet f0 - quditKet f1⟫_ℂ = 2 := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right]
      simp [quditKet_def, EuclideanSpace.inner_single_left, hf01, hf01.symm]; norm_num
    have hvn : ‖quditKet f0 - quditKet f1‖ = Real.sqrt 2 :=
      (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 2)).mp
        (by rw [Real.sq_sqrt (by norm_num), norm_sq_eq_re_inner (𝕜 := ℂ), hinner]; norm_num)
    rw [norm_smul, hvn, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num))]
  have hv_orth : ⟪uniformQuditState n, v⟫_ℂ = 0 := by
    simp [v, inner_smul_right, inner_sub_right, quditKet_def, EuclideanSpace.inner_single_right]
  exact ⟨v, hv_norm, hv_orth, completeGraph_adjMatrix_of_inner_eq_zero hn0 hv_orth⟩

/-- Constant spectral gap $\Delta(n^{-1} A(K_n)) = 1$ for $n \ge 2$. -/
theorem rescaled_completeGraph_spectral_gap {n : ℕ} (hn : 2 ≤ n) :
    Matrix.toEuclideanLin ((n : ℂ)⁻¹ • (SimpleGraph.completeGraph (Fin n)).adjMatrix ℂ)
        (uniformQuditState n) = (((n - 1 : ℝ) / n : ℝ) : ℂ) • uniformQuditState n ∧
    (∀ v : EuclideanSpace ℂ (Fin n), ⟪uniformQuditState n, v⟫_ℂ = 0 →
      Matrix.toEuclideanLin ((n : ℂ)⁻¹ • (SimpleGraph.completeGraph (Fin n)).adjMatrix ℂ) v =
        ((-(1 / (n : ℝ)) : ℝ) : ℂ) • v) ∧
    ((n - 1 : ℝ) / n) - (-(1 / (n : ℝ))) = 1 := by
  have hn0 : 0 < n := by omega
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
  refine ⟨?_, fun v hv ↦ ?_, by field_simp; ring⟩
  · rw [map_smul, LinearMap.smul_apply, completeGraph_adjMatrix_uniformQuditState hn0, smul_smul]
    congr 1; push_cast; ring
  · rw [map_smul, LinearMap.smul_apply, completeGraph_adjMatrix_of_inner_eq_zero hn0 hv, smul_smul]
    congr 1; push_cast; ring

/-- Eigenvalue of `blockXYMixerOp n` and `gapNormalizedXYMixerOp n` on `wState n` ($n \ge 1$). -/
theorem blockXYMixerOp_wState {n : ℕ} (hn : 0 < n) :
    blockXYMixerOp n (wState n) = (2 * ((n : ℂ) - 1)) • wState n ∧
    gapNormalizedXYMixerOp n (wState n) = ((2 * (n - 1 : ℝ) / n : ℝ) : ℂ) • wState n := by
  have hw : blockXYMixerOp n (wState n) = (2 * ((n : ℂ) - 1)) • wState n := by
    rw [← quditEncodingIsometry_uniformQuditState, blockXYMixerOp_quditEncodingIsometry,
      completeGraph_adjMatrix_uniformQuditState hn, smul_smul, map_smul]
  refine ⟨hw, ?_⟩
  rw [gapNormalizedXYMixerOp_def, LinearMap.smul_apply, hw, smul_smul]; congr 1; push_cast; ring

/-- For $n \ge 2$, `degNormalizedXYMixerOp n` maps `wState n` to $2 \cdot \mathrm{wState}\,n$, while
$\frac{1}{2(n-1)} H_M^{(b)}$ fixes `wState n`. -/
theorem degNormalizedXYMixerOp_wState {n : ℕ} (hn : 2 ≤ n) :
    degNormalizedXYMixerOp n (wState n) = (2 : ℂ) • wState n ∧
    degNormalizedXYMixerOp n (wState n) ≠ wState n ∧
    ((2 : ℂ)⁻¹ • degNormalizedXYMixerOp n) (wState n) = wState n := by
  have hne : ((n : ℝ) - 1) ≠ 0 := by
    linarith [show (1 : ℝ) < n by exact_mod_cast (by omega : 1 < n)]
  have hdeg : degNormalizedXYMixerOp n (wState n) = (2 : ℂ) • wState n := by
    rw [degNormalizedXYMixerOp_def, LinearMap.smul_apply, (blockXYMixerOp_wState (by omega)).1,
      smul_smul]; congr 1
    rw [show (2 : ℂ) * ((n : ℂ) - 1) = (2 : ℂ) * ((n - 1 : ℝ) : ℂ) by push_cast; ring,
      mul_left_comm, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hne), mul_one]
  refine ⟨hdeg, fun h ↦ ?_, by rw [LinearMap.smul_apply, hdeg, smul_smul]; norm_num⟩
  rw [hdeg] at h; have hnorm := congrArg norm h
  rw [norm_smul, (isNormalizedState_iff _).mp (isNormalizedState_wState (by omega))] at hnorm
  norm_num at hnorm

/-- Eigenvalues on $\{ \psi \in \mathcal{H}_1 \mid \langle W_n, \psi \rangle = 0 \}$ ($n \ge 1$). -/
theorem blockXYMixerOp_of_mem_oneHotSubspace_of_inner_eq_zero {n : ℕ} (hn : 0 < n)
    {ψ : QubitSpace n} (hψ : ψ ∈ oneHotSubspace n) (horth : ⟪wState n, ψ⟫_ℂ = 0) :
    blockXYMixerOp n ψ = (-2 : ℂ) • ψ ∧
    gapNormalizedXYMixerOp n ψ = ((-2 / (n : ℝ) : ℝ) : ℂ) • ψ ∧
    ((2 * (n : ℂ))⁻¹ • blockXYMixerOp n) ψ = ((-(1 / (n : ℝ)) : ℝ) : ℂ) • ψ := by
  set φ := (quditEncodingIsometry n).toLinearMap.adjoint ψ
  have hVφ : quditEncodingIsometry n φ = ψ := by
    simpa [φ, Submodule.starProjection_eq_self_iff.mpr hψ] using
      DFunLike.congr_fun (quditEncodingIsometry_comp_adjoint n) ψ
  have horth_φ : ⟪uniformQuditState n, φ⟫_ℂ = 0 := by
    rw [← (quditEncodingIsometry n).inner_map_map, quditEncodingIsometry_uniformQuditState, hVφ]
    exact horth
  have hraw : blockXYMixerOp n ψ = (-2 : ℂ) • ψ := by
    conv_lhs => rw [← hVφ]
    rw [blockXYMixerOp_quditEncodingIsometry, completeGraph_adjMatrix_of_inner_eq_zero hn horth_φ,
      smul_smul, map_smul, hVφ]; norm_num
  refine ⟨hraw, ?_, ?_⟩
  · rw [gapNormalizedXYMixerOp_def, LinearMap.smul_apply, hraw, smul_smul]; congr 1; push_cast; ring
  · rw [LinearMap.smul_apply, hraw, smul_smul]; congr 1; push_cast; ring

end SpectralGap

/-! ### 5. Angle-averaged XY transition matrix and ergodicity -/

section Ergodicity

/-- Projector formula $e^{-i c \beta A(K_n)} = e^{-i c \beta (n - 1)} \Pi_s + e^{i c \beta}
(I - \Pi_s)$ for $n \ge 1$. -/
theorem encodedBlockMixerMatrix_eq_proj {n : ℕ} (hn : 0 < n) (c β : ℝ) :
    encodedBlockMixerMatrix n (c * β) =
      Complex.exp (-Complex.I * (c * β : ℝ) * ((n : ℂ) - 1)) • uniformQuditProjector n +
        Complex.exp (Complex.I * (c * β : ℝ)) • (1 - uniformQuditProjector n) := by
  rw [encodedBlockMixerMatrix_def, completeGraph_adjMatrix_eq_proj hn]
  have hlin : -Complex.I • ((c * β : ℝ) : ℂ) •
      (((n : ℂ) - 1) • uniformQuditProjector n + (-1 : ℂ) • (1 - uniformQuditProjector n)) =
      (-Complex.I * (c * β : ℝ) * ((n : ℂ) - 1)) • uniformQuditProjector n +
        (Complex.I * (c * β : ℝ)) • (1 - uniformQuditProjector n) := by ext i j; simp; ring
  rw [hlin, matrix_exp_of_idempotent (uniformQuditProjector_mul_self n)]

/-- Explicit matrix entries of `encodedBlockMixerMatrix n (c * β)` for $n \ge 1$. -/
theorem encodedBlockMixerMatrix_apply {n : ℕ} (hn : 0 < n) (c β : ℝ) (j i : Fin n) :
    encodedBlockMixerMatrix n (c * β) j i =
      (n : ℂ)⁻¹ * Complex.exp (-Complex.I * (c * β : ℝ) * ((n : ℂ) - 1)) +
        ((if j = i then 1 else 0) - (n : ℂ)⁻¹) * Complex.exp (Complex.I * (c * β : ℝ)) := by
  rw [encodedBlockMixerMatrix_eq_proj hn]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
    uniformQuditProjector_apply, smul_eq_mul]; ring

/-- Sequential pair gates on $n = 3$ qubits at $\beta = \pi / 4$ differ from
$\exp(-i(\pi / 4) H_M^{(b)})$. -/
theorem sequential_xyPair_exp_fin_three_ne :
    (qubitHamiltonianExp (Real.pi / 4) (xyPairOp (0 : Fin 3) 1) ∘ₗ
      qubitHamiltonianExp (Real.pi / 4) (xyPairOp (0 : Fin 3) 2) ∘ₗ
      qubitHamiltonianExp (Real.pi / 4) (xyPairOp (1 : Fin 3) 2)) ≠
      qubitHamiltonianExp (Real.pi / 4) (blockXYMixerOp 3) := by
  intro heq
  have hlhs : (qubitHamiltonianExp (Real.pi / 4) (xyPairOp (0 : Fin 3) 1) ∘ₗ
      qubitHamiltonianExp (Real.pi / 4) (xyPairOp (0 : Fin 3) 2) ∘ₗ
      qubitHamiltonianExp (Real.pi / 4) (xyPairOp (1 : Fin 3) 2)) (oneHotKet 0) =
      (-Complex.I) • oneHotKet (2 : Fin 3) := by
    rw [LinearMap.comp_apply, LinearMap.comp_apply,
      qubitHamiltonianExp_xyPairOp_oneHotKet_of_ne (i := 1) (j := 2) (k := 0)
        (by decide) (by decide) (by decide),
      qubitHamiltonianExp_xyPairOp_oneHotKet_left (i := 0) (j := 2) (by decide),
      show (2 * (Real.pi / 4) : ℝ) = Real.pi / 2 by ring, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two, Complex.ofReal_zero,
      Complex.ofReal_one, zero_smul, mul_one, zero_sub, neg_smul, map_neg, map_smul,
      qubitHamiltonianExp_xyPairOp_oneHotKet_of_ne (i := 0) (j := 1) (k := 2)
        (by decide) (by decide) (by decide), ← neg_smul]
  have hrhs := qubitHamiltonianExp_blockXYMixerOp_div_two_oneHotSubspace (n := 3) (Real.pi / 2)
    (oneHotKet_mem_oneHotSubspace (0 : Fin 3))
  rw [show (Real.pi / 2 : ℝ) / 2 = Real.pi / 4 by ring, ← heq, hlhs,
    quditEncodingIsometry_adjoint_oneHotKet] at hrhs
  have h1 := congrArg (fun v : QubitSpace 3 ↦ v.ofLp (oneHotBitstring (1 : Fin 3))) hrhs
  have h2 := congrArg (fun v : QubitSpace 3 ↦ v.ofLp (oneHotBitstring (2 : Fin 3))) hrhs
  simp only [quditEncodingIsometry_ofLp_oneHotBitstring, toEuclideanLin_ofLp, Matrix.mulVec,
    dotProduct, quditKet_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, PiLp.smul_apply, oneHotKet_apply, oneHotBitstring_inj, smul_eq_mul] at h1 h2
  have h12 : encodedBlockMixerMatrix 3 (Real.pi / 2) 1 0 =
      encodedBlockMixerMatrix 3 (Real.pi / 2) 2 0 := by
    simpa [one_mul] using
      (encodedBlockMixerMatrix_apply (by decide : 0 < 3) 1 (Real.pi / 2) 1 0).trans
        (encodedBlockMixerMatrix_apply (by decide : 0 < 3) 1 (Real.pi / 2) 2 0).symm
  rw [h12, ← h2] at h1; simp at h1

private lemma norm_sq_encodedBlockMixerMatrix_apply {n : ℕ} (hn : 0 < n) (c β : ℝ)
    (j i : Fin n) :
    ‖encodedBlockMixerMatrix n (c * β) j i‖ ^ 2 =
      ((n : ℝ)⁻¹ ^ 2 + ((if j = i then (1 : ℝ) else 0) - (n : ℝ)⁻¹) ^ 2) +
        2 * (n : ℝ)⁻¹ * ((if j = i then (1 : ℝ) else 0) - (n : ℝ)⁻¹) *
          Real.cos (c * (n : ℝ) * β) := by
  rw [encodedBlockMixerMatrix_apply hn]
  set a : ℝ := (n : ℝ)⁻¹; set b : ℝ := (if j = i then (1 : ℝ) else 0) - (n : ℝ)⁻¹
  set θ₁ : ℝ := -(c * β * ((n : ℝ) - 1))
  have hlhs : (n : ℂ)⁻¹ * Complex.exp (-Complex.I * (c * β : ℝ) * ((n : ℂ) - 1)) +
      ((if j = i then 1 else 0) - (n : ℂ)⁻¹) * Complex.exp (Complex.I * (c * β : ℝ)) =
      Complex.exp ((θ₁ : ℂ) * Complex.I) *
        (((a + b * Real.cos (c * (n : ℝ) * β) : ℝ) : ℂ) +
          ((b * Real.sin (c * (n : ℝ) * β) : ℝ) : ℂ) * Complex.I) := by
    have hexp : Complex.exp (Complex.I * (c * β : ℝ)) = Complex.exp ((θ₁ : ℂ) * Complex.I) *
        (((Real.cos (c * (n : ℝ) * β) : ℝ) : ℂ) +
          ((Real.sin (c * (n : ℝ) * β) : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I, ← Complex.exp_add]
      congr 1; simp [θ₁]; ring
    have hb : ((if j = i then (1 : ℂ) else 0) - (n : ℂ)⁻¹) = (b : ℂ) := by
      by_cases hji : j = i <;> simp [b, hji]
    rw [hb, show (n : ℂ)⁻¹ = (a : ℂ) by simp [a],
      show -Complex.I * (c * β : ℝ) * ((n : ℂ) - 1) = (θ₁ : ℂ) * Complex.I by simp [θ₁]; ring,
      hexp]; push_cast; ring
  rw [hlhs, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_add_mul_I]
  linear_combination (b ^ 2) * Real.cos_sq_add_sin_sq (c * (n : ℝ) * β)

/-- Angle-averaged single-block XY transition matrix over $[0, 2\pi]$. -/
noncomputable def xyTransitionMatrix (n : ℕ) (c : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    (2 * Real.pi)⁻¹ * ∫ β in (0 : ℝ)..(2 * Real.pi), ‖encodedBlockMixerMatrix n (c * β) j i‖ ^ 2
lemma xyTransitionMatrix_def (n : ℕ) (c : ℝ) :
    xyTransitionMatrix n c = Matrix.of fun i j ↦ (2 * Real.pi)⁻¹ *
      ∫ β in (0 : ℝ)..(2 * Real.pi), ‖encodedBlockMixerMatrix n (c * β) j i‖ ^ 2 := rfl

@[simp] lemma xyTransitionMatrix_apply (n : ℕ) (c : ℝ) (i j : Fin n) :
    xyTransitionMatrix n c i j = (2 * Real.pi)⁻¹ *
      ∫ β in (0 : ℝ)..(2 * Real.pi), ‖encodedBlockMixerMatrix n (c * β) j i‖ ^ 2 := rfl

/-- Period-averaged single-block XY transition matrix over $[0, \frac{2\pi}{|c| n}]$. -/
noncomputable def xyPeriodTransitionMatrix (n : ℕ) (c : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    let T := 2 * Real.pi / (|c| * (n : ℝ))
    T⁻¹ * ∫ β in (0 : ℝ)..T, ‖encodedBlockMixerMatrix n (c * β) j i‖ ^ 2
lemma xyPeriodTransitionMatrix_def (n : ℕ) (c : ℝ) :
    xyPeriodTransitionMatrix n c = Matrix.of fun i j ↦
      let T := 2 * Real.pi / (|c| * (n : ℝ))
      T⁻¹ * ∫ β in (0 : ℝ)..T, ‖encodedBlockMixerMatrix n (c * β) j i‖ ^ 2 := rfl

/-- Closed-form doubly stochastic Markov transition matrix with diagonal
$1 - \frac{2}{n} + \frac{2}{n^2}$ and off-diagonal $\frac{2}{n^2}$. -/
noncomputable def xyClosedTransitionMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 - 2 / (n : ℝ) + 2 / (n : ℝ) ^ 2 else 2 / (n : ℝ) ^ 2
lemma xyClosedTransitionMatrix_def (n : ℕ) :
    xyClosedTransitionMatrix n = Matrix.of fun i j ↦
      if i = j then 1 - 2 / (n : ℝ) + 2 / (n : ℝ) ^ 2 else 2 / (n : ℝ) ^ 2 := rfl

@[simp] lemma xyClosedTransitionMatrix_apply_diag {n : ℕ} (i : Fin n) :
    xyClosedTransitionMatrix n i i = 1 - 2 / (n : ℝ) + 2 / (n : ℝ) ^ 2 := by
  simp [xyClosedTransitionMatrix_def]

lemma xyClosedTransitionMatrix_apply_offDiag {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    xyClosedTransitionMatrix n i j = 2 / (n : ℝ) ^ 2 := by simp [xyClosedTransitionMatrix_def, hij]

private lemma const_term_eq_xyClosedTransitionMatrix {n : ℕ} (hn : 0 < n) (i j : Fin n) :
    (n : ℝ)⁻¹ ^ 2 + ((if j = i then (1 : ℝ) else 0) - (n : ℝ)⁻¹) ^ 2 =
      xyClosedTransitionMatrix n i j := by
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  by_cases hij : i = j
  · subst hij; simp; field_simp; ring
  · simp [xyClosedTransitionMatrix_apply_offDiag hij, Ne.symm hij]; field_simp; ring

private lemma intervalIntegral_norm_sq_encodedBlockMixerMatrix {n : ℕ} (hn : 0 < n)
    {c T : ℝ} (hc : c ≠ 0) (hT : T ≠ 0) (i j : Fin n) :
    T⁻¹ * (∫ β in (0 : ℝ)..T, ‖encodedBlockMixerMatrix n (c * β) j i‖ ^ 2) =
      xyClosedTransitionMatrix n i j +
        T⁻¹ * (2 * (n : ℝ)⁻¹ * ((if j = i then (1 : ℝ) else 0) - (n : ℝ)⁻¹)) *
          (Real.sin (c * (n : ℝ) * T) / (c * (n : ℝ))) := by
  have hω : c * (n : ℝ) ≠ 0 := mul_ne_zero hc (Nat.cast_ne_zero.mpr hn.ne')
  simp_rw [norm_sq_encodedBlockMixerMatrix_apply hn]
  have hint_cos : IntervalIntegrable
      (fun β : ℝ ↦ 2 * (n : ℝ)⁻¹ * ((if j = i then (1 : ℝ) else 0) - (n : ℝ)⁻¹) *
        Real.cos (c * (n : ℝ) * β)) MeasureTheory.volume 0 T :=
    ((Real.continuous_cos.comp
      (continuous_const.mul continuous_id')).const_mul _).intervalIntegrable 0 T
  rw [intervalIntegral.integral_add intervalIntegrable_const hint_cos,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, intervalIntegral.integral_const_mul]
  have hcos_int : (∫ β in (0 : ℝ)..T, Real.cos (c * (n : ℝ) * β)) =
      Real.sin (c * (n : ℝ) * T) / (c * (n : ℝ)) := by
    have hcomp := intervalIntegral.mul_integral_comp_mul_left (a := (0 : ℝ)) (b := T)
      (f := Real.cos) (c := c * (n : ℝ))
    rw [mul_zero, integral_cos, Real.sin_zero, sub_zero] at hcomp
    exact eq_div_of_mul_eq hω (by linear_combination hcomp)
  rw [hcos_int, const_term_eq_xyClosedTransitionMatrix hn i j, mul_add, ← mul_assoc,
    inv_mul_cancel₀ hT, one_mul]; ring

/-- Whenever $2 c n = m \in \mathbb{Z} \setminus \{0\}$, `xyTransitionMatrix n c =
xyClosedTransitionMatrix n`. -/
theorem xyTransitionMatrix_eq_closed_of_two_mul_int {n : ℕ} (hn : 0 < n) {c : ℝ}
    (hm : ∃ m : ℤ, m ≠ 0 ∧ 2 * c * (n : ℝ) = m) :
    xyTransitionMatrix n c = xyClosedTransitionMatrix n := by
  obtain ⟨m, hm0, hmc⟩ := hm
  have hc : c ≠ 0 := fun h0 ↦
    hm0 (Int.cast_eq_zero.mp (by rw [h0, mul_zero, zero_mul] at hmc; exact hmc.symm))
  ext i j; rw [xyTransitionMatrix_apply, intervalIntegral_norm_sq_encodedBlockMixerMatrix hn hc
      (mul_ne_zero two_ne_zero Real.pi_ne_zero),
    show c * (n : ℝ) * (2 * Real.pi) = (m : ℝ) * Real.pi by linear_combination Real.pi * hmc,
    Real.sin_int_mul_pi, zero_div, mul_zero, add_zero]

/-- Unrescaled ($c = 1$) `[0, 2π]`-averaged XY transition matrix closed form ($n \ge 1$). -/
theorem xyTransitionMatrix_one_eq_closed {n : ℕ} (hn : 0 < n) :
    xyTransitionMatrix n 1 = xyClosedTransitionMatrix n :=
  xyTransitionMatrix_eq_closed_of_two_mul_int hn ⟨2 * (n : ℤ), by omega, by push_cast; ring⟩

/-- Gap-rescaled ($c = 1 / n$) `[0, 2π]`-averaged XY transition matrix closed form ($n \ge 1$). -/
theorem xyTransitionMatrix_inv_nat_eq_closed {n : ℕ} (hn : 0 < n) :
    xyTransitionMatrix n (n : ℝ)⁻¹ = xyClosedTransitionMatrix n := by
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  exact xyTransitionMatrix_eq_closed_of_two_mul_int hn ⟨2, by decide, by push_cast; field_simp⟩

/-- For every $c \ne 0$ and $n \ge 1$, `xyPeriodTransitionMatrix n c = xyClosedTransitionMatrix n`.
-/
theorem xyPeriodTransitionMatrix_eq_closed {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : c ≠ 0) :
    xyPeriodTransitionMatrix n c = xyClosedTransitionMatrix n := by
  ext i j; simp only [xyPeriodTransitionMatrix_def, Matrix.of_apply]
  set T := 2 * Real.pi / (|c| * (n : ℝ))
  have hT_ne : T ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
    (mul_ne_zero (abs_ne_zero.mpr hc) (Nat.cast_ne_zero.mpr hn.ne'))
  rw [intervalIntegral_norm_sq_encodedBlockMixerMatrix hn hc hT_ne]
  have hsin : Real.sin (c * (n : ℝ) * T) = 0 := by
    rcases lt_or_gt_of_ne hc with hneg | hpos
    · rw [show c * (n : ℝ) * T = ((-2 : ℤ) : ℝ) * Real.pi by
        simp only [T, abs_of_neg hneg]; push_cast; field_simp, Real.sin_int_mul_pi]
    · rw [show c * (n : ℝ) * T = ((2 : ℤ) : ℝ) * Real.pi by
        simp only [T, abs_of_pos hpos]; push_cast; field_simp, Real.sin_int_mul_pi]
  rw [hsin, zero_div, mul_zero, add_zero]

/-- Counterexample on $n = 2, c = 1 / 3$: fixed-$[0, 2\pi]$ average differs from $2 / 2^2$. -/
theorem xyTransitionMatrix_two_one_third_ne :
    xyTransitionMatrix 2 (1 / 3) 0 1 ≠ 2 / (2 : ℝ) ^ 2 := by
  rw [xyTransitionMatrix_apply,
    intervalIntegral_norm_sq_encodedBlockMixerMatrix (by decide) (by norm_num)
      (mul_ne_zero two_ne_zero Real.pi_ne_zero),
    xyClosedTransitionMatrix_apply_offDiag (by decide : (0 : Fin 2) ≠ 1)]
  intro heq
  have hzero : (2 * Real.pi)⁻¹ * (2 * (2 : ℝ)⁻¹ * ((if (1 : Fin 2) = 0 then (1 : ℝ) else 0) -
      (2 : ℝ)⁻¹)) * (Real.sin (1 / 3 * (2 : ℝ) * (2 * Real.pi)) / (1 / 3 * (2 : ℝ))) = 0 := by
    linarith
  rw [show (if (1 : Fin 2) = 0 then (1 : ℝ) else 0) = 0 by simp,
    show (1 / 3 * (2 : ℝ) * (2 * Real.pi)) = Real.pi / 3 + Real.pi by ring,
    Real.sin_add_pi, Real.sin_pi_div_three] at hzero
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsqrt : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hprod : (3 * Real.sqrt 3) / (16 * Real.pi) = 0 := by field_simp at hzero ⊢; linarith
  exact div_ne_zero (mul_ne_zero (by norm_num) hsqrt) (mul_ne_zero (by norm_num) hpi) hprod

/-- **(1) Strict positivity (primitivity / ergodicity)** for $n \ge 1$. -/
theorem xyClosedTransitionMatrix_pos {n : ℕ} (hn : 0 < n) (i j : Fin n) :
    0 < xyClosedTransitionMatrix n i j := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  by_cases hij : i = j
  · subst hij; rw [xyClosedTransitionMatrix_apply_diag,
      show 1 - 2 / (n : ℝ) + 2 / (n : ℝ) ^ 2 = (1 - 1 / (n : ℝ)) ^ 2 + 1 / (n : ℝ) ^ 2 by ring]
    positivity
  · rw [xyClosedTransitionMatrix_apply_offDiag hij]; positivity

/-- **(2a) Double stochasticity** of `xyClosedTransitionMatrix n` for $n \ge 1$. -/
theorem xyClosedTransitionMatrix_mem_doublyStochastic {n : ℕ} (hn : 0 < n) :
    xyClosedTransitionMatrix n ∈ doublyStochastic ℝ (Fin n) := by
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hrow : ∀ i : Fin n, ∑ j : Fin n, xyClosedTransitionMatrix n i j = 1 := fun i ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), xyClosedTransitionMatrix_apply_diag,
      Finset.sum_congr rfl (fun j hj ↦
        xyClosedTransitionMatrix_apply_offDiag (Finset.mem_erase.mp hj).1.symm),
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hn, Nat.cast_one]
    field_simp; ring
  have hsymm : ∀ i j : Fin n, xyClosedTransitionMatrix n i j = xyClosedTransitionMatrix n j i := by
    intro i j; rw [xyClosedTransitionMatrix_def, Matrix.of_apply, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij; rfl
    · simp [hij, Ne.symm hij]
  rw [mem_doublyStochastic_iff_sum]
  exact ⟨fun i j ↦ (xyClosedTransitionMatrix_pos hn i j).le, hrow, fun j ↦ by
    simp_rw [hsymm _ j]; exact hrow j⟩

private lemma xyClosedTransitionMatrix_eq_proj_real {n : ℕ} (hn : 0 < n) :
    xyClosedTransitionMatrix n = (1 : ℝ) • Matrix.of (fun _ _ : Fin n ↦ (n : ℝ)⁻¹) +
      (1 - 2 / (n : ℝ)) • (1 - Matrix.of (fun _ _ : Fin n ↦ (n : ℝ)⁻¹)) := by
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  ext i j; by_cases hij : i = j
  · subst hij
    simp only [xyClosedTransitionMatrix_apply_diag, Matrix.add_apply, Matrix.smul_apply,
      Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply, ↓reduceIte, smul_eq_mul]
    field_simp; ring
  · simp only [xyClosedTransitionMatrix_apply_offDiag hij, Matrix.add_apply, Matrix.smul_apply,
      Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply, hij, ↓reduceIte, smul_eq_mul]
    field_simp; ring

/-- **(2b) Unique stationary distribution** $\pi^\star_i = 1 / n$ among vectors summing to $1$. -/
theorem xyClosedTransitionMatrix_mulVec_eq_self_iff {n : ℕ} (hn : 0 < n) {π : Fin n → ℝ}
    (hsum : ∑ i : Fin n, π i = 1) :
    xyClosedTransitionMatrix n *ᵥ π = π ↔ π = fun _ : Fin n ↦ (n : ℝ)⁻¹ := by
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hmul : ∀ i : Fin n, (xyClosedTransitionMatrix n *ᵥ π) i =
      (n : ℝ)⁻¹ + (1 - 2 / (n : ℝ)) * (π i - (n : ℝ)⁻¹) := fun i ↦ by
    rw [xyClosedTransitionMatrix_eq_proj_real hn, one_smul, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.sub_mulVec, Matrix.one_mulVec]
    change (Matrix.of (fun _ _ : Fin n ↦ (n : ℝ)⁻¹) *ᵥ π) i +
        (1 - 2 / (n : ℝ)) * (π i - (Matrix.of (fun _ _ : Fin n ↦ (n : ℝ)⁻¹) *ᵥ π) i) = _
    have hJ : (Matrix.of (fun _ _ : Fin n ↦ (n : ℝ)⁻¹) *ᵥ π) i = (n : ℝ)⁻¹ := by
      simp [Matrix.mulVec, dotProduct, ← Finset.mul_sum, hsum]
    rw [hJ]
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ funext fun i ↦ ?_⟩
  · have hi := (hmul i).symm.trans (congrFun h i)
    exact mul_left_cancel₀ (div_ne_zero two_ne_zero hne) (by linear_combination -hi)
  · subst h; rw [hmul i]; ring

/-- **(3a) Exact $t$-step Markov transition power formula** for $n \ge 1$. -/
theorem xyClosedTransitionMatrix_pow_apply {n : ℕ} (hn : 0 < n) (t : ℕ) (i j : Fin n) :
    (xyClosedTransitionMatrix n ^ t) i j =
      (n : ℝ)⁻¹ + (1 - 2 / (n : ℝ)) ^ t * ((if i = j then 1 else 0) - (n : ℝ)⁻¹) := by
  set J : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ _ ↦ (n : ℝ)⁻¹
  have hJ : J * J = J := by
    ext a b; simp only [J, Matrix.mul_apply, Matrix.of_apply, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_mul]
  rw [xyClosedTransitionMatrix_eq_proj_real hn, matrix_idempotent_pow hJ]
  simp only [J, one_pow, one_smul, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.one_apply, Matrix.of_apply, smul_eq_mul]

/-- **(3b) Asymptotic convergence to the uniform stationary matrix** as $t \to \infty$. -/
theorem tendsto_xyClosedTransitionMatrix_pow_apply {n : ℕ} (hn : 0 < n) (i j : Fin n) :
    Filter.Tendsto (fun t : ℕ ↦ (xyClosedTransitionMatrix n ^ t) i j)
      Filter.atTop (nhds (n : ℝ)⁻¹) := by
  simp_rw [xyClosedTransitionMatrix_pow_apply hn]
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with rfl | hn2
  · simp [Subsingleton.elim i j]
  · have h2n : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
    have hnonneg : 0 ≤ 1 - 2 / (n : ℝ) := by
      linarith [(div_le_one (by positivity : (0 : ℝ) < n)).mpr h2n]
    have hlt : 1 - 2 / (n : ℝ) < 1 := by linarith [show 0 < 2 / (n : ℝ) by positivity]
    have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one hnonneg hlt).mul_const
      ((if i = j then (1 : ℝ) else 0) - (n : ℝ)⁻¹)
    rw [zero_mul] at hpow; simpa using tendsto_const_nhds.add hpow

end Ergodicity

end Papers.arxiv_2511_14296
