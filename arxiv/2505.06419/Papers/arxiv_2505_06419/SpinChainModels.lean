module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xun Tang, Yuehaw Khoo, and Lexing Ying, "Initialization and training of matrix product state
probabilistic models", arXiv:2505.06419 (v1), https://arxiv.org/abs/2505.06419.
Original paper copyright (c) 2025 Xun Tang, Yuehaw Khoo, and Lexing Ying, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2505_06419.QuantumTomography

import PaperLib.LinearAlgebra.QuantumInformation.Basic
import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Periodic 1D Transverse-Field Ising and Antiferromagnetic Heisenberg Spin Chain Models

This module formalizes the periodic one-dimensional transverse-field Ising model (TFIM) and
antiferromagnetic Heisenberg spin chain Hamiltonians used in the MPS quantum state tomography
analysis of Xun Tang, Yuehaw Khoo, and Lexing Ying, *Initialization and training of matrix product
state probabilistic models* (`arXiv:2505.06419v1`).

## Main declarations

- `nextSite`, `periodicTFIMHamiltonian`, `periodicHeisenbergHamiltonian`: cyclic nearest-neighbor
  index and the periodic 1D TFIM and antiferromagnetic Heisenberg Hamiltonians on `QubitSpace n`.
- `isSymmetric_periodicTFIMHamiltonian`, `isSymmetric_periodicHeisenbergHamiltonian`,
  `exists_groundState_qubitSpace`, `exists_groundState_periodicTFIMHamiltonian`,
  `exists_groundState_periodicHeisenbergHamiltonian`: Hermiticity and ground-state attainment on
  the compact unit sphere of `QubitSpace n`.
- `criticalTFIM3MPS`, `criticalTFIM3GroundState`,
  `expectationValue_periodicTFIMHamiltonian_three_eq_neg_four_iff`,
  `exists_expectationValue_periodicHeisenbergHamiltonian_three_lt_ket`: exact
  bond-rank-`(1, 3, 3, 1)` MPS ground state for critical 3-site periodic TFIM (`J = h = 1`),
  unique non-degeneracy up to global phase, and strict negative energy witness for 3-site
  periodic Heisenberg.

## Source correspondence

Anchored to `main.tex` (`arXiv:2505.06419v1`):
- Section `\label{sec: experiment setting TFIM}` and `\label{eqn: TFIM}` (lines 299–309):
  `nextSite`, `periodicTFIMHamiltonian`, `isSymmetric_periodicTFIMHamiltonian`,
  `exists_groundState_periodicTFIMHamiltonian`, `criticalTFIM3MPS`, `criticalTFIM3GroundState`,
  `expectationValue_periodicTFIMHamiltonian_three_eq_neg_four_iff`.
- Section `\label{sec: NGD numerics}` and `\label{eqn: heisenberg}` (lines 402–408):
  `periodicHeisenbergHamiltonian`, `isSymmetric_periodicHeisenbergHamiltonian`,
  `exists_groundState_periodicHeisenbergHamiltonian`,
  `exists_expectationValue_periodicHeisenbergHamiltonian_three_lt_ket`.
-/

@[expose] public section

namespace Papers.arxiv_2505_06419

open scoped BigOperators InnerProductSpace
open QuantumInformation

/-! ### Periodic 1D TFIM and antiferromagnetic Heisenberg spin chain Hamiltonians -/

section SpinChainHamiltonians

/-- Cyclic nearest-neighbor site $(i + 1) \bmod n$ on an $n$-site periodic chain. -/
def nextSite {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.1 + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

lemma nextSite_def {n : ℕ} (i : Fin n) :
    nextSite i = ⟨(i.1 + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ := rfl

@[simp, grind =] lemma val_nextSite {n : ℕ} (i : Fin n) : (nextSite i).1 = (i.1 + 1) % n := rfl

/-- For chain length $n \ge 2$, the cyclic neighbor `nextSite i` is distinct from `i`. -/
theorem nextSite_ne_self {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : nextSite i ≠ i := by
  intro h; have hv := congr_arg Fin.val h; simp only [val_nextSite] at hv
  by_cases hlt : i.1 + 1 < n
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · rw [show i.1 + 1 = n by omega, Nat.mod_self] at hv; omega

/-- The periodic 1D transverse-field Ising model (TFIM) Hamiltonian
$H_{\mathrm{TFIM}}(n, J, h) = -J \sum_{i=0}^{n-1} Z_i Z_{(i+1)\bmod n} - h \sum_{i=0}^{n-1} X_i$. -/
def periodicTFIMHamiltonian (n : ℕ) (J h : ℝ) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  -(J : ℂ) • ∑ i : Fin n, (pauliZOp i).comp (pauliZOp (nextSite i)) -
    (h : ℂ) • ∑ i : Fin n, pauliXOp i

lemma periodicTFIMHamiltonian_def (n : ℕ) (J h : ℝ) :
    periodicTFIMHamiltonian n J h =
      -(J : ℂ) • ∑ i : Fin n, (pauliZOp i).comp (pauliZOp (nextSite i)) -
        (h : ℂ) • ∑ i : Fin n, pauliXOp i := rfl

/-- The periodic 1D antiferromagnetic Heisenberg Hamiltonian
$H_{\mathrm{Heis}}(n) = \sum_{i=0}^{n-1} \bigl(X_i X_{(i+1)\bmod n} + Y_i Y_{(i+1)\bmod n} +
Z_i Z_{(i+1)\bmod n}\bigr)$. -/
noncomputable def periodicHeisenbergHamiltonian (n : ℕ) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  ∑ i : Fin n, ((pauliXOp i).comp (pauliXOp (nextSite i)) +
    (pauliYOp i).comp (pauliYOp (nextSite i)) + (pauliZOp i).comp (pauliZOp (nextSite i)))

lemma periodicHeisenbergHamiltonian_def (n : ℕ) :
    periodicHeisenbergHamiltonian n =
      ∑ i : Fin n, ((pauliXOp i).comp (pauliXOp (nextSite i)) +
        (pauliYOp i).comp (pauliYOp (nextSite i)) +
        (pauliZOp i).comp (pauliZOp (nextSite i))) := rfl

private lemma isSymmetric_comp_of_commutatorOp_eq_zero {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℂ H] {A B : H →ₗ[ℂ] H} (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (hcomm : commutatorOp A B = 0) : (A.comp B).IsSymmetric := by
  intro ψ φ
  calc ⟪(A.comp B) ψ, φ⟫_ℂ = ⟪B ψ, A φ⟫_ℂ := hA (B ψ) φ
    _ = ⟪ψ, (B.comp A) φ⟫_ℂ := hB ψ (A φ)
    _ = ⟪ψ, (A.comp B) φ⟫_ℂ := by rw [sub_eq_zero.mp hcomm]

private lemma isSymmetric_finset_sum {H ι : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℂ H] (s : Finset ι) (T : ι → H →ₗ[ℂ] H)
    (hT : ∀ i ∈ s, (T i).IsSymmetric) : (∑ i ∈ s, T i).IsSymmetric := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact LinearMap.IsSymmetric.zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hT a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hT i (Finset.mem_insert_of_mem hi))

private lemma isSymmetric_ofReal_smul {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℂ H] (c : ℝ) {A : H →ₗ[ℂ] H} (hA : A.IsSymmetric) :
    ((c : ℂ) • A).IsSymmetric := fun ψ φ ↦ by
  rw [LinearMap.smul_apply, LinearMap.smul_apply, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, hA ψ φ]

/-- The periodic 1D TFIM Hamiltonian `periodicTFIMHamiltonian n J h` is symmetric (Hermitian) on
`QubitSpace n` for all $n \in \mathbb{N}$ and $J, h \in \mathbb{R}$. -/
theorem isSymmetric_periodicTFIMHamiltonian (n : ℕ) (J h : ℝ) :
    (periodicTFIMHamiltonian n J h).IsSymmetric := by
  rw [show periodicTFIMHamiltonian n J h =
      ((-J : ℝ) : ℂ) • (∑ i : Fin n, (pauliZOp i).comp (pauliZOp (nextSite i))) -
        (h : ℂ) • ∑ i : Fin n, pauliXOp i by
    rw [periodicTFIMHamiltonian_def, Complex.ofReal_neg, neg_smul]]
  exact (isSymmetric_ofReal_smul (-J) (isSymmetric_finset_sum Finset.univ _ fun i _ ↦
    isSymmetric_comp_of_commutatorOp_eq_zero (isSymmetric_pauliZOp i)
      (isSymmetric_pauliZOp (nextSite i)) (commutatorOp_pauliZOp i (nextSite i)))).sub
    (isSymmetric_ofReal_smul h (isSymmetric_finset_sum Finset.univ _ fun i _ ↦
      isSymmetric_pauliXOp i))

/-- The periodic 1D antiferromagnetic Heisenberg Hamiltonian `periodicHeisenbergHamiltonian n` is
symmetric (Hermitian) on `QubitSpace n` for all $n \in \mathbb{N}$. -/
theorem isSymmetric_periodicHeisenbergHamiltonian (n : ℕ) :
    (periodicHeisenbergHamiltonian n).IsSymmetric := by
  rw [periodicHeisenbergHamiltonian_def]
  exact isSymmetric_finset_sum Finset.univ _ fun i _ ↦
    ((isSymmetric_comp_of_commutatorOp_eq_zero (isSymmetric_pauliXOp i)
        (isSymmetric_pauliXOp (nextSite i)) (commutatorOp_pauliXOp i (nextSite i))).add
      (isSymmetric_comp_of_commutatorOp_eq_zero (isSymmetric_pauliYOp i)
        (isSymmetric_pauliYOp (nextSite i)) (commutatorOp_pauliYOp i (nextSite i)))).add
      (isSymmetric_comp_of_commutatorOp_eq_zero (isSymmetric_pauliZOp i)
        (isSymmetric_pauliZOp (nextSite i)) (commutatorOp_pauliZOp i (nextSite i)))

/-- Every $\mathbb{C}$-linear operator on `QubitSpace n` attains its minimum real expectation value
over the compact unit sphere of normalized states. -/
theorem exists_groundState_qubitSpace {n : ℕ} (H : QubitSpace n →ₗ[ℂ] QubitSpace n) :
    ∃ φ : QubitSpace n, IsNormalizedState φ ∧
      ∀ ψ : QubitSpace n, IsNormalizedState ψ → expectationValue H φ ≤ expectationValue H ψ := by
  have hcomp : IsCompact (Metric.sphere (0 : QubitSpace n) 1) := isCompact_sphere 0 1
  have hne : (Metric.sphere (0 : QubitSpace n) 1).Nonempty :=
    ⟨ket (fun _ : Fin n ↦ false), (isNormalizedState_iff_mem_sphere _).mp (isNormalizedState_ket _)⟩
  have hcont : Continuous (expectationValue H) :=
    Complex.continuous_re.comp (continuous_id.inner (LinearMap.continuous_of_finiteDimensional H))
  obtain ⟨φ, hφ_mem, hφ_min⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
  exact ⟨φ, (isNormalizedState_iff_mem_sphere φ).mpr hφ_mem,
    fun ψ hψ ↦ hφ_min ((isNormalizedState_iff_mem_sphere ψ).mp hψ)⟩

/-- Existence of a normalized ground state minimizing `expectationValue` for
`periodicTFIMHamiltonian n J h`. -/
theorem exists_groundState_periodicTFIMHamiltonian (n : ℕ) (J h : ℝ) :
    ∃ φ : QubitSpace n, IsNormalizedState φ ∧
      ∀ ψ : QubitSpace n, IsNormalizedState ψ →
        expectationValue (periodicTFIMHamiltonian n J h) φ ≤
          expectationValue (periodicTFIMHamiltonian n J h) ψ :=
  exists_groundState_qubitSpace (periodicTFIMHamiltonian n J h)

/-- Existence of a normalized ground state minimizing `expectationValue` for
`periodicHeisenbergHamiltonian n`. -/
theorem exists_groundState_periodicHeisenbergHamiltonian (n : ℕ) :
    ∃ φ : QubitSpace n, IsNormalizedState φ ∧
      ∀ ψ : QubitSpace n, IsNormalizedState ψ →
        expectationValue (periodicHeisenbergHamiltonian n) φ ≤
          expectationValue (periodicHeisenbergHamiltonian n) ψ :=
  exists_groundState_qubitSpace (periodicHeisenbergHamiltonian n)

/-! #### Critical-point (`J = 1, h = 1`, `n = 3`) non-commuting TFIM & exact MPS ground state -/

private lemma sum_fin3_bool {M : Type*} [AddCommMonoid M] (f : (Fin 3 → Bool) → M) :
    (∑ b : Fin 3 → Bool, f b) =
      f ![false, false, false] + f ![false, false, true] +
      f ![false, true, false] + f ![false, true, true] +
      f ![true, false, false] + f ![true, false, true] +
      f ![true, true, false] + f ![true, true, true] := by
  have h : (∑ b : Fin 3 → Bool, f b) = ∑ p : Bool × Bool × Bool, f ![p.1, p.2.1, p.2.2] := by
    refine Fintype.sum_equiv
      { toFun := fun b ↦ (b 0, b 1, b 2)
        invFun := fun p ↦ ![p.1, p.2.1, p.2.2]
        left_inv := fun b ↦ by funext i; fin_cases i <;> rfl
        right_inv := fun ⟨_, _, _⟩ ↦ rfl } f (fun p ↦ f ![p.1, p.2.1, p.2.2]) fun b ↦ ?_
    congr 1; funext i; fin_cases i <;> rfl
  rw [h, Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]; simp only [Fintype.sum_bool]; abel

private lemma fin3_bool_eq_iff (x y : Fin 3 → Bool) :
    x = y ↔ x 0 = y 0 ∧ x 1 = y 1 ∧ x 2 = y 2 :=
  ⟨fun h ↦ ⟨congr_fun h 0, congr_fun h 1, congr_fun h 2⟩,
   fun ⟨h0, h1, h2⟩ ↦ by funext k; fin_cases k <;> assumption⟩

private lemma bitFlip_fin3 (i : Fin 3) (b : Fin 3 → Bool) :
    bitFlip i b = ![if i = 0 then !b 0 else b 0,
      if i = 1 then !b 1 else b 1, if i = 2 then !b 2 else b 2] := by
  funext k; fin_cases i <;> fin_cases k <;> rfl

/-- Non-commutativity of the cyclic Ising $ZZ$ interaction and transverse-field $X$ sum on
`QubitSpace 3`. -/
theorem commutatorOp_periodicTFIM_terms_three_ne_zero :
    commutatorOp (∑ i : Fin 3, (pauliZOp i).comp (pauliZOp (nextSite i)))
      (∑ i : Fin 3, pauliXOp i) ≠ 0 := by
  intro hcomm
  have hval := congr_arg (fun T : QubitSpace 3 →ₗ[ℂ] QubitSpace 3 ↦
    (T (ket (fun _ : Fin 3 ↦ false))).ofLp ![true, false, false]) hcomm
  have h01 : nextSite (0 : Fin 3) = 1 := rfl
  have h12 : nextSite (1 : Fin 3) = 2 := rfl
  have h20 : nextSite (2 : Fin 3) = 0 := rfl
  simp [Fin.sum_univ_three, h01, h12, h20, bitFlip_fin3, fin3_bool_eq_iff] at hval
  norm_num at hval

/-- Every computational-basis ket $|x\rangle \in \mathrm{QubitSpace}(3)$ has critical TFIM
($J = h = 1$) energy at least $-3$, with $|000\rangle$ attaining $-3$. -/
theorem neg_three_le_expectationValue_periodicTFIMHamiltonian_three_ket (x : Fin 3 → Bool) :
    -3 ≤ expectationValue (periodicTFIMHamiltonian 3 1 1) (ket x) := by
  have hZZ : ∑ i : Fin 3, (pauliZOp i).comp (pauliZOp (nextSite i)) =
      diagBasisOp (fun y : Fin 3 → Bool ↦
        ∑ i : Fin 3, bitSpin (y i) * bitSpin (y (nextSite i))) := by
    rw [← sum_diagBasisOp]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [pauliZOp_eq_diagBasisOp, pauliZOp_eq_diagBasisOp, diagBasisOp_comp]; rfl
  rw [show periodicTFIMHamiltonian 3 1 1 =
      -(∑ i : Fin 3, (pauliZOp i).comp (pauliZOp (nextSite i))) - ∑ i : Fin 3, pauliXOp i by
      rw [periodicTFIMHamiltonian_def]; simp,
    expectationValue_sub, expectationValue_neg, hZZ, expectationValue_diagBasisOp_ket]
  have hX0 : expectationValue (∑ i : Fin 3, pauliXOp i) (ket x) = 0 := by
    rw [← qaoaMixerHamiltonian_def, expectationValue_apply, qaoaMixerHamiltonian_apply, inner_sum]
    simp
  have h01 : nextSite (0 : Fin 3) = 1 := rfl
  have h12 : nextSite (1 : Fin 3) = 2 := rfl
  have h20 : nextSite (2 : Fin 3) = 0 := rfl
  rw [hX0, sub_zero, Fin.sum_univ_three, h01, h12, h20]
  cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;> norm_num [h0, h1, h2]

/-- Explicit bond-rank-$(1, 3, 3, 1)$ MPS representation of the critical 3-site periodic TFIM
ground state $2|000\rangle + 2|111\rangle + \sum_b |b\rangle$. -/
def criticalTFIM3MPS :
    TensorTrain.TTDecomposition 3 (fun _ ↦ 2)
      (TensorTrain.sumRank (TensorTrain.sumRank (fun _ ↦ 1) (fun _ ↦ 1)) (fun _ ↦ 1)) ℂ :=
  (((TensorTrain.TTDecomposition.ofOuterProd (fun _ : Fin 3 ↦ ![1, 0])).smul 2).add
      ((TensorTrain.TTDecomposition.ofOuterProd (fun _ : Fin 3 ↦ ![0, 1])).smul 2)
      rfl rfl rfl rfl).add
    (TensorTrain.TTDecomposition.ofOuterProd (fun _ : Fin 3 ↦ ![1, 1]))
    (TensorTrain.sumRank_zero _ _) (TensorTrain.sumRank_last _ _) rfl rfl

/-- Normalized critical 3-site periodic TFIM ground state `mpsQuantumState criticalTFIM3MPS`. -/
noncomputable def criticalTFIM3GroundState : QubitSpace 3 := mpsQuantumState criticalTFIM3MPS

private lemma eval_criticalTFIM3MPS (b : Fin 3 → Bool) :
    criticalTFIM3MPS.eval (boolToBit ∘ b) = if b 0 = b 1 ∧ b 1 = b 2 then 3 else 1 := by
  have heval : criticalTFIM3MPS.eval =
      (2 : ℂ) • Matrix.outerProd (fun _ : Fin 3 ↦ (![1, 0] : Fin 2 → ℂ)) +
        (2 : ℂ) • Matrix.outerProd (fun _ : Fin 3 ↦ (![0, 1] : Fin 2 → ℂ)) +
        Matrix.outerProd (fun _ : Fin 3 ↦ (![1, 1] : Fin 2 → ℂ)) := by
    unfold criticalTFIM3MPS
    rw [TensorTrain.TTDecomposition.eval_add _ _ _ _ _ _ (by omega),
      TensorTrain.TTDecomposition.eval_add _ _ _ _ _ _ (by omega),
      TensorTrain.TTDecomposition.eval_smul _ _ (by omega),
      TensorTrain.TTDecomposition.eval_smul _ _ (by omega),
      TensorTrain.TTDecomposition.eval_ofOuterProd,
      TensorTrain.TTDecomposition.eval_ofOuterProd,
      TensorTrain.TTDecomposition.eval_ofOuterProd]
  rw [congr_fun heval (boolToBit ∘ b)]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.outerProd_apply, Fin.prod_univ_three,
    Function.comp_apply]
  rcases Bool.dichotomy (b 0) with h0 | h0 <;> rcases Bool.dichotomy (b 1) with h1 | h1 <;>
    rcases Bool.dichotomy (b 2) with h2 | h2
  all_goals rw [h0, h1, h2]; norm_num

/-- Squared norm $Z_\theta = 24$ of `criticalTFIM3MPS`. -/
theorem mpsStateNormSq_criticalTFIM3MPS : mpsStateNormSq criticalTFIM3MPS = 24 := by
  rw [mpsStateNormSq_eq_sum, sum_fin3_bool]; simp [eval_criticalTFIM3MPS]; norm_num

/-- `criticalTFIM3GroundState` is a normalized state in `QubitSpace 3`. -/
theorem isNormalizedState_criticalTFIM3GroundState :
    IsNormalizedState criticalTFIM3GroundState := by
  refine isNormalizedState_mpsQuantumState ?_
  rw [← mpsStateNormSq_pos_iff, mpsStateNormSq_criticalTFIM3MPS]; norm_num

private lemma periodicTFIM3_apply (ψ : QubitSpace 3) (b : Fin 3 → Bool) :
    (periodicTFIMHamiltonian 3 1 1 ψ).ofLp b =
      -((bitSpin (b 0) * bitSpin (b 1) + bitSpin (b 1) * bitSpin (b 2) +
          bitSpin (b 2) * bitSpin (b 0) : ℝ) : ℂ) * ψ.ofLp b -
        (ψ.ofLp (bitFlip 0 b) + ψ.ofLp (bitFlip 1 b) + ψ.ofLp (bitFlip 2 b)) := by
  have h01 : nextSite (0 : Fin 3) = 1 := rfl
  have h12 : nextSite (1 : Fin 3) = 2 := rfl
  have h20 : nextSite (2 : Fin 3) = 0 := rfl
  simp [periodicTFIMHamiltonian_def, Fin.sum_univ_three, h01, h12, h20]; ring

/-- `criticalTFIM3GroundState` is an exact eigenstate of `periodicTFIMHamiltonian 3 1 1` with
eigenvalue $-4$. -/
theorem periodicTFIMHamiltonian_three_criticalTFIM3GroundState :
    periodicTFIMHamiltonian 3 1 1 criticalTFIM3GroundState =
      (-4 : ℂ) • criticalTFIM3GroundState := by
  have hraw : periodicTFIMHamiltonian 3 1 1 (mpsRawState criticalTFIM3MPS) =
      (-4 : ℂ) • mpsRawState criticalTFIM3MPS := by
    ext b; rw [periodicTFIM3_apply, PiLp.smul_apply, smul_eq_mul,
      bitFlip_fin3 0 b, bitFlip_fin3 1 b, bitFlip_fin3 2 b]
    simp only [mpsRawState_apply, eval_criticalTFIM3MPS, Fin.isValue, ↓reduceIte, Fin.reduceEq,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    cases b 0 <;> cases b 1 <;> cases b 2 <;> norm_num
  rw [criticalTFIM3GroundState, mpsQuantumState_def, map_smul, hraw, smul_comm]

/-- The critical 3-site periodic TFIM ground state has exact energy $-4 < -3$. -/
theorem expectationValue_periodicTFIMHamiltonian_three_criticalTFIM3GroundState :
    expectationValue (periodicTFIMHamiltonian 3 1 1) criticalTFIM3GroundState = -4 := by
  rw [expectationValue_apply, periodicTFIMHamiltonian_three_criticalTFIM3GroundState,
    inner_smul_right, isNormalizedState_criticalTFIM3GroundState.inner_self_eq_one, mul_one]
  norm_num

private lemma periodicTFIM3_sum_of_squares (ψ : QubitSpace 3) :
    expectationValue (periodicTFIMHamiltonian 3 1 1) ψ + 4 * ‖ψ‖ ^ 2 =
      (1 / 2 : ℝ) * ‖(ψ.ofLp ![false, false, false] + ψ.ofLp ![true, true, true]) -
          (ψ.ofLp ![true, false, false] + ψ.ofLp ![false, true, false] +
            ψ.ofLp ![false, false, true] + ψ.ofLp ![false, true, true] +
            ψ.ofLp ![true, false, true] + ψ.ofLp ![true, true, false])‖ ^ 2 +
      (1 / 2 : ℝ) * ‖(ψ.ofLp ![false, false, false] - ψ.ofLp ![true, true, true]) -
          ((ψ.ofLp ![true, false, false] + ψ.ofLp ![false, true, false] +
              ψ.ofLp ![false, false, true]) -
            (ψ.ofLp ![false, true, true] + ψ.ofLp ![true, false, true] +
              ψ.ofLp ![true, true, false]))‖ ^ 2 +
      ‖(ψ.ofLp ![true, false, false] + ψ.ofLp ![false, true, true]) -
        (ψ.ofLp ![false, true, false] + ψ.ofLp ![true, false, true])‖ ^ 2 +
      ‖(ψ.ofLp ![false, true, false] + ψ.ofLp ![true, false, true]) -
        (ψ.ofLp ![false, false, true] + ψ.ofLp ![true, true, false])‖ ^ 2 +
      ‖(ψ.ofLp ![false, false, true] + ψ.ofLp ![true, true, false]) -
        (ψ.ofLp ![true, false, false] + ψ.ofLp ![false, true, true])‖ ^ 2 +
      2 * (‖ψ.ofLp ![true, false, false] - ψ.ofLp ![false, true, true]‖ ^ 2 +
        ‖ψ.ofLp ![false, true, false] - ψ.ofLp ![true, false, true]‖ ^ 2 +
        ‖ψ.ofLp ![false, false, true] - ψ.ofLp ![true, true, false]‖ ^ 2) := by
  have hv2 : ∀ a b c : Bool, (![a, b, c] : Fin 3 → Bool) 2 = c := fun _ _ _ ↦ rfl
  rw [expectationValue_apply, PiLp.inner_apply, EuclideanSpace.norm_sq_eq, Complex.re_sum,
    sum_fin3_bool, sum_fin3_bool]
  simp only [periodicTFIM3_apply, bitFlip_fin3, Fin.isValue, ↓reduceIte, Fin.reduceEq,
    Bool.not_false, Bool.not_true, Matrix.cons_val_zero, Matrix.cons_val_one, hv2,
    bitSpin_false, bitSpin_true, RCLike.inner_apply, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply]
  simp only [Complex.mul_re, Complex.sub_re, Complex.add_re, Complex.neg_re, Complex.ofReal_re,
    Complex.conj_re, Complex.conj_im, Complex.mul_im, Complex.sub_im, Complex.add_im]
  ring

/-- **Global Ground-State Lower Bound for Critical 3-Site TFIM**: for every normalized state
$\psi \in \mathrm{QubitSpace}(3)$, $\langle H_{\mathrm{TFIM}}(3, 1, 1) \rangle_\psi \ge -4$. -/
theorem neg_four_le_expectationValue_periodicTFIMHamiltonian_three {ψ : QubitSpace 3}
    (hψ : IsNormalizedState ψ) :
    -4 ≤ expectationValue (periodicTFIMHamiltonian 3 1 1) ψ := by
  have hsos := periodicTFIM3_sum_of_squares ψ; rw [hψ.norm_sq_eq_one, mul_one] at hsos
  have hnn : 0 ≤ expectationValue (periodicTFIMHamiltonian 3 1 1) ψ + 4 := by rw [hsos]; positivity
  linarith

/-- **Unique Non-Degeneracy of the Critical 3-Site TFIM Ground State**: a normalized state
$\psi \in \mathrm{QubitSpace}(3)$ attains the minimum energy $-4$ of `periodicTFIMHamiltonian 3 1 1`
if and only if $\psi = c \cdot \mathrm{criticalTFIM3GroundState}$ for some unit-modulus phase
$c \in \mathbb{C}$ ($\|c\| = 1$). -/
theorem expectationValue_periodicTFIMHamiltonian_three_eq_neg_four_iff {ψ : QubitSpace 3}
    (hψ : IsNormalizedState ψ) :
    expectationValue (periodicTFIMHamiltonian 3 1 1) ψ = -4 ↔
      ∃ c : ℂ, ‖c‖ = 1 ∧ ψ = c • criticalTFIM3GroundState := by
  refine ⟨fun hmin ↦ ?_, ?_⟩
  · have hsos := periodicTFIM3_sum_of_squares ψ; rw [hmin, hψ.norm_sq_eq_one] at hsos
    set z000 : ℂ := ψ.ofLp ![false, false, false]; set z111 : ℂ := ψ.ofLp ![true, true, true]
    set z100 : ℂ := ψ.ofLp ![true, false, false]; set z010 : ℂ := ψ.ofLp ![false, true, false]
    set z001 : ℂ := ψ.ofLp ![false, false, true]; set z011 : ℂ := ψ.ofLp ![false, true, true]
    set z101 : ℂ := ψ.ofLp ![true, false, true]; set z110 : ℂ := ψ.ofLp ![true, true, false]
    set u1 : ℂ := (z000 + z111) - (z100 + z010 + z001 + z011 + z101 + z110)
    set u2 : ℂ := (z000 - z111) - ((z100 + z010 + z001) - (z011 + z101 + z110))
    set u3 : ℂ := (z100 + z011) - (z010 + z101); set u4 : ℂ := (z010 + z101) - (z001 + z110)
    set u5 : ℂ := (z001 + z110) - (z100 + z011); set d1 : ℂ := z100 - z011
    set d2 : ℂ := z010 - z101; set d3 : ℂ := z001 - z110
    have hnn1 : 0 ≤ ‖u1‖ ^ 2 := sq_nonneg _; have hnn2 : 0 ≤ ‖u2‖ ^ 2 := sq_nonneg _
    have hnn3 : 0 ≤ ‖u3‖ ^ 2 := sq_nonneg _; have hnn4 : 0 ≤ ‖u4‖ ^ 2 := sq_nonneg _
    have hnn5 : 0 ≤ ‖u5‖ ^ 2 := sq_nonneg _; have hnnd1 : 0 ≤ ‖d1‖ ^ 2 := sq_nonneg _
    have hnnd2 : 0 ≤ ‖d2‖ ^ 2 := sq_nonneg _; have hnnd3 : 0 ≤ ‖d3‖ ^ 2 := sq_nonneg _
    have hsq0 : ∀ {z : ℂ}, ‖z‖ ^ 2 ≤ 0 → z = 0 := fun {z} hz ↦
      norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hz (sq_nonneg ‖z‖)))
    have hd1 : z100 - z011 = 0 := hsq0 (by linarith)
    have hd2 : z010 - z101 = 0 := hsq0 (by linarith)
    have hd3 : z001 - z110 = 0 := hsq0 (by linarith)
    have hu3 : (z100 + z011) - (z010 + z101) = 0 := hsq0 (by linarith)
    have hu4 : (z010 + z101) - (z001 + z110) = 0 := hsq0 (by linarith)
    have hu1 : (z000 + z111) - (z100 + z010 + z001 + z011 + z101 + z110) = 0 := hsq0 (by linarith)
    have hu2 : (z000 - z111) - ((z100 + z010 + z001) - (z011 + z101 + z110)) = 0 :=
      hsq0 (by linarith)
    have hz011 : z011 = z100 := by linear_combination -hd1
    have hz010 : z010 = z100 := by linear_combination (-hu3 - hd1 + hd2) / 2
    have hz101 : z101 = z100 := by linear_combination (-hu3 - hd1 - hd2) / 2
    have hz001 : z001 = z100 := by linear_combination (-hu3 - hu4 - hd1 + hd3) / 2
    have hz110 : z110 = z100 := by linear_combination (-hu3 - hu4 - hd1 - hd3) / 2
    have hz000 : z000 = 3 * z100 := by linear_combination (hu1 + hu2) / 2 + hz010 + hz001
    have hz111 : z111 = 3 * z100 := by linear_combination (hu1 - hu2) / 2 + hz011 + hz101 + hz110
    have hψ_raw : ψ = z100 • mpsRawState criticalTFIM3MPS := by
      ext b; rw [show b = ![b 0, b 1, b 2] by funext k; fin_cases k <;> rfl,
        PiLp.smul_apply, smul_eq_mul, mpsRawState_apply, eval_criticalTFIM3MPS]
      cases b 0 <;> cases b 1 <;> cases b 2 <;>
        simp [z000, z111, z100, z010, z001, z011, z101, z110,
          hz011, hz010, hz101, hz001, hz110, hz000, hz111, mul_comm]
    let nrm : ℝ := ‖mpsRawState criticalTFIM3MPS‖
    have hnrm_pos : 0 < nrm := by
      have hsq : nrm ^ 2 = 24 := mpsStateNormSq_criticalTFIM3MPS
      nlinarith [norm_nonneg (mpsRawState criticalTFIM3MPS)]
    refine ⟨z100 * (nrm : ℂ), ?_, ?_⟩
    · have h1 : ‖z100 • mpsRawState criticalTFIM3MPS‖ = 1 := hψ_raw ▸ hψ.norm_eq_one
      rw [norm_smul] at h1; rwa [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hnrm_pos]
    · rw [criticalTFIM3GroundState, mpsQuantumState_def, smul_smul, mul_assoc,
        mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hnrm_pos.ne'), mul_one]; exact hψ_raw
  · rintro ⟨c, hc, rfl⟩
    rw [expectationValue_apply, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc,
      Complex.conj_mul', hc, Complex.ofReal_one, one_pow, one_mul, ← expectationValue_apply,
      expectationValue_periodicTFIMHamiltonian_three_criticalTFIM3GroundState]

/-- On the 3-site periodic antiferromagnetic Heisenberg chain, there exists a normalized quantum
state whose energy is strictly negative and strictly below the ferromagnetic ket energy $+3$. -/
theorem exists_expectationValue_periodicHeisenbergHamiltonian_three_lt_ket :
    expectationValue (periodicHeisenbergHamiltonian 3) (ket (fun _ : Fin 3 ↦ false)) = 3 ∧
      ∃ φ : QubitSpace 3, IsNormalizedState φ ∧
        expectationValue (periodicHeisenbergHamiltonian 3) φ < 0 := by
  have h01 : nextSite (0 : Fin 3) = 1 := rfl
  have h12 : nextSite (1 : Fin 3) = 2 := rfl
  have h20 : nextSite (2 : Fin 3) = 0 := rfl
  have hket : expectationValue (periodicHeisenbergHamiltonian 3)
      (ket (fun _ : Fin 3 ↦ false)) = 3 := by
    rw [expectationValue_apply, PiLp.inner_apply, sum_fin3_bool]
    simp [periodicHeisenbergHamiltonian_def, Fin.sum_univ_three, h01, h12, h20,
      bitFlip_fin3, fin3_bool_eq_iff]; norm_num
  refine ⟨hket, ?_⟩
  let v : QubitSpace 3 := ket ![false, true, false] - ket ![true, false, false]
  have hv_norm : ‖v‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq, sum_fin3_bool]; simp [v, ket_apply]; norm_num
  have hv_ne : v ≠ 0 := by intro h0; rw [h0, norm_zero] at hv_norm; norm_num at hv_norm
  refine ⟨‖v‖⁻¹ • v, isNormalizedState_smul_inv_norm hv_ne, ?_⟩
  have hev : expectationValue (periodicHeisenbergHamiltonian 3) v = -6 := by
    rw [expectationValue_apply, PiLp.inner_apply, sum_fin3_bool]
    simp [periodicHeisenbergHamiltonian_def, Fin.sum_univ_three, h01, h12, h20, bitFlip_fin3,
      v, ket_apply]; norm_num
  have hsmul : expectationValue (periodicHeisenbergHamiltonian 3) ((‖v‖⁻¹ : ℝ) • v) =
      (‖v‖ ^ 2)⁻¹ * expectationValue (periodicHeisenbergHamiltonian 3) v := by
    rw [expectationValue_apply, ← Complex.coe_smul, map_smul, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, ← sq, inv_pow, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, expectationValue_apply]
  rw [hsmul, hv_norm, hev]; norm_num

end SpinChainHamiltonians

end Papers.arxiv_2505_06419
