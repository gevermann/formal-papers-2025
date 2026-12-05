module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex B. Grilo, Álvaro Yángüez, "Quantum
   pseudoresources imply cryptography", arXiv:2504.15025, https://arxiv.org/abs/2504.15025, DOI:
   https://doi.org/10.62056/ahbngyl7s. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_15025.ComputationalEntanglement
public import Papers.arxiv_2504_15025.QuantumInequalities
public import CslibFrontier.Computability.Circuit.Quantum.Uniform
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
public import CslibFrontier.Crypto.Negligible.Basic

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure

/-!
# Quantum Commitments, EFI Pairs, and EPFI Pairs (`arXiv:2504.15025`, §2.4 & §3)

This module formalizes Sections 2.4 and 3 of `arXiv:2504.15025`:
* `QPTStateGenerator` and `KeyedQPTStateGenerator`: uniformly polynomial-time generated quantum
  circuits over `Cslib.Quantum.GateCode` producing purified states `Q_λ |0⟩_{CR}` and mixed outputs
  `Tr_R(Q_λ |0⟩⟨0|_{CR} Q_λ†)`, together with parallel repetition `parallelCopies`.
* `NonUniformQPTDistinguisher`, `CompIndistinguishable`, and `EnsembleCompIndistinguishable`:
  polynomial-size non-uniform quantum circuits with quantum advice density matrices `σ_λ`.
* Definitions 2.17–2.19 and keyed extensions (Eqs. 3–4, `main.tex:412–457`): canonical quantum
  commitments, computational hiding, and honest statistical binding.
* Definitions `def:EFI` and `def:EPFInsem` (`main.tex:467–502`): EFI pairs and EPFI pairs.
* **Theorem 3.3** (`epfi_implies_quantum_commitment`, `main.tex:509–529`): every EPFI pair yields a
  keyed canonical quantum commitment satisfying both keyed honest statistical binding (Eq. 3) and
  keyed computational hiding (Eq. 4).
-/

public section

namespace Papers.arxiv_2504_15025

open Matrix Finset Cslib.Quantum Cslib.Crypto Turing.MultiTapeTM Filter
open scoped MatrixOrder ComplexOrder Kronecker NNReal Topology

section StateGenerators

/-! ### Uniform QPT state generators and parallel repetition -/

/-- Flattened `m`-copy tensor power `ρ^{⊗ m}` on `Fin (m * n) → Bool`. -/
@[expose] noncomputable def flatKroneckerPower {n : ℕ}
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (m : ℕ) :
    Matrix (Fin (m * n) → Bool) (Fin (m * n) → Bool) ℂ :=
  Matrix.reindex (flatPowerEquiv m n) (flatPowerEquiv m n) (ρ.kroneckerPower (Fin m))

theorem flatKroneckerPower_apply {n : ℕ} (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (m : ℕ)
    (c₁ c₂ : Fin (m * n) → Bool) :
    flatKroneckerPower ρ m c₁ c₂ =
      ∏ j : Fin m, ρ ((flatPowerEquiv m n).symm c₁ j) ((flatPowerEquiv m n).symm c₂ j) := by
  rw [flatKroneckerPower, Matrix.reindex_apply, Matrix.submatrix_apply, kroneckerPower_apply]

theorem isDensityMatrix_flatKroneckerPower {n : ℕ}
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsDensityMatrix ρ) (m : ℕ) :
    IsDensityMatrix (flatKroneckerPower ρ m) :=
  isDensityMatrix_reindex (flatPowerEquiv m n) (isDensityMatrix_kroneckerPower (μ := Fin m) hρ)

theorem traceDistance_flatKroneckerPower {n : ℕ}
    (ρ σ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (m : ℕ) :
    traceDistance (flatKroneckerPower ρ m) (flatKroneckerPower σ m) =
      traceDistance (ρ.kroneckerPower (Fin m)) (σ.kroneckerPower (Fin m)) := by
  let e := flatPowerEquiv m n
  let V : Matrix (Fin (m * n) → Bool) (Fin m → Fin n → Bool) ℂ :=
    Matrix.of fun y x => if e x = y then 1 else 0
  have hVtV : Vᴴ * V = 1 := by
    ext x₁ x₂
    simp only [Matrix.mul_apply, conjTranspose_apply, V, of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (e x₁) (fun _ _ h => by simp [Ne.symm h])
      (fun h => absurd (Finset.mem_univ _) h)]
    by_cases h : x₁ = x₂
    · subst h; simp
    · simp [h, show e x₂ ≠ e x₁ from fun h' => h (e.injective h'.symm)]
  have hreidx : ∀ M : Matrix (Fin m → Fin n → Bool) (Fin m → Fin n → Bool) ℂ,
      Matrix.reindex e e M = V * M * Vᴴ := fun M => by
    ext y₁ y₂
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply, conjTranspose_apply,
      V, of_apply]
    rw [Finset.sum_eq_single (e.symm y₂)
      (fun _ _ h => by simp [show e _ ≠ y₂ from fun h' => h (by rw [← h', e.symm_apply_apply])])
      (fun h => absurd (Finset.mem_univ _) h)]
    rw [Finset.sum_eq_single (e.symm y₁)
      (fun _ _ h => by simp [show e _ ≠ y₁ from fun h' => h (by rw [← h', e.symm_apply_apply])])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp
  rw [show flatKroneckerPower ρ m = V * ρ.kroneckerPower (Fin m) * Vᴴ from hreidx _,
    show flatKroneckerPower σ m = V * σ.kroneckerPower (Fin m) * Vᴴ from hreidx _,
    traceDistance, traceDistance, ← Matrix.sub_mul, ← Matrix.mul_sub,
    Matrix.traceNorm_isometry_conj hVtV]

/-- Wire map for copy `j < m` inside `m` parallel copies of a circuit with `out` output qubits
and `anc` ancilla qubits: all `m * out` output qubits precede all `m * anc` ancilla qubits. -/
@[expose] def copyWireMap (out anc m j i : ℕ) : ℕ :=
  if out - i == 0 then m * out + j * anc + (i - out) else j * out + i

private theorem copyWireMap_lt {out anc m j i : ℕ} (hi : i < out) :
    copyWireMap out anc m j i = j * out + i := by
  have hne : out - i ≠ 0 := by omega
  simp [copyWireMap, hne]

private theorem copyWireMap_ge {out anc m j i : ℕ} (hi : out ≤ i) :
    copyWireMap out anc m j i = m * out + j * anc + (i - out) := by
  have h0 : out - i = 0 := by omega
  simp [copyWireMap, h0]

/-- Embedding of copy `j`'s `(out + anc)` wires into `Fin (m * out + m * anc)`. -/
def copyWireEmb (out anc m : ℕ) (j : Fin m) : Fin (out + anc) ↪ Fin (m * out + m * anc) where
  toFun i := ⟨copyWireMap out anc m j i, by
    by_cases hi : (i : ℕ) < out
    · rw [copyWireMap_lt hi]
      have hmul : (j + 1) * out ≤ m * out := Nat.mul_le_mul_right out (by omega)
      nlinarith
    · rw [copyWireMap_ge (by omega)]
      have hmul : (j + 1) * anc ≤ m * anc := Nat.mul_le_mul_right anc (by omega)
      have hi' : (i : ℕ) - out < anc := by omega
      nlinarith⟩
  inj' i₁ i₂ h := by
    have hv := congrArg Fin.val h
    dsimp only at hv
    by_cases h1 : (i₁ : ℕ) < out <;> by_cases h2 : (i₂ : ℕ) < out
    · rw [copyWireMap_lt h1, copyWireMap_lt h2] at hv; exact Fin.ext (by omega)
    · rw [copyWireMap_lt h1, copyWireMap_ge (by omega)] at hv
      have hmul : (j + 1) * out ≤ m * out := Nat.mul_le_mul_right out (by omega)
      nlinarith
    · rw [copyWireMap_ge (by omega), copyWireMap_lt h2] at hv
      have hmul : (j + 1) * out ≤ m * out := Nat.mul_le_mul_right out (by omega)
      nlinarith
    · rw [copyWireMap_ge (by omega), copyWireMap_ge (by omega)] at hv
      exact Fin.ext (by omega)

private theorem copyWireEmb_val (out anc m : ℕ) (j : Fin m) (i : Fin (out + anc)) :
    (copyWireEmb out anc m j i : ℕ) = copyWireMap out anc m j i :=
  rfl

/-- Gate list implementing `m` parallel copies of `gs` with contiguous output/ancilla layout. -/
@[expose] def parallelCopyGates (out anc m : ℕ) (gs : List GateCode) : List GateCode :=
  (List.range m).flatMap fun j => gs.map (remapGateCode (copyWireMap out anc m j))

theorem parallelCopyGates_wellFormed {out anc m : ℕ} {gs : List GateCode}
    (hgs : ∀ g ∈ gs, GateCode.WellFormed (out + anc) g) :
    ∀ g ∈ parallelCopyGates out anc m gs, GateCode.WellFormed (m * out + m * anc) g := by
  intro g hg
  simp only [parallelCopyGates, List.mem_flatMap, List.mem_range, List.mem_map] at hg
  obtain ⟨j, hj, g₀, hg₀, rfl⟩ := hg
  exact GateCode.WellFormed.remap (copyWireEmb out anc m ⟨j, hj⟩) (fun _ => rfl) (hgs g₀ hg₀)

theorem computableInPolyTime_parallelCopyGates {γ : Type} {enc : γ ↪ List Bool}
    {out anc m : γ → ℕ} {gs : γ → List GateCode}
    (hout : ComputableInPolyTime out enc encUnary)
    (hanc : ComputableInPolyTime anc enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary)
    (hgs : ComputableInPolyTime gs enc (encList encGateCode)) :
    ComputableInPolyTime (fun c => parallelCopyGates (out c) (anc c) (m c) (gs c)) enc
      (encList encGateCode) := by
  have hwire : ComputableInPolyTime
      (fun p : ((γ × ℕ) × ℕ) => copyWireMap (out p.1.1) (anc p.1.1) (m p.1.1) p.1.2 p.2)
      (encPair (encPair enc encUnary) encUnary) encUnary := by
    unfold copyWireMap
    have hcond : ComputableInPolyTime
        (fun p : ((γ × ℕ) × ℕ) => out p.1.1 - p.2 == 0)
        (encPair (encPair enc encUnary) encUnary) encBool := by
      fun_prop
    exact ComputableInPolyTime.ite' hcond (by fun_prop) (by fun_prop)
  have hremap : ComputableInPolyTime
      (fun p : (γ × ℕ) × GateCode =>
        remapGateCode (copyWireMap (out p.1.1) (anc p.1.1) (m p.1.1) p.1.2) p.2)
      (encPair (encPair enc encUnary) encGateCode) encGateCode := by
    simp only [remapGateCode_eq]
    have hmap : ComputableInPolyTime
        (fun p : (γ × ℕ) × GateCode =>
          p.2.2.2.map (copyWireMap (out p.1.1) (anc p.1.1) (m p.1.1) p.1.2))
        (encPair (encPair enc encUnary) encGateCode) (encList encUnary) :=
      ComputableInPolyTime.mapWithInput (f := fun (q : (γ × ℕ) × GateCode) (i : ℕ) =>
        copyWireMap (out q.1.1) (anc q.1.1) (m q.1.1) q.1.2 i) (by fun_prop)
        (hwire.comp (by fun_prop : ComputableInPolyTime
          (fun q : ((γ × ℕ) × GateCode) × ℕ => ((q.1.1.1, q.1.1.2), q.2)) _ _))
    have htgt : ComputableInPolyTime
        (fun p : (γ × ℕ) × GateCode =>
          copyWireMap (out p.1.1) (anc p.1.1) (m p.1.1) p.1.2 p.2.2.1)
        (encPair (encPair enc encUnary) encGateCode) encUnary :=
      hwire.comp (by fun_prop : ComputableInPolyTime
        (fun p : (γ × ℕ) × GateCode => ((p.1.1, p.1.2), p.2.2.1)) _ _)
    exact (by fun_prop : ComputableInPolyTime (fun p : (γ × ℕ) × GateCode => p.2.1) _ _).prod
      (htgt.prod hmap)
  have hcopy : ComputableInPolyTime
      (fun p : γ × ℕ => (gs p.1).map (remapGateCode (copyWireMap (out p.1) (anc p.1) (m p.1) p.2)))
      (encPair enc encUnary) (encList encGateCode) :=
    ComputableInPolyTime.mapWithInput (by fun_prop) hremap
  unfold parallelCopyGates
  exact ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hm) hcopy

/-- **Uniform QPT state generator** (`main.tex:413, 470`): a polynomial-time uniformly generated
quantum circuit family `Q_λ` on `outQubits λ + ancQubits λ` qubits producing the purified state
`Q_λ |0⟩_{CR}` and mixed output state `Tr_R(Q_λ |0⟩⟨0|_{CR} Q_λ†)`. -/
structure QPTStateGenerator where
  /-- Number of output qubits. -/ outQubits : ℕ → ℕ
  /-- Number of ancilla qubits. -/ ancQubits : ℕ → ℕ
  /-- Gate list of `Q_λ`. -/ gates : ℕ → List GateCode
  computable_out : ComputableInPolyTime outQubits encUnary encUnary
  computable_anc : ComputableInPolyTime ancQubits encUnary encUnary
  computable_gates : ComputableInPolyTime gates encUnary (encList encGateCode)
  wf : ∀ lam, ∀ g ∈ gates lam, GateCode.WellFormed (outQubits lam + ancQubits lam) g

/-- Unitary matrix of `Q_λ` on `outQubits λ + ancQubits λ` qubits. -/
@[expose] noncomputable def QPTStateGenerator.unitary (G : QPTStateGenerator) (lam : ℕ) :
    unitaryGroup (Fin (G.outQubits lam + G.ancQubits lam) → Bool) ℂ :=
  Circuit.matrix (Circuit.ofCodes (G.outQubits lam + G.ancQubits lam) (G.gates lam))

/-- Purified state `Q_λ |0⟩_{CR}` on `(Fin (outQubits λ) → Bool) × (Fin (ancQubits λ) → Bool)`. -/
@[expose] noncomputable def QPTStateGenerator.pureVec (G : QPTStateGenerator) (lam : ℕ) :
    EuclideanSpace ℂ ((Fin (G.outQubits lam) → Bool) × (Fin (G.ancQubits lam) → Bool)) :=
  WithLp.toLp 2 fun p => (G.unitary lam).1 (bitAppend p.1 p.2) (fun _ => false)

theorem QPTStateGenerator.pureVec_apply (G : QPTStateGenerator) (lam : ℕ)
    (c : Fin (G.outQubits lam) → Bool) (r : Fin (G.ancQubits lam) → Bool) :
    (G.pureVec lam).ofLp (c, r) =
      (Circuit.matrix (Circuit.ofCodes (G.outQubits lam + G.ancQubits lam) (G.gates lam))).1
        (bitAppend c r) (fun _ => false) := by
  rfl

private theorem norm_unitary_zero_vec {out anc : ℕ}
    (U : unitaryGroup (Fin (out + anc) → Bool) ℂ) :
    ‖(WithLp.toLp 2 fun p : (Fin out → Bool) × (Fin anc → Bool) =>
      U.1 (bitAppend p.1 p.2) (fun _ => false) :
        EuclideanSpace ℂ ((Fin out → Bool) × (Fin anc → Bool)))‖ = 1 := by
  have hsq : ‖(WithLp.toLp 2 fun p : (Fin out → Bool) × (Fin anc → Bool) =>
      U.1 (bitAppend p.1 p.2) (fun _ => false) :
        EuclideanSpace ℂ ((Fin out → Bool) × (Fin anc → Bool)))‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsum : ∑ p : (Fin out → Bool) × (Fin anc → Bool),
          ‖U.1 (bitAppend p.1 p.2) (fun _ => false)‖ ^ 2 =
        ∑ y : Fin (out + anc) → Bool, ‖U.1 y (fun _ => false)‖ ^ 2 :=
      Fintype.sum_equiv (bitAppendEquiv out anc) _ _ fun _ => rfl
    rw [hsum]
    have hU : U.1ᴴ * U.1 = 1 := by
      simpa only [Unitary.coe_star, star_eq_conjTranspose] using Unitary.coe_star_mul_self U
    have h1 := congrArg Complex.re (congrFun (congrFun hU (fun _ => false)) (fun _ => false))
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply_eq, Complex.one_re,
      Complex.re_sum, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
      Complex.ofReal_re] at h1
    exact h1
  nlinarith [norm_nonneg (WithLp.toLp 2 fun p : (Fin out → Bool) × (Fin anc → Bool) =>
    U.1 (bitAppend p.1 p.2) (fun _ => false))]

theorem QPTStateGenerator.norm_pureVec (G : QPTStateGenerator) (lam : ℕ) :
    ‖G.pureVec lam‖ = 1 :=
  norm_unitary_zero_vec (G.unitary lam)

/-- Mixed output state `ρ_λ = Tr_R(Q_λ |0⟩⟨0|_{CR} Q_λ†)` on `Fin (outQubits λ) → Bool`. -/
@[expose] noncomputable def QPTStateGenerator.outputState (G : QPTStateGenerator) (lam : ℕ) :
    Matrix (Fin (G.outQubits lam) → Bool) (Fin (G.outQubits lam) → Bool) ℂ :=
  Cslib.Quantum.partialTraceRight (pureState (G.pureVec lam))

theorem QPTStateGenerator.outputState_apply (G : QPTStateGenerator) (lam : ℕ)
    (c₁ c₂ : Fin (G.outQubits lam) → Bool) :
    G.outputState lam c₁ c₂ =
      ∑ r : Fin (G.ancQubits lam) → Bool,
        (G.pureVec lam).ofLp (c₁, r) * star ((G.pureVec lam).ofLp (c₂, r)) := by
  simpa only [QPTStateGenerator.outputState, pureState_apply] using
    Cslib.Quantum.partialTraceRight_apply (pureState (G.pureVec lam)) c₁ c₂

theorem QPTStateGenerator.isDensityMatrix_outputState (G : QPTStateGenerator) (lam : ℕ) :
    IsDensityMatrix (G.outputState lam) :=
  isDensityMatrix_partialTraceRight (isDensityMatrix_pureState (G.norm_pureVec lam))

/-- **Keyed uniform QPT state generator** (`main.tex:438, 487–488`): given `(1^λ, k)` with
`k ∈ {0, 1}^{κ(λ)}`, uniformly generates in polynomial time a quantum circuit `Q_λ^k` preparing
`Q_λ^k |0⟩_{CR}` and output state `Tr_R(Q_λ^k |0⟩⟨0|_{CR} (Q_λ^k)†)`. -/
structure KeyedQPTStateGenerator (κ : ℕ → ℕ) where
  /-- Number of output qubits. -/ outQubits : ℕ → ℕ
  /-- Number of ancilla qubits. -/ ancQubits : ℕ → ℕ
  /-- Gate list of `Q_λ^k`. -/ gates : (lam : ℕ) → (Fin (κ lam) → Bool) → List GateCode
  computable_out : ComputableInPolyTime outQubits encUnary encUnary
  computable_anc : ComputableInPolyTime ancQubits encUnary encUnary
  computable_gates :
    ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        if h : p.2.length = κ p.1 then gates p.1 (fun i => p.2[i.1]'(by omega)) else [])
      (encPair encUnary encBits) (encList encGateCode)
  wf : ∀ lam k, ∀ g ∈ gates lam k, GateCode.WellFormed (outQubits lam + ancQubits lam) g

/-- Unitary matrix of `Q_λ^k` on `outQubits λ + ancQubits λ` qubits. -/
noncomputable def KeyedQPTStateGenerator.unitary {κ : ℕ → ℕ} (G : KeyedQPTStateGenerator κ)
    (lam : ℕ) (k : Fin (κ lam) → Bool) :
    unitaryGroup (Fin (G.outQubits lam + G.ancQubits lam) → Bool) ℂ :=
  Circuit.matrix (Circuit.ofCodes (G.outQubits lam + G.ancQubits lam) (G.gates lam k))

/-- Purified state `Q_λ^k |0⟩_{CR}` on `(Fin (outQubits λ) → Bool) × (Fin (ancQubits λ) → Bool)`. -/
noncomputable def KeyedQPTStateGenerator.pureVec {κ : ℕ → ℕ} (G : KeyedQPTStateGenerator κ)
    (lam : ℕ) (k : Fin (κ lam) → Bool) :
    EuclideanSpace ℂ ((Fin (G.outQubits lam) → Bool) × (Fin (G.ancQubits lam) → Bool)) :=
  WithLp.toLp 2 fun p => (G.unitary lam k).1 (bitAppend p.1 p.2) (fun _ => false)

theorem KeyedQPTStateGenerator.pureVec_apply {κ : ℕ → ℕ} (G : KeyedQPTStateGenerator κ)
    (lam : ℕ) (k : Fin (κ lam) → Bool)
    (c : Fin (G.outQubits lam) → Bool) (r : Fin (G.ancQubits lam) → Bool) :
    (G.pureVec lam k).ofLp (c, r) =
      (Circuit.matrix (Circuit.ofCodes (G.outQubits lam + G.ancQubits lam) (G.gates lam k))).1
        (bitAppend c r) (fun _ => false) := by
  rfl

theorem KeyedQPTStateGenerator.norm_pureVec {κ : ℕ → ℕ} (G : KeyedQPTStateGenerator κ)
    (lam : ℕ) (k : Fin (κ lam) → Bool) : ‖G.pureVec lam k‖ = 1 :=
  norm_unitary_zero_vec (G.unitary lam k)

/-- Mixed output state `ρ_λ^k = Tr_R(Q_λ^k |0⟩⟨0|_{CR} (Q_λ^k)†)`. -/
noncomputable def KeyedQPTStateGenerator.outputState {κ : ℕ → ℕ} (G : KeyedQPTStateGenerator κ)
    (lam : ℕ) (k : Fin (κ lam) → Bool) :
    Matrix (Fin (G.outQubits lam) → Bool) (Fin (G.outQubits lam) → Bool) ℂ :=
  Cslib.Quantum.partialTraceRight (pureState (G.pureVec lam k))

theorem KeyedQPTStateGenerator.outputState_apply {κ : ℕ → ℕ} (G : KeyedQPTStateGenerator κ)
    (lam : ℕ) (k : Fin (κ lam) → Bool) (c₁ c₂ : Fin (G.outQubits lam) → Bool) :
    G.outputState lam k c₁ c₂ =
      ∑ r : Fin (G.ancQubits lam) → Bool,
        (G.pureVec lam k).ofLp (c₁, r) * star ((G.pureVec lam k).ofLp (c₂, r)) := by
  simpa only [KeyedQPTStateGenerator.outputState, pureState_apply] using
    Cslib.Quantum.partialTraceRight_apply (pureState (G.pureVec lam k)) c₁ c₂

theorem KeyedQPTStateGenerator.isDensityMatrix_outputState {κ : ℕ → ℕ}
    (G : KeyedQPTStateGenerator κ) (lam : ℕ) (k : Fin (κ lam) → Bool) :
    IsDensityMatrix (G.outputState lam k) :=
  isDensityMatrix_partialTraceRight (isDensityMatrix_pureState (G.norm_pureVec lam k))

/-- View an unkeyed `QPTStateGenerator` as a keyed generator with `κ = 0` (`Fin 0 → Bool`). -/
@[expose] def KeyedQPTStateGenerator.ofUnkeyed (G : QPTStateGenerator) :
    KeyedQPTStateGenerator (fun _ => 0) where
  outQubits := G.outQubits
  ancQubits := G.ancQubits
  gates lam _ := G.gates lam
  computable_out := G.computable_out
  computable_anc := G.computable_anc
  computable_gates := by
    have hcond : ComputableInPolyTime (fun p : ℕ × List Bool => p.2.length == 0)
        (encPair encUnary encBits) encBool :=
      ComputableInPolyTime.unary_beq (ComputableInPolyTime.length_bits.comp (by fun_prop))
        (by fun_prop)
    have hEq : (fun p : ℕ × List Bool => if h : p.2.length = 0 then G.gates p.1 else []) =
        (fun p : ℕ × List Bool => if (p.2.length == 0) = true then G.gates p.1 else []) := by
      funext p; cases p.2 <;> simp
    rw [hEq]
    exact ComputableInPolyTime.ite' hcond (G.computable_gates.comp (by fun_prop)) (by fun_prop)
  wf lam _ := G.wf lam

/-- `m(λ)` parallel copies of a `KeyedQPTStateGenerator` (`main.tex:515`), preparing
`ρ^{⊗ m(λ)}` in `m(λ) * outQubits(λ)` output qubits and `m(λ) * ancQubits(λ)` ancilla qubits. -/
@[expose] def KeyedQPTStateGenerator.parallelCopies {κ : ℕ → ℕ} (G : KeyedQPTStateGenerator κ)
    (m : ℕ → ℕ) (hm : ComputableInPolyTime m encUnary encUnary) :
    KeyedQPTStateGenerator κ where
  outQubits lam := m lam * G.outQubits lam
  ancQubits lam := m lam * G.ancQubits lam
  gates lam k := parallelCopyGates (G.outQubits lam) (G.ancQubits lam) (m lam) (G.gates lam k)
  computable_out := ComputableInPolyTime.unary_mul' hm G.computable_out
  computable_anc := ComputableInPolyTime.unary_mul' hm G.computable_anc
  computable_gates := by
    have hpar := computableInPolyTime_parallelCopyGates
      (enc := encPair encUnary encBits)
      (out := fun p : ℕ × List Bool => G.outQubits p.1)
      (anc := fun p : ℕ × List Bool => G.ancQubits p.1)
      (m := fun p : ℕ × List Bool => m p.1)
      (gs := fun p : ℕ × List Bool =>
        if h : p.2.length = κ p.1 then G.gates p.1 (fun i => p.2[i.1]'(by omega)) else [])
      (G.computable_out.comp (by fun_prop))
      (G.computable_anc.comp (by fun_prop))
      (hm.comp (by fun_prop))
      G.computable_gates
    have heq : (fun p : ℕ × List Bool =>
          if h : p.2.length = κ p.1 then
            parallelCopyGates (G.outQubits p.1) (G.ancQubits p.1) (m p.1)
              (G.gates p.1 (fun i => p.2[i.1]'(by omega)))
          else []) =
        (fun p : ℕ × List Bool =>
          parallelCopyGates (G.outQubits p.1) (G.ancQubits p.1) (m p.1)
            (if h : p.2.length = κ p.1 then
              G.gates p.1 (fun i => p.2[i.1]'(by omega))
            else [])) := by
      funext p
      split_ifs with h
      · rfl
      · simp [parallelCopyGates]
    rw [heq]
    exact hpar
  wf lam k := parallelCopyGates_wellFormed (G.wf lam k)

/-- The `m(λ)`-copy parallel generator outputs `flatKroneckerPower` of `G.outputState lam k`. -/
theorem KeyedQPTStateGenerator.outputState_parallelCopies {κ : ℕ → ℕ}
    (G : KeyedQPTStateGenerator κ) (m : ℕ → ℕ) (hm : ComputableInPolyTime m encUnary encUnary)
    (lam : ℕ) (k : Fin (κ lam) → Bool) :
    (G.parallelCopies m hm).outputState lam k =
      flatKroneckerPower (G.outputState lam k) (m lam) := by
  let out := G.outQubits lam
  let anc := G.ancQubits lam
  let r := m lam
  let gs := G.gates lam k
  let C := Circuit.ofCodes (out + anc) gs
  let L : List (Fin (out + anc) ↪ Fin (r * out + r * anc)) :=
    (List.finRange r).map (copyWireEmb out anc r)
  have hof : Circuit.ofCodes (r * out + r * anc) (parallelCopyGates out anc r gs) =
      L.flatMap (Circuit.mapWires · C) := by
    rw [parallelCopyGates, Circuit.ofCodes_flatMap]
    have hrange : List.range r = (List.finRange r).map Fin.val :=
      List.ext_getElem (by simp) (fun i hi _ => by simp)
    rw [hrange, List.flatMap_map, List.flatMap_map]
    refine List.flatMap_congr fun j _ => ?_
    exact Circuit.ofCodes_map_remap (copyWireEmb out anc r j) (fun _ => rfl) (G.wf lam k)
  have hL_disj : L.Pairwise fun e e' => ∀ i₁ i₂, e i₁ ≠ e' i₂ := by
    rw [List.pairwise_map]
    refine (List.nodup_finRange r).imp_of_mem fun {j₁ j₂} _ _ hne i₁ i₂ heq => ?_
    have hv : copyWireMap out anc r j₁ i₁ = copyWireMap out anc r j₂ i₂ := congrArg Fin.val heq
    have hlt1 : ∀ i : Fin (out + anc), (i : ℕ) < out →
        copyWireMap out anc r j₁ i < r * out := fun i hi => by
      rw [copyWireMap_lt hi]
      have : (j₁ + 1) * out ≤ r * out := Nat.mul_le_mul_right out (by omega)
      nlinarith
    have hlt2 : ∀ i : Fin (out + anc), (i : ℕ) < out →
        copyWireMap out anc r j₂ i < r * out := fun i hi => by
      rw [copyWireMap_lt hi]
      have : (j₂ + 1) * out ≤ r * out := Nat.mul_le_mul_right out (by omega)
      nlinarith
    by_cases h1 : (i₁ : ℕ) < out <;> by_cases h2 : (i₂ : ℕ) < out
    · rw [copyWireMap_lt h1, copyWireMap_lt h2] at hv
      have hdiv : (out * j₁ + i₁) / out = (out * j₂ + i₂) / out := by
        simpa [mul_comm] using congrArg (· / out) hv
      have hout_pos : 0 < out := by omega
      rw [Nat.mul_add_div hout_pos, Nat.mul_add_div hout_pos, Nat.div_eq_of_lt h1,
        Nat.div_eq_of_lt h2, add_zero, add_zero] at hdiv
      exact hne (Fin.ext hdiv)
    · have := hlt1 i₁ h1
      rw [copyWireMap_ge (show out ≤ (i₂ : ℕ) by omega)] at hv; omega
    · have := hlt2 i₂ h2
      rw [copyWireMap_ge (show out ≤ (i₁ : ℕ) by omega)] at hv; omega
    · rw [copyWireMap_ge (show out ≤ (i₁ : ℕ) by omega),
        copyWireMap_ge (show out ≤ (i₂ : ℕ) by omega)] at hv
      have hanc_pos : 0 < anc := by omega
      have heq' : anc * j₁ + ((i₁ : ℕ) - out) = anc * j₂ + ((i₂ : ℕ) - out) := by
        have : j₁ * anc + ((i₁ : ℕ) - out) = j₂ * anc + ((i₂ : ℕ) - out) := by omega
        simpa [mul_comm] using this
      have hdiv : (anc * j₁ + ((i₁ : ℕ) - out)) / anc =
          (anc * j₂ + ((i₂ : ℕ) - out)) / anc := congrArg (· / anc) heq'
      rw [Nat.mul_add_div hanc_pos, Nat.mul_add_div hanc_pos,
        Nat.div_eq_of_lt (by omega : (i₁ : ℕ) - out < anc),
        Nat.div_eq_of_lt (by omega : (i₂ : ℕ) - out < anc), add_zero, add_zero] at hdiv
      exact hne (Fin.ext hdiv)
  have hcover : ∀ w : Fin (r * out + r * anc), ∃ e ∈ L, ∃ i, e i = w := by
    intro w
    by_cases hw : (w : ℕ) < r * out
    · have hout_pos : 0 < out := by
        by_contra h0; push Not at h0
        have hout0 : out = 0 := by omega
        simp [hout0] at hw
      have hw' : (w : ℕ) < out * r := by linarith [mul_comm r out]
      let j : Fin r := ⟨w / out, Nat.div_lt_of_lt_mul hw'⟩
      let i : Fin (out + anc) := ⟨w % out, (Nat.mod_lt _ hout_pos).trans_le (Nat.le_add_right _ _)⟩
      refine ⟨copyWireEmb out anc r j, List.mem_map_of_mem (List.mem_finRange j), i, ?_⟩
      apply Fin.ext
      rw [copyWireEmb_val, copyWireMap_lt (Nat.mod_lt _ hout_pos)]
      simpa [j, i, mul_comm] using Nat.div_add_mod w.1 out
    · have hanc_pos : 0 < anc := by
        by_contra h0; push Not at h0
        have hanc0 : anc = 0 := by omega
        have hlt := w.2
        simp [hanc0] at hlt
        omega
      let off := (w : ℕ) - r * out
      have hoff : off < r * anc := by omega
      have hoff' : off < anc * r := by rw [mul_comm]; exact hoff
      let j : Fin r := ⟨off / anc, Nat.div_lt_of_lt_mul hoff'⟩
      let i : Fin (out + anc) := ⟨out + off % anc, by have := Nat.mod_lt off hanc_pos; omega⟩
      refine ⟨copyWireEmb out anc r j, List.mem_map_of_mem (List.mem_finRange j), i, ?_⟩
      apply Fin.ext
      rw [copyWireEmb_val, copyWireMap_ge (show out ≤ out + off % anc by omega)]
      have hdm : j * anc + off % anc = off := by
        simpa [j, mul_comm] using Nat.div_add_mod off anc
      change r * out + j * anc + (out + off % anc - out) = w
      omega
  -- Factor `pureVec` of `parallelCopies` as a product over `j : Fin r`
  have hpure_fac : ∀ (cFlat : Fin (r * out) → Bool) (rFlat : Fin (r * anc) → Bool),
      ((G.parallelCopies m hm).pureVec lam k).ofLp (cFlat, rFlat) =
        ∏ j : Fin r, (G.pureVec lam k).ofLp
          ((flatPowerEquiv r out).symm cFlat j, (flatPowerEquiv r anc).symm rFlat j) := by
    intro cFlat rFlat
    simp only [KeyedQPTStateGenerator.pureVec, KeyedQPTStateGenerator.unitary,
      KeyedQPTStateGenerator.parallelCopies]
    change (Circuit.matrix (Circuit.ofCodes (r * out + r * anc)
        (parallelCopyGates out anc r gs))).1
      (bitAppend cFlat rFlat) (fun _ => false) = _
    rw [hof, Circuit.matrix_flatMap_mapWires C L hL_disj]
    have hall : ∀ w : Fin (r * out + r * anc), (∀ e ∈ L, ∀ i, e i ≠ w) →
        bitAppend cFlat rFlat w = (fun _ => false) w := fun w hnone => by
      obtain ⟨e, he, i, hi⟩ := hcover w
      exact absurd hi (hnone e he i)
    rw [ite_eq_left hall]
    simp only [L, List.map_map]
    rw [← Fin.prod_univ_def]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hcomp : bitAppend cFlat rFlat ∘ copyWireEmb out anc r j =
        bitAppend ((flatPowerEquiv r out).symm cFlat j) ((flatPowerEquiv r anc).symm rFlat j) := by
      funext i
      simp only [Function.comp_apply, bitAppend_apply]
      by_cases hi : (i : ℕ) < out
      · have hval : (copyWireEmb out anc r j i : ℕ) = j * out + (i : ℕ) := copyWireMap_lt hi
        have hlt : (copyWireEmb out anc r j i : ℕ) < r * out := by
          rw [hval]
          have : (j + 1) * out ≤ r * out := Nat.mul_le_mul_right out (by omega)
          nlinarith
        simp only [hi, hlt, ↓reduceDIte, flatPowerEquiv_symm_apply]
        congr 1; ext; rw [hval]; simp [finProdFinEquiv]; ring
      · have hval : (copyWireEmb out anc r j i : ℕ) = r * out + j * anc + ((i : ℕ) - out) :=
          copyWireMap_ge (show out ≤ (i : ℕ) by omega)
        have hnlt : ¬((copyWireEmb out anc r j i : ℕ) < r * out) := by omega
        simp only [hi, hnlt, ↓reduceDIte, flatPowerEquiv_symm_apply]
        congr 1; ext; simp only [hval, finProdFinEquiv, Equiv.coe_fn_mk]
        rw [Nat.add_assoc, Nat.add_sub_cancel_left]; ring
    change (Circuit.matrix C).1 (bitAppend cFlat rFlat ∘ copyWireEmb out anc r j)
        ((fun _ => false) ∘ copyWireEmb out anc r j) = _
    rw [hcomp]
    rfl
  refine Matrix.ext fun (c₁ c₂ : Fin (r * out) → Bool) => ?_
  have h1 : (G.parallelCopies m hm).outputState lam k c₁ c₂ =
      ∑ rFlat : Fin (r * anc) → Bool,
        ((G.parallelCopies m hm).pureVec lam k).ofLp (c₁, rFlat) *
          star (((G.parallelCopies m hm).pureVec lam k).ofLp (c₂, rFlat)) :=
    (G.parallelCopies m hm).outputState_apply lam k c₁ c₂
  rw [h1, flatKroneckerPower_apply]
  simp_rw [hpure_fac, G.outputState_apply lam k]
  rw [Fintype.sum_equiv (flatPowerEquiv r anc).symm _
    (fun rArr : Fin r → Fin anc → Bool =>
      (∏ j : Fin r, (G.pureVec lam k).ofLp ((flatPowerEquiv r out).symm c₁ j, rArr j)) *
      star (∏ j : Fin r, (G.pureVec lam k).ofLp ((flatPowerEquiv r out).symm c₂ j, rArr j)))
    (fun _ => rfl)]
  have hprod_term : ∀ rArr : Fin r → Fin anc → Bool,
      (∏ j : Fin r, (G.pureVec lam k).ofLp ((flatPowerEquiv r out).symm c₁ j, rArr j)) *
        star (∏ j : Fin r, (G.pureVec lam k).ofLp ((flatPowerEquiv r out).symm c₂ j, rArr j)) =
      ∏ j : Fin r, (G.pureVec lam k).ofLp ((flatPowerEquiv r out).symm c₁ j, rArr j) *
        star ((G.pureVec lam k).ofLp ((flatPowerEquiv r out).symm c₂ j, rArr j)) := fun rArr => by
    rw [star_prod, ← Finset.prod_mul_distrib]
  simp_rw [hprod_term]
  exact (Fintype.prod_sum fun j r₀ =>
    (G.pureVec lam k).ofLp ((flatPowerEquiv r out).symm c₁ j, r₀) *
      star ((G.pureVec lam k).ofLp ((flatPowerEquiv r out).symm c₂ j, r₀))).symm

end StateGenerators

section DistinguishersAndIndistinguishability

/-! ### Non-uniform QPT distinguishers and computational indistinguishability -/

/-- **Non-uniform QPT distinguisher** (`main.tex:423–426`): a polynomial-size family of quantum
circuits with quantum advice density matrices `advice λ` (`advQubits λ` qubits) and zero-initialized
ancillas (`ancQubits λ` qubits), measuring wire `0` in the computational basis to output a bit. -/
structure NonUniformQPTDistinguisher (inQubits : ℕ → ℕ) where
  /-- Advice qubit count. -/ advQubits : ℕ → ℕ
  /-- Ancilla qubit count. -/ ancQubits : ℕ → ℕ
  /-- Quantum advice density matrix at `λ`. -/
  advice : ∀ lam : ℕ, Matrix (Fin (advQubits lam) → Bool) (Fin (advQubits lam) → Bool) ℂ
  advice_isDensity : ∀ lam : ℕ, IsDensityMatrix (advice lam)
  /-- Distinguisher gate list. -/ gates : ℕ → List GateCode
  hwidth_pos : ∀ lam : ℕ, 0 < inQubits lam + advQubits lam + ancQubits lam
  wf : ∀ lam : ℕ, ∀ g ∈ gates lam,
    GateCode.WellFormed (inQubits lam + advQubits lam + ancQubits lam) g
  poly_size : ∃ p : Polynomial ℕ, ∀ lam : ℕ,
    advQubits lam + ancQubits lam + (gates lam).length ≤ p.eval lam

/-- Total qubit width of distinguisher `D` at security parameter `λ`. -/
@[expose] def NonUniformQPTDistinguisher.width {inQubits : ℕ → ℕ}
    (D : NonUniformQPTDistinguisher inQubits) (lam : ℕ) : ℕ :=
  inQubits lam + D.advQubits lam + D.ancQubits lam

/-- Combined input state `ρ ⊗ advice_λ ⊗ |0⟩⟨0|_{anc}` embedded on `Fin (D.width lam) → Bool`. -/
@[expose] noncomputable def NonUniformQPTDistinguisher.fullInputState {inQubits : ℕ → ℕ}
    (D : NonUniformQPTDistinguisher inQubits) (lam : ℕ)
    (ρ : Matrix (Fin (inQubits lam) → Bool) (Fin (inQubits lam) → Bool) ℂ) :
    Matrix (Fin (D.width lam) → Bool) (Fin (D.width lam) → Bool) ℂ :=
  let e : ((Fin (inQubits lam) → Bool) × (Fin (D.advQubits lam) → Bool)) ×
      (Fin (D.ancQubits lam) → Bool) ≃ (Fin (D.width lam) → Bool) :=
    (Equiv.prodCongr (bitAppendEquiv (inQubits lam) (D.advQubits lam)) (Equiv.refl _)).trans
      (bitAppendEquiv (inQubits lam + D.advQubits lam) (D.ancQubits lam))
  let zeroAnc : Matrix (Fin (D.ancQubits lam) → Bool) (Fin (D.ancQubits lam) → Bool) ℂ :=
    pureState (ket (fun _ : Fin (D.ancQubits lam) => false))
  Matrix.reindex e e ((ρ ⊗ₖ D.advice lam) ⊗ₖ zeroAnc)

theorem NonUniformQPTDistinguisher.isDensityMatrix_fullInputState {inQubits : ℕ → ℕ}
    (D : NonUniformQPTDistinguisher inQubits) (lam : ℕ)
    {ρ : Matrix (Fin (inQubits lam) → Bool) (Fin (inQubits lam) → Bool) ℂ}
    (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (D.fullInputState lam ρ) := by
  refine isDensityMatrix_reindex _ (isDensityMatrix_kronecker
    (isDensityMatrix_kronecker hρ (D.advice_isDensity lam)) ?_)
  exact isDensityMatrix_pureState (by simp)

/-- Acceptance probability `Pr[D(σ_λ, ρ) = 1]` of non-uniform QPT distinguisher `D` on `ρ`. -/
noncomputable def NonUniformQPTDistinguisher.acceptProb {inQubits : ℕ → ℕ}
    (D : NonUniformQPTDistinguisher inQubits) (lam : ℕ)
    (ρ : Matrix (Fin (inQubits lam) → Bool) (Fin (inQubits lam) → Bool) ℂ) : ℝ :=
  let U : Matrix (Fin (D.width lam) → Bool) (Fin (D.width lam) → Bool) ℂ :=
    (Circuit.matrix (Circuit.ofCodes (D.width lam) (D.gates lam))).1
  ∑ y ∈ Finset.univ.filter (fun y : Fin (D.width lam) → Bool => y ⟨0, D.hwidth_pos lam⟩ = true),
    ((U * D.fullInputState lam ρ * Uᴴ) y y).re

theorem NonUniformQPTDistinguisher.acceptProb_eq {inQubits : ℕ → ℕ}
    (D : NonUniformQPTDistinguisher inQubits) (lam : ℕ)
    (ρ : Matrix (Fin (inQubits lam) → Bool) (Fin (inQubits lam) → Bool) ℂ) :
    D.acceptProb lam ρ =
      let U : Matrix (Fin (D.width lam) → Bool) (Fin (D.width lam) → Bool) ℂ :=
        (Circuit.matrix (Circuit.ofCodes (D.width lam) (D.gates lam))).1
      ∑ y ∈ Finset.univ.filter (fun y : Fin (D.width lam) → Bool => y ⟨0, D.hwidth_pos lam⟩ = true),
        ((U * D.fullInputState lam ρ * Uᴴ) y y).re := by
  rfl

/-- Average acceptance probability `Pr_{k ← {0,1}^{κ(λ)}}[D(σ_λ, ρ_k) = 1]` over uniform keys. -/
noncomputable def ensembleAcceptProb {κ inQubits : ℕ → ℕ}
    (D : NonUniformQPTDistinguisher inQubits) (lam : ℕ)
    (ρ : (Fin (κ lam) → Bool) →
      Matrix (Fin (inQubits lam) → Bool) (Fin (inQubits lam) → Bool) ℂ) : ℝ :=
  ((2 : ℝ) ^ κ lam)⁻¹ * ∑ k : Fin (κ lam) → Bool, D.acceptProb lam (ρ k)

theorem ensembleAcceptProb_eq {κ inQubits : ℕ → ℕ}
    (D : NonUniformQPTDistinguisher inQubits) (lam : ℕ)
    (ρ : (Fin (κ lam) → Bool) →
      Matrix (Fin (inQubits lam) → Bool) (Fin (inQubits lam) → Bool) ℂ) :
    ensembleAcceptProb D lam ρ =
      ((2 : ℝ) ^ κ lam)⁻¹ * ∑ k : Fin (κ lam) → Bool, D.acceptProb lam (ρ k) := by
  rfl

/-- **Computational indistinguishability of single state families** (`main.tex:423–426, 472–475`):
for every polynomial copy count `m(λ)` and every non-uniform QPT distinguisher `D`, the
distinguishing advantage on `m(λ)` copies is negligible. -/
@[expose] def CompIndistinguishable (n : ℕ → ℕ)
    (ρ₀ ρ₁ : ∀ lam : ℕ, Matrix (Fin (n lam) → Bool) (Fin (n lam) → Bool) ℂ) : Prop :=
  ∀ (m : Polynomial ℕ) (D : NonUniformQPTDistinguisher (fun lam => m.eval lam * n lam)),
    Negligible fun lam =>
      Real.toNNReal |D.acceptProb lam (flatKroneckerPower (ρ₀ lam) (m.eval lam)) -
        D.acceptProb lam (flatKroneckerPower (ρ₁ lam) (m.eval lam))|

/-- **Computational indistinguishability of keyed ensembles** (`main.tex:449–454, 494–499`):
for every polynomial copy count `m(λ)` and every non-uniform QPT distinguisher `D`, the
distinguishing advantage between uniform-key `m(λ)`-copy draws is negligible. -/
@[expose] def EnsembleCompIndistinguishable (κ n : ℕ → ℕ)
    (ρ₀ ρ₁ : ∀ lam : ℕ, (Fin (κ lam) → Bool) →
      Matrix (Fin (n lam) → Bool) (Fin (n lam) → Bool) ℂ) : Prop :=
  ∀ (m : Polynomial ℕ) (D : NonUniformQPTDistinguisher (fun lam => m.eval lam * n lam)),
    Negligible fun lam =>
      Real.toNNReal
        |ensembleAcceptProb D lam (fun k => flatKroneckerPower (ρ₀ lam k) (m.eval lam)) -
          ensembleAcceptProb D lam (fun k => flatKroneckerPower (ρ₁ lam k) (m.eval lam))|

/-- Reindexing `m * (t * n)` copies to `k * n` copies (for `m * t = k`) preserves
`flatKroneckerPower` via an explicit wire-equality cast. -/
theorem flatKroneckerPower_flatKroneckerPower_eq_cast {n t m k : ℕ} (hk : m * t = k)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    let e : (Fin (m * (t * n)) → Bool) ≃ (Fin (k * n) → Bool) :=
      Equiv.arrowCongr (finCongr (by rw [← hk, mul_assoc])) (Equiv.refl Bool)
    Matrix.reindex e e (flatKroneckerPower (flatKroneckerPower ρ t) m) =
      flatKroneckerPower ρ k := by
  subst hk
  intro e
  ext x y
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, flatKroneckerPower, kroneckerPower_apply,
    e, Equiv.arrowCongr_symm, Equiv.refl_symm]
  rw [← Fintype.prod_prod_type', Fintype.prod_equiv finProdFinEquiv _ _ fun p => ?_]
  congr 1
  · funext i
    simp only [flatPowerEquiv_symm_apply, Equiv.arrowCongr_apply, Equiv.refl_apply,
      Function.comp_apply]
    congr 1; ext
    simp only [finCongr_symm, finCongr_apply, Fin.val_cast, finProdFinEquiv, Equiv.coe_fn_mk]; ring
  · funext i
    simp only [flatPowerEquiv_symm_apply, Equiv.arrowCongr_apply, Equiv.refl_apply,
      Function.comp_apply]
    congr 1; ext
    simp only [finCongr_symm, finCongr_apply, Fin.val_cast, finProdFinEquiv, Equiv.coe_fn_mk]; ring

/-- Reindexing input wires of a `NonUniformQPTDistinguisher` by an equality `h : n₁ = n₂` yields an
equivalent distinguisher on `n₂` qubits with identical acceptance probability. -/
def NonUniformQPTDistinguisher.castInput {n₁ n₂ : ℕ → ℕ} (h : ∀ lam, n₁ lam = n₂ lam)
    (D : NonUniformQPTDistinguisher n₁) : NonUniformQPTDistinguisher n₂ where
  advQubits := D.advQubits
  ancQubits := D.ancQubits
  advice := D.advice
  advice_isDensity := D.advice_isDensity
  gates := D.gates
  hwidth_pos lam := by rw [← h lam]; exact D.hwidth_pos lam
  wf lam := by rw [← h lam]; exact D.wf lam
  poly_size := D.poly_size

private theorem acceptProb_reindex_finCongr {a b adv anc : ℕ} (hab : a = b)
    (advice : Matrix (Fin adv → Bool) (Fin adv → Bool) ℂ) (gs : List GateCode)
    (ha : 0 < a + adv + anc) (hb : 0 < b + adv + anc)
    (ρ : Matrix (Fin a → Bool) (Fin a → Bool) ℂ) :
    let e : (Fin a → Bool) ≃ (Fin b → Bool) := Equiv.arrowCongr (finCongr hab) (Equiv.refl Bool)
    let eA : ((Fin a → Bool) × (Fin adv → Bool)) × (Fin anc → Bool) ≃
        (Fin (a + adv + anc) → Bool) :=
      (Equiv.prodCongr (bitAppendEquiv a adv) (Equiv.refl _)).trans (bitAppendEquiv (a + adv) anc)
    let eB : ((Fin b → Bool) × (Fin adv → Bool)) × (Fin anc → Bool) ≃
        (Fin (b + adv + anc) → Bool) :=
      (Equiv.prodCongr (bitAppendEquiv b adv) (Equiv.refl _)).trans (bitAppendEquiv (b + adv) anc)
    let zeroAnc : Matrix (Fin anc → Bool) (Fin anc → Bool) ℂ :=
      pureState (ket (fun _ : Fin anc => false))
    let UA := (Circuit.matrix (Circuit.ofCodes (a + adv + anc) gs)).1
    let UB := (Circuit.matrix (Circuit.ofCodes (b + adv + anc) gs)).1
    ∑ y ∈ Finset.univ.filter (fun y : Fin (b + adv + anc) → Bool => y ⟨0, hb⟩ = true),
        ((UB * Matrix.reindex eB eB ((Matrix.reindex e e ρ ⊗ₖ advice) ⊗ₖ zeroAnc) * UBᴴ) y y).re =
      ∑ y ∈ Finset.univ.filter (fun y : Fin (a + adv + anc) → Bool => y ⟨0, ha⟩ = true),
        ((UA * Matrix.reindex eA eA ((ρ ⊗ₖ advice) ⊗ₖ zeroAnc) * UAᴴ) y y).re := by
  subst hab
  intro e eA eB zeroAnc UA UB
  have he : Matrix.reindex e e ρ = ρ := by
    ext x y; simp [e, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [he]

theorem NonUniformQPTDistinguisher.acceptProb_castInput {n₁ n₂ : ℕ → ℕ}
    (h : ∀ lam, n₁ lam = n₂ lam) (D : NonUniformQPTDistinguisher n₁) (lam : ℕ)
    (ρ : Matrix (Fin (n₁ lam) → Bool) (Fin (n₁ lam) → Bool) ℂ) :
    let e : (Fin (n₁ lam) → Bool) ≃ (Fin (n₂ lam) → Bool) :=
      Equiv.arrowCongr (finCongr (h lam)) (Equiv.refl Bool)
    (D.castInput h).acceptProb lam (Matrix.reindex e e ρ) = D.acceptProb lam ρ :=
  acceptProb_reindex_finCongr (h lam) (D.advice lam) (D.gates lam)
    (D.hwidth_pos lam) ((D.castInput h).hwidth_pos lam) ρ

/-- Computational indistinguishability is preserved under polynomial parallel repetition
`(ρ^k) ↦ (ρ^k)^{⊗ t(λ)}` (`main.tex:526`). -/
theorem EnsembleCompIndistinguishable.parallelCopies {κ n : ℕ → ℕ}
    {ρ₀ ρ₁ : ∀ lam : ℕ, (Fin (κ lam) → Bool) →
      Matrix (Fin (n lam) → Bool) (Fin (n lam) → Bool) ℂ}
    (hind : EnsembleCompIndistinguishable κ n ρ₀ ρ₁) (t : Polynomial ℕ) :
    EnsembleCompIndistinguishable κ (fun lam => t.eval lam * n lam)
      (fun lam k => flatKroneckerPower (ρ₀ lam k) (t.eval lam))
      (fun lam k => flatKroneckerPower (ρ₁ lam k) (t.eval lam)) := by
  intro m D
  let mt : Polynomial ℕ := m * t
  have hdim : ∀ lam, m.eval lam * (t.eval lam * n lam) = mt.eval lam * n lam := fun lam => by
    simp only [mt, Polynomial.eval_mul]; ring
  let D' : NonUniformQPTDistinguisher (fun lam => mt.eval lam * n lam) := D.castInput hdim
  have hneg := hind mt D'
  have heq : ∀ lam,
      ensembleAcceptProb D lam (fun k =>
          flatKroneckerPower (flatKroneckerPower (ρ₀ lam k) (t.eval lam)) (m.eval lam)) =
        ensembleAcceptProb D' lam (fun k => flatKroneckerPower (ρ₀ lam k) (mt.eval lam)) ∧
      ensembleAcceptProb D lam (fun k =>
          flatKroneckerPower (flatKroneckerPower (ρ₁ lam k) (t.eval lam)) (m.eval lam)) =
        ensembleAcceptProb D' lam (fun k => flatKroneckerPower (ρ₁ lam k) (mt.eval lam)) := by
    intro lam
    have hsingle : ∀ (σ : Matrix (Fin (n lam) → Bool) (Fin (n lam) → Bool) ℂ),
        D.acceptProb lam (flatKroneckerPower (flatKroneckerPower σ (t.eval lam)) (m.eval lam)) =
          D'.acceptProb lam (flatKroneckerPower σ (mt.eval lam)) := by
      intro σ
      have hcast := D.acceptProb_castInput hdim lam
        (flatKroneckerPower (flatKroneckerPower σ (t.eval lam)) (m.eval lam))
      rw [← hcast]
      congr 1
      exact flatKroneckerPower_flatKroneckerPower_eq_cast
        (Polynomial.eval_mul (p := m) (q := t) (x := lam)).symm σ
    constructor <;> simp only [ensembleAcceptProb_eq, hsingle]
  have hfun : (fun lam => Real.toNNReal |ensembleAcceptProb D lam
      (fun k => flatKroneckerPower (flatKroneckerPower (ρ₀ lam k) (t.eval lam)) (m.eval lam)) -
      ensembleAcceptProb D lam
      (fun k => flatKroneckerPower (flatKroneckerPower (ρ₁ lam k) (t.eval lam)) (m.eval lam))|) =
    (fun lam => Real.toNNReal |ensembleAcceptProb D' lam
      (fun k => flatKroneckerPower (ρ₀ lam k) (mt.eval lam)) -
      ensembleAcceptProb D' lam
      (fun k => flatKroneckerPower (ρ₁ lam k) (mt.eval lam))|) := by
    funext lam; rw [(heq lam).1, (heq lam).2]
  rw [hfun]
  exact hneg

end DistinguishersAndIndistinguishability

section CanonicalCommitments

/-! ### Definitions 2.17–2.19 and keyed commitments (Eqs. 3–4, `main.tex:412–457`) -/

/-- **Canonical quantum commitment scheme** (Definition 2.17, `def:comm`, `main.tex:412–420`):
a pair `(Q₀, Q₁)` of uniformly polynomial-time generated quantum circuit families sharing the same
commitment register size `C` (`outQubits`) and reveal register size `R` (`ancQubits`). -/
structure CanonicalQuantumCommitment where
  /-- Bit-0 commitment generator. -/ gen0 : QPTStateGenerator
  /-- Bit-1 commitment generator. -/ gen1 : QPTStateGenerator
  hout : gen0.outQubits = gen1.outQubits
  hanc : gen0.ancQubits = gen1.ancQubits

/-- Committed state `ρ_{λ, b}` (`b = false` for bit `0`, `b = true` for bit `1`). -/
@[expose] noncomputable def CanonicalQuantumCommitment.commitState (C : CanonicalQuantumCommitment)
    (b : Bool) (lam : ℕ) :
    Matrix (Fin (C.gen0.outQubits lam) → Bool) (Fin (C.gen0.outQubits lam) → Bool) ℂ :=
  if b then
    Matrix.reindex (Equiv.arrowCongr (finCongr (congrFun C.hout lam).symm) (Equiv.refl Bool))
      (Equiv.arrowCongr (finCongr (congrFun C.hout lam).symm) (Equiv.refl Bool))
      (C.gen1.outputState lam)
  else C.gen0.outputState lam

/-- **Computational hiding** (Definition 2.18, `main.tex:422–427`). -/
@[expose] def CanonicalQuantumCommitment.ComputationalHiding (C : CanonicalQuantumCommitment) :
    Prop :=
  CompIndistinguishable C.gen0.outQubits (C.commitState false) (C.commitState true)

/-- The honest statistical binding norm
`‖(|ϕ₁⟩⟨ϕ₁|_{CR} ⊗ I_Z) (I_C ⊗ U_{RZ}) (|ϕ₀⟩_{CR} ⊗ |ψ⟩_Z)‖₂` appearing in Definition 2.19
(`main.tex:432`) and Eq. (3) (`main.tex:444`). -/
noncomputable def honestBindingNorm {nC nR nZ : ℕ}
    (ϕ₀ ϕ₁ : EuclideanSpace ℂ ((Fin nC → Bool) × (Fin nR → Bool)))
    (ψ : EuclideanSpace ℂ (Fin nZ → Bool))
    (U : unitaryGroup ((Fin nR → Bool) × (Fin nZ → Bool)) ℂ) : ℝ :=
  let v : EuclideanSpace ℂ (((Fin nC → Bool) × (Fin nR → Bool)) × (Fin nZ → Bool)) :=
    WithLp.toLp 2 fun ⟨⟨c, r⟩, z⟩ =>
      ∑ p : (Fin nR → Bool) × (Fin nZ → Bool),
        U.1 (r, z) p * (ϕ₀.ofLp (c, p.1) * ψ.ofLp p.2)
  let projVec : EuclideanSpace ℂ (((Fin nC → Bool) × (Fin nR → Bool)) × (Fin nZ → Bool)) :=
    WithLp.toLp 2 fun ⟨⟨c, r⟩, z⟩ =>
      ϕ₁.ofLp (c, r) * ∑ q : (Fin nC → Bool) × (Fin nR → Bool), star (ϕ₁.ofLp q) * v.ofLp (q, z)
  ‖projVec‖

/-- **Uhlmann upper bound on honest statistical binding** (`main.tex:524`):
for any normalized purifications `ϕ₀, ϕ₁`, auxiliary unit state `|ψ⟩_Z`, and reveal-stage unitary
`U_{RZ}`, the honest binding norm is bounded above by the root fidelity of the committed reduced
states `Tr_R |ϕ₀⟩⟨ϕ₀|` and `Tr_R |ϕ₁⟩⟨ϕ₁|`. -/
theorem honestBindingNorm_le_rootFidelity {nC nR nZ : ℕ}
    {ϕ₀ ϕ₁ : EuclideanSpace ℂ ((Fin nC → Bool) × (Fin nR → Bool))}
    (hϕ₁ : ‖ϕ₁‖ = 1)
    {ψ : EuclideanSpace ℂ (Fin nZ → Bool)} (hψ : ‖ψ‖ = 1)
    (U : unitaryGroup ((Fin nR → Bool) × (Fin nZ → Bool)) ℂ) :
    honestBindingNorm ϕ₀ ϕ₁ ψ U ≤
      rootFidelity (Cslib.Quantum.partialTraceRight (pureState ϕ₀))
        (Cslib.Quantum.partialTraceRight (pureState ϕ₁)) := by
  let v : EuclideanSpace ℂ ((Fin nC → Bool) × ((Fin nR → Bool) × (Fin nZ → Bool))) :=
    WithLp.toLp 2 fun ⟨c, ⟨r, z⟩⟩ =>
      ∑ p : (Fin nR → Bool) × (Fin nZ → Bool),
        U.1 (r, z) p * (ϕ₀.ofLp (c, p.1) * ψ.ofLp p.2)
  let w : EuclideanSpace ℂ (Fin nZ → Bool) :=
    WithLp.toLp 2 fun z =>
      ∑ q : (Fin nC → Bool) × (Fin nR → Bool), star (ϕ₁.ofLp q) * v.ofLp (q.1, (q.2, z))
  -- First show `honestBindingNorm ϕ₀ ϕ₁ ψ U = ‖w‖`
  have hnorm_eq : honestBindingNorm ϕ₀ ϕ₁ ψ U = ‖w‖ := by
    have hsq : honestBindingNorm ϕ₀ ϕ₁ ψ U ^ 2 = ‖w‖ ^ 2 := by
      unfold honestBindingNorm
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      simp only [norm_mul, mul_pow]
      have hfac : ∑ q : (Fin nC → Bool) × (Fin nR → Bool), ∑ z : Fin nZ → Bool,
            ‖ϕ₁.ofLp q‖ ^ 2 * ‖w.ofLp z‖ ^ 2 =
          (∑ q : (Fin nC → Bool) × (Fin nR → Bool), ‖ϕ₁.ofLp q‖ ^ 2) *
            (∑ z : Fin nZ → Bool, ‖w.ofLp z‖ ^ 2) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      have hϕ₁_sq : ∑ q : (Fin nC → Bool) × (Fin nR → Bool), ‖ϕ₁.ofLp q‖ ^ 2 = 1 := by
        rw [← EuclideanSpace.norm_sq_eq, hϕ₁, one_pow]
      change ∑ q : (Fin nC → Bool) × (Fin nR → Bool), ∑ z : Fin nZ → Bool,
          ‖ϕ₁.ofLp q‖ ^ 2 * ‖w.ofLp z‖ ^ 2 = ∑ z : Fin nZ → Bool, ‖w.ofLp z‖ ^ 2
      rw [hfac, hϕ₁_sq, one_mul]
    have hnn1 : 0 ≤ honestBindingNorm ϕ₀ ϕ₁ ψ U := norm_nonneg _
    nlinarith [norm_nonneg w]
  rw [hnorm_eq]
  by_cases hw : ‖w‖ = 0
  · rw [hw]; exact rootFidelity_nonneg _ _
  · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw)
    -- Define the normalized purification `η = |ϕ₁⟩ ⊗ (w / ‖w‖)` on `C × (R × Z)`
    let η : EuclideanSpace ℂ ((Fin nC → Bool) × ((Fin nR → Bool) × (Fin nZ → Bool))) :=
      WithLp.toLp 2 fun ⟨c, ⟨r, z⟩⟩ => ϕ₁.ofLp (c, r) * (w.ofLp z / (‖w‖ : ℂ))
    have hpt_η : Cslib.Quantum.partialTraceRight (pureState η) =
        Cslib.Quantum.partialTraceRight (pureState ϕ₁) := by
      ext c₁ c₂
      simp only [Cslib.Quantum.partialTraceRight_apply, pureState_apply, η, Fintype.sum_prod_type]
      have hterm : ∀ (r : Fin nR → Bool) (z : Fin nZ → Bool),
          ϕ₁.ofLp (c₁, r) * (w.ofLp z / (‖w‖ : ℂ)) *
            star (ϕ₁.ofLp (c₂, r) * (w.ofLp z / (‖w‖ : ℂ))) =
          (ϕ₁.ofLp (c₁, r) * star (ϕ₁.ofLp (c₂, r))) *
            (((‖w.ofLp z‖ ^ 2 / ‖w‖ ^ 2 : ℝ) : ℂ)) := by
        intro r z
        simp only [star_mul', star_div₀, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_div,
          Complex.ofReal_pow]
        have hzz : w.ofLp z * (starRingEnd ℂ) (w.ofLp z) = ((‖w.ofLp z‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.mul_conj', Complex.ofReal_pow]
        trans (ϕ₁.ofLp (c₁, r) * (starRingEnd ℂ) (ϕ₁.ofLp (c₂, r))) *
            ((w.ofLp z * (starRingEnd ℂ) (w.ofLp z)) / ((‖w‖ : ℂ) ^ 2))
        · ring
        · rw [hzz]; push_cast; rfl
      simp_rw [hterm, ← Finset.mul_sum]
      have hsum_w : ∑ z : Fin nZ → Bool, ((‖w.ofLp z‖ ^ 2 / ‖w‖ ^ 2 : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_sum, ← Finset.sum_div, ← EuclideanSpace.norm_sq_eq,
          div_self (pow_ne_zero 2 hw_pos.ne'), Complex.ofReal_one]
      rw [hsum_w]
      simp
    have hpt_v : Cslib.Quantum.partialTraceRight (pureState v) =
        Cslib.Quantum.partialTraceRight (pureState ϕ₀) := by
      -- `v = (I_C ⊗ U) (|ϕ₀⟩ ⊗ |ψ⟩)`, and partial trace over `RZ` is invariant under `U_{RZ}`
      ext c₁ c₂
      simp only [Cslib.Quantum.partialTraceRight_apply, pureState_apply, v]
      have hU : U.1ᴴ * U.1 = 1 := by
        simpa only [Unitary.coe_star, star_eq_conjTranspose] using Unitary.coe_star_mul_self U
      have hsum : ∑ q : (Fin nR → Bool) × (Fin nZ → Bool),
            (∑ p₁ : (Fin nR → Bool) × (Fin nZ → Bool),
                U.1 q p₁ * (ϕ₀.ofLp (c₁, p₁.1) * ψ.ofLp p₁.2)) *
              star (∑ p₂ : (Fin nR → Bool) × (Fin nZ → Bool),
                U.1 q p₂ * (ϕ₀.ofLp (c₂, p₂.1) * ψ.ofLp p₂.2)) =
          ∑ p₁ : (Fin nR → Bool) × (Fin nZ → Bool),
            ∑ p₂ : (Fin nR → Bool) × (Fin nZ → Bool),
              ((U.1ᴴ * U.1) p₂ p₁) *
                (ϕ₀.ofLp (c₁, p₁.1) * ψ.ofLp p₁.2 * star (ϕ₀.ofLp (c₂, p₂.1) * ψ.ofLp p₂.2)) := by
        simp only [star_sum, star_mul', Matrix.mul_apply, conjTranspose_apply]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p₂ _ => ?_
        refine Finset.sum_congr rfl fun q _ => by ring
      rw [hsum, hU]
      have hdiag : ∀ p₁ : (Fin nR → Bool) × (Fin nZ → Bool),
          ∑ p₂ : (Fin nR → Bool) × (Fin nZ → Bool),
            (1 : Matrix _ _ ℂ) p₂ p₁ *
              (ϕ₀.ofLp (c₁, p₁.1) * ψ.ofLp p₁.2 * star (ϕ₀.ofLp (c₂, p₂.1) * ψ.ofLp p₂.2)) =
          ϕ₀.ofLp (c₁, p₁.1) * star (ϕ₀.ofLp (c₂, p₁.1)) * ((‖ψ.ofLp p₁.2‖ ^ 2 : ℝ) : ℂ) := by
        intro p₁
        rw [Finset.sum_eq_single p₁]
        · simp only [Matrix.one_apply_eq, one_mul, star_mul', Complex.star_def]
          have hzz : ψ.ofLp p₁.2 * (starRingEnd ℂ) (ψ.ofLp p₁.2) =
              ((‖ψ.ofLp p₁.2‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.mul_conj', Complex.ofReal_pow]
          trans ϕ₀.ofLp (c₁, p₁.1) * (starRingEnd ℂ) (ϕ₀.ofLp (c₂, p₁.1)) *
              (ψ.ofLp p₁.2 * (starRingEnd ℂ) (ψ.ofLp p₁.2))
          · ring
          · rw [hzz]
        · intro p₂ _ hne; simp [Matrix.one_apply_ne hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      simp_rw [hdiag]
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum]
      have hψ_sq : ∑ z : Fin nZ → Bool, ((‖ψ.ofLp z‖ ^ 2 : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_sum, ← EuclideanSpace.norm_sq_eq, hψ, one_pow, Complex.ofReal_one]
      rw [hψ_sq]
      simp
    have hinner : inner ℂ η v = (‖w‖ : ℂ) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      simp only [Pi.star_apply, η, Fintype.sum_prod_type, star_mul', star_div₀, Complex.star_def,
        Complex.conj_ofReal]
      have hswap : ∑ c : Fin nC → Bool, ∑ r : Fin nR → Bool, ∑ z : Fin nZ → Bool,
            v.ofLp (c, (r, z)) *
              ((starRingEnd ℂ) (ϕ₁.ofLp (c, r)) * ((starRingEnd ℂ) (w.ofLp z) / (‖w‖ : ℂ))) =
          ∑ z : Fin nZ → Bool, ((starRingEnd ℂ) (w.ofLp z) / (‖w‖ : ℂ)) * w.ofLp z := by
        have hstep1 : ∀ c : Fin nC → Bool,
            ∑ r : Fin nR → Bool, ∑ z : Fin nZ → Bool,
              v.ofLp (c, (r, z)) *
                ((starRingEnd ℂ) (ϕ₁.ofLp (c, r)) * ((starRingEnd ℂ) (w.ofLp z) / (‖w‖ : ℂ))) =
            ∑ z : Fin nZ → Bool, ∑ r : Fin nR → Bool,
              ((starRingEnd ℂ) (w.ofLp z) / (‖w‖ : ℂ)) *
                ((starRingEnd ℂ) (ϕ₁.ofLp (c, r)) * v.ofLp (c, (r, z))) := fun c => by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun r _ => by ring
        simp_rw [hstep1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        have hwz : w.ofLp z = ∑ c : Fin nC → Bool, ∑ r : Fin nR → Bool,
            (starRingEnd ℂ) (ϕ₁.ofLp (c, r)) * v.ofLp (c, (r, z)) := by
          change ∑ q : (Fin nC → Bool) × (Fin nR → Bool),
            star (ϕ₁.ofLp q) * v.ofLp (q.1, (q.2, z)) = _
          rw [Fintype.sum_prod_type]; rfl
        rw [hwz, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => by rw [Finset.mul_sum]
      rw [hswap]
      have hzz : ∀ z : Fin nZ → Bool,
          (starRingEnd ℂ) (w.ofLp z) / (‖w‖ : ℂ) * w.ofLp z =
            ((‖w.ofLp z‖ ^ 2 / ‖w‖ : ℝ) : ℂ) := fun z => by
        rw [Complex.ofReal_div, Complex.ofReal_pow, div_mul_eq_mul_div, Complex.conj_mul']
      simp_rw [hzz, ← Complex.ofReal_sum, ← Finset.sum_div, ← EuclideanSpace.norm_sq_eq,
        sq, mul_div_cancel_right₀ _ hw_pos.ne']
    have huhl := uhlmann_rootFidelity_le (ψ := η) (η := v)
    rw [hpt_η, hpt_v, hinner, Complex.norm_real, Real.norm_of_nonneg hw_pos.le,
      rootFidelity_comm] at huhl
    exact huhl

/-- **Honest statistical binding** (Definition 2.19, `def:stbind`, `main.tex:429–434`). -/
@[expose] def CanonicalQuantumCommitment.HonestStatisticalBinding (C : CanonicalQuantumCommitment) :
    Prop :=
  ∀ (zDim : ℕ → ℕ) (ψ : ∀ lam, EuclideanSpace ℂ (Fin (zDim lam) → Bool))
    (_hψ : ∀ lam, ‖ψ lam‖ = 1)
    (U : ∀ lam, unitaryGroup ((Fin (C.gen0.ancQubits lam) → Bool) × (Fin (zDim lam) → Bool)) ℂ),
    Negligible fun lam =>
      let ϕ₁ : EuclideanSpace ℂ
          ((Fin (C.gen0.outQubits lam) → Bool) × (Fin (C.gen0.ancQubits lam) → Bool)) :=
        WithLp.toLp 2 fun p =>
          (C.gen1.pureVec lam).ofLp
            (p.1 ∘ finCongr (congrFun C.hout lam).symm, p.2 ∘ finCongr (congrFun C.hanc lam).symm)
      Real.toNNReal (honestBindingNorm (C.gen0.pureVec lam) ϕ₁ (ψ lam) (U lam))

/-- **Keyed canonical quantum commitment scheme** (`main.tex:438–457`): a pair `(Q₀^k, Q₁^{k'})` of
uniformly generated keyed quantum circuit families indexed by `k, k' ∈ {0, 1}^{κ(λ)}`. -/
structure KeyedCanonicalQuantumCommitment (κ : ℕ → ℕ) where
  /-- Keyed bit-0 generator. -/ gen0 : KeyedQPTStateGenerator κ
  /-- Keyed bit-1 generator. -/ gen1 : KeyedQPTStateGenerator κ
  hout : gen0.outQubits = gen1.outQubits
  hanc : gen0.ancQubits = gen1.ancQubits

/-- Committed state `ρ_{k(λ), b}` for key `k ∈ {0, 1}^{κ(λ)}`. -/
noncomputable def KeyedCanonicalQuantumCommitment.commitState {κ : ℕ → ℕ}
    (C : KeyedCanonicalQuantumCommitment κ) (b : Bool) (lam : ℕ) (k : Fin (κ lam) → Bool) :
    Matrix (Fin (C.gen0.outQubits lam) → Bool) (Fin (C.gen0.outQubits lam) → Bool) ℂ :=
  if b then
    Matrix.reindex (Equiv.arrowCongr (finCongr (congrFun C.hout lam).symm) (Equiv.refl Bool))
      (Equiv.arrowCongr (finCongr (congrFun C.hout lam).symm) (Equiv.refl Bool))
      (C.gen1.outputState lam k)
  else C.gen0.outputState lam k

/-- **Keyed honest statistical binding** (Eq. `eq:bindingcomm`, `main.tex:442–446`): there exists a
single negligible function `ν(λ)` bounding the honest binding norm uniformly over *all* pairs of
keys `k, k' ∈ {0, 1}^{κ(λ)}`. -/
@[expose] def KeyedCanonicalQuantumCommitment.KeyedHonestStatisticalBinding {κ : ℕ → ℕ}
    (C : KeyedCanonicalQuantumCommitment κ) : Prop :=
  ∀ (zDim : ℕ → ℕ) (ψ : ∀ lam, EuclideanSpace ℂ (Fin (zDim lam) → Bool))
    (_hψ : ∀ lam, ‖ψ lam‖ = 1)
    (U : ∀ lam, unitaryGroup ((Fin (C.gen0.ancQubits lam) → Bool) × (Fin (zDim lam) → Bool)) ℂ),
    ∃ ν : ℕ → ℝ≥0, Negligible ν ∧
      ∀ lam (k k' : Fin (κ lam) → Bool),
        let ϕ₁ : EuclideanSpace ℂ
            ((Fin (C.gen0.outQubits lam) → Bool) × (Fin (C.gen0.ancQubits lam) → Bool)) :=
          WithLp.toLp 2 fun p =>
            (C.gen1.pureVec lam k').ofLp
              (p.1 ∘ finCongr (congrFun C.hout lam).symm,
                p.2 ∘ finCongr (congrFun C.hanc lam).symm)
        honestBindingNorm (C.gen0.pureVec lam k) ϕ₁ (ψ lam) (U lam) ≤ (ν lam : ℝ)

/-- **Keyed computational hiding** (Eq. `eq:hidingcomm`, `main.tex:448–454`). -/
@[expose] def KeyedCanonicalQuantumCommitment.KeyedComputationalHiding {κ : ℕ → ℕ}
    (C : KeyedCanonicalQuantumCommitment κ) : Prop :=
  EnsembleCompIndistinguishable κ C.gen0.outQubits (C.commitState false) (C.commitState true)

/-- **Pairwise keyed binding implies single-pair binding** (`main.tex:457`): fixing any key
schedules `k₀, k₁` (in particular at `κ = 0`), keyed honest statistical binding implies unkeyed
honest statistical binding (Definition 2.19). -/
theorem KeyedCanonicalQuantumCommitment.honestStatisticalBinding_of_keyed
    (C : KeyedCanonicalQuantumCommitment (fun _ => 0))
    (hbind : C.KeyedHonestStatisticalBinding) :
    let G0 : QPTStateGenerator :=
      { outQubits := C.gen0.outQubits
        ancQubits := C.gen0.ancQubits
        gates := fun lam => C.gen0.gates lam Fin.elim0
        computable_out := C.gen0.computable_out
        computable_anc := C.gen0.computable_anc
        computable_gates := by
          have h := C.gen0.computable_gates.comp
            (ComputableInPolyTime.id'.prod
              (ComputableInPolyTime.const (encIn := encUnary) (encOut := encBits) ([] : List Bool)))
          have heq : (fun lam : ℕ => C.gen0.gates lam Fin.elim0) =
              (fun lam : ℕ =>
                if h : ([] : List Bool).length = 0 then
                  C.gen0.gates lam (fun i => ([] : List Bool)[i.1]'(by omega))
                else []) := by
            funext lam; simp only [List.length_nil, ↓reduceDIte]
            congr 1; funext i; exact Fin.elim0 i
          rw [heq]; exact h
        wf := fun lam => C.gen0.wf lam Fin.elim0 }
    let G1 : QPTStateGenerator :=
      { outQubits := C.gen1.outQubits
        ancQubits := C.gen1.ancQubits
        gates := fun lam => C.gen1.gates lam Fin.elim0
        computable_out := C.gen1.computable_out
        computable_anc := C.gen1.computable_anc
        computable_gates := by
          have h := C.gen1.computable_gates.comp
            (ComputableInPolyTime.id'.prod
              (ComputableInPolyTime.const (encIn := encUnary) (encOut := encBits) ([] : List Bool)))
          have heq : (fun lam : ℕ => C.gen1.gates lam Fin.elim0) =
              (fun lam : ℕ =>
                if h : ([] : List Bool).length = 0 then
                  C.gen1.gates lam (fun i => ([] : List Bool)[i.1]'(by omega))
                else []) := by
            funext lam; simp only [List.length_nil, ↓reduceDIte]
            congr 1; funext i; exact Fin.elim0 i
          rw [heq]; exact h
        wf := fun lam => C.gen1.wf lam Fin.elim0 }
    (CanonicalQuantumCommitment.mk G0 G1 C.hout C.hanc).HonestStatisticalBinding := by
  intro G0 G1 zDim ψ hψ U
  obtain ⟨ν, hν, hle⟩ := hbind zDim ψ hψ U
  refine negligible_of_le hν fun lam => ?_
  exact Real.toNNReal_le_iff_le_coe.mpr (hle lam Fin.elim0 Fin.elim0)

end CanonicalCommitments

section EFIAndEPFI

/-! ### Definitions `def:EFI`, `def:EPFInsem`, and Theorem 3.3 (`main.tex:467–529`) -/

/-- **EFI pair** (Definition `def:EFI`, `main.tex:467–478`): a pair of efficiently generated mixed
state families `(ρ_{0,λ}, ρ_{1,λ})` that are inverse-polynomially statistically far yet
computationally indistinguishable. -/
structure EFIPair where
  /-- First EFI state generator. -/ gen0 : QPTStateGenerator
  /-- Second EFI state generator. -/ gen1 : QPTStateGenerator
  hout : gen0.outQubits = gen1.outQubits
  stat_far : ∃ p : Polynomial ℕ, (∀ lam, 0 < p.eval lam) ∧
    ∀ᶠ lam in Filter.atTop,
      ((p.eval lam : ℕ) : ℝ)⁻¹ ≤
        traceDistance (gen0.outputState lam)
          (Matrix.reindex (Equiv.arrowCongr (finCongr (congrFun hout lam).symm) (Equiv.refl Bool))
            (Equiv.arrowCongr (finCongr (congrFun hout lam).symm) (Equiv.refl Bool))
            (gen1.outputState lam))
  comp_ind :
    CompIndistinguishable gen0.outQubits gen0.outputState
      (fun lam =>
        Matrix.reindex (Equiv.arrowCongr (finCongr (congrFun hout lam).symm) (Equiv.refl Bool))
          (Equiv.arrowCongr (finCongr (congrFun hout lam).symm) (Equiv.refl Bool))
          (gen1.outputState lam))

/-- **EPFI pair** (Definition `def:EPFInsem`, `main.tex:484–502`): a pair of efficiently generated
keyed ensembles of mixed states `({ψ_{k(λ)}}, {ϕ_{k'(λ)}})` indexed by `k, k' ∈ {0, 1}^{κ(λ)}`
that are *pairwise* inverse-polynomially statistically far across all key pairs `(k, k')` yet
computationally indistinguishable as ensembles. -/
structure EPFIPair where
  /-- Key length `κ(λ)`. -/ κ : ℕ → ℕ
  /-- First EPFI ensemble generator. -/ gen0 : KeyedQPTStateGenerator κ
  /-- Second EPFI ensemble generator. -/ gen1 : KeyedQPTStateGenerator κ
  hout : gen0.outQubits = gen1.outQubits
  pairwise_far : ∃ p : Polynomial ℕ, (∀ lam, 0 < p.eval lam) ∧
    ∀ᶠ lam in Filter.atTop, ∀ k k' : Fin (κ lam) → Bool,
      ((p.eval lam : ℕ) : ℝ)⁻¹ ≤
        traceDistance (gen0.outputState lam k)
          (Matrix.reindex (Equiv.arrowCongr (finCongr (congrFun hout lam).symm) (Equiv.refl Bool))
            (Equiv.arrowCongr (finCongr (congrFun hout lam).symm) (Equiv.refl Bool))
            (gen1.outputState lam k'))
  comp_ind :
    EnsembleCompIndistinguishable κ gen0.outQubits gen0.outputState
      (fun lam k' =>
        Matrix.reindex (Equiv.arrowCongr (finCongr (congrFun hout lam).symm) (Equiv.refl Bool))
          (Equiv.arrowCongr (finCongr (congrFun hout lam).symm) (Equiv.refl Bool))
          (gen1.outputState lam k'))

/-- Every EFI pair is an EPFI pair with trivial key length `κ = 0`. -/
def EFIPair.toEPFIPair (E : EFIPair) : EPFIPair where
  κ := fun _ => 0
  gen0 := KeyedQPTStateGenerator.ofUnkeyed E.gen0
  gen1 := KeyedQPTStateGenerator.ofUnkeyed E.gen1
  hout := E.hout
  pairwise_far := by
    obtain ⟨p, hp, hev⟩ := E.stat_far
    exact ⟨p, hp, hev.mono fun lam hlam _ _ => hlam⟩
  comp_ind := by
    intro m D
    have h := E.comp_ind m D
    have huniv : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext f; simp [funext_iff]
    refine h.congr' (Filter.Eventually.of_forall fun lam => ?_)
    have h0 : ensembleAcceptProb (κ := fun _ => 0) D lam (fun k =>
        flatKroneckerPower ((KeyedQPTStateGenerator.ofUnkeyed E.gen0).outputState lam k)
          (m.eval lam)) =
        D.acceptProb lam (flatKroneckerPower (E.gen0.outputState lam) (m.eval lam)) := by
      change ((2 : ℝ) ^ 0)⁻¹ * ∑ _k : Fin 0 → Bool,
        D.acceptProb lam (flatKroneckerPower (E.gen0.outputState lam) (m.eval lam)) = _
      rw [huniv]; simp
    have h1 : ensembleAcceptProb (κ := fun _ => 0) D lam (fun k =>
        flatKroneckerPower (Matrix.reindex
          (Equiv.arrowCongr (finCongr (congrFun E.hout lam).symm) (Equiv.refl Bool))
          (Equiv.arrowCongr (finCongr (congrFun E.hout lam).symm) (Equiv.refl Bool))
          ((KeyedQPTStateGenerator.ofUnkeyed E.gen1).outputState lam k)) (m.eval lam)) =
        D.acceptProb lam (flatKroneckerPower (Matrix.reindex
          (Equiv.arrowCongr (finCongr (congrFun E.hout lam).symm) (Equiv.refl Bool))
          (Equiv.arrowCongr (finCongr (congrFun E.hout lam).symm) (Equiv.refl Bool))
          (E.gen1.outputState lam)) (m.eval lam)) := by
      change ((2 : ℝ) ^ 0)⁻¹ * ∑ _k : Fin 0 → Bool,
        D.acceptProb lam (flatKroneckerPower (Matrix.reindex
          (Equiv.arrowCongr (finCongr (congrFun E.hout lam).symm) (Equiv.refl Bool))
          (Equiv.arrowCongr (finCongr (congrFun E.hout lam).symm) (Equiv.refl Bool))
          (E.gen1.outputState lam)) (m.eval lam)) = _
      rw [huniv]; simp
    change Real.toNNReal
        |D.acceptProb lam (flatKroneckerPower (E.gen0.outputState lam) (m.eval lam)) -
          D.acceptProb lam (flatKroneckerPower (Matrix.reindex
            (Equiv.arrowCongr (finCongr (congrFun E.hout lam).symm) (Equiv.refl Bool))
            (Equiv.arrowCongr (finCongr (congrFun E.hout lam).symm) (Equiv.refl Bool))
            (E.gen1.outputState lam)) (m.eval lam))| =
      Real.toNNReal |ensembleAcceptProb (κ := fun _ => 0) D lam (fun k =>
          flatKroneckerPower ((KeyedQPTStateGenerator.ofUnkeyed E.gen0).outputState lam k)
            (m.eval lam)) -
        ensembleAcceptProb (κ := fun _ => 0) D lam (fun k =>
          flatKroneckerPower (Matrix.reindex
            (Equiv.arrowCongr (finCongr (congrFun E.hout lam).symm) (Equiv.refl Bool))
            (Equiv.arrowCongr (finCongr (congrFun E.hout lam).symm) (Equiv.refl Bool))
            ((KeyedQPTStateGenerator.ofUnkeyed E.gen1).outputState lam k)) (m.eval lam))|
    rw [h0, h1]

/-- Pad a `KeyedQPTStateGenerator` with extra untouched ancilla qubits to equalize `ancQubits`
between two generators (preserving the output mixed state identically). -/
@[expose] def KeyedQPTStateGenerator.padAncilla {κ : ℕ → ℕ} (G : KeyedQPTStateGenerator κ)
    (extra : ℕ → ℕ) (hextra : ComputableInPolyTime extra encUnary encUnary) :
    KeyedQPTStateGenerator κ where
  outQubits := G.outQubits
  ancQubits lam := G.ancQubits lam + extra lam
  gates := G.gates
  computable_out := G.computable_out
  computable_anc := ComputableInPolyTime.unary_add' G.computable_anc hextra
  computable_gates := G.computable_gates
  wf lam k g hg := by
    have h1 := GateCode.WellFormed.shift (o := 0)
      (N := G.outQubits lam + (G.ancQubits lam + extra lam)) (by omega) (G.wf lam k g hg)
    simpa [GateCode.shift_zero] using h1

theorem KeyedQPTStateGenerator.outputState_padAncilla {κ : ℕ → ℕ} (G : KeyedQPTStateGenerator κ)
    (extra : ℕ → ℕ) (hextra : ComputableInPolyTime extra encUnary encUnary)
    (lam : ℕ) (k : Fin (κ lam) → Bool) :
    (G.padAncilla extra hextra).outputState lam k = G.outputState lam k := by
  let out := G.outQubits lam
  let anc := G.ancQubits lam
  let ex := extra lam
  let m := out + anc
  let N := out + (anc + ex)
  have hof : Circuit.ofCodes N (G.gates lam k) =
      (Circuit.ofCodes m (G.gates lam k)).mapWires (blockEmb 0 (by omega)) := by
    have h := Circuit.ofCodes_map_shift (o := 0) (m := m) (N := N) (by omega) (G.wf lam k)
    have hmap : (G.gates lam k).map (GateCode.shift 0) = G.gates lam k := by
      rw [show GateCode.shift 0 = id from funext GateCode.shift_zero, List.map_id]
    rw [hmap] at h
    exact h
  have hpure : ∀ (c : Fin out → Bool) (r : Fin (anc + ex) → Bool),
      ((G.padAncilla extra hextra).pureVec lam k).ofLp (c, r) =
        if ∀ j : Fin ex, r ⟨anc + j, by omega⟩ = false then
          (G.pureVec lam k).ofLp (c, fun i : Fin anc => r ⟨i, by omega⟩)
        else 0 := by
    intro c r
    simp only [KeyedQPTStateGenerator.pureVec, KeyedQPTStateGenerator.unitary,
      KeyedQPTStateGenerator.padAncilla]
    change (Circuit.matrix (Circuit.ofCodes N (G.gates lam k))).1
      (bitAppend c r) (fun _ => false) = _
    rw [hof, Circuit.matrix_mapWires]
    have hagree : AgreeOff (blockEmb (m := m) (N := N) 0 (by omega))
        (bitAppend c r) (fun _ => false) ↔
        ∀ j : Fin ex, r ⟨anc + j, by omega⟩ = false := by
      constructor
      · intro h j
        have hnot : ∀ i : Fin m, blockEmb (m := m) (N := N) 0 (by omega) i ≠
            ⟨out + (anc + j), by omega⟩ := fun i hi => by
          have hv := congrArg Fin.val hi
          simp only [blockEmb_apply_val, add_zero] at hv
          omega
        have h0 := h ⟨out + (anc + j), by omega⟩ hnot
        have hba : bitAppend c r ⟨out + (anc + j), by omega⟩ = r ⟨anc + j, by omega⟩ := by
          simp [bitAppend_apply]
        rwa [hba] at h0
      · intro hr w hnot
        have hge : m ≤ (w : ℕ) := by
          by_contra hlt; push Not at hlt
          exact hnot ⟨w, hlt⟩ (by ext; simp [blockEmb_apply_val])
        have hlt_ex : (w : ℕ) - m < ex := by dsimp [m, N] at hge ⊢; omega
        have hw_eq : w = ⟨out + (anc + ((w : ℕ) - m)), by dsimp [m, N] at hge ⊢; omega⟩ :=
          Fin.ext (by dsimp [m]; omega)
        rw [hw_eq]
        have hba : bitAppend c r ⟨out + (anc + ((w : ℕ) - m)), by dsimp [m, N] at hge ⊢; omega⟩ =
            r ⟨anc + ((w : ℕ) - m), by omega⟩ := by
          simp [bitAppend_apply]
        rw [hba]
        exact hr ⟨(w : ℕ) - m, hlt_ex⟩
    by_cases hr : ∀ j : Fin ex, r ⟨anc + j, by omega⟩ = false
    · rw [ite_eq_left (hagree.mpr hr), ite_eq_left hr]
      have hcomp : bitAppend c r ∘ blockEmb (m := m) (N := N) 0 (by omega) =
          bitAppend c (fun i : Fin anc => r ⟨i, by omega⟩) := by
        funext i
        simp only [Function.comp_apply, bitAppend_apply]
        by_cases hi : (i : ℕ) < out
        · have h1 : (blockEmb (m := m) (N := N) 0 (by omega) i : ℕ) < out := by
            simp [blockEmb_apply_val, hi]
          simp only [hi, h1, ↓reduceDIte]; congr 1
        · have h1 : ¬((blockEmb (m := m) (N := N) 0 (by omega) i : ℕ) < out) := by
            simp [blockEmb_apply_val, hi]
          simp only [hi, h1, ↓reduceDIte]; congr 1
      rw [hcomp]
      rfl
    · rw [ite_eq_right (hagree.not.mpr hr), ite_eq_right hr]
  refine Matrix.ext fun (c₁ c₂ : Fin out → Bool) => ?_
  have h1 : (G.padAncilla extra hextra).outputState lam k c₁ c₂ =
      ∑ r : Fin (anc + ex) → Bool,
        ((G.padAncilla extra hextra).pureVec lam k).ofLp (c₁, r) *
          star (((G.padAncilla extra hextra).pureVec lam k).ofLp (c₂, r)) :=
    (G.padAncilla extra hextra).outputState_apply lam k c₁ c₂
  rw [h1, G.outputState_apply lam k c₁ c₂]
  simp_rw [hpure]
  rw [Fintype.sum_equiv (bitAppendEquiv anc ex).symm _
    (fun p : (Fin anc → Bool) × (Fin ex → Bool) =>
      (if ∀ j : Fin ex, bitAppend p.1 p.2 ⟨anc + j, by omega⟩ = false then
        (G.pureVec lam k).ofLp (c₁, fun i : Fin anc => bitAppend p.1 p.2 ⟨i, by omega⟩) else 0) *
      star (if ∀ j : Fin ex, bitAppend p.1 p.2 ⟨anc + j, by omega⟩ = false then
        (G.pureVec lam k).ofLp (c₂, fun i : Fin anc => bitAppend p.1 p.2 ⟨i, by omega⟩) else 0))
    (fun x => by
      have hx : bitAppend ((bitAppendEquiv anc ex).symm x).1 ((bitAppendEquiv anc ex).symm x).2 =
          x := (bitAppendEquiv anc ex).apply_symm_apply x
      simp only [hx]), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r₁ _ => ?_
  rw [Finset.sum_eq_single (fun _ : Fin ex => false)]
  · simp [bitAppend_left, bitAppend_right]
  · intro r₂ _ hne
    have hnot : ¬∀ j : Fin ex, bitAppend r₁ r₂ ⟨anc + j, by omega⟩ = false := by
      intro hall; apply hne; funext j; simpa [bitAppend_right] using hall j
    simp [hnot]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private theorem flatKroneckerPower_reindex_finCongr {n₁ n₂ t : ℕ} (h : n₁ = n₂)
    (ρ : Matrix (Fin n₁ → Bool) (Fin n₁ → Bool) ℂ) :
    Matrix.reindex (Equiv.arrowCongr (finCongr (by rw [h])) (Equiv.refl Bool))
      (Equiv.arrowCongr (finCongr (by rw [h])) (Equiv.refl Bool)) (flatKroneckerPower ρ t) =
      flatKroneckerPower
        (Matrix.reindex (Equiv.arrowCongr (finCongr h) (Equiv.refl Bool))
          (Equiv.arrowCongr (finCongr h) (Equiv.refl Bool)) ρ) t := by
  subst h
  ext x y
  simp [Matrix.reindex_apply, Matrix.submatrix_apply, flatKroneckerPower]

/-- **Theorem 3.3 (`main.tex:509–529`)**: Assuming the existence of an EPFI pair `E`, there exists
a keyed canonical quantum commitment scheme satisfying both keyed honest statistical binding
(Eq. `eq:bindingcomm`) and keyed computational hiding (Eq. `eq:hidingcomm`). -/
theorem epfi_implies_quantum_commitment (E : EPFIPair) :
    ∃ C : KeyedCanonicalQuantumCommitment E.κ,
      C.KeyedHonestStatisticalBinding ∧ C.KeyedComputationalHiding := by
  obtain ⟨p, hp_pos, hfar⟩ := E.pairwise_far
  -- First equalize ancilla qubit counts by padding each generator with the other's ancillas
  let G0_pad : KeyedQPTStateGenerator E.κ :=
    E.gen0.padAncilla E.gen1.ancQubits E.gen1.computable_anc
  let G1_pad : KeyedQPTStateGenerator E.κ :=
    E.gen1.padAncilla E.gen0.ancQubits E.gen0.computable_anc
  -- Take `t(λ) = 2 * λ * (p.eval λ)^2` parallel copies (polynomial in `λ`)
  let tPoly : Polynomial ℕ := Polynomial.C 2 * Polynomial.X * p ^ 2
  have ht_comp : ComputableInPolyTime tPoly.eval encUnary encUnary :=
    ComputableInPolyTime.unary_eval tPoly
  let Q0 := G0_pad.parallelCopies tPoly.eval ht_comp
  let Q1 := G1_pad.parallelCopies tPoly.eval ht_comp
  have hout : Q0.outQubits = Q1.outQubits := by
    funext lam; simp [Q0, Q1, G0_pad, G1_pad, KeyedQPTStateGenerator.parallelCopies,
      KeyedQPTStateGenerator.padAncilla, congrFun E.hout lam]
  have hanc : Q0.ancQubits = Q1.ancQubits := by
    funext lam; simp [Q0, Q1, G0_pad, G1_pad, KeyedQPTStateGenerator.parallelCopies,
      KeyedQPTStateGenerator.padAncilla, add_comm]
  let C : KeyedCanonicalQuantumCommitment E.κ := ⟨Q0, Q1, hout, hanc⟩
  have h0_eq : ∀ lam k,
      C.commitState false lam k =
        flatKroneckerPower (E.gen0.outputState lam k) (tPoly.eval lam) := by
    intro lam k
    simp only [KeyedCanonicalQuantumCommitment.commitState, Bool.false_eq_true, ↓reduceIte]
    change Q0.outputState lam k = _
    rw [G0_pad.outputState_parallelCopies tPoly.eval ht_comp lam k,
      E.gen0.outputState_padAncilla E.gen1.ancQubits E.gen1.computable_anc lam k]
    rfl
  have h1_eq : ∀ lam k',
      C.commitState true lam k' =
        flatKroneckerPower (Matrix.reindex
          (Equiv.arrowCongr (finCongr (congrFun E.hout lam).symm) (Equiv.refl Bool))
          (Equiv.arrowCongr (finCongr (congrFun E.hout lam).symm) (Equiv.refl Bool))
          (E.gen1.outputState lam k')) (tPoly.eval lam) := by
    intro lam k'
    simp only [KeyedCanonicalQuantumCommitment.commitState, ↓reduceIte]
    change Matrix.reindex _ _ (Q1.outputState lam k') = _
    rw [G1_pad.outputState_parallelCopies tPoly.eval ht_comp lam k',
      E.gen1.outputState_padAncilla E.gen0.ancQubits E.gen0.computable_anc lam k']
    exact flatKroneckerPower_reindex_finCongr (congrFun E.hout lam).symm (E.gen1.outputState lam k')
  refine ⟨C, ?_, ?_⟩
  · intro zDim ψ hψ U
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hfar
    let ν : ℕ → ℝ≥0 := fun lam =>
      if lam < N₀ then 1 else Real.toNNReal (Real.sqrt 2 * Real.exp (-(lam : ℝ) / 2))
    have hν_neg : Negligible ν := by
      have hgeom : Negligible fun lam : ℕ => (Real.toNNReal (Real.exp (-1 / 2))) ^ lam :=
        negligible_geometric (Real.toNNReal_lt_one.mpr (Real.exp_lt_one_iff.mpr (by norm_num)))
      have hscaled : Negligible fun lam : ℕ =>
          (2 : ℝ≥0) * (Real.toNNReal (Real.exp (-1 / 2))) ^ lam := by
        simpa using hgeom.polynomiallyBounded_mul (p := fun _ => 2) (by fun_prop)
      refine negligible_of_eventually_le hscaled
        (Filter.eventually_atTop.mpr ⟨N₀, fun lam hlam => ?_⟩)
      have hnot : ¬(lam < N₀) := by omega
      simp only [ν, hnot, ↓reduceIte]
      rw [← Real.toNNReal_pow (Real.exp_nonneg _), ← Real.exp_nat_mul]
      refine Real.toNNReal_le_iff_le_coe.mpr ?_
      have hsq2 : Real.sqrt 2 ≤ 2 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
      have hexp : -(lam : ℝ) / 2 = (lam : ℝ) * (-1 / 2) := by ring
      rw [NNReal.coe_mul, NNReal.coe_ofNat, Real.coe_toNNReal _ (Real.exp_nonneg _), hexp]
      exact mul_le_mul_of_nonneg_right hsq2 (Real.exp_nonneg _)
    refine ⟨ν, hν_neg, fun lam k k' => ?_⟩
    let ϕ₁ : EuclideanSpace ℂ
        ((Fin (C.gen0.outQubits lam) → Bool) × (Fin (C.gen0.ancQubits lam) → Bool)) :=
      WithLp.toLp 2 fun q =>
        (C.gen1.pureVec lam k').ofLp
          (q.1 ∘ finCongr (congrFun C.hout lam).symm, q.2 ∘ finCongr (congrFun C.hanc lam).symm)
    have hϕ₁_norm : ‖ϕ₁‖ = 1 := by
      have h1 := C.gen1.norm_pureVec lam k'
      have hsq : ‖ϕ₁‖ ^ 2 = ‖C.gen1.pureVec lam k'‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        exact Fintype.sum_equiv (Equiv.prodCongr
          (Equiv.arrowCongr (finCongr (congrFun C.hout lam)) (Equiv.refl Bool))
          (Equiv.arrowCongr (finCongr (congrFun C.hanc lam)) (Equiv.refl Bool))) _ _
          fun ⟨_, _⟩ => rfl
      rw [h1, one_pow] at hsq
      nlinarith [norm_nonneg ϕ₁]
    have hpt_ϕ₁ : Cslib.Quantum.partialTraceRight (pureState ϕ₁) = C.commitState true lam k' := by
      ext c₁ c₂
      simp only [Cslib.Quantum.partialTraceRight_apply, pureState_apply, ϕ₁,
        KeyedCanonicalQuantumCommitment.commitState, ↓reduceIte, Matrix.reindex_apply,
        Matrix.submatrix_apply, KeyedQPTStateGenerator.outputState]
      exact Fintype.sum_equiv
        (Equiv.arrowCongr (finCongr (congrFun C.hanc lam)) (Equiv.refl Bool)) _ _ fun _ => rfl
    have huhl := honestBindingNorm_le_rootFidelity (ϕ₀ := C.gen0.pureVec lam k) hϕ₁_norm (hψ lam)
      (U lam)
    rw [hpt_ϕ₁] at huhl
    change honestBindingNorm (C.gen0.pureVec lam k) ϕ₁ (ψ lam) (U lam) ≤ (ν lam : ℝ)
    by_cases hlt : lam < N₀
    · simp only [ν, hlt, ↓reduceIte, NNReal.coe_one]
      have hdens0 : IsDensityMatrix
          (Cslib.Quantum.partialTraceRight (pureState (C.gen0.pureVec lam k))) :=
        C.gen0.isDensityMatrix_outputState lam k
      have hdens1 : IsDensityMatrix (C.commitState true lam k') :=
        isDensityMatrix_reindex _ (C.gen1.isDensityMatrix_outputState lam k')
      exact huhl.trans (rootFidelity_le_one hdens0 hdens1)
    · simp only [ν, hlt, ↓reduceIte]
      have hge : N₀ ≤ lam := by omega
      have hbase := hN₀ lam hge k k'
      let σ₀ := E.gen0.outputState lam k
      let σ₁ := Matrix.reindex
        (Equiv.arrowCongr (finCongr (congrFun E.hout lam).symm) (Equiv.refl Bool))
        (Equiv.arrowCongr (finCongr (congrFun E.hout lam).symm) (Equiv.refl Bool))
        (E.gen1.outputState lam k')
      have hσ₀_dens : IsDensityMatrix σ₀ := E.gen0.isDensityMatrix_outputState lam k
      have hσ₁_dens : IsDensityMatrix σ₁ :=
        isDensityMatrix_reindex _ (E.gen1.isDensityMatrix_outputState lam k')
      have h0_cur : Cslib.Quantum.partialTraceRight (pureState (C.gen0.pureVec lam k)) =
          flatKroneckerPower σ₀ (tPoly.eval lam) := h0_eq lam k
      have h1_cur : C.commitState true lam k' = flatKroneckerPower σ₁ (tPoly.eval lam) :=
        h1_eq lam k'
      rw [h0_cur, h1_cur] at huhl
      have hΔ_pow : 1 - Real.exp (-(lam : ℝ)) ≤
          traceDistance (flatKroneckerPower σ₀ (tPoly.eval lam))
            (flatKroneckerPower σ₁ (tPoly.eval lam)) := by
        rw [traceDistance_flatKroneckerPower]
        have hhh := traceDistance_kroneckerPower_ge hσ₀_dens hσ₁_dens (tPoly.eval lam)
        refine le_trans ?_ hhh
        have ht_val : ((tPoly.eval lam : ℕ) : ℝ) =
            2 * (lam : ℝ) * ((p.eval lam : ℕ) : ℝ) ^ 2 := by
          have ht_nat : tPoly.eval lam = 2 * lam * (p.eval lam) ^ 2 := by
            simp [tPoly, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
          rw [ht_nat]; push_cast; ring
        have hp_r : (0 : ℝ) < ((p.eval lam : ℕ) : ℝ) := Nat.cast_pos.mpr (hp_pos lam)
        have hΔ_sq : (((p.eval lam : ℕ) : ℝ) ^ 2)⁻¹ ≤ traceDistance σ₀ σ₁ ^ 2 := by
          have h1 := mul_le_mul hbase hbase (inv_nonneg.mpr hp_r.le) (traceDistance_nonneg _ _)
          rw [← mul_inv, ← sq, ← sq] at h1
          exact h1
        have hexp_le : (lam : ℝ) ≤ ((tPoly.eval lam : ℕ) : ℝ) * traceDistance σ₀ σ₁ ^ 2 / 2 := by
          rw [ht_val]
          have hmul := mul_le_mul_of_nonneg_left hΔ_sq (mul_nonneg (Nat.cast_nonneg lam)
            (sq_nonneg ((p.eval lam : ℕ) : ℝ)))
          have hsimp : (lam : ℝ) * ((p.eval lam : ℕ) : ℝ) ^ 2 *
              (((p.eval lam : ℕ) : ℝ) ^ 2)⁻¹ = (lam : ℝ) := by
            field_simp [hp_r.ne']
          linarith
        have hmon : Real.exp (-((tPoly.eval lam : ℕ) : ℝ) * traceDistance σ₀ σ₁ ^ 2 / 2) ≤
            Real.exp (-(lam : ℝ)) :=
          Real.exp_le_exp.mpr (by linarith)
        linarith
      have hrf_le := rootFidelity_le_sqrt_one_sub_traceDistance_sq
        (isDensityMatrix_flatKroneckerPower hσ₀_dens (tPoly.eval lam))
        (isDensityMatrix_flatKroneckerPower hσ₁_dens (tPoly.eval lam))
      have hsqrt_le : Real.sqrt (1 - traceDistance (flatKroneckerPower σ₀ (tPoly.eval lam))
          (flatKroneckerPower σ₁ (tPoly.eval lam)) ^ 2) ≤
          Real.sqrt 2 * Real.exp (-(lam : ℝ) / 2) := by
        have h1_sub : 1 - traceDistance (flatKroneckerPower σ₀ (tPoly.eval lam))
            (flatKroneckerPower σ₁ (tPoly.eval lam)) ^ 2 ≤ 2 * Real.exp (-(lam : ℝ)) := by
          have hΔ_nn : 0 ≤ 1 - Real.exp (-(lam : ℝ)) := by
            have : Real.exp (-(lam : ℝ)) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by linarith [Nat.cast_nonneg (α := ℝ) lam])
            linarith
          have hsq_ge : (1 - Real.exp (-(lam : ℝ))) ^ 2 ≤
              traceDistance (flatKroneckerPower σ₀ (tPoly.eval lam))
                (flatKroneckerPower σ₁ (tPoly.eval lam)) ^ 2 := by
            nlinarith
          nlinarith [sq_nonneg (Real.exp (-(lam : ℝ)))]
        calc
          Real.sqrt (1 - traceDistance (flatKroneckerPower σ₀ (tPoly.eval lam))
              (flatKroneckerPower σ₁ (tPoly.eval lam)) ^ 2)
            ≤ Real.sqrt (2 * Real.exp (-(lam : ℝ))) := Real.sqrt_le_sqrt h1_sub
          _ = Real.sqrt 2 * Real.sqrt (Real.exp (-(lam : ℝ))) := Real.sqrt_mul (by norm_num) _
          _ = Real.sqrt 2 * Real.exp (-(lam : ℝ) / 2) := by rw [← Real.exp_half]
      rw [Real.coe_toNNReal _ (mul_nonneg (Real.sqrt_nonneg 2) (Real.exp_nonneg _))]
      exact huhl.trans (hrf_le.trans hsqrt_le)
  · -- Part 2: Keyed computational hiding (Eq. 4) from `E.comp_ind.parallelCopies tPoly`
    intro m D
    exact (E.comp_ind.parallelCopies tPoly m D).congr' (Filter.Eventually.of_forall fun lam => by
      dsimp only; simp_rw [h0_eq, h1_eq]; rfl)

end EFIAndEPFI

end Papers.arxiv_2504_15025
