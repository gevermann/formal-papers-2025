module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisa Bäumer, David Sutter, Stefan Woerner,
   "Approximate Quantum Fourier Transform in Logarithmic Depth on a Line", arXiv:2504.20832,
   https://arxiv.org/abs/2504.20832. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
public import CslibFrontier.Computability.Circuit.Quantum.Parallel
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.Sign
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.PolarDecomposition
public import CslibFrontier.Foundations.Quantum.Bipartite
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.Fourier
public import CslibFrontier.Foundations.Quantum.HadamardTransform
public import CslibFrontier.Foundations.Quantum.Register
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Foundations.Data.ZMod.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Approximate QFT in Logarithmic Depth on a Line

This module establishes the canonical mathematical carriers, exact quantum operations, distance
measures, input state sets, and 1D nearest-neighbor unitary and dynamic quantum circuit models
for the formalization of Elisa Bäumer, David Sutter, and Stefan Woerner,
*"Approximate Quantum Fourier Transform in Logarithmic Depth on a Line"* (`arXiv:2504.20832`).

All quantum states, unitaries, circuits, and density matrices reuse canonical `CslibFrontier`
and `Mathlib` carriers (`Cslib.Quantum.Qubits`, `Cslib.Quantum.Circuit`, `Cslib.Quantum.qft`,
`Cslib.Quantum.IsDensityMatrix`, `Matrix.traceNorm`, `Matrix.Norms.L2Operator`).

## Main definitions

* `bitsEquivZMod`, `bitRev`, `meshedEquiv`: binary encoding and meshed 1D register layouts.
* `fourierState`, `qftOnQubits`, `qftAB`, `qfsAB`, `fpeAB`, `fpeBarAB`, `addAB`: exact
  quantum Fourier states and `2n`-qubit unitary operations (`eq_QFT_def`, `eq_QFS`, `eq_FPE`,
  `eq_ADD_def`, `eq:backwardqft`).
* `unitaryChannel`, `diamondDist`, `stateDist`, `stateSetS`, `uniformStateSetS`,
  `uniformStateSetT`, `uniformStateSetTBar`: distance measures (`eq_distances`, `eq_set_S`,
  `eq_S_uni`, `eq_T_uni`).
* `LineGate`, `LineLayer`, `LineCircuit`: layered 1D nearest-neighbor unitary circuits compiling
  directly to `Cslib.Quantum.Circuit`.
* `DynamicLineCircuit`, `DynamicLineCircuit.depth`, `DynamicLineCircuit.applyChannelExt`,
  `DynamicLineCircuit.ImplementsUnitary`: layered 1D nearest-neighbor dynamic circuits with
  mid-circuit computational-basis measurements and classical feed-forward.
-/

public section

namespace Papers.arxiv_2504_20832

open Matrix Finset Cslib.Quantum
open scoped Kronecker ComplexOrder Matrix.Norms.L2Operator

/-! ### Binary Encoding, Bit Reversal, and Meshed Register Layouts -/

/-- Canonical equivalence between `n`-bit strings and `ZMod (2 ^ n)` via `Cslib.BitString.equivFin`.
Bit `i` has weight `2 ^ i`. -/
@[expose] noncomputable def bitsEquivZMod (n : ℕ) : (Fin n → Bool) ≃ ZMod (2 ^ n) :=
  (Cslib.BitString.equivFin n).trans (ZMod.finEquiv (2 ^ n)).toEquiv

theorem val_bitsEquivZMod (n : ℕ) (x : Fin n → Bool) :
    (bitsEquivZMod n x).val = (Cslib.BitString.equivFin n x : ℕ) := by
  exact ZMod.val_finEquiv (Cslib.BitString.equivFin n x)

theorem val_bitsEquivZMod_eq_sum (n : ℕ) (x : Fin n → Bool) :
    (bitsEquivZMod n x).val = ∑ i : Fin n, (x i).toNat * 2 ^ (i : ℕ) := by
  rw [val_bitsEquivZMod, Cslib.BitString.val_equivFin_eq_sum]

theorem bitsEquivZMod_false (n : ℕ) : bitsEquivZMod n (fun _ => false) = 0 := by
  apply ZMod.val_injective
  rw [val_bitsEquivZMod, Cslib.BitString.val_equivFin_false, ZMod.val_zero]

/-- Reversal of an `n`-bit string: bit `i` becomes bit `n - 1 - i`. -/
@[expose] def bitRev (n : ℕ) : Equiv.Perm (Fin n → Bool) :=
  Equiv.arrowCongr Fin.revPerm (Equiv.refl Bool)

theorem bitRev_apply (n : ℕ) (x : Fin n → Bool) (i : Fin n) : bitRev n x i = x i.rev := by rfl

theorem bitRev_involutive (n : ℕ) : Function.Involutive (bitRev n) := by
  intro x; funext i; simp [bitRev_apply]

theorem bitRev_symm (n : ℕ) : (bitRev n).symm = bitRev n := by
  ext x i; simp [bitRev, Equiv.arrowCongr]

theorem bitRev_false (n : ℕ) : bitRev n (fun _ => false) = fun _ => false := by rfl

/-- Unitary permutation matrix performing bit reversal on `n` qubits. -/
noncomputable def bitRevUnitary (n : ℕ) : unitaryGroup (Fin n → Bool) ℂ :=
  Gate.ofPerm (bitRev n)

theorem bitRevUnitary_apply (n : ℕ) (y x : Fin n → Bool) :
    (bitRevUnitary n : Matrix _ _ ℂ) y x = if y = bitRev n x then 1 else 0 :=
  Gate.ofPerm_apply (bitRev n) y x

/-- Physical wire of bit `ℓ` of register `A` on the meshed `2n`-qubit line
`[A_{n-1}, B_0, A_{n-2}, B_1, ..., A_0, B_{n-1}]`. -/
@[expose] def aWire (n : ℕ) : Fin n ↪ Fin (2 * n) where
  toFun ℓ := ⟨2 * (n - 1 - ℓ.val), by omega⟩
  inj' a b h := by
    simp only [Fin.mk.injEq] at h
    exact Fin.ext (by omega)

/-- Physical wire of bit `m` of register `B` on the meshed `2n`-qubit line
`[A_{n-1}, B_0, A_{n-2}, B_1, ..., A_0, B_{n-1}]`. -/
@[expose] def bWire (n : ℕ) : Fin n ↪ Fin (2 * n) where
  toFun m := ⟨2 * m.val + 1, by omega⟩
  inj' a b h := by
    simp only [Fin.mk.injEq] at h
    exact Fin.ext (by omega)

@[simp] theorem aWire_val (n : ℕ) (ℓ : Fin n) : (aWire n ℓ : ℕ) = 2 * (n - 1 - ℓ.val) := by rfl

@[simp] theorem bWire_val (n : ℕ) (m : Fin n) : (bWire n m : ℕ) = 2 * m.val + 1 := by rfl

theorem aWire_ne_bWire (n : ℕ) (ℓ m : Fin n) : aWire n ℓ ≠ bWire n m := by
  intro h
  have hval : (aWire n ℓ : ℕ) = (bWire n m : ℕ) := congrArg Fin.val h
  rw [aWire_val, bWire_val] at hval
  omega

/-- Meshed `2n`-qubit layout equivalence between physical bit strings `Fin (2 * n) → Bool` and
register pairs `(A, B) : (Fin n → Bool) × (Fin n → Bool)`, with register `A` placed in opposite
direction to register `B` on even/odd wires (`[A_{n-1}, B_0, ..., A_0, B_{n-1}]`). -/
@[expose] def meshedEquiv (n : ℕ) :
    (Fin (2 * n) → Bool) ≃ (Fin n → Bool) × (Fin n → Bool) where
  toFun x := (fun ℓ => x (aWire n ℓ), fun m => x (bWire n m))
  invFun p q :=
    if h : q.val % 2 = 0 then
      p.1 ⟨n - 1 - q.val / 2, by omega⟩
    else
      p.2 ⟨q.val / 2, by omega⟩
  left_inv x := by
    funext q
    by_cases h : q.val % 2 = 0
    · simp only [h, ↓reduceDIte]
      have hq : aWire n ⟨n - 1 - q.val / 2, by omega⟩ = q := by
        apply Fin.ext
        rw [aWire_val]
        dsimp only
        omega
      rw [hq]
    · simp only [h, ↓reduceDIte]
      have hq : bWire n ⟨q.val / 2, by omega⟩ = q := by
        apply Fin.ext
        rw [bWire_val]
        dsimp only
        omega
      rw [hq]
  right_inv p := by
    apply Prod.ext
    · funext ℓ
      have heven : (aWire n ℓ : ℕ) % 2 = 0 := by rw [aWire_val]; omega
      simp only [heven, ↓reduceDIte]
      have hidx : (⟨n - 1 - (aWire n ℓ : ℕ) / 2, by omega⟩ : Fin n) = ℓ := by
        apply Fin.ext
        dsimp only
        rw [aWire_val]
        omega
      rw [hidx]
    · funext m
      have hodd : (bWire n m : ℕ) % 2 ≠ 0 := by rw [bWire_val]; omega
      simp only [hodd, ↓reduceDIte]
      have hidx : (⟨(bWire n m : ℕ) / 2, by omega⟩ : Fin n) = m := by
        apply Fin.ext
        dsimp only
        rw [bWire_val]
        omega
      rw [hidx]

theorem meshedEquiv_fst (n : ℕ) (x : Fin (2 * n) → Bool) (ℓ : Fin n) :
    (meshedEquiv n x).1 ℓ = x (aWire n ℓ) := by
  rfl

theorem meshedEquiv_snd (n : ℕ) (x : Fin (2 * n) → Bool) (m : Fin n) :
    (meshedEquiv n x).2 m = x (bWire n m) := by
  rfl

theorem meshedEquiv_symm_aWire (n : ℕ) (a b : Fin n → Bool) (ℓ : Fin n) :
    (meshedEquiv n).symm (a, b) (aWire n ℓ) = a ℓ :=
  congrFun (congrArg Prod.fst ((meshedEquiv n).apply_symm_apply (a, b))) ℓ

theorem meshedEquiv_symm_bWire (n : ℕ) (a b : Fin n → Bool) (m : Fin n) :
    (meshedEquiv n).symm (a, b) (bWire n m) = b m :=
  congrFun (congrArg Prod.snd ((meshedEquiv n).apply_symm_apply (a, b))) m

/-- Reindexing a unitary matrix along a basis equivalence `e : ι ≃ κ`. -/
noncomputable def reindexUnitary {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (e : ι ≃ κ) (U : unitaryGroup κ ℂ) : unitaryGroup ι ℂ :=
  ⟨(U : Matrix κ κ ℂ).submatrix e e, Matrix.submatrix_equiv_mem_unitary.mpr U.2⟩

theorem reindexUnitary_apply {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (e : ι ≃ κ) (U : unitaryGroup κ ℂ) (y x : ι) :
    (reindexUnitary e U : Matrix ι ι ℂ) y x = (U : Matrix κ κ ℂ) (e y) (e x) := by
  rfl

theorem reindexUnitary_mul {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (e : ι ≃ κ) (U V : unitaryGroup κ ℂ) :
    reindexUnitary e (U * V) = reindexUnitary e U * reindexUnitary e V := by
  apply Subtype.ext
  change ((U : Matrix κ κ ℂ) * (V : Matrix κ κ ℂ)).submatrix e e =
    (U : Matrix κ κ ℂ).submatrix e e * (V : Matrix κ κ ℂ).submatrix e e
  exact (Matrix.submatrix_mul_equiv (U : Matrix κ κ ℂ) (V : Matrix κ κ ℂ) e e e).symm

theorem reindexUnitary_one {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (e : ι ≃ κ) :
    reindexUnitary e (1 : unitaryGroup κ ℂ) = 1 := by
  apply Subtype.ext
  exact Matrix.submatrix_one_equiv e

theorem reindexUnitary_star {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (e : ι ≃ κ) (U : unitaryGroup κ ℂ) :
    reindexUnitary e (star U) = star (reindexUnitary e U) := by
  apply Subtype.ext
  ext y x
  simp [reindexUnitary_apply, Matrix.star_apply]

/-! ### Exact Quantum Fourier States and `2n`-Qubit Operations -/

/-- The exact quantum Fourier transform unitary on `n` qubits, obtained by reindexing
`Cslib.Quantum.qft (2 ^ n)` along `bitsEquivZMod n`. -/
noncomputable def qftOnQubits (n : ℕ) : unitaryGroup (Fin n → Bool) ℂ :=
  reindexUnitary (bitsEquivZMod n) (Cslib.Quantum.qft (2 ^ n))

theorem qftOnQubits_apply (n : ℕ) (k j : Fin n → Bool) :
    (qftOnQubits n : Matrix _ _ ℂ) k j =
      (((Real.sqrt (2 ^ n : ℕ))⁻¹ : ℝ) : ℂ) *
        ZMod.stdAddChar (bitsEquivZMod n k * bitsEquivZMod n j) := by
  rw [qftOnQubits, reindexUnitary_apply, Cslib.Quantum.qft_apply]

/-- The quantum Fourier basis state `|φ(j)⟩ = N^{-1/2} ∑_k ω_N^{jk} |k⟩` on `n` qubits
(`arXiv:2504.20832`, Section 1.1). -/
noncomputable def fourierState (n : ℕ) (j : ZMod (2 ^ n)) : Qubits n :=
  unitaryEquiv (qftOnQubits n) (ket ((bitsEquivZMod n).symm j))

theorem fourierState_eq_qft (n : ℕ) (j : ZMod (2 ^ n)) :
    fourierState n j = unitaryEquiv (qftOnQubits n) (ket ((bitsEquivZMod n).symm j)) := by
  rfl

theorem fourierState_apply (n : ℕ) (j : ZMod (2 ^ n)) (k : Fin n → Bool) :
    (fourierState n j).ofLp k =
      (((Real.sqrt (2 ^ n : ℕ))⁻¹ : ℝ) : ℂ) * ZMod.stdAddChar (bitsEquivZMod n k * j) := by
  rw [fourierState, unitaryEquiv_apply, mulVec, dotProduct]
  rw [Finset.sum_eq_single ((bitsEquivZMod n).symm j)]
  · simp [qftOnQubits_apply]
  · intro b _ hb
    simp [ket_apply, hb]
  · simp

theorem fourierState_apply_exp (n : ℕ) (j : ZMod (2 ^ n)) (k : Fin n → Bool) :
    (fourierState n j).ofLp k =
      Complex.exp (2 * Real.pi * Complex.I * (bitsEquivZMod n k).val * j.val / (2 ^ n : ℕ)) /
        Real.sqrt (2 ^ n : ℕ) := by
  rw [fourierState_apply]
  have h := Cslib.Quantum.qft_apply_eq_exp (N := 2 ^ n) (bitsEquivZMod n k) j
  rw [Cslib.Quantum.qft_apply] at h
  exact h

theorem norm_fourierState (n : ℕ) (j : ZMod (2 ^ n)) : ‖fourierState n j‖ = 1 := by
  rw [fourierState, LinearIsometryEquiv.norm_map, norm_ket]

theorem inner_fourierState (n : ℕ) (j l : ZMod (2 ^ n)) :
    inner ℂ (fourierState n j) (fourierState n l) = if j = l then 1 else 0 := by
  rw [fourierState, fourierState, LinearIsometryEquiv.inner_map_map]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, ket_apply, Pi.star_apply,
    ite_mul, zero_mul]
  rw [Finset.sum_eq_single ((bitsEquivZMod n).symm l)]
  · by_cases h : j = l
    · subst h; simp
    · simp [h, Ne.symm h]
  · intro x _ hx; simp [hx]
  · simp

/-- Exact QFT unitary on `n` qubits with output qubit order reversed, matching
`arXiv:2504.20832`, Section 1.1 (`eq_QFT_def`, "the resulting order of qubits in `A` is
reversed"). -/
noncomputable def qftReversedOnQubits (n : ℕ) : unitaryGroup (Fin n → Bool) ℂ :=
  bitRevUnitary n * qftOnQubits n

theorem qftReversedOnQubits_eq_mul (n : ℕ) :
    qftReversedOnQubits n = bitRevUnitary n * qftOnQubits n := by
  rfl

/-- The exact `2n`-qubit QFT unitary `QFT_AB` on the meshed 1D line (`eq_QFT_def`), acting as
`QFT_A` (with output order reversed) on register `A` and identity on register `B`. -/
noncomputable def qftAB (n : ℕ) : unitaryGroup (Fin (2 * n) → Bool) ℂ :=
  reindexUnitary (meshedEquiv n) (onFirst (qftReversedOnQubits n))

theorem qftAB_eq_reindex (n : ℕ) :
    qftAB n = reindexUnitary (meshedEquiv n) (onFirst (qftReversedOnQubits n)) := by
  rfl

/-- The exact `2n`-qubit Quantum Fourier State computation unitary `QFS_AB` on the meshed 1D line
(`eq_QFS`), diagonal in the computational basis with phase `ω_N^{jk}` on `|j⟩_A |k⟩_B`. -/
noncomputable def qfsAB (n : ℕ) : unitaryGroup (Fin (2 * n) → Bool) ℂ :=
  ⟨Matrix.diagonal fun x =>
      ZMod.stdAddChar (bitsEquivZMod n (meshedEquiv n x).1 *
        bitsEquivZMod n (meshedEquiv n x).2), by
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1 with x : 1
    simp only [Pi.star_apply, Complex.star_def]
    rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, add_neg_cancel,
      AddChar.map_zero_eq_one]⟩

theorem qfsAB_apply (n : ℕ) (y x : Fin (2 * n) → Bool) :
    (qfsAB n : Matrix _ _ ℂ) y x =
      if y = x then
        ZMod.stdAddChar (bitsEquivZMod n (meshedEquiv n x).1 *
          bitsEquivZMod n (meshedEquiv n x).2)
      else 0 := by
  by_cases h : y = x
  · subst h; simp [qfsAB]
  · simp [qfsAB, h]

/-- Unitary permutation matrix on an arbitrary finite basis `ι` induced by `σ : Equiv.Perm ι`. -/
noncomputable def permUnitary {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι) :
    unitaryGroup ι ℂ :=
  ⟨Matrix.of fun y x => if y = σ x then 1 else 0, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single (σ.symm y)]
    · have h1 : σ (σ.symm y) = y := σ.apply_symm_apply y
      rw [h1]
      by_cases hyx : y = x
      · subst hyx; simp
      · have hne : x ≠ y := Ne.symm hyx
        simp [hyx, hne]
    · intro z _ hz
      have hne : y ≠ σ z := fun h => hz (by rw [h, Equiv.symm_apply_apply])
      simp [hne]
    · simp⟩

theorem permUnitary_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι) (y x : ι) :
    (permUnitary σ : Matrix ι ι ℂ) y x = if y = σ x then 1 else 0 := by
  rfl

/-- Classical bitwise XOR unitary `|b⟩_A |j⟩_B ↦ |b ⊕ j⟩_A |j⟩_B` on `(Fin n → Bool)²`. -/
noncomputable def xorBtoA (n : ℕ) : unitaryGroup ((Fin n → Bool) × (Fin n → Bool)) ℂ :=
  permUnitary
    { toFun := fun p => (fun i => p.1 i ^^ p.2 i, p.2)
      invFun := fun p => (fun i => p.1 i ^^ p.2 i, p.2)
      left_inv := fun ⟨a, b⟩ => Prod.ext (funext fun i => by simp) rfl
      right_inv := fun ⟨a, b⟩ => Prod.ext (funext fun i => by simp) rfl }

theorem xorBtoA_apply (n : ℕ) (y x : (Fin n → Bool) × (Fin n → Bool)) :
    (xorBtoA n : Matrix _ _ ℂ) y x =
      if y.1 = (fun i => x.1 i ^^ x.2 i) ∧ y.2 = x.2 then 1 else 0 := by
  rw [xorBtoA, permUnitary_apply]
  exact if_congr Prod.ext_iff rfl rfl

/-- The exact `2n`-qubit Fourier Phase Estimation unitary `FPE_AB` on the meshed 1D line
(`eq_FPE`), performing `|b⟩_A |φ(j)⟩_B ↦ |b ⊕ j⟩_A |φ(j)⟩_B`. -/
noncomputable def fpeAB (n : ℕ) : unitaryGroup (Fin (2 * n) → Bool) ℂ :=
  reindexUnitary (meshedEquiv n)
    (onSecond (qftOnQubits n) * xorBtoA n * onSecond (star (qftOnQubits n)))

theorem fpeAB_eq_reindex (n : ℕ) :
    fpeAB n = reindexUnitary (meshedEquiv n)
      (onSecond (qftOnQubits n) * xorBtoA n * onSecond (star (qftOnQubits n))) := by
  rfl

/-- The conjugate FPE unitary `FPĒ_AB` from Section 3 (`eq:backwardqft`), performing
`|b⟩_A |φ(-j)⟩_B ↦ |b ⊕ j⟩_A |φ(-j)⟩_B`. -/
noncomputable def fpeBarAB (n : ℕ) : unitaryGroup (Fin (2 * n) → Bool) ℂ :=
  reindexUnitary (meshedEquiv n)
    (onSecond (star (qftOnQubits n)) * xorBtoA n * onSecond (qftOnQubits n))

theorem fpeBarAB_eq_reindex (n : ℕ) :
    fpeBarAB n = reindexUnitary (meshedEquiv n)
      (onSecond (star (qftOnQubits n)) * xorBtoA n * onSecond (qftOnQubits n)) := by
  rfl

/-- The exact `2n`-qubit modular quantum adder unitary `ADD` (`eq_ADD_def`), performing
`|b⟩_A |c⟩_B ↦ |b + c mod 2^n⟩_A |c⟩_B` on `(Fin n → Bool) × (Fin n → Bool)`. -/
noncomputable def addPair (n : ℕ) : unitaryGroup ((Fin n → Bool) × (Fin n → Bool)) ℂ :=
  permUnitary
    { toFun := fun p =>
        ((bitsEquivZMod n).symm (bitsEquivZMod n p.1 + bitsEquivZMod n p.2), p.2)
      invFun := fun p =>
        ((bitsEquivZMod n).symm (bitsEquivZMod n p.1 - bitsEquivZMod n p.2), p.2)
      left_inv := fun ⟨a, b⟩ => by simp
      right_inv := fun ⟨a, b⟩ => by simp }

theorem addPair_apply (n : ℕ) (y x : (Fin n → Bool) × (Fin n → Bool)) :
    (addPair n : Matrix _ _ ℂ) y x =
      if y.1 = (bitsEquivZMod n).symm (bitsEquivZMod n x.1 + bitsEquivZMod n x.2) ∧
          y.2 = x.2 then 1 else 0 := by
  rw [addPair, permUnitary_apply]
  exact if_congr Prod.ext_iff rfl rfl

/-- The exact `2n`-qubit modular quantum adder unitary `ADD_AB` on the meshed 1D line. -/
noncomputable def addAB (n : ℕ) : unitaryGroup (Fin (2 * n) → Bool) ℂ :=
  reindexUnitary (meshedEquiv n) (addPair n)

/-- The adjacent-pair register SWAP unitary on the meshed `2n`-qubit line, swapping each pair
`(2s, 2s + 1)` (`A_{n-1-s} ↔ B_s`), which sends `|a⟩_A |b⟩_B ↦ |bitRev b⟩_A |bitRev a⟩_B`. -/
noncomputable def swapAB (n : ℕ) : unitaryGroup (Fin (2 * n) → Bool) ℂ :=
  reindexUnitary (meshedEquiv n)
    (permUnitary
      ((Equiv.prodComm (Fin n → Bool) (Fin n → Bool)).trans
        (Equiv.prodCongr (bitRev n) (bitRev n))))

theorem swapAB_apply (n : ℕ) (y x : Fin (2 * n) → Bool) :
    (swapAB n : Matrix _ _ ℂ) y x =
      if (meshedEquiv n y).1 = bitRev n (meshedEquiv n x).2 ∧
          (meshedEquiv n y).2 = bitRev n (meshedEquiv n x).1 then 1 else 0 := by
  rw [swapAB, reindexUnitary_apply, permUnitary_apply]
  exact if_congr Prod.ext_iff rfl rfl

/-- Tensor product of Hadamard gates on `n` qubits: `H^{⊗ n} |x⟩ = 2^{-n/2} ∑_z (-1)^{x·z} |z⟩`. -/
noncomputable def hadamardN (n : ℕ) : unitaryGroup (Fin n → Bool) ℂ :=
  ⟨Matrix.of fun y x =>
      (((Real.sqrt (2 ^ n : ℕ))⁻¹ : ℝ) : ℂ) *
        ((Cslib.BitString.signVal (x ⬝ᵥ y) : ℝ) : ℂ), by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    let hhad := Cslib.Quantum.hadamardTransform (K := Fin n) (ι := Fin n → Bool) (R := Unit)
      (Equiv.prodPUnit (Fin n → Bool)).symm
    have hcol : ∀ a : Fin n → Bool,
        hhad (ket a) = WithLp.toLp 2 (fun z =>
          (((Real.sqrt (2 ^ n : ℕ))⁻¹ : ℝ) : ℂ) *
            ((Cslib.BitString.signVal (a ⬝ᵥ z) : ℝ) : ℂ)) := by
      intro a
      ext z
      rw [Cslib.Quantum.hadamardTransform_ket]
      simp [Fintype.card_fin]
    have hinn : inner ℂ (hhad (ket x)) (hhad (ket y)) = if y = x then 1 else 0 := by
      rw [hhad.inner_map_map]
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, ket_apply, Pi.star_apply,
        ite_mul, zero_mul]
      rw [Finset.sum_eq_single y]
      · by_cases h : y = x
        · subst h; simp
        · simp [h]
      · intro z _ hz; simp [hz]
      · simp
    rw [hcol x, hcol y, EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at hinn
    rw [← hinn]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [Matrix.star_apply, Matrix.of_apply, Pi.star_apply]
    have hcomm : ∀ u v : Fin n → Bool, u ⬝ᵥ v = v ⬝ᵥ u := fun u v => dotProduct_comm u v
    rw [hcomm z y, hcomm z x]⟩

theorem hadamardN_apply (n : ℕ) (y x : Fin n → Bool) :
    (hadamardN n : Matrix _ _ ℂ) y x =
      (((Real.sqrt (2 ^ n : ℕ))⁻¹ : ℝ) : ℂ) *
        ((Cslib.BitString.signVal (x ⬝ᵥ y) : ℝ) : ℂ) := by
  rfl

theorem hadamardN_ket_zero (n : ℕ) :
    unitaryEquiv (hadamardN n) (ket (fun _ => false)) = fourierState n 0 := by
  ext k
  rw [unitaryEquiv_apply, mulVec, dotProduct, fourierState_apply]
  rw [Finset.sum_eq_single (fun _ => false)]
  · have hdot : (fun _ : Fin n => false) ⬝ᵥ k = false := by
      change ∑ i : Fin n, (0 : Bool) * k i = 0
      simp
    simp [hadamardN_apply, Cslib.BitString.signVal, hdot]
  · intro x _ hx; simp [ket_apply, hx]
  · simp

/-- `I_A ⊗ H_B^{⊗ n}` on the meshed `2n`-qubit line. -/
noncomputable def hadamardOnB (n : ℕ) : unitaryGroup (Fin (2 * n) → Bool) ℂ :=
  reindexUnitary (meshedEquiv n) (onSecond (hadamardN n))

theorem hadamardOnB_eq_reindex (n : ℕ) :
    hadamardOnB n = reindexUnitary (meshedEquiv n) (onSecond (hadamardN n)) := by
  rfl

/-! ### Distance Measures and Input State Sets (`eq_distances`, `eq_set_S`, `eq_S_uni`,
`eq_T_uni`) -/

/-- The unitary quantum channel `ρ ↦ U ρ Uᴴ` associated with a unitary matrix `U`. -/
noncomputable def unitaryChannel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : unitaryGroup ι ℂ) (ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (U : Matrix ι ι ℂ) * ρ * (U : Matrix ι ι ℂ)ᴴ

theorem unitaryChannel_eq_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : unitaryGroup ι ℂ) (ρ : Matrix ι ι ℂ) :
    unitaryChannel U ρ = (U : Matrix ι ι ℂ) * ρ * (U : Matrix ι ι ℂ)ᴴ := by
  rfl

/-- The diamond-norm distance `dist_◇(U, V) = ½ sup_{ρ ∈ S(H_{AE})} ‖((U - V) ⊗ I_E)(ρ)‖₁`
between two unitary channels on `ℂ^ι` with reference system `E` (`eq_distances`, L421-422). -/
noncomputable def diamondDist {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype E] [DecidableEq E] (U V : unitaryGroup ι ℂ) : ℝ :=
  (1 / 2 : ℝ) * sSup { r : ℝ | ∃ ρ : Matrix (ι × E) (ι × E) ℂ,
    IsDensityMatrix ρ ∧
      r = (unitaryChannel (onFirst (κ := E) U) ρ -
        unitaryChannel (onFirst (κ := E) V) ρ).traceNorm }

theorem diamondDist_eq_half_sSup {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype E] [DecidableEq E] (U V : unitaryGroup ι ℂ) :
    diamondDist (E := E) U V =
      (1 / 2 : ℝ) * sSup { r : ℝ | ∃ ρ : Matrix (ι × E) (ι × E) ℂ,
        IsDensityMatrix ρ ∧
          r = (unitaryChannel (onFirst (κ := E) U) ρ -
            unitaryChannel (onFirst (κ := E) V) ρ).traceNorm } := by
  rfl

/-- The restricted state-space distance
`dist_R(U, V) = sup_{ψ ∈ R} ‖((U - V) ⊗ I_E) ψ‖₂` (`arXiv:2504.20832`, Section 2.1, L435). -/
noncomputable def stateDist {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype E] [DecidableEq E]
    (R : Set (EuclideanSpace ℂ (ι × E))) (U V : unitaryGroup ι ℂ) : ℝ :=
  sSup { r : ℝ | ∃ ψ ∈ R,
    r = ‖unitaryEquiv (onFirst (κ := E) U) ψ - unitaryEquiv (onFirst (κ := E) V) ψ‖ }

theorem stateDist_eq_sSup {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype E] [DecidableEq E]
    (R : Set (EuclideanSpace ℂ (ι × E))) (U V : unitaryGroup ι ℂ) :
    stateDist R U V = sSup { r : ℝ | ∃ ψ ∈ R,
      r = ‖unitaryEquiv (onFirst (κ := E) U) ψ - unitaryEquiv (onFirst (κ := E) V) ψ‖ } := by
  rfl

/-- Predicate asserting register `B` is initialized in `|0⟩_B` for a tripartite state on
`(AB) × E`. -/
@[expose] def regZeroB (n : ℕ) {E : Type*} (ψ : EuclideanSpace ℂ ((Fin (2 * n) → Bool) × E)) :
    Prop :=
  ∀ x : Fin (2 * n) → Bool, ∀ m : E,
    (meshedEquiv n x).2 ≠ (fun _ => false) → ψ.ofLp (x, m) = 0

/-- The set `S` of normalized tripartite pure states `|ψ⟩_{ABE} = ∑_{j,m} α_{j,m} |j⟩_A |0⟩_B |m⟩_E`
with register `B` initialized in `|0⟩` (`eq_set_S`, L311). -/
def stateSetS (n : ℕ) (E : Type*) [Fintype E] :
    Set (EuclideanSpace ℂ ((Fin (2 * n) → Bool) × E)) :=
  { ψ | ‖ψ‖ = 1 ∧ regZeroB n ψ }

theorem mem_stateSetS_iff (n : ℕ) {E : Type*} [Fintype E]
    {ψ : EuclideanSpace ℂ ((Fin (2 * n) → Bool) × E)} :
    ψ ∈ stateSetS n E ↔ ‖ψ‖ = 1 ∧ regZeroB n ψ := by
  rfl

/-- The amplitude `α_{j, m}` of `|j⟩_A |0⟩_B |m⟩_E` in a state `ψ ∈ S`. -/
noncomputable def ampS (n : ℕ) {E : Type*} (ψ : EuclideanSpace ℂ ((Fin (2 * n) → Bool) × E))
    (j : ZMod (2 ^ n)) (m : E) : ℂ :=
  ψ.ofLp ((meshedEquiv n).symm ((bitsEquivZMod n).symm j, fun _ => false), m)

theorem ampS_eq_ofLp (n : ℕ) {E : Type*} (ψ : EuclideanSpace ℂ ((Fin (2 * n) → Bool) × E))
    (j : ZMod (2 ^ n)) (m : E) :
    ampS n ψ j m = ψ.ofLp ((meshedEquiv n).symm ((bitsEquivZMod n).symm j, fun _ => false), m) := by
  rfl

/-- The set `S_uni^{(P)}` of normalized pure states in `S` with uniformly bounded and orthogonal
environment branches `|∑_m β_{j,m} β_{ℓ,m}^*| ≤ (P / 2^n) δ_{j,ℓ}` (`eq_S_uni`, L316).
Here `P : ℝ` instantiates `p(n)` (e.g., `P = 1` for `S_uni^{(1)}`). -/
def uniformStateSetS (n : ℕ) (E : Type*) [Fintype E] (P : ℝ) :
    Set (EuclideanSpace ℂ ((Fin (2 * n) → Bool) × E)) :=
  { ψ ∈ stateSetS n E |
    ∀ j l : ZMod (2 ^ n),
      ‖∑ m : E, ampS n ψ j m * star (ampS n ψ l m)‖ ≤
        if j = l then P / (2 ^ n : ℝ) else 0 }

theorem mem_uniformStateSetS_iff (n : ℕ) {E : Type*} [Fintype E] {P : ℝ}
    {ψ : EuclideanSpace ℂ ((Fin (2 * n) → Bool) × E)} :
    ψ ∈ uniformStateSetS n E P ↔
      ψ ∈ stateSetS n E ∧
        ∀ j l : ZMod (2 ^ n),
          ‖∑ m : E, ampS n ψ j m * star (ampS n ψ l m)‖ ≤
            if j = l then P / (2 ^ n : ℝ) else 0 := by
  rfl

/-- The set `T_uni^{(P)}` of normalized pure states of the form
`∑_{j,m} β_{j,m} |j⟩_A |φ(j)⟩_B |m⟩_E` satisfying the uniformity condition
`|∑_m β_{j,m} β_{ℓ,m}^*| ≤ (P / 2^n) δ_{j,ℓ}` (`eq_T_uni`, L491-493). -/
def uniformStateSetT (n : ℕ) (E : Type*) [Fintype E] (P : ℝ) :
    Set (EuclideanSpace ℂ ((Fin (2 * n) → Bool) × E)) :=
  { ψ | ∃ β : ZMod (2 ^ n) → E → ℂ,
    ‖ψ‖ = 1 ∧
    (∀ x m, ψ.ofLp (x, m) =
      β (bitsEquivZMod n (meshedEquiv n x).1) m *
        (fourierState n (bitsEquivZMod n (meshedEquiv n x).1)).ofLp (meshedEquiv n x).2) ∧
    (∀ j l : ZMod (2 ^ n),
      ‖∑ m : E, β j m * star (β l m)‖ ≤ if j = l then P / (2 ^ n : ℝ) else 0) }

theorem mem_uniformStateSetT_iff (n : ℕ) {E : Type*} [Fintype E] {P : ℝ}
    {ψ : EuclideanSpace ℂ ((Fin (2 * n) → Bool) × E)} :
    ψ ∈ uniformStateSetT n E P ↔
      ∃ β : ZMod (2 ^ n) → E → ℂ,
        ‖ψ‖ = 1 ∧
        (∀ x m, ψ.ofLp (x, m) =
          β (bitsEquivZMod n (meshedEquiv n x).1) m *
            (fourierState n (bitsEquivZMod n (meshedEquiv n x).1)).ofLp (meshedEquiv n x).2) ∧
        (∀ j l : ZMod (2 ^ n),
          ‖∑ m : E, β j m * star (β l m)‖ ≤ if j = l then P / (2 ^ n : ℝ) else 0) := by
  rfl

/-- The conjugate uniform state set `T̄_uni^{(P)}` from Section 3 (L559), with `|φ(-j)⟩_B`. -/
def uniformStateSetTBar (n : ℕ) (E : Type*) [Fintype E] (P : ℝ) :
    Set (EuclideanSpace ℂ ((Fin (2 * n) → Bool) × E)) :=
  { ψ | ∃ β : ZMod (2 ^ n) → E → ℂ,
    ‖ψ‖ = 1 ∧
    (∀ x m, ψ.ofLp (x, m) =
      β (bitsEquivZMod n (meshedEquiv n x).1) m *
        (fourierState n (-bitsEquivZMod n (meshedEquiv n x).1)).ofLp (meshedEquiv n x).2) ∧
    (∀ j l : ZMod (2 ^ n),
      ‖∑ m : E, β j m * star (β l m)‖ ≤ if j = l then P / (2 ^ n : ℝ) else 0) }

theorem mem_uniformStateSetTBar_iff (n : ℕ) {E : Type*} [Fintype E] {P : ℝ}
    {ψ : EuclideanSpace ℂ ((Fin (2 * n) → Bool) × E)} :
    ψ ∈ uniformStateSetTBar n E P ↔
      ∃ β : ZMod (2 ^ n) → E → ℂ,
        ‖ψ‖ = 1 ∧
        (∀ x m, ψ.ofLp (x, m) =
          β (bitsEquivZMod n (meshedEquiv n x).1) m *
            (fourierState n (-bitsEquivZMod n (meshedEquiv n x).1)).ofLp (meshedEquiv n x).2) ∧
        (∀ j l : ZMod (2 ^ n),
          ‖∑ m : E, β j m * star (β l m)‖ ≤ if j = l then P / (2 ^ n : ℝ) else 0) := by
  rfl

/-! ### Elementary Single- and Two-Qubit Gates -/

/-- Single-qubit phase rotation gate `diag(1, e^{i θ})`. -/
noncomputable def phaseGate (θ : ℝ) : Gate 1 :=
  ⟨Matrix.diagonal fun x => if x 0 then Complex.exp (Complex.I * θ) else 1, by
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1 with x : 1
    by_cases hx : x 0
    · simp only [hx, ↓reduceIte, Pi.star_apply, Complex.star_def, ← Complex.exp_conj,
        ← Complex.exp_add, map_mul, Complex.conj_I, Complex.conj_ofReal]
      have h0 : Complex.I * (θ : ℂ) + -Complex.I * (θ : ℂ) = 0 := by ring
      rw [h0, Complex.exp_zero]
    · simp [hx]⟩

theorem phaseGate_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (phaseGate θ : Matrix _ _ ℂ) y x =
      if y = x then (if x 0 then Complex.exp (Complex.I * θ) else 1) else 0 := by
  change Matrix.diagonal (fun z : Fin 1 → Bool => if z 0 then Complex.exp (Complex.I * θ) else 1)
      y x = _
  by_cases h : y = x
  · subst h; simp
  · simp [h]

/-- Single-qubit phase gate `R_k = diag(1, e^{2πi / 2^k})` (`eq_def_Rk`, L452). -/
noncomputable def rkGate (k : ℕ) : Gate 1 :=
  phaseGate (2 * Real.pi / (2 ^ k : ℝ))

/-- Two-qubit controlled phase gate `CR_k = diag(1, 1, 1, e^{2πi / 2^k})`. -/
noncomputable def ctrlRkGate (k : ℕ) : Gate 2 :=
  Gate.controlled (rkGate k)

theorem ctrlRkGate_apply (k : ℕ) (y x : Fin 2 → Bool) :
    (ctrlRkGate k : Matrix _ _ ℂ) y x =
      if y = x then
        if x 0 && x 1 then Complex.exp (Complex.I * (2 * Real.pi / (2 ^ k : ℝ))) else 1
      else 0 := by
  rw [ctrlRkGate, Gate.controlled_apply, rkGate, phaseGate_apply]
  have hyx : (y = x) ↔ y 0 = x 0 ∧ y 1 = x 1 := by
    simp only [funext_iff, Fin.forall_fin_two, Fin.isValue]
  rw [if_congr hyx rfl rfl]
  cases hy0 : y 0 <;> cases hx0 : x 0 <;> cases hy1 : y 1 <;> cases hx1 : x 1 <;>
    simp only [↓reduceIte, Bool.true_eq_false, Bool.false_eq_true, Bool.and_true, Bool.and_false,
      and_true, and_false]
  · exact ite_eq_right fun h => Bool.false_ne_true (congrFun h 0)
  · exact ite_eq_right fun h => Bool.false_ne_true (congrFun h 0).symm
  · push_cast; rfl

/-- Two-qubit SWAP gate `|a, b⟩ ↦ |b, a⟩`. -/
noncomputable def swapGate : Gate 2 :=
  Gate.ofInvolutive (fun x i => if i = 0 then x 1 else x 0) fun x => by
    funext i; fin_cases i <;> rfl

theorem swapGate_apply (y x : Fin 2 → Bool) :
    (swapGate : Matrix _ _ ℂ) y x =
      if y 0 = x 1 ∧ y 1 = x 0 then 1 else 0 := by
  change ((Gate.ofPerm _ : Gate 2) : Matrix _ _ ℂ) y x = _
  rw [Gate.ofPerm_apply]
  have hiff : (y = fun i : Fin 2 => if i = 0 then x 1 else x 0) ↔ y 0 = x 1 ∧ y 1 = x 0 := by
    simp only [funext_iff, Fin.forall_fin_two, Fin.isValue]
    simp
  exact if_congr hiff rfl rfl

/-- Two-qubit reversed CNOT gate `|a, b⟩ ↦ |a ⊕ b, b⟩` (second qubit controls first). -/
noncomputable def cnotRevGate : Gate 2 :=
  Gate.ofInvolutive (fun x => Function.update x 0 (x 0 ^^ x 1)) fun x => by
    funext i; fin_cases i <;> simp [Function.update]

theorem cnotRevGate_apply (y x : Fin 2 → Bool) :
    (cnotRevGate : Matrix _ _ ℂ) y x =
      if y 0 = (x 0 ^^ x 1) ∧ y 1 = x 1 then 1 else 0 := by
  change ((Gate.ofPerm _ : Gate 2) : Matrix _ _ ℂ) y x = _
  rw [Gate.ofPerm_apply]
  have hiff : (y = Function.update x 0 (x 0 ^^ x 1)) ↔ y 0 = (x 0 ^^ x 1) ∧ y 1 = x 1 := by
    simp only [funext_iff, Fin.forall_fin_two, Fin.isValue, Function.update_apply]
    simp
  exact if_congr hiff rfl rfl

/-- Single-qubit `√X = ½ [[1+i, 1-i], [1-i, 1+i]]` gate used in Barenco's 5-gate Toffoli
decomposition. -/
noncomputable def sqrtXGate : Gate 1 :=
  ⟨Matrix.of fun y x =>
      if y 0 = x 0 then (1 + Complex.I) / 2 else (1 - Complex.I) / 2, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    let e : Bool ≃ (Fin 1 → Bool) := (Equiv.funUnique (Fin 1) Bool).symm
    rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_bool]
    have hyx : (y = x) ↔ y 0 = x 0 :=
      ⟨fun h => congrFun h 0, fun h => funext fun i => by rw [Fin.eq_zero i, h]⟩
    rw [if_congr hyx rfl rfl]
    simp only [e, Equiv.funUnique_symm_apply, Matrix.star_apply, Matrix.of_apply, Complex.star_def]
    cases y 0 <;> cases x 0 <;> apply Complex.ext <;> simp [map_ofNat] <;> norm_num⟩

theorem sqrtXGate_apply (y x : Fin 1 → Bool) :
    (sqrtXGate : Matrix _ _ ℂ) y x =
      if y 0 = x 0 then (1 + Complex.I) / 2 else (1 - Complex.I) / 2 := by
  rfl

theorem sqrtXGate_mul_self : sqrtXGate * sqrtXGate = Gate.not := by
  apply Subtype.ext
  ext y x
  rw [Submonoid.coe_mul, Matrix.mul_apply, Gate.not_apply]
  let e : Bool ≃ (Fin 1 → Bool) := (Equiv.funUnique (Fin 1) Bool).symm
  rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_bool]
  have hyx : (y = fun _ => !x 0) ↔ y 0 = !x 0 :=
    ⟨fun h => congrFun h 0, fun h => funext fun i => by rw [Fin.eq_zero i, h]⟩
  rw [if_congr hyx rfl rfl]
  simp only [e, Equiv.funUnique_symm_apply, sqrtXGate_apply]
  cases y 0 <;> cases x 0 <;> apply Complex.ext <;> simp <;> norm_num

/-- Single-qubit global phase gate `e^{i θ} I`. -/
noncomputable def globalPhaseGate (θ : ℝ) : Gate 1 :=
  ⟨Complex.exp (Complex.I * θ) • (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ), by
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add, map_mul, Complex.conj_I,
      Complex.conj_ofReal]
    have h0 : Complex.I * (θ : ℂ) + -Complex.I * (θ : ℂ) = 0 := by ring
    rw [h0, Complex.exp_zero, one_smul]⟩

theorem globalPhaseGate_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (globalPhaseGate θ : Matrix _ _ ℂ) y x =
      if y = x then Complex.exp (Complex.I * θ) else 0 := by
  change (Complex.exp (Complex.I * θ) • (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)) y x = _
  simp [Matrix.one_apply]

/-! ### 1D Nearest-Neighbor Layered Unitary Circuits (`LineCircuit`) -/

/-- A 1-qubit or nearest-neighbor 2-qubit gate on a 1D line of `W` qubits. -/
inductive LineGate (W : ℕ) where
  /-- A single-qubit unitary gate on qubit `q`. -/
  | single (q : Fin W) (U : Gate 1) : LineGate W
  /-- A nearest-neighbor two-qubit unitary gate on adjacent qubits `(q, q + 1)`. -/
  | adj (q : Fin W) (hq : q.val + 1 < W) (U : Gate 2) : LineGate W

namespace LineGate

/-- The qubit wire embedding of a single-qubit `LineGate`. -/
@[expose] def singleEmb {W : ℕ} (q : Fin W) : Fin 1 ↪ Fin W :=
  ⟨fun _ => q, fun i j _ => Subsingleton.elim i j⟩

/-- The qubit wire embedding of an adjacent two-qubit `LineGate`. -/
@[expose] def adjEmb {W : ℕ} (q : Fin W) (hq : q.val + 1 < W) : Fin 2 ↪ Fin W where
  toFun i := if i = 0 then q else ⟨q.val + 1, hq⟩
  inj' i j hij := by
    fin_cases i <;> fin_cases j
    · rfl
    · exfalso
      have hv : q.val = q.val + 1 := congrArg Fin.val hij
      omega
    · exfalso
      have hv : q.val + 1 = q.val := congrArg Fin.val hij
      omega
    · rfl

@[simp] theorem singleEmb_apply {W : ℕ} (q : Fin W) (i : Fin 1) : singleEmb q i = q := by rfl

@[simp] theorem adjEmb_zero {W : ℕ} (q : Fin W) (hq : q.val + 1 < W) : adjEmb q hq 0 = q := by rfl

@[simp] theorem adjEmb_one {W : ℕ} (q : Fin W) (hq : q.val + 1 < W) :
    adjEmb q hq 1 = ⟨q.val + 1, hq⟩ := by rfl

/-- Compile a `LineGate W` directly to a canonical `Cslib.Quantum.PlacedGate W`. -/
@[expose] noncomputable def toPlacedGate {W : ℕ} : LineGate W → PlacedGate W
  | .single q U => ⟨1, U, singleEmb q⟩
  | .adj q hq U => ⟨2, U, adjEmb q hq⟩

theorem toPlacedGate_single {W : ℕ} (q : Fin W) (U : Gate 1) :
    (LineGate.single q U).toPlacedGate = ⟨1, U, singleEmb q⟩ := by rfl

theorem toPlacedGate_adj {W : ℕ} (q : Fin W) (hq : q.val + 1 < W) (U : Gate 2) :
    (LineGate.adj q hq U).toPlacedGate = ⟨2, U, adjEmb q hq⟩ := by rfl

/-- The set of physical qubits touched by a `LineGate W`. -/
@[expose] def support {W : ℕ} : LineGate W → Finset (Fin W)
  | .single q _ => {q}
  | .adj q hq _ => {q, ⟨q.val + 1, hq⟩}

theorem support_single {W : ℕ} (q : Fin W) (U : Gate 1) : (LineGate.single q U).support = {q} := by
  rfl

theorem support_adj {W : ℕ} (q : Fin W) (hq : q.val + 1 < W) (U : Gate 2) :
    (LineGate.adj q hq U).support = {q, ⟨q.val + 1, hq⟩} := by rfl

theorem mem_support_iff_exists_wire {W : ℕ} (g : LineGate W) (j : Fin W) :
    j ∈ g.support ↔ ∃ i, g.toPlacedGate.wires i = j := by
  cases g with
  | single q U =>
    simp only [support, toPlacedGate, singleEmb, Finset.mem_singleton]
    exact ⟨fun h => ⟨0, h.symm⟩, fun ⟨_, h⟩ => h.symm⟩
  | adj q hq U =>
    simp only [support, toPlacedGate, adjEmb, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl

/-- Embed a `LineGate L` into a contiguous slice `[o, o + L)` of a `W`-qubit line. -/
@[expose] noncomputable def shift {L W : ℕ} (o : ℕ) (h : o + L ≤ W) : LineGate L → LineGate W
  | .single q U => .single ⟨o + q.val, by have := q.isLt; omega⟩ U
  | .adj q hq U => .adj ⟨o + q.val, by have := q.isLt; omega⟩ (by dsimp only; omega) U

theorem support_shift {L W : ℕ} (o : ℕ) (h : o + L ≤ W) (g : LineGate L) :
    (g.shift o h).support = g.support.map (Cslib.Quantum.blockEmb o h) := by
  cases g with
  | single q U =>
    ext j
    simp [shift, support, Fin.ext_iff, Nat.add_comm]
  | adj q hq U =>
    ext j
    simp only [shift, support, Finset.map_insert, Finset.map_singleton, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff, Cslib.Quantum.blockEmb_apply_val]
    omega

theorem toPlacedGate_shift {L W : ℕ} (o : ℕ) (h : o + L ≤ W) (g : LineGate L) :
    (g.shift o h).toPlacedGate = g.toPlacedGate.mapWires (Cslib.Quantum.blockEmb o h) := by
  cases g with
  | single q U =>
    simp only [shift, toPlacedGate, PlacedGate.mapWires]
    congr 1
    apply Function.Embedding.ext
    intro i
    apply Fin.ext
    change o + q.val = q.val + o
    omega
  | adj q hq U =>
    simp only [shift, toPlacedGate, PlacedGate.mapWires]
    congr 1
    apply Function.Embedding.ext
    intro i
    apply Fin.ext
    fin_cases i
    · change o + q.val = q.val + o
      omega
    · change o + q.val + 1 = (q.val + 1) + o
      omega

/-- The unitary inverse (adjoint) of a `LineGate W`. -/
@[expose] noncomputable def adjoint {W : ℕ} : LineGate W → LineGate W
  | .single q U => .single q (star U)
  | .adj q hq U => .adj q hq (star U)

theorem support_adjoint {W : ℕ} (g : LineGate W) : g.adjoint.support = g.support := by
  cases g <;> rfl

theorem matrix_adjoint {W : ℕ} (g : LineGate W) :
    g.adjoint.toPlacedGate.matrix = star g.toPlacedGate.matrix := by
  have hstar : ∀ {k : ℕ} (A : Fin k ↪ Fin W) (U : Gate k),
      place A (star U) = star (place A U) := by
    intro k A U
    apply Subtype.ext
    ext y x
    rw [Unitary.coe_star, Matrix.star_apply, place_apply, place_apply]
    have hiff : (∀ j, (¬∃ i, A i = j) → y j = x j) ↔ (∀ j, (¬∃ i, A i = j) → x j = y j) :=
      forall_congr' fun _ => imp_congr_right fun _ => eq_comm
    rw [if_congr hiff rfl rfl]
    split_ifs with h
    · simp only [Unitary.coe_star, Matrix.star_apply]
    · simp only [star_zero]
  cases g with
  | single q U => exact hstar (singleEmb q) U
  | adj q hq U => exact hstar (adjEmb q hq) U

end LineGate

/-- A single parallel time slice (depth `1`) on a 1D line of `W` qubits: a list of 1-qubit or
nearest-neighbor 2-qubit gates acting on pairwise disjoint qubit subsets. -/
structure LineLayer (W : ℕ) where
  /-- The gates executed simultaneously in this layer. -/
  gates : List (LineGate W)
  /-- All gates in the layer act on pairwise disjoint subsets of qubits. -/
  pairwise_disjoint : gates.Pairwise fun g₁ g₂ => Disjoint g₁.support g₂.support

namespace LineLayer

/-- The empty parallel layer (identity). -/
def empty (W : ℕ) : LineLayer W := ⟨[], List.Pairwise.nil⟩

/-- A singleton parallel layer containing one gate. -/
def singleton {W : ℕ} (g : LineGate W) : LineLayer W := ⟨[g], List.pairwise_singleton _ _⟩

/-- The union of qubit supports touched by a layer. -/
def support {W : ℕ} (L : LineLayer W) : Finset (Fin W) :=
  L.gates.foldr (fun g acc => g.support ∪ acc) ∅

theorem mem_support_iff {W : ℕ} (L : LineLayer W) (q : Fin W) :
    q ∈ L.support ↔ ∃ g ∈ L.gates, q ∈ g.support := by
  rcases L with ⟨gs, hpd⟩
  induction gs with
  | nil => simp [support]
  | cons g gs ih =>
    simp only [support, List.foldr_cons, Finset.mem_union, List.mem_cons, exists_eq_or_imp]
    exact or_congr_right (ih (List.pairwise_cons.mp hpd).2)

/-- Compile a `LineLayer W` to a `Cslib.Quantum.Circuit W`. -/
noncomputable def toCircuit {W : ℕ} (L : LineLayer W) : Circuit W :=
  L.gates.map LineGate.toPlacedGate

/-- The unitary matrix of a `LineLayer W`. -/
noncomputable def matrix {W : ℕ} (L : LineLayer W) : unitaryGroup (Fin W → Bool) ℂ :=
  Circuit.matrix L.toCircuit

theorem matrix_empty (W : ℕ) : (empty W).matrix = 1 := by rfl

theorem matrix_singleton {W : ℕ} (g : LineGate W) :
    (singleton g).matrix = g.toPlacedGate.matrix := by simp [matrix, toCircuit, singleton]

theorem matrix_mk_nil {W : ℕ} (h : ([] : List (LineGate W)).Pairwise
    fun g₁ g₂ => Disjoint g₁.support g₂.support) : (⟨[], h⟩ : LineLayer W).matrix = 1 := by rfl

theorem matrix_mk_cons {W : ℕ} (g : LineGate W) (gs : List (LineGate W))
    (h : (g :: gs).Pairwise fun g₁ g₂ => Disjoint g₁.support g₂.support) :
    (⟨g :: gs, h⟩ : LineLayer W).matrix =
      (⟨gs, (List.pairwise_cons.mp h).2⟩ : LineLayer W).matrix * g.toPlacedGate.matrix := by
  simp [matrix, toCircuit]

theorem support_empty (W : ℕ) : (empty W).support = ∅ := by rfl

theorem support_singleton {W : ℕ} (g : LineGate W) : (singleton g).support = g.support := by
  simp [support, singleton]

theorem toCircuit_mk_nil {W : ℕ} (h : ([] : List (LineGate W)).Pairwise
    fun g₁ g₂ => Disjoint g₁.support g₂.support) : (⟨[], h⟩ : LineLayer W).toCircuit = [] := by rfl

theorem toCircuit_mk_cons {W : ℕ} (g : LineGate W) (gs : List (LineGate W))
    (h : (g :: gs).Pairwise fun g₁ g₂ => Disjoint g₁.support g₂.support) :
    (⟨g :: gs, h⟩ : LineLayer W).toCircuit =
      g.toPlacedGate :: (⟨gs, (List.pairwise_cons.mp h).2⟩ : LineLayer W).toCircuit := by rfl

/-- Merge two parallel layers acting on disjoint qubit sets into a single depth-1 layer. -/
def merge {W : ℕ} (L₁ L₂ : LineLayer W) (hdisj : Disjoint L₁.support L₂.support) :
    LineLayer W where
  gates := L₁.gates ++ L₂.gates
  pairwise_disjoint := List.pairwise_append.mpr ⟨L₁.pairwise_disjoint, L₂.pairwise_disjoint,
    fun g₁ hg₁ g₂ hg₂ => by
      rw [Finset.disjoint_left] at hdisj ⊢
      intro q hq1 hq2
      exact hdisj ((L₁.mem_support_iff q).mpr ⟨g₁, hg₁, hq1⟩)
        ((L₂.mem_support_iff q).mpr ⟨g₂, hg₂, hq2⟩)⟩

theorem matrix_merge {W : ℕ} (L₁ L₂ : LineLayer W) (hdisj : Disjoint L₁.support L₂.support) :
    (L₁.merge L₂ hdisj).matrix = L₂.matrix * L₁.matrix := by
  simp [matrix, toCircuit, merge, List.map_append]

theorem support_merge {W : ℕ} (L₁ L₂ : LineLayer W) (hdisj : Disjoint L₁.support L₂.support) :
    (L₁.merge L₂ hdisj).support = L₁.support ∪ L₂.support := by
  ext q
  simp only [mem_support_iff, Finset.mem_union, merge, List.mem_append]
  constructor
  · rintro ⟨g, hg | hg, hq⟩
    · exact Or.inl ⟨g, hg, hq⟩
    · exact Or.inr ⟨g, hg, hq⟩
  · rintro (⟨g, hg, hq⟩ | ⟨g, hg, hq⟩)
    · exact ⟨g, Or.inl hg, hq⟩
    · exact ⟨g, Or.inr hg, hq⟩

/-- Shift a `LineLayer L` into a contiguous slice `[o, o + L)` of a `W`-qubit line. -/
noncomputable def shift {L W : ℕ} (o : ℕ) (h : o + L ≤ W) (layer : LineLayer L) : LineLayer W where
  gates := layer.gates.map (LineGate.shift o h)
  pairwise_disjoint := by
    rw [List.pairwise_map]
    refine layer.pairwise_disjoint.imp fun {g₁ g₂} h12 => ?_
    rw [LineGate.support_shift, LineGate.support_shift, Finset.disjoint_map]
    exact h12

theorem toCircuit_shift {L W : ℕ} (o : ℕ) (h : o + L ≤ W) (layer : LineLayer L) :
    (layer.shift o h).toCircuit =
      Circuit.mapWires (Cslib.Quantum.blockEmb o h) layer.toCircuit := by
  simp only [shift, toCircuit, List.map_map]
  have hmap : ∀ gs : List (LineGate L),
      gs.map (LineGate.toPlacedGate ∘ LineGate.shift o h) =
        Circuit.mapWires (Cslib.Quantum.blockEmb o h) (gs.map LineGate.toPlacedGate) := by
    intro gs
    induction gs with
    | nil => rfl
    | cons g gs ih =>
      simp only [List.map_cons, Function.comp_apply, LineGate.toPlacedGate_shift,
        Circuit.mapWires_cons, ih]
  exact hmap layer.gates

theorem support_shift {L W : ℕ} (o : ℕ) (h : o + L ≤ W) (layer : LineLayer L) :
    (layer.shift o h).support = layer.support.map (Cslib.Quantum.blockEmb o h) := by
  ext q
  simp only [mem_support_iff, Finset.mem_map, shift, List.mem_map]
  constructor
  · rintro ⟨_, ⟨g, hg, rfl⟩, hq⟩
    rw [LineGate.support_shift, Finset.mem_map] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    exact ⟨p, ⟨g, hg, hp⟩, rfl⟩
  · rintro ⟨p, ⟨g, hg, hp⟩, rfl⟩
    refine ⟨g.shift o h, ⟨g, hg, rfl⟩, ?_⟩
    rw [LineGate.support_shift, Finset.mem_map]
    exact ⟨p, hp, rfl⟩

/-- The adjoint of a `LineLayer W` (reversing gate order and conjugating each gate). -/
noncomputable def adjoint {W : ℕ} (L : LineLayer W) : LineLayer W where
  gates := L.gates.reverse.map LineGate.adjoint
  pairwise_disjoint := by
    rw [List.pairwise_map]
    have hrev : L.gates.reverse.Pairwise fun g₁ g₂ => Disjoint g₁.support g₂.support :=
      List.pairwise_reverse.mpr (L.pairwise_disjoint.imp fun h => h.symm)
    exact hrev.imp fun h => by rwa [LineGate.support_adjoint, LineGate.support_adjoint]

theorem support_adjoint {W : ℕ} (L : LineLayer W) : L.adjoint.support = L.support := by
  ext q
  simp only [mem_support_iff, adjoint, List.mem_map, List.mem_reverse]
  constructor
  · rintro ⟨_, ⟨g, hg, rfl⟩, hq⟩
    rw [LineGate.support_adjoint] at hq
    exact ⟨g, hg, hq⟩
  · rintro ⟨g, hg, hq⟩
    exact ⟨g.adjoint, ⟨g, hg, rfl⟩, by rwa [LineGate.support_adjoint]⟩

theorem matrix_adjoint {W : ℕ} (L : LineLayer W) : L.adjoint.matrix = star L.matrix := by
  rcases L with ⟨gs, hpd⟩
  unfold matrix toCircuit adjoint
  dsimp only
  induction gs with
  | nil => simp
  | cons g gs ih =>
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      Circuit.matrix_append, Circuit.matrix_cons, Circuit.matrix_nil, one_mul, star_mul,
      LineGate.matrix_adjoint]
    rw [ih (List.pairwise_cons.mp hpd).2]

end LineLayer

/-- A layered 1D nearest-neighbor unitary quantum circuit on `W` qubits. -/
abbrev LineCircuit (W : ℕ) := List (LineLayer W)

namespace LineCircuit

/-- The circuit depth (number of parallel nearest-neighbor time slices). -/
@[expose] def depth {W : ℕ} (C : LineCircuit W) : ℕ := C.length

/-- Compile a `LineCircuit W` to a canonical `Cslib.Quantum.Circuit W`. -/
noncomputable def toCircuit {W : ℕ} (C : LineCircuit W) : Circuit W :=
  (C.map LineLayer.toCircuit).flatten

/-- The unitary matrix implemented by a `LineCircuit W`. -/
noncomputable def matrix {W : ℕ} (C : LineCircuit W) : unitaryGroup (Fin W → Bool) ℂ :=
  Circuit.matrix C.toCircuit

/-- The linear isometric action of a `LineCircuit W` on `Cslib.Quantum.Qubits W`. -/
noncomputable def eval {W : ℕ} (C : LineCircuit W) : Qubits W ≃ₗᵢ[ℂ] Qubits W :=
  Circuit.eval C.toCircuit

theorem depth_eq_length {W : ℕ} (C : LineCircuit W) : C.depth = C.length := by rfl

theorem depth_nil (W : ℕ) : depth ([] : LineCircuit W) = 0 := by rfl

theorem depth_cons {W : ℕ} (L : LineLayer W) (C : LineCircuit W) :
    depth (L :: C) = 1 + depth C := by simp [depth, Nat.add_comm]

theorem depth_append {W : ℕ} (C₁ C₂ : LineCircuit W) :
    depth (C₁ ++ C₂) = depth C₁ + depth C₂ := List.length_append

theorem matrix_nil (W : ℕ) : matrix ([] : LineCircuit W) = 1 := by rfl

theorem toCircuit_nil (W : ℕ) : toCircuit ([] : LineCircuit W) = [] := by rfl

theorem toCircuit_cons {W : ℕ} (L : LineLayer W) (C : LineCircuit W) :
    toCircuit (L :: C) = L.toCircuit ++ toCircuit C := by rfl

theorem matrix_eq_circuit_matrix {W : ℕ} (C : LineCircuit W) :
    C.matrix = Circuit.matrix C.toCircuit := by rfl

theorem matrix_cons {W : ℕ} (L : LineLayer W) (C : LineCircuit W) :
    matrix (L :: C) = matrix C * L.matrix := by
  simp [matrix, toCircuit, LineLayer.matrix]

theorem matrix_append {W : ℕ} (C₁ C₂ : LineCircuit W) :
    matrix (C₁ ++ C₂) = matrix C₂ * matrix C₁ := by
  simp [matrix, toCircuit]

theorem eval_append {W : ℕ} (C₁ C₂ : LineCircuit W) (ψ : Qubits W) :
    eval (C₁ ++ C₂) ψ = eval C₂ (eval C₁ ψ) := by
  simp [eval, toCircuit, Circuit.eval_append]

/-- Shift a `LineCircuit L` into a contiguous slice `[o, o + L)` of a `W`-qubit line. -/
noncomputable def shift {L W : ℕ} (o : ℕ) (h : o + L ≤ W) (C : LineCircuit L) : LineCircuit W :=
  C.map (LineLayer.shift o h)

theorem depth_shift {L W : ℕ} (o : ℕ) (h : o + L ≤ W) (C : LineCircuit L) :
    (C.shift o h).depth = C.depth := List.length_map _

theorem length_shift {L W : ℕ} (o : ℕ) (h : o + L ≤ W) (C : LineCircuit L) :
    (C.shift o h).length = C.length := List.length_map _

theorem getElem_shift {L W : ℕ} (o : ℕ) (h : o + L ≤ W) (C : LineCircuit L)
    (j : ℕ) (hj : j < (C.shift o h).length) :
    (C.shift o h)[j]'hj = (C[j]'(by rwa [length_shift] at hj)).shift o h := by
  simp [shift]

theorem shift_nil {L W : ℕ} (o : ℕ) (h : o + L ≤ W) :
    shift o h ([] : LineCircuit L) = [] := by
  rfl

theorem toCircuit_shift {L W : ℕ} (o : ℕ) (h : o + L ≤ W) (C : LineCircuit L) :
    (C.shift o h).toCircuit = Circuit.mapWires (Cslib.Quantum.blockEmb o h) C.toCircuit := by
  induction C with
  | nil => rfl
  | cons layer rest ih =>
    simp only [shift, List.map_cons, toCircuit, List.flatten_cons, LineLayer.toCircuit_shift]
    have happ : ∀ c₁ c₂ : Circuit L,
        Circuit.mapWires (Cslib.Quantum.blockEmb o h) (c₁ ++ c₂) =
          Circuit.mapWires (Cslib.Quantum.blockEmb o h) c₁ ++
            Circuit.mapWires (Cslib.Quantum.blockEmb o h) c₂ := by
      intro c₁ c₂
      induction c₁ with
      | nil => rfl
      | cons g gs ihg => simp [Circuit.mapWires_cons, ihg]
    rw [happ]
    change Circuit.mapWires (Cslib.Quantum.blockEmb o h) layer.toCircuit ++
        (shift o h rest).toCircuit =
      Circuit.mapWires (Cslib.Quantum.blockEmb o h) layer.toCircuit ++
        Circuit.mapWires (Cslib.Quantum.blockEmb o h) (toCircuit rest)
    rw [ih]

theorem matrix_shift_apply {L W : ℕ} (o : ℕ) (h : o + L ≤ W) (C : LineCircuit L)
    (y x : Fin W → Bool) :
    ((C.shift o h).matrix : Matrix _ _ ℂ) y x =
      if Cslib.Quantum.AgreeOff (Cslib.Quantum.blockEmb o h) y x then
        (C.matrix : Matrix _ _ ℂ) (y ∘ Cslib.Quantum.blockEmb o h)
          (x ∘ Cslib.Quantum.blockEmb o h)
      else 0 := by
  rw [matrix, toCircuit_shift]
  exact Circuit.matrix_mapWires (Cslib.Quantum.blockEmb o h) C.toCircuit y x

/-- The adjoint (inverse) of a `LineCircuit W`, with identical depth. -/
noncomputable def adjoint {W : ℕ} (C : LineCircuit W) : LineCircuit W :=
  C.reverse.map LineLayer.adjoint

theorem depth_adjoint {W : ℕ} (C : LineCircuit W) : C.adjoint.depth = C.depth := by
  simp [depth, adjoint]

theorem adjoint_nil (W : ℕ) : adjoint ([] : LineCircuit W) = [] := by
  rfl

theorem adjoint_cons {W : ℕ} (L : LineLayer W) (C : LineCircuit W) :
    adjoint (L :: C) = adjoint C ++ [L.adjoint] := by
  simp [adjoint]

theorem matrix_adjoint {W : ℕ} (C : LineCircuit W) : C.adjoint.matrix = star C.matrix := by
  induction C with
  | nil => simp [adjoint, matrix_nil]
  | cons L rest ih =>
    simp only [adjoint, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      matrix_append, matrix_cons, matrix_nil, one_mul, star_mul, LineLayer.matrix_adjoint]
    rw [← adjoint, ih]

end LineCircuit

/-! ### 1D Nearest-Neighbor Dynamic Quantum Circuits (`DynamicLineCircuit`) -/

/-- Orthogonal projection matrix onto computational-basis strings agreeing with outcome `m` on
the measured qubit subset `M`. -/
def projMatrix {W : ℕ} (M : Finset (Fin W)) (m : M → Bool) :
    Matrix (Fin W → Bool) (Fin W → Bool) ℂ :=
  Matrix.diagonal fun x => if ∀ q : M, x q.1 = m q then 1 else 0

theorem projMatrix_apply {W : ℕ} (M : Finset (Fin W)) (m : M → Bool) (y x : Fin W → Bool) :
    projMatrix M m y x = if y = x ∧ ∀ q : M, x q.1 = m q then 1 else 0 := by
  by_cases h1 : y = x
  · subst h1; simp [projMatrix]
  · simp [projMatrix, h1]

theorem projMatrix_conjTranspose {W : ℕ} (M : Finset (Fin W)) (m : M → Bool) :
    (projMatrix M m)ᴴ = projMatrix M m := by
  ext y x
  simp only [Matrix.conjTranspose_apply, projMatrix_apply]
  by_cases h : x = y
  · subst h; by_cases hm : ∀ q : M, x q.1 = m q <;> simp [hm]
  · simp [h, Ne.symm h]

/-- A layered 1D nearest-neighbor **dynamic** quantum circuit on `W` qubits: nearest-neighbor
unitary layers interleaved with parallel mid-circuit computational-basis measurements and
arbitrary classical feed-forward continuations. -/
inductive DynamicLineCircuit (W : ℕ) where
  /-- Termination (identity channel, depth 0). -/
  | nil : DynamicLineCircuit W
  /-- One parallel nearest-neighbor unitary layer followed by `rest`. -/
  | unitary (layer : LineLayer W) (rest : DynamicLineCircuit W) : DynamicLineCircuit W
  /-- One parallel computational-basis measurement of qubits `M`, followed by classically
  conditioned continuation `branch m` for outcome `m : M → Bool`. -/
  | measure (M : Finset (Fin W)) (branch : (M → Bool) → DynamicLineCircuit W) :
      DynamicLineCircuit W

namespace DynamicLineCircuit

/-- Worst-case circuit depth of a `DynamicLineCircuit W` (unitary layers and parallel measurement
rounds each have depth `1`; classical feed-forward logic has depth `0`). -/
def depth {W : ℕ} : DynamicLineCircuit W → ℕ
  | .nil => 0
  | .unitary _ rest => 1 + rest.depth
  | .measure _ branch => 1 + Finset.univ.sup fun m => (branch m).depth

theorem depth_nil (W : ℕ) : (nil : DynamicLineCircuit W).depth = 0 := by rfl

theorem depth_unitary {W : ℕ} (L : LineLayer W) (rest : DynamicLineCircuit W) :
    (unitary L rest).depth = 1 + rest.depth := by rfl

theorem depth_measure {W : ℕ} (M : Finset (Fin W)) (branch : (M → Bool) → DynamicLineCircuit W) :
    (measure M branch).depth = 1 + Finset.univ.sup fun m => (branch m).depth := by rfl

/-- Lift a purely unitary `LineCircuit W` into a measurement-free `DynamicLineCircuit W`. -/
def ofLineCircuit {W : ℕ} : LineCircuit W → DynamicLineCircuit W
  | [] => .nil
  | L :: rest => .unitary L (ofLineCircuit rest)

theorem depth_ofLineCircuit {W : ℕ} (C : LineCircuit W) :
    (ofLineCircuit C).depth = C.depth := by
  induction C with
  | nil => rfl
  | cons L rest ih => simp [ofLineCircuit, depth, LineCircuit.depth_cons, ih]

/-- Sequential composition of two dynamic circuits: run `C₁`, then `C₂` on every branch. -/
def seq {W : ℕ} : DynamicLineCircuit W → DynamicLineCircuit W → DynamicLineCircuit W
  | .nil, C₂ => C₂
  | .unitary L rest, C₂ => .unitary L (seq rest C₂)
  | .measure M branch, C₂ => .measure M fun m => seq (branch m) C₂

theorem depth_seq {W : ℕ} (C₁ C₂ : DynamicLineCircuit W) :
    (C₁.seq C₂).depth = C₁.depth + C₂.depth := by
  induction C₁ with
  | nil => simp [seq, depth]
  | unitary L rest ih => simp [seq, depth, ih, Nat.add_assoc]
  | measure M branch ih =>
    simp only [seq, depth]
    have hne : (Finset.univ : Finset (M → Bool)).Nonempty := Finset.univ_nonempty
    have hsup : Finset.univ.sup (fun m : M → Bool => (branch m).depth + C₂.depth) =
        Finset.univ.sup (fun m : M → Bool => (branch m).depth) + C₂.depth := by
      apply le_antisymm
      · exact Finset.sup_le fun m _ =>
          Nat.add_le_add_right
            (Finset.le_sup (f := fun m => (branch m).depth) (Finset.mem_univ m)) _
      · obtain ⟨m₀, _, hm₀⟩ :=
          Finset.exists_mem_eq_sup Finset.univ hne (fun m => (branch m).depth)
        rw [hm₀]
        exact Finset.le_sup (f := fun m => (branch m).depth + C₂.depth) (Finset.mem_univ m₀)
    simp only [ih, hsup]
    omega

/-- Exact CPTP quantum channel action of a `DynamicLineCircuit W` tensored with identity on an
arbitrary finite environment `E`. -/
noncomputable def applyChannelExt {W : ℕ} {E : Type*} [Fintype E] [DecidableEq E] :
    DynamicLineCircuit W →
    Matrix ((Fin W → Bool) × E) ((Fin W → Bool) × E) ℂ →
    Matrix ((Fin W → Bool) × E) ((Fin W → Bool) × E) ℂ
  | .nil, ρ => ρ
  | .unitary L rest, ρ =>
      let U : Matrix ((Fin W → Bool) × E) ((Fin W → Bool) × E) ℂ :=
        (L.matrix : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix E E ℂ)
      rest.applyChannelExt (U * ρ * Uᴴ)
  | .measure M branch, ρ =>
      ∑ m : M → Bool,
        let P : Matrix ((Fin W → Bool) × E) ((Fin W → Bool) × E) ℂ :=
          projMatrix M m ⊗ₖ (1 : Matrix E E ℂ)
        (branch m).applyChannelExt (P * ρ * Pᴴ)

theorem applyChannelExt_nil {W : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (ρ : Matrix ((Fin W → Bool) × E) ((Fin W → Bool) × E) ℂ) :
    (nil : DynamicLineCircuit W).applyChannelExt ρ = ρ := by rfl

theorem applyChannelExt_unitary {W : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (L : LineLayer W) (rest : DynamicLineCircuit W)
    (ρ : Matrix ((Fin W → Bool) × E) ((Fin W → Bool) × E) ℂ) :
    (unitary L rest).applyChannelExt ρ =
      rest.applyChannelExt (((L.matrix : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix E E ℂ)) * ρ *
        ((L.matrix : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix E E ℂ))ᴴ) := by rfl

theorem applyChannelExt_measure {W : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (M : Finset (Fin W)) (branch : (M → Bool) → DynamicLineCircuit W)
    (ρ : Matrix ((Fin W → Bool) × E) ((Fin W → Bool) × E) ℂ) :
    (measure M branch).applyChannelExt ρ =
      ∑ m : M → Bool,
        (branch m).applyChannelExt
          ((projMatrix M m ⊗ₖ (1 : Matrix E E ℂ)) * ρ *
            (projMatrix M m ⊗ₖ (1 : Matrix E E ℂ))ᴴ) := by rfl

theorem applyChannelExt_add {W : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (C : DynamicLineCircuit W) (ρ σ : Matrix ((Fin W → Bool) × E) ((Fin W → Bool) × E) ℂ) :
    C.applyChannelExt (ρ + σ) = C.applyChannelExt ρ + C.applyChannelExt σ := by
  induction C generalizing ρ σ with
  | nil => rfl
  | unitary L rest ih =>
    simp only [applyChannelExt, Matrix.mul_add, Matrix.add_mul]
    exact ih _ _
  | measure M branch ih =>
    simp only [applyChannelExt, Matrix.mul_add, Matrix.add_mul]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => ih m _ _

theorem applyChannelExt_sum {W : ℕ} {E ι : Type*} [Fintype E] [DecidableEq E]
    (C : DynamicLineCircuit W) (s : Finset ι)
    (f : ι → Matrix ((Fin W → Bool) × E) ((Fin W → Bool) × E) ℂ) :
    C.applyChannelExt (∑ i ∈ s, f i) = ∑ i ∈ s, C.applyChannelExt (f i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    induction C with
    | nil => rfl
    | unitary L rest ih =>
      simp only [applyChannelExt, Finset.sum_empty, Matrix.mul_zero, Matrix.zero_mul]
      simpa using ih
    | measure M branch ih =>
      simp only [applyChannelExt, Finset.sum_empty, Matrix.mul_zero, Matrix.zero_mul]
      exact Finset.sum_eq_zero fun m _ => by simpa using ih m
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, applyChannelExt_add, ih, Finset.sum_insert ha]

theorem applyChannelExt_seq {W : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (C₁ C₂ : DynamicLineCircuit W) (ρ : Matrix ((Fin W → Bool) × E) ((Fin W → Bool) × E) ℂ) :
    (C₁.seq C₂).applyChannelExt ρ = C₂.applyChannelExt (C₁.applyChannelExt ρ) := by
  induction C₁ generalizing ρ with
  | nil => rfl
  | unitary L rest ih => exact ih _
  | measure M branch ih =>
    simp only [seq, applyChannelExt]
    rw [applyChannelExt_sum]
    exact Finset.sum_congr rfl fun m _ => ih m _

theorem applyChannelExt_ofLineCircuit {W : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (C : LineCircuit W) (ρ : Matrix ((Fin W → Bool) × E) ((Fin W → Bool) × E) ℂ) :
    (ofLineCircuit C).applyChannelExt ρ =
      unitaryChannel (onFirst (κ := E) C.matrix) ρ := by
  induction C generalizing ρ with
  | nil =>
    simp [ofLineCircuit, applyChannelExt, unitaryChannel, LineCircuit.matrix_nil,
      Cslib.Quantum.coe_onFirst]
  | cons L rest ih =>
    simp only [ofLineCircuit, applyChannelExt, ih, unitaryChannel, LineCircuit.matrix_cons,
      Cslib.Quantum.coe_onFirst, Submonoid.coe_mul]
    let M₁ : Matrix (Fin W → Bool) (Fin W → Bool) ℂ := LineCircuit.matrix rest
    let M₂ : Matrix (Fin W → Bool) (Fin W → Bool) ℂ := L.matrix
    have hmul : (M₁ ⊗ₖ (1 : Matrix E E ℂ)) * (M₂ ⊗ₖ (1 : Matrix E E ℂ)) =
        (M₁ * M₂) ⊗ₖ (1 : Matrix E E ℂ) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
    change (M₁ ⊗ₖ (1 : Matrix E E ℂ)) *
        ((M₂ ⊗ₖ (1 : Matrix E E ℂ)) * ρ * (M₂ ⊗ₖ (1 : Matrix E E ℂ))ᴴ) *
        (M₁ ⊗ₖ (1 : Matrix E E ℂ))ᴴ =
      ((M₁ * M₂) ⊗ₖ (1 : Matrix E E ℂ)) * ρ * ((M₁ * M₂) ⊗ₖ (1 : Matrix E E ℂ))ᴴ
    calc
      (M₁ ⊗ₖ (1 : Matrix E E ℂ)) *
          ((M₂ ⊗ₖ (1 : Matrix E E ℂ)) * ρ * (M₂ ⊗ₖ (1 : Matrix E E ℂ))ᴴ) *
          (M₁ ⊗ₖ (1 : Matrix E E ℂ))ᴴ
        = ((M₁ ⊗ₖ (1 : Matrix E E ℂ)) * (M₂ ⊗ₖ (1 : Matrix E E ℂ))) * ρ *
          ((M₁ ⊗ₖ (1 : Matrix E E ℂ)) * (M₂ ⊗ₖ (1 : Matrix E E ℂ)))ᴴ := by
            rw [Matrix.conjTranspose_mul]
            simp only [Matrix.mul_assoc]
      _ = _ := by rw [hmul]

/-- Predicate asserting that a bipartite density/operator matrix `ρ` is supported on basis states
whose ancilla qubits in `anc` are all `false` (`|0⟩`). -/
def SupportedOnAncZero {W : ℕ} {E : Type*} (anc : Finset (Fin W))
    (ρ : Matrix ((Fin W → Bool) × E) ((Fin W → Bool) × E) ℂ) : Prop :=
  ∀ p q : (Fin W → Bool) × E,
    (∃ a ∈ anc, p.1 a = true) ∨ (∃ a ∈ anc, q.1 a = true) → ρ p q = 0

theorem supportedOnAncZero_iff {W : ℕ} {E : Type*} (anc : Finset (Fin W))
    (ρ : Matrix ((Fin W → Bool) × E) ((Fin W → Bool) × E) ℂ) :
    SupportedOnAncZero anc ρ ↔
      ∀ p q : (Fin W → Bool) × E,
        (∃ a ∈ anc, p.1 a = true) ∨ (∃ a ∈ anc, q.1 a = true) → ρ p q = 0 := by
  rfl

/-- Exact implementation of a unitary `U` on the ancilla-zero subspace by a `DynamicLineCircuit W`,
valid with arbitrary finite reference system `E` (i.e. exact equality of CPTP channels on all
states supported on `|0⟩_{anc}`). -/
def ImplementsUnitary {W : ℕ} (C : DynamicLineCircuit W) (anc : Finset (Fin W))
    (U : unitaryGroup (Fin W → Bool) ℂ) : Prop :=
  ∀ (E : Type) [Fintype E] [DecidableEq E]
    (ρ : Matrix ((Fin W → Bool) × E) ((Fin W → Bool) × E) ℂ),
    SupportedOnAncZero anc ρ →
      C.applyChannelExt ρ = unitaryChannel (onFirst (κ := E) U) ρ

theorem implementsUnitary_iff {W : ℕ} (C : DynamicLineCircuit W) (anc : Finset (Fin W))
    (U : unitaryGroup (Fin W → Bool) ℂ) :
    C.ImplementsUnitary anc U ↔
      ∀ (E : Type) [Fintype E] [DecidableEq E]
        (ρ : Matrix ((Fin W → Bool) × E) ((Fin W → Bool) × E) ℂ),
        SupportedOnAncZero anc ρ →
          C.applyChannelExt ρ = unitaryChannel (onFirst (κ := E) U) ρ := by
  rfl

/-- A unitary preserves the ancilla-zero subspace if it maps ancilla-zero basis states to
ancilla-zero states. -/
def PreservesAncZero {W : ℕ} (anc : Finset (Fin W)) (U : unitaryGroup (Fin W → Bool) ℂ) : Prop :=
  ∀ y x : Fin W → Bool, (∀ a ∈ anc, x a = false) → (∃ a ∈ anc, y a = true) →
    (U : Matrix _ _ ℂ) y x = 0

theorem preservesAncZero_iff {W : ℕ} (anc : Finset (Fin W)) (U : unitaryGroup (Fin W → Bool) ℂ) :
    PreservesAncZero anc U ↔
      ∀ y x : Fin W → Bool, (∀ a ∈ anc, x a = false) → (∃ a ∈ anc, y a = true) →
        (U : Matrix _ _ ℂ) y x = 0 := by
  rfl

theorem supportedOnAncZero_unitaryChannel {W : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    {anc : Finset (Fin W)} {U : unitaryGroup (Fin W → Bool) ℂ} (hU : PreservesAncZero anc U)
    {ρ : Matrix ((Fin W → Bool) × E) ((Fin W → Bool) × E) ℂ} (hρ : SupportedOnAncZero anc ρ) :
    SupportedOnAncZero anc (unitaryChannel (onFirst (κ := E) U) ρ) := by
  intro p q hpq
  simp only [unitaryChannel, Cslib.Quantum.coe_onFirst, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_eq_zero fun s _ => ?_
  by_cases hs : ∀ a ∈ anc, s.1 a = false
  · by_cases hr : ∀ a ∈ anc, r.1 a = false
    · rcases hpq with hp | hq
      · rw [hU p.1 s.1 hs hp, zero_mul, zero_mul, zero_mul]
      · rw [hU q.1 r.1 hr hq, zero_mul, star_zero, mul_zero]
    · push Not at hr
      obtain ⟨a, ha, hrt⟩ := hr
      have hrt' : r.1 a = true := Bool.eq_true_of_not_eq_false hrt
      rw [hρ s r (Or.inr ⟨a, ha, hrt'⟩), mul_zero, zero_mul]
  · push Not at hs
    obtain ⟨a, ha, hst⟩ := hs
    have hst' : s.1 a = true := Bool.eq_true_of_not_eq_false hst
    rw [hρ s r (Or.inl ⟨a, ha, hst'⟩), mul_zero, zero_mul]

theorem ImplementsUnitary.seq {W : ℕ} {anc : Finset (Fin W)}
    {C₁ C₂ : DynamicLineCircuit W} {U₁ U₂ : unitaryGroup (Fin W → Bool) ℂ}
    (h₁ : C₁.ImplementsUnitary anc U₁) (hpres : PreservesAncZero anc U₁)
    (h₂ : C₂.ImplementsUnitary anc U₂) :
    (C₁.seq C₂).ImplementsUnitary anc (U₂ * U₁) := by
  intro E _ _ ρ hρ
  rw [applyChannelExt_seq, h₁ E ρ hρ, h₂ E _ (supportedOnAncZero_unitaryChannel hpres hρ)]
  simp only [unitaryChannel, Cslib.Quantum.coe_onFirst, Submonoid.coe_mul]
  let M₂ : Matrix (Fin W → Bool) (Fin W → Bool) ℂ := U₂
  let M₁ : Matrix (Fin W → Bool) (Fin W → Bool) ℂ := U₁
  have hmul : (M₂ ⊗ₖ (1 : Matrix E E ℂ)) * (M₁ ⊗ₖ (1 : Matrix E E ℂ)) =
      (M₂ * M₁) ⊗ₖ (1 : Matrix E E ℂ) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  change (M₂ ⊗ₖ (1 : Matrix E E ℂ)) *
      ((M₁ ⊗ₖ (1 : Matrix E E ℂ)) * ρ * (M₁ ⊗ₖ (1 : Matrix E E ℂ))ᴴ) *
      (M₂ ⊗ₖ (1 : Matrix E E ℂ))ᴴ =
    ((M₂ * M₁) ⊗ₖ (1 : Matrix E E ℂ)) * ρ * ((M₂ * M₁) ⊗ₖ (1 : Matrix E E ℂ))ᴴ
  calc
    (M₂ ⊗ₖ (1 : Matrix E E ℂ)) *
        ((M₁ ⊗ₖ (1 : Matrix E E ℂ)) * ρ * (M₁ ⊗ₖ (1 : Matrix E E ℂ))ᴴ) *
        (M₂ ⊗ₖ (1 : Matrix E E ℂ))ᴴ
      = ((M₂ ⊗ₖ (1 : Matrix E E ℂ)) * (M₁ ⊗ₖ (1 : Matrix E E ℂ))) * ρ *
        ((M₂ ⊗ₖ (1 : Matrix E E ℂ)) * (M₁ ⊗ₖ (1 : Matrix E E ℂ)))ᴴ := by
          rw [Matrix.conjTranspose_mul]
          simp only [Matrix.mul_assoc]
    _ = _ := by rw [hmul]

theorem implementsUnitary_ofLineCircuit {W : ℕ} (anc : Finset (Fin W)) (C : LineCircuit W) :
    (ofLineCircuit C).ImplementsUnitary anc C.matrix := fun _ _ _ ρ _ =>
  applyChannelExt_ofLineCircuit C ρ

end DynamicLineCircuit

end Papers.arxiv_2504_20832
