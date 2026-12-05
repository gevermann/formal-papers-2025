module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. C. Cem Say, "Short and useful quantum
   proofs for sublogarithmic-space verifiers", arXiv:2505.08462,
   https://arxiv.org/abs/2505.08462. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Complexity.Classes.Promise.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Data.Fintype.OfMap
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.Algebraic.Defs
public import Papers.arxiv_2505_08462.CounterMachine

import CslibFrontier.Computability.Circuit.Quantum.Input
import CslibFrontier.Computability.Circuit.Quantum.Parallel
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Space-Bounded Quantum Verifiers and `QMASPACE(s(n))`

This module formalizes Definition 1 (`def:qtm`: quantum Turing machine verifiers with a finite
`k`-qubit register, classical and quantum work tapes, a one-way streaming proof tape, and
algebraic-amplitude selective quantum operations in the sense of Watrous 2003), Definition 2
(`def:QMA`: `QMASPACE(s(n))`), exact density-matrix step semantics with trace and positivity
preservation, space monotonicity, and the sequential composition `composeClassicalQuantum` pairing
a deterministic classical preprocessing machine on `PadSym` with a quantum verifier on the decoded
binary lower track.
-/

public section

namespace Papers.arxiv_2505_08462

open Matrix Cslib.Quantum
open scoped ComplexOrder

/-! ### Selective Quantum Operations with Algebraic Amplitudes -/

/-- A selective quantum operation (Watrous 2003) acting on `k + 1` qubits with classical outcomes
in a finite type `T`, represented by Kraus matrices whose entries are algebraic over `ℚ`. -/
structure SelectiveQuantumOp (k : ℕ) (T : Type) [Fintype T] where
  /-- Operator-sum (Kraus) matrices associated with each measurement outcome `τ ∈ T`. -/
  kraus : T → List (Matrix (Fin (k + 1) → Bool) (Fin (k + 1) → Bool) ℂ)
  /-- Every transition amplitude is an algebraic number (Definition 1, Footnote 3). -/
  algebraic : ∀ τ, ∀ E ∈ kraus τ, ∀ i j, IsAlgebraic ℚ (E i j)
  /-- Trace-preserving completeness: `∑_τ ∑_{E ∈ kraus τ} Eᴴ * E = I`. -/
  complete : ∑ τ : T, ((kraus τ).map fun E => Eᴴ * E).sum = 1

/-- The deterministic identity selective quantum operation producing outcome `τ₀` with probability
1 without modifying the quantum state. -/
noncomputable def SelectiveQuantumOp.deterministic (k : ℕ) {T : Type} [Fintype T] [DecidableEq T]
    (τ₀ : T) : SelectiveQuantumOp k T where
  kraus τ := if τ = τ₀ then [1] else []
  algebraic τ E hE i j := by
    split_ifs at hE with h
    · rw [List.mem_singleton.mp hE]
      by_cases hij : i = j
      · subst hij; simpa using isAlgebraic_one (R := ℚ) (A := ℂ)
      · simpa [Matrix.one_apply, hij] using isAlgebraic_zero (R := ℚ) (A := ℂ)
    · simp at hE
  complete := by
    have hterm : ∀ τ : T,
        (((if τ = τ₀ then [(1 : Matrix (Fin (k + 1) → Bool) (Fin (k + 1) → Bool) ℂ)] else []).map
          fun E => Eᴴ * E).sum) = if τ = τ₀ then 1 else 0 := by
      intro τ; split_ifs <;> simp
    simp_rw [hterm]
    simp

@[simp] theorem SelectiveQuantumOp.deterministic_kraus (k : ℕ) {T : Type} [Fintype T]
    [DecidableEq T] (τ₀ τ : T) :
    (SelectiveQuantumOp.deterministic k τ₀).kraus τ = if τ = τ₀ then [1] else [] := by
  simp [SelectiveQuantumOp.deterministic]

/-- A unitary transformation with algebraic matrix entries, viewed as a selective quantum operation
emitting a fixed outcome `τ₀`. -/
noncomputable def SelectiveQuantumOp.ofUnitary (k : ℕ) {T : Type} [Fintype T] [DecidableEq T]
    (τ₀ : T) (U : Matrix (Fin (k + 1) → Bool) (Fin (k + 1) → Bool) ℂ)
    (hU : Uᴴ * U = 1) (halg : ∀ i j, IsAlgebraic ℚ (U i j)) : SelectiveQuantumOp k T where
  kraus τ := if τ = τ₀ then [U] else []
  algebraic τ E hE i j := by
    split_ifs at hE with h
    · rw [List.mem_singleton.mp hE]; exact halg i j
    · simp at hE
  complete := by
    have hterm : ∀ τ : T,
        (((if τ = τ₀ then [U] else []).map fun E => Eᴴ * E).sum) = if τ = τ₀ then 1 else 0 := by
      intro τ; split_ifs <;> simp [hU]
    simp_rw [hterm]
    simp

/-- A projective measurement with algebraic projectors indexed by `T`. -/
noncomputable def SelectiveQuantumOp.ofProjective (k : ℕ) {T : Type} [Fintype T]
    (P : T → Matrix (Fin (k + 1) → Bool) (Fin (k + 1) → Bool) ℂ)
    (hP : ∑ τ : T, (P τ)ᴴ * P τ = 1)
    (halg : ∀ τ i j, IsAlgebraic ℚ (P τ i j)) : SelectiveQuantumOp k T where
  kraus τ := [P τ]
  algebraic τ E hE i j := by
    rw [List.mem_singleton.mp hE]; exact halg τ i j
  complete := by
    simpa using hP

/-! ### Embedding Local Operations and Proof-Qubit Swaps -/

/-- Embedding a matrix acting on `r` qubits into `N` qubits along wire embedding `e`. -/
noncomputable def embedMatrix {r N : ℕ} (e : Fin r ↪ Fin N)
    (E : Matrix (Fin r → Bool) (Fin r → Bool) ℂ) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  Matrix.of fun y x => if AgreeOff e y x then E (y ∘ e) (x ∘ e) else 0

theorem embedMatrix_one {r N : ℕ} (e : Fin r ↪ Fin N) :
    embedMatrix e 1 = 1 := by
  ext y x
  simp only [embedMatrix, Matrix.of_apply, Matrix.one_apply]
  by_cases h : y = x
  · subst h; simp [AgreeOff.refl]
  · simp only [h, ↓reduceIte]
    split_ifs with ha heq
    · exfalso
      apply h
      rw [← glue_comp_of_agreeOff ha, heq, glue_comp_of_agreeOff (AgreeOff.refl e x)]
    · rfl
    · rfl

theorem embedMatrix_conjTranspose {r N : ℕ} (e : Fin r ↪ Fin N)
    (E : Matrix (Fin r → Bool) (Fin r → Bool) ℂ) :
    (embedMatrix e E)ᴴ = embedMatrix e Eᴴ := by
  ext y x
  simp only [embedMatrix, Matrix.conjTranspose_apply, Matrix.of_apply]
  by_cases ha : AgreeOff e x y
  · simp [ha, ha.symm]
  · have hna : ¬ AgreeOff e y x := fun h => ha h.symm
    simp [ha, hna]

theorem embedMatrix_mul {r N : ℕ} (e : Fin r ↪ Fin N)
    (A B : Matrix (Fin r → Bool) (Fin r → Bool) ℂ) :
    embedMatrix e A * embedMatrix e B = embedMatrix e (A * B) := by
  ext y x
  simp only [Matrix.mul_apply, embedMatrix, Matrix.of_apply]
  by_cases ha : AgreeOff e y x
  · simp only [ha, ↓reduceIte]
    have hterm : ∀ z : Fin N → Bool,
        (if AgreeOff e y z then A (y ∘ e) (z ∘ e) else 0) *
        (if AgreeOff e z x then B (z ∘ e) (x ∘ e) else 0) =
        if AgreeOff e z x then A (y ∘ e) (z ∘ e) * B (z ∘ e) (x ∘ e) else 0 := by
      intro z
      by_cases hz : AgreeOff e z x
      · simp [hz, ha.trans hz.symm]
      · simp [hz]
    simp_rw [hterm]
    exact sum_agreeOff_comp e x fun w => A (y ∘ e) w * B w (x ∘ e)
  · simp only [ha, ↓reduceIte]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hz : AgreeOff e y z
    · have hzx : ¬ AgreeOff e z x := fun h => ha (hz.trans h)
      simp [hz, hzx]
    · simp [hz]

theorem embedMatrix_zero {r N : ℕ} (e : Fin r ↪ Fin N) :
    embedMatrix e 0 = 0 := by
  ext y x; simp [embedMatrix]

theorem embedMatrix_add {r N : ℕ} (e : Fin r ↪ Fin N)
    (A B : Matrix (Fin r → Bool) (Fin r → Bool) ℂ) :
    embedMatrix e (A + B) = embedMatrix e A + embedMatrix e B := by
  ext y x; simp only [embedMatrix, Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp

theorem embedMatrix_sum {r N : ℕ} {ι : Type*} (e : Fin r ↪ Fin N) (s : Finset ι)
    (f : ι → Matrix (Fin r → Bool) (Fin r → Bool) ℂ) :
    embedMatrix e (∑ i ∈ s, f i) = ∑ i ∈ s, embedMatrix e (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [embedMatrix_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, embedMatrix_add, ih, Finset.sum_insert ha]

theorem embedMatrix_list_sum {r N : ℕ} (e : Fin r ↪ Fin N)
    (l : List (Matrix (Fin r → Bool) (Fin r → Bool) ℂ)) :
    embedMatrix e l.sum = (l.map (embedMatrix e)).sum := by
  induction l with
  | nil => simp [embedMatrix_zero]
  | cons a l ih => simp [embedMatrix_add, ih]

/-- Active `k + 1` qubits in the `(k + B + m)`-qubit register: the `k` finite-register qubits
`0, ..., k - 1` together with quantum work-tape cell `q ∈ Fin B`. -/
@[expose] def activeEmb (k B m : ℕ) (q : Fin B) : Fin (k + 1) ↪ Fin (k + B + m) where
  toFun i :=
    if h : i.1 < k then ⟨i.1, by omega⟩
    else ⟨k + q.1, by omega⟩
  inj' i j hij := by
    ext
    dsimp only at hij
    split_ifs at hij with hi hj hj
    · simpa using congrArg Fin.val hij
    · have := congrArg Fin.val hij; dsimp at this; omega
    · have := congrArg Fin.val hij; dsimp at this; omega
    · omega

/-- Unitary matrix swapping qubits `i` and `j` of an `N`-qubit register. -/
noncomputable def swapQubitMatrix {N : ℕ} (i j : Fin N) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  let σ : Equiv.Perm (Fin N → Bool) := Equiv.arrowCongr (Equiv.swap i j) (Equiv.refl Bool)
  Matrix.of fun y x => if y = σ x then 1 else 0

theorem swapQubitMatrix_conjTranspose_mul_self {N : ℕ} (i j : Fin N) :
    (swapQubitMatrix i j)ᴴ * swapQubitMatrix i j = 1 := by
  let σ : Equiv.Perm (Fin N → Bool) := Equiv.arrowCongr (Equiv.swap i j) (Equiv.refl Bool)
  have hσ_inv : ∀ z, σ (σ z) = z := fun z => by
    ext a; simp [σ, Equiv.arrowCongr_apply]
  ext y x
  simp only [swapQubitMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single (σ y)]
  · have h1 : σ y = (Equiv.arrowCongr (Equiv.swap i j) (Equiv.refl Bool)) y := rfl
    by_cases h : y = x
    · subst h; simp [h1]
    · have hne : σ y ≠ (Equiv.arrowCongr (Equiv.swap i j) (Equiv.refl Bool)) x :=
        fun heq => h (σ.injective heq)
      simp [h, hne]
  · intro b _ hb
    have hne : b ≠ (Equiv.arrowCongr (Equiv.swap i j) (Equiv.refl Bool)) y := hb
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem trace_sum_kraus_conj {ι : Type*} [Fintype ι]
    (Es : List (Matrix ι ι ℂ)) (ρ : Matrix ι ι ℂ) :
    ((Es.map fun E => E * ρ * Eᴴ).sum).trace =
      (((Es.map fun E => Eᴴ * E).sum) * ρ).trace := by
  induction Es with
  | nil => simp
  | cons E Es ih =>
    simp only [List.map_cons, List.sum_cons, Matrix.trace_add, Matrix.add_mul, ih]
    congr 1
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc]

private theorem posSemidef_conj_mul {ι : Type*} [Fintype ι]
    {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (E : Matrix ι ι ℂ) :
    (E * ρ * Eᴴ).PosSemidef := by
  simpa [Matrix.mul_assoc] using hρ.mul_mul_conjTranspose_same E

private theorem posSemidef_list_sum {ι : Type*}
    (l : List (Matrix ι ι ℂ)) (hl : ∀ M ∈ l, M.PosSemidef) : l.sum.PosSemidef := by
  induction l with
  | nil => exact Matrix.PosSemidef.zero
  | cons M l ih =>
    exact (hl M (List.mem_cons_self ..)).add (ih fun N hN => hl N (List.mem_cons_of_mem _ hN))

private theorem posSemidef_finset_sum {α ι : Type*}
    (s : Finset α) (f : α → Matrix ι ι ℂ) (hf : ∀ a ∈ s, (f a).PosSemidef) :
    (∑ a ∈ s, f a).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Matrix.PosSemidef.zero : (0 : Matrix ι ι ℂ).PosSemidef)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self ..)).add (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private theorem trace_re_nonneg_of_posSemidef {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℂ} (hM : M.PosSemidef) : 0 ≤ M.trace.re := by
  rw [Matrix.trace, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  have hdiag : (0 : ℂ) ≤ M i i := by
    simpa using hM.2 (Finsupp.single i (1 : ℂ))
  exact (Complex.le_def.mp hdiag).1

/-! ### Definition 1 (`def:qtm`): Quantum Verifier -/

/-- **Definition 1 (`def:qtm`)**: A quantum verifier (11-tuple
`(S, Σ, K, T, k, δ₁, δ₂, s₀, τ₀, sAcc, sRej)`) operating on a read-only two-way input tape,
a two-way classical work tape, a two-way quantum work tape, a one-way streaming proof tape,
a finite `k`-qubit quantum register, and a classical measurement register. -/
structure QuantumVerifier (α : Type) where
  /-- Finite set of classical states `S`. -/
  S : Type
  /-- `Fintype` instance for `S`. -/
  [fintypeS : Fintype S]
  /-- `DecidableEq` instance for `S`. -/
  [decEqS : DecidableEq S]
  /-- Finite classical work alphabet `K`. -/
  K : Type
  /-- `Fintype` instance for `K`. -/
  [fintypeK : Fintype K]
  /-- `DecidableEq` instance for `K`. -/
  [decEqK : DecidableEq K]
  /-- Blank symbol on the classical work tape. -/
  blank : K
  /-- Finite set of measurement register values `T`. -/
  T : Type
  /-- `Fintype` instance for `T`. -/
  [fintypeT : Fintype T]
  /-- `DecidableEq` instance for `T`. -/
  [decEqT : DecidableEq T]
  /-- Number of qubits in the finite quantum register (`k > 0`). -/
  k : ℕ
  hk : 0 < k
  /-- Initial classical state `s₀`. -/
  s₀ : S
  /-- Initial measurement register value `τ₀`. -/
  τ₀ : T
  /-- Accepting halting state (`sAcc ≠ sRej`). -/
  sAcc : S
  /-- Rejecting halting state (`sAcc ≠ sRej`). -/
  sRej : S
  hAccNeRej : sAcc ≠ sRej
  /-- First-stage transition function `δ₁` on non-halting states: selective quantum operation
  with algebraic Kraus matrices on `k + 1` qubits. -/
  δ₁ : { s : S // s ≠ sAcc ∧ s ≠ sRej } → TapeSym α → K → SelectiveQuantumOp k T
  /-- Second-stage transition function `δ₂`: `(s', κ', dI, dC, dQ, dP)`. -/
  δ₂ : { s : S // s ≠ sAcc ∧ s ≠ sRej } → TapeSym α → K → T →
    S × K × Move × Move × Move × Bool

instance {α : Type} (V : QuantumVerifier α) : Fintype V.S := V.fintypeS
instance {α : Type} (V : QuantumVerifier α) : DecidableEq V.S := V.decEqS
instance {α : Type} (V : QuantumVerifier α) : Fintype V.K := V.fintypeK
instance {α : Type} (V : QuantumVerifier α) : DecidableEq V.K := V.decEqK
instance {α : Type} (V : QuantumVerifier α) : Fintype V.T := V.fintypeT
instance {α : Type} (V : QuantumVerifier α) : DecidableEq V.T := V.decEqT

/-! ### Exact Classical-Quantum State & Step Semantics -/

/-- Classical configuration of a quantum verifier on an input of length `n`, work-tape budget
`B` cells, and an `m`-qubit proof tape. -/
@[ext] structure QCfg {α : Type} (V : QuantumVerifier α) (n B m : ℕ) where
  /-- Current classical finite-control state. -/
  s : V.S
  /-- Most recent measurement register outcome `τ ∈ V.T`. -/
  τ : V.T
  /-- Input tape head position in `[0, n + 1]`. -/
  posI : Fin (n + 2)
  /-- Classical work tape head position in `[0, B - 1]`. -/
  posC : Fin B
  /-- Classical work tape contents on cells `[0, B - 1]`. -/
  tapeC : Fin B → V.K
  /-- Quantum work tape head position in `[0, B - 1]`. -/
  posQ : Fin B
  /-- One-way streaming proof tape head position in `[0, m]`. -/
  posP : Fin (m + 1)

/-- Equivalence exhibiting finiteness of `QCfg V n B m`. -/
def qCfgEquiv {α : Type} (V : QuantumVerifier α) (n B m : ℕ) :
    QCfg V n B m ≃
      V.S × V.T × Fin (n + 2) × Fin B × (Fin B → V.K) × Fin B × Fin (m + 1) where
  toFun c := (c.s, c.τ, c.posI, c.posC, c.tapeC, c.posQ, c.posP)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2⟩
  left_inv c := by cases c; rfl
  right_inv _ := rfl

instance {α : Type} (V : QuantumVerifier α) (n B m : ℕ) : Fintype (QCfg V n B m) :=
  Fintype.ofEquiv _ (qCfgEquiv V n B m).symm

noncomputable instance {α : Type} (V : QuantumVerifier α) (n B m : ℕ) :
    DecidableEq (QCfg V n B m) :=
  Classical.decEq _

/-- Move a bounded head position `Fin L` safely (clamped to `[0, L - 1]`). -/
@[expose] def moveFin {L : ℕ} (_hL : 0 < L) (p : Fin L) : Move → Fin L
  | .left => ⟨p.1 - 1, by omega⟩
  | .stay => p
  | .right => if h : p.1 + 1 < L then ⟨p.1 + 1, h⟩ else p

/-- Initial classical configuration of `V` on input length `n`, space `B > 0`, proof length `m`. -/
@[expose] def QuantumVerifier.initQCfg {α : Type} (V : QuantumVerifier α)
    (n : ℕ) {B : ℕ} (hB : 0 < B) (m : ℕ) : QCfg V n B m where
  s := V.s₀
  τ := V.τ₀
  posI := ⟨0, by omega⟩
  posC := ⟨0, hB⟩
  tapeC := fun _ => V.blank
  posQ := ⟨0, hB⟩
  posP := ⟨0, by omega⟩

/-- Proof-qubit embedding `Fin m ↪ Fin (k + B + m)` placing the proof on the last `m` qubits. -/
@[expose] def proofEmb (k B m : ℕ) : Fin m ↪ Fin (k + B + m) where
  toFun i := ⟨k + B + i.1, by omega⟩
  inj' i j h := by ext; have := congrArg Fin.val h; dsimp at this; omega

/-- Full classical-quantum density state of `V`: a block-diagonal density matrix assigning to each
classical configuration `c` an unnormalized density matrix on the `k + B + m` qubits. -/
abbrev QState {α : Type} (V : QuantumVerifier α) (n B m : ℕ) : Type :=
  QCfg V n B m → Matrix (Fin (V.k + B + m) → Bool) (Fin (V.k + B + m) → Bool) ℂ

/-- Pure initial quantum state `|0^k⟩ ⊗ |0^B⟩ ⊗ |ψ⟩` as a density matrix `|Φ₀⟩⟨Φ₀|`. -/
noncomputable def initDensityMatrix (k B m : ℕ) (ψ : Qubits m) :
    Matrix (Fin (k + B + m) → Bool) (Fin (k + B + m) → Bool) ℂ :=
  let Φ : Qubits (k + B + m) := embedState (proofEmb k B m) (fun _ => false) ψ
  Matrix.of fun y x => Φ.ofLp y * star (Φ.ofLp x)

theorem posSemidef_initDensityMatrix (k B m : ℕ) (ψ : Qubits m) :
    (initDensityMatrix k B m ψ).PosSemidef := by
  let Φ : Qubits (k + B + m) := embedState (proofEmb k B m) (fun _ => false) ψ
  have heq : initDensityMatrix k B m ψ = Matrix.vecMulVec Φ.ofLp (star Φ.ofLp) := by
    ext y x; simp [initDensityMatrix, Matrix.vecMulVec_apply, Φ]
  rw [heq]
  exact Matrix.posSemidef_vecMulVec_self_star Φ.ofLp

theorem trace_initDensityMatrix (k B m : ℕ) (ψ : Qubits m) :
    (initDensityMatrix k B m ψ).trace = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
  let Φ : Qubits (k + B + m) := embedState (proofEmb k B m) (fun _ => false) ψ
  have hnorm : ‖Φ‖ = ‖ψ‖ := LinearIsometry.norm_map _ ψ
  have htr : (initDensityMatrix k B m ψ).trace = ∑ y, Φ.ofLp y * star (Φ.ofLp y) := rfl
  rw [htr]
  have hterm : ∀ y, Φ.ofLp y * star (Φ.ofLp y) = ((‖Φ.ofLp y‖ ^ 2 : ℝ) : ℂ) := fun y => by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [hterm]
  rw [← Complex.ofReal_sum, ← EuclideanSpace.norm_sq_eq, hnorm]

/-- Initial classical-quantum state of `V` on input length `n`, space `B > 0`, and proof `ψ`. -/
@[expose] noncomputable def QuantumVerifier.initQState {α : Type} (V : QuantumVerifier α)
    (n : ℕ) {B : ℕ} (hB : 0 < B) (m : ℕ) (ψ : Qubits m) : QState V n B m :=
  fun c => if c = V.initQCfg n hB m then initDensityMatrix V.k B m ψ else 0

/-- Next classical configuration produced by `δ₂` on outcome `τ`. -/
@[expose] def QuantumVerifier.nextQCfg {α : Type} (V : QuantumVerifier α)
    (w : List α) {B : ℕ} (hB : 0 < B) {m : ℕ}
    (c : QCfg V w.length B m) (hnh : c.s ≠ V.sAcc ∧ c.s ≠ V.sRej) (τ : V.T) :
    QCfg V w.length B m :=
  let (s', κ', dI, dC, dQ, dP) := V.δ₂ ⟨c.s, hnh⟩ (readInput w c.posI.1) (c.tapeC c.posC) τ
  { s := s'
    τ := τ
    posI := moveFin (by omega) c.posI dI
    posC := moveFin hB c.posC dC
    tapeC := Function.update c.tapeC c.posC κ'
    posQ := moveFin hB c.posQ dQ
    posP := if dP then moveFin (by omega) c.posP .right else c.posP }

/-- Quantum state contribution from configuration `c` and outcome `τ` during one step. -/
@[expose] noncomputable def QuantumVerifier.branchMatrix {α : Type} (V : QuantumVerifier α)
    (w : List α) {B m : ℕ} (c : QCfg V w.length B m)
    (hnh : c.s ≠ V.sAcc ∧ c.s ≠ V.sRej) (τ : V.T)
    (ρc : Matrix (Fin (V.k + B + m) → Bool) (Fin (V.k + B + m) → Bool) ℂ) :
    Matrix (Fin (V.k + B + m) → Bool) (Fin (V.k + B + m) → Bool) ℂ :=
  let σ := readInput w c.posI.1
  let κ := c.tapeC c.posC
  let Eop := V.δ₁ ⟨c.s, hnh⟩ σ κ
  let e := activeEmb V.k B m c.posQ
  let ρ1 := ((Eop.kraus τ).map fun E => embedMatrix e E * ρc * (embedMatrix e E)ᴴ).sum
  let dP := (V.δ₂ ⟨c.s, hnh⟩ σ κ τ).2.2.2.2.2
  if hswap : dP = true ∧ c.posP.1 < m then
    let U := swapQubitMatrix (N := V.k + B + m) ⟨0, by omega⟩ ⟨V.k + B + c.posP.1, by omega⟩
    U * ρ1 * Uᴴ
  else ρ1

/-- Exact one-step density-matrix evolution of a quantum verifier `V`. -/
@[expose] noncomputable def QuantumVerifier.stepQState {α : Type} (V : QuantumVerifier α)
    (w : List α) {B : ℕ} (hB : 0 < B) {m : ℕ} (ρ : QState V w.length B m) :
    QState V w.length B m :=
  fun c' =>
    ∑ c : QCfg V w.length B m,
      if h : c.s ≠ V.sAcc ∧ c.s ≠ V.sRej then
        ∑ τ : V.T, if V.nextQCfg w hB c h τ = c' then V.branchMatrix w c h τ (ρ c) else 0
      else
        if c = c' then ρ c else 0

/-- Trace preservation of `stepQState`. -/
theorem QuantumVerifier.trace_stepQState {α : Type} (V : QuantumVerifier α)
    (w : List α) {B : ℕ} (hB : 0 < B) {m : ℕ} (ρ : QState V w.length B m) :
    ∑ c', (V.stepQState w hB ρ c').trace = ∑ c, (ρ c).trace := by
  simp only [stepQState, Matrix.trace_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases h : c.s ≠ V.sAcc ∧ c.s ≠ V.sRej
  · simp only [dite_eq_left_of_eq_true (eq_true h), Matrix.trace_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ τ : V.T,
        (∑ c', (if V.nextQCfg w hB c h τ = c' then V.branchMatrix w c h τ (ρ c) else 0).trace) =
        (V.branchMatrix w c h τ (ρ c)).trace := fun τ => by
      simp [apply_ite Matrix.trace]
    simp_rw [hinner]
    have hswap_tr : ∀ τ : V.T,
        (V.branchMatrix w c h τ (ρ c)).trace =
        ((((V.δ₁ ⟨c.s, h⟩ (readInput w c.posI.1) (c.tapeC c.posC)).kraus τ).map
          fun E => (embedMatrix (activeEmb V.k B m c.posQ) E)ᴴ *
            embedMatrix (activeEmb V.k B m c.posQ) E).sum * ρ c).trace := fun τ => by
      simp only [branchMatrix]
      have htr := trace_sum_kraus_conj
        (((V.δ₁ ⟨c.s, h⟩ (readInput w c.posI.1) (c.tapeC c.posC)).kraus τ).map
          (embedMatrix (activeEmb V.k B m c.posQ))) (ρ c)
      simp only [List.map_map, Function.comp_def] at htr
      split_ifs with hswap
      · rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc,
          swapQubitMatrix_conjTranspose_mul_self, Matrix.one_mul]
        exact htr
      · exact htr
    simp_rw [hswap_tr, ← Matrix.trace_sum, ← Finset.sum_mul]
    have hcomp :
        (∑ τ : V.T, (((V.δ₁ ⟨c.s, h⟩ (readInput w c.posI.1) (c.tapeC c.posC)).kraus τ).map
          fun E => (embedMatrix (activeEmb V.k B m c.posQ) E)ᴴ *
            embedMatrix (activeEmb V.k B m c.posQ) E).sum) = 1 := by
      have hmap : ∀ τ : V.T,
          (((V.δ₁ ⟨c.s, h⟩ (readInput w c.posI.1) (c.tapeC c.posC)).kraus τ).map
            fun E => (embedMatrix (activeEmb V.k B m c.posQ) E)ᴴ *
              embedMatrix (activeEmb V.k B m c.posQ) E).sum =
          embedMatrix (activeEmb V.k B m c.posQ)
            (((V.δ₁ ⟨c.s, h⟩ (readInput w c.posI.1) (c.tapeC c.posC)).kraus τ).map
              fun E => Eᴴ * E).sum := fun τ => by
        rw [embedMatrix_list_sum, List.map_map]
        congr 1; apply List.map_congr_left
        intro E _; simp [embedMatrix_conjTranspose, embedMatrix_mul]
      simp_rw [hmap, ← embedMatrix_sum, (V.δ₁ _ _ _).complete, embedMatrix_one]
    rw [hcomp, Matrix.one_mul]
  · simp only [h, ↓reduceDIte]
    simp [apply_ite Matrix.trace]

/-- Positivity preservation of `stepQState`. -/
theorem QuantumVerifier.posSemidef_stepQState {α : Type} (V : QuantumVerifier α)
    (w : List α) {B : ℕ} (hB : 0 < B) {m : ℕ} {ρ : QState V w.length B m}
    (hρ : ∀ c, (ρ c).PosSemidef) (c' : QCfg V w.length B m) :
    (V.stepQState w hB ρ c').PosSemidef := by
  simp only [stepQState]
  refine posSemidef_finset_sum _ _ fun c _ => ?_
  by_cases h : c.s ≠ V.sAcc ∧ c.s ≠ V.sRej
  · simp only [dite_eq_left_of_eq_true (eq_true h)]
    refine posSemidef_finset_sum _ _ fun τ _ => ?_
    split_ifs
    · simp only [branchMatrix]
      have h1 : (((V.δ₁ ⟨c.s, h⟩ (readInput w c.posI.1) (c.tapeC c.posC)).kraus τ).map
          fun E => embedMatrix (activeEmb V.k B m c.posQ) E * ρ c *
            (embedMatrix (activeEmb V.k B m c.posQ) E)ᴴ).sum.PosSemidef :=
        posSemidef_list_sum _ fun M hM => by
          obtain ⟨E, _, rfl⟩ := List.mem_map.mp hM
          exact posSemidef_conj_mul (hρ c) _
      split_ifs
      · exact posSemidef_conj_mul h1 _
      · exact h1
    · exact Matrix.PosSemidef.zero
  · simp only [h, ↓reduceDIte]
    split_ifs
    · exact hρ c
    · exact Matrix.PosSemidef.zero

/-- State of `V` after `t` steps on input `w`, space bound `B`, and `m`-qubit proof `ψ`. -/
@[expose] noncomputable def QuantumVerifier.runQState {α : Type} (V : QuantumVerifier α)
    (w : List α) {B : ℕ} (hB : 0 < B) (m : ℕ) (ψ : Qubits m) (t : ℕ) :
    QState V w.length B m :=
  (V.stepQState w hB)^[t] (V.initQState w.length hB m ψ)

theorem QuantumVerifier.posSemidef_runQState {α : Type} (V : QuantumVerifier α)
    (w : List α) {B : ℕ} (hB : 0 < B) (m : ℕ) (ψ : Qubits m) (t : ℕ) :
    ∀ c, (V.runQState w hB m ψ t c).PosSemidef := by
  induction t with
  | zero =>
    intro c
    simp only [runQState, Function.iterate_zero_apply, initQState]
    split_ifs
    · exact posSemidef_initDensityMatrix _ _ _ _
    · exact Matrix.PosSemidef.zero
  | succ t ih =>
    rw [runQState, Function.iterate_succ_apply']
    exact fun c => V.posSemidef_stepQState w hB ih c

theorem QuantumVerifier.trace_runQState {α : Type} (V : QuantumVerifier α)
    (w : List α) {B : ℕ} (hB : 0 < B) (m : ℕ) (ψ : Qubits m) (t : ℕ) :
    ∑ c, (V.runQState w hB m ψ t c).trace = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
  induction t with
  | zero =>
    simp [runQState, initQState, apply_ite Matrix.trace, trace_initDensityMatrix]
  | succ t ih =>
    rw [runQState, Function.iterate_succ_apply', V.trace_stepQState, ← runQState, ih]

/-- Acceptance probability of `V` on input `w` and `m`-qubit proof `ψ` after `t` steps. -/
@[expose] noncomputable def QuantumVerifier.acceptProbAt {α : Type} (V : QuantumVerifier α)
    (w : List α) {B : ℕ} (hB : 0 < B) (m : ℕ) (ψ : Qubits m) (t : ℕ) : ℝ :=
  ∑ c : QCfg V w.length B m, if c.s = V.sAcc then (V.runQState w hB m ψ t c).trace.re else 0

/-- Rejection probability of `V` on input `w` and `m`-qubit proof `ψ` after `t` steps. -/
@[expose] noncomputable def QuantumVerifier.rejectProbAt {α : Type} (V : QuantumVerifier α)
    (w : List α) {B : ℕ} (hB : 0 < B) (m : ℕ) (ψ : Qubits m) (t : ℕ) : ℝ :=
  ∑ c : QCfg V w.length B m, if c.s = V.sRej then (V.runQState w hB m ψ t c).trace.re else 0

private theorem trace_re_step_ge_of_halt {α : Type} (V : QuantumVerifier α)
    (w : List α) {B : ℕ} (hB : 0 < B) {m : ℕ} {ρ : QState V w.length B m}
    (hρ : ∀ c, (ρ c).PosSemidef) {c' : QCfg V w.length B m}
    (hc' : c'.s = V.sAcc ∨ c'.s = V.sRej) :
    (ρ c').trace.re ≤ (V.stepQState w hB ρ c').trace.re := by
  simp only [QuantumVerifier.stepQState, Matrix.trace_sum, Complex.re_sum]
  have hsingle : (ρ c').trace.re =
      (if h : c'.s ≠ V.sAcc ∧ c'.s ≠ V.sRej then
        ∑ τ : V.T, if V.nextQCfg w hB c' h τ = c' then V.branchMatrix w c' h τ (ρ c') else 0
      else if c' = c' then ρ c' else 0).trace.re := by
    have hnot : ¬ (c'.s ≠ V.sAcc ∧ c'.s ≠ V.sRej) := by tauto
    simp [hnot]
  rw [hsingle]
  refine Finset.single_le_sum (f := fun c : QCfg V w.length B m =>
    (if h : c.s ≠ V.sAcc ∧ c.s ≠ V.sRej then
      ∑ τ : V.T, if V.nextQCfg w hB c h τ = c' then V.branchMatrix w c h τ (ρ c) else 0
    else if c = c' then ρ c else 0).trace.re) (fun c _ => ?_) (Finset.mem_univ c')
  apply trace_re_nonneg_of_posSemidef
  by_cases h : c.s ≠ V.sAcc ∧ c.s ≠ V.sRej
  · simp only [dite_eq_left_of_eq_true (eq_true h)]
    refine posSemidef_finset_sum _ _ fun τ _ => ?_
    split_ifs
    · simp only [QuantumVerifier.branchMatrix]
      have h1 : (((V.δ₁ ⟨c.s, h⟩ (readInput w c.posI.1) (c.tapeC c.posC)).kraus τ).map
          fun E => embedMatrix (activeEmb V.k B m c.posQ) E * ρ c *
            (embedMatrix (activeEmb V.k B m c.posQ) E)ᴴ).sum.PosSemidef :=
        posSemidef_list_sum _ fun M hM => by
          obtain ⟨E, _, rfl⟩ := List.mem_map.mp hM
          exact posSemidef_conj_mul (hρ c) _
      split_ifs
      · exact posSemidef_conj_mul h1 _
      · exact h1
    · exact Matrix.PosSemidef.zero
  · simp only [h, ↓reduceDIte]
    split_ifs
    · exact hρ c
    · exact Matrix.PosSemidef.zero

/-- Acceptance probability is monotone nondecreasing in the step count `t`. -/
theorem QuantumVerifier.acceptProbAt_mono {α : Type} (V : QuantumVerifier α)
    (w : List α) {B : ℕ} (hB : 0 < B) (m : ℕ) (ψ : Qubits m) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    V.acceptProbAt w hB m ψ t₁ ≤ V.acceptProbAt w hB m ψ t₂ := by
  simp only [acceptProbAt]
  induction ht with
  | refl => exact le_rfl
  | step _ ih =>
    refine ih.trans (Finset.sum_le_sum fun c _ => ?_)
    split_ifs with ha
    · conv_rhs => rw [runQState, Function.iterate_succ_apply', ← runQState]
      exact trace_re_step_ge_of_halt V w hB (V.posSemidef_runQState w hB m ψ _) (Or.inl ha)
    · exact le_rfl

/-- Rejection probability is monotone nondecreasing in the step count `t`. -/
theorem QuantumVerifier.rejectProbAt_mono {α : Type} (V : QuantumVerifier α)
    (w : List α) {B : ℕ} (hB : 0 < B) (m : ℕ) (ψ : Qubits m) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    V.rejectProbAt w hB m ψ t₁ ≤ V.rejectProbAt w hB m ψ t₂ := by
  simp only [rejectProbAt]
  induction ht with
  | refl => exact le_rfl
  | step _ ih =>
    refine ih.trans (Finset.sum_le_sum fun c _ => ?_)
    split_ifs with hr
    · conv_rhs => rw [runQState, Function.iterate_succ_apply', ← runQState]
      exact trace_re_step_ge_of_halt V w hB (V.posSemidef_runQState w hB m ψ _) (Or.inr hr)
    · exact le_rfl

/-- For any unit proof `ψ`, acceptance and rejection probabilities are nonnegative and sum to
at most `1`. -/
theorem QuantumVerifier.acceptProbAt_add_rejectProbAt_le_one {α : Type} (V : QuantumVerifier α)
    (w : List α) {B : ℕ} (hB : 0 < B) (m : ℕ) {ψ : Qubits m} (hψ : ‖ψ‖ = 1) (t : ℕ) :
    V.acceptProbAt w hB m ψ t + V.rejectProbAt w hB m ψ t ≤ 1 := by
  have htot : (∑ c : QCfg V w.length B m, (V.runQState w hB m ψ t c).trace.re) = 1 := by
    have ht := congrArg Complex.re (V.trace_runQState w hB m ψ t)
    simp only [Complex.re_sum, Complex.ofReal_re, hψ, one_pow] at ht
    exact ht
  rw [acceptProbAt, rejectProbAt, ← Finset.sum_add_distrib, ← htot]
  refine Finset.sum_le_sum fun c _ => ?_
  have hnn : 0 ≤ (V.runQState w hB m ψ t c).trace.re :=
    trace_re_nonneg_of_posSemidef (V.posSemidef_runQState w hB m ψ t c)
  by_cases ha : c.s = V.sAcc
  · simp [ha, V.hAccNeRej]
  · by_cases hr : c.s = V.sRej
    · simp [hr, V.hAccNeRej.symm]
    · simp [ha, hr, hnn]

/-- Boundary and work-tape space safety throughout computation: on every reachable non-halting
classical configuration (nonzero density block) at any step `r`, no head attempts to move off its
tape bounds (`[0, |w| + 1]` for input, `[0, B - 1]` for classical and quantum work tapes). -/
@[expose] def QuantumVerifier.SafeWork {α : Type} (V : QuantumVerifier α)
    (w : List α) {B : ℕ} (hB : 0 < B) (m : ℕ) (ψ : Qubits m) : Prop :=
  ∀ r : ℕ, ∀ c : QCfg V w.length B m,
    V.runQState w hB m ψ r c ≠ 0 →
    ∀ hnh : c.s ≠ V.sAcc ∧ c.s ≠ V.sRej, ∀ τ : V.T,
      let (_, _, dI, dC, dQ, _) := V.δ₂ ⟨c.s, hnh⟩ (readInput w c.posI.1) (c.tapeC c.posC) τ
      (c.posI.1 = 0 → dI ≠ .left) ∧
      (c.posI.1 = w.length + 1 → dI ≠ .right) ∧
      (c.posC.1 = 0 → dC ≠ .left) ∧
      (c.posC.1 + 1 = B → dC ≠ .right) ∧
      (c.posQ.1 = 0 → dQ ≠ .left) ∧
      (c.posQ.1 + 1 = B → dQ ≠ .right)

/-! ### Definition 2 (`def:QMA`): `QMASPACE(s(n))` -/

/-- **Definition 2 (`def:QMA`)** with explicit proof-length bound `mBound`: a promise problem `A`
lies in `QMASPACE(s(n))` with proof length at most `mBound(n)` if there is a polynomial-time
quantum verifier `V` running within space `O(s(n))` on *all* inputs `w ∈ Σ^*` (including those
outside the promise) that accepts yes-instances with probability `≥ 2/3` for some proof of length
`≤ mBound(|w|)` and rejects no-instances with probability `≥ 2/3` for every proof. -/
@[expose] def InQMASPACEWithProofLen {α : Type}
    (A : Cslib.Complexity.PromiseProblem (List α)) (s mBound : ℕ → ℕ) : Prop :=
  ∃ (V : QuantumVerifier α) (c₁ c₂ : ℕ) (T : Polynomial ℕ),
    (∀ (w : List α) (m : ℕ) (ψ : Qubits m), ‖ψ‖ = 1 →
      V.SafeWork w (Nat.succ_pos (c₁ * s w.length + c₂)) m ψ) ∧
    (∀ w ∈ A.yes, ∃ m ≤ mBound w.length, ∃ ψ : Qubits m, ‖ψ‖ = 1 ∧
      2 / 3 ≤ V.acceptProbAt w (Nat.succ_pos (c₁ * s w.length + c₂)) m ψ (T.eval w.length)) ∧
    (∀ w ∈ A.no, ∀ (m : ℕ) (ψ : Qubits m), ‖ψ‖ = 1 →
      2 / 3 ≤ V.rejectProbAt w (Nat.succ_pos (c₁ * s w.length + c₂)) m ψ (T.eval w.length))

/-- **Definition 2 (`def:QMA`)**: `A ∈ QMASPACE(s(n))`. -/
@[expose] def InQMASPACE {α : Type}
    (A : Cslib.Complexity.PromiseProblem (List α)) (s : ℕ → ℕ) : Prop :=
  ∃ (V : QuantumVerifier α) (c₁ c₂ : ℕ) (T : Polynomial ℕ),
    (∀ (w : List α) (m : ℕ) (ψ : Qubits m), ‖ψ‖ = 1 →
      V.SafeWork w (Nat.succ_pos (c₁ * s w.length + c₂)) m ψ) ∧
    (∀ w ∈ A.yes, ∃ (m : ℕ) (ψ : Qubits m), ‖ψ‖ = 1 ∧
      2 / 3 ≤ V.acceptProbAt w (Nat.succ_pos (c₁ * s w.length + c₂)) m ψ (T.eval w.length)) ∧
    (∀ w ∈ A.no, ∀ (m : ℕ) (ψ : Qubits m), ‖ψ‖ = 1 →
      2 / 3 ≤ V.rejectProbAt w (Nat.succ_pos (c₁ * s w.length + c₂)) m ψ (T.eval w.length))

theorem InQMASPACEWithProofLen.inQMASPACE {α : Type}
    {A : Cslib.Complexity.PromiseProblem (List α)} {s mBound : ℕ → ℕ}
    (h : InQMASPACEWithProofLen A s mBound) : InQMASPACE A s := by
  obtain ⟨V, c₁, c₂, T, hsafe, hyes, hno⟩ := h
  refine ⟨V, c₁, c₂, T, hsafe, fun w hw => ?_, hno⟩
  obtain ⟨m, _, ψ, hψ, hacc⟩ := hyes w hw
  exact ⟨m, ψ, hψ, hacc⟩

/-! ### Enlarging Work-Tape Space Without Changing Semantics -/

private def liftEmb (k B B' m : ℕ) (hBB' : B ≤ B') :
    Fin (k + B + m) ↪ Fin (k + B' + m) where
  toFun i :=
    if h : i.1 < k + B then ⟨i.1, by omega⟩
    else ⟨i.1 + (B' - B), by omega⟩
  inj' i j hij := by
    ext; dsimp only at hij
    split_ifs at hij <;> (have := congrArg Fin.val hij; dsimp at this; omega)

private def liftCfg {α : Type} (V : QuantumVerifier α) {n B B' m : ℕ} (hBB' : B ≤ B')
    (c : QCfg V n B m) : QCfg V n B' m where
  s := c.s
  τ := c.τ
  posI := c.posI
  posC := ⟨c.posC.1, lt_of_lt_of_le c.posC.2 hBB'⟩
  tapeC i := if h : i.1 < B then c.tapeC ⟨i.1, h⟩ else V.blank
  posQ := ⟨c.posQ.1, lt_of_lt_of_le c.posQ.2 hBB'⟩
  posP := c.posP

private theorem liftCfg_injective {α : Type} (V : QuantumVerifier α) {n B B' m : ℕ}
    (hBB' : B ≤ B') : Function.Injective (liftCfg V (n := n) (m := m) hBB') := by
  rintro ⟨s₁, τ₁, posI₁, posC₁, tapeC₁, posQ₁, posP₁⟩
    ⟨s₂, τ₂, posI₂, posC₂, tapeC₂, posQ₂, posP₂⟩ h
  simp only [liftCfg, QCfg.mk.injEq, Fin.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, hC, hT, hQ, rfl⟩ := h
  have hC' : posC₁ = posC₂ := Fin.ext hC
  have hQ' : posQ₁ = posQ₂ := Fin.ext hQ
  have hT' : tapeC₁ = tapeC₂ := by
    funext i
    have := congrFun hT ⟨i.1, lt_of_lt_of_le i.2 hBB'⟩
    simpa [i.2] using this
  subst hC' hQ' hT'; rfl

private noncomputable def liftDensity {k B B' m : ℕ} (hBB' : B ≤ B')
    (M : Matrix (Fin (k + B + m) → Bool) (Fin (k + B + m) → Bool) ℂ) :
    Matrix (Fin (k + B' + m) → Bool) (Fin (k + B' + m) → Bool) ℂ :=
  let e := liftEmb k B B' m hBB'
  Matrix.of fun y x =>
    if AgreeOff e y (fun _ => false) ∧ AgreeOff e x (fun _ => false) then
      M (y ∘ e) (x ∘ e)
    else 0

private theorem liftDensity_zero {k B B' m : ℕ} (hBB' : B ≤ B') :
    liftDensity (k := k) (m := m) hBB' 0 = 0 := by
  ext y x; simp [liftDensity]

private theorem liftDensity_add {k B B' m : ℕ} (hBB' : B ≤ B')
    (M₁ M₂ : Matrix (Fin (k + B + m) → Bool) (Fin (k + B + m) → Bool) ℂ) :
    liftDensity hBB' (M₁ + M₂) = liftDensity hBB' M₁ + liftDensity hBB' M₂ := by
  ext y x; simp only [liftDensity, Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp

private theorem liftDensity_sum {α : Type*} {k B B' m : ℕ} (hBB' : B ≤ B')
    (s : Finset α) (f : α → Matrix (Fin (k + B + m) → Bool) (Fin (k + B + m) → Bool) ℂ) :
    liftDensity hBB' (∑ a ∈ s, f a) = ∑ a ∈ s, liftDensity hBB' (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [liftDensity_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, liftDensity_add, ih, Finset.sum_insert ha]

private theorem liftDensity_list_sum {k B B' m : ℕ} (hBB' : B ≤ B')
    (l : List (Matrix (Fin (k + B + m) → Bool) (Fin (k + B + m) → Bool) ℂ)) :
    liftDensity hBB' l.sum = (l.map (liftDensity hBB')).sum := by
  induction l with
  | nil => simp [liftDensity_zero]
  | cons a l ih => simp [liftDensity_add, ih]

private theorem trace_liftDensity {k B B' m : ℕ} (hBB' : B ≤ B')
    (M : Matrix (Fin (k + B + m) → Bool) (Fin (k + B + m) → Bool) ℂ) :
    (liftDensity hBB' M).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, liftDensity, Matrix.of_apply, and_self]
  exact sum_agreeOff_comp (liftEmb k B B' m hBB') (fun _ => false) fun z => M z z

private theorem liftDensity_initDensityMatrix {k B B' m : ℕ} (hBB' : B ≤ B') (ψ : Qubits m) :
    liftDensity hBB' (initDensityMatrix k B m ψ) = initDensityMatrix k B' m ψ := by
  ext y x
  simp only [liftDensity, initDensityMatrix, Matrix.of_apply, embedState_apply]
  set e := liftEmb k B B' m hBB'
  have hcomp : (proofEmb k B m).trans e = proofEmb k B' m := by
    ext i
    have h1 : e (proofEmb k B m i) = ⟨k + B' + i.1, by omega⟩ := by
      change (if h : k + B + i.1 < k + B then (⟨k + B + i.1, _⟩ : Fin (k + B' + m))
        else ⟨k + B + i.1 + (B' - B), _⟩) = ⟨k + B' + i.1, by omega⟩
      rw [dite_eq_right_iff.mpr (fun h => by omega)]
      ext; dsimp; omega
    exact congrArg Fin.val h1
  have hiff : ∀ z : Fin (k + B' + m) → Bool,
      AgreeOff (proofEmb k B' m) z (fun _ => false) ↔
      (AgreeOff e z (fun _ => false) ∧ AgreeOff (proofEmb k B m) (z ∘ e) (fun _ => false)) := by
    intro z
    constructor
    · intro hz
      refine ⟨fun j hj => hz j fun i hi => hj (proofEmb k B m i) (by
        have := congrArg (fun f : Fin m ↪ Fin (k + B' + m) => f i) hcomp
        simpa using this.trans hi), fun j hj => ?_⟩
      apply hz (e j)
      intro i hi
      have heq : e (proofEmb k B m i) = e j := by
        have := congrArg (fun f : Fin m ↪ Fin (k + B' + m) => f i) hcomp
        simpa using this.trans hi
      exact hj i (e.injective heq)
    · rintro ⟨hz1, hz2⟩ j hj
      by_cases hmem : ∃ i, e i = j
      · obtain ⟨i, rfl⟩ := hmem
        apply hz2 i
        intro a ha
        apply hj a
        have := congrArg (fun f : Fin m ↪ Fin (k + B' + m) => f a) hcomp
        simpa [ha] using this.symm
      · exact hz1 j fun i hi => hmem ⟨i, hi⟩
  have hy := hiff y
  have hx := hiff x
  have hcomp_y : y ∘ e ∘ proofEmb k B m = y ∘ proofEmb k B' m := by
    funext i; exact congrArg y (congrArg (fun f : Fin m ↪ Fin (k + B' + m) => f i) hcomp)
  have hcomp_x : x ∘ e ∘ proofEmb k B m = x ∘ proofEmb k B' m := by
    funext i; exact congrArg x (congrArg (fun f : Fin m ↪ Fin (k + B' + m) => f i) hcomp)
  by_cases hy0 : AgreeOff e y (fun _ => false) <;> by_cases hx0 : AgreeOff e x (fun _ => false) <;>
    by_cases hy1 : AgreeOff (proofEmb k B m) (y ∘ e) (fun _ => false) <;>
    by_cases hx1 : AgreeOff (proofEmb k B m) (x ∘ e) (fun _ => false) <;>
    simp_all [Function.comp_assoc]

private theorem liftDensity_conj_embed {k B B' m r : ℕ} (hBB' : B ≤ B')
    (e₀ : Fin r ↪ Fin (k + B + m))
    (E : Matrix (Fin r → Bool) (Fin r → Bool) ℂ)
    (M : Matrix (Fin (k + B + m) → Bool) (Fin (k + B + m) → Bool) ℂ) :
    embedMatrix (e₀.trans (liftEmb k B B' m hBB')) E * liftDensity hBB' M *
      (embedMatrix (e₀.trans (liftEmb k B B' m hBB')) E)ᴴ =
    liftDensity hBB' (embedMatrix e₀ E * M * (embedMatrix e₀ E)ᴴ) := by
  set L := liftEmb k B B' m hBB'
  set e₁ := e₀.trans L
  have hagree_off : ∀ a b : Fin (k + B' + m) → Bool,
      AgreeOff e₁ a b → (AgreeOff L a (fun _ => false) ↔ AgreeOff L b (fun _ => false)) := by
    intro a b hab
    constructor <;> intro ha j hj
    · rw [← hab j (fun i hi => hj (e₀ i) hi)]; exact ha j hj
    · rw [hab j (fun i hi => hj (e₀ i) hi)]; exact ha j hj
  have hagree_comp : ∀ a b : Fin (k + B' + m) → Bool,
      AgreeOff L a (fun _ => false) → AgreeOff L b (fun _ => false) →
      (AgreeOff e₁ a b ↔ AgreeOff e₀ (a ∘ L) (b ∘ L)) := by
    intro a b ha hb
    constructor
    · intro h j hj
      exact h (L j) (fun i hi => hj i (L.injective hi))
    · intro h j hj
      by_cases hmem : ∃ u, L u = j
      · obtain ⟨u, rfl⟩ := hmem
        exact h u (fun i hi => hj i (by simp [e₁, hi]))
      · rw [ha j (fun u hu => hmem ⟨u, hu⟩), hb j (fun u hu => hmem ⟨u, hu⟩)]
  ext y x
  simp only [Matrix.mul_apply, embedMatrix, Matrix.conjTranspose_apply, liftDensity,
    Matrix.of_apply, apply_ite star, star_zero]
  change (∑ w, (∑ z, (if AgreeOff e₁ y z then E (y ∘ e₁) (z ∘ e₁) else 0) *
      if AgreeOff L z (fun _ => false) ∧ AgreeOff L w (fun _ => false) then
        M (z ∘ L) (w ∘ L) else 0) *
      if AgreeOff e₁ x w then star (E (x ∘ e₁) (w ∘ e₁)) else 0) =
    if AgreeOff L y (fun _ => false) ∧ AgreeOff L x (fun _ => false) then
      ∑ w, (∑ z, (if AgreeOff e₀ (y ∘ L) z then E ((y ∘ L) ∘ e₀) (z ∘ e₀) else 0) * M z w) *
        if AgreeOff e₀ (x ∘ L) w then star (E ((x ∘ L) ∘ e₀) (w ∘ e₀)) else 0
    else 0
  by_cases hy : AgreeOff L y (fun _ => false)
  · by_cases hx : AgreeOff L x (fun _ => false)
    · simp only [hy, hx, and_self, ↓reduceIte]
      have hinner : ∀ w : Fin (k + B' + m) → Bool,
          (∑ z, (if AgreeOff e₁ y z then E (y ∘ e₁) (z ∘ e₁) else 0) *
            if AgreeOff L z (fun _ => false) ∧ AgreeOff L w (fun _ => false) then
              M (z ∘ L) (w ∘ L) else 0) *
          (if AgreeOff e₁ x w then star (E (x ∘ e₁) (w ∘ e₁)) else 0) =
          if AgreeOff L w (fun _ => false) then
            (∑ z' : Fin (k + B + m) → Bool,
              (if AgreeOff e₀ (y ∘ L) z' then E ((y ∘ L) ∘ e₀) (z' ∘ e₀) else 0) *
                M z' (w ∘ L)) *
            (if AgreeOff e₀ (x ∘ L) (w ∘ L) then
              star (E ((x ∘ L) ∘ e₀) ((w ∘ L) ∘ e₀)) else 0)
          else 0 := by
        intro w
        by_cases hw : AgreeOff L w (fun _ => false)
        · simp only [hw, and_true, ↓reduceIte, hagree_comp x w hx hw]
          congr 1
          have hzt : ∀ z,
              (if AgreeOff e₁ y z then E (y ∘ e₁) (z ∘ e₁) else 0) *
              (if AgreeOff L z (fun _ => false) then M (z ∘ L) (w ∘ L) else 0) =
              if AgreeOff L z (fun _ => false) then
                (if AgreeOff e₀ (y ∘ L) (z ∘ L) then E ((y ∘ L) ∘ e₀) ((z ∘ L) ∘ e₀) else 0) *
                  M (z ∘ L) (w ∘ L)
              else 0 := fun z => by
            by_cases hz : AgreeOff L z (fun _ => false)
            · simp [hz, hagree_comp y z hy hz, e₁, Function.comp_assoc]
            · simp [hz]
          simp_rw [hzt]
          exact sum_agreeOff_comp L (fun _ => false)
            (fun z' => (if AgreeOff e₀ (y ∘ L) z' then
              E ((y ∘ L) ∘ e₀) (z' ∘ e₀) else 0) * M z' (w ∘ L))
        · simp [hw]
      simp_rw [hinner]
      exact sum_agreeOff_comp L (fun _ => false)
        (fun w' => (∑ z' : Fin (k + B + m) → Bool,
          (if AgreeOff e₀ (y ∘ L) z' then E ((y ∘ L) ∘ e₀) (z' ∘ e₀) else 0) * M z' w') *
          (if AgreeOff e₀ (x ∘ L) w' then star (E ((x ∘ L) ∘ e₀) (w' ∘ e₀)) else 0))
    · simp only [hy, hx, and_false, ↓reduceIte]
      refine Finset.sum_eq_zero fun w _ => ?_
      by_cases hxw : AgreeOff e₁ x w
      · have hnw : ¬ AgreeOff L w (fun _ => false) := fun hw => hx ((hagree_off x w hxw).mpr hw)
        simp [hnw]
      · simp [hxw]
  · simp only [hy, false_and, ↓reduceIte]
    refine Finset.sum_eq_zero fun w _ => ?_
    have hsum0 : ∑ z, (if AgreeOff e₁ y z then E (y ∘ e₁) (z ∘ e₁) else 0) *
        (if AgreeOff L z (fun _ => false) ∧ AgreeOff L w (fun _ => false) then
          M (z ∘ L) (w ∘ L) else 0) = 0 := by
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases hyz : AgreeOff e₁ y z
      · have hnz : ¬ AgreeOff L z (fun _ => false) := fun hz => hy ((hagree_off y z hyz).mpr hz)
        simp [hnz]
      · simp [hyz]
    rw [hsum0, zero_mul]

private theorem perm_conj {ι : Type*} [Fintype ι] [DecidableEq ι] (π : Equiv.Perm ι)
    (A : Matrix ι ι ℂ) (y x : ι) :
    ((Matrix.of fun r c => if r = π c then (1 : ℂ) else 0) * A *
      (Matrix.of fun r c => if r = π c then (1 : ℂ) else 0)ᴴ) y x =
      A (π.symm y) (π.symm x) := by
  have hmul : ((Matrix.of fun r c => if r = π c then (1 : ℂ) else 0) * A) y (π.symm x) =
      A (π.symm y) (π.symm x) := by
    simp only [Matrix.mul_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single (π.symm y)]
    · simp
    · intro b _ hb
      have hne : y ≠ π b := fun h => hb (by rw [h, Equiv.symm_apply_apply])
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (π.symm x)]
  · simpa [Matrix.mul_apply, Matrix.of_apply] using hmul
  · intro b _ hb
    have hne : x ≠ π b := fun h => hb (by rw [h, Equiv.symm_apply_apply])
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem liftDensity_conj_swap {k B B' m : ℕ} (hBB' : B ≤ B')
    (i j : Fin (k + B + m))
    (M : Matrix (Fin (k + B + m) → Bool) (Fin (k + B + m) → Bool) ℂ) :
    swapQubitMatrix (liftEmb k B B' m hBB' i) (liftEmb k B B' m hBB' j) * liftDensity hBB' M *
      (swapQubitMatrix (liftEmb k B B' m hBB' i) (liftEmb k B B' m hBB' j))ᴴ =
    liftDensity hBB' (swapQubitMatrix i j * M * (swapQubitMatrix i j)ᴴ) := by
  set L := liftEmb k B B' m hBB'
  let σ : Equiv.Perm (Fin (k + B + m) → Bool) := Equiv.arrowCongr (Equiv.swap i j) (Equiv.refl Bool)
  let σ' : Equiv.Perm (Fin (k + B' + m) → Bool) :=
    Equiv.arrowCongr (Equiv.swap (L i) (L j)) (Equiv.refl Bool)
  have hcomp : ∀ z, σ' z ∘ L = σ (z ∘ L) := by
    intro z; ext a
    change z (Equiv.swap (L i) (L j) (L a)) = z (L (Equiv.swap i j a))
    congr 1
    by_cases h1 : a = i
    · subst h1; simp
    · by_cases h2 : a = j
      · subst h2; simp
      · simp [Equiv.swap_apply_of_ne_of_ne, h1, h2, L.injective.ne h1, L.injective.ne h2]
  have hagree : ∀ z, AgreeOff L (σ' z) (fun _ => false) ↔ AgreeOff L z (fun _ => false) := by
    intro z
    constructor <;> intro h a ha
    · have ha1 : a ≠ L i := fun h' => ha i h'.symm
      have ha2 : a ≠ L j := fun h' => ha j h'.symm
      have := h a ha
      simpa [σ', Equiv.arrowCongr_apply, Equiv.swap_apply_of_ne_of_ne ha1 ha2] using this
    · have ha1 : a ≠ L i := fun h' => ha i h'.symm
      have ha2 : a ≠ L j := fun h' => ha j h'.symm
      simpa [σ', Equiv.arrowCongr_apply, Equiv.swap_apply_of_ne_of_ne ha1 ha2] using h a ha
  have hσsymm : σ.symm = σ := by
    ext z a; simp [σ, Equiv.arrowCongr_symm, Equiv.arrowCongr_apply]
  have hσ'symm : σ'.symm = σ' := by
    ext z a; simp [σ', Equiv.arrowCongr_symm, Equiv.arrowCongr_apply]
  ext y x
  have hL := perm_conj σ' (liftDensity hBB' M) y x
  have hR := perm_conj σ M (y ∘ L) (x ∘ L)
  change ((Matrix.of fun r c => if r = σ' c then (1 : ℂ) else 0) * liftDensity hBB' M *
      (Matrix.of fun r c => if r = σ' c then (1 : ℂ) else 0)ᴴ) y x =
    liftDensity hBB' ((Matrix.of fun r c => if r = σ c then (1 : ℂ) else 0) * M *
      (Matrix.of fun r c => if r = σ c then (1 : ℂ) else 0)ᴴ) y x
  rw [hL, hσ'symm]
  change (if AgreeOff L (σ' y) (fun _ => false) ∧ AgreeOff L (σ' x) (fun _ => false) then
      M (σ' y ∘ L) (σ' x ∘ L) else 0) =
    if AgreeOff L y (fun _ => false) ∧ AgreeOff L x (fun _ => false) then
      ((Matrix.of fun r c => if r = σ c then (1 : ℂ) else 0) * M *
        (Matrix.of fun r c => if r = σ c then (1 : ℂ) else 0)ᴴ) (y ∘ L) (x ∘ L)
    else 0
  simp only [hagree, hcomp]
  split_ifs
  · rw [hR, hσsymm]
  · rfl

private theorem runQState_lift {α : Type} (V : QuantumVerifier α)
    (w : List α) (m : ℕ) (ψ : Qubits m)
    {B B' : ℕ} (hB : 0 < B) (hBB' : B ≤ B')
    (hs : V.SafeWork w hB m ψ) (r : ℕ) (c' : QCfg V w.length B' m) :
    V.runQState w (lt_of_lt_of_le hB hBB') m ψ r c' =
      if hmem : ∃ c : QCfg V w.length B m, liftCfg V hBB' c = c' then
        liftDensity hBB' (V.runQState w hB m ψ r hmem.choose)
      else 0 := by
  induction r generalizing c' with
  | zero =>
    simp only [QuantumVerifier.runQState, Function.iterate_zero_apply, QuantumVerifier.initQState]
    by_cases hmem : ∃ c, liftCfg V hBB' c = c'
    · rcases hmem with ⟨c, rfl⟩
      have hex : ∃ d, liftCfg V hBB' d = liftCfg V hBB' c := ⟨c, rfl⟩
      simp only [hex, ↓reduceDIte]
      rw [liftCfg_injective V hBB' hex.choose_spec]
      have hinit : liftCfg V hBB' (V.initQCfg w.length hB m) =
          V.initQCfg w.length (lt_of_lt_of_le hB hBB') m := by
        ext <;> simp [liftCfg, QuantumVerifier.initQCfg]
      by_cases hc : c = V.initQCfg w.length hB m
      · subst hc
        simp [hinit, liftDensity_initDensityMatrix]
      · have hne : liftCfg V hBB' c ≠ V.initQCfg w.length (lt_of_lt_of_le hB hBB') m := by
          intro heq; exact hc (liftCfg_injective V hBB' (heq.trans hinit.symm))
        simp [hc, hne, liftDensity_zero]
    · simp only [hmem, ↓reduceDIte]
      have hne : c' ≠ V.initQCfg w.length (lt_of_lt_of_le hB hBB') m := by
        intro heq; apply hmem
        refine ⟨V.initQCfg w.length hB m, ?_⟩
        rw [heq]; ext <;> simp [liftCfg, QuantumVerifier.initQCfg]
      simp [hne]
  | succ r ih =>
    rw [QuantumVerifier.runQState, Function.iterate_succ_apply', ← QuantumVerifier.runQState,
      QuantumVerifier.stepQState]
    have hsum_lift :
        (∑ c₁ : QCfg V w.length B' m,
          if h : c₁.s ≠ V.sAcc ∧ c₁.s ≠ V.sRej then
            ∑ τ : V.T, if V.nextQCfg w (lt_of_lt_of_le hB hBB') c₁ h τ = c' then
              V.branchMatrix w c₁ h τ (V.runQState w (lt_of_lt_of_le hB hBB') m ψ r c₁) else 0
          else if c₁ = c' then V.runQState w (lt_of_lt_of_le hB hBB') m ψ r c₁ else 0) =
        ∑ c : QCfg V w.length B m,
          if h : c.s ≠ V.sAcc ∧ c.s ≠ V.sRej then
            ∑ τ : V.T, if V.nextQCfg w (lt_of_lt_of_le hB hBB') (liftCfg V hBB' c) h τ = c' then
              V.branchMatrix w (liftCfg V hBB' c) h τ
                (liftDensity hBB' (V.runQState w hB m ψ r c)) else 0
          else if liftCfg V hBB' c = c' then
            liftDensity hBB' (V.runQState w hB m ψ r c) else 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (liftCfg V hBB')))]
      · rw [Finset.sum_image (fun a _ b _ hab => liftCfg_injective V hBB' hab)]
        refine Finset.sum_congr rfl fun c _ => ?_
        have hval : V.runQState w (lt_of_lt_of_le hB hBB') m ψ r (liftCfg V hBB' c) =
            liftDensity hBB' (V.runQState w hB m ψ r c) := by
          rw [ih (liftCfg V hBB' c)]
          have hex : ∃ d, liftCfg V hBB' d = liftCfg V hBB' c := ⟨c, rfl⟩
          simp only [hex, ↓reduceDIte]
          rw [liftCfg_injective V hBB' hex.choose_spec]
        rw [hval]; rfl
      · intro c₁ _ hc₁
        have hnot : ¬ ∃ d, liftCfg V hBB' d = c₁ := by
          rintro ⟨d, rfl⟩; exact hc₁ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
        have h0 : V.runQState w (lt_of_lt_of_le hB hBB') m ψ r c₁ = 0 := by
          rw [ih c₁]; simp [hnot]
        rw [h0]
        split_ifs with h
        · refine Finset.sum_eq_zero fun τ _ => ?_
          split_ifs
          · simp [QuantumVerifier.branchMatrix]
          · rfl
        · rfl
        · rfl
    rw [hsum_lift]
    have hterm : ∀ c : QCfg V w.length B m,
        (if h : c.s ≠ V.sAcc ∧ c.s ≠ V.sRej then
          ∑ τ : V.T, if V.nextQCfg w (lt_of_lt_of_le hB hBB') (liftCfg V hBB' c) h τ = c' then
            V.branchMatrix w (liftCfg V hBB' c) h τ
              (liftDensity hBB' (V.runQState w hB m ψ r c)) else 0
        else if liftCfg V hBB' c = c' then
          liftDensity hBB' (V.runQState w hB m ψ r c) else 0) =
        if hmem : ∃ d : QCfg V w.length B m, liftCfg V hBB' d = c' then
          liftDensity hBB' (
            if h : c.s ≠ V.sAcc ∧ c.s ≠ V.sRej then
              ∑ τ : V.T, if V.nextQCfg w hB c h τ = hmem.choose then
                V.branchMatrix w c h τ (V.runQState w hB m ψ r c) else 0
            else if c = hmem.choose then V.runQState w hB m ψ r c else 0)
        else 0 := by
      intro c
      by_cases hzero : V.runQState w hB m ψ r c = 0
      · simp only [hzero, liftDensity_zero]
        by_cases h : c.s ≠ V.sAcc ∧ c.s ≠ V.sRej
        · simp only [dite_eq_left_of_eq_true (eq_true h)]
          simp [QuantumVerifier.branchMatrix, liftDensity_zero]
        · simp only [dite_eq_right_of_eq_false (eq_false h), liftDensity_zero, dite_eq_ite,
            ite_self]
      · by_cases h : c.s ≠ V.sAcc ∧ c.s ≠ V.sRej
        · simp only [dite_eq_left_of_eq_true (eq_true h)]
          have hnext : ∀ τ : V.T,
              V.nextQCfg w (lt_of_lt_of_le hB hBB') (liftCfg V hBB' c) h τ =
              liftCfg V hBB' (V.nextQCfg w hB c h τ) := by
            intro τ
            have hsc := hs r c hzero h τ
            have htape : (if h : c.posC.1 < B then c.tapeC ⟨c.posC.1, h⟩ else V.blank) =
                c.tapeC c.posC := by
              simp [c.posC.2]
            simp only [QuantumVerifier.nextQCfg, liftCfg, htape]
            set res := V.δ₂ ⟨c.s, h⟩ (readInput w c.posI.1) (c.tapeC c.posC) τ
            have hCbound : res.2.2.2.1 = .right → c.posC.1 + 1 < B := by
              intro hR
              have hlt := c.posC.2
              have hne := hsc.2.2.2.1
              by_contra hge
              exact hne (by omega) hR
            have hQbound : res.2.2.2.2.1 = .right → c.posQ.1 + 1 < B := by
              intro hR
              have hlt := c.posQ.2
              have hne := hsc.2.2.2.2.2
              by_contra hge
              exact hne (by omega) hR
            ext
            · rfl
            · rfl
            · rfl
            · dsimp only
              cases hM : res.2.2.2.1
              · simp [moveFin]
              · simp [moveFin]
              · have hlt := hCbound hM
                simp [moveFin, hlt, lt_of_lt_of_le hlt hBB']
            · rename_i i
              dsimp only
              by_cases hi : i.1 < B
              · by_cases heq : i.1 = c.posC.1
                · have h1 : i = ⟨c.posC.1, lt_of_lt_of_le c.posC.2 hBB'⟩ := Fin.ext heq
                  simp [h1]
                · have h1 : i ≠ ⟨c.posC.1, lt_of_lt_of_le c.posC.2 hBB'⟩ :=
                    fun h => heq (congrArg Fin.val h)
                  have h2 : (⟨i.1, hi⟩ : Fin B) ≠ c.posC := fun h => heq (congrArg Fin.val h)
                  simp [h1, h2, hi]
              · have h1 : i ≠ ⟨c.posC.1, lt_of_lt_of_le c.posC.2 hBB'⟩ :=
                  fun h => hi (by rw [h]; exact c.posC.2)
                simp [h1, hi]
            · dsimp only
              cases hM : res.2.2.2.2.1
              · simp [moveFin]
              · simp [moveFin]
              · have hlt := hQbound hM
                simp [moveFin, hlt, lt_of_lt_of_le hlt hBB']
            · rfl
          have hbr : ∀ τ : V.T,
              V.branchMatrix w (liftCfg V hBB' c) h τ
                (liftDensity hBB' (V.runQState w hB m ψ r c)) =
              liftDensity hBB' (V.branchMatrix w c h τ (V.runQState w hB m ψ r c)) := by
            intro τ
            have htape : (if h : c.posC.1 < B then c.tapeC ⟨c.posC.1, h⟩ else V.blank) =
                c.tapeC c.posC := by
              simp [c.posC.2]
            simp only [QuantumVerifier.branchMatrix, liftCfg, htape]
            have hemb : activeEmb V.k B' m ⟨c.posQ.1, lt_of_lt_of_le c.posQ.2 hBB'⟩ =
                (activeEmb V.k B m c.posQ).trans (liftEmb V.k B B' m hBB') := by
              ext i
              have hlt : (activeEmb V.k B m c.posQ i).1 < V.k + B := by
                change (if h : i.1 < V.k then (⟨i.1, _⟩ : Fin (V.k + B + m))
                  else ⟨V.k + c.posQ.1, _⟩).1 < V.k + B
                by_cases hi : i.1 < V.k
                · rw [dite_eq_left_of_eq_true (eq_true hi)]; dsimp; omega
                · rw [dite_eq_right_of_eq_false (eq_false hi)]
                  dsimp; exact Nat.add_lt_add_left c.posQ.2 V.k
              have hL : (liftEmb V.k B B' m hBB' (activeEmb V.k B m c.posQ i)).1 =
                  (activeEmb V.k B m c.posQ i).1 := by
                change (if h : (activeEmb V.k B m c.posQ i).1 < V.k + B then
                  (⟨(activeEmb V.k B m c.posQ i).1, _⟩ : Fin (V.k + B' + m))
                  else ⟨_, _⟩).1 = _
                rw [dite_eq_left_of_eq_true (eq_true hlt)]
              change (activeEmb V.k B' m ⟨c.posQ.1, lt_of_lt_of_le c.posQ.2 hBB'⟩ i).1 =
                (liftEmb V.k B B' m hBB' (activeEmb V.k B m c.posQ i)).1
              rw [hL]
              by_cases hi : i.1 < V.k
              · change (if h : i.1 < V.k then (⟨i.1, _⟩ : Fin (V.k + B' + m)) else _).1 =
                  (if h : i.1 < V.k then (⟨i.1, _⟩ : Fin (V.k + B + m)) else _).1
                rw [dite_eq_left_of_eq_true (eq_true hi), dite_eq_left_of_eq_true (eq_true hi)]
              · change (if h : i.1 < V.k then (⟨i.1, _⟩ : Fin (V.k + B' + m)) else _).1 =
                  (if h : i.1 < V.k then (⟨i.1, _⟩ : Fin (V.k + B + m)) else _).1
                rw [dite_eq_right_of_eq_false (eq_false hi),
                  dite_eq_right_of_eq_false (eq_false hi)]
            rw [hemb]
            have hρ1 : (((V.δ₁ ⟨c.s, h⟩ (readInput w c.posI.1) (c.tapeC c.posC)).kraus τ).map
                fun E => embedMatrix
                    ((activeEmb V.k B m c.posQ).trans (liftEmb V.k B B' m hBB')) E *
                  liftDensity hBB' (V.runQState w hB m ψ r c) *
                  (embedMatrix ((activeEmb V.k B m c.posQ).trans
                    (liftEmb V.k B B' m hBB')) E)ᴴ).sum =
                liftDensity hBB'
                  ((((V.δ₁ ⟨c.s, h⟩ (readInput w c.posI.1) (c.tapeC c.posC)).kraus τ).map
                  fun E => embedMatrix (activeEmb V.k B m c.posQ) E *
                    V.runQState w hB m ψ r c *
                    (embedMatrix (activeEmb V.k B m c.posQ) E)ᴴ).sum) := by
              rw [liftDensity_list_sum, List.map_map]
              congr 1; apply List.map_congr_left
              intro E _; exact liftDensity_conj_embed hBB' _ E _
            rw [hρ1]
            by_cases hswap :
                (V.δ₂ ⟨c.s, h⟩ (readInput w c.posI.1) (c.tapeC c.posC) τ).2.2.2.2.2 = true ∧
                c.posP.1 < m
            · rw [dite_eq_left_of_eq_true (eq_true hswap),
                dite_eq_left_of_eq_true (eq_true hswap)]
              have h0 : (⟨0, by omega⟩ : Fin (V.k + B' + m)) =
                  liftEmb V.k B B' m hBB' ⟨0, by omega⟩ := by
                have hlt0 : 0 < V.k + B := by have := V.hk; omega
                change _ = if h : 0 < V.k + B then (⟨0, _⟩ : Fin (V.k + B' + m)) else _
                rw [dite_eq_left_of_eq_true (eq_true hlt0)]
              have hp : (⟨V.k + B' + c.posP.1, by omega⟩ : Fin (V.k + B' + m)) =
                  liftEmb V.k B B' m hBB' ⟨V.k + B + c.posP.1, by omega⟩ := by
                have hgep : ¬ (V.k + B + c.posP.1 < V.k + B) := by omega
                change _ = if h : V.k + B + c.posP.1 < V.k + B then
                  (⟨V.k + B + c.posP.1, _⟩ : Fin (V.k + B' + m))
                  else ⟨V.k + B + c.posP.1 + (B' - B), _⟩
                rw [dite_eq_right_of_eq_false (eq_false hgep)]
                ext; dsimp; omega
              rw [h0, hp, liftDensity_conj_swap]
            · rw [dite_eq_right_of_eq_false (eq_false hswap),
                dite_eq_right_of_eq_false (eq_false hswap)]
          split_ifs with hmem
          · rw [liftDensity_sum]
            refine Finset.sum_congr rfl fun τ _ => ?_
            have heq_iff : (V.nextQCfg w (lt_of_lt_of_le hB hBB') (liftCfg V hBB' c) h τ = c') ↔
                (V.nextQCfg w hB c h τ = hmem.choose) := by
              rw [hnext τ]
              exact ⟨fun h1 => liftCfg_injective V hBB' (h1.trans hmem.choose_spec.symm),
                fun h1 => by rw [h1, hmem.choose_spec]⟩
            rw [if_congr heq_iff rfl rfl]
            split_ifs
            · exact hbr τ
            · rw [liftDensity_zero]
          · refine Finset.sum_eq_zero fun τ _ => ?_
            rw [hnext τ]
            have : liftCfg V hBB' (V.nextQCfg w hB c h τ) ≠ c' := fun heq => hmem ⟨_, heq⟩
            simp [this]
        · simp only [h, ↓reduceDIte]
          by_cases hmem : ∃ d : QCfg V w.length B m, liftCfg V hBB' d = c'
          · simp only [hmem, ↓reduceDIte]
            have heq_iff : (liftCfg V hBB' c = c') ↔ (c = hmem.choose) :=
              ⟨fun h1 => liftCfg_injective V hBB' (h1.trans hmem.choose_spec.symm),
                fun h1 => by rw [h1, hmem.choose_spec]⟩
            rw [if_congr heq_iff rfl rfl]
            split_ifs <;> simp [liftDensity_zero]
          · simp only [hmem, ↓reduceDIte]
            have : liftCfg V hBB' c ≠ c' := fun heq => hmem ⟨c, heq⟩
            simp [this]
    simp_rw [hterm]
    split_ifs with hmem
    · rw [← liftDensity_sum]
      congr 1
      conv_rhs =>
        rw [QuantumVerifier.runQState, Function.iterate_succ_apply', ← QuantumVerifier.runQState,
          QuantumVerifier.stepQState]
    · simp

theorem QuantumVerifier.safeWork_lift {α : Type} (V : QuantumVerifier α)
    (w : List α) (m : ℕ) (ψ : Qubits m)
    {B B' : ℕ} (hB : 0 < B) (hBB' : B ≤ B') (hs : V.SafeWork w hB m ψ) :
    V.SafeWork w (lt_of_lt_of_le hB hBB') m ψ := by
  intro r c' hne hnh τ
  rw [runQState_lift V w m ψ hB hBB' hs r c'] at hne
  by_cases hmem : ∃ c, liftCfg V hBB' c = c'
  · rcases hmem with ⟨c, rfl⟩
    have hex : ∃ d, liftCfg V hBB' d = liftCfg V hBB' c := ⟨c, rfl⟩
    simp only [hex, ↓reduceDIte] at hne
    rw [liftCfg_injective V hBB' hex.choose_spec] at hne
    have hc_ne : V.runQState w hB m ψ r c ≠ 0 := fun h0 =>
      hne (by rw [h0, liftDensity_zero])
    have hnh' : c.s ≠ V.sAcc ∧ c.s ≠ V.sRej := hnh
    have hsc := hs r c hc_ne hnh' τ
    have htape : (if h : c.posC.1 < B then c.tapeC ⟨c.posC.1, h⟩ else V.blank) =
        c.tapeC c.posC := by
      simp [c.posC.2]
    dsimp only [liftCfg]
    rw [htape]
    refine ⟨hsc.1, hsc.2.1, hsc.2.2.1, fun h => ?_, hsc.2.2.2.2.1, fun h => ?_⟩
    · have := c.posC.2; exact hsc.2.2.2.1 (by omega)
    · have := c.posQ.2; exact hsc.2.2.2.2.2 (by omega)
  · simp [hmem] at hne

theorem QuantumVerifier.acceptProbAt_lift {α : Type} (V : QuantumVerifier α)
    (w : List α) (m : ℕ) (ψ : Qubits m)
    {B B' : ℕ} (hB : 0 < B) (hBB' : B ≤ B') (hs : V.SafeWork w hB m ψ) (t : ℕ) :
    V.acceptProbAt w (lt_of_lt_of_le hB hBB') m ψ t = V.acceptProbAt w hB m ψ t := by
  simp only [QuantumVerifier.acceptProbAt]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (liftCfg V hBB')))]
  · rw [Finset.sum_image (fun a _ b _ hab => liftCfg_injective V hBB' hab)]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [runQState_lift V w m ψ hB hBB' hs t (liftCfg V hBB' c)]
    have hex : ∃ d, liftCfg V hBB' d = liftCfg V hBB' c := ⟨c, rfl⟩
    simp only [hex, ↓reduceDIte]
    rw [liftCfg_injective V hBB' hex.choose_spec, trace_liftDensity]
    rfl
  · intro c' _ hc'
    have hnot : ¬ ∃ d, liftCfg V hBB' d = c' := by
      rintro ⟨d, rfl⟩; exact hc' (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    rw [runQState_lift V w m ψ hB hBB' hs t c']
    simp [hnot]

theorem QuantumVerifier.rejectProbAt_lift {α : Type} (V : QuantumVerifier α)
    (w : List α) (m : ℕ) (ψ : Qubits m)
    {B B' : ℕ} (hB : 0 < B) (hBB' : B ≤ B') (hs : V.SafeWork w hB m ψ) (t : ℕ) :
    V.rejectProbAt w (lt_of_lt_of_le hB hBB') m ψ t = V.rejectProbAt w hB m ψ t := by
  simp only [QuantumVerifier.rejectProbAt]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (liftCfg V hBB')))]
  · rw [Finset.sum_image (fun a _ b _ hab => liftCfg_injective V hBB' hab)]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [runQState_lift V w m ψ hB hBB' hs t (liftCfg V hBB' c)]
    have hex : ∃ d, liftCfg V hBB' d = liftCfg V hBB' c := ⟨c, rfl⟩
    simp only [hex, ↓reduceDIte]
    rw [liftCfg_injective V hBB' hex.choose_spec, trace_liftDensity]
    rfl
  · intro c' _ hc'
    have hnot : ¬ ∃ d, liftCfg V hBB' d = c' := by
      rintro ⟨d, rfl⟩; exact hc' (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    rw [runQState_lift V w m ψ hB hBB' hs t c']
    simp [hnot]

/-- Monotonicity of `QMASPACE` in the space bound up to affine scaling (gives the inclusion
`QMASPACE(O(log n)) ⊆ QMASPACE(n^{O(1)})` in Theorem 3). -/
theorem InQMASPACE.mono_of_le_mul_add {α : Type}
    {A : Cslib.Complexity.PromiseProblem (List α)} {s₁ s₂ : ℕ → ℕ} {C : ℕ}
    (h : InQMASPACE A s₁) (hle : ∀ n, s₁ n ≤ C * s₂ n + C) : InQMASPACE A s₂ := by
  obtain ⟨V, c₁, c₂, T, hsafe, hyes, hno⟩ := h
  have hBB' : ∀ n, c₁ * s₁ n + c₂ + 1 ≤ c₁ * C * s₂ n + (c₁ * C + c₂) + 1 := fun n => by
    have := hle n; nlinarith
  refine ⟨V, c₁ * C, c₁ * C + c₂, T, ?_, ?_, ?_⟩
  · intro w m ψ hψ
    exact V.safeWork_lift w m ψ (Nat.succ_pos _) (hBB' w.length) (hsafe w m ψ hψ)
  · intro w hw
    obtain ⟨m, ψ, hψ, hacc⟩ := hyes w hw
    refine ⟨m, ψ, hψ, ?_⟩
    rwa [V.acceptProbAt_lift w m ψ (Nat.succ_pos _) (hBB' w.length) (hsafe w m ψ hψ)]
  · intro w hw m ψ hψ
    rw [V.rejectProbAt_lift w m ψ (Nat.succ_pos _) (hBB' w.length) (hsafe w m ψ hψ)]
    exact hno w hw m ψ hψ

/-! ### Public Characterization Lemmas -/

theorem moveFin_eq {L : ℕ} (hL : 0 < L) (p : Fin L) (d : Move) :
    moveFin hL p d = match d with
      | .left => ⟨p.1 - 1, by omega⟩
      | .stay => p
      | .right => if h : p.1 + 1 < L then ⟨p.1 + 1, h⟩ else p := by
  cases d <;> rfl

theorem QuantumVerifier.initQCfg_eq {α : Type} (V : QuantumVerifier α)
    (n : ℕ) {B : ℕ} (hB : 0 < B) (m : ℕ) :
    V.initQCfg n hB m =
      { s := V.s₀, τ := V.τ₀, posI := ⟨0, by omega⟩, posC := ⟨0, hB⟩,
        tapeC := fun _ => V.blank, posQ := ⟨0, hB⟩, posP := ⟨0, by omega⟩ } :=
  rfl

theorem QuantumVerifier.initQState_eq {α : Type} (V : QuantumVerifier α)
    (n : ℕ) {B : ℕ} (hB : 0 < B) (m : ℕ) (ψ : Qubits m) (c : QCfg V n B m) :
    V.initQState n hB m ψ c =
      if c = V.initQCfg n hB m then initDensityMatrix V.k B m ψ else 0 :=
  rfl

theorem QuantumVerifier.nextQCfg_eq {α : Type} (V : QuantumVerifier α)
    (w : List α) {B : ℕ} (hB : 0 < B) {m : ℕ}
    (c : QCfg V w.length B m) (hnh : c.s ≠ V.sAcc ∧ c.s ≠ V.sRej) (τ : V.T) :
    V.nextQCfg w hB c hnh τ =
      let (s', κ', dI, dC, dQ, dP) :=
        V.δ₂ ⟨c.s, hnh⟩ (readInput w c.posI.1) (c.tapeC c.posC) τ
      { s := s', τ := τ, posI := moveFin (by omega) c.posI dI,
        posC := moveFin hB c.posC dC, tapeC := Function.update c.tapeC c.posC κ',
        posQ := moveFin hB c.posQ dQ,
        posP := if dP then moveFin (by omega) c.posP .right else c.posP } :=
  rfl

theorem QuantumVerifier.branchMatrix_eq {α : Type} (V : QuantumVerifier α)
    (w : List α) {B m : ℕ} (c : QCfg V w.length B m)
    (hnh : c.s ≠ V.sAcc ∧ c.s ≠ V.sRej) (τ : V.T)
    (ρc : Matrix (Fin (V.k + B + m) → Bool) (Fin (V.k + B + m) → Bool) ℂ) :
    V.branchMatrix w c hnh τ ρc =
      let σ := readInput w c.posI.1
      let κ := c.tapeC c.posC
      let Eop := V.δ₁ ⟨c.s, hnh⟩ σ κ
      let e := activeEmb V.k B m c.posQ
      let ρ1 := ((Eop.kraus τ).map fun E => embedMatrix e E * ρc * (embedMatrix e E)ᴴ).sum
      let dP := (V.δ₂ ⟨c.s, hnh⟩ σ κ τ).2.2.2.2.2
      if hswap : dP = true ∧ c.posP.1 < m then
        let U := swapQubitMatrix (N := V.k + B + m) ⟨0, by omega⟩ ⟨V.k + B + c.posP.1, by omega⟩
        U * ρ1 * Uᴴ
      else ρ1 :=
  rfl

theorem QuantumVerifier.stepQState_eq {α : Type} (V : QuantumVerifier α)
    (w : List α) {B : ℕ} (hB : 0 < B) {m : ℕ} (ρ : QState V w.length B m)
    (c' : QCfg V w.length B m) :
    V.stepQState w hB ρ c' =
      ∑ c : QCfg V w.length B m,
        if h : c.s ≠ V.sAcc ∧ c.s ≠ V.sRej then
          ∑ τ : V.T, if V.nextQCfg w hB c h τ = c' then V.branchMatrix w c h τ (ρ c) else 0
        else if c = c' then ρ c else 0 :=
  rfl

theorem QuantumVerifier.runQState_eq {α : Type} (V : QuantumVerifier α)
    (w : List α) {B : ℕ} (hB : 0 < B) (m : ℕ) (ψ : Qubits m) (t : ℕ) :
    V.runQState w hB m ψ t = (V.stepQState w hB)^[t] (V.initQState w.length hB m ψ) :=
  rfl

theorem QuantumVerifier.acceptProbAt_eq {α : Type} (V : QuantumVerifier α)
    (w : List α) {B : ℕ} (hB : 0 < B) (m : ℕ) (ψ : Qubits m) (t : ℕ) :
    V.acceptProbAt w hB m ψ t =
      ∑ c : QCfg V w.length B m,
        if c.s = V.sAcc then (V.runQState w hB m ψ t c).trace.re else 0 :=
  rfl

theorem QuantumVerifier.rejectProbAt_eq {α : Type} (V : QuantumVerifier α)
    (w : List α) {B : ℕ} (hB : 0 < B) (m : ℕ) (ψ : Qubits m) (t : ℕ) :
    V.rejectProbAt w hB m ψ t =
      ∑ c : QCfg V w.length B m,
        if c.s = V.sRej then (V.runQState w hB m ψ t c).trace.re else 0 :=
  rfl

end Papers.arxiv_2505_08462
