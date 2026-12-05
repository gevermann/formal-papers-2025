module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fengxia Liu, Zhiyong Zheng, Oleksiy
   Zhedanov, Yi Zhang, Heng Guo, Kun Tian, Zixian Gong, Zhiming Zheng, Zhe Hu, "Authenticated
   Sublinear Quantum Private Information Retrieval", arXiv:2504.04041v1,
   https://arxiv.org/abs/2504.04041v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Crypto.Negligible
public import CslibFrontier.Foundations.Quantum.POVM
public import CslibFrontier.Foundations.Quantum.POVM.Density
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2504_04041.Channels
import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import Mathlib.Data.Fintype.Prod

/-!
# Preliminaries for Authenticated Sublinear Quantum Private Information Retrieval

This module formalizes Section 2 (`main.tex:129-230`) of Liu et al.,
*Authenticated Sublinear Quantum Private Information Retrieval* (`arXiv:2504.04041`),
building on `QuantumChannel` (`Channels.lean`), `Cslib.Quantum`, and `Cslib.Crypto.Negligible`.

## Main definitions

* `SingleServerQPIR` (Definition 1, `main.tex:135-169`): `k`-round single-server quantum PIR
  protocol `Π = (A, B, k)` with step states `ρᵢ(ρ_in)` and final state `(A * B)(ρ_in)`.
* `MultiServerQPIR` (Definition 1', `main.tex:173-189`): `ℓ`-server QPIR protocol over `n`
  files in `Fin m` with pre-shared entanglement `ρ_prev`, local server CPTP encoders, and
  POVM decoding.
* `CompIndistinguishable` (Definition 2, `main.tex:191-196`): computational indistinguishability
  of distribution families with respect to a class of distinguishers.
* `IsSpecious` and `IsQuantumSpecious` (Definitions 3–4, `main.tex:200-210`): `ε`-specious
  and `0`-specious (quantum-specious) adversaries.
* `IsPrivateAgainstSpecious` and `IsCorrectQPIR` (`main.tex:213-229`): `(1 - ε)`-privacy
  against `γ`-specious servers and `(1 - δ)`-correctness of single-server QPIR protocols.

## Main results

* `SingleServerQPIR.isQuantumSpecious_honest`,
  `SingleServerQPIR.IsPrivateAgainstSpecious.toQuantumSpecious`:
  the honest server is `0`-specious, and privacy against `γ`-specious servers (`γ ≥ 0`)
  implies privacy against `0`-specious / purified servers (`main.tex:236`).
* `singleServerQPIR_nonvacuous`, `multiServerQPIR_nonvacuous`: concrete non-degenerate
  witnesses inhabiting Definitions 1, 1', 2, 3, and 4.
-/

public section

namespace Papers.arxiv_2504_04041

open Matrix Finset Cslib.Quantum
open scoped Kronecker NNReal ComplexOrder

/-! ### Definition 1: Single-Server QPIR Protocol (`main.tex:135-169`) -/

/-- Definition 1 (`main.tex:135-169`): a `k`-round single-server quantum private information
retrieval protocol `Π = (A, B, k)`.

The server (`A`, party `𝒜`) has input space `A 0` and memory spaces `A 1, ..., A k`; the client
(`B`, party `ℬ`) has input space `B 0` and memory spaces `B 1, ..., B k`. Communication spaces
from `A` to `B` are `X 0, ..., X (k-1)` (`𝒳₁, ..., 𝒳_k`) and from `B` to `A` are
`Y 1, ..., Y (k-1)` (`𝒴₁, ..., 𝒴_{k-1}`), with `Y 0 ≃ Unit` and `Y k ≃ Unit` encoding the
initial input and partial last round `ℬ_k : L(ℬ_{k-1} ⊗ 𝒳_k) → L(ℬ_k)`. -/
structure SingleServerQPIR where
  /-- Number of protocol rounds `k`. -/
  rounds : ℕ
  /-- Server input (`r = 0`) and memory (`r ≥ 1`) basis index types `A 0, ..., A k`. -/
  A : Fin (rounds + 1) → Type
  /-- Client input (`r = 0`) and memory (`r ≥ 1`) basis index types `B 0, ..., B k`. -/
  B : Fin (rounds + 1) → Type
  /-- Server-to-client message spaces `X 0, ..., X (k-1)`. -/
  X : Fin rounds → Type
  /-- Client-to-server message spaces `Y 1, ..., Y (k-1)` (with `Y 0 ≃ Unit`, `Y k ≃ Unit`). -/
  Y : Fin (rounds + 1) → Type
  /-- Finiteness of server spaces. -/
  instFintypeA : ∀ r, Fintype (A r)
  /-- Decidable equality on server spaces. -/
  instDecEqA : ∀ r, DecidableEq (A r)
  /-- Finiteness of client spaces. -/
  instFintypeB : ∀ r, Fintype (B r)
  /-- Decidable equality on client spaces. -/
  instDecEqB : ∀ r, DecidableEq (B r)
  /-- Finiteness of server-to-client message spaces. -/
  instFintypeX : ∀ r, Fintype (X r)
  /-- Decidable equality on server-to-client message spaces. -/
  instDecEqX : ∀ r, DecidableEq (X r)
  /-- Finiteness of client-to-server message spaces. -/
  instFintypeY : ∀ r, Fintype (Y r)
  /-- Decidable equality on client-to-server message spaces. -/
  instDecEqY : ∀ r, DecidableEq (Y r)
  /-- No client-to-server message precedes round 1 (`Y 0 ≃ Unit`). -/
  Y_zero_equiv : Y 0 ≃ Unit
  /-- Partial final round has no message back to the server (`Y k ≃ Unit`). -/
  Y_last_equiv : Y (Fin.last rounds) ≃ Unit
  /-- Server's quantum operation `𝒜_{r+1} : L(A_r ⊗ Y_r) → L(A_{r+1} ⊗ X_r)`. -/
  serverOp : ∀ r : Fin rounds,
    let _ := instFintypeA
    let _ := instDecEqA
    let _ := instFintypeX
    let _ := instDecEqX
    let _ := instFintypeY
    let _ := instDecEqY
    QuantumChannel (A r.castSucc × Y r.castSucc) (A r.succ × X r)
  /-- Client's quantum operation `ℬ_{r+1} : L(B_r ⊗ X_r) → L(B_{r+1} ⊗ Y_{r+1})`. -/
  clientOp : ∀ r : Fin rounds,
    let _ := instFintypeB
    let _ := instDecEqB
    let _ := instFintypeX
    let _ := instDecEqX
    let _ := instFintypeY
    let _ := instDecEqY
    QuantumChannel (B r.castSucc × X r) (B r.succ × Y r.succ)

namespace SingleServerQPIR

attribute [local instance] instFintypeA instDecEqA instFintypeB instDecEqB
  instFintypeX instDecEqX instFintypeY instDecEqY

/-- Reindexing equivalence moving the server-to-client message `X r` to pair with `B r`. -/
def swapToClient (P : SingleServerQPIR) (r : Fin P.rounds) (C : Type) :
    ((P.A r.succ × P.X r) × (P.B r.castSucc × C)) ≃
      ((P.B r.castSucc × P.X r) × (P.A r.succ × C)) where
  toFun := fun ((a, x), (b, c)) => ((b, x), (a, c))
  invFun := fun ((b, x), (a, c)) => ((a, x), (b, c))
  left_inv := fun ((_, _), (_, _)) => rfl
  right_inv := fun ((_, _), (_, _)) => rfl

/-- Evaluation of `(P.swapToClient r C).symm`. -/
@[simp]
theorem swapToClient_symm_apply (P : SingleServerQPIR) (r : Fin P.rounds) (C : Type)
    (b : P.B r.castSucc) (x : P.X r) (a : P.A r.succ) (c : C) :
    (P.swapToClient r C).symm ((b, x), (a, c)) = ((a, x), (b, c)) := by rfl

/-- Reindexing equivalence moving the client-to-server message `Y (r+1)` to pair with `A (r+1)`. -/
def swapToServer (P : SingleServerQPIR) (r : Fin P.rounds) (C : Type) :
    ((P.B r.succ × P.Y r.succ) × (P.A r.succ × C)) ≃
      ((P.A r.succ × P.Y r.succ) × (P.B r.succ × C)) where
  toFun := fun ((b, y), (a, c)) => ((a, y), (b, c))
  invFun := fun ((a, y), (b, c)) => ((b, y), (a, c))
  left_inv := fun ((_, _), (_, _)) => rfl
  right_inv := fun ((_, _), (_, _)) => rfl

/-- Evaluation of `(P.swapToServer r C).symm`. -/
@[simp]
theorem swapToServer_symm_apply (P : SingleServerQPIR) (r : Fin P.rounds) (C : Type)
    (a : P.A r.succ) (y : P.Y r.succ) (b : P.B r.succ) (c : C) :
    (P.swapToServer r C).symm ((a, y), (b, c)) = ((b, y), (a, c)) := by rfl

/-- Initial embedding of `A 0 × (B 0 × C)` into `(A 0 × Y 0) × (B 0 × C)`. -/
def initEquiv (P : SingleServerQPIR) (C : Type) :
    (P.A 0 × (P.B 0 × C)) ≃ ((P.A 0 × P.Y 0) × (P.B 0 × C)) where
  toFun := fun (a, (b, c)) => ((a, P.Y_zero_equiv.symm ()), (b, c))
  invFun := fun ((a, _), (b, c)) => (a, (b, c))
  left_inv := fun (_, (_, _)) => rfl
  right_inv := fun ((a, y), (b, c)) => by
    have hy : P.Y_zero_equiv.symm () = y := by
      apply P.Y_zero_equiv.injective
      simp
    simp [hy]

/-- Evaluation of `(P.initEquiv C).symm`. -/
@[simp]
theorem initEquiv_symm_apply (P : SingleServerQPIR) (C : Type)
    (a : P.A 0) (y : P.Y 0) (b : P.B 0) (c : C) :
    (P.initEquiv C).symm ((a, y), (b, c)) = (a, (b, c)) := by rfl

/-- Final projection equivalence from `(A k × Y k) × (B k × C)` to `A k × (B k × C)`. -/
def finalEquiv (P : SingleServerQPIR) (C : Type) :
    ((P.A (Fin.last P.rounds) × P.Y (Fin.last P.rounds)) × (P.B (Fin.last P.rounds) × C)) ≃
      (P.A (Fin.last P.rounds) × (P.B (Fin.last P.rounds) × C)) where
  toFun := fun ((a, _), (b, c)) => (a, (b, c))
  invFun := fun (a, (b, c)) => ((a, P.Y_last_equiv.symm ()), (b, c))
  left_inv := fun ((a, y), (b, c)) => by
    have hy : P.Y_last_equiv.symm () = y := by
      apply P.Y_last_equiv.injective
      simp
    simp [hy]
  right_inv := fun (_, (_, _)) => rfl

/-- Evaluation of `(P.finalEquiv C).symm`. -/
@[simp]
theorem finalEquiv_symm_apply (P : SingleServerQPIR) (C : Type)
    (a : P.A (Fin.last P.rounds)) (b : P.B (Fin.last P.rounds)) (c : C) :
    (P.finalEquiv C).symm (a, (b, c)) = ((a, P.Y_last_equiv.symm ()), (b, c)) := by rfl

/-- Single round channel advancing from round `r` to round `r + 1` with reference system `C`. -/
def roundChannel (P : SingleServerQPIR) (C : Type) [Fintype C] [DecidableEq C]
    (r : Fin P.rounds) :
    QuantumChannel ((P.A r.castSucc × P.Y r.castSucc) × (P.B r.castSucc × C))
      ((P.A r.succ × P.Y r.succ) × (P.B r.succ × C)) :=
  (QuantumChannel.ofEquiv (P.swapToServer r C)).comp
    (((P.clientOp r).tensorId (P.A r.succ × C)).comp
      ((QuantumChannel.ofEquiv (P.swapToClient r C)).comp
        ((P.serverOp r).tensorId (P.B r.castSucc × C))))

/-- Explicit four-stage action of `roundChannel C r`. -/
theorem roundChannel_apply (P : SingleServerQPIR) (C : Type) [Fintype C] [DecidableEq C]
    (r : Fin P.rounds)
    (ρ : Matrix ((P.A r.castSucc × P.Y r.castSucc) × (P.B r.castSucc × C))
      ((P.A r.castSucc × P.Y r.castSucc) × (P.B r.castSucc × C)) ℂ) :
    (P.roundChannel C r).apply ρ =
      (QuantumChannel.ofEquiv (P.swapToServer r C)).apply
        (((P.clientOp r).tensorId (P.A r.succ × C)).apply
          ((QuantumChannel.ofEquiv (P.swapToClient r C)).apply
            (((P.serverOp r).tensorId (P.B r.castSucc × C)).apply ρ))) := by
  simp [roundChannel]

/-- State after `r` completed rounds (`ρ_{2r}(ρ_in)`, even step `2r`) on
`(A r × Y r) × (B r × C)`. -/
def evenStepState (P : SingleServerQPIR) (C : Type) [Fintype C] [DecidableEq C]
    (ρ_in : Matrix (P.A 0 × (P.B 0 × C)) (P.A 0 × (P.B 0 × C)) ℂ) :
    ∀ r : Fin (P.rounds + 1),
      Matrix ((P.A r × P.Y r) × (P.B r × C)) ((P.A r × P.Y r) × (P.B r × C)) ℂ :=
  Fin.induction
    ((QuantumChannel.ofEquiv (P.initEquiv C)).apply ρ_in)
    (fun r prev => (P.roundChannel C r).apply prev)

/-- Base equation for `evenStepState` at round `0`. -/
@[simp]
theorem evenStepState_zero (P : SingleServerQPIR) (C : Type) [Fintype C] [DecidableEq C]
    (ρ_in : Matrix (P.A 0 × (P.B 0 × C)) (P.A 0 × (P.B 0 × C)) ℂ) :
    P.evenStepState C ρ_in 0 = (QuantumChannel.ofEquiv (P.initEquiv C)).apply ρ_in :=
  Fin.induction_zero ..

/-- Recursive step equation for `evenStepState` at round `r + 1`. -/
@[simp]
theorem evenStepState_succ (P : SingleServerQPIR) (C : Type) [Fintype C] [DecidableEq C]
    (ρ_in : Matrix (P.A 0 × (P.B 0 × C)) (P.A 0 × (P.B 0 × C)) ℂ) (r : Fin P.rounds) :
    P.evenStepState C ρ_in r.succ =
      (P.roundChannel C r).apply (P.evenStepState C ρ_in r.castSucc) :=
  Fin.induction_succ ..

/-- State after server message in round `r + 1` (`ρ_{2r+1}(ρ_in)`, odd step `2r + 1`) on
`(A (r+1) × X r) × (B r × C)`. -/
def oddStepState (P : SingleServerQPIR) (C : Type) [Fintype C] [DecidableEq C]
    (ρ_in : Matrix (P.A 0 × (P.B 0 × C)) (P.A 0 × (P.B 0 × C)) ℂ) (r : Fin P.rounds) :
    Matrix ((P.A r.succ × P.X r) × (P.B r.castSucc × C))
      ((P.A r.succ × P.X r) × (P.B r.castSucc × C)) ℂ :=
  ((P.serverOp r).tensorId (P.B r.castSucc × C)).apply (P.evenStepState C ρ_in r.castSucc)

/-- Final joint state `(𝒜 * ℬ)(ρ_in) = ρ_{2k}(ρ_in)` on `A k × (B k × C)` (`main.tex:167`). -/
def finalState (P : SingleServerQPIR) (C : Type) [Fintype C] [DecidableEq C]
    (ρ_in : Matrix (P.A 0 × (P.B 0 × C)) (P.A 0 × (P.B 0 × C)) ℂ) :
    Matrix (P.A (Fin.last P.rounds) × (P.B (Fin.last P.rounds) × C))
      (P.A (Fin.last P.rounds) × (P.B (Fin.last P.rounds) × C)) ℂ :=
  (QuantumChannel.ofEquiv (P.finalEquiv C)).apply
    (P.evenStepState C ρ_in (Fin.last P.rounds))

/-- Explicit final-projection characterization of `P.finalState`. -/
theorem finalState_eq_ofEquiv (P : SingleServerQPIR) (C : Type) [Fintype C] [DecidableEq C]
    (ρ_in : Matrix (P.A 0 × (P.B 0 × C)) (P.A 0 × (P.B 0 × C)) ℂ) :
    P.finalState C ρ_in =
      (QuantumChannel.ofEquiv (P.finalEquiv C)).apply
        (P.evenStepState C ρ_in (Fin.last P.rounds)) := by rfl

/-- Tracing out Server and reference `C` from `P.finalState C ρ_in` equals tracing out Server
and `C` from `P.evenStepState C ρ_in (Fin.last P.rounds)`. -/
theorem partialTraceRight_partialTraceLeft_finalState (P : SingleServerQPIR)
    (C : Type) [Fintype C] [DecidableEq C]
    (ρ_in : Matrix (P.A 0 × (P.B 0 × C)) (P.A 0 × (P.B 0 × C)) ℂ) :
    partialTraceRight (partialTraceLeft (P.finalState C ρ_in)) =
      partialTraceRight (partialTraceLeft (P.evenStepState C ρ_in (Fin.last P.rounds))) := by
  ext b₁ b₂
  simp only [finalState, QuantumChannel.apply_ofEquiv, partialTraceRight_apply,
    partialTraceLeft_apply, Matrix.reindex_apply, Matrix.submatrix_apply, finalEquiv_symm_apply,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => ?_
  have hy : ∀ y : P.Y (Fin.last P.rounds), y = P.Y_last_equiv.symm () := fun y =>
    P.Y_last_equiv.injective (Subsingleton.elim _ _)
  rw [Finset.sum_eq_single (P.Y_last_equiv.symm ())]
  · intro y _ hne; exact (hne (hy y)).elim
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Every even intermediate state `ρ_{2r}(ρ_in)` is a valid density matrix. -/
theorem isDensityMatrix_evenStepState (P : SingleServerQPIR) (C : Type)
    [Fintype C] [DecidableEq C]
    {ρ_in : Matrix (P.A 0 × (P.B 0 × C)) (P.A 0 × (P.B 0 × C)) ℂ}
    (hρ : IsDensityMatrix ρ_in) (r : Fin (P.rounds + 1)) :
    IsDensityMatrix (P.evenStepState C ρ_in r) := by
  induction r using Fin.induction with
  | zero => exact (QuantumChannel.ofEquiv (P.initEquiv C)).isDensityMatrix_apply hρ
  | succ r ih => exact (P.roundChannel C r).isDensityMatrix_apply ih

/-- Every odd intermediate state `ρ_{2r+1}(ρ_in)` is a valid density matrix. -/
theorem isDensityMatrix_oddStepState (P : SingleServerQPIR) (C : Type)
    [Fintype C] [DecidableEq C]
    {ρ_in : Matrix (P.A 0 × (P.B 0 × C)) (P.A 0 × (P.B 0 × C)) ℂ}
    (hρ : IsDensityMatrix ρ_in) (r : Fin P.rounds) :
    IsDensityMatrix (P.oddStepState C ρ_in r) :=
  ((P.serverOp r).tensorId (P.B r.castSucc × C)).isDensityMatrix_apply
    (P.isDensityMatrix_evenStepState C hρ r.castSucc)

/-- The final state `(𝒜 * ℬ)(ρ_in)` is a valid density matrix. -/
theorem isDensityMatrix_finalState (P : SingleServerQPIR) (C : Type)
    [Fintype C] [DecidableEq C]
    {ρ_in : Matrix (P.A 0 × (P.B 0 × C)) (P.A 0 × (P.B 0 × C)) ℂ}
    (hρ : IsDensityMatrix ρ_in) :
    IsDensityMatrix (P.finalState C ρ_in) :=
  (QuantumChannel.ofEquiv (P.finalEquiv C)).isDensityMatrix_apply
    (P.isDensityMatrix_evenStepState C hρ (Fin.last P.rounds))

/-- Total two-way qubit communication complexity of a `k`-round single-server QPIR protocol,
counting `⌈log₂ |𝒳_r|⌉ + ⌈log₂ |𝒴_r|⌉` qubits per round. -/
def totalCommQubits (P : SingleServerQPIR) : ℕ :=
  ∑ r : Fin P.rounds,
    (Nat.clog 2 (Fintype.card (P.X r)) + Nat.clog 2 (Fintype.card (P.Y r.castSucc)))

/-- Explicit round-sum formula for `P.totalCommQubits`. -/
theorem totalCommQubits_eq_sum (P : SingleServerQPIR) :
    P.totalCommQubits =
      ∑ r : Fin P.rounds,
        (Nat.clog 2 (Fintype.card (P.X r)) + Nat.clog 2 (Fintype.card (P.Y r.castSucc))) := by rfl

/-- The sum of base-2 log dimensions of server-to-client messages `X_r` is bounded by
`P.totalCommQubits`. -/
theorem sum_logb_card_X_le_totalCommQubits (P : SingleServerQPIR) :
    (∑ r : Fin P.rounds, Real.logb 2 (Fintype.card (P.X r))) ≤ (P.totalCommQubits : ℝ) := by
  rw [totalCommQubits, Nat.cast_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  rw [Nat.cast_add]
  have hlog : Real.logb 2 (Fintype.card (P.X r)) ≤ (Nat.clog 2 (Fintype.card (P.X r)) : ℝ) := by
    by_cases h0 : Fintype.card (P.X r) = 0
    · simp [h0]
    · have hpos : (0 : ℝ) < Fintype.card (P.X r) := by positivity
      have hle : (Fintype.card (P.X r) : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 (Fintype.card (P.X r)) := by
        exact_mod_cast Nat.le_pow_clog (by norm_num) (Fintype.card (P.X r))
      calc
        Real.logb 2 (Fintype.card (P.X r))
            ≤ Real.logb 2 ((2 : ℝ) ^ Nat.clog 2 (Fintype.card (P.X r))) :=
              Real.logb_le_logb_of_le (by norm_num) hpos hle
        _ = (Nat.clog 2 (Fintype.card (P.X r)) : ℝ) := by
              rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  linarith [hlog, (Nat.cast_nonneg (Nat.clog 2 (Fintype.card (P.Y r.castSucc))) : (0 : ℝ) ≤ _)]

/-! ### Definitions 3–4: Specious & Quantum-Specious Adversaries (`main.tex:200-229`) -/

/-- A cheating server `𝒜̃` interacting with the honest client `ℬ` of a protocol `P`.
It shares the same number of rounds, input space `A 0`, client spaces `B`, and message spaces
`X, Y`, while using arbitrary private memory spaces `A_adv r` (`A_adv 0 ≃ A 0`) and arbitrary
CPTP operations `advOp`. -/
structure ServerAdversary (P : SingleServerQPIR) where
  /-- Adversarial server memory spaces `Ã_0, ..., Ã_k`. -/
  A_adv : Fin (P.rounds + 1) → Type
  /-- Finiteness of adversarial memory spaces. -/
  instFintypeA : ∀ r, Fintype (A_adv r)
  /-- Decidable equality on adversarial memory spaces. -/
  instDecEqA : ∀ r, DecidableEq (A_adv r)
  /-- The adversarial input space matches the honest server input space `A 0`. -/
  initEquivA : A_adv 0 ≃ P.A 0
  /-- Adversarial server CPTP operations `𝒜̃_{r+1} : L(Ã_r ⊗ Y_r) → L(Ã_{r+1} ⊗ X_r)`. -/
  advOp : ∀ r : Fin P.rounds,
    let _ := instFintypeA
    let _ := instDecEqA
    QuantumChannel (A_adv r.castSucc × P.Y r.castSucc) (A_adv r.succ × P.X r)

/-- Protocol obtained by running adversary `𝒜̃` against the honest client `ℬ` of `P`. -/
def withAdversary (P : SingleServerQPIR) (adv : ServerAdversary P) : SingleServerQPIR where
  rounds := P.rounds
  A := adv.A_adv
  B := P.B
  X := P.X
  Y := P.Y
  instFintypeA := adv.instFintypeA
  instDecEqA := adv.instDecEqA
  instFintypeB := P.instFintypeB
  instDecEqB := P.instDecEqB
  instFintypeX := P.instFintypeX
  instDecEqX := P.instDecEqX
  instFintypeY := P.instFintypeY
  instDecEqY := P.instDecEqY
  Y_zero_equiv := P.Y_zero_equiv
  Y_last_equiv := P.Y_last_equiv
  serverOp := adv.advOp
  clientOp := P.clientOp

/-- The honest server viewed as an adversary in `P`. -/
@[expose] def honestAdversary (P : SingleServerQPIR) : ServerAdversary P where
  A_adv := P.A
  instFintypeA := P.instFintypeA
  instDecEqA := P.instDecEqA
  initEquivA := Equiv.refl (P.A 0)
  advOp := P.serverOp

/-- Reindexing an input density matrix on `A 0 × (B 0 × C)` to `A_adv 0 × (B 0 × C)`. -/
def advInputEquiv (P : SingleServerQPIR) (adv : ServerAdversary P) (C : Type) :
    (P.A 0 × (P.B 0 × C)) ≃ (adv.A_adv 0 × (P.B 0 × C)) :=
  Equiv.prodCongr adv.initEquivA.symm (Equiv.refl (P.B 0 × C))

/-- Definition 3 (`main.tex:200-208`): `adv` is `ε`-specious (with reference system `C`
of dimension `dim(A_0) · dim(B_0)`) if there exist CPTP channels `𝒥_i` from `adv`'s memory
to the honest server's memory at every odd and even step such that applying `𝒥_i ⊗ I` to the
adversarial step state stays within trace distance `ε` of the honest step state for every
input state `ρ_in`. -/
def IsSpecious (P : SingleServerQPIR) (adv : ServerAdversary P) (ε : ℝ) : Prop :=
  let C := P.A 0 × P.B 0
  let _ : ∀ r, Fintype (adv.A_adv r) := adv.instFintypeA
  let _ : ∀ r, DecidableEq (adv.A_adv r) := adv.instDecEqA
  ∃ (J_even : ∀ r : Fin (P.rounds + 1), QuantumChannel (adv.A_adv r) (P.A r))
    (J_odd : ∀ r : Fin P.rounds, QuantumChannel (adv.A_adv r.succ) (P.A r.succ)),
    ∀ (ρ_in : Matrix (P.A 0 × (P.B 0 × C)) (P.A 0 × (P.B 0 × C)) ℂ),
      IsDensityMatrix ρ_in →
      let ρ_adv_in := (QuantumChannel.ofEquiv (P.advInputEquiv adv C)).apply ρ_in
      (∀ r : Fin (P.rounds + 1),
        traceDistance
          ((((J_even r).tensorId (P.Y r)).tensorId (P.B r × C)).apply
            ((P.withAdversary adv).evenStepState C ρ_adv_in r))
          (P.evenStepState C ρ_in r) ≤ ε) ∧
      (∀ r : Fin P.rounds,
        traceDistance
          ((((J_odd r).tensorId (P.X r)).tensorId (P.B r.castSucc × C)).apply
            ((P.withAdversary adv).oddStepState C ρ_adv_in r))
          (P.oddStepState C ρ_in r) ≤ ε)

/-- Definition 4 (`main.tex:210`): an adversary `adv` is quantum-specious if it is
`0`-specious. -/
def IsQuantumSpecious (P : SingleServerQPIR) (adv : ServerAdversary P) : Prop :=
  P.IsSpecious adv 0

/-- Monotonicity of `ε`-speciousness in `ε`. -/
theorem IsSpecious.mono {P : SingleServerQPIR} {adv : ServerAdversary P} {ε₁ ε₂ : ℝ}
    (h : P.IsSpecious adv ε₁) (hle : ε₁ ≤ ε₂) : P.IsSpecious adv ε₂ := by
  rcases h with ⟨Je, Jo, hspec⟩
  refine ⟨Je, Jo, fun ρ_in hρ => ?_⟩
  rcases hspec ρ_in hρ with ⟨he, ho⟩
  exact ⟨fun r => (he r).trans hle, fun r => (ho r).trans hle⟩

/-- The honest server is `0`-specious (quantum-specious). -/
theorem isQuantumSpecious_honest (P : SingleServerQPIR) :
    P.IsQuantumSpecious (P.honestAdversary) := by
  let C := P.A 0 × P.B 0
  let _ : ∀ r, Fintype (P.honestAdversary.A_adv r) := P.honestAdversary.instFintypeA
  let _ : ∀ r, DecidableEq (P.honestAdversary.A_adv r) := P.honestAdversary.instDecEqA
  refine ⟨fun r => QuantumChannel.id (P.A r), fun r => QuantumChannel.id (P.A r.succ),
    fun ρ_in _ => ?_⟩
  have hid_in : (QuantumChannel.ofEquiv (P.advInputEquiv P.honestAdversary C)).apply ρ_in =
      ρ_in := by
    rw [QuantumChannel.apply_ofEquiv]
    ext ⟨a, b, c⟩ ⟨a', b', c'⟩
    rfl
  dsimp only [honestAdversary, withAdversary] at *
  constructor
  · intro r
    rw [hid_in]
    change traceDistance
        ((((QuantumChannel.id (P.A r)).tensorId (P.Y r)).tensorId (P.B r × C)).apply
          (P.evenStepState C ρ_in r))
        (P.evenStepState C ρ_in r) ≤ 0
    rw [QuantumChannel.apply_tensorId_tensorId_id, traceDistance_self]
  · intro r
    rw [hid_in]
    change traceDistance
        ((((QuantumChannel.id (P.A r.succ)).tensorId (P.X r)).tensorId
          (P.B r.castSucc × C)).apply
          (P.oddStepState C ρ_in r))
        (P.oddStepState C ρ_in r) ≤ 0
    rw [QuantumChannel.apply_tensorId_tensorId_id, traceDistance_self]

/-- Privacy (`main.tex:213-225`): `P` is `(1 - ε)`-private against `γ`-specious servers if
for every `γ`-specious adversary `adv` there exists a sequence of local simulation channels
`ξ_r : L(A_0) → L(Ã_r ⊗ Y_r)` (independent of the client input `B_0`) whose output matches the
server's marginal view after tracing out `B_r` within trace distance `ε`. -/
def IsPrivateAgainstSpecious (P : SingleServerQPIR) (ε γ : ℝ) : Prop :=
  let C := P.A 0 × P.B 0
  ∀ adv : ServerAdversary P,
    let _ : ∀ r, Fintype (adv.A_adv r) := adv.instFintypeA
    let _ : ∀ r, DecidableEq (adv.A_adv r) := adv.instDecEqA
    P.IsSpecious adv γ →
    ∃ ξ : ∀ r : Fin (P.rounds + 1), QuantumChannel (P.A 0) (adv.A_adv r × P.Y r),
      ∀ (ρ_in : Matrix (P.A 0 × (P.B 0 × C)) (P.A 0 × (P.B 0 × C)) ℂ),
        IsDensityMatrix ρ_in →
        ∀ r : Fin (P.rounds + 1),
          let ρ_adv_in := (QuantumChannel.ofEquiv (P.advInputEquiv adv C)).apply ρ_in
          let lhs :=
            ((QuantumChannel.id (adv.A_adv r × P.Y r)).tensor
              (QuantumChannel.partialTraceLeftChannel (P.B 0) C)).apply
              (((ξ r).tensorId (P.B 0 × C)).apply ρ_in)
          let rhs :=
            ((QuantumChannel.id (adv.A_adv r × P.Y r)).tensor
              (QuantumChannel.partialTraceLeftChannel (P.B r) C)).apply
              ((P.withAdversary adv).evenStepState C ρ_adv_in r)
          traceDistance lhs rhs ≤ ε

/-- Any `(1 - ε)`-private protocol against `γ`-specious servers (`γ ≥ 0`) is in particular
`(1 - ε)`-private against `0`-specious (quantum-specious / purified) servers (`main.tex:236`). -/
theorem IsPrivateAgainstSpecious.toQuantumSpecious {P : SingleServerQPIR} {ε γ : ℝ}
    (hpriv : P.IsPrivateAgainstSpecious ε γ) (hγ : 0 ≤ γ) :
    P.IsPrivateAgainstSpecious ε 0 :=
  fun adv hadv => hpriv adv (hadv.mono hγ)

/-- Correctness (`main.tex:226-229`): for an `n`-bit database (`A 0 ≃ (Fin n → Bool)`) and
query index (`B 0 ≃ Fin n`), `P` is `(1 - δ)`-correct if there exists a 2-outcome POVM `M`
on the client's final register `B k` recovering `x i` with probability at least `1 - δ`
for all databases `x` and indices `i`. -/
def IsCorrectQPIR {n : ℕ} (P : SingleServerQPIR)
    (eA : P.A 0 ≃ (Fin n → Bool)) (eB : P.B 0 ≃ Fin n) (δ : ℝ) : Prop :=
  ∃ M : POVM Bool (P.B (Fin.last P.rounds)),
    ∀ (x : Fin n → Bool) (i : Fin n),
      let ψ_in : EuclideanSpace ℂ (P.A 0 × (P.B 0 × Unit)) :=
        ket (eA.symm x, (eB.symm i, ()))
      let ρ_final := P.finalState Unit (pureState ψ_in)
      let ρ_B : Matrix (P.B (Fin.last P.rounds)) (P.B (Fin.last P.rounds)) ℂ :=
        partialTraceRight (partialTraceLeft ρ_final)
      1 - δ ≤ M.densityProb ρ_B (x i)

end SingleServerQPIR

/-! ### Definition 1': Multi-Server QPIR Protocol (`main.tex:173-189`) -/

/-- Definition 1' (`main.tex:173-189`): an `ℓ`-server QPIR protocol over `n` files with alphabet
`Fin m` (`ℓ, n, m > 1`), pre-shared entanglement `ρ_prev`, user query encoder `encUser`,
non-communicating server CPTP encoders `encServ`, and POVM decoder `dec` with `m + 1` outcomes
where `Fin.last m` denotes retrieval failure. -/
structure MultiServerQPIR where
  /-- Number of servers `ℓ > 1`. -/
  numServers : ℕ
  /-- Number of files `n > 1`. -/
  numFiles : ℕ
  /-- File alphabet size `m > 1`. -/
  alphabetSize : ℕ
  /-- `ℓ > 1`. -/
  numServers_gt_one : 1 < numServers
  /-- `n > 1`. -/
  numFiles_gt_one : 1 < numFiles
  /-- `m > 1`. -/
  alphabetSize_gt_one : 1 < alphabetSize
  /-- User randomness space `ℛ_user`. -/
  RUser : Type
  /-- Per-server query alphabet `𝒬_t`. -/
  Query : Fin numServers → Type
  /-- Pre-shared input Hilbert space basis `Ã_t` held by server `t`. -/
  ServerIn : Fin numServers → Type
  /-- Output Hilbert space basis `𝒜_t` transmitted by server `t` to the client. -/
  ServerOut : Fin numServers → Type
  /-- Finiteness of server input spaces. -/
  instFintypeIn : ∀ t, Fintype (ServerIn t)
  /-- Decidable equality on server input spaces. -/
  instDecEqIn : ∀ t, DecidableEq (ServerIn t)
  /-- Finiteness of server output spaces. -/
  instFintypeOut : ∀ t, Fintype (ServerOut t)
  /-- Decidable equality on server output spaces. -/
  instDecEqOut : ∀ t, DecidableEq (ServerOut t)
  /-- Pre-shared entangled state `ρ_prev` across the `ℓ` servers. -/
  rhoPrev :
    Matrix (∀ t : Fin numServers, ServerIn t) (∀ t : Fin numServers, ServerIn t) ℂ
  /-- Validity of `ρ_prev` as a density matrix. -/
  isDensityMatrix_rhoPrev :
    let _ := instFintypeIn
    IsDensityMatrix rhoPrev
  /-- User query encoder `Enc_user(k, r) = (Q₁, ..., Q_ℓ)`. -/
  encUser : Fin numFiles → RUser → ∀ t : Fin numServers, Query t
  /-- Server `t`'s local CPTP map `Λ_t = Enc_{serv_t}(Q_t, W)`. -/
  encServ : ∀ t : Fin numServers,
    Query t → (Fin numFiles → Fin alphabetSize) →
    let _ := instFintypeIn
    let _ := instDecEqIn
    let _ := instFintypeOut
    let _ := instDecEqOut
    QuantumChannel (ServerIn t) (ServerOut t)
  /-- Client's POVM decoder `Dec(k, Q) = {Y_M}_{M=0}^m` (`Fin.last m` = failure). -/
  dec : Fin numFiles → (∀ t : Fin numServers, Query t) →
    let _ := instFintypeOut
    let _ := instDecEqOut
    POVM (Fin (alphabetSize + 1)) (∀ t : Fin numServers, ServerOut t)

namespace MultiServerQPIR

attribute [local instance] instFintypeIn instDecEqIn instFintypeOut instDecEqOut

/-- Product Kraus operator `⨂_t K_{t, j_t}` of local server CPTP channels. -/
def productKraus (P : MultiServerQPIR)
    (W : Fin P.numFiles → Fin P.alphabetSize)
    (Q : ∀ t : Fin P.numServers, P.Query t)
    (j : ∀ t : Fin P.numServers, Fin (P.encServ t (Q t) W).krausCount) :
    Matrix (∀ t : Fin P.numServers, P.ServerOut t)
      (∀ t : Fin P.numServers, P.ServerIn t) ℂ :=
  Matrix.of fun out inp => ∏ t : Fin P.numServers, (P.encServ t (Q t) W).kraus (j t) (out t) (inp t)

/-- Joint tensor-product CPTP action `(Λ₁ ⊗ ⋯ ⊗ Λ_ℓ)(ρ_prev)` received by the user
(`main.tex:186`). Defined via product Kraus operators `∏_t K_{t, j_t}`. -/
noncomputable def receivedState (P : MultiServerQPIR)
    (W : Fin P.numFiles → Fin P.alphabetSize)
    (Q : ∀ t : Fin P.numServers, P.Query t) :
    Matrix (∀ t : Fin P.numServers, P.ServerOut t)
      (∀ t : Fin P.numServers, P.ServerOut t) ℂ :=
  ∑ j : (∀ t : Fin P.numServers, Fin (P.encServ t (Q t) W).krausCount),
    P.productKraus W Q j * P.rhoPrev * (P.productKraus W Q j)ᴴ

/-- Product Kraus operators of local server CPTP maps satisfy `∑ j, K_j† K_j = 1`. -/
theorem sum_conjTranspose_mul_productKraus (P : MultiServerQPIR)
    (W : Fin P.numFiles → Fin P.alphabetSize)
    (Q : ∀ t : Fin P.numServers, P.Query t) :
    ∑ j : (∀ t : Fin P.numServers, Fin (P.encServ t (Q t) W).krausCount),
      (P.productKraus W Q j)ᴴ * P.productKraus W Q j = 1 := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
    productKraus, Matrix.of_apply]
  have hfactor : ∀ j : (∀ t : Fin P.numServers, Fin (P.encServ t (Q t) W).krausCount),
      ∑ out : (∀ t : Fin P.numServers, P.ServerOut t),
        star (∏ t, (P.encServ t (Q t) W).kraus (j t) (out t) (a t)) *
          ∏ t, (P.encServ t (Q t) W).kraus (j t) (out t) (b t) =
      ∏ t : Fin P.numServers,
        ∑ o : P.ServerOut t,
          star ((P.encServ t (Q t) W).kraus (j t) o (a t)) *
            (P.encServ t (Q t) W).kraus (j t) o (b t) := fun j => by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun out _ => ?_
    rw [star_prod, ← Finset.prod_mul_distrib]
  simp_rw [hfactor]
  have hprod_sum :
      (∏ t : Fin P.numServers,
        ∑ jt : Fin (P.encServ t (Q t) W).krausCount,
          ∑ o : P.ServerOut t,
            star ((P.encServ t (Q t) W).kraus jt o (a t)) *
              (P.encServ t (Q t) W).kraus jt o (b t)) =
      ∑ j : (∀ t : Fin P.numServers, Fin (P.encServ t (Q t) W).krausCount),
        ∏ t : Fin P.numServers,
          ∑ o : P.ServerOut t,
            star ((P.encServ t (Q t) W).kraus (j t) o (a t)) *
              (P.encServ t (Q t) W).kraus (j t) o (b t) :=
    Fintype.prod_sum (fun t jt =>
      ∑ o : P.ServerOut t,
        star ((P.encServ t (Q t) W).kraus jt o (a t)) *
          (P.encServ t (Q t) W).kraus jt o (b t))
  rw [← hprod_sum]
  have htp : ∀ t : Fin P.numServers,
      ∑ jt : Fin (P.encServ t (Q t) W).krausCount, ∑ o : P.ServerOut t,
        star ((P.encServ t (Q t) W).kraus jt o (a t)) *
          (P.encServ t (Q t) W).kraus jt o (b t) =
      if a t = b t then 1 else 0 := fun t => by
    have h := congrFun (congrFun (P.encServ t (Q t) W).trace_preserving (a t)) (b t)
    simpa [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
  simp_rw [htp]
  by_cases hab : a = b
  · subst hab
    simp
  · simp only [hab, ↓reduceIte]
    have hne : ∃ t, a t ≠ b t := Function.ne_iff.mp hab
    rcases hne with ⟨t₀, ht₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ t₀) (by simp [ht₀])

/-- The state `ρ_{W, Q}` received by the client is a valid density matrix. -/
theorem isDensityMatrix_receivedState (P : MultiServerQPIR)
    (W : Fin P.numFiles → Fin P.alphabetSize)
    (Q : ∀ t : Fin P.numServers, P.Query t) :
    IsDensityMatrix (P.receivedState W Q) := by
  have hK := P.sum_conjTranspose_mul_productKraus W Q
  refine ⟨?_, ?_⟩
  · unfold receivedState
    refine posSemidef_sum Finset.univ _ fun j _ => ?_
    simpa [Matrix.mul_assoc] using P.isDensityMatrix_rhoPrev.posSemidef.mul_mul_conjTranspose_same
      (P.productKraus W Q j)
  · unfold receivedState
    rw [Matrix.trace_sum]
    have hterm : ∀ j,
        (P.productKraus W Q j * P.rhoPrev * (P.productKraus W Q j)ᴴ).trace =
          ((P.productKraus W Q j)ᴴ * P.productKraus W Q j * P.rhoPrev).trace := fun j => by
      rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
    simp_rw [hterm, ← Matrix.trace_sum, ← Finset.sum_mul, hK, Matrix.one_mul]
    exact P.isDensityMatrix_rhoPrev.trace_eq_one

end MultiServerQPIR

/-! ### Definition 2: Computational Indistinguishability (`main.tex:191-196`) -/

/-- Definition 2 (`main.tex:191-196`): two distribution families `{D_{0,λ}}` and `{D_{1,λ}}`
are computationally indistinguishable with respect to an admissible class of quantum
polynomial-time distinguishers `Admissible` if every `A ∈ Admissible` achieves at most
negligible distinguishing advantage `|Pr_{x ← D_{0,λ}}[A(x) = 0] - Pr_{x ← D_{1,λ}}[A(x) = 0]|`. -/
def CompIndistinguishable {α : ℕ → Type*}
    (D₀ D₁ : ∀ lam : ℕ, PMF (α lam))
    (Admissible : (∀ lam, α lam → PMF Bool) → Prop) : Prop :=
  ∀ A : (∀ lam, α lam → PMF Bool), Admissible A →
    ∃ δ : ℕ → ℝ≥0, Cslib.Crypto.Negligible δ ∧
      ∀ lam : ℕ,
        |((D₀ lam).bind (A lam) false).toReal - ((D₁ lam).bind (A lam) false).toReal| ≤
          (δ lam : ℝ)

/-- Computational indistinguishability is reflexive. -/
theorem compIndistinguishable_refl {α : ℕ → Type*}
    (D : ∀ lam : ℕ, PMF (α lam))
    (Admissible : (∀ lam, α lam → PMF Bool) → Prop) :
    CompIndistinguishable D D Admissible := by
  intro A _
  exact ⟨fun _ => 0, Cslib.Crypto.negligible_zero, fun lam => by simp⟩

/-- Computational indistinguishability is symmetric. -/
theorem compIndistinguishable_symm {α : ℕ → Type*}
    {D₀ D₁ : ∀ lam : ℕ, PMF (α lam)}
    {Admissible : (∀ lam, α lam → PMF Bool) → Prop}
    (h : CompIndistinguishable D₀ D₁ Admissible) :
    CompIndistinguishable D₁ D₀ Admissible := by
  intro A hA
  rcases h A hA with ⟨δ, hδ, hbound⟩
  exact ⟨δ, hδ, fun lam => by rw [abs_sub_comm]; exact hbound lam⟩

/-- Computational indistinguishability is transitive (hybrid lemma). -/
theorem compIndistinguishable_trans {α : ℕ → Type*}
    {D₀ D₁ D₂ : ∀ lam : ℕ, PMF (α lam)}
    {Admissible : (∀ lam, α lam → PMF Bool) → Prop}
    (h₀₁ : CompIndistinguishable D₀ D₁ Admissible)
    (h₁₂ : CompIndistinguishable D₁ D₂ Admissible) :
    CompIndistinguishable D₀ D₂ Admissible := by
  intro A hA
  rcases h₀₁ A hA with ⟨δ₁, hδ₁, hb₁⟩
  rcases h₁₂ A hA with ⟨δ₂, hδ₂, hb₂⟩
  refine ⟨δ₁ + δ₂, hδ₁.add hδ₂, fun lam => ?_⟩
  calc
    |((D₀ lam).bind (A lam) false).toReal - ((D₂ lam).bind (A lam) false).toReal|
      ≤ |((D₀ lam).bind (A lam) false).toReal - ((D₁ lam).bind (A lam) false).toReal| +
        |((D₁ lam).bind (A lam) false).toReal - ((D₂ lam).bind (A lam) false).toReal| :=
          abs_sub_le _ _ _
    _ ≤ (δ₁ lam : ℝ) + (δ₂ lam : ℝ) := add_le_add (hb₁ lam) (hb₂ lam)
    _ = ((δ₁ + δ₂) lam : ℝ) := by simp

/-! ### Non-Degenerate Joint Witnesses for Section 2 Definitions -/

/-- Client register type for `fullDownloadQPIR`: `Fin n` at `r = 0`, `Fin n × (Fin n → Bool)`
at `r = 1`. -/
abbrev fullDownloadB (n : ℕ) (r : Fin 2) : Type :=
  if r.val = 0 then Fin n else Fin n × (Fin n → Bool)

/-- Concrete 1-round single-server full-download QPIR protocol on an `n`-bit database:
the server sends the entire `n`-bit database `x` to the client without receiving any query,
achieving perfect correctness (`δ = 0`), perfect privacy (`ε = 0`) against all servers, and
communication complexity `n` qubits. -/
@[expose] noncomputable def fullDownloadQPIR (n : ℕ) : SingleServerQPIR where
  rounds := 1
  A := fun _ => Fin n → Bool
  B := fullDownloadB n
  X := fun _ => Fin n → Bool
  Y := fun _ => Unit
  instFintypeA := fun _ => inferInstance
  instDecEqA := fun _ => inferInstance
  instFintypeB := fun r => by unfold fullDownloadB; split_ifs <;> infer_instance
  instDecEqB := fun r => by unfold fullDownloadB; split_ifs <;> infer_instance
  instFintypeX := fun _ => inferInstance
  instDecEqX := fun _ => inferInstance
  instFintypeY := fun _ => inferInstance
  instDecEqY := fun _ => inferInstance
  Y_zero_equiv := Equiv.refl Unit
  Y_last_equiv := Equiv.refl Unit
  serverOp := fun _ =>
    QuantumChannel.ofIsometry
      (Matrix.of fun (out : (Fin n → Bool) × (Fin n → Bool))
          (inp : (Fin n → Bool) × Unit) =>
        if out.1 = inp.1 ∧ out.2 = inp.1 then (1 : ℂ) else 0)
      (by
        ext ⟨a, u⟩ ⟨b, v⟩
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
          Matrix.one_apply, Fintype.sum_prod_type]
        have huv : u = v := Subsingleton.elim u v
        subst huv
        by_cases hab : a = b
        · subst hab
          simp only [↓reduceIte]
          rw [Finset.sum_eq_single a]
          · rw [Finset.sum_eq_single a]
            · simp
            · intro y _ hy; simp [hy]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · intro x _ hx; refine Finset.sum_eq_zero fun y _ => ?_; simp [hx]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · have hne : (a, u) ≠ (b, u) := fun h => hab (congrArg Prod.fst h)
          simp only [hne, ↓reduceIte]
          refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
          split_ifs with h1 h2
          · exact (hab (h1.1.symm.trans h2.1)).elim
          · simp
          · simp
          · simp)
  clientOp := fun r => by
    have hr : r = 0 := Subsingleton.elim r 0
    subst hr
    change QuantumChannel (Fin n × (Fin n → Bool)) ((Fin n × (Fin n → Bool)) × Unit)
    exact QuantumChannel.ofEquiv
      { toFun := fun (i, x) => ((i, x), ())
        invFun := fun ((i, x), _) => (i, x)
        left_inv := fun _ => rfl
        right_inv := fun ((_, _), u) => by cases u; rfl }

/-- The 1-round full-download protocol on `n` bits uses exactly `n` qubits of communication. -/
theorem totalCommQubits_fullDownloadQPIR (n : ℕ) :
    (fullDownloadQPIR n).totalCommQubits = n := by
  unfold SingleServerQPIR.totalCommQubits fullDownloadQPIR
  simp [Nat.clog_pow]

/-- Tracing out the server register `α` and trivial reference `Unit` from a product basis state
`|a⟩ ⊗ |b⟩ ⊗ |()⟩` leaves `|b⟩⟨b|`. -/
private theorem partialTraceRight_partialTraceLeft_pureState_ket
    {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β] (a : α) (b : β) :
    partialTraceRight (partialTraceLeft (pureState (ket (a, (b, ()))))) =
      pureState (ket b) := by
  ext p q
  simp only [partialTraceRight_apply, partialTraceLeft_apply, pureState_apply, ket_apply,
    Fintype.sum_unique]
  rw [Finset.sum_eq_single a]
  · simp
  · intro x _ hx; simp [hx]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Identification of the server input register `(fullDownloadQPIR n).A 0` with `Fin n → Bool`. -/
@[expose] def fullDownloadA0 (n : ℕ) : (fullDownloadQPIR n).A 0 ≃ (Fin n → Bool) :=
  Equiv.refl _

/-- Identification of the client input register `(fullDownloadQPIR n).B 0` with `Fin n`. -/
@[expose] def fullDownloadB0 (n : ℕ) : (fullDownloadQPIR n).B 0 ≃ Fin n :=
  Equiv.refl _

/-- Identification of the final server register `(fullDownloadQPIR n).A k` with `Fin n → Bool`. -/
@[expose] def fullDownloadAk (n : ℕ) :
    (fullDownloadQPIR n).A (Fin.last (fullDownloadQPIR n).rounds) ≃ (Fin n → Bool) :=
  Equiv.refl _

/-- Identification of the final client register `(fullDownloadQPIR n).B k` with
`Fin n × (Fin n → Bool)`. -/
@[expose] def fullDownloadBk (n : ℕ) :
    (fullDownloadQPIR n).B (Fin.last (fullDownloadQPIR n).rounds) ≃ Fin n × (Fin n → Bool) :=
  Equiv.refl _

/-- The final state of `fullDownloadQPIR n` on computational basis input `|x⟩ ⊗ |i⟩ ⊗ |()⟩`
is `|x⟩ ⊗ |(i, x)⟩ ⊗ |()⟩`. -/
theorem finalState_fullDownloadQPIR (n : ℕ) (x : Fin n → Bool) (i : Fin n) :
    let _ := (fullDownloadQPIR n).instDecEqA
    let _ := (fullDownloadQPIR n).instDecEqB
    (fullDownloadQPIR n).finalState Unit
      (pureState (ket ((fullDownloadA0 n).symm x, ((fullDownloadB0 n).symm i, ())))) =
    pureState (ket ((fullDownloadAk n).symm x, ((fullDownloadBk n).symm (i, x), ()))) := by
  intro _ _
  let _ := (fullDownloadQPIR n).instFintypeA
  let _ := (fullDownloadQPIR n).instFintypeB
  let _ := (fullDownloadQPIR n).instFintypeX
  let _ := (fullDownloadQPIR n).instDecEqX
  let _ := (fullDownloadQPIR n).instFintypeY
  let _ := (fullDownloadQPIR n).instDecEqY
  have h0 : 0 < (fullDownloadQPIR n).rounds := Nat.zero_lt_one
  let r0 : Fin (fullDownloadQPIR n).rounds := ⟨0, h0⟩
  unfold SingleServerQPIR.finalState
  have hstep : (fullDownloadQPIR n).evenStepState Unit
      (pureState (ket ((fullDownloadA0 n).symm x, ((fullDownloadB0 n).symm i, ()))))
      (Fin.last (fullDownloadQPIR n).rounds) =
      ((fullDownloadQPIR n).roundChannel Unit r0).apply
        ((fullDownloadQPIR n).evenStepState Unit
          (pureState (ket ((fullDownloadA0 n).symm x, ((fullDownloadB0 n).symm i, ()))))
          r0.castSucc) :=
    SingleServerQPIR.evenStepState_succ _ _ _ r0
  let z0 : ((fullDownloadQPIR n).A r0.castSucc × (fullDownloadQPIR n).Y r0.castSucc) ×
      ((fullDownloadQPIR n).B r0.castSucc × Unit) :=
    ((fullDownloadQPIR n).initEquiv Unit)
      ((fullDownloadA0 n).symm x, ((fullDownloadB0 n).symm i, ()))
  have hinit : (fullDownloadQPIR n).evenStepState Unit
      (pureState (ket ((fullDownloadA0 n).symm x, ((fullDownloadB0 n).symm i, ()))))
      r0.castSucc = pureState (ket z0) := by
    change (fullDownloadQPIR n).evenStepState Unit _ 0 = _
    rw [SingleServerQPIR.evenStepState_zero, QuantumChannel.apply_ofEquiv_pureState_ket]
    rfl
  rw [hstep, hinit, SingleServerQPIR.roundChannel]
  rw [QuantumChannel.apply_comp, QuantumChannel.apply_comp, QuantumChannel.apply_comp]
  let a1 : (fullDownloadQPIR n).A r0.succ := (fullDownloadAk n).symm x
  let x1 : (fullDownloadQPIR n).X r0 := x
  let b0 : (fullDownloadQPIR n).B r0.castSucc := (fullDownloadB0 n).symm i
  let b1 : (fullDownloadQPIR n).B r0.succ := (fullDownloadBk n).symm (i, x)
  let y1 : (fullDownloadQPIR n).Y r0.succ := ()
  have hserver :
      (((fullDownloadQPIR n).serverOp r0).tensorId
        ((fullDownloadQPIR n).B r0.castSucc × Unit)).apply (pureState (ket z0)) =
      pureState (ket ((a1, x1), (b0, ()))) := by
    exact QuantumChannel.apply_tensorId_ofIsometry_pureState_ket
      (Matrix.of fun (out : (Fin n → Bool) × (Fin n → Bool))
          (inp : (Fin n → Bool) × Unit) =>
        if out.1 = inp.1 ∧ out.2 = inp.1 then (1 : ℂ) else 0)
      _ (x, ()) (x, x) (i, ()) (fun p => by
        cases p with
        | mk p1 p2 =>
          simp only [Matrix.of_apply, Prod.mk.injEq])
  rw [hserver, QuantumChannel.apply_ofEquiv_pureState_ket]
  have hclient :
      (((fullDownloadQPIR n).clientOp r0).tensorId
        ((fullDownloadQPIR n).A r0.succ × Unit)).apply
        (pureState (ket (((fullDownloadQPIR n).swapToClient r0 Unit) ((a1, x1), (b0, ()))))) =
      pureState (ket ((b1, y1), (a1, ()))) := by
    exact QuantumChannel.apply_tensorId_ofEquiv_pureState_ket
      { toFun := fun (i', x') => ((i', x'), ())
        invFun := fun ((i', x'), _) => (i', x')
        left_inv := fun _ => rfl
        right_inv := fun ((_, _), u) => by cases u; rfl }
      (i, x) (x, ())
  rw [hclient, QuantumChannel.apply_ofEquiv_pureState_ket]
  let z1 : ((fullDownloadQPIR n).A (Fin.last (fullDownloadQPIR n).rounds) ×
      (fullDownloadQPIR n).Y (Fin.last (fullDownloadQPIR n).rounds)) ×
      ((fullDownloadQPIR n).B (Fin.last (fullDownloadQPIR n).rounds) × Unit) :=
    ((fullDownloadQPIR n).swapToServer r0 Unit) ((b1, y1), (a1, ()))
  change (QuantumChannel.ofEquiv ((fullDownloadQPIR n).finalEquiv Unit)).apply
      (pureState (ket z1)) = _
  rw [QuantumChannel.apply_ofEquiv_pureState_ket]
  rfl

/-- Computational-basis decoding POVM for `fullDownloadQPIR n`: projects onto `(i, x)` with
`x i = b`. -/
def fullDownloadDecodePOVM (n : ℕ) : POVM Bool (Fin n × (Fin n → Bool)) where
  effect := fun b =>
    Matrix.diagonal fun p : Fin n × (Fin n → Bool) => if p.2 p.1 = b then (1 : ℂ) else 0
  posSemidef := fun b => Matrix.posSemidef_diagonal_iff.mpr fun p => by
    split_ifs <;> simp
  sum_effect := by
    ext p q
    simp only [Matrix.sum_apply, Matrix.diagonal_apply, Matrix.one_apply, Fintype.sum_bool]
    by_cases hpq : p = q
    · subst hpq
      cases p.2 p.1 <;> simp
    · simp [hpq]

/-- Decoding `|i, x⟩⟨i, x|` with `fullDownloadDecodePOVM n` returns `x i` with probability `1`. -/
theorem densityProb_fullDownloadDecodePOVM (n : ℕ) (x : Fin n → Bool) (i : Fin n) :
    (fullDownloadDecodePOVM n).densityProb (pureState (ket (i, x))) (x i) = 1 := by
  rw [POVM.densityProb_pureState]
  have hcomplex : (((fullDownloadDecodePOVM n).prob (ket (i, x)) (x i) : ℝ) : ℂ) = 1 := by
    rw [POVM.ofReal_prob]
    simp [fullDownloadDecodePOVM, dotProduct, Matrix.mulVec_diagonal, ket_apply]
  exact_mod_cast hcomplex

/-- Concrete non-degenerate witness inhabiting Definition 1, Definition 4, and
`IsCorrectQPIR` on `n = 2` bits (`δ = 0`, `C = 2` qubits). -/
theorem singleServerQPIR_nonvacuous :
    (fullDownloadQPIR 2).totalCommQubits = 2 ∧
    (fullDownloadQPIR 2).IsQuantumSpecious (fullDownloadQPIR 2).honestAdversary ∧
    (fullDownloadQPIR 2).IsCorrectQPIR (fullDownloadA0 2) (fullDownloadB0 2) 0 := by
  refine ⟨totalCommQubits_fullDownloadQPIR 2,
    SingleServerQPIR.isQuantumSpecious_honest _, ?_⟩
  let _ := (fullDownloadQPIR 2).instFintypeA
  let _ := (fullDownloadQPIR 2).instDecEqA
  let _ := (fullDownloadQPIR 2).instFintypeB
  let _ := (fullDownloadQPIR 2).instDecEqB
  refine ⟨(fullDownloadDecodePOVM 2).reindex (fullDownloadBk 2).symm, fun x i => ?_⟩
  dsimp only
  have hfin : (fullDownloadQPIR 2).finalState Unit
      (pureState (ket ((fullDownloadA0 2).symm x, ((fullDownloadB0 2).symm i, ())))) =
      pureState (ket ((fullDownloadAk 2).symm x, ((fullDownloadBk 2).symm (i, x), ()))) :=
    finalState_fullDownloadQPIR 2 x i
  rw [hfin, partialTraceRight_partialTraceLeft_pureState_ket]
  have hprob : ((fullDownloadDecodePOVM 2).reindex (fullDownloadBk 2).symm).densityProb
      (pureState (ket ((fullDownloadBk 2).symm (i, x)))) (x i) = 1 :=
    densityProb_fullDownloadDecodePOVM 2 x i
  linarith

/-- Equivalence identifying `Bool × Bool` with `Fin 2 → Bool`. -/
@[expose] def pairBoolEquiv : (Bool × Bool) ≃ (Fin 2 → Bool) where
  toFun := fun (a, b) t => if t = 0 then a else b
  invFun := fun f => (f 0, f 1)
  left_inv := fun (_, _) => rfl
  right_inv := fun f => by ext t; fin_cases t <;> rfl

/-- Concrete non-degenerate 2-server QPIR witness inhabiting Definition 1' (`ℓ = n = m = 2`,
non-trivial maximally entangled Bell state `|Φ⁺⟩` shared between servers). -/
@[expose] noncomputable def bellTwoServerWitness : MultiServerQPIR where
  numServers := 2
  numFiles := 2
  alphabetSize := 2
  numServers_gt_one := by decide
  numFiles_gt_one := by decide
  alphabetSize_gt_one := by decide
  RUser := Bool
  Query := fun _ => Bool
  ServerIn := fun _ => Bool
  ServerOut := fun _ => Bool
  instFintypeIn := fun _ => inferInstance
  instDecEqIn := fun _ => inferInstance
  instFintypeOut := fun _ => inferInstance
  instDecEqOut := fun _ => inferInstance
  rhoPrev := Matrix.reindex pairBoolEquiv pairBoolEquiv (pureState bell)
  isDensityMatrix_rhoPrev := by
    have hch := (QuantumChannel.ofEquiv pairBoolEquiv).isDensityMatrix_apply
      (isDensityMatrix_pureState norm_bell)
    simpa [QuantumChannel.apply_ofEquiv] using hch
  encUser := fun k r t => if t = 0 then r else xor r (k.val = 1)
  encServ := fun _ _ _ => QuantumChannel.id Bool
  dec := fun _ _ => POVM.const (0 : Fin 3)

/-- `bellTwoServerWitness` produces a valid density matrix upon server encoding. -/
theorem multiServerQPIR_nonvacuous (W : Fin 2 → Fin 2) (k : Fin 2) (r : Bool) :
    let _ := bellTwoServerWitness.instFintypeOut
    IsDensityMatrix (bellTwoServerWitness.receivedState W (bellTwoServerWitness.encUser k r)) :=
  bellTwoServerWitness.isDensityMatrix_receivedState W _

end Papers.arxiv_2504_04041
