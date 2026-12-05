module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Duan, Ehab Al-Shaer, "Outsourcing
   SAT-based Verification Computations in Network Security", arXiv:2505.16137,
   https://arxiv.org/abs/2505.16137. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2505.16137/README.md.
-/

public import CslibFrontier.Computability.Probabilistic.Parameter
public import CslibFrontier.Crypto.Computational.Basic
public import CslibFrontier.Logics.Propositional.CNF
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Outsourcing SAT-Based Verification (`arXiv:2505.16137`)

This module defines the shared mathematical objects used across our formalization of Qi Duan and
Ehab Al-Shaer, *"Outsourcing SAT-based Verification Computations in Network Security"*
(`arXiv:2505.16137`):

- **Section 2.1 & 2.3 (`main.tex:283-401`)**: Three-step SAT outsourcing protocols
  `OutsourcingProtocol` and the two security definitions (`IsFullOutsourceSecure`,
  `IsInstancePrivate`) built directly on `Cslib.Crypto.ComputationallyIndistinguishable` and
  `Cslib.Probability.IsPPT`.
- **Section 3.2 (`main.tex:458-486`)**: Fixed-arity 3SAT instances `ThreeClause` and `ThreeSAT`
  bridged to `Cslib.Logic.PL.CNF`, the 0/1 linear constraint system `(clauseMatrix, clauseRHS)`
  of Equation (1) (`main.tex:469`), and 0/1 vector/matrix predicates `IsZeroOneVec`,
  `IsZeroOneMatrix`.

All definitions and theorems live under `namespace Papers.«arxiv-2505.16137»` and rely only on
standard Lean axioms.
-/

public section

namespace Papers.arxiv_2505_16137

open Cslib.Logic.PL Cslib.Crypto Cslib.Probability
open Turing.MultiTapeTM Matrix

/-! ## Section 2.1 & 2.3: Outsourcing Protocols and Security Definitions -/

/-- A three-step outsourcing protocol `(C, S)` (`main.tex:289-298`): the client `C` randomizes an
input `x : In` into an outsourced query and local state `(q, st)`, the cloud service provider `S`
solves `q`, and the client derandomizes `(st, a)` into an output `Out`. -/
structure OutsourcingProtocol (In Out State : Type) where
  /-- Client randomization producing `(outsourcedQuery, localState)` for security parameter `n`. -/
  randomize : ℕ → In → Cslib.ProbComp (List Bool × State)
  /-- Service provider solver evaluated on security parameter `n` and outsourced query. -/
  solve : ℕ → List Bool → Cslib.ProbComp (List Bool)
  /-- Client derandomization recovering the output from local state and provider response. -/
  derandomize : State → List Bool → Out

/-- Distribution of the end-to-end execution `C^S(x)` at security parameter `n`. -/
noncomputable def OutsourcingProtocol.exec {In Out State : Type}
    (P : OutsourcingProtocol In Out State) (n : ℕ) (x : In) : PMF Out :=
  Cslib.ProbComp.eval do
    let qs ← P.randomize n x
    let ans ← P.solve n qs.1
    pure (P.derandomize qs.2 ans)

/-- Distribution of the outsourced query seen by the service provider on input `x`. -/
noncomputable def OutsourcingProtocol.queryView {In Out State : Type}
    (P : OutsourcingProtocol In Out State) (x : In) (n : ℕ) : PMF (List Bool) :=
  (Cslib.ProbComp.eval (P.randomize n x)).map Prod.fst

/-- Correctness condition (`main.tex:369, 398`): `C^S` implements relation `alg : In → Out → Prop`
when every output in the support of `P.exec n x` satisfies `alg x y`. -/
def OutsourcingProtocol.Implements {In Out State : Type}
    (P : OutsourcingProtocol In Out State) (alg : In → Out → Prop) : Prop :=
  ∀ (n : ℕ) (x : In) (y : Out), y ∈ (P.exec n x).support → alg x y

/-- Real joint view of an adversarial environment `E` and malicious server `S'` interacting with
client `C` of protocol `P` (`main.tex:370-375`). Given security parameter `n`, `E` samples an
input `x` and auxiliary state `aux`, the client randomizes `x` to `(q, st)`, `S'` responds with
`ans`, and the observable view encodes `(aux, q, encOut (derandomize st ans))`. -/
noncomputable def OutsourcingProtocol.realAdversarialView {In Out State : Type}
    (P : OutsourcingProtocol In Out State) (encOut : Out ↪ List Bool)
    (env : ℕ → List Bool → Cslib.ProbComp (In × List Bool))
    (malServer : ℕ → List Bool → Cslib.ProbComp (List Bool))
    (n : ℕ) : PMF (List Bool) :=
  Cslib.ProbComp.eval do
    let xa ← env n []
    let qs ← P.randomize n xa.1
    let ans ← malServer n qs.1
    let out := P.derandomize qs.2 ans
    pure (encPair encBits (encPair encBits encBits) (xa.2, (qs.1, encOut out)))

/-- Simulated joint view produced by a pair of simulators `(S₁, S₂)` (`main.tex:372-375`). -/
noncomputable def simulatedOutsourcingView
    (sim₁ sim₂ : ℕ → List Bool → Cslib.ProbComp (List Bool))
    (n : ℕ) : PMF (List Bool) :=
  Cslib.ProbComp.eval do
    let s₁ ← sim₁ n []
    let s₂ ← sim₂ n s₁
    pure (encPair encBits encBits (s₁, s₂))

/-- **Definition 1 (Full Outsourcing-Security)** (`main.tex:365-376`): `(C, S)` is a full
outsource-secure implementation of `alg` if `C^S` correctly implements `alg`, and for every PPT
adversary `(E, S')` there exist PPT simulators `(S₁, S₂)` whose simulated view is computationally
indistinguishable from the real adversarial view. -/
def OutsourcingProtocol.IsFullOutsourceSecure {In Out State : Type}
    (P : OutsourcingProtocol In Out State)
    (encIn : In ↪ List Bool) (encOut : Out ↪ List Bool)
    (alg : In → Out → Prop) : Prop :=
  P.Implements alg ∧
    ∀ (env : ℕ → List Bool → Cslib.ProbComp (In × List Bool))
      (malServer : ℕ → List Bool → Cslib.ProbComp (List Bool)),
      IsPPT (encPair encIn encBits) env →
      IsPPT encBits malServer →
      ∃ (sim₁ sim₂ : ℕ → List Bool → Cslib.ProbComp (List Bool)),
        IsPPT encBits sim₁ ∧
        IsPPT encBits sim₂ ∧
        ComputationallyIndistinguishable
          (P.realAdversarialView encOut env malServer)
          (simulatedOutsourcingView sim₁ sim₂)

/-- **Definition 2 (Instance-privacy Outsourcing)** (`main.tex:395-401`): `(C, S)` is an
instance-privacy outsourcing of `alg` if `C^S` correctly implements `alg`, and for every pair of
inputs `x, x'` with the same set of solutions (`∀ y, alg x y ↔ alg x' y`), their outsourced query
views are computationally indistinguishable. -/
def OutsourcingProtocol.IsInstancePrivate {In Out State : Type}
    (P : OutsourcingProtocol In Out State) (alg : In → Out → Prop) : Prop :=
  P.Implements alg ∧
    ∀ x x' : In, (∀ y : Out, alg x y ↔ alg x' y) →
      ComputationallyIndistinguishable (P.queryView x) (P.queryView x')

theorem OutsourcingProtocol.exec_eq {In Out State : Type}
    (P : OutsourcingProtocol In Out State) (n : ℕ) (x : In) :
    P.exec n x = Cslib.ProbComp.eval (do
      let qs ← P.randomize n x
      let ans ← P.solve n qs.1
      pure (P.derandomize qs.2 ans)) := by rfl

theorem OutsourcingProtocol.queryView_eq {In Out State : Type}
    (P : OutsourcingProtocol In Out State) (x : In) (n : ℕ) :
    P.queryView x n = (Cslib.ProbComp.eval (P.randomize n x)).map Prod.fst := by rfl

theorem OutsourcingProtocol.implements_iff {In Out State : Type}
    (P : OutsourcingProtocol In Out State) (alg : In → Out → Prop) :
    P.Implements alg ↔ ∀ (n : ℕ) (x : In) (y : Out), y ∈ (P.exec n x).support → alg x y := by
  rfl

theorem OutsourcingProtocol.realAdversarialView_eq {In Out State : Type}
    (P : OutsourcingProtocol In Out State) (encOut : Out ↪ List Bool)
    (env : ℕ → List Bool → Cslib.ProbComp (In × List Bool))
    (malServer : ℕ → List Bool → Cslib.ProbComp (List Bool)) (n : ℕ) :
    P.realAdversarialView encOut env malServer n =
      Cslib.ProbComp.eval (do
        let xa ← env n []
        let qs ← P.randomize n xa.1
        let ans ← malServer n qs.1
        let out := P.derandomize qs.2 ans
        pure (encPair encBits (encPair encBits encBits) (xa.2, (qs.1, encOut out)))) := by rfl

theorem simulatedOutsourcingView_eq
    (sim₁ sim₂ : ℕ → List Bool → Cslib.ProbComp (List Bool)) (n : ℕ) :
    simulatedOutsourcingView sim₁ sim₂ n =
      Cslib.ProbComp.eval (do
        let s₁ ← sim₁ n []
        let s₂ ← sim₂ n s₁
        pure (encPair encBits encBits (s₁, s₂))) := by rfl

theorem OutsourcingProtocol.isFullOutsourceSecure_iff {In Out State : Type}
    (P : OutsourcingProtocol In Out State)
    (encIn : In ↪ List Bool) (encOut : Out ↪ List Bool)
    (alg : In → Out → Prop) :
    P.IsFullOutsourceSecure encIn encOut alg ↔
      P.Implements alg ∧
        ∀ (env : ℕ → List Bool → Cslib.ProbComp (In × List Bool))
          (malServer : ℕ → List Bool → Cslib.ProbComp (List Bool)),
          IsPPT (encPair encIn encBits) env →
          IsPPT encBits malServer →
          ∃ (sim₁ sim₂ : ℕ → List Bool → Cslib.ProbComp (List Bool)),
            IsPPT encBits sim₁ ∧
            IsPPT encBits sim₂ ∧
            ComputationallyIndistinguishable
              (P.realAdversarialView encOut env malServer)
              (simulatedOutsourcingView sim₁ sim₂) := by
  rfl

theorem OutsourcingProtocol.isInstancePrivate_iff {In Out State : Type}
    (P : OutsourcingProtocol In Out State) (alg : In → Out → Prop) :
    P.IsInstancePrivate alg ↔
      P.Implements alg ∧
        ∀ x x' : In, (∀ y : Out, alg x y ↔ alg x' y) →
          ComputationallyIndistinguishable (P.queryView x) (P.queryView x') := by
  rfl

/-! ## Section 3.2: 3SAT Instances and 0/1 Linear Constraint Encoding -/

/-- A 3-literal clause `x'_{i1} ∨ x'_{i2} ∨ x'_{i3}` over `n` Boolean variables
(`main.tex:463-466`), using `Cslib.Logic.PL.Literal`. -/
abbrev ThreeClause (n : ℕ) : Type := Fin 3 → Literal (Fin n)

/-- A 3SAT instance with `n` variables and `m` clauses (`main.tex:458-476`). -/
abbrev ThreeSAT (n m : ℕ) : Type := Fin m → ThreeClause n

/-- Convert a `ThreeClause n` into a canonical `Cslib.Logic.PL.Clause (Fin n)`. -/
def ThreeClause.toClause {n : ℕ} (c : ThreeClause n) : Clause (Fin n) :=
  List.ofFn c

/-- Convert a `ThreeSAT n m` instance into a canonical `Cslib.Logic.PL.CNF (Fin n)`. -/
def ThreeSAT.toCNF {n m : ℕ} (φ : ThreeSAT n m) : CNF (Fin n) :=
  List.ofFn fun i ↦ (φ i).toClause

/-- Number of satisfied literals in a 3-literal clause under assignment `σ` (`main.tex:496-505`). -/
def ThreeClause.satLiteralCount {n : ℕ} (c : ThreeClause n) (σ : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun k : Fin 3 ↦ Literal.eval σ (c k) = true).card

@[simp]
theorem ThreeClause.length_toClause {n : ℕ} (c : ThreeClause n) :
    c.toClause.length = 3 := by
  simp [ThreeClause.toClause]

@[simp]
theorem ThreeSAT.length_toCNF {n m : ℕ} (φ : ThreeSAT n m) :
    φ.toCNF.length = m := by
  simp [ThreeSAT.toCNF]

theorem ThreeSAT.toCNF_eq_ofFn {n m : ℕ} (φ : ThreeSAT n m) :
    φ.toCNF = List.ofFn fun i ↦ (φ i).toClause := by rfl

theorem ThreeClause.eval_toClause {n : ℕ} (c : ThreeClause n) (σ : Fin n → Bool) :
    c.toClause.eval σ =
      (Literal.eval σ (c 0) || Literal.eval σ (c 1) || Literal.eval σ (c 2)) := by
  simp only [ThreeClause.toClause, List.ofFn_succ, List.ofFn_zero, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Clause.eval_cons, Clause.eval_nil, Bool.or_false, Bool.or_assoc]

theorem ThreeSAT.clause_length_eq_three {n m : ℕ} (φ : ThreeSAT n m)
    {c : Clause (Fin n)} (hc : c ∈ φ.toCNF) : c.length = 3 := by
  rw [ThreeSAT.toCNF, List.mem_ofFn] at hc
  rcases hc with ⟨i, rfl⟩
  exact (φ i).length_toClause

theorem ThreeClause.eval_toClause_eq_true_iff {n : ℕ} (c : ThreeClause n) (σ : Fin n → Bool) :
    c.toClause.eval σ = true ↔ ∃ k : Fin 3, Literal.eval σ (c k) = true := by
  rw [Clause.eval_eq_true_iff]
  constructor
  · rintro ⟨l, hl, hσ⟩
    rw [ThreeClause.toClause, List.mem_ofFn] at hl
    rcases hl with ⟨k, rfl⟩
    exact ⟨k, (Literal.eval_eq_true_iff σ (c k)).2 hσ⟩
  · rintro ⟨k, hk⟩
    exact ⟨c k, by rw [ThreeClause.toClause, List.mem_ofFn]; exact ⟨k, rfl⟩,
      (Literal.eval_eq_true_iff σ (c k)).1 hk⟩

theorem ThreeSAT.eval_toCNF_eq_true_iff {n m : ℕ} (φ : ThreeSAT n m) (σ : Fin n → Bool) :
    φ.toCNF.eval σ = true ↔ ∀ i : Fin m, (φ i).toClause.eval σ = true := by
  rw [CNF.eval_eq_true_iff]
  constructor
  · intro h i
    exact h ((φ i).toClause) (by rw [ThreeSAT.toCNF, List.mem_ofFn]; exact ⟨i, rfl⟩)
  · intro h c hc
    rw [ThreeSAT.toCNF, List.mem_ofFn] at hc
    rcases hc with ⟨i, rfl⟩
    exact h i

theorem ThreeClause.satLiteralCount_le_three {n : ℕ} (c : ThreeClause n) (σ : Fin n → Bool) :
    c.satLiteralCount σ ≤ 3 := by
  calc c.satLiteralCount σ
      ≤ (Finset.univ : Finset (Fin 3)).card := Finset.card_filter_le _ _
    _ = 3 := by simp

theorem ThreeClause.eval_toClause_iff_satLiteralCount_pos {n : ℕ}
    (c : ThreeClause n) (σ : Fin n → Bool) :
    c.toClause.eval σ = true ↔ 0 < c.satLiteralCount σ := by
  rw [ThreeClause.eval_toClause_eq_true_iff, ThreeClause.satLiteralCount, Finset.card_pos]
  simp [Finset.Nonempty]

/-! ### Column Indexing and Matrix Equation `A X = B` (`main.tex:467-476`) -/

/-- Column index of original variable `y_j` (`0 ≤ j < n`) in the `(n + 2m)`-column matrix `A`. -/
def varCol {n m : ℕ} (j : Fin n) : Fin (n + 2 * m) :=
  ⟨j.1, by omega⟩

/-- Column index of the first dummy variable `y_{d_{i,1}}` for clause `i` (`n + 2i`). -/
def dummyCol1 {n m : ℕ} (i : Fin m) : Fin (n + 2 * m) :=
  ⟨n + 2 * i.1, by omega⟩

/-- Column index of the second dummy variable `y_{d_{i,2}}` for clause `i` (`n + 2i + 1`). -/
def dummyCol2 {n m : ℕ} (i : Fin m) : Fin (n + 2 * m) :=
  ⟨n + 2 * i.1 + 1, by omega⟩

@[simp]
theorem val_varCol {n m : ℕ} (j : Fin n) : (varCol (m := m) j).1 = j.1 := by rfl

@[simp]
theorem val_dummyCol1 {n m : ℕ} (i : Fin m) : (dummyCol1 (n := n) i).1 = n + 2 * i.1 := by rfl

@[simp]
theorem val_dummyCol2 {n m : ℕ} (i : Fin m) :
    (dummyCol2 (n := n) i).1 = n + 2 * i.1 + 1 := by rfl

theorem varCol_eq_mk {n m : ℕ} (j : Fin n) :
    varCol (m := m) j = ⟨j.1, by omega⟩ := Fin.ext (val_varCol j)

theorem dummyCol1_eq_mk {n m : ℕ} (i : Fin m) :
    dummyCol1 (n := n) i = ⟨n + 2 * i.1, by omega⟩ := Fin.ext (val_dummyCol1 i)

theorem dummyCol2_eq_mk {n m : ℕ} (i : Fin m) :
    dummyCol2 (n := n) i = ⟨n + 2 * i.1 + 1, by omega⟩ := Fin.ext (val_dummyCol2 i)

theorem varCol_injective {n m : ℕ} : Function.Injective (varCol (n := n) (m := m)) := by
  intro a b h
  have hv : (varCol (m := m) a).1 = (varCol (m := m) b).1 := congrArg Fin.val h
  exact Fin.ext hv

theorem dummyCol1_injective {n m : ℕ} : Function.Injective (dummyCol1 (n := n) (m := m)) := by
  intro a b h
  have hv : n + 2 * a.1 = n + 2 * b.1 := congrArg Fin.val h
  exact Fin.ext (by omega)

theorem dummyCol2_injective {n m : ℕ} : Function.Injective (dummyCol2 (n := n) (m := m)) := by
  intro a b h
  have hv : n + 2 * a.1 + 1 = n + 2 * b.1 + 1 := congrArg Fin.val h
  exact Fin.ext (by omega)

theorem varCol_ne_dummyCol1 {n m : ℕ} (j : Fin n) (i : Fin m) :
    varCol (m := m) j ≠ dummyCol1 (n := n) i := by
  intro h
  have := congrArg Fin.val h
  simp only [val_varCol, val_dummyCol1] at this
  omega

theorem varCol_ne_dummyCol2 {n m : ℕ} (j : Fin n) (i : Fin m) :
    varCol (m := m) j ≠ dummyCol2 (n := n) i := by
  intro h
  have := congrArg Fin.val h
  simp only [val_varCol, val_dummyCol2] at this
  omega

theorem dummyCol1_ne_dummyCol2 {n m : ℕ} (i₁ i₂ : Fin m) :
    dummyCol1 (n := n) i₁ ≠ dummyCol2 (n := n) i₂ := by
  intro h
  have := congrArg Fin.val h
  simp only [val_dummyCol1, val_dummyCol2] at this
  omega

/-- The `m × (n + 2m)` constraint matrix `A` of Equation (1) (`main.tex:469-476`) over a
commutative ring `R`. For clause `i`, original variable column `j` has coefficient
`∑ k : Fin 3, ±1` (summed over literals referencing `j`), and the two dummy columns `n + 2i`
and `n + 2i + 1` have entry `1`. -/
def clauseMatrix (R : Type*) [CommRing R] {n m : ℕ} (φ : ThreeSAT n m) :
    Matrix (Fin m) (Fin (n + 2 * m)) R :=
  Matrix.of fun i col ↦
    if h : col.1 < n then
      ∑ k : Fin 3, if (φ i k).1 = ⟨col.1, h⟩ then
        (if (φ i k).2 then (1 : R) else -1)
      else 0
    else if col.1 = n + 2 * i.1 ∨ col.1 = n + 2 * i.1 + 1 then 1
    else 0

/-- The right-hand-side vector `B` of Equation (1) (`main.tex:469-476`), where `B_i = 3 - (# negated
literals in clause i)`. -/
def clauseRHS (R : Type*) [CommRing R] {n m : ℕ} (φ : ThreeSAT n m) : Fin m → R :=
  fun i ↦ 3 - ∑ k : Fin 3, if (φ i k).2 then (0 : R) else 1

/-- Value of a literal `l` evaluated on a ring-valued variable vector `y`: `y v` for a positive
literal `(v, true)` and `1 - y v` for a negated literal `(v, false)` (`main.tex:472-473`). -/
def literalLinearValue {R : Type*} [CommRing R] {n : ℕ}
    (l : Literal (Fin n)) (y : Fin n → R) : R :=
  if l.2 then y l.1 else 1 - y l.1

@[simp]
theorem literalLinearValue_pos {R : Type*} [CommRing R] {n : ℕ}
    (v : Fin n) (y : Fin n → R) :
    literalLinearValue (v, true) y = y v := by
  simp [literalLinearValue]

@[simp]
theorem literalLinearValue_neg {R : Type*} [CommRing R] {n : ℕ}
    (v : Fin n) (y : Fin n → R) :
    literalLinearValue (v, false) y = 1 - y v := by
  simp [literalLinearValue]

@[simp]
theorem clauseMatrix_varCol (R : Type*) [CommRing R] {n m : ℕ}
    (φ : ThreeSAT n m) (i : Fin m) (j : Fin n) :
    clauseMatrix R φ i (varCol j) =
      ∑ k : Fin 3, if (φ i k).1 = j then (if (φ i k).2 then (1 : R) else -1) else 0 := by
  simp [clauseMatrix, varCol, j.isLt]

@[simp]
theorem clauseMatrix_dummyCol1 (R : Type*) [CommRing R] {n m : ℕ}
    (φ : ThreeSAT n m) (i j : Fin m) :
    clauseMatrix R φ i (dummyCol1 j) = if i = j then 1 else 0 := by
  have hnotlt : ¬ (n + 2 * j.1 < n) := by omega
  simp only [clauseMatrix, Matrix.of_apply, val_dummyCol1, hnotlt, ↓reduceDIte]
  by_cases hij : i = j
  · subst hij
    simp
  · have hne : ¬ (n + 2 * j.1 = n + 2 * i.1 ∨ n + 2 * j.1 = n + 2 * i.1 + 1) := by
      rintro (h | h)
      · exact hij (Fin.ext (by omega))
      · omega
    simp only [hij, ↓reduceIte, hne]

@[simp]
theorem clauseMatrix_dummyCol2 (R : Type*) [CommRing R] {n m : ℕ}
    (φ : ThreeSAT n m) (i j : Fin m) :
    clauseMatrix R φ i (dummyCol2 j) = if i = j then 1 else 0 := by
  have hnotlt : ¬ (n + 2 * j.1 + 1 < n) := by omega
  simp only [clauseMatrix, Matrix.of_apply, val_dummyCol2, hnotlt, ↓reduceDIte]
  by_cases hij : i = j
  · subst hij
    simp
  · have hne : ¬ (n + 2 * j.1 + 1 = n + 2 * i.1 ∨ n + 2 * j.1 + 1 = n + 2 * i.1 + 1) := by
      rintro (h | h)
      · omega
      · exact hij (Fin.ext (by omega))
    simp only [hij, ↓reduceIte, hne]

/-- The `m × m` submatrix of `M` formed by the first dummy-variable columns `n + 2i`. -/
def dummyFirstSubmatrix {R : Type*} {n m : ℕ} (M : Matrix (Fin m) (Fin (n + 2 * m)) R) :
    Matrix (Fin m) (Fin m) R :=
  M.submatrix id dummyCol1

theorem dummyFirstSubmatrix_eq_submatrix {R : Type*} {n m : ℕ}
    (M : Matrix (Fin m) (Fin (n + 2 * m)) R) :
    dummyFirstSubmatrix M = M.submatrix id dummyCol1 := by rfl

@[simp]
theorem dummyFirstSubmatrix_apply {R : Type*} {n m : ℕ}
    (M : Matrix (Fin m) (Fin (n + 2 * m)) R) (i j : Fin m) :
    dummyFirstSubmatrix M i j = M i (dummyCol1 j) := by rfl

@[simp]
theorem dummyFirstSubmatrix_clauseMatrix (R : Type*) [CommRing R] {n m : ℕ}
    (φ : ThreeSAT n m) :
    dummyFirstSubmatrix (clauseMatrix R φ) = 1 := by
  ext i j
  simp [dummyFirstSubmatrix, Matrix.one_apply]

theorem clauseMatrix_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {n m : ℕ} (φ : ThreeSAT n m) :
    (clauseMatrix R φ).map f = clauseMatrix S φ := by
  ext i col
  simp only [Matrix.map_apply, clauseMatrix, Matrix.of_apply]
  split_ifs
  · rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> simp
  · simp
  · simp

theorem clauseRHS_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {n m : ℕ} (φ : ThreeSAT n m) (i : Fin m) :
    f (clauseRHS R φ i) = clauseRHS S φ i := by
  simp only [clauseRHS, map_sub, map_ofNat, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs <;> simp

/-- Predicate asserting that every coordinate of a vector `X` lies in `{0, 1}`. -/
def IsZeroOneVec {N : ℕ} {R : Type*} [Zero R] [One R] (X : Fin N → R) : Prop :=
  ∀ j : Fin N, X j = 0 ∨ X j = 1

theorem isZeroOneVec_iff {N : ℕ} {R : Type*} [Zero R] [One R] (X : Fin N → R) :
    IsZeroOneVec X ↔ ∀ j : Fin N, X j = 0 ∨ X j = 1 := by rfl

/-- Predicate asserting that every entry of a matrix `M` lies in `{0, 1}` (`main.tex:478`). -/
def IsZeroOneMatrix {m k : ℕ} {R : Type*} [Zero R] [One R] (M : Matrix (Fin m) (Fin k) R) : Prop :=
  ∀ i j, M i j = 0 ∨ M i j = 1

theorem isZeroOneMatrix_iff {m k : ℕ} {R : Type*} [Zero R] [One R]
    (M : Matrix (Fin m) (Fin k) R) :
    IsZeroOneMatrix M ↔ ∀ i j, M i j = 0 ∨ M i j = 1 := by rfl

/-- Convert a Boolean truth value to `0` (`false`) or `1` (`true`) in a ring `R`
(`main.tex:494-495`). -/
def boolToZeroOne (R : Type*) [Zero R] [One R] (b : Bool) : R :=
  if b then 1 else 0

/-- Convert a 0/1 ring element to a Boolean value (`1 ↦ true`, `0 ↦ false`, `main.tex:515`). -/
def zeroOneToBool {R : Type*} [Zero R] [DecidableEq R] (r : R) : Bool :=
  decide (r ≠ 0)

@[simp]
theorem boolToZeroOne_true (R : Type*) [Zero R] [One R] : boolToZeroOne R true = 1 := by rfl

@[simp]
theorem boolToZeroOne_false (R : Type*) [Zero R] [One R] : boolToZeroOne R false = 0 := by rfl

@[simp]
theorem zeroOneToBool_zero {R : Type*} [Zero R] [DecidableEq R] :
    zeroOneToBool (0 : R) = false := by
  simp [zeroOneToBool]

@[simp]
theorem zeroOneToBool_one {R : Type*} [Semiring R] [Nontrivial R] [DecidableEq R] :
    zeroOneToBool (1 : R) = true := by
  simp [zeroOneToBool]

theorem boolToZeroOne_zeroOneToBool {R : Type*} [Semiring R] [Nontrivial R] [DecidableEq R]
    {r : R} (hr : r = 0 ∨ r = 1) :
    boolToZeroOne R (zeroOneToBool r) = r := by
  rcases hr with rfl | rfl <;> simp

theorem zeroOneToBool_boolToZeroOne {R : Type*} [Semiring R] [Nontrivial R] [DecidableEq R]
    (b : Bool) :
    zeroOneToBool (boolToZeroOne R b) = b := by
  cases b <;> simp

/-- Restrict a `(n + 2m)`-vector `X` to its first `n` original-variable coordinates and convert
each entry via `1 ↦ true`, `0 ↦ false`. -/
def extractAssignment {R : Type*} [Zero R] [DecidableEq R] {n m : ℕ}
    (X : Fin (n + 2 * m) → R) : Fin n → Bool :=
  fun j ↦ zeroOneToBool (X (varCol j))

@[simp]
theorem extractAssignment_apply {R : Type*} [Zero R] [DecidableEq R] {n m : ℕ}
    (X : Fin (n + 2 * m) → R) (j : Fin n) :
    extractAssignment X j = zeroOneToBool (X (varCol j)) := by rfl

/-- Equivalence decomposing the `n + 2m` columns of `clauseMatrix` into `n` original variables and
`m` pairs of clause dummy variables. -/
def colEquiv (n m : ℕ) : Fin n ⊕ (Fin m × Fin 2) ≃ Fin (n + 2 * m) where
  toFun
    | Sum.inl j => varCol j
    | Sum.inr (i, ⟨0, _⟩) => dummyCol1 i
    | Sum.inr (i, ⟨1, _⟩) => dummyCol2 i
  invFun col :=
    if h : col.1 < n then Sum.inl ⟨col.1, h⟩
    else Sum.inr (⟨(col.1 - n) / 2, by omega⟩, ⟨(col.1 - n) % 2, by omega⟩)
  left_inv x := by
    rcases x with j | ⟨i, ⟨k, hk⟩⟩
    · simp [varCol, j.isLt]
    · interval_cases k
      · have hnot : ¬ (n + 2 * i.1 < n) := by omega
        simp only [val_dummyCol1, hnot, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq]
        exact ⟨Fin.ext (by dsimp; omega), Fin.ext (by dsimp; omega)⟩
      · have hnot : ¬ (n + 2 * i.1 + 1 < n) := by omega
        simp only [val_dummyCol2, hnot, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq]
        exact ⟨Fin.ext (by dsimp; omega), Fin.ext (by dsimp; omega)⟩
  right_inv col := by
    by_cases h : col.1 < n
    · simp [h, varCol]
    · simp only [h, ↓reduceDIte]
      have hmod : (col.1 - n) % 2 = 0 ∨ (col.1 - n) % 2 = 1 := by omega
      rcases hmod with hm | hm
      · refine Fin.ext ?_
        simp [hm, dummyCol1]
        omega
      · refine Fin.ext ?_
        simp [hm, dummyCol2]
        omega

@[simp]
theorem colEquiv_inl {n m : ℕ} (j : Fin n) : colEquiv n m (Sum.inl j) = varCol j := by rfl

@[simp]
theorem colEquiv_inr_zero {n m : ℕ} (i : Fin m) :
    colEquiv n m (Sum.inr (i, (0 : Fin 2))) = dummyCol1 i := by rfl

@[simp]
theorem colEquiv_inr_one {n m : ℕ} (i : Fin m) :
    colEquiv n m (Sum.inr (i, (1 : Fin 2))) = dummyCol2 i := by rfl

@[simp]
theorem colEquiv_symm_varCol {n m : ℕ} (j : Fin n) :
    (colEquiv n m).symm (varCol j) = Sum.inl j := by
  rw [← colEquiv_inl, Equiv.symm_apply_apply]

@[simp]
theorem colEquiv_symm_dummyCol1 {n m : ℕ} (i : Fin m) :
    (colEquiv n m).symm (dummyCol1 i) = Sum.inr (i, (0 : Fin 2)) := by
  rw [← colEquiv_inr_zero, Equiv.symm_apply_apply]

@[simp]
theorem colEquiv_symm_dummyCol2 {n m : ℕ} (i : Fin m) :
    (colEquiv n m).symm (dummyCol2 i) = Sum.inr (i, (1 : Fin 2)) := by
  rw [← colEquiv_inr_one, Equiv.symm_apply_apply]

/-- Canonical decomposition of a sum over `Fin (n + 2 * m)` into original variables, first dummies,
and second dummies. -/
theorem sum_fin_add_two_mul {M : Type*} [AddCommMonoid M] {n m : ℕ}
    (f : Fin (n + 2 * m) → M) :
    ∑ col : Fin (n + 2 * m), f col =
      (∑ j : Fin n, f (varCol j)) +
        (∑ i : Fin m, (f (dummyCol1 i) + f (dummyCol2 i))) := by
  rw [← Equiv.sum_comp (colEquiv n m)]
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_univ_two]
  rfl

/-- Exact algebraic equivalence between row `i` of `A *ᵥ X = B` and Equation (1)
(`main.tex:469`): `y'_{i1} + y'_{i2} + y'_{i3} + y_{d1} + y_{d2} = 3`. -/
theorem clauseMatrix_mulVec_apply {R : Type*} [CommRing R] {n m : ℕ}
    (φ : ThreeSAT n m) (X : Fin (n + 2 * m) → R) (i : Fin m) :
    (clauseMatrix R φ *ᵥ X) i - clauseRHS R φ i =
      (∑ k : Fin 3, literalLinearValue (φ i k) (fun j ↦ X (varCol j))) +
        X (dummyCol1 i) + X (dummyCol2 i) - 3 := by
  change (∑ col : Fin (n + 2 * m), clauseMatrix R φ i col * X col) - clauseRHS R φ i = _
  rw [sum_fin_add_two_mul]
  have hdum :
      (∑ j : Fin m,
          (clauseMatrix R φ i (dummyCol1 j) * X (dummyCol1 j) +
            clauseMatrix R φ i (dummyCol2 j) * X (dummyCol2 j))) =
        X (dummyCol1 i) + X (dummyCol2 i) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      have hij : i ≠ j := hji.symm
      simp [hij]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hvars :
      (∑ j : Fin n, clauseMatrix R φ i (varCol j) * X (varCol j)) =
        ∑ k : Fin 3, (if (φ i k).2 then (1 : R) else -1) * X (varCol (φ i k).1) := by
    simp only [clauseMatrix_varCol, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single (φ i k).1]
    · simp
    · intro j _ hj
      simp [hj.symm]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  rw [hdum, hvars]
  simp only [clauseRHS, literalLinearValue]
  have hlit :
      (∑ k : Fin 3, if (φ i k).2 then X (varCol (φ i k).1) else 1 - X (varCol (φ i k).1)) =
        (∑ k : Fin 3, (if (φ i k).2 then (1 : R) else -1) * X (varCol (φ i k).1)) +
          ∑ k : Fin 3, if (φ i k).2 then (0 : R) else 1 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    cases (φ i k).2
    · simp; ring
    · simp
  rw [hlit]
  ring

theorem clauseMatrix_mulVec_eq_rhs_iff {R : Type*} [CommRing R] {n m : ℕ}
    (φ : ThreeSAT n m) (X : Fin (n + 2 * m) → R) (i : Fin m) :
    (clauseMatrix R φ *ᵥ X) i = clauseRHS R φ i ↔
      (∑ k : Fin 3, literalLinearValue (φ i k) (fun j ↦ X (varCol j))) +
        X (dummyCol1 i) + X (dummyCol2 i) = 3 := by
  rw [← sub_eq_zero, clauseMatrix_mulVec_apply, sub_eq_zero]

theorem literalLinearValue_boolToZeroOne {R : Type*} [CommRing R] {n : ℕ}
    (l : Literal (Fin n)) (σ : Fin n → Bool) :
    literalLinearValue l (fun j ↦ boolToZeroOne R (σ j)) =
      boolToZeroOne R (Literal.eval σ l) := by
  rcases l with ⟨v, b⟩
  cases h : σ v <;> cases b <;> simp [literalLinearValue, boolToZeroOne, Literal.eval_mk, h]

theorem sum_literalLinearValue_boolToZeroOne {R : Type*} [CommRing R] {n : ℕ}
    (c : ThreeClause n) (σ : Fin n → Bool) :
    (∑ k : Fin 3, literalLinearValue (c k) (fun j ↦ boolToZeroOne R (σ j))) =
      (c.satLiteralCount σ : R) := by
  simp only [literalLinearValue_boolToZeroOne, ThreeClause.satLiteralCount]
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  cases Literal.eval σ (c k) <;> simp [boolToZeroOne]

end Papers.arxiv_2505_16137

end
