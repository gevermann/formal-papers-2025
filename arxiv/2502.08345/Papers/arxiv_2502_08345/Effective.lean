module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jos C. M. Baeten, Bas Luttik, "The Queue
   Automaton Revisited", arXiv:2502.08345, https://arxiv.org/abs/2502.08345. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Computability.Primrec.List
public import Papers.arxiv_2502_08345.MultiStack

import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sum
import Mathlib.Computability.TuringMachine.ToPartrec
import Mathlib.Data.Finset.Option
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Num.Lemmas
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Range

/-!
# Executability of Effective Process Graphs

This module proves that every effective (computably enumerable) process graph over a finite
non-empty action alphabet is executable (branching bisimilar to a reactive Turing machine),
including potentially infinitely branching graphs. It compiles primitive recursive transition and
termination enumerators via Mathlib's `Turing.ToPartrec.Code.exists_code` and
`Turing.PartrecToTM2.tr` into a 6-stack reactive machine and applies
`ReactiveMultiStack.isExecutable`. This provides the executability engine for Theorem 4 (Part 1)
and Corollary 2 of Baeten and Luttik, *The Queue Automaton Revisited* (`arXiv:2502.08345`).

## Main definitions

- `EffectiveProcessGraph`: a process graph on state space `ℕ` whose termination predicate and
  transition relation are enumerated by primitive recursive functions `checkKind` and `checkNext`.
- `EffectiveProcessGraph.toProcessGraph`: underlying `ProcessGraph`.

## Main results

- `EffectiveProcessGraph.isExecutable`: every effective process graph is executable.
-/

public section

namespace Papers.arxiv_2502_08345

universe v

/-- An effective (computably enumerable) process graph on state space `ℕ` over a finite non-empty
action alphabet `A`: termination and transitions are witnessed by primitive recursive functions
`checkKind` (`1` = termination, `2` = `τ`, `actEquiv a + 3` = `a`) and `checkNext`. -/
structure EffectiveProcessGraph (A : Type v) where
  /-- Action alphabet `A` is finite. -/
  actFinite : Finite A
  /-- Action alphabet `A` is non-empty. -/
  actNonempty : Nonempty A
  /-- Cardinality of `A`. -/
  actCard : ℕ
  /-- Enumeration `A ≃ Fin actCard`. -/
  actEquiv : A ≃ Fin actCard
  /-- Transition relation on `ℕ`. -/
  Tr : ℕ → ActTau A → ℕ → Prop
  /-- Termination predicate on `ℕ`. -/
  Term : ℕ → Prop
  /-- Initial state in `ℕ`. -/
  init : ℕ
  /-- Primitive recursive kind oracle (`1` = term, `2` = `τ`, `actEquiv a + 3` = `a`). -/
  checkKind : ℕ → ℕ → ℕ
  /-- Primitive recursive target-state oracle. -/
  checkNext : ℕ → ℕ → ℕ
  /-- `checkKind` is primitive recursive. -/
  checkKind_primrec : Primrec₂ checkKind
  /-- `checkNext` is primitive recursive. -/
  checkNext_primrec : Primrec₂ checkNext
  /-- Soundness and completeness of `checkKind` for termination. -/
  term_iff : ∀ s : ℕ, Term s ↔ ∃ n : ℕ, checkKind s n = 1
  /-- Soundness and completeness for `τ`-transitions. -/
  tr_tau_iff : ∀ s t : ℕ, Tr s .tau t ↔ ∃ n : ℕ, checkKind s n = 2 ∧ checkNext s n = t
  /-- Soundness and completeness for visible `a`-transitions. -/
  tr_act_iff : ∀ (s : ℕ) (a : A) (t : ℕ),
    Tr s (.act a) t ↔ ∃ n : ℕ, checkKind s n = (actEquiv a).val + 3 ∧ checkNext s n = t

namespace EffectiveProcessGraph

/-- Underlying process graph of an `EffectiveProcessGraph`. -/
@[expose]
def toProcessGraph {A : Type v} (E : EffectiveProcessGraph A) : ProcessGraph.{0, v} A where
  State := ℕ
  lts := { Tr := E.Tr, Term := E.Term }
  init := E.init

/-! ## Binary stack helpers (`Turing.PartrecToTM2`) -/

open Turing.PartrecToTM2

private def mk6 (s0 s1 s2 s3 s4 s5 : List Γ') : Fin 6 → List Γ'
  | ⟨0, _⟩ => s0
  | ⟨1, _⟩ => s1
  | ⟨2, _⟩ => s2
  | ⟨3, _⟩ => s3
  | ⟨4, _⟩ => s4
  | ⟨5, _⟩ => s5

private def kToFin : K' → Fin 6
  | .main => 0
  | .rev => 1
  | .aux => 2
  | .stack => 3

private def extend6 (S : K' → List Γ') (s4 s5 : List Γ') : Fin 6 → List Γ' :=
  mk6 (S .main) (S .rev) (S .aux) (S .stack) s4 s5

private theorem extend6_kToFin (S : K' → List Γ') (s4 s5 : List Γ') (k : K') :
    extend6 S s4 s5 (kToFin k) = S k := by
  cases k <;> rfl

private theorem fin6_ext {α : Type*} {f g : Fin 6 → α}
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2)
    (h3 : f 3 = g 3) (h4 : f 4 = g 4) (h5 : f 5 = g 5) : f = g := by
  funext ⟨i, hi⟩
  match i, hi with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3
  | 4, _ => exact h4
  | 5, _ => exact h5

private theorem update_extend6_kToFin (S : K' → List Γ') (s4 s5 : List Γ') (k : K')
    (l : List Γ') :
    Function.update (extend6 S s4 s5) (kToFin k) l = extend6 (Function.update S k l) s4 s5 := by
  cases k <;> exact fin6_ext rfl rfl rfl rfl rfl rfl

private theorem update_mk6_0 (s0 s1 s2 s3 s4 s5 l : List Γ') :
    Function.update (mk6 s0 s1 s2 s3 s4 s5) 0 l = mk6 l s1 s2 s3 s4 s5 :=
  fin6_ext rfl rfl rfl rfl rfl rfl

private theorem update_mk6_1 (s0 s1 s2 s3 s4 s5 l : List Γ') :
    Function.update (mk6 s0 s1 s2 s3 s4 s5) 1 l = mk6 s0 l s2 s3 s4 s5 :=
  fin6_ext rfl rfl rfl rfl rfl rfl

private theorem update_mk6_2 (s0 s1 s2 s3 s4 s5 l : List Γ') :
    Function.update (mk6 s0 s1 s2 s3 s4 s5) 2 l = mk6 s0 s1 l s3 s4 s5 :=
  fin6_ext rfl rfl rfl rfl rfl rfl

private theorem update_mk6_4 (s0 s1 s2 s3 s4 s5 l : List Γ') :
    Function.update (mk6 s0 s1 s2 s3 s4 s5) 4 l = mk6 s0 s1 s2 s3 l s5 :=
  fin6_ext rfl rfl rfl rfl rfl rfl

private theorem update_mk6_5 (s0 s1 s2 s3 s4 s5 l : List Γ') :
    Function.update (mk6 s0 s1 s2 s3 s4 s5) 5 l = mk6 s0 s1 s2 s3 s4 l :=
  fin6_ext rfl rfl rfl rfl rfl rfl

private theorem trPosNum_bits (p : PosNum) : ∀ g ∈ trPosNum p, g = .bit0 ∨ g = .bit1 := by
  induction p with
  | one =>
    intro g hg
    simp only [trPosNum, List.mem_singleton] at hg
    exact Or.inr hg
  | bit0 p ih =>
    intro g hg
    simp only [trPosNum, List.mem_cons] at hg
    rcases hg with rfl | hg
    · exact Or.inl rfl
    · exact ih g hg
  | bit1 p ih =>
    intro g hg
    simp only [trPosNum, List.mem_cons] at hg
    rcases hg with rfl | hg
    · exact Or.inr rfl
    · exact ih g hg

private theorem trNat_bits (n : ℕ) : ∀ g ∈ trNat n, g = .bit0 ∨ g = .bit1 := by
  unfold trNat
  cases h : (n : Num) with
  | zero => intro g hg; simp [trNum] at hg
  | pos p => exact trPosNum_bits p

private theorem trNat_of_num (x : Num) : trNat (x : ℕ) = trNum x := by
  unfold trNat
  rw [← Num.ofNat'_eq, Num.of_to_nat']

private theorem exists_trNat_cons_bit1 (n : ℕ) : ∃ m : ℕ, .bit1 :: trNat n = trNat m := by
  unfold trNat
  cases h : (n : Num) with
  | zero => exact ⟨1, rfl⟩
  | pos p =>
    refine ⟨((Num.pos (PosNum.bit1 p) : Num) : ℕ), ?_⟩
    rw [← Num.ofNat'_eq, Num.of_to_nat']; rfl

private theorem exists_trNat_cons_bit0 {n : ℕ} (hne : trNat n ≠ []) :
    ∃ m : ℕ, .bit0 :: trNat n = trNat m := by
  unfold trNat at hne ⊢
  cases h : (n : Num) with
  | zero => rw [h] at hne; exact False.elim (hne rfl)
  | pos p =>
    refine ⟨((Num.pos (PosNum.bit0 p) : Num) : ℕ), ?_⟩
    rw [← Num.ofNat'_eq, Num.of_to_nat']; rfl

private theorem exists_trNat_of_cons {n : ℕ} {b : Γ'} {r : List Γ'} (h : trNat n = b :: r) :
    (b = .bit0 ∨ b = .bit1) ∧ ∃ m : ℕ, r = trNat m := by
  unfold trNat at h
  cases hn : (n : Num) with
  | zero => rw [hn] at h; cases h
  | pos p =>
    rw [hn] at h
    cases p with
    | one =>
      simp only [trNum, trPosNum, List.cons.injEq] at h
      exact ⟨Or.inr h.1.symm, 0, by rw [← h.2, trNat_zero]⟩
    | bit0 p' =>
      simp only [trNum, trPosNum, List.cons.injEq] at h
      exact ⟨Or.inl h.1.symm, ((Num.pos p' : Num) : ℕ), by rw [← h.2, trNat_of_num]; rfl⟩
    | bit1 p' =>
      simp only [trNum, trPosNum, List.cons.injEq] at h
      exact ⟨Or.inr h.1.symm, ((Num.pos p' : Num) : ℕ), by rw [← h.2, trNat_of_num]; rfl⟩

/-- MSB-first clamped Horner evaluation of a bit list. -/
private def decodeBitsM (M : ℕ) : List Γ' → ℕ → ℕ
  | [], acc => acc
  | .bit0 :: rest, acc => decodeBitsM M rest (min (2 * acc) M)
  | .bit1 :: rest, acc => decodeBitsM M rest (min (2 * acc + 1) M)
  | _ :: rest, acc => decodeBitsM M rest acc

private theorem decodeBitsM_append (M : ℕ) (l₁ l₂ : List Γ') (acc : ℕ) :
    decodeBitsM M (l₁ ++ l₂) acc = decodeBitsM M l₂ (decodeBitsM M l₁ acc) := by
  induction l₁ generalizing acc with
  | nil => rfl
  | cons g gs ih => cases g <;> simp [decodeBitsM, ih]

private theorem decodeBitsM_trPosNum_reverse (M : ℕ) (p : PosNum) :
    decodeBitsM M (trPosNum p).reverse 0 = min (p : ℕ) M := by
  induction p with
  | one =>
    change min 1 M = min 1 M
    rfl
  | bit0 p ih =>
    simp only [trPosNum, List.reverse_cons, decodeBitsM_append, ih, decodeBitsM]
    have hp : ((PosNum.bit0 p : PosNum) : ℕ) = 2 * (p : ℕ) := by
      rw [PosNum.cast_bit0]; omega
    rw [hp]; omega
  | bit1 p ih =>
    simp only [trPosNum, List.reverse_cons, decodeBitsM_append, ih, decodeBitsM]
    have hp : ((PosNum.bit1 p : PosNum) : ℕ) = 2 * (p : ℕ) + 1 := by
      rw [PosNum.cast_bit1]; omega
    rw [hp]; omega

private theorem decodeBitsM_trNat_reverse (M n : ℕ) :
    decodeBitsM M (trNat n).reverse 0 = min n M := by
  unfold trNat
  cases h : (n : Num) with
  | zero =>
    have hn : n = 0 := by
      have := congrArg (fun x : Num ↦ (x : ℕ)) h
      simpa using this
    subst hn; simp [trNum, decodeBitsM]
  | pos p =>
    have hn : n = (p : ℕ) := by
      have := congrArg (fun x : Num ↦ (x : ℕ)) h
      simpa using this
    rw [hn]; exact decodeBitsM_trPosNum_reverse M p

/-! ## Deterministic-chain helper for reactive multi-stack machines -/

/-- Zero or more `.tau` steps whose source states all lie in a deterministic subset `isDet`. -/
private inductive DetSteps {α : Type*} {A : Type v} (Tr : α → ActTau A → α → Prop)
    (isDet : α → Prop) : α → α → Prop
  | refl (x : α) : DetSteps Tr isDet x x
  | step {x y z : α} : isDet x → Tr x .tau y → DetSteps Tr isDet y z → DetSteps Tr isDet x z

private theorem DetSteps.trans {α : Type*} {A : Type v} {Tr : α → ActTau A → α → Prop}
    {isDet : α → Prop} {x y z : α} (h₁ : DetSteps Tr isDet x y) (h₂ : DetSteps Tr isDet y z) :
    DetSteps Tr isDet x z := by
  induction h₁ with
  | refl => exact h₂
  | step hd ht _ ih => exact .step hd ht (ih h₂)

private theorem DetSteps.single {α : Type*} {A : Type v} {Tr : α → ActTau A → α → Prop}
    {isDet : α → Prop} {x y : α} (hd : isDet x) (ht : Tr x .tau y) : DetSteps Tr isDet x y :=
  .step hd ht (.refl y)

private theorem DetSteps.toTauSteps {α : Type*} {A : Type v} {L : TermLTS α A}
    {isDet : α → Prop} {x y : α} (h : DetSteps L.Tr isDet x y) : L.TauSteps x y := by
  induction h with
  | refl => exact .refl _ _
  | step _ ht _ ih => exact ih.head _ ht

private theorem DetSteps.step_inv {α : Type*} {A : Type v} {Tr : α → ActTau A → α → Prop}
    {isDet : α → Prop}
    (hdet : ∀ x a₁ y₁ a₂ y₂, isDet x → Tr x a₁ y₁ → Tr x a₂ y₂ → a₁ = .tau ∧ y₁ = y₂)
    {x y z : α} {a : ActTau A}
    (hx : isDet x) (hz : ¬ isDet z) (hds : DetSteps Tr isDet x z) (ht : Tr x a y) :
    a = .tau ∧ DetSteps Tr isDet y z := by
  cases hds with
  | refl => exact False.elim (hz hx)
  | step _ ht1 hrest =>
    obtain ⟨ha, hy⟩ := hdet x a y .tau _ hx ht ht1
    exact ⟨ha, hy ▸ hrest⟩

/-! ## 6-stack machine simulating `EffectiveProcessGraph` -/

/-- Control state space of the 6-stack machine simulating an `EffectiveProcessGraph`. -/
private inductive EffState (initLen KMax : ℕ) (Stmts : Finset (Option Stmt')) : Type where
  | initPush (i : Fin (initLen + 1)) : EffState initLen KMax Stmts
  | hub : EffState initLen KMax Stmts
  | hubPush0 (b : Γ') : EffState initLen KMax Stmts
  | hubPush0Done : EffState initLen KMax Stmts
  | prepCntMove : EffState initLen KMax Stmts
  | prepCntMovePush (g : Γ') : EffState initLen KMax Stmts
  | prepCntCopy : EffState initLen KMax Stmts
  | prepCntCopy1 (g : Γ') : EffState initLen KMax Stmts
  | prepCntCopy2 (g : Γ') : EffState initLen KMax Stmts
  | prepMidCons : EffState initLen KMax Stmts
  | prepStateMove : EffState initLen KMax Stmts
  | prepStateMovePush (g : Γ') : EffState initLen KMax Stmts
  | prepStateCopy : EffState initLen KMax Stmts
  | prepStateCopy1 (g : Γ') : EffState initLen KMax Stmts
  | prepStateCopy2 (g : Γ') : EffState initLen KMax Stmts
  | tm2 (st : { o : Option Stmt' // o ∈ Stmts }) (v : Option Γ') : EffState initLen KMax Stmts
  | tm2Peek (k : K') (g : Γ') (st : { o : Option Stmt' // o ∈ Stmts }) (v : Option Γ') :
      EffState initLen KMax Stmts
  | popKindToRev : EffState initLen KMax Stmts
  | popKindPush (g : Γ') : EffState initLen KMax Stmts
  | decodeKind (acc : Fin (KMax + 1)) : EffState initLen KMax Stmts
  | ready (acc : Fin (KMax + 1)) : EffState initLen KMax Stmts
  | abortClear : EffState initLen KMax Stmts
  | commitClearState : EffState initLen KMax Stmts
  | commitClearCnt : EffState initLen KMax Stmts
  | commitMoveRev : EffState initLen KMax Stmts
  | commitMoveRevPush (g : Γ') : EffState initLen KMax Stmts
  | commitMoveState : EffState initLen KMax Stmts
  | commitMoveStatePush (g : Γ') : EffState initLen KMax Stmts

private instance instFiniteEffState {initLen KMax : ℕ} {Stmts : Finset (Option Stmt')} :
    Finite (EffState initLen KMax Stmts) := by
  let _ : Fintype K' :=
    Fintype.ofEquiv (Fin 4)
      { toFun := fun
          | ⟨0, _⟩ => .main | ⟨1, _⟩ => .rev | ⟨2, _⟩ => .aux | ⟨3, _⟩ => .stack
        invFun := fun
          | .main => 0 | .rev => 1 | .aux => 2 | .stack => 3
        left_inv := fun ⟨i, hi⟩ ↦ match i, hi with
          | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl
        right_inv := fun k ↦ by cases k <;> rfl }
  let S := { o : Option Stmt' // o ∈ Stmts }
  let A1 := Fin (initLen + 1) ⊕ Fin 14 ⊕ (Fin 10 × Γ')
  let A2 := (S × Option Γ') ⊕ (K' × Γ' × S × Option Γ') ⊕ (Bool × Fin (KMax + 1))
  let f : A1 ⊕ A2 → EffState initLen KMax Stmts := fun
    | .inl (.inl i) => .initPush i
    | .inl (.inr (.inl ⟨0, _⟩)) => .hub
    | .inl (.inr (.inl ⟨1, _⟩)) => .hubPush0Done
    | .inl (.inr (.inl ⟨2, _⟩)) => .prepCntMove
    | .inl (.inr (.inl ⟨3, _⟩)) => .prepCntCopy
    | .inl (.inr (.inl ⟨4, _⟩)) => .prepStateMove
    | .inl (.inr (.inl ⟨5, _⟩)) => .prepStateCopy
    | .inl (.inr (.inl ⟨6, _⟩)) => .popKindToRev
    | .inl (.inr (.inl ⟨7, _⟩)) => .abortClear
    | .inl (.inr (.inl ⟨8, _⟩)) => .commitClearState
    | .inl (.inr (.inl ⟨9, _⟩)) => .commitClearCnt
    | .inl (.inr (.inl ⟨10, _⟩)) => .commitMoveRev
    | .inl (.inr (.inl ⟨11, _⟩)) => .commitMoveState
    | .inl (.inr (.inl ⟨12, _⟩)) => .prepMidCons
    | .inl (.inr (.inl ⟨13, _⟩)) => .hub
    | .inl (.inr (.inr ⟨⟨0, _⟩, g⟩)) => .hubPush0 g
    | .inl (.inr (.inr ⟨⟨1, _⟩, g⟩)) => .prepCntMovePush g
    | .inl (.inr (.inr ⟨⟨2, _⟩, g⟩)) => .prepCntCopy1 g
    | .inl (.inr (.inr ⟨⟨3, _⟩, g⟩)) => .prepCntCopy2 g
    | .inl (.inr (.inr ⟨⟨4, _⟩, g⟩)) => .prepStateMovePush g
    | .inl (.inr (.inr ⟨⟨5, _⟩, g⟩)) => .prepStateCopy1 g
    | .inl (.inr (.inr ⟨⟨6, _⟩, g⟩)) => .prepStateCopy2 g
    | .inl (.inr (.inr ⟨⟨7, _⟩, g⟩)) => .popKindPush g
    | .inl (.inr (.inr ⟨⟨8, _⟩, g⟩)) => .commitMoveRevPush g
    | .inl (.inr (.inr ⟨⟨9, _⟩, g⟩)) => .commitMoveStatePush g
    | .inr (.inl ⟨st, v⟩) => .tm2 st v
    | .inr (.inr (.inl ⟨k, g, st, v⟩)) => .tm2Peek k g st v
    | .inr (.inr (.inr ⟨false, acc⟩)) => .decodeKind acc
    | .inr (.inr (.inr ⟨true, acc⟩)) => .ready acc
  exact Finite.of_surjective f fun
    | .initPush i => ⟨.inl (.inl i), rfl⟩
    | .hub => ⟨.inl (.inr (.inl 0)), rfl⟩
    | .hubPush0Done => ⟨.inl (.inr (.inl 1)), rfl⟩
    | .prepCntMove => ⟨.inl (.inr (.inl 2)), rfl⟩
    | .prepCntCopy => ⟨.inl (.inr (.inl 3)), rfl⟩
    | .prepMidCons => ⟨.inl (.inr (.inl 12)), rfl⟩
    | .prepStateMove => ⟨.inl (.inr (.inl 4)), rfl⟩
    | .prepStateCopy => ⟨.inl (.inr (.inl 5)), rfl⟩
    | .popKindToRev => ⟨.inl (.inr (.inl 6)), rfl⟩
    | .abortClear => ⟨.inl (.inr (.inl 7)), rfl⟩
    | .commitClearState => ⟨.inl (.inr (.inl 8)), rfl⟩
    | .commitClearCnt => ⟨.inl (.inr (.inl 9)), rfl⟩
    | .commitMoveRev => ⟨.inl (.inr (.inl 10)), rfl⟩
    | .commitMoveState => ⟨.inl (.inr (.inl 11)), rfl⟩
    | .hubPush0 g => ⟨.inl (.inr (.inr ⟨0, g⟩)), rfl⟩
    | .prepCntMovePush g => ⟨.inl (.inr (.inr ⟨1, g⟩)), rfl⟩
    | .prepCntCopy1 g => ⟨.inl (.inr (.inr ⟨2, g⟩)), rfl⟩
    | .prepCntCopy2 g => ⟨.inl (.inr (.inr ⟨3, g⟩)), rfl⟩
    | .prepStateMovePush g => ⟨.inl (.inr (.inr ⟨4, g⟩)), rfl⟩
    | .prepStateCopy1 g => ⟨.inl (.inr (.inr ⟨5, g⟩)), rfl⟩
    | .prepStateCopy2 g => ⟨.inl (.inr (.inr ⟨6, g⟩)), rfl⟩
    | .popKindPush g => ⟨.inl (.inr (.inr ⟨7, g⟩)), rfl⟩
    | .commitMoveRevPush g => ⟨.inl (.inr (.inr ⟨8, g⟩)), rfl⟩
    | .commitMoveStatePush g => ⟨.inl (.inr (.inr ⟨9, g⟩)), rfl⟩
    | .tm2 st v => ⟨.inr (.inl ⟨st, v⟩), rfl⟩
    | .tm2Peek k g st v => ⟨.inr (.inr (.inl ⟨k, g, st, v⟩)), rfl⟩
    | .decodeKind acc => ⟨.inr (.inr (.inr ⟨false, acc⟩)), rfl⟩
    | .ready acc => ⟨.inr (.inr (.inr ⟨true, acc⟩)), rfl⟩

/-- Every effective process graph over a finite non-empty action alphabet is executable. -/
theorem isExecutable {A : Type v} (E : EffectiveProcessGraph A) :
    IsExecutable E.toProcessGraph := by
  classical
  have := E.actFinite
  have := E.actNonempty
  -- Step 1: Compile `checkKind` and `checkNext` to a single `Turing.ToPartrec.Code`.
  have hKindP : @Nat.Partrec' 2 (fun v ↦ (E.checkKind v.head v.tail.head : Part ℕ)) :=
    Nat.Partrec'.part_iff₂.mpr E.checkKind_primrec.to_comp.partrec₂
  have hNextP : @Nat.Partrec' 2 (fun v ↦ (E.checkNext v.head v.tail.head : Part ℕ)) :=
    Nat.Partrec'.part_iff₂.mpr E.checkNext_primrec.to_comp.partrec₂
  obtain ⟨cKind, hcKind⟩ := Turing.ToPartrec.Code.exists_code hKindP
  obtain ⟨cNext, hcNext⟩ := Turing.ToPartrec.Code.exists_code hNextP
  let cPair : Turing.ToPartrec.Code := .cons cKind cNext
  have hcPair : ∀ s n : ℕ, cPair.eval [s, n] = Part.some [E.checkKind s n, E.checkNext s n] := by
    intro s n
    let v : List.Vector ℕ 2 := ⟨[s, n], rfl⟩
    have hk := hcKind v
    have hn := hcNext v
    simp only [v, List.Vector.head, List.Vector.tail,
      Part.map_eq_map, Part.coe_some, Part.map_some] at hk hn
    simp only [cPair, Turing.ToPartrec.Code.eval, hk, hn, Part.bind_eq_bind, Part.pure_eq_some,
      Part.bind_some]
    rfl
  -- Step 2: Set up finite `TM2` statement universe for `cPair`.
  let Supp : Finset Λ' := codeSupp cPair .halt
  let Stmts : Finset (Option Stmt') := Turing.TM2.stmts tr Supp
  have hSupp : @Turing.TM2.Supports _ _ _ _ ⟨trNormal cPair .halt⟩ tr Supp :=
    tr_supports cPair .halt
  have hInitMem : some (tr (trNormal cPair .halt)) ∈ Stmts :=
    Finset.some_mem_insertNone.mpr
      (Finset.mem_biUnion.mpr ⟨trNormal cPair .halt, hSupp.1, Turing.TM2.stmts₁_self⟩)
  have hNoneMem : (none : Option Stmt') ∈ Stmts :=
    Finset.mem_insertNone.mpr fun _ h ↦ by cases h
  let initBits : List Γ' := (trNat E.init).reverse
  let initLen : ℕ := initBits.length
  let KMax : ℕ := E.actCard + 3
  let St := EffState initLen KMax Stmts
  let isDet : St → Prop := fun
    | .hub => False
    | .ready _ => False
    | _ => True
  -- Membership helpers for sub-statements of `Stmts`.
  have hSub_push : ∀ {k f q}, some (Turing.TM2.Stmt.push k f q) ∈ Stmts → some q ∈ Stmts :=
    fun h ↦ Turing.TM2.stmts_trans (by simp [Turing.TM2.stmts₁, Turing.TM2.stmts₁_self]) h
  have hSub_pop : ∀ {k f q}, some (Turing.TM2.Stmt.pop k f q) ∈ Stmts → some q ∈ Stmts :=
    fun h ↦ Turing.TM2.stmts_trans (by simp [Turing.TM2.stmts₁, Turing.TM2.stmts₁_self]) h
  have hSub_peek : ∀ {k f q}, some (Turing.TM2.Stmt.peek k f q) ∈ Stmts → some q ∈ Stmts :=
    fun h ↦ Turing.TM2.stmts_trans (by simp [Turing.TM2.stmts₁, Turing.TM2.stmts₁_self]) h
  have hSub_load : ∀ {f q}, some (Turing.TM2.Stmt.load f q) ∈ Stmts → some q ∈ Stmts :=
    fun h ↦ Turing.TM2.stmts_trans (by simp [Turing.TM2.stmts₁, Turing.TM2.stmts₁_self]) h
  have hSub_br1 : ∀ {p q₁ q₂}, some (Turing.TM2.Stmt.branch p q₁ q₂) ∈ Stmts → some q₁ ∈ Stmts :=
    fun h ↦ Turing.TM2.stmts_trans (by simp [Turing.TM2.stmts₁, Turing.TM2.stmts₁_self]) h
  have hSub_br2 : ∀ {p q₁ q₂}, some (Turing.TM2.Stmt.branch p q₁ q₂) ∈ Stmts → some q₂ ∈ Stmts :=
    fun h ↦ Turing.TM2.stmts_trans (by simp [Turing.TM2.stmts₁, Turing.TM2.stmts₁_self]) h
  have hSub_goto : ∀ {f} (v : Option Γ'),
      some (Turing.TM2.Stmt.goto f) ∈ Stmts → some (tr (f v)) ∈ Stmts := by
    intro f v h
    have hf : f v ∈ Supp :=
      @Turing.TM2.stmts_supportsStmt _ _ _ _ ⟨trNormal cPair .halt⟩ _ _ _ hSupp h v
    exact Finset.some_mem_insertNone.mpr
      (Finset.mem_biUnion.mpr ⟨f v, hf, Turing.TM2.stmts₁_self⟩)
  -- Step 3: Define transitions of the 6-stack machine `M`.
  let TransRel : MultiStackTransition St A 6 Γ' → Prop := fun u ↦
    match u.src with
    | .initPush i =>
      if h : i.val < initLen then
        u.act = .tau ∧ u.op = .push 4 (initBits[i.val]'h) ∧ u.dst = .initPush ⟨i.val + 1, by omega⟩
      else
        u.act = .tau ∧ u.op = .nop ∧ u.dst = .hub
    | .hub =>
      u.act = .tau ∧
      ((u.op = .push 5 .bit1 ∧ u.dst = .hub) ∨
       (u.op = .pop 5 .bit0 ∧ u.dst = .hub) ∨
       (u.op = .pop 5 .bit1 ∧ u.dst = .hub) ∨
       (u.op = .pop 5 .bit0 ∧ u.dst = .hubPush0 .bit0) ∨
       (u.op = .pop 5 .bit1 ∧ u.dst = .hubPush0 .bit1) ∨
       (u.op = .push 0 .cons ∧ u.dst = .prepCntMove))
    | .hubPush0 b => u.act = .tau ∧ u.op = .push 5 b ∧ u.dst = .hubPush0Done
    | .hubPush0Done => u.act = .tau ∧ u.op = .push 5 .bit0 ∧ u.dst = .hub
    | .prepCntMove =>
      u.act = .tau ∧
      ((∃ g, u.op = .pop 5 g ∧ u.dst = .prepCntMovePush g) ∨
       (u.op = .testEmpty 5 ∧ u.dst = .prepCntCopy))
    | .prepCntMovePush g => u.act = .tau ∧ u.op = .push 2 g ∧ u.dst = .prepCntMove
    | .prepCntCopy =>
      u.act = .tau ∧
      ((∃ g, u.op = .pop 2 g ∧ u.dst = .prepCntCopy1 g) ∨
       (u.op = .testEmpty 2 ∧ u.dst = .prepMidCons))
    | .prepCntCopy1 g => u.act = .tau ∧ u.op = .push 5 g ∧ u.dst = .prepCntCopy2 g
    | .prepCntCopy2 g => u.act = .tau ∧ u.op = .push 0 g ∧ u.dst = .prepCntCopy
    | .prepMidCons => u.act = .tau ∧ u.op = .push 0 .cons ∧ u.dst = .prepStateMove
    | .prepStateMove =>
      u.act = .tau ∧
      ((∃ g, u.op = .pop 4 g ∧ u.dst = .prepStateMovePush g) ∨
       (u.op = .testEmpty 4 ∧ u.dst = .prepStateCopy))
    | .prepStateMovePush g => u.act = .tau ∧ u.op = .push 2 g ∧ u.dst = .prepStateMove
    | .prepStateCopy =>
      u.act = .tau ∧
      ((∃ g, u.op = .pop 2 g ∧ u.dst = .prepStateCopy1 g) ∨
       (u.op = .testEmpty 2 ∧ u.dst = .tm2 ⟨some (tr (trNormal cPair .halt)), hInitMem⟩ none))
    | .prepStateCopy1 g => u.act = .tau ∧ u.op = .push 4 g ∧ u.dst = .prepStateCopy2 g
    | .prepStateCopy2 g => u.act = .tau ∧ u.op = .push 0 g ∧ u.dst = .prepStateCopy
    | .tm2 ⟨o, ho⟩ v =>
      u.act = .tau ∧
      match o, ho with
      | none, _ => u.op = .nop ∧ u.dst = .popKindToRev
      | some (.push k f q), hq =>
        u.op = .push (kToFin k) (f v) ∧ u.dst = .tm2 ⟨some q, hSub_push hq⟩ v
      | some (.pop k f q), hq =>
        (u.op = .testEmpty (kToFin k) ∧ u.dst = .tm2 ⟨some q, hSub_pop hq⟩ (f v none)) ∨
        (∃ g, u.op = .pop (kToFin k) g ∧ u.dst = .tm2 ⟨some q, hSub_pop hq⟩ (f v (some g)))
      | some (.peek k f q), hq =>
        (u.op = .testEmpty (kToFin k) ∧ u.dst = .tm2 ⟨some q, hSub_peek hq⟩ (f v none)) ∨
        (∃ g, u.op = .pop (kToFin k) g ∧
          u.dst = .tm2Peek k g ⟨some q, hSub_peek hq⟩ (f v (some g)))
      | some (.load f q), hq =>
        u.op = .nop ∧ u.dst = .tm2 ⟨some q, hSub_load hq⟩ (f v)
      | some (.branch p q₁ q₂), hq =>
        u.op = .nop ∧
        u.dst = .tm2 (if p v then ⟨some q₁, hSub_br1 hq⟩ else ⟨some q₂, hSub_br2 hq⟩) v
      | some (.goto f), hq =>
        u.op = .nop ∧ u.dst = .tm2 ⟨some (tr (f v)), hSub_goto v hq⟩ v
      | some .halt, _ =>
        u.op = .nop ∧ u.dst = .tm2 ⟨none, hNoneMem⟩ v
    | .tm2Peek k g st v => u.act = .tau ∧ u.op = .push (kToFin k) g ∧ u.dst = .tm2 st v
    | .popKindToRev =>
      u.act = .tau ∧
      ((u.op = .pop 0 .bit0 ∧ u.dst = .popKindPush .bit0) ∨
       (u.op = .pop 0 .bit1 ∧ u.dst = .popKindPush .bit1) ∨
       (u.op = .pop 0 .cons ∧ u.dst = .decodeKind ⟨0, Nat.zero_lt_succ KMax⟩))
    | .popKindPush g => u.act = .tau ∧ u.op = .push 1 g ∧ u.dst = .popKindToRev
    | .decodeKind acc =>
      u.act = .tau ∧
      ((u.op = .pop 1 .bit0 ∧
          u.dst = .decodeKind ⟨min (2 * acc.val) KMax, by omega⟩) ∨
       (u.op = .pop 1 .bit1 ∧
          u.dst = .decodeKind ⟨min (2 * acc.val + 1) KMax, by omega⟩) ∨
       (u.op = .testEmpty 1 ∧ u.dst = .ready acc))
    | .ready acc =>
      u.op = .nop ∧
      ((u.act = .tau ∧ u.dst = .abortClear) ∨
       (acc.val = 2 ∧ u.act = .tau ∧ u.dst = .commitClearState) ∨
       (∃ a : A, acc.val = (E.actEquiv a).val + 3 ∧ u.act = .act a ∧ u.dst = .commitClearState))
    | .abortClear =>
      u.act = .tau ∧
      ((∃ g, u.op = .pop 0 g ∧ u.dst = .abortClear) ∨
       (u.op = .testEmpty 0 ∧ u.dst = .hub))
    | .commitClearState =>
      u.act = .tau ∧
      ((∃ g, u.op = .pop 4 g ∧ u.dst = .commitClearState) ∨
       (u.op = .testEmpty 4 ∧ u.dst = .commitClearCnt))
    | .commitClearCnt =>
      u.act = .tau ∧
      ((∃ g, u.op = .pop 5 g ∧ u.dst = .commitClearCnt) ∨
       (u.op = .testEmpty 5 ∧ u.dst = .commitMoveRev))
    | .commitMoveRev =>
      u.act = .tau ∧
      ((u.op = .pop 0 .bit0 ∧ u.dst = .commitMoveRevPush .bit0) ∨
       (u.op = .pop 0 .bit1 ∧ u.dst = .commitMoveRevPush .bit1) ∨
       (u.op = .pop 0 .cons ∧ u.dst = .commitMoveState))
    | .commitMoveRevPush g => u.act = .tau ∧ u.op = .push 1 g ∧ u.dst = .commitMoveRev
    | .commitMoveState =>
      u.act = .tau ∧
      ((∃ g, u.op = .pop 1 g ∧ u.dst = .commitMoveStatePush g) ∨
       (u.op = .testEmpty 1 ∧ u.dst = .hub))
    | .commitMoveStatePush g => u.act = .tau ∧ u.op = .push 4 g ∧ u.dst = .commitMoveState
  let M : ReactiveMultiStack.{0, v} 6 A :=
    { State := St
      Data := Γ'
      stateFinite := inferInstance
      stateNonempty := ⟨.hub⟩
      actFinite := E.actFinite
      actNonempty := E.actNonempty
      dataFinite := inferInstance
      dataNonempty := ⟨.cons⟩
      transitions := { u | TransRel u }
      init := .initPush ⟨0, Nat.zero_lt_succ initLen⟩
      final := fun s ↦ match s with | .ready acc => acc.val = 1 | _ => False }
  -- Step 4: Determinism of all `isDet` states.
  have hDet : ∀ (c : St × (Fin 6 → List Γ')) a₁ c₁ a₂ c₂,
      isDet c.1 → M.toProcessGraph.lts.Tr c a₁ c₁ → M.toProcessGraph.lts.Tr c a₂ c₂ →
        a₁ = .tau ∧ c₁ = c₂ := by
    rintro ⟨s, st⟩ a₁ ⟨s₁, st₁⟩ a₂ ⟨s₂, st₂⟩ hsd
      ⟨⟨s₁', a₁', op₁', d₁'⟩, hu₁, hsrc₁, hact₁, hdst₁, hst₁⟩
      ⟨⟨s₂', a₂', op₂', d₂'⟩, hu₂, hsrc₂, hact₂, hdst₂, hst₂⟩
    dsimp only at hsd hsrc₁ hact₁ hdst₁ hst₁ hsrc₂ hact₂ hdst₂ hst₂
    subst s₁' s₂' a₁' a₂' d₁' d₂'
    -- Split on the deterministic source state `s`.
    cases s with
    | hub => exact False.elim hsd
    | ready _ => exact False.elim hsd
    | initPush i =>
      simp only [M, Set.mem_ofPred_eq, TransRel] at hu₁ hu₂
      split_ifs at hu₁ hu₂ with hi
      · rcases hu₁ with ⟨rfl, hop₁, rfl⟩; rcases hu₂ with ⟨_, hop₂, rfl⟩
        rw [hop₁] at hst₁; rw [hop₂] at hst₂; exact ⟨rfl, Prod.ext rfl (hst₁.trans hst₂.symm)⟩
      · rcases hu₁ with ⟨rfl, hop₁, rfl⟩; rcases hu₂ with ⟨_, hop₂, rfl⟩
        rw [hop₁] at hst₁; rw [hop₂] at hst₂; exact ⟨rfl, Prod.ext rfl (hst₁.trans hst₂.symm)⟩
    | hubPush0 b | hubPush0Done | prepCntMovePush _ | prepCntCopy1 _ | prepCntCopy2 _
    | prepMidCons | prepStateMovePush _ | prepStateCopy1 _ | prepStateCopy2 _ | tm2Peek _ _ _ _
    | popKindPush _ | commitMoveRevPush _ | commitMoveStatePush _ =>
      simp only [M, Set.mem_ofPred_eq, TransRel] at hu₁ hu₂
      rcases hu₁ with ⟨rfl, hop₁, rfl⟩; rcases hu₂ with ⟨_, hop₂, rfl⟩
      rw [hop₁] at hst₁; rw [hop₂] at hst₂
      exact ⟨rfl, Prod.ext rfl (hst₁.trans hst₂.symm)⟩
    | prepCntMove | prepCntCopy | prepStateMove | prepStateCopy | abortClear
    | commitClearState | commitClearCnt | commitMoveState =>
      simp only [M, Set.mem_ofPred_eq, TransRel] at hu₁ hu₂
      rcases hu₁ with ⟨rfl, ⟨g₁, hop₁, rfl⟩ | ⟨hop₁, rfl⟩⟩ <;>
        rcases hu₂ with ⟨_, ⟨g₂, hop₂, rfl⟩ | ⟨hop₂, rfl⟩⟩ <;>
        (rw [hop₁] at hst₁; rw [hop₂] at hst₂)
      · rcases hst₁ with ⟨r₁, h₁, rfl⟩; rcases hst₂ with ⟨r₂, h₂, rfl⟩
        rw [h₁] at h₂; obtain ⟨rfl, rfl⟩ := List.cons.inj h₂; exact ⟨rfl, rfl⟩
      · rcases hst₁ with ⟨r₁, h₁, _⟩; rcases hst₂ with ⟨h₂, _⟩; rw [h₂] at h₁; cases h₁
      · rcases hst₁ with ⟨h₁, _⟩; rcases hst₂ with ⟨r₂, h₂, _⟩; rw [h₁] at h₂; cases h₂
      · exact ⟨rfl, Prod.ext rfl (hst₁.2.trans hst₂.2.symm)⟩
    | popKindToRev | commitMoveRev =>
      simp only [M, Set.mem_ofPred_eq, TransRel] at hu₁ hu₂
      rcases hu₁ with ⟨rfl, ⟨hop₁, rfl⟩ | ⟨hop₁, rfl⟩ | ⟨hop₁, rfl⟩⟩ <;>
        rcases hu₂ with ⟨_, ⟨hop₂, rfl⟩ | ⟨hop₂, rfl⟩ | ⟨hop₂, rfl⟩⟩ <;>
        (rw [hop₁] at hst₁; rw [hop₂] at hst₂;
         rcases hst₁ with ⟨r₁, h₁, rfl⟩; rcases hst₂ with ⟨r₂, h₂, rfl⟩; rw [h₁] at h₂)
      all_goals first
        | (cases h₂; done)
        | (obtain ⟨_, rfl⟩ := List.cons.inj h₂; exact ⟨rfl, rfl⟩)
    | decodeKind acc =>
      simp only [M, Set.mem_ofPred_eq, TransRel] at hu₁ hu₂
      rcases hu₁ with ⟨rfl, ⟨hop₁, rfl⟩ | ⟨hop₁, rfl⟩ | ⟨hop₁, rfl⟩⟩ <;>
        rcases hu₂ with ⟨_, ⟨hop₂, rfl⟩ | ⟨hop₂, rfl⟩ | ⟨hop₂, rfl⟩⟩ <;>
        (rw [hop₁] at hst₁; rw [hop₂] at hst₂)
      · rcases hst₁ with ⟨r₁, h₁, rfl⟩; rcases hst₂ with ⟨r₂, h₂, rfl⟩
        rw [h₁] at h₂; obtain ⟨_, rfl⟩ := List.cons.inj h₂; exact ⟨rfl, rfl⟩
      · rcases hst₁ with ⟨r₁, h₁, _⟩; rcases hst₂ with ⟨r₂, h₂, _⟩; rw [h₁] at h₂; cases h₂
      · rcases hst₁ with ⟨r₁, h₁, _⟩; rw [hst₂.1] at h₁; cases h₁
      · rcases hst₁ with ⟨r₁, h₁, _⟩; rcases hst₂ with ⟨r₂, h₂, _⟩; rw [h₁] at h₂; cases h₂
      · rcases hst₁ with ⟨r₁, h₁, rfl⟩; rcases hst₂ with ⟨r₂, h₂, rfl⟩
        rw [h₁] at h₂; obtain ⟨_, rfl⟩ := List.cons.inj h₂; exact ⟨rfl, rfl⟩
      · rcases hst₁ with ⟨r₁, h₁, _⟩; rw [hst₂.1] at h₁; cases h₁
      · rcases hst₂ with ⟨r₂, h₂, _⟩; rw [hst₁.1] at h₂; cases h₂
      · rcases hst₂ with ⟨r₂, h₂, _⟩; rw [hst₁.1] at h₂; cases h₂
      · exact ⟨rfl, Prod.ext rfl (hst₁.2.trans hst₂.2.symm)⟩
    | tm2 st₀ v =>
      rcases st₀ with ⟨o, ho⟩
      simp only [M, Set.mem_ofPred_eq, TransRel] at hu₁ hu₂
      rcases hu₁ with ⟨rfl, hu₁⟩; rcases hu₂ with ⟨_, hu₂⟩
      cases o with
      | none =>
        rcases hu₁ with ⟨hop₁, rfl⟩; rcases hu₂ with ⟨hop₂, rfl⟩
        rw [hop₁] at hst₁; rw [hop₂] at hst₂; exact ⟨rfl, Prod.ext rfl (hst₁.trans hst₂.symm)⟩
      | some q =>
        cases q with
        | push k f q' | load f q' | branch p q₁ q₂ | goto f | halt =>
          rcases hu₁ with ⟨hop₁, rfl⟩; rcases hu₂ with ⟨hop₂, rfl⟩
          rw [hop₁] at hst₁; rw [hop₂] at hst₂; exact ⟨rfl, Prod.ext rfl (hst₁.trans hst₂.symm)⟩
        | pop k f q' | peek k f q' =>
          rcases hu₁ with ⟨hop₁, rfl⟩ | ⟨g₁, hop₁, rfl⟩ <;>
            rcases hu₂ with ⟨hop₂, rfl⟩ | ⟨g₂, hop₂, rfl⟩ <;>
            (rw [hop₁] at hst₁; rw [hop₂] at hst₂)
          · exact ⟨rfl, Prod.ext rfl (hst₁.2.trans hst₂.2.symm)⟩
          · rcases hst₂ with ⟨r₂, h₂, _⟩; rw [hst₁.1] at h₂; cases h₂
          · rcases hst₁ with ⟨r₁, h₁, _⟩; rw [hst₂.1] at h₁; cases h₁
          · rcases hst₁ with ⟨r₁, h₁, rfl⟩; rcases hst₂ with ⟨r₂, h₂, rfl⟩
            rw [h₁] at h₂; obtain ⟨rfl, rfl⟩ := List.cons.inj h₂; exact ⟨rfl, rfl⟩
  -- Step 5: Canonical `hubCfg` and `readyCfg` plus deterministic phase reachability lemmas.
  let hubCfg (s n : ℕ) : St × (Fin 6 → List Γ') :=
    (.hub, mk6 [] [] [] [] (trNat s) (trNat n))
  let readyCfg (s n : ℕ) : St × (Fin 6 → List Γ') :=
    (.ready ⟨min (E.checkKind s n) KMax, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩,
      mk6 (trNat (E.checkNext s n) ++ [.cons]) [] [] [] (trNat s) (trNat n))
  let DS := DetSteps M.toProcessGraph.lts.Tr (fun p ↦ isDet p.1)
  -- Helper: single deterministic step constructor.
  have hDetStep : ∀ {s₁ s₂ : St} {st₁ st₂ : Fin 6 → List Γ'} {op : StackOp 6 Γ'},
      isDet s₁ → TransRel ⟨s₁, .tau, op, s₂⟩ → stepStacks op st₁ st₂ →
        DS (s₁, st₁) (s₂, st₂) := fun hd htr hst ↦
    DetSteps.single hd ⟨⟨_, .tau, _, _⟩, htr, rfl, rfl, rfl, hst⟩
  -- 5a: Init pushes `trNat E.init` onto stack 4 and enters `hubCfg E.init 0`.
  have hInit_ds : DS (M.init, fun _ ↦ []) (hubCfg E.init 0) := by
    have hloop : ∀ (i : ℕ) (hi : i ≤ initLen),
        DS (.initPush ⟨i, Nat.lt_succ_of_le hi⟩,
            mk6 [] [] [] [] (initBits.take i).reverse [])
          (hubCfg E.init 0) := by
      intro i hi
      induction hrem : initLen - i generalizing i with
      | zero =>
        have hieq : i = initLen := by omega
        have htake : (initBits.take i).reverse = trNat E.init := by
          rw [hieq, show initLen = initBits.length from rfl, List.take_length,
            List.reverse_reverse]
        have hstep : DS (.initPush ⟨i, Nat.lt_succ_of_le hi⟩,
              mk6 [] [] [] [] (initBits.take i).reverse []) (hubCfg E.init 0) := by
          rw [htake]
          simp only [hubCfg, trNat_zero]
          refine hDetStep (op := .nop) trivial ?_ rfl
          simp [TransRel, hieq]
        exact hstep
      | succ rem ih =>
        have hlt : i < initLen := by omega
        have htake : (initBits.take (i + 1)).reverse =
            initBits[i]'hlt :: (initBits.take i).reverse := by
          rw [List.take_add_one, List.getElem?_eq_getElem hlt]
          simp
        have h1 : DS (.initPush ⟨i, Nat.lt_succ_of_le hi⟩,
              mk6 [] [] [] [] (initBits.take i).reverse [])
            (.initPush ⟨i + 1, by omega⟩,
              mk6 [] [] [] [] (initBits.take (i + 1)).reverse []) := by
          refine hDetStep (op := .push 4 (initBits[i]'hlt)) trivial ?_ ?_
          · simp [TransRel, hlt]
          · rw [stepStacks_push_iff, update_mk6_4, htake]; rfl
        exact h1.trans (ih (i + 1) (by omega) (by omega))
    have h0 := hloop 0 (Nat.zero_le initLen)
    have hfun : (fun _ : Fin 6 ↦ ([] : List Γ')) = mk6 [] [] [] [] [] [] :=
      fin6_ext rfl rfl rfl rfl rfl rfl
    simpa [M, hfun] using h0
  -- 5b: Prep phase copies `(s, n)` onto `main` as `trList [s, n]` preserving `s` and `n`.
  have hPrep_ds : ∀ (s n : ℕ),
      DS (.prepCntMove, mk6 [.cons] [] [] [] (trNat s) (trNat n))
        (.tm2 ⟨some (tr (trNormal cPair .halt)), hInitMem⟩ none,
          mk6 (trList [s, n]) [] [] [] (trNat s) (trNat n)) := by
    intro s n
    have hCntMove : ∀ l₁ l₂,
        DS (.prepCntMove, mk6 [.cons] [] l₂ [] (trNat s) l₁)
          (.prepCntCopy, mk6 [.cons] [] (l₁.reverse ++ l₂) [] (trNat s) []) := by
      intro l₁
      induction l₁ with
      | nil =>
        intro l₂
        exact hDetStep trivial ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩ ⟨rfl, rfl⟩
      | cons g gs ih =>
        intro l₂
        have h1 : DS (.prepCntMove, mk6 [.cons] [] l₂ [] (trNat s) (g :: gs))
            (.prepCntMovePush g, mk6 [.cons] [] l₂ [] (trNat s) gs) :=
          hDetStep trivial ⟨rfl, Or.inl ⟨g, rfl, rfl⟩⟩ ⟨gs, rfl, (update_mk6_5 ..).symm⟩
        have h2 : DS (.prepCntMovePush g, mk6 [.cons] [] l₂ [] (trNat s) gs)
            (.prepCntMove, mk6 [.cons] [] (g :: l₂) [] (trNat s) gs) :=
          hDetStep trivial ⟨rfl, rfl, rfl⟩ (update_mk6_2 ..).symm
        simpa [List.append_assoc] using (h1.trans h2).trans (ih (g :: l₂))
    have hCntCopy : ∀ l₁ l₂ l₀,
        DS (.prepCntCopy, mk6 l₀ [] l₁ [] (trNat s) l₂)
          (.prepMidCons, mk6 (l₁.reverse ++ l₀) [] [] [] (trNat s) (l₁.reverse ++ l₂)) := by
      intro l₁
      induction l₁ with
      | nil =>
        intro l₂ l₀
        exact hDetStep trivial ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩ ⟨rfl, rfl⟩
      | cons g gs ih =>
        intro l₂ l₀
        have h1 : DS (.prepCntCopy, mk6 l₀ [] (g :: gs) [] (trNat s) l₂)
            (.prepCntCopy1 g, mk6 l₀ [] gs [] (trNat s) l₂) :=
          hDetStep trivial ⟨rfl, Or.inl ⟨g, rfl, rfl⟩⟩ ⟨gs, rfl, (update_mk6_2 ..).symm⟩
        have h2 : DS (.prepCntCopy1 g, mk6 l₀ [] gs [] (trNat s) l₂)
            (.prepCntCopy2 g, mk6 l₀ [] gs [] (trNat s) (g :: l₂)) :=
          hDetStep trivial ⟨rfl, rfl, rfl⟩ (update_mk6_5 ..).symm
        have h3 : DS (.prepCntCopy2 g, mk6 l₀ [] gs [] (trNat s) (g :: l₂))
            (.prepCntCopy, mk6 (g :: l₀) [] gs [] (trNat s) (g :: l₂)) :=
          hDetStep trivial ⟨rfl, rfl, rfl⟩ (update_mk6_0 ..).symm
        simpa [List.append_assoc] using ((h1.trans h2).trans h3).trans (ih (g :: l₂) (g :: l₀))
    have hStateMove : ∀ l₁ l₂ m₀,
        DS (.prepStateMove, mk6 m₀ [] l₂ [] l₁ (trNat n))
          (.prepStateCopy, mk6 m₀ [] (l₁.reverse ++ l₂) [] [] (trNat n)) := by
      intro l₁
      induction l₁ with
      | nil =>
        intro l₂ m₀
        exact hDetStep trivial ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩ ⟨rfl, rfl⟩
      | cons g gs ih =>
        intro l₂ m₀
        have h1 : DS (.prepStateMove, mk6 m₀ [] l₂ [] (g :: gs) (trNat n))
            (.prepStateMovePush g, mk6 m₀ [] l₂ [] gs (trNat n)) :=
          hDetStep trivial ⟨rfl, Or.inl ⟨g, rfl, rfl⟩⟩ ⟨gs, rfl, (update_mk6_4 ..).symm⟩
        have h2 : DS (.prepStateMovePush g, mk6 m₀ [] l₂ [] gs (trNat n))
            (.prepStateMove, mk6 m₀ [] (g :: l₂) [] gs (trNat n)) :=
          hDetStep trivial ⟨rfl, rfl, rfl⟩ (update_mk6_2 ..).symm
        simpa [List.append_assoc] using (h1.trans h2).trans (ih (g :: l₂) m₀)
    have hStateCopy : ∀ l₁ l₂ m₀,
        DS (.prepStateCopy, mk6 m₀ [] l₁ [] l₂ (trNat n))
          (.tm2 ⟨some (tr (trNormal cPair .halt)), hInitMem⟩ none,
            mk6 (l₁.reverse ++ m₀) [] [] [] (l₁.reverse ++ l₂) (trNat n)) := by
      intro l₁
      induction l₁ with
      | nil =>
        intro l₂ m₀
        exact hDetStep trivial ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩ ⟨rfl, rfl⟩
      | cons g gs ih =>
        intro l₂ m₀
        have h1 : DS (.prepStateCopy, mk6 m₀ [] (g :: gs) [] l₂ (trNat n))
            (.prepStateCopy1 g, mk6 m₀ [] gs [] l₂ (trNat n)) :=
          hDetStep trivial ⟨rfl, Or.inl ⟨g, rfl, rfl⟩⟩ ⟨gs, rfl, (update_mk6_2 ..).symm⟩
        have h2 : DS (.prepStateCopy1 g, mk6 m₀ [] gs [] l₂ (trNat n))
            (.prepStateCopy2 g, mk6 m₀ [] gs [] (g :: l₂) (trNat n)) :=
          hDetStep trivial ⟨rfl, rfl, rfl⟩ (update_mk6_4 ..).symm
        have h3 : DS (.prepStateCopy2 g, mk6 m₀ [] gs [] (g :: l₂) (trNat n))
            (.prepStateCopy, mk6 (g :: m₀) [] gs [] (g :: l₂) (trNat n)) :=
          hDetStep trivial ⟨rfl, rfl, rfl⟩ (update_mk6_0 ..).symm
        simpa [List.append_assoc] using ((h1.trans h2).trans h3).trans (ih (g :: l₂) (g :: m₀))
    have h1 := hCntMove (trNat n) []
    have h2 : DS (.prepCntCopy, mk6 [.cons] [] (trNat n).reverse [] (trNat s) [])
        (.prepMidCons, mk6 (trNat n ++ [.cons]) [] [] [] (trNat s) (trNat n)) := by
      simpa using hCntCopy (trNat n).reverse [] [.cons]
    have h3 : DS (.prepMidCons, mk6 (trNat n ++ [.cons]) [] [] [] (trNat s) (trNat n))
        (.prepStateMove, mk6 (.cons :: (trNat n ++ [.cons])) [] [] [] (trNat s) (trNat n)) :=
      hDetStep trivial ⟨rfl, rfl, rfl⟩ (update_mk6_0 ..).symm
    have h4 := hStateMove (trNat s) [] (.cons :: (trNat n ++ [.cons]))
    have h5 : DS (.prepStateCopy,
          mk6 (.cons :: (trNat n ++ [.cons])) [] (trNat s).reverse [] [] (trNat n))
        (.tm2 ⟨some (tr (trNormal cPair .halt)), hInitMem⟩ none,
          mk6 (trList [s, n]) [] [] [] (trNat s) (trNat n)) := by
      simpa [trList, List.append_assoc] using
        hStateCopy (trNat s).reverse [] (.cons :: (trNat n ++ [.cons]))
    have h1' : DS (.prepCntMove, mk6 [.cons] [] [] [] (trNat s) (trNat n))
        (.prepCntCopy, mk6 [.cons] [] (trNat n).reverse [] (trNat s) []) := by
      simpa using h1
    have h4' : DS (.prepStateMove,
          mk6 (.cons :: (trNat n ++ [.cons])) [] [] [] (trNat s) (trNat n))
        (.prepStateCopy,
          mk6 (.cons :: (trNat n ++ [.cons])) [] (trNat s).reverse [] [] (trNat n)) := by
      simpa using h4
    exact (((h1'.trans h2).trans h3).trans h4').trans h5
  -- 5c: `TM2` execution bridge via `Turing.PartrecToTM2.tr_eval` and `tr_supports`.
  let cfgState (cfg : Cfg') (hl : cfg.l ∈ Finset.insertNone Supp) : St :=
    match h : cfg.l with
    | none => .tm2 ⟨none, hNoneMem⟩ cfg.var
    | some l =>
      .tm2 ⟨some (tr l),
        Finset.some_mem_insertNone.mpr
          (Finset.mem_biUnion.mpr ⟨l, Finset.some_mem_insertNone.mp (h ▸ hl),
            Turing.TM2.stmts₁_self⟩)⟩ cfg.var
  have hStepAux : ∀ (q : Stmt') (hq : some q ∈ Stmts) (v : Option Γ') (stk : K' → List Γ')
      (s4 s5 : List Γ') (hl : (Turing.TM2.stepAux q v stk).l ∈ Finset.insertNone Supp),
      DS (.tm2 ⟨some q, hq⟩ v, extend6 stk s4 s5)
        (cfgState (Turing.TM2.stepAux q v stk) hl,
          extend6 (Turing.TM2.stepAux q v stk).stk s4 s5) := by
    intro q
    induction q with
    | push k f q' ih =>
      intro hq v stk s4 s5 hl
      have h1 : DS (.tm2 ⟨some (.push k f q'), hq⟩ v, extend6 stk s4 s5)
          (.tm2 ⟨some q', hSub_push hq⟩ v,
            extend6 (Function.update stk k (f v :: stk k)) s4 s5) := by
        refine hDetStep trivial ⟨rfl, rfl, rfl⟩ ?_
        rw [stepStacks_push_iff, extend6_kToFin, update_extend6_kToFin]
      exact h1.trans (ih (hSub_push hq) v (Function.update stk k (f v :: stk k)) s4 s5 hl)
    | pop k f q' ih =>
      intro hq v stk s4 s5 hl
      cases hstk : stk k with
      | nil =>
        have h1 : DS (.tm2 ⟨some (.pop k f q'), hq⟩ v, extend6 stk s4 s5)
            (.tm2 ⟨some q', hSub_pop hq⟩ (f v none), extend6 stk s4 s5) := by
          refine hDetStep trivial ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩ ?_
          rw [stepStacks_testEmpty_iff]; exact ⟨by simp [extend6_kToFin, hstk], rfl⟩
        have hupd' : Function.update stk k ([] : List Γ') = stk :=
          Function.update_eq_self_iff.mpr hstk.symm
        simpa [Turing.TM2.stepAux, hstk, hupd'] using
          h1.trans (ih (hSub_pop hq) (f v none) stk s4 s5
            (by simpa [Turing.TM2.stepAux, hstk, hupd'] using hl))
      | cons g gs =>
        have h1 : DS (.tm2 ⟨some (.pop k f q'), hq⟩ v, extend6 stk s4 s5)
            (.tm2 ⟨some q', hSub_pop hq⟩ (f v (some g)),
              extend6 (Function.update stk k gs) s4 s5) := by
          refine hDetStep trivial ⟨rfl, Or.inr ⟨g, rfl, rfl⟩⟩ ?_
          refine ⟨gs, by rw [extend6_kToFin, hstk], (update_extend6_kToFin ..).symm⟩
        simpa [Turing.TM2.stepAux, hstk] using
          h1.trans (ih (hSub_pop hq) (f v (some g)) (Function.update stk k gs) s4 s5
            (by simpa [Turing.TM2.stepAux, hstk] using hl))
    | peek k f q' ih =>
      intro hq v stk s4 s5 hl
      cases hstk : stk k with
      | nil =>
        have h1 : DS (.tm2 ⟨some (.peek k f q'), hq⟩ v, extend6 stk s4 s5)
            (.tm2 ⟨some q', hSub_peek hq⟩ (f v none), extend6 stk s4 s5) := by
          refine hDetStep trivial ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩ ?_
          rw [stepStacks_testEmpty_iff]; exact ⟨by simp [extend6_kToFin, hstk], rfl⟩
        simpa [Turing.TM2.stepAux, hstk] using
          h1.trans (ih (hSub_peek hq) (f v none) stk s4 s5
            (by simpa [Turing.TM2.stepAux, hstk] using hl))
      | cons g gs =>
        have h1 : DS (.tm2 ⟨some (.peek k f q'), hq⟩ v, extend6 stk s4 s5)
            (.tm2Peek k g ⟨some q', hSub_peek hq⟩ (f v (some g)),
              extend6 (Function.update stk k gs) s4 s5) := by
          refine hDetStep trivial ⟨rfl, Or.inr ⟨g, rfl, rfl⟩⟩ ?_
          refine ⟨gs, by rw [extend6_kToFin, hstk], (update_extend6_kToFin ..).symm⟩
        have h2 : DS (.tm2Peek k g ⟨some q', hSub_peek hq⟩ (f v (some g)),
              extend6 (Function.update stk k gs) s4 s5)
            (.tm2 ⟨some q', hSub_peek hq⟩ (f v (some g)), extend6 stk s4 s5) := by
          refine hDetStep trivial ⟨rfl, rfl, rfl⟩ ?_
          have hupd : Function.update (Function.update stk k gs) k (g :: gs) = stk := by
            funext j; by_cases hj : j = k
            · subst hj; simp [hstk]
            · simp [Function.update_of_ne hj]
          rw [stepStacks_push_iff]; simp [extend6_kToFin, update_extend6_kToFin, hupd]
        simpa [Turing.TM2.stepAux, hstk] using
          (h1.trans h2).trans (ih (hSub_peek hq) (f v (some g)) stk s4 s5
            (by simpa [Turing.TM2.stepAux, hstk] using hl))
    | load f q' ih =>
      intro hq v stk s4 s5 hl
      have h1 : DS (.tm2 ⟨some (.load f q'), hq⟩ v, extend6 stk s4 s5)
          (.tm2 ⟨some q', hSub_load hq⟩ (f v), extend6 stk s4 s5) :=
        hDetStep trivial ⟨rfl, rfl, rfl⟩ rfl
      exact h1.trans (ih (hSub_load hq) (f v) stk s4 s5 hl)
    | branch p q₁ q₂ ih₁ ih₂ =>
      intro hq v stk s4 s5 hl
      cases hp : p v with
      | false =>
        have h1 : DS (.tm2 ⟨some (.branch p q₁ q₂), hq⟩ v, extend6 stk s4 s5)
            (.tm2 ⟨some q₂, hSub_br2 hq⟩ v, extend6 stk s4 s5) :=
          hDetStep trivial ⟨rfl, rfl, by simp [hp]⟩ rfl
        simpa [Turing.TM2.stepAux, hp] using
          h1.trans (ih₂ (hSub_br2 hq) v stk s4 s5 (by simpa [Turing.TM2.stepAux, hp] using hl))
      | true =>
        have h1 : DS (.tm2 ⟨some (.branch p q₁ q₂), hq⟩ v, extend6 stk s4 s5)
            (.tm2 ⟨some q₁, hSub_br1 hq⟩ v, extend6 stk s4 s5) :=
          hDetStep trivial ⟨rfl, rfl, by simp [hp]⟩ rfl
        simpa [Turing.TM2.stepAux, hp] using
          h1.trans (ih₁ (hSub_br1 hq) v stk s4 s5 (by simpa [Turing.TM2.stepAux, hp] using hl))
    | goto f =>
      intro hq v stk s4 s5 hl
      exact hDetStep trivial ⟨rfl, rfl, rfl⟩ rfl
    | halt =>
      intro hq v stk s4 s5 hl
      exact hDetStep trivial ⟨rfl, rfl, rfl⟩ rfl
  have hTM2_ds : ∀ (s n : ℕ),
      DS (.tm2 ⟨some (tr (trNormal cPair .halt)), hInitMem⟩ none,
          mk6 (trList [s, n]) [] [] [] (trNat s) (trNat n))
        (.popKindToRev,
          mk6 (trList [E.checkKind s n, E.checkNext s n]) [] [] [] (trNat s) (trNat n)) := by
    intro s n
    have hev : Turing.PartrecToTM2.halt [E.checkKind s n, E.checkNext s n] ∈
        StateTransition.eval (Turing.TM2.step tr) (Turing.PartrecToTM2.init cPair [s, n]) := by
      rw [tr_eval cPair [s, n], hcPair s n]
      simp only [Part.map_eq_map, Part.map_some]
      exact Part.mem_some _
    have hreach : StateTransition.Reaches (Turing.TM2.step tr)
        (Turing.PartrecToTM2.init cPair [s, n])
        (Turing.PartrecToTM2.halt [E.checkKind s n, E.checkNext s n]) :=
      (StateTransition.mem_eval.mp hev).1
    have hwalk : ∀ {cfg₁ cfg₂ : Cfg'},
        StateTransition.Reaches (Turing.TM2.step tr) cfg₁ cfg₂ →
        ∀ (hl₁ : cfg₁.l ∈ Finset.insertNone Supp),
          ∃ hl₂ : cfg₂.l ∈ Finset.insertNone Supp,
            DS (cfgState cfg₁ hl₁, extend6 cfg₁.stk (trNat s) (trNat n))
              (cfgState cfg₂ hl₂, extend6 cfg₂.stk (trNat s) (trNat n)) := by
      intro cfg₁ cfg₂ hr
      induction hr with
      | refl => intro hl₁; exact ⟨hl₁, .refl _⟩
      | @tail b c _ hbc ih =>
        intro hl₁
        obtain ⟨hlb, hdb⟩ := ih hl₁
        have hlc : c.l ∈ Finset.insertNone Supp := by
          let _ : Inhabited Λ' := ⟨trNormal cPair .halt⟩
          exact Turing.TM2.step_supports tr hSupp hbc hlb
        refine ⟨hlc, hdb.trans ?_⟩
        rcases b with ⟨bl, bv, bstk⟩
        cases bl with
        | none =>
          simp only [Turing.TM2.step] at hbc
          exact False.elim (Option.not_mem_none _ hbc)
        | some l =>
          simp only [Turing.TM2.step] at hbc
          have hc : Turing.TM2.stepAux (tr l) bv bstk = c := Option.mem_some_iff.mp hbc
          subst c
          exact hStepAux (tr l) _ bv bstk (trNat s) (trNat n) hlc
    have hl0 : (Turing.PartrecToTM2.init cPair [s, n]).l ∈ Finset.insertNone Supp :=
      Finset.some_mem_insertNone.mpr hSupp.1
    obtain ⟨hlf, hdf⟩ := hwalk hreach hl0
    have hfin : DS (.tm2 ⟨none, hNoneMem⟩ none,
          mk6 (trList [E.checkKind s n, E.checkNext s n]) [] [] [] (trNat s) (trNat n))
        (.popKindToRev,
          mk6 (trList [E.checkKind s n, E.checkNext s n]) [] [] [] (trNat s) (trNat n)) :=
      hDetStep trivial ⟨rfl, rfl, rfl⟩ rfl
    exact hdf.trans hfin
  -- 5d: Decode `kind` from `main` into `readyCfg s n`.
  have hDecode_ds : ∀ (s n : ℕ),
      DS (.popKindToRev,
          mk6 (trList [E.checkKind s n, E.checkNext s n]) [] [] [] (trNat s) (trNat n))
        (readyCfg s n) := by
    intro s n
    let rest := trNat (E.checkNext s n) ++ [.cons]
    have hPop : ∀ l₁ l₂, (∀ g ∈ l₁, g = .bit0 ∨ g = .bit1) →
        DS (.popKindToRev, mk6 (l₁ ++ .cons :: rest) l₂ [] [] (trNat s) (trNat n))
          (.decodeKind ⟨0, Nat.zero_lt_succ KMax⟩,
            mk6 rest (l₁.reverse ++ l₂) [] [] (trNat s) (trNat n)) := by
      intro l₁
      induction l₁ with
      | nil =>
        intro l₂ _
        exact hDetStep trivial ⟨rfl, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
          ⟨rest, rfl, (update_mk6_0 ..).symm⟩
      | cons g gs ih =>
        intro l₂ hbits
        have hg : g = .bit0 ∨ g = .bit1 := hbits g (List.Mem.head _)
        have hgs : ∀ x ∈ gs, x = .bit0 ∨ x = .bit1 := fun x hx ↦ hbits x (List.Mem.tail _ hx)
        have h1 : DS (.popKindToRev, mk6 (g :: (gs ++ .cons :: rest)) l₂ [] [] (trNat s) (trNat n))
            (.popKindPush g, mk6 (gs ++ .cons :: rest) l₂ [] [] (trNat s) (trNat n)) := by
          rcases hg with rfl | rfl
          · exact hDetStep trivial ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩ ⟨_, rfl, (update_mk6_0 ..).symm⟩
          · exact hDetStep trivial ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
              ⟨_, rfl, (update_mk6_0 ..).symm⟩
        have h2 : DS (.popKindPush g, mk6 (gs ++ .cons :: rest) l₂ [] [] (trNat s) (trNat n))
            (.popKindToRev, mk6 (gs ++ .cons :: rest) (g :: l₂) [] [] (trNat s) (trNat n)) :=
          hDetStep trivial ⟨rfl, rfl, rfl⟩ (update_mk6_1 ..).symm
        simpa [List.append_assoc] using (h1.trans h2).trans (ih (g :: l₂) hgs)
    have hDec : ∀ l (acc : Fin (KMax + 1)), (∀ g ∈ l, g = .bit0 ∨ g = .bit1) →
        DS (.decodeKind acc, mk6 rest l [] [] (trNat s) (trNat n))
          (.ready ⟨decodeBitsM KMax l acc.val, by
              have hle : ∀ l (a : ℕ), a ≤ KMax → decodeBitsM KMax l a ≤ KMax := by
                intro l'
                induction l' with
                | nil => intro a ha; exact ha
                | cons x xs ihx =>
                  intro a ha; cases x <;> simp only [decodeBitsM]
                  · exact ihx _ ha
                  · exact ihx _ ha
                  · exact ihx _ (Nat.min_le_right _ _)
                  · exact ihx _ (Nat.min_le_right _ _)
              exact Nat.lt_succ_of_le (hle l acc.val (Nat.lt_succ_iff.mp acc.isLt))⟩,
            mk6 rest [] [] [] (trNat s) (trNat n)) := by
      intro l
      induction l with
      | nil =>
        intro acc _
        exact hDetStep trivial ⟨rfl, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩ ⟨rfl, rfl⟩
      | cons g gs ih =>
        intro acc hbits
        have hg : g = .bit0 ∨ g = .bit1 := hbits g (List.Mem.head _)
        have hgs : ∀ x ∈ gs, x = .bit0 ∨ x = .bit1 := fun x hx ↦ hbits x (List.Mem.tail _ hx)
        rcases hg with rfl | rfl
        · have h1 : DS (.decodeKind acc, mk6 rest (.bit0 :: gs) [] [] (trNat s) (trNat n))
              (.decodeKind ⟨min (2 * acc.val) KMax, by omega⟩,
                mk6 rest gs [] [] (trNat s) (trNat n)) :=
            hDetStep trivial ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩ ⟨gs, rfl, (update_mk6_1 ..).symm⟩
          exact h1.trans (ih ⟨min (2 * acc.val) KMax, by omega⟩ hgs)
        · have h1 : DS (.decodeKind acc, mk6 rest (.bit1 :: gs) [] [] (trNat s) (trNat n))
              (.decodeKind ⟨min (2 * acc.val + 1) KMax, by omega⟩,
                mk6 rest gs [] [] (trNat s) (trNat n)) :=
            hDetStep trivial ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩ ⟨gs, rfl, (update_mk6_1 ..).symm⟩
          exact h1.trans (ih ⟨min (2 * acc.val + 1) KMax, by omega⟩ hgs)
    have hbits_rev : ∀ g ∈ (trNat (E.checkKind s n)).reverse, g = .bit0 ∨ g = .bit1 := by
      intro g hg; exact trNat_bits _ g (List.mem_reverse.mp hg)
    have h1 : DS (.popKindToRev,
          mk6 (trList [E.checkKind s n, E.checkNext s n]) [] [] [] (trNat s) (trNat n))
        (.decodeKind ⟨0, Nat.zero_lt_succ KMax⟩,
          mk6 rest (trNat (E.checkKind s n)).reverse [] [] (trNat s) (trNat n)) := by
      simpa [trList, rest, List.append_assoc] using
        hPop (trNat (E.checkKind s n)) [] (trNat_bits _)
    have h2 := hDec (trNat (E.checkKind s n)).reverse ⟨0, Nat.zero_lt_succ KMax⟩ hbits_rev
    have heq : decodeBitsM KMax (trNat (E.checkKind s n)).reverse 0 =
        min (E.checkKind s n) KMax := decodeBitsM_trNat_reverse KMax _
    have h2' : DS (.decodeKind ⟨0, Nat.zero_lt_succ KMax⟩,
          mk6 rest (trNat (E.checkKind s n)).reverse [] [] (trNat s) (trNat n))
        (readyCfg s n) := by
      simpa [readyCfg, rest, heq] using h2
    exact h1.trans h2'
  -- Combined evaluation chain `prepCntMove → readyCfg s n`.
  have hEval_ds : ∀ s n : ℕ,
      DS (.prepCntMove, mk6 [.cons] [] [] [] (trNat s) (trNat n)) (readyCfg s n) :=
    fun s n ↦ ((hPrep_ds s n).trans (hTM2_ds s n)).trans (hDecode_ds s n)
  -- 5e: Abort chain `abortClear → hubCfg s n`.
  have hAbort_ds : ∀ (s n : ℕ) (l : List Γ'),
      DS (.abortClear, mk6 l [] [] [] (trNat s) (trNat n)) (hubCfg s n) := by
    intro s n l
    induction l with
    | nil => exact hDetStep trivial ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩ ⟨rfl, rfl⟩
    | cons g gs ih =>
      have h1 : DS (.abortClear, mk6 (g :: gs) [] [] [] (trNat s) (trNat n))
          (.abortClear, mk6 gs [] [] [] (trNat s) (trNat n)) :=
        hDetStep trivial ⟨rfl, Or.inl ⟨g, rfl, rfl⟩⟩ ⟨gs, rfl, (update_mk6_0 ..).symm⟩
      exact h1.trans ih
  -- 5f: Commit chain `commitClearState → hubCfg s' 0`.
  have hCommit_ds : ∀ (s' : ℕ) (l₄ l₅ : List Γ'),
      DS (.commitClearState, mk6 (trNat s' ++ [.cons]) [] [] [] l₄ l₅) (hubCfg s' 0) := by
    intro s' l₄ l₅
    have hClr4 : ∀ l, DS (.commitClearState, mk6 (trNat s' ++ [.cons]) [] [] [] l l₅)
        (.commitClearCnt, mk6 (trNat s' ++ [.cons]) [] [] [] [] l₅) := by
      intro l
      induction l with
      | nil => exact hDetStep trivial ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩ ⟨rfl, rfl⟩
      | cons g gs ih =>
        have h1 : DS (.commitClearState, mk6 (trNat s' ++ [.cons]) [] [] [] (g :: gs) l₅)
            (.commitClearState, mk6 (trNat s' ++ [.cons]) [] [] [] gs l₅) :=
          hDetStep trivial ⟨rfl, Or.inl ⟨g, rfl, rfl⟩⟩ ⟨gs, rfl, (update_mk6_4 ..).symm⟩
        exact h1.trans ih
    have hClr5 : ∀ l, DS (.commitClearCnt, mk6 (trNat s' ++ [.cons]) [] [] [] [] l)
        (.commitMoveRev, mk6 (trNat s' ++ [.cons]) [] [] [] [] []) := by
      intro l
      induction l with
      | nil => exact hDetStep trivial ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩ ⟨rfl, rfl⟩
      | cons g gs ih =>
        have h1 : DS (.commitClearCnt, mk6 (trNat s' ++ [.cons]) [] [] [] [] (g :: gs))
            (.commitClearCnt, mk6 (trNat s' ++ [.cons]) [] [] [] [] gs) :=
          hDetStep trivial ⟨rfl, Or.inl ⟨g, rfl, rfl⟩⟩ ⟨gs, rfl, (update_mk6_5 ..).symm⟩
        exact h1.trans ih
    have hRev : ∀ l₁ l₂, (∀ g ∈ l₁, g = .bit0 ∨ g = .bit1) →
        DS (.commitMoveRev, mk6 (l₁ ++ [.cons]) l₂ [] [] [] [])
          (.commitMoveState, mk6 [] (l₁.reverse ++ l₂) [] [] [] []) := by
      intro l₁
      induction l₁ with
      | nil =>
        intro l₂ _
        exact hDetStep trivial ⟨rfl, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩ ⟨[], rfl, (update_mk6_0 ..).symm⟩
      | cons g gs ih =>
        intro l₂ hbits
        have hg : g = .bit0 ∨ g = .bit1 := hbits g (List.Mem.head _)
        have hgs : ∀ x ∈ gs, x = .bit0 ∨ x = .bit1 := fun x hx ↦ hbits x (List.Mem.tail _ hx)
        have h1 : DS (.commitMoveRev, mk6 (g :: (gs ++ [.cons])) l₂ [] [] [] [])
            (.commitMoveRevPush g, mk6 (gs ++ [.cons]) l₂ [] [] [] []) := by
          rcases hg with rfl | rfl
          · exact hDetStep trivial ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩ ⟨_, rfl, (update_mk6_0 ..).symm⟩
          · exact hDetStep trivial ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
              ⟨_, rfl, (update_mk6_0 ..).symm⟩
        have h2 : DS (.commitMoveRevPush g, mk6 (gs ++ [.cons]) l₂ [] [] [] [])
            (.commitMoveRev, mk6 (gs ++ [.cons]) (g :: l₂) [] [] [] []) :=
          hDetStep trivial ⟨rfl, rfl, rfl⟩ (update_mk6_1 ..).symm
        simpa [List.append_assoc] using (h1.trans h2).trans (ih (g :: l₂) hgs)
    have hMove4 : ∀ l₁ l₂,
        DS (.commitMoveState, mk6 [] l₁ [] [] l₂ [])
          (.hub, mk6 [] [] [] [] (l₁.reverse ++ l₂) []) := by
      intro l₁
      induction l₁ with
      | nil =>
        intro l₂
        exact hDetStep trivial ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩ ⟨rfl, rfl⟩
      | cons g gs ih =>
        intro l₂
        have h1 : DS (.commitMoveState, mk6 [] (g :: gs) [] [] l₂ [])
            (.commitMoveStatePush g, mk6 [] gs [] [] l₂ []) :=
          hDetStep trivial ⟨rfl, Or.inl ⟨g, rfl, rfl⟩⟩ ⟨gs, rfl, (update_mk6_1 ..).symm⟩
        have h2 : DS (.commitMoveStatePush g, mk6 [] gs [] [] l₂ [])
            (.commitMoveState, mk6 [] gs [] [] (g :: l₂) []) :=
          hDetStep trivial ⟨rfl, rfl, rfl⟩ (update_mk6_4 ..).symm
        simpa [List.append_assoc] using (h1.trans h2).trans (ih (g :: l₂))
    have h1 := (hClr4 l₄).trans (hClr5 l₅)
    have h2 : DS (.commitMoveRev, mk6 (trNat s' ++ [.cons]) [] [] [] [] [])
        (.commitMoveState, mk6 [] (trNat s').reverse [] [] [] []) := by
      simpa using hRev (trNat s') [] (trNat_bits s')
    have h3 : DS (.commitMoveState, mk6 [] (trNat s').reverse [] [] [] []) (hubCfg s' 0) := by
      simpa [hubCfg, trNat_zero] using hMove4 (trNat s').reverse []
    exact (h1.trans h2).trans h3
  -- 5g: Universal hub reachability: `hubCfg s m ↠_τ hubCfg s n` and `hubCfg s n ↠_τ readyCfg s n`.
  have hHub_to_zero : ∀ s m : ℕ, M.toProcessGraph.lts.TauSteps (hubCfg s m) (hubCfg s 0) := by
    intro s m
    have hpop : ∀ l, (∀ g ∈ l, g = .bit0 ∨ g = .bit1) →
        M.toProcessGraph.lts.TauSteps (.hub, mk6 [] [] [] [] (trNat s) l) (hubCfg s 0) := by
      intro l
      induction l with
      | nil => intro _; simp only [hubCfg, trNat_zero]; exact .refl _ _
      | cons b bs ih =>
        intro hbits
        have hb : b = .bit0 ∨ b = .bit1 := hbits b (List.Mem.head _)
        have hbs : ∀ x ∈ bs, x = .bit0 ∨ x = .bit1 := fun x hx ↦ hbits x (List.Mem.tail _ hx)
        have hst : M.toProcessGraph.lts.Tr (.hub, mk6 [] [] [] [] (trNat s) (b :: bs)) .tau
            (.hub, mk6 [] [] [] [] (trNat s) bs) := by
          rcases hb with rfl | rfl
          · exact ⟨⟨.hub, .tau, .pop 5 .bit0, .hub⟩, ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩,
              rfl, rfl, rfl, ⟨bs, rfl, (update_mk6_5 ..).symm⟩⟩
          · exact ⟨⟨.hub, .tau, .pop 5 .bit1, .hub⟩, ⟨rfl, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩,
              rfl, rfl, rfl, ⟨bs, rfl, (update_mk6_5 ..).symm⟩⟩
        exact (ih hbs).head _ hst
    exact hpop (trNat m) (trNat_bits m)
  have hZero_to_hub : ∀ s n : ℕ, M.toProcessGraph.lts.TauSteps (hubCfg s 0) (hubCfg s n) := by
    intro s n
    have hpos : ∀ p : PosNum,
        M.toProcessGraph.lts.TauSteps (hubCfg s 0)
          (.hub, mk6 [] [] [] [] (trNat s) (trPosNum p)) := by
      intro p
      induction p with
      | one =>
        exact .single _ ⟨⟨.hub, .tau, .push 5 .bit1, .hub⟩, ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩,
          rfl, rfl, rfl, (update_mk6_5 ..).symm⟩
      | bit0 p ih =>
        have hne : trPosNum p ≠ [] := by cases p <;> simp [trPosNum]
        rcases List.exists_cons_of_ne_nil hne with ⟨b, r, hbr⟩
        have hb : b = .bit0 ∨ b = .bit1 := trPosNum_bits p b (hbr ▸ List.Mem.head _)
        have h1 : M.toProcessGraph.lts.Tr (.hub, mk6 [] [] [] [] (trNat s) (trPosNum p)) .tau
            (.hubPush0 b, mk6 [] [] [] [] (trNat s) r) := by
          rcases hb with rfl | rfl
          · exact ⟨⟨.hub, .tau, .pop 5 .bit0, .hubPush0 .bit0⟩,
              ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩, rfl, rfl, rfl,
              ⟨r, hbr, (update_mk6_5 ..).symm⟩⟩
          · exact ⟨⟨.hub, .tau, .pop 5 .bit1, .hubPush0 .bit1⟩,
              ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))⟩, rfl, rfl, rfl,
              ⟨r, hbr, (update_mk6_5 ..).symm⟩⟩
        have h2 : M.toProcessGraph.lts.Tr (.hubPush0 b, mk6 [] [] [] [] (trNat s) r) .tau
            (.hubPush0Done, mk6 [] [] [] [] (trNat s) (trPosNum p)) := by
          refine ⟨⟨.hubPush0 b, .tau, .push 5 b, .hubPush0Done⟩, ⟨rfl, rfl, rfl⟩,
            rfl, rfl, rfl, ?_⟩
          rw [hbr]; exact (update_mk6_5 ..).symm
        have h3 : M.toProcessGraph.lts.Tr (.hubPush0Done, mk6 [] [] [] [] (trNat s) (trPosNum p))
            .tau (.hub, mk6 [] [] [] [] (trNat s) (.bit0 :: trPosNum p)) :=
          ⟨⟨.hubPush0Done, .tau, .push 5 .bit0, .hub⟩, ⟨rfl, rfl, rfl⟩,
            rfl, rfl, rfl, (update_mk6_5 ..).symm⟩
        exact ih.trans M.toProcessGraph.lts
          (((TermLTS.TauSteps.single _ h3).head _ h2).head _ h1)
      | bit1 p ih =>
        have h1 : M.toProcessGraph.lts.Tr (.hub, mk6 [] [] [] [] (trNat s) (trPosNum p)) .tau
            (.hub, mk6 [] [] [] [] (trNat s) (.bit1 :: trPosNum p)) :=
          ⟨⟨.hub, .tau, .push 5 .bit1, .hub⟩, ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩,
            rfl, rfl, rfl, (update_mk6_5 ..).symm⟩
        exact ih.trans M.toProcessGraph.lts (.single _ h1)
    unfold hubCfg trNat
    cases h : (n : Num) with
    | zero => exact .refl _ _
    | pos p => exact hpos p
  have hHub_to_ready : ∀ s n : ℕ, M.toProcessGraph.lts.TauSteps (hubCfg s n) (readyCfg s n) := by
    intro s n
    have h1 : M.toProcessGraph.lts.Tr (hubCfg s n) .tau
        (.prepCntMove, mk6 [.cons] [] [] [] (trNat s) (trNat n)) :=
      ⟨⟨.hub, .tau, .push 0 .cons, .prepCntMove⟩,
        ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))⟩,
        rfl, rfl, rfl, (update_mk6_0 ..).symm⟩
    exact (hEval_ds s n).toTauSteps.head _ h1
  have hReady_to_hub : ∀ s n : ℕ, M.toProcessGraph.lts.TauSteps (readyCfg s n) (hubCfg s n) := by
    intro s n
    have h1 : M.toProcessGraph.lts.Tr (readyCfg s n) .tau
        (.abortClear, mk6 (trNat (E.checkNext s n) ++ [.cons]) [] [] [] (trNat s) (trNat n)) :=
      ⟨⟨.ready ⟨min (E.checkKind s n) KMax, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩,
          .tau, .nop, .abortClear⟩, ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩, rfl, rfl, rfl, rfl⟩
    exact (hAbort_ds s n _).toTauSteps.head _ h1
  -- Step 6: Branching bisimulation `R` between `E.toProcessGraph` and `M.toProcessGraph`.
  let R : ℕ → St × (Fin 6 → List Γ') → Prop := fun s c ↦
    (∃ n, c = hubCfg s n) ∨
    (∃ n, c = readyCfg s n) ∨
    (∃ n, isDet c.1 ∧ DS c (hubCfg s n)) ∨
    (∃ n, isDet c.1 ∧ DS c (readyCfg s n))
  have hReachReady : ∀ s c m, R s c →
      M.toProcessGraph.lts.TauSteps c (readyCfg s m) ∧ R s (readyCfg s m) := by
    intro s c m hR
    refine ⟨?_, Or.inr (Or.inl ⟨m, rfl⟩)⟩
    have htoHub : ∃ n, M.toProcessGraph.lts.TauSteps c (hubCfg s n) := by
      rcases hR with ⟨n, rfl⟩ | ⟨n, rfl⟩ | ⟨n, _, hds⟩ | ⟨n, _, hds⟩
      · exact ⟨n, .refl _ _⟩
      · exact ⟨n, hReady_to_hub s n⟩
      · exact ⟨n, hds.toTauSteps⟩
      · exact ⟨n, hds.toTauSteps.trans M.toProcessGraph.lts (hReady_to_hub s n)⟩
    rcases htoHub with ⟨n, hcn⟩
    exact ((hcn.trans M.toProcessGraph.lts (hHub_to_zero s n)).trans M.toProcessGraph.lts
      (hZero_to_hub s m)).trans M.toProcessGraph.lts (hHub_to_ready s m)
  have hBisim : E.toProcessGraph.BranchingBisim M.toProcessGraph := by
    refine ProcessGraph.BranchingBisim.of_het (R := R) ⟨?_, ?_, ?_, ?_⟩ ?_
    · -- Forward step
      intro s c hR a s' htr
      cases a with
      | tau =>
        obtain ⟨m, hkind, hnext⟩ := (E.tr_tau_iff s s').mp htr
        obtain ⟨hτ, hRmid⟩ := hReachReady s c m hR
        have hmin : min (E.checkKind s m) KMax = 2 := by rw [hkind]; omega
        have hstep : M.toProcessGraph.lts.Tr (readyCfg s m) .tau
            (.commitClearState,
              mk6 (trNat (E.checkNext s m) ++ [.cons]) [] [] [] (trNat s) (trNat m)) :=
          ⟨⟨.ready ⟨min (E.checkKind s m) KMax, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩,
              .tau, .nop, .commitClearState⟩, ⟨rfl, Or.inr (Or.inl ⟨hmin, rfl, rfl⟩)⟩,
            rfl, rfl, rfl, rfl⟩
        exact ⟨_, readyCfg s m, hτ, .of_tr _ hstep, hRmid,
          Or.inr (Or.inr (Or.inl ⟨0, trivial, hnext ▸ hCommit_ds (E.checkNext s m) _ _⟩))⟩
      | act a =>
        obtain ⟨m, hkind, hnext⟩ := (E.tr_act_iff s a s').mp htr
        obtain ⟨hτ, hRmid⟩ := hReachReady s c m hR
        have hlt : (E.actEquiv a).val + 3 ≤ KMax := by
          have := (E.actEquiv a).isLt; omega
        have hmin : min (E.checkKind s m) KMax = (E.actEquiv a).val + 3 := by
          rw [hkind]; exact Nat.min_eq_left hlt
        have hstep : M.toProcessGraph.lts.Tr (readyCfg s m) (.act a)
            (.commitClearState,
              mk6 (trNat (E.checkNext s m) ++ [.cons]) [] [] [] (trNat s) (trNat m)) :=
          ⟨⟨.ready ⟨min (E.checkKind s m) KMax, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩,
              .act a, .nop, .commitClearState⟩,
            ⟨rfl, Or.inr (Or.inr ⟨a, hmin, rfl, rfl⟩)⟩, rfl, rfl, rfl, rfl⟩
        exact ⟨_, readyCfg s m, hτ, .of_tr _ hstep, hRmid,
          Or.inr (Or.inr (Or.inl ⟨0, trivial, hnext ▸ hCommit_ds (E.checkNext s m) _ _⟩))⟩
    · -- Backward step
      intro s c hR a c' htr
      rcases hR with ⟨n, rfl⟩ | ⟨n, rfl⟩ | ⟨n, hdetc, hds⟩ | ⟨n, hdetc, hds⟩
      · -- `c = hubCfg s n`
        rcases htr with ⟨⟨uSrc, uAct, uOp, uDst⟩, hu, hsrc, hact, hdst, hst⟩
        rcases c' with ⟨s', st'⟩
        dsimp only [hubCfg] at hsrc hact hdst hst
        subst uSrc uAct uDst
        simp only [M, Set.mem_ofPred_eq, TransRel] at hu
        rcases hu with ⟨rfl, ⟨hop, rfl⟩ | ⟨hop, rfl⟩ | ⟨hop, rfl⟩ | ⟨hop, rfl⟩ | ⟨hop, rfl⟩ |
          ⟨hop, rfl⟩⟩
        · -- push 5 .bit1
          rw [hop, stepStacks_push_iff, update_mk6_5] at hst; subst st'
          obtain ⟨m, hm⟩ := exists_trNat_cons_bit1 n
          exact ⟨s, s, .refl _ _, .refl_tau _ _, Or.inl ⟨n, rfl⟩,
            Or.inl ⟨m, by dsimp only [hubCfg, mk6]; rw [hm]⟩⟩
        · -- pop 5 .bit0
          rw [hop] at hst; rcases hst with ⟨r, hr, rfl⟩; rw [update_mk6_5]
          obtain ⟨_, m, hm⟩ := exists_trNat_of_cons hr
          exact ⟨s, s, .refl _ _, .refl_tau _ _, Or.inl ⟨n, rfl⟩, Or.inl ⟨m, by simp [hubCfg, hm]⟩⟩
        · -- pop 5 .bit1
          rw [hop] at hst; rcases hst with ⟨r, hr, rfl⟩; rw [update_mk6_5]
          obtain ⟨_, m, hm⟩ := exists_trNat_of_cons hr
          exact ⟨s, s, .refl _ _, .refl_tau _ _, Or.inl ⟨n, rfl⟩, Or.inl ⟨m, by simp [hubCfg, hm]⟩⟩
        · -- pop 5 .bit0 → hubPush0 .bit0
          rw [hop] at hst; rcases hst with ⟨r, hr, rfl⟩; dsimp only [mk6] at hr; rw [update_mk6_5]
          have hne : trNat n ≠ [] := by rw [hr]; simp
          obtain ⟨m, hm⟩ := exists_trNat_cons_bit0 hne
          have h1 : DS (.hubPush0 .bit0, mk6 [] [] [] [] (trNat s) r)
              (.hubPush0Done, mk6 [] [] [] [] (trNat s) (trNat n)) :=
            hDetStep trivial ⟨rfl, rfl, rfl⟩
              (by rw [stepStacks_push_iff, update_mk6_5, hr]; rfl)
          have h2 : DS (.hubPush0Done, mk6 [] [] [] [] (trNat s) (trNat n)) (hubCfg s m) :=
            hDetStep trivial ⟨rfl, rfl, rfl⟩
              (by rw [stepStacks_push_iff, update_mk6_5, ← hm]; rfl)
          exact ⟨s, s, .refl _ _, .refl_tau _ _, Or.inl ⟨n, rfl⟩,
            Or.inr (Or.inr (Or.inl ⟨m, trivial, h1.trans h2⟩))⟩
        · -- pop 5 .bit1 → hubPush0 .bit1
          rw [hop] at hst; rcases hst with ⟨r, hr, rfl⟩; dsimp only [mk6] at hr; rw [update_mk6_5]
          have hne : trNat n ≠ [] := by rw [hr]; simp
          obtain ⟨m, hm⟩ := exists_trNat_cons_bit0 hne
          have h1 : DS (.hubPush0 .bit1, mk6 [] [] [] [] (trNat s) r)
              (.hubPush0Done, mk6 [] [] [] [] (trNat s) (trNat n)) :=
            hDetStep trivial ⟨rfl, rfl, rfl⟩
              (by rw [stepStacks_push_iff, update_mk6_5, hr]; rfl)
          have h2 : DS (.hubPush0Done, mk6 [] [] [] [] (trNat s) (trNat n)) (hubCfg s m) :=
            hDetStep trivial ⟨rfl, rfl, rfl⟩
              (by rw [stepStacks_push_iff, update_mk6_5, ← hm]; rfl)
          exact ⟨s, s, .refl _ _, .refl_tau _ _, Or.inl ⟨n, rfl⟩,
            Or.inr (Or.inr (Or.inl ⟨m, trivial, h1.trans h2⟩))⟩
        · -- push 0 .cons → prepCntMove
          rw [hop, stepStacks_push_iff, update_mk6_0] at hst; subst st'
          exact ⟨s, s, .refl _ _, .refl_tau _ _, Or.inl ⟨n, rfl⟩,
            Or.inr (Or.inr (Or.inr ⟨n, trivial, hEval_ds s n⟩))⟩
      · -- `c = readyCfg s n`
        rcases htr with ⟨⟨uSrc, uAct, uOp, uDst⟩, hu, hsrc, hact, hdst, hst⟩
        rcases c' with ⟨s', st'⟩
        dsimp only [readyCfg] at hsrc hact hdst hst
        subst uSrc uAct uDst
        simp only [M, Set.mem_ofPred_eq, TransRel] at hu
        rcases hu with ⟨hop, ⟨rfl, rfl⟩ | ⟨hmin, rfl, rfl⟩ | ⟨actA, hmin, rfl, rfl⟩⟩
        · -- abort
          rw [hop] at hst; subst st'
          exact ⟨s, s, .refl _ _, .refl_tau _ _, Or.inr (Or.inl ⟨n, rfl⟩),
            Or.inr (Or.inr (Or.inl ⟨n, trivial, hAbort_ds s n _⟩))⟩
        · -- commit τ
          rw [hop] at hst; subst st'
          have hkind : E.checkKind s n = 2 := by omega
          have hEtr : E.Tr s .tau (E.checkNext s n) := (E.tr_tau_iff s _).mpr ⟨n, hkind, rfl⟩
          exact ⟨E.checkNext s n, s, .refl _ _, .of_tr _ hEtr, Or.inr (Or.inl ⟨n, rfl⟩),
            Or.inr (Or.inr (Or.inl ⟨0, trivial, hCommit_ds (E.checkNext s n) _ _⟩))⟩
        · -- commit visible action `actA`
          rw [hop] at hst; subst st'
          have hlt : (E.actEquiv actA).val + 3 < KMax := by
            have := (E.actEquiv actA).isLt; omega
          have hkind : E.checkKind s n = (E.actEquiv actA).val + 3 := by omega
          have hEtr : E.Tr s (.act actA) (E.checkNext s n) :=
            (E.tr_act_iff s actA _).mpr ⟨n, hkind, rfl⟩
          exact ⟨E.checkNext s n, s, .refl _ _, .of_tr _ hEtr, Or.inr (Or.inl ⟨n, rfl⟩),
            Or.inr (Or.inr (Or.inl ⟨0, trivial, hCommit_ds (E.checkNext s n) _ _⟩))⟩
      · -- `isDet c.1 ∧ DS c (hubCfg s n)`
        obtain ⟨rfl, hds'⟩ := DetSteps.step_inv hDet hdetc id hds htr
        refine ⟨s, s, .refl _ _, .refl_tau _ _, Or.inr (Or.inr (Or.inl ⟨n, hdetc, hds⟩)), ?_⟩
        cases hds' with
        | refl => exact Or.inl ⟨n, rfl⟩
        | step hd' h1 hrest => exact Or.inr (Or.inr (Or.inl ⟨n, hd', .step hd' h1 hrest⟩))
      · -- `isDet c.1 ∧ DS c (readyCfg s n)`
        obtain ⟨rfl, hds'⟩ := DetSteps.step_inv hDet hdetc id hds htr
        refine ⟨s, s, .refl _ _, .refl_tau _ _, Or.inr (Or.inr (Or.inr ⟨n, hdetc, hds⟩)), ?_⟩
        cases hds' with
        | refl => exact Or.inr (Or.inl ⟨n, rfl⟩)
        | step hd' h1 hrest => exact Or.inr (Or.inr (Or.inr ⟨n, hd', .step hd' h1 hrest⟩))
    · -- Forward termination
      intro s c hR hterm
      obtain ⟨m, hkind⟩ := (E.term_iff s).mp hterm
      obtain ⟨hτ, _⟩ := hReachReady s c m hR
      have hmin : min (E.checkKind s m) KMax = 1 := by rw [hkind]; omega
      exact ⟨readyCfg s m, hτ, hmin⟩
    · -- Backward termination
      intro s c hR hterm
      rcases hR with ⟨n, rfl⟩ | ⟨n, rfl⟩ | ⟨n, hdetc, _⟩ | ⟨n, hdetc, _⟩
      · exact False.elim hterm
      · have hmin : min (E.checkKind s n) KMax = 1 := hterm
        have hkind : E.checkKind s n = 1 := by omega
        exact ⟨s, .refl _ _, (E.term_iff s).mpr ⟨n, hkind⟩⟩
      · rcases c with ⟨cs, cst⟩
        cases cs <;> first | exact False.elim hterm | exact False.elim hdetc
      · rcases c with ⟨cs, cst⟩
        cases cs <;> first | exact False.elim hterm | exact False.elim hdetc
    · -- Initial states related
      exact Or.inr (Or.inr (Or.inl ⟨0, trivial, hInit_ds⟩))
  exact IsExecutable.of_branchingBisim hBisim M.isExecutable

end EffectiveProcessGraph

end Papers.arxiv_2502_08345
