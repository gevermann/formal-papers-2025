module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Kappé, "On Propositional Program
   Equivalence (extended abstract)", arXiv:2507.07480, https://arxiv.org/abs/2507.07480.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Pi
public import Papers.arxiv_2507_07480.MatrixKleene

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Basic

/-!
# Finite Guarded-String Automata and the KAT Round-Trip Theorem

This module constructs finite guarded-string automata (`FinGSA`) with matrix values in `KATQuot`,
proves pure-test epsilon elimination via matrix denesting, and establishes the Kozen–Smith
round-trip theorem (`main.tex:354`).

## Main definitions

- `FinAtom`, `atomBExp`, `atomKAT`: Finite Boolean atoms and their embedding into `KATQuot`.
- `FinGSA`, `FinGSA.val`, `FinGSA.lang`: Finite automata on guarded strings, their algebraic
  matrix values, and their accepted guarded languages.
- `epsElim`: Pure-test epsilon elimination absorbing a test transition matrix into a `FinGSA`.
- `KATState`, `ofKATExp`: Inductive guarded-string automaton construction from `KATExp`.

## Main results

- `sum_atomKAT`, `atomKAT_mul_ne`, `ofTest_eq_sum_atomKAT`: Finite Boolean expansion in `KATQuot`.
- `FinGSA.val_guardLang_eq_lang`: The guarded language of `M.val` coincides with `M.lang`.
- `ofKATExp_val`: Kozen–Smith round-trip theorem (`main.tex:354`):
  `(ofKATExp e).val = KATQuot.mk e`.
-/

public section

namespace Papers.arxiv_2507_07480

open scoped Computability BigOperators

universe u v w

/-! ## Finite Boolean atoms and Boolean expansion in `KATQuot` -/

/-- Boolean valuation representation of an atom over `T` (`T → Bool`). -/
abbrev FinAtom (T : Type u) : Type u := T → Bool

/-- Convert a Boolean valuation `α : FinAtom T` to an `Atom T` (`Set T`). -/
def FinAtom.toAtom {T : Type u} (α : FinAtom T) : Atom T :=
  {t | α t = true}

@[simp] theorem FinAtom.mem_toAtom {T : Type u} (α : FinAtom T) (t : T) :
    t ∈ α.toAtom ↔ α t = true := Iff.rfl

/-- Convert any `Atom T` back to a `FinAtom T`. -/
noncomputable def FinAtom.ofAtom {T : Type u} (α : Atom T) : FinAtom T :=
  fun t ↦ @decide (t ∈ α) (Classical.propDecidable _)

@[simp] theorem FinAtom.toAtom_ofAtom {T : Type u} (α : Atom T) :
    (FinAtom.ofAtom α).toAtom = α := by
  ext t
  simp [FinAtom.toAtom, FinAtom.ofAtom]

@[simp] theorem FinAtom.ofAtom_toAtom {T : Type u} (α : FinAtom T) :
    FinAtom.ofAtom α.toAtom = α := by
  funext t
  cases h : α t <;> simp [FinAtom.toAtom, FinAtom.ofAtom, h]

/-- `FinAtom.toAtom` is injective. -/
theorem FinAtom.toAtom_injective {T : Type u} :
    Function.Injective (FinAtom.toAtom (T := T)) := by
  intro α β h
  have h' := congrArg FinAtom.ofAtom h
  simpa using h'

/-- Conjunction of literals for a `Fin n`-indexed family of primitive tests and truth values. -/
def finAtomBExpFun {T : Type u} : ∀ {n : ℕ}, (Fin n → T) → (Fin n → Bool) → BExp T
  | 0, _, _ => .one
  | _ + 1, g, f =>
    (if f 0 then BExp.prim (g 0) else (BExp.prim (g 0)).not).and
      (finAtomBExpFun (fun i ↦ g i.succ) (fun i ↦ f i.succ))

/-- Canonical Boolean test expression representing a finite atom `α : FinAtom T`. -/
noncomputable def atomBExp {T : Type u} [Fintype T] (α : FinAtom T) : BExp T :=
  finAtomBExpFun (Fintype.equivFin T).symm (fun i ↦ α ((Fintype.equivFin T).symm i))

/-- Image of a finite atom `α : FinAtom T` inside `KATQuot T A`. -/
noncomputable def atomKAT {T : Type u} {A : Type v} [Fintype T] (α : FinAtom T) : KATQuot T A :=
  KATQuot.ofTest (atomBExp α)

private theorem finAtomBExpFun_evalAtom {T : Type u} :
    ∀ {n : ℕ} (g : Fin n → T) (f : Fin n → Bool) (β : Atom T),
      (finAtomBExpFun g f).evalAtom β ↔ ∀ i, (g i ∈ β ↔ f i = true)
  | 0, _, _, _ => by
    simp [finAtomBExpFun]
  | n + 1, g, f, β => by
    change ((if f 0 then BExp.prim (g 0) else (BExp.prim (g 0)).not).and
      (finAtomBExpFun (fun i ↦ g i.succ) (fun i ↦ f i.succ))).evalAtom β ↔ _
    rw [BExp.evalAtom_and, finAtomBExpFun_evalAtom]
    constructor
    · rintro ⟨h0, hrest⟩ i
      refine Fin.cases ?_ hrest i
      cases hf0 : f 0
      · simp only [hf0, Bool.false_eq_true, ↓reduceIte, BExp.evalAtom_not,
          BExp.evalAtom_prim, iff_false] at h0 ⊢
        exact h0
      · simp only [hf0, ↓reduceIte, BExp.evalAtom_prim, iff_true] at h0 ⊢
        exact h0
    · intro hall
      refine ⟨?_, fun i ↦ hall i.succ⟩
      have h0 := hall 0
      cases hf0 : f 0
      · simp only [hf0, Bool.false_eq_true, ↓reduceIte, BExp.evalAtom_not,
          BExp.evalAtom_prim, iff_false] at h0 ⊢
        exact h0
      · simp only [hf0, ↓reduceIte, BExp.evalAtom_prim, iff_true] at h0 ⊢
        exact h0

/-- `atomBExp α` holds at an atom `β` iff `β = α.toAtom`. -/
theorem atomBExp_evalAtom {T : Type u} [Fintype T] (α : FinAtom T) (β : Atom T) :
    (atomBExp α).evalAtom β ↔ β = α.toAtom := by
  unfold atomBExp
  rw [finAtomBExpFun_evalAtom]
  constructor
  · intro h
    ext t
    have ht := h (Fintype.equivFin T t)
    simpa [FinAtom.toAtom] using ht
  · rintro rfl i
    simp [FinAtom.toAtom]

private theorem sum_finAtomBExpFun {T : Type u} {A : Type v} :
    ∀ {n : ℕ} (g : Fin n → T),
      ∑ f : Fin n → Bool, (KATQuot.ofTest (finAtomBExpFun g f) : KATQuot T A) = 1
  | 0, _ => by
    have huniq : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext f
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      funext i
      exact Fin.elim0 i
    rw [huniq, Finset.sum_singleton]
    rfl
  | n + 1, g => by
    let e : (Fin (n + 1) → Bool) ≃ Bool × (Fin n → Bool) :=
      { toFun := fun f ↦ (f 0, fun i ↦ f i.succ)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun f ↦ by
          funext i
          refine Fin.cases rfl (fun _ ↦ rfl) i
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    have hstep : ∀ (b : Bool) (f' : Fin n → Bool),
        (KATQuot.ofTest (finAtomBExpFun g (e.symm (b, f'))) : KATQuot T A) =
          KATQuot.ofTest (if b then BExp.prim (g 0) else (BExp.prim (g 0)).not) *
            KATQuot.ofTest (finAtomBExpFun (fun i ↦ g i.succ) f') := by
      intro b f'
      change KATQuot.ofTest
        ((if b then BExp.prim (g 0) else (BExp.prim (g 0)).not).and
          (finAtomBExpFun (fun i ↦ g i.succ) f')) = _
      exact KATQuot.ofTest_and _ _
    simp only [hstep, ← Finset.mul_sum, sum_finAtomBExpFun (fun i ↦ g i.succ), mul_one]
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    exact KATQuot.ofTest_add_not (BExp.prim (g 0))

/-- The finite atoms form a partition of unity `∑ α, atomKAT α = 1` in `KATQuot T A`. -/
theorem sum_atomKAT {T : Type u} {A : Type v} [Fintype T] [DecidableEq T] :
    ∑ α : FinAtom T, (atomKAT α : KATQuot T A) = 1 := by
  let e : (Fin (Fintype.card T) → Bool) ≃ FinAtom T :=
    { toFun := fun f t ↦ f (Fintype.equivFin T t)
      invFun := fun α i ↦ α ((Fintype.equivFin T).symm i)
      left_inv := fun f ↦ by funext i; simp
      right_inv := fun α ↦ by funext t; simp }
  rw [← Equiv.sum_comp e]
  have hcongr : ∀ f : Fin (Fintype.card T) → Bool,
      (atomKAT (e f) : KATQuot T A) =
        KATQuot.ofTest (finAtomBExpFun (Fintype.equivFin T).symm f) := by
    intro f
    simp [atomKAT, atomBExp, e]
  simp only [hcongr]
  exact sum_finAtomBExpFun (Fintype.equivFin T).symm

private theorem finAtomBExpFun_mul_prim {T : Type u} {A : Type v} :
    ∀ {n : ℕ} (g : Fin n → T) (f : Fin n → Bool) (i : Fin n),
      (KATQuot.ofTest (finAtomBExpFun g f) : KATQuot T A) *
        KATQuot.ofTest (BExp.prim (g i)) =
          if f i then KATQuot.ofTest (finAtomBExpFun g f) else 0
  | 0, _, _, i => Fin.elim0 i
  | n + 1, g, f, i => by
    refine Fin.cases ?_ ?_ i
    · change KATQuot.ofTest
        ((if f 0 then BExp.prim (g 0) else (BExp.prim (g 0)).not).and
          (finAtomBExpFun (fun j ↦ g j.succ) (fun j ↦ f j.succ))) * _ = _
      rw [KATQuot.ofTest_and, mul_assoc,
        KATQuot.ofTest_mul_comm (finAtomBExpFun _ _) (.prim (g 0)), ← mul_assoc]
      cases hf0 : f 0
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [KATQuot.ofTest_not_mul, zero_mul]
      · simp only [↓reduceIte]
        rw [KATQuot.ofTest_mul_self]
        change KATQuot.ofTest (BExp.prim (g 0)) *
            KATQuot.ofTest (finAtomBExpFun (fun j ↦ g j.succ) (fun j ↦ f j.succ)) =
          KATQuot.ofTest ((if f 0 then BExp.prim (g 0) else (BExp.prim (g 0)).not).and
            (finAtomBExpFun (fun j ↦ g j.succ) (fun j ↦ f j.succ)))
        rw [hf0]
        exact (KATQuot.ofTest_and _ _).symm
    · intro i'
      change KATQuot.ofTest
        ((if f 0 then BExp.prim (g 0) else (BExp.prim (g 0)).not).and
          (finAtomBExpFun (fun j ↦ g j.succ) (fun j ↦ f j.succ))) * _ = _
      rw [KATQuot.ofTest_and, mul_assoc,
        finAtomBExpFun_mul_prim (fun j ↦ g j.succ) (fun j ↦ f j.succ) i']
      cases hfi : f i'.succ
      · simp
      · simp only [↓reduceIte]
        exact (KATQuot.ofTest_and _ _).symm

/-- Multiplying `atomKAT α` by any Boolean test `b` projects onto `b.evalAtom α.toAtom`. -/
theorem atomKAT_mul_ofTest {T : Type u} {A : Type v} [Fintype T]
    (α : FinAtom T) (b : BExp T) :
    (atomKAT α : KATQuot T A) * KATQuot.ofTest b =
      if @decide (b.evalAtom α.toAtom) (Classical.propDecidable _) then atomKAT α else 0 := by
  induction b with
  | zero => simp
  | one => simp
  | prim t =>
    have h := finAtomBExpFun_mul_prim (A := A)
      (Fintype.equivFin T).symm (fun i ↦ α ((Fintype.equivFin T).symm i))
      (Fintype.equivFin T t)
    simp only [Equiv.symm_apply_apply] at h
    have h' : (atomKAT α : KATQuot T A) * KATQuot.ofTest (.prim t) =
        if α t then atomKAT α else 0 := h
    rw [h']
    cases hαt : α t <;> simp [FinAtom.mem_toAtom, hαt]
  | or b c ihb ihc =>
    rw [KATQuot.ofTest_or, mul_add, ihb, ihc]
    by_cases hb : b.evalAtom α.toAtom <;> by_cases hc : c.evalAtom α.toAtom <;>
      simp [hb, hc, add_eq_sup]
  | and b c ihb ihc =>
    rw [KATQuot.ofTest_and, ← mul_assoc, ihb]
    by_cases hb : b.evalAtom α.toAtom
    · simp only [hb, decide_true, ↓reduceIte, ihc]
      by_cases hc : c.evalAtom α.toAtom <;> simp [hb, hc]
    · simp [hb]
  | not b ihb =>
    have hsum : (atomKAT α : KATQuot T A) * KATQuot.ofTest b +
        atomKAT α * KATQuot.ofTest b.not = atomKAT α := by
      rw [← mul_add, KATQuot.ofTest_add_not, mul_one]
    by_cases hb : b.evalAtom α.toAtom
    · have h0 : (atomKAT α : KATQuot T A) * KATQuot.ofTest b.not = 0 := by
        calc
          (atomKAT α : KATQuot T A) * KATQuot.ofTest b.not
            = (atomKAT α * KATQuot.ofTest b) * KATQuot.ofTest b.not := by
              rw [ihb]; simp [hb]
          _ = atomKAT α * (KATQuot.ofTest b * KATQuot.ofTest b.not) := mul_assoc _ _ _
          _ = 0 := by rw [KATQuot.ofTest_mul_not, mul_zero]
      simp [hb, h0]
    · rw [ihb] at hsum
      simp only [hb, decide_false, Bool.false_eq_true, ↓reduceIte, zero_add] at hsum
      simp [hb, hsum]

/-- Idempotence of finite atoms in `KATQuot T A`. -/
theorem atomKAT_mul_self {T : Type u} {A : Type v} [Fintype T] (α : FinAtom T) :
    (atomKAT α : KATQuot T A) * atomKAT α = atomKAT α :=
  KATQuot.ofTest_mul_self (atomBExp α)

/-- Orthogonality of distinct finite atoms in `KATQuot T A`. -/
theorem atomKAT_mul_ne {T : Type u} {A : Type v} [Fintype T] {α β : FinAtom T} (h : α ≠ β) :
    (atomKAT α : KATQuot T A) * atomKAT β = 0 := by
  change atomKAT α * KATQuot.ofTest (atomBExp β) = 0
  rw [atomKAT_mul_ofTest]
  have hne : ¬ (atomBExp β).evalAtom α.toAtom := by
    rw [atomBExp_evalAtom]
    intro heq
    exact h (FinAtom.toAtom_injective heq)
  simp [hne]

/-- Boolean expansion in `KATQuot T A`: every test equals the sum of its satisfying atoms. -/
theorem ofTest_eq_sum_atomKAT {T : Type u} {A : Type v} [Fintype T] [DecidableEq T] (b : BExp T) :
    (KATQuot.ofTest b : KATQuot T A) =
      ∑ α : FinAtom T,
        if @decide (b.evalAtom α.toAtom) (Classical.propDecidable _) then atomKAT α else 0 := by
  calc
    (KATQuot.ofTest b : KATQuot T A)
      = 1 * KATQuot.ofTest b := (one_mul _).symm
    _ = (∑ α : FinAtom T, (atomKAT α : KATQuot T A)) * KATQuot.ofTest b := by rw [sum_atomKAT]
    _ = ∑ α : FinAtom T, atomKAT α * KATQuot.ofTest b := Finset.sum_mul _ _ _
    _ = ∑ α : FinAtom T,
          if @decide (b.evalAtom α.toAtom) (Classical.propDecidable _) then atomKAT α else 0 := by
        refine Finset.sum_congr rfl fun α _ ↦ atomKAT_mul_ofTest α b

/-- Finite sum of identical elements in an idempotent semiring collapses to an existential `if`. -/
theorem sum_ite_const_idem {ι K : Type*} [IdemSemiring K]
    (s : Finset ι) (p : ι → Bool) (x : K) :
    ∑ i ∈ s, (if p i then x else 0) = if ∃ i ∈ s, p i = true then x else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ih]
    by_cases hpa : p a = true
    · by_cases hex : ∃ i ∈ s, p i = true
      · simp [hpa, hex, add_eq_sup]
      · simp [hpa, hex]
    · have hpa' : p a = false := Bool.eq_false_iff.mpr hpa
      by_cases hex : ∃ i ∈ s, p i = true
      · simp [hpa', hex]
      · simp [hpa', hex]

/-! ## Finite automata on guarded strings and their Kleene-algebraic matrix values -/

/-- A finite nondeterministic automaton on guarded strings with Boolean start, transition, and
acceptance predicates. -/
@[ext]
structure FinGSA (T : Type u) (A : Type v) (Q : Type w) where
  /-- Initial states. -/
  start : Q → Bool
  /-- Action transitions `q —(α|p)→ q'`. -/
  step : Q → FinAtom T → A → Q → Bool
  /-- Acceptance `q ⇓ α`. -/
  accept : Q → FinAtom T → Bool

/-- Underlying `GSAutomaton` of a `FinGSA`. -/
noncomputable def FinGSA.toGSAutomaton {T : Type u} {A : Type v} {Q : Type w}
    (M : FinGSA T A Q) : GSAutomaton T A Q where
  step q α p q' := M.step q (FinAtom.ofAtom α) p q' = true
  accept q α := M.accept q (FinAtom.ofAtom α) = true

/-- Step predicate of `M.toGSAutomaton`. -/
theorem FinGSA.toGSAutomaton_step {T : Type u} {A : Type v} {Q : Type w}
    (M : FinGSA T A Q) (q : Q) (α : Atom T) (p : A) (q' : Q) :
    M.toGSAutomaton.step q α p q' ↔ M.step q (FinAtom.ofAtom α) p q' = true := Iff.rfl

/-- Acceptance predicate of `M.toGSAutomaton`. -/
theorem FinGSA.toGSAutomaton_accept {T : Type u} {A : Type v} {Q : Type w}
    (M : FinGSA T A Q) (q : Q) (α : Atom T) :
    M.toGSAutomaton.accept q α ↔ M.accept q (FinAtom.ofAtom α) = true := Iff.rfl

/-- The guarded language accepted by a `FinGSA` from any of its start states. -/
noncomputable def FinGSA.lang {T : Type u} {A : Type v} {Q : Type w}
    (M : FinGSA T A Q) : GuardedLang T A :=
  {w | ∃ q, M.start q = true ∧ w ∈ M.toGSAutomaton.lang q}

/-- Membership characterization for `FinGSA.lang`. -/
theorem FinGSA.mem_lang {T : Type u} {A : Type v} {Q : Type w}
    (M : FinGSA T A Q) (w : GuardedString T A) :
    w ∈ M.lang ↔ ∃ q, M.start q = true ∧ w ∈ M.toGSAutomaton.lang q := Iff.rfl

/-- Start vector of a `FinGSA` in `KATQuot T A`. -/
def FinGSA.startVec {T : Type u} {A : Type v} {Q : Type w}
    (M : FinGSA T A Q) (q : Q) : KATQuot T A :=
  if M.start q then 1 else 0

/-- Unfolding equation for `FinGSA.startVec`. -/
theorem FinGSA.startVec_eq {T : Type u} {A : Type v} {Q : Type w}
    (M : FinGSA T A Q) (q : Q) :
    M.startVec q = if M.start q then 1 else 0 := by rfl

/-- Acceptance vector of a `FinGSA` in `KATQuot T A`. -/
noncomputable def FinGSA.acceptVec {T : Type u} {A : Type v} {Q : Type w}
    [Fintype T] [DecidableEq T] (M : FinGSA T A Q) (q : Q) : KATQuot T A :=
  ∑ α : FinAtom T, if M.accept q α then atomKAT α else 0

/-- Unfolding equation for `FinGSA.acceptVec`. -/
theorem FinGSA.acceptVec_eq {T : Type u} {A : Type v} {Q : Type w}
    [Fintype T] [DecidableEq T] (M : FinGSA T A Q) (q : Q) :
    M.acceptVec q = ∑ α : FinAtom T, if M.accept q α then atomKAT α else 0 := by rfl

/-- Transition matrix of a `FinGSA` in `KATQuot T A`. -/
noncomputable def FinGSA.transMat {T : Type u} {A : Type v} {Q : Type w}
    [Fintype T] [DecidableEq T] [Fintype A] (M : FinGSA T A Q) : Matrix Q Q (KATQuot T A) :=
  fun q q' ↦ ∑ α : FinAtom T, ∑ p : A,
    if M.step q α p q' then atomKAT α * KATQuot.ofAct p else 0

/-- Unfolding equation for `FinGSA.transMat`. -/
theorem FinGSA.transMat_eq {T : Type u} {A : Type v} {Q : Type w}
    [Fintype T] [DecidableEq T] [Fintype A] (M : FinGSA T A Q) (q q' : Q) :
    M.transMat q q' = ∑ α : FinAtom T, ∑ p : A,
      if M.step q α p q' then atomKAT α * KATQuot.ofAct p else 0 := by rfl

/-- Algebraic value `uᵀ · M∗ · v` of a `FinGSA` in `KATQuot T A` (`main.tex:353-354`). -/
noncomputable def FinGSA.val {T : Type u} {A : Type v} {Q : Type w}
    [Fintype T] [DecidableEq T] [Fintype A] [Fintype Q] (M : FinGSA T A Q) : KATQuot T A :=
  ∑ q : Q, ∑ q' : Q, M.startVec q * matrixStar M.transMat q q' * M.acceptVec q'

/-- Unfolding equation for `FinGSA.val`. -/
theorem FinGSA.val_eq {T : Type u} {A : Type v} {Q : Type w}
    [Fintype T] [DecidableEq T] [Fintype A] [Fintype Q] (M : FinGSA T A Q) :
    M.val = ∑ q : Q, ∑ q' : Q, M.startVec q * matrixStar M.transMat q q' * M.acceptVec q' := by
  rfl

/-- `FinGSA.val` expressed via `linearSystemSol`. -/
theorem FinGSA.val_eq_sum_linearSystemSol {T : Type u} {A : Type v} {Q : Type w}
    [Fintype T] [DecidableEq T] [Fintype A] [Fintype Q] (M : FinGSA T A Q) :
    M.val = ∑ q : Q, M.startVec q * linearSystemSol M.transMat M.acceptVec q := by
  simp only [FinGSA.val, linearSystemSol_eq]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q' _ ↦ mul_assoc _ _ _

/-- Guarded language of `atomKAT α`. -/
theorem atomKAT_guardLang {T : Type u} {A : Type v} [Fintype T] (α : FinAtom T) :
    (atomKAT α : KATQuot T A).guardLang = {GuardedString.single α.toAtom} := by
  ext w
  rw [atomKAT]
  change w ∈ (KATQuot.mk (.test (atomBExp α))).guardLang ↔ _
  rw [KATQuot.guardLang_mk, guardLang_test, mem_guardLangBExp, Set.mem_singleton_iff]
  constructor
  · rintro ⟨β, hβ, rfl⟩
    rw [atomBExp_evalAtom] at hβ
    rw [hβ]
  · rintro rfl
    exact ⟨α.toAtom, (atomBExp_evalAtom α α.toAtom).mpr rfl, rfl⟩

private theorem finset_sum_guardLang {ι : Type*} {T : Type u} {A : Type v}
    (s : Finset ι) (f : ι → KATQuot T A) :
    (∑ i ∈ s, f i).guardLang = ⋃ i ∈ s, (f i).guardLang := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, KATQuot.guardLang_add, ih, Finset.set_biUnion_insert]

/-- Guarded language of `M.acceptVec q`. -/
theorem FinGSA.acceptVec_guardLang {T : Type u} {A : Type v} {Q : Type w}
    [Fintype T] [DecidableEq T] (M : FinGSA T A Q) (q : Q) :
    (M.acceptVec q).guardLang =
      {w | ∃ α : FinAtom T, M.accept q α = true ∧ w = GuardedString.single α.toAtom} := by
  rw [FinGSA.acceptVec, finset_sum_guardLang]
  ext w
  simp only [Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨α, hα⟩
    cases hacc : M.accept q α
    · simp [hacc] at hα
    · simp only [hacc, ↓reduceIte, atomKAT_guardLang, Set.mem_singleton_iff] at hα
      exact ⟨α, hacc, hα⟩
  · rintro ⟨α, hacc, rfl⟩
    refine ⟨α, ?_⟩
    simp [hacc, atomKAT_guardLang]

/-- Guarded language of `M.transMat q q'`. -/
theorem FinGSA.transMat_guardLang {T : Type u} {A : Type v} {Q : Type w}
    [Fintype T] [DecidableEq T] [Fintype A] (M : FinGSA T A Q) (q q' : Q) :
    (M.transMat q q').guardLang =
      {w | ∃ (α : FinAtom T) (p : A) (β : Atom T),
        M.step q α p q' = true ∧ w = GuardedString.step α.toAtom p β} := by
  rw [FinGSA.transMat, finset_sum_guardLang]
  ext w
  simp only [Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and, finset_sum_guardLang,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨α, p, h⟩
    cases hst : M.step q α p q'
    · simp [hst] at h
    · simp only [hst, ↓reduceIte, KATQuot.guardLang_mul, atomKAT_guardLang, mem_fusion] at h
      rcases h with ⟨w₁, hw₁, w₂, hw₂, hlast, rfl⟩
      rw [Set.mem_singleton_iff] at hw₁
      subst hw₁
      change w₂ ∈ (KATQuot.mk (.act p)).guardLang at hw₂
      rw [KATQuot.guardLang_mk, guardLang_act] at hw₂
      rcases hw₂ with ⟨γ, β, rfl⟩
      simp only [GuardedString.last_single, GuardedString.head_step] at hlast
      subst hlast
      exact ⟨α, p, β, hst, GuardedString.single_concat (GuardedString.head_step α.toAtom p β).symm⟩
  · rintro ⟨α, p, β, hst, rfl⟩
    refine ⟨α, p, ?_⟩
    simp only [hst, ↓reduceIte, KATQuot.guardLang_mul, atomKAT_guardLang, mem_fusion]
    refine ⟨GuardedString.single α.toAtom, Set.mem_singleton _,
      GuardedString.step α.toAtom p β, ?_,
      by simp,
      (GuardedString.single_concat (GuardedString.head_step α.toAtom p β).symm).symm⟩
    change GuardedString.step α.toAtom p β ∈ (KATQuot.mk (.act p)).guardLang
    rw [KATQuot.guardLang_mk, guardLang_act]
    exact ⟨α.toAtom, β, rfl⟩

/-- The guarded language of `M.val` coincides with `M.lang`. -/
theorem FinGSA.val_guardLang_eq_lang {T : Type u} {A : Type v} {Q : Type w}
    [Fintype T] [DecidableEq T] [Fintype A] [Fintype Q] (M : FinGSA T A Q) :
    M.val.guardLang = M.lang := by
  let φ : KATQuot T A → GuardedLangAlg T A := fun x ↦ ⟨x.guardLang⟩
  have h0 : φ 0 = 0 := GuardedLangAlg.ext KATQuot.guardLang_zero
  have hadd : ∀ x y, φ (x + y) = φ x + φ y :=
    fun x y ↦ GuardedLangAlg.ext (KATQuot.guardLang_add x y)
  have hmul : ∀ x y, φ (x * y) = φ x * φ y :=
    fun x y ↦ GuardedLangAlg.ext (KATQuot.guardLang_mul x y)
  have hstar : ∀ x, φ (x∗) = (φ x)∗ :=
    fun x ↦ GuardedLangAlg.ext (KATQuot.guardLang_kstar x)
  let ML : Matrix Q Q (GuardedLangAlg T A) := fun r s ↦ φ (M.transMat r s)
  let dL : Q → GuardedLangAlg T A := fun q ↦ φ (M.acceptVec q)
  have hsol_eq : ∀ q, φ (linearSystemSol M.transMat M.acceptVec q) =
      linearSystemSol ML dL q := by
    intro q
    simp only [linearSystemSol_eq]
    have hsum : ∀ (s : Finset Q) (f : Q → KATQuot T A),
        φ (∑ k ∈ s, f k) = ∑ k ∈ s, φ (f k) := by
      intro s f
      classical
      induction s using Finset.induction_on with
      | empty => simp [h0]
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, ih]
    rw [hsum]
    refine Finset.sum_congr rfl fun q' _ ↦ ?_
    rw [hmul, matrixStar_map φ h0 hadd hmul hstar]
  have hstate : ∀ q, (linearSystemSol ML dL q).carrier = M.toGSAutomaton.lang q := by
    have hleast := linearSystem_leastSolution ML dL
    have hle : ∀ q, linearSystemSol ML dL q ≤ ⟨M.toGSAutomaton.lang q⟩ := by
      refine hleast.2 (fun q ↦ ⟨M.toGSAutomaton.lang q⟩) fun q ↦ ?_
      apply add_le
      · rw [GuardedLangAlg.le_iff]
        intro w hw
        change w ∈ (M.acceptVec q).guardLang at hw
        rw [FinGSA.acceptVec_guardLang] at hw
        rcases hw with ⟨α, hacc, rfl⟩
        rw [GSAutomaton.mem_lang_single, FinGSA.toGSAutomaton_accept]
        simpa using hacc
      · refine sum_le_of_forall_le Finset.univ fun q' _ ↦ ?_
        rw [GuardedLangAlg.le_iff]
        intro w hw
        change w ∈ fusion (M.transMat q q').guardLang (M.toGSAutomaton.lang q') at hw
        rw [mem_fusion] at hw
        rcases hw with ⟨w₁, hw₁, w₂, hw₂, hlast, rfl⟩
        rw [FinGSA.transMat_guardLang] at hw₁
        rcases hw₁ with ⟨α, p, β, hst, rfl⟩
        simp only [GuardedString.last_step] at hlast
        subst hlast
        have hcat : (GuardedString.step α.toAtom p w₂.head).concat w₂ =
            GuardedString.cons α.toAtom p w₂ :=
          (GuardedString.cons_eq_concat_step α.toAtom p w₂).symm
        rw [hcat, GSAutomaton.mem_lang_cons]
        refine ⟨q', ?_, hw₂⟩
        rw [FinGSA.toGSAutomaton_step]
        simpa using hst
    have hge : ∀ w q, w ∈ M.toGSAutomaton.lang q → w ∈ (linearSystemSol ML dL q).carrier := by
      intro w
      induction w using GuardedString.ind with
      | hsingle α =>
        intro q hmem
        rw [GSAutomaton.mem_lang_single, FinGSA.toGSAutomaton_accept] at hmem
        have hacc : GuardedString.single α ∈ (dL q).carrier := by
          change GuardedString.single α ∈ (M.acceptVec q).guardLang
          rw [FinGSA.acceptVec_guardLang]
          exact ⟨FinAtom.ofAtom α, hmem, by simp⟩
        have hd_le : dL q ≤ linearSystemSol ML dL q := by
          rw [← hleast.1 q, add_eq_sup]
          exact le_sup_left
        exact (GuardedLangAlg.le_iff.mp hd_le) hacc
      | hcons α p w ih =>
        intro q hmem
        rw [GSAutomaton.mem_lang_cons] at hmem
        rcases hmem with ⟨q', hst, hw⟩
        rw [FinGSA.toGSAutomaton_step] at hst
        have hw' := ih q' hw
        have hstep_mem : GuardedString.step α p w.head ∈ (ML q q').carrier := by
          change GuardedString.step α p w.head ∈ (M.transMat q q').guardLang
          rw [FinGSA.transMat_guardLang]
          exact ⟨FinAtom.ofAtom α, p, w.head, hst, by simp⟩
        have hcat : (GuardedString.step α p w.head).concat w =
            GuardedString.cons α p w :=
          (GuardedString.cons_eq_concat_step α p w).symm
        have hfus : GuardedString.cons α p w ∈
            (ML q q' * linearSystemSol ML dL q').carrier := by
          change GuardedString.cons α p w ∈
            fusion (ML q q').carrier (linearSystemSol ML dL q').carrier
          exact mem_fusion.mpr ⟨GuardedString.step α p w.head, hstep_mem, w, hw',
            GuardedString.last_step α p w.head, hcat.symm⟩
        have hterm_le : ML q q' * linearSystemSol ML dL q' ≤ linearSystemSol ML dL q := by
          calc
            ML q q' * linearSystemSol ML dL q'
              ≤ ∑ r : Q, ML q r * linearSystemSol ML dL r :=
                le_sum_of_mem (f := fun r ↦ ML q r * linearSystemSol ML dL r) (Finset.mem_univ q')
            _ ≤ dL q + ∑ r : Q, ML q r * linearSystemSol ML dL r := by
                rw [add_eq_sup]; exact le_sup_right
            _ = linearSystemSol ML dL q := hleast.1 q
        exact (GuardedLangAlg.le_iff.mp hterm_le) hfus
    intro q
    exact Set.Subset.antisymm (GuardedLangAlg.le_iff.mp (hle q)) (fun _ hw ↦ hge _ q hw)
  rw [FinGSA.val_eq_sum_linearSystemSol, finset_sum_guardLang]
  ext w
  simp only [Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and, FinGSA.mem_lang]
  constructor
  · rintro ⟨q, hq⟩
    cases hst : M.start q
    · simp [FinGSA.startVec, hst] at hq
    · simp only [FinGSA.startVec, hst, ↓reduceIte, one_mul] at hq
      have hq' : w ∈ (φ (linearSystemSol M.transMat M.acceptVec q)).carrier := hq
      rw [hsol_eq, hstate] at hq'
      exact ⟨q, hst, hq'⟩
  · rintro ⟨q, hst, hw⟩
    refine ⟨q, ?_⟩
    simp only [FinGSA.startVec, hst, ↓reduceIte, one_mul]
    change w ∈ (φ (linearSystemSol M.transMat M.acceptVec q)).carrier
    rw [hsol_eq, hstate]
    exact hw

/-! ## Pure-test epsilon elimination via matrix denesting -/

/-- Pure-test matrix associated to an epsilon-transition relation `eps : Q → FinAtom T → Q → Bool`.
-/
noncomputable def epsMat {T : Type u} {A : Type v} {Q : Type w} [Fintype T] [DecidableEq T]
    (eps : Q → FinAtom T → Q → Bool) : Matrix Q Q (KATQuot T A) :=
  fun q q' ↦ ∑ α : FinAtom T, if eps q α q' then atomKAT α else 0

/-- Reflexive-transitive closure of `eps · α ·` as a Boolean predicate. -/
noncomputable def epsReach {T : Type u} {Q : Type w}
    (eps : Q → FinAtom T → Q → Bool) (q : Q) (α : FinAtom T) (q' : Q) : Bool :=
  @decide (Relation.ReflTransGen (fun r s ↦ eps r α s = true) q q') (Classical.propDecidable _)

private theorem epsReach_eq_true {T : Type u} {Q : Type w}
    (eps : Q → FinAtom T → Q → Bool) (q : Q) (α : FinAtom T) (q' : Q) :
    epsReach eps q α q' = true ↔ Relation.ReflTransGen (fun r s ↦ eps r α s = true) q q' := by
  unfold epsReach
  simp

/-- The Kleene star of a pure-test matrix `epsMat eps` is the per-atom reachability matrix. -/
theorem matrixStar_epsMat {T : Type u} {A : Type v} {Q : Type w}
    [Fintype T] [DecidableEq T] [Fintype Q]
    (eps : Q → FinAtom T → Q → Bool) (q q' : Q) :
    matrixStar (epsMat (A := A) eps) q q' =
      ∑ α : FinAtom T, if epsReach eps q α q' then atomKAT α else 0 := by
  let R : Matrix Q Q (KATQuot T A) :=
    fun r s ↦ ∑ α : FinAtom T, if epsReach eps r α s then atomKAT α else 0
  change matrixStar (epsMat (A := A) eps) q q' = R q q'
  apply le_antisymm
  · refine matrixStar_le_of_mul_le_right (epsMat (A := A) eps) R ?_ ?_ q q'
    · intro r
      have hdiag : R r r = 1 := by
        simp only [R]
        have hall : ∀ α : FinAtom T, epsReach eps r α r = true :=
          fun α ↦ (epsReach_eq_true eps r α r).mpr .refl
        simp only [hall, ↓reduceIte]
        exact sum_atomKAT
      rw [hdiag]
    · intro r s
      rw [Matrix.mul_apply]
      refine sum_le_of_forall_le Finset.univ fun k _ ↦ ?_
      simp only [epsMat, R, Finset.sum_mul, Finset.mul_sum]
      refine sum_le_of_forall_le Finset.univ fun α _ ↦ ?_
      refine sum_le_of_forall_le Finset.univ fun β _ ↦ ?_
      by_cases hαβ : α = β
      · subst hαβ
        cases h1 : eps r α k <;> cases h2 : epsReach eps k α s
        · simp
        · simp
        · simp
        · simp only [↓reduceIte, atomKAT_mul_self]
          have hreach : epsReach eps r α s = true :=
            (epsReach_eq_true eps r α s).mpr
              (Relation.ReflTransGen.head h1 ((epsReach_eq_true eps k α s).mp h2))
          have hterm : (atomKAT α : KATQuot T A) =
              if epsReach eps r α s then atomKAT α else 0 := by simp [hreach]
          rw [hterm]
          exact le_sum_of_mem
            (f := fun γ : FinAtom T ↦ if epsReach eps r γ s then (atomKAT γ : KATQuot T A) else 0)
            (Finset.mem_univ α)
      · cases h1 : eps r β k <;> cases h2 : epsReach eps k α s
        · simp
        · simp
        · simp
        · simp [atomKAT_mul_ne (Ne.symm hαβ)]
  · refine sum_le_of_forall_le Finset.univ fun α _ ↦ ?_
    cases hreach : epsReach eps q α q'
    · simp
    · simp only [↓reduceIte]
      have hrt := (epsReach_eq_true eps q α q').mp hreach
      clear hreach
      induction hrt with
      | refl =>
        exact le_trans (KATQuot.ofTest_le_one (atomBExp α)) (one_le_matrixStar _ q)
      | @tail r s _ hstep ih =>
        have hE : (atomKAT α : KATQuot T A) ≤ epsMat eps r s := by
          have hterm : (atomKAT α : KATQuot T A) =
              if eps r α s then atomKAT α else 0 := by simp [hstep]
          rw [hterm]
          exact le_sum_of_mem
            (f := fun γ : FinAtom T ↦ if eps r γ s then (atomKAT γ : KATQuot T A) else 0)
            (Finset.mem_univ α)
        calc
          (atomKAT α : KATQuot T A) = atomKAT α * atomKAT α := (atomKAT_mul_self α).symm
          _ ≤ matrixStar (epsMat eps) q r * epsMat eps r s := mul_le_mul' ih hE
          _ ≤ ∑ k : Q, matrixStar (epsMat eps) q k * epsMat eps k s :=
              le_sum_of_mem
                (f := fun k ↦ matrixStar (epsMat eps) q k * epsMat eps k s) (Finset.mem_univ r)
          _ = (matrixStar (epsMat (A := A) eps) * epsMat (A := A) eps) q s := by
              rw [Matrix.mul_apply]
          _ ≤ matrixStar (epsMat eps) q s := matrixStar_mul_le _ q s

/-- Epsilon-eliminated `FinGSA` absorbing pure-test transitions `eps` into `M`. -/
noncomputable def epsElim {T : Type u} {A : Type v} {Q : Type w}
    (M : FinGSA T A Q) (eps : Q → FinAtom T → Q → Bool) : FinGSA T A Q where
  start := M.start
  step q α p q' :=
    @decide (∃ r : Q, epsReach eps q α r = true ∧ M.step r α p q' = true)
      (Classical.propDecidable _)
  accept q α :=
    @decide (∃ r : Q, epsReach eps q α r = true ∧ M.accept r α = true)
      (Classical.propDecidable _)

/-- Eliminating pure-test transitions `eps` yields the exact matrix value of `M.transMat + epsMat`.
-/
theorem epsElim_val {T : Type u} {A : Type v} {Q : Type w}
    [Fintype T] [DecidableEq T] [Fintype A] [Fintype Q]
    (M : FinGSA T A Q) (eps : Q → FinAtom T → Q → Bool) :
    (epsElim M eps).val =
      ∑ q : Q, ∑ q' : Q,
        M.startVec q * matrixStar (M.transMat + epsMat eps) q q' * M.acceptVec q' := by
  have htrans : (epsElim M eps).transMat = matrixStar (epsMat eps) * M.transMat := by
    ext q q'
    rw [Matrix.mul_apply]
    simp only [FinGSA.transMat, matrixStar_epsMat]
    have hmul_row : ∀ r : Q,
        (∑ α : FinAtom T, if epsReach eps q α r then (atomKAT α : KATQuot T A) else 0) *
          (∑ β : FinAtom T, ∑ p : A,
            if M.step r β p q' then atomKAT β * KATQuot.ofAct p else 0) =
        ∑ α : FinAtom T, ∑ p : A,
          if (epsReach eps q α r && M.step r α p q') then atomKAT α * KATQuot.ofAct p else 0 := by
      intro r
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Finset.mul_sum]
      have hsingle : ∀ β : FinAtom T, β ≠ α →
          (if epsReach eps q α r then (atomKAT α : KATQuot T A) else 0) *
            (∑ p : A, if M.step r β p q' then atomKAT β * KATQuot.ofAct p else 0) = 0 := by
        intro β hβα
        rw [Finset.mul_sum]
        refine Finset.sum_eq_zero fun p _ ↦ ?_
        cases h1 : epsReach eps q α r <;> cases h2 : M.step r β p q'
        · simp
        · simp
        · simp
        · simp only [↓reduceIte, ← mul_assoc, atomKAT_mul_ne (Ne.symm hβα), zero_mul]
      rw [Finset.sum_eq_single α (fun β _ hβα ↦ hsingle β hβα)
        (fun h ↦ absurd (Finset.mem_univ α) h)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      cases h1 : epsReach eps q α r <;> cases h2 : M.step r α p q'
      · simp
      · simp
      · simp
      · simp [← mul_assoc, atomKAT_mul_self]
    simp only [hmul_row]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [sum_ite_const_idem]
    simp [epsElim]
  have hacc : ∀ q : Q, (epsElim M eps).acceptVec q =
      ∑ r : Q, matrixStar (epsMat eps) q r * M.acceptVec r := by
    intro q
    simp only [FinGSA.acceptVec, matrixStar_epsMat]
    have hmul_row : ∀ r : Q,
        (∑ α : FinAtom T, if epsReach eps q α r then (atomKAT α : KATQuot T A) else 0) *
          (∑ β : FinAtom T, if M.accept r β then atomKAT β else 0) =
        ∑ α : FinAtom T,
          if (epsReach eps q α r && M.accept r α) then atomKAT α else 0 := by
      intro r
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Finset.mul_sum]
      have hsingle : ∀ β : FinAtom T, β ≠ α →
          (if epsReach eps q α r then (atomKAT α : KATQuot T A) else 0) *
            (if M.accept r β then atomKAT β else 0) = 0 := by
        intro β hβα
        cases h1 : epsReach eps q α r <;> cases h2 : M.accept r β
        · simp
        · simp
        · simp
        · simp [atomKAT_mul_ne (Ne.symm hβα)]
      rw [Finset.sum_eq_single α (fun β _ hβα ↦ hsingle β hβα)
        (fun h ↦ absurd (Finset.mem_univ α) h)]
      cases h1 : epsReach eps q α r <;> cases h2 : M.accept r α
      · simp
      · simp
      · simp
      · simp [atomKAT_mul_self]
    simp only [hmul_row]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [sum_ite_const_idem]
    simp [epsElim]
  unfold FinGSA.val
  have hstart : (epsElim M eps).startVec = M.startVec := rfl
  rw [hstart, htrans]
  simp only [hacc]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  let A' : Matrix Q Q (KATQuot T A) := matrixStar (matrixStar (epsMat eps) * M.transMat)
  let B' : Matrix Q Q (KATQuot T A) := matrixStar (epsMat eps)
  calc
    ∑ q' : Q, M.startVec q * A' q q' * ∑ r : Q, B' q' r * M.acceptVec r
      = ∑ q' : Q, ∑ r : Q, M.startVec q * (A' q q' * B' q' r) * M.acceptVec r := by
          refine Finset.sum_congr rfl fun q' _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ by simp [mul_assoc]
    _ = ∑ r : Q, M.startVec q * (A' * B') q r * M.acceptVec r := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    _ = ∑ r : Q, M.startVec q * matrixStar (M.transMat + epsMat eps) q r * M.acceptVec r := by
          have hden : A' * B' = matrixStar (M.transMat + epsMat eps) :=
            (matrixStar_add_eq M.transMat (epsMat eps)).symm
          rw [hden]

/-! ## Inductive automaton construction and Kozen–Smith round-trip theorem (`main.tex:354`) -/

/-- Single-state automaton for a Boolean test `b : BExp T`. -/
noncomputable def testGSA {T : Type u} {A : Type v} (b : BExp T) : FinGSA T A Unit where
  start _ := true
  step _ _ _ _ := false
  accept _ α := @decide (b.evalAtom α.toAtom) (Classical.propDecidable _)

/-- Two-state automaton for a primitive action `p : A`. -/
def actGSA {T : Type u} {A : Type v} [DecidableEq A] (p : A) : FinGSA T A (Fin 2) where
  start i := i == 0
  step i _ a j := (i == 0) && (a == p) && (j == 1)
  accept i _ := i == 1

/-- Disjoint union automaton for `e₁ + e₂`. -/
def addGSA {T : Type u} {A : Type v} {Q₁ Q₂ : Type w}
    (M₁ : FinGSA T A Q₁) (M₂ : FinGSA T A Q₂) : FinGSA T A (Q₁ ⊕ Q₂) where
  start := Sum.elim M₁.start M₂.start
  step q α p q' :=
    match q, q' with
    | .inl r, .inl s => M₁.step r α p s
    | .inr r, .inr s => M₂.step r α p s
    | _, _ => false
  accept := Sum.elim M₁.accept M₂.accept

/-- Sequential composition automaton for `e₁ · e₂` via epsilon elimination. -/
noncomputable def mulGSA {T : Type u} {A : Type v} {Q₁ Q₂ : Type w}
    (M₁ : FinGSA T A Q₁) (M₂ : FinGSA T A Q₂) : FinGSA T A (Q₁ ⊕ Q₂) :=
  let base : FinGSA T A (Q₁ ⊕ Q₂) :=
    { start := Sum.elim M₁.start (fun _ ↦ false)
      step := fun q α p q' ↦
        match q, q' with
        | .inl r, .inl s => M₁.step r α p s
        | .inr r, .inr s => M₂.step r α p s
        | _, _ => false
      accept := Sum.elim (fun _ _ ↦ false) M₂.accept }
  let eps : (Q₁ ⊕ Q₂) → FinAtom T → (Q₁ ⊕ Q₂) → Bool := fun q α q' ↦
    match q, q' with
    | .inl r, .inr s => M₁.accept r α && M₂.start s
    | _, _ => false
  epsElim base eps

/-- Kleene star automaton for `e∗` via epsilon elimination. -/
noncomputable def starGSA {T : Type u} {A : Type v} {Q : Type w}
    (M : FinGSA T A Q) : FinGSA T A (Option Q) :=
  let base : FinGSA T A (Option Q) :=
    { start := fun q ↦ match q with | none => true | some _ => false
      step := fun q α p q' ↦
        match q, q' with
        | some r, some s => M.step r α p s
        | _, _ => false
      accept := fun q _ ↦ match q with | none => true | some _ => false }
  let eps : Option Q → FinAtom T → Option Q → Bool := fun q α q' ↦
    match q, q' with
    | none, some s => M.start s
    | some r, none => M.accept r α
    | _, _ => false
  epsElim base eps

private theorem testGSA_val {T : Type u} {A : Type v}
    [Fintype T] [DecidableEq T] [Fintype A] (b : BExp T) :
    (testGSA (A := A) b).val = KATQuot.ofTest b := by
  have hM : (testGSA (A := A) b).transMat = 0 := by
    ext ⟨⟩ ⟨⟩
    simp [FinGSA.transMat, testGSA]
  let R : Matrix Unit Unit (KATQuot T A) := fun _ _ ↦ 1
  have hstar : matrixStar (testGSA (A := A) b).transMat () () = 1 := by
    rw [hM]
    apply le_antisymm
    · exact matrixStar_le_of_mul_le_right (0 : Matrix Unit Unit (KATQuot T A)) R
        (fun _ ↦ le_refl 1) (fun _ _ ↦ by rw [Matrix.zero_mul]; simp) () ()
    · exact one_le_matrixStar _ ()
  rw [FinGSA.val_eq, Fintype.sum_unique, Fintype.sum_unique]
  change (testGSA (A := A) b).startVec () * matrixStar (testGSA (A := A) b).transMat () () *
    (testGSA (A := A) b).acceptVec () = KATQuot.ofTest b
  rw [hstar]
  have hst : (testGSA (A := A) b).startVec () = 1 := rfl
  rw [hst, one_mul, one_mul]
  exact (ofTest_eq_sum_atomKAT b).symm

private theorem actGSA_val {T : Type u} {A : Type v}
    [Fintype T] [DecidableEq T] [Fintype A] [DecidableEq A] (p : A) :
    (actGSA (T := T) p).val = KATQuot.ofAct p := by
  let M := actGSA (T := T) p
  have hM00 : M.transMat 0 0 = 0 := by simp [M, FinGSA.transMat, actGSA]
  have hM10 : M.transMat 1 0 = 0 := by simp [M, FinGSA.transMat, actGSA]
  have hM11 : M.transMat 1 1 = 0 := by simp [M, FinGSA.transMat, actGSA]
  have hM01 : M.transMat 0 1 = KATQuot.ofAct p := by
    simp only [M, FinGSA.transMat, actGSA, beq_self_eq_true, Bool.true_and, Bool.and_true]
    have hinner : ∀ α : FinAtom T,
        (∑ a : A, if (a == p) then atomKAT α * KATQuot.ofAct a else 0) =
          atomKAT α * KATQuot.ofAct p := by
      intro α
      rw [Finset.sum_eq_single p]
      · simp
      · intro a _ hap
        have hne : (a == p) = false := beq_false_of_ne hap
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ p) h
    simp only [hinner]
    rw [← Finset.sum_mul, sum_atomKAT, one_mul]
  let R : Matrix (Fin 2) (Fin 2) (KATQuot T A) := fun i j ↦
    if i = j then 1 else if i = 0 ∧ j = 1 then KATQuot.ofAct p else 0
  have hstar01 : matrixStar M.transMat 0 1 = KATQuot.ofAct p := by
    apply le_antisymm
    · have hle := matrixStar_le_of_mul_le_right M.transMat R
        (fun i ↦ by simp [R])
        (fun i j ↦ by
          rw [Matrix.mul_apply, Fin.sum_univ_two]
          fin_cases i <;> fin_cases j <;> simp [R, hM00, hM01, hM10, hM11])
        0 1
      simpa [R] using hle
    · rw [← hM01]
      exact le_matrixStar M.transMat 0 1
  have hacc0 : M.acceptVec 0 = 0 := by simp [M, FinGSA.acceptVec, actGSA]
  have hacc1 : M.acceptVec 1 = 1 := by
    simp only [M, FinGSA.acceptVec, actGSA, beq_self_eq_true, ↓reduceIte]
    exact sum_atomKAT
  have hst0 : M.startVec 0 = 1 := rfl
  have hst1 : M.startVec 1 = 0 := rfl
  unfold FinGSA.val
  change ∑ q : Fin 2, ∑ q' : Fin 2, M.startVec q * matrixStar M.transMat q q' * M.acceptVec q' = _
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [hst0, hst1, hacc0, hacc1, hstar01]

private theorem addGSA_val {T : Type u} {A : Type v} {Q₁ Q₂ : Type w}
    [Fintype T] [DecidableEq T] [Fintype A] [Fintype Q₁] [Fintype Q₂]
    (M₁ : FinGSA T A Q₁) (M₂ : FinGSA T A Q₂) :
    (addGSA M₁ M₂).val = M₁.val + M₂.val := by
  classical
  let M := addGSA M₁ M₂
  let I₁ : Matrix (Q₁ ⊕ Q₂) Q₁ (KATQuot T A) := fun r q ↦ if r = .inl q then 1 else 0
  let I₂ : Matrix (Q₁ ⊕ Q₂) Q₂ (KATQuot T A) := fun r q ↦ if r = .inr q then 1 else 0
  have hmul_I₁ : ∀ (N : Matrix (Q₁ ⊕ Q₂) (Q₁ ⊕ Q₂) (KATQuot T A)) r q,
      (N * I₁) r q = N r (.inl q) := by
    intro N r q
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    have h1 : (∑ x : Q₁, N r (.inl x) * I₁ (.inl x) q) = N r (.inl q) := by
      rw [Finset.sum_eq_single q]
      · simp [I₁]
      · intro x _ hne; simp [I₁, hne]
      · intro hm; exact absurd (Finset.mem_univ q) hm
    have h2 : (∑ x : Q₂, N r (.inr x) * I₁ (.inr x) q) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by simp [I₁]
    rw [h1, h2, add_zero]
  have hmul_I₂ : ∀ (N : Matrix (Q₁ ⊕ Q₂) (Q₁ ⊕ Q₂) (KATQuot T A)) r q,
      (N * I₂) r q = N r (.inr q) := by
    intro N r q
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    have h1 : (∑ x : Q₁, N r (.inl x) * I₂ (.inl x) q) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by simp [I₂]
    have h2 : (∑ x : Q₂, N r (.inr x) * I₂ (.inr x) q) = N r (.inr q) := by
      rw [Finset.sum_eq_single q]
      · simp [I₂]
      · intro x _ hne; simp [I₂, hne]
      · intro hm; exact absurd (Finset.mem_univ q) hm
    rw [h1, zero_add, h2]
  have hI₁_mul : ∀ (N₁ : Matrix Q₁ Q₁ (KATQuot T A)) r q,
      (I₁ * N₁) r q = match r with | .inl r₁ => N₁ r₁ q | .inr _ => 0 := by
    intro N₁ r q
    rw [Matrix.mul_apply]
    cases r with
    | inl r₁ =>
      rw [Finset.sum_eq_single r₁]
      · simp [I₁]
      · intro x _ hne; simp [I₁, Ne.symm hne]
      · intro hm; exact absurd (Finset.mem_univ r₁) hm
    | inr r₂ =>
      exact Finset.sum_eq_zero fun x _ ↦ by simp [I₁]
  have hI₂_mul : ∀ (N₂ : Matrix Q₂ Q₂ (KATQuot T A)) r q,
      (I₂ * N₂) r q = match r with | .inl _ => 0 | .inr r₂ => N₂ r₂ q := by
    intro N₂ r q
    rw [Matrix.mul_apply]
    cases r with
    | inl r₁ =>
      exact Finset.sum_eq_zero fun x _ ↦ by simp [I₂]
    | inr r₂ =>
      rw [Finset.sum_eq_single r₂]
      · simp [I₂]
      · intro x _ hne; simp [I₂, Ne.symm hne]
      · intro hm; exact absurd (Finset.mem_univ r₂) hm
  have hcomm₁ : M.transMat * I₁ = I₁ * M₁.transMat := by
    ext r q
    rw [hmul_I₁, hI₁_mul]
    cases r with
    | inl r₁ => rfl
    | inr r₂ => simp [M, FinGSA.transMat, addGSA]
  have hcomm₂ : M.transMat * I₂ = I₂ * M₂.transMat := by
    ext r q
    rw [hmul_I₂, hI₂_mul]
    cases r with
    | inl r₁ => simp [M, FinGSA.transMat, addGSA]
    | inr r₂ => rfl
  have hstar₁ := matrixStar_mul_eq_of_comm hcomm₁
  have hstar₂ := matrixStar_mul_eq_of_comm hcomm₂
  have entry_ll : ∀ q₁ q₁', matrixStar M.transMat (.inl q₁) (.inl q₁') =
      matrixStar M₁.transMat q₁ q₁' := fun q₁ q₁' ↦ by
    have h := congrFun (congrFun hstar₁ (.inl q₁)) q₁'
    rwa [hmul_I₁, hI₁_mul] at h
  have entry_rl : ∀ q₂ q₁', matrixStar M.transMat (.inr q₂) (.inl q₁') = 0 := fun q₂ q₁' ↦ by
    have h := congrFun (congrFun hstar₁ (.inr q₂)) q₁'
    rwa [hmul_I₁, hI₁_mul] at h
  have entry_lr : ∀ q₁ q₂', matrixStar M.transMat (.inl q₁) (.inr q₂') = 0 := fun q₁ q₂' ↦ by
    have h := congrFun (congrFun hstar₂ (.inl q₁)) q₂'
    rwa [hmul_I₂, hI₂_mul] at h
  have entry_rr : ∀ q₂ q₂', matrixStar M.transMat (.inr q₂) (.inr q₂') =
      matrixStar M₂.transMat q₂ q₂' := fun q₂ q₂' ↦ by
    have h := congrFun (congrFun hstar₂ (.inr q₂)) q₂'
    rwa [hmul_I₂, hI₂_mul] at h
  unfold FinGSA.val
  change ∑ q : Q₁ ⊕ Q₂, ∑ q' : Q₁ ⊕ Q₂,
    M.startVec q * matrixStar M.transMat q q' * M.acceptVec q' = _
  rw [Fintype.sum_sum_type]
  simp only [Fintype.sum_sum_type, entry_ll, entry_lr, entry_rl, entry_rr,
    mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
  rfl

private theorem mulGSA_val {T : Type u} {A : Type v} {Q₁ Q₂ : Type w}
    [Fintype T] [DecidableEq T] [Fintype A] [Fintype Q₁] [Fintype Q₂]
    (M₁ : FinGSA T A Q₁) (M₂ : FinGSA T A Q₂) :
    (mulGSA M₁ M₂).val = M₁.val * M₂.val := by
  unfold mulGSA
  rw [epsElim_val]
  let base : FinGSA T A (Q₁ ⊕ Q₂) :=
    { start := Sum.elim M₁.start (fun _ ↦ false)
      step := fun q α p q' ↦
        match q, q' with
        | .inl r, .inl s => M₁.step r α p s
        | .inr r, .inr s => M₂.step r α p s
        | _, _ => false
      accept := Sum.elim (fun _ _ ↦ false) M₂.accept }
  let eps : (Q₁ ⊕ Q₂) → FinAtom T → (Q₁ ⊕ Q₂) → Bool := fun q α q' ↦
    match q, q' with
    | .inl r, .inr s => M₁.accept r α && M₂.start s
    | _, _ => false
  let N : Matrix (Q₁ ⊕ Q₂) (Q₁ ⊕ Q₂) (KATQuot T A) := base.transMat + epsMat eps
  have hN_ll : ∀ r s, N (.inl r) (.inl s) = M₁.transMat r s := by
    intro r s
    have he : epsMat (A := A) eps (.inl r) (.inl s) = 0 := by simp [epsMat, eps]
    change base.transMat (.inl r) (.inl s) + epsMat eps (.inl r) (.inl s) = _
    rw [he, add_zero]; rfl
  have hN_rr : ∀ r s, N (.inr r) (.inr s) = M₂.transMat r s := by
    intro r s
    have he : epsMat (A := A) eps (.inr r) (.inr s) = 0 := by simp [epsMat, eps]
    change base.transMat (.inr r) (.inr s) + epsMat eps (.inr r) (.inr s) = _
    rw [he, add_zero]; rfl
  have hN_rl : ∀ r s, N (.inr r) (.inl s) = 0 := by
    intro r s
    have hb : base.transMat (.inr r) (.inl s) = 0 := by simp [base, FinGSA.transMat]
    have he : epsMat (A := A) eps (.inr r) (.inl s) = 0 := by simp [epsMat, eps]
    change base.transMat (.inr r) (.inl s) + epsMat eps (.inr r) (.inl s) = 0
    rw [hb, he, add_zero]
  have hN_lr : ∀ r s, N (.inl r) (.inr s) = M₁.acceptVec r * M₂.startVec s := by
    intro r s
    have hb : base.transMat (.inl r) (.inr s) = 0 := by simp [base, FinGSA.transMat]
    change base.transMat (.inl r) (.inr s) + epsMat eps (.inl r) (.inr s) = _
    rw [hb, zero_add]
    by_cases hs : M₂.start s = true
    · simp [epsMat, eps, FinGSA.acceptVec, FinGSA.startVec, hs]
    · have hsf : M₂.start s = false := Bool.eq_false_iff.mpr hs
      simp [epsMat, eps, FinGSA.acceptVec, FinGSA.startVec, hsf]
  let R : Matrix (Q₁ ⊕ Q₂) (Q₁ ⊕ Q₂) (KATQuot T A) := fun i j ↦
    match i, j with
    | .inl r, .inl s => matrixStar M₁.transMat r s
    | .inl r, .inr s =>
      ∑ a : Q₁, ∑ b : Q₂,
        matrixStar M₁.transMat r a * (M₁.acceptVec a * M₂.startVec b) *
          matrixStar M₂.transMat b s
    | .inr _, .inl _ => 0
    | .inr r, .inr s => matrixStar M₂.transMat r s
  have hstar_lr : ∀ q₁ q₂, matrixStar N (.inl q₁) (.inr q₂) = R (.inl q₁) (.inr q₂) := by
    intro q₁ q₂
    apply le_antisymm
    · refine matrixStar_le_of_mul_le_right N R ?_ ?_ (.inl q₁) (.inr q₂)
      · intro i
        cases i with
        | inl r => exact one_le_matrixStar M₁.transMat r
        | inr r => exact one_le_matrixStar M₂.transMat r
      · intro i j
        rw [Matrix.mul_apply, Fintype.sum_sum_type]
        cases i with
        | inl r =>
          cases j with
          | inl s =>
            simp only [R, hN_ll, mul_zero, Finset.sum_const_zero, add_zero]
            exact mul_matrixStar_le M₁.transMat r s
          | inr s =>
            simp only [R, hN_ll, hN_lr]
            apply add_le
            · calc
                ∑ k : Q₁, M₁.transMat r k *
                    ∑ a : Q₁, ∑ b : Q₂,
                      matrixStar M₁.transMat k a * (M₁.acceptVec a * M₂.startVec b) *
                        matrixStar M₂.transMat b s
                  = ∑ a : Q₁, ∑ b : Q₂,
                      (M₁.transMat * matrixStar M₁.transMat) r a *
                        (M₁.acceptVec a * M₂.startVec b) * matrixStar M₂.transMat b s := by
                      simp only [Finset.mul_sum, Matrix.mul_apply, Finset.sum_mul, mul_assoc]
                      rw [Finset.sum_comm]
                      refine Finset.sum_congr rfl fun a _ ↦ ?_
                      rw [Finset.sum_comm]
                _ ≤ ∑ a : Q₁, ∑ b : Q₂,
                      matrixStar M₁.transMat r a * (M₁.acceptVec a * M₂.startVec b) *
                        matrixStar M₂.transMat b s :=
                    sum_le_sum_idem Finset.univ fun a _ ↦
                      sum_le_sum_idem Finset.univ fun b _ ↦
                        mul_le_mul_left (mul_le_mul_left (mul_matrixStar_le M₁.transMat r a) _) _
            · refine sum_le_of_forall_le Finset.univ fun b _ ↦ ?_
              calc
                M₁.acceptVec r * M₂.startVec b * matrixStar M₂.transMat b s
                  = 1 * (M₁.acceptVec r * M₂.startVec b) * matrixStar M₂.transMat b s := by
                      rw [one_mul]
                _ ≤ matrixStar M₁.transMat r r * (M₁.acceptVec r * M₂.startVec b) *
                      matrixStar M₂.transMat b s :=
                    mul_le_mul_left (mul_le_mul_left (one_le_matrixStar M₁.transMat r) _) _
                _ ≤ ∑ b' : Q₂, matrixStar M₁.transMat r r *
                      (M₁.acceptVec r * M₂.startVec b') * matrixStar M₂.transMat b' s :=
                    le_sum_of_mem
                      (f := fun b' ↦ matrixStar M₁.transMat r r *
                        (M₁.acceptVec r * M₂.startVec b') * matrixStar M₂.transMat b' s)
                      (Finset.mem_univ b)
                _ ≤ ∑ a : Q₁, ∑ b' : Q₂, matrixStar M₁.transMat r a *
                      (M₁.acceptVec a * M₂.startVec b') * matrixStar M₂.transMat b' s :=
                    le_sum_of_mem
                      (f := fun a ↦ ∑ b' : Q₂, matrixStar M₁.transMat r a *
                        (M₁.acceptVec a * M₂.startVec b') * matrixStar M₂.transMat b' s)
                      (Finset.mem_univ r)
        | inr r =>
          cases j with
          | inl s => simp [R, hN_rl]
          | inr s =>
            simp only [R, hN_rl, hN_rr, zero_mul, Finset.sum_const_zero, zero_add]
            exact mul_matrixStar_le M₂.transMat r s
    · have hll_ge : ∀ a b, matrixStar M₁.transMat a b ≤ matrixStar N (.inl a) (.inl b) := by
        intro a b
        have h := matrixStar_vec_le_of_le M₁.transMat (fun x ↦ matrixStar N (.inl x) (.inl b))
          (fun x ↦ by
            calc
              ∑ y : Q₁, M₁.transMat x y * matrixStar N (.inl y) (.inl b)
                ≤ (N * matrixStar N) (.inl x) (.inl b) := by
                  rw [Matrix.mul_apply, Fintype.sum_sum_type]
                  simp only [hN_ll]
                  rw [add_eq_sup]; exact le_sup_left
              _ ≤ matrixStar N (.inl x) (.inl b) := mul_matrixStar_le N _ _)
          a
        calc
          matrixStar M₁.transMat a b = matrixStar M₁.transMat a b * 1 := (mul_one _).symm
          _ ≤ matrixStar M₁.transMat a b * matrixStar N (.inl b) (.inl b) :=
              mul_le_mul_right (one_le_matrixStar N (.inl b)) _
          _ ≤ ∑ y : Q₁, matrixStar M₁.transMat a y * matrixStar N (.inl y) (.inl b) :=
              le_sum_of_mem
                (f := fun y ↦ matrixStar M₁.transMat a y * matrixStar N (.inl y) (.inl b))
                (Finset.mem_univ b)
          _ ≤ matrixStar N (.inl a) (.inl b) := h
      have hrr_ge : ∀ a b, matrixStar M₂.transMat a b ≤ matrixStar N (.inr a) (.inr b) := by
        intro a b
        have h := matrixStar_vec_le_of_le M₂.transMat (fun x ↦ matrixStar N (.inr x) (.inr b))
          (fun x ↦ by
            calc
              ∑ y : Q₂, M₂.transMat x y * matrixStar N (.inr y) (.inr b)
                ≤ (N * matrixStar N) (.inr x) (.inr b) := by
                  rw [Matrix.mul_apply, Fintype.sum_sum_type]
                  simp only [hN_rr]
                  rw [add_eq_sup]; exact le_sup_right
              _ ≤ matrixStar N (.inr x) (.inr b) := mul_matrixStar_le N _ _)
          a
        calc
          matrixStar M₂.transMat a b = matrixStar M₂.transMat a b * 1 := (mul_one _).symm
          _ ≤ matrixStar M₂.transMat a b * matrixStar N (.inr b) (.inr b) :=
              mul_le_mul_right (one_le_matrixStar N (.inr b)) _
          _ ≤ ∑ y : Q₂, matrixStar M₂.transMat a y * matrixStar N (.inr y) (.inr b) :=
              le_sum_of_mem
                (f := fun y ↦ matrixStar M₂.transMat a y * matrixStar N (.inr y) (.inr b))
                (Finset.mem_univ b)
          _ ≤ matrixStar N (.inr a) (.inr b) := h
      refine sum_le_of_forall_le Finset.univ fun a _ ↦
        sum_le_of_forall_le Finset.univ fun b _ ↦ ?_
      have hN_ab : M₁.acceptVec a * M₂.startVec b ≤ matrixStar N (.inl a) (.inr b) := by
        rw [← hN_lr a b]
        exact le_matrixStar N (.inl a) (.inr b)
      have h12 : matrixStar N (.inl q₁) (.inl a) * matrixStar N (.inl a) (.inr b) ≤
          matrixStar N (.inl q₁) (.inr b) := by
        calc
          matrixStar N (.inl q₁) (.inl a) * matrixStar N (.inl a) (.inr b)
            ≤ (matrixStar N * matrixStar N) (.inl q₁) (.inr b) := by
              rw [Matrix.mul_apply]
              exact le_sum_of_mem
                (f := fun k ↦ matrixStar N (.inl q₁) k * matrixStar N k (.inr b))
                (Finset.mem_univ (Sum.inl a))
          _ ≤ matrixStar N (.inl q₁) (.inr b) := matrixStar_mul_matrixStar_le N _ _
      have h23 : matrixStar N (.inl q₁) (.inr b) * matrixStar N (.inr b) (.inr q₂) ≤
          matrixStar N (.inl q₁) (.inr q₂) := by
        calc
          matrixStar N (.inl q₁) (.inr b) * matrixStar N (.inr b) (.inr q₂)
            ≤ (matrixStar N * matrixStar N) (.inl q₁) (.inr q₂) := by
              rw [Matrix.mul_apply]
              exact le_sum_of_mem
                (f := fun k ↦ matrixStar N (.inl q₁) k * matrixStar N k (.inr q₂))
                (Finset.mem_univ (Sum.inr b))
          _ ≤ matrixStar N (.inl q₁) (.inr q₂) := matrixStar_mul_matrixStar_le N _ _
      exact le_trans (mul_le_mul' (mul_le_mul' (hll_ge q₁ a) hN_ab) (hrr_ge b q₂))
        (le_trans (mul_le_mul_left h12 _) h23)
  change ∑ q : Q₁ ⊕ Q₂, ∑ q' : Q₁ ⊕ Q₂,
    base.startVec q * matrixStar N q q' * base.acceptVec q' = M₁.val * M₂.val
  have hst_r : ∀ q₂, base.startVec (.inr q₂) = 0 := fun _ ↦ rfl
  have hacc_l : ∀ q₁, base.acceptVec (.inl q₁) = 0 := fun _ ↦ by
    simp [base, FinGSA.acceptVec]
  rw [Fintype.sum_sum_type]
  simp only [Fintype.sum_sum_type, hst_r, hacc_l, mul_zero, zero_mul,
    Finset.sum_const_zero, add_zero, zero_add, hstar_lr]
  change ∑ q₁ : Q₁, ∑ q₂ : Q₂,
    M₁.startVec q₁ *
      (∑ a : Q₁, ∑ b : Q₂,
        matrixStar M₁.transMat q₁ a * (M₁.acceptVec a * M₂.startVec b) *
          matrixStar M₂.transMat b q₂) * M₂.acceptVec q₂ = M₁.val * M₂.val
  have hfactor : ∀ q₁ : Q₁,
      (∑ q₂ : Q₂, M₁.startVec q₁ *
        (∑ a : Q₁, ∑ b : Q₂,
          matrixStar M₁.transMat q₁ a * (M₁.acceptVec a * M₂.startVec b) *
            matrixStar M₂.transMat b q₂) * M₂.acceptVec q₂) =
      (∑ a : Q₁, M₁.startVec q₁ * matrixStar M₁.transMat q₁ a * M₁.acceptVec a) * M₂.val := by
    intro q₁
    calc
      ∑ q₂ : Q₂, M₁.startVec q₁ *
          (∑ a : Q₁, ∑ b : Q₂,
            matrixStar M₁.transMat q₁ a * (M₁.acceptVec a * M₂.startVec b) *
              matrixStar M₂.transMat b q₂) * M₂.acceptVec q₂
        = ∑ q₂ : Q₂, ∑ a : Q₁, ∑ b : Q₂,
            (M₁.startVec q₁ * matrixStar M₁.transMat q₁ a * M₁.acceptVec a) *
              (M₂.startVec b * matrixStar M₂.transMat b q₂ * M₂.acceptVec q₂) := by
            refine Finset.sum_congr rfl fun q₂ _ ↦ ?_
            simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      _ = ∑ a : Q₁, ∑ b : Q₂, ∑ q₂ : Q₂,
            (M₁.startVec q₁ * matrixStar M₁.transMat q₁ a * M₁.acceptVec a) *
              (M₂.startVec b * matrixStar M₂.transMat b q₂ * M₂.acceptVec q₂) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
      _ = (∑ a : Q₁, M₁.startVec q₁ * matrixStar M₁.transMat q₁ a * M₁.acceptVec a) * M₂.val := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            simp only [FinGSA.val, Finset.mul_sum]
  simp only [hfactor, ← Finset.sum_mul]
  rfl

private theorem starGSA_val {T : Type u} {A : Type v} {Q : Type w}
    [Fintype T] [DecidableEq T] [Fintype A] [Fintype Q] (M : FinGSA T A Q) :
    (starGSA M).val = M.val∗ := by
  unfold starGSA
  rw [epsElim_val]
  let base : FinGSA T A (Option Q) :=
    { start := fun q ↦ match q with | none => true | some _ => false
      step := fun q α p q' ↦
        match q, q' with
        | some r, some s => M.step r α p s
        | _, _ => false
      accept := fun q _ ↦ match q with | none => true | some _ => false }
  let eps : Option Q → FinAtom T → Option Q → Bool := fun q α q' ↦
    match q, q' with
    | none, some s => M.start s
    | some r, none => M.accept r α
    | _, _ => false
  let N : Matrix (Option Q) (Option Q) (KATQuot T A) := base.transMat + epsMat eps
  have hN_nn : N none none = 0 := by simp [N, base, FinGSA.transMat, epsMat, eps]
  have hN_ns : ∀ q, N none (some q) = M.startVec q := by
    intro q
    have hb : base.transMat none (some q) = 0 := by simp [base, FinGSA.transMat]
    change base.transMat none (some q) + epsMat eps none (some q) = M.startVec q
    rw [hb, zero_add]
    by_cases hs : M.start q = true
    · simp [epsMat, eps, FinGSA.startVec, hs, sum_atomKAT]
    · have hsf : M.start q = false := Bool.eq_false_iff.mpr hs
      simp [epsMat, eps, FinGSA.startVec, hsf]
  have hN_sn : ∀ q, N (some q) none = M.acceptVec q := by
    intro q
    have hb : base.transMat (some q) none = 0 := by simp [base, FinGSA.transMat]
    change base.transMat (some q) none + epsMat eps (some q) none = M.acceptVec q
    rw [hb, zero_add]; rfl
  have hN_ss : ∀ r s, N (some r) (some s) = M.transMat r s := by
    intro r s
    have he : epsMat (A := A) eps (some r) (some s) = 0 := by simp [epsMat, eps]
    change base.transMat (some r) (some s) + epsMat eps (some r) (some s) = M.transMat r s
    rw [he, add_zero]; rfl
  have hstar_nn : matrixStar N none none = M.val∗ := by
    apply le_antisymm
    · let Ds := matrixStar M.transMat
      let x : Option Q → KATQuot T A := fun i ↦
        match i with
        | none => M.val∗
        | some q => (∑ q' : Q, Ds q q' * M.acceptVec q') * M.val∗
      have hx : ∀ i, ∑ j : Option Q, N i j * x j ≤ x i := by
        intro i
        rw [Fintype.sum_option]
        cases i with
        | none =>
          simp only [hN_nn, zero_mul, zero_add, hN_ns, x]
          have hrew : (∑ q : Q, M.startVec q * ((∑ q' : Q, Ds q q' * M.acceptVec q') * M.val∗)) =
              M.val * M.val∗ := by
            unfold FinGSA.val
            simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc, Ds]
          rw [hrew]
          exact mul_kstar_le_kstar
        | some q =>
          simp only [hN_sn, hN_ss, x]
          have hsum_step :
              (∑ r : Q, M.transMat q r * ((∑ q' : Q, Ds r q' * M.acceptVec q') * M.val∗)) ≤
                (∑ q' : Q, Ds q q' * M.acceptVec q') * M.val∗ := by
            calc
              (∑ r : Q, M.transMat q r * ((∑ q' : Q, Ds r q' * M.acceptVec q') * M.val∗))
                = (∑ q' : Q, (M.transMat * Ds) q q' * M.acceptVec q') * M.val∗ := by
                    simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_apply, mul_assoc]
                    rw [Finset.sum_comm]
              _ ≤ (∑ q' : Q, Ds q q' * M.acceptVec q') * M.val∗ :=
                  mul_le_mul_left
                    (sum_le_sum_idem Finset.univ fun q' _ ↦
                      mul_le_mul_left (mul_matrixStar_le M.transMat q q') _) _
          have hbase_step : M.acceptVec q * M.val∗ ≤
              (∑ q' : Q, Ds q q' * M.acceptVec q') * M.val∗ := by
            apply mul_le_mul_left
            calc
              M.acceptVec q = 1 * M.acceptVec q := (one_mul _).symm
              _ ≤ Ds q q * M.acceptVec q := mul_le_mul_left (one_le_matrixStar M.transMat q) _
              _ ≤ ∑ q' : Q, Ds q q' * M.acceptVec q' :=
                  le_sum_of_mem (f := fun q' ↦ Ds q q' * M.acceptVec q') (Finset.mem_univ q)
          exact add_le hbase_step hsum_step
      calc
        matrixStar N none none
          = matrixStar N none none * 1 := (mul_one _).symm
        _ ≤ matrixStar N none none * x none := mul_le_mul_right one_le_kstar _
        _ ≤ ∑ j : Option Q, matrixStar N none j * x j :=
            le_sum_of_mem (f := fun j ↦ matrixStar N none j * x j) (Finset.mem_univ none)
        _ ≤ x none := matrixStar_vec_le_of_le N x hx none
    · have hvec : ∀ q, ∑ q' : Q, matrixStar M.transMat q q' * M.acceptVec q' ≤
          matrixStar N (some q) none := by
        intro q
        have hstep : ∀ r, ∑ s : Q, M.transMat r s * matrixStar N (some s) none ≤
            matrixStar N (some r) none := by
          intro r
          calc
            ∑ s : Q, M.transMat r s * matrixStar N (some s) none
              ≤ (N * matrixStar N) (some r) none := by
                rw [Matrix.mul_apply, Fintype.sum_option]
                simp only [hN_ss]
                rw [add_eq_sup]; exact le_sup_right
            _ ≤ matrixStar N (some r) none := mul_matrixStar_le N _ _
        have hind := matrixStar_vec_le_of_le M.transMat (fun r ↦ matrixStar N (some r) none)
          hstep q
        refine le_trans ?_ hind
        refine sum_le_sum_idem Finset.univ fun q' _ ↦ ?_
        apply mul_le_mul_right
        rw [← hN_sn q']
        exact le_matrixStar N (some q') none
      have hval_le : M.val ≤ matrixStar N none none := by
        rw [FinGSA.val_eq_sum_linearSystemSol]
        calc
          ∑ q : Q, M.startVec q * linearSystemSol M.transMat M.acceptVec q
            ≤ ∑ q : Q, N none (some q) * matrixStar N (some q) none :=
              sum_le_sum_idem Finset.univ fun q _ ↦ by
                rw [hN_ns q, linearSystemSol_eq]
                exact mul_le_mul_right (hvec q) _
          _ ≤ (N * matrixStar N) none none := by
              rw [Matrix.mul_apply, Fintype.sum_option]
              rw [add_eq_sup]; exact le_sup_right
          _ ≤ matrixStar N none none := mul_matrixStar_le N none none
      have hnn_idem : matrixStar N none none * matrixStar N none none ≤
          matrixStar N none none := by
        calc
          matrixStar N none none * matrixStar N none none
            ≤ (matrixStar N * matrixStar N) none none := by
              rw [Matrix.mul_apply]
              exact le_sum_of_mem
                (f := fun k ↦ matrixStar N none k * matrixStar N k none)
                (Finset.mem_univ none)
          _ ≤ matrixStar N none none := matrixStar_mul_matrixStar_le N none none
      have hnn_star : (matrixStar N none none)∗ ≤ matrixStar N none none :=
        kstar_le_of_mul_le_left (one_le_matrixStar N none) hnn_idem
      exact le_trans (kstar_mono hval_le) hnn_star
  change ∑ q : Option Q, ∑ q' : Option Q,
    base.startVec q * matrixStar N q q' * base.acceptVec q' = M.val∗
  have hst_n : base.startVec none = 1 := rfl
  have hst_s : ∀ q, base.startVec (some q) = 0 := fun _ ↦ rfl
  have hacc_n : base.acceptVec none = 1 := by
    simp only [base, FinGSA.acceptVec, ↓reduceIte]
    exact sum_atomKAT
  have hacc_s : ∀ q, base.acceptVec (some q) = 0 := fun _ ↦ by
    simp [base, FinGSA.acceptVec]
  rw [Fintype.sum_option, Fintype.sum_option]
  simp [hst_n, hst_s, hacc_n, hacc_s, hstar_nn]

/-- Finite state space associated inductively to a KAT expression `e`. -/
@[expose] def KATState {T : Type u} {A : Type v} : KATExp T A → Type
  | .test _ => Unit
  | .act _ => Fin 2
  | .add e₁ e₂ => KATState e₁ ⊕ KATState e₂
  | .mul e₁ e₂ => KATState e₁ ⊕ KATState e₂
  | .star e => Option (KATState e)

/-- `Fintype` instance on `KATState e`. -/
instance instFintypeKATState {T : Type u} {A : Type v} :
    ∀ e : KATExp T A, Fintype (KATState e)
  | .test _ => inferInstanceAs (Fintype Unit)
  | .act _ => inferInstanceAs (Fintype (Fin 2))
  | .add e₁ e₂ => @instFintypeSum _ _ (instFintypeKATState e₁) (instFintypeKATState e₂)
  | .mul e₁ e₂ => @instFintypeSum _ _ (instFintypeKATState e₁) (instFintypeKATState e₂)
  | .star e => @instFintypeOption _ (instFintypeKATState e)

/-- Finite guarded-string automaton constructed from a KAT expression `e`. -/
noncomputable def ofKATExp {T : Type u} {A : Type v} [DecidableEq A] :
    ∀ e : KATExp T A, FinGSA T A (KATState e)
  | .test b => testGSA b
  | .act p => actGSA p
  | .add e₁ e₂ => addGSA (ofKATExp e₁) (ofKATExp e₂)
  | .mul e₁ e₂ => mulGSA (ofKATExp e₁) (ofKATExp e₂)
  | .star e => starGSA (ofKATExp e)

/-- **Round-Trip Theorem (`main.tex:354`)**: the matrix value in `KATQuot T A` of the finite
guarded-string automaton `ofKATExp e` equals `KATQuot.mk e`. -/
theorem ofKATExp_val {T : Type u} {A : Type v}
    [Fintype T] [DecidableEq T] [Fintype A] [DecidableEq A] (e : KATExp T A) :
    (ofKATExp e).val = KATQuot.mk e := by
  induction e with
  | test b =>
    exact testGSA_val b
  | act p =>
    exact actGSA_val p
  | add e₁ e₂ ih₁ ih₂ =>
    change (addGSA (ofKATExp e₁) (ofKATExp e₂)).val = _
    rw [addGSA_val, ih₁, ih₂]
    rfl
  | mul e₁ e₂ ih₁ ih₂ =>
    change (mulGSA (ofKATExp e₁) (ofKATExp e₂)).val = _
    rw [mulGSA_val, ih₁, ih₂]
    rfl
  | star e ih =>
    change (starGSA (ofKATExp e)).val = _
    rw [starGSA_val, ih]
    rfl

/-- The guarded language of `ofKATExp e` equals `guardLang e`. -/
theorem ofKATExp_lang {T : Type u} {A : Type v}
    [Finite T] [Finite A] [DecidableEq A] (e : KATExp T A) :
    (ofKATExp e).lang = guardLang e := by
  classical
  have := Fintype.ofFinite T
  have := Fintype.ofFinite A
  rw [← FinGSA.val_guardLang_eq_lang, ofKATExp_val, KATQuot.guardLang_mk]

end Papers.arxiv_2507_07480

end
