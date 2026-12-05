module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Suzuki, Katsuhiko Sano, "Undecidability
   of Linear Logics without Weakening", arXiv:2509.00644, https://arxiv.org/abs/2509.00644.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Computability.Halting
public import Mathlib.Computability.Reduce
public import Papers.arxiv_2509_00644.TwoCounterMachine

import CslibFrontier.Computability.Machines.Turing.SingleTape.TM0Universal
import Mathlib.Computability.Primrec.List
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Prime.Basic

/-!
# Undecidability of Two-Counter Machines

This module proves Fact 4.1 (`\ref{Und2cm}`, `main.tex:591-593`) of Suzuki and Sano,
*Undecidability of Linear Logics without Weakening* (`arXiv:2509.00644`), originally due to
Minsky (1961), unconditionally under standard Lean axioms.

Starting from the universal finite-state single-tape Turing machine `Turing.TM0.Universal.M₀'`
in `CslibFrontier`, we compile:
1. any finite-state `TM0` machine into a finite-state three-counter machine by base-`B`
   encoding the left and right half-tapes;
2. any finite-state three-counter machine into a finite-state two-counter machine via
   Gödel encoding `(x, y, z) ↦ (2^x · 3^y · 5^z, 0)`;
3. halting to zero-counter acceptance via Footnote 2 (`TwoCounterMachine.toZeroAccept`) and
   reindex onto `Fin N`.

## Main results

* `exists_twoCounterMachine_halting_reducible`: there exists a finite-state two-counter machine
  `M : TwoCounterMachine (Fin N)` to whose acceptance problem the halting problem at `0`
  many-one reduces.
* `fact_undecidable_twoCounterMachine`: Fact 4.1 (`\ref{Und2cm}`, `main.tex:591-593`) —
  there exists a two-counter machine `M : TwoCounterMachine (Fin N)` whose acceptance problem
  `M.Accepts` is undecidable (`¬ ComputablePred M.Accepts`).
-/

public section

namespace Papers.arxiv_2509_00644

open Relation StateTransition Turing

private theorem reaches_refl {σ : Type*} {f : σ → Option σ} (a : σ) :
    Reaches f a a :=
  ReflTransGen.refl

private theorem reaches_single {σ : Type*} {f : σ → Option σ} {a b : σ}
    (h : f a = some b) : Reaches f a b :=
  ReflTransGen.single h

private theorem reaches_head {σ : Type*} {f : σ → Option σ} {a b c : σ}
    (h₁ : f a = some b) (h₂ : Reaches f b c) : Reaches f a c :=
  ReflTransGen.head h₁ h₂

private theorem reaches₁_single {σ : Type*} {f : σ → Option σ} {a b : σ}
    (h : f a = some b) : Reaches₁ f a b :=
  TransGen.single h

private theorem reaches₁_head' {σ : Type*} {f : σ → Option σ} {a b c : σ}
    (h₁ : f a = some b) (h₂ : Reaches f b c) : Reaches₁ f a c :=
  TransGen.head' h₁ h₂

private theorem reaches₁_trans_left {σ : Type*} {f : σ → Option σ} {a b c : σ}
    (h₁ : Reaches₁ f a b) (h₂ : Reaches f b c) : Reaches₁ f a c :=
  TransGen.trans_left h₁ h₂

private theorem reaches₁_tail' {σ : Type*} {f : σ → Option σ} {a b c : σ}
    (h₁ : Reaches f a b) (h₂ : f b = some c) : Reaches₁ f a c :=
  TransGen.tail' h₁ h₂

/-! ### Stage 1: Finite-State Three-Counter Machines and `TM0 → 3CM` Compilation -/

private inductive ThreeCounter : Type where
  | c0
  | c1
  | c2
deriving DecidableEq

private inductive ThreeCounterInstr (S : Type*) where
  | inc (c : ThreeCounter) (next : S)
  | dec (c : ThreeCounter) (pos zero : S)
deriving DecidableEq

private structure ThreeCounterMachine (S : Type*) where
  program : S → Option (ThreeCounterInstr S)

private def step3 {S : Type*} (M : ThreeCounterMachine S) :
    S × ℕ × ℕ × ℕ → Option (S × ℕ × ℕ × ℕ)
  | (s, x, y, z) =>
      match M.program s with
      | none => none
      | some (.inc .c0 next) => some (next, x + 1, y, z)
      | some (.inc .c1 next) => some (next, x, y + 1, z)
      | some (.inc .c2 next) => some (next, x, y, z + 1)
      | some (.dec .c0 pos zero) =>
          if x > 0 then some (pos, x - 1, y, z) else some (zero, 0, y, z)
      | some (.dec .c1 pos zero) =>
          if y > 0 then some (pos, x, y - 1, z) else some (zero, x, 0, z)
      | some (.dec .c2 pos zero) =>
          if z > 0 then some (pos, x, y, z - 1) else some (zero, x, y, 0)

private def tapeBase (Γ : Type) [Fintype Γ] : ℕ :=
  max 2 (Fintype.card Γ)

private theorem two_le_tapeBase (Γ : Type) [Fintype Γ] : 2 ≤ tapeBase Γ :=
  le_max_left 2 (Fintype.card Γ)

private theorem card_le_tapeBase (Γ : Type) [Fintype Γ] : Fintype.card Γ ≤ tapeBase Γ :=
  le_max_right 2 (Fintype.card Γ)

private inductive Sim3State (Γ Λ : Type) (B : ℕ) where
  | main (q : Λ) (a : Γ)
  | pushMul (q' : Λ) (d : Turing.Dir) (digit : Fin B)
  | pushAdd (q' : Λ) (d : Turing.Dir) (digit : Fin B) (i : Fin B)
  | pushDigit (q' : Λ) (d : Turing.Dir) (r : Fin B)
  | pushCopy (q' : Λ) (d : Turing.Dir)
  | pushCopyInc (q' : Λ) (d : Turing.Dir)
  | popDiv (q' : Λ) (d : Turing.Dir) (r : Fin B)
  | popDivInc (q' : Λ) (d : Turing.Dir)
  | popCopy (q' : Λ) (d : Turing.Dir) (r : Fin B)
  | popCopyInc (q' : Λ) (d : Turing.Dir) (r : Fin B)

private def dirToBool : Turing.Dir → Bool
  | .left => false
  | .right => true

private theorem dirToBool_injective : Function.Injective dirToBool := by
  intro a b h
  cases a <;> cases b <;> simp_all [dirToBool]

private theorem finite_sim3State (Γ Λ : Type) [Finite Γ] [Finite Λ] (B : ℕ) :
    Finite (Sim3State Γ Λ B) := by
  let f : Sim3State Γ Λ B →
      (Λ × Γ) ⊕
      (Λ × Bool × Fin B) ⊕
      (Λ × Bool × Fin B × Fin B) ⊕
      (Λ × Bool × Fin B) ⊕
      (Λ × Bool) ⊕
      (Λ × Bool) ⊕
      (Λ × Bool × Fin B) ⊕
      (Λ × Bool) ⊕
      (Λ × Bool × Fin B) ⊕
      (Λ × Bool × Fin B) := fun
    | .main q a => Sum.inl (q, a)
    | .pushMul q d dig => Sum.inr (Sum.inl (q, dirToBool d, dig))
    | .pushAdd q d dig i => Sum.inr (Sum.inr (Sum.inl (q, dirToBool d, dig, i)))
    | .pushDigit q d r => Sum.inr (Sum.inr (Sum.inr (Sum.inl (q, dirToBool d, r))))
    | .pushCopy q d => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (q, dirToBool d)))))
    | .pushCopyInc q d =>
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (q, dirToBool d))))))
    | .popDiv q d r =>
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (q, dirToBool d, r)))))))
    | .popDivInc q d =>
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
          (Sum.inl (q, dirToBool d))))))))
    | .popCopy q d r =>
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
          (Sum.inl (q, dirToBool d, r)))))))))
    | .popCopyInc q d r =>
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
          (Sum.inr (q, dirToBool d, r)))))))))
  exact Finite.of_injective f fun x y h => by
    cases x <;> cases y <;> simp only [f, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq,
      reduceCtorEq] at h
    all_goals first
      | (rcases h with ⟨rfl, rfl⟩; rfl)
      | (rcases h with ⟨rfl, hd⟩; rw [dirToBool_injective hd])
      | (rcases h with ⟨rfl, hd, rfl⟩; rw [dirToBool_injective hd])
      | (rcases h with ⟨rfl, hd, rfl, rfl⟩; rw [dirToBool_injective hd])

private def pushCounter : Turing.Dir → ThreeCounter
  | .left => .c1
  | .right => .c0

private def popCounter : Turing.Dir → ThreeCounter
  | .left => .c0
  | .right => .c1

private noncomputable def blankZeroEquiv (Γ : Type) [Fintype Γ] [Inhabited Γ] :
    Γ ≃ Fin (Fintype.card Γ) :=
  let _ := Classical.decEq Γ
  let f := Fintype.equivFin Γ
  f.trans (Equiv.swap (f default) ⟨0, Fintype.card_pos⟩)

section TM0To3CM

variable {Γ Λ : Type} [Fintype Γ] [Inhabited Γ] [Inhabited Λ]

private theorem blankZeroEquiv_default :
    (blankZeroEquiv Γ default).val = 0 := by
  classical
  simp [blankZeroEquiv]

private noncomputable def digitOf (a : Γ) : Fin (tapeBase Γ) :=
  ⟨(blankZeroEquiv Γ a).val, lt_of_lt_of_le (blankZeroEquiv Γ a).isLt (card_le_tapeBase Γ)⟩

private noncomputable def decodeDigit (r : Fin (tapeBase Γ)) : Γ :=
  if h : r.val < Fintype.card Γ then (blankZeroEquiv Γ).symm ⟨r.val, h⟩ else default

private theorem decodeDigit_digitOf (a : Γ) :
    decodeDigit (digitOf a) = a := by
  simp only [decodeDigit, digitOf, (blankZeroEquiv Γ a).isLt, ↓reduceDIte, Fin.eta,
    Equiv.symm_apply_apply]

private noncomputable def encList (l : List Γ) : ℕ :=
  l.foldr (fun a acc => (blankZeroEquiv Γ a).val + tapeBase Γ * acc) 0

private theorem encList_replicate_default (n : ℕ) :
    encList (List.replicate n (default : Γ)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [List.replicate_succ, encList, List.foldr_cons] at ih ⊢
      rw [ih, blankZeroEquiv_default]
      omega

private theorem encList_append_zero (l₁ l₂ : List Γ) (h₂ : encList l₂ = 0) :
    encList (l₁ ++ l₂) = encList l₁ := by
  induction l₁ with
  | nil => simpa [encList] using h₂
  | cons a t ih =>
      simp only [List.cons_append, encList, List.foldr_cons] at ih ⊢
      rw [ih]

private theorem encList_blankExtends {l₁ l₂ : List Γ} (h : BlankExtends l₁ l₂) :
    encList l₁ = encList l₂ := by
  rcases h with ⟨n, rfl⟩
  exact (encList_append_zero l₁ (List.replicate n default) (encList_replicate_default n)).symm

private noncomputable def encListBlank (l : ListBlank Γ) : ℕ :=
  l.liftOn encList fun _ _ h => encList_blankExtends h

private theorem encListBlank_mk (l : List Γ) :
    encListBlank (ListBlank.mk l) = encList l := rfl

private theorem encListBlank_cons (a : Γ) (l : ListBlank Γ) :
    encListBlank (l.cons a) = (blankZeroEquiv Γ a).val + tapeBase Γ * encListBlank l := by
  induction l using ListBlank.induction_on with
  | h xs => rfl

private theorem encListBlank_eq (l : ListBlank Γ) :
    encListBlank l = (blankZeroEquiv Γ l.head).val + tapeBase Γ * encListBlank l.tail := by
  conv_lhs => rw [← ListBlank.cons_head_tail l]
  exact encListBlank_cons l.head l.tail

private theorem encListBlank_mod (l : ListBlank Γ) :
    encListBlank l % tapeBase Γ = (blankZeroEquiv Γ l.head).val := by
  rw [encListBlank_eq l, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le (blankZeroEquiv Γ l.head).isLt (card_le_tapeBase Γ))

private theorem encListBlank_div (l : ListBlank Γ) :
    encListBlank l / tapeBase Γ = encListBlank l.tail := by
  have hB : 0 < tapeBase Γ := lt_of_lt_of_le (by omega) (two_le_tapeBase Γ)
  rw [encListBlank_eq l, Nat.add_mul_div_left _ _ hB,
    Nat.div_eq_of_lt (lt_of_lt_of_le (blankZeroEquiv Γ l.head).isLt (card_le_tapeBase Γ)),
    Nat.zero_add]

private theorem decodeDigit_encListBlank_mod (l : ListBlank Γ) :
    decodeDigit ⟨encListBlank l % tapeBase Γ,
      Nat.mod_lt _ (lt_of_lt_of_le (by omega) (two_le_tapeBase Γ))⟩ = l.head := by
  have h : (⟨encListBlank l % tapeBase Γ,
      Nat.mod_lt _ (lt_of_lt_of_le (by omega) (two_le_tapeBase Γ))⟩ : Fin (tapeBase Γ)) =
      digitOf l.head := by
    apply Fin.ext
    exact encListBlank_mod l
  rw [h, decodeDigit_digitOf]

private noncomputable def tm0To3CM (M : TM0.Machine Γ Λ) :
    ThreeCounterMachine (Sim3State Γ Λ (tapeBase Γ)) where
  program s :=
    have hB : 0 < tapeBase Γ := lt_of_lt_of_le (by omega) (two_le_tapeBase Γ)
    match s with
    | .main q a =>
        match M q a with
        | none => none
        | some (q', .write b) => some (.dec .c2 (.main q' b) (.main q' b))
        | some (q', .move d) =>
            let tgt := Sim3State.pushMul q' d (digitOf a)
            some (.dec .c2 tgt tgt)
    | .pushMul q' d dig =>
        let ztgt :=
          if h : 0 < dig.val then Sim3State.pushDigit q' d ⟨dig.val - 1, by omega⟩
          else Sim3State.pushCopy q' d
        some (.dec (pushCounter d) (.pushAdd q' d dig ⟨0, hB⟩) ztgt)
    | .pushAdd q' d dig i =>
        let ntgt :=
          if h : i.val + 1 < tapeBase Γ then Sim3State.pushAdd q' d dig ⟨i.val + 1, h⟩
          else Sim3State.pushMul q' d dig
        some (.inc .c2 ntgt)
    | .pushDigit q' d r =>
        let ntgt :=
          if h : 0 < r.val then Sim3State.pushDigit q' d ⟨r.val - 1, by omega⟩
          else Sim3State.pushCopy q' d
        some (.inc .c2 ntgt)
    | .pushCopy q' d =>
        some (.dec .c2 (.pushCopyInc q' d) (.popDiv q' d ⟨0, hB⟩))
    | .pushCopyInc q' d =>
        some (.inc (pushCounter d) (.pushCopy q' d))
    | .popDiv q' d r =>
        let ptgt :=
          if h : r.val + 1 < tapeBase Γ then Sim3State.popDiv q' d ⟨r.val + 1, h⟩
          else Sim3State.popDivInc q' d
        some (.dec (popCounter d) ptgt (.popCopy q' d r))
    | .popDivInc q' d =>
        some (.inc .c2 (.popDiv q' d ⟨0, hB⟩))
    | .popCopy q' d r =>
        some (.dec .c2 (.popCopyInc q' d r) (.main q' (decodeDigit r)))
    | .popCopyInc q' d r =>
        some (.inc (popCounter d) (.popCopy q' d r))

private theorem pushAdd_reaches (M : TM0.Machine Γ Λ) (q' : Λ) (d : Turing.Dir)
    (dig : Fin (tapeBase Γ)) :
    ∀ (rem : ℕ) (i : Fin (tapeBase Γ)) (x y z : ℕ),
      rem = tapeBase Γ - 1 - i.val →
      Reaches (step3 (tm0To3CM M)) (.pushAdd q' d dig i, x, y, z)
        (.pushMul q' d dig, x, y, z + (tapeBase Γ - i.val)) := by
  intro rem
  induction rem with
  | zero =>
      intro i x y z hrem
      have hi_lt := i.isLt
      have hi : ¬ (i.val + 1 < tapeBase Γ) := by omega
      have hsub : tapeBase Γ - i.val = 1 := by omega
      rw [hsub]
      refine reaches_single ?_
      simp [step3, tm0To3CM, hi]
  | succ rem ih =>
      intro i x y z hrem
      have hi_lt := i.isLt
      have hi : i.val + 1 < tapeBase Γ := by omega
      have hstep : step3 (tm0To3CM M) (.pushAdd q' d dig i, x, y, z) =
          some (.pushAdd q' d dig ⟨i.val + 1, hi⟩, x, y, z + 1) := by
        simp [step3, tm0To3CM, hi]
      have htail := ih ⟨i.val + 1, hi⟩ x y (z + 1) (by dsimp; omega)
      have hsum : z + 1 + (tapeBase Γ - (i.val + 1)) = z + (tapeBase Γ - i.val) := by omega
      rw [hsum] at htail
      exact reaches_head hstep htail

private theorem pushDigit_reaches (M : TM0.Machine Γ Λ) (q' : Λ) (d : Turing.Dir) :
    ∀ (k : ℕ) (hk : k < tapeBase Γ) (x y z : ℕ),
      Reaches (step3 (tm0To3CM M)) (.pushDigit q' d ⟨k, hk⟩, x, y, z)
        (.pushCopy q' d, x, y, z + k + 1) := by
  intro k
  induction k with
  | zero =>
      intro hk x y z
      refine reaches_single ?_
      simp [step3, tm0To3CM]
  | succ k ih =>
      intro hk x y z
      have hstep : step3 (tm0To3CM M) (.pushDigit q' d ⟨k + 1, hk⟩, x, y, z) =
          some (.pushDigit q' d ⟨k, by omega⟩, x, y, z + 1) := by
        simp [step3, tm0To3CM]
      have htail := ih (by omega) x y (z + 1)
      have hsum : z + 1 + k + 1 = z + (k + 1) + 1 := by omega
      rw [hsum] at htail
      exact reaches_head hstep htail

private theorem pushMul_reaches_left (M : TM0.Machine Γ Λ) (q' : Λ) (dig : Fin (tapeBase Γ))
    (x y : ℕ) :
    ∀ z : ℕ,
      Reaches (step3 (tm0To3CM M)) (.pushMul q' .left dig, x, y, z)
        (.pushCopy q' .left, x, 0, z + tapeBase Γ * y + dig.val) := by
  induction y with
  | zero =>
      intro z
      by_cases hdig : 0 < dig.val
      · have hstep : step3 (tm0To3CM M) (.pushMul q' .left dig, x, 0, z) =
            some (.pushDigit q' .left ⟨dig.val - 1, by omega⟩, x, 0, z) := by
          simp [step3, tm0To3CM, pushCounter, hdig]
        have htail := pushDigit_reaches M q' .left (dig.val - 1) (by omega) x 0 z
        have hsum : z + (dig.val - 1) + 1 = z + tapeBase Γ * 0 + dig.val := by omega
        rw [hsum] at htail
        exact reaches_head hstep htail
      · have hdig0 : dig.val = 0 := by omega
        have hsum : z + tapeBase Γ * 0 + dig.val = z := by omega
        rw [hsum]
        refine reaches_single ?_
        simp [step3, tm0To3CM, pushCounter, hdig]
  | succ y ih =>
      intro z
      have hB : 0 < tapeBase Γ := lt_of_lt_of_le (by omega) (two_le_tapeBase Γ)
      have hstep : step3 (tm0To3CM M) (.pushMul q' .left dig, x, y + 1, z) =
          some (.pushAdd q' .left dig ⟨0, hB⟩, x, y, z) := by
        simp [step3, tm0To3CM, pushCounter]
      have hmid := pushAdd_reaches M q' .left dig (tapeBase Γ - 1) ⟨0, hB⟩ x y z rfl
      simp only [Nat.sub_zero] at hmid
      have htail := ih (z + tapeBase Γ)
      have hsum : z + tapeBase Γ + tapeBase Γ * y + dig.val =
          z + tapeBase Γ * (y + 1) + dig.val := by
        rw [Nat.mul_succ]
        omega
      rw [hsum] at htail
      exact (reaches_head hstep hmid).trans htail

private theorem pushMul_reaches_right (M : TM0.Machine Γ Λ) (q' : Λ) (dig : Fin (tapeBase Γ))
    (x y : ℕ) :
    ∀ z : ℕ,
      Reaches (step3 (tm0To3CM M)) (.pushMul q' .right dig, x, y, z)
        (.pushCopy q' .right, 0, y, z + tapeBase Γ * x + dig.val) := by
  induction x with
  | zero =>
      intro z
      by_cases hdig : 0 < dig.val
      · have hstep : step3 (tm0To3CM M) (.pushMul q' .right dig, 0, y, z) =
            some (.pushDigit q' .right ⟨dig.val - 1, by omega⟩, 0, y, z) := by
          simp [step3, tm0To3CM, pushCounter, hdig]
        have htail := pushDigit_reaches M q' .right (dig.val - 1) (by omega) 0 y z
        have hsum : z + (dig.val - 1) + 1 = z + tapeBase Γ * 0 + dig.val := by omega
        rw [hsum] at htail
        exact reaches_head hstep htail
      · have hdig0 : dig.val = 0 := by omega
        have hsum : z + tapeBase Γ * 0 + dig.val = z := by omega
        rw [hsum]
        refine reaches_single ?_
        simp [step3, tm0To3CM, pushCounter, hdig]
  | succ x ih =>
      intro z
      have hB : 0 < tapeBase Γ := lt_of_lt_of_le (by omega) (two_le_tapeBase Γ)
      have hstep : step3 (tm0To3CM M) (.pushMul q' .right dig, x + 1, y, z) =
          some (.pushAdd q' .right dig ⟨0, hB⟩, x, y, z) := by
        simp [step3, tm0To3CM, pushCounter]
      have hmid := pushAdd_reaches M q' .right dig (tapeBase Γ - 1) ⟨0, hB⟩ x y z rfl
      simp only [Nat.sub_zero] at hmid
      have htail := ih (z + tapeBase Γ)
      have hsum : z + tapeBase Γ + tapeBase Γ * x + dig.val =
          z + tapeBase Γ * (x + 1) + dig.val := by
        rw [Nat.mul_succ]
        omega
      rw [hsum] at htail
      exact (reaches_head hstep hmid).trans htail

private theorem pushCopy_reaches_left (M : TM0.Machine Γ Λ) (q' : Λ) (x : ℕ) :
    ∀ z y : ℕ,
      Reaches (step3 (tm0To3CM M)) (.pushCopy q' .left, x, y, z)
        (.popDiv q' .left ⟨0, lt_of_lt_of_le (by omega) (two_le_tapeBase Γ)⟩, x, y + z, 0) := by
  intro z
  induction z with
  | zero =>
      intro y
      refine reaches_single ?_
      simp [step3, tm0To3CM]
  | succ z ih =>
      intro y
      have h1 : step3 (tm0To3CM M) (.pushCopy q' .left, x, y, z + 1) =
          some (.pushCopyInc q' .left, x, y, z) := by
        simp [step3, tm0To3CM]
      have h2 : step3 (tm0To3CM M) (.pushCopyInc q' .left, x, y, z) =
          some (.pushCopy q' .left, x, y + 1, z) := by
        simp [step3, tm0To3CM, pushCounter]
      have htail := ih (y + 1)
      have hsum : y + 1 + z = y + (z + 1) := by omega
      rw [hsum] at htail
      exact reaches_head h1 (reaches_head h2 htail)

private theorem pushCopy_reaches_right (M : TM0.Machine Γ Λ) (q' : Λ) (y : ℕ) :
    ∀ z x : ℕ,
      Reaches (step3 (tm0To3CM M)) (.pushCopy q' .right, x, y, z)
        (.popDiv q' .right ⟨0, lt_of_lt_of_le (by omega) (two_le_tapeBase Γ)⟩, x + z, y, 0) := by
  intro z
  induction z with
  | zero =>
      intro x
      refine reaches_single ?_
      simp [step3, tm0To3CM]
  | succ z ih =>
      intro x
      have h1 : step3 (tm0To3CM M) (.pushCopy q' .right, x, y, z + 1) =
          some (.pushCopyInc q' .right, x, y, z) := by
        simp [step3, tm0To3CM]
      have h2 : step3 (tm0To3CM M) (.pushCopyInc q' .right, x, y, z) =
          some (.pushCopy q' .right, x + 1, y, z) := by
        simp [step3, tm0To3CM, pushCounter]
      have htail := ih (x + 1)
      have hsum : x + 1 + z = x + (z + 1) := by omega
      rw [hsum] at htail
      exact reaches_head h1 (reaches_head h2 htail)

private theorem popDiv_block_left (M : TM0.Machine Γ Λ) (q' : Λ) (y z : ℕ) :
    ∀ (rem : ℕ) (r : Fin (tapeBase Γ)) (rest : ℕ),
      rem = tapeBase Γ - 1 - r.val →
      Reaches (step3 (tm0To3CM M)) (.popDiv q' .left r, (tapeBase Γ - r.val) + rest, y, z)
        (.popDiv q' .left ⟨0, lt_of_lt_of_le (by omega) (two_le_tapeBase Γ)⟩, rest, y, z + 1) := by
  intro rem
  induction rem with
  | zero =>
      intro r rest hrem
      have hr_lt := r.isLt
      have hr : ¬ (r.val + 1 < tapeBase Γ) := by omega
      have hsub : tapeBase Γ - r.val = 1 := by omega
      rw [hsub]
      have h1 : step3 (tm0To3CM M) (.popDiv q' .left r, 1 + rest, y, z) =
          some (.popDivInc q' .left, rest, y, z) := by
        simp [step3, tm0To3CM, popCounter, hr]
      have h2 : step3 (tm0To3CM M) (.popDivInc q' .left, rest, y, z) =
          some (.popDiv q' .left ⟨0, lt_of_lt_of_le (by omega) (two_le_tapeBase Γ)⟩,
            rest, y, z + 1) := by
        simp [step3, tm0To3CM]
      exact reaches_head h1 (reaches_single h2)
  | succ rem ih =>
      intro r rest hrem
      have hr_lt := r.isLt
      have hr : r.val + 1 < tapeBase Γ := by omega
      have hpos : 0 < (tapeBase Γ - r.val) + rest := by omega
      have hdec : (tapeBase Γ - r.val) + rest - 1 = (tapeBase Γ - (r.val + 1)) + rest := by omega
      have hstep : step3 (tm0To3CM M) (.popDiv q' .left r, (tapeBase Γ - r.val) + rest, y, z) =
          some (.popDiv q' .left ⟨r.val + 1, hr⟩, (tapeBase Γ - (r.val + 1)) + rest, y, z) := by
        simp [step3, tm0To3CM, popCounter, hpos, hr, hdec]
      exact reaches_head hstep (ih ⟨r.val + 1, hr⟩ rest (by dsimp; omega))

private theorem popDiv_rem_left (M : TM0.Machine Γ Λ) (q' : Λ) (y z : ℕ) :
    ∀ (n : ℕ) (r : Fin (tapeBase Γ)) (h : r.val + n < tapeBase Γ),
      Reaches (step3 (tm0To3CM M)) (.popDiv q' .left r, n, y, z)
        (.popCopy q' .left ⟨r.val + n, h⟩, 0, y, z) := by
  intro n
  induction n with
  | zero =>
      intro r h
      refine reaches_single ?_
      simp [step3, tm0To3CM, popCounter]
  | succ n ih =>
      intro r h
      have hr : r.val + 1 < tapeBase Γ := by omega
      have hstep : step3 (tm0To3CM M) (.popDiv q' .left r, n + 1, y, z) =
          some (.popDiv q' .left ⟨r.val + 1, hr⟩, n, y, z) := by
        simp [step3, tm0To3CM, popCounter, hr]
      have htail := ih ⟨r.val + 1, hr⟩ (by dsimp; omega)
      have hfin : (⟨r.val + 1 + n, by omega⟩ : Fin (tapeBase Γ)) = ⟨r.val + (n + 1), h⟩ := by
        apply Fin.ext
        dsimp
        omega
      rw [hfin] at htail
      exact reaches_head hstep htail

private theorem popDiv_reaches_left (M : TM0.Machine Γ Λ) (q' : Λ) (y : ℕ)
    (rem : Fin (tapeBase Γ)) :
    ∀ (q z : ℕ),
      Reaches (step3 (tm0To3CM M))
        (.popDiv q' .left ⟨0, lt_of_lt_of_le (by omega) (two_le_tapeBase Γ)⟩,
          rem.val + tapeBase Γ * q, y, z)
        (.popCopy q' .left rem, 0, y, z + q) := by
  intro q
  induction q with
  | zero =>
      intro z
      have h0 := popDiv_rem_left M q' y z rem.val
        ⟨0, lt_of_lt_of_le (by omega) (two_le_tapeBase Γ)⟩ (by dsimp; omega)
      simpa using h0
  | succ q ih =>
      intro z
      have hB : 0 < tapeBase Γ := lt_of_lt_of_le (by omega) (two_le_tapeBase Γ)
      have hblk := popDiv_block_left M q' y z (tapeBase Γ - 1) ⟨0, hB⟩
        (rem.val + tapeBase Γ * q) rfl
      have heq : (tapeBase Γ - 0) + (rem.val + tapeBase Γ * q) =
          rem.val + tapeBase Γ * (q + 1) := by
        rw [Nat.mul_succ]
        omega
      rw [heq] at hblk
      have htail := ih (z + 1)
      have hsum : z + 1 + q = z + (q + 1) := by omega
      rw [hsum] at htail
      exact hblk.trans htail

private theorem popDiv_block_right (M : TM0.Machine Γ Λ) (q' : Λ) (x z : ℕ) :
    ∀ (rem : ℕ) (r : Fin (tapeBase Γ)) (rest : ℕ),
      rem = tapeBase Γ - 1 - r.val →
      Reaches (step3 (tm0To3CM M)) (.popDiv q' .right r, x, (tapeBase Γ - r.val) + rest, z)
        (.popDiv q' .right ⟨0, lt_of_lt_of_le (by omega) (two_le_tapeBase Γ)⟩, x, rest, z + 1) := by
  intro rem
  induction rem with
  | zero =>
      intro r rest hrem
      have hr_lt := r.isLt
      have hr : ¬ (r.val + 1 < tapeBase Γ) := by omega
      have hsub : tapeBase Γ - r.val = 1 := by omega
      rw [hsub]
      have h1 : step3 (tm0To3CM M) (.popDiv q' .right r, x, 1 + rest, z) =
          some (.popDivInc q' .right, x, rest, z) := by
        simp [step3, tm0To3CM, popCounter, hr]
      have h2 : step3 (tm0To3CM M) (.popDivInc q' .right, x, rest, z) =
          some (.popDiv q' .right ⟨0, lt_of_lt_of_le (by omega) (two_le_tapeBase Γ)⟩,
            x, rest, z + 1) := by
        simp [step3, tm0To3CM]
      exact reaches_head h1 (reaches_single h2)
  | succ rem ih =>
      intro r rest hrem
      have hr_lt := r.isLt
      have hr : r.val + 1 < tapeBase Γ := by omega
      have hpos : 0 < (tapeBase Γ - r.val) + rest := by omega
      have hdec : (tapeBase Γ - r.val) + rest - 1 = (tapeBase Γ - (r.val + 1)) + rest := by omega
      have hstep : step3 (tm0To3CM M) (.popDiv q' .right r, x, (tapeBase Γ - r.val) + rest, z) =
          some (.popDiv q' .right ⟨r.val + 1, hr⟩, x, (tapeBase Γ - (r.val + 1)) + rest, z) := by
        simp [step3, tm0To3CM, popCounter, hpos, hr, hdec]
      exact reaches_head hstep (ih ⟨r.val + 1, hr⟩ rest (by dsimp; omega))

private theorem popDiv_rem_right (M : TM0.Machine Γ Λ) (q' : Λ) (x z : ℕ) :
    ∀ (n : ℕ) (r : Fin (tapeBase Γ)) (h : r.val + n < tapeBase Γ),
      Reaches (step3 (tm0To3CM M)) (.popDiv q' .right r, x, n, z)
        (.popCopy q' .right ⟨r.val + n, h⟩, x, 0, z) := by
  intro n
  induction n with
  | zero =>
      intro r h
      refine reaches_single ?_
      simp [step3, tm0To3CM, popCounter]
  | succ n ih =>
      intro r h
      have hr : r.val + 1 < tapeBase Γ := by omega
      have hstep : step3 (tm0To3CM M) (.popDiv q' .right r, x, n + 1, z) =
          some (.popDiv q' .right ⟨r.val + 1, hr⟩, x, n, z) := by
        simp [step3, tm0To3CM, popCounter, hr]
      have htail := ih ⟨r.val + 1, hr⟩ (by dsimp; omega)
      have hfin : (⟨r.val + 1 + n, by omega⟩ : Fin (tapeBase Γ)) = ⟨r.val + (n + 1), h⟩ := by
        apply Fin.ext
        dsimp
        omega
      rw [hfin] at htail
      exact reaches_head hstep htail

private theorem popDiv_reaches_right (M : TM0.Machine Γ Λ) (q' : Λ) (x : ℕ)
    (rem : Fin (tapeBase Γ)) :
    ∀ (q z : ℕ),
      Reaches (step3 (tm0To3CM M))
        (.popDiv q' .right ⟨0, lt_of_lt_of_le (by omega) (two_le_tapeBase Γ)⟩,
          x, rem.val + tapeBase Γ * q, z)
        (.popCopy q' .right rem, x, 0, z + q) := by
  intro q
  induction q with
  | zero =>
      intro z
      have h0 := popDiv_rem_right M q' x z rem.val
        ⟨0, lt_of_lt_of_le (by omega) (two_le_tapeBase Γ)⟩ (by dsimp; omega)
      simpa using h0
  | succ q ih =>
      intro z
      have hB : 0 < tapeBase Γ := lt_of_lt_of_le (by omega) (two_le_tapeBase Γ)
      have hblk := popDiv_block_right M q' x z (tapeBase Γ - 1) ⟨0, hB⟩
        (rem.val + tapeBase Γ * q) rfl
      have heq : (tapeBase Γ - 0) + (rem.val + tapeBase Γ * q) =
          rem.val + tapeBase Γ * (q + 1) := by
        rw [Nat.mul_succ]
        omega
      rw [heq] at hblk
      have htail := ih (z + 1)
      have hsum : z + 1 + q = z + (q + 1) := by omega
      rw [hsum] at htail
      exact hblk.trans htail

private theorem popCopy_reaches_left (M : TM0.Machine Γ Λ) (q' : Λ) (r : Fin (tapeBase Γ))
    (y : ℕ) :
    ∀ z x : ℕ,
      Reaches (step3 (tm0To3CM M)) (.popCopy q' .left r, x, y, z)
        (.main q' (decodeDigit r), x + z, y, 0) := by
  intro z
  induction z with
  | zero =>
      intro x
      refine reaches_single ?_
      simp [step3, tm0To3CM]
  | succ z ih =>
      intro x
      have h1 : step3 (tm0To3CM M) (.popCopy q' .left r, x, y, z + 1) =
          some (.popCopyInc q' .left r, x, y, z) := by
        simp [step3, tm0To3CM]
      have h2 : step3 (tm0To3CM M) (.popCopyInc q' .left r, x, y, z) =
          some (.popCopy q' .left r, x + 1, y, z) := by
        simp [step3, tm0To3CM, popCounter]
      have htail := ih (x + 1)
      have hsum : x + 1 + z = x + (z + 1) := by omega
      rw [hsum] at htail
      exact reaches_head h1 (reaches_head h2 htail)

private theorem popCopy_reaches_right (M : TM0.Machine Γ Λ) (q' : Λ) (r : Fin (tapeBase Γ))
    (x : ℕ) :
    ∀ z y : ℕ,
      Reaches (step3 (tm0To3CM M)) (.popCopy q' .right r, x, y, z)
        (.main q' (decodeDigit r), x, y + z, 0) := by
  intro z
  induction z with
  | zero =>
      intro y
      refine reaches_single ?_
      simp [step3, tm0To3CM]
  | succ z ih =>
      intro y
      have h1 : step3 (tm0To3CM M) (.popCopy q' .right r, x, y, z + 1) =
          some (.popCopyInc q' .right r, x, y, z) := by
        simp [step3, tm0To3CM]
      have h2 : step3 (tm0To3CM M) (.popCopyInc q' .right r, x, y, z) =
          some (.popCopy q' .right r, x, y + 1, z) := by
        simp [step3, tm0To3CM, popCounter]
      have htail := ih (y + 1)
      have hsum : y + 1 + z = y + (z + 1) := by omega
      rw [hsum] at htail
      exact reaches_head h1 (reaches_head h2 htail)

private noncomputable def trTM0To3CM (c : TM0.Cfg Γ Λ) :
    Sim3State Γ Λ (tapeBase Γ) × ℕ × ℕ × ℕ :=
  (.main c.q c.Tape.head, encListBlank c.Tape.left, encListBlank c.Tape.right, 0)

private theorem tm0To3CM_respects (M : TM0.Machine Γ Λ) :
    Respects (TM0.step M) (step3 (tm0To3CM M)) (fun c s => trTM0To3CM c = s) := by
  rw [fun_respects]
  rintro ⟨q, ⟨a, L, R⟩⟩
  dsimp only [TM0.step, trTM0To3CM]
  rcases hM : M q a with _ | ⟨q', st⟩
  · simp [FRespects, step3, tm0To3CM, hM]
  · simp only [Option.map_some, FRespects]
    cases st with
    | write b =>
        refine reaches₁_single ?_
        simp [step3, tm0To3CM, hM, Tape.write, trTM0To3CM]
    | move d =>
        have hfirst : step3 (tm0To3CM M)
            (.main q a, encListBlank L, encListBlank R, 0) =
            some (.pushMul q' d (digitOf a), encListBlank L, encListBlank R, 0) := by
          simp [step3, tm0To3CM, hM]
        cases d with
        | left =>
            have h1 := pushMul_reaches_left M q' (digitOf a) (encListBlank L) (encListBlank R) 0
            have h2 := pushCopy_reaches_left M q' (encListBlank L)
              (0 + tapeBase Γ * encListBlank R + (digitOf a).val) 0
            have hRcons : 0 + (0 + tapeBase Γ * encListBlank R + (digitOf a).val) =
                encListBlank (R.cons a) := by
              rw [encListBlank_cons]
              simp only [digitOf]
              omega
            rw [hRcons] at h2
            have hB : 0 < tapeBase Γ := lt_of_lt_of_le (by omega) (two_le_tapeBase Γ)
            have hrem : (⟨encListBlank L % tapeBase Γ, Nat.mod_lt _ hB⟩ : Fin (tapeBase Γ)).val +
                tapeBase Γ * (encListBlank L / tapeBase Γ) = encListBlank L := by
              simpa [Nat.add_comm] using Nat.div_add_mod (encListBlank L) (tapeBase Γ)
            have h3 := popDiv_reaches_left M q' (encListBlank (R.cons a))
              ⟨encListBlank L % tapeBase Γ, Nat.mod_lt _ hB⟩ (encListBlank L / tapeBase Γ) 0
            rw [hrem, Nat.zero_add, encListBlank_div L] at h3
            have h4 := popCopy_reaches_left M q'
              ⟨encListBlank L % tapeBase Γ, Nat.mod_lt _ hB⟩
              (encListBlank (R.cons a)) (encListBlank L.tail) 0
            rw [decodeDigit_encListBlank_mod L, Nat.zero_add] at h4
            simpa only [trTM0To3CM, Tape.move] using
              reaches₁_head' hfirst ((h1.trans h2).trans (h3.trans h4))
        | right =>
            have h1 := pushMul_reaches_right M q' (digitOf a) (encListBlank L) (encListBlank R) 0
            have h2 := pushCopy_reaches_right M q' (encListBlank R)
              (0 + tapeBase Γ * encListBlank L + (digitOf a).val) 0
            have hLcons : 0 + (0 + tapeBase Γ * encListBlank L + (digitOf a).val) =
                encListBlank (L.cons a) := by
              rw [encListBlank_cons]
              simp only [digitOf]
              omega
            rw [hLcons] at h2
            have hB : 0 < tapeBase Γ := lt_of_lt_of_le (by omega) (two_le_tapeBase Γ)
            have hrem : (⟨encListBlank R % tapeBase Γ, Nat.mod_lt _ hB⟩ : Fin (tapeBase Γ)).val +
                tapeBase Γ * (encListBlank R / tapeBase Γ) = encListBlank R := by
              simpa [Nat.add_comm] using Nat.div_add_mod (encListBlank R) (tapeBase Γ)
            have h3 := popDiv_reaches_right M q' (encListBlank (L.cons a))
              ⟨encListBlank R % tapeBase Γ, Nat.mod_lt _ hB⟩ (encListBlank R / tapeBase Γ) 0
            rw [hrem, Nat.zero_add, encListBlank_div R] at h3
            have h4 := popCopy_reaches_right M q'
              ⟨encListBlank R % tapeBase Γ, Nat.mod_lt _ hB⟩
              (encListBlank (L.cons a)) (encListBlank R.tail) 0
            rw [decodeDigit_encListBlank_mod R, Nat.zero_add] at h4
            simpa only [trTM0To3CM, Tape.move] using
              reaches₁_head' hfirst ((h1.trans h2).trans (h3.trans h4))

end TM0To3CM

/-! ### Stage 2: `3CM → 2CM` Compilation via `2^x · 3^y · 5^z` -/

private def primeOf : ThreeCounter → ℕ
  | .c0 => 2
  | .c1 => 3
  | .c2 => 5

private theorem two_le_primeOf (k : ThreeCounter) : 2 ≤ primeOf k := by
  cases k <;> decide

private theorem primeOf_le_five (k : ThreeCounter) : primeOf k ≤ 5 := by
  cases k <;> decide

private def encTriple (x y z : ℕ) : ℕ :=
  2 ^ x * 3 ^ y * 5 ^ z

private theorem encTriple_inc (k : ThreeCounter) (x y z : ℕ) :
    match k with
    | .c0 => encTriple (x + 1) y z = primeOf .c0 * encTriple x y z
    | .c1 => encTriple x (y + 1) z = primeOf .c1 * encTriple x y z
    | .c2 => encTriple x y (z + 1) = primeOf .c2 * encTriple x y z := by
  cases k with
  | c0 =>
      simp only [encTriple, primeOf, pow_succ']
      ac_rfl
  | c1 =>
      simp only [encTriple, primeOf, pow_succ']
      ac_rfl
  | c2 =>
      simp only [encTriple, primeOf, pow_succ']
      ac_rfl

private theorem not_dvd_pow_of_prime {p q : ℕ} (hp : Nat.Prime p) (hq : ¬ p ∣ q) (n : ℕ) :
    ¬ p ∣ q ^ n := fun h => hq (hp.dvd_of_dvd_pow h)

private theorem two_dvd_encTriple_iff (x y z : ℕ) :
    2 ∣ encTriple x y z ↔ 0 < x := by
  constructor
  · intro h
    by_contra hx
    have hx0 : x = 0 := by omega
    subst hx0
    simp only [encTriple, pow_zero, one_mul] at h
    rcases Nat.prime_two.dvd_mul.mp h with h3 | h5
    · exact not_dvd_pow_of_prime Nat.prime_two (by decide) y h3
    · exact not_dvd_pow_of_prime Nat.prime_two (by decide) z h5
  · intro hx
    obtain ⟨x', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x ≠ 0)
    rw [encTriple, pow_succ', mul_assoc, mul_assoc]
    exact dvd_mul_right 2 _

private theorem three_dvd_encTriple_iff (x y z : ℕ) :
    3 ∣ encTriple x y z ↔ 0 < y := by
  constructor
  · intro h
    by_contra hy
    have hy0 : y = 0 := by omega
    subst hy0
    simp only [encTriple, pow_zero, mul_one] at h
    rcases Nat.prime_three.dvd_mul.mp h with h2 | h5
    · exact not_dvd_pow_of_prime Nat.prime_three (by decide) x h2
    · exact not_dvd_pow_of_prime Nat.prime_three (by decide) z h5
  · intro hy
    obtain ⟨y', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : y ≠ 0)
    have hmul : encTriple x (y' + 1) z = 3 * encTriple x y' z := by
      simpa [primeOf] using encTriple_inc .c1 x y' z
    rw [hmul]
    exact dvd_mul_right 3 _

private theorem five_dvd_encTriple_iff (x y z : ℕ) :
    5 ∣ encTriple x y z ↔ 0 < z := by
  constructor
  · intro h
    by_contra hz
    have hz0 : z = 0 := by omega
    subst hz0
    simp only [encTriple, pow_zero, mul_one] at h
    rcases Nat.prime_five.dvd_mul.mp h with h2 | h3
    · exact not_dvd_pow_of_prime Nat.prime_five (by decide) x h2
    · exact not_dvd_pow_of_prime Nat.prime_five (by decide) y h3
  · intro hz
    obtain ⟨z', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : z ≠ 0)
    have hmul : encTriple x y (z' + 1) = 5 * encTriple x y z' := by
      simpa [primeOf] using encTriple_inc .c2 x y z'
    rw [hmul]
    exact dvd_mul_right 5 _

private inductive Sim2State (S : Type*) where
  | halt
  | sim (s : S)
  | mulAdd (s : S) (i : Fin 5)
  | copyBack (next : S)
  | copyBackInc (next : S)
  | divStep (s : S) (r : Fin 5)
  | divInc (s : S)
  | restoreRem (s : S) (r : Fin 5)
  | restoreLoop (s : S)
  | restoreAdd (s : S) (i : Fin 5)
deriving DecidableEq

private theorem finite_sim2State {S : Type*} [Finite S] : Finite (Sim2State S) := by
  let f : Sim2State S →
      Unit ⊕ S ⊕ (S × Fin 5) ⊕ S ⊕ S ⊕ (S × Fin 5) ⊕ S ⊕ (S × Fin 5) ⊕ S ⊕ (S × Fin 5) := fun
    | .halt => Sum.inl ()
    | .sim s => Sum.inr (Sum.inl s)
    | .mulAdd s i => Sum.inr (Sum.inr (Sum.inl (s, i)))
    | .copyBack n => Sum.inr (Sum.inr (Sum.inr (Sum.inl n)))
    | .copyBackInc n => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl n))))
    | .divStep s r => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (s, r))))))
    | .divInc s => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl s))))))
    | .restoreRem s r =>
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (s, r))))))))
    | .restoreLoop s =>
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl s))))))))
    | .restoreAdd s i =>
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
          (Sum.inr (s, i)))))))))
  exact Finite.of_injective f fun x y h => by
    cases x <;> cases y <;> simp only [f, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq,
      reduceCtorEq] at h
    all_goals first
      | rfl
      | (subst h; rfl)
      | (rcases h with ⟨rfl, rfl⟩; rfl)

private def target2 {S : Type*} (M₃ : ThreeCounterMachine S) (s : S) : Sim2State S :=
  match M₃.program s with
  | none => .halt
  | some _ => .sim s

private def threeCMTo2CM {S : Type*} (M₃ : ThreeCounterMachine S) :
    TwoCounterMachine (Sim2State S) where
  terminal := .halt
  tau st :=
    match st.1 with
    | .halt => .inc .A .halt
    | .sim s =>
        match M₃.program s with
        | none => .inc .A .halt
        | some (.inc _ next) => .dec .A (.mulAdd s ⟨0, by omega⟩) (.copyBack next)
        | some (.dec _ pos _) => .dec .A (.divStep s ⟨1, by omega⟩) (.copyBack pos)
    | .mulAdd s i =>
        let p :=
          match M₃.program s with
          | some (.inc k _) => primeOf k
          | _ => 2
        let ntgt :=
          if h : i.val + 1 < p then
            Sim2State.mulAdd s ⟨i.val + 1, by
              cases hprog : M₃.program s with
              | none => simp only [p, hprog] at h; omega
              | some ins =>
                  cases ins with
                  | inc k _ =>
                      have hk := primeOf_le_five k
                      simp only [p, hprog] at h; omega
                  | dec _ _ _ => simp only [p, hprog] at h; omega⟩
          else Sim2State.sim s
        .inc .B ntgt
    | .copyBack next => .dec .B (.copyBackInc next) (target2 M₃ next)
    | .copyBackInc next => .inc .A (.copyBack next)
    | .divStep s r =>
        let p :=
          match M₃.program s with
          | some (.dec k _ _) => primeOf k
          | _ => 2
        let ptgt :=
          if h : r.val + 1 < p then
            Sim2State.divStep s ⟨r.val + 1, by
              cases hprog : M₃.program s with
              | none => simp only [p, hprog] at h; omega
              | some ins =>
                  cases ins with
                  | inc _ _ => simp only [p, hprog] at h; omega
                  | dec k _ _ =>
                      have hk := primeOf_le_five k
                      simp only [p, hprog] at h; omega⟩
          else Sim2State.divInc s
        .dec .A ptgt (.restoreRem s r)
    | .divInc s => .inc .B (.sim s)
    | .restoreRem s r =>
        let ntgt :=
          if h : 1 < r.val then Sim2State.restoreRem s ⟨r.val - 1, by omega⟩
          else Sim2State.restoreLoop s
        .inc .A ntgt
    | .restoreLoop s =>
        let zero :=
          match M₃.program s with
          | some (.dec _ _ z) => target2 M₃ z
          | _ => .halt
        .dec .B (.restoreAdd s ⟨0, by omega⟩) zero
    | .restoreAdd s i =>
        let p :=
          match M₃.program s with
          | some (.dec k _ _) => primeOf k
          | _ => 2
        let ntgt :=
          if h : i.val + 1 < p then
            Sim2State.restoreAdd s ⟨i.val + 1, by
              cases hprog : M₃.program s with
              | none => simp only [p, hprog] at h; omega
              | some ins =>
                  cases ins with
                  | inc _ _ => simp only [p, hprog] at h; omega
                  | dec k _ _ =>
                      have hk := primeOf_le_five k
                      simp only [p, hprog] at h; omega⟩
          else Sim2State.restoreLoop s
        .inc .A ntgt

section ThreeToTwoProofs

variable {S : Type*} [DecidableEq S]

private theorem step2_ne (M₃ : ThreeCounterMachine S) {st : Sim2State S} (h : st ≠ .halt)
    (p q : ℕ) :
    (threeCMTo2CM M₃).step (st, p, q) = match (threeCMTo2CM M₃).tau ⟨st, h⟩ with
      | .inc .A sk => some (sk, p + 1, q)
      | .dec .A sk sl => if p > 0 then some (sk, p - 1, q) else some (sl, 0, q)
      | .inc .B sk => some (sk, p, q + 1)
      | .dec .B sk sl => if q > 0 then some (sk, p, q - 1) else some (sl, p, 0) := by
  rw [(threeCMTo2CM M₃).step_of_ne_terminal h p q]
  cases (threeCMTo2CM M₃).tau ⟨st, h⟩ with
  | inc c _ => cases c <;> rfl
  | dec c _ _ => cases c <;> rfl

private theorem copyBack_reaches (M₃ : ThreeCounterMachine S) (next : S) :
    ∀ b a : ℕ,
      Reaches (threeCMTo2CM M₃).step (.copyBack next, a, b) (target2 M₃ next, a + b, 0) := by
  intro b
  induction b with
  | zero =>
      intro a
      refine reaches_single ?_
      rw [step2_ne _ (by simp)]
      simp [threeCMTo2CM]
  | succ b ih =>
      intro a
      have h1 : (threeCMTo2CM M₃).step (.copyBack next, a, b + 1) =
          some (.copyBackInc next, a, b) := by
        rw [step2_ne _ (by simp)]
        simp [threeCMTo2CM]
      have h2 : (threeCMTo2CM M₃).step (.copyBackInc next, a, b) =
          some (.copyBack next, a + 1, b) := by
        rw [step2_ne _ (by simp)]
        simp [threeCMTo2CM]
      have htail := ih (a + 1)
      have hsum : a + 1 + b = a + (b + 1) := by omega
      rw [hsum] at htail
      exact reaches_head h1 (reaches_head h2 htail)

private theorem mulAdd_reaches (M₃ : ThreeCounterMachine S) {s : S} {k : ThreeCounter} {next : S}
    (hprog : M₃.program s = some (.inc k next)) :
    ∀ (rem : ℕ) (i : Fin 5) (_ : i.val < primeOf k) (a b : ℕ),
      rem = primeOf k - 1 - i.val →
      Reaches (threeCMTo2CM M₃).step (.mulAdd s i, a, b)
        (.sim s, a, b + (primeOf k - i.val)) := by
  intro rem
  induction rem with
  | zero =>
      intro i hi a b hrem
      have hlt : ¬ (i.val + 1 < primeOf k) := by omega
      have hsub : primeOf k - i.val = 1 := by omega
      rw [hsub]
      refine reaches_single ?_
      rw [step2_ne _ (by simp)]
      simp [threeCMTo2CM, hprog, hlt]
  | succ rem ih =>
      intro i hi a b hrem
      have hlt : i.val + 1 < primeOf k := by omega
      have h5 : i.val + 1 < 5 := lt_of_lt_of_le hlt (primeOf_le_five k)
      have hstep : (threeCMTo2CM M₃).step (.mulAdd s i, a, b) =
          some (.mulAdd s ⟨i.val + 1, h5⟩, a, b + 1) := by
        rw [step2_ne _ (by simp)]
        simp [threeCMTo2CM, hprog, hlt]
      have htail := ih ⟨i.val + 1, h5⟩ hlt a (b + 1) (by dsimp; omega)
      have hsum : b + 1 + (primeOf k - (i.val + 1)) = b + (primeOf k - i.val) := by omega
      rw [hsum] at htail
      exact reaches_head hstep htail

private theorem sim_inc_reaches (M₃ : ThreeCounterMachine S) {s : S} {k : ThreeCounter}
    {next : S} (hprog : M₃.program s = some (.inc k next)) :
    ∀ a b : ℕ,
      Reaches₁ (threeCMTo2CM M₃).step (.sim s, a, b) (.copyBack next, 0, b + primeOf k * a) := by
  intro a
  induction a with
  | zero =>
      intro b
      refine reaches₁_single ?_
      rw [step2_ne _ (by simp)]
      simp [threeCMTo2CM, hprog]
  | succ a ih =>
      intro b
      have hkp : 0 < primeOf k := lt_of_lt_of_le (by omega) (two_le_primeOf k)
      have hstep : (threeCMTo2CM M₃).step (.sim s, a + 1, b) =
          some (.mulAdd s ⟨0, by omega⟩, a, b) := by
        rw [step2_ne _ (by simp)]
        simp [threeCMTo2CM, hprog]
      have hmid := mulAdd_reaches M₃ hprog (primeOf k - 1) ⟨0, by omega⟩ hkp a b rfl
      simp only [Nat.sub_zero] at hmid
      have htail := ih (b + primeOf k)
      have hsum : b + primeOf k + primeOf k * a = b + primeOf k * (a + 1) := by
        rw [Nat.mul_succ]
        omega
      rw [hsum] at htail
      exact reaches₁_head' hstep (hmid.trans htail.to_reflTransGen)

private theorem divStep_block (M₃ : ThreeCounterMachine S) {s : S} {k : ThreeCounter}
    {pos zero : S} (hprog : M₃.program s = some (.dec k pos zero)) :
    ∀ (rem : ℕ) (r : Fin 5) (_ : 1 ≤ r.val ∧ r.val < primeOf k) (rest b : ℕ),
      rem = primeOf k - 1 - r.val →
      Reaches (threeCMTo2CM M₃).step (.divStep s r, (primeOf k - r.val) + rest, b)
        (.sim s, rest, b + 1) := by
  intro rem
  induction rem with
  | zero =>
      intro r hr rest b hrem
      have hlt : ¬ (r.val + 1 < primeOf k) := by omega
      have hsub : primeOf k - r.val = 1 := by omega
      rw [hsub]
      have h1 : (threeCMTo2CM M₃).step (.divStep s r, 1 + rest, b) =
          some (.divInc s, rest, b) := by
        rw [step2_ne _ (by simp)]
        simp [threeCMTo2CM, hprog, hlt]
      have h2 : (threeCMTo2CM M₃).step (.divInc s, rest, b) =
          some (.sim s, rest, b + 1) := by
        rw [step2_ne _ (by simp)]
        simp [threeCMTo2CM]
      exact reaches_head h1 (reaches_single h2)
  | succ rem ih =>
      intro r hr rest b hrem
      have hlt : r.val + 1 < primeOf k := by omega
      have h5 : r.val + 1 < 5 := lt_of_lt_of_le hlt (primeOf_le_five k)
      have hpos : 0 < (primeOf k - r.val) + rest := by omega
      have hdec : (primeOf k - r.val) + rest - 1 = (primeOf k - (r.val + 1)) + rest := by omega
      have hstep : (threeCMTo2CM M₃).step (.divStep s r, (primeOf k - r.val) + rest, b) =
          some (.divStep s ⟨r.val + 1, h5⟩, (primeOf k - (r.val + 1)) + rest, b) := by
        rw [step2_ne _ (by simp)]
        simp [threeCMTo2CM, hprog, hpos, hlt, hdec]
      exact reaches_head hstep (ih ⟨r.val + 1, h5⟩ ⟨by dsimp; omega, hlt⟩ rest b (by dsimp; omega))

private theorem sim_div_quot (M₃ : ThreeCounterMachine S) {s : S} {k : ThreeCounter}
    {pos zero : S} (hprog : M₃.program s = some (.dec k pos zero)) (r0 : ℕ) :
    ∀ q b : ℕ,
      Reaches (threeCMTo2CM M₃).step (.sim s, r0 + primeOf k * q, b) (.sim s, r0, b + q) := by
  intro q
  induction q with
  | zero =>
      intro b
      simpa using reaches_refl (f := (threeCMTo2CM M₃).step) (.sim s, r0, b)
  | succ q ih =>
      intro b
      have hk2 : 2 ≤ primeOf k := two_le_primeOf k
      have hpos : 0 < r0 + primeOf k * (q + 1) := by
        rw [Nat.mul_succ]
        omega
      have hdec : r0 + primeOf k * (q + 1) - 1 =
          (primeOf k - 1) + (r0 + primeOf k * q) := by
        rw [Nat.mul_succ]
        omega
      have hstep : (threeCMTo2CM M₃).step (.sim s, r0 + primeOf k * (q + 1), b) =
          some (.divStep s ⟨1, by omega⟩, (primeOf k - 1) + (r0 + primeOf k * q), b) := by
        rw [step2_ne _ (by simp)]
        simp [threeCMTo2CM, hprog, hpos, hdec]
      have hblk := divStep_block M₃ hprog (primeOf k - 2) ⟨1, by omega⟩
        ⟨le_rfl, by dsimp; omega⟩ (r0 + primeOf k * q) b (by dsimp; omega)
      have htail := ih (b + 1)
      have hsum : b + 1 + q = b + (q + 1) := by omega
      rw [hsum] at htail
      exact (reaches_head hstep hblk).trans htail

private theorem divStep_rem (M₃ : ThreeCounterMachine S) {s : S} {k : ThreeCounter}
    {pos zero : S} (hprog : M₃.program s = some (.dec k pos zero)) :
    ∀ (n : ℕ) (r : Fin 5) (h : r.val + n < primeOf k) (b : ℕ),
      Reaches (threeCMTo2CM M₃).step (.divStep s r, n, b)
        (.restoreRem s ⟨r.val + n, lt_of_lt_of_le h (primeOf_le_five k)⟩, 0, b) := by
  intro n
  induction n with
  | zero =>
      intro r h b
      refine reaches_single ?_
      rw [step2_ne _ (by simp)]
      simp [threeCMTo2CM, hprog]
  | succ n ih =>
      intro r h b
      have hlt : r.val + 1 < primeOf k := by omega
      have h5 : r.val + 1 < 5 := lt_of_lt_of_le hlt (primeOf_le_five k)
      have hstep : (threeCMTo2CM M₃).step (.divStep s r, n + 1, b) =
          some (.divStep s ⟨r.val + 1, h5⟩, n, b) := by
        rw [step2_ne _ (by simp)]
        simp [threeCMTo2CM, hprog, hlt]
      have htail := ih ⟨r.val + 1, h5⟩ (by dsimp; omega) b
      have hfin : (⟨r.val + 1 + n, lt_of_lt_of_le (by omega) (primeOf_le_five k)⟩ : Fin 5) =
          ⟨r.val + (n + 1), lt_of_lt_of_le h (primeOf_le_five k)⟩ := by
        apply Fin.ext
        dsimp
        omega
      rw [hfin] at htail
      exact reaches_head hstep htail

private theorem restoreRem_reaches (M₃ : ThreeCounterMachine S) (s : S) :
    ∀ (r : ℕ) (_ : 1 ≤ r) (hr5 : r < 5) (a b : ℕ),
      Reaches (threeCMTo2CM M₃).step (.restoreRem s ⟨r, hr5⟩, a, b)
        (.restoreLoop s, a + r, b) := by
  intro r
  induction r with
  | zero => intro hr1; omega
  | succ r ih =>
      intro _ hr5 a b
      by_cases hr : 1 < r + 1
      · have hstep : (threeCMTo2CM M₃).step (.restoreRem s ⟨r + 1, hr5⟩, a, b) =
            some (.restoreRem s ⟨r, by omega⟩, a + 1, b) := by
          rw [step2_ne _ (by simp)]
          simp [threeCMTo2CM, hr]
        have htail := ih (by omega) (by omega) (a + 1) b
        have hsum : a + 1 + r = a + (r + 1) := by omega
        rw [hsum] at htail
        exact reaches_head hstep htail
      · have hr0 : r = 0 := by omega
        subst hr0
        refine reaches_single ?_
        rw [step2_ne _ (by simp)]
        simp [threeCMTo2CM]

private theorem restoreAdd_reaches (M₃ : ThreeCounterMachine S) {s : S} {k : ThreeCounter}
    {pos zero : S} (hprog : M₃.program s = some (.dec k pos zero)) :
    ∀ (rem : ℕ) (i : Fin 5) (_ : i.val < primeOf k) (a b : ℕ),
      rem = primeOf k - 1 - i.val →
      Reaches (threeCMTo2CM M₃).step (.restoreAdd s i, a, b)
        (.restoreLoop s, a + (primeOf k - i.val), b) := by
  intro rem
  induction rem with
  | zero =>
      intro i hi a b hrem
      have hlt : ¬ (i.val + 1 < primeOf k) := by omega
      have hsub : primeOf k - i.val = 1 := by omega
      rw [hsub]
      refine reaches_single ?_
      rw [step2_ne _ (by simp)]
      simp [threeCMTo2CM, hprog, hlt]
  | succ rem ih =>
      intro i hi a b hrem
      have hlt : i.val + 1 < primeOf k := by omega
      have h5 : i.val + 1 < 5 := lt_of_lt_of_le hlt (primeOf_le_five k)
      have hstep : (threeCMTo2CM M₃).step (.restoreAdd s i, a, b) =
          some (.restoreAdd s ⟨i.val + 1, h5⟩, a + 1, b) := by
        rw [step2_ne _ (by simp)]
        simp [threeCMTo2CM, hprog, hlt]
      have htail := ih ⟨i.val + 1, h5⟩ hlt (a + 1) b (by dsimp; omega)
      have hsum : a + 1 + (primeOf k - (i.val + 1)) = a + (primeOf k - i.val) := by omega
      rw [hsum] at htail
      exact reaches_head hstep htail

private theorem restoreLoop_reaches (M₃ : ThreeCounterMachine S) {s : S} {k : ThreeCounter}
    {pos zero : S} (hprog : M₃.program s = some (.dec k pos zero)) :
    ∀ b a : ℕ,
      Reaches (threeCMTo2CM M₃).step (.restoreLoop s, a, b)
        (target2 M₃ zero, a + primeOf k * b, 0) := by
  intro b
  induction b with
  | zero =>
      intro a
      refine reaches_single ?_
      rw [step2_ne _ (by simp)]
      simp [threeCMTo2CM, hprog]
  | succ b ih =>
      intro a
      have hkp : 0 < primeOf k := lt_of_lt_of_le (by omega) (two_le_primeOf k)
      have hstep : (threeCMTo2CM M₃).step (.restoreLoop s, a, b + 1) =
          some (.restoreAdd s ⟨0, by omega⟩, a, b) := by
        rw [step2_ne _ (by simp)]
        simp [threeCMTo2CM, hprog]
      have hmid := restoreAdd_reaches M₃ hprog (primeOf k - 1) ⟨0, by omega⟩ hkp a b rfl
      simp only [Nat.sub_zero] at hmid
      have htail := ih (a + primeOf k)
      have hsum : a + primeOf k + primeOf k * b = a + primeOf k * (b + 1) := by
        rw [Nat.mul_succ]
        omega
      rw [hsum] at htail
      exact (reaches_head hstep hmid).trans htail

private def tr3To2 (M₃ : ThreeCounterMachine S) : S × ℕ × ℕ × ℕ → ID (Sim2State S)
  | (s, x, y, z) => (target2 M₃ s, encTriple x y z, 0)

private theorem sim_dec_pos_reaches (M₃ : ThreeCounterMachine S) {s : S} {k : ThreeCounter}
    {pos zero : S} (hprog : M₃.program s = some (.dec k pos zero)) (q : ℕ) :
    Reaches₁ (threeCMTo2CM M₃).step (.sim s, primeOf k * q, 0) (target2 M₃ pos, q, 0) := by
  have h1 := sim_div_quot M₃ hprog 0 q 0
  simp only [Nat.zero_add] at h1
  have h2 : (threeCMTo2CM M₃).step (.sim s, 0, q) = some (.copyBack pos, 0, q) := by
    rw [step2_ne _ (by simp)]
    simp [threeCMTo2CM, hprog]
  have h3 := copyBack_reaches M₃ pos q 0
  simp only [Nat.zero_add] at h3
  exact reaches₁_trans_left (reaches₁_tail' h1 h2) h3

private theorem sim_dec_zero_reaches (M₃ : ThreeCounterMachine S) {s : S} {k : ThreeCounter}
    {pos zero : S} (hprog : M₃.program s = some (.dec k pos zero))
    {a : ℕ} (hndvd : ¬ primeOf k ∣ a) :
    Reaches₁ (threeCMTo2CM M₃).step (.sim s, a, 0) (target2 M₃ zero, a, 0) := by
  have hkp : 0 < primeOf k := lt_of_lt_of_le (by omega) (two_le_primeOf k)
  let r := a % primeOf k
  let q := a / primeOf k
  have hr_lt : r < primeOf k := Nat.mod_lt a hkp
  have hr_pos : 1 ≤ r := by
    have hne : r ≠ 0 := fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0)
    omega
  have ha_eq : r + primeOf k * q = a := by
    simpa [r, q, Nat.add_comm] using Nat.div_add_mod a (primeOf k)
  have h1 := sim_div_quot M₃ hprog r q 0
  rw [ha_eq, Nat.zero_add] at h1
  have h2 : (threeCMTo2CM M₃).step (.sim s, r, q) =
      some (.divStep s ⟨1, by omega⟩, r - 1, q) := by
    have hr0 : 0 < r := by omega
    rw [step2_ne _ (by simp)]
    simp [threeCMTo2CM, hprog, hr0]
  have h3 := divStep_rem M₃ hprog (r - 1) ⟨1, by omega⟩ (by dsimp; omega) q
  have hfin : (⟨1 + (r - 1), lt_of_lt_of_le (by omega) (primeOf_le_five k)⟩ : Fin 5) =
      ⟨r, lt_of_lt_of_le hr_lt (primeOf_le_five k)⟩ := by
    apply Fin.ext
    dsimp
    omega
  rw [hfin] at h3
  have h4 := restoreRem_reaches M₃ s r hr_pos (lt_of_lt_of_le hr_lt (primeOf_le_five k)) 0 q
  rw [Nat.zero_add] at h4
  have h5 := restoreLoop_reaches M₃ hprog q r
  rw [ha_eq] at h5
  exact reaches₁_trans_left (reaches₁_tail' h1 h2) ((h3.trans h4).trans h5)

private theorem threeCMTo2CM_respects (M₃ : ThreeCounterMachine S) :
    Respects (step3 M₃) (threeCMTo2CM M₃).step (fun c s => tr3To2 M₃ c = s) := by
  rw [fun_respects]
  rintro ⟨s, x, y, z⟩
  dsimp only [step3, tr3To2, target2]
  rcases hprog : M₃.program s with _ | ins
  · exact (threeCMTo2CM M₃).step_terminal (encTriple x y z) 0
  · simp only [FRespects]
    cases ins with
    | inc k next =>
        cases k with
        | c0 =>
            have h1 := sim_inc_reaches M₃ hprog (encTriple x y z) 0
            have h2 := copyBack_reaches M₃ next (0 + primeOf .c0 * encTriple x y z) 0
            have hinc : 0 + (0 + primeOf .c0 * encTriple x y z) = encTriple (x + 1) y z := by
              rw [encTriple_inc .c0 x y z]; omega
            rw [hinc] at h2
            exact reaches₁_trans_left h1 h2
        | c1 =>
            have h1 := sim_inc_reaches M₃ hprog (encTriple x y z) 0
            have h2 := copyBack_reaches M₃ next (0 + primeOf .c1 * encTriple x y z) 0
            have hinc : 0 + (0 + primeOf .c1 * encTriple x y z) = encTriple x (y + 1) z := by
              rw [encTriple_inc .c1 x y z]; omega
            rw [hinc] at h2
            exact reaches₁_trans_left h1 h2
        | c2 =>
            have h1 := sim_inc_reaches M₃ hprog (encTriple x y z) 0
            have h2 := copyBack_reaches M₃ next (0 + primeOf .c2 * encTriple x y z) 0
            have hinc : 0 + (0 + primeOf .c2 * encTriple x y z) = encTriple x y (z + 1) := by
              rw [encTriple_inc .c2 x y z]; omega
            rw [hinc] at h2
            exact reaches₁_trans_left h1 h2
    | dec k pos zero =>
        cases k with
        | c0 =>
            by_cases hx : x > 0
            · simp only [hx, ↓reduceIte]
              obtain ⟨x', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x ≠ 0)
              have hmul : encTriple (x' + 1) y z = primeOf .c0 * encTriple x' y z :=
                encTriple_inc .c0 x' y z
              simpa [hmul, tr3To2] using sim_dec_pos_reaches M₃ hprog (encTriple x' y z)
            · simp only [hx, ↓reduceIte]
              have hx0 : x = 0 := by omega
              subst hx0
              have hndvd : ¬ primeOf .c0 ∣ encTriple 0 y z := by
                rw [primeOf, two_dvd_encTriple_iff]
                omega
              simpa [tr3To2] using sim_dec_zero_reaches M₃ hprog hndvd
        | c1 =>
            by_cases hy : y > 0
            · simp only [hy, ↓reduceIte]
              obtain ⟨y', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : y ≠ 0)
              have hmul : encTriple x (y' + 1) z = primeOf .c1 * encTriple x y' z :=
                encTriple_inc .c1 x y' z
              simpa [hmul, tr3To2] using sim_dec_pos_reaches M₃ hprog (encTriple x y' z)
            · simp only [hy, ↓reduceIte]
              have hy0 : y = 0 := by omega
              subst hy0
              have hndvd : ¬ primeOf .c1 ∣ encTriple x 0 z := by
                rw [primeOf, three_dvd_encTriple_iff]
                omega
              simpa [tr3To2] using sim_dec_zero_reaches M₃ hprog hndvd
        | c2 =>
            by_cases hz : z > 0
            · simp only [hz, ↓reduceIte]
              obtain ⟨z', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : z ≠ 0)
              have hmul : encTriple x y (z' + 1) = primeOf .c2 * encTriple x y z' :=
                encTriple_inc .c2 x y z'
              simpa [hmul, tr3To2] using sim_dec_pos_reaches M₃ hprog (encTriple x y z')
            · simp only [hz, ↓reduceIte]
              have hz0 : z = 0 := by omega
              subst hz0
              have hndvd : ¬ primeOf .c2 ∣ encTriple x y 0 := by
                rw [primeOf, five_dvd_encTriple_iff]
                omega
              simpa [tr3To2] using sim_dec_zero_reaches M₃ hprog hndvd

end ThreeToTwoProofs

/-! ### Stage 3: Universal Two-Counter Machine and Undecidability (Fact 4.1 / `\ref{Und2cm}`) -/

private theorem primrec_three_pow : Primrec (fun n : ℕ => 3 ^ n) := by
  have hrec : Primrec (Nat.rec (1 : ℕ) (fun _ ih => 3 * ih)) :=
    Primrec.nat_rec₁ (1 : ℕ) ((Primrec.nat_mul.comp (Primrec.const 3) Primrec.snd).to₂)
  refine hrec.of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih =>
      change 3 * Nat.rec 1 (fun _ ih => 3 * ih) n = 3 ^ (n + 1)
      rw [ih, pow_succ']

private theorem primrec_encList {Γ : Type} [Fintype Γ] [Inhabited Γ] [Primcodable Γ] :
    Primrec (encList (Γ := Γ)) := by
  have hdig : Primrec (fun a : Γ => (blankZeroEquiv Γ a).val) := Primrec.dom_finite _
  have hstep : Primrec₂ (fun (_ : List Γ) (p : ℕ × Γ) =>
      (blankZeroEquiv Γ p.2).val + tapeBase Γ * p.1) :=
    (Primrec.nat_add.comp (hdig.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.nat_mul.comp (Primrec.const (tapeBase Γ))
        (Primrec.fst.comp Primrec.snd))).to₂
  have hfold : Primrec (fun l : List Γ =>
      l.reverse.foldl (fun acc a => (blankZeroEquiv Γ a).val + tapeBase Γ * acc) 0) :=
    Primrec.list_foldl Primrec.list_reverse (Primrec.const 0) hstep
  refine hfold.of_eq fun l => ?_
  rw [List.foldl_reverse]
  rfl

/-- There exists a finite-state two-counter machine `M : TwoCounterMachine (Fin N)` to whose
acceptance problem `M.Accepts` the halting problem at `0` many-one reduces. -/
theorem exists_twoCounterMachine_halting_reducible :
    ∃ (N : ℕ) (M : TwoCounterMachine (Fin N)),
      (fun c : Nat.Partrec.Code => (c.eval 0).Dom) ≤₀ M.Accepts := by
  classical
  let Γ₀ := TM2to1.Γ' PartrecToTM2.K' fun _ => PartrecToTM2.Γ'
  let Λ₀ := (TM0.Universal.S₀ : Set (TM1to0.Λ' TM0.Universal.M₁))
  let M₃ : ThreeCounterMachine (Sim3State Γ₀ Λ₀ (tapeBase Γ₀)) := tm0To3CM TM0.Universal.M₀'
  let M₂ : TwoCounterMachine (Sim2State (Sim3State Γ₀ Λ₀ (tapeBase Γ₀))) := threeCMTo2CM M₃
  let M₂₀ := M₂.toZeroAccept
  let _ : Finite (Sim3State Γ₀ Λ₀ (tapeBase Γ₀)) := finite_sim3State Γ₀ Λ₀ (tapeBase Γ₀)
  let _ : Finite (Sim2State (Sim3State Γ₀ Λ₀ (tapeBase Γ₀))) := finite_sim2State
  obtain ⟨N, ⟨eFin⟩⟩ := Finite.exists_equiv_fin (Sim2State (Sim3State Γ₀ Λ₀ (tapeBase Γ₀)) ⊕ Fin 2)
  let M : TwoCounterMachine (Fin N) := M₂₀.reindex eFin
  refine ⟨N, M, ?_⟩
  let stateOfHead : Γ₀ → Fin N := fun a =>
    eFin (M₂.redirectState (target2 M₃ (.main default a)))
  let red : Nat.Partrec.Code → ID (Fin N) := fun c =>
    let l := TM0.Universal.input (Encodable.encode c)
    (stateOfHead l.headI, 3 ^ encList l.tail, 0)
  have hprim_l : Primrec (fun c : Nat.Partrec.Code =>
      TM0.Universal.input (Encodable.encode c)) :=
    TM0.Universal.primrec_input.comp Primrec.encode
  have hprim_st : Primrec (fun c : Nat.Partrec.Code =>
      stateOfHead (TM0.Universal.input (Encodable.encode c)).headI) :=
    (Primrec.dom_finite stateOfHead).comp (Primrec.list_headI.comp hprim_l)
  have hprim_cnt : Primrec (fun c : Nat.Partrec.Code =>
      3 ^ encList (TM0.Universal.input (Encodable.encode c)).tail) :=
    primrec_three_pow.comp (primrec_encList.comp (Primrec.list_tail.comp hprim_l))
  have hcomp : Computable red :=
    (Primrec.pair hprim_st (Primrec.pair hprim_cnt (Primrec.const 0))).to_comp
  refine ⟨red, hcomp, fun c => ?_⟩
  have h0 : (c.eval 0).Dom ↔
      (TM0.eval TM0.Universal.M₀' (TM0.Universal.input (Encodable.encode c))).Dom := by
    rw [TM0.Universal.eval_dom_iff, Denumerable.ofNat_encode]
  have h1 : (TM0.eval TM0.Universal.M₀' (TM0.Universal.input (Encodable.encode c))).Dom ↔
      (StateTransition.eval (step3 M₃)
        (trTM0To3CM (TM0.init (TM0.Universal.input (Encodable.encode c))))).Dom := by
    rw [TM0.eval, Part.map_Dom]
    exact (StateTransition.tr_eval_dom (tm0To3CM_respects TM0.Universal.M₀') rfl).symm
  have h2 : (StateTransition.eval (step3 M₃)
        (trTM0To3CM (TM0.init (TM0.Universal.input (Encodable.encode c))))).Dom ↔
      (StateTransition.eval M₂.step
        (tr3To2 M₃ (trTM0To3CM (TM0.init (TM0.Universal.input (Encodable.encode c)))))).Dom :=
    (StateTransition.tr_eval_dom (threeCMTo2CM_respects M₃) rfl).symm
  have hinit : tr3To2 M₃ (trTM0To3CM (TM0.init (TM0.Universal.input (Encodable.encode c)))) =
      (target2 M₃ (.main default (TM0.Universal.input (Encodable.encode c)).headI),
        3 ^ encList (TM0.Universal.input (Encodable.encode c)).tail, 0) := by
    simp only [TM0.init, Tape.mk₁, Tape.mk₂, Tape.mk', trTM0To3CM, tr3To2, ListBlank.head_mk,
      ListBlank.tail_mk, encListBlank_mk, encTriple]
    rw [show encList ([] : List Γ₀) = 0 from rfl, pow_zero, pow_zero, one_mul, mul_one]
  dsimp only
  rw [h0, h1, h2, hinit, ← M₂.halts_iff_eval_dom, M₂.halts_iff_toZeroAccept_accepts,
    ← M₂₀.reindex_accepts_iff eFin]

/-- **Fact 4.1** (`\ref{Und2cm}`, `main.tex:591-593`; Minsky 1961):
There exists a finite-state two-counter machine `M` whose acceptance problem `M.Accepts` is
undecidable. -/
theorem fact_undecidable_twoCounterMachine :
    ∃ (N : ℕ) (M : TwoCounterMachine (Fin N)), ¬ ComputablePred M.Accepts := by
  obtain ⟨N, M, hred⟩ := exists_twoCounterMachine_halting_reducible
  exact ⟨N, M, fun hcomp =>
    ComputablePred.halting_problem 0 (ComputablePred.computable_of_manyOneReducible hred hcomp)⟩

end Papers.arxiv_2509_00644
