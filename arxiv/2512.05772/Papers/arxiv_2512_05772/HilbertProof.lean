module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mariami Gamsakhurdia, Matthias Baaz, Anela
   Lolic, "Skolemization and Decidability of the Bernays-Schoenfinkel Class in Goedel Logics",
   arXiv:2512.05772, https://arxiv.org/abs/2512.05772. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_05772.Encoding
public import CslibFrontier.Foundations.Computability.ComputablePred
import Mathlib.Computability.Primrec.List

/-!
# Sentence-Level Hilbert Calculus for First-Order Gödel Logics (`G∞`, `G₀`, `G_m`)

This module defines a sentence-level Hilbert calculus `GProv mode` on `RawGFormula` for the three
recursively enumerable families of first-order Gödel logics in the Baaz–Preining–Zach theorem
(`main.tex:663-669`):
- `ProvMode.std`: standard Gödel logic `G∞` (`IPL + LIN + QS + AllE/ExI/AllImp/ExImp`).
- `ProvMode.iso0`: `G∞` plus the `0`-isolation schema `ISO₀ : (∀ x, ¬¬ψ(x)) ⊃ ¬¬(∀ x, ψ(x))`.
- `ProvMode.fin m`: `G∞` plus the `m`-valued schema `Fin_m` (`2 ≤ m`).

## Main definitions and results

- `liftRaw`, `substVar0`, `rawConsts`: primitive recursive lifting, ground substitution for
  variable `0`, and constant extraction on `RawGFormula`.
- `GProv`: inductive provability predicate on closed `RawGFormula` sentences.
- `rePred_gProv`: provability in `GProv mode` is recursively enumerable (`REPred`).
-/

public section

namespace Papers.arxiv_2512_05772

open FirstOrder FirstOrder.Language

/-! ### Lifting, ground substitution at variable `0`, and constant extraction -/

section RawOps

open Primrec

/-- Shift every de Bruijn variable index up by `1` in a raw term. -/
def liftTerm : RawGTerm → RawGTerm
  | .var i => .var (i + 1)
  | .func f args => .func f (args.map liftTerm)
termination_by t => sizeOf t
decreasing_by
  have := List.sizeOf_lt_of_mem ‹_›
  simp only [RawGTerm.func.sizeOf_spec]
  omega

theorem liftTerm_var (i : ℕ) : liftTerm (.var i) = .var (i + 1) := by rw [liftTerm]
theorem liftTerm_func (f : ℕ) (args : List RawGTerm) :
    liftTerm (.func f args) = .func f (args.map liftTerm) := by rw [liftTerm]

/-- Substitute a closed term `t` for variable `0` and decrement positive variable indices by `1`. -/
def substTermVar0 (t : RawGTerm) : RawGTerm → RawGTerm
  | .var 0 => t
  | .var (i + 1) => .var i
  | .func f args => .func f (args.map (substTermVar0 t))
termination_by u => sizeOf u
decreasing_by
  have := List.sizeOf_lt_of_mem ‹_›
  simp only [RawGTerm.func.sizeOf_spec]
  omega

theorem substTermVar0_zero (t : RawGTerm) : substTermVar0 t (.var 0) = t := by rw [substTermVar0]
theorem substTermVar0_succ (t : RawGTerm) (i : ℕ) : substTermVar0 t (.var (i + 1)) = .var i := by
  rw [substTermVar0]
theorem substTermVar0_func (t : RawGTerm) (f : ℕ) (args : List RawGTerm) :
    substTermVar0 t (.func f args) = .func f (args.map (substTermVar0 t)) := by
  rw [substTermVar0]

theorem substTermVar0_liftTerm (t : RawGTerm) : ∀ u : RawGTerm, substTermVar0 t (liftTerm u) = u
  | .var i => by rw [liftTerm_var, substTermVar0_succ]
  | .func f args => by
    rw [liftTerm_func, substTermVar0_func, List.map_map]
    congr 1
    have hmap : args.map (substTermVar0 t ∘ liftTerm) = args.map id :=
      List.map_congr_left fun u hu ↦ substTermVar0_liftTerm t u
    simpa using hmap
termination_by u => sizeOf u
decreasing_by
  have := List.sizeOf_lt_of_mem hu
  simp only [RawGTerm.func.sizeOf_spec]
  omega

theorem varBound_liftTerm : ∀ u : RawGTerm, (liftTerm u).varBound ≤ u.varBound + 1
  | .var i => by simp [liftTerm_var]
  | .func f args => by
    rw [liftTerm_func, RawGTerm.varBound_func, RawGTerm.varBound_func]
    have hfold : ∀ (l : List RawGTerm),
        (∀ x ∈ l, (liftTerm x).varBound ≤ x.varBound + 1) →
        (l.map liftTerm).foldr (fun x acc ↦ max x.varBound acc) 0 ≤
          l.foldr (fun x acc ↦ max x.varBound acc) 0 + 1 := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a ts ih =>
        intro h
        simp only [List.map_cons, List.foldr_cons]
        have h1 := h a (by simp)
        have h2 := ih fun x hx ↦ h x (by simp [hx])
        omega
    exact hfold args fun x hx ↦ varBound_liftTerm x
termination_by u => sizeOf u
decreasing_by
  have := List.sizeOf_lt_of_mem hx
  simp only [RawGTerm.func.sizeOf_spec]
  omega

theorem varBound_substTermVar0 {t : RawGTerm} (ht : t.varBound = 0) :
    ∀ u : RawGTerm, (substTermVar0 t u).varBound ≤ u.varBound - 1
  | .var 0 => by rw [substTermVar0_zero, ht]; simp
  | .var (i + 1) => by simp [substTermVar0_succ]
  | .func f args => by
    rw [substTermVar0_func, RawGTerm.varBound_func, RawGTerm.varBound_func]
    have hfold : ∀ (l : List RawGTerm),
        (∀ x ∈ l, (substTermVar0 t x).varBound ≤ x.varBound - 1) →
        (l.map (substTermVar0 t)).foldr (fun x acc ↦ max x.varBound acc) 0 ≤
          l.foldr (fun x acc ↦ max x.varBound acc) 0 - 1 := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a ts ih =>
        intro h
        simp only [List.map_cons, List.foldr_cons]
        have h1 := h a (by simp)
        have h2 := ih fun x hx ↦ h x (by simp [hx])
        omega
    exact hfold args fun x hx ↦ varBound_substTermVar0 ht x
termination_by u => sizeOf u
decreasing_by
  have := List.sizeOf_lt_of_mem hx
  simp only [RawGTerm.func.sizeOf_spec]
  omega

/-- Extract all constant (`0`-ary function) indices occurring in a raw term. -/
def rawTermConsts : RawGTerm → List ℕ
  | .var _ => []
  | .func c [] => [c]
  | .func _ (t :: ts) => rawTermConsts t ++ (ts.map rawTermConsts).flatten
termination_by t => sizeOf t
decreasing_by
  · simp only [RawGTerm.func.sizeOf_spec, List.cons.sizeOf_spec]; omega
  · have := List.sizeOf_lt_of_mem ‹_›
    simp only [RawGTerm.func.sizeOf_spec, List.cons.sizeOf_spec]; omega

theorem rawTermConsts_var (i : ℕ) : rawTermConsts (.var i) = [] := by rw [rawTermConsts]
theorem rawTermConsts_func_nil (c : ℕ) : rawTermConsts (.func c []) = [c] := by rw [rawTermConsts]
theorem rawTermConsts_func_cons (f : ℕ) (t : RawGTerm) (ts : List RawGTerm) :
    rawTermConsts (.func f (t :: ts)) = rawTermConsts t ++ (ts.map rawTermConsts).flatten := by
  rw [rawTermConsts]

theorem rawTermConsts_liftTerm : ∀ u : RawGTerm, rawTermConsts (liftTerm u) = rawTermConsts u
  | .var i => by rw [liftTerm_var, rawTermConsts_var, rawTermConsts_var]
  | .func f [] => by rw [liftTerm_func, List.map_nil, rawTermConsts_func_nil]
  | .func f (a :: ts) => by
    rw [liftTerm_func, List.map_cons, rawTermConsts_func_cons, rawTermConsts_func_cons,
      rawTermConsts_liftTerm a, List.map_map]
    congr 2
    exact List.map_congr_left fun u hu ↦ rawTermConsts_liftTerm u
termination_by u => sizeOf u
decreasing_by
  · simp only [RawGTerm.func.sizeOf_spec, List.cons.sizeOf_spec]; omega
  · have := List.sizeOf_lt_of_mem hu
    simp only [RawGTerm.func.sizeOf_spec, List.cons.sizeOf_spec]; omega

/-- Shift every variable index up by `1` in a raw formula. -/
def liftRaw : RawGFormula → RawGFormula
  | .bot => .bot
  | .rel R args => .rel R (args.map liftTerm)
  | .and φ ψ => .and (liftRaw φ) (liftRaw ψ)
  | .or φ ψ => .or (liftRaw φ) (liftRaw ψ)
  | .imp φ ψ => .imp (liftRaw φ) (liftRaw ψ)
  | .all φ => .all (liftRaw φ)
  | .ex φ => .ex (liftRaw φ)

@[simp] theorem liftRaw_bot : liftRaw .bot = .bot := by rfl
@[simp] theorem liftRaw_rel (R : ℕ) (args : List RawGTerm) :
    liftRaw (.rel R args) = .rel R (args.map liftTerm) := by rfl
@[simp] theorem liftRaw_and (φ ψ : RawGFormula) :
    liftRaw (.and φ ψ) = .and (liftRaw φ) (liftRaw ψ) := by rfl
@[simp] theorem liftRaw_or (φ ψ : RawGFormula) :
    liftRaw (.or φ ψ) = .or (liftRaw φ) (liftRaw ψ) := by rfl
@[simp] theorem liftRaw_imp (φ ψ : RawGFormula) :
    liftRaw (.imp φ ψ) = .imp (liftRaw φ) (liftRaw ψ) := by rfl
@[simp] theorem liftRaw_all (φ : RawGFormula) : liftRaw (.all φ) = .all (liftRaw φ) := by rfl
@[simp] theorem liftRaw_ex (φ : RawGFormula) : liftRaw (.ex φ) = .ex (liftRaw φ) := by rfl

/-- Substitute a closed term `t` for variable `0` and decrement positive variable indices by `1`. -/
def substVar0 (t : RawGTerm) : RawGFormula → RawGFormula
  | .bot => .bot
  | .rel R args => .rel R (args.map (substTermVar0 t))
  | .and φ ψ => .and (substVar0 t φ) (substVar0 t ψ)
  | .or φ ψ => .or (substVar0 t φ) (substVar0 t ψ)
  | .imp φ ψ => .imp (substVar0 t φ) (substVar0 t ψ)
  | .all φ => .all (substVar0 t φ)
  | .ex φ => .ex (substVar0 t φ)

@[simp] theorem substVar0_bot (t : RawGTerm) : substVar0 t .bot = .bot := by rfl
@[simp] theorem substVar0_rel (t : RawGTerm) (R : ℕ) (args : List RawGTerm) :
    substVar0 t (.rel R args) = .rel R (args.map (substTermVar0 t)) := by rfl
@[simp] theorem substVar0_and (t : RawGTerm) (φ ψ : RawGFormula) :
    substVar0 t (.and φ ψ) = .and (substVar0 t φ) (substVar0 t ψ) := by rfl
@[simp] theorem substVar0_or (t : RawGTerm) (φ ψ : RawGFormula) :
    substVar0 t (.or φ ψ) = .or (substVar0 t φ) (substVar0 t ψ) := by rfl
@[simp] theorem substVar0_imp (t : RawGTerm) (φ ψ : RawGFormula) :
    substVar0 t (.imp φ ψ) = .imp (substVar0 t φ) (substVar0 t ψ) := by rfl
@[simp] theorem substVar0_all (t : RawGTerm) (φ : RawGFormula) :
    substVar0 t (.all φ) = .all (substVar0 t φ) := by rfl
@[simp] theorem substVar0_ex (t : RawGTerm) (φ : RawGFormula) :
    substVar0 t (.ex φ) = .ex (substVar0 t φ) := by rfl

/-- Extract all constant (`0`-ary function) indices occurring in a raw formula. -/
def rawConsts : RawGFormula → List ℕ
  | .bot => []
  | .rel _ args => (args.map rawTermConsts).flatten
  | .and φ ψ => rawConsts φ ++ rawConsts ψ
  | .or φ ψ => rawConsts φ ++ rawConsts ψ
  | .imp φ ψ => rawConsts φ ++ rawConsts ψ
  | .all φ => rawConsts φ
  | .ex φ => rawConsts φ

@[simp] theorem rawConsts_bot : rawConsts .bot = [] := by rfl
@[simp] theorem rawConsts_rel (R : ℕ) (args : List RawGTerm) :
    rawConsts (.rel R args) = (args.map rawTermConsts).flatten := by rfl
@[simp] theorem rawConsts_and (φ ψ : RawGFormula) :
    rawConsts (.and φ ψ) = rawConsts φ ++ rawConsts ψ := by rfl
@[simp] theorem rawConsts_or (φ ψ : RawGFormula) :
    rawConsts (.or φ ψ) = rawConsts φ ++ rawConsts ψ := by rfl
@[simp] theorem rawConsts_imp (φ ψ : RawGFormula) :
    rawConsts (.imp φ ψ) = rawConsts φ ++ rawConsts ψ := by rfl
@[simp] theorem rawConsts_all (φ : RawGFormula) : rawConsts (.all φ) = rawConsts φ := by rfl
@[simp] theorem rawConsts_ex (φ : RawGFormula) : rawConsts (.ex φ) = rawConsts φ := by rfl

theorem substVar0_liftRaw (t : RawGTerm) : ∀ φ : RawGFormula, substVar0 t (liftRaw φ) = φ
  | .bot => by simp
  | .rel R args => by
    simp only [liftRaw_rel, substVar0_rel, List.map_map]
    congr 1
    have hmap : args.map (substTermVar0 t ∘ liftTerm) = args.map id :=
      List.map_congr_left fun u _ ↦ substTermVar0_liftTerm t u
    simpa using hmap
  | .and φ ψ => by simp [substVar0_liftRaw t φ, substVar0_liftRaw t ψ]
  | .or φ ψ => by simp [substVar0_liftRaw t φ, substVar0_liftRaw t ψ]
  | .imp φ ψ => by simp [substVar0_liftRaw t φ, substVar0_liftRaw t ψ]
  | .all φ => by simp [substVar0_liftRaw t φ]
  | .ex φ => by simp [substVar0_liftRaw t φ]

theorem varBound_liftRaw : ∀ φ : RawGFormula, (liftRaw φ).varBound ≤ φ.varBound + 1
  | .bot => by simp [liftRaw]
  | .rel R args => by
    simp only [liftRaw, RawGFormula.varBound_rel]
    induction args with
    | nil => simp
    | cons a ts ih =>
      simp only [List.map_cons, List.foldr_cons]
      have h1 := varBound_liftTerm a
      omega
  | .and φ ψ => by
    simp only [liftRaw, RawGFormula.varBound_and]
    have h1 := varBound_liftRaw φ; have h2 := varBound_liftRaw ψ; omega
  | .or φ ψ => by
    simp only [liftRaw, RawGFormula.varBound_or]
    have h1 := varBound_liftRaw φ; have h2 := varBound_liftRaw ψ; omega
  | .imp φ ψ => by
    simp only [liftRaw, RawGFormula.varBound_imp]
    have h1 := varBound_liftRaw φ; have h2 := varBound_liftRaw ψ; omega
  | .all φ => by
    simp only [liftRaw, RawGFormula.varBound_all]
    have h1 := varBound_liftRaw φ; omega
  | .ex φ => by
    simp only [liftRaw, RawGFormula.varBound_ex]
    have h1 := varBound_liftRaw φ; omega

theorem varBound_substVar0 {t : RawGTerm} (ht : t.varBound = 0) :
    ∀ φ : RawGFormula, (substVar0 t φ).varBound ≤ φ.varBound - 1
  | .bot => by simp [substVar0]
  | .rel R args => by
    simp only [substVar0, RawGFormula.varBound_rel]
    induction args with
    | nil => simp
    | cons a ts ih =>
      simp only [List.map_cons, List.foldr_cons]
      have h1 := varBound_substTermVar0 ht a
      omega
  | .and φ ψ => by
    simp only [substVar0, RawGFormula.varBound_and]
    have h1 := varBound_substVar0 ht φ; have h2 := varBound_substVar0 ht ψ; omega
  | .or φ ψ => by
    simp only [substVar0, RawGFormula.varBound_or]
    have h1 := varBound_substVar0 ht φ; have h2 := varBound_substVar0 ht ψ; omega
  | .imp φ ψ => by
    simp only [substVar0, RawGFormula.varBound_imp]
    have h1 := varBound_substVar0 ht φ; have h2 := varBound_substVar0 ht ψ; omega
  | .all φ => by
    simp only [substVar0, RawGFormula.varBound_all]
    have h1 := varBound_substVar0 ht φ; omega
  | .ex φ => by
    simp only [substVar0, RawGFormula.varBound_ex]
    have h1 := varBound_substVar0 ht φ; omega

theorem rawConsts_liftRaw : ∀ φ : RawGFormula, rawConsts (liftRaw φ) = rawConsts φ
  | .bot => rfl
  | .rel R args => by
    simp only [liftRaw, rawConsts, List.map_map]
    congr 1
    exact List.map_congr_left fun u _ ↦ rawTermConsts_liftTerm u
  | .and φ ψ => by simp [liftRaw, rawConsts, rawConsts_liftRaw φ, rawConsts_liftRaw ψ]
  | .or φ ψ => by simp [liftRaw, rawConsts, rawConsts_liftRaw φ, rawConsts_liftRaw ψ]
  | .imp φ ψ => by simp [liftRaw, rawConsts, rawConsts_liftRaw φ, rawConsts_liftRaw ψ]
  | .all φ => by simp [liftRaw, rawConsts, rawConsts_liftRaw φ]
  | .ex φ => by simp [liftRaw, rawConsts, rawConsts_liftRaw φ]

private theorem primrec_liftTerm : Primrec liftTerm :=
  RawGTerm.primrec_of_rec liftTerm (RawGTerm.primrec_var.comp succ)
    (RawGTerm.primrec_func.comp fst snd)
    liftTerm_var liftTerm_func

private theorem primrec₂_substTermVar0 : Primrec₂ substTermVar0 :=
  RawGTerm.primrec₂_of_rec substTermVar0
    (nat_casesOn snd fst (RawGTerm.primrec_var.comp snd).to₂).to₂
    (RawGTerm.primrec_func.comp (fst.comp snd) (snd.comp snd)).to₂
    (fun t i ↦ by cases i with
      | zero => exact substTermVar0_zero t
      | succ k => exact substTermVar0_succ t k)
    (fun t f args ↦ substTermVar0_func t f args)

private theorem primrec_rawTermConsts : Primrec rawTermConsts :=
  RawGTerm.primrec_of_rec rawTermConsts (const [])
    (list_casesOn snd (list_cons.comp fst (const []))
      (list_flatten.comp (list_cons.comp (fst.comp snd) (snd.comp snd))).to₂)
    rawTermConsts_var
    (fun f args ↦ by cases args with
      | nil => exact rawTermConsts_func_nil f
      | cons t ts => simp [rawTermConsts_func_cons])

theorem primrec_liftRaw : Primrec liftRaw :=
  RawGFormula.primrec_of_rec liftRaw .bot
    (RawGFormula.primrec_rel fst (list_map snd (primrec_liftTerm.comp snd).to₂))
    (RawGFormula.primrec_and (fst.comp snd) (snd.comp snd))
    (RawGFormula.primrec_or (fst.comp snd) (snd.comp snd))
    (RawGFormula.primrec_imp (fst.comp snd) (snd.comp snd))
    (RawGFormula.primrec_all snd)
    (RawGFormula.primrec_ex snd)
    rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl)

theorem primrec₂_substVar0 : Primrec₂ substVar0 :=
  RawGFormula.primrec₂_of_rec substVar0 (const .bot)
    (RawGFormula.primrec_rel (fst.comp snd)
      (list_map (snd.comp snd) (primrec₂_substTermVar0.comp (fst.comp fst) snd).to₂)).to₂
    (RawGFormula.primrec_and (fst.comp (snd.comp snd)) (snd.comp (snd.comp snd))).to₂
    (RawGFormula.primrec_or (fst.comp (snd.comp snd)) (snd.comp (snd.comp snd))).to₂
    (RawGFormula.primrec_imp (fst.comp (snd.comp snd)) (snd.comp (snd.comp snd))).to₂
    (RawGFormula.primrec_all (snd.comp snd)).to₂
    (RawGFormula.primrec_ex (snd.comp snd)).to₂
    (fun _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

theorem primrec_rawConsts : Primrec rawConsts :=
  RawGFormula.primrec_of_rec rawConsts []
    (list_flatten.comp (list_map snd (primrec_rawTermConsts.comp snd).to₂))
    (list_append.comp (fst.comp snd) (snd.comp snd))
    (list_append.comp (fst.comp snd) (snd.comp snd))
    (list_append.comp (fst.comp snd) (snd.comp snd))
    snd snd
    rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl)

end RawOps

/-! ### Hilbert calculus `GProv`, witness-carrying proof checker, and `REPred` -/

/-- Axiomatic mode selecting one of the three recursively enumerable Gödel logic families. -/
inductive ProvMode : Type
  /-- Standard first-order Gödel logic `G∞`. -/
  | std
  /-- First-order Gödel logic `G₀` (`G∞` + `ISO₀`). -/
  | iso0
  /-- `m`-valued first-order Gödel logic `G_m` (`G∞` + `Fin_m`). -/
  | fin (m : ℕ)
  deriving DecidableEq

/-- Right-nested finite-valued axiom `(a_0 ⊃ prev) ∨ ((a_1 ⊃ a_0) ∨ … ∨ a_{k-1})`. -/
def finAxAux (prev : RawGFormula) : List RawGFormula → RawGFormula
  | [] => prev
  | a :: rest => .or (.imp a prev) (finAxAux a rest)

@[simp] theorem finAxAux_nil (prev : RawGFormula) : finAxAux prev [] = prev := by rfl
@[simp] theorem finAxAux_cons (prev a : RawGFormula) (rest : List RawGFormula) :
    finAxAux prev (a :: rest) = .or (.imp a prev) (finAxAux a rest) := by rfl

theorem varBound_finAxAux {prev : RawGFormula} (hp : prev.varBound = 0) :
    ∀ {as : List RawGFormula}, (∀ a ∈ as, a.varBound = 0) → (finAxAux prev as).varBound = 0
  | [], _ => hp
  | a :: rest, has => by
    have ha : a.varBound = 0 := has a (by simp)
    have hrest : (finAxAux a rest).varBound = 0 :=
      varBound_finAxAux ha (fun b hb ↦ has b (List.mem_cons_of_mem a hb))
    simp [finAxAux, ha, hp, hrest]

/-- Sentence-level Hilbert provability predicate for `G∞`, `G₀`, and `G_m`. -/
inductive GProv (mode : ProvMode) : RawGFormula → Prop
  | axK {A B : RawGFormula} (hA : A.varBound = 0) (hB : B.varBound = 0) :
      GProv mode (.imp A (.imp B A))
  | axS {A B C : RawGFormula} (hA : A.varBound = 0) (hB : B.varBound = 0) (hC : C.varBound = 0) :
      GProv mode (.imp (.imp A (.imp B C)) (.imp (.imp A B) (.imp A C)))
  | axBot {A : RawGFormula} (hA : A.varBound = 0) :
      GProv mode (.imp .bot A)
  | axAndE1 {A B : RawGFormula} (hA : A.varBound = 0) (hB : B.varBound = 0) :
      GProv mode (.imp (.and A B) A)
  | axAndE2 {A B : RawGFormula} (hA : A.varBound = 0) (hB : B.varBound = 0) :
      GProv mode (.imp (.and A B) B)
  | axAndI {A B : RawGFormula} (hA : A.varBound = 0) (hB : B.varBound = 0) :
      GProv mode (.imp A (.imp B (.and A B)))
  | axOrI1 {A B : RawGFormula} (hA : A.varBound = 0) (hB : B.varBound = 0) :
      GProv mode (.imp A (.or A B))
  | axOrI2 {A B : RawGFormula} (hA : A.varBound = 0) (hB : B.varBound = 0) :
      GProv mode (.imp B (.or A B))
  | axOrE {A B C : RawGFormula} (hA : A.varBound = 0) (hB : B.varBound = 0) (hC : C.varBound = 0) :
      GProv mode (.imp (.imp A C) (.imp (.imp B C) (.imp (.or A B) C)))
  | axLin {A B : RawGFormula} (hA : A.varBound = 0) (hB : B.varBound = 0) :
      GProv mode (.or (.imp A B) (.imp B A))
  | axAllE {ψ : RawGFormula} {t : RawGTerm} (hψ : ψ.varBound ≤ 1) (ht : t.varBound = 0) :
      GProv mode (.imp (.all ψ) (substVar0 t ψ))
  | axExI {ψ : RawGFormula} {t : RawGTerm} (hψ : ψ.varBound ≤ 1) (ht : t.varBound = 0) :
      GProv mode (.imp (substVar0 t ψ) (.ex ψ))
  | axAllImp {A ψ : RawGFormula} (hA : A.varBound = 0) (hψ : ψ.varBound ≤ 1) :
      GProv mode (.imp (.all (.imp (liftRaw A) ψ)) (.imp A (.all ψ)))
  | axExImp {A ψ : RawGFormula} (hA : A.varBound = 0) (hψ : ψ.varBound ≤ 1) :
      GProv mode (.imp (.all (.imp ψ (liftRaw A))) (.imp (.ex ψ) A))
  | axQS {A ψ : RawGFormula} (hA : A.varBound = 0) (hψ : ψ.varBound ≤ 1) :
      GProv mode (.imp (.all (.or ψ (liftRaw A))) (.or (.all ψ) A))
  | axIso0 {ψ : RawGFormula} (hmode : mode = .iso0) (hψ : ψ.varBound ≤ 1) :
      GProv mode (.imp (.all (.imp (.imp ψ .bot) .bot)) (.imp (.imp (.all ψ) .bot) .bot))
  | axFin {m : ℕ} {as : List RawGFormula} (hmode : mode = .fin m)
      (hlen : as.length = m - 1) (has : ∀ a ∈ as, a.varBound = 0) :
      GProv mode (finAxAux .bot as)
  | mp {A B : RawGFormula} : GProv mode (.imp A B) → GProv mode A → GProv mode B
  | constGen {ψ : RawGFormula} {c : ℕ} (hψ : ψ.varBound ≤ 1) (hc : c ∉ rawConsts ψ) :
      GProv mode (substVar0 (.func c []) ψ) → GProv mode (.all ψ)

theorem gProv_varBound {mode : ProvMode} {φ : RawGFormula} (h : GProv mode φ) :
    φ.varBound = 0 := by
  induction h with
  | axK hA hB => simp [hA, hB]
  | axS hA hB hC => simp [hA, hB, hC]
  | axBot hA => simp [hA]
  | axAndE1 hA hB => simp [hA, hB]
  | axAndE2 hA hB => simp [hA, hB]
  | axAndI hA hB => simp [hA, hB]
  | axOrI1 hA hB => simp [hA, hB]
  | axOrI2 hA hB => simp [hA, hB]
  | axOrE hA hB hC => simp [hA, hB, hC]
  | axLin hA hB => simp [hA, hB]
  | @axAllE ψ t hψ ht =>
    have h1 := varBound_substVar0 ht ψ
    simp only [RawGFormula.varBound_imp, RawGFormula.varBound_all]; omega
  | @axExI ψ t hψ ht =>
    have h1 := varBound_substVar0 ht ψ
    simp only [RawGFormula.varBound_imp, RawGFormula.varBound_ex]; omega
  | @axAllImp A ψ hA hψ =>
    have h1 := varBound_liftRaw A
    simp only [RawGFormula.varBound_imp, RawGFormula.varBound_all]; omega
  | @axExImp A ψ hA hψ =>
    have h1 := varBound_liftRaw A
    simp only [RawGFormula.varBound_imp, RawGFormula.varBound_all, RawGFormula.varBound_ex]; omega
  | @axQS A ψ hA hψ =>
    have h1 := varBound_liftRaw A
    simp only [RawGFormula.varBound_imp, RawGFormula.varBound_all, RawGFormula.varBound_or]; omega
  | axIso0 _ hψ =>
    simp only [RawGFormula.varBound_imp, RawGFormula.varBound_all, RawGFormula.varBound_bot]; omega
  | axFin _ _ has => exact varBound_finAxAux RawGFormula.varBound_bot has
  | mp _ _ ih1 _ =>
    simp only [RawGFormula.varBound_imp] at ih1; omega
  | constGen hψ _ _ _ =>
    simp only [RawGFormula.varBound_all]; omega

section ProofChecker

open Primrec

/-- Witness-carrying proof line: `(((φ, A), (B, C)), (as, (t, c)))`. -/
private abbrev ProofLine :=
  ((RawGFormula × RawGFormula) × (RawGFormula × RawGFormula)) ×
    (List RawGFormula × RawGTerm × ℕ)

private theorem primrec_bool_and {α : Type*} [Primcodable α] {f g : α → Bool}
    (hf : Primrec f) (hg : Primrec g) : Primrec fun x ↦ f x && g x :=
  (Primrec.ite (Primrec.eq.comp hf (const true)) hg (const false)).of_eq fun x ↦ by
    cases f x <;> rfl

private theorem primrec_bool_or {α : Type*} [Primcodable α] {f g : α → Bool}
    (hf : Primrec f) (hg : Primrec g) : Primrec fun x ↦ f x || g x :=
  (Primrec.ite (Primrec.eq.comp hf (const true)) (const true) hg).of_eq fun x ↦ by
    cases f x <;> rfl

private theorem primrec_finAxAux : Primrec₂ finAxAux := by
  let aux : List RawGFormula → RawGFormula × RawGFormula :=
    List.rec (.bot, .bot) fun hd tl ih ↦
      if tl = [] then (hd, hd) else (hd, RawGFormula.or (RawGFormula.imp ih.1 hd) ih.2)
  have haux_pr : Primrec aux :=
    list_rec Primrec.id (const (.bot, .bot))
      (Primrec.ite (Primrec.eq.comp (fst.comp (snd.comp snd)) (const []))
        (pair (fst.comp snd) (fst.comp snd))
        (pair (fst.comp snd)
          (RawGFormula.primrec_or
            (RawGFormula.primrec_imp (fst.comp (snd.comp (snd.comp snd))) (fst.comp snd))
            (snd.comp (snd.comp (snd.comp snd)))))).to₂
  have haux_eq : ∀ (prev : RawGFormula) (l : List RawGFormula),
      aux (prev :: l) = (prev, finAxAux prev l) := by
    intro prev l
    induction l generalizing prev with
    | nil => rfl
    | cons a rest ih =>
      change (if a :: rest = [] then (prev, prev)
        else (prev, RawGFormula.or (RawGFormula.imp (aux (a :: rest)).1 prev)
          (aux (a :: rest)).2)) = (prev, finAxAux prev (a :: rest))
      rw [ite_eq_right (fun h ↦ nomatch h), ih a]
      rfl
  exact (snd.comp (haux_pr.comp (list_cons.comp fst snd))).of_eq fun p ↦ by
    rw [haux_eq]

private def lineFormula (ln : ProofLine) : RawGFormula := ln.1.1.1

private def checkAxiomLine (mode : ProvMode) (ln : ProofLine) : Bool :=
  let φ := ln.1.1.1
  let A := ln.1.1.2
  let B := ln.1.2.1
  let C := ln.1.2.2
  let as := ln.2.1
  let t := ln.2.2.1
  let hA0 := decide (A.varBound = 0)
  let hB0 := decide (B.varBound = 0)
  let hC0 := decide (C.varBound = 0)
  let hA1 := decide (A.varBound ≤ 1)
  let hB1 := decide (B.varBound ≤ 1)
  let ht0 := decide (t.varBound = 0)
  (hA0 && hB0 && decide (φ = .imp A (.imp B A))) ||
  (hA0 && hB0 && hC0 &&
    decide (φ = .imp (.imp A (.imp B C)) (.imp (.imp A B) (.imp A C)))) ||
  (hA0 && decide (φ = .imp .bot A)) ||
  (hA0 && hB0 && decide (φ = .imp (.and A B) A)) ||
  (hA0 && hB0 && decide (φ = .imp (.and A B) B)) ||
  (hA0 && hB0 && decide (φ = .imp A (.imp B (.and A B)))) ||
  (hA0 && hB0 && decide (φ = .imp A (.or A B))) ||
  (hA0 && hB0 && decide (φ = .imp B (.or A B))) ||
  (hA0 && hB0 && hC0 &&
    decide (φ = .imp (.imp A C) (.imp (.imp B C) (.imp (.or A B) C)))) ||
  (hA0 && hB0 && decide (φ = .or (.imp A B) (.imp B A))) ||
  (hA1 && ht0 && decide (φ = .imp (.all A) (substVar0 t A))) ||
  (hA1 && ht0 && decide (φ = .imp (substVar0 t A) (.ex A))) ||
  (hA0 && hB1 && decide (φ = .imp (.all (.imp (liftRaw A) B)) (.imp A (.all B)))) ||
  (hA0 && hB1 && decide (φ = .imp (.all (.imp B (liftRaw A))) (.imp (.ex B) A))) ||
  (hA0 && hB1 && decide (φ = .imp (.all (.or B (liftRaw A))) (.or (.all B) A))) ||
  match mode with
  | .std => false
  | .iso0 => hA1 &&
      decide (φ = .imp (.all (.imp (.imp A .bot) .bot)) (.imp (.imp (.all A) .bot) .bot))
  | .fin m =>
    decide (as.length = m - 1) && as.all (fun a ↦ decide (a.varBound = 0)) &&
      decide (φ = finAxAux .bot as)

private def checkStep (mode : ProvMode) (prev : List ProofLine) (ln : ProofLine) : Bool :=
  let φ := ln.1.1.1
  let A := ln.1.1.2
  let c := ln.2.2.2
  checkAxiomLine mode ln ||
    (prev.any fun p ↦ prev.any fun q ↦ decide (lineFormula q = .imp (lineFormula p) φ)) ||
    (decide (A.varBound ≤ 1) && decide (c ∉ rawConsts A) && decide (φ = .all A) &&
      prev.any fun p ↦ decide (lineFormula p = substVar0 (.func c []) A))

private def checkProofList (mode : ProvMode) : List ProofLine → Bool
  | [] => true
  | ln :: rest => checkStep mode rest ln && checkProofList mode rest

private def isValidProof (mode : ProvMode) (π : List ProofLine) (φ : RawGFormula) : Bool :=
  checkProofList mode π && π.any fun ln ↦ decide (lineFormula ln = φ)

private theorem primrec_checkAxiomLine (mode : ProvMode) : Primrec (checkAxiomLine mode) := by
  have hφ : Primrec (fun ln : ProofLine ↦ ln.1.1.1) := fst.comp (fst.comp fst)
  have hA : Primrec (fun ln : ProofLine ↦ ln.1.1.2) := snd.comp (fst.comp fst)
  have hB : Primrec (fun ln : ProofLine ↦ ln.1.2.1) := fst.comp (snd.comp fst)
  have hC : Primrec (fun ln : ProofLine ↦ ln.1.2.2) := snd.comp (snd.comp fst)
  have has : Primrec (fun ln : ProofLine ↦ ln.2.1) := fst.comp snd
  have ht : Primrec (fun ln : ProofLine ↦ ln.2.2.1) := fst.comp (snd.comp snd)
  have hA0 : Primrec (fun ln : ProofLine ↦ decide (ln.1.1.2.varBound = 0)) :=
    Primrec.eq.decide.comp (RawGFormula.primrec_varBound.comp hA) (const 0)
  have hB0 : Primrec (fun ln : ProofLine ↦ decide (ln.1.2.1.varBound = 0)) :=
    Primrec.eq.decide.comp (RawGFormula.primrec_varBound.comp hB) (const 0)
  have hC0 : Primrec (fun ln : ProofLine ↦ decide (ln.1.2.2.varBound = 0)) :=
    Primrec.eq.decide.comp (RawGFormula.primrec_varBound.comp hC) (const 0)
  have hA1 : Primrec (fun ln : ProofLine ↦ decide (ln.1.1.2.varBound ≤ 1)) :=
    Primrec.nat_le.decide.comp (RawGFormula.primrec_varBound.comp hA) (const 1)
  have hB1 : Primrec (fun ln : ProofLine ↦ decide (ln.1.2.1.varBound ≤ 1)) :=
    Primrec.nat_le.decide.comp (RawGFormula.primrec_varBound.comp hB) (const 1)
  have ht0 : Primrec (fun ln : ProofLine ↦ decide (ln.2.2.1.varBound = 0)) :=
    Primrec.eq.decide.comp (RawGTerm.primrec_varBound.comp ht) (const 0)
  have eqφ := fun {f : ProofLine → RawGFormula} (hf : Primrec f) ↦ Primrec.eq.decide.comp hφ hf
  have h1 := primrec_bool_and (primrec_bool_and hA0 hB0)
    (eqφ (RawGFormula.primrec_imp hA (RawGFormula.primrec_imp hB hA)))
  have h2 := primrec_bool_and (primrec_bool_and (primrec_bool_and hA0 hB0) hC0)
    (eqφ (RawGFormula.primrec_imp (RawGFormula.primrec_imp hA (RawGFormula.primrec_imp hB hC))
      (RawGFormula.primrec_imp (RawGFormula.primrec_imp hA hB) (RawGFormula.primrec_imp hA hC))))
  have h3 := primrec_bool_and hA0 (eqφ (RawGFormula.primrec_imp (const .bot) hA))
  have h4 := primrec_bool_and (primrec_bool_and hA0 hB0)
    (eqφ (RawGFormula.primrec_imp (RawGFormula.primrec_and hA hB) hA))
  have h5 := primrec_bool_and (primrec_bool_and hA0 hB0)
    (eqφ (RawGFormula.primrec_imp (RawGFormula.primrec_and hA hB) hB))
  have h6 := primrec_bool_and (primrec_bool_and hA0 hB0)
    (eqφ (RawGFormula.primrec_imp hA (RawGFormula.primrec_imp hB (RawGFormula.primrec_and hA hB))))
  have h7 := primrec_bool_and (primrec_bool_and hA0 hB0)
    (eqφ (RawGFormula.primrec_imp hA (RawGFormula.primrec_or hA hB)))
  have h8 := primrec_bool_and (primrec_bool_and hA0 hB0)
    (eqφ (RawGFormula.primrec_imp hB (RawGFormula.primrec_or hA hB)))
  have h9 := primrec_bool_and (primrec_bool_and (primrec_bool_and hA0 hB0) hC0)
    (eqφ (RawGFormula.primrec_imp (RawGFormula.primrec_imp hA hC)
      (RawGFormula.primrec_imp (RawGFormula.primrec_imp hB hC)
        (RawGFormula.primrec_imp (RawGFormula.primrec_or hA hB) hC))))
  have h10 := primrec_bool_and (primrec_bool_and hA0 hB0)
    (eqφ (RawGFormula.primrec_or (RawGFormula.primrec_imp hA hB) (RawGFormula.primrec_imp hB hA)))
  have h11 := primrec_bool_and (primrec_bool_and hA1 ht0)
    (eqφ (RawGFormula.primrec_imp (RawGFormula.primrec_all hA) (primrec₂_substVar0.comp ht hA)))
  have h12 := primrec_bool_and (primrec_bool_and hA1 ht0)
    (eqφ (RawGFormula.primrec_imp (primrec₂_substVar0.comp ht hA) (RawGFormula.primrec_ex hA)))
  have h13 := primrec_bool_and (primrec_bool_and hA0 hB1)
    (eqφ (RawGFormula.primrec_imp
      (RawGFormula.primrec_all (RawGFormula.primrec_imp (primrec_liftRaw.comp hA) hB))
      (RawGFormula.primrec_imp hA (RawGFormula.primrec_all hB))))
  have h14 := primrec_bool_and (primrec_bool_and hA0 hB1)
    (eqφ (RawGFormula.primrec_imp
      (RawGFormula.primrec_all (RawGFormula.primrec_imp hB (primrec_liftRaw.comp hA)))
      (RawGFormula.primrec_imp (RawGFormula.primrec_ex hB) hA)))
  have h15 := primrec_bool_and (primrec_bool_and hA0 hB1)
    (eqφ (RawGFormula.primrec_imp
      (RawGFormula.primrec_all (RawGFormula.primrec_or hB (primrec_liftRaw.comp hA)))
      (RawGFormula.primrec_or (RawGFormula.primrec_all hB) hA)))
  have hmode : Primrec fun ln : ProofLine ↦ match mode with
      | .std => false
      | .iso0 => decide (ln.1.1.2.varBound ≤ 1) &&
          decide (ln.1.1.1 = RawGFormula.imp (.all (.imp (.imp ln.1.1.2 .bot) .bot))
            (.imp (.imp (.all ln.1.1.2) .bot) .bot))
      | .fin m => decide (ln.2.1.length = m - 1) &&
          ln.2.1.all (fun a ↦ decide (a.varBound = 0)) &&
          decide (ln.1.1.1 = finAxAux .bot ln.2.1) := by
    cases mode with
    | std => exact const false
    | iso0 =>
      exact primrec_bool_and hA1 (eqφ (RawGFormula.primrec_imp
        (RawGFormula.primrec_all (RawGFormula.primrec_imp
          (RawGFormula.primrec_imp hA (const RawGFormula.bot)) (const RawGFormula.bot)))
        (RawGFormula.primrec_imp
          (RawGFormula.primrec_imp (RawGFormula.primrec_all hA) (const RawGFormula.bot))
          (const RawGFormula.bot))))
    | fin m =>
      exact primrec_bool_and
        (primrec_bool_and (Primrec.eq.decide.comp (list_length.comp has) (const (m - 1)))
          (list_all has
            (Primrec.eq.decide.comp (RawGFormula.primrec_varBound.comp snd) (const 0)).to₂))
        (eqφ (primrec_finAxAux.comp (const RawGFormula.bot) has))
  exact primrec_bool_or (primrec_bool_or (primrec_bool_or (primrec_bool_or (primrec_bool_or
    (primrec_bool_or (primrec_bool_or (primrec_bool_or (primrec_bool_or (primrec_bool_or
    (primrec_bool_or (primrec_bool_or (primrec_bool_or (primrec_bool_or
    (primrec_bool_or h1 h2) h3) h4) h5) h6) h7) h8) h9) h10) h11) h12) h13) h14) h15) hmode

private theorem primrec_checkProofList (mode : ProvMode) : Primrec (checkProofList mode) := by
  have hlineF : Primrec lineFormula := fst.comp (fst.comp fst)
  have hstep : Primrec₂ (checkStep mode) := by
    have hax : Primrec fun p : List ProofLine × ProofLine ↦ checkAxiomLine mode p.2 :=
      (primrec_checkAxiomLine mode).comp snd
    have hmp : Primrec fun p : List ProofLine × ProofLine ↦
        p.1.any fun a ↦ p.1.any fun q ↦ decide (lineFormula q = .imp (lineFormula a) p.2.1.1.1) :=
      list_any fst <|
        (list_any (fst.comp fst)
          (Primrec.eq.decide.comp (hlineF.comp snd)
            (RawGFormula.primrec_imp (hlineF.comp (snd.comp fst))
              (hlineF.comp (snd.comp (fst.comp fst))))).to₂).to₂
    have hA : Primrec fun p : List ProofLine × ProofLine ↦ p.2.1.1.2 :=
      snd.comp (fst.comp (fst.comp snd))
    have hc : Primrec fun p : List ProofLine × ProofLine ↦ p.2.2.2.2 :=
      snd.comp (snd.comp (snd.comp snd))
    have hnotmem : Primrec fun p : List ProofLine × ProofLine ↦
        decide (p.2.2.2.2 ∉ rawConsts p.2.1.1.2) :=
      (Primrec.not.comp (list_any (primrec_rawConsts.comp hA)
        (Primrec.eq.decide.comp snd (hc.comp fst)).to₂)).of_eq fun p ↦ by
          by_cases hm : p.2.2.2.2 ∈ rawConsts p.2.1.1.2
          · simp [hm]
          · simp only [hm, not_false_eq_true, decide_true, Bool.not_eq_true',
              List.any_eq_false, decide_eq_true_eq]
            exact fun x hx h ↦ hm (h ▸ hx)
    have hgen : Primrec fun p : List ProofLine × ProofLine ↦
        decide (p.2.1.1.2.varBound ≤ 1) && decide (p.2.2.2.2 ∉ rawConsts p.2.1.1.2) &&
          decide (p.2.1.1.1 = .all p.2.1.1.2) &&
          p.1.any fun a ↦ decide (lineFormula a = substVar0 (.func p.2.2.2.2 []) p.2.1.1.2) :=
      primrec_bool_and
        (primrec_bool_and
          (primrec_bool_and
            (Primrec.nat_le.decide.comp (RawGFormula.primrec_varBound.comp hA) (const 1))
            hnotmem)
          (Primrec.eq.decide.comp (hlineF.comp snd) (RawGFormula.primrec_all hA)))
        (list_any fst
          (Primrec.eq.decide.comp (hlineF.comp snd)
            (primrec₂_substVar0.comp (RawGTerm.primrec_func.comp (hc.comp fst) (const []))
              (hA.comp fst))).to₂)
    exact (primrec_bool_or (primrec_bool_or hax hmp) hgen).to₂
  have hrec : Primrec fun l : List ProofLine ↦
      List.rec (motive := fun _ ↦ Bool) true (fun hd tl ih ↦ checkStep mode tl hd && ih) l :=
    list_rec Primrec.id (const true)
      (primrec_bool_and (hstep.comp (fst.comp (snd.comp snd)) (fst.comp snd))
        (snd.comp (snd.comp snd))).to₂
  refine hrec.of_eq fun l ↦ ?_
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    simp only [checkProofList]
    exact congrArg (checkStep mode tl hd && ·) ih

private theorem primrec₂_isValidProof (mode : ProvMode) : Primrec₂ (isValidProof mode) :=
  primrec_bool_and ((primrec_checkProofList mode).comp fst)
    (list_any fst (Primrec.eq.decide.comp ((fst.comp (fst.comp fst)).comp snd) (snd.comp fst)).to₂)

private theorem gProv_of_checkAxiomLine {mode : ProvMode} {ln : ProofLine}
    (h : checkAxiomLine mode ln = true) : GProv mode (lineFormula ln) := by
  rcases ln with ⟨⟨⟨φ, A⟩, ⟨B, C⟩⟩, ⟨as, ⟨t, c⟩⟩⟩
  simp only [checkAxiomLine, lineFormula, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, or_assoc] at h ⊢
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rcases h with ⟨⟨hA, hB⟩, rfl⟩; exact .axK hA hB
  · rcases h with ⟨⟨⟨hA, hB⟩, hC⟩, rfl⟩; exact .axS hA hB hC
  · rcases h with ⟨hA, rfl⟩; exact .axBot hA
  · rcases h with ⟨⟨hA, hB⟩, rfl⟩; exact .axAndE1 hA hB
  · rcases h with ⟨⟨hA, hB⟩, rfl⟩; exact .axAndE2 hA hB
  · rcases h with ⟨⟨hA, hB⟩, rfl⟩; exact .axAndI hA hB
  · rcases h with ⟨⟨hA, hB⟩, rfl⟩; exact .axOrI1 hA hB
  · rcases h with ⟨⟨hA, hB⟩, rfl⟩; exact .axOrI2 hA hB
  · rcases h with ⟨⟨⟨hA, hB⟩, hC⟩, rfl⟩; exact .axOrE hA hB hC
  · rcases h with ⟨⟨hA, hB⟩, rfl⟩; exact .axLin hA hB
  · rcases h with ⟨⟨hA, ht⟩, rfl⟩; exact .axAllE hA ht
  · rcases h with ⟨⟨hA, ht⟩, rfl⟩; exact .axExI hA ht
  · rcases h with ⟨⟨hA, hB⟩, rfl⟩; exact .axAllImp hA hB
  · rcases h with ⟨⟨hA, hB⟩, rfl⟩; exact .axExImp hA hB
  · rcases h with ⟨⟨hA, hB⟩, rfl⟩; exact .axQS hA hB
  · cases mode with
    | std => cases h
    | iso0 =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨hA, rfl⟩; exact .axIso0 rfl hA
    | fin m =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
      rcases h with ⟨⟨hlen, has⟩, rfl⟩; exact .axFin rfl hlen has

private theorem gProv_of_checkProofList {mode : ProvMode} :
    ∀ {π : List ProofLine}, checkProofList mode π = true → ∀ p ∈ π, GProv mode (lineFormula p)
  | [], _, _, h => by cases h
  | ln :: rest, h, p, hp => by
    simp only [checkProofList, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hp with rfl | hp'
    · simp only [checkStep, Bool.or_eq_true] at h
      rcases h.1 with (hax | hmp) | hgen
      · exact gProv_of_checkAxiomLine hax
      · simp only [List.any_eq_true, decide_eq_true_eq] at hmp
        rcases hmp with ⟨p1, hp1, p2, hp2, hq⟩
        have h1 := gProv_of_checkProofList h.2 p1 hp1
        have h2 := gProv_of_checkProofList h.2 p2 hp2
        rw [hq] at h2
        exact .mp h2 h1
      · simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hgen
        rcases hgen with ⟨⟨⟨hA, hc⟩, hφ⟩, p1, hp1, heq⟩
        have h1 := gProv_of_checkProofList h.2 p1 hp1
        rw [heq] at h1
        change GProv mode p.1.1.1
        rw [hφ]
        exact .constGen hA hc h1
    · exact gProv_of_checkProofList h.2 p hp'

private theorem checkStep_mono {mode : ProvMode} {l₁ l₂ : List ProofLine}
    (hsub : ∀ x ∈ l₁, x ∈ l₂) {ln : ProofLine}
    (h : checkStep mode l₁ ln = true) : checkStep mode l₂ ln = true := by
  simp only [checkStep, Bool.or_eq_true] at h ⊢
  rcases h with (hax | hmp) | hgen
  · exact Or.inl (Or.inl hax)
  · refine Or.inl (Or.inr ?_)
    simp only [List.any_eq_true, decide_eq_true_eq] at hmp ⊢
    rcases hmp with ⟨p1, hp1, p2, hp2, heq⟩
    exact ⟨p1, hsub p1 hp1, p2, hsub p2 hp2, heq⟩
  · refine Or.inr ?_
    simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hgen ⊢
    rcases hgen with ⟨h1, p1, hp1, heq⟩
    exact ⟨h1, p1, hsub p1 hp1, heq⟩

private theorem checkProofList_append {mode : ProvMode} {π₁ π₂ : List ProofLine}
    (h1 : checkProofList mode π₁ = true) (h2 : checkProofList mode π₂ = true) :
    checkProofList mode (π₁ ++ π₂) = true := by
  induction π₁ with
  | nil => exact h2
  | cons hd tl ih =>
    simp only [List.cons_append, checkProofList, Bool.and_eq_true] at h1 ⊢
    exact ⟨checkStep_mono (fun x hx ↦ List.mem_append_left _ hx) h1.1, ih h1.2⟩

private theorem exists_validProof_of_gProv {mode : ProvMode} {φ : RawGFormula}
    (h : GProv mode φ) : ∃ π, isValidProof mode π φ = true := by
  have single : ∀ (φ' A B C : RawGFormula) (as : List RawGFormula) (t : RawGTerm),
      checkAxiomLine mode (((φ', A), (B, C)), (as, t, 0)) = true →
      ∃ π, isValidProof mode π φ' = true := fun φ' A B C as t hax ↦
    ⟨[(((φ', A), (B, C)), (as, t, 0))], by
      simp [isValidProof, checkProofList, checkStep, lineFormula, hax]⟩
  induction h with
  | @axK A B hA hB =>
    exact single _ A B .bot [] (.var 0) (by simp [checkAxiomLine, hA, hB])
  | @axS A B C hA hB hC =>
    exact single _ A B C [] (.var 0) (by simp [checkAxiomLine, hA, hB, hC])
  | @axBot A hA =>
    exact single _ A .bot .bot [] (.var 0) (by simp [checkAxiomLine, hA])
  | @axAndE1 A B hA hB =>
    exact single _ A B .bot [] (.var 0) (by simp [checkAxiomLine, hA, hB])
  | @axAndE2 A B hA hB =>
    exact single _ A B .bot [] (.var 0) (by simp [checkAxiomLine, hA, hB])
  | @axAndI A B hA hB =>
    exact single _ A B .bot [] (.var 0) (by simp [checkAxiomLine, hA, hB])
  | @axOrI1 A B hA hB =>
    exact single _ A B .bot [] (.var 0) (by simp [checkAxiomLine, hA, hB])
  | @axOrI2 A B hA hB =>
    exact single _ A B .bot [] (.var 0) (by simp [checkAxiomLine, hA, hB])
  | @axOrE A B C hA hB hC =>
    exact single _ A B C [] (.var 0) (by simp [checkAxiomLine, hA, hB, hC])
  | @axLin A B hA hB =>
    exact single _ A B .bot [] (.var 0) (by simp [checkAxiomLine, hA, hB])
  | @axAllE ψ t hψ ht =>
    exact single _ ψ .bot .bot [] t (by simp [checkAxiomLine, hψ, ht])
  | @axExI ψ t hψ ht =>
    exact single _ ψ .bot .bot [] t (by simp [checkAxiomLine, hψ, ht])
  | @axAllImp A ψ hA hψ =>
    exact single _ A ψ .bot [] (.var 0) (by simp [checkAxiomLine, hA, hψ])
  | @axExImp A ψ hA hψ =>
    exact single _ A ψ .bot [] (.var 0) (by simp [checkAxiomLine, hA, hψ])
  | @axQS A ψ hA hψ =>
    exact single _ A ψ .bot [] (.var 0) (by simp [checkAxiomLine, hA, hψ])
  | @axIso0 ψ hmode hψ =>
    subst hmode
    exact single _ ψ .bot .bot [] (.var 0) (by simp [checkAxiomLine, hψ])
  | @axFin m as hmode hlen has =>
    subst hmode
    exact single _ .bot .bot .bot as (.var 0) (by
      simp only [checkAxiomLine, hlen, decide_true, Bool.true_and, Bool.and_true,
        Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq]
      exact Or.inr has)
  | @mp A B _ _ ih1 ih2 =>
    rcases ih1 with ⟨π₁, hπ₁⟩
    rcases ih2 with ⟨π₂, hπ₂⟩
    simp only [isValidProof, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hπ₁ hπ₂
    rcases hπ₁ with ⟨hc1, p1, hp1, heq1⟩
    rcases hπ₂ with ⟨hc2, p2, hp2, heq2⟩
    refine ⟨(((B, .bot), (.bot, .bot)), ([], .var 0, 0)) :: (π₁ ++ π₂), ?_⟩
    simp only [isValidProof, checkProofList, lineFormula, Bool.and_eq_true, List.any_cons,
      decide_eq_true_eq, Bool.or_eq_true]
    refine ⟨⟨?_, checkProofList_append hc1 hc2⟩, Or.inl trivial⟩
    simp only [checkStep, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq]
    exact Or.inl (Or.inr ⟨p2, List.mem_append_right _ hp2, p1, List.mem_append_left _ hp1,
      by rw [heq1, heq2]⟩)
  | @constGen ψ c hψ hc _ ih =>
    rcases ih with ⟨π, hπ⟩
    simp only [isValidProof, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hπ
    rcases hπ with ⟨hchk, p, hp, heq⟩
    refine ⟨(((.all ψ, ψ), (.bot, .bot)), ([], .var 0, c)) :: π, ?_⟩
    simp only [isValidProof, checkProofList, lineFormula, Bool.and_eq_true, List.any_cons,
      decide_eq_true_eq, Bool.or_eq_true]
    refine ⟨⟨?_, hchk⟩, Or.inl trivial⟩
    simp only [checkStep, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true]
    exact Or.inr ⟨⟨⟨hψ, hc⟩, trivial⟩, p, hp, heq⟩

/-- Provability in `GProv mode` is recursively enumerable (`REPred`). -/
theorem rePred_gProv (mode : ProvMode) :
    REPred (fun φ : GSentence stdLang ↦ GProv mode (ofGFormula φ)) := by
  have hcp : ComputablePred
      (Function.uncurry fun (φ : GSentence stdLang) (π : List ProofLine) ↦
        isValidProof mode π (ofGFormula φ) = true) :=
    (Primrec.eq.comp
      ((primrec₂_isValidProof mode).comp snd (primrec_ofGFormula_sentence.comp fst))
      (const true)).computablePred
  have hre := hcp.rePred_exists
  refine hre.of_eq fun φ ↦ ?_
  constructor
  · rintro ⟨π, hπ⟩
    simp only [isValidProof, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hπ
    rcases hπ with ⟨hchk, p, hp, heq⟩
    have h1 := gProv_of_checkProofList hchk p hp
    rwa [heq] at h1
  · exact exists_validProof_of_gProv

end ProofChecker

end Papers.arxiv_2512_05772
