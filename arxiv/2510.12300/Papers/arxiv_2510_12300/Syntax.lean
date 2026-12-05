module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastián Urciuoli, "On the Formal
   Metatheory of the Pure Type Systems using One-sorted Variable Names and Multiple
   Substitutions", arXiv:2510.12300, https://arxiv.org/abs/2510.12300, DOI:
   https://doi.org/10.4204/EPTCS.431.2. Original paper copyright (c) 2025 Sebastián Urciuoli,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Nat.Find
public import Mathlib.Logic.Function.Basic
import Mathlib.Data.Fintype.EquivFin

/-!
# Syntax, Choice Functions, and Stoughton's Multiple Substitutions

This module formalizes the first-order syntax, variable supplies, canonical fresh-name choice
functions, domain-restricted substitutions, and capture-avoiding multiple substitutions for
Church-style $\lambda$-terms with $\Pi$-types from `arXiv:2510.12300` (Sections 2.1–2.3),
proved unconditionally under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_12300.VarSupply`: decidable variable type equipped with `encode : V → ℕ`
  and right-inverse `decode : ℕ → V`, instantiated on `ℕ` (`instVarSupplyNat`) and `String`
  (`instVarSupplyString`), and implying `Infinite V` (`instInfiniteOfVarSupply`).
* `Papers.arxiv_2510_12300.Term`: inductive syntax of Church-style $\lambda$-terms with
  constants, one-sorted variables, type-annotated $\lambda$-abstractions, $\Pi$-types, and
  application, together with structural size `termSize`.
* `Papers.arxiv_2510_12300.delVar`, `Papers.arxiv_2510_12300.fv`,
  `Papers.arxiv_2510_12300.FreeIn`, `Papers.arxiv_2510_12300.FreshFor`: list deletion, free
  variable extraction, free-occurrence relation, and freshness relation, along with list
  membership characterizations `appIn`, `delIn`, `appNotIn`, and `delNotIn`.
* `Papers.arxiv_2510_12300.exists_nat_not_mem`, `Papers.arxiv_2510_12300.chiNat`,
  `Papers.arxiv_2510_12300.chiVar`, `Papers.arxiv_2510_12300.xpfresh`,
  `Papers.arxiv_2510_12300.Xpfresh`: canonical least-index fresh natural number and fresh
  variable choice operators with freshness and extensionality.
* `Papers.arxiv_2510_12300.Sub`, `Papers.arxiv_2510_12300.idSub`,
  `Papers.arxiv_2510_12300.updSub`, `Papers.arxiv_2510_12300.Res`,
  `Papers.arxiv_2510_12300.chiRes`, `Papers.arxiv_2510_12300.FreeInRes`,
  `Papers.arxiv_2510_12300.FreshForRes`, `Papers.arxiv_2510_12300.Xfresh`: multiple
  substitutions, finite list restrictions, and restriction-level fresh-variable selection.
* `Papers.arxiv_2510_12300.sub`, `Papers.arxiv_2510_12300.unarySub`,
  `Papers.arxiv_2510_12300.noCapture`: structurally recursive capture-avoiding multiple
  substitution, unary substitution, and exact free-variable characterization.
* `Papers.arxiv_2510_12300.EqRes`, `Papers.arxiv_2510_12300.EqSubOn`,
  `Papers.arxiv_2510_12300.compSub`, `Papers.arxiv_2510_12300.subEqRes`,
  `Papers.arxiv_2510_12300.updFresh`, `Papers.arxiv_2510_12300.composRenUpd`,
  `Papers.arxiv_2510_12300.subDistribUpd`, `Papers.arxiv_2510_12300.subComp`: equality of
  restrictions, substitution composition, and algebraic substitution laws.

## Source correspondence

* Section 2.1, variable supply assumptions: `VarSupply`, `instVarSupplyNat`,
  `instVarSupplyString`.
* `\label{fig:syntax}` (Figure 1a): `Term`.
* `\label{fig:fv}` (Figure 1b) and free/fresh definitions: `delVar`, `fv`, `FreeIn`, `FreshFor`.
* `\label{lemma:genList}`: `appIn`, `delIn`, `appNotIn`, `delNotIn`.
* `\label{lemma:chiPrimeOriginal}`: `chiNat`, `xpfresh`.
* `\label{lemma:chiPrime}`: `chiVar`, `Xpfresh`.
* Section 2.3 and `\label{lemma:chi}`: `Sub`, `idSub`, `updSub`, `Res`, `chiRes`, `FreeInRes`,
  `FreshForRes`, `Xfresh`.
* Section 2.3 and `\label{lemma:nocapture}`: `sub`, `unarySub`, `noCapture`.
* `\label{lemma:substitutionProperties}`:
  - `\label{lemma:subEqRes}`: `subEqRes`,
  - `\label{lemma:updFresh}`: `updFresh`,
  - `\label{lemma:exp}`: `composRenUpd`,
  - `\label{lemma:subDistribUpd}`: `subDistribUpd`,
  - `\label{lemma:subComp}`: `subComp`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_12300

/-! ### Variable supply -/

/-- A variable supply is a type with decidable equality equipped with an encoding into natural
numbers and a right-inverse decoding from natural numbers. -/
class VarSupply (V : Type*) where
  /-- Decidable propositional equality on variable names. -/
  decEq : DecidableEq V
  /-- Encodes a variable name as a natural number. -/
  encode : V → ℕ
  /-- Decodes a natural number into a variable name. -/
  decode : ℕ → V
  /-- Decoding followed by encoding is the identity on natural numbers. -/
  encode_decode : Function.RightInverse decode encode

/-- Every variable supply provides decidable equality on variable names. -/
scoped instance instDecidableEqOfVarSupply (V : Type*) [h : VarSupply V] : DecidableEq V :=
  h.decEq

/-- Encoding a decoded natural number recovers the original natural number. -/
@[simp, grind =]
lemma encode_decode_apply {V : Type*} [VarSupply V] (n : ℕ) :
    VarSupply.encode (VarSupply.decode (V := V) n) = n :=
  VarSupply.encode_decode n

/-- The decoding map of any variable supply is injective. -/
lemma decode_injective (V : Type*) [VarSupply V] :
    Function.Injective (VarSupply.decode (V := V)) :=
  (VarSupply.encode_decode (V := V)).injective

/-- Every variable supply is infinite because it admits an injection from `ℕ`. -/
scoped instance instInfiniteOfVarSupply (V : Type*) [VarSupply V] : Infinite V :=
  Infinite.of_injective _ (decode_injective V)

/-- Natural numbers form a canonical variable supply under identity encoding and decoding. -/
instance instVarSupplyNat : VarSupply ℕ where
  decEq := inferInstance
  encode := id
  decode := id
  encode_decode := by
    intro n
    rfl

/-- Strings form a variable supply by encoding each string as its character length and decoding
`n` as the string of `n` copies of `'a'`. -/
instance instVarSupplyString : VarSupply String where
  decEq := inferInstance
  encode s := s.toList.length
  decode n := String.ofList (List.replicate n 'a')
  encode_decode := by
    intro n
    simp

/-! ### Syntax of Church-style $\lambda$-terms with $\Pi$-types -/

/-- First-order abstract syntax of Church-style $\lambda$-terms with $\Pi$-types over an arbitrary
type `C` of constants and one-sorted variable names `V`. -/
inductive Term (C V : Type*) : Type _ where
  /-- Constant symbol term. -/
  | const : C → Term C V
  /-- Variable term. -/
  | var : V → Term C V
  /-- Type-annotated (Church-style) $\lambda$-abstraction. -/
  | lam : V → Term C V → Term C V → Term C V
  /-- Dependent function ($\Pi$) type expression. -/
  | pi : V → Term C V → Term C V → Term C V
  /-- Function application term. -/
  | app : Term C V → Term C V → Term C V
  deriving DecidableEq

/-- Whenever the variable type `V` is nonempty, `Term C V` has at least two distinct inhabitants. -/
instance instNontrivialTerm {C V : Type*} [Nonempty V] : Nontrivial (Term C V) := by
  obtain ⟨v⟩ := ‹Nonempty V›
  exact ⟨.var v, .app (.var v) (.var v), by simp⟩

/-- Structural node count of a Church-style $\lambda$-term. -/
def termSize {C V : Type*} : Term C V → ℕ
  | .const _ => 1
  | .var _ => 1
  | .lam _ A M => termSize A + termSize M + 1
  | .pi _ A B => termSize A + termSize B + 1
  | .app M N => termSize M + termSize N + 1

/-- Definitional unfolding of `termSize` by pattern matching on the term constructor. -/
lemma termSize_def {C V : Type*} (M : Term C V) :
    termSize M =
      match M with
      | .const _ => 1
      | .var _ => 1
      | .lam _ A N => termSize A + termSize N + 1
      | .pi _ A B => termSize A + termSize B + 1
      | .app P Q => termSize P + termSize Q + 1 := by
  cases M <;> rfl

@[simp, grind =]
lemma termSize_const {C V : Type*} (k : C) : termSize (.const k : Term C V) = 1 := rfl

@[simp, grind =]
lemma termSize_var {C V : Type*} (x : V) : termSize (.var x : Term C V) = 1 := rfl

@[simp, grind =]
lemma termSize_lam {C V : Type*} (x : V) (A M : Term C V) :
    termSize (.lam x A M) = termSize A + termSize M + 1 := rfl

@[simp, grind =]
lemma termSize_pi {C V : Type*} (x : V) (A B : Term C V) :
    termSize (.pi x A B) = termSize A + termSize B + 1 := rfl

@[simp, grind =]
lemma termSize_app {C V : Type*} (M N : Term C V) :
    termSize (.app M N) = termSize M + termSize N + 1 := rfl

/-- Every term has strictly positive `termSize`. -/
lemma termSize_pos {C V : Type*} (M : Term C V) : 0 < termSize M := by
  cases M <;> simp

/-! ### Free and fresh variables -/

/-- Deletes all occurrences of a variable `y` from a list `xs`. -/
def delVar {V : Type*} [DecidableEq V] (xs : List V) (y : V) : List V :=
  xs.filter (fun x ↦ decide (x ≠ y))

/-- Definitional unfolding of `delVar` in terms of `List.filter`. -/
lemma delVar_def {V : Type*} [DecidableEq V] (xs : List V) (y : V) :
    delVar xs y = xs.filter (fun x ↦ decide (x ≠ y)) := rfl

@[simp, grind =]
lemma delVar_nil {V : Type*} [DecidableEq V] (y : V) : delVar ([] : List V) y = [] := rfl

@[simp]
lemma delVar_cons_self {V : Type*} [DecidableEq V] (x : V) (xs : List V) :
    delVar (x :: xs) x = delVar xs x := by
  simp [delVar_def]

/-- Deleting `y` from `x :: xs` preserves the head `x` whenever `x ≠ y`. -/
lemma delVar_cons_of_ne {V : Type*} [DecidableEq V] {x y : V} {xs : List V} (h : x ≠ y) :
    delVar (x :: xs) y = x :: delVar xs y := by
  simp [delVar_def, h]

/-- Variable deletion distributes over list concatenation. -/
lemma delVar_append {V : Type*} [DecidableEq V] (xs ys : List V) (z : V) :
    delVar (xs ++ ys) z = delVar xs z ++ delVar ys z := by
  simp [delVar_def, List.filter_append]

/-- Membership in a concatenated list holds if and only if membership holds in either list. -/
theorem appIn {V : Type*} {x : V} {xs ys : List V} :
    x ∈ xs ++ ys ↔ x ∈ xs ∨ x ∈ ys :=
  List.mem_append

/-- Membership in `delVar xs y` holds if and only if `x ≠ y` and `x ∈ xs`. -/
theorem delIn {V : Type*} [DecidableEq V] {x y : V} {xs : List V} :
    x ∈ delVar xs y ↔ x ≠ y ∧ x ∈ xs := by
  simp [delVar_def, and_comm]

/-- Non-membership in `xs ++ ys` holds if and only if the element belongs to neither list. -/
theorem appNotIn {V : Type*} {x : V} {xs ys : List V} :
    x ∉ xs ++ ys ↔ x ∉ xs ∧ x ∉ ys := by
  rw [appIn, not_or]

/-- Non-membership in `delVar xs y` holds if and only if `x = y` or `x ∉ xs`. -/
theorem delNotIn {V : Type*} [DecidableEq V] {x y : V} {xs : List V} :
    x ∉ delVar xs y ↔ x = y ∨ x ∉ xs := by
  rw [delIn]
  by_cases h : x = y <;> simp [h]

/-- Computes the list of free variable occurrences of a term. -/
def fv {C V : Type*} [DecidableEq V] : Term C V → List V
  | .const _ => []
  | .var x => [x]
  | .lam x A M => fv A ++ delVar (fv M) x
  | .pi x A B => fv A ++ delVar (fv B) x
  | .app M N => fv M ++ fv N

/-- Definitional unfolding of `fv` by pattern matching on the term constructor. -/
lemma fv_def {C V : Type*} [DecidableEq V] (M : Term C V) :
    fv M =
      match M with
      | .const _ => []
      | .var x => [x]
      | .lam x A N => fv A ++ delVar (fv N) x
      | .pi x A B => fv A ++ delVar (fv B) x
      | .app P Q => fv P ++ fv Q := by
  cases M <;> rfl

@[simp, grind =]
lemma fv_const {C V : Type*} [DecidableEq V] (k : C) : fv (.const k : Term C V) = [] := rfl

@[simp, grind =]
lemma fv_var {C V : Type*} [DecidableEq V] (x : V) : fv (.var x : Term C V) = [x] := rfl

@[simp, grind =]
lemma fv_lam {C V : Type*} [DecidableEq V] (x : V) (A M : Term C V) :
    fv (.lam x A M) = fv A ++ delVar (fv M) x := rfl

@[simp, grind =]
lemma fv_pi {C V : Type*} [DecidableEq V] (x : V) (A B : Term C V) :
    fv (.pi x A B) = fv A ++ delVar (fv B) x := rfl

@[simp, grind =]
lemma fv_app {C V : Type*} [DecidableEq V] (M N : Term C V) :
    fv (.app M N) = fv M ++ fv N := rfl

/-- Predicate asserting that variable `x` occurs free in term `M`. -/
def FreeIn {C V : Type*} [DecidableEq V] (x : V) (M : Term C V) : Prop :=
  x ∈ fv M

/-- Definitional unfolding of `FreeIn`. -/
lemma freeIn_def {C V : Type*} [DecidableEq V] (x : V) (M : Term C V) :
    FreeIn x M = (x ∈ fv M) := rfl

@[simp, grind =]
lemma freeIn_iff {C V : Type*} [DecidableEq V] {x : V} {M : Term C V} :
    FreeIn x M ↔ x ∈ fv M := Iff.rfl

/-- No variable occurs free in a constant term. -/
lemma not_freeIn_const {C V : Type*} [DecidableEq V] (x : V) (k : C) :
    ¬ FreeIn x (.const k : Term C V) := by
  simp

/-- A variable `x` occurs free in `.var y` if and only if `x = y`. -/
lemma freeIn_var_iff {C V : Type*} [DecidableEq V] {x y : V} :
    FreeIn x (.var y : Term C V) ↔ x = y := by
  simp

/-- Free-occurrence characterization for $\lambda$-abstractions. -/
lemma freeIn_lam_iff {C V : Type*} [DecidableEq V] {x y : V} {A M : Term C V} :
    FreeIn x (.lam y A M) ↔ FreeIn x A ∨ x ≠ y ∧ FreeIn x M := by
  simp [delIn]

/-- Free-occurrence characterization for $\Pi$-types. -/
lemma freeIn_pi_iff {C V : Type*} [DecidableEq V] {x y : V} {A B : Term C V} :
    FreeIn x (.pi y A B) ↔ FreeIn x A ∨ x ≠ y ∧ FreeIn x B := by
  simp [delIn]

/-- Free-occurrence characterization for applications. -/
lemma freeIn_app_iff {C V : Type*} [DecidableEq V] {x : V} {M N : Term C V} :
    FreeIn x (.app M N) ↔ FreeIn x M ∨ FreeIn x N := by
  simp

/-- Predicate asserting that variable `x` is fresh for (does not occur free in) term `M`. -/
def FreshFor {C V : Type*} [DecidableEq V] (x : V) (M : Term C V) : Prop :=
  x ∉ fv M

/-- Definitional unfolding of `FreshFor`. -/
lemma freshFor_def {C V : Type*} [DecidableEq V] (x : V) (M : Term C V) :
    FreshFor x M = (x ∉ fv M) := rfl

@[simp, grind =]
lemma freshFor_iff {C V : Type*} [DecidableEq V] {x : V} {M : Term C V} :
    FreshFor x M ↔ x ∉ fv M := Iff.rfl

/-- A variable is fresh for `M` if and only if it does not occur free in `M`. -/
lemma freshFor_iff_not_freeIn {C V : Type*} [DecidableEq V] {x : V} {M : Term C V} :
    FreshFor x M ↔ ¬ FreeIn x M := Iff.rfl

/-- Every variable is fresh for a constant term. -/
lemma freshFor_const {C V : Type*} [DecidableEq V] (x : V) (k : C) :
    FreshFor x (.const k : Term C V) := by
  simp

/-- Variable `x` is fresh for `.var y` if and only if `x ≠ y`. -/
lemma freshFor_var_iff {C V : Type*} [DecidableEq V] {x y : V} :
    FreshFor x (.var y : Term C V) ↔ x ≠ y := by
  simp

/-- Freshness characterization for $\lambda$-abstractions. -/
lemma freshFor_lam_iff {C V : Type*} [DecidableEq V] {x y : V} {A M : Term C V} :
    FreshFor x (.lam y A M) ↔ FreshFor x A ∧ (x = y ∨ FreshFor x M) := by
  rw [freshFor_iff, fv_lam, appNotIn, delNotIn]
  rfl

/-- Freshness characterization for $\Pi$-types. -/
lemma freshFor_pi_iff {C V : Type*} [DecidableEq V] {x y : V} {A B : Term C V} :
    FreshFor x (.pi y A B) ↔ FreshFor x A ∧ (x = y ∨ FreshFor x B) := by
  rw [freshFor_iff, fv_pi, appNotIn, delNotIn]
  rfl

/-- Freshness characterization for applications. -/
lemma freshFor_app_iff {C V : Type*} [DecidableEq V] {x : V} {M N : Term C V} :
    FreshFor x (.app M N) ↔ FreshFor x M ∧ FreshFor x N := by
  simp [not_or]

/-! ### Choice functions -/

private def freshBound : List ℕ → ℕ
  | [] => 0
  | x :: xs => x + freshBound xs + 1

private lemma not_mem_of_freshBound_le {xs : List ℕ} {n : ℕ} (h : freshBound xs ≤ n) :
    n ∉ xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [freshBound] at h
    simp only [List.mem_cons, not_or]
    exact ⟨by omega, ih (by omega)⟩

/-- Every finite list of natural numbers omits at least one natural number. -/
lemma exists_nat_not_mem (xs : List ℕ) : ∃ n : ℕ, n ∉ xs :=
  ⟨freshBound xs, not_mem_of_freshBound_le (Nat.le_refl _)⟩

/-- Chooses the least natural number not occurring in `xs`. -/
def chiNat (xs : List ℕ) : ℕ :=
  Nat.find (exists_nat_not_mem xs)

/-- Definitional unfolding of `chiNat` in terms of `Nat.find`. -/
lemma chiNat_def (xs : List ℕ) :
    chiNat xs = Nat.find (exists_nat_not_mem xs) :=
  rfl

/-- The natural number chosen by `chiNat xs` does not belong to `xs`. -/
theorem xpfresh (xs : List ℕ) : chiNat xs ∉ xs :=
  Nat.find_spec (p := fun n ↦ n ∉ xs) _

/-- Every natural number strictly smaller than `chiNat xs` belongs to `xs`. -/
lemma chiNat_min {xs : List ℕ} {m : ℕ} (hm : m < chiNat xs) : m ∈ xs := by
  have h := Nat.find_min (p := fun n ↦ n ∉ xs) (exists_nat_not_mem xs) hm
  exact Decidable.of_not_not h

/-- `chiNat` depends only on the set of elements occurring in the input list. -/
lemma chiNat_congr {xs ys : List ℕ} (h : ∀ n, n ∈ xs ↔ n ∈ ys) :
    chiNat xs = chiNat ys := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact xpfresh xs ((h _).mpr (chiNat_min hlt))
  · exact xpfresh ys ((h _).mp (chiNat_min hgt))

/-- Chooses a canonical variable fresh for `xs` by encoding `xs`, choosing the least fresh natural
number, and decoding the result. -/
def chiVar {V : Type*} [VarSupply V] (xs : List V) : V :=
  VarSupply.decode (chiNat (xs.map VarSupply.encode))

/-- Definitional unfolding of `chiVar`. -/
lemma chiVar_def {V : Type*} [VarSupply V] (xs : List V) :
    chiVar xs = VarSupply.decode (chiNat (xs.map VarSupply.encode)) := rfl

/-- The variable selected by `chiVar xs` does not occur in `xs`. -/
theorem Xpfresh {V : Type*} [VarSupply V] (xs : List V) : chiVar xs ∉ xs := by
  intro hmem
  apply xpfresh (xs.map VarSupply.encode)
  have hmap : VarSupply.encode (chiVar xs) ∈ xs.map VarSupply.encode :=
    List.mem_map_of_mem hmem
  simpa [chiVar_def] using hmap

/-- `chiVar` depends only on list membership equivalence. -/
lemma chiVar_congr {V : Type*} [VarSupply V] {xs ys : List V}
    (h : ∀ v, v ∈ xs ↔ v ∈ ys) : chiVar xs = chiVar ys := by
  rw [chiVar_def, chiVar_def]
  congr 1
  apply chiNat_congr
  intro n
  simp only [List.mem_map]
  exact exists_congr fun v ↦ and_congr_left fun _ ↦ h v

/-! ### Substitutions, restrictions, and Stoughton's multiple substitution -/

/-- Multiple substitutions mapping every variable name to a term. -/
abbrev Sub (C V : Type*) : Type _ := V → Term C V

/-- Identity substitution mapping each variable to its variable term. -/
def idSub {C V : Type*} : Sub C V := Term.var

/-- Definitional unfolding of `idSub`. -/
lemma idSub_def {C V : Type*} : idSub (C := C) (V := V) = Term.var := rfl

@[simp, grind =]
lemma idSub_apply {C V : Type*} (x : V) : idSub (C := C) x = .var x := rfl

/-- Updates a substitution `σ` at variable `x` to return `N`, leaving other variables unchanged. -/
def updSub {C V : Type*} [DecidableEq V] (σ : Sub C V) (x : V) (N : Term C V) : Sub C V :=
  fun y ↦ if x = y then N else σ y

/-- Definitional unfolding of `updSub`. -/
lemma updSub_def {C V : Type*} [DecidableEq V] (σ : Sub C V) (x : V) (N : Term C V) :
    updSub σ x N = fun y ↦ if x = y then N else σ y := rfl

/-- Pointwise evaluation formula for `updSub`. -/
lemma updSub_apply {C V : Type*} [DecidableEq V] (σ : Sub C V) (x : V) (N : Term C V) (y : V) :
    updSub σ x N y = if x = y then N else σ y := rfl

@[simp, grind =]
lemma updSub_self {C V : Type*} [DecidableEq V] (σ : Sub C V) (x : V) (N : Term C V) :
    updSub σ x N x = N := by
  simp [updSub_apply]

/-- Evaluating `updSub σ x N` at `y` yields `σ y` whenever `x ≠ y`. -/
lemma updSub_of_ne {C V : Type*} [DecidableEq V] {σ : Sub C V} {x y : V} {N : Term C V}
    (h : x ≠ y) : updSub σ x N y = σ y := by
  simp [updSub_apply, h]

/-- Finite domain restrictions pairing a substitution with a list of variable names. -/
abbrev Res (C V : Type*) : Type _ := Sub C V × List V

/-- Selects a variable fresh for the images of all variables in a restriction. -/
def chiRes {C V : Type*} [VarSupply V] (r : Res C V) : V :=
  chiVar ((r.2.map (fv (C := C) ∘ r.1)).flatten)

/-- Definitional unfolding of `chiRes`. -/
lemma chiRes_def {C V : Type*} [VarSupply V] (r : Res C V) :
    chiRes r = chiVar ((r.2.map (fv (C := C) ∘ r.1)).flatten) := rfl

/-- Explicit pair formula for `chiRes (σ, xs)`. -/
lemma chiRes_mk {C V : Type*} [VarSupply V] (σ : Sub C V) (xs : List V) :
    chiRes (σ, xs) = chiVar ((xs.map (fv (C := C) ∘ σ)).flatten) := rfl

/-- Predicate asserting that variable `x` occurs free in `r.1 y` for some `y ∈ r.2`. -/
def FreeInRes {C V : Type*} [DecidableEq V] (x : V) (r : Res C V) : Prop :=
  ∃ y, y ∈ r.2 ∧ x ∈ fv (r.1 y)

/-- Definitional unfolding of `FreeInRes`. -/
lemma freeInRes_def {C V : Type*} [DecidableEq V] (x : V) (r : Res C V) :
    FreeInRes x r = (∃ y, y ∈ r.2 ∧ x ∈ fv (r.1 y)) := rfl

@[simp, grind =]
lemma freeInRes_iff {C V : Type*} [DecidableEq V] {x : V} {r : Res C V} :
    FreeInRes x r ↔ ∃ y, y ∈ r.2 ∧ x ∈ fv (r.1 y) := Iff.rfl

/-- Predicate asserting that variable `x` is fresh for `r.1 y` for every `y ∈ r.2`. -/
def FreshForRes {C V : Type*} [DecidableEq V] (x : V) (r : Res C V) : Prop :=
  ∀ y, y ∈ r.2 → FreshFor x (r.1 y)

/-- Definitional unfolding of `FreshForRes`. -/
lemma freshForRes_def {C V : Type*} [DecidableEq V] (x : V) (r : Res C V) :
    FreshForRes x r = (∀ y, y ∈ r.2 → FreshFor x (r.1 y)) := rfl

@[simp, grind =]
lemma freshForRes_iff {C V : Type*} [DecidableEq V] {x : V} {r : Res C V} :
    FreshForRes x r ↔ ∀ y, y ∈ r.2 → FreshFor x (r.1 y) := Iff.rfl

/-- Freshness for a restriction is equivalent to the negation of free occurrence in it. -/
lemma freshForRes_iff_not_freeInRes {C V : Type*} [DecidableEq V] {x : V} {r : Res C V} :
    FreshForRes x r ↔ ¬ FreeInRes x r := by
  simp

private lemma mem_flatten_map_fv_iff {C V : Type*} [DecidableEq V] {w : V} {r : Res C V} :
    w ∈ (r.2.map (fv (C := C) ∘ r.1)).flatten ↔ FreeInRes w r := by
  simp [List.mem_flatten]

/-- For every substitution `σ` and variable list `xs`, `chiRes (σ, xs)` is fresh for `(σ, xs)`. -/
theorem Xfresh {C V : Type*} [VarSupply V] (σ : Sub C V) (xs : List V) :
    FreshForRes (chiRes (σ, xs)) (σ, xs) := by
  rw [freshForRes_iff_not_freeInRes, ← mem_flatten_map_fv_iff, chiRes_mk]
  exact Xpfresh _

/-- `chiRes` depends only on the predicate `FreeInRes · (σ, xs)` of free variables in the
restricted image. -/
lemma chiRes_congr {C V : Type*} [VarSupply V] {σ σ' : Sub C V} {xs xs' : List V}
    (h : ∀ w, FreeInRes w (σ, xs) ↔ FreeInRes w (σ', xs')) :
    chiRes (σ, xs) = chiRes (σ', xs') := by
  rw [chiRes_mk, chiRes_mk]
  apply chiVar_congr
  intro w
  rw [mem_flatten_map_fv_iff (r := (σ, xs)), mem_flatten_map_fv_iff (r := (σ', xs'))]
  exact h w

/-- Stoughton's capture-avoiding simultaneous substitution on Church-style $\lambda$-terms with
$\Pi$-types, defined by structural recursion while canonically renaming bound variables. -/
def sub {C V : Type*} [VarSupply V] : Term C V → Sub C V → Term C V
  | .const k, _ => .const k
  | .var x, σ => σ x
  | .app M N, σ => .app (sub M σ) (sub N σ)
  | .lam x A M, σ =>
    let y := chiRes (σ, delVar (fv M) x)
    .lam y (sub A σ) (sub M (updSub σ x (.var y)))
  | .pi x A B, σ =>
    let y := chiRes (σ, delVar (fv B) x)
    .pi y (sub A σ) (sub B (updSub σ x (.var y)))

/-- Definitional unfolding of `sub` by pattern matching on the term constructor. -/
lemma sub_def {C V : Type*} [VarSupply V] (M : Term C V) (σ : Sub C V) :
    sub M σ =
      match M with
      | .const k => .const k
      | .var x => σ x
      | .app P Q => .app (sub P σ) (sub Q σ)
      | .lam x A N =>
        let y := chiRes (σ, delVar (fv N) x)
        .lam y (sub A σ) (sub N (updSub σ x (.var y)))
      | .pi x A B =>
        let y := chiRes (σ, delVar (fv B) x)
        .pi y (sub A σ) (sub B (updSub σ x (.var y))) := by
  cases M <;> rfl

@[simp, grind =]
lemma sub_const {C V : Type*} [VarSupply V] (k : C) (σ : Sub C V) :
    sub (.const k) σ = .const k := rfl

@[simp, grind =]
lemma sub_var {C V : Type*} [VarSupply V] (x : V) (σ : Sub C V) :
    sub (.var x) σ = σ x := rfl

@[simp, grind =]
lemma sub_app {C V : Type*} [VarSupply V] (M N : Term C V) (σ : Sub C V) :
    sub (.app M N) σ = .app (sub M σ) (sub N σ) := rfl

@[simp, grind =]
lemma sub_lam {C V : Type*} [VarSupply V] (x : V) (A M : Term C V) (σ : Sub C V) :
    sub (.lam x A M) σ =
      .lam (chiRes (σ, delVar (fv M) x)) (sub A σ)
        (sub M (updSub σ x (.var (chiRes (σ, delVar (fv M) x))))) := rfl

@[simp, grind =]
lemma sub_pi {C V : Type*} [VarSupply V] (x : V) (A B : Term C V) (σ : Sub C V) :
    sub (.pi x A B) σ =
      .pi (chiRes (σ, delVar (fv B) x)) (sub A σ)
        (sub B (updSub σ x (.var (chiRes (σ, delVar (fv B) x))))) := rfl

/-- Capture-avoiding unary substitution `M [ x := N ]`, defined via `sub` and `updSub idSub`. -/
def unarySub {C V : Type*} [VarSupply V] (M : Term C V) (x : V) (N : Term C V) : Term C V :=
  sub M (updSub idSub x N)

/-- Definitional unfolding of `unarySub`. -/
lemma unarySub_def {C V : Type*} [VarSupply V] (M : Term C V) (x : V) (N : Term C V) :
    unarySub M x N = sub M (updSub idSub x N) := rfl

@[simp, grind =]
lemma unarySub_const {C V : Type*} [VarSupply V] (k : C) (x : V) (N : Term C V) :
    unarySub (.const k) x N = .const k := rfl

@[simp]
lemma unarySub_var_self {C V : Type*} [VarSupply V] (x : V) (N : Term C V) :
    unarySub (.var x) x N = N := by
  simp [unarySub_def]

/-- Unary substitution at `x` leaves `.var y` unchanged whenever `x ≠ y`. -/
lemma unarySub_var_of_ne {C V : Type*} [VarSupply V] {x y : V} {N : Term C V} (h : x ≠ y) :
    unarySub (.var y) x N = .var y := by
  simp [unarySub_def, updSub_of_ne h]

@[simp, grind =]
lemma unarySub_app {C V : Type*} [VarSupply V] (M₁ M₂ : Term C V) (x : V) (N : Term C V) :
    unarySub (.app M₁ M₂) x N = .app (unarySub M₁ x N) (unarySub M₂ x N) := rfl

/-- Unfolding formula for unary substitution on a $\lambda$-abstraction. -/
lemma unarySub_lam {C V : Type*} [VarSupply V] (y : V) (A M : Term C V) (x : V) (N : Term C V) :
    unarySub (.lam y A M) x N =
      let z := chiRes (updSub idSub x N, delVar (fv M) y)
      .lam z (unarySub A x N) (sub M (updSub (updSub idSub x N) y (.var z))) := rfl

/-- Unfolding formula for unary substitution on a $\Pi$-type. -/
lemma unarySub_pi {C V : Type*} [VarSupply V] (y : V) (A B : Term C V) (x : V) (N : Term C V) :
    unarySub (.pi y A B) x N =
      let z := chiRes (updSub idSub x N, delVar (fv B) y)
      .pi z (unarySub A x N) (sub B (updSub (updSub idSub x N) y (.var z))) := rfl

private lemma isRenaming_updSub_var {C V : Type*} [DecidableEq V] {ρ : Sub C V}
    (hρ : ∀ v, ∃ w, ρ v = .var w) (x y : V) :
    ∀ v, ∃ w, updSub ρ x (.var y) v = .var w := by
  intro v
  by_cases hxv : x = v
  · subst hxv
    exact ⟨y, updSub_self ρ x (.var y)⟩
  · obtain ⟨w, hw⟩ := hρ v
    exact ⟨w, by rw [updSub_of_ne hxv, hw]⟩

/-- Every variable-for-variable renaming preserves `termSize`. -/
lemma termSize_sub_of_isRenaming {C V : Type*} [VarSupply V] {M : Term C V} {ρ : Sub C V}
    (hρ : ∀ v, ∃ w, ρ v = .var w) : termSize (sub M ρ) = termSize M := by
  induction M generalizing ρ with
  | const _ => rfl
  | var v =>
    obtain ⟨w, hw⟩ := hρ v
    simp [hw]
  | app M N ihM ihN =>
    simp [ihM hρ, ihN hρ]
  | lam x A M ihA ihM =>
    simp [ihA hρ, ihM (isRenaming_updSub_var hρ _ _)]
  | pi x A B ihA ihB =>
    simp [ihA hρ, ihB (isRenaming_updSub_var hρ _ _)]

@[simp, grind =]
lemma termSize_unarySub_var {C V : Type*} [VarSupply V] (M : Term C V) (x y : V) :
    termSize (unarySub M x (.var y)) = termSize M :=
  termSize_sub_of_isRenaming (isRenaming_updSub_var (fun v ↦ ⟨v, rfl⟩) x y)

@[simp, grind =]
lemma termSize_sub_idSub {C V : Type*} [VarSupply V] (M : Term C V) :
    termSize (sub M idSub) = termSize M :=
  termSize_sub_of_isRenaming (fun v ↦ ⟨v, rfl⟩)

private lemma freeInRes_updSub_var_binder_iff {C V : Type*} [VarSupply V] {x v : V}
    {B : Term C V} {σ : Sub C V} :
    (x ≠ chiRes (σ, delVar (fv B) v) ∧
        FreeInRes x (updSub σ v (.var (chiRes (σ, delVar (fv B) v))), fv B)) ↔
      FreeInRes x (σ, delVar (fv B) v) := by
  set y := chiRes (σ, delVar (fv B) v)
  simp only [freeInRes_iff]
  constructor
  · rintro ⟨hxne, w, hwB, hxw⟩
    by_cases hvw : v = w
    · subst hvw
      simp only [updSub_self, fv_var, List.mem_singleton] at hxw
      exact False.elim (hxne hxw)
    · exact ⟨w, delIn.mpr ⟨Ne.symm hvw, hwB⟩, by rwa [updSub_of_ne hvw] at hxw⟩
  · rintro ⟨w, hwdel, hxw⟩
    have hy : FreshFor y (σ w) := (freshForRes_iff.mp (Xfresh σ (delVar (fv B) v))) w hwdel
    have hxne : x ≠ y := by
      rintro rfl
      exact hy hxw
    obtain ⟨hwv, hwB⟩ := delIn.mp hwdel
    exact ⟨hxne, w, hwB, by rwa [updSub_of_ne (Ne.symm hwv)]⟩

private lemma freeInRes_append_iff {C V : Type*} [DecidableEq V] {x : V} {σ : Sub C V}
    {xs ys : List V} :
    FreeInRes x (σ, xs ++ ys) ↔ FreeInRes x (σ, xs) ∨ FreeInRes x (σ, ys) := by
  simp only [freeInRes_iff, appIn]
  constructor
  · rintro ⟨y, hy | hy, hx⟩
    · exact Or.inl ⟨y, hy, hx⟩
    · exact Or.inr ⟨y, hy, hx⟩
  · rintro (⟨y, hy, hx⟩ | ⟨y, hy, hx⟩)
    · exact ⟨y, Or.inl hy, hx⟩
    · exact ⟨y, Or.inr hy, hx⟩

/-- Capture-avoidance theorem: `x` occurs free in `sub M σ` if and only if `x` occurs free in
`σ y` for some free variable `y` of `M`. -/
theorem noCapture {C V : Type*} [VarSupply V] {x : V} {M : Term C V} {σ : Sub C V} :
    x ∈ fv (sub M σ) ↔ FreeInRes x (σ, fv M) := by
  induction M generalizing σ with
  | const _ =>
    simp
  | var v =>
    simp
  | app M N ihM ihN =>
    rw [sub_app, fv_app, appIn, ihM, ihN, fv_app, freeInRes_append_iff]
  | lam v A M ihA ihM =>
    rw [sub_lam, fv_lam, appIn, delIn, ihA, ihM, freeInRes_updSub_var_binder_iff, fv_lam,
      freeInRes_append_iff]
  | pi v A B ihA ihB =>
    rw [sub_pi, fv_pi, appIn, delIn, ihA, ihB, freeInRes_updSub_var_binder_iff, fv_pi,
      freeInRes_append_iff]

/-- Extensional equality on restrictions: mutual list inclusion of domains and pointwise equality
of substitutions on that domain. -/
def EqRes {C V : Type*} (r r' : Res C V) : Prop :=
  (r.2 ⊆ r'.2 ∧ r'.2 ⊆ r.2) ∧ ∀ x, x ∈ r.2 → r.1 x = r'.1 x

/-- Definitional unfolding of `EqRes`. -/
lemma eqRes_def {C V : Type*} (r r' : Res C V) :
    EqRes r r' = ((r.2 ⊆ r'.2 ∧ r'.2 ⊆ r.2) ∧ ∀ x, x ∈ r.2 → r.1 x = r'.1 x) := rfl

@[simp, grind =]
lemma eqRes_iff {C V : Type*} {r r' : Res C V} :
    EqRes r r' ↔ (r.2 ⊆ r'.2 ∧ r'.2 ⊆ r.2) ∧ ∀ x, x ∈ r.2 → r.1 x = r'.1 x := Iff.rfl

/-- Equality of two substitutions restricted to a common list of variables `xs`. -/
def EqSubOn {C V : Type*} (σ σ' : Sub C V) (xs : List V) : Prop :=
  EqRes (σ, xs) (σ', xs)

/-- Definitional unfolding of `EqSubOn`. -/
lemma eqSubOn_def {C V : Type*} (σ σ' : Sub C V) (xs : List V) :
    EqSubOn σ σ' xs = EqRes (σ, xs) (σ', xs) := rfl

@[simp, grind =]
lemma eqSubOn_iff {C V : Type*} {σ σ' : Sub C V} {xs : List V} :
    EqSubOn σ σ' xs ↔ ∀ x, x ∈ xs → σ x = σ' x := by
  simp [eqSubOn_def, List.Subset.refl]

/-- Composition `σ ⊙ σ'` of multiple substitutions, applying `σ'` first and then `σ`. -/
def compSub {C V : Type*} [VarSupply V] (σ σ' : Sub C V) : Sub C V :=
  fun x ↦ sub (σ' x) σ

/-- Definitional unfolding of `compSub`. -/
lemma compSub_def {C V : Type*} [VarSupply V] (σ σ' : Sub C V) :
    compSub σ σ' = fun x ↦ sub (σ' x) σ := rfl

@[simp, grind =]
lemma compSub_apply {C V : Type*} [VarSupply V] (σ σ' : Sub C V) (x : V) :
    compSub σ σ' x = sub (σ' x) σ := rfl

private lemma chiRes_eq_of_eqSubOn {C V : Type*} [VarSupply V] {σ σ' : Sub C V} {xs : List V}
    (h : EqSubOn σ σ' xs) : chiRes (σ, xs) = chiRes (σ', xs) := by
  apply chiRes_congr
  intro w
  simp only [freeInRes_iff]
  exact exists_congr fun y ↦ and_congr_right fun hy ↦ by rw [eqSubOn_iff.mp h y hy]

private lemma eqSubOn_updSub_binder {C V : Type*} [DecidableEq V] {σ σ' : Sub C V}
    {xs : List V} {x : V} {N : Term C V} (hdel : EqSubOn σ σ' (delVar xs x)) :
    EqSubOn (updSub σ x N) (updSub σ' x N) xs := by
  rw [eqSubOn_iff]
  intro w hw
  by_cases hxw : x = w
  · subst hxw
    simp
  · simp only [updSub_of_ne hxw]
    exact eqSubOn_iff.mp hdel w (delIn.mpr ⟨Ne.symm hxw, hw⟩)

/-- Substitutions agreeing on all free variables of `M` produce identical results on `M`. -/
theorem subEqRes {C V : Type*} [VarSupply V] {M : Term C V} {σ σ' : Sub C V}
    (h : EqSubOn σ σ' (fv M)) : sub M σ = sub M σ' := by
  induction M generalizing σ σ' with
  | const _ => rfl
  | var x =>
    exact eqSubOn_iff.mp h x (by simp)
  | app M N ihM ihN =>
    have hM : EqSubOn σ σ' (fv M) :=
      eqSubOn_iff.mpr fun x hx ↦ eqSubOn_iff.mp h x (appIn.mpr (Or.inl hx))
    have hN : EqSubOn σ σ' (fv N) :=
      eqSubOn_iff.mpr fun x hx ↦ eqSubOn_iff.mp h x (appIn.mpr (Or.inr hx))
    simp [ihM hM, ihN hN]
  | lam x A M ihA ihM =>
    have hA : EqSubOn σ σ' (fv A) :=
      eqSubOn_iff.mpr fun w hw ↦ eqSubOn_iff.mp h w (appIn.mpr (Or.inl hw))
    have hdel : EqSubOn σ σ' (delVar (fv M) x) :=
      eqSubOn_iff.mpr fun w hw ↦ eqSubOn_iff.mp h w (appIn.mpr (Or.inr hw))
    have hy : chiRes (σ, delVar (fv M) x) = chiRes (σ', delVar (fv M) x) :=
      chiRes_eq_of_eqSubOn hdel
    simp only [sub_lam, hy, ihA hA, ihM (eqSubOn_updSub_binder hdel)]
  | pi x A B ihA ihB =>
    have hA : EqSubOn σ σ' (fv A) :=
      eqSubOn_iff.mpr fun w hw ↦ eqSubOn_iff.mp h w (appIn.mpr (Or.inl hw))
    have hdel : EqSubOn σ σ' (delVar (fv B) x) :=
      eqSubOn_iff.mpr fun w hw ↦ eqSubOn_iff.mp h w (appIn.mpr (Or.inr hw))
    have hy : chiRes (σ, delVar (fv B) x) = chiRes (σ', delVar (fv B) x) :=
      chiRes_eq_of_eqSubOn hdel
    simp only [sub_pi, hy, ihA hA, ihB (eqSubOn_updSub_binder hdel)]

/-- Updating a substitution at a variable `x` fresh for `M` does not affect `sub M`. -/
theorem updFresh {C V : Type*} [VarSupply V] {x : V} {M N : Term C V} {σ : Sub C V}
    (h : FreshFor x M) : sub M (updSub σ x N) = sub M σ := by
  apply subEqRes
  rw [eqSubOn_iff]
  intro w hw
  have hxw : x ≠ w := by
    rintro rfl
    exact h hw
  exact updSub_of_ne hxw

private lemma chiRes_subComp_binder {C V : Type*} [VarSupply V] (x : V) (B : Term C V)
    (σ σ' : Sub C V) :
    chiRes (σ', delVar (fv (sub B (updSub σ x (.var (chiRes (σ, delVar (fv B) x))))))
      (chiRes (σ, delVar (fv B) x))) =
      chiRes (compSub σ' σ, delVar (fv B) x) := by
  set y := chiRes (σ, delVar (fv B) x)
  apply chiRes_congr
  intro u
  simp only [freeInRes_iff, noCapture, compSub_apply]
  constructor
  · rintro ⟨v, hvdel, hu⟩
    obtain ⟨hvne, hvB⟩ := delIn.mp hvdel
    have hres : FreeInRes v (σ, delVar (fv B) x) :=
      freeInRes_updSub_var_binder_iff.mp ⟨hvne, noCapture.mp hvB⟩
    obtain ⟨w, hwdel, hvw⟩ := hres
    exact ⟨w, hwdel, v, hvw, hu⟩
  · rintro ⟨w, hwdel, v, hvw, hu⟩
    have hres : FreeInRes v (σ, delVar (fv B) x) := ⟨w, hwdel, hvw⟩
    obtain ⟨hvne, hvB⟩ := freeInRes_updSub_var_binder_iff.mpr hres
    exact ⟨v, delIn.mpr ⟨hvne, noCapture.mpr hvB⟩, hu⟩

private lemma eqSubOn_subComp_binder {C V : Type*} [VarSupply V] (x z : V) (B : Term C V)
    (σ σ' : Sub C V) :
    EqSubOn (compSub (updSub σ' (chiRes (σ, delVar (fv B) x)) (.var z))
      (updSub σ x (.var (chiRes (σ, delVar (fv B) x)))))
      (updSub (compSub σ' σ) x (.var z)) (fv B) := by
  set y := chiRes (σ, delVar (fv B) x)
  rw [eqSubOn_iff]
  intro w hw
  by_cases hxw : x = w
  · subst hxw
    simp
  · simp only [compSub_apply, updSub_of_ne hxw]
    have hwdel : w ∈ delVar (fv B) x := delIn.mpr ⟨Ne.symm hxw, hw⟩
    have hy : FreshFor y (σ w) := (freshForRes_iff.mp (Xfresh σ (delVar (fv B) x))) w hwdel
    exact updFresh hy

private lemma subComp_aux {C V : Type*} [VarSupply V] {M : Term C V} {σ σ' : Sub C V} :
    sub (sub M σ) σ' = sub M (compSub σ' σ) := by
  induction M generalizing σ σ' with
  | const _ => rfl
  | var _ => rfl
  | app M N ihM ihN =>
    simp [ihM, ihN]
  | lam x A M ihA ihM =>
    have hz := chiRes_subComp_binder x M σ σ'
    simp only [sub_lam, hz, ihA, ihM]
    congr 1
    exact subEqRes (eqSubOn_subComp_binder x _ M σ σ')
  | pi x A B ihA ihB =>
    have hz := chiRes_subComp_binder x B σ σ'
    simp only [sub_pi, hz, ihA, ihB]
    congr 1
    exact subEqRes (eqSubOn_subComp_binder x _ B σ σ')

/-- Renaming `x` to a variable `z ∉ delVar (fv M) x` followed by updating at `z` agrees with
updating directly at `x`. -/
theorem composRenUpd {C V : Type*} [VarSupply V] {x z : V} {M N : Term C V} {σ : Sub C V}
    (hz : z ∉ delVar (fv M) x) :
    sub M (updSub σ x N) = sub (unarySub M x (.var z)) (updSub σ z N) := by
  rw [unarySub_def, subComp_aux]
  apply subEqRes
  rw [eqSubOn_iff]
  intro w hw
  by_cases hxw : x = w
  · subst hxw
    simp
  · have hzw : z ≠ w := by
      rintro rfl
      exact hz (delIn.mpr ⟨Ne.symm hxw, hw⟩)
    simp [updSub_of_ne hxw, updSub_of_ne hzw]

/-- Distributivity of substitution over an updated substitution at `x`. -/
theorem subDistribUpd {C V : Type*} [VarSupply V] {M N : Term C V} {σ : Sub C V} {x : V} :
    sub M (updSub σ x (sub N σ)) = sub (unarySub M x N) σ := by
  rw [unarySub_def, subComp_aux]
  congr 1
  funext w
  by_cases hxw : x = w
  · subst hxw
    simp
  · simp [updSub_of_ne hxw]

/-- Composition law for Stoughton's multiple substitution: `(M ∙ σ) ∙ σ' = M ∙ (σ' ⊙ σ)`. -/
theorem subComp {C V : Type*} [VarSupply V] {M : Term C V} {σ σ' : Sub C V} :
    sub (sub M σ) σ' = sub M (compSub σ' σ) :=
  subComp_aux

/-! ### Downstream substitution API -/

/-- Right-identity law for `idSub` under substitution composition. -/
lemma compSub_idSub_right {C V : Type*} [VarSupply V] (σ : Sub C V) :
    compSub σ idSub = σ := by
  funext x
  rfl

@[simp, grind =]
lemma compSub_idSub_idSub {C V : Type*} [VarSupply V] :
    compSub (idSub (C := C) (V := V)) idSub = idSub :=
  compSub_idSub_right idSub

@[simp, grind =]
lemma sub_idSub_sub_idSub {C V : Type*} [VarSupply V] (M : Term C V) :
    sub (sub M idSub) idSub = sub M idSub := by
  rw [subComp, compSub_idSub_idSub]

@[simp, grind =]
lemma sub_unarySub_var_idSub {C V : Type*} [VarSupply V] (M : Term C V) (x y : V) :
    sub (unarySub M x (.var y)) idSub = unarySub M x (.var y) := by
  rw [unarySub_def, subComp]
  congr 1
  funext w
  by_cases h : x = w <;> simp [updSub_apply, h]

/-- Unary substitution at a variable `x` fresh for `M` reduces to `sub M idSub`. -/
lemma unarySub_fresh {C V : Type*} [VarSupply V] {x : V} {M N : Term C V}
    (h : FreshFor x M) : unarySub M x N = sub M idSub :=
  updFresh h

/-- Renaming `x` to `z ∉ delVar (fv M) x` and then substituting `N` for `z` equals substituting
`N` directly for `x`. -/
lemma unarySub_unarySub_var {C V : Type*} [VarSupply V] {x z : V} {M N : Term C V}
    (hz : z ∉ delVar (fv M) x) :
    unarySub (unarySub M x (.var z)) z N = unarySub M x N :=
  (composRenUpd hz).symm

/-- Applying `idSub` preserves the exact set of free variables of any term. -/
lemma mem_fv_sub_idSub_iff {C V : Type*} [VarSupply V] {w : V} {M : Term C V} :
    w ∈ fv (sub M idSub) ↔ w ∈ fv M := by
  rw [noCapture]
  simp

/-- Characterization of free variables in a unary substitution `unarySub M x N`. -/
lemma mem_fv_unarySub_iff {C V : Type*} [VarSupply V] {w x : V} {M N : Term C V} :
    w ∈ fv (unarySub M x N) ↔ (x ∈ fv M ∧ w ∈ fv N) ∨ (w ≠ x ∧ w ∈ fv M) := by
  rw [unarySub_def, noCapture, freeInRes_iff]
  constructor
  · rintro ⟨y, hyM, hw⟩
    by_cases hxy : x = y
    · subst hxy
      simp only [updSub_self] at hw
      exact Or.inl ⟨hyM, hw⟩
    · simp only [updSub_of_ne hxy, idSub_apply, fv_var, List.mem_singleton] at hw
      subst hw
      exact Or.inr ⟨Ne.symm hxy, hyM⟩
  · rintro (⟨hxM, hwN⟩ | ⟨hwx, hwM⟩)
    · exact ⟨x, hxM, by simpa using hwN⟩
    · exact ⟨w, hwM, by simp [updSub_of_ne (Ne.symm hwx)]⟩

end Papers.arxiv_2510_12300

end
