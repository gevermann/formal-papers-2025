module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mayank Manjrekar, "On Automating Proofs of
   Multiplier Adder Trees using the RTL Books", arXiv:2507.19010,
   https://arxiv.org/abs/2507.19010v1, DOI: https://doi.org/10.4204/EPTCS.423.5. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_19010.RtlPrimitives

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Ring

/-!
# Bitwise AST, Substitution Stack, and Bit-Vector Expansion

This module formalizes under standard Lean axioms the RTL expression abstract syntax tree,
lambda-substitution stack, bitwise expansion BNF data structures, integer interpretations,
bit-extraction recognizer `getNthBit`, and width expansion `expandToBvfsl` from Section 2 of
Mayank Manjrekar, *On Automating Proofs of Multiplier Adder Trees using the RTL Books*
(`arXiv:2507.19010v1`, EPTCS 423, 2025, pp. 51–55).

## Main declarations

* `Papers.arxiv_2507_19010.RtlExpr`: abstract syntax tree of integer RTL expressions (`var`,
  `const`, `add`, `logxor`, `logior`, `logand`, `ash`, `bits`, `setbits`, `bitn`, `letApp`), with
  decidable equality (`BEq`, `LawfulBEq`, `DecidableEq`) and evaluation `RtlExpr.eval`.
* `Papers.arxiv_2507_19010.Subst`, `Papers.arxiv_2507_19010.SubstStack`,
  `Papers.arxiv_2507_19010.lookupSubst`, `Papers.arxiv_2507_19010.applySubstEnv`,
  `Papers.arxiv_2507_19010.evalStack`, and `Papers.arxiv_2507_19010.diveLam`: nested
  let-application traversal and semantic equivalence `diveLam_eval`.
* `Papers.arxiv_2507_19010.Bv`, `Papers.arxiv_2507_19010.Bvf`,
  `Papers.arxiv_2507_19010.Bvfs`, and `Papers.arxiv_2507_19010.Bvfsl`: BNF representation of
  bitwise expansions, together with integer interpretations `Bv.interp`, `Bvf.interp`,
  `Bvfs.interp`, and `Bvfsl.interp`.
* `Papers.arxiv_2507_19010.getNthBit` and `Papers.arxiv_2507_19010.getNthBit_sound`:
  recursive single-bit recognizer for constants, variables, `bits`, `setbits`, `ash`, `bitn`,
  3-input XOR (`Bvf.fas`), and 3-input majority (`Bvf.fac`), proved sound against `bitn`.
* `Papers.arxiv_2507_19010.expandAtWidth`, `Papers.arxiv_2507_19010.expandToBvfsl`,
  `Papers.arxiv_2507_19010.expandAtWidth_sound`, and
  `Papers.arxiv_2507_19010.expandToBvfsl_sound`: bitwise expansion of sums and bit-sliced
  top-level terms, proved sound modulo `2 ^ w` and identically for top-level slices.

## Source correspondence

* Section 2, nested lambda applications and substitution context: `RtlExpr`, `Subst`,
  `SubstStack`, `lookupSubst`, `applySubstEnv`, `evalStack`, `diveLam`, `diveLam_eval`.
* Section 2, `bvfsl` / `bvfs` / `bvf` / `bv` BNF and `interp`: `Bv`, `Bvf`, `Bvfs`, `Bvfsl`,
  `Bv.interp`, `Bvf.interp`, `Bvfs.interp`, `Bvfsl.interp`.
* Section 2, `get-nth-bit` and bitwise expansion: `getNthBit`, `getNthBit_sound`,
  `expandAtWidth`, `expandAtWidth_sound`, `expandToBvfsl`, `expandToBvfsl_sound`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_19010

/-! ### RTL expression AST and decidable equality -/

/-- Abstract syntax tree for integer-valued RTL expressions appearing in `ctv-cp` terms. -/
inductive RtlExpr : Type where
  | var (name : String)
  | const (val : ℤ)
  | add (lhs rhs : RtlExpr)
  | logxor (lhs rhs : RtlExpr)
  | logior (lhs rhs : RtlExpr)
  | logand (lhs rhs : RtlExpr)
  | ash (arg : RtlExpr) (shift : ℤ)
  | bits (arg : RtlExpr) (hi lo : ℕ)
  | setbits (dst : RtlExpr) (w hi lo : ℕ) (src : RtlExpr)
  | bitn (arg : RtlExpr) (pos : ℕ)
  | letApp (bindings : List (String × RtlExpr)) (body : RtlExpr)
  deriving Inhabited

mutual
  /-- Structural boolean equality on `RtlExpr`. -/
  def beqRtlExpr : RtlExpr → RtlExpr → Bool
    | .var x, .var y => x == y
    | .const m, .const n => m == n
    | .add a₁ b₁, .add a₂ b₂ => beqRtlExpr a₁ a₂ && beqRtlExpr b₁ b₂
    | .logxor a₁ b₁, .logxor a₂ b₂ => beqRtlExpr a₁ a₂ && beqRtlExpr b₁ b₂
    | .logior a₁ b₁, .logior a₂ b₂ => beqRtlExpr a₁ a₂ && beqRtlExpr b₁ b₂
    | .logand a₁ b₁, .logand a₂ b₂ => beqRtlExpr a₁ a₂ && beqRtlExpr b₁ b₂
    | .ash a₁ s₁, .ash a₂ s₂ => beqRtlExpr a₁ a₂ && s₁ == s₂
    | .bits a₁ h₁ l₁, .bits a₂ h₂ l₂ => beqRtlExpr a₁ a₂ && h₁ == h₂ && l₁ == l₂
    | .setbits d₁ w₁ h₁ l₁ s₁, .setbits d₂ w₂ h₂ l₂ s₂ =>
      beqRtlExpr d₁ d₂ && w₁ == w₂ && h₁ == h₂ && l₁ == l₂ && beqRtlExpr s₁ s₂
    | .bitn a₁ p₁, .bitn a₂ p₂ => beqRtlExpr a₁ a₂ && p₁ == p₂
    | .letApp bs₁ e₁, .letApp bs₂ e₂ => beqSubst bs₁ bs₂ && beqRtlExpr e₁ e₂
    | _, _ => false

  /-- Structural boolean equality on binding lists `List (String × RtlExpr)`. -/
  def beqSubst : List (String × RtlExpr) → List (String × RtlExpr) → Bool
    | [], [] => true
    | (k₁, v₁) :: t₁, (k₂, v₂) :: t₂ =>
      k₁ == k₂ && beqRtlExpr v₁ v₂ && beqSubst t₁ t₂
    | _, _ => false
end

mutual
  /-- Reflexivity of `beqRtlExpr`. -/
  theorem beqRtlExpr_self : ∀ e : RtlExpr, beqRtlExpr e e = true
    | .var x => beq_self_eq_true x
    | .const n => beq_self_eq_true n
    | .add a b => by simp [beqRtlExpr, beqRtlExpr_self a, beqRtlExpr_self b]
    | .logxor a b => by simp [beqRtlExpr, beqRtlExpr_self a, beqRtlExpr_self b]
    | .logior a b => by simp [beqRtlExpr, beqRtlExpr_self a, beqRtlExpr_self b]
    | .logand a b => by simp [beqRtlExpr, beqRtlExpr_self a, beqRtlExpr_self b]
    | .ash a s => by simp [beqRtlExpr, beqRtlExpr_self a]
    | .bits a h l => by simp [beqRtlExpr, beqRtlExpr_self a]
    | .setbits d w h l s => by simp [beqRtlExpr, beqRtlExpr_self d, beqRtlExpr_self s]
    | .bitn a p => by simp [beqRtlExpr, beqRtlExpr_self a]
    | .letApp bs e => by simp [beqRtlExpr, beqSubst_self bs, beqRtlExpr_self e]

  /-- Reflexivity of `beqSubst`. -/
  theorem beqSubst_self : ∀ σ : List (String × RtlExpr), beqSubst σ σ = true
    | [] => rfl
    | (k, v) :: t => by simp [beqSubst, beqRtlExpr_self v, beqSubst_self t]
end

mutual
  /-- Soundness of `beqRtlExpr` equality. -/
  theorem eq_of_beqRtlExpr : ∀ {a b : RtlExpr}, beqRtlExpr a b = true → a = b
    | .var x, b => by
      cases b with
      | var y =>
        intro h
        simp only [beqRtlExpr, beq_iff_eq] at h
        exact congrArg RtlExpr.var h
      | _ =>
        intro h
        simp [beqRtlExpr] at h
    | .const m, b => by
      cases b with
      | const n =>
        intro h
        simp only [beqRtlExpr, beq_iff_eq] at h
        exact congrArg RtlExpr.const h
      | _ =>
        intro h
        simp [beqRtlExpr] at h
    | .add a₁ b₁, b => by
      cases b with
      | add a₂ b₂ =>
        intro h
        simp only [beqRtlExpr, Bool.and_eq_true] at h
        rw [eq_of_beqRtlExpr h.1, eq_of_beqRtlExpr h.2]
      | _ =>
        intro h
        simp [beqRtlExpr] at h
    | .logxor a₁ b₁, b => by
      cases b with
      | logxor a₂ b₂ =>
        intro h
        simp only [beqRtlExpr, Bool.and_eq_true] at h
        rw [eq_of_beqRtlExpr h.1, eq_of_beqRtlExpr h.2]
      | _ =>
        intro h
        simp [beqRtlExpr] at h
    | .logior a₁ b₁, b => by
      cases b with
      | logior a₂ b₂ =>
        intro h
        simp only [beqRtlExpr, Bool.and_eq_true] at h
        rw [eq_of_beqRtlExpr h.1, eq_of_beqRtlExpr h.2]
      | _ =>
        intro h
        simp [beqRtlExpr] at h
    | .logand a₁ b₁, b => by
      cases b with
      | logand a₂ b₂ =>
        intro h
        simp only [beqRtlExpr, Bool.and_eq_true] at h
        rw [eq_of_beqRtlExpr h.1, eq_of_beqRtlExpr h.2]
      | _ =>
        intro h
        simp [beqRtlExpr] at h
    | .ash a₁ s₁, b => by
      cases b with
      | ash a₂ s₂ =>
        intro h
        simp only [beqRtlExpr, Bool.and_eq_true, beq_iff_eq] at h
        rw [eq_of_beqRtlExpr h.1, h.2]
      | _ =>
        intro h
        simp [beqRtlExpr] at h
    | .bits a₁ h₁ l₁, b => by
      cases b with
      | bits a₂ h₂ l₂ =>
        intro h
        simp only [beqRtlExpr, Bool.and_eq_true, beq_iff_eq] at h
        rw [eq_of_beqRtlExpr h.1.1, h.1.2, h.2]
      | _ =>
        intro h
        simp [beqRtlExpr] at h
    | .setbits d₁ w₁ h₁ l₁ s₁, b => by
      cases b with
      | setbits d₂ w₂ h₂ l₂ s₂ =>
        intro h
        simp only [beqRtlExpr, Bool.and_eq_true, beq_iff_eq] at h
        rw [eq_of_beqRtlExpr h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, eq_of_beqRtlExpr h.2]
      | _ =>
        intro h
        simp [beqRtlExpr] at h
    | .bitn a₁ p₁, b => by
      cases b with
      | bitn a₂ p₂ =>
        intro h
        simp only [beqRtlExpr, Bool.and_eq_true, beq_iff_eq] at h
        rw [eq_of_beqRtlExpr h.1, h.2]
      | _ =>
        intro h
        simp [beqRtlExpr] at h
    | .letApp bs₁ e₁, b => by
      cases b with
      | letApp bs₂ e₂ =>
        intro h
        simp only [beqRtlExpr, Bool.and_eq_true] at h
        rw [eq_of_beqSubst h.1, eq_of_beqRtlExpr h.2]
      | _ =>
        intro h
        simp [beqRtlExpr] at h

  /-- Soundness of `beqSubst` equality. -/
  theorem eq_of_beqSubst :
      ∀ {σ₁ σ₂ : List (String × RtlExpr)}, beqSubst σ₁ σ₂ = true → σ₁ = σ₂
    | [], σ₂ => by
      cases σ₂ with
      | nil => intro _; rfl
      | cons _ _ => intro h; simp [beqSubst] at h
    | (k₁, v₁) :: t₁, σ₂ => by
      cases σ₂ with
      | nil => intro h; simp [beqSubst] at h
      | cons p₂ t₂ =>
        rcases p₂ with ⟨k₂, v₂⟩
        intro h
        simp only [beqSubst, Bool.and_eq_true, beq_iff_eq] at h
        rw [h.1.1, eq_of_beqRtlExpr h.1.2, eq_of_beqSubst h.2]
end

/-- Boolean structural equality on `RtlExpr`. -/
instance : BEq RtlExpr where
  beq := beqRtlExpr

/-- Lawfulness of structural equality on `RtlExpr`. -/
instance : LawfulBEq RtlExpr where
  eq_of_beq := @eq_of_beqRtlExpr
  rfl := beqRtlExpr_self _

/-- Decidable equality on `RtlExpr` via `beqRtlExpr`. -/
instance : DecidableEq RtlExpr := fun a b ↦
  match h : beqRtlExpr a b with
  | true => isTrue (eq_of_beqRtlExpr h)
  | false => isFalse fun hab ↦ by
    subst hab
    have hself := beqRtlExpr_self a
    rw [hself] at h
    cases h

/-! ### Substitutions, substitution stack, evaluation, and `diveLam` -/

/-- A substitution mapping variable names to RTL expressions. -/
abbrev Subst := List (String × RtlExpr)

/-- A stack of substitutions built while diving into nested `letApp` expressions, with the
innermost substitution at the head. -/
abbrev SubstStack := List Subst

/-- Look up the first binding for `x` in substitution `σ`. -/
def lookupSubst : Subst → String → Option RtlExpr
  | [], _ => none
  | (k, v) :: rest, x => if k == x then some v else lookupSubst rest x

/-- Definitional unfolding of `lookupSubst` on the empty substitution. -/
@[simp, grind =]
theorem lookupSubst_nil (x : String) : lookupSubst [] x = none :=
  rfl

/-- Definitional unfolding of `lookupSubst` on a cons entry. -/
@[simp, grind =]
theorem lookupSubst_cons (k : String) (v : RtlExpr) (rest : Subst) (x : String) :
    lookupSubst ((k, v) :: rest) x = if k == x then some v else lookupSubst rest x :=
  rfl

private theorem lookupSubst_sizeOf {σ : Subst} {x : String} {e : RtlExpr}
    (h : lookupSubst σ x = some e) : sizeOf e < sizeOf σ := by
  induction σ with
  | nil => simp at h
  | cons p rest ih =>
    rcases p with ⟨k, v⟩
    rw [lookupSubst_cons] at h
    split_ifs at h with hk
    · cases h
      simp only [List.cons.sizeOf_spec, Prod.mk.sizeOf_spec]
      omega
    · have hrest := ih h
      simp only [List.cons.sizeOf_spec]
      omega

/-- Evaluate an `RtlExpr` in a variable assignment `env : String → ℤ`. -/
def RtlExpr.eval (env : String → ℤ) : RtlExpr → ℤ
  | .var x => env x
  | .const n => n
  | .add a b => a.eval env + b.eval env
  | .logxor a b => Int.xor (a.eval env) (b.eval env)
  | .logior a b => Int.lor (a.eval env) (b.eval env)
  | .logand a b => Int.land (a.eval env) (b.eval env)
  | .ash a s => a.eval env <<< s
  | .bits a hi lo => Papers.arxiv_2507_19010.bits (a.eval env) hi lo
  | .setbits dst w hi lo src =>
    Papers.arxiv_2507_19010.setbits (dst.eval env) w hi lo (src.eval env)
  | .bitn a p => Papers.arxiv_2507_19010.bitn (a.eval env) p
  | .letApp σ body =>
    body.eval fun x ↦
      match _h : lookupSubst σ x with
      | some e => e.eval env
      | none => env x
termination_by e => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals
    first
    | omega
    | (have := lookupSubst_sizeOf ‹_›; omega)

/-- Update environment `env` by evaluating any binding found in substitution `σ`. -/
def applySubstEnv (σ : Subst) (env : String → ℤ) (x : String) : ℤ :=
  match lookupSubst σ x with
  | some e => e.eval env
  | none => env x

/-- Definitional unfolding of `applySubstEnv`. -/
theorem applySubstEnv_def (σ : Subst) (env : String → ℤ) (x : String) :
    applySubstEnv σ env x =
      match lookupSubst σ x with
      | some e => e.eval env
      | none => env x :=
  rfl

@[simp, grind =]
theorem applySubstEnv_nil (env : String → ℤ) : applySubstEnv [] env = env := by
  ext x
  rfl

/-- Evaluation of `applySubstEnv` on a variable bound in `σ`. -/
theorem applySubstEnv_eq_of_lookup_some {σ : Subst} {env : String → ℤ} {x : String} {e : RtlExpr}
    (h : lookupSubst σ x = some e) :
    applySubstEnv σ env x = e.eval env := by
  rw [applySubstEnv_def, h]

/-- Evaluation of `applySubstEnv` on a variable not bound in `σ`. -/
theorem applySubstEnv_eq_of_lookup_none {σ : Subst} {env : String → ℤ} {x : String}
    (h : lookupSubst σ x = none) :
    applySubstEnv σ env x = env x := by
  rw [applySubstEnv_def, h]

@[simp, grind =]
theorem eval_var (env : String → ℤ) (x : String) : (RtlExpr.var x).eval env = env x := by
  rw [RtlExpr.eval]

@[simp, grind =]
theorem eval_const (env : String → ℤ) (n : ℤ) : (RtlExpr.const n).eval env = n := by
  rw [RtlExpr.eval]

@[simp, grind =]
theorem eval_add (env : String → ℤ) (a b : RtlExpr) :
    (RtlExpr.add a b).eval env = a.eval env + b.eval env := by
  rw [RtlExpr.eval]

@[simp, grind =]
theorem eval_logxor (env : String → ℤ) (a b : RtlExpr) :
    (RtlExpr.logxor a b).eval env = Int.xor (a.eval env) (b.eval env) := by
  rw [RtlExpr.eval]

@[simp, grind =]
theorem eval_logior (env : String → ℤ) (a b : RtlExpr) :
    (RtlExpr.logior a b).eval env = Int.lor (a.eval env) (b.eval env) := by
  rw [RtlExpr.eval]

@[simp, grind =]
theorem eval_logand (env : String → ℤ) (a b : RtlExpr) :
    (RtlExpr.logand a b).eval env = Int.land (a.eval env) (b.eval env) := by
  rw [RtlExpr.eval]

@[simp, grind =]
theorem eval_ash (env : String → ℤ) (a : RtlExpr) (s : ℤ) :
    (RtlExpr.ash a s).eval env = a.eval env <<< s := by
  rw [RtlExpr.eval]

@[simp, grind =]
theorem eval_bits (env : String → ℤ) (a : RtlExpr) (hi lo : ℕ) :
    (RtlExpr.bits a hi lo).eval env = bits (a.eval env) hi lo := by
  rw [RtlExpr.eval]

@[simp, grind =]
theorem eval_setbits (env : String → ℤ) (dst : RtlExpr) (w hi lo : ℕ) (src : RtlExpr) :
    (RtlExpr.setbits dst w hi lo src).eval env = setbits (dst.eval env) w hi lo (src.eval env) := by
  rw [RtlExpr.eval]

@[simp, grind =]
theorem eval_bitn (env : String → ℤ) (a : RtlExpr) (p : ℕ) :
    (RtlExpr.bitn a p).eval env = bitn (a.eval env) p := by
  rw [RtlExpr.eval]

@[simp, grind =]
theorem eval_letApp (env : String → ℤ) (σ : Subst) (body : RtlExpr) :
    (RtlExpr.letApp σ body).eval env = body.eval (applySubstEnv σ env) := by
  rw [RtlExpr.eval]
  congr 1
  ext x
  rw [applySubstEnv_def]
  cases h : lookupSubst σ x <;> rfl

/-- Evaluate a substitution stack onto base environment `env`, applying the innermost head
substitution last over the outer environment. -/
def evalStack (env : String → ℤ) : SubstStack → String → ℤ
  | [] => env
  | σ :: rest => applySubstEnv σ (evalStack env rest)

@[simp, grind =]
theorem evalStack_nil (env : String → ℤ) : evalStack env [] = env :=
  rfl

@[simp, grind =]
theorem evalStack_cons (env : String → ℤ) (σ : Subst) (rest : SubstStack) :
    evalStack env (σ :: rest) = applySubstEnv σ (evalStack env rest) :=
  rfl

/-- Accumulator helper for `diveLam`. -/
def diveLamAux (acc : SubstStack) : RtlExpr → SubstStack × RtlExpr
  | .letApp σ body => diveLamAux (σ :: acc) body
  | e => (acc, e)

/-- Dive into nested `letApp` binders, returning the substitution stack (with innermost binder on
top) together with the innermost non-`letApp` core expression. -/
def diveLam (e : RtlExpr) : SubstStack × RtlExpr :=
  diveLamAux [] e

/-- Definitional unfolding of `diveLam`. -/
theorem diveLam_def (e : RtlExpr) : diveLam e = diveLamAux [] e :=
  rfl

private theorem diveLamAux_eval (env : String → ℤ) :
    ∀ (acc : SubstStack) (e : RtlExpr),
      (diveLamAux acc e).2.eval (evalStack env (diveLamAux acc e).1) =
        e.eval (evalStack env acc)
  | acc, .letApp σ body => by
    simp only [diveLamAux]
    rw [diveLamAux_eval env (σ :: acc) body, evalStack_cons, eval_letApp]
  | _, .var _ | _, .const _ | _, .add _ _ | _, .logxor _ _ | _, .logior _ _
  | _, .logand _ _ | _, .ash _ _ | _, .bits _ _ _ | _, .setbits _ _ _ _ _
  | _, .bitn _ _ => rfl

/-- Semantic soundness of `diveLam`: evaluating the core expression under the stacked substitutions
equals evaluating the original nested `letApp` expression under `env`. -/
theorem diveLam_eval (env : String → ℤ) (e : RtlExpr) :
    (diveLam e).2.eval (evalStack env (diveLam e).1) = e.eval env := by
  rw [diveLam_def, diveLamAux_eval, evalStack_nil]

/-! ### BNF bit-vector expansion structures and interpretations -/

/-- Atomic bit value in a bitwise expansion (`bv` in the paper). -/
inductive Bv : Type where
  | bit (term : RtlExpr) (pos : ℕ)
  | v0
  | v1
  deriving DecidableEq, Inhabited

/-- Bit-vector formula tree (`bvf` in the paper), recording 3:2 compressor sum (`fas`) and carry
(`fac`) nodes over atomic bits. -/
inductive Bvf : Type where
  | bv (b : Bv)
  | fas (a b c : Bvf)
  | fac (a b c : Bvf)
  deriving DecidableEq, Inhabited

/-- Weighted bit-vector formula (`bvfs` in the paper), representing `bvf <<< weight`. -/
@[ext]
structure Bvfs : Type where
  /-- Underlying bit-vector formula tree. -/
  bvf : Bvf
  /-- Non-negative bit position weight (`ash bvf weight`). -/
  weight : ℕ
  deriving DecidableEq, Inhabited

/-- List of weighted bit-vector formulas (`bvfsl` in the paper), interpreted as their sum. -/
abbrev Bvfsl := List Bvfs

/-- Interpret an atomic bit `Bv` in environment `env`. -/
def Bv.interp (env : String → ℤ) : Bv → ℤ
  | .bit term pos => bitn (term.eval env) pos
  | .v0 => 0
  | .v1 => 1

@[simp, grind =]
theorem bv_interp_bit (env : String → ℤ) (term : RtlExpr) (pos : ℕ) :
    (Bv.bit term pos).interp env = bitn (term.eval env) pos :=
  rfl

@[simp, grind =]
theorem bv_interp_v0 (env : String → ℤ) : Bv.v0.interp env = 0 :=
  rfl

@[simp, grind =]
theorem bv_interp_v1 (env : String → ℤ) : Bv.v1.interp env = 1 :=
  rfl

/-- Interpret a bit-vector formula `Bvf` in environment `env`. -/
def Bvf.interp (env : String → ℤ) : Bvf → ℤ
  | .bv b => b.interp env
  | .fas a b c => compressorSum (a.interp env) (b.interp env) (c.interp env)
  | .fac a b c => compressorCarry (a.interp env) (b.interp env) (c.interp env)

@[simp, grind =]
theorem bvf_interp_bv (env : String → ℤ) (b : Bv) :
    (Bvf.bv b).interp env = b.interp env :=
  rfl

@[simp, grind =]
theorem bvf_interp_fas (env : String → ℤ) (a b c : Bvf) :
    (Bvf.fas a b c).interp env = compressorSum (a.interp env) (b.interp env) (c.interp env) :=
  rfl

@[simp, grind =]
theorem bvf_interp_fac (env : String → ℤ) (a b c : Bvf) :
    (Bvf.fac a b c).interp env = compressorCarry (a.interp env) (b.interp env) (c.interp env) :=
  rfl

/-- Interpret a weighted bit-vector formula `Bvfs` as `x.bvf.interp env <<< x.weight`. -/
def Bvfs.interp (env : String → ℤ) (x : Bvfs) : ℤ :=
  x.bvf.interp env <<< x.weight

/-- Definitional unfolding of `Bvfs.interp`. -/
theorem bvfs_interp_def (env : String → ℤ) (x : Bvfs) :
    x.interp env = x.bvf.interp env <<< x.weight :=
  rfl

/-- Interpret a list of weighted bit-vector formulas `Bvfsl` as their integer sum. -/
def Bvfsl.interp (env : String → ℤ) : Bvfsl → ℤ
  | [] => 0
  | x :: xs => x.interp env + Bvfsl.interp env xs

/-- Every `Bvf` evaluates to `0` or `1`. -/
theorem bvf_interp_zero_or_one (env : String → ℤ) (x : Bvf) :
    x.interp env = 0 ∨ x.interp env = 1 := by
  induction x with
  | bv b =>
    cases b with
    | bit term pos => exact bitn_zero_or_one (term.eval env) pos
    | v0 => exact Or.inl rfl
    | v1 => exact Or.inr rfl
  | fas a b c iha ihb ihc =>
    rcases iha with ha | ha <;> rcases ihb with hb | hb <;> rcases ihc with hc | hc <;>
      simp only [bvf_interp_fas, ha, hb, hc, compressorSum_def] <;> decide
  | fac a b c iha ihb ihc =>
    rcases iha with ha | ha <;> rcases ihb with hb | hb <;> rcases ihc with hc | hc <;>
      simp only [bvf_interp_fac, ha, hb, hc, compressorCarry_def] <;> decide

/-- Every `Bvf` evaluates to a non-negative integer. -/
theorem bvf_interp_nonneg (env : String → ℤ) (x : Bvf) : 0 ≤ x.interp env := by
  rcases bvf_interp_zero_or_one env x with h | h <;> omega

/-- Every `Bvf` evaluates to at most `1`. -/
theorem bvf_interp_le_one (env : String → ℤ) (x : Bvf) : x.interp env ≤ 1 := by
  rcases bvf_interp_zero_or_one env x with h | h <;> omega

/-- Weighted interpretation equals multiplication by `2 ^ x.weight`. -/
theorem bvfs_interp_eq_mul_pow (env : String → ℤ) (x : Bvfs) :
    x.interp env = x.bvf.interp env * (2 ^ x.weight : ℤ) :=
  shiftLeft_nat_eq_mul_pow (x.bvf.interp env) x.weight

@[simp, grind =]
theorem bvfsl_interp_nil (env : String → ℤ) : Bvfsl.interp env [] = 0 :=
  rfl

@[simp, grind =]
theorem bvfsl_interp_cons (env : String → ℤ) (x : Bvfs) (xs : Bvfsl) :
    Bvfsl.interp env (x :: xs) = x.interp env + Bvfsl.interp env xs :=
  rfl

@[simp, grind =]
theorem bvfsl_interp_append (env : String → ℤ) (xs ys : Bvfsl) :
    Bvfsl.interp env (xs ++ ys) = Bvfsl.interp env xs + Bvfsl.interp env ys := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, add_assoc]

/-! ### Bit-level recognizer `getNthBit` and soundness -/

/-- Extract a `Bvf` representation of bit `n` of RTL expression `t`, recognizing constants,
variables, `bits`, `setbits`, `ash`, `bitn`, 3-input XOR (`.fas`), and 3-input majority
(`.fac`). Returns `none` on unrecognized forms or malformed bounds. -/
def getNthBit : RtlExpr → ℕ → Option Bvf
  | .const val, n =>
    if val.testBit n then some (.bv .v1) else some (.bv .v0)
  | .var name, n =>
    some (.bv (.bit (.var name) n))
  | .bits arg hi lo, n =>
    if lo ≤ hi then
      if n ≤ hi - lo then getNthBit arg (lo + n) else some (.bv .v0)
    else
      none
  | .setbits dst w hi lo src, n =>
    if hi < w ∧ lo ≤ hi then
      if w ≤ n then
        some (.bv .v0)
      else if lo ≤ n ∧ n ≤ hi then
        getNthBit src (n - lo)
      else
        getNthBit dst n
    else
      none
  | .ash arg s, n =>
    if 0 ≤ s then
      if s.toNat ≤ n then getNthBit arg (n - s.toNat) else some (.bv .v0)
    else
      getNthBit arg ((-s).toNat + n)
  | .bitn arg pos, n =>
    if n = 0 then getNthBit arg pos else some (.bv .v0)
  | .logxor a (.logxor b c), n =>
    match getNthBit a n, getNthBit b n, getNthBit c n with
    | some a', some b', some c' => some (.fas a' b' c')
    | _, _, _ => none
  | .logxor (.logxor a b) c, n =>
    match getNthBit a n, getNthBit b n, getNthBit c n with
    | some a', some b', some c' => some (.fas a' b' c')
    | _, _, _ => none
  | .logior (.logand a b) (.logior (.logand a' c) (.logand b' c')), n =>
    if a == a' && b == b' && c == c' then
      match getNthBit a n, getNthBit b n, getNthBit c n with
      | some ra, some rb, some rc => some (.fac ra rb rc)
      | _, _, _ => none
    else
      none
  | .logior (.logior (.logand a b) (.logand a' c)) (.logand b' c'), n =>
    if a == a' && b == b' && c == c' then
      match getNthBit a n, getNthBit b n, getNthBit c n with
      | some ra, some rb, some rc => some (.fac ra rb rc)
      | _, _, _ => none
    else
      none
  | _, _ => none

private lemma bitn_bitn_succ (x : ℤ) (pos m : ℕ) : bitn (bitn x pos) (m + 1) = 0 := by
  have h1 : (1 : ℕ).testBit (m + 1) = false :=
    Nat.testBit_eq_false_of_lt (Nat.one_lt_two_pow (Nat.succ_ne_zero m))
  rcases bitn_zero_or_one x pos with h | h <;> rw [h]
  · exact bitn_zero (m + 1)
  · simp [bitn_def, Int.testBit, h1]

private lemma bitn_xor_right_assoc (x y z : ℤ) (n : ℕ) :
    compressorSum (bitn x n) (bitn y n) (bitn z n) =
      bitn (Int.xor x (Int.xor y z)) n := by
  simp only [compressorSum_def, bitn_xor]
  rcases bitn_zero_or_one x n with hx | hx <;>
    rcases bitn_zero_or_one y n with hy | hy <;>
    rcases bitn_zero_or_one z n with hz | hz <;>
    rw [hx, hy, hz] <;> decide

private lemma bitn_xor_left_assoc (x y z : ℤ) (n : ℕ) :
    compressorSum (bitn x n) (bitn y n) (bitn z n) =
      bitn (Int.xor (Int.xor x y) z) n := by
  simp only [compressorSum_def, bitn_xor]

private lemma bitn_maj_right_assoc (x y z : ℤ) (n : ℕ) :
    compressorCarry (bitn x n) (bitn y n) (bitn z n) =
      bitn (Int.lor (Int.land x y) (Int.lor (Int.land x z) (Int.land y z))) n := by
  simp only [compressorCarry_def, bitn_lor, bitn_land]
  rcases bitn_zero_or_one x n with hx | hx <;>
    rcases bitn_zero_or_one y n with hy | hy <;>
    rcases bitn_zero_or_one z n with hz | hz <;>
    rw [hx, hy, hz] <;> decide

private lemma bitn_maj_left_assoc (x y z : ℤ) (n : ℕ) :
    compressorCarry (bitn x n) (bitn y n) (bitn z n) =
      bitn (Int.lor (Int.lor (Int.land x y) (Int.land x z)) (Int.land y z)) n := by
  simp only [compressorCarry_def, bitn_lor, bitn_land]

private lemma getNthBit_logxor_of_not_logxor (lhs rhs : RtlExpr) (n : ℕ)
    (hrhs : ∀ b c, rhs ≠ .logxor b c) :
    getNthBit (.logxor lhs rhs) n =
      match lhs with
      | .logxor a b =>
        match getNthBit a n, getNthBit b n, getNthBit rhs n with
        | some a', some b', some c' => some (.fas a' b' c')
        | _, _, _ => none
      | _ => none := by
  cases rhs with
  | logxor b c => exact (hrhs b c rfl).elim
  | _ => cases lhs <;> rfl

private lemma getNthBit_logior_other (lhs rhs : RtlExpr) (n : ℕ)
    (h1 : ¬ ∃ a b a' c b' c',
      lhs = .logand a b ∧ rhs = .logior (.logand a' c) (.logand b' c'))
    (h2 : ¬ ∃ a b a' c b' c',
      lhs = .logior (.logand a b) (.logand a' c) ∧ rhs = .logand b' c') :
    getNthBit (.logior lhs rhs) n = none := by
  cases lhs with
  | logand a b =>
    cases rhs with
    | logior rhs₁ rhs₂ =>
      cases rhs₁ with
      | logand a' c =>
        cases rhs₂ with
        | logand b' c' => exact (h1 ⟨a, b, a', c, b', c', rfl, rfl⟩).elim
        | _ => rfl
      | _ => rfl
    | _ => rfl
  | logior lhs₁ lhs₂ =>
    cases lhs₁ with
    | logand a b =>
      cases lhs₂ with
      | logand a' c =>
        cases rhs with
        | logand b' c' => exact (h2 ⟨a, b, a', c, b', c', rfl, rfl⟩).elim
        | _ => rfl
      | _ => rfl
    | _ => rfl
  | _ => rfl

private lemma getNthBit_sound_aux :
    ∀ (t : RtlExpr) (n : ℕ) (b : Bvf),
      getNthBit t n = some b → ∀ env : String → ℤ, b.interp env = bitn (t.eval env) n
  | .const val, n, b, h, env => by
    simp only [getNthBit] at h
    split_ifs at h with hbit
    · cases h
      simp [bitn_def, hbit]
    · cases h
      simp [bitn_def, hbit]
  | .var name, n, b, h, env => by
    simp only [getNthBit] at h
    cases h
    simp [eval_var]
  | .add _ _, _, _, h, _ => by
    simp [getNthBit] at h
  | .logand _ _, _, _, h, _ => by
    simp [getNthBit] at h
  | .letApp _ _, _, _, h, _ => by
    simp [getNthBit] at h
  | .bits arg hi lo, n, b, h, env => by
    simp only [getNthBit] at h
    split_ifs at h with hle hbound
    · have ih := getNthBit_sound_aux arg (lo + n) b h env
      rw [ih, eval_bits, bitn_bits]
      have hcond : lo ≤ hi ∧ n ≤ hi - lo := ⟨hle, hbound⟩
      rw [ite_eq_left_iff.mpr fun hc ↦ (hc hcond).elim]
    · cases h
      rw [bvf_interp_bv, bv_interp_v0, eval_bits, bitn_bits]
      have hcond : ¬ (lo ≤ hi ∧ n ≤ hi - lo) := fun hc ↦ hbound hc.2
      rw [ite_eq_right_iff.mpr fun hc ↦ (hcond hc).elim]
  | .setbits dst w hi lo src, n, b, h, env => by
    simp only [getNthBit] at h
    split_ifs at h with hvalid hw hmid
    · cases h
      rw [bvf_interp_bv, bv_interp_v0, eval_setbits, bitn_setbits _ hvalid.2 hvalid.1]
      have hlt : ¬ n < w := by omega
      rw [ite_eq_right_iff.mpr fun hc ↦ (hlt hc).elim]
    · have ih := getNthBit_sound_aux src (n - lo) b h env
      rw [ih, eval_setbits, bitn_setbits _ hvalid.2 hvalid.1]
      have hlt : n < w := by omega
      rw [ite_eq_left_iff.mpr fun hc ↦ (hc hlt).elim,
        ite_eq_left_iff.mpr fun hc ↦ (hc hmid).elim]
    · have ih := getNthBit_sound_aux dst n b h env
      rw [ih, eval_setbits, bitn_setbits _ hvalid.2 hvalid.1]
      have hlt : n < w := by omega
      rw [ite_eq_left_iff.mpr fun hc ↦ (hc hlt).elim,
        ite_eq_right_iff.mpr fun hc ↦ (hmid hc).elim]
  | .ash arg s, n, b, h, env => by
    simp only [getNthBit] at h
    split_ifs at h with hs hsn
    · have ih := getNthBit_sound_aux arg (n - s.toNat) b h env
      rw [ih, eval_ash, bitn_shiftLeft_int]
      rw [ite_eq_left_iff.mpr fun hc ↦ (hc hs).elim,
        ite_eq_left_iff.mpr fun hc ↦ (hc hsn).elim]
    · cases h
      rw [bvf_interp_bv, bv_interp_v0, eval_ash, bitn_shiftLeft_int]
      rw [ite_eq_left_iff.mpr fun hc ↦ (hc hs).elim,
        ite_eq_right_iff.mpr fun hc ↦ (hsn hc).elim]
    · have ih := getNthBit_sound_aux arg ((-s).toNat + n) b h env
      rw [ih, eval_ash, bitn_shiftLeft_int]
      rw [ite_eq_right_iff.mpr fun hc ↦ (hs hc).elim]
  | .bitn arg pos, n, b, h, env => by
    simp only [getNthBit] at h
    split_ifs at h with hn
    · subst hn
      have ih := getNthBit_sound_aux arg pos b h env
      rw [ih, eval_bitn, bitn_bitn_zero]
    · cases h
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      rw [bvf_interp_bv, bv_interp_v0, eval_bitn, bitn_bitn_succ]
  | .logxor lhs rhs, n, r, h, env => by
    by_cases hrhs : ∃ b c, rhs = .logxor b c
    · rcases hrhs with ⟨b, c, rfl⟩
      simp only [getNthBit] at h
      cases ha : getNthBit lhs n with
      | none => simp [ha] at h
      | some ra =>
        cases hb : getNthBit b n with
        | none => simp [ha, hb] at h
        | some rb =>
          cases hc : getNthBit c n with
          | none => simp [ha, hb, hc] at h
          | some rc =>
            simp only [ha, hb, hc, Option.some.injEq] at h
            subst h
            have iha := getNthBit_sound_aux lhs n ra ha env
            have ihb := getNthBit_sound_aux b n rb hb env
            have ihc := getNthBit_sound_aux c n rc hc env
            rw [bvf_interp_fas, iha, ihb, ihc, eval_logxor, eval_logxor, bitn_xor_right_assoc]
    · rw [getNthBit_logxor_of_not_logxor lhs rhs n (fun b c hc ↦ hrhs ⟨b, c, hc⟩)] at h
      by_cases hlhs : ∃ a b, lhs = .logxor a b
      · rcases hlhs with ⟨a, b, rfl⟩
        dsimp only at h
        cases ha : getNthBit a n with
        | none => simp [ha] at h
        | some ra =>
          cases hb : getNthBit b n with
          | none => simp [ha, hb] at h
          | some rb =>
            cases hc : getNthBit rhs n with
            | none => simp [ha, hb, hc] at h
            | some rc =>
              simp only [ha, hb, hc, Option.some.injEq] at h
              subst h
              have iha := getNthBit_sound_aux a n ra ha env
              have ihb := getNthBit_sound_aux b n rb hb env
              have ihc := getNthBit_sound_aux rhs n rc hc env
              rw [bvf_interp_fas, iha, ihb, ihc, eval_logxor, eval_logxor, bitn_xor_left_assoc]
      · cases lhs with
        | logxor a b => exact (hlhs ⟨a, b, rfl⟩).elim
        | _ => simp at h
  | .logior lhs rhs, n, r, h, env => by
    by_cases h1 :
        ∃ a b a' c b' c', lhs = .logand a b ∧ rhs = .logior (.logand a' c) (.logand b' c')
    · rcases h1 with ⟨a, b, a', c, b', c', rfl, rfl⟩
      simp only [getNthBit] at h
      split_ifs at h with heq
      simp only [Bool.and_eq_true, beq_iff_eq] at heq
      rcases heq with ⟨⟨haeq, hbeq⟩, hceq⟩
      subst haeq hbeq hceq
      cases ha : getNthBit a n with
      | none => simp [ha] at h
      | some ra =>
        cases hb : getNthBit b n with
        | none => simp [ha, hb] at h
        | some rb =>
          cases hc : getNthBit c n with
          | none => simp [ha, hb, hc] at h
          | some rc =>
            simp only [ha, hb, hc, Option.some.injEq] at h
            subst h
            have iha := getNthBit_sound_aux a n ra ha env
            have ihb := getNthBit_sound_aux b n rb hb env
            have ihc := getNthBit_sound_aux c n rc hc env
            rw [bvf_interp_fac, iha, ihb, ihc, eval_logior, eval_logior, eval_logand,
              eval_logand, eval_logand, bitn_maj_right_assoc]
    · by_cases h2 :
          ∃ a b a' c b' c', lhs = .logior (.logand a b) (.logand a' c) ∧ rhs = .logand b' c'
      · rcases h2 with ⟨a, b, a', c, b', c', rfl, rfl⟩
        simp only [getNthBit] at h
        split_ifs at h with heq
        simp only [Bool.and_eq_true, beq_iff_eq] at heq
        rcases heq with ⟨⟨haeq, hbeq⟩, hceq⟩
        subst haeq hbeq hceq
        cases ha : getNthBit a n with
        | none => simp [ha] at h
        | some ra =>
          cases hb : getNthBit b n with
          | none => simp [ha, hb] at h
          | some rb =>
            cases hc : getNthBit c n with
            | none => simp [ha, hb, hc] at h
            | some rc =>
              simp only [ha, hb, hc, Option.some.injEq] at h
              subst h
              have iha := getNthBit_sound_aux a n ra ha env
              have ihb := getNthBit_sound_aux b n rb hb env
              have ihc := getNthBit_sound_aux c n rc hc env
              rw [bvf_interp_fac, iha, ihb, ihc, eval_logior, eval_logior, eval_logand,
                eval_logand, eval_logand, bitn_maj_left_assoc]
      · rw [getNthBit_logior_other lhs rhs n h1 h2] at h
        cases h

/-- Soundness of `getNthBit`: whenever `getNthBit t n = some b`, the integer interpretation of
`b` in any environment `env` equals `bitn (t.eval env) n`. -/
theorem getNthBit_sound {t : RtlExpr} {n : ℕ} {b : Bvf} (h : getNthBit t n = some b) :
    ∀ env : String → ℤ, b.interp env = bitn (t.eval env) n :=
  getNthBit_sound_aux t n b h

/-! ### Bit-width expansion `expandAtWidth` and `expandToBvfsl` -/

/-- Expand a single non-`add` RTL expression `t` across bit indices `start, ..., start + len - 1`
using `getNthBit`. -/
def expandTermBitsAux (t : RtlExpr) (start : ℕ) : ℕ → Option Bvfsl
  | 0 => some []
  | len + 1 =>
    match getNthBit t start, expandTermBitsAux t (start + 1) len with
    | some b, some rest => some (⟨b, start⟩ :: rest)
    | _, _ => none

private theorem expandTermBitsAux_interp {t : RtlExpr} {start len : ℕ} {xs : Bvfsl}
    (h : expandTermBitsAux t start len = some xs) (env : String → ℤ) :
    xs.interp env =
      ∑ i ∈ Finset.range len, bitn (t.eval env) (start + i) * (2 ^ (start + i) : ℤ) := by
  induction len generalizing start xs with
  | zero =>
    simp only [expandTermBitsAux, Option.some.injEq] at h
    subst h
    simp
  | succ len ih =>
    simp only [expandTermBitsAux] at h
    cases hb : getNthBit t start with
    | none => simp [hb] at h
    | some b =>
      cases hrest : expandTermBitsAux t (start + 1) len with
      | none => simp [hb, hrest] at h
      | some rest =>
        simp only [hb, hrest, Option.some.injEq] at h
        subst h
        have hhead : Bvfs.interp env ⟨b, start⟩ = bitn (t.eval env) start * (2 ^ start : ℤ) := by
          rw [bvfs_interp_eq_mul_pow, getNthBit_sound hb env]
        have htail := ih hrest
        rw [bvfsl_interp_cons, hhead, htail, Finset.sum_range_succ']
        have hsum :
            (∑ i ∈ Finset.range len,
              bitn (t.eval env) (start + (i + 1)) * (2 ^ (start + (i + 1)) : ℤ)) =
              ∑ i ∈ Finset.range len,
                bitn (t.eval env) (start + 1 + i) * (2 ^ (start + 1 + i) : ℤ) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hidx : start + (i + 1) = start + 1 + i := by omega
          rw [hidx]
        rw [hsum]
        simp only [Nat.add_zero]
        rw [add_comm]

/-- Expand an RTL expression `t` into a `Bvfsl` at bit-width `w`, splitting top-level `.add`
trees recursively and expanding each summand across bit positions `0 .. w - 1`. -/
def expandAtWidth (w : ℕ) : RtlExpr → Option Bvfsl
  | .add a b =>
    match expandAtWidth w a, expandAtWidth w b with
    | some xsa, some xsb => some (xsa ++ xsb)
    | _, _ => none
  | t => expandTermBitsAux t 0 w

private theorem expandAtWidth_sound_aux (w : ℕ) :
    ∀ (t : RtlExpr) {xs : Bvfsl},
      expandAtWidth w t = some xs →
      ∀ env : String → ℤ, (xs.interp env) % (2 ^ w : ℤ) = (t.eval env) % (2 ^ w : ℤ)
  | .add a b, xs, h, env => by
    simp only [expandAtWidth] at h
    cases ha : expandAtWidth w a with
    | none => simp [ha] at h
    | some xsa =>
      cases hb : expandAtWidth w b with
      | none => simp [ha, hb] at h
      | some xsb =>
        simp only [ha, hb, Option.some.injEq] at h
        subst h
        have iha := expandAtWidth_sound_aux w a ha env
        have ihb := expandAtWidth_sound_aux w b hb env
        rw [bvfsl_interp_append, Int.add_emod, iha, ihb, ← Int.add_emod, eval_add]
  | .var _, _, h, env | .const _, _, h, env | .logxor _ _, _, h, env | .logior _ _, _, h, env
  | .logand _ _, _, h, env | .ash _ _, _, h, env | .bits _ _ _, _, h, env
  | .setbits _ _ _ _ _, _, h, env | .bitn _ _, _, h, env | .letApp _ _, _, h, env => by
    simp only [expandAtWidth] at h
    have hinterp := expandTermBitsAux_interp h env
    simp only [Nat.zero_add] at hinterp
    rw [hinterp, sum_range_bitn_mul_two_pow, Int.emod_emod]

/-- Soundness of `expandAtWidth`: the integer interpretation of the expanded `Bvfsl` agrees with
`t.eval env` modulo `2 ^ w` in every environment `env`. -/
theorem expandAtWidth_sound {w : ℕ} {t : RtlExpr} {xs : Bvfsl}
    (h : expandAtWidth w t = some xs) :
    ∀ env : String → ℤ, (xs.interp env) % (2 ^ w : ℤ) = (t.eval env) % (2 ^ w : ℤ) :=
  expandAtWidth_sound_aux w t h

/-- Top-level expansion of a bit-sliced expression `bits arg hi 0` or
`setbits (.const 0) w hi 0 arg` (`0 < w ∧ hi + 1 = w`) into `(w, xs)`. -/
def expandToBvfsl : RtlExpr → Option (ℕ × Bvfsl)
  | .bits arg hi 0 =>
    let w := hi + 1
    match expandAtWidth w arg with
    | some xs => some (w, xs)
    | none => none
  | .setbits (.const 0) w hi 0 arg =>
    if 0 < w ∧ hi + 1 = w then
      match expandAtWidth w arg with
      | some xs => some (w, xs)
      | none => none
    else
      none
  | _ => none

private lemma expandToBvfsl_setbits_ne (dst : RtlExpr) (w' hi lo : ℕ) (src : RtlExpr)
    (hbad : dst ≠ .const 0 ∨ lo ≠ 0) :
    expandToBvfsl (.setbits dst w' hi lo src) = none := by
  cases dst with
  | const c =>
    cases lo with
    | zero =>
      have hc : c ≠ 0 := fun h ↦ by subst h; simp at hbad
      cases c with
      | ofNat m =>
        cases m with
        | zero => exact (hc rfl).elim
        | succ _ => rfl
      | negSucc _ => rfl
    | succ _ =>
      cases c with
      | ofNat m => cases m <;> rfl
      | negSucc _ => rfl
  | _ => rfl

/-- Soundness of `expandToBvfsl`: whenever `expandToBvfsl t = some (w, xs)`, the inferred width
`w` is positive and `(xs.interp env) % (2 ^ w : ℤ) = t.eval env` in every environment `env`. -/
theorem expandToBvfsl_sound {t : RtlExpr} {w : ℕ} {xs : Bvfsl}
    (h : expandToBvfsl t = some (w, xs)) :
    0 < w ∧ ∀ env : String → ℤ, (xs.interp env) % (2 ^ w : ℤ) = t.eval env := by
  cases t with
  | bits arg hi lo =>
    cases lo with
    | zero =>
      simp only [expandToBvfsl] at h
      cases hexp : expandAtWidth (hi + 1) arg with
      | none => simp [hexp] at h
      | some ys =>
        simp only [hexp, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        refine ⟨Nat.succ_pos hi, fun env ↦ ?_⟩
        have hsound := expandAtWidth_sound hexp env
        rw [hsound, eval_bits, ← bits_eq_emod (arg.eval env) (Nat.succ_pos hi)]
        rfl
    | succ _ => simp [expandToBvfsl] at h
  | setbits dst w' hi lo src =>
    by_cases hgood : dst = .const 0 ∧ lo = 0
    · rcases hgood with ⟨rfl, rfl⟩
      simp only [expandToBvfsl] at h
      split_ifs at h with hvalid
      cases hexp : expandAtWidth w' src with
      | none => simp [hexp] at h
      | some ys =>
        simp only [hexp, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        refine ⟨hvalid.1, fun env ↦ ?_⟩
        have hsound := expandAtWidth_sound hexp env
        have hhi : hi = w' - 1 := by omega
        rw [hsound, eval_setbits, eval_const, hhi, setbits_zero_eq_bits _ hvalid.1,
          bits_eq_emod _ hvalid.1]
    · have hbad : dst ≠ .const 0 ∨ lo ≠ 0 := not_and_or.mp hgood
      rw [expandToBvfsl_setbits_ne dst w' hi lo src hbad] at h
      cases h
  | _ => simp [expandToBvfsl] at h

end Papers.arxiv_2507_19010
