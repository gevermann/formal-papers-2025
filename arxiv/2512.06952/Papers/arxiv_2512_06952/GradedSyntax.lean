module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mirco A. Mannucci, Corey Thuro,
   "Resource-Bounded Type Theory: Compositional Cost Analysis via Graded Modalities",
   arXiv:2512.06952 (v1), https://arxiv.org/abs/2512.06952. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_06952.ResourceLattice

/-!
# Graded-Arrow Resource-Bounded Calculus: Syntax, Typing, and Big-Step Semantics

Formalization under standard Lean axioms of the graded-arrow resource-bounded calculus over a
`ResourceLattice L`, annotating arrows `GTy.arr c A B` with latent body cost `c : L` to restore
unconditional `⊥` bounds for values, typing substitution, and type preservation.

## Main declarations

- `Papers.arxiv_2512_06952.GTy`, `Papers.arxiv_2512_06952.GTerm`,
  `Papers.arxiv_2512_06952.GIsValue`: graded types (`arr c A B`, `box s A`), de Bruijn terms,
  and decidable value predicate.
- `Papers.arxiv_2512_06952.gshift`, `Papers.arxiv_2512_06952.gsubst`,
  `Papers.arxiv_2512_06952.gsubst0`, `Papers.arxiv_2512_06952.gsubstEnv`: shifting and
  capture-avoiding substitutions.
- `Papers.arxiv_2512_06952.GHasType`, `Papers.arxiv_2512_06952.GHasTypeWithin`,
  `Papers.arxiv_2512_06952.GSubty`, `Papers.arxiv_2512_06952.GEval`,
  `Papers.arxiv_2512_06952.gDeterminism`: graded typing, subtyping, and deterministic big-step
  semantics.
- `Papers.arxiv_2512_06952.gHasType_rebudget`,
  `Papers.arxiv_2512_06952.gBudget_weakening_within`, `Papers.arxiv_2512_06952.gTyping_subst`,
  `Papers.arxiv_2512_06952.gPreservation`, `Papers.arxiv_2512_06952.gPreservation_le`: core
  structural metatheory.

## Source correspondence

Formalizes and repairs Sections 3.2–3.4 of `main.tex`
(`arXiv:2512.06952v1`): `\label{fig:rules}`, and `\label{thm:preservation}`.

## Formalization Notes

See `Papers/arxiv_2512_06952/README.md` (`## Formalization Notes`; explicit arrow grades
`GTy.arr c A B`). -/

@[expose] public section

namespace Papers.arxiv_2512_06952

universe u

/-- Types of the graded-arrow resource-bounded calculus over a resource grade type `L`, where
function types `arr grade dom cod` explicitly track the latent body cost bound `grade`. -/
inductive GTy (L : Type u) : Type u where
  /-- Boolean base type. -/
  | bool : GTy L
  /-- Natural number base type. -/
  | nat : GTy L
  /-- Cartesian product type `A × B`. -/
  | prod (A B : GTy L) : GTy L
  /-- Graded function type `A →[grade] B` with latent body cost bound `grade`. -/
  | arr (grade : L) (dom cod : GTy L) : GTy L
  /-- Graded feasibility modality `□_{grade} A` certifying cost at most `grade`. -/
  | box (grade : L) (A : GTy L) : GTy L
  deriving DecidableEq, Repr

/-- De Bruijn terms of the graded-arrow resource-bounded calculus over grade type `L`. -/
inductive GTerm (L : Type u) : Type u where
  /-- De Bruijn variable index. -/
  | var (idx : ℕ) : GTerm L
  /-- Boolean literal true. -/
  | tt : GTerm L
  /-- Boolean literal false. -/
  | ff : GTerm L
  /-- Natural number literal. -/
  | natLit (n : ℕ) : GTerm L
  /-- Lambda abstraction with domain type annotation `dom`. -/
  | lam (dom : GTy L) (body : GTerm L) : GTerm L
  /-- Function application. -/
  | app (fn arg : GTerm L) : GTerm L
  /-- Pair introduction. -/
  | pair (fstTerm sndTerm : GTerm L) : GTerm L
  /-- First product projection. -/
  | fst (t : GTerm L) : GTerm L
  /-- Second product projection. -/
  | snd (t : GTerm L) : GTerm L
  /-- Boolean conditional branching. -/
  | ite (cond thn els : GTerm L) : GTerm L
  /-- Graded modality introduction `box_grade(body)`. -/
  | box (grade : L) (body : GTerm L) : GTerm L
  /-- Graded modality elimination `unbox(body)`. -/
  | unbox (body : GTerm L) : GTerm L
  deriving DecidableEq, Repr

section Values

/-- Call-by-value predicate characterizing evaluated terms (values) in `GTerm L`. -/
inductive GIsValue {L : Type u} : GTerm L → Prop where
  /-- Boolean true is a value. -/
  | tt : GIsValue .tt
  /-- Boolean false is a value. -/
  | ff : GIsValue .ff
  /-- Any natural number literal is a value. -/
  | natLit (n : ℕ) : GIsValue (.natLit n)
  /-- Any lambda abstraction is a value. -/
  | lam (A : GTy L) (body : GTerm L) : GIsValue (.lam A body)
  /-- A pair of values is a value. -/
  | pair {a b : GTerm L} : GIsValue a → GIsValue b → GIsValue (.pair a b)
  /-- A boxed value is a value. -/
  | box (s : L) {t : GTerm L} : GIsValue t → GIsValue (.box s t)

/-- Variables are never values. -/
@[simp] theorem gIsValue_var_iff {L : Type u} (x : ℕ) :
    GIsValue (.var x : GTerm L) ↔ False := ⟨(fun h => by cases h), False.elim⟩
/-- Boolean true satisfies `GIsValue`. -/
@[simp] theorem gIsValue_tt_iff {L : Type u} : GIsValue (.tt : GTerm L) ↔ True :=
  ⟨fun _ => trivial, fun _ => .tt⟩
/-- Boolean false satisfies `GIsValue`. -/
@[simp] theorem gIsValue_ff_iff {L : Type u} : GIsValue (.ff : GTerm L) ↔ True :=
  ⟨fun _ => trivial, fun _ => .ff⟩
/-- Natural number literals satisfy `GIsValue`. -/
@[simp] theorem gIsValue_natLit_iff {L : Type u} (n : ℕ) :
    GIsValue (.natLit n : GTerm L) ↔ True := ⟨fun _ => trivial, fun _ => .natLit n⟩
/-- Lambda abstractions satisfy `GIsValue`. -/
@[simp] theorem gIsValue_lam_iff {L : Type u} (A : GTy L) (body : GTerm L) :
    GIsValue (.lam A body) ↔ True := ⟨fun _ => trivial, fun _ => .lam A body⟩
/-- Applications are never values. -/
@[simp] theorem gIsValue_app_iff {L : Type u} (f a : GTerm L) :
    GIsValue (.app f a) ↔ False := ⟨(fun h => by cases h), False.elim⟩
/-- A pair is a value if and only if both components are values. -/
@[simp] theorem gIsValue_pair_iff {L : Type u} (a b : GTerm L) :
    GIsValue (.pair a b) ↔ GIsValue a ∧ GIsValue b :=
  ⟨(fun h => by cases h; exact ⟨‹_›, ‹_›⟩), fun ⟨ha, hb⟩ => .pair ha hb⟩
/-- First projections are never values. -/
@[simp] theorem gIsValue_fst_iff {L : Type u} (t : GTerm L) :
    GIsValue (.fst t) ↔ False := ⟨(fun h => by cases h), False.elim⟩
/-- Second projections are never values. -/
@[simp] theorem gIsValue_snd_iff {L : Type u} (t : GTerm L) :
    GIsValue (.snd t) ↔ False := ⟨(fun h => by cases h), False.elim⟩
/-- Conditionals are never values. -/
@[simp] theorem gIsValue_ite_iff {L : Type u} (c t e : GTerm L) :
    GIsValue (.ite c t e) ↔ False := ⟨(fun h => by cases h), False.elim⟩
/-- A boxed term is a value if and only if its body is a value. -/
@[simp] theorem gIsValue_box_iff {L : Type u} (s : L) (t : GTerm L) :
    GIsValue (.box s t) ↔ GIsValue t :=
  ⟨(fun h => by cases h; exact ‹_›), fun ht => .box s ht⟩
/-- Unboxing expressions are never values. -/
@[simp] theorem gIsValue_unbox_iff {L : Type u} (t : GTerm L) :
    GIsValue (.unbox t) ↔ False := ⟨(fun h => by cases h), False.elim⟩

/-- Decidability of the value predicate `GIsValue` by structural recursion on `GTerm L`. -/
instance decidableGIsValue {L : Type u} (t : GTerm L) : Decidable (GIsValue t) :=
  match t with
  | .var _ => isFalse (by simp)
  | .tt => isTrue .tt
  | .ff => isTrue .ff
  | .natLit n => isTrue (.natLit n)
  | .lam A body => isTrue (.lam A body)
  | .app _ _ => isFalse (by simp)
  | .pair a b =>
    match decidableGIsValue a, decidableGIsValue b with
    | isTrue ha, isTrue hb => isTrue (.pair ha hb)
    | isFalse ha, _ => isFalse (fun h => ha (gIsValue_pair_iff a b |>.mp h).1)
    | _, isFalse hb => isFalse (fun h => hb (gIsValue_pair_iff a b |>.mp h).2)
  | .fst _ => isFalse (by simp)
  | .snd _ => isFalse (by simp)
  | .ite _ _ _ => isFalse (by simp)
  | .box s body =>
    match decidableGIsValue body with
    | isTrue hb => isTrue (.box s hb)
    | isFalse hb => isFalse (fun h => hb (gIsValue_box_iff s body |>.mp h))
  | .unbox _ => isFalse (by simp)

end Values

section DeBruijn

/-- Shift de Bruijn variables with index at least `c` up by `d`. -/
def gshift {L : Type u} (d c : ℕ) : GTerm L → GTerm L
  | .var i => .var (if i < c then i else i + d)
  | .tt => .tt
  | .ff => .ff
  | .natLit n => .natLit n
  | .lam A body => .lam A (gshift d (c + 1) body)
  | .app f a => .app (gshift d c f) (gshift d c a)
  | .pair a b => .pair (gshift d c a) (gshift d c b)
  | .fst t => .fst (gshift d c t)
  | .snd t => .snd (gshift d c t)
  | .ite cond thn els => .ite (gshift d c cond) (gshift d c thn) (gshift d c els)
  | .box s body => .box s (gshift d c body)
  | .unbox body => .unbox (gshift d c body)

/-- Shifting equation on a variable. -/
@[simp] theorem gshift_var {L : Type u} (d c i : ℕ) :
    gshift d c (.var i : GTerm L) = .var (if i < c then i else i + d) := rfl
/-- Shifting equation on `tt`. -/
@[simp] theorem gshift_tt {L : Type u} (d c : ℕ) : gshift d c (.tt : GTerm L) = .tt := rfl
/-- Shifting equation on `ff`. -/
@[simp] theorem gshift_ff {L : Type u} (d c : ℕ) : gshift d c (.ff : GTerm L) = .ff := rfl
/-- Shifting equation on `natLit`. -/
@[simp] theorem gshift_natLit {L : Type u} (d c n : ℕ) :
    gshift d c (.natLit n : GTerm L) = .natLit n := rfl
/-- Shifting equation on `lam`. -/
@[simp] theorem gshift_lam {L : Type u} (d c : ℕ) (A : GTy L) (body : GTerm L) :
    gshift d c (.lam A body) = .lam A (gshift d (c + 1) body) := rfl
/-- Shifting equation on `app`. -/
@[simp] theorem gshift_app {L : Type u} (d c : ℕ) (f a : GTerm L) :
    gshift d c (.app f a) = .app (gshift d c f) (gshift d c a) := rfl
/-- Shifting equation on `pair`. -/
@[simp] theorem gshift_pair {L : Type u} (d c : ℕ) (a b : GTerm L) :
    gshift d c (.pair a b) = .pair (gshift d c a) (gshift d c b) := rfl
/-- Shifting equation on `fst`. -/
@[simp] theorem gshift_fst {L : Type u} (d c : ℕ) (t : GTerm L) :
    gshift d c (.fst t) = .fst (gshift d c t) := rfl
/-- Shifting equation on `snd`. -/
@[simp] theorem gshift_snd {L : Type u} (d c : ℕ) (t : GTerm L) :
    gshift d c (.snd t) = .snd (gshift d c t) := rfl
/-- Shifting equation on `ite`. -/
@[simp] theorem gshift_ite {L : Type u} (d c : ℕ) (cond thn els : GTerm L) :
    gshift d c (.ite cond thn els) =
      .ite (gshift d c cond) (gshift d c thn) (gshift d c els) := rfl
/-- Shifting equation on `box`. -/
@[simp] theorem gshift_box {L : Type u} (d c : ℕ) (s : L) (body : GTerm L) :
    gshift d c (.box s body) = .box s (gshift d c body) := rfl
/-- Shifting equation on `unbox`. -/
@[simp] theorem gshift_unbox {L : Type u} (d c : ℕ) (body : GTerm L) :
    gshift d c (.unbox body) = .unbox (gshift d c body) := rfl

/-- Substitute `s` for de Bruijn variable `k`, decrementing variables strictly above `k`. -/
def gsubst {L : Type u} (k : ℕ) (s : GTerm L) : GTerm L → GTerm L
  | .var i => if i = k then s else if i < k then .var i else .var (i - 1)
  | .tt => .tt
  | .ff => .ff
  | .natLit n => .natLit n
  | .lam A body => .lam A (gsubst (k + 1) (gshift 1 0 s) body)
  | .app f a => .app (gsubst k s f) (gsubst k s a)
  | .pair a b => .pair (gsubst k s a) (gsubst k s b)
  | .fst t => .fst (gsubst k s t)
  | .snd t => .snd (gsubst k s t)
  | .ite cond thn els => .ite (gsubst k s cond) (gsubst k s thn) (gsubst k s els)
  | .box r body => .box r (gsubst k s body)
  | .unbox body => .unbox (gsubst k s body)

/-- Substitution equation on a variable. -/
@[simp] theorem gsubst_var {L : Type u} (k : ℕ) (s : GTerm L) (i : ℕ) :
    gsubst k s (.var i) = if i = k then s else if i < k then .var i else .var (i - 1) := rfl
/-- Substitution equation on `tt`. -/
@[simp] theorem gsubst_tt {L : Type u} (k : ℕ) (s : GTerm L) : gsubst k s .tt = .tt := rfl
/-- Substitution equation on `ff`. -/
@[simp] theorem gsubst_ff {L : Type u} (k : ℕ) (s : GTerm L) : gsubst k s .ff = .ff := rfl
/-- Substitution equation on `natLit`. -/
@[simp] theorem gsubst_natLit {L : Type u} (k : ℕ) (s : GTerm L) (n : ℕ) :
    gsubst k s (.natLit n) = .natLit n := rfl
/-- Substitution equation on `lam`. -/
@[simp] theorem gsubst_lam {L : Type u} (k : ℕ) (s : GTerm L) (A : GTy L) (body : GTerm L) :
    gsubst k s (.lam A body) = .lam A (gsubst (k + 1) (gshift 1 0 s) body) := rfl
/-- Substitution equation on `app`. -/
@[simp] theorem gsubst_app {L : Type u} (k : ℕ) (s f a : GTerm L) :
    gsubst k s (.app f a) = .app (gsubst k s f) (gsubst k s a) := rfl
/-- Substitution equation on `pair`. -/
@[simp] theorem gsubst_pair {L : Type u} (k : ℕ) (s a b : GTerm L) :
    gsubst k s (.pair a b) = .pair (gsubst k s a) (gsubst k s b) := rfl
/-- Substitution equation on `fst`. -/
@[simp] theorem gsubst_fst {L : Type u} (k : ℕ) (s t : GTerm L) :
    gsubst k s (.fst t) = .fst (gsubst k s t) := rfl
/-- Substitution equation on `snd`. -/
@[simp] theorem gsubst_snd {L : Type u} (k : ℕ) (s t : GTerm L) :
    gsubst k s (.snd t) = .snd (gsubst k s t) := rfl
/-- Substitution equation on `ite`. -/
@[simp] theorem gsubst_ite {L : Type u} (k : ℕ) (s cond thn els : GTerm L) :
    gsubst k s (.ite cond thn els) =
      .ite (gsubst k s cond) (gsubst k s thn) (gsubst k s els) := rfl
/-- Substitution equation on `box`. -/
@[simp] theorem gsubst_box {L : Type u} (k : ℕ) (s : GTerm L) (r : L) (body : GTerm L) :
    gsubst k s (.box r body) = .box r (gsubst k s body) := rfl
/-- Substitution equation on `unbox`. -/
@[simp] theorem gsubst_unbox {L : Type u} (k : ℕ) (s body : GTerm L) :
    gsubst k s (.unbox body) = .unbox (gsubst k s body) := rfl

/-- Top-level de Bruijn substitution `t[0 := s]`. -/
def gsubst0 {L : Type u} (s t : GTerm L) : GTerm L := gsubst 0 s t
/-- Unfolding equation for `gsubst0`. -/
@[simp] theorem gsubst0_def {L : Type u} (s t : GTerm L) : gsubst0 s t = gsubst 0 s t := rfl

/-- Lift a simultaneous de Bruijn substitution under one binder. -/
def gLift {L : Type u} (σ : ℕ → GTerm L) : ℕ → GTerm L
  | 0 => .var 0
  | n + 1 => gshift 1 0 (σ n)
/-- Value of `gLift σ` at index `0`. -/
@[simp] theorem gLift_zero {L : Type u} (σ : ℕ → GTerm L) : gLift σ 0 = .var 0 := rfl
/-- Value of `gLift σ` at successor index `n + 1`. -/
@[simp] theorem gLift_succ {L : Type u} (σ : ℕ → GTerm L) (n : ℕ) :
    gLift σ (n + 1) = gshift 1 0 (σ n) := rfl

/-- Prepend a term `v` at index `0` to a simultaneous substitution `σ`. -/
def gcons {L : Type u} (v : GTerm L) (σ : ℕ → GTerm L) : ℕ → GTerm L
  | 0 => v
  | n + 1 => σ n
/-- Value of `gcons v σ` at index `0`. -/
@[simp] theorem gcons_zero {L : Type u} (v : GTerm L) (σ : ℕ → GTerm L) :
    gcons v σ 0 = v := rfl
/-- Value of `gcons v σ` at successor index `n + 1`. -/
@[simp] theorem gcons_succ {L : Type u} (v : GTerm L) (σ : ℕ → GTerm L) (n : ℕ) :
    gcons v σ (n + 1) = σ n := rfl

/-- Simultaneous de Bruijn substitution applying `σ : ℕ → GTerm L` to all free variables. -/
def gsubstEnv {L : Type u} (σ : ℕ → GTerm L) : GTerm L → GTerm L
  | .var i => σ i
  | .tt => .tt
  | .ff => .ff
  | .natLit n => .natLit n
  | .lam A body => .lam A (gsubstEnv (gLift σ) body)
  | .app f a => .app (gsubstEnv σ f) (gsubstEnv σ a)
  | .pair a b => .pair (gsubstEnv σ a) (gsubstEnv σ b)
  | .fst t => .fst (gsubstEnv σ t)
  | .snd t => .snd (gsubstEnv σ t)
  | .ite cond thn els => .ite (gsubstEnv σ cond) (gsubstEnv σ thn) (gsubstEnv σ els)
  | .box s body => .box s (gsubstEnv σ body)
  | .unbox body => .unbox (gsubstEnv σ body)

/-- Simultaneous substitution equation on a variable. -/
@[simp] theorem gsubstEnv_var {L : Type u} (σ : ℕ → GTerm L) (i : ℕ) :
    gsubstEnv σ (.var i) = σ i := rfl
/-- Simultaneous substitution equation on `tt`. -/
@[simp] theorem gsubstEnv_tt {L : Type u} (σ : ℕ → GTerm L) : gsubstEnv σ .tt = .tt := rfl
/-- Simultaneous substitution equation on `ff`. -/
@[simp] theorem gsubstEnv_ff {L : Type u} (σ : ℕ → GTerm L) : gsubstEnv σ .ff = .ff := rfl
/-- Simultaneous substitution equation on `natLit`. -/
@[simp] theorem gsubstEnv_natLit {L : Type u} (σ : ℕ → GTerm L) (n : ℕ) :
    gsubstEnv σ (.natLit n) = .natLit n := rfl
/-- Simultaneous substitution equation on `lam`. -/
@[simp] theorem gsubstEnv_lam {L : Type u} (σ : ℕ → GTerm L) (A : GTy L) (body : GTerm L) :
    gsubstEnv σ (.lam A body) = .lam A (gsubstEnv (gLift σ) body) := rfl
/-- Simultaneous substitution equation on `app`. -/
@[simp] theorem gsubstEnv_app {L : Type u} (σ : ℕ → GTerm L) (f a : GTerm L) :
    gsubstEnv σ (.app f a) = .app (gsubstEnv σ f) (gsubstEnv σ a) := rfl
/-- Simultaneous substitution equation on `pair`. -/
@[simp] theorem gsubstEnv_pair {L : Type u} (σ : ℕ → GTerm L) (a b : GTerm L) :
    gsubstEnv σ (.pair a b) = .pair (gsubstEnv σ a) (gsubstEnv σ b) := rfl
/-- Simultaneous substitution equation on `fst`. -/
@[simp] theorem gsubstEnv_fst {L : Type u} (σ : ℕ → GTerm L) (t : GTerm L) :
    gsubstEnv σ (.fst t) = .fst (gsubstEnv σ t) := rfl
/-- Simultaneous substitution equation on `snd`. -/
@[simp] theorem gsubstEnv_snd {L : Type u} (σ : ℕ → GTerm L) (t : GTerm L) :
    gsubstEnv σ (.snd t) = .snd (gsubstEnv σ t) := rfl
/-- Simultaneous substitution equation on `ite`. -/
@[simp] theorem gsubstEnv_ite {L : Type u} (σ : ℕ → GTerm L) (cond thn els : GTerm L) :
    gsubstEnv σ (.ite cond thn els) =
      .ite (gsubstEnv σ cond) (gsubstEnv σ thn) (gsubstEnv σ els) := rfl
/-- Simultaneous substitution equation on `box`. -/
@[simp] theorem gsubstEnv_box {L : Type u} (σ : ℕ → GTerm L) (s : L) (body : GTerm L) :
    gsubstEnv σ (.box s body) = .box s (gsubstEnv σ body) := rfl
/-- Simultaneous substitution equation on `unbox`. -/
@[simp] theorem gsubstEnv_unbox {L : Type u} (σ : ℕ → GTerm L) (body : GTerm L) :
    gsubstEnv σ (.unbox body) = .unbox (gsubstEnv σ body) := rfl

/-- Pointwise equal substitutions induce identical `gsubstEnv` actions. -/
theorem gsubstEnv_ext {L : Type u} {σ₁ σ₂ : ℕ → GTerm L} (h : ∀ i, σ₁ i = σ₂ i)
    (t : GTerm L) : gsubstEnv σ₁ t = gsubstEnv σ₂ t := by
  induction t generalizing σ₁ σ₂ with
  | var i => exact h i
  | tt | ff | natLit => rfl
  | lam A body ih =>
    simp only [gsubstEnv_lam]; congr 1
    exact ih (fun n => match n with | 0 => rfl | n + 1 => by simp [h n])
  | app _ _ ihf iha => simp only [gsubstEnv_app, ihf h, iha h]
  | pair _ _ iha ihb => simp only [gsubstEnv_pair, iha h, ihb h]
  | fst _ ih => simp only [gsubstEnv_fst, ih h]
  | snd _ ih => simp only [gsubstEnv_snd, ih h]
  | ite _ _ _ ihc iht ihe => simp only [gsubstEnv_ite, ihc h, iht h, ihe h]
  | box _ _ ih => simp only [gsubstEnv_box, ih h]
  | unbox _ ih => simp only [gsubstEnv_unbox, ih h]

/-- Lifting the variable identity substitution gives the variable identity substitution. -/
theorem gLift_var_id {L : Type u} (i : ℕ) : gLift (GTerm.var : ℕ → GTerm L) i = .var i := by
  cases i <;> simp

/-- Simultaneous substitution by `GTerm.var` is the identity. -/
@[simp]
theorem gsubstEnv_var_id {L : Type u} (t : GTerm L) :
    gsubstEnv (GTerm.var : ℕ → GTerm L) t = t := by
  induction t <;> simp only [gsubstEnv_var, gsubstEnv_tt, gsubstEnv_ff, gsubstEnv_natLit,
    gsubstEnv_lam, gsubstEnv_app, gsubstEnv_pair, gsubstEnv_fst, gsubstEnv_snd, gsubstEnv_ite,
    gsubstEnv_box, gsubstEnv_unbox]
  · congr 1; rename_i body ih; rw [gsubstEnv_ext gLift_var_id body]; exact ih
  all_goals simp_all

/-- Shifting by `0` leaves any term unchanged. -/
@[simp]
theorem gshift_zero {L : Type u} (c : ℕ) (t : GTerm L) : gshift 0 c t = t := by
  induction t generalizing c <;> simp only [gshift_var, gshift_tt, gshift_ff, gshift_natLit,
    gshift_lam, gshift_app, gshift_pair, gshift_fst, gshift_snd, gshift_ite, gshift_box,
    gshift_unbox, Nat.add_zero, ite_self]
  all_goals simp_all

/-- Two consecutive shifts at compatible cutoffs `c₁ ≤ c₂ ≤ c₁ + d₁` combine additively. -/
theorem gshift_gshift {L : Type u} (d₁ d₂ c₁ c₂ : ℕ) (h₁ : c₁ ≤ c₂) (h₂ : c₂ ≤ c₁ + d₁)
    (t : GTerm L) : gshift d₂ c₂ (gshift d₁ c₁ t) = gshift (d₁ + d₂) c₁ t := by
  induction t generalizing c₁ c₂ <;> simp only [gshift_var, gshift_tt, gshift_ff, gshift_natLit,
    gshift_lam, gshift_app, gshift_pair, gshift_fst, gshift_snd, gshift_ite, gshift_box,
    gshift_unbox]
  · split_ifs <;> congr 1 <;> omega
  · congr 1; rename_i ih; exact ih (c₁ + 1) (c₂ + 1) (by omega) (by omega)
  all_goals simp_all

/-- Two consecutive shifts at the same cutoff combine additively. -/
theorem gshift_gshift_add {L : Type u} (d₁ d₂ c : ℕ) (t : GTerm L) :
    gshift d₂ c (gshift d₁ c t) = gshift (d₁ + d₂) c t :=
  gshift_gshift d₁ d₂ c c le_rfl (Nat.le_add_right c d₁) t

/-- Commutation of two shifts when `c₁ ≤ c₂`. -/
theorem gshift_gshift_comm {L : Type u} (d₁ d₂ c₁ c₂ : ℕ) (h : c₁ ≤ c₂) (t : GTerm L) :
    gshift d₂ (c₂ + d₁) (gshift d₁ c₁ t) = gshift d₁ c₁ (gshift d₂ c₂ t) := by
  induction t generalizing c₁ c₂ <;> simp only [gshift_var, gshift_tt, gshift_ff, gshift_natLit,
    gshift_lam, gshift_app, gshift_pair, gshift_fst, gshift_snd, gshift_ite, gshift_box,
    gshift_unbox]
  · split_ifs <;> congr 1 <;> omega
  · congr 1; rename_i ih
    simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using ih (c₁ + 1) (c₂ + 1) (by omega)
  all_goals simp_all

/-- Interaction of `gsubstEnv` with an arbitrary `gshift`. -/
theorem gsubstEnv_gshift {L : Type u} (σ : ℕ → GTerm L) (d c : ℕ) (t : GTerm L) :
    gsubstEnv σ (gshift d c t) =
      gsubstEnv (fun i => if i < c then σ i else σ (i + d)) t := by
  induction t generalizing σ c <;> simp only [gshift_var, gshift_tt, gshift_ff, gshift_natLit,
    gshift_lam, gshift_app, gshift_pair, gshift_fst, gshift_snd, gshift_ite, gshift_box,
    gshift_unbox, gsubstEnv_var, gsubstEnv_tt, gsubstEnv_ff, gsubstEnv_natLit, gsubstEnv_lam,
    gsubstEnv_app, gsubstEnv_pair, gsubstEnv_fst, gsubstEnv_snd, gsubstEnv_ite, gsubstEnv_box,
    gsubstEnv_unbox]
  · split_ifs <;> rfl
  · congr 1; rename_i body ih
    rw [ih (gLift σ) (c + 1)]
    apply gsubstEnv_ext
    rintro (_ | j)
    · simp
    · simp only [gLift_succ]
      split_ifs <;> try omega
      · rfl
      · have hj : j + 1 + d = (j + d) + 1 := by omega
        rw [hj, gLift_succ]
  all_goals simp_all

/-- Lift a simultaneous substitution under `k` nested binders. -/
def gLiftN {L : Type u} (k : ℕ) (σ : ℕ → GTerm L) : ℕ → GTerm L :=
  fun i => if i < k then .var i else gshift k 0 (σ (i - k))

/-- `gLiftN 0 σ` equals `σ` pointwise. -/
@[simp]
theorem gLiftN_zero {L : Type u} (σ : ℕ → GTerm L) (i : ℕ) : gLiftN 0 σ i = σ i := by
  simp [gLiftN]

/-- `gLift (gLiftN k σ)` agrees pointwise with `gLiftN (k + 1) σ`. -/
theorem gLift_gLiftN {L : Type u} (k : ℕ) (σ : ℕ → GTerm L) (i : ℕ) :
    gLift (gLiftN k σ) i = gLiftN (k + 1) σ i := by
  cases i with
  | zero => simp [gLiftN]
  | succ j =>
    simp only [gLift_succ, gLiftN]
    split_ifs <;> try omega
    · simp [gshift_var]
    · rw [gshift_gshift_add]
      have hk : k + 1 = 1 + k := Nat.add_comm k 1
      have hj : j + 1 - (1 + k) = j - k := by omega
      rw [hk, hj]

/-- Shifting `gsubstEnv (gLiftN c σ) t` commutes with `gLiftN c`. -/
theorem gshift_gsubstEnv_liftN {L : Type u} (d c : ℕ) (σ : ℕ → GTerm L) (t : GTerm L) :
    gshift d c (gsubstEnv (gLiftN c σ) t) =
      gsubstEnv (gLiftN c (fun i => gshift d 0 (σ i))) t := by
  induction t generalizing c <;> simp only [gsubstEnv_var, gsubstEnv_tt, gsubstEnv_ff,
    gsubstEnv_natLit, gsubstEnv_lam, gsubstEnv_app, gsubstEnv_pair, gsubstEnv_fst, gsubstEnv_snd,
    gsubstEnv_ite, gsubstEnv_box, gsubstEnv_unbox, gshift_tt, gshift_ff, gshift_natLit,
    gshift_lam, gshift_app, gshift_pair, gshift_fst, gshift_snd, gshift_ite, gshift_box,
    gshift_unbox]
  · simp only [gLiftN]
    split_ifs with h1
    · simp only [gshift_var, h1, ↓reduceIte]
    · rw [gshift_gshift c d 0 c (Nat.zero_le c) (by omega),
        gshift_gshift d c 0 0 (Nat.zero_le 0) (by omega), Nat.add_comm c d]
  · congr 1; rename_i body ih
    rw [gsubstEnv_ext (gLift_gLiftN c σ) body, ih (c + 1)]
    exact gsubstEnv_ext (fun i => (gLift_gLiftN c (fun j => gshift d 0 (σ j)) i).symm) body
  all_goals simp_all

/-- Shifting at cutoff `0` distributes into `gsubstEnv`. -/
theorem gshift_gsubstEnv_zero {L : Type u} (d : ℕ) (σ : ℕ → GTerm L) (t : GTerm L) :
    gshift d 0 (gsubstEnv σ t) = gsubstEnv (fun i => gshift d 0 (σ i)) t := by
  have h0 := gshift_gsubstEnv_liftN d 0 σ t
  rw [gsubstEnv_ext (gLiftN_zero σ) t] at h0
  rw [h0]
  exact gsubstEnv_ext (fun i => gLiftN_zero _ i) t

/-- Composition of simultaneous substitutions. -/
theorem gsubstEnv_comp {L : Type u} (σ₁ σ₂ : ℕ → GTerm L) (t : GTerm L) :
    gsubstEnv σ₂ (gsubstEnv σ₁ t) = gsubstEnv (fun i => gsubstEnv σ₂ (σ₁ i)) t := by
  induction t generalizing σ₁ σ₂ <;> simp only [gsubstEnv_var, gsubstEnv_tt, gsubstEnv_ff,
    gsubstEnv_natLit, gsubstEnv_lam, gsubstEnv_app, gsubstEnv_pair, gsubstEnv_fst, gsubstEnv_snd,
    gsubstEnv_ite, gsubstEnv_box, gsubstEnv_unbox]
  · congr 1; rename_i ih
    rw [ih (gLift σ₁) (gLift σ₂)]
    apply gsubstEnv_ext
    rintro (_ | j)
    · simp
    · simp only [gLift_succ, gsubstEnv_gshift, gshift_gsubstEnv_zero]
      exact gsubstEnv_ext (fun _ => rfl) _
  all_goals simp_all

/-- Express single-variable substitution `gsubst k s` as a simultaneous substitution. -/
theorem gsubst_eq_gsubstEnv {L : Type u} (k : ℕ) (s t : GTerm L) :
    gsubst k s t =
      gsubstEnv (fun i => if i = k then s else if i < k then .var i else .var (i - 1)) t := by
  induction t generalizing k s <;> simp only [gsubst_var, gsubst_tt, gsubst_ff, gsubst_natLit,
    gsubst_lam, gsubst_app, gsubst_pair, gsubst_fst, gsubst_snd, gsubst_ite, gsubst_box,
    gsubst_unbox, gsubstEnv_var, gsubstEnv_tt, gsubstEnv_ff, gsubstEnv_natLit, gsubstEnv_lam,
    gsubstEnv_app, gsubstEnv_pair, gsubstEnv_fst, gsubstEnv_snd, gsubstEnv_ite, gsubstEnv_box,
    gsubstEnv_unbox]
  · congr 1; rename_i ih
    rw [ih (k + 1) (gshift 1 0 s)]
    apply gsubstEnv_ext
    rintro (_ | j)
    · simp
    · simp only [gLift_succ]
      split_ifs <;> try omega
      · rfl
      · simp
      · simp only [gshift_var]; split_ifs <;> congr 1 <;> omega
  all_goals simp_all

/-- Express `gsubst0 s` as simultaneous substitution with `gcons s GTerm.var`. -/
theorem gsubst0_eq_gsubstEnv {L : Type u} (s t : GTerm L) :
    gsubst0 s t = gsubstEnv (gcons s GTerm.var) t := by
  rw [gsubst0_def, gsubst_eq_gsubstEnv]
  apply gsubstEnv_ext
  rintro (_ | j) <;> simp

/-- Substituting `s` for index `k` cancels shifting by `1` at cutoff `k`. -/
theorem gsubst_gshift_cancel {L : Type u} (k : ℕ) (s t : GTerm L) :
    gsubst k s (gshift 1 k t) = t := by
  rw [gsubst_eq_gsubstEnv, gsubstEnv_gshift]
  have heq :
      gsubstEnv
        (fun i =>
          if i < k then if i = k then s else if i < k then .var i else .var (i - 1)
          else if i + 1 = k then s else if i + 1 < k then .var (i + 1) else .var (i + 1 - 1))
        t = gsubstEnv GTerm.var t := by
    apply gsubstEnv_ext
    intro i
    by_cases hik : i < k
    · have hne : i ≠ k := Nat.ne_of_lt hik
      simp [hik, hne]
    · have hne : i + 1 ≠ k := by omega
      have hnl : ¬ i + 1 < k := by omega
      simp [hik, hne, hnl]
  rw [heq, gsubstEnv_var_id]

/-- Substituting at `k` after shifting by `d + 1` at `c ≤ k ≤ c + d` yields `gshift d c`. -/
theorem gsubst_gshift_succ {L : Type u} (d c k : ℕ) (hc : c ≤ k) (hk : k ≤ c + d)
    (s t : GTerm L) : gsubst k s (gshift (d + 1) c t) = gshift d c t := by
  induction t generalizing c k s <;> simp only [gshift_var, gshift_tt, gshift_ff, gshift_natLit,
    gshift_lam, gshift_app, gshift_pair, gshift_fst, gshift_snd, gshift_ite, gshift_box,
    gshift_unbox, gsubst_var, gsubst_tt, gsubst_ff, gsubst_natLit, gsubst_lam, gsubst_app,
    gsubst_pair, gsubst_fst, gsubst_snd, gsubst_ite, gsubst_box, gsubst_unbox]
  · split_ifs <;> congr 1 <;> omega
  · congr 1; rename_i ih; exact ih (c + 1) (k + 1) (by omega) (by omega) (gshift 1 0 s)
  all_goals simp_all

/-- Shifting commutes with substitution when `c ≤ k`. -/
theorem gshift_gsubst_le {L : Type u} (d c k : ℕ) (h : c ≤ k) (s t : GTerm L) :
    gshift d c (gsubst k s t) = gsubst (k + d) (gshift d c s) (gshift d c t) := by
  induction t generalizing c k s <;> simp only [gsubst_var, gsubst_tt, gsubst_ff, gsubst_natLit,
    gsubst_lam, gsubst_app, gsubst_pair, gsubst_fst, gsubst_snd, gsubst_ite, gsubst_box,
    gsubst_unbox, gshift_var, gshift_tt, gshift_ff, gshift_natLit, gshift_lam, gshift_app,
    gshift_pair, gshift_fst, gshift_snd, gshift_ite, gshift_box, gshift_unbox]
  · rename_i i
    by_cases heq : i = k
    · subst heq
      have hnot : ¬ i < c := by omega
      simp [hnot]
    · by_cases hlt : i < k
      · simp only [heq, ↓reduceIte, hlt, gshift_var]
        split_ifs <;> try (exfalso; omega)
        all_goals rfl
      · have hi1 : ¬ i < c := by omega
        have hi2 : i + d ≠ k + d := by omega
        have hi3 : ¬ i + d < k + d := by omega
        have hi4 : ¬ i - 1 < c := by omega
        simp only [heq, ↓reduceIte, hlt, gshift_var, hi4, hi1, hi2, hi3]
        congr 1; omega
  · congr 1; rename_i ih
    rw [ih (c + 1) (k + 1) (by omega) (gshift 1 0 s),
      gshift_gshift_comm 1 d 0 c (Nat.zero_le c)]
    congr 1; omega
  all_goals simp_all

/-- Shifting commutes with substitution when `k ≤ c`. -/
theorem gshift_gsubst_gt {L : Type u} (d c k : ℕ) (h : k ≤ c) (s t : GTerm L) :
    gshift d c (gsubst k s t) = gsubst k (gshift d c s) (gshift d (c + 1) t) := by
  induction t generalizing c k s <;> simp only [gsubst_var, gsubst_tt, gsubst_ff, gsubst_natLit,
    gsubst_lam, gsubst_app, gsubst_pair, gsubst_fst, gsubst_snd, gsubst_ite, gsubst_box,
    gsubst_unbox, gshift_var, gshift_tt, gshift_ff, gshift_natLit, gshift_lam, gshift_app,
    gshift_pair, gshift_fst, gshift_snd, gshift_ite, gshift_box, gshift_unbox]
  · rename_i i
    by_cases heq : i = k
    · subst heq; have hkc1 : i < c + 1 := Nat.lt_succ_of_le h; simp [hkc1]
    · by_cases hlt : i < k
      · have hic : i < c := Nat.lt_of_lt_of_le hlt h
        simp [heq, hlt, hic, Nat.lt_succ_of_lt hic]
      · simp only [heq, ↓reduceIte, hlt, gshift_var]
        split_ifs <;> try (exfalso; omega)
        · rfl
        · congr 1; omega
  · congr 1; rename_i ih
    rw [ih (c + 1) (k + 1) (by omega) (gshift 1 0 s),
      gshift_gshift_comm 1 d 0 c (Nat.zero_le c)]
  all_goals simp_all

/-- Substitution commutation lemma for `j ≤ k`. -/
theorem gsubst_gsubst {L : Type u} {j k : ℕ} (h : j ≤ k) (u s t : GTerm L) :
    gsubst k u (gsubst j s t) = gsubst j (gsubst k u s) (gsubst (k + 1) (gshift 1 j u) t) := by
  rw [gsubst_eq_gsubstEnv k u, gsubst_eq_gsubstEnv j s, gsubstEnv_comp,
    gsubst_eq_gsubstEnv j (gsubst k u s), gsubst_eq_gsubstEnv (k + 1) (gshift 1 j u),
    gsubstEnv_comp]
  apply gsubstEnv_ext
  intro i
  by_cases hij : i = j
  · subst hij
    have h1 : i ≠ k + 1 := by omega
    have h2 : i < k + 1 := by omega
    simp only [↓reduceIte, h1, h2, gsubstEnv_var, gsubst_eq_gsubstEnv]
  · by_cases hik1 : i = k + 1
    · subst hik1
      have hi : ¬ (k + 1) < j := by omega
      have hk1 : (k + 1) - 1 = k := by omega
      simp only [hij, ↓reduceIte, hi, gsubstEnv_var, hk1]
      rw [← gsubst_eq_gsubstEnv, gsubst_gshift_cancel]
    · split_ifs <;> simp only [gsubstEnv_var] <;> split_ifs <;> try (exfalso; omega)
      all_goals rfl

/-- Commutation of single-variable substitution with `gsubst0`. -/
theorem gsubst_gsubst0 {L : Type u} (k : ℕ) (u s t : GTerm L) :
    gsubst k u (gsubst0 s t) = gsubst0 (gsubst k u s) (gsubst (k + 1) (gshift 1 0 u) t) := by
  simpa only [gsubst0_def] using gsubst_gsubst (Nat.zero_le k) u s t

/-- Simultaneous substitution prepended with `v` factors through `gLift` and `gsubst0`. -/
theorem gsubst0_gsubstEnv_lift {L : Type u} (v : GTerm L) (σ : ℕ → GTerm L) (t : GTerm L) :
    gsubst0 v (gsubstEnv (gLift σ) t) = gsubstEnv (gcons v σ) t := by
  rw [gsubst0_eq_gsubstEnv, gsubstEnv_comp]
  apply gsubstEnv_ext
  rintro (_ | j)
  · simp
  · simp only [gLift_succ, gcons_succ, ← gsubst0_eq_gsubstEnv, gsubst0_def]
    exact gsubst_gshift_cancel 0 v (σ j)

/-- Simultaneous substitution distributes over `gsubst0`. -/
theorem gsubstEnv_gsubst0 {L : Type u} (σ : ℕ → GTerm L) (s t : GTerm L) :
    gsubstEnv σ (gsubst0 s t) = gsubstEnv (gcons (gsubstEnv σ s) σ) t := by
  rw [gsubst0_eq_gsubstEnv, gsubstEnv_comp]
  apply gsubstEnv_ext
  rintro (_ | j) <;> simp

/-- Prepending `v` before `σ` cancels a top-level shift `gshift 1 0`. -/
theorem gsubstEnv_gcons_gshift1 {L : Type u} (v : GTerm L) (σ : ℕ → GTerm L) (t : GTerm L) :
    gsubstEnv (gcons v σ) (gshift 1 0 t) = gsubstEnv σ t := by
  rw [gsubstEnv_gshift]
  exact gsubstEnv_ext (fun _ => by simp) t

/-- If shifting by `1` at cutoff `c` fixes `t`, then shifting by any `d` at `c` fixes `t`. -/
theorem gshift_eq_self_of_gshift1 {L : Type u} {d c : ℕ} {t : GTerm L}
    (h : gshift 1 c t = t) : gshift d c t = t := by
  induction t generalizing c <;> simp only [gshift_var, gshift_tt, gshift_ff, gshift_natLit,
    gshift_lam, gshift_app, gshift_pair, gshift_fst, gshift_snd, gshift_ite, gshift_box,
    gshift_unbox] at h ⊢
  · split_ifs at h ⊢
    · rfl
    · simp only [GTerm.var.injEq] at h; omega
  · congr 1; rename_i ih; exact ih (GTerm.lam.injEq _ _ _ _ |>.mp h).2
  all_goals simp_all

/-- A closing simultaneous substitution (whose entries are invariant under `gshift 1 0`)
produces terms invariant under `gshift d 0`. -/
theorem gsubstEnv_gshift_of_closed {L : Type u} {σ : ℕ → GTerm L}
    (hclosed : ∀ i, gshift 1 0 (σ i) = σ i) (d : ℕ) (t : GTerm L) :
    gshift d 0 (gsubstEnv σ t) = gsubstEnv σ t := by
  rw [gshift_gsubstEnv_zero]
  exact gsubstEnv_ext (fun i => gshift_eq_self_of_gshift1 (hclosed i)) t

/-- Lifting a closing simultaneous substitution agrees with prepending `.var 0`. -/
theorem gLift_eq_gcons_of_closed {L : Type u} {σ : ℕ → GTerm L}
    (hclosed : ∀ i, gshift 1 0 (σ i) = σ i) (i : ℕ) :
    gLift σ i = gcons (.var 0) σ i := by
  cases i with
  | zero => rfl
  | succ j => simp only [gLift_succ, gcons_succ, hclosed j]

/-- For a closing simultaneous substitution `σ`, `gsubstEnv σ` commutes with `gsubst0`. -/
theorem gsubstEnv_gsubst0_of_closed {L : Type u} {σ : ℕ → GTerm L}
    (hclosed : ∀ i, gshift 1 0 (σ i) = σ i) (s t : GTerm L) :
    gsubstEnv σ (gsubst0 s t) = gsubst0 (gsubstEnv σ s) (gsubstEnv (gcons (.var 0) σ) t) := by
  rw [gsubstEnv_gsubst0, ← gsubstEnv_ext (gLift_eq_gcons_of_closed hclosed) t,
    gsubst0_gsubstEnv_lift]

/-- Shifting preserves the value predicate `GIsValue`. -/
theorem gIsValue_gshift {L : Type u} (d c : ℕ) {t : GTerm L} (ht : GIsValue t) :
    GIsValue (gshift d c t) := by
  induction ht generalizing c with
  | tt => exact .tt | ff => exact .ff | natLit n => exact .natLit n
  | lam A body => exact .lam A (gshift d (c + 1) body)
  | pair _ _ iha ihb => exact .pair (iha c) (ihb c)
  | box s _ ih => exact .box s (ih c)

/-- Substituting a value into a value yields a value. -/
theorem gIsValue_gsubst {L : Type u} (k : ℕ) {s t : GTerm L} (hs : GIsValue s)
    (ht : GIsValue t) : GIsValue (gsubst k s t) := by
  induction ht generalizing k s with
  | tt => exact .tt | ff => exact .ff | natLit n => exact .natLit n
  | lam A _ => exact .lam A _
  | pair _ _ iha ihb => exact .pair (iha k hs) (ihb k hs)
  | box r _ ih => exact .box r (ih k hs)

/-- Top-level substitution of a value into a value yields a value. -/
theorem gIsValue_gsubst0 {L : Type u} {s t : GTerm L} (hs : GIsValue s) (ht : GIsValue t) :
    GIsValue (gsubst0 s t) := gIsValue_gsubst 0 hs ht

/-- Simultaneous substitution preserves the value predicate `GIsValue`. -/
theorem gIsValue_gsubstEnv {L : Type u} (σ : ℕ → GTerm L) {t : GTerm L}
    (ht : GIsValue t) : GIsValue (gsubstEnv σ t) := by
  induction ht generalizing σ with
  | tt => exact .tt | ff => exact .ff | natLit n => exact .natLit n
  | lam A _ => exact .lam A _
  | pair _ _ iha ihb => exact .pair (iha σ) (ihb σ)
  | box s _ ih => exact .box s (ih σ)

end DeBruijn

section Typing

/-- Subtyping relation induced by grade monotonicity on `box` and `arr` types. -/
inductive GSubty {L : Type u} [Preorder L] : GTy L → GTy L → Prop where
  /-- Reflexivity of grade subtyping. -/
  | refl (A : GTy L) : GSubty A A
  /-- Grade weakening on `box`: `□_{s₁} A <: □_{s₂} A` whenever `s₁ ≤ s₂`. -/
  | box {s₁ s₂ : L} {A : GTy L} : s₁ ≤ s₂ → GSubty (.box s₁ A) (.box s₂ A)
  /-- Grade weakening on `arr`: `(A →[c₁] B) <: (A →[c₂] B)` whenever `c₁ ≤ c₂`. -/
  | arr {c₁ c₂ : L} {A B : GTy L} : c₁ ≤ c₂ → GSubty (.arr c₁ A B) (.arr c₂ A B)

/-- Transitivity of `GSubty`. -/
theorem gSubty_trans {L : Type u} [Preorder L] {A B C : GTy L}
    (h₁ : GSubty A B) (h₂ : GSubty B C) : GSubty A C := by
  cases h₁ with
  | refl => exact h₂
  | box hs₁ => cases h₂ with | refl => exact .box hs₁ | box hs₂ => exact .box (hs₁.trans hs₂)
  | arr hc₁ => cases h₂ with | refl => exact .arr hc₁ | arr hc₂ => exact .arr (hc₁.trans hc₂)

/-- Resource-bounded typing judgment `Γ ⊢_{r; b} t : A` for the graded-arrow calculus over
`ResourceLattice L` and cost parameters `δ : CostParams L`. -/
inductive GHasType {L : Type u} [ResourceLattice L] (δ : CostParams L) :
    List (GTy L) → L → L → GTerm L → GTy L → Prop where
  /-- Variable lookup with zero (`⊥`) immediate cost. -/
  | var {Γ : List (GTy L)} {r : L} {x : ℕ} {A : GTy L} :
      Γ[x]? = some A → GHasType δ Γ r ⊥ (.var x) A
  /-- Boolean true constant with cost `⊥`. -/
  | tt {Γ : List (GTy L)} {r : L} : GHasType δ Γ r ⊥ .tt .bool
  /-- Boolean false constant with cost `⊥`. -/
  | ff {Γ : List (GTy L)} {r : L} : GHasType δ Γ r ⊥ .ff .bool
  /-- Natural number literal with cost `⊥`. -/
  | natLit {Γ : List (GTy L)} {r : L} (n : ℕ) : GHasType δ Γ r ⊥ (.natLit n) .nat
  /-- Lambda abstraction with latent body grade `c` (`b ≤ c`) and immediate value cost `⊥`. -/
  | lam {Γ : List (GTy L)} {r b c : L} {A B : GTy L} {body : GTerm L} :
      GHasType δ (A :: Γ) r b body B → b ≤ c → GHasType δ Γ r ⊥ (.lam A body) (.arr c A B)
  /-- Application combining function, argument, latent body grade `c`, and `δ.appCost`. -/
  | app {Γ : List (GTy L)} {r bf ba c : L} {f a : GTerm L} {A B : GTy L} :
      GHasType δ Γ r bf f (.arr c A B) → GHasType δ Γ r ba a A →
      GHasType δ Γ r (bf + ba + c + δ.appCost) (.app f a) B
  /-- Pair introduction summing component bounds. -/
  | pair {Γ : List (GTy L)} {r ba bb : L} {a b : GTerm L} {A B : GTy L} :
      GHasType δ Γ r ba a A → GHasType δ Γ r bb b B →
      GHasType δ Γ r (ba + bb) (.pair a b) (.prod A B)
  /-- First projection charging `δ.projCost`. -/
  | fst {Γ : List (GTy L)} {r b : L} {t : GTerm L} {A B : GTy L} :
      GHasType δ Γ r b t (.prod A B) → GHasType δ Γ r (b + δ.projCost) (.fst t) A
  /-- Second projection charging `δ.projCost`. -/
  | snd {Γ : List (GTy L)} {r b : L} {t : GTerm L} {A B : GTy L} :
      GHasType δ Γ r b t (.prod A B) → GHasType δ Γ r (b + δ.projCost) (.snd t) B
  /-- Conditional branching taking the join of branch bounds plus `δ.ifCost`. -/
  | ite {Γ : List (GTy L)} {r bc bt bf : L} {c t f : GTerm L} {A : GTy L} :
      GHasType δ Γ r bc c .bool → GHasType δ Γ r bt t A → GHasType δ Γ r bf f A →
      GHasType δ Γ r (bc + (bt ⊔ bf) + δ.ifCost) (.ite c t f) A
  /-- Graded box introduction certifying `b ≤ s`. -/
  | box {Γ : List (GTy L)} {r b s : L} {t : GTerm L} {A : GTy L} :
      GHasType δ Γ r b t A → b ≤ s → GHasType δ Γ r b (.box s t) (.box s A)
  /-- Graded box elimination charging `δ.unboxCost`. -/
  | unbox {Γ : List (GTy L)} {r b s : L} {t : GTerm L} {A : GTy L} :
      GHasType δ Γ r b t (.box s A) → GHasType δ Γ r (b + δ.unboxCost) (.unbox t) A
  /-- Monotonicity of the box grade `□_{s₁} A → □_{s₂} A` for `s₁ ≤ s₂`. -/
  | monotone {Γ : List (GTy L)} {r b s₁ s₂ : L} {t : GTerm L} {A : GTy L} :
      GHasType δ Γ r b t (.box s₁ A) → s₁ ≤ s₂ → GHasType δ Γ r b t (.box s₂ A)
  /-- Monotonicity of the graded arrow grade `(A →[c₁] B) → (A →[c₂] B)` for `c₁ ≤ c₂`. -/
  | arrMono {Γ : List (GTy L)} {r b c₁ c₂ : L} {t : GTerm L} {A B : GTy L} :
      GHasType δ Γ r b t (.arr c₁ A B) → c₁ ≤ c₂ → GHasType δ Γ r b t (.arr c₂ A B)

/-- Typing with grade subtyping subsumption. -/
theorem gHasType_subty {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {Γ : List (GTy L)} {r b : L} {t : GTerm L} {A B : GTy L}
    (ht : GHasType δ Γ r b t A) (hsub : GSubty A B) : GHasType δ Γ r b t B := by
  cases hsub with
  | refl => exact ht | box hs => exact .monotone ht hs | arr hc => exact .arrMono ht hc

/-- Budget-checked typing judgment: `t` has type `A` with synthesized bound `b ≤ r`. -/
def GHasTypeWithin {L : Type u} [ResourceLattice L] (δ : CostParams L)
    (Γ : List (GTy L)) (r b : L) (t : GTerm L) (A : GTy L) : Prop :=
  GHasType δ Γ r b t A ∧ b ≤ r

/-- Definitional unfolding of `GHasTypeWithin`. -/
theorem gHasTypeWithin_def {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {Γ : List (GTy L)} {r b : L} {t : GTerm L} {A : GTy L} :
    GHasTypeWithin δ Γ r b t A = (GHasType δ Γ r b t A ∧ b ≤ r) := rfl

/-- Characterization of `GHasTypeWithin` as a conjunction. -/
@[simp] theorem gHasTypeWithin_iff {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {Γ : List (GTy L)} {r b : L} {t : GTerm L} {A : GTy L} :
    GHasTypeWithin δ Γ r b t A ↔ GHasType δ Γ r b t A ∧ b ≤ r := Iff.rfl

end Typing

section OperationalSemantics

/-- Big-step call-by-value operational semantics `t ⇓ v ▷ k` with operational cost `k : L`. -/
inductive GEval {L : Type u} [ResourceLattice L] (δ : CostParams L) :
    GTerm L → GTerm L → L → Prop where
  /-- Any value evaluates to itself with cost `⊥`. -/
  | val {v : GTerm L} : GIsValue v → GEval δ v v ⊥
  /-- Pair evaluation sums the evaluation costs of both components. -/
  | pair {t u v w : GTerm L} {k₁ k₂ : L} :
      GEval δ t v k₁ → GEval δ u w k₂ → GEval δ (.pair t u) (.pair v w) (k₁ + k₂)
  /-- First projection evaluates its argument to a pair and charges `δ.projCost`. -/
  | fst {t v w : GTerm L} {k : L} :
      GEval δ t (.pair v w) k → GEval δ (.fst t) v (k + δ.projCost)
  /-- Second projection evaluates its argument to a pair and charges `δ.projCost`. -/
  | snd {t v w : GTerm L} {k : L} :
      GEval δ t (.pair v w) k → GEval δ (.snd t) w (k + δ.projCost)
  /-- Conditional true branch evaluation charging `δ.ifCost`. -/
  | iteTrue {c t f v : GTerm L} {kc kt : L} :
      GEval δ c .tt kc → GEval δ t v kt → GEval δ (.ite c t f) v (kc + kt + δ.ifCost)
  /-- Conditional false branch evaluation charging `δ.ifCost`. -/
  | iteFalse {c t f v : GTerm L} {kc kf : L} :
      GEval δ c .ff kc → GEval δ f v kf → GEval δ (.ite c t f) v (kc + kf + δ.ifCost)
  /-- Call-by-value application evaluating function, argument, and substituted body. -/
  | app {f a body v w : GTerm L} {A : GTy L} {kf ka kb : L} :
      GEval δ f (.lam A body) kf → GEval δ a v ka → GEval δ (gsubst0 v body) w kb →
      GEval δ (.app f a) w (kf + ka + δ.appCost + kb)
  /-- Box evaluation evaluates the boxed subterm preserving the grade. -/
  | box {s : L} {t v : GTerm L} {k : L} :
      GEval δ t v k → GEval δ (.box s t) (.box s v) k
  /-- Unbox evaluation unboxes a boxed value and charges `δ.unboxCost`. -/
  | unbox {s : L} {t v : GTerm L} {k : L} :
      GEval δ t (.box s v) k → GEval δ (.unbox t) v (k + δ.unboxCost)

/-- Every evaluation result of `GEval` is a value. -/
theorem gEval_isValue {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {t v : GTerm L} {k : L} (h : GEval δ t v k) : GIsValue v := by
  induction h with
  | val hv => exact hv | pair _ _ ih₁ ih₂ => exact .pair ih₁ ih₂
  | fst _ ih => exact (gIsValue_pair_iff _ _ |>.mp ih).1
  | snd _ ih => exact (gIsValue_pair_iff _ _ |>.mp ih).2
  | iteTrue _ _ _ ih | iteFalse _ _ _ ih | app _ _ _ _ _ ih => exact ih
  | box _ ih => exact .box _ ih | unbox _ ih => exact (gIsValue_box_iff _ _ |>.mp ih)

/-- Any value evaluating under `GEval` evaluates only to itself with cost `⊥`. -/
theorem gEval_of_isValue {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {v w : GTerm L} {k : L} (hv : GIsValue v) (he : GEval δ v w k) :
    w = v ∧ k = ⊥ := by
  induction he with
  | val _ => exact ⟨rfl, rfl⟩
  | pair _ _ ih₁ ih₂ =>
    rcases gIsValue_pair_iff _ _ |>.mp hv with ⟨hv₁, hv₂⟩
    rcases ih₁ hv₁ with ⟨rfl, rfl⟩; rcases ih₂ hv₂ with ⟨rfl, rfl⟩
    exact ⟨rfl, add_bot ⊥⟩
  | box _ ih =>
    rcases ih (gIsValue_box_iff _ _ |>.mp hv) with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  | _ => simp at hv

/-- Big-step evaluation `GEval` is deterministic in both resulting value and cost. -/
theorem gDeterminism {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {t v₁ v₂ : GTerm L} {k₁ k₂ : L}
    (h₁ : GEval δ t v₁ k₁) (h₂ : GEval δ t v₂ k₂) : v₁ = v₂ ∧ k₁ = k₂ := by
  induction h₁ generalizing v₂ k₂ with
  | val hv => rcases gEval_of_isValue hv h₂ with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  | pair ha₁ hb₁ iha ihb =>
    cases h₂ with
    | val hv => exact gEval_of_isValue hv (.pair ha₁ hb₁)
    | pair ha₂ hb₂ =>
      rcases iha ha₂ with ⟨rfl, rfl⟩; rcases ihb hb₂ with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  | fst _ ih =>
    cases h₂ with
    | val hv => simp at hv
    | fst ht₂ => rcases ih ht₂ with ⟨hEq, rfl⟩; injection hEq with h1 _; exact ⟨h1, rfl⟩
  | snd _ ih =>
    cases h₂ with
    | val hv => simp at hv
    | snd ht₂ => rcases ih ht₂ with ⟨hEq, rfl⟩; injection hEq with _ h2; exact ⟨h2, rfl⟩
  | iteTrue _ _ ihc iht =>
    cases h₂ with
    | val hv => simp at hv
    | iteTrue hc₂ ht₂ =>
      rcases ihc hc₂ with ⟨_, rfl⟩; rcases iht ht₂ with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
    | iteFalse hc₂ _ => rcases ihc hc₂ with ⟨hEq, _⟩; cases hEq
  | iteFalse _ _ ihc ihf =>
    cases h₂ with
    | val hv => simp at hv
    | iteTrue hc₂ _ => rcases ihc hc₂ with ⟨hEq, _⟩; cases hEq
    | iteFalse hc₂ hf₂ =>
      rcases ihc hc₂ with ⟨_, rfl⟩; rcases ihf hf₂ with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  | app _ _ _ ihf iha ihb =>
    cases h₂ with
    | val hv => simp at hv
    | app hf₂ ha₂ hb₂ =>
      rcases ihf hf₂ with ⟨hlam, rfl⟩; injection hlam with _ hbody
      rcases iha ha₂ with ⟨rfl, rfl⟩; subst hbody
      rcases ihb hb₂ with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  | box ht₁ ih =>
    cases h₂ with
    | val hv => exact gEval_of_isValue hv (.box ht₁)
    | box ht₂ => rcases ih ht₂ with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  | unbox _ ih =>
    cases h₂ with
    | val hv => simp at hv
    | unbox ht₂ => rcases ih ht₂ with ⟨hbox, rfl⟩; injection hbox with _ hv; exact ⟨hv, rfl⟩

end OperationalSemantics

section Metatheory

/-- Any typed value has synthesized immediate cost bound equal to `⊥`. -/
theorem gHasType_isValue_bound_eq_bot {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {Γ : List (GTy L)} {r b : L} {v : GTerm L} {A : GTy L}
    (hv : GIsValue v) (ht : GHasType δ Γ r b v A) : b = ⊥ := by
  induction ht with
  | var => simp at hv
  | tt | ff | natLit | lam => rfl
  | app | fst | snd | ite | unbox => simp at hv
  | pair _ _ iha ihb =>
    rcases gIsValue_pair_iff _ _ |>.mp hv with ⟨hva, hvb⟩
    rw [iha hva, ihb hvb, add_bot]
  | box _ _ ih => exact ih (gIsValue_box_iff _ _ |>.mp hv)
  | monotone _ _ ih => exact ih hv
  | arrMono _ _ ih => exact ih hv

/-- Inversion for variable typing up to grade subtyping. -/
theorem gHasType_var_inv {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {Γ : List (GTy L)} {r b : L} {x : ℕ} {A : GTy L}
    (h : GHasType δ Γ r b (.var x) A) :
    b = ⊥ ∧ ∃ A', Γ[x]? = some A' ∧ GSubty A' A := by
  generalize hu : (GTerm.var x : GTerm L) = u at h
  induction h with
  | var hget =>
    injection hu with hx; subst hx
    exact ⟨rfl, _, hget, .refl _⟩
  | monotone _ hs ih =>
    rcases ih hu with ⟨rfl, A', hget, hsub⟩
    exact ⟨rfl, A', hget, gSubty_trans hsub (.box hs)⟩
  | arrMono _ hc ih =>
    rcases ih hu with ⟨rfl, A', hget, hsub⟩
    exact ⟨rfl, A', hget, gSubty_trans hsub (.arr hc)⟩
  | _ => cases hu

/-- Inversion for lambda typing at a graded arrow type. -/
theorem gHasType_lam_inv {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {Γ : List (GTy L)} {r b c : L} {A' A B : GTy L} {body : GTerm L}
    (h : GHasType δ Γ r b (.lam A' body) (.arr c A B)) :
    A' = A ∧ b = ⊥ ∧ ∃ b_body ≤ c, GHasType δ (A :: Γ) r b_body body B := by
  generalize hu : GTerm.lam A' body = u at h
  generalize hT : GTy.arr c A B = T at h
  induction h generalizing c with
  | lam hbody hbc =>
    cases hu; cases hT
    exact ⟨rfl, rfl, _, hbc, hbody⟩
  | arrMono _ hc₁ ih =>
    cases hT
    rcases ih hu rfl with ⟨rfl, rfl, b_body, hb, hbody⟩
    exact ⟨rfl, rfl, b_body, hb.trans hc₁, hbody⟩
  | monotone => cases hT
  | _ => cases hu

/-- Inversion for `tt` typing. -/
theorem gHasType_tt_inv {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {Γ : List (GTy L)} {r b : L} {T : GTy L} (h : GHasType δ Γ r b .tt T) :
    b = ⊥ ∧ T = .bool := by
  generalize hu : (GTerm.tt : GTerm L) = u at h
  induction h with
  | tt => exact ⟨rfl, rfl⟩
  | monotone _ _ ih | arrMono _ _ ih =>
    rcases ih hu with ⟨_, hT⟩; cases hT
  | _ => cases hu

/-- Inversion for `ff` typing. -/
theorem gHasType_ff_inv {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {Γ : List (GTy L)} {r b : L} {T : GTy L} (h : GHasType δ Γ r b .ff T) :
    b = ⊥ ∧ T = .bool := by
  generalize hu : (GTerm.ff : GTerm L) = u at h
  induction h with
  | ff => exact ⟨rfl, rfl⟩
  | monotone _ _ ih | arrMono _ _ ih =>
    rcases ih hu with ⟨_, hT⟩; cases hT
  | _ => cases hu

/-- Inversion for `natLit` typing. -/
theorem gHasType_natLit_inv {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {Γ : List (GTy L)} {r b : L} {n : ℕ} {T : GTy L}
    (h : GHasType δ Γ r b (.natLit n) T) : b = ⊥ ∧ T = .nat := by
  generalize hu : (GTerm.natLit n : GTerm L) = u at h
  induction h with
  | natLit => cases hu; exact ⟨rfl, rfl⟩
  | monotone _ _ ih | arrMono _ _ ih =>
    rcases ih hu with ⟨_, hT⟩; cases hT
  | _ => cases hu

/-- Inversion for lambda typing at an arbitrary type. -/
theorem gHasType_lam_any_inv {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {Γ : List (GTy L)} {r b : L} {A : GTy L} {body : GTerm L} {T : GTy L}
    (h : GHasType δ Γ r b (.lam A body) T) :
    b = ⊥ ∧ ∃ c B b_body, T = .arr c A B ∧ b_body ≤ c ∧ GHasType δ (A :: Γ) r b_body body B := by
  generalize hu : GTerm.lam A body = u at h
  induction h with
  | lam hbody hbc => cases hu; exact ⟨rfl, _, _, _, rfl, hbc, hbody⟩
  | arrMono _ hc ih =>
    rcases ih hu with ⟨rfl, c₁, B₁, b_body, hT, hb, hbody⟩
    cases hT; exact ⟨rfl, _, _, b_body, rfl, hb.trans hc, hbody⟩
  | monotone _ _ ih => rcases ih hu with ⟨_, _, _, _, hT, _⟩; cases hT
  | _ => cases hu

/-- Inversion for pair typing at an arbitrary type. -/
theorem gHasType_pair_any_inv {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {Γ : List (GTy L)} {r b : L} {a b' : GTerm L} {T : GTy L}
    (h : GHasType δ Γ r b (.pair a b') T) :
    ∃ A B ba bb, T = .prod A B ∧ b = ba + bb ∧
      GHasType δ Γ r ba a A ∧ GHasType δ Γ r bb b' B := by
  generalize hu : GTerm.pair a b' = u at h
  induction h with
  | pair ha hb => cases hu; exact ⟨_, _, _, _, rfl, rfl, ha, hb⟩
  | monotone _ _ ih | arrMono _ _ ih =>
    rcases ih hu with ⟨_, _, _, _, hT, _⟩; cases hT
  | _ => cases hu

/-- Inversion for pair typing at a product type. -/
theorem gHasType_pair_inv {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {Γ : List (GTy L)} {r b : L} {a b' : GTerm L} {A B : GTy L}
    (h : GHasType δ Γ r b (.pair a b') (.prod A B)) :
    ∃ ba bb, b = ba + bb ∧ GHasType δ Γ r ba a A ∧ GHasType δ Γ r bb b' B := by
  rcases gHasType_pair_any_inv h with ⟨_, _, ba, bb, hT, hb, ha, hb'⟩
  cases hT; exact ⟨ba, bb, hb, ha, hb'⟩

/-- Inversion for boxed term typing at an arbitrary type. -/
theorem gHasType_box_any_inv {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {Γ : List (GTy L)} {r b s₀ : L} {t : GTerm L} {T : GTy L}
    (h : GHasType δ Γ r b (.box s₀ t) T) :
    ∃ s A, T = .box s A ∧ s₀ ≤ s ∧ b ≤ s₀ ∧ GHasType δ Γ r b t A := by
  generalize hu : GTerm.box s₀ t = u at h
  induction h with
  | box ht hbs => cases hu; exact ⟨_, _, rfl, le_rfl, hbs, ht⟩
  | monotone _ hs ih =>
    rcases ih hu with ⟨s₁, A₁, hT, hs₀, hbs, ht⟩
    cases hT; exact ⟨_, _, rfl, hs₀.trans hs, hbs, ht⟩
  | arrMono _ _ ih => rcases ih hu with ⟨_, _, hT, _⟩; cases hT
  | _ => cases hu

/-- Inversion for boxed term typing at a box type `.box s A`. -/
theorem gHasType_box_val_inv {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {Γ : List (GTy L)} {r b s₀ s : L} {t : GTerm L} {A : GTy L}
    (h : GHasType δ Γ r b (.box s₀ t) (.box s A)) :
    ∃ s' ≤ s, s₀ = s' ∧ b ≤ s' ∧ GHasType δ Γ r b t A := by
  rcases gHasType_box_any_inv h with ⟨s₁, A₁, hT, hs₀, hbs, ht⟩
  cases hT; exact ⟨s₀, hs₀, rfl, hbs, ht⟩

/-- General structural inversion for any term typed at `.box s A`. -/
theorem gHasType_box_inv {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {Γ : List (GTy L)} {r b s : L} {t : GTerm L} {A : GTy L}
    (h : GHasType δ Γ r b t (.box s A)) :
    ∃ s' ≤ s,
      (∃ t₀, t = .box s' t₀ ∧ b ≤ s' ∧ GHasType δ Γ r b t₀ A) ∨
      (∃ x, t = .var x ∧ b = ⊥ ∧ Γ[x]? = some (.box s' A)) ∨
      (∃ D c bf ba f a, t = .app f a ∧ b = bf + ba + c + δ.appCost ∧
        GHasType δ Γ r bf f (.arr c D (.box s' A)) ∧ GHasType δ Γ r ba a D) ∨
      (∃ B b₀ t₀, t = .fst t₀ ∧ b = b₀ + δ.projCost ∧
        GHasType δ Γ r b₀ t₀ (.prod (.box s' A) B)) ∨
      (∃ B b₀ t₀, t = .snd t₀ ∧ b = b₀ + δ.projCost ∧
        GHasType δ Γ r b₀ t₀ (.prod B (.box s' A))) ∨
      (∃ bc bt bf c t₁ t₂, t = .ite c t₁ t₂ ∧ b = bc + (bt ⊔ bf) + δ.ifCost ∧
        GHasType δ Γ r bc c .bool ∧ GHasType δ Γ r bt t₁ (.box s' A) ∧
        GHasType δ Γ r bf t₂ (.box s' A)) ∨
      (∃ s₀ b₀ t₀, t = .unbox t₀ ∧ b = b₀ + δ.unboxCost ∧
        GHasType δ Γ r b₀ t₀ (.box s₀ (.box s' A))) := by
  generalize hT : GTy.box s A = T at h
  induction h generalizing s with
  | var hget => cases hT; exact ⟨_, le_rfl, Or.inr (Or.inl ⟨_, rfl, rfl, hget⟩)⟩
  | app hf ha =>
    cases hT; exact ⟨_, le_rfl, Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, _, rfl, rfl, hf, ha⟩))⟩
  | fst ht₀ =>
    cases hT; exact ⟨_, le_rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, rfl, rfl, ht₀⟩)))⟩
  | snd ht₀ =>
    cases hT
    exact ⟨_, le_rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, rfl, rfl, ht₀⟩))))⟩
  | ite hc ht₁ hf =>
    cases hT
    exact ⟨_, le_rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨_, _, _, _, _, _, rfl, rfl, hc, ht₁, hf⟩)))))⟩
  | box ht₀ hbs => cases hT; exact ⟨_, le_rfl, Or.inl ⟨_, rfl, hbs, ht₀⟩⟩
  | unbox ht₀ =>
    cases hT
    exact ⟨_, le_rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, _, rfl, rfl, ht₀⟩)))))⟩
  | monotone _ hs ih =>
    cases hT; rcases ih rfl with ⟨s', hs', hdisj⟩; exact ⟨s', hs'.trans hs, hdisj⟩
  | _ => cases hT

/-- Inversion for first projection up to grade subtyping. -/
theorem gHasType_fst_inv {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {Γ : List (GTy L)} {r b : L} {t : GTerm L} {T : GTy L}
    (h : GHasType δ Γ r b (.fst t) T) :
    ∃ A B b₀, b = b₀ + δ.projCost ∧ GHasType δ Γ r b₀ t (.prod A B) ∧ GSubty A T := by
  generalize hu : GTerm.fst t = u at h
  induction h with
  | fst ht => cases hu; exact ⟨_, _, _, rfl, ht, .refl _⟩
  | monotone _ hs ih =>
    rcases ih hu with ⟨A, B, b₀, rfl, ht, hs'⟩
    exact ⟨A, B, b₀, rfl, ht, gSubty_trans hs' (.box hs)⟩
  | arrMono _ hc ih =>
    rcases ih hu with ⟨A, B, b₀, rfl, ht, hc'⟩
    exact ⟨A, B, b₀, rfl, ht, gSubty_trans hc' (.arr hc)⟩
  | _ => cases hu

/-- Inversion for second projection up to grade subtyping. -/
theorem gHasType_snd_inv {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {Γ : List (GTy L)} {r b : L} {t : GTerm L} {T : GTy L}
    (h : GHasType δ Γ r b (.snd t) T) :
    ∃ A B b₀, b = b₀ + δ.projCost ∧ GHasType δ Γ r b₀ t (.prod A B) ∧ GSubty B T := by
  generalize hu : GTerm.snd t = u at h
  induction h with
  | snd ht => cases hu; exact ⟨_, _, _, rfl, ht, .refl _⟩
  | monotone _ hs ih =>
    rcases ih hu with ⟨A, B, b₀, rfl, ht, hs'⟩
    exact ⟨A, B, b₀, rfl, ht, gSubty_trans hs' (.box hs)⟩
  | arrMono _ hc ih =>
    rcases ih hu with ⟨A, B, b₀, rfl, ht, hc'⟩
    exact ⟨A, B, b₀, rfl, ht, gSubty_trans hc' (.arr hc)⟩
  | _ => cases hu

/-- Inversion for conditional typing up to grade subtyping. -/
theorem gHasType_ite_inv {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {Γ : List (GTy L)} {r b : L} {c t f : GTerm L} {T : GTy L}
    (h : GHasType δ Γ r b (.ite c t f) T) :
    ∃ A bc bt bf, b = bc + (bt ⊔ bf) + δ.ifCost ∧
      GHasType δ Γ r bc c .bool ∧ GHasType δ Γ r bt t A ∧
      GHasType δ Γ r bf f A ∧ GSubty A T := by
  generalize hu : GTerm.ite c t f = u at h
  induction h with
  | ite hc ht hf => cases hu; exact ⟨_, _, _, _, rfl, hc, ht, hf, .refl _⟩
  | monotone _ hs ih =>
    rcases ih hu with ⟨A, bc, bt, bf, rfl, hc, ht, hf, hsub⟩
    exact ⟨A, bc, bt, bf, rfl, hc, ht, hf, gSubty_trans hsub (.box hs)⟩
  | arrMono _ hc ih =>
    rcases ih hu with ⟨A, bc, bt, bf, rfl, hc', ht, hf, hsub⟩
    exact ⟨A, bc, bt, bf, rfl, hc', ht, hf, gSubty_trans hsub (.arr hc)⟩
  | _ => cases hu

/-- Inversion for application typing up to grade subtyping. -/
theorem gHasType_app_inv {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {Γ : List (GTy L)} {r b : L} {f a : GTerm L} {T : GTy L}
    (h : GHasType δ Γ r b (.app f a) T) :
    ∃ A B c bf ba, b = bf + ba + c + δ.appCost ∧
      GHasType δ Γ r bf f (.arr c A B) ∧ GHasType δ Γ r ba a A ∧ GSubty B T := by
  generalize hu : GTerm.app f a = u at h
  induction h with
  | app hf ha => cases hu; exact ⟨_, _, _, _, _, rfl, hf, ha, .refl _⟩
  | monotone _ hs ih =>
    rcases ih hu with ⟨A, B, c, bf, ba, rfl, hf, ha, hsub⟩
    exact ⟨A, B, c, bf, ba, rfl, hf, ha, gSubty_trans hsub (.box hs)⟩
  | arrMono _ hc ih =>
    rcases ih hu with ⟨A, B, c, bf, ba, rfl, hf, ha, hsub⟩
    exact ⟨A, B, c, bf, ba, rfl, hf, ha, gSubty_trans hsub (.arr hc)⟩
  | _ => cases hu

/-- Inversion for unbox typing up to grade subtyping. -/
theorem gHasType_unbox_inv {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {Γ : List (GTy L)} {r b : L} {t : GTerm L} {T : GTy L}
    (h : GHasType δ Γ r b (.unbox t) T) :
    ∃ s A b₀, b = b₀ + δ.unboxCost ∧ GHasType δ Γ r b₀ t (.box s A) ∧ GSubty A T := by
  generalize hu : GTerm.unbox t = u at h
  induction h with
  | unbox ht => cases hu; exact ⟨_, _, _, rfl, ht, .refl _⟩
  | monotone _ hs ih =>
    rcases ih hu with ⟨s, A, b₀, rfl, ht, hs'⟩
    exact ⟨s, A, b₀, rfl, ht, gSubty_trans hs' (.box hs)⟩
  | arrMono _ hc ih =>
    rcases ih hu with ⟨s, A, b₀, rfl, ht, hc'⟩
    exact ⟨s, A, b₀, rfl, ht, gSubty_trans hc' (.arr hc)⟩
  | _ => cases hu

/-- Canonical form for a closed value of type `.bool`. -/
theorem gHasType_isValue_bool_inv {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {r b : L} {v : GTerm L} (hv : GIsValue v) (h : GHasType δ [] r b v .bool) :
    v = .tt ∨ v = .ff := by
  cases v with
  | tt => exact Or.inl rfl | ff => exact Or.inr rfl
  | natLit => cases (gHasType_natLit_inv h).2
  | lam => rcases gHasType_lam_any_inv h with ⟨_, _, _, _, hT, _⟩; cases hT
  | pair => rcases gHasType_pair_any_inv h with ⟨_, _, _, _, hT, _⟩; cases hT
  | box => rcases gHasType_box_any_inv h with ⟨_, _, hT, _⟩; cases hT
  | _ => simp at hv

/-- Canonical form for a closed value of type `.nat`. -/
theorem gHasType_isValue_nat_inv {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {r b : L} {v : GTerm L} (hv : GIsValue v) (h : GHasType δ [] r b v .nat) :
    ∃ n, v = .natLit n := by
  cases v with
  | natLit n => exact ⟨n, rfl⟩
  | tt => cases (gHasType_tt_inv h).2 | ff => cases (gHasType_ff_inv h).2
  | lam => rcases gHasType_lam_any_inv h with ⟨_, _, _, _, hT, _⟩; cases hT
  | pair => rcases gHasType_pair_any_inv h with ⟨_, _, _, _, hT, _⟩; cases hT
  | box => rcases gHasType_box_any_inv h with ⟨_, _, hT, _⟩; cases hT
  | _ => simp at hv

/-- Canonical form for a closed value of type `.prod A B`. -/
theorem gHasType_isValue_prod_inv {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {r b : L} {v : GTerm L} {A B : GTy L} (hv : GIsValue v)
    (h : GHasType δ [] r b v (.prod A B)) :
    ∃ v₁ v₂, v = .pair v₁ v₂ ∧ GIsValue v₁ ∧ GIsValue v₂ ∧
      GHasType δ [] r ⊥ v₁ A ∧ GHasType δ [] r ⊥ v₂ B := by
  cases v with
  | pair v₁ v₂ =>
    rcases gIsValue_pair_iff _ _ |>.mp hv with ⟨hv₁, hv₂⟩
    rcases gHasType_pair_inv h with ⟨b₁, b₂, _, ht₁, ht₂⟩
    rw [gHasType_isValue_bound_eq_bot hv₁ ht₁] at ht₁
    rw [gHasType_isValue_bound_eq_bot hv₂ ht₂] at ht₂
    exact ⟨v₁, v₂, rfl, hv₁, hv₂, ht₁, ht₂⟩
  | tt => cases (gHasType_tt_inv h).2 | ff => cases (gHasType_ff_inv h).2
  | natLit => cases (gHasType_natLit_inv h).2
  | lam => rcases gHasType_lam_any_inv h with ⟨_, _, _, _, hT, _⟩; cases hT
  | box => rcases gHasType_box_any_inv h with ⟨_, _, hT, _⟩; cases hT
  | _ => simp at hv

/-- Canonical form for a closed value of type `.arr c A B`. -/
theorem gHasType_isValue_arr_inv {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {r b c : L} {v : GTerm L} {A B : GTy L} (hv : GIsValue v)
    (h : GHasType δ [] r b v (.arr c A B)) :
    ∃ body, v = .lam A body ∧ ∃ b_body ≤ c, GHasType δ [A] r b_body body B := by
  cases v with
  | lam A' body =>
    rcases gHasType_lam_inv h with ⟨rfl, _, b_body, hb, hbody⟩
    exact ⟨body, rfl, b_body, hb, hbody⟩
  | tt => cases (gHasType_tt_inv h).2 | ff => cases (gHasType_ff_inv h).2
  | natLit => cases (gHasType_natLit_inv h).2
  | pair => rcases gHasType_pair_any_inv h with ⟨_, _, _, _, hT, _⟩; cases hT
  | box => rcases gHasType_box_any_inv h with ⟨_, _, hT, _⟩; cases hT
  | _ => simp at hv

/-- Canonical form for a closed value of type `.box s A`. -/
theorem gHasType_isValue_box_inv {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {r b s : L} {v : GTerm L} {A : GTy L} (hv : GIsValue v)
    (h : GHasType δ [] r b v (.box s A)) :
    ∃ s' ≤ s, ∃ v', v = .box s' v' ∧ GIsValue v' ∧ GHasType δ [] r ⊥ v' A := by
  cases v with
  | box s₀ v' =>
    have hv' := gIsValue_box_iff _ _ |>.mp hv
    rcases gHasType_box_val_inv h with ⟨s', hs', hsEq, _, ht'⟩; subst hsEq
    rw [gHasType_isValue_bound_eq_bot hv' ht'] at ht'
    exact ⟨s₀, hs', v', rfl, hv', ht'⟩
  | tt => cases (gHasType_tt_inv h).2 | ff => cases (gHasType_ff_inv h).2
  | natLit => cases (gHasType_natLit_inv h).2
  | lam => rcases gHasType_lam_any_inv h with ⟨_, _, _, _, hT, _⟩; cases hT
  | pair => rcases gHasType_pair_any_inv h with ⟨_, _, _, _, hT, _⟩; cases hT
  | _ => simp at hv

/-- Budget parametricity for `GHasType`: any typing derivation at budget `r₁` yields a
derivation of the exact same term, type, and synthesized bound `b` at any budget `r₂`. -/
theorem gHasType_rebudget {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {Γ : List (GTy L)} {r₁ r₂ b : L} {t : GTerm L} {A : GTy L}
    (ht : GHasType δ Γ r₁ b t A) : GHasType δ Γ r₂ b t A := by
  induction ht with
  | var h => exact .var h | tt => exact .tt | ff => exact .ff | natLit n => exact .natLit n
  | lam _ hbc ih => exact .lam ih hbc
  | app _ _ ihf iha => exact .app ihf iha
  | pair _ _ iha ihb => exact .pair iha ihb
  | fst _ ih => exact .fst ih | snd _ ih => exact .snd ih
  | ite _ _ _ ihc iht ihf => exact .ite ihc iht ihf
  | box _ hbs ih => exact .box ih hbs | unbox _ ih => exact .unbox ih
  | monotone _ hs ih => exact .monotone ih hs
  | arrMono _ hc ih => exact .arrMono ih hc

/-- Budget weakening for `GHasTypeWithin`: increasing the resource budget `r₁ ≤ r₂` preserves
well-formed derivations `b ≤ r₁ ≤ r₂` and synthesized bounds. -/
theorem gBudget_weakening_within {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {Γ : List (GTy L)} {r₁ r₂ b : L} {t : GTerm L} {A : GTy L}
    (ht : GHasTypeWithin δ Γ r₁ b t A) (hr : r₁ ≤ r₂) : GHasTypeWithin δ Γ r₂ b t A :=
  ⟨gHasType_rebudget ht.1, ht.2.trans hr⟩

private theorem getElem?_append_insert {α : Type u} (Γ₁ Γ₂ : List α) (C : α) (x : ℕ) :
    (Γ₁ ++ C :: Γ₂)[if x < Γ₁.length then x else x + 1]? = (Γ₁ ++ Γ₂)[x]? := by
  induction Γ₁ generalizing x with
  | nil => simp
  | cons hd tl ih =>
    cases x with
    | zero => simp
    | succ n =>
      simp only [List.length_cons, Nat.succ_lt_succ_iff, List.cons_append]
      split_ifs with h
      · have h' := ih n; simp only [h, ↓reduceIte] at h'; simpa using h'
      · have h' := ih n; simp only [h, ↓reduceIte] at h'; simpa using h'

/-- Context weakening inserting `C` between `Γ₁` and `Γ₂` while shifting indices `≥ Γ₁.length`. -/
theorem gHasType_weaken_ctx_append {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {Γ₁ Γ₂ : List (GTy L)} (C : GTy L) {r b : L} {t : GTerm L} {A : GTy L}
    (ht : GHasType δ (Γ₁ ++ Γ₂) r b t A) :
    GHasType δ (Γ₁ ++ C :: Γ₂) r b (gshift 1 Γ₁.length t) A := by
  generalize hΓ : Γ₁ ++ Γ₂ = Γ at ht
  induction ht generalizing Γ₁ with
  | var hget => subst hΓ; exact .var (by simpa [getElem?_append_insert] using hget)
  | tt => exact .tt | ff => exact .ff | natLit n => exact .natLit n
  | lam _ hbc ih => exact .lam (ih (Γ₁ := _ :: Γ₁) (by simp [hΓ])) hbc
  | app _ _ ihf iha => exact .app (ihf hΓ) (iha hΓ)
  | pair _ _ iha ihb => exact .pair (iha hΓ) (ihb hΓ)
  | fst _ ih => exact .fst (ih hΓ) | snd _ ih => exact .snd (ih hΓ)
  | ite _ _ _ ihc iht ihf => exact .ite (ihc hΓ) (iht hΓ) (ihf hΓ)
  | box _ hbs ih => exact .box (ih hΓ) hbs | unbox _ ih => exact .unbox (ih hΓ)
  | monotone _ hs ih => exact .monotone (ih hΓ) hs | arrMono _ hc ih => exact .arrMono (ih hΓ) hc

/-- Single-step context weakening prepending `C` to `Γ`. -/
theorem gHasType_weaken_ctx {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {Γ : List (GTy L)} (C : GTy L) {r b : L} {t : GTerm L} {A : GTy L}
    (ht : GHasType δ Γ r b t A) : GHasType δ (C :: Γ) r b (gshift 1 0 t) A :=
  gHasType_weaken_ctx_append (Γ₁ := []) C ht

/-- Prefix context weakening prepending `Δ` to `Γ` while shifting by `Δ.length`. -/
theorem gHasType_weaken_prefix {L : Type u} [ResourceLattice L] {δ : CostParams L}
    (Δ : List (GTy L)) {Γ : List (GTy L)} {r b : L} {t : GTerm L} {A : GTy L}
    (ht : GHasType δ Γ r b t A) : GHasType δ (Δ ++ Γ) r b (gshift Δ.length 0 t) A := by
  induction Δ with
  | nil => simpa using ht
  | cons C Δ ih =>
    simpa [List.length_cons, gshift_gshift_add] using gHasType_weaken_ctx C ih

private theorem getElem?_append_subst_gt {α : Type u} (Δ Γ : List α) (A : α) {x : ℕ}
    (hx : Δ.length < x) : (Δ ++ Γ)[x - 1]? = (Δ ++ A :: Γ)[x]? := by
  rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
  have hx' : x - Δ.length = (x - 1 - Δ.length) + 1 := by omega
  rw [hx', List.getElem?_cons_succ]

/-- Generalized typing substitution at context depth `Δ.length`, preserving bound `b`. -/
theorem gTyping_subst_at {L : Type u} [ResourceLattice L] {δ : CostParams L}
    (Δ : List (GTy L)) {Γ : List (GTy L)} {r b bv : L} {t v : GTerm L} {A B : GTy L}
    (ht : GHasType δ (Δ ++ A :: Γ) r b t B) (hv_ty : GHasType δ Γ r bv v A)
    (hv : GIsValue v) :
    GHasType δ (Δ ++ Γ) r b (gsubst Δ.length (gshift Δ.length 0 v) t) B := by
  generalize hΓ₀ : Δ ++ A :: Γ = Γ₀ at ht
  induction ht generalizing Δ with
  | @var _ _ x B' hget =>
    subst hΓ₀; simp only [gsubst_var]
    by_cases hlt : x < Δ.length
    · simp only [Nat.ne_of_lt hlt, ↓reduceIte, hlt]
      exact .var (by simpa [List.getElem?_append_left hlt] using hget)
    · by_cases heq : x = Δ.length
      · subst heq
        simp only [↓reduceIte, List.getElem?_append_right le_rfl, Nat.sub_self,
          List.getElem?_cons_zero, Option.some.injEq] at hget ⊢
        subst hget
        rw [gHasType_isValue_bound_eq_bot hv hv_ty] at hv_ty
        exact gHasType_weaken_prefix Δ hv_ty
      · have hgt : Δ.length < x := by omega
        simp only [heq, ↓reduceIte, hlt]
        exact .var (by simpa [getElem?_append_subst_gt Δ Γ A hgt] using hget)
  | tt => exact .tt | ff => exact .ff | natLit n => exact .natLit n
  | @lam _ _ _ _ A' _ _ _ hbc ih =>
    have h1 : gshift 1 0 (gshift Δ.length 0 v) = gshift (A' :: Δ).length 0 v := by
      rw [gshift_gshift_add, List.length_cons, Nat.add_comm]
    simp only [gsubst_lam, h1]
    exact .lam (ih (A' :: Δ) hv_ty (by simp [hΓ₀])) hbc
  | app _ _ ihf iha => exact .app (ihf Δ hv_ty hΓ₀) (iha Δ hv_ty hΓ₀)
  | pair _ _ iha ihb => exact .pair (iha Δ hv_ty hΓ₀) (ihb Δ hv_ty hΓ₀)
  | fst _ ih => exact .fst (ih Δ hv_ty hΓ₀) | snd _ ih => exact .snd (ih Δ hv_ty hΓ₀)
  | ite _ _ _ ihc iht ihf => exact .ite (ihc Δ hv_ty hΓ₀) (iht Δ hv_ty hΓ₀) (ihf Δ hv_ty hΓ₀)
  | box _ hbs ih => exact .box (ih Δ hv_ty hΓ₀) hbs | unbox _ ih => exact .unbox (ih Δ hv_ty hΓ₀)
  | monotone _ hs ih => exact .monotone (ih Δ hv_ty hΓ₀) hs
  | arrMono _ hc ih => exact .arrMono (ih Δ hv_ty hΓ₀) hc

/-- Unconditional typing substitution lemma: substituting a typed value for variable `0`
preserves typing and cost bound `b`. -/
theorem gTyping_subst {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {Γ : List (GTy L)} {r b bv : L} {t v : GTerm L} {A B : GTy L}
    (ht : GHasType δ (A :: Γ) r b t B) (hv_ty : GHasType δ Γ r bv v A) (hv : GIsValue v) :
    GHasType δ Γ r b (gsubst0 v t) B := by
  simpa [gsubst0_def] using gTyping_subst_at [] ht hv_ty hv

/-- Unconditional type preservation under `GEval`, producing a value typed with bound `⊥`. -/
theorem gPreservation {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {r b : L} {t v : GTerm L} {A : GTy L} {k : L}
    (ht : GHasType δ [] r b t A) (he : GEval δ t v k) : GHasType δ [] r ⊥ v A := by
  induction he generalizing b A with
  | val hv => rw [gHasType_isValue_bound_eq_bot hv ht] at ht; exact ht
  | pair _ _ ih₁ ih₂ =>
    rcases gHasType_pair_any_inv ht with ⟨_, _, _, _, rfl, _, ht₁, ht₂⟩
    simpa only [add_bot] using GHasType.pair (ih₁ ht₁) (ih₂ ht₂)
  | fst h₁ ih =>
    rcases gHasType_fst_inv ht with ⟨_, _, _, _, ht₀, hsub⟩
    rcases gHasType_pair_inv (ih ht₀) with ⟨_, _, _, hv₁, _⟩
    rw [gHasType_isValue_bound_eq_bot (gIsValue_pair_iff _ _ |>.mp (gEval_isValue h₁)).1 hv₁]
      at hv₁
    exact gHasType_subty hv₁ hsub
  | snd h₁ ih =>
    rcases gHasType_snd_inv ht with ⟨_, _, _, _, ht₀, hsub⟩
    rcases gHasType_pair_inv (ih ht₀) with ⟨_, _, _, _, hv₂⟩
    rw [gHasType_isValue_bound_eq_bot (gIsValue_pair_iff _ _ |>.mp (gEval_isValue h₁)).2 hv₂]
      at hv₂
    exact gHasType_subty hv₂ hsub
  | iteTrue _ _ _ iht =>
    rcases gHasType_ite_inv ht with ⟨_, _, _, _, _, _, ht₁, _, hsub⟩
    exact gHasType_subty (iht ht₁) hsub
  | iteFalse _ _ _ ihf =>
    rcases gHasType_ite_inv ht with ⟨_, _, _, _, _, _, _, hf₁, hsub⟩
    exact gHasType_subty (ihf hf₁) hsub
  | app _ ha _ ihf iha ihb =>
    rcases gHasType_app_inv ht with ⟨_, _, _, _, _, _, htf, hta, hsub⟩
    rcases gHasType_lam_inv (ihf htf) with ⟨_, _, _, _, hbody⟩
    exact gHasType_subty (ihb (gTyping_subst hbody (iha hta) (gEval_isValue ha))) hsub
  | box _ ih =>
    rcases gHasType_box_any_inv ht with ⟨_, _, rfl, hs₀, _, hsub₀⟩
    exact .monotone (.box (ih hsub₀) bot_le) hs₀
  | unbox _ ih =>
    rcases gHasType_unbox_inv ht with ⟨_, _, _, _, htb, hsub⟩
    rcases gHasType_box_val_inv (ih htb) with ⟨_, _, _, _, htv⟩
    exact gHasType_subty htv hsub

/-- Order-preserving variant of `gPreservation`: big-step evaluation yields some bound `b' ≤ b`. -/
theorem gPreservation_le {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {r b : L} {t v : GTerm L} {A : GTy L} {k : L}
    (ht : GHasType δ [] r b t A) (he : GEval δ t v k) :
    ∃ b' ≤ b, GHasType δ [] r b' v A :=
  ⟨⊥, bot_le, gPreservation ht he⟩

end Metatheory

section Benchmark

/-- Benchmark argument function `λ y : Bool. if y then tt else ff` on `L = ℕ`. -/
def benchArg : GTerm ℕ := .lam .bool (.ite (.var 0) .tt .ff)

/-- Benchmark higher-order function `λ f : Bool →[1] Bool. ⟨f tt, f tt⟩` on `L = ℕ`. -/
def benchFn : GTerm ℕ :=
  .lam (.arr 1 .bool .bool) (.pair (.app (.var 0) .tt) (.app (.var 0) .tt))

/-- Closed benchmark application term `(λ f. ⟨f tt, f tt⟩) (λ y. if y then tt else ff)`. -/
def benchTerm : GTerm ℕ := .app benchFn benchArg

/-- The benchmark term is well-typed within budget `10` with synthesized bound `5`. -/
theorem benchTerm_hasTypeWithin :
    GHasTypeWithin timeCostParams [] 10 5 benchTerm (.prod .bool .bool) := by
  refine ⟨?_, by decide⟩
  have harg : GHasType timeCostParams [] 10 0 benchArg (.arr 1 .bool .bool) :=
    .lam (.ite (.var rfl) .tt .ff) (by decide)
  have hfn :
      GHasType timeCostParams [] 10 0 benchFn
        (.arr 4 (.arr 1 .bool .bool) (.prod .bool .bool)) :=
    .lam (.pair (.app (.var rfl) .tt) (.app (.var rfl) .tt)) (by decide)
  have h5 : (0 : ℕ) + 0 + 4 + timeCostParams.appCost = 5 := rfl
  exact h5 ▸ GHasType.app hfn harg

/-- Big-step evaluation of `benchTerm` produces `⟨tt, tt⟩` with exact operational cost `5`. -/
theorem benchTerm_eval : GEval timeCostParams benchTerm (.pair .tt .tt) 5 := by
  have harg : GEval timeCostParams benchArg benchArg ⊥ := .val (.lam _ _)
  have hfn : GEval timeCostParams benchFn benchFn ⊥ := .val (.lam _ _)
  have happ1 : GEval timeCostParams (.app benchArg .tt) .tt 2 := by
    have hsub : GEval timeCostParams (gsubst0 .tt (.ite (.var 0) .tt .ff)) .tt 1 := by
      have h1 : (⊥ : ℕ) + ⊥ + timeCostParams.ifCost = 1 := rfl
      simpa [gsubst0_def] using
        h1 ▸ GEval.iteTrue (.val .tt) (.val .tt) (δ := timeCostParams) (f := .ff)
    have h2 : (⊥ : ℕ) + ⊥ + timeCostParams.appCost + 1 = 2 := rfl
    exact h2 ▸ GEval.app harg (.val .tt) hsub
  have hbody :
      GEval timeCostParams
        (gsubst0 benchArg (.pair (.app (.var 0) .tt) (.app (.var 0) .tt))) (.pair .tt .tt) 4 := by
    simpa [gsubst0_def] using GEval.pair happ1 happ1
  have h5 : (⊥ : ℕ) + ⊥ + timeCostParams.appCost + 4 = 5 := rfl
  exact h5 ▸ GEval.app hfn harg hbody

end Benchmark

end Papers.arxiv_2512_06952
