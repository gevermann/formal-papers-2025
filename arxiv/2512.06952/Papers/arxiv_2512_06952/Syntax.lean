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
# Syntax, Typing Rules, Big-Step Semantics, and Metatheory

Formalization of the recursion-free simply-typed calculus with resource bounds, big-step
operational semantics, valid syntactic results, and counterexamples to unguarded source statements
from Mannucci and Thuro, *Resource-Bounded Type Theory: Compositional Cost Analysis via Graded
Modalities* (`arXiv:2512.06952v1`).

## Main declarations

- `Papers.arxiv_2512_06952.Ty`, `Papers.arxiv_2512_06952.Term`,
  `Papers.arxiv_2512_06952.IsValue`: types, de Bruijn terms, and values.
- `Papers.arxiv_2512_06952.shift`, `Papers.arxiv_2512_06952.subst`,
  `Papers.arxiv_2512_06952.subst0`: capture-avoiding de Bruijn shifting and substitution.
- `Papers.arxiv_2512_06952.HasType`, `Papers.arxiv_2512_06952.HasTypeWithin`: typing
  judgments and budget-checked judgments, with inversion and context-weakening lemmas.
- `Papers.arxiv_2512_06952.Eval`: big-step call-by-value evaluation with explicit cost.
- `Papers.arxiv_2512_06952.determinism`, `Papers.arxiv_2512_06952.hasType_rebudget`,
  `Papers.arxiv_2512_06952.budget_weakening_within`,
  `Papers.arxiv_2512_06952.typing_subst_of_bot`,
  `Papers.arxiv_2512_06952.hasType_isValue_bound_eq_bot_of_isFirstOrder`: valid metatheory
  proved under standard Lean axioms.
- `Papers.arxiv_2512_06952.counterexample_typing_subst`,
  `Papers.arxiv_2512_06952.counterexample_cost_subst`,
  `Papers.arxiv_2512_06952.counterexample_preservation_box`,
  `Papers.arxiv_2512_06952.counterexample_preservation_no_box`,
  `Papers.arxiv_2512_06952.counterexample_soundness_and_grade`: concrete counterexamples on
  `ℕ` with `timeCostParams` to the unguarded statements in the paper.

## Source correspondence

Formalizes `main.tex` (`arXiv:2512.06952v1`):
- Section 3.2: `Ty`, `Term`, `HasType`, and
  `HasTypeWithin`.
- Section 3.3: `IsValue`, `Eval`, and
  `determinism`.
- Section 3.4: valid `hasType_rebudget`, `budget_weakening_within`,
  `typing_subst_of_bot`, `hasType_isValue_bound_eq_bot_of_isFirstOrder`, and explicit
  counterexamples.

## Formalization Notes

See `Papers/arxiv_2512_06952/README.md` (`## Formalization Notes`) for full documentation of the
five counterexamples on `L = ℕ` with `timeCostParams`. Note that in
`counterexample_preservation_no_box`, a duplicated function argument of latent cost `2` is used so
that the post-substitution body bound `6` strictly exceeds the pre-reduction bound `5`.
-/

@[expose] public section

namespace Papers.arxiv_2512_06952

universe u

section Syntax

/-- Types of the recursion-free resource-bounded simply-typed calculus over a resource lattice
`L`: base Booleans and naturals, products, function arrows, and the graded feasibility modality
`□_{grade} A`. -/
inductive Ty (L : Type u) : Type u where
  /-- Boolean base type. -/
  | bool : Ty L
  /-- Natural-number base type. -/
  | nat : Ty L
  /-- Cartesian product type `A × B`. -/
  | prod (A B : Ty L) : Ty L
  /-- Function arrow type `A → B`. -/
  | arr (A B : Ty L) : Ty L
  /-- Graded feasibility modality `□_{grade} A`. -/
  | box (grade : L) (A : Ty L) : Ty L
  deriving Repr, DecidableEq

/-- First-order types containing no function arrows (`bool`, `nat`, products, and graded boxes of
first-order types). Values of first-order types always synthesize the bottom bound `⊥`. -/
inductive Ty.IsFirstOrder {L : Type u} : Ty L → Prop where
  /-- `Ty.bool` is first-order. -/
  | bool : Ty.IsFirstOrder .bool
  /-- `Ty.nat` is first-order. -/
  | nat : Ty.IsFirstOrder .nat
  /-- Products of first-order types are first-order. -/
  | prod {A B : Ty L} : Ty.IsFirstOrder A → Ty.IsFirstOrder B → Ty.IsFirstOrder (.prod A B)
  /-- Graded boxes over first-order types are first-order. -/
  | box (grade : L) {A : Ty L} : Ty.IsFirstOrder A → Ty.IsFirstOrder (.box grade A)

/-- `Ty.bool` is first-order. -/
@[simp] theorem Ty.isFirstOrder_bool_iff {L : Type u} : Ty.IsFirstOrder (.bool : Ty L) ↔ True :=
  ⟨fun _ => trivial, fun _ => .bool⟩

/-- `Ty.nat` is first-order. -/
@[simp] theorem Ty.isFirstOrder_nat_iff {L : Type u} : Ty.IsFirstOrder (.nat : Ty L) ↔ True :=
  ⟨fun _ => trivial, fun _ => .nat⟩

/-- A product type is first-order if and only if both components are first-order. -/
@[simp]
theorem Ty.isFirstOrder_prod_iff {L : Type u} (A B : Ty L) :
    Ty.IsFirstOrder (.prod A B) ↔ Ty.IsFirstOrder A ∧ Ty.IsFirstOrder B :=
  ⟨fun | .prod hA hB => ⟨hA, hB⟩, fun ⟨hA, hB⟩ => .prod hA hB⟩

/-- An arrow type is never first-order. -/
@[simp]
theorem Ty.isFirstOrder_arr_iff {L : Type u} (A B : Ty L) :
    Ty.IsFirstOrder (.arr A B) ↔ False :=
  ⟨(fun h => by cases h), False.elim⟩

/-- A graded box type is first-order if and only if its underlying type is first-order. -/
@[simp]
theorem Ty.isFirstOrder_box_iff {L : Type u} (grade : L) (A : Ty L) :
    Ty.IsFirstOrder (.box grade A) ↔ Ty.IsFirstOrder A :=
  ⟨fun | .box _ hA => hA, fun hA => .box grade hA⟩

/-- Terms of the recursion-free resource-bounded calculus using de Bruijn indices for bound
variables. -/
inductive Term (L : Type u) : Type u where
  /-- Bound variable represented by de Bruijn index `idx`. -/
  | var (idx : ℕ) : Term L
  /-- Boolean true literal. -/
  | tt : Term L
  /-- Boolean false literal. -/
  | ff : Term L
  /-- Natural-number literal `n`. -/
  | natLit (n : ℕ) : Term L
  /-- Lambda abstraction `λ x : dom. body` binding de Bruijn index `0` in `body`. -/
  | lam (dom : Ty L) (body : Term L) : Term L
  /-- Function application `fn arg`. -/
  | app (fn arg : Term L) : Term L
  /-- Pair constructor `⟨fstTerm, sndTerm⟩`. -/
  | pair (fstTerm sndTerm : Term L) : Term L
  /-- First projection `π₁ t`. -/
  | fst (t : Term L) : Term L
  /-- Second projection `π₂ t`. -/
  | snd (t : Term L) : Term L
  /-- Conditional expression `if cond then thn else els`. -/
  | ite (cond thn els : Term L) : Term L
  /-- Graded feasibility box `box_{grade}(body)`. -/
  | box (grade : L) (body : Term L) : Term L
  /-- Unboxing operator `unbox(body)`. -/
  | unbox (body : Term L) : Term L
  deriving Repr, DecidableEq

/-- Predicate identifying syntactic values: Boolean and natural literals, lambda abstractions,
pairs of values, and boxes of values. -/
inductive IsValue {L : Type u} : Term L → Prop where
  /-- Boolean true literal is a value. -/
  | tt : IsValue .tt
  /-- Boolean false literal is a value. -/
  | ff : IsValue .ff
  /-- Natural-number literals are values. -/
  | natLit (n : ℕ) : IsValue (.natLit n)
  /-- Lambda abstractions are values. -/
  | lam (dom : Ty L) (body : Term L) : IsValue (.lam dom body)
  /-- Pairs of values are values. -/
  | pair {v₁ v₂ : Term L} : IsValue v₁ → IsValue v₂ → IsValue (.pair v₁ v₂)
  /-- Graded boxes containing values are values. -/
  | box (grade : L) {v : Term L} : IsValue v → IsValue (.box grade v)

/-- Variables are never values. -/
@[simp] theorem isValue_var_iff {L : Type u} (idx : ℕ) : IsValue (.var idx : Term L) ↔ False :=
  ⟨(fun h => by cases h), False.elim⟩

/-- `.tt` is always a value. -/
@[simp] theorem isValue_tt_iff {L : Type u} : IsValue (.tt : Term L) ↔ True :=
  ⟨fun _ => trivial, fun _ => .tt⟩

/-- `.ff` is always a value. -/
@[simp] theorem isValue_ff_iff {L : Type u} : IsValue (.ff : Term L) ↔ True :=
  ⟨fun _ => trivial, fun _ => .ff⟩

/-- Natural-number literals are always values. -/
@[simp] theorem isValue_natLit_iff {L : Type u} (n : ℕ) : IsValue (.natLit n : Term L) ↔ True :=
  ⟨fun _ => trivial, fun _ => .natLit n⟩

/-- Lambda abstractions are always values. -/
@[simp]
theorem isValue_lam_iff {L : Type u} (dom : Ty L) (body : Term L) :
    IsValue (.lam dom body) ↔ True :=
  ⟨fun _ => trivial, fun _ => .lam dom body⟩

/-- Applications are never values. -/
@[simp] theorem isValue_app_iff {L : Type u} (fn arg : Term L) : IsValue (.app fn arg) ↔ False :=
  ⟨(fun h => by cases h), False.elim⟩

/-- A pair is a value if and only if both components are values. -/
@[simp]
theorem isValue_pair_iff {L : Type u} (t₁ t₂ : Term L) :
    IsValue (.pair t₁ t₂) ↔ IsValue t₁ ∧ IsValue t₂ :=
  ⟨fun | .pair h₁ h₂ => ⟨h₁, h₂⟩, fun ⟨h₁, h₂⟩ => .pair h₁ h₂⟩

/-- First projections are never values. -/
@[simp] theorem isValue_fst_iff {L : Type u} (t : Term L) : IsValue (.fst t) ↔ False :=
  ⟨(fun h => by cases h), False.elim⟩

/-- Second projections are never values. -/
@[simp] theorem isValue_snd_iff {L : Type u} (t : Term L) : IsValue (.snd t) ↔ False :=
  ⟨(fun h => by cases h), False.elim⟩

/-- Conditionals are never values. -/
@[simp]
theorem isValue_ite_iff {L : Type u} (cnd thn els : Term L) :
    IsValue (.ite cnd thn els) ↔ False :=
  ⟨(fun h => by cases h), False.elim⟩

/-- A graded box is a value if and only if its body is a value. -/
@[simp]
theorem isValue_box_iff {L : Type u} (grade : L) (body : Term L) :
    IsValue (.box grade body) ↔ IsValue body :=
  ⟨fun | .box _ h => h, fun h => .box grade h⟩

/-- Unbox expressions are never values. -/
@[simp] theorem isValue_unbox_iff {L : Type u} (body : Term L) : IsValue (.unbox body) ↔ False :=
  ⟨(fun h => by cases h), False.elim⟩

/-- Decidability of `IsValue` by structural recursion on `Term`. -/
instance decidableIsValue {L : Type u} : (t : Term L) → Decidable (IsValue t)
  | .var idx => isFalse (by simp)
  | .tt => isTrue .tt
  | .ff => isTrue .ff
  | .natLit n => isTrue (.natLit n)
  | .lam dom body => isTrue (.lam dom body)
  | .app _ _ => isFalse (by simp)
  | .pair t₁ t₂ =>
      match decidableIsValue t₁, decidableIsValue t₂ with
      | isTrue h₁, isTrue h₂ => isTrue (.pair h₁ h₂)
      | isFalse h₁, _ => isFalse (fun h => h₁ (isValue_pair_iff t₁ t₂ |>.mp h).1)
      | _, isFalse h₂ => isFalse (fun h => h₂ (isValue_pair_iff t₁ t₂ |>.mp h).2)
  | .fst _ => isFalse (by simp)
  | .snd _ => isFalse (by simp)
  | .ite _ _ _ => isFalse (by simp)
  | .box grade body =>
      match decidableIsValue body with
      | isTrue h => isTrue (.box grade h)
      | isFalse h => isFalse (fun h' => h (isValue_box_iff grade body |>.mp h'))
  | .unbox _ => isFalse (by simp)

end Syntax

section DeBruijn

/-- Shift all free de Bruijn indices `≥ c` in `t` upward by `d`. -/
def shift {L : Type u} (d c : ℕ) : Term L → Term L
  | .var idx => if idx < c then .var idx else .var (idx + d)
  | .tt => .tt
  | .ff => .ff
  | .natLit n => .natLit n
  | .lam dom body => .lam dom (shift d (c + 1) body)
  | .app fn arg => .app (shift d c fn) (shift d c arg)
  | .pair t₁ t₂ => .pair (shift d c t₁) (shift d c t₂)
  | .fst t => .fst (shift d c t)
  | .snd t => .snd (shift d c t)
  | .ite cnd thn els => .ite (shift d c cnd) (shift d c thn) (shift d c els)
  | .box grade body => .box grade (shift d c body)
  | .unbox body => .unbox (shift d c body)

/-- Shifting a variable by `d` above cutoff `c`. -/
@[simp] theorem shift_var {L : Type u} (d c idx : ℕ) :
    shift d c (.var idx : Term L) = if idx < c then .var idx else .var (idx + d) := rfl

/-- Shifting `.tt` leaves it unchanged. -/
@[simp] theorem shift_tt {L : Type u} (d c : ℕ) : shift d c (.tt : Term L) = .tt := rfl

/-- Shifting `.ff` leaves it unchanged. -/
@[simp] theorem shift_ff {L : Type u} (d c : ℕ) : shift d c (.ff : Term L) = .ff := rfl

/-- Shifting a natural-number literal leaves it unchanged. -/
@[simp] theorem shift_natLit {L : Type u} (d c n : ℕ) :
    shift d c (.natLit n : Term L) = .natLit n := rfl

/-- Shifting a lambda increments the cutoff under the binder. -/
@[simp] theorem shift_lam {L : Type u} (d c : ℕ) (dom : Ty L) (body : Term L) :
    shift d c (.lam dom body) = .lam dom (shift d (c + 1) body) := rfl

/-- Shifting distributes over application. -/
@[simp] theorem shift_app {L : Type u} (d c : ℕ) (fn arg : Term L) :
    shift d c (.app fn arg) = .app (shift d c fn) (shift d c arg) := rfl

/-- Shifting distributes over pairs. -/
@[simp] theorem shift_pair {L : Type u} (d c : ℕ) (t₁ t₂ : Term L) :
    shift d c (.pair t₁ t₂) = .pair (shift d c t₁) (shift d c t₂) := rfl

/-- Shifting distributes over first projection. -/
@[simp] theorem shift_fst {L : Type u} (d c : ℕ) (t : Term L) :
    shift d c (.fst t) = .fst (shift d c t) := rfl

/-- Shifting distributes over second projection. -/
@[simp] theorem shift_snd {L : Type u} (d c : ℕ) (t : Term L) :
    shift d c (.snd t) = .snd (shift d c t) := rfl

/-- Shifting distributes over conditionals. -/
@[simp] theorem shift_ite {L : Type u} (d c : ℕ) (cnd thn els : Term L) :
    shift d c (.ite cnd thn els) = .ite (shift d c cnd) (shift d c thn) (shift d c els) := rfl

/-- Shifting distributes over graded boxes. -/
@[simp] theorem shift_box {L : Type u} (d c : ℕ) (grade : L) (body : Term L) :
    shift d c (.box grade body) = .box grade (shift d c body) := rfl

/-- Shifting distributes over unboxing. -/
@[simp] theorem shift_unbox {L : Type u} (d c : ℕ) (body : Term L) :
    shift d c (.unbox body) = .unbox (shift d c body) := rfl

/-- Capture-avoiding de Bruijn substitution replacing index `k` with `shift k 0 s` and
decrementing free indices above `k`. -/
def subst {L : Type u} (k : ℕ) (s : Term L) : Term L → Term L
  | .var idx => if idx < k then .var idx else if idx = k then shift k 0 s else .var (idx - 1)
  | .tt => .tt
  | .ff => .ff
  | .natLit n => .natLit n
  | .lam dom body => .lam dom (subst (k + 1) s body)
  | .app fn arg => .app (subst k s fn) (subst k s arg)
  | .pair t₁ t₂ => .pair (subst k s t₁) (subst k s t₂)
  | .fst t => .fst (subst k s t)
  | .snd t => .snd (subst k s t)
  | .ite cnd thn els => .ite (subst k s cnd) (subst k s thn) (subst k s els)
  | .box grade body => .box grade (subst k s body)
  | .unbox body => .unbox (subst k s body)

/-- Substitution on a variable index `idx` at binder depth `k`. -/
@[simp] theorem subst_var {L : Type u} (k : ℕ) (s : Term L) (idx : ℕ) :
    subst k s (.var idx) =
      if idx < k then .var idx else if idx = k then shift k 0 s else .var (idx - 1) := rfl

/-- Substitution on `.tt` leaves it unchanged. -/
@[simp] theorem subst_tt {L : Type u} (k : ℕ) (s : Term L) : subst k s .tt = .tt := rfl

/-- Substitution on `.ff` leaves it unchanged. -/
@[simp] theorem subst_ff {L : Type u} (k : ℕ) (s : Term L) : subst k s .ff = .ff := rfl

/-- Substitution on a natural-number literal leaves it unchanged. -/
@[simp] theorem subst_natLit {L : Type u} (k : ℕ) (s : Term L) (n : ℕ) :
    subst k s (.natLit n) = .natLit n := rfl

/-- Substitution under a lambda increments the target index `k`. -/
@[simp] theorem subst_lam {L : Type u} (k : ℕ) (s : Term L) (dom : Ty L) (body : Term L) :
    subst k s (.lam dom body) = .lam dom (subst (k + 1) s body) := rfl

/-- Substitution distributes over application. -/
@[simp] theorem subst_app {L : Type u} (k : ℕ) (s fn arg : Term L) :
    subst k s (.app fn arg) = .app (subst k s fn) (subst k s arg) := rfl

/-- Substitution distributes over pairs. -/
@[simp] theorem subst_pair {L : Type u} (k : ℕ) (s t₁ t₂ : Term L) :
    subst k s (.pair t₁ t₂) = .pair (subst k s t₁) (subst k s t₂) := rfl

/-- Substitution distributes over first projection. -/
@[simp] theorem subst_fst {L : Type u} (k : ℕ) (s t : Term L) :
    subst k s (.fst t) = .fst (subst k s t) := rfl

/-- Substitution distributes over second projection. -/
@[simp] theorem subst_snd {L : Type u} (k : ℕ) (s t : Term L) :
    subst k s (.snd t) = .snd (subst k s t) := rfl

/-- Substitution distributes over conditionals. -/
@[simp] theorem subst_ite {L : Type u} (k : ℕ) (s cnd thn els : Term L) :
    subst k s (.ite cnd thn els) = .ite (subst k s cnd) (subst k s thn) (subst k s els) := rfl

/-- Substitution distributes over graded boxes. -/
@[simp] theorem subst_box {L : Type u} (k : ℕ) (s : Term L) (grade : L) (body : Term L) :
    subst k s (.box grade body) = .box grade (subst k s body) := rfl

/-- Substitution distributes over unboxing. -/
@[simp] theorem subst_unbox {L : Type u} (k : ℕ) (s body : Term L) :
    subst k s (.unbox body) = .unbox (subst k s body) := rfl

/-- Top-level de Bruijn substitution `t[0 := s]` replacing index `0` in `t` with `s`. -/
def subst0 {L : Type u} (s t : Term L) : Term L := subst 0 s t

/-- Unfolding lemma for `subst0`. -/
theorem subst0_def {L : Type u} (s t : Term L) : subst0 s t = subst 0 s t := rfl

/-- Shifting by `0` at any cutoff `c` is the identity. -/
@[simp]
theorem shift_zero {L : Type u} (c : ℕ) (t : Term L) : shift 0 c t = t := by
  induction t generalizing c with
  | var idx => simp
  | tt | ff | natLit => rfl
  | lam _ body ih => simp [ih]
  | app fn arg ih₁ ih₂ => simp [ih₁, ih₂]
  | pair t₁ t₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | fst t ih | snd t ih | box _ t ih | unbox t ih => simp [ih]
  | ite cnd thn els ih₁ ih₂ ih₃ => simp [ih₁, ih₂, ih₃]

/-- Composing two shifts whose second cutoff lies inside `[c₁, c₁ + d₁]` merges into a single
shift of `d₁ + d₂` at `c₁`. -/
theorem shift_shift {L : Type u} (d₁ d₂ c₁ c₂ : ℕ) (hc₁ : c₁ ≤ c₂) (hc₂ : c₂ ≤ c₁ + d₁)
    (t : Term L) : shift d₂ c₂ (shift d₁ c₁ t) = shift (d₁ + d₂) c₁ t := by
  induction t generalizing c₁ c₂ with
  | var idx =>
      by_cases h : idx < c₁
      · have hlt : idx < c₂ := by omega
        simp [h, hlt]
      · have hle : ¬ idx + d₁ < c₂ := by omega
        simp only [shift_var, h, hle, ↓reduceIte]
        congr 1
        omega
  | tt | ff | natLit => rfl
  | lam _ body ih =>
      simp only [shift_lam]
      congr 1
      exact ih (c₁ + 1) (c₂ + 1) (by omega) (by omega)
  | app fn arg ih₁ ih₂ => simp [ih₁ c₁ c₂ hc₁ hc₂, ih₂ c₁ c₂ hc₁ hc₂]
  | pair t₁ t₂ ih₁ ih₂ => simp [ih₁ c₁ c₂ hc₁ hc₂, ih₂ c₁ c₂ hc₁ hc₂]
  | fst t ih | snd t ih | box _ t ih | unbox t ih => simp [ih c₁ c₂ hc₁ hc₂]
  | ite cnd thn els ih₁ ih₂ ih₃ =>
      simp [ih₁ c₁ c₂ hc₁ hc₂, ih₂ c₁ c₂ hc₁ hc₂, ih₃ c₁ c₂ hc₁ hc₂]

/-- Composing two shifts at the same cutoff adds their displacements. -/
theorem shift_add {L : Type u} (d₁ d₂ c : ℕ) (t : Term L) :
    shift d₂ c (shift d₁ c t) = shift (d₁ + d₂) c t :=
  shift_shift d₁ d₂ c c le_rfl (Nat.le_add_right c d₁) t

/-- Commutativity of shifts with ordered cutoffs. -/
theorem shift_shift_comm {L : Type u} (d₁ d₂ c₁ c₂ : ℕ) (hc : c₁ ≤ c₂) (t : Term L) :
    shift d₂ (c₂ + d₁) (shift d₁ c₁ t) = shift d₁ c₁ (shift d₂ c₂ t) := by
  induction t generalizing c₁ c₂ with
  | var idx =>
      by_cases h₁ : idx < c₁
      · have h₂ : idx < c₂ := by omega
        have h₃ : idx < c₂ + d₁ := by omega
        simp [h₁, h₂, h₃]
      · by_cases h₂ : idx < c₂
        · have h₃ : idx + d₁ < c₂ + d₁ := by omega
          simp [h₁, h₂, h₃]
        · have h₃ : ¬ idx + d₁ < c₂ + d₁ := by omega
          have h₄ : ¬ idx + d₂ < c₁ := by omega
          simp only [shift_var, h₁, h₂, h₃, h₄, ↓reduceIte]
          congr 1
          omega
  | tt | ff | natLit => rfl
  | lam _ body ih =>
      simp only [shift_lam]
      congr 1
      have h := ih (c₁ + 1) (c₂ + 1) (by omega)
      simpa [Nat.add_right_comm] using h
  | app fn arg ih₁ ih₂ => simp [ih₁ c₁ c₂ hc, ih₂ c₁ c₂ hc]
  | pair t₁ t₂ ih₁ ih₂ => simp [ih₁ c₁ c₂ hc, ih₂ c₁ c₂ hc]
  | fst t ih | snd t ih | box _ t ih | unbox t ih => simp [ih c₁ c₂ hc]
  | ite cnd thn els ih₁ ih₂ ih₃ => simp [ih₁ c₁ c₂ hc, ih₂ c₁ c₂ hc, ih₃ c₁ c₂ hc]

/-- Substituting at index `k` after shifting upward by `d + 1` at `c ≤ k ≤ c + d` cancels one
unit of shift. -/
theorem subst_shift_cancel_of_le {L : Type u} (k d c : ℕ) (s t : Term L)
    (hc₁ : c ≤ k) (hc₂ : k ≤ c + d) :
    subst k s (shift (d + 1) c t) = shift d c t := by
  induction t generalizing k c with
  | var idx =>
      by_cases h : idx < c
      · have hlt : idx < k := by omega
        simp [h, hlt]
      · have hlt : ¬ idx + (d + 1) < k := by omega
        have hne : idx + (d + 1) ≠ k := by omega
        simp only [shift_var, subst_var, h, hlt, hne, ↓reduceIte]
        congr 1
  | tt | ff | natLit => rfl
  | lam _ body ih =>
      simp only [shift_lam, subst_lam]
      congr 1
      exact ih (k + 1) (c + 1) (by omega) (by omega)
  | app fn arg ih₁ ih₂ => simp [ih₁ k c hc₁ hc₂, ih₂ k c hc₁ hc₂]
  | pair t₁ t₂ ih₁ ih₂ => simp [ih₁ k c hc₁ hc₂, ih₂ k c hc₁ hc₂]
  | fst t ih | snd t ih | box _ t ih | unbox t ih => simp [ih k c hc₁ hc₂]
  | ite cnd thn els ih₁ ih₂ ih₃ =>
      simp [ih₁ k c hc₁ hc₂, ih₂ k c hc₁ hc₂, ih₃ k c hc₁ hc₂]

/-- Substituting at index `k` immediately cancels a unit shift at cutoff `k`. -/
@[simp]
theorem subst_shift_cancel {L : Type u} (k : ℕ) (s t : Term L) :
    subst k s (shift 1 k t) = t := by
  simpa using subst_shift_cancel_of_le k 0 k s t le_rfl le_rfl

/-- Shifting preserves and reflects the syntactic value predicate. -/
@[simp]
theorem isValue_shift {L : Type u} (d c : ℕ) (t : Term L) :
    IsValue (shift d c t) ↔ IsValue t := by
  induction t generalizing c with
  | var idx =>
      simp only [shift_var]
      split_ifs <;> simp
  | tt | ff | natLit => simp
  | lam => simp
  | app => simp
  | pair t₁ t₂ ih₁ ih₂ => simp [ih₁ c, ih₂ c]
  | fst | snd | ite | unbox => simp
  | box grade body ih => simp [ih c]

/-- Substitution preserves the syntactic value predicate. -/
theorem isValue_subst {L : Type u} {k : ℕ} {s t : Term L} (ht : IsValue t) :
    IsValue (subst k s t) := by
  induction t generalizing k with
  | var => cases ht
  | tt => simp
  | ff => simp
  | natLit => simp
  | lam => simp
  | app => cases ht
  | pair t₁ t₂ ih₁ ih₂ =>
      simp only [isValue_pair_iff, subst_pair] at ht ⊢
      exact ⟨ih₁ ht.1, ih₂ ht.2⟩
  | fst | snd | ite | unbox => cases ht
  | box grade body ih =>
      simp only [isValue_box_iff, subst_box] at ht ⊢
      exact ih ht

end DeBruijn

section Typing

/-- Subtyping relation induced solely by the `(Monotone)` rule on the outermost graded box
modality. -/
inductive BoxMono {L : Type u} [LE L] : Ty L → Ty L → Prop where
  /-- Reflexivity on any type. -/
  | refl (A : Ty L) : BoxMono A A
  /-- Increasing the grade on an outermost `Ty.box` constructor. -/
  | box {s₁ s₂ : L} (A : Ty L) : s₁ ≤ s₂ → BoxMono (.box s₁ A) (.box s₂ A)

/-- Transitivity of `BoxMono` when `L` is preordered. -/
theorem BoxMono.trans {L : Type u} [Preorder L] {A B C : Ty L}
    (h₁ : BoxMono A B) (h₂ : BoxMono B C) : BoxMono A C := by
  cases h₁ with
  | refl => exact h₂
  | box A' hs₁ =>
      cases h₂ with
      | refl => exact .box A' hs₁
      | box _ hs₂ => exact .box A' (hs₁.trans hs₂)

/-- `BoxMono A .bool` holds if and only if `A = .bool`. -/
@[simp]
theorem boxMono_bool_iff {L : Type u} [LE L] {A : Ty L} :
    BoxMono A .bool ↔ A = .bool :=
  ⟨fun h => by cases h; rfl, fun h => h ▸ .refl .bool⟩

/-- `BoxMono A .nat` holds if and only if `A = .nat`. -/
@[simp]
theorem boxMono_nat_iff {L : Type u} [LE L] {A : Ty L} :
    BoxMono A .nat ↔ A = .nat :=
  ⟨fun h => by cases h; rfl, fun h => h ▸ .refl .nat⟩

/-- `BoxMono A (.prod B C)` holds if and only if `A = .prod B C`. -/
@[simp]
theorem boxMono_prod_iff {L : Type u} [LE L] {A B C : Ty L} :
    BoxMono A (.prod B C) ↔ A = .prod B C :=
  ⟨fun h => by cases h; rfl, fun h => h ▸ .refl (.prod B C)⟩

/-- `BoxMono A (.arr B C)` holds if and only if `A = .arr B C`. -/
@[simp]
theorem boxMono_arr_iff {L : Type u} [LE L] {A B C : Ty L} :
    BoxMono A (.arr B C) ↔ A = .arr B C :=
  ⟨fun h => by cases h; rfl, fun h => h ▸ .refl (.arr B C)⟩

/-- `BoxMono A (.box s₂ B)` holds if and only if `A = .box s₁ B` with `s₁ ≤ s₂`. -/
@[simp]
theorem boxMono_box_iff {L : Type u} [Preorder L] {A B : Ty L} {s₂ : L} :
    BoxMono A (.box s₂ B) ↔ ∃ s₁, A = .box s₁ B ∧ s₁ ≤ s₂ := by
  constructor
  · intro h
    cases h with
    | refl => exact ⟨s₂, rfl, le_rfl⟩
    | box _ hs => exact ⟨_, rfl, hs⟩
  · rintro ⟨s₁, rfl, hs⟩
    exact .box B hs

/-- `BoxMono` reflects first-order types. -/
theorem BoxMono.isFirstOrder {L : Type u} [LE L] {A B : Ty L}
    (hm : BoxMono A B) (hB : B.IsFirstOrder) : A.IsFirstOrder := by
  cases hm with
  | refl => exact hB
  | box C _ =>
      simp only [Ty.isFirstOrder_box_iff] at hB ⊢
      exact hB

/-- Typing judgment `Γ ⊢_{r; b} t : A` from the paper's core typing rules extended with
Boolean/natural literals (bound `⊥`) and product projections (bound `b + δ.projCost`). -/
inductive HasType {L : Type u} [ResourceLattice L] (δ : CostParams L) :
    List (Ty L) → L → L → Term L → Ty L → Prop where
  /-- Variable lookup with bound `⊥`. -/
  | var {Γ : List (Ty L)} {r : L} {idx : ℕ} {A : Ty L} :
      Γ[idx]? = some A → HasType δ Γ r ⊥ (.var idx) A
  /-- Boolean true literal with bound `⊥`. -/
  | tt {Γ : List (Ty L)} {r : L} :
      HasType δ Γ r ⊥ .tt .bool
  /-- Boolean false literal with bound `⊥`. -/
  | ff {Γ : List (Ty L)} {r : L} :
      HasType δ Γ r ⊥ .ff .bool
  /-- Natural-number literal with bound `⊥`. -/
  | natLit {Γ : List (Ty L)} {r : L} (n : ℕ) :
      HasType δ Γ r ⊥ (.natLit n) .nat
  /-- Lambda abstraction carrying the latent body bound `b`. -/
  | lam {Γ : List (Ty L)} {r b : L} {A B : Ty L} {body : Term L} :
      HasType δ (A :: Γ) r b body B → HasType δ Γ r b (.lam A body) (.arr A B)
  /-- Function application charging `b_f + b_a + δ.appCost`. -/
  | app {Γ : List (Ty L)} {r b_f b_a : L} {f a : Term L} {A B : Ty L} :
      HasType δ Γ r b_f f (.arr A B) → HasType δ Γ r b_a a A →
      HasType δ Γ r (b_f + b_a + δ.appCost) (.app f a) B
  /-- Pair construction charging `b₁ + b₂`. -/
  | pair {Γ : List (Ty L)} {r b₁ b₂ : L} {t₁ t₂ : Term L} {A B : Ty L} :
      HasType δ Γ r b₁ t₁ A → HasType δ Γ r b₂ t₂ B →
      HasType δ Γ r (b₁ + b₂) (.pair t₁ t₂) (.prod A B)
  /-- First projection charging `b + δ.projCost`. -/
  | fst {Γ : List (Ty L)} {r b : L} {t : Term L} {A B : Ty L} :
      HasType δ Γ r b t (.prod A B) → HasType δ Γ r (b + δ.projCost) (.fst t) A
  /-- Second projection charging `b + δ.projCost`. -/
  | snd {Γ : List (Ty L)} {r b : L} {t : Term L} {A B : Ty L} :
      HasType δ Γ r b t (.prod A B) → HasType δ Γ r (b + δ.projCost) (.snd t) B
  /-- Conditional branching charging `b_c + (b_t ⊔ b_f) + δ.ifCost`. -/
  | ite {Γ : List (Ty L)} {r b_c b_t b_f : L} {cnd thn els : Term L} {A : Ty L} :
      HasType δ Γ r b_c cnd .bool → HasType δ Γ r b_t thn A → HasType δ Γ r b_f els A →
      HasType δ Γ r (b_c + (b_t ⊔ b_f) + δ.ifCost) (.ite cnd thn els) A
  /-- Graded feasibility box requiring `b ≤ s`. -/
  | box {Γ : List (Ty L)} {r b s : L} {t : Term L} {A : Ty L} :
      HasType δ Γ r b t A → b ≤ s → HasType δ Γ r b (.box s t) (.box s A)
  /-- Unboxing operator charging `b + δ.unboxCost`. -/
  | unbox {Γ : List (Ty L)} {r b s : L} {t : Term L} {A : Ty L} :
      HasType δ Γ r b t (.box s A) → HasType δ Γ r (b + δ.unboxCost) (.unbox t) A
  /-- Grade monotonicity on `Ty.box`. -/
  | monotone {Γ : List (Ty L)} {r b s₁ s₂ : L} {t : Term L} {A : Ty L} :
      HasType δ Γ r b t (.box s₁ A) → s₁ ≤ s₂ → HasType δ Γ r b t (.box s₂ A)

/-- Budget-checked typing judgment: `HasType δ Γ r b t A` together with the side condition
`b ≤ r`. -/
def HasTypeWithin {L : Type u} [ResourceLattice L] (δ : CostParams L)
    (Γ : List (Ty L)) (r b : L) (t : Term L) (A : Ty L) : Prop :=
  HasType δ Γ r b t A ∧ b ≤ r

/-- Unfolding lemma for `HasTypeWithin`. -/
theorem hasTypeWithin_def {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {Γ : List (Ty L)} {r b : L} {t : Term L} {A : Ty L} :
    HasTypeWithin δ Γ r b t A = (HasType δ Γ r b t A ∧ b ≤ r) :=
  rfl

/-- Characterization of `HasTypeWithin`. -/
@[simp]
theorem hasTypeWithin_iff {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {Γ : List (Ty L)} {r b : L} {t : Term L} {A : Ty L} :
    HasTypeWithin δ Γ r b t A ↔ HasType δ Γ r b t A ∧ b ≤ r :=
  Iff.rfl

/-- Applying `BoxMono` preserves typing derivations. -/
theorem hasType_of_boxMono {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {Γ : List (Ty L)} {r b : L} {t : Term L} {A B : Ty L}
    (ht : HasType δ Γ r b t A) (hm : BoxMono A B) : HasType δ Γ r b t B := by
  cases hm with
  | refl => exact ht
  | box _ hs => exact .monotone ht hs

/-- Inversion for variable typing up to `BoxMono`. -/
theorem hasType_var_inv {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {Γ : List (Ty L)} {r b : L} {idx : ℕ} {T : Ty L}
    (h : HasType δ Γ r b (.var idx) T) :
    b = ⊥ ∧ ∃ A, Γ[idx]? = some A ∧ BoxMono A T := by
  generalize hu : Term.var idx = u at h
  induction h with
  | var hget =>
      cases hu
      exact ⟨rfl, _, hget, .refl _⟩
  | monotone _ hs ih =>
      obtain ⟨hb, A₀, hget, hm⟩ := ih hu
      exact ⟨hb, A₀, hget, hm.trans (.box _ hs)⟩
  | _ => cases hu

/-- Inversion for `.tt`. -/
theorem hasType_tt_inv {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {Γ : List (Ty L)} {r b : L} {T : Ty L}
    (h : HasType δ Γ r b .tt T) : T = .bool ∧ b = ⊥ := by
  generalize hu : (Term.tt : Term L) = u at h
  induction h with
  | tt =>
      cases hu
      exact ⟨rfl, rfl⟩
  | monotone _ _ ih =>
      obtain ⟨hEq, _⟩ := ih hu
      cases hEq
  | _ => cases hu

/-- Inversion for `.ff`. -/
theorem hasType_ff_inv {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {Γ : List (Ty L)} {r b : L} {T : Ty L}
    (h : HasType δ Γ r b .ff T) : T = .bool ∧ b = ⊥ := by
  generalize hu : (Term.ff : Term L) = u at h
  induction h with
  | ff =>
      cases hu
      exact ⟨rfl, rfl⟩
  | monotone _ _ ih =>
      obtain ⟨hEq, _⟩ := ih hu
      cases hEq
  | _ => cases hu

/-- Inversion for natural-number literals. -/
theorem hasType_natLit_inv {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {Γ : List (Ty L)} {r b : L} {n : ℕ} {T : Ty L}
    (h : HasType δ Γ r b (.natLit n) T) : T = .nat ∧ b = ⊥ := by
  generalize hu : (Term.natLit n : Term L) = u at h
  induction h with
  | natLit =>
      cases hu
      exact ⟨rfl, rfl⟩
  | monotone _ _ ih =>
      obtain ⟨hEq, _⟩ := ih hu
      cases hEq
  | _ => cases hu

/-- Inversion for lambda abstractions. -/
theorem hasType_lam_inv {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {Γ : List (Ty L)} {r b : L} {dom : Ty L} {body : Term L} {T : Ty L}
    (h : HasType δ Γ r b (.lam dom body) T) :
    ∃ cod, T = .arr dom cod ∧ HasType δ (dom :: Γ) r b body cod := by
  generalize hu : Term.lam dom body = u at h
  induction h with
  | lam hbody =>
      cases hu
      exact ⟨_, rfl, hbody⟩
  | monotone _ _ ih =>
      obtain ⟨_, hEq, _⟩ := ih hu
      cases hEq
  | _ => cases hu

/-- Inversion for function application up to `BoxMono`. -/
theorem hasType_app_inv {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {Γ : List (Ty L)} {r b : L} {f a : Term L} {T : Ty L}
    (h : HasType δ Γ r b (.app f a) T) :
    ∃ A B₀ b_f b_a, BoxMono B₀ T ∧ b = b_f + b_a + δ.appCost ∧
      HasType δ Γ r b_f f (.arr A B₀) ∧ HasType δ Γ r b_a a A := by
  generalize hu : Term.app f a = u at h
  induction h with
  | app hf ha =>
      cases hu
      exact ⟨_, _, _, _, .refl _, rfl, hf, ha⟩
  | monotone _ hs ih =>
      obtain ⟨A, B₀, b_f, b_a, hm, hb, hf, ha⟩ := ih hu
      exact ⟨A, B₀, b_f, b_a, hm.trans (.box _ hs), hb, hf, ha⟩
  | _ => cases hu

/-- Inversion for pairs. -/
theorem hasType_pair_inv {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {Γ : List (Ty L)} {r b : L} {t₁ t₂ : Term L} {T : Ty L}
    (h : HasType δ Γ r b (.pair t₁ t₂) T) :
    ∃ A B b₁ b₂, T = .prod A B ∧ b = b₁ + b₂ ∧
      HasType δ Γ r b₁ t₁ A ∧ HasType δ Γ r b₂ t₂ B := by
  generalize hu : Term.pair t₁ t₂ = u at h
  induction h with
  | pair h₁ h₂ =>
      cases hu
      exact ⟨_, _, _, _, rfl, rfl, h₁, h₂⟩
  | monotone _ _ ih =>
      obtain ⟨_, _, _, _, hEq, _⟩ := ih hu
      cases hEq
  | _ => cases hu

/-- Inversion for first projection up to `BoxMono`. -/
theorem hasType_fst_inv {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {Γ : List (Ty L)} {r b : L} {t : Term L} {T : Ty L}
    (h : HasType δ Γ r b (.fst t) T) :
    ∃ A₀ B b₀, BoxMono A₀ T ∧ b = b₀ + δ.projCost ∧ HasType δ Γ r b₀ t (.prod A₀ B) := by
  generalize hu : Term.fst t = u at h
  induction h with
  | fst ht =>
      cases hu
      exact ⟨_, _, _, .refl _, rfl, ht⟩
  | monotone _ hs ih =>
      obtain ⟨A₀, B, b₀, hm, hb, ht⟩ := ih hu
      exact ⟨A₀, B, b₀, hm.trans (.box _ hs), hb, ht⟩
  | _ => cases hu

/-- Inversion for second projection up to `BoxMono`. -/
theorem hasType_snd_inv {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {Γ : List (Ty L)} {r b : L} {t : Term L} {T : Ty L}
    (h : HasType δ Γ r b (.snd t) T) :
    ∃ A B₀ b₀, BoxMono B₀ T ∧ b = b₀ + δ.projCost ∧ HasType δ Γ r b₀ t (.prod A B₀) := by
  generalize hu : Term.snd t = u at h
  induction h with
  | snd ht =>
      cases hu
      exact ⟨_, _, _, .refl _, rfl, ht⟩
  | monotone _ hs ih =>
      obtain ⟨A, B₀, b₀, hm, hb, ht⟩ := ih hu
      exact ⟨A, B₀, b₀, hm.trans (.box _ hs), hb, ht⟩
  | _ => cases hu

/-- Inversion for conditionals up to `BoxMono`. -/
theorem hasType_ite_inv {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {Γ : List (Ty L)} {r b : L} {cnd thn els : Term L} {T : Ty L}
    (h : HasType δ Γ r b (.ite cnd thn els) T) :
    ∃ A₀ b_c b_t b_f, BoxMono A₀ T ∧ b = b_c + (b_t ⊔ b_f) + δ.ifCost ∧
      HasType δ Γ r b_c cnd .bool ∧ HasType δ Γ r b_t thn A₀ ∧ HasType δ Γ r b_f els A₀ := by
  generalize hu : Term.ite cnd thn els = u at h
  induction h with
  | ite hc ht he =>
      cases hu
      exact ⟨_, _, _, _, .refl _, rfl, hc, ht, he⟩
  | monotone _ hs ih =>
      obtain ⟨A₀, b_c, b_t, b_f, hm, hb, hc, ht, he⟩ := ih hu
      exact ⟨A₀, b_c, b_t, b_f, hm.trans (.box _ hs), hb, hc, ht, he⟩
  | _ => cases hu

/-- Inversion for graded box introduction, accounting for subsequent `(Monotone)` steps. -/
theorem hasType_box_inv {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {Γ : List (Ty L)} {r b grade : L} {body : Term L} {T : Ty L}
    (h : HasType δ Γ r b (.box grade body) T) :
    ∃ s A, T = .box s A ∧ grade ≤ s ∧ b ≤ grade ∧ HasType δ Γ r b body A := by
  generalize hu : Term.box grade body = u at h
  induction h with
  | box hbody hbs =>
      cases hu
      exact ⟨_, _, rfl, le_rfl, hbs, hbody⟩
  | monotone _ hs ih =>
      obtain ⟨s₁, A₀, hEq, hgs, hbs, hbody⟩ := ih hu
      cases hEq
      exact ⟨_, _, rfl, hgs.trans hs, hbs, hbody⟩
  | _ => cases hu

/-- Inversion for unboxing up to `BoxMono`. -/
theorem hasType_unbox_inv {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {Γ : List (Ty L)} {r b : L} {body : Term L} {T : Ty L}
    (h : HasType δ Γ r b (.unbox body) T) :
    ∃ A₀ s b₀, BoxMono A₀ T ∧ b = b₀ + δ.unboxCost ∧ HasType δ Γ r b₀ body (.box s A₀) := by
  generalize hu : Term.unbox body = u at h
  induction h with
  | unbox hbody =>
      cases hu
      exact ⟨_, _, _, .refl _, rfl, hbody⟩
  | monotone _ hs ih =>
      obtain ⟨A₀, s, b₀, hm, hb, hbody⟩ := ih hu
      exact ⟨A₀, s, b₀, hm.trans (.box _ hs), hb, hbody⟩
  | _ => cases hu

/-- Internal insertion weakening lemma for contexts `Γ₁ ++ Γ₂`. -/
private theorem hasType_insert_aux {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {Γ : List (Ty L)} {r b : L} {t : Term L} {A : Ty L}
    (ht : HasType δ Γ r b t A) :
    ∀ (Γ₁ Γ₂ : List (Ty L)) (C : Ty L),
      Γ = Γ₁ ++ Γ₂ → HasType δ (Γ₁ ++ C :: Γ₂) r b (shift 1 Γ₁.length t) A := by
  induction ht with
  | @var Γ' r' idx A' hget =>
      rintro Γ₁ Γ₂ C rfl
      simp only [shift_var]
      split_ifs with hlt
      · exact .var (by rw [List.getElem?_append_left hlt] at hget ⊢; exact hget)
      · exact .var (by
          have hle : Γ₁.length ≤ idx := Nat.le_of_not_lt hlt
          rw [List.getElem?_append_right hle] at hget
          rw [List.getElem?_append_right (by omega)]
          have hsub : idx + 1 - Γ₁.length = (idx - Γ₁.length) + 1 := by omega
          rw [hsub, List.getElem?_cons_succ]
          exact hget)
  | tt => rintro _ _ _ rfl; exact .tt
  | ff => rintro _ _ _ rfl; exact .ff
  | natLit n => rintro _ _ _ rfl; exact .natLit n
  | lam _ ih => rintro _ _ C rfl; exact .lam (ih (_ :: _) _ C rfl)
  | app _ _ ihf iha => rintro Γ₁ Γ₂ C rfl; exact .app (ihf Γ₁ Γ₂ C rfl) (iha Γ₁ Γ₂ C rfl)
  | pair _ _ ih₁ ih₂ => rintro Γ₁ Γ₂ C rfl; exact .pair (ih₁ Γ₁ Γ₂ C rfl) (ih₂ Γ₁ Γ₂ C rfl)
  | fst _ ih => rintro Γ₁ Γ₂ C rfl; exact .fst (ih Γ₁ Γ₂ C rfl)
  | snd _ ih => rintro Γ₁ Γ₂ C rfl; exact .snd (ih Γ₁ Γ₂ C rfl)
  | ite _ _ _ ihc iht ihe =>
      rintro Γ₁ Γ₂ C rfl; exact .ite (ihc Γ₁ Γ₂ C rfl) (iht Γ₁ Γ₂ C rfl) (ihe Γ₁ Γ₂ C rfl)
  | box _ hbs ih => rintro Γ₁ Γ₂ C rfl; exact .box (ih Γ₁ Γ₂ C rfl) hbs
  | unbox _ ih => rintro Γ₁ Γ₂ C rfl; exact .unbox (ih Γ₁ Γ₂ C rfl)
  | monotone _ hs ih => rintro Γ₁ Γ₂ C rfl; exact .monotone (ih Γ₁ Γ₂ C rfl) hs

/-- Context insertion weakening: inserting `C` between `Γ₁` and `Γ₂` shifts free variables
above `Γ₁.length` by `1` while preserving type and bound. -/
theorem HasType.insert {L : Type u} [ResourceLattice L] {δ : CostParams L}
    (Γ₁ Γ₂ : List (Ty L)) (C : Ty L) {r b : L} {t : Term L} {A : Ty L}
    (ht : HasType δ (Γ₁ ++ Γ₂) r b t A) :
    HasType δ (Γ₁ ++ C :: Γ₂) r b (shift 1 Γ₁.length t) A :=
  hasType_insert_aux ht Γ₁ Γ₂ C rfl

/-- Single-binder context weakening at the head of `Γ`. -/
theorem HasType.weaken {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {Γ : List (Ty L)} (C : Ty L) {r b : L} {t : Term L} {A : Ty L}
    (ht : HasType δ Γ r b t A) : HasType δ (C :: Γ) r b (shift 1 0 t) A :=
  HasType.insert [] Γ C ht

/-- Multi-binder context weakening prepending `Δ` to `Γ` and shifting `t` by `Δ.length`. -/
theorem HasType.shift {L : Type u} [ResourceLattice L] {δ : CostParams L}
    (Δ : List (Ty L)) {Γ : List (Ty L)} {r b : L} {t : Term L} {A : Ty L}
    (ht : HasType δ Γ r b t A) :
    HasType δ (Δ ++ Γ) r b (Papers.arxiv_2512_06952.shift Δ.length 0 t) A := by
  induction Δ with
  | nil => simpa using ht
  | cons C Δ' ih =>
      have hw := HasType.weaken C ih
      have hadd := shift_add Δ'.length 1 0 t
      simpa [hadd] using hw

/-- Context weakening by appending `Δ` at the tail of `Γ` (no shifting needed). -/
theorem HasType.weaken_append {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {Γ Δ : List (Ty L)} {r b : L} {t : Term L} {A : Ty L}
    (ht : HasType δ Γ r b t A) : HasType δ (Γ ++ Δ) r b t A := by
  induction ht generalizing Δ with
  | @var Γ' r' idx' A' hget =>
      apply HasType.var
      have hlt : idx' < Γ'.length := by
        by_contra hge
        have hnone : Γ'[idx']? = none := List.getElem?_eq_none (Nat.le_of_not_lt hge)
        rw [hnone] at hget
        cases hget
      rwa [List.getElem?_append_left hlt]
  | tt => exact .tt
  | ff => exact .ff
  | natLit n => exact .natLit n
  | lam _ ih => exact .lam (ih (Δ := Δ))
  | app _ _ ihf iha => exact .app (ihf (Δ := Δ)) (iha (Δ := Δ))
  | pair _ _ ih₁ ih₂ => exact .pair (ih₁ (Δ := Δ)) (ih₂ (Δ := Δ))
  | fst _ ih => exact .fst (ih (Δ := Δ))
  | snd _ ih => exact .snd (ih (Δ := Δ))
  | ite _ _ _ ihc iht ihe => exact .ite (ihc (Δ := Δ)) (iht (Δ := Δ)) (ihe (Δ := Δ))
  | box _ hbs ih => exact .box (ih (Δ := Δ)) hbs
  | unbox _ ih => exact .unbox (ih (Δ := Δ))
  | monotone _ hs ih => exact .monotone (ih (Δ := Δ)) hs

/-- Budget parametricity for `HasType`: any typing derivation at budget `r₁` yields a
derivation of the exact same term, type, and synthesized bound `b` at any budget `r₂`. -/
theorem hasType_rebudget {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {Γ : List (Ty L)} {r₁ r₂ b : L} {t : Term L} {A : Ty L}
    (ht : HasType δ Γ r₁ b t A) : HasType δ Γ r₂ b t A := by
  induction ht with
  | var hget => exact .var hget
  | tt => exact .tt
  | ff => exact .ff
  | natLit n => exact .natLit n
  | lam _ ih => exact .lam ih
  | app _ _ ihf iha => exact .app ihf iha
  | pair _ _ ih₁ ih₂ => exact .pair ih₁ ih₂
  | fst _ ih => exact .fst ih
  | snd _ ih => exact .snd ih
  | ite _ _ _ ihc iht ihe => exact .ite ihc iht ihe
  | box _ hbs ih => exact .box ih hbs
  | unbox _ ih => exact .unbox ih
  | monotone _ hs ih => exact .monotone ih hs

/-- Budget weakening for budget-checked judgments `HasTypeWithin`: increasing the resource
budget `r₁ ≤ r₂` preserves well-formed derivations `b ≤ r₁ ≤ r₂` and synthesized bounds. -/
theorem budget_weakening_within {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {Γ : List (Ty L)} {r₁ r₂ b : L} {t : Term L} {A : Ty L}
    (ht : HasTypeWithin δ Γ r₁ b t A) (hr : r₁ ≤ r₂) : HasTypeWithin δ Γ r₂ b t A :=
  ⟨hasType_rebudget ht.1, ht.2.trans hr⟩

/-- Generalized substitution lemma when the substituted term has synthesized bound `⊥`. -/
private theorem hasType_subst_of_bot_aux {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {Γ : List (Ty L)} {r b : L} {t : Term L} {B : Ty L}
    (ht : HasType δ Γ r b t B) :
    ∀ {Γ₁ Γ₂ : List (Ty L)} {v : Term L} {A : Ty L},
      Γ = Γ₁ ++ A :: Γ₂ → HasType δ Γ₂ r ⊥ v A →
      HasType δ (Γ₁ ++ Γ₂) r b (subst Γ₁.length v t) B := by
  induction ht with
  | @var Γ' r' idx B' hget =>
      rintro Γ₁ Γ₂ v A rfl hv
      simp only [subst_var]
      split_ifs with hlt heq
      · exact .var (by rw [List.getElem?_append_left hlt] at hget ⊢; exact hget)
      · subst heq
        rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero] at hget
        cases hget
        exact HasType.shift Γ₁ hv
      · exact .var (by
          have hgt : Γ₁.length < idx := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm heq)
          rw [List.getElem?_append_right (Nat.le_of_lt hgt)] at hget
          have hsub : idx - Γ₁.length = (idx - 1 - Γ₁.length) + 1 := by omega
          rw [hsub, List.getElem?_cons_succ] at hget
          rwa [List.getElem?_append_right (by omega)])
  | tt => rintro _ _ _ _ rfl _; exact .tt
  | ff => rintro _ _ _ _ rfl _; exact .ff
  | natLit n => rintro _ _ _ _ rfl _; exact .natLit n
  | lam _ ih => rintro _ _ _ _ rfl hv; exact .lam (ih (Γ₁ := _ :: _) rfl hv)
  | app _ _ ihf iha => rintro _ _ _ _ rfl hv; exact .app (ihf rfl hv) (iha rfl hv)
  | pair _ _ ih₁ ih₂ => rintro _ _ _ _ rfl hv; exact .pair (ih₁ rfl hv) (ih₂ rfl hv)
  | fst _ ih => rintro _ _ _ _ rfl hv; exact .fst (ih rfl hv)
  | snd _ ih => rintro _ _ _ _ rfl hv; exact .snd (ih rfl hv)
  | ite _ _ _ ihc iht ihe =>
      rintro _ _ _ _ rfl hv; exact .ite (ihc rfl hv) (iht rfl hv) (ihe rfl hv)
  | box _ hbs ih => rintro _ _ _ _ rfl hv; exact .box (ih rfl hv) hbs
  | unbox _ ih => rintro _ _ _ _ rfl hv; exact .unbox (ih rfl hv)
  | monotone _ hs ih => rintro _ _ _ _ rfl hv; exact .monotone (ih rfl hv) hs

/-- Sharp typing substitution theorem: substituting a value `v` whose synthesized bound is `⊥`
preserves typing and synthesized bounds exactly. -/
theorem typing_subst_of_bot {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {Γ : List (Ty L)} {r b : L} {t v : Term L} {A B : Ty L} :
    HasType δ (A :: Γ) r b t B → HasType δ Γ r ⊥ v A → IsValue v →
    HasType δ Γ r b (subst0 v t) B :=
  fun ht hv _ => hasType_subst_of_bot_aux ht (Γ₁ := []) rfl hv

/-- Every closed first-order value synthesizes the bottom resource bound `⊥`. -/
theorem hasType_isValue_bound_eq_bot_of_isFirstOrder {L : Type u} [ResourceLattice L]
    {δ : CostParams L} {r b : L} {v : Term L} {A : Ty L}
    (hv : IsValue v) (hfo : A.IsFirstOrder) (ht : HasType δ [] r b v A) : b = ⊥ := by
  induction hv generalizing A b with
  | tt => exact (hasType_tt_inv ht).2
  | ff => exact (hasType_ff_inv ht).2
  | natLit _ => exact (hasType_natLit_inv ht).2
  | lam dom body =>
      obtain ⟨cod, hEq, _⟩ := hasType_lam_inv ht
      subst hEq
      simp at hfo
  | pair hv₁ hv₂ ih₁ ih₂ =>
      obtain ⟨A₁, A₂, b₁, b₂, hEq, hb, ht₁, ht₂⟩ := hasType_pair_inv ht
      subst hEq
      simp only [Ty.isFirstOrder_prod_iff] at hfo
      rw [hb, ih₁ hfo.1 ht₁, ih₂ hfo.2 ht₂, add_bot]
  | box grade hv' ih =>
      obtain ⟨s, A', hEq, _, _, ht'⟩ := hasType_box_inv ht
      subst hEq
      simp only [Ty.isFirstOrder_box_iff] at hfo
      exact ih hfo ht'

end Typing

section OperationalSemantics

/-- Big-step call-by-value operational semantics `t ⇓ v ▷ k` for closed terms, recording the
syntactic value `v` and actual operational cost `k ∈ L`. -/
inductive Eval {L : Type u} [ResourceLattice L] (δ : CostParams L) :
    Term L → Term L → L → Prop where
  /-- Syntactic values evaluate to themselves with zero cost `⊥`. -/
  | val {v : Term L} : IsValue v → Eval δ v v ⊥
  /-- Pair evaluation evaluates both components sequentially and sums their costs. -/
  | pair {t₁ t₂ v₁ v₂ : Term L} {k₁ k₂ : L} :
      Eval δ t₁ v₁ k₁ → Eval δ t₂ v₂ k₂ → Eval δ (.pair t₁ t₂) (.pair v₁ v₂) (k₁ + k₂)
  /-- First projection evaluates its argument to a pair and charges `δ.projCost`. -/
  | fst {t v₁ v₂ : Term L} {k : L} :
      Eval δ t (.pair v₁ v₂) k → Eval δ (.fst t) v₁ (k + δ.projCost)
  /-- Second projection evaluates its argument to a pair and charges `δ.projCost`. -/
  | snd {t v₁ v₂ : Term L} {k : L} :
      Eval δ t (.pair v₁ v₂) k → Eval δ (.snd t) v₂ (k + δ.projCost)
  /-- True branch of conditional evaluation charges `k_c + k_t + δ.ifCost`. -/
  | iteT {cnd thn els v : Term L} {k_c k_t : L} :
      Eval δ cnd .tt k_c → Eval δ thn v k_t → Eval δ (.ite cnd thn els) v (k_c + k_t + δ.ifCost)
  /-- False branch of conditional evaluation charges `k_c + k_u + δ.ifCost`. -/
  | iteF {cnd thn els v : Term L} {k_c k_u : L} :
      Eval δ cnd .ff k_c → Eval δ els v k_u → Eval δ (.ite cnd thn els) v (k_c + k_u + δ.ifCost)
  /-- Function application evaluates function, argument, and substituted body, charging
  `k_f + k_a + δ.appCost + k_b`. -/
  | app {f a : Term L} {dom : Ty L} {body v w : Term L} {k_f k_a k_b : L} :
      Eval δ f (.lam dom body) k_f → Eval δ a v k_a → Eval δ (subst0 v body) w k_b →
      Eval δ (.app f a) w (k_f + k_a + δ.appCost + k_b)
  /-- Box evaluation evaluates its inner term with unchanged cost. -/
  | box {s : L} {t v : Term L} {k : L} :
      Eval δ t v k → Eval δ (.box s t) (.box s v) k
  /-- Unboxing evaluates its argument to a boxed value and charges `δ.unboxCost`. -/
  | unbox {s : L} {t v : Term L} {k : L} :
      Eval δ t (.box s v) k → Eval δ (.unbox t) v (k + δ.unboxCost)

/-- Any evaluation of a syntactic value yields the value itself with cost `⊥`. -/
theorem eval_of_isValue {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {t v : Term L} {k : L} (ht : IsValue t) (he : Eval δ t v k) : v = t ∧ k = ⊥ := by
  induction he with
  | val => exact ⟨rfl, rfl⟩
  | pair h₁ h₂ ih₁ ih₂ =>
      simp only [isValue_pair_iff] at ht
      obtain ⟨rfl, rfl⟩ := ih₁ ht.1
      obtain ⟨rfl, rfl⟩ := ih₂ ht.2
      exact ⟨rfl, add_bot ⊥⟩
  | fst => simp at ht
  | snd => simp at ht
  | iteT => simp at ht
  | iteF => simp at ht
  | app => simp at ht
  | box _ ih =>
      simp only [isValue_box_iff] at ht
      obtain ⟨rfl, rfl⟩ := ih ht
      exact ⟨rfl, rfl⟩
  | unbox => simp at ht

/-- Every result of big-step evaluation is a syntactic value. -/
theorem eval_isValue {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {t v : Term L} {k : L} (he : Eval δ t v k) : IsValue v := by
  induction he with
  | val hv => exact hv
  | pair _ _ ih₁ ih₂ => exact .pair ih₁ ih₂
  | fst _ ih => exact (isValue_pair_iff _ _ |>.mp ih).1
  | snd _ ih => exact (isValue_pair_iff _ _ |>.mp ih).2
  | iteT _ _ _ ih => exact ih
  | iteF _ _ _ ih => exact ih
  | app _ _ _ _ _ ih => exact ih
  | box _ ih => exact .box _ ih
  | unbox _ ih => exact (isValue_box_iff _ _ |>.mp ih)

/-- Determinism of big-step operational semantics: both the resulting value and the operational
cost are uniquely determined by the term. -/
theorem determinism {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {t v₁ v₂ : Term L} {k₁ k₂ : L}
    (h₁ : Eval δ t v₁ k₁) (h₂ : Eval δ t v₂ k₂) : v₁ = v₂ ∧ k₁ = k₂ := by
  induction h₁ generalizing v₂ k₂ with
  | val hv =>
      obtain ⟨rfl, rfl⟩ := eval_of_isValue hv h₂
      exact ⟨rfl, rfl⟩
  | pair h₁a h₁b iha ihb =>
      cases h₂ with
      | val hv =>
          obtain ⟨hval, hcost⟩ := eval_of_isValue hv (.pair h₁a h₁b)
          exact ⟨hval, hcost⟩
      | pair h₂a h₂b =>
          obtain ⟨rfl, rfl⟩ := iha h₂a
          obtain ⟨rfl, rfl⟩ := ihb h₂b
          exact ⟨rfl, rfl⟩
  | fst h₁' ih =>
      cases h₂ with
      | val hv => simp at hv
      | fst h₂' =>
          obtain ⟨hEq, rfl⟩ := ih h₂'
          cases hEq
          exact ⟨rfl, rfl⟩
  | snd h₁' ih =>
      cases h₂ with
      | val hv => simp at hv
      | snd h₂' =>
          obtain ⟨hEq, rfl⟩ := ih h₂'
          cases hEq
          exact ⟨rfl, rfl⟩
  | iteT h₁c h₁t ihc iht =>
      cases h₂ with
      | val hv => simp at hv
      | iteT h₂c h₂t =>
          obtain ⟨_, rfl⟩ := ihc h₂c
          obtain ⟨rfl, rfl⟩ := iht h₂t
          exact ⟨rfl, rfl⟩
      | iteF h₂c _ =>
          obtain ⟨hEq, _⟩ := ihc h₂c
          cases hEq
  | iteF h₁c h₁u ihc ihu =>
      cases h₂ with
      | val hv => simp at hv
      | iteT h₂c _ =>
          obtain ⟨hEq, _⟩ := ihc h₂c
          cases hEq
      | iteF h₂c h₂u =>
          obtain ⟨_, rfl⟩ := ihc h₂c
          obtain ⟨rfl, rfl⟩ := ihu h₂u
          exact ⟨rfl, rfl⟩
  | app h₁f h₁a h₁b ihf iha ihb =>
      cases h₂ with
      | val hv => simp at hv
      | app h₂f h₂a h₂b =>
          obtain ⟨hEqf, rfl⟩ := ihf h₂f
          cases hEqf
          obtain ⟨rfl, rfl⟩ := iha h₂a
          obtain ⟨rfl, rfl⟩ := ihb h₂b
          exact ⟨rfl, rfl⟩
  | box h₁' ih =>
      cases h₂ with
      | val hv =>
          obtain ⟨hval, hcost⟩ := eval_of_isValue hv (.box h₁')
          exact ⟨hval, hcost⟩
      | box h₂' =>
          obtain ⟨rfl, rfl⟩ := ih h₂'
          exact ⟨rfl, rfl⟩
  | unbox h₁' ih =>
      cases h₂ with
      | val hv => simp at hv
      | unbox h₂' =>
          obtain ⟨hEq, rfl⟩ := ih h₂'
          cases hEq
          exact ⟨rfl, rfl⟩

end OperationalSemantics

section Counterexamples

private theorem timeCostParams_appCost : timeCostParams.appCost = 1 := rfl

private theorem timeCostParams_ifCost : timeCostParams.ifCost = 1 := rfl

/-- Counterexample to the unguarded typing substitution lemma over `ℕ` with `timeCostParams`:
substituting a lambda value of latent cost `1` (`v = λ x : Bool. if x then tt else ff`) into
`t = x` does not preserve the variable's synthesized bound `0`. -/
theorem counterexample_typing_subst :
    HasType timeCostParams [.arr .bool .bool] 10 0 (.var 0) (.arr .bool .bool) ∧
      HasType timeCostParams [] 10 1 (.lam .bool (.ite (.var 0) .tt .ff)) (.arr .bool .bool) ∧
      IsValue (.lam .bool (.ite (.var 0) .tt .ff) : Term ℕ) ∧
      ¬ HasType timeCostParams [] 10 0
          (subst0 (.lam .bool (.ite (.var 0) .tt .ff)) (.var 0)) (.arr .bool .bool) := by
  refine ⟨.var rfl, ?_, .lam _ _, ?_⟩
  · have hite :
        HasType timeCostParams [.bool] 10 (0 + (0 ⊔ 0) + timeCostParams.ifCost)
          (.ite (.var 0) .tt .ff) .bool :=
      .ite (.var rfl) .tt .ff
    have hite' : HasType timeCostParams [.bool] 10 1 (.ite (.var 0) .tt .ff) .bool := by
      simpa [timeCostParams_ifCost, nat_bot_eq_zero] using hite
    exact .lam hite'
  · intro h
    simp only [subst0_def, subst_var, Nat.not_lt_zero, ↓reduceIte, shift_zero] at h
    obtain ⟨cod, _, hbody⟩ := hasType_lam_inv h
    obtain ⟨_, b_c, b_t, b_f, _, hb, _⟩ := hasType_ite_inv hbody
    rw [timeCostParams_ifCost] at hb
    omega

/-- Counterexample to the unguarded cost substitution lemma over `ℕ` with `timeCostParams`:
applying a variable `t = x tt` has synthesized bound `1`, whereas substituting
`v = λ x : Bool. if x then tt else ff` (bound `1`) yields operational cost `2 > 1`. -/
theorem counterexample_cost_subst :
    HasType timeCostParams [.arr .bool .bool] 10 1 (.app (.var 0) .tt) .bool ∧
      HasType timeCostParams [] 10 1 (.lam .bool (.ite (.var 0) .tt .ff)) (.arr .bool .bool) ∧
      IsValue (.lam .bool (.ite (.var 0) .tt .ff) : Term ℕ) ∧
      ∀ w k, Eval timeCostParams
          (subst0 (.lam .bool (.ite (.var 0) .tt .ff)) (.app (.var 0) .tt)) w k → ¬ (k ≤ 1) := by
  refine ⟨?_, ?_, .lam _ _, ?_⟩
  · have happ :
        HasType timeCostParams [.arr .bool .bool] 10 (0 + 0 + timeCostParams.appCost)
          (.app (.var 0) .tt) .bool :=
      .app (.var rfl) .tt
    simpa [timeCostParams_appCost, nat_bot_eq_zero] using happ
  · have hite :
        HasType timeCostParams [.bool] 10 (0 + (0 ⊔ 0) + timeCostParams.ifCost)
          (.ite (.var 0) .tt .ff) .bool :=
      .ite (.var rfl) .tt .ff
    have hite' : HasType timeCostParams [.bool] 10 1 (.ite (.var 0) .tt .ff) .bool := by
      simpa [timeCostParams_ifCost, nat_bot_eq_zero] using hite
    exact .lam hite'
  · intro w k hk
    have hv : IsValue (.lam .bool (.ite (.var 0) .tt .ff) : Term ℕ) := .lam _ _
    have hev :
        Eval timeCostParams
          (subst0 (.lam .bool (.ite (.var 0) .tt .ff)) (.app (.var 0) .tt)) .tt 2 := by
      simp only [subst0_def, subst_app, subst_var, Nat.not_lt_zero, ↓reduceIte, shift_zero,
        subst_tt]
      have hbody : Eval timeCostParams (subst0 .tt (.ite (.var 0) .tt .ff)) .tt 1 := by
        simp only [subst0_def, subst_ite, subst_var, Nat.not_lt_zero, ↓reduceIte, shift_zero,
          subst_tt, subst_ff]
        have hite :
            Eval timeCostParams (.ite .tt .tt .ff) .tt (⊥ + ⊥ + timeCostParams.ifCost) :=
          .iteT (.val .tt) (.val .tt)
        simpa [timeCostParams_ifCost, nat_bot_eq_zero] using hite
      have happ :
          Eval timeCostParams (.app (.lam .bool (.ite (.var 0) .tt .ff)) .tt) .tt
            (⊥ + ⊥ + timeCostParams.appCost + 1) :=
        .app (.val hv) (.val .tt) hbody
      simpa [timeCostParams_appCost, nat_bot_eq_zero] using happ
    obtain ⟨_, rfl⟩ := determinism hk hev
    omega

/-- Counterexample to type preservation involving graded boxes over `ℕ` with `timeCostParams`:
applying `λ f. box_0(f)` to `v = λ x : Bool. if x then tt else ff` is well-typed with bound `2 ≤ 10`
and evaluates to `box_0(v)`, which is ill-typed at `□_0 (Bool → Bool)` for every bound `b'`. -/
theorem counterexample_preservation_box :
    let v : Term ℕ := .lam .bool (.ite (.var 0) .tt .ff)
    let t : Term ℕ := .app (.lam (.arr .bool .bool) (.box 0 (.var 0))) v
    let w : Term ℕ := .box 0 v
    HasTypeWithin timeCostParams [] 10 2 t (.box 0 (.arr .bool .bool)) ∧
      Eval timeCostParams t w 1 ∧
      ∀ b', ¬ HasType timeCostParams [] 10 b' w (.box 0 (.arr .bool .bool)) := by
  intro v t w
  refine ⟨⟨?_, by decide⟩, ?_, ?_⟩
  · have hfn :
        HasType timeCostParams [] 10 0 (.lam (.arr .bool .bool) (.box 0 (.var 0)))
          (.arr (.arr .bool .bool) (.box 0 (.arr .bool .bool))) := by
      have hbox : HasType timeCostParams [.arr .bool .bool] 10 0 (.box 0 (.var 0))
          (.box 0 (.arr .bool .bool)) := by
        simpa [nat_bot_eq_zero] using
          (HasType.box (δ := timeCostParams) (.var rfl) (le_refl 0))
      exact .lam hbox
    have hv : HasType timeCostParams [] 10 1 v (.arr .bool .bool) := by
      have hite :
          HasType timeCostParams [.bool] 10 (0 + (0 ⊔ 0) + timeCostParams.ifCost)
            (.ite (.var 0) .tt .ff) .bool :=
        .ite (.var rfl) .tt .ff
      exact .lam (by simpa [timeCostParams_ifCost, nat_bot_eq_zero] using hite)
    simpa [t, timeCostParams_appCost] using HasType.app hfn hv
  · have hbody : Eval timeCostParams (subst0 v (.box 0 (.var 0))) w 0 := by
      have hval : IsValue w := .box 0 (.lam _ _)
      simpa [w, subst0_def, subst_box, subst_var, shift_zero, nat_bot_eq_zero] using
        (Eval.val (δ := timeCostParams) hval)
    have happ :
        Eval timeCostParams t w (⊥ + ⊥ + timeCostParams.appCost + 0) :=
      .app (.val (.lam _ _)) (.val (.lam _ _)) hbody
    simpa [timeCostParams_appCost, nat_bot_eq_zero] using happ
  · intro b' hb'
    obtain ⟨_, _, _, _, hbs, hlam⟩ := hasType_box_inv hb'
    obtain ⟨_, _, hbody⟩ := hasType_lam_inv hlam
    obtain ⟨_, _, _, _, _, hb, _⟩ := hasType_ite_inv hbody
    rw [timeCostParams_ifCost] at hb
    have hb0 : b' = 0 := Nat.le_zero.mp hbs
    omega

/-- Counterexample to type preservation without graded boxes over `ℕ` with `timeCostParams`:
applying `λ f. λ x. (f x, f x)` to a lambda `v` of latent cost `2` has synthesized bound `5 ≤ 10`,
and evaluates to `w = λ x. (v x, v x)`, whose only valid synthesized bound is `6 > 5`. -/
theorem counterexample_preservation_no_box :
    let v : Term ℕ := .lam .bool (.ite (.ite (.var 0) .tt .ff) .tt .ff)
    let t : Term ℕ :=
      .app (.lam (.arr .bool .bool) (.lam .bool (.pair (.app (.var 1) (.var 0))
        (.app (.var 1) (.var 0))))) v
    let w : Term ℕ := .lam .bool (.pair (.app v (.var 0)) (.app v (.var 0)))
    HasTypeWithin timeCostParams [] 10 5 t (.arr .bool (.prod .bool .bool)) ∧
      Eval timeCostParams t w 1 ∧
      ∀ b', HasType timeCostParams [] 10 b' w (.arr .bool (.prod .bool .bool)) → ¬ (b' ≤ 5) := by
  intro v t w
  refine ⟨⟨?_, by decide⟩, ?_, ?_⟩
  · have hfn :
        HasType timeCostParams [] 10 2
          (.lam (.arr .bool .bool) (.lam .bool (.pair (.app (.var 1) (.var 0))
            (.app (.var 1) (.var 0)))))
          (.arr (.arr .bool .bool) (.arr .bool (.prod .bool .bool))) := by
      have hcall :
          HasType timeCostParams [.bool, .arr .bool .bool] 10 1
            (.app (.var 1) (.var 0)) .bool := by
        simpa [timeCostParams_appCost, nat_bot_eq_zero] using
          (HasType.app (δ := timeCostParams) (.var (by rfl)) (.var (by rfl)))
      exact .lam (.lam (.pair hcall hcall))
    have hv : HasType timeCostParams [] 10 2 v (.arr .bool .bool) := by
      have hite₁ : HasType timeCostParams [.bool] 10 1 (.ite (.var 0) .tt .ff) .bool := by
        simpa [timeCostParams_ifCost, nat_bot_eq_zero] using
          (HasType.ite (δ := timeCostParams) (.var rfl) .tt .ff)
      have hite₂ :
          HasType timeCostParams [.bool] 10 2 (.ite (.ite (.var 0) .tt .ff) .tt .ff) .bool := by
        simpa [timeCostParams_ifCost, nat_bot_eq_zero] using
          (HasType.ite (δ := timeCostParams) hite₁ .tt .ff)
      exact .lam hite₂
    simpa [t, timeCostParams_appCost] using HasType.app hfn hv
  · have hsub :
        subst0 v (.lam .bool (.pair (.app (.var 1) (.var 0)) (.app (.var 1) (.var 0)))) = w := by
      simp [subst0_def, v, w]
    have hbody :
        Eval timeCostParams
          (subst0 v (.lam .bool (.pair (.app (.var 1) (.var 0)) (.app (.var 1) (.var 0)))))
          w 0 := by
      rw [hsub]
      simpa [nat_bot_eq_zero] using (Eval.val (δ := timeCostParams) (.lam _ _))
    have happ : Eval timeCostParams t w (⊥ + ⊥ + timeCostParams.appCost + 0) :=
      .app (.val (.lam _ _)) (.val (.lam _ _)) hbody
    simpa [timeCostParams_appCost, nat_bot_eq_zero] using happ
  · intro b' hb'
    obtain ⟨_, _, hpair⟩ := hasType_lam_inv hb'
    obtain ⟨_, _, b₁, b₂, _, hbEq, hc₁, hc₂⟩ := hasType_pair_inv hpair
    obtain ⟨A₁, _, bf₁, ba₁, _, hbc₁, hfv₁, _⟩ := hasType_app_inv hc₁
    obtain ⟨A₂, _, bf₂, ba₂, _, hbc₂, hfv₂, _⟩ := hasType_app_inv hc₂
    obtain ⟨_, _, hbody₁⟩ := hasType_lam_inv hfv₁
    obtain ⟨_, _, hbody₂⟩ := hasType_lam_inv hfv₂
    obtain ⟨_, bc₁, _, _, _, hite₁, hc1_inner, _, _⟩ := hasType_ite_inv hbody₁
    obtain ⟨_, _, _, _, _, hite₁', _⟩ := hasType_ite_inv hc1_inner
    obtain ⟨_, bc₂, _, _, _, hite₂, hc2_inner, _, _⟩ := hasType_ite_inv hbody₂
    obtain ⟨_, _, _, _, _, hite₂', _⟩ := hasType_ite_inv hc2_inner
    rw [timeCostParams_appCost] at hbc₁ hbc₂
    rw [timeCostParams_ifCost] at hite₁ hite₁' hite₂ hite₂'
    omega

/-- Counterexamples to unguarded cost soundness, grade bounding, and budget well-formedness
over `ℕ` with `timeCostParams`:
1. `t = (λ f. (f tt, f tt)) (λ x : Bool. if x then tt else ff)` has `HasTypeWithin ... 10 4`
   yet evaluates with operational cost `5 > 4`.
2. `box_4(t)` has `HasTypeWithin ... 10 4` yet `t` evaluates with operational cost `5 > 4`.
3. `if tt then tt else ff` has `HasType ... 0 1` under zero budget `r = 0`, showing `HasType`
   does not enforce `b ≤ r`. -/
theorem counterexample_soundness_and_grade :
    let v : Term ℕ := .lam .bool (.ite (.var 0) .tt .ff)
    let t : Term ℕ :=
      .app (.lam (.arr .bool .bool) (.pair (.app (.var 0) .tt) (.app (.var 0) .tt))) v
    HasTypeWithin timeCostParams [] 10 4 t (.prod .bool .bool) ∧
      (∀ w k, Eval timeCostParams t w k → ¬ (k ≤ 4)) ∧
      HasTypeWithin timeCostParams [] 10 4 (.box 4 t) (.box 4 (.prod .bool .bool)) ∧
      (∀ w k, Eval timeCostParams t w k → ¬ (k ≤ 4)) ∧
      (HasType timeCostParams [] 0 1 (.ite .tt .tt .ff) .bool ∧ ¬ ((1 : ℕ) ≤ 0)) := by
  intro v t
  have ht : HasType timeCostParams [] 10 4 t (.prod .bool .bool) := by
    have hfn :
        HasType timeCostParams [] 10 2
          (.lam (.arr .bool .bool) (.pair (.app (.var 0) .tt) (.app (.var 0) .tt)))
          (.arr (.arr .bool .bool) (.prod .bool .bool)) := by
      have hcall : HasType timeCostParams [.arr .bool .bool] 10 1 (.app (.var 0) .tt) .bool := by
        simpa [timeCostParams_appCost, nat_bot_eq_zero] using
          (HasType.app (δ := timeCostParams) (.var rfl) .tt)
      exact .lam (.pair hcall hcall)
    have hv : HasType timeCostParams [] 10 1 v (.arr .bool .bool) := by
      have hite : HasType timeCostParams [.bool] 10 1 (.ite (.var 0) .tt .ff) .bool := by
        simpa [timeCostParams_ifCost, nat_bot_eq_zero] using
          (HasType.ite (δ := timeCostParams) (.var rfl) .tt .ff)
      exact .lam hite
    simpa [t, timeCostParams_appCost] using HasType.app hfn hv
  have heval_not_le : ∀ w k, Eval timeCostParams t w k → ¬ (k ≤ 4) := by
    intro w k hk
    have hcall : Eval timeCostParams (.app v .tt) .tt 2 := by
      have hbody : Eval timeCostParams (subst0 .tt (.ite (.var 0) .tt .ff)) .tt 1 := by
        simp only [subst0_def, subst_ite, subst_var, Nat.not_lt_zero, ↓reduceIte, shift_zero,
          subst_tt, subst_ff]
        simpa [timeCostParams_ifCost, nat_bot_eq_zero] using
          (Eval.iteT (δ := timeCostParams) (.val .tt) (.val .tt))
      have happ :
          Eval timeCostParams (.app v .tt) .tt (⊥ + ⊥ + timeCostParams.appCost + 1) :=
        .app (.val (.lam _ _)) (.val .tt) hbody
      simpa [timeCostParams_appCost, nat_bot_eq_zero] using happ
    have hsub :
        Eval timeCostParams
          (subst0 v (.pair (.app (.var 0) .tt) (.app (.var 0) .tt))) (.pair .tt .tt) 4 := by
      simp only [subst0_def, subst_pair, subst_app, subst_var, Nat.not_lt_zero, ↓reduceIte,
        shift_zero, subst_tt]
      exact .pair hcall hcall
    have hev : Eval timeCostParams t (.pair .tt .tt) 5 := by
      have happ :
          Eval timeCostParams t (.pair .tt .tt) (⊥ + ⊥ + timeCostParams.appCost + 4) :=
        .app (.val (.lam _ _)) (.val (.lam _ _)) hsub
      simpa [timeCostParams_appCost, nat_bot_eq_zero] using happ
    obtain ⟨_, rfl⟩ := determinism hk hev
    omega
  refine ⟨⟨ht, by decide⟩, heval_not_le, ⟨.box ht (le_refl 4), by decide⟩, heval_not_le, ?_,
    by decide⟩
  simpa [timeCostParams_ifCost, nat_bot_eq_zero] using
    (HasType.ite (δ := timeCostParams) (Γ := []) (r := 0) .tt .tt .ff)

end Counterexamples

end Papers.arxiv_2512_06952
