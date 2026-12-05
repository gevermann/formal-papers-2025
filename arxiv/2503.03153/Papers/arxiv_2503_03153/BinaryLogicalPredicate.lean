module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. B. Aberlé, Chris Martens, Frank
   Pfenning, "Substructural Parametricity", arXiv:2503.03153, https://arxiv.org/abs/2503.03153.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Defs
public import Papers.arxiv_2503_03153.LogicalPredicate
import Papers.arxiv_2503_03153.EnvLemmas

/-!
# Algebraic Binary Logical Relation for Uniform Extensionality

Monoid-parameterized binary logical relation `m ⊩^S (v₁, v₂) ∈ [A]` and `m ⊩^S (e₁, e₂) ∈ ⟦A⟧`
extending the unary algebraic logical predicates of C. B. Aberlé, Chris Martens, and Frank Pfenning,
*Substructural Parametricity* (`arXiv:2503.03153`) to establish uniform extensionality across all
inputs for polymorphic unrestricted pairs (Section 5), linear pairs (Section 9), and linear lists
(Section 9).

## Main definitions

- `Papers.arxiv_2503_03153.BinRel`, `BinTyEnv`: binary semantic type-variable interpretations
  `M → ClosedVal → ClosedVal → Prop`.
- `Papers.arxiv_2503_03153.BinLogVal`, `BinLogExpr`: nested-inductive algebraic binary logical
  relations for closed values and closed expressions.
- `Papers.arxiv_2503_03153.BinLogOrdCtx`, `BinLogUnrCtx`: binary logical relations for ordered
  and unrestricted closing substitutions.

## Main results

- `Papers.arxiv_2503_03153.binCompositionality`: binary substitution/compositionality lemma.
- `Papers.arxiv_2503_03153.TyEquiv.binLogVal_iff`, `TyEquiv.binLogExpr_iff`: invariance of the
  binary logical relation under equirecursive type equivalence.
-/

namespace Papers.arxiv_2503_03153

public section

/-- A monoid-indexed binary semantic relation on closed values `M → ClosedVal → ClosedVal → Prop`.
-/
public abbrev BinRel (M : Type*) : Type _ := M → ClosedVal → ClosedVal → Prop

/-- Binary type-variable interpretation environment mapping De Bruijn index `i` to a binary
relation. -/
public abbrev BinTyEnv (M : Type*) : Type _ := ℕ → BinRel M

/-- Prepend a binary relation `R` for De Bruijn index `0`, shifting existing bindings up by 1. -/
@[expose] public def binTyEnvCons {M : Type*} (R : BinRel M) (S : BinTyEnv M) : BinTyEnv M
  | 0 => R
  | n + 1 => S n

/-- Evaluating `binTyEnvCons R S` at index `0`. -/
@[simp] public theorem binTyEnvCons_zero {M : Type*} (R : BinRel M) (S : BinTyEnv M) :
    binTyEnvCons R S 0 = R := rfl

/-- Evaluating `binTyEnvCons R S` at index `n + 1`. -/
@[simp] public theorem binTyEnvCons_succ {M : Type*} (R : BinRel M) (S : BinTyEnv M) (n : ℕ) :
    binTyEnvCons R S (n + 1) = S n := rfl

/-- Empty binary type-variable environment. -/
@[expose] public def emptyBinTyEnv (M : Type*) : BinTyEnv M := fun _ _ _ _ ↦ False

private theorem binLex3_of_lt {a₁ a₂ b₁ b₂ c₁ c₂ : ℕ} (h : a₁ < a₂) :
    Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (a₁, b₁, c₁) (a₂, b₂, c₂) :=
  Prod.Lex.left _ _ h

private theorem binLex3_of_le_lt {a₁ a₂ b₁ b₂ c₁ c₂ : ℕ} (ha : a₁ ≤ a₂) (hb : b₁ < b₂) :
    Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (a₁, b₁, c₁) (a₂, b₂, c₂) := by
  rcases Nat.lt_or_eq_of_le ha with hlt | rfl
  · exact Prod.Lex.left _ _ hlt
  · exact Prod.Lex.right _ (Prod.Lex.left _ _ hb)

private theorem binLex3_of_le_eq_lt {a₁ a₂ b c₁ c₂ : ℕ} (ha : a₁ ≤ a₂) (hc : c₁ < c₂) :
    Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (a₁, b, c₁) (a₂, b, c₂) := by
  rcases Nat.lt_or_eq_of_le ha with hlt | rfl
  · exact Prod.Lex.left _ _ hlt
  · exact Prod.Lex.right _ (Prod.Lex.right _ hc)

/-- Algebraic binary logical relation `m ⊩^S (v₁, v₂) ∈ [A]` on pairs of closed values, defined by
well-founded nested induction on `(A.arrowRank, v₁.size, A.isRecApp)`. -/
public def BinLogVal (sig : Sig) {M : Type*} [Monoid M]
    (A : Ty) (S : BinTyEnv M) (m : M) (v₁ v₂ : ClosedVal) : Prop :=
  match A with
  | .tvar i => S i m v₁ v₂
  | .unit => m = 1 ∧ v₁.val = .unit ∧ v₂.val = .unit
  | .fuse A B =>
      match h₁ : v₁.val, h₂ : v₂.val with
      | .pair a₁ b₁, .pair a₂ b₂ =>
          have hA : A.arrowRank ≤ (Ty.fuse A B).arrowRank := Nat.le_max_left _ _
          have hB : B.arrowRank ≤ (Ty.fuse A B).arrowRank := Nat.le_max_right _ _
          have ha₁ : a₁.size < v₁.size := ClosedVal.size_lt_of_pair_left h₁
          have hb₁ : b₁.size < v₁.size := ClosedVal.size_lt_of_pair_right h₁
          ∃ m₁ m₂ : M, m = m₁ * m₂ ∧
            BinLogVal sig A S m₁ ⟨a₁, Val.closed_pair_left (h₁ ▸ v₁.closed)⟩
              ⟨a₂, Val.closed_pair_left (h₂ ▸ v₂.closed)⟩ ∧
            BinLogVal sig B S m₂ ⟨b₁, Val.closed_pair_right (h₁ ▸ v₁.closed)⟩
              ⟨b₂, Val.closed_pair_right (h₂ ▸ v₂.closed)⟩
      | _, _ => False
  | .twist A B =>
      match h₁ : v₁.val, h₂ : v₂.val with
      | .pair a₁ b₁, .pair a₂ b₂ =>
          have hA : A.arrowRank ≤ (Ty.twist A B).arrowRank := Nat.le_max_left _ _
          have hB : B.arrowRank ≤ (Ty.twist A B).arrowRank := Nat.le_max_right _ _
          have ha₁ : a₁.size < v₁.size := ClosedVal.size_lt_of_pair_left h₁
          have hb₁ : b₁.size < v₁.size := ClosedVal.size_lt_of_pair_right h₁
          ∃ m₁ m₂ : M, m = m₂ * m₁ ∧
            BinLogVal sig A S m₁ ⟨a₁, Val.closed_pair_left (h₁ ▸ v₁.closed)⟩
              ⟨a₂, Val.closed_pair_left (h₂ ▸ v₂.closed)⟩ ∧
            BinLogVal sig B S m₂ ⟨b₁, Val.closed_pair_right (h₁ ▸ v₁.closed)⟩
              ⟨b₂, Val.closed_pair_right (h₂ ▸ v₂.closed)⟩
      | _, _ => False
  | .rarrow A B =>
      have hA : A.arrowRank < (Ty.rarrow A B).arrowRank :=
        Nat.lt_succ_of_le (Nat.le_max_left _ _)
      have hB : B.arrowRank < (Ty.rarrow A B).arrowRank :=
        Nat.lt_succ_of_le (Nat.le_max_right _ _)
      ∀ (k : M) (w₁ w₂ : ClosedVal), BinLogVal sig A S k w₁ w₂ →
        ∃ u₁ u₂ : ClosedVal,
          Eval (.app v₁.toExpr w₁.toExpr) u₁.val ∧
          Eval (.app v₂.toExpr w₂.toExpr) u₂.val ∧
          BinLogVal sig B S (m * k) u₁ u₂
  | .lunder A B =>
      have hA : A.arrowRank < (Ty.lunder A B).arrowRank :=
        Nat.lt_succ_of_le (Nat.le_max_left _ _)
      have hB : B.arrowRank < (Ty.lunder A B).arrowRank :=
        Nat.lt_succ_of_le (Nat.le_max_right _ _)
      ∀ (k : M) (w₁ w₂ : ClosedVal), BinLogVal sig A S k w₁ w₂ →
        ∃ u₁ u₂ : ClosedVal,
          Eval (.app v₁.toExpr w₁.toExpr) u₁.val ∧
          Eval (.app v₂.toExpr w₂.toExpr) u₂.val ∧
          BinLogVal sig B S (k * m) u₁ u₂
  | .uarrow A B =>
      have hA : A.arrowRank < (Ty.uarrow A B).arrowRank :=
        Nat.lt_succ_of_le (Nat.le_max_left _ _)
      have hB : B.arrowRank < (Ty.uarrow A B).arrowRank :=
        Nat.lt_succ_of_le (Nat.le_max_right _ _)
      ∀ (w₁ w₂ : ClosedVal), BinLogVal sig A S 1 w₁ w₂ →
        ∃ u₁ u₂ : ClosedVal,
          Eval (.app v₁.toExpr w₁.toExpr) u₁.val ∧
          Eval (.app v₂.toExpr w₂.toExpr) u₂.val ∧
          BinLogVal sig B S m u₁ u₂
  | .sum bs =>
      match h₁ : v₁.val, h₂ : v₂.val with
      | .inj l₁ u₁, .inj l₂ u₂ =>
          if hl : l₁ = l₂ then
            match hlook : bs.lookup l₁ with
            | some A_l =>
                have hAl : A_l.arrowRank ≤ (Ty.sum bs).arrowRank :=
                  arrowRank_le_sum_of_lookup hlook
                have hu₁ : u₁.size < v₁.size := ClosedVal.size_lt_of_inj h₁
                BinLogVal sig A_l S m ⟨u₁, Val.closed_inj (h₁ ▸ v₁.closed)⟩
                  ⟨u₂, Val.closed_inj (h₂ ▸ v₂.closed)⟩
            | none => False
          else False
      | _, _ => False
  | .all A =>
      have hA : A.arrowRank < (Ty.all A).arrowRank := Nat.lt_succ_self _
      ∀ R : BinRel M, BinLogVal sig A (binTyEnvCons R S) m v₁ v₂
  | .recApp F args =>
      match sig.defs F with
      | some d =>
          if _ : args.length = d.arity then
            have hrank : (d.body.subst args).arrowRank ≤ (Ty.recApp F args).arrowRank :=
              PosTy.arrowRank_subst_le d.body args
            have hrec : (d.body.subst args).isRecApp < (Ty.recApp F args).isRecApp := by
              rw [PosTy.isRecApp_subst_eq_zero d.contractive args]
              exact Nat.zero_lt_one
            BinLogVal sig (d.body.subst args) S m v₁ v₂
          else False
      | none => False
termination_by (A.arrowRank, v₁.size, A.isRecApp)
decreasing_by
  all_goals
    try simp only [ClosedVal.size_mk] at *
    first
    | exact binLex3_of_lt (by omega)
    | exact binLex3_of_le_lt (by omega) (by omega)
    | exact binLex3_of_le_eq_lt (by omega) (by omega)

/-- Algebraic binary logical relation on expressions `m ⊩^S (e₁, e₂) ∈ ⟦A⟧`. -/
@[expose] public def BinLogExpr (sig : Sig) {M : Type*} [Monoid M]
    (A : Ty) (S : BinTyEnv M) (m : M) (e₁ e₂ : Expr) : Prop :=
  ∃ v₁ v₂ : ClosedVal, Eval e₁ v₁.val ∧ Eval e₂ v₂.val ∧ BinLogVal sig A S m v₁ v₂

/-! ### Unfolding characterizations of `BinLogVal` -/

/-- Unfolding `BinLogVal` at a type variable. -/
public theorem binLogVal_tvar_iff (sig : Sig) {M : Type*} [Monoid M]
    (i : ℕ) (S : BinTyEnv M) (m : M) (v₁ v₂ : ClosedVal) :
    BinLogVal sig (.tvar i) S m v₁ v₂ ↔ S i m v₁ v₂ := by
  rw [BinLogVal]

/-- Unfolding `BinLogVal` at unit type `1`. -/
public theorem binLogVal_unit_iff (sig : Sig) {M : Type*} [Monoid M]
    (S : BinTyEnv M) (m : M) (v₁ v₂ : ClosedVal) :
    BinLogVal sig .unit S m v₁ v₂ ↔ m = 1 ∧ v₁.val = .unit ∧ v₂.val = .unit := by
  rw [BinLogVal]

private theorem binLogVal_pair_iff_aux {M : Type*} (op : M → M → M)
    (RA RB : BinRel M) (m : M) (v₁ v₂ : ClosedVal) :
    (match h₁ : v₁.val, h₂ : v₂.val with
      | .pair a₁ b₁, .pair a₂ b₂ =>
          ∃ m₁ m₂ : M, m = op m₁ m₂ ∧
            RA m₁ ⟨a₁, Val.closed_pair_left (h₁ ▸ v₁.closed)⟩
              ⟨a₂, Val.closed_pair_left (h₂ ▸ v₂.closed)⟩ ∧
            RB m₂ ⟨b₁, Val.closed_pair_right (h₁ ▸ v₁.closed)⟩
              ⟨b₂, Val.closed_pair_right (h₂ ▸ v₂.closed)⟩
      | _, _ => False) ↔
    ∃ m₁ m₂ : M, m = op m₁ m₂ ∧
      ∃ a₁ b₁ a₂ b₂ : ClosedVal,
        v₁ = ClosedVal.pair a₁ b₁ ∧ v₂ = ClosedVal.pair a₂ b₂ ∧
        RA m₁ a₁ a₂ ∧ RB m₂ b₁ b₂ := by
  rcases v₁ with ⟨val₁, cl₁⟩
  rcases v₂ with ⟨val₂, cl₂⟩
  cases val₁ with
  | pair a₁ b₁ =>
      cases val₂ with
      | pair a₂ b₂ =>
          constructor
          · rintro ⟨m₁, m₂, hm, ha, hb⟩
            exact ⟨m₁, m₂, hm, ⟨a₁, Val.closed_pair_left cl₁⟩, ⟨b₁, Val.closed_pair_right cl₁⟩,
              ⟨a₂, Val.closed_pair_left cl₂⟩, ⟨b₂, Val.closed_pair_right cl₂⟩, rfl, rfl, ha, hb⟩
          · rintro ⟨m₁, m₂, hm, a₁', b₁', a₂', b₂', h₁, h₂, ha, hb⟩
            have h1v := congrArg ClosedVal.val h₁
            have h2v := congrArg ClosedVal.val h₂
            simp only [ClosedVal.val_pair] at h1v h2v
            injection h1v with ha1 hb1
            injection h2v with ha2 hb2
            have ha1' : ⟨a₁, Val.closed_pair_left cl₁⟩ = a₁' := ClosedVal.ext ha1
            have hb1' : ⟨b₁, Val.closed_pair_right cl₁⟩ = b₁' := ClosedVal.ext hb1
            have ha2' : ⟨a₂, Val.closed_pair_left cl₂⟩ = a₂' := ClosedVal.ext ha2
            have hb2' : ⟨b₂, Val.closed_pair_right cl₂⟩ = b₂' := ClosedVal.ext hb2
            exact ⟨m₁, m₂, hm, ha1'.symm ▸ ha2'.symm ▸ ha, hb1'.symm ▸ hb2'.symm ▸ hb⟩
      | _ =>
          exact ⟨False.elim, fun ⟨_, _, _, _, _, _, _, _, h₂, _⟩ ↦ by
            have := congrArg ClosedVal.val h₂; cases this⟩
  | _ =>
      exact ⟨False.elim, fun ⟨_, _, _, _, _, _, _, h₁, _⟩ ↦ by
        have := congrArg ClosedVal.val h₁; cases this⟩

/-- Unfolding `BinLogVal` at fuse `A • B`. -/
public theorem binLogVal_fuse_iff (sig : Sig) {M : Type*} [Monoid M]
    (A B : Ty) (S : BinTyEnv M) (m : M) (v₁ v₂ : ClosedVal) :
    BinLogVal sig (.fuse A B) S m v₁ v₂ ↔
      ∃ m₁ m₂ : M, m = m₁ * m₂ ∧
        ∃ a₁ b₁ a₂ b₂ : ClosedVal,
          v₁ = ClosedVal.pair a₁ b₁ ∧ v₂ = ClosedVal.pair a₂ b₂ ∧
          BinLogVal sig A S m₁ a₁ a₂ ∧ BinLogVal sig B S m₂ b₁ b₂ := by
  rw [BinLogVal]
  exact binLogVal_pair_iff_aux (· * ·) (BinLogVal sig A S) (BinLogVal sig B S) m v₁ v₂

/-- Unfolding `BinLogVal` at twist `A ∘ B`. -/
public theorem binLogVal_twist_iff (sig : Sig) {M : Type*} [Monoid M]
    (A B : Ty) (S : BinTyEnv M) (m : M) (v₁ v₂ : ClosedVal) :
    BinLogVal sig (.twist A B) S m v₁ v₂ ↔
      ∃ m₁ m₂ : M, m = m₂ * m₁ ∧
        ∃ a₁ b₁ a₂ b₂ : ClosedVal,
          v₁ = ClosedVal.pair a₁ b₁ ∧ v₂ = ClosedVal.pair a₂ b₂ ∧
          BinLogVal sig A S m₁ a₁ a₂ ∧ BinLogVal sig B S m₂ b₁ b₂ := by
  rw [BinLogVal]
  exact binLogVal_pair_iff_aux (fun m₁ m₂ ↦ m₂ * m₁)
    (BinLogVal sig A S) (BinLogVal sig B S) m v₁ v₂

/-- Unfolding `BinLogVal` at right implication `A ↠ B`. -/
public theorem binLogVal_rarrow_iff (sig : Sig) {M : Type*} [Monoid M]
    (A B : Ty) (S : BinTyEnv M) (m : M) (v₁ v₂ : ClosedVal) :
    BinLogVal sig (.rarrow A B) S m v₁ v₂ ↔
      ∀ (k : M) (w₁ w₂ : ClosedVal), BinLogVal sig A S k w₁ w₂ →
        BinLogExpr sig B S (m * k) (.app v₁.toExpr w₁.toExpr) (.app v₂.toExpr w₂.toExpr) := by
  rw [BinLogVal]; rfl

/-- Unfolding `BinLogVal` at left implication `A ↣ B`. -/
public theorem binLogVal_lunder_iff (sig : Sig) {M : Type*} [Monoid M]
    (A B : Ty) (S : BinTyEnv M) (m : M) (v₁ v₂ : ClosedVal) :
    BinLogVal sig (.lunder A B) S m v₁ v₂ ↔
      ∀ (k : M) (w₁ w₂ : ClosedVal), BinLogVal sig A S k w₁ w₂ →
        BinLogExpr sig B S (k * m) (.app v₁.toExpr w₁.toExpr) (.app v₂.toExpr w₂.toExpr) := by
  rw [BinLogVal]; rfl

/-- Unfolding `BinLogVal` at unrestricted function `A → B`. -/
public theorem binLogVal_uarrow_iff (sig : Sig) {M : Type*} [Monoid M]
    (A B : Ty) (S : BinTyEnv M) (m : M) (v₁ v₂ : ClosedVal) :
    BinLogVal sig (.uarrow A B) S m v₁ v₂ ↔
      ∀ (w₁ w₂ : ClosedVal), BinLogVal sig A S 1 w₁ w₂ →
        BinLogExpr sig B S m (.app v₁.toExpr w₁.toExpr) (.app v₂.toExpr w₂.toExpr) := by
  rw [BinLogVal]; rfl

/-- Unfolding `BinLogVal` at labeled sum `⊕{l : A_l}`. -/
public theorem binLogVal_sum_iff (sig : Sig) {M : Type*} [Monoid M]
    (bs : List (Label × Ty)) (S : BinTyEnv M) (m : M) (v₁ v₂ : ClosedVal) :
    BinLogVal sig (.sum bs) S m v₁ v₂ ↔
      ∃ (l : Label) (u₁ u₂ : ClosedVal) (A_l : Ty),
        v₁ = ClosedVal.inj l u₁ ∧ v₂ = ClosedVal.inj l u₂ ∧
        bs.lookup l = some A_l ∧ BinLogVal sig A_l S m u₁ u₂ := by
  rw [BinLogVal]
  rcases v₁ with ⟨val₁, cl₁⟩
  rcases v₂ with ⟨val₂, cl₂⟩
  cases val₁ with
  | inj l₁ u₁ =>
      cases val₂ with
      | inj l₂ u₂ =>
          by_cases hl : l₁ = l₂
          · subst hl
            simp only [↓reduceDIte]
            cases hlook : bs.lookup l₁ with
            | none =>
                constructor
                · intro h; exact False.elim h
                · rintro ⟨l', _, _, A', h1, _, hlook', _⟩
                  have h1v := congrArg ClosedVal.val h1
                  simp only [ClosedVal.val_inj] at h1v
                  injection h1v with hl' _
                  subst hl'
                  rw [hlook] at hlook'; cases hlook'
            | some A_l =>
                constructor
                · intro h
                  exact ⟨l₁, ⟨u₁, Val.closed_inj cl₁⟩, ⟨u₂, Val.closed_inj cl₂⟩,
                    A_l, rfl, rfl, hlook, h⟩
                · rintro ⟨l', u₁', u₂', A', h1, h2, hlook', hu⟩
                  have h1v := congrArg ClosedVal.val h1
                  have h2v := congrArg ClosedVal.val h2
                  simp only [ClosedVal.val_inj] at h1v h2v
                  injection h1v with hl' hu1
                  injection h2v with _ hu2
                  subst hl'
                  rw [hlook] at hlook'
                  injection hlook' with hA
                  subst hA
                  have hu1' : ⟨u₁, Val.closed_inj cl₁⟩ = u₁' := ClosedVal.ext hu1
                  have hu2' : ⟨u₂, Val.closed_inj cl₂⟩ = u₂' := ClosedVal.ext hu2
                  exact hu1'.symm ▸ hu2'.symm ▸ hu
          · simp only [hl, ↓reduceDIte]
            constructor
            · intro h; exact False.elim h
            · rintro ⟨l', _, _, _, h1, h2, _⟩
              have h1v := congrArg ClosedVal.val h1
              have h2v := congrArg ClosedVal.val h2
              simp only [ClosedVal.val_inj] at h1v h2v
              injection h1v with hl1 _
              injection h2v with hl2 _
              exact hl (hl1.trans hl2.symm)
      | _ =>
          constructor
          · intro h; exact False.elim h
          · rintro ⟨_, _, _, _, _, h2, _⟩
            have := congrArg ClosedVal.val h2; cases this
  | _ =>
      constructor
      · intro h; exact False.elim h
      · rintro ⟨_, _, _, _, h1, _⟩
        have := congrArg ClosedVal.val h1; cases this

/-- Unfolding `BinLogVal` at universal quantifier `∀ α. A`. -/
public theorem binLogVal_all_iff (sig : Sig) {M : Type*} [Monoid M]
    (A : Ty) (S : BinTyEnv M) (m : M) (v₁ v₂ : ClosedVal) :
    BinLogVal sig (.all A) S m v₁ v₂ ↔
      ∀ R : BinRel M, BinLogVal sig A (binTyEnvCons R S) m v₁ v₂ := by
  rw [BinLogVal]

/-- Unfolding `BinLogVal` at a recursive type application `F[θ]`. -/
public theorem binLogVal_recApp_iff (sig : Sig) {M : Type*} [Monoid M]
    (F : TypeName) (args : List Ty) (S : BinTyEnv M) (m : M) (v₁ v₂ : ClosedVal) :
    BinLogVal sig (.recApp F args) S m v₁ v₂ ↔
      ∃ d : TypeDef, sig.defs F = some d ∧ args.length = d.arity ∧
        BinLogVal sig (d.body.subst args) S m v₁ v₂ := by
  rw [BinLogVal]
  cases hlook : sig.defs F with
  | none =>
      constructor
      · intro h; exact False.elim h
      · rintro ⟨_, h, _⟩; cases h
  | some d =>
      by_cases hlen : args.length = d.arity
      · simp only [hlen, ↓reduceDIte]
        constructor
        · intro h; exact ⟨d, rfl, rfl, h⟩
        · rintro ⟨d', hd', _, h⟩; cases hd'; exact h
      · simp only [hlen, ↓reduceDIte]
        constructor
        · intro h; exact False.elim h
        · rintro ⟨d', hd', hlen', _⟩; cases hd'; exact hlen hlen'

/-! ### Renaming, shifting, and binary compositionality -/

/-- Binary logical relation is invariant under type-variable renaming. -/
public theorem binLogVal_rename {sig : Sig} {M : Type*} [Monoid M]
    (A : Ty) (f : ℕ → ℕ) (S : BinTyEnv M) (m : M) (v₁ v₂ : ClosedVal) :
    BinLogVal sig (A.rename f) S m v₁ v₂ ↔ BinLogVal sig A (fun i ↦ S (f i)) m v₁ v₂ := by
  match A with
  | .tvar i => simp [binLogVal_tvar_iff]
  | .unit => simp [binLogVal_unit_iff]
  | .fuse A B =>
      simp only [Ty.rename_fuse, binLogVal_fuse_iff]
      constructor
      · rintro ⟨m₁, m₂, hm, a₁, b₁, a₂, b₂, hv₁, hv₂, ha, hb⟩
        have hA : A.arrowRank ≤ (Ty.fuse A B).arrowRank := Nat.le_max_left _ _
        have hB : B.arrowRank ≤ (Ty.fuse A B).arrowRank := Nat.le_max_right _ _
        have ha₁ : a₁.size < v₁.size := ClosedVal.size_lt_pair_left hv₁
        have hb₁ : b₁.size < v₁.size := ClosedVal.size_lt_pair_right hv₁
        exact ⟨m₁, m₂, hm, a₁, b₁, a₂, b₂, hv₁, hv₂,
          (binLogVal_rename A f S m₁ a₁ a₂).mp ha, (binLogVal_rename B f S m₂ b₁ b₂).mp hb⟩
      · rintro ⟨m₁, m₂, hm, a₁, b₁, a₂, b₂, hv₁, hv₂, ha, hb⟩
        have hA : A.arrowRank ≤ (Ty.fuse A B).arrowRank := Nat.le_max_left _ _
        have hB : B.arrowRank ≤ (Ty.fuse A B).arrowRank := Nat.le_max_right _ _
        have ha₁ : a₁.size < v₁.size := ClosedVal.size_lt_pair_left hv₁
        have hb₁ : b₁.size < v₁.size := ClosedVal.size_lt_pair_right hv₁
        exact ⟨m₁, m₂, hm, a₁, b₁, a₂, b₂, hv₁, hv₂,
          (binLogVal_rename A f S m₁ a₁ a₂).mpr ha, (binLogVal_rename B f S m₂ b₁ b₂).mpr hb⟩
  | .twist A B =>
      simp only [Ty.rename_twist, binLogVal_twist_iff]
      constructor
      · rintro ⟨m₁, m₂, hm, a₁, b₁, a₂, b₂, hv₁, hv₂, ha, hb⟩
        have hA : A.arrowRank ≤ (Ty.twist A B).arrowRank := Nat.le_max_left _ _
        have hB : B.arrowRank ≤ (Ty.twist A B).arrowRank := Nat.le_max_right _ _
        have ha₁ : a₁.size < v₁.size := ClosedVal.size_lt_pair_left hv₁
        have hb₁ : b₁.size < v₁.size := ClosedVal.size_lt_pair_right hv₁
        exact ⟨m₁, m₂, hm, a₁, b₁, a₂, b₂, hv₁, hv₂,
          (binLogVal_rename A f S m₁ a₁ a₂).mp ha, (binLogVal_rename B f S m₂ b₁ b₂).mp hb⟩
      · rintro ⟨m₁, m₂, hm, a₁, b₁, a₂, b₂, hv₁, hv₂, ha, hb⟩
        have hA : A.arrowRank ≤ (Ty.twist A B).arrowRank := Nat.le_max_left _ _
        have hB : B.arrowRank ≤ (Ty.twist A B).arrowRank := Nat.le_max_right _ _
        have ha₁ : a₁.size < v₁.size := ClosedVal.size_lt_pair_left hv₁
        have hb₁ : b₁.size < v₁.size := ClosedVal.size_lt_pair_right hv₁
        exact ⟨m₁, m₂, hm, a₁, b₁, a₂, b₂, hv₁, hv₂,
          (binLogVal_rename A f S m₁ a₁ a₂).mpr ha, (binLogVal_rename B f S m₂ b₁ b₂).mpr hb⟩
  | .rarrow A B =>
      have hA : A.arrowRank < (Ty.rarrow A B).arrowRank :=
        Nat.lt_succ_of_le (Nat.le_max_left _ _)
      have hB : B.arrowRank < (Ty.rarrow A B).arrowRank :=
        Nat.lt_succ_of_le (Nat.le_max_right _ _)
      simp only [Ty.rename_rarrow, binLogVal_rarrow_iff, BinLogExpr]
      constructor
      · intro h k w₁ w₂ hw
        rcases h k w₁ w₂ ((binLogVal_rename A f S k w₁ w₂).mpr hw) with
          ⟨u₁, u₂, hev₁, hev₂, hu⟩
        exact ⟨u₁, u₂, hev₁, hev₂, (binLogVal_rename B f S (m * k) u₁ u₂).mp hu⟩
      · intro h k w₁ w₂ hw
        rcases h k w₁ w₂ ((binLogVal_rename A f S k w₁ w₂).mp hw) with
          ⟨u₁, u₂, hev₁, hev₂, hu⟩
        exact ⟨u₁, u₂, hev₁, hev₂, (binLogVal_rename B f S (m * k) u₁ u₂).mpr hu⟩
  | .lunder A B =>
      have hA : A.arrowRank < (Ty.lunder A B).arrowRank :=
        Nat.lt_succ_of_le (Nat.le_max_left _ _)
      have hB : B.arrowRank < (Ty.lunder A B).arrowRank :=
        Nat.lt_succ_of_le (Nat.le_max_right _ _)
      simp only [Ty.rename_lunder, binLogVal_lunder_iff, BinLogExpr]
      constructor
      · intro h k w₁ w₂ hw
        rcases h k w₁ w₂ ((binLogVal_rename A f S k w₁ w₂).mpr hw) with
          ⟨u₁, u₂, hev₁, hev₂, hu⟩
        exact ⟨u₁, u₂, hev₁, hev₂, (binLogVal_rename B f S (k * m) u₁ u₂).mp hu⟩
      · intro h k w₁ w₂ hw
        rcases h k w₁ w₂ ((binLogVal_rename A f S k w₁ w₂).mp hw) with
          ⟨u₁, u₂, hev₁, hev₂, hu⟩
        exact ⟨u₁, u₂, hev₁, hev₂, (binLogVal_rename B f S (k * m) u₁ u₂).mpr hu⟩
  | .uarrow A B =>
      have hA : A.arrowRank < (Ty.uarrow A B).arrowRank :=
        Nat.lt_succ_of_le (Nat.le_max_left _ _)
      have hB : B.arrowRank < (Ty.uarrow A B).arrowRank :=
        Nat.lt_succ_of_le (Nat.le_max_right _ _)
      simp only [Ty.rename_uarrow, binLogVal_uarrow_iff, BinLogExpr]
      constructor
      · intro h w₁ w₂ hw
        rcases h w₁ w₂ ((binLogVal_rename A f S 1 w₁ w₂).mpr hw) with
          ⟨u₁, u₂, hev₁, hev₂, hu⟩
        exact ⟨u₁, u₂, hev₁, hev₂, (binLogVal_rename B f S m u₁ u₂).mp hu⟩
      · intro h w₁ w₂ hw
        rcases h w₁ w₂ ((binLogVal_rename A f S 1 w₁ w₂).mp hw) with
          ⟨u₁, u₂, hev₁, hev₂, hu⟩
        exact ⟨u₁, u₂, hev₁, hev₂, (binLogVal_rename B f S m u₁ u₂).mpr hu⟩
  | .sum bs =>
      simp only [Ty.rename_sum, Ty.renameBranches_eq_map, binLogVal_sum_iff]
      constructor
      · rintro ⟨l, u₁, u₂, A_l', hv₁, hv₂, hlook, hu⟩
        rw [lookup_map_snd (fun X : Ty ↦ X.rename f)] at hlook
        cases h0 : bs.lookup l with
        | none => rw [h0] at hlook; cases hlook
        | some A_l =>
            rw [h0] at hlook; simp only [Option.map_some, Option.some.injEq] at hlook
            subst hlook
            have hAl : A_l.arrowRank ≤ (Ty.sum bs).arrowRank := arrowRank_le_sum_of_lookup h0
            have hu₁ : u₁.size < v₁.size := ClosedVal.size_lt_inj hv₁
            exact ⟨l, u₁, u₂, A_l, hv₁, hv₂, h0, (binLogVal_rename A_l f S m u₁ u₂).mp hu⟩
      · rintro ⟨l, u₁, u₂, A_l, hv₁, hv₂, h0, hu⟩
        have hAl : A_l.arrowRank ≤ (Ty.sum bs).arrowRank := arrowRank_le_sum_of_lookup h0
        have hu₁ : u₁.size < v₁.size := ClosedVal.size_lt_inj hv₁
        refine ⟨l, u₁, u₂, A_l.rename f, hv₁, hv₂, ?_, (binLogVal_rename A_l f S m u₁ u₂).mpr hu⟩
        rw [lookup_map_snd (fun X : Ty ↦ X.rename f), h0]; rfl
  | .all A =>
      have hA : A.arrowRank < (Ty.all A).arrowRank := Nat.lt_succ_self _
      simp only [Ty.rename_all, binLogVal_all_iff]
      constructor
      · intro h R
        have h1 := (binLogVal_rename A (fun i ↦ match i with | 0 => 0 | k + 1 => f k + 1)
          (binTyEnvCons R S) m v₁ v₂).mp (h R)
        have hfun : (fun i ↦ binTyEnvCons R S (match i with | 0 => 0 | k + 1 => f k + 1)) =
            binTyEnvCons R (fun i ↦ S (f i)) := by
          funext i; cases i <;> rfl
        rwa [hfun] at h1
      · intro h R
        have h1 := h R
        have hfun : (fun i ↦ binTyEnvCons R S (match i with | 0 => 0 | k + 1 => f k + 1)) =
            binTyEnvCons R (fun i ↦ S (f i)) := by
          funext i; cases i <;> rfl
        rw [← hfun] at h1
        exact (binLogVal_rename A (fun i ↦ match i with | 0 => 0 | k + 1 => f k + 1)
          (binTyEnvCons R S) m v₁ v₂).mpr h1
  | .recApp F args =>
      simp only [Ty.rename_recApp, Ty.renameList_eq_map, binLogVal_recApp_iff, List.length_map]
      constructor
      · rintro ⟨d, hlook, hlen, hbody⟩
        have hwf := sig.wf F d hlook
        rw [← hlen] at hwf
        rw [← PosTy.subst_rename d.body f args hwf] at hbody
        have hrank : (d.body.subst args).arrowRank ≤ (Ty.recApp F args).arrowRank :=
          PosTy.arrowRank_subst_le d.body args
        have hrec : (d.body.subst args).isRecApp < (Ty.recApp F args).isRecApp := by
          rw [PosTy.isRecApp_subst_eq_zero d.contractive args]; exact Nat.zero_lt_one
        exact ⟨d, hlook, hlen, (binLogVal_rename (d.body.subst args) f S m v₁ v₂).mp hbody⟩
      · rintro ⟨d, hlook, hlen, hbody⟩
        have hwf := sig.wf F d hlook
        rw [← hlen] at hwf
        have hrank : (d.body.subst args).arrowRank ≤ (Ty.recApp F args).arrowRank :=
          PosTy.arrowRank_subst_le d.body args
        have hrec : (d.body.subst args).isRecApp < (Ty.recApp F args).isRecApp := by
          rw [PosTy.isRecApp_subst_eq_zero d.contractive args]; exact Nat.zero_lt_one
        refine ⟨d, hlook, hlen, ?_⟩
        rw [← PosTy.subst_rename d.body f args hwf]
        exact (binLogVal_rename (d.body.subst args) f S m v₁ v₂).mpr hbody
termination_by (A.arrowRank, v₁.size, A.isRecApp)
decreasing_by
  all_goals
    first
    | exact binLex3_of_lt (by omega)
    | exact binLex3_of_le_lt (by omega) (by omega)
    | exact binLex3_of_le_eq_lt (by omega) (by omega)

/-- Weakening `BinLogVal` by shifting a type and prepending a binary relation `R`. -/
public theorem binLogVal_shift_iff {sig : Sig} {M : Type*} [Monoid M]
    (A : Ty) (R : BinRel M) (S : BinTyEnv M) (m : M) (v₁ v₂ : ClosedVal) :
    BinLogVal sig A.shift (binTyEnvCons R S) m v₁ v₂ ↔ BinLogVal sig A S m v₁ v₂ := by
  simpa [Ty.shift_eq_rename, binTyEnvCons_succ] using
    binLogVal_rename (sig := sig) A Nat.succ (binTyEnvCons R S) m v₁ v₂

/-- Generalized binary substitution lemma for `BinLogVal`. -/
public theorem binLogVal_substTy {sig : Sig} {M : Type*} [Monoid M]
    (A : Ty) (σ : ℕ → Ty) (S : BinTyEnv M) (m : M) (v₁ v₂ : ClosedVal) :
    BinLogVal sig (A.substTy σ) S m v₁ v₂ ↔
      BinLogVal sig A (fun i k w₁ w₂ ↦ BinLogVal sig (σ i) S k w₁ w₂) m v₁ v₂ := by
  match A with
  | .tvar i => simp [binLogVal_tvar_iff]
  | .unit => simp [binLogVal_unit_iff]
  | .fuse A B =>
      simp only [Ty.substTy_fuse, binLogVal_fuse_iff]
      constructor
      · rintro ⟨m₁, m₂, hm, a₁, b₁, a₂, b₂, hv₁, hv₂, ha, hb⟩
        have hA : A.arrowRank ≤ (Ty.fuse A B).arrowRank := Nat.le_max_left _ _
        have hB : B.arrowRank ≤ (Ty.fuse A B).arrowRank := Nat.le_max_right _ _
        have ha₁ : a₁.size < v₁.size := ClosedVal.size_lt_pair_left hv₁
        have hb₁ : b₁.size < v₁.size := ClosedVal.size_lt_pair_right hv₁
        exact ⟨m₁, m₂, hm, a₁, b₁, a₂, b₂, hv₁, hv₂,
          (binLogVal_substTy A σ S m₁ a₁ a₂).mp ha, (binLogVal_substTy B σ S m₂ b₁ b₂).mp hb⟩
      · rintro ⟨m₁, m₂, hm, a₁, b₁, a₂, b₂, hv₁, hv₂, ha, hb⟩
        have hA : A.arrowRank ≤ (Ty.fuse A B).arrowRank := Nat.le_max_left _ _
        have hB : B.arrowRank ≤ (Ty.fuse A B).arrowRank := Nat.le_max_right _ _
        have ha₁ : a₁.size < v₁.size := ClosedVal.size_lt_pair_left hv₁
        have hb₁ : b₁.size < v₁.size := ClosedVal.size_lt_pair_right hv₁
        exact ⟨m₁, m₂, hm, a₁, b₁, a₂, b₂, hv₁, hv₂,
          (binLogVal_substTy A σ S m₁ a₁ a₂).mpr ha, (binLogVal_substTy B σ S m₂ b₁ b₂).mpr hb⟩
  | .twist A B =>
      simp only [Ty.substTy_twist, binLogVal_twist_iff]
      constructor
      · rintro ⟨m₁, m₂, hm, a₁, b₁, a₂, b₂, hv₁, hv₂, ha, hb⟩
        have hA : A.arrowRank ≤ (Ty.twist A B).arrowRank := Nat.le_max_left _ _
        have hB : B.arrowRank ≤ (Ty.twist A B).arrowRank := Nat.le_max_right _ _
        have ha₁ : a₁.size < v₁.size := ClosedVal.size_lt_pair_left hv₁
        have hb₁ : b₁.size < v₁.size := ClosedVal.size_lt_pair_right hv₁
        exact ⟨m₁, m₂, hm, a₁, b₁, a₂, b₂, hv₁, hv₂,
          (binLogVal_substTy A σ S m₁ a₁ a₂).mp ha, (binLogVal_substTy B σ S m₂ b₁ b₂).mp hb⟩
      · rintro ⟨m₁, m₂, hm, a₁, b₁, a₂, b₂, hv₁, hv₂, ha, hb⟩
        have hA : A.arrowRank ≤ (Ty.twist A B).arrowRank := Nat.le_max_left _ _
        have hB : B.arrowRank ≤ (Ty.twist A B).arrowRank := Nat.le_max_right _ _
        have ha₁ : a₁.size < v₁.size := ClosedVal.size_lt_pair_left hv₁
        have hb₁ : b₁.size < v₁.size := ClosedVal.size_lt_pair_right hv₁
        exact ⟨m₁, m₂, hm, a₁, b₁, a₂, b₂, hv₁, hv₂,
          (binLogVal_substTy A σ S m₁ a₁ a₂).mpr ha, (binLogVal_substTy B σ S m₂ b₁ b₂).mpr hb⟩
  | .rarrow A B =>
      have hA : A.arrowRank < (Ty.rarrow A B).arrowRank :=
        Nat.lt_succ_of_le (Nat.le_max_left _ _)
      have hB : B.arrowRank < (Ty.rarrow A B).arrowRank :=
        Nat.lt_succ_of_le (Nat.le_max_right _ _)
      simp only [Ty.substTy_rarrow, binLogVal_rarrow_iff, BinLogExpr]
      constructor
      · intro h k w₁ w₂ hw
        rcases h k w₁ w₂ ((binLogVal_substTy A σ S k w₁ w₂).mpr hw) with
          ⟨u₁, u₂, hev₁, hev₂, hu⟩
        exact ⟨u₁, u₂, hev₁, hev₂, (binLogVal_substTy B σ S (m * k) u₁ u₂).mp hu⟩
      · intro h k w₁ w₂ hw
        rcases h k w₁ w₂ ((binLogVal_substTy A σ S k w₁ w₂).mp hw) with
          ⟨u₁, u₂, hev₁, hev₂, hu⟩
        exact ⟨u₁, u₂, hev₁, hev₂, (binLogVal_substTy B σ S (m * k) u₁ u₂).mpr hu⟩
  | .lunder A B =>
      have hA : A.arrowRank < (Ty.lunder A B).arrowRank :=
        Nat.lt_succ_of_le (Nat.le_max_left _ _)
      have hB : B.arrowRank < (Ty.lunder A B).arrowRank :=
        Nat.lt_succ_of_le (Nat.le_max_right _ _)
      simp only [Ty.substTy_lunder, binLogVal_lunder_iff, BinLogExpr]
      constructor
      · intro h k w₁ w₂ hw
        rcases h k w₁ w₂ ((binLogVal_substTy A σ S k w₁ w₂).mpr hw) with
          ⟨u₁, u₂, hev₁, hev₂, hu⟩
        exact ⟨u₁, u₂, hev₁, hev₂, (binLogVal_substTy B σ S (k * m) u₁ u₂).mp hu⟩
      · intro h k w₁ w₂ hw
        rcases h k w₁ w₂ ((binLogVal_substTy A σ S k w₁ w₂).mp hw) with
          ⟨u₁, u₂, hev₁, hev₂, hu⟩
        exact ⟨u₁, u₂, hev₁, hev₂, (binLogVal_substTy B σ S (k * m) u₁ u₂).mpr hu⟩
  | .uarrow A B =>
      have hA : A.arrowRank < (Ty.uarrow A B).arrowRank :=
        Nat.lt_succ_of_le (Nat.le_max_left _ _)
      have hB : B.arrowRank < (Ty.uarrow A B).arrowRank :=
        Nat.lt_succ_of_le (Nat.le_max_right _ _)
      simp only [Ty.substTy_uarrow, binLogVal_uarrow_iff, BinLogExpr]
      constructor
      · intro h w₁ w₂ hw
        rcases h w₁ w₂ ((binLogVal_substTy A σ S 1 w₁ w₂).mpr hw) with
          ⟨u₁, u₂, hev₁, hev₂, hu⟩
        exact ⟨u₁, u₂, hev₁, hev₂, (binLogVal_substTy B σ S m u₁ u₂).mp hu⟩
      · intro h w₁ w₂ hw
        rcases h w₁ w₂ ((binLogVal_substTy A σ S 1 w₁ w₂).mp hw) with
          ⟨u₁, u₂, hev₁, hev₂, hu⟩
        exact ⟨u₁, u₂, hev₁, hev₂, (binLogVal_substTy B σ S m u₁ u₂).mpr hu⟩
  | .sum bs =>
      simp only [Ty.substTy_sum, Ty.substTyBranches_eq_map, binLogVal_sum_iff]
      constructor
      · rintro ⟨l, u₁, u₂, A_l', hv₁, hv₂, hlook, hu⟩
        rw [lookup_map_snd (fun X : Ty ↦ X.substTy σ)] at hlook
        cases h0 : bs.lookup l with
        | none => rw [h0] at hlook; cases hlook
        | some A_l =>
            rw [h0] at hlook; simp only [Option.map_some, Option.some.injEq] at hlook
            subst hlook
            have hAl : A_l.arrowRank ≤ (Ty.sum bs).arrowRank := arrowRank_le_sum_of_lookup h0
            have hu₁ : u₁.size < v₁.size := ClosedVal.size_lt_inj hv₁
            exact ⟨l, u₁, u₂, A_l, hv₁, hv₂, h0, (binLogVal_substTy A_l σ S m u₁ u₂).mp hu⟩
      · rintro ⟨l, u₁, u₂, A_l, hv₁, hv₂, h0, hu⟩
        have hAl : A_l.arrowRank ≤ (Ty.sum bs).arrowRank := arrowRank_le_sum_of_lookup h0
        have hu₁ : u₁.size < v₁.size := ClosedVal.size_lt_inj hv₁
        refine ⟨l, u₁, u₂, A_l.substTy σ, hv₁, hv₂, ?_,
          (binLogVal_substTy A_l σ S m u₁ u₂).mpr hu⟩
        rw [lookup_map_snd (fun X : Ty ↦ X.substTy σ), h0]; rfl
  | .all A =>
      have hA : A.arrowRank < (Ty.all A).arrowRank := Nat.lt_succ_self _
      simp only [Ty.substTy_all, binLogVal_all_iff]
      have henv : ∀ R : BinRel M,
          (fun i k w₁ w₂ ↦ BinLogVal sig (liftTySubst σ i) (binTyEnvCons R S) k w₁ w₂) =
          binTyEnvCons R (fun i k w₁ w₂ ↦ BinLogVal sig (σ i) S k w₁ w₂) := by
        intro R
        funext i k w₁ w₂
        cases i with
        | zero => exact propext (binLogVal_tvar_iff sig 0 (binTyEnvCons R S) k w₁ w₂)
        | succ j => exact propext (binLogVal_shift_iff (σ j) R S k w₁ w₂)
      constructor
      · intro h R
        have h1 := (binLogVal_substTy A (liftTySubst σ) (binTyEnvCons R S) m v₁ v₂).mp (h R)
        rwa [henv R] at h1
      · intro h R
        have h1 := h R
        rw [← henv R] at h1
        exact (binLogVal_substTy A (liftTySubst σ) (binTyEnvCons R S) m v₁ v₂).mpr h1
  | .recApp F args =>
      simp only [Ty.substTy_recApp, Ty.substTyList_eq_map, binLogVal_recApp_iff, List.length_map]
      constructor
      · rintro ⟨d, hlook, hlen, hbody⟩
        have hwf := sig.wf F d hlook
        rw [← hlen] at hwf
        rw [← PosTy.subst_substTy d.body σ args hwf] at hbody
        have hrank : (d.body.subst args).arrowRank ≤ (Ty.recApp F args).arrowRank :=
          PosTy.arrowRank_subst_le d.body args
        have hrec : (d.body.subst args).isRecApp < (Ty.recApp F args).isRecApp := by
          rw [PosTy.isRecApp_subst_eq_zero d.contractive args]; exact Nat.zero_lt_one
        exact ⟨d, hlook, hlen, (binLogVal_substTy (d.body.subst args) σ S m v₁ v₂).mp hbody⟩
      · rintro ⟨d, hlook, hlen, hbody⟩
        have hwf := sig.wf F d hlook
        rw [← hlen] at hwf
        have hrank : (d.body.subst args).arrowRank ≤ (Ty.recApp F args).arrowRank :=
          PosTy.arrowRank_subst_le d.body args
        have hrec : (d.body.subst args).isRecApp < (Ty.recApp F args).isRecApp := by
          rw [PosTy.isRecApp_subst_eq_zero d.contractive args]; exact Nat.zero_lt_one
        refine ⟨d, hlook, hlen, ?_⟩
        rw [← PosTy.subst_substTy d.body σ args hwf]
        exact (binLogVal_substTy (d.body.subst args) σ S m v₁ v₂).mpr hbody
termination_by (A.arrowRank, v₁.size, A.isRecApp)
decreasing_by
  all_goals
    first
    | exact binLex3_of_lt (by omega)
    | exact binLex3_of_le_lt (by omega) (by omega)
    | exact binLex3_of_le_eq_lt (by omega) (by omega)

/-- **Binary Compositionality Lemma**: substituting a type `A` for index `0` in `B` agrees with
interpreting index `0` by the binary relation `BinLogVal sig A S`. -/
public theorem binCompositionality {sig : Sig} {M : Type*} [Monoid M]
    (A B : Ty) (S : BinTyEnv M) (m : M) (v₁ v₂ : ClosedVal) :
    BinLogVal sig B (binTyEnvCons (fun k w₁ w₂ ↦ BinLogVal sig A S k w₁ w₂) S) m v₁ v₂ ↔
      BinLogVal sig (Ty.substTy0 A B) S m v₁ v₂ := by
  rw [Ty.substTy0_eq_substTy]
  rw [binLogVal_substTy]
  refine Iff.of_eq (congrArg (fun E : BinTyEnv M ↦ BinLogVal sig B E m v₁ v₂) ?_)
  funext i m' w₁ w₂
  cases i with
  | zero => rfl
  | succ k => symm; exact propext (binLogVal_tvar_iff sig k S m' w₁ w₂)

/-! ### Invariance under equirecursive type equivalence -/

private theorem binLogVal_posTy_subst_congr_aux {sig : Sig} {M : Type*} [Monoid M]
    {args₁ args₂ : List Ty}
    (hargs : ∀ (i : ℕ) (S : BinTyEnv M) (m : M) (v₁ v₂ : ClosedVal),
      BinLogVal sig (args₁.getD i .unit) S m v₁ v₂ ↔
        BinLogVal sig (args₂.getD i .unit) S m v₁ v₂) :
    ∀ (n : ℕ) (v₁ v₂ : ClosedVal), v₁.size ≤ n → ∀ (P : PosTy) (S : BinTyEnv M) (m : M),
      BinLogVal sig (P.subst args₁) S m v₁ v₂ ↔ BinLogVal sig (P.subst args₂) S m v₁ v₂ := by
  intro n
  induction n with
  | zero =>
      intro v₁ _ hv₁
      have hpos : 0 < v₁.size := by
        rcases v₁ with ⟨val, _⟩
        cases val <;> simp <;> omega
      omega
  | succ n ih =>
      have hstep : ∀ (v₁ v₂ : ClosedVal), v₁.size ≤ n + 1 →
          ∀ (P : PosTy) (S : BinTyEnv M) (m : M),
          (∀ F qs, P ≠ .recApp F qs) →
          (BinLogVal sig (P.subst args₁) S m v₁ v₂ ↔ BinLogVal sig (P.subst args₂) S m v₁ v₂) := by
        intro v₁ v₂ hv₁ P S m hnotrec
        cases P with
        | tvar i => exact hargs i S m v₁ v₂
        | unit => rfl
        | fuse Q₁ Q₂ =>
            simp only [PosTy.subst_fuse, binLogVal_fuse_iff]
            constructor
            · rintro ⟨m₁, m₂, hm, a₁, b₁, a₂, b₂, rfl, rfl, ha, hb⟩
              have ha' : a₁.size ≤ n := by
                simp only [ClosedVal.size_pair] at hv₁; omega
              have hb' : b₁.size ≤ n := by
                simp only [ClosedVal.size_pair] at hv₁; omega
              exact ⟨m₁, m₂, hm, a₁, b₁, a₂, b₂, rfl, rfl,
                (ih a₁ a₂ ha' Q₁ S m₁).mp ha, (ih b₁ b₂ hb' Q₂ S m₂).mp hb⟩
            · rintro ⟨m₁, m₂, hm, a₁, b₁, a₂, b₂, rfl, rfl, ha, hb⟩
              have ha' : a₁.size ≤ n := by
                simp only [ClosedVal.size_pair] at hv₁; omega
              have hb' : b₁.size ≤ n := by
                simp only [ClosedVal.size_pair] at hv₁; omega
              exact ⟨m₁, m₂, hm, a₁, b₁, a₂, b₂, rfl, rfl,
                (ih a₁ a₂ ha' Q₁ S m₁).mpr ha, (ih b₁ b₂ hb' Q₂ S m₂).mpr hb⟩
        | twist Q₁ Q₂ =>
            simp only [PosTy.subst_twist, binLogVal_twist_iff]
            constructor
            · rintro ⟨m₁, m₂, hm, a₁, b₁, a₂, b₂, rfl, rfl, ha, hb⟩
              have ha' : a₁.size ≤ n := by
                simp only [ClosedVal.size_pair] at hv₁; omega
              have hb' : b₁.size ≤ n := by
                simp only [ClosedVal.size_pair] at hv₁; omega
              exact ⟨m₁, m₂, hm, a₁, b₁, a₂, b₂, rfl, rfl,
                (ih a₁ a₂ ha' Q₁ S m₁).mp ha, (ih b₁ b₂ hb' Q₂ S m₂).mp hb⟩
            · rintro ⟨m₁, m₂, hm, a₁, b₁, a₂, b₂, rfl, rfl, ha, hb⟩
              have ha' : a₁.size ≤ n := by
                simp only [ClosedVal.size_pair] at hv₁; omega
              have hb' : b₁.size ≤ n := by
                simp only [ClosedVal.size_pair] at hv₁; omega
              exact ⟨m₁, m₂, hm, a₁, b₁, a₂, b₂, rfl, rfl,
                (ih a₁ a₂ ha' Q₁ S m₁).mpr ha, (ih b₁ b₂ hb' Q₂ S m₂).mpr hb⟩
        | sum bs =>
            simp only [PosTy.subst_sum, PosTy.substBranches_eq_map, binLogVal_sum_iff]
            constructor
            · rintro ⟨l, u₁, u₂, A', rfl, rfl, hlook, hu⟩
              rw [lookup_map_snd (fun Q : PosTy ↦ Q.subst args₁)] at hlook
              cases h0 : bs.lookup l with
              | none => rw [h0] at hlook; cases hlook
              | some Q_l =>
                  rw [h0] at hlook; cases hlook
                  have hu' : u₁.size ≤ n := by
                    simp only [ClosedVal.size_inj] at hv₁; omega
                  refine ⟨l, u₁, u₂, Q_l.subst args₂, rfl, rfl, ?_, (ih u₁ u₂ hu' Q_l S m).mp hu⟩
                  rw [lookup_map_snd (fun Q : PosTy ↦ Q.subst args₂), h0]; rfl
            · rintro ⟨l, u₁, u₂, A', rfl, rfl, hlook, hu⟩
              rw [lookup_map_snd (fun Q : PosTy ↦ Q.subst args₂)] at hlook
              cases h0 : bs.lookup l with
              | none => rw [h0] at hlook; cases hlook
              | some Q_l =>
                  rw [h0] at hlook; cases hlook
                  have hu' : u₁.size ≤ n := by
                    simp only [ClosedVal.size_inj] at hv₁; omega
                  refine ⟨l, u₁, u₂, Q_l.subst args₁, rfl, rfl, ?_, (ih u₁ u₂ hu' Q_l S m).mpr hu⟩
                  rw [lookup_map_snd (fun Q : PosTy ↦ Q.subst args₁), h0]; rfl
        | recApp F qs => exact False.elim (hnotrec F qs rfl)
      intro v₁ v₂ hv₁ P S m
      cases P with
      | recApp F qs =>
          simp only [PosTy.subst_recApp, PosTy.substList_eq_map, binLogVal_recApp_iff,
            List.length_map]
          constructor
          · rintro ⟨d, hdef, hqlen, hval⟩
            refine ⟨d, hdef, hqlen, ?_⟩
            rw [← PosTy.subst_substPos] at hval ⊢
            have hnr : ∀ G rs, d.body.substPos qs ≠ .recApp G rs := by
              cases hb : d.body with
              | tvar _ => have hc := d.contractive; rw [hb] at hc; cases hc
              | recApp _ _ => have hc := d.contractive; rw [hb] at hc; cases hc
              | unit | fuse _ _ | twist _ _ | sum _ => intro G rs heq; cases heq
            exact (hstep v₁ v₂ hv₁ (d.body.substPos qs) S m hnr).mp hval
          · rintro ⟨d, hdef, hqlen, hval⟩
            refine ⟨d, hdef, hqlen, ?_⟩
            rw [← PosTy.subst_substPos] at hval ⊢
            have hnr : ∀ G rs, d.body.substPos qs ≠ .recApp G rs := by
              cases hb : d.body with
              | tvar _ => have hc := d.contractive; rw [hb] at hc; cases hc
              | recApp _ _ => have hc := d.contractive; rw [hb] at hc; cases hc
              | unit | fuse _ _ | twist _ _ | sum _ => intro G rs heq; cases heq
            exact (hstep v₁ v₂ hv₁ (d.body.substPos qs) S m hnr).mpr hval
      | tvar i => exact hstep v₁ v₂ hv₁ (.tvar i) S m (by intro _ _ h; cases h)
      | unit => exact hstep v₁ v₂ hv₁ .unit S m (by intro _ _ h; cases h)
      | fuse Q₁ Q₂ => exact hstep v₁ v₂ hv₁ (.fuse Q₁ Q₂) S m (by intro _ _ h; cases h)
      | twist Q₁ Q₂ => exact hstep v₁ v₂ hv₁ (.twist Q₁ Q₂) S m (by intro _ _ h; cases h)
      | sum bs => exact hstep v₁ v₂ hv₁ (.sum bs) S m (by intro _ _ h; cases h)

mutual
/-- Equivalent types define identical binary value logical relations. -/
public theorem TyEquiv.binLogVal_iff {sig : Sig} {M : Type*} [Monoid M]
    {A B : Ty} (h : TyEquiv sig A B) (S : BinTyEnv M) (m : M) (v₁ v₂ : ClosedVal) :
    BinLogVal sig A S m v₁ v₂ ↔ BinLogVal sig B S m v₁ v₂ :=
  match h with
  | .refl _ => Iff.rfl
  | .symm h₁ => (TyEquiv.binLogVal_iff h₁ S m v₁ v₂).symm
  | .trans h₁ h₂ =>
      (TyEquiv.binLogVal_iff h₁ S m v₁ v₂).trans (TyEquiv.binLogVal_iff h₂ S m v₁ v₂)
  | .unfold hdef hlen => by
      rw [binLogVal_recApp_iff]
      exact ⟨fun ⟨d', hd', _, hv⟩ ↦ by rw [hdef] at hd'; cases hd'; exact hv,
        fun hv ↦ ⟨_, hdef, hlen, hv⟩⟩
  | .fuse h₁ h₂ => by
      simp only [binLogVal_fuse_iff]
      constructor
      · rintro ⟨m₁, m₂, hm, a₁, b₁, a₂, b₂, rfl, rfl, ha, hb⟩
        exact ⟨m₁, m₂, hm, a₁, b₁, a₂, b₂, rfl, rfl,
          (TyEquiv.binLogVal_iff h₁ S m₁ a₁ a₂).mp ha,
          (TyEquiv.binLogVal_iff h₂ S m₂ b₁ b₂).mp hb⟩
      · rintro ⟨m₁, m₂, hm, a₁, b₁, a₂, b₂, rfl, rfl, ha, hb⟩
        exact ⟨m₁, m₂, hm, a₁, b₁, a₂, b₂, rfl, rfl,
          (TyEquiv.binLogVal_iff h₁ S m₁ a₁ a₂).mpr ha,
          (TyEquiv.binLogVal_iff h₂ S m₂ b₁ b₂).mpr hb⟩
  | .twist h₁ h₂ => by
      simp only [binLogVal_twist_iff]
      constructor
      · rintro ⟨m₁, m₂, hm, a₁, b₁, a₂, b₂, rfl, rfl, ha, hb⟩
        exact ⟨m₁, m₂, hm, a₁, b₁, a₂, b₂, rfl, rfl,
          (TyEquiv.binLogVal_iff h₁ S m₁ a₁ a₂).mp ha,
          (TyEquiv.binLogVal_iff h₂ S m₂ b₁ b₂).mp hb⟩
      · rintro ⟨m₁, m₂, hm, a₁, b₁, a₂, b₂, rfl, rfl, ha, hb⟩
        exact ⟨m₁, m₂, hm, a₁, b₁, a₂, b₂, rfl, rfl,
          (TyEquiv.binLogVal_iff h₁ S m₁ a₁ a₂).mpr ha,
          (TyEquiv.binLogVal_iff h₂ S m₂ b₁ b₂).mpr hb⟩
  | .rarrow h₁ h₂ => by
      simp only [binLogVal_rarrow_iff, BinLogExpr]
      exact ⟨fun hf k w₁ w₂ hw ↦ by
          rcases hf k w₁ w₂ ((TyEquiv.binLogVal_iff h₁ S k w₁ w₂).mpr hw) with
            ⟨u₁, u₂, hev₁, hev₂, hu⟩
          exact ⟨u₁, u₂, hev₁, hev₂, (TyEquiv.binLogVal_iff h₂ S (m * k) u₁ u₂).mp hu⟩,
        fun hf k w₁ w₂ hw ↦ by
          rcases hf k w₁ w₂ ((TyEquiv.binLogVal_iff h₁ S k w₁ w₂).mp hw) with
            ⟨u₁, u₂, hev₁, hev₂, hu⟩
          exact ⟨u₁, u₂, hev₁, hev₂, (TyEquiv.binLogVal_iff h₂ S (m * k) u₁ u₂).mpr hu⟩⟩
  | .lunder h₁ h₂ => by
      simp only [binLogVal_lunder_iff, BinLogExpr]
      exact ⟨fun hf k w₁ w₂ hw ↦ by
          rcases hf k w₁ w₂ ((TyEquiv.binLogVal_iff h₁ S k w₁ w₂).mpr hw) with
            ⟨u₁, u₂, hev₁, hev₂, hu⟩
          exact ⟨u₁, u₂, hev₁, hev₂, (TyEquiv.binLogVal_iff h₂ S (k * m) u₁ u₂).mp hu⟩,
        fun hf k w₁ w₂ hw ↦ by
          rcases hf k w₁ w₂ ((TyEquiv.binLogVal_iff h₁ S k w₁ w₂).mp hw) with
            ⟨u₁, u₂, hev₁, hev₂, hu⟩
          exact ⟨u₁, u₂, hev₁, hev₂, (TyEquiv.binLogVal_iff h₂ S (k * m) u₁ u₂).mpr hu⟩⟩
  | .uarrow h₁ h₂ => by
      simp only [binLogVal_uarrow_iff, BinLogExpr]
      exact ⟨fun hf w₁ w₂ hw ↦ by
          rcases hf w₁ w₂ ((TyEquiv.binLogVal_iff h₁ S 1 w₁ w₂).mpr hw) with
            ⟨u₁, u₂, hev₁, hev₂, hu⟩
          exact ⟨u₁, u₂, hev₁, hev₂, (TyEquiv.binLogVal_iff h₂ S m u₁ u₂).mp hu⟩,
        fun hf w₁ w₂ hw ↦ by
          rcases hf w₁ w₂ ((TyEquiv.binLogVal_iff h₁ S 1 w₁ w₂).mp hw) with
            ⟨u₁, u₂, hev₁, hev₂, hu⟩
          exact ⟨u₁, u₂, hev₁, hev₂, (TyEquiv.binLogVal_iff h₂ S m u₁ u₂).mpr hu⟩⟩
  | .all h₁ => by
      simp only [binLogVal_all_iff]
      exact ⟨fun hf R ↦ (TyEquiv.binLogVal_iff h₁ (binTyEnvCons R S) m v₁ v₂).mp (hf R),
        fun hf R ↦ (TyEquiv.binLogVal_iff h₁ (binTyEnvCons R S) m v₁ v₂).mpr (hf R)⟩
  | .sum hbs => by
      simp only [binLogVal_sum_iff]
      constructor
      · rintro ⟨l, u₁, u₂, A₁, rfl, rfl, hlook, hval⟩
        rcases (TyEquivBranches.binLogVal_iff hbs l S m u₁ u₂).mp ⟨A₁, hlook, hval⟩ with
          ⟨A₂, hlook₂, hval₂⟩
        exact ⟨l, u₁, u₂, A₂, rfl, rfl, hlook₂, hval₂⟩
      · rintro ⟨l, u₁, u₂, A₂, rfl, rfl, hlook, hval⟩
        rcases (TyEquivBranches.binLogVal_iff hbs l S m u₁ u₂).mpr ⟨A₂, hlook, hval⟩ with
          ⟨A₁, hlook₁, hval₁⟩
        exact ⟨l, u₁, u₂, A₁, rfl, rfl, hlook₁, hval₁⟩
  | .recApp hargs => by
      have ⟨hlen, hget⟩ := TyEquivList.binLogVal_iff (M := M) hargs
      simp only [binLogVal_recApp_iff, hlen]
      constructor
      · rintro ⟨d, hdef, hda, hval⟩
        exact ⟨d, hdef, hda,
          (binLogVal_posTy_subst_congr_aux hget v₁.size v₁ v₂ (Nat.le_refl _) d.body S m).mp hval⟩
      · rintro ⟨d, hdef, hda, hval⟩
        exact ⟨d, hdef, hda,
          (binLogVal_posTy_subst_congr_aux hget v₁.size v₁ v₂ (Nat.le_refl _) d.body S m).mpr hval⟩

private theorem TyEquivBranches.binLogVal_iff {sig : Sig} {M : Type*} [Monoid M]
    {bs₁ bs₂ : List (Label × Ty)} (h : TyEquivBranches sig bs₁ bs₂)
    (l : Label) (S : BinTyEnv M) (m : M) (v₁ v₂ : ClosedVal) :
    (∃ A₁, bs₁.lookup l = some A₁ ∧ BinLogVal sig A₁ S m v₁ v₂) ↔
      (∃ A₂, bs₂.lookup l = some A₂ ∧ BinLogVal sig A₂ S m v₁ v₂) :=
  match h with
  | .nil => Iff.rfl
  | @TyEquivBranches.cons _ l' _ _ _ _ hA hbs => by
      simp only [List.lookup]
      by_cases hll : (l == l') = true
      · simp only [hll, Option.some.injEq, exists_eq_left']
        exact TyEquiv.binLogVal_iff hA S m v₁ v₂
      · have hf : (l == l') = false := Bool.eq_false_iff.mpr hll
        simp only [hf]
        exact TyEquivBranches.binLogVal_iff hbs l S m v₁ v₂

private theorem TyEquivList.binLogVal_iff {sig : Sig} {M : Type*} [Monoid M]
    {args₁ args₂ : List Ty} (h : TyEquivList sig args₁ args₂) :
    args₁.length = args₂.length ∧
      ∀ (i : ℕ) (S : BinTyEnv M) (m : M) (v₁ v₂ : ClosedVal),
        BinLogVal sig (args₁.getD i .unit) S m v₁ v₂ ↔
          BinLogVal sig (args₂.getD i .unit) S m v₁ v₂ :=
  match h with
  | .nil => ⟨rfl, fun _ _ _ _ _ ↦ Iff.rfl⟩
  | .cons hA hrest => by
      have ⟨hlen, hget⟩ := TyEquivList.binLogVal_iff (M := M) hrest
      refine ⟨by simp [hlen], ?_⟩
      intro i S m v₁ v₂
      cases i with
      | zero => exact TyEquiv.binLogVal_iff hA S m v₁ v₂
      | succ j => exact hget j S m v₁ v₂
end

/-- Equivalent types define identical binary expression logical relations. -/
public theorem TyEquiv.binLogExpr_iff {sig : Sig} {M : Type*} [Monoid M]
    {A B : Ty} (h : TyEquiv sig A B) (S : BinTyEnv M) (m : M) (e₁ e₂ : Expr) :
    BinLogExpr sig A S m e₁ e₂ ↔ BinLogExpr sig B S m e₁ e₂ := by
  constructor
  · rintro ⟨v₁, v₂, hev₁, hev₂, hv⟩
    exact ⟨v₁, v₂, hev₁, hev₂, (h.binLogVal_iff S m v₁ v₂).mp hv⟩
  · rintro ⟨v₁, v₂, hev₁, hev₂, hv⟩
    exact ⟨v₁, v₂, hev₁, hev₂, (h.binLogVal_iff S m v₁ v₂).mpr hv⟩

/-! ### Binary context logical relations -/

/-- Binary logical relation for ordered contexts `m ⊩^S (η₁, η₂) ∈ [Ω]`. -/
public inductive BinLogOrdCtx (sig : Sig) {M : Type*} [Monoid M] (S : BinTyEnv M) :
    Ctx → M → List (Var × ClosedVal) → List (Var × ClosedVal) → Prop where
  | nil : BinLogOrdCtx sig S [] 1 [] []
  | cons {x : Var} {A : Ty} {Ω : Ctx} {m₁ m₂ : M} {v₁ v₂ : ClosedVal}
      {η₁ η₂ : List (Var × ClosedVal)} :
      BinLogVal sig A S m₁ v₁ v₂ →
      BinLogOrdCtx sig S Ω m₂ η₁ η₂ →
      BinLogOrdCtx sig S ((x, A) :: Ω) (m₁ * m₂) ((x, v₁) :: η₁) ((x, v₂) :: η₂)

/-- Binary logical relation for unrestricted contexts `1 ⊩^S (θ₁, θ₂) ∈ [Γ]`. -/
public inductive BinLogUnrCtx (sig : Sig) {M : Type*} [Monoid M] (S : BinTyEnv M) :
    Ctx → List (Var × ClosedVal) → List (Var × ClosedVal) → Prop where
  | nil : BinLogUnrCtx sig S [] [] []
  | cons {x : Var} {A : Ty} {Γ : Ctx} {v₁ v₂ : ClosedVal}
      {θ₁ θ₂ : List (Var × ClosedVal)} :
      BinLogVal sig A S 1 v₁ v₂ →
      BinLogUnrCtx sig S Γ θ₁ θ₂ →
      BinLogUnrCtx sig S ((x, A) :: Γ) ((x, v₁) :: θ₁) ((x, v₂) :: θ₂)

/-- Both value environments in `BinLogOrdCtx` have domain equal to `ctxDom Ω`. -/
public theorem BinLogOrdCtx.dom_eq {sig : Sig} {M : Type*} [Monoid M] {S : BinTyEnv M}
    {Ω : Ctx} {m : M} {η₁ η₂ : List (Var × ClosedVal)}
    (h : BinLogOrdCtx sig S Ω m η₁ η₂) :
    η₁.map Prod.fst = ctxDom Ω ∧ η₂.map Prod.fst = ctxDom Ω := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ ih => exact ⟨by simp [ih.1], by simp [ih.2]⟩

/-- Both value environments in `BinLogUnrCtx` have domain equal to `ctxDom Γ`. -/
public theorem BinLogUnrCtx.dom_eq {sig : Sig} {M : Type*} [Monoid M] {S : BinTyEnv M}
    {Γ : Ctx} {θ₁ θ₂ : List (Var × ClosedVal)}
    (h : BinLogUnrCtx sig S Γ θ₁ θ₂) :
    θ₁.map Prod.fst = ctxDom Γ ∧ θ₂.map Prod.fst = ctxDom Γ := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ ih => exact ⟨by simp [ih.1], by simp [ih.2]⟩

/-- Unfolding `BinLogOrdCtx` at a singleton ordered context `[(x, A)]`. -/
public theorem binLogOrdCtx_singleton_iff {sig : Sig} {M : Type*} [Monoid M] {S : BinTyEnv M}
    {x : Var} {A : Ty} {m : M} {η₁ η₂ : List (Var × ClosedVal)} :
    BinLogOrdCtx sig S [(x, A)] m η₁ η₂ ↔
      ∃ v₁ v₂ : ClosedVal, η₁ = [(x, v₁)] ∧ η₂ = [(x, v₂)] ∧ BinLogVal sig A S m v₁ v₂ := by
  constructor
  · intro h
    cases h with
    | cons hv hnil =>
        cases hnil
        exact ⟨_, _, rfl, rfl, by simpa [mul_one] using hv⟩
  · rintro ⟨v₁, v₂, rfl, rfl, hv⟩
    simpa [mul_one] using BinLogOrdCtx.cons hv .nil

/-- Concatenation splits and combines `BinLogOrdCtx`. -/
public theorem binLogOrdCtx_append_iff {sig : Sig} {M : Type*} [Monoid M] {S : BinTyEnv M}
    {Ω₁ Ω₂ : Ctx} {m : M} {η₁ η₂ : List (Var × ClosedVal)} :
    BinLogOrdCtx sig S (Ω₁ ++ Ω₂) m η₁ η₂ ↔
      ∃ m₁ m₂ η₁L η₁R η₂L η₂R,
        m = m₁ * m₂ ∧ η₁ = η₁L ++ η₁R ∧ η₂ = η₂L ++ η₂R ∧
        BinLogOrdCtx sig S Ω₁ m₁ η₁L η₂L ∧ BinLogOrdCtx sig S Ω₂ m₂ η₁R η₂R := by
  induction Ω₁ generalizing m η₁ η₂ with
  | nil =>
      constructor
      · intro h
        exact ⟨1, m, [], η₁, [], η₂, (one_mul m).symm, rfl, rfl, .nil, h⟩
      · rintro ⟨m₁, m₂, η₁L, η₁R, η₂L, η₂R, rfl, rfl, rfl, h1, h2⟩
        cases h1
        simpa [one_mul] using h2
  | cons p Ω₁' ih =>
      rcases p with ⟨x, A⟩
      constructor
      · intro h
        cases h with
        | @cons _ _ _ ma mrest v₁ v₂ t₁ t₂ hv hrest =>
            rcases (ih.mp hrest) with ⟨m₁, m₂, η₁L, η₁R, η₂L, η₂R, rfl, rfl, rfl, h1, h2⟩
            exact ⟨ma * m₁, m₂, (x, v₁) :: η₁L, η₁R, (x, v₂) :: η₂L, η₂R,
              (mul_assoc ma m₁ m₂).symm, rfl, rfl, .cons hv h1, h2⟩
      · rintro ⟨m₁, m₂, η₁L, η₁R, η₂L, η₂R, rfl, rfl, rfl, h1, h2⟩
        cases h1 with
        | @cons _ _ _ ma m1' v₁ v₂ t₁ t₂ hv h1' =>
            rw [mul_assoc]
            exact .cons hv (ih.mpr ⟨m1', m₂, t₁, η₁R, t₂, η₂R, rfl, rfl, rfl, h1', h2⟩)

/-- Shifting a binary ordered context relation preserves satisfaction. -/
public theorem BinLogOrdCtx.shift {sig : Sig} {M : Type*} [Monoid M] {S : BinTyEnv M}
    {R : BinRel M} {Ω : Ctx} {m : M} {η₁ η₂ : List (Var × ClosedVal)}
    (h : BinLogOrdCtx sig S Ω m η₁ η₂) :
    BinLogOrdCtx sig (binTyEnvCons R S) (ctxShift Ω) m η₁ η₂ := by
  induction h with
  | nil => exact .nil
  | cons hv _ ih => exact .cons ((binLogVal_shift_iff _ R S _ _ _).mpr hv) ih

/-- Shifting a binary unrestricted context relation preserves satisfaction. -/
public theorem BinLogUnrCtx.shift {sig : Sig} {M : Type*} [Monoid M] {S : BinTyEnv M}
    {R : BinRel M} {Γ : Ctx} {θ₁ θ₂ : List (Var × ClosedVal)}
    (h : BinLogUnrCtx sig S Γ θ₁ θ₂) :
    BinLogUnrCtx sig (binTyEnvCons R S) (ctxShift Γ) θ₁ θ₂ := by
  induction h with
  | nil => exact .nil
  | cons hv _ ih => exact .cons ((binLogVal_shift_iff _ R S _ _ _).mpr hv) ih

/-- Context equivalence preserves `BinLogOrdCtx`. -/
public theorem BinLogOrdCtx.conv {sig : Sig} {M : Type*} [Monoid M] {S : BinTyEnv M}
    {Ω₁ Ω₂ : Ctx} {m : M} {η₁ η₂ : List (Var × ClosedVal)}
    (h : BinLogOrdCtx sig S Ω₁ m η₁ η₂) (heq : CtxEquiv sig Ω₁ Ω₂) :
    BinLogOrdCtx sig S Ω₂ m η₁ η₂ := by
  induction h generalizing Ω₂ with
  | nil => cases heq; exact .nil
  | cons hv _ ih =>
      cases heq with
      | cons hp hrest =>
          rcases hp with ⟨hname, hty⟩
          cases hname
          exact .cons ((hty.binLogVal_iff S _ _ _).mp hv) (ih hrest)

/-- Context equivalence preserves `BinLogUnrCtx`. -/
public theorem BinLogUnrCtx.conv {sig : Sig} {M : Type*} [Monoid M] {S : BinTyEnv M}
    {Γ₁ Γ₂ : Ctx} {θ₁ θ₂ : List (Var × ClosedVal)}
    (h : BinLogUnrCtx sig S Γ₁ θ₁ θ₂) (heq : CtxEquiv sig Γ₁ Γ₂) :
    BinLogUnrCtx sig S Γ₂ θ₁ θ₂ := by
  induction h generalizing Γ₂ with
  | nil => cases heq; exact .nil
  | cons hv _ ih =>
      cases heq with
      | cons hp hrest =>
          rcases hp with ⟨hname, hty⟩
          cases hname
          exact .cons ((hty.binLogVal_iff S _ _ _).mp hv) (ih hrest)

/-- Lookup in `BinLogUnrCtx` produces related closed values at monoid identity `1`. -/
public theorem BinLogUnrCtx.lookup_rel {sig : Sig} {M : Type*} [Monoid M] {S : BinTyEnv M}
    {Γ : Ctx} {θ₁ θ₂ : List (Var × ClosedVal)} (h : BinLogUnrCtx sig S Γ θ₁ θ₂)
    {x : Var} {A : Ty} (hlook : Γ.lookup x = some A) :
    ∃ v₁ v₂ : ClosedVal, θ₁.lookup x = some v₁ ∧ θ₂.lookup x = some v₂ ∧
      BinLogVal sig A S 1 v₁ v₂ := by
  induction h with
  | nil => simp [List.lookup] at hlook
  | @cons y B Γ' v₁ v₂ t₁ t₂ hv _ ih =>
      simp only [List.lookup] at hlook ⊢
      cases hbeq : (x == y)
      · rw [hbeq] at hlook; exact ih hlook
      · rw [hbeq] at hlook
        injection hlook with hB
        subst hB
        exact ⟨v₁, v₂, rfl, rfl, hv⟩

/-- In a commutative monoid, swapping two adjacent distinct bindings preserves `BinLogOrdCtx` and
both lookup functions. -/
public theorem BinLogOrdCtx.exchange_of_comm {sig : Sig} {M : Type*} [Monoid M]
    (hcomm : ∀ a b : M, a * b = b * a) {S : BinTyEnv M}
    {Ω_L Ω_R : Ctx} {x y : Var} {A B : Ty} {m : M} {η₁ η₂ : List (Var × ClosedVal)}
    (hxy : x ≠ y)
    (h : BinLogOrdCtx sig S (Ω_L ++ [(x, A), (y, B)] ++ Ω_R) m η₁ η₂) :
    ∃ η₁' η₂' : List (Var × ClosedVal),
      (∀ z, η₁'.lookup z = η₁.lookup z) ∧
      (∀ z, η₂'.lookup z = η₂.lookup z) ∧
      BinLogOrdCtx sig S (Ω_L ++ [(y, B), (x, A)] ++ Ω_R) m η₁' η₂' := by
  rcases binLogOrdCtx_append_iff.mp h with ⟨mLM, mR, η₁LM, η₁R, η₂LM, η₂R, rfl, rfl, rfl, hLM, hR⟩
  rcases binLogOrdCtx_append_iff.mp hLM with
    ⟨mL, mM, η₁L, η₁M, η₂L, η₂M, rfl, rfl, rfl, hL, hM⟩
  cases hM with
  | @cons _ _ _ mx mrest vx₁ vx₂ t₁ t₂ hvx hM2 =>
      cases hM2 with
      | @cons _ _ _ my m1 vy₁ vy₂ t₁' t₂' hvy hnil =>
          cases hnil
          refine ⟨η₁L ++ [(y, vy₁), (x, vx₁)] ++ η₁R, η₂L ++ [(y, vy₂), (x, vx₂)] ++ η₂R,
            ?_, ?_, ?_⟩
          · intro z
            simp only [List.append_assoc]
            by_cases hmem : z ∈ η₁L.map Prod.fst
            · rw [lookup_append_of_mem_left hmem, lookup_append_of_mem_left hmem]
            · rw [lookup_append_right hmem, lookup_append_right hmem]
              by_cases hzx : z = x
              · subst hzx
                have hne : (z == y) = false := beq_false_of_ne hxy
                simp [List.lookup, hne]
              · by_cases hzy : z = y
                · subst hzy
                  have hne : (z == x) = false := beq_false_of_ne hzx
                  simp [List.lookup, hne]
                · have hbx : (z == x) = false := beq_false_of_ne hzx
                  have hby : (z == y) = false := beq_false_of_ne hzy
                  simp [List.lookup, hbx, hby]
          · intro z
            simp only [List.append_assoc]
            by_cases hmem : z ∈ η₂L.map Prod.fst
            · rw [lookup_append_of_mem_left hmem, lookup_append_of_mem_left hmem]
            · rw [lookup_append_right hmem, lookup_append_right hmem]
              by_cases hzx : z = x
              · subst hzx
                have hne : (z == y) = false := beq_false_of_ne hxy
                simp [List.lookup, hne]
              · by_cases hzy : z = y
                · subst hzy
                  have hne : (z == x) = false := beq_false_of_ne hzx
                  simp [List.lookup, hne]
                · have hbx : (z == x) = false := beq_false_of_ne hzx
                  have hby : (z == y) = false := beq_false_of_ne hzy
                  simp [List.lookup, hbx, hby]
          · apply binLogOrdCtx_append_iff.mpr
            refine ⟨mL * (my * (mx * 1)), mR, η₁L ++ [(y, vy₁), (x, vx₁)], η₁R,
              η₂L ++ [(y, vy₂), (x, vx₂)], η₂R, ?_, rfl, rfl, ?_, hR⟩
            · simp only [mul_one, hcomm mx my]
            · apply binLogOrdCtx_append_iff.mpr
              exact ⟨mL, my * (mx * 1), η₁L, [(y, vy₁), (x, vx₁)], η₂L, [(y, vy₂), (x, vx₂)],
                rfl, rfl, rfl, hL, .cons hvy (.cons hvx .nil)⟩

end

end Papers.arxiv_2503_03153
