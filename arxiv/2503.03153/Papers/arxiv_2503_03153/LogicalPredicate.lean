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
public import Papers.arxiv_2503_03153.Semantics
public import Papers.arxiv_2503_03153.Typing
import Mathlib.Algebra.FreeMonoid.Basic

/-!
# Algebraic Unary Logical Predicate, Compositionality, and Section 3 Examples

Monoid-parameterized unary logical predicates `m ⊩^S v ∈ [A]` and `m ⊩^S e ∈ ⟦A⟧` of
C. B. Aberlé, Chris Martens, and Frank Pfenning, *Substructural Parametricity*
(`arXiv:2503.03153`, Sections 3, 4, 5, 6, and 9).

## Main definitions

- `Papers.arxiv_2503_03153.SemRel`, `TyEnv`: semantic type-variable interpretations
  `M → ClosedVal → Prop`.
- `Papers.arxiv_2503_03153.LogVal`, `LogExpr`: nested-inductive algebraic logical predicates for
  closed values and closed expressions (Sections 3, 5, 6, 9).
- `Papers.arxiv_2503_03153.LogOrdCtx`, `LogUnrCtx`: logical predicates for ordered and
  unrestricted closing substitutions (Sections 4, 5, 6).
- `Papers.arxiv_2503_03153.pairLam`, `swapPairLam`, `fstDupLam`, `sndDupLam`, `ordPairTy`,
  `unrPairTy`: canonical pair expressions and polymorphic pair types.

## Main results

- `Papers.arxiv_2503_03153.compositionality`: Compositionality Lemma (`lm:compositionality`,
  Sections 4 and 6).
- `Papers.arxiv_2503_03153.TyEquiv.logVal_iff`: invariance of `LogVal` under equirecursive type
  equivalence.
- `Papers.arxiv_2503_03153.pairLam_mem_logExpr`: Theorem (`ex:isin`, Section 3).
- `Papers.arxiv_2503_03153.mustbe_ordered_pair_of_logExpr`, `not_extEq_swap_ordered_pair`:
  Theorem (`ex:mustbe`, Section 3).
-/

public section

namespace Papers.arxiv_2503_03153

/-- A semantic type candidate: a relation between monoid elements and closed values. -/
public abbrev SemRel (M : Type*) : Type _ := M → ClosedVal → Prop

/-- Type-variable interpretation mapping De Bruijn type variables to semantic relations. -/
public abbrev TyEnv (M : Type*) : Type _ := ℕ → SemRel M

/-- Extending a type-variable interpretation at index `0`. -/
@[expose] public def tyEnvCons {M : Type*} (R : SemRel M) (S : TyEnv M) : TyEnv M
  | 0 => R
  | k + 1 => S k

/-- Evaluating `tyEnvCons R S` at index `0`. -/
@[simp] public theorem tyEnvCons_zero {M : Type*} (R : SemRel M) (S : TyEnv M) :
    tyEnvCons R S 0 = R := rfl

/-- Evaluating `tyEnvCons R S` at index `k + 1`. -/
@[simp] public theorem tyEnvCons_succ {M : Type*} (R : SemRel M) (S : TyEnv M) (k : ℕ) :
    tyEnvCons R S (k + 1) = S k := rfl

/-- Empty (vacuous) type-variable interpretation for closed types. -/
@[expose] public def emptyTyEnv (M : Type*) : TyEnv M := fun _ _ _ ↦ False

private theorem lex3_of_lt {a₁ a₂ b₁ b₂ c₁ c₂ : ℕ} (ha : a₁ < a₂) :
    Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (a₁, b₁, c₁) (a₂, b₂, c₂) :=
  Prod.Lex.left _ _ ha

private theorem lex3_of_le_lt {a₁ a₂ b₁ b₂ c₁ c₂ : ℕ} (ha : a₁ ≤ a₂) (hb : b₁ < b₂) :
    Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (a₁, b₁, c₁) (a₂, b₂, c₂) := by
  rcases Nat.lt_or_eq_of_le ha with hlt | rfl
  · exact Prod.Lex.left _ _ hlt
  · exact Prod.Lex.right _ (Prod.Lex.left _ _ hb)

private theorem lex3_of_le_eq_lt {a₁ a₂ b c₁ c₂ : ℕ} (ha : a₁ ≤ a₂) (hc : c₁ < c₂) :
    Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (a₁, b, c₁) (a₂, b, c₂) := by
  rcases Nat.lt_or_eq_of_le ha with hlt | rfl
  · exact Prod.Lex.left _ _ hlt
  · exact Prod.Lex.right _ (Prod.Lex.right _ hc)

/-- Algebraic unary logical predicate `m ⊩^S v ∈ [A]` on closed values, defined by well-founded
nested induction on `(A.arrowRank, v.size, A.isRecApp)` (Sections 3, 5, 6, 9). -/
public def LogVal (sig : Sig) {M : Type*} [Monoid M]
    (A : Ty) (S : TyEnv M) (m : M) (v : ClosedVal) : Prop :=
  match A with
  | .tvar i => S i m v
  | .unit => m = 1 ∧ v.val = .unit
  | .fuse A B =>
      match h : v.val with
      | .pair v₁ v₂ =>
          have hA : A.arrowRank ≤ (Ty.fuse A B).arrowRank := Nat.le_max_left _ _
          have hB : B.arrowRank ≤ (Ty.fuse A B).arrowRank := Nat.le_max_right _ _
          have hv₁ : v₁.size < v.size := ClosedVal.size_lt_of_pair_left h
          have hv₂ : v₂.size < v.size := ClosedVal.size_lt_of_pair_right h
          ∃ m₁ m₂ : M, m = m₁ * m₂ ∧
            LogVal sig A S m₁ ⟨v₁, Val.closed_pair_left (h ▸ v.closed)⟩ ∧
            LogVal sig B S m₂ ⟨v₂, Val.closed_pair_right (h ▸ v.closed)⟩
      | _ => False
  | .twist A B =>
      match h : v.val with
      | .pair v₁ v₂ =>
          have hA : A.arrowRank ≤ (Ty.twist A B).arrowRank := Nat.le_max_left _ _
          have hB : B.arrowRank ≤ (Ty.twist A B).arrowRank := Nat.le_max_right _ _
          have hv₁ : v₁.size < v.size := ClosedVal.size_lt_of_pair_left h
          have hv₂ : v₂.size < v.size := ClosedVal.size_lt_of_pair_right h
          ∃ m₁ m₂ : M, m = m₂ * m₁ ∧
            LogVal sig A S m₁ ⟨v₁, Val.closed_pair_left (h ▸ v.closed)⟩ ∧
            LogVal sig B S m₂ ⟨v₂, Val.closed_pair_right (h ▸ v.closed)⟩
      | _ => False
  | .rarrow A B =>
      have hA : A.arrowRank < (Ty.rarrow A B).arrowRank :=
        Nat.lt_succ_of_le (Nat.le_max_left _ _)
      have hB : B.arrowRank < (Ty.rarrow A B).arrowRank :=
        Nat.lt_succ_of_le (Nat.le_max_right _ _)
      ∀ (k : M) (w : ClosedVal), LogVal sig A S k w →
        ∃ u : ClosedVal, Eval (.app v.toExpr w.toExpr) u.val ∧ LogVal sig B S (m * k) u
  | .lunder A B =>
      have hA : A.arrowRank < (Ty.lunder A B).arrowRank :=
        Nat.lt_succ_of_le (Nat.le_max_left _ _)
      have hB : B.arrowRank < (Ty.lunder A B).arrowRank :=
        Nat.lt_succ_of_le (Nat.le_max_right _ _)
      ∀ (k : M) (w : ClosedVal), LogVal sig A S k w →
        ∃ u : ClosedVal, Eval (.app v.toExpr w.toExpr) u.val ∧ LogVal sig B S (k * m) u
  | .uarrow A B =>
      have hA : A.arrowRank < (Ty.uarrow A B).arrowRank :=
        Nat.lt_succ_of_le (Nat.le_max_left _ _)
      have hB : B.arrowRank < (Ty.uarrow A B).arrowRank :=
        Nat.lt_succ_of_le (Nat.le_max_right _ _)
      ∀ (w : ClosedVal), LogVal sig A S 1 w →
        ∃ u : ClosedVal, Eval (.app v.toExpr w.toExpr) u.val ∧ LogVal sig B S m u
  | .all A =>
      have hA : A.arrowRank < (Ty.all A).arrowRank := Nat.lt_succ_self _
      ∀ (R : SemRel M), LogVal sig A (tyEnvCons R S) m v
  | .sum bs =>
      match h : v.val with
      | .inj l v' =>
          match hlook : bs.lookup l with
          | some A =>
              have hA : A.arrowRank ≤ (Ty.sum bs).arrowRank :=
                arrowRank_le_sum_of_lookup hlook
              have hv' : v'.size < v.size := ClosedVal.size_lt_of_inj h
              LogVal sig A S m ⟨v', Val.closed_inj (h ▸ v.closed)⟩
          | none => False
      | _ => False
  | .recApp F args =>
      match hdef : sig.defs F with
      | some d =>
          if args.length = d.arity then
            have hrank : (d.body.subst args).arrowRank ≤ (Ty.recApp F args).arrowRank :=
              d.body.arrowRank_subst_le args
            have hrec : (d.body.subst args).isRecApp < (Ty.recApp F args).isRecApp := by
              rw [PosTy.isRecApp_subst_eq_zero d.contractive args]; exact Nat.zero_lt_one
            LogVal sig (d.body.subst args) S m v
          else False
      | none => False
termination_by (A.arrowRank, v.size, A.isRecApp)
decreasing_by
  all_goals try simp only [ClosedVal.size_mk] at *
  all_goals first
    | exact lex3_of_lt (by omega)
    | exact lex3_of_le_lt (by omega) (by omega)
    | exact lex3_of_le_eq_lt (by omega) (by omega)

/-- Algebraic unary logical predicate `m ⊩^S e ∈ ⟦A⟧` on closed expressions (Section 3). -/
@[expose] public def LogExpr (sig : Sig) {M : Type*} [Monoid M]
    (A : Ty) (S : TyEnv M) (m : M) (e : Expr) : Prop :=
  ∃ v : ClosedVal, Eval e v.val ∧ LogVal sig A S m v

/-- Characterization of `LogVal` at a type variable. -/
public theorem logVal_tvar_iff {sig : Sig} {M : Type*} [Monoid M]
    {i : ℕ} {S : TyEnv M} {m : M} {v : ClosedVal} :
    LogVal sig (.tvar i) S m v ↔ S i m v := by
  rw [LogVal]

/-- Characterization of `LogVal` at `1`. -/
public theorem logVal_unit_iff {sig : Sig} {M : Type*} [Monoid M]
    {S : TyEnv M} {m : M} {v : ClosedVal} :
    LogVal sig .unit S m v ↔ m = 1 ∧ v.val = .unit := by
  rw [LogVal]

/-- Characterization of `LogVal` at `A • B`. -/
public theorem logVal_fuse_iff {sig : Sig} {M : Type*} [Monoid M]
    {A B : Ty} {S : TyEnv M} {m : M} {v : ClosedVal} :
    LogVal sig (.fuse A B) S m v ↔
      ∃ m₁ m₂ : M, m = m₁ * m₂ ∧ ∃ v₁ v₂ : ClosedVal, v = ClosedVal.pair v₁ v₂ ∧
        LogVal sig A S m₁ v₁ ∧ LogVal sig B S m₂ v₂ := by
  rw [LogVal]
  rcases v with ⟨val, hcl⟩
  cases val with
  | pair v₁ v₂ =>
      constructor
      · rintro ⟨m₁, m₂, hm, h₁, h₂⟩
        exact ⟨m₁, m₂, hm, ⟨v₁, Val.closed_pair_left hcl⟩, ⟨v₂, Val.closed_pair_right hcl⟩,
          rfl, h₁, h₂⟩
      · rintro ⟨m₁, m₂, hm, ⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩, heq, h₁, h₂⟩
        cases heq
        exact ⟨m₁, m₂, hm, h₁, h₂⟩
  | _ =>
      constructor
      · intro h; cases h
      · rintro ⟨_, _, _, _, _, heq, _, _⟩; cases heq

/-- Characterization of `LogVal` at `A ∘ B`. -/
public theorem logVal_twist_iff {sig : Sig} {M : Type*} [Monoid M]
    {A B : Ty} {S : TyEnv M} {m : M} {v : ClosedVal} :
    LogVal sig (.twist A B) S m v ↔
      ∃ m₁ m₂ : M, m = m₂ * m₁ ∧ ∃ v₁ v₂ : ClosedVal, v = ClosedVal.pair v₁ v₂ ∧
        LogVal sig A S m₁ v₁ ∧ LogVal sig B S m₂ v₂ := by
  rw [LogVal]
  rcases v with ⟨val, hcl⟩
  cases val with
  | pair v₁ v₂ =>
      constructor
      · rintro ⟨m₁, m₂, hm, h₁, h₂⟩
        exact ⟨m₁, m₂, hm, ⟨v₁, Val.closed_pair_left hcl⟩, ⟨v₂, Val.closed_pair_right hcl⟩,
          rfl, h₁, h₂⟩
      · rintro ⟨m₁, m₂, hm, ⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩, heq, h₁, h₂⟩
        cases heq
        exact ⟨m₁, m₂, hm, h₁, h₂⟩
  | _ =>
      constructor
      · intro h; cases h
      · rintro ⟨_, _, _, _, _, heq, _, _⟩; cases heq

/-- Characterization of `LogVal` at `A ↠ B`. -/
public theorem logVal_rarrow_iff {sig : Sig} {M : Type*} [Monoid M]
    {A B : Ty} {S : TyEnv M} {m : M} {v : ClosedVal} :
    LogVal sig (.rarrow A B) S m v ↔
      ∀ (k : M) (w : ClosedVal), LogVal sig A S k w →
        LogExpr sig B S (m * k) (.app v.toExpr w.toExpr) := by
  rw [LogVal]; rfl

/-- Characterization of `LogVal` at `A ↣ B`. -/
public theorem logVal_lunder_iff {sig : Sig} {M : Type*} [Monoid M]
    {A B : Ty} {S : TyEnv M} {m : M} {v : ClosedVal} :
    LogVal sig (.lunder A B) S m v ↔
      ∀ (k : M) (w : ClosedVal), LogVal sig A S k w →
        LogExpr sig B S (k * m) (.app v.toExpr w.toExpr) := by
  rw [LogVal]; rfl

/-- Characterization of `LogVal` at `A → B`. -/
public theorem logVal_uarrow_iff {sig : Sig} {M : Type*} [Monoid M]
    {A B : Ty} {S : TyEnv M} {m : M} {v : ClosedVal} :
    LogVal sig (.uarrow A B) S m v ↔
      ∀ (w : ClosedVal), LogVal sig A S 1 w →
        LogExpr sig B S m (.app v.toExpr w.toExpr) := by
  rw [LogVal]; rfl

/-- Characterization of `LogVal` at `∀ α. A`. -/
public theorem logVal_all_iff {sig : Sig} {M : Type*} [Monoid M]
    {A : Ty} {S : TyEnv M} {m : M} {v : ClosedVal} :
    LogVal sig (.all A) S m v ↔ ∀ (R : SemRel M), LogVal sig A (tyEnvCons R S) m v := by
  rw [LogVal]

/-- Characterization of `LogVal` at `⊕{l : A_l}`. -/
public theorem logVal_sum_iff {sig : Sig} {M : Type*} [Monoid M]
    {bs : List (Label × Ty)} {S : TyEnv M} {m : M} {v : ClosedVal} :
    LogVal sig (.sum bs) S m v ↔
      ∃ (l : Label) (v' : ClosedVal) (A : Ty),
        v = ClosedVal.inj l v' ∧ bs.lookup l = some A ∧ LogVal sig A S m v' := by
  rcases v with ⟨val, hcl⟩
  rw [LogVal]
  cases val with
  | inj l v' =>
      dsimp only
      split
      · rename_i A hlook
        constructor
        · intro h
          exact ⟨l, ⟨v', Val.closed_inj hcl⟩, A, rfl, hlook, h⟩
        · rintro ⟨l', ⟨u, hu⟩, A', heq, hlook', h⟩
          cases heq
          rw [hlook] at hlook'; cases hlook'
          exact h
      · rename_i hlook
        constructor
        · intro h; cases h
        · rintro ⟨l', v'', A, heq, hlook', _⟩
          cases heq
          rw [hlook] at hlook'; cases hlook'
  | _ =>
      dsimp only
      constructor
      · intro h; cases h
      · rintro ⟨_, _, _, heq, _, _⟩; cases heq

/-- Characterization of `LogVal` at an equirecursive type application `F[θ]`. -/
public theorem logVal_recApp_iff {sig : Sig} {M : Type*} [Monoid M]
    {F : TypeName} {args : List Ty} {S : TyEnv M} {m : M} {v : ClosedVal} :
    LogVal sig (.recApp F args) S m v ↔
      ∃ d : TypeDef, sig.defs F = some d ∧ args.length = d.arity ∧
        LogVal sig (d.body.subst args) S m v := by
  rw [LogVal]
  split
  · rename_i d hdef
    by_cases hlen : args.length = d.arity
    · simp only [hlen, ↓reduceIte]
      constructor
      · intro h; exact ⟨d, hdef, rfl, h⟩
      · rintro ⟨d', hd', _, h⟩; rw [hdef] at hd'; cases hd'; exact h
    · simp only [hlen, ↓reduceIte]
      constructor
      · intro h; cases h
      · rintro ⟨d', hd', hlen', _⟩; rw [hdef] at hd'; cases hd'; exact False.elim (hlen hlen')
  · rename_i hdef
    constructor
    · intro h; cases h
    · rintro ⟨d, hd, _, _⟩; rw [hdef] at hd; cases hd

/-- Any closed value in `[A]` is also in `⟦A⟧`. -/
public theorem LogVal.toLogExpr {sig : Sig} {M : Type*} [Monoid M]
    {A : Ty} {S : TyEnv M} {m : M} {v : ClosedVal} (h : LogVal sig A S m v) :
    LogExpr sig A S m v.toExpr :=
  ⟨v, eval_closedVal v, h⟩

/-- Renaming type variables in `LogVal` corresponds to precomposing the type environment `S`. -/
public theorem logVal_rename {sig : Sig} {M : Type*} [Monoid M]
    (A : Ty) (f : ℕ → ℕ) (S : TyEnv M) (m : M) (v : ClosedVal) :
    LogVal sig (A.rename f) S m v ↔ LogVal sig A (fun i ↦ S (f i)) m v := by
  match A with
  | .tvar i => simp only [Ty.rename_tvar, logVal_tvar_iff]
  | .unit => simp only [Ty.rename_unit, logVal_unit_iff]
  | .fuse A B =>
      simp only [Ty.rename_fuse, logVal_fuse_iff]
      constructor
      · rintro ⟨m₁, m₂, hm, v₁, v₂, hv, h₁, h₂⟩
        have hA : A.arrowRank ≤ (Ty.fuse A B).arrowRank := Nat.le_max_left _ _
        have hB : B.arrowRank ≤ (Ty.fuse A B).arrowRank := Nat.le_max_right _ _
        have hv₁ : v₁.size < v.size := ClosedVal.size_lt_pair_left hv
        have hv₂ : v₂.size < v.size := ClosedVal.size_lt_pair_right hv
        exact ⟨m₁, m₂, hm, v₁, v₂, hv, (logVal_rename A f S m₁ v₁).mp h₁,
          (logVal_rename B f S m₂ v₂).mp h₂⟩
      · rintro ⟨m₁, m₂, hm, v₁, v₂, hv, h₁, h₂⟩
        have hA : A.arrowRank ≤ (Ty.fuse A B).arrowRank := Nat.le_max_left _ _
        have hB : B.arrowRank ≤ (Ty.fuse A B).arrowRank := Nat.le_max_right _ _
        have hv₁ : v₁.size < v.size := ClosedVal.size_lt_pair_left hv
        have hv₂ : v₂.size < v.size := ClosedVal.size_lt_pair_right hv
        exact ⟨m₁, m₂, hm, v₁, v₂, hv, (logVal_rename A f S m₁ v₁).mpr h₁,
          (logVal_rename B f S m₂ v₂).mpr h₂⟩
  | .twist A B =>
      simp only [Ty.rename_twist, logVal_twist_iff]
      constructor
      · rintro ⟨m₁, m₂, hm, v₁, v₂, hv, h₁, h₂⟩
        have hA : A.arrowRank ≤ (Ty.twist A B).arrowRank := Nat.le_max_left _ _
        have hB : B.arrowRank ≤ (Ty.twist A B).arrowRank := Nat.le_max_right _ _
        have hv₁ : v₁.size < v.size := ClosedVal.size_lt_pair_left hv
        have hv₂ : v₂.size < v.size := ClosedVal.size_lt_pair_right hv
        exact ⟨m₁, m₂, hm, v₁, v₂, hv, (logVal_rename A f S m₁ v₁).mp h₁,
          (logVal_rename B f S m₂ v₂).mp h₂⟩
      · rintro ⟨m₁, m₂, hm, v₁, v₂, hv, h₁, h₂⟩
        have hA : A.arrowRank ≤ (Ty.twist A B).arrowRank := Nat.le_max_left _ _
        have hB : B.arrowRank ≤ (Ty.twist A B).arrowRank := Nat.le_max_right _ _
        have hv₁ : v₁.size < v.size := ClosedVal.size_lt_pair_left hv
        have hv₂ : v₂.size < v.size := ClosedVal.size_lt_pair_right hv
        exact ⟨m₁, m₂, hm, v₁, v₂, hv, (logVal_rename A f S m₁ v₁).mpr h₁,
          (logVal_rename B f S m₂ v₂).mpr h₂⟩
  | .rarrow A B =>
      have hA : A.arrowRank < (Ty.rarrow A B).arrowRank :=
        Nat.lt_succ_of_le (Nat.le_max_left _ _)
      have hB : B.arrowRank < (Ty.rarrow A B).arrowRank :=
        Nat.lt_succ_of_le (Nat.le_max_right _ _)
      simp only [Ty.rename_rarrow, logVal_rarrow_iff, LogExpr]
      constructor
      · intro h k w hw
        rcases h k w ((logVal_rename A f S k w).mpr hw) with ⟨u, hev, hu⟩
        exact ⟨u, hev, (logVal_rename B f S (m * k) u).mp hu⟩
      · intro h k w hw
        rcases h k w ((logVal_rename A f S k w).mp hw) with ⟨u, hev, hu⟩
        exact ⟨u, hev, (logVal_rename B f S (m * k) u).mpr hu⟩
  | .lunder A B =>
      have hA : A.arrowRank < (Ty.lunder A B).arrowRank :=
        Nat.lt_succ_of_le (Nat.le_max_left _ _)
      have hB : B.arrowRank < (Ty.lunder A B).arrowRank :=
        Nat.lt_succ_of_le (Nat.le_max_right _ _)
      simp only [Ty.rename_lunder, logVal_lunder_iff, LogExpr]
      constructor
      · intro h k w hw
        rcases h k w ((logVal_rename A f S k w).mpr hw) with ⟨u, hev, hu⟩
        exact ⟨u, hev, (logVal_rename B f S (k * m) u).mp hu⟩
      · intro h k w hw
        rcases h k w ((logVal_rename A f S k w).mp hw) with ⟨u, hev, hu⟩
        exact ⟨u, hev, (logVal_rename B f S (k * m) u).mpr hu⟩
  | .uarrow A B =>
      have hA : A.arrowRank < (Ty.uarrow A B).arrowRank :=
        Nat.lt_succ_of_le (Nat.le_max_left _ _)
      have hB : B.arrowRank < (Ty.uarrow A B).arrowRank :=
        Nat.lt_succ_of_le (Nat.le_max_right _ _)
      simp only [Ty.rename_uarrow, logVal_uarrow_iff, LogExpr]
      constructor
      · intro h w hw
        rcases h w ((logVal_rename A f S 1 w).mpr hw) with ⟨u, hev, hu⟩
        exact ⟨u, hev, (logVal_rename B f S m u).mp hu⟩
      · intro h w hw
        rcases h w ((logVal_rename A f S 1 w).mp hw) with ⟨u, hev, hu⟩
        exact ⟨u, hev, (logVal_rename B f S m u).mpr hu⟩
  | .all A =>
      have hA : A.arrowRank < (Ty.all A).arrowRank := Nat.lt_succ_self _
      simp only [Ty.rename_all, logVal_all_iff]
      constructor
      · intro h R
        have h1 := (logVal_rename A (fun i ↦ match i with | 0 => 0 | k + 1 => f k + 1)
          (tyEnvCons R S) m v).mp (h R)
        have henv : (fun i ↦ tyEnvCons R S (match i with | 0 => 0 | k + 1 => f k + 1)) =
            tyEnvCons R (fun i ↦ S (f i)) := by
          funext i; cases i <;> rfl
        rwa [henv] at h1
      · intro h R
        have h1 := h R
        have henv : (fun i ↦ tyEnvCons R S (match i with | 0 => 0 | k + 1 => f k + 1)) =
            tyEnvCons R (fun i ↦ S (f i)) := by
          funext i; cases i <;> rfl
        rw [← henv] at h1
        exact (logVal_rename A (fun i ↦ match i with | 0 => 0 | k + 1 => f k + 1)
          (tyEnvCons R S) m v).mpr h1
  | .sum bs =>
      simp only [Ty.rename_sum, Ty.renameBranches_eq_map, logVal_sum_iff]
      constructor
      · rintro ⟨l, v', A', hv, hlook, hval⟩
        rw [lookup_map_snd (fun X : Ty ↦ X.rename f)] at hlook
        cases h0 : bs.lookup l with
        | none => rw [h0] at hlook; cases hlook
        | some A =>
            rw [h0] at hlook
            cases hlook
            have hA : A.arrowRank ≤ (Ty.sum bs).arrowRank := arrowRank_le_sum_of_lookup h0
            have hv' : v'.size < v.size := ClosedVal.size_lt_inj hv
            exact ⟨l, v', A, hv, h0, (logVal_rename A f S m v').mp hval⟩
      · rintro ⟨l, v', A, hv, hlook, hval⟩
        have hA : A.arrowRank ≤ (Ty.sum bs).arrowRank := arrowRank_le_sum_of_lookup hlook
        have hv' : v'.size < v.size := ClosedVal.size_lt_inj hv
        refine ⟨l, v', A.rename f, hv, ?_, (logVal_rename A f S m v').mpr hval⟩
        rw [lookup_map_snd (fun X : Ty ↦ X.rename f), hlook]; rfl
  | .recApp F args =>
      simp only [Ty.rename_recApp, Ty.renameList_eq_map, logVal_recApp_iff, List.length_map]
      constructor
      · rintro ⟨d, hdef, hlen, hval⟩
        have hwf := sig.wf F d hdef
        rw [← hlen] at hwf
        rw [← PosTy.subst_rename d.body f args hwf] at hval
        have hrank : (d.body.subst args).arrowRank ≤ (Ty.recApp F args).arrowRank :=
          d.body.arrowRank_subst_le args
        have hrec : (d.body.subst args).isRecApp < (Ty.recApp F args).isRecApp := by
          rw [PosTy.isRecApp_subst_eq_zero d.contractive args]; exact Nat.zero_lt_one
        exact ⟨d, hdef, hlen, (logVal_rename (d.body.subst args) f S m v).mp hval⟩
      · rintro ⟨d, hdef, hlen, hval⟩
        have hwf := sig.wf F d hdef
        rw [← hlen] at hwf
        have hrank : (d.body.subst args).arrowRank ≤ (Ty.recApp F args).arrowRank :=
          d.body.arrowRank_subst_le args
        have hrec : (d.body.subst args).isRecApp < (Ty.recApp F args).isRecApp := by
          rw [PosTy.isRecApp_subst_eq_zero d.contractive args]; exact Nat.zero_lt_one
        refine ⟨d, hdef, hlen, ?_⟩
        rw [← PosTy.subst_rename d.body f args hwf]
        exact (logVal_rename (d.body.subst args) f S m v).mpr hval
termination_by (A.arrowRank, v.size, A.isRecApp)
decreasing_by
  all_goals first
    | exact lex3_of_lt (by omega)
    | exact lex3_of_le_lt (by omega) (by omega)
    | exact lex3_of_le_eq_lt (by omega) (by omega)

/-- Weakening under a fresh type variable binder. -/
public theorem logVal_shift_iff {sig : Sig} {M : Type*} [Monoid M]
    (A : Ty) (R : SemRel M) (S : TyEnv M) (m : M) (v : ClosedVal) :
    LogVal sig A.shift (tyEnvCons R S) m v ↔ LogVal sig A S m v :=
  logVal_rename A (· + 1) (tyEnvCons R S) m v

/-- General type substitution lemma for `LogVal` (simultaneous compositionality). -/
public theorem logVal_substTy {sig : Sig} {M : Type*} [Monoid M]
    (B : Ty) (σ : ℕ → Ty) (S : TyEnv M) (m : M) (v : ClosedVal) :
    LogVal sig (B.substTy σ) S m v ↔
      LogVal sig B (fun i m' v' ↦ LogVal sig (σ i) S m' v') m v := by
  match B with
  | .tvar i => simp only [Ty.substTy_tvar, logVal_tvar_iff]
  | .unit => simp only [Ty.substTy_unit, logVal_unit_iff]
  | .fuse A B =>
      simp only [Ty.substTy_fuse, logVal_fuse_iff]
      constructor
      · rintro ⟨m₁, m₂, hm, v₁, v₂, hv, h₁, h₂⟩
        have hA : A.arrowRank ≤ (Ty.fuse A B).arrowRank := Nat.le_max_left _ _
        have hB : B.arrowRank ≤ (Ty.fuse A B).arrowRank := Nat.le_max_right _ _
        have hv₁ : v₁.size < v.size := ClosedVal.size_lt_pair_left hv
        have hv₂ : v₂.size < v.size := ClosedVal.size_lt_pair_right hv
        exact ⟨m₁, m₂, hm, v₁, v₂, hv, (logVal_substTy A σ S m₁ v₁).mp h₁,
          (logVal_substTy B σ S m₂ v₂).mp h₂⟩
      · rintro ⟨m₁, m₂, hm, v₁, v₂, hv, h₁, h₂⟩
        have hA : A.arrowRank ≤ (Ty.fuse A B).arrowRank := Nat.le_max_left _ _
        have hB : B.arrowRank ≤ (Ty.fuse A B).arrowRank := Nat.le_max_right _ _
        have hv₁ : v₁.size < v.size := ClosedVal.size_lt_pair_left hv
        have hv₂ : v₂.size < v.size := ClosedVal.size_lt_pair_right hv
        exact ⟨m₁, m₂, hm, v₁, v₂, hv, (logVal_substTy A σ S m₁ v₁).mpr h₁,
          (logVal_substTy B σ S m₂ v₂).mpr h₂⟩
  | .twist A B =>
      simp only [Ty.substTy_twist, logVal_twist_iff]
      constructor
      · rintro ⟨m₁, m₂, hm, v₁, v₂, hv, h₁, h₂⟩
        have hA : A.arrowRank ≤ (Ty.twist A B).arrowRank := Nat.le_max_left _ _
        have hB : B.arrowRank ≤ (Ty.twist A B).arrowRank := Nat.le_max_right _ _
        have hv₁ : v₁.size < v.size := ClosedVal.size_lt_pair_left hv
        have hv₂ : v₂.size < v.size := ClosedVal.size_lt_pair_right hv
        exact ⟨m₁, m₂, hm, v₁, v₂, hv, (logVal_substTy A σ S m₁ v₁).mp h₁,
          (logVal_substTy B σ S m₂ v₂).mp h₂⟩
      · rintro ⟨m₁, m₂, hm, v₁, v₂, hv, h₁, h₂⟩
        have hA : A.arrowRank ≤ (Ty.twist A B).arrowRank := Nat.le_max_left _ _
        have hB : B.arrowRank ≤ (Ty.twist A B).arrowRank := Nat.le_max_right _ _
        have hv₁ : v₁.size < v.size := ClosedVal.size_lt_pair_left hv
        have hv₂ : v₂.size < v.size := ClosedVal.size_lt_pair_right hv
        exact ⟨m₁, m₂, hm, v₁, v₂, hv, (logVal_substTy A σ S m₁ v₁).mpr h₁,
          (logVal_substTy B σ S m₂ v₂).mpr h₂⟩
  | .rarrow A B =>
      have hA : A.arrowRank < (Ty.rarrow A B).arrowRank :=
        Nat.lt_succ_of_le (Nat.le_max_left _ _)
      have hB : B.arrowRank < (Ty.rarrow A B).arrowRank :=
        Nat.lt_succ_of_le (Nat.le_max_right _ _)
      simp only [Ty.substTy_rarrow, logVal_rarrow_iff, LogExpr]
      constructor
      · intro h k w hw
        rcases h k w ((logVal_substTy A σ S k w).mpr hw) with ⟨u, hev, hu⟩
        exact ⟨u, hev, (logVal_substTy B σ S (m * k) u).mp hu⟩
      · intro h k w hw
        rcases h k w ((logVal_substTy A σ S k w).mp hw) with ⟨u, hev, hu⟩
        exact ⟨u, hev, (logVal_substTy B σ S (m * k) u).mpr hu⟩
  | .lunder A B =>
      have hA : A.arrowRank < (Ty.lunder A B).arrowRank :=
        Nat.lt_succ_of_le (Nat.le_max_left _ _)
      have hB : B.arrowRank < (Ty.lunder A B).arrowRank :=
        Nat.lt_succ_of_le (Nat.le_max_right _ _)
      simp only [Ty.substTy_lunder, logVal_lunder_iff, LogExpr]
      constructor
      · intro h k w hw
        rcases h k w ((logVal_substTy A σ S k w).mpr hw) with ⟨u, hev, hu⟩
        exact ⟨u, hev, (logVal_substTy B σ S (k * m) u).mp hu⟩
      · intro h k w hw
        rcases h k w ((logVal_substTy A σ S k w).mp hw) with ⟨u, hev, hu⟩
        exact ⟨u, hev, (logVal_substTy B σ S (k * m) u).mpr hu⟩
  | .uarrow A B =>
      have hA : A.arrowRank < (Ty.uarrow A B).arrowRank :=
        Nat.lt_succ_of_le (Nat.le_max_left _ _)
      have hB : B.arrowRank < (Ty.uarrow A B).arrowRank :=
        Nat.lt_succ_of_le (Nat.le_max_right _ _)
      simp only [Ty.substTy_uarrow, logVal_uarrow_iff, LogExpr]
      constructor
      · intro h w hw
        rcases h w ((logVal_substTy A σ S 1 w).mpr hw) with ⟨u, hev, hu⟩
        exact ⟨u, hev, (logVal_substTy B σ S m u).mp hu⟩
      · intro h w hw
        rcases h w ((logVal_substTy A σ S 1 w).mp hw) with ⟨u, hev, hu⟩
        exact ⟨u, hev, (logVal_substTy B σ S m u).mpr hu⟩
  | .all A =>
      have hA : A.arrowRank < (Ty.all A).arrowRank := Nat.lt_succ_self _
      simp only [Ty.substTy_all, logVal_all_iff]
      have henv : ∀ R : SemRel M,
          (fun i m' v' ↦ LogVal sig (liftTySubst σ i) (tyEnvCons R S) m' v') =
          tyEnvCons R (fun i m' v' ↦ LogVal sig (σ i) S m' v') := by
        intro R
        funext i m' v'
        cases i with
        | zero => exact propext logVal_tvar_iff
        | succ k => exact propext (logVal_shift_iff (σ k) R S m' v')
      constructor
      · intro h R
        have h1 := (logVal_substTy A (liftTySubst σ) (tyEnvCons R S) m v).mp (h R)
        rwa [henv R] at h1
      · intro h R
        have h1 := h R
        rw [← henv R] at h1
        exact (logVal_substTy A (liftTySubst σ) (tyEnvCons R S) m v).mpr h1
  | .sum bs =>
      simp only [Ty.substTy_sum, Ty.substTyBranches_eq_map, logVal_sum_iff]
      constructor
      · rintro ⟨l, v', A', hv, hlook, hval⟩
        rw [lookup_map_snd (fun X : Ty ↦ X.substTy σ)] at hlook
        cases h0 : bs.lookup l with
        | none => rw [h0] at hlook; cases hlook
        | some A =>
            rw [h0] at hlook; cases hlook
            have hA : A.arrowRank ≤ (Ty.sum bs).arrowRank := arrowRank_le_sum_of_lookup h0
            have hv' : v'.size < v.size := ClosedVal.size_lt_inj hv
            exact ⟨l, v', A, hv, h0, (logVal_substTy A σ S m v').mp hval⟩
      · rintro ⟨l, v', A, hv, hlook, hval⟩
        have hA : A.arrowRank ≤ (Ty.sum bs).arrowRank := arrowRank_le_sum_of_lookup hlook
        have hv' : v'.size < v.size := ClosedVal.size_lt_inj hv
        refine ⟨l, v', A.substTy σ, hv, ?_, (logVal_substTy A σ S m v').mpr hval⟩
        rw [lookup_map_snd (fun X : Ty ↦ X.substTy σ), hlook]; rfl
  | .recApp F args =>
      simp only [Ty.substTy_recApp, Ty.substTyList_eq_map, logVal_recApp_iff, List.length_map]
      constructor
      · rintro ⟨d, hdef, hlen, hval⟩
        have hwf := sig.wf F d hdef
        rw [← hlen] at hwf
        rw [← PosTy.subst_substTy d.body σ args hwf] at hval
        have hrank : (d.body.subst args).arrowRank ≤ (Ty.recApp F args).arrowRank :=
          d.body.arrowRank_subst_le args
        have hrec : (d.body.subst args).isRecApp < (Ty.recApp F args).isRecApp := by
          rw [PosTy.isRecApp_subst_eq_zero d.contractive args]; exact Nat.zero_lt_one
        exact ⟨d, hdef, hlen, (logVal_substTy (d.body.subst args) σ S m v).mp hval⟩
      · rintro ⟨d, hdef, hlen, hval⟩
        have hwf := sig.wf F d hdef
        rw [← hlen] at hwf
        have hrank : (d.body.subst args).arrowRank ≤ (Ty.recApp F args).arrowRank :=
          d.body.arrowRank_subst_le args
        have hrec : (d.body.subst args).isRecApp < (Ty.recApp F args).isRecApp := by
          rw [PosTy.isRecApp_subst_eq_zero d.contractive args]; exact Nat.zero_lt_one
        refine ⟨d, hdef, hlen, ?_⟩
        rw [← PosTy.subst_substTy d.body σ args hwf]
        exact (logVal_substTy (d.body.subst args) σ S m v).mpr hval
termination_by (B.arrowRank, v.size, B.isRecApp)
decreasing_by
  all_goals first
    | exact lex3_of_lt (by omega)
    | exact lex3_of_le_lt (by omega) (by omega)
    | exact lex3_of_le_eq_lt (by omega) (by omega)

/-- **Compositionality Lemma** (`lm:compositionality`, Sections 4 and 6 of `arXiv:2503.03153`):
defining `R_A` by `k R_A w ↔ k ⊩^S w ∈ [A]`, we have
`m ⊩^{S, α ↦ R_A} v ∈ [B(α)] ↔ m ⊩^S v ∈ [B(A)]`, including for purely positive equirecursive
types. -/
public theorem compositionality {sig : Sig} {M : Type*} [Monoid M]
    (A B : Ty) (S : TyEnv M) (m : M) (v : ClosedVal) :
    LogVal sig B (tyEnvCons (fun k w ↦ LogVal sig A S k w) S) m v ↔
      LogVal sig (Ty.substTy0 A B) S m v := by
  rw [Ty.substTy0_eq_substTy]
  rw [logVal_substTy]
  refine Iff.of_eq (congrArg (fun E : TyEnv M ↦ LogVal sig B E m v) ?_)
  funext i m' v'
  cases i with
  | zero => rfl
  | succ k => symm; exact propext logVal_tvar_iff

private theorem logVal_posTy_subst_congr_aux {sig : Sig} {M : Type*} [Monoid M]
    {args₁ args₂ : List Ty}
    (hargs : ∀ (i : ℕ) (S : TyEnv M) (m : M) (v : ClosedVal),
      LogVal sig (args₁.getD i .unit) S m v ↔ LogVal sig (args₂.getD i .unit) S m v) :
    ∀ (n : ℕ) (v : ClosedVal), v.size ≤ n → ∀ (P : PosTy) (S : TyEnv M) (m : M),
      LogVal sig (P.subst args₁) S m v ↔ LogVal sig (P.subst args₂) S m v := by
  intro n
  induction n with
  | zero =>
      intro v hv
      have hpos : 0 < v.size := by
        rcases v with ⟨val, _⟩
        cases val <;> simp <;> omega
      omega
  | succ n ih =>
      have hstep : ∀ (v : ClosedVal), v.size ≤ n + 1 → ∀ (Q : PosTy) (S : TyEnv M) (m : M),
          (∀ F qs, Q ≠ .recApp F qs) →
          (LogVal sig (Q.subst args₁) S m v ↔ LogVal sig (Q.subst args₂) S m v) := by
        intro v hv Q S m hnotrec
        cases Q with
        | tvar i => exact hargs i S m v
        | unit => exact Iff.rfl
        | fuse Q₁ Q₂ =>
            simp only [PosTy.subst_fuse, logVal_fuse_iff]
            constructor
            · rintro ⟨m₁, m₂, hm, v₁, v₂, rfl, h₁, h₂⟩
              have hv₁ : v₁.size ≤ n := by
                simp only [ClosedVal.size_pair] at hv; omega
              have hv₂ : v₂.size ≤ n := by
                simp only [ClosedVal.size_pair] at hv; omega
              exact ⟨m₁, m₂, hm, v₁, v₂, rfl, (ih v₁ hv₁ Q₁ S m₁).mp h₁,
                (ih v₂ hv₂ Q₂ S m₂).mp h₂⟩
            · rintro ⟨m₁, m₂, hm, v₁, v₂, rfl, h₁, h₂⟩
              have hv₁ : v₁.size ≤ n := by
                simp only [ClosedVal.size_pair] at hv; omega
              have hv₂ : v₂.size ≤ n := by
                simp only [ClosedVal.size_pair] at hv; omega
              exact ⟨m₁, m₂, hm, v₁, v₂, rfl, (ih v₁ hv₁ Q₁ S m₁).mpr h₁,
                (ih v₂ hv₂ Q₂ S m₂).mpr h₂⟩
        | twist Q₁ Q₂ =>
            simp only [PosTy.subst_twist, logVal_twist_iff]
            constructor
            · rintro ⟨m₁, m₂, hm, v₁, v₂, rfl, h₁, h₂⟩
              have hv₁ : v₁.size ≤ n := by
                simp only [ClosedVal.size_pair] at hv; omega
              have hv₂ : v₂.size ≤ n := by
                simp only [ClosedVal.size_pair] at hv; omega
              exact ⟨m₁, m₂, hm, v₁, v₂, rfl, (ih v₁ hv₁ Q₁ S m₁).mp h₁,
                (ih v₂ hv₂ Q₂ S m₂).mp h₂⟩
            · rintro ⟨m₁, m₂, hm, v₁, v₂, rfl, h₁, h₂⟩
              have hv₁ : v₁.size ≤ n := by
                simp only [ClosedVal.size_pair] at hv; omega
              have hv₂ : v₂.size ≤ n := by
                simp only [ClosedVal.size_pair] at hv; omega
              exact ⟨m₁, m₂, hm, v₁, v₂, rfl, (ih v₁ hv₁ Q₁ S m₁).mpr h₁,
                (ih v₂ hv₂ Q₂ S m₂).mpr h₂⟩
        | sum bs =>
            simp only [PosTy.subst_sum, PosTy.substBranches_eq_map, logVal_sum_iff]
            constructor
            · rintro ⟨l, v', A', rfl, hlook, hval⟩
              rw [lookup_map_snd (fun Q : PosTy ↦ Q.subst args₁)] at hlook
              cases h0 : bs.lookup l with
              | none => rw [h0] at hlook; cases hlook
              | some Q_l =>
                  rw [h0] at hlook; cases hlook
                  have hv' : v'.size ≤ n := by
                    simp only [ClosedVal.size_inj] at hv; omega
                  refine ⟨l, v', Q_l.subst args₂, rfl, ?_, (ih v' hv' Q_l S m).mp hval⟩
                  rw [lookup_map_snd (fun Q : PosTy ↦ Q.subst args₂), h0]; rfl
            · rintro ⟨l, v', A', rfl, hlook, hval⟩
              rw [lookup_map_snd (fun Q : PosTy ↦ Q.subst args₂)] at hlook
              cases h0 : bs.lookup l with
              | none => rw [h0] at hlook; cases hlook
              | some Q_l =>
                  rw [h0] at hlook; cases hlook
                  have hv' : v'.size ≤ n := by
                    simp only [ClosedVal.size_inj] at hv; omega
                  refine ⟨l, v', Q_l.subst args₁, rfl, ?_, (ih v' hv' Q_l S m).mpr hval⟩
                  rw [lookup_map_snd (fun Q : PosTy ↦ Q.subst args₁), h0]; rfl
        | recApp F qs => exact False.elim (hnotrec F qs rfl)
      intro v hv P S m
      cases P with
      | recApp F qs =>
          simp only [PosTy.subst_recApp, PosTy.substList_eq_map, logVal_recApp_iff, List.length_map]
          constructor
          · rintro ⟨d, hdef, hqlen, hval⟩
            refine ⟨d, hdef, hqlen, ?_⟩
            rw [← PosTy.subst_substPos] at hval ⊢
            have hnr : ∀ G rs, d.body.substPos qs ≠ .recApp G rs := by
              cases hb : d.body with
              | tvar _ => have hc := d.contractive; rw [hb] at hc; cases hc
              | recApp _ _ => have hc := d.contractive; rw [hb] at hc; cases hc
              | unit | fuse _ _ | twist _ _ | sum _ => intro G rs heq; cases heq
            exact (hstep v hv (d.body.substPos qs) S m hnr).mp hval
          · rintro ⟨d, hdef, hqlen, hval⟩
            refine ⟨d, hdef, hqlen, ?_⟩
            rw [← PosTy.subst_substPos] at hval ⊢
            have hnr : ∀ G rs, d.body.substPos qs ≠ .recApp G rs := by
              cases hb : d.body with
              | tvar _ => have hc := d.contractive; rw [hb] at hc; cases hc
              | recApp _ _ => have hc := d.contractive; rw [hb] at hc; cases hc
              | unit | fuse _ _ | twist _ _ | sum _ => intro G rs heq; cases heq
            exact (hstep v hv (d.body.substPos qs) S m hnr).mpr hval
      | tvar i => exact hstep v hv (.tvar i) S m (by intro _ _ h; cases h)
      | unit => exact hstep v hv .unit S m (by intro _ _ h; cases h)
      | fuse Q₁ Q₂ => exact hstep v hv (.fuse Q₁ Q₂) S m (by intro _ _ h; cases h)
      | twist Q₁ Q₂ => exact hstep v hv (.twist Q₁ Q₂) S m (by intro _ _ h; cases h)
      | sum bs => exact hstep v hv (.sum bs) S m (by intro _ _ h; cases h)

mutual
/-- Equirecursive type equivalence preserves `LogVal` pointwise. -/
public theorem TyEquiv.logVal_iff {sig : Sig} {M : Type*} [Monoid M]
    {A B : Ty} (h : TyEquiv sig A B) (S : TyEnv M) (m : M) (v : ClosedVal) :
    LogVal sig A S m v ↔ LogVal sig B S m v :=
  match h with
  | .refl _ => Iff.rfl
  | .symm h₁ => (TyEquiv.logVal_iff h₁ S m v).symm
  | .trans h₁ h₂ => (TyEquiv.logVal_iff h₁ S m v).trans (TyEquiv.logVal_iff h₂ S m v)
  | .unfold hdef hlen => by
      rw [logVal_recApp_iff]
      exact ⟨fun ⟨d', hd', _, hv⟩ ↦ by rw [hdef] at hd'; cases hd'; exact hv,
        fun hv ↦ ⟨_, hdef, hlen, hv⟩⟩
  | .fuse h₁ h₂ => by
      simp only [logVal_fuse_iff]
      constructor
      · rintro ⟨m₁, m₂, hm, v₁, v₂, rfl, hv₁, hv₂⟩
        exact ⟨m₁, m₂, hm, v₁, v₂, rfl, (TyEquiv.logVal_iff h₁ S m₁ v₁).mp hv₁,
          (TyEquiv.logVal_iff h₂ S m₂ v₂).mp hv₂⟩
      · rintro ⟨m₁, m₂, hm, v₁, v₂, rfl, hv₁, hv₂⟩
        exact ⟨m₁, m₂, hm, v₁, v₂, rfl, (TyEquiv.logVal_iff h₁ S m₁ v₁).mpr hv₁,
          (TyEquiv.logVal_iff h₂ S m₂ v₂).mpr hv₂⟩
  | .twist h₁ h₂ => by
      simp only [logVal_twist_iff]
      constructor
      · rintro ⟨m₁, m₂, hm, v₁, v₂, rfl, hv₁, hv₂⟩
        exact ⟨m₁, m₂, hm, v₁, v₂, rfl, (TyEquiv.logVal_iff h₁ S m₁ v₁).mp hv₁,
          (TyEquiv.logVal_iff h₂ S m₂ v₂).mp hv₂⟩
      · rintro ⟨m₁, m₂, hm, v₁, v₂, rfl, hv₁, hv₂⟩
        exact ⟨m₁, m₂, hm, v₁, v₂, rfl, (TyEquiv.logVal_iff h₁ S m₁ v₁).mpr hv₁,
          (TyEquiv.logVal_iff h₂ S m₂ v₂).mpr hv₂⟩
  | .rarrow h₁ h₂ => by
      simp only [logVal_rarrow_iff, LogExpr]
      exact ⟨fun hf k w hw ↦ by
          rcases hf k w ((TyEquiv.logVal_iff h₁ S k w).mpr hw) with ⟨u, hev, hu⟩
          exact ⟨u, hev, (TyEquiv.logVal_iff h₂ S (m * k) u).mp hu⟩,
        fun hf k w hw ↦ by
          rcases hf k w ((TyEquiv.logVal_iff h₁ S k w).mp hw) with ⟨u, hev, hu⟩
          exact ⟨u, hev, (TyEquiv.logVal_iff h₂ S (m * k) u).mpr hu⟩⟩
  | .lunder h₁ h₂ => by
      simp only [logVal_lunder_iff, LogExpr]
      exact ⟨fun hf k w hw ↦ by
          rcases hf k w ((TyEquiv.logVal_iff h₁ S k w).mpr hw) with ⟨u, hev, hu⟩
          exact ⟨u, hev, (TyEquiv.logVal_iff h₂ S (k * m) u).mp hu⟩,
        fun hf k w hw ↦ by
          rcases hf k w ((TyEquiv.logVal_iff h₁ S k w).mp hw) with ⟨u, hev, hu⟩
          exact ⟨u, hev, (TyEquiv.logVal_iff h₂ S (k * m) u).mpr hu⟩⟩
  | .uarrow h₁ h₂ => by
      simp only [logVal_uarrow_iff, LogExpr]
      exact ⟨fun hf w hw ↦ by
          rcases hf w ((TyEquiv.logVal_iff h₁ S 1 w).mpr hw) with ⟨u, hev, hu⟩
          exact ⟨u, hev, (TyEquiv.logVal_iff h₂ S m u).mp hu⟩,
        fun hf w hw ↦ by
          rcases hf w ((TyEquiv.logVal_iff h₁ S 1 w).mp hw) with ⟨u, hev, hu⟩
          exact ⟨u, hev, (TyEquiv.logVal_iff h₂ S m u).mpr hu⟩⟩
  | .all h₁ => by
      simp only [logVal_all_iff]
      exact ⟨fun hf R ↦ (TyEquiv.logVal_iff h₁ (tyEnvCons R S) m v).mp (hf R),
        fun hf R ↦ (TyEquiv.logVal_iff h₁ (tyEnvCons R S) m v).mpr (hf R)⟩
  | .sum hbs => by
      simp only [logVal_sum_iff]
      constructor
      · rintro ⟨l, v', A₁, rfl, hlook, hval⟩
        rcases (TyEquivBranches.logVal_iff hbs l S m v').mp ⟨A₁, hlook, hval⟩ with
          ⟨A₂, hlook₂, hval₂⟩
        exact ⟨l, v', A₂, rfl, hlook₂, hval₂⟩
      · rintro ⟨l, v', A₂, rfl, hlook, hval⟩
        rcases (TyEquivBranches.logVal_iff hbs l S m v').mpr ⟨A₂, hlook, hval⟩ with
          ⟨A₁, hlook₁, hval₁⟩
        exact ⟨l, v', A₁, rfl, hlook₁, hval₁⟩
  | .recApp hargs => by
      have ⟨hlen, hget⟩ := TyEquivList.logVal_iff (M := M) hargs
      simp only [logVal_recApp_iff, hlen]
      constructor
      · rintro ⟨d, hdef, hda, hval⟩
        exact ⟨d, hdef, hda,
          (logVal_posTy_subst_congr_aux hget v.size v (Nat.le_refl _) d.body S m).mp hval⟩
      · rintro ⟨d, hdef, hda, hval⟩
        exact ⟨d, hdef, hda,
          (logVal_posTy_subst_congr_aux hget v.size v (Nat.le_refl _) d.body S m).mpr hval⟩

private theorem TyEquivBranches.logVal_iff {sig : Sig} {M : Type*} [Monoid M]
    {bs₁ bs₂ : List (Label × Ty)} (h : TyEquivBranches sig bs₁ bs₂)
    (l : Label) (S : TyEnv M) (m : M) (v : ClosedVal) :
    (∃ A₁, bs₁.lookup l = some A₁ ∧ LogVal sig A₁ S m v) ↔
      (∃ A₂, bs₂.lookup l = some A₂ ∧ LogVal sig A₂ S m v) :=
  match h with
  | .nil => Iff.rfl
  | @TyEquivBranches.cons _ l' _ _ _ _ hA hbs => by
      simp only [List.lookup]
      by_cases hll : (l == l') = true
      · simp only [hll, Option.some.injEq, exists_eq_left']
        exact TyEquiv.logVal_iff hA S m v
      · have hf : (l == l') = false := Bool.eq_false_iff.mpr hll
        simp only [hf]
        exact TyEquivBranches.logVal_iff hbs l S m v

private theorem TyEquivList.logVal_iff {sig : Sig} {M : Type*} [Monoid M]
    {args₁ args₂ : List Ty} (h : TyEquivList sig args₁ args₂) :
    args₁.length = args₂.length ∧
      ∀ (i : ℕ) (S : TyEnv M) (m : M) (v : ClosedVal),
        LogVal sig (args₁.getD i .unit) S m v ↔ LogVal sig (args₂.getD i .unit) S m v :=
  match h with
  | .nil => ⟨rfl, fun _ _ _ _ ↦ Iff.rfl⟩
  | .cons hA hrest => by
      have ⟨hlen, hget⟩ := TyEquivList.logVal_iff (M := M) hrest
      refine ⟨by simp [hlen], fun i S m v ↦ ?_⟩
      cases i with
      | zero => exact TyEquiv.logVal_iff hA S m v
      | succ k => exact hget k S m v
end

/-- Equirecursive type equivalence preserves `LogExpr`. -/
public theorem TyEquiv.logExpr_iff {sig : Sig} {M : Type*} [Monoid M]
    {A B : Ty} (h : TyEquiv sig A B) (S : TyEnv M) (m : M) (e : Expr) :
    LogExpr sig A S m e ↔ LogExpr sig B S m e := by
  simp only [LogExpr]
  exact ⟨fun ⟨v, hev, hv⟩ ↦ ⟨v, hev, (h.logVal_iff S m v).mp hv⟩,
    fun ⟨v, hev, hv⟩ ↦ ⟨v, hev, (h.logVal_iff S m v).mpr hv⟩⟩

/-- Logical predicate for ordered closing substitutions `m ⊩^S η ∈ [Ω]` (Section 4). -/
public inductive LogOrdCtx (sig : Sig) {M : Type*} [Monoid M] (S : TyEnv M) :
    Ctx → M → List (Var × ClosedVal) → Prop where
  | nil : LogOrdCtx sig S [] 1 []
  | cons {x : Var} {A : Ty} {Ω : Ctx} {m₁ m₂ : M} {v : ClosedVal}
      {η : List (Var × ClosedVal)} :
      LogVal sig A S m₁ v →
      LogOrdCtx sig S Ω m₂ η →
      LogOrdCtx sig S ((x, A) :: Ω) (m₁ * m₂) ((x, v) :: η)

/-- Logical predicate for unrestricted closing substitutions `ε ⊩^S θ ∈ [Γ]` (Section 5). -/
@[expose] public def LogUnrCtx (sig : Sig) {M : Type*} [Monoid M] (S : TyEnv M)
    (Γ : Ctx) (θ : List (Var × ClosedVal)) : Prop :=
  List.Forall₂ (fun p q ↦ p.1 = q.1 ∧ LogVal sig p.2 S 1 q.2) Γ θ

/-- Canonical pair-forming lambda `λ x. λ y. (x, y)` (Section 3). -/
@[expose] public def pairLam : Expr := .lam "x" (.lam "y" (.pair (.var "x") (.var "y")))

/-- Swapped pair-forming lambda `λ x. λ y. (y, x)` (Sections 3 and 5). -/
@[expose] public def swapPairLam : Expr := .lam "x" (.lam "y" (.pair (.var "y") (.var "x")))

/-- First-duplicating pair lambda `λ x. λ y. (x, x)` (Section 5). -/
@[expose] public def fstDupLam : Expr := .lam "x" (.lam "y" (.pair (.var "x") (.var "x")))

/-- Second-duplicating pair lambda `λ x. λ y. (y, y)` (Section 5). -/
@[expose] public def sndDupLam : Expr := .lam "x" (.lam "y" (.pair (.var "y") (.var "y")))

/-- Ordered polymorphic pair type `∀ α. α ↠ (α ↠ (α • α))` (Sections 3 and 4). -/
@[expose] public def ordPairTy : Ty :=
  .all (.rarrow (.tvar 0) (.rarrow (.tvar 0) (.fuse (.tvar 0) (.tvar 0))))

/-- Unrestricted polymorphic pair type `∀ α. α → (α → (α • α))` (Section 5). -/
@[expose] public def unrPairTy : Ty :=
  .all (.uarrow (.tvar 0) (.uarrow (.tvar 0) (.fuse (.tvar 0) (.tvar 0))))

/-- Structural characterization of `ordPairTy`. -/
public theorem ordPairTy_eq :
    ordPairTy = .all (.rarrow (.tvar 0) (.rarrow (.tvar 0) (.fuse (.tvar 0) (.tvar 0)))) := rfl

/-- Structural characterization of `unrPairTy`. -/
public theorem unrPairTy_eq :
    unrPairTy = .all (.uarrow (.tvar 0) (.uarrow (.tvar 0) (.fuse (.tvar 0) (.tvar 0)))) := rfl

/-- **Theorem (`ex:isin`, Section 3 of `arXiv:2503.03153`, main.tex:472–477)**:
for every monoid `M` and signature `sig`,
`ε ⊩ λ x. λ y. (x, y) ∈ ⟦∀ α. α ↠ (α ↠ (α • α))⟧`. -/
public theorem pairLam_mem_logExpr (sig : Sig) (M : Type*) [Monoid M] :
    LogExpr sig ordPairTy (emptyTyEnv M) 1 pairLam := by
  have hcl : pairLam.IsClosed := by
    intro z hz
    simp only [pairLam, Expr.freeVars_lam, Expr.freeVars_pair, Expr.freeVars_var,
      List.mem_filter, List.mem_append, List.mem_singleton, bne_iff_ne] at hz
    rcases hz with ⟨⟨rfl | rfl, hzy⟩, hzx⟩
    · exact hzx rfl
    · exact hzy rfl
  let pv : ClosedVal := ⟨.lam "x" (.lam "y" (.pair (.var "x") (.var "y"))), hcl⟩
  refine ⟨pv, .lam _ _, ?_⟩
  rw [ordPairTy, logVal_all_iff]
  intro R
  rw [logVal_rarrow_iff]
  intro m v hv
  rw [logVal_tvar_iff] at hv
  have hcl₁ : (Expr.lam "y" (.pair v.toExpr (.var "y"))).IsClosed := by
    intro z hz
    simp only [Expr.freeVars_lam, Expr.freeVars_pair, Expr.freeVars_var,
      List.mem_filter, List.mem_append, List.mem_singleton, bne_iff_ne] at hz
    rcases hz with ⟨hvz | rfl, hzy⟩
    · exact v.closed z hvz
    · exact hzy rfl
  let pv₁ : ClosedVal := ⟨.lam "y" (.pair v.toExpr (.var "y")), hcl₁⟩
  have hev₁ : Eval (.app pv.toExpr v.toExpr) pv₁.val := by
    refine .app_lam_of_subst ?_
    simpa [pv, pv₁, ClosedVal.val_toExpr_eq] using
      Eval.lam "y" (.pair v.toExpr (.var "y"))
  refine ⟨pv₁, hev₁, ?_⟩
  rw [logVal_rarrow_iff]
  intro k w hw
  rw [logVal_tvar_iff] at hw
  have hev₂ : Eval (.app pv₁.toExpr w.toExpr) (ClosedVal.pair v w).val := by
    refine .app_lam_of_subst ?_
    have hvsub : v.toExpr.subst "y" w.toExpr = v.toExpr :=
      v.toExpr.subst_of_closed v.closed
    simpa [pv₁, ClosedVal.val_toExpr_eq, hvsub] using
      Eval.pair (eval_closedVal v) (eval_closedVal w)
  refine ⟨ClosedVal.pair v w, hev₂, ?_⟩
  rw [logVal_fuse_iff]
  refine ⟨m, k, by simp [one_mul], v, w, rfl, ?_, ?_⟩
  · rw [logVal_tvar_iff]; exact hv
  · rw [logVal_tvar_iff]; exact hw

/-- **Theorem (`ex:mustbe`, Section 3 of `arXiv:2503.03153`, main.tex:507–515)**:
if `ε ⊩ e ∈ ⟦∀ α. α ↠ (α ↠ (α • α))⟧` holds across all monoids `M`, then `e` is extensionally
equal to `λ x. λ y. (x, y)`, i.e. `e v w ↪ (v, w)` for all closed values `v` and `w`. -/
public theorem mustbe_ordered_pair_of_logExpr {sig : Sig} {e : Expr}
    (he : ∀ (M : Type) [Monoid M], LogExpr sig ordPairTy (emptyTyEnv M) 1 e) :
    ∀ v w : ClosedVal, Eval (.app (.app e v.toExpr) w.toExpr) (Val.pair v.val w.val) := by
  intro v w
  rcases he (FreeMonoid Bool) with ⟨f, hef, hf⟩
  rw [ordPairTy, logVal_all_iff] at hf
  let a : FreeMonoid Bool := FreeMonoid.of false
  let b : FreeMonoid Bool := FreeMonoid.of true
  let R : SemRel (FreeMonoid Bool) := fun m u ↦ (m = a ∧ u = v) ∨ (m = b ∧ u = w)
  have hfR := hf R
  rw [logVal_rarrow_iff] at hfR
  have ha : LogVal sig (.tvar 0) (tyEnvCons R (emptyTyEnv (FreeMonoid Bool))) a v := by
    rw [logVal_tvar_iff]; exact Or.inl ⟨rfl, rfl⟩
  have hb : LogVal sig (.tvar 0) (tyEnvCons R (emptyTyEnv (FreeMonoid Bool))) b w := by
    rw [logVal_tvar_iff]; exact Or.inr ⟨rfl, rfl⟩
  rcases hfR a v ha with ⟨f₁, hef₁, hf₁⟩
  rw [logVal_rarrow_iff] at hf₁
  rcases hf₁ b w hb with ⟨p, hep, hp⟩
  rw [one_mul, logVal_fuse_iff] at hp
  rcases hp with ⟨m₁, m₂, hm, u₁, u₂, rfl, hu₁, hu₂⟩
  rw [logVal_tvar_iff] at hu₁ hu₂
  have hm₁₂ : u₁ = v ∧ u₂ = w := by
    rcases hu₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hu₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hl := congrArg FreeMonoid.toList hm
      simp [a, b] at hl
    · exact ⟨rfl, rfl⟩
    · have hl := congrArg FreeMonoid.toList hm
      simp [a, b] at hl
    · have hl := congrArg FreeMonoid.toList hm
      simp [a, b] at hl
  rcases hm₁₂ with ⟨rfl, rfl⟩
  exact Eval.app_of_left (Eval.app_of_left hef hef₁) hep

/-- **Corollary of `ex:mustbe` (Section 3, main.tex:514)**: `λ x. λ y. (y, x)` is not extensionally
equal to `λ x. λ y. (x, y)` and therefore does not belong to the ordered logical predicate for
`∀ α. α ↠ (α ↠ (α • α))`. -/
public theorem not_mem_logExpr_swapPairLam (sig : Sig) :
    ¬ (∀ (M : Type) [Monoid M], LogExpr sig ordPairTy (emptyTyEnv M) 1 swapPairLam) := by
  intro h
  have hcl : (Expr.lam "z" (.var "z")).IsClosed := by
    intro z hz; simp at hz
  let v : ClosedVal := ClosedVal.unit
  let w : ClosedVal := ⟨.lam "z" (.var "z"), hcl⟩
  have hev₁ : Eval (.app (.app swapPairLam v.toExpr) w.toExpr) (Val.pair v.val w.val) :=
    mustbe_ordered_pair_of_logExpr h v w
  have hev₂ : Eval (.app (.app swapPairLam v.toExpr) w.toExpr) (Val.pair w.val v.val) := by
    have hstep1 : Eval (.app swapPairLam v.toExpr) (.lam "y" (.pair (.var "y") v.toExpr)) := by
      refine .app_lam_of_subst ?_
      simpa [swapPairLam, ClosedVal.val_toExpr_eq] using
        Eval.lam "y" (.pair (.var "y") v.toExpr)
    refine Eval.app_of_left hstep1 (.app_lam_of_subst ?_)
    have hvsub : v.toExpr.subst "y" w.toExpr = v.toExpr :=
      v.toExpr.subst_of_closed v.closed
    simpa [ClosedVal.val_toExpr_eq, hvsub] using
      Eval.pair (eval_closedVal w) (eval_closedVal v)
  have heq := hev₁.deterministic hev₂
  cases heq

end Papers.arxiv_2503_03153
