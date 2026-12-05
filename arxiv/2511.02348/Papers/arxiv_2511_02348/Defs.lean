module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yusaku Nishimiya, Masaya Taniguchi,
   "Non-commutative linear logic fragments with sub-context-free complexity", arXiv:2511.02348
   (v1), https://arxiv.org/abs/2511.02348. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Computability.Language
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic

/-!
# Lambek Calculus Types, Fragments, and Lambek Grammars

This module defines the syntactic types `Tp`, degree `d(α)`, connective-restricted subsets
(`Tp(/)`, `Tp(\)`, `Tp(·)`, `Tp(/, \)`, `Tp_1(/, \)`, `Tp_1(/)`), the Lambek sequent calculus `L`
and its rule fragments `L(/→)` and `L(/→, \→)`, and Lambek grammars from
Nishimiya–Taniguchi (`arXiv:2511.02348v1`, Preliminaries — Lambek calculus).
-/

public section

namespace Papers.arxiv_2511_02348

/-- Types (formulae) `Tp` of the Lambek calculus over primitive types `Pr`, built from primitive
types using the binary connectives right-slash `/`, left-slash `\`, and product `·`. -/
inductive LambekType (Pr : Type*) where
  /-- A primitive type in `Pr`. -/
  | atom (p : Pr)
  /-- Right-slash (over) type `α / β`. -/
  | rslash (α β : LambekType Pr)
  /-- Left-slash (under) type `α \ β`. -/
  | lslash (α β : LambekType Pr)
  /-- Multiplicative product type `α · β`. -/
  | prod (α β : LambekType Pr)
deriving DecidableEq, Repr

namespace LambekType

variable {Pr : Type*}

/-- The degree `d(α)` of a Lambek type: the number of connective occurrences in `α`. -/
def degree : LambekType Pr → ℕ
  | .atom _ => 0
  | .rslash α β => α.degree + β.degree + 1
  | .lslash α β => α.degree + β.degree + 1
  | .prod α β => α.degree + β.degree + 1

@[simp]
theorem degree_atom (p : Pr) : (LambekType.atom p).degree = 0 := by rfl

@[simp]
theorem degree_rslash (α β : LambekType Pr) :
    (LambekType.rslash α β).degree = α.degree + β.degree + 1 := by rfl

@[simp]
theorem degree_lslash (α β : LambekType Pr) :
    (LambekType.lslash α β).degree = α.degree + β.degree + 1 := by rfl

@[simp]
theorem degree_prod (α β : LambekType Pr) :
    (LambekType.prod α β).degree = α.degree + β.degree + 1 := by rfl

/-- A type has degree zero if and only if it is primitive. -/
theorem degree_eq_zero_iff {α : LambekType Pr} :
    α.degree = 0 ↔ ∃ p : Pr, α = .atom p := by
  cases α with
  | atom p => exact ⟨fun _ => ⟨p, rfl⟩, fun _ => rfl⟩
  | rslash _ _ => simp
  | lslash _ _ => simp
  | prod _ _ => simp

/-- Predicate for `Tp(/)`: types whose only connective is right-slash `/`. -/
def IsSlashOnly : LambekType Pr → Prop
  | .atom _ => True
  | .rslash α β => α.IsSlashOnly ∧ β.IsSlashOnly
  | .lslash _ _ => False
  | .prod _ _ => False

@[simp]
theorem isSlashOnly_atom (p : Pr) : (LambekType.atom p).IsSlashOnly := by trivial

@[simp]
theorem isSlashOnly_rslash (α β : LambekType Pr) :
    (LambekType.rslash α β).IsSlashOnly ↔ α.IsSlashOnly ∧ β.IsSlashOnly := by rfl

@[simp]
theorem isSlashOnly_lslash (α β : LambekType Pr) :
    ¬ (LambekType.lslash α β).IsSlashOnly := by exact id

@[simp]
theorem isSlashOnly_prod (α β : LambekType Pr) :
    ¬ (LambekType.prod α β).IsSlashOnly := by exact id

/-- Predicate for `Tp(\)`: types whose only connective is left-slash `\`. -/
def IsBackslashOnly : LambekType Pr → Prop
  | .atom _ => True
  | .rslash _ _ => False
  | .lslash α β => α.IsBackslashOnly ∧ β.IsBackslashOnly
  | .prod _ _ => False

@[simp]
theorem isBackslashOnly_atom (p : Pr) : (LambekType.atom p).IsBackslashOnly := by trivial

@[simp]
theorem isBackslashOnly_rslash (α β : LambekType Pr) :
    ¬ (LambekType.rslash α β).IsBackslashOnly := by exact id

@[simp]
theorem isBackslashOnly_lslash (α β : LambekType Pr) :
    (LambekType.lslash α β).IsBackslashOnly ↔ α.IsBackslashOnly ∧ β.IsBackslashOnly := by rfl

@[simp]
theorem isBackslashOnly_prod (α β : LambekType Pr) :
    ¬ (LambekType.prod α β).IsBackslashOnly := by exact id

/-- Predicate for `Tp(·)`: types whose only connective is product `·`. -/
def IsProdOnly : LambekType Pr → Prop
  | .atom _ => True
  | .rslash _ _ => False
  | .lslash _ _ => False
  | .prod α β => α.IsProdOnly ∧ β.IsProdOnly

@[simp]
theorem isProdOnly_atom (p : Pr) : (LambekType.atom p).IsProdOnly := by trivial

@[simp]
theorem isProdOnly_rslash (α β : LambekType Pr) :
    ¬ (LambekType.rslash α β).IsProdOnly := by exact id

@[simp]
theorem isProdOnly_lslash (α β : LambekType Pr) :
    ¬ (LambekType.lslash α β).IsProdOnly := by exact id

@[simp]
theorem isProdOnly_prod (α β : LambekType Pr) :
    (LambekType.prod α β).IsProdOnly ↔ α.IsProdOnly ∧ β.IsProdOnly := by rfl

/-- Predicate for `Tp(/, \)`: product-free Lambek types. -/
def IsProductFree : LambekType Pr → Prop
  | .atom _ => True
  | .rslash α β => α.IsProductFree ∧ β.IsProductFree
  | .lslash α β => α.IsProductFree ∧ β.IsProductFree
  | .prod _ _ => False

@[simp]
theorem isProductFree_atom (p : Pr) : (LambekType.atom p).IsProductFree := by trivial

@[simp]
theorem isProductFree_rslash (α β : LambekType Pr) :
    (LambekType.rslash α β).IsProductFree ↔ α.IsProductFree ∧ β.IsProductFree := by rfl

@[simp]
theorem isProductFree_lslash (α β : LambekType Pr) :
    (LambekType.lslash α β).IsProductFree ↔ α.IsProductFree ∧ β.IsProductFree := by rfl

@[simp]
theorem isProductFree_prod (α β : LambekType Pr) :
    ¬ (LambekType.prod α β).IsProductFree := by exact id

/-- Every `/`-only type is product-free. -/
theorem IsSlashOnly.isProductFree {α : LambekType Pr} (h : α.IsSlashOnly) : α.IsProductFree := by
  induction α with
  | atom _ => trivial
  | rslash _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | lslash _ _ => exact False.elim h
  | prod _ _ => exact False.elim h

/-- Predicate for `Tp_n`: types of degree at most `n`. -/
def InTpBound (n : ℕ) (α : LambekType Pr) : Prop :=
  α.degree ≤ n

theorem inTpBound_def (n : ℕ) (α : LambekType Pr) :
    α.InTpBound n = (α.degree ≤ n) := by rfl

@[simp]
theorem inTpBound_iff (n : ℕ) (α : LambekType Pr) :
    α.InTpBound n ↔ α.degree ≤ n := by rfl

/-- Predicate for `Tp_1(/, \)`: product-free types of degree at most `1`. -/
def IsTp1SlashBackslash (α : LambekType Pr) : Prop :=
  α.IsProductFree ∧ α.degree ≤ 1

theorem isTp1SlashBackslash_def (α : LambekType Pr) :
    α.IsTp1SlashBackslash = (α.IsProductFree ∧ α.degree ≤ 1) := by rfl

@[simp]
theorem isTp1SlashBackslash_iff (α : LambekType Pr) :
    α.IsTp1SlashBackslash ↔ α.IsProductFree ∧ α.degree ≤ 1 := by rfl

/-- Explicit structural characterization of `Tp_1(/, \)`. -/
theorem isTp1SlashBackslash_iff_cases {α : LambekType Pr} :
    α.IsTp1SlashBackslash ↔
      (∃ A : Pr, α = .atom A) ∨
      (∃ A B : Pr, α = .rslash (.atom A) (.atom B)) ∨
      (∃ A B : Pr, α = .lslash (.atom A) (.atom B)) := by
  constructor
  · rintro ⟨hpf, hdeg⟩
    cases α with
    | atom A => exact Or.inl ⟨A, rfl⟩
    | rslash α β =>
      have hα : α.degree = 0 := by simp only [degree_rslash] at hdeg; omega
      have hβ : β.degree = 0 := by simp only [degree_rslash] at hdeg; omega
      obtain ⟨A, rfl⟩ := degree_eq_zero_iff.mp hα
      obtain ⟨B, rfl⟩ := degree_eq_zero_iff.mp hβ
      exact Or.inr (Or.inl ⟨A, B, rfl⟩)
    | lslash α β =>
      have hα : α.degree = 0 := by simp only [degree_lslash] at hdeg; omega
      have hβ : β.degree = 0 := by simp only [degree_lslash] at hdeg; omega
      obtain ⟨A, rfl⟩ := degree_eq_zero_iff.mp hα
      obtain ⟨B, rfl⟩ := degree_eq_zero_iff.mp hβ
      exact Or.inr (Or.inr ⟨A, B, rfl⟩)
    | prod _ _ => exact False.elim hpf
  · rintro (⟨A, rfl⟩ | ⟨A, B, rfl⟩ | ⟨A, B, rfl⟩) <;> simp

/-- Predicate for `Tp_1(/)`: `/`-only types of degree at most `1`. -/
def IsTp1Slash (α : LambekType Pr) : Prop :=
  α.IsSlashOnly ∧ α.degree ≤ 1

theorem isTp1Slash_def (α : LambekType Pr) :
    α.IsTp1Slash = (α.IsSlashOnly ∧ α.degree ≤ 1) := by rfl

@[simp]
theorem isTp1Slash_iff (α : LambekType Pr) :
    α.IsTp1Slash ↔ α.IsSlashOnly ∧ α.degree ≤ 1 := by rfl

/-- Every type in `Tp_1(/)` lies in `Tp_1(/, \)`. -/
theorem IsTp1Slash.isTp1SlashBackslash {α : LambekType Pr} (h : α.IsTp1Slash) :
    α.IsTp1SlashBackslash :=
  ⟨h.1.isProductFree, h.2⟩

/-- Explicit structural characterization of `Tp_1(/)`. -/
theorem isTp1Slash_iff_cases {α : LambekType Pr} :
    α.IsTp1Slash ↔
      (∃ A : Pr, α = .atom A) ∨
      (∃ A B : Pr, α = .rslash (.atom A) (.atom B)) := by
  constructor
  · rintro ⟨hso, hdeg⟩
    cases α with
    | atom A => exact Or.inl ⟨A, rfl⟩
    | rslash α β =>
      have hα : α.degree = 0 := by simp only [degree_rslash] at hdeg; omega
      have hβ : β.degree = 0 := by simp only [degree_rslash] at hdeg; omega
      obtain ⟨A, rfl⟩ := degree_eq_zero_iff.mp hα
      obtain ⟨B, rfl⟩ := degree_eq_zero_iff.mp hβ
      exact Or.inr ⟨A, B, rfl⟩
    | lslash _ _ => exact False.elim hso
    | prod _ _ => exact False.elim hso
  · rintro (⟨A, rfl⟩ | ⟨A, B, rfl⟩) <;> simp

/-- List of all subtypes of a Lambek type. -/
def subtypesList : LambekType Pr → List (LambekType Pr)
  | .atom p => [.atom p]
  | .rslash α β => .rslash α β :: (α.subtypesList ++ β.subtypesList)
  | .lslash α β => .lslash α β :: (α.subtypesList ++ β.subtypesList)
  | .prod α β => .prod α β :: (α.subtypesList ++ β.subtypesList)

@[simp]
theorem subtypesList_atom (p : Pr) :
    (LambekType.atom p).subtypesList = [.atom p] := by rfl

@[simp]
theorem subtypesList_rslash (α β : LambekType Pr) :
    (LambekType.rslash α β).subtypesList = .rslash α β :: (α.subtypesList ++ β.subtypesList) := by
  rfl

@[simp]
theorem subtypesList_lslash (α β : LambekType Pr) :
    (LambekType.lslash α β).subtypesList = .lslash α β :: (α.subtypesList ++ β.subtypesList) := by
  rfl

@[simp]
theorem subtypesList_prod (α β : LambekType Pr) :
    (LambekType.prod α β).subtypesList = .prod α β :: (α.subtypesList ++ β.subtypesList) := by
  rfl

@[simp]
theorem self_mem_subtypesList (α : LambekType Pr) : α ∈ α.subtypesList := by
  cases α <;> simp

/-- Iterated right-slash `rslashIter α [β₁, ..., βₙ] = (⋯((α / βₙ) / βₙ₋₁) / ⋯) / β₁`,
matching Lemma 3 (`lem:uni-reducible`). -/
def rslashIter (α : LambekType Pr) (βs : List (LambekType Pr)) : LambekType Pr :=
  βs.foldr (fun β acc => .rslash acc β) α

theorem rslashIter_def (α : LambekType Pr) (βs : List (LambekType Pr)) :
    α.rslashIter βs = βs.foldr (fun β acc => .rslash acc β) α := by rfl

@[simp]
theorem rslashIter_nil (α : LambekType Pr) : α.rslashIter [] = α := by rfl

@[simp]
theorem rslashIter_cons (α β : LambekType Pr) (βs : List (LambekType Pr)) :
    α.rslashIter (β :: βs) = .rslash (α.rslashIter βs) β := by rfl

theorem rslashIter_append (α : LambekType Pr) (βs γs : List (LambekType Pr)) :
    α.rslashIter (βs ++ γs) = (α.rslashIter γs).rslashIter βs := by
  induction βs with
  | nil => rfl
  | cons β βs ih => simp [ih]

theorem rslashIter_isSlashOnly_iff {α : LambekType Pr} {βs : List (LambekType Pr)} :
    (α.rslashIter βs).IsSlashOnly ↔ α.IsSlashOnly ∧ ∀ β ∈ βs, β.IsSlashOnly := by
  induction βs with
  | nil => simp
  | cons β βs ih =>
    simp only [rslashIter_cons, isSlashOnly_rslash, ih, List.mem_cons, forall_eq_or_imp]
    tauto

/-- Uniqueness of iterated right-slash decomposition down to a primitive head type. -/
theorem rslashIter_atom_inj {A A' : Pr} {βs βs' : List (LambekType Pr)}
    (h : (LambekType.atom A).rslashIter βs = (LambekType.atom A').rslashIter βs') :
    A = A' ∧ βs = βs' := by
  induction βs generalizing βs' with
  | nil =>
    cases βs' with
    | nil =>
      simp only [rslashIter_nil, LambekType.atom.injEq] at h
      exact ⟨h, rfl⟩
    | cons _ _ =>
      simp only [rslashIter_nil, rslashIter_cons, reduceCtorEq] at h
  | cons β βs ih =>
    cases βs' with
    | nil =>
      simp only [rslashIter_cons, rslashIter_nil, reduceCtorEq] at h
    | cons β' βs' =>
      simp only [rslashIter_cons, LambekType.rslash.injEq] at h
      obtain ⟨rfl, rfl⟩ := ih h.1
      exact ⟨rfl, congrArg (· :: βs) h.2⟩

/-- All left-spine decompositions `(α, βs)` of `γ` satisfying `α.rslashIter βs = γ`. -/
def leftDecompositions : LambekType Pr → List (LambekType Pr × List (LambekType Pr))
  | .rslash α β =>
    (.rslash α β, []) :: (α.leftDecompositions.map fun p => (p.1, β :: p.2))
  | γ => [(γ, [])]

/-- Characterization of membership in `leftDecompositions`. -/
theorem mem_leftDecompositions_iff {γ α : LambekType Pr} {βs : List (LambekType Pr)} :
    (α, βs) ∈ γ.leftDecompositions ↔ α.rslashIter βs = γ := by
  induction γ generalizing βs with
  | atom p =>
    simp only [leftDecompositions, List.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩; rfl
    · intro h
      cases βs with
      | nil => exact ⟨h, rfl⟩
      | cons _ _ => simp at h
  | lslash _ _ =>
    simp only [leftDecompositions, List.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩; rfl
    · intro h
      cases βs with
      | nil => exact ⟨h, rfl⟩
      | cons _ _ => simp at h
  | prod _ _ =>
    simp only [leftDecompositions, List.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩; rfl
    · intro h
      cases βs with
      | nil => exact ⟨h, rfl⟩
      | cons _ _ => simp at h
  | rslash γ₁ γ₂ ih₁ _ =>
    simp only [leftDecompositions, List.mem_cons, Prod.mk.injEq, List.mem_map]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨⟨α', βs'⟩, hmem, hpair⟩)
      · rfl
      · rcases hpair with ⟨rfl, rfl⟩
        rw [rslashIter_cons, ih₁.mp hmem]
    · intro h
      cases βs with
      | nil =>
        exact Or.inl ⟨h, rfl⟩
      | cons β βs' =>
        simp only [rslashIter_cons, LambekType.rslash.injEq] at h
        exact Or.inr ⟨(α, βs'), ih₁.mpr h.1, rfl, by simp [h.2]⟩

end LambekType

/-- Specification of a rule fragment of the Lambek calculus `L` (which of the six logical
inference rules `(→\)`, `(\→)`, `(→/)`, `(/→)`, `(→·)`, `(·→)` are permitted). -/
@[ext]
structure LambekFragment where
  /-- Permits the right-introduction rule `(→ \)`. -/
  lslashR : Bool
  /-- Permits the left-introduction rule `(\ →)`. -/
  lslashL : Bool
  /-- Permits the right-introduction rule `(→ /)`. -/
  rslashR : Bool
  /-- Permits the left-introduction rule `(/ →)`. -/
  rslashL : Bool
  /-- Permits the right-introduction rule `(→ ·)`. -/
  prodR : Bool
  /-- Permits the left-introduction rule `(· →)`. -/
  prodL : Bool
deriving DecidableEq, Repr

namespace LambekFragment

/-- The full Lambek calculus `L` with all six inference rules. -/
def full : LambekFragment :=
  ⟨true, true, true, true, true, true⟩

/-- The unidirectional fragment `L(/→)` admitting only the `(/ →)` rule. -/
def slashLeft : LambekFragment :=
  ⟨false, false, false, true, false, false⟩

/-- The bidirectional fragment `L(/→, \→)` admitting only `(/ →)` and `(\ →)`. -/
def slashBackslashLeft : LambekFragment :=
  ⟨false, true, false, true, false, false⟩

@[simp]
theorem full_lslashR : full.lslashR = true := by rfl
@[simp]
theorem full_lslashL : full.lslashL = true := by rfl
@[simp]
theorem full_rslashR : full.rslashR = true := by rfl
@[simp]
theorem full_rslashL : full.rslashL = true := by rfl
@[simp]
theorem full_prodR : full.prodR = true := by rfl
@[simp]
theorem full_prodL : full.prodL = true := by rfl

@[simp]
theorem slashLeft_lslashR : slashLeft.lslashR = false := by rfl
@[simp]
theorem slashLeft_lslashL : slashLeft.lslashL = false := by rfl
@[simp]
theorem slashLeft_rslashR : slashLeft.rslashR = false := by rfl
@[simp]
theorem slashLeft_rslashL : slashLeft.rslashL = true := by rfl
@[simp]
theorem slashLeft_prodR : slashLeft.prodR = false := by rfl
@[simp]
theorem slashLeft_prodL : slashLeft.prodL = false := by rfl

@[simp]
theorem slashBackslashLeft_lslashR : slashBackslashLeft.lslashR = false := by rfl
@[simp]
theorem slashBackslashLeft_lslashL : slashBackslashLeft.lslashL = true := by rfl
@[simp]
theorem slashBackslashLeft_rslashR : slashBackslashLeft.rslashR = false := by rfl
@[simp]
theorem slashBackslashLeft_rslashL : slashBackslashLeft.rslashL = true := by rfl
@[simp]
theorem slashBackslashLeft_prodR : slashBackslashLeft.prodR = false := by rfl
@[simp]
theorem slashBackslashLeft_prodL : slashBackslashLeft.prodL = false := by rfl

end LambekFragment

/-- Sequent derivability `F ⊢ Γ → α` in a Lambek fragment `F`, with `withCut = true` permitting
the Cut rule and `withCut = false` denoting cut-free derivability. -/
inductive SequentDerives {Pr : Type*} (F : LambekFragment) (withCut : Bool) :
    List (LambekType Pr) → LambekType Pr → Prop
  /-- Identity axiom `α → α`. -/
  | ax (α : LambekType Pr) :
      SequentDerives F withCut [α] α
  /-- Cut rule: from `Γ, α, Θ → β` and `Δ → α`, infer `Γ, Δ, Θ → β`. -/
  | cut (hcut : withCut = true) {Γ Δ Θ : List (LambekType Pr)} {α β : LambekType Pr} :
      SequentDerives F withCut (Γ ++ [α] ++ Θ) β →
      SequentDerives F withCut Δ α →
      SequentDerives F withCut (Γ ++ Δ ++ Θ) β
  /-- Right rule `(→ \)`: from `α, Γ → β` with `Γ ≠ Λ`, infer `Γ → α \ β`. -/
  | lslashR (hr : F.lslashR = true) {Γ : List (LambekType Pr)} {α β : LambekType Pr}
      (hne : Γ ≠ []) :
      SequentDerives F withCut (α :: Γ) β →
      SequentDerives F withCut Γ (.lslash α β)
  /-- Left rule `(\ →)`: from `Γ → α` and `Δ, β, Θ → γ`, infer `Δ, Γ, (α \ β), Θ → γ`. -/
  | lslashL (hr : F.lslashL = true) {Γ Δ Θ : List (LambekType Pr)} {α β γ : LambekType Pr} :
      SequentDerives F withCut Γ α →
      SequentDerives F withCut (Δ ++ [β] ++ Θ) γ →
      SequentDerives F withCut (Δ ++ Γ ++ [.lslash α β] ++ Θ) γ
  /-- Right rule `(→ /)`: from `Γ, α → β` with `Γ ≠ Λ`, infer `Γ → β / α`. -/
  | rslashR (hr : F.rslashR = true) {Γ : List (LambekType Pr)} {α β : LambekType Pr}
      (hne : Γ ≠ []) :
      SequentDerives F withCut (Γ ++ [α]) β →
      SequentDerives F withCut Γ (.rslash β α)
  /-- Left rule `(/ →)`: from `Γ → α` and `Δ, β, Θ → γ`, infer `Δ, (β / α), Γ, Θ → γ`. -/
  | rslashL (hr : F.rslashL = true) {Γ Δ Θ : List (LambekType Pr)} {α β γ : LambekType Pr} :
      SequentDerives F withCut Γ α →
      SequentDerives F withCut (Δ ++ [β] ++ Θ) γ →
      SequentDerives F withCut (Δ ++ [.rslash β α] ++ Γ ++ Θ) γ
  /-- Right rule `(→ ·)`: from `Γ → α` and `Δ → β`, infer `Γ, Δ → α · β`. -/
  | prodR (hr : F.prodR = true) {Γ Δ : List (LambekType Pr)} {α β : LambekType Pr} :
      SequentDerives F withCut Γ α →
      SequentDerives F withCut Δ β →
      SequentDerives F withCut (Γ ++ Δ) (.prod α β)
  /-- Left rule `(· →)`: from `Γ, α, β, Δ → γ`, infer `Γ, (α · β), Δ → γ`. -/
  | prodL (hr : F.prodL = true) {Γ Δ : List (LambekType Pr)} {α β γ : LambekType Pr} :
      SequentDerives F withCut (Γ ++ [α, β] ++ Δ) γ →
      SequentDerives F withCut (Γ ++ [.prod α β] ++ Δ) γ

namespace SequentDerives

variable {Pr : Type*} {F F' : LambekFragment}

/-- Every provable sequent in any fragment of the Lambek calculus has a non-empty antecedent. -/
theorem nonempty_antecedent {withCut : Bool} {Γ : List (LambekType Pr)} {α : LambekType Pr}
    (h : SequentDerives F withCut Γ α) : Γ ≠ [] := by
  induction h with
  | ax _ => simp
  | cut _ _ _ _ ih₂ =>
    intro hempty
    simp only [List.append_eq_nil_iff] at hempty
    exact ih₂ hempty.1.2
  | lslashR _ hne _ => exact hne
  | lslashL _ _ _ _ _ => simp
  | rslashR _ hne _ => exact hne
  | rslashL _ _ _ _ _ => simp
  | prodR _ _ _ ih₁ _ =>
    intro hempty
    exact ih₁ (List.append_eq_nil_iff.mp hempty).1
  | prodL _ _ _ => simp

/-- Every cut-free proof is in particular a proof in the calculus with Cut. -/
theorem of_cutFree {Γ : List (LambekType Pr)} {α : LambekType Pr}
    (h : SequentDerives F false Γ α) : SequentDerives F true Γ α := by
  induction h with
  | ax α => exact .ax α
  | cut hcut => cases hcut
  | lslashR hr hne _ ih => exact .lslashR hr hne ih
  | lslashL hr _ _ ih₁ ih₂ => exact .lslashL hr ih₁ ih₂
  | rslashR hr hne _ ih => exact .rslashR hr hne ih
  | rslashL hr _ _ ih₁ ih₂ => exact .rslashL hr ih₁ ih₂
  | prodR hr _ _ ih₁ ih₂ => exact .prodR hr ih₁ ih₂
  | prodL hr _ ih => exact .prodL hr ih

/-- Monotonicity of derivability with respect to fragment inclusion. -/
theorem mono_fragment {withCut : Bool} {Γ : List (LambekType Pr)} {α : LambekType Pr}
    (h₁ : F.lslashR = true → F'.lslashR = true)
    (h₂ : F.lslashL = true → F'.lslashL = true)
    (h₃ : F.rslashR = true → F'.rslashR = true)
    (h₄ : F.rslashL = true → F'.rslashL = true)
    (h₅ : F.prodR = true → F'.prodR = true)
    (h₆ : F.prodL = true → F'.prodL = true)
    (hd : SequentDerives F withCut Γ α) : SequentDerives F' withCut Γ α := by
  induction hd with
  | ax α => exact .ax α
  | cut hcut _ _ ih₁ ih₂ => exact .cut hcut ih₁ ih₂
  | lslashR hr hne _ ih => exact .lslashR (h₁ hr) hne ih
  | lslashL hr _ _ ih₁ ih₂ => exact .lslashL (h₂ hr) ih₁ ih₂
  | rslashR hr hne _ ih => exact .rslashR (h₃ hr) hne ih
  | rslashL hr _ _ ih₁ ih₂ => exact .rslashL (h₄ hr) ih₁ ih₂
  | prodR hr _ _ ih₁ ih₂ => exact .prodR (h₅ hr) ih₁ ih₂
  | prodL hr _ ih => exact .prodL (h₆ hr) ih

end SequentDerives

/-- A Lambek grammar `G = (Pr, V, S_G, f)` over alphabet `V`, with a finite set of primitive
types `Pr`, a distinguished primitive type `initial : Pr`, and a finite type assignment
`assign : V → Finset (LambekType Pr)` (Definition 2). -/
structure LambekGrammar (V : Type*) where
  /-- Type of primitive types `Pr`. -/
  Pr : Type
  /-- Finiteness of the set of primitive types `Pr`. -/
  finitePr : Finite Pr
  /-- Distinguished primitive type `S_G ∈ Pr`. -/
  initial : Pr
  /-- Type assignment function `f : V → Finset (LambekType Pr)`. -/
  assign : V → Finset (LambekType Pr)

namespace LambekGrammar

variable {V : Type*}

/-- Extension `f⁺` of the type assignment `f` to words `w ∈ V*` (Definition 2):
`Γ ∈ G.assignWord w` iff `Γ` and `w` have equal length and `α_k ∈ f(a_k)` at every position. -/
def assignWord (G : LambekGrammar V) (w : List V) : Set (List (LambekType G.Pr)) :=
  { Γ | List.Forall₂ (fun a α => α ∈ G.assign a) w Γ }

theorem assignWord_def (G : LambekGrammar V) (w : List V) :
    G.assignWord w = { Γ | List.Forall₂ (fun a α => α ∈ G.assign a) w Γ } := by rfl

@[simp]
theorem mem_assignWord_iff (G : LambekGrammar V) (w : List V) (Γ : List (LambekType G.Pr)) :
    Γ ∈ G.assignWord w ↔ List.Forall₂ (fun a α => α ∈ G.assign a) w Γ := by rfl

theorem nil_mem_assignWord_iff (G : LambekGrammar V) (w : List V) :
    [] ∈ G.assignWord w ↔ w = [] := by
  simp

theorem assignWord_cons_iff (G : LambekGrammar V) (a : V) (w : List V)
    (Γ : List (LambekType G.Pr)) :
    Γ ∈ G.assignWord (a :: w) ↔
      ∃ α Γ', Γ = α :: Γ' ∧ α ∈ G.assign a ∧ Γ' ∈ G.assignWord w := by
  simp only [mem_assignWord_iff, List.forall₂_cons_left_iff]
  constructor
  · rintro ⟨α, Γ', hα, hΓ', rfl⟩
    exact ⟨α, Γ', rfl, hα, hΓ'⟩
  · rintro ⟨α, Γ', rfl, hα, hΓ'⟩
    exact ⟨α, Γ', hα, hΓ', rfl⟩

theorem assignWord_append_iff (G : LambekGrammar V) (w₁ w₂ : List V)
    (Γ : List (LambekType G.Pr)) :
    Γ ∈ G.assignWord (w₁ ++ w₂) ↔
      ∃ Γ₁ Γ₂, Γ = Γ₁ ++ Γ₂ ∧ Γ₁ ∈ G.assignWord w₁ ∧ Γ₂ ∈ G.assignWord w₂ := by
  induction w₁ generalizing Γ with
  | nil =>
    simp only [List.nil_append, mem_assignWord_iff, List.forall₂_nil_left_iff]
    constructor
    · intro h; exact ⟨[], Γ, by simp, rfl, h⟩
    · rintro ⟨Γ₁, Γ₂, rfl, rfl, h⟩; simpa using h
  | cons a w₁ ih =>
    simp only [List.cons_append, assignWord_cons_iff]
    constructor
    · rintro ⟨α, Γ', rfl, hα, hΓ'⟩
      obtain ⟨Γ₁, Γ₂, rfl, h₁, h₂⟩ := (ih Γ').mp hΓ'
      exact ⟨α :: Γ₁, Γ₂, rfl, ⟨α, Γ₁, rfl, hα, h₁⟩, h₂⟩
    · rintro ⟨Γ₁, Γ₂, rfl, ⟨α, Γ₁', rfl, hα, h₁'⟩, h₂⟩
      exact ⟨α, Γ₁' ++ Γ₂, rfl, hα, (ih (Γ₁' ++ Γ₂)).mpr ⟨Γ₁', Γ₂, rfl, h₁', h₂⟩⟩

theorem append_mem_assignWord_iff (G : LambekGrammar V) (w : List V)
    (Γ₁ Γ₂ : List (LambekType G.Pr)) :
    Γ₁ ++ Γ₂ ∈ G.assignWord w ↔
      ∃ w₁ w₂, w = w₁ ++ w₂ ∧ Γ₁ ∈ G.assignWord w₁ ∧ Γ₂ ∈ G.assignWord w₂ := by
  induction Γ₁ generalizing w with
  | nil =>
    simp only [List.nil_append, mem_assignWord_iff, List.forall₂_nil_right_iff]
    constructor
    · intro h; exact ⟨[], w, by simp, rfl, h⟩
    · rintro ⟨w₁, w₂, rfl, rfl, h⟩; simpa using h
  | cons α Γ₁ ih =>
    simp only [List.cons_append, mem_assignWord_iff, List.forall₂_cons_right_iff]
    constructor
    · rintro ⟨a, w', hα, hw', rfl⟩
      obtain ⟨w₁, w₂, rfl, h₁, h₂⟩ := (ih w').mp hw'
      exact ⟨a :: w₁, w₂, rfl, ⟨a, w₁, hα, h₁, rfl⟩, h₂⟩
    · rintro ⟨w₁, w₂, rfl, ⟨a, w₁', hα, hw₁', rfl⟩, h₂⟩
      exact ⟨a, w₁' ++ w₂, hα, (ih (w₁' ++ w₂)).mpr ⟨w₁', w₂, rfl, hw₁', h₂⟩, rfl⟩

/-- Type restriction predicate: every type assigned to every alphabet symbol satisfies `P`. -/
def UsesOnly (G : LambekGrammar V) (P : LambekType G.Pr → Prop) : Prop :=
  ∀ (a : V) (α : LambekType G.Pr), α ∈ G.assign a → P α

theorem usesOnly_def (G : LambekGrammar V) (P : LambekType G.Pr → Prop) :
    G.UsesOnly P = (∀ (a : V) (α : LambekType G.Pr), α ∈ G.assign a → P α) := by rfl

@[simp]
theorem usesOnly_iff (G : LambekGrammar V) (P : LambekType G.Pr → Prop) :
    G.UsesOnly P ↔ ∀ (a : V) (α : LambekType G.Pr), α ∈ G.assign a → P α := by rfl

theorem UsesOnly.forall_mem_assignWord {G : LambekGrammar V} {P : LambekType G.Pr → Prop}
    (hG : G.UsesOnly P) {w : List V} {Γ : List (LambekType G.Pr)} (hΓ : Γ ∈ G.assignWord w) :
    ∀ α ∈ Γ, P α := by
  intro α hα
  induction hΓ with
  | nil => simp at hα
  | cons hab _ ih =>
    rcases List.mem_cons.mp hα with rfl | hα'
    · exact hG _ _ hab
    · exact ih hα'

/-- The language `L(G)` recognized by a Lambek grammar `G` under fragment `F` (Definition 2):
non-empty words `w ∈ V⁺` admitting a type assignment `Γ ∈ f⁺(w)` reducible to `S_G` in `F`. -/
def language (G : LambekGrammar V) (F : LambekFragment) : Language V :=
  { w : List V | w ≠ [] ∧ ∃ Γ ∈ G.assignWord w, SequentDerives F true Γ (.atom G.initial) }

theorem language_def (G : LambekGrammar V) (F : LambekFragment) :
    G.language F =
      { w : List V | w ≠ [] ∧ ∃ Γ ∈ G.assignWord w, SequentDerives F true Γ (.atom G.initial) } :=
  by rfl

@[simp]
theorem mem_language_iff (G : LambekGrammar V) (F : LambekFragment) (w : List V) :
    w ∈ G.language F ↔
      ∃ Γ ∈ G.assignWord w, SequentDerives F true Γ (.atom G.initial) := by
  constructor
  · exact fun h => h.2
  · rintro ⟨Γ, hΓ, hd⟩
    refine ⟨?_, Γ, hΓ, hd⟩
    intro hw
    subst hw
    have hnil : Γ = [] := List.forall₂_nil_left_iff.mp hΓ
    exact hd.nonempty_antecedent hnil

/-- Every Lambek grammar language excludes the empty string `[]`. -/
theorem nil_notMem_language (G : LambekGrammar V) (F : LambekFragment) :
    [] ∉ G.language F := by
  intro h
  exact h.1 rfl

end LambekGrammar

end Papers.arxiv_2511_02348
