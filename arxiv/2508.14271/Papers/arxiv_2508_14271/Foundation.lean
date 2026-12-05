module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saul Youssef, "Pure Data Spaces",
   arXiv:2508.14271 (v1), https://arxiv.org/abs/2508.14271. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.Sort
public import Mathlib.Order.Basic

/-!
# Pure Data Foundation, Contexts, Genesis, and Combinatoric Primitives

This module formalizes Sections 2–4, Section 15 (Table 3), and Section 16 (Glossary) of Saul
Youssef, *Pure Data Spaces* (`arXiv:2508.14271v1`):

- **Pure Data, Contexts, and Confluence (Section 2)**: `Coda`, `PureData`, `Context`,
  `ContextEquiv`, `contextSetoid`, `contextEquiv_mono`, `IsFixedPoint`, `IsAtom`, `IsAtomic`,
  `IsInvariant`, `IsFixedPointOnlyContext`, `ConfluentContext` (with derived normal-form
  equivalence, invariant uniqueness, coda component equivalence, and atom cancellation),
  `passExtendContext`/`passExtendConfluent` (`passExtendConfluent_atom_append_cancel`),
  `nonFixedAtom_left_ne_counterexample`, and `nonConfluentContext_counterexample`.
- **Genesis and Definitions (Sections 3–4)**: `emptyContext` (`emptyConfluent`),
  `choice1Context_collapse`, `genesisContext_isAtom` (`genesisConfluent`),
  `choice3_unbounded_growth`, `extendContext`, Section 4.1 text atoms
  (`bitAtomCoda`, `byteAtomCoda`, `wordAtomCoda`, `textAtomsContext`,
  `textAtomsContext_isInvariant`), Section 4.2 context-level `ap` (`apStepContext`,
  `apOp_context_step`), Section 4.3 internal language (`LangExpr`, `langTagCoda`, `langExprCoda`,
  `langContext`, `langContext_preserves_genesis`, `langExpr_eval_examples`), and Section 4.4
  equality test and `def` extension (`eqTestOp`, `contextEqTest`, `defExtendContext`).
- **Glossary Primitives and Table 3 Counting (Sections 15–16)**: `passOp` through `whileFuel`,
  `domainOp`, `mapOp`, lexical `Coda.instLinearOrder`, `sortOp` (`sortOp_perm`),
  `onceGlossaryLiteral` (`onceGlossaryLiteral_ne_onceOp_counterexample`), `pureDataCount`,
  `BoundedPureData`, `card_boundedPureData`, and Table 3 counts.

## Main declarations

- `Papers.«arxiv-2508.14271».Coda`, `Papers.«arxiv-2508.14271».PureData`,
  `Papers.«arxiv-2508.14271».Context`, `Papers.«arxiv-2508.14271».ContextEquiv`,
  `Papers.«arxiv-2508.14271».ConfluentContext`, `Papers.«arxiv-2508.14271».emptyConfluent`,
  `Papers.«arxiv-2508.14271».genesisConfluent`, `Papers.«arxiv-2508.14271».passExtendConfluent`,
  `Papers.«arxiv-2508.14271».passExtendConfluent_atom_append_cancel`,
  `Papers.«arxiv-2508.14271».nonFixedAtom_left_ne_counterexample`
- `Papers.«arxiv-2508.14271».choice1Context_collapse`,
  `Papers.«arxiv-2508.14271».genesisContext_isAtom`,
  `Papers.«arxiv-2508.14271».choice3_unbounded_growth`,
  `Papers.«arxiv-2508.14271».textAtomsContext_isInvariant`,
  `Papers.«arxiv-2508.14271».apOp_context_step`
- `Papers.«arxiv-2508.14271».LangExpr`, `Papers.«arxiv-2508.14271».langTagCoda`,
  `Papers.«arxiv-2508.14271».langExprCoda_injective`,
  `Papers.«arxiv-2508.14271».langContext_preserves_genesis`,
  `Papers.«arxiv-2508.14271».contextEqTest_eq_nil_iff`,
  `Papers.«arxiv-2508.14271».defExtendContext_eval`
- `Papers.«arxiv-2508.14271».Coda.instLinearOrder`, `Papers.«arxiv-2508.14271».sortOp_perm`,
  `Papers.«arxiv-2508.14271».onceGlossaryLiteral_ne_onceOp_counterexample`,
  `Papers.«arxiv-2508.14271».card_boundedPureData`

## Formalization notes

- In Section 2 (`space.tex`, lines 104–106): (a) syntactic identity
  of equivalent invariant data requires confluence (`ConfluentContext`, whereas an overlapping
  non-confluent context can equate distinct invariants; see `nonConfluentContext_counterexample`);
  (b) coda equivalence `[a] =_δ [b] ↔ a^L =_δ b^L ∧ a^R =_δ b^R` holds for invariant codas in a
  confluent context (`ConfluentContext.coda_contextEquiv_iff_left_right`), whereas for a
  non-fixed-point atom `a` reducing via a computational rule it can fail
  (`nonFixedAtom_left_ne_counterexample`).
- In Section 16 (`space.tex`, lines 1062–1063), the literal two-branch Glossary definition of
  `once` (`onceGlossaryLiteral`) coincides with `isOp` and retains duplicates rather than
  deduplicating (`onceGlossaryLiteral_ne_onceOp_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2508_14271

open scoped BigOperators

/-! ### Section 2: Pure Data and Codas (Definition 1) -/

/-- A coda is a pair of finite sequences of codas (`left` and `right` data components). -/
inductive Coda : Type
  | mk (left right : List Coda) : Coda
  deriving Repr

/-- Mutual structural decision procedure for equality of codas and lists of codas. -/
def Coda.decEq : (a b : Coda) → Decidable (a = b)
  | .mk l₁ r₁, .mk l₂ r₂ =>
    match decEqList l₁ l₂, decEqList r₁ r₂ with
    | isTrue hl, isTrue hr => isTrue (by rw [hl, hr])
    | isFalse hl, _ => isFalse (fun h => hl (by injection h))
    | _, isFalse hr => isFalse (fun h => hr (by injection h))
where
  /-- Structural decision procedure for equality of lists of codas. -/
  decEqList : (xs ys : List Coda) → Decidable (xs = ys)
    | [], [] => isTrue rfl
    | [], _ :: _ => isFalse (fun h => by cases h)
    | _ :: _, [] => isFalse (fun h => by cases h)
    | x :: xs, y :: ys =>
      match Coda.decEq x y, decEqList xs ys with
      | isTrue hx, isTrue hxs => isTrue (by rw [hx, hxs])
      | isFalse hx, _ => isFalse (fun h => hx (by injection h))
      | _, isFalse hxs => isFalse (fun h => hxs (by injection h))

instance instDecidableEqCoda : DecidableEq Coda := Coda.decEq

/-- Pure data is a finite sequence of codas. -/
abbrev PureData : Type := List Coda

/-- The left data component `c^L` of a coda `c`. -/
def Coda.left : Coda → PureData | .mk l _ => l

/-- The right data component `c^R` of a coda `c`. -/
def Coda.right : Coda → PureData | .mk _ r => r

@[simp] lemma Coda.left_mk (A B : PureData) : (Coda.mk A B).left = A := rfl
@[simp] lemma Coda.right_mk (A B : PureData) : (Coda.mk A B).right = B := rfl

/-- Every coda is the pairing of its left and right data components `c = (c^L : c^R)`. -/
@[simp] lemma Coda.mk_left_right : ∀ c : Coda, Coda.mk c.left c.right = c | .mk _ _ => rfl

/-- Extensionality for codas: two codas are equal iff their left and right data match. -/
@[ext] lemma Coda.ext : ∀ {a b : Coda}, a.left = b.left → a.right = b.right → a = b
  | .mk _ _, .mk _ _, hL, hR => by
    rw [Coda.left_mk, Coda.left_mk] at hL; rw [Coda.right_mk, Coda.right_mk] at hR; rw [hL, hR]

/-- The empty sequence `()` of pure data. -/
def emptyData : PureData := []

/-- Pairing two pure data sequences `A` and `B` into a single-coda data sequence `(A : B)`. -/
def codaPair (A B : PureData) : PureData := [Coda.mk A B]

/-- The foundational coda `(:) = (() : ())`. -/
def colonCoda : Coda := Coda.mk [] []

/-- The single-coda data `[(:)]`. -/
def colonData : PureData := [colonCoda]

/-- The coda `(: X) = (() : X)` used in Genesis to generate invariant atoms. -/
def genesisAtomCoda (X : PureData) : Coda := Coda.mk [] X

/-- The three-coda pure data example `(:) (:(:)) ((:):(:(:)))` from Section 2. -/
def section2ExampleData : PureData :=
  [colonCoda, Coda.mk [] [colonCoda], Coda.mk [colonCoda] [Coda.mk [] [colonCoda]]]

@[simp] lemma section2ExampleData_length : section2ExampleData.length = 3 := rfl

/-- Right-associativity and precedence convention for colon and concatenation:
`A : B : C = (A : (B : C))` and `A : B C = (A : (B ++ C))`. -/
lemma codaPair_assoc_convention (A B C : PureData) :
    codaPair A (codaPair B C) = [Coda.mk A [Coda.mk B C]] ∧
      codaPair A (B ++ C) = [Coda.mk A (B ++ C)] := ⟨rfl, rfl⟩

/-! ### Contexts, Partial Ordering, and Context Equivalence -/

/-- A context is a partial function from codas to pure data. -/
def Context : Type := Coda → Option PureData

namespace Context

/-- Inclusion partial order on contexts: `δ ≤ δ'` iff `δ'` agrees with `δ` on the domain of `δ`. -/
def le (δ δ' : Context) : Prop := ∀ c d, δ c = some d → δ' c = some d

instance instLE : LE Context := ⟨Context.le⟩

@[simp] lemma le_def (δ δ' : Context) : (δ ≤ δ') ↔ ∀ c d, δ c = some d → δ' c = some d := Iff.rfl

instance instPartialOrder : PartialOrder Context where
  le := Context.le
  le_refl _ _ _ h := h
  le_trans _ _ _ h₁ h₂ c d h := h₂ c d (h₁ c d h)
  le_antisymm δ₁ δ₂ h₁ h₂ := funext fun c => by
    cases h : δ₁ c with
    | none =>
      cases h' : δ₂ c with
      | none => rfl
      | some d => have := h₂ c d h'; rw [h] at this; cases this
    | some d => exact (h₁ c d h).symm

end Context

/-- Equality of data `A =_δ B` generated by `c ~ δ(c)` and congruence under concatenation
and pairing. -/
inductive ContextEquiv (δ : Context) : PureData → PureData → Prop
  | step (c : Coda) (d : PureData) : δ c = some d → ContextEquiv δ [c] d
  | refl (A : PureData) : ContextEquiv δ A A
  | symm {A B : PureData} : ContextEquiv δ A B → ContextEquiv δ B A
  | trans {A B C : PureData} :
      ContextEquiv δ A B → ContextEquiv δ B C → ContextEquiv δ A C
  | append_right {A B : PureData} (X : PureData) :
      ContextEquiv δ A B → ContextEquiv δ (A ++ X) (B ++ X)
  | append_left {A B : PureData} (X : PureData) :
      ContextEquiv δ A B → ContextEquiv δ (X ++ A) (X ++ B)
  | pair_left {A B : PureData} (X : PureData) :
      ContextEquiv δ A B → ContextEquiv δ [Coda.mk A X] [Coda.mk B X]
  | pair_right {A B : PureData} (X : PureData) :
      ContextEquiv δ A B → ContextEquiv δ [Coda.mk X A] [Coda.mk X B]

/-- Congruence of `ContextEquiv` in both arguments of concatenation. -/
lemma ContextEquiv.append {δ : Context} {A₁ A₂ B₁ B₂ : PureData}
    (hA : ContextEquiv δ A₁ A₂) (hB : ContextEquiv δ B₁ B₂) :
    ContextEquiv δ (A₁ ++ B₁) (A₂ ++ B₂) :=
  .trans (.append_right B₁ hA) (.append_left A₂ hB)

/-- Congruence of `ContextEquiv` in both arguments of pairing. -/
lemma ContextEquiv.pair {δ : Context} {A₁ A₂ B₁ B₂ : PureData}
    (hA : ContextEquiv δ A₁ A₂) (hB : ContextEquiv δ B₁ B₂) :
    ContextEquiv δ [Coda.mk A₁ B₁] [Coda.mk A₂ B₂] :=
  .trans (.pair_left B₁ hA) (.pair_right A₂ hB)

/-- The setoid on `PureData` induced by a context `δ`. -/
def contextSetoid (δ : Context) : Setoid PureData where
  r := ContextEquiv δ
  iseqv := ⟨ContextEquiv.refl, ContextEquiv.symm, ContextEquiv.trans⟩

/-- Monotonicity of context equality ("if `A` and `B` are equal then they are always equal"):
`δ ≤ δ'` and `A =_δ B` imply `A =_{δ'} B`. -/
theorem contextEquiv_mono {δ δ' : Context} (hle : δ ≤ δ') {A B : PureData}
    (h : ContextEquiv δ A B) : ContextEquiv δ' A B := by
  induction h with
  | step c d hc => exact .step c d (hle c d hc)
  | refl A => exact .refl A
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | append_right X _ ih => exact .append_right X ih
  | append_left X _ ih => exact .append_left X ih
  | pair_left X _ ih => exact .pair_left X ih
  | pair_right X _ ih => exact .pair_right X ih

/-! ### Fixed Points, Atoms, and Invariant Data (Definition 2) -/

/-- Within a context `δ`, a coda `c` is a fixed point if `δ(c) = some [c]`. -/
def IsFixedPoint (δ : Context) (c : Coda) : Prop :=
  δ c = some [c]

@[simp]
lemma isFixedPoint_iff (δ : Context) (c : Coda) :
    IsFixedPoint δ c ↔ δ c = some [c] := Iff.rfl

/-- A coda equal under `=_δ` to a fixed point of `δ` is an atom. -/
def IsAtom (δ : Context) (c : Coda) : Prop :=
  ∃ a : Coda, IsFixedPoint δ a ∧ ContextEquiv δ [c] [a]

/-- Every fixed point of `δ` is an atom in `δ`. -/
lemma IsFixedPoint.isAtom {δ : Context} {c : Coda} (h : IsFixedPoint δ c) :
    IsAtom δ c :=
  ⟨c, h, .refl [c]⟩

/-- Fixed points are permanent across context extensions `δ ≤ δ'`. -/
theorem isFixedPoint_mono {δ δ' : Context} (hle : δ ≤ δ') {c : Coda}
    (h : IsFixedPoint δ c) : IsFixedPoint δ' c :=
  hle c [c] h

/-- Atoms are permanent across context extensions `δ ≤ δ'`. -/
theorem isAtom_mono {δ δ' : Context} (hle : δ ≤ δ') {c : Coda}
    (h : IsAtom δ c) : IsAtom δ' c := by
  rcases h with ⟨a, ha, heq⟩
  exact ⟨a, isFixedPoint_mono hle ha, contextEquiv_mono hle heq⟩

/-- Data `A` is atomic in context `δ` if it contains an atom in its sequence. -/
def IsAtomic (δ : Context) (A : PureData) : Prop :=
  ∃ c ∈ A, IsAtom δ c

/-- Inductive predicate characterizing invariant codas in context `δ`: `a` is a fixed point of
`δ` and both `a^L` and `a^R` consist of invariant codas. -/
inductive IsInvariantCoda (δ : Context) : Coda → Prop
  | mk {L R : List Coda} :
      IsFixedPoint δ (.mk L R) →
      (∀ c ∈ L, IsInvariantCoda δ c) →
      (∀ c ∈ R, IsInvariantCoda δ c) →
      IsInvariantCoda δ (.mk L R)

/-- Data `A` is invariant in context `δ` if every coda `a` in `A` is a fixed point of `δ` whose
left and right components `a^L` and `a^R` are inductively invariant. -/
def IsInvariant (δ : Context) (A : PureData) : Prop :=
  ∀ c ∈ A, IsInvariantCoda δ c

/-- Empty data `()` is invariant in every context `δ`. -/
@[simp]
theorem isInvariant_emptyData (δ : Context) : IsInvariant δ emptyData := by
  intro c hc
  cases hc

/-- Unfolding characterization of `IsInvariant` on a single-coda sequence `[a]`. -/
lemma isInvariant_singleton_iff (δ : Context) (a : Coda) :
    IsInvariant δ [a] ↔
      IsFixedPoint δ a ∧ IsInvariant δ a.left ∧ IsInvariant δ a.right := by
  cases a with
  | mk L R =>
    simp only [IsInvariant, List.mem_singleton, forall_eq, Coda.left_mk, Coda.right_mk]
    exact ⟨fun ⟨hfp, hL, hR⟩ => ⟨hfp, hL, hR⟩, fun ⟨hfp, hL, hR⟩ => ⟨hfp, hL, hR⟩⟩

/-- Invariant data is preserved under context extension `δ ≤ δ'`. -/
theorem isInvariantCoda_mono {δ δ' : Context} (hle : δ ≤ δ') :
    ∀ {c}, IsInvariantCoda δ c → IsInvariantCoda δ' c
  | _, .mk hfp hL hR =>
      .mk (isFixedPoint_mono hle hfp)
        (fun _ hc => isInvariantCoda_mono hle (hL _ hc))
        (fun _ hc => isInvariantCoda_mono hle (hR _ hc))

/-- If data `A` is invariant in `δ` and `δ ≤ δ'`, then `A` is invariant in `δ'`. -/
theorem isInvariant_mono {δ δ' : Context} (hle : δ ≤ δ') {A : PureData}
    (h : IsInvariant δ A) : IsInvariant δ' A :=
  fun c hc => isInvariantCoda_mono hle (h c hc)

/-- A context `δ` is sound for syntactic equality (every rule is a fixed-point rule `δ(c) = [c]`)
when `δ c = some d` implies `d = [c]`. This holds for the empty context, the genesis context, and
every pure-atom declaration context. -/
def IsFixedPointOnlyContext (δ : Context) : Prop :=
  ∀ c d, δ c = some d → d = [c]

/-- In any fixed-point-only context (such as `emptyContext` or `genesisContext`), `A =_δ B`
coincides with syntactic identity `A = B`. -/
theorem contextEquiv_iff_eq_of_isFixedPointOnly {δ : Context}
    (hδ : IsFixedPointOnlyContext δ) {A B : PureData} :
    ContextEquiv δ A B ↔ A = B := by
  constructor
  · intro h
    induction h with
    | step c d hc => exact (hδ c d hc).symm
    | refl _ => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    | append_right _ _ ih => rw [ih]
    | append_left _ _ ih => rw [ih]
    | pair_left _ _ ih => rw [ih]
    | pair_right _ _ ih => rw [ih]
  · rintro rfl
    exact .refl A

/-- In a fixed-point-only context, codas `a` and `b` are equal under `=_δ` iff `a^L =_δ b^L` and
`a^R =_δ b^R`. -/
theorem coda_contextEquiv_iff_left_right {δ : Context}
    (hδ : IsFixedPointOnlyContext δ) (a b : Coda) :
    ContextEquiv δ [a] [b] ↔
      ContextEquiv δ a.left b.left ∧ ContextEquiv δ a.right b.right := by
  rw [contextEquiv_iff_eq_of_isFixedPointOnly hδ,
      contextEquiv_iff_eq_of_isFixedPointOnly hδ,
      contextEquiv_iff_eq_of_isFixedPointOnly hδ, List.singleton_inj]
  exact ⟨fun h => ⟨congrArg Coda.left h, congrArg Coda.right h⟩,
         fun ⟨hL, hR⟩ => Coda.ext hL hR⟩

/-- Head and tail cancellation for codas in a fixed-point-only context:
`([a] ++ A) =_δ ([b] ++ B)` and `(A ++ [a]) =_δ (B ++ [b])` iff `[a] =_δ [b]` and `A =_δ B`. -/
theorem atom_append_cancel_iff {δ : Context} (hδ : IsFixedPointOnlyContext δ)
    (a b : Coda) (A B : PureData) :
    (ContextEquiv δ ([a] ++ A) ([b] ++ B) ↔
      ContextEquiv δ [a] [b] ∧ ContextEquiv δ A B) ∧
    (ContextEquiv δ (A ++ [a]) (B ++ [b]) ↔
      ContextEquiv δ [a] [b] ∧ ContextEquiv δ A B) := by
  simp only [contextEquiv_iff_eq_of_isFixedPointOnly hδ, List.singleton_append,
    List.cons.injEq, and_true]
  refine ⟨trivial, ⟨fun h => ?_, fun ⟨h1, h2⟩ => by rw [h1, h2]⟩⟩
  have hdrop : (A ++ [a]).dropLast = (B ++ [b]).dropLast := congrArg List.dropLast h
  have hlast : (A ++ [a]).getLast? = (B ++ [b]).getLast? := congrArg List.getLast? h
  simpa using And.intro hlast hdrop

/-- A confluent context bundles a normal-form evaluator `nf : PureData → PureData` respecting
`ContextEquiv δ`, single steps, concatenation, pairing, and fixing all invariant data. -/
structure ConfluentContext (δ : Context) where
  /-- Normal-form evaluator on pure data. -/
  nf : PureData → PureData
  /-- Every pure data sequence is context-equivalent to its normal form. -/
  nf_equiv : ∀ A, ContextEquiv δ A (nf A)
  /-- Context steps preserve normal forms. -/
  nf_step : ∀ c d, δ c = some d → nf [c] = nf d
  /-- Normal forms are congruent with respect to concatenation. -/
  nf_append : ∀ A B, nf (A ++ B) = nf (nf A ++ nf B)
  /-- Normal forms are congruent with respect to pairing. -/
  nf_pair : ∀ A B, nf [Coda.mk A B] = nf [Coda.mk (nf A) (nf B)]
  /-- Every invariant data sequence is already in normal form. -/
  nf_invariant : ∀ A, IsInvariant δ A → nf A = A

/-- In a confluent context, `A =_δ B` holds iff `A` and `B` have identical normal forms. -/
theorem ConfluentContext.contextEquiv_iff_nf_eq {δ : Context} (hδ : ConfluentContext δ)
    {A B : PureData} : ContextEquiv δ A B ↔ hδ.nf A = hδ.nf B := by
  constructor
  · intro h
    induction h with
    | step c d hc => exact hδ.nf_step c d hc
    | refl _ => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    | append_right X _ ih => rw [hδ.nf_append, ih, ← hδ.nf_append]
    | append_left X _ ih => rw [hδ.nf_append, ih, ← hδ.nf_append]
    | pair_left X _ ih => rw [hδ.nf_pair, ih, ← hδ.nf_pair]
    | pair_right X _ ih => rw [hδ.nf_pair, ih, ← hδ.nf_pair]
  · intro h
    exact .trans (hδ.nf_equiv A) (h ▸ (hδ.nf_equiv B).symm)

/-- In a confluent context, two invariant data sequences are context-equivalent iff they are
syntactically identical. -/
theorem ConfluentContext.invariant_contextEquiv_iff_eq {δ : Context} (hδ : ConfluentContext δ)
    {A B : PureData} (hA : IsInvariant δ A) (hB : IsInvariant δ B) :
    ContextEquiv δ A B ↔ A = B := by
  rw [hδ.contextEquiv_iff_nf_eq, hδ.nf_invariant A hA, hδ.nf_invariant B hB]

/-- In a confluent context, invariant single-coda sequences `[a]` and `[b]` are equivalent iff
their left and right components are equivalent. -/
theorem ConfluentContext.coda_contextEquiv_iff_left_right {δ : Context} (hδ : ConfluentContext δ)
    {a b : Coda} (ha : IsInvariant δ [a]) (hb : IsInvariant δ [b]) :
    ContextEquiv δ [a] [b] ↔
      ContextEquiv δ a.left b.left ∧ ContextEquiv δ a.right b.right := by
  have ha' := (isInvariant_singleton_iff δ a).mp ha
  have hb' := (isInvariant_singleton_iff δ b).mp hb
  rw [hδ.invariant_contextEquiv_iff_eq ha hb, hδ.invariant_contextEquiv_iff_eq ha'.2.1 hb'.2.1,
      hδ.invariant_contextEquiv_iff_eq ha'.2.2 hb'.2.2, List.singleton_inj]
  exact ⟨fun h => ⟨congrArg Coda.left h, congrArg Coda.right h⟩, fun ⟨hL, hR⟩ => Coda.ext hL hR⟩

/-- Head and tail cancellation for atoms in a confluent context whose normal-form evaluator
distributes over concatenation and maps fixed points to single-coda normal forms. -/
theorem ConfluentContext.atom_append_cancel_iff {δ : Context} (hδ : ConfluentContext δ)
    (hcat : ∀ X Y, hδ.nf (X ++ Y) = hδ.nf X ++ hδ.nf Y)
    (hfp : ∀ c, IsFixedPoint δ c → (hδ.nf [c]).length = 1)
    {a b : Coda} (ha : IsAtom δ a) (hb : IsAtom δ b) (A B : PureData) :
    (ContextEquiv δ ([a] ++ A) ([b] ++ B) ↔
      ContextEquiv δ [a] [b] ∧ ContextEquiv δ A B) ∧
    (ContextEquiv δ (A ++ [a]) (B ++ [b]) ↔
      ContextEquiv δ [a] [b] ∧ ContextEquiv δ A B) := by
  rcases ha with ⟨a₀, ha₀, heqa⟩
  rcases hb with ⟨b₀, hb₀, heqb⟩
  have hlen : (hδ.nf [a]).length = (hδ.nf [b]).length := by
    rw [hδ.contextEquiv_iff_nf_eq.mp heqa, hδ.contextEquiv_iff_nf_eq.mp heqb,
      hfp a₀ ha₀, hfp b₀ hb₀]
  simp only [hδ.contextEquiv_iff_nf_eq, hcat]
  refine ⟨⟨fun h => List.append_inj h hlen, fun ⟨h1, h2⟩ => by rw [h1, h2]⟩,
    ⟨fun h => ?_, fun ⟨h1, h2⟩ => by rw [h1, h2]⟩⟩
  have hrev := congrArg List.reverse h
  simp only [List.reverse_append] at hrev
  have ⟨h1, h2⟩ := List.append_inj hrev (by simp [hlen])
  exact ⟨List.reverse_injective h1, List.reverse_injective h2⟩

/-- Counterexample context demonstrating that for an arbitrary non-confluent partial function `δ`,
two distinct invariant data sequences can become equivalent under `ContextEquiv δ`. -/
def nonConfluentContext : Context
  | .mk [] [] => some [.mk [] []]
  | .mk [.mk [] []] [.mk [] []] => some []
  | .mk [.mk [.mk [] []] [.mk [] []]] [] => some [.mk [] [], .mk [] []]
  | _ => none

/-- In `nonConfluentContext`, the distinct invariant pure data `[(:)]` and `[(:), (:)]` are related
by `ContextEquiv nonConfluentContext` via the overlapping redex `(((:):(:)) : ())`. -/
theorem nonConfluentContext_counterexample :
    IsInvariant nonConfluentContext [colonCoda] ∧
      IsInvariant nonConfluentContext [colonCoda, colonCoda] ∧
      [colonCoda] ≠ [colonCoda, colonCoda] ∧
      ContextEquiv nonConfluentContext [colonCoda] [colonCoda, colonCoda] := by
  have hinv_colon : IsInvariantCoda nonConfluentContext colonCoda :=
    .mk rfl (fun _ hc => by cases hc) (fun _ hc => by cases hc)
  refine ⟨?_, ?_, by decide, ?_⟩
  · intro c hc
    simp only [List.mem_singleton] at hc
    exact hc ▸ hinv_colon
  · intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> exact hinv_colon
  · let d : Coda := .mk [colonCoda] [colonCoda]
    have hd : ContextEquiv nonConfluentContext [d] [] := .step d [] rfl
    have h1 : ContextEquiv nonConfluentContext [.mk [d] []] [colonCoda] :=
      .pair_left [] hd
    have h2 : ContextEquiv nonConfluentContext [.mk [d] []] [colonCoda, colonCoda] :=
      .step (.mk [d] []) [colonCoda, colonCoda] rfl
    exact .trans (.symm h1) h2

/-! ### Section 3: Genesis -/

/-- The initial empty context `δ₀` with empty domain. -/
def emptyContext : Context := fun _ => none

/-- The empty context has no fixed points and no atoms, and `()` is its unique invariant data. -/
theorem emptyContext_properties :
    (∀ c, ¬ IsFixedPoint emptyContext c) ∧
      (∀ c, ¬ IsAtom emptyContext c) ∧
      (∀ A, IsInvariant emptyContext A ↔ A = emptyData) ∧
      (∀ A B, ContextEquiv emptyContext A B ↔ A = B) := by
  refine ⟨(fun _ h => by cases h), ?_, ?_, ?_⟩
  · rintro c ⟨a, ha, _⟩
    cases ha
  · intro A
    constructor
    · intro h
      cases A with
      | nil => rfl
      | cons c cs =>
        rcases h c List.mem_cons_self with ⟨hfp, _, _⟩
        cases hfp
    · rintro rfl
      exact isInvariant_emptyData emptyContext
  · intro A B
    exact contextEquiv_iff_eq_of_isFixedPointOnly (fun _ _ h => by cases h)

/-- Choice 1 in Genesis: `δ((:)) = ()`. -/
def choice1Context : Context
  | .mk [] [] => some []
  | _ => none

private lemma choice1Context_collapse_list (Xs : List Coda)
    (hxs : ∀ x ∈ Xs, ContextEquiv choice1Context [x] []) :
    ContextEquiv choice1Context Xs [] := by
  induction Xs with
  | nil => exact .refl []
  | cons x xs ih =>
    have hx := hxs x List.mem_cons_self
    have hrest := ih (fun y hy => hxs y (List.mem_cons_of_mem x hy))
    have hcat : ContextEquiv choice1Context ([x] ++ xs) ([] ++ []) :=
      .append hx hrest
    simpa using hcat

private lemma choice1Context_collapse_coda :
    ∀ c : Coda, ContextEquiv choice1Context [c] []
  | .mk L R =>
    have hL : ContextEquiv choice1Context L [] :=
      choice1Context_collapse_list L (fun x _ => choice1Context_collapse_coda x)
    have hR : ContextEquiv choice1Context R [] :=
      choice1Context_collapse_list R (fun y _ => choice1Context_collapse_coda y)
    .trans (.pair hL hR) (.step colonCoda [] rfl)

/-- Choice 1 causes every pure data sequence to collapse to the empty sequence `()` under
context equivalence. -/
theorem choice1Context_collapse :
    (∀ c : Coda, ContextEquiv choice1Context [c] []) ∧
      (∀ A : PureData, ContextEquiv choice1Context A []) :=
  ⟨choice1Context_collapse_coda,
   fun A => choice1Context_collapse_list A (fun c _ => choice1Context_collapse_coda c)⟩

/-- Choice 2 (generalized) Genesis context: `δ((: X)) = (: X)` for all data `X`. -/
def genesisContext : Context
  | .mk [] X => some [.mk [] X]
  | _ => none

/-- `emptyContext ≤ genesisContext`, and every `(: X)` is a fixed point (and hence an atom) in
`genesisContext`. -/
theorem genesisContext_isAtom (X : PureData) :
    emptyContext ≤ genesisContext ∧
      IsFixedPoint genesisContext (genesisAtomCoda X) ∧
      IsAtom genesisContext (genesisAtomCoda X) := by
  have hfp : IsFixedPoint genesisContext (genesisAtomCoda X) := rfl
  exact ⟨(fun _ _ h => by cases h), hfp, hfp.isAtom⟩

/-- `genesisContext` is a fixed-point-only context, so `(:)` is an invariant atom in
`genesisContext`. -/
theorem genesisContext_colon_invariant :
    IsFixedPointOnlyContext genesisContext ∧
      IsInvariant genesisContext colonData := by
  refine ⟨?_, ?_⟩
  · intro c d h
    cases c with
    | mk L R =>
      cases L with
      | nil =>
        simp only [genesisContext, Option.some.injEq] at h
        exact h.symm
      | cons _ _ => cases h
  · intro c hc
    simp only [colonData, List.mem_singleton] at hc
    subst hc
    exact .mk rfl (fun _ hx => by cases hx) (fun _ hx => by cases hx)

/-- Every fixed-point-only context is confluent with the identity normal-form evaluator. -/
def IsFixedPointOnlyContext.toConfluentContext {δ : Context} (hδ : IsFixedPointOnlyContext δ) :
    ConfluentContext δ :=
  ⟨id, .refl, fun c d h => (hδ c d h).symm, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- `emptyContext` and `genesisContext` are confluent with the identity normal-form evaluator. -/
def emptyConfluent : ConfluentContext emptyContext :=
  IsFixedPointOnlyContext.toConfluentContext (fun _ _ h => by cases h)
/-- `genesisContext` is a confluent context with the identity normal-form evaluator. -/
def genesisConfluent : ConfluentContext genesisContext :=
  genesisContext_colon_invariant.1.toConfluentContext

mutual
  /-- Total number of `Coda.mk` nodes occurring in a coda (including itself). -/
  def Coda.codaCount : Coda → ℕ
    | .mk L R => 1 + dataCodaCount L + dataCodaCount R
  /-- Total number of `Coda.mk` nodes occurring in a pure data sequence. -/
  def dataCodaCount : PureData → ℕ
    | [] => 0
    | c :: cs => c.codaCount + dataCodaCount cs
end

@[simp] lemma Coda.codaCount_mk (L R : PureData) :
    (Coda.mk L R).codaCount = 1 + dataCodaCount L + dataCodaCount R := rfl
@[simp] lemma dataCodaCount_nil : dataCodaCount [] = 0 := rfl
@[simp] lemma dataCodaCount_cons (c : Coda) (cs : PureData) :
    dataCodaCount (c :: cs) = c.codaCount + dataCodaCount cs := rfl
@[simp] lemma dataCodaCount_append (A B : PureData) :
    dataCodaCount (A ++ B) = dataCodaCount A + dataCodaCount B := by
  induction A with | nil => simp | cons _ _ ih => simp [ih, Nat.add_assoc]

/-- A pure data sequence has zero `Coda.mk` nodes iff it is empty. -/
theorem dataCodaCount_eq_zero_iff (A : PureData) : dataCodaCount A = 0 ↔ A = [] := by
  rcases A with _ | ⟨⟨L, R⟩, cs⟩
  · simp
  · simp only [dataCodaCount_cons, Coda.codaCount_mk, reduceCtorEq, iff_false]; omega

/-- A pure data sequence has exactly one `Coda.mk` node iff it is `[(:)]`. -/
theorem dataCodaCount_eq_one_iff (A : PureData) : dataCodaCount A = 1 ↔ A = [colonCoda] := by
  refine ⟨fun h => ?_, by rintro rfl; rfl⟩
  rcases A with _ | ⟨⟨L, R⟩, cs⟩
  · simp at h
  · simp only [dataCodaCount_cons, Coda.codaCount_mk] at h
    rw [(dataCodaCount_eq_zero_iff L).mp (by omega), (dataCodaCount_eq_zero_iff R).mp (by omega),
      (dataCodaCount_eq_zero_iff cs).mp (by omega)]; rfl

/-- Any pure data sequence other than `()` and `(:)` contains at least two `Coda.mk` nodes. -/
theorem two_le_dataCodaCount {d : PureData} (hd0 : d ≠ []) (hd1 : d ≠ [colonCoda]) :
    2 ≤ dataCodaCount d := by
  have := mt (dataCodaCount_eq_zero_iff d).mp hd0
  have := mt (dataCodaCount_eq_one_iff d).mp hd1; omega

/-- Choice 3 in Genesis: `δ((:)) = d` for a replacement `d` other than `()` or `(:)`. -/
def choice3Context (d : PureData) : Context
  | .mk [] [] => some d
  | _ => none

mutual
  /-- Replaces every `(:)` leaf coda in `c` with `d`. -/
  def codaSubstColon (d : PureData) : Coda → PureData
    | .mk [] [] => d
    | .mk L R => [.mk (dataSubstColon d L) (dataSubstColon d R)]
  /-- Replaces every `(:)` leaf coda in `A` with `d`. -/
  def dataSubstColon (d : PureData) : PureData → PureData
    | [] => []
    | c :: cs => codaSubstColon d c ++ dataSubstColon d cs
end

/-- One simultaneous Choice 3 rewriting step replacing every `(:)` leaf by `d`. -/
abbrev choice3Step (d : PureData) : PureData → PureData := dataSubstColon d

lemma dataSubstColon_eq_flatMap (d A : PureData) :
    dataSubstColon d A = A.flatMap (codaSubstColon d) := by
  induction A with | nil => rfl | cons _ _ ih => simp [dataSubstColon, ih]

private lemma codaSubstColon_strict_growth {d : PureData} (hd : 2 ≤ dataCodaCount d) :
    ∀ c : Coda, c.codaCount < dataCodaCount (codaSubstColon d c)
  | .mk [] [] => by simp only [codaSubstColon, Coda.codaCount_mk, dataCodaCount_nil]; omega
  | .mk [] (r :: rs) => by
    have := codaSubstColon_strict_growth hd r; have := dataSubstColon_le_growth hd rs
    simp only [codaSubstColon, dataSubstColon, Coda.codaCount_mk, dataCodaCount_cons,
      dataCodaCount_nil, dataCodaCount_append]; omega
  | .mk (l :: ls) R => by
    have := codaSubstColon_strict_growth hd l; have := dataSubstColon_le_growth hd ls
    have := dataSubstColon_le_growth hd R
    simp only [codaSubstColon, dataSubstColon, Coda.codaCount_mk, dataCodaCount_cons,
      dataCodaCount_nil, dataCodaCount_append]; omega
where
  dataSubstColon_le_growth (hd : 2 ≤ dataCodaCount d) :
      ∀ A : PureData, dataCodaCount A ≤ dataCodaCount (dataSubstColon d A)
    | [] => le_rfl
    | c :: cs => by
      have := codaSubstColon_strict_growth hd c; have := dataSubstColon_le_growth hd cs
      simp only [dataSubstColon, dataCodaCount_cons, dataCodaCount_append]; omega

private lemma codaSubstColon_contextEquiv (d : PureData) :
    ∀ c : Coda, ContextEquiv (choice3Context d) [c] (codaSubstColon d c)
  | .mk [] [] => .step colonCoda d rfl
  | .mk [] (r :: rs) => .pair (.refl []) (dataSubstColon_contextEquiv (r :: rs))
  | .mk (l :: ls) R => .pair (dataSubstColon_contextEquiv (l :: ls)) (dataSubstColon_contextEquiv R)
where
  dataSubstColon_contextEquiv :
      ∀ A : PureData, ContextEquiv (choice3Context d) A (dataSubstColon d A)
    | [] => .refl []
    | c :: cs => by
      simpa [dataSubstColon] using
        ContextEquiv.append (codaSubstColon_contextEquiv d c) (dataSubstColon_contextEquiv cs)

/-- Choice 3 causes the number of `Coda.mk` nodes in any non-empty pure data sequence `A` to grow
strictly at every simultaneous `(:)`-replacement step, and therefore without bound under iteration,
while remaining equivalent to `A` in `choice3Context d`. -/
theorem choice3_unbounded_growth {d A : PureData}
    (hd0 : d ≠ []) (hd1 : d ≠ [colonCoda]) (hA : A ≠ []) :
    dataCodaCount A < dataCodaCount (dataSubstColon d A) ∧
      (∀ n : ℕ, dataCodaCount A + n ≤ dataCodaCount ((dataSubstColon d)^[n] A)) ∧
      (∀ n : ℕ, ContextEquiv (choice3Context d) A ((dataSubstColon d)^[n] A)) := by
  have hd := two_le_dataCodaCount hd0 hd1
  have hstep : ∀ B : PureData, B ≠ [] → dataCodaCount B < dataCodaCount (dataSubstColon d B) := by
    rintro (_ | ⟨c, cs⟩) hB
    · exact absurd rfl hB
    · have := codaSubstColon_strict_growth hd c
      have := codaSubstColon_strict_growth.dataSubstColon_le_growth hd cs
      simp only [dataSubstColon, dataCodaCount_cons, dataCodaCount_append]; omega
  refine ⟨hstep A hA, fun n => ?_, fun n => ?_⟩
  · induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have hne : (dataSubstColon d)^[n] A ≠ [] := fun heq => by
        have := mt (dataCodaCount_eq_zero_iff A).mp hA
        rw [heq, dataCodaCount_nil] at ih; omega
      have := hstep _ hne; omega
  · induction n with
    | zero => exact .refl A
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact .trans ih (codaSubstColon_contextEquiv.dataSubstColon_contextEquiv d _)

/-- Equation (1) definitional extension `δ ∪ δ_a` mapping `(a A : B) ↦ f A B` for a fixed atom `a`
outside the existing domain of `δ`. -/
def extendContext (δ : Context) (a : Coda) (f : PureData → PureData → PureData) : Context :=
  fun c =>
    match δ c with
    | some d => some d
    | none =>
        match c.left with
        | head :: A => if head = a then some (f A c.right) else none
        | [] => none

/-- Extending a context `δ` on codas outside its domain preserves the partial order `δ ≤ δ ∪ δ_a`
and evaluates `(a A : B)` to `f A B` when `(a A : B)` is not already in the domain of `δ`. -/
theorem extendContext_le_and_eval (δ : Context) (a : Coda)
    (f : PureData → PureData → PureData) (A B : PureData)
    (hdom : δ (Coda.mk (a :: A) B) = none) :
    δ ≤ extendContext δ a f ∧
      extendContext δ a f (Coda.mk (a :: A) B) = some (f A B) := by
  refine ⟨(fun c d h => by simp [extendContext, h]), ?_⟩
  simp [extendContext, hdom]

/-- The genesis atom `(: (:))` used as the tag for the `pass` extension rule. -/
def passAtomCoda : Coda := Coda.mk [] [colonCoda]

/-- Non-trivial confluent computational context extending `genesisContext` by the `pass` rule
`(pass A : B) ↦ B` where `pass := (: (:))`. -/
def passExtendContext : Context :=
  extendContext genesisContext passAtomCoda (fun _ B => B)

mutual
  /-- Structural normal-form evaluator for a single coda in `passExtendContext`. -/
  def passExtendNfCoda : Coda → PureData
    | .mk L R =>
        let L' := passExtendNf L
        let R' := passExtendNf R
        match L' with
        | head :: _ => if head = passAtomCoda then R' else [.mk L' R']
        | [] => [.mk [] R']
  /-- Structural normal-form evaluator for pure data in `passExtendContext`. -/
  def passExtendNf : PureData → PureData
    | [] => []
    | c :: cs => passExtendNfCoda c ++ passExtendNf cs
end

end Papers.arxiv_2508_14271
end

public section
namespace Papers.arxiv_2508_14271

private lemma passExtendNf_append (A B : PureData) :
    passExtendNf (A ++ B) = passExtendNf A ++ passExtendNf B := by
  induction A with
  | nil => rfl
  | cons _ _ ih => simp only [List.cons_append, passExtendNf, ih, List.append_assoc]

private lemma passExtendNfCoda_passAtom : passExtendNfCoda passAtomCoda = [passAtomCoda] := rfl

private lemma passExtendNf_idemp_coda :
    ∀ c : Coda, passExtendNf (passExtendNfCoda c) = passExtendNfCoda c
  | .mk L R => by
    have ihL := passExtendNf_idemp_list L; have ihR := passExtendNf_idemp_list R
    simp only [passExtendNfCoda]
    split
    · rename_i head tl hL
      split_ifs with hhead
      · exact ihR
      · rw [passExtendNf, passExtendNf, List.append_nil, passExtendNfCoda, ihL, ihR, hL]
        simp only [hhead, ↓reduceIte]
    · rename_i hL
      rw [passExtendNf, passExtendNf, List.append_nil, passExtendNfCoda, ← hL, ihL, ihR, hL]
where
  passExtendNf_idemp_list : ∀ A : PureData, passExtendNf (passExtendNf A) = passExtendNf A
    | [] => rfl
    | c :: cs => by
      simp only [passExtendNf, passExtendNf_append, passExtendNf_idemp_coda c,
        passExtendNf_idemp_list cs]

private lemma passExtendNf_equiv_coda :
    ∀ c : Coda, ContextEquiv passExtendContext [c] (passExtendNfCoda c)
  | .mk L R => by
    have hpair : ContextEquiv passExtendContext [.mk L R]
        [.mk (passExtendNf L) (passExtendNf R)] :=
      .pair (passExtendNf_equiv_list L) (passExtendNf_equiv_list R)
    simp only [passExtendNfCoda]
    split
    · rename_i head tl hL'
      split_ifs with hhead
      · subst hhead
        exact .trans (hL' ▸ hpair)
          (.step _ _ (by simp [passExtendContext, extendContext, genesisContext]))
      · exact hL' ▸ hpair
    · rename_i hL'; exact hL' ▸ hpair
where
  passExtendNf_equiv_list : ∀ A : PureData, ContextEquiv passExtendContext A (passExtendNf A)
    | [] => .refl []
    | c :: cs => by
      simpa [passExtendNf] using
        ContextEquiv.append (passExtendNf_equiv_coda c) (passExtendNf_equiv_list cs)

private lemma passExtendNf_invariant_coda :
    ∀ {c : Coda}, IsInvariantCoda passExtendContext c → passExtendNfCoda c = [c]
  | .mk L R, .mk hfp hL hR => by
    have hinvL := passExtendNf_invariant_list hL; have hinvR := passExtendNf_invariant_list hR
    cases L with
    | nil => simp [passExtendNfCoda, hinvL, hinvR]
    | cons head tl =>
      simp only [passExtendNfCoda, hinvL, hinvR]
      split_ifs with hhead
      · subst hhead
        simp only [IsFixedPoint, passExtendContext, extendContext, genesisContext,
          Coda.left_mk, Coda.right_mk, ↓reduceIte, Option.some.injEq] at hfp
        have hcnt := congrArg dataCodaCount hfp
        simp only [dataCodaCount_cons, Coda.codaCount_mk, dataCodaCount_nil] at hcnt; omega
      · rfl
where
  passExtendNf_invariant_list :
      ∀ {A : PureData}, (∀ c ∈ A, IsInvariantCoda passExtendContext c) → passExtendNf A = A
    | [], _ => rfl
    | c :: cs, h => by
      simp [passExtendNf, passExtendNf_invariant_coda (h c List.mem_cons_self),
        passExtendNf_invariant_list (fun x hx => h x (List.mem_cons_of_mem c hx))]

/-- `passExtendContext` is a confluent context with normal-form evaluator `passExtendNf`. -/
def passExtendConfluent : ConfluentContext passExtendContext where
  nf := passExtendNf
  nf_equiv := passExtendNf_equiv_coda.passExtendNf_equiv_list
  nf_step c d h := by
    cases c with
    | mk L R =>
      cases L with
      | nil =>
        simp only [passExtendContext, extendContext, genesisContext, Option.some.injEq] at h
        subst h; rfl
      | cons head tl =>
        simp only [passExtendContext, extendContext, genesisContext, Coda.left_mk,
          Coda.right_mk] at h
        split_ifs at h with hhead
        subst hhead; injection h with h; subst h
        simp [passExtendNf, passExtendNfCoda, passExtendNfCoda_passAtom]
  nf_append A B := by
    rw [passExtendNf_append, passExtendNf_append,
      passExtendNf_idemp_coda.passExtendNf_idemp_list,
      passExtendNf_idemp_coda.passExtendNf_idemp_list]
  nf_pair A B := by
    simp only [passExtendNf, List.append_nil, passExtendNfCoda,
      passExtendNf_idemp_coda.passExtendNf_idemp_list]
  nf_invariant _ hA := passExtendNf_invariant_coda.passExtendNf_invariant_list hA

@[simp]
lemma passExtendConfluent_nf : passExtendConfluent.nf = passExtendNf := by rfl

/-- `passExtendContext` is not a fixed-point-only context, and the non-fixed-point atom
`a := (pass : (:))` satisfies `a =_{passExtend} (:)` while `a^L ≠_{passExtend} (:)^L`. -/
theorem nonFixedAtom_left_ne_counterexample :
    let a : Coda := Coda.mk [passAtomCoda] [colonCoda]
    let b : Coda := colonCoda
    ¬ IsFixedPointOnlyContext passExtendContext ∧
      IsAtom passExtendContext a ∧
      IsAtom passExtendContext b ∧
      ContextEquiv passExtendContext [a] [b] ∧
      ¬ ContextEquiv passExtendContext a.left b.left := by
  dsimp
  let a : Coda := Coda.mk [passAtomCoda] [colonCoda]
  have hstep : passExtendContext a = some [colonCoda] := by
    simp [passExtendContext, extendContext, genesisContext, a]
  have hfp_b : IsFixedPoint passExtendContext colonCoda := rfl
  have heq : ContextEquiv passExtendContext [a] [colonCoda] := .step a [colonCoda] hstep
  refine ⟨fun hfp => ?_, ⟨colonCoda, hfp_b, heq⟩, hfp_b.isAtom, heq, fun hL => ?_⟩
  · have h := hfp a [colonCoda] hstep; simp [a, colonCoda, passAtomCoda] at h
  · have hnf := passExtendConfluent.contextEquiv_iff_nf_eq.mp hL
    simp [passExtendConfluent_nf, passExtendNf, passExtendNfCoda_passAtom, colonCoda] at hnf

/-- Head and tail cancellation for atoms in `passExtendContext`, instantiating
`ConfluentContext.atom_append_cancel_iff` on a non-fixed-point-only confluent context. -/
theorem passExtendConfluent_atom_append_cancel {a b : Coda}
    (ha : IsAtom passExtendContext a) (hb : IsAtom passExtendContext b) (A B : PureData) :
    (ContextEquiv passExtendContext ([a] ++ A) ([b] ++ B) ↔
      ContextEquiv passExtendContext [a] [b] ∧ ContextEquiv passExtendContext A B) ∧
    (ContextEquiv passExtendContext (A ++ [a]) (B ++ [b]) ↔
      ContextEquiv passExtendContext [a] [b] ∧ ContextEquiv passExtendContext A B) := by
  refine passExtendConfluent.atom_append_cancel_iff passExtendNf_append ?_ ha hb A B
  rintro ⟨_ | ⟨head, tl⟩, R⟩ hfp
  · simp [passExtendConfluent_nf, passExtendNf, passExtendNfCoda]
  · simp only [IsFixedPoint, passExtendContext, extendContext, genesisContext,
      Coda.left_mk, Coda.right_mk] at hfp
    split_ifs at hfp with hhead
    have hcnt := congrArg dataCodaCount (Option.some.inj hfp)
    simp only [dataCodaCount_cons, Coda.codaCount_mk, dataCodaCount_nil] at hcnt; omega

end Papers.arxiv_2508_14271
end

@[expose] public section
namespace Papers.arxiv_2508_14271

/-! ### Section 4.1: Bits, Bytes, and Words (`textAtomsContext`) -/

/-- A `(:)`-atom holding a bit `((:) A : B)`. -/
def bitAtomCoda (A B : PureData) : Coda := Coda.mk (colonCoda :: A) B

/-- A `((:):)`-atom holding a byte `(((:):) A : B)`. -/
def byteAtomCoda (A B : PureData) : Coda := Coda.mk (Coda.mk [colonCoda] [] :: A) B

/-- A `((:):(:))`-atom holding a word `(((:):(:)) A : B)`. -/
def wordAtomCoda (A B : PureData) : Coda := Coda.mk (Coda.mk [colonCoda] [colonCoda] :: A) B

/-- Context extending `genesisContext` with `(:)`-, `((:):)`-, and `((:):(:))`-atoms as fixed
points (`δ ∪ δ_{(:)} ∪ δ_{((:):)} ∪ δ_{((:):(:))}`). -/
def textAtomsContext : Context :=
  extendContext
    (extendContext
      (extendContext genesisContext colonCoda (fun A B => [bitAtomCoda A B]))
      (Coda.mk [colonCoda] []) (fun A B => [byteAtomCoda A B]))
    (Coda.mk [colonCoda] [colonCoda]) (fun A B => [wordAtomCoda A B])

/-- In `textAtomsContext`, every bit, byte, and word atom is a fixed point, and whenever `A` and
`B` are invariant, `[bitAtomCoda A B]`, `[byteAtomCoda A B]`, and `[wordAtomCoda A B]` are all
invariant. -/
theorem textAtomsContext_isInvariant (A B : PureData)
    (hA : IsInvariant textAtomsContext A) (hB : IsInvariant textAtomsContext B) :
    IsFixedPoint textAtomsContext (bitAtomCoda A B) ∧
      IsFixedPoint textAtomsContext (byteAtomCoda A B) ∧
      IsFixedPoint textAtomsContext (wordAtomCoda A B) ∧
      IsInvariant textAtomsContext [bitAtomCoda A B] ∧
      IsInvariant textAtomsContext [byteAtomCoda A B] ∧
      IsInvariant textAtomsContext [wordAtomCoda A B] := by
  have hbit : IsFixedPoint textAtomsContext (bitAtomCoda A B) := by
    simp [IsFixedPoint, textAtomsContext, extendContext, genesisContext, bitAtomCoda]
  have hbyte : IsFixedPoint textAtomsContext (byteAtomCoda A B) := by
    simp [IsFixedPoint, textAtomsContext, extendContext, genesisContext, byteAtomCoda, colonCoda]
  have hword : IsFixedPoint textAtomsContext (wordAtomCoda A B) := by
    simp [IsFixedPoint, textAtomsContext, extendContext, genesisContext, wordAtomCoda, colonCoda]
  have hcolonInv : IsInvariantCoda textAtomsContext colonCoda :=
    .mk (by simp [IsFixedPoint, textAtomsContext, extendContext, genesisContext])
      (fun _ hx => by cases hx) (fun _ hx => by cases hx)
  have hbyteTagInv : IsInvariantCoda textAtomsContext (Coda.mk [colonCoda] []) :=
    .mk (by simp [IsFixedPoint, textAtomsContext, extendContext, genesisContext, bitAtomCoda])
      (fun c hc => by simp only [List.mem_singleton] at hc; exact hc ▸ hcolonInv)
      (fun _ hx => by cases hx)
  have hwordTagInv : IsInvariantCoda textAtomsContext (Coda.mk [colonCoda] [colonCoda]) :=
    .mk (by simp [IsFixedPoint, textAtomsContext, extendContext, genesisContext, bitAtomCoda])
      (fun c hc => by simp only [List.mem_singleton] at hc; exact hc ▸ hcolonInv)
      (fun c hc => by simp only [List.mem_singleton] at hc; exact hc ▸ hcolonInv)
  have mkInv : ∀ (tag : Coda), IsFixedPoint textAtomsContext (Coda.mk (tag :: A) B) →
      IsInvariantCoda textAtomsContext tag → IsInvariant textAtomsContext [Coda.mk (tag :: A) B] :=
    fun tag hfp htag c hc => by
      simp only [List.mem_singleton] at hc; subst hc
      exact .mk hfp
        (fun x hx => by rcases List.mem_cons.mp hx with rfl | hx; exacts [htag, hA x hx]) hB
  exact ⟨hbit, hbyte, hword, mkInv _ hbit hcolonInv, mkInv _ hbyte hbyteTagInv,
    mkInv _ hword hwordTagInv⟩

/-! ### Section 4.2: Context-Level `ap` Step Extension -/

/-- Context extension `δ_{ap}` implementing the two-branch recursion
`(ap A : b B) ↦ (A : b) (ap A : B)` and `(ap A : ()) ↦ ()`. -/
def apStepContext (δ : Context) (apAtom : Coda) : Context :=
  extendContext δ apAtom (fun A B =>
    match B with
    | [] => []
    | b :: Bs => [Coda.mk A [b], Coda.mk (apAtom :: A) Bs])

/-- In `apStepContext δ apAtom`, `(ap A : b B) =_δ (A : b) (ap A : B)` and `(ap A : ()) =_δ ()`. -/
theorem apOp_context_step (δ : Context) (apAtom b : Coda) (A B : PureData)
    (hdom1 : δ (Coda.mk (apAtom :: A) (b :: B)) = none)
    (hdom2 : δ (Coda.mk (apAtom :: A) []) = none) :
    δ ≤ apStepContext δ apAtom ∧
      ContextEquiv (apStepContext δ apAtom)
        [Coda.mk (apAtom :: A) (b :: B)]
        ([Coda.mk A [b]] ++ [Coda.mk (apAtom :: A) B]) ∧
      ContextEquiv (apStepContext δ apAtom)
        [Coda.mk (apAtom :: A) []] [] := by
  have h1 := extendContext_le_and_eval δ apAtom
    (fun A B => match B with | [] => [] | b :: Bs => [Coda.mk A [b], Coda.mk (apAtom :: A) Bs])
    A (b :: B) hdom1
  have h2 := extendContext_le_and_eval δ apAtom
    (fun A B => match B with | [] => [] | b :: Bs => [Coda.mk A [b], Coda.mk (apAtom :: A) Bs])
    A [] hdom2
  exact ⟨h1.1, .step _ _ h1.2, .step _ _ h2.2⟩

/-! ### Section 4 & Section 16: Combinatoric and Glossary Primitives -/

/-- `pass` primitive: `(pass A : B) ↦ B`. -/
def passOp (_A B : PureData) : PureData := B
/-- `null` primitive: `(null A : B) ↦ ()`. -/
def nullOp (_A _B : PureData) : PureData := []
/-- `left` primitive: `(left A : B) ↦ A`. -/
def leftOp (A _B : PureData) : PureData := A
/-- `right` primitive: `(right A : B) ↦ B`. -/
def rightOp (_A B : PureData) : PureData := B
/-- `const` primitive: `(const A : B) ↦ A`. -/
def constOp (A _B : PureData) : PureData := A
/-- `put` primitive: `(put A : B) ↦ (A : B)`. -/
def putOp (A B : PureData) : PureData := [Coda.mk A B]
/-- `get0` helper: extracts `B` from a coda `(A : B)` matching tag `A`, and `()` otherwise. -/
def get0Op (A : PureData) (c : Coda) : PureData := if c.left = A then c.right else []
/-- `get` primitive: extracts and concatenates the right components of `A`-tagged codas in `B`. -/
def getOp (A B : PureData) : PureData := B.flatMap (get0Op A)
/-- `ap` primitive: applies `op A` to each coda of `B` and concatenates the results. -/
def apOp (op : PureData → Coda → PureData) (A B : PureData) : PureData := B.flatMap (op A)
/-- `atoms` primitive: replaces every coda in `B` by `(:)`. -/
def atomsOp (B : PureData) : PureData := List.replicate B.length colonCoda
/-- `bool` primitive: returns `()` ("true") if `B` is empty, and `[(:)]` ("false") otherwise. -/
def boolOp (_A B : PureData) : PureData := if B.isEmpty then [] else [colonCoda]
/-- `not` primitive: returns `[(:)]` if `B` is empty, and `()` otherwise. -/
def notOp (_A B : PureData) : PureData := if B.isEmpty then [colonCoda] else []
/-- `if` primitive: `(if () : B) ↦ B` and `(if a A : B) ↦ ()`. -/
def ifOp (cond B : PureData) : PureData := if cond.isEmpty then B else []
/-- `nif` primitive: `(nif () : B) ↦ ()` and `(nif a A : B) ↦ B`. -/
def nifOp (cond B : PureData) : PureData := if cond.isEmpty then [] else B
/-- `first` primitive: returns the first coda of `B` (or `()` if `B` is empty). -/
def firstOp (B : PureData) : PureData := B.take 1
/-- `last` primitive: returns the last coda of `B` (or `()` if `B` is empty). -/
def lastOp (B : PureData) : PureData := B.drop (B.length - 1)
/-- `rev` primitive: reverses the sequence of codas in `B`. -/
def revOp (B : PureData) : PureData := B.reverse
/-- `remove` primitive: strips prefix `A` from `B` if `B` starts with `A`, else returns `B`. -/
def removeOp (A B : PureData) : PureData := if A <+: B then B.drop A.length else B
/-- `is` primitive: keeps only the codas of `B` that belong to `A`. -/
def isOp (A B : PureData) : PureData := B.filter (fun c => decide (c ∈ A))
/-- `isnt` primitive: keeps only the codas of `B` that do not belong to `A`. -/
def isntOp (A B : PureData) : PureData := B.filter (fun c => decide (c ∉ A))
/-- `once` primitive: keeps the first occurrence of each coda of `B` belonging to `A`. -/
def onceOp (A B : PureData) : PureData :=
  ((B.filter (fun c => decide (c ∈ A))).reverse.dedup).reverse

@[simp] lemma mem_onceOp {A B : PureData} {c : Coda} : c ∈ onceOp A B ↔ c ∈ B ∧ c ∈ A := by
  simp [onceOp]

lemma onceOp_keeps_first {a b : Coda} (hab : a ≠ b) : onceOp [a, b] [a, b, a] = [a, b] := by
  simp [onceOp, List.dedup, List.pwFilter, hab, hab.symm]

/-- Basic evaluation identities for the Section 4 and Section 16 Glossary primitives. -/
theorem glossary_primitives_eval (A B : PureData) :
    passOp A B = B ∧ nullOp A B = [] ∧ leftOp A B = A ∧ rightOp A B = B ∧
      constOp A B = A ∧ getOp A (putOp A B) = B ∧ (atomsOp B).length = B.length ∧
      boolOp A [] = [] ∧ notOp A [] = [colonCoda] ∧ ifOp [] B = B ∧
      nifOp [] B = [] ∧ revOp (revOp B) = B :=
  ⟨rfl, rfl, rfl, rfl, rfl, by simp [getOp, putOp, get0Op], List.length_replicate,
   rfl, rfl, rfl, rfl, List.reverse_reverse B⟩

/-! ### Section 4.3: Minimal Internal Language -/

/-- Minimal internal language expressions built from left input `A`, right input `B`,
concatenation (`cat`), and pairing (`pair`). -/
inductive LangExpr : Type
  | varA
  | varB
  | cat (x y : LangExpr)
  | pair (x y : LangExpr)
  deriving DecidableEq, Repr

/-- Evaluation of a minimal internal language expression on left data `A` and right data `B`. -/
def LangExpr.eval (A B : PureData) : LangExpr → PureData
  | .varA => A
  | .varB => B
  | .cat x y => x.eval A B ++ y.eval A B
  | .pair x y => [Coda.mk (x.eval A B) (y.eval A B)]

/-- Non-genesis tag coda `((:):)` isolating encoded language expressions from genesis atoms. -/
def langTagCoda : Coda := Coda.mk [colonCoda] []

/-- Injective encoding of a minimal internal language expression as a non-genesis coda. -/
def langExprCoda : LangExpr → Coda
  | .varA => Coda.mk [langTagCoda] []
  | .varB => Coda.mk [langTagCoda] [colonCoda]
  | .cat x y => Coda.mk [langTagCoda, langExprCoda x] [langExprCoda y]
  | .pair x y => Coda.mk [langTagCoda, colonCoda, langExprCoda x] [langExprCoda y]

/-- Structural decoder recovering a `LangExpr` from its `langExprCoda` encoding. -/
def decodeLangExprCoda : Coda → Option LangExpr
  | .mk [.mk [.mk [] []] []] [] => some .varA
  | .mk [.mk [.mk [] []] []] [.mk [] []] => some .varB
  | .mk [.mk [.mk [] []] [], x] [y] =>
      match decodeLangExprCoda x, decodeLangExprCoda y with
      | some ex, some ey => some (.cat ex ey)
      | _, _ => none
  | .mk [.mk [.mk [] []] [], .mk [] [], x] [y] =>
      match decodeLangExprCoda x, decodeLangExprCoda y with
      | some ex, some ey => some (.pair ex ey)
      | _, _ => none
  | _ => none
termination_by c => c.codaCount
decreasing_by
  all_goals simp only [Coda.codaCount_mk, dataCodaCount_cons, dataCodaCount_nil]; omega

@[simp]
lemma decodeLangExprCoda_langExprCoda (e : LangExpr) :
    decodeLangExprCoda (langExprCoda e) = some e := by
  induction e with
  | varA => simp [langExprCoda, langTagCoda, colonCoda, decodeLangExprCoda]
  | varB => simp [langExprCoda, langTagCoda, colonCoda, decodeLangExprCoda]
  | cat x y ihx ihy => simp [langExprCoda, langTagCoda, colonCoda, decodeLangExprCoda, ihx, ihy]
  | pair x y ihx ihy => simp [langExprCoda, langTagCoda, colonCoda, decodeLangExprCoda, ihx, ihy]

/-- `langExprCoda` encodes distinct minimal internal language expressions as distinct codas. -/
theorem langExprCoda_injective : Function.Injective langExprCoda := by
  intro e₁ e₂ h
  have hdec := congrArg decodeLangExprCoda h
  rw [decodeLangExprCoda_langExprCoda, decodeLangExprCoda_langExprCoda] at hdec
  exact Option.some.inj hdec

/-- Context extension adding the minimal internal language evaluation rule
`(langExprCoda e :: A : B) ↦ e.eval A B` on codas outside the domain of `δ`. -/
def langContext (δ : Context) : Context :=
  fun c =>
    match δ c with
    | some d => some d
    | none =>
        match c.left with
        | head :: A =>
            match decodeLangExprCoda head with
            | some e => some (e.eval A c.right)
            | none => none
        | [] => none

/-- Extending `δ` by the minimal internal language preserves `δ ≤ langContext δ` and evaluates
`(langExprCoda e :: A : B)` to `e.eval A B` whenever that coda is outside the domain of `δ`. -/
theorem langContext_le_and_eval (δ : Context) (e : LangExpr) (A B : PureData)
    (hdom : δ (Coda.mk (langExprCoda e :: A) B) = none) :
    δ ≤ langContext δ ∧
      langContext δ (Coda.mk (langExprCoda e :: A) B) = some (e.eval A B) := by
  refine ⟨fun c d h => by simp [langContext, h], ?_⟩
  simp [langContext, hdom, decodeLangExprCoda_langExprCoda]

/-- Extending `genesisContext` with the minimal internal language preserves every genesis atom
`(: X)` as a fixed point without colliding with encoded language expressions. -/
theorem langContext_preserves_genesis (X : PureData) :
    IsFixedPoint (langContext genesisContext) (genesisAtomCoda X) := by
  simp [IsFixedPoint, langContext, genesisContext, genesisAtomCoda]

/-- Evaluation examples for the minimal internal language: `({B} : 1 2 3) = 1 2 3`,
`({B B} : 1 2 3) = 1 2 3 1 2 3`, and `({A B} a b : 1 2) = a b 1 2`, both directly via
`LangExpr.eval` and inside `langContext emptyContext`. -/
theorem langExpr_eval_examples (a b c₁ c₂ c₃ : Coda) :
    LangExpr.varB.eval [] [c₁, c₂, c₃] = [c₁, c₂, c₃] ∧
      (LangExpr.cat .varB .varB).eval [] [c₁, c₂, c₃] = [c₁, c₂, c₃, c₁, c₂, c₃] ∧
      (LangExpr.cat .varA .varB).eval [a, b] [c₁, c₂] = [a, b, c₁, c₂] ∧
      langContext emptyContext (Coda.mk [langExprCoda .varB] [c₁, c₂, c₃]) =
        some [c₁, c₂, c₃] ∧
      langContext emptyContext (Coda.mk [langExprCoda (.cat .varB .varB)] [c₁, c₂, c₃]) =
        some [c₁, c₂, c₃, c₁, c₂, c₃] ∧
      langContext emptyContext (Coda.mk [langExprCoda (.cat .varA .varB), a, b] [c₁, c₂]) =
        some [a, b, c₁, c₂] :=
  ⟨rfl, rfl, rfl,
   (langContext_le_and_eval emptyContext .varB [] [c₁, c₂, c₃] rfl).2,
   (langContext_le_and_eval emptyContext (.cat .varB .varB) [] [c₁, c₂, c₃] rfl).2,
   (langContext_le_and_eval emptyContext (.cat .varA .varB) [a, b] [c₁, c₂] rfl).2⟩

/-! ### Section 4.4: System Equality Test and Definitional Extension (`def`) -/

/-- Structural equality test `(= A : B)` on invariant normal forms, returning `()` ("true") when
`A = B` and `[(:)]` ("false") when `A ≠ B`. -/
def eqTestOp (A B : PureData) : PureData :=
  if A = B then [] else [colonCoda]

/-- The structural equality test `eqTestOp A B` returns empty data `()` if and only if `A = B`. -/
lemma eqTestOp_eq_nil_iff (A B : PureData) : eqTestOp A B = [] ↔ A = B := by
  simp [eqTestOp]

/-- Context-level equality test comparing normal forms in a confluent context `δ`. -/
def contextEqTest {δ : Context} (hδ : ConfluentContext δ) (A B : PureData) : PureData :=
  eqTestOp (hδ.nf A) (hδ.nf B)

/-- In any confluent context `δ`, `contextEqTest hδ A B` returns empty data `()` if and only
if `A =_δ B`. -/
theorem contextEqTest_eq_nil_iff {δ : Context} (hδ : ConfluentContext δ) (A B : PureData) :
    contextEqTest hδ A B = [] ↔ ContextEquiv δ A B := by
  rw [contextEqTest, eqTestOp_eq_nil_iff, hδ.contextEquiv_iff_nf_eq]

/-- Context extension added by `(def name : body)`: maps `(name A' : B') ↦ (body A' : B')`. -/
def defExtendContext (δ : Context) (name : Coda) (body : PureData) : Context :=
  extendContext δ name (fun A' B' => [Coda.mk (body ++ A') B'])

/-- Evaluating a fresh definition introduced by `defExtendContext δ name body`. -/
theorem defExtendContext_eval (δ : Context) (name : Coda) (body A' B' : PureData)
    (hdom : δ (Coda.mk (name :: A') B') = none) :
    δ ≤ defExtendContext δ name body ∧
      defExtendContext δ name body (Coda.mk (name :: A') B') =
        some [Coda.mk (body ++ A') B'] ∧
      ContextEquiv (defExtendContext δ name body)
        [Coda.mk (name :: A') B'] [Coda.mk (body ++ A') B'] := by
  have h := extendContext_le_and_eval δ name (fun A' B' => [Coda.mk (body ++ A') B']) A' B' hdom
  exact ⟨h.1, h.2, .step _ _ h.2⟩

/-! ### Section 16: Remaining Glossary Primitives -/

/-- `prod` primitive: `(prod : B) ↦ B` and `(prod a A : B) ↦ (a^R : prod A : B)`. -/
def prodOp : PureData → PureData → PureData
  | [], B => B
  | a :: as, B => [Coda.mk a.right (prodOp as B)]

/-- `sum` primitive: `(sum : B) ↦ ()` and `(sum a A : B) ↦ (a^R : B) (sum A : B)`. -/
def sumOp : PureData → PureData → PureData
  | [], _ => []
  | a :: as, B => Coda.mk a.right B :: sumOp as B

/-- Domain tag of a coda `c`, extracted as the leading coda of `c.left` (or `()` if empty). -/
def codaDomain (c : Coda) : PureData := c.left.take 1

/-- `domain` primitive: replaces each coda `b` in `B` by its domain `dom b`. -/
def domainOp (dom : Coda → PureData) : PureData → PureData := fun B => B.flatMap dom

/-- `map` primitive: filters codas in `B` satisfying predicate `p`. -/
def mapOp (p : Coda → Bool) : PureData → PureData := List.filter p

/-- `has` primitive: filters `B` to those codas whose domain equals `A`. -/
def hasOp (A B : PureData) : PureData := B.filter (fun c => decide (codaDomain c = A))

/-- `hasnt` primitive: filters `B` to those codas whose domain differs from `A`. -/
def hasntOp (A B : PureData) : PureData := B.filter (fun c => decide (codaDomain c ≠ A))

/-- `aq` primitive: `(aq a₁ a₂ A : B) ↦ (a₁ a₂ : B) (aq a₁ A : B)`, and `()` for shorter left
sequences. -/
def aqOp : PureData → PureData → PureData
  | a₁ :: a₂ :: as, B => Coda.mk [a₁, a₂] B :: aqOp (a₁ :: as) B
  | _, _ => []
termination_by A _ => A.length

/-- `ar` primitive: forms all codas `(a a_i : b_j)` for `a_i ∈ A` and `b_j ∈ B`. -/
def arOp (a : Coda) (A B : PureData) : PureData :=
  A.flatMap (fun ai => B.map (fun bj => Coda.mk [a, ai] [bj]))

/-- Fuel-bounded `while` primitive: iterates `step` up to `n` times, halting immediately once
`step B = B`. -/
def whileFuel (step : PureData → PureData) : ℕ → PureData → PureData
  | 0, B => B
  | n + 1, B => if step B = B then B else whileFuel step n (step B)

/-- A fixed point of `step` is preserved by `whileFuel` for every fuel budget `n`. -/
lemma whileFuel_fixed_of_eq (step : PureData → PureData) (n : ℕ) (B : PureData)
    (hfix : step B = B) : whileFuel step n B = B := by
  cases n with | zero => rfl | succ n => simp [whileFuel, hfix]

/-- Literal two-branch Glossary definition of `once` (`(once A : b B) ↦ (once A : b) (once A : B)`,
`(once A : b) ↦ b` if `b ∈ A`), which coincides with `isOp A B` and does not deduplicate. -/
def onceGlossaryLiteral (A B : PureData) : PureData := isOp A B

/-- Counterexample showing that the literal Glossary `once` recurrence (`onceGlossaryLiteral`)
retains duplicates and differs from deduplicating `onceOp` on `[a, a]`. -/
theorem onceGlossaryLiteral_ne_onceOp_counterexample (a : Coda) :
    onceGlossaryLiteral [a] [a, a] ≠ onceOp [a] [a, a] := by
  simp [onceGlossaryLiteral, isOp, onceOp, List.dedup, List.pwFilter]

/-- Defining evaluation equations for the extended glossary primitives `prodOp`, `sumOp`, `hasOp`,
`hasntOp`, `aqOp`, `arOp`, and `whileFuel`. -/
theorem glossary_extended_eval (a a₁ a₂ b₁ c : Coda) (A B : PureData)
    (step : PureData → PureData) (n : ℕ) :
    prodOp [] B = B ∧ prodOp (a :: A) B = [Coda.mk a.right (prodOp A B)] ∧
      sumOp [] B = [] ∧ sumOp (a :: A) B = Coda.mk a.right B :: sumOp A B ∧
      (c ∈ hasOp A B ↔ c ∈ B ∧ codaDomain c = A) ∧
      (c ∈ hasntOp A B ↔ c ∈ B ∧ codaDomain c ≠ A) ∧
      aqOp [] B = [] ∧ aqOp [a₁] B = [] ∧
      aqOp (a₁ :: a₂ :: A) B = Coda.mk [a₁, a₂] B :: aqOp (a₁ :: A) B ∧
      arOp a [a₁] [b₁] = [Coda.mk [a, a₁] [b₁]] ∧
      arOp a (a₁ :: A) B = B.map (fun bj => Coda.mk [a, a₁] [bj]) ++ arOp a A B ∧
      (step B = B → whileFuel step (n + 1) B = B) ∧
      (step B ≠ B → whileFuel step (n + 1) B = whileFuel step n (step B)) := by
  refine ⟨rfl, rfl, rfl, rfl, by simp [hasOp], by simp [hasntOp], by simp [aqOp], by simp [aqOp],
    by simp [aqOp], by simp [arOp], rfl, fun hfix => whileFuel_fixed_of_eq step (n + 1) B hfix,
    fun hne => by simp [whileFuel, hne]⟩

/-! ### Section 15 Table 3: Counting Pure Data by Width and Depth -/

/-- Number of pure data sequences of maximum width `w` and maximum depth `d` (Table 3). -/
def pureDataCount (w : ℕ) : ℕ → ℕ
  | 0 => 1
  | d + 1 => ∑ k ∈ Finset.range (w + 1), pureDataCount w d ^ (2 * k)

/-- Exact verification of the entries in Table 3 of Section 15.1 (`tab:pure_data_counts`). -/
theorem table3_pureDataCount_values :
    (∀ d, pureDataCount 0 d = 1) ∧ pureDataCount 1 0 = 1 ∧ pureDataCount 1 1 = 2 ∧
      pureDataCount 1 2 = 5 ∧ pureDataCount 1 3 = 26 ∧ pureDataCount 1 4 = 677 ∧
      pureDataCount 2 1 = 3 ∧ pureDataCount 2 2 = 91 ∧ pureDataCount 3 1 = 4 ∧
      pureDataCount 3 2 = 4369 ∧ pureDataCount 4 1 = 5 ∧ pureDataCount 4 2 = 406901 :=
  ⟨fun d => by induction d with | zero => rfl | succ _ ih => simp [pureDataCount, ih], by decide⟩

/-- Exact verification of the Table 3 entry at width `2`, depth `3` (`68583243 ≈ 6.9 × 10^7`). -/
theorem table3_pureDataCount_w2_d3 : pureDataCount 2 3 = 68583243 := by
  simp [pureDataCount, Finset.sum_range_succ]

mutual
  /-- Nesting depth of a coda: `1 + max (dataDepth L) (dataDepth R)`. -/
  def Coda.depth : Coda → ℕ
    | .mk L R => 1 + max (dataDepth L) (dataDepth R)
  /-- Maximum nesting depth of a pure data sequence (`0` for the empty sequence). -/
  def dataDepth : PureData → ℕ
    | [] => 0
    | c :: cs => max c.depth (dataDepth cs)
end

mutual
  /-- Maximum sequence width occurring inside a coda. -/
  def Coda.width : Coda → ℕ
    | .mk L R => max (dataWidth L) (dataWidth R)
  /-- Maximum sequence width of a pure data sequence and all nested sequences. -/
  def dataWidth : PureData → ℕ
    | [] => 0
    | c :: cs => max (cs.length + 1) (max c.width (dataWidth cs))
end

lemma dataWidth_eq_foldr (A : PureData) :
    dataWidth A = max A.length (A.foldr (fun c acc => max c.width acc) 0) := by
  induction A with
  | nil => rfl
  | cons _ _ ih => simp only [dataWidth, List.length_cons, List.foldr_cons, ih]; omega

private lemma dataDepth_le_iff (A : PureData) (d : ℕ) :
    dataDepth A ≤ d ↔ ∀ c ∈ A, c.depth ≤ d := by
  induction A with | nil => simp [dataDepth] | cons _ _ ih => simp [dataDepth, ih]

private lemma dataWidth_le_iff (A : PureData) (w : ℕ) :
    dataWidth A ≤ w ↔ A.length ≤ w ∧ ∀ c ∈ A, c.width ≤ w := by
  induction A with
  | nil => simp [dataWidth]
  | cons _ _ ih =>
    simp only [dataWidth, List.length_cons, List.mem_cons, forall_eq_or_imp, max_le_iff, ih]
    exact ⟨fun ⟨h1, h2, _, h4⟩ => ⟨h1, h2, h4⟩, fun ⟨h1, h2, h4⟩ => ⟨h1, h2, by omega, h4⟩⟩

end Papers.arxiv_2508_14271
end

public section
namespace Papers.arxiv_2508_14271

mutual
  /-- Prefix-free left-then-right lexical serialization of a coda into `List ℕ`. -/
  def Coda.lexEncode : Coda → List ℕ
    | .mk L R => dataLexEncode L ++ dataLexEncode R
  /-- Prefix-free lexical serialization of pure data into `List ℕ`. -/
  def dataLexEncode : PureData → List ℕ
    | [] => [0]
    | c :: cs => 1 :: (c.lexEncode ++ dataLexEncode cs)
end

private def decodeDataLex : ℕ → List ℕ → Option (PureData × List ℕ)
  | 0, _ => none
  | _ + 1, 0 :: rest => some ([], rest)
  | n + 1, 1 :: rest =>
      match decodeDataLex n rest with
      | some (L, r1) =>
          match decodeDataLex n r1 with
          | some (R, r2) =>
              match decodeDataLex n r2 with
              | some (cs, r3) => some (Coda.mk L R :: cs, r3)
              | none => none
          | none => none
      | none => none
  | _ + 1, _ => none

private lemma decodeDataLex_dataLexEncode :
    ∀ (A : PureData) (n : ℕ) (rest : List ℕ),
      (dataLexEncode A).length ≤ n → decodeDataLex n (dataLexEncode A ++ rest) = some (A, rest)
  | [], n, rest, hn => by
    cases n with | zero => simp [dataLexEncode] at hn | succ _ => rfl
  | .mk L R :: cs, n, rest, hn => by
    cases n with
    | zero => simp [dataLexEncode] at hn
    | succ m =>
      simp only [dataLexEncode, Coda.lexEncode, List.length_cons, List.length_append] at hn
      simp only [dataLexEncode, Coda.lexEncode, List.cons_append, List.append_assoc, decodeDataLex]
      rw [decodeDataLex_dataLexEncode L m _ (by omega)]
      dsimp only
      rw [decodeDataLex_dataLexEncode R m _ (by omega)]
      dsimp only
      rw [decodeDataLex_dataLexEncode cs m _ (by omega)]

/-- `Coda.lexEncode` is injective. -/
theorem Coda.lexEncode_injective : Function.Injective Coda.lexEncode := by
  intro c₁ c₂ h
  have h1 : dataLexEncode [c₁] = dataLexEncode [c₂] := by simp [dataLexEncode, h]
  have hd := decodeDataLex_dataLexEncode [c₁] (dataLexEncode [c₁]).length [] le_rfl
  rw [h1, decodeDataLex_dataLexEncode [c₂] (dataLexEncode [c₂]).length [] le_rfl] at hd
  exact (List.singleton_inj.mp (Prod.mk.inj (Option.some.inj hd)).1).symm

/-- Canonical lexical `LinearOrder` on `Coda` induced by `Coda.lexEncode`. -/
instance Coda.instLinearOrder : LinearOrder Coda :=
  LinearOrder.lift' Coda.lexEncode Coda.lexEncode_injective

/-- `sort` primitive: sorts a pure data sequence in lexical order on `Coda`. -/
def sortOp (B : PureData) : PureData := B.insertionSort (· ≤ ·)

/-- `sortOp B` is a permutation of `B` sorted in lexical order. -/
theorem sortOp_perm (B : PureData) : (sortOp B).Perm B ∧ List.Pairwise (· ≤ ·) (sortOp B) :=
  ⟨List.perm_insertionSort _ B, List.pairwise_insertionSort _ B⟩

private def listsOfLength (C : Finset Coda) : ℕ → Finset PureData
  | 0 => {[]}
  | k + 1 => (C ×ˢ listsOfLength C k).image (fun p => p.1 :: p.2)

private lemma mem_listsOfLength (C : Finset Coda) (k : ℕ) (A : PureData) :
    A ∈ listsOfLength C k ↔ A.length = k ∧ ∀ c ∈ A, c ∈ C := by
  induction k generalizing A with
  | zero =>
    simp only [listsOfLength, Finset.mem_singleton, List.length_eq_zero_iff]
    exact ⟨fun h => ⟨h, fun _ hc => by cases h ▸ hc⟩, fun h => h.1⟩
  | succ k ih =>
    simp only [listsOfLength, Finset.mem_image, Finset.mem_product, Prod.exists]
    refine ⟨?_, ?_⟩
    · rintro ⟨c, cs, ⟨hc, hcs⟩, rfl⟩
      rw [ih] at hcs
      refine ⟨by simp [hcs.1], fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      exacts [hc, hcs.2 x hx]
    · rintro ⟨hlen, hmem⟩
      rcases A with _ | ⟨c, cs⟩
      · simp at hlen
      · exact ⟨c, cs, ⟨hmem c List.mem_cons_self,
          (ih cs).mpr ⟨by simpa using hlen, fun x hx => hmem x (List.mem_cons_of_mem c hx)⟩⟩, rfl⟩

private lemma card_listsOfLength (C : Finset Coda) (k : ℕ) :
    (listsOfLength C k).card = C.card ^ k := by
  induction k with
  | zero => simp [listsOfLength]
  | succ k ih =>
    have hinj : Function.Injective (fun p : Coda × PureData => p.1 :: p.2) := by
      rintro ⟨_, _⟩ ⟨_, _⟩ h; simp only [List.cons.injEq] at h; exact Prod.ext h.1 h.2
    rw [listsOfLength, Finset.card_image_of_injective _ hinj, Finset.card_product, ih, pow_succ']

/-- The finite set of all pure data sequences of width at most `w` and depth at most `d`. -/
def boundedPureDataFinset (w : ℕ) : ℕ → Finset PureData
  | 0 => {[]}
  | d + 1 =>
      let C := (boundedPureDataFinset w d ×ˢ boundedPureDataFinset w d).image
        (fun p => Coda.mk p.1 p.2)
      (Finset.range (w + 1)).biUnion (listsOfLength C)

/-- A pure data sequence belongs to `boundedPureDataFinset w d` iff its width is at most `w`
and its depth is at most `d`. -/
theorem mem_boundedPureDataFinset (w d : ℕ) (A : PureData) :
    A ∈ boundedPureDataFinset w d ↔ dataWidth A ≤ w ∧ dataDepth A ≤ d := by
  induction d generalizing A with
  | zero =>
    simp only [boundedPureDataFinset, Finset.mem_singleton, dataWidth_le_iff, dataDepth_le_iff]
    refine ⟨by rintro rfl; simp, fun ⟨_, hdep⟩ => ?_⟩
    rcases A with _ | ⟨⟨L, R⟩, _⟩
    · rfl
    · have := hdep (.mk L R) List.mem_cons_self; simp [Coda.depth] at this
  | succ d ih =>
    simp only [boundedPureDataFinset, Finset.mem_biUnion, Finset.mem_range, mem_listsOfLength,
      Finset.mem_image, Finset.mem_product, Prod.exists, dataWidth_le_iff, dataDepth_le_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨k, hk, hlen, hmem⟩
      have hbd : ∀ c ∈ A, c.width ≤ w ∧ c.depth ≤ d + 1 := fun c hc => by
        rcases hmem c hc with ⟨L, R, ⟨hL, hR⟩, rfl⟩
        rw [ih] at hL hR; simp only [Coda.width, Coda.depth]; exact ⟨max_le hL.1 hR.1, by omega⟩
      exact ⟨⟨by omega, fun c hc => (hbd c hc).1⟩, fun c hc => (hbd c hc).2⟩
    · rintro ⟨⟨hlen, hw⟩, hdep⟩
      refine ⟨A.length, by omega, rfl, fun c hc => ?_⟩
      cases c with
      | mk L R =>
        have hwc := hw (.mk L R) hc; have hdc := hdep (.mk L R) hc
        simp only [Coda.width, max_le_iff] at hwc; simp only [Coda.depth] at hdc
        exact ⟨L, R, ⟨(ih L).mpr ⟨hwc.1, by omega⟩, (ih R).mpr ⟨hwc.2, by omega⟩⟩, rfl⟩

/-- The cardinality of `boundedPureDataFinset w d` equals `pureDataCount w d`. -/
theorem card_boundedPureDataFinset (w d : ℕ) :
    (boundedPureDataFinset w d).card = pureDataCount w d := by
  induction d with
  | zero => simp [boundedPureDataFinset, pureDataCount]
  | succ d ih =>
    let C := (boundedPureDataFinset w d ×ˢ boundedPureDataFinset w d).image
      (fun p => Coda.mk p.1 p.2)
    have hdisj : Set.PairwiseDisjoint (↑(Finset.range (w + 1)) : Set ℕ) (listsOfLength C) := by
      intro i _ j _ hij; simp only [Function.onFun, Finset.disjoint_left, mem_listsOfLength]
      exact fun _ hi hj => hij (hi.1.symm.trans hj.1)
    have hinj : Function.Injective (fun p : PureData × PureData => Coda.mk p.1 p.2) := by
      rintro ⟨_, _⟩ ⟨_, _⟩ h; simp only [Coda.mk.injEq] at h; exact Prod.ext h.1 h.2
    rw [boundedPureDataFinset, Finset.card_biUnion hdisj, pureDataCount]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [card_listsOfLength, Finset.card_image_of_injective _ hinj, Finset.card_product,
      ih, ← sq, ← pow_mul]

/-- The subtype of pure data sequences with width at most `w` and depth at most `d`. -/
abbrev BoundedPureData (w d : ℕ) : Type := {A : PureData // dataWidth A ≤ w ∧ dataDepth A ≤ d}

instance instFintypeBoundedPureData (w d : ℕ) : Fintype (BoundedPureData w d) :=
  Fintype.subtype (boundedPureDataFinset w d) (mem_boundedPureDataFinset w d)

/-- The number of pure data sequences of width at most `w` and depth at most `d` equals
`pureDataCount w d`. -/
theorem card_boundedPureData (w d : ℕ) :
    Fintype.card (BoundedPureData w d) = pureDataCount w d := by
  rw [Fintype.card_of_subtype (boundedPureDataFinset w d) (mem_boundedPureDataFinset w d),
    card_boundedPureDataFinset]

end Papers.arxiv_2508_14271
end
