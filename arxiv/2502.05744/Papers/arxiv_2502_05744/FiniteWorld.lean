module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmet Faruk Saz, Siheng Xiong, Faramarz
   Fekri, "DISCD: Distributed Lossy Semantic Communication for Logical Deduction of Hypothesis",
   arXiv:2502.05744 (v1), https://arxiv.org/abs/2502.05744. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.ModelTheory.Semantics
public import Mathlib.ModelTheory.Syntax

/-!
# Finite-World First-Order Representations and Carnap State Descriptions

This module formalizes the finite-world portion of Section II.A ("Representing the State of the
World via First-Order Logic") of Saz, Xiong, and Fekri, *DISCD: Distributed Lossy Semantic
Communication for Logical Deduction of Hypothesis* (`arXiv:2502.05744v1`), under standard Lean
axioms on Mathlib's `FirstOrder.Language` model-theoretic semantics.

## Main declarations

- `worldLanguage`: The first-order language $\mathcal{L}(\mathbf{P}, \mathbf{E})$ with binary
  predicate symbols indexed by $\mathbf{P}$ and constant symbols (entities) indexed by
  $\mathbf{E}$.
- `StateDescription`, `StateDescription.toStructure`, `StateDescription.stateSentence`:
  Carnap's state descriptions $\mathbf{s}_i$ in a finite world $\mathbf{W}_F$, their canonical
  first-order structures on $\mathbf{E}$, and their explicit first-order conjunctive sentences.
- `card_stateDescription`, `StateDescription.realize_stateSentence_iff`,
  `StateDescription.not_realize_stateSentence_and_of_ne`,
  `StateDescription.existsUnique_stateDescription_realize`: Cardinality
  $n = 2^{|\mathbf{P}| \times |\mathbf{E}|^2}$ and the mutual exclusivity and partition properties
  of state descriptions.
- `finiteWorldDNF`, `modelsSentence_finiteWorldDNF_iff`: Disjunctive normal form representation of
  any first-order sentence $m$ in a finite world over state descriptions satisfying (and hence
  entailing) $m$.
- `errata_thm1_reversed_entailment_counterexample`: Concrete counterexample on $|\mathbf{P}| = 1$,
  $|\mathbf{E}| = 2$ ($n = 16$ states) showing that the literal reversed entailment condition
  $m \models \mathbf{s}_i$ yields an empty disjunction for any sentence satisfied by more than one
  state description.

## Source correspondence

- Section II.A, Definition 1 (eq. (1), lines 87–93): `StateDescription`,
  `StateDescription.stateSentence`, `card_stateDescription`,
  `StateDescription.realize_stateSentence_iff`.
- Section II.A, Theorem 1 (eq. (2), lines 97–103): `finiteWorldDNF`,
  `modelsSentence_finiteWorldDNF_iff`, `errata_thm1_reversed_entailment_counterexample`.
-/

public section

namespace Papers.arxiv_2502_05744

open FirstOrder FirstOrder.Language

universe u v w

/-! ### Section 1: First-Order World Language and Finite Conjunction/Disjunction Combinators -/

/-- The first-order language $\mathcal{L}(\mathbf{P}, \mathbf{E})$ of a world with binary
predicates indexed by `P` (of arity $2$) and entity constants indexed by `E` (functions of arity
$0$). All other function and relation arities are empty. -/
@[expose, nolint defsWithUnderscore]
def worldLanguage (P : Type u) (E : Type v) : FirstOrder.Language.{v, u} where
  Functions
    | 0 => E
    | _ + 1 => PEmpty
  Relations
    | 0 => PEmpty
    | 1 => PEmpty
    | 2 => P
    | _ + 3 => PEmpty

/-- An entity constant `a : E` viewed as a first-order term in `worldLanguage P E` with free
variables in `α`. -/
@[nolint defsWithUnderscore]
def entityTerm {P : Type u} {E : Type v} {α : Type*} (a : E) : (worldLanguage P E).Term α :=
  Constants.term (L := worldLanguage P E) a

/-- Realization of a binary predicate formula `Relations.boundedFormula₂ r t₁ t₂` in
`worldLanguage P E`. -/
@[simp]
theorem realize_worldRel₂ {P : Type u} {E : Type v} {M : Type w}
    [(worldLanguage P E).Structure M] {α : Type*} {n : ℕ} (r : P)
    (t₁ t₂ : (worldLanguage P E).Term (α ⊕ Fin n)) (v : α → M) (xs : Fin n → M) :
    (Relations.boundedFormula₂ (L := worldLanguage P E) r t₁ t₂).Realize v xs ↔
      Structure.RelMap (L := worldLanguage P E) (n := 2) r
        ![t₁.realize (Sum.elim v xs), t₂.realize (Sum.elim v xs)] :=
  BoundedFormula.realize_rel₂ (L := worldLanguage P E) (R := r)

/-- The atomic sentence $R_r(a, b)$ asserting binary predicate `r : P` on entity constants
`a b : E`. -/
@[nolint defsWithUnderscore]
def relAtomSentence {P : Type u} {E : Type v} (r : P) (a b : E) :
    (worldLanguage P E).Sentence :=
  Relations.boundedFormula₂ (L := worldLanguage P E) r (entityTerm a) (entityTerm b)

/-- Applies a Boolean sign `sign : Bool` (encoding $\delta \in \{+1, -1\}$) to a bounded formula
`φ`, returning `φ` when `sign = true` ($\delta = +1$) and `φ.not` when `sign = false`
($\delta = -1$). -/
@[nolint defsWithUnderscore]
def signedBoundedFormula {L : FirstOrder.Language} {α : Type*} {n : ℕ} (sign : Bool)
    (φ : L.BoundedFormula α n) : L.BoundedFormula α n :=
  if sign then φ else φ.not

/-- The signed atomic sentence $\delta_r R_r(a, b)$ with $\delta_r \in \{+1, -1\}$ encoded as
`sign : Bool`. -/
@[nolint defsWithUnderscore]
def signedAtomSentence {P : Type u} {E : Type v} (r : P) (a b : E) (sign : Bool) :
    (worldLanguage P E).Sentence :=
  signedBoundedFormula sign (relAtomSentence r a b)

/-- Realization of a signed bounded formula `signedBoundedFormula sign φ` in terms of `if sign`. -/
@[simp]
theorem realize_signedBoundedFormula {L : FirstOrder.Language} {M : Type*} [L.Structure M]
    {α : Type*} {n : ℕ} (sign : Bool) (φ : L.BoundedFormula α n) (v : α → M) (xs : Fin n → M) :
    (signedBoundedFormula sign φ).Realize v xs ↔
      (if sign then φ.Realize v xs else ¬ φ.Realize v xs) := by
  cases sign <;> simp [signedBoundedFormula]

/-- Realization of `signedBoundedFormula sign φ` as equality of `decide (φ.Realize v xs)` with
`sign`. -/
theorem realize_signedBoundedFormula_iff_decide {L : FirstOrder.Language} {M : Type*}
    [L.Structure M] {α : Type*} {n : ℕ} (sign : Bool) (φ : L.BoundedFormula α n)
    (v : α → M) (xs : Fin n → M) [Decidable (φ.Realize v xs)] :
    (signedBoundedFormula sign φ).Realize v xs ↔ decide (φ.Realize v xs) = sign := by
  cases sign <;> simp [signedBoundedFormula]

/-- Realization of `signedBoundedFormula sign φ` when `φ.Realize v xs` is equivalent to `b = true`
for a Boolean `b`. -/
theorem realize_signedBoundedFormula_iff_eq_bool {L : FirstOrder.Language} {M : Type*}
    [L.Structure M] {α : Type*} {n : ℕ} {sign b : Bool} {φ : L.BoundedFormula α n}
    {v : α → M} {xs : Fin n → M} (h : φ.Realize v xs ↔ b = true) :
    (signedBoundedFormula sign φ).Realize v xs ↔ b = sign := by
  cases sign <;> cases b <;> simp [signedBoundedFormula, h]

/-- Finite conjunction $\bigwedge_{x \in s} f(x)$ of bounded first-order formulas indexed by a
`Finset`. -/
@[nolint defsWithUnderscore]
noncomputable def finsetInfBoundedFormula {L : FirstOrder.Language} {α : Type*} {n : ℕ}
    {ι : Type*} (s : Finset ι) (f : ι → L.BoundedFormula α n) : L.BoundedFormula α n :=
  (s.toList.map f).foldr (· ⊓ ·) ⊤

/-- Finite disjunction $\bigvee_{x \in s} f(x)$ of bounded first-order formulas indexed by a
`Finset`. -/
@[nolint defsWithUnderscore]
noncomputable def finsetSupBoundedFormula {L : FirstOrder.Language} {α : Type*} {n : ℕ}
    {ι : Type*} (s : Finset ι) (f : ι → L.BoundedFormula α n) : L.BoundedFormula α n :=
  (s.toList.map f).foldr (· ⊔ ·) ⊥

/-- Finite conjunction $\bigwedge_{x \in s} f(x)$ of first-order sentences indexed by a
`Finset`. -/
@[nolint defsWithUnderscore]
noncomputable def finsetInfSentence {L : FirstOrder.Language} {ι : Type*}
    (s : Finset ι) (f : ι → L.Sentence) : L.Sentence :=
  finsetInfBoundedFormula s f

/-- Finite disjunction $\bigvee_{x \in s} f(x)$ of first-order sentences indexed by a
`Finset`. -/
@[nolint defsWithUnderscore]
noncomputable def finsetSupSentence {L : FirstOrder.Language} {ι : Type*}
    (s : Finset ι) (f : ι → L.Sentence) : L.Sentence :=
  finsetSupBoundedFormula s f

/-- Realization of a finite conjunction `finsetInfBoundedFormula s f` of bounded formulas. -/
@[simp]
theorem realize_finsetInfBoundedFormula {L : FirstOrder.Language} {M : Type*} [L.Structure M]
    {α : Type*} {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → L.BoundedFormula α n)
    (v : α → M) (xs : Fin n → M) :
    (finsetInfBoundedFormula s f).Realize v xs ↔ ∀ x ∈ s, (f x).Realize v xs := by
  simp [finsetInfBoundedFormula]

/-- Realization of a finite disjunction `finsetSupBoundedFormula s f` of bounded formulas. -/
@[simp]
theorem realize_finsetSupBoundedFormula {L : FirstOrder.Language} {M : Type*} [L.Structure M]
    {α : Type*} {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → L.BoundedFormula α n)
    (v : α → M) (xs : Fin n → M) :
    (finsetSupBoundedFormula s f).Realize v xs ↔ ∃ x ∈ s, (f x).Realize v xs := by
  simp [finsetSupBoundedFormula]

/-- Realization of a finite conjunction `finsetInfSentence s f` of sentences. -/
@[simp]
theorem realize_finsetInfSentence {L : FirstOrder.Language} {M : Type*} [L.Structure M]
    {ι : Type*} (s : Finset ι) (f : ι → L.Sentence) :
    M ⊨ finsetInfSentence s f ↔ ∀ x ∈ s, M ⊨ f x :=
  realize_finsetInfBoundedFormula s f (default : Empty → M) (default : Fin 0 → M)

/-- Realization of a finite disjunction `finsetSupSentence s f` of sentences. -/
@[simp]
theorem realize_finsetSupSentence {L : FirstOrder.Language} {M : Type*} [L.Structure M]
    {ι : Type*} (s : Finset ι) (f : ι → L.Sentence) :
    M ⊨ finsetSupSentence s f ↔ ∃ x ∈ s, M ⊨ f x :=
  realize_finsetSupBoundedFormula s f (default : Empty → M) (default : Fin 0 → M)

/-! ### Section 2: State Descriptions in a Finite World -/

/-- A state description $\mathbf{s}_i$ in a world with predicates `P` and entities `E` assigns a
truth value (sign $\delta_{r, a, b} \in \{+1, -1\}$ represented as `Bool`) to each binary predicate
`r : P` and ordered pair of entities `(a, b) : E × E`. -/
@[nolint defsWithUnderscore]
abbrev StateDescription (P : Type u) (E : Type v) : Type (max u v) :=
  P → E → E → Bool

/-- The number of distinct state descriptions in a finite world with predicate set `P` and entity
set `E` is $n = 2^{|\mathbf{P}| \times |\mathbf{E}|^2}$. -/
theorem card_stateDescription (P : Type u) (E : Type v) [Fintype P] [DecidableEq P]
    [Fintype E] [DecidableEq E] :
    Fintype.card (StateDescription P E) = 2 ^ (Fintype.card P * Fintype.card E ^ 2) := by
  simp only [StateDescription, Fintype.card_fun, Fintype.card_bool, ← pow_mul, sq]
  rw [Nat.mul_comm]

namespace StateDescription

/-- The canonical first-order `(worldLanguage P E).Structure E` induced by a state description
`s`, interpreting each entity constant `a : E` as itself and each binary predicate `r : P` on
`(a, b)` as `s r a b = true`. -/
@[instance_reducible, nolint defsWithUnderscore]
def toStructure {P : Type u} {E : Type v} (s : StateDescription P E) :
    (worldLanguage P E).Structure E where
  funMap {n} f _ :=
    match n, f with
    | 0, a => a
    | _ + 1, f => PEmpty.elim f
  RelMap {n} r xs :=
    match n, r with
    | 0, r => PEmpty.elim r
    | 1, r => PEmpty.elim r
    | 2, p => s p (xs 0) (xs 1) = true
    | _ + 3, r => PEmpty.elim r

/-- Satisfaction of a first-order sentence `m` in the grounded structure `s.toStructure` of a state
description `s`. -/
@[nolint defsWithUnderscore]
def ModelsSentence {P : Type u} {E : Type v} (s : StateDescription P E)
    (m : (worldLanguage P E).Sentence) : Prop :=
  @Sentence.Realize (worldLanguage P E) E s.toStructure m

/-- A state description `s` satisfies a negated sentence `m.not` if and only if it does not satisfy
`m`. -/
@[simp]
theorem modelsSentence_not {P : Type u} {E : Type v} (s : StateDescription P E)
    (m : (worldLanguage P E).Sentence) :
    s.ModelsSentence m.not ↔ ¬ s.ModelsSentence m :=
  Iff.rfl

/-- A state description `s` satisfies a conjunction `m₁ ⊓ m₂` if and only if it satisfies both `m₁`
and `m₂`. -/
@[simp]
theorem modelsSentence_inf {P : Type u} {E : Type v} (s : StateDescription P E)
    (m₁ m₂ : (worldLanguage P E).Sentence) :
    s.ModelsSentence (m₁ ⊓ m₂) ↔ s.ModelsSentence m₁ ∧ s.ModelsSentence m₂ := by
  let _ : (worldLanguage P E).Structure E := s.toStructure
  exact Sentence.realize_inf E

/-- A state description `s` satisfies a disjunction `m₁ ⊔ m₂` if and only if it satisfies `m₁` or
`m₂`. -/
@[simp]
theorem modelsSentence_sup {P : Type u} {E : Type v} (s : StateDescription P E)
    (m₁ m₂ : (worldLanguage P E).Sentence) :
    s.ModelsSentence (m₁ ⊔ m₂) ↔ s.ModelsSentence m₁ ∨ s.ModelsSentence m₂ := by
  let _ : (worldLanguage P E).Structure E := s.toStructure
  exact Sentence.realize_sup E

/-- A state description `s` satisfies the atomic sentence `relAtomSentence r a b` if and only if
`s r a b = true`. -/
@[simp]
theorem modelsSentence_relAtomSentence {P : Type u} {E : Type v} (s : StateDescription P E)
    (r : P) (a b : E) :
    s.ModelsSentence (relAtomSentence r a b) ↔ s r a b = true := by
  let _ : (worldLanguage P E).Structure E := s.toStructure
  change BoundedFormula.Realize (relAtomSentence r a b)
    (default : Empty → E) (default : Fin 0 → E) ↔ s r a b = true
  simp [relAtomSentence, entityTerm]
  rfl

/-- A state description `s` satisfies the signed atomic sentence `signedAtomSentence r a b sign` if
and only if `s r a b = sign`. -/
@[simp]
theorem modelsSentence_signedAtomSentence {P : Type u} {E : Type v} (s : StateDescription P E)
    (r : P) (a b : E) (sign : Bool) :
    s.ModelsSentence (signedAtomSentence r a b sign) ↔ s r a b = sign := by
  let _ : (worldLanguage P E).Structure E := s.toStructure
  exact realize_signedBoundedFormula_iff_eq_bool (s.modelsSentence_relAtomSentence r a b)

/-- The explicit first-order state-description sentence
$\mathbf{s} = \bigwedge_{r \in \mathbf{P}} \bigwedge_{a \in \mathbf{E}}
\bigwedge_{b \in \mathbf{E}} \delta_{s(r, a, b)} R_r(a, b)$. -/
@[nolint defsWithUnderscore]
noncomputable def stateSentence {P : Type u} {E : Type v} [Fintype P] [Fintype E]
    (s : StateDescription P E) : (worldLanguage P E).Sentence :=
  finsetInfSentence Finset.univ fun r : P ↦
    finsetInfSentence Finset.univ fun a : E ↦
      finsetInfSentence Finset.univ fun b : E ↦
        signedAtomSentence r a b (s r a b)

/-- A grounded structure `s₀.toStructure` realizes `s.stateSentence` if and only if `s = s₀`. -/
@[simp]
theorem realize_stateSentence_iff {P : Type u} {E : Type v} [Fintype P] [Fintype E]
    (s₀ s : StateDescription P E) :
    (@Sentence.Realize (worldLanguage P E) E s₀.toStructure s.stateSentence) ↔ s = s₀ := by
  let _ : (worldLanguage P E).Structure E := s₀.toStructure
  simp only [stateSentence, realize_finsetInfSentence, Finset.mem_univ, forall_true_left]
  change (∀ (r : P) (a b : E), s₀.ModelsSentence (signedAtomSentence r a b (s r a b))) ↔ s = s₀
  simp only [modelsSentence_signedAtomSentence]
  exact ⟨fun h ↦ by ext r a b; exact (h r a b).symm, by rintro rfl _ _ _; rfl⟩

/-- `s₀.ModelsSentence s.stateSentence` holds if and only if `s = s₀`. -/
@[simp]
theorem modelsSentence_stateSentence_iff {P : Type u} {E : Type v} [Fintype P] [Fintype E]
    (s₀ s : StateDescription P E) :
    s₀.ModelsSentence s.stateSentence ↔ s = s₀ :=
  realize_stateSentence_iff s₀ s

/-- Distinct state descriptions are mutually exclusive: no grounded structure `s₀.toStructure`
can simultaneously satisfy `s₁.stateSentence` and `s₂.stateSentence` when `s₁ ≠ s₂`. -/
theorem not_realize_stateSentence_and_of_ne {P : Type u} {E : Type v} [Fintype P] [Fintype E]
    {s₁ s₂ : StateDescription P E} (hne : s₁ ≠ s₂) (s₀ : StateDescription P E) :
    ¬ s₀.ModelsSentence (s₁.stateSentence ⊓ s₂.stateSentence) := by
  rw [modelsSentence_inf, modelsSentence_stateSentence_iff, modelsSentence_stateSentence_iff]
  rintro ⟨rfl, h2⟩
  exact hne h2.symm

/-- State descriptions partition the space of grounded worlds: every grounded structure
`s₀.toStructure` satisfies a unique state description's sentence. -/
theorem existsUnique_stateDescription_realize {P : Type u} {E : Type v} [Fintype P] [Fintype E]
    (s₀ : StateDescription P E) :
    ∃! s : StateDescription P E, s₀.ModelsSentence s.stateSentence :=
  ⟨s₀, (modelsSentence_stateSentence_iff s₀ s₀).mpr rfl,
    fun s hs ↦ (modelsSentence_stateSentence_iff s₀ s).mp hs⟩

/-- A state description `s` satisfies a sentence `m` if and only if `s.stateSentence` semantically
entails `m` across all grounded state structures ($\mathbf{s} \models m$). -/
theorem modelsSentence_iff_stateEntails {P : Type u} {E : Type v} [Fintype P] [Fintype E]
    (s : StateDescription P E) (m : (worldLanguage P E).Sentence) :
    s.ModelsSentence m ↔
      ∀ s₀ : StateDescription P E, s₀.ModelsSentence s.stateSentence → s₀.ModelsSentence m := by
  refine ⟨fun hm s₀ hs₀ ↦ ?_, fun h ↦ h s ((modelsSentence_stateSentence_iff s s).mpr rfl)⟩
  rw [modelsSentence_stateSentence_iff] at hs₀
  exact hs₀ ▸ hm

end StateDescription

/-! ### Section 3: Disjunctive Normal Form Representation in a Finite World -/

/-- The finite-world disjunctive normal form representation
$\bigvee_{\mathbf{s}_i \models m} \mathbf{s}_i$ of a first-order sentence `m` as the disjunction of
all state descriptions satisfying `m`. -/
@[nolint defsWithUnderscore]
noncomputable def finiteWorldDNF {P : Type u} {E : Type v} [Fintype P] [Fintype E]
    (m : (worldLanguage P E).Sentence) : (worldLanguage P E).Sentence := by
  classical
  exact finsetSupSentence
    (Finset.univ.filter fun s : StateDescription P E ↦ s.ModelsSentence m)
    StateDescription.stateSentence

/-- Every first-order sentence `m` in `worldLanguage P E` is semantically equivalent over all
grounded state descriptions to the disjunction `finiteWorldDNF m` of the state descriptions that
satisfy (and hence entail) `m`. -/
theorem modelsSentence_finiteWorldDNF_iff {P : Type u} {E : Type v} [Fintype P] [Fintype E]
    (m : (worldLanguage P E).Sentence) (s₀ : StateDescription P E) :
    s₀.ModelsSentence m ↔ s₀.ModelsSentence (finiteWorldDNF m) := by
  classical
  let _ : (worldLanguage P E).Structure E := s₀.toStructure
  change s₀.ModelsSentence m ↔ E ⊨ finiteWorldDNF m
  simp only [finiteWorldDNF, realize_finsetSupSentence, Finset.mem_filter, Finset.mem_univ,
    true_and]
  change s₀.ModelsSentence m ↔
    ∃ s : StateDescription P E, s.ModelsSentence m ∧ s₀.ModelsSentence s.stateSentence
  simp only [StateDescription.modelsSentence_stateSentence_iff, exists_eq_right]

/-- The literal reversed entailment condition $m \models \mathbf{s}$, requiring every state
description `s₀` satisfying `m` to also satisfy `s.stateSentence`. -/
@[nolint defsWithUnderscore]
def SentenceEntailsState {P : Type u} {E : Type v} [Fintype P] [Fintype E]
    (m : (worldLanguage P E).Sentence) (s : StateDescription P E) : Prop :=
  ∀ s₀ : StateDescription P E, s₀.ModelsSentence m → s₀.ModelsSentence s.stateSentence

/-- The literal disjunction $\bigvee_{m \models \mathbf{s}_i} \mathbf{s}_i$ formed using the
reversed entailment direction $m \models \mathbf{s}_i$. -/
@[nolint defsWithUnderscore]
noncomputable def literalFiniteWorldDNF {P : Type u} {E : Type v} [Fintype P] [Fintype E]
    (m : (worldLanguage P E).Sentence) : (worldLanguage P E).Sentence := by
  classical
  exact finsetSupSentence
    (Finset.univ.filter fun s : StateDescription P E ↦ SentenceEntailsState m s)
    StateDescription.stateSentence

/-- The all-true state description on a world `(P, E)`. -/
@[nolint defsWithUnderscore]
def allTrueState (P : Type u) (E : Type v) : StateDescription P E :=
  fun _ _ _ ↦ true

/-- Concrete counterexample on a non-degenerate finite world with $1$ binary predicate (`Unit`) and
$2$ entities (`Fin 2`, giving $n = 2^{1 \times 2^2} = 16$ state descriptions) showing that the
atomic sentence $m = R(0, 0)$ is satisfied by `allTrueState Unit (Fin 2)` (and $8$ state
descriptions in total), entails no single state description under the literal condition
$m \models \mathbf{s}_i$, and hence is not equivalent to `literalFiniteWorldDNF m`. -/
theorem errata_thm1_reversed_entailment_counterexample :
    let m : (worldLanguage Unit (Fin 2)).Sentence := relAtomSentence () 0 0
    Fintype.card (StateDescription Unit (Fin 2)) = 16 ∧
      (allTrueState Unit (Fin 2)).ModelsSentence m ∧
      (∀ s : StateDescription Unit (Fin 2), ¬ SentenceEntailsState m s) ∧
      ¬ (allTrueState Unit (Fin 2)).ModelsSentence (literalFiniteWorldDNF m) := by
  intro m
  have hcard : Fintype.card (StateDescription Unit (Fin 2)) = 16 := by
    rw [card_stateDescription]; decide
  have hm_true : (allTrueState Unit (Fin 2)).ModelsSentence m := by simp [m, allTrueState]
  let sAlt : StateDescription Unit (Fin 2) := fun _ a b ↦ (a == 0) && (b == 0)
  have hm_alt : sAlt.ModelsSentence m := by simp [m, sAlt]
  have hne : allTrueState Unit (Fin 2) ≠ sAlt := by
    intro h
    have h01 : allTrueState Unit (Fin 2) () 0 1 = sAlt () 0 1 := by rw [h]
    revert h01; decide
  have hno_entail : ∀ s : StateDescription Unit (Fin 2), ¬ SentenceEntailsState m s := by
    intro s hs
    have h1 : s = allTrueState Unit (Fin 2) :=
      (StateDescription.modelsSentence_stateSentence_iff _ _).mp (hs _ hm_true)
    have h2 : s = sAlt :=
      (StateDescription.modelsSentence_stateSentence_iff _ _).mp (hs _ hm_alt)
    exact hne (h1.symm.trans h2)
  have hnot_dnf : ¬ (allTrueState Unit (Fin 2)).ModelsSentence (literalFiniteWorldDNF m) := by
    classical
    let _ : (worldLanguage Unit (Fin 2)).Structure (Fin 2) :=
      (allTrueState Unit (Fin 2)).toStructure
    change ¬ ((Fin 2) ⊨ literalFiniteWorldDNF m)
    simp only [literalFiniteWorldDNF, realize_finsetSupSentence, Finset.mem_filter,
      Finset.mem_univ, true_and, not_exists, not_and]
    exact fun s hs ↦ False.elim (hno_entail s hs)
  exact ⟨hcard, hm_true, hno_entail, hnot_dnf⟩

end Papers.arxiv_2502_05744
