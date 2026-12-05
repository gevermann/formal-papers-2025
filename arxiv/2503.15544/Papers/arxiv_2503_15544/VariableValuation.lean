module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Bjorndahl, "A Logic of Uncertain
   Interpretation", arXiv:2503.15544, https://arxiv.org/abs/2503.15544. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Logics.Propositional.Defs
public import Mathlib.Data.Set.Lattice.Indexed

/-!
# Variable Valuations, Coherence, and Meaning Entailment

This module formalizes Section 2.1 and Section 2.3 of
Adam Bjorndahl, *"A Logic of Uncertain Interpretation"* (`arXiv:2503.15544`).

Primitive propositions are interpreted by *variable valuations* `p : X → Set X` mapping each
possible world `x : X` to the event `p x ⊆ X` representing the true meaning of `p` at `x`.
Classical propositional formulas are represented using the canonical `Cslib.Logic.PL.Proposition`
carrier.

## Main definitions

- `Papers.arxiv_2503_15544.truthSet`: the truth set `⟦p⟧ = {x ∈ X | x ∈ p x}` of a variable
  valuation `p : X → Set X`.
- `Papers.arxiv_2503_15544.IsCoherent`: coherence (`∀ x y, y ∈ p x → y ∈ p y`, equivalently
  `∀ x, p x ⊆ truthSet p`).
- `Papers.arxiv_2503_15544.coherify`: the coherent refinement `p̄(x) = p(x) ∩ ⟦p⟧`.
- `Papers.arxiv_2503_15544.classicalEval`: classical valuation extension to
  `Cslib.Logic.PL.Proposition`.
- `Papers.arxiv_2503_15544.eval`: pointwise extension of a variable valuation to
  `Cslib.Logic.PL.Proposition`.
- `Papers.arxiv_2503_15544.meaningEntails`: meaning entailment
  `⟦φ ⇒ ψ⟧ = {x ∈ X | φ(x) ⊆ ψ(x)}`.

## Main results

- `proposition_coherify` (Proposition 2.1, `main.tex:165-167`): `coherify p` is coherent and has
  the same truth set as `p`.
- `Papers.arxiv_2503_15544.proposition_truthSet_boolean` (Proposition 2.2, `main.tex:185-187`):
  truth sets respect negation and conjunction (`⟦¬φ⟧ = ⟦φ⟧ᶜ` and `⟦φ ∧ ψ⟧ = ⟦φ⟧ ∩ ⟦ψ⟧`).
- `Papers.arxiv_2503_15544.isCoherent_neg_iff`: coherence is preserved under conjunction and
  disjunction, whereas negation of a coherent valuation is coherent only when every interpretation
  contains the truth set.
-/

public section

namespace Papers.arxiv_2503_15544

open Cslib.Logic.PL

section Basic

variable {X : Type*}

/-- The truth set `⟦p⟧ = {x ∈ X | x ∈ p x}` of a variable valuation `p : X → Set X`
(`main.tex:156, 182`). -/
def truthSet (p : X → Set X) : Set X :=
  {x | x ∈ p x}

/-- Membership characterization of the truth set of a variable valuation. -/
@[simp]
theorem mem_truthSet_iff (p : X → Set X) (x : X) : x ∈ truthSet p ↔ x ∈ p x := by
  rfl

/-- Constant variable valuations recover classical events (`main.tex:157`). -/
@[simp]
theorem truthSet_const (U : Set X) : truthSet (Function.const X U) = U := by
  ext x
  simp [truthSet]

/-- The truth set is always contained in the union of all interpretations. -/
theorem truthSet_subset_iUnion (p : X → Set X) : truthSet p ⊆ ⋃ x, p x :=
  fun x hx ↦ Set.mem_iUnion.mpr ⟨x, hx⟩

/-- A variable valuation `p : X → Set X` is *coherent* if whenever `y ∈ p x`, we also have
`y ∈ p y` (`main.tex:159`). -/
def IsCoherent (p : X → Set X) : Prop :=
  ∀ x y, y ∈ p x → y ∈ p y

/-- Equivalent characterization of coherence: every interpretation is contained in the truth set
(`main.tex:159`). -/
theorem isCoherent_iff_subset_truthSet (p : X → Set X) :
    IsCoherent p ↔ ∀ x, p x ⊆ truthSet p := by
  rfl

/-- If `p` is coherent, then every interpretation `p x` is a subset of `truthSet p`. -/
theorem IsCoherent.subset_truthSet {p : X → Set X} (hp : IsCoherent p) (x : X) :
    p x ⊆ truthSet p :=
  hp x

/-- Every constant variable valuation is coherent (`main.tex:159`). -/
@[simp]
theorem isCoherent_const (U : Set X) : IsCoherent (Function.const X U) :=
  fun _ _ hy ↦ hy

/-- The singleton valuation `x ↦ {x}` is always coherent. -/
theorem isCoherent_singleton : IsCoherent (fun x : X ↦ ({x} : Set X)) := by
  intro x y hy
  rw [Set.mem_singleton_iff] at hy ⊢

/-- On any state space with at least two states, not every coherent variable valuation is constant
(`main.tex:159`). -/
theorem exists_isCoherent_not_const [Nontrivial X] :
    ∃ p : X → Set X, IsCoherent p ∧ ∀ U : Set X, p ≠ Function.const X U := by
  refine ⟨fun x ↦ {x}, isCoherent_singleton, fun U hU ↦ ?_⟩
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  have hx : ({x} : Set X) = U := congrFun hU x
  have hy : ({y} : Set X) = U := congrFun hU y
  exact hxy (Set.singleton_eq_singleton_iff.mp (hx.trans hy.symm))

/-- For a coherent variable valuation `p`, the truth set equals the union of all interpretations
`⋃ x, p x` (`main.tex:160`). -/
theorem truthSet_eq_iUnion_of_isCoherent {p : X → Set X} (hp : IsCoherent p) :
    truthSet p = ⋃ x, p x :=
  Set.Subset.antisymm (truthSet_subset_iUnion p) (Set.iUnion_subset fun x ↦ hp.subset_truthSet x)

/-- The coherent refinement `p̄(x) = p(x) ∩ ⟦p⟧` of a variable valuation `p` (`main.tex:166`). -/
def coherify (p : X → Set X) (x : X) : Set X :=
  p x ∩ truthSet p

/-- Membership in the coherent refinement `coherify p x`. -/
theorem mem_coherify_iff (p : X → Set X) (x y : X) :
    y ∈ coherify p x ↔ y ∈ p x ∧ y ∈ p y := by
  rfl

/-- The coherent refinement strengthens every interpretation pointwise. -/
theorem coherify_subset (p : X → Set X) (x : X) : coherify p x ⊆ p x :=
  Set.inter_subset_left

/-- The coherent refinement preserves the truth set (`main.tex:166`). -/
@[simp]
theorem truthSet_coherify (p : X → Set X) : truthSet (coherify p) = truthSet p := by
  ext x
  simp [truthSet, coherify]

/-- The coherent refinement is always coherent (`main.tex:166`). -/
@[simp]
theorem isCoherent_coherify (p : X → Set X) : IsCoherent (coherify p) := by
  intro x y hy
  rw [← mem_truthSet_iff, truthSet_coherify]
  exact hy.2

/-- **Proposition 2.1** (`main.tex:165-167`): for any `p : X → Set X`, the
refinement `coherify p` is coherent and has the same truth set as `p`. -/
theorem proposition_coherify (p : X → Set X) :
    IsCoherent (coherify p) ∧ truthSet p = truthSet (coherify p) :=
  ⟨isCoherent_coherify p, (truthSet_coherify p).symm⟩

/-- `coherify p = p` if and only if `p` is already coherent. -/
theorem coherify_eq_self_iff (p : X → Set X) : coherify p = p ↔ IsCoherent p := by
  constructor
  · intro h
    rw [← h]
    exact isCoherent_coherify p
  · intro hp
    ext x y
    exact ⟨fun hy ↦ hy.1, fun hy ↦ ⟨hy, hp x y hy⟩⟩

/-- Coherification is idempotent. -/
@[simp]
theorem coherify_idempotent (p : X → Set X) : coherify (coherify p) = coherify p :=
  (coherify_eq_self_iff (coherify p)).mpr (isCoherent_coherify p)

/-- For any incoherent valuation `p`, `coherify p` is strictly stronger at some world
(`main.tex:163`). -/
theorem coherify_strict_of_not_isCoherent {p : X → Set X} (hp : ¬ IsCoherent p) :
    ∃ x, coherify p x ⊂ p x := by
  unfold IsCoherent at hp
  push Not at hp
  obtain ⟨x, y, hyx, hyy⟩ := hp
  refine ⟨x, Set.ssubset_iff_subset_ne.mpr ⟨coherify_subset p x, fun heq ↦ ?_⟩⟩
  have hmem : y ∈ coherify p x := heq ▸ hyx
  exact hyy hmem.2

/-- Coherence is preserved under pointwise intersection (conjunction). -/
theorem isCoherent_inter {p q : X → Set X} (hp : IsCoherent p) (hq : IsCoherent q) :
    IsCoherent (fun x ↦ p x ∩ q x) :=
  fun x y ⟨hyp, hyq⟩ ↦ ⟨hp x y hyp, hq x y hyq⟩

/-- Coherence is preserved under pointwise union (disjunction). -/
theorem isCoherent_union {p q : X → Set X} (hp : IsCoherent p) (hq : IsCoherent q) :
    IsCoherent (fun x ↦ p x ∪ q x) :=
  fun x y hy ↦ hy.imp (hp x y) (hq x y)

/-- Pointwise complementation is coherent if and only if every interpretation contains the entire
truth set `truthSet p`. In particular, negation does not preserve coherence in general. -/
theorem isCoherent_compl_iff (p : X → Set X) :
    IsCoherent (fun x ↦ (p x)ᶜ) ↔ ∀ x, truthSet p ⊆ p x := by
  constructor
  · intro h x y hy
    by_contra hyx
    exact h x y hyx hy
  · intro h x y hyx hyy
    exact hyx (h x hyy)

end Basic

section SyntaxSemantics

variable {Atom X : Type*}

/-- Classical event semantics of `Cslib.Logic.PL.Proposition` induced by a valuation
`v : Atom → Set X` (`main.tex:139-144`). -/
def classicalEval (v : Atom → Set X) : Proposition Atom → Set X
  | .atom p => v p
  | .falsum => ∅
  | .and φ ψ => classicalEval v φ ∩ classicalEval v ψ
  | .or φ ψ => classicalEval v φ ∪ classicalEval v ψ
  | .imp φ ψ => (classicalEval v φ)ᶜ ∪ classicalEval v ψ

/-- Classical evaluation of an atomic proposition. -/
@[simp]
theorem classicalEval_atom (v : Atom → Set X) (p : Atom) :
    classicalEval v (.atom p) = v p := by
  rfl

/-- Classical evaluation of falsum. -/
@[simp]
theorem classicalEval_falsum (v : Atom → Set X) :
    classicalEval v .falsum = ∅ := by
  rfl

/-- Classical evaluation of conjunction. -/
@[simp]
theorem classicalEval_and (v : Atom → Set X) (φ ψ : Proposition Atom) :
    classicalEval v (.and φ ψ) = classicalEval v φ ∩ classicalEval v ψ := by
  rfl

/-- Classical evaluation of disjunction. -/
@[simp]
theorem classicalEval_or (v : Atom → Set X) (φ ψ : Proposition Atom) :
    classicalEval v (.or φ ψ) = classicalEval v φ ∪ classicalEval v ψ := by
  rfl

/-- Classical evaluation of material implication. -/
@[simp]
theorem classicalEval_imp (v : Atom → Set X) (φ ψ : Proposition Atom) :
    classicalEval v (.imp φ ψ) = (classicalEval v φ)ᶜ ∪ classicalEval v ψ := by
  rfl

/-- Classical evaluation of negation `φ.neg = φ.imp ⊥`. -/
theorem classicalEval_neg (v : Atom → Set X) (φ : Proposition Atom) :
    classicalEval v φ.neg = (classicalEval v φ)ᶜ := by
  change (classicalEval v φ)ᶜ ∪ ∅ = (classicalEval v φ)ᶜ
  exact Set.union_empty _

/-- Classical evaluation of truth `verum = ⊥.imp ⊥`. -/
theorem classicalEval_verum (v : Atom → Set X) :
    classicalEval v (Proposition.verum : Proposition Atom) = Set.univ := by
  change (∅ : Set X)ᶜ ∪ ∅ = Set.univ
  simp only [Set.compl_empty, Set.union_empty]

/-- Pointwise extension of a variable valuation `V : Atom → X → Set X` to all propositional
formulas in `Cslib.Logic.PL.Proposition Atom` (`main.tex:176-180, 226`). -/
def eval (V : Atom → X → Set X) : Proposition Atom → X → Set X
  | .atom p => V p
  | .falsum => fun _ ↦ ∅
  | .and φ ψ => fun x ↦ eval V φ x ∩ eval V ψ x
  | .or φ ψ => fun x ↦ eval V φ x ∪ eval V ψ x
  | .imp φ ψ => fun x ↦ (eval V φ x)ᶜ ∪ eval V ψ x

/-- Variable-valuation interpretation of an atomic proposition. -/
@[simp]
theorem eval_atom (V : Atom → X → Set X) (p : Atom) (x : X) :
    eval V (.atom p) x = V p x := by
  rfl

/-- Variable-valuation interpretation of falsum. -/
@[simp]
theorem eval_falsum (V : Atom → X → Set X) (x : X) :
    eval V .falsum x = ∅ := by
  rfl

/-- Variable-valuation interpretation of conjunction (`main.tex:179`). -/
@[simp]
theorem eval_and (V : Atom → X → Set X) (φ ψ : Proposition Atom) (x : X) :
    eval V (.and φ ψ) x = eval V φ x ∩ eval V ψ x := by
  rfl

/-- Variable-valuation interpretation of disjunction. -/
@[simp]
theorem eval_or (V : Atom → X → Set X) (φ ψ : Proposition Atom) (x : X) :
    eval V (.or φ ψ) x = eval V φ x ∪ eval V ψ x := by
  rfl

/-- Variable-valuation interpretation of material implication (`main.tex:226`). -/
@[simp]
theorem eval_imp (V : Atom → X → Set X) (φ ψ : Proposition Atom) (x : X) :
    eval V (.imp φ ψ) x = (eval V φ x)ᶜ ∪ eval V ψ x := by
  rfl

/-- Variable-valuation interpretation of negation (`main.tex:178`). -/
theorem eval_neg (V : Atom → X → Set X) (φ : Proposition Atom) (x : X) :
    eval V φ.neg x = (eval V φ x)ᶜ := by
  change (eval V φ x)ᶜ ∪ ∅ = (eval V φ x)ᶜ
  exact Set.union_empty _

/-- Variable-valuation interpretation of truth. -/
theorem eval_verum (V : Atom → X → Set X) (x : X) :
    eval V (Proposition.verum : Proposition Atom) x = Set.univ := by
  change (∅ : Set X)ᶜ ∪ ∅ = Set.univ
  simp only [Set.compl_empty, Set.union_empty]

/-- Evaluating constant atomic variable valuations recovers classical propositional semantics
pointwise (`main.tex:153`). -/
theorem eval_const (v : Atom → Set X) (φ : Proposition Atom) :
    eval (fun p ↦ Function.const X (v p)) φ = Function.const X (classicalEval v φ) := by
  induction φ with
  | atom p => rfl
  | falsum => rfl
  | and φ ψ ihφ ihψ =>
    ext x y
    simp [ihφ, ihψ]
  | or φ ψ ihφ ihψ =>
    ext x y
    simp [ihφ, ihψ]
  | imp φ ψ ihφ ihψ =>
    ext x y
    simp [ihφ, ihψ]

/-- Truth set of falsum. -/
@[simp]
theorem truthSet_eval_falsum (V : Atom → X → Set X) :
    truthSet (eval V .falsum) = ∅ := by
  ext x
  simp [truthSet]

/-- Truth set of truth. -/
theorem truthSet_eval_verum (V : Atom → X → Set X) :
    truthSet (eval V (Proposition.verum : Proposition Atom)) = Set.univ := by
  ext x
  rw [mem_truthSet_iff, eval_verum]

/-- Truth set of negation (`main.tex:186`). -/
theorem truthSet_eval_neg (V : Atom → X → Set X) (φ : Proposition Atom) :
    truthSet (eval V φ.neg) = (truthSet (eval V φ))ᶜ := by
  ext x
  rw [mem_truthSet_iff, eval_neg, Set.mem_compl_iff, Set.mem_compl_iff, mem_truthSet_iff]

/-- Truth set of conjunction (`main.tex:186`). -/
@[simp]
theorem truthSet_eval_and (V : Atom → X → Set X) (φ ψ : Proposition Atom) :
    truthSet (eval V (.and φ ψ)) = truthSet (eval V φ) ∩ truthSet (eval V ψ) := by
  ext x
  simp [truthSet]

/-- Truth set of disjunction. -/
@[simp]
theorem truthSet_eval_or (V : Atom → X → Set X) (φ ψ : Proposition Atom) :
    truthSet (eval V (.or φ ψ)) = truthSet (eval V φ) ∪ truthSet (eval V ψ) := by
  ext x
  simp [truthSet]

/-- Truth set of the material conditional (`main.tex:228`). -/
@[simp]
theorem truthSet_eval_imp (V : Atom → X → Set X) (φ ψ : Proposition Atom) :
    truthSet (eval V (.imp φ ψ)) = (truthSet (eval V φ))ᶜ ∪ truthSet (eval V ψ) := by
  ext x
  simp [truthSet]

/-- **Proposition 2.2** (`main.tex:185-187`): for all `φ, ψ ∈ ℒ`,
`⟦¬φ⟧ = X \ ⟦φ⟧` and `⟦φ ∧ ψ⟧ = ⟦φ⟧ ∩ ⟦ψ⟧`. -/
theorem proposition_truthSet_boolean (V : Atom → X → Set X) (φ ψ : Proposition Atom) :
    truthSet (eval V φ.neg) = (truthSet (eval V φ))ᶜ ∧
      truthSet (eval V (.and φ ψ)) = truthSet (eval V φ) ∩ truthSet (eval V ψ) :=
  ⟨truthSet_eval_neg V φ, truthSet_eval_and V φ ψ⟩

end SyntaxSemantics

section MeaningEntailment

variable {X : Type*}

/-- The truth set `⟦p ⇒ q⟧ = {x ∈ X | p x ⊆ q x}` of meaning entailment between two variable
valuations (`main.tex:230`). -/
def meaningEntails (p q : X → Set X) : Set X :=
  {x | p x ⊆ q x}

/-- Membership in `meaningEntails p q`. -/
@[simp]
theorem mem_meaningEntails_iff (p q : X → Set X) (x : X) :
    x ∈ meaningEntails p q ↔ p x ⊆ q x := by
  rfl

/-- Meaning entailment into a constant event `A`. -/
theorem meaningEntails_const_right (p : X → Set X) (A : Set X) :
    meaningEntails p (Function.const X A) = {x | p x ⊆ A} := by
  rfl

/-- Meaning entailment between two constant events when `E ⊆ A` (`main.tex:334-338`). -/
theorem meaningEntails_const_const_of_subset {E A : Set X} (h : E ⊆ A) :
    meaningEntails (Function.const X E) (Function.const X A) = Set.univ := by
  ext x
  simp [meaningEntails, h]

/-- Meaning entailment between two constant events when `¬ E ⊆ A` (`main.tex:334-338`). -/
theorem meaningEntails_const_const_of_not_subset {E A : Set X} (h : ¬ E ⊆ A) :
    meaningEntails (Function.const X E) (Function.const X A) = ∅ := by
  ext x
  simp [meaningEntails, h]

/-- Meaning entailment is always at least as strong as material implication. -/
theorem meaningEntails_subset_materialImp (p q : X → Set X) :
    meaningEntails p q ⊆ (truthSet p)ᶜ ∪ truthSet q := by
  intro x hx
  by_cases hpx : x ∈ p x
  · exact Or.inr (hx hpx)
  · exact Or.inl hpx

/-- Modus ponens for meaning entailment: whenever `p` is true and `p ⇒ q` holds at `x`, `q` is
true at `x`. -/
theorem inter_truthSet_meaningEntails_subset (p q : X → Set X) :
    truthSet p ∩ meaningEntails p q ⊆ truthSet q :=
  fun _ ⟨hpx, hpq⟩ ↦ hpq hpx

/-- Monotonicity of meaning entailment in the consequent. -/
@[gcongr]
theorem meaningEntails_mono_right (p : X → Set X) {q₁ q₂ : X → Set X}
    (h : ∀ x, q₁ x ⊆ q₂ x) : meaningEntails p q₁ ⊆ meaningEntails p q₂ :=
  fun x hx ↦ hx.trans (h x)

/-- Antitonicity of meaning entailment in the antecedent. -/
theorem meaningEntails_anti_left {p₁ p₂ : X → Set X} (q : X → Set X)
    (h : ∀ x, p₂ x ⊆ p₁ x) : meaningEntails p₁ q ⊆ meaningEntails p₂ q :=
  fun x hx ↦ (h x).trans hx

/-- Meaning entailment into `Set.univ` always holds everywhere. -/
@[simp]
theorem meaningEntails_const_univ (p : X → Set X) :
    meaningEntails p (Function.const X Set.univ) = Set.univ := by
  ext x
  simp [meaningEntails]

/-- A valuation cannot both hold at `x` and entail the empty event at `x`. -/
theorem disjoint_truthSet_meaningEntails_empty (p : X → Set X) :
    Disjoint (truthSet p) (meaningEntails p (Function.const X ∅)) := by
  rw [Set.disjoint_left]
  intro x hx hsub
  exact hsub hx

end MeaningEntailment

end Papers.arxiv_2503_15544
