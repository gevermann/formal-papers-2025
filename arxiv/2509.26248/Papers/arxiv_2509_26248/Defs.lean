module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katzper Michno, "On Boolean PCSPs with
   Polynomial Threshold Polymorphisms", arXiv:2509.26248, https://arxiv.org/abs/2509.26248.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.CSP.Boolean
public import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
public import CslibFrontier.Computability.PCP.Approximation.LabelCover
public import CslibFrontier.Foundations.BooleanAnalysis.PolynomialThreshold
public import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Boolean PCSPs with Polynomial Threshold Polymorphisms

This module defines the algebraic, combinatorial, and complexity-theoretic objects of
Katzper Michno, *"On Boolean PCSPs with Polynomial Threshold Polymorphisms"* (`arXiv:2509.26248`):

- Relational structures, homomorphisms, Promise Constraint Satisfaction Problems (`PCSP`),
  polymorphisms, minors, minions, and choice conditions (single, multiple, layered, and
  random 2-to-1) (§1, `s.introduction.tex`).
- Minor conditions, triviality, and the Promise Minor Condition problem (`PMC`) (§2,
  `s.random_condition.tex`).
- Rich 2-to-1 Label Cover, `GapRichTwoToOne`, and the `RichTwoToOneConjecture` (§1–§2).
- Multilinear polynomials over `{0, 1}ⁿ`, Polynomial Threshold Functions (`PTF`), Positive
  Polynomial Threshold Functions (`PTF⁺`), coordinate weights, the `k`-regularity condition,
  heavy sets, and Shapley values (§1, §3, `s.positive_polynomials.tex`).
-/

public section

namespace Papers.arxiv_2509_26248

open Finset Function
open Cslib.Logic.PL Cslib.Complexity Cslib.BitString Cslib.PCP Cslib.PCP.Encoded
open Turing.MultiTapeTM
open scoped BigOperators

/-! ### Relational structures, homomorphisms, and PCSP templates (§1) -/

/-- A relational structure over signature `(Rel, arity)` and universe `A`. -/
@[ext]
structure RelStructure (Rel : Type*) (arity : Rel → ℕ) (A : Type*) where
  /-- Interpretation of each relational symbol `r` as a set of `arity r`-tuples over `A`. -/
  rel : ∀ r : Rel, Set (Fin (arity r) → A)

/-- A homomorphism between similar relational structures `A` and `B`. -/
@[ext]
structure RelHom {Rel : Type*} {arity : Rel → ℕ} {A B : Type*}
    (SA : RelStructure Rel arity A) (SB : RelStructure Rel arity B) where
  /-- The underlying map on universes. -/
  toFun : A → B
  /-- Preservation of every relation in the signature. -/
  map_rel' : ∀ (r : Rel) (t : Fin (arity r) → A), t ∈ SA.rel r → (toFun ∘ t) ∈ SB.rel r

/-- A `PCSP` template consists of two similar structures `(SA, SB)` with a homomorphism
`SA → SB`. -/
structure PCSPTemplate (Rel : Type*) (arity : Rel → ℕ) (A B : Type*) where
  /-- The strict (left) template structure. -/
  left : RelStructure Rel arity A
  /-- The relaxed (right) template structure. -/
  right : RelStructure Rel arity B
  /-- Existence of a homomorphism from `left` to `right`. -/
  hom : Nonempty (RelHom left right)

/-- Composition of relational structure homomorphisms. -/
def RelHom.comp {Rel : Type*} {arity : Rel → ℕ} {A B C : Type*}
    {SA : RelStructure Rel arity A} {SB : RelStructure Rel arity B}
    {SC : RelStructure Rel arity C} (g : RelHom SB SC) (f : RelHom SA SB) :
    RelHom SA SC where
  toFun := g.toFun ∘ f.toFun
  map_rel' r t ht := g.map_rel' r (f.toFun ∘ t) (f.map_rel' r t ht)

/-- Satisfaction of a CSP instance `F : CSP Rel ℕ` in a relational structure `SA`
(homomorphism from the instance structure to `SA`). -/
def CSPHasHom {Rel : Type*} {arity : Rel → ℕ} {A : Type*}
    (SA : RelStructure Rel arity A) (F : CSP Rel ℕ) : Prop :=
  ∃ φ : ℕ → A, ∀ c ∈ F, ∀ h : c.scope.length = arity c.rel,
    (fun i : Fin (arity c.rel) ↦ φ (c.scope[i.1]'(h.symm ▸ i.2))) ∈ SA.rel c.rel

/-- Homomorphism existence transfers along template homomorphisms. -/
theorem CSPHasHom.comp {Rel : Type*} {arity : Rel → ℕ} {A B : Type*}
    {SA : RelStructure Rel arity A} {SB : RelStructure Rel arity B}
    (h : RelHom SA SB) {F : CSP Rel ℕ} (hF : CSPHasHom SA F) : CSPHasHom SB F := by
  obtain ⟨φ, hφ⟩ := hF
  exact ⟨h.toFun ∘ φ, fun c hc hlen ↦ h.map_rel' c.rel _ (hφ c hc hlen)⟩

/-- Decision version of the Promise Constraint Satisfaction Problem `PCSP(A, B)` as a
`PromiseProblem` over `CSP Rel ℕ`. Malformed inputs (wrong arity) are placed in `no`, so
that `PCSP(A, A)` coincides with the decision problem `CSP(A)`. -/
def PCSP {Rel : Type*} {arity : Rel → ℕ} {A B : Type*}
    (T : PCSPTemplate Rel arity A B) : PromiseProblem (CSP Rel ℕ) where
  yes := {F | F.WellFormed arity ∧ CSPHasHom T.left F}
  no := {F | ¬ F.WellFormed arity ∨ ¬ CSPHasHom T.right F}
  disjoint := Set.disjoint_left.2 fun F ⟨hwf, hA⟩ hno ↦ by
    obtain ⟨h⟩ := T.hom
    rcases hno with hwf' | hB
    · exact hwf' hwf
    · exact hB (hA.comp h)

/-- A Boolean relational structure induced by an executable relation semantics `sem`. -/
def RelStructure.ofBoolSem {Rel : Type*} (arity : Rel → ℕ)
    (sem : Rel → List Bool → Bool) : RelStructure Rel arity Bool where
  rel r := CSP.booleanRelation arity sem r

/-- For a Boolean structure defined by `sem`, `CSPHasHom` agrees with `CSP.Satisfiable` on
well-formed instances. -/
theorem cspHasHom_ofBoolSem_iff {Rel : Type*} {arity : Rel → ℕ}
    {sem : Rel → List Bool → Bool} {F : CSP Rel ℕ} (hwf : F.WellFormed arity) :
    CSPHasHom (RelStructure.ofBoolSem arity sem) F ↔ F.Satisfiable sem := by
  constructor
  · rintro ⟨φ, hφ⟩
    refine ⟨φ, ?_⟩
    rw [CSP.eval, List.all_eq_true]
    intro c hc
    have hlen : c.scope.length = arity c.rel := hwf c hc
    have hmem := hφ c hc hlen
    simp only [RelStructure.ofBoolSem, CSP.booleanRelation, Set.mem_ofPred_eq] at hmem
    have hlist : c.scope.map φ = List.ofFn (fun i : Fin (arity c.rel) ↦
        φ (c.scope[i.1]'(hlen.symm ▸ i.2))) := by
      apply List.ext_getElem
      · simp [hlen]
      · intro i hi₁ hi₂
        simp
    simpa only [Constraint.eval, hlist] using hmem
  · rintro ⟨φ, hφ⟩
    rw [CSP.eval, List.all_eq_true] at hφ
    refine ⟨φ, fun c hc hlen ↦ ?_⟩
    simp only [RelStructure.ofBoolSem, CSP.booleanRelation, Set.mem_ofPred_eq]
    have hlist : List.ofFn (fun i : Fin (arity c.rel) ↦
        φ (c.scope[i.1]'(hlen.symm ▸ i.2))) = c.scope.map φ := by
      apply List.ext_getElem
      · simp [hlen]
      · intro i hi₁ hi₂
        simp
    simpa only [Constraint.eval, hlist] using hφ c hc

/-! ### Examples 1.1 and 1.2 (§1.1) -/

/-- Relation symbols for Example 1.1 (`3-SAT`): ternary clause and binary inequality. -/
inductive ThreeSATRel : Type
  | clause
  | neq
  deriving DecidableEq

instance instFintypeThreeSATRel : Fintype ThreeSATRel where
  elems := {.clause, .neq}
  complete x := by cases x <;> simp

/-- Arities of the two relation symbols in Example 1.1 (`3-SAT`). -/
@[expose] def threeSATArity : ThreeSATRel → ℕ
  | .clause => 3
  | .neq => 2

/-- Relational structure `A = ({0, 1}; {0, 1}³ \ {(0,0,0)}, ≠)` for Example 1.1 (`3-SAT`). -/
def threeSATStructure : RelStructure ThreeSATRel threeSATArity Bool where
  rel
    | .clause => {t : Fin 3 → Bool | t 0 = true ∨ t 1 = true ∨ t 2 = true}
    | .neq => {t : Fin 2 → Bool | t 0 ≠ t 1}

/-- The complete graph `K_k` as a relational structure with a single binary inequality relation. -/
def completeGraphStructure (k : ℕ) : RelStructure Unit (fun _ ↦ 2) (Fin k) where
  rel _ := {t | t 0 ≠ t 1}

/-- Approximate graph coloring `PCSP(K_s, K_t)` for `s ≤ t` (§1). -/
def approxColoringTemplate {s t : ℕ} (hst : s ≤ t) :
    PCSPTemplate Unit (fun _ ↦ 2) (Fin s) (Fin t) where
  left := completeGraphStructure s
  right := completeGraphStructure t
  hom := ⟨⟨Fin.castLE hst, fun _ _ hx h ↦ hx (Fin.castLE_injective hst h)⟩⟩

/-! ### Polymorphisms, minors, minions, and choice conditions (§1) -/

/-- An `n`-ary function `f : (Fin n → A) → B` is a polymorphism of `(SA, SB)` if applying `f`
row-wise to any `n` tuples in `SA.rel r` yields a tuple in `SB.rel r`. -/
def IsRelPolymorphism {Rel : Type*} {arity : Rel → ℕ} {A B : Type*}
    (SA : RelStructure Rel arity A) (SB : RelStructure Rel arity B)
    {n : ℕ} (f : (Fin n → A) → B) : Prop :=
  ∀ (r : Rel) (M : Fin n → Fin (arity r) → A),
    (∀ j, M j ∈ SA.rel r) → (fun i ↦ f (fun j ↦ M j i)) ∈ SB.rel r

/-- The minor `f^π : (Fin m → A) → B` of `f : (Fin n → A) → B` along `π : Fin n → Fin m`. -/
@[expose] def minor {A B : Type*} {n m : ℕ} (f : (Fin n → A) → B) (π : Fin n → Fin m) :
    (Fin m → A) → B :=
  fun x ↦ f (x ∘ π)

/-- Composition law for minors: `(f^π)^σ = f^(σ ∘ π)`. -/
theorem minor_minor {A B : Type*} {n m k : ℕ} (f : (Fin n → A) → B)
    (π : Fin n → Fin m) (σ : Fin m → Fin k) :
    minor (minor f π) σ = minor f (σ ∘ π) := rfl

/-- The minor along the identity map is the original function. -/
@[simp] theorem minor_id {A B : Type*} {n : ℕ} (f : (Fin n → A) → B) :
    minor f id = f := rfl

/-- Taking a minor preserves polymorphisms. -/
theorem IsRelPolymorphism.minor {Rel : Type*} {arity : Rel → ℕ} {A B : Type*}
    {SA : RelStructure Rel arity A} {SB : RelStructure Rel arity B}
    {n m : ℕ} {f : (Fin n → A) → B} (hf : IsRelPolymorphism SA SB f) (π : Fin n → Fin m) :
    IsRelPolymorphism SA SB (Papers.arxiv_2509_26248.minor f π) :=
  fun r M hM ↦ hf r (fun j ↦ M (π j)) (fun j ↦ hM (π j))

/-- A (positive-arity) minion of functions `Aⁿ → B` closed under taking minors (§1.1). -/
@[ext]
structure Minion (A B : Type*) where
  /-- The set of `n`-ary operations in the minion. -/
  ops : (n : ℕ) → Set ((Fin n → A) → B)
  /-- Positive-arity convention: the set of nullary operations is empty. -/
  nullary : ops 0 = ∅
  /-- Closure under taking minors along maps between positive finite coordinate sets. -/
  minor_closed : ∀ {n m : ℕ} {f : (Fin n → A) → B},
    0 < n → 0 < m → ∀ (π : Fin n → Fin m), f ∈ ops n → minor f π ∈ ops m

/-- Inclusion of minions: every operation of `M₁` belongs to `M₂`. -/
def Minion.Subset {A B : Type*} (M₁ M₂ : Minion A B) : Prop :=
  ∀ n, M₁.ops n ⊆ M₂.ops n

/-- The polymorphism minion `Pol(SA, SB)` of a PCSP template `(SA, SB)`. -/
def Pol {Rel : Type*} {arity : Rel → ℕ} {A B : Type*}
    (SA : RelStructure Rel arity A) (SB : RelStructure Rel arity B) : Minion A B where
  ops n := {f | 0 < n ∧ IsRelPolymorphism SA SB f}
  nullary := by ext f; simp
  minor_closed _ hm π hf := ⟨hm, hf.2.minor π⟩

/-- Every template homomorphism induces unary and arbitrary-arity projection polymorphisms. -/
theorem RelHom.minor_mem_Pol {Rel : Type*} {arity : Rel → ℕ} {A B : Type*}
    {SA : RelStructure Rel arity A} {SB : RelStructure Rel arity B}
    (h : RelHom SA SB) {n : ℕ} (hn : 0 < n) (i : Fin n) :
    (fun x : Fin n → A ↦ h.toFun (x i)) ∈ (Pol SA SB).ops n :=
  ⟨hn, fun r M hM ↦ h.map_rel' r (M i) (hM i)⟩

/-- The minion of all coordinate projections on a universe `A` (in particular `P₂` for `Bool`). -/
def projMinion (A : Type*) : Minion A A where
  ops n := {f | ∃ i : Fin n, f = fun x ↦ x i}
  nullary := by ext f; simp
  minor_closed _ _ π := by
    rintro ⟨i, rfl⟩
    exact ⟨π i, rfl⟩

/-- A choice function `C` for a minion `M` assigns to every operation `f ∈ M.ops n` a finite
subset of coordinates `C n f ⊆ Fin n`. -/
abbrev ChoiceFn {A B : Type*} (M : Minion A B) : Type _ :=
  ∀ (n : ℕ) (f : (Fin n → A) → B), f ∈ M.ops n → Finset (Fin n)

/-- Single choice condition (Condition 1.5, `s.introduction.tex:99-105`). -/
def SingleChoiceCondition {A B : Type*} (M : Minion A B) : Prop :=
  ∃ C : ChoiceFn M,
    (∀ n f (hf : f ∈ M.ops n), (C n f hf).card = 1) ∧
    (∀ n m (hn : 0 < n) (hm : 0 < m) f (hf : f ∈ M.ops n) (π : Fin n → Fin m),
      (C n f hf).image π = C m (minor f π) (M.minor_closed hn hm π hf))

/-- Multiple choice condition (Condition 1.7, `s.introduction.tex:127-133`). -/
def MultipleChoiceCondition {A B : Type*} (M : Minion A B) : Prop :=
  ∃ (K : ℕ) (C : ChoiceFn M),
    (∀ n f (hf : f ∈ M.ops n), (C n f hf).card ≤ K) ∧
    (∀ n m (hn : 0 < n) (hm : 0 < m) f (hf : f ∈ M.ops n) (π : Fin n → Fin m),
      ((C n f hf).image π ∩ C m (minor f π) (M.minor_closed hn hm π hf)).Nonempty)

/-- Composition of `d` consecutive minor maps starting at layer `i` along a chain with
arities `ar : ℕ → ℕ`. -/
def chainMap (ar : ℕ → ℕ) (maps : ∀ k : ℕ, Fin (ar k) → Fin (ar (k + 1))) :
    ∀ (i d : ℕ), Fin (ar i) → Fin (ar (i + d))
  | _, 0, x => x
  | i, d + 1, x => maps (i + d) (chainMap ar maps i d x)

/-- `chainMap` at `d = 0` is the identity. -/
@[simp] theorem chainMap_zero (ar : ℕ → ℕ) (maps : ∀ k : ℕ, Fin (ar k) → Fin (ar (k + 1)))
    (i : ℕ) (x : Fin (ar i)) :
    chainMap ar maps i 0 x = x := by
  rw [chainMap]

/-- `chainMap` composes additively across step counts `d₁` and `d₂`. -/
theorem chainMap_add (ar : ℕ → ℕ) (maps : ∀ k : ℕ, Fin (ar k) → Fin (ar (k + 1)))
    (i d₁ d₂ : ℕ) (x : Fin (ar i)) :
    chainMap ar maps (i + d₁) d₂ (chainMap ar maps i d₁ x) =
      cast (congrArg (fun t ↦ Fin (ar t)) (Nat.add_assoc i d₁ d₂).symm)
        (chainMap ar maps i (d₁ + d₂) x) := by
  induction d₂ with
  | zero => rfl
  | succ d₂ ih =>
    change maps (i + d₁ + d₂) (chainMap ar maps (i + d₁) d₂ (chainMap ar maps i d₁ x)) = _
    rw [ih]
    have hstep : ∀ {a b : ℕ} (hab : a = b) (y : Fin (ar a)),
        maps b (cast (congrArg (fun t ↦ Fin (ar t)) hab) y) =
          cast (congrArg (fun t ↦ Fin (ar t)) (congrArg (· + 1) hab)) (maps a y) := by
      intro a b hab y
      subst hab
      rfl
    exact hstep (Nat.add_assoc i d₁ d₂).symm (chainMap ar maps i (d₁ + d₂) x)

/-- Layered choice condition (Condition 1.10, `s.introduction.tex:151-161`). -/
def LayeredChoiceCondition {A B : Type*} (M : Minion A B) : Prop :=
  ∃ (K : ℕ) (C : ChoiceFn M), 2 ≤ K ∧
    (∀ n f (hf : f ∈ M.ops n), (C n f hf).card ≤ K) ∧
    (∀ (ar : ℕ → ℕ) (_ : ∀ k < K, 0 < ar k)
      (fs : ∀ k : ℕ, (Fin (ar k) → A) → B)
      (hfs : ∀ k < K, fs k ∈ M.ops (ar k))
      (maps : ∀ k : ℕ, Fin (ar k) → Fin (ar (k + 1))),
      (∀ k, k + 1 < K → minor (fs k) (maps k) = fs (k + 1)) →
      ∃ (i d : ℕ) (hd : 0 < d) (hid : i + d < K),
        ((C (ar i) (fs i) (hfs i (by omega))).image (chainMap ar maps i d) ∩
          C (ar (i + d)) (fs (i + d)) (hfs (i + d) hid)).Nonempty)

/-- A function `π : Fin (2 * n) → Fin n` is 2-to-1 if every fiber has cardinality 2. -/
@[expose] def IsTwoToOne {n : ℕ} (π : Fin (2 * n) → Fin n) : Prop :=
  ∀ y : Fin n, (Finset.univ.filter (fun x ↦ π x = y)).card = 2

instance instDecidableIsTwoToOne {n : ℕ} (π : Fin (2 * n) → Fin n) :
    Decidable (IsTwoToOne π) :=
  Fintype.decidableForallFintype

/-- The finite set of all 2-to-1 maps `Fin (2 * n) → Fin n`. -/
def twoToOneMaps (n : ℕ) : Finset (Fin (2 * n) → Fin n) :=
  Finset.univ.filter IsTwoToOne

/-- The canonical 2-to-1 map `i ↦ ⌊i / 2⌋` witnesses that `twoToOneMaps n` is nonempty. -/
theorem twoToOneMaps_nonempty (n : ℕ) : (twoToOneMaps n).Nonempty := by
  refine ⟨fun x ↦ ⟨x.1 / 2, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun y ↦ ?_⟩⟩
  have hEq : Finset.univ.filter (fun x : Fin (2 * n) ↦ (⟨x.1 / 2, by omega⟩ : Fin n) = y) =
      {⟨2 * y.1, by omega⟩, ⟨2 * y.1 + 1, by omega⟩} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff]
    omega
  rw [hEq, Finset.card_pair]
  intro h
  have := congrArg Fin.val h
  dsimp at this
  omega

/-- Random 2-to-1 condition (Condition 1.13, `s.introduction.tex:179-189`). -/
def RandomTwoToOneCondition {A B : Type*} (M : Minion A B) : Prop :=
  ∃ (K : ℕ) (τ : ℝ) (C : ChoiceFn M), 0 < τ ∧
    (∀ n f (hf : f ∈ M.ops n), (C n f hf).card ≤ K) ∧
    (∀ (n : ℕ) (hn : 0 < n) (f : (Fin (2 * n) → A) → B) (hf : f ∈ M.ops (2 * n)),
      τ * ((twoToOneMaps n).card : ℝ) ≤
        (((twoToOneMaps n).filter (fun π ↦
          ((C (2 * n) f hf).image π ∩
            C n (minor f π) (M.minor_closed (by omega) hn π hf)).Nonempty)).card : ℝ))

/-! ### Symmetric, monotone, threshold, and polynomial threshold functions (§1, §3) -/

/-- A function `f : (Fin n → A) → B` is symmetric if it is invariant under every permutation of
its coordinates. -/
def IsSymmetricFun {A B : Type*} {n : ℕ} (f : (Fin n → A) → B) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → A), f (x ∘ σ) = f x

/-- A Boolean function `f : (Fin n → Bool) → Bool` is a threshold function if there is `t : ℕ`
such that `f(x) = true ↔ t ≤ #{i | x i = true}` (Definition 1.15, `s.introduction.tex:199-207`). -/
def IsThresholdFun {n : ℕ} (f : (Fin n → Bool) → Bool) : Prop :=
  ∃ t : ℕ, ∀ x : Fin n → Bool, f x = decide (t ≤ weight x)

/-- Every threshold function is symmetric. -/
theorem IsThresholdFun.isSymmetric {n : ℕ} {f : (Fin n → Bool) → Bool}
    (hf : IsThresholdFun f) : IsSymmetricFun f := by
  obtain ⟨t, ht⟩ := hf
  intro σ x
  rw [ht, ht]
  congr 1
  simp only [weight, Finset.card_filter]
  have hsum : (∑ i : Fin n, if (x ∘ σ) i = true then (1 : ℕ) else 0) =
      ∑ i : Fin n, if x i = true then (1 : ℕ) else 0 :=
    Fintype.sum_equiv σ (fun i ↦ if x (σ i) = true then (1 : ℕ) else 0)
      (fun i ↦ if x i = true then (1 : ℕ) else 0) (fun _ ↦ rfl)
  rw [hsum]

/-- A multilinear polynomial on `{0, 1}ⁿ` represented by its monomial coefficients `Q S`
for `S ⊆ Fin n` (`s.positive_polynomials.tex:1`). -/
abbrev MultilinearPoly (n : ℕ) : Type := Finset (Fin n) → ℝ

/-- Evaluation of a multilinear polynomial `Q` at a Boolean vector `x : Fin n → Bool`,
with `false ↦ 0` and `true ↦ 1`. -/
def polyEval {n : ℕ} (Q : MultilinearPoly n) (x : Fin n → Bool) : ℝ :=
  ∑ S : Finset (Fin n), Q S * ∏ i ∈ S, bitVal ℝ (x i)

/-- A multilinear polynomial `Q` has degree at most `k` if `Q S = 0` whenever `k < S.card`. -/
def polyDegreeLE {n : ℕ} (k : ℕ) (Q : MultilinearPoly n) : Prop :=
  ∀ S : Finset (Fin n), k < S.card → Q S = 0

/-- A multilinear polynomial is unbiased if its constant term `Q ∅` vanishes. -/
def IsUnbiased {n : ℕ} (Q : MultilinearPoly n) : Prop :=
  Q ∅ = 0

/-- A multilinear polynomial is positive if all non-constant coefficients are nonnegative. -/
def IsPositivePoly {n : ℕ} (Q : MultilinearPoly n) : Prop :=
  ∀ S : Finset (Fin n), S ≠ ∅ → 0 ≤ Q S

/-- A multilinear polynomial is normalized if its coefficients sum to `1`. -/
def IsNormalized {n : ℕ} (Q : MultilinearPoly n) : Prop :=
  ∑ S : Finset (Fin n), Q S = 1

/-- Thresholding a multilinear polynomial `Q` at `t`: `⟨Q|^t(x) = true` iff `t ≤ Q(x)`. -/
noncomputable def polyThreshold {n : ℕ} (Q : MultilinearPoly n) (t : ℝ) :
    (Fin n → Bool) → Bool :=
  fun x ↦ decide (t ≤ polyEval Q x)

/-- Polynomial Threshold Function of degree at most `k` (Definition 1.19,
`s.introduction.tex:246-255`). -/
def IsPTFDeg (k : ℕ) {n : ℕ} (f : (Fin n → Bool) → Bool) : Prop :=
  ∃ Q : MultilinearPoly n, polyDegreeLE k Q ∧ f = polyThreshold Q 0

/-- Positive Polynomial Threshold Function of degree at most `k` (Definition 3.1,
`s.positive_polynomials.tex:3-12`). -/
def IsPositivePTF (k : ℕ) {n : ℕ} (f : (Fin n → Bool) → Bool) : Prop :=
  ∃ (Q : MultilinearPoly n) (t : ℝ),
    IsUnbiased Q ∧ IsPositivePoly Q ∧ polyDegreeLE k Q ∧ 0 ≤ t ∧ f = polyThreshold Q t

/-- A normalized positive representation of `f` of degree at most `k`
(`s.positive_polynomials.tex:14`). -/
def IsNormalizedPosRep (k : ℕ) {n : ℕ} (f : (Fin n → Bool) → Bool)
    (Q : MultilinearPoly n) (t : ℝ) : Prop :=
  IsUnbiased Q ∧ IsPositivePoly Q ∧ IsNormalized Q ∧ polyDegreeLE k Q ∧
    0 ≤ t ∧ f = polyThreshold Q t

/-- Every positive PTF of degree at most `k` (`k ≥ 1`, `n ≥ 1`) admits a normalized positive
representation of degree at most `k`. -/
theorem IsPositivePTF.exists_normalized {k n : ℕ} (hk : 1 ≤ k) (hn : 0 < n)
    {f : (Fin n → Bool) → Bool} (hf : IsPositivePTF k f) :
    ∃ (Q : MultilinearPoly n) (t : ℝ), IsNormalizedPosRep k f Q t := by
  obtain ⟨Q, t, hub, hpos, hdeg, ht, rfl⟩ := hf
  have hQnn : ∀ S, 0 ≤ Q S := fun S ↦ by
    by_cases hS : S = ∅
    · subst hS; rw [hub]
    · exact hpos S hS
  set total : ℝ := ∑ S : Finset (Fin n), Q S
  have htot_nn : 0 ≤ total := Finset.sum_nonneg fun S _ ↦ hQnn S
  rcases htot_nn.eq_or_lt with hzero | hpos_tot
  · have hQ0 : ∀ S, Q S = 0 := fun S ↦
      (Finset.sum_eq_zero_iff_of_nonneg (fun T _ ↦ hQnn T)).1 hzero.symm S (Finset.mem_univ S)
    have heval0 : ∀ x, polyEval Q x = 0 := fun x ↦ by
      simp [polyEval, hQ0]
    let Q' : MultilinearPoly n := fun S ↦ if S.card = 1 then (1 : ℝ) / n else 0
    have hQ'ub : IsUnbiased Q' := by simp [IsUnbiased, Q']
    have hQ'pos : IsPositivePoly Q' := fun S _ ↦ by
      dsimp [Q']; split_ifs <;> positivity
    have hQ'deg : polyDegreeLE k Q' := fun S hS ↦ by
      dsimp [Q']
      have hne : S.card ≠ 1 := by omega
      simp [hne]
    have hQ'norm : IsNormalized Q' := by
      unfold IsNormalized
      have hcard : (Finset.univ.filter (fun S : Finset (Fin n) ↦ S.card = 1)).card = n := by
        have hbij : Finset.univ.filter (fun S : Finset (Fin n) ↦ S.card = 1) =
            Finset.univ.image (fun i : Fin n ↦ ({i} : Finset (Fin n))) := by
          ext S
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.card_eq_one, eq_comm]
        rw [hbij, Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_univ,
          Fintype.card_fin]
      simp only [Q', ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard]
      have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      field_simp [hnR]
    have hQ'eval_le : ∀ x, polyEval Q' x ≤ 1 := fun x ↦ by
      have hprod_le : ∀ S : Finset (Fin n), ∏ i ∈ S, bitVal ℝ (x i) ≤ 1 := fun S ↦ by
        induction S using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha]
          have h1 : bitVal ℝ (x a) ≤ 1 := by cases x a <;> simp [bitVal]
          have h0 : 0 ≤ ∏ i ∈ s, bitVal ℝ (x i) :=
            Finset.prod_nonneg fun i _ ↦ by cases x i <;> simp [bitVal]
          nlinarith
      calc polyEval Q' x = ∑ S : Finset (Fin n), Q' S * ∏ i ∈ S, bitVal ℝ (x i) := rfl
        _ ≤ ∑ S : Finset (Fin n), Q' S * 1 := by
            refine Finset.sum_le_sum fun S _ ↦ mul_le_mul_of_nonneg_left (hprod_le S) ?_
            dsimp [Q']; split_ifs <;> positivity
        _ = 1 := by
            simp only [mul_one]
            exact hQ'norm
    have hQ'eval_nn : ∀ x, 0 ≤ polyEval Q' x := fun x ↦
      Finset.sum_nonneg fun S _ ↦ mul_nonneg (by dsimp [Q']; split_ifs <;> positivity)
        (Finset.prod_nonneg fun i _ ↦ by cases x i <;> simp [bitVal])
    rcases ht.eq_or_lt with rfl | ht_pos
    · refine ⟨Q', 0, hQ'ub, hQ'pos, hQ'norm, hQ'deg, le_rfl, ?_⟩
      funext x
      simp [polyThreshold, heval0, hQ'eval_nn x]
    · refine ⟨Q', 2, hQ'ub, hQ'pos, hQ'norm, hQ'deg, by norm_num, ?_⟩
      funext x
      have hlt : polyEval Q' x < 2 := lt_of_le_of_lt (hQ'eval_le x) (by norm_num)
      simp [polyThreshold, heval0, ht_pos.not_ge, hlt.not_ge]
  · refine ⟨fun S ↦ Q S / total, t / total, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change Q ∅ / total = 0
      rw [hub, zero_div]
    · exact fun S hS ↦ div_nonneg (hpos S hS) hpos_tot.le
    · simp only [IsNormalized, ← Finset.sum_div]
      exact div_self hpos_tot.ne'
    · intro S hS; simp [hdeg S hS]
    · exact div_nonneg ht hpos_tot.le
    · funext x
      have heval : polyEval (fun S ↦ Q S / total) x = polyEval Q x / total := by
        simp only [polyEval, div_mul_eq_mul_div, ← Finset.sum_div]
      simp only [polyThreshold, heval, div_le_div_iff_of_pos_right hpos_tot]

/-- Weight `ω_i[Q]` of coordinate `i` in a multilinear polynomial `Q` (Definition 3.2,
`s.positive_polynomials.tex:18-23`). -/
def coordWeight {n : ℕ} (Q : MultilinearPoly n) (i : Fin n) : ℝ :=
  ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ i ∈ S), Q S

/-- Sum of coordinate weights of a positive normalized polynomial of degree at most `k` is at
most `k`. -/
theorem sum_coordWeight_le {k n : ℕ} {Q : MultilinearPoly n}
    (hub : IsUnbiased Q) (hpos : IsPositivePoly Q) (hnorm : IsNormalized Q)
    (hdeg : polyDegreeLE k Q) :
    ∑ i : Fin n, coordWeight Q i ≤ k := by
  have hQnn : ∀ S, 0 ≤ Q S := fun S ↦ by
    by_cases hS : S = ∅
    · subst hS; rw [hub]
    · exact hpos S hS
  calc ∑ i : Fin n, coordWeight Q i
      = ∑ i : Fin n, ∑ S : Finset (Fin n), if i ∈ S then Q S else 0 := by
          simp only [coordWeight, Finset.sum_filter]
    _ = ∑ S : Finset (Fin n), ∑ i : Fin n, if i ∈ S then Q S else 0 := Finset.sum_comm
    _ = ∑ S : Finset (Fin n), (S.card : ℝ) * Q S := by
          refine Finset.sum_congr rfl fun S _ ↦ ?_
          rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ S : Finset (Fin n), (k : ℝ) * Q S := by
          refine Finset.sum_le_sum fun S _ ↦ ?_
          by_cases hS : S.card ≤ k
          · exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hS) (hQnn S)
          · rw [hdeg S (not_le.1 hS), mul_zero, mul_zero]
    _ = k := by rw [← Finset.mul_sum, hnorm, mul_one]

/-- The `k`-regularity condition for a minion `M` of positive PTFs (Condition 3.3,
`s.positive_polynomials.tex:27-32`). -/
def RegularityCondition (k : ℕ) (M : Minion Bool Bool) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (Q : MultilinearPoly n) (t : ℝ),
    0 < n ∧ IsNormalizedPosRep k (polyThreshold Q t) Q t ∧
      polyThreshold Q t ∈ M.ops n ∧ ∀ i : Fin n, coordWeight Q i < ε

/-- A set `A ⊆ Fin n` is `(k, α)`-heavy for `f` if every normalized positive degree-`≤ k`
representation of `f` has a coordinate in `A` of weight at least `α` (Definition 3.10,
`s.positive_polynomials.tex:198-204`). -/
def IsHeavySet (k : ℕ) (α : ℝ) {n : ℕ} (f : (Fin n → Bool) → Bool) (A : Finset (Fin n)) : Prop :=
  ∀ (Q : MultilinearPoly n) (t : ℝ),
    IsNormalizedPosRep k f Q t → ∃ i ∈ A, α ≤ coordWeight Q i

/-- The prefix indicator vector `x_j(σ)` obtained by setting the first `j` coordinates in
permutation `σ` to `true` (`s.positive_polynomials.tex:63`). -/
def permPrefix {n : ℕ} (σ : Equiv.Perm (Fin n)) (j : ℕ) : Fin n → Bool :=
  fun r ↦ decide ((σ.symm r).1 < j)

/-- Combinatorial Shapley value `Φ_i[f]` of coordinate `i` in `f` (Definition 3.5,
`s.positive_polynomials.tex:62-67`). -/
noncomputable def shapleyValue {n : ℕ} (f : (Fin n → Bool) → Bool) (i : Fin n) : ℝ :=
  ((Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦
    f (permPrefix σ (σ.symm i).1) = false ∧
    f (permPrefix σ ((σ.symm i).1 + 1)) = true)).card : ℝ) / (Nat.factorial n : ℝ)

/-! ### Minor conditions and Promise Minor Condition `PMC` (§2) -/

/-- A minor identity `f_l(x_{π(0)}, …, x_{π(r_l - 1)}) ≈ g_r(x_0, …, x_{r_r - 1})` with
left symbol index `lhs`, right symbol index `rhs`, arities `lhsAr`, `rhsAr`, and minor map
`map : Fin lhsAr → Fin rhsAr`. -/
@[ext]
structure MinorIdentity (n : ℕ) where
  /-- Left-hand side function symbol identifier. -/
  lhs : ℕ
  /-- Right-hand side function symbol identifier. -/
  rhs : ℕ
  /-- Arity of the left-hand side symbol (in `{1, …, n}`). -/
  lhsAr : ℕ
  /-- Arity of the right-hand side symbol (in `{1, …, n}`). -/
  rhsAr : ℕ
  /-- The minor map encoded as a list of target coordinates of length `lhsAr`. -/
  mapList : List ℕ
  deriving DecidableEq, Repr

/-- Well-formedness of a minor identity of arity at most `n`. -/
@[expose] def MinorIdentity.WellFormed {n : ℕ} (idn : MinorIdentity n) : Prop :=
  0 < idn.lhsAr ∧ idn.lhsAr ≤ n ∧ 0 < idn.rhsAr ∧ idn.rhsAr ≤ n ∧
    idn.mapList.length = idn.lhsAr ∧ ∀ y ∈ idn.mapList, y < idn.rhsAr

/-- The minor map `Fin idn.lhsAr → Fin idn.rhsAr` of a well-formed identity. -/
def MinorIdentity.toMap {n : ℕ} (idn : MinorIdentity n) (hwf : idn.WellFormed) :
    Fin idn.lhsAr → Fin idn.rhsAr :=
  fun i ↦ ⟨idn.mapList[i.1]'(hwf.2.2.2.2.1.symm ▸ i.2),
    hwf.2.2.2.2.2 _ (List.getElem_mem _)⟩

/-- A minor condition of arity bound `n` is a finite list of minor identities whose symbol arities
are consistent on each side (`s.random_condition.tex:3-11`). -/
abbrev MinorCondition (n : ℕ) : Type := List (MinorIdentity n)

/-- Well-formedness of a minor condition: all identities are well-formed and each symbol has
consistent arity on its side. -/
def MinorCondition.WellFormed {n : ℕ} (mc : MinorCondition n) : Prop :=
  (∀ e ∈ mc, e.WellFormed) ∧
  (∀ e₁ ∈ mc, ∀ e₂ ∈ mc, e₁.lhs = e₂.lhs → e₁.lhsAr = e₂.lhsAr) ∧
  (∀ e₁ ∈ mc, ∀ e₂ ∈ mc, e₁.rhs = e₂.rhs → e₁.rhsAr = e₂.rhsAr)

/-- A minor condition `mc` is satisfied in minion `M` if there are symbol interpretations
`ζL, ζR` into `M` (disjoint left/right symbol sets) satisfying every identity. -/
def MinorCondition.SatisfiedIn {n : ℕ} {A B : Type*} (M : Minion A B)
    (mc : MinorCondition n) : Prop :=
  mc.WellFormed ∧
  ∃ (ζL : ∀ _u ar, 0 < ar → (Fin ar → A) → B) (ζR : ∀ _v ar, 0 < ar → (Fin ar → A) → B),
    (∀ (e : MinorIdentity n) (_ : e ∈ mc) (hwf : e.WellFormed),
      ζL e.lhs e.lhsAr hwf.1 ∈ M.ops e.lhsAr) ∧
    (∀ (e : MinorIdentity n) (_ : e ∈ mc) (hwf : e.WellFormed),
      ζR e.rhs e.rhsAr hwf.2.2.1 ∈ M.ops e.rhsAr) ∧
    (∀ (e : MinorIdentity n) (_ : e ∈ mc) (hwf : e.WellFormed),
      minor (ζL e.lhs e.lhsAr hwf.1) (e.toMap hwf) = ζR e.rhs e.rhsAr hwf.2.2.1)

/-- A minion is nonempty if it contains at least one unary operation (equivalently, any
positive-arity operation, via its diagonal minor). -/
def Minion.IsNonempty {A B : Type*} (M : Minion A B) : Prop :=
  (M.ops 1).Nonempty

/-- Every PCSP polymorphism minion is nonempty, witnessed by any template homomorphism. -/
theorem PCSPTemplate.pol_isNonempty {Rel : Type*} {arity : Rel → ℕ} {A B : Type*}
    (T : PCSPTemplate Rel arity A B) : (Pol T.left T.right).IsNonempty := by
  obtain ⟨h⟩ := T.hom
  exact ⟨fun x ↦ h.toFun (x 0), h.minor_mem_Pol Nat.zero_lt_one 0⟩

/-- A minor condition is trivial if it is satisfied in the projection minion `P₂`
(`s.random_condition.tex:13`). -/
def MinorCondition.IsTrivial {n : ℕ} (mc : MinorCondition n) : Prop :=
  mc.SatisfiedIn (projMinion Bool)

/-- **Trivial minor conditions are satisfied in every nonempty minion** (§2,
`s.random_condition.tex:13`): if `mc` is satisfied in the Boolean projection minion `P₂`, then
for any unary function `h ∈ M.ops 1`, replacing each projection `x ↦ x i` by the minor
`x ↦ h(x i)` satisfies `mc` in `M`. -/
theorem MinorCondition.SatisfiedIn.of_isTrivial {n : ℕ} {A B : Type*} {M : Minion A B}
    (hM : M.IsNonempty) {mc : MinorCondition n} (htriv : mc.IsTrivial) :
    mc.SatisfiedIn M := by
  classical
  obtain ⟨h, hh⟩ := hM
  obtain ⟨hwf, ζL, ζR, hζL, hζR, hid⟩ := htriv
  have hcoord : ∀ {m : ℕ} {f : (Fin m → Bool) → Bool},
      f ∈ (projMinion Bool).ops m → ∃ i : Fin m, f = fun x ↦ x i :=
    fun hf ↦ hf
  let lift : ∀ {m : ℕ}, 0 < m → ((Fin m → Bool) → Bool) → (Fin m → A) → B := fun {m} hm f ↦
    if hf : ∃ i : Fin m, f = fun x ↦ x i then
      minor h (fun _ : Fin 1 ↦ Classical.choose hf)
    else
      minor h (fun _ : Fin 1 ↦ ⟨0, hm⟩)
  have hproj_eq : ∀ {m : ℕ} {i j : Fin m},
      (fun x : Fin m → Bool ↦ x i) = (fun x ↦ x j) → i = j := by
    intro m i j heq
    by_contra hne
    have hval := congrFun heq (fun k ↦ decide (k = i))
    simp at hval
    exact hne hval.symm
  have hlift_proj : ∀ {m : ℕ} (hm : 0 < m) (i : Fin m),
      lift hm (fun x : Fin m → Bool ↦ x i) = minor h (fun _ : Fin 1 ↦ i) := by
    intro m hm i
    have hex : ∃ j : Fin m, (fun x : Fin m → Bool ↦ x i) = fun x ↦ x j := ⟨i, rfl⟩
    simp only [lift, dite_eq_left hex]
    have hch : Classical.choose hex = i := (hproj_eq (Classical.choose_spec hex)).symm
    rw [hch]
  refine ⟨hwf, fun u ar har ↦ lift har (ζL u ar har), fun v ar har ↦ lift har (ζR v ar har),
    ?_, ?_, ?_⟩
  · intro e he hewf
    obtain ⟨i, hi⟩ := hcoord (hζL e he hewf)
    dsimp only
    rw [hi, hlift_proj hewf.1 i]
    exact M.minor_closed Nat.zero_lt_one hewf.1 (fun _ ↦ i) hh
  · intro e he hewf
    obtain ⟨j, hj⟩ := hcoord (hζR e he hewf)
    dsimp only
    rw [hj, hlift_proj hewf.2.2.1 j]
    exact M.minor_closed Nat.zero_lt_one hewf.2.2.1 (fun _ ↦ j) hh
  · intro e he hewf
    obtain ⟨i, hi⟩ := hcoord (hζL e he hewf)
    obtain ⟨j, hj⟩ := hcoord (hζR e he hewf)
    have hminor := hid e he hewf
    rw [hi, hj] at hminor
    have hpi : e.toMap hewf i = j := hproj_eq hminor
    dsimp only
    rw [hi, hj, hlift_proj hewf.1 i, hlift_proj hewf.2.2.1 j]
    funext x
    simp [minor, Function.comp_def, hpi]

/-- Promise Minor Condition problem `PMC_n(M)` (Definition 2.1, `s.random_condition.tex:17-19`). -/
def PMC (n : ℕ) {A B : Type*} (M : Minion A B) (hM : M.IsNonempty) :
    PromiseProblem (MinorCondition n) where
  yes := {mc | mc.IsTrivial}
  no := {mc | ¬ mc.WellFormed ∨ ¬ mc.SatisfiedIn M}
  disjoint := Set.disjoint_left.2 fun mc htriv hno ↦ by
    rcases hno with hwf | hsat
    · exact hwf htriv.1
    · exact hsat (MinorCondition.SatisfiedIn.of_isTrivial hM htriv)

/-- Explicit polynomial-size binary encoding of a minor identity. -/
def encMinorIdentity (n : ℕ) : MinorIdentity n ↪ List Bool where
  toFun idn :=
    encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary (encList encUnary))))
      (idn.lhs, idn.rhs, idn.lhsAr, idn.rhsAr, idn.mapList)
  inj' a b h := by
    have h' := (encPair encUnary (encPair encUnary
      (encPair encUnary (encPair encUnary (encList encUnary))))).injective h
    exact MinorIdentity.ext
      (congrArg Prod.fst h')
      (congrArg (fun p ↦ p.2.1) h')
      (congrArg (fun p ↦ p.2.2.1) h')
      (congrArg (fun p ↦ p.2.2.2.1) h')
      (congrArg (fun p ↦ p.2.2.2.2) h')

/-- Explicit polynomial-size binary encoding of a minor condition `Σc : MinorCondition n`. -/
def encMinorCondition (n : ℕ) : MinorCondition n ↪ List Bool :=
  encList (encMinorIdentity n)

/-! ### Rich 2-to-1 Label Cover and Conjecture (§1.2) -/

/-- A Label Cover instance `g : Graph (Fin (2 * n) → Fin n)` is Rich 2-to-1 if every edge carries
a 2-to-1 map and for every left vertex `u` incident to at least one edge, the multiset of edge
constraints incident to `u` is uniform over `twoToOneMaps n` (`s.introduction.tex:171`). -/
def IsRichTwoToOne {n : ℕ} (g : Graph (Fin (2 * n) → Fin n)) : Prop :=
  g.edges ≠ [] ∧
  (∀ e ∈ g.edges, IsTwoToOne e.constraint) ∧
  (∀ u : ℕ, ∀ π₁ ∈ twoToOneMaps n, ∀ π₂ ∈ twoToOneMaps n,
    (g.edges.filter (fun e ↦ e.src == u && decide (e.constraint = π₁))).length =
      (g.edges.filter (fun e ↦ e.src == u && decide (e.constraint = π₂))).length)

/-- `GapRichTwoToOne n c s`: Rich 2-to-1 Gap Label Cover on alphabets `Fin (2 * n)` and `Fin n`
with completeness `c` and soundness `s` (`s.introduction.tex:171-175`). -/
noncomputable def GapRichTwoToOne (n : ℕ) (c s : ℝ) :
    PromiseProblem (Graph (Fin (2 * n) → Fin n)) :=
  (GapLabelCover (Fin (2 * n)) (Fin n) c s).restrict {g | IsRichTwoToOne g}

/-- The Rich 2-to-1 Conjecture (Conjecture 1.12, `s.introduction.tex:173-175`,
Braverman–Khot–Minzer 2021): for every `s ∈ (0, 1)`, `GapRichTwoToOne n 1 s` is NP-hard for
sufficiently large `n`. -/
def RichTwoToOneConjecture : Prop :=
  ∀ s : ℝ, 0 < s → s < 1 → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 0 < n →
    PromiseProblem.NPHard
      (Graph.encoding (encPi (encFinEnum (Fin n))))
      (GapRichTwoToOne n 1 s)

/-! ### Semantic API lemmas -/

/-- Characterization of `CSPHasHom`. -/
theorem cspHasHom_iff {Rel : Type*} {arity : Rel → ℕ} {A : Type*}
    {S : RelStructure Rel arity A} {F : CSP Rel ℕ} :
    CSPHasHom S F ↔
      ∃ φ : ℕ → A, ∀ c ∈ F, ∀ hlen : c.scope.length = arity c.rel,
        (fun i : Fin (arity c.rel) ↦ φ (c.scope[i.1]'(hlen.symm ▸ i.2))) ∈ S.rel c.rel :=
  Iff.rfl

/-- Yes-instances of `PCSP T`. -/
theorem mem_pcsp_yes_iff {Rel : Type*} {arity : Rel → ℕ} {A B : Type*}
    {T : PCSPTemplate Rel arity A B} {F : CSP Rel ℕ} :
    F ∈ (PCSP T).yes ↔ F.WellFormed arity ∧ CSPHasHom T.left F :=
  Iff.rfl

/-- No-instances of `PCSP T`. -/
theorem mem_pcsp_no_iff {Rel : Type*} {arity : Rel → ℕ} {A B : Type*}
    {T : PCSPTemplate Rel arity A B} {F : CSP Rel ℕ} :
    F ∈ (PCSP T).no ↔ ¬ F.WellFormed arity ∨ ¬ CSPHasHom T.right F :=
  Iff.rfl

/-- Membership in `Pol SA SB`. -/
theorem mem_pol_iff {Rel : Type*} {arity : Rel → ℕ} {A B : Type*}
    {SA : RelStructure Rel arity A} {SB : RelStructure Rel arity B}
    {n : ℕ} {f : (Fin n → A) → B} :
    f ∈ (Pol SA SB).ops n ↔ 0 < n ∧ IsRelPolymorphism SA SB f :=
  Iff.rfl

/-- Membership in `projMinion A`. -/
theorem mem_projMinion_iff {A : Type*} {n : ℕ} {f : (Fin n → A) → A} :
    f ∈ (projMinion A).ops n ↔ ∃ i : Fin n, f = fun x ↦ x i :=
  Iff.rfl

/-- Membership in `twoToOneMaps n`. -/
theorem mem_twoToOneMaps_iff {n : ℕ} {π : Fin (2 * n) → Fin n} :
    π ∈ twoToOneMaps n ↔ IsTwoToOne π := by
  simp [twoToOneMaps]

/-- Evaluation formula for `polyEval`. -/
theorem polyEval_eq_sum {n : ℕ} (Q : MultilinearPoly n) (x : Fin n → Bool) :
    polyEval Q x = ∑ S : Finset (Fin n), Q S * ∏ i ∈ S, bitVal ℝ (x i) := by
  unfold polyEval; rfl

/-- Characterization of `polyDegreeLE`. -/
theorem polyDegreeLE_iff {k n : ℕ} {Q : MultilinearPoly n} :
    polyDegreeLE k Q ↔ ∀ S : Finset (Fin n), k < S.card → Q S = 0 :=
  Iff.rfl

/-- Characterization of `IsUnbiased`. -/
theorem isUnbiased_iff {n : ℕ} {Q : MultilinearPoly n} :
    IsUnbiased Q ↔ Q ∅ = 0 :=
  Iff.rfl

/-- Characterization of `IsPositivePoly`. -/
theorem isPositivePoly_iff {n : ℕ} {Q : MultilinearPoly n} :
    IsPositivePoly Q ↔ ∀ S : Finset (Fin n), S ≠ ∅ → 0 ≤ Q S :=
  Iff.rfl

/-- Characterization of `IsNormalized`. -/
theorem isNormalized_iff {n : ℕ} {Q : MultilinearPoly n} :
    IsNormalized Q ↔ ∑ S : Finset (Fin n), Q S = 1 :=
  Iff.rfl

/-- Evaluation formula for `polyThreshold`. -/
theorem polyThreshold_apply {n : ℕ} (Q : MultilinearPoly n) (t : ℝ) (x : Fin n → Bool) :
    polyThreshold Q t x = decide (t ≤ polyEval Q x) := by
  unfold polyThreshold; rfl

/-- Characterization of `IsPTFDeg`. -/
theorem isPTFDeg_iff {k n : ℕ} {f : (Fin n → Bool) → Bool} :
    IsPTFDeg k f ↔ ∃ Q : MultilinearPoly n, polyDegreeLE k Q ∧ f = polyThreshold Q 0 :=
  Iff.rfl

/-- Characterization of `IsPositivePTF`. -/
theorem isPositivePTF_iff {k n : ℕ} {f : (Fin n → Bool) → Bool} :
    IsPositivePTF k f ↔
      ∃ (Q : MultilinearPoly n) (t : ℝ),
        IsUnbiased Q ∧ IsPositivePoly Q ∧ polyDegreeLE k Q ∧ 0 ≤ t ∧ f = polyThreshold Q t :=
  Iff.rfl

/-- Characterization of `IsNormalizedPosRep`. -/
theorem isNormalizedPosRep_iff {k n : ℕ} {f : (Fin n → Bool) → Bool}
    {Q : MultilinearPoly n} {t : ℝ} :
    IsNormalizedPosRep k f Q t ↔
      IsUnbiased Q ∧ IsPositivePoly Q ∧ IsNormalized Q ∧ polyDegreeLE k Q ∧
        0 ≤ t ∧ f = polyThreshold Q t :=
  Iff.rfl

/-- Coordinate weight formula. -/
theorem coordWeight_eq_sum {n : ℕ} (Q : MultilinearPoly n) (i : Fin n) :
    coordWeight Q i = ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ i ∈ S), Q S := by
  unfold coordWeight; rfl

/-- Characterization of `RegularityCondition`. -/
theorem regularityCondition_iff {k : ℕ} {M : Minion Bool Bool} :
    RegularityCondition k M ↔
      ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (Q : MultilinearPoly n) (t : ℝ),
        0 < n ∧ IsNormalizedPosRep k (polyThreshold Q t) Q t ∧
          polyThreshold Q t ∈ M.ops n ∧ ∀ i : Fin n, coordWeight Q i < ε :=
  Iff.rfl

/-- Characterization of `IsHeavySet`. -/
theorem isHeavySet_iff {k n : ℕ} {α : ℝ} {f : (Fin n → Bool) → Bool} {A : Finset (Fin n)} :
    IsHeavySet k α f A ↔
      ∀ (Q : MultilinearPoly n) (t : ℝ),
        IsNormalizedPosRep k f Q t → ∃ i ∈ A, α ≤ coordWeight Q i :=
  Iff.rfl

/-- Prefix indicator evaluation. -/
theorem permPrefix_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (j : ℕ) (r : Fin n) :
    permPrefix σ j r = decide ((σ.symm r).1 < j) := by
  unfold permPrefix; rfl

/-- Shapley value formula. -/
theorem shapleyValue_eq {n : ℕ} (f : (Fin n → Bool) → Bool) (i : Fin n) :
    shapleyValue f i =
      ((Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦
        f (permPrefix σ (σ.symm i).1) = false ∧
        f (permPrefix σ ((σ.symm i).1 + 1)) = true)).card : ℝ) / (Nat.factorial n : ℝ) := by
  unfold shapleyValue; rfl

/-- Characterization of `LayeredChoiceCondition`. -/
theorem layeredChoiceCondition_iff {A B : Type*} {M : Minion A B} :
    LayeredChoiceCondition M ↔
      ∃ (K : ℕ) (C : ChoiceFn M), 2 ≤ K ∧
        (∀ n f (hf : f ∈ M.ops n), (C n f hf).card ≤ K) ∧
        (∀ (ar : ℕ → ℕ) (_ : ∀ k < K, 0 < ar k)
          (fs : ∀ k : ℕ, (Fin (ar k) → A) → B)
          (hfs : ∀ k < K, fs k ∈ M.ops (ar k))
          (maps : ∀ k : ℕ, Fin (ar k) → Fin (ar (k + 1))),
          (∀ k, k + 1 < K → minor (fs k) (maps k) = fs (k + 1)) →
          ∃ (i d : ℕ) (hd : 0 < d) (hid : i + d < K),
            ((C (ar i) (fs i) (hfs i (by omega))).image (chainMap ar maps i d) ∩
              C (ar (i + d)) (fs (i + d)) (hfs (i + d) hid)).Nonempty) :=
  Iff.rfl

/-- Characterization of `RandomTwoToOneCondition`. -/
theorem randomTwoToOneCondition_iff {A B : Type*} {M : Minion A B} :
    RandomTwoToOneCondition M ↔
      ∃ (K : ℕ) (τ : ℝ) (C : ChoiceFn M), 0 < τ ∧
        (∀ n f (hf : f ∈ M.ops n), (C n f hf).card ≤ K) ∧
        (∀ (n : ℕ) (hn : 0 < n) (f : (Fin (2 * n) → A) → B) (hf : f ∈ M.ops (2 * n)),
          τ * ((twoToOneMaps n).card : ℝ) ≤
            (((twoToOneMaps n).filter (fun π ↦
              ((C (2 * n) f hf).image π ∩
                C n (minor f π) (M.minor_closed (by omega) hn π hf)).Nonempty)).card : ℝ)) :=
  Iff.rfl

/-- Characterization of `IsSymmetricFun`. -/
theorem isSymmetricFun_iff {A B : Type*} {n : ℕ} {f : (Fin n → A) → B} :
    IsSymmetricFun f ↔ ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → A), f (x ∘ σ) = f x :=
  Iff.rfl

/-- Characterization of `IsThresholdFun`. -/
theorem isThresholdFun_iff {n : ℕ} {f : (Fin n → Bool) → Bool} :
    IsThresholdFun f ↔ ∃ t : ℕ, ∀ x : Fin n → Bool, f x = decide (t ≤ weight x) :=
  Iff.rfl

/-- Characterization of `MinorCondition.SatisfiedIn`. -/
theorem minorCondition_satisfiedIn_iff {n : ℕ} {A B : Type*} {M : Minion A B}
    {mc : MinorCondition n} :
    mc.SatisfiedIn M ↔
      mc.WellFormed ∧
      ∃ (ζL : ∀ _u ar, 0 < ar → (Fin ar → A) → B) (ζR : ∀ _v ar, 0 < ar → (Fin ar → A) → B),
        (∀ (e : MinorIdentity n) (_ : e ∈ mc) (hwf : e.WellFormed),
          ζL e.lhs e.lhsAr hwf.1 ∈ M.ops e.lhsAr) ∧
        (∀ (e : MinorIdentity n) (_ : e ∈ mc) (hwf : e.WellFormed),
          ζR e.rhs e.rhsAr hwf.2.2.1 ∈ M.ops e.rhsAr) ∧
        (∀ (e : MinorIdentity n) (_ : e ∈ mc) (hwf : e.WellFormed),
          minor (ζL e.lhs e.lhsAr hwf.1) (e.toMap hwf) = ζR e.rhs e.rhsAr hwf.2.2.1) :=
  Iff.rfl

/-- Characterization of `MinorCondition.IsTrivial`. -/
theorem minorCondition_isTrivial_iff {n : ℕ} {mc : MinorCondition n} :
    mc.IsTrivial ↔ mc.SatisfiedIn (projMinion Bool) :=
  Iff.rfl

/-- Characterization of `PMC` yes-instances. -/
theorem mem_pmc_yes_iff {n : ℕ} {A B : Type*} {M : Minion A B} {hM : M.IsNonempty}
    {mc : MinorCondition n} :
    mc ∈ (PMC n M hM).yes ↔ mc.IsTrivial :=
  Iff.rfl

/-- Characterization of `PMC` no-instances. -/
theorem mem_pmc_no_iff {n : ℕ} {A B : Type*} {M : Minion A B} {hM : M.IsNonempty}
    {mc : MinorCondition n} :
    mc ∈ (PMC n M hM).no ↔ ¬ mc.WellFormed ∨ ¬ mc.SatisfiedIn M :=
  Iff.rfl

/-- Characterization of `IsRichTwoToOne`. -/
theorem isRichTwoToOne_iff {n : ℕ} {g : Graph (Fin (2 * n) → Fin n)} :
    IsRichTwoToOne g ↔
      g.edges ≠ [] ∧
      (∀ e ∈ g.edges, IsTwoToOne e.constraint) ∧
      (∀ u : ℕ, ∀ π₁ ∈ twoToOneMaps n, ∀ π₂ ∈ twoToOneMaps n,
        (g.edges.filter (fun e ↦ e.src == u && decide (e.constraint = π₁))).length =
          (g.edges.filter (fun e ↦ e.src == u && decide (e.constraint = π₂))).length) :=
  Iff.rfl

/-- Characterization of `RichTwoToOneConjecture`. -/
theorem richTwoToOneConjecture_iff :
    RichTwoToOneConjecture ↔
      ∀ s : ℝ, 0 < s → s < 1 → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 0 < n →
        PromiseProblem.NPHard
          (Graph.encoding (encPi (encFinEnum (Fin n))))
          (GapRichTwoToOne n 1 s) :=
  Iff.rfl

/-- Characterization of `GapRichTwoToOne`. -/
theorem gapRichTwoToOne_eq (n : ℕ) (c s : ℝ) :
    GapRichTwoToOne n c s =
      (GapLabelCover (Fin (2 * n)) (Fin n) c s).restrict {g | IsRichTwoToOne g} := by
  unfold GapRichTwoToOne; rfl

/-- Characterization of `MinorIdentity.WellFormed`. -/
theorem minorIdentity_wellFormed_iff {n : ℕ} {idn : MinorIdentity n} :
    idn.WellFormed ↔
      0 < idn.lhsAr ∧ idn.lhsAr ≤ n ∧ 0 < idn.rhsAr ∧ idn.rhsAr ≤ n ∧
        idn.mapList.length = idn.lhsAr ∧ ∀ y ∈ idn.mapList, y < idn.rhsAr :=
  Iff.rfl

/-- Characterization of `MinorCondition.WellFormed`. -/
theorem minorCondition_wellFormed_iff {n : ℕ} {mc : MinorCondition n} :
    mc.WellFormed ↔
      (∀ e ∈ mc, e.WellFormed) ∧
      (∀ e₁ ∈ mc, ∀ e₂ ∈ mc, e₁.lhs = e₂.lhs → e₁.lhsAr = e₂.lhsAr) ∧
      (∀ e₁ ∈ mc, ∀ e₂ ∈ mc, e₁.rhs = e₂.rhs → e₁.rhsAr = e₂.rhsAr) :=
  Iff.rfl

/-- Evaluation of `MinorIdentity.toMap`. -/
theorem minorIdentity_toMap_val {n : ℕ} {idn : MinorIdentity n} (hwf : idn.WellFormed)
    (i : Fin idn.lhsAr) :
    (idn.toMap hwf i).1 = idn.mapList[i.1]'(hwf.2.2.2.2.1.symm ▸ i.2) := by
  unfold MinorIdentity.toMap; rfl

/-- Evaluation of `encMinorIdentity`. -/
theorem encMinorIdentity_apply (n : ℕ) (idn : MinorIdentity n) :
    encMinorIdentity n idn =
      encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary (encList encUnary))))
        (idn.lhs, idn.rhs, idn.lhsAr, idn.rhsAr, idn.mapList) := by
  unfold encMinorIdentity; rfl

/-- Characterization of `encMinorCondition`. -/
theorem encMinorCondition_eq (n : ℕ) :
    encMinorCondition n = encList (encMinorIdentity n) := by
  unfold encMinorCondition; rfl

/-- Characterization of `IsRelPolymorphism`. -/
theorem isRelPolymorphism_iff {Rel : Type*} {arity : Rel → ℕ} {A B : Type*}
    {SA : RelStructure Rel arity A} {SB : RelStructure Rel arity B}
    {n : ℕ} {f : (Fin n → A) → B} :
    IsRelPolymorphism SA SB f ↔
      ∀ (r : Rel) (M : Fin n → Fin (arity r) → A),
        (∀ j, M j ∈ SA.rel r) → (fun i ↦ f (fun j ↦ M j i)) ∈ SB.rel r :=
  Iff.rfl

/-- Characterization of `Minion.Subset`. -/
theorem minion_subset_iff {A B : Type*} {M₁ M₂ : Minion A B} :
    M₁.Subset M₂ ↔ ∀ n, M₁.ops n ⊆ M₂.ops n :=
  Iff.rfl

/-- Characterization of `Minion.IsNonempty`. -/
theorem minion_isNonempty_iff {A B : Type*} {M : Minion A B} :
    M.IsNonempty ↔ (M.ops 1).Nonempty :=
  Iff.rfl

/-- Characterization of `SingleChoiceCondition`. -/
theorem singleChoiceCondition_iff {A B : Type*} {M : Minion A B} :
    SingleChoiceCondition M ↔
      ∃ C : ChoiceFn M,
        (∀ n f (hf : f ∈ M.ops n), (C n f hf).card = 1) ∧
        (∀ n m (hn : 0 < n) (hm : 0 < m) f (hf : f ∈ M.ops n) (π : Fin n → Fin m),
          (C n f hf).image π = C m (minor f π) (M.minor_closed hn hm π hf)) :=
  Iff.rfl

/-- Characterization of `MultipleChoiceCondition`. -/
theorem multipleChoiceCondition_iff {A B : Type*} {M : Minion A B} :
    MultipleChoiceCondition M ↔
      ∃ (K : ℕ) (C : ChoiceFn M),
        (∀ n f (hf : f ∈ M.ops n), (C n f hf).card ≤ K) ∧
        (∀ n m (hn : 0 < n) (hm : 0 < m) f (hf : f ∈ M.ops n) (π : Fin n → Fin m),
          ((C n f hf).image π ∩ C m (minor f π) (M.minor_closed hn hm π hf)).Nonempty) :=
  Iff.rfl

/-- Step formula for `chainMap`. -/
theorem chainMap_succ (ar : ℕ → ℕ) (maps : ∀ k : ℕ, Fin (ar k) → Fin (ar (k + 1)))
    (i d : ℕ) (x : Fin (ar i)) :
    chainMap ar maps i (d + 1) x = maps (i + d) (chainMap ar maps i d x) := by
  rw [chainMap]

/-- Underlying map of `RelHom.comp`. -/
theorem relHom_comp_toFun {Rel : Type*} {arity : Rel → ℕ} {A B C : Type*}
    {SA : RelStructure Rel arity A} {SB : RelStructure Rel arity B}
    {SC : RelStructure Rel arity C} (g : RelHom SB SC) (f : RelHom SA SB) :
    (g.comp f).toFun = g.toFun ∘ f.toFun := by
  unfold RelHom.comp; rfl

/-- Relation interpretation of `RelStructure.ofBoolSem`. -/
theorem relStructure_ofBoolSem_rel {Rel : Type*} (arity : Rel → ℕ)
    (sem : Rel → List Bool → Bool) (r : Rel) :
    (RelStructure.ofBoolSem arity sem).rel r = CSP.booleanRelation arity sem r := by
  unfold RelStructure.ofBoolSem; rfl

/-- Arity of the clause relation in `threeSATArity`. -/
theorem threeSATArity_clause : threeSATArity .clause = 3 := by
  unfold threeSATArity; rfl

/-- Arity of the disequality relation in `threeSATArity`. -/
theorem threeSATArity_neq : threeSATArity .neq = 2 := by
  unfold threeSATArity; rfl

/-- Clause relation of `threeSATStructure`. -/
theorem threeSATStructure_rel_clause :
    threeSATStructure.rel .clause = {t : Fin 3 → Bool | t 0 = true ∨ t 1 = true ∨ t 2 = true} := by
  unfold threeSATStructure; rfl

/-- Disequality relation of `threeSATStructure`. -/
theorem threeSATStructure_rel_neq :
    threeSATStructure.rel .neq = {t : Fin 2 → Bool | t 0 ≠ t 1} := by
  unfold threeSATStructure; rfl

/-- Relation of `completeGraphStructure`. -/
theorem completeGraphStructure_rel (k : ℕ) (u : Unit) :
    (completeGraphStructure k).rel u = {t : Fin 2 → Fin k | t 0 ≠ t 1} := by
  unfold completeGraphStructure; rfl

/-- Left structure of `approxColoringTemplate`. -/
theorem approxColoringTemplate_left {s t : ℕ} (hst : s ≤ t) :
    (approxColoringTemplate hst).left = completeGraphStructure s := by
  unfold approxColoringTemplate; rfl

/-- Right structure of `approxColoringTemplate`. -/
theorem approxColoringTemplate_right {s t : ℕ} (hst : s ≤ t) :
    (approxColoringTemplate hst).right = completeGraphStructure t := by
  unfold approxColoringTemplate; rfl

end Papers.arxiv_2509_26248
