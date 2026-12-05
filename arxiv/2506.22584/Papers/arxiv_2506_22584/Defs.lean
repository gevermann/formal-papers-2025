module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Dančo, Petra Hozzová, Mikoláš Janota,
   "From MBQI to Enumerative Instantiation and Back", arXiv:2506.22584,
   https://arxiv.org/abs/2506.22584. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.FirstOrder.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.ModelTheory.Complexity
public import Mathlib.ModelTheory.Semantics
public import Mathlib.ModelTheory.Syntax

import Mathlib.Algebra.BigOperators.Fin
import TauCeti.ModelTheory.Complexity

/-!
# Core Definitions for MBQI with Relevant Domains

Core first-order logic and arithmetic-with-uninterpreted-functions (UF+Arithmetic) carriers
for formalizing *From MBQI to Enumerative Instantiation and Back* (Dančo, Hozzová, Janota,
`arXiv:2506.22584`), built directly on `Mathlib.ModelTheory`, `TauCeti.ModelTheory.Complexity`,
and `CslibFrontier.Logics.FirstOrder.Basic`.

## Main definitions

* `Papers.arxiv_2506_22584.QuantifiedFormula`: a universally quantified quantifier-free
  subformula `∀ x̄^j. φ_j` (`main.tex:141-144`, `222-224`).
* `Papers.arxiv_2506_22584.MBQIProblem`: an input formula `G ∧ ⋀_j ∀ x̄^j. φ_j` with ground
  quantifier-free part `G` and universally quantified subformulas (`main.tex:141-144`, `193`).
* `Papers.arxiv_2506_22584.arithUFLanguage`: a `FirstOrder.Language` for (non-)linear
  arithmetic (`const`, `n`-ary `+`, binary `-`, `n`-ary `*`, `≤`, `<`) combined with
  uninterpreted functions and predicates (`main.tex:113-114`, `402-439`).
* `Papers.arxiv_2506_22584.ArithUFModel`: a fixed-sort arithmetic SMT interpretation
  assigning meanings to uninterpreted functions and predicates over an ordered commutative ring
  `K`.
-/

public section

namespace Papers.arxiv_2506_22584

open FirstOrder FirstOrder.Language

universe u v w

/-! ### General First-Order MBQI Problem Representation -/

/-- A universally quantified subformula `∀ x̄^j. φ_j` whose matrix `φ_j` is quantifier-free
and has free variables indexed by `Fin arity` (`main.tex:141-144`, `222-224`). -/
@[ext]
structure QuantifiedFormula (L : Language.{u, v}) where
  /-- Number of universally quantified variables in `φ_j`. -/
  arity : ℕ
  /-- Quantifier-free body `φ_j[x̄^j]`. -/
  body : L.Formula (Fin arity)
  /-- Proof that `φ_j` is quantifier-free. -/
  isQF : body.IsQF

/-- Universal closure `∀ x̄^j. φ_j` as a first-order `L.Sentence`, reusing
`Cslib.Logic.FO.closeAll`. -/
noncomputable def QuantifiedFormula.toSentence {L : Language.{u, v}}
    (q : QuantifiedFormula L) : L.Sentence :=
  Cslib.Logic.FO.closeAll (Fin q.arity) q.body

/-- Realization of `q.toSentence` matches universal quantification over all `Fin q.arity → M`. -/
theorem QuantifiedFormula.realize_toSentence_iff {L : Language.{u, v}} {M : Type*}
    [L.Structure M] (q : QuantifiedFormula L) :
    M ⊨ q.toSentence ↔ ∀ x : Fin q.arity → M, q.body.Realize x :=
  Cslib.Logic.FO.realize_closeAll (L := L) (Fin q.arity) q.body

/-- Ground instantiation `φ_j[x̄^j ↦ t̄]` of `q` by a tuple of ground terms `ts`
(`main.tex:163-165`, `210`). -/
def QuantifiedFormula.instantiate {L : Language.{u, v}} (q : QuantifiedFormula L)
    (ts : Fin q.arity → L.Term Empty) : L.Sentence :=
  q.body.subst ts

/-- Ground instantiation of a quantifier-free body remains quantifier-free. -/
theorem QuantifiedFormula.instantiate_isQF {L : Language.{u, v}} (q : QuantifiedFormula L)
    (ts : Fin q.arity → L.Term Empty) :
    (q.instantiate ts).IsQF :=
  q.isQF.subst ts

/-- Evaluating a ground instantiation `φ_j[x̄^j ↦ t̄]` in `M` coincides with evaluating `φ_j`
at the tuple of term denotations `t̄^M`. -/
theorem QuantifiedFormula.realize_instantiate_iff {L : Language.{u, v}} {M : Type*}
    [L.Structure M] (q : QuantifiedFormula L) (ts : Fin q.arity → L.Term Empty) :
    M ⊨ q.instantiate ts ↔ q.body.Realize (fun i ↦ (ts i).realize (M := M) Empty.elim) := by
  have hdef : (default : Empty → M) = Empty.elim := funext fun e ↦ e.elim
  unfold QuantifiedFormula.instantiate Sentence.Realize Formula.Realize
  rw [BoundedFormula.realize_subst, hdef]

/-- A semantic counterexample assignment `v̄` satisfying `¬ φ_j^M[x̄^j]` (`main.tex:157-159`). -/
def QuantifiedFormula.IsCounterexample {L : Language.{u, v}} (M : Type*) [L.Structure M]
    (q : QuantifiedFormula L) (v : Fin q.arity → M) : Prop :=
  ¬ q.body.Realize v

/-- Semantic characterization of `QuantifiedFormula.IsCounterexample`. -/
theorem QuantifiedFormula.isCounterexample_iff {L : Language.{u, v}} (M : Type*) [L.Structure M]
    (q : QuantifiedFormula L) (v : Fin q.arity → M) :
    q.IsCounterexample M v ↔ ¬ q.body.Realize v := by
  rfl

/-- A ground term tuple `t̄` serving as a counterexample to `M` for `φ_j`, i.e.
`¬ φ_j^M[t̄]` holds (`main.tex:159`, `208`). -/
def QuantifiedFormula.IsGroundCounterexample {L : Language.{u, v}} (M : Type*) [L.Structure M]
    (q : QuantifiedFormula L) (ts : Fin q.arity → L.Term Empty) : Prop :=
  ¬ (M ⊨ q.instantiate ts)

/-- Semantic characterization of `QuantifiedFormula.IsGroundCounterexample`. -/
theorem QuantifiedFormula.isGroundCounterexample_iff_not_realize {L : Language.{u, v}} (M : Type*)
    [L.Structure M] (q : QuantifiedFormula L) (ts : Fin q.arity → L.Term Empty) :
    q.IsGroundCounterexample M ts ↔ ¬ (M ⊨ q.instantiate ts) := by
  rfl

/-- A ground tuple `t̄` is a ground counterexample iff its denotations in `M` form a semantic
counterexample (`main.tex:158-160`). -/
theorem QuantifiedFormula.isGroundCounterexample_iff {L : Language.{u, v}} (M : Type*)
    [L.Structure M] (q : QuantifiedFormula L) (ts : Fin q.arity → L.Term Empty) :
    q.IsGroundCounterexample M ts ↔
      q.IsCounterexample M (fun i ↦ (ts i).realize (M := M) Empty.elim) := by
  simp only [IsGroundCounterexample, IsCounterexample, QuantifiedFormula.realize_instantiate_iff]

/-- An MBQI input formula `G ∧ ⋀_j ∀ x̄^j. φ_j`, split into a quantifier-free ground sentence `G`
and a finite list of universally quantified formulas (`main.tex:141-144`, `193`, `221-226`). -/
@[ext]
structure MBQIProblem (L : Language.{u, v}) where
  /-- Ground quantifier-free part `G`. -/
  ground : L.Sentence
  /-- Proof that `G` is quantifier-free. -/
  groundIsQF : ground.IsQF
  /-- Universally quantified subformulas `∀ x̄^j. φ_j`. -/
  quants : List (QuantifiedFormula L)

/-- Conjunction of a list of first-order sentences. -/
def conjSentences {L : Language.{u, v}} (ψs : List L.Sentence) : L.Sentence :=
  ψs.foldr (· ⊓ ·) ⊤

/-- Realization of `conjSentences` is universal conjunction over list membership. -/
theorem realize_conjSentences_iff {L : Language.{u, v}} {M : Type*} [L.Structure M]
    (ψs : List L.Sentence) :
    M ⊨ conjSentences ψs ↔ ∀ ψ ∈ ψs, M ⊨ ψ := by
  induction ψs with
  | nil =>
    simp [conjSentences]
  | cons ψ rest ih =>
    simp only [conjSentences, List.foldr_cons, Sentence.realize_inf, List.mem_cons,
      forall_eq_or_imp]
    exact and_congr_right fun _ ↦ ih

/-- A conjunction of quantifier-free sentences is quantifier-free. -/
theorem conjSentences_isQF {L : Language.{u, v}} {ψs : List L.Sentence}
    (hψs : ∀ ψ ∈ ψs, ψ.IsQF) :
    (conjSentences ψs).IsQF :=
  BoundedFormula.IsQF.foldr_inf hψs

/-- The full input formula `G ∧ ⋀_j ∀ x̄^j. φ_j` encoded as a single `L.Sentence`
(`main.tex:141-143`, Eq. (1)). -/
noncomputable def MBQIProblem.toSentence {L : Language.{u, v}} (P : MBQIProblem L) :
    L.Sentence :=
  P.ground ⊓ conjSentences (P.quants.map QuantifiedFormula.toSentence)

/-- A structure `M` satisfies `P.toSentence` iff it satisfies `G` and every `∀ x̄^j. φ_j`. -/
theorem MBQIProblem.realize_toSentence_iff {L : Language.{u, v}} {M : Type*} [L.Structure M]
    (P : MBQIProblem L) :
    M ⊨ P.toSentence ↔
      M ⊨ P.ground ∧ ∀ q ∈ P.quants, ∀ x : Fin q.arity → M, q.body.Realize x := by
  simp only [toSentence, Sentence.realize_inf, realize_conjSentences_iff, List.mem_map,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    QuantifiedFormula.realize_toSentence_iff]

/-- Extend the ground part `G` of an MBQI problem with a single quantifier-free sentence `ψ`. -/
@[expose]
def MBQIProblem.addGround {L : Language.{u, v}} (P : MBQIProblem L)
    (ψ : L.Sentence) (hψ : ψ.IsQF) : MBQIProblem L where
  ground := P.ground ⊓ ψ
  groundIsQF := P.groundIsQF.inf hψ
  quants := P.quants

/-- The ground sentence of `P.addGround ψ hψ` is `P.ground ⊓ ψ`. -/
@[simp]
theorem MBQIProblem.addGround_ground {L : Language.{u, v}} (P : MBQIProblem L)
    (ψ : L.Sentence) (hψ : ψ.IsQF) :
    (P.addGround ψ hψ).ground = P.ground ⊓ ψ := by
  rfl

/-- `P.addGround ψ hψ` preserves the list of quantified subformulas. -/
@[simp]
theorem MBQIProblem.addGround_quants {L : Language.{u, v}} (P : MBQIProblem L)
    (ψ : L.Sentence) (hψ : ψ.IsQF) :
    (P.addGround ψ hψ).quants = P.quants := by
  rfl

/-- Realization of `P.addGround ψ hψ`'s ground part. -/
theorem MBQIProblem.realize_addGround_iff {L : Language.{u, v}} {M : Type*} [L.Structure M]
    (P : MBQIProblem L) (ψ : L.Sentence) (hψ : ψ.IsQF) :
    M ⊨ (P.addGround ψ hψ).ground ↔ M ⊨ P.ground ∧ M ⊨ ψ := by
  simp [addGround]

/-- Extend the ground part `G` with a batch of quantifier-free sentences `ψs`
(used per iteration in Algorithm 1, `main.tex:210`, `228-229`). -/
def MBQIProblem.extendGround {L : Language.{u, v}} (P : MBQIProblem L)
    (ψs : List L.Sentence) (hψs : ∀ ψ ∈ ψs, ψ.IsQF) : MBQIProblem L :=
  P.addGround (conjSentences ψs) (conjSentences_isQF hψs)

/-- `P.extendGround ψs hψs` preserves the list of quantified subformulas. -/
@[simp]
theorem MBQIProblem.extendGround_quants {L : Language.{u, v}} (P : MBQIProblem L)
    (ψs : List L.Sentence) (hψs : ∀ ψ ∈ ψs, ψ.IsQF) :
    (P.extendGround ψs hψs).quants = P.quants := by
  rfl

/-- Realization of `P.extendGround ψs hψs`'s ground part. -/
theorem MBQIProblem.realize_extendGround_iff {L : Language.{u, v}} {M : Type*} [L.Structure M]
    (P : MBQIProblem L) (ψs : List L.Sentence) (hψs : ∀ ψ ∈ ψs, ψ.IsQF) :
    M ⊨ (P.extendGround ψs hψs).ground ↔ M ⊨ P.ground ∧ ∀ ψ ∈ ψs, M ⊨ ψ := by
  rw [extendGround, realize_addGround_iff, realize_conjSentences_iff]

/-- Extend the ground part `G` by a single ground instantiation `φ_j[x̄^j ↦ t̄]`
(`main.tex:163-165`, `210`). -/
def MBQIProblem.addInstantiation {L : Language.{u, v}} (P : MBQIProblem L)
    (q : QuantifiedFormula L) (ts : Fin q.arity → L.Term Empty) : MBQIProblem L :=
  P.addGround (q.instantiate ts) (q.instantiate_isQF ts)

/-- `P.addInstantiation q ts` preserves the quantified subformulas. -/
@[simp]
theorem MBQIProblem.addInstantiation_quants {L : Language.{u, v}} (P : MBQIProblem L)
    (q : QuantifiedFormula L) (ts : Fin q.arity → L.Term Empty) :
    (P.addInstantiation q ts).quants = P.quants := by
  rfl

/-- Realization of `(P.addInstantiation q ts).ground`. -/
theorem MBQIProblem.realize_addInstantiation_ground_iff {L : Language.{u, v}} {M : Type*}
    [L.Structure M] (P : MBQIProblem L) (q : QuantifiedFormula L)
    (ts : Fin q.arity → L.Term Empty) :
    M ⊨ (P.addInstantiation q ts).ground ↔ M ⊨ P.ground ∧ M ⊨ q.instantiate ts :=
  P.realize_addGround_iff (q.instantiate ts) (q.instantiate_isQF ts)

/-- Syntactic depth of a first-order term: variables and 0-ary constants have depth `0`,
and `n`-ary applications (`n ≥ 1`) have depth `max_i depth(t_i) + 1` (`main.tex:274`). -/
def termDepth {L : Language.{u, v}} {α : Type*} : L.Term α → ℕ
  | .var _ => 0
  | .func (l := 0) _ _ => 0
  | .func (l := _ + 1) _ ts => (Finset.univ.sup (fun i ↦ termDepth (ts i))) + 1

/-- Depth of a variable is `0`. -/
@[simp]
theorem termDepth_var {L : Language.{u, v}} {α : Type*} (a : α) :
    termDepth (L := L) (.var a) = 0 := by
  rfl

/-- Depth of a 0-ary constant term is `0`. -/
@[simp]
theorem termDepth_const {L : Language.{u, v}} {α : Type*} (c : L.Constants)
    (ts : Fin 0 → L.Term α) :
    termDepth (.func c ts) = 0 := by
  rfl

/-- Depth of any proper subterm is strictly smaller than the depth of a non-nullary
application. -/
theorem termDepth_lt_func {L : Language.{u, v}} {α : Type*} {n : ℕ}
    (f : L.Functions (n + 1)) (ts : Fin (n + 1) → L.Term α) (i : Fin (n + 1)) :
    termDepth (ts i) < termDepth (.func f ts) := by
  simp only [termDepth]
  exact Nat.lt_succ_of_le (Finset.le_sup (f := fun j ↦ termDepth (ts j)) (Finset.mem_univ i))

/-! ### Arithmetic with Uninterpreted Functions Language (`arithUFLanguage`) -/

/-- Function symbols for (non-)linear arithmetic combined with uninterpreted functions
(`main.tex:113-114`, `402-439`): theory constants `const c`, `n`-ary addition `add` and
multiplication `mul` (arity `n + 2 ≥ 2`), binary subtraction `sub`, and uninterpreted
functions `uf f`. -/
inductive ArithUFFunc (C : Type u) (UF : ℕ → Type v) : ℕ → Type (max u v)
  /-- Theory constant / numeral symbol. -/
  | const : C → ArithUFFunc C UF 0
  /-- `(n + 2)`-ary addition `t_1 + ⋯ + t_{n+2}`. -/
  | add (n : ℕ) : ArithUFFunc C UF (n + 2)
  /-- Binary subtraction `t_1 - t_2`. -/
  | sub : ArithUFFunc C UF 2
  /-- `(n + 2)`-ary multiplication `t_1 * ⋯ * t_{n+2}`. -/
  | mul (n : ℕ) : ArithUFFunc C UF (n + 2)
  /-- Uninterpreted function symbol of arity `n` (constants when `n = 0`). -/
  | uf {n : ℕ} : UF n → ArithUFFunc C UF n

/-- Decidable equality on `ArithUFFunc` when constants and uninterpreted function symbols have
decidable equality. -/
instance instDecidableEqArithUFFunc {C : Type u} {UF : ℕ → Type v} [DecidableEq C]
    [∀ n, DecidableEq (UF n)] {n : ℕ} : DecidableEq (ArithUFFunc C UF n) := fun a b ↦
  match n, a, b with
  | 0, .const c₁, .const c₂ =>
    if h : c₁ = c₂ then isTrue (h ▸ rfl) else isFalse fun hEq ↦ h (by cases hEq; rfl)
  | _ + 2, .add _, .add _ => isTrue rfl
  | 2, .sub, .sub => isTrue rfl
  | _ + 2, .mul _, .mul _ => isTrue rfl
  | _, .uf f₁, .uf f₂ =>
    if h : f₁ = f₂ then isTrue (h ▸ rfl) else isFalse fun hEq ↦ h (by cases hEq; rfl)
  | 0, .const _, .uf _ => isFalse fun h ↦ by cases h
  | 0, .uf _, .const _ => isFalse fun h ↦ by cases h
  | 2, .add 0, .sub => isFalse fun h ↦ by cases h
  | _ + 2, .add _, .mul _ => isFalse fun h ↦ by cases h
  | _ + 2, .add _, .uf _ => isFalse fun h ↦ by cases h
  | 2, .sub, .add 0 => isFalse fun h ↦ by cases h
  | 2, .sub, .mul 0 => isFalse fun h ↦ by cases h
  | 2, .sub, .uf _ => isFalse fun h ↦ by cases h
  | _ + 2, .mul _, .add _ => isFalse fun h ↦ by cases h
  | 2, .mul 0, .sub => isFalse fun h ↦ by cases h
  | _ + 2, .mul _, .uf _ => isFalse fun h ↦ by cases h
  | _ + 2, .uf _, .add _ => isFalse fun h ↦ by cases h
  | 2, .uf _, .sub => isFalse fun h ↦ by cases h
  | _ + 2, .uf _, .mul _ => isFalse fun h ↦ by cases h

/-- Relation symbols for arithmetic combined with uninterpreted predicates:
`≤`, `<`, and uninterpreted predicates `up p` (`main.tex:375-376`, `425`, `435-437`). -/
inductive ArithUFRel (UP : ℕ → Type w) : ℕ → Type w
  /-- Arithmetic inequality `t_1 ≤ t_2`. -/
  | le : ArithUFRel UP 2
  /-- Strict arithmetic inequality `t_1 < t_2`. -/
  | lt : ArithUFRel UP 2
  /-- Uninterpreted predicate symbol of arity `n`. -/
  | up {n : ℕ} : UP n → ArithUFRel UP n

/-- Decidable equality on `ArithUFRel` when uninterpreted predicate symbols have decidable
equality. -/
instance instDecidableEqArithUFRel {UP : ℕ → Type w} [∀ n, DecidableEq (UP n)] {n : ℕ} :
    DecidableEq (ArithUFRel UP n) := fun a b ↦
  match n, a, b with
  | 2, .le, .le => isTrue rfl
  | 2, .lt, .lt => isTrue rfl
  | _, .up p₁, .up p₂ =>
    if h : p₁ = p₂ then isTrue (h ▸ rfl) else isFalse fun hEq ↦ h (by cases hEq; rfl)
  | 2, .le, .lt => isFalse fun h ↦ by cases h
  | 2, .le, .up _ => isFalse fun h ↦ by cases h
  | 2, .lt, .le => isFalse fun h ↦ by cases h
  | 2, .lt, .up _ => isFalse fun h ↦ by cases h
  | 2, .up _, .le => isFalse fun h ↦ by cases h
  | 2, .up _, .lt => isFalse fun h ↦ by cases h

/-- The first-order language of arithmetic with constant symbols `C`, uninterpreted function
symbols `UF`, and uninterpreted predicate symbols `UP`. -/
abbrev arithUFLanguage (C : Type u) (UF : ℕ → Type v) (UP : ℕ → Type w) :
    Language.{max u v, w} where
  Functions := ArithUFFunc C UF
  Relations := ArithUFRel UP

/-- A fixed-sort SMT interpretation over an ordered commutative ring `K`, interpreting the
arithmetic symbols standardly and assigning interpretations to every symbol in `UF` and `UP`
(`main.tex:113-114`, `145-147`). -/
@[ext]
structure ArithUFModel (K : Type*) (UF : ℕ → Type v) (UP : ℕ → Type w) where
  /-- Interpretation of each `n`-ary uninterpreted function symbol. -/
  funInterp : ∀ {n : ℕ}, UF n → (Fin n → K) → K
  /-- Interpretation of each `n`-ary uninterpreted predicate symbol. -/
  relInterp : ∀ {n : ℕ}, UP n → (Fin n → K) → Prop

/-- The canonical `(arithUFLanguage C UF UP).Structure K` induced by an `ArithUFModel`,
interpreting `const c` via `val : C → K` and arithmetic operations standardly on `K`. -/
@[instance_reducible]
def ArithUFModel.toStructure {K : Type*} [CommRing K] [LinearOrder K]
    {C : Type u} {UF : ℕ → Type v} {UP : ℕ → Type w}
    (val : C → K) (M : ArithUFModel K UF UP) :
    (arithUFLanguage C UF UP).Structure K where
  funMap
    | .const c, _ => val c
    | .add _, xs => ∑ i, xs i
    | .sub, xs => xs 0 - xs 1
    | .mul _, xs => ∏ i, xs i
    | .uf f, xs => M.funInterp f xs
  RelMap
    | .le, xs => xs 0 ≤ xs 1
    | .lt, xs => xs 0 < xs 1
    | .up p, xs => M.relInterp p xs

/-- Term evaluation under an `ArithUFModel`. -/
def ArithUFModel.evalTerm {K : Type*} [CommRing K] [LinearOrder K]
    {C : Type u} {UF : ℕ → Type v} {UP : ℕ → Type w} {α : Type*}
    (val : C → K) (M : ArithUFModel K UF UP) (env : α → K)
    (t : (arithUFLanguage C UF UP).Term α) : K :=
  @Term.realize (arithUFLanguage C UF UP) K (M.toStructure val) α env t

/-- Ground term evaluation `t^M` under an `ArithUFModel` (`main.tex:159`, `287`). -/
def ArithUFModel.evalGround {K : Type*} [CommRing K] [LinearOrder K]
    {C : Type u} {UF : ℕ → Type v} {UP : ℕ → Type w}
    (val : C → K) (M : ArithUFModel K UF UP)
    (t : (arithUFLanguage C UF UP).Term Empty) : K :=
  M.evalTerm val Empty.elim t

/-- Formula realization under an `ArithUFModel`. -/
def ArithUFModel.RealizeFormula {K : Type*} [CommRing K] [LinearOrder K]
    {C : Type u} {UF : ℕ → Type v} {UP : ℕ → Type w} {α : Type*}
    (val : C → K) (M : ArithUFModel K UF UP)
    (φ : (arithUFLanguage C UF UP).Formula α) (env : α → K) : Prop :=
  @Formula.Realize (arithUFLanguage C UF UP) K (M.toStructure val) α φ env

/-- Sentence realization under an `ArithUFModel`. -/
def ArithUFModel.RealizeSentence {K : Type*} [CommRing K] [LinearOrder K]
    {C : Type u} {UF : ℕ → Type v} {UP : ℕ → Type w}
    (val : C → K) (M : ArithUFModel K UF UP)
    (φ : (arithUFLanguage C UF UP).Sentence) : Prop :=
  @Sentence.Realize (arithUFLanguage C UF UP) K (M.toStructure val) φ

/-- Theory constant term `c`. -/
@[expose]
def constTerm {C : Type u} {UF : ℕ → Type v} {UP : ℕ → Type w} {α : Type*}
    (c : C) : (arithUFLanguage C UF UP).Term α :=
  Term.func (.const c) Fin.elim0

/-- Binary addition term `t₁ + t₂`. -/
@[expose]
def addTerm₂ {C : Type u} {UF : ℕ → Type v} {UP : ℕ → Type w} {α : Type*}
    (t₁ t₂ : (arithUFLanguage C UF UP).Term α) : (arithUFLanguage C UF UP).Term α :=
  Term.func (.add 0) ![t₁, t₂]

/-- Binary subtraction term `t₁ - t₂`. -/
@[expose]
def subTerm {C : Type u} {UF : ℕ → Type v} {UP : ℕ → Type w} {α : Type*}
    (t₁ t₂ : (arithUFLanguage C UF UP).Term α) : (arithUFLanguage C UF UP).Term α :=
  Term.func .sub ![t₁, t₂]

/-- Binary multiplication term `t₁ * t₂`. -/
@[expose]
def mulTerm₂ {C : Type u} {UF : ℕ → Type v} {UP : ℕ → Type w} {α : Type*}
    (t₁ t₂ : (arithUFLanguage C UF UP).Term α) : (arithUFLanguage C UF UP).Term α :=
  Term.func (.mul 0) ![t₁, t₂]

/-- Uninterpreted function application `f(t₁, …, tₙ)`. -/
@[expose]
def ufTerm {C : Type u} {UF : ℕ → Type v} {UP : ℕ → Type w} {α : Type*} {n : ℕ}
    (f : UF n) (ts : Fin n → (arithUFLanguage C UF UP).Term α) :
    (arithUFLanguage C UF UP).Term α :=
  Term.func (.uf f) ts

/-- Atomic inequality formula `t₁ ≤ t₂`. -/
@[expose]
def leFormula {C : Type u} {UF : ℕ → Type v} {UP : ℕ → Type w} {α : Type*}
    (t₁ t₂ : (arithUFLanguage C UF UP).Term α) : (arithUFLanguage C UF UP).Formula α :=
  Relations.formula (L := arithUFLanguage C UF UP) .le ![t₁, t₂]

/-- Atomic strict inequality formula `t₁ < t₂`. -/
@[expose]
def ltFormula {C : Type u} {UF : ℕ → Type v} {UP : ℕ → Type w} {α : Type*}
    (t₁ t₂ : (arithUFLanguage C UF UP).Term α) : (arithUFLanguage C UF UP).Formula α :=
  Relations.formula (L := arithUFLanguage C UF UP) .lt ![t₁, t₂]

/-- Atomic inequality formula `t₁ ≥ t₂`, encoded as `t₂ ≤ t₁`. -/
@[expose]
def geFormula {C : Type u} {UF : ℕ → Type v} {UP : ℕ → Type w} {α : Type*}
    (t₁ t₂ : (arithUFLanguage C UF UP).Term α) : (arithUFLanguage C UF UP).Formula α :=
  leFormula t₂ t₁

/-- Atomic strict inequality formula `t₁ > t₂`, encoded as `t₂ < t₁`. -/
@[expose]
def gtFormula {C : Type u} {UF : ℕ → Type v} {UP : ℕ → Type w} {α : Type*}
    (t₁ t₂ : (arithUFLanguage C UF UP).Term α) : (arithUFLanguage C UF UP).Formula α :=
  ltFormula t₂ t₁

/-- Atomic uninterpreted predicate formula `p(t₁, …, tₙ)`. -/
@[expose]
def upFormula {C : Type u} {UF : ℕ → Type v} {UP : ℕ → Type w} {α : Type*} {n : ℕ}
    (p : UP n) (ts : Fin n → (arithUFLanguage C UF UP).Term α) :
    (arithUFLanguage C UF UP).Formula α :=
  Relations.formula (L := arithUFLanguage C UF UP) (.up p) ts

/-- `leFormula` is quantifier-free. -/
theorem leFormula_isQF {C : Type u} {UF : ℕ → Type v} {UP : ℕ → Type w} {α : Type*}
    (t₁ t₂ : (arithUFLanguage C UF UP).Term α) : (leFormula t₁ t₂).IsQF := by
  unfold leFormula Relations.formula
  exact BoundedFormula.IsQF.of_isAtomic (.rel _ _)

/-- `ltFormula` is quantifier-free. -/
theorem ltFormula_isQF {C : Type u} {UF : ℕ → Type v} {UP : ℕ → Type w} {α : Type*}
    (t₁ t₂ : (arithUFLanguage C UF UP).Term α) : (ltFormula t₁ t₂).IsQF := by
  unfold ltFormula Relations.formula
  exact BoundedFormula.IsQF.of_isAtomic (.rel _ _)

/-- `geFormula` is quantifier-free. -/
theorem geFormula_isQF {C : Type u} {UF : ℕ → Type v} {UP : ℕ → Type w} {α : Type*}
    (t₁ t₂ : (arithUFLanguage C UF UP).Term α) : (geFormula t₁ t₂).IsQF :=
  leFormula_isQF t₂ t₁

/-- `gtFormula` is quantifier-free. -/
theorem gtFormula_isQF {C : Type u} {UF : ℕ → Type v} {UP : ℕ → Type w} {α : Type*}
    (t₁ t₂ : (arithUFLanguage C UF UP).Term α) : (gtFormula t₁ t₂).IsQF :=
  ltFormula_isQF t₂ t₁

/-- `upFormula` is quantifier-free. -/
theorem upFormula_isQF {C : Type u} {UF : ℕ → Type v} {UP : ℕ → Type w} {α : Type*} {n : ℕ}
    (p : UP n) (ts : Fin n → (arithUFLanguage C UF UP).Term α) : (upFormula p ts).IsQF := by
  unfold upFormula Relations.formula
  exact BoundedFormula.IsQF.of_isAtomic (.rel _ _)

section ArithUFEval

variable {K : Type*} [CommRing K] [LinearOrder K]
variable {C : Type u} {UF : ℕ → Type v} {UP : ℕ → Type w} {α : Type*}
variable (val : C → K) (M : ArithUFModel K UF UP) (env : α → K)

/-- Evaluation of a variable term under an `ArithUFModel`. -/
@[simp]
theorem evalTerm_var (a : α) :
    M.evalTerm val env (.var a : (arithUFLanguage C UF UP).Term α) = env a := by
  rfl

/-- Evaluation of a constant term under an `ArithUFModel`. -/
@[simp]
theorem evalTerm_const (c : C) :
    M.evalTerm val env (constTerm (UF := UF) (UP := UP) c) = val c := by
  rfl

/-- Evaluation of a binary sum term under an `ArithUFModel`. -/
@[simp]
theorem evalTerm_add₂ (t₁ t₂ : (arithUFLanguage C UF UP).Term α) :
    M.evalTerm val env (addTerm₂ t₁ t₂) =
      M.evalTerm val env t₁ + M.evalTerm val env t₂ := by
  let _ : (arithUFLanguage C UF UP).Structure K := M.toStructure val
  change (∑ i : Fin 2, (![t₁, t₂] i).realize env) = _
  simp [Fin.sum_univ_two, ArithUFModel.evalTerm]

/-- Evaluation of a subtraction term under an `ArithUFModel`. -/
@[simp]
theorem evalTerm_sub (t₁ t₂ : (arithUFLanguage C UF UP).Term α) :
    M.evalTerm val env (subTerm t₁ t₂) =
      M.evalTerm val env t₁ - M.evalTerm val env t₂ := by
  rfl

/-- Evaluation of a binary product term under an `ArithUFModel`. -/
@[simp]
theorem evalTerm_mul₂ (t₁ t₂ : (arithUFLanguage C UF UP).Term α) :
    M.evalTerm val env (mulTerm₂ t₁ t₂) =
      M.evalTerm val env t₁ * M.evalTerm val env t₂ := by
  let _ : (arithUFLanguage C UF UP).Structure K := M.toStructure val
  change (∏ i : Fin 2, (![t₁, t₂] i).realize env) = _
  simp [Fin.prod_univ_two, ArithUFModel.evalTerm]

/-- Evaluation of an uninterpreted function application under an `ArithUFModel`. -/
@[simp]
theorem evalTerm_uf {n : ℕ} (f : UF n) (ts : Fin n → (arithUFLanguage C UF UP).Term α) :
    M.evalTerm val env (ufTerm f ts) =
      M.funInterp f (fun i ↦ M.evalTerm val env (ts i)) := by
  rfl

/-- Realization of an equality formula under an `ArithUFModel`. -/
@[simp]
theorem realizeFormula_equal (t₁ t₂ : (arithUFLanguage C UF UP).Term α) :
    M.RealizeFormula val (t₁.equal t₂) env ↔
      M.evalTerm val env t₁ = M.evalTerm val env t₂ := by
  let _ : (arithUFLanguage C UF UP).Structure K := M.toStructure val
  exact Formula.realize_equal

/-- Realization of a `≤` formula under an `ArithUFModel`. -/
@[simp]
theorem realizeFormula_le (t₁ t₂ : (arithUFLanguage C UF UP).Term α) :
    M.RealizeFormula val (leFormula t₁ t₂) env ↔
      M.evalTerm val env t₁ ≤ M.evalTerm val env t₂ := by
  let _ : (arithUFLanguage C UF UP).Structure K := M.toStructure val
  exact Formula.realize_rel

/-- Realization of a `<` formula under an `ArithUFModel`. -/
@[simp]
theorem realizeFormula_lt (t₁ t₂ : (arithUFLanguage C UF UP).Term α) :
    M.RealizeFormula val (ltFormula t₁ t₂) env ↔
      M.evalTerm val env t₁ < M.evalTerm val env t₂ := by
  let _ : (arithUFLanguage C UF UP).Structure K := M.toStructure val
  exact Formula.realize_rel

/-- Realization of a `≥` formula under an `ArithUFModel`. -/
@[simp]
theorem realizeFormula_ge (t₁ t₂ : (arithUFLanguage C UF UP).Term α) :
    M.RealizeFormula val (geFormula t₁ t₂) env ↔
      M.evalTerm val env t₁ ≥ M.evalTerm val env t₂ :=
  realizeFormula_le val M env t₂ t₁

/-- Realization of a `>` formula under an `ArithUFModel`. -/
@[simp]
theorem realizeFormula_gt (t₁ t₂ : (arithUFLanguage C UF UP).Term α) :
    M.RealizeFormula val (gtFormula t₁ t₂) env ↔
      M.evalTerm val env t₁ > M.evalTerm val env t₂ :=
  realizeFormula_lt val M env t₂ t₁

/-- Realization of an uninterpreted predicate formula under an `ArithUFModel`. -/
@[simp]
theorem realizeFormula_up {n : ℕ} (p : UP n)
    (ts : Fin n → (arithUFLanguage C UF UP).Term α) :
    M.RealizeFormula val (upFormula p ts) env ↔
      M.relInterp p (fun i ↦ M.evalTerm val env (ts i)) := by
  let _ : (arithUFLanguage C UF UP).Structure K := M.toStructure val
  exact Formula.realize_rel

/-- Realization of `φ ⊓ ψ` under an `ArithUFModel`. -/
@[simp]
theorem realizeFormula_inf (φ ψ : (arithUFLanguage C UF UP).Formula α) :
    M.RealizeFormula val (φ ⊓ ψ) env ↔
      M.RealizeFormula val φ env ∧ M.RealizeFormula val ψ env := by
  let _ : (arithUFLanguage C UF UP).Structure K := M.toStructure val
  exact Formula.realize_inf

/-- Realization of `φ ⊔ ψ` under an `ArithUFModel`. -/
@[simp]
theorem realizeFormula_sup (φ ψ : (arithUFLanguage C UF UP).Formula α) :
    M.RealizeFormula val (φ ⊔ ψ) env ↔
      M.RealizeFormula val φ env ∨ M.RealizeFormula val ψ env := by
  let _ : (arithUFLanguage C UF UP).Structure K := M.toStructure val
  exact Formula.realize_sup

/-- Realization of `φ.imp ψ` under an `ArithUFModel`. -/
@[simp]
theorem realizeFormula_imp (φ ψ : (arithUFLanguage C UF UP).Formula α) :
    M.RealizeFormula val (φ.imp ψ) env ↔
      (M.RealizeFormula val φ env → M.RealizeFormula val ψ env) := by
  let _ : (arithUFLanguage C UF UP).Structure K := M.toStructure val
  exact Formula.realize_imp

/-- Realization of `∼ φ` under an `ArithUFModel`. -/
@[simp]
theorem realizeFormula_not (φ : (arithUFLanguage C UF UP).Formula α) :
    M.RealizeFormula val (∼ φ) env ↔ ¬ M.RealizeFormula val φ env := by
  let _ : (arithUFLanguage C UF UP).Structure K := M.toStructure val
  exact Formula.realize_not

/-- Realization of `⊤` under an `ArithUFModel`. -/
@[simp]
theorem realizeFormula_top :
    M.RealizeFormula val (⊤ : (arithUFLanguage C UF UP).Formula α) env := by
  let _ : (arithUFLanguage C UF UP).Structure K := M.toStructure val
  exact Cslib.Logic.FO.formula_realize_top

/-- Realization of `⊥` under an `ArithUFModel`. -/
@[simp]
theorem realizeFormula_bot :
    ¬ M.RealizeFormula val (⊥ : (arithUFLanguage C UF UP).Formula α) env := by
  let _ : (arithUFLanguage C UF UP).Structure K := M.toStructure val
  exact Formula.realize_bot.mp

/-- Evaluation of a ground constant term under an `ArithUFModel`. -/
@[simp]
theorem evalGround_const (c : C) :
    M.evalGround val (constTerm (UF := UF) (UP := UP) c) = val c := by
  rfl

/-- Ground term evaluation equals `evalTerm` under `Empty.elim`. -/
theorem evalGround_eq_evalTerm (t : (arithUFLanguage C UF UP).Term Empty) :
    M.evalGround val t = M.evalTerm val Empty.elim t := by
  rfl

/-- Ground term evaluation matches `FirstOrder.Language.Term.realize` in `M.toStructure val`. -/
theorem evalGround_eq (t : (arithUFLanguage C UF UP).Term Empty) :
    M.evalGround val t =
      @Term.realize (arithUFLanguage C UF UP) K (M.toStructure val) Empty Empty.elim t := by
  rfl

/-- `ArithUFModel.RealizeSentence` matches `FirstOrder.Language.Sentence.Realize` in
`M.toStructure val`. -/
theorem realizeSentence_iff (φ : (arithUFLanguage C UF UP).Sentence) :
    M.RealizeSentence val φ ↔
      @Sentence.Realize (arithUFLanguage C UF UP) K (M.toStructure val) φ := by
  rfl

/-- `ArithUFModel.RealizeFormula` matches `FirstOrder.Language.Formula.Realize` in
`M.toStructure val`. -/
theorem realizeFormula_iff (φ : (arithUFLanguage C UF UP).Formula α) :
    M.RealizeFormula val φ env ↔
      @Formula.Realize (arithUFLanguage C UF UP) K (M.toStructure val) α φ env := by
  rfl

/-- Realization of a sentence coincides with realization as an `Empty`-variable formula. -/
theorem realizeSentence_iff_realizeFormula (φ : (arithUFLanguage C UF UP).Sentence) :
    M.RealizeSentence val φ ↔ M.RealizeFormula val φ Empty.elim := by
  have hdef : (default : Empty → K) = Empty.elim := funext fun e ↦ e.elim
  unfold ArithUFModel.RealizeSentence ArithUFModel.RealizeFormula Sentence.Realize
  rw [hdef]

/-- Realization of an `MBQIProblem` under an `ArithUFModel`. -/
theorem realizeProblem_iff (P : MBQIProblem (arithUFLanguage C UF UP)) :
    M.RealizeSentence val P.toSentence ↔
      M.RealizeSentence val P.ground ∧
        ∀ q ∈ P.quants, ∀ x : Fin q.arity → K, M.RealizeFormula val q.body x := by
  let _ : (arithUFLanguage C UF UP).Structure K := M.toStructure val
  exact P.realize_toSentence_iff

end ArithUFEval

end Papers.arxiv_2506_22584

end
