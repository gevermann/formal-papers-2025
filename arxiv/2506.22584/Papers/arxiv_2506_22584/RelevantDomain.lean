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

public import Papers.arxiv_2506_22584.Defs
public import Mathlib.Logic.Relation

import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.FinCases

/-!
# Section 3.2: Relevant Domain Construction, Properties, and Worked Example

Formalizes Subsection 3.2 of *From MBQI to Enumerative Instantiation and Back*
(Dančo, Hozzová, Janota, `arXiv:2506.22584`, `main.tex:351-485`).

## Main definitions

* `Papers.arxiv_2506_22584.DomainNode`: domain set identifiers `T_{x,j}`, `T_f`, `T_p`,
  `T_{f,i}`, `T_{p,i}`, and `T_u` (`main.tex:372-378`).
* `Papers.arxiv_2506_22584.TStarMode`, `topLevelSymbol`, `termDomainNode`: the top-level
  symbol function `tls(t)` and domain map `T*(t)` (`main.tex:402-421`), supporting both the
  verbatim definition (`.literal`, guarding `g(t_1, …, t_n)` on non-groundness) and the
  repaired definition (`.repaired`, mapping positive-arity uninterpreted applications to `T_g`
  regardless of groundness).
* `Papers.arxiv_2506_22584.problemMergePairs`, `mergeClosure`: the merging rules table
  (`main.tex:428-439`) and its equivalence closure via `Relation.EqvGen` (`main.tex:385-393`).
* `Papers.arxiv_2506_22584.rawRelevantDomain`, `relevantDomain`: the relevant domain
  `U(T_{x,j})` with default constant `0` when empty (`main.tex:393-396`).
* `Papers.arxiv_2506_22584.workedExampleProblem`: the worked example
  `(f(3, a) ≥ 4 + g(b)) ∧ (∀ x, y. f(x, y) < x + g(y)) ∧ (∀ x. g(x) = g(x + 2))`
  (`main.tex:467-485`).

## Main results

* `relevantDomain_nonempty`: `U(T_{x,j})` is always nonempty (`main.tex:396`).
* `mergeClosure_equivalence`, `mergeClosure_eq_of_mem_iff`: order-independence of merging.
* `mergeClosure_mono_addGround`, `rawRelevantDomain_mono_addGround`: monotonicity of merges
  and raw relevant domains under ground instantiation (`main.tex:481-484`).
* `relevantDomain_incomplete_witness`: concrete witness proving relevant domains are not
  complete on their own (`main.tex:368-369`).
* `workedExample_literal_discrepancy`: proves that under the literal `tls`/`T*` rules of
  `main.tex:402-439`, `U(T_{x,1}) = {3}` (omitting `4` and `4 + g(b)`), and adding
  `g(2) = g(4)` does not merge `T_{x,1}` with `T_{y,1}`.
* `workedExample_repaired_domains`, `workedExample_repaired_disjoint`,
  `workedExample_repaired_merged_after_inst`: proves that under `.repaired`, the exact two
  unions and relevant domains `{3, 4, 4 + g(b)}` and `{2, a, b}` of `main.tex:474-479` are
  recovered and merge into one union upon adding `g(2) = g(4)` (`main.tex:483-484`).
-/

public section

namespace Papers.arxiv_2506_22584

open FirstOrder FirstOrder.Language

universe u v w

/-! ### Ground Terms & Subterm Extraction -/

/-- Lift a tuple of `Option β` values indexed by `Fin n` to `Option (Fin n → β)`. -/
def optionTupleFin : ∀ {n : ℕ} {β : Type*}, (Fin n → Option β) → Option (Fin n → β)
  | 0, _, _ => some Fin.elim0
  | _ + 1, _, f =>
    match f 0, optionTupleFin (fun i ↦ f i.succ) with
    | some a, some rest => some (Fin.cons a rest)
    | _, _ => none

/-- Characterization of `optionTupleFin f = some g`. -/
theorem optionTupleFin_eq_some_iff {n : ℕ} {β : Type*}
    (f : Fin n → Option β) (g : Fin n → β) :
    optionTupleFin f = some g ↔ ∀ i : Fin n, f i = some (g i) := by
  induction n with
  | zero =>
    simp only [optionTupleFin, Option.some.injEq]
    constructor
    · intro _ i; exact Fin.elim0 i
    · intro _; funext i; exact Fin.elim0 i
  | succ n ih =>
    simp only [optionTupleFin]
    cases h0 : f 0 with
    | none =>
      simp only [reduceCtorEq, false_iff, not_forall]
      exact ⟨0, by simp [h0]⟩
    | some a =>
      cases hrest : optionTupleFin (fun i : Fin n ↦ f i.succ) with
      | none =>
        simp only [reduceCtorEq, false_iff]
        intro hall
        have hsome : optionTupleFin (fun i : Fin n ↦ f i.succ) =
            some (fun i : Fin n ↦ g i.succ) :=
          (ih _ _).mpr fun i ↦ hall i.succ
        rw [hrest] at hsome
        cases hsome
      | some rest =>
        simp only [Option.some.injEq]
        have hrestSpec := (ih (fun i : Fin n ↦ f i.succ) rest).mp hrest
        constructor
        · intro hEq i
          subst hEq
          refine Fin.cases ?_ ?_ i
          · simp [h0]
          · intro j; simpa using hrestSpec j
        · intro hall
          funext i
          refine Fin.cases ?_ ?_ i
          · have h0' := hall 0
            rw [h0] at h0'
            exact Option.some.inj h0'
          · intro j
            have hj := hall j.succ
            rw [hrestSpec j] at hj
            exact Option.some.inj hj

/-- Decide whether a term `t : L.Term α` is ground (contains no variables), returning the
corresponding closed term `L.Term Empty` if so. -/
def toGround? {L : Language.{u, v}} {α : Type*} : L.Term α → Option (L.Term Empty)
  | .var _ => none
  | .func f ts => (optionTupleFin (fun i ↦ toGround? (ts i))).map (Term.func f)

/-- `toGround? t = some u` iff `t` is the relabeling of the ground term `u` along `Empty.elim`. -/
theorem toGround?_eq_some_iff {L : Language.{u, v}} {α : Type*}
    (t : L.Term α) (u : L.Term Empty) :
    toGround? t = some u ↔ t = u.relabel Empty.elim := by
  induction t generalizing u with
  | var a =>
    cases u with
    | var e => exact Empty.elim e
    | func _ _ => simp [toGround?, Term.relabel]
  | func f ts ih =>
    cases u with
    | var e => exact Empty.elim e
    | func g us =>
      simp only [toGround?, Option.map_eq_some_iff, Term.relabel, Term.func.injEq]
      constructor
      · rintro ⟨us', hopt, h1, h2, h3⟩
        cases h1
        have hfEq : f = g := eq_of_heq h2
        subst hfEq
        have husEq : us' = us := eq_of_heq h3
        subst husEq
        refine ⟨rfl, HEq.rfl, heq_of_eq ?_⟩
        funext i
        exact (ih i (us' i)).mp ((optionTupleFin_eq_some_iff _ _).mp hopt i)
      · rintro ⟨h1, h2, h3⟩
        cases h1
        have hfEq : f = g := eq_of_heq h2
        subst hfEq
        have htsEq : ts = fun i ↦ (us i).relabel Empty.elim := eq_of_heq h3
        subst htsEq
        refine ⟨us, (optionTupleFin_eq_some_iff _ _).mpr fun i ↦ (ih i (us i)).mpr rfl,
          rfl, HEq.rfl, HEq.rfl⟩

/-- Any already-ground term `u : L.Term Empty` satisfies `toGround? u = some u`. -/
@[simp]
theorem toGround?_empty {L : Language.{u, v}} (u : L.Term Empty) :
    toGround? u = some u := by
  rw [toGround?_eq_some_iff]
  have hid : (Empty.elim : Empty → Empty) = id := funext fun e ↦ e.elim
  rw [hid, Term.relabel_id]

/-- Any ground term relabeled into `L.Term α` satisfies `toGround? (u.relabel Empty.elim) = some u`.
-/
@[simp]
theorem toGround?_relabel_empty {L : Language.{u, v}} {α : Type*} (u : L.Term Empty) :
    toGround? (u.relabel (Empty.elim : Empty → α)) = some u :=
  (toGround?_eq_some_iff _ _).mpr rfl

/-- All ground subterms occurring anywhere inside a term `t`. -/
def groundTermsInTerm {L : Language.{u, v}} {α : Type*} :
    L.Term α → List (L.Term Empty)
  | .var _ => []
  | .func (l := n) f ts =>
    let children := (List.finRange n).flatMap fun i ↦ groundTermsInTerm (ts i)
    match toGround? (.func f ts) with
    | some u => u :: children
    | none => children

/-- All ground terms occurring anywhere inside a bounded formula `φ` (`main.tex:377`). -/
def groundTermsInBoundedFormula {L : Language.{u, v}} {α : Type*} :
    ∀ {n : ℕ}, L.BoundedFormula α n → List (L.Term Empty)
  | _, .falsum => []
  | _, .equal t₁ t₂ => groundTermsInTerm t₁ ++ groundTermsInTerm t₂
  | _, .rel (l := l) _ ts => (List.finRange l).flatMap fun i ↦ groundTermsInTerm (ts i)
  | _, .imp φ₁ φ₂ => groundTermsInBoundedFormula φ₁ ++ groundTermsInBoundedFormula φ₂
  | _, .all φ => groundTermsInBoundedFormula φ

/-- All ground terms occurring anywhere in an `MBQIProblem` (`main.tex:377`, `426`). -/
def groundTermsInProblem {L : Language.{u, v}} (P : MBQIProblem L) : List (L.Term Empty) :=
  groundTermsInBoundedFormula P.ground ++
    P.quants.flatMap fun q ↦ groundTermsInBoundedFormula q.body

/-- Ground terms in `P` are preserved when extending the ground part with `ψ`. -/
theorem groundTermsInProblem_subset_addGround {L : Language.{u, v}} (P : MBQIProblem L)
    (ψ : L.Sentence) (hψ : ψ.IsQF) {u : L.Term Empty}
    (hu : u ∈ groundTermsInProblem P) :
    u ∈ groundTermsInProblem (P.addGround ψ hψ) := by
  simp only [groundTermsInProblem, MBQIProblem.addGround_ground, MBQIProblem.addGround_quants,
    List.mem_append] at hu ⊢
  rcases hu with hG | hQ
  · left
    change u ∈ groundTermsInBoundedFormula ((P.ground.imp ψ.not).not)
    simp only [groundTermsInBoundedFormula, List.mem_append]
    exact Or.inl (Or.inl hG)
  · exact Or.inr hQ

/-! ### Domain Nodes, `tls`, `T*`, and Merging Rules (`main.tex:372-439`) -/

/-- Domain set identifiers initialized before merging (`main.tex:372-378`):
`T_{x,j}`, `T_f`, `T_p`, `T_{f,i}`, `T_{p,i}`, and `T_u`. -/
inductive DomainNode (C : Type u) (UF : ℕ → Type v) (UP : ℕ → Type w)
  /-- Relevant domain `T_{x, j}` for variable `x` in subformula `j`. -/
  | var (j : ℕ) (x : ℕ)
  /-- Relevant image `T_f` for uninterpreted function symbol `f`. -/
  | fnRes {n : ℕ} (f : UF n)
  /-- Relevant image `T_p` for uninterpreted predicate symbol `p`. -/
  | predRes {n : ℕ} (p : UP n)
  /-- Argument domain `T_{f, i}` (`1 ≤ i ≤ n`, 0-indexed `i : Fin n`) for `f`. -/
  | fnArg {n : ℕ} (f : UF n) (i : Fin n)
  /-- Argument domain `T_{p, i}` (`1 ≤ i ≤ n`, 0-indexed `i : Fin n`) for `p`. -/
  | predArg {n : ℕ} (p : UP n) (i : Fin n)
  /-- Ground-term domain `T_u = {u}` for a ground term `u`. -/
  | ground (u : (arithUFLanguage C UF UP).Term Empty)

/-- Top-level symbol values returned by `tls(t)` (`main.tex:402-412`). -/
inductive TopLevelSymbol (C : Type u) (UF : ℕ → Type v) (UP : ℕ → Type w)
  /-- A ground term `u`. -/
  | ground (u : (arithUFLanguage C UF UP).Term Empty)
  /-- A quantified variable `x^j` in subformula `j`. -/
  | var (j : ℕ) (x : ℕ)
  /-- An uninterpreted function symbol `g`. -/
  | uf {n : ℕ} (g : UF n)

/-- Interpretation mode for `tls` / `T*` on positive-arity ground uninterpreted function
applications `g(t_1, …, t_n)` (`n ≥ 1`):
* `literal` follows `main.tex:402-421` verbatim (every ground term `u` maps to `T_u`);
* `repaired` maps positive-arity uninterpreted applications `g(t_1, …, t_n)` (`n ≥ 1`) to `T_g`
  even when ground, matching the worked example computation in `main.tex:467-485`. -/
inductive TStarMode
  /-- Verbatim rules of `main.tex:402-421`. -/
  | literal
  /-- Repaired rules removing the non-ground guard on positive-arity uninterpreted applications. -/
  | repaired
  deriving DecidableEq

/-- Top-level symbol `tls(t)` (`main.tex:402-412`), parameterized by `mode : TStarMode` and a
variable locator `varIdx : α → Option (ℕ × ℕ)` (returning `none` for ground sentences and
`some (j, x)` for variable `x` in subformula `j`). -/
def topLevelSymbol {C : Type u} {UF : ℕ → Type v} {UP : ℕ → Type w} {α : Type*}
    (mode : TStarMode) (varIdx : α → Option (ℕ × ℕ)) :
    (arithUFLanguage C UF UP).Term α → TopLevelSymbol C UF UP
  | .var a =>
    match varIdx a with
    | some (j, x) => .var j x
    | none => .var 0 0
  | .func (.const c) _ => .ground (constTerm c)
  | .func (.uf (n := 0) g) _ => .ground (Term.func (.uf g) Fin.elim0)
  | .func (.uf (n := _ + 1) g) ts =>
    match mode with
    | .literal =>
      match toGround? (L := arithUFLanguage C UF UP)
          (.func (ArithUFFunc.uf g) ts) with
      | some u => .ground u
      | none => .uf g
    | .repaired => .uf g
  | .func (.add n) ts =>
    match toGround? (L := arithUFLanguage C UF UP)
        (.func (ArithUFFunc.add n) ts) with
    | some u => .ground u
    | none => topLevelSymbol mode varIdx (ts 0)
  | .func .sub ts =>
    match toGround? (L := arithUFLanguage C UF UP)
        (.func ArithUFFunc.sub ts) with
    | some u => .ground u
    | none => topLevelSymbol mode varIdx (ts 0)
  | .func (.mul n) ts =>
    match toGround? (L := arithUFLanguage C UF UP)
        (.func (ArithUFFunc.mul n) ts) with
    | some u => .ground u
    | none => topLevelSymbol mode varIdx (ts 0)

/-- The domain map `T*(t)` mapping each term `t` to its `DomainNode` based on `tls(t)`
(`main.tex:414-421`). -/
def termDomainNode {C : Type u} {UF : ℕ → Type v} {UP : ℕ → Type w} {α : Type*}
    (mode : TStarMode) (varIdx : α → Option (ℕ × ℕ))
    (t : (arithUFLanguage C UF UP).Term α) : DomainNode C UF UP :=
  match topLevelSymbol mode varIdx t with
  | .ground u => .ground u
  | .var j x => .var j x
  | .uf f => .fnRes f

/-- Direct `merge(T₁, T₂)` pairs generated by all subterm occurrences inside a term `t`
according to the first four rows of the table in `main.tex:428-439`:
* `f(t_1, …, t_n)`: `merge(T_{f,i}, T*(t_i))` for `1 ≤ i ≤ n`
* `t_1 + ⋯ + t_n`: `merge(T*(t_1), T*(t_i))` for `2 ≤ i ≤ n`
* `t_1 - t_2`: `merge(T*(t_1), T*(t_2))`
* `t_1 * ⋯ * t_n`: `merge(T*(t_1), T*(t_i))` for `2 ≤ i ≤ n`. -/
def termMergePairs {C : Type u} {UF : ℕ → Type v} {UP : ℕ → Type w} {α : Type*}
    (mode : TStarMode) (varIdx : α → Option (ℕ × ℕ)) :
    (arithUFLanguage C UF UP).Term α → List (DomainNode C UF UP × DomainNode C UF UP)
  | .var _ => []
  | .func (.const _) _ => []
  | .func (.uf (n := n) f) ts =>
    let here := (List.finRange n).map fun i ↦
      (DomainNode.fnArg f i, termDomainNode mode varIdx (ts i))
    let children := (List.finRange n).flatMap fun i ↦ termMergePairs mode varIdx (ts i)
    here ++ children
  | .func (.add n) ts =>
    let here := (List.finRange (n + 1)).map fun i ↦
      (termDomainNode mode varIdx (ts 0), termDomainNode mode varIdx (ts i.succ))
    let children := (List.finRange (n + 2)).flatMap fun i ↦ termMergePairs mode varIdx (ts i)
    here ++ children
  | .func .sub ts =>
    let here := [(termDomainNode mode varIdx (ts 0), termDomainNode mode varIdx (ts 1))]
    let children := termMergePairs mode varIdx (ts 0) ++ termMergePairs mode varIdx (ts 1)
    here ++ children
  | .func (.mul n) ts =>
    let here := (List.finRange (n + 1)).map fun i ↦
      (termDomainNode mode varIdx (ts 0), termDomainNode mode varIdx (ts i.succ))
    let children := (List.finRange (n + 2)).flatMap fun i ↦ termMergePairs mode varIdx (ts i)
    here ++ children

/-- Direct `merge(T₁, T₂)` pairs generated by all term and atomic-formula occurrences inside a
bounded formula `φ` (`main.tex:428-439`), covering `=`, `≤`, `<`, and uninterpreted predicates
`p(t_1, …, t_n)`. -/
def boundedFormulaMergePairs {C : Type u} {UF : ℕ → Type v} {UP : ℕ → Type w} {α : Type*}
    (mode : TStarMode) (varIdx : α → Option (ℕ × ℕ)) :
    ∀ {m : ℕ}, (arithUFLanguage C UF UP).BoundedFormula α m →
      List (DomainNode C UF UP × DomainNode C UF UP)
  | _, .falsum => []
  | _, .equal t₁ t₂ =>
    let liftIdx : α ⊕ Fin _ → Option (ℕ × ℕ) := Sum.elim varIdx (fun _ ↦ none)
    (termDomainNode mode liftIdx t₁, termDomainNode mode liftIdx t₂) ::
      (termMergePairs mode liftIdx t₁ ++ termMergePairs mode liftIdx t₂)
  | _, .rel (l := l) r ts =>
    let liftIdx : α ⊕ Fin _ → Option (ℕ × ℕ) := Sum.elim varIdx (fun _ ↦ none)
    let here :=
      match r, ts with
      | .le, ts => [(termDomainNode mode liftIdx (ts 0), termDomainNode mode liftIdx (ts 1))]
      | .lt, ts => [(termDomainNode mode liftIdx (ts 0), termDomainNode mode liftIdx (ts 1))]
      | .up p, ts =>
        (List.finRange _).map fun i ↦
          (DomainNode.predArg p i, termDomainNode mode liftIdx (ts i))
    let children := (List.finRange l).flatMap fun i ↦ termMergePairs mode liftIdx (ts i)
    here ++ children
  | _, .imp φ₁ φ₂ =>
    boundedFormulaMergePairs mode varIdx φ₁ ++ boundedFormulaMergePairs mode varIdx φ₂
  | _, .all φ => boundedFormulaMergePairs mode varIdx φ

/-- Helper collecting merge pairs from a list of quantified subformulas starting at index `j`. -/
def quantsMergePairs {C : Type u} {UF : ℕ → Type v} {UP : ℕ → Type w}
    (mode : TStarMode) :
    ℕ → List (QuantifiedFormula (arithUFLanguage C UF UP)) →
      List (DomainNode C UF UP × DomainNode C UF UP)
  | _, [] => []
  | j, q :: rest =>
    boundedFormulaMergePairs mode (fun i : Fin q.arity ↦ some (j, i.1)) q.body ++
      quantsMergePairs mode (j + 1) rest

/-- All direct `merge(T₁, T₂)` pairs generated across the entire MBQI input formula
`G ∧ ⋀_j ∀ x̄^j. φ_j` (`main.tex:426-439`). -/
def problemMergePairs {C : Type u} {UF : ℕ → Type v} {UP : ℕ → Type w}
    (mode : TStarMode) (P : MBQIProblem (arithUFLanguage C UF UP)) :
    List (DomainNode C UF UP × DomainNode C UF UP) :=
  boundedFormulaMergePairs mode (fun _ : Empty ↦ none) P.ground ++
    quantsMergePairs mode 0 P.quants

/-- Equivalence relation generated by exhaustively applying all merging operations on `P`
(`main.tex:385-393`), formalized via Mathlib's `Relation.EqvGen`. -/
def mergeClosure {C : Type u} {UF : ℕ → Type v} {UP : ℕ → Type w}
    (mode : TStarMode) (P : MBQIProblem (arithUFLanguage C UF UP)) :
    DomainNode C UF UP → DomainNode C UF UP → Prop :=
  Relation.EqvGen (fun a b ↦ (a, b) ∈ problemMergePairs mode P)

/-- `mergeClosure` is an equivalence relation on `DomainNode`. -/
theorem mergeClosure_equivalence {C : Type u} {UF : ℕ → Type v} {UP : ℕ → Type w}
    (mode : TStarMode) (P : MBQIProblem (arithUFLanguage C UF UP)) :
    Equivalence (mergeClosure mode P) :=
  Relation.EqvGen.is_equivalence _

/-- Order-independence of merging: any two lists of merge operations containing the same pairs
(in any order or with any multiplicity) generate the exact same equivalence closure. -/
theorem eqvGen_pairs_eq_of_mem_iff {α : Type*} {L₁ L₂ : List (α × α)}
    (hMem : ∀ p : α × α, p ∈ L₁ ↔ p ∈ L₂) :
    Relation.EqvGen (fun a b ↦ (a, b) ∈ L₁) = Relation.EqvGen (fun a b ↦ (a, b) ∈ L₂) := by
  have hRel : (fun a b ↦ (a, b) ∈ L₁) = (fun a b ↦ (a, b) ∈ L₂) := by
    funext a b
    exact propext (hMem (a, b))
  rw [hRel]

/-- Raw relevant domain `{ t | t occurs ground in P ∧ T_t ~ T_{x,j} }` prior to inserting the
default constant `0` (`main.tex:393`). -/
def rawRelevantDomain {C : Type u} {UF : ℕ → Type v} {UP : ℕ → Type w}
    (mode : TStarMode) (P : MBQIProblem (arithUFLanguage C UF UP)) (j x : ℕ) :
    Set ((arithUFLanguage C UF UP).Term Empty) :=
  { u | u ∈ groundTermsInProblem P ∧ mergeClosure mode P (.ground u) (.var j x) }

/-- Relevant domain `U(T_{x,j})` with the default theory constant `0` added whenever the raw
relevant domain is empty (`main.tex:393-396`). -/
noncomputable def relevantDomain {C : Type u} [Zero C] {UF : ℕ → Type v} {UP : ℕ → Type w}
    (mode : TStarMode) (P : MBQIProblem (arithUFLanguage C UF UP)) (j x : ℕ) :
    Set ((arithUFLanguage C UF UP).Term Empty) := by
  classical
  exact if (rawRelevantDomain mode P j x).Nonempty then
    rawRelevantDomain mode P j x
  else
    {constTerm (UF := UF) (UP := UP) (0 : C)}

/-- Relevant domain `U(T_{x,j})` is always nonempty (`main.tex:396`). -/
theorem relevantDomain_nonempty {C : Type u} [Zero C] {UF : ℕ → Type v} {UP : ℕ → Type w}
    (mode : TStarMode) (P : MBQIProblem (arithUFLanguage C UF UP)) (j x : ℕ) :
    (relevantDomain mode P j x).Nonempty := by
  classical
  unfold relevantDomain
  split_ifs with h
  · exact h
  · exact Set.singleton_nonempty _

/-- When `rawRelevantDomain` is nonempty, `relevantDomain` equals `rawRelevantDomain`. -/
theorem relevantDomain_eq_raw_of_nonempty {C : Type u} [Zero C] {UF : ℕ → Type v}
    {UP : ℕ → Type w} (mode : TStarMode) (P : MBQIProblem (arithUFLanguage C UF UP))
    (j x : ℕ) (h : (rawRelevantDomain mode P j x).Nonempty) :
    relevantDomain mode P j x = rawRelevantDomain mode P j x := by
  classical
  simp [relevantDomain, h]

/-- Adding a ground sentence to `P` preserves all existing merge pairs (`main.tex:481-484`). -/
theorem problemMergePairs_subset_addGround {C : Type u} {UF : ℕ → Type v} {UP : ℕ → Type w}
    (mode : TStarMode) (P : MBQIProblem (arithUFLanguage C UF UP))
    (ψ : (arithUFLanguage C UF UP).Sentence) (hψ : ψ.IsQF)
    {p : DomainNode C UF UP × DomainNode C UF UP}
    (hp : p ∈ problemMergePairs mode P) :
    p ∈ problemMergePairs mode (P.addGround ψ hψ) := by
  simp only [problemMergePairs, MBQIProblem.addGround_ground, MBQIProblem.addGround_quants,
    List.mem_append] at hp ⊢
  rcases hp with hG | hQ
  · left
    change p ∈ boundedFormulaMergePairs mode (fun _ : Empty ↦ none) ((P.ground.imp ψ.not).not)
    simp only [boundedFormulaMergePairs, List.mem_append]
    exact Or.inl (Or.inl hG)
  · exact Or.inr hQ

/-- Monotonicity of the equivalence closure under ground instantiation (`main.tex:481-484`). -/
theorem mergeClosure_mono_addGround {C : Type u} {UF : ℕ → Type v} {UP : ℕ → Type w}
    (mode : TStarMode) (P : MBQIProblem (arithUFLanguage C UF UP))
    (ψ : (arithUFLanguage C UF UP).Sentence) (hψ : ψ.IsQF)
    {a b : DomainNode C UF UP} (h : mergeClosure mode P a b) :
    mergeClosure mode (P.addGround ψ hψ) a b :=
  Relation.EqvGen.mono
    (fun _ _ hmem ↦ problemMergePairs_subset_addGround mode P ψ hψ hmem) a b h

/-- Monotonicity of `rawRelevantDomain` under ground instantiation (`main.tex:481-484`). -/
theorem rawRelevantDomain_mono_addGround {C : Type u} {UF : ℕ → Type v} {UP : ℕ → Type w}
    (mode : TStarMode) (P : MBQIProblem (arithUFLanguage C UF UP))
    (ψ : (arithUFLanguage C UF UP).Sentence) (hψ : ψ.IsQF) (j x : ℕ) :
    rawRelevantDomain mode P j x ⊆ rawRelevantDomain mode (P.addGround ψ hψ) j x := by
  intro u ⟨huG, huEq⟩
  exact ⟨groundTermsInProblem_subset_addGround P ψ hψ huG,
    mergeClosure_mono_addGround mode P ψ hψ huEq⟩

/-- Monotonicity of `relevantDomain` under ground instantiation once `rawRelevantDomain` is
nonempty. -/
theorem relevantDomain_mono_addGround_of_nonempty {C : Type u} [Zero C] {UF : ℕ → Type v}
    {UP : ℕ → Type w} (mode : TStarMode) (P : MBQIProblem (arithUFLanguage C UF UP))
    (ψ : (arithUFLanguage C UF UP).Sentence) (hψ : ψ.IsQF) (j x : ℕ)
    (hNe : (rawRelevantDomain mode P j x).Nonempty) :
    relevantDomain mode P j x ⊆ relevantDomain mode (P.addGround ψ hψ) j x := by
  have hSub := rawRelevantDomain_mono_addGround mode P ψ hψ j x
  have hNe' : (rawRelevantDomain mode (P.addGround ψ hψ) j x).Nonempty := hNe.mono hSub
  rw [relevantDomain_eq_raw_of_nonempty mode P j x hNe,
    relevantDomain_eq_raw_of_nonempty mode (P.addGround ψ hψ) j x hNe']
  exact hSub

/-- Invariant helper: if a coloring `color : α → β` is constant across every edge in `L`, then
it is constant across the equivalence closure `Relation.EqvGen (fun a b ↦ (a, b) ∈ L)`. -/
theorem eqvGen_color_invariant {α β : Type*} {L : List (α × α)} (color : α → β)
    (hInv : ∀ p ∈ L, color p.1 = color p.2) {a b : α}
    (h : Relation.EqvGen (fun x y ↦ (x, y) ∈ L) a b) :
    color a = color b := by
  induction h with
  | rel x y hxy => exact hInv (x, y) hxy
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-! ### Section 3.2 Worked Example (`main.tex:467-485`) -/

/-- Uninterpreted function signature for the worked example of Section 3.2 (`main.tex:469`):
binary `f`, unary `g`, and 0-ary constants `a` and `b`. -/
inductive WorkedUF : ℕ → Type
  /-- Binary uninterpreted function `f`. -/
  | f : WorkedUF 2
  /-- Unary uninterpreted function `g`. -/
  | g : WorkedUF 1
  /-- Uninterpreted constant `a`. -/
  | a : WorkedUF 0
  /-- Uninterpreted constant `b`. -/
  | b : WorkedUF 0

/-- Decidable equality on `WorkedUF n`. -/
instance instDecidableEqWorkedUF {n : ℕ} : DecidableEq (WorkedUF n) := fun x y ↦
  match n, x, y with
  | 2, .f, .f => isTrue rfl
  | 1, .g, .g => isTrue rfl
  | 0, .a, .a => isTrue rfl
  | 0, .b, .b => isTrue rfl
  | 0, .a, .b => isFalse fun h ↦ by cases h
  | 0, .b, .a => isFalse fun h ↦ by cases h

/-- Language for the Section 3.2 worked example (`main.tex:469`). -/
abbrev workedLang : Language :=
  arithUFLanguage ℤ WorkedUF (fun _ ↦ Empty)

/-- Ground term `a` (0-ary uninterpreted constant). -/
def workedTermA {α : Type*} : workedLang.Term α := ufTerm WorkedUF.a Fin.elim0

/-- Ground term `b` (0-ary uninterpreted constant). -/
def workedTermB {α : Type*} : workedLang.Term α := ufTerm WorkedUF.b Fin.elim0

/-- Term `f(t₁, t₂)`. -/
def workedF {α : Type*} (t₁ t₂ : workedLang.Term α) : workedLang.Term α :=
  ufTerm WorkedUF.f ![t₁, t₂]

/-- Term `g(t)`. -/
def workedG {α : Type*} (t : workedLang.Term α) : workedLang.Term α :=
  ufTerm WorkedUF.g ![t]

/-! ### Incompleteness Witness (`main.tex:368-369`) -/

/-- Quantified formula `∀ x. g(x) = 0` for the relevant-domain incompleteness witness. -/
abbrev rdIncompletenessQuant : QuantifiedFormula workedLang where
  arity := 1
  body := (workedG (.var 0)).equal (constTerm (0 : ℤ))
  isQF := BoundedFormula.IsQF.of_isAtomic (.equal _ _)

/-- Problem `(g(0) = 0) ∧ (∀ x. g(x) = 0)` witnessing incompleteness of relevant domains alone. -/
def rdIncompletenessProblem : MBQIProblem workedLang where
  ground := (workedG (constTerm (0 : ℤ))).equal (constTerm (0 : ℤ))
  groundIsQF := BoundedFormula.IsQF.of_isAtomic (.equal _ _)
  quants := [rdIncompletenessQuant]

/-- Model interpreting `g(0) = 0` and `g(k) = 1` for `k ≠ 0`. -/
def rdIncompletenessModel : ArithUFModel ℤ WorkedUF (fun _ ↦ Empty) where
  funInterp
    | .g, xs => if xs 0 = 0 then 0 else 1
    | .f, _ => 0
    | .a, _ => 0
    | .b, _ => 0
  relInterp := fun p _ ↦ p.elim

/-- Witness confirming the paper's statement (`main.tex:368-369`) that relevant domains alone
are not complete: on `(g(0) = 0) ∧ (∀ x. g(x) = 0)`, the model `g(0) = 0`, `g(k) = 1` (`k ≠ 0`)
satisfies `G` and has semantic counterexample `x = 1`, yet under BOTH `.literal` and `.repaired`,
no term in `relevantDomain mode rdIncompletenessProblem 0 0` yields a ground counterexample. -/
theorem relevantDomain_incomplete_witness (mode : TStarMode) :
    rdIncompletenessModel.RealizeSentence id rdIncompletenessProblem.ground ∧
    @QuantifiedFormula.IsCounterexample workedLang ℤ (rdIncompletenessModel.toStructure id)
      rdIncompletenessQuant ![1] ∧
    ∀ u ∈ relevantDomain mode rdIncompletenessProblem 0 0,
      ¬ @QuantifiedFormula.IsGroundCounterexample workedLang ℤ
          (rdIncompletenessModel.toStructure id) rdIncompletenessQuant ![u] := by
  let _ : workedLang.Structure ℤ := rdIncompletenessModel.toStructure id
  have hG : rdIncompletenessModel.RealizeSentence id rdIncompletenessProblem.ground := by
    rw [realizeSentence_iff_realizeFormula]
    unfold rdIncompletenessProblem workedG
    simp [rdIncompletenessModel]
  have hCex : rdIncompletenessQuant.IsCounterexample ℤ ![1] := by
    rw [QuantifiedFormula.isCounterexample_iff, ← realizeFormula_iff]
    change ¬ rdIncompletenessModel.RealizeFormula id
      ((workedG (.var 0)).equal (constTerm (0 : ℤ))) ![1]
    unfold workedG
    simp [rdIncompletenessModel]
  have hGroundTerms : groundTermsInProblem rdIncompletenessProblem =
      [workedG (constTerm (0 : ℤ)), constTerm (0 : ℤ), constTerm (0 : ℤ),
        constTerm (0 : ℤ)] := by
    rfl
  have hEvalZero : ∀ u ∈ groundTermsInProblem rdIncompletenessProblem,
      u.realize (M := ℤ) Empty.elim = 0 := by
    rw [hGroundTerms]
    intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · rw [← evalGround_eq, evalGround_eq_evalTerm]
      unfold workedG
      simp [rdIncompletenessModel]
    · rw [← evalGround_eq]; exact evalGround_const id rdIncompletenessModel 0
    · rw [← evalGround_eq]; exact evalGround_const id rdIncompletenessModel 0
    · rw [← evalGround_eq]; exact evalGround_const id rdIncompletenessModel 0
  refine ⟨hG, hCex, fun u hu hGCex ↦ ?_⟩
  have huZero : u.realize (M := ℤ) Empty.elim = 0 := by
    classical
    unfold relevantDomain at hu
    split_ifs at hu with hNe
    · exact hEvalZero u hu.1
    · rw [Set.mem_singleton_iff] at hu
      subst hu
      rw [← evalGround_eq]
      exact evalGround_const id rdIncompletenessModel 0
  rw [QuantifiedFormula.isGroundCounterexample_iff ℤ] at hGCex
  have hfun : (fun i : Fin 1 ↦ (![u] i).realize (M := ℤ) Empty.elim) = ![0] := by
    funext i; fin_cases i; exact huZero
  rw [hfun, QuantifiedFormula.isCounterexample_iff, ← realizeFormula_iff] at hGCex
  apply hGCex
  change rdIncompletenessModel.RealizeFormula id
    ((workedG (.var 0)).equal (constTerm (0 : ℤ))) ![0]
  unfold workedG
  simp [rdIncompletenessModel]

/-- Ground term `4 + g(b)` occurring in `G` (`main.tex:469`, `475`). -/
def workedTerm4PlusGB : workedLang.Term Empty :=
  addTerm₂ (constTerm (4 : ℤ)) (workedG workedTermB)

/-- Ground term `f(3, a)` occurring in `G` (`main.tex:469`). -/
def workedTermF3A : workedLang.Term Empty :=
  workedF (constTerm (3 : ℤ)) workedTermA

/-- Ground term `g(b)` occurring in `G` (`main.tex:469`). -/
def workedTermGB : workedLang.Term Empty :=
  workedG workedTermB

/-- Ground part `G ≡ f(3, a) ≥ 4 + g(b)` of the worked example (`main.tex:469`). -/
def workedGround : workedLang.Sentence :=
  geFormula workedTermF3A workedTerm4PlusGB

/-- First quantified formula `∀ x, y. f(x, y) < x + g(y)` (`main.tex:469`, `φ₁`). -/
def workedQuant1 : QuantifiedFormula workedLang where
  arity := 2
  body := ltFormula (workedF (.var 0) (.var 1)) (addTerm₂ (.var 0) (workedG (.var 1)))
  isQF := ltFormula_isQF _ _

/-- Second quantified formula `∀ x. g(x) = g(x + 2)` (`main.tex:469`, `φ₂`). -/
def workedQuant2 : QuantifiedFormula workedLang where
  arity := 1
  body := (workedG (.var 0)).equal (workedG (addTerm₂ (.var 0) (constTerm (2 : ℤ))))
  isQF := BoundedFormula.IsQF.of_isAtomic (.equal _ _)

/-- Full worked example problem of Section 3.2 (`main.tex:469`):
`(f(3, a) ≥ 4 + g(b)) ∧ (∀ x, y. f(x, y) < x + g(y)) ∧ (∀ x. g(x) = g(x + 2))`. -/
def workedExampleProblem : MBQIProblem workedLang where
  ground := workedGround
  groundIsQF := geFormula_isQF _ _
  quants := [workedQuant1, workedQuant2]

/-- Simplified ground instantiation `g(2) = g(4)` added in `main.tex:483-484`. -/
def workedInstG2EqG4 : workedLang.Sentence :=
  (workedG (constTerm (2 : ℤ))).equal (workedG (constTerm (4 : ℤ)))

/-- Worked example after adding `g(2) = g(4)` to the ground part (`main.tex:483-484`). -/
def workedExampleAfterInst : MBQIProblem workedLang :=
  workedExampleProblem.addGround workedInstG2EqG4 (BoundedFormula.IsQF.of_isAtomic (.equal _ _))

/-- Exact list of merge pairs generated by `.literal` on `workedExampleProblem`. -/
private theorem workedExample_literal_pairs :
    problemMergePairs .literal workedExampleProblem =
      [ (.ground workedTerm4PlusGB, .ground workedTermF3A),
        (.ground (constTerm (4 : ℤ)), .ground workedTermGB),
        (.fnArg WorkedUF.g 0, .ground workedTermB),
        (.fnArg WorkedUF.f 0, .ground (constTerm (3 : ℤ))),
        (.fnArg WorkedUF.f 1, .ground workedTermA),
        (.fnRes WorkedUF.f, .var 0 0),
        (.fnArg WorkedUF.f 0, .var 0 0),
        (.fnArg WorkedUF.f 1, .var 0 1),
        (.var 0 0, .fnRes WorkedUF.g),
        (.fnArg WorkedUF.g 0, .var 0 1),
        (.fnRes WorkedUF.g, .fnRes WorkedUF.g),
        (.fnArg WorkedUF.g 0, .var 1 0),
        (.fnArg WorkedUF.g 0, .var 1 0),
        (.var 1 0, .ground (constTerm (2 : ℤ))) ] := by
  rfl

/-- Exact list of merge pairs generated by `.repaired` on `workedExampleProblem`. -/
private theorem workedExample_repaired_pairs :
    problemMergePairs .repaired workedExampleProblem =
      [ (.ground workedTerm4PlusGB, .fnRes WorkedUF.f),
        (.ground (constTerm (4 : ℤ)), .fnRes WorkedUF.g),
        (.fnArg WorkedUF.g 0, .ground workedTermB),
        (.fnArg WorkedUF.f 0, .ground (constTerm (3 : ℤ))),
        (.fnArg WorkedUF.f 1, .ground workedTermA),
        (.fnRes WorkedUF.f, .var 0 0),
        (.fnArg WorkedUF.f 0, .var 0 0),
        (.fnArg WorkedUF.f 1, .var 0 1),
        (.var 0 0, .fnRes WorkedUF.g),
        (.fnArg WorkedUF.g 0, .var 0 1),
        (.fnRes WorkedUF.g, .fnRes WorkedUF.g),
        (.fnArg WorkedUF.g 0, .var 1 0),
        (.fnArg WorkedUF.g 0, .var 1 0),
        (.var 1 0, .ground (constTerm (2 : ℤ))) ] := by
  rfl

/-- Exact list of ground terms occurring in `workedExampleProblem`. -/
private theorem workedExample_groundTerms :
    groundTermsInProblem workedExampleProblem =
      [ workedTerm4PlusGB, constTerm (4 : ℤ), workedTermGB, workedTermB,
        workedTermF3A, constTerm (3 : ℤ), workedTermA, constTerm (2 : ℤ) ] := by
  rfl

/-- 4-coloring separating the 4 connected components under `.literal` rules on
`workedExampleProblem`:
* `0`: `{T_{x,1}, T_{f,1}, T_g, T_f, T_3}`
* `1`: `{T_{y,1}, T_{f,2}, T_{g,1}, T_a, T_b, T_{x,2}, T_2}`
* `2`: `{T_4, T_{g(b)}}`
* `3`: `{T_{f(3,a)}, T_{4 + g(b)}}`. -/
private def literalWorkedColor : DomainNode ℤ WorkedUF (fun _ ↦ Empty) → Fin 4
  | .var 0 0 | .fnArg .f 0 | .fnRes .g | .fnRes .f => 0
  | .var 0 1 | .var 1 0 | .fnArg .f 1 | .fnArg .g 0 => 1
  | .ground u =>
    if u = constTerm (3 : ℤ) then 0
    else if u = workedTermA ∨ u = workedTermB ∨ u = constTerm (2 : ℤ) then 1
    else if u = constTerm (4 : ℤ) ∨ u = workedTermGB then 2
    else 3
  | _ => 3

private theorem literalWorkedColor_invariant :
    ∀ p ∈ problemMergePairs .literal workedExampleProblem,
      literalWorkedColor p.1 = literalWorkedColor p.2 := by
  rw [workedExample_literal_pairs]
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl <;>
    decide

/-- 3-coloring separating the 2 unions under `.repaired` rules on `workedExampleProblem`:
* `0`: `{T_{x,1}, T_{f,1}, T_g, T_f, T_4, T_3, T_{4+g(b)}}`
* `1`: `{T_{y,1}, T_{f,2}, T_{g,1}, T_a, T_b, T_{x,2}, T_2}`
* `2`: isolated `{T_{f(3,a)}, T_{g(b)}}`. -/
private def repairedWorkedColor : DomainNode ℤ WorkedUF (fun _ ↦ Empty) → Fin 3
  | .var 0 0 | .fnArg .f 0 | .fnRes .g | .fnRes .f => 0
  | .var 0 1 | .var 1 0 | .fnArg .f 1 | .fnArg .g 0 => 1
  | .ground u =>
    if u = constTerm (3 : ℤ) ∨ u = constTerm (4 : ℤ) ∨ u = workedTerm4PlusGB then 0
    else if u = workedTermA ∨ u = workedTermB ∨ u = constTerm (2 : ℤ) then 1
    else 2
  | _ => 2

private theorem repairedWorkedColor_invariant :
    ∀ p ∈ problemMergePairs .repaired workedExampleProblem,
      repairedWorkedColor p.1 = repairedWorkedColor p.2 := by
  rw [workedExample_repaired_pairs]
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl <;>
    decide

/-- Formalization Note Discrepancy Theorem (`main.tex:402-439`, `467-485`):
Under the literal definition of `tls` and `T*` in `main.tex:402-421` (which maps every ground
term `u` to `T_u`, guarding `g(t_1, …, t_n) ↦ T_g` on non-groundness):
1. `T_4` and `T_{4 + g(b)}` are NOT merged with `T_{x,1}`;
2. The literal relevant domain of `x` in `φ₁` is `{3}` (strictly smaller than the claimed
   `{3, 4, 4 + g(b)}` of `main.tex:479`);
3. The literal relevant domains of `y` in `φ₁` and `x` in `φ₂` equal `{2, a, b}`;
4. Even after adding `g(2) = g(4)` (`main.tex:483-484`), `T_{x,1}` and `T_{y,1}` remain in
   disjoint equivalence classes under the literal rules. -/
theorem workedExample_literal_discrepancy :
    ¬ mergeClosure .literal workedExampleProblem (.ground (constTerm (4 : ℤ))) (.var 0 0) ∧
    ¬ mergeClosure .literal workedExampleProblem (.ground workedTerm4PlusGB) (.var 0 0) ∧
    relevantDomain .literal workedExampleProblem 0 0 = {constTerm (3 : ℤ)} ∧
    relevantDomain .literal workedExampleProblem 0 1 =
      {constTerm (2 : ℤ), workedTermA, workedTermB} ∧
    relevantDomain .literal workedExampleProblem 1 0 =
      {constTerm (2 : ℤ), workedTermA, workedTermB} ∧
    ¬ mergeClosure .literal workedExampleAfterInst (.var 0 0) (.var 0 1) := by
  have hPair : ∀ a b, (a, b) ∈ problemMergePairs .literal workedExampleProblem →
      mergeClosure .literal workedExampleProblem a b :=
    fun a b h ↦ Relation.EqvGen.rel a b h
  have h3 : mergeClosure .literal workedExampleProblem (.ground (constTerm (3 : ℤ))) (.var 0 0) :=
    Relation.EqvGen.trans _ (.fnArg WorkedUF.f 0) _
      (Relation.EqvGen.symm _ _ (hPair _ _ (by rw [workedExample_literal_pairs]; simp)))
      (hPair _ _ (by rw [workedExample_literal_pairs]; simp))
  have hA : mergeClosure .literal workedExampleProblem (.ground workedTermA) (.var 0 1) :=
    Relation.EqvGen.trans _ (.fnArg WorkedUF.f 1) _
      (Relation.EqvGen.symm _ _ (hPair _ _ (by rw [workedExample_literal_pairs]; simp)))
      (hPair _ _ (by rw [workedExample_literal_pairs]; simp))
  have hB : mergeClosure .literal workedExampleProblem (.ground workedTermB) (.var 0 1) :=
    Relation.EqvGen.trans _ (.fnArg WorkedUF.g 0) _
      (Relation.EqvGen.symm _ _ (hPair _ _ (by rw [workedExample_literal_pairs]; simp)))
      (hPair _ _ (by rw [workedExample_literal_pairs]; simp))
  have hX2Y1 : mergeClosure .literal workedExampleProblem (.var 1 0) (.var 0 1) :=
    Relation.EqvGen.trans _ (.fnArg WorkedUF.g 0) _
      (Relation.EqvGen.symm _ _ (hPair _ _ (by rw [workedExample_literal_pairs]; simp)))
      (hPair _ _ (by rw [workedExample_literal_pairs]; simp))
  have h2X2 : mergeClosure .literal workedExampleProblem (.ground (constTerm (2 : ℤ))) (.var 1 0) :=
    Relation.EqvGen.symm _ _ (hPair _ _ (by rw [workedExample_literal_pairs]; simp))
  have h2 : mergeClosure .literal workedExampleProblem (.ground (constTerm (2 : ℤ))) (.var 0 1) :=
    Relation.EqvGen.trans _ _ _ h2X2 hX2Y1
  have hRaw00 : rawRelevantDomain .literal workedExampleProblem 0 0 = {constTerm (3 : ℤ)} := by
    ext u
    simp only [rawRelevantDomain, Set.mem_ofPred_eq, workedExample_groundTerms, List.mem_cons,
      List.not_mem_nil, or_false, Set.mem_singleton_iff]
    constructor
    · rintro ⟨huG, huEq⟩
      have hCol := eqvGen_color_invariant literalWorkedColor literalWorkedColor_invariant huEq
      rcases huG with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exfalso; exact absurd hCol (by decide)
      · exfalso; exact absurd hCol (by decide)
      · exfalso; exact absurd hCol (by decide)
      · exfalso; exact absurd hCol (by decide)
      · exfalso; exact absurd hCol (by decide)
      · rfl
      · exfalso; exact absurd hCol (by decide)
      · exfalso; exact absurd hCol (by decide)
    · rintro rfl
      exact ⟨by simp, h3⟩
  have hRaw01 : rawRelevantDomain .literal workedExampleProblem 0 1 =
      {constTerm (2 : ℤ), workedTermA, workedTermB} := by
    ext u
    simp only [rawRelevantDomain, Set.mem_ofPred_eq, workedExample_groundTerms, List.mem_cons,
      List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨huG, huEq⟩
      have hCol := eqvGen_color_invariant literalWorkedColor literalWorkedColor_invariant huEq
      rcases huG with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exfalso; exact absurd hCol (by decide)
      · exfalso; exact absurd hCol (by decide)
      · exfalso; exact absurd hCol (by decide)
      · exact Or.inr (Or.inr rfl)
      · exfalso; exact absurd hCol (by decide)
      · exfalso; exact absurd hCol (by decide)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · rintro (rfl | rfl | rfl)
      · exact ⟨by simp, h2⟩
      · exact ⟨by simp, hA⟩
      · exact ⟨by simp, hB⟩
  have hRaw10 : rawRelevantDomain .literal workedExampleProblem 1 0 =
      {constTerm (2 : ℤ), workedTermA, workedTermB} := by
    ext u
    simp only [rawRelevantDomain, Set.mem_ofPred_eq]
    have hIff : mergeClosure .literal workedExampleProblem (.ground u) (.var 1 0) ↔
        mergeClosure .literal workedExampleProblem (.ground u) (.var 0 1) :=
      ⟨fun h ↦ Relation.EqvGen.trans _ _ _ h hX2Y1,
       fun h ↦ Relation.EqvGen.trans _ _ _ h (Relation.EqvGen.symm _ _ hX2Y1)⟩
    rw [hIff]
    exact Set.ext_iff.mp hRaw01 u
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have hCol := eqvGen_color_invariant literalWorkedColor literalWorkedColor_invariant h
    exact absurd hCol (by decide)
  · intro h
    have hCol := eqvGen_color_invariant literalWorkedColor literalWorkedColor_invariant h
    exact absurd hCol (by decide)
  · rw [relevantDomain_eq_raw_of_nonempty .literal workedExampleProblem 0 0
      (by rw [hRaw00]; exact Set.singleton_nonempty _), hRaw00]
  · rw [relevantDomain_eq_raw_of_nonempty .literal workedExampleProblem 0 1
      (by rw [hRaw01]; exact ⟨_, Or.inl rfl⟩), hRaw01]
  · rw [relevantDomain_eq_raw_of_nonempty .literal workedExampleProblem 1 0
      (by rw [hRaw10]; exact ⟨_, Or.inl rfl⟩), hRaw10]
  · intro h
    let afterColor : DomainNode ℤ WorkedUF (fun _ ↦ Empty) → Bool := fun d ↦
      literalWorkedColor d == 0
    have hInv : ∀ p ∈ problemMergePairs .literal workedExampleAfterInst,
        afterColor p.1 = afterColor p.2 := by
      have hPairsAfter : problemMergePairs .literal workedExampleAfterInst =
          (.ground workedTerm4PlusGB, .ground workedTermF3A) ::
          (.ground (constTerm (4 : ℤ)), .ground workedTermGB) ::
          (.fnArg WorkedUF.g 0, .ground workedTermB) ::
          (.fnArg WorkedUF.f 0, .ground (constTerm (3 : ℤ))) ::
          (.fnArg WorkedUF.f 1, .ground workedTermA) ::
          (.ground (workedG (constTerm (2 : ℤ))), .ground (workedG (constTerm (4 : ℤ)))) ::
          (.fnArg WorkedUF.g 0, .ground (constTerm (2 : ℤ))) ::
          (.fnArg WorkedUF.g 0, .ground (constTerm (4 : ℤ))) ::
          (.fnRes WorkedUF.f, .var 0 0) ::
          (.fnArg WorkedUF.f 0, .var 0 0) ::
          (.fnArg WorkedUF.f 1, .var 0 1) ::
          (.var 0 0, .fnRes WorkedUF.g) ::
          (.fnArg WorkedUF.g 0, .var 0 1) ::
          (.fnRes WorkedUF.g, .fnRes WorkedUF.g) ::
          (.fnArg WorkedUF.g 0, .var 1 0) ::
          (.fnArg WorkedUF.g 0, .var 1 0) ::
          [(.var 1 0, .ground (constTerm (2 : ℤ)))] := by rfl
      rw [hPairsAfter]
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl <;>
        decide
    have hCol := eqvGen_color_invariant afterColor hInv h
    exact absurd hCol (by decide)

/-- Repaired Worked Example Theorem (`main.tex:467-485`):
Under `.repaired` (removing the non-ground guard on positive-arity uninterpreted applications in
`tls`/`T*`), the worked example yields the exact two disjoint unions and relevant domains stated
in `main.tex:474-479`:
* Class 1 contains `{T_{x,1}, T_{f,1}, T_g, T_f, T_4, T_3, T_{4+g(b)}}`, giving
  `U(T_{x,1}) = {3, 4, 4 + g(b)}`;
* Class 2 contains `{T_{y,1}, T_{f,2}, T_{g,1}, T_a, T_b, T_{x,2}, T_2}`, giving
  `U(T_{y,1}) = U(T_{x,2}) = {2, a, b}`;
* Class 1 and Class 2 are disjoint (`¬ mergeClosure .repaired workedExampleProblem T_{x,1} T_{y,1}`)
  prior to instantiation;
* Adding `g(2) = g(4)` (`main.tex:483-484`) merges the two unions into one (`T_{x,1} ~ T_{y,1}`). -/
theorem workedExample_repaired_exact :
    (∀ d ∈ ([DomainNode.var 0 0, .fnArg WorkedUF.f 0, .fnRes WorkedUF.g, .fnRes WorkedUF.f,
        .ground (constTerm (4 : ℤ)), .ground (constTerm (3 : ℤ)),
        .ground workedTerm4PlusGB] : List (DomainNode ℤ WorkedUF (fun _ ↦ Empty))),
      mergeClosure .repaired workedExampleProblem d (.var 0 0)) ∧
    (∀ d ∈ ([DomainNode.var 0 1, .fnArg WorkedUF.f 1, .fnArg WorkedUF.g 0,
        .ground workedTermA, .ground workedTermB, .var 1 0,
        .ground (constTerm (2 : ℤ))] : List (DomainNode ℤ WorkedUF (fun _ ↦ Empty))),
      mergeClosure .repaired workedExampleProblem d (.var 0 1)) ∧
    ¬ mergeClosure .repaired workedExampleProblem (.var 0 0) (.var 0 1) ∧
    relevantDomain .repaired workedExampleProblem 0 0 =
      {constTerm (3 : ℤ), constTerm (4 : ℤ), workedTerm4PlusGB} ∧
    relevantDomain .repaired workedExampleProblem 0 1 =
      {constTerm (2 : ℤ), workedTermA, workedTermB} ∧
    relevantDomain .repaired workedExampleProblem 1 0 =
      {constTerm (2 : ℤ), workedTermA, workedTermB} ∧
    mergeClosure .repaired workedExampleAfterInst (.var 0 0) (.var 0 1) := by
  have hPair : ∀ a b, (a, b) ∈ problemMergePairs .repaired workedExampleProblem →
      mergeClosure .repaired workedExampleProblem a b :=
    fun a b h ↦ Relation.EqvGen.rel a b h
  have hF1 : mergeClosure .repaired workedExampleProblem (.fnArg WorkedUF.f 0) (.var 0 0) :=
    hPair _ _ (by rw [workedExample_repaired_pairs]; simp)
  have hG : mergeClosure .repaired workedExampleProblem (.fnRes WorkedUF.g) (.var 0 0) :=
    Relation.EqvGen.symm _ _ (hPair _ _ (by rw [workedExample_repaired_pairs]; simp))
  have hF : mergeClosure .repaired workedExampleProblem (.fnRes WorkedUF.f) (.var 0 0) :=
    hPair _ _ (by rw [workedExample_repaired_pairs]; simp)
  have h4 : mergeClosure .repaired workedExampleProblem (.ground (constTerm (4 : ℤ))) (.var 0 0) :=
    Relation.EqvGen.trans _ _ _
      (hPair _ _ (by rw [workedExample_repaired_pairs]; simp)) hG
  have h3 : mergeClosure .repaired workedExampleProblem (.ground (constTerm (3 : ℤ))) (.var 0 0) :=
    Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.symm _ _ (hPair _ _ (by rw [workedExample_repaired_pairs]; simp))) hF1
  have h4GB : mergeClosure .repaired workedExampleProblem (.ground workedTerm4PlusGB) (.var 0 0) :=
    Relation.EqvGen.trans _ _ _
      (hPair _ _ (by rw [workedExample_repaired_pairs]; simp)) hF
  have hF2 : mergeClosure .repaired workedExampleProblem (.fnArg WorkedUF.f 1) (.var 0 1) :=
    hPair _ _ (by rw [workedExample_repaired_pairs]; simp)
  have hG1 : mergeClosure .repaired workedExampleProblem (.fnArg WorkedUF.g 0) (.var 0 1) :=
    hPair _ _ (by rw [workedExample_repaired_pairs]; simp)
  have hA : mergeClosure .repaired workedExampleProblem (.ground workedTermA) (.var 0 1) :=
    Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.symm _ _ (hPair _ _ (by rw [workedExample_repaired_pairs]; simp))) hF2
  have hB : mergeClosure .repaired workedExampleProblem (.ground workedTermB) (.var 0 1) :=
    Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.symm _ _ (hPair _ _ (by rw [workedExample_repaired_pairs]; simp))) hG1
  have hX2 : mergeClosure .repaired workedExampleProblem (.var 1 0) (.var 0 1) :=
    Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.symm _ _ (hPair _ _ (by rw [workedExample_repaired_pairs]; simp))) hG1
  have h2 : mergeClosure .repaired workedExampleProblem (.ground (constTerm (2 : ℤ))) (.var 0 1) :=
    Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.symm _ _ (hPair _ _ (by rw [workedExample_repaired_pairs]; simp))) hX2
  have hRaw00 : rawRelevantDomain .repaired workedExampleProblem 0 0 =
      {constTerm (3 : ℤ), constTerm (4 : ℤ), workedTerm4PlusGB} := by
    ext u
    simp only [rawRelevantDomain, Set.mem_ofPred_eq, workedExample_groundTerms, List.mem_cons,
      List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨huG, huEq⟩
      have hCol := eqvGen_color_invariant repairedWorkedColor repairedWorkedColor_invariant huEq
      rcases huG with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl rfl)
      · exfalso; exact absurd hCol (by decide)
      · exfalso; exact absurd hCol (by decide)
      · exfalso; exact absurd hCol (by decide)
      · exact Or.inl rfl
      · exfalso; exact absurd hCol (by decide)
      · exfalso; exact absurd hCol (by decide)
    · rintro (rfl | rfl | rfl)
      · exact ⟨by simp, h3⟩
      · exact ⟨by simp, h4⟩
      · exact ⟨by simp, h4GB⟩
  have hRaw01 : rawRelevantDomain .repaired workedExampleProblem 0 1 =
      {constTerm (2 : ℤ), workedTermA, workedTermB} := by
    ext u
    simp only [rawRelevantDomain, Set.mem_ofPred_eq, workedExample_groundTerms, List.mem_cons,
      List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨huG, huEq⟩
      have hCol := eqvGen_color_invariant repairedWorkedColor repairedWorkedColor_invariant huEq
      rcases huG with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exfalso; exact absurd hCol (by decide)
      · exfalso; exact absurd hCol (by decide)
      · exfalso; exact absurd hCol (by decide)
      · exact Or.inr (Or.inr rfl)
      · exfalso; exact absurd hCol (by decide)
      · exfalso; exact absurd hCol (by decide)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · rintro (rfl | rfl | rfl)
      · exact ⟨by simp, h2⟩
      · exact ⟨by simp, hA⟩
      · exact ⟨by simp, hB⟩
  have hRaw10 : rawRelevantDomain .repaired workedExampleProblem 1 0 =
      {constTerm (2 : ℤ), workedTermA, workedTermB} := by
    ext u
    simp only [rawRelevantDomain, Set.mem_ofPred_eq]
    have hIff : mergeClosure .repaired workedExampleProblem (.ground u) (.var 1 0) ↔
        mergeClosure .repaired workedExampleProblem (.ground u) (.var 0 1) :=
      ⟨fun h ↦ Relation.EqvGen.trans _ _ _ h hX2,
       fun h ↦ Relation.EqvGen.trans _ _ _ h (Relation.EqvGen.symm _ _ hX2)⟩
    rw [hIff]
    exact Set.ext_iff.mp hRaw01 u
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Relation.EqvGen.refl _
    · exact hF1
    · exact hG
    · exact hF
    · exact h4
    · exact h3
    · exact h4GB
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Relation.EqvGen.refl _
    · exact hF2
    · exact hG1
    · exact hA
    · exact hB
    · exact hX2
    · exact h2
  · intro h
    have hCol := eqvGen_color_invariant repairedWorkedColor repairedWorkedColor_invariant h
    exact absurd hCol (by decide)
  · rw [relevantDomain_eq_raw_of_nonempty .repaired workedExampleProblem 0 0
      (by rw [hRaw00]; exact ⟨_, Or.inl rfl⟩), hRaw00]
  · rw [relevantDomain_eq_raw_of_nonempty .repaired workedExampleProblem 0 1
      (by rw [hRaw01]; exact ⟨_, Or.inl rfl⟩), hRaw01]
  · rw [relevantDomain_eq_raw_of_nonempty .repaired workedExampleProblem 1 0
      (by rw [hRaw10]; exact ⟨_, Or.inl rfl⟩), hRaw10]
  · have h4' : mergeClosure .repaired workedExampleAfterInst
        (.ground (constTerm (4 : ℤ))) (.var 0 0) :=
      mergeClosure_mono_addGround .repaired workedExampleProblem workedInstG2EqG4
        (BoundedFormula.IsQF.of_isAtomic (.equal _ _)) h4
    have hG1' : mergeClosure .repaired workedExampleAfterInst
        (.fnArg WorkedUF.g 0) (.var 0 1) :=
      mergeClosure_mono_addGround .repaired workedExampleProblem workedInstG2EqG4
        (BoundedFormula.IsQF.of_isAtomic (.equal _ _)) hG1
    have hPairsAfter : problemMergePairs .repaired workedExampleAfterInst =
        (.ground workedTerm4PlusGB, .fnRes WorkedUF.f) ::
        (.ground (constTerm (4 : ℤ)), .fnRes WorkedUF.g) ::
        (.fnArg WorkedUF.g 0, .ground workedTermB) ::
        (.fnArg WorkedUF.f 0, .ground (constTerm (3 : ℤ))) ::
        (.fnArg WorkedUF.f 1, .ground workedTermA) ::
        (.fnRes WorkedUF.g, .fnRes WorkedUF.g) ::
        (.fnArg WorkedUF.g 0, .ground (constTerm (2 : ℤ))) ::
        (.fnArg WorkedUF.g 0, .ground (constTerm (4 : ℤ))) ::
        (.fnRes WorkedUF.f, .var 0 0) ::
        (.fnArg WorkedUF.f 0, .var 0 0) ::
        (.fnArg WorkedUF.f 1, .var 0 1) ::
        (.var 0 0, .fnRes WorkedUF.g) ::
        (.fnArg WorkedUF.g 0, .var 0 1) ::
        (.fnRes WorkedUF.g, .fnRes WorkedUF.g) ::
        (.fnArg WorkedUF.g 0, .var 1 0) ::
        (.fnArg WorkedUF.g 0, .var 1 0) ::
        [(.var 1 0, .ground (constTerm (2 : ℤ)))] := by rfl
    have hBridge : mergeClosure .repaired workedExampleAfterInst
        (.fnArg WorkedUF.g 0) (.ground (constTerm (4 : ℤ))) :=
      Relation.EqvGen.rel _ _ (by rw [hPairsAfter]; simp)
    exact Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.symm _ _ h4')
      (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hBridge) hG1')

end Papers.arxiv_2506_22584

end
