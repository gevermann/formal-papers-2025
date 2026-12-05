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
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.String.Basic
public import Mathlib.ModelTheory.LanguageMap
public import Mathlib.Order.Prod.Lex.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import TauCeti.ModelTheory.Complexity

/-!
# Section 3.1: Finding a Counterexample via Preference Order and Core-Guided Loosening

Formalizes Subsection 3.1 of *From MBQI to Enumerative Instantiation and Back*
(Dančo, Hozzová, Janota, `arXiv:2506.22584`, `main.tex:264-350`).

## Main definitions

* `Papers.arxiv_2506_22584.TermPriorityKey`: 4-tuple lexicographic preference key
  `(freqRank, depth, addedIter, repr)` inducing a total linear order on relevant-domain terms
  (`main.tex:271-276`).
* `Papers.arxiv_2506_22584.preferredTerms`: the first third `P(T_{x,j}) ⊆ U(T_{x,j})` of the
  relevant domain sorted by the preference order (`main.tex:277-279`).
* `Papers.arxiv_2506_22584.leastTermWithValue`: the least term `s` in a finite candidate set
  with `s^M = v` (`main.tex:298-299`).
* `Papers.arxiv_2506_22584.eqClausesFormula` and `looseningFormula`: the syntactic first-order
  formulas (2) and (3) (`main.tex:286-288`, `309-313`) in `L[[M]]`.
* `Papers.arxiv_2506_22584.LooseningState`, `LooseningSat`, `IsUnsatCore`, `LooseningStep`:
  state space `(C, NC)`, unsatisfiable cores, and single core-guided loosening steps
  (`main.tex:296-325`).

## Main results

* `preferredTerms_subset`, `preferredTerms_card`, `preferredTerms_downward_closed`: structural
  properties of the preferred-term prefix `P(T_{x,j})`.
* `realize_looseningFormula_iff`, `realize_eqClausesFormula_iff`: exact syntactic-semantic
  correspondence for Equations (2) and (3).
* `exists_var_in_unsatCore`: whenever `¬ φ_j^M` is satisfiable, every unsatisfiable core must
  contain at least one variable-domain clause (`main.tex:300-304`, `323-325`).
* `looseningSat_moveToFull_of_mem`, `looseningSat_of_dropFromFull`: monotonicity of loosening.
* `measure_moveToFull`, `measure_dropFromFull`: strict decrease of the potential
  `2 * |NC| + |C|`.
* `coreGuidedLoosening_terminates_sound`: guaranteed termination in at most `2 * k` steps and
  sound ground counterexample extraction for any core-selection oracle (`main.tex:296-332`).
* `hybrid_three_tier_witness`: concrete 3-variable arithmetic witness demonstrating per-variable
  hybridization across preferred terms, full relevant domains, and theory constants
  (`main.tex:328-332`).
-/

public section

namespace Papers.arxiv_2506_22584

open FirstOrder FirstOrder.Language

universe u v w

/-! ### Preference Ordering & Preferred Terms (`main.tex:271-279`, `298-299`) -/

/-- Lexicographic priority key for relevant-domain terms (`main.tex:273-276`):
frequency rank, syntactic depth, iteration added, and canonical string representation. -/
@[ext]
structure TermPriorityKey where
  /-- Frequency rank of the term in the current formula. -/
  freqRank : ℕ
  /-- Syntactic depth of the term (`termDepth`). -/
  depth : ℕ
  /-- Iteration in which the term was added to the formula. -/
  addedIter : ℕ
  /-- String representation used as the final tie-breaker. -/
  repr : String
  deriving DecidableEq

/-- Total lexicographic linear order on `TermPriorityKey` (`main.tex:273-276`). -/
noncomputable instance instLinearOrderTermPriorityKey : LinearOrder TermPriorityKey :=
  LinearOrder.lift'
    (fun k : TermPriorityKey ↦
      (toLex (k.freqRank, toLex (k.depth, toLex (k.addedIter, k.repr))) :
        ℕ ×ₗ (ℕ ×ₗ (ℕ ×ₗ String))))
    (fun a b h ↦ by
      simp only [EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
      rcases h with ⟨h1, h2, h3, h4⟩
      exact TermPriorityKey.ext h1 h2 h3 h4)

/-- A total preference ordering on a term type `τ`, induced by an injective priority-key
assignment (e.g. via an injective string representation, `main.tex:271-276`). -/
structure TermPreference (τ : Type*) where
  /-- Lexicographic priority key assigned to each term. -/
  key : τ → TermPriorityKey
  /-- Injectivity of the key (ensured by the string representation tie-breaker). -/
  key_injective : Function.Injective key

/-- Total linear order on terms induced by a `TermPreference` (`main.tex:276`). -/
@[instance_reducible]
noncomputable def TermPreference.toLinearOrder {τ : Type*} (pref : TermPreference τ) :
    LinearOrder τ :=
  LinearOrder.lift' pref.key pref.key_injective

/-- Any term priority key assignment whose string representation `repr` is injective induces
a valid `TermPreference`. -/
def TermPreference.ofReprInjective {τ : Type*} (freq depth addedIter : τ → ℕ)
    (repr : τ → String) (hRepr : Function.Injective repr) : TermPreference τ where
  key t := ⟨freq t, depth t, addedIter t, repr t⟩
  key_injective _ _ h := hRepr (congrArg TermPriorityKey.repr h)

/-- The preferred terms `P(T_{x,j})`: the first third (`⌊|U| / 3⌋`) of the relevant domain `U`
with respect to a linear preference order (`main.tex:277-279`). -/
noncomputable def preferredTerms {τ : Type*} [LinearOrder τ] (U : Finset τ) : Finset τ := by
  classical
  exact ((U.sort (· ≤ ·)).take (U.card / 3)).toFinset

/-- Preferred terms form a subset of the relevant domain: `P(T_{x,j}) ⊆ U(T_{x,j})`. -/
theorem preferredTerms_subset {τ : Type*} [LinearOrder τ] (U : Finset τ) :
    preferredTerms U ⊆ U := by
  classical
  intro t ht
  simp only [preferredTerms, List.mem_toFinset] at ht
  have hmem : t ∈ U.sort (· ≤ ·) := List.mem_of_mem_take ht
  exact (Finset.mem_sort (r := (· ≤ ·))).mp hmem

/-- Cardinality of `preferredTerms U` equals `U.card / 3`. -/
theorem preferredTerms_card {τ : Type*} [LinearOrder τ] (U : Finset τ) :
    (preferredTerms U).card = U.card / 3 := by
  classical
  unfold preferredTerms
  have hNodup : ((U.sort (· ≤ ·)).take (U.card / 3)).Nodup :=
    (Finset.sort_nodup (s := U) (r := (· ≤ ·))).take
  rw [List.toFinset_card_of_nodup hNodup, List.length_take, Finset.length_sort]
  exact Nat.min_eq_left (Nat.div_le_self U.card 3)

/-- `preferredTerms U` is downward closed in `U`: every preferred term precedes every
non-preferred term in `U` (`main.tex:277-279`). -/
theorem preferredTerms_downward_closed {τ : Type*} [LinearOrder τ] (U : Finset τ)
    {a b : τ} (ha : a ∈ preferredTerms U) (hbU : b ∈ U) (hbNot : b ∉ preferredTerms U) :
    a ≤ b := by
  classical
  let L := U.sort (· ≤ ·)
  let k := U.card / 3
  have hLlen : L.length = U.card := Finset.length_sort (s := U) (r := (· ≤ ·))
  have haTake : a ∈ L.take k := by
    simpa [preferredTerms, L, k] using ha
  have hbL : b ∈ L := (Finset.mem_sort (r := (· ≤ ·))).mpr hbU
  have hbNotTake : b ∉ L.take k := by
    simpa [preferredTerms, L, k] using hbNot
  rw [List.mem_iff_getElem] at haTake hbL
  rcases haTake with ⟨i, hi, hiEq⟩
  rcases hbL with ⟨j, hj, hjEq⟩
  have hik : i < k := lt_of_lt_of_le hi (List.length_take_le k L)
  have hiL : i < L.length := by
    have hkLe : k ≤ L.length := by rw [hLlen]; exact Nat.div_le_self U.card 3
    exact lt_of_lt_of_le hik hkLe
  have hiEqL : L[i]'hiL = a := by
    simpa [List.getElem_take] using hiEq
  have hkj : k ≤ j := by
    by_contra hlt
    push Not at hlt
    apply hbNotTake
    rw [List.mem_iff_getElem]
    have hjTake : j < (L.take k).length := by
      rw [List.length_take]
      exact lt_min hlt hj
    refine ⟨j, hjTake, ?_⟩
    simpa [List.getElem_take] using hjEq
  have hij : i < j := lt_of_lt_of_le hik hkj
  have hPw := Finset.pairwise_sort (s := U) (r := (· ≤ ·))
  rw [List.pairwise_iff_getElem] at hPw
  have hle := hPw i j hiL hj hij
  rwa [hiEqL, hjEq] at hle

/-- The least term `s ∈ S` (with respect to the preference linear order) whose evaluation equals
`v` (`main.tex:298-299`). -/
noncomputable def leastTermWithValue {τ M : Type*} [LinearOrder τ]
    (S : Finset τ) (eval : τ → M) (v : M) (hEx : ∃ t ∈ S, eval t = v) : τ := by
  classical
  have hNe : (S.filter fun t ↦ eval t = v).Nonempty := by
    rcases hEx with ⟨t, ht, hv⟩
    exact ⟨t, Finset.mem_filter.mpr ⟨ht, hv⟩⟩
  exact (S.filter fun t ↦ eval t = v).min' hNe

/-- `leastTermWithValue` belongs to the candidate set `S`. -/
theorem leastTermWithValue_mem {τ M : Type*} [LinearOrder τ]
    (S : Finset τ) (eval : τ → M) (v : M) (hEx : ∃ t ∈ S, eval t = v) :
    leastTermWithValue S eval v hEx ∈ S := by
  classical
  exact (Finset.mem_filter.mp (Finset.min'_mem (S.filter fun t ↦ eval t = v) _)).1

/-- `leastTermWithValue` evaluates to the target value `v`. -/
theorem leastTermWithValue_eval {τ M : Type*} [LinearOrder τ]
    (S : Finset τ) (eval : τ → M) (v : M) (hEx : ∃ t ∈ S, eval t = v) :
    eval (leastTermWithValue S eval v hEx) = v := by
  classical
  exact (Finset.mem_filter.mp (Finset.min'_mem (S.filter fun t ↦ eval t = v) _)).2

/-- `leastTermWithValue` is minimal among all terms in `S` evaluating to `v` (`main.tex:299`). -/
theorem leastTermWithValue_le {τ M : Type*} [LinearOrder τ]
    (S : Finset τ) (eval : τ → M) (v : M) (hEx : ∃ t ∈ S, eval t = v)
    {t : τ} (ht : t ∈ S) (heval : eval t = v) :
    leastTermWithValue S eval v hEx ≤ t := by
  classical
  exact Finset.min'_le (S.filter fun s ↦ eval s = v) t (Finset.mem_filter.mpr ⟨ht, heval⟩)

/-- For any downward-closed subset `P ⊆ U` (such as `preferredTerms U`), if `v` is realized by
some term in `P`, then the least term in `U` realizing `v` already belongs to `P` and equals the
least term in `P` realizing `v` (`main.tex:298-299`). -/
theorem leastTermWithValue_eq_of_downward_closed {τ M : Type*} [LinearOrder τ]
    {P U : Finset τ} (hSub : P ⊆ U)
    (hDown : ∀ a ∈ P, ∀ b ∈ U, b ∉ P → a ≤ b)
    (eval : τ → M) (v : M) (hExP : ∃ t ∈ P, eval t = v) :
    have hExU : ∃ t ∈ U, eval t = v :=
      let ⟨t, ht, hv⟩ := hExP; ⟨t, hSub ht, hv⟩
    leastTermWithValue U eval v hExU = leastTermWithValue P eval v hExP := by
  intro hExU
  have hLe1 : leastTermWithValue U eval v hExU ≤ leastTermWithValue P eval v hExP :=
    leastTermWithValue_le U eval v hExU
      (hSub (leastTermWithValue_mem P eval v hExP))
      (leastTermWithValue_eval P eval v hExP)
  have hMemP : leastTermWithValue U eval v hExU ∈ P := by
    by_contra hNotP
    have hLe2 : leastTermWithValue P eval v hExP ≤ leastTermWithValue U eval v hExU :=
      hDown _ (leastTermWithValue_mem P eval v hExP) _ (leastTermWithValue_mem U eval v hExU) hNotP
    have hEq : leastTermWithValue U eval v hExU = leastTermWithValue P eval v hExP :=
      le_antisymm hLe1 hLe2
    exact hNotP (hEq ▸ leastTermWithValue_mem P eval v hExP)
  have hLe2 : leastTermWithValue P eval v hExP ≤ leastTermWithValue U eval v hExU :=
    leastTermWithValue_le P eval v hExP hMemP (leastTermWithValue_eval U eval v hExU)
  exact le_antisymm hLe1 hLe2

/-! ### Equations (2) and (3): Syntactic & Semantic Counterexample Formulas -/

/-- Variable domain clause `⋁_{t ∈ terms} (x_i = t^M)` in `L[[M]]`
(`main.tex:287`, `311-312`). -/
noncomputable def varDomainClause {L : Language.{u, v}} (M : Type*) [L.Structure M]
    {k : ℕ} (i : Fin k) (terms : Finset (L.Term Empty)) : L[[M]].Formula (Fin k) :=
  Formula.iSup fun t : terms ↦
    (Term.var i).equal (L.con (t.1.realize (M := M) Empty.elim)).term

/-- Equation (2) (`main.tex:286-288`):
`¬ φ_j^M[x̄^j] ∧ ⋀_{x ∈ x̄^j} ⋁_{t ∈ P(T_{x,j})} (x = t^M)`. -/
noncomputable def eqClausesFormula {L : Language.{u, v}} (M : Type*) [L.Structure M]
    (q : QuantifiedFormula L) (P : Fin q.arity → Finset (L.Term Empty)) :
    L[[M]].Formula (Fin q.arity) :=
  ∼ ((L.lhomWithConstants M).onFormula q.body) ⊓
    Formula.iInf fun i : Fin q.arity ↦ varDomainClause M i (P i)

/-- Equation (3) (`main.tex:309-313`):
`¬ φ_j^M[x̄^j] ∧ (⋀_{x ∈ NC} ⋁_{t ∈ P(T_{x,j})} x = t^M) ∧ (⋀_{x ∈ C} ⋁_{t ∈ U(T_{x,j})} x = t^M)`.
-/
noncomputable def looseningFormula {L : Language.{u, v}} (M : Type*) [L.Structure M]
    (q : QuantifiedFormula L) (U P : Fin q.arity → Finset (L.Term Empty))
    (C NC : Finset (Fin q.arity)) : L[[M]].Formula (Fin q.arity) :=
  ∼ ((L.lhomWithConstants M).onFormula q.body) ⊓
    (Formula.iInf fun i : NC ↦ varDomainClause M i.1 (P i.1)) ⊓
    (Formula.iInf fun i : C ↦ varDomainClause M i.1 (U i.1))

/-- Semantic satisfaction predicate corresponding to Equation (3) (`main.tex:309-313`). -/
def LooseningSat {L : Language.{u, v}} (M : Type*) [L.Structure M]
    (q : QuantifiedFormula L) (U P : Fin q.arity → Finset (L.Term Empty))
    (C NC : Finset (Fin q.arity)) (v : Fin q.arity → M) : Prop :=
  q.IsCounterexample M v ∧
    (∀ i ∈ NC, ∃ t ∈ P i, v i = t.realize (M := M) Empty.elim) ∧
    (∀ i ∈ C, ∃ t ∈ U i, v i = t.realize (M := M) Empty.elim)

/-- Semantic characterization of `LooseningSat`. -/
theorem looseningSat_iff {L : Language.{u, v}} (M : Type*) [L.Structure M]
    (q : QuantifiedFormula L) (U P : Fin q.arity → Finset (L.Term Empty))
    (C NC : Finset (Fin q.arity)) (v : Fin q.arity → M) :
    LooseningSat M q U P C NC v ↔
      q.IsCounterexample M v ∧
        (∀ i ∈ NC, ∃ t ∈ P i, v i = t.realize (M := M) Empty.elim) ∧
        (∀ i ∈ C, ∃ t ∈ U i, v i = t.realize (M := M) Empty.elim) := by
  rfl

/-- `varDomainClause` is quantifier-free. -/
theorem varDomainClause_isQF {L : Language.{u, v}} (M : Type*) [L.Structure M]
    {k : ℕ} (i : Fin k) (terms : Finset (L.Term Empty)) :
    (varDomainClause M i terms).IsQF := by
  unfold varDomainClause
  exact BoundedFormula.IsQF.iSup fun _ ↦ BoundedFormula.IsQF.of_isAtomic (.equal _ _)

/-- Equation (3) (`looseningFormula`) is quantifier-free. -/
theorem looseningFormula_isQF {L : Language.{u, v}} (M : Type*) [L.Structure M]
    (q : QuantifiedFormula L) (U P : Fin q.arity → Finset (L.Term Empty))
    (C NC : Finset (Fin q.arity)) :
    (looseningFormula M q U P C NC).IsQF := by
  unfold looseningFormula
  exact ((q.isQF.onBoundedFormula _).not.inf
    (BoundedFormula.IsQF.iInf fun _ ↦ varDomainClause_isQF M _ _)).inf
    (BoundedFormula.IsQF.iInf fun _ ↦ varDomainClause_isQF M _ _)

/-- Canonical `L[[M]]`-structure on `M` interpreting every constant `L.con m` as `m`. -/
@[instance_reducible]
def selfConstantsStructure {L : Language.{u, v}} (M : Type*) [L.Structure M] :
    L[[M]].Structure M :=
  @Language.withConstantsStructure L M _ M (Language.constantsOn.structure id)

/-- Helper: realization of `varDomainClause` in `selfConstantsStructure M`. -/
private theorem realize_varDomainClause_iff {L : Language.{u, v}} (M : Type*) [L.Structure M]
    {k : ℕ} (i : Fin k) (terms : Finset (L.Term Empty)) (v : Fin k → M) :
    @Formula.Realize L[[M]] M (selfConstantsStructure M) (Fin k)
      (varDomainClause M i terms) v ↔
      ∃ t ∈ terms, v i = t.realize (M := M) Empty.elim := by
  let _ : L[[M]].Structure M := selfConstantsStructure M
  unfold varDomainClause
  rw [Formula.realize_iSup]
  simp only [Formula.realize_equal, Term.realize_var, Subtype.exists, exists_prop]
  refine exists_congr fun t ↦ and_congr_right fun _ ↦ ?_
  have hcon : (L.con (t.realize (M := M) Empty.elim)).term.realize v =
      t.realize (M := M) Empty.elim := by
    rw [Term.realize_constants]
    rfl
  rw [hcon]

/-- Exact syntactic-semantic correspondence for Equation (3) (`main.tex:309-313`):
an assignment `v` satisfies `looseningFormula M q U P C NC` in `M` (with constants naming all
elements of `M`) iff `LooseningSat M q U P C NC v`. -/
theorem realize_looseningFormula_iff {L : Language.{u, v}} (M : Type*) [L.Structure M]
    (q : QuantifiedFormula L) (U P : Fin q.arity → Finset (L.Term Empty))
    (C NC : Finset (Fin q.arity)) (v : Fin q.arity → M) :
    @Formula.Realize L[[M]] M (selfConstantsStructure M) (Fin q.arity)
      (looseningFormula M q U P C NC) v ↔ LooseningSat M q U P C NC v := by
  let _ : L[[M]].Structure M := selfConstantsStructure M
  unfold looseningFormula
  rw [Formula.realize_inf, Formula.realize_inf, Formula.realize_not,
    LHom.realize_onFormula, Formula.realize_iInf, Formula.realize_iInf, looseningSat_iff,
    QuantifiedFormula.isCounterexample_iff]
  simp only [Subtype.forall, realize_varDomainClause_iff]
  tauto

/-- Exact syntactic-semantic correspondence for Equation (2) (`main.tex:286-288`):
Equation (2) is semantically equivalent to the initial case `C = ∅`, `NC = Finset.univ` of
Equation (3). -/
theorem realize_eqClausesFormula_iff {L : Language.{u, v}} (M : Type*) [L.Structure M]
    (q : QuantifiedFormula L) (U P : Fin q.arity → Finset (L.Term Empty))
    (v : Fin q.arity → M) :
    @Formula.Realize L[[M]] M (selfConstantsStructure M) (Fin q.arity)
      (eqClausesFormula M q P) v ↔ LooseningSat M q U P ∅ Finset.univ v := by
  let _ : L[[M]].Structure M := selfConstantsStructure M
  unfold eqClausesFormula
  rw [Formula.realize_inf, Formula.realize_not, LHom.realize_onFormula,
    Formula.realize_iInf, looseningSat_iff, QuantifiedFormula.isCounterexample_iff]
  simp only [realize_varDomainClause_iff, Finset.mem_univ, Finset.notMem_empty,
    IsEmpty.forall_iff, forall_const]
  tauto

/-! ### Core-Guided Domain Loosening State Machine & Termination (`main.tex:296-332`) -/

/-- State `(C, NC)` of the core-guided variable-domain loosening loop (`main.tex:306-325`):
`prefVars` (`NC`) are restricted to `P(T_{x,j})`, `fullVars` (`C`) are restricted to
`U(T_{x,j})`, and variables outside `C ∪ NC` are unrestricted (may take arbitrary theory
constants). -/
@[ext]
structure LooseningState (k : ℕ) where
  /-- Variables allowed to range over the full relevant domain `U(T_{x,j})` (`\mathcal{C}`). -/
  fullVars : Finset (Fin k)
  /-- Variables restricted to preferred terms `P(T_{x,j})` (`\mathcal{NC}`). -/
  prefVars : Finset (Fin k)
  /-- `\mathcal{C}` and `\mathcal{NC}` are disjoint. -/
  disjoint : Disjoint fullVars prefVars

/-- Initial state `(∅, Finset.univ)` corresponding to Equation (2) (`main.tex:286-288`). -/
def LooseningState.initial (k : ℕ) : LooseningState k where
  fullVars := ∅
  prefVars := Finset.univ
  disjoint := Finset.disjoint_empty_left _

/-- Potential function `2 * |NC| + |C|` measuring remaining loosening budget. -/
def LooseningState.measure {k : ℕ} (st : LooseningState k) : ℕ :=
  2 * st.prefVars.card + st.fullVars.card

/-- The initial state has potential `2 * k`. -/
@[simp]
theorem LooseningState.measure_initial (k : ℕ) :
    (LooseningState.initial k).measure = 2 * k := by
  simp [LooseningState.measure, LooseningState.initial]

/-- Move a variable `i ∈ NC` from preferred terms to its full relevant domain `C`
(`main.tex:305-320`). -/
def LooseningState.moveToFull {k : ℕ} (st : LooseningState k) (i : Fin k) :
    LooseningState k where
  fullVars := insert i st.fullVars
  prefVars := st.prefVars.erase i
  disjoint := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    rw [Finset.mem_insert] at hx
    rw [Finset.mem_erase] at hx'
    rcases hx with rfl | hxFull
    · exact hx'.1 rfl
    · exact Finset.disjoint_left.mp st.disjoint hxFull hx'.2

/-- Drop a variable `i ∈ C` altogether, allowing an arbitrary theory constant
(`main.tex:321-325`). -/
def LooseningState.dropFromFull {k : ℕ} (st : LooseningState k) (i : Fin k) :
    LooseningState k where
  fullVars := st.fullVars.erase i
  prefVars := st.prefVars
  disjoint := Finset.disjoint_of_subset_left (Finset.erase_subset i _) st.disjoint

/-- Moving `i ∈ NC` to `C` decreases `measure` by exactly `1`. -/
theorem LooseningState.measure_moveToFull {k : ℕ} (st : LooseningState k)
    {i : Fin k} (hi : i ∈ st.prefVars) :
    (st.moveToFull i).measure + 1 = st.measure := by
  have hiNotFull : i ∉ st.fullVars := Finset.disjoint_right.mp st.disjoint hi
  have hpos : 1 ≤ st.prefVars.card := Finset.one_le_card.mpr ⟨i, hi⟩
  simp only [measure, moveToFull, Finset.card_insert_of_notMem hiNotFull,
    Finset.card_erase_of_mem hi]
  omega

/-- Dropping `i ∈ C` decreases `measure` by exactly `1`. -/
theorem LooseningState.measure_dropFromFull {k : ℕ} (st : LooseningState k)
    {i : Fin k} (hi : i ∈ st.fullVars) :
    (st.dropFromFull i).measure + 1 = st.measure := by
  have hpos : 1 ≤ st.fullVars.card := Finset.one_le_card.mpr ⟨i, hi⟩
  simp only [measure, dropFromFull, Finset.card_erase_of_mem hi]
  omega

/-- Zero potential holds iff both `C` and `NC` are empty (all variables unconstrained). -/
theorem LooseningState.measure_eq_zero_iff {k : ℕ} (st : LooseningState k) :
    st.measure = 0 ↔ st.fullVars = ∅ ∧ st.prefVars = ∅ := by
  simp only [measure, Nat.add_eq_zero_iff, mul_eq_zero, OfNat.ofNat_ne_zero, false_or,
    Finset.card_eq_zero]
  tauto

/-- Monotonicity of moving a variable `i ∈ NC` to `C` when `P i ⊆ U i` (`main.tex:305-320`). -/
theorem looseningSat_moveToFull_of_mem {L : Language.{u, v}} (M : Type*) [L.Structure M]
    (q : QuantifiedFormula L) (U P : Fin q.arity → Finset (L.Term Empty))
    (hPU : ∀ i, P i ⊆ U i) (st : LooseningState q.arity) {i : Fin q.arity}
    (hi : i ∈ st.prefVars) {v : Fin q.arity → M}
    (hv : LooseningSat M q U P st.fullVars st.prefVars v) :
    LooseningSat M q U P (st.moveToFull i).fullVars (st.moveToFull i).prefVars v := by
  rcases (looseningSat_iff M q U P _ _ v).mp hv with ⟨hCex, hNC, hC⟩
  rw [looseningSat_iff]
  refine ⟨hCex, fun j hj ↦ hNC j (Finset.mem_of_mem_erase hj), fun j hj ↦ ?_⟩
  simp only [LooseningState.moveToFull, Finset.mem_insert] at hj
  rcases hj with hji | hjFull
  · subst hji
    rcases hNC j hi with ⟨t, htP, hEq⟩
    exact ⟨t, hPU j htP, hEq⟩
  · exact hC j hjFull

/-- Monotonicity of dropping a variable from `C` (`main.tex:321-325`). -/
theorem looseningSat_of_dropFromFull {L : Language.{u, v}} (M : Type*) [L.Structure M]
    (q : QuantifiedFormula L) (U P : Fin q.arity → Finset (L.Term Empty))
    (st : LooseningState q.arity) (i : Fin q.arity) {v : Fin q.arity → M}
    (hv : LooseningSat M q U P st.fullVars st.prefVars v) :
    LooseningSat M q U P (st.dropFromFull i).fullVars (st.dropFromFull i).prefVars v := by
  rcases (looseningSat_iff M q U P _ _ v).mp hv with ⟨hCex, hNC, hC⟩
  rw [looseningSat_iff]
  exact ⟨hCex, hNC, fun j hj ↦ hC j (Finset.mem_of_mem_erase hj)⟩

/-- An unsatisfiable core `K` of the constrained formula at state `st` (`main.tex:303-304`,
`323-325`): `none` represents the negation `¬ φ_j^M`, and `some i` represents the variable-domain
clause for `i ∈ st.prefVars ∪ st.fullVars`. -/
def IsUnsatCore {L : Language.{u, v}} (M : Type*) [L.Structure M]
    (q : QuantifiedFormula L) (U P : Fin q.arity → Finset (L.Term Empty))
    (st : LooseningState q.arity) (K : Finset (Option (Fin q.arity))) : Prop :=
  (∀ i : Fin q.arity, some i ∈ K → i ∈ st.prefVars ∪ st.fullVars) ∧
  ¬ ∃ v : Fin q.arity → M,
      (none ∈ K → q.IsCounterexample M v) ∧
      (∀ i ∈ st.prefVars, some i ∈ K → ∃ t ∈ P i, v i = t.realize (M := M) Empty.elim) ∧
      (∀ i ∈ st.fullVars, some i ∈ K → ∃ t ∈ U i, v i = t.realize (M := M) Empty.elim)

/-- Whenever `¬ φ_j^M` is satisfiable, every unsatisfiable core `K` of Equation (2)/(3) must
contain at least one variable-domain clause `some i` with `i ∈ NC ∪ C`
(`main.tex:300-304`, `323-325`). -/
theorem exists_var_in_unsatCore {L : Language.{u, v}} (M : Type*) [L.Structure M]
    (q : QuantifiedFormula L) (U P : Fin q.arity → Finset (L.Term Empty))
    (st : LooseningState q.arity) {K : Finset (Option (Fin q.arity))}
    (hCex : ∃ v : Fin q.arity → M, q.IsCounterexample M v)
    (hCore : IsUnsatCore M q U P st K) :
    ∃ i ∈ st.prefVars ∪ st.fullVars, some i ∈ K := by
  by_contra hNoVar
  push Not at hNoVar
  rcases hCex with ⟨v, hv⟩
  apply hCore.2
  refine ⟨v, fun _ ↦ hv, fun i hi hmem ↦ ?_, fun i hi hmem ↦ ?_⟩
  · exact absurd hmem (hNoVar i (Finset.mem_union_left _ hi))
  · exact absurd hmem (hNoVar i (Finset.mem_union_right _ hi))

/-- When the current state `st` is unsatisfiable, the entire constraint set forms a valid
unsatisfiable core. -/
theorem fullSet_isUnsatCore {L : Language.{u, v}} (M : Type*) [L.Structure M]
    (q : QuantifiedFormula L) (U P : Fin q.arity → Finset (L.Term Empty))
    (st : LooseningState q.arity)
    (hUnsat : ¬ ∃ v : Fin q.arity → M, LooseningSat M q U P st.fullVars st.prefVars v) :
    IsUnsatCore M q U P st (insert none ((st.prefVars ∪ st.fullVars).image some)) := by
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_image, Option.some.injEq, reduceCtorEq, false_or] at hi
    rcases hi with ⟨j, hj, rfl⟩
    exact hj
  · rintro ⟨v, hBase, hNC, hC⟩
    apply hUnsat
    refine ⟨v, ?_⟩
    rw [looseningSat_iff]
    refine ⟨hBase (Finset.mem_insert_self _ _), fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · exact hNC i hi (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem some (Finset.mem_union_left _ hi)))
    · exact hC i hi (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem some (Finset.mem_union_right _ hi)))

/-- One core-guided loosening transition (`main.tex:300-325`): when `st` is unsatisfiable,
take an unsatisfiable core `K` and a variable `i` whose clause appears in `K`; move `i` from
`NC` to `C` if `i ∈ NC`, or drop `i` from `C` if `i ∈ C`. -/
def LooseningStep {L : Language.{u, v}} (M : Type*) [L.Structure M]
    (q : QuantifiedFormula L) (U P : Fin q.arity → Finset (L.Term Empty))
    (st st' : LooseningState q.arity) : Prop :=
  (¬ ∃ v : Fin q.arity → M, LooseningSat M q U P st.fullVars st.prefVars v) ∧
  ∃ K, IsUnsatCore M q U P st K ∧
    ∃ i, some i ∈ K ∧
      ((i ∈ st.prefVars ∧ st' = st.moveToFull i) ∨
       (i ∈ st.fullVars ∧ st' = st.dropFromFull i))

/-- Every core-guided loosening step strictly decreases `LooseningState.measure` by `1`. -/
theorem LooseningStep.measure_succ {L : Language.{u, v}} (M : Type*) [L.Structure M]
    (q : QuantifiedFormula L) (U P : Fin q.arity → Finset (L.Term Empty))
    {st st' : LooseningState q.arity}
    (hStep : LooseningStep M q U P st st') :
    st'.measure + 1 = st.measure := by
  rcases hStep with ⟨_, _, _, i, _, ⟨hi, rfl⟩ | ⟨hi, rfl⟩⟩
  · exact st.measure_moveToFull hi
  · exact st.measure_dropFromFull hi

/-- Multi-step core-guided loosening derivation recording the number of steps taken. -/
inductive LooseningTrace {L : Language.{u, v}} (M : Type*) [L.Structure M]
    (q : QuantifiedFormula L) (U P : Fin q.arity → Finset (L.Term Empty)) :
    LooseningState q.arity → LooseningState q.arity → ℕ → Prop
  /-- Zero loosening steps. -/
  | refl (st : LooseningState q.arity) : LooseningTrace M q U P st st 0
  /-- One core-guided loosening step followed by `n` further steps. -/
  | step {st₁ st₂ st₃ : LooseningState q.arity} {n : ℕ} :
      LooseningStep M q U P st₁ st₂ →
      LooseningTrace M q U P st₂ st₃ n →
      LooseningTrace M q U P st₁ st₃ (n + 1)

/-- Along any `n`-step loosening trace, `stEnd.measure + n = stStart.measure`. -/
theorem LooseningTrace.measure_add {L : Language.{u, v}} (M : Type*) [L.Structure M]
    (q : QuantifiedFormula L) (U P : Fin q.arity → Finset (L.Term Empty))
    {st₁ st₂ : LooseningState q.arity} {n : ℕ}
    (hTrace : LooseningTrace M q U P st₁ st₂ n) :
    st₂.measure + n = st₁.measure := by
  induction hTrace with
  | refl _ => simp
  | step hStep _ ih =>
    have h1 := hStep.measure_succ M q U P
    omega

/-- Extract the ground instantiation vector `s̄` from a satisfying assignment `v` of state `st`
(`main.tex:296-299`, `321-325`): for `i ∈ NC` pick the least preferred term with value `v i`;
for `i ∈ C` pick the least relevant-domain term with value `v i`; for unconstrained `i` pick the
theory constant `denote (v i)`. -/
noncomputable def extractCounterexampleTerms {L : Language.{u, v}} (M : Type*) [L.Structure M]
    [LinearOrder (L.Term Empty)] (q : QuantifiedFormula L)
    (U P : Fin q.arity → Finset (L.Term Empty))
    (denote : M → L.Term Empty) (st : LooseningState q.arity)
    (v : Fin q.arity → M) (hv : LooseningSat M q U P st.fullVars st.prefVars v) :
    Fin q.arity → L.Term Empty := by
  classical
  exact fun i ↦
    if hNC : i ∈ st.prefVars then
      leastTermWithValue (P i) (Term.realize (M := M) Empty.elim) (v i)
        (by
          rcases ((looseningSat_iff M q U P _ _ v).mp hv).2.1 i hNC with ⟨t, ht, hEq⟩
          exact ⟨t, ht, hEq.symm⟩)
    else if hC : i ∈ st.fullVars then
      leastTermWithValue (U i) (Term.realize (M := M) Empty.elim) (v i)
        (by
          rcases ((looseningSat_iff M q U P _ _ v).mp hv).2.2 i hC with ⟨t, ht, hEq⟩
          exact ⟨t, ht, hEq.symm⟩)
    else
      denote (v i)

/-- Every extracted term evaluates to `v i` in `M`. -/
theorem extractCounterexampleTerms_eval {L : Language.{u, v}} (M : Type*) [L.Structure M]
    [LinearOrder (L.Term Empty)] (q : QuantifiedFormula L)
    (U P : Fin q.arity → Finset (L.Term Empty))
    (denote : M → L.Term Empty)
    (hDenote : ∀ d : M, (denote d).realize (M := M) Empty.elim = d)
    (st : LooseningState q.arity) (v : Fin q.arity → M)
    (hv : LooseningSat M q U P st.fullVars st.prefVars v) (i : Fin q.arity) :
    (extractCounterexampleTerms M q U P denote st v hv i).realize (M := M) Empty.elim = v i := by
  classical
  unfold extractCounterexampleTerms
  split_ifs with hNC hC
  · exact leastTermWithValue_eval (P i) _ (v i) _
  · exact leastTermWithValue_eval (U i) _ (v i) _
  · exact hDenote (v i)

/-- Extracted terms for variables in `NC` belong to `P i` and are minimal in `P i` for their
value. -/
theorem extractCounterexampleTerms_mem_pref {L : Language.{u, v}} (M : Type*) [L.Structure M]
    [LinearOrder (L.Term Empty)] (q : QuantifiedFormula L)
    (U P : Fin q.arity → Finset (L.Term Empty))
    (denote : M → L.Term Empty) (st : LooseningState q.arity) (v : Fin q.arity → M)
    (hv : LooseningSat M q U P st.fullVars st.prefVars v) {i : Fin q.arity}
    (hi : i ∈ st.prefVars) :
    extractCounterexampleTerms M q U P denote st v hv i ∈ P i ∧
      ∀ t ∈ P i, t.realize (M := M) Empty.elim = v i →
        extractCounterexampleTerms M q U P denote st v hv i ≤ t := by
  classical
  unfold extractCounterexampleTerms
  simp only [hi, ↓reduceDIte]
  exact ⟨leastTermWithValue_mem (P i) _ (v i) _,
    fun t ht hval ↦ leastTermWithValue_le (P i) _ (v i) _ ht hval⟩

/-- Extracted terms for variables in `C` belong to `U i` and are minimal in `U i` for their
value. -/
theorem extractCounterexampleTerms_mem_full {L : Language.{u, v}} (M : Type*) [L.Structure M]
    [LinearOrder (L.Term Empty)] (q : QuantifiedFormula L)
    (U P : Fin q.arity → Finset (L.Term Empty))
    (denote : M → L.Term Empty) (st : LooseningState q.arity) (v : Fin q.arity → M)
    (hv : LooseningSat M q U P st.fullVars st.prefVars v) {i : Fin q.arity}
    (hi : i ∈ st.fullVars) :
    extractCounterexampleTerms M q U P denote st v hv i ∈ U i ∧
      ∀ t ∈ U i, t.realize (M := M) Empty.elim = v i →
        extractCounterexampleTerms M q U P denote st v hv i ≤ t := by
  classical
  have hiNotNC : i ∉ st.prefVars := Finset.disjoint_left.mp st.disjoint hi
  unfold extractCounterexampleTerms
  simp only [hiNotNC, hi, ↓reduceDIte]
  exact ⟨leastTermWithValue_mem (U i) _ (v i) _,
    fun t ht hval ↦ leastTermWithValue_le (U i) _ (v i) _ ht hval⟩

/-- Soundness of counterexample extraction (`main.tex:296-299`): the extracted ground terms
form a genuine ground counterexample `¬ φ_j^M[s̄]` to `M`. -/
theorem extractCounterexampleTerms_isGroundCounterexample {L : Language.{u, v}} (M : Type*)
    [L.Structure M] [LinearOrder (L.Term Empty)] (q : QuantifiedFormula L)
    (U P : Fin q.arity → Finset (L.Term Empty))
    (denote : M → L.Term Empty)
    (hDenote : ∀ d : M, (denote d).realize (M := M) Empty.elim = d)
    (st : LooseningState q.arity) (v : Fin q.arity → M)
    (hv : LooseningSat M q U P st.fullVars st.prefVars v) :
    q.IsGroundCounterexample M (extractCounterexampleTerms M q U P denote st v hv) := by
  rw [q.isGroundCounterexample_iff M]
  have hfun : (fun i ↦
      (extractCounterexampleTerms M q U P denote st v hv i).realize (M := M) Empty.elim) = v :=
    funext (extractCounterexampleTerms_eval M q U P denote hDenote st v hv)
  rw [hfun]
  exact ((looseningSat_iff M q U P _ _ v).mp hv).1

/-- Main Theorem of Section 3.1 (`main.tex:281-332`): starting from `LooseningState.initial`
(Equation (2)), assuming `¬ φ_j^M` is satisfiable and every model element is denoted by a
theory constant, core-guided loosening terminates in `n ≤ 2 * q.arity` steps for ANY
core-selection oracle, reaching a satisfiable state `st*` and extracting a verified ground
counterexample tuple `ts`. -/
theorem coreGuidedLoosening_terminates_sound {L : Language.{u, v}} (M : Type*) [L.Structure M]
    [LinearOrder (L.Term Empty)] (q : QuantifiedFormula L)
    (U P : Fin q.arity → Finset (L.Term Empty))
    (denote : M → L.Term Empty)
    (hDenote : ∀ d : M, (denote d).realize (M := M) Empty.elim = d)
    (hCex : ∃ v : Fin q.arity → M, q.IsCounterexample M v)
    (pickCore : ∀ st : LooseningState q.arity,
      (¬ ∃ v : Fin q.arity → M, LooseningSat M q U P st.fullVars st.prefVars v) →
      { K : Finset (Option (Fin q.arity)) // IsUnsatCore M q U P st K }) :
    ∃ (st : LooseningState q.arity) (n : ℕ) (v : Fin q.arity → M)
      (hv : LooseningSat M q U P st.fullVars st.prefVars v),
      LooseningTrace M q U P (LooseningState.initial q.arity) st n ∧
      n ≤ 2 * q.arity ∧
      q.IsGroundCounterexample M (extractCounterexampleTerms M q U P denote st v hv) := by
  suffices hRec : ∀ m (st₀ : LooseningState q.arity), st₀.measure = m →
      ∃ (st : LooseningState q.arity) (n : ℕ) (v : Fin q.arity → M)
        (hv : LooseningSat M q U P st.fullVars st.prefVars v),
        LooseningTrace M q U P st₀ st n ∧ n ≤ m by
    rcases hRec (2 * q.arity) (LooseningState.initial q.arity)
        (LooseningState.measure_initial q.arity) with ⟨st, n, v, hv, hTrace, hn⟩
    exact ⟨st, n, v, hv, hTrace, hn,
      extractCounterexampleTerms_isGroundCounterexample M q U P denote hDenote st v hv⟩
  intro m
  induction m with
  | zero =>
    intro st₀ hZero
    have hEmpty := (st₀.measure_eq_zero_iff).mp hZero
    rcases hCex with ⟨v, hv⟩
    have hSat : LooseningSat M q U P st₀.fullVars st₀.prefVars v := by
      rw [looseningSat_iff, hEmpty.1, hEmpty.2]
      exact ⟨hv, fun _ h ↦ absurd h (Finset.notMem_empty _),
        fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
    exact ⟨st₀, 0, v, hSat, .refl st₀, le_rfl⟩
  | succ m ih =>
    intro st₀ hMeas
    by_cases hSat : ∃ v : Fin q.arity → M, LooseningSat M q U P st₀.fullVars st₀.prefVars v
    · rcases hSat with ⟨v, hv⟩
      exact ⟨st₀, 0, v, hv, .refl st₀, Nat.zero_le _⟩
    · let K := pickCore st₀ hSat
      obtain ⟨i, hiUnion, hiK⟩ := exists_var_in_unsatCore M q U P st₀ hCex K.2
      rw [Finset.mem_union] at hiUnion
      rcases hiUnion with hiNC | hiC
      · have hStep : LooseningStep M q U P st₀ (st₀.moveToFull i) :=
          ⟨hSat, K.1, K.2, i, hiK, Or.inl ⟨hiNC, rfl⟩⟩
        have hMeas' : (st₀.moveToFull i).measure = m := by
          have := st₀.measure_moveToFull hiNC
          omega
        rcases ih (st₀.moveToFull i) hMeas' with ⟨st, n, v, hv, hTrace, hn⟩
        exact ⟨st, n + 1, v, hv, .step hStep hTrace, Nat.succ_le_succ hn⟩
      · have hStep : LooseningStep M q U P st₀ (st₀.dropFromFull i) :=
          ⟨hSat, K.1, K.2, i, hiK, Or.inr ⟨hiC, rfl⟩⟩
        have hMeas' : (st₀.dropFromFull i).measure = m := by
          have := st₀.measure_dropFromFull hiC
          omega
        rcases ih (st₀.dropFromFull i) hMeas' with ⟨st, n, v, hv, hTrace, hn⟩
        exact ⟨st, n + 1, v, hv, .step hStep hTrace, Nat.succ_le_succ hn⟩

/-! ### Non-Degenerate 3-Tier Hybrid Witness (`main.tex:328-332`) -/

/-- Pure integer arithmetic language (no uninterpreted symbols) for the 3-tier witness. -/
abbrev intArithLang : Language :=
  arithUFLanguage ℤ (fun _ ↦ Empty) (fun _ ↦ Empty)

/-- Standard integer model of `intArithLang`. -/
def intArithModel : ArithUFModel ℤ (fun _ ↦ Empty) (fun _ ↦ Empty) where
  funInterp := fun f _ ↦ f.elim
  relInterp := fun p _ ↦ p.elim

/-- Body `¬ (x = 0 ∧ y = 1 ∧ z = 2)` of the 3-tier hybrid witness formula. -/
def hybridWitnessBody : intArithLang.Formula (Fin 3) :=
  ∼ (((Term.var (0 : Fin 3)).equal (constTerm (0 : ℤ))) ⊓
     ((Term.var (1 : Fin 3)).equal (constTerm (1 : ℤ))) ⊓
     ((Term.var (2 : Fin 3)).equal (constTerm (2 : ℤ))))

/-- Quantified formula `∀ x y z. ¬ (x = 0 ∧ y = 1 ∧ z = 2)` for the 3-tier witness. -/
abbrev hybridWitnessQuant : QuantifiedFormula intArithLang where
  arity := 3
  body := hybridWitnessBody
  isQF := by
    unfold hybridWitnessBody
    exact (((BoundedFormula.IsQF.of_isAtomic (.equal _ _)).inf
      (BoundedFormula.IsQF.of_isAtomic (.equal _ _))).inf
      (BoundedFormula.IsQF.of_isAtomic (.equal _ _))).not

/-- Relevant domains `U = {0, 1}` on each variable of the 3-tier witness. -/
def hybridWitnessU : Fin 3 → Finset (intArithLang.Term Empty) :=
  fun _ ↦ {constTerm (UF := fun _ ↦ Empty) (UP := fun _ ↦ Empty) (α := Empty) (0 : ℤ),
    constTerm (UF := fun _ ↦ Empty) (UP := fun _ ↦ Empty) (α := Empty) (1 : ℤ)}

/-- Preferred subsets `P = {0}` on each variable of the 3-tier witness. -/
def hybridWitnessP : Fin 3 → Finset (intArithLang.Term Empty) :=
  fun _ ↦ {constTerm (UF := fun _ ↦ Empty) (UP := fun _ ↦ Empty) (α := Empty) (0 : ℤ)}

/-- Concrete non-degenerate 3-variable witness (`main.tex:328-332`): for
`∀ x y z. ¬ (x = 0 ∧ y = 1 ∧ z = 2)` with `P = {0}` and `U = {0, 1}` on every variable,
3 core-guided loosening steps move variable `1` to `C` and drop variable `2`, terminating at a
hybrid state where variable `0` stays in `P` (`0`), variable `1` uses `U \ P` (`1`), and
variable `2` uses a theory constant outside `U` (`2`). -/
theorem hybrid_three_tier_witness :
    @Exists (LooseningState 3) fun st ↦
      @Exists (Fin 3 → ℤ) fun v ↦
        @LooseningTrace intArithLang ℤ (intArithModel.toStructure id)
          hybridWitnessQuant hybridWitnessU hybridWitnessP
          (LooseningState.initial 3) st 3 ∧
        @LooseningSat intArithLang ℤ (intArithModel.toStructure id)
          hybridWitnessQuant hybridWitnessU hybridWitnessP
          st.fullVars st.prefVars v ∧
        (0 : Fin 3) ∈ st.prefVars ∧
        (1 : Fin 3) ∈ st.fullVars ∧
        (2 : Fin 3) ∉ st.prefVars ∧ (2 : Fin 3) ∉ st.fullVars ∧
        v = ![0, 1, 2] := by
  let _ : intArithLang.Structure ℤ := intArithModel.toStructure id
  have hCex_iff : ∀ v : Fin 3 → ℤ,
      hybridWitnessQuant.IsCounterexample ℤ v ↔ v 0 = 0 ∧ v 1 = 1 ∧ v 2 = 2 := by
    intro v
    rw [QuantifiedFormula.isCounterexample_iff]
    change ¬ @Formula.Realize intArithLang ℤ (intArithModel.toStructure id) (Fin 3)
      hybridWitnessBody v ↔ _
    rw [← realizeFormula_iff]
    unfold hybridWitnessBody
    simp only [realizeFormula_not, realizeFormula_inf, realizeFormula_equal,
      evalTerm_var, evalTerm_const, id_eq, not_not, and_assoc]
  have hEval0 : (constTerm (UF := fun _ ↦ Empty) (UP := fun _ ↦ Empty) (0 : ℤ)).realize
      (M := ℤ) Empty.elim = 0 := by
    rw [← evalGround_eq]; exact evalGround_const id intArithModel 0
  have hEval1 : (constTerm (UF := fun _ ↦ Empty) (UP := fun _ ↦ Empty) (1 : ℤ)).realize
      (M := ℤ) Empty.elim = 1 := by
    rw [← evalGround_eq]; exact evalGround_const id intArithModel 1
  let st0 := LooseningState.initial 3
  let st1 := st0.moveToFull 1
  let st2 := st1.moveToFull 2
  let st3 := st2.dropFromFull 2
  have hUnsat0 : ¬ ∃ v : Fin 3 → ℤ,
      LooseningSat ℤ hybridWitnessQuant hybridWitnessU hybridWitnessP
        st0.fullVars st0.prefVars v := by
    rintro ⟨v, hv⟩
    rcases (looseningSat_iff ℤ hybridWitnessQuant hybridWitnessU hybridWitnessP _ _ v).mp hv with
      ⟨hCex, hNC, _⟩
    have hEq := (hCex_iff v).mp hCex
    rcases hNC 1 (Finset.mem_univ 1) with ⟨t, ht, hvt⟩
    simp only [hybridWitnessP, Finset.mem_singleton] at ht
    subst ht
    rw [hEval0] at hvt
    omega
  have hUnsat1 : ¬ ∃ v : Fin 3 → ℤ,
      LooseningSat ℤ hybridWitnessQuant hybridWitnessU hybridWitnessP
        st1.fullVars st1.prefVars v := by
    rintro ⟨v, hv⟩
    rcases (looseningSat_iff ℤ hybridWitnessQuant hybridWitnessU hybridWitnessP _ _ v).mp hv with
      ⟨hCex, hNC, _⟩
    have hEq := (hCex_iff v).mp hCex
    have h2 : (2 : Fin 3) ∈ st1.prefVars := by decide
    rcases hNC 2 h2 with ⟨t, ht, hvt⟩
    simp only [hybridWitnessP, Finset.mem_singleton] at ht
    subst ht
    rw [hEval0] at hvt
    omega
  have hUnsat2 : ¬ ∃ v : Fin 3 → ℤ,
      LooseningSat ℤ hybridWitnessQuant hybridWitnessU hybridWitnessP
        st2.fullVars st2.prefVars v := by
    rintro ⟨v, hv⟩
    rcases (looseningSat_iff ℤ hybridWitnessQuant hybridWitnessU hybridWitnessP _ _ v).mp hv with
      ⟨hCex, _, hC⟩
    have hEq := (hCex_iff v).mp hCex
    have h2 : (2 : Fin 3) ∈ st2.fullVars := by decide
    rcases hC 2 h2 with ⟨t, ht, hvt⟩
    simp only [hybridWitnessU, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · rw [hEval0] at hvt; omega
    · rw [hEval1] at hvt; omega
  have hStep0 : LooseningStep ℤ hybridWitnessQuant hybridWitnessU hybridWitnessP st0 st1 := by
    refine ⟨hUnsat0, _, fullSet_isUnsatCore ℤ hybridWitnessQuant hybridWitnessU hybridWitnessP
      st0 hUnsat0, 1, ?_, Or.inl ⟨by decide, rfl⟩⟩
    exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem some (by decide))
  have hStep1 : LooseningStep ℤ hybridWitnessQuant hybridWitnessU hybridWitnessP st1 st2 := by
    refine ⟨hUnsat1, _, fullSet_isUnsatCore ℤ hybridWitnessQuant hybridWitnessU hybridWitnessP
      st1 hUnsat1, 2, ?_, Or.inl ⟨by decide, rfl⟩⟩
    exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem some (by decide))
  have hStep2 : LooseningStep ℤ hybridWitnessQuant hybridWitnessU hybridWitnessP st2 st3 := by
    refine ⟨hUnsat2, _, fullSet_isUnsatCore ℤ hybridWitnessQuant hybridWitnessU hybridWitnessP
      st2 hUnsat2, 2, ?_, Or.inr ⟨by decide, rfl⟩⟩
    exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem some (by decide))
  have hSat3 : LooseningSat ℤ hybridWitnessQuant hybridWitnessU hybridWitnessP
      st3.fullVars st3.prefVars ![0, 1, 2] := by
    rw [looseningSat_iff]
    refine ⟨(hCex_iff ![0, 1, 2]).mpr ⟨rfl, rfl, rfl⟩, ?_, ?_⟩
    · intro i hi
      have hi0 : i = 0 := by
        fin_cases i
        · rfl
        · exact absurd hi (by decide)
        · exact absurd hi (by decide)
      subst hi0
      exact ⟨constTerm (0 : ℤ), Finset.mem_singleton_self _, hEval0.symm⟩
    · intro i hi
      have hi1 : i = 1 := by
        fin_cases i
        · exact absurd hi (by decide)
        · rfl
        · exact absurd hi (by decide)
      subst hi1
      exact ⟨constTerm (1 : ℤ),
        Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hEval1.symm⟩
  refine ⟨st3, ![0, 1, 2],
    .step hStep0 (.step hStep1 (.step hStep2
      (LooseningTrace.refl (M := ℤ) (q := hybridWitnessQuant)
        (U := hybridWitnessU) (P := hybridWitnessP) st3))),
    hSat3, ?_, ?_, ?_, ?_, rfl⟩
  · decide
  · decide
  · decide
  · decide

end Papers.arxiv_2506_22584

end
