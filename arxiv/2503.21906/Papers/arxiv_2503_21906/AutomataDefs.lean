module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anand Balakrishnan, Sheryl Paul, Simone
   Silvetti, Laura Nenzi, Jyotirmoy V. Deshmukh, "Monitoring Spatially Distributed
   Cyber-Physical Systems with Alternating Finite Automata", arXiv:2503.21906,
   https://arxiv.org/abs/2503.21906, DOI: https://doi.org/10.1145/3716863.3718033. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Automata.Acceptors.Acceptor
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Basic
public import Papers.arxiv_2503_21906.Algebra
public import Papers.arxiv_2503_21906.Polynomials
public import Papers.arxiv_2503_21906.STREL
public import Papers.arxiv_2503_21906.SpatialModel

/-!
# Alternating Automata Models and Negation Normal Form SpLTL

This module formalizes the automata models of Section 2.3 (`main.tex:834-879`) and Section 3.3
(`main.tex:1098-1244`) together with finite-trace Negation Normal Form SpLTL (`NNFSpLTL`) for
`arXiv:2503.21906`:

- `PosBoolForm Q`: positive Boolean formulas `B[Q]` (`main.tex:836-838`), their propositional
  satisfaction `Holds`, Boolean evaluation `eval`, finite folds `finsetOr`/`finsetAnd`, and
  multilinear-polynomial embedding `toPoly`.
- `AlternatingAutomaton Alph Q` (Definition `def:afa`, `main.tex:862-878`), with both tree-run
  acceptance `AcceptingRun` and Boolean evaluation `evalRun`, proved equivalent
  (`acceptingRun_iff_evalRun`), and a `Cslib.Automata.Acceptor` instance defining
  `Cslib.Automata.Acceptor.language`.
- `AlternatingWeightedAutomaton K Alph Q` (`main.tex:1133-1142`), forward polynomial execution
  `foldPoly` / `weight` (`main.tex:1259-1278`), backward state evaluation `evalState`, their exact
  equivalence (`weight_eq_eval_evalState`), and the Boolean embedding `ofAFA`.
- Negation Normal Form SpLTL (`NNFSpLTL`) with strong/weak next (`next`/`weakNext`), `tUntil`/
  `release`, and spatial operators (`reach`/`dualReach`, `escape`/`dualEscape`), proving exact
  De Morgan duality (`eval_dual`), finite-trace translation fidelity (`SpLTLFormula.eval_toNNF`),
  and the `2 * |sub(φ)|` NNF subformula bound (`SpLTLFormula.subformulas_toNNF_card_le`).
-/

public section

namespace Papers.arxiv_2503_21906

/-! ### Positive Boolean Formulas `B[Q]` -/

/-- Positive Boolean formulas `B[Q]` over variables `Q ∪ {⊤, ⊥}` using only `∧` and `∨`
(`main.tex:836-838`). -/
inductive PosBoolForm (Q : Type*) : Type _ where
  /-- Constant truth `⊤`. -/
  | top : PosBoolForm Q
  /-- Constant falsity `⊥`. -/
  | bot : PosBoolForm Q
  /-- State variable `q ∈ Q`. -/
  | var (q : Q) : PosBoolForm Q
  /-- Conjunction (universal branching) `θ₁ ∧ θ₂`. -/
  | and (θ₁ θ₂ : PosBoolForm Q) : PosBoolForm Q
  /-- Disjunction (existential branching) `θ₁ ∨ θ₂`. -/
  | or (θ₁ θ₂ : PosBoolForm Q) : PosBoolForm Q
  deriving DecidableEq

namespace PosBoolForm

variable {Q : Type*}

/-- Boolean evaluation of a positive Boolean formula under valuation `v : Q → Bool`. -/
def eval (v : Q → Bool) : PosBoolForm Q → Bool
  | .top => true
  | .bot => false
  | .var q => v q
  | .and θ₁ θ₂ => θ₁.eval v && θ₂.eval v
  | .or θ₁ θ₂ => θ₁.eval v || θ₂.eval v

/-- Evaluation of `PosBoolForm.top`. -/
@[simp] theorem eval_top (v : Q → Bool) : PosBoolForm.top.eval v = true := by
  unfold eval; rfl

/-- Evaluation of `PosBoolForm.bot`. -/
@[simp] theorem eval_bot (v : Q → Bool) : PosBoolForm.bot.eval v = false := by
  unfold eval; rfl

/-- Evaluation of `PosBoolForm.var`. -/
@[simp] theorem eval_var (v : Q → Bool) (q : Q) : (PosBoolForm.var q).eval v = v q := by
  unfold eval; rfl

/-- Evaluation of `PosBoolForm.and`. -/
@[simp] theorem eval_and (v : Q → Bool) (θ₁ θ₂ : PosBoolForm Q) :
    (PosBoolForm.and θ₁ θ₂).eval v = (θ₁.eval v && θ₂.eval v) := by
  conv_lhs => unfold eval

/-- Evaluation of `PosBoolForm.or`. -/
@[simp] theorem eval_or (v : Q → Bool) (θ₁ θ₂ : PosBoolForm Q) :
    (PosBoolForm.or θ₁ θ₂).eval v = (θ₁.eval v || θ₂.eval v) := by
  conv_lhs => unfold eval

/-- Propositional satisfaction of a positive Boolean formula under predicate `P : Q → Prop`,
representing existential (`∨`) and universal (`∧`) tree-branching obligations
(`main.tex:871-877`). -/
def Holds (P : Q → Prop) : PosBoolForm Q → Prop
  | .top => True
  | .bot => False
  | .var q => P q
  | .and θ₁ θ₂ => θ₁.Holds P ∧ θ₂.Holds P
  | .or θ₁ θ₂ => θ₁.Holds P ∨ θ₂.Holds P

/-- Propositional satisfaction of `PosBoolForm.top`. -/
@[simp] theorem holds_top (P : Q → Prop) : PosBoolForm.top.Holds P ↔ True := Iff.rfl

/-- Propositional satisfaction of `PosBoolForm.bot`. -/
@[simp] theorem holds_bot (P : Q → Prop) : PosBoolForm.bot.Holds P ↔ False := Iff.rfl

/-- Propositional satisfaction of `PosBoolForm.var`. -/
@[simp] theorem holds_var (P : Q → Prop) (q : Q) : (PosBoolForm.var q).Holds P ↔ P q := Iff.rfl

/-- Propositional satisfaction of `PosBoolForm.and`. -/
theorem holds_and (P : Q → Prop) (θ₁ θ₂ : PosBoolForm Q) :
    (PosBoolForm.and θ₁ θ₂).Holds P ↔ θ₁.Holds P ∧ θ₂.Holds P := Iff.rfl

/-- Propositional satisfaction of `PosBoolForm.or`. -/
theorem holds_or (P : Q → Prop) (θ₁ θ₂ : PosBoolForm Q) :
    (PosBoolForm.or θ₁ θ₂).Holds P ↔ θ₁.Holds P ∨ θ₂.Holds P := Iff.rfl

/-- Simultaneous substitution of positive Boolean formulas into `θ ∈ B[Q]`. -/
def subst (δ : Q → PosBoolForm Q) : PosBoolForm Q → PosBoolForm Q
  | .top => .top
  | .bot => .bot
  | .var q => δ q
  | .and θ₁ θ₂ => .and (θ₁.subst δ) (θ₂.subst δ)
  | .or θ₁ θ₂ => .or (θ₁.subst δ) (θ₂.subst δ)

/-- Finite disjunction of a `Finset` of positive Boolean formulas. -/
noncomputable def finsetOr {ι : Type*} (s : Finset ι) (f : ι → PosBoolForm Q) : PosBoolForm Q := by
  classical
  exact s.toList.foldr (fun i acc ↦ .or (f i) acc) .bot

/-- Finite conjunction of a `Finset` of positive Boolean formulas. -/
noncomputable def finsetAnd {ι : Type*} (s : Finset ι) (f : ι → PosBoolForm Q) : PosBoolForm Q := by
  classical
  exact s.toList.foldr (fun i acc ↦ .and (f i) acc) .top

/-- Evaluation commutes with simultaneous substitution `PosBoolForm.subst`. -/
@[simp]
theorem eval_subst (δ : Q → PosBoolForm Q) (v : Q → Bool) (θ : PosBoolForm Q) :
    (θ.subst δ).eval v = θ.eval (fun q ↦ (δ q).eval v) := by
  induction θ with
  | top | bot | var _ => rfl
  | and θ₁ θ₂ ih₁ ih₂ => simp [subst, ih₁, ih₂]
  | or θ₁ θ₂ ih₁ ih₂ => simp [subst, ih₁, ih₂]

/-- `Holds` agrees with Boolean `eval = true` when `P q ↔ v q = true`. -/
theorem holds_iff_eval_eq_true {P : Q → Prop} {v : Q → Bool}
    (hPv : ∀ q, P q ↔ v q = true) (θ : PosBoolForm Q) :
    θ.Holds P ↔ θ.eval v = true := by
  induction θ with
  | top => simp
  | bot => simp
  | var q => exact hPv q
  | and θ₁ θ₂ ih₁ ih₂ => simp [holds_and, ih₁, ih₂]
  | or θ₁ θ₂ ih₁ ih₂ => simp [holds_or, ih₁, ih₂]

/-- Evaluation of `finsetOr` matches `Finset.sup` in `Bool`. -/
@[simp]
theorem eval_finsetOr {ι : Type*} (s : Finset ι) (f : ι → PosBoolForm Q) (v : Q → Bool) :
    (finsetOr s f).eval v = s.sup fun i ↦ (f i).eval v := by
  classical
  have hfold : ∀ l : List ι,
      (l.foldr (fun i acc ↦ PosBoolForm.or (f i) acc) PosBoolForm.bot).eval v = true ↔
        ∃ i ∈ l, (f i).eval v = true := by
    intro l
    induction l with
    | nil => simp
    | cons a tl ih => simp [ih]
  have hsup : (s.sup fun i ↦ (f i).eval v) = true ↔ ∃ i ∈ s, (f i).eval v = true := by
    constructor
    · intro h
      by_contra hnone
      push Not at hnone
      have hle : (s.sup fun i ↦ (f i).eval v) ≤ false := by
        refine Finset.sup_le fun i hi ↦ ?_
        cases hv : (f i).eval v
        · exact le_rfl
        · exact (hnone i hi hv).elim
      rw [h] at hle
      exact Bool.false_ne_true (le_bot_iff.mp hle).symm
    · rintro ⟨i, hi, hv⟩
      have hle : (f i).eval v ≤ s.sup fun j ↦ (f j).eval v :=
        Finset.le_sup (f := fun j ↦ (f j).eval v) hi
      rw [hv] at hle
      exact top_le_iff.mp hle
  cases h1 : (finsetOr s f).eval v <;> cases h2 : (s.sup fun i ↦ (f i).eval v)
  · rfl
  · exfalso
    rcases hsup.mp h2 with ⟨i, hi, hfi⟩
    have ht : (finsetOr s f).eval v = true :=
      (hfold s.toList).mpr ⟨i, Finset.mem_toList.mpr hi, hfi⟩
    rw [h1] at ht
    exact Bool.false_ne_true ht
  · exfalso
    rcases (hfold s.toList).mp h1 with ⟨i, hi, hfi⟩
    have ht : (s.sup fun i ↦ (f i).eval v) = true := hsup.mpr ⟨i, Finset.mem_toList.mp hi, hfi⟩
    rw [h2] at ht
    exact Bool.false_ne_true ht
  · rfl

/-- Evaluation of `finsetAnd` matches `Finset.inf` in `Bool`. -/
@[simp]
theorem eval_finsetAnd {ι : Type*} (s : Finset ι) (f : ι → PosBoolForm Q) (v : Q → Bool) :
    (finsetAnd s f).eval v = s.inf fun i ↦ (f i).eval v := by
  classical
  have hfold : ∀ l : List ι,
      (l.foldr (fun i acc ↦ PosBoolForm.and (f i) acc) PosBoolForm.top).eval v = true ↔
        ∀ i ∈ l, (f i).eval v = true := by
    intro l
    induction l with
    | nil => simp
    | cons a tl ih => simp [ih]
  have hinf : (s.inf fun i ↦ (f i).eval v) = true ↔ ∀ i ∈ s, (f i).eval v = true := by
    change _ = (⊤ : Bool) ↔ _
    rw [eq_top_iff, Finset.le_inf_iff]
    constructor
    · intro h i hi; exact top_le_iff.mp (h i hi)
    · intro h i hi; rw [h i hi]; exact le_rfl
  cases h1 : (finsetAnd s f).eval v <;> cases h2 : (s.inf fun i ↦ (f i).eval v)
  · rfl
  · exfalso
    have hall := hinf.mp h2
    have ht : (finsetAnd s f).eval v = true :=
      (hfold s.toList).mpr fun i hi ↦ hall i (Finset.mem_toList.mp hi)
    rw [h1] at ht
    exact Bool.false_ne_true ht
  · exfalso
    have hall := (hfold s.toList).mp h1
    have ht : (s.inf fun i ↦ (f i).eval v) = true :=
      hinf.mpr fun i hi ↦ hall i (Finset.mem_toList.mpr hi)
    rw [h2] at ht
    exact Bool.false_ne_true ht
  · rfl

/-- Embedding a positive Boolean formula `θ ∈ B[Q]` into a `MultilinearPoly Bool Q`
(`main.tex:1103-1106`). -/
def toPoly [Fintype Q] [DecidableEq Q] : PosBoolForm Q → MultilinearPoly Bool Q
  | .top => MultilinearPoly.top
  | .bot => MultilinearPoly.bot
  | .var q => MultilinearPoly.var q
  | .and θ₁ θ₂ => θ₁.toPoly.mul θ₂.toPoly
  | .or θ₁ θ₂ => θ₁.toPoly.add θ₂.toPoly

/-- `toPoly` preserves Boolean evaluation identically. -/
@[simp]
theorem eval_toPoly [Fintype Q] [DecidableEq Q] (θ : PosBoolForm Q) (v : Q → Bool) :
    θ.toPoly.eval v = θ.eval v := by
  induction θ with
  | top => simp [toPoly]
  | bot => simp [toPoly]
  | var q => simp [toPoly]
  | and θ₁ θ₂ ih₁ ih₂ =>
    simp only [toPoly, MultilinearPoly.eval_mul, ih₁, ih₂, eval_and]
    cases θ₁.eval v <;> cases θ₂.eval v <;> rfl
  | or θ₁ θ₂ ih₁ ih₂ =>
    simp only [toPoly, MultilinearPoly.eval_add, ih₁, ih₂, eval_or]
    cases θ₁.eval v <;> cases θ₂.eval v <;> rfl

end PosBoolForm

/-! ### Alternating Finite Automata (Definition `def:afa`) -/

/-- An *alternating finite automaton* `A = (Alph, Q, q_0, Δ, F)` (Definition `def:afa`,
`main.tex:862-869`). -/
@[ext]
structure AlternatingAutomaton (Alph Q : Type*) where
  /-- Initial state `q_0 ∈ Q`. -/
  start : Q
  /-- Transition function `Δ : Q × Alph → B[Q]`. -/
  delta : Q → Alph → PosBoolForm Q
  /-- Accepting state set `F ⊆ Q`. -/
  accept : Set Q

namespace AlternatingAutomaton

variable {Alph Q : Type*}

/-- Existence of an accepting run tree of `A` starting from state `q` on input word `w`
(`main.tex:871-878`). -/
def AcceptingRun (A : AlternatingAutomaton Alph Q) : Q → List Alph → Prop
  | q, [] => q ∈ A.accept
  | q, a :: w => (A.delta q a).Holds fun q' ↦ A.AcceptingRun q' w

/-- `AcceptingRun` on the empty word tests membership in `A.accept`. -/
@[simp] theorem acceptingRun_nil (A : AlternatingAutomaton Alph Q) (q : Q) :
    A.AcceptingRun q [] ↔ q ∈ A.accept := Iff.rfl

/-- `AcceptingRun` on a nonempty word `a :: w` branches according to `A.delta q a`. -/
@[simp] theorem acceptingRun_cons (A : AlternatingAutomaton Alph Q) (q : Q) (a : Alph)
    (w : List Alph) :
    A.AcceptingRun q (a :: w) ↔ (A.delta q a).Holds fun q' ↦ A.AcceptingRun q' w := Iff.rfl

/-- Forward formula-substitution step `θ ↦ θ[q ↦ Δ(q, a)]` folded across a word `w`. -/
def foldForm (A : AlternatingAutomaton Alph Q) : PosBoolForm Q → List Alph → PosBoolForm Q
  | θ, [] => θ
  | θ, a :: w => A.foldForm (θ.subst fun q ↦ A.delta q a) w

/-- Boolean evaluation of `A` starting from `q` on word `w` given a decidable acceptance
indicator `acc : Q → Bool`. -/
def evalRun (A : AlternatingAutomaton Alph Q) (acc : Q → Bool) : Q → List Alph → Bool
  | q, [] => acc q
  | q, a :: w => (A.delta q a).eval fun q' ↦ A.evalRun acc q' w

/-- `evalRun` on the empty word returns `acc q`. -/
@[simp] theorem evalRun_nil (A : AlternatingAutomaton Alph Q) (acc : Q → Bool) (q : Q) :
    A.evalRun acc q [] = acc q := by
  unfold evalRun; rfl

/-- `evalRun` on `a :: w` evaluates `A.delta q a` at the suffix values. -/
@[simp] theorem evalRun_cons (A : AlternatingAutomaton Alph Q) (acc : Q → Bool) (q : Q) (a : Alph)
    (w : List Alph) :
    A.evalRun acc q (a :: w) = (A.delta q a).eval fun q' ↦ A.evalRun acc q' w := by
  conv_lhs => unfold evalRun

/-- Forward formula-substitution acceptance agrees with backward `evalRun`. -/
theorem eval_foldForm (A : AlternatingAutomaton Alph Q) (acc : Q → Bool) :
    ∀ (w : List Alph) (θ : PosBoolForm Q),
      (A.foldForm θ w).eval acc = θ.eval fun q ↦ A.evalRun acc q w
  | [], θ => rfl
  | a :: w, θ => by
    simp only [foldForm, eval_foldForm A acc w, PosBoolForm.eval_subst, evalRun_cons]

/-- Tree-run acceptance `AcceptingRun` is equivalent to Boolean evaluation `evalRun = true`. -/
theorem acceptingRun_iff_evalRun (A : AlternatingAutomaton Alph Q) (acc : Q → Bool)
    (hacc : ∀ q, q ∈ A.accept ↔ acc q = true) :
    ∀ (w : List Alph) (q : Q), A.AcceptingRun q w ↔ A.evalRun acc q w = true
  | [], q => hacc q
  | a :: w, q => by
    simp only [acceptingRun_cons, evalRun_cons]
    exact PosBoolForm.holds_iff_eval_eq_true (fun q' ↦ acceptingRun_iff_evalRun A acc hacc w q')
      (A.delta q a)

/-- `Cslib.Automata.Acceptor` instance for `AlternatingAutomaton`, providing `Acceptor.language`
for `L(A)` (`main.tex:1071`). -/
instance instAcceptor : Cslib.Automata.Acceptor (AlternatingAutomaton Alph Q) Alph where
  Accepts A w := A.AcceptingRun A.start w

/-- Membership in `Cslib.Automata.Acceptor.language A` is equivalent to
`A.AcceptingRun A.start w`. -/
theorem mem_language_iff (A : AlternatingAutomaton Alph Q) (w : List Alph) :
    w ∈ Cslib.Automata.Acceptor.language A ↔ A.AcceptingRun A.start w :=
  Iff.rfl

end AlternatingAutomaton

/-! ### Alternating Weighted Automata (`main.tex:1133-1244`) -/

/-- An *alternating weighted automaton* `A = (Alph, Q, Δ, α, β)` over a bounded distributive
lattice / De Morgan algebra `K` (`main.tex:1133-1142`). -/
@[ext]
structure AlternatingWeightedAutomaton (K Alph Q : Type*) where
  /-- Transition function `Δ : Q × Alph → K[Q]`. -/
  delta : Q → Alph → MultilinearPoly K Q
  /-- Initial weight polynomial `α ∈ K[Q]`. -/
  init : MultilinearPoly K Q
  /-- Terminal weighting function `β : Q → K`. -/
  term : Q → K

namespace AlternatingWeightedAutomaton

variable {K Alph Q : Type*} [DistribLattice K] [BoundedOrder K]

/-- Forward polynomial state evolution `θ ↦ θ(Δ(q_1, S), ..., Δ(q_{|Q|}, S))` along trace `σ`
(`main.tex:1259-1269`). -/
noncomputable def foldPoly [Fintype Q] [DecidableEq Q]
    (A : AlternatingWeightedAutomaton K Alph Q) :
    MultilinearPoly K Q → List Alph → MultilinearPoly K Q
  | θ, [] => θ
  | θ, a :: w => A.foldPoly (θ.compose fun q ↦ A.delta q a) w

/-- `foldPoly` on the empty word returns `θ`. -/
@[simp] theorem foldPoly_nil [Fintype Q] [DecidableEq Q]
    (A : AlternatingWeightedAutomaton K Alph Q) (θ : MultilinearPoly K Q) :
    A.foldPoly θ [] = θ := by
  unfold foldPoly; rfl

/-- `foldPoly` on `a :: w` composes `θ` with `A.delta · a` and continues on `w`. -/
@[simp] theorem foldPoly_cons [Fintype Q] [DecidableEq Q]
    (A : AlternatingWeightedAutomaton K Alph Q) (θ : MultilinearPoly K Q) (a : Alph)
    (w : List Alph) :
    A.foldPoly θ (a :: w) = A.foldPoly (θ.compose fun q ↦ A.delta q a) w := by
  conv_lhs => unfold foldPoly

/-- Weight `w_A(σ) = (foldPoly α σ)(β)` assigned by `A` to a trace `σ` (`main.tex:1235, 1274`). -/
noncomputable def weight [Fintype Q] [DecidableEq Q]
    (A : AlternatingWeightedAutomaton K Alph Q) (σ : List Alph) : K :=
  (A.foldPoly A.init σ).eval A.term

/-- Automaton weight equals evaluating `A.foldPoly A.init σ` at `A.term`. -/
theorem weight_eq_eval_foldPoly [Fintype Q] [DecidableEq Q]
    (A : AlternatingWeightedAutomaton K Alph Q) (σ : List Alph) :
    A.weight σ = (A.foldPoly A.init σ).eval A.term := by
  unfold weight; rfl

/-- Backward state evaluation `evalState q σ` recursively applying `Δ` and terminating at `β`. -/
def evalState [Fintype Q] (A : AlternatingWeightedAutomaton K Alph Q) : Q → List Alph → K
  | q, [] => A.term q
  | q, a :: w => (A.delta q a).eval fun q' ↦ A.evalState q' w

/-- `evalState` on the empty word returns `A.term q`. -/
@[simp] theorem evalState_nil [Fintype Q] (A : AlternatingWeightedAutomaton K Alph Q) (q : Q) :
    A.evalState q [] = A.term q := by
  unfold evalState; rfl

/-- `evalState` on `a :: w` evaluates `A.delta q a` at the suffix values. -/
@[simp] theorem evalState_cons [Fintype Q] (A : AlternatingWeightedAutomaton K Alph Q) (q : Q)
    (a : Alph) (w : List Alph) :
    A.evalState q (a :: w) = (A.delta q a).eval fun q' ↦ A.evalState q' w := by
  conv_lhs => unfold evalState

/-- Forward polynomial execution equals backward recursive state evaluation for every initial
polynomial `θ` and input word `σ` (`main.tex:1264-1275`). -/
theorem eval_foldPoly_eq_evalState [Fintype Q] [DecidableEq Q]
    (A : AlternatingWeightedAutomaton K Alph Q) :
    ∀ (σ : List Alph) (θ : MultilinearPoly K Q),
      (A.foldPoly θ σ).eval A.term = θ.eval fun q ↦ A.evalState q σ
  | [], θ => rfl
  | a :: w, θ => by
    simp only [foldPoly_cons, eval_foldPoly_eq_evalState A w, MultilinearPoly.eval_compose,
      evalState_cons]

/-- The automaton weight `A.weight σ` equals evaluating `A.init` at `fun q ↦ A.evalState q σ`. -/
theorem weight_eq_eval_evalState [Fintype Q] [DecidableEq Q]
    (A : AlternatingWeightedAutomaton K Alph Q) (σ : List Alph) :
    A.weight σ = A.init.eval fun q ↦ A.evalState q σ :=
  A.eval_foldPoly_eq_evalState σ A.init

/-- Embedding any Boolean `AlternatingAutomaton Alph Q` with indicator `acc : Q → Bool` into an
`AlternatingWeightedAutomaton Bool Alph Q`. -/
def ofAFA [Fintype Q] [DecidableEq Q]
    (A : AlternatingAutomaton Alph Q) (acc : Q → Bool) :
    AlternatingWeightedAutomaton Bool Alph Q where
  delta q a := (A.delta q a).toPoly
  init := MultilinearPoly.var A.start
  term := acc

/-- The Boolean AWA embedding reproduces `AlternatingAutomaton.evalRun` identically. -/
theorem ofAFA_weight_eq_evalRun [Fintype Q] [DecidableEq Q]
    (A : AlternatingAutomaton Alph Q) (acc : Q → Bool) (σ : List Alph) :
    (ofAFA A acc).weight σ = A.evalRun acc A.start σ := by
  rw [weight_eq_eval_evalState]
  simp only [ofAFA, MultilinearPoly.eval_var]
  have hst : ∀ (w : List Alph) (q : Q), (ofAFA A acc).evalState q w = A.evalRun acc q w := by
    intro w
    induction w with
    | nil => intro q; rfl
    | cons a w ih =>
      intro q
      rw [evalState_cons, AlternatingAutomaton.evalRun_cons]
      simp only [ih]
      simp [ofAFA]
  exact hst σ A.start

end AlternatingWeightedAutomaton

/-! ### Negation Normal Form SpLTL (`NNFSpLTL`) -/

/-- Negation Normal Form (NNF) for finite-trace SpLTL, equipped with De Morgan duals for every
temporal and spatial operator: strong next `next` ↔ weak next `weakNext`, `tUntil` ↔ `release`,
`reach` ↔ `dualReach`, and `escape` ↔ `dualEscape`. -/
inductive NNFSpLTL (A F D : Type*) : Type _ where
  /-- Constant truth `⊤`. -/
  | top : NNFSpLTL A F D
  /-- Constant falsity `⊥`. -/
  | bot : NNFSpLTL A F D
  /-- Atomic literal (`pos = true` for `μ`, `pos = false` for `¬μ`). -/
  | lit (pos : Bool) (μ : A) : NNFSpLTL A F D
  /-- Conjunction `ψ₁ ∧ ψ₂`. -/
  | and (ψ₁ ψ₂ : NNFSpLTL A F D) : NNFSpLTL A F D
  /-- Disjunction `ψ₁ ∨ ψ₂`. -/
  | or (ψ₁ ψ₂ : NNFSpLTL A F D) : NNFSpLTL A F D
  /-- Strong finite-trace next `○ ψ` (`⊥` at the last time step). -/
  | next (ψ : NNFSpLTL A F D) : NNFSpLTL A F D
  /-- Weak finite-trace next `○̃ ψ` (`⊤` at the last time step), De Morgan dual of `next`. -/
  | weakNext (ψ : NNFSpLTL A F D) : NNFSpLTL A F D
  /-- Untimed temporal until `ψ₁ U ψ₂`. -/
  | tUntil (ψ₁ ψ₂ : NNFSpLTL A F D) : NNFSpLTL A F D
  /-- Untimed temporal release `ψ₁ R ψ₂`, De Morgan dual of `tUntil`. -/
  | release (ψ₁ ψ₂ : NNFSpLTL A F D) : NNFSpLTL A F D
  /-- Spatial reach `ψ₁ R^f_{[d₁, d₂]} ψ₂`. -/
  | reach (d₁ d₂ : D) (f : F) (ψ₁ ψ₂ : NNFSpLTL A F D) : NNFSpLTL A F D
  /-- De Morgan dual of spatial reach. -/
  | dualReach (d₁ d₂ : D) (f : F) (ψ₁ ψ₂ : NNFSpLTL A F D) : NNFSpLTL A F D
  /-- Spatial escape `E^f_{[d₁, d₂]} ψ`. -/
  | escape (d₁ d₂ : D) (f : F) (ψ : NNFSpLTL A F D) : NNFSpLTL A F D
  /-- De Morgan dual of spatial escape. -/
  | dualEscape (d₁ d₂ : D) (f : F) (ψ : NNFSpLTL A F D) : NNFSpLTL A F D
  deriving DecidableEq

namespace NNFSpLTL

variable {A F D : Type*}

/-- De Morgan dual involution on `NNFSpLTL`. -/
def dual : NNFSpLTL A F D → NNFSpLTL A F D
  | .top => .bot
  | .bot => .top
  | .lit pos μ => .lit (!pos) μ
  | .and ψ₁ ψ₂ => .or ψ₁.dual ψ₂.dual
  | .or ψ₁ ψ₂ => .and ψ₁.dual ψ₂.dual
  | .next ψ => .weakNext ψ.dual
  | .weakNext ψ => .next ψ.dual
  | .tUntil ψ₁ ψ₂ => .release ψ₁.dual ψ₂.dual
  | .release ψ₁ ψ₂ => .tUntil ψ₁.dual ψ₂.dual
  | .reach d₁ d₂ f ψ₁ ψ₂ => .dualReach d₁ d₂ f ψ₁.dual ψ₂.dual
  | .dualReach d₁ d₂ f ψ₁ ψ₂ => .reach d₁ d₂ f ψ₁.dual ψ₂.dual
  | .escape d₁ d₂ f ψ => .dualEscape d₁ d₂ f ψ.dual
  | .dualEscape d₁ d₂ f ψ => .escape d₁ d₂ f ψ.dual

/-- `NNFSpLTL.dual` is an involution. -/
@[simp]
theorem dual_dual (ψ : NNFSpLTL A F D) : ψ.dual.dual = ψ := by
  induction ψ with
  | top | bot => rfl
  | lit pos μ => cases pos <;> rfl
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | tUntil _ _ ih₁ ih₂ | release _ _ ih₁ ih₂
  | reach _ _ _ _ _ ih₁ ih₂ | dualReach _ _ _ _ _ ih₁ ih₂ =>
    simp [dual, ih₁, ih₂]
  | next _ ih | weakNext _ ih | escape _ _ _ _ ih | dualEscape _ _ _ _ ih =>
    simp [dual, ih]

/-- Finite set of all syntactic subformulas of an NNF SpLTL formula. -/
noncomputable def subformulas (ψ : NNFSpLTL A F D) : Finset (NNFSpLTL A F D) := by
  classical
  exact match ψ with
  | .top | .bot | .lit _ _ => {ψ}
  | .next φ | .weakNext φ | .escape _ _ _ φ | .dualEscape _ _ _ φ =>
    insert ψ φ.subformulas
  | .and φ₁ φ₂ | .or φ₁ φ₂ | .tUntil φ₁ φ₂ | .release φ₁ φ₂
  | .reach _ _ _ φ₁ φ₂ | .dualReach _ _ _ φ₁ φ₂ =>
    insert ψ (φ₁.subformulas ∪ φ₂.subformulas)

/-- Every NNF formula belongs to its own subformula set. -/
theorem self_mem_subformulas (ψ : NNFSpLTL A F D) : ψ ∈ ψ.subformulas := by
  classical
  cases ψ <;> simp [subformulas]

/-- Subformula closure is transitive: `χ ∈ ψ.subformulas` implies
`χ.subformulas ⊆ ψ.subformulas`. -/
theorem subformulas_subset_of_mem {ψ χ : NNFSpLTL A F D} (h : χ ∈ ψ.subformulas) :
    χ.subformulas ⊆ ψ.subformulas := by
  classical
  induction ψ with
  | top | bot | lit _ _ =>
    simp only [subformulas, Finset.mem_singleton] at h
    subst h
    exact Finset.Subset.refl _
  | next φ ih | weakNext φ ih | escape _ _ _ φ ih | dualEscape _ _ _ φ ih =>
    simp only [subformulas, Finset.mem_insert] at h
    rcases h with rfl | hφ
    · exact Finset.Subset.refl _
    · exact (ih hφ).trans (by intro x hx; simp [subformulas, hx])
  | and φ₁ φ₂ ih₁ ih₂ | or φ₁ φ₂ ih₁ ih₂ | tUntil φ₁ φ₂ ih₁ ih₂ | release φ₁ φ₂ ih₁ ih₂
  | reach _ _ _ φ₁ φ₂ ih₁ ih₂ | dualReach _ _ _ φ₁ φ₂ ih₁ ih₂ =>
    simp only [subformulas, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | h1 | h2
    · exact Finset.Subset.refl _
    · exact (ih₁ h1).trans (by intro x hx; simp [subformulas, hx])
    · exact (ih₂ h2).trans (by intro x hx; simp [subformulas, hx])

/-- Both children of `and` lie in any subformula closure containing `and ψ₁ ψ₂`. -/
theorem mem_subformulas_of_and {φ ψ₁ ψ₂ : NNFSpLTL A F D} (h : .and ψ₁ ψ₂ ∈ φ.subformulas) :
    ψ₁ ∈ φ.subformulas ∧ ψ₂ ∈ φ.subformulas := by
  classical
  have hsub := subformulas_subset_of_mem h
  exact ⟨hsub (by simp [subformulas, self_mem_subformulas]),
    hsub (by simp [subformulas, self_mem_subformulas])⟩

/-- Both children of `or` lie in any subformula closure containing `or ψ₁ ψ₂`. -/
theorem mem_subformulas_of_or {φ ψ₁ ψ₂ : NNFSpLTL A F D} (h : .or ψ₁ ψ₂ ∈ φ.subformulas) :
    ψ₁ ∈ φ.subformulas ∧ ψ₂ ∈ φ.subformulas := by
  classical
  have hsub := subformulas_subset_of_mem h
  exact ⟨hsub (by simp [subformulas, self_mem_subformulas]),
    hsub (by simp [subformulas, self_mem_subformulas])⟩

/-- The child of `next` lies in any subformula closure containing `next ψ`. -/
theorem mem_subformulas_of_next {φ ψ : NNFSpLTL A F D} (h : .next ψ ∈ φ.subformulas) :
    ψ ∈ φ.subformulas := by
  classical
  exact subformulas_subset_of_mem h (by simp [subformulas, self_mem_subformulas])

/-- The child of `weakNext` lies in any subformula closure containing `weakNext ψ`. -/
theorem mem_subformulas_of_weakNext {φ ψ : NNFSpLTL A F D} (h : .weakNext ψ ∈ φ.subformulas) :
    ψ ∈ φ.subformulas := by
  classical
  exact subformulas_subset_of_mem h (by simp [subformulas, self_mem_subformulas])

/-- Both children of `tUntil` lie in any subformula closure containing `tUntil ψ₁ ψ₂`. -/
theorem mem_subformulas_of_tUntil {φ ψ₁ ψ₂ : NNFSpLTL A F D} (h : .tUntil ψ₁ ψ₂ ∈ φ.subformulas) :
    ψ₁ ∈ φ.subformulas ∧ ψ₂ ∈ φ.subformulas := by
  classical
  have hsub := subformulas_subset_of_mem h
  exact ⟨hsub (by simp [subformulas, self_mem_subformulas]),
    hsub (by simp [subformulas, self_mem_subformulas])⟩

/-- Both children of `release` lie in any subformula closure containing `release ψ₁ ψ₂`. -/
theorem mem_subformulas_of_release {φ ψ₁ ψ₂ : NNFSpLTL A F D}
    (h : .release ψ₁ ψ₂ ∈ φ.subformulas) :
    ψ₁ ∈ φ.subformulas ∧ ψ₂ ∈ φ.subformulas := by
  classical
  have hsub := subformulas_subset_of_mem h
  exact ⟨hsub (by simp [subformulas, self_mem_subformulas]),
    hsub (by simp [subformulas, self_mem_subformulas])⟩

/-- Both children of `reach` lie in any subformula closure containing `reach d₁ d₂ f ψ₁ ψ₂`. -/
theorem mem_subformulas_of_reach {φ ψ₁ ψ₂ : NNFSpLTL A F D} {d₁ d₂ : D} {f : F}
    (h : .reach d₁ d₂ f ψ₁ ψ₂ ∈ φ.subformulas) :
    ψ₁ ∈ φ.subformulas ∧ ψ₂ ∈ φ.subformulas := by
  classical
  have hsub := subformulas_subset_of_mem h
  exact ⟨hsub (by simp [subformulas, self_mem_subformulas]),
    hsub (by simp [subformulas, self_mem_subformulas])⟩

/-- Both children of `dualReach` lie in any subformula closure containing
`dualReach d₁ d₂ f ψ₁ ψ₂`. -/
theorem mem_subformulas_of_dualReach {φ ψ₁ ψ₂ : NNFSpLTL A F D} {d₁ d₂ : D} {f : F}
    (h : .dualReach d₁ d₂ f ψ₁ ψ₂ ∈ φ.subformulas) :
    ψ₁ ∈ φ.subformulas ∧ ψ₂ ∈ φ.subformulas := by
  classical
  have hsub := subformulas_subset_of_mem h
  exact ⟨hsub (by simp [subformulas, self_mem_subformulas]),
    hsub (by simp [subformulas, self_mem_subformulas])⟩

/-- The child of `escape` lies in any subformula closure containing `escape d₁ d₂ f ψ`. -/
theorem mem_subformulas_of_escape {φ ψ : NNFSpLTL A F D} {d₁ d₂ : D} {f : F}
    (h : .escape d₁ d₂ f ψ ∈ φ.subformulas) :
    ψ ∈ φ.subformulas := by
  classical
  exact subformulas_subset_of_mem h (by simp [subformulas, self_mem_subformulas])

/-- The child of `dualEscape` lies in any subformula closure containing `dualEscape d₁ d₂ f ψ`. -/
theorem mem_subformulas_of_dualEscape {φ ψ : NNFSpLTL A F D} {d₁ d₂ : D} {f : F}
    (h : .dualEscape d₁ d₂ f ψ ∈ φ.subformulas) :
    ψ ∈ φ.subformulas := by
  classical
  exact subformulas_subset_of_mem h (by simp [subformulas, self_mem_subformulas])

/-- Quantitative algebraic semantics of `NNFSpLTL` over any `DeMorganAlgebra K` at time `t`. -/
def eval {L W K : Type*} [Fintype L] [DecidableEq L] [DistanceDomain D] [DeMorganAlgebra K]
    (distFn : F → W → D) (ν : Labeling L W A K) (σ : Trace L W) :
    NNFSpLTL A F D → L → ℕ → K
  | .top, _, _ => ⊤
  | .bot, _, _ => ⊥
  | .lit true μ, l, t => if h : t < σ.length then ν σ[t] l μ else ⊥
  | .lit false μ, l, t =>
    if h : t < σ.length then DeMorganAlgebra.dmNeg (ν σ[t] l μ) else ⊤
  | .and ψ₁ ψ₂, l, t => ψ₁.eval distFn ν σ l t ⊓ ψ₂.eval distFn ν σ l t
  | .or ψ₁ ψ₂, l, t => ψ₁.eval distFn ν σ l t ⊔ ψ₂.eval distFn ν σ l t
  | .next ψ, l, t => if t + 1 < σ.length then ψ.eval distFn ν σ l (t + 1) else ⊥
  | .weakNext ψ, l, t => if t + 1 < σ.length then ψ.eval distFn ν σ l (t + 1) else ⊤
  | .tUntil ψ₁ ψ₂, l, t =>
    (Finset.Ico t σ.length).sup fun t' ↦
      ψ₂.eval distFn ν σ l t' ⊓
        (Finset.Ico t t').inf fun t'' ↦ ψ₁.eval distFn ν σ l t''
  | .release ψ₁ ψ₂, l, t =>
    (Finset.Ico t σ.length).inf fun t' ↦
      ψ₂.eval distFn ν σ l t' ⊔
        (Finset.Ico t t').sup fun t'' ↦ ψ₁.eval distFn ν σ l t''
  | .reach d₁ d₂ f ψ₁ ψ₂, l, t =>
    if h : t < σ.length then
      (routesFrom σ[t] l).sup fun τ ↦
        (Finset.univ : Finset (Fin τ.nodes.length)).sup fun i ↦
          if d₁ ≤ τ.prefixDistance (distFn f) i.val ∧
              τ.prefixDistance (distFn f) i.val ≤ d₂ then
            ψ₂.eval distFn ν σ τ.nodes[i] t ⊓
              (Finset.univ.filter fun j : Fin τ.nodes.length ↦ j.val < i.val).inf fun j ↦
                ψ₁.eval distFn ν σ τ.nodes[j] t
          else ⊥
    else ⊥
  | .dualReach d₁ d₂ f ψ₁ ψ₂, l, t =>
    if h : t < σ.length then
      (routesFrom σ[t] l).inf fun τ ↦
        (Finset.univ : Finset (Fin τ.nodes.length)).inf fun i ↦
          if d₁ ≤ τ.prefixDistance (distFn f) i.val ∧
              τ.prefixDistance (distFn f) i.val ≤ d₂ then
            ψ₂.eval distFn ν σ τ.nodes[i] t ⊔
              (Finset.univ.filter fun j : Fin τ.nodes.length ↦ j.val < i.val).sup fun j ↦
                ψ₁.eval distFn ν σ τ.nodes[j] t
          else ⊤
    else ⊤
  | .escape d₁ d₂ f ψ, l, t =>
    if h : t < σ.length then
      (routesFrom σ[t] l).sup fun τ ↦
        (Finset.univ : Finset (Fin τ.nodes.length)).sup fun j ↦
          if d₁ ≤ σ[t].shortestDistance (distFn f) l τ.nodes[j] ∧
              σ[t].shortestDistance (distFn f) l τ.nodes[j] ≤ d₂ then
            (Finset.univ.filter fun i : Fin τ.nodes.length ↦ i.val ≤ j.val).inf fun i ↦
              ψ.eval distFn ν σ τ.nodes[i] t
          else ⊥
    else ⊥
  | .dualEscape d₁ d₂ f ψ, l, t =>
    if h : t < σ.length then
      (routesFrom σ[t] l).inf fun τ ↦
        (Finset.univ : Finset (Fin τ.nodes.length)).inf fun j ↦
          if d₁ ≤ σ[t].shortestDistance (distFn f) l τ.nodes[j] ∧
              σ[t].shortestDistance (distFn f) l τ.nodes[j] ≤ d₂ then
            (Finset.univ.filter fun i : Fin τ.nodes.length ↦ i.val ≤ j.val).sup fun i ↦
              ψ.eval distFn ν σ τ.nodes[i] t
          else ⊤
    else ⊤

section EvalSimp

variable {L W K : Type*} [Fintype L] [DecidableEq L] [DistanceDomain D] [DeMorganAlgebra K]

/-- Semantics of `NNFSpLTL.top`. -/
@[simp] theorem eval_top (distFn : F → W → D) (ν : Labeling L W A K) (σ : Trace L W) (l : L)
    (t : ℕ) : (NNFSpLTL.top : NNFSpLTL A F D).eval distFn ν σ l t = ⊤ := by
  unfold eval; rfl

/-- Semantics of `NNFSpLTL.bot`. -/
@[simp] theorem eval_bot (distFn : F → W → D) (ν : Labeling L W A K) (σ : Trace L W) (l : L)
    (t : ℕ) : (NNFSpLTL.bot : NNFSpLTL A F D).eval distFn ν σ l t = ⊥ := by
  unfold eval; rfl

/-- Semantics of positive atomic literal `NNFSpLTL.lit true μ`. -/
@[simp] theorem eval_lit_true (distFn : F → W → D) (ν : Labeling L W A K) (σ : Trace L W)
    (μ : A) (l : L) (t : ℕ) :
    (NNFSpLTL.lit true μ : NNFSpLTL A F D).eval distFn ν σ l t =
      if h : t < σ.length then ν σ[t] l μ else ⊥ := by
  conv_lhs => unfold eval

/-- Semantics of negated atomic literal `NNFSpLTL.lit false μ`. -/
@[simp] theorem eval_lit_false (distFn : F → W → D) (ν : Labeling L W A K) (σ : Trace L W)
    (μ : A) (l : L) (t : ℕ) :
    (NNFSpLTL.lit false μ : NNFSpLTL A F D).eval distFn ν σ l t =
      if h : t < σ.length then DeMorganAlgebra.dmNeg (ν σ[t] l μ) else ⊤ := by
  conv_lhs => unfold eval

/-- Semantics of `NNFSpLTL.and`. -/
@[simp] theorem eval_and (distFn : F → W → D) (ν : Labeling L W A K) (σ : Trace L W)
    (ψ₁ ψ₂ : NNFSpLTL A F D) (l : L) (t : ℕ) :
    (NNFSpLTL.and ψ₁ ψ₂).eval distFn ν σ l t =
      ψ₁.eval distFn ν σ l t ⊓ ψ₂.eval distFn ν σ l t := by
  conv_lhs => unfold eval

/-- Semantics of `NNFSpLTL.or`. -/
@[simp] theorem eval_or (distFn : F → W → D) (ν : Labeling L W A K) (σ : Trace L W)
    (ψ₁ ψ₂ : NNFSpLTL A F D) (l : L) (t : ℕ) :
    (NNFSpLTL.or ψ₁ ψ₂).eval distFn ν σ l t =
      ψ₁.eval distFn ν σ l t ⊔ ψ₂.eval distFn ν σ l t := by
  conv_lhs => unfold eval

/-- Semantics of `NNFSpLTL.next`. -/
@[simp] theorem eval_next (distFn : F → W → D) (ν : Labeling L W A K) (σ : Trace L W)
    (ψ : NNFSpLTL A F D) (l : L) (t : ℕ) :
    (NNFSpLTL.next ψ).eval distFn ν σ l t =
      if t + 1 < σ.length then ψ.eval distFn ν σ l (t + 1) else ⊥ := by
  conv_lhs => unfold eval

/-- Semantics of `NNFSpLTL.weakNext`. -/
@[simp] theorem eval_weakNext (distFn : F → W → D) (ν : Labeling L W A K) (σ : Trace L W)
    (ψ : NNFSpLTL A F D) (l : L) (t : ℕ) :
    (NNFSpLTL.weakNext ψ).eval distFn ν σ l t =
      if t + 1 < σ.length then ψ.eval distFn ν σ l (t + 1) else ⊤ := by
  conv_lhs => unfold eval

/-- Semantics of `NNFSpLTL.reach`. -/
@[simp] theorem eval_reach (distFn : F → W → D) (ν : Labeling L W A K) (σ : Trace L W)
    (d₁ d₂ : D) (f : F) (ψ₁ ψ₂ : NNFSpLTL A F D) (l : L) (t : ℕ) :
    (NNFSpLTL.reach d₁ d₂ f ψ₁ ψ₂).eval distFn ν σ l t =
      if h : t < σ.length then
        (routesFrom σ[t] l).sup fun τ ↦
          (Finset.univ : Finset (Fin τ.nodes.length)).sup fun i ↦
            if d₁ ≤ τ.prefixDistance (distFn f) i.val ∧
                τ.prefixDistance (distFn f) i.val ≤ d₂ then
              ψ₂.eval distFn ν σ τ.nodes[i] t ⊓
                (Finset.univ.filter fun j : Fin τ.nodes.length ↦ j.val < i.val).inf fun j ↦
                  ψ₁.eval distFn ν σ τ.nodes[j] t
            else ⊥
      else ⊥ := by
  conv_lhs => unfold eval

/-- Semantics of `NNFSpLTL.dualReach`. -/
@[simp] theorem eval_dualReach (distFn : F → W → D) (ν : Labeling L W A K) (σ : Trace L W)
    (d₁ d₂ : D) (f : F) (ψ₁ ψ₂ : NNFSpLTL A F D) (l : L) (t : ℕ) :
    (NNFSpLTL.dualReach d₁ d₂ f ψ₁ ψ₂).eval distFn ν σ l t =
      if h : t < σ.length then
        (routesFrom σ[t] l).inf fun τ ↦
          (Finset.univ : Finset (Fin τ.nodes.length)).inf fun i ↦
            if d₁ ≤ τ.prefixDistance (distFn f) i.val ∧
                τ.prefixDistance (distFn f) i.val ≤ d₂ then
              ψ₂.eval distFn ν σ τ.nodes[i] t ⊔
                (Finset.univ.filter fun j : Fin τ.nodes.length ↦ j.val < i.val).sup fun j ↦
                  ψ₁.eval distFn ν σ τ.nodes[j] t
            else ⊤
      else ⊤ := by
  conv_lhs => unfold eval

/-- Semantics of `NNFSpLTL.escape`. -/
@[simp] theorem eval_escape (distFn : F → W → D) (ν : Labeling L W A K) (σ : Trace L W)
    (d₁ d₂ : D) (f : F) (ψ : NNFSpLTL A F D) (l : L) (t : ℕ) :
    (NNFSpLTL.escape d₁ d₂ f ψ).eval distFn ν σ l t =
      if h : t < σ.length then
        (routesFrom σ[t] l).sup fun τ ↦
          (Finset.univ : Finset (Fin τ.nodes.length)).sup fun j ↦
            if d₁ ≤ σ[t].shortestDistance (distFn f) l τ.nodes[j] ∧
                σ[t].shortestDistance (distFn f) l τ.nodes[j] ≤ d₂ then
              (Finset.univ.filter fun i : Fin τ.nodes.length ↦ i.val ≤ j.val).inf fun i ↦
                ψ.eval distFn ν σ τ.nodes[i] t
            else ⊥
      else ⊥ := by
  conv_lhs => unfold eval

/-- Semantics of `NNFSpLTL.dualEscape`. -/
@[simp] theorem eval_dualEscape (distFn : F → W → D) (ν : Labeling L W A K) (σ : Trace L W)
    (d₁ d₂ : D) (f : F) (ψ : NNFSpLTL A F D) (l : L) (t : ℕ) :
    (NNFSpLTL.dualEscape d₁ d₂ f ψ).eval distFn ν σ l t =
      if h : t < σ.length then
        (routesFrom σ[t] l).inf fun τ ↦
          (Finset.univ : Finset (Fin τ.nodes.length)).inf fun j ↦
            if d₁ ≤ σ[t].shortestDistance (distFn f) l τ.nodes[j] ∧
                σ[t].shortestDistance (distFn f) l τ.nodes[j] ≤ d₂ then
              (Finset.univ.filter fun i : Fin τ.nodes.length ↦ i.val ≤ j.val).sup fun i ↦
                ψ.eval distFn ν σ τ.nodes[i] t
            else ⊤
      else ⊤ := by
  conv_lhs => unfold eval

end EvalSimp

/-- Exact De Morgan duality of `NNFSpLTL.dual` over every `DeMorganAlgebra K`. -/
theorem eval_dual {L W K : Type*} [Fintype L] [DecidableEq L] [DistanceDomain D]
    [DeMorganAlgebra K] (distFn : F → W → D) (ν : Labeling L W A K) (σ : Trace L W)
    (ψ : NNFSpLTL A F D) :
    ∀ (l : L) (t : ℕ),
      ψ.dual.eval distFn ν σ l t = DeMorganAlgebra.dmNeg (ψ.eval distFn ν σ l t) := by
  induction ψ with
  | top => intro _ _; simp [dual]
  | bot => intro _ _; simp [dual]
  | lit pos μ =>
    intro l t
    cases pos
    · simp only [dual, Bool.not_false, eval_lit_true, eval_lit_false]
      split_ifs <;> simp
    · simp only [dual, Bool.not_true, eval_lit_false, eval_lit_true]
      split_ifs <;> simp
  | and ψ₁ ψ₂ ih₁ ih₂ | or ψ₁ ψ₂ ih₁ ih₂ =>
    intro l t; simp [dual, ih₁, ih₂]
  | next ψ ih | weakNext ψ ih =>
    intro l t
    simp only [dual, eval_next, eval_weakNext]
    split_ifs <;> simp [ih]
  | tUntil ψ₁ ψ₂ ih₁ ih₂ =>
    intro l t
    simp only [dual, eval, DeMorganAlgebra.dmNeg_finset_sup, DeMorganAlgebra.dmNeg_inf,
      DeMorganAlgebra.dmNeg_finset_inf, ih₁, ih₂]
  | release ψ₁ ψ₂ ih₁ ih₂ =>
    intro l t
    simp only [dual, eval, DeMorganAlgebra.dmNeg_finset_inf, DeMorganAlgebra.dmNeg_sup,
      DeMorganAlgebra.dmNeg_finset_sup, ih₁, ih₂]
  | reach d₁ d₂ f ψ₁ ψ₂ ih₁ ih₂ =>
    intro l t
    simp only [dual, eval_dualReach, eval_reach]
    split_ifs with ht
    · rw [DeMorganAlgebra.dmNeg_finset_sup]
      refine Finset.inf_congr rfl fun τ _ ↦ ?_
      rw [DeMorganAlgebra.dmNeg_finset_sup]
      refine Finset.inf_congr rfl fun i _ ↦ ?_
      split_ifs
      · simp [DeMorganAlgebra.dmNeg_finset_inf, ih₁, ih₂]
      · simp
    · simp
  | dualReach d₁ d₂ f ψ₁ ψ₂ ih₁ ih₂ =>
    intro l t
    simp only [dual, eval_reach, eval_dualReach]
    split_ifs with ht
    · rw [DeMorganAlgebra.dmNeg_finset_inf]
      refine Finset.sup_congr rfl fun τ _ ↦ ?_
      rw [DeMorganAlgebra.dmNeg_finset_inf]
      refine Finset.sup_congr rfl fun i _ ↦ ?_
      split_ifs
      · simp [DeMorganAlgebra.dmNeg_finset_sup, ih₁, ih₂]
      · simp
    · simp
  | escape d₁ d₂ f ψ ih =>
    intro l t
    simp only [dual, eval_dualEscape, eval_escape]
    split_ifs with ht
    · rw [DeMorganAlgebra.dmNeg_finset_sup]
      refine Finset.inf_congr rfl fun τ _ ↦ ?_
      rw [DeMorganAlgebra.dmNeg_finset_sup]
      refine Finset.inf_congr rfl fun j _ ↦ ?_
      split_ifs
      · simp [DeMorganAlgebra.dmNeg_finset_inf, ih]
      · simp
    · simp
  | dualEscape d₁ d₂ f ψ ih =>
    intro l t
    simp only [dual, eval_escape, eval_dualEscape]
    split_ifs with ht
    · rw [DeMorganAlgebra.dmNeg_finset_inf]
      refine Finset.sup_congr rfl fun τ _ ↦ ?_
      rw [DeMorganAlgebra.dmNeg_finset_inf]
      refine Finset.sup_congr rfl fun j _ ↦ ?_
      split_ifs
      · simp [DeMorganAlgebra.dmNeg_finset_sup, ih]
      · simp
    · simp

/-- Shifting a trace `S :: σ'` to `σ'` shifts `NNFSpLTL.eval` from `t + 1` to `t`. -/
theorem eval_cons_succ {L W K : Type*} [Fintype L] [DecidableEq L] [DistanceDomain D]
    [DeMorganAlgebra K] (distFn : F → W → D) (ν : Labeling L W A K)
    (S : SpatialModel L W) (σ' : Trace L W) (ψ : NNFSpLTL A F D) :
    ∀ (l : L) (t : ℕ), ψ.eval distFn ν (S :: σ') l (t + 1) = ψ.eval distFn ν σ' l t := by
  induction ψ with
  | top | bot => intro _ _; rfl
  | lit pos μ =>
    intro l t
    cases pos <;> simp
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ =>
    intro l t; simp [ih₁, ih₂]
  | next _ ih | weakNext _ ih =>
    intro l t; simp [ih]
  | tUntil ψ₁ ψ₂ ih₁ ih₂ =>
    intro l t
    simp only [eval, List.length_cons]
    apply le_antisymm
    · refine Finset.sup_le fun t' ht' ↦ ?_
      rw [Finset.mem_Ico] at ht'
      have hmem : t' - 1 ∈ Finset.Ico t σ'.length := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      refine le_trans ?_ (Finset.le_sup hmem)
      have h2 : ψ₂.eval distFn ν (S :: σ') l t' = ψ₂.eval distFn ν σ' l (t' - 1) := by
        simpa [show t' - 1 + 1 = t' by omega] using ih₂ l (t' - 1)
      rw [h2]
      gcongr
      refine Finset.le_inf fun t'' ht'' ↦ ?_
      rw [Finset.mem_Ico] at ht''
      refine (Finset.inf_le (Finset.mem_Ico.mpr ⟨by omega, by omega⟩ :
        t'' + 1 ∈ Finset.Ico (t + 1) t')).trans ?_
      exact (ih₁ l t'').le
    · refine Finset.sup_le fun t' ht' ↦ ?_
      rw [Finset.mem_Ico] at ht'
      have hmem : t' + 1 ∈ Finset.Ico (t + 1) (σ'.length + 1) :=
        Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      refine le_trans ?_ (Finset.le_sup hmem)
      rw [ih₂ l t']
      gcongr
      refine Finset.le_inf fun t'' ht'' ↦ ?_
      rw [Finset.mem_Ico] at ht''
      refine (Finset.inf_le (Finset.mem_Ico.mpr ⟨by omega, by omega⟩ :
        t'' - 1 ∈ Finset.Ico t t')).trans ?_
      simpa [show t'' - 1 + 1 = t'' by omega] using (ih₁ l (t'' - 1)).symm.le
  | release ψ₁ ψ₂ ih₁ ih₂ =>
    intro l t
    simp only [eval, List.length_cons]
    apply le_antisymm
    · refine Finset.le_inf fun t' ht' ↦ ?_
      rw [Finset.mem_Ico] at ht'
      have hmem : t' + 1 ∈ Finset.Ico (t + 1) (σ'.length + 1) :=
        Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      refine (Finset.inf_le hmem).trans ?_
      rw [ih₂ l t']
      gcongr
      refine Finset.sup_le fun t'' ht'' ↦ ?_
      rw [Finset.mem_Ico] at ht''
      have hm : t'' - 1 ∈ Finset.Ico t t' := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      refine le_trans ?_ (Finset.le_sup hm)
      simpa [show t'' - 1 + 1 = t'' by omega] using (ih₁ l (t'' - 1)).le
    · refine Finset.le_inf fun t' ht' ↦ ?_
      rw [Finset.mem_Ico] at ht'
      have hmem : t' - 1 ∈ Finset.Ico t σ'.length := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      refine (Finset.inf_le hmem).trans ?_
      have h2 : ψ₂.eval distFn ν (S :: σ') l t' = ψ₂.eval distFn ν σ' l (t' - 1) := by
        simpa [show t' - 1 + 1 = t' by omega] using ih₂ l (t' - 1)
      rw [h2]
      gcongr
      refine Finset.sup_le fun t'' ht'' ↦ ?_
      rw [Finset.mem_Ico] at ht''
      have hm : t'' + 1 ∈ Finset.Ico (t + 1) t' := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      refine le_trans ?_ (Finset.le_sup hm)
      exact (ih₁ l t'').symm.le
  | reach d₁ d₂ f ψ₁ ψ₂ ih₁ ih₂ =>
    intro l t
    simp only [eval_reach, List.length_cons, Nat.add_lt_add_iff_right, List.getElem_cons_succ,
      ih₁, ih₂]
  | dualReach d₁ d₂ f ψ₁ ψ₂ ih₁ ih₂ =>
    intro l t
    simp only [eval_dualReach, List.length_cons, Nat.add_lt_add_iff_right, List.getElem_cons_succ,
      ih₁, ih₂]
  | escape d₁ d₂ f ψ ih =>
    intro l t
    simp only [eval_escape, List.length_cons, Nat.add_lt_add_iff_right, List.getElem_cons_succ, ih]
  | dualEscape d₁ d₂ f ψ ih =>
    intro l t
    simp only [eval_dualEscape, List.length_cons, Nat.add_lt_add_iff_right, List.getElem_cons_succ,
      ih]

/-- One-step temporal unrolling of `tUntil` at `t = 0` on a nonempty trace `S :: σ'`. -/
theorem eval_tUntil_cons {L W K : Type*} [Fintype L] [DecidableEq L] [DistanceDomain D]
    [DeMorganAlgebra K] (distFn : F → W → D) (ν : Labeling L W A K)
    (S : SpatialModel L W) (σ' : Trace L W) (ψ₁ ψ₂ : NNFSpLTL A F D) (l : L) :
    (NNFSpLTL.tUntil ψ₁ ψ₂).eval distFn ν (S :: σ') l 0 =
      ψ₂.eval distFn ν (S :: σ') l 0 ⊔
        (ψ₁.eval distFn ν (S :: σ') l 0 ⊓
          if σ' = [] then ⊥ else (NNFSpLTL.tUntil ψ₁ ψ₂).eval distFn ν σ' l 0) := by
  simp only [eval, List.length_cons]
  have hIco : Finset.Ico 0 (σ'.length + 1) = insert 0 (Finset.Ico 1 (σ'.length + 1)) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [hIco, Finset.sup_insert]
  simp only [Finset.Ico_self, Finset.inf_empty, inf_top_eq]
  congr 1
  cases σ' with
  | nil =>
    simp only [List.length_nil, ↓reduceIte, inf_bot_eq]
    have hemp : Finset.Ico 1 (0 + 1) = ∅ := by decide
    rw [hemp, Finset.sup_empty]
  | cons S' σ'' =>
    simp only [List.cons_ne_nil, ↓reduceIte, inf_finset_sup]
    apply le_antisymm
    · refine Finset.sup_le fun t' ht' ↦ ?_
      rw [Finset.mem_Ico] at ht'
      have hm : t' - 1 ∈ Finset.Ico 0 (S' :: σ'').length := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      refine le_trans ?_ (Finset.le_sup hm)
      have h2 : ψ₂.eval distFn ν (S :: S' :: σ'') l t' =
          ψ₂.eval distFn ν (S' :: σ'') l (t' - 1) := by
        simpa [show t' - 1 + 1 = t' by omega] using
          eval_cons_succ distFn ν S (S' :: σ'') ψ₂ l (t' - 1)
      have hico0 : Finset.Ico 0 t' = insert 0 (Finset.Ico 1 t') := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [h2, hico0, Finset.inf_insert]
      have hinf : (Finset.Ico 1 t').inf (fun t'' ↦ ψ₁.eval distFn ν (S :: S' :: σ'') l t'') =
          (Finset.Ico 0 (t' - 1)).inf (fun t'' ↦ ψ₁.eval distFn ν (S' :: σ'') l t'') := by
        apply le_antisymm
        · refine Finset.le_inf fun t'' ht'' ↦ ?_
          rw [Finset.mem_Ico] at ht''
          refine (Finset.inf_le (Finset.mem_Ico.mpr ⟨by omega, by omega⟩ :
            t'' + 1 ∈ Finset.Ico 1 t')).trans ?_
          exact (eval_cons_succ distFn ν S (S' :: σ'') ψ₁ l t'').le
        · refine Finset.le_inf fun t'' ht'' ↦ ?_
          rw [Finset.mem_Ico] at ht''
          refine (Finset.inf_le (Finset.mem_Ico.mpr ⟨by omega, by omega⟩ :
            t'' - 1 ∈ Finset.Ico 0 (t' - 1))).trans ?_
          simpa [show t'' - 1 + 1 = t'' by omega] using
            (eval_cons_succ distFn ν S (S' :: σ'') ψ₁ l (t'' - 1)).symm.le
      rw [hinf]
      exact le_of_eq (by ac_rfl)
    · refine Finset.sup_le fun t' ht' ↦ ?_
      rw [Finset.mem_Ico] at ht'
      have hm : t' + 1 ∈ Finset.Ico 1 ((S' :: σ'').length + 1) :=
        Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      refine le_trans ?_ (Finset.le_sup hm)
      have h2 := eval_cons_succ distFn ν S (S' :: σ'') ψ₂ l t'
      have hico0 : Finset.Ico 0 (t' + 1) = insert 0 (Finset.Ico 1 (t' + 1)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hico0, Finset.inf_insert, h2]
      have hinf : (Finset.Ico 1 (t' + 1)).inf (fun t'' ↦ ψ₁.eval distFn ν (S :: S' :: σ'') l t'') =
          (Finset.Ico 0 t').inf (fun t'' ↦ ψ₁.eval distFn ν (S' :: σ'') l t'') := by
        apply le_antisymm
        · refine Finset.le_inf fun t'' ht'' ↦ ?_
          rw [Finset.mem_Ico] at ht''
          refine (Finset.inf_le (Finset.mem_Ico.mpr ⟨by omega, by omega⟩ :
            t'' + 1 ∈ Finset.Ico 1 (t' + 1))).trans ?_
          exact (eval_cons_succ distFn ν S (S' :: σ'') ψ₁ l t'').le
        · refine Finset.le_inf fun t'' ht'' ↦ ?_
          rw [Finset.mem_Ico] at ht''
          refine (Finset.inf_le (Finset.mem_Ico.mpr ⟨by omega, by omega⟩ :
            t'' - 1 ∈ Finset.Ico 0 t')).trans ?_
          simpa [show t'' - 1 + 1 = t'' by omega] using
            (eval_cons_succ distFn ν S (S' :: σ'') ψ₁ l (t'' - 1)).symm.le
      rw [hinf]
      exact le_of_eq (by ac_rfl)

/-- One-step temporal unrolling of `release` at `t = 0` on a nonempty trace `S :: σ'`. -/
theorem eval_release_cons {L W K : Type*} [Fintype L] [DecidableEq L] [DistanceDomain D]
    [DeMorganAlgebra K] (distFn : F → W → D) (ν : Labeling L W A K)
    (S : SpatialModel L W) (σ' : Trace L W) (ψ₁ ψ₂ : NNFSpLTL A F D) (l : L) :
    (NNFSpLTL.release ψ₁ ψ₂).eval distFn ν (S :: σ') l 0 =
      ψ₂.eval distFn ν (S :: σ') l 0 ⊓
        (ψ₁.eval distFn ν (S :: σ') l 0 ⊔
          if σ' = [] then ⊤ else (NNFSpLTL.release ψ₁ ψ₂).eval distFn ν σ' l 0) := by
  have hdual := eval_dual distFn ν (S :: σ') (.tUntil ψ₁.dual ψ₂.dual) l 0
  have hunroll := eval_tUntil_cons distFn ν S σ' ψ₁.dual ψ₂.dual l
  have hrel : (NNFSpLTL.tUntil ψ₁.dual ψ₂.dual).dual = .release ψ₁ ψ₂ := by
    simp [dual]
  rw [hrel] at hdual
  rw [hdual, hunroll, DeMorganAlgebra.dmNeg_sup, DeMorganAlgebra.dmNeg_inf,
    eval_dual, eval_dual, DeMorganAlgebra.dmNeg_dmNeg, DeMorganAlgebra.dmNeg_dmNeg]
  congr 2
  split_ifs with hnil
  · simp
  · have hd2 := eval_dual distFn ν σ' (.tUntil ψ₁.dual ψ₂.dual) l 0
    rw [hrel] at hd2
    exact hd2.symm

end NNFSpLTL

/-- Converts an arbitrary `SpLTLFormula` into an equivalent `NNFSpLTL` formula. -/
def SpLTLFormula.toNNF {A F D : Type*} : SpLTLFormula A F D → NNFSpLTL A F D
  | .top => .top
  | .bot => .bot
  | .atom μ => .lit true μ
  | .neg φ => φ.toNNF.dual
  | .and φ₁ φ₂ => .and φ₁.toNNF φ₂.toNNF
  | .or φ₁ φ₂ => .or φ₁.toNNF φ₂.toNNF
  | .next φ => .next φ.toNNF
  | .tUntil φ₁ φ₂ => .tUntil φ₁.toNNF φ₂.toNNF
  | .reach d₁ d₂ f φ₁ φ₂ => .reach d₁ d₂ f φ₁.toNNF φ₂.toNNF
  | .escape d₁ d₂ f φ => .escape d₁ d₂ f φ.toNNF

/-- Exact semantic preservation of `SpLTLFormula.toNNF` over every `DeMorganAlgebra K` at all
valid time indices `t < σ.length`. -/
theorem SpLTLFormula.eval_toNNF {L W A F D K : Type*} [Fintype L] [DecidableEq L]
    [DistanceDomain D] [DeMorganAlgebra K] (distFn : F → W → D) (ν : Labeling L W A K)
    (σ : Trace L W) (φ : SpLTLFormula A F D) :
    ∀ (l : L) (t : ℕ), t < σ.length →
      φ.toNNF.eval distFn ν σ l t = φ.eval distFn ν σ l t := by
  induction φ with
  | top | bot | atom _ => intro _ _ _; simp [toNNF]
  | neg φ ih =>
    intro l t ht
    rw [toNNF, NNFSpLTL.eval_dual, ih l t ht, SpLTLFormula.eval_neg]
  | and φ₁ φ₂ ih₁ ih₂ | or φ₁ φ₂ ih₁ ih₂ =>
    intro l t ht
    simp [toNNF, ih₁ l t ht, ih₂ l t ht]
  | next φ ih =>
    intro l t _
    simp only [toNNF, NNFSpLTL.eval_next, SpLTLFormula.eval_next]
    split_ifs with ht1
    · exact ih l (t + 1) ht1
    · rfl
  | tUntil φ₁ φ₂ ih₁ ih₂ =>
    intro l t _
    simp only [toNNF, NNFSpLTL.eval, SpLTLFormula.eval_tUntil]
    refine Finset.sup_congr rfl fun t' ht' ↦ ?_
    rw [Finset.mem_Ico] at ht'
    rw [ih₂ l t' ht'.2]
    congr 1
    refine Finset.inf_congr rfl fun t'' ht'' ↦ ?_
    rw [Finset.mem_Ico] at ht''
    exact ih₁ l t'' (lt_trans ht''.2 ht'.2)
  | reach d₁ d₂ f φ₁ φ₂ ih₁ ih₂ =>
    intro l t ht
    simp only [toNNF, NNFSpLTL.eval_reach, SpLTLFormula.eval_reach, ht, ↓reduceDIte]
    refine Finset.sup_congr rfl fun τ _ ↦ Finset.sup_congr rfl fun i _ ↦ ?_
    split_ifs
    · rw [ih₂ τ.nodes[i] t ht]
      congr 1
      refine Finset.inf_congr rfl fun j _ ↦ ih₁ τ.nodes[j] t ht
    · rfl
  | escape d₁ d₂ f φ ih =>
    intro l t ht
    simp only [toNNF, NNFSpLTL.eval_escape, SpLTLFormula.eval_escape, ht, ↓reduceDIte]
    refine Finset.sup_congr rfl fun τ _ ↦ Finset.sup_congr rfl fun j _ ↦ ?_
    split_ifs
    · refine Finset.inf_congr rfl fun i _ ↦ ih τ.nodes[i] t ht
    · rfl

/-- Auxiliary closure bound: every subformula of `φ.toNNF` and `φ.toNNF.dual` is the NNF or dual
NNF of a syntactic subformula of `φ`. -/
private theorem mem_toNNF_subformulas_imp {A F D : Type*} (φ : SpLTLFormula A F D) :
    (∀ χ ∈ φ.toNNF.subformulas, ∃ ψ ∈ φ.subformulas, χ = ψ.toNNF ∨ χ = ψ.toNNF.dual) ∧
    (∀ χ ∈ φ.toNNF.dual.subformulas, ∃ ψ ∈ φ.subformulas, χ = ψ.toNNF ∨ χ = ψ.toNNF.dual) := by
  classical
  induction φ with
  | top | bot | atom _ =>
    constructor <;>
    · intro χ hχ
      simp only [SpLTLFormula.toNNF, NNFSpLTL.dual, NNFSpLTL.subformulas,
        Finset.mem_singleton] at hχ
      exact ⟨_, SpLTLFormula.self_mem_subformulas _,
        by simp [hχ, SpLTLFormula.toNNF, NNFSpLTL.dual]⟩
  | neg φ ih =>
    refine ⟨?_, ?_⟩
    · intro χ hχ
      rcases ih.2 χ hχ with ⟨ψ, hψ, h⟩
      exact ⟨ψ, SpLTLFormula.subformulas_subset_neg φ hψ, h⟩
    · intro χ hχ
      simp only [SpLTLFormula.toNNF, NNFSpLTL.dual_dual] at hχ
      rcases ih.1 χ hχ with ⟨ψ, hψ, h⟩
      exact ⟨ψ, SpLTLFormula.subformulas_subset_neg φ hψ, h⟩
  | next φ ih =>
    refine ⟨?_, ?_⟩
    · intro χ hχ
      simp only [SpLTLFormula.toNNF, NNFSpLTL.subformulas, Finset.mem_insert] at hχ
      rcases hχ with rfl | h'
      · exact ⟨_, SpLTLFormula.self_mem_subformulas _, Or.inl rfl⟩
      · rcases ih.1 χ h' with ⟨ψ, hψ, h⟩
        exact ⟨ψ, SpLTLFormula.subformulas_subset_next φ hψ, h⟩
    · intro χ hχ
      simp only [SpLTLFormula.toNNF, NNFSpLTL.dual, NNFSpLTL.subformulas, Finset.mem_insert] at hχ
      rcases hχ with rfl | h'
      · exact ⟨_, SpLTLFormula.self_mem_subformulas _, Or.inr rfl⟩
      · rcases ih.2 χ h' with ⟨ψ, hψ, h⟩
        exact ⟨ψ, SpLTLFormula.subformulas_subset_next φ hψ, h⟩
  | escape d₁ d₂ f φ ih =>
    refine ⟨?_, ?_⟩
    · intro χ hχ
      simp only [SpLTLFormula.toNNF, NNFSpLTL.subformulas, Finset.mem_insert] at hχ
      rcases hχ with rfl | h'
      · exact ⟨_, SpLTLFormula.self_mem_subformulas _, Or.inl rfl⟩
      · rcases ih.1 χ h' with ⟨ψ, hψ, h⟩
        exact ⟨ψ, SpLTLFormula.subformulas_subset_escape d₁ d₂ f φ hψ, h⟩
    · intro χ hχ
      simp only [SpLTLFormula.toNNF, NNFSpLTL.dual, NNFSpLTL.subformulas, Finset.mem_insert] at hχ
      rcases hχ with rfl | h'
      · exact ⟨_, SpLTLFormula.self_mem_subformulas _, Or.inr rfl⟩
      · rcases ih.2 χ h' with ⟨ψ, hψ, h⟩
        exact ⟨ψ, SpLTLFormula.subformulas_subset_escape d₁ d₂ f φ hψ, h⟩
  | and φ₁ φ₂ ih₁ ih₂ =>
    refine ⟨?_, ?_⟩
    · intro χ hχ
      simp only [SpLTLFormula.toNNF, NNFSpLTL.subformulas, Finset.mem_insert,
        Finset.mem_union] at hχ
      rcases hχ with rfl | h1 | h2
      · exact ⟨_, SpLTLFormula.self_mem_subformulas _, Or.inl rfl⟩
      · rcases ih₁.1 χ h1 with ⟨ψ, hψ, h⟩
        exact ⟨ψ, (SpLTLFormula.subformulas_subset_and φ₁ φ₂).1 hψ, h⟩
      · rcases ih₂.1 χ h2 with ⟨ψ, hψ, h⟩
        exact ⟨ψ, (SpLTLFormula.subformulas_subset_and φ₁ φ₂).2 hψ, h⟩
    · intro χ hχ
      simp only [SpLTLFormula.toNNF, NNFSpLTL.dual, NNFSpLTL.subformulas, Finset.mem_insert,
        Finset.mem_union] at hχ
      rcases hχ with rfl | h1 | h2
      · exact ⟨_, SpLTLFormula.self_mem_subformulas _, Or.inr rfl⟩
      · rcases ih₁.2 χ h1 with ⟨ψ, hψ, h⟩
        exact ⟨ψ, (SpLTLFormula.subformulas_subset_and φ₁ φ₂).1 hψ, h⟩
      · rcases ih₂.2 χ h2 with ⟨ψ, hψ, h⟩
        exact ⟨ψ, (SpLTLFormula.subformulas_subset_and φ₁ φ₂).2 hψ, h⟩
  | or φ₁ φ₂ ih₁ ih₂ =>
    refine ⟨?_, ?_⟩
    · intro χ hχ
      simp only [SpLTLFormula.toNNF, NNFSpLTL.subformulas, Finset.mem_insert,
        Finset.mem_union] at hχ
      rcases hχ with rfl | h1 | h2
      · exact ⟨_, SpLTLFormula.self_mem_subformulas _, Or.inl rfl⟩
      · rcases ih₁.1 χ h1 with ⟨ψ, hψ, h⟩
        exact ⟨ψ, (SpLTLFormula.subformulas_subset_or φ₁ φ₂).1 hψ, h⟩
      · rcases ih₂.1 χ h2 with ⟨ψ, hψ, h⟩
        exact ⟨ψ, (SpLTLFormula.subformulas_subset_or φ₁ φ₂).2 hψ, h⟩
    · intro χ hχ
      simp only [SpLTLFormula.toNNF, NNFSpLTL.dual, NNFSpLTL.subformulas, Finset.mem_insert,
        Finset.mem_union] at hχ
      rcases hχ with rfl | h1 | h2
      · exact ⟨_, SpLTLFormula.self_mem_subformulas _, Or.inr rfl⟩
      · rcases ih₁.2 χ h1 with ⟨ψ, hψ, h⟩
        exact ⟨ψ, (SpLTLFormula.subformulas_subset_or φ₁ φ₂).1 hψ, h⟩
      · rcases ih₂.2 χ h2 with ⟨ψ, hψ, h⟩
        exact ⟨ψ, (SpLTLFormula.subformulas_subset_or φ₁ φ₂).2 hψ, h⟩
  | tUntil φ₁ φ₂ ih₁ ih₂ =>
    refine ⟨?_, ?_⟩
    · intro χ hχ
      simp only [SpLTLFormula.toNNF, NNFSpLTL.subformulas, Finset.mem_insert,
        Finset.mem_union] at hχ
      rcases hχ with rfl | h1 | h2
      · exact ⟨_, SpLTLFormula.self_mem_subformulas _, Or.inl rfl⟩
      · rcases ih₁.1 χ h1 with ⟨ψ, hψ, h⟩
        exact ⟨ψ, (SpLTLFormula.subformulas_subset_tUntil φ₁ φ₂).1 hψ, h⟩
      · rcases ih₂.1 χ h2 with ⟨ψ, hψ, h⟩
        exact ⟨ψ, (SpLTLFormula.subformulas_subset_tUntil φ₁ φ₂).2 hψ, h⟩
    · intro χ hχ
      simp only [SpLTLFormula.toNNF, NNFSpLTL.dual, NNFSpLTL.subformulas, Finset.mem_insert,
        Finset.mem_union] at hχ
      rcases hχ with rfl | h1 | h2
      · exact ⟨_, SpLTLFormula.self_mem_subformulas _, Or.inr rfl⟩
      · rcases ih₁.2 χ h1 with ⟨ψ, hψ, h⟩
        exact ⟨ψ, (SpLTLFormula.subformulas_subset_tUntil φ₁ φ₂).1 hψ, h⟩
      · rcases ih₂.2 χ h2 with ⟨ψ, hψ, h⟩
        exact ⟨ψ, (SpLTLFormula.subformulas_subset_tUntil φ₁ φ₂).2 hψ, h⟩
  | reach d₁ d₂ f φ₁ φ₂ ih₁ ih₂ =>
    refine ⟨?_, ?_⟩
    · intro χ hχ
      simp only [SpLTLFormula.toNNF, NNFSpLTL.subformulas, Finset.mem_insert,
        Finset.mem_union] at hχ
      rcases hχ with rfl | h1 | h2
      · exact ⟨_, SpLTLFormula.self_mem_subformulas _, Or.inl rfl⟩
      · rcases ih₁.1 χ h1 with ⟨ψ, hψ, h⟩
        exact ⟨ψ, (SpLTLFormula.subformulas_subset_reach d₁ d₂ f φ₁ φ₂).1 hψ, h⟩
      · rcases ih₂.1 χ h2 with ⟨ψ, hψ, h⟩
        exact ⟨ψ, (SpLTLFormula.subformulas_subset_reach d₁ d₂ f φ₁ φ₂).2 hψ, h⟩
    · intro χ hχ
      simp only [SpLTLFormula.toNNF, NNFSpLTL.dual, NNFSpLTL.subformulas, Finset.mem_insert,
        Finset.mem_union] at hχ
      rcases hχ with rfl | h1 | h2
      · exact ⟨_, SpLTLFormula.self_mem_subformulas _, Or.inr rfl⟩
      · rcases ih₁.2 χ h1 with ⟨ψ, hψ, h⟩
        exact ⟨ψ, (SpLTLFormula.subformulas_subset_reach d₁ d₂ f φ₁ φ₂).1 hψ, h⟩
      · rcases ih₂.2 χ h2 with ⟨ψ, hψ, h⟩
        exact ⟨ψ, (SpLTLFormula.subformulas_subset_reach d₁ d₂ f φ₁ φ₂).2 hψ, h⟩

/-- The NNF subformula closure has cardinality at most `2 * φ.subformulas.card`. -/
theorem SpLTLFormula.subformulas_toNNF_card_le {A F D : Type*} (φ : SpLTLFormula A F D) :
    φ.toNNF.subformulas.card ≤ 2 * φ.subformulas.card := by
  classical
  have hsub : φ.toNNF.subformulas ⊆
      φ.subformulas.image SpLTLFormula.toNNF ∪
        φ.subformulas.image (fun ψ ↦ ψ.toNNF.dual) := by
    intro χ hχ
    rcases (mem_toNNF_subformulas_imp φ).1 χ hχ with ⟨ψ, hψ, rfl | rfl⟩
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨ψ, hψ, rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨ψ, hψ, rfl⟩)
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (φ.subformulas.image SpLTLFormula.toNNF)
    (φ.subformulas.image (fun ψ ↦ ψ.toNNF.dual))
  have h3 := Finset.card_image_le (s := φ.subformulas) (f := SpLTLFormula.toNNF)
  have h4 := Finset.card_image_le (s := φ.subformulas) (f := fun ψ ↦ ψ.toNNF.dual)
  omega

end Papers.arxiv_2503_21906

end
