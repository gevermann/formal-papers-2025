module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takahiro Sawasaki, "Semantic Incompleteness
   of Liberman et al. (2020)'s Hilbert-style System for Term-modal Logic K with Equality and
   Non-rigid Terms", arXiv:2501.00486, https://arxiv.org/abs/2501.00486, DOI:
   https://doi.org/10.4204/EPTCS.415.9. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Basic
public import Papers.arxiv_2501_00486.Syntax
import Mathlib.Data.List.OfFn

/-!
# Standard Kripke Semantics and the Hilbert-Style System $\mathsf{H}\mathbf{K}$

This module formalizes under standard Lean axioms the constant-domain Kripke semantics
(TML-semantics) and the Hilbert-style proof system $\mathsf{H}\mathbf{K}$ for two-sorted minimal
normal term-modal logic $\mathbf{K}$ with equality and non-rigid terms presented in Section 2 and
the opening of Section 3 of Takahiro Sawasaki's paper (`arXiv:2501.00486`).

Each frame $F = \langle D, W, R \rangle$ consists of disjoint non-empty agent and object domains
$D_{\mathtt{agt}}$ and $D_{\mathtt{obj}}$ forming $D = D_{\mathtt{agt}} \sqcup D_{\mathtt{obj}}$, a
non-empty set of worlds $W$, and an agent-indexed accessibility map
$R : D_{\mathtt{agt}} \to \mathcal{P}(W \times W)$. Standard models interpret constants and
function symbols non-rigidly relative to worlds, fix equality to the diagonal on $D$, and interpret
all other relation symbols as world-indexed subsets of typed tuples. On top of this semantics, we
prove the TML validity of $x = c \to (P(x) \to P(c))$ for unary $P$ of argument sort
$\langle \mathtt{agt\_or\_obj} \rangle$, define the Hilbert-style system $\mathsf{H}\mathbf{K}$,
establish its soundness with respect to TML-semantics, and formalize the cross-sort refutation of
unrestricted $c = c \to \exists x (x = c)$ when $\mathtt{t}(x) \neq \mathtt{t}(c)$.

## Main declarations

* `Papers.arxiv_2501_00486.Term.substVar`, `Papers.arxiv_2501_00486.Formula.substVar`:
  Variable-for-variable substitution wrappers $t(y/x)$ and $\varphi(y/x)$ under the sort hypothesis
  `S.varSort x = S.varSort y`.
* `Papers.arxiv_2501_00486.Frame`: Two-sorted constant-domain Kripke frames, together with
  `Frame.Domain`, `Frame.domOfSort`, `Frame.Elem`, `Frame.Tuple`, and `Frame.RelExtension`.
* `Papers.arxiv_2501_00486.Valuation`: Sort-respecting variable valuations $v : \mathtt{Var} \to
  D$ with point updates `Valuation.update` and variable-substitution updates `Valuation.substVar`.
* `Papers.arxiv_2501_00486.Model`: Standard two-sorted term-modal Kripke models with term
  extension `Model.evalTerm` and formula satisfaction `Model.Satisfies`.
* `Papers.arxiv_2501_00486.Formula.IsValid`: Validity of a formula across all standard models,
  worlds, and valuations.
* `Papers.arxiv_2501_00486.Formula.isValid_eqImpRelImpRel`: Validity of
  $x = c \to (P(x) \to P(c))$ in TML-semantics when $\mathtt{t}(P) = \langle \mathtt{agt\_or\_obj}
  \rangle$.
* `Papers.arxiv_2501_00486.Provable`, `Papers.arxiv_2501_00486.Provable.isValid`: Inductively
  defined Hilbert-style provability in $\mathsf{H}\mathbf{K}$ and its soundness for TML-semantics.
* `Papers.arxiv_2501_00486.Model.not_satisfies_eid_of_varSort_ne`,
  `Papers.arxiv_2501_00486.not_isValid_eid_of_varSort_ne`: Refutation of
  $c = c \to \exists x (x = c)$ whenever $\mathtt{t}(x) \neq \mathtt{t}(c)$.

## Source correspondence

* `Frame`, `Frame.Domain`, `Frame.domOfSort`, `Frame.Elem` — `def:frame` (`arXiv:2501.00486`,
  Section 2).
* `Model`, `Model.relSet` — `def:model` (`arXiv:2501.00486`, Section 2).
* `Valuation`, `Valuation.update`, `Model.evalTerm` — `def:valuation` (`arXiv:2501.00486`,
  Section 2).
* `Model.Satisfies`, `Model.satisfies_all_iff_xVariant` — `def:satisfaction` and Section 2 remark
  on $x$-variants (`arXiv:2501.00486`, Section 2).
* `Formula.IsValid` — `def:validity` (`arXiv:2501.00486`, Section 2).
* `Provable`, `Provable.isValid` — `table:logicK` (`arXiv:2501.00486`, Section 2).
* `Formula.isValid_eqImpRelImpRel` — `prop:validity-of-unprovable-formula` (`arXiv:2501.00486`,
  Section 3).

## Formalization Notes

* In `table:logicK` (`arXiv:2501.00486`, Section 2, p. 6, following Liberman et al., 2020, p. 17),
  the existential identity axiom schema $\exists\mathsf{Id}$ is printed as
  $c = c \to \exists x (x = c)$ without an explicit sort-matching side condition on $x$ and $c$.
  Because equality $=$ has argument sorts
  $\langle \mathtt{agt\_or\_obj}, \mathtt{agt\_or\_obj} \rangle$, the formula
  $c = c \to \exists x (x = c)$ is syntactically well-typed even when
  $\mathtt{t}(x) \neq \mathtt{t}(c)$; however, since $D_{\mathtt{agt}}$ and $D_{\mathtt{obj}}$ are
  disjoint in every frame, $c = c \to \exists x (x = c)$ fails at every world of every model
  whenever $\mathtt{t}(x) \neq \mathtt{t}(c)$ (`Model.not_satisfies_eid_of_varSort_ne`,
  `not_isValid_eid_of_varSort_ne`). In `Provable.eid` (matching the soundness proof in Section 3,
  p. 9, which instantiates $x$ with $J(c, w, J(=, w)) \in D_{\mathtt{t}(c)}$), the intended side
  condition `S.varSort x = S.constSort c` is made explicit.
-/

public section

namespace Papers.arxiv_2501_00486

universe u v

/-! ### Variable-for-variable substitution convenience API -/

namespace Signature

/-- For any constant $c \in \mathtt{Cn}$, there exists a variable $x \in \mathtt{Var}$ whose base
sort differs from $\mathtt{t}(c)$. -/
theorem exists_var_varSort_ne_constSort (S : Signature.{u}) (c : S.Const) :
    ∃ x : S.Var, S.varSort x ≠ S.constSort c := by
  rcases SortType.isBase_iff.mp (S.constSort_isBase c) with hc | hc
  · obtain ⟨x, hx⟩ := S.exists_var_of_isBase .obj
    exact ⟨x, by rw [hx, hc]; decide⟩
  · obtain ⟨x, hx⟩ := S.exists_var_of_isBase .agt
    exact ⟨x, by rw [hx, hc]; decide⟩

end Signature

namespace Term

section SubstVar

variable {S : Signature.{u}}

/-- Variable-for-variable substitution $t(y/x)$ on terms under $\mathtt{t}(x) = \mathtt{t}(y)$. -/
noncomputable def substVar (t : Term S) (x y : S.Var) (hxy : S.varSort x = S.varSort y) : Term S :=
  t.subst (Term.var y) x (hxy.trans (Term.sort_var y).symm)

/-- Explicit unfolding of `Term.substVar` in terms of `Term.subst`. -/
theorem substVar_def (t : Term S) (x y : S.Var) (hxy : S.varSort x = S.varSort y) :
    t.substVar x y hxy = t.subst (Term.var y) x (hxy.trans (Term.sort_var y).symm) := by rfl

@[simp] theorem sort_substVar (t : Term S) (x y : S.Var) (hxy : S.varSort x = S.varSort y) :
    (t.substVar x y hxy).sort = t.sort := by simp [substVar_def]

@[simp] theorem substVar_var_same (x y : S.Var) (hxy : S.varSort x = S.varSort y) :
    (Term.var x).substVar x y hxy = Term.var y := by simp [substVar_def]

@[simp] theorem substVar_var_of_ne {z x y : S.Var} (hzx : z ≠ x) (hxy : S.varSort x = S.varSort y) :
    (Term.var z).substVar x y hxy = Term.var z := by simp [substVar_def, hzx]

@[simp] theorem substVar_const (c : S.Const) (x y : S.Var) (hxy : S.varSort x = S.varSort y) :
    (Term.const c).substVar x y hxy = Term.const c := by simp [substVar_def]

@[simp] theorem substVar_app (f : S.Func) (args : Fin (S.funcArgSorts f).length → Term S)
    (hargs : ∀ i : Fin (S.funcArgSorts f).length, (args i).sort ≤ (S.funcArgSorts f)[i])
    (x y : S.Var) (hxy : S.varSort x = S.varSort y) :
    (Term.app f args hargs).substVar x y hxy =
      Term.app f (fun i ↦ (args i).substVar x y hxy)
        (fun i ↦ by rw [sort_substVar]; exact hargs i) := by simp [substVar_def]

@[simp] theorem substVar_self (t : Term S) (x : S.Var) (hxx : S.varSort x = S.varSort x := rfl) :
    t.substVar x x hxx = t := by simp [substVar_def]

/-- Substituting a variable for `x` when `x` does not occur in `t` leaves `t` unchanged. -/
theorem substVar_of_not_mem_vars {t : Term S} {x y : S.Var} (hxy : S.varSort x = S.varSort y)
    (hx : x ∉ t.vars) : t.substVar x y hxy = t :=
  Term.subst_of_not_mem_vars (hxy.trans (Term.sort_var y).symm) hx

@[simp] theorem length_substVar (t : Term S) (x y : S.Var) (hxy : S.varSort x = S.varSort y) :
    (t.substVar x y hxy).length = t.length := by simp [substVar_def]

end SubstVar

end Term

namespace Formula

section SubstVar

variable {S : Signature.{u}}

/-- Variable-for-variable substitution $\varphi(y/x)$ on formulas under
$\mathtt{t}(x) = \mathtt{t}(y)$. -/
noncomputable def substVar (φ : Formula S) (x y : S.Var) (hxy : S.varSort x = S.varSort y) :
    Formula S :=
  φ.subst (Term.var y) x (hxy.trans (Term.sort_var y).symm)

/-- Explicit unfolding of `Formula.substVar` in terms of `Formula.subst`. -/
theorem substVar_def (φ : Formula S) (x y : S.Var) (hxy : S.varSort x = S.varSort y) :
    φ.substVar x y hxy = φ.subst (Term.var y) x (hxy.trans (Term.sort_var y).symm) := by rfl

@[simp] theorem substVar_rel (P : S.Rel) (args : Fin (S.relArgSorts P).length → Term S)
    (hargs : ∀ i : Fin (S.relArgSorts P).length, (args i).sort ≤ (S.relArgSorts P)[i])
    (x y : S.Var) (hxy : S.varSort x = S.varSort y) :
    (Formula.rel P args hargs).substVar x y hxy =
      Formula.rel P (fun i ↦ (args i).substVar x y hxy)
        (fun i ↦ by rw [Term.sort_substVar]; exact hargs i) := by
  simp [substVar_def, Term.substVar_def]

@[simp] theorem substVar_neg (φ : Formula S) (x y : S.Var) (hxy : S.varSort x = S.varSort y) :
    φ.neg.substVar x y hxy = (φ.substVar x y hxy).neg := by simp [substVar_def]

@[simp] theorem substVar_conj (φ ψ : Formula S) (x y : S.Var) (hxy : S.varSort x = S.varSort y) :
    (φ.conj ψ).substVar x y hxy = (φ.substVar x y hxy).conj (ψ.substVar x y hxy) := by
  simp [substVar_def]

@[simp] theorem substVar_knows (t : Term S) (ht : t.sort = .agt) (φ : Formula S)
    (x y : S.Var) (hxy : S.varSort x = S.varSort y) :
    (Formula.knows t ht φ).substVar x y hxy =
      Formula.knows (t.substVar x y hxy) ((Term.sort_substVar t x y hxy).trans ht)
        (φ.substVar x y hxy) := by simp [substVar_def, Term.substVar_def]

@[simp] theorem substVar_all_same (x y : S.Var) (φ : Formula S) (hxy : S.varSort x = S.varSort y) :
    (Formula.all x φ).substVar x y hxy = Formula.all x φ := by simp [substVar_def]

@[simp] theorem substVar_all_of_ne {z x y : S.Var} (hzx : z ≠ x) (φ : Formula S)
    (hxy : S.varSort x = S.varSort y) :
    (Formula.all z φ).substVar x y hxy = Formula.all z (φ.substVar x y hxy) := by
  simp [substVar_def, hzx]

@[simp] theorem substVar_eqTerm (t₁ t₂ : Term S) (x y : S.Var) (hxy : S.varSort x = S.varSort y) :
    (Formula.eqTerm t₁ t₂).substVar x y hxy =
      Formula.eqTerm (t₁.substVar x y hxy) (t₂.substVar x y hxy) := by
  simp [substVar_def, Term.substVar_def]

@[simp] theorem substVar_neTerm (t₁ t₂ : Term S) (x y : S.Var) (hxy : S.varSort x = S.varSort y) :
    (Formula.neTerm t₁ t₂).substVar x y hxy =
      Formula.neTerm (t₁.substVar x y hxy) (t₂.substVar x y hxy) := by
  simp [substVar_def, Term.substVar_def]

@[simp] theorem substVar_imp (φ ψ : Formula S) (x y : S.Var) (hxy : S.varSort x = S.varSort y) :
    (φ.imp ψ).substVar x y hxy = (φ.substVar x y hxy).imp (ψ.substVar x y hxy) := by
  simp [substVar_def]

@[simp] theorem substVar_ex_same (x y : S.Var) (φ : Formula S) (hxy : S.varSort x = S.varSort y) :
    (Formula.ex x φ).substVar x y hxy = Formula.ex x φ := by simp [substVar_def]

@[simp] theorem substVar_ex_of_ne {z x y : S.Var} (hzx : z ≠ x) (φ : Formula S)
    (hxy : S.varSort x = S.varSort y) :
    (Formula.ex z φ).substVar x y hxy = Formula.ex z (φ.substVar x y hxy) := by
  simp [substVar_def, hzx]

@[simp] theorem substVar_unaryRel (P : S.Rel) (t : Term S) {τ : SortType}
    (hP : S.relArgSorts P = [τ]) (ht : t.sort ≤ τ) (x y : S.Var)
    (hxy : S.varSort x = S.varSort y) :
    (Formula.unaryRel P t hP ht).substVar x y hxy =
      Formula.unaryRel P (t.substVar x y hxy) hP (by rw [Term.sort_substVar]; exact ht) := by
  simp [substVar_def, Term.substVar_def]

@[simp] theorem substVar_self (φ : Formula S) (x : S.Var) (hxx : S.varSort x = S.varSort x := rfl) :
    φ.substVar x x hxx = φ := by simp [substVar_def]

/-- Substituting a variable for `x` when `x` is not free in `φ` leaves `φ` unchanged. -/
theorem substVar_of_not_mem_freeVars {φ : Formula S} {x y : S.Var}
    (hxy : S.varSort x = S.varSort y) (hx : x ∉ φ.freeVars) : φ.substVar x y hxy = φ :=
  Formula.subst_of_not_mem_freeVars (hxy.trans (Term.sort_var y).symm) hx

@[simp] theorem boundVars_substVar (φ : Formula S) (x y : S.Var) (hxy : S.varSort x = S.varSort y) :
    (φ.substVar x y hxy).boundVars = φ.boundVars := by simp [substVar_def]

@[simp] theorem length_substVar (φ : Formula S) (x y : S.Var) (hxy : S.varSort x = S.varSort y) :
    (φ.substVar x y hxy).length = φ.length := by simp [substVar_def]

end SubstVar

end Formula

/-! ### Kripke frames and two-sorted domain carriers -/

/-- A two-sorted constant-domain Kripke frame $F = \langle D, W, R \rangle$, where
$D = D_{\mathtt{agt}} \sqcup D_{\mathtt{obj}}$ is the disjoint union of non-empty agent and object
domains, $W$ is a non-empty set of worlds, and $R : D_{\mathtt{agt}} \to \mathcal{P}(W \times W)$
assigns a binary accessibility relation on $W$ to each agent. -/
structure Frame : Type (v + 1) where
  /-- Non-empty carrier type $D_{\mathtt{agt}}$ of epistemic agents. -/
  Agent : Type v
  /-- Non-empty carrier type $D_{\mathtt{obj}}$ of non-agent objects. -/
  Object : Type v
  /-- Non-empty carrier type $W$ of possible worlds. -/
  World : Type v
  /-- Inhabitation witness for the agent domain $D_{\mathtt{agt}}$. -/
  nonempty_agent : Nonempty Agent
  /-- Inhabitation witness for the object domain $D_{\mathtt{obj}}$. -/
  nonempty_object : Nonempty Object
  /-- Inhabitation witness for the world set $W$. -/
  nonempty_world : Nonempty World
  /-- Agent-indexed epistemic accessibility relation $R : D_{\mathtt{agt}} \to \mathcal{P}(W \times
  W)$. -/
  rel : Agent → Set (World × World)

/-- Concrete universe-polymorphic benchmark frame with two agents, two objects, two worlds, and
universal epistemic accessibility. -/
@[expose]
def canonicalFrame : Frame.{v} where
  Agent := ULift.{v} Bool
  Object := ULift.{v} Bool
  World := ULift.{v} Bool
  nonempty_agent := ⟨⟨false⟩⟩
  nonempty_object := ⟨⟨false⟩⟩
  nonempty_world := ⟨⟨false⟩⟩
  rel _ := Set.univ

/-- `Frame.{v}` is inhabited in every universe `v`. -/
instance instNonemptyFrame : Nonempty Frame.{v} := ⟨canonicalFrame.{v}⟩

namespace Frame

/-- Typeclass wrapper exposing non-emptiness of `F.Agent`. -/
instance instNonemptyAgent (F : Frame.{v}) : Nonempty F.Agent := F.nonempty_agent

/-- Typeclass wrapper exposing non-emptiness of `F.Object`. -/
instance instNonemptyObject (F : Frame.{v}) : Nonempty F.Object := F.nonempty_object

/-- Typeclass wrapper exposing non-emptiness of `F.World`. -/
instance instNonemptyWorld (F : Frame.{v}) : Nonempty F.World := F.nonempty_world

/-- Disjoint-union total domain $D = D_{\mathtt{agt\_or\_obj}} = D_{\mathtt{agt}} \sqcup
D_{\mathtt{obj}}$ of a frame `F`. -/
@[expose]
def Domain (F : Frame.{v}) : Type v := F.Agent ⊕ F.Object

/-- Explicit unfolding of `Frame.Domain`. -/
theorem domain_def (F : Frame.{v}) : F.Domain = (F.Agent ⊕ F.Object) := by rfl

/-- The total domain $D$ of any frame is non-empty. -/
instance instNonemptyDomain (F : Frame.{v}) : Nonempty F.Domain :=
  F.nonempty_agent.map Sum.inl

/-- Subset $D_\tau \subseteq D$ associated with each sort $\tau \in \mathtt{TYPE}$. -/
def domOfSort (F : Frame.{v}) : SortType → Set F.Domain
  | .agt => Set.range Sum.inl
  | .obj => Set.range Sum.inr
  | .agtOrObj => Set.univ

/-- Explicit unfolding of `Frame.domOfSort`. -/
theorem domOfSort_def (F : Frame.{v}) (τ : SortType) :
    F.domOfSort τ =
      match τ with
      | .agt => Set.range Sum.inl
      | .obj => Set.range Sum.inr
      | .agtOrObj => Set.univ := by rfl

/-- Explicit characterization of the agent domain subset $D_{\mathtt{agt}} \subseteq D$. -/
theorem domOfSort_agt (F : Frame.{v}) : F.domOfSort .agt = Set.range Sum.inl := by rfl

/-- Explicit characterization of the object domain subset $D_{\mathtt{obj}} \subseteq D$. -/
theorem domOfSort_obj (F : Frame.{v}) : F.domOfSort .obj = Set.range Sum.inr := by rfl

/-- Explicit characterization of the full domain subset $D_{\mathtt{agt\_or\_obj}} = D$. -/
theorem domOfSort_agtOrObj (F : Frame.{v}) : F.domOfSort .agtOrObj = Set.univ := by rfl

@[simp]
theorem mem_domOfSort_agt {F : Frame.{v}} {d : F.Domain} :
    d ∈ F.domOfSort .agt ↔ ∃ i : F.Agent, Sum.inl i = d := by rfl

@[simp]
theorem mem_domOfSort_obj {F : Frame.{v}} {d : F.Domain} :
    d ∈ F.domOfSort .obj ↔ ∃ o : F.Object, Sum.inr o = d := by rfl

@[simp]
theorem mem_domOfSort_agtOrObj {F : Frame.{v}} (d : F.Domain) :
    d ∈ F.domOfSort .agtOrObj := by trivial

/-- The agent and object domain subsets $D_{\mathtt{agt}}$ and $D_{\mathtt{obj}}$ are disjoint. -/
theorem disjoint_domOfSort_agt_obj (F : Frame.{v}) :
    Disjoint (F.domOfSort .agt) (F.domOfSort .obj) := by
  rw [Set.disjoint_iff]
  rintro d ⟨⟨i, rfl⟩, ⟨o, ho⟩⟩
  nomatch ho

/-- Distinct base sorts have disjoint domain subsets in `F.Domain`. -/
theorem disjoint_domOfSort_of_isBase_of_ne (F : Frame.{v}) {τ₁ τ₂ : SortType}
    (h₁ : τ₁.IsBase) (h₂ : τ₂.IsBase) (hne : τ₁ ≠ τ₂) :
    Disjoint (F.domOfSort τ₁) (F.domOfSort τ₂) := by
  cases h₁ <;> cases h₂
  · exact absurd rfl hne
  · exact F.disjoint_domOfSort_agt_obj
  · exact F.disjoint_domOfSort_agt_obj.symm
  · exact absurd rfl hne

/-- The union of the agent and object subsets equals $D_{\mathtt{agt\_or\_obj}}$. -/
theorem domOfSort_agt_union_obj (F : Frame.{v}) :
    F.domOfSort .agt ∪ F.domOfSort .obj = F.domOfSort .agtOrObj := by
  ext d
  rcases d with i | o
  · exact ⟨fun _ ↦ mem_domOfSort_agtOrObj _, fun _ ↦ Or.inl ⟨i, rfl⟩⟩
  · exact ⟨fun _ ↦ mem_domOfSort_agtOrObj _, fun _ ↦ Or.inr ⟨o, rfl⟩⟩

/-- Subtyping $\tau_1 \preccurlyeq \tau_2$ induces subset inclusion $D_{\tau_1} \subseteq
D_{\tau_2}$. -/
theorem domOfSort_mono (F : Frame.{v}) {τ₁ τ₂ : SortType} (h : τ₁ ≤ τ₂) :
    F.domOfSort τ₁ ⊆ F.domOfSort τ₂ := by
  rw [SortType.le_def] at h
  rcases h with rfl | rfl
  · exact Set.Subset.rfl
  · intro d _
    exact F.mem_domOfSort_agtOrObj d

/-- Because both $D_{\mathtt{agt}}$ and $D_{\mathtt{obj}}$ are non-empty, domain inclusion
$D_{\tau_1} \subseteq D_{\tau_2}$ is equivalent to syntactic subtyping $\tau_1 \preccurlyeq
\tau_2$. -/
theorem domOfSort_subset_iff {F : Frame.{v}} {τ₁ τ₂ : SortType} :
    F.domOfSort τ₁ ⊆ F.domOfSort τ₂ ↔ τ₁ ≤ τ₂ := by
  refine ⟨fun h ↦ ?_, F.domOfSort_mono⟩
  cases τ₁ <;> cases τ₂
  · exact le_rfl
  · obtain ⟨i⟩ := F.nonempty_agent
    rcases mem_domOfSort_obj.mp (h (mem_domOfSort_agt.mpr ⟨i, rfl⟩)) with ⟨_, hi⟩
    nomatch hi
  · exact SortType.le_agtOrObj _
  · obtain ⟨o⟩ := F.nonempty_object
    rcases mem_domOfSort_agt.mp (h (mem_domOfSort_obj.mpr ⟨o, rfl⟩)) with ⟨_, ho⟩
    nomatch ho
  · exact le_rfl
  · exact SortType.le_agtOrObj _
  · obtain ⟨o⟩ := F.nonempty_object
    rcases mem_domOfSort_agt.mp (h (mem_domOfSort_agtOrObj (Sum.inr o))) with ⟨_, ho⟩
    nomatch ho
  · obtain ⟨i⟩ := F.nonempty_agent
    rcases mem_domOfSort_obj.mp (h (mem_domOfSort_agtOrObj (Sum.inl i))) with ⟨_, hi⟩
    nomatch hi
  · exact le_rfl

/-- Subtype carrier $D_\tau = \{ d \in D \mid d \in D_\tau \}$ of domain elements of sort `τ`. -/
@[expose]
def Elem (F : Frame.{v}) (τ : SortType) : Type v :=
  { d : F.Domain // d ∈ F.domOfSort τ }

/-- Explicit unfolding of `Frame.Elem`. -/
theorem elem_def (F : Frame.{v}) (τ : SortType) :
    F.Elem τ = { d : F.Domain // d ∈ F.domOfSort τ } := by rfl

/-- Two typed domain elements of the same sort are equal when their underlying elements of
`F.Domain` are equal. -/
@[ext]
theorem Elem.ext {F : Frame.{v}} {τ : SortType} {e₁ e₂ : F.Elem τ} (h : e₁.1 = e₂.1) :
    e₁ = e₂ :=
  Subtype.ext h

/-- Every sort carrier `F.Elem τ` is non-empty. -/
instance instNonemptyElem (F : Frame.{v}) (τ : SortType) : Nonempty (F.Elem τ) := by
  cases τ
  · obtain ⟨i⟩ := F.nonempty_agent
    exact ⟨⟨Sum.inl i, i, rfl⟩⟩
  · obtain ⟨o⟩ := F.nonempty_object
    exact ⟨⟨Sum.inr o, o, rfl⟩⟩
  · obtain ⟨i⟩ := F.nonempty_agent
    exact ⟨⟨Sum.inl i, trivial⟩⟩

/-- Elements inhabiting distinct base sorts cannot have equal underlying values in `F.Domain`. -/
theorem Elem.val_ne_of_isBase_of_ne {F : Frame.{v}} {τ₁ τ₂ : SortType}
    (h₁ : τ₁.IsBase) (h₂ : τ₂.IsBase) (hne : τ₁ ≠ τ₂)
    (e₁ : F.Elem τ₁) (e₂ : F.Elem τ₂) :
    e₁.1 ≠ e₂.1 := by
  intro heq
  have hdisj := Set.disjoint_left.mp (F.disjoint_domOfSort_of_isBase_of_ne h₁ h₂ hne) e₁.2
  exact hdisj (heq ▸ e₂.2)

/-- Coercion along syntactic subtyping $\tau_1 \preccurlyeq \tau_2$ from $D_{\tau_1}$ into
$D_{\tau_2}$. -/
def Elem.ofLE {F : Frame.{v}} {τ₁ τ₂ : SortType} (h : τ₁ ≤ τ₂) (e : F.Elem τ₁) : F.Elem τ₂ :=
  ⟨e.1, F.domOfSort_mono h e.2⟩

@[simp]
theorem Elem.val_ofLE {F : Frame.{v}} {τ₁ τ₂ : SortType} (h : τ₁ ≤ τ₂) (e : F.Elem τ₁) :
    (e.ofLE h).1 = e.1 := by rfl

@[simp]
theorem Elem.ofLE_refl {F : Frame.{v}} {τ : SortType} (e : F.Elem τ) :
    e.ofLE le_rfl = e := by rfl

/-- Sort-cast transport along an equality $\tau_1 = \tau_2$, preserving the underlying domain
value. -/
def Elem.castSort {F : Frame.{v}} {τ₁ τ₂ : SortType} (h : τ₁ = τ₂) (e : F.Elem τ₁) : F.Elem τ₂ :=
  e.ofLE h.le

@[simp]
theorem Elem.val_castSort {F : Frame.{v}} {τ₁ τ₂ : SortType} (h : τ₁ = τ₂) (e : F.Elem τ₁) :
    (e.castSort h).1 = e.1 := by rfl

@[simp]
theorem Elem.castSort_rfl {F : Frame.{v}} {τ : SortType} (e : F.Elem τ) :
    e.castSort rfl = e := by rfl

@[simp]
theorem Elem.castSort_trans {F : Frame.{v}} {τ₁ τ₂ τ₃ : SortType}
    (h₁₂ : τ₁ = τ₂) (h₂₃ : τ₂ = τ₃) (e : F.Elem τ₁) :
    (e.castSort h₁₂).castSort h₂₃ = e.castSort (h₁₂.trans h₂₃) := by rfl

@[simp]
theorem Elem.ofLE_castSort {F : Frame.{v}} {τ₁ τ₂ τ₃ : SortType}
    (h₁₂ : τ₁ = τ₂) (h₂₃ : τ₂ ≤ τ₃) (e : F.Elem τ₁) :
    (e.castSort h₁₂).ofLE h₂₃ = e.ofLE (h₁₂.le.trans h₂₃) := by rfl

/-- Projection from the agent sort carrier `F.Elem .agt` to `F.Agent`. -/
def toAgent {F : Frame.{v}} : F.Elem .agt → F.Agent
  | ⟨.inl i, _⟩ => i
  | ⟨.inr _, h⟩ => False.elim (by rcases h with ⟨_, h⟩; nomatch h)

/-- Canonical embedding of an agent `i : F.Agent` into `F.Elem .agt`. -/
def ofAgent (F : Frame.{v}) (i : F.Agent) : F.Elem .agt :=
  ⟨.inl i, ⟨i, rfl⟩⟩

@[simp]
theorem val_ofAgent (F : Frame.{v}) (i : F.Agent) : (F.ofAgent i).1 = Sum.inl i := by rfl

@[simp]
theorem toAgent_ofAgent (F : Frame.{v}) (i : F.Agent) : F.toAgent (F.ofAgent i) = i := by rfl

@[simp]
theorem ofAgent_toAgent (F : Frame.{v}) (e : F.Elem .agt) : F.ofAgent (F.toAgent e) = e := by
  rcases e with ⟨i | o, h⟩
  · rfl
  · rcases h with ⟨_, h⟩; nomatch h

@[simp]
theorem inl_toAgent {F : Frame.{v}} (e : F.Elem .agt) :
    (Sum.inl (F.toAgent e) : F.Domain) = e.1 := by
  rcases e with ⟨i | o, h⟩
  · rfl
  · rcases h with ⟨_, h⟩; nomatch h

/-- Two agent-sorted domain elements with equal underlying `F.Domain` values project to the same
agent. -/
theorem toAgent_eq_of_val_eq {F : Frame.{v}} {e₁ e₂ : F.Elem .agt} (h : e₁.1 = e₂.1) :
    F.toAgent e₁ = F.toAgent e₂ :=
  congrArg F.toAgent (Elem.ext h)

/-- Canonical bijection between `F.Elem .agt` and `F.Agent`. -/
def elemAgtEquiv (F : Frame.{v}) : F.Elem .agt ≃ F.Agent where
  toFun := F.toAgent
  invFun := F.ofAgent
  left_inv := F.ofAgent_toAgent
  right_inv := F.toAgent_ofAgent

@[simp]
theorem elemAgtEquiv_apply (F : Frame.{v}) (e : F.Elem .agt) :
    F.elemAgtEquiv e = F.toAgent e := by rfl

@[simp]
theorem elemAgtEquiv_symm_apply (F : Frame.{v}) (i : F.Agent) :
    F.elemAgtEquiv.symm i = F.ofAgent i := by rfl

/-- Projection from the object sort carrier `F.Elem .obj` to `F.Object`. -/
def toObject {F : Frame.{v}} : F.Elem .obj → F.Object
  | ⟨.inr o, _⟩ => o
  | ⟨.inl _, h⟩ => False.elim (by rcases h with ⟨_, h⟩; nomatch h)

/-- Canonical embedding of an object `o : F.Object` into `F.Elem .obj`. -/
def ofObject (F : Frame.{v}) (o : F.Object) : F.Elem .obj :=
  ⟨.inr o, ⟨o, rfl⟩⟩

@[simp]
theorem val_ofObject (F : Frame.{v}) (o : F.Object) : (F.ofObject o).1 = Sum.inr o := by rfl

@[simp]
theorem toObject_ofObject (F : Frame.{v}) (o : F.Object) : F.toObject (F.ofObject o) = o := by rfl

@[simp]
theorem ofObject_toObject (F : Frame.{v}) (e : F.Elem .obj) : F.ofObject (F.toObject e) = e := by
  rcases e with ⟨i | o, h⟩
  · rcases h with ⟨_, h⟩; nomatch h
  · rfl

@[simp]
theorem inr_toObject {F : Frame.{v}} (e : F.Elem .obj) :
    (Sum.inr (F.toObject e) : F.Domain) = e.1 := by
  rcases e with ⟨i | o, h⟩
  · rcases h with ⟨_, h⟩; nomatch h
  · rfl

/-- Canonical bijection between `F.Elem .obj` and `F.Object`. -/
def elemObjEquiv (F : Frame.{v}) : F.Elem .obj ≃ F.Object where
  toFun := F.toObject
  invFun := F.ofObject
  left_inv := F.ofObject_toObject
  right_inv := F.toObject_ofObject

@[simp]
theorem elemObjEquiv_apply (F : Frame.{v}) (e : F.Elem .obj) :
    F.elemObjEquiv e = F.toObject e := by rfl

@[simp]
theorem elemObjEquiv_symm_apply (F : Frame.{v}) (o : F.Object) :
    F.elemObjEquiv.symm o = F.ofObject o := by rfl

/-- Dependently typed tuple carrier $D_{\tau_1} \times \cdots \times D_{\tau_n}$ for a list of
parameter sorts `τs`. -/
@[expose]
def Tuple (F : Frame.{v}) (τs : List SortType) : Type v :=
  (i : Fin τs.length) → F.Elem τs[i]

/-- Explicit unfolding of `Frame.Tuple`. -/
theorem tuple_def (F : Frame.{v}) (τs : List SortType) :
    F.Tuple τs = ((i : Fin τs.length) → F.Elem τs[i]) := by rfl

/-- Pointwise extensionality for typed tuples `F.Tuple τs`. -/
@[ext]
theorem Tuple.ext {F : Frame.{v}} {τs : List SortType} {ds₁ ds₂ : F.Tuple τs}
    (h : ∀ i, ds₁ i = ds₂ i) : ds₁ = ds₂ :=
  funext h

/-- Every typed tuple space `F.Tuple τs` is inhabited. -/
instance instNonemptyTuple (F : Frame.{v}) (τs : List SortType) : Nonempty (F.Tuple τs) :=
  inferInstanceAs (Nonempty ((i : Fin τs.length) → F.Elem τs[i]))

/-- Erasure of a typed tuple `ds : F.Tuple τs` to its underlying list of `F.Domain` elements. -/
def Tuple.toList {F : Frame.{v}} {τs : List SortType} (ds : F.Tuple τs) : List F.Domain :=
  List.ofFn (fun i ↦ (ds i).1)

/-- Explicit unfolding of `Frame.Tuple.toList`. -/
theorem Tuple.toList_def {F : Frame.{v}} {τs : List SortType} (ds : F.Tuple τs) :
    ds.toList = List.ofFn (fun i ↦ (ds i).1) := by rfl

@[simp]
theorem Tuple.length_toList {F : Frame.{v}} {τs : List SortType} (ds : F.Tuple τs) :
    ds.toList.length = τs.length := by
  exact List.length_ofFn

/-- Erasing sort membership proofs via `Tuple.toList` is injective at any fixed sort signature
`τs`. -/
theorem Tuple.toList_injective {F : Frame.{v}} {τs : List SortType} :
    Function.Injective (@Frame.Tuple.toList F τs) := by
  intro ds₁ ds₂ h
  ext i
  exact congr_fun (List.ofFn_injective h) i

@[simp]
theorem Tuple.toList_inj {F : Frame.{v}} {τs : List SortType} {ds₁ ds₂ : F.Tuple τs} :
    ds₁.toList = ds₂.toList ↔ ds₁ = ds₂ :=
  Tuple.toList_injective.eq_iff

/-- Uniform-arity relation extension $X \subseteq D^n$ for some $n \in \mathbb{N}$, representing
elements of $\bigcup_{n \in \mathbb{N}} \mathcal{P}(D^n)$. -/
@[expose]
def RelExtension (F : Frame.{v}) : Type v :=
  { X : Set (List F.Domain) // ∃ n : ℕ, ∀ xs ∈ X, xs.length = n }

/-- Explicit unfolding of `Frame.RelExtension`. -/
theorem relExtension_def (F : Frame.{v}) :
    F.RelExtension = { X : Set (List F.Domain) // ∃ n : ℕ, ∀ xs ∈ X, xs.length = n } := by rfl

/-- Extensionality for uniform-arity relation extensions `F.RelExtension`. -/
@[ext]
theorem RelExtension.ext {F : Frame.{v}} {X₁ X₂ : F.RelExtension} (h : X₁.1 = X₂.1) :
    X₁ = X₂ :=
  Subtype.ext h

/-- The empty relation extension $\emptyset \in \bigcup_{n \in \mathbb{N}} \mathcal{P}(D^n)$. -/
def emptyRelExtension (F : Frame.{v}) : F.RelExtension :=
  ⟨∅, 0, by simp⟩

@[simp]
theorem val_emptyRelExtension (F : Frame.{v}) : F.emptyRelExtension.1 = ∅ := by rfl

/-- `F.RelExtension` is non-empty for every frame `F`. -/
instance instNonemptyRelExtension (F : Frame.{v}) : Nonempty F.RelExtension :=
  ⟨F.emptyRelExtension⟩

/-- Diagonal binary relation $\{\langle d, d \rangle \mid d \in D_{\mathtt{agt\_or\_obj}}\}$ on
`F.Domain` interpreting equality $=$. -/
def diagRelSet (F : Frame.{v}) : Set (List F.Domain) :=
  { xs | ∃ d : F.Domain, xs = [d, d] }

/-- Explicit unfolding of `Frame.diagRelSet`. -/
theorem diagRelSet_def (F : Frame.{v}) :
    F.diagRelSet = { xs | ∃ d : F.Domain, xs = [d, d] } := by rfl

@[simp]
theorem mem_diagRelSet {F : Frame.{v}} {xs : List F.Domain} :
    xs ∈ F.diagRelSet ↔ ∃ d : F.Domain, xs = [d, d] := by rfl

/-- A two-element list `[d₁, d₂]` belongs to `F.diagRelSet` if and only if `d₁ = d₂`. -/
theorem pair_mem_diagRelSet {F : Frame.{v}} {d₁ d₂ : F.Domain} :
    [d₁, d₂] ∈ F.diagRelSet ↔ d₁ = d₂ := by
  simp only [mem_diagRelSet, List.cons.injEq, and_true]
  exact ⟨fun ⟨_, h₁, h₂⟩ ↦ h₁.trans h₂.symm, fun h ↦ ⟨d₁, rfl, h.symm⟩⟩

/-- Bundled uniform-arity relation extension for the diagonal equality relation on `F.Domain`. -/
def diagRelExtension (F : Frame.{v}) : F.RelExtension :=
  ⟨F.diagRelSet, 2, by rintro _ ⟨d, rfl⟩; rfl⟩

@[simp] theorem val_diagRelExtension (F : Frame.{v}) : F.diagRelExtension.1 = F.diagRelSet := by rfl

/-- Lift of a typed tuple subset $A \subseteq D_{\tau_1} \times \cdots \times D_{\tau_n}$ to its
erased uniform-arity relation extension in `F.RelExtension`. -/
def Tuple.setToRelExtension {F : Frame.{v}} {τs : List SortType} (A : Set (F.Tuple τs)) :
    F.RelExtension :=
  ⟨Tuple.toList '' A, τs.length, by rintro _ ⟨ds, _, rfl⟩; exact ds.length_toList⟩

@[simp] theorem Tuple.val_setToRelExtension {F : Frame.{v}} {τs : List SortType}
    (A : Set (F.Tuple τs)) :
    (Tuple.setToRelExtension A).1 = Tuple.toList '' A := by rfl

/-- Membership of an erased tuple `ds.toList` in `(Tuple.setToRelExtension A).1` coincides with
`ds ∈ A`. -/
theorem Tuple.mem_val_setToRelExtension {F : Frame.{v}} {τs : List SortType}
    {A : Set (F.Tuple τs)} {ds : F.Tuple τs} :
    ds.toList ∈ (Tuple.setToRelExtension A).1 ↔ ds ∈ A := by
  rw [Tuple.val_setToRelExtension]
  exact ⟨fun ⟨ds', hds', heq⟩ ↦ Tuple.toList_injective heq ▸ hds', fun hds ↦ ⟨ds, hds, rfl⟩⟩

end Frame

/-! ### Variable valuations -/

/-- A sort-respecting variable valuation $v : \mathtt{Var} \to D$ assigning to each variable
$x \in \mathtt{Var}$ an element $v(x) \in D_{\mathtt{t}(x)}$. -/
structure Valuation (F : Frame.{v}) (S : Signature.{u}) : Type (max u v) where
  /-- Underlying dependent variable assignment $x \mapsto v(x) \in D_{\mathtt{t}(x)}$. -/
  apply : (x : S.Var) → F.Elem (S.varSort x)

namespace Valuation

section Basic

variable {F : Frame.{v}} {S : Signature.{u}}

/-- Function-application coercion allowing `v x` notation for `v : Valuation F S`. -/
instance instCoeFun : CoeFun (Valuation F S) (fun _ ↦ (x : S.Var) → F.Elem (S.varSort x)) :=
  ⟨Valuation.apply⟩

@[simp] theorem mk_apply (f : (x : S.Var) → F.Elem (S.varSort x)) (x : S.Var) :
    (Valuation.mk f : Valuation F S) x = f x := by rfl

/-- Two valuations are equal if and only if they assign equal elements to every variable. -/
@[ext]
theorem ext {v₁ v₂ : Valuation F S} (h : ∀ x : S.Var, v₁ x = v₂ x) : v₁ = v₂ := by
  cases v₁
  cases v₂
  congr
  exact funext h

/-- For every frame `F` and signature `S`, the space of valuations `Valuation F S` is non-empty. -/
instance instNonempty (F : Frame.{v}) (S : Signature.{u}) : Nonempty (Valuation F S) :=
  (inferInstance : Nonempty ((x : S.Var) → F.Elem (S.varSort x))).map Valuation.mk

/-- Updated valuation $v[x \mapsto d]$ assigning `d` to `x` and `v z` to every variable `z ≠ x`. -/
noncomputable def update (v : Valuation F S) (x : S.Var)
    (d : F.Elem (S.varSort x)) : Valuation F S where
  apply z := by
    classical
    exact if h : z = x then d.castSort (congrArg S.varSort h.symm) else v z

@[simp]
theorem update_same (v : Valuation F S) (x : S.Var) (d : F.Elem (S.varSort x)) :
    (v.update x d) x = d := by
  classical
  change (if h : x = x then d.castSort (congrArg S.varSort h.symm) else v x) = d
  simp

@[simp]
theorem update_of_ne (v : Valuation F S) {x : S.Var} (d : F.Elem (S.varSort x))
    {z : S.Var} (hzx : z ≠ x) :
    (v.update x d) z = v z := by
  classical
  change (if h : z = x then d.castSort (congrArg S.varSort h.symm) else v z) = v z
  split_ifs with h
  · exact absurd h hzx
  · rfl

@[simp]
theorem update_idem (v : Valuation F S) (x : S.Var) (d₁ d₂ : F.Elem (S.varSort x)) :
    (v.update x d₁).update x d₂ = v.update x d₂ := by
  ext z
  by_cases hzx : z = x
  · subst hzx; simp
  · simp [hzx]

@[simp]
theorem update_eq_self (v : Valuation F S) (x : S.Var) :
    v.update x (v x) = v := by
  ext z
  by_cases hzx : z = x
  · subst hzx; simp
  · simp [hzx]

/-- Updating a valuation at two distinct variables commutes. -/
theorem update_comm (v : Valuation F S) {x y : S.Var} (hxy : x ≠ y)
    (dx : F.Elem (S.varSort x)) (dy : F.Elem (S.varSort y)) :
    (v.update x dx).update y dy = (v.update y dy).update x dx := by
  ext z
  by_cases hzy : z = y
  · subst hzy; simp [hxy.symm]
  · by_cases hzx : z = x
    · subst hzx; simp [hxy]
    · simp [hzx, hzy]

/-- Reassignment valuation $v[x \mapsto v(y)]$ under the sort-matching hypothesis
$\mathtt{t}(x) = \mathtt{t}(y)$. -/
noncomputable def substVar (v : Valuation F S) (x y : S.Var)
    (hxy : S.varSort x = S.varSort y) : Valuation F S :=
  v.update x ((v y).castSort hxy.symm)

/-- Explicit unfolding of `Valuation.substVar`. -/
theorem substVar_def (v : Valuation F S) (x y : S.Var) (hxy : S.varSort x = S.varSort y) :
    v.substVar x y hxy = v.update x ((v y).castSort hxy.symm) := by rfl

/-- Evaluating `v.substVar x y hxy` at `x` yields `v y` cast along `hxy.symm`. -/
theorem substVar_same (v : Valuation F S) (x y : S.Var) (hxy : S.varSort x = S.varSort y) :
    (v.substVar x y hxy) x = (v y).castSort hxy.symm := by
  simp [substVar_def]

@[simp]
theorem val_substVar_same (v : Valuation F S) (x y : S.Var) (hxy : S.varSort x = S.varSort y) :
    ((v.substVar x y hxy) x).1 = (v y).1 := by
  simp [substVar_def]

@[simp]
theorem substVar_of_ne (v : Valuation F S) {x y : S.Var} (hxy : S.varSort x = S.varSort y)
    {z : S.Var} (hzx : z ≠ x) :
    (v.substVar x y hxy) z = v z := by
  simp [substVar_def, hzx]

@[simp]
theorem substVar_self (v : Valuation F S) (x : S.Var) (hxx : S.varSort x = S.varSort x := rfl) :
    v.substVar x x hxx = v := by
  simp [substVar_def]

/-- Updating `v` at a variable `z` distinct from both `x` and `y` commutes with `substVar x y`. -/
theorem update_substVar_comm (v : Valuation F S) {x y z : S.Var}
    (hxy : S.varSort x = S.varSort y) (hzx : z ≠ x) (hzy : z ≠ y)
    (d : F.Elem (S.varSort z)) :
    (v.update z d).substVar x y hxy = (v.substVar x y hxy).update z d := by
  rw [substVar_def, substVar_def, v.update_of_ne d hzy.symm]
  exact v.update_comm hzx d _

/-- When `v x` and `v y` have equal underlying domain values, substituting `x` for `z` and `y` for
`z` in `v` yield identical valuations. -/
theorem substVar_eq_of_val_eq (v : Valuation F S) {z x y : S.Var}
    (hzx : S.varSort z = S.varSort x) (hzy : S.varSort z = S.varSort y)
    (hval : (v x).1 = (v y).1) :
    v.substVar z x hzx = v.substVar z y hzy := by
  rw [substVar_def, substVar_def]
  congr 1
  exact Frame.Elem.ext (by simp [hval])

end Basic

end Valuation

/-! ### Standard term-modal Kripke models, satisfaction, and validity -/

/-- A standard two-sorted term-modal Kripke model $M = \langle D, W, R, I \rangle$ over signature
`S`, extending a frame with non-rigid world-indexed interpretations of constants, function symbols,
and non-equality relation symbols (while equality $=$ is interpreted uniformly as the diagonal on
$D_{\mathtt{agt\_or\_obj}}$). -/
structure Model (S : Signature.{u}) : Type (max u (v + 1)) extends Frame.{v} where
  /-- Non-rigid constant interpretation $I(c, w) \in D_{\mathtt{t}(c)}$. -/
  interpConst : (c : S.Const) → World → toFrame.Elem (S.constSort c)
  /-- Non-rigid function interpretation $I(f, w) : D_{\tau_1} \times \cdots \times D_{\tau_n} \to
  D_{\tau_{n+1}}$. -/
  interpFunc : (f : S.Func) → World → toFrame.Tuple (S.funcArgSorts f) →
    toFrame.Elem (S.funcRetSort f)
  /-- Relation interpretation $I(P, w) \subseteq D_{\tau_1} \times \cdots \times D_{\tau_n}$ for
  $P \in \mathtt{Rel} \setminus \{=\}$. -/
  interpRel : (P : { P : S.Rel // P ≠ S.eqRel }) → World → Set (toFrame.Tuple (S.relArgSorts P.1))

private def canonicalFrameElem : (τ : SortType) → canonicalFrame.{v}.Elem τ
  | .agt => canonicalFrame.ofAgent ⟨false⟩
  | .obj => canonicalFrame.ofObject ⟨false⟩
  | .agtOrObj => ⟨Sum.inl ⟨false⟩, trivial⟩

/-- Concrete benchmark standard model over `canonicalFrame` for any signature `S`. -/
def canonicalModel (S : Signature.{u}) : Model.{u, v} S where
  toFrame := canonicalFrame.{v}
  interpConst c _ := canonicalFrameElem (S.constSort c)
  interpFunc f _ _ := canonicalFrameElem (S.funcRetSort f)
  interpRel _ _ := ∅

/-- `Model.{u, v} S` is inhabited for every signature `S` and universe `v`. -/
instance instNonemptyModel (S : Signature.{u}) : Nonempty (Model.{u, v} S) :=
  ⟨canonicalModel.{u, v} S⟩

namespace Model

section Semantics

variable {S : Signature.{u}}

private theorem list_ofFn_len_one {α : Type*} {n : ℕ} (hn : n = 1) (f : Fin n → α) :
    List.ofFn f = [f ⟨0, by omega⟩] := by
  subst hn; rfl

private theorem list_ofFn_len_two {α : Type*} {n : ℕ} (hn : n = 2) (f : Fin n → α) :
    List.ofFn f = [f ⟨0, by omega⟩, f ⟨1, by omega⟩] := by
  subst hn; rfl

/-- Total relation interpretation $I(P, w) \subseteq D^n$ for an arbitrary $P \in \mathtt{Rel}$
(including $=$), sending `S.eqRel` to `M.toFrame.diagRelSet` and every $P \neq {=}$ to the erased
tuple set of `M.interpRel ⟨P, h⟩ w`. -/
noncomputable def relSet (M : Model.{u, v} S) (P : S.Rel) (w : M.World) : Set (List M.Domain) := by
  classical
  exact if h : P = S.eqRel then M.toFrame.diagRelSet
    else Frame.Tuple.toList '' M.interpRel ⟨P, h⟩ w

@[simp]
theorem relSet_eqRel (M : Model.{u, v} S) (w : M.World) :
    M.relSet S.eqRel w = M.toFrame.diagRelSet := by
  classical
  change (if h : S.eqRel = S.eqRel then M.toFrame.diagRelSet
    else Frame.Tuple.toList '' M.interpRel ⟨S.eqRel, h⟩ w) = M.toFrame.diagRelSet
  simp

/-- For $P \neq {=}$, `M.relSet P w` is the image under `Tuple.toList` of `M.interpRel ⟨P, h⟩ w`. -/
theorem relSet_of_ne (M : Model.{u, v} S) {P : S.Rel} (h : P ≠ S.eqRel) (w : M.World) :
    M.relSet P w = Frame.Tuple.toList '' M.interpRel ⟨P, h⟩ w := by
  classical
  change (if h' : P = S.eqRel then M.toFrame.diagRelSet
    else Frame.Tuple.toList '' M.interpRel ⟨P, h'⟩ w) = _
  simp [h]

/-- Because `Tuple.toList` is injective, membership of an erased tuple `ds.toList` in
`M.relSet P w` for $P \neq {=}$ coincides with `ds ∈ M.interpRel ⟨P, h⟩ w`. -/
theorem mem_relSet_of_ne (M : Model.{u, v} S) {P : S.Rel} (h : P ≠ S.eqRel) (w : M.World)
    (ds : M.toFrame.Tuple (S.relArgSorts P)) :
    ds.toList ∈ M.relSet P w ↔ ds ∈ M.interpRel ⟨P, h⟩ w := by
  rw [M.relSet_of_ne h w]
  exact ⟨fun ⟨ds', hds', heq⟩ ↦ Frame.Tuple.toList_injective heq ▸ hds', fun hds ↦ ⟨ds, hds, rfl⟩⟩

/-- Extension $\llbracket t \rrbracket^{I, v}_w \in D_{\mathtt{t}(t)}$ of a term `t` in model `M`
at world `w` under valuation `v`. -/
def evalTerm (M : Model.{u, v} S) (w : M.World) (v : Valuation M.toFrame S)
    (t : Term S) : M.toFrame.Elem t.sort :=
  Term.recOnTerm
    (motive := fun t ↦ M.toFrame.Elem t.sort)
    (fun x ↦ (v x).castSort (Term.sort_var x).symm)
    (fun c ↦ (M.interpConst c w).castSort (Term.sort_const c).symm)
    (fun f args hargs ih ↦
      (M.interpFunc f w (fun i ↦ (ih i).ofLE (hargs i))).castSort (Term.sort_app f args hargs).symm)
    t

@[simp]
theorem evalTerm_var (M : Model.{u, v} S) (w : M.World) (v : Valuation M.toFrame S) (x : S.Var) :
    M.evalTerm w v (Term.var x) = (v x).castSort (Term.sort_var x).symm := by
  unfold evalTerm
  rw [Term.recOnTerm_var (motive := fun t ↦ M.toFrame.Elem t.sort)]

@[simp]
theorem evalTerm_const (M : Model.{u, v} S) (w : M.World) (v : Valuation M.toFrame S)
    (c : S.Const) :
    M.evalTerm w v (Term.const c) = (M.interpConst c w).castSort (Term.sort_const c).symm := by
  unfold evalTerm
  rw [Term.recOnTerm_const (motive := fun t ↦ M.toFrame.Elem t.sort)]

@[simp]
theorem evalTerm_app (M : Model.{u, v} S) (w : M.World) (v : Valuation M.toFrame S)
    (f : S.Func) (args : Fin (S.funcArgSorts f).length → Term S)
    (hargs : ∀ i : Fin (S.funcArgSorts f).length, (args i).sort ≤ (S.funcArgSorts f)[i]) :
    M.evalTerm w v (Term.app f args hargs) =
      (M.interpFunc f w (fun i ↦ (M.evalTerm w v (args i)).ofLE (hargs i))).castSort
        (Term.sort_app f args hargs).symm := by
  unfold evalTerm
  rw [Term.recOnTerm_app (motive := fun t ↦ M.toFrame.Elem t.sort)]

/-- Underlying domain congruence of `Model.evalTerm` across equal terms. -/
theorem evalTerm_val_congr (M : Model.{u, v} S) (w : M.World) (v : Valuation M.toFrame S)
    {t₁ t₂ : Term S} (h : t₁ = t₂) :
    (M.evalTerm w v t₁).1 = (M.evalTerm w v t₂).1 := by
  cases h
  exact congrArg Subtype.val (rfl : M.evalTerm w v t₁ = M.evalTerm w v t₁)

/-- Updating `v` at a variable `x` not occurring in `t` leaves the extension of `t` unchanged. -/
theorem evalTerm_update_of_not_mem_vars (M : Model.{u, v} S) (w : M.World)
    (v : Valuation M.toFrame S) {t : Term S} {x : S.Var}
    (d : M.toFrame.Elem (S.varSort x)) (hx : x ∉ t.vars) :
    M.evalTerm w (v.update x d) t = M.evalTerm w v t := by
  induction t using Term.induction_on with
  | var y =>
    have hyx : y ≠ x := fun h ↦ hx (by simp [h])
    simp [hyx]
  | const _ => simp
  | app _ _ _ ih =>
    simp only [Term.mem_vars_app, not_exists] at hx
    simp only [M.evalTerm_app]
    congr 1; congr 1; funext i
    rw [ih i (hx i)]

/-- Term substitution lemma $\llbracket t(y/x) \rrbracket^{I, v}_w =
\llbracket t \rrbracket^{I, v[x \mapsto v(y)]}_w$ in standard models. -/
theorem evalTerm_substVar (M : Model.{u, v} S) (w : M.World) (v : Valuation M.toFrame S)
    (t : Term S) (x y : S.Var) (hxy : S.varSort x = S.varSort y) :
    (M.evalTerm w v (t.substVar x y hxy)).1 = (M.evalTerm w (v.substVar x y hxy) t).1 := by
  induction t using Term.induction_on with
  | var z =>
    by_cases hzx : z = x
    · subst hzx
      rw [M.evalTerm_val_congr w v (Term.substVar_var_same z y hxy)]
      simp
    · rw [M.evalTerm_val_congr w v (Term.substVar_var_of_ne hzx hxy)]
      simp [hzx]
  | const c =>
    rw [M.evalTerm_val_congr w v (Term.substVar_const c x y hxy)]
    simp
  | app f args hargs ih =>
    rw [M.evalTerm_val_congr w v (Term.substVar_app f args hargs x y hxy)]
    simp only [evalTerm_app, Frame.Elem.val_castSort]
    congr 2
    exact Frame.Tuple.ext fun i ↦ Frame.Elem.ext (by simp [ih i])

/-- Satisfaction relation $M, w \models_v \varphi$ in TML-semantics for a model `M`, world `w`,
valuation `v`, and formula `φ`. -/
def Satisfies (M : Model.{u, v} S) (w : M.World) (v : Valuation M.toFrame S)
    (φ : Formula S) : Prop :=
  Formula.recOnFormula
    (motive := fun _ ↦ M.World → Valuation M.toFrame S → Prop)
    (fun P args _ w v ↦ List.ofFn (fun i ↦ (M.evalTerm w v (args i)).1) ∈ M.relSet P w)
    (fun _ ih w v ↦ ¬ ih w v)
    (fun _ _ ih₁ ih₂ w v ↦ ih₁ w v ∧ ih₂ w v)
    (fun s hs _ ih w v ↦
      ∀ w' : M.World, (w, w') ∈ M.rel (M.toFrame.toAgent ((M.evalTerm w v s).castSort hs)) →
        ih w' v)
    (fun x _ ih w v ↦ ∀ d : M.toFrame.Elem (S.varSort x), ih w (v.update x d))
    φ w v

@[simp]
theorem satisfies_rel (M : Model.{u, v} S) (w : M.World) (v : Valuation M.toFrame S)
    (P : S.Rel) (args : Fin (S.relArgSorts P).length → Term S)
    (hargs : ∀ i : Fin (S.relArgSorts P).length, (args i).sort ≤ (S.relArgSorts P)[i]) :
    M.Satisfies w v (Formula.rel P args hargs) ↔
      List.ofFn (fun i ↦ (M.evalTerm w v (args i)).1) ∈ M.relSet P w := by
  unfold Satisfies
  rw [Formula.recOnFormula_rel (motive := fun _ ↦ M.World → Valuation M.toFrame S → Prop)]

/-- For a non-equality relation symbol $P \neq {=}$, satisfaction of $P(t_1, \dots, t_n)$ holds if
and only if the coerced tuple of term extensions belongs to `M.interpRel ⟨P, hP⟩ w`. -/
theorem satisfies_rel_of_ne (M : Model.{u, v} S) (w : M.World) (v : Valuation M.toFrame S)
    {P : S.Rel} (hP : P ≠ S.eqRel) (args : Fin (S.relArgSorts P).length → Term S)
    (hargs : ∀ i : Fin (S.relArgSorts P).length, (args i).sort ≤ (S.relArgSorts P)[i]) :
    M.Satisfies w v (Formula.rel P args hargs) ↔
      ((fun i ↦ (M.evalTerm w v (args i)).ofLE (hargs i)) :
        M.toFrame.Tuple (S.relArgSorts P)) ∈ M.interpRel ⟨P, hP⟩ w := by
  rw [satisfies_rel]
  exact M.mem_relSet_of_ne hP w (fun i ↦ (M.evalTerm w v (args i)).ofLE (hargs i))

@[simp]
theorem satisfies_neg (M : Model.{u, v} S) (w : M.World) (v : Valuation M.toFrame S)
    (φ : Formula S) :
    M.Satisfies w v φ.neg ↔ ¬ M.Satisfies w v φ := by
  unfold Satisfies
  rw [Formula.recOnFormula_neg (motive := fun _ ↦ M.World → Valuation M.toFrame S → Prop)]

@[simp]
theorem satisfies_conj (M : Model.{u, v} S) (w : M.World) (v : Valuation M.toFrame S)
    (φ ψ : Formula S) :
    M.Satisfies w v (φ.conj ψ) ↔ M.Satisfies w v φ ∧ M.Satisfies w v ψ := by
  unfold Satisfies
  rw [Formula.recOnFormula_conj (motive := fun _ ↦ M.World → Valuation M.toFrame S → Prop)]

@[simp]
theorem satisfies_knows (M : Model.{u, v} S) (w : M.World) (v : Valuation M.toFrame S)
    (s : Term S) (hs : s.sort = .agt) (φ : Formula S) :
    M.Satisfies w v (Formula.knows s hs φ) ↔
      ∀ w' : M.World, (w, w') ∈ M.rel (M.toFrame.toAgent ((M.evalTerm w v s).castSort hs)) →
        M.Satisfies w' v φ := by
  unfold Satisfies
  rw [Formula.recOnFormula_knows (motive := fun _ ↦ M.World → Valuation M.toFrame S → Prop)]

@[simp]
theorem satisfies_all (M : Model.{u, v} S) (w : M.World) (v : Valuation M.toFrame S)
    (x : S.Var) (φ : Formula S) :
    M.Satisfies w v (Formula.all x φ) ↔
      ∀ d : M.toFrame.Elem (S.varSort x), M.Satisfies w (v.update x d) φ := by
  unfold Satisfies
  rw [Formula.recOnFormula_all (motive := fun _ ↦ M.World → Valuation M.toFrame S → Prop)]

@[simp]
theorem satisfies_eqTerm (M : Model.{u, v} S) (w : M.World) (v : Valuation M.toFrame S)
    (t s : Term S) :
    M.Satisfies w v (Formula.eqTerm t s) ↔ (M.evalTerm w v t).1 = (M.evalTerm w v s).1 := by
  have hlen : (S.relArgSorts S.eqRel).length = 2 := by simp
  rw [Formula.eqTerm_def, M.satisfies_rel, M.relSet_eqRel, list_ofFn_len_two hlen]
  simpa using Frame.pair_mem_diagRelSet

@[simp]
theorem satisfies_neTerm (M : Model.{u, v} S) (w : M.World) (v : Valuation M.toFrame S)
    (t s : Term S) :
    M.Satisfies w v (Formula.neTerm t s) ↔ (M.evalTerm w v t).1 ≠ (M.evalTerm w v s).1 := by
  rw [Formula.neTerm_def, M.satisfies_neg, M.satisfies_eqTerm]

@[simp]
theorem satisfies_imp (M : Model.{u, v} S) (w : M.World) (v : Valuation M.toFrame S)
    (φ ψ : Formula S) :
    M.Satisfies w v (φ.imp ψ) ↔ (M.Satisfies w v φ → M.Satisfies w v ψ) := by
  rw [Formula.imp_def, satisfies_neg, satisfies_conj, satisfies_neg]
  exact ⟨fun h hφ ↦ Classical.byContradiction fun hψ ↦ h ⟨hφ, hψ⟩,
    fun h ⟨hφ, hψ⟩ ↦ hψ (h hφ)⟩

@[simp]
theorem satisfies_ex (M : Model.{u, v} S) (w : M.World) (v : Valuation M.toFrame S)
    (x : S.Var) (φ : Formula S) :
    M.Satisfies w v (Formula.ex x φ) ↔
      ∃ d : M.toFrame.Elem (S.varSort x), M.Satisfies w (v.update x d) φ := by
  rw [Formula.ex_def, M.satisfies_neg, M.satisfies_all]
  simp only [satisfies_neg, Classical.not_forall, Classical.not_not]

@[simp]
theorem satisfies_unaryRel (M : Model.{u, v} S) (w : M.World) (v : Valuation M.toFrame S)
    (P : S.Rel) (t : Term S) {τ : SortType} (hP : S.relArgSorts P = [τ]) (ht : t.sort ≤ τ) :
    M.Satisfies w v (Formula.unaryRel P t hP ht) ↔ [(M.evalTerm w v t).1] ∈ M.relSet P w := by
  have hlen : (S.relArgSorts P).length = 1 := by simp [hP]
  rw [Formula.unaryRel_def, M.satisfies_rel, list_ofFn_len_one hlen]

/-- Characterization of `satisfies_unaryRel` directly in terms of `M.interpRel`. -/
theorem satisfies_unaryRel_iff_mem_interpRel (M : Model.{u, v} S) (w : M.World)
    (v : Valuation M.toFrame S) (P : S.Rel) (t : Term S) {τ : SortType}
    (hP : S.relArgSorts P = [τ]) (ht : t.sort ≤ τ) :
    M.Satisfies w v (Formula.unaryRel P t hP ht) ↔
      ((fun i ↦ (M.evalTerm w v t).ofLE (by
        have hi : (i : ℕ) = 0 := by
          have hi' := i.2
          simp only [hP, List.length_cons, List.length_nil] at hi'
          omega
        simpa [hP, hi] using ht)) : M.toFrame.Tuple (S.relArgSorts P)) ∈
        M.interpRel ⟨P, Signature.ne_eqRel_of_relArgSorts_eq_singleton hP⟩ w := by
  rw [Formula.unaryRel_def]
  exact M.satisfies_rel_of_ne w v (Signature.ne_eqRel_of_relArgSorts_eq_singleton hP) _ _

/-- Equivalence between update-based universal satisfaction $\forall d \in D_{\mathtt{t}(x)}, \,
M, w \models_{v[x \mapsto d]} \varphi$ and quantification over all $x$-variants $v'$ of $v$. -/
theorem satisfies_all_iff_xVariant (M : Model.{u, v} S) (w : M.World) (v : Valuation M.toFrame S)
    (x : S.Var) (φ : Formula S) :
    M.Satisfies w v (Formula.all x φ) ↔
      ∀ v' : Valuation M.toFrame S, (∀ z, z ≠ x → v' z = v z) → M.Satisfies w v' φ := by
  rw [satisfies_all]
  refine ⟨fun hall v' hv' ↦ ?_, fun h d ↦ h (v.update x d) (fun z hz ↦ v.update_of_ne d hz)⟩
  have hv'_eq : v' = v.update x (v' x) := by
    ext z
    by_cases hzx : z = x
    · subst hzx; simp
    · simp [hzx, hv' z hzx]
  exact hv'_eq ▸ hall (v' x)

/-- Updating `v` at a variable `x` not free in `φ` does not affect satisfaction of `φ`. -/
theorem satisfies_update_of_not_mem_freeVars (M : Model.{u, v} S) (w : M.World)
    (v : Valuation M.toFrame S) {φ : Formula S} {x : S.Var}
    (d : M.toFrame.Elem (S.varSort x)) (hx : x ∉ φ.freeVars) :
    M.Satisfies w (v.update x d) φ ↔ M.Satisfies w v φ := by
  induction φ using Formula.induction_on generalizing w v with
  | rel P args hargs =>
    simp only [Formula.mem_freeVars_rel, not_exists] at hx
    simp only [satisfies_rel]
    have hfn : (fun i ↦ (M.evalTerm w (v.update x d) (args i)).1) =
        (fun i ↦ (M.evalTerm w v (args i)).1) :=
      funext fun i ↦ congrArg Subtype.val (M.evalTerm_update_of_not_mem_vars w v d (hx i))
    rw [hfn]
  | neg ψ ih =>
    simp only [Formula.freeVars_neg] at hx
    simp only [satisfies_neg, ih w v hx]
  | conj ψ χ ih₁ ih₂ =>
    simp only [Formula.mem_freeVars_conj, not_or] at hx
    simp only [satisfies_conj, ih₁ w v hx.1, ih₂ w v hx.2]
  | knows s hs ψ ih =>
    simp only [Formula.mem_freeVars_knows, not_or] at hx
    simp only [satisfies_knows, M.evalTerm_update_of_not_mem_vars w v d hx.1]
    exact forall_congr' fun w' ↦ imp_congr_right fun _ ↦ ih w' v hx.2
  | all z ψ ih =>
    simp only [satisfies_all]
    by_cases hzx : z = x
    · subst hzx; simp
    · have hxz : x ≠ z := fun h ↦ hzx h.symm
      have hx' : x ∉ ψ.freeVars :=
        fun hmem ↦ hx (Formula.mem_freeVars_all.mpr ⟨hxz, hmem⟩)
      refine forall_congr' fun dz ↦ ?_
      rw [v.update_comm hxz d dz]
      exact ih w (v.update z dz) hx'

/-- Formula substitution lemma $M, w \models_v \varphi(y/x) \iff M, w \models_{v[x \mapsto v(y)]}
\varphi$ in standard models whenever $y$ is not a bound variable of $\varphi$. -/
theorem satisfies_substVar (M : Model.{u, v} S) (w : M.World) (v : Valuation M.toFrame S)
    {φ : Formula S} {x y : S.Var} (hxy : S.varSort x = S.varSort y)
    (hby : y ∉ φ.boundVars) :
    M.Satisfies w v (φ.substVar x y hxy) ↔ M.Satisfies w (v.substVar x y hxy) φ := by
  induction φ using Formula.induction_on generalizing w v with
  | rel P args hargs =>
    simp only [Formula.substVar_rel, satisfies_rel]
    have hfn : (fun i ↦ (M.evalTerm w v ((args i).substVar x y hxy)).1) =
        (fun i ↦ (M.evalTerm w (v.substVar x y hxy) (args i)).1) :=
      funext fun i ↦ M.evalTerm_substVar w v (args i) x y hxy
    rw [hfn]
  | neg ψ ih =>
    simp only [Formula.boundVars_neg] at hby
    simp only [Formula.substVar_neg, satisfies_neg, ih w v hby]
  | conj ψ χ ih₁ ih₂ =>
    simp only [Formula.mem_boundVars_conj, not_or] at hby
    simp only [Formula.substVar_conj, satisfies_conj, ih₁ w v hby.1, ih₂ w v hby.2]
  | knows s hs ψ ih =>
    simp only [Formula.boundVars_knows] at hby
    simp only [Formula.substVar_knows, satisfies_knows]
    have hagt : M.toFrame.toAgent
        ((M.evalTerm w v (s.substVar x y hxy)).castSort ((Term.sort_substVar s x y hxy).trans hs)) =
        M.toFrame.toAgent ((M.evalTerm w (v.substVar x y hxy) s).castSort hs) :=
      Frame.toAgent_eq_of_val_eq (by simp [M.evalTerm_substVar w v s x y hxy])
    rw [hagt]
    exact forall_congr' fun w' ↦ imp_congr_right fun _ ↦ ih w' v hby
  | all z ψ ih =>
    simp only [Formula.mem_boundVars_all, not_or] at hby
    by_cases hzx : z = x
    · subst hzx
      simp [Valuation.substVar_def]
    · simp only [Formula.substVar_all_of_ne hzx, satisfies_all]
      refine forall_congr' fun dz ↦ ?_
      rw [ih w (v.update z dz) hby.2, v.update_substVar_comm hxy hzx (Ne.symm hby.1) dz]

private noncomputable def propAssign (M : Model.{u, v} S) (w : M.World)
    (v : Valuation M.toFrame S) (θ : Formula S) : Bool := by
  classical
  exact decide (M.Satisfies w v θ)

private theorem evalProp_propAssign (M : Model.{u, v} S) (w : M.World)
    (v : Valuation M.toFrame S) (φ : Formula S) :
    φ.evalProp (propAssign M w v) = true ↔ M.Satisfies w v φ := by
  induction φ using Formula.induction_on with
  | rel _ _ _ => classical simp [propAssign]
  | neg ψ ih =>
    rw [Formula.evalProp_neg, satisfies_neg, ← ih]
    cases ψ.evalProp (propAssign M w v) <;> simp
  | conj _ _ ih₁ ih₂ =>
    rw [Formula.evalProp_conj, Bool.and_eq_true, satisfies_conj, ih₁, ih₂]
  | knows _ _ _ _ => classical simp [propAssign]
  | all _ _ _ => classical simp [propAssign]

/-- Every propositional tautology holds at every world and valuation of every standard model. -/
theorem satisfies_of_isPropTautology (M : Model.{u, v} S) (w : M.World)
    (v : Valuation M.toFrame S) {φ : Formula S} (h : φ.IsPropTautology) :
    M.Satisfies w v φ :=
  (evalProp_propAssign M w v φ).mp ((Formula.isPropTautology_def φ).mp h (propAssign M w v))

end Semantics

end Model

namespace Formula

/-- Validity of a formula $\varphi$ over the class of all frames in TML-semantics (at domain/world
universe `v`): for every model $M$, world $w$, and valuation $v$, $M, w \models_v \varphi$. -/
def IsValid {S : Signature.{u}} (φ : Formula S) : Prop :=
  ∀ (M : Model.{u, v} S) (w : M.World) (v : Valuation M.toFrame S), M.Satisfies w v φ

/-- Explicit unfolding of `Formula.IsValid`. -/
theorem isValid_def {S : Signature.{u}} (φ : Formula S) :
    Formula.IsValid.{u, v} φ ↔
      ∀ (M : Model.{u, v} S) (w : M.World) (v : Valuation M.toFrame S), M.Satisfies w v φ := by rfl

/-- For any variable $x$, constant $c$, and unary relation symbol $P$ of argument sort
$\langle \mathtt{agt\_or\_obj} \rangle$, the formula $x = c \to (P(x) \to P(c))$ is valid in
TML-semantics. -/
theorem isValid_eqImpRelImpRel {S : Signature.{u}} (x : S.Var) (c : S.Const) (P : S.Rel)
    (hP : S.relArgSorts P = [.agtOrObj]) :
    Formula.IsValid.{u, v} (Formula.eqImpRelImpRel x c P hP) := by
  intro M w v
  simp only [Formula.eqImpRelImpRel_def, Model.satisfies_imp, Model.satisfies_eqTerm,
    Model.satisfies_unaryRel]
  intro heq hPx
  rwa [← heq]

end Formula

/-! ### Hilbert system $\mathsf{H}\mathbf{K}$, soundness, and cross-sort $\exists\mathsf{Id}$ -/

/-- Inductively defined provability $\vdash_{\mathsf{H}\mathbf{K}} \varphi$ in the Hilbert-style
system $\mathsf{H}\mathbf{K}$ for minimal normal two-sorted term-modal logic $\mathbf{K}$ with
equality and non-rigid terms. -/
inductive Provable {S : Signature.{u}} : Formula S → Prop where
  /-- Axiom schema of all propositional tautologies. -/
  | taut {φ : Formula S} (h : φ.IsPropTautology) : Provable φ
  /-- Universal elimination $\mathsf{UE}$: $\forall x \, \varphi \to \varphi(y/x)$ for matching
  variable sorts with $y$ not bound in $\varphi$. -/
  | ue (x y : S.Var) (φ : Formula S) (hsort : S.varSort x = S.varSort y)
      (hbound : y ∉ φ.boundVars) :
      Provable ((Formula.all x φ).imp (φ.substVar x y hsort))
  /-- Reflexivity of equality $\mathsf{Id}$: $t = t$. -/
  | idAx (t : Term S) : Provable (Formula.eqTerm t t)
  /-- Variable-restricted predicate substitution $\mathsf{PS}$:
  $x = y \to (\varphi(x/z) \to \varphi(y/z))$ for matching variable sorts with $x, y$ not bound in
  $\varphi$. -/
  | ps (x y z : S.Var) (φ : Formula S) (hzx : S.varSort z = S.varSort x)
      (hzy : S.varSort z = S.varSort y) (hbx : x ∉ φ.boundVars) (hby : y ∉ φ.boundVars) :
      Provable ((Formula.eqTerm (Term.var x) (Term.var y)).imp
        ((φ.substVar z x hzx).imp (φ.substVar z y hzy)))
  /-- Existential identity $\exists\mathsf{Id}$: $c = c \to \exists x (x = c)$ for a variable $x$
  of the same base sort as $c$. -/
  | eid (x : S.Var) (c : S.Const) (hsort : S.varSort x = S.constSort c) :
      Provable ((Formula.eqTerm (Term.const c) (Term.const c)).imp
        (Formula.ex x (Formula.eqTerm (Term.var x) (Term.const c))))
  /-- Domain disjointness $\mathsf{DD}$: $x \neq y$ when $\mathtt{t}(x) \neq \mathtt{t}(y)$. -/
  | dd (x y : S.Var) (hsort : S.varSort x ≠ S.varSort y) :
      Provable (Formula.neTerm (Term.var x) (Term.var y))
  /-- Epistemic distribution $\mathsf{K}$: $K_t(\varphi \to \psi) \to (K_t \varphi \to K_t \psi)$
  for an agent-sorted term $t$. -/
  | axK (t : Term S) (ht : t.sort = .agt) (φ ψ : Formula S) :
      Provable ((Formula.knows t ht (φ.imp ψ)).imp
        ((Formula.knows t ht φ).imp (Formula.knows t ht ψ)))
  /-- Barcan formula $\mathsf{BF}$: $\forall x \, K_t \varphi \to K_t \forall x \, \varphi$ when
  $x$ does not occur in the agent-sorted term $t$. -/
  | barcan (x : S.Var) (t : Term S) (ht : t.sort = .agt) (φ : Formula S) (hx : x ∉ t.vars) :
      Provable ((Formula.all x (Formula.knows t ht φ)).imp
        (Formula.knows t ht (Formula.all x φ)))
  /-- Knowledge of non-identity $\mathsf{KNI}$: $x \neq y \to K_t (x \neq y)$ for an agent-sorted
  term $t$. -/
  | kni (x y : S.Var) (t : Term S) (ht : t.sort = .agt) :
      Provable ((Formula.neTerm (Term.var x) (Term.var y)).imp
        (Formula.knows t ht (Formula.neTerm (Term.var x) (Term.var y))))
  /-- Modus ponens $\mathsf{MP}$: from $\varphi$ and $\varphi \to \psi$, infer $\psi$. -/
  | mp {φ ψ : Formula S} (hφ : Provable φ) (himp : Provable (φ.imp ψ)) : Provable ψ
  /-- Epistemic necessitation $\mathsf{KG}$: from $\varphi$, infer $K_t \varphi$ for an
  agent-sorted term $t$. -/
  | kg {φ : Formula S} (t : Term S) (ht : t.sort = .agt) (hφ : Provable φ) :
      Provable (Formula.knows t ht φ)
  /-- Universal generalization $\mathsf{UG}$: from $\varphi \to \psi$, infer
  $\varphi \to \forall x \, \psi$ when $x$ is not free in $\varphi$. -/
  | ug {φ ψ : Formula S} (x : S.Var) (hx : x ∉ φ.freeVars) (h : Provable (φ.imp ψ)) :
      Provable (φ.imp (Formula.all x ψ))

/-- Soundness of $\mathsf{H}\mathbf{K}$ with respect to standard TML-semantics: every provable
formula is valid over the class of all frames. -/
theorem Provable.isValid {S : Signature.{u}} {φ : Formula S} (h : Provable φ) :
    Formula.IsValid.{u, v} φ := by
  induction h with
  | taut h =>
    intro M w v
    exact M.satisfies_of_isPropTautology w v h
  | ue x y φ hsort hbound =>
    intro M w v
    rw [Model.satisfies_imp, Model.satisfies_all, M.satisfies_substVar w v hsort hbound]
    intro hall
    exact hall ((v y).castSort hsort.symm)
  | idAx t =>
    intro M w v
    simp
  | ps x y z φ hzx hzy hbx hby =>
    intro M w v
    simp only [Model.satisfies_imp, Model.satisfies_eqTerm, Model.evalTerm_var,
      Frame.Elem.val_castSort]
    intro hxy hφx
    rw [M.satisfies_substVar w v hzy hby, ← v.substVar_eq_of_val_eq hzx hzy hxy]
    exact (M.satisfies_substVar w v hzx hbx).mp hφx
  | eid x c hsort =>
    intro M w v
    simp only [Model.satisfies_imp, Model.satisfies_eqTerm, Model.satisfies_ex,
      Model.evalTerm_var, Model.evalTerm_const, Frame.Elem.val_castSort]
    exact imp_intro ⟨(M.interpConst c w).castSort hsort.symm, by simp⟩
  | dd x y hsort =>
    intro M w v
    simp only [Model.satisfies_neTerm, Model.evalTerm_var, Frame.Elem.val_castSort]
    exact Frame.Elem.val_ne_of_isBase_of_ne (S.varSort_isBase x) (S.varSort_isBase y) hsort
      (v x) (v y)
  | axK t ht φ ψ =>
    intro M w v
    simp only [Model.satisfies_imp, Model.satisfies_knows]
    intro h1 h2 w' hw'
    exact h1 w' hw' (h2 w' hw')
  | barcan x t ht φ hx =>
    intro M w v
    simp only [Model.satisfies_imp, Model.satisfies_all, Model.satisfies_knows]
    intro hall w' hw' d
    have hteq : M.toFrame.toAgent ((M.evalTerm w (v.update x d) t).castSort ht) =
        M.toFrame.toAgent ((M.evalTerm w v t).castSort ht) := by
      rw [M.evalTerm_update_of_not_mem_vars w v d hx]
    exact hall d w' (hteq.symm ▸ hw')
  | kni x y t ht =>
    intro M w v
    simp only [Model.satisfies_imp, Model.satisfies_knows, Model.satisfies_neTerm,
      Model.evalTerm_var, Frame.Elem.val_castSort]
    exact fun hne _ _ ↦ hne
  | mp _ _ ihφ ihimp =>
    intro M w v
    exact (Model.satisfies_imp M w v _ _).mp (ihimp M w v) (ihφ M w v)
  | kg t ht _ ihφ =>
    intro M w v
    rw [Model.satisfies_knows]
    exact fun w' _ ↦ ihφ M w' v
  | ug x hx _ ih =>
    intro M w v
    simp only [Model.satisfies_imp, Model.satisfies_all]
    intro hφ d
    have hφ' := (M.satisfies_update_of_not_mem_freeVars w v d hx).mpr hφ
    exact (Model.satisfies_imp M w (v.update x d) _ _).mp (ih M w (v.update x d)) hφ'

/-- In every standard model $M$, at every world $w$ and valuation $v$, the cross-sort existential
identity formula $c = c \to \exists x (x = c)$ is false whenever $\mathtt{t}(x) \neq \mathtt{t}(c)$,
because $I(c, w) \in D_{\mathtt{t}(c)}$ is disjoint from $D_{\mathtt{t}(x)}$. -/
theorem Model.not_satisfies_eid_of_varSort_ne {S : Signature.{u}} (M : Model.{u, v} S)
    (w : M.World) (v : Valuation M.toFrame S) {x : S.Var} {c : S.Const}
    (hne : S.varSort x ≠ S.constSort c) :
    ¬ M.Satisfies w v ((Formula.eqTerm (Term.const c) (Term.const c)).imp
      (Formula.ex x (Formula.eqTerm (Term.var x) (Term.const c)))) := by
  simp only [Model.satisfies_imp, Model.satisfies_eqTerm, Model.satisfies_ex,
    Model.evalTerm_var, Model.evalTerm_const, Frame.Elem.val_castSort, Valuation.update_same,
    forall_true_left, not_exists]
  intro d hd
  exact Frame.Elem.val_ne_of_isBase_of_ne (S.varSort_isBase x) (S.constSort_isBase c) hne
    d (M.interpConst c w) hd

/-- Whenever $\mathtt{t}(x) \neq \mathtt{t}(c)$, the unrestricted $\exists\mathsf{Id}$ instance
$c = c \to \exists x (x = c)$ is not valid in TML-semantics. -/
theorem not_isValid_eid_of_varSort_ne {S : Signature.{u}} {x : S.Var} {c : S.Const}
    (hne : S.varSort x ≠ S.constSort c) :
    ¬ Formula.IsValid.{u, v} ((Formula.eqTerm (Term.const c) (Term.const c)).imp
      (Formula.ex x (Formula.eqTerm (Term.var x) (Term.const c)))) := by
  intro hval
  let M := canonicalModel.{u, v} S
  obtain ⟨w⟩ := M.nonempty_world
  obtain ⟨v⟩ := (inferInstance : Nonempty (Valuation M.toFrame S))
  exact M.not_satisfies_eid_of_varSort_ne w v hne (hval M w v)

/-- Concrete inhabited refutation witness on `canonicalSignature`: there exist a variable $x$ and a
constant $c$ of mismatching base sorts for which $c = c \to \exists x (x = c)$ is well-typed and
invalid in TML-semantics. -/
theorem exists_canonical_eid_counterexample :
    ∃ (x : canonicalSignature.{u}.Var) (c : canonicalSignature.{u}.Const),
      canonicalSignature.{u}.varSort x ≠ canonicalSignature.{u}.constSort c ∧
      ¬ Formula.IsValid.{u, v} ((Formula.eqTerm (Term.const c) (Term.const c)).imp
        (Formula.ex x (Formula.eqTerm (Term.var x) (Term.const c)))) := by
  obtain ⟨_, c, _, _, _, _⟩ := exists_canonical_witness.{u}
  obtain ⟨x, hne⟩ := canonicalSignature.{u}.exists_var_varSort_ne_constSort c
  exact ⟨x, c, hne, not_isValid_eid_of_varSort_ne hne⟩

end Papers.arxiv_2501_00486

end
