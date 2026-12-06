module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Luke Bayzid, Alexandre Madeira, and Manuel A. Martins, "A Function-Set Framework: General
Properties and Applications to Modal Logic", arXiv:2509.25880 (v1; EPTCS 430, 2025, pp. 1-7;
DOI: 10.4204/EPTCS.430.1), https://arxiv.org/abs/2509.25880v1. Original paper copyright (c) 2025
L. Bayzid, A. Madeira, & M. A. Martins, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Logic.Modal.Defs
public import Mathlib.SetTheory.Cardinal.Basic

/-!
# Modal Contexts and Kripke Model Representation

This module formalizes Section 3 (`Modal Context`) of Bayzid, Madeira, and Martins,
*"A Function-Set Framework: General Properties and Applications to Modal Logic"*
(arXiv:2509.25880):
- Abstract modal operators (`Papers.arxiv_2509_25880.IsModalOperator`), their acyclic-iteration
  characterization, the cardinality lower bound $|S| \ge \aleph_0$ for nonempty state sets
  (`Papers.arxiv_2509_25880.IsModalOperator.infinite`,
  `Papers.arxiv_2509_25880.IsModalOperator.aleph0_le_mk`), and verification that syntactic
  necessity $\Box$ and possibility $\Diamond$ on `ModalFormula K` are modal operators
  (`Papers.arxiv_2509_25880.isModalOperator_box`,
  `Papers.arxiv_2509_25880.isModalOperator_dia`).
- Modal contexts (`Papers.arxiv_2509_25880.IsModalContext`) over power contexts
  $M \subseteq \mathrm{P}(S)^{E \times T}$ equipped with a binary relation $R$ and modal operators
  $\Box, \Diamond$.
- Representation of arbitrary relational Kripke models $(W, R, V)$ (and directed-graph Kripke
  models via `Digraph.Satisfies`) as modal contexts over
  $\mathrm{P}(\mathrm{ModalFormula}\,K)^{\mathrm{Fin}\,1 \times \mathrm{Fin}\,1}$, together with
  the modal-equivalence quotient bijection
  (`Papers.arxiv_2509_25880.kripkeQuotientEquivModalContext`) and a concrete three-world
  non-vacuity witness (`Papers.arxiv_2509_25880.exists_threeWorld_kripkeModalContext`).

## Main declarations

- `Papers.arxiv_2509_25880.IsModalOperator`, `Papers.arxiv_2509_25880.isModalOperator_iff`,
  `Papers.arxiv_2509_25880.isModalOperator_iff_iterate_succ_ne`,
  `Papers.arxiv_2509_25880.IsModalOperator.iterate_injective`,
  `Papers.arxiv_2509_25880.IsModalOperator.infinite`,
  `Papers.arxiv_2509_25880.IsModalOperator.aleph0_le_mk`: abstract modal operators and their
  cardinality lower bound.
- `Papers.arxiv_2509_25880.isModalOperator_box`,
  `Papers.arxiv_2509_25880.isModalOperator_dia`: canonical modal operators `ModalFormula.box`
  and `ModalFormula.dia`.
- `Papers.arxiv_2509_25880.IsModalContext`, `Papers.arxiv_2509_25880.isModalContext_iff`,
  `Papers.arxiv_2509_25880.IsModalContext.mem_iff`,
  `Papers.arxiv_2509_25880.IsModalContext.box_mem_iff`,
  `Papers.arxiv_2509_25880.IsModalContext.dia_mem_iff`: modal context predicate and unfolding
  API.
- `Papers.arxiv_2509_25880.WorldRelates`, `Papers.arxiv_2509_25880.modalEquivSetoid`,
  `Papers.arxiv_2509_25880.kripkeInstance`, `Papers.arxiv_2509_25880.kripkeModalContext`,
  `Papers.arxiv_2509_25880.kripkeQuotientEquivModalContext`,
  `Papers.arxiv_2509_25880.kripkeRestrictedRel`,
  `Papers.arxiv_2509_25880.not_isModalContext_kripkeRestrictedRel`,
  `Papers.arxiv_2509_25880.kripkeModalContextRel`: Kripke-to-context construction,
  modal-equivalence quotient bijection, and accessibility relation on the full function space.
- `Papers.arxiv_2509_25880.kripkeModalContext_isModalContext`,
  `Papers.arxiv_2509_25880.exists_modalContext_of_kripkeModel`,
  `Papers.arxiv_2509_25880.exists_modalContext_of_kripkeModel_iff`,
  `Papers.arxiv_2509_25880.exists_modalContext_of_digraph`,
  `Papers.arxiv_2509_25880.exists_threeWorld_kripkeModalContext`: main Kripke representation
  theorems and concrete three-world witness.

## Source correspondence

- `main.tex` (Section 3, paragraph *Modal Operators*, lines 153–156):
  `Papers.arxiv_2509_25880.IsModalOperator`, `Papers.arxiv_2509_25880.isModalOperator_iff`,
  `Papers.arxiv_2509_25880.isModalOperator_iff_iterate_succ_ne`,
  `Papers.arxiv_2509_25880.IsModalOperator.iterate_injective`,
  `Papers.arxiv_2509_25880.IsModalOperator.infinite`,
  `Papers.arxiv_2509_25880.IsModalOperator.aleph0_le_mk`,
  `Papers.arxiv_2509_25880.isModalOperator_box`, `Papers.arxiv_2509_25880.isModalOperator_dia`.
- `main.tex` (Section 3, Definition 4, lines 159–164):
  `Papers.arxiv_2509_25880.IsModalContext`, `Papers.arxiv_2509_25880.isModalContext_iff`,
  `Papers.arxiv_2509_25880.IsModalContext.mem_iff`,
  `Papers.arxiv_2509_25880.IsModalContext.box_mem_iff`,
  `Papers.arxiv_2509_25880.IsModalContext.dia_mem_iff`.
- `main.tex` (Section 3, Theorem 3.1, lines 168–211):
  `Papers.arxiv_2509_25880.WorldRelates`, `Papers.arxiv_2509_25880.modalEquivSetoid`,
  `Papers.arxiv_2509_25880.kripkeInstance`, `Papers.arxiv_2509_25880.kripkeModalContext`,
  `Papers.arxiv_2509_25880.kripkeQuotientEquivModalContext`,
  `Papers.arxiv_2509_25880.kripkeModalContextRel`,
  `Papers.arxiv_2509_25880.kripkeModalContext_isModalContext`,
  `Papers.arxiv_2509_25880.exists_modalContext_of_kripkeModel`,
  `Papers.arxiv_2509_25880.exists_modalContext_of_kripkeModel_iff`,
  `Papers.arxiv_2509_25880.exists_modalContext_of_digraph`.

## Formalization notes

In the proof of Theorem 3.1 (`main.tex`, lines 168–211), the accessibility relation $R'$ is
specified only on pairs $(\omega, \omega') \in M' \times M'$ and the $\Box$/$\Diamond$ clauses are
verified only for $\omega \in M'$, whereas Definition 4 requires the biconditional
$\omega \in M' \iff (\cdots)$ over the entire ambient space
$\mathbb{W} = \mathrm{P}(\Phi)^{\mathbbm{1} \times \mathbbm{1}}$. Extending $R'$ by falsity outside
$M' \times M'$ (`Papers.arxiv_2509_25880.kripkeRestrictedRel`) fails Definition 4 at
$\omega_{\mathrm{bad}}(e, t) = \mathrm{range}(\Box) \notin M'$
(`Papers.arxiv_2509_25880.not_isModalContext_kripkeRestrictedRel`). Defining $R'$ on
$\omega \notin M'$ so that
$(\omega, \omega') \in R' \iff \Box \top \in \omega(0, 0) \land \omega' = (\cdot \mapsto
\emptyset)$ (`Papers.arxiv_2509_25880.kripkeModalContextRel`) agrees with the source
specification on $M' \times M'$ (`Papers.arxiv_2509_25880.mem_kripkeModalContextRel_of_mem`) and
refutes the $\Box$-clause at $\top$ for every $\omega \notin M'$, completing the proof of
Theorem 3.1 verbatim.
-/

public section

namespace Papers.arxiv_2509_25880

section ModalOperators

universe u

variable {S : Type u}

/-- A *modal operator* on a state type $S$ is an injective endomap $\mathrm{op} : S \to S$ with no
forward cycles from its image: $\mathrm{op}^{n+2}(s) \neq \mathrm{op}(s)$ for all $s \in S$ and
$n \in \mathbb{N}$. -/
def IsModalOperator (op : S → S) : Prop :=
  Function.Injective op ∧ ∀ (s : S) (n : ℕ), op^[n + 2] s ≠ op s

/-- Definitional expansion of `Papers.arxiv_2509_25880.IsModalOperator`. -/
lemma isModalOperator_def (op : S → S) :
    IsModalOperator op = (Function.Injective op ∧ ∀ (s : S) (n : ℕ), op^[n + 2] s ≠ op s) := by
  rfl

/-- Unfolding characterization of `Papers.arxiv_2509_25880.IsModalOperator`. -/
@[simp, grind =]
theorem isModalOperator_iff {op : S → S} :
    IsModalOperator op ↔ Function.Injective op ∧ ∀ (s : S) (n : ℕ), op^[n + 2] s ≠ op s :=
  Iff.rfl

/-- Equivalent acyclic-iteration characterization of a modal operator: injectivity together with
$\mathrm{op}^{n+1}(s) \neq s$ for all $s \in S$ and $n \in \mathbb{N}$. -/
theorem isModalOperator_iff_iterate_succ_ne {op : S → S} :
    IsModalOperator op ↔ Function.Injective op ∧ ∀ (s : S) (n : ℕ), op^[n + 1] s ≠ s := by
  refine ⟨fun ⟨hinj, hloop⟩ ↦ ⟨hinj, fun s n h ↦ hloop s n ?_⟩,
    fun ⟨hinj, hno⟩ ↦ ⟨hinj, fun s n ↦ ?_⟩⟩
  · rw [Function.iterate_succ_apply']
    exact congrArg op h
  · rw [Function.iterate_succ_apply]
    exact hno (op s) n

/-- Every orbit $n \mapsto \mathrm{op}^n(s)$ of a modal operator is injective. -/
theorem IsModalOperator.iterate_injective {op : S → S} (hop : IsModalOperator op) (s : S) :
    Function.Injective (fun n : ℕ ↦ op^[n] s) := by
  have hno := (isModalOperator_iff_iterate_succ_ne.mp hop).2
  have hlt : ∀ {a b : ℕ}, a < b → op^[a] s ≠ op^[b] s := by
    intro a b hab heq
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hab
    rw [Nat.add_assoc, Function.iterate_add_apply] at heq
    exact hno s k (hop.1.iterate a heq.symm)
  intro m n hmn
  rcases lt_trichotomy m n with h | rfl | h
  · exact absurd hmn (hlt h)
  · rfl
  · exact absurd hmn.symm (hlt h)

/-- A nonempty state type admitting a modal operator is infinite. -/
theorem IsModalOperator.infinite [Nonempty S] {op : S → S} (hop : IsModalOperator op) :
    Infinite S := by
  obtain ⟨s⟩ := ‹Nonempty S›
  exact Infinite.of_injective (fun n : ℕ ↦ op^[n] s) (hop.iterate_injective s)

/-- A nonempty state type admitting a modal operator has cardinality at least $\aleph_0$. -/
theorem IsModalOperator.aleph0_le_mk [Nonempty S] {op : S → S} (hop : IsModalOperator op) :
    Cardinal.aleph0 ≤ Cardinal.mk S :=
  Cardinal.infinite_iff.mp hop.infinite

private lemma modalDepth_box_eq {K : Type u} (φ : ModalFormula K) :
    φ.box.modalDepth = φ.modalDepth + 1 := rfl

private lemma modalDepth_dia_eq {K : Type u} (φ : ModalFormula K) :
    φ.dia.modalDepth = φ.modalDepth + 1 := rfl

private lemma modalDepth_iterate_box {K : Type u} (φ : ModalFormula K) (n : ℕ) :
    (ModalFormula.box^[n] φ).modalDepth = φ.modalDepth + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', modalDepth_box_eq, ih]
    omega

private lemma modalDepth_iterate_dia {K : Type u} (φ : ModalFormula K) (n : ℕ) :
    (ModalFormula.dia^[n] φ).modalDepth = φ.modalDepth + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', modalDepth_dia_eq, ih]
    omega

/-- Syntactic necessity `ModalFormula.box` is a modal operator on `ModalFormula K`. -/
theorem isModalOperator_box (K : Type u) :
    IsModalOperator (ModalFormula.box : ModalFormula K → ModalFormula K) := by
  refine ⟨fun _ _ h ↦ ModalFormula.box.inj h, fun φ n h ↦ ?_⟩
  have hd := congrArg ModalFormula.modalDepth h
  rw [modalDepth_iterate_box, modalDepth_box_eq] at hd
  omega

/-- Syntactic possibility `ModalFormula.dia` is a modal operator on `ModalFormula K`. -/
theorem isModalOperator_dia (K : Type u) :
    IsModalOperator (ModalFormula.dia : ModalFormula K → ModalFormula K) := by
  refine ⟨fun _ _ h ↦ ModalFormula.dia.inj h, fun φ n h ↦ ?_⟩
  have hd := congrArg ModalFormula.modalDepth h
  rw [modalDepth_iterate_dia, modalDepth_dia_eq] at hd
  omega

end ModalOperators

section ModalContextDef

universe u v w

variable {E : Type u} {T : Type v} {S : Type w}

/-- A power context $M \subseteq \mathrm{P}(S)^{E \times T}$ is a *modal context* with respect to
modal operators $\Box, \Diamond : S \to S$ and an accessibility relation $R$ on
$\mathrm{P}(S)^{E \times T}$ if membership $\omega \in M$ is equivalent to $\omega$ satisfying
both the universal $\Box$-clause and the existential $\Diamond$-clause at all $(e, t, s)$ over the
successor set $R.\mathrm{succ}\,\omega$. -/
def IsModalContext (box dia : S → S) (R : SetRel (E × T → Set S) (E × T → Set S))
    (M : Set (E × T → Set S)) : Prop :=
  IsModalOperator box ∧ IsModalOperator dia ∧
    ∀ ω : E × T → Set S, ω ∈ M ↔
      (∀ (e : E) (t : T) (s : S), box s ∈ ω (e, t) ↔ ∀ ω' ∈ R.succ ω, s ∈ ω' (e, t)) ∧
      (∀ (e : E) (t : T) (s : S), dia s ∈ ω (e, t) ↔ ∃ ω' ∈ R.succ ω, s ∈ ω' (e, t))

/-- Definitional expansion of `Papers.arxiv_2509_25880.IsModalContext`. -/
lemma isModalContext_def (box dia : S → S) (R : SetRel (E × T → Set S) (E × T → Set S))
    (M : Set (E × T → Set S)) :
    IsModalContext box dia R M =
      (IsModalOperator box ∧ IsModalOperator dia ∧
        ∀ ω : E × T → Set S, ω ∈ M ↔
          (∀ (e : E) (t : T) (s : S), box s ∈ ω (e, t) ↔ ∀ ω' ∈ R.succ ω, s ∈ ω' (e, t)) ∧
          (∀ (e : E) (t : T) (s : S), dia s ∈ ω (e, t) ↔ ∃ ω' ∈ R.succ ω, s ∈ ω' (e, t))) := by
  rfl

/-- Unfolding characterization of `Papers.arxiv_2509_25880.IsModalContext`. -/
@[simp, grind =]
theorem isModalContext_iff {box dia : S → S} {R : SetRel (E × T → Set S) (E × T → Set S)}
    {M : Set (E × T → Set S)} :
    IsModalContext box dia R M ↔
      IsModalOperator box ∧ IsModalOperator dia ∧
        ∀ ω : E × T → Set S, ω ∈ M ↔
          (∀ (e : E) (t : T) (s : S), box s ∈ ω (e, t) ↔ ∀ ω' ∈ R.succ ω, s ∈ ω' (e, t)) ∧
          (∀ (e : E) (t : T) (s : S), dia s ∈ ω (e, t) ↔ ∃ ω' ∈ R.succ ω, s ∈ ω' (e, t)) :=
  Iff.rfl

/-- Membership characterization of a modal context. -/
theorem IsModalContext.mem_iff {box dia : S → S} {R : SetRel (E × T → Set S) (E × T → Set S)}
    {M : Set (E × T → Set S)} (hM : IsModalContext box dia R M) (ω : E × T → Set S) :
    ω ∈ M ↔
      (∀ (e : E) (t : T) (s : S), box s ∈ ω (e, t) ↔ ∀ ω' ∈ R.succ ω, s ∈ ω' (e, t)) ∧
      (∀ (e : E) (t : T) (s : S), dia s ∈ ω (e, t) ↔ ∃ ω' ∈ R.succ ω, s ∈ ω' (e, t)) :=
  hM.2.2 ω

/-- Necessity clause for an instance belonging to a modal context. -/
theorem IsModalContext.box_mem_iff {box dia : S → S} {R : SetRel (E × T → Set S) (E × T → Set S)}
    {M : Set (E × T → Set S)} (hM : IsModalContext box dia R M) {ω : E × T → Set S}
    (hω : ω ∈ M) (e : E) (t : T) (s : S) :
    box s ∈ ω (e, t) ↔ ∀ ω' ∈ R.succ ω, s ∈ ω' (e, t) :=
  ((hM.mem_iff ω).mp hω).1 e t s

/-- Possibility clause for an instance belonging to a modal context. -/
theorem IsModalContext.dia_mem_iff {box dia : S → S} {R : SetRel (E × T → Set S) (E × T → Set S)}
    {M : Set (E × T → Set S)} (hM : IsModalContext box dia R M) {ω : E × T → Set S}
    (hω : ω ∈ M) (e : E) (t : T) (s : S) :
    dia s ∈ ω (e, t) ↔ ∃ ω' ∈ R.succ ω, s ∈ ω' (e, t) :=
  ((hM.mem_iff ω).mp hω).2 e t s

end ModalContextDef

section KripkeEmbedding

universe u w

variable {K : Type u} {W : Type w}

/-- A world $w \in W$ of a Kripke model $(W, R, V)$ *relates* to an instance
$w' : \mathrm{Fin}\,1 \times \mathrm{Fin}\,1 \to \mathrm{Set}\,(\mathrm{ModalFormula}\,K)$ when
$w \models \varphi \iff \varphi \in w'(0, 0)$ for every modal formula $\varphi$. -/
def WorldRelates (R : SetRel W W) (V : K → Set W) (w : W)
    (w' : Fin 1 × Fin 1 → Set (ModalFormula K)) : Prop :=
  ∀ φ : ModalFormula K, φ.Satisfies R V w ↔ φ ∈ w' (0, 0)

/-- Definitional expansion of `Papers.arxiv_2509_25880.WorldRelates`. -/
lemma worldRelates_def (R : SetRel W W) (V : K → Set W) (w : W)
    (w' : Fin 1 × Fin 1 → Set (ModalFormula K)) :
    WorldRelates R V w w' = (∀ φ : ModalFormula K, φ.Satisfies R V w ↔ φ ∈ w' (0, 0)) := by
  rfl

/-- Unfolding characterization of `Papers.arxiv_2509_25880.WorldRelates`. -/
@[simp, grind =]
theorem worldRelates_iff {R : SetRel W W} {V : K → Set W} {w : W}
    {w' : Fin 1 × Fin 1 → Set (ModalFormula K)} :
    WorldRelates R V w w' ↔ ∀ φ : ModalFormula K, φ.Satisfies R V w ↔ φ ∈ w' (0, 0) :=
  Iff.rfl

/-- The setoid on worlds $W$ induced by modal equivalence in a Kripke model $(W, R, V)$. -/
def modalEquivSetoid (R : SetRel W W) (V : K → Set W) : Setoid W where
  r w₁ w₂ := ModalFormula.ModalEquiv R V w₁ R V w₂
  iseqv :=
    ⟨ModalFormula.ModalEquiv.refl R V, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Definitional expansion of the relation of `Papers.arxiv_2509_25880.modalEquivSetoid`. -/
lemma modalEquivSetoid_r_def (R : SetRel W W) (V : K → Set W) (w₁ w₂ : W) :
    (modalEquivSetoid R V).r w₁ w₂ = ModalFormula.ModalEquiv R V w₁ R V w₂ := by
  rfl

/-- Two worlds are related by `Papers.arxiv_2509_25880.modalEquivSetoid` iff they are modally
equivalent. -/
@[simp]
theorem modalEquivSetoid_r_iff {R : SetRel W W} {V : K → Set W} {w₁ w₂ : W} :
    (modalEquivSetoid R V).r w₁ w₂ ↔ ModalFormula.ModalEquiv R V w₁ R V w₂ :=
  Iff.rfl

/-- The power-context instance associated to a world $w \in W$, mapping the unique coordinate
$(0, 0)$ to the modal theory $\{\varphi \mid (R, V), w \models \varphi\}$. -/
def kripkeInstance (R : SetRel W W) (V : K → Set W) (w : W) :
    Fin 1 × Fin 1 → Set (ModalFormula K) :=
  fun _ ↦ {φ : ModalFormula K | φ.Satisfies R V w}

/-- Definitional expansion of `Papers.arxiv_2509_25880.kripkeInstance`. -/
lemma kripkeInstance_def (R : SetRel W W) (V : K → Set W) (w : W) :
    kripkeInstance R V w = fun _ ↦ {φ : ModalFormula K | φ.Satisfies R V w} := by
  rfl

/-- A formula belongs to `kripkeInstance R V w p` iff it is satisfied at $w$. -/
@[simp, grind =]
theorem mem_kripkeInstance (R : SetRel W W) (V : K → Set W) (w : W) (p : Fin 1 × Fin 1)
    (φ : ModalFormula K) :
    φ ∈ kripkeInstance R V w p ↔ φ.Satisfies R V w :=
  Iff.rfl

/-- Two worlds yield the same Kripke instance iff they are modally equivalent. -/
theorem kripkeInstance_eq_iff_modalEquiv (R : SetRel W W) (V : K → Set W) (w₁ w₂ : W) :
    kripkeInstance R V w₁ = kripkeInstance R V w₂ ↔ ModalFormula.ModalEquiv R V w₁ R V w₂ := by
  refine ⟨fun h φ ↦ ?_, fun h ↦ funext fun _ ↦ Set.ext fun φ ↦ h φ⟩
  exact Set.ext_iff.mp (congrFun h (0, 0)) φ

/-- Every world relates to its canonical Kripke instance. -/
theorem worldRelates_kripkeInstance (R : SetRel W W) (V : K → Set W) (w : W) :
    WorldRelates R V w (kripkeInstance R V w) :=
  fun _ ↦ Iff.rfl

/-- The power context $M' = \mathrm{range}(\mathrm{kripkeInstance}\,R\,V)$ induced by a Kripke
model $(W, R, V)$. -/
def kripkeModalContext (R : SetRel W W) (V : K → Set W) :
    Set (Fin 1 × Fin 1 → Set (ModalFormula K)) :=
  Set.range (kripkeInstance R V)

/-- Definitional expansion of `Papers.arxiv_2509_25880.kripkeModalContext`. -/
lemma kripkeModalContext_def (R : SetRel W W) (V : K → Set W) :
    kripkeModalContext R V = Set.range (kripkeInstance R V) := by
  rfl

/-- Membership in `Papers.arxiv_2509_25880.kripkeModalContext` means being the instance of some
world. -/
@[simp, grind =]
theorem mem_kripkeModalContext (R : SetRel W W) (V : K → Set W)
    (ω : Fin 1 × Fin 1 → Set (ModalFormula K)) :
    ω ∈ kripkeModalContext R V ↔ ∃ w : W, kripkeInstance R V w = ω :=
  Iff.rfl

/-- Canonical bijection between the modal-equivalence quotient $W / {\equiv_{\Diamond}}$ and the
Kripke modal context $M'$. -/
noncomputable def kripkeQuotientEquivModalContext (R : SetRel W W) (V : K → Set W) :
    Quotient (modalEquivSetoid R V) ≃ kripkeModalContext R V :=
  Equiv.ofBijective
    (Quotient.lift (fun w ↦ ⟨kripkeInstance R V w, ⟨w, rfl⟩⟩) fun _ _ h ↦
      Subtype.ext ((kripkeInstance_eq_iff_modalEquiv R V _ _).mpr h))
    ⟨fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ fun w₁ w₂ h ↦
      Quotient.sound ((kripkeInstance_eq_iff_modalEquiv R V w₁ w₂).mp (congrArg Subtype.val h)),
    fun ⟨_, w, hw⟩ ↦ ⟨Quotient.mk (modalEquivSetoid R V) w, Subtype.ext hw⟩⟩

/-- Action of `Papers.arxiv_2509_25880.kripkeQuotientEquivModalContext` on equivalence
classes. -/
@[simp, grind =]
theorem kripkeQuotientEquivModalContext_mk (R : SetRel W W) (V : K → Set W) (w : W) :
    kripkeQuotientEquivModalContext R V (Quotient.mk (modalEquivSetoid R V) w) =
      ⟨kripkeInstance R V w, (mem_kripkeModalContext R V _).mpr ⟨w, rfl⟩⟩ := by
  rfl

/-- The naive accessibility relation restricted strictly to `kripkeModalContext R V`: two instances
are related iff they arise from $R$-related worlds $a, b \in W$. -/
def kripkeRestrictedRel (R : SetRel W W) (V : K → Set W) :
    SetRel (Fin 1 × Fin 1 → Set (ModalFormula K)) (Fin 1 × Fin 1 → Set (ModalFormula K)) :=
  {p | ∃ a b : W, kripkeInstance R V a = p.1 ∧ kripkeInstance R V b = p.2 ∧ (a, b) ∈ R}

/-- Definitional expansion of `Papers.arxiv_2509_25880.kripkeRestrictedRel`. -/
lemma kripkeRestrictedRel_def (R : SetRel W W) (V : K → Set W) :
    kripkeRestrictedRel R V =
      {p | ∃ a b : W, kripkeInstance R V a = p.1 ∧ kripkeInstance R V b = p.2 ∧ (a, b) ∈ R} := by
  rfl

/-- Unfolding characterization of membership in `Papers.arxiv_2509_25880.kripkeRestrictedRel`. -/
@[simp, grind =]
theorem mem_kripkeRestrictedRel {R : SetRel W W} {V : K → Set W}
    {ω ω' : Fin 1 × Fin 1 → Set (ModalFormula K)} :
    (ω, ω') ∈ kripkeRestrictedRel R V ↔
      ∃ a b : W, kripkeInstance R V a = ω ∧ kripkeInstance R V b = ω' ∧ (a, b) ∈ R :=
  Iff.rfl

/-- Restricting the accessibility relation strictly to $M' \times M'$ fails the full ambient
biconditional of `Papers.arxiv_2509_25880.IsModalContext`: the non-member
$\omega_{\mathrm{bad}}(e, t) = \mathrm{range}(\Box)$ has no successors and satisfies both modal
clauses. -/
theorem not_isModalContext_kripkeRestrictedRel (R : SetRel W W) (V : K → Set W) :
    ¬ IsModalContext ModalFormula.box ModalFormula.dia
      (kripkeRestrictedRel R V) (kripkeModalContext R V) := by
  intro hM
  let ωBad : Fin 1 × Fin 1 → Set (ModalFormula K) := fun _ ↦ Set.range ModalFormula.box
  have hnotmem : ωBad ∉ kripkeModalContext R V := by
    rintro ⟨w, hw⟩
    have htop : ModalFormula.top ∈ ωBad (0, 0) := by
      rw [← hw]
      exact ModalFormula.satisfies_top R V w
    rcases htop with ⟨φ, hφ⟩
    cases hφ
  have hnosucc : ∀ ω', ω' ∉ (kripkeRestrictedRel R V).succ ωBad := by
    rintro ω' ⟨a, _, ha, -, -⟩
    exact hnotmem ⟨a, ha⟩
  have hmem : ωBad ∈ kripkeModalContext R V := by
    refine (hM.mem_iff ωBad).mpr ⟨fun e t φ ↦ ?_, fun e t φ ↦ ?_⟩
    · refine ⟨fun _ ω' hω' ↦ absurd hω' (hnosucc ω'), fun _ ↦ ⟨φ, rfl⟩⟩
    · refine ⟨fun h ↦ ?_, fun ⟨ω', hω', _⟩ ↦ absurd hω' (hnosucc ω')⟩
      rcases h with ⟨ψ, hψ⟩
      cases hψ
  exact hnotmem hmem

/-- Accessibility relation on the ambient function space extending `kripkeRestrictedRel R V` outside
`kripkeModalContext R V` so that every non-member violates the $\Box$-clause at $\top$. -/
def kripkeModalContextRel (R : SetRel W W) (V : K → Set W) :
    SetRel (Fin 1 × Fin 1 → Set (ModalFormula K)) (Fin 1 × Fin 1 → Set (ModalFormula K)) :=
  {p | (∃ a b : W, kripkeInstance R V a = p.1 ∧ kripkeInstance R V b = p.2 ∧ (a, b) ∈ R) ∨
    (p.1 ∉ kripkeModalContext R V ∧ ModalFormula.box .top ∈ p.1 (0, 0) ∧ p.2 = fun _ ↦ ∅)}

/-- Definitional expansion of `Papers.arxiv_2509_25880.kripkeModalContextRel`. -/
lemma kripkeModalContextRel_def (R : SetRel W W) (V : K → Set W) :
    kripkeModalContextRel R V =
      {p | (∃ a b : W, kripkeInstance R V a = p.1 ∧ kripkeInstance R V b = p.2 ∧ (a, b) ∈ R) ∨
        (p.1 ∉ kripkeModalContext R V ∧ ModalFormula.box .top ∈ p.1 (0, 0) ∧
          p.2 = fun _ ↦ ∅)} := by
  rfl

/-- Unfolding characterization of membership in
`Papers.arxiv_2509_25880.kripkeModalContextRel`. -/
@[simp, grind =]
theorem mem_kripkeModalContextRel {R : SetRel W W} {V : K → Set W}
    {ω ω' : Fin 1 × Fin 1 → Set (ModalFormula K)} :
    (ω, ω') ∈ kripkeModalContextRel R V ↔
      (∃ a b : W, kripkeInstance R V a = ω ∧ kripkeInstance R V b = ω' ∧ (a, b) ∈ R) ∨
        (ω ∉ kripkeModalContext R V ∧ ModalFormula.box .top ∈ ω (0, 0) ∧ ω' = fun _ ↦ ∅) :=
  Iff.rfl

/-- On instances belonging to `kripkeModalContext R V`, `kripkeModalContextRel R V` agrees verbatim
with the quotient accessibility relation lifted from $R$. -/
theorem mem_kripkeModalContextRel_of_mem {R : SetRel W W} {V : K → Set W}
    {ω ω' : Fin 1 × Fin 1 → Set (ModalFormula K)} (hω : ω ∈ kripkeModalContext R V) :
    (ω, ω') ∈ kripkeModalContextRel R V ↔
      ∃ a b : W, kripkeInstance R V a = ω ∧ kripkeInstance R V b = ω' ∧ (a, b) ∈ R := by
  simp [hω]

/-- Outside `kripkeModalContext R V`, `kripkeModalContextRel R V` relates $\omega$ solely to the
constantly empty instance whenever $\Box \top \in \omega(0, 0)$. -/
theorem mem_kripkeModalContextRel_of_not_mem {R : SetRel W W} {V : K → Set W}
    {ω ω' : Fin 1 × Fin 1 → Set (ModalFormula K)} (hω : ω ∉ kripkeModalContext R V) :
    (ω, ω') ∈ kripkeModalContextRel R V ↔
      ModalFormula.box .top ∈ ω (0, 0) ∧ ω' = fun _ ↦ ∅ := by
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inr ⟨hω, h⟩⟩
  rcases h with ⟨a, _, ha, -, -⟩ | ⟨-, h⟩
  · exact absurd ⟨a, ha⟩ hω
  · exact h

/-- The Kripke modal context `kripkeModalContext R V` equipped with `kripkeModalContextRel R V` is
a modal context for `ModalFormula.box` and `ModalFormula.dia`. -/
theorem kripkeModalContext_isModalContext (R : SetRel W W) (V : K → Set W) :
    IsModalContext ModalFormula.box ModalFormula.dia
      (kripkeModalContextRel R V) (kripkeModalContext R V) := by
  refine ⟨isModalOperator_box K, isModalOperator_dia K, fun ω ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨w, rfl⟩
    have hmem : kripkeInstance R V w ∈ kripkeModalContext R V := ⟨w, rfl⟩
    refine ⟨fun e t φ ↦ ⟨fun hbox ω' hω' ↦ ?_, fun hall ↦ ?_⟩,
      fun e t φ ↦ ⟨fun hdia ↦ ?_, fun ⟨ω', hω', hφ⟩ ↦ ?_⟩⟩
    · rw [SetRel.mem_succ_iff, mem_kripkeModalContextRel_of_mem hmem] at hω'
      rcases hω' with ⟨a, b, ha, rfl, hab⟩
      have heq := (kripkeInstance_eq_iff_modalEquiv R V a w).mp ha
      exact ((heq φ.box).mpr hbox) b hab
    · intro v hwv
      have hsucc : kripkeInstance R V v ∈
          (kripkeModalContextRel R V).succ (kripkeInstance R V w) :=
        Or.inl ⟨w, v, rfl, rfl, hwv⟩
      exact hall (kripkeInstance R V v) hsucc
    · rcases hdia with ⟨v, hwv, hv⟩
      exact ⟨kripkeInstance R V v, Or.inl ⟨w, v, rfl, rfl, hwv⟩, hv⟩
    · rw [SetRel.mem_succ_iff, mem_kripkeModalContextRel_of_mem hmem] at hω'
      rcases hω' with ⟨a, b, ha, rfl, hab⟩
      have heq := (kripkeInstance_eq_iff_modalEquiv R V a w).mp ha
      exact (heq φ.dia).mp ⟨b, hab, hφ⟩
  · intro ⟨hbox, _⟩
    by_contra hω
    have htop := hbox 0 0 .top
    by_cases h : ModalFormula.box .top ∈ ω (0, 0)
    · have hsucc : (fun _ : Fin 1 × Fin 1 ↦ (∅ : Set (ModalFormula K))) ∈
          (kripkeModalContextRel R V).succ ω :=
        (mem_kripkeModalContextRel_of_not_mem hω).mpr ⟨h, rfl⟩
      exact htop.mp h (fun _ ↦ ∅) hsucc
    · apply h
      refine htop.mpr fun ω' hω' ↦ ?_
      exact absurd ((mem_kripkeModalContextRel_of_not_mem hω).mp hω').1 h

/-- Every relational Kripke model $(W, R, V)$ admits a modal context $M'$ over
$\mathrm{Fin}\,1 \times \mathrm{Fin}\,1 \to \mathrm{Set}\,(\mathrm{ModalFormula}\,K)$ with an
accessibility relation $R'$ such that every world $w \in W$ relates to some instance $w' \in M'$.
-/
theorem exists_modalContext_of_kripkeModel (R : SetRel W W) (V : K → Set W) :
    ∃ (M' : Set (Fin 1 × Fin 1 → Set (ModalFormula K)))
      (R' : SetRel (Fin 1 × Fin 1 → Set (ModalFormula K))
        (Fin 1 × Fin 1 → Set (ModalFormula K))),
      IsModalContext ModalFormula.box ModalFormula.dia R' M' ∧
        ∀ w : W, ∃ w' ∈ M', WorldRelates R V w w' :=
  ⟨kripkeModalContext R V, kripkeModalContextRel R V, kripkeModalContext_isModalContext R V,
    fun w ↦ ⟨kripkeInstance R V w, ⟨w, rfl⟩, worldRelates_kripkeInstance R V w⟩⟩

/-- Strengthened two-way representation of a relational Kripke model $(W, R, V)$ as a modal
context: every world relates to an instance in $M'$ and every instance in $M'$ relates to some
world in $W$. -/
theorem exists_modalContext_of_kripkeModel_iff (R : SetRel W W) (V : K → Set W) :
    ∃ (M' : Set (Fin 1 × Fin 1 → Set (ModalFormula K)))
      (R' : SetRel (Fin 1 × Fin 1 → Set (ModalFormula K))
        (Fin 1 × Fin 1 → Set (ModalFormula K))),
      IsModalContext ModalFormula.box ModalFormula.dia R' M' ∧
        (∀ w : W, ∃ w' ∈ M', WorldRelates R V w w') ∧
        (∀ w' ∈ M', ∃ w : W, WorldRelates R V w w') :=
  ⟨kripkeModalContext R V, kripkeModalContextRel R V, kripkeModalContext_isModalContext R V,
    fun w ↦ ⟨kripkeInstance R V w, ⟨w, rfl⟩, worldRelates_kripkeInstance R V w⟩,
    fun _ ⟨w, hw⟩ ↦ ⟨w, hw ▸ worldRelates_kripkeInstance R V w⟩⟩

/-- Directed-graph corollary: every Kripke model $(G, V)$ on a `Digraph W` admits a modal context
$M'$ capturing `Digraph.Satisfies` at every vertex $w \in W$. -/
theorem exists_modalContext_of_digraph (G : Digraph W) (V : K → Set W) :
    ∃ (M' : Set (Fin 1 × Fin 1 → Set (ModalFormula K)))
      (R' : SetRel (Fin 1 × Fin 1 → Set (ModalFormula K))
        (Fin 1 × Fin 1 → Set (ModalFormula K))),
      IsModalContext ModalFormula.box ModalFormula.dia R' M' ∧
        ∀ w : W, ∃ w' ∈ M', ∀ φ : ModalFormula K, G.Satisfies V w φ ↔ φ ∈ w' (0, 0) :=
  exists_modalContext_of_kripkeModel G.toSetRel V

/-- Non-vacuity witness on a three-world Kripke model (`Fin 3`, edges $0 \to 1$ and $0 \to 2$, atom
$0$ true at $1$ and $2$ and false at $0$): worlds $1$ and $2$ are distinct yet modally equivalent
and collapse to the same instance, world $0$ remains distinct, and $\Box p_0$ holds at the instance
of $0$. -/
theorem exists_threeWorld_kripkeModalContext :
    ∃ (R : SetRel (Fin 3) (Fin 3)) (V : Fin 1 → Set (Fin 3)),
      IsModalContext ModalFormula.box ModalFormula.dia
        (kripkeModalContextRel R V) (kripkeModalContext R V) ∧
      (∀ w : Fin 3, WorldRelates R V w (kripkeInstance R V w)) ∧
      (1 : Fin 3) ≠ 2 ∧
      ModalFormula.ModalEquiv R V 1 R V 2 ∧
      kripkeInstance R V 1 = kripkeInstance R V 2 ∧
      kripkeInstance R V 0 ≠ kripkeInstance R V 1 ∧
      ModalFormula.box (.var (0 : Fin 1)) ∈ kripkeInstance R V 0 (0, 0) := by
  let R : SetRel (Fin 3) (Fin 3) := {(0, 1), (0, 2)}
  let V : Fin 1 → Set (Fin 3) := fun _ ↦ {1, 2}
  have h1_no : ∀ v : Fin 3, (1, v) ∉ R := by
    intro v hv
    rcases hv with h | h <;> exact absurd (Prod.mk.inj h).1 (by decide)
  have h2_no : ∀ v : Fin 3, (2, v) ∉ R := by
    intro v hv
    rcases hv with h | h <;> exact absurd (Prod.mk.inj h).1 (by decide)
  have hmeq : ModalFormula.ModalEquiv R V 1 R V 2 := by
    intro φ
    induction φ with
    | var _ => simp [V]
    | top => simp
    | bot => simp
    | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]
    | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]
    | neg _ ih => simp [ih]
    | box _ _ =>
      simp only [ModalFormula.satisfies_box]
      exact ⟨fun _ v hv ↦ absurd hv (h2_no v), fun _ v hv ↦ absurd hv (h1_no v)⟩
    | dia _ _ =>
      simp only [ModalFormula.satisfies_dia]
      exact ⟨fun ⟨v, hv, _⟩ ↦ absurd hv (h1_no v), fun ⟨v, hv, _⟩ ↦ absurd hv (h2_no v)⟩
  have h01_ne : kripkeInstance R V 0 ≠ kripkeInstance R V 1 := by
    intro h
    have hv := (kripkeInstance_eq_iff_modalEquiv R V 0 1).mp h (.var 0)
    have h1 : (ModalFormula.var (0 : Fin 1)).Satisfies R V 1 := Or.inl rfl
    have h0 : (0 : Fin 3) ∈ ({1, 2} : Set (Fin 3)) := hv.mpr h1
    rcases h0 with h0 | h0 <;> exact absurd h0 (by decide)
  have hbox0 : ModalFormula.box (.var (0 : Fin 1)) ∈ kripkeInstance R V 0 (0, 0) := by
    intro v hv
    rcases hv with h | h
    · exact Or.inl (congrArg Prod.snd h)
    · exact Or.inr (congrArg Prod.snd h)
  exact ⟨R, V, kripkeModalContext_isModalContext R V, worldRelates_kripkeInstance R V,
    by decide, hmeq, (kripkeInstance_eq_iff_modalEquiv R V 1 2).mpr hmeq, h01_ne, hbox0⟩

end KripkeEmbedding

end Papers.arxiv_2509_25880
