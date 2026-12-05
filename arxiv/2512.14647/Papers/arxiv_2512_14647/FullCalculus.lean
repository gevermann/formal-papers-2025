module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Bjorndahl, Philip Sink, "A Semantics
   for Belief in Simplicial Complexes", arXiv:2512.14647 (v2), https://arxiv.org/abs/2512.14647,
   DOI: https://doi.org/10.4204/EPTCS.447.10. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_14647.RelationalSemantics
public import Papers.arxiv_2512_14647.SimplicialValidity
public import Mathlib.Order.Zorn
import Mathlib.Tactic

/-!
# The Hilbert Calculus $\mathsf{FULL}$, Soundness, and Maximal Consistent Sets

Proof theory, soundness, and Lindenbaum extension for the knowledge-and-belief Hilbert calculus
$\mathsf{FULL}$ over $\mathcal{L}_{KB}(Ag)$ from Section 5 (`\label{sec:sac}`,
`AIML26Submission6.25.26.tex`) of Adam Bjorndahl and Philip Sink, *"A Semantics for Belief in
Simplicial Complexes"* (`arXiv:2512.14647v2`), proved under standard Lean axioms.

## Main declarations

* `FullTheorem.id`, `FullTheorem.top`, `FullTheorem.imp_trans`, `FullTheorem.imp_swap`,
  `FullTheorem.ex_falso`, `FullTheorem.dne`, `FullTheorem.dni`, `FullTheorem.contrapos`:
  classical propositional derivations in $\mathsf{FULL}$.
* `fullDerivable_empty_iff`, `FullDerivable.mono`, `FullDerivable.weaken_imp`,
  `fullDerivable_insert_iff`, `FullDerivable.of_insert_neg`, `FullDerivable.of_insert`,
  `FullDerivable.know_of_fullDerivable`, `FullDerivable.believe_of_fullDerivable`,
  `fullDerivable_iff_exists_finset`: Deduction Theorem, modal lifting, and finitary compactness
  for $\vdash_{\mathsf{FULL}}$.
* `FullTheorem.valid_relationalBeliefModel`, `FullTheorem.valid_simplicialBeliefModel`,
  `FullTheorem.valid_simplicialBeliefModel_of_isNodeCovering`,
  `FullDerivable.satisfies_relationalBeliefModel`,
  `FullDerivable.satisfies_simplicialBeliefModel`,
  `FullDerivable.satisfies_simplicialBeliefModel_of_isNodeCovering`,
  `unitRelationalBeliefModel`, `not_fullTheorem_bot`: soundness and consistency of $\mathsf{FULL}$.
* `IsFullConsistent`, `empty_isFullConsistent`, `IsMaxFullConsistent`,
  `exists_isMaxFullConsistent_subset`, and `IsMaxFullConsistent.*`: maximal
  $\mathsf{FULL}$-consistent sets and Lindenbaum's Lemma.
-/

@[expose] public section

namespace Papers.arxiv_2512_14647

/-! ### Section 1: Hilbert Proof System $\mathsf{FULL}$ and Deduction Theorem -/

namespace FullTheorem

variable {Ag P : Type*}

/-- Propositional identity $\vdash_{\mathsf{FULL}} \varphi \to \varphi$. -/
theorem id (φ : Formula Ag P) : FullTheorem (.imp φ φ) :=
  .mp (.mp (.propS φ (.imp φ φ) φ) (.propK φ (.imp φ φ))) (.propK φ φ)

/-- Truth $\vdash_{\mathsf{FULL}} \top$. -/
theorem top : FullTheorem (Formula.top : Formula Ag P) :=
  id .bot

end FullTheorem

/-- Derivability from the empty premise set $\emptyset$ is equivalent to theoremhood in
$\mathsf{FULL}$. -/
@[simp, grind =]
theorem fullDerivable_empty_iff {Ag P : Type*} (φ : Formula Ag P) :
    FullDerivable ∅ φ ↔ FullTheorem φ := by
  refine ⟨fun h => ?_, FullDerivable.thm⟩
  induction h with
  | thm hT => exact hT
  | hyp hMem => exact False.elim hMem
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂

namespace FullDerivable

variable {Ag P : Type*}

/-- Monotonicity of finitary derivability with respect to premise inclusion. -/
theorem mono {Γ Δ : Set (Formula Ag P)} {φ : Formula Ag P}
    (hSub : Γ ⊆ Δ) (h : FullDerivable Γ φ) : FullDerivable Δ φ := by
  induction h with
  | thm hT => exact .thm hT
  | hyp hMem => exact .hyp (hSub hMem)
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂

/-- Weakening an antecedent onto a derived formula: from $\Gamma \vdash_{\mathsf{FULL}} \varphi$,
infer $\Gamma \vdash_{\mathsf{FULL}} \psi \to \varphi$. -/
theorem weaken_imp {Γ : Set (Formula Ag P)} {φ : Formula Ag P}
    (ψ : Formula Ag P) (h : FullDerivable Γ φ) : FullDerivable Γ (.imp ψ φ) :=
  .mp (.thm (.propK φ ψ)) h

end FullDerivable

/-- The Deduction Theorem for $\vdash_{\mathsf{FULL}}$:
$\Gamma \cup \{\psi\} \vdash_{\mathsf{FULL}} \varphi \iff
\Gamma \vdash_{\mathsf{FULL}} \psi \to \varphi$. -/
theorem fullDerivable_insert_iff {Ag P : Type*} {Γ : Set (Formula Ag P)} {ψ φ : Formula Ag P} :
    FullDerivable (insert ψ Γ) φ ↔ FullDerivable Γ (.imp ψ φ) := by
  constructor
  · intro h
    induction h with
    | thm hT => exact (FullDerivable.thm hT).weaken_imp ψ
    | @hyp χ hMem =>
      rcases Set.mem_insert_iff.1 hMem with rfl | hΓ
      · exact FullDerivable.thm (.id χ)
      · exact (FullDerivable.hyp hΓ).weaken_imp ψ
    | mp _ _ ih₁ ih₂ => exact .mp (.mp (.thm (.propS ψ _ _)) ih₁) ih₂
  · intro h
    exact .mp (h.mono (Set.subset_insert ψ Γ)) (.hyp (Set.mem_insert ψ Γ))

namespace FullTheorem

variable {Ag P : Type*}

/-- Hypothetical syllogism (transitivity of implication) in $\mathsf{FULL}$. -/
theorem imp_trans {φ ψ χ : Formula Ag P}
    (h₁ : FullTheorem (.imp φ ψ)) (h₂ : FullTheorem (.imp ψ χ)) :
    FullTheorem (.imp φ χ) := by
  rw [← fullDerivable_empty_iff, ← fullDerivable_insert_iff]
  exact .mp (.thm h₂) (.mp (.thm h₁) (.hyp (Set.mem_insert φ ∅)))

/-- Swapping the two antecedents of a nested implication in $\mathsf{FULL}$. -/
theorem imp_swap {φ ψ χ : Formula Ag P}
    (h : FullTheorem (.imp φ (.imp ψ χ))) :
    FullTheorem (.imp ψ (.imp φ χ)) := by
  rw [← fullDerivable_empty_iff, ← fullDerivable_insert_iff, ← fullDerivable_insert_iff]
  exact .mp (.mp (.thm h) (.hyp (Set.mem_insert φ _)))
    (.hyp (Set.mem_insert_of_mem φ (Set.mem_insert ψ ∅)))

/-- Principle of explosion (ex falso quodlibet): $\vdash_{\mathsf{FULL}} \bot \to \varphi$. -/
theorem ex_falso (φ : Formula Ag P) : FullTheorem (.imp .bot φ) := by
  rw [← fullDerivable_empty_iff, ← fullDerivable_insert_iff]
  have hBot : FullDerivable (insert (.bot : Formula Ag P) ∅) .bot :=
    .hyp (Set.mem_insert Formula.bot ∅)
  have hNegTop : FullDerivable (insert (.bot : Formula Ag P) ∅) Formula.top.neg :=
    hBot.weaken_imp Formula.top
  have hImp : FullDerivable (insert (.bot : Formula Ag P) ∅) (.imp φ.neg Formula.top.neg) :=
    hNegTop.weaken_imp φ.neg
  have hTopImp : FullDerivable (insert (.bot : Formula Ag P) ∅) (.imp Formula.top φ) :=
    .mp (.thm (.propContra φ Formula.top)) hImp
  exact .mp hTopImp (.thm .top)

/-- Double negation elimination: $\vdash_{\mathsf{FULL}} \neg \neg \varphi \to \varphi$. -/
theorem dne (φ : Formula Ag P) : FullTheorem (.imp φ.neg.neg φ) := by
  rw [← fullDerivable_empty_iff, ← fullDerivable_insert_iff]
  have hImp : FullDerivable (insert φ.neg.neg ∅) (.imp φ.neg Formula.top.neg) := by
    rw [← fullDerivable_insert_iff]
    have hBot : FullDerivable (insert φ.neg (insert φ.neg.neg ∅)) .bot :=
      .mp (.hyp (Set.mem_insert_of_mem φ.neg (Set.mem_insert φ.neg.neg ∅)))
        (.hyp (Set.mem_insert φ.neg (insert φ.neg.neg ∅)))
    exact .mp (.thm (.ex_falso Formula.top.neg)) hBot
  exact .mp (.mp (.thm (.propContra φ Formula.top)) hImp) (.thm .top)

/-- Double negation introduction: $\vdash_{\mathsf{FULL}} \varphi \to \neg \neg \varphi$. -/
theorem dni (φ : Formula Ag P) : FullTheorem (.imp φ φ.neg.neg) := by
  rw [← fullDerivable_empty_iff, ← fullDerivable_insert_iff]
  change FullDerivable (insert φ ∅) (.imp φ.neg .bot)
  rw [← fullDerivable_insert_iff]
  exact .mp (.hyp (Set.mem_insert φ.neg (insert φ ∅)))
    (.hyp (Set.mem_insert_of_mem φ.neg (Set.mem_insert φ ∅)))

/-- Forward contraposition:
$\vdash_{\mathsf{FULL}} (\varphi \to \psi) \to (\neg \psi \to \neg \varphi)$. -/
theorem contrapos (φ ψ : Formula Ag P) :
    FullTheorem (.imp (.imp φ ψ) (.imp ψ.neg φ.neg)) := by
  rw [← fullDerivable_empty_iff, ← fullDerivable_insert_iff, ← fullDerivable_insert_iff]
  change FullDerivable (insert ψ.neg (insert (.imp φ ψ) ∅)) (.imp φ .bot)
  rw [← fullDerivable_insert_iff]
  have hφ : FullDerivable (insert φ (insert ψ.neg (insert (.imp φ ψ) ∅))) φ :=
    .hyp (Set.mem_insert φ _)
  have hImp : FullDerivable (insert φ (insert ψ.neg (insert (.imp φ ψ) ∅))) (.imp φ ψ) :=
    .hyp (Set.mem_insert_of_mem φ (Set.mem_insert_of_mem ψ.neg (Set.mem_insert _ ∅)))
  have hNegψ : FullDerivable (insert φ (insert ψ.neg (insert (.imp φ ψ) ∅))) ψ.neg :=
    .hyp (Set.mem_insert_of_mem φ (Set.mem_insert ψ.neg _))
  exact .mp hNegψ (.mp hImp hφ)

end FullTheorem

namespace FullDerivable

variable {Ag P : Type*}

/-- Classical proof by contradiction under premises $\Gamma$: if
$\Gamma \cup \{\neg \varphi\} \vdash_{\mathsf{FULL}} \bot$, then
$\Gamma \vdash_{\mathsf{FULL}} \varphi$. -/
theorem of_insert_neg {Γ : Set (Formula Ag P)} {φ : Formula Ag P}
    (h : FullDerivable (insert φ.neg Γ) .bot) : FullDerivable Γ φ :=
  .mp (.thm (.dne φ)) (fullDerivable_insert_iff.1 h)

/-- Negation introduction under premises $\Gamma$: if
$\Gamma \cup \{\varphi\} \vdash_{\mathsf{FULL}} \bot$, then
$\Gamma \vdash_{\mathsf{FULL}} \neg \varphi$. -/
theorem of_insert {Γ : Set (Formula Ag P)} {φ : Formula Ag P}
    (h : FullDerivable (insert φ Γ) .bot) : FullDerivable Γ φ.neg :=
  fullDerivable_insert_iff.1 h

/-- Epistemic modal lifting: if $\Gamma \vdash_{\mathsf{FULL}} \varphi$, then
$\{K_a \psi \mid \psi \in \Gamma\} \vdash_{\mathsf{FULL}} K_a \varphi$. -/
theorem know_of_fullDerivable {Γ : Set (Formula Ag P)} {φ : Formula Ag P}
    (a : Ag) (h : FullDerivable Γ φ) :
    FullDerivable (Formula.know a '' Γ) (.know a φ) := by
  induction h with
  | thm hT => exact .thm (.necKnow a hT)
  | hyp hMem => exact .hyp (Set.mem_image_of_mem (Formula.know a) hMem)
  | mp _ _ ih₁ ih₂ => exact .mp (.mp (.thm (.knowK a _ _)) ih₁) ih₂

/-- Doxastic modal lifting: if $\Gamma \vdash_{\mathsf{FULL}} \varphi$, then
$\{B_a \psi \mid \psi \in \Gamma\} \vdash_{\mathsf{FULL}} B_a \varphi$. -/
theorem believe_of_fullDerivable {Γ : Set (Formula Ag P)} {φ : Formula Ag P}
    (a : Ag) (h : FullDerivable Γ φ) :
    FullDerivable (Formula.believe a '' Γ) (.believe a φ) := by
  induction h with
  | thm hT => exact .thm (.necBelieve a hT)
  | hyp hMem => exact .hyp (Set.mem_image_of_mem (Formula.believe a) hMem)
  | mp _ _ ih₁ ih₂ => exact .mp (.mp (.thm (.believeK a _ _)) ih₁) ih₂

end FullDerivable

/-- Finitary character (compactness) of $\vdash_{\mathsf{FULL}}$:
$\Gamma \vdash_{\mathsf{FULL}} \varphi$ if and only if $\Delta \vdash_{\mathsf{FULL}} \varphi$ for
some finite subset $\Delta \subseteq \Gamma$. -/
theorem fullDerivable_iff_exists_finset {Ag P : Type*}
    {Γ : Set (Formula Ag P)} {φ : Formula Ag P} :
    FullDerivable Γ φ ↔
      ∃ Δ : Finset (Formula Ag P),
        (Δ : Set (Formula Ag P)) ⊆ Γ ∧ FullDerivable (Δ : Set (Formula Ag P)) φ := by
  classical
  constructor
  · intro h
    induction h with
    | thm hT => exact ⟨∅, by simp, .thm hT⟩
    | @hyp χ hMem =>
      refine ⟨{χ}, ?_, .hyp (by simp)⟩
      simpa using hMem
    | mp _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨Δ₁, hSub₁, hD₁⟩
      rcases ih₂ with ⟨Δ₂, hSub₂, hD₂⟩
      refine ⟨Δ₁ ∪ Δ₂, ?_, ?_⟩
      · rw [Finset.coe_union]
        exact Set.union_subset hSub₁ hSub₂
      · rw [Finset.coe_union]
        exact .mp (hD₁.mono Set.subset_union_left) (hD₂.mono Set.subset_union_right)
  · rintro ⟨Δ, hSub, hD⟩
    exact hD.mono hSub

/-! ### Section 2: Soundness of $\mathsf{FULL}$ -/

/-- Soundness of $\mathsf{FULL}$ with respect to relational models for introspective knowledge and
belief: every theorem of $\mathsf{FULL}$ is valid in every `RelationalBeliefModel`. -/
theorem FullTheorem.valid_relationalBeliefModel {Ag P W : Type*} {φ : Formula Ag P}
    (h : FullTheorem φ) (N : RelationalBeliefModel Ag P W) : N.Valid φ := by
  induction h with
  | propK φ ψ => exact fun _ hφ _ => hφ
  | propS φ ψ χ => exact fun _ h₁ h₂ hφ => h₁ hφ (h₂ hφ)
  | propContra φ ψ =>
    exact fun _ hContra hψ => Classical.byContradiction fun hφ => hContra hφ hψ
  | knowK a φ ψ => exact N.valid_know_K a φ ψ
  | knowT a φ => exact N.valid_know_T a φ
  | know4 a φ => exact N.valid_know_4 a φ
  | know5 a φ => exact N.valid_know_5 a φ
  | believeK a φ ψ => exact N.valid_believe_K a φ ψ
  | believeD a φ => exact N.valid_believe_D a φ
  | believe4 a φ => exact N.valid_believe_4 a φ
  | believe5 a φ => exact N.valid_believe_5 a φ
  | knowImpBelieve a φ => exact N.valid_know_imp_believe a φ
  | strongPosIntro a φ => exact N.valid_believe_imp_know_believe a φ
  | strongNegIntro a φ => exact N.valid_not_believe_imp_know_not_believe a φ
  | mp _ _ ih₁ ih₂ => exact fun w => ih₁ w (ih₂ w)
  | necKnow _ _ ih => exact fun _ w' _ => ih w'
  | necBelieve _ _ ih => exact fun _ w' _ => ih w'

/-- Soundness of $\mathsf{FULL}$ with respect to perspective-serial simplicial belief models:
every theorem of $\mathsf{FULL}$ is valid in every perspective-serial `SimplicialBeliefModel`. -/
theorem FullTheorem.valid_simplicialBeliefModel {Ag P N : Type*} {φ : Formula Ag P}
    (h : FullTheorem φ) (M : SimplicialBeliefModel Ag P N)
    (hSer : M.IsPerspectiveSerial) : M.Valid φ := by
  induction h with
  | propK φ ψ => exact fun _ _ hφ _ => hφ
  | propS φ ψ χ => exact fun _ _ h₁ h₂ hφ => h₁ hφ (h₂ hφ)
  | propContra φ ψ =>
    exact fun _ _ hContra hψ => Classical.byContradiction fun hφ => hContra hφ hψ
  | knowK a φ ψ => exact M.valid_know_K a φ ψ
  | knowT a φ => exact M.valid_know_T a φ
  | know4 a φ => exact M.valid_know_4 a φ
  | know5 a φ => exact M.valid_know_5 a φ
  | believeK a φ ψ => exact M.valid_believe_K a φ ψ
  | believeD a φ => exact hSer.valid_believe_D a φ
  | believe4 a φ => exact M.valid_believe_4 a φ
  | believe5 a φ => exact M.valid_believe_5 a φ
  | knowImpBelieve a φ => exact M.valid_know_imp_believe a φ
  | strongPosIntro a φ => exact M.valid_believe_imp_know_believe a φ
  | strongNegIntro a φ => exact M.valid_not_believe_imp_know_not_believe a φ
  | mp _ _ ih₁ ih₂ => exact fun X hX => ih₁ X hX (ih₂ X hX)
  | necKnow _ _ ih => exact fun _ _ Y hY _ => ih Y hY
  | necBelieve a _ ih =>
    exact fun _ _ Y hYa _ => ih Y (M.beliefFacets_subset_facets a hYa)

/-- Soundness of $\mathsf{FULL}$ with respect to node-covering simplicial belief models:
every theorem of $\mathsf{FULL}$ is valid in every node-covering `SimplicialBeliefModel`. -/
theorem FullTheorem.valid_simplicialBeliefModel_of_isNodeCovering {Ag P N : Type*}
    {φ : Formula Ag P} (h : FullTheorem φ) (M : SimplicialBeliefModel Ag P N)
    (hCov : M.IsNodeCovering) : M.Valid φ :=
  h.valid_simplicialBeliefModel M hCov.isPerspectiveSerial

/-- Strong soundness of $\vdash_{\mathsf{FULL}}$ for relational belief models: if
$\Gamma \vdash_{\mathsf{FULL}} \varphi$ and $\mathcal{N}, w \models \psi$ for every
$\psi \in \Gamma$, then $\mathcal{N}, w \models \varphi$. -/
theorem FullDerivable.satisfies_relationalBeliefModel {Ag P W : Type*}
    {Γ : Set (Formula Ag P)} {φ : Formula Ag P}
    (h : FullDerivable Γ φ) (N : RelationalBeliefModel Ag P W) {w : W}
    (hw : ∀ ψ ∈ Γ, N.Satisfies w ψ) : N.Satisfies w φ := by
  induction h with
  | thm hT => exact hT.valid_relationalBeliefModel N w
  | hyp hMem => exact hw _ hMem
  | mp _ _ ih₁ ih₂ => exact ih₁ ih₂

/-- Strong soundness of $\vdash_{\mathsf{FULL}}$ for perspective-serial simplicial belief models:
if $\Gamma \vdash_{\mathsf{FULL}} \varphi$, $X \in \mathcal{F}(S)$, and
$\mathcal{M}, X \models \psi$ for all $\psi \in \Gamma$, then $\mathcal{M}, X \models \varphi$. -/
theorem FullDerivable.satisfies_simplicialBeliefModel {Ag P N : Type*}
    {Γ : Set (Formula Ag P)} {φ : Formula Ag P}
    (h : FullDerivable Γ φ) (M : SimplicialBeliefModel Ag P N)
    (hSer : M.IsPerspectiveSerial) {X : Set N} (hX : X ∈ M.facets)
    (hΓ : ∀ ψ ∈ Γ, M.Satisfies X ψ) : M.Satisfies X φ := by
  induction h with
  | thm hT => exact hT.valid_simplicialBeliefModel M hSer X hX
  | hyp hMem => exact hΓ _ hMem
  | mp _ _ ih₁ ih₂ => exact ih₁ ih₂

/-- Strong soundness of $\vdash_{\mathsf{FULL}}$ for node-covering simplicial belief models:
if $\Gamma \vdash_{\mathsf{FULL}} \varphi$, $X \in \mathcal{F}(S)$, and
$\mathcal{M}, X \models \psi$ for all $\psi \in \Gamma$, then $\mathcal{M}, X \models \varphi$. -/
theorem FullDerivable.satisfies_simplicialBeliefModel_of_isNodeCovering {Ag P N : Type*}
    {Γ : Set (Formula Ag P)} {φ : Formula Ag P}
    (h : FullDerivable Γ φ) (M : SimplicialBeliefModel Ag P N)
    (hCov : M.IsNodeCovering) {X : Set N} (hX : X ∈ M.facets)
    (hΓ : ∀ ψ ∈ Γ, M.Satisfies X ψ) : M.Satisfies X φ :=
  h.satisfies_simplicialBeliefModel M hCov.isPerspectiveSerial hX hΓ

/-- A one-world relational belief model over `Unit` in which every epistemic and doxastic relation
is universal (`Set.univ`) and every atomic valuation is empty. -/
def unitRelationalBeliefModel (Ag P : Type*) : RelationalBeliefModel Ag P Unit where
  nonempty_world := ⟨()⟩
  rel _ := Set.univ
  isIntrospective _ := ⟨SetRel.isRefl_univ, SetRel.isSymm_univ, SetRel.isTrans_univ⟩
  bel _ := Set.univ
  bel_sub_rel _ := Set.Subset.rfl
  bel_serial _ _ := ⟨(), trivial⟩
  bel_const _ _ _ _ := rfl
  val _ := ∅

/-- Falsity $\bot$ is not a theorem of $\mathsf{FULL}$. -/
theorem not_fullTheorem_bot (Ag P : Type*) : ¬ FullTheorem (.bot : Formula Ag P) :=
  fun h => h.valid_relationalBeliefModel (unitRelationalBeliefModel Ag P) ()

/-! ### Section 3: Maximal $\mathsf{FULL}$-Consistent Sets and Lindenbaum's Lemma -/

/-- A set of formulas $\Gamma \subseteq \mathcal{L}_{KB}(Ag)$ is $\mathsf{FULL}$-consistent if
$\Gamma \nvdash_{\mathsf{FULL}} \bot$. -/
def IsFullConsistent {Ag P : Type*} (Γ : Set (Formula Ag P)) : Prop :=
  ¬ FullDerivable Γ .bot

/-- Definitional expansion of `IsFullConsistent`. -/
theorem isFullConsistent_def {Ag P : Type*} (Γ : Set (Formula Ag P)) :
    IsFullConsistent Γ = ¬ FullDerivable Γ .bot := rfl

/-- Characterization of `IsFullConsistent`. -/
@[simp, grind =]
theorem isFullConsistent_iff {Ag P : Type*} {Γ : Set (Formula Ag P)} :
    IsFullConsistent Γ ↔ ¬ FullDerivable Γ .bot := Iff.rfl

/-- The empty set of formulas $\emptyset$ is $\mathsf{FULL}$-consistent. -/
theorem empty_isFullConsistent (Ag P : Type*) :
    IsFullConsistent (∅ : Set (Formula Ag P)) :=
  fun h => not_fullTheorem_bot Ag P ((fullDerivable_empty_iff .bot).1 h)

/-- Any subset of a $\mathsf{FULL}$-consistent set is $\mathsf{FULL}$-consistent. -/
theorem IsFullConsistent.of_subset {Ag P : Type*} {Γ Δ : Set (Formula Ag P)}
    (hΔ : IsFullConsistent Δ) (hSub : Γ ⊆ Δ) : IsFullConsistent Γ :=
  fun h => hΔ (h.mono hSub)

/-- Adjoining $\neg \varphi$ to $\Gamma$ preserves $\mathsf{FULL}$-consistency if and only if
$\Gamma \nvdash_{\mathsf{FULL}} \varphi$. -/
theorem isFullConsistent_insert_neg_iff {Ag P : Type*}
    {Γ : Set (Formula Ag P)} {φ : Formula Ag P} :
    IsFullConsistent (insert φ.neg Γ) ↔ ¬ FullDerivable Γ φ := by
  refine ⟨fun hCons hDer => ?_, fun hNotDer hBot => hNotDer (.of_insert_neg hBot)⟩
  exact hCons (.mp (.hyp (Set.mem_insert φ.neg Γ)) (hDer.mono (Set.subset_insert φ.neg Γ)))

/-- Adjoining $\varphi$ to $\Gamma$ preserves $\mathsf{FULL}$-consistency if and only if
$\Gamma \nvdash_{\mathsf{FULL}} \neg \varphi$. -/
theorem isFullConsistent_insert_iff {Ag P : Type*}
    {Γ : Set (Formula Ag P)} {φ : Formula Ag P} :
    IsFullConsistent (insert φ Γ) ↔ ¬ FullDerivable Γ φ.neg := by
  refine ⟨fun hCons hDer => ?_, fun hNotDer hBot => hNotDer (.of_insert hBot)⟩
  exact hCons (.mp (hDer.mono (Set.subset_insert φ Γ)) (.hyp (Set.mem_insert φ Γ)))

/-- A set of formulas $w \subseteq \mathcal{L}_{KB}(Ag)$ is maximal $\mathsf{FULL}$-consistent if
it is $\mathsf{FULL}$-consistent and no proper superset of $w$ is $\mathsf{FULL}$-consistent. -/
def IsMaxFullConsistent {Ag P : Type*} (w : Set (Formula Ag P)) : Prop :=
  IsFullConsistent w ∧ ∀ ⦃Γ : Set (Formula Ag P)⦄, w ⊆ Γ → IsFullConsistent Γ → Γ = w

/-- Definitional expansion of `IsMaxFullConsistent`. -/
theorem isMaxFullConsistent_def {Ag P : Type*} (w : Set (Formula Ag P)) :
    IsMaxFullConsistent w =
      (IsFullConsistent w ∧
        ∀ ⦃Γ : Set (Formula Ag P)⦄, w ⊆ Γ → IsFullConsistent Γ → Γ = w) := rfl

/-- Characterization of `IsMaxFullConsistent`. -/
@[simp, grind =]
theorem isMaxFullConsistent_iff {Ag P : Type*} {w : Set (Formula Ag P)} :
    IsMaxFullConsistent w ↔
      IsFullConsistent w ∧ ∀ ⦃Γ : Set (Formula Ag P)⦄, w ⊆ Γ → IsFullConsistent Γ → Γ = w :=
  Iff.rfl

/-- Any finite subset of the union of a nonempty chain of sets under inclusion is contained in
a single member of the chain. -/
private theorem exists_mem_chain_superset_finset {α : Type*} {c : Set (Set α)}
    (hc : IsChain (· ⊆ ·) c) (hne : c.Nonempty) (Δ : Finset α)
    (hSub : (Δ : Set α) ⊆ ⋃₀ c) : ∃ s ∈ c, (Δ : Set α) ⊆ s := by
  classical
  induction Δ using Finset.induction_on with
  | empty =>
    obtain ⟨s, hs⟩ := hne
    exact ⟨s, hs, by simp⟩
  | insert a Δ _ ih =>
    rw [Finset.coe_insert, Set.insert_subset_iff] at hSub
    obtain ⟨⟨s₁, hs₁, ha₁⟩, hΔ⟩ := hSub
    obtain ⟨s₂, hs₂, hΔ₂⟩ := ih hΔ
    rcases hc.total hs₁ hs₂ with h₁₂ | h₂₁
    · exact ⟨s₂, hs₂, by rw [Finset.coe_insert]; exact Set.insert_subset (h₁₂ ha₁) hΔ₂⟩
    · exact ⟨s₁, hs₁, by rw [Finset.coe_insert]; exact Set.insert_subset ha₁ (hΔ₂.trans h₂₁)⟩

/-- Lindenbaum's Lemma for $\mathsf{FULL}$: every $\mathsf{FULL}$-consistent set of formulas
$\Gamma$ can be extended to a maximal $\mathsf{FULL}$-consistent set $w \supseteq \Gamma$. -/
theorem exists_isMaxFullConsistent_subset {Ag P : Type*} {Γ : Set (Formula Ag P)}
    (hΓ : IsFullConsistent Γ) :
    ∃ w : Set (Formula Ag P), Γ ⊆ w ∧ IsMaxFullConsistent w := by
  have hZorn := zorn_subset_nonempty {Δ : Set (Formula Ag P) | IsFullConsistent Δ} ?_ Γ hΓ
  · rcases hZorn with ⟨w, hΓw, hwCons, hwMax⟩
    exact ⟨w, hΓw, hwCons, fun Δ hSub hΔ => Set.Subset.antisymm (hwMax hΔ hSub) hSub⟩
  · intro c hcS hcChain hne
    refine ⟨⋃₀ c, ?_, fun s hs => Set.subset_sUnion_of_mem hs⟩
    intro hBot
    obtain ⟨Δ, hΔSub, hΔBot⟩ := fullDerivable_iff_exists_finset.1 hBot
    obtain ⟨s, hs, hΔs⟩ := exists_mem_chain_superset_finset hcChain hne Δ hΔSub
    exact hcS hs (hΔBot.mono hΔs)

namespace IsMaxFullConsistent

variable {Ag P : Type*} {w : Set (Formula Ag P)}

/-- Every maximal $\mathsf{FULL}$-consistent set is $\mathsf{FULL}$-consistent. -/
theorem isFullConsistent (hw : IsMaxFullConsistent w) : IsFullConsistent w := hw.1

/-- Any $\mathsf{FULL}$-consistent superset of a maximal $\mathsf{FULL}$-consistent set $w$ equals
$w$. -/
theorem eq_of_subset (hw : IsMaxFullConsistent w) {Γ : Set (Formula Ag P)}
    (hSub : w ⊆ Γ) (hΓ : IsFullConsistent Γ) : Γ = w :=
  hw.2 hSub hΓ

/-- If adjoining $\varphi$ to a maximal $\mathsf{FULL}$-consistent set $w$ yields a
$\mathsf{FULL}$-consistent set, then $\varphi \in w$. -/
theorem mem_of_insert_isFullConsistent (hw : IsMaxFullConsistent w) {φ : Formula Ag P}
    (h : IsFullConsistent (insert φ w)) : φ ∈ w := by
  have hEq := hw.eq_of_subset (Set.subset_insert φ w) h
  rw [← hEq]
  exact Set.mem_insert φ w

/-- A maximal $\mathsf{FULL}$-consistent set is deductively closed:
$\varphi \in w \iff w \vdash_{\mathsf{FULL}} \varphi$. -/
theorem mem_iff_fullDerivable (hw : IsMaxFullConsistent w) {φ : Formula Ag P} :
    φ ∈ w ↔ FullDerivable w φ := by
  refine ⟨FullDerivable.hyp, fun hDer => hw.mem_of_insert_isFullConsistent ?_⟩
  rw [isFullConsistent_insert_iff]
  intro hNeg
  exact hw.1 (.mp hNeg hDer)

/-- Every theorem of $\mathsf{FULL}$ belongs to every maximal $\mathsf{FULL}$-consistent set. -/
theorem mem_of_fullTheorem (hw : IsMaxFullConsistent w) {φ : Formula Ag P}
    (h : FullTheorem φ) : φ ∈ w :=
  hw.mem_iff_fullDerivable.2 (.thm h)

/-- Closure of a maximal $\mathsf{FULL}$-consistent set under modus ponens. -/
theorem mp (hw : IsMaxFullConsistent w) {φ ψ : Formula Ag P}
    (h₁ : .imp φ ψ ∈ w) (h₂ : φ ∈ w) : ψ ∈ w :=
  hw.mem_iff_fullDerivable.2 (.mp (.hyp h₁) (.hyp h₂))

/-- Falsity $\bot$ does not belong to any maximal $\mathsf{FULL}$-consistent set. -/
theorem bot_not_mem (hw : IsMaxFullConsistent w) : .bot ∉ w :=
  fun h => hw.1 (.hyp h)

/-- Negation completeness of a maximal $\mathsf{FULL}$-consistent set:
$\neg \varphi \in w \iff \varphi \notin w$. -/
theorem neg_mem_iff (hw : IsMaxFullConsistent w) {φ : Formula Ag P} :
    φ.neg ∈ w ↔ φ ∉ w := by
  refine ⟨fun hNeg hφ => hw.bot_not_mem (hw.mp hNeg hφ), fun hNotMem => ?_⟩
  apply hw.mem_of_insert_isFullConsistent
  rw [isFullConsistent_insert_neg_iff, ← hw.mem_iff_fullDerivable]
  exact hNotMem

/-- For every formula $\varphi$ and maximal $\mathsf{FULL}$-consistent set $w$, either
$\varphi \in w$ or $\neg \varphi \in w$. -/
theorem mem_or_neg_mem (hw : IsMaxFullConsistent w) (φ : Formula Ag P) :
    φ ∈ w ∨ φ.neg ∈ w := by
  by_cases h : φ ∈ w
  · exact Or.inl h
  · exact Or.inr (hw.neg_mem_iff.2 h)

/-- Implication in a maximal $\mathsf{FULL}$-consistent set:
$(\varphi \to \psi) \in w \iff (\varphi \in w \implies \psi \in w)$. -/
theorem imp_mem_iff (hw : IsMaxFullConsistent w) {φ ψ : Formula Ag P} :
    .imp φ ψ ∈ w ↔ (φ ∈ w → ψ ∈ w) := by
  refine ⟨hw.mp, fun hImp => ?_⟩
  rw [hw.mem_iff_fullDerivable, ← fullDerivable_insert_iff]
  by_cases hφ : φ ∈ w
  · rw [Set.insert_eq_of_mem hφ]
    exact .hyp (hImp hφ)
  · have hNeg : φ.neg ∈ w := hw.neg_mem_iff.2 hφ
    exact .mp (.thm (.ex_falso ψ))
      (.mp (.hyp (Set.mem_insert_of_mem φ hNeg)) (.hyp (Set.mem_insert φ w)))

end IsMaxFullConsistent

end Papers.arxiv_2512_14647
