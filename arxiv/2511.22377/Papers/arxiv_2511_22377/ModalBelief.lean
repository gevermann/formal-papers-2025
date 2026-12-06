module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tommaso Flaminio, Lluis Godo, Giuliano
   Rosella, "Conditionals Based on Selection Functions, Modal Operators and Probabilities",
   arXiv:2511.22377 (v1), https://arxiv.org/abs/2511.22377, DOI:
   https://doi.org/10.4204/EPTCS.437.14. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Logic.NonClassical.ModalAlgebra
public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2511_22377.BooleanProb
public import Papers.arxiv_2511_22377.SelectionConditional

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Antecedent-Indexed Modal Operators, Imaged Belief Functions, and Conditional Probabilities

This module formalizes the modal-algebraic and Dempster–Shafer probabilistic theory of selection
function-based conditionals over finite Boolean algebras under standard Lean axioms, developing:

1. **Antecedent-indexed Kripke accessibility relations and normal modalities**: for each selection
   function `f : SelectionFunction A` and antecedent `a : A`, the accessibility relation
   `accessRel f a` (`α R_a^f β ↔ β.1 ≤ f a α`), deterministic/functional relations
   `IsFunctionalRel`, the induced normal necessity operator `boxOp f a`, its identification with the
   fixed-antecedent conditional `selCond f a`, the dual possibility operator `diamondOp f a` and its
   non-disjointness characterization `β.1 ≤ diamondOp f a b ↔ f a β ⊓ b ≠ ⊥`, and the canonical
   `ModalAlgebra` instance on `IndexedModalCarrier f a` together with its modal isomorphism onto the
   full Kripke complex algebra `KripkeFrame.ComplexAlgebra (accessRel f a)`.
2. **Modal collapse and singleton selection**: both the world-level equivalence
   `(BooleanAlgebra.atomsBelow (f a α)).card = 1 ↔ ∀ x, α.1 ≤ boxOp f a x ↔ α.1 ≤ diamondOp f a x`
   and the global frame-level equivalence
   `(∀ α, (BooleanAlgebra.atomsBelow (f a α)).card = 1) ↔ ∀ x, boxOp f a x = diamondOp f a x`.
3. **Imaged mass distributions and canonical Dempster–Shafer belief functions**: for any Boolean
   probability measure `P : A → ℝ` (`MeasureTheory.IsBooleanProbMeasure P`) and antecedent
   `a : A`, the imaged Dempster–Shafer mass distribution
   `imagedMass f P a b = ∑_{α : f a α = b} P α.1`, fiberwise normalization on `univFinset A`, the
   induced belief function `imagedBelief f P a = beliefOfMass (imagedMass f P a)`, binary
   superadditivity, total monotonicity of all finite orders (`imagedBelief_inclusionExclusion_le`,
   `prob_selCond_inclusionExclusion_le`), canonical `MeasureTheory.IsBeliefFunction` bridges
   (`isBeliefFunction_imagedBelief_iff`, `isBeliefFunction_prob_selCond_iff`,
   `isBeliefFunction_prob_boxOp_iff`, `isBeliefFunction_prob_selCond_iff_forall_ne_bot`,
   `isBeliefFunction_prob_selCond_of_isNormalSelection`,
   `isBeliefFunction_prob_boxOp_of_isNormalSelection`,
   `not_isBeliefFunction_prob_selCond_bot_of_isEmptySelection`), and the characterization
   `P (selCond f a b) = P (boxOp f a b) = Bel_a(b)`.
4. **Probability characterization of conditionals**: for any positive Boolean probability `P` and
   antecedent `a : A`, the four-way equivalence between
   `MeasureTheory.IsBooleanProbMeasure (fun b ↦ P (selCond f a b))`,
   `∀ α, (BooleanAlgebra.atomsBelow (f a α)).card = 1`, `IsFunctionalRel (accessRel f a)`, and
   `∀ x, boxOp f a x = diamondOp f a x`, together with Stalnaker corollaries, sharpness of the
   positivity hypothesis on `Set Bool`, and three-world benchmarks on `Set (Fin 3)` (witnessing
   both `MeasureTheory.IsBeliefFunction` and `MeasureTheory.IsBooleanProbMeasure` for Stalnaker
   conditionals and strict `MeasureTheory.IsBeliefFunction` failure of additivity for Lewis
   counterfactuals).

## Main declarations

- `Papers.arxiv_2511_22377.accessRel`, `Papers.arxiv_2511_22377.IsFunctionalRel`,
  `Papers.arxiv_2511_22377.isFunctionalRel_accessRel_iff`,
  `Papers.arxiv_2511_22377.isFunctionalRel_accessRel_iff_isAtom`: antecedent-indexed Kripke
  accessibility relation `R_a^f` and functional-relation characterizations.
- `Papers.arxiv_2511_22377.boxOp`, `Papers.arxiv_2511_22377.boxOp_eq_selCond`,
  `Papers.arxiv_2511_22377.diamondOp`, `Papers.arxiv_2511_22377.atom_le_diamondOp_iff`,
  `Papers.arxiv_2511_22377.IndexedModalCarrier`,
  `Papers.arxiv_2511_22377.instModalAlgebraIndexedModalCarrier`,
  `Papers.arxiv_2511_22377.indexedModalComplexEquiv`: antecedent-indexed necessity and possibility
  operators, equality with `selCond`, `ModalAlgebra` instance, and Kripke complex-algebra
  isomorphism.
- `Papers.arxiv_2511_22377.card_atomsBelow_eq_one_iff_forall_atom_boxOp_iff_diamondOp`,
  `Papers.arxiv_2511_22377.forall_card_atomsBelow_eq_one_iff_forall_boxOp_eq_diamondOp`:
  pointwise and global modal collapse characterizations of singleton selection.
- `Papers.arxiv_2511_22377.prob_selCond_eq_sum_atoms`,
  `Papers.arxiv_2511_22377.prob_selCond_eq_prob_boxOp`,
  `Papers.arxiv_2511_22377.imagedMass`, `Papers.arxiv_2511_22377.isMassDistribution_imagedMass`,
  `Papers.arxiv_2511_22377.imagedBelief`,
  `Papers.arxiv_2511_22377.imagedBelief_eq_sum_atoms_le`,
  `Papers.arxiv_2511_22377.imagedBelief_inclusionExclusion_le`,
  `Papers.arxiv_2511_22377.prob_selCond_inclusionExclusion_le`,
  `Papers.arxiv_2511_22377.isBeliefFunction_imagedBelief_iff`,
  `Papers.arxiv_2511_22377.isBeliefFunction_prob_selCond_iff`,
  `Papers.arxiv_2511_22377.isBeliefFunction_prob_boxOp_iff`,
  `Papers.arxiv_2511_22377.isBeliefFunction_prob_selCond_iff_forall_ne_bot`,
  `Papers.arxiv_2511_22377.isBeliefFunction_prob_selCond_of_isNormalSelection`,
  `Papers.arxiv_2511_22377.isBeliefFunction_prob_boxOp_of_isNormalSelection`,
  `Papers.arxiv_2511_22377.not_isBeliefFunction_prob_selCond_bot_of_isEmptySelection`,
  `Papers.arxiv_2511_22377.fact5_characterization`,
  `Papers.arxiv_2511_22377.fact5_characterization_fun`: imaged mass distribution, imaged belief
  function, total monotonicity and canonical `MeasureTheory.IsBeliefFunction` bridges, and
  identification of `P(a ⊳_f ·)` with `P(□_a^f ·)` and `Bel_a(·)`.
- `Papers.arxiv_2511_22377.isBooleanProbMeasure_prob_selCond_of_forall_card_eq_one`,
  `Papers.arxiv_2511_22377.isBooleanProbMeasure_prob_selCond_iff_forall_card_eq_one`,
  `Papers.arxiv_2511_22377.isBooleanProbMeasure_prob_selCond_iff_isFunctionalRel`,
  `Papers.arxiv_2511_22377.isBooleanProbMeasure_prob_selCond_iff_forall_boxOp_eq_diamondOp`,
  `Papers.arxiv_2511_22377.prop1_prob_selCond_tfae`,
  `Papers.arxiv_2511_22377.prop1_prob_selCond_equivalences`,
  `Papers.arxiv_2511_22377.isBooleanProbMeasure_prob_selCond_of_unique_of_normal`,
  `Papers.arxiv_2511_22377.isBooleanProbMeasure_prob_selCond_of_stalnaker_of_normal`,
  `Papers.arxiv_2511_22377.not_isBooleanProbMeasure_prob_selCond_bot_of_isEmptySelection`,
  `Papers.arxiv_2511_22377.forall_ne_bot_isBooleanProbMeasure_prob_selCond_iff_isUniqueSelection`,
  `Papers.arxiv_2511_22377.positivity_sharpness_prop1_setBool`,
  `Papers.arxiv_2511_22377.stalnakerWitnessFin3_modal_prob_benchmark`,
  `Papers.arxiv_2511_22377.counterfactualNotUniqueWitnessFin3_strict_belief_benchmark`:
  four-way equivalence for additivity of `P(a ⊳_f ·)`, Stalnaker corollaries, positivity sharpness
  witness, and three-world benchmarks.

## Source correspondence

Corresponds to Section 3 ("Modalities and Probabilities", lines 231–331) of `arXiv:2511.22377v1`
(`tark25.tex`):

- Antecedent-indexed relation `R_a^f` and necessity `□_a^f` (lines 234–243): `accessRel`, `boxOp`,
  `atom_le_boxOp_iff`, `atom_le_boxOp_iff_le`, `boxOp_top`, `boxOp_inf`, `boxOp_compl_sup_le`,
  `boxOp_himp_le`.
- Fact 2 (`tark25.tex:244–250`): `atom_le_selCond_iff_atom_le_boxOp`, `boxOp_eq_selCond`,
  `boxOp_fun_eq_selCond`, `IndexedModalCarrier`, `instModalAlgebraIndexedModalCarrier`,
  `indexedModalComplexEquiv`.
- Dual possibility `◇_a^f` (`tark25.tex:251–254`): `diamondOp`, `atom_le_diamondOp_iff`,
  `atom_le_diamondOp_iff_exists_accessRel`, `diamondOp_eq_sup_filter`.
- Fact 3 (`tark25.tex:256–264`, where `α` in `|f(a, α)| = 1` is universally quantified
  over `at(A)` as stated in the proof on `tark25.tex:263`): `IsFunctionalRel`,
  `isFunctionalRel_accessRel_iff`, `card_atomsBelow_eq_one_iff_forall_atom_boxOp_iff_diamondOp`,
  `forall_card_atomsBelow_eq_one_iff_forall_boxOp_eq_diamondOp`.
- Atomic probability expansion and Fact 4 (`tark25.tex:267–277`):
  `prob_selCond_eq_sum_atoms`, `prob_selCond_eq_prob_boxOp`, `prob_selCond_fun_eq_prob_boxOp`.
- Belief function induced by conditional in Eq. (2) (`tark25.tex:279–283`):
  `imagedBelief_inclusionExclusion_le`, `prob_selCond_inclusionExclusion_le`,
  `isBeliefFunction_imagedBelief_iff`, `isBeliefFunction_prob_selCond_iff`,
  `isBeliefFunction_prob_boxOp_iff`, `isBeliefFunction_prob_selCond_iff_forall_ne_bot`,
  `isBeliefFunction_prob_selCond_of_isNormalSelection`,
  `isBeliefFunction_prob_boxOp_of_isNormalSelection`,
  `not_isBeliefFunction_prob_selCond_bot_of_isEmptySelection`.
- Imaged mass `m_a`, Eq. (4), and Fact 5 (`tark25.tex:294–308`; note Eq. (3) at
  `tark25.tex:290` is formalized in `BooleanProb.lean`):
  `imagedMass`, `sum_imagedMass_eq_sum_atoms`, `isMassDistribution_imagedMass`, `imagedBelief`,
  `imagedBelief_eq_sum_atoms_le`, `imagedBelief_superadditive`, `prob_selCond_eq_imagedBelief`,
  `prob_boxOp_eq_imagedBelief`, `fact5_characterization`, `fact5_characterization_fun`.
- Stalnaker discussion and Proposition 1 (`tark25.tex:311–330`):
  `isBooleanProbMeasure_prob_selCond_of_forall_card_eq_one`,
  `isBooleanProbMeasure_prob_selCond_iff_forall_card_eq_one`,
  `isBooleanProbMeasure_prob_selCond_iff_isFunctionalRel`,
  `isBooleanProbMeasure_prob_selCond_iff_forall_boxOp_eq_diamondOp`, `prop1_prob_selCond_tfae`,
  `prop1_prob_selCond_equivalences`, `isBooleanProbMeasure_prob_selCond_of_unique_of_normal`,
  `isBooleanProbMeasure_prob_selCond_of_stalnaker_of_normal`,
  `not_isBooleanProbMeasure_prob_selCond_bot_of_isEmptySelection`,
  `forall_ne_bot_isBooleanProbMeasure_prob_selCond_iff_isUniqueSelection`,
  `positivity_sharpness_prop1_setBool`, `stalnakerWitnessFin3_modal_prob_benchmark`,
  `counterfactualNotUniqueWitnessFin3_strict_belief_benchmark`.

## Formalization Notes

1. **Eq. (2) and mass normalization `m(⊥) = 0` (`tark25.tex:280–283, 288`)**: Canonical
   `MeasureTheory.IsBeliefFunction` requires `Bel(⊥) = 0`, which holds for `P(a ⊳_f ·)` iff
   `imagedMass f P a ⊥ = 0` (`isBeliefFunction_prob_selCond_iff`). Under `IsNormalSelection f`
   this holds for every `a ≠ ⊥` (`isBeliefFunction_prob_selCond_of_isNormalSelection`), whereas
   at `a = ⊥` under `IsEmptySelection f` it fails (`P(⊥ ⊳_f ⊥) = 1 ≠ 0`,
   `not_isBeliefFunction_prob_selCond_bot_of_isEmptySelection`), while total monotonicity of all
   finite orders holds unconditionally for every `a : A` (`prob_selCond_inclusionExclusion_le`).
2. **Quantification in Fact 3 (`tark25.tex:259`) and Proposition 1(ii) (`tark25.tex:318`)**:
   `|f(a, α)| = 1` is universally quantified over `α ∈ at(A)`, matching the proof at
   `tark25.tex:263`.
3. **Global uniqueness remark (`tark25.tex:330`)**: Recovering `IsUniqueSelection f` (which
   constrains `a = ⊥`) from `P(a ⊳_f ·)` being a probability measure on `a ≠ ⊥` requires
   `IsEmptySelection f` and `IsNormalSelection f`
   (`forall_ne_bot_isBooleanProbMeasure_prob_selCond_iff_isUniqueSelection`).
-/

public section

namespace Papers.arxiv_2511_22377

/-! ### Antecedent-indexed accessibility relations and functional relations -/

section AccessibilityRelation

/-- Antecedent-indexed Kripke accessibility relation `R_a^f` on `Atom A` induced by a selection
function `f : SelectionFunction A` and an antecedent `a : A`: world `β` is accessible from `α` iff
`β.1 ≤ f a α`. -/
def accessRel {A : Type*} [BooleanAlgebra A] (f : SelectionFunction A) (a : A)
    (α β : Atom A) : Prop := β.1 ≤ f a α

lemma accessRel_def {A : Type*} [BooleanAlgebra A] (f : SelectionFunction A) (a : A)
    (α β : Atom A) : accessRel f a α β = (β.1 ≤ f a α) := by rfl

@[simp, grind =] theorem accessRel_iff {A : Type*} [BooleanAlgebra A] (f : SelectionFunction A)
    (a : A) (α β : Atom A) : accessRel f a α β ↔ β.1 ≤ f a α := by rfl

/-- Over a finite Boolean algebra, `β ∈ BooleanAlgebra.atomsBelow (f a α)` holds iff
`accessRel f a α β`. -/
theorem mem_atomsBelow_iff_accessRel {A : Type*} [BooleanAlgebra A] [Finite A]
    (f : SelectionFunction A) (a : A) (α β : Atom A) :
    β ∈ BooleanAlgebra.atomsBelow (f a α) ↔ accessRel f a α β := by
  rw [BooleanAlgebra.mem_atomsBelow, accessRel_iff]

/-- A binary relation `R : X → X → Prop` is functional (total and deterministic, i.e., the graph of
a function `X → X`) if every `x : X` admits a unique `y : X` satisfying `R x y`. -/
def IsFunctionalRel {X : Type*} (R : X → X → Prop) : Prop := ∀ x : X, ∃! y : X, R x y

lemma isFunctionalRel_def {X : Type*} (R : X → X → Prop) :
    IsFunctionalRel R = (∀ x : X, ∃! y : X, R x y) := by rfl

@[simp, grind =] theorem isFunctionalRel_iff {X : Type*} {R : X → X → Prop} :
    IsFunctionalRel R ↔ ∀ x : X, ∃! y : X, R x y := by rfl

/-- A binary relation `R : X → X → Prop` satisfies `IsFunctionalRel R` if and only if `R` is the
graph `fun x y ↦ y = g x` of some function `g : X → X`. -/
theorem isFunctionalRel_iff_exists_fun {X : Type*} {R : X → X → Prop} :
    IsFunctionalRel R ↔ ∃ g : X → X, ∀ x y : X, R x y ↔ y = g x := by
  refine ⟨fun h ↦ ⟨fun x ↦ (h x).exists.choose, fun x y ↦ ?_⟩, fun ⟨g, hg⟩ x ↦ ?_⟩
  · exact ⟨fun hxy ↦ (h x).unique hxy (h x).exists.choose_spec,
      fun hy ↦ hy ▸ (h x).exists.choose_spec⟩
  · exact ⟨g x, (hg x (g x)).mpr rfl, fun y hy ↦ (hg x y).mp hy⟩

/-- Pointwise functional accessibility at an atom `α` holds iff `f a α` dominates exactly one
atom. -/
theorem existsUnique_accessRel_iff_card_atomsBelow_eq_one {A : Type*} [BooleanAlgebra A] [Finite A]
    (f : SelectionFunction A) (a : A) (α : Atom A) :
    (∃! β : Atom A, accessRel f a α β) ↔ (BooleanAlgebra.atomsBelow (f a α)).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨fun ⟨β, hβ, huniq⟩ ↦ ⟨β, ?_⟩, fun ⟨β, hβ⟩ ↦ ⟨β, ?_, fun γ hγ ↦ ?_⟩⟩
  · ext γ
    rw [BooleanAlgebra.mem_atomsBelow, Finset.mem_singleton, ← accessRel_iff]
    exact ⟨huniq γ, fun h ↦ h ▸ hβ⟩
  · exact BooleanAlgebra.mem_atomsBelow.mp (hβ ▸ Finset.mem_singleton_self β)
  · exact Finset.mem_singleton.mp (hβ ▸ BooleanAlgebra.mem_atomsBelow.mpr hγ)

/-- Pointwise functional accessibility at an atom `α` holds iff `IsAtom (f a α)`. -/
theorem existsUnique_accessRel_iff_isAtom {A : Type*} [BooleanAlgebra A] [Finite A]
    (f : SelectionFunction A) (a : A) (α : Atom A) :
    (∃! β : Atom A, accessRel f a α β) ↔ IsAtom (f a α) := by
  rw [existsUnique_accessRel_iff_card_atomsBelow_eq_one, card_atomsBelow_eq_one_iff]

/-- Over a finite Boolean algebra, `accessRel f a` is a functional relation on `Atom A` iff every
selected element `f a α` has atom count `(BooleanAlgebra.atomsBelow (f a α)).card = 1`. -/
theorem isFunctionalRel_accessRel_iff {A : Type*} [BooleanAlgebra A] [Finite A]
    (f : SelectionFunction A) (a : A) :
    IsFunctionalRel (accessRel f a) ↔
      ∀ α : Atom A, (BooleanAlgebra.atomsBelow (f a α)).card = 1 := by
  simp_rw [isFunctionalRel_iff, existsUnique_accessRel_iff_card_atomsBelow_eq_one]

/-- Over a finite Boolean algebra, `accessRel f a` is a functional relation on `Atom A` iff every
selected element `f a α` is an atom of `A`. -/
theorem isFunctionalRel_accessRel_iff_isAtom {A : Type*} [BooleanAlgebra A] [Finite A]
    (f : SelectionFunction A) (a : A) :
    IsFunctionalRel (accessRel f a) ↔ ∀ α : Atom A, IsAtom (f a α) := by
  simp_rw [isFunctionalRel_accessRel_iff, card_atomsBelow_eq_one_iff]

end AccessibilityRelation

/-! ### Antecedent-indexed necessity `boxOp`, identification with `selCond`, and `diamondOp` -/

section ModalOperators

variable {A : Type*} [BooleanAlgebra A] [Finite A]

/-- The antecedent-indexed necessity operator `□_a^f : A → A` associated with the accessibility
relation `accessRel f a` on a finite Boolean algebra `A`, defined as the supremum of all atoms `α`
whose accessible worlds `β` all lie below `b`. -/
noncomputable def boxOp (f : SelectionFunction A) (a b : A) : A := by
  classical
  exact ((BooleanAlgebra.atomsBelow (⊤ : A)).filter
    fun α ↦ ∀ β : Atom A, accessRel f a α β → β.1 ≤ b).sup Subtype.val

lemma boxOp_def (f : SelectionFunction A) (a b : A) :
    boxOp f a b =
      (by classical exact ((BooleanAlgebra.atomsBelow (⊤ : A)).filter
        fun α ↦ ∀ β : Atom A, accessRel f a α β → β.1 ≤ b).sup Subtype.val) := by rfl

/-- Relational atom-truth characterization for `boxOp`: an atom `α` lies below `boxOp f a b` iff
every `accessRel f a`-successor `β` of `α` lies below `b`. -/
@[simp, grind =] theorem atom_le_boxOp_iff (f : SelectionFunction A) (a b : A) (α : Atom A) :
    α.1 ≤ boxOp f a b ↔ ∀ β : Atom A, accessRel f a α β → β.1 ≤ b := by
  rw [boxOp_def, ← BooleanAlgebra.mem_atomsBelow, BooleanAlgebra.atomsBelow_sup_coe]
  simp

/-- Algebraic atom-truth characterization for `boxOp`: `α.1 ≤ boxOp f a b` iff `f a α ≤ b`. -/
theorem atom_le_boxOp_iff_le (f : SelectionFunction A) (a b : A) (α : Atom A) :
    α.1 ≤ boxOp f a b ↔ f a α ≤ b := by
  rw [atom_le_boxOp_iff, le_iff_forall_atom_le]; simp only [accessRel_iff]

/-- Atom-membership equivalence for `BooleanAlgebra.atomsBelow (boxOp f a b)`. -/
@[grind =] theorem mem_atomsBelow_boxOp_iff (f : SelectionFunction A) (a b : A) (α : Atom A) :
    α ∈ BooleanAlgebra.atomsBelow (boxOp f a b) ↔ f a α ≤ b := by
  rw [BooleanAlgebra.mem_atomsBelow, atom_le_boxOp_iff_le]

/-- Every atom `α` satisfies `α.1 ≤ selCond f a b` if and only if `α.1 ≤ boxOp f a b`. -/
theorem atom_le_selCond_iff_atom_le_boxOp (f : SelectionFunction A) (a b : A) (α : Atom A) :
    α.1 ≤ selCond f a b ↔ α.1 ≤ boxOp f a b := by
  rw [atom_le_selCond_iff, atom_le_boxOp_iff_le]

/-- Pointwise identification of the necessity operator `boxOp f a b` with the selection
function-based conditional `selCond f a b`. -/
theorem boxOp_eq_selCond (f : SelectionFunction A) (a b : A) : boxOp f a b = selCond f a b := by
  rw [eq_iff_forall_atom_le]; exact fun α ↦ (atom_le_selCond_iff_atom_le_boxOp f a b α).symm

/-- Function-level identification of the unary operators `boxOp f a` and `selCond f a`. -/
theorem boxOp_fun_eq_selCond (f : SelectionFunction A) (a : A) : boxOp f a = selCond f a :=
  funext fun b ↦ boxOp_eq_selCond f a b

/-- Necessity `boxOp f a` preserves the top element: `boxOp f a ⊤ = ⊤`. -/
@[simp, grind =] theorem boxOp_top (f : SelectionFunction A) (a : A) : boxOp f a ⊤ = ⊤ := by
  rw [boxOp_eq_selCond, selCond_top]

/-- Necessity `boxOp f a` distributes over binary meets. -/
@[simp, grind =] theorem boxOp_inf (f : SelectionFunction A) (a b c : A) :
    boxOp f a (b ⊓ c) = boxOp f a b ⊓ boxOp f a c := by
  rw [boxOp_eq_selCond, boxOp_eq_selCond, boxOp_eq_selCond, selCond_inf]

/-- Necessity `boxOp f a` is monotone on `A`. -/
theorem boxOp_mono (f : SelectionFunction A) (a : A) : Monotone (boxOp f a) := by
  rw [boxOp_fun_eq_selCond]; exact selCond_mono f a

/-- Normality in Heyting-implication form: `boxOp f a (b ⇨ c) ≤ boxOp f a b ⇨ boxOp f a c`. -/
theorem boxOp_himp_le (f : SelectionFunction A) (a b c : A) :
    boxOp f a (b ⇨ c) ≤ boxOp f a b ⇨ boxOp f a c := by
  rw [boxOp_eq_selCond, boxOp_eq_selCond, boxOp_eq_selCond]; exact selCond_himp_le f a b c

/-- Normality (modal axiom $\mathrm{K}$) in Boolean material-implication form:
`boxOp f a (bᶜ ⊔ c) ≤ (boxOp f a b)ᶜ ⊔ boxOp f a c`. -/
theorem boxOp_compl_sup_le (f : SelectionFunction A) (a b c : A) :
    boxOp f a (bᶜ ⊔ c) ≤ (boxOp f a b)ᶜ ⊔ boxOp f a c := by
  simpa only [himp_eq, sup_comm] using boxOp_himp_le f a b c

/-- Dual antecedent-indexed possibility operator `◇_a^f x := (□_a^f xᶜ)ᶜ` on a finite Boolean
algebra `A`. -/
noncomputable def diamondOp (f : SelectionFunction A) (a x : A) : A := (boxOp f a (compl x))ᶜ

lemma diamondOp_def (f : SelectionFunction A) (a x : A) :
    diamondOp f a x = (boxOp f a xᶜ)ᶜ := by rfl

/-- De Morgan duality pushing complementation inward past `boxOp`. -/
@[simp, grind =] theorem compl_boxOp (f : SelectionFunction A) (a x : A) :
    (boxOp f a x)ᶜ = diamondOp f a xᶜ := by rw [diamondOp_def, compl_compl]

/-- De Morgan duality pushing complementation inward past `diamondOp`. -/
@[simp, grind =] theorem compl_diamondOp (f : SelectionFunction A) (a x : A) :
    (diamondOp f a x)ᶜ = boxOp f a xᶜ := by rw [diamondOp_def, compl_compl]

/-- Possibility `diamondOp f a` preserves the bottom element: `diamondOp f a ⊥ = ⊥`. -/
@[simp, grind =] theorem diamondOp_bot (f : SelectionFunction A) (a : A) :
    diamondOp f a ⊥ = ⊥ := by rw [diamondOp_def, compl_bot, boxOp_top, compl_top]

/-- Possibility `diamondOp f a` distributes over binary joins. -/
@[simp, grind =] theorem diamondOp_sup (f : SelectionFunction A) (a b c : A) :
    diamondOp f a (b ⊔ c) = diamondOp f a b ⊔ diamondOp f a c := by
  rw [diamondOp_def, compl_sup, boxOp_inf, compl_inf, ← diamondOp_def, ← diamondOp_def]

/-- Possibility `diamondOp f a` is monotone on `A`. -/
theorem diamondOp_mono (f : SelectionFunction A) (a : A) : Monotone (diamondOp f a) := by
  intro b c hbc
  rw [diamondOp_def, diamondOp_def, compl_le_compl_iff_le]
  exact boxOp_mono f a (compl_le_compl hbc)

/-- Algebraic atom-truth characterization for `diamondOp`: `β.1 ≤ diamondOp f a b` iff
`f a β ⊓ b ≠ ⊥`. -/
@[simp, grind =] theorem atom_le_diamondOp_iff (f : SelectionFunction A) (a b : A) (β : Atom A) :
    β.1 ≤ diamondOp f a b ↔ f a β ⊓ b ≠ ⊥ := by
  rw [diamondOp_def, atom_le_compl_iff, atom_le_boxOp_iff_le, le_compl_iff_disjoint_right,
    disjoint_iff]

/-- Relational atom-truth characterization for `diamondOp`: `β.1 ≤ diamondOp f a b` iff some
`accessRel f a`-successor `γ` of `β` lies below `b`. -/
theorem atom_le_diamondOp_iff_exists_accessRel (f : SelectionFunction A) (a b : A) (β : Atom A) :
    β.1 ≤ diamondOp f a b ↔ ∃ γ : Atom A, accessRel f a β γ ∧ γ.1 ≤ b := by
  rw [atom_le_diamondOp_iff, ne_bot_iff_exists_atom_le]; simp only [le_inf_iff, accessRel_iff]

/-- Explicit atomic supremum representation `diamondOp f a b = ⨆ {β | f a β ⊓ b ≠ ⊥} β.1`. -/
theorem diamondOp_eq_sup_filter (f : SelectionFunction A) (a b : A) :
    diamondOp f a b =
      (by classical exact ((BooleanAlgebra.atomsBelow (⊤ : A)).filter
        fun β ↦ f a β ⊓ b ≠ ⊥).sup Subtype.val) := by
  rw [eq_iff_forall_atom_le]; intro β
  rw [atom_le_diamondOp_iff, ← BooleanAlgebra.mem_atomsBelow, BooleanAlgebra.atomsBelow_sup_coe]
  simp

end ModalOperators

/-! ### Antecedent-indexed `ModalAlgebra` wrapper and Kripke complex-algebra isomorphism -/

section IndexedModalAlgebra

/-- Type wrapper equipping a Boolean algebra `A` with the normal modal algebra structure induced by
a selection function `f : SelectionFunction A` at a fixed antecedent `a : A`. -/
@[expose] def IndexedModalCarrier {A : Type*} [BooleanAlgebra A]
    (_f : SelectionFunction A) (_a : A) : Type _ := A

instance instBooleanAlgebraIndexedModalCarrier {A : Type*} [BooleanAlgebra A]
    (f : SelectionFunction A) (a : A) : BooleanAlgebra (IndexedModalCarrier f a) :=
  inferInstanceAs (BooleanAlgebra A)

instance instFiniteIndexedModalCarrier {A : Type*} [BooleanAlgebra A] [Finite A]
    (f : SelectionFunction A) (a : A) : Finite (IndexedModalCarrier f a) :=
  inferInstanceAs (Finite A)

instance instNontrivialIndexedModalCarrier {A : Type*} [BooleanAlgebra A] [Nontrivial A]
    (f : SelectionFunction A) (a : A) : Nontrivial (IndexedModalCarrier f a) :=
  inferInstanceAs (Nontrivial A)

/-- Canonical Boolean order isomorphism identifying `A` with `IndexedModalCarrier f a`. -/
def indexedModalCarrierEquiv {A : Type*} [BooleanAlgebra A]
    (f : SelectionFunction A) (a : A) : A ≃o IndexedModalCarrier f a where
  toFun := fun x : A ↦ (x : IndexedModalCarrier f a)
  invFun := fun x : IndexedModalCarrier f a ↦ (x : A)
  left_inv := fun _ ↦ rfl
  right_inv := fun _ ↦ rfl
  map_rel_iff' := Iff.rfl

/-- Normal `ModalAlgebra` instance on `IndexedModalCarrier f a` with necessity `boxOp f a` and dual
possibility `diamondOp f a`. -/
noncomputable instance instModalAlgebraIndexedModalCarrier {A : Type*} [BooleanAlgebra A]
    [Finite A] (f : SelectionFunction A) (a : A) :
    ModalAlgebra (IndexedModalCarrier f a) where
  box x := indexedModalCarrierEquiv f a (boxOp f a ((indexedModalCarrierEquiv f a).symm x))
  box_top := by exact boxOp_top f a
  box_inf x y := by exact boxOp_inf f a x y

@[simp, grind =] theorem indexedModalCarrier_box_eq {A : Type*} [BooleanAlgebra A] [Finite A]
    (f : SelectionFunction A) (a b : A) :
    ModalAlgebra.box (indexedModalCarrierEquiv f a b) =
      indexedModalCarrierEquiv f a (boxOp f a b) := by rfl

@[simp, grind =] theorem indexedModalCarrier_symm_box_eq {A : Type*} [BooleanAlgebra A] [Finite A]
    (f : SelectionFunction A) (a : A) (x : IndexedModalCarrier f a) :
    (indexedModalCarrierEquiv f a).symm (ModalAlgebra.box x) =
      boxOp f a ((indexedModalCarrierEquiv f a).symm x) := by rfl

@[simp, grind =] theorem indexedModalCarrier_diamond_eq {A : Type*} [BooleanAlgebra A] [Finite A]
    (f : SelectionFunction A) (a b : A) :
    ModalAlgebra.diamond (indexedModalCarrierEquiv f a b) =
      indexedModalCarrierEquiv f a (diamondOp f a b) := by rfl

@[simp, grind =] theorem indexedModalCarrier_symm_diamond_eq {A : Type*} [BooleanAlgebra A]
    [Finite A] (f : SelectionFunction A) (a : A) (x : IndexedModalCarrier f a) :
    (indexedModalCarrierEquiv f a).symm (ModalAlgebra.diamond x) =
      diamondOp f a ((indexedModalCarrierEquiv f a).symm x) := by rfl

/-- Canonical modal algebra isomorphism between `(A, □_a^f)` (`IndexedModalCarrier f a`) and the
full complex algebra `KripkeFrame.ComplexAlgebra (accessRel f a)` of its atom Kripke frame
`(Atom A, R_a^f)`. -/
noncomputable def indexedModalComplexEquiv {A : Type*} [BooleanAlgebra A] [Finite A]
    (f : SelectionFunction A) (a : A) :
    ModalEquiv (IndexedModalCarrier f a) (KripkeFrame.ComplexAlgebra (accessRel f a)) where
  toEquiv := ((indexedModalCarrierEquiv f a).symm.toEquiv.trans
    (BooleanAlgebra.setAtomOrderIso A).toEquiv).trans KripkeFrame.ComplexAlgebra.ofSet
  map_rel_iff' {x y} := by
    simp only [Equiv.trans_apply, OrderIso.coe_toEquiv, KripkeFrame.ComplexAlgebra.ofSet_le_ofSet]
    exact ((BooleanAlgebra.setAtomOrderIso A).map_rel_iff).trans
      (indexedModalCarrierEquiv f a).symm.map_rel_iff
  map_box' x := by
    ext α
    change α ∈ BooleanAlgebra.setAtomOrderIso A
        (boxOp f a ((indexedModalCarrierEquiv f a).symm x)) ↔
      ∀ β : Atom A, accessRel f a α β →
        β ∈ BooleanAlgebra.setAtomOrderIso A ((indexedModalCarrierEquiv f a).symm x)
    simp only [BooleanAlgebra.mem_setAtomOrderIso_iff, atom_le_boxOp_iff]

end IndexedModalAlgebra

/-! ### Modal collapse `□_a^f = ◇_a^f` and singleton selection -/

section ModalCollapse

variable {A : Type*} [BooleanAlgebra A] [Finite A]

/-- Pointwise atom-level modal collapse equivalence: for a fixed antecedent `a : A` and atom
`α : Atom A`, `f a α` dominates a unique atom iff `boxOp f a x` and `diamondOp f a x` agree at `α`
for every `x : A`. -/
theorem card_atomsBelow_eq_one_iff_forall_atom_boxOp_iff_diamondOp
    (f : SelectionFunction A) (a : A) (α : Atom A) :
    (BooleanAlgebra.atomsBelow (f a α)).card = 1 ↔
      ∀ x : A, α.1 ≤ boxOp f a x ↔ α.1 ≤ diamondOp f a x := by
  rw [card_atomsBelow_eq_one_iff, BooleanAlgebra.isAtom_iff_le_or_disjoint]
  simp_rw [atom_le_boxOp_iff_le, atom_le_diamondOp_iff, ne_eq, ← disjoint_iff]
  refine ⟨fun ⟨hne, hdisj⟩ x ↦
      ⟨fun hle h ↦ hne (h.eq_bot_of_le hle), fun hndisj ↦ (hdisj x).resolve_right hndisj⟩,
    fun h ↦ ⟨?_, fun x ↦ ?_⟩⟩
  · have htop : ¬ Disjoint (f a α) ⊤ := (h ⊤).mp le_top
    exact fun hbot ↦ htop (hbot ▸ disjoint_bot_left)
  · classical exact (em (f a α ≤ x)).imp_right fun hnle ↦ not_not.mp (mt (h x).mpr hnle)

/-- Global modal collapse equivalence: every selected element `f a α` has atom count `1` iff the
necessity and possibility operators `boxOp f a` and `diamondOp f a` coincide on all of `A`. -/
theorem forall_card_atomsBelow_eq_one_iff_forall_boxOp_eq_diamondOp
    (f : SelectionFunction A) (a : A) :
    (∀ α : Atom A, (BooleanAlgebra.atomsBelow (f a α)).card = 1) ↔
      ∀ x : A, boxOp f a x = diamondOp f a x := by
  simp_rw [card_atomsBelow_eq_one_iff_forall_atom_boxOp_iff_diamondOp, eq_iff_forall_atom_le]
  exact forall_comm

/-- Frame-level modal collapse equivalence: `accessRel f a` is functional iff `boxOp f a` and
`diamondOp f a` coincide across `A`. -/
theorem isFunctionalRel_accessRel_iff_forall_boxOp_eq_diamondOp
    (f : SelectionFunction A) (a : A) :
    IsFunctionalRel (accessRel f a) ↔ ∀ x : A, boxOp f a x = diamondOp f a x := by
  rw [isFunctionalRel_accessRel_iff, forall_card_atomsBelow_eq_one_iff_forall_boxOp_eq_diamondOp]

/-- When `boxOp f a` coincides with `diamondOp f a`, necessity preserves `⊥`. -/
theorem boxOp_bot_of_forall_boxOp_eq_diamondOp {f : SelectionFunction A} {a : A}
    (h : ∀ x : A, boxOp f a x = diamondOp f a x) : boxOp f a ⊥ = ⊥ := by rw [h ⊥, diamondOp_bot]

/-- When `boxOp f a` coincides with `diamondOp f a`, necessity distributes over binary joins. -/
theorem boxOp_sup_of_forall_boxOp_eq_diamondOp {f : SelectionFunction A} {a : A}
    (h : ∀ x : A, boxOp f a x = diamondOp f a x) (b c : A) :
    boxOp f a (b ⊔ c) = boxOp f a b ⊔ boxOp f a c := by rw [h (b ⊔ c), diamondOp_sup, ← h b, ← h c]

/-- When `boxOp f a` coincides with `diamondOp f a`, necessity commutes with complementation. -/
theorem boxOp_compl_of_forall_boxOp_eq_diamondOp {f : SelectionFunction A} {a : A}
    (h : ∀ x : A, boxOp f a x = diamondOp f a x) (b : A) :
    boxOp f a bᶜ = (boxOp f a b)ᶜ := by rw [compl_boxOp, ← h bᶜ]

end ModalCollapse

/-! ### Conditional probabilities, imaged mass distributions, and imaged belief functions -/

section ConditionalProbAndImagedBelief

variable {A : Type*} [BooleanAlgebra A] [Finite A]

/-- For any Boolean probability measure `P`, the probability `P (selCond f a b)` equals the sum of
atomic probabilities over `BooleanAlgebra.atomsBelow (selCond f a b)`. -/
theorem prob_selCond_eq_sum_atoms (f : SelectionFunction A) {P : A → ℝ}
    (hP : MeasureTheory.IsBooleanProbMeasure P) (a b : A) :
    P (selCond f a b) = ∑ α ∈ BooleanAlgebra.atomsBelow (selCond f a b), P α.1 :=
  isBooleanProbMeasure_eq_sum_atomsBelow hP (selCond f a b)

/-- Filter-sum form of `P (selCond f a b)`: sums `P α.1` over all atoms `α` satisfying
`f a α ≤ b`. -/
theorem prob_selCond_eq_sum_atoms_filter (f : SelectionFunction A) {P : A → ℝ}
    (hP : MeasureTheory.IsBooleanProbMeasure P) (a b : A) :
    P (selCond f a b) =
      Finset.sum (by classical exact (BooleanAlgebra.atomsBelow (⊤ : A)).filter fun α ↦ f a α ≤ b)
        (fun α : Atom A ↦ P α.1) := by
  rw [prob_selCond_eq_sum_atoms f hP a b]
  congr 1
  ext α
  rw [mem_atomsBelow_selCond_iff]
  simp

/-- For any valuation `P : A → ℝ`, `P (selCond f a b)` equals `P (boxOp f a b)`. -/
theorem prob_selCond_eq_prob_boxOp (f : SelectionFunction A) (P : A → ℝ) (a b : A) :
    P (selCond f a b) = P (boxOp f a b) := by
  rw [boxOp_eq_selCond]

/-- Function-level equality `(fun b ↦ P (selCond f a b)) = (fun b ↦ P (boxOp f a b))`. -/
theorem prob_selCond_fun_eq_prob_boxOp (f : SelectionFunction A) (P : A → ℝ) (a : A) :
    (fun b ↦ P (selCond f a b)) = (fun b ↦ P (boxOp f a b)) :=
  funext fun b ↦ prob_selCond_eq_prob_boxOp f P a b

/-- The imaged Dempster–Shafer mass function `m_a : A → ℝ` induced by a selection function `f`, a
valuation `P : A → ℝ`, and an antecedent `a : A`, assigning to `b : A` the sum of `P α.1` over all
atoms `α` with `f a α = b`. -/
noncomputable def imagedMass (f : SelectionFunction A) (P : A → ℝ) (a b : A) : ℝ := by
  classical
  exact ∑ α ∈ (BooleanAlgebra.atomsBelow (⊤ : A)).filter (fun α ↦ f a α = b), P α.1

lemma imagedMass_def (f : SelectionFunction A) (P : A → ℝ) (a b : A) :
    imagedMass f P a b =
      (by classical exact
        ∑ α ∈ (BooleanAlgebra.atomsBelow (⊤ : A)).filter (fun α ↦ f a α = b), P α.1) := by rfl

/-- Nonnegativity of `imagedMass f P a b` for any Boolean probability measure `P`. -/
theorem imagedMass_nonneg (f : SelectionFunction A) {P : A → ℝ}
    (hP : MeasureTheory.IsBooleanProbMeasure P) (a b : A) :
    0 ≤ imagedMass f P a b := by
  rw [imagedMass_def]
  exact Finset.sum_nonneg fun α _ ↦ hP.nonneg α.1

/-- Fiberwise partition identity: summing `imagedMass f P a b` across all `b ∈ univFinset A`
recovers the total atomic sum `∑ α ∈ BooleanAlgebra.atomsBelow ⊤, P α.1`. -/
theorem sum_imagedMass_eq_sum_atoms (f : SelectionFunction A) (P : A → ℝ) (a : A) :
    ∑ b ∈ univFinset A, imagedMass f P a b =
      ∑ α ∈ BooleanAlgebra.atomsBelow (⊤ : A), P α.1 := by
  classical
  have hcongr : ∀ b ∈ univFinset A,
      imagedMass f P a b =
        ∑ α ∈ (BooleanAlgebra.atomsBelow (⊤ : A)).filter (fun α ↦ f a α = b), P α.1 := by
    intro b _
    rw [imagedMass_def]
  rw [Finset.sum_congr rfl hcongr]
  exact Finset.sum_fiberwise_of_maps_to (fun α _ ↦ mem_univFinset (f a α)) _

/-- For any Boolean probability measure `P` and antecedent `a : A`, `imagedMass f P a` is a
normalized Dempster–Shafer mass distribution on `A`. -/
theorem isMassDistribution_imagedMass (f : SelectionFunction A) {P : A → ℝ}
    (hP : MeasureTheory.IsBooleanProbMeasure P) (a : A) :
    IsMassDistribution (imagedMass f P a) :=
  IsMassDistribution.mk (imagedMass_nonneg f hP a)
    (by rw [sum_imagedMass_eq_sum_atoms, isBooleanProbMeasure_sum_atoms_eq_one hP])

/-- If `b` lies outside the range of `f a`, then `imagedMass f P a b = 0`. -/
theorem imagedMass_eq_zero_of_forall_ne (f : SelectionFunction A) (P : A → ℝ) (a b : A)
    (h : ∀ α : Atom A, f a α ≠ b) :
    imagedMass f P a b = 0 := by
  classical
  rw [imagedMass_def]
  convert Finset.sum_empty (f := fun α : Atom A ↦ P α.1)
  rw [Finset.filter_eq_empty_iff]
  exact fun α _ ↦ h α

/-- Any element `b` of nonzero imaged mass `imagedMass f P a b ≠ 0` is of the form `f a α` for some
atom `α : Atom A`. -/
theorem exists_apply_eq_of_imagedMass_ne_zero {f : SelectionFunction A} {P : A → ℝ} {a b : A}
    (h : imagedMass f P a b ≠ 0) :
    ∃ α : Atom A, f a α = b := by
  by_contra hno
  push Not at hno
  exact h (imagedMass_eq_zero_of_forall_ne f P a b hno)

/-- Under a Boolean probability measure `P`, each atomic weight `P α.1` is bounded above by the
imaged mass `imagedMass f P a (f a α)` of its selected image. -/
theorem le_imagedMass_apply (f : SelectionFunction A) {P : A → ℝ}
    (hP : MeasureTheory.IsBooleanProbMeasure P) (a : A) (α : Atom A) :
    P α.1 ≤ imagedMass f P a (f a α) := by
  classical
  rw [imagedMass_def]
  exact Finset.single_le_sum (fun β : Atom A ↦ fun _ ↦ hP.nonneg β.1)
    (Finset.mem_filter.mpr ⟨BooleanAlgebra.mem_atomsBelow.mpr le_top, rfl⟩)

/-- Under a positive Boolean probability `P`, the imaged mass at every selected image `f a α` is
strictly positive. -/
theorem imagedMass_apply_pos (f : SelectionFunction A) {P : A → ℝ}
    (hP : IsPositiveBooleanProb P) (a : A) (α : Atom A) :
    0 < imagedMass f P a (f a α) :=
  lt_of_lt_of_le (hP.atom_pos α) (le_imagedMass_apply f hP.isBooleanProbMeasure a α)

/-- Under a positive Boolean probability `P`, the support `{b : A | imagedMass f P a b ≠ 0}` is
precisely the range `{f a α | α : Atom A}`. -/
theorem imagedMass_ne_zero_iff (f : SelectionFunction A) {P : A → ℝ}
    (hP : IsPositiveBooleanProb P) (a b : A) :
    imagedMass f P a b ≠ 0 ↔ ∃ α : Atom A, f a α = b :=
  ⟨exists_apply_eq_of_imagedMass_ne_zero, fun ⟨α, hα⟩ ↦ hα ▸ (imagedMass_apply_pos f hP a α).ne'⟩

/-- The imaged Dempster–Shafer belief function `Bel_a : A → ℝ` induced by `imagedMass f P a`,
defined by `Bel_a(b) = ∑_{c ≤ b} m_a(c)`. -/
noncomputable def imagedBelief (f : SelectionFunction A) (P : A → ℝ) (a b : A) : ℝ :=
  beliefOfMass (imagedMass f P a) b

lemma imagedBelief_def (f : SelectionFunction A) (P : A → ℝ) (a b : A) :
    imagedBelief f P a b = beliefOfMass (imagedMass f P a) b := by rfl

/-- Fiberwise simplification of `imagedBelief`: summing `m_a(c)` over `c ≤ b` collapses to the sum
of `P α.1` over all atoms `α` with `f a α ≤ b`. -/
theorem imagedBelief_eq_sum_atoms_le (f : SelectionFunction A) (P : A → ℝ) (a b : A) :
    imagedBelief f P a b =
      Finset.sum (by classical exact (BooleanAlgebra.atomsBelow (⊤ : A)).filter fun α ↦ f a α ≤ b)
        (fun α : Atom A ↦ P α.1) := by
  classical
  rw [imagedBelief_def, beliefOfMass_def]
  have hcongr : ∀ c ∈ iicFinset b,
      imagedMass f P a c =
        ∑ α ∈ ((BooleanAlgebra.atomsBelow (⊤ : A)).filter fun α ↦ f a α ≤ b).filter
          (fun α ↦ f a α = c), P α.1 := by
    intro c hc
    have hcb : c ≤ b := mem_iicFinset.mp hc
    rw [imagedMass_def]
    congr 1
    ext α
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨htop, hfc⟩ ↦ ⟨⟨htop, hfc ▸ hcb⟩, hfc⟩, fun ⟨⟨htop, _⟩, hfc⟩ ↦ ⟨htop, hfc⟩⟩
  rw [Finset.sum_congr rfl hcongr]
  exact Finset.sum_fiberwise_of_maps_to
    (fun α hα ↦ mem_iicFinset.mpr (Finset.mem_filter.mp hα).2) _

/-- At `⊥`, `imagedBelief f P a ⊥` equals `imagedMass f P a ⊥`. -/
@[simp, grind =]
theorem imagedBelief_bot (f : SelectionFunction A) (P : A → ℝ) (a : A) :
    imagedBelief f P a ⊥ = imagedMass f P a ⊥ := by
  rw [imagedBelief_def, beliefOfMass_bot]

/-- When `f` satisfies normality and `a ≠ ⊥`, `imagedBelief f P a ⊥ = 0`. -/
theorem imagedBelief_bot_eq_zero_of_isNormalSelection {f : SelectionFunction A}
    (hf : IsNormalSelection f) (P : A → ℝ) {a : A} (ha : a ≠ ⊥) :
    imagedBelief f P a ⊥ = 0 := by
  rw [imagedBelief_bot]
  exact imagedMass_eq_zero_of_forall_ne f P a ⊥ (isNormalSelection_iff.mp hf a ha)

/-- For any Boolean probability measure `P`, `imagedBelief f P a ⊤ = 1`. -/
theorem imagedBelief_top (f : SelectionFunction A) {P : A → ℝ}
    (hP : MeasureTheory.IsBooleanProbMeasure P) (a : A) :
    imagedBelief f P a ⊤ = 1 := by
  rw [imagedBelief_def]
  exact beliefOfMass_top (isMassDistribution_imagedMass f hP a)

/-- Monotonicity of `imagedBelief f P a` for any Boolean probability measure `P`. -/
theorem imagedBelief_mono (f : SelectionFunction A) {P : A → ℝ}
    (hP : MeasureTheory.IsBooleanProbMeasure P) (a : A) :
    Monotone (imagedBelief f P a) := by
  intro b c hbc
  rw [imagedBelief_def, imagedBelief_def]
  exact beliefOfMass_mono (imagedMass_nonneg f hP a) hbc

/-- Binary superadditivity of `imagedBelief f P a`:
`Bel_a(b) + Bel_a(c) - Bel_a(b ⊓ c) ≤ Bel_a(b ⊔ c)` for any Boolean probability measure `P`. -/
theorem imagedBelief_superadditive (f : SelectionFunction A) {P : A → ℝ}
    (hP : MeasureTheory.IsBooleanProbMeasure P) (a b c : A) :
    imagedBelief f P a b + imagedBelief f P a c - imagedBelief f P a (b ⊓ c) ≤
      imagedBelief f P a (b ⊔ c) := by
  simp_rw [imagedBelief_def]
  exact beliefOfMass_superadditive (imagedMass_nonneg f hP a) b c

/-- Total monotonicity (inclusion–exclusion superadditivity of every finite order `n`) for
`imagedBelief f P a` for any Boolean probability measure `P` and antecedent `a : A`. -/
theorem imagedBelief_inclusionExclusion_le (f : SelectionFunction A) {P : A → ℝ}
    (hP : MeasureTheory.IsBooleanProbMeasure P) (a : A) {n : ℕ} (B : Fin n → A) :
    ∑ J ∈ (Finset.univ : Finset (Fin n)).powerset.erase ∅,
      (-1 : ℝ) ^ (J.card + 1) * imagedBelief f P a (J.inf B) ≤
      imagedBelief f P a (Finset.univ.sup B) := by
  simp_rw [imagedBelief_def]
  exact beliefOfMass_inclusionExclusion_le (imagedMass_nonneg f hP a) B

/-- Pointwise belief characterization of conditional probability: for any Boolean probability
measure `P`, `P (selCond f a b) = imagedBelief f P a b`. -/
theorem prob_selCond_eq_imagedBelief (f : SelectionFunction A) {P : A → ℝ}
    (hP : MeasureTheory.IsBooleanProbMeasure P) (a b : A) :
    P (selCond f a b) = imagedBelief f P a b := by
  rw [prob_selCond_eq_sum_atoms_filter f hP a b, imagedBelief_eq_sum_atoms_le]

/-- Total monotonicity (inclusion–exclusion superadditivity of every finite order `n`) for
`fun b ↦ P (selCond f a b)` for any Boolean probability measure `P` and antecedent `a : A`. -/
theorem prob_selCond_inclusionExclusion_le (f : SelectionFunction A) {P : A → ℝ}
    (hP : MeasureTheory.IsBooleanProbMeasure P) (a : A) {n : ℕ} (B : Fin n → A) :
    ∑ J ∈ (Finset.univ : Finset (Fin n)).powerset.erase ∅,
      (-1 : ℝ) ^ (J.card + 1) * P (selCond f a (J.inf B)) ≤
      P (selCond f a (Finset.univ.sup B)) := by
  simp_rw [prob_selCond_eq_imagedBelief f hP a]
  exact imagedBelief_inclusionExclusion_le f hP a B

/-- Pointwise belief characterization of modal necessity probability: for any Boolean probability
measure `P`, `P (boxOp f a b) = imagedBelief f P a b`. -/
theorem prob_boxOp_eq_imagedBelief (f : SelectionFunction A) {P : A → ℝ}
    (hP : MeasureTheory.IsBooleanProbMeasure P) (a b : A) :
    P (boxOp f a b) = imagedBelief f P a b := by
  rw [← prob_selCond_eq_prob_boxOp f P a b, prob_selCond_eq_imagedBelief f hP a b]

/-- Pointwise characterization chain `P(a ⊳_f b) = P(□_a^f b) = Bel_a(b)` for any Boolean
probability measure `P`. -/
theorem fact5_characterization (f : SelectionFunction A) {P : A → ℝ}
    (hP : MeasureTheory.IsBooleanProbMeasure P) (a b : A) :
    P (selCond f a b) = P (boxOp f a b) ∧ P (boxOp f a b) = imagedBelief f P a b :=
  ⟨prob_selCond_eq_prob_boxOp f P a b, prob_boxOp_eq_imagedBelief f hP a b⟩

/-- Function-level characterization chain `P(a ⊳_f ·) = P(□_a^f ·) = Bel_a(·)` for any Boolean
probability measure `P`. -/
theorem fact5_characterization_fun (f : SelectionFunction A) {P : A → ℝ}
    (hP : MeasureTheory.IsBooleanProbMeasure P) (a : A) :
    (fun b ↦ P (selCond f a b)) = (fun b ↦ P (boxOp f a b)) ∧
      (fun b ↦ P (boxOp f a b)) = imagedBelief f P a :=
  ⟨prob_selCond_fun_eq_prob_boxOp f P a, funext fun b ↦ prob_boxOp_eq_imagedBelief f hP a b⟩

/-- Canonical `MeasureTheory.IsBeliefFunction` characterization for `imagedBelief f P a`: for any
Boolean probability measure `P` and antecedent `a : A`, `imagedBelief f P a` is a Dempster–Shafer
belief function iff `imagedMass f P a ⊥ = 0`. -/
theorem isBeliefFunction_imagedBelief_iff (f : SelectionFunction A) {P : A → ℝ}
    (hP : MeasureTheory.IsBooleanProbMeasure P) (a : A) :
    MeasureTheory.IsBeliefFunction (imagedBelief f P a) ↔ imagedMass f P a ⊥ = 0 := by
  have hfun : imagedBelief f P a = beliefOfMass (imagedMass f P a) := by
    ext b
    exact imagedBelief_def f P a b
  rw [hfun]
  exact isBeliefFunction_beliefOfMass_iff (isMassDistribution_imagedMass f hP a)

/-- Canonical `MeasureTheory.IsBeliefFunction` characterization for `fun b ↦ P (selCond f a b)`:
for any Boolean probability measure `P` and antecedent `a : A`, `fun b ↦ P (selCond f a b)` is a
Dempster–Shafer belief function iff `imagedMass f P a ⊥ = 0`. -/
theorem isBeliefFunction_prob_selCond_iff (f : SelectionFunction A) {P : A → ℝ}
    (hP : MeasureTheory.IsBooleanProbMeasure P) (a : A) :
    MeasureTheory.IsBeliefFunction (fun b ↦ P (selCond f a b)) ↔ imagedMass f P a ⊥ = 0 := by
  have hfun : (fun b ↦ P (selCond f a b)) = imagedBelief f P a :=
    funext fun b ↦ prob_selCond_eq_imagedBelief f hP a b
  rw [hfun]
  exact isBeliefFunction_imagedBelief_iff f hP a

/-- Canonical `MeasureTheory.IsBeliefFunction` characterization for `fun b ↦ P (boxOp f a b)`:
for any Boolean probability measure `P` and antecedent `a : A`, `fun b ↦ P (boxOp f a b)` is a
Dempster–Shafer belief function iff `imagedMass f P a ⊥ = 0`. -/
theorem isBeliefFunction_prob_boxOp_iff (f : SelectionFunction A) {P : A → ℝ}
    (hP : MeasureTheory.IsBooleanProbMeasure P) (a : A) :
    MeasureTheory.IsBeliefFunction (fun b ↦ P (boxOp f a b)) ↔ imagedMass f P a ⊥ = 0 := by
  rw [← prob_selCond_fun_eq_prob_boxOp f P a]
  exact isBeliefFunction_prob_selCond_iff f hP a

/-- Under a positive Boolean probability `P`, `fun b ↦ P (selCond f a b)` is a Dempster–Shafer
belief function iff `f a α ≠ ⊥` for every atom `α : Atom A`. -/
theorem isBeliefFunction_prob_selCond_iff_forall_ne_bot (f : SelectionFunction A) {P : A → ℝ}
    (hP : IsPositiveBooleanProb P) (a : A) :
    MeasureTheory.IsBeliefFunction (fun b ↦ P (selCond f a b)) ↔ ∀ α : Atom A, f a α ≠ ⊥ := by
  rw [isBeliefFunction_prob_selCond_iff f hP.isBooleanProbMeasure a, ← not_ne_iff,
    imagedMass_ne_zero_iff f hP a ⊥]
  push Not
  rfl

/-- Bridge to Eq. (2) (`tark25.tex:280–283`): if `f` satisfies normality, then for every Boolean
probability measure `P` and every consistent antecedent `a ≠ ⊥`, `fun b ↦ P (selCond f a b)` is a
Dempster–Shafer belief function (`MeasureTheory.IsBeliefFunction`). -/
theorem isBeliefFunction_prob_selCond_of_isNormalSelection {f : SelectionFunction A}
    (hf : IsNormalSelection f) {P : A → ℝ} (hP : MeasureTheory.IsBooleanProbMeasure P)
    {a : A} (ha : a ≠ ⊥) :
    MeasureTheory.IsBeliefFunction (fun b ↦ P (selCond f a b)) := by
  rw [isBeliefFunction_prob_selCond_iff f hP a]
  exact imagedMass_eq_zero_of_forall_ne f P a ⊥ (isNormalSelection_iff.mp hf a ha)

/-- Modal necessity form of Eq. (2) (`tark25.tex:280–283`): if `f` satisfies normality, then for
every Boolean probability measure `P` and every consistent antecedent `a ≠ ⊥`,
`fun b ↦ P (boxOp f a b)` is a Dempster–Shafer belief function
(`MeasureTheory.IsBeliefFunction`). -/
theorem isBeliefFunction_prob_boxOp_of_isNormalSelection {f : SelectionFunction A}
    (hf : IsNormalSelection f) {P : A → ℝ} (hP : MeasureTheory.IsBooleanProbMeasure P)
    {a : A} (ha : a ≠ ⊥) :
    MeasureTheory.IsBeliefFunction (fun b ↦ P (boxOp f a b)) := by
  rw [← prob_selCond_fun_eq_prob_boxOp f P a]
  exact isBeliefFunction_prob_selCond_of_isNormalSelection hf hP ha

/-- Boundary obstruction at `a = ⊥`: if `f` satisfies emptiness (`f ⊥ α = ⊥`), then `⊥ ⊳_f ⊥ = ⊤`
and hence `fun b ↦ P (selCond f ⊥ b)` fails `MeasureTheory.IsBeliefFunction` (since
`P (⊥ ⊳_f ⊥) = 1 ≠ 0`). -/
theorem not_isBeliefFunction_prob_selCond_bot_of_isEmptySelection {f : SelectionFunction A}
    (hf : IsEmptySelection f) {P : A → ℝ} (hP : MeasureTheory.IsBooleanProbMeasure P) :
    ¬ MeasureTheory.IsBeliefFunction (fun b ↦ P (selCond f ⊥ b)) := by
  intro hbotBel
  have h0 : P (selCond f ⊥ ⊥) = 0 := hbotBel.map_bot
  rw [selCond_bot_eq_top_iff.mpr hf ⊥, hP.map_top] at h0
  exact one_ne_zero h0

end ConditionalProbAndImagedBelief

/-! ### Four-way equivalence for additivity of `P(a ⊳_f ·)` and Stalnaker corollaries -/

section ProbabilityCharacterization

variable {A : Type*} [BooleanAlgebra A] [Finite A]

/-- Sufficiency without positivity: for *any* Boolean probability measure `P`, if every selected
value `f a α` has atom count `1`, then `fun b ↦ P (selCond f a b)` is a Boolean probability
measure. -/
theorem isBooleanProbMeasure_prob_selCond_of_forall_card_eq_one (f : SelectionFunction A)
    {P : A → ℝ} (hP : MeasureTheory.IsBooleanProbMeasure P) {a : A}
    (hcard : ∀ α : Atom A, (BooleanAlgebra.atomsBelow (f a α)).card = 1) :
    MeasureTheory.IsBooleanProbMeasure (fun b ↦ P (selCond f a b)) := by
  have hfun : (fun b ↦ P (selCond f a b)) = beliefOfMass (imagedMass f P a) := by
    ext b
    rw [prob_selCond_eq_imagedBelief f hP a b, imagedBelief_def]
  rw [hfun, isBooleanProbMeasure_beliefOfMass_iff_support_isAtom
    (isMassDistribution_imagedMass f hP a)]
  intro c hc
  obtain ⟨α, rfl⟩ := exists_apply_eq_of_imagedMass_ne_zero hc
  exact card_atomsBelow_eq_one_iff.mp (hcard α)

/-- For a positive Boolean probability `P`, `fun b ↦ P (selCond f a b)` is a Boolean probability
measure if and only if `(BooleanAlgebra.atomsBelow (f a α)).card = 1` for every atom
`α : Atom A`. -/
theorem isBooleanProbMeasure_prob_selCond_iff_forall_card_eq_one (f : SelectionFunction A)
    {P : A → ℝ} (hP : IsPositiveBooleanProb P) (a : A) :
    MeasureTheory.IsBooleanProbMeasure (fun b ↦ P (selCond f a b)) ↔
      ∀ α : Atom A, (BooleanAlgebra.atomsBelow (f a α)).card = 1 := by
  refine ⟨fun hprob α ↦ ?_,
    isBooleanProbMeasure_prob_selCond_of_forall_card_eq_one f hP.isBooleanProbMeasure⟩
  have hfun : (fun b ↦ P (selCond f a b)) = beliefOfMass (imagedMass f P a) := by
    ext b
    rw [prob_selCond_eq_imagedBelief f hP.isBooleanProbMeasure a b, imagedBelief_def]
  rw [hfun, isBooleanProbMeasure_beliefOfMass_iff_support_isAtom
    (isMassDistribution_imagedMass f hP.isBooleanProbMeasure a)] at hprob
  exact card_atomsBelow_eq_one_iff.mpr
    (hprob (f a α) ((imagedMass_ne_zero_iff f hP a (f a α)).mpr ⟨α, rfl⟩))

/-- For a positive Boolean probability `P`, `fun b ↦ P (selCond f a b)` is a Boolean probability
measure if and only if `accessRel f a` is a functional relation on `Atom A`. -/
theorem isBooleanProbMeasure_prob_selCond_iff_isFunctionalRel (f : SelectionFunction A)
    {P : A → ℝ} (hP : IsPositiveBooleanProb P) (a : A) :
    MeasureTheory.IsBooleanProbMeasure (fun b ↦ P (selCond f a b)) ↔
      IsFunctionalRel (accessRel f a) := by
  rw [isBooleanProbMeasure_prob_selCond_iff_forall_card_eq_one f hP a,
    isFunctionalRel_accessRel_iff]

/-- For a positive Boolean probability `P`, `fun b ↦ P (selCond f a b)` is a Boolean probability
measure if and only if `boxOp f a x = diamondOp f a x` for every `x : A`. -/
theorem isBooleanProbMeasure_prob_selCond_iff_forall_boxOp_eq_diamondOp
    (f : SelectionFunction A) {P : A → ℝ} (hP : IsPositiveBooleanProb P) (a : A) :
    MeasureTheory.IsBooleanProbMeasure (fun b ↦ P (selCond f a b)) ↔
      ∀ x : A, boxOp f a x = diamondOp f a x := by
  rw [isBooleanProbMeasure_prob_selCond_iff_forall_card_eq_one f hP a,
    forall_card_atomsBelow_eq_one_iff_forall_boxOp_eq_diamondOp]

/-- `List.TFAE` formulation of the four-way probability characterization of `P(a ⊳_f ·)` under a
positive Boolean probability `P`. -/
theorem prop1_prob_selCond_tfae (f : SelectionFunction A) {P : A → ℝ}
    (hP : IsPositiveBooleanProb P) (a : A) :
    [MeasureTheory.IsBooleanProbMeasure (fun b ↦ P (selCond f a b)),
     ∀ α : Atom A, (BooleanAlgebra.atomsBelow (f a α)).card = 1,
     IsFunctionalRel (accessRel f a),
     ∀ x : A, boxOp f a x = diamondOp f a x].TFAE := by
  refine List.tfae_of_forall (b := ∀ α : Atom A, (BooleanAlgebra.atomsBelow (f a α)).card = 1) ?_
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact isBooleanProbMeasure_prob_selCond_iff_forall_card_eq_one f hP a
  · exact Iff.rfl
  · exact isFunctionalRel_accessRel_iff f a
  · exact (forall_card_atomsBelow_eq_one_iff_forall_boxOp_eq_diamondOp f a).symm

/-- Cyclic conjunction formulation of the four-way equivalence between additivity of `P(a ⊳_f ·)`,
singleton selection `|f(a, α)| = 1`, functionality of `R_a^f`, and modal collapse `□_a^f = ◇_a^f`
under a positive Boolean probability `P`. -/
theorem prop1_prob_selCond_equivalences (f : SelectionFunction A) {P : A → ℝ}
    (hP : IsPositiveBooleanProb P) (a : A) :
    (MeasureTheory.IsBooleanProbMeasure (fun b ↦ P (selCond f a b)) ↔
      ∀ α : Atom A, (BooleanAlgebra.atomsBelow (f a α)).card = 1) ∧
    ((∀ α : Atom A, (BooleanAlgebra.atomsBelow (f a α)).card = 1) ↔
      IsFunctionalRel (accessRel f a)) ∧
    (IsFunctionalRel (accessRel f a) ↔
      ∀ x : A, boxOp f a x = diamondOp f a x) ∧
    ((∀ x : A, boxOp f a x = diamondOp f a x) ↔
      MeasureTheory.IsBooleanProbMeasure (fun b ↦ P (selCond f a b))) :=
  ⟨isBooleanProbMeasure_prob_selCond_iff_forall_card_eq_one f hP a,
    (isFunctionalRel_accessRel_iff f a).symm,
    isFunctionalRel_accessRel_iff_forall_boxOp_eq_diamondOp f a,
    (isBooleanProbMeasure_prob_selCond_iff_forall_boxOp_eq_diamondOp f hP a).symm⟩

/-- Under uniqueness and normality, `fun b ↦ P (selCond f a b)` is a Boolean probability measure for
every Boolean probability measure `P` and every consistent antecedent `a ≠ ⊥`. -/
theorem isBooleanProbMeasure_prob_selCond_of_unique_of_normal {f : SelectionFunction A}
    (hu : IsUniqueSelection f) (hn : IsNormalSelection f) {P : A → ℝ}
    (hP : MeasureTheory.IsBooleanProbMeasure P) {a : A} (ha : a ≠ ⊥) :
    MeasureTheory.IsBooleanProbMeasure (fun b ↦ P (selCond f a b)) :=
  isBooleanProbMeasure_prob_selCond_of_forall_card_eq_one f hP
    (hu.card_atomsBelow_eq_one_of_isNormalSelection hn ha)

/-- Stalnaker corollary: if `f` is a normal Stalnaker selection function, then for every Boolean
probability measure `P` and every consistent antecedent `a ≠ ⊥`, `fun b ↦ P (selCond f a b)` is a
Boolean probability measure. -/
theorem isBooleanProbMeasure_prob_selCond_of_stalnaker_of_normal {f : SelectionFunction A}
    (hf : IsStalnakerSelection f) (hn : IsNormalSelection f) {P : A → ℝ}
    (hP : MeasureTheory.IsBooleanProbMeasure P) {a : A} (ha : a ≠ ⊥) :
    MeasureTheory.IsBooleanProbMeasure (fun b ↦ P (selCond f a b)) :=
  isBooleanProbMeasure_prob_selCond_of_unique_of_normal hf.isUniqueSelection hn hP ha

/-- At the impossible antecedent `⊥`, if `f` satisfies emptiness (`f ⊥ α = ⊥`), then `⊥ ⊳_f ⊥ = ⊤`
and hence `fun b ↦ P (selCond f ⊥ b)` is never a Boolean probability measure. -/
theorem not_isBooleanProbMeasure_prob_selCond_bot_of_isEmptySelection {f : SelectionFunction A}
    (hf : IsEmptySelection f) {P : A → ℝ} (hP : MeasureTheory.IsBooleanProbMeasure P) :
    ¬ MeasureTheory.IsBooleanProbMeasure (fun b ↦ P (selCond f ⊥ b)) := by
  intro hbotProb
  have h0 : P (selCond f ⊥ ⊥) = 0 := hbotProb.map_bot
  rw [selCond_bot_eq_top_iff.mpr hf ⊥, hP.map_top] at h0
  exact one_ne_zero h0

/-- Global characterization over all consistent antecedents `a ≠ ⊥`: for any selection function `f`
satisfying emptiness and normality and any positive Boolean probability `P`, `f` satisfies
`IsUniqueSelection f` iff `fun b ↦ P (selCond f a b)` is a Boolean probability measure for every
`a ≠ ⊥`. -/
theorem forall_ne_bot_isBooleanProbMeasure_prob_selCond_iff_isUniqueSelection
    {f : SelectionFunction A} (he : IsEmptySelection f) (hn : IsNormalSelection f) {P : A → ℝ}
    (hP : IsPositiveBooleanProb P) :
    (∀ a : A, a ≠ ⊥ → MeasureTheory.IsBooleanProbMeasure (fun b ↦ P (selCond f a b))) ↔
      IsUniqueSelection f := by
  refine ⟨fun h ↦ isUniqueSelection_iff_eq_bot_or_isAtom.mpr fun a α ↦ ?_,
    fun hu a ha ↦
      isBooleanProbMeasure_prob_selCond_of_unique_of_normal hu hn hP.isBooleanProbMeasure ha⟩
  by_cases ha : a = ⊥
  · exact Or.inl (ha ▸ isEmptySelection_iff.mp he α)
  · exact Or.inr (card_atomsBelow_eq_one_iff.mp
      ((isBooleanProbMeasure_prob_selCond_iff_forall_card_eq_one f hP a).mp (h a ha) α))

end ProbabilityCharacterization

/-! ### Sharpness of positivity on `Set Bool` and three-world benchmarks on `Set (Fin 3)` -/

section BenchmarksAndSharpness

/-- Point-mass Boolean probability on `Set Bool` concentrated on `{true}` (assigning probability `0`
to the nonzero singleton `{false}`). -/
private noncomputable def diracTrueProbBool : Set Bool → ℝ :=
  probOfAtomWeights fun α ↦
    by classical exact if α = setSingletonAtomEquiv Bool true then 1 else 0

private lemma isBooleanProbMeasure_diracTrueProbBool :
    MeasureTheory.IsBooleanProbMeasure diracTrueProbBool := by
  classical
  refine isBooleanProbMeasure_probOfAtomWeights
    (fun α ↦ by split_ifs; exacts [zero_le_one, le_rfl]) ?_
  rw [Finset.sum_eq_single (setSingletonAtomEquiv Bool true)]
  · simp
  · intro α _ hne; exact ite_eq_right_iff.mpr fun h ↦ False.elim (hne h)
  · intro hnot; exact False.elim (hnot (BooleanAlgebra.mem_atomsBelow.mpr le_top))

private lemma not_isPositiveBooleanProb_diracTrueProbBool :
    ¬ IsPositiveBooleanProb diracTrueProbBool := by
  intro hpos
  have hgt : 0 < diracTrueProbBool (setSingletonAtomEquiv Bool false).1 :=
    hpos.atom_pos (setSingletonAtomEquiv Bool false)
  have hne : setSingletonAtomEquiv Bool false ≠ setSingletonAtomEquiv Bool true :=
    (setSingletonAtomEquiv Bool).injective.ne (by decide)
  rw [diracTrueProbBool, probOfAtomWeights_atom] at hgt
  simp [hne] at hgt

/-- Selection function on `Set Bool` sending the atom `{true}` to `{true}` while sending the
zero-probability atom `{false}` to `Set.univ` (`card = 2`). -/
private noncomputable def nonUniqueAtFalseSelectionBool : SelectionFunction (Set Bool) :=
  fun _ α ↦ by classical exact if α = setSingletonAtomEquiv Bool true then {true} else Set.univ

/-- Sharpness of the positivity hypothesis `IsPositiveBooleanProb P`: on `Set Bool`, there exist a
selection function `f`, a non-positive Boolean probability measure `P`, and an antecedent `a` such
that `fun b ↦ P (selCond f a b)` is a Boolean probability measure even though
`(atomsBelow (f a α)).card = 1` fails at the zero-probability atom `{false}`. -/
theorem positivity_sharpness_prop1_setBool :
    ∃ (f : SelectionFunction (Set Bool)) (P : Set Bool → ℝ) (a : Set Bool),
      MeasureTheory.IsBooleanProbMeasure P ∧
      ¬ IsPositiveBooleanProb P ∧
      MeasureTheory.IsBooleanProbMeasure (fun b ↦ P (selCond f a b)) ∧
      ¬ ∀ α : Atom (Set Bool), (BooleanAlgebra.atomsBelow (f a α)).card = 1 := by
  refine ⟨nonUniqueAtFalseSelectionBool, diracTrueProbBool, Set.univ,
    isBooleanProbMeasure_diracTrueProbBool, not_isPositiveBooleanProb_diracTrueProbBool, ?_, ?_⟩
  · have hfun : (fun b ↦ diracTrueProbBool (selCond nonUniqueAtFalseSelectionBool Set.univ b)) =
        beliefOfMass (imagedMass nonUniqueAtFalseSelectionBool
          diracTrueProbBool Set.univ) := by
      ext b
      rw [prob_selCond_eq_imagedBelief nonUniqueAtFalseSelectionBool
        isBooleanProbMeasure_diracTrueProbBool Set.univ b, imagedBelief_def]
    rw [hfun]
    refine (isBooleanProbMeasure_beliefOfMass_iff_support_isAtom
      (isMassDistribution_imagedMass nonUniqueAtFalseSelectionBool
        isBooleanProbMeasure_diracTrueProbBool Set.univ)).mpr fun c hc ↦ ?_
    classical
    rw [imagedMass_def] at hc
    obtain ⟨α, hα_mem, hα_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
    rw [Finset.mem_filter] at hα_mem
    rw [diracTrueProbBool, probOfAtomWeights_atom] at hα_ne
    by_cases hα : α = setSingletonAtomEquiv Bool true
    · subst hα
      have hfc : c = {true} := by simpa [nonUniqueAtFalseSelectionBool] using hα_mem.2.symm
      exact isAtom_set_iff.mpr ⟨true, hfc⟩
    · simp [hα] at hα_ne
  · intro hall
    have hfalse_card := hall (setSingletonAtomEquiv Bool false)
    have hne : setSingletonAtomEquiv Bool false ≠ setSingletonAtomEquiv Bool true :=
      (setSingletonAtomEquiv Bool).injective.ne (by decide)
    have hf_false : nonUniqueAtFalseSelectionBool Set.univ
        (setSingletonAtomEquiv Bool false) = Set.univ := by
      simp [nonUniqueAtFalseSelectionBool, hne]
    rw [hf_false, card_atomsBelow_set] at hfalse_card
    have hcard2 : (Set.univ : Set Bool).ncard = 2 := by
      rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_bool]
    omega

/-- Non-vacuity benchmark on the 8-element Boolean algebra `Set (Fin 3)` (three possible worlds):
for the strongly centered Stalnaker selection function `stalnakerWitnessFin3` and the positive
uniform probability `uniformBooleanProb (Set (Fin 3))`, every nonempty antecedent `a ≠ ∅` induces a
Dempster–Shafer belief function (`MeasureTheory.IsBeliefFunction`), an additive conditional
probability measure (`MeasureTheory.IsBooleanProbMeasure`), a functional accessibility relation, and
modal collapse `boxOp = diamondOp`. -/
theorem stalnakerWitnessFin3_modal_prob_benchmark {a : Set (Fin 3)} (ha : a ≠ ∅) :
    IsPositiveBooleanProb (uniformBooleanProb (Set (Fin 3))) ∧
    MeasureTheory.IsBeliefFunction
      (fun b ↦ uniformBooleanProb (Set (Fin 3)) (selCond stalnakerWitnessFin3 a b)) ∧
    MeasureTheory.IsBooleanProbMeasure
      (fun b ↦ uniformBooleanProb (Set (Fin 3)) (selCond stalnakerWitnessFin3 a b)) ∧
    IsFunctionalRel (accessRel stalnakerWitnessFin3 a) ∧
    ∀ x : Set (Fin 3),
      boxOp stalnakerWitnessFin3 a x = diamondOp stalnakerWitnessFin3 a x := by
  obtain ⟨hstal, hnorm, _⟩ := stalnakerWitnessFin3_isStalnakerSelection
  have hpos : IsPositiveBooleanProb (uniformBooleanProb (Set (Fin 3))) :=
    isPositiveBooleanProb_uniformBooleanProb
  have hbel : MeasureTheory.IsBeliefFunction
      (fun b ↦ uniformBooleanProb (Set (Fin 3)) (selCond stalnakerWitnessFin3 a b)) :=
    isBeliefFunction_prob_selCond_of_isNormalSelection hnorm hpos.isBooleanProbMeasure ha
  have hprob : MeasureTheory.IsBooleanProbMeasure
      (fun b ↦ uniformBooleanProb (Set (Fin 3)) (selCond stalnakerWitnessFin3 a b)) :=
    isBooleanProbMeasure_prob_selCond_of_stalnaker_of_normal
      hstal hnorm hpos.isBooleanProbMeasure ha
  exact ⟨hpos, hbel, hprob,
    (isBooleanProbMeasure_prob_selCond_iff_isFunctionalRel stalnakerWitnessFin3 hpos a).mp hprob,
    (isBooleanProbMeasure_prob_selCond_iff_forall_boxOp_eq_diamondOp
      stalnakerWitnessFin3 hpos a).mp hprob⟩

/-- Non-collapse benchmark on `Set (Fin 3)`: for the Lewis counterfactual selection function
`counterfactualNotUniqueWitnessFin3` and the positive uniform probability
`uniformBooleanProb (Set (Fin 3))` at the two-world antecedent `{1, 2}`, the induced conditional
valuation is a genuine Dempster–Shafer belief function (`MeasureTheory.IsBeliefFunction`) with
normalized imaged mass distribution, yet strictly fails to be a Boolean probability measure and
exhibits strict modal separation `boxOp ≠ diamondOp`. -/
theorem counterfactualNotUniqueWitnessFin3_strict_belief_benchmark :
    IsMassDistribution (imagedMass counterfactualNotUniqueWitnessFin3
      (uniformBooleanProb (Set (Fin 3))) {1, 2}) ∧
    MeasureTheory.IsBeliefFunction (fun b ↦ uniformBooleanProb (Set (Fin 3))
      (selCond counterfactualNotUniqueWitnessFin3 {1, 2} b)) ∧
    ¬ MeasureTheory.IsBooleanProbMeasure (fun b ↦ uniformBooleanProb (Set (Fin 3))
      (selCond counterfactualNotUniqueWitnessFin3 {1, 2} b)) ∧
    ¬ IsFunctionalRel (accessRel counterfactualNotUniqueWitnessFin3 {1, 2}) ∧
    ∃ x : Set (Fin 3),
      boxOp counterfactualNotUniqueWitnessFin3 {1, 2} x ≠
        diamondOp counterfactualNotUniqueWitnessFin3 {1, 2} x := by
  obtain ⟨_, hnorm, _, _, _⟩ := counterfactualNotUniqueWitnessFin3_isCounterfactual_not_unique
  have hpos : IsPositiveBooleanProb (uniformBooleanProb (Set (Fin 3))) :=
    isPositiveBooleanProb_uniformBooleanProb
  have hbel : MeasureTheory.IsBeliefFunction (fun b ↦ uniformBooleanProb (Set (Fin 3))
      (selCond counterfactualNotUniqueWitnessFin3 {1, 2} b)) :=
    isBeliefFunction_prob_selCond_of_isNormalSelection hnorm hpos.isBooleanProbMeasure
      (Set.insert_nonempty (1 : Fin 3) {2}).ne_empty
  have hnot_card : ¬ ∀ α : Atom (Set (Fin 3)),
      (BooleanAlgebra.atomsBelow
        (counterfactualNotUniqueWitnessFin3 {1, 2} α)).card = 1 := by
    intro hall
    have h0 := hall (setSingletonAtomEquiv (Fin 3) 0)
    rw [counterfactualNotUniqueWitnessFin3_apply_pair.1, card_atomsBelow_set] at h0
    have h2 : ({1, 2} : Set (Fin 3)).ncard = 2 := by
      rw [Set.ncard_pair (by decide)]
    omega
  have hnot_prob : ¬ MeasureTheory.IsBooleanProbMeasure (fun b ↦ uniformBooleanProb (Set (Fin 3))
      (selCond counterfactualNotUniqueWitnessFin3 {1, 2} b)) :=
    mt (isBooleanProbMeasure_prob_selCond_iff_forall_card_eq_one
      counterfactualNotUniqueWitnessFin3 hpos {1, 2}).mp hnot_card
  have hnot_func : ¬ IsFunctionalRel (accessRel counterfactualNotUniqueWitnessFin3 {1, 2}) :=
    mt (isFunctionalRel_accessRel_iff counterfactualNotUniqueWitnessFin3 {1, 2}).mp hnot_card
  have hnot_eq : ¬ ∀ x : Set (Fin 3),
      boxOp counterfactualNotUniqueWitnessFin3 {1, 2} x =
        diamondOp counterfactualNotUniqueWitnessFin3 {1, 2} x :=
    mt (forall_card_atomsBelow_eq_one_iff_forall_boxOp_eq_diamondOp
      counterfactualNotUniqueWitnessFin3 {1, 2}).mpr hnot_card
  push Not at hnot_eq
  exact ⟨isMassDistribution_imagedMass counterfactualNotUniqueWitnessFin3
      hpos.isBooleanProbMeasure {1, 2},
    hbel, hnot_prob, hnot_func, hnot_eq⟩

end BenchmarksAndSharpness

end Papers.arxiv_2511_22377
