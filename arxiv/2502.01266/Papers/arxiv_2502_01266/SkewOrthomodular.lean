module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Chajda, Helmut Länger, "Derived
   operators on skew orthomodular and strong skew orthomodular posets", arXiv:2502.01266 (v1),
   https://arxiv.org/abs/2502.01266. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Lattice.OrthomodularPoset.Saturated

/-!
# Skew Orthomodular, Strong Skew Orthomodular, and Boolean Posets

This module formalizes under standard Lean axioms the foundational order-theoretic and
orthoposet theory from Ivan Chajda and Helmut Länger, *Derived operators on skew orthomodular and
strong skew orthomodular posets* (`arXiv:2502.01266v1`): bounded lower and upper cone
nonemptiness, extremal element nonemptiness under chain conditions, partially ordered sets with an
antitone involution (`IsAntitoneInvolution`), the equivalence of ascending and descending chain
conditions on orthoposets, skew orthomodular posets (`IsSkewOrthomodularPoset`), strong skew
orthomodular posets (`IsStrongSkewOrthomodularPoset`), reduction of strong skew orthomodularity to
antichains under the ascending chain condition, and the equivalences and hierarchy of distributive
and Boolean posets (`IsBooleanPoset`).

## Main declarations

- Cone and chain-condition preliminaries:
  `lowerBounds_nonempty`, `upperBounds_nonempty`, `upperBounds_union_bot`,
  `lowerBounds_union_top`, `upperBounds_lowerBounds_singleton`,
  `lowerBounds_upperBounds_singleton`, `upperBounds_singleton_eq_upperBounds_iff`,
  `lowerBounds_singleton_eq_lowerBounds_iff`, `upperBounds_eq_upperBounds_singleton_iff_isLUB`,
  `lowerBounds_eq_lowerBounds_singleton_iff_isGLB`, `minimalElements_nonempty_of_wellFoundedLT`,
  `maximalElements_nonempty_of_wellFoundedGT`, `minimalElements_and_maximalElements_nonempty`.
- Posets with an antitone involution and chain-condition duality:
  `IsAntitoneInvolution`, `isAntitoneInvolution_def`, `isAntitoneInvolution_iff`,
  `instIsAntitoneInvolutionOfOrthoposet`, `IsAntitoneInvolution.compl_involutive`,
  `IsAntitoneInvolution.compl_injective`, `IsAntitoneInvolution.compl_surjective`,
  `IsAntitoneInvolution.compl_inj`, `IsAntitoneInvolution.compl_le_compl_iff`,
  `IsAntitoneInvolution.le_compl_iff_le_compl`, `IsAntitoneInvolution.compl_le_iff_compl_le`,
  `IsAntitoneInvolution.compl_lt_compl_iff`, `image_compl_image_compl`, `complOrderIso`,
  `complOrderIso_apply`, `complOrderIso_symm_apply`, `image_compl_lowerBounds`,
  `image_compl_upperBounds`, `lowerBounds_image_compl`, `upperBounds_image_compl`,
  `wellFoundedGT_iff_wellFoundedLT_of_isAntitoneInvolution`,
  `orthoposet_wellFoundedGT_iff_wellFoundedLT`, `wellFoundedLT_of_wellFoundedGT`,
  `wellFoundedGT_of_wellFoundedLT`, `upperBounds_pair_compl`, `lowerBounds_pair_compl`.
- Skew orthomodular posets:
  `skewOrthomodular_iff_dual`, `IsSkewOrthomodularPoset`, `isSkewOrthomodularPoset_def`,
  `isSkewOrthomodularPoset_iff`, `IsSkewOrthomodularPoset.lowerBounds_eq_of_le`,
  `IsSkewOrthomodularPoset.ofDualLaw`,
  `IsSkewOrthomodularPoset.eq_of_le_of_lowerBounds_compl_eq_bot`,
  `IsSkewOrthomodularPoset.eq_of_le_of_upperBounds_compl_eq_top`,
  `IsSkewOrthomodularPoset.not_exists_lt_and_isGLB_compl_bot`,
  `IsSkewOrthomodularPoset.not_exists_benzeneO6_embedding`,
  `not_isSkewOrthomodularPoset_benzeneO6`, `orthomodular_iff_isSkewOrthomodularPoset`,
  `instIsSkewOrthomodularPosetOfOrthomodularPoset`, `orthomodularPosetOfIsSkewOrthomodularPoset`,
  `nonempty_orthomodularPoset_iff_isSkewOrthomodularPoset`.
- Strong skew orthomodular posets and extremal antichains:
  `strongSkewOrthomodular_iff_dual`, `IsStrongSkewOrthomodularPoset`,
  `isStrongSkewOrthomodularPoset_def`, `isStrongSkewOrthomodularPoset_iff`,
  `IsStrongSkewOrthomodularPoset.upperBounds_eq_of_mem_upperBounds`,
  `IsStrongSkewOrthomodularPoset.lowerBounds_eq_of_setStrongLe`,
  `IsStrongSkewOrthomodularPoset.lowerBounds_eq_of_mem_lowerBounds`,
  `IsStrongSkewOrthomodularPoset.ofDualLaw`, `instIsSkewOrthomodularPosetOfStrong`,
  `instIsStrongSkewOrthomodularPosetOfComplOrthomodularLattice`,
  `not_isStrongSkewOrthomodularPoset_benzeneO6`,
  `IsStrongSkewOrthomodularPoset.isLUB_of_setStrongLe_of_lowerBounds_compl_eq_bot`,
  `IsStrongSkewOrthomodularPoset.isGLB_of_setStrongLe_of_upperBounds_compl_eq_top`,
  `upperBounds_eq_upperBounds_maximalElements`, `lowerBounds_eq_lowerBounds_minimalElements`,
  `image_compl_maximalElements`, `image_compl_minimalElements`,
  `isStrongSkewOrthomodularPoset_iff_antichain`.
- Distributive and Boolean posets:
  `distributive_lowerBounds_upperBounds_union_singleton`,
  `distributive_upperBounds_lowerBounds_upperBounds_union_singleton`,
  `distributive_upperBounds_lowerBounds_union_singleton`,
  `distributive_lowerBounds_upperBounds_lowerBounds_union_singleton`, `distributivePoset_tfae`,
  `IsBooleanPoset`, `isBooleanPoset_def`, `isBooleanPoset_iff`,
  `instIsBooleanPosetOfIsDistributivePoset`, `isBooleanPoset_of_booleanAlgebra`,
  `not_isBooleanPoset_benzeneO6`, `not_isBooleanPoset_greechie3x3`,
  `not_isBooleanPoset_closedSubmodule_euclideanFin2`.

## Source correspondence

- Section 2 (`main.tex` lines 89–103):
  - Bounded cone nonemptiness (`L(A), U(A) ≠ ∅`): `lowerBounds_nonempty`, `upperBounds_nonempty`.
  - Chain-condition extremal nonemptiness (`Min A, Max A ≠ ∅`):
    `minimalElements_nonempty_of_wellFoundedLT`, `maximalElements_nonempty_of_wellFoundedGT`,
    `minimalElements_and_maximalElements_nonempty`.
  - Equivalence of ACC and DCC in orthoposets:
    `wellFoundedGT_iff_wellFoundedLT_of_isAntitoneInvolution`,
    `orthoposet_wellFoundedGT_iff_wellFoundedLT`, `wellFoundedLT_of_wellFoundedGT`,
    `wellFoundedGT_of_wellFoundedLT`.
- Section 3 (`main.tex` lines 108–245):
  - Definition of skew orthomodular poset and dual law equivalence (lines 108–113):
    `skewOrthomodular_iff_dual`, `IsSkewOrthomodularPoset`, `isSkewOrthomodularPoset_def`,
    `isSkewOrthomodularPoset_iff`, `IsSkewOrthomodularPoset.lowerBounds_eq_of_le`,
    `IsSkewOrthomodularPoset.ofDualLaw`.
  - Lemma 3.1 and forbidden Figure 1 sublattice (`BenzeneO6`, lines 115–160):
    `IsSkewOrthomodularPoset.eq_of_le_of_lowerBounds_compl_eq_bot`,
    `IsSkewOrthomodularPoset.eq_of_le_of_upperBounds_compl_eq_top`,
    `IsSkewOrthomodularPoset.not_exists_lt_and_isGLB_compl_bot`,
    `IsSkewOrthomodularPoset.not_exists_benzeneO6_embedding`,
    `not_isSkewOrthomodularPoset_benzeneO6`.
  - Lemma 3.2 (orthomodular vs. skew orthomodular posets, lines 164–174):
    `orthomodular_iff_isSkewOrthomodularPoset`,
    `instIsSkewOrthomodularPosetOfOrthomodularPoset`,
    `orthomodularPosetOfIsSkewOrthomodularPoset`,
    `nonempty_orthomodularPoset_iff_isSkewOrthomodularPoset`.
  - Definition 3.3 (strong skew orthomodular poset and dual law equivalence, lines 178–188):
    `strongSkewOrthomodular_iff_dual`, `IsStrongSkewOrthomodularPoset`,
    `isStrongSkewOrthomodularPoset_def`, `isStrongSkewOrthomodularPoset_iff`,
    `IsStrongSkewOrthomodularPoset.upperBounds_eq_of_mem_upperBounds`,
    `IsStrongSkewOrthomodularPoset.lowerBounds_eq_of_setStrongLe`,
    `IsStrongSkewOrthomodularPoset.lowerBounds_eq_of_mem_lowerBounds`,
    `IsStrongSkewOrthomodularPoset.ofDualLaw`, `instIsSkewOrthomodularPosetOfStrong`,
    `instIsStrongSkewOrthomodularPosetOfComplOrthomodularLattice`,
    `not_isStrongSkewOrthomodularPoset_benzeneO6`.
  - Lemma 3.4 (supremum/infimum recognition from trivial relative cones, lines 189–203):
    `IsStrongSkewOrthomodularPoset.isLUB_of_setStrongLe_of_lowerBounds_compl_eq_bot`,
    `IsStrongSkewOrthomodularPoset.isGLB_of_setStrongLe_of_upperBounds_compl_eq_top`.
  - Lemma 3.5 (`\label{lem2}`, lines 207–221): `upperBounds_eq_upperBounds_maximalElements`,
    `lowerBounds_eq_lowerBounds_minimalElements`.
  - Lemma 3.6 (`\label{lem4}`, lines 225–227): `image_compl_maximalElements`,
    `image_compl_minimalElements`.
  - Corollary 3.7 (`\label{cor1}`, lines 229–244): `isStrongSkewOrthomodularPoset_iff_antichain`.
- Section 4 definitions (`main.tex` lines 329–336):
  - Equivalence of the four Larmerová–Rachůnek distributive poset identities and Boolean posets:
    `distributive_lowerBounds_upperBounds_union_singleton`,
    `distributive_upperBounds_lowerBounds_upperBounds_union_singleton`,
    `distributive_upperBounds_lowerBounds_union_singleton`,
    `distributive_lowerBounds_upperBounds_lowerBounds_union_singleton`, `distributivePoset_tfae`,
    `IsBooleanPoset`, `isBooleanPoset_def`, `isBooleanPoset_iff`,
    `instIsBooleanPosetOfIsDistributivePoset`, `isBooleanPoset_of_booleanAlgebra`,
    `not_isBooleanPoset_benzeneO6`, `not_isBooleanPoset_greechie3x3`,
    `not_isBooleanPoset_closedSubmodule_euclideanFin2`.

## Formalization Notes

None in the sections formalized in this module.
-/

@[expose] public section

open PaperLib

namespace Papers.arxiv_2502_01266

/-! ### Bounded cone, singleton cone, and chain-condition preliminaries -/

section ConePreliminaries

/-- In a preorder with a bottom element `⊥`, every subset has a nonempty lower cone. -/
theorem lowerBounds_nonempty {P : Type*} [Preorder P] [OrderBot P] (A : Set P) :
    (lowerBounds A).Nonempty :=
  ⟨⊥, bot_mem_lowerBounds A⟩

/-- In a preorder with a top element `⊤`, every subset has a nonempty upper cone. -/
theorem upperBounds_nonempty {P : Type*} [Preorder P] [OrderTop P] (A : Set P) :
    (upperBounds A).Nonempty :=
  ⟨⊤, top_mem_upperBounds A⟩

/-- Adjoining `⊥` to a subset does not change its upper cone: `U(A ∪ {⊥}) = U(A)`. -/
theorem upperBounds_union_bot {P : Type*} [Preorder P] [OrderBot P] (A : Set P) :
    upperBounds (A ∪ {⊥}) = upperBounds A := by
  ext u
  simp only [mem_upperBounds, Set.mem_union, Set.mem_singleton_iff]
  exact ⟨fun hu a ha ↦ hu a (Or.inl ha),
    fun hu a ha ↦ ha.elim (hu a) fun h ↦ h.symm ▸ bot_le⟩

/-- Adjoining `⊤` to a subset does not change its lower cone: `L(A ∪ {⊤}) = L(A)`. -/
theorem lowerBounds_union_top {P : Type*} [Preorder P] [OrderTop P] (A : Set P) :
    lowerBounds (A ∪ {⊤}) = lowerBounds A := by
  ext l
  simp only [mem_lowerBounds, Set.mem_union, Set.mem_singleton_iff]
  exact ⟨fun hl a ha ↦ hl a (Or.inl ha),
    fun hl a ha ↦ ha.elim (hl a) fun h ↦ h.symm ▸ le_top⟩

/-- Singleton Galois closure for upper bounds: `U(L({a})) = U({a})`. -/
theorem upperBounds_lowerBounds_singleton {P : Type*} [Preorder P] (a : P) :
    upperBounds (lowerBounds ({a} : Set P)) = upperBounds {a} := by
  ext u
  simp only [mem_upperBounds, mem_lowerBounds, Set.mem_singleton_iff, forall_eq]
  exact ⟨fun hu ↦ hu a le_rfl, fun hau x hxa ↦ hxa.trans hau⟩

/-- Singleton Galois closure for lower bounds: `L(U({a})) = L({a})`. -/
theorem lowerBounds_upperBounds_singleton {P : Type*} [Preorder P] (a : P) :
    lowerBounds (upperBounds ({a} : Set P)) = lowerBounds {a} := by
  ext l
  simp only [mem_lowerBounds, mem_upperBounds, Set.mem_singleton_iff, forall_eq]
  exact ⟨fun hl ↦ hl a le_rfl, fun hla x hax ↦ hla.trans hax⟩

/-- Two elements of a partial order have equal singleton upper cones if and only if they are
equal. -/
theorem upperBounds_singleton_eq_upperBounds_iff {P : Type*} [PartialOrder P] {a b : P} :
    upperBounds ({a} : Set P) = upperBounds {b} ↔ a = b := by
  refine ⟨fun h ↦ le_antisymm ?_ ?_, fun h ↦ h ▸ rfl⟩
  · have hb : b ∈ upperBounds ({b} : Set P) := by simp
    rw [← h, upperBounds_singleton] at hb
    exact hb
  · have ha : a ∈ upperBounds ({a} : Set P) := by simp
    rw [h, upperBounds_singleton] at ha
    exact ha

/-- Two elements of a partial order have equal singleton lower cones if and only if they are
equal. -/
theorem lowerBounds_singleton_eq_lowerBounds_iff {P : Type*} [PartialOrder P] {a b : P} :
    lowerBounds ({a} : Set P) = lowerBounds {b} ↔ a = b := by
  refine ⟨fun h ↦ le_antisymm ?_ ?_, fun h ↦ h ▸ rfl⟩
  · have ha : a ∈ lowerBounds ({a} : Set P) := by simp
    rw [h, lowerBounds_singleton] at ha
    exact ha
  · have hb : b ∈ lowerBounds ({b} : Set P) := by simp
    rw [← h, lowerBounds_singleton] at hb
    exact hb

/-- The upper cone `upperBounds A` coincides with `upperBounds {a}` if and only if `a` is the
least upper bound of `A`. -/
theorem upperBounds_eq_upperBounds_singleton_iff_isLUB {P : Type*} [PartialOrder P]
    {A : Set P} {a : P} :
    upperBounds A = upperBounds {a} ↔ IsLUB A a := by
  refine ⟨fun h ↦ ⟨?_, fun u hu ↦ ?_⟩, fun h ↦ by rw [h.upperBounds_eq, upperBounds_singleton]⟩
  · have ha : a ∈ upperBounds ({a} : Set P) := by simp
    rwa [← h] at ha
  · rw [h, upperBounds_singleton] at hu
    exact hu

/-- The lower cone `lowerBounds A` coincides with `lowerBounds {a}` if and only if `a` is the
greatest lower bound of `A`. -/
theorem lowerBounds_eq_lowerBounds_singleton_iff_isGLB {P : Type*} [PartialOrder P]
    {A : Set P} {a : P} :
    lowerBounds A = lowerBounds {a} ↔ IsGLB A a := by
  refine ⟨fun h ↦ ⟨?_, fun l hl ↦ ?_⟩, fun h ↦ by rw [h.lowerBounds_eq, lowerBounds_singleton]⟩
  · have ha : a ∈ lowerBounds ({a} : Set P) := by simp
    rwa [← h] at ha
  · rw [h, lowerBounds_singleton] at hl
    exact hl

/-- Under the descending chain condition (`WellFoundedLT`), every nonempty subset possesses at
least one minimal element. -/
theorem minimalElements_nonempty_of_wellFoundedLT {P : Type*} [PartialOrder P] [WellFoundedLT P]
    {A : Set P} (hA : A.Nonempty) :
    (Order.minimalElements A).Nonempty :=
  let ⟨_, hx⟩ := hA
  let ⟨m, hm, _⟩ := Order.exists_mem_minimalElements_le_of_wellFoundedLT hx
  ⟨m, hm⟩

/-- Under the ascending chain condition (`WellFoundedGT`), every nonempty subset possesses at
least one maximal element. -/
theorem maximalElements_nonempty_of_wellFoundedGT {P : Type*} [PartialOrder P] [WellFoundedGT P]
    {A : Set P} (hA : A.Nonempty) :
    (Order.maximalElements A).Nonempty :=
  let ⟨_, hx⟩ := hA
  let ⟨m, hm, _⟩ := Order.exists_le_mem_maximalElements_of_wellFoundedGT hx
  ⟨m, hm⟩

/-- In a partial order satisfying both the ascending chain condition (`WellFoundedGT`) and the
descending chain condition (`WellFoundedLT`), every nonempty subset has both minimal and maximal
elements. -/
theorem minimalElements_and_maximalElements_nonempty {P : Type*} [PartialOrder P]
    [WellFoundedGT P] [WellFoundedLT P] {A : Set P} (hA : A.Nonempty) :
    (Order.minimalElements A).Nonempty ∧ (Order.maximalElements A).Nonempty :=
  ⟨minimalElements_nonempty_of_wellFoundedLT hA, maximalElements_nonempty_of_wellFoundedGT hA⟩

end ConePreliminaries

/-! ### Posets with an antitone involution and ACC/DCC equivalence -/

/-- A partially ordered set `P` equipped with `Compl P` carries an *antitone involution* if
`xᶜᶜ = x` and `x ≤ y → yᶜ ≤ xᶜ` hold for all `x, y : P`. -/
class IsAntitoneInvolution (P : Type*) [PartialOrder P] [Compl P] : Prop where
  /-- Involution law `xᶜᶜ = x`. -/
  compl_compl (x : P) : xᶜᶜ = x
  /-- Order-reversing property `x ≤ y → yᶜ ≤ xᶜ`. -/
  compl_anti {x y : P} : x ≤ y → yᶜ ≤ xᶜ

section AntitoneInvolution

variable {P : Type*} [PartialOrder P] [Compl P]

variable (P) in
/-- Definitional unfolding of `IsAntitoneInvolution`. -/
theorem isAntitoneInvolution_def :
    IsAntitoneInvolution P ↔
      (∀ x : P, xᶜᶜ = x) ∧ (∀ ⦃x y : P⦄, x ≤ y → yᶜ ≤ xᶜ) :=
  ⟨fun h ↦ ⟨h.compl_compl, fun _ _ hxy ↦ h.compl_anti hxy⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨h₁, fun hxy ↦ h₂ hxy⟩⟩

/-- Characterization of `IsAntitoneInvolution`. -/
@[simp, grind =]
theorem isAntitoneInvolution_iff :
    IsAntitoneInvolution P ↔
      (∀ x : P, xᶜᶜ = x) ∧ (∀ x y : P, x ≤ y → yᶜ ≤ xᶜ) :=
  ⟨fun h ↦ ⟨h.compl_compl, fun _ _ hxy ↦ h.compl_anti hxy⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨h₁, fun hxy ↦ h₂ _ _ hxy⟩⟩

/-- Every orthoposet carries an antitone involution via its orthocomplementation. -/
instance (priority := 100) instIsAntitoneInvolutionOfOrthoposet {Q : Type*} [Orthoposet Q] :
    IsAntitoneInvolution Q where
  compl_compl := Orthoposet.compl_compl
  compl_anti := Orthoposet.compl_anti

section WithAntitoneInvolution

variable [IsAntitoneInvolution P]

/-- An antitone involution on `P` is involutive as a self-map. -/
theorem IsAntitoneInvolution.compl_involutive : Function.Involutive (Compl.compl : P → P) :=
  IsAntitoneInvolution.compl_compl

/-- An antitone involution on `P` is injective. -/
theorem IsAntitoneInvolution.compl_injective : Function.Injective (Compl.compl : P → P) :=
  IsAntitoneInvolution.compl_involutive.injective

/-- An antitone involution on `P` is surjective. -/
theorem IsAntitoneInvolution.compl_surjective : Function.Surjective (Compl.compl : P → P) :=
  IsAntitoneInvolution.compl_involutive.surjective

/-- Injectivity equivalence `xᶜ = yᶜ ↔ x = y` for an antitone involution. -/
theorem IsAntitoneInvolution.compl_inj {x y : P} : xᶜ = yᶜ ↔ x = y :=
  IsAntitoneInvolution.compl_injective.eq_iff

/-- Order-reversing equivalence `xᶜ ≤ yᶜ ↔ y ≤ x` for an antitone involution. -/
theorem IsAntitoneInvolution.compl_le_compl_iff {x y : P} : xᶜ ≤ yᶜ ↔ y ≤ x :=
  ⟨fun h ↦ by
    have h' := IsAntitoneInvolution.compl_anti h
    rwa [IsAntitoneInvolution.compl_compl, IsAntitoneInvolution.compl_compl] at h',
    IsAntitoneInvolution.compl_anti⟩

/-- Right Galois symmetry `x ≤ yᶜ ↔ y ≤ xᶜ` for an antitone involution. -/
theorem IsAntitoneInvolution.le_compl_iff_le_compl {x y : P} : x ≤ yᶜ ↔ y ≤ xᶜ := by
  rw [← IsAntitoneInvolution.compl_le_compl_iff, IsAntitoneInvolution.compl_compl]

/-- Left Galois symmetry `xᶜ ≤ y ↔ yᶜ ≤ x` for an antitone involution. -/
theorem IsAntitoneInvolution.compl_le_iff_compl_le {x y : P} : xᶜ ≤ y ↔ yᶜ ≤ x := by
  rw [← IsAntitoneInvolution.compl_le_compl_iff, IsAntitoneInvolution.compl_compl]

/-- Strict order-reversing equivalence `xᶜ < yᶜ ↔ y < x` for an antitone involution. -/
theorem IsAntitoneInvolution.compl_lt_compl_iff {x y : P} : xᶜ < yᶜ ↔ y < x := by
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge, IsAntitoneInvolution.compl_le_compl_iff,
    IsAntitoneInvolution.compl_le_compl_iff]

/-- Applying `Compl.compl '' ·` twice to a subset returns the original subset. -/
@[simp, grind =]
theorem image_compl_image_compl (A : Set P) :
    Compl.compl '' (Compl.compl '' A) = A := by
  ext x
  refine ⟨?_, fun hx ↦ ⟨xᶜ, ⟨x, hx, rfl⟩, IsAntitoneInvolution.compl_compl x⟩⟩
  rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  simpa only [IsAntitoneInvolution.compl_compl] using hz

variable (P) in
/-- An antitone involution on `P` induces an order isomorphism `P ≃o Pᵒᵈ`. -/
def complOrderIso : P ≃o Pᵒᵈ where
  toFun x := OrderDual.toDual xᶜ
  invFun x := (OrderDual.ofDual x)ᶜ
  left_inv x := IsAntitoneInvolution.compl_compl x
  right_inv x := congrArg OrderDual.toDual (IsAntitoneInvolution.compl_compl (OrderDual.ofDual x))
  map_rel_iff' {x y} := IsAntitoneInvolution.compl_le_compl_iff (x := y) (y := x)

/-- Forward evaluation of `complOrderIso`. -/
@[simp, grind =]
theorem complOrderIso_apply (x : P) : complOrderIso P x = OrderDual.toDual xᶜ := rfl

/-- Inverse evaluation of `complOrderIso`. -/
@[simp, grind =]
theorem complOrderIso_symm_apply (x : Pᵒᵈ) :
    (complOrderIso P).symm x = (OrderDual.ofDual x)ᶜ := rfl

/-- De Morgan duality mapping lower cones to upper cones under an antitone involution:
`(L(A))ᶜ = U(Aᶜ)`. -/
theorem image_compl_lowerBounds (A : Set P) :
    Compl.compl '' lowerBounds A = upperBounds (Compl.compl '' A) := by
  ext u
  obtain ⟨v, rfl⟩ := IsAntitoneInvolution.compl_surjective u
  rw [IsAntitoneInvolution.compl_injective.mem_set_image]
  simp only [mem_lowerBounds, mem_upperBounds, Set.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, IsAntitoneInvolution.compl_le_compl_iff]

/-- De Morgan duality mapping upper cones to lower cones under an antitone involution:
`(U(A))ᶜ = L(Aᶜ)`. -/
theorem image_compl_upperBounds (A : Set P) :
    Compl.compl '' upperBounds A = lowerBounds (Compl.compl '' A) := by
  ext l
  obtain ⟨v, rfl⟩ := IsAntitoneInvolution.compl_surjective l
  rw [IsAntitoneInvolution.compl_injective.mem_set_image]
  simp only [mem_upperBounds, mem_lowerBounds, Set.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, IsAntitoneInvolution.compl_le_compl_iff]

/-- Lower cone of a complemented subset: `L(Aᶜ) = (U(A))ᶜ`. -/
theorem lowerBounds_image_compl (A : Set P) :
    lowerBounds (Compl.compl '' A) = Compl.compl '' upperBounds A :=
  (image_compl_upperBounds A).symm

/-- Upper cone of a complemented subset: `U(Aᶜ) = (L(A))ᶜ`. -/
theorem upperBounds_image_compl (A : Set P) :
    upperBounds (Compl.compl '' A) = Compl.compl '' lowerBounds A :=
  (image_compl_lowerBounds A).symm

/-- On any partial order equipped with an antitone involution, the ascending chain condition
(`WellFoundedGT`) is equivalent to the descending chain condition (`WellFoundedLT`). -/
theorem wellFoundedGT_iff_wellFoundedLT_of_isAntitoneInvolution :
    WellFoundedGT P ↔ WellFoundedLT P :=
  ⟨fun hgt ↦ Subrelation.wf
      (fun {_ _} hxy ↦ IsAntitoneInvolution.compl_lt_compl_iff.mpr hxy)
      (InvImage.wf Compl.compl hgt),
    fun hlt ↦ Subrelation.wf
      (fun {_ _} hxy ↦ IsAntitoneInvolution.compl_lt_compl_iff.mpr hxy)
      (InvImage.wf Compl.compl hlt)⟩

end WithAntitoneInvolution

end AntitoneInvolution

section OrthoposetPreliminaries

variable {P : Type*} [Orthoposet P]

/-- In any orthoposet, the ascending chain condition (`WellFoundedGT`) and descending chain
condition (`WellFoundedLT`) are equivalent. -/
theorem orthoposet_wellFoundedGT_iff_wellFoundedLT :
    WellFoundedGT P ↔ WellFoundedLT P :=
  wellFoundedGT_iff_wellFoundedLT_of_isAntitoneInvolution

/-- An orthoposet satisfying the ascending chain condition also satisfies the descending chain
condition. -/
theorem wellFoundedLT_of_wellFoundedGT [WellFoundedGT P] : WellFoundedLT P :=
  orthoposet_wellFoundedGT_iff_wellFoundedLT.mp inferInstance

/-- An orthoposet satisfying the descending chain condition also satisfies the ascending chain
condition. -/
theorem wellFoundedGT_of_wellFoundedLT [WellFoundedLT P] : WellFoundedGT P :=
  orthoposet_wellFoundedGT_iff_wellFoundedLT.mpr inferInstance

/-- In an orthoposet, the upper cone of `{x, xᶜ}` is `{⊤}`. -/
theorem upperBounds_pair_compl (x : P) : upperBounds ({x, xᶜ} : Set P) = {⊤} := by
  rw [(Orthoposet.isLUB_compl x).upperBounds_eq]
  ext u
  simp only [Set.mem_Ici, Set.mem_singleton_iff, top_le_iff]

/-- In an orthoposet, the lower cone of `{x, xᶜ}` is `{⊥}`. -/
theorem lowerBounds_pair_compl (x : P) : lowerBounds ({x, xᶜ} : Set P) = {⊥} := by
  rw [(Orthoposet.isGLB_compl x).lowerBounds_eq]
  ext l
  simp only [Set.mem_Iic, Set.mem_singleton_iff, le_bot_iff]

end OrthoposetPreliminaries

/-! ### Skew orthomodular posets -/

/-- Equivalence of the upper-cone and lower-cone skew orthomodular laws on any orthoposet:
`x ≤ y → U(y) = U(x, L(y, xᶜ))` holds for all `x, y` if and only if
`x ≤ y → L(x) = L(y, U(x, yᶜ))` holds for all `x, y`. -/
theorem skewOrthomodular_iff_dual {P : Type*} [Orthoposet P] :
    (∀ ⦃x y : P⦄, x ≤ y → upperBounds {y} = upperBounds ({x} ∪ lowerBounds {y, xᶜ})) ↔
      (∀ ⦃x y : P⦄, x ≤ y → lowerBounds {x} = lowerBounds ({y} ∪ upperBounds {x, yᶜ})) := by
  refine ⟨fun h x y hxy ↦ ?_, fun h x y hxy ↦ ?_⟩
  · have hc := congrArg (Compl.compl '' ·) (h (Orthoposet.compl_anti hxy))
    simpa only [image_compl_upperBounds, image_compl_lowerBounds, Set.image_union,
      Set.image_singleton, Set.image_pair, Orthoposet.compl_compl] using hc
  · have hc := congrArg (Compl.compl '' ·) (h (Orthoposet.compl_anti hxy))
    simpa only [image_compl_lowerBounds, image_compl_upperBounds, Set.image_union,
      Set.image_singleton, Set.image_pair, Orthoposet.compl_compl] using hc

/-- An orthoposet `P` is a *skew orthomodular poset* if `x ≤ y` implies
`upperBounds {y} = upperBounds ({x} ∪ lowerBounds {y, xᶜ})` for all `x, y : P`. -/
class IsSkewOrthomodularPoset (P : Type*) [Orthoposet P] : Prop where
  /-- Upper-cone skew orthomodular law: `x ≤ y` implies `U(y) = U(x, L(y, xᶜ))`. -/
  upperBounds_eq_of_le :
    ∀ ⦃x y : P⦄, x ≤ y → upperBounds {y} = upperBounds ({x} ∪ lowerBounds {y, xᶜ})

section SkewOrthomodular

variable (P : Type*) [Orthoposet P]

/-- Definitional unfolding of `IsSkewOrthomodularPoset`. -/
theorem isSkewOrthomodularPoset_def :
    IsSkewOrthomodularPoset P ↔
      ∀ ⦃x y : P⦄, x ≤ y → upperBounds {y} = upperBounds ({x} ∪ lowerBounds {y, xᶜ}) :=
  ⟨fun h ↦ h.upperBounds_eq_of_le, fun h ↦ ⟨h⟩⟩

/-- Characterization of `IsSkewOrthomodularPoset`. -/
@[simp, grind =]
theorem isSkewOrthomodularPoset_iff {Q : Type*} [Orthoposet Q] :
    IsSkewOrthomodularPoset Q ↔
      ∀ x y : Q, x ≤ y → upperBounds {y} = upperBounds ({x} ∪ lowerBounds {y, xᶜ}) :=
  ⟨fun h _ _ hxy ↦ h.upperBounds_eq_of_le hxy, fun h ↦ ⟨fun _ _ hxy ↦ h _ _ hxy⟩⟩

end SkewOrthomodular

section SkewOrthomodularCalculus

/-- Dual lower-cone skew orthomodular law: in a skew orthomodular poset, `x ≤ y` implies
`L(x) = L(y, U(x, yᶜ))`. -/
theorem IsSkewOrthomodularPoset.lowerBounds_eq_of_le {P : Type*} [Orthoposet P]
    [IsSkewOrthomodularPoset P] {x y : P} (hxy : x ≤ y) :
    lowerBounds {x} = lowerBounds ({y} ∪ upperBounds {x, yᶜ}) :=
  (skewOrthomodular_iff_dual.mp IsSkewOrthomodularPoset.upperBounds_eq_of_le) hxy

/-- Constructor for `IsSkewOrthomodularPoset` from the dual lower-cone skew orthomodular law. -/
theorem IsSkewOrthomodularPoset.ofDualLaw {P : Type*} [Orthoposet P]
    (h : ∀ ⦃x y : P⦄, x ≤ y → lowerBounds {x} = lowerBounds ({y} ∪ upperBounds {x, yᶜ})) :
    IsSkewOrthomodularPoset P :=
  ⟨skewOrthomodular_iff_dual.mpr h⟩

/-- In a skew orthomodular poset, if `a ≤ b` and `lowerBounds {b, aᶜ} = {⊥}`, then `a = b`. -/
theorem IsSkewOrthomodularPoset.eq_of_le_of_lowerBounds_compl_eq_bot {P : Type*} [Orthoposet P]
    [IsSkewOrthomodularPoset P] {a b : P} (hab : a ≤ b) (h : lowerBounds {b, aᶜ} = {⊥}) :
    a = b := by
  have hU := IsSkewOrthomodularPoset.upperBounds_eq_of_le hab
  rw [h, upperBounds_union_bot] at hU
  exact (upperBounds_singleton_eq_upperBounds_iff.mp hU).symm

/-- Dual cancellation in a skew orthomodular poset: if `a ≤ b` and `upperBounds {a, bᶜ} = {⊤}`,
then `a = b`. -/
theorem IsSkewOrthomodularPoset.eq_of_le_of_upperBounds_compl_eq_top {P : Type*} [Orthoposet P]
    [IsSkewOrthomodularPoset P] {a b : P} (hab : a ≤ b) (h : upperBounds {a, bᶜ} = {⊤}) :
    a = b := by
  have hL := IsSkewOrthomodularPoset.lowerBounds_eq_of_le hab
  rw [h, lowerBounds_union_top] at hL
  exact lowerBounds_singleton_eq_lowerBounds_iff.mp hL

/-- No skew orthomodular poset contains elements `a < b` whose relative complement pair `{b, aᶜ}`
has greatest lower bound `⊥`. -/
theorem IsSkewOrthomodularPoset.not_exists_lt_and_isGLB_compl_bot {P : Type*} [Orthoposet P]
    [IsSkewOrthomodularPoset P] :
    ¬ ∃ a b : P, a < b ∧ IsGLB {b, aᶜ} ⊥ := by
  rintro ⟨a, b, hab, hglb⟩
  have hbot : lowerBounds {b, aᶜ} = {⊥} := by
    rw [hglb.lowerBounds_eq]
    ext l
    simp only [Set.mem_Iic, Set.mem_singleton_iff, le_bot_iff]
  exact hab.ne (IsSkewOrthomodularPoset.eq_of_le_of_lowerBounds_compl_eq_bot hab.le hbot)

/-- No skew orthomodular poset admits a complement-preserving order embedding of the six-element
benzene ortholattice `BenzeneO6` in which `f .bCompl` and `f .aCompl` meet at `⊥`. -/
theorem IsSkewOrthomodularPoset.not_exists_benzeneO6_embedding {P : Type*} [Orthoposet P]
    [IsSkewOrthomodularPoset P] :
    ¬ ∃ f : BenzeneO6 ↪o P,
      (∀ x : BenzeneO6, f xᶜ = (f x)ᶜ) ∧ IsGLB {f .bCompl, f .aCompl} ⊥ := by
  rintro ⟨f, hcompl, hglb⟩
  have hab : (BenzeneO6.a : BenzeneO6) < BenzeneO6.bCompl :=
    lt_of_le_of_ne (rfl : BenzeneO6.a ≤ BenzeneO6.bCompl) (by decide)
  have hlt : f .a < f .bCompl := f.strictMono hab
  have ha : f .aCompl = (f .a)ᶜ := hcompl .a
  rw [ha] at hglb
  exact IsSkewOrthomodularPoset.not_exists_lt_and_isGLB_compl_bot ⟨f .a, f .bCompl, hlt, hglb⟩

/-- The six-element benzene ortholattice `BenzeneO6` is not a skew orthomodular poset. -/
theorem not_isSkewOrthomodularPoset_benzeneO6 : ¬ IsSkewOrthomodularPoset BenzeneO6 := by
  intro _
  apply IsSkewOrthomodularPoset.not_exists_lt_and_isGLB_compl_bot (P := BenzeneO6)
  have hab : (BenzeneO6.a : BenzeneO6) < BenzeneO6.bCompl :=
    lt_of_le_of_ne (rfl : BenzeneO6.a ≤ BenzeneO6.bCompl) (by decide)
  have hglb : IsGLB ({BenzeneO6.bCompl, BenzeneO6.aᶜ} : Set BenzeneO6) ⊥ :=
    isGLB_pair (a := BenzeneO6.bCompl) (b := BenzeneO6.aᶜ)
  exact ⟨.a, .bCompl, hab, hglb⟩

/-- Every orthomodular poset is a skew orthomodular poset. -/
instance (priority := 100) instIsSkewOrthomodularPosetOfOrthomodularPoset {P : Type*}
    [OrthomodularPoset P] : IsSkewOrthomodularPoset P where
  upperBounds_eq_of_le {x y} hxy := by
    obtain ⟨z, hglb, hlub⟩ := OrthomodularPoset.orthomodular hxy
    have hL : lowerBounds {y, xᶜ} = lowerBounds {z} :=
      lowerBounds_eq_lowerBounds_singleton_iff_isGLB.mpr hglb
    calc upperBounds {y}
      _ = upperBounds {x, z} := (upperBounds_eq_upperBounds_singleton_iff_isLUB.mpr hlub).symm
      _ = upperBounds {x} ∩ upperBounds {z} := by rw [← Set.singleton_union, upperBounds_union]
      _ = upperBounds {x} ∩ upperBounds (lowerBounds {z}) := by
          rw [upperBounds_lowerBounds_singleton]
      _ = upperBounds ({x} ∪ lowerBounds {y, xᶜ}) := by rw [← hL, ← upperBounds_union]

/-- For an orthoposet `P` in which orthogonal pairs possess suprema, Husimi's orthomodular law
holds if and only if `P` is a skew orthomodular poset. -/
theorem orthomodular_iff_isSkewOrthomodularPoset {P : Type*} [Orthoposet P]
    (horth : ∀ ⦃x y : P⦄, Orthoposet.Orthogonal x y → ∃ z : P, IsLUB {x, y} z) :
    (∀ ⦃x y : P⦄, x ≤ y → ∃ z : P, IsGLB {y, xᶜ} z ∧ IsLUB {x, z} y) ↔
      IsSkewOrthomodularPoset P := by
  refine ⟨fun hom ↦ ?_, fun hskew a b hab ↦ ?_⟩
  · let omp : OrthomodularPoset P :=
      { exists_sup_of_le_compl := fun h ↦ horth h
        orthomodular := fun h ↦ hom h }
    exact @instIsSkewOrthomodularPosetOfOrthomodularPoset P omp
  · have hab_orth : Orthoposet.Orthogonal a bᶜ := by
      rw [Orthoposet.orthogonal_iff, Orthoposet.compl_compl]
      exact hab
    obtain ⟨u, hu⟩ := horth hab_orth
    have hz : IsGLB {b, aᶜ} uᶜ := by
      rw [Set.pair_comm]
      exact Orthoposet.isLUB_compl_pair_iff.mp (by simpa only [Orthoposet.compl_compl] using hu)
    have haz_orth : Orthoposet.Orthogonal a uᶜ :=
      Orthoposet.Orthogonal.symm (hz.1 (Set.mem_insert_of_mem b rfl))
    obtain ⟨w, hw⟩ := horth haz_orth
    have hL : lowerBounds {b, aᶜ} = lowerBounds {uᶜ} :=
      lowerBounds_eq_lowerBounds_singleton_iff_isGLB.mpr hz
    have hU : upperBounds {b} = upperBounds {w} := by
      calc upperBounds {b}
        _ = upperBounds ({a} ∪ lowerBounds {b, aᶜ}) := hskew.upperBounds_eq_of_le hab
        _ = upperBounds {a} ∩ upperBounds (lowerBounds {uᶜ}) := by rw [upperBounds_union, hL]
        _ = upperBounds {a} ∩ upperBounds {uᶜ} := by rw [upperBounds_lowerBounds_singleton]
        _ = upperBounds {a, uᶜ} := by rw [← upperBounds_union, Set.singleton_union]
        _ = upperBounds {w} := upperBounds_eq_upperBounds_singleton_iff_isLUB.mpr hw
    have hbw : b = w := upperBounds_singleton_eq_upperBounds_iff.mp hU
    exact ⟨uᶜ, hz, hbw ▸ hw⟩

/-- Upgrades a skew orthomodular poset in which orthogonal pairs admit suprema to an
`OrthomodularPoset`. -/
@[instance_reducible]
def orthomodularPosetOfIsSkewOrthomodularPoset {P : Type*} [Orthoposet P]
    [IsSkewOrthomodularPoset P]
    (horth : ∀ ⦃x y : P⦄, Orthoposet.Orthogonal x y → ∃ z : P, IsLUB {x, y} z) :
    OrthomodularPoset P where
  exists_sup_of_le_compl h := horth h
  orthomodular h := (orthomodular_iff_isSkewOrthomodularPoset horth).mpr inferInstance h

/-- On an orthoposet `P` in which orthogonal pairs admit suprema, `P` extends to an
`OrthomodularPoset` (with the same underlying `Orthoposet` structure) if and only if `P` is a skew
orthomodular poset. -/
theorem nonempty_orthomodularPoset_iff_isSkewOrthomodularPoset {P : Type*} [inst : Orthoposet P]
    (horth : ∀ ⦃x y : P⦄, Orthoposet.Orthogonal x y → ∃ z : P, IsLUB {x, y} z) :
    (∃ omp : OrthomodularPoset P, omp.toOrthoposet = inst) ↔ IsSkewOrthomodularPoset P := by
  refine ⟨fun ⟨omp, homp⟩ ↦ ?_,
    fun hskew ↦ ⟨@orthomodularPosetOfIsSkewOrthomodularPoset P inst hskew horth, rfl⟩⟩
  have hom : ∀ ⦃x y : P⦄, x ≤ y → ∃ z : P, IsGLB {y, xᶜ} z ∧ IsLUB {x, z} y := by
    intro x y hxy
    have hxy' : @LE.le P omp.toPartialOrder.toLE x y := by
      rw [homp]
      exact hxy
    obtain ⟨z, hglb, hlub⟩ := @OrthomodularPoset.orthomodular P omp x y hxy'
    refine ⟨z, ?_, ?_⟩
    · change @IsGLB P omp.toOrthoposet.toPartialOrder.toPreorder.toLE
        {y, @Compl.compl P omp.toOrthoposet.toCompl x} z at hglb
      rwa [homp] at hglb
    · change @IsLUB P omp.toOrthoposet.toPartialOrder.toPreorder.toLE {x, z} y at hlub
      rwa [homp] at hlub
  exact (orthomodular_iff_isSkewOrthomodularPoset horth).mp hom

end SkewOrthomodularCalculus

/-! ### Strong skew orthomodular posets and extremal antichains -/

/-- Equivalence of the upper-cone and lower-cone strong skew orthomodular laws on any orthoposet:
`A ≤ {y} → U(y) = U(A ∪ L({y} ∪ Aᶜ))` holds for all `A, y` if and only if
`{x} ≤ A → L(x) = L(A ∪ U({x} ∪ Aᶜ))` holds for all `A, x`. -/
theorem strongSkewOrthomodular_iff_dual {P : Type*} [Orthoposet P] :
    (∀ (A : Set P) (y : P), Order.SetStrongLe A {y} →
      upperBounds {y} = upperBounds (A ∪ lowerBounds ({y} ∪ (Compl.compl '' A)))) ↔
    (∀ (A : Set P) (x : P), Order.SetStrongLe {x} A →
      lowerBounds {x} = lowerBounds (A ∪ upperBounds ({x} ∪ (Compl.compl '' A)))) := by
  refine ⟨fun h A x hxA ↦ ?_, fun h A y hAy ↦ ?_⟩
  · have hx' : Order.SetStrongLe (Compl.compl '' A) {xᶜ} := by
      rw [Order.setStrongLe_singleton_right, Orthoposet.mem_upperBounds_image_compl_iff]
      exact Order.setStrongLe_singleton_left.mp hxA
    have hc := congrArg (Compl.compl '' ·) (h (Compl.compl '' A) xᶜ hx')
    simpa only [image_compl_upperBounds, image_compl_lowerBounds, image_compl_image_compl,
      Set.image_union, Set.image_singleton, Orthoposet.compl_compl] using hc
  · have hy' : Order.SetStrongLe {yᶜ} (Compl.compl '' A) := by
      rw [Order.setStrongLe_singleton_left, Orthoposet.mem_lowerBounds_image_compl_iff]
      exact Order.setStrongLe_singleton_right.mp hAy
    have hc := congrArg (Compl.compl '' ·) (h (Compl.compl '' A) yᶜ hy')
    simpa only [image_compl_lowerBounds, image_compl_upperBounds, image_compl_image_compl,
      Set.image_union, Set.image_singleton, Orthoposet.compl_compl] using hc

/-- An orthoposet `P` is a *strong skew orthomodular poset* if `Order.SetStrongLe A {y}` implies
`upperBounds {y} = upperBounds (A ∪ lowerBounds ({y} ∪ (Compl.compl '' A)))` for every subset
`A : Set P` and every `y : P`. -/
class IsStrongSkewOrthomodularPoset (P : Type*) [Orthoposet P] : Prop where
  /-- Upper-cone strong skew orthomodular law: `A ≤ y` implies `U(y) = U(A, L(y, Aᶜ))`. -/
  upperBounds_eq_of_setStrongLe :
    ∀ ⦃A : Set P⦄ ⦃y : P⦄, Order.SetStrongLe A {y} →
      upperBounds {y} = upperBounds (A ∪ lowerBounds ({y} ∪ (Compl.compl '' A)))

section StrongSkewOrthomodular

variable (P : Type*) [Orthoposet P]

/-- Definitional unfolding of `IsStrongSkewOrthomodularPoset`. -/
theorem isStrongSkewOrthomodularPoset_def :
    IsStrongSkewOrthomodularPoset P ↔
      ∀ ⦃A : Set P⦄ ⦃y : P⦄, Order.SetStrongLe A {y} →
        upperBounds {y} = upperBounds (A ∪ lowerBounds ({y} ∪ (Compl.compl '' A))) :=
  ⟨fun h ↦ h.upperBounds_eq_of_setStrongLe, fun h ↦ ⟨h⟩⟩

/-- Characterization of `IsStrongSkewOrthomodularPoset`. -/
@[simp, grind =]
theorem isStrongSkewOrthomodularPoset_iff {Q : Type*} [Orthoposet Q] :
    IsStrongSkewOrthomodularPoset Q ↔
      ∀ (A : Set Q) (y : Q), Order.SetStrongLe A {y} →
        upperBounds {y} = upperBounds (A ∪ lowerBounds ({y} ∪ (Compl.compl '' A))) :=
  ⟨fun h _ _ hAy ↦ h.upperBounds_eq_of_setStrongLe hAy,
    fun h ↦ ⟨fun _ _ hAy ↦ h _ _ hAy⟩⟩

end StrongSkewOrthomodular

section StrongSkewOrthomodularCalculus

/-- Upper-cone strong skew orthomodular law phrased directly in terms of `y ∈ upperBounds A`. -/
theorem IsStrongSkewOrthomodularPoset.upperBounds_eq_of_mem_upperBounds {P : Type*}
    [Orthoposet P] [IsStrongSkewOrthomodularPoset P] {A : Set P} {y : P} (hy : y ∈ upperBounds A) :
    upperBounds {y} = upperBounds (A ∪ lowerBounds ({y} ∪ (Compl.compl '' A))) :=
  IsStrongSkewOrthomodularPoset.upperBounds_eq_of_setStrongLe
    (Order.setStrongLe_singleton_right.mpr hy)

/-- Dual lower-cone strong skew orthomodular law: `{x} ≤ A` implies `L(x) = L(A, U(x, Aᶜ))`. -/
theorem IsStrongSkewOrthomodularPoset.lowerBounds_eq_of_setStrongLe {P : Type*} [Orthoposet P]
    [IsStrongSkewOrthomodularPoset P] {A : Set P} {x : P} (hxA : Order.SetStrongLe {x} A) :
    lowerBounds {x} = lowerBounds (A ∪ upperBounds ({x} ∪ (Compl.compl '' A))) :=
  (strongSkewOrthomodular_iff_dual.mp
    fun _ _ hBy ↦ IsStrongSkewOrthomodularPoset.upperBounds_eq_of_setStrongLe hBy) A x hxA

/-- Dual lower-cone strong skew orthomodular law phrased directly in terms of
`x ∈ lowerBounds A`. -/
theorem IsStrongSkewOrthomodularPoset.lowerBounds_eq_of_mem_lowerBounds {P : Type*}
    [Orthoposet P] [IsStrongSkewOrthomodularPoset P] {A : Set P} {x : P} (hx : x ∈ lowerBounds A) :
    lowerBounds {x} = lowerBounds (A ∪ upperBounds ({x} ∪ (Compl.compl '' A))) :=
  IsStrongSkewOrthomodularPoset.lowerBounds_eq_of_setStrongLe
    (Order.setStrongLe_singleton_left.mpr hx)

/-- Constructor for `IsStrongSkewOrthomodularPoset` from the dual lower-cone law. -/
theorem IsStrongSkewOrthomodularPoset.ofDualLaw {P : Type*} [Orthoposet P]
    (h : ∀ ⦃A : Set P⦄ ⦃x : P⦄, Order.SetStrongLe {x} A →
      lowerBounds {x} = lowerBounds (A ∪ upperBounds ({x} ∪ (Compl.compl '' A)))) :
    IsStrongSkewOrthomodularPoset P :=
  ⟨fun _ _ hAy ↦ (strongSkewOrthomodular_iff_dual.mpr fun _ _ hxB ↦ h hxB) _ _ hAy⟩

/-- Every strong skew orthomodular poset is a skew orthomodular poset (specializing `A` to a
singleton `{x}`). -/
instance (priority := 100) instIsSkewOrthomodularPosetOfStrong {P : Type*} [Orthoposet P]
    [IsStrongSkewOrthomodularPoset P] : IsSkewOrthomodularPoset P where
  upperBounds_eq_of_le {x y} hxy := by
    have h := IsStrongSkewOrthomodularPoset.upperBounds_eq_of_setStrongLe
      (Order.setStrongLe_singleton.mpr hxy)
    simpa only [Set.image_singleton, Set.singleton_union] using h

/-- Every orthomodular lattice is a strong skew orthomodular poset. -/
instance (priority := 100) instIsStrongSkewOrthomodularPosetOfComplOrthomodularLattice
    {L : Type*} [ComplOrthomodularLattice L] : IsStrongSkewOrthomodularPoset L where
  upperBounds_eq_of_setStrongLe {A y} hAy := by
    refine Set.Subset.antisymm (fun u hu z hz ↦ ?_) (fun u hu z hz ↦ ?_)
    · have hyu : y ≤ u := hu (Set.mem_singleton y)
      rcases hz with hzA | hzL
      · exact (hAy hzA (Set.mem_singleton y)).trans hyu
      · exact (hzL (Or.inl (Set.mem_singleton y))).trans hyu
    · rw [Set.mem_singleton_iff.mp hz]
      let d : L := y ⊓ (y ⊓ u)ᶜ
      have hd_mem : d ∈ lowerBounds ({y} ∪ (Compl.compl '' A)) := by
        rintro w (hw | ⟨a, ha, rfl⟩)
        · rw [Set.mem_singleton_iff.mp hw]
          exact inf_le_left
        · have hay : a ≤ y := hAy ha (Set.mem_singleton y)
          have hau : a ≤ u := hu (Or.inl ha)
          exact inf_le_right.trans (Ortholattice.compl_anti (le_inf hay hau))
      have hdu : d ≤ u := hu (Or.inr hd_mem)
      have hdyu : d ≤ y ⊓ u := le_inf inf_le_left hdu
      have hd_bot : d = ⊥ :=
        le_bot_iff.mp ((le_inf hdyu inf_le_right).trans (Ortholattice.inf_compl_eq_bot (y ⊓ u)).le)
      have hy_eq : y = (y ⊓ u) ⊔ d := ComplOrthomodularLattice.orthomodular inf_le_left
      rw [hd_bot, sup_bot_eq] at hy_eq
      exact hy_eq.le.trans inf_le_right

/-- The six-element benzene ortholattice `BenzeneO6` is not a strong skew orthomodular poset. -/
theorem not_isStrongSkewOrthomodularPoset_benzeneO6 :
    ¬ IsStrongSkewOrthomodularPoset BenzeneO6 :=
  fun _ ↦ not_isSkewOrthomodularPoset_benzeneO6 inferInstance

/-- In a strong skew orthomodular poset, if `A ≤ {a}` and `lowerBounds ({a} ∪ Aᶜ) = {⊥}`, then `a`
is the supremum of `A`. -/
theorem IsStrongSkewOrthomodularPoset.isLUB_of_setStrongLe_of_lowerBounds_compl_eq_bot {P : Type*}
    [Orthoposet P] [IsStrongSkewOrthomodularPoset P] {A : Set P} {a : P}
    (hAa : Order.SetStrongLe A {a}) (hL : lowerBounds ({a} ∪ (Compl.compl '' A)) = {⊥}) :
    IsLUB A a := by
  have hU := IsStrongSkewOrthomodularPoset.upperBounds_eq_of_setStrongLe hAa
  rw [hL, upperBounds_union_bot] at hU
  exact upperBounds_eq_upperBounds_singleton_iff_isLUB.mp hU.symm

/-- Dual infimum recognition in a strong skew orthomodular poset: if `{a} ≤ A` and
`upperBounds ({a} ∪ Aᶜ) = {⊤}`, then `a` is the infimum of `A`. -/
theorem IsStrongSkewOrthomodularPoset.isGLB_of_setStrongLe_of_upperBounds_compl_eq_top {P : Type*}
    [Orthoposet P] [IsStrongSkewOrthomodularPoset P] {A : Set P} {a : P}
    (haA : Order.SetStrongLe {a} A) (hU : upperBounds ({a} ∪ (Compl.compl '' A)) = {⊤}) :
    IsGLB A a := by
  have hL := IsStrongSkewOrthomodularPoset.lowerBounds_eq_of_setStrongLe haA
  rw [hU, lowerBounds_union_top] at hL
  exact lowerBounds_eq_lowerBounds_singleton_iff_isGLB.mp hL.symm

/-- Under the ascending chain condition (`WellFoundedGT`), replacing any subset `A` by its maximal
elements leaves `upperBounds A` unchanged: `U(A) = U(\mathrm{Max}\,A)`. -/
theorem upperBounds_eq_upperBounds_maximalElements {P : Type*} [PartialOrder P] [WellFoundedGT P]
    (A : Set P) :
    upperBounds A = upperBounds (Order.maximalElements A) :=
  Set.Subset.antisymm (upperBounds_mono_set (Order.maximalElements_subset A))
    (upperBounds_mono_of_isCofinalFor (Order.isCofinalFor_maximalElements_of_subset Set.Subset.rfl))

/-- Under the descending chain condition (`WellFoundedLT`), replacing any subset `A` by its minimal
elements leaves `lowerBounds A` unchanged: `L(A) = L(\mathrm{Min}\,A)`. -/
theorem lowerBounds_eq_lowerBounds_minimalElements {P : Type*} [PartialOrder P] [WellFoundedLT P]
    (A : Set P) :
    lowerBounds A = lowerBounds (Order.minimalElements A) :=
  Set.Subset.antisymm (lowerBounds_mono_set (Order.minimalElements_subset A))
    (lowerBounds_mono_of_isCoinitialFor
      (Order.isCoinitialFor_minimalElements_of_subset Set.Subset.rfl))

/-- In a poset with an antitone involution, complementing the maximal elements of `A` yields the
minimal elements of `Aᶜ`: `(\mathrm{Max}\,A)ᶜ = \mathrm{Min}\,Aᶜ`. -/
theorem image_compl_maximalElements {P : Type*} [PartialOrder P] [Compl P]
    [IsAntitoneInvolution P] (A : Set P) :
    Compl.compl '' Order.maximalElements A = Order.minimalElements (Compl.compl '' A) := by
  ext u
  obtain ⟨v, rfl⟩ := IsAntitoneInvolution.compl_surjective u
  rw [IsAntitoneInvolution.compl_injective.mem_set_image]
  simp only [Order.mem_maximalElements_iff, Order.mem_minimalElements_iff,
    IsAntitoneInvolution.compl_injective.mem_set_image]
  refine ⟨fun ⟨hv, hmax⟩ ↦ ⟨hv, fun w hw hwv ↦ ?_⟩,
    fun ⟨hv, hmin⟩ ↦ ⟨hv, fun q hq hvq ↦ ?_⟩⟩
  · obtain ⟨q, hq, rfl⟩ := hw
    exact congrArg Compl.compl (hmax q hq (IsAntitoneInvolution.compl_le_compl_iff.mp hwv))
  · exact IsAntitoneInvolution.compl_injective
      (hmin qᶜ ⟨q, hq, rfl⟩ (IsAntitoneInvolution.compl_le_compl_iff.mpr hvq))

/-- In a poset with an antitone involution, complementing the minimal elements of `A` yields the
maximal elements of `Aᶜ`: `(\mathrm{Min}\,A)ᶜ = \mathrm{Max}\,Aᶜ`. -/
theorem image_compl_minimalElements {P : Type*} [PartialOrder P] [Compl P]
    [IsAntitoneInvolution P] (A : Set P) :
    Compl.compl '' Order.minimalElements A = Order.maximalElements (Compl.compl '' A) := by
  have h := congrArg (Compl.compl '' ·) (image_compl_maximalElements (Compl.compl '' A))
  simpa only [image_compl_image_compl] using h.symm

/-- Under the ascending chain condition (`WellFoundedGT`), an orthoposet `P` is a strong skew
orthomodular poset if and only if `U(a) = U(A ∪ L({a} ∪ Aᶜ))` holds for every antichain `A` of `P`
and every `a ∈ upperBounds A`. -/
theorem isStrongSkewOrthomodularPoset_iff_antichain {P : Type*} [Orthoposet P] [WellFoundedGT P] :
    IsStrongSkewOrthomodularPoset P ↔
      ∀ ⦃A : Set P⦄, IsAntichain (· ≤ ·) A → ∀ ⦃a : P⦄, a ∈ upperBounds A →
        upperBounds {a} = upperBounds (A ∪ lowerBounds ({a} ∪ (Compl.compl '' A))) := by
  refine ⟨fun h _ _ _ ha ↦ h.upperBounds_eq_of_mem_upperBounds ha, fun hant ↦ ⟨fun A a hAa ↦ ?_⟩⟩
  have : WellFoundedLT P := wellFoundedLT_of_wellFoundedGT
  have ha : a ∈ upperBounds (Order.maximalElements A) := by
    rw [← upperBounds_eq_upperBounds_maximalElements]
    exact Order.setStrongLe_singleton_right.mp hAa
  have hL : lowerBounds ({a} ∪ (Compl.compl '' A)) =
      lowerBounds ({a} ∪ (Compl.compl '' Order.maximalElements A)) := by
    rw [lowerBounds_union, lowerBounds_eq_lowerBounds_minimalElements (Compl.compl '' A),
      ← image_compl_maximalElements, ← lowerBounds_union]
  calc upperBounds {a}
    _ = upperBounds (Order.maximalElements A ∪
          lowerBounds ({a} ∪ (Compl.compl '' Order.maximalElements A))) :=
        hant (Order.isAntichain_maximalElements A) ha
    _ = upperBounds (Order.maximalElements A) ∩
          upperBounds (lowerBounds ({a} ∪ (Compl.compl '' A))) := by rw [upperBounds_union, hL]
    _ = upperBounds (A ∪ lowerBounds ({a} ∪ (Compl.compl '' A))) := by
        rw [← upperBounds_eq_upperBounds_maximalElements, ← upperBounds_union]

end StrongSkewOrthomodularCalculus

/-! ### Distributive and Boolean posets -/

section DistributiveAndBooleanPosets

/-- First Larmerová–Rachůnek distributive cone identity:
`L(U(x, y) ∪ {z}) = L(U(L(x, z) ∪ L(y, z)))`. -/
theorem distributive_lowerBounds_upperBounds_union_singleton {P : Type*} [PartialOrder P]
    [Order.IsDistributivePoset P] (x y z : P) :
    lowerBounds (upperBounds {x, y} ∪ {z}) =
      lowerBounds (upperBounds (lowerBounds {x, z} ∪ lowerBounds {y, z})) :=
  Order.IsDistributivePoset.lowerBounds_upperBounds_union_singleton x y z

/-- Second Larmerová–Rachůnek distributive cone identity:
`U(L(U(x, y) ∪ {z})) = U(L(x, z) ∪ L(y, z))`. -/
theorem distributive_upperBounds_lowerBounds_upperBounds_union_singleton {P : Type*}
    [PartialOrder P] [Order.IsDistributivePoset P] (x y z : P) :
    upperBounds (lowerBounds (upperBounds {x, y} ∪ {z})) =
      upperBounds (lowerBounds {x, z} ∪ lowerBounds {y, z}) := by
  have h := congrArg upperBounds (distributive_lowerBounds_upperBounds_union_singleton x y z)
  rwa [Order.upperBounds_lowerBounds_upperBounds] at h

/-- Third Larmerová–Rachůnek distributive cone identity:
`U(L(x, y) ∪ {z}) = U(L(U(x, z) ∪ U(y, z)))`. -/
theorem distributive_upperBounds_lowerBounds_union_singleton {P : Type*} [PartialOrder P]
    [Order.IsDistributivePoset P] (x y z : P) :
    upperBounds (lowerBounds {x, y} ∪ {z}) =
      upperBounds (lowerBounds (upperBounds {x, z} ∪ upperBounds {y, z})) := by
  simpa only [Set.union_comm, Set.pair_comm z] using
    Order.IsDistributivePoset.upperBounds_singleton_union_lowerBounds z x y

/-- Fourth Larmerová–Rachůnek distributive cone identity:
`L(U(L(x, y) ∪ {z})) = L(U(x, z) ∪ U(y, z))`. -/
theorem distributive_lowerBounds_upperBounds_lowerBounds_union_singleton {P : Type*}
    [PartialOrder P] [Order.IsDistributivePoset P] (x y z : P) :
    lowerBounds (upperBounds (lowerBounds {x, y} ∪ {z})) =
      lowerBounds (upperBounds {x, z} ∪ upperBounds {y, z}) := by
  have h := congrArg lowerBounds (distributive_upperBounds_lowerBounds_union_singleton x y z)
  rwa [Order.lowerBounds_upperBounds_lowerBounds] at h

/-- Equivalence of `Order.IsDistributivePoset P` and all four Larmerová–Rachůnek distributive cone
identities on any partial order `P`. -/
theorem distributivePoset_tfae (P : Type*) [PartialOrder P] :
    List.TFAE
      [Order.IsDistributivePoset P,
       ∀ x y z : P,
         lowerBounds (upperBounds {x, y} ∪ {z}) =
           lowerBounds (upperBounds (lowerBounds {x, z} ∪ lowerBounds {y, z})),
       ∀ x y z : P,
         upperBounds (lowerBounds (upperBounds {x, y} ∪ {z})) =
           upperBounds (lowerBounds {x, z} ∪ lowerBounds {y, z}),
       ∀ x y z : P,
         upperBounds (lowerBounds {x, y} ∪ {z}) =
           upperBounds (lowerBounds (upperBounds {x, z} ∪ upperBounds {y, z})),
       ∀ x y z : P,
         lowerBounds (upperBounds (lowerBounds {x, y} ∪ {z})) =
           lowerBounds (upperBounds {x, z} ∪ upperBounds {y, z})] := by
  tfae_have 1 ↔ 2 := Order.isDistributivePoset_iff
  tfae_have 2 ↔ 3 := by
    refine ⟨fun h x y z ↦ ?_, fun h x y z ↦ ?_⟩
    · have hu := congrArg upperBounds (h x y z)
      rwa [Order.upperBounds_lowerBounds_upperBounds] at hu
    · have hl := congrArg lowerBounds (h x y z)
      rwa [Order.lowerBounds_upperBounds_lowerBounds] at hl
  tfae_have 1 ↔ 4 := by
    rw [Order.isDistributivePoset_iff_upperBounds]
    refine ⟨fun h x y z ↦ ?_, fun h x y z ↦ ?_⟩
    · simpa only [Set.union_comm, Set.pair_comm z] using h z x y
    · simpa only [Set.union_comm, Set.pair_comm x] using h y z x
  tfae_have 4 ↔ 5 := by
    refine ⟨fun h x y z ↦ ?_, fun h x y z ↦ ?_⟩
    · have hl := congrArg lowerBounds (h x y z)
      rwa [Order.lowerBounds_upperBounds_lowerBounds] at hl
    · have hu := congrArg upperBounds (h x y z)
      rwa [Order.upperBounds_lowerBounds_upperBounds] at hu
  tfae_finish

/-- An orthoposet `P` is a *Boolean poset* if its underlying partial order is distributive
(`Order.IsDistributivePoset P`). -/
class IsBooleanPoset (P : Type*) [Orthoposet P] : Prop extends Order.IsDistributivePoset P

/-- Definitional unfolding of `IsBooleanPoset`. -/
theorem isBooleanPoset_def (P : Type*) [Orthoposet P] :
    IsBooleanPoset P ↔ Order.IsDistributivePoset P :=
  ⟨fun h ↦ h.toIsDistributivePoset, fun h ↦ @IsBooleanPoset.mk P _ h⟩

/-- Characterization of `IsBooleanPoset` via the Larmerová–Rachůnek distributive law. -/
@[simp, grind =]
theorem isBooleanPoset_iff {P : Type*} [Orthoposet P] :
    IsBooleanPoset P ↔
      ∀ x y z : P,
        lowerBounds (upperBounds {x, y} ∪ {z}) =
          lowerBounds (upperBounds (lowerBounds {x, z} ∪ lowerBounds {y, z})) :=
  (isBooleanPoset_def P).trans Order.isDistributivePoset_iff

/-- Every distributive orthoposet is a Boolean poset. -/
instance (priority := 100) instIsBooleanPosetOfIsDistributivePoset {P : Type*} [Orthoposet P]
    [Order.IsDistributivePoset P] : IsBooleanPoset P where

/-- Every Boolean algebra forms a Boolean poset via `BooleanAlgebra.toOrtholattice` and
`Order.instIsDistributivePosetOfDistribLattice`. -/
theorem isBooleanPoset_of_booleanAlgebra (B : Type*) [BooleanAlgebra B] : IsBooleanPoset B :=
  inferInstance

/-- The six-element benzene ortholattice `BenzeneO6` is not a Boolean poset. -/
theorem not_isBooleanPoset_benzeneO6 : ¬ IsBooleanPoset BenzeneO6 := by
  intro _
  exact Order.not_isModularPoset_benzeneO6 inferInstance

/-- Greechie's 20-element orthomodular poset `Greechie3x3` is a skew orthomodular poset that is
not a Boolean poset. -/
theorem not_isBooleanPoset_greechie3x3 :
    IsSkewOrthomodularPoset Greechie3x3 ∧ ¬ IsBooleanPoset Greechie3x3 :=
  ⟨inferInstance, fun _ ↦ Order.not_isModularPoset_greechie3x3 inferInstance⟩

/-- Closed linear subspaces of the real Hilbert plane `EuclideanSpace ℝ (Fin 2)` form a strong skew
orthomodular poset that is not a Boolean poset. -/
theorem not_isBooleanPoset_closedSubmodule_euclideanFin2 :
    IsStrongSkewOrthomodularPoset (ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2))) ∧
      ¬ IsBooleanPoset (ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2))) := by
  refine ⟨inferInstance, fun hbool ↦ ?_⟩
  obtain ⟨X, Y, Z, hne⟩ := ClosedSubmodule.not_distrib_closedSubmodule_euclideanFin2
  have hle : (Y ⊔ Z) ⊓ X ≤ (Y ⊓ X) ⊔ (Z ⊓ X) :=
    (Order.isDistributivePoset_iff_inf_sup_le.mp hbool.toIsDistributivePoset) Y Z X
  have hge : (Y ⊓ X) ⊔ (Z ⊓ X) ≤ (Y ⊔ Z) ⊓ X :=
    sup_le (inf_le_inf_right X le_sup_left) (inf_le_inf_right X le_sup_right)
  have heq : X ⊓ (Y ⊔ Z) = (X ⊓ Y) ⊔ (X ⊓ Z) := by
    simpa only [inf_comm] using le_antisymm hle hge
  exact hne heq

end DistributiveAndBooleanPosets

end Papers.arxiv_2502_01266
