module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. I. Danilov, "On the existence of stable
   contract systems", arXiv:2505.12721 (v1), https://arxiv.org/abs/2505.12721. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2505_12721/README.md.
-/

public import PaperLib.Order.PartialOrder.ChoiceFunction.SetPlott

/-!
# Desirability Operators and the Löb Identity

This module formalizes Section 3 ("A digression about desirability") of V. I. Danilov's paper
*On the existence of stable contract systems* (`arXiv:2505.12721v1`) under standard Lean axioms.

Given a choice operator `C : Set X → Set X`, the desirability operator `desirability C` maps each
subset `A : Set X` to the set `{x : X | x ∈ C (insert x A)}` of elements desirable in state `A`.
For any choice function `C`, `desirability C A ∩ A = C A` and `A = C A ↔ A ⊆ desirability C A`.
When `C` is a Plott function, `desirability C` is antitone, invariant under passing from `A` to
`C A`, and satisfies the Löb identity `D (A ∩ D A) = D A`. Conversely, any antitone operator
`D : Set X → Set X` satisfying the Löb identity induces a Plott choice function
`choiceOfDesirability D A = A ∩ D A`, establishing a bijection between Plott choice functions and
abstract desirability operators (`IsDesirabilityOp`).

## Main declarations

- `Papers.arxiv_2505_12721.desirability`,
  `Papers.arxiv_2505_12721.desirability_def`,
  `Papers.arxiv_2505_12721.desirability_apply`,
  `Papers.arxiv_2505_12721.mem_desirability_iff`,
  `Papers.arxiv_2505_12721.mem_desirability_of_mem_choice`,
  `Papers.arxiv_2505_12721.choice_subset_desirability`: desirability operator and basic API.
- `Papers.arxiv_2505_12721.desirability_inter_self`,
  `Papers.arxiv_2505_12721.self_inter_desirability`,
  `Papers.arxiv_2505_12721.eq_choice_iff_subset_desirability`,
  `Papers.arxiv_2505_12721.choice_eq_self_iff_subset_desirability`:
  intersection and fixed-point characterizations.
- `Papers.arxiv_2505_12721.desirability_subset_of_subset`,
  `Papers.arxiv_2505_12721.desirability_anti`,
  `Papers.arxiv_2505_12721.desirability_choice_of_isPathIndependent`,
  `Papers.arxiv_2505_12721.desirability_choice`,
  `Papers.arxiv_2505_12721.desirability_loeb`,
  `Papers.arxiv_2505_12721.desirability_loeb_left`:
  antimonotonicity, choice invariance, and the Löb identity.
- `Papers.arxiv_2505_12721.IsDesirabilityOp`,
  `Papers.arxiv_2505_12721.choiceOfDesirability`,
  `Papers.arxiv_2505_12721.isDesirabilityOp_desirability`,
  `Papers.arxiv_2505_12721.isChoiceFun_choiceOfDesirability`,
  `Papers.arxiv_2505_12721.isSubstitutable_choiceOfDesirability`,
  `Papers.arxiv_2505_12721.isConsistent_choiceOfDesirability`,
  `Papers.arxiv_2505_12721.isPlott_choiceOfDesirability`,
  `Papers.arxiv_2505_12721.desirability_choiceOfDesirability`,
  `Papers.arxiv_2505_12721.choiceOfDesirability_desirability`,
  `Papers.arxiv_2505_12721.isPlott_iff_isDesirabilityOp_desirability`:
  abstract desirability operators and the bijection with Plott choice functions.
- `Papers.arxiv_2505_12721.mem_desirability_maximalChoice_iff`,
  `Papers.arxiv_2505_12721.isDesirabilityOp_desirability_maximalChoice`,
  `Papers.arxiv_2505_12721.exists_nonconstant_isDesirabilityOp_bool`:
  non-vacuity instantiation on posets and `Bool`.

## Source correspondence

- `main.tex` (`arXiv:2505.12721v1`, Section 3, lines 86–123):
  - Line 90 (desirability operator): `desirability`, `desirability_def`, `desirability_apply`,
    `mem_desirability_iff`, `mem_desirability_of_mem_choice`, `choice_subset_desirability`.
  - Lines 92–94 (Lemma 1 and Consequence): `desirability_inter_self`, `self_inter_desirability`,
    `eq_choice_iff_subset_desirability`, `choice_eq_self_iff_subset_desirability`.
  - Lines 98–102 (Lemma 2): `desirability_subset_of_subset`, `desirability_anti`,
    `desirability_choice_of_isPathIndependent`, `desirability_choice`.
  - Lines 104–108 (Eq. (2)): `desirability_loeb`, `desirability_loeb_left`.
  - Lines 110–122 (characterization of desirability operators): `IsDesirabilityOp`,
    `choiceOfDesirability`, `isDesirabilityOp_desirability`,
    `isChoiceFun_choiceOfDesirability`, `isSubstitutable_choiceOfDesirability`,
    `isConsistent_choiceOfDesirability`, `isPlott_choiceOfDesirability`,
    `desirability_choiceOfDesirability`, `choiceOfDesirability_desirability`,
    `isPlott_iff_isDesirabilityOp_desirability`.
-/

public section

namespace Papers.arxiv_2505_12721

open PaperLib.Order.SetChoice

/-! ### The Desirability Operator -/

section Desirability

variable {X : Type*}

/-- The desirability operator associated with a set operator `C : Set X → Set X`: an element
`x : X` is desirable in state `A` when `x ∈ C (insert x A)`. -/
def desirability (C : Set X → Set X) (A : Set X) : Set X :=
  {x : X | x ∈ C (insert x A)}

/-- Definitional presentation of `desirability`. -/
lemma desirability_def (C : Set X → Set X) :
    desirability C = fun A : Set X ↦ {x : X | x ∈ C (insert x A)} := by
  rfl

/-- Applied evaluation of `desirability`. -/
lemma desirability_apply (C : Set X → Set X) (A : Set X) :
    desirability C A = {x : X | x ∈ C (insert x A)} := by
  rfl

/-- Membership criterion for `desirability C A`. -/
@[simp, grind =]
lemma mem_desirability_iff {C : Set X → Set X} {A : Set X} {x : X} :
    x ∈ desirability C A ↔ x ∈ C (insert x A) := by
  rfl

/-- Any element chosen from `A` by a choice function `C` is desirable in state `A`. -/
lemma mem_desirability_of_mem_choice {C : Set X → Set X} (hC : IsChoiceFun C)
    {A : Set X} {x : X} (hx : x ∈ C A) : x ∈ desirability C A := by
  rw [mem_desirability_iff, Set.insert_eq_self.mpr (hC.mem hx)]
  exact hx

/-- For any choice function `C`, `C A` is contained in `desirability C A`. -/
lemma choice_subset_desirability {C : Set X → Set X} (hC : IsChoiceFun C) (A : Set X) :
    C A ⊆ desirability C A :=
  fun _ hx ↦ mem_desirability_of_mem_choice hC hx

end Desirability

/-! ### Intersection Characterization and Fixed Points -/

section Intersection

variable {X : Type*}

/-- For any choice function `C`, intersecting `desirability C A` with `A` recovers `C A`. -/
theorem desirability_inter_self {C : Set X → Set X} (hC : IsChoiceFun C) (A : Set X) :
    desirability C A ∩ A = C A := by
  ext x
  simp only [Set.mem_inter_iff, mem_desirability_iff]
  constructor
  · rintro ⟨hxD, hxA⟩
    rwa [Set.insert_eq_self.mpr hxA] at hxD
  · intro hxC
    have hxA : x ∈ A := hC.mem hxC
    exact ⟨by rwa [Set.insert_eq_self.mpr hxA], hxA⟩

/-- Symmetric form of the intersection identity: `A ∩ desirability C A = C A`. -/
theorem self_inter_desirability {C : Set X → Set X} (hC : IsChoiceFun C) (A : Set X) :
    A ∩ desirability C A = C A := by
  rw [Set.inter_comm, desirability_inter_self hC A]

/-- Fixed-point criterion for a choice function `C`: `A = C A` if and only if
`A ⊆ desirability C A`. -/
theorem eq_choice_iff_subset_desirability {C : Set X → Set X} (hC : IsChoiceFun C) (A : Set X) :
    A = C A ↔ A ⊆ desirability C A := by
  rw [← desirability_inter_self hC A, eq_comm, Set.inter_eq_right]

/-- Symmetric fixed-point criterion: `C A = A` if and only if `A ⊆ desirability C A`. -/
theorem choice_eq_self_iff_subset_desirability {C : Set X → Set X} (hC : IsChoiceFun C)
    (A : Set X) : C A = A ↔ A ⊆ desirability C A := by
  rw [eq_comm, eq_choice_iff_subset_desirability hC A]

end Intersection

/-! ### Antimonotonicity, Choice Invariance, and the Löb Identity -/

section Loeb

variable {X : Type*}

/-- Substitutability implies antimonotonicity of the desirability operator: if `A ⊆ B`, then
`desirability C B ⊆ desirability C A`. -/
theorem desirability_subset_of_subset {C : Set X → Set X} (hC : IsSubstitutable C)
    {A B : Set X} (hAB : A ⊆ B) : desirability C B ⊆ desirability C A := by
  intro x hx
  exact hC.mem_of_mem_of_subset (Set.insert_subset_insert hAB) hx (Set.mem_insert x A)

/-- For any substitutable operator `C`, `desirability C` is antitone. -/
theorem desirability_anti {C : Set X → Set X} (hC : IsSubstitutable C) :
    Antitone (desirability C) :=
  fun _ _ hAB ↦ desirability_subset_of_subset hC hAB

/-- One-sided path independence implies that `desirability C` is invariant under replacing `A`
by `C A`. -/
theorem desirability_choice_of_isPathIndependent {C : Set X → Set X} (hC : IsPathIndependent C)
    (A : Set X) : desirability C (C A) = desirability C A := by
  ext x
  rw [mem_desirability_iff, mem_desirability_iff, ← Set.union_singleton,
    ← Set.union_singleton, hC.apply_union A {x}]

/-- For any Plott function `C`, `desirability C (C A) = desirability C A`. -/
theorem desirability_choice {C : Set X → Set X} (hC : IsPlott C) (A : Set X) :
    desirability C (C A) = desirability C A :=
  desirability_choice_of_isPathIndependent hC.isPathIndependent A

/-- The Löb identity for Plott functions: `desirability C (A ∩ desirability C A) =
desirability C A`. -/
theorem desirability_loeb {C : Set X → Set X} (hC : IsPlott C) (A : Set X) :
    desirability C (A ∩ desirability C A) = desirability C A := by
  rw [self_inter_desirability hC.isChoiceFun A, desirability_choice hC A]

/-- Symmetric form of the Löb identity:
`desirability C (desirability C A ∩ A) = desirability C A`. -/
theorem desirability_loeb_left {C : Set X → Set X} (hC : IsPlott C) (A : Set X) :
    desirability C (desirability C A ∩ A) = desirability C A := by
  rw [Set.inter_comm, desirability_loeb hC A]

end Loeb

/-! ### Abstract Desirability Operators and Equivalence with Plott Functions -/

section Characterization

variable {X : Type*}

/-- An abstract *desirability operator* on `Set X` is an antitone operator `D : Set X → Set X`
satisfying the Löb identity `D (A ∩ D A) = D A` for all `A : Set X`. -/
def IsDesirabilityOp (D : Set X → Set X) : Prop :=
  Antitone D ∧ ∀ A : Set X, D (A ∩ D A) = D A

/-- Definitional equality for `IsDesirabilityOp`. -/
lemma isDesirabilityOp_def (D : Set X → Set X) :
    IsDesirabilityOp D = (Antitone D ∧ ∀ A : Set X, D (A ∩ D A) = D A) := by
  rfl

/-- Characterization of `IsDesirabilityOp`. -/
@[simp, grind =]
lemma isDesirabilityOp_iff {D : Set X → Set X} :
    IsDesirabilityOp D ↔ Antitone D ∧ ∀ A : Set X, D (A ∩ D A) = D A := by
  rfl

/-- Antimonotonicity projection from `IsDesirabilityOp`. -/
lemma IsDesirabilityOp.anti {D : Set X → Set X} (hD : IsDesirabilityOp D) : Antitone D :=
  hD.1

/-- Inclusion projection from `IsDesirabilityOp`: `A ⊆ B` implies `D B ⊆ D A`. -/
lemma IsDesirabilityOp.subset_of_subset {D : Set X → Set X} (hD : IsDesirabilityOp D)
    {A B : Set X} (hAB : A ⊆ B) : D B ⊆ D A :=
  hD.1 hAB

/-- Löb identity projection from `IsDesirabilityOp`: `D (A ∩ D A) = D A`. -/
lemma IsDesirabilityOp.loeb {D : Set X → Set X} (hD : IsDesirabilityOp D) (A : Set X) :
    D (A ∩ D A) = D A :=
  hD.2 A

/-- The choice operator induced by a set operator `D : Set X → Set X`, mapping each menu `A`
to `A ∩ D A`. -/
def choiceOfDesirability (D : Set X → Set X) (A : Set X) : Set X :=
  A ∩ D A

/-- Definitional presentation of `choiceOfDesirability`. -/
lemma choiceOfDesirability_def (D : Set X → Set X) :
    choiceOfDesirability D = fun A : Set X ↦ A ∩ D A := by
  rfl

/-- Evaluation of `choiceOfDesirability` on a subset `A : Set X`. -/
@[simp, grind =]
lemma choiceOfDesirability_apply (D : Set X → Set X) (A : Set X) :
    choiceOfDesirability D A = A ∩ D A := by
  rfl

/-- Membership criterion for `choiceOfDesirability`. -/
lemma mem_choiceOfDesirability_iff {D : Set X → Set X} {A : Set X} {x : X} :
    x ∈ choiceOfDesirability D A ↔ x ∈ A ∧ x ∈ D A := by
  simp

/-- The desirability operator of a Plott choice function is an abstract desirability operator. -/
theorem isDesirabilityOp_desirability {C : Set X → Set X} (hC : IsPlott C) :
    IsDesirabilityOp (desirability C) :=
  ⟨desirability_anti hC.isSubstitutable, desirability_loeb hC⟩

/-- For any operator `D : Set X → Set X`, `choiceOfDesirability D` is a choice function. -/
theorem isChoiceFun_choiceOfDesirability (D : Set X → Set X) :
    IsChoiceFun (choiceOfDesirability D) :=
  isChoiceFun_iff.mpr fun _ ↦ Set.inter_subset_left

/-- For any antitone operator `D : Set X → Set X`, `choiceOfDesirability D` is substitutable. -/
theorem isSubstitutable_choiceOfDesirability {D : Set X → Set X} (hD : Antitone D) :
    IsSubstitutable (choiceOfDesirability D) := by
  rw [isSubstitutable_iff]
  intro A B hAB
  calc
    choiceOfDesirability D B ∩ A = (A ∩ B) ∩ D B := by
      rw [choiceOfDesirability_apply, Set.inter_comm _ A, ← Set.inter_assoc]
    _ = A ∩ D B := by rw [Set.inter_eq_left.mpr hAB]
    _ ⊆ A ∩ D A := Set.inter_subset_inter_right A (hD hAB)
    _ = choiceOfDesirability D A := (choiceOfDesirability_apply D A).symm

/-- For any desirability operator `D`, `choiceOfDesirability D` satisfies consistency. -/
theorem isConsistent_choiceOfDesirability {D : Set X → Set X} (hD : IsDesirabilityOp D) :
    IsConsistent (choiceOfDesirability D) := by
  rw [isConsistent_iff]
  intro A B hCA hBA
  have hDA_le_DB : D A ⊆ D B := hD.anti hBA
  have hDB_le_DCA : D B ⊆ D (choiceOfDesirability D A) := hD.anti hCA
  have hDCA_eq_DA : D (choiceOfDesirability D A) = D A := by
    rw [choiceOfDesirability_apply]
    exact hD.loeb A
  have hDB_eq_DA : D B = D A :=
    Set.Subset.antisymm (hDB_le_DCA.trans hDCA_eq_DA.le) hDA_le_DB
  refine Set.Subset.antisymm ?_ ?_
  · have hsub := (isSubstitutable_choiceOfDesirability hD.anti).inter_subset hBA
    rwa [Set.inter_eq_left.mpr hCA] at hsub
  · rw [choiceOfDesirability_apply, choiceOfDesirability_apply, hDB_eq_DA]
    exact Set.inter_subset_inter_left (D A) hBA

/-- For any desirability operator `D`, `choiceOfDesirability D` is a Plott choice function. -/
theorem isPlott_choiceOfDesirability {D : Set X → Set X} (hD : IsDesirabilityOp D) :
    IsPlott (choiceOfDesirability D) :=
  isPlott_iff.mpr
    ⟨isChoiceFun_choiceOfDesirability D, isConsistent_choiceOfDesirability hD,
      isSubstitutable_choiceOfDesirability hD.anti⟩

/-- Elementwise round-trip identity: for a desirability operator `D`, `x` is desirable for
`choiceOfDesirability D` in state `A` if and only if `x ∈ D A`. -/
theorem mem_desirability_choiceOfDesirability_iff {D : Set X → Set X} (hD : IsDesirabilityOp D)
    {A : Set X} {x : X} :
    x ∈ desirability (choiceOfDesirability D) A ↔ x ∈ D A := by
  simp only [mem_desirability_iff, choiceOfDesirability_apply, Set.mem_inter_iff,
    Set.mem_insert_iff, true_or, true_and]
  constructor
  · intro hx
    exact hD.anti (Set.subset_insert x A) hx
  · intro hx
    by_contra hx'
    have hsub : insert x A ∩ D (insert x A) ⊆ A := by
      rintro y ⟨rfl | hyA, hyD⟩
      · exact (hx' hyD).elim
      · exact hyA
    have hD_le : D A ⊆ D (insert x A) := by
      rw [← hD.loeb (insert x A)]
      exact hD.anti hsub
    exact hx' (hD_le hx)

/-- Left inverse of the correspondence: `desirability (choiceOfDesirability D) = D` for every
desirability operator `D`. -/
theorem desirability_choiceOfDesirability {D : Set X → Set X} (hD : IsDesirabilityOp D) :
    desirability (choiceOfDesirability D) = D := by
  ext A x
  exact mem_desirability_choiceOfDesirability_iff hD

/-- Right inverse of the correspondence: `choiceOfDesirability (desirability C) = C` for every
choice function `C`. -/
theorem choiceOfDesirability_desirability {C : Set X → Set X} (hC : IsChoiceFun C) :
    choiceOfDesirability (desirability C) = C := by
  ext A x
  rw [choiceOfDesirability_apply, self_inter_desirability hC A]

/-- Characterization of Plott functions via desirability: `C` is a Plott function if and only if
`C` is a choice function whose desirability operator satisfies `IsDesirabilityOp`. -/
theorem isPlott_iff_isDesirabilityOp_desirability {C : Set X → Set X} :
    IsPlott C ↔ IsChoiceFun C ∧ IsDesirabilityOp (desirability C) := by
  constructor
  · intro hC
    exact ⟨hC.isChoiceFun, isDesirabilityOp_desirability hC⟩
  · rintro ⟨hCc, hD⟩
    rw [← choiceOfDesirability_desirability hCc]
    exact isPlott_choiceOfDesirability hD

end Characterization

/-! ### Non-Vacuity on Ordered Sets -/

section NonVacuity

/-- For maximal-element choice on a partial order `P`, `x` is desirable in state `A` if and only
if no element of `A` is strictly greater than `x`. -/
theorem mem_desirability_maximalChoice_iff {P : Type*} [PartialOrder P] {A : Set P} {x : P} :
    x ∈ desirability (maximalChoice P) A ↔ ∀ y ∈ A, ¬ (x < y) := by
  simp only [mem_desirability_iff, mem_maximalChoice_iff, Maximal, Set.mem_insert_iff,
    true_or, true_and, forall_eq_or_imp]
  refine ⟨fun ⟨_, hA⟩ y hy hxy ↦ hxy.not_ge (hA y hy hxy.le), fun hA ↦ ⟨fun _ ↦ le_rfl, ?_⟩⟩
  intro y hy hxy
  exact le_of_eq (hxy.eq_of_not_lt (hA y hy)).symm

/-- On any well-founded-above preorder `P`, `desirability (maximalChoice P)` is an abstract
desirability operator. -/
theorem isDesirabilityOp_desirability_maximalChoice (P : Type*) [Preorder P]
    [WellFoundedGT P] : IsDesirabilityOp (desirability (maximalChoice P)) :=
  isDesirabilityOp_desirability (isPlott_maximalChoice P)

/-- On `Bool` (ordered by `false < true`), every element is desirable in state `∅`. -/
theorem desirability_maximalChoice_bool_empty :
    desirability (maximalChoice Bool) ∅ = Set.univ := by
  ext x
  rw [mem_desirability_maximalChoice_iff]
  simp

/-- On `Bool`, only `true` is desirable in state `{true}`. -/
theorem desirability_maximalChoice_bool_singleton_true :
    desirability (maximalChoice Bool) ({true} : Set Bool) = {true} := by
  ext x
  rw [mem_desirability_maximalChoice_iff]
  cases x <;> simp

/-- Non-vacuity witness: there exists a non-constant desirability operator on `Bool`. -/
theorem exists_nonconstant_isDesirabilityOp_bool :
    ∃ D : Set Bool → Set Bool, IsDesirabilityOp D ∧ D ∅ ≠ D {true} := by
  refine ⟨desirability (maximalChoice Bool), isDesirabilityOp_desirability_maximalChoice Bool, ?_⟩
  rw [desirability_maximalChoice_bool_empty, desirability_maximalChoice_bool_singleton_true]
  intro h
  have hmem : false ∈ ({true} : Set Bool) := h ▸ Set.mem_univ false
  simp at hmem

end NonVacuity

end Papers.arxiv_2505_12721
