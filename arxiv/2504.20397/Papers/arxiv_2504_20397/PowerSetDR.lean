module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Stokes, "On DR-semigroups satisfying
   the ample conditions", arXiv:2504.20397, https://arxiv.org/abs/2504.20397. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_20397.AmpleConditions

/-!
# Power Set DR-Semigroups, Bideterministic Elements, and Partial Isometries

The power set DR-semigroup `P(C)` of a partial category `C` with partially ordered projections
`D(C)`, commutativity of its projections via intersection, the DR-subsemigroup `B(C)` of
bideterministic elements and its order-equivalence characterization, the DR-subsemigroup `PI(C)`
of partial isometries satisfying the ample conditions, and the non-DRC witness `PI(P_5)` with
discrete projection order from Sections 1.2 and 3.3 of Tim Stokes, *On DR-semigroups satisfying
the ample conditions* (`arXiv:2504.20397`).

## Main declarations

- `PowerSet`, `PowerSet.equivSet`, `PowerSet.instMembership`, `PowerSet.instInter`,
  `PowerSet.instDRSemigroup`, `PowerSet.mem_mul_iff`, `PowerSet.mem_dom_iff`,
  `PowerSet.mem_ran_iff`, `PowerSet.mem_projections_iff`, `PowerSet.proj_mul_eq_inter`,
  `PowerSet.projectionsCommute`.
- `PowerSet.bideterministicSubsemigroup`, `PowerSet.bideterministicDRSemigroup`,
  `PowerSet.isAmple_bideterministic`, `PowerSet.mem_bideterministic_iff`.
- `PowerSet.IsPartialIsometry`, `PowerSet.isPartialIsometry_iff_ran`, `partialIsometries`,
  `mem_partialIsometries_of_mem_projections`, `partialIsometriesDRSemigroup`,
  `isAmple_partialIsometries`.
- `discretePartialOrder`, `not_isDRCSemigroup_partialIsometries_boundedIntFive`,
  `exists_partialIsometries_not_isDRCSemigroup`.

## Source correspondence

- `DRampleRev.tex` Section 1.2 (L157–177), Prop 1.4:
  `PowerSet`, `PowerSet.equivSet`, `PowerSet.instDRSemigroup`, `PowerSet.mem_projections_iff`,
  `PowerSet.proj_mul_eq_inter`, `PowerSet.projectionsCommute`.
- `DRampleRev.tex` Section 3.3 (L294–319):
  - `B(C)` & Prop `\ref{bidet}` (Prop 3.2): `PowerSet.bideterministicSubsemigroup`,
    `PowerSet.bideterministicDRSemigroup`, `PowerSet.isAmple_bideterministic`,
    `PowerSet.mem_bideterministic_iff`.
  - `PI(C)` & Prop 3.3: `PowerSet.IsPartialIsometry`, `PowerSet.isPartialIsometry_iff_ran`,
    `partialIsometries`, `mem_partialIsometries_of_mem_projections`,
    `partialIsometriesDRSemigroup`, `isAmple_partialIsometries`.
  - `PI(P_5)` counterexample: `discretePartialOrder`,
    `not_isDRCSemigroup_partialIsometries_boundedIntFive`,
    `exists_partialIsometries_not_isDRCSemigroup`.
-/

public section

namespace Papers.arxiv_2504_20397

universe u

/-! ### Power Set DR-Semigroup `P(C)` -/

/-- Wrapper type for the power set `P(C)` of a partial category `C` equipped with a partial
order `ord` on its projections `D(C)`, carrying the power set DR-semigroup structure. -/
@[ext] structure PowerSet {C : Type u} (P : PartialCategory C)
    (ord : PartialOrder P.projections) : Type u where
  /-- Underlying subset of `C`. -/
  toSet : Set C

namespace PowerSet

section Core

variable {C : Type u} {P : PartialCategory C} {ord : PartialOrder P.projections}

/-- Membership of elements of `C` in elements of `PowerSet P ord`. -/
instance instMembership : Membership C (PowerSet P ord) where
  mem A x := x ∈ A.toSet

lemma mem_def (x : C) (A : PowerSet P ord) : (x ∈ A) = (x ∈ A.toSet) := by rfl

@[simp, grind =]
lemma mem_mk {x : C} {s : Set C} : x ∈ (⟨s⟩ : PowerSet P ord) ↔ x ∈ s := by rfl

@[simp, grind =]
lemma mem_toSet_iff {x : C} {A : PowerSet P ord} : x ∈ A.toSet ↔ x ∈ A := by rfl

lemma ext_mem {A B : PowerSet P ord} (h : ∀ x : C, x ∈ A ↔ x ∈ B) : A = B := by
  ext x; exact h x

/-- Canonical equivalence between `PowerSet P ord` and `Set C`. -/
def equivSet (P : PartialCategory C) (ord : PartialOrder P.projections) :
    PowerSet P ord ≃ Set C where
  toFun := toSet
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl

lemma equivSet_def : equivSet P ord = ⟨toSet, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩ := by rfl

@[simp, grind =]
lemma equivSet_apply (A : PowerSet P ord) : equivSet P ord A = A.toSet := by rfl

@[simp, grind =]
lemma equivSet_symm_apply (s : Set C) : (equivSet P ord).symm s = ⟨s⟩ := by rfl

/-- Intersection of elements of `PowerSet P ord`. -/
instance instInter : Inter (PowerSet P ord) where
  inter A B := ⟨A.toSet ∩ B.toSet⟩

lemma inter_def (A B : PowerSet P ord) : A ∩ B = ⟨A.toSet ∩ B.toSet⟩ := by rfl

@[simp, grind =]
lemma mem_inter_iff {x : C} {A B : PowerSet P ord} : x ∈ A ∩ B ↔ x ∈ A ∧ x ∈ B := by rfl

lemma toSet_inter (A B : PowerSet P ord) : (A ∩ B).toSet = A.toSet ∩ B.toSet := by rfl

end Core

section DRStructure

variable {C : Type u}

private lemma eq_of_comp?_proj_left {P : PartialCategory C} {e a c : C}
    (he : e ∈ P.projections) (h : P.comp? e a = some c) : e = P.dom a ∧ c = a := by
  have hed : e = P.dom a := (P.ran_eq_self_of_mem_projections he).symm.trans
    (P.ran_eq_dom_of_comp (Option.isSome_iff_exists.mpr ⟨_, h⟩))
  rw [hed, P.dom_comp?] at h
  exact ⟨hed, (Option.some.inj h).symm⟩

private lemma eq_of_comp?_proj_right {P : PartialCategory C} {a e c : C}
    (he : e ∈ P.projections) (h : P.comp? a e = some c) : e = P.ran a ∧ c = a := by
  have her : e = P.ran a := ((P.ran_eq_dom_of_comp (Option.isSome_iff_exists.mpr ⟨_, h⟩)).trans
    (P.dom_eq_self_of_mem_projections he)).symm
  rw [her, P.comp?_ran] at h
  exact ⟨her, (Option.some.inj h).symm⟩

private lemma mul_eq_inter_of_subset_projections (P : PartialCategory C) {E F : Set C}
    (hE : E ⊆ P.projections) (hF : F ⊆ P.projections) :
    {c : C | ∃ a ∈ E, ∃ b ∈ F, P.comp? a b = some c} = E ∩ F := by
  ext c; constructor
  · rintro ⟨e, heE, f, hfF, hef⟩
    rcases eq_of_comp?_proj_left (hE heE) hef with ⟨hed, rfl⟩
    rw [P.dom_eq_self_of_mem_projections (hF hfF)] at hed
    exact ⟨hed ▸ heE, hfF⟩
  · rintro ⟨hcE, hcF⟩
    exact ⟨c, hcE, c, hcF, P.comp?_self_of_mem_projections (hE hcE)⟩

private lemma dom_mul_subset_dom (P : PartialCategory C) (ord : PartialOrder P.projections)
    (A B : Set C) :
    {e : C | ∃ he : e ∈ P.projections,
      ∃ c ∈ {c : C | ∃ a ∈ A, ∃ b ∈ B, P.comp? a b = some c},
        ord.le ⟨e, he⟩ ⟨P.dom c, P.dom_mem_projections c⟩} ⊆
      {e : C | ∃ he : e ∈ P.projections, ∃ a ∈ A,
        ord.le ⟨e, he⟩ ⟨P.dom a, P.dom_mem_projections a⟩} := by
  rintro e ⟨he, c, ⟨a, ha, _, _, hab⟩, hle⟩
  exact ⟨he, a, ha, (Subtype.ext (P.dom_eq_of_comp?_eq_some hab) :
    (⟨P.dom c, P.dom_mem_projections c⟩ : P.projections) =
      ⟨P.dom a, P.dom_mem_projections a⟩) ▸ hle⟩

private lemma ran_mul_subset_ran (P : PartialCategory C) (ord : PartialOrder P.projections)
    (A B : Set C) :
    {e : C | ∃ he : e ∈ P.projections,
      ∃ c ∈ {c : C | ∃ a ∈ A, ∃ b ∈ B, P.comp? a b = some c},
        ord.le ⟨e, he⟩ ⟨P.ran c, P.ran_mem_projections c⟩} ⊆
      {e : C | ∃ he : e ∈ P.projections, ∃ b ∈ B,
        ord.le ⟨e, he⟩ ⟨P.ran b, P.ran_mem_projections b⟩} := by
  rintro e ⟨he, c, ⟨_, _, b, hb, hab⟩, hle⟩
  exact ⟨he, b, hb, (Subtype.ext (P.ran_eq_of_comp?_eq_some hab) :
    (⟨P.ran c, P.ran_mem_projections c⟩ : P.projections) =
      ⟨P.ran b, P.ran_mem_projections b⟩) ▸ hle⟩

/-- The power set `P(C)` of a partial category with partially ordered `D(C)` forms a
DR-semigroup with subset product `AB = {a ∘ b | a ∈ A, b ∈ B}`,
`D(A) = {e ∈ D(C) | ∃ a ∈ A, e ≤ D(a)}`, and `R(A) = {e ∈ D(C) | ∃ a ∈ A, e ≤ R(a)}`. -/
instance instDRSemigroup (P : PartialCategory C) (ord : PartialOrder P.projections) :
    DRSemigroup (PowerSet P ord) where
  mul A B := ⟨{c : C | ∃ a ∈ A.toSet, ∃ b ∈ B.toSet, P.comp? a b = some c}⟩
  mul_assoc A B D := by
    apply PowerSet.ext; ext c; constructor
    · rintro ⟨ab, ⟨a, ha, b, hb, hab⟩, d, hd, hcd⟩
      have hbind : (P.comp? a b).bind (P.comp? · d) = some c := by simp [hab, hcd]
      rw [← P.comp?_assoc] at hbind
      cases hbd : P.comp? b d with
      | none => simp [hbd] at hbind
      | some bd =>
        simp only [hbd, Option.bind_some] at hbind
        exact ⟨a, ha, bd, ⟨b, hb, d, hd, hbd⟩, hbind⟩
    · rintro ⟨a, ha, bd, ⟨b, hb, d, hd, hbd⟩, hcd⟩
      have hbind : (P.comp? b d).bind (P.comp? a ·) = some c := by simp [hbd, hcd]
      rw [P.comp?_assoc] at hbind
      cases hab : P.comp? a b with
      | none => simp [hab] at hbind
      | some ab =>
        simp only [hab, Option.bind_some] at hbind
        exact ⟨ab, ⟨a, ha, b, hb, hab⟩, d, hd, hbind⟩
  dom A := ⟨{e : C | ∃ he : e ∈ P.projections, ∃ a ∈ A.toSet,
    ord.le ⟨e, he⟩ ⟨P.dom a, P.dom_mem_projections a⟩}⟩
  ran A := ⟨{e : C | ∃ he : e ∈ P.projections, ∃ a ∈ A.toSet,
    ord.le ⟨e, he⟩ ⟨P.ran a, P.ran_mem_projections a⟩}⟩
  dom_mul A := by
    apply PowerSet.ext; ext c; constructor
    · rintro ⟨e, ⟨he, _⟩, a, ha, hea⟩
      rcases eq_of_comp?_proj_left he hea with ⟨_, rfl⟩; exact ha
    · intro hc
      exact ⟨P.dom c, ⟨P.dom_mem_projections c, c, hc, ord.le_refl _⟩, c, hc, P.dom_comp? c⟩
  mul_ran A := by
    apply PowerSet.ext; ext c; constructor
    · rintro ⟨a, ha, e, ⟨he, _⟩, hae⟩
      rcases eq_of_comp?_proj_right he hae with ⟨_, rfl⟩; exact ha
    · intro hc
      exact ⟨c, hc, P.ran c, ⟨P.ran_mem_projections c, c, hc, ord.le_refl _⟩, P.comp?_ran c⟩
  ran_dom A := by
    apply PowerSet.ext; ext e; constructor
    · rintro ⟨he, d, ⟨hd, a, ha, hda⟩, hed⟩
      have hr : (⟨P.ran d, P.ran_mem_projections d⟩ : P.projections) = ⟨d, hd⟩ :=
        Subtype.ext (P.ran_eq_self_of_mem_projections hd)
      exact ⟨he, a, ha, ord.le_trans _ _ _ (hr ▸ hed) hda⟩
    · rintro ⟨he, a, ha, hea⟩
      refine ⟨he, e, ⟨he, a, ha, hea⟩, ?_⟩
      have hr : (⟨P.ran e, P.ran_mem_projections e⟩ : P.projections) = ⟨e, he⟩ :=
        Subtype.ext (P.ran_eq_self_of_mem_projections he)
      rw [hr]
  dom_ran A := by
    apply PowerSet.ext; ext e; constructor
    · rintro ⟨he, d, ⟨hd, a, ha, hda⟩, hed⟩
      have hdom : (⟨P.dom d, P.dom_mem_projections d⟩ : P.projections) = ⟨d, hd⟩ :=
        Subtype.ext (P.dom_eq_self_of_mem_projections hd)
      exact ⟨he, a, ha, ord.le_trans _ _ _ (hdom ▸ hed) hda⟩
    · rintro ⟨he, a, ha, hea⟩
      refine ⟨he, e, ⟨he, a, ha, hea⟩, ?_⟩
      have hdom : (⟨P.dom e, P.dom_mem_projections e⟩ : P.projections) = ⟨e, he⟩ :=
        Subtype.ext (P.dom_eq_self_of_mem_projections he)
      rw [hdom]
  dom_mul_dom_mul A B := by
    apply PowerSet.ext; change {c : C | ∃ a ∈ _, ∃ b ∈ _, P.comp? a b = some c} = _; dsimp only
    refine Eq.trans (mul_eq_inter_of_subset_projections P ?_ ?_)
      (Set.inter_eq_right.mpr (dom_mul_subset_dom P ord A.toSet B.toSet)) <;> exact fun _ h ↦ h.1
  dom_mul_mul_dom A B := by
    apply PowerSet.ext; change {c : C | ∃ a ∈ _, ∃ b ∈ _, P.comp? a b = some c} = _; dsimp only
    refine Eq.trans (mul_eq_inter_of_subset_projections P ?_ ?_)
      (Set.inter_eq_left.mpr (dom_mul_subset_dom P ord A.toSet B.toSet)) <;> exact fun _ h ↦ h.1
  ran_mul_ran_mul A B := by
    apply PowerSet.ext; change {c : C | ∃ a ∈ _, ∃ b ∈ _, P.comp? a b = some c} = _; dsimp only
    refine Eq.trans (mul_eq_inter_of_subset_projections P ?_ ?_)
      (Set.inter_eq_right.mpr (ran_mul_subset_ran P ord A.toSet B.toSet)) <;> exact fun _ h ↦ h.1
  ran_mul_mul_ran A B := by
    apply PowerSet.ext; change {c : C | ∃ a ∈ _, ∃ b ∈ _, P.comp? a b = some c} = _; dsimp only
    refine Eq.trans (mul_eq_inter_of_subset_projections P ?_ ?_)
      (Set.inter_eq_left.mpr (ran_mul_subset_ran P ord A.toSet B.toSet)) <;> exact fun _ h ↦ h.1

lemma mul_def {P : PartialCategory C} {ord : PartialOrder P.projections} (A B : PowerSet P ord) :
    A * B = ⟨{c : C | ∃ a ∈ A, ∃ b ∈ B, P.comp? a b = some c}⟩ := by rfl

@[simp, grind =]
lemma mem_mul_iff {P : PartialCategory C} {ord : PartialOrder P.projections}
    {A B : PowerSet P ord} {c : C} : c ∈ A * B ↔ ∃ a ∈ A, ∃ b ∈ B, P.comp? a b = some c := by rfl

lemma dom_def {P : PartialCategory C} {ord : PartialOrder P.projections} (A : PowerSet P ord) :
    DRSemigroup.dom A = ⟨{e : C | ∃ he : e ∈ P.projections, ∃ a ∈ A,
      ord.le ⟨e, he⟩ ⟨P.dom a, P.dom_mem_projections a⟩}⟩ := by rfl

@[simp, grind =]
lemma mem_dom_iff {P : PartialCategory C} {ord : PartialOrder P.projections}
    {A : PowerSet P ord} {e : C} :
    e ∈ DRSemigroup.dom A ↔ ∃ he : e ∈ P.projections, ∃ a ∈ A,
      ord.le ⟨e, he⟩ ⟨P.dom a, P.dom_mem_projections a⟩ := by rfl

lemma ran_def {P : PartialCategory C} {ord : PartialOrder P.projections} (A : PowerSet P ord) :
    DRSemigroup.ran A = ⟨{e : C | ∃ he : e ∈ P.projections, ∃ a ∈ A,
      ord.le ⟨e, he⟩ ⟨P.ran a, P.ran_mem_projections a⟩}⟩ := by rfl

@[simp, grind =]
lemma mem_ran_iff {P : PartialCategory C} {ord : PartialOrder P.projections}
    {A : PowerSet P ord} {e : C} :
    e ∈ DRSemigroup.ran A ↔ ∃ he : e ∈ P.projections, ∃ a ∈ A,
      ord.le ⟨e, he⟩ ⟨P.ran a, P.ran_mem_projections a⟩ := by rfl

lemma mem_dom_iff_of_mem_projections {P : PartialCategory C}
    {ord : PartialOrder P.projections} {A : PowerSet P ord} {e : P.projections} :
    e.1 ∈ DRSemigroup.dom A ↔ ∃ a ∈ A, ord.le e ⟨P.dom a, P.dom_mem_projections a⟩ :=
  ⟨fun h ↦ let ⟨_, a, ha, hle⟩ := mem_dom_iff.mp h; ⟨a, ha, hle⟩,
    fun ⟨a, ha, hle⟩ ↦ mem_dom_iff.mpr ⟨e.2, a, ha, hle⟩⟩

lemma mem_ran_iff_of_mem_projections {P : PartialCategory C}
    {ord : PartialOrder P.projections} {A : PowerSet P ord} {e : P.projections} :
    e.1 ∈ DRSemigroup.ran A ↔ ∃ a ∈ A, ord.le e ⟨P.ran a, P.ran_mem_projections a⟩ :=
  ⟨fun h ↦ let ⟨_, a, ha, hle⟩ := mem_ran_iff.mp h; ⟨a, ha, hle⟩,
    fun ⟨a, ha, hle⟩ ↦ mem_ran_iff.mpr ⟨e.2, a, ha, hle⟩⟩

/-- The projections of `PowerSet P ord` are precisely the down-sets of `P.projections` with
respect to `ord`. -/
theorem mem_projections_iff {P : PartialCategory C} {ord : PartialOrder P.projections}
    {E : PowerSet P ord} :
    E ∈ DRSemigroup.projections (PowerSet P ord) ↔
      (∀ e ∈ E, e ∈ P.projections) ∧
        ∀ e f : P.projections, f.1 ∈ E → ord.le e f → e.1 ∈ E := by
  rw [DRSemigroup.mem_projections_iff]
  constructor
  · rintro ⟨A, rfl⟩
    refine ⟨fun e he ↦ (mem_dom_iff.mp he).1, fun e f hf hle ↦ ?_⟩
    rcases mem_dom_iff_of_mem_projections.mp hf with ⟨a, ha, hfa⟩
    exact mem_dom_iff_of_mem_projections.mpr ⟨a, ha, ord.le_trans _ _ _ hle hfa⟩
  · rintro ⟨hsub, hdown⟩
    refine ⟨E, ext_mem fun e ↦ ⟨fun he ↦ ?_, fun he ↦ ?_⟩⟩
    · rcases mem_dom_iff.mp he with ⟨heP, a, ha, hle⟩
      have hda : (⟨P.dom a, P.dom_mem_projections a⟩ : P.projections) = ⟨a, hsub a ha⟩ :=
        Subtype.ext (P.dom_eq_self_of_mem_projections (hsub a ha))
      exact hdown ⟨e, heP⟩ ⟨a, hsub a ha⟩ ha (hda ▸ hle)
    · refine mem_dom_iff.mpr ⟨hsub e he, e, he, ?_⟩
      have hde : (⟨P.dom e, P.dom_mem_projections e⟩ : P.projections) = ⟨e, hsub e he⟩ :=
        Subtype.ext (P.dom_eq_self_of_mem_projections (hsub e he))
      rw [hde]

lemma mem_proj_of_mem_projections {P : PartialCategory C} {ord : PartialOrder P.projections}
    {E : PowerSet P ord} (hE : E ∈ DRSemigroup.projections (PowerSet P ord))
    {e : C} (he : e ∈ E) : e ∈ P.projections :=
  (PowerSet.mem_projections_iff.mp hE).1 e he

lemma mem_of_mem_projections_le {P : PartialCategory C} {ord : PartialOrder P.projections}
    {E : PowerSet P ord} (hE : E ∈ DRSemigroup.projections (PowerSet P ord))
    {e f : P.projections} (hf : f.1 ∈ E) (hle : ord.le e f) : e.1 ∈ E :=
  (PowerSet.mem_projections_iff.mp hE).2 e f hf hle

/-- In `PowerSet P ord`, the product of two projections equals their intersection. -/
theorem proj_mul_eq_inter {P : PartialCategory C} {ord : PartialOrder P.projections}
    {E F : PowerSet P ord}
    (hE : E ∈ DRSemigroup.projections (PowerSet P ord))
    (hF : F ∈ DRSemigroup.projections (PowerSet P ord)) :
    E * F = E ∩ F :=
  PowerSet.ext (mul_eq_inter_of_subset_projections P
    (fun _ he ↦ mem_proj_of_mem_projections hE he)
    (fun _ hf ↦ mem_proj_of_mem_projections hF hf))

/-- The projections of `PowerSet P ord` commute. -/
theorem projectionsCommute (P : PartialCategory C) (ord : PartialOrder P.projections) :
    DRSemigroup.ProjectionsCommute (PowerSet P ord) := by
  rw [DRSemigroup.projectionsCommute_iff]
  intro E hE F hF
  rw [proj_mul_eq_inter hE hF, proj_mul_eq_inter hF hE]
  exact ext_mem fun _ ↦ and_comm

end DRStructure

/-! ### Bideterministic Elements `B(C)` -/

section Bideterministic

variable {C : Type u}

/-- The subsemigroup `B(C) = B(P(C))` of bideterministic elements of `PowerSet P ord`. -/
def bideterministicSubsemigroup (P : PartialCategory C) (ord : PartialOrder P.projections) :
    Subsemigroup (PowerSet P ord) :=
  DRSemigroup.bideterministicSubsemigroup (PowerSet P ord)

lemma bideterministicSubsemigroup_def (P : PartialCategory C)
    (ord : PartialOrder P.projections) :
    bideterministicSubsemigroup P ord =
      DRSemigroup.bideterministicSubsemigroup (PowerSet P ord) := by rfl

@[simp, grind =]
lemma mem_bideterministicSubsemigroup_iff {P : PartialCategory C}
    {ord : PartialOrder P.projections} {A : PowerSet P ord} :
    A ∈ bideterministicSubsemigroup P ord ↔ DRSemigroup.IsBideterministic A :=
  DRSemigroup.mem_bideterministicSubsemigroup_iff

/-- Canonical DR-semigroup structure on `B(C)` induced from `PowerSet P ord`. -/
@[instance_reducible]
def bideterministicDRSemigroup (P : PartialCategory C) (ord : PartialOrder P.projections) :
    DRSemigroup (bideterministicSubsemigroup P ord) :=
  DRSemigroup.bideterministicDRSemigroupOfCommute (projectionsCommute P ord)

/-- The DR-subsemigroup `B(C)` satisfies the ample conditions. -/
theorem isAmple_bideterministic (P : PartialCategory C) (ord : PartialOrder P.projections) :
    @DRSemigroup.IsAmple (bideterministicSubsemigroup P ord)
      (bideterministicDRSemigroup P ord) :=
  DRSemigroup.isAmple_bideterministicDRSemigroupOfCommute (projectionsCommute P ord)

/-- Characterization of bideterministic elements in `PowerSet P ord`: `A ∈ B(C)` if and only
if for all `a, b ∈ A`, `D(a) ≤ D(b) ↔ R(a) ≤ R(b)`. -/
theorem mem_bideterministic_iff {P : PartialCategory C} {ord : PartialOrder P.projections}
    {A : PowerSet P ord} :
    A ∈ DRSemigroup.bideterministic (PowerSet P ord) ↔
      ∀ a ∈ A, ∀ b ∈ A,
        (ord.le ⟨P.dom a, P.dom_mem_projections a⟩ ⟨P.dom b, P.dom_mem_projections b⟩ ↔
          ord.le ⟨P.ran a, P.ran_mem_projections a⟩ ⟨P.ran b, P.ran_mem_projections b⟩) := by
  rw [DRSemigroup.mem_bideterministic_iff, DRSemigroup.isBideterministic_iff]
  constructor
  · intro hA a ha b hb
    constructor
    · intro hdom
      let E : PowerSet P ord := DRSemigroup.ran ⟨{b}⟩
      have hE : E ∈ DRSemigroup.projections (PowerSet P ord) := DRSemigroup.ran_mem_projections _
      have hbAE : b ∈ A * E := mem_mul_iff.mpr ⟨b, hb, P.ran b,
        mem_ran_iff_of_mem_projections.mpr ⟨b, Set.mem_singleton b, ord.le_refl _⟩, P.comp?_ran b⟩
      rcases mem_mul_iff.mp ((hA E hE).1 ▸ hbAE) with ⟨e, heDAE, c, _, hec⟩
      rcases eq_of_comp?_proj_left (mem_dom_iff.mp heDAE).1 hec with ⟨hed, rfl⟩
      have hda := mem_of_mem_projections_le (DRSemigroup.dom_mem_projections (A * E))
        (hed ▸ heDAE) hdom
      have haAE : a ∈ A * E := by
        rw [(hA E hE).1]
        exact mem_mul_iff.mpr ⟨P.dom a, hda, a, ha, P.dom_comp? a⟩
      rcases mem_mul_iff.mp haAE with ⟨a', _, f, hfE, haf⟩
      rcases eq_of_comp?_proj_right (mem_proj_of_mem_projections hE hfE) haf with ⟨hfa, ha'⟩
      rcases mem_ran_iff.mp (show P.ran a ∈ DRSemigroup.ran (⟨{b}⟩ : PowerSet P ord) from
        ha' ▸ hfa ▸ hfE) with ⟨_, b', hb', hle⟩
      rcases Set.mem_singleton_iff.mp hb' with rfl; exact hle
    · intro hran
      let E : PowerSet P ord := DRSemigroup.dom ⟨{b}⟩
      have hE : E ∈ DRSemigroup.projections (PowerSet P ord) := DRSemigroup.dom_mem_projections _
      have hbEA : b ∈ E * A := mem_mul_iff.mpr ⟨P.dom b,
        mem_dom_iff_of_mem_projections.mpr ⟨b, Set.mem_singleton b, ord.le_refl _⟩, b, hb,
        P.dom_comp? b⟩
      rcases mem_mul_iff.mp ((hA E hE).2 ▸ hbEA) with ⟨c, _, e, heREA, hce⟩
      rcases eq_of_comp?_proj_right (mem_ran_iff.mp heREA).1 hce with ⟨her, rfl⟩
      have hra := mem_of_mem_projections_le (DRSemigroup.ran_mem_projections (E * A))
        (her ▸ heREA) hran
      have haEA : a ∈ E * A := by
        rw [(hA E hE).2]
        exact mem_mul_iff.mpr ⟨a, ha, P.ran a, hra, P.comp?_ran a⟩
      rcases mem_mul_iff.mp haEA with ⟨f, hfE, a', _, hfa⟩
      rcases eq_of_comp?_proj_left (mem_proj_of_mem_projections hE hfE) hfa with ⟨hfda, ha'⟩
      rcases mem_dom_iff.mp (show P.dom a ∈ DRSemigroup.dom (⟨{b}⟩ : PowerSet P ord) from
        ha' ▸ hfda ▸ hfE) with ⟨_, b', hb', hle⟩
      rcases Set.mem_singleton_iff.mp hb' with rfl; exact hle
  · intro h E hE
    refine ⟨ext_mem fun x ↦ ⟨?_, ?_⟩, ext_mem fun x ↦ ⟨?_, ?_⟩⟩
    · intro hx; rcases mem_mul_iff.mp hx with ⟨a, ha, f, hfE, haf⟩
      rcases eq_of_comp?_proj_right (mem_proj_of_mem_projections hE hfE) haf with ⟨_, hxa⟩
      exact hxa ▸ mem_mul_iff.mpr ⟨P.dom a,
        mem_dom_iff_of_mem_projections.mpr ⟨a, hxa ▸ hx, ord.le_refl _⟩, a, ha, P.dom_comp? a⟩
    · intro hx; rcases mem_mul_iff.mp hx with ⟨e, heDAE, a, ha, hea⟩
      rcases eq_of_comp?_proj_left (mem_dom_iff.mp heDAE).1 hea with ⟨hed, hxa⟩
      rcases mem_dom_iff.mp heDAE with ⟨heP, c, hcAE, hle⟩
      rcases mem_mul_iff.mp hcAE with ⟨a', ha', f, hfE, haf⟩
      have hran := (h a ha a' ha').mp
        ((Subtype.ext hed : (⟨e, heP⟩ : P.projections) = ⟨P.dom a, P.dom_mem_projections a⟩) ▸
          (Subtype.ext (P.dom_eq_of_comp?_eq_some haf) :
            (⟨P.dom c, P.dom_mem_projections c⟩ : P.projections) =
              ⟨P.dom a', P.dom_mem_projections a'⟩) ▸ hle)
      rcases eq_of_comp?_proj_right (mem_proj_of_mem_projections hE hfE) haf with ⟨hfa, _⟩
      exact hxa ▸ mem_mul_iff.mpr ⟨a, ha, P.ran a,
        mem_of_mem_projections_le hE (hfa ▸ hfE) hran, P.comp?_ran a⟩
    · intro hx; rcases mem_mul_iff.mp hx with ⟨f, hfE, a, ha, hfa⟩
      rcases eq_of_comp?_proj_left (mem_proj_of_mem_projections hE hfE) hfa with ⟨_, hxa⟩
      exact hxa ▸ mem_mul_iff.mpr ⟨a, ha, P.ran a,
        mem_ran_iff_of_mem_projections.mpr ⟨a, hxa ▸ hx, ord.le_refl _⟩, P.comp?_ran a⟩
    · intro hx; rcases mem_mul_iff.mp hx with ⟨a, ha, e, heREA, hae⟩
      rcases eq_of_comp?_proj_right (mem_ran_iff.mp heREA).1 hae with ⟨her, hxa⟩
      rcases mem_ran_iff.mp heREA with ⟨heP, c, hcEA, hle⟩
      rcases mem_mul_iff.mp hcEA with ⟨f, hfE, a', ha', hfa⟩
      have hdom := (h a ha a' ha').mpr
        ((Subtype.ext her : (⟨e, heP⟩ : P.projections) = ⟨P.ran a, P.ran_mem_projections a⟩) ▸
          (Subtype.ext (P.ran_eq_of_comp?_eq_some hfa) :
            (⟨P.ran c, P.ran_mem_projections c⟩ : P.projections) =
              ⟨P.ran a', P.ran_mem_projections a'⟩) ▸ hle)
      rcases eq_of_comp?_proj_left (mem_proj_of_mem_projections hE hfE) hfa with ⟨hfda, _⟩
      exact hxa ▸ mem_mul_iff.mpr ⟨P.dom a,
        mem_of_mem_projections_le hE (hfda ▸ hfE) hdom, a, ha, P.dom_comp? a⟩

end Bideterministic

/-! ### Partial Isometries `PI(C)` -/

section PartialIsometries

variable {C : Type u} {P : PartialCategory C} {ord : PartialOrder P.projections}

/-- An element `A ∈ P(C)` is a *partial isometry* if `A` is bideterministic and `D(a) = D(b)`
implies `a = b` for all `a, b ∈ A`. -/
def IsPartialIsometry (A : PowerSet P ord) : Prop :=
  DRSemigroup.IsBideterministic A ∧ ∀ a ∈ A, ∀ b ∈ A, P.dom a = P.dom b → a = b

lemma isPartialIsometry_def (A : PowerSet P ord) :
    IsPartialIsometry A =
      (DRSemigroup.IsBideterministic A ∧ ∀ a ∈ A, ∀ b ∈ A, P.dom a = P.dom b → a = b) := by
  rfl

@[simp, grind =]
lemma isPartialIsometry_iff {A : PowerSet P ord} :
    IsPartialIsometry A ↔
      DRSemigroup.IsBideterministic A ∧ ∀ a ∈ A, ∀ b ∈ A, P.dom a = P.dom b → a = b := by
  rfl

/-- Equivalent characterization of partial isometries using range injectivity `R(a) = R(b) →
a = b`. -/
theorem isPartialIsometry_iff_ran {A : PowerSet P ord} :
    IsPartialIsometry A ↔
      DRSemigroup.IsBideterministic A ∧ ∀ a ∈ A, ∀ b ∈ A, P.ran a = P.ran b → a = b := by
  rw [isPartialIsometry_iff]
  constructor
  · rintro ⟨hB, hdom⟩; refine ⟨hB, fun a ha b hb hran ↦ ?_⟩
    have hB' := mem_bideterministic_iff.mp (DRSemigroup.mem_bideterministic_iff.mpr hB)
    have hr : (⟨P.ran a, P.ran_mem_projections a⟩ : P.projections) =
        ⟨P.ran b, P.ran_mem_projections b⟩ := Subtype.ext hran
    exact hdom a ha b hb (congrArg Subtype.val (ord.le_antisymm _ _
      ((hB' a ha b hb).mpr (hr ▸ ord.le_refl _)) ((hB' b hb a ha).mpr (hr ▸ ord.le_refl _))))
  · rintro ⟨hB, hran⟩; refine ⟨hB, fun a ha b hb hdom ↦ ?_⟩
    have hB' := mem_bideterministic_iff.mp (DRSemigroup.mem_bideterministic_iff.mpr hB)
    have hd : (⟨P.dom a, P.dom_mem_projections a⟩ : P.projections) =
        ⟨P.dom b, P.dom_mem_projections b⟩ := Subtype.ext hdom
    exact hran a ha b hb (congrArg Subtype.val (ord.le_antisymm _ _
      ((hB' a ha b hb).mp (hd ▸ ord.le_refl _)) ((hB' b hb a ha).mp (hd ▸ ord.le_refl _))))

end PartialIsometries

end PowerSet

section PartialIsometrySubsemigroup

variable {C : Type u}

/-- The subsemigroup `PI(C)` of partial isometries in `PowerSet P ord`. -/
def partialIsometries (P : PartialCategory C) (ord : PartialOrder P.projections) :
    Subsemigroup (PowerSet P ord) where
  carrier := {A : PowerSet P ord | PowerSet.IsPartialIsometry A}
  mul_mem' {A B} hA hB := by
    rcases PowerSet.isPartialIsometry_iff.mp hA with ⟨hAB, hAdom⟩
    rcases PowerSet.isPartialIsometry_iff.mp hB with ⟨hBB, hBdom⟩
    refine PowerSet.isPartialIsometry_iff.mpr ⟨hAB.mul hBB, fun c₁ hc₁ c₂ hc₂ hdom ↦ ?_⟩
    rcases PowerSet.mem_mul_iff.mp hc₁ with ⟨a₁, ha₁, b₁, hb₁, h1⟩
    rcases PowerSet.mem_mul_iff.mp hc₂ with ⟨a₂, ha₂, b₂, hb₂, h2⟩
    obtain rfl : a₁ = a₂ := hAdom a₁ ha₁ a₂ ha₂ (by
      rw [← P.dom_eq_of_comp?_eq_some h1, ← P.dom_eq_of_comp?_eq_some h2, hdom])
    obtain rfl : b₁ = b₂ := hBdom b₁ hb₁ b₂ hb₂
      ((P.ran_eq_dom_of_comp (Option.isSome_iff_exists.mpr ⟨_, h1⟩)).symm.trans
        (P.ran_eq_dom_of_comp (Option.isSome_iff_exists.mpr ⟨_, h2⟩)))
    exact Option.some.inj (h1.symm.trans h2)

lemma partialIsometries_def (P : PartialCategory C) (ord : PartialOrder P.projections) :
    (partialIsometries P ord : Set (PowerSet P ord)) =
      {A : PowerSet P ord | PowerSet.IsPartialIsometry A} := by rfl

@[simp, grind =]
lemma mem_partialIsometries_iff {P : PartialCategory C} {ord : PartialOrder P.projections}
    {A : PowerSet P ord} : A ∈ partialIsometries P ord ↔ PowerSet.IsPartialIsometry A := by rfl

lemma partialIsometries_subset_bideterministic {P : PartialCategory C}
    {ord : PartialOrder P.projections} {A : PowerSet P ord}
    (hA : A ∈ partialIsometries P ord) : A ∈ PowerSet.bideterministicSubsemigroup P ord :=
  PowerSet.mem_bideterministicSubsemigroup_iff.mpr
    (PowerSet.isPartialIsometry_iff.mp (mem_partialIsometries_iff.mp hA)).1

/-- Every projection of `PowerSet P ord` is a partial isometry. -/
theorem mem_partialIsometries_of_mem_projections {P : PartialCategory C}
    {ord : PartialOrder P.projections} {E : PowerSet P ord}
    (hE : E ∈ DRSemigroup.projections (PowerSet P ord)) : E ∈ partialIsometries P ord := by
  refine mem_partialIsometries_iff.mpr (PowerSet.isPartialIsometry_iff.mpr ⟨?_, ?_⟩)
  · exact DRSemigroup.mem_bideterministic_iff.mp
      (DRSemigroup.projectionsCommute_iff_projections_subset_bideterministic.mp
        (PowerSet.projectionsCommute P ord) hE)
  · intro a ha b hb hdom
    rwa [P.dom_eq_self_of_mem_projections (PowerSet.mem_proj_of_mem_projections hE ha),
      P.dom_eq_self_of_mem_projections (PowerSet.mem_proj_of_mem_projections hE hb)] at hdom

/-- Canonical DR-semigroup structure on `PI(C)` induced from `PowerSet P ord`. -/
@[instance_reducible]
def partialIsometriesDRSemigroup (P : PartialCategory C) (ord : PartialOrder P.projections) :
    DRSemigroup (partialIsometries P ord) where
  dom A := ⟨DRSemigroup.dom A.1,
    mem_partialIsometries_of_mem_projections (DRSemigroup.dom_mem_projections A.1)⟩
  ran A := ⟨DRSemigroup.ran A.1,
    mem_partialIsometries_of_mem_projections (DRSemigroup.ran_mem_projections A.1)⟩
  dom_mul A := Subtype.ext (DRSemigroup.dom_mul A.1)
  mul_ran A := Subtype.ext (DRSemigroup.mul_ran A.1)
  ran_dom A := Subtype.ext (DRSemigroup.ran_dom A.1)
  dom_ran A := Subtype.ext (DRSemigroup.dom_ran A.1)
  dom_mul_dom_mul A B := Subtype.ext (DRSemigroup.dom_mul_dom_mul A.1 B.1)
  dom_mul_mul_dom A B := Subtype.ext (DRSemigroup.dom_mul_mul_dom A.1 B.1)
  ran_mul_ran_mul A B := Subtype.ext (DRSemigroup.ran_mul_ran_mul A.1 B.1)
  ran_mul_mul_ran A B := Subtype.ext (DRSemigroup.ran_mul_mul_ran A.1 B.1)

@[simp]
lemma partialIsometriesDRSemigroup_dom_coe {P : PartialCategory C}
    {ord : PartialOrder P.projections} (A : partialIsometries P ord) :
    (@DRSemigroup.dom (partialIsometries P ord) (partialIsometriesDRSemigroup P ord) A).1 =
      DRSemigroup.dom A.1 := by rfl

@[simp]
lemma partialIsometriesDRSemigroup_ran_coe {P : PartialCategory C}
    {ord : PartialOrder P.projections} (A : partialIsometries P ord) :
    (@DRSemigroup.ran (partialIsometries P ord) (partialIsometriesDRSemigroup P ord) A).1 =
      DRSemigroup.ran A.1 := by rfl

/-- Canonical inclusion `DRHom` of `PI(C)` into `PowerSet P ord`. -/
def partialIsometriesInclusionDRHom (P : PartialCategory C)
    (ord : PartialOrder P.projections) :
    @DRHom (partialIsometries P ord) (PowerSet P ord) (partialIsometriesDRSemigroup P ord) _ :=
  let _ := partialIsometriesDRSemigroup P ord
  { toFun := fun A ↦ A.1
    map_mul' := fun _ _ ↦ rfl
    map_dom' := fun _ ↦ rfl
    map_ran' := fun _ ↦ rfl }

@[simp]
lemma partialIsometriesInclusionDRHom_apply {P : PartialCategory C}
    {ord : PartialOrder P.projections} (A : partialIsometries P ord) :
    partialIsometriesInclusionDRHom P ord A = A.1 := by rfl

/-- The DR-subsemigroup `PI(C)` of partial isometries satisfies the ample conditions. -/
theorem isAmple_partialIsometries (P : PartialCategory C) (ord : PartialOrder P.projections) :
    @DRSemigroup.IsAmple (partialIsometries P ord) (partialIsometriesDRSemigroup P ord) := by
  let _ := partialIsometriesDRSemigroup P ord
  rw [DRSemigroup.isAmple_iff, DRSemigroup.isLeftAmple_iff, DRSemigroup.isRightAmple_iff]
  refine ⟨fun x e he ↦ ?_, fun x e he ↦ ?_⟩ <;>
  · rcases DRSemigroup.mem_projections_iff.mp he with ⟨y, rfl⟩
    have hx := DRSemigroup.isBideterministic_iff.mp
      (PowerSet.isPartialIsometry_iff.mp (mem_partialIsometries_iff.mp x.2)).1
    first
    | exact Subtype.ext ((hx (DRSemigroup.dom y.1) (DRSemigroup.dom_mem_projections y.1)).1)
    | exact Subtype.ext ((hx (DRSemigroup.dom y.1) (DRSemigroup.dom_mem_projections y.1)).2)

end PartialIsometrySubsemigroup

/-! ### Non-DRC Witness `PI(P_5)` -/

/-- The discrete partial order on a type `α`, where `x ≤ y ↔ x = y`. -/
@[instance_reducible]
def discretePartialOrder (α : Type u) : PartialOrder α where
  le x y := x = y
  lt _ _ := False
  le_refl _ := rfl
  le_trans _ _ _ h1 h2 := h1.trans h2
  lt_iff_le_not_ge _ _ := ⟨fun h ↦ False.elim h, fun ⟨h1, h2⟩ ↦ h2 h1.symm⟩
  le_antisymm _ _ h1 _ := h1

lemma discretePartialOrder_le_def {α : Type u} (x y : α) :
    @LE.le α (discretePartialOrder α).toLE x y = (x = y) := by rfl

lemma discretePartialOrder_le_iff {α : Type u} {x y : α} :
    @LE.le α (discretePartialOrder α).toLE x y ↔ x = y := by rfl

/-- Characterization of `PI(C)` when `D(C)` carries the discrete partial order: `A ∈ PI(C)`
if and only if `D` and `R` are both injective on `A`. -/
theorem mem_partialIsometries_discrete_iff {C : Type u} {P : PartialCategory C}
    {A : PowerSet P (discretePartialOrder P.projections)} :
    A ∈ partialIsometries P (discretePartialOrder P.projections) ↔
      (∀ a ∈ A, ∀ b ∈ A, P.dom a = P.dom b → a = b) ∧
      (∀ a ∈ A, ∀ b ∈ A, P.ran a = P.ran b → a = b) := by
  rw [mem_partialIsometries_iff, PowerSet.isPartialIsometry_iff,
    ← DRSemigroup.mem_bideterministic_iff, PowerSet.mem_bideterministic_iff]
  constructor
  · rintro ⟨hord, hdom⟩
    exact ⟨hdom, fun a ha b hb hran ↦
      hdom a ha b hb (congrArg Subtype.val ((hord a ha b hb).mpr (Subtype.ext hran)))⟩
  · rintro ⟨hdom, hran⟩
    refine ⟨fun a ha b hb ↦ ⟨fun hd ↦ ?_, fun hr ↦ ?_⟩, hdom⟩
    · obtain rfl := hdom a ha b hb (congrArg Subtype.val hd); rfl
    · obtain rfl := hran a ha b hb (congrArg Subtype.val hr); rfl

/-- In `PI(P_5)` (partial isometries on bounded integer intervals `y - x < 5` with the discrete
order on projections), the elements `f = {(1, 3), (3, 7)}` and `g = {(3, 5), (7, 9)}` satisfy
`D(f * g) = {(1, 1)} ≠ {(1, 1), (3, 3)} = D(f * D(g))`, so `PI(P_5)` is not a DRC-semigroup. -/
theorem not_isDRCSemigroup_partialIsometries_boundedIntFive :
    ¬ @DRSemigroup.IsDRCSemigroup
      (partialIsometries (PartialCategory.boundedIntPartialCategory 5) (discretePartialOrder _))
      (partialIsometriesDRSemigroup _ _) := by
  intro hdrc
  let P := PartialCategory.boundedIntPartialCategory 5
  let ord := discretePartialOrder P.projections
  let mkPair (x y : ℤ) (hxy : x ≤ y) (hlt : y - x < (5 : ℤ)) :
      PartialCategory.boundedIntSet 5 :=
    ⟨⟨(x, y), hxy⟩, PartialCategory.mem_boundedIntSet_iff.mpr hlt⟩
  let p13 := mkPair 1 3 (by decide) (by decide)
  let p37 := mkPair 3 7 (by decide) (by decide)
  let p35 := mkPair 3 5 (by decide) (by decide)
  let p79 := mkPair 7 9 (by decide) (by decide)
  let p33 := mkPair 3 3 (by decide) (by decide)
  have pair_mem : ∀ u v : PartialCategory.boundedIntSet 5,
      u.1.1.1 ≠ v.1.1.1 → u.1.1.2 ≠ v.1.1.2 →
      (⟨{u, v}⟩ : PowerSet P ord) ∈ partialIsometries P ord := by
    intro u v hfst hsnd
    dsimp only [ord, P]; rw [mem_partialIsometries_discrete_iff]
    refine ⟨fun a ha b hb h ↦ ?_, fun a ha b hb h ↦ ?_⟩
    · have h1 := congrArg (fun p ↦ p.1.1.1) h
      simp only [PartialCategory.boundedIntPartialCategory_dom] at h1
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        first | rfl | exact absurd h1 hfst | exact absurd h1.symm hfst
    · have h1 := congrArg (fun p ↦ p.1.1.1) h
      simp only [PartialCategory.boundedIntPartialCategory_ran] at h1
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        first | rfl | exact absurd h1 hsnd | exact absurd h1.symm hsnd
  let fSet : PowerSet P ord := ⟨{p13, p37}⟩
  let gSet : PowerSet P ord := ⟨{p35, p79}⟩
  have hf := pair_mem p13 p37 (by decide) (by decide)
  have hg := pair_mem p35 p79 (by decide) (by decide)
  let _ := partialIsometriesDRSemigroup P ord
  let f : partialIsometries P ord := ⟨fSet, hf⟩
  let g : partialIsometries P ord := ⟨gSet, hg⟩
  have hdom_eq :
      DRSemigroup.dom (fSet * gSet) = DRSemigroup.dom (fSet * DRSemigroup.dom gSet) := by
    simpa [partialIsometriesDRSemigroup_dom_coe] using
      congrArg Subtype.val ((DRSemigroup.isDRCSemigroup_iff.mp hdrc).1 f g)
  have hfg_not_mem : p33 ∉ DRSemigroup.dom (fSet * gSet) := by
    intro hmem
    rcases PowerSet.mem_dom_iff.mp hmem with ⟨_, c, hc, hle⟩
    have hc_dom : p33 = P.dom c := congrArg Subtype.val (discretePartialOrder_le_iff.mp hle)
    rcases PowerSet.mem_mul_iff.mp hc with ⟨a, ha, b, hb, hab⟩
    have hcomp := (PartialCategory.boundedIntPartialCategory_comp?_eq_some_iff 5).mp hab
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · have h1 := congrArg (fun p ↦ p.1.1) hc_dom
      dsimp only [P] at h1
      rw [PartialCategory.boundedIntPartialCategory_dom, hcomp.2] at h1
      exact absurd h1 (by decide)
    · exact absurd hcomp.1 (by decide)
    · exact absurd hcomp.1 (by decide)
    · have hlt : c.1.1.2 - c.1.1.1 < (5 : ℤ) := PartialCategory.mem_boundedIntSet_iff.mp c.2
      rw [hcomp.2] at hlt; exact absurd hlt (by decide)
  have hfdg_mem : p33 ∈ DRSemigroup.dom (fSet * DRSemigroup.dom gSet) := by
    have hr37_eq : P.ran p37 = P.dom p79 := by
      apply Subtype.ext; apply Subtype.ext; dsimp only [P]
      rw [PartialCategory.boundedIntPartialCategory_ran,
        PartialCategory.boundedIntPartialCategory_dom]
    have hdp79 : P.dom p79 ∈ DRSemigroup.dom gSet :=
      PowerSet.mem_dom_iff.mpr ⟨P.dom_mem_projections p79, p79, Or.inr rfl, rfl⟩
    have hp37_mem : p37 ∈ fSet * DRSemigroup.dom gSet := by
      refine PowerSet.mem_mul_iff.mpr ⟨p37, Or.inr rfl, P.dom p79, hdp79, ?_⟩
      rw [← hr37_eq, P.comp?_ran p37]
    have hp33_eq : p33 = P.dom p37 := by
      apply Subtype.ext; apply Subtype.ext; dsimp only [P]
      rw [PartialCategory.boundedIntPartialCategory_dom]
    exact hp33_eq ▸ PowerSet.mem_dom_iff.mpr ⟨P.dom_mem_projections p37, p37, hp37_mem, rfl⟩
  exact hfg_not_mem (hdom_eq ▸ hfdg_mem)

/-- There exists a partial category `C` with partially ordered projections `D(C)` such that
`PI(C)` satisfies the ample conditions yet is not a DRC-semigroup. -/
theorem exists_partialIsometries_not_isDRCSemigroup :
    ∃ (C : Type) (P : PartialCategory C) (ord : PartialOrder P.projections),
      @DRSemigroup.IsAmple (partialIsometries P ord) (partialIsometriesDRSemigroup P ord) ∧
      ¬ @DRSemigroup.IsDRCSemigroup (partialIsometries P ord)
          (partialIsometriesDRSemigroup P ord) :=
  ⟨PartialCategory.boundedIntSet 5, PartialCategory.boundedIntPartialCategory 5,
    discretePartialOrder _, isAmple_partialIsometries _ _,
    not_isDRCSemigroup_partialIsometries_boundedIntFive⟩

/-- `PI(P_5)` satisfies the ample conditions yet is not a restriction semigroup. -/
theorem not_isRestrictionSemigroup_partialIsometries_boundedIntFive :
    ¬ @DRSemigroup.IsRestrictionSemigroup
      (partialIsometries (PartialCategory.boundedIntPartialCategory 5) (discretePartialOrder _))
      (partialIsometriesDRSemigroup _ _) := by
  rw [@DRSemigroup.isRestrictionSemigroup_iff _ (partialIsometriesDRSemigroup _ _)]
  exact fun h ↦ not_isDRCSemigroup_partialIsometries_boundedIntFive h.1

end Papers.arxiv_2504_20397
