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

public import Papers.arxiv_2504_20397.PowerSetDR
public import Papers.arxiv_2504_20397.AmplePartialCategory
public import Papers.arxiv_2504_20397.Examples

/-!
# Representation Theorem for Ample DR-Semigroups

The representation / embedding theorem from Section 5 of Tim Stokes, *On DR-semigroups satisfying
the ample conditions* (`arXiv:2504.20397`): every DR-semigroup `S` satisfying the ample conditions
embeds into `PI(C(S))`, the DR-semigroup of partial isometries of its derived ample partial
category `C(S)` equipped with the standard projection partial order. We also verify
simultaneously on nontrivial non-restriction ample DR-semigroups (`P_SO(Bool)` and `PI(P_5)`)
that the hypotheses and conclusions of Sections 4 and 5 hold jointly without vacuity.

## Main declarations

- `mem_derived_projections_iff`, `standardProjPartialOrder`, `standardProjPartialOrder_le_def`,
  `standardProjPartialOrder_le_iff`, `standardProjPartialOrder_le_iff_derived_le`,
  `standardProjPartialOrder_le_iff_projPartialOrder`.
- `repSet`, `repSet_def`, `mem_repSet_iff`, `mem_repSet_iff_derived_le`, `self_mem_repSet`,
  `repSet_subset_iff`, `repSet_mul`, `repSet_dom`, `repSet_ran`.
- `repSet_mem_partialIsometries`, `repDRHom`, `repDRHom_apply_coe`, `repDRHom_apply`,
  `repDRHom_injective`, `exists_partialCategory_embedding`.
- `nontrivial_strongOrderPresPFun_bool`, `strongOrderPresPFun_bool_joint_nonvacuity`,
  `nontrivial_partialIsometries_boundedIntFive`,
  `not_isCatSemigroup_partialIsometries_boundedIntFive`,
  `not_isCategory_derived_partialIsometries_boundedIntFive`,
  `partialIsometries_boundedIntFive_joint_nonvacuity`.

## Source correspondence

- `DRampleRev.tex` Section 5 (L567–586), Theorem 5.1:
  - Standard partial order on `D(C(S))`: `standardProjPartialOrder`.
  - Representation map `s ↦ {t ∈ S | t ≤ s}`: `repSet`, `repSet_mul`, `repSet_dom`, `repSet_ran`,
    `repSet_mem_partialIsometries`, `repDRHom`, `repDRHom_injective`,
    `exists_partialCategory_embedding`.
-/

public section

namespace Papers.arxiv_2504_20397

open AmplePartialCategory (derivedAmplePartialCategory)

universe u

/-! ### Section 5: The Representation `S → PI(C(S))` -/

section Embedding

private lemma partialIsometries_mul_coe {C : Type u} (P : PartialCategory C)
    (ord : PartialOrder P.projections) (x y : partialIsometries P ord) :
    (@HMul.hMul (partialIsometries P ord) (partialIsometries P ord) (partialIsometries P ord)
      (@instHMul _ (@Semigroup.toMul _ (partialIsometriesDRSemigroup P ord).toSemigroup))
      x y).1 = x.1 * y.1 := by
  simpa [partialIsometriesInclusionDRHom_apply] using
    @DRHom.map_mul _ _ (partialIsometriesDRSemigroup P ord) _
      (partialIsometriesInclusionDRHom P ord) x y

private lemma partialIsometries_mul_eq {C : Type u} (P : PartialCategory C)
    (ord : PartialOrder P.projections) (x y : partialIsometries P ord) :
    @HMul.hMul (partialIsometries P ord) (partialIsometries P ord) (partialIsometries P ord)
      (@instHMul _ (@Semigroup.toMul _ (partialIsometriesDRSemigroup P ord).toSemigroup))
      x y = x * y :=
  Subtype.ext ((partialIsometries_mul_coe P ord x y).trans
    (MulMemClass.coe_mul (partialIsometries P ord) x y).symm)

lemma mem_derived_projections_iff {S : Type u} [DRSemigroup S]
    {h : DRSemigroup.IsAmple S} {e : S} :
    e ∈ (derivedAmplePartialCategory S h).toPartialCategory.projections ↔
      e ∈ DRSemigroup.projections S := by
  rw [← AmplePartialCategory.projections_def,
    AmplePartialCategory.derivedAmplePartialCategory_projections]

/-- The standard partial order on the projections `D(C(S))` of the derived ample partial category
`C(S)`, defined via `DRSemigroup.ProjLE` (`e ≤ f ↔ e = e * f ∧ e = f * e`). -/
@[instance_reducible]
def standardProjPartialOrder (S : Type u) [DRSemigroup S] (h : DRSemigroup.IsAmple S) :
    PartialOrder (derivedAmplePartialCategory S h).toPartialCategory.projections where
  le e f := DRSemigroup.ProjLE e.1 f.1
  le_refl e := DRSemigroup.projLE_refl (mem_derived_projections_iff.mp e.2)
  le_trans _ _ _ h1 h2 := DRSemigroup.projLE_trans h1 h2
  le_antisymm _ _ h1 h2 := Subtype.ext (DRSemigroup.projLE_antisymm h1 h2)

lemma standardProjPartialOrder_le_def {S : Type u} [DRSemigroup S] (h : DRSemigroup.IsAmple S)
    (e f : (derivedAmplePartialCategory S h).toPartialCategory.projections) :
    @LE.le _ (standardProjPartialOrder S h).toLE e f = DRSemigroup.ProjLE e.1 f.1 := by rfl

@[simp, grind =]
lemma standardProjPartialOrder_le_iff {S : Type u} [DRSemigroup S] (h : DRSemigroup.IsAmple S)
    {e f : (derivedAmplePartialCategory S h).toPartialCategory.projections} :
    @LE.le _ (standardProjPartialOrder S h).toLE e f ↔ DRSemigroup.ProjLE e.1 f.1 := by rfl

/-- `standardProjPartialOrder S h` agrees with the standard partial order `≤` on `C(S)`
restricted to projections `D(C(S))`. -/
lemma standardProjPartialOrder_le_iff_derived_le {S : Type u} [DRSemigroup S]
    (h : DRSemigroup.IsAmple S)
    {e f : (derivedAmplePartialCategory S h).toPartialCategory.projections} :
    @LE.le _ (standardProjPartialOrder S h).toLE e f ↔
      (derivedAmplePartialCategory S h).le e.1 f.1 := by
  rw [standardProjPartialOrder_le_iff, AmplePartialCategory.derivedAmplePartialCategory_le]
  exact (DRSemigroup.leR_projections_iff (mem_derived_projections_iff.mp e.2)
    (mem_derived_projections_iff.mp f.2)).symm

/-- `standardProjPartialOrder S h` coincides with `DRSemigroup.projPartialOrder S` across
`D(C(S)) = D(S)`. -/
lemma standardProjPartialOrder_le_iff_projPartialOrder {S : Type u} [DRSemigroup S]
    (h : DRSemigroup.IsAmple S)
    {e f : (derivedAmplePartialCategory S h).toPartialCategory.projections}
    (he : e.1 ∈ DRSemigroup.projections S := mem_derived_projections_iff.mp e.2)
    (hf : f.1 ∈ DRSemigroup.projections S := mem_derived_projections_iff.mp f.2) :
    @LE.le _ (standardProjPartialOrder S h).toLE e f ↔
      @LE.le _ (DRSemigroup.projPartialOrder S).toLE ⟨e.1, he⟩ ⟨f.1, hf⟩ := by
  rw [standardProjPartialOrder_le_iff, DRSemigroup.projPartialOrder_le_iff]

/-- The principal down-set `f(s) = {t ∈ S | t ≤ s}` viewed in `PowerSet C(S)` with respect to
`standardProjPartialOrder S h`. -/
def repSet (S : Type u) [DRSemigroup S] (h : DRSemigroup.IsAmple S) (s : S) :
    PowerSet (derivedAmplePartialCategory S h).toPartialCategory
      (standardProjPartialOrder S h) :=
  ⟨{t : S | DRSemigroup.leR t s}⟩

lemma repSet_def (S : Type u) [DRSemigroup S] (h : DRSemigroup.IsAmple S) (s : S) :
    repSet S h s = ⟨{t : S | DRSemigroup.leR t s}⟩ := by rfl

@[simp, grind =]
lemma mem_repSet_iff {S : Type u} [DRSemigroup S] {h : DRSemigroup.IsAmple S} {s t : S} :
    t ∈ repSet S h s ↔ DRSemigroup.leR t s := by rfl

lemma mem_repSet_iff_derived_le {S : Type u} [DRSemigroup S] {h : DRSemigroup.IsAmple S}
    {s t : S} :
    t ∈ repSet S h s ↔ (derivedAmplePartialCategory S h).le t s :=
  mem_repSet_iff.trans (AmplePartialCategory.derivedAmplePartialCategory_le h t s).symm

lemma self_mem_repSet (S : Type u) [DRSemigroup S] (h : DRSemigroup.IsAmple S) (s : S) :
    s ∈ repSet S h s :=
  mem_repSet_iff.mpr (DRSemigroup.leR_refl s)

lemma repSet_subset_iff {S : Type u} [DRSemigroup S] (h : DRSemigroup.IsAmple S) (a b : S) :
    (repSet S h a).toSet ⊆ (repSet S h b).toSet ↔ DRSemigroup.leR a b := by
  constructor
  · intro hsub
    exact mem_repSet_iff.mp (PowerSet.mem_toSet_iff.mp (hsub (self_mem_repSet S h a)))
  · intro hab t ht
    exact DRSemigroup.leR_trans ht hab

/-- The representation `s ↦ {t | t ≤ s}` preserves multiplication: `f(a * b) = f(a) * f(b)` in
`PowerSet C(S)`. -/
theorem repSet_mul (S : Type u) [DRSemigroup S] (h : DRSemigroup.IsAmple S) (a b : S) :
    repSet S h (a * b) = repSet S h a * repSet S h b := by
  apply PowerSet.ext_mem
  intro c
  rw [PowerSet.mem_mul_iff, mem_repSet_iff]
  constructor
  · intro hc
    have hda : DRSemigroup.ProjLE (DRSemigroup.dom c) (DRSemigroup.dom a) :=
      DRSemigroup.projLE_trans (DRSemigroup.leR_projLE hc) (DRSemigroup.dom_mul_le_dom a b)
    have hca : (DRSemigroup.dom c * a) * b = c := by
      rw [mul_assoc, ← DRSemigroup.leR_eq_dom_mul hc]
    have hcomp : (derivedAmplePartialCategory S h).toPartialCategory.comp?
        (DRSemigroup.dom c * a) (b * DRSemigroup.ran c) = some c := by
      rw [AmplePartialCategory.derivedAmplePartialCategory_comp?]
      have hsplit := h.catTraceComp?_dom_mul_mul_ran (DRSemigroup.dom c * a) b
      rwa [hca, ← mul_assoc, DRSemigroup.dom_mul_dom] at hsplit
    refine ⟨DRSemigroup.dom c * a, ?_, b * DRSemigroup.ran c, ?_, hcomp⟩
    · exact mem_repSet_iff.mpr (DRSemigroup.leR_iff_exists.mpr
        ⟨DRSemigroup.dom c, DRSemigroup.dom_mem_projections c, hda, rfl⟩)
    · have hbr := h.mul_ran_leR (DRSemigroup.dom c * a) b
      rw [hca] at hbr
      exact mem_repSet_iff.mpr hbr
  · rintro ⟨a', ha', b', hb', hab'⟩
    change (derivedAmplePartialCategory S h).comp? a' b' = some c at hab'
    rw [AmplePartialCategory.derivedAmplePartialCategory_comp?] at hab'
    rcases DRSemigroup.catTraceComp?_eq_some_iff.mp hab' with ⟨_, _, rfl⟩
    exact h.mul_le_mul (mem_repSet_iff.mp ha') (mem_repSet_iff.mp hb')

/-- The representation `s ↦ {t | t ≤ s}` preserves `D`: `f(D(a)) = D(f(a))` in `PowerSet C(S)`. -/
theorem repSet_dom (S : Type u) [DRSemigroup S] (h : DRSemigroup.IsAmple S) (a : S) :
    repSet S h (DRSemigroup.dom a) = DRSemigroup.dom (repSet S h a) := by
  apply PowerSet.ext_mem
  intro e
  rw [PowerSet.mem_dom_iff, mem_repSet_iff]
  constructor
  · intro he
    have hed : e = DRSemigroup.dom e := by
      have hproj := DRSemigroup.leR_projLE he
      rw [DRSemigroup.dom_dom] at hproj
      exact (DRSemigroup.leR_eq_dom_mul he).trans (DRSemigroup.projLE_eq_mul hproj).symm
    have heP : e ∈ (derivedAmplePartialCategory S h).toPartialCategory.projections :=
      mem_derived_projections_iff.mpr (hed ▸ DRSemigroup.dom_mem_projections e)
    refine ⟨heP, a, self_mem_repSet S h a, ?_⟩
    rw [standardProjPartialOrder_le_iff]
    change DRSemigroup.ProjLE e ((derivedAmplePartialCategory S h).dom a)
    rw [AmplePartialCategory.derivedAmplePartialCategory_dom]
    have hproj := DRSemigroup.leR_projLE he
    rwa [DRSemigroup.dom_dom, ← hed] at hproj
  · rintro ⟨heP, b, hb, hle⟩
    rw [standardProjPartialOrder_le_iff] at hle
    change DRSemigroup.ProjLE e ((derivedAmplePartialCategory S h).dom b) at hle
    rw [AmplePartialCategory.derivedAmplePartialCategory_dom] at hle
    have hle_da : DRSemigroup.ProjLE e (DRSemigroup.dom a) :=
      DRSemigroup.projLE_trans hle (DRSemigroup.leR_projLE (mem_repSet_iff.mp hb))
    exact (DRSemigroup.leR_projections_iff (mem_derived_projections_iff.mp heP)
      (DRSemigroup.dom_mem_projections a)).mpr hle_da

/-- The representation `s ↦ {t | t ≤ s}` preserves `R`: `f(R(a)) = R(f(a))` in `PowerSet C(S)`. -/
theorem repSet_ran (S : Type u) [DRSemigroup S] (h : DRSemigroup.IsAmple S) (a : S) :
    repSet S h (DRSemigroup.ran a) = DRSemigroup.ran (repSet S h a) := by
  apply PowerSet.ext_mem
  intro e
  rw [PowerSet.mem_ran_iff, mem_repSet_iff]
  constructor
  · intro he
    have hed : e = DRSemigroup.dom e := by
      have hproj := DRSemigroup.leR_projLE he
      rw [DRSemigroup.dom_ran] at hproj
      exact (DRSemigroup.leR_eq_dom_mul he).trans (DRSemigroup.projLE_eq_mul hproj).symm
    have heP : e ∈ (derivedAmplePartialCategory S h).toPartialCategory.projections :=
      mem_derived_projections_iff.mpr (hed ▸ DRSemigroup.dom_mem_projections e)
    have heL := DRSemigroup.leL_projLE (h.leR_iff_leL.mp he)
    rw [DRSemigroup.ran_ran] at heL
    have her : DRSemigroup.ran e = e :=
      DRSemigroup.ran_eq_self_of_mem_projections (mem_derived_projections_iff.mp heP)
    refine ⟨heP, a, self_mem_repSet S h a, ?_⟩
    rw [standardProjPartialOrder_le_iff]
    change DRSemigroup.ProjLE e ((derivedAmplePartialCategory S h).ran a)
    rw [AmplePartialCategory.derivedAmplePartialCategory_ran]
    rwa [her] at heL
  · rintro ⟨heP, b, hb, hle⟩
    rw [standardProjPartialOrder_le_iff] at hle
    change DRSemigroup.ProjLE e ((derivedAmplePartialCategory S h).ran b) at hle
    rw [AmplePartialCategory.derivedAmplePartialCategory_ran] at hle
    have hbL := h.leR_iff_leL.mp (mem_repSet_iff.mp hb)
    have hle_ra : DRSemigroup.ProjLE e (DRSemigroup.ran a) :=
      DRSemigroup.projLE_trans hle (DRSemigroup.leL_projLE hbL)
    exact (DRSemigroup.leR_projections_iff (mem_derived_projections_iff.mp heP)
      (DRSemigroup.ran_mem_projections a)).mpr hle_ra

/-- Every `repSet S h s` is a partial isometry in `PI(C(S))`. -/
theorem repSet_mem_partialIsometries (S : Type u) [DRSemigroup S] (h : DRSemigroup.IsAmple S)
    (s : S) :
    repSet S h s ∈ partialIsometries (derivedAmplePartialCategory S h).toPartialCategory
      (standardProjPartialOrder S h) := by
  rw [mem_partialIsometries_iff, PowerSet.isPartialIsometry_iff,
    ← DRSemigroup.mem_bideterministic_iff, PowerSet.mem_bideterministic_iff]
  refine ⟨fun a ha b hb ↦ ?_, fun a ha b hb hdom ↦ ?_⟩
  · rw [standardProjPartialOrder_le_iff, standardProjPartialOrder_le_iff]
    change DRSemigroup.ProjLE ((derivedAmplePartialCategory S h).dom a)
        ((derivedAmplePartialCategory S h).dom b) ↔
      DRSemigroup.ProjLE ((derivedAmplePartialCategory S h).ran a)
        ((derivedAmplePartialCategory S h).ran b)
    rw [AmplePartialCategory.derivedAmplePartialCategory_dom,
      AmplePartialCategory.derivedAmplePartialCategory_dom,
      AmplePartialCategory.derivedAmplePartialCategory_ran,
      AmplePartialCategory.derivedAmplePartialCategory_ran]
    have haR := mem_repSet_iff.mp ha
    have hbR := mem_repSet_iff.mp hb
    constructor
    · intro hdom
      have hab : DRSemigroup.leR a b := by
        refine DRSemigroup.leR_iff.mpr ⟨hdom, ?_⟩
        calc
          a = DRSemigroup.dom a * s := DRSemigroup.leR_eq_dom_mul haR
          _ = (DRSemigroup.dom a * DRSemigroup.dom b) * s := by
            rw [← DRSemigroup.projLE_eq_mul hdom]
          _ = DRSemigroup.dom a * (DRSemigroup.dom b * s) := mul_assoc _ _ _
          _ = DRSemigroup.dom a * b := by rw [← DRSemigroup.leR_eq_dom_mul hbR]
      exact DRSemigroup.leL_projLE (h.leR_iff_leL.mp hab)
    · intro hran
      have haL := h.leR_iff_leL.mp haR
      have hbL := h.leR_iff_leL.mp hbR
      have habL : DRSemigroup.leL a b := by
        refine DRSemigroup.leL_iff.mpr ⟨hran, ?_⟩
        calc
          a = s * DRSemigroup.ran a := DRSemigroup.leL_eq_mul_ran haL
          _ = s * (DRSemigroup.ran b * DRSemigroup.ran a) := by
            rw [← DRSemigroup.projLE_eq_mul_symm hran]
          _ = (s * DRSemigroup.ran b) * DRSemigroup.ran a := (mul_assoc _ _ _).symm
          _ = b * DRSemigroup.ran a := by rw [← DRSemigroup.leL_eq_mul_ran hbL]
      exact DRSemigroup.leR_projLE (h.leR_iff_leL.mpr habL)
  · change (derivedAmplePartialCategory S h).dom a =
      (derivedAmplePartialCategory S h).dom b at hdom
    rw [AmplePartialCategory.derivedAmplePartialCategory_dom,
      AmplePartialCategory.derivedAmplePartialCategory_dom] at hdom
    have haR := mem_repSet_iff.mp ha
    have hbR := mem_repSet_iff.mp hb
    calc
      a = DRSemigroup.dom a * s := DRSemigroup.leR_eq_dom_mul haR
      _ = DRSemigroup.dom b * s := by rw [hdom]
      _ = b := (DRSemigroup.leR_eq_dom_mul hbR).symm

/-- The canonical representation DR-homomorphism `S → PI(C(S))`, `s ↦ {t ∈ S | t ≤ s}`. -/
noncomputable def repDRHom (S : Type u) [DRSemigroup S] (h : DRSemigroup.IsAmple S) :
    @DRHom S
      (partialIsometries (derivedAmplePartialCategory S h).toPartialCategory
        (standardProjPartialOrder S h))
      _ (partialIsometriesDRSemigroup _ _) :=
  let _ := partialIsometriesDRSemigroup
    (derivedAmplePartialCategory S h).toPartialCategory (standardProjPartialOrder S h)
  { toFun := fun s ↦ ⟨repSet S h s, repSet_mem_partialIsometries S h s⟩
    map_mul' := fun a b ↦ by
      apply Subtype.ext
      rw [partialIsometries_mul_coe]
      exact repSet_mul S h a b
    map_dom' := fun a ↦ by
      apply Subtype.ext
      rw [partialIsometriesDRSemigroup_dom_coe]
      exact repSet_dom S h a
    map_ran' := fun a ↦ by
      apply Subtype.ext
      rw [partialIsometriesDRSemigroup_ran_coe]
      exact repSet_ran S h a }

@[simp, grind =]
lemma repDRHom_apply_coe (S : Type u) [DRSemigroup S] (h : DRSemigroup.IsAmple S) (s : S) :
    (repDRHom S h s).1 = repSet S h s := by rfl

lemma repDRHom_apply (S : Type u) [DRSemigroup S] (h : DRSemigroup.IsAmple S) (s : S) :
    repDRHom S h s = ⟨repSet S h s, repSet_mem_partialIsometries S h s⟩ := by rfl

/-- The representation homomorphism `repDRHom S h : S → PI(C(S))` is injective. -/
theorem repDRHom_injective (S : Type u) [DRSemigroup S] (h : DRSemigroup.IsAmple S) :
    Function.Injective (repDRHom S h) := by
  intro a b hab
  have hset : repSet S h a = repSet S h b := by
    simpa [repDRHom_apply_coe] using congrArg Subtype.val hab
  have ha : DRSemigroup.leR a b := mem_repSet_iff.mp (hset ▸ self_mem_repSet S h a)
  have hb : DRSemigroup.leR b a := mem_repSet_iff.mp (hset.symm ▸ self_mem_repSet S h b)
  exact DRSemigroup.leR_antisymm ha hb

/-- Every DR-semigroup `S` satisfying the ample conditions admits an injective DR-homomorphism
into `PI(C)` for some partial category `C` with partially ordered projections `D(C)`. -/
theorem exists_partialCategory_embedding (S : Type u) [DRSemigroup S]
    (h : DRSemigroup.IsAmple S) :
    ∃ (C : Type u) (P : PartialCategory C) (ord : PartialOrder P.projections)
      (f : @DRHom S (partialIsometries P ord) _ (partialIsometriesDRSemigroup P ord)),
      Function.Injective f :=
  ⟨S, (derivedAmplePartialCategory S h).toPartialCategory, standardProjPartialOrder S h,
    repDRHom S h, repDRHom_injective S h⟩

end Embedding

/-! ### Intended-Domain Joint Non-Vacuity Checks -/

section NonVacuity

/-- `P_SO(Bool)` is nontrivial. -/
theorem nontrivial_strongOrderPresPFun_bool : Nontrivial (StrongOrderPresPFun Bool) := by
  refine ⟨⟨closureEmbedDRHom Bool ∅, closureEmbedDRHom Bool {false}, fun h ↦ ?_⟩⟩
  have heq : (∅ : Set Bool) = {false} := closureEmbedDRHom_injective Bool h
  have hmem : false ∈ (∅ : Set Bool) := heq ▸ rfl
  exact hmem

/-- Joint non-vacuity check on `P_SO(Bool)`: `Nontrivial`, `IsAmple`, `¬ IsDRCSemigroup`,
`¬ IsRestrictionSemigroup`, the trace-to-cat implication, multiplicative splitting, the derived
ample partial category, and injectivity of the representation all hold simultaneously. -/
theorem strongOrderPresPFun_bool_joint_nonvacuity :
    Nontrivial (StrongOrderPresPFun Bool) ∧
    DRSemigroup.IsAmple (StrongOrderPresPFun Bool) ∧
    ¬ DRSemigroup.IsDRCSemigroup (StrongOrderPresPFun Bool) ∧
    ¬ DRSemigroup.IsRestrictionSemigroup (StrongOrderPresPFun Bool) ∧
    (∀ x y : StrongOrderPresPFun Bool, DRSemigroup.TraceRel x y → DRSemigroup.CatRel x y) ∧
    (∀ x y : StrongOrderPresPFun Bool,
      DRSemigroup.catTraceComp? (DRSemigroup.dom (x * y) * x) (y * DRSemigroup.ran (x * y)) =
        some (x * y)) ∧
    (∃ A : AmplePartialCategory (StrongOrderPresPFun Bool),
      A = derivedAmplePartialCategory (StrongOrderPresPFun Bool)
        (StrongOrderPresPFun.isAmple Bool)) ∧
    Function.Injective
      (repDRHom (StrongOrderPresPFun Bool) (StrongOrderPresPFun.isAmple Bool)) := by
  have hamp := StrongOrderPresPFun.isAmple Bool
  have hdrc := not_isDRCSemigroup_strongOrderPresPFun_bool
  have hrest : ¬ DRSemigroup.IsRestrictionSemigroup (StrongOrderPresPFun Bool) := by
    rw [DRSemigroup.isRestrictionSemigroup_iff]
    exact fun h ↦ hdrc h.1
  refine ⟨nontrivial_strongOrderPresPFun_bool, hamp, hdrc, hrest,
    DRSemigroup.isAmple_iff_traceRel_imp_catRel.mp hamp,
    fun x y ↦ hamp.catTraceComp?_dom_mul_mul_ran x y,
    ⟨derivedAmplePartialCategory _ hamp, rfl⟩,
    repDRHom_injective _ hamp⟩

private def mkBoundedIntPair (x y : ℤ) (hxy : x ≤ y) (hlt : y - x < (5 : ℤ)) :
    PartialCategory.boundedIntSet 5 :=
  ⟨⟨(x, y), hxy⟩, PartialCategory.mem_boundedIntSet_iff.mpr hlt⟩

private lemma pair_mem_partialIsometries_boundedIntFive
    (u v : PartialCategory.boundedIntSet 5)
    (hfst : u.1.1.1 ≠ v.1.1.1) (hsnd : u.1.1.2 ≠ v.1.1.2) :
    (⟨{u, v}⟩ : PowerSet (PartialCategory.boundedIntPartialCategory 5)
        (discretePartialOrder _)) ∈
      partialIsometries (PartialCategory.boundedIntPartialCategory 5)
        (discretePartialOrder _) := by
  rw [mem_partialIsometries_discrete_iff]
  refine ⟨fun a ha b hb h ↦ ?_, fun a ha b hb h ↦ ?_⟩
  · have h1 := congrArg (fun p ↦ p.1.1.1) h
    simp only [PartialCategory.boundedIntPartialCategory_dom] at h1
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      first | rfl | exact absurd h1 hfst | exact absurd h1.symm hfst
  · have h1 := congrArg (fun p ↦ p.1.1.1) h
    simp only [PartialCategory.boundedIntPartialCategory_ran] at h1
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      first | rfl | exact absurd h1 hsnd | exact absurd h1.symm hsnd

/-- `PI(P_5)` (partial isometries on `boundedIntPartialCategory 5` with discrete projection order)
is nontrivial. -/
theorem nontrivial_partialIsometries_boundedIntFive :
    Nontrivial (partialIsometries (PartialCategory.boundedIntPartialCategory 5)
      (discretePartialOrder _)) := by
  let P := PartialCategory.boundedIntPartialCategory 5
  let ord := discretePartialOrder P.projections
  let p00 := mkBoundedIntPair 0 0 (by decide) (by decide)
  have h0 : (⟨∅⟩ : PowerSet P ord) ∈ partialIsometries P ord := by
    rw [mem_partialIsometries_discrete_iff]
    exact ⟨fun _ ha ↦ False.elim ha, fun _ ha ↦ False.elim ha⟩
  have h1 : (⟨{p00}⟩ : PowerSet P ord) ∈ partialIsometries P ord := by
    rw [mem_partialIsometries_discrete_iff]
    exact ⟨fun a ha b hb _ ↦ (Set.mem_singleton_iff.mp ha).trans
        (Set.mem_singleton_iff.mp hb).symm,
      fun a ha b hb _ ↦ (Set.mem_singleton_iff.mp ha).trans
        (Set.mem_singleton_iff.mp hb).symm⟩
  refine ⟨⟨⟨⟨∅⟩, h0⟩, ⟨⟨{p00}⟩, h1⟩, fun heq ↦ ?_⟩⟩
  have hset : (⟨∅⟩ : PowerSet P ord) = ⟨{p00}⟩ := congrArg Subtype.val heq
  have hmem : p00 ∈ (⟨∅⟩ : PowerSet P ord) := hset ▸ PowerSet.mem_mk.mpr rfl
  exact hmem

/-- `PI(P_5)` fails the cat-semigroup condition (`R(f) = D(g)` while `D(f * g) ≠ D(f)`). -/
theorem not_isCatSemigroup_partialIsometries_boundedIntFive :
    ¬ @DRSemigroup.IsCatSemigroup
      (partialIsometries (PartialCategory.boundedIntPartialCategory 5) (discretePartialOrder _))
      (partialIsometriesDRSemigroup _ _) := by
  intro hcat
  let P := PartialCategory.boundedIntPartialCategory 5
  let ord := discretePartialOrder P.projections
  let p13 := mkBoundedIntPair 1 3 (by decide) (by decide)
  let p37 := mkBoundedIntPair 3 7 (by decide) (by decide)
  let p35 := mkBoundedIntPair 3 5 (by decide) (by decide)
  let p79 := mkBoundedIntPair 7 9 (by decide) (by decide)
  let p33 := mkBoundedIntPair 3 3 (by decide) (by decide)
  let fSet : PowerSet P ord := ⟨{p13, p37}⟩
  let gSet : PowerSet P ord := ⟨{p35, p79}⟩
  have hf := pair_mem_partialIsometries_boundedIntFive p13 p37 (by decide) (by decide)
  have hg := pair_mem_partialIsometries_boundedIntFive p35 p79 (by decide) (by decide)
  let _ := partialIsometriesDRSemigroup P ord
  let f : partialIsometries P ord := ⟨fSet, hf⟩
  let g : partialIsometries P ord := ⟨gSet, hg⟩
  have hr13_d35 : P.ran p13 = P.dom p35 := by
    apply Subtype.ext; apply Subtype.ext; dsimp only [P]
    rw [PartialCategory.boundedIntPartialCategory_ran,
      PartialCategory.boundedIntPartialCategory_dom]
    rfl
  have hr37_d79 : P.ran p37 = P.dom p79 := by
    apply Subtype.ext; apply Subtype.ext; dsimp only [P]
    rw [PartialCategory.boundedIntPartialCategory_ran,
      PartialCategory.boundedIntPartialCategory_dom]
    rfl
  have hrg : DRSemigroup.ran f = DRSemigroup.dom g := by
    apply Subtype.ext
    rw [partialIsometriesDRSemigroup_ran_coe, partialIsometriesDRSemigroup_dom_coe]
    apply PowerSet.ext_mem; intro e; constructor
    · intro hmem
      rcases PowerSet.mem_ran_iff.mp hmem with ⟨_, a, ha, hle⟩
      have he : e = P.ran a := congrArg Subtype.val (discretePartialOrder_le_iff.mp hle)
      rcases ha with rfl | rfl
      · have he' : e = P.dom p35 := he.trans hr13_d35
        rw [he']
        exact PowerSet.mem_dom_iff.mpr ⟨P.dom_mem_projections p35, p35, Or.inl rfl,
          discretePartialOrder_le_iff.mpr rfl⟩
      · have he' : e = P.dom p79 := he.trans hr37_d79
        rw [he']
        exact PowerSet.mem_dom_iff.mpr ⟨P.dom_mem_projections p79, p79, Or.inr rfl,
          discretePartialOrder_le_iff.mpr rfl⟩
    · intro hmem
      rcases PowerSet.mem_dom_iff.mp hmem with ⟨_, b, hb, hle⟩
      have he : e = P.dom b := congrArg Subtype.val (discretePartialOrder_le_iff.mp hle)
      rcases hb with rfl | rfl
      · have he' : e = P.ran p13 := he.trans hr13_d35.symm
        rw [he']
        exact PowerSet.mem_ran_iff.mpr ⟨P.ran_mem_projections p13, p13, Or.inl rfl,
          discretePartialOrder_le_iff.mpr rfl⟩
      · have he' : e = P.ran p37 := he.trans hr37_d79.symm
        rw [he']
        exact PowerSet.mem_ran_iff.mpr ⟨P.ran_mem_projections p37, p37, Or.inr rfl,
          discretePartialOrder_le_iff.mpr rfl⟩
  have hdom_eq : DRSemigroup.dom (fSet * gSet) = DRSemigroup.dom fSet := by
    have hcat_fg := congrArg Subtype.val ((DRSemigroup.isCatSemigroup_iff.mp hcat f g hrg).1)
    simpa [partialIsometriesDRSemigroup_dom_coe, partialIsometries_mul_coe P ord f g] using
      hcat_fg
  have hp33_eq : p33 = P.dom p37 := by
    apply Subtype.ext; apply Subtype.ext; dsimp only [P]
    rw [PartialCategory.boundedIntPartialCategory_dom]
    rfl
  have hp33_mem : p33 ∈ DRSemigroup.dom fSet := by
    rw [hp33_eq]
    exact PowerSet.mem_dom_iff.mpr ⟨P.dom_mem_projections p37, p37, Or.inr rfl,
      discretePartialOrder_le_iff.mpr rfl⟩
  have hp33_not_mem : p33 ∉ DRSemigroup.dom (fSet * gSet) := by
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
  exact hp33_not_mem (hdom_eq ▸ hp33_mem)

/-- The derived ample partial category `C(PI(P_5))` is not a category. -/
theorem not_isCategory_derived_partialIsometries_boundedIntFive :
    ¬ (@derivedAmplePartialCategory _
        (partialIsometriesDRSemigroup (PartialCategory.boundedIntPartialCategory 5)
          (discretePartialOrder _))
        (isAmple_partialIsometries _ _)).toPartialCategory.IsCategory := by
  let _ := partialIsometriesDRSemigroup
    (PartialCategory.boundedIntPartialCategory 5) (discretePartialOrder _)
  rw [AmplePartialCategory.derivedAmplePartialCategory_toPartialCategory_def,
    DRSemigroup.IsAmple.isCategory_catTracePartialCategory_iff]
  exact not_isCatSemigroup_partialIsometries_boundedIntFive

/-- Joint non-vacuity check on `PI(P_5)`: `Nontrivial`, `IsAmple`, `¬ IsDRCSemigroup`,
`¬ IsRestrictionSemigroup`, `¬ IsCatSemigroup`, `¬ IsCategory C(PI(P_5))`, the trace-to-cat
implication, multiplicative splitting, and injectivity of the representation hold together. -/
theorem partialIsometries_boundedIntFive_joint_nonvacuity :
    let P := PartialCategory.boundedIntPartialCategory 5
    let ord := discretePartialOrder P.projections
    let S := partialIsometries P ord
    let _ := partialIsometriesDRSemigroup P ord
    let h := isAmple_partialIsometries P ord
    Nontrivial S ∧
    DRSemigroup.IsAmple S ∧
    ¬ DRSemigroup.IsDRCSemigroup S ∧
    ¬ DRSemigroup.IsRestrictionSemigroup S ∧
    ¬ DRSemigroup.IsCatSemigroup S ∧
    ¬ (derivedAmplePartialCategory S h).toPartialCategory.IsCategory ∧
    (∀ x y : S, DRSemigroup.TraceRel x y → DRSemigroup.CatRel x y) ∧
    (∀ x y : S,
      DRSemigroup.catTraceComp? (DRSemigroup.dom (x * y) * x) (y * DRSemigroup.ran (x * y)) =
        some (x * y)) ∧
    Function.Injective (repDRHom S h) := by
  let P := PartialCategory.boundedIntPartialCategory 5
  let ord := discretePartialOrder P.projections
  let S := partialIsometries P ord
  let _ := partialIsometriesDRSemigroup P ord
  have h : DRSemigroup.IsAmple S := isAmple_partialIsometries P ord
  refine ⟨nontrivial_partialIsometries_boundedIntFive, h,
    not_isDRCSemigroup_partialIsometries_boundedIntFive,
    not_isRestrictionSemigroup_partialIsometries_boundedIntFive,
    not_isCatSemigroup_partialIsometries_boundedIntFive,
    not_isCategory_derived_partialIsometries_boundedIntFive,
    DRSemigroup.isAmple_iff_traceRel_imp_catRel.mp h, ?_,
    repDRHom_injective S h⟩
  intro x y
  have hsplit := @DRSemigroup.IsAmple.catTraceComp?_dom_mul_mul_ran _
    (partialIsometriesDRSemigroup P ord) h x y
  simp only [partialIsometries_mul_eq] at hsplit
  exact hsplit

end NonVacuity

end Papers.arxiv_2504_20397
