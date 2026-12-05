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
# The `(cat, trace)`-Product and Ample Partial Categories

Sections 4.2 and 4.3 of Tim Stokes, *On DR-semigroups satisfying the ample conditions*
(`arXiv:2504.20397`): the `(cat, trace)`-product, characterization of the ample conditions via
`trace(x, y) → cat(x, y)` (Thm 4.1), derived partial category (Cor 4.2), `xy = D(xy)x ∘ yR(xy)`
(Prop 4.3), maximality of `D(xy)x` and `yR(xy)` (Prop 4.4), ample partial categories
`(APC1)`–`(APC8)`, Lemma 4.5 and meet-semilattice of projections, Corollary 4.6, `(APC8)`
uniqueness, restriction/corestriction and matching terms (Prop 4.7), and `C(S)` (Thm 4.8).

## Source correspondence

- `DRampleRev.tex` Sec 4.2:
  - `CatRel`, `TraceRel`, `catTraceComp?`; Thm `\ref{equiv}` (`isAmple_iff_traceRel_imp_catRel`);
    Cor `\ref{several2}` (`IsAmple.catTracePartialCategory`,
    `IsAmple.isCategory_catTracePartialCategory_iff`); Prop `\ref{split}`
    (`IsAmple.catTraceComp?_dom_mul_mul_ran`); Prop `\ref{corlargest}`
    (`IsAmple.isGreatest_catTraceComp?`).
- `DRampleRev.tex` Sec 4.3:
  - `(APC1)`–`(APC8)` (`AmplePartialCategory`); Lem `\ref{lemapc}` & semilattice
    (`mem_projections_of_le`, `le_of_le_of_dom_le`, `le_of_le_of_ran_le`, `projSemilatticeInf`);
    Cor `\ref{lemapccor}` & `(APC8)` (`eq_of_le_of_le_of_dom_or_ran`,
    `unique_comp_of_le_comp`, `existsUnique_comp_of_le_comp`); Prop 4.7 (`atMostOne_restrict`,
    `restrict?`, `atMostOne_corestrict`, `corestrict?`, `matchingTerm`,
    `isGreatest_matchingTerm`, `isGreatest_matchingTerm_of_isCategory`);
    Thm 4.8 (`derivedAmplePartialCategory`).
-/

public section

namespace Papers.arxiv_2504_20397

universe u

/-! ### Section 4.2: The `(cat, trace)`-Product and Partial Categories -/

namespace DRSemigroup

section CatTrace

variable {S : Type u} [DRSemigroup S]

/-- The category composability predicate `cat(x, y) ↔ R(x) = D(y)`. -/
def CatRel (x y : S) : Prop := ran x = dom y

lemma catRel_def (x y : S) : CatRel x y = (ran x = dom y) := by rfl

@[simp, grind =] lemma catRel_iff {x y : S} : CatRel x y ↔ ran x = dom y := by rfl

/-- The trace condition `trace(x, y) ↔ D(x * y) = D(x) ∧ R(x * y) = R(y)`. -/
def TraceRel (x y : S) : Prop := dom (x * y) = dom x ∧ ran (x * y) = ran y

lemma traceRel_def (x y : S) :
    TraceRel x y = (dom (x * y) = dom x ∧ ran (x * y) = ran y) := by rfl

@[simp, grind =] lemma traceRel_iff {x y : S} :
    TraceRel x y ↔ dom (x * y) = dom x ∧ ran (x * y) = ran y := by rfl

/-- The `(cat, trace)`-product `x ∘ y = x * y`, defined iff `CatRel x y ∧ TraceRel x y`. -/
noncomputable def catTraceComp? (x y : S) : Option S := by
  classical exact if CatRel x y ∧ TraceRel x y then some (x * y) else none

lemma catTraceComp?_of_pos {x y : S} (hc : CatRel x y) (ht : TraceRel x y) :
    catTraceComp? x y = some (x * y) := by
  classical
  change (if CatRel x y ∧ TraceRel x y then some (x * y) else none) = some (x * y)
  exact ite_eq_left_iff.mpr fun nh ↦ absurd ⟨hc, ht⟩ nh

lemma catTraceComp?_of_neg {x y : S} (h : ¬ (CatRel x y ∧ TraceRel x y)) :
    catTraceComp? x y = none := by
  classical
  change (if CatRel x y ∧ TraceRel x y then some (x * y) else none) = none
  exact ite_eq_right_iff.mpr fun ph ↦ absurd ph h

@[simp, grind =] lemma catTraceComp?_isSome_iff {x y : S} :
    (catTraceComp? x y).isSome ↔ CatRel x y ∧ TraceRel x y := by
  by_cases h : CatRel x y ∧ TraceRel x y
  · rw [catTraceComp?_of_pos h.1 h.2]; exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · rw [catTraceComp?_of_neg h]; exact ⟨(fun h' ↦ by cases h'), fun h' ↦ absurd h' h⟩

@[grind =] lemma catTraceComp?_eq_some_iff {x y z : S} :
    catTraceComp? x y = some z ↔ CatRel x y ∧ TraceRel x y ∧ x * y = z := by
  by_cases h : CatRel x y ∧ TraceRel x y
  · rw [catTraceComp?_of_pos h.1 h.2]
    exact ⟨fun hz ↦ ⟨h.1, h.2, Option.some.inj hz⟩, fun hz ↦ congrArg some hz.2.2⟩
  · rw [catTraceComp?_of_neg h]
    exact ⟨(fun hz ↦ by cases hz), fun hz ↦ absurd ⟨hz.1, hz.2.1⟩ h⟩

lemma ran_eq_dom_of_catTraceComp? {x y : S} (h : (catTraceComp? x y).isSome) :
    ran x = dom y := (catTraceComp?_isSome_iff.mp h).1

lemma dom_eq_of_catTraceComp? {x y z : S} (h : catTraceComp? x y = some z) :
    dom z = dom x := by rcases catTraceComp?_eq_some_iff.mp h with ⟨_, ht, rfl⟩; exact ht.1

lemma ran_eq_of_catTraceComp? {x y z : S} (h : catTraceComp? x y = some z) :
    ran z = ran y := by rcases catTraceComp?_eq_some_iff.mp h with ⟨_, ht, rfl⟩; exact ht.2

@[simp] lemma catTraceComp?_dom_self (x : S) : catTraceComp? (dom x) x = some x := by
  rw [catTraceComp?_eq_some_iff]; exact ⟨ran_dom x, ⟨by simp, by simp⟩, dom_mul x⟩

@[simp] lemma catTraceComp?_self_ran (x : S) : catTraceComp? x (ran x) = some x := by
  rw [catTraceComp?_eq_some_iff]; exact ⟨(dom_ran x).symm, ⟨by simp, by simp⟩, mul_ran x⟩

/-- `S` satisfies the ample conditions if and only if `trace(x, y) → cat(x, y)` holds for all
`x, y ∈ S`. -/
theorem isAmple_iff_traceRel_imp_catRel :
    IsAmple S ↔ ∀ x y : S, TraceRel x y → CatRel x y := by
  constructor
  · intro h x y ht
    rcases isAmple_iff.mp h with ⟨hl, hr⟩
    rcases traceRel_iff.mp ht with ⟨hd, hr'⟩
    have hdx : dom (x * dom y) = dom x := by
      have h1 := dom_mul_le_dom_mul_dom x y; rw [hd] at h1
      exact projLE_antisymm (dom_mul_dom_le_dom x y) h1
    have hry : ran (ran x * y) = ran y := by
      have h1 := ran_mul_le_ran_ran_mul x y; rw [hr'] at h1
      exact projLE_antisymm (ran_ran_mul_le_ran x y) h1
    exact projLE_antisymm
      ((ran_le_iff (dom_mem_projections y) x).mp (by rw [hl.mul_dom x y, hdx, dom_mul]))
      ((dom_le_iff (ran_mem_projections x) y).mp (by rw [hr.ran_mul y x, hry, mul_ran]))
  · intro h
    have htr : ∀ x y : S, ran (dom (x * y) * x) = dom (y * ran (x * y)) := fun x y ↦ by
      have hmul : (dom (x * y) * x) * (y * ran (x * y)) = x * y := by
        rw [mul_assoc (dom (x * y)) x _, ← mul_assoc x y _, mul_ran, dom_mul]
      exact h _ _ ⟨by rw [hmul]; exact dom_mul_eq_dom_dom_mul_left x y,
        by rw [hmul]; exact ran_mul_eq_ran_mul_ran_right x y⟩
    rw [isAmple_iff, isLeftAmple_iff, isRightAmple_iff]
    refine ⟨fun x e he ↦ ?_, fun y e he ↦ ?_⟩
    · have hle : ProjLE (ran (x * e)) e := by
        have h1 := ran_mul_le_ran x e; rwa [ran_eq_self_of_mem_projections he] at h1
      have hran_eq : ran (dom (x * e) * x) = ran (x * e) := by
        rw [htr x e, ← projLE_eq_mul_symm hle, dom_ran]
      calc
        x * e = dom (x * e) * ((x * e) * ran (x * e)) := by rw [mul_ran, dom_mul]
        _ = (dom (x * e) * x) * (e * ran (x * e)) := by simp only [mul_assoc]
        _ = (dom (x * e) * x) * ran (dom (x * e) * x) := by
          rw [← projLE_eq_mul_symm hle, hran_eq]
        _ = dom (x * e) * x := mul_ran _
    · have hle : ProjLE (dom (e * y)) e := by
        have h1 := dom_mul_le_dom e y; rwa [dom_eq_self_of_mem_projections he] at h1
      have hdom_eq : dom (y * ran (e * y)) = dom (e * y) := by
        rw [← htr e y, ← projLE_eq_mul hle, ran_dom]
      calc
        e * y = (dom (e * y) * (e * y)) * ran (e * y) := by rw [dom_mul, mul_ran]
        _ = (dom (e * y) * e) * (y * ran (e * y)) := by simp only [mul_assoc]
        _ = dom (y * ran (e * y)) * (y * ran (e * y)) := by
          rw [← projLE_eq_mul hle, hdom_eq]
        _ = y * ran (e * y) := dom_mul _

private lemma catTraceComp?_bind_left_of_right {x y z w : S} (h : IsAmple S)
    (hbind : (catTraceComp? y z).bind (catTraceComp? x ·) = some w) :
    (catTraceComp? x y).bind (catTraceComp? · z) = some w := by
  have hr := (isAmple_iff.mp h).2
  cases hyz : catTraceComp? y z with
  | none => rw [hyz] at hbind; simp at hbind
  | some v =>
    rw [hyz, Option.bind_some] at hbind
    rcases catTraceComp?_eq_some_iff.mp hyz with ⟨hcat_yz, htr_yz, rfl⟩
    rcases catTraceComp?_eq_some_iff.mp hbind with ⟨hcat_xyz, htr_xyz, rfl⟩
    have hdom_xy : dom (x * y) = dom x := by
      have h1 := dom_mul_le_dom (x * y) z; rw [mul_assoc, htr_xyz.1] at h1
      exact projLE_antisymm (dom_mul_le_dom x y) h1
    have hran_xy : ran (x * y) = ran y := by
      have he_le : ProjLE (ran (x * y)) (dom z) := hcat_yz ▸ ran_mul_le_ran x y
      have hrz : ran (ran (x * y) * z) = ran z := by
        have h1 : ProjLE (ran ((x * y) * z)) (ran (ran (x * y) * z)) := by
          have heq : (x * y) * z = (x * y) * (ran (x * y) * z) := by rw [← mul_assoc, mul_ran]
          nth_rw 1 [heq]; exact ran_mul_le_ran (x * y) (ran (x * y) * z)
        rw [mul_assoc, htr_xyz.2, htr_yz.2] at h1
        exact projLE_antisymm (ran_mul_le_ran (ran (x * y)) z) h1
      have hdz := (dom_le_iff (ran_mem_projections (x * y)) z).mp
        (by rw [hr.ran_mul z (x * y), hrz, mul_ran])
      exact (projLE_antisymm he_le hdz).trans hcat_yz.symm
    have htr_xy_z : TraceRel (x * y) z :=
      ⟨by rw [mul_assoc, htr_xyz.1, hdom_xy], by rw [mul_assoc, htr_xyz.2, htr_yz.2]⟩
    rw [catTraceComp?_of_pos (hcat_xyz.trans htr_yz.1) ⟨hdom_xy, hran_xy⟩, Option.bind_some,
      catTraceComp?_of_pos (hran_xy.trans hcat_yz) htr_xy_z, mul_assoc]

private lemma catTraceComp?_bind_right_of_left {x y z w : S} (h : IsAmple S)
    (hbind : (catTraceComp? x y).bind (catTraceComp? · z) = some w) :
    (catTraceComp? y z).bind (catTraceComp? x ·) = some w := by
  have hl := (isAmple_iff.mp h).1
  cases hxy : catTraceComp? x y with
  | none => rw [hxy] at hbind; simp at hbind
  | some u =>
    rw [hxy, Option.bind_some] at hbind
    rcases catTraceComp?_eq_some_iff.mp hxy with ⟨hcat_xy, htr_xy, rfl⟩
    rcases catTraceComp?_eq_some_iff.mp hbind with ⟨hcat_xyz, htr_xyz, rfl⟩
    have hran_yz : ran (y * z) = ran z := by
      have h1 := ran_mul_le_ran x (y * z); rw [← mul_assoc, htr_xyz.2] at h1
      exact projLE_antisymm (ran_mul_le_ran y z) h1
    have hdom_yz : dom (y * z) = dom y := by
      have hf_le : ProjLE (dom (y * z)) (ran x) := hcat_xy.symm ▸ dom_mul_le_dom y z
      have hdx : dom (x * dom (y * z)) = dom x := by
        have h1 : ProjLE (dom (x * (y * z))) (dom (x * dom (y * z))) := by
          have heq : x * (y * z) = (x * dom (y * z)) * (y * z) := by rw [mul_assoc, dom_mul]
          nth_rw 1 [heq]; exact dom_mul_le_dom (x * dom (y * z)) (y * z)
        rw [← mul_assoc, htr_xyz.1, htr_xy.1] at h1
        exact projLE_antisymm (dom_mul_le_dom x (dom (y * z))) h1
      have hrx := (ran_le_iff (dom_mem_projections (y * z)) x).mp
        (by rw [hl.mul_dom x (y * z), hdx, dom_mul])
      exact (projLE_antisymm hf_le hrx).trans hcat_xy
    have htr_x_yz : TraceRel x (y * z) :=
      ⟨by rw [← mul_assoc, htr_xyz.1, htr_xy.1], by rw [← mul_assoc, htr_xyz.2, hran_yz]⟩
    rw [catTraceComp?_of_pos (htr_xy.2.symm.trans hcat_xyz) ⟨hdom_yz, hran_yz⟩, Option.bind_some,
      catTraceComp?_of_pos (hcat_xy.trans hdom_yz.symm) htr_x_yz, mul_assoc]

/-- Under the ample conditions, `(S, ∘, D, R)` under the `(cat, trace)`-product forms a
partial category. -/
noncomputable def IsAmple.catTracePartialCategory (h : IsAmple S) : PartialCategory S where
  comp? := catTraceComp?
  comp?_assoc x y z := by
    ext w; exact ⟨fun hw ↦ by simp [catTraceComp?_bind_left_of_right h hw],
      fun hw ↦ by simp [catTraceComp?_bind_right_of_left h hw]⟩
  dom := dom
  ran := ran
  dom_comp? := catTraceComp?_dom_self
  comp?_ran := catTraceComp?_self_ran
  ran_eq_dom_of_comp := ran_eq_dom_of_catTraceComp?

lemma IsAmple.catTracePartialCategory_comp?_def (h : IsAmple S) :
    h.catTracePartialCategory.comp? = catTraceComp? := by rfl
@[simp] lemma IsAmple.catTracePartialCategory_comp? (h : IsAmple S) (x y : S) :
    h.catTracePartialCategory.comp? x y = catTraceComp? x y := by rfl
lemma IsAmple.catTracePartialCategory_dom_def (h : IsAmple S) :
    h.catTracePartialCategory.dom = dom := by rfl
@[simp] lemma IsAmple.catTracePartialCategory_dom (h : IsAmple S) (x : S) :
    h.catTracePartialCategory.dom x = dom x := by rfl
lemma IsAmple.catTracePartialCategory_ran_def (h : IsAmple S) :
    h.catTracePartialCategory.ran = ran := by rfl
@[simp] lemma IsAmple.catTracePartialCategory_ran (h : IsAmple S) (x : S) :
    h.catTracePartialCategory.ran x = ran x := by rfl
@[simp] lemma IsAmple.catTracePartialCategory_projections (h : IsAmple S) :
    h.catTracePartialCategory.projections = projections S := by
  ext e; rw [PartialCategory.mem_projections_iff, mem_projections_iff]; rfl

/-- `h.catTracePartialCategory` is an object-free category if and only if `S` satisfies the
cat-semigroup condition. -/
theorem IsAmple.isCategory_catTracePartialCategory_iff (h : IsAmple S) :
    h.catTracePartialCategory.IsCategory ↔ IsCatSemigroup S := by
  rw [PartialCategory.isCategory_iff, isCatSemigroup_iff]
  constructor
  · intro hcat x y hrd
    have hcomp := (hcat x y).mpr hrd
    rw [PartialSemigroup.comp_iff_isSome, h.catTracePartialCategory_comp?,
      catTraceComp?_isSome_iff] at hcomp
    exact hcomp.2
  · intro hcat x y
    rw [PartialSemigroup.comp_iff_isSome, h.catTracePartialCategory_comp?,
      catTraceComp?_isSome_iff, h.catTracePartialCategory_ran, h.catTracePartialCategory_dom]
    exact ⟨fun h1 ↦ h1.1, fun h1 ↦ ⟨h1, hcat x y h1⟩⟩

/-- Under the ample conditions, `x * y = D(x * y)x ∘ yR(x * y)` under the `(cat, trace)`-product
for all `x, y ∈ S`. -/
theorem IsAmple.catTraceComp?_dom_mul_mul_ran (h : IsAmple S) (x y : S) :
    catTraceComp? (dom (x * y) * x) (y * ran (x * y)) = some (x * y) := by
  have hmul : (dom (x * y) * x) * (y * ran (x * y)) = x * y := by
    rw [mul_assoc (dom (x * y)) x _, ← mul_assoc x y _, mul_ran, dom_mul]
  have htr : TraceRel (dom (x * y) * x) (y * ran (x * y)) := by
    rw [traceRel_iff, hmul]
    exact ⟨dom_mul_eq_dom_dom_mul_left x y, ran_mul_eq_ran_mul_ran_right x y⟩
  rw [catTraceComp?_of_pos ((isAmple_iff_traceRel_imp_catRel.mp h) _ _ htr) htr, hmul]

lemma IsAmple.dom_mul_leR (_h : IsAmple S) (x y : S) : leR (dom (x * y) * x) x :=
  leR_iff_exists.mpr ⟨dom (x * y), dom_mem_projections _, dom_mul_le_dom x y, rfl⟩

lemma IsAmple.mul_ran_leR (h : IsAmple S) (x y : S) : leR (y * ran (x * y)) y :=
  h.leR_iff_leL.mpr
    (leL_iff_exists.mpr ⟨ran (x * y), ran_mem_projections _, ran_mul_le_ran x y, rfl⟩)

lemma IsAmple.leR_dom_mul_of_catTraceComp? (h : IsAmple S) {x y x₁ y₁ : S}
    (hx₁ : leR x₁ x) (hy₁ : leR y₁ y) (hcomp : (catTraceComp? x₁ y₁).isSome) :
    leR x₁ (dom (x * y) * x) := by
  rcases catTraceComp?_isSome_iff.mp hcomp with ⟨hcat, htr⟩
  have hmul : x * y₁ = x₁ * y₁ := calc
    x * y₁ = x * (dom y₁ * y₁) := by rw [dom_mul]
    _ = (x * ran x₁) * y₁ := by rw [← hcat, mul_assoc]
    _ = x₁ * y₁ := by rw [← leL_eq_mul_ran (h.leR_iff_leL.mp hx₁)]
  have hle_d : ProjLE (dom x₁) (dom (x * y)) := by
    rw [← htr.1, ← hmul, leL_eq_mul_ran (h.leR_iff_leL.mp hy₁), ← mul_assoc]
    exact dom_mul_le_dom (x * y) (ran y₁)
  refine leR_iff.mpr ⟨by rwa [← dom_mul_eq_dom_dom_mul_left x y], ?_⟩
  rw [← mul_assoc, ← projLE_eq_mul hle_d, ← leR_eq_dom_mul hx₁]

lemma IsAmple.leR_mul_ran_of_catTraceComp? (h : IsAmple S) {x y x₁ y₁ : S}
    (hx₁ : leR x₁ x) (hy₁ : leR y₁ y) (hcomp : (catTraceComp? x₁ y₁).isSome) :
    leR y₁ (y * ran (x * y)) := by
  rcases catTraceComp?_isSome_iff.mp hcomp with ⟨hcat, htr⟩
  have hmul : x₁ * y = x₁ * y₁ := calc
    x₁ * y = (x₁ * ran x₁) * y := by rw [mul_ran]
    _ = x₁ * (dom y₁ * y) := by rw [hcat, mul_assoc]
    _ = x₁ * y₁ := by rw [← leR_eq_dom_mul hy₁]
  have hle_r : ProjLE (ran y₁) (ran (x * y)) := by
    rw [← htr.2, ← hmul, leR_eq_dom_mul hx₁, mul_assoc]
    exact ran_mul_le_ran (dom x₁) (x * y)
  refine h.leR_iff_leL.mpr (leL_iff.mpr ⟨by rwa [← ran_mul_eq_ran_mul_ran_right x y], ?_⟩)
  rw [mul_assoc, ← projLE_eq_mul_symm hle_r, ← leL_eq_mul_ran (h.leR_iff_leL.mp hy₁)]

/-- Under the ample conditions, `D(xy)x` and `yR(xy)` are respectively the largest `x₁ ≤ x`
and `y₁ ≤ y` (under the standard order) for which the `(cat, trace)`-product `x₁ ∘ y₁` exists. -/
theorem IsAmple.isGreatest_catTraceComp? (h : IsAmple S) (x y : S) :
    @IsGreatest S (standardOrder S h).toLE
      {x₁ : S | @LE.le S (standardOrder S h).toLE x₁ x ∧
        ∃ y₁ : S, @LE.le S (standardOrder S h).toLE y₁ y ∧ (catTraceComp? x₁ y₁).isSome}
      (dom (x * y) * x) ∧
    @IsGreatest S (standardOrder S h).toLE
      {y₁ : S | @LE.le S (standardOrder S h).toLE y₁ y ∧
        ∃ x₁ : S, @LE.le S (standardOrder S h).toLE x₁ x ∧ (catTraceComp? x₁ y₁).isSome}
      (y * ran (x * y)) := by
  have hcomp : (catTraceComp? (dom (x * y) * x) (y * ran (x * y))).isSome := by
    rw [h.catTraceComp?_dom_mul_mul_ran x y]; rfl
  refine ⟨⟨⟨(standardOrder_le_iff h).mpr (h.dom_mul_leR x y), y * ran (x * y),
    (standardOrder_le_iff h).mpr (h.mul_ran_leR x y), hcomp⟩, ?_⟩,
    ⟨⟨(standardOrder_le_iff h).mpr (h.mul_ran_leR x y), dom (x * y) * x,
      (standardOrder_le_iff h).mpr (h.dom_mul_leR x y), hcomp⟩, ?_⟩⟩
  · rintro x₁ ⟨hx₁, y₁, hy₁, hxy₁⟩
    exact (standardOrder_le_iff h).mpr (h.leR_dom_mul_of_catTraceComp?
      ((standardOrder_le_iff h).mp hx₁) ((standardOrder_le_iff h).mp hy₁) hxy₁)
  · rintro y₁ ⟨hy₁, x₁, hx₁, hxy₁⟩
    exact (standardOrder_le_iff h).mpr (h.leR_mul_ran_of_catTraceComp?
      ((standardOrder_le_iff h).mp hx₁) ((standardOrder_le_iff h).mp hy₁) hxy₁)

end CatTrace

end DRSemigroup

/-! ### Section 4.3: Ample Partial Categories -/

/-- An *ample partial category* `(C, ∘, D, R, ≤)` satisfying axioms `(APC1)`–`(APC8)`. -/
@[ext] structure AmplePartialCategory (C : Type u) extends PartialCategory C, PartialOrder C where
  /-- `(APC3)` monotonicity of `∘`. -/
  comp_mono : ∀ {s₁ s₂ t₁ t₂ u₁ u₂ : C},
    le s₁ s₂ → le t₁ t₂ → comp? s₁ t₁ = some u₁ → comp? s₂ t₂ = some u₂ → le u₁ u₂
  /-- `(APC4a)` monotonicity of `D`. -/
  dom_mono : ∀ {x y : C}, le x y → le (dom x) (dom y)
  /-- `(APC4b)` monotonicity of `R`. -/
  ran_mono : ∀ {x y : C}, le x y → le (ran x) (ran y)
  /-- `(APC5)`: for `x, y ∈ C`, there exist largest `x' ≤ x`, `y' ≤ y` with `x' ∘ y'` defined. -/
  exists_largest_comp : ∀ x y : C,
    ∃ x' y' : C, le x' x ∧ le y' y ∧ (comp? x' y').isSome ∧
      ∀ {x₁ y₁ : C}, le x₁ x → le y₁ y → (comp? x₁ y₁).isSome → le x₁ x' ∧ le y₁ y'
  /-- `(APC6)`: `x ≤ y → D(x) = D(y) → x = y`. -/
  eq_of_le_of_dom_eq : ∀ {x y : C}, le x y → dom x = dom y → x = y
  /-- `(APC7)`: `x ≤ y → R(x) = R(y) → x = y`. -/
  eq_of_le_of_ran_eq : ∀ {x y : C}, le x y → ran x = ran y → x = y
  /-- `(APC8)`: if `x ∘ y = z` and `w ≤ z`, then `w = x' ∘ y'` for some `x' ≤ x`, `y' ≤ y`. -/
  exists_comp_of_le_comp : ∀ {x y z w : C},
    comp? x y = some z → le w z → ∃ x' y' : C, le x' x ∧ le y' y ∧ comp? x' y' = some w

namespace AmplePartialCategory

section Basic

variable {C : Type u} (A : AmplePartialCategory C)

/-- The set of projections (identities) `D(C)` of an ample partial category. -/
def projections : Set C := A.toPartialCategory.projections

lemma projections_def : A.projections = A.toPartialCategory.projections := by rfl
@[grind =] lemma mem_projections_iff {e : C} :
    e ∈ A.projections ↔ ∃ x : C, A.dom x = e := A.toPartialCategory.mem_projections_iff
@[simp] lemma dom_mem_projections (x : C) :
    A.dom x ∈ A.projections := A.toPartialCategory.dom_mem_projections x
@[simp] lemma ran_mem_projections (x : C) :
    A.ran x ∈ A.projections := A.toPartialCategory.ran_mem_projections x
lemma dom_eq_self_of_mem_projections {e : C} (he : e ∈ A.projections) :
    A.dom e = e := A.toPartialCategory.dom_eq_self_of_mem_projections he
lemma ran_eq_self_of_mem_projections {e : C} (he : e ∈ A.projections) :
    A.ran e = e := A.toPartialCategory.ran_eq_self_of_mem_projections he

private lemma exists_largestPair_prop (x y : C) :
    ∃ p : C × C, A.le p.1 x ∧ A.le p.2 y ∧ (A.comp? p.1 p.2).isSome ∧
      ∀ {x₁ y₁ : C}, A.le x₁ x → A.le y₁ y → (A.comp? x₁ y₁).isSome →
        A.le x₁ p.1 ∧ A.le y₁ p.2 := by
  rcases A.exists_largest_comp x y with ⟨x', y', h⟩; exact ⟨(x', y'), h⟩

/-- The unique componentwise largest pair `(x', y')` with `x' ≤ x`, `y' ≤ y`, and `x' ∘ y'`
defined, guaranteed by `(APC5)`. -/
noncomputable def largestPair (x y : C) : C × C := by
  classical exact Classical.choose (A.exists_largestPair_prop x y)

lemma largestPair_left_le (x y : C) : A.le (A.largestPair x y).1 x := by
  classical exact (Classical.choose_spec (A.exists_largestPair_prop x y)).1

lemma largestPair_right_le (x y : C) : A.le (A.largestPair x y).2 y := by
  classical exact (Classical.choose_spec (A.exists_largestPair_prop x y)).2.1

lemma largestPair_comp (x y : C) :
    (A.comp? (A.largestPair x y).1 (A.largestPair x y).2).isSome := by
  classical exact (Classical.choose_spec (A.exists_largestPair_prop x y)).2.2.1

lemma largestPair_max {x y x₁ y₁ : C} (hx₁ : A.le x₁ x) (hy₁ : A.le y₁ y)
    (hcomp : (A.comp? x₁ y₁).isSome) :
    A.le x₁ (A.largestPair x y).1 ∧ A.le y₁ (A.largestPair x y).2 := by
  classical exact (Classical.choose_spec (A.exists_largestPair_prop x y)).2.2.2 hx₁ hy₁ hcomp

/-- Characterization of `A.largestPair x y`: if `(x', y')` lies below `(x, y)`, is composable,
and is greatest among all such composable pairs, then `A.largestPair x y = (x', y')`. -/
theorem largestPair_eq_of_max {x y x' y' : C} (hx' : A.le x' x) (hy' : A.le y' y)
    (hcomp : (A.comp? x' y').isSome)
    (hmax : ∀ {x₁ y₁ : C}, A.le x₁ x → A.le y₁ y → (A.comp? x₁ y₁).isSome →
      A.le x₁ x' ∧ A.le y₁ y') :
    A.largestPair x y = (x', y') := by
  have h1 := A.largestPair_max hx' hy' hcomp
  have h2 :=
    hmax (A.largestPair_left_le x y) (A.largestPair_right_le x y) (A.largestPair_comp x y)
  exact Prod.ext (A.le_antisymm _ _ h2.1 h1.1) (A.le_antisymm _ _ h2.2 h1.2)

/-- The projections `D(C)` of an ample partial category form an order ideal under `≤`. -/
theorem mem_projections_of_le {x e : C} (hxe : A.le x e) (he : e ∈ A.projections) :
    x ∈ A.projections := by
  let f := (A.largestPair (A.dom x) e).1
  let e' := (A.largestPair (A.dom x) e).2
  have hmax := A.largestPair_max (A.le_refl (A.dom x)) hxe
    (by simp [A.toPartialCategory.dom_comp? x])
  have hf_eq : f = A.dom x := A.le_antisymm _ _ (A.largestPair_left_le (A.dom x) e) hmax.1
  have hd_eq : A.dom x = A.dom e' := by
    rw [← A.toPartialCategory.ran_dom x, ← hf_eq]
    exact A.toPartialCategory.ran_eq_dom_of_comp (A.largestPair_comp (A.dom x) e)
  have hx_eq : x = e' := A.eq_of_le_of_dom_eq hmax.2 hd_eq
  have hdx_le_e : A.le (A.dom x) e := by
    rw [← A.dom_eq_self_of_mem_projections he]; exact A.dom_mono hxe
  have hdx_comp : (A.comp? (A.dom x) (A.dom x)).isSome := by
    simp [A.toPartialCategory.dom_comp?_dom x]
  have hdx_le_x : A.le (A.dom x) x := Eq.mp (congrArg (A.le (A.dom x)) hx_eq.symm)
    (A.largestPair_max (A.le_refl (A.dom x)) hdx_le_e hdx_comp).2
  exact (A.eq_of_le_of_dom_eq hdx_le_x (A.toPartialCategory.dom_dom x)) ▸ A.dom_mem_projections x

/-- If `x ≤ z`, `y ≤ z`, and `D(x) ≤ D(y)` in an ample partial category, then `x ≤ y`. -/
theorem le_of_le_of_dom_le {x y z : C} (hxz : A.le x z) (hyz : A.le y z)
    (hdom : A.le (A.dom x) (A.dom y)) : A.le x y := by
  let e := (A.largestPair (A.dom y) z).1
  let z' := (A.largestPair (A.dom y) z).2
  have he_le : A.le e (A.dom y) := A.largestPair_left_le (A.dom y) z
  have he_eq_dz' : e = A.dom z' := by
    rw [← A.ran_eq_self_of_mem_projections
      (A.mem_projections_of_le he_le (A.dom_mem_projections y))]
    exact A.toPartialCategory.ran_eq_dom_of_comp (A.largestPair_comp (A.dom y) z)
  have hmax_y := A.largestPair_max (A.le_refl (A.dom y)) hyz
    (by simp [A.toPartialCategory.dom_comp? y])
  have hy_eq : y = z' := A.eq_of_le_of_dom_eq hmax_y.2
    ((A.le_antisymm _ _ he_le hmax_y.1).symm.trans he_eq_dz')
  exact hy_eq ▸ (A.largestPair_max hdom hxz (by simp [A.toPartialCategory.dom_comp? x])).2

/-- If `x ≤ z`, `y ≤ z`, and `R(x) ≤ R(y)` in an ample partial category, then `x ≤ y`. -/
theorem le_of_le_of_ran_le {x y z : C} (hxz : A.le x z) (hyz : A.le y z)
    (hran : A.le (A.ran x) (A.ran y)) : A.le x y := by
  let z' := (A.largestPair z (A.ran y)).1
  let f := (A.largestPair z (A.ran y)).2
  have hf_le : A.le f (A.ran y) := A.largestPair_right_le z (A.ran y)
  have hrz'_eq_f : A.ran z' = f := by
    rw [← A.dom_eq_self_of_mem_projections
      (A.mem_projections_of_le hf_le (A.ran_mem_projections y))]
    exact A.toPartialCategory.ran_eq_dom_of_comp (A.largestPair_comp z (A.ran y))
  have hmax_y := A.largestPair_max hyz (A.le_refl (A.ran y))
    (by simp [A.toPartialCategory.comp?_ran y])
  have hy_eq : y = z' := A.eq_of_le_of_ran_eq hmax_y.1
    ((A.le_antisymm _ _ hf_le hmax_y.2).symm.trans hrz'_eq_f.symm)
  exact hy_eq ▸ (A.largestPair_max hxz hran (by simp [A.toPartialCategory.comp?_ran x])).1

/-- On projections `e, f ∈ D(C)`, the two components of `A.largestPair e f` coincide. -/
theorem largestPair_left_eq_right_of_mem_projections {e f : C}
    (he : e ∈ A.projections) (hf : f ∈ A.projections) :
    (A.largestPair e f).1 = (A.largestPair e f).2 := by
  rw [← A.ran_eq_self_of_mem_projections (A.mem_projections_of_le (A.largestPair_left_le e f) he),
    ← A.dom_eq_self_of_mem_projections (A.mem_projections_of_le (A.largestPair_right_le e f) hf)]
  exact A.toPartialCategory.ran_eq_dom_of_comp (A.largestPair_comp e f)

/-- Under `≤`, the projections `D(C)` of an ample partial category form a meet-semilattice. -/
@[instance_reducible]
noncomputable def projSemilatticeInf : SemilatticeInf A.projections where
  le e f := A.le e.1 f.1
  le_refl e := A.le_refl e.1
  le_trans _ _ _ h1 h2 := A.le_trans _ _ _ h1 h2
  le_antisymm _ _ h1 h2 := Subtype.ext (A.le_antisymm _ _ h1 h2)
  inf e f :=
    ⟨(A.largestPair e.1 f.1).1, A.mem_projections_of_le (A.largestPair_left_le e.1 f.1) e.2⟩
  inf_le_left e f := A.largestPair_left_le e.1 f.1
  inf_le_right e f := by
    have h := A.largestPair_right_le e.1 f.1
    rwa [← A.largestPair_left_eq_right_of_mem_projections e.2 f.2] at h
  le_inf a b c hab hac := by
    have ha_comp : (A.comp? a.1 a.1).isSome := by
      simp [A.toPartialCategory.comp?_self_of_mem_projections a.2]
    exact (A.largestPair_max hab hac ha_comp).1

@[grind =] lemma projSemilatticeInf_le_iff {e f : A.projections} :
    @LE.le A.projections A.projSemilatticeInf.toLE e f ↔ A.le e.1 f.1 := by rfl

lemma projSemilatticeInf_inf_coe (e f : A.projections) :
    (@Min.min A.projections A.projSemilatticeInf.toMin e f).1 = (A.largestPair e.1 f.1).1 := by
  rfl

/-- If `x ≤ z`, `y ≤ z`, and either `D(x) = D(y)` or `R(x) = R(y)` in an ample partial
category, then `x = y`. -/
theorem eq_of_le_of_le_of_dom_or_ran {x y z : C} (hxz : A.le x z) (hyz : A.le y z)
    (hdr : A.dom x = A.dom y ∨ A.ran x = A.ran y) : x = y := by
  rcases hdr with hd | hr
  · exact A.le_antisymm _ _ (A.le_of_le_of_dom_le hxz hyz (hd ▸ A.le_refl (A.dom x)))
      (A.le_of_le_of_dom_le hyz hxz (hd ▸ A.le_refl (A.dom x)))
  · exact A.le_antisymm _ _ (A.le_of_le_of_ran_le hxz hyz (hr ▸ A.le_refl (A.ran x)))
      (A.le_of_le_of_ran_le hyz hxz (hr ▸ A.le_refl (A.ran x)))

/-- Uniqueness in `(APC8)`: if `x', x'' ≤ x`, `y', y'' ≤ y`, and `x' ∘ y' = x'' ∘ y'' = w`,
then `x' = x''` and `y' = y''`. -/
theorem unique_comp_of_le_comp {x y x' y' x'' y'' w : C}
    (hx' : A.le x' x) (hy' : A.le y' y) (hcomp' : A.comp? x' y' = some w)
    (hx'' : A.le x'' x) (hy'' : A.le y'' y) (hcomp'' : A.comp? x'' y'' = some w) :
    x' = x'' ∧ y' = y'' := by
  have hd := (A.toPartialCategory.dom_eq_of_comp?_eq_some hcomp').symm.trans
    (A.toPartialCategory.dom_eq_of_comp?_eq_some hcomp'')
  have hr := (A.toPartialCategory.ran_eq_of_comp?_eq_some hcomp').symm.trans
    (A.toPartialCategory.ran_eq_of_comp?_eq_some hcomp'')
  exact ⟨A.eq_of_le_of_le_of_dom_or_ran hx' hx'' (Or.inl hd),
    A.eq_of_le_of_le_of_dom_or_ran hy' hy'' (Or.inr hr)⟩

/-- Combined existence and uniqueness for `(APC8)`. -/
theorem existsUnique_comp_of_le_comp {x y z w : C} (hxy : A.comp? x y = some z)
    (hw : A.le w z) :
    ∃! p : C × C, A.le p.1 x ∧ A.le p.2 y ∧ A.comp? p.1 p.2 = some w := by
  rcases A.exists_comp_of_le_comp hxy hw with ⟨x', y', hx', hy', hcomp⟩
  refine ⟨(x', y'), ⟨hx', hy', hcomp⟩, ?_⟩
  rintro ⟨x'', y''⟩ ⟨hx'', hy'', hcomp''⟩
  rcases A.unique_comp_of_le_comp hx'' hy'' hcomp'' hx' hy' hcomp with ⟨rfl, rfl⟩; rfl

/-- For all `y, e ∈ C`, there is at most one `x ≤ y` satisfying `D(x) = e`. -/
theorem atMostOne_restrict {y e x₁ x₂ : C} (hx₁ : A.le x₁ y) (hd₁ : A.dom x₁ = e)
    (hx₂ : A.le x₂ y) (hd₂ : A.dom x₂ = e) : x₁ = x₂ :=
  A.eq_of_le_of_le_of_dom_or_ran hx₁ hx₂ (Or.inl (hd₁.trans hd₂.symm))

/-- Restriction `e | y` of `y` by `e`: the unique `x ≤ y` with `D(x) = e`, if one exists. -/
noncomputable def restrict? (e y : C) : Option C := by
  classical exact if h : ∃ x : C, A.le x y ∧ A.dom x = e then some (Classical.choose h) else none

@[simp, grind =] lemma restrict?_eq_some_iff {e y x : C} :
    A.restrict? e y = some x ↔ A.le x y ∧ A.dom x = e := by
  classical
  change (if h : ∃ x' : C, A.le x' y ∧ A.dom x' = e then
    some (Classical.choose h) else none) = some x ↔ _
  split_ifs with hex
  · have hc := Classical.choose_spec hex
    exact ⟨fun h ↦ Option.some.inj h ▸ hc,
      fun hx ↦ congrArg some (A.atMostOne_restrict hc.1 hc.2 hx.1 hx.2)⟩
  · exact ⟨(fun h ↦ by cases h), fun h ↦ absurd ⟨x, h⟩ hex⟩

@[simp, grind =] lemma restrict?_isSome_iff {e y : C} :
    (A.restrict? e y).isSome ↔ ∃ x : C, A.le x y ∧ A.dom x = e := by
  rw [Option.isSome_iff_exists]; simp only [restrict?_eq_some_iff]

/-- For all `y, e ∈ C`, there is at most one `x ≤ y` satisfying `R(x) = e`. -/
theorem atMostOne_corestrict {y e x₁ x₂ : C} (hx₁ : A.le x₁ y) (hr₁ : A.ran x₁ = e)
    (hx₂ : A.le x₂ y) (hr₂ : A.ran x₂ = e) : x₁ = x₂ :=
  A.eq_of_le_of_le_of_dom_or_ran hx₁ hx₂ (Or.inr (hr₁.trans hr₂.symm))

/-- Corestriction `y | e` of `y` by `e`: the unique `x ≤ y` with `R(x) = e`, if one exists. -/
noncomputable def corestrict? (y e : C) : Option C := by
  classical exact if h : ∃ x : C, A.le x y ∧ A.ran x = e then some (Classical.choose h) else none

@[simp, grind =] lemma corestrict?_eq_some_iff {y e x : C} :
    A.corestrict? y e = some x ↔ A.le x y ∧ A.ran x = e := by
  classical
  change (if h : ∃ x' : C, A.le x' y ∧ A.ran x' = e then
    some (Classical.choose h) else none) = some x ↔ _
  split_ifs with hex
  · have hc := Classical.choose_spec hex
    exact ⟨fun h ↦ Option.some.inj h ▸ hc,
      fun hx ↦ congrArg some (A.atMostOne_corestrict hc.1 hc.2 hx.1 hx.2)⟩
  · exact ⟨(fun h ↦ by cases h), fun h ↦ absurd ⟨x, h⟩ hex⟩

@[simp, grind =] lemma corestrict?_isSome_iff {y e : C} :
    (A.corestrict? y e).isSome ↔ ∃ x : C, A.le x y ∧ A.ran x = e := by
  rw [Option.isSome_iff_exists]; simp only [corestrict?_eq_some_iff]

/-- The matching term for `x, y ∈ C`: `R(x') = D(y')` where `(x', y') = A.largestPair x y`. -/
noncomputable def matchingTerm (x y : C) : C := A.ran (A.largestPair x y).1

lemma matchingTerm_def (x y : C) : A.matchingTerm x y = A.ran (A.largestPair x y).1 := by rfl

/-- The matching term `A.matchingTerm x y` equals the domain of `(A.largestPair x y).2`. -/
theorem matchingTerm_eq_dom (x y : C) : A.matchingTerm x y = A.dom (A.largestPair x y).2 :=
  A.toPartialCategory.ran_eq_dom_of_comp (A.largestPair_comp x y)

/-- Every matching term `A.matchingTerm x y` lies in the projections `D(C)`. -/
@[simp] theorem matchingTerm_mem_projections (x y : C) :
    A.matchingTerm x y ∈ A.projections := A.ran_mem_projections (A.largestPair x y).1

/-- Corestricting `x` by `A.matchingTerm x y` yields `(A.largestPair x y).1`. -/
theorem matchingTerm_corestrict? (x y : C) :
    A.corestrict? x (A.matchingTerm x y) = some (A.largestPair x y).1 :=
  A.corestrict?_eq_some_iff.mpr ⟨A.largestPair_left_le x y, rfl⟩

/-- Restricting `y` by `A.matchingTerm x y` yields `(A.largestPair x y).2`. -/
theorem matchingTerm_restrict? (x y : C) :
    A.restrict? (A.matchingTerm x y) y = some (A.largestPair x y).2 :=
  A.restrict?_eq_some_iff.mpr ⟨A.largestPair_right_le x y, (A.matchingTerm_eq_dom x y).symm⟩

/-- The corestriction of `x` and restriction of `y` at `A.matchingTerm x y` are composable. -/
theorem matchingTerm_comp (x y : C) :
    ((A.corestrict? x (A.matchingTerm x y)).bind
      (fun x₁ ↦ (A.restrict? (A.matchingTerm x y) y).bind (A.comp? x₁ ·))).isSome := by
  rw [A.matchingTerm_corestrict? x y, Option.bind_some, A.matchingTerm_restrict? x y,
    Option.bind_some]
  exact A.largestPair_comp x y

/-- For all `x, y ∈ C`, `A.matchingTerm x y` is the largest `e ∈ D(C)` such that `x | e`,
`e | y`, and `(x | e) ∘ (e | y)` all exist. -/
theorem isGreatest_matchingTerm (x y : C) :
    @IsGreatest A.projections A.projSemilatticeInf.toLE
      {e : A.projections | ∃ x₁ y₁ : C,
        A.corestrict? x e.1 = some x₁ ∧ A.restrict? e.1 y = some y₁ ∧ (A.comp? x₁ y₁).isSome}
      ⟨A.matchingTerm x y, A.matchingTerm_mem_projections x y⟩ := by
  refine ⟨⟨(A.largestPair x y).1, (A.largestPair x y).2,
    A.matchingTerm_corestrict? x y, A.matchingTerm_restrict? x y, A.largestPair_comp x y⟩, ?_⟩
  rintro ⟨e, he⟩ ⟨x₁, y₁, hx₁, hy₁, hcomp⟩
  rcases A.corestrict?_eq_some_iff.mp hx₁ with ⟨hx₁_le, hr₁⟩
  rcases A.restrict?_eq_some_iff.mp hy₁ with ⟨hy₁_le, _⟩
  rw [projSemilatticeInf_le_iff, ← hr₁]
  exact A.ran_mono (A.largestPair_max hx₁_le hy₁_le hcomp).1

/-- In a category, `A.matchingTerm x y` is simply the largest `e ∈ D(C)` such that `x | e`
and `e | y` exist. -/
theorem isGreatest_matchingTerm_of_isCategory (hcat : A.toPartialCategory.IsCategory) (x y : C) :
    @IsGreatest A.projections A.projSemilatticeInf.toLE
      {e : A.projections | (A.corestrict? x e.1).isSome ∧ (A.restrict? e.1 y).isSome}
      ⟨A.matchingTerm x y, A.matchingTerm_mem_projections x y⟩ := by
  refine ⟨⟨by rw [A.matchingTerm_corestrict? x y]; rfl,
    by rw [A.matchingTerm_restrict? x y]; rfl⟩, ?_⟩
  rintro ⟨e, he⟩ ⟨hx, hy⟩
  rcases Option.isSome_iff_exists.mp hx with ⟨x₁, hx₁⟩
  rcases Option.isSome_iff_exists.mp hy with ⟨y₁, hy₁⟩
  rcases A.corestrict?_eq_some_iff.mp hx₁ with ⟨_, hr₁⟩
  rcases A.restrict?_eq_some_iff.mp hy₁ with ⟨_, hd₁⟩
  have hcomp : (A.comp? x₁ y₁).isSome :=
    (PartialSemigroup.comp_iff_isSome A.toPartialCategory.toPartialSemigroup).mp
      (((PartialCategory.isCategory_iff A.toPartialCategory).mp hcat x₁ y₁).mpr
        (hr₁.trans hd₁.symm))
  exact (A.isGreatest_matchingTerm x y).2 ⟨x₁, y₁, hx₁, hy₁, hcomp⟩

end Basic

/-! ### Theorem 4.8: Derived Ample Partial Category `C(S)` -/

/-- The *derived ample partial category* `C(S) = (S, ∘, D, R, ≤)` of a DR-semigroup `S`
satisfying the ample conditions, equipped with the `(cat, trace)`-product and standard order. -/
noncomputable def derivedAmplePartialCategory (S : Type u) [DRSemigroup S]
    (h : DRSemigroup.IsAmple S) : AmplePartialCategory S where
  toPartialCategory := h.catTracePartialCategory
  toPartialOrder := DRSemigroup.standardOrder S h
  comp_mono {s₁ s₂ t₁ t₂ u₁ u₂} hs ht h1 h2 := by
    rcases DRSemigroup.catTraceComp?_eq_some_iff.mp h1 with ⟨_, _, rfl⟩
    rcases DRSemigroup.catTraceComp?_eq_some_iff.mp h2 with ⟨_, _, rfl⟩
    exact (DRSemigroup.standardOrder_le_iff h).mpr (h.mul_le_mul
      ((DRSemigroup.standardOrder_le_iff h).mp hs) ((DRSemigroup.standardOrder_le_iff h).mp ht))
  dom_mono {x y} hxy := (DRSemigroup.standardOrder_le_iff h).mpr
    ((DRSemigroup.leR_projections_iff (DRSemigroup.dom_mem_projections x)
      (DRSemigroup.dom_mem_projections y)).mpr
      (DRSemigroup.leR_projLE ((DRSemigroup.standardOrder_le_iff h).mp hxy)))
  ran_mono {x y} hxy := (DRSemigroup.standardOrder_le_iff h).mpr
    (h.leR_iff_leL.mpr ((DRSemigroup.leL_projections_iff (DRSemigroup.ran_mem_projections x)
      (DRSemigroup.ran_mem_projections y)).mpr (DRSemigroup.leL_projLE
      (h.leR_iff_leL.mp ((DRSemigroup.standardOrder_le_iff h).mp hxy)))))
  exists_largest_comp x y := by
    have hcomp : (DRSemigroup.catTraceComp? (DRSemigroup.dom (x * y) * x)
        (y * DRSemigroup.ran (x * y))).isSome := by
      rw [h.catTraceComp?_dom_mul_mul_ran x y]; rfl
    refine ⟨DRSemigroup.dom (x * y) * x, y * DRSemigroup.ran (x * y),
      (DRSemigroup.standardOrder_le_iff h).mpr (h.dom_mul_leR x y),
      (DRSemigroup.standardOrder_le_iff h).mpr (h.mul_ran_leR x y), hcomp, ?_⟩
    intro x₁ y₁ hx₁ hy₁ hxy₁
    have hx₁' := (DRSemigroup.standardOrder_le_iff h).mp hx₁
    have hy₁' := (DRSemigroup.standardOrder_le_iff h).mp hy₁
    exact ⟨(DRSemigroup.standardOrder_le_iff h).mpr
        (h.leR_dom_mul_of_catTraceComp? hx₁' hy₁' hxy₁),
      (DRSemigroup.standardOrder_le_iff h).mpr
        (h.leR_mul_ran_of_catTraceComp? hx₁' hy₁' hxy₁)⟩
  eq_of_le_of_dom_eq {x y} hxy hd := by
    have hxyR := (DRSemigroup.standardOrder_le_iff h).mp hxy
    change DRSemigroup.dom x = DRSemigroup.dom y at hd
    rw [DRSemigroup.leR_eq_dom_mul hxyR, hd, DRSemigroup.dom_mul]
  eq_of_le_of_ran_eq {x y} hxy hr := by
    have hxyL := h.leR_iff_leL.mp ((DRSemigroup.standardOrder_le_iff h).mp hxy)
    change DRSemigroup.ran x = DRSemigroup.ran y at hr
    rw [DRSemigroup.leL_eq_mul_ran hxyL, hr, DRSemigroup.mul_ran]
  exists_comp_of_le_comp {x y z w} hxy hw := by
    rcases DRSemigroup.catTraceComp?_eq_some_iff.mp hxy with ⟨_, _, rfl⟩
    have hwR := (DRSemigroup.standardOrder_le_iff h).mp hw
    have hwL := h.leR_iff_leL.mp hwR
    let x' := DRSemigroup.dom w * x
    let y' := y * DRSemigroup.ran w
    have hx' : DRSemigroup.leR x' x := DRSemigroup.leR_iff_exists.mpr
      ⟨DRSemigroup.dom w, DRSemigroup.dom_mem_projections w,
        DRSemigroup.projLE_trans (DRSemigroup.leR_projLE hwR)
          (DRSemigroup.dom_mul_le_dom x y), rfl⟩
    have hy' : DRSemigroup.leR y' y := h.leR_iff_leL.mpr (DRSemigroup.leL_iff_exists.mpr
      ⟨DRSemigroup.ran w, DRSemigroup.ran_mem_projections w,
        DRSemigroup.projLE_trans (DRSemigroup.leL_projLE hwL)
          (DRSemigroup.ran_mul_le_ran x y), rfl⟩)
    have hmul : x' * y' = w := calc
      (DRSemigroup.dom w * x) * (y * DRSemigroup.ran w)
          = (DRSemigroup.dom w * (x * y)) * DRSemigroup.ran w := by simp only [mul_assoc]
      _ = w * DRSemigroup.ran w := by rw [← DRSemigroup.leR_eq_dom_mul hwR]
      _ = w := DRSemigroup.mul_ran w
    have hdx' : DRSemigroup.dom x' = DRSemigroup.dom w := DRSemigroup.projLE_antisymm
      (by have hle := DRSemigroup.dom_mul_le_dom (DRSemigroup.dom w) x
          rwa [DRSemigroup.dom_dom] at hle)
      (by rw [← hmul]; exact DRSemigroup.dom_mul_le_dom x' y')
    have hry' : DRSemigroup.ran y' = DRSemigroup.ran w := DRSemigroup.projLE_antisymm
      (by have hle := DRSemigroup.ran_mul_le_ran y (DRSemigroup.ran w)
          rwa [DRSemigroup.ran_ran] at hle)
      (by rw [← hmul]; exact DRSemigroup.ran_mul_le_ran x' y')
    have htr : DRSemigroup.TraceRel x' y' := by
      rw [DRSemigroup.traceRel_iff, hmul]; exact ⟨hdx'.symm, hry'.symm⟩
    have hcat := (DRSemigroup.isAmple_iff_traceRel_imp_catRel.mp h) x' y' htr
    refine ⟨x', y', (DRSemigroup.standardOrder_le_iff h).mpr hx',
      (DRSemigroup.standardOrder_le_iff h).mpr hy', ?_⟩
    rw [h.catTracePartialCategory_comp?, DRSemigroup.catTraceComp?_of_pos hcat htr, hmul]

section DerivedAPI

variable {S : Type u} [DRSemigroup S] (h : DRSemigroup.IsAmple S)

lemma derivedAmplePartialCategory_toPartialCategory_def :
    (derivedAmplePartialCategory S h).toPartialCategory = h.catTracePartialCategory := by rfl
lemma derivedAmplePartialCategory_toPartialOrder_def :
    (derivedAmplePartialCategory S h).toPartialOrder = DRSemigroup.standardOrder S h := by rfl
lemma derivedAmplePartialCategory_comp?_def :
    (derivedAmplePartialCategory S h).comp? = DRSemigroup.catTraceComp? := by rfl
@[simp] lemma derivedAmplePartialCategory_comp? (x y : S) :
    (derivedAmplePartialCategory S h).comp? x y = DRSemigroup.catTraceComp? x y := by rfl
lemma derivedAmplePartialCategory_dom_def :
    (derivedAmplePartialCategory S h).dom = DRSemigroup.dom := by rfl
@[simp] lemma derivedAmplePartialCategory_dom (x : S) :
    (derivedAmplePartialCategory S h).dom x = DRSemigroup.dom x := by rfl
lemma derivedAmplePartialCategory_ran_def :
    (derivedAmplePartialCategory S h).ran = DRSemigroup.ran := by rfl
@[simp] lemma derivedAmplePartialCategory_ran (x : S) :
    (derivedAmplePartialCategory S h).ran x = DRSemigroup.ran x := by rfl
lemma derivedAmplePartialCategory_le_def :
    (derivedAmplePartialCategory S h).le = DRSemigroup.leR := by
  funext x y; exact propext (DRSemigroup.standardOrder_le_iff h)
@[simp] lemma derivedAmplePartialCategory_le (x y : S) :
    (derivedAmplePartialCategory S h).le x y ↔ DRSemigroup.leR x y :=
  DRSemigroup.standardOrder_le_iff h
@[simp] lemma derivedAmplePartialCategory_projections :
    (derivedAmplePartialCategory S h).projections = DRSemigroup.projections S := by
  ext e; rw [mem_projections_iff, DRSemigroup.mem_projections_iff]; rfl

/-- In the derived ample partial category `C(S)`, the largest composable pair for `x, y : S` is
`(D(xy)x, yR(xy))`. -/
@[simp] theorem derivedAmplePartialCategory_largestPair (x y : S) :
    (derivedAmplePartialCategory S h).largestPair x y =
      (DRSemigroup.dom (x * y) * x, y * DRSemigroup.ran (x * y)) := by
  refine largestPair_eq_of_max _ ((DRSemigroup.standardOrder_le_iff h).mpr (h.dom_mul_leR x y))
    ((DRSemigroup.standardOrder_le_iff h).mpr (h.mul_ran_leR x y)) ?_ ?_
  · rw [derivedAmplePartialCategory_comp?, h.catTraceComp?_dom_mul_mul_ran x y]; rfl
  · intro x₁ y₁ hx₁ hy₁ hcomp
    rw [derivedAmplePartialCategory_comp?] at hcomp
    have hx₁' := (DRSemigroup.standardOrder_le_iff h).mp hx₁
    have hy₁' := (DRSemigroup.standardOrder_le_iff h).mp hy₁
    exact ⟨(DRSemigroup.standardOrder_le_iff h).mpr
      (h.leR_dom_mul_of_catTraceComp? hx₁' hy₁' hcomp),
      (DRSemigroup.standardOrder_le_iff h).mpr
      (h.leR_mul_ran_of_catTraceComp? hx₁' hy₁' hcomp)⟩

/-- In the derived ample partial category `C(S)`, the matching term for `x, y : S` is
`R(D(xy)x)`. -/
@[simp] theorem derivedAmplePartialCategory_matchingTerm (x y : S) :
    (derivedAmplePartialCategory S h).matchingTerm x y =
      DRSemigroup.ran (DRSemigroup.dom (x * y) * x) := by
  rw [matchingTerm_def, derivedAmplePartialCategory_largestPair, derivedAmplePartialCategory_ran]

end DerivedAPI

end AmplePartialCategory

end Papers.arxiv_2504_20397
