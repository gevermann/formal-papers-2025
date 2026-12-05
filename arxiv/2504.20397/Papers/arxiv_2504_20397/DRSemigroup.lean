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

public import PaperLib.Algebra.Group.InverseSemigroup
public import Mathlib.Algebra.Group.Subsemigroup.Defs
public import Mathlib.Order.Defs.PartialOrder
public import Papers.arxiv_2504_20397.PartialCategory

/-!
# DR-Semigroups, Projections, and Natural Partial Orders

DR-semigroups (reduced `E`-Fountain / reduced `E`-semiabundant semigroups), projections `D(S)`,
the natural partial order on projections, minimum-projection characterizations, DRC-semigroups,
the cat-semigroup condition and cat-product, commuting projections, Ehresmann semigroups, the
canonical DR-semigroup structure on an inverse semigroup, the right and left natural partial
orders `≤_r` and `≤_l`, and DR-semigroup homomorphisms from Section 1.2 of Tim Stokes,
*On DR-semigroups satisfying the ample conditions* (`arXiv:2504.20397`).

## Main declarations

- `DRSemigroup`, `DRSemigroup.projections`, `DRSemigroup.ProjLE`,
  `DRSemigroup.projPartialOrder`.
- `DRSemigroup.dom_le_iff`, `DRSemigroup.ran_le_iff`, `DRSemigroup.isLeast_dom`,
  `DRSemigroup.isLeast_ran`, `DRSemigroup.dom_mul_le_dom_mul_dom`,
  `DRSemigroup.dom_mul_dom_le_dom`, `DRSemigroup.dom_mul_le_dom`,
  `DRSemigroup.ran_mul_le_ran_ran_mul`, `DRSemigroup.ran_ran_mul_le_ran`,
  `DRSemigroup.ran_mul_le_ran`.
- `DRSemigroup.dom_mul_eq_dom_dom_mul_left`, `DRSemigroup.ran_mul_eq_ran_mul_ran_right`.
- `DRSemigroup.IsDRCSemigroup`, `DRSemigroup.IsCatSemigroup`, `DRSemigroup.catComp?`,
  `DRSemigroup.catPartialCategory`, `DRSemigroup.isCategory_catPartialCategory`,
  `DRSemigroup.isCatSemigroup_of_isCategory_cat`, `DRSemigroup.ProjectionsCommute`,
  `DRSemigroup.mul_mem_projections_of_projectionsCommute`, `DRSemigroup.IsEhresmannSemigroup`,
  `DRSemigroup.ofInverseSemigroup`, `DRSemigroup.isEhresmannSemigroup_ofInverseSemigroup`.
- `DRSemigroup.leR`, `DRSemigroup.leL`, `DRSemigroup.leR_iff_exists`,
  `DRSemigroup.leL_iff_exists`, `DRSemigroup.leRPartialOrder`, `DRSemigroup.leLPartialOrder`,
  `DRSemigroup.leR_mul_right_of_projectionsCommute`,
  `DRSemigroup.leL_mul_left_of_projectionsCommute`,
  `DRSemigroup.mul_proj_leL_of_projectionsCommute`,
  `DRSemigroup.proj_mul_leR_of_projectionsCommute`.
- `DRHom`, `DRHom.id`, `DRHom.comp`.

## Source correspondence

- `DRampleRev.tex` Section 1.2:
  - `(DR1)`–`(DR5)` and `D(S)`: `DRSemigroup`, `DRSemigroup.projections`.
  - Congruence conditions and cat-semigroup condition: `DRSemigroup.IsDRCSemigroup`,
    `DRSemigroup.IsCatSemigroup`, `DRSemigroup.catComp?`, `DRSemigroup.catPartialCategory`,
    `DRSemigroup.isCategory_catPartialCategory`, `DRSemigroup.isCatSemigroup_of_isCategory_cat`.
  - Lemma `\ref{DRbits}`: `DRSemigroup.dom_le_iff`, `DRSemigroup.ran_le_iff`,
    `DRSemigroup.isLeast_dom`, `DRSemigroup.isLeast_ran`,
    `DRSemigroup.dom_mul_le_dom_mul_dom`, `DRSemigroup.dom_mul_dom_le_dom`,
    `DRSemigroup.ran_mul_le_ran_ran_mul`, `DRSemigroup.ran_ran_mul_le_ran`.
  - Lemma `\ref{lemuse}`: `DRSemigroup.dom_mul_eq_dom_dom_mul_left`,
    `DRSemigroup.ran_mul_eq_ran_mul_ran_right`.
  - Commuting projections, Ehresmann semigroups, and inverse semigroups:
    `DRSemigroup.ProjectionsCommute`, `DRSemigroup.mul_mem_projections_of_projectionsCommute`,
    `DRSemigroup.IsEhresmannSemigroup`, `DRSemigroup.ofInverseSemigroup`,
    `DRSemigroup.isEhresmannSemigroup_ofInverseSemigroup`.
  - Partial orders `\le_r` and `\le_l`: `DRSemigroup.leR`, `DRSemigroup.leL`,
    `DRSemigroup.leR_iff_exists`, `DRSemigroup.leL_iff_exists`,
    `DRSemigroup.leRPartialOrder`, `DRSemigroup.leLPartialOrder`.
- `DRampleRev.tex` Section 4.4:
  - Morphisms of DR-semigroups: `DRHom`, `DRHom.id`, `DRHom.comp`.
-/

public section

namespace Papers.arxiv_2504_20397

universe u v w

/-- A *DR-semigroup* `(S, ·, D, R)` is a semigroup equipped with two unary operations `D, R`
satisfying `(DR1)`–`(DR5)` (Stokes 2015; reduced `E`-Fountain semigroup). -/
class DRSemigroup (S : Type u) extends Semigroup S where
  /-- Domain operation `D : S → S`. -/
  dom : S → S
  /-- Range operation `R : S → S`. -/
  ran : S → S
  /-- `(DR1)`: `D(x) * x = x`. -/
  dom_mul : ∀ x : S, dom x * x = x
  /-- `(DR2)`: `x * R(x) = x`. -/
  mul_ran : ∀ x : S, x * ran x = x
  /-- `(DR3a)`: `R(D(x)) = D(x)`. -/
  ran_dom : ∀ x : S, ran (dom x) = dom x
  /-- `(DR3b)`: `D(R(x)) = R(x)`. -/
  dom_ran : ∀ x : S, dom (ran x) = ran x
  /-- `(DR4a)`: `D(x) * D(x * y) = D(x * y)`. -/
  dom_mul_dom_mul : ∀ x y : S, dom x * dom (x * y) = dom (x * y)
  /-- `(DR4b)`: `D(x * y) * D(x) = D(x * y)`. -/
  dom_mul_mul_dom : ∀ x y : S, dom (x * y) * dom x = dom (x * y)
  /-- `(DR5a)`: `R(y) * R(x * y) = R(x * y)`. -/
  ran_mul_ran_mul : ∀ x y : S, ran y * ran (x * y) = ran (x * y)
  /-- `(DR5b)`: `R(x * y) * R(y) = R(x * y)`. -/
  ran_mul_mul_ran : ∀ x y : S, ran (x * y) * ran y = ran (x * y)

namespace DRSemigroup

attribute [simp] dom_mul mul_ran ran_dom dom_ran dom_mul_dom_mul dom_mul_mul_dom
  ran_mul_ran_mul ran_mul_mul_ran

/-- The set of projections `D(S) = {D(s) | s ∈ S}` of a DR-semigroup. -/
def projections (S : Type u) [DRSemigroup S] : Set S := Set.range dom

/-- Congruence conditions defining a *DRC-semigroup*: `D(xy) = D(xD(y))` and `R(xy) = R(R(x)y)`. -/
def IsDRCSemigroup (S : Type u) [DRSemigroup S] : Prop :=
  (∀ x y : S, dom (x * y) = dom (x * dom y)) ∧ (∀ x y : S, ran (x * y) = ran (ran x * y))

/-- Cat-semigroup condition: `R(x) = D(y) → D(xy) = D(x) ∧ R(xy) = R(y)`. -/
def IsCatSemigroup (S : Type u) [DRSemigroup S] : Prop :=
  ∀ x y : S, ran x = dom y → dom (x * y) = dom x ∧ ran (x * y) = ran y

/-- Projections commute (`D(S)` commutes): `e * f = f * e` for all `e, f ∈ D(S)`. -/
def ProjectionsCommute (S : Type u) [DRSemigroup S] : Prop :=
  ∀ e ∈ projections S, ∀ f ∈ projections S, e * f = f * e

/-- An *Ehresmann semigroup* is a DRC-semigroup whose projections commute. -/
def IsEhresmannSemigroup (S : Type u) [DRSemigroup S] : Prop :=
  IsDRCSemigroup S ∧ ProjectionsCommute S

section Basic

variable {S : Type u} [DRSemigroup S]

lemma projections_def : projections S = Set.range (dom (S := S)) := by rfl

@[grind =]
lemma mem_projections_iff {e : S} : e ∈ projections S ↔ ∃ x : S, dom x = e := by rfl

@[simp]
lemma dom_mem_projections (x : S) : dom x ∈ projections S := ⟨x, rfl⟩

@[simp]
lemma ran_mem_projections (x : S) : ran x ∈ projections S := ⟨ran x, dom_ran x⟩

lemma range_ran_eq_projections : Set.range (ran (S := S)) = projections S := by
  ext e
  constructor
  · rintro ⟨x, rfl⟩; exact ran_mem_projections x
  · rintro ⟨x, rfl⟩; exact ⟨dom x, ran_dom x⟩

/-- Every projection is idempotent: `D(x) * D(x) = D(x)`. -/
@[simp]
theorem dom_mul_dom (x : S) : dom x * dom x = dom x := by
  calc
    dom x * dom x = dom x * ran (dom x) := by rw [ran_dom]
    _ = dom x := mul_ran (dom x)

/-- Every range projection is idempotent: `R(x) * R(x) = R(x)`. -/
@[simp]
theorem ran_mul_ran (x : S) : ran x * ran x = ran x := by
  calc
    ran x * ran x = dom (ran x) * ran x := by rw [dom_ran]
    _ = ran x := dom_mul (ran x)

/-- `D(D(x)) = D(x)` in any DR-semigroup. -/
@[simp]
theorem dom_dom (x : S) : dom (dom x) = dom x := by
  calc
    dom (dom x) = dom (ran (dom x)) := by rw [ran_dom]
    _ = ran (dom x) := dom_ran (dom x)
    _ = dom x := ran_dom x

/-- `R(R(x)) = R(x)` in any DR-semigroup. -/
@[simp]
theorem ran_ran (x : S) : ran (ran x) = ran x := by
  calc
    ran (ran x) = ran (dom (ran x)) := by rw [dom_ran]
    _ = dom (ran x) := ran_dom (ran x)
    _ = ran x := dom_ran x

lemma dom_eq_self_of_mem_projections {e : S} (he : e ∈ projections S) : dom e = e := by
  rcases he with ⟨x, rfl⟩
  exact dom_dom x

lemma ran_eq_self_of_mem_projections {e : S} (he : e ∈ projections S) : ran e = e := by
  rcases he with ⟨x, rfl⟩
  exact ran_dom x

lemma mem_projections_iff_dom_eq_self {e : S} : e ∈ projections S ↔ dom e = e :=
  ⟨dom_eq_self_of_mem_projections, fun h ↦ ⟨e, h⟩⟩

lemma mem_projections_iff_ran_eq_self {e : S} : e ∈ projections S ↔ ran e = e :=
  ⟨ran_eq_self_of_mem_projections, fun h ↦ h ▸ ran_mem_projections e⟩

lemma mul_self_of_mem_projections {e : S} (he : e ∈ projections S) : e * e = e := by
  rcases he with ⟨x, rfl⟩
  exact dom_mul_dom x

/-- Left-right symmetry on projections: `e = e * f ↔ e = f * e` for `e, f ∈ D(S)`. -/
theorem proj_eq_mul_iff_eq_mul_symm {e f : S} (he : e ∈ projections S)
    (hf : f ∈ projections S) : e = e * f ↔ e = f * e := by
  constructor
  · intro h
    calc
      e = ran e := (ran_eq_self_of_mem_projections he).symm
      _ = ran (e * f) := by rw [← h]
      _ = ran f * ran (e * f) := (ran_mul_ran_mul e f).symm
      _ = f * ran e := by rw [ran_eq_self_of_mem_projections hf, ← h]
      _ = f * e := by rw [ran_eq_self_of_mem_projections he]
  · intro h
    calc
      e = dom e := (dom_eq_self_of_mem_projections he).symm
      _ = dom (f * e) := by rw [← h]
      _ = dom (f * e) * dom f := (dom_mul_mul_dom f e).symm
      _ = dom e * f := by rw [← h, dom_eq_self_of_mem_projections hf]
      _ = e * f := by rw [dom_eq_self_of_mem_projections he]

/-- The natural order `e ≤ f` on projections `e, f ∈ D(S)`, defined by `e = e * f ∧ e = f * e`. -/
def ProjLE (e f : S) : Prop :=
  e ∈ projections S ∧ f ∈ projections S ∧ e = e * f ∧ e = f * e

lemma projLE_def (e f : S) :
    ProjLE e f = (e ∈ projections S ∧ f ∈ projections S ∧ e = e * f ∧ e = f * e) := by rfl

lemma projLE_mem_left {e f : S} (h : ProjLE e f) : e ∈ projections S := h.1

lemma projLE_mem_right {e f : S} (h : ProjLE e f) : f ∈ projections S := h.2.1

lemma projLE_eq_mul {e f : S} (h : ProjLE e f) : e = e * f := h.2.2.1

lemma projLE_eq_mul_symm {e f : S} (h : ProjLE e f) : e = f * e := h.2.2.2

lemma projLE_iff {e f : S} (he : e ∈ projections S) (hf : f ∈ projections S) :
    ProjLE e f ↔ e = e * f :=
  ⟨fun h ↦ h.2.2.1, fun h ↦ ⟨he, hf, h, (proj_eq_mul_iff_eq_mul_symm he hf).mp h⟩⟩

lemma projLE_iff_symm {e f : S} (he : e ∈ projections S) (hf : f ∈ projections S) :
    ProjLE e f ↔ e = f * e :=
  ⟨fun h ↦ h.2.2.2, fun h ↦ ⟨he, hf, (proj_eq_mul_iff_eq_mul_symm he hf).mpr h, h⟩⟩

lemma projLE_refl {e : S} (he : e ∈ projections S) : ProjLE e e :=
  ⟨he, he, (mul_self_of_mem_projections he).symm, (mul_self_of_mem_projections he).symm⟩

lemma projLE_antisymm {e f : S} (hef : ProjLE e f) (hfe : ProjLE f e) : e = f := by
  calc
    e = e * f := hef.2.2.1
    _ = f := hfe.2.2.2.symm

lemma projLE_trans {e f g : S} (hef : ProjLE e f) (hfg : ProjLE f g) : ProjLE e g := by
  refine ⟨hef.1, hfg.2.1, ?_, ?_⟩
  · calc
      e = e * f := hef.2.2.1
      _ = e * (f * g) := by rw [← hfg.2.2.1]
      _ = (e * f) * g := (mul_assoc e f g).symm
      _ = e * g := by rw [← hef.2.2.1]
  · calc
      e = f * e := hef.2.2.2
      _ = (g * f) * e := by rw [← hfg.2.2.2]
      _ = g * (f * e) := mul_assoc g f e
      _ = g * e := by rw [← hef.2.2.2]

/-- For `e ∈ D(S)`, `e * x = x` if and only if `D(x) ≤ e` under the natural projection order. -/
theorem dom_le_iff {e : S} (he : e ∈ projections S) (x : S) :
    e * x = x ↔ ProjLE (dom x) e := by
  constructor
  · intro hex
    have h1 : dom x = dom x * e := by
      calc
        dom x = dom (e * x) := by rw [hex]
        _ = dom (e * x) * dom e := (dom_mul_mul_dom e x).symm
        _ = dom x * e := by rw [hex, dom_eq_self_of_mem_projections he]
    exact (projLE_iff (dom_mem_projections x) he).mpr h1
  · intro hle
    calc
      e * x = e * (dom x * x) := by rw [dom_mul]
      _ = (e * dom x) * x := (mul_assoc e (dom x) x).symm
      _ = dom x * x := by rw [← hle.2.2.2]
      _ = x := dom_mul x

/-- For `e ∈ D(S)`, `x * e = x` if and only if `R(x) ≤ e` under the natural projection order. -/
theorem ran_le_iff {e : S} (he : e ∈ projections S) (x : S) :
    x * e = x ↔ ProjLE (ran x) e := by
  constructor
  · intro hxe
    have h1 : ran x = e * ran x := by
      calc
        ran x = ran (x * e) := by rw [hxe]
        _ = ran e * ran (x * e) := (ran_mul_ran_mul x e).symm
        _ = e * ran x := by rw [ran_eq_self_of_mem_projections he, hxe]
    exact (projLE_iff_symm (ran_mem_projections x) he).mpr h1
  · intro hle
    calc
      x * e = (x * ran x) * e := by rw [mul_ran]
      _ = x * (ran x * e) := mul_assoc x (ran x) e
      _ = x * ran x := by rw [← hle.2.2.1]
      _ = x := mul_ran x

/-- `D(x * y) ≤ D(x * D(y))` in any DR-semigroup. -/
theorem dom_mul_le_dom_mul_dom (x y : S) : ProjLE (dom (x * y)) (dom (x * dom y)) := by
  refine (dom_le_iff (dom_mem_projections (x * dom y)) (x * y)).mp ?_
  calc
    dom (x * dom y) * (x * y) = dom (x * dom y) * (x * (dom y * y)) := by rw [dom_mul]
    _ = (dom (x * dom y) * (x * dom y)) * y := by simp only [mul_assoc]
    _ = (x * dom y) * y := by rw [dom_mul]
    _ = x * (dom y * y) := mul_assoc x (dom y) y
    _ = x * y := by rw [dom_mul]

/-- `D(x * D(y)) ≤ D(x)` in any DR-semigroup. -/
theorem dom_mul_dom_le_dom (x y : S) : ProjLE (dom (x * dom y)) (dom x) :=
  (projLE_iff (dom_mem_projections (x * dom y)) (dom_mem_projections x)).mpr
    (dom_mul_mul_dom x (dom y)).symm

/-- `D(x * y) ≤ D(x)` in any DR-semigroup. -/
theorem dom_mul_le_dom (x y : S) : ProjLE (dom (x * y)) (dom x) :=
  projLE_trans (dom_mul_le_dom_mul_dom x y) (dom_mul_dom_le_dom x y)

/-- `R(x * y) ≤ R(R(x) * y)` in any DR-semigroup. -/
theorem ran_mul_le_ran_ran_mul (x y : S) : ProjLE (ran (x * y)) (ran (ran x * y)) := by
  refine (ran_le_iff (ran_mem_projections (ran x * y)) (x * y)).mp ?_
  calc
    (x * y) * ran (ran x * y) = ((x * ran x) * y) * ran (ran x * y) := by rw [mul_ran]
    _ = x * ((ran x * y) * ran (ran x * y)) := by simp only [mul_assoc]
    _ = x * (ran x * y) := by rw [mul_ran]
    _ = (x * ran x) * y := (mul_assoc x (ran x) y).symm
    _ = x * y := by rw [mul_ran]

/-- `R(R(x) * y) ≤ R(y)` in any DR-semigroup. -/
theorem ran_ran_mul_le_ran (x y : S) : ProjLE (ran (ran x * y)) (ran y) :=
  (projLE_iff (ran_mem_projections (ran x * y)) (ran_mem_projections y)).mpr
    (ran_mul_mul_ran (ran x) y).symm

/-- `R(x * y) ≤ R(y)` in any DR-semigroup. -/
theorem ran_mul_le_ran (x y : S) : ProjLE (ran (x * y)) (ran y) :=
  projLE_trans (ran_mul_le_ran_ran_mul x y) (ran_ran_mul_le_ran x y)

/-- `D(x * y) = D(D(x * y) * x)` in any DR-semigroup. -/
theorem dom_mul_eq_dom_dom_mul_left (x y : S) : dom (x * y) = dom (dom (x * y) * x) := by
  have h1 : ProjLE (dom (x * y)) (dom (dom (x * y) * x)) := by
    have heq : dom (x * y) = dom ((dom (x * y) * x) * y) := by
      rw [mul_assoc, dom_mul]
    nth_rw 1 [heq]
    exact dom_mul_le_dom (dom (x * y) * x) y
  have h2 : ProjLE (dom (dom (x * y) * x)) (dom (x * y)) := by
    have h := dom_mul_le_dom (dom (x * y)) x
    rwa [dom_dom] at h
  exact projLE_antisymm h1 h2

/-- `R(x * y) = R(y * R(x * y))` in any DR-semigroup. -/
theorem ran_mul_eq_ran_mul_ran_right (x y : S) : ran (x * y) = ran (y * ran (x * y)) := by
  have h1 : ProjLE (ran (x * y)) (ran (y * ran (x * y))) := by
    have heq : ran (x * y) = ran (x * (y * ran (x * y))) := by
      rw [← mul_assoc, mul_ran]
    nth_rw 1 [heq]
    exact ran_mul_le_ran x (y * ran (x * y))
  have h2 : ProjLE (ran (y * ran (x * y))) (ran (x * y)) := by
    have h := ran_mul_le_ran y (ran (x * y))
    rwa [ran_ran] at h
  exact projLE_antisymm h1 h2

lemma isDRCSemigroup_def :
    IsDRCSemigroup S =
      ((∀ x y : S, dom (x * y) = dom (x * dom y)) ∧
        (∀ x y : S, ran (x * y) = ran (ran x * y))) := by rfl

@[simp, grind =]
lemma isDRCSemigroup_iff :
    IsDRCSemigroup S ↔
      (∀ x y : S, dom (x * y) = dom (x * dom y)) ∧
        (∀ x y : S, ran (x * y) = ran (ran x * y)) := by rfl

lemma isCatSemigroup_def :
    IsCatSemigroup S =
      (∀ x y : S, ran x = dom y → dom (x * y) = dom x ∧ ran (x * y) = ran y) := by rfl

@[simp, grind =]
lemma isCatSemigroup_iff :
    IsCatSemigroup S ↔
      ∀ x y : S, ran x = dom y → dom (x * y) = dom x ∧ ran (x * y) = ran y := by rfl

lemma projectionsCommute_def :
    ProjectionsCommute S =
      (∀ e ∈ projections S, ∀ f ∈ projections S, e * f = f * e) := by rfl

@[simp, grind =]
lemma projectionsCommute_iff :
    ProjectionsCommute S ↔
      ∀ e ∈ projections S, ∀ f ∈ projections S, e * f = f * e := by rfl

lemma isEhresmannSemigroup_def :
    IsEhresmannSemigroup S = (IsDRCSemigroup S ∧ ProjectionsCommute S) := by rfl

@[simp, grind =]
lemma isEhresmannSemigroup_iff :
    IsEhresmannSemigroup S ↔ IsDRCSemigroup S ∧ ProjectionsCommute S := by rfl

/-- The *cat-product* `x ∘ y = xy` defined if and only if `R(x) = D(y)`. -/
noncomputable def catComp? (x y : S) : Option S := by
  classical
  exact if ran x = dom y then some (x * y) else none

lemma catComp?_of_eq {x y : S} (h : ran x = dom y) : catComp? x y = some (x * y) := by
  unfold catComp?
  simp [h]

lemma catComp?_of_ne {x y : S} (h : ran x ≠ dom y) : catComp? x y = none := by
  unfold catComp?
  simp [h]

@[simp, grind =]
lemma catComp?_isSome_iff {x y : S} : (catComp? x y).isSome ↔ ran x = dom y := by
  by_cases h : ran x = dom y
  · rw [catComp?_of_eq h]; simp [h]
  · rw [catComp?_of_ne h]; simp [h]

lemma catComp?_eq_some_iff {x y z : S} :
    catComp? x y = some z ↔ ran x = dom y ∧ x * y = z := by
  by_cases h : ran x = dom y
  · rw [catComp?_of_eq h]; simp [h]
  · rw [catComp?_of_ne h]; simp [h]

/-- Under `IsCatSemigroup S`, `(S, catComp?, D, R)` forms a `PartialCategory`. -/
noncomputable def catPartialCategory (hcat : IsCatSemigroup S) : PartialCategory S where
  comp? := catComp?
  comp?_assoc x y z := by
    by_cases hyz : ran y = dom z
    · have hdz : dom (y * z) = dom y := (hcat y z hyz).1
      have hrz : ran (y * z) = ran z := (hcat y z hyz).2
      rw [catComp?_of_eq hyz, Option.bind_some]
      by_cases hxy : ran x = dom y
      · have hrx : ran (x * y) = ran y := (hcat x y hxy).2
        rw [catComp?_of_eq (hdz ▸ hxy), catComp?_of_eq hxy, Option.bind_some,
          catComp?_of_eq (hrx.trans hyz), mul_assoc]
      · have hxy' : ran x ≠ dom (y * z) := by rwa [hdz]
        rw [catComp?_of_ne hxy', catComp?_of_ne hxy, Option.bind_none]
    · rw [catComp?_of_ne hyz, Option.bind_none]
      by_cases hxy : ran x = dom y
      · have hrx : ran (x * y) = ran y := (hcat x y hxy).2
        have hxyz : ran (x * y) ≠ dom z := by rwa [hrx]
        rw [catComp?_of_eq hxy, Option.bind_some, catComp?_of_ne hxyz]
      · rw [catComp?_of_ne hxy, Option.bind_none]
  dom := dom
  ran := ran
  dom_comp? x := by rw [catComp?_of_eq (ran_dom x), dom_mul]
  comp?_ran x := by rw [catComp?_of_eq (dom_ran x).symm, mul_ran]
  ran_eq_dom_of_comp hxy := catComp?_isSome_iff.mp hxy

/-- Under `IsCatSemigroup S`, `catPartialCategory hcat` is an object-free category. -/
theorem isCategory_catPartialCategory (hcat : IsCatSemigroup S) :
    (catPartialCategory hcat).IsCategory := by
  rw [PartialCategory.isCategory_iff]
  intro x y
  rw [PartialSemigroup.comp_iff_isSome]
  exact catComp?_isSome_iff

/-- Conversely, if `(S, catComp?, D, R)` forms a partial category, then `S` satisfies
the cat-semigroup condition. -/
theorem isCatSemigroup_of_partialCategory_catComp? (P : PartialCategory S)
    (hcomp : P.comp? = catComp?) (hdom : P.dom = dom) (hran : P.ran = ran) :
    IsCatSemigroup S := by
  intro x y hrd
  have hsome : P.comp? x y = some (x * y) := by
    rw [hcomp]
    exact catComp?_of_eq hrd
  have hd := P.dom_eq_of_comp?_eq_some hsome
  have hr := P.ran_eq_of_comp?_eq_some hsome
  rw [hdom] at hd
  rw [hran] at hr
  exact ⟨hd, hr⟩

/-- Every DRC-semigroup satisfies the cat-semigroup condition. -/
theorem isCatSemigroup_of_isDRCSemigroup (hdrc : IsDRCSemigroup S) : IsCatSemigroup S := by
  intro x y hrd
  refine ⟨?_, ?_⟩
  · calc
      dom (x * y) = dom (x * dom y) := hdrc.1 x y
      _ = dom (x * ran x) := by rw [← hrd]
      _ = dom x := by rw [mul_ran]
  · calc
      ran (x * y) = ran (ran x * y) := hdrc.2 x y
      _ = ran (dom y * y) := by rw [hrd]
      _ = ran y := by rw [dom_mul]

/-- If `D(S)` commutes, then `D(e * f) = e * f` for all `e, f ∈ D(S)`. -/
theorem dom_mul_eq_of_projectionsCommute (hcomm : ProjectionsCommute S)
    {e f : S} (he : e ∈ projections S) (hf : f ∈ projections S) :
    dom (e * f) = e * f := by
  have hf_mul : dom (f * e) * (f * e) = dom (f * e) * e := by
    calc
      dom (f * e) * (f * e) = (dom (f * e) * f) * e := (mul_assoc _ _ _).symm
      _ = (dom (f * e) * dom f) * e := by rw [dom_eq_self_of_mem_projections hf]
      _ = dom (f * e) * e := by rw [dom_mul_mul_dom]
  calc
    dom (e * f) = dom (e * f) * dom e := (dom_mul_mul_dom e f).symm
    _ = dom (e * f) * e := by rw [dom_eq_self_of_mem_projections he]
    _ = dom (f * e) * e := by rw [hcomm e he f hf]
    _ = dom (f * e) * (f * e) := hf_mul.symm
    _ = f * e := dom_mul (f * e)
    _ = e * f := hcomm f hf e he

/-- If `D(S)` commutes, then `R(e * f) = e * f` for all `e, f ∈ D(S)`. -/
theorem ran_mul_eq_of_projectionsCommute (hcomm : ProjectionsCommute S)
    {e f : S} (he : e ∈ projections S) (hf : f ∈ projections S) :
    ran (e * f) = e * f := by
  have hmem : e * f ∈ projections S := ⟨e * f, dom_mul_eq_of_projectionsCommute hcomm he hf⟩
  exact ran_eq_self_of_mem_projections hmem

/-- If `D(S)` commutes, then `e * f ∈ D(S)` for all `e, f ∈ D(S)`. -/
theorem mul_mem_projections_of_projectionsCommute (hcomm : ProjectionsCommute S)
    {e f : S} (he : e ∈ projections S) (hf : f ∈ projections S) :
    e * f ∈ projections S :=
  ⟨e * f, dom_mul_eq_of_projectionsCommute hcomm he hf⟩

/-! ### The Two Natural Partial Orders `≤_r` and `≤_l` -/

/-- Right natural partial order `s ≤_r t` on a DR-semigroup: `D(s) ≤ D(t)` and `s = D(s) * t`. -/
def leR (s t : S) : Prop :=
  ProjLE (dom s) (dom t) ∧ s = dom s * t

/-- Left natural partial order `s ≤_l t` on a DR-semigroup: `R(s) ≤ R(t)` and `s = t * R(s)`. -/
def leL (s t : S) : Prop :=
  ProjLE (ran s) (ran t) ∧ s = t * ran s

lemma leR_def (s t : S) : leR s t = (ProjLE (dom s) (dom t) ∧ s = dom s * t) := by rfl

lemma leL_def (s t : S) : leL s t = (ProjLE (ran s) (ran t) ∧ s = t * ran s) := by rfl

@[simp, grind =]
lemma leR_iff {s t : S} : leR s t ↔ ProjLE (dom s) (dom t) ∧ s = dom s * t := by rfl

@[simp, grind =]
lemma leL_iff {s t : S} : leL s t ↔ ProjLE (ran s) (ran t) ∧ s = t * ran s := by rfl

lemma leR_projLE {s t : S} (h : leR s t) : ProjLE (dom s) (dom t) := h.1

lemma leR_eq_dom_mul {s t : S} (h : leR s t) : s = dom s * t := h.2

lemma leL_projLE {s t : S} (h : leL s t) : ProjLE (ran s) (ran t) := h.1

lemma leL_eq_mul_ran {s t : S} (h : leL s t) : s = t * ran s := h.2

/-- Equivalent characterization: `s ≤_r t ↔ ∃ e ∈ D(S), e ≤ D(t) ∧ s = e * t`. -/
theorem leR_iff_exists {s t : S} :
    leR s t ↔ ∃ e ∈ projections S, ProjLE e (dom t) ∧ s = e * t := by
  constructor
  · intro h
    exact ⟨dom s, dom_mem_projections s, h.1, h.2⟩
  · rintro ⟨e, he, hedt, rfl⟩
    have hde : ProjLE (dom (e * t)) e := by
      have h := dom_mul_le_dom e t
      rwa [dom_eq_self_of_mem_projections he] at h
    refine ⟨projLE_trans hde hedt, ?_⟩
    calc
      e * t = dom (e * t) * (e * t) := (dom_mul (e * t)).symm
      _ = (dom (e * t) * e) * t := (mul_assoc _ _ _).symm
      _ = dom (e * t) * t := by rw [← hde.2.2.1]

/-- Equivalent characterization: `s ≤_l t ↔ ∃ f ∈ D(S), f ≤ R(t) ∧ s = t * f`. -/
theorem leL_iff_exists {s t : S} :
    leL s t ↔ ∃ f ∈ projections S, ProjLE f (ran t) ∧ s = t * f := by
  constructor
  · intro h
    exact ⟨ran s, ran_mem_projections s, h.1, h.2⟩
  · rintro ⟨f, hf, hfrt, rfl⟩
    have hrf : ProjLE (ran (t * f)) f := by
      have h := ran_mul_le_ran t f
      rwa [ran_eq_self_of_mem_projections hf] at h
    refine ⟨projLE_trans hrf hfrt, ?_⟩
    calc
      t * f = (t * f) * ran (t * f) := (mul_ran (t * f)).symm
      _ = t * (f * ran (t * f)) := mul_assoc t f (ran (t * f))
      _ = t * ran (t * f) := by rw [← hrf.2.2.2]

/-- Reflexivity of the right natural partial order `≤_r`. -/
theorem leR_refl (s : S) : leR s s :=
  ⟨projLE_refl (dom_mem_projections s), (dom_mul s).symm⟩

/-- Antisymmetry of the right natural partial order `≤_r`. -/
theorem leR_antisymm {s t : S} (hst : leR s t) (hts : leR t s) : s = t := by
  have hd : dom s = dom t := projLE_antisymm hst.1 hts.1
  calc
    s = dom s * t := hst.2
    _ = dom t * t := by rw [hd]
    _ = t := dom_mul t

/-- Transitivity of the right natural partial order `≤_r`. -/
theorem leR_trans {s t u : S} (hst : leR s t) (htu : leR t u) : leR s u := by
  have hdu : ProjLE (dom s) (dom u) := projLE_trans hst.1 htu.1
  refine ⟨hdu, ?_⟩
  calc
    s = dom s * t := hst.2
    _ = dom s * (dom t * u) := by rw [← htu.2]
    _ = (dom s * dom t) * u := (mul_assoc (dom s) (dom t) u).symm
    _ = dom s * u := by rw [← hst.1.2.2.1]

/-- Reflexivity of the left natural partial order `≤_l`. -/
theorem leL_refl (s : S) : leL s s :=
  ⟨projLE_refl (ran_mem_projections s), (mul_ran s).symm⟩

/-- Antisymmetry of the left natural partial order `≤_l`. -/
theorem leL_antisymm {s t : S} (hst : leL s t) (hts : leL t s) : s = t := by
  have hr : ran s = ran t := projLE_antisymm hst.1 hts.1
  calc
    s = t * ran s := hst.2
    _ = t * ran t := by rw [hr]
    _ = t := mul_ran t

/-- Transitivity of the left natural partial order `≤_l`. -/
theorem leL_trans {s t u : S} (hst : leL s t) (htu : leL t u) : leL s u := by
  have hru : ProjLE (ran s) (ran u) := projLE_trans hst.1 htu.1
  refine ⟨hru, ?_⟩
  calc
    s = t * ran s := hst.2
    _ = (u * ran t) * ran s := by rw [← htu.2]
    _ = u * (ran t * ran s) := mul_assoc u (ran t) (ran s)
    _ = u * ran s := by rw [← hst.1.2.2.2]

/-- The right natural order `≤_r` extends the natural order `ProjLE` on projections `D(S)`. -/
theorem leR_projections_iff {e f : S} (he : e ∈ projections S) (hf : f ∈ projections S) :
    leR e f ↔ ProjLE e f := by
  rw [leR_iff, dom_eq_self_of_mem_projections he, dom_eq_self_of_mem_projections hf]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.2.2.1⟩⟩

/-- The left natural order `≤_l` extends the natural order `ProjLE` on projections `D(S)`. -/
theorem leL_projections_iff {e f : S} (he : e ∈ projections S) (hf : f ∈ projections S) :
    leL e f ↔ ProjLE e f := by
  rw [leL_iff, ran_eq_self_of_mem_projections he, ran_eq_self_of_mem_projections hf]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.2.2.2⟩⟩

/-- Lawson (1991, Prop. 3.13): if `D(S)` commutes, then `e * s ≤_r s` for all `e ∈ D(S)`. -/
theorem proj_mul_leR_of_projectionsCommute (hcomm : ProjectionsCommute S)
    {e : S} (he : e ∈ projections S) (s : S) : leR (e * s) s := by
  rw [leR_iff_exists]
  have hed : e * dom s ∈ projections S :=
    mul_mem_projections_of_projectionsCommute hcomm he (dom_mem_projections s)
  have hle : ProjLE (e * dom s) (dom s) := by
    rw [projLE_iff hed (dom_mem_projections s)]
    rw [mul_assoc, dom_mul_dom]
  refine ⟨e * dom s, hed, hle, ?_⟩
  rw [mul_assoc, dom_mul]

/-- Lawson (1991, Prop. 3.13 dual): if `D(S)` commutes, then `s * e ≤_l s` for all `e ∈ D(S)`. -/
theorem mul_proj_leL_of_projectionsCommute (hcomm : ProjectionsCommute S)
    {e : S} (he : e ∈ projections S) (s : S) : leL (s * e) s := by
  rw [leL_iff_exists]
  have hre : ran s * e ∈ projections S :=
    mul_mem_projections_of_projectionsCommute hcomm (ran_mem_projections s) he
  have hle : ProjLE (ran s * e) (ran s) := by
    rw [projLE_iff_symm hre (ran_mem_projections s)]
    rw [← mul_assoc, ran_mul_ran]
  refine ⟨ran s * e, hre, hle, ?_⟩
  rw [← mul_assoc, mul_ran]

/-- Lawson (1991, Prop. 3.16): if `D(S)` commutes and `x ≤_r y`, then `x * z ≤_r y * z`. -/
theorem leR_mul_right_of_projectionsCommute (hcomm : ProjectionsCommute S)
    {x y : S} (hxy : leR x y) (z : S) : leR (x * z) (y * z) := by
  have heq : x * z = dom x * (y * z) := by
    calc
      x * z = (dom x * y) * z := by rw [← hxy.2]
      _ = dom x * (y * z) := mul_assoc (dom x) y z
  rw [heq]
  exact proj_mul_leR_of_projectionsCommute hcomm (dom_mem_projections x) (y * z)

/-- Lawson (1991, Prop. 3.16 dual): if `D(S)` commutes and `x ≤_l y`, then `z * x ≤_l z * y`. -/
theorem leL_mul_left_of_projectionsCommute (hcomm : ProjectionsCommute S)
    {x y : S} (hxy : leL x y) (z : S) : leL (z * x) (z * y) := by
  have heq : z * x = (z * y) * ran x := by
    calc
      z * x = z * (y * ran x) := by rw [← hxy.2]
      _ = (z * y) * ran x := (mul_assoc z y (ran x)).symm
  rw [heq]
  exact mul_proj_leL_of_projectionsCommute hcomm (ran_mem_projections x) (z * y)

end Basic

/-- Partial order structure on the set of projections `D(S)` under `ProjLE`. -/
@[instance_reducible]
def projPartialOrder (S : Type u) [DRSemigroup S] : PartialOrder (projections S) where
  le e f := ProjLE e.1 f.1
  le_refl e := projLE_refl e.2
  le_trans _ _ _ h1 h2 := projLE_trans h1 h2
  le_antisymm _ _ h1 h2 := Subtype.ext (projLE_antisymm h1 h2)

/-- Right natural partial order `≤_r` packaged as a `PartialOrder S`. -/
@[instance_reducible]
def leRPartialOrder (S : Type u) [DRSemigroup S] : PartialOrder S where
  le := leR
  le_refl := leR_refl
  le_trans _ _ _ := leR_trans
  le_antisymm _ _ := leR_antisymm

/-- Left natural partial order `≤_l` packaged as a `PartialOrder S`. -/
@[instance_reducible]
def leLPartialOrder (S : Type u) [DRSemigroup S] : PartialOrder S where
  le := leL
  le_refl := leL_refl
  le_trans _ _ _ := leL_trans
  le_antisymm _ _ := leL_antisymm

lemma projPartialOrder_le_iff {S : Type u} [DRSemigroup S] {e f : projections S} :
    @LE.le (projections S) (projPartialOrder S).toLE e f ↔ ProjLE e.1 f.1 := by rfl

lemma leRPartialOrder_le_iff {S : Type u} [DRSemigroup S] {s t : S} :
    @LE.le S (leRPartialOrder S).toLE s t ↔ leR s t := by rfl

lemma leLPartialOrder_le_iff {S : Type u} [DRSemigroup S] {s t : S} :
    @LE.le S (leLPartialOrder S).toLE s t ↔ leL s t := by rfl

/-- `D(x)` is the least projection `e ∈ D(S)` under `ProjLE` satisfying `e * x = x`. -/
theorem isLeast_dom {S : Type u} [DRSemigroup S] (x : S) :
    @IsLeast (projections S) (projPartialOrder S).toLE
      {e : projections S | e.1 * x = x} ⟨dom x, dom_mem_projections x⟩ := by
  refine ⟨dom_mul x, ?_⟩
  intro e he
  exact (dom_le_iff e.2 x).mp he

/-- `R(x)` is the least projection `e ∈ D(S)` under `ProjLE` satisfying `x * e = x`. -/
theorem isLeast_ran {S : Type u} [DRSemigroup S] (x : S) :
    @IsLeast (projections S) (projPartialOrder S).toLE
      {e : projections S | x * e.1 = x} ⟨ran x, ran_mem_projections x⟩ := by
  refine ⟨mul_ran x, ?_⟩
  intro e he
  exact (ran_le_iff e.2 x).mp he

/-! ### Canonical DR-Semigroup from an Inverse Semigroup -/

/-- Every `InverseSemigroup` is a `DRSemigroup` with `D(x) = x * star x` and
`R(x) = star x * x`. -/
@[instance_reducible]
def ofInverseSemigroup (I : Type u) [InverseSemigroup I] : DRSemigroup I where
  dom x := x * star x
  ran x := star x * x
  dom_mul x := InverseSemigroup.mul_star_mul_self x
  mul_ran x := by
    calc
      x * (star x * x) = x * star x * x := (mul_assoc x (star x) x).symm
      _ = x := InverseSemigroup.mul_star_mul_self x
  ran_dom x := by
    have hidem : (x * star x) * (x * star x) = x * star x :=
      (InverseSemigroup.isSemigroupInverse_star x).mul_right_idempotent
    calc
      star (x * star x) * (x * star x) = (star (star x) * star x) * (x * star x) := by
        rw [star_mul]
      _ = (x * star x) * (x * star x) := by rw [star_star]
      _ = x * star x := hidem
  dom_ran x := by
    have hidem : (star x * x) * (star x * x) = star x * x :=
      (InverseSemigroup.isSemigroupInverse_star x).mul_left_idempotent
    calc
      (star x * x) * star (star x * x) = (star x * x) * (star x * star (star x)) := by
        rw [star_mul]
      _ = (star x * x) * (star x * x) := by rw [star_star]
      _ = star x * x := hidem
  dom_mul_dom_mul x y := by
    calc
      (x * star x) * ((x * y) * star (x * y))
          = (x * star x) * ((x * y) * (star y * star x)) := by rw [star_mul]
      _ = (x * star x * x) * (y * star y * star x) := by simp only [mul_assoc]
      _ = x * (y * star y * star x) := by rw [InverseSemigroup.mul_star_mul_self x]
      _ = (x * y) * (star y * star x) := by simp only [mul_assoc]
      _ = (x * y) * star (x * y) := by rw [← star_mul]
  dom_mul_mul_dom x y := by
    have hx : (x * star x) * (x * star x) = x * star x :=
      (InverseSemigroup.isSemigroupInverse_star x).mul_right_idempotent
    have hxy : ((x * y) * star (x * y)) * ((x * y) * star (x * y)) = (x * y) * star (x * y) :=
      (InverseSemigroup.isSemigroupInverse_star (x * y)).mul_right_idempotent
    rw [InverseSemigroup.comm_of_idempotent hxy hx]
    calc
      (x * star x) * ((x * y) * star (x * y))
          = (x * star x) * ((x * y) * (star y * star x)) := by rw [star_mul]
      _ = (x * star x * x) * (y * star y * star x) := by simp only [mul_assoc]
      _ = x * (y * star y * star x) := by rw [InverseSemigroup.mul_star_mul_self x]
      _ = (x * y) * (star y * star x) := by simp only [mul_assoc]
      _ = (x * y) * star (x * y) := by rw [← star_mul]
  ran_mul_ran_mul x y := by
    calc
      (star y * y) * (star (x * y) * (x * y))
          = (star y * y) * ((star y * star x) * (x * y)) := by rw [star_mul]
      _ = (star y * y * star y) * (star x * (x * y)) := by simp only [mul_assoc]
      _ = star y * (star x * (x * y)) := by rw [InverseSemigroup.star_mul_self_mul_star y]
      _ = (star y * star x) * (x * y) := by simp only [mul_assoc]
      _ = star (x * y) * (x * y) := by rw [← star_mul]
  ran_mul_mul_ran x y := by
    have hy : (star y * y) * (star y * y) = star y * y :=
      (InverseSemigroup.isSemigroupInverse_star y).mul_left_idempotent
    have hxy : (star (x * y) * (x * y)) * (star (x * y) * (x * y)) = star (x * y) * (x * y) :=
      (InverseSemigroup.isSemigroupInverse_star (x * y)).mul_left_idempotent
    rw [InverseSemigroup.comm_of_idempotent hxy hy]
    calc
      (star y * y) * (star (x * y) * (x * y))
          = (star y * y) * ((star y * star x) * (x * y)) := by rw [star_mul]
      _ = (star y * y * star y) * (star x * (x * y)) := by simp only [mul_assoc]
      _ = star y * (star x * (x * y)) := by rw [InverseSemigroup.star_mul_self_mul_star y]
      _ = (star y * star x) * (x * y) := by simp only [mul_assoc]
      _ = star (x * y) * (x * y) := by rw [← star_mul]

/-- Every `InverseSemigroup` satisfies `IsEhresmannSemigroup` under `ofInverseSemigroup`. -/
theorem isEhresmannSemigroup_ofInverseSemigroup (I : Type u) [InverseSemigroup I] :
    @IsEhresmannSemigroup I (ofInverseSemigroup I) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x y
    change (x * y) * star (x * y) = (x * (y * star y)) * star (x * (y * star y))
    have h1 : star (x * y) = star y * star x := star_mul x y
    have h2 : star (x * (y * star y)) = star (y * star y) * star x := star_mul x (y * star y)
    have h3 : star (y * star y) = y * star y := by
      rw [star_mul, star_star]
    rw [h1, h2, h3]
    calc
      (x * y) * (star y * star x) = x * (y * star y) * star x := by simp only [mul_assoc]
      _ = x * ((y * star y) * (y * star y)) * star x := by
        rw [(InverseSemigroup.isSemigroupInverse_star y).mul_right_idempotent]
      _ = (x * (y * star y)) * ((y * star y) * star x) := by simp only [mul_assoc]
  · intro x y
    change star (x * y) * (x * y) = star ((star x * x) * y) * ((star x * x) * y)
    have h1 : star (x * y) = star y * star x := star_mul x y
    have h2 : star ((star x * x) * y) = star y * star (star x * x) := star_mul (star x * x) y
    have h3 : star (star x * x) = star x * x := by
      rw [star_mul, star_star]
    rw [h1, h2, h3]
    calc
      (star y * star x) * (x * y) = star y * (star x * x) * y := by simp only [mul_assoc]
      _ = star y * ((star x * x) * (star x * x)) * y := by
        rw [(InverseSemigroup.isSemigroupInverse_star x).mul_left_idempotent]
      _ = (star y * (star x * x)) * ((star x * x) * y) := by simp only [mul_assoc]
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact InverseSemigroup.comm_of_idempotent
      (InverseSemigroup.isSemigroupInverse_star x).mul_right_idempotent
      (InverseSemigroup.isSemigroupInverse_star y).mul_right_idempotent

end DRSemigroup

/-! ### Morphisms of DR-Semigroups -/

/-- A morphism `f : S → T` of DR-semigroups is a semigroup homomorphism preserving `D` and `R`. -/
@[ext] structure DRHom (S : Type u) (T : Type v) [DRSemigroup S] [DRSemigroup T] where
  /-- Underlying function. -/
  toFun : S → T
  /-- Multiplicativity: `f(x * y) = f(x) * f(y)`. -/
  map_mul' : ∀ x y : S, toFun (x * y) = toFun x * toFun y
  /-- Preservation of `D`: `f(D(x)) = D(f(x))`. -/
  map_dom' : ∀ x : S, toFun (DRSemigroup.dom x) = DRSemigroup.dom (toFun x)
  /-- Preservation of `R`: `f(R(x)) = R(f(x))`. -/
  map_ran' : ∀ x : S, toFun (DRSemigroup.ran x) = DRSemigroup.ran (toFun x)

namespace DRHom

section Apply

variable {S : Type u} {T : Type v} [DRSemigroup S] [DRSemigroup T]

/-- Coercion of a DR-semigroup homomorphism to a function. -/
instance instCoeFun : CoeFun (DRHom S T) (fun _ ↦ S → T) where
  coe f := f.toFun

@[simp]
lemma mk_apply (f : S → T) (hm hd hr) (x : S) :
    (DRHom.mk f hm hd hr : DRHom S T) x = f x := by rfl

@[simp]
lemma map_mul (f : DRHom S T) (x y : S) : f (x * y) = f x * f y := f.map_mul' x y

@[simp]
lemma map_dom (f : DRHom S T) (x : S) : f (DRSemigroup.dom x) = DRSemigroup.dom (f x) :=
  f.map_dom' x

@[simp]
lemma map_ran (f : DRHom S T) (x : S) : f (DRSemigroup.ran x) = DRSemigroup.ran (f x) :=
  f.map_ran' x

lemma map_projLE (f : DRHom S T) {e d : S} (h : DRSemigroup.ProjLE e d) :
    DRSemigroup.ProjLE (f e) (f d) := by
  rcases h with ⟨⟨x, rfl⟩, ⟨y, rfl⟩, h1, h2⟩
  refine ⟨⟨f x, by simp⟩, ⟨f y, by simp⟩, ?_, ?_⟩
  · calc
      f (DRSemigroup.dom x) = f (DRSemigroup.dom x * DRSemigroup.dom y) :=
        congrArg f h1
      _ = f (DRSemigroup.dom x) * f (DRSemigroup.dom y) := f.map_mul _ _
  · calc
      f (DRSemigroup.dom x) = f (DRSemigroup.dom y * DRSemigroup.dom x) :=
        congrArg f h2
      _ = f (DRSemigroup.dom y) * f (DRSemigroup.dom x) := f.map_mul _ _

lemma map_leR (f : DRHom S T) {a b : S} (h : DRSemigroup.leR a b) :
    DRSemigroup.leR (f a) (f b) := by
  refine ⟨?_, ?_⟩
  · have hp := f.map_projLE h.1
    rwa [f.map_dom, f.map_dom] at hp
  · calc
      f a = f (DRSemigroup.dom a * b) := congrArg f h.2
      _ = f (DRSemigroup.dom a) * f b := f.map_mul _ _
      _ = DRSemigroup.dom (f a) * f b := by rw [f.map_dom]

lemma map_leL (f : DRHom S T) {a b : S} (h : DRSemigroup.leL a b) :
    DRSemigroup.leL (f a) (f b) := by
  refine ⟨?_, ?_⟩
  · have hp := f.map_projLE h.1
    rwa [f.map_ran, f.map_ran] at hp
  · calc
      f a = f (b * DRSemigroup.ran a) := congrArg f h.2
      _ = f b * f (DRSemigroup.ran a) := f.map_mul _ _
      _ = f b * DRSemigroup.ran (f a) := by rw [f.map_ran]

end Apply

/-- Identity DR-semigroup homomorphism. -/
def id (S : Type u) [DRSemigroup S] : DRHom S S where
  toFun x := x
  map_mul' _ _ := rfl
  map_dom' _ := rfl
  map_ran' _ := rfl

@[simp]
lemma id_apply {S : Type u} [DRSemigroup S] (x : S) : DRHom.id S x = x := by rfl

/-- Composition of DR-semigroup homomorphisms. -/
def comp {S : Type u} {T : Type v} {U : Type w}
    [DRSemigroup S] [DRSemigroup T] [DRSemigroup U]
    (g : DRHom T U) (f : DRHom S T) : DRHom S U where
  toFun x := g (f x)
  map_mul' x y := by simp
  map_dom' x := by simp
  map_ran' x := by simp

@[simp]
lemma comp_apply {S : Type u} {T : Type v} {U : Type w}
    [DRSemigroup S] [DRSemigroup T] [DRSemigroup U]
    (g : DRHom T U) (f : DRHom S T) (x : S) : g.comp f x = g (f x) := by rfl

@[simp]
lemma id_comp {S : Type u} {T : Type v} [DRSemigroup S] [DRSemigroup T] (f : DRHom S T) :
    (DRHom.id T).comp f = f := by
  ext x
  rfl

@[simp]
lemma comp_id {S : Type u} {T : Type v} [DRSemigroup S] [DRSemigroup T] (f : DRHom S T) :
    f.comp (DRHom.id S) = f := by
  ext x
  rfl

lemma comp_assoc {S : Type u} {T : Type v} {U : Type w} {V : Type*}
    [DRSemigroup S] [DRSemigroup T] [DRSemigroup U] [DRSemigroup V]
    (h : DRHom U V) (g : DRHom T U) (f : DRHom S T) :
    (h.comp g).comp f = h.comp (g.comp f) := by
  ext x
  rfl

end DRHom

end Papers.arxiv_2504_20397
