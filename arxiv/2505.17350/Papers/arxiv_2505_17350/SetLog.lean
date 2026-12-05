module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maximiliano Cristiá, Alfredo Capozucca,
   Gianfranco Rossi, "{log}: From a Constraint Logic Programming Language to a Formal
   Verification Tool", arXiv:2505.17350, https://arxiv.org/abs/2505.17350. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.RelationAlgebra.Representation
public import Mathlib.Basic.Rel
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.PFun
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Data.Set.Finite.Lattice

/-!
# Set-Theoretic Constraint Primitives of `{log}`

This module formalizes the core set-theoretic, relational, partial-function, interval,
restricted-intensional-set (RIS), `Let` (one-point rule), negation, and restricted-quantifier
primitives and properties from Section 2 of Cristiá, Capozucca, and Rossi (`arXiv:2505.17350`,
`main.tex:205-466`), built directly on Mathlib's `SetRel`, `PFun`, `IsLeast`, `Set.Icc`, and
Cslib's `RelationAlgebra (SetRel α α)`.

## Main definitions

* `Papers.arxiv_2505_17350.smin`, `smin1`, `smin2`: minimum-element specifications
  (`main.tex:239`, `249`, `349`).
* `Papers.arxiv_2505_17350.dres`, `rres`, `override`: domain restriction, range restriction, and
  relational overriding (`main.tex:324`, `554`).
* `Papers.arxiv_2505_17350.IsPfun`, `applyPred`, `applyTo`: partial functions and the two `{log}`
  notions of function application (`main.tex:326-328`).
* `Papers.arxiv_2505_17350.intInterval`, `ris`: integer intervals and restricted intensional sets
  (`main.tex:335-342`).
* `Papers.arxiv_2505_17350.letPred`, `letPredN`, `domSubsetProp`: the `Let` predicate and domain
  inclusion example (`main.tex:370-397`).

## Main results

* `smin_anti_of_subset`: monotonicity of set minima under set inclusion (`main.tex:285-287`).
* `smin2_iff_smin_of_finite`, `not_smin2_of_infinite_nonneg`: equivalence of the interval encoding
  `smin2` with `smin` on finite sets and separation on infinite sets (`main.tex:349-362`).
* `applyTo_iff`, `applyTo_iff_mem_of_isPfun`, `exists_not_isPfun_applyTo`,
  `not_apply_of_not_mem_dom`: exact characterization of `applyTo`, agreement with `apply` on
  partial functions, separation on non-functions, and totality/undefinedness behavior
  (`main.tex:326-328`, `449-465`).
* `dres_eq_id_inter_prod_comp`, `rres_eq_comp_id_inter_prod`: expressibility of domain and range
  restriction in set relation algebra (`main.tex:554`).
* `letPred_iff`, `not_domSubsetProp_iff`: one-point rule and safe negation via `Let`
  (`main.tex:370-397`).
* `not_exists_pos_iff`, `ruq_prod_iff_nested`: restricted quantifier negation and nesting
  (`main.tex:412-439`).
-/

public section

namespace Papers.arxiv_2505_17350

open SetRel

section SetMinimum

/-! ### Minimum of a set of integers (`main.tex:237-293`, `347-366`) -/

/-- Specification of the minimum element `m` of a set `S` of integers (`main.tex:239-241`):
`smin(S, m) ≜ m ∈ S ∧ (∀ x ∈ S, m ≤ x)`. -/
def smin (S : Set ℤ) (m : ℤ) : Prop :=
  m ∈ S ∧ ∀ x ∈ S, m ≤ x

/-- Commuted conjunction variant `smin1` (`main.tex:249`). -/
def smin1 (S : Set ℤ) (m : ℤ) : Prop :=
  (∀ x ∈ S, m ≤ x) ∧ m ∈ S

/-- Interval-based encoding `smin2` using an existential upper bound (`main.tex:349`):
`smin2(S, m) ≜ m ∈ S ∧ ∃ maxVal, S ⊆ [m, maxVal]`. -/
def smin2 (S : Set ℤ) (m : ℤ) : Prop :=
  m ∈ S ∧ ∃ maxVal : ℤ, S ⊆ Set.Icc m maxVal

/-- `smin S m` coincides with Mathlib's `IsLeast S m`. -/
theorem smin_iff_isLeast (S : Set ℤ) (m : ℤ) : smin S m ↔ IsLeast S m :=
  Iff.rfl

/-- Commutativity of conjunction: `smin1` and `smin` define the exact same predicate
(`main.tex:249-251`). -/
theorem smin1_iff_smin (S : Set ℤ) (m : ℤ) : smin1 S m ↔ smin S m :=
  and_comm

/-- The minimum of a set, when it exists, is unique. -/
theorem smin_unique {S : Set ℤ} {m₁ m₂ : ℤ} (h₁ : smin S m₁) (h₂ : smin S m₂) : m₁ = m₂ :=
  le_antisymm (h₁.2 m₂ h₂.1) (h₂.2 m₁ h₁.1)

/-- Monotonicity property of `smin` (`main.tex:285-287`, Eq. (3)):
`smin(A, m) ∧ smin(B, n) ∧ A ⊆ B → n ≤ m`. -/
theorem smin_anti_of_subset {A B : Set ℤ} {m n : ℤ}
    (hA : smin A m) (hB : smin B n) (hSub : A ⊆ B) : n ≤ m :=
  hB.2 m (hSub hA.1)

/-- Concrete ground query `smin({9, -3, 5, 1, 8}, -3)` (`main.tex:253-254`). -/
theorem smin_example_ground : smin ({9, -3, 5, 1, 8} : Set ℤ) (-3) := by
  refine ⟨by simp, fun x hx ↦ ?_⟩
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> omega

/-- Partially specified query `smin({9, -3, 5, x, 8}, m)` (`main.tex:258-263`). -/
theorem smin_example_symbolic (x m : ℤ) :
    smin ({9, -3, 5, x, 8} : Set ℤ) m ↔ (m = -3 ∧ -3 ≤ x) ∨ (m = x ∧ x ≤ -3) := by
  constructor
  · rintro ⟨hm, hle⟩
    have hneg3 : m ≤ -3 := hle (-3) (by simp)
    have hx : m ≤ x := hle x (by simp)
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · omega
    · exact Or.inl ⟨rfl, hx⟩
    · omega
    · exact Or.inr ⟨rfl, hneg3⟩
    · omega
  · rintro (⟨rfl, hx⟩ | ⟨rfl, hx⟩)
    · refine ⟨by simp, fun y hy ↦ ?_⟩
      rcases hy with rfl | rfl | rfl | rfl | rfl <;> omega
    · refine ⟨by simp, fun y hy ↦ ?_⟩
      rcases hy with rfl | rfl | rfl | rfl | rfl <;> omega

/-- Reverse query characterization `smin(S, 10)` (`main.tex:275-282`): `10` is the minimum of `S`
iff `S = {10} ∪ N₁` for some set `N₁` whose elements are all `≥ 10`. -/
theorem smin_ten_iff (S : Set ℤ) :
    smin S 10 ↔ ∃ N₁ : Set ℤ, S = insert 10 N₁ ∧ ∀ x ∈ N₁, (10 : ℤ) ≤ x := by
  constructor
  · rintro ⟨h10, hle⟩
    refine ⟨S, (Set.insert_eq_of_mem h10).symm, hle⟩
  · rintro ⟨N₁, rfl, hle⟩
    refine ⟨Set.mem_insert 10 N₁, fun x hx ↦ ?_⟩
    rcases Set.mem_insert_iff.mp hx with rfl | hx'
    · exact le_rfl
    · exact hle x hx'

/-- Ground solution to `smin(S, 10)` with `N₁ = ∅` (`main.tex:279-280`). -/
theorem smin_ten_ground : smin ({10} : Set ℤ) 10 :=
  (smin_ten_iff {10}).mpr ⟨∅, by simp, fun _ h ↦ False.elim h⟩

/-- Exact equivalence of `smin2` and `smin` on finite sets of integers (`main.tex:347-359`). -/
theorem smin2_iff_smin_of_finite {S : Set ℤ} (hfin : S.Finite) (m : ℤ) :
    smin2 S m ↔ smin S m := by
  constructor
  · rintro ⟨hm, maxVal, hsub⟩
    exact ⟨hm, fun x hx ↦ (hsub hx).1⟩
  · rintro ⟨hm, hle⟩
    refine ⟨hm, ?_⟩
    obtain ⟨maxVal, hmax⟩ := hfin.bddAbove
    exact ⟨maxVal, fun x hx ↦ ⟨hle x hx, hmax hx⟩⟩

/-- Separation on infinite sets: `0` is the minimum of `{z : ℤ | 0 ≤ z}`, yet `smin2` fails
because no integer upper bound contains all nonnegative integers. -/
theorem smin_nonneg_and_not_smin2 :
    smin {z : ℤ | 0 ≤ z} 0 ∧ ¬ smin2 {z : ℤ | 0 ≤ z} 0 := by
  refine ⟨⟨show (0 : ℤ) ≤ 0 from le_rfl, fun x hx ↦ hx⟩, ?_⟩
  rintro ⟨_, maxVal, hsub⟩
  have hmem : maxVal + 1 ∈ {z : ℤ | 0 ≤ z} := by
    have h0 : (0 : ℤ) ≤ maxVal :=
      (hsub (show (0 : ℤ) ∈ {z : ℤ | 0 ≤ z} from show (0 : ℤ) ≤ 0 from le_rfl)).2
    change (0 : ℤ) ≤ maxVal + 1
    omega
  have hle : maxVal + 1 ≤ maxVal := (hsub hmem).2
  omega

/-- Negation of `smin2` introducing an unrestricted universal quantifier (`main.tex:352-354`,
Eq. (4)). -/
theorem not_smin2_iff_forall (S : Set ℤ) (m : ℤ) :
    ¬ smin2 S m ↔ ∀ maxVal : ℤ, ¬ (m ∈ S ∧ S ⊆ Set.Icc m maxVal) := by
  unfold smin2
  constructor
  · intro h maxVal ⟨hm, hsub⟩
    exact h ⟨hm, maxVal, hsub⟩
  · rintro h ⟨hm, maxVal, hsub⟩
    exact h maxVal ⟨hm, hsub⟩

/-- Negation of `smin` via restricted existential quantification (`main.tex:360-362`, Eq. (6)):
`¬ (m ∈ S ∧ ∀ x ∈ S, m ≤ x) ↔ m ∉ S ∨ ∃ x ∈ S, x < m`. -/
theorem not_smin_iff (S : Set ℤ) (m : ℤ) :
    ¬ smin S m ↔ m ∉ S ∨ ∃ x ∈ S, x < m := by
  unfold smin
  rw [not_and_or]
  push Not
  rfl

/-- Negation of `smin2` on finite sets equals the `{log}` formula in `main.tex:356-358`
(Eq. (5)). -/
theorem not_smin2_iff_of_finite {S : Set ℤ} (hfin : S.Finite) (m : ℤ) :
    ¬ smin2 S m ↔ m ∉ S ∨ ∃ x ∈ S, x < m := by
  rw [smin2_iff_smin_of_finite hfin, not_smin_iff]

end SetMinimum

section RelationsAndFunctions

/-! ### Extensional sets, binary relations, and partial functions (`main.tex:306-330`, `449-465`) -/

variable {α β γ : Type*}

/-- Domain restriction `dres(A, R) = {(x, y) ∈ R | x ∈ A}` (`main.tex:324`). -/
def dres (A : Set α) (R : SetRel α β) : SetRel α β :=
  {p ∈ R | p.1 ∈ A}

/-- Range restriction `rres(R, B) = {(x, y) ∈ R | y ∈ B}` (`main.tex:324`, `554`). -/
def rres (R : SetRel α β) (B : Set β) : SetRel α β :=
  {p ∈ R | p.2 ∈ B}

/-- Relational overriding (`R ⊕ S` in Z, `R ⇇ S` in B, `main.tex:324`):
pairs of `R` whose first component is outside `dom(S)`, united with `S`. -/
def override (R S : SetRel α β) : SetRel α β :=
  dres S.domᶜ R ∪ S

@[simp]
theorem mem_dres {A : Set α} {R : SetRel α β} {p : α × β} :
    p ∈ dres A R ↔ p ∈ R ∧ p.1 ∈ A :=
  Iff.rfl

@[simp]
theorem mem_rres {R : SetRel α β} {B : Set β} {p : α × β} :
    p ∈ rres R B ↔ p ∈ R ∧ p.2 ∈ B :=
  Iff.rfl

@[simp]
theorem mem_override {R S : SetRel α β} {p : α × β} :
    p ∈ override R S ↔ (p ∈ R ∧ p.1 ∉ S.dom) ∨ p ∈ S :=
  Iff.rfl

/-- Domain restriction expressed purely in set relation algebra (`main.tex:324`):
`dres(A, R) = (id ∩ (A × univ)) ○ R`. -/
theorem dres_eq_id_inter_prod_comp (A : Set α) (R : SetRel α β) :
    dres A R = (SetRel.id ∩ (A ×ˢ Set.univ)) ○ R := by
  ext ⟨x, y⟩
  simp only [mem_dres, SetRel.mem_comp, Set.mem_inter_iff, SetRel.mem_id, Set.mem_prod,
    Set.mem_univ, and_true]
  constructor
  · rintro ⟨hxy, hx⟩
    exact ⟨x, ⟨rfl, hx⟩, hxy⟩
  · rintro ⟨z, ⟨rfl, hx⟩, hxy⟩
    exact ⟨hxy, hx⟩

/-- Range restriction expressed purely in set relation algebra (`main.tex:554` fn.):
`rres(R, B) = R ○ (id ∩ (univ × B))`. -/
theorem rres_eq_comp_id_inter_prod (R : SetRel α β) (B : Set β) :
    rres R B = R ○ (SetRel.id ∩ (Set.univ ×ˢ B)) := by
  ext ⟨x, y⟩
  simp only [mem_rres, SetRel.mem_comp, Set.mem_inter_iff, SetRel.mem_id, Set.mem_prod,
    Set.mem_univ, true_and]
  constructor
  · rintro ⟨hxy, hy⟩
    exact ⟨y, hxy, ⟨rfl, hy⟩⟩
  · rintro ⟨z, hxz, ⟨rfl, hz⟩⟩
    exact ⟨hxz, hz⟩

/-- Domain of range restriction: `x ∈ dom(rres(R, B))` iff `∃ y ∈ B, (x, y) ∈ R`. -/
theorem mem_dom_rres {R : SetRel α β} {B : Set β} {x : α} :
    x ∈ (rres R B).dom ↔ ∃ y ∈ B, (x, y) ∈ R := by
  simp only [SetRel.mem_dom, mem_rres]
  exact ⟨fun ⟨y, hxy, hy⟩ ↦ ⟨y, hy, hxy⟩, fun ⟨y, hy, hxy⟩ ↦ ⟨y, hxy, hy⟩⟩

/-- Domain of overriding is the union of the domains: `dom(R ⊕ S) = dom(R) ∪ dom(S)`. -/
theorem dom_override (R S : SetRel α β) : (override R S).dom = R.dom ∪ S.dom := by
  ext x
  simp only [SetRel.mem_dom, mem_override, Set.mem_union]
  constructor
  · rintro ⟨y, ⟨hxy, _⟩ | hxy⟩
    · exact Or.inl ⟨y, hxy⟩
    · exact Or.inr ⟨y, hxy⟩
  · rintro (⟨y, hxy⟩ | ⟨y, hxy⟩)
    · by_cases hx : x ∈ S.dom
      · obtain ⟨z, hxz⟩ := hx
        exact ⟨z, Or.inr hxz⟩
      · exact ⟨y, Or.inl ⟨hxy, hx⟩⟩
    · exact ⟨y, Or.inr hxy⟩

open scoped Cslib.RelationAlgebra in
/-- On homogeneous relations `SetRel α α`, Cslib's `RelationAlgebra` multiplication, unit, and
star coincide with `{log}`'s `comp`, identity, and `inv` (`main.tex:322`). -/
theorem setRel_relationAlgebra_ops (R S : SetRel α α) :
    R * S = R ○ S ∧ (1 : SetRel α α) = SetRel.id ∧ star R = R.inv :=
  ⟨SetRel.mul_eq_comp, SetRel.one_eq_id, SetRel.star_eq_inv⟩

/-- Partial-function predicate `pfun(F)` (`main.tex:326`): a binary relation `F` is single-valued.
-/
def IsPfun (F : SetRel α β) : Prop :=
  ∀ ⦃x : α⦄ ⦃y₁ y₂ : β⦄, (x, y₁) ∈ F → (x, y₂) ∈ F → y₁ = y₂

/-- Semantic characterization of `IsPfun`. -/
theorem isPfun_iff (F : SetRel α β) :
    IsPfun F ↔ ∀ ⦃x : α⦄ ⦃y₁ y₂ : β⦄, (x, y₁) ∈ F → (x, y₂) ∈ F → y₁ = y₂ :=
  Iff.rfl

/-- Every singleton relation is a partial function. -/
theorem isPfun_singleton (x : α) (y : β) : IsPfun ({(x, y)} : SetRel α β) := by
  intro a b₁ b₂ h₁ h₂
  simp only [Set.mem_singleton_iff, Prod.mk.injEq] at h₁ h₂
  exact h₁.2.trans h₂.2.symm

/-- `IsPfun F` is equivalent to being the graph `PFun.graph' f` of a Mathlib partial function
`f : α →. β`. -/
theorem isPfun_iff_exists_pfun (F : SetRel α β) :
    IsPfun F ↔ ∃ f : α →. β, f.graph' = F := by
  classical
  constructor
  · intro hF
    refine ⟨fun x ↦ ⟨∃ y, (x, y) ∈ F, fun h ↦ h.choose⟩, ?_⟩
    ext ⟨x, y⟩
    change (∃ h : ∃ y', (x, y') ∈ F, h.choose = y) ↔ (x, y) ∈ F
    constructor
    · rintro ⟨hdom, heq⟩
      rw [← heq]
      exact hdom.choose_spec
    · intro hxy
      have hdom : ∃ y', (x, y') ∈ F := ⟨y, hxy⟩
      exact ⟨hdom, hF hdom.choose_spec hxy⟩
  · rintro ⟨f, rfl⟩ x y₁ y₂ h₁ h₂
    exact Part.mem_unique h₁ h₂

/-- The empty relation is a partial function. -/
theorem isPfun_empty : IsPfun (∅ : SetRel α β) :=
  fun _ _ _ h ↦ False.elim h

/-- Overriding two partial functions produces a partial function. -/
theorem isPfun_override {R S : SetRel α β} (hR : IsPfun R) (hS : IsPfun S) :
    IsPfun (override R S) := by
  intro x y₁ y₂ h₁ h₂
  rcases h₁ with ⟨h₁R, h₁S⟩ | h₁S
  · rcases h₂ with ⟨h₂R, _⟩ | h₂S
    · exact hR h₁R h₂R
    · exact False.elim (h₁S ⟨y₂, h₂S⟩)
  · rcases h₂ with ⟨_, h₂S⟩ | h₂S
    · exact False.elim (h₂S ⟨y₁, h₁S⟩)
    · exact hS h₁S h₂S

/-- Adding a pair `(x, y)` whose first component is outside `dom(F)` preserves `IsPfun`. -/
theorem isPfun_union_singleton_of_not_mem_dom {F : SetRel α β} {x : α} {y : β}
    (hF : IsPfun F) (hx : x ∉ F.dom) : IsPfun (F ∪ {(x, y)}) := by
  intro a b₁ b₂ h₁ h₂
  rcases h₁ with h₁F | h₁eq
  · rcases h₂ with h₂F | h₂eq
    · exact hF h₁F h₂F
    · rcases Prod.mk.inj h₂eq with ⟨rfl, _⟩
      exact False.elim (hx ⟨b₁, h₁F⟩)
  · rcases Prod.mk.inj h₁eq with ⟨rfl, rfl⟩
    rcases h₂ with h₂F | h₂eq
    · exact False.elim (hx ⟨b₂, h₂F⟩)
    · exact (Prod.mk.inj h₂eq).2.symm

/-- Function application constraint `apply(F, x, y)` (`main.tex:326`): `F` is a partial function
and `(x, y) ∈ F` (equivalently `x ∈ dom(F)` with unique value `y`). -/
def applyPred (F : SetRel α β) (x : α) (y : β) : Prop :=
  IsPfun F ∧ (x, y) ∈ F

/-- Relational application constraint `applyTo(F, x, y)` (`main.tex:326`):
`{(x, x)} ○ F = {(x, y)}` for any binary relation `F`. -/
def applyTo (F : SetRel α β) (x : α) (y : β) : Prop :=
  ({(x, x)} : SetRel α α) ○ F = {(x, y)}

/-- Characterization of `applyTo` (`main.tex:326-328`): `applyTo F x y` holds iff `F` contains
`(x, y)` and no other pair with first component `x`. -/
theorem applyTo_iff (F : SetRel α β) (x : α) (y : β) :
    applyTo F x y ↔ (x, y) ∈ F ∧ ∀ z : β, (x, z) ∈ F → z = y := by
  unfold applyTo
  constructor
  · intro h
    have hmem : (x, y) ∈ ({(x, x)} : SetRel α α) ○ F := by
      rw [h]
      exact Set.mem_singleton (x, y)
    obtain ⟨w, hw, hwy⟩ := SetRel.mem_comp.mp hmem
    have hwx : w = x := (Prod.mk.inj hw).2
    subst hwx
    refine ⟨hwy, fun z hxz ↦ ?_⟩
    have hz : (w, z) ∈ ({(w, w)} : SetRel α α) ○ F :=
      SetRel.mem_comp.mpr ⟨w, Set.mem_singleton (w, w), hxz⟩
    rw [h] at hz
    exact (Prod.mk.inj (Set.mem_singleton_iff.mp hz)).2
  · rintro ⟨hxy, huniq⟩
    ext ⟨a, b⟩
    simp only [SetRel.mem_comp, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨w, ⟨rfl, rfl⟩, hwb⟩
      exact ⟨rfl, huniq b hwb⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨a, ⟨rfl, rfl⟩, hxy⟩

/-- On partial functions, `applyTo` coincides with membership `(x, y) ∈ F` and with `applyPred`
(`main.tex:326`). -/
theorem applyTo_iff_mem_of_isPfun {F : SetRel α β} (hF : IsPfun F) (x : α) (y : β) :
    applyTo F x y ↔ (x, y) ∈ F := by
  rw [applyTo_iff]
  exact ⟨And.left, fun hxy ↦ ⟨hxy, fun z hxz ↦ hF hxz hxy⟩⟩

/-- On partial functions, `applyTo` coincides with `applyPred`. -/
theorem applyTo_iff_applyPred_of_isPfun {F : SetRel α β} (hF : IsPfun F) (x : α) (y : β) :
    applyTo F x y ↔ applyPred F x y := by
  rw [applyTo_iff_mem_of_isPfun hF]
  exact ⟨fun h ↦ ⟨hF, h⟩, And.right⟩

/-- Separation between `applyTo` and `IsPfun` (`main.tex:327-328`): `applyTo F x y` can hold even
when `F` is not a partial function (because `F` is multi-valued at a different argument). -/
theorem exists_not_isPfun_applyTo :
    ∃ F : SetRel ℕ ℕ, ¬ IsPfun F ∧ applyTo F 0 0 := by
  refine ⟨{(0, 0), (1, 0), (1, 1)}, ?_, ?_⟩
  · intro hF
    have h01 : (0 : ℕ) = 1 := hF (x := 1) (y₁ := 0) (y₂ := 1) (by simp) (by simp)
    omega
  · rw [applyTo_iff]
    refine ⟨by simp, fun z hz ↦ ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hz
    rcases hz with ⟨_, rfl⟩ | ⟨h01, _⟩ | ⟨h01, _⟩
    · rfl
    · omega
    · omega

/-- Undefinedness behavior of `apply` and `applyTo` (`main.tex:455-458`): if `x ∉ dom(F)`, both
`applyPred F x y` and `applyTo F x y` are simply false (unsatisfiable) for every `y`. -/
theorem not_apply_of_not_mem_dom {F : SetRel α β} {x : α} (hx : x ∉ F.dom) (y : β) :
    ¬ applyPred F x y ∧ ¬ applyTo F x y := by
  refine ⟨fun h ↦ hx ⟨y, h.2⟩, fun h ↦ hx ⟨y, (applyTo_iff F x y).mp h |>.1⟩⟩

/-- Concrete cardinality-and-arithmetic constraint witness (`main.tex:318-319`):
`|A| = 4`, `|B| = 1`, `B ≠ ∅`, `5 = M + N`, `2 ≤ N - M`. -/
theorem size_constraint_example :
    ∃ (A B : Finset ℕ) (N M : ℕ),
      A.card = N ∧ B.card = M ∧ B ≠ ∅ ∧ 5 = M + N ∧ 2 ≤ (N : ℤ) - (M : ℤ) := by
  refine ⟨{0, 1, 2, 3}, {4}, 4, 1, by decide, by decide, by decide, by omega, by omega⟩

end RelationsAndFunctions

section IntervalsRISLetAndRQ

/-! ### Integer intervals, RIS, `Let` / one-point rule, and restricted quantifiers
(`main.tex:333-440`) -/

/-- Integer interval `int(m, n) = [m, n] ∩ ℤ` (`main.tex:335`). -/
def intInterval (m n : ℤ) : Set ℤ :=
  Set.Icc m n

/-- Restricted Intensional Set (RIS) `{x ∈ A | φ x}` (`main.tex:342`). -/
def ris {α : Type*} (A : Set α) (φ : α → Prop) : Set α :=
  {x ∈ A | φ x}

@[simp]
theorem mem_intInterval {m n x : ℤ} : x ∈ intInterval m n ↔ m ≤ x ∧ x ≤ n :=
  Iff.rfl

@[simp]
theorem mem_ris {α : Type*} {A : Set α} {φ : α → Prop} {x : α} :
    x ∈ ris A φ ↔ x ∈ A ∧ φ x :=
  Iff.rfl

/-- Every Restricted Intensional Set `{x ∈ A | φ x}` is a subset of its domain `A`, and nested
RIS comprehension composes predicates conjunctively (`main.tex:342`). -/
theorem ris_subset_and_nested {α : Type*} (A : Set α) (φ ψ : α → Prop) :
    ris A φ ⊆ A ∧ ris (ris A φ) ψ = ris A (fun x ↦ φ x ∧ ψ x) := by
  refine ⟨fun _ hx ↦ hx.1, ?_⟩
  ext x
  simp only [mem_ris, and_assoc]

/-- Concrete RIS example from `main.tex:342`: `{x ∈ {-2, -1, 0, 1} | 3 * x + 2 ≥ 0} = {0, 1}`. -/
theorem ris_linear_example :
    ris ({-2, -1, 0, 1} : Set ℤ) (fun x ↦ 3 * x + 2 ≥ 0) = {0, 1} := by
  ext x
  simp only [mem_ris, Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

/-- Concrete integer-interval constraint witness (`main.tex:338-339`):
`{5, 6} ∪ {7, 8} = int(5, 8)` with `5 ≠ 6` and `7 < 8`. -/
theorem intInterval_constraint_example :
    ∃ (X Y Z M : ℤ) (A : Set ℤ),
      ({X, Y} : Set ℤ) ∪ insert Z A = intInterval 5 M ∧ X ≠ Y ∧ 7 < M := by
  refine ⟨5, 6, 7, 8, {8}, ?_, by omega, by omega⟩
  ext k
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, mem_intInterval]
  omega

/-- Single-binding `Let` predicate (`main.tex:380-386`):
`let x be x = e in φ(x) ≜ ∃ x, x = e ∧ φ(x)`. -/
def letPred {α : Type*} (e : α) (φ : α → Prop) : Prop :=
  ∃ x : α, x = e ∧ φ x

/-- `n`-variable `Let` predicate (`main.tex:381-386`):
`let x₁,...,xₙ be x₁ = e₁,...,xₙ = eₙ in φ(x₁,...,xₙ)`. -/
def letPredN {α : Type*} {n : ℕ} (e : Fin n → α) (φ : (Fin n → α) → Prop) : Prop :=
  ∃ x : Fin n → α, (∀ i, x i = e i) ∧ φ x

/-- One-point rule for `Let` (`main.tex:381-386`): `let x be x = e in φ(x) ↔ φ(e)`. -/
theorem letPred_iff {α : Type*} (e : α) (φ : α → Prop) :
    letPred e φ ↔ φ e := by
  unfold letPred
  constructor
  · rintro ⟨x, rfl, hx⟩
    exact hx
  · intro he
    exact ⟨e, rfl, he⟩

/-- `n`-variable one-point rule for `Let` (`main.tex:381-386`). -/
theorem letPredN_iff {α : Type*} {n : ℕ} (e : Fin n → α) (φ : (Fin n → α) → Prop) :
    letPredN e φ ↔ φ e := by
  unfold letPredN
  constructor
  · rintro ⟨x, hx, hφ⟩
    have hxe : x = e := funext hx
    rwa [← hxe]
  · intro he
    exact ⟨e, fun _ ↦ rfl, he⟩

/-- Safe negation rule for `Let` (`main.tex:388-399`): negation pushes past the defining
equality binding directly onto the body `φ`. -/
theorem not_letPred_iff {α : Type*} (e : α) (φ : α → Prop) :
    ¬ letPred e φ ↔ ∃ x : α, x = e ∧ ¬ φ x := by
  rw [letPred_iff]
  constructor
  · intro h
    exact ⟨e, rfl, h⟩
  · rintro ⟨x, rfl, hx⟩
    exact hx

/-- Domain-inclusion predicate `property(R, S)` encoded with `Let` (`main.tex:370-379`). -/
def domSubsetProp {α β : Type*} (R S : SetRel α β) : Prop :=
  letPred (R.dom, S.dom) fun p ↦ p.1 ⊆ p.2

/-- Exact equivalence for negating `property(R, S)` via `Let` (`main.tex:389-397`), together with
its semantic equivalence to `¬ (dom(R) ⊆ dom(S))` and the naive universal form (`main.tex:373-375`,
Eq. (7)). -/
theorem not_domSubsetProp_iff {α β : Type*} (R S : SetRel α β) :
    (¬ domSubsetProp R S ↔ ∃ dr ds, dr = R.dom ∧ ds = S.dom ∧ ¬ dr ⊆ ds) ∧
    (¬ domSubsetProp R S ↔ ¬ R.dom ⊆ S.dom) ∧
    (¬ domSubsetProp R S ↔ ∀ dr ds, dr ≠ R.dom ∨ ds ≠ S.dom ∨ ¬ dr ⊆ ds) := by
  unfold domSubsetProp
  rw [letPred_iff]
  refine ⟨?_, Iff.rfl, ?_⟩
  · constructor
    · intro h
      exact ⟨R.dom, S.dom, rfl, rfl, h⟩
    · rintro ⟨_, _, rfl, rfl, h⟩
      exact h
  · constructor
    · intro h dr ds
      by_cases hdr : dr = R.dom
      · by_cases hds : ds = S.dom
        · subst hdr; subst hds
          exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl hds)
      · exact Or.inl hdr
    · intro h
      rcases h R.dom S.dom with hne | hne | hnsub
      · exact False.elim (hne rfl)
      · exact False.elim (hne rfl)
      · exact hnsub

/-- Nested restricted universal quantifier equivalence (`main.tex:412-419`):
quantifying over a pair of domains is equivalent to nested `foreach`. -/
theorem ruq_prod_iff_nested {α β : Type*} (R : Set α) (S : Set β) (P : α → β → Prop) :
    (∀ pq ∈ R ×ˢ S, P pq.1 pq.2) ↔ ∀ x ∈ R, ∀ y ∈ S, P x y := by
  constructor
  · intro h x hx y hy
    exact h (x, y) ⟨hx, hy⟩
  · rintro h ⟨x, y⟩ ⟨hx, hy⟩
    exact h x hx y hy

/-- Restricted existential quantifier (REQ) equivalence with nonemptiness of the corresponding
Restricted Intensional Set (`main.tex:342`, `428-434`). -/
theorem req_iff_ris_nonempty {α : Type*} (S : Set α) (P : α → Prop) :
    (∃ x ∈ S, P x) ↔ (ris S P).Nonempty :=
  Iff.rfl

/-- Negation of a restricted existential quantifier (`main.tex:436-438`, Eq. (9)):
`¬ (∃ x ∈ S, x > 0) ↔ ∀ x ∈ S, x ≤ 0`. -/
theorem not_exists_pos_iff (S : Set ℤ) :
    (¬ ∃ x ∈ S, (0 : ℤ) < x) ↔ ∀ x ∈ S, x ≤ 0 := by
  push Not
  rfl

/-- General De Morgan dualities between restricted universal (`foreach`) and restricted
existential (`exists`) quantifiers (`main.tex:361`, `437`). -/
theorem not_ruq_iff_req {α : Type*} (S : Set α) (P : α → Prop) :
    (¬ ∀ x ∈ S, P x) ↔ ∃ x ∈ S, ¬ P x := by
  push Not
  rfl

/-- Negation of a restricted existential quantifier yields a restricted universal quantifier. -/
theorem not_req_iff_ruq {α : Type*} (S : Set α) (P : α → Prop) :
    (¬ ∃ x ∈ S, P x) ↔ ∀ x ∈ S, ¬ P x := by
  push Not
  rfl

end IntervalsRISLetAndRQ

end Papers.arxiv_2505_17350
