module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clément Aubert, Jean Krivine, "Reversible
   Computations are Computations", arXiv:2510.06585, https://arxiv.org/abs/2510.06585, DOI:
   https://doi.org/10.46298/entics.16677 (ENTICS, Vol. 5, Proc. MFPS XLI, 2025). Original paper
   copyright (c) 2025-2026 C. Aubert, J. Krivine, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.Basic.Countable.Defs
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.SymmDiff
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.SetNotation

import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Set.Finite.Lemmas

/-!
# Configuration Structures, Symmetric Residuation, and Pointed Configuration Structures

This module formalizes general configuration structures, classical and symmetric residuation,
orbit equivalence, and pointed configuration structures under standard Lean axioms,
together with the concrete three-event configuration structures and orbits illustrating ternary
conflict, disjunctive causality, enabling causality, fixed points, and event orientation.

## Main declarations

* `ConfigurationStructure`: Configuration structure over events `E` (`configs : Set (Set E)`).
* `ConfigurationStructure.IsRooted`, `ConfigurationStructure.downSet`,
  `ConfigurationStructure.upSet`, `ConfigurationStructure.IsConfigLUB`,
  `ConfigurationStructure.IsConfigGLB`, `ConfigurationStructure.Compatible`,
  `ConfigurationStructure.Orthogonal`: Order-theoretic operations, compatibility, and orthogonality.
* `IsConfigEquiv`, `ConfigEquiv`: Equivalence of configuration structures via event bijections.
* `residuation`, `residuation_empty`, `residuation_residuation`,
  `residuation_residuation_of_disjoint`, `reachableResiduals`, `ResidualStep`: Classical residuation
  $x \cdot \mathbb{C}$, partial monoid action laws, and reachable-residual transitions.
* `powersetSymmDiffAddCommGroup`, `finSymmDiffSubgroup`: Abelian group $(\mathcal{P}(E), \triangle)$
  via `AsBoolRing (Set E)` and its finite-subset subgroup $\mathcal{P}_{\mathit{fin}}(E)$.
* `symmResiduation`, `symmResiduation_empty`, `symmResiduation_symmResiduation`,
  `symmResiduation_self`, `instAddActionAsBoolRingConfigurationStructure`, `sUnion_symmResiduation`:
  Symmetric residuation $x \odot \mathbb{C}$, group action laws, involution, conservative extension,
  and event-support invariance.
* `orbit`, `OrbitEquiv`: Group orbit $\mathit{Orb}(\mathbb{C})$ and equivalence $\sim_\odot$.
* `PointedConfigurationStructure`, `PointedConfigurationStructure.IsPointed`,
  `PointedConfigurationStructure.IsInitial`, `pointedSymmResiduation`,
  `instAddActionAsBoolRingPointedConfigurationStructure`, `pointedSymmResiduation_eq_iff`: Pointed
  structures $\mathbb{C}[x^\dagger]$, free action, unique return to initial structure, and
  event/configuration polarity.
* `ThreeEvent`, `exConf0`, `exConf1`, `exConf2`, `exConf3`, `exFixedPointConf`, `exPointedFixed`:
  Concrete three-event configuration structures verifying the paper's examples and orbit diagrams.

## Source correspondence

* `\label{sec:conf-structures}`, `\label{def:configuration-structure}`: `ConfigurationStructure`,
  `ConfigurationStructure.IsRooted`, `ConfigurationStructure.downSet`,
  `ConfigurationStructure.upSet`, `ConfigurationStructure.IsConfigLUB`,
  `ConfigurationStructure.IsConfigGLB`, `ConfigurationStructure.Compatible`, `IsConfigEquiv`,
  `ConfigEquiv`.
* `\label{ex:configuration-structures}` (`figures/three-ex.tex`): `ThreeEvent`, `exConf0`,
  `exConf1`, `exConf2`, `compatible_ab_exConf0`, `compatible_bc_exConf0`,
  `compatible_ac_exConf0`, `not_exists_isConfigLUB_abc_exConf0`.
* `\label{def:residuation}`, `\label{prop:monoid-action}`: `residuation`, `residuation_empty`,
  `residuation_residuation`, `residuation_residuation_of_disjoint`, `residuation_monoid_action`,
  `reachableResiduals`, `ResidualStep`, `ResidualStep.comp`.
* `\label{ex:residuation}` (`figures/after-b.tex`): `exConf0AfterB`, `exConf1AfterB`,
  `exConf2AfterB`, `residuation_b_exConf0`, `residuation_b_exConf1`, `residuation_b_exConf2`.
* `\label{sec:group-action}`, `\label{prop:abelian}`: `powersetSymmDiffAddCommGroup`,
  `powerset_symmDiff_involution`, `finSymmDiffSubgroup` (on `AsBoolRing (Set E)`).
* `\label{def:sym-residuation}`, `\label{prop:gp-act}`: `symmResiduation`, `symmResiduation_empty`,
  `symmResiduation_symmResiduation`, `symmResiduation_self`,
  `instAddActionAsBoolRingConfigurationStructure`, `symmDiff_mem_of_mem_symmResiduation`,
  `sUnion_symmResiduation`, `mem_symmResiduation_of_mem_residuation`, `orbit`, `OrbitEquiv`.
* `\label{ex:orbit}` (`figures/orbit4.tex`), `\label{ex:fixed-point}` (`figures/fixed-point.tex`):
  `exConf3`, `symmResiduation_c_exConf0`, `symmResiduation_b_exConf0`,
  `symmResiduation_a_exConf3`, `symmResiduation_abc_exConf2`, `symmResiduation_ab_exConf1`,
  `symmResiduation_bc_exConf2`, `orbitEquiv_exConf0_exConf1`, `orbitEquiv_exConf1_exConf2`,
  `exFixedPointConf`, `symmResiduation_b_exFixedPointConf`.
* `\label{sec:pointed}`, `\label{ex:pointed-structure}`
  (`figures/ex-polarized.tex`): `PointedConfigurationStructure`,
  `PointedConfigurationStructure.IsPointed`, `PointedConfigurationStructure.IsInitial`,
  `pointedSymmResiduation`, `instAddActionAsBoolRingPointedConfigurationStructure`,
  `pointedSymmResiduation_eq_iff`, `isInitial_pointedSymmResiduation_iff`,
  `PointedConfigurationStructure.IsNegativeEvent`, `PointedConfigurationStructure.IsPositiveEvent`,
  `PointedConfigurationStructure.IsBackwardConfig`, `PointedConfigurationStructure.IsForwardConfig`,
  `PointedConfigurationStructure.finite_of_isBackwardConfig`, `exPointedFixed`,
  `pointedSymmResiduation_b_exPointedFixed_ne`.
-/

@[expose] public section

open scoped symmDiff

namespace Papers.arxiv_2510_06585

/-! ### Configuration structures and inclusion order -/

/-- A configuration structure over an event type `E` is specified by its set of configurations
`configs : Set (Set E)`. -/
@[ext]
structure ConfigurationStructure (E : Type*) where
  /-- The admissible configurations, each represented as a set of events. -/
  configs : Set (Set E)

namespace ConfigurationStructure

variable {E : Type*}

/-- Direct membership notation `x ∈ C` for configurations `x ∈ C.configs`. -/
instance : Membership (Set E) (ConfigurationStructure E) where
  mem C x := x ∈ C.configs

/-- Membership in a configuration structure unfolds to membership in `configs`. -/
theorem mem_def {C : ConfigurationStructure E} {x : Set E} : x ∈ C ↔ x ∈ C.configs := Iff.rfl

@[simp, grind =] theorem mem_configs_iff {C : ConfigurationStructure E} {x : Set E} :
    x ∈ C.configs ↔ x ∈ C := Iff.rfl

@[simp, grind =] theorem mem_mk {X : Set (Set E)} {x : Set E} :
    x ∈ (⟨X⟩ : ConfigurationStructure E) ↔ x ∈ X := Iff.rfl

/-- Two configuration structures are equal if and only if they have the same configurations. -/
theorem ext_iff_mem {C C' : ConfigurationStructure E} : C = C' ↔ ∀ x, x ∈ C ↔ x ∈ C' := by
  rw [ConfigurationStructure.ext_iff, Set.ext_iff]; rfl

/-- A configuration structure is rooted when the empty configuration belongs to it. -/
def IsRooted (C : ConfigurationStructure E) : Prop := ∅ ∈ C
theorem isRooted_def {C : ConfigurationStructure E} : C.IsRooted = (∅ ∈ C) := rfl
@[simp, grind =] theorem isRooted_iff {C : ConfigurationStructure E} : C.IsRooted ↔ ∅ ∈ C := Iff.rfl

/-- The downward closure ${\downarrow}_{\mathbb{C}} Y$ of `Y` inside `C`. -/
def downSet (C : ConfigurationStructure E) (Y : Set (Set E)) : Set (Set E) :=
  {x ∈ C | ∃ y ∈ Y, x ⊆ y}

theorem downSet_def (C : ConfigurationStructure E) (Y : Set (Set E)) :
    C.downSet Y = {x ∈ C | ∃ y ∈ Y, x ⊆ y} := rfl

@[simp, grind =] theorem mem_downSet_iff {C : ConfigurationStructure E} {Y : Set (Set E)}
    {x : Set E} : x ∈ C.downSet Y ↔ x ∈ C ∧ ∃ y ∈ Y, x ⊆ y := Iff.rfl

/-- The upward closure ${\uparrow}^{\mathbb{C}} Y$ of `Y` inside `C`. -/
def upSet (C : ConfigurationStructure E) (Y : Set (Set E)) : Set (Set E) :=
  {x ∈ C | ∃ y ∈ Y, y ⊆ x}

theorem upSet_def (C : ConfigurationStructure E) (Y : Set (Set E)) :
    C.upSet Y = {x ∈ C | ∃ y ∈ Y, y ⊆ x} := rfl

@[simp, grind =] theorem mem_upSet_iff {C : ConfigurationStructure E} {Y : Set (Set E)}
    {x : Set E} : x ∈ C.upSet Y ↔ x ∈ C ∧ ∃ y ∈ Y, y ⊆ x := Iff.rfl

@[grind =] theorem mem_downSet_singleton_iff {C : ConfigurationStructure E} {y x : Set E} :
    x ∈ C.downSet {y} ↔ x ∈ C ∧ x ⊆ y := by simp

@[grind =] theorem mem_upSet_singleton_iff {C : ConfigurationStructure E} {y x : Set E} :
    x ∈ C.upSet {y} ↔ x ∈ C ∧ y ⊆ x := by simp

/-- Predicate stating that `x` is the least upper bound $\bigsqcup^{\mathbb{C}} Y$ of `Y` in `C`. -/
def IsConfigLUB (C : ConfigurationStructure E) (Y : Set (Set E)) (x : Set E) : Prop :=
  x ∈ C ∧ (∀ y ∈ Y, y ⊆ x) ∧ ∀ z ∈ C, (∀ y ∈ Y, y ⊆ z) → x ⊆ z

theorem isConfigLUB_def {C : ConfigurationStructure E} {Y : Set (Set E)} {x : Set E} :
    C.IsConfigLUB Y x = (x ∈ C ∧ (∀ y ∈ Y, y ⊆ x) ∧ ∀ z ∈ C, (∀ y ∈ Y, y ⊆ z) → x ⊆ z) := rfl

@[simp, grind =] theorem isConfigLUB_iff {C : ConfigurationStructure E} {Y : Set (Set E)}
    {x : Set E} :
    C.IsConfigLUB Y x ↔ x ∈ C ∧ (∀ y ∈ Y, y ⊆ x) ∧ ∀ z ∈ C, (∀ y ∈ Y, y ⊆ z) → x ⊆ z := Iff.rfl

/-- Least upper bounds of configurations in `C` are unique when they exist. -/
theorem IsConfigLUB.unique {C : ConfigurationStructure E} {Y : Set (Set E)} {x x' : Set E}
    (hx : C.IsConfigLUB Y x) (hx' : C.IsConfigLUB Y x') : x = x' :=
  Set.Subset.antisymm (hx.2.2 x' hx'.1 hx'.2.1) (hx'.2.2 x hx.1 hx.2.1)

/-- Bridge connecting `IsConfigLUB` on `C` with `IsLUB` on the subtype `C.configs`. -/
theorem isConfigLUB_image_val_iff {C : ConfigurationStructure E} {Y' : Set C.configs}
    {x : C.configs} : C.IsConfigLUB (Subtype.val '' Y') x.1 ↔ IsLUB Y' x := by
  refine ⟨fun ⟨_, hub, hlub⟩ => ⟨fun y hy => hub y.1 ⟨y, hy, rfl⟩,
    fun z hz => hlub z.1 z.2 (by rintro _ ⟨y, hy, rfl⟩; exact hz hy)⟩,
    fun ⟨hub, hlub⟩ => ⟨x.2, by rintro _ ⟨y, hy, rfl⟩; exact hub hy,
      fun z hz hzy => hlub (a := ⟨z, hz⟩) fun y hy => hzy y.1 ⟨y, hy, rfl⟩⟩⟩

/-- Predicate stating that `x` is the greatest lower bound $\bigsqcap_{\mathbb{C}} Y$ of `Y`
in `C`. -/
def IsConfigGLB (C : ConfigurationStructure E) (Y : Set (Set E)) (x : Set E) : Prop :=
  x ∈ C ∧ (∀ y ∈ Y, x ⊆ y) ∧ ∀ z ∈ C, (∀ y ∈ Y, z ⊆ y) → z ⊆ x

theorem isConfigGLB_def {C : ConfigurationStructure E} {Y : Set (Set E)} {x : Set E} :
    C.IsConfigGLB Y x = (x ∈ C ∧ (∀ y ∈ Y, x ⊆ y) ∧ ∀ z ∈ C, (∀ y ∈ Y, z ⊆ y) → z ⊆ x) := rfl

@[simp, grind =] theorem isConfigGLB_iff {C : ConfigurationStructure E} {Y : Set (Set E)}
    {x : Set E} :
    C.IsConfigGLB Y x ↔ x ∈ C ∧ (∀ y ∈ Y, x ⊆ y) ∧ ∀ z ∈ C, (∀ y ∈ Y, z ⊆ y) → z ⊆ x := Iff.rfl

/-- Greatest lower bounds of configurations in `C` are unique when they exist. -/
theorem IsConfigGLB.unique {C : ConfigurationStructure E} {Y : Set (Set E)} {x x' : Set E}
    (hx : C.IsConfigGLB Y x) (hx' : C.IsConfigGLB Y x') : x = x' :=
  Set.Subset.antisymm (hx'.2.2 x hx.1 hx.2.1) (hx.2.2 x' hx'.1 hx'.2.1)

/-- Bridge connecting `IsConfigGLB` on `C` with `IsGLB` on the subtype `C.configs`. -/
theorem isConfigGLB_image_val_iff {C : ConfigurationStructure E} {Y' : Set C.configs}
    {x : C.configs} : C.IsConfigGLB (Subtype.val '' Y') x.1 ↔ IsGLB Y' x := by
  refine ⟨fun ⟨_, hlb, hglb⟩ => ⟨fun y hy => hlb y.1 ⟨y, hy, rfl⟩,
    fun z hz => hglb z.1 z.2 (by rintro _ ⟨y, hy, rfl⟩; exact hz hy)⟩,
    fun ⟨hlb, hglb⟩ => ⟨x.2, by rintro _ ⟨y, hy, rfl⟩; exact hlb hy,
      fun z hz hzy => hglb (a := ⟨z, hz⟩) fun y hy => hzy y.1 ⟨y, hy, rfl⟩⟩⟩

/-- Two configurations `x` and `y` are compatible in `C` ($x \frown_{\mathbb{C}} y$) when `{x, y}`
admits a least upper bound in `C`. -/
def Compatible (C : ConfigurationStructure E) (x y : Set E) : Prop := ∃ z, C.IsConfigLUB {x, y} z
theorem compatible_def {C : ConfigurationStructure E} {x y : Set E} :
    C.Compatible x y = ∃ z, C.IsConfigLUB {x, y} z := rfl
@[simp, grind =] theorem compatible_iff {C : ConfigurationStructure E} {x y : Set E} :
    C.Compatible x y ↔ ∃ z, C.IsConfigLUB {x, y} z := Iff.rfl

/-- Compatibility of configurations is symmetric. -/
theorem Compatible.symm {C : ConfigurationStructure E} {x y : Set E} (h : C.Compatible x y) :
    C.Compatible y x := let ⟨z, hz⟩ := h; ⟨z, by rwa [Set.pair_comm]⟩

theorem compatible_comm {C : ConfigurationStructure E} {x y : Set E} :
    C.Compatible x y ↔ C.Compatible y x := ⟨Compatible.symm, Compatible.symm⟩

/-- Every configuration in `C` is compatible with itself. -/
theorem compatible_refl {C : ConfigurationStructure E} {x : Set E} (hx : x ∈ C) :
    C.Compatible x x :=
  ⟨x, hx, by rintro y (rfl | rfl) <;> exact Set.Subset.rfl, fun _ _ hz => hz x (Or.inl rfl)⟩

/-- When `x ∪ y` belongs to `C`, it is the least upper bound of `{x, y}` in `C`. -/
theorem isConfigLUB_pair_of_union_mem {C : ConfigurationStructure E} {x y : Set E}
    (hxy : x ∪ y ∈ C) : C.IsConfigLUB {x, y} (x ∪ y) := by
  refine ⟨hxy, ?_, fun z _ hz => Set.union_subset (hz x (Or.inl rfl)) (hz y (Or.inr rfl))⟩
  rintro w (rfl | rfl); exacts [Set.subset_union_left, Set.subset_union_right]

/-- Membership of `x ∪ y` in `C` suffices for compatibility of `x` and `y`. -/
theorem compatible_of_union_mem {C : ConfigurationStructure E} {x y : Set E} (hxy : x ∪ y ∈ C) :
    C.Compatible x y := ⟨x ∪ y, isConfigLUB_pair_of_union_mem hxy⟩

/-- Any compatible pair of configurations admits an upper bound in `C`. -/
theorem Compatible.exists_mem_superset {C : ConfigurationStructure E} {x y : Set E}
    (h : C.Compatible x y) : ∃ z ∈ C, x ⊆ z ∧ y ⊆ z :=
  let ⟨z, hzC, hsub, _⟩ := h; ⟨z, hzC, hsub x (Or.inl rfl), hsub y (Or.inr rfl)⟩

/-- Two configurations `x` and `y` are orthogonal in `C` ($x \perp_{\mathbb{C}} y$) when they are
compatible in `C` and incomparable under inclusion. -/
def Orthogonal (C : ConfigurationStructure E) (x y : Set E) : Prop :=
  C.Compatible x y ∧ ¬ x ⊆ y ∧ ¬ y ⊆ x
theorem orthogonal_def {C : ConfigurationStructure E} {x y : Set E} :
    C.Orthogonal x y = (C.Compatible x y ∧ ¬ x ⊆ y ∧ ¬ y ⊆ x) := rfl
@[simp, grind =] theorem orthogonal_iff {C : ConfigurationStructure E} {x y : Set E} :
    C.Orthogonal x y ↔ C.Compatible x y ∧ ¬ x ⊆ y ∧ ¬ y ⊆ x := Iff.rfl

theorem Orthogonal.symm {C : ConfigurationStructure E} {x y : Set E} (h : C.Orthogonal x y) :
    C.Orthogonal y x := ⟨h.1.symm, h.2.2, h.2.1⟩

end ConfigurationStructure

/-! ### Equivalence of configuration structures -/

/-- An event bijection `φ : E ≃ E'` equates configuration structures `C` and `C'` when a subset `x`
is a configuration of `C` if and only if its image `φ '' x` is a configuration of `C'`. -/
def IsConfigEquiv {E E' : Type*} (φ : E ≃ E') (C : ConfigurationStructure E)
    (C' : ConfigurationStructure E') : Prop := ∀ x : Set E, x ∈ C ↔ φ '' x ∈ C'

theorem isConfigEquiv_def {E E' : Type*} {φ : E ≃ E'} {C : ConfigurationStructure E}
    {C' : ConfigurationStructure E'} : IsConfigEquiv φ C C' = ∀ x : Set E, x ∈ C ↔ φ '' x ∈ C' :=
  rfl

@[simp, grind =]
theorem isConfigEquiv_iff {E E' : Type*} {φ : E ≃ E'} {C : ConfigurationStructure E}
    {C' : ConfigurationStructure E'} : IsConfigEquiv φ C C' ↔ ∀ x : Set E, x ∈ C ↔ φ '' x ∈ C' :=
  Iff.rfl

/-- Two configuration structures are equivalent if some bijection on events equates their
configurations (and automatically preserves configuration inclusion). -/
def ConfigEquiv {E E' : Type*} (C : ConfigurationStructure E)
    (C' : ConfigurationStructure E') : Prop := ∃ φ : E ≃ E', IsConfigEquiv φ C C'

theorem configEquiv_def {E E' : Type*} {C : ConfigurationStructure E}
    {C' : ConfigurationStructure E'} : ConfigEquiv C C' = ∃ φ : E ≃ E', IsConfigEquiv φ C C' := rfl

@[simp, grind =]
theorem configEquiv_iff {E E' : Type*} {C : ConfigurationStructure E}
    {C' : ConfigurationStructure E'} : ConfigEquiv C C' ↔ ∃ φ : E ≃ E', IsConfigEquiv φ C C' :=
  Iff.rfl

/-- Any event bijection preserves and reflects inclusion of configurations. -/
theorem IsConfigEquiv.image_subset_iff {E E' : Type*} {φ : E ≃ E'} {x y : Set E} :
    φ '' x ⊆ φ '' y ↔ x ⊆ y := Set.image_subset_image_iff φ.injective

theorem IsConfigEquiv.refl {E : Type*} (C : ConfigurationStructure E) :
    IsConfigEquiv (Equiv.refl E) C C := fun x => by simp

theorem IsConfigEquiv.symm {E E' : Type*} {φ : E ≃ E'} {C : ConfigurationStructure E}
    {C' : ConfigurationStructure E'} (h : IsConfigEquiv φ C C') :
    IsConfigEquiv φ.symm C' C := fun y => by rw [h (φ.symm '' y), Equiv.image_symm_image]

theorem IsConfigEquiv.trans {E E' E'' : Type*} {φ : E ≃ E'} {ψ : E' ≃ E''}
    {C : ConfigurationStructure E} {C' : ConfigurationStructure E'}
    {C'' : ConfigurationStructure E''} (h₁ : IsConfigEquiv φ C C') (h₂ : IsConfigEquiv ψ C' C'') :
    IsConfigEquiv (φ.trans ψ) C C'' := fun x => by
  rw [h₁ x, h₂ (φ '' x), Set.image_image]; rfl

/-- Event-bijection equivalence preserves rootedness. -/
theorem IsConfigEquiv.isRooted_iff {E E' : Type*} {φ : E ≃ E'} {C : ConfigurationStructure E}
    {C' : ConfigurationStructure E'} (h : IsConfigEquiv φ C C') :
    C.IsRooted ↔ C'.IsRooted := by simpa [ConfigurationStructure.IsRooted] using h ∅

/-- Event-bijection equivalence preserves least upper bounds of configuration families. -/
theorem IsConfigEquiv.isConfigLUB_iff {E E' : Type*} {φ : E ≃ E'} {C : ConfigurationStructure E}
    {C' : ConfigurationStructure E'} (h : IsConfigEquiv φ C C') {Y : Set (Set E)} {x : Set E} :
    C.IsConfigLUB Y x ↔ C'.IsConfigLUB ((Set.image φ) '' Y) (φ '' x) := by
  constructor
  · rintro ⟨hx, hub, hlub⟩
    refine ⟨(h x).mp hx, by rintro _ ⟨y, hy, rfl⟩; exact Set.image_mono (hub y hy), ?_⟩
    intro z' hz' hzy
    have hsub : x ⊆ φ.symm '' z' := hlub (φ.symm '' z') ((h.symm z').mp hz') fun y hy => by
      simpa [Equiv.symm_image_image] using Set.image_mono (f := φ.symm) (hzy (φ '' y) ⟨y, hy, rfl⟩)
    simpa [Equiv.image_symm_image] using Set.image_mono (f := φ) hsub
  · rintro ⟨hx', hub', hlub'⟩
    refine ⟨(h x).mpr hx', fun y hy =>
      (Set.image_subset_image_iff φ.injective).mp (hub' (φ '' y) ⟨y, hy, rfl⟩), ?_⟩
    intro z hz hzy
    refine (Set.image_subset_image_iff φ.injective).mp (hlub' (φ '' z) ((h z).mp hz) ?_)
    rintro _ ⟨y, hy, rfl⟩; exact Set.image_mono (hzy y hy)

/-- Event-bijection equivalence preserves compatibility of configurations. -/
theorem IsConfigEquiv.compatible_iff {E E' : Type*} {φ : E ≃ E'} {C : ConfigurationStructure E}
    {C' : ConfigurationStructure E'} (h : IsConfigEquiv φ C C') {x y : Set E} :
    C.Compatible x y ↔ C'.Compatible (φ '' x) (φ '' y) :=
  ⟨fun ⟨z, hz⟩ => ⟨φ '' z, by simpa [Set.image_pair] using (h.isConfigLUB_iff (Y := {x, y})).mp hz⟩,
    fun ⟨z', hz'⟩ => ⟨φ.symm '' z', by
      simpa [Set.image_pair, Equiv.symm_image_image] using
        (h.symm.isConfigLUB_iff (Y := {φ '' x, φ '' y})).mp hz'⟩⟩

theorem ConfigEquiv.refl {E : Type*} (C : ConfigurationStructure E) : ConfigEquiv C C :=
  ⟨Equiv.refl E, IsConfigEquiv.refl C⟩

theorem ConfigEquiv.symm {E E' : Type*} {C : ConfigurationStructure E}
    {C' : ConfigurationStructure E'} (h : ConfigEquiv C C') : ConfigEquiv C' C :=
  let ⟨φ, hφ⟩ := h; ⟨φ.symm, hφ.symm⟩

theorem ConfigEquiv.trans {E E' E'' : Type*} {C : ConfigurationStructure E}
    {C' : ConfigurationStructure E'} {C'' : ConfigurationStructure E''}
    (h₁ : ConfigEquiv C C') (h₂ : ConfigEquiv C' C'') : ConfigEquiv C C'' :=
  let ⟨φ, hφ⟩ := h₁; let ⟨ψ, hψ⟩ := h₂; ⟨φ.trans ψ, hφ.trans hψ⟩

/-! ### Classical residuation and reachable residuals -/

/-- Classical residual $x \cdot \mathbb{C}$ of a configuration structure `C` after `x`, consisting
of differences `y \ x` for configurations `y` in ${\uparrow}^{\mathbb{C}} \{x\}$. -/
def residuation {E : Type*} (x : Set E) (C : ConfigurationStructure E) : ConfigurationStructure E :=
  ⟨{z | ∃ y ∈ C.upSet {x}, z = y \ x}⟩

theorem residuation_def {E : Type*} (x : Set E) (C : ConfigurationStructure E) :
    residuation x C = ⟨{z | ∃ y ∈ C.upSet {x}, z = y \ x}⟩ := rfl

@[simp, grind =]
theorem mem_residuation_iff {E : Type*} {x z : Set E} {C : ConfigurationStructure E} :
    z ∈ residuation x C ↔ ∃ y ∈ C, x ⊆ y ∧ z = y \ x := by simp [residuation, and_assoc]

/-- Every configuration in `residuation x C` is disjoint from `x`. -/
theorem disjoint_of_mem_residuation {E : Type*} {x z : Set E} {C : ConfigurationStructure E}
    (hz : z ∈ residuation x C) : Disjoint z x := by
  rcases mem_residuation_iff.mp hz with ⟨_, _, _, rfl⟩; exact Set.disjoint_sdiff_left

/-- Alternative characterization of membership in `residuation x C`: `z` is disjoint from `x` and
`z ∪ x ∈ C`. -/
theorem mem_residuation_iff_disjoint_and_union_mem {E : Type*} {x z : Set E}
    {C : ConfigurationStructure E} : z ∈ residuation x C ↔ Disjoint z x ∧ z ∪ x ∈ C := by
  constructor
  · intro hz; rcases mem_residuation_iff.mp hz with ⟨y, hyC, hxy, rfl⟩
    exact ⟨Set.disjoint_sdiff_left, by rwa [Set.sdiff_union_of_subset hxy]⟩
  · rintro ⟨hdisj, hzx⟩
    exact mem_residuation_iff.mpr ⟨z ∪ x, hzx, Set.subset_union_right,
      (Set.union_sdiff_right.trans hdisj.sdiff_eq_left).symm⟩

/-- If `x ∈ C`, then the residual `residuation x C` is rooted. -/
theorem isRooted_residuation {E : Type*} {x : Set E} {C : ConfigurationStructure E} (hx : x ∈ C) :
    (residuation x C).IsRooted :=
  mem_residuation_iff.mpr ⟨x, hx, Set.Subset.rfl, Set.sdiff_self.symm⟩

@[grind =]
theorem isRooted_residuation_iff {E : Type*} {x : Set E} {C : ConfigurationStructure E} :
    (residuation x C).IsRooted ↔ x ∈ C := by
  rw [ConfigurationStructure.isRooted_iff, mem_residuation_iff_disjoint_and_union_mem]; simp

/-- If `x` is a configuration in `residuation y C`, then `x ∪ y` is a configuration in `C`. -/
theorem union_mem_of_mem_residuation {E : Type*} {x y : Set E} {C : ConfigurationStructure E}
    (hx : x ∈ residuation y C) : x ∪ y ∈ C := (mem_residuation_iff_disjoint_and_union_mem.mp hx).2

/-- Residuating by the empty set acts as the identity on configuration structures. -/
@[simp, grind =]
theorem residuation_empty {E : Type*} (C : ConfigurationStructure E) : residuation ∅ C = C := by
  ext z; simp

/-- Whenever `x` and `y` are disjoint sets of events, iterated classical residuation composes via
set union: $x \cdot (y \cdot \mathbb{C}) = (x \cup y) \cdot \mathbb{C}$. -/
theorem residuation_residuation_of_disjoint {E : Type*} {x y : Set E} (hxy : Disjoint x y)
    (C : ConfigurationStructure E) : residuation x (residuation y C) = residuation (x ∪ y) C := by
  ext z
  simp only [ConfigurationStructure.mem_configs_iff, mem_residuation_iff_disjoint_and_union_mem]
  exact ⟨fun ⟨h₁, h₂, hz⟩ => ⟨Disjoint.union_right h₁ (h₂.mono_left Set.subset_union_left),
      by rwa [Set.union_assoc] at hz⟩,
    fun ⟨hd, hz⟩ => ⟨hd.mono_right Set.subset_union_left,
      Disjoint.union_left (hd.mono_right Set.subset_union_right) hxy,
      by rwa [← Set.union_assoc] at hz⟩⟩

/-- Partial monoid action law for classical residuation: whenever `x ∈ residuation y C`,
`residuation x (residuation y C) = residuation (x ∪ y) C`. -/
theorem residuation_residuation {E : Type*} {x y : Set E} {C : ConfigurationStructure E}
    (hx : x ∈ residuation y C) : residuation x (residuation y C) = residuation (x ∪ y) C :=
  residuation_residuation_of_disjoint (disjoint_of_mem_residuation hx) C

/-- Bundled partial monoid action statement: if `y ∈ C` and `x ∈ residuation y C`, then
`residuation y C` is rooted, `x ∪ y ∈ C`, and
`residuation x (residuation y C) = residuation (x ∪ y) C`. -/
theorem residuation_monoid_action {E : Type*} {x y : Set E} {C : ConfigurationStructure E}
    (hy : y ∈ C) (hx : x ∈ residuation y C) :
    (residuation y C).IsRooted ∧ x ∪ y ∈ C ∧
      residuation x (residuation y C) = residuation (x ∪ y) C :=
  ⟨isRooted_residuation hy, union_mem_of_mem_residuation hx, residuation_residuation hx⟩

/-- The set $\mathcal{R}(\mathbb{C})$ of reachable residuals of `C`. -/
def reachableResiduals {E : Type*} (C : ConfigurationStructure E) :
    Set (ConfigurationStructure E) := {C' | ∃ x ∈ C, C' = residuation x C}

theorem reachableResiduals_def {E : Type*} (C : ConfigurationStructure E) :
    reachableResiduals C = {C' | ∃ x ∈ C, C' = residuation x C} := rfl

@[simp, grind =]
theorem mem_reachableResiduals_iff {E : Type*} {C C' : ConfigurationStructure E} :
    C' ∈ reachableResiduals C ↔ ∃ x ∈ C, C' = residuation x C := Iff.rfl

/-- Any rooted configuration structure belongs to its own set of reachable residuals. -/
theorem self_mem_reachableResiduals {E : Type*} {C : ConfigurationStructure E}
    (hroot : C.IsRooted) : C ∈ reachableResiduals C := ⟨∅, hroot, (residuation_empty C).symm⟩

/-- Labelled transition relation $\mathbb{C} \to_x \mathbb{C}'$ induced by classical residuation. -/
def ResidualStep {E : Type*} (C : ConfigurationStructure E) (x : Set E)
    (C' : ConfigurationStructure E) : Prop := x ∈ C ∧ C' = residuation x C

theorem residualStep_def {E : Type*} {C : ConfigurationStructure E} {x : Set E}
    {C' : ConfigurationStructure E} : ResidualStep C x C' = (x ∈ C ∧ C' = residuation x C) := rfl

@[simp, grind =]
theorem residualStep_iff {E : Type*} {C : ConfigurationStructure E} {x : Set E}
    {C' : ConfigurationStructure E} : ResidualStep C x C' ↔ x ∈ C ∧ C' = residuation x C := Iff.rfl

/-- Composition closure of the labelled transition relation induced by classical residuation. -/
theorem ResidualStep.comp {E : Type*} {C C₁ C₂ : ConfigurationStructure E} {x y : Set E}
    (h₁ : ResidualStep C y C₁) (h₂ : ResidualStep C₁ x C₂) : ResidualStep C (x ∪ y) C₂ := by
  rcases h₁ with ⟨_, rfl⟩; rcases h₂ with ⟨hx, rfl⟩
  exact ⟨union_mem_of_mem_residuation hx, residuation_residuation hx⟩

/-- Reachable residuals are closed under `ResidualStep` transitions. -/
theorem mem_reachableResiduals_of_residualStep {E : Type*} {C₀ C C' : ConfigurationStructure E}
    {x : Set E} (hC : C ∈ reachableResiduals C₀) (hstep : ResidualStep C x C') :
    C' ∈ reachableResiduals C₀ := by
  rcases hC with ⟨y, hy, rfl⟩; have hcomp := ResidualStep.comp ⟨hy, rfl⟩ hstep
  exact ⟨x ∪ y, hcomp.1, hcomp.2⟩

/-! ### Symmetric difference group and symmetric residuation -/

/-- Every power set $(\mathcal{P}(E), \triangle)$ forms an abelian group under symmetric
difference, realized on Mathlib's canonical Boolean-ring type synonym `AsBoolRing (Set E)`. -/
abbrev powersetSymmDiffAddCommGroup (E : Type*) : AddCommGroup (AsBoolRing (Set E)) :=
  inferInstance

/-- In the symmetric-difference abelian group `AsBoolRing (Set E)`, addition is symmetric
difference, zero is the empty set, and every element is its own additive inverse. -/
theorem powerset_symmDiff_involution {E : Type*} (a b : AsBoolRing (Set E)) :
    ofBoolRing (0 : AsBoolRing (Set E)) = ∅ ∧
    ofBoolRing (a + b) = ofBoolRing a ∆ ofBoolRing b ∧
    -a = a ∧ a + a = 0 :=
  ⟨rfl, rfl, rfl, ofBoolRing.injective (symmDiff_self (ofBoolRing a))⟩

/-- The additive subgroup $\mathcal{P}_{\mathit{fin}}(E) \le (\mathcal{P}(E), \triangle)$ of
finite subsets of `E` under symmetric difference. -/
def finSymmDiffSubgroup (E : Type*) : AddSubgroup (AsBoolRing (Set E)) where
  carrier := {a : AsBoolRing (Set E) | (ofBoolRing a).Finite}
  zero_mem' := Set.finite_empty
  add_mem' ha hb := (ha.union hb).subset Set.symmDiff_subset_union
  neg_mem' ha := ha

@[simp, grind =]
theorem mem_finSymmDiffSubgroup_iff {E : Type*} {a : AsBoolRing (Set E)} :
    a ∈ finSymmDiffSubgroup E ↔ (ofBoolRing a).Finite := Iff.rfl

/-- Symmetric residual $x \odot \mathbb{C}$ of a configuration structure `C` after `x`, obtained by
taking symmetric differences `y ∆ x` with all configurations `y ∈ C`. -/
def symmResiduation {E : Type*} (x : Set E) (C : ConfigurationStructure E) :
    ConfigurationStructure E := ⟨{z | ∃ y ∈ C, z = y ∆ x}⟩

theorem symmResiduation_def {E : Type*} (x : Set E) (C : ConfigurationStructure E) :
    symmResiduation x C = ⟨{z | ∃ y ∈ C, z = y ∆ x}⟩ := rfl

/-- Existential characterization of membership in `symmResiduation x C`. -/
theorem mem_symmResiduation_iff_exists {E : Type*} {x z : Set E} {C : ConfigurationStructure E} :
    z ∈ symmResiduation x C ↔ ∃ y ∈ C, z = y ∆ x := Iff.rfl

@[simp, grind =]
theorem mem_symmResiduation_iff {E : Type*} {x z : Set E} {C : ConfigurationStructure E} :
    z ∈ symmResiduation x C ↔ z ∆ x ∈ C :=
  ⟨by rintro ⟨y, hy, rfl⟩; simpa [symmDiff_assoc] using hy,
    fun hzx => ⟨z ∆ x, hzx, (symmDiff_symmDiff_cancel_right x z).symm⟩⟩

/-- Symmetric residuation by the empty set is the identity. -/
@[simp, grind =]
theorem symmResiduation_empty {E : Type*} (C : ConfigurationStructure E) :
    symmResiduation ∅ C = C := by
  ext z; have h : z ∆ (∅ : Set E) = z := symmDiff_bot z; simp [h]

/-- Symmetric residuation satisfies the group action law
$x \odot (y \odot \mathbb{C}) = (x \triangle y) \odot \mathbb{C}$. -/
theorem symmResiduation_symmResiduation {E : Type*} (x y : Set E) (C : ConfigurationStructure E) :
    symmResiduation x (symmResiduation y C) = symmResiduation (x ∆ y) C := by
  ext z; simp [symmDiff_assoc]

/-- Symmetric residuation by any set `x` is an involution. -/
@[simp, grind =]
theorem symmResiduation_self {E : Type*} (x : Set E) (C : ConfigurationStructure E) :
    symmResiduation x (symmResiduation x C) = C := by
  have h : x ∆ x = ∅ := symmDiff_self x
  rw [symmResiduation_symmResiduation, h, symmResiduation_empty]

/-- Additive action notation `g +ᵥ C` of the symmetric-difference group `AsBoolRing (Set E)` on
configuration structures via `symmResiduation`. -/
instance instVAddAsBoolRingConfigurationStructure {E : Type*} :
    VAdd (AsBoolRing (Set E)) (ConfigurationStructure E) where
  vadd g C := symmResiduation (ofBoolRing g) C

@[simp, grind =]
theorem vadd_asBoolRing_configurationStructure {E : Type*} (g : AsBoolRing (Set E))
    (C : ConfigurationStructure E) : g +ᵥ C = symmResiduation (ofBoolRing g) C := rfl

/-- Symmetric residuation defines a genuine group action (`AddAction`) of the symmetric-difference
abelian group `AsBoolRing (Set E)` (and hence of its finite-subset subgroup
`finSymmDiffSubgroup E`) on `ConfigurationStructure E`. -/
instance instAddActionAsBoolRingConfigurationStructure {E : Type*} :
    AddAction (AsBoolRing (Set E)) (ConfigurationStructure E) where
  zero_vadd C := symmResiduation_empty C
  add_vadd g₁ g₂ C := (symmResiduation_symmResiduation (ofBoolRing g₁) (ofBoolRing g₂) C).symm

/-- If `y ∈ symmResiduation x C`, then `x ∆ y ∈ C`. -/
theorem symmDiff_mem_of_mem_symmResiduation {E : Type*} {x y : Set E}
    {C : ConfigurationStructure E} (hy : y ∈ symmResiduation x C) : x ∆ y ∈ C := by
  rw [symmDiff_comm]; exact mem_symmResiduation_iff.mp hy

/-- Rootedness of `symmResiduation x C` is equivalent to `x ∈ C`. -/
@[grind =]
theorem isRooted_symmResiduation_iff {E : Type*} {x : Set E} {C : ConfigurationStructure E} :
    (symmResiduation x C).IsRooted ↔ x ∈ C := by
  have h : (∅ : Set E) ∆ x = x := bot_symmDiff x; simp [ConfigurationStructure.IsRooted, h]

/-- Event-support preservation: for any rooted configuration structure `C` and configuration
`x ∈ C`, symmetric residuation after `x` preserves the union of all configurations. -/
theorem sUnion_symmResiduation {E : Type*} {x : Set E} {C : ConfigurationStructure E}
    (hroot : C.IsRooted) (hx : x ∈ C) : ⋃₀ (symmResiduation x C).configs = ⋃₀ C.configs := by
  ext a
  simp only [Set.mem_sUnion, ConfigurationStructure.mem_configs_iff, mem_symmResiduation_iff]
  constructor
  · rintro ⟨z, hzx, ha⟩
    by_cases hax : a ∈ x
    · exact ⟨x, hx, hax⟩
    · exact ⟨z ∆ x, hzx, Or.inl ⟨ha, hax⟩⟩
  · rintro ⟨y, hy, hay⟩
    by_cases hax : a ∈ x
    · have hxx : x ∆ x = ∅ := symmDiff_self x; exact ⟨x, by rwa [hxx], hax⟩
    · exact ⟨y ∆ x, by simpa [symmDiff_assoc] using hy, Or.inl ⟨hay, hax⟩⟩

/-! ### Conservative extension, group orbits, and fixed points -/

/-- Conservative extension: every configuration of the classical residual $x \cdot \mathbb{C}$ is
also a configuration of the symmetric residual $x \odot \mathbb{C}$. -/
theorem mem_symmResiduation_of_mem_residuation {E : Type*} {x z : Set E}
    {C : ConfigurationStructure E} (hz : z ∈ residuation x C) : z ∈ symmResiduation x C := by
  rcases mem_residuation_iff_disjoint_and_union_mem.mp hz with ⟨hdisj, hzx⟩
  rwa [mem_symmResiduation_iff, hdisj.symmDiff_eq_sup]

/-- Exact coincidence of classical and symmetric residuation on configurations disjoint from `x`. -/
theorem mem_residuation_iff_mem_symmResiduation_and_disjoint {E : Type*} {x z : Set E}
    {C : ConfigurationStructure E} :
    z ∈ residuation x C ↔ z ∈ symmResiduation x C ∧ Disjoint z x := by
  rw [mem_residuation_iff_disjoint_and_union_mem, mem_symmResiduation_iff]
  exact ⟨fun ⟨hdisj, hzx⟩ => ⟨by rwa [hdisj.symmDiff_eq_sup], hdisj⟩,
    fun ⟨hzx, hdisj⟩ => ⟨hdisj, by rwa [hdisj.symmDiff_eq_sup] at hzx⟩⟩

/-- Group orbit $\mathit{Orb}(\mathbb{C})$ of a configuration structure under symmetric residuation
by finite configurations of `C`. -/
def orbit {E : Type*} (C : ConfigurationStructure E) : Set (ConfigurationStructure E) :=
  {C' | ∃ x ∈ C, x.Finite ∧ C' = symmResiduation x C}

theorem orbit_def {E : Type*} (C : ConfigurationStructure E) :
    orbit C = {C' | ∃ x ∈ C, x.Finite ∧ C' = symmResiduation x C} := rfl

@[simp, grind =]
theorem mem_orbit_iff {E : Type*} {C C' : ConfigurationStructure E} :
    C' ∈ orbit C ↔ ∃ x ∈ C, x.Finite ∧ C' = symmResiduation x C := Iff.rfl

/-- Orbit equivalence relation $\mathbb{C} \sim_\odot \mathbb{C}'$, holding when
$\mathbb{C}' \in \mathit{Orb}(\mathbb{C})$. -/
def OrbitEquiv {E : Type*} (C C' : ConfigurationStructure E) : Prop := C' ∈ orbit C

theorem orbitEquiv_def {E : Type*} {C C' : ConfigurationStructure E} :
    OrbitEquiv C C' = (C' ∈ orbit C) := rfl

@[simp, grind =]
theorem orbitEquiv_iff {E : Type*} {C C' : ConfigurationStructure E} :
    OrbitEquiv C C' ↔ ∃ x ∈ C, x.Finite ∧ C' = symmResiduation x C := Iff.rfl

/-- Orbit equivalence is reflexive on rooted configuration structures. -/
theorem OrbitEquiv.refl {E : Type*} {C : ConfigurationStructure E} (hroot : C.IsRooted) :
    OrbitEquiv C C := ⟨∅, hroot, Set.finite_empty, (symmResiduation_empty C).symm⟩

/-- Orbit equivalence is symmetric on rooted configuration structures. -/
theorem OrbitEquiv.symm {E : Type*} {C C' : ConfigurationStructure E} (hroot : C.IsRooted)
    (h : OrbitEquiv C C') : OrbitEquiv C' C := by
  rcases h with ⟨x, _, hfin, rfl⟩; have hxx : x ∆ x = ∅ := symmDiff_self x
  exact ⟨x, by rwa [mem_symmResiduation_iff, hxx], hfin, (symmResiduation_self x C).symm⟩

/-- Orbit equivalence is transitive. -/
theorem OrbitEquiv.trans {E : Type*} {C₁ C₂ C₃ : ConfigurationStructure E}
    (h₁₂ : OrbitEquiv C₁ C₂) (h₂₃ : OrbitEquiv C₂ C₃) : OrbitEquiv C₁ C₃ := by
  rcases h₁₂ with ⟨x, _, hxfin, rfl⟩; rcases h₂₃ with ⟨y, hy, hyfin, rfl⟩
  exact ⟨y ∆ x, mem_symmResiduation_iff.mp hy,
    (hyfin.union hxfin).subset Set.symmDiff_subset_union, symmResiduation_symmResiduation y x C₁⟩

/-- The full power-set configuration structure $(E, \mathcal{P}(E))$. -/
def powersetConfig (E : Type*) : ConfigurationStructure E := ⟨Set.univ⟩

@[simp] theorem mem_powersetConfig {E : Type*} (x : Set E) : x ∈ powersetConfig E := trivial

/-- The full power-set configuration structure is a fixed point of symmetric residuation. -/
@[simp, grind =]
theorem symmResiduation_powersetConfig {E : Type*} (x : Set E) :
    symmResiduation x (powersetConfig E) = powersetConfig E := by ext z; simp [powersetConfig]

/-! ### Pointed configuration structures and event orientation -/

/-- A pointed configuration structure $\mathbb{C}[x^\dagger]$ pairs an underlying configuration
structure `base` with a distinguished referential configuration `ref`. -/
@[ext]
structure PointedConfigurationStructure (E : Type*) where
  /-- Underlying configuration structure $\mathbb{C}$. -/
  base : ConfigurationStructure E
  /-- Distinguished referential configuration $x^\dagger$ tracking past events. -/
  ref : Set E

namespace PointedConfigurationStructure

variable {E : Type*}

/-- Validity predicate for a pointed configuration structure over rooted configuration structures:
`base` is rooted and `ref` is a finite configuration of `base`. -/
def IsPointed (P : PointedConfigurationStructure E) : Prop :=
  P.base.IsRooted ∧ P.ref ∈ P.base ∧ P.ref.Finite

theorem isPointed_def {P : PointedConfigurationStructure E} :
    P.IsPointed = (P.base.IsRooted ∧ P.ref ∈ P.base ∧ P.ref.Finite) := rfl

@[simp, grind =] theorem isPointed_iff {P : PointedConfigurationStructure E} :
    P.IsPointed ↔ P.base.IsRooted ∧ P.ref ∈ P.base ∧ P.ref.Finite := Iff.rfl

/-- A pointed configuration structure is initial when its referential is empty. -/
def IsInitial (P : PointedConfigurationStructure E) : Prop := P.ref = ∅
theorem isInitial_def {P : PointedConfigurationStructure E} : P.IsInitial = (P.ref = ∅) := rfl
@[simp, grind =] theorem isInitial_iff {P : PointedConfigurationStructure E} :
    P.IsInitial ↔ P.ref = ∅ := Iff.rfl

/-- An event `a` is negative in `P` when it belongs to the referential `P.ref`. -/
def IsNegativeEvent (P : PointedConfigurationStructure E) (a : E) : Prop := a ∈ P.ref
theorem isNegativeEvent_def {P : PointedConfigurationStructure E} {a : E} :
    P.IsNegativeEvent a = (a ∈ P.ref) := rfl
@[simp, grind =] theorem isNegativeEvent_iff {P : PointedConfigurationStructure E} {a : E} :
    P.IsNegativeEvent a ↔ a ∈ P.ref := Iff.rfl

/-- An event `a` is positive in `P` when it does not belong to the referential `P.ref`. -/
def IsPositiveEvent (P : PointedConfigurationStructure E) (a : E) : Prop := a ∉ P.ref
theorem isPositiveEvent_def {P : PointedConfigurationStructure E} {a : E} :
    P.IsPositiveEvent a = (a ∉ P.ref) := rfl
@[simp, grind =] theorem isPositiveEvent_iff {P : PointedConfigurationStructure E} {a : E} :
    P.IsPositiveEvent a ↔ a ∉ P.ref := Iff.rfl

/-- A configuration `z` is backward in `P` when all of its events are negative (`z ⊆ P.ref`). -/
def IsBackwardConfig (P : PointedConfigurationStructure E) (z : Set E) : Prop := z ⊆ P.ref
theorem isBackwardConfig_def {P : PointedConfigurationStructure E} {z : Set E} :
    P.IsBackwardConfig z = (z ⊆ P.ref) := rfl
@[simp, grind =] theorem isBackwardConfig_iff {P : PointedConfigurationStructure E} {z : Set E} :
    P.IsBackwardConfig z ↔ z ⊆ P.ref := Iff.rfl

/-- A configuration `z` is forward in `P` when all of its events are positive
(`Disjoint z P.ref`). -/
def IsForwardConfig (P : PointedConfigurationStructure E) (z : Set E) : Prop := Disjoint z P.ref
theorem isForwardConfig_def {P : PointedConfigurationStructure E} {z : Set E} :
    P.IsForwardConfig z = Disjoint z P.ref := rfl
@[simp, grind =] theorem isForwardConfig_iff {P : PointedConfigurationStructure E} {z : Set E} :
    P.IsForwardConfig z ↔ Disjoint z P.ref := Iff.rfl

/-- Every backward configuration of a pointed structure with finite referential is finite. -/
theorem finite_of_isBackwardConfig {P : PointedConfigurationStructure E} {z : Set E}
    (hP : P.ref.Finite) (hz : P.IsBackwardConfig z) : z.Finite := hP.subset hz

end PointedConfigurationStructure

/-- Symmetric residuation on pointed configuration structures:
$y \odot (\mathbb{C}[x^\dagger]) = (y \odot \mathbb{C})[y \triangle x^\dagger]$. -/
def pointedSymmResiduation {E : Type*} (y : Set E) (P : PointedConfigurationStructure E) :
    PointedConfigurationStructure E := ⟨symmResiduation y P.base, y ∆ P.ref⟩

theorem pointedSymmResiduation_def {E : Type*} (y : Set E) (P : PointedConfigurationStructure E) :
    pointedSymmResiduation y P = ⟨symmResiduation y P.base, y ∆ P.ref⟩ := rfl

@[simp, grind =] theorem pointedSymmResiduation_base {E : Type*} (y : Set E)
    (P : PointedConfigurationStructure E) :
    (pointedSymmResiduation y P).base = symmResiduation y P.base := rfl

@[simp, grind =] theorem pointedSymmResiduation_ref {E : Type*} (y : Set E)
    (P : PointedConfigurationStructure E) :
    (pointedSymmResiduation y P).ref = y ∆ P.ref := rfl

@[simp, grind =] theorem pointedSymmResiduation_empty {E : Type*}
    (P : PointedConfigurationStructure E) : pointedSymmResiduation ∅ P = P :=
  PointedConfigurationStructure.ext (symmResiduation_empty P.base) (bot_symmDiff P.ref)

theorem pointedSymmResiduation_pointedSymmResiduation {E : Type*} (x y : Set E)
    (P : PointedConfigurationStructure E) :
    pointedSymmResiduation x (pointedSymmResiduation y P) =
      pointedSymmResiduation (x ∆ y) P :=
  PointedConfigurationStructure.ext
    (symmResiduation_symmResiduation x y P.base) (symmDiff_assoc x y P.ref).symm

@[simp, grind =] theorem pointedSymmResiduation_self {E : Type*} (y : Set E)
    (P : PointedConfigurationStructure E) :
    pointedSymmResiduation y (pointedSymmResiduation y P) = P := by
  have h : y ∆ y = ∅ := symmDiff_self y
  rw [pointedSymmResiduation_pointedSymmResiduation, h, pointedSymmResiduation_empty]

/-- Additive action notation `g +ᵥ P` of `AsBoolRing (Set E)` on pointed configuration structures
via `pointedSymmResiduation`. -/
instance instVAddAsBoolRingPointedConfigurationStructure {E : Type*} :
    VAdd (AsBoolRing (Set E)) (PointedConfigurationStructure E) where
  vadd g P := pointedSymmResiduation (ofBoolRing g) P

@[simp, grind =]
theorem vadd_asBoolRing_pointedConfigurationStructure {E : Type*} (g : AsBoolRing (Set E))
    (P : PointedConfigurationStructure E) : g +ᵥ P = pointedSymmResiduation (ofBoolRing g) P := rfl

/-- Symmetric residuation defines a genuine group action (`AddAction`) of `AsBoolRing (Set E)` (and
hence of `finSymmDiffSubgroup E`) on `PointedConfigurationStructure E`. -/
instance instAddActionAsBoolRingPointedConfigurationStructure {E : Type*} :
    AddAction (AsBoolRing (Set E)) (PointedConfigurationStructure E) where
  zero_vadd P := pointedSymmResiduation_empty P
  add_vadd g₁ g₂ P :=
    (pointedSymmResiduation_pointedSymmResiduation (ofBoolRing g₁) (ofBoolRing g₂) P).symm

/-- Symmetric residuation by a finite configuration `y ∈ P.base` preserves `IsPointed`. -/
theorem isPointed_pointedSymmResiduation {E : Type*} {y : Set E}
    {P : PointedConfigurationStructure E} (hP : P.IsPointed) (hy : y ∈ P.base)
    (hyfin : y.Finite) : (pointedSymmResiduation y P).IsPointed := by
  rcases hP with ⟨_, href, hreff⟩
  refine ⟨isRooted_symmResiduation_iff.mpr hy, ?_,
    (hyfin.union hreff).subset Set.symmDiff_subset_union⟩
  rw [pointedSymmResiduation_base, pointedSymmResiduation_ref, mem_symmResiduation_iff]
  simpa [symmDiff_comm] using href

/-- Symmetric residuation acts freely on pointed configuration structures:
$y \odot \mathbb{C}[x^\dagger] = z \odot \mathbb{C}[x^\dagger] \iff y = z$. -/
@[simp, grind =] theorem pointedSymmResiduation_eq_iff {E : Type*} {y z : Set E}
    {P : PointedConfigurationStructure E} :
    pointedSymmResiduation y P = pointedSymmResiduation z P ↔ y = z :=
  ⟨fun h => symmDiff_left_inj.mp (congrArg PointedConfigurationStructure.ref h), fun h => h ▸ rfl⟩

/-- Residuating by `P.ref` is the unique symmetric residuation returning `P` to an initial pointed
configuration structure. -/
@[grind =] theorem isInitial_pointedSymmResiduation_iff {E : Type*} {y : Set E}
    {P : PointedConfigurationStructure E} :
    (pointedSymmResiduation y P).IsInitial ↔ y = P.ref := by
  simp [PointedConfigurationStructure.IsInitial]

/-! ### Concrete three-event examples, orbits, and fixed points -/

/-- Three-element event alphabet $\{a, b, c\}$ used in the concrete configuration structures. -/
inductive ThreeEvent : Type | a | b | c deriving DecidableEq

/-- Finite enumeration of the three-event alphabet `ThreeEvent`. -/
instance : Fintype ThreeEvent where
  elems := {.a, .b, .c}
  complete e := by cases e <;> simp

/-- Countability of the three-event alphabet `ThreeEvent`. -/
instance : Countable ThreeEvent := Finite.to_countable

/-- Configuration structure $\mathbb{C}_0$ modeling a ternary conflict on $\{a, b, c\}$. -/
def exConf0 : ConfigurationStructure ThreeEvent :=
  ⟨{∅, {.a}, {.b}, {.c}, {.a, .b}, {.b, .c}, {.a, .c}}⟩

/-- Configuration structure $\mathbb{C}_1$ modeling disjunctive causality where `c` requires `a` or
`b`. -/
def exConf1 : ConfigurationStructure ThreeEvent :=
  ⟨{∅, {.a}, {.b}, {.a, .b}, {.a, .c}, {.b, .c}, {.a, .b, .c}}⟩

/-- Configuration structure $\mathbb{C}_2$ where `a` and `b` require `c` for compatibility. -/
def exConf2 : ConfigurationStructure ThreeEvent :=
  ⟨{∅, {.a}, {.b}, {.c}, {.a, .c}, {.b, .c}, {.a, .b, .c}}⟩

/-- Fourth configuration structure in the orbit of $\mathbb{C}_0$, where `a` and `c` require `b`
for compatibility. -/
def exConf3 : ConfigurationStructure ThreeEvent :=
  ⟨{∅, {.a}, {.b}, {.c}, {.a, .b}, {.b, .c}, {.a, .b, .c}}⟩

private theorem mem_threeEvent_set_iff (s t : Set ThreeEvent) :
    s = t ↔ (.a ∈ s ↔ .a ∈ t) ∧ (.b ∈ s ↔ .b ∈ t) ∧ (.c ∈ s ↔ .c ∈ t) := by
  refine ⟨by rintro rfl; simp, fun ⟨ha, hb, hc⟩ => ?_⟩; ext e; cases e; exacts [ha, hb, hc]

private theorem exConf_eq_of_eval (C₁ C₂ : ConfigurationStructure ThreeEvent)
    (h : ∀ pa pb pc : Prop,
      ({e : ThreeEvent | ThreeEvent.casesOn e pa pb pc} ∈ C₁ ↔
        {e : ThreeEvent | ThreeEvent.casesOn e pa pb pc} ∈ C₂)) : C₁ = C₂ := by
  rw [ConfigurationStructure.ext_iff_mem]; intro s
  have hs : s = {e : ThreeEvent | ThreeEvent.casesOn e (.a ∈ s) (.b ∈ s) (.c ∈ s)} := by
    ext e; cases e <;> rfl
  simpa [← hs] using h (.a ∈ s) (.b ∈ s) (.c ∈ s)

private theorem check_threeEvent_props (P Q : Prop → Prop → Prop → Prop)
    (h000 : P False False False ↔ Q False False False)
    (h001 : P False False True ↔ Q False False True)
    (h010 : P False True False ↔ Q False True False)
    (h011 : P False True True ↔ Q False True True)
    (h100 : P True False False ↔ Q True False False)
    (h101 : P True False True ↔ Q True False True)
    (h110 : P True True False ↔ Q True True False)
    (h111 : P True True True ↔ Q True True True) :
    ∀ pa pb pc : Prop, P pa pb pc ↔ Q pa pb pc := by
  classical intro pa pb pc; by_cases ha : pa <;> by_cases hb : pb <;> by_cases hc : pc <;> simp_all

/-- Pairwise compatibility of `{a}` and `{b}` in `exConf0`. -/
theorem compatible_ab_exConf0 : exConf0.Compatible {.a} {.b} := by
  have h : ({.a} ∪ {.b} : Set ThreeEvent) = {.a, .b} := by ext x; simp [or_comm]
  exact ConfigurationStructure.compatible_of_union_mem (by rw [h]; simp [exConf0])

/-- Pairwise compatibility of `{b}` and `{c}` in `exConf0`. -/
theorem compatible_bc_exConf0 : exConf0.Compatible {.b} {.c} := by
  have h : ({.b} ∪ {.c} : Set ThreeEvent) = {.b, .c} := by ext x; simp [or_comm]
  exact ConfigurationStructure.compatible_of_union_mem (by rw [h]; simp [exConf0])

/-- Pairwise compatibility of `{a}` and `{c}` in `exConf0`. -/
theorem compatible_ac_exConf0 : exConf0.Compatible {.a} {.c} := by
  have h : ({.a} ∪ {.c} : Set ThreeEvent) = {.a, .c} := by ext x; simp [or_comm]
  exact ConfigurationStructure.compatible_of_union_mem (by rw [h]; simp [exConf0])

/-- Despite pairwise compatibility, `{{a}, {b}, {c}}` has no least upper bound in `exConf0`. -/
theorem not_exists_isConfigLUB_abc_exConf0 :
    ¬ ∃ z, exConf0.IsConfigLUB {{.a}, {.b}, {.c}} z := by
  rintro ⟨z, hzC, hub, _⟩
  have ha := hub {.a} (by simp) rfl; have hb := hub {.b} (by simp) rfl
  have hc := hub {.c} (by simp) rfl
  rcases hzC with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all

/-- Classical residual $\{b\} \cdot \mathbb{C}_0$. -/
def exConf0AfterB : ConfigurationStructure ThreeEvent := ⟨{∅, {.a}, {.c}}⟩
/-- Classical residual $\{b\} \cdot \mathbb{C}_1$. -/
def exConf1AfterB : ConfigurationStructure ThreeEvent := ⟨{∅, {.a}, {.c}, {.a, .c}}⟩
/-- Classical residual $\{b\} \cdot \mathbb{C}_2$. -/
def exConf2AfterB : ConfigurationStructure ThreeEvent := ⟨{∅, {.c}, {.a, .c}}⟩

/-- Computation of $\{b\} \cdot \mathbb{C}_0 = \{\emptyset, \{a\}, \{c\}\}$. -/
theorem residuation_b_exConf0 : residuation {.b} exConf0 = exConf0AfterB := by
  apply exConf_eq_of_eval; simp only [mem_residuation_iff_disjoint_and_union_mem]
  apply check_threeEvent_props <;> simp [exConf0, exConf0AfterB, mem_threeEvent_set_iff]

/-- Computation of $\{b\} \cdot \mathbb{C}_1 = \{\emptyset, \{a\}, \{c\}, \{a, c\}\}$. -/
theorem residuation_b_exConf1 : residuation {.b} exConf1 = exConf1AfterB := by
  apply exConf_eq_of_eval; simp only [mem_residuation_iff_disjoint_and_union_mem]
  apply check_threeEvent_props <;> simp [exConf1, exConf1AfterB, mem_threeEvent_set_iff]

/-- Computation of $\{b\} \cdot \mathbb{C}_2 = \{\emptyset, \{c\}, \{a, c\}\}$. -/
theorem residuation_b_exConf2 : residuation {.b} exConf2 = exConf2AfterB := by
  apply exConf_eq_of_eval; simp only [mem_residuation_iff_disjoint_and_union_mem]
  apply check_threeEvent_props <;> simp [exConf2, exConf2AfterB, mem_threeEvent_set_iff]

/-- In $\{b\} \cdot \mathbb{C}_0$, `{a}` and `{c}` are incompatible. -/
theorem not_compatible_ac_residuation_b_exConf0 :
    ¬ (residuation {.b} exConf0).Compatible {.a} {.c} := by
  rw [residuation_b_exConf0]; rintro ⟨z, hzC, hub, _⟩
  have ha := hub {.a} (Or.inl rfl) rfl; have hc := hub {.c} (Or.inr rfl) rfl
  rcases hzC with rfl | rfl | rfl <;> simp_all

/-- In $\{b\} \cdot \mathbb{C}_1$, `{a}` and `{c}` admit `{a, c}` as least upper bound. -/
theorem isConfigLUB_ac_residuation_b_exConf1 :
    (residuation {.b} exConf1).IsConfigLUB {{.a}, {.c}} {.a, .c} := by
  rw [residuation_b_exConf1]
  have h : ({.a, .c} : Set ThreeEvent) = {.a} ∪ {.c} := by ext x; simp [or_comm]
  rw [h]
  exact ConfigurationStructure.isConfigLUB_pair_of_union_mem (by rw [← h]; simp [exConf1AfterB])

/-- In $\{b\} \cdot \mathbb{C}_2$, `{c}` and `{a, c}` are admissible whereas `{a}` alone is not. -/
theorem sequential_ac_residuation_b_exConf2 :
    ({.c} : Set ThreeEvent) ∈ residuation {.b} exConf2 ∧
      ({.a, .c} : Set ThreeEvent) ∈ residuation {.b} exConf2 ∧
      ({.a} : Set ThreeEvent) ∉ residuation {.b} exConf2 := by
  rw [residuation_b_exConf2]
  exact ⟨by simp [exConf2AfterB], by simp [exConf2AfterB],
    by simp [exConf2AfterB, mem_threeEvent_set_iff]⟩

/-- Symmetric residuation edge $\{c\} \odot \mathbb{C}_0 = \mathbb{C}_2$. -/
theorem symmResiduation_c_exConf0 : symmResiduation {.c} exConf0 = exConf2 := by
  apply exConf_eq_of_eval; apply check_threeEvent_props <;>
    simp [mem_symmResiduation_iff, exConf0, exConf2, mem_threeEvent_set_iff, Set.mem_symmDiff]

/-- Symmetric residuation edge $\{b\} \odot \mathbb{C}_0 = \mathbb{C}_3$. -/
theorem symmResiduation_b_exConf0 : symmResiduation {.b} exConf0 = exConf3 := by
  apply exConf_eq_of_eval; apply check_threeEvent_props <;>
    simp [mem_symmResiduation_iff, exConf0, exConf3, mem_threeEvent_set_iff, Set.mem_symmDiff]

/-- Symmetric residuation edge $\{a\} \odot \mathbb{C}_3 = \mathbb{C}_1$. -/
theorem symmResiduation_a_exConf3 : symmResiduation {.a} exConf3 = exConf1 := by
  apply exConf_eq_of_eval; apply check_threeEvent_props <;>
    simp [mem_symmResiduation_iff, exConf3, exConf1, mem_threeEvent_set_iff, Set.mem_symmDiff]

/-- Symmetric residuation edge $\{a, b, c\} \odot \mathbb{C}_2 = \mathbb{C}_1$. -/
theorem symmResiduation_abc_exConf2 : symmResiduation {.a, .b, .c} exConf2 = exConf1 := by
  apply exConf_eq_of_eval; apply check_threeEvent_props <;>
    simp [mem_symmResiduation_iff, exConf2, exConf1, mem_threeEvent_set_iff, Set.mem_symmDiff]

/-- Symmetric residuation diagonal $\{a, b\} \odot \mathbb{C}_1 = \mathbb{C}_0$. -/
theorem symmResiduation_ab_exConf1 : symmResiduation {.a, .b} exConf1 = exConf0 := by
  apply exConf_eq_of_eval; apply check_threeEvent_props <;>
    simp [mem_symmResiduation_iff, exConf1, exConf0, mem_threeEvent_set_iff, Set.mem_symmDiff]

/-- Symmetric residuation diagonal $\{b, c\} \odot \mathbb{C}_2 = \mathbb{C}_3$. -/
theorem symmResiduation_bc_exConf2 : symmResiduation {.b, .c} exConf2 = exConf3 := by
  apply exConf_eq_of_eval; apply check_threeEvent_props <;>
    simp [mem_symmResiduation_iff, exConf2, exConf3, mem_threeEvent_set_iff, Set.mem_symmDiff]

/-- Orbit equivalence $\mathbb{C}_0 \sim_\odot \mathbb{C}_1$. -/
theorem orbitEquiv_exConf0_exConf1 : OrbitEquiv exConf0 exConf1 :=
  ⟨{.a, .b}, by simp [exConf0], Set.toFinite _,
    by rw [← symmResiduation_ab_exConf1, symmResiduation_self]⟩

/-- Orbit equivalence $\mathbb{C}_1 \sim_\odot \mathbb{C}_2$. -/
theorem orbitEquiv_exConf1_exConf2 : OrbitEquiv exConf1 exConf2 :=
  ⟨{.a, .b, .c}, by simp [exConf1], Set.toFinite _,
    by rw [← symmResiduation_abc_exConf2, symmResiduation_self]⟩

/-- Non-trivial fixed-point configuration structure `exFixedPointConf`. -/
def exFixedPointConf : ConfigurationStructure ThreeEvent :=
  ⟨{∅, {.a}, {.b}, {.c}, {.a, .b}, {.b, .c}}⟩

/-- Symmetric residuation of `exFixedPointConf` by `{b}` fixes `exFixedPointConf`. -/
theorem symmResiduation_b_exFixedPointConf :
    symmResiduation {.b} exFixedPointConf = exFixedPointConf := by
  apply exConf_eq_of_eval; apply check_threeEvent_props <;>
    simp [mem_symmResiduation_iff, exFixedPointConf, mem_threeEvent_set_iff, Set.mem_symmDiff]

/-- Initial pointed configuration structure `exFixedPointConf[∅]`. -/
def exPointedFixed : PointedConfigurationStructure ThreeEvent := ⟨exFixedPointConf, ∅⟩

theorem isPointed_exPointedFixed : exPointedFixed.IsPointed :=
  ⟨by simp [exPointedFixed, exFixedPointConf], by simp [exPointedFixed, exFixedPointConf],
    Set.finite_empty⟩

/-- Equipping `exFixedPointConf` with the empty referential removes the fixed point under `{b}`. -/
theorem pointedSymmResiduation_b_exPointedFixed_ne :
    pointedSymmResiduation {.b} exPointedFixed ≠ exPointedFixed := by
  intro h
  have href : ({.b} : Set ThreeEvent) ∆ (∅ : Set ThreeEvent) = ∅ :=
    congrArg PointedConfigurationStructure.ref h
  simp at href

/-- After residuating `exPointedFixed` by `{b}`, event `b` is negative while `a` and `c` remain
positive. -/
theorem isNegativeEvent_b_pointedSymmResiduation_exPointedFixed :
    (pointedSymmResiduation {.b} exPointedFixed).IsNegativeEvent .b ∧
      (pointedSymmResiduation {.b} exPointedFixed).IsPositiveEvent .a ∧
      (pointedSymmResiduation {.b} exPointedFixed).IsPositiveEvent .c := by
  have hb : ({ThreeEvent.b} : Set ThreeEvent) ∆ (∅ : Set ThreeEvent) = {ThreeEvent.b} :=
    symmDiff_bot {ThreeEvent.b}
  simp [exPointedFixed, hb]

end Papers.arxiv_2510_06585
