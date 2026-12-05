module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dinamérico P. Pombo Jr., "On exact diagrams and strict morphisms", arXiv:2506.16585,
https://arxiv.org/abs/2506.16585. Original paper copyright (c) 2025 Dinamérico P. Pombo Jr.,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Order

/-!
# Core Definitions for Exact Diagrams and Topological Group Wrappers

This module provides the foundational definitions and basic algebraic/topological API for
`arXiv:2506.16585`: exact diagrams of set maps `E → E' ⇉ E''` and the indiscrete and discrete
topological group wrappers `WithIndiscrete` and `WithDiscrete`.

## Main declarations

* `Papers.arxiv_2506_16585.IsDiagramExact`: exactness of a diagram `E →[u] E' ⇉[v₁, v₂] E''`
  (`Function.Injective u` together with `Set.range u = {x' | v₁ x' = v₂ x'}`), with API lemmas
  `isDiagramExact_def`, `isDiagramExact_iff_mem_range`, `isDiagramExact_iff_bijective`, and
  `IsDiagramExact.{injective, range_eq, mem_range_iff, apply_eq, iff_of_equiv}`.
* `Papers.arxiv_2506_16585.WithIndiscrete`: wrapper equipping a type `G` with the indiscrete
  topology `⊤` and inherited algebraic and topological group structures.
* `Papers.arxiv_2506_16585.WithDiscrete`: wrapper equipping a type `G` with the discrete
  topology `⊥`, inherited algebraic and topological group structures, and the canonical continuous
  unwrapping homomorphisms `WithDiscrete.valHom` and `WithDiscrete.valAddHom`.
-/

public section

namespace Papers.arxiv_2506_16585

open Topology

/-! ### Exact diagrams of mappings of sets -/

/-- A diagram of maps `E →[u] E' ⇉[v₁, v₂] E''` is exact if `u` is injective and its range equals
the equalizer `{x' : E' | v₁ x' = v₂ x'}`. -/
@[expose]
def IsDiagramExact {E E' E'' : Type*} (u : E → E') (v₁ v₂ : E' → E'') : Prop :=
  Function.Injective u ∧ Set.range u = {x' : E' | v₁ x' = v₂ x'}

/-- Definitional unfolding of `IsDiagramExact`. -/
lemma isDiagramExact_def {E E' E'' : Type*} (u : E → E') (v₁ v₂ : E' → E'') :
    IsDiagramExact u v₁ v₂ ↔
      Function.Injective u ∧ Set.range u = {x' : E' | v₁ x' = v₂ x'} :=
  Iff.rfl

@[simp, grind =]
lemma isDiagramExact_iff_mem_range {E E' E'' : Type*} (u : E → E') (v₁ v₂ : E' → E'') :
    IsDiagramExact u v₁ v₂ ↔
      Function.Injective u ∧ ∀ x' : E', x' ∈ Set.range u ↔ v₁ x' = v₂ x' := by
  simp [IsDiagramExact, Set.ext_iff]

/-- A diagram `E →[u] E' ⇉[v₁, v₂] E''` is exact if and only if `v₁ (u x) = v₂ (u x)` for all `x`
and the corestriction of `u` onto `{x' : E' | v₁ x' = v₂ x'}` is bijective. -/
theorem isDiagramExact_iff_bijective {E E' E'' : Type*} (u : E → E') (v₁ v₂ : E' → E'') :
    IsDiagramExact u v₁ v₂ ↔
      ∃ h : ∀ x, v₁ (u x) = v₂ (u x),
        Function.Bijective (Set.codRestrict u {x' : E' | v₁ x' = v₂ x'} h) := by
  rw [isDiagramExact_iff_mem_range]
  constructor
  · rintro ⟨hu, hmem⟩
    have h : ∀ x, v₁ (u x) = v₂ (u x) := fun x ↦ (hmem (u x)).mp ⟨x, rfl⟩
    refine ⟨h, fun x₁ x₂ h₁₂ ↦ hu (congrArg Subtype.val h₁₂), ?_⟩
    rintro ⟨x', hx'⟩
    obtain ⟨x, rfl⟩ := (hmem x').mpr hx'
    exact ⟨x, rfl⟩
  · rintro ⟨h, hinj, hsurj⟩
    refine ⟨fun x₁ x₂ h₁₂ ↦ hinj (Subtype.ext h₁₂), fun x' ↦ ⟨?_, fun hx' ↦ ?_⟩⟩
    · rintro ⟨x, rfl⟩
      exact h x
    · obtain ⟨x, hx⟩ := hsurj ⟨x', hx'⟩
      exact ⟨x, congrArg Subtype.val hx⟩

/-- Injectivity component of an exact diagram of maps. -/
theorem IsDiagramExact.injective {E E' E'' : Type*} {u : E → E'} {v₁ v₂ : E' → E''}
    (h : IsDiagramExact u v₁ v₂) : Function.Injective u :=
  h.1

/-- Range-equalizer identity of an exact diagram of maps. -/
theorem IsDiagramExact.range_eq {E E' E'' : Type*} {u : E → E'} {v₁ v₂ : E' → E''}
    (h : IsDiagramExact u v₁ v₂) : Set.range u = {x' : E' | v₁ x' = v₂ x'} :=
  h.2

/-- Pointwise equalizer characterization of membership in `Set.range u` for an exact diagram. -/
theorem IsDiagramExact.mem_range_iff {E E' E'' : Type*} {u : E → E'} {v₁ v₂ : E' → E''}
    (h : IsDiagramExact u v₁ v₂) {x' : E'} : x' ∈ Set.range u ↔ v₁ x' = v₂ x' :=
  (isDiagramExact_iff_mem_range u v₁ v₂).mp h |>.2 x'

/-- In an exact diagram `E →[u] E' ⇉[v₁, v₂] E''`, `v₁` and `v₂` agree on `u x`. -/
theorem IsDiagramExact.apply_eq {E E' E'' : Type*} {u : E → E'} {v₁ v₂ : E' → E''}
    (h : IsDiagramExact u v₁ v₂) (x : E) : v₁ (u x) = v₂ (u x) :=
  h.mem_range_iff.mp ⟨x, rfl⟩

/-- Transfer of `IsDiagramExact` across a commutative ladder of equivalences. -/
theorem IsDiagramExact.iff_of_equiv {E₁ E₂ E₃ F₁ F₂ F₃ : Type*}
    (e₁ : E₁ ≃ F₁) (e₂ : E₂ ≃ F₂) (e₃ : E₃ ≃ F₃)
    {u : E₁ → E₂} {v₁ v₂ : E₂ → E₃} {u' : F₁ → F₂} {v₁' v₂' : F₂ → F₃}
    (hu : ∀ x, u' (e₁ x) = e₂ (u x))
    (hv₁ : ∀ y, v₁' (e₂ y) = e₃ (v₁ y))
    (hv₂ : ∀ y, v₂' (e₂ y) = e₃ (v₂ y)) :
    IsDiagramExact u' v₁' v₂' ↔ IsDiagramExact u v₁ v₂ := by
  simp only [isDiagramExact_iff_mem_range]
  have hu_eq : u' ∘ e₁ = e₂ ∘ u := funext hu
  have hinj : Function.Injective u' ↔ Function.Injective u := by
    rw [← e₁.injective_comp, hu_eq, e₂.comp_injective]
  refine and_congr hinj ⟨fun h y ↦ ?_, fun h y' ↦ ?_⟩
  · rw [← e₃.injective.eq_iff, ← hv₁ y, ← hv₂ y, ← h (e₂ y)]
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨e₁ x, by rw [hu, hx]⟩
    · rintro ⟨x', hx'⟩
      obtain ⟨x, rfl⟩ := e₁.surjective x'
      exact ⟨x, e₂.injective (by rwa [← hu])⟩
  · obtain ⟨y, rfl⟩ := e₂.surjective y'
    rw [hv₁ y, hv₂ y, e₃.injective.eq_iff, ← h y]
    constructor
    · rintro ⟨x', hx'⟩
      obtain ⟨x, rfl⟩ := e₁.surjective x'
      exact ⟨x, e₂.injective (by rwa [← hu])⟩
    · rintro ⟨x, hx⟩
      exact ⟨e₁ x, by rw [hu, hx]⟩

/-! ### Indiscrete and discrete topological group wrappers -/

/-- A type `G` equipped with the indiscrete topology `⊤`. -/
@[ext]
structure WithIndiscrete (G : Type*) where
  /-- Wrap an element of `G` in `WithIndiscrete G`. -/
  of ::
  /-- The underlying element of `G`. -/
  val : G

/-- A type `G` equipped with the discrete topology `⊥`. -/
@[ext]
structure WithDiscrete (G : Type*) where
  /-- Wrap an element of `G` in `WithDiscrete G`. -/
  of ::
  /-- The underlying element of `G`. -/
  val : G

namespace WithIndiscrete

variable {G : Type*}

@[simp]
lemma val_of (x : G) : (of x).val = x := rfl

@[simp]
lemma of_val (x : WithIndiscrete G) : of x.val = x := rfl

lemma val_injective : Function.Injective (val : WithIndiscrete G → G) :=
  fun _ _ ↦ WithIndiscrete.ext

lemma of_injective : Function.Injective (of : G → WithIndiscrete G) :=
  fun _ _ h ↦ congrArg val h

/-- The indiscrete topology `⊤` on `WithIndiscrete G`. -/
instance instTopologicalSpace : TopologicalSpace (WithIndiscrete G) := ⊤

/-- `WithIndiscrete G` carries the indiscrete topology. -/
instance instIndiscreteTopology : IndiscreteTopology (WithIndiscrete G) := ⟨rfl⟩

/-- Identity `One` on `WithIndiscrete G` inherited from `G`. -/
@[to_additive /-- Identity `Zero` on `WithIndiscrete G` inherited from `G`. -/]
instance instOne [One G] : One (WithIndiscrete G) := ⟨of 1⟩

@[to_additive (attr := simp, grind =)]
lemma val_one [One G] : (1 : WithIndiscrete G).val = 1 := rfl

@[to_additive (attr := simp)]
lemma of_one [One G] : of (1 : G) = 1 := rfl

/-- Multiplication on `WithIndiscrete G` inherited from `G`. -/
@[to_additive /-- Addition on `WithIndiscrete G` inherited from `G`. -/]
instance instMul [Mul G] : Mul (WithIndiscrete G) := ⟨fun x y ↦ of (x.val * y.val)⟩

@[to_additive (attr := simp, grind =)]
lemma val_mul [Mul G] (x y : WithIndiscrete G) : (x * y).val = x.val * y.val := rfl

@[to_additive (attr := simp)]
lemma of_mul [Mul G] (x y : G) : of (x * y) = of x * of y := rfl

/-- Inversion on `WithIndiscrete G` inherited from `G`. -/
@[to_additive /-- Negation on `WithIndiscrete G` inherited from `G`. -/]
instance instInv [Inv G] : Inv (WithIndiscrete G) := ⟨fun x ↦ of x.val⁻¹⟩

@[to_additive (attr := simp, grind =)]
lemma val_inv [Inv G] (x : WithIndiscrete G) : x⁻¹.val = x.val⁻¹ := rfl

@[to_additive (attr := simp)]
lemma of_inv [Inv G] (x : G) : of x⁻¹ = (of x)⁻¹ := rfl

/-- Division on `WithIndiscrete G` inherited from `G`. -/
@[to_additive /-- Subtraction on `WithIndiscrete G` inherited from `G`. -/]
instance instDiv [Div G] : Div (WithIndiscrete G) := ⟨fun x y ↦ of (x.val / y.val)⟩

@[to_additive (attr := simp, grind =)]
lemma val_div [Div G] (x y : WithIndiscrete G) : (x / y).val = x.val / y.val := rfl

@[to_additive (attr := simp)]
lemma of_div [Div G] (x y : G) : of (x / y) = of x / of y := rfl

/-- `Monoid` structure on `WithIndiscrete G` inherited from `G`. -/
@[to_additive /-- `AddMonoid` structure on `WithIndiscrete G` inherited from `G`. -/]
instance instMonoid [Monoid G] : Monoid (WithIndiscrete G) where
  mul_assoc _ _ _ := WithIndiscrete.ext (mul_assoc _ _ _)
  one_mul _ := WithIndiscrete.ext (one_mul _)
  mul_one _ := WithIndiscrete.ext (mul_one _)

/-- `CommMonoid` structure on `WithIndiscrete G` inherited from `G`. -/
@[to_additive /-- `AddCommMonoid` structure on `WithIndiscrete G` inherited from `G`. -/]
instance instCommMonoid [CommMonoid G] : CommMonoid (WithIndiscrete G) where
  mul_comm _ _ := WithIndiscrete.ext (mul_comm _ _)

/-- `Group` structure on `WithIndiscrete G` inherited from `G`. -/
@[to_additive /-- `AddGroup` structure on `WithIndiscrete G` inherited from `G`. -/]
instance instGroup [Group G] : Group (WithIndiscrete G) where
  div_eq_mul_inv _ _ := WithIndiscrete.ext (div_eq_mul_inv _ _)
  inv_mul_cancel _ := WithIndiscrete.ext (inv_mul_cancel _)

/-- `CommGroup` structure on `WithIndiscrete G` inherited from `G`. -/
@[to_additive /-- `AddCommGroup` structure on `WithIndiscrete G` inherited from `G`. -/]
instance instCommGroup [CommGroup G] : CommGroup (WithIndiscrete G) where
  mul_comm _ _ := WithIndiscrete.ext (mul_comm _ _)

/-- `WithIndiscrete G` is a topological group whenever `G` is a group. -/
@[to_additive /-- `WithIndiscrete G` is an additive topological group whenever `G` is an additive
group. -/]
instance instIsTopologicalGroup [Group G] : IsTopologicalGroup (WithIndiscrete G) where
  continuous_mul := continuous_of_indiscreteTopology
  continuous_inv := continuous_of_indiscreteTopology

/-- Multiplicative equivalence `WithIndiscrete G ≃* G` forgetting the indiscrete wrapper. -/
@[expose, to_additive /-- Additive equivalence `WithIndiscrete G ≃+ G` forgetting the indiscrete
wrapper. -/]
def mulEquiv (G : Type*) [Mul G] : WithIndiscrete G ≃* G where
  toFun := val
  invFun := of
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[to_additive (attr := simp, grind =)]
lemma mulEquiv_apply [Mul G] (x : WithIndiscrete G) : mulEquiv G x = x.val := rfl

@[to_additive (attr := simp, grind =)]
lemma mulEquiv_symm_apply [Mul G] (x : G) : (mulEquiv G).symm x = of x := rfl

end WithIndiscrete

namespace WithDiscrete

variable {G : Type*}

@[simp]
lemma val_of (x : G) : (of x).val = x := rfl

@[simp]
lemma of_val (x : WithDiscrete G) : of x.val = x := rfl

lemma val_injective : Function.Injective (val : WithDiscrete G → G) :=
  fun _ _ ↦ WithDiscrete.ext

lemma of_injective : Function.Injective (of : G → WithDiscrete G) :=
  fun _ _ h ↦ congrArg val h

/-- The discrete topology `⊥` on `WithDiscrete G`. -/
instance instTopologicalSpace : TopologicalSpace (WithDiscrete G) := ⊥

/-- `WithDiscrete G` carries the discrete topology. -/
instance instDiscreteTopology : DiscreteTopology (WithDiscrete G) := ⟨rfl⟩

/-- Identity `One` on `WithDiscrete G` inherited from `G`. -/
@[to_additive /-- Identity `Zero` on `WithDiscrete G` inherited from `G`. -/]
instance instOne [One G] : One (WithDiscrete G) := ⟨of 1⟩

@[to_additive (attr := simp, grind =)]
lemma val_one [One G] : (1 : WithDiscrete G).val = 1 := rfl

@[to_additive (attr := simp)]
lemma of_one [One G] : of (1 : G) = 1 := rfl

/-- Multiplication on `WithDiscrete G` inherited from `G`. -/
@[to_additive /-- Addition on `WithDiscrete G` inherited from `G`. -/]
instance instMul [Mul G] : Mul (WithDiscrete G) := ⟨fun x y ↦ of (x.val * y.val)⟩

@[to_additive (attr := simp, grind =)]
lemma val_mul [Mul G] (x y : WithDiscrete G) : (x * y).val = x.val * y.val := rfl

@[to_additive (attr := simp)]
lemma of_mul [Mul G] (x y : G) : of (x * y) = of x * of y := rfl

/-- Inversion on `WithDiscrete G` inherited from `G`. -/
@[to_additive /-- Negation on `WithDiscrete G` inherited from `G`. -/]
instance instInv [Inv G] : Inv (WithDiscrete G) := ⟨fun x ↦ of x.val⁻¹⟩

@[to_additive (attr := simp, grind =)]
lemma val_inv [Inv G] (x : WithDiscrete G) : x⁻¹.val = x.val⁻¹ := rfl

@[to_additive (attr := simp)]
lemma of_inv [Inv G] (x : G) : of x⁻¹ = (of x)⁻¹ := rfl

/-- Division on `WithDiscrete G` inherited from `G`. -/
@[to_additive /-- Subtraction on `WithDiscrete G` inherited from `G`. -/]
instance instDiv [Div G] : Div (WithDiscrete G) := ⟨fun x y ↦ of (x.val / y.val)⟩

@[to_additive (attr := simp, grind =)]
lemma val_div [Div G] (x y : WithDiscrete G) : (x / y).val = x.val / y.val := rfl

@[to_additive (attr := simp)]
lemma of_div [Div G] (x y : G) : of (x / y) = of x / of y := rfl

/-- `Monoid` structure on `WithDiscrete G` inherited from `G`. -/
@[to_additive /-- `AddMonoid` structure on `WithDiscrete G` inherited from `G`. -/]
instance instMonoid [Monoid G] : Monoid (WithDiscrete G) where
  mul_assoc _ _ _ := WithDiscrete.ext (mul_assoc _ _ _)
  one_mul _ := WithDiscrete.ext (one_mul _)
  mul_one _ := WithDiscrete.ext (mul_one _)

/-- `CommMonoid` structure on `WithDiscrete G` inherited from `G`. -/
@[to_additive /-- `AddCommMonoid` structure on `WithDiscrete G` inherited from `G`. -/]
instance instCommMonoid [CommMonoid G] : CommMonoid (WithDiscrete G) where
  mul_comm _ _ := WithDiscrete.ext (mul_comm _ _)

/-- `Group` structure on `WithDiscrete G` inherited from `G`. -/
@[to_additive /-- `AddGroup` structure on `WithDiscrete G` inherited from `G`. -/]
instance instGroup [Group G] : Group (WithDiscrete G) where
  div_eq_mul_inv _ _ := WithDiscrete.ext (div_eq_mul_inv _ _)
  inv_mul_cancel _ := WithDiscrete.ext (inv_mul_cancel _)

/-- `CommGroup` structure on `WithDiscrete G` inherited from `G`. -/
@[to_additive /-- `AddCommGroup` structure on `WithDiscrete G` inherited from `G`. -/]
instance instCommGroup [CommGroup G] : CommGroup (WithDiscrete G) where
  mul_comm _ _ := WithDiscrete.ext (mul_comm _ _)

/-- `WithDiscrete G` is a topological group whenever `G` is a group. -/
@[to_additive /-- `WithDiscrete G` is an additive topological group whenever `G` is an additive
group. -/]
instance instIsTopologicalGroup [Group G] : IsTopologicalGroup (WithDiscrete G) where
  continuous_mul := continuous_of_discreteTopology
  continuous_inv := continuous_of_discreteTopology

/-- Multiplicative equivalence `WithDiscrete G ≃* G` forgetting the discrete wrapper. -/
@[expose, to_additive /-- Additive equivalence `WithDiscrete G ≃+ G` forgetting the discrete
wrapper. -/]
def mulEquiv (G : Type*) [Mul G] : WithDiscrete G ≃* G where
  toFun := val
  invFun := of
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[to_additive (attr := simp, grind =)]
lemma mulEquiv_apply [Mul G] (x : WithDiscrete G) : mulEquiv G x = x.val := rfl

@[to_additive (attr := simp, grind =)]
lemma mulEquiv_symm_apply [Mul G] (x : G) : (mulEquiv G).symm x = of x := rfl

/-- The canonical continuous monoid homomorphism `WithDiscrete G →ₜ* G` unwrapping `val`. -/
@[expose, to_additive valAddHom /-- The canonical continuous additive monoid homomorphism
`WithDiscrete G →ₜ+ G` unwrapping `val`. -/]
def valHom (G : Type*) [Monoid G] [TopologicalSpace G] : WithDiscrete G →ₜ* G where
  toFun := val
  map_one' := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_of_discreteTopology

@[to_additive (attr := simp, grind =) valAddHom_apply]
lemma valHom_apply [Monoid G] [TopologicalSpace G] (x : WithDiscrete G) :
    valHom G x = x.val := rfl

end WithDiscrete

end Papers.arxiv_2506_16585
