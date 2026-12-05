module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dale R. Worley, "On the structure of
   modular lattices -- Axioms for gluing", arXiv:2504.05507 (v1),
   https://arxiv.org/abs/2504.05507v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Lattice.Tolerance
public import Mathlib.Basic.PEquiv
public import Mathlib.Order.Disjoint
public import Mathlib.Order.ModularLattice
public import Mathlib.Order.PFilter

import Mathlib.Data.Set.Finite.Basic

/-!
# Lattice Properties, Partial Bijections, and Partial Lattice Isomorphisms

This module formalizes the lattice finiteness properties, partial bijection calculus, and
partial lattice isomorphisms from Sections 2--3 of Dale R. Worley's *On the structure of modular
lattices -- Axioms for gluing* (`arXiv:2504.05507v1`):

- **Lattice properties (`IsLffc`, `IsFmc`)**: locally finite lattices with finite upper and lower
  covers (`IsLffc`), finite modular complemented bounded lattices (`IsFmc`), and order-dual
  invariance.
- **Tolerance helper lemmas**: interval-between and join/meet comparable-pair (`tolLe`) helpers on
  `Order.LatticeTolerance`.
- **Partial bijections (`PEquiv`)**: domain (`pequivDom`) and image (`pequivIm`) of partial
  equivalences `S ≃. T`, `@[simp, grind =]` API for symmetry, identity, empty map `⊥`,
  composition `PEquiv.trans`, image/domain formulas under composition, disjointness
  characterization of `f.trans g ≠ ⊥`, sub-identity rigidity, and order-dual transport
  `pequivDual`.
- **Partial lattice isomorphisms (`IsPartialLatticeIso`)**: partial bijections `L₁ ≃. L₂` whose
  domain is an order filter of `L₁`, whose image is an order ideal of `L₂`, and which preserve
  and reflect `≤` on defined elements; nonemptiness, top/bottom membership, join/meet preservation,
  identity (`IsPartialLatticeIso.refl`, `IsPartialLatticeIso.of_refl_ne_bot`), composition, and
  order-dual closure.

## Main declarations

- `Papers.arxiv_2504_05507.IsLffc`, `Papers.arxiv_2504_05507.isLffc_def`,
  `Papers.arxiv_2504_05507.isLffc_iff`, `Papers.arxiv_2504_05507.IsLffc.dual`
- `Papers.arxiv_2504_05507.IsFmc`, `Papers.arxiv_2504_05507.isFmc_def`,
  `Papers.arxiv_2504_05507.isFmc_iff`, `Papers.arxiv_2504_05507.IsFmc.dual`
- `Papers.arxiv_2504_05507.pequivDom`, `Papers.arxiv_2504_05507.pequivIm`,
  `Papers.arxiv_2504_05507.pequivDual`,
  `Papers.arxiv_2504_05507.trans_ne_bot_iff_not_disjoint`,
  `Papers.arxiv_2504_05507.eq_refl_of_pequivDom_eq_univ`
- `Papers.arxiv_2504_05507.IsPartialLatticeIso`,
  `Papers.arxiv_2504_05507.IsPartialLatticeIso.refl`,
  `Papers.arxiv_2504_05507.IsPartialLatticeIso.of_refl_ne_bot`,
  `Papers.arxiv_2504_05507.IsPartialLatticeIso.map_sup`,
  `Papers.arxiv_2504_05507.IsPartialLatticeIso.map_inf`,
  `Papers.arxiv_2504_05507.IsPartialLatticeIso.trans`,
  `Papers.arxiv_2504_05507.IsPartialLatticeIso.dual`

## Source correspondence

- `glue-axioms.v1.tex` (`arXiv:2504.05507v1`):
  - Section 2: `IsLffc`, `IsLffc.dual`
  - Section 2: `IsFmc`, `IsFmc.dual`
  - Section 2: `tolLe_*` tolerance helpers
  - Section 2 (`\label{def:circ}` and preceding/following lemmas): `pequivDom`, `pequivIm`,
    `pequivDom_symm`, `pequivIm_symm`, `pequivDom_trans`, `pequivIm_trans`,
    `pequivTrans_symm`, `eq_refl_of_pequivDom_eq_univ`, `pequivDual`
  - Section 3: `IsPartialLatticeIso`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_05507

/-! ### Lattice Properties -/

section LatticeProperties

/-- A lattice `S` is locally finite with finite covers if every closed interval `Set.Icc x y` is
finite and every element has finitely many upper covers and finitely many lower covers. -/
def IsLffc (S : Type*) [Lattice S] : Prop :=
  (∀ x y : S, (Set.Icc x y).Finite) ∧
    (∀ x : S, {y : S | x ⋖ y}.Finite) ∧
    (∀ x : S, {y : S | y ⋖ x}.Finite)

/-- Definitional unfolding of `IsLffc`. -/
theorem isLffc_def (S : Type*) [Lattice S] :
    IsLffc S ↔
      (∀ x y : S, (Set.Icc x y).Finite) ∧
        (∀ x : S, {y : S | x ⋖ y}.Finite) ∧
        (∀ x : S, {y : S | y ⋖ x}.Finite) := by
  rfl

/-- Characterization of `IsLffc`. -/
@[simp, grind =]
theorem isLffc_iff (S : Type*) [Lattice S] :
    IsLffc S ↔
      (∀ x y : S, (Set.Icc x y).Finite) ∧
        (∀ x : S, {y : S | x ⋖ y}.Finite) ∧
        (∀ x : S, {y : S | y ⋖ x}.Finite) := by
  rfl

/-- Every closed interval in an `IsLffc` lattice is finite. -/
theorem IsLffc.icc_finite {S : Type*} [Lattice S] (h : IsLffc S) (x y : S) :
    (Set.Icc x y).Finite :=
  h.1 x y

/-- Every element in an `IsLffc` lattice has finitely many upper covers. -/
theorem IsLffc.upperCovers_finite {S : Type*} [Lattice S] (h : IsLffc S) (x : S) :
    {y : S | x ⋖ y}.Finite :=
  h.2.1 x

/-- Every element in an `IsLffc` lattice has finitely many lower covers. -/
theorem IsLffc.lowerCovers_finite {S : Type*} [Lattice S] (h : IsLffc S) (x : S) :
    {y : S | y ⋖ x}.Finite :=
  h.2.2 x

/-- The order dual of an `IsLffc` lattice is `IsLffc`. -/
theorem IsLffc.dual {S : Type*} [Lattice S] (h : IsLffc S) : IsLffc Sᵒᵈ := by
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · have hsub : Set.Icc x y =
        OrderDual.ofDual ⁻¹' Set.Icc (OrderDual.ofDual y) (OrderDual.ofDual x) := by
      ext z
      simp [Set.mem_Icc]
    rw [hsub]
    exact (h.icc_finite _ _).preimage OrderDual.ofDual.injective.injOn
  · have hsub : {y : Sᵒᵈ | x ⋖ y} = OrderDual.ofDual ⁻¹' {z : S | z ⋖ OrderDual.ofDual x} := by
      ext z
      simp
    rw [hsub]
    exact (h.lowerCovers_finite _).preimage OrderDual.ofDual.injective.injOn
  · have hsub : {y : Sᵒᵈ | y ⋖ x} = OrderDual.ofDual ⁻¹' {z : S | OrderDual.ofDual x ⋖ z} := by
      ext z
      simp
    rw [hsub]
    exact (h.upperCovers_finite _).preimage OrderDual.ofDual.injective.injOn

/-- Order-dual equivalence for `IsLffc`. -/
theorem isLffc_dual_iff (S : Type*) [Lattice S] : IsLffc Sᵒᵈ ↔ IsLffc S :=
  ⟨fun h ↦ h.dual, fun h ↦ h.dual⟩

/-- A bounded lattice `L` is `IsFmc` if it is finite, modular, and complemented. -/
def IsFmc (L : Type*) [Lattice L] [BoundedOrder L] : Prop :=
  Finite L ∧ IsModularLattice L ∧ ComplementedLattice L

/-- Definitional unfolding of `IsFmc`. -/
theorem isFmc_def (L : Type*) [Lattice L] [BoundedOrder L] :
    IsFmc L ↔ Finite L ∧ IsModularLattice L ∧ ComplementedLattice L := by
  rfl

/-- Characterization of `IsFmc`. -/
@[simp, grind =]
theorem isFmc_iff (L : Type*) [Lattice L] [BoundedOrder L] :
    IsFmc L ↔ Finite L ∧ IsModularLattice L ∧ ComplementedLattice L := by
  rfl

/-- An `IsFmc` lattice is finite. -/
theorem IsFmc.finite {L : Type*} [Lattice L] [BoundedOrder L] (h : IsFmc L) : Finite L :=
  h.1

/-- An `IsFmc` lattice is modular. -/
theorem IsFmc.modular {L : Type*} [Lattice L] [BoundedOrder L] (h : IsFmc L) :
    IsModularLattice L :=
  h.2.1

/-- An `IsFmc` lattice is complemented. -/
theorem IsFmc.complemented {L : Type*} [Lattice L] [BoundedOrder L] (h : IsFmc L) :
    ComplementedLattice L :=
  h.2.2

/-- The order dual of an `IsFmc` bounded lattice is `IsFmc`. -/
theorem IsFmc.dual {L : Type*} [Lattice L] [BoundedOrder L] (h : IsFmc L) : IsFmc Lᵒᵈ := by
  let _ := h.finite
  let _ := h.modular
  let _ := h.complemented
  exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- Order-dual equivalence for `IsFmc`. -/
theorem isFmc_dual_iff (L : Type*) [Lattice L] [BoundedOrder L] : IsFmc Lᵒᵈ ↔ IsFmc L :=
  ⟨fun h ↦ h.dual, fun h ↦ h.dual⟩

end LatticeProperties

/-! ### Tolerance Comparable-Pair Helpers -/

section ToleranceHelpers

variable {S : Type*} [Lattice S] (γ : Order.LatticeTolerance S)

/-- If `x ≤ z ≤ y` and `x ≤_γ y`, then `x ≤_γ z`. -/
theorem tolLe_left_of_between {x z y : S} (hxz : x ≤ z) (hzy : z ≤ y)
    (hxy : γ.tolLe x y) : γ.tolLe x z :=
  ⟨hxz, γ.convex_left hxy.2 hxz hzy⟩

/-- If `x ≤ z ≤ y` and `x ≤_γ y`, then `z ≤_γ y`. -/
theorem tolLe_right_of_between {x z y : S} (hxz : x ≤ z) (hzy : z ≤ y)
    (hxy : γ.tolLe x y) : γ.tolLe z y :=
  ⟨hzy, γ.convex_right hxy.2 hxz hzy⟩

/-- If `γ x y`, then `x ≤_γ x ⊔ y`. -/
theorem tolLe_sup_left_of_rel {x y : S} (hxy : γ x y) : γ.tolLe x (x ⊔ y) :=
  tolLe_right_of_between γ inf_le_left le_sup_left ((γ.rel_iff_inf_tolLe_sup x y).mp hxy)

/-- If `γ x y`, then `y ≤_γ x ⊔ y`. -/
theorem tolLe_sup_right_of_rel {x y : S} (hxy : γ x y) : γ.tolLe y (x ⊔ y) :=
  tolLe_right_of_between γ inf_le_right le_sup_right ((γ.rel_iff_inf_tolLe_sup x y).mp hxy)

/-- If `γ x y`, then `x ⊓ y ≤_γ x`. -/
theorem tolLe_inf_left_of_rel {x y : S} (hxy : γ x y) : γ.tolLe (x ⊓ y) x :=
  tolLe_left_of_between γ inf_le_left le_sup_left ((γ.rel_iff_inf_tolLe_sup x y).mp hxy)

/-- If `γ x y`, then `x ⊓ y ≤_γ y`. -/
theorem tolLe_inf_right_of_rel {x y : S} (hxy : γ x y) : γ.tolLe (x ⊓ y) y :=
  tolLe_left_of_between γ inf_le_right le_sup_right ((γ.rel_iff_inf_tolLe_sup x y).mp hxy)

/-- If `γ x y`, then `x ⊓ y ≤_γ x ⊔ y`. -/
theorem tolLe_inf_sup_of_rel {x y : S} (hxy : γ x y) : γ.tolLe (x ⊓ y) (x ⊔ y) :=
  (γ.rel_iff_inf_tolLe_sup x y).mp hxy

/-- Comparable-below relation for the order-dual tolerance `γ.dual`. -/
theorem tolLe_dual_iff {x y : Sᵒᵈ} :
    γ.dual.tolLe x y ↔ γ.tolLe (OrderDual.ofDual y) (OrderDual.ofDual x) := by
  simp [γ.symm_iff]

end ToleranceHelpers

/-! ### Partial Bijections -/

section PartialBijections

variable {S T U V S₁ S₂ : Type*}

/-- The domain of a partial bijection `f : S ≃. T`, i.e., `{x : S | (f x).isSome}`. -/
def pequivDom (f : S ≃. T) : Set S :=
  {x | (f x).isSome}

/-- The image of a partial bijection `f : S ≃. T`, i.e., `{y : T | (f.symm y).isSome}`. -/
def pequivIm (f : S ≃. T) : Set T :=
  {y | (f.symm y).isSome}

/-- Definitional equality for `pequivDom`. -/
theorem pequivDom_def (f : S ≃. T) : pequivDom f = {x | (f x).isSome} := by
  rfl

/-- Definitional equality for `pequivIm`. -/
theorem pequivIm_def (f : S ≃. T) : pequivIm f = {y | (f.symm y).isSome} := by
  rfl

/-- Membership characterization for `pequivDom`. -/
@[simp, grind =]
theorem mem_pequivDom (f : S ≃. T) (x : S) : x ∈ pequivDom f ↔ (f x).isSome := by
  rfl

/-- Membership characterization for `pequivIm`. -/
@[simp, grind =]
theorem mem_pequivIm (f : S ≃. T) (y : T) : y ∈ pequivIm f ↔ (f.symm y).isSome := by
  rfl

/-- Existential membership characterization for `pequivDom`. -/
theorem mem_pequivDom_iff_exists (f : S ≃. T) (x : S) :
    x ∈ pequivDom f ↔ ∃ y, f x = some y :=
  Option.isSome_iff_exists

/-- Existential membership characterization for `pequivIm`. -/
theorem mem_pequivIm_iff_exists (f : S ≃. T) (y : T) :
    y ∈ pequivIm f ↔ ∃ x, f x = some y := by
  simp [Option.isSome_iff_exists, f.eq_some_iff]

/-- The domain of `f.symm` equals the image of `f`. -/
@[simp, grind =]
theorem pequivDom_symm (f : S ≃. T) : pequivDom f.symm = pequivIm f := by
  rfl

/-- The image of `f.symm` equals the domain of `f`. -/
@[simp, grind =]
theorem pequivIm_symm (f : S ≃. T) : pequivIm f.symm = pequivDom f := by
  rfl

/-- The domain of the identity partial bijection `PEquiv.refl S` is `Set.univ`. -/
@[simp, grind =]
theorem pequivDom_refl (S : Type*) : pequivDom (PEquiv.refl S) = Set.univ := by
  ext x
  simp

/-- The image of the identity partial bijection `PEquiv.refl S` is `Set.univ`. -/
@[simp, grind =]
theorem pequivIm_refl (S : Type*) : pequivIm (PEquiv.refl S) = Set.univ := by
  ext x
  simp

/-- The domain of the empty partial bijection `⊥` is `∅`. -/
@[simp, grind =]
theorem pequivDom_bot (S T : Type*) : pequivDom (⊥ : S ≃. T) = ∅ := by
  ext x
  simp

/-- The image of the empty partial bijection `⊥` is `∅`. -/
@[simp, grind =]
theorem pequivIm_bot (S T : Type*) : pequivIm (⊥ : S ≃. T) = ∅ := by
  ext y
  simp

/-- A partial bijection has empty domain if and only if it equals `⊥`. -/
@[simp, grind =]
theorem pequivDom_eq_empty_iff (f : S ≃. T) : pequivDom f = ∅ ↔ f = ⊥ := by
  rw [Set.eq_empty_iff_forall_notMem, PEquiv.ext_iff]
  simp [Option.eq_none_iff_forall_not_mem]

/-- A partial bijection has empty image if and only if it equals `⊥`. -/
@[simp, grind =]
theorem pequivIm_eq_empty_iff (f : S ≃. T) : pequivIm f = ∅ ↔ f = ⊥ := by
  rw [← pequivDom_symm, pequivDom_eq_empty_iff]
  exact ⟨fun h ↦ by simpa using congrArg PEquiv.symm h, fun h ↦ by simp [h]⟩

/-- A partial bijection has nonempty domain if and only if it is not `⊥`. -/
@[simp, grind =]
theorem pequivDom_nonempty_iff (f : S ≃. T) : (pequivDom f).Nonempty ↔ f ≠ ⊥ := by
  rw [Set.nonempty_iff_ne_empty, ne_eq, pequivDom_eq_empty_iff]

/-- A partial bijection has nonempty image if and only if it is not `⊥`. -/
@[simp, grind =]
theorem pequivIm_nonempty_iff (f : S ≃. T) : (pequivIm f).Nonempty ↔ f ≠ ⊥ := by
  rw [Set.nonempty_iff_ne_empty, ne_eq, pequivIm_eq_empty_iff]

/-- Domain of the composition `f.trans g`: `dom (g ∘ f) = f⁻¹(dom g)`. -/
@[simp, grind =]
theorem pequivDom_trans (f : S ≃. T) (g : T ≃. U) :
    pequivDom (f.trans g) = {x | ∃ y, f x = some y ∧ y ∈ pequivDom g} := by
  ext x
  simp [Option.isSome_iff_exists, PEquiv.trans_eq_some]
  tauto

/-- Image of the composition `f.trans g`: `im (g ∘ f) = g(im f)`. -/
@[simp, grind =]
theorem pequivIm_trans (f : S ≃. T) (g : T ≃. U) :
    pequivIm (f.trans g) = {z | ∃ y, y ∈ pequivIm f ∧ g y = some z} := by
  ext z
  simp only [mem_pequivIm, Option.isSome_iff_exists, (f.trans g).eq_some_iff,
    PEquiv.trans_eq_some, Set.mem_ofPred_eq, f.eq_some_iff]
  constructor
  · rintro ⟨x, y, hfx, hgz⟩
    exact ⟨y, ⟨x, hfx⟩, hgz⟩
  · rintro ⟨y, ⟨x, hfx⟩, hgz⟩
    exact ⟨x, y, hfx, hgz⟩

/-- Inverse of a composition reverses order: `(f.trans g).symm = g.symm.trans f.symm`. -/
theorem pequivTrans_symm (f : S ≃. T) (g : T ≃. U) :
    (f.trans g).symm = g.symm.trans f.symm :=
  PEquiv.symm_trans_rev f g

/-- The domain of `f.trans g` is a subset of the domain of `f`. -/
theorem pequivDom_trans_subset (f : S ≃. T) (g : T ≃. U) :
    pequivDom (f.trans g) ⊆ pequivDom f := by
  intro x hx
  rw [pequivDom_trans, Set.mem_ofPred_eq] at hx
  obtain ⟨y, hfx, _⟩ := hx
  exact (mem_pequivDom_iff_exists f x).mpr ⟨y, hfx⟩

/-- The image of `f.trans g` is a subset of the image of `g`. -/
theorem pequivIm_trans_subset (f : S ≃. T) (g : T ≃. U) :
    pequivIm (f.trans g) ⊆ pequivIm g := by
  intro z hz
  rw [pequivIm_trans, Set.mem_ofPred_eq] at hz
  obtain ⟨y, _, hgz⟩ := hz
  exact (mem_pequivIm_iff_exists g z).mpr ⟨y, hgz⟩

/-- Post-composition preserves inclusion of domains. -/
theorem pequivDom_trans_subset_of_subset (f : S ≃. T) {g₁ : T ≃. U} {g₂ : T ≃. V}
    (h : pequivDom g₁ ⊆ pequivDom g₂) :
    pequivDom (f.trans g₁) ⊆ pequivDom (f.trans g₂) := by
  intro x hx
  rw [pequivDom_trans, Set.mem_ofPred_eq] at hx ⊢
  obtain ⟨y, hfx, hy⟩ := hx
  exact ⟨y, hfx, h hy⟩

/-- Post-composition preserves intersection-to-subset inclusions of domains. -/
theorem pequivDom_trans_inter_subset (f : S ≃. T)
    {g₁ : T ≃. U} {g₂ : T ≃. V} {g₃ : T ≃. S₁}
    (h : pequivDom g₁ ∩ pequivDom g₂ ⊆ pequivDom g₃) :
    pequivDom (f.trans g₁) ∩ pequivDom (f.trans g₂) ⊆ pequivDom (f.trans g₃) := by
  rintro x ⟨hx₁, hx₂⟩
  rw [pequivDom_trans, Set.mem_ofPred_eq] at hx₁ hx₂ ⊢
  obtain ⟨y₁, hfx₁, hy₁⟩ := hx₁
  obtain ⟨y₂, hfx₂, hy₂⟩ := hx₂
  have hy : y₁ = y₂ := Option.some.inj (hfx₁.symm.trans hfx₂)
  subst hy
  exact ⟨y₁, hfx₁, h ⟨hy₁, hy₂⟩⟩

/-- Pre-composition preserves inclusion of images. -/
theorem pequivIm_trans_subset_of_subset {f₁ : S₁ ≃. T} {f₂ : S₂ ≃. T} (g : T ≃. U)
    (h : pequivIm f₁ ⊆ pequivIm f₂) :
    pequivIm (f₁.trans g) ⊆ pequivIm (f₂.trans g) := by
  intro z hz
  rw [pequivIm_trans, Set.mem_ofPred_eq] at hz ⊢
  obtain ⟨y, hy, hgz⟩ := hz
  exact ⟨y, h hy, hgz⟩

/-- Pre-composition preserves intersection-to-subset inclusions of images. -/
theorem pequivIm_trans_inter_subset
    {f₁ : S₁ ≃. T} {f₂ : S₂ ≃. T} {f₃ : U ≃. T} (g : T ≃. V)
    (h : pequivIm f₁ ∩ pequivIm f₂ ⊆ pequivIm f₃) :
    pequivIm (f₁.trans g) ∩ pequivIm (f₂.trans g) ⊆ pequivIm (f₃.trans g) := by
  rintro z ⟨hz₁, hz₂⟩
  rw [pequivIm_trans, Set.mem_ofPred_eq] at hz₁ hz₂ ⊢
  obtain ⟨y₁, hy₁, hgy₁⟩ := hz₁
  obtain ⟨y₂, hy₂, hgy₂⟩ := hz₂
  have hy : y₁ = y₂ := g.inj hgy₁ hgy₂
  subst hy
  exact ⟨y₁, h ⟨hy₁, hy₂⟩, hgy₁⟩

/-- A composition `f.trans g` is nonempty if and only if `pequivIm f` and `pequivDom g` are not
disjoint. -/
theorem trans_ne_bot_iff_not_disjoint (f : S ≃. T) (g : T ≃. U) :
    f.trans g ≠ ⊥ ↔ ¬ Disjoint (pequivIm f) (pequivDom g) := by
  rw [← pequivDom_nonempty_iff, Set.not_disjoint_iff]
  constructor
  · rintro ⟨x, hx⟩
    rw [pequivDom_trans, Set.mem_ofPred_eq] at hx
    obtain ⟨y, hfx, hy⟩ := hx
    exact ⟨y, (mem_pequivIm_iff_exists f y).mpr ⟨x, hfx⟩, hy⟩
  · rintro ⟨y, hyf, hyg⟩
    obtain ⟨x, hfx⟩ := (mem_pequivIm_iff_exists f y).mp hyf
    exact ⟨x, by rw [pequivDom_trans, Set.mem_ofPred_eq]; exact ⟨y, hfx, hyg⟩⟩

/-- A sub-identity partial bijection on `S` whose domain is all of `S` equals `PEquiv.refl S`. -/
theorem eq_refl_of_pequivDom_eq_univ {f : S ≃. S} (hle : f ≤ PEquiv.refl S)
    (hdom : pequivDom f = Set.univ) : f = PEquiv.refl S := by
  ext x
  have hx : x ∈ pequivDom f := hdom ▸ Set.mem_univ x
  obtain ⟨y, hy⟩ := (mem_pequivDom_iff_exists f x).mp hx
  have hxy : y ∈ PEquiv.refl S x := hle x y hy
  simp only [PEquiv.refl_apply, Option.mem_def, Option.some.injEq] at hxy
  rw [hy, hxy, PEquiv.refl_apply]

/-- A partial bijection `f : S ≃. S` equals `PEquiv.refl S` if and only if its domain and image
are `Set.univ` and `f x = some x` for every `x : S`. -/
theorem eq_refl_iff (f : S ≃. S) :
    f = PEquiv.refl S ↔
      pequivDom f = Set.univ ∧ pequivIm f = Set.univ ∧ ∀ x : S, f x = some x := by
  refine ⟨fun h ↦ by subst h; simp, ?_⟩
  rintro ⟨_, _, hx⟩
  ext x
  simp [hx x]

/-- Order-dual transport of a partial bijection `f : S ≃. T` to `Tᵒᵈ ≃. Sᵒᵈ`. -/
def pequivDual (f : S ≃. T) : Tᵒᵈ ≃. Sᵒᵈ where
  toFun y := (f.symm (OrderDual.ofDual y)).map OrderDual.toDual
  invFun x := (f (OrderDual.ofDual x)).map OrderDual.toDual
  inv y x := by
    rw [Option.map_eq_some_iff, Option.map_eq_some_iff]
    constructor
    · rintro ⟨a, ha, hay⟩
      refine ⟨OrderDual.ofDual x, ?_, rfl⟩
      rw [← hay]
      exact f.eq_some_iff.mpr ha
    · rintro ⟨b, hb, hbx⟩
      refine ⟨OrderDual.ofDual y, ?_, rfl⟩
      rw [← hbx]
      exact f.eq_some_iff.mp hb

/-- Forward evaluation of `pequivDual`. -/
@[simp, grind =]
theorem pequivDual_apply (f : S ≃. T) (y : Tᵒᵈ) :
    pequivDual f y = (f.symm (OrderDual.ofDual y)).map OrderDual.toDual := by
  rfl

/-- Inverse of `pequivDual`. -/
@[simp, grind =]
theorem pequivDual_symm (f : S ≃. T) :
    (pequivDual f).symm = pequivDual f.symm := by
  rfl

/-- Domain of `pequivDual f`. -/
@[simp, grind =]
theorem pequivDom_pequivDual (f : S ≃. T) :
    pequivDom (pequivDual f) = OrderDual.ofDual ⁻¹' pequivIm f := by
  ext y
  simp

/-- Image of `pequivDual f`. -/
@[simp, grind =]
theorem pequivIm_pequivDual (f : S ≃. T) :
    pequivIm (pequivDual f) = OrderDual.ofDual ⁻¹' pequivDom f := by
  ext x
  simp

/-- `pequivDual` sends `PEquiv.refl S` to `PEquiv.refl Sᵒᵈ`. -/
@[simp, grind =]
theorem pequivDual_refl (S : Type*) :
    pequivDual (PEquiv.refl S) = PEquiv.refl Sᵒᵈ := by
  ext y
  simp

/-- `pequivDual` sends `⊥` to `⊥`. -/
@[simp, grind =]
theorem pequivDual_bot (S T : Type*) :
    pequivDual (⊥ : S ≃. T) = ⊥ := by
  ext y
  simp

/-- `pequivDual` reverses composition of partial bijections. -/
@[simp, grind =]
theorem pequivDual_trans (f : S ≃. T) (g : T ≃. U) :
    pequivDual (f.trans g) = (pequivDual g).trans (pequivDual f) := by
  ext z w
  simp only [pequivDual_apply, PEquiv.symm_trans_rev, PEquiv.trans_eq_some,
    Option.map_eq_some_iff]
  constructor
  · rintro ⟨u, ⟨v, hgv, hfu⟩, huw⟩
    exact ⟨OrderDual.toDual v, ⟨v, hgv, rfl⟩, ⟨u, hfu, huw⟩⟩
  · rintro ⟨y, ⟨v, hgv, rfl⟩, ⟨u, hfu, huw⟩⟩
    exact ⟨u, ⟨v, hgv, hfu⟩, huw⟩

/-- Double dual of a partial bijection recovers the original partial bijection. -/
@[simp, grind =]
theorem pequivDual_pequivDual (f : S ≃. T) :
    pequivDual (pequivDual f) = f := by
  ext x y
  simp only [pequivDual_apply, pequivDual_symm, Option.map_eq_some_iff]
  constructor
  · rintro ⟨a, ⟨b, hfb, rfl⟩, hax⟩
    rw [← hax]
    exact hfb
  · intro hfx
    exact ⟨OrderDual.toDual y, ⟨y, hfx, rfl⟩, rfl⟩

/-- `pequivDual` is injective. -/
theorem pequivDual_injective {S T : Type*} :
    Function.Injective (pequivDual (S := S) (T := T)) := by
  intro f g h
  have hsymm : f.symm = g.symm := by
    ext y a
    have hy := PEquiv.ext_iff.mp h (OrderDual.toDual y)
    simp only [pequivDual_apply, OrderDual.ofDual_toDual] at hy
    rw [Option.map_injective OrderDual.toDual.injective hy]
  simpa using congrArg PEquiv.symm hsymm

/-- `pequivDual f = ⊥` iff `f = ⊥`. -/
@[simp]
theorem pequivDual_eq_bot_iff {S T : Type*} (f : S ≃. T) :
    pequivDual f = ⊥ ↔ f = ⊥ :=
  ⟨fun h ↦ pequivDual_injective (h.trans (pequivDual_bot S T).symm), fun h ↦ by simp [h]⟩

end PartialBijections

/-! ### Partial Lattice Isomorphisms -/

section PartialLatticeIso

/-- A partial bijection `f : L₁ ≃. L₂` between lattices is a partial lattice isomorphism if
`pequivDom f` is an order filter of `L₁`, `pequivIm f` is an order ideal of `L₂`, and `f`
preserves and reflects `≤` on pairs of elements in its domain. -/
def IsPartialLatticeIso {L₁ L₂ : Type*} [Lattice L₁] [Lattice L₂] (f : L₁ ≃. L₂) : Prop :=
  Order.IsPFilter (pequivDom f) ∧
    Order.IsIdeal (pequivIm f) ∧
    ∀ {a b : L₁} {a' b' : L₂}, f a = some a' → f b = some b' → (a ≤ b ↔ a' ≤ b')

/-- Definitional unfolding of `IsPartialLatticeIso`. -/
theorem isPartialLatticeIso_def {L₁ L₂ : Type*} [Lattice L₁] [Lattice L₂] (f : L₁ ≃. L₂) :
    IsPartialLatticeIso f ↔
      Order.IsPFilter (pequivDom f) ∧
        Order.IsIdeal (pequivIm f) ∧
        ∀ {a b : L₁} {a' b' : L₂}, f a = some a' → f b = some b' → (a ≤ b ↔ a' ≤ b') := by
  rfl

/-- Characterization of `IsPartialLatticeIso`. -/
@[simp, grind =]
theorem isPartialLatticeIso_iff {L₁ L₂ : Type*} [Lattice L₁] [Lattice L₂] (f : L₁ ≃. L₂) :
    IsPartialLatticeIso f ↔
      Order.IsPFilter (pequivDom f) ∧
        Order.IsIdeal (pequivIm f) ∧
        ∀ {a b : L₁} {a' b' : L₂}, f a = some a' → f b = some b' → (a ≤ b ↔ a' ≤ b') := by
  rfl

/-- Constructor for `IsPartialLatticeIso`. -/
theorem IsPartialLatticeIso.mk' {L₁ L₂ : Type*} [Lattice L₁] [Lattice L₂] {f : L₁ ≃. L₂}
    (hdom : Order.IsPFilter (pequivDom f)) (him : Order.IsIdeal (pequivIm f))
    (hle : ∀ {a b : L₁} {a' b' : L₂}, f a = some a' → f b = some b' → (a ≤ b ↔ a' ≤ b')) :
    IsPartialLatticeIso f :=
  ⟨hdom, him, hle⟩

/-- The domain of a partial lattice isomorphism is an order filter. -/
theorem IsPartialLatticeIso.isPFilter_dom {L₁ L₂ : Type*} [Lattice L₁] [Lattice L₂]
    {f : L₁ ≃. L₂} (hf : IsPartialLatticeIso f) : Order.IsPFilter (pequivDom f) :=
  hf.1

/-- The image of a partial lattice isomorphism is an order ideal. -/
theorem IsPartialLatticeIso.isIdeal_im {L₁ L₂ : Type*} [Lattice L₁] [Lattice L₂]
    {f : L₁ ≃. L₂} (hf : IsPartialLatticeIso f) : Order.IsIdeal (pequivIm f) :=
  hf.2.1

/-- A partial lattice isomorphism preserves and reflects `≤` on defined elements. -/
theorem IsPartialLatticeIso.le_iff_le {L₁ L₂ : Type*} [Lattice L₁] [Lattice L₂]
    {f : L₁ ≃. L₂} (hf : IsPartialLatticeIso f) {a b : L₁} {a' b' : L₂}
    (ha : f a = some a') (hb : f b = some b') : a ≤ b ↔ a' ≤ b' :=
  hf.2.2 ha hb

/-- Every partial lattice isomorphism is nonempty (`f ≠ ⊥`). -/
theorem IsPartialLatticeIso.ne_bot {L₁ L₂ : Type*} [Lattice L₁] [Lattice L₂]
    {f : L₁ ≃. L₂} (hf : IsPartialLatticeIso f) : f ≠ ⊥ :=
  (pequivDom_nonempty_iff f).mp hf.isPFilter_dom.toPFilter.nonempty

/-- In a bounded domain lattice, `⊤` belongs to the domain of any partial lattice isomorphism. -/
theorem IsPartialLatticeIso.top_mem_dom {L₁ L₂ : Type*} [Lattice L₁] [BoundedOrder L₁] [Lattice L₂]
    {f : L₁ ≃. L₂} (hf : IsPartialLatticeIso f) : (⊤ : L₁) ∈ pequivDom f :=
  hf.isPFilter_dom.toPFilter.top_mem

/-- In a bounded codomain lattice, `⊥` belongs to the image of any partial lattice isomorphism. -/
theorem IsPartialLatticeIso.bot_mem_im {L₁ L₂ : Type*} [Lattice L₁] [Lattice L₂] [BoundedOrder L₂]
    {f : L₁ ≃. L₂} (hf : IsPartialLatticeIso f) : (⊥ : L₂) ∈ pequivIm f :=
  hf.isIdeal_im.toIdeal.bot_mem

/-- A partial lattice isomorphism preserves binary joins on elements in its domain. -/
theorem IsPartialLatticeIso.map_sup {L₁ L₂ : Type*} [Lattice L₁] [Lattice L₂]
    {f : L₁ ≃. L₂} (hf : IsPartialLatticeIso f) {a b : L₁} {a' b' : L₂}
    (ha : f a = some a') (hb : f b = some b') :
    f (a ⊔ b) = some (a' ⊔ b') := by
  have ha_dom : a ∈ pequivDom f := (mem_pequivDom_iff_exists f a).mpr ⟨a', ha⟩
  have hab_dom : a ⊔ b ∈ pequivDom f := hf.isPFilter_dom.toPFilter.mem_of_le le_sup_left ha_dom
  obtain ⟨c', hc⟩ := (mem_pequivDom_iff_exists f (a ⊔ b)).mp hab_dom
  have hc_im : c' ∈ pequivIm f := (mem_pequivIm_iff_exists f c').mpr ⟨a ⊔ b, hc⟩
  have hle₁ : a' ⊔ b' ≤ c' :=
    sup_le ((hf.le_iff_le ha hc).mp le_sup_left) ((hf.le_iff_le hb hc).mp le_sup_right)
  have hab'_im : a' ⊔ b' ∈ pequivIm f := hf.isIdeal_im.toIdeal.lower hle₁ hc_im
  obtain ⟨d, hd⟩ := (mem_pequivIm_iff_exists f (a' ⊔ b')).mp hab'_im
  have hd_ge : a ⊔ b ≤ d :=
    sup_le ((hf.le_iff_le ha hd).mpr le_sup_left) ((hf.le_iff_le hb hd).mpr le_sup_right)
  have hle₂ : c' ≤ a' ⊔ b' := (hf.le_iff_le hc hd).mp hd_ge
  rw [hc, le_antisymm hle₂ hle₁]

/-- A partial lattice isomorphism preserves binary meets on elements in its domain. -/
theorem IsPartialLatticeIso.map_inf {L₁ L₂ : Type*} [Lattice L₁] [Lattice L₂]
    {f : L₁ ≃. L₂} (hf : IsPartialLatticeIso f) {a b : L₁} {a' b' : L₂}
    (ha : f a = some a') (hb : f b = some b') :
    f (a ⊓ b) = some (a' ⊓ b') := by
  have ha_dom : a ∈ pequivDom f := (mem_pequivDom_iff_exists f a).mpr ⟨a', ha⟩
  have hb_dom : b ∈ pequivDom f := (mem_pequivDom_iff_exists f b).mpr ⟨b', hb⟩
  have hab_dom : a ⊓ b ∈ pequivDom f := hf.isPFilter_dom.toPFilter.inf_mem ha_dom hb_dom
  obtain ⟨c', hc⟩ := (mem_pequivDom_iff_exists f (a ⊓ b)).mp hab_dom
  have hle₁ : c' ≤ a' ⊓ b' :=
    le_inf ((hf.le_iff_le hc ha).mp inf_le_left) ((hf.le_iff_le hc hb).mp inf_le_right)
  have ha'_im : a' ∈ pequivIm f := (mem_pequivIm_iff_exists f a').mpr ⟨a, ha⟩
  have hab'_im : a' ⊓ b' ∈ pequivIm f := hf.isIdeal_im.toIdeal.lower inf_le_left ha'_im
  obtain ⟨d, hd⟩ := (mem_pequivIm_iff_exists f (a' ⊓ b')).mp hab'_im
  have hd_le : d ≤ a ⊓ b :=
    le_inf ((hf.le_iff_le hd ha).mpr inf_le_left) ((hf.le_iff_le hd hb).mpr inf_le_right)
  have hle₂ : a' ⊓ b' ≤ c' := (hf.le_iff_le hd hc).mp hd_le
  rw [hc, le_antisymm hle₁ hle₂]

/-- The identity partial bijection on a nonempty lattice is a partial lattice isomorphism. -/
theorem IsPartialLatticeIso.refl (L : Type*) [Lattice L] [Nonempty L] :
    IsPartialLatticeIso (PEquiv.refl L) := by
  let ⟨x₀⟩ := ‹Nonempty L›
  refine ⟨?_, ?_, ?_⟩
  · rw [pequivDom_refl]
    exact Order.IsPFilter.of_def ⟨x₀, Set.mem_univ _⟩
      (fun x _ y _ ↦ ⟨x ⊓ y, Set.mem_univ _, inf_le_left, inf_le_right⟩)
      (@fun x y _ _ ↦ Set.mem_univ y)
  · rw [pequivIm_refl]
    exact ⟨@fun x y _ _ ↦ Set.mem_univ y, ⟨x₀, Set.mem_univ _⟩,
      fun x _ y _ ↦ ⟨x ⊔ y, Set.mem_univ _, le_sup_left, le_sup_right⟩⟩
  · intro a b a' b' ha hb
    simp only [PEquiv.refl_apply, Option.some.injEq] at ha hb
    subst ha hb
    exact Iff.rfl

/-- If `PEquiv.refl L ≠ ⊥`, then `PEquiv.refl L` is a partial lattice isomorphism. -/
theorem IsPartialLatticeIso.of_refl_ne_bot {L : Type*} [Lattice L]
    (hne : (PEquiv.refl L : L ≃. L) ≠ ⊥) : IsPartialLatticeIso (PEquiv.refl L) := by
  obtain ⟨x₀, _⟩ := (pequivDom_nonempty_iff _).mpr hne
  have : Nonempty L := ⟨x₀⟩
  exact IsPartialLatticeIso.refl L

/-- Order-dual transport of a partial lattice isomorphism `f : L₁ ≃. L₂` to
`pequivDual f : L₂ᵒᵈ ≃. L₁ᵒᵈ`. -/
theorem IsPartialLatticeIso.dual {L₁ L₂ : Type*} [Lattice L₁] [Lattice L₂]
    {f : L₁ ≃. L₂} (hf : IsPartialLatticeIso f) :
    IsPartialLatticeIso (pequivDual f) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [pequivDom_pequivDual]
    exact hf.isIdeal_im
  · rw [pequivIm_pequivDual]
    exact hf.isPFilter_dom
  · intro a b a' b' ha hb
    rw [pequivDual_apply, Option.map_eq_some_iff] at ha hb
    obtain ⟨u, hu, rfl⟩ := ha
    obtain ⟨v, hv, rfl⟩ := hb
    rw [f.eq_some_iff] at hu hv
    exact OrderDual.toDual_le_toDual.symm.trans (hf.le_iff_le hv hu).symm

/-- Order-dual equivalence for `IsPartialLatticeIso`. -/
theorem isPartialLatticeIso_dual_iff {L₁ L₂ : Type*} [Lattice L₁] [Lattice L₂] (f : L₁ ≃. L₂) :
    IsPartialLatticeIso (pequivDual f) ↔ IsPartialLatticeIso f := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.dual⟩
  have h' := h.dual
  refine ⟨?_, ?_, ?_⟩
  · have hdom : pequivDom (pequivDual (pequivDual f)) = pequivDom f := by
      rw [pequivDual_pequivDual]
      rfl
    rw [← hdom]
    exact h'.isPFilter_dom
  · have him : pequivIm (pequivDual (pequivDual f)) = pequivIm f := by
      rw [pequivDual_pequivDual]
      rfl
    rw [← him]
    exact h'.isIdeal_im
  · intro a b a' b' ha hb
    have ha' : (pequivDual (pequivDual f)) a = some a' := by
      rw [pequivDual_pequivDual]
      exact ha
    have hb' : (pequivDual (pequivDual f)) b = some b' := by
      rw [pequivDual_pequivDual]
      exact hb
    exact h'.le_iff_le ha' hb'

private theorem isPFilter_dom_trans {L₁ L₂ L₃ : Type*} [Lattice L₁] [Lattice L₂] [Lattice L₃]
    {f : L₁ ≃. L₂} {g : L₂ ≃. L₃} (hf : IsPartialLatticeIso f) (hg : IsPartialLatticeIso g)
    (hne : f.trans g ≠ ⊥) : Order.IsPFilter (pequivDom (f.trans g)) := by
  refine Order.IsPFilter.of_def ((pequivDom_nonempty_iff _).mpr hne) ?_ ?_
  · intro x₁ hx₁ x₂ hx₂
    rw [pequivDom_trans, Set.mem_ofPred_eq] at hx₁ hx₂
    obtain ⟨u₁, hfx₁, hu₁⟩ := hx₁
    obtain ⟨u₂, hfx₂, hu₂⟩ := hx₂
    refine ⟨x₁ ⊓ x₂, ?_, inf_le_left, inf_le_right⟩
    rw [pequivDom_trans, Set.mem_ofPred_eq]
    exact ⟨u₁ ⊓ u₂, hf.map_inf hfx₁ hfx₂, hg.isPFilter_dom.toPFilter.inf_mem hu₁ hu₂⟩
  · intro x y hxy hx
    rw [pequivDom_trans, Set.mem_ofPred_eq] at hx ⊢
    obtain ⟨u, hfx, hu⟩ := hx
    have hx_dom : x ∈ pequivDom f := (mem_pequivDom_iff_exists f x).mpr ⟨u, hfx⟩
    have hy_dom : y ∈ pequivDom f := hf.isPFilter_dom.toPFilter.mem_of_le hxy hx_dom
    obtain ⟨v, hfy⟩ := (mem_pequivDom_iff_exists f y).mp hy_dom
    exact ⟨v, hfy, hg.isPFilter_dom.toPFilter.mem_of_le ((hf.le_iff_le hfx hfy).mp hxy) hu⟩

/-- Composition of partial lattice isomorphisms is a partial lattice isomorphism whenever the
composition is nonempty (`f.trans g ≠ ⊥`). -/
theorem IsPartialLatticeIso.trans {L₁ L₂ L₃ : Type*} [Lattice L₁] [Lattice L₂] [Lattice L₃]
    {f : L₁ ≃. L₂} {g : L₂ ≃. L₃} (hf : IsPartialLatticeIso f) (hg : IsPartialLatticeIso g)
    (hne : f.trans g ≠ ⊥) : IsPartialLatticeIso (f.trans g) := by
  refine ⟨isPFilter_dom_trans hf hg hne, ?_, ?_⟩
  · have hne_dual : (pequivDual g).trans (pequivDual f) ≠ ⊥ := by
      rw [← pequivDual_trans]
      intro hbot
      apply hne
      have hbot' : pequivDual (pequivDual (f.trans g)) = ⊥ := by
        rw [hbot, pequivDual_bot]
      rwa [pequivDual_pequivDual] at hbot'
    have hp := isPFilter_dom_trans hg.dual hf.dual hne_dual
    rw [← pequivDual_trans, pequivDom_pequivDual] at hp
    exact hp
  · intro a b a'' b'' ha hb
    rw [PEquiv.trans_eq_some] at ha hb
    obtain ⟨a', ha₁, ha₂⟩ := ha
    obtain ⟨b', hb₁, hb₂⟩ := hb
    exact (hf.le_iff_le ha₁ hb₁).trans (hg.le_iff_le ha₂ hb₂)

end PartialLatticeIso

end Papers.arxiv_2504_05507
