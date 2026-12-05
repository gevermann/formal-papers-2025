module

/- Source paper attribution (adapted work):
   Adapted from: Mustafa Topkara and A. Muhammed Uludağ,
   "Equivariant Modular Functions and Quantizations of Continued Fractions",
   arXiv:2509.06036 (v1), https://arxiv.org/abs/2509.06036.
   Copyright (c) 2025 Mustafa Topkara and A. Muhammed Uludağ, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4
   formalization adapted from the preprint; no endorsement by the original
   authors is implied.
-/

public import Mathlib.Algebra.Group.Action.End
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.GroupTheory.GroupAction.Hom

/-!
# Equivariant Pairs and the Transitive Stabilizer Criterion

Given left actions of monoids or groups $G$ on $X$ and $H$ on $Y$, a homomorphism
$\Psi : G \to H$ and a map $\psi : X \to Y$ form an *equivariant pair* if
$\psi(g \cdot x) = \Psi(g) \cdot \psi(x)$ for all $g \in G$ and $x \in X$.

This module develops the general theory of equivariant pairs (`MulAction.IsEquivariantPair`),
including composition, subgroup restriction, conjugation transfer under post-composition by an
$H$-action, fixed-point and stabilizer preservation, non-existence obstructions, and the existence
and uniqueness criterion on transitive $G$-sets via point stabilizers.

## Main declarations

* `MulAction.IsEquivariantPair`: predicate that $(\Psi, \psi)$ satisfies
  $\psi(g \cdot x) = \Psi(g) \cdot \psi(x)$ for all $g \in G$ and $x \in X$.
* `MulAction.isEquivariantPair_id_iff`: specialization to $\Psi = \mathrm{id}_G$ and bridge to
  bundled `MulActionHom` (`X →[G] Y`).
* `MulAction.IsEquivariantPair.comp`, `MulAction.IsEquivariantPair.conj_smul`,
  `MulAction.IsEquivariantPair.restrictSubgroup`: closure under composition, left translation on
  the target accompanied by inner conjugation on $H$, and restriction to subgroups of $G$.
* `MulAction.isEquivariantPair_toPermHom_iff`: equivalence between equivariance for $\Psi : G \to H$
  and equivariance for the induced permutation representation $G \to \mathrm{Perm}(Y)$.
* `MulAction.IsEquivariantPair.smul_eq_of_smul_eq`,
  `MulAction.IsEquivariantPair.map_stabilizer_le`,
  `MulAction.not_exists_isEquivariantPair_of_no_fixedPoint`: fixed-point and stabilizer
  preservation, together with the fixed-point obstruction to the existence of equivariant maps.
* `MulAction.inducedEquivariantMap`: canonical $\Psi$-equivariant map $X \to Y$ sending $x_0$ to
  $y_0$ on a pretransitive $G$-set when $\Psi(\mathrm{Stab}_G(x_0)) \le \mathrm{Stab}_H(y_0)$.
* `MulAction.exists_isEquivariantPair_iff`, `MulAction.existsUnique_isEquivariantPair_iff`,
  `MulAction.existsUnique_isEquivariantPair_perm_iff`: necessary and sufficient stabilizer
  condition for the existence and uniqueness of $\psi : X \to Y$ with $\psi(x_0) = y_0$ and
  $(\Psi, \psi)$ equivariant.
* `MulAction.equivariantMapEquivFixedPoint`,
  `MulAction.map_stabilizer_le_iff_smul_eq_of_zpowers`,
  `MulAction.equivariantMapEquivFixedByOfZPowers`: bijection between $\Psi$-equivariant maps and
  stabilizer-fixed target points via evaluation at $x_0$, with reduction to single-generator fixed
  points when $\mathrm{Stab}_G(x_0)$ is cyclic.

## Source correspondence

* Section 1.1 (`Equivariant functions`), Condition `\label{setting}` (Eq. (1)):
  `MulAction.IsEquivariantPair`, `MulAction.isEquivariantPair_id_iff`,
  `MulAction.isEquivariantPair_toPermHom_iff`.
* Section 1.1, fixed-point observation (line 107):
  `MulAction.IsEquivariantPair.smul_eq_of_smul_eq`,
  `MulAction.not_exists_isEquivariantPair_of_no_fixedPoint`.
* Section 3, transitive uniqueness and stabilizer inclusion (lines 1016–1027):
  `MulAction.IsEquivariantPair.eq_of_apply_eq`, `MulAction.IsEquivariantPair.map_stabilizer_le`.
* Section 3, Lemma 3.1 (`\label{lem:stabilizer}`, lines 1028–1036) in `arXiv:2509.06036v1`:
  `MulAction.inducedEquivariantMap`, `MulAction.exists_isEquivariantPair_iff`,
  `MulAction.existsUnique_isEquivariantPair_iff`,
  `MulAction.existsUnique_isEquivariantPair_perm_iff`,
  `MulAction.equivariantMapEquivFixedPoint`.
-/

public section

namespace Papers.arxiv_2509_06036

open MulAction

namespace MulAction

section Monoid

variable {G H X Y : Type*} [Monoid G] [Monoid H] [MulAction G X] [MulAction H Y]

/-- A monoid homomorphism `Ψ : G →* H` and a map `ψ : X → Y` between left actions of `G` on `X`
and `H` on `Y` form an equivariant pair if `ψ (g • x) = Ψ g • ψ x` for all `g : G` and `x : X`. -/
def IsEquivariantPair (Ψ : G →* H) (ψ : X → Y) : Prop :=
  ∀ (g : G) (x : X), ψ (g • x) = Ψ g • ψ x

theorem isEquivariantPair_def (Ψ : G →* H) (ψ : X → Y) :
    IsEquivariantPair Ψ ψ = ∀ (g : G) (x : X), ψ (g • x) = Ψ g • ψ x := by
  rfl

@[grind =]
theorem isEquivariantPair_iff {Ψ : G →* H} {ψ : X → Y} :
    IsEquivariantPair Ψ ψ ↔ ∀ (g : G) (x : X), ψ (g • x) = Ψ g • ψ x := by
  rfl

/-- An equivariant pair `(Ψ, ψ)` intertwines the left `G`-action on `X` with the left `H`-action
on `Y` via `Ψ`. -/
theorem IsEquivariantPair.map_smul {Ψ : G →* H} {ψ : X → Y} (h : IsEquivariantPair Ψ ψ)
    (g : G) (x : X) : ψ (g • x) = Ψ g • ψ x :=
  h g x

/-- Bundle an unbundled map `ψ : X → Y` satisfying `IsEquivariantPair Ψ ψ` as a `MulActionHom`
over `Ψ`. -/
def IsEquivariantPair.toMulActionHom {Ψ : G →* H} {ψ : X → Y} (h : IsEquivariantPair Ψ ψ) :
    X →ₑ[Ψ] Y where
  toFun := ψ
  map_smul' := h

@[simp, grind =]
theorem IsEquivariantPair.coe_toMulActionHom {Ψ : G →* H} {ψ : X → Y}
    (h : IsEquivariantPair Ψ ψ) : ⇑h.toMulActionHom = ψ := by
  rfl

@[simp, grind =]
theorem IsEquivariantPair.toMulActionHom_apply {Ψ : G →* H} {ψ : X → Y}
    (h : IsEquivariantPair Ψ ψ) (x : X) : h.toMulActionHom x = ψ x := by
  rfl

@[simp, grind =]
theorem isEquivariantPair_coe_mulActionHom (Ψ : G →* H) (f : X →ₑ[Ψ] Y) :
    IsEquivariantPair Ψ f :=
  f.map_smul'

/-- A map `ψ : X → Y` forms an equivariant pair with `Ψ : G →* H` if and only if it is the
underlying function of a bundled `MulActionHom` over `Ψ`. -/
theorem isEquivariantPair_iff_exists_mulActionHom {Ψ : G →* H} {ψ : X → Y} :
    IsEquivariantPair Ψ ψ ↔ ∃ f : X →ₑ[Ψ] Y, ⇑f = ψ :=
  ⟨fun h ↦ ⟨h.toMulActionHom, rfl⟩, fun ⟨f, hf⟩ ↦ hf ▸ isEquivariantPair_coe_mulActionHom Ψ f⟩

/-- Composing two equivariant pairs `(Ψ₁, ψ₁)` and `(Ψ₂, ψ₂)` yields an equivariant pair
`(Ψ₂.comp Ψ₁, ψ₂ ∘ ψ₁)`. -/
theorem IsEquivariantPair.comp {K Z : Type*} [Monoid K] [MulAction K Z]
    {Ψ₂ : H →* K} {ψ₂ : Y → Z} {Ψ₁ : G →* H} {ψ₁ : X → Y}
    (h₂ : IsEquivariantPair Ψ₂ ψ₂) (h₁ : IsEquivariantPair Ψ₁ ψ₁) :
    IsEquivariantPair (Ψ₂.comp Ψ₁) (ψ₂ ∘ ψ₁) := fun g x ↦ by
  simp only [Function.comp_apply, MonoidHom.coe_comp, h₁.map_smul, h₂.map_smul]

/-- If `(Ψ, ψ)` is an equivariant pair and `g : G` fixes `x : X`, then `Ψ g` fixes `ψ x`. -/
theorem IsEquivariantPair.smul_eq_of_smul_eq {Ψ : G →* H} {ψ : X → Y}
    (h : IsEquivariantPair Ψ ψ) {g : G} {x : X} (hx : g • x = x) :
    Ψ g • ψ x = ψ x := by
  rw [← h.map_smul, hx]

/-- If `g : G` fixes a point `x₀ : X` while `Ψ g` has no fixed point in `Y`, then no map
`ψ : X → Y` forms an equivariant pair with `Ψ`. -/
theorem not_exists_isEquivariantPair_of_no_fixedPoint {Ψ : G →* H} {g : G} {x₀ : X}
    (hx₀ : g • x₀ = x₀) (hy : ∀ y : Y, Ψ g • y ≠ y) :
    ¬∃ ψ : X → Y, IsEquivariantPair Ψ ψ := by
  rintro ⟨ψ, hψ⟩
  exact hy (ψ x₀) (hψ.smul_eq_of_smul_eq hx₀)

/-- On a pretransitive left `G`-set `X`, a `Ψ`-equivariant map `ψ : X → Y` is uniquely determined
by its value at any single point `x₀ : X`. -/
theorem IsEquivariantPair.eq_of_apply_eq [IsPretransitive G X] {Ψ : G →* H} {ψ₁ ψ₂ : X → Y}
    (h₁ : IsEquivariantPair Ψ ψ₁) (h₂ : IsEquivariantPair Ψ ψ₂) {x₀ : X}
    (hx₀ : ψ₁ x₀ = ψ₂ x₀) : ψ₁ = ψ₂ := by
  ext x
  obtain ⟨g, rfl⟩ := exists_smul_eq G x₀ x
  rw [h₁.map_smul, h₂.map_smul, hx₀]

end Monoid

section MonoidId

/-- The identity map on a left `G`-set forms an equivariant pair with `MonoidHom.id G`. -/
@[simp, grind =]
theorem isEquivariantPair_id (G X : Type*) [Monoid G] [MulAction G X] :
    IsEquivariantPair (MonoidHom.id G) (id : X → X) := fun _ _ ↦ rfl

variable {G X Y : Type*} [Monoid G] [MulAction G X] [MulAction G Y]

/-- A map `ψ : X → Y` between left `G`-sets forms an equivariant pair with `MonoidHom.id G` if and
only if `ψ (g • x) = g • ψ x` for all `g : G` and `x : X`. -/
@[grind =]
theorem isEquivariantPair_id_iff {ψ : X → Y} :
    IsEquivariantPair (MonoidHom.id G) ψ ↔ ∀ (g : G) (x : X), ψ (g • x) = g • ψ x :=
  Iff.rfl

@[simp, grind =]
theorem isEquivariantPair_id_coe_mulActionHom (f : X →[G] Y) :
    IsEquivariantPair (MonoidHom.id G) f :=
  f.map_smul'

/-- A map `ψ : X → Y` between left `G`-sets forms an equivariant pair with `MonoidHom.id G` if and
only if it arises from a bundled `G`-equivariant map `X →[G] Y`. -/
theorem isEquivariantPair_id_iff_exists_mulActionHom {ψ : X → Y} :
    IsEquivariantPair (MonoidHom.id G) ψ ↔ ∃ f : X →[G] Y, ⇑f = ψ :=
  ⟨fun h ↦ ⟨⟨ψ, h⟩, rfl⟩, fun ⟨f, hf⟩ ↦ hf ▸ isEquivariantPair_id_coe_mulActionHom f⟩

end MonoidId

section SubgroupRestrict

variable {G H X Y : Type*} [Group G] [Monoid H] [MulAction G X] [MulAction H Y]

/-- Restricting an equivariant pair `(Ψ, ψ)` along a subgroup `K : Subgroup G` yields an
equivariant pair `(Ψ.comp K.subtype, ψ)` for the restricted action of `K` on `X`. -/
theorem IsEquivariantPair.restrictSubgroup {Ψ : G →* H} {ψ : X → Y}
    (h : IsEquivariantPair Ψ ψ) (K : Subgroup G) :
    IsEquivariantPair (Ψ.comp K.subtype) ψ := fun k x ↦
  h k x

end SubgroupRestrict

section TargetGroup

/-- Left action by a fixed element `m : H` on `Y` forms an equivariant pair with inner conjugation
`(MulAut.conj m : H →* H)`. -/
@[simp, grind =]
theorem isEquivariantPair_conj_smul {H : Type*} (Y : Type*) [Group H] [MulAction H Y] (m : H) :
    IsEquivariantPair (MulAut.conj m : H →* H) (fun y : Y ↦ m • y) := fun h y ↦ by
  simp only [MonoidHom.coe_ofClass, MulAut.conj_apply, mul_smul, inv_smul_smul]

variable {G H X Y : Type*} [Monoid G] [Group H] [MulAction G X] [MulAction H Y]

/-- Post-composing an equivariant pair `(Ψ, ψ)` with left action by `m : H` on `Y` yields an
equivariant pair with `(MulAut.conj m : H →* H).comp Ψ`. -/
theorem IsEquivariantPair.conj_smul {Ψ : G →* H} {ψ : X → Y} (h : IsEquivariantPair Ψ ψ)
    (m : H) : IsEquivariantPair ((MulAut.conj m : H →* H).comp Ψ) (fun x ↦ m • ψ x) :=
  (isEquivariantPair_conj_smul Y m).comp h

/-- Post-composing `ψ : X → Y` with `m • ·` forms an equivariant pair with
`(MulAut.conj m : H →* H).comp Ψ` if and only if `(Ψ, ψ)` is an equivariant pair. -/
@[simp]
theorem isEquivariantPair_conj_smul_iff (Ψ : G →* H) (ψ : X → Y) (m : H) :
    IsEquivariantPair ((MulAut.conj m : H →* H).comp Ψ) (fun x ↦ m • ψ x) ↔
      IsEquivariantPair Ψ ψ := by
  refine ⟨fun h g x ↦ ?_, fun h ↦ h.conj_smul m⟩
  have hm := h.conj_smul m⁻¹ g x
  simpa only [inv_smul_smul, MonoidHom.coe_comp, Function.comp_apply, MonoidHom.coe_ofClass,
    MulAut.conj_apply, inv_inv, mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left,
    inv_mul_cancel, mul_one] using hm

/-- Equivariance of `ψ : X → Y` with respect to `Ψ : G →* H` is equivalent to equivariance with
respect to the induced permutation representation `(toPermHom H Y).comp Ψ : G →* Equiv.Perm Y`. -/
@[simp, grind =]
theorem isEquivariantPair_toPermHom_iff (Ψ : G →* H) (ψ : X → Y) :
    IsEquivariantPair ((toPermHom H Y).comp Ψ) ψ ↔ IsEquivariantPair Ψ ψ := by
  rfl

end TargetGroup

section Stabilizer

variable {G H X Y : Type*} [Group G] [Group H] [MulAction G X] [MulAction H Y]

/-- If `(Ψ, ψ)` is an equivariant pair and `g` belongs to `stabilizer G x`, then `Ψ g` belongs to
`stabilizer H (ψ x)`. -/
theorem IsEquivariantPair.mem_stabilizer_map_of_mem_stabilizer {Ψ : G →* H} {ψ : X → Y}
    (h : IsEquivariantPair Ψ ψ) {g : G} {x : X} (hg : g ∈ stabilizer G x) :
    Ψ g ∈ stabilizer H (ψ x) :=
  h.smul_eq_of_smul_eq hg

/-- Every equivariant pair `(Ψ, ψ)` maps the stabilizer of `x` in `G` into the stabilizer of
`ψ x` in `H`. -/
theorem IsEquivariantPair.map_stabilizer_le {Ψ : G →* H} {ψ : X → Y}
    (h : IsEquivariantPair Ψ ψ) (x : X) :
    (stabilizer G x).map Ψ ≤ stabilizer H (ψ x) := by
  rw [Subgroup.map_le_iff_le_comap]
  intro g hg
  exact h.mem_stabilizer_map_of_mem_stabilizer hg

/-- When the stabilizer of `x₀` in `G` is the cyclic subgroup generated by `a : G`, the image of
`stabilizer G x₀` under `Ψ` lies in `stabilizer H y₀` if and only if `Ψ a` fixes `y₀`. -/
theorem map_stabilizer_le_iff_smul_eq_of_zpowers (Ψ : G →* H) {x₀ : X} {a : G}
    (hstab : stabilizer G x₀ = Subgroup.zpowers a) (y₀ : Y) :
    (stabilizer G x₀).map Ψ ≤ stabilizer H y₀ ↔ Ψ a • y₀ = y₀ := by
  rw [hstab, Subgroup.map_le_iff_le_comap, Subgroup.zpowers_le, Subgroup.mem_comap,
    mem_stabilizer_iff]

private lemma smul_eq_of_smul_eq_of_map_stabilizer_le {Ψ : G →* H} {x₀ : X} {y₀ : Y}
    (hstab : (stabilizer G x₀).map Ψ ≤ stabilizer H y₀) {g₁ g₂ : G}
    (hg : g₁ • x₀ = g₂ • x₀) : Ψ g₁ • y₀ = Ψ g₂ • y₀ := by
  have hmem : g₂⁻¹ * g₁ ∈ stabilizer G x₀ := by
    rw [mem_stabilizer_iff, mul_smul, hg, inv_smul_smul]
  have hy : Ψ (g₂⁻¹ * g₁) ∈ stabilizer H y₀ := hstab (Subgroup.mem_map_of_mem Ψ hmem)
  rw [mem_stabilizer_iff, map_mul, map_inv, mul_smul, inv_smul_eq_iff] at hy
  exact hy

end Stabilizer

section TransitiveStabilizer

variable {G H X Y : Type*} [Group G] [Group H] [MulAction G X] [MulAction H Y]
  [IsPretransitive G X]

/-- On a pretransitive left `G`-set `X`, given `x₀ : X` and `y₀ : Y` satisfying the stabilizer
inclusion `(stabilizer G x₀).map Ψ ≤ stabilizer H y₀`, `inducedEquivariantMap Ψ x₀ y₀ hstab` is
the canonical `Ψ`-equivariant map `X → Y` sending `g • x₀` to `Ψ g • y₀`. -/
noncomputable def inducedEquivariantMap (Ψ : G →* H) (x₀ : X) (y₀ : Y)
    (hstab : (stabilizer G x₀).map Ψ ≤ stabilizer H y₀) (x : X) : Y :=
  let s : Setoid G := ⟨fun g₁ g₂ ↦ g₁ • x₀ = g₂ • x₀, ⟨fun _ ↦ rfl, Eq.symm, Eq.trans⟩⟩
  Quotient.lift (s := s) (fun g ↦ Ψ g • y₀)
    (fun _ _ hg ↦ smul_eq_of_smul_eq_of_map_stabilizer_le hstab hg)
    (@Quotient.mk G s (exists_smul_eq G x₀ x).choose)

theorem inducedEquivariantMap_def (Ψ : G →* H) (x₀ : X) (y₀ : Y)
    (hstab : (stabilizer G x₀).map Ψ ≤ stabilizer H y₀) (x : X) :
    inducedEquivariantMap Ψ x₀ y₀ hstab x = Ψ (exists_smul_eq G x₀ x).choose • y₀ := by
  rfl

@[simp, grind =]
theorem inducedEquivariantMap_smul (Ψ : G →* H) (x₀ : X) (y₀ : Y)
    (hstab : (stabilizer G x₀).map Ψ ≤ stabilizer H y₀) (g : G) :
    inducedEquivariantMap Ψ x₀ y₀ hstab (g • x₀) = Ψ g • y₀ := by
  rw [inducedEquivariantMap_def]
  exact smul_eq_of_smul_eq_of_map_stabilizer_le hstab (exists_smul_eq G x₀ (g • x₀)).choose_spec

/-- If `g • x₀ = x`, then `inducedEquivariantMap Ψ x₀ y₀ hstab x` evaluates to `Ψ g • y₀`. -/
theorem inducedEquivariantMap_eq_of_smul_eq (Ψ : G →* H) (x₀ : X) (y₀ : Y)
    (hstab : (stabilizer G x₀).map Ψ ≤ stabilizer H y₀) {g : G} {x : X} (hg : g • x₀ = x) :
    inducedEquivariantMap Ψ x₀ y₀ hstab x = Ψ g • y₀ := by
  subst hg
  exact inducedEquivariantMap_smul Ψ x₀ y₀ hstab g

@[simp, grind =]
theorem inducedEquivariantMap_self (Ψ : G →* H) (x₀ : X) (y₀ : Y)
    (hstab : (stabilizer G x₀).map Ψ ≤ stabilizer H y₀) :
    inducedEquivariantMap Ψ x₀ y₀ hstab x₀ = y₀ := by
  simpa using inducedEquivariantMap_smul Ψ x₀ y₀ hstab 1

/-- The map `inducedEquivariantMap Ψ x₀ y₀ hstab` forms an equivariant pair with `Ψ`. -/
@[simp, grind =]
theorem isEquivariantPair_inducedEquivariantMap (Ψ : G →* H) (x₀ : X) (y₀ : Y)
    (hstab : (stabilizer G x₀).map Ψ ≤ stabilizer H y₀) :
    IsEquivariantPair Ψ (inducedEquivariantMap Ψ x₀ y₀ hstab) := by
  intro g x
  obtain ⟨k, rfl⟩ := exists_smul_eq G x₀ x
  rw [← mul_smul, inducedEquivariantMap_smul, inducedEquivariantMap_smul, map_mul, mul_smul]

/-- Any `Ψ`-equivariant map `ψ : X → Y` on a pretransitive `G`-set taking the value `y₀` at `x₀`
coincides with `inducedEquivariantMap Ψ x₀ y₀ hstab`. -/
theorem IsEquivariantPair.eq_inducedEquivariantMap {Ψ : G →* H} {ψ : X → Y}
    (hψ : IsEquivariantPair Ψ ψ) {x₀ : X} {y₀ : Y} (hψ₀ : ψ x₀ = y₀)
    (hstab : (stabilizer G x₀).map Ψ ≤ stabilizer H y₀) :
    ψ = inducedEquivariantMap Ψ x₀ y₀ hstab :=
  hψ.eq_of_apply_eq (isEquivariantPair_inducedEquivariantMap Ψ x₀ y₀ hstab)
    (hψ₀.trans (inducedEquivariantMap_self Ψ x₀ y₀ hstab).symm)

/-- On a pretransitive left `G`-set `X`, there exists a map `ψ : X → Y` with `ψ x₀ = y₀` forming
an equivariant pair `(Ψ, ψ)` if and only if `(stabilizer G x₀).map Ψ ≤ stabilizer H y₀`. -/
theorem exists_isEquivariantPair_iff (Ψ : G →* H) (x₀ : X) (y₀ : Y) :
    (∃ ψ : X → Y, ψ x₀ = y₀ ∧ IsEquivariantPair Ψ ψ) ↔
      (stabilizer G x₀).map Ψ ≤ stabilizer H y₀ :=
  ⟨fun ⟨_, hψ₀, hψ⟩ ↦ hψ₀ ▸ hψ.map_stabilizer_le x₀, fun hstab ↦
    ⟨inducedEquivariantMap Ψ x₀ y₀ hstab, inducedEquivariantMap_self Ψ x₀ y₀ hstab,
      isEquivariantPair_inducedEquivariantMap Ψ x₀ y₀ hstab⟩⟩

/-- On a pretransitive left `G`-set `X`, there exists a unique map `ψ : X → Y` with `ψ x₀ = y₀`
forming an equivariant pair `(Ψ, ψ)` if and only if
`(stabilizer G x₀).map Ψ ≤ stabilizer H y₀`. -/
theorem existsUnique_isEquivariantPair_iff (Ψ : G →* H) (x₀ : X) (y₀ : Y) :
    (∃! ψ : X → Y, ψ x₀ = y₀ ∧ IsEquivariantPair Ψ ψ) ↔
      (stabilizer G x₀).map Ψ ≤ stabilizer H y₀ :=
  ⟨fun h ↦ (exists_isEquivariantPair_iff Ψ x₀ y₀).mp h.exists, fun hstab ↦
    ⟨inducedEquivariantMap Ψ x₀ y₀ hstab,
      ⟨inducedEquivariantMap_self Ψ x₀ y₀ hstab,
        isEquivariantPair_inducedEquivariantMap Ψ x₀ y₀ hstab⟩,
      fun _ ⟨hψ₀, hψ⟩ ↦ hψ.eq_inducedEquivariantMap hψ₀ hstab⟩⟩

/-- On a pretransitive left `G`-set `X` whose point stabilizer at `x₀` is generated by `a : G`,
there exists a unique `Ψ`-equivariant map `ψ : X → Y` with `ψ x₀ = y₀` if and only if `Ψ a` fixes
`y₀`. -/
theorem existsUnique_isEquivariantPair_iff_smul_eq_of_zpowers (Ψ : G →* H) {x₀ : X} {a : G}
    (hstab : stabilizer G x₀ = Subgroup.zpowers a) (y₀ : Y) :
    (∃! ψ : X → Y, ψ x₀ = y₀ ∧ IsEquivariantPair Ψ ψ) ↔ Ψ a • y₀ = y₀ :=
  (existsUnique_isEquivariantPair_iff Ψ x₀ y₀).trans
    (map_stabilizer_le_iff_smul_eq_of_zpowers Ψ hstab y₀)

/-- Evaluation at a basepoint `x₀ : X` on a pretransitive left `G`-set defines a bijection between
the subtype of `Ψ`-equivariant maps `X → Y` and the subtype of target points `y₀ : Y` stabilized
by `(stabilizer G x₀).map Ψ`. -/
noncomputable def equivariantMapEquivFixedPoint (Ψ : G →* H) (x₀ : X) :
    {ψ : X → Y // IsEquivariantPair Ψ ψ} ≃
      {y₀ : Y // (stabilizer G x₀).map Ψ ≤ stabilizer H y₀} where
  toFun ψ := ⟨ψ.1 x₀, ψ.2.map_stabilizer_le x₀⟩
  invFun y₀ := ⟨inducedEquivariantMap Ψ x₀ y₀.1 y₀.2,
    isEquivariantPair_inducedEquivariantMap Ψ x₀ y₀.1 y₀.2⟩
  left_inv ψ := Subtype.ext (ψ.2.eq_inducedEquivariantMap rfl (ψ.2.map_stabilizer_le x₀)).symm
  right_inv y₀ := Subtype.ext (inducedEquivariantMap_self Ψ x₀ y₀.1 y₀.2)

@[simp, grind =]
theorem equivariantMapEquivFixedPoint_apply_coe (Ψ : G →* H) (x₀ : X)
    (ψ : {ψ : X → Y // IsEquivariantPair Ψ ψ}) :
    (equivariantMapEquivFixedPoint Ψ x₀ ψ : Y) = (ψ : X → Y) x₀ := by
  rfl

@[simp, grind =]
theorem equivariantMapEquivFixedPoint_symm_apply_coe (Ψ : G →* H) (x₀ : X)
    (y₀ : {y₀ : Y // (stabilizer G x₀).map Ψ ≤ stabilizer H y₀}) :
    ((equivariantMapEquivFixedPoint Ψ x₀).symm y₀ : X → Y) =
      inducedEquivariantMap Ψ x₀ y₀.1 y₀.2 := by
  rfl

/-- When `stabilizer G x₀ = Subgroup.zpowers a` on a pretransitive left `G`-set `X`, evaluation at
`x₀` identifies `{ψ : X → Y // IsEquivariantPair Ψ ψ}` bijectively with the fixed-point subtype
`{y₀ : Y // Ψ a • y₀ = y₀}`. -/
noncomputable def equivariantMapEquivFixedByOfZPowers (Ψ : G →* H) {x₀ : X} {a : G}
    (hstab : stabilizer G x₀ = Subgroup.zpowers a) :
    {ψ : X → Y // IsEquivariantPair Ψ ψ} ≃ {y₀ : Y // Ψ a • y₀ = y₀} :=
  (equivariantMapEquivFixedPoint Ψ x₀).trans
    (Equiv.subtypeEquivRight fun y₀ ↦ map_stabilizer_le_iff_smul_eq_of_zpowers Ψ hstab y₀)

@[simp, grind =]
theorem equivariantMapEquivFixedByOfZPowers_apply_coe (Ψ : G →* H) {x₀ : X} {a : G}
    (hstab : stabilizer G x₀ = Subgroup.zpowers a)
    (ψ : {ψ : X → Y // IsEquivariantPair Ψ ψ}) :
    (equivariantMapEquivFixedByOfZPowers Ψ hstab ψ : Y) = (ψ : X → Y) x₀ := by
  rfl

@[simp, grind =]
theorem equivariantMapEquivFixedByOfZPowers_symm_apply_coe (Ψ : G →* H) {x₀ : X} {a : G}
    (hstab : stabilizer G x₀ = Subgroup.zpowers a) (y₀ : {y₀ : Y // Ψ a • y₀ = y₀}) :
    ((equivariantMapEquivFixedByOfZPowers Ψ hstab).symm y₀ : X → Y) =
      inducedEquivariantMap Ψ x₀ y₀.1
        ((map_stabilizer_le_iff_smul_eq_of_zpowers Ψ hstab y₀.1).mpr y₀.2) := by
  rfl

end TransitiveStabilizer

section PermSpecialization

variable {G X Y : Type*} [Group G] [MulAction G X] [IsPretransitive G X]

/-- On a pretransitive left `G`-set `X` with `Ψ : G →* Equiv.Perm Y`, there exists a map
`ψ : X → Y` with `ψ x₀ = y₀` forming an equivariant pair `(Ψ, ψ)` if and only if
`(stabilizer G x₀).map Ψ ≤ stabilizer (Equiv.Perm Y) y₀`. -/
theorem exists_isEquivariantPair_perm_iff (Ψ : G →* Equiv.Perm Y) (x₀ : X) (y₀ : Y) :
    (∃ ψ : X → Y, ψ x₀ = y₀ ∧ IsEquivariantPair Ψ ψ) ↔
      (stabilizer G x₀).map Ψ ≤ stabilizer (Equiv.Perm Y) y₀ :=
  exists_isEquivariantPair_iff Ψ x₀ y₀

/-- On a pretransitive left `G`-set `X` with `Ψ : G →* Equiv.Perm Y`, there exists a unique map
`ψ : X → Y` with `ψ x₀ = y₀` forming an equivariant pair `(Ψ, ψ)` if and only if
`(stabilizer G x₀).map Ψ ≤ stabilizer (Equiv.Perm Y) y₀`. -/
theorem existsUnique_isEquivariantPair_perm_iff (Ψ : G →* Equiv.Perm Y) (x₀ : X) (y₀ : Y) :
    (∃! ψ : X → Y, ψ x₀ = y₀ ∧ IsEquivariantPair Ψ ψ) ↔
      (stabilizer G x₀).map Ψ ≤ stabilizer (Equiv.Perm Y) y₀ :=
  existsUnique_isEquivariantPair_iff Ψ x₀ y₀

end PermSpecialization

end MulAction

section Benchmarks

open MulAction

/-- Positive non-vacuity check: on the transitive action of the non-abelian group
`Equiv.Perm (Fin 3)` on `Fin 3`, inner conjugation by `Equiv.swap 0 1` admits a unique
equivariant map sending `0` to `1` (namely `Equiv.swap 0 1`). -/
private theorem perm_fin3_existsUnique_benchmark :
    ∃! ψ : Fin 3 → Fin 3,
      ψ 0 = 1 ∧
        IsEquivariantPair (MulAut.conj (Equiv.swap (0 : Fin 3) 1)).toMonoidHom ψ := by
  rw [existsUnique_isEquivariantPair_perm_iff]
  rw [Subgroup.map_le_iff_le_comap]
  intro σ hσ
  rw [Subgroup.mem_comap, mem_stabilizer_iff, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
    Equiv.Perm.smul_def, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_inv,
    Equiv.swap_apply_right]
  have hσ0 : σ 0 = 0 := hσ
  rw [hσ0, Equiv.swap_apply_left]

/-- Negative stabilizer-obstruction check: for inner conjugation by `Equiv.swap 0 1` on
`Equiv.Perm (Fin 3)`, no equivariant map `Fin 3 → Fin 3` sends `0` to `0`. -/
private theorem perm_fin3_not_exists_zero_benchmark :
    ¬∃ ψ : Fin 3 → Fin 3,
      ψ 0 = 0 ∧
        IsEquivariantPair (MulAut.conj (Equiv.swap (0 : Fin 3) 1)).toMonoidHom ψ := by
  rw [exists_isEquivariantPair_perm_iff]
  intro hle
  have hmem : Equiv.swap (1 : Fin 3) 2 ∈ stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3) := by
    decide
  have himg := hle (Subgroup.mem_map_of_mem _ hmem)
  revert himg
  decide

/-- Global non-existence check for `not_exists_isEquivariantPair_of_no_fixedPoint`: the stabilizer
`K` of `0 : Fin 3` in `Equiv.Perm (Fin 3)` fixes `0 : Fin 3` while acting freely on the 2-element
orbit of `1 : Fin 3`, so no `K`-equivariant retraction exists from `Fin 3` onto that orbit. -/
private theorem stabilizer_orbit_no_equivariantPair_benchmark :
    let K := stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3)
    let ω : orbitRel.Quotient K (Fin 3) := ⟦(1 : Fin 3)⟧
    ¬∃ ψ : Fin 3 → ω.orbit, IsEquivariantPair (MonoidHom.id K) ψ := by
  intro K ω
  have hmem : Equiv.swap (1 : Fin 3) 2 ∈ K := by decide
  refine not_exists_isEquivariantPair_of_no_fixedPoint
    (g := (⟨Equiv.swap (1 : Fin 3) 2, hmem⟩ : K)) (x₀ := (0 : Fin 3)) hmem ?_
  rintro ⟨y, hy⟩ hfix
  have hy0_aux : ∀ z : Fin 3, Equiv.swap (1 : Fin 3) 2 z = z → z = 0 := by decide
  have hy0 : y = 0 := hy0_aux y (congrArg Subtype.val hfix)
  rw [hy0, orbitRel.Quotient.mem_orbit, @Quotient.mk''_eq_mk, Quotient.eq] at hy
  rcases hy with ⟨⟨σ, hσ⟩, hσ1⟩
  have h01 : σ 1 = σ 0 := hσ1.trans (show (0 : Fin 3) = σ 0 from Eq.symm hσ)
  exact absurd (σ.injective h01) (by decide)

end Benchmarks

end Papers.arxiv_2509_06036
