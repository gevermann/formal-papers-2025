module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yury A. Neretin, "On algebras of conjugacy
   classes of symmetric groups with respect to Young subgroups", arXiv:2509.07148 (v1),
   https://arxiv.org/abs/2509.07148. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.GroupTheory.Perm.FiberSubgroup

import Mathlib.Tactic.Group

/-!
# Young Subgroups and Young Conjugacy Classes

This module formalizes the group-theoretic foundations of Section 2 and Section 4 of
Yury A. Neretin, *On algebras of conjugacy classes of symmetric groups with respect to Young
subgroups* (`arXiv:2509.07148v1`).

Given a finite set `Ω` equipped with a coloring `color : Ω → ι` into a finite palette `ι`, the
color multiplicities `m_j = #{x : Ω | color x = j}` partition `Fintype.card Ω = ∑ j, m_j`. The
Young subgroup `youngSubgroup color ≤ Equiv.Perm Ω` consists of all permutations preserving the
coloring (`∀ x, color (σ x) = color x`), decomposing as a direct product of symmetric groups on
the color fibers and having cardinality `∏ j, (m_j)!`.

In Section 4, `youngSubgroup color` acts on `Equiv.Perm Ω` by conjugation (`g₁ ~ h * g₁ * h⁻¹`
for `h ∈ youngSubgroup color`). The quotient `YoungConjClasses color` models the space of Young
conjugacy classes `S_N // Y`, and the orbit-stabilizer theorem relates the size of each class to
the index of its Young centralizer `youngCentralizer color g`.

## Main declarations

- `Papers.«arxiv-2509.07148».colorMult`: number of elements of `Ω` carrying color `j : ι`.
- `Papers.«arxiv-2509.07148».ColorModel`: canonical colored disjoint union `Σ j : ι, Fin (m j)`.
- `Papers.«arxiv-2509.07148».youngSubgroup`: the Young subgroup of color-preserving permutations.
- `Papers.«arxiv-2509.07148».youngSubgroupMulEquiv`: product isomorphism onto fiber groups.
- `Papers.«arxiv-2509.07148».card_youngSubgroup`: cardinality formula `∏ j, (colorMult color j)!`.
- `Papers.«arxiv-2509.07148».YoungConj`: conjugation equivalence under `youngSubgroup color`.
- `Papers.«arxiv-2509.07148».YoungConjClasses`: quotient type of Young conjugacy classes.
- `Papers.«arxiv-2509.07148».youngCentralizer`: stabilizer of `g` under `youngSubgroup color`.
- `Papers.«arxiv-2509.07148».youngConjugacyClass`: finite set of permutations in a class `θ`.
- `Papers.«arxiv-2509.07148».card_youngConjugacyClass_mul_card_youngCentralizer`: orbit-stabilizer
  identity `#Γ[g] * #Z_Y(g) = #Y`.
- `Papers.«arxiv-2509.07148».card_youngConjugacyClass_eq_div`: class size formula
  `#Γ[g] = (∏ j, (colorMult color j)!) / #Z_Y(g)`.

## Source correspondence

- Section 2 ("Young subgroups"): `colorMult`, `sum_colorMult`, `ColorModel`, `colorModelColor`,
  `youngSubgroup`, `youngSubgroupMulEquiv`, `youngSubgroupColorModelMulEquiv`, and
  `card_youngSubgroup`.
- Section 4 ("Conjugacy classes of `S_N` with respect to the Young subgroups"): `YoungConj`,
  `youngConjSetoid`, `YoungConjClasses`, `youngCentralizer`, `youngConjugacyClass`,
  `card_youngConjugacyClass_mul_card_youngCentralizer`, `card_youngConjugacyClass_eq_div`, and
  `IsYoungClassFunction`.
-/

@[expose] public section

namespace Papers.arxiv_2509_07148

open Finset

/-! ### Colored finite sets and multiplicities -/

section ColorMult

variable {Ω ι : Type*}

/-- The multiplicity `m_j = #{x : Ω | color x = j}` of color `j : ι` under `color : Ω → ι`. -/
def colorMult [Fintype Ω] [DecidableEq ι] (color : Ω → ι) (j : ι) : ℕ :=
  #{x : Ω | color x = j}

/-- Unfolding lemma for `colorMult`. -/
theorem colorMult_def [Fintype Ω] [DecidableEq ι] (color : Ω → ι) (j : ι) :
    colorMult color j = #{x : Ω | color x = j} :=
  rfl

/-- The cardinality of the `j`-fiber of `color` equals `colorMult color j`. -/
theorem card_fiber_eq_colorMult [Fintype Ω] [DecidableEq ι] (color : Ω → ι) (j : ι) :
    Fintype.card {x : Ω // color x = j} = colorMult color j := by
  rw [Fintype.card_subtype, colorMult_def]

/-- A color has multiplicity zero if and only if no element of `Ω` carries that color. -/
theorem colorMult_eq_zero_iff [Fintype Ω] [DecidableEq ι] (color : Ω → ι) (j : ι) :
    colorMult color j = 0 ↔ ∀ x : Ω, color x ≠ j := by
  simp [colorMult_def, Finset.filter_eq_empty_iff]

/-- A color has positive multiplicity if and only if some element of `Ω` carries that color. -/
theorem colorMult_pos_iff [Fintype Ω] [DecidableEq ι] (color : Ω → ι) (j : ι) :
    0 < colorMult color j ↔ ∃ x : Ω, color x = j := by
  simp [colorMult_def, Finset.filter_nonempty_iff]

/-- The sum of the color multiplicities over all colors `j : ι` equals `Fintype.card Ω`. -/
theorem sum_colorMult [Fintype Ω] [Fintype ι] [DecidableEq ι] (color : Ω → ι) :
    ∑ j : ι, colorMult color j = Fintype.card Ω := by
  simpa [colorMult_def] using
    (Finset.card_eq_sum_card_fiberwise (f := color) (s := Finset.univ) (t := Finset.univ)
      fun x _ => Finset.mem_univ (color x)).symm

end ColorMult

/-! ### Canonical colored disjoint union -/

section ColorModel

variable {ι : Type*}

/-- Canonical colored disjoint union `⨆ j : ι, Fin (m j)` with prescribed multiplicities `m`. -/
abbrev ColorModel (m : ι → ℕ) :=
  Σ j : ι, Fin (m j)

/-- The canonical coloring on `ColorModel m` projecting each element to its color index `j`. -/
def colorModelColor {m : ι → ℕ} : ColorModel m → ι :=
  Sigma.fst

@[simp]
theorem colorModelColor_mk {m : ι → ℕ} (j : ι) (k : Fin (m j)) :
    colorModelColor (⟨j, k⟩ : ColorModel m) = j :=
  rfl

/-- Identifying the `j`-fiber of `colorModelColor` with `Fin (m j)`. -/
def colorModelFiberEquiv (m : ι → ℕ) (j : ι) :
    {x : ColorModel m // colorModelColor x = j} ≃ Fin (m j) :=
  Equiv.sigmaSubtype j

@[simp]
theorem colorModelFiberEquiv_apply (m : ι → ℕ) (j : ι) (k : Fin (m j)) :
    colorModelFiberEquiv m j ⟨⟨j, k⟩, rfl⟩ = k :=
  rfl

@[simp]
theorem colorModelFiberEquiv_symm_apply (m : ι → ℕ) (j : ι) (k : Fin (m j)) :
    (colorModelFiberEquiv m j).symm k = ⟨⟨j, k⟩, rfl⟩ :=
  rfl

/-- In `ColorModel m`, the multiplicity of color `j` is `m j`. -/
theorem colorMult_colorModelColor [Fintype ι] [DecidableEq ι] (m : ι → ℕ) (j : ι) :
    colorMult (colorModelColor (m := m)) j = m j := by
  rw [← card_fiber_eq_colorMult, Fintype.card_congr (colorModelFiberEquiv m j), Fintype.card_fin]

/-- The total cardinality of `ColorModel m` is `∑ j, m j`. -/
theorem card_colorModel [Fintype ι] (m : ι → ℕ) :
    Fintype.card (ColorModel m) = ∑ j : ι, m j := by
  simp

/-- Any colored finite set `(Ω, color)` is color-preservingly equivalent to the canonical
model `ColorModel (colorMult color)`. -/
noncomputable def equivColorModel {Ω : Type*} [Fintype Ω] [DecidableEq ι]
    (color : Ω → ι) : Ω ≃ ColorModel (colorMult color) :=
  Equiv.ofFiberEquiv (g := colorModelColor (m := colorMult color)) fun j =>
    (Fintype.equivOfCardEq
      ((card_fiber_eq_colorMult color j).trans (Fintype.card_fin _).symm)).trans
      (colorModelFiberEquiv (colorMult color) j).symm

@[simp]
theorem colorModelColor_equivColorModel {Ω : Type*} [Fintype Ω] [DecidableEq ι]
    (color : Ω → ι) (x : Ω) :
    colorModelColor (equivColorModel color x) = color x :=
  Equiv.ofFiberEquiv_map _ x

end ColorModel

/-! ### Young subgroups and product decomposition -/

section YoungSubgroup

variable {Ω ι : Type*}

/-- The Young subgroup `Y ≤ Equiv.Perm Ω` of permutations preserving `color : Ω → ι`. -/
def youngSubgroup (color : Ω → ι) : Subgroup (Equiv.Perm Ω) :=
  TauCeti.fiberSubgroup color

/-- Unfolding lemma for `youngSubgroup`. -/
theorem youngSubgroup_def (color : Ω → ι) :
    youngSubgroup color = TauCeti.fiberSubgroup color :=
  rfl

@[simp]
theorem mem_youngSubgroup_iff (color : Ω → ι) (σ : Equiv.Perm Ω) :
    σ ∈ youngSubgroup color ↔ ∀ x, color (σ x) = color x :=
  TauCeti.mem_fiberSubgroup

/-- Swapping two elements of the same color lies in the Young subgroup. -/
theorem swap_mem_youngSubgroup [DecidableEq Ω] (color : Ω → ι) {x y : Ω}
    (h : color x = color y) : Equiv.swap x y ∈ youngSubgroup color :=
  TauCeti.swap_mem_fiberSubgroup h

/-- When `ι` has at most one color, the Young subgroup is the whole symmetric group. -/
theorem youngSubgroup_eq_top [Subsingleton ι] (color : Ω → ι) :
    youngSubgroup color = ⊤ :=
  TauCeti.fiberSubgroup_eq_top color

/-- The Young subgroup is trivial if and only if `color` is injective (all colors distinct). -/
theorem youngSubgroup_eq_bot_iff (color : Ω → ι) :
    youngSubgroup color = ⊥ ↔ Function.Injective color :=
  TauCeti.fiberSubgroup_eq_bot_iff

/-- Restricting a color-preserving permutation to each color fiber yields a group isomorphism
`youngSubgroup color ≃* ∀ j : ι, Equiv.Perm {x : Ω // color x = j}`. -/
def youngSubgroupMulEquiv (color : Ω → ι) :
    youngSubgroup color ≃* ∀ j : ι, Equiv.Perm {x : Ω // color x = j} :=
  TauCeti.fiberSubgroupMulEquivPiPerm color

@[simp]
theorem youngSubgroupMulEquiv_apply_coe (color : Ω → ι) (σ : youngSubgroup color) (j : ι)
    (x : {x : Ω // color x = j}) :
    (youngSubgroupMulEquiv color σ j x : Ω) = (σ : Equiv.Perm Ω) x :=
  TauCeti.fiberSubgroupMulEquivPiPerm_apply_coe color σ j x

@[simp]
theorem youngSubgroupMulEquiv_symm_apply (color : Ω → ι)
    (σ : ∀ j : ι, Equiv.Perm {x : Ω // color x = j}) (x : Ω) :
    ((youngSubgroupMulEquiv color).symm σ : Equiv.Perm Ω) x = (σ (color x) ⟨x, rfl⟩ : Ω) :=
  TauCeti.fiberSubgroupMulEquivPiPerm_symm_apply color σ x

/-- On the canonical model `ColorModel m`, the Young subgroup is isomorphic to the direct
product `∀ j : ι, Equiv.Perm (Fin (m j))`. -/
def youngSubgroupColorModelMulEquiv (m : ι → ℕ) :
    youngSubgroup (colorModelColor (m := m)) ≃* ∀ j : ι, Equiv.Perm (Fin (m j)) :=
  (youngSubgroupMulEquiv (colorModelColor (m := m))).trans
    (MulEquiv.piCongrRight fun j => (colorModelFiberEquiv m j).permCongrHom)

@[simp]
theorem youngSubgroupColorModelMulEquiv_apply (m : ι → ℕ)
    (σ : youngSubgroup (colorModelColor (m := m))) (j : ι) (k : Fin (m j)) :
    youngSubgroupColorModelMulEquiv m σ j k =
      colorModelFiberEquiv m j
        ⟨(σ : Equiv.Perm (ColorModel m)) ⟨j, k⟩, (mem_youngSubgroup_iff _ _).mp σ.2 ⟨j, k⟩⟩ :=
  TauCeti.fiberSubgroupMulEquivPiPerm_trans_piCongrRight_apply
    (colorModelColor (m := m)) (colorModelFiberEquiv m) σ j ⟨⟨j, k⟩, rfl⟩

/-- The cardinality of the Young subgroup is the product `∏ j : ι, (colorMult color j)!`. -/
theorem card_youngSubgroup [Fintype Ω] [Fintype ι] [DecidableEq ι] (color : Ω → ι) :
    Nat.card (youngSubgroup color) = ∏ j : ι, (colorMult color j).factorial :=
  TauCeti.natCard_fiberSubgroup color

/-- On `ColorModel m`, the Young subgroup has cardinality `∏ j : ι, (m j)!`. -/
theorem card_youngSubgroup_colorModel [Fintype ι] (m : ι → ℕ) :
    Nat.card (youngSubgroup (colorModelColor (m := m))) = ∏ j : ι, (m j).factorial := by
  classical
  rw [card_youngSubgroup]
  exact Finset.prod_congr rfl fun j _ => by rw [colorMult_colorModelColor]

end YoungSubgroup

/-! ### Young conjugacy classes and orbit-stabilizer cardinality -/

section YoungConjugacy

variable {Ω ι : Type*}

/-- Two permutations `g₁ g₂ : Equiv.Perm Ω` are `Y`-conjugate (with respect to `color : Ω → ι`)
if `h * g₁ * h⁻¹ = g₂` for some `h ∈ youngSubgroup color`. -/
def YoungConj (color : Ω → ι) (g₁ g₂ : Equiv.Perm Ω) : Prop :=
  ∃ h ∈ youngSubgroup color, h * g₁ * h⁻¹ = g₂

/-- Unfolding lemma for `YoungConj`. -/
theorem youngConj_iff (color : Ω → ι) (g₁ g₂ : Equiv.Perm Ω) :
    YoungConj color g₁ g₂ ↔ ∃ h ∈ youngSubgroup color, h * g₁ * h⁻¹ = g₂ :=
  Iff.rfl

@[refl]
theorem youngConj_refl (color : Ω → ι) (g : Equiv.Perm Ω) :
    YoungConj color g g :=
  ⟨1, (youngSubgroup color).one_mem, by simp⟩

@[symm]
theorem youngConj_symm {color : Ω → ι} {g₁ g₂ : Equiv.Perm Ω}
    (h : YoungConj color g₁ g₂) : YoungConj color g₂ g₁ := by
  obtain ⟨u, hu, rfl⟩ := h
  refine ⟨u⁻¹, (youngSubgroup color).inv_mem hu, ?_⟩
  group

theorem youngConj_trans {color : Ω → ι} {g₁ g₂ g₃ : Equiv.Perm Ω}
    (h₁ : YoungConj color g₁ g₂) (h₂ : YoungConj color g₂ g₃) :
    YoungConj color g₁ g₃ := by
  obtain ⟨u, hu, rfl⟩ := h₁
  obtain ⟨v, hv, rfl⟩ := h₂
  refine ⟨v * u, (youngSubgroup color).mul_mem hv hu, ?_⟩
  rw [mul_inv_rev]
  group

/-- `Y`-conjugacy is an equivalence relation on `Equiv.Perm Ω`. -/
theorem youngConj_equivalence (color : Ω → ι) : Equivalence (YoungConj color) where
  refl := youngConj_refl color
  symm := youngConj_symm
  trans := youngConj_trans

/-- Setoid on `Equiv.Perm Ω` defined by `Y`-conjugacy. -/
def youngConjSetoid (color : Ω → ι) : Setoid (Equiv.Perm Ω) where
  r := YoungConj color
  iseqv := youngConj_equivalence color

/-- The quotient `S_N // Y` of `Equiv.Perm Ω` by `Y`-conjugacy. -/
abbrev YoungConjClasses (color : Ω → ι) :=
  Quotient (youngConjSetoid color)

noncomputable instance instDecidableEqYoungConjClasses (color : Ω → ι) :
    DecidableEq (YoungConjClasses color) :=
  Classical.decEq _

noncomputable instance instFintypeYoungConjClasses [Fintype Ω] [DecidableEq Ω]
    (color : Ω → ι) : Fintype (YoungConjClasses color) :=
  @Quotient.fintype _ _ (youngConjSetoid color) (Classical.decRel _)

/-- The stabilizer of `g : Equiv.Perm Ω` inside `youngSubgroup color` under conjugation. -/
def youngCentralizer (color : Ω → ι) (g : Equiv.Perm Ω) : Subgroup (youngSubgroup color) where
  carrier := {h | (h : Equiv.Perm Ω) * g * (h : Equiv.Perm Ω)⁻¹ = g}
  mul_mem' {h₁ h₂} hh₁ hh₂ := by
    calc
      (h₁ : Equiv.Perm Ω) * (h₂ : Equiv.Perm Ω) * g *
          ((h₂ : Equiv.Perm Ω)⁻¹ * (h₁ : Equiv.Perm Ω)⁻¹)
        = (h₁ : Equiv.Perm Ω) * ((h₂ : Equiv.Perm Ω) * g * (h₂ : Equiv.Perm Ω)⁻¹) *
            (h₁ : Equiv.Perm Ω)⁻¹ := by group
      _ = (h₁ : Equiv.Perm Ω) * g * (h₁ : Equiv.Perm Ω)⁻¹ := by rw [hh₂]
      _ = g := hh₁
  one_mem' := by simp
  inv_mem' {h} hh := by
    calc
      (h : Equiv.Perm Ω)⁻¹ * g * ((h : Equiv.Perm Ω)⁻¹)⁻¹
        = (h : Equiv.Perm Ω)⁻¹ * ((h : Equiv.Perm Ω) * g * (h : Equiv.Perm Ω)⁻¹) *
            (h : Equiv.Perm Ω) := by rw [hh]; simp
      _ = g := by group

@[simp]
theorem mem_youngCentralizer_iff (color : Ω → ι) (g : Equiv.Perm Ω) (h : youngSubgroup color) :
    h ∈ youngCentralizer color g ↔ (h : Equiv.Perm Ω) * g * (h : Equiv.Perm Ω)⁻¹ = g :=
  Iff.rfl

/-- An element of `youngSubgroup color` stabilizes `g` under conjugation if and only if it
commutes with `g`. -/
theorem mem_youngCentralizer_iff_commute (color : Ω → ι) (g : Equiv.Perm Ω)
    (h : youngSubgroup color) :
    h ∈ youngCentralizer color g ↔ Commute (h : Equiv.Perm Ω) g := by
  rw [mem_youngCentralizer_iff, Commute, SemiconjBy, mul_inv_eq_iff_eq_mul]

/-- The finite set of permutations belonging to the `Y`-conjugacy class `θ`. -/
noncomputable def youngConjugacyClass [Fintype Ω] [DecidableEq Ω] (color : Ω → ι)
    (θ : YoungConjClasses color) : Finset (Equiv.Perm Ω) := by
  classical
  exact {g : Equiv.Perm Ω | Quotient.mk (youngConjSetoid color) g = θ}

@[simp]
theorem mem_youngConjugacyClass_iff [Fintype Ω] [DecidableEq Ω] (color : Ω → ι)
    (θ : YoungConjClasses color) (g : Equiv.Perm Ω) :
    g ∈ youngConjugacyClass color θ ↔ Quotient.mk (youngConjSetoid color) g = θ := by
  classical
  simp [youngConjugacyClass]

theorem mem_youngConjugacyClass_mk_iff [Fintype Ω] [DecidableEq Ω] (color : Ω → ι)
    (g₁ g₂ : Equiv.Perm Ω) :
    g₂ ∈ youngConjugacyClass color (Quotient.mk (youngConjSetoid color) g₁) ↔
      YoungConj color g₁ g₂ := by
  rw [mem_youngConjugacyClass_iff, Quotient.eq]
  exact ⟨fun h => youngConj_symm h, fun h => youngConj_symm h⟩

/-- Every permutation `g` lies in its own `Y`-conjugacy class. -/
theorem mem_youngConjugacyClass_self [Fintype Ω] [DecidableEq Ω] (color : Ω → ι)
    (g : Equiv.Perm Ω) :
    g ∈ youngConjugacyClass color (Quotient.mk (youngConjSetoid color) g) :=
  (mem_youngConjugacyClass_iff color _ g).mpr rfl

/-- Every `Y`-conjugacy class is nonempty. -/
theorem youngConjugacyClass_nonempty [Fintype Ω] [DecidableEq Ω] (color : Ω → ι)
    (θ : YoungConjClasses color) :
    (youngConjugacyClass color θ).Nonempty :=
  Quotient.inductionOn θ fun g => ⟨g, mem_youngConjugacyClass_self color g⟩

/-- Distinct `Y`-conjugacy classes are disjoint. -/
theorem youngConjugacyClass_disjoint [Fintype Ω] [DecidableEq Ω] (color : Ω → ι)
    {θ₁ θ₂ : YoungConjClasses color} (h : θ₁ ≠ θ₂) :
    Disjoint (youngConjugacyClass color θ₁) (youngConjugacyClass color θ₂) := by
  rw [Finset.disjoint_left]
  intro g hg₁ hg₂
  exact h (((mem_youngConjugacyClass_iff color θ₁ g).mp hg₁).symm.trans
    ((mem_youngConjugacyClass_iff color θ₂ g).mp hg₂))

/-- The `Y`-conjugacy classes partition `Equiv.Perm Ω`. -/
theorem biUnion_youngConjugacyClass [Fintype Ω] [DecidableEq Ω] (color : Ω → ι) :
    (Finset.univ : Finset (YoungConjClasses color)).biUnion (youngConjugacyClass color) =
      Finset.univ := by
  ext g
  simp

/-- The sum of the sizes of all `Y`-conjugacy classes is `(Fintype.card Ω)!`. -/
theorem sum_card_youngConjugacyClass [Fintype Ω] [DecidableEq Ω] (color : Ω → ι) :
    ∑ θ : YoungConjClasses color, (youngConjugacyClass color θ).card =
      (Fintype.card Ω).factorial := by
  have h := Finset.card_biUnion (s := (Finset.univ : Finset (YoungConjClasses color)))
    (t := youngConjugacyClass color) fun θ₁ _ θ₂ _ hne => youngConjugacyClass_disjoint color hne
  rw [biUnion_youngConjugacyClass, Finset.card_univ, Fintype.card_perm] at h
  exact h.symm

/-- Orbit-stabilizer bijection between the left cosets of `youngCentralizer color g` in
`youngSubgroup color` and the `Y`-conjugacy class of `g`. -/
noncomputable def youngSubgroupQuotientCentralizerEquivClass [Fintype Ω] [DecidableEq Ω]
    (color : Ω → ι) (g : Equiv.Perm Ω) :
    youngSubgroup color ⧸ youngCentralizer color g ≃
      {x : Equiv.Perm Ω // x ∈ youngConjugacyClass color (Quotient.mk (youngConjSetoid color) g)} :=
  Equiv.ofBijective
    (Quotient.lift
      (fun h : youngSubgroup color =>
        ⟨(h : Equiv.Perm Ω) * g * (h : Equiv.Perm Ω)⁻¹,
          (mem_youngConjugacyClass_mk_iff color g _).mpr ⟨h, h.2, rfl⟩⟩)
      fun h₁ h₂ hh => Subtype.ext <| by
        have hmem := (mem_youngCentralizer_iff color g (h₁⁻¹ * h₂)).mp
          (QuotientGroup.leftRel_apply.mp hh)
        push_cast at hmem
        calc
          (h₁ : Equiv.Perm Ω) * g * (h₁ : Equiv.Perm Ω)⁻¹
            = (h₁ : Equiv.Perm Ω) * ((h₁ : Equiv.Perm Ω)⁻¹ * (h₂ : Equiv.Perm Ω) * g *
                ((h₂ : Equiv.Perm Ω)⁻¹ * (h₁ : Equiv.Perm Ω))) * (h₁ : Equiv.Perm Ω)⁻¹ := by
              rw [mul_inv_rev, inv_inv] at hmem
              rw [hmem]
          _ = (h₂ : Equiv.Perm Ω) * g * (h₂ : Equiv.Perm Ω)⁻¹ := by group)
    ⟨fun q₁ q₂ => Quotient.inductionOn₂ q₁ q₂ fun h₁ h₂ hEq => by
      have hconj : (h₁ : Equiv.Perm Ω) * g * (h₁ : Equiv.Perm Ω)⁻¹ =
          (h₂ : Equiv.Perm Ω) * g * (h₂ : Equiv.Perm Ω)⁻¹ := congrArg Subtype.val hEq
      refine Quotient.sound (QuotientGroup.leftRel_apply.mpr ?_)
      rw [mem_youngCentralizer_iff]
      push_cast
      rw [mul_inv_rev, inv_inv]
      calc
        (h₁ : Equiv.Perm Ω)⁻¹ * (h₂ : Equiv.Perm Ω) * g *
            ((h₂ : Equiv.Perm Ω)⁻¹ * (h₁ : Equiv.Perm Ω))
          = (h₁ : Equiv.Perm Ω)⁻¹ * ((h₂ : Equiv.Perm Ω) * g * (h₂ : Equiv.Perm Ω)⁻¹) *
              (h₁ : Equiv.Perm Ω) := by group
        _ = (h₁ : Equiv.Perm Ω)⁻¹ * ((h₁ : Equiv.Perm Ω) * g * (h₁ : Equiv.Perm Ω)⁻¹) *
              (h₁ : Equiv.Perm Ω) := by rw [← hconj]
        _ = g := by group,
    fun x => by
      obtain ⟨h, hh, hx⟩ := (mem_youngConjugacyClass_mk_iff color g x.1).mp x.2
      exact ⟨Quotient.mk _ ⟨h, hh⟩, Subtype.ext hx⟩⟩

/-- Orbit-stabilizer cardinality formula for `Y`-conjugacy classes: the product of the size of
the `Y`-conjugacy class of `g` and the order of its Young centralizer equals the order of
`youngSubgroup color`. -/
theorem card_youngConjugacyClass_mul_card_youngCentralizer [Fintype Ω] [DecidableEq Ω]
    (color : Ω → ι) (g : Equiv.Perm Ω) :
    (youngConjugacyClass color (Quotient.mk (youngConjSetoid color) g)).card *
        Nat.card (youngCentralizer color g) =
      Nat.card (youngSubgroup color) := by
  have hcard : (youngConjugacyClass color (Quotient.mk (youngConjSetoid color) g)).card =
      Nat.card (youngSubgroup color ⧸ youngCentralizer color g) := by
    rw [Nat.card_congr (youngSubgroupQuotientCentralizerEquivClass color g),
      Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [hcard, ← Subgroup.card_eq_card_quotient_mul_card_subgroup]

/-- Division formula for the cardinality of a `Y`-conjugacy class:
`#Γ[g] = (∏ j : ι, (colorMult color j)!) / #Z_Y(g)`. -/
theorem card_youngConjugacyClass_eq_div [Fintype Ω] [DecidableEq Ω] [Fintype ι] [DecidableEq ι]
    (color : Ω → ι) (g : Equiv.Perm Ω) :
    (youngConjugacyClass color (Quotient.mk (youngConjSetoid color) g)).card =
      (∏ j : ι, (colorMult color j).factorial) / Nat.card (youngCentralizer color g) := by
  have hpos : 0 < Nat.card (youngCentralizer color g) := Nat.card_pos
  rw [← card_youngSubgroup color, ← card_youngConjugacyClass_mul_card_youngCentralizer color g,
    Nat.mul_div_cancel _ hpos]

/-- On `ColorModel m`, the `Y`-conjugacy class of `g` has cardinality
`(∏ j : ι, (m j)!) / #Z_Y(g)`. -/
theorem card_youngConjugacyClass_colorModel_eq_div [Fintype ι] [DecidableEq ι]
    (m : ι → ℕ) (g : Equiv.Perm (ColorModel m)) :
    (youngConjugacyClass (colorModelColor (m := m))
      (Quotient.mk (youngConjSetoid (colorModelColor (m := m))) g)).card =
      (∏ j : ι, (m j).factorial) / Nat.card (youngCentralizer (colorModelColor (m := m)) g) := by
  rw [card_youngConjugacyClass_eq_div]
  congr 1
  exact Finset.prod_congr rfl fun j _ => by rw [colorMult_colorModelColor]

/-- A function on `Equiv.Perm Ω` is constant on `Y`-conjugacy classes if it takes equal values on
`Y`-conjugate permutations. -/
def IsYoungClassFunction {R : Type*} (color : Ω → ι) (f : Equiv.Perm Ω → R) : Prop :=
  ∀ ⦃g₁ g₂ : Equiv.Perm Ω⦄, YoungConj color g₁ g₂ → f g₁ = f g₂

/-- A function is constant on `Y`-conjugacy classes if and only if it is invariant under
conjugation by every element of `youngSubgroup color`. -/
theorem isYoungClassFunction_iff_conj {R : Type*} (color : Ω → ι) (f : Equiv.Perm Ω → R) :
    IsYoungClassFunction color f ↔
      ∀ h ∈ youngSubgroup color, ∀ g : Equiv.Perm Ω, f (h * g * h⁻¹) = f g := by
  refine ⟨fun hf h hh g => (hf ⟨h, hh, rfl⟩).symm, fun hconj g₁ g₂ ⟨h, hh, hg⟩ => ?_⟩
  rw [← hg]
  exact (hconj h hh g₁).symm

/-- A function on `Equiv.Perm Ω` is constant on `Y`-conjugacy classes if and only if it factors
through `YoungConjClasses color`. -/
theorem isYoungClassFunction_iff_factors {R : Type*} (color : Ω → ι) (f : Equiv.Perm Ω → R) :
    IsYoungClassFunction color f ↔
      ∃ φ : YoungConjClasses color → R,
        ∀ g : Equiv.Perm Ω, f g = φ (Quotient.mk (youngConjSetoid color) g) := by
  refine ⟨fun hf => ⟨Quotient.lift f fun g₁ g₂ hg => hf hg, fun _ => rfl⟩, ?_⟩
  rintro ⟨φ, hφ⟩ g₁ g₂ hg
  rw [hφ g₁, hφ g₂, Quotient.sound hg]

end YoungConjugacy

end Papers.arxiv_2509_07148
