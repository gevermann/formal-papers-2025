module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Mućka, A. B. Romanowska, "Geometry of
   dyadic polygons II: isomorphisms of dyadic triangles", arXiv:2510.07244,
   https://arxiv.org/abs/2510.07244. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Papers.arxiv_2510_07244.HatReductions

import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FinCases
import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

/-!
# Automorphism Group `TriangleAut` and Order Classification (Section 5)

This module defines the automorphism group `TriangleAut t` of a dyadic triangle `t` viewed as a
$\mathcal{CB}$-mode and establishes the foundational Section 5 structural results for
`arXiv:2510.07244` under standard Lean axioms:

1. **Automorphism group and monomorphisms**: `TriangleAut`, `autPermHom` (`autPermHom_injective`),
   and `affineAutHom` (`affineAutHom_injective`).
2. **Order-`{1, 2, 3, 6}` classification**: `card_triangleAut_dvd_six` and
   `card_triangleAut_mem`.
3. **Affine construction, conjugation, and isomorphism-type recognition**: `triangleAutOfAffine`,
   `exists_triangleAut_with_perm_iff_exists_affineEquiv`, `exists_triangleAut_with_perm_of_mat2`,
   `triangleAut_mulEquiv_of_cbModeIso`, `sideType_autPermHom_eq`,
   `triangleAut_bijective_of_two_swaps`, `triangleAut_mulEquiv_zmod_two_of_card_eq_two`, and
   `triangleAut_mulEquiv_zmod_three_of_card_eq_three`.

## Source correspondence

From `AMAR2_GDP2__ArXiv.tex`:
- Section 5 (`\label{S:autoreprhats}`, L334–340: `TriangleAut` embeds into $S_3$ with order in
  `{1, 2, 3, 6}`, and two distinct transpositions generate $S_3 \cong D_3$).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_07244

open scoped Dyadic

/-- Automorphism group $\mathrm{Aut}(T)$ of a dyadic triangle $T$ viewed as a $\mathcal{CB}$-mode
(Section 5, L334–340). -/
@[ext]
structure TriangleAut (t : DyadicTriangle) : Type where
  /-- Underlying $\mathcal{CB}$-mode automorphism of the dyadic triangle `t`. -/
  toIso : CBModeIso (convex_dyadicTriangleSet t) (convex_dyadicTriangleSet t)

instance (t : DyadicTriangle) : FunLike (TriangleAut t)
    (dyadicTriangleSet t) (dyadicTriangleSet t) where
  coe φ x := φ.toIso x
  coe_injective _ _ h := TriangleAut.ext (DFunLike.coe_injective h)

instance (t : DyadicTriangle) : Group (TriangleAut t) where
  mul φ₁ φ₂ := ⟨φ₂.toIso.trans φ₁.toIso⟩
  one := ⟨Convex.CommBinaryModeEquiv.refl _⟩
  inv φ := ⟨φ.toIso.symm⟩
  mul_assoc φ₁ φ₂ φ₃ := TriangleAut.ext (DFunLike.ext _ _ fun _ ↦ rfl)
  one_mul φ := TriangleAut.ext (DFunLike.ext _ _ fun _ ↦ rfl)
  mul_one φ := TriangleAut.ext (DFunLike.ext _ _ fun _ ↦ rfl)
  inv_mul_cancel φ := TriangleAut.ext (DFunLike.ext _ _ fun x ↦ by
    change φ.toIso.symm (φ.toIso x) = x
    exact φ.toIso.symm_apply_apply x)

@[simp, grind =]
theorem triangleAut_one_apply (t : DyadicTriangle) (x : dyadicTriangleSet t) :
    ((1 : TriangleAut t) x) = x := rfl

@[simp, grind =]
theorem triangleAut_mul_apply (t : DyadicTriangle) (φ₁ φ₂ : TriangleAut t)
    (x : dyadicTriangleSet t) :
    ((φ₁ * φ₂) x) = φ₁ (φ₂ x) := rfl

@[simp, grind =]
theorem triangleAut_inv_apply (t : DyadicTriangle) (φ : TriangleAut t)
    (x : dyadicTriangleSet t) :
    ((φ⁻¹) x) = φ.toIso.symm x := rfl

/-- Canonical group monomorphism `TriangleAut t →* Equiv.Perm (Fin 3)` sending each
automorphism to its induced vertex permutation. -/
noncomputable def autPermHom (t : DyadicTriangle) : TriangleAut t →* Equiv.Perm (Fin 3) where
  toFun φ := (cbModeIso_perm_points φ.toIso).choose
  map_one' := by
    apply (cbModeIso_perm_points (1 : TriangleAut t).toIso).unique
      (cbModeIso_perm_points (1 : TriangleAut t).toIso).choose_spec.1
    intro v; rfl
  map_mul' φ₁ φ₂ := by
    apply (cbModeIso_perm_points (φ₁ * φ₂).toIso).unique
      (cbModeIso_perm_points (φ₁ * φ₂).toIso).choose_spec.1
    intro v
    have h2 := (cbModeIso_perm_points φ₂.toIso).choose_spec.1 v
    have h1 := (cbModeIso_perm_points φ₁.toIso).choose_spec.1
      ((cbModeIso_perm_points φ₂.toIso).choose v)
    change (φ₁.toIso (φ₂.toIso ⟨t.points v, point_mem_dyadicTriangleSet t v⟩)).1 = _
    have hsub : φ₂.toIso ⟨t.points v, point_mem_dyadicTriangleSet t v⟩ =
        ⟨t.points ((cbModeIso_perm_points φ₂.toIso).choose v),
          point_mem_dyadicTriangleSet t _⟩ := Subtype.ext h2
    rw [hsub, h1]
    rfl

theorem autPermHom_apply (t : DyadicTriangle) (φ : TriangleAut t) (v : Fin 3) :
    (φ ⟨t.points v, point_mem_dyadicTriangleSet t v⟩).1 = t.points (autPermHom t φ v) :=
  (cbModeIso_perm_points φ.toIso).choose_spec.1 v

theorem autPermHom_eq_iff (t : DyadicTriangle) (φ : TriangleAut t) (σ : Equiv.Perm (Fin 3)) :
    autPermHom t φ = σ ↔
      ∀ v : Fin 3, (φ ⟨t.points v, point_mem_dyadicTriangleSet t v⟩).1 = t.points (σ v) := by
  constructor
  · rintro rfl; exact autPermHom_apply t φ
  · intro h
    exact (cbModeIso_perm_points φ.toIso).unique (cbModeIso_perm_points φ.toIso).choose_spec.1 h

/-- Each automorphism of a dyadic triangle is uniquely determined by its restriction to the
three vertices (`autPermHom t` is injective). -/
theorem autPermHom_injective (t : DyadicTriangle) : Function.Injective (autPermHom t) := by
  intro φ₁ φ₂ h
  apply TriangleAut.ext
  apply cbModeIso_ext_points
  intro v
  apply Subtype.ext
  rw [show φ₁.toIso ⟨t.points v, _⟩ = φ₁ ⟨t.points v, _⟩ from rfl,
    show φ₂.toIso ⟨t.points v, _⟩ = φ₂ ⟨t.points v, _⟩ from rfl,
    autPermHom_apply, autPermHom_apply, h]

noncomputable instance (t : DyadicTriangle) : Finite (TriangleAut t) :=
  Finite.of_injective _ (autPermHom_injective t)

/-- Canonical group monomorphism `TriangleAut t →* DyadicAffineGroup` via unique affine
extension (Section 4). -/
noncomputable def affineAutHom (t : DyadicTriangle) : TriangleAut t →* DyadicAffineGroup where
  toFun φ := affineEquivOfCBModeIso φ.toIso
  map_one' := by
    symm
    exact affineEquivOfCBModeIso_eq (1 : TriangleAut t).toIso
      (by simp) (fun x ↦ rfl)
  map_mul' φ₁ φ₂ := by
    symm
    apply affineEquivOfCBModeIso_eq (φ₁ * φ₂).toIso
    · rw [AffineEquiv.coe_mul, Set.image_comp, affineEquivOfCBModeIso_image φ₂.toIso,
        affineEquivOfCBModeIso_image φ₁.toIso]
    · intro x
      change (φ₁.toIso (φ₂.toIso x)).1 = (affineEquivOfCBModeIso φ₁.toIso)
        ((affineEquivOfCBModeIso φ₂.toIso) x.1)
      rw [← affineEquivOfCBModeIso_apply φ₁.toIso (φ₂.toIso x),
        affineEquivOfCBModeIso_apply φ₂.toIso x]

theorem affineAutHom_injective (t : DyadicTriangle) : Function.Injective (affineAutHom t) := by
  intro φ₁ φ₂ h
  apply TriangleAut.ext
  apply DFunLike.ext _ _ fun x ↦ Subtype.ext ?_
  rw [← affineEquivOfCBModeIso_apply φ₁.toIso x, ← affineEquivOfCBModeIso_apply φ₂.toIso x]
  exact congrArg (fun Ψ : DyadicAffineGroup ↦ Ψ x.1) h

/-- Section 5 (L336–338): `Nat.card (TriangleAut t)` divides `6`. -/
theorem card_triangleAut_dvd_six (t : DyadicTriangle) : Nat.card (TriangleAut t) ∣ 6 := by
  have hinj := autPermHom_injective t
  have hcard_eq : Nat.card (TriangleAut t) = Nat.card (autPermHom t).range := by
    let e : TriangleAut t ≃* (autPermHom t).range :=
      MulEquiv.ofBijective (autPermHom t).rangeRestrict
        ⟨fun a b h ↦ hinj (congrArg Subtype.val h), fun ⟨y, a, ha⟩ ↦ ⟨a, Subtype.ext ha⟩⟩
    exact Nat.card_congr e.toEquiv
  rw [hcard_eq]
  have hdvd := Subgroup.card_subgroup_dvd_card (autPermHom t).range
  have hperm : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_perm, Nat.card_fin]
    decide
  rwa [hperm] at hdvd

/-- Section 5 (L337–338): every dyadic triangle has `1`, `2`, `3`, or `6` automorphisms. -/
theorem card_triangleAut_mem (t : DyadicTriangle) :
    Nat.card (TriangleAut t) ∈ ({1, 2, 3, 6} : Set ℕ) := by
  have hpos : 0 < Nat.card (TriangleAut t) := Nat.card_pos
  have hdvd : Nat.card (TriangleAut t) ∣ 6 := card_triangleAut_dvd_six t
  have hle : Nat.card (TriangleAut t) ≤ 6 := Nat.le_of_dvd (by decide) hdvd
  interval_cases h : Nat.card (TriangleAut t) <;> simp_all

/-- Construct a triangle automorphism from a `DyadicAffineGroup` automorphism preserving
`dyadicTriangleSet t`. -/
def triangleAutOfAffine (t : DyadicTriangle) (Φ : DyadicAffineGroup)
    (hΦ : Φ '' dyadicTriangleSet t = dyadicTriangleSet t) : TriangleAut t :=
  ⟨cbModeIsoOfAffine (convex_dyadicTriangleSet t) (convex_dyadicTriangleSet t) Φ hΦ⟩

@[simp, grind =]
theorem triangleAutOfAffine_apply (t : DyadicTriangle) (Φ : DyadicAffineGroup)
    (hΦ : Φ '' dyadicTriangleSet t = dyadicTriangleSet t) (x : dyadicTriangleSet t) :
    (triangleAutOfAffine t Φ hΦ x).1 = Φ x.1 := by
  change (cbModeIsoOfAffine (convex_dyadicTriangleSet t) (convex_dyadicTriangleSet t) Φ hΦ x).1 =
    Φ x.1
  rw [cbModeIsoOfAffine_coe]

/-- Vertex permutation `σ` is realized by an automorphism in `TriangleAut t` iff some
`Φ ∈ DyadicAffineGroup` permutes `t.points` according to `σ`. -/
theorem exists_triangleAut_with_perm_iff_exists_affineEquiv (t : DyadicTriangle)
    (σ : Equiv.Perm (Fin 3)) :
    (∃ φ : TriangleAut t, autPermHom t φ = σ) ↔
      ∃ Φ : DyadicAffineGroup, ∀ v : Fin 3, Φ (t.points v) = t.points (σ v) := by
  constructor
  · rintro ⟨φ, rfl⟩
    refine ⟨affineEquivOfCBModeIso φ.toIso, fun v ↦ ?_⟩
    rw [affineEquivOfCBModeIso_apply φ.toIso ⟨t.points v, point_mem_dyadicTriangleSet t v⟩]
    exact autPermHom_apply t φ v
  · rintro ⟨Φ, hΦ⟩
    have him := dyadicTriangleSet_image_eq_of_map_points Φ t t σ hΦ
    refine ⟨triangleAutOfAffine t Φ him, ?_⟩
    rw [autPermHom_eq_iff]
    intro v
    rw [triangleAutOfAffine_apply]
    exact hΦ v

/-- A linear matrix `M` with `IsUnit M.det` permuting the vertices of `hatTriangle i j m` via `σ`
(with translation `v₀`) induces a `TriangleAut`. -/
theorem exists_triangleAut_with_perm_of_mat2 (i : ℤ) {j m : ℕ} (hj : 0 < j) (hm : 0 < m)
    {σ : Equiv.Perm (Fin 3)} (M : Matrix (Fin 2) (Fin 2) Dyadic) (hM : IsUnit M.det)
    (v₀ : DyadicPlane)
    (hpts : ∀ v : Fin 3,
      v₀ + Matrix.vecMul (hatVertices i j m v) M = hatVertices i j m (σ v)) :
    ∃ φ : TriangleAut (hatTriangle i j m hj hm),
      autPermHom (hatTriangle i j m hj hm) φ = σ := by
  rw [exists_triangleAut_with_perm_iff_exists_affineEquiv]
  refine ⟨rowAffineEquiv M hM v₀, fun v ↦ ?_⟩
  rw [hatTriangle_points, rowAffineEquiv_apply, vadd_eq_add]
  exact hpts v

/-- Conjugation isomorphism `TriangleAut t₁ ≃* TriangleAut t₂` induced by `e : CBModeIso t₁ t₂`. -/
def triangleAut_mulEquiv_of_cbModeIso {t₁ t₂ : DyadicTriangle}
    (e : CBModeIso (convex_dyadicTriangleSet t₁) (convex_dyadicTriangleSet t₂)) :
    TriangleAut t₁ ≃* TriangleAut t₂ where
  toFun φ := ⟨e.symm.trans (φ.toIso.trans e)⟩
  invFun ψ := ⟨e.trans (ψ.toIso.trans e.symm)⟩
  left_inv φ := TriangleAut.ext (DFunLike.ext _ _ fun x ↦ by
    change e.symm (e (φ.toIso (e.symm (e x)))) = φ.toIso x
    simp [Convex.CommBinaryModeEquiv.symm_apply_apply])
  right_inv ψ := TriangleAut.ext (DFunLike.ext _ _ fun y ↦ by
    change e (e.symm (ψ.toIso (e (e.symm y)))) = ψ.toIso y
    simp [Convex.CommBinaryModeEquiv.apply_symm_apply])
  map_mul' φ₁ φ₂ := TriangleAut.ext (DFunLike.ext _ _ fun y ↦ by
    change e (φ₁.toIso (φ₂.toIso (e.symm y))) =
      e (φ₁.toIso (e.symm (e (φ₂.toIso (e.symm y)))))
    rw [Convex.CommBinaryModeEquiv.symm_apply_apply])

theorem card_triangleAut_eq_of_cbModeIso {t₁ t₂ : DyadicTriangle}
    (e : CBModeIso (convex_dyadicTriangleSet t₁) (convex_dyadicTriangleSet t₂)) :
    Nat.card (TriangleAut t₁) = Nat.card (TriangleAut t₂) :=
  Nat.card_congr (triangleAut_mulEquiv_of_cbModeIso e).toEquiv

/-- Side types are invariant under `autPermHom t φ`. -/
theorem sideType_autPermHom_eq {t : DyadicTriangle} (φ : TriangleAut t)
    {u v : Fin 3} (huv : u ≠ v) :
    sideType (t.points (autPermHom t φ u)) (t.points (autPermHom t φ v)) =
      sideType (t.points u) (t.points v) :=
  sideType_cbModeIso_eq φ.toIso (autPermHom_apply t φ) huv

private lemma isSwap_fin3_eq {s : Equiv.Perm (Fin 3)} (hs : s.IsSwap) :
    s = Equiv.swap 0 1 ∨ s = Equiv.swap 0 2 ∨ s = Equiv.swap 1 2 := by
  rcases hs with ⟨a, b, hab, rfl⟩
  fin_cases a <;> fin_cases b <;>
    first
    | exact absurd rfl hab
    | exact Or.inl rfl
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr rfl)
    | (rw [Equiv.swap_comm]; exact Or.inl rfl)
    | (rw [Equiv.swap_comm]; exact Or.inr (Or.inl rfl))
    | (rw [Equiv.swap_comm]; exact Or.inr (Or.inr rfl))

private lemma closure_pair_isSwap_eq_top {s₁ s₂ : Equiv.Perm (Fin 3)}
    (h1 : s₁.IsSwap) (h2 : s₂.IsSwap) (hne : s₁ ≠ s₂) :
    Subgroup.closure ({s₁, s₂} : Set (Equiv.Perm (Fin 3))) = ⊤ := by
  have hs1 : s₁ ∈ Subgroup.closure ({s₁, s₂} : Set (Equiv.Perm (Fin 3))) :=
    Subgroup.subset_closure (by simp)
  have hs2 : s₂ ∈ Subgroup.closure ({s₁, s₂} : Set (Equiv.Perm (Fin 3))) :=
    Subgroup.subset_closure (by simp)
  have hs3 : s₁ * s₂ * s₁ ∈ Subgroup.closure ({s₁, s₂} : Set (Equiv.Perm (Fin 3))) :=
    Subgroup.mul_mem _ (Subgroup.mul_mem _ hs1 hs2) hs1
  have hall : ∀ s : Equiv.Perm (Fin 3), s.IsSwap →
      s ∈ Subgroup.closure ({s₁, s₂} : Set (Equiv.Perm (Fin 3))) := by
    intro s hs
    rcases isSwap_fin3_eq h1 with rfl | rfl | rfl <;>
      rcases isSwap_fin3_eq h2 with rfl | rfl | rfl <;>
      rcases isSwap_fin3_eq hs with rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hne
      | exact hs1
      | exact hs2
      | (convert hs3 using 1; decide)
  rw [eq_top_iff, ← Equiv.Perm.closure_isSwap, Subgroup.closure_le]
  exact fun s hs ↦ hall s hs

/-- If `TriangleAut t` contains automorphisms realizing two distinct transpositions of `Fin 3`,
then `autPermHom t` is bijective, `TriangleAut t ≃* Equiv.Perm (Fin 3)`, `TriangleAut t ≃*
DihedralGroup 3`, and `Nat.card (TriangleAut t) = 6`. -/
theorem triangleAut_bijective_of_two_swaps (t : DyadicTriangle)
    {φ₁ φ₂ : TriangleAut t} (h1 : (autPermHom t φ₁).IsSwap)
    (h2 : (autPermHom t φ₂).IsSwap) (hne : autPermHom t φ₁ ≠ autPermHom t φ₂) :
    Function.Bijective (autPermHom t) ∧
      Nonempty (TriangleAut t ≃* Equiv.Perm (Fin 3)) ∧
      Nonempty (TriangleAut t ≃* DihedralGroup 3) ∧
      Nat.card (TriangleAut t) = 6 := by
  have hrange : (autPermHom t).range = ⊤ := by
    apply eq_top_iff.mpr
    rw [← closure_pair_isSwap_eq_top h1 h2 hne, Subgroup.closure_le]
    intro σ hσ
    rcases hσ with rfl | rfl
    · exact ⟨φ₁, rfl⟩
    · exact ⟨φ₂, rfl⟩
  have hsurj : Function.Surjective (autPermHom t) := MonoidHom.range_eq_top.mp hrange
  have hbij : Function.Bijective (autPermHom t) := ⟨autPermHom_injective t, hsurj⟩
  let ePerm : TriangleAut t ≃* Equiv.Perm (Fin 3) := MulEquiv.ofBijective (autPermHom t) hbij
  have hcard : Nat.card (TriangleAut t) = 6 := by
    rw [Nat.card_congr ePerm.toEquiv, Nat.card_perm, Nat.card_fin]
    decide
  let s : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let u : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  have hs : s * s = 1 := by decide
  have hu : u * u = 1 := by decide
  have hs1 : s ≠ 1 := by decide
  have hu1 : u ≠ 1 := by decide
  have hord : orderOf (s * u) = 3 := by
    have hpow : (s * u) ^ 3 = 1 := by decide
    have h1' : (s * u) ≠ 1 := by decide
    exact orderOf_eq_prime hpow h1'
  have hgen : Subgroup.closure ({s, u} : Set (Equiv.Perm (Fin 3))) = ⊤ :=
    closure_pair_isSwap_eq_top ⟨0, 1, by decide, rfl⟩ ⟨0, 2, by decide, rfl⟩ (by decide)
  let eDih : DihedralGroup 3 ≃* Equiv.Perm (Fin 3) :=
    TauCeti.dihedralGroupMulEquiv hs hu hs1 hu1 hord hgen
  exact ⟨hbij, ⟨ePerm⟩, ⟨ePerm.trans eDih.symm⟩, hcard⟩

/-- If `Nat.card (TriangleAut t) = 2`, then `TriangleAut t` is isomorphic to
`Multiplicative (ZMod 2)`. -/
theorem triangleAut_mulEquiv_zmod_two_of_card_eq_two (t : DyadicTriangle)
    (hcard : Nat.card (TriangleAut t) = 2) :
    Nonempty (TriangleAut t ≃* Multiplicative (ZMod 2)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcyc : IsCyclic (TriangleAut t) := isCyclic_of_prime_card hcard
  let e := zmodCyclicMulEquiv hcyc
  rw [hcard] at e
  exact ⟨e.symm⟩

/-- If `Nat.card (TriangleAut t) = 3`, then `TriangleAut t` is isomorphic to
`Multiplicative (ZMod 3)`. -/
theorem triangleAut_mulEquiv_zmod_three_of_card_eq_three (t : DyadicTriangle)
    (hcard : Nat.card (TriangleAut t) = 3) :
    Nonempty (TriangleAut t ≃* Multiplicative (ZMod 3)) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hcyc : IsCyclic (TriangleAut t) := isCyclic_of_prime_card hcard
  let e := zmodCyclicMulEquiv hcyc
  rw [hcard] at e
  exact ⟨e.symm⟩

end Papers.arxiv_2510_07244
