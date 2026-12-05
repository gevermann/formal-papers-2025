module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Kristian Haugland, "A lower bound on
   the number of bent squares", arXiv:2508.14605, https://arxiv.org/abs/2508.14605. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_14605.Defs
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import TauCeti.LinearAlgebra.Basis.SumExtend

/-!
# Type 2 Vectors and Quadratic Monomial Characterization

Formalizes the Type 2 Walsh-spectrum classification from Section 3 of Jan Kristian Haugland,
"A lower bound on the number of bent squares" (`arXiv:2508.14605`):

- `degTwoMonomial`: canonical degree-2 monomial `x ↦ x_0 * x_1` on `Fin m → ZMod 2` for
  `2 ≤ m`, together with `isEAEquivalent_degTwoMonomial_of_ne` showing every degree-2 monomial
  `x_i * x_j` (`i ≠ j`) is EA-equivalent to `degTwoMonomial`.
- `IsTypeTwoVector`: a vector `v : Fin (2 ^ m) → ℤ` whose nonzero entries are `± 2^(m - 1)`,
  whose support indices in `Fin m → ZMod 2` form a 2-dimensional affine subspace `S`, and whose
  number of positive entries `+2^(m - 1)` is odd.
- `isTypeTwoVector_iff_exists_isEAEquivalent`: complete bidirectional characterization showing
  that for `2 ≤ m` (`n = 2 * m ≥ 4`), `IsTypeTwoVector m v` holds if and only if `v` is the
  Walsh spectrum of a Boolean function EA-equivalent to `degTwoMonomial m hm`.

## Main declarations

- `Papers.arxiv_2508_14605.degTwoMonomial`,
  `Papers.arxiv_2508_14605.isEAEquivalent_degTwoMonomial_of_ne`: canonical quadratic monomial
  and EA-equivalence of all degree-2 monomials.
- `Papers.arxiv_2508_14605.IsTypeTwoVector`,
  `Papers.arxiv_2508_14605.IsTypeTwoVector.card_nonzero_eq_four`,
  `Papers.arxiv_2508_14605.IsTypeTwoVector.card_pos_eq_one_or_three`: Type 2 spectrum
  predicate and support/sign counts.
- `Papers.arxiv_2508_14605.isTypeTwoVector_iff_exists_isEAEquivalent`: bidirectional Type 2
  characterization.

## Source correspondence

- `bent_squares_3.tex`, Section 3 (`Bent squares`, L57).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_14605

open Finset

/-! ### Degree-2 Monomials and Adjoint Equivalences -/

section DegreeTwoMonomial

/-- Canonical degree-2 monomial `x ↦ x_0 * x_1` in `m ≥ 2` variables over `ZMod 2`. -/
def degTwoMonomial (m : ℕ) (hm : 2 ≤ m) : (Fin m → ZMod 2) → ZMod 2 :=
  fun x ↦ x ⟨0, by omega⟩ * x ⟨1, by omega⟩

/-- Definitional unfolding of `degTwoMonomial`. -/
lemma degTwoMonomial_def (m : ℕ) (hm : 2 ≤ m) :
    degTwoMonomial m hm = fun x ↦ x ⟨0, by omega⟩ * x ⟨1, by omega⟩ :=
  (rfl)

/-- Evaluation formula for `degTwoMonomial`. -/
@[simp, grind =]
lemma degTwoMonomial_apply (m : ℕ) (hm : 2 ≤ m) (x : Fin m → ZMod 2) :
    degTwoMonomial m hm x = x ⟨0, by omega⟩ * x ⟨1, by omega⟩ :=
  (rfl)

/-- Every degree-2 monomial `fun x ↦ x i * x j` (`i ≠ j`) is EA-equivalent to
`degTwoMonomial m hm`. -/
theorem isEAEquivalent_degTwoMonomial_of_ne {m : ℕ} (hm : 2 ≤ m) {i j : Fin m} (hij : i ≠ j) :
    IsEAEquivalent (degTwoMonomial m hm) (fun x ↦ x i * x j) := by
  let e₀ : Fin m := ⟨0, by omega⟩
  let e₁ : Fin m := ⟨1, by omega⟩
  have he01 : e₀ ≠ e₁ := fun h ↦ by
    have h' := congrArg Fin.val h
    dsimp [e₀, e₁] at h'
    omega
  let σ₁ : Equiv.Perm (Fin m) := Equiv.swap i e₀
  have hσ₁j : σ₁ j ≠ e₀ := by
    intro hEq
    exact hij.symm (σ₁.injective (hEq.trans (Equiv.swap_apply_left i e₀).symm))
  let σ₂ : Equiv.Perm (Fin m) := Equiv.swap (σ₁ j) e₁
  let σ : Equiv.Perm (Fin m) := (σ₁.trans σ₂).symm
  have hσ0 : σ e₀ = i := by
    rw [Equiv.symm_apply_eq, Equiv.trans_apply]
    symm
    change σ₂ (σ₁ i) = e₀
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hσ₁j.symm he01]
  have hσ1 : σ e₁ = j := by
    rw [Equiv.symm_apply_eq, Equiv.trans_apply]
    symm
    change σ₂ (σ₁ j) = e₁
    exact Equiv.swap_apply_left (σ₁ j) e₁
  let L : (Fin m → ZMod 2) ≃ₗ[ZMod 2] (Fin m → ZMod 2) :=
    { toFun := fun x k ↦ x (σ k)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun x k ↦ x (σ.symm k)
      left_inv := fun x ↦ funext fun k ↦ congrArg x (σ.apply_symm_apply k)
      right_inv := fun x ↦ funext fun k ↦ congrArg x (σ.symm_apply_apply k) }
  refine isEAEquivalent_iff.mpr ⟨L.toAffineEquiv, fun _ ↦ 0,
    isAffineBoolean_iff_exists_dotProduct.mpr ⟨0, 0, fun _ ↦ by simp⟩, fun x ↦ ?_⟩
  simp only [LinearEquiv.coe_toAffineEquiv, add_zero, degTwoMonomial_apply]
  change x i * x j = x (σ e₀) * x (σ e₁)
  rw [hσ0, hσ1]

private def adjLinearMap {m : ℕ}
    (f : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2)) :
    (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2) where
  toFun y i := dotProduct (f (Pi.single i 1)) y
  map_add' y₁ y₂ := funext fun i ↦ dotProduct_add _ y₁ y₂
  map_smul' r y := funext fun i ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, dotProduct_smul, RingHom.id_apply]

private lemma dotProduct_linearMap_left {m : ℕ}
    (f : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2)) (x y : Fin m → ZMod 2) :
    dotProduct (f x) y = dotProduct x (adjLinearMap f y) := by
  have hx : x = ∑ i : Fin m, x i • Pi.single i (1 : ZMod 2) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx, map_sum]
  simp only [map_smul, sum_dotProduct, smul_dotProduct, smul_eq_mul]
  rfl

private lemma adjLinearMap_id {m : ℕ} :
    adjLinearMap (LinearMap.id : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2)) =
      LinearMap.id := by
  apply LinearMap.ext
  intro y
  ext i
  change dotProduct (Pi.single i (1 : ZMod 2)) y = y i
  rw [single_dotProduct, one_mul]

private lemma adjLinearMap_comp {m : ℕ}
    (g f : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2)) :
    adjLinearMap (g.comp f) = (adjLinearMap f).comp (adjLinearMap g) := by
  apply LinearMap.ext
  intro y
  ext i
  change dotProduct (g (f (Pi.single i 1))) y = dotProduct (f (Pi.single i 1)) (adjLinearMap g y)
  exact dotProduct_linearMap_left g (f (Pi.single i 1)) y

private lemma adjLinearMap_adjLinearMap {m : ℕ}
    (f : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2)) :
    adjLinearMap (adjLinearMap f) = f := by
  apply LinearMap.ext
  intro y
  ext i
  have h1 : adjLinearMap (adjLinearMap f) y i =
      dotProduct (Pi.single i 1) (adjLinearMap (adjLinearMap f) y) := by
    rw [single_dotProduct, one_mul]
  rw [h1, ← dotProduct_linearMap_left (adjLinearMap f), dotProduct_comm,
    ← dotProduct_linearMap_left f, dotProduct_comm, single_dotProduct, one_mul]

private def adjLinearEquiv {m : ℕ}
    (E : (Fin m → ZMod 2) ≃ₗ[ZMod 2] (Fin m → ZMod 2)) :
    (Fin m → ZMod 2) ≃ₗ[ZMod 2] (Fin m → ZMod 2) where
  toLinearMap := adjLinearMap E.toLinearMap
  invFun := adjLinearMap E.symm.toLinearMap
  left_inv y := by
    have hc : (adjLinearMap E.symm.toLinearMap).comp (adjLinearMap E.toLinearMap) =
        LinearMap.id := by
      rw [← adjLinearMap_comp, LinearEquiv.comp_coe, E.symm_trans_self,
        LinearEquiv.refl_toLinearMap, adjLinearMap_id]
    exact LinearMap.congr_fun hc y
  right_inv y := by
    have hc : (adjLinearMap E.toLinearMap).comp (adjLinearMap E.symm.toLinearMap) =
        LinearMap.id := by
      rw [← adjLinearMap_comp, LinearEquiv.comp_coe, E.self_trans_symm,
        LinearEquiv.refl_toLinearMap, adjLinearMap_id]
    exact LinearMap.congr_fun hc y

private lemma adjLinearEquiv_adjLinearEquiv {m : ℕ}
    (E : (Fin m → ZMod 2) ≃ₗ[ZMod 2] (Fin m → ZMod 2)) :
    adjLinearEquiv (adjLinearEquiv E) = E := by
  apply LinearEquiv.ext
  intro y
  ext i
  exact congrArg (fun v : Fin m → ZMod 2 ↦ v i)
    (LinearMap.congr_fun (adjLinearMap_adjLinearMap E.toLinearMap) y)

private lemma zmod2Fun_add_self {α : Type*} (x : α → ZMod 2) : x + x = 0 := by
  ext k
  exact CharTwo.add_self_eq_zero (x k)

private lemma zmod2Fun_add_cancel {α : Type*} (x y : α → ZMod 2) : x + y + y = x := by
  rw [add_assoc, zmod2Fun_add_self, add_zero]

private lemma walshTransform_ea {m : ℕ}
    (f : (Fin m → ZMod 2) → ZMod 2)
    (π : (Fin m → ZMod 2) ≃ᵃ[ZMod 2] (Fin m → ZMod 2))
    (a : Fin m → ZMod 2) (c : ZMod 2) (y : Fin m → ZMod 2) :
    walshTransform (fun x ↦ f (π x) + dotProduct a x + c) y =
      zmodTwoSign (dotProduct (π.linear.symm (π 0)) (a + y) + c) *
        walshTransform f (adjLinearEquiv π.linear.symm (a + y)) := by
  let u := π 0
  have hπ : ∀ z : Fin m → ZMod 2, π.symm z = π.linear.symm z + π.linear.symm u := by
    intro z
    apply π.injective
    rw [π.apply_symm_apply]
    have hmap := π.map_vadd 0 (π.linear.symm z + π.linear.symm u)
    rw [vadd_eq_add, add_zero] at hmap
    rw [hmap, map_add, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, vadd_eq_add]
    symm
    change z + u + u = z
    exact zmod2Fun_add_cancel z u
  rw [walshTransform_def, ← Equiv.sum_comp π.symm.toEquiv]
  have hterm : ∀ z : Fin m → ZMod 2,
      zmodTwoSign (f (π (π.symm.toEquiv z)) + dotProduct a (π.symm.toEquiv z) + c +
          dotProduct (π.symm.toEquiv z) y) =
        zmodTwoSign (dotProduct (π.linear.symm u) (a + y) + c) *
          zmodTwoSign (f z + dotProduct z (adjLinearEquiv π.linear.symm (a + y))) := by
    intro z
    rw [← zmodTwoSign_add]
    congr 1
    change f (π (π.symm z)) + dotProduct a (π.symm z) + c + dotProduct (π.symm z) y = _
    have hadj : dotProduct z (adjLinearEquiv π.linear.symm (a + y)) =
        dotProduct (π.linear.symm z) (a + y) :=
      (dotProduct_linearMap_left π.linear.symm.toLinearMap z (a + y)).symm
    rw [π.apply_symm_apply, hπ z, dotProduct_add, add_dotProduct, hadj, dotProduct_add,
      dotProduct_add, dotProduct_comm a (π.linear.symm z), dotProduct_comm a (π.linear.symm u)]
    ring
  simp_rw [hterm, ← Finset.mul_sum, walshTransform_def]
  rfl

end DegreeTwoMonomial

/-! ### Type 2 Vector Predicate and Exact Spectrum of `degTwoMonomial` -/

section TypeTwoDefs

/-- A vector `v : Fin (2 ^ m) → ℤ` is of *Type 2* if its nonzero entries are `± 2^(m - 1)`,
their indices in `Fin m → ZMod 2` form a 2-dimensional affine subspace `S`, and the number of
positive entries `+2^(m - 1)` is odd. -/
def IsTypeTwoVector (m : ℕ) (v : Fin (2 ^ m) → ℤ) : Prop :=
  ∃ S : AffineSubspace (ZMod 2) (Fin m → ZMod 2),
    (S : Set (Fin m → ZMod 2)).Nonempty ∧
    Module.finrank (ZMod 2) S.direction = 2 ∧
    (∀ y : Fin m → ZMod 2, y ∉ S → v (lexIdx m y) = 0) ∧
    (∀ y : Fin m → ZMod 2, y ∈ S →
      v (lexIdx m y) = (2 : ℤ) ^ (m - 1) ∨ v (lexIdx m y) = -((2 : ℤ) ^ (m - 1))) ∧
    Odd #{y : Fin m → ZMod 2 | v (lexIdx m y) = (2 : ℤ) ^ (m - 1)}

/-- Definitional unfolding of `IsTypeTwoVector`. -/
lemma isTypeTwoVector_def (m : ℕ) (v : Fin (2 ^ m) → ℤ) :
    IsTypeTwoVector m v =
      ∃ S : AffineSubspace (ZMod 2) (Fin m → ZMod 2),
        (S : Set (Fin m → ZMod 2)).Nonempty ∧
        Module.finrank (ZMod 2) S.direction = 2 ∧
        (∀ y : Fin m → ZMod 2, y ∉ S → v (lexIdx m y) = 0) ∧
        (∀ y : Fin m → ZMod 2, y ∈ S →
          v (lexIdx m y) = (2 : ℤ) ^ (m - 1) ∨ v (lexIdx m y) = -((2 : ℤ) ^ (m - 1))) ∧
        Odd #{y : Fin m → ZMod 2 | v (lexIdx m y) = (2 : ℤ) ^ (m - 1)} :=
  (rfl)

/-- Logical characterization of `IsTypeTwoVector`. -/
@[simp, grind =]
lemma isTypeTwoVector_iff {m : ℕ} {v : Fin (2 ^ m) → ℤ} :
    IsTypeTwoVector m v ↔
      ∃ S : AffineSubspace (ZMod 2) (Fin m → ZMod 2),
        (S : Set (Fin m → ZMod 2)).Nonempty ∧
        Module.finrank (ZMod 2) S.direction = 2 ∧
        (∀ y : Fin m → ZMod 2, y ∉ S → v (lexIdx m y) = 0) ∧
        (∀ y : Fin m → ZMod 2, y ∈ S →
          v (lexIdx m y) = (2 : ℤ) ^ (m - 1) ∨ v (lexIdx m y) = -((2 : ℤ) ^ (m - 1))) ∧
        Odd #{y : Fin m → ZMod 2 | v (lexIdx m y) = (2 : ℤ) ^ (m - 1)} :=
  Iff.rfl

private def finTwoSumTailEquiv (m : ℕ) (hm : 2 ≤ m) :
    Fin m ≃ Fin 2 ⊕ {k : Fin m // 2 ≤ k.val} where
  toFun k := if h0 : k.val = 0 then .inl 0 else if h1 : k.val = 1 then .inl 1 else
    .inr ⟨k, by omega⟩
  invFun
    | .inl 0 => ⟨0, by omega⟩
    | .inl 1 => ⟨1, by omega⟩
    | .inr k => k.1
  left_inv k := by
    dsimp only
    split_ifs with h0 h1
    · exact Fin.ext h0.symm
    · exact Fin.ext h1.symm
    · rfl
  right_inv
    | .inl 0 => by simp
    | .inl 1 => by simp
    | .inr k => by
      have hk : 2 ≤ k.1.val := k.2
      have h0 : k.1.val ≠ 0 := by omega
      have h1 : k.1.val ≠ 1 := by omega
      simp [h0, h1]

private def splitTwoEquiv (m : ℕ) (hm : 2 ≤ m) :
    (Fin m → ZMod 2) ≃ (ZMod 2 × ZMod 2) × ({k : Fin m // 2 ≤ k.val} → ZMod 2) where
  toFun x := ((x ⟨0, by omega⟩, x ⟨1, by omega⟩), fun k ↦ x k.1)
  invFun p k :=
    if h0 : k.val = 0 then p.1.1 else if h1 : k.val = 1 then p.1.2 else p.2 ⟨k, by omega⟩
  left_inv x := by
    ext k
    dsimp only
    split_ifs with h0 h1
    · exact congrArg x (Fin.ext h0.symm)
    · exact congrArg x (Fin.ext h1.symm)
    · rfl
  right_inv p := by
    refine Prod.ext (Prod.ext ?_ ?_) (funext fun k ↦ ?_)
    · simp
    · simp
    · have hk := k.2
      have h0 : k.1.val ≠ 0 := by omega
      have h1 : k.1.val ≠ 1 := by omega
      simp [h0, h1]

private def baseSubmodule (m : ℕ) : Submodule (ZMod 2) (Fin m → ZMod 2) where
  carrier := {y : Fin m → ZMod 2 | ∀ k : Fin m, 2 ≤ k.val → y k = 0}
  zero_mem' _ _ := rfl
  add_mem' ha hb k hk := by simp [ha k hk, hb k hk]
  smul_mem' c _ ha k hk := by simp [ha k hk]

private def baseSubspace (m : ℕ) : AffineSubspace (ZMod 2) (Fin m → ZMod 2) :=
  (baseSubmodule m).toAffineSubspace

private lemma mem_baseSubspace_iff {m : ℕ} {y : Fin m → ZMod 2} :
    y ∈ baseSubspace m ↔ ∀ k : Fin m, 2 ≤ k.val → y k = 0 :=
  Iff.rfl

private lemma baseSubspace_nonempty (m : ℕ) :
    (baseSubspace m : Set (Fin m → ZMod 2)).Nonempty :=
  ⟨0, fun _ _ ↦ rfl⟩

private lemma finrank_direction_baseSubspace {m : ℕ} (hm : 2 ≤ m) :
    Module.finrank (ZMod 2) (baseSubspace m).direction = 2 := by
  rw [baseSubspace, Submodule.toAffineSubspace_direction]
  let e0 : Fin m := ⟨0, by omega⟩
  let e1 : Fin m := ⟨1, by omega⟩
  let φ : baseSubmodule m ≃ₗ[ZMod 2] (Fin 2 → ZMod 2) :=
    { toFun := fun v ↦ ![v.1 e0, v.1 e1]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun r u ↦ by ext i; fin_cases i <;> rfl
      invFun := fun p ↦
        ⟨fun k ↦ if k.val = 0 then p 0 else if k.val = 1 then p 1 else 0,
          fun k hk ↦ by
            have h0 : k.val ≠ 0 := by omega
            have h1 : k.val ≠ 1 := by omega
            simp [h0, h1]⟩
      left_inv := fun v ↦ by
        apply Subtype.ext
        ext k
        dsimp only
        split_ifs with h0 h1
        · exact congrArg v.1 (Fin.ext h0.symm)
        · exact congrArg v.1 (Fin.ext h1.symm)
        · have hk2 : 2 ≤ k.val := by omega
          exact (v.2 k hk2).symm
      right_inv := fun p ↦ by
        ext i
        fin_cases i <;> simp [e0, e1] }
  rw [φ.finrank_eq, Module.finrank_fin_fun]

private lemma walshTransform_degTwoMonomial {m : ℕ} (hm : 2 ≤ m) (y : Fin m → ZMod 2) :
    walshTransform (degTwoMonomial m hm) y =
      if ∀ k : Fin m, 2 ≤ k.val → y k = 0 then
        if y ⟨0, by omega⟩ = 1 ∧ y ⟨1, by omega⟩ = 1
        then -((2 : ℤ) ^ (m - 1)) else (2 : ℤ) ^ (m - 1)
      else 0 := by
  classical
  let e₀ : Fin m := ⟨0, by omega⟩
  let e₁ : Fin m := ⟨1, by omega⟩
  have hcard_tail : Fintype.card {k : Fin m // 2 ≤ k.val} = m - 2 := by
    have h := Fintype.card_congr (finTwoSumTailEquiv m hm)
    rw [Fintype.card_fin, Fintype.card_sum, Fintype.card_fin] at h
    omega
  rw [walshTransform_def, ← Equiv.sum_comp (splitTwoEquiv m hm).symm, Fintype.sum_prod_type]
  have hdot : ∀ (p : ZMod 2 × ZMod 2) (x' : {k : Fin m // 2 ≤ k.val} → ZMod 2),
      degTwoMonomial m hm ((splitTwoEquiv m hm).symm (p, x')) +
          dotProduct ((splitTwoEquiv m hm).symm (p, x')) y =
        (p.1 * p.2 + p.1 * y e₀ + p.2 * y e₁) +
          ∑ k : {k : Fin m // 2 ≤ k.val}, x' k * y k.1 := by
    intro p x'
    have hx0 : (splitTwoEquiv m hm).symm (p, x') e₀ = p.1 := by simp [splitTwoEquiv, e₀]
    have hx1 : (splitTwoEquiv m hm).symm (p, x') e₁ = p.2 := by simp [splitTwoEquiv, e₁]
    rw [degTwoMonomial_apply, hx0, hx1, dotProduct,
      ← Equiv.sum_comp (finTwoSumTailEquiv m hm).symm, Fintype.sum_sum_type, Fin.sum_univ_two]
    have hinl0 : (finTwoSumTailEquiv m hm).symm (.inl 0) = e₀ := rfl
    have hinl1 : (finTwoSumTailEquiv m hm).symm (.inl 1) = e₁ := rfl
    rw [hinl0, hinl1, hx0, hx1]
    have htail : ∀ k : {k : Fin m // 2 ≤ k.val},
        ((splitTwoEquiv m hm).symm (p, x')) ((finTwoSumTailEquiv m hm).symm (.inr k)) *
            y ((finTwoSumTailEquiv m hm).symm (.inr k)) =
          x' k * y k.1 := by
      intro k
      have hk : (finTwoSumTailEquiv m hm).symm (.inr k) = k.1 := rfl
      have hk2 := k.2
      have hk0 : k.1.val ≠ 0 := by omega
      have hk1 : k.1.val ≠ 1 := by omega
      rw [hk]
      simp [splitTwoEquiv, hk0, hk1]
    simp_rw [htail]
    ring
  have hterm : ∀ (p : ZMod 2 × ZMod 2) (x' : {k : Fin m // 2 ≤ k.val} → ZMod 2),
      zmodTwoSign (degTwoMonomial m hm ((splitTwoEquiv m hm).symm (p, x')) +
          dotProduct ((splitTwoEquiv m hm).symm (p, x')) y) =
        zmodTwoSign (p.1 * p.2 + p.1 * y e₀ + p.2 * y e₁) *
          zmodTwoSign (∑ k : {k : Fin m // 2 ≤ k.val}, x' k * y k.1) := fun p x' ↦ by
    rw [hdot p x', zmodTwoSign_add]
  simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
  have hfirst : (∑ p : ZMod 2 × ZMod 2,
      zmodTwoSign (p.1 * p.2 + p.1 * y e₀ + p.2 * y e₁)) =
      if y e₀ = 1 ∧ y e₁ = 1 then (-2 : ℤ) else 2 := by
    have hzsum : ∀ f : ZMod 2 → ℤ, (∑ x : ZMod 2, f x) = f 0 + f 1 := fun f ↦ by
      rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]
    have hy0 : y e₀ = 0 ∨ y e₀ = 1 := by
      generalize y e₀ = z
      fin_cases z <;> [exact Or.inl rfl; exact Or.inr rfl]
    have hy1 : y e₁ = 0 ∨ y e₁ = 1 := by
      generalize y e₁ = z
      fin_cases z <;> [exact Or.inl rfl; exact Or.inr rfl]
    rw [Fintype.sum_prod_type]
    simp_rw [hzsum]
    rcases hy0 with h00 | h01 <;> rcases hy1 with h10 | h11
    · simp [h00, h10]
    · simp [h00, h11]
    · simp [h01, h10]
    · simp [h01, h11]
  have hsecond : (∑ x' : {k : Fin m // 2 ≤ k.val} → ZMod 2,
      zmodTwoSign (∑ k : {k : Fin m // 2 ≤ k.val}, x' k * y k.1)) =
      if ∀ k : Fin m, 2 ≤ k.val → y k = 0 then (2 : ℤ) ^ (m - 2) else 0 := by
    split_ifs with hy
    · have hzero : ∀ x' : {k : Fin m // 2 ≤ k.val} → ZMod 2,
          (∑ k : {k : Fin m // 2 ≤ k.val}, x' k * y k.1) = 0 := by
        intro x'
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [hy k.1 k.2, mul_zero]
      simp [hzero, hcard_tail]
    · push Not at hy
      obtain ⟨k₀, hk₀, hyk⟩ := hy
      have hyk1 : y k₀ = 1 := by
        generalize y k₀ = z at hyk ⊢
        fin_cases z <;> [exact absurd rfl hyk; rfl]
      let k' : {k : Fin m // 2 ≤ k.val} := ⟨k₀, hk₀⟩
      let τ : ({k : Fin m // 2 ≤ k.val} → ZMod 2) ≃ ({k : Fin m // 2 ≤ k.val} → ZMod 2) :=
        { toFun := fun x' ↦ x' + Pi.single k' 1
          invFun := fun x' ↦ x' + Pi.single k' 1
          left_inv := fun x' ↦ by
            ext i; simp only [Pi.add_apply]; rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
          right_inv := fun x' ↦ by
            ext i; simp only [Pi.add_apply]; rw [add_assoc, CharTwo.add_self_eq_zero, add_zero] }
      have hneg : ∀ x', zmodTwoSign (∑ k, τ x' k * y k.1) =
          - zmodTwoSign (∑ k, x' k * y k.1) := by
        intro x'
        have hsum : (∑ k, τ x' k * y k.1) = (∑ k, x' k * y k.1) + 1 := by
          dsimp [τ]
          simp only [add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul,
            one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          change (∑ k, x' k * y k.1) + y k₀ = _
          rw [hyk1]
        rw [hsum, zmodTwoSign_add, zmodTwoSign_one, mul_neg_one]
      let S := ∑ x' : {k : Fin m // 2 ≤ k.val} → ZMod 2, zmodTwoSign (∑ k, x' k * y k.1)
      have hS : S = -S := by
        calc
          S = ∑ x', zmodTwoSign (∑ k, τ x' k * y k.1) := (Equiv.sum_comp τ _).symm
          _ = ∑ x', - zmodTwoSign (∑ k, x' k * y k.1) := Finset.sum_congr rfl fun x' _ ↦ hneg x'
          _ = -S := by rw [Finset.sum_neg_distrib]
      omega
  rw [hfirst, hsecond]
  split_ifs with hy h01
  · rw [show (-2 : ℤ) * (2 : ℤ) ^ (m - 2) = -((2 : ℤ) * (2 : ℤ) ^ (m - 2)) by ring,
      ← pow_succ', show m - 2 + 1 = m - 1 by omega]
  · simp
  · rw [← pow_succ', show m - 2 + 1 = m - 1 by omega]
  · simp

end TypeTwoDefs

/-! ### Support, Sign Parity, and Bidirectional Type 2 Theorem -/

section TypeTwoCharacterization

private lemma card_four_elts {α : Type*} [DecidableEq α] {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    #({a, b, c, d} : Finset α) = 4 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac, had])]
  rw [Finset.card_insert_of_notMem (by simp [hbc, hbd])]
  rw [Finset.card_pair hcd]

private lemma affine_four_point_sum {m : ℕ}
    (S : AffineSubspace (ZMod 2) (Fin m → ZMod 2))
    (p₀ d₁ d₂ : Fin m → ZMod 2)
    (hS : ∀ y, y ∈ S ↔ y = p₀ ∨ y = p₀ + d₁ ∨ y = p₀ + d₂ ∨ y = p₀ + d₁ + d₂)
    (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) (hd₁₂ : d₁ ≠ d₂) :
    ∃ T : Finset (Fin m → ZMod 2),
      (∀ y, y ∈ T ↔ y ∈ S) ∧ #T = 4 ∧ ∑ y ∈ T, y = 0 ∧
        T = {p₀, p₀ + d₁, p₀ + d₂, p₀ + d₁ + d₂} := by
  let T : Finset (Fin m → ZMod 2) := {p₀, p₀ + d₁, p₀ + d₂, p₀ + d₁ + d₂}
  have h01 : p₀ ≠ p₀ + d₁ := fun h ↦ hd₁ (by
    have h' := congrArg (p₀ + ·) h
    rw [zmod2Fun_add_self, ← add_assoc, zmod2Fun_add_self, zero_add] at h'
    exact h'.symm)
  have h02 : p₀ ≠ p₀ + d₂ := fun h ↦ hd₂ (by
    have h' := congrArg (p₀ + ·) h
    rw [zmod2Fun_add_self, ← add_assoc, zmod2Fun_add_self, zero_add] at h'
    exact h'.symm)
  have h03 : p₀ ≠ p₀ + d₁ + d₂ := fun h ↦ hd₁₂ (by
    ext k
    have hk := congrFun h k
    simp only [Pi.add_apply] at hk
    have hk' := congrArg (· + p₀ k + d₂ k) hk
    ring_nf at hk'
    rw [show (2 : ZMod 2) = 0 by decide] at hk'
    simpa using hk'.symm)
  have h12 : p₀ + d₁ ≠ p₀ + d₂ := fun h ↦ hd₁₂ (add_left_cancel h)
  have h13 : p₀ + d₁ ≠ p₀ + d₁ + d₂ := fun h ↦ hd₂ (by
    have h' := congrArg ((p₀ + d₁) + ·) h
    rw [zmod2Fun_add_self, ← add_assoc, zmod2Fun_add_self, zero_add] at h'
    exact h'.symm)
  have h23 : p₀ + d₂ ≠ p₀ + d₁ + d₂ := fun h ↦ hd₁ (by
    have h' := congrArg (· + (p₀ + d₂)) h
    ext k
    have hk := congrFun h' k
    simp only [Pi.add_apply] at hk
    ring_nf at hk
    rw [show (2 : ZMod 2) = 0 by decide] at hk
    simpa using hk.symm)
  refine ⟨T, fun y ↦ ?_, card_four_elts h01 h02 h03 h12 h13 h23, ?_, rfl⟩
  · simp [T, hS y]
  · rw [Finset.sum_insert (by simp [h01, h02, h03]),
      Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23]
    ext k
    simp only [Pi.add_apply]
    ring_nf
    rw [show (4 : ZMod 2) = 0 by decide, show (2 : ZMod 2) = 0 by decide]
    simp

private lemma four_elts_of_finrank_two {m : ℕ}
    {S : AffineSubspace (ZMod 2) (Fin m → ZMod 2)}
    (hne : (S : Set (Fin m → ZMod 2)).Nonempty)
    (hdim : Module.finrank (ZMod 2) S.direction = 2) :
    ∃ (p₀ : Fin m → ZMod 2) (d₁ d₂ : Fin m → ZMod 2),
      p₀ ∈ S ∧ d₁ ∈ S.direction ∧ d₂ ∈ S.direction ∧
      LinearIndependent (ZMod 2) ![d₁, d₂] ∧
      (∀ y, y ∈ S ↔ y = p₀ ∨ y = p₀ + d₁ ∨ y = p₀ + d₂ ∨ y = p₀ + d₁ + d₂) := by
  obtain ⟨p₀, hp₀⟩ := hne
  let b : Module.Basis (Fin 2) (ZMod 2) S.direction :=
    Module.finBasisOfFinrankEq (ZMod 2) S.direction hdim
  let d₁ : Fin m → ZMod 2 := (b 0).1
  let d₂ : Fin m → ZMod 2 := (b 1).1
  have hlin_sub : LinearIndependent (ZMod 2) ![b 0, b 1] := by
    have hfun : ![b 0, b 1] = b := by
      ext i
      fin_cases i <;> rfl
    rw [hfun]
    exact b.linearIndependent
  have hlin : LinearIndependent (ZMod 2) ![d₁, d₂] := by
    have hcomp : ![d₁, d₂] = S.direction.subtype ∘ ![b 0, b 1] := by
      ext i
      fin_cases i <;> rfl
    rw [hcomp]
    exact hlin_sub.map' S.direction.subtype S.direction.ker_subtype
  refine ⟨p₀, d₁, d₂, hp₀, (b 0).2, (b 1).2, hlin, fun y ↦ ?_⟩
  constructor
  · intro hy
    have hmem : y -ᵥ p₀ ∈ S.direction := AffineSubspace.vsub_mem_direction hy hp₀
    let v : S.direction := ⟨y -ᵥ p₀, hmem⟩
    have hv : v = (b.repr v 0) • b 0 + (b.repr v 1) • b 1 := by
      have hs := b.sum_repr v
      rw [Fin.sum_univ_two] at hs
      exact hs.symm
    have hveq : y = p₀ + (b.repr v 0) • d₁ + (b.repr v 1) • d₂ := by
      have hvval := congrArg Subtype.val hv
      change y - p₀ = (b.repr v 0) • d₁ + (b.repr v 1) • d₂ at hvval
      have := congrArg (· + p₀) hvval
      simp only [sub_add_cancel] at this
      rw [this]
      ring
    have hc0 : b.repr v 0 = 0 ∨ b.repr v 0 = 1 := by
      generalize b.repr v 0 = z
      fin_cases z <;> [exact Or.inl rfl; exact Or.inr rfl]
    have hc1 : b.repr v 1 = 0 ∨ b.repr v 1 = 1 := by
      generalize b.repr v 1 = z
      fin_cases z <;> [exact Or.inl rfl; exact Or.inr rfl]
    rcases hc0 with h00 | h01 <;> rcases hc1 with h10 | h11
    · left; rw [hveq, h00, h10]; simp
    · right; right; left; rw [hveq, h00, h11]; simp
    · right; left; rw [hveq, h01, h10]; simp
    · right; right; right; rw [hveq, h01, h11]; simp
  · rintro (rfl | rfl | rfl | rfl)
    · exact hp₀
    · simpa [vadd_eq_add, add_comm] using AffineSubspace.vadd_mem_of_mem_direction (b 0).2 hp₀
    · simpa [vadd_eq_add, add_comm] using AffineSubspace.vadd_mem_of_mem_direction (b 1).2 hp₀
    · have h12 : d₁ + d₂ ∈ S.direction := S.direction.add_mem (b 0).2 (b 1).2
      have hmem := AffineSubspace.vadd_mem_of_mem_direction h12 hp₀
      simpa [vadd_eq_add, add_comm, add_left_comm, add_assoc] using hmem

/-- A Type 2 vector has exactly `4` nonzero entries. -/
theorem IsTypeTwoVector.card_nonzero_eq_four {m : ℕ}
    {v : Fin (2 ^ m) → ℤ} (hv : IsTypeTwoVector m v) :
    #{j : Fin (2 ^ m) | v j ≠ 0} = 4 := by
  classical
  rcases isTypeTwoVector_iff.mp hv with ⟨S, hne, hdim, hzero, hpm, _⟩
  obtain ⟨p₀, d₁, d₂, _, _, _, hlin, hS⟩ := four_elts_of_finrank_two hne hdim
  have hd₁ : d₁ ≠ 0 := hlin.ne_zero 0
  have hd₂ : d₂ ≠ 0 := hlin.ne_zero 1
  have hd₁₂ : d₁ ≠ d₂ := by
    intro hEq
    exact (by decide : (0 : Fin 2) ≠ 1) (hlin.injective hEq)
  obtain ⟨T, hTmem, hTcard, _, _⟩ := affine_four_point_sum S p₀ d₁ d₂ hS hd₁ hd₂ hd₁₂
  have h2 : (2 : ℤ) ^ (m - 1) ≠ 0 := pow_ne_zero (m - 1) (by norm_num)
  have hbij : #{j : Fin (2 ^ m) | v j ≠ 0} = #T := by
    refine Finset.card_bij (fun j _ ↦ (lexIdx m).symm j) ?_ ?_ ?_
    · intro j hj
      rw [hTmem]
      by_contra hns
      have hjv := (Finset.mem_filter.mp hj).2
      have := hzero ((lexIdx m).symm j) hns
      simp only [Equiv.apply_symm_apply] at this
      exact hjv this
    · intro j₁ _ j₂ _ hEq
      exact (lexIdx m).symm.injective hEq
    · intro y hy
      refine ⟨lexIdx m y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Equiv.symm_apply_apply _ y⟩
      rcases hpm y ((hTmem y).mp hy) with hpos | hneg
      · rw [hpos]; exact h2
      · rw [hneg]; exact neg_ne_zero.mpr h2
  rw [hbij, hTcard]

/-- A Type 2 vector has either `1` or `3` positive entries `+2^(m - 1)`. -/
theorem IsTypeTwoVector.card_pos_eq_one_or_three {m : ℕ}
    {v : Fin (2 ^ m) → ℤ} (hv : IsTypeTwoVector m v) :
    #{j : Fin (2 ^ m) | v j = (2 : ℤ) ^ (m - 1)} = 1 ∨
      #{j : Fin (2 ^ m) | v j = (2 : ℤ) ^ (m - 1)} = 3 := by
  classical
  have hne : (0 : ℤ) < (2 : ℤ) ^ (m - 1) := by positivity
  have hsub : Finset.univ.filter (fun j : Fin (2 ^ m) ↦ v j = (2 : ℤ) ^ (m - 1)) ⊆
      Finset.univ.filter (fun j : Fin (2 ^ m) ↦ v j ≠ 0) := by
    intro j hj
    rw [Finset.mem_filter] at hj ⊢
    exact ⟨Finset.mem_univ _, by rw [hj.2]; exact hne.ne'⟩
  have hle : #{j : Fin (2 ^ m) | v j = (2 : ℤ) ^ (m - 1)} ≤ 4 := by
    rw [← hv.card_nonzero_eq_four]
    exact Finset.card_le_card hsub
  have hcard_eq : #{y : Fin m → ZMod 2 | v (lexIdx m y) = (2 : ℤ) ^ (m - 1)} =
      #{j : Fin (2 ^ m) | v j = (2 : ℤ) ^ (m - 1)} := by
    refine Finset.card_bij (fun y _ ↦ lexIdx m y) ?_ ?_ ?_
    · intro y hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩
    · intro y₁ _ y₂ _ hEq
      exact (lexIdx m).injective hEq
    · intro j hj
      exact ⟨(lexIdx m).symm j,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hj).2⟩,
        Equiv.apply_symm_apply _ j⟩
  obtain ⟨_, _, _, _, _, hodd⟩ := isTypeTwoVector_iff.mp hv
  rw [hcard_eq] at hodd
  rcases hodd with ⟨k, hk⟩
  omega

private lemma sign_ite_mul {m : ℕ} {s w : ℤ}
    (hs : s = 1 ∨ s = -1) (hw : w = (2 : ℤ) ^ (m - 1) ∨ w = -((2 : ℤ) ^ (m - 1))) :
    (if s * w = (2 : ℤ) ^ (m - 1) then (1 : ℤ) else -1) =
      s * (if w = (2 : ℤ) ^ (m - 1) then (1 : ℤ) else -1) := by
  have hpos : (0 : ℤ) < (2 : ℤ) ^ (m - 1) := by positivity
  rcases hs with rfl | rfl <;> rcases hw with rfl | rfl
  · simp
  · have hne : -((2 : ℤ) ^ (m - 1)) ≠ (2 : ℤ) ^ (m - 1) := by omega
    simp [hne]
  · have hne : -((2 : ℤ) ^ (m - 1)) ≠ (2 : ℤ) ^ (m - 1) := by omega
    simp [hne]
  · have hne : -((2 : ℤ) ^ (m - 1)) ≠ (2 : ℤ) ^ (m - 1) := by omega
    simp [hne]

private lemma isTypeTwoVector_of_isEAEquivalent {m : ℕ} (hm : 2 ≤ m)
    {g : (Fin m → ZMod 2) → ZMod 2} (hg : IsEAEquivalent (degTwoMonomial m hm) g) :
    IsTypeTwoVector m (walshSpectrumVec g) := by
  classical
  rcases isEAEquivalent_iff.mp hg with ⟨π, h, hh, hg_eq⟩
  rcases isAffineBoolean_iff_exists_dotProduct.mp hh with ⟨a, c, hh_eq⟩
  have hgfun : g = fun x ↦ degTwoMonomial m hm (π x) + dotProduct a x + c := by
    ext x
    rw [hg_eq x, hh_eq x]
    ring
  subst hgfun
  let L := adjLinearEquiv π.linear.symm
  let φ : (Fin m → ZMod 2) ≃ᵃ[ZMod 2] (Fin m → ZMod 2) :=
    L.toAffineEquiv.trans (AffineEquiv.constVAdd (ZMod 2) (Fin m → ZMod 2) (L a))
  have hφ_apply : ∀ y : Fin m → ZMod 2, φ y = L (a + y) := by
    intro y
    dsimp [φ]
    rw [AffineEquiv.constVAdd_apply, vadd_eq_add, map_add, add_comm (L a)]
  let S : AffineSubspace (ZMod 2) (Fin m → ZMod 2) :=
    (baseSubspace m).map φ.symm.toAffineMap
  have hS_mem : ∀ y : Fin m → ZMod 2, y ∈ S ↔ φ y ∈ baseSubspace m := by
    intro y
    constructor
    · rintro ⟨z, hz, rfl⟩
      simpa using hz
    · intro hy
      exact ⟨φ y, hy, φ.symm_apply_apply y⟩
  have hS_ne : (S : Set (Fin m → ZMod 2)).Nonempty := by
    obtain ⟨z₀, hz₀⟩ := baseSubspace_nonempty m
    exact ⟨φ.symm z₀, z₀, hz₀, rfl⟩
  have hS_dim : Module.finrank (ZMod 2) S.direction = 2 := by
    rw [AffineSubspace.map_direction, AffineEquiv.coe_linear,
      φ.symm.linear.finrank_map_eq, finrank_direction_baseSubspace hm]
  let e₀ : Fin m := ⟨0, by omega⟩
  let e₁ : Fin m := ⟨1, by omega⟩
  let u₀ : Fin m → ZMod 2 := Pi.single e₀ 1
  let u₁ : Fin m → ZMod 2 := Pi.single e₁ 1
  have hu01 : e₀ ≠ e₁ := fun h ↦ by
    have h' := congrArg Fin.val h
    dsimp [e₀, e₁] at h'
    omega
  let T₀ : Finset (Fin m → ZMod 2) := {0, u₀, u₁, u₀ + u₁}
  have hT₀_mem : ∀ z : Fin m → ZMod 2, z ∈ T₀ ↔ z ∈ baseSubspace m := by
    intro z
    constructor
    · intro hz
      simp only [T₀, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact fun _ _ ↦ rfl
      · intro k hk
        have hne : k ≠ e₀ := fun h ↦ by rw [h] at hk; simp [e₀] at hk
        simp [u₀, Pi.single_eq_of_ne hne]
      · intro k hk
        have hne : k ≠ e₁ := fun h ↦ by rw [h] at hk; simp [e₁] at hk
        simp [u₁, Pi.single_eq_of_ne hne]
      · intro k hk
        have hne0 : k ≠ e₀ := fun h ↦ by rw [h] at hk; simp [e₀] at hk
        have hne1 : k ≠ e₁ := fun h ↦ by rw [h] at hk; simp [e₁] at hk
        simp [u₀, u₁, Pi.single_eq_of_ne hne0, Pi.single_eq_of_ne hne1]
    · intro hz
      have hzq : z = z e₀ • u₀ + z e₁ • u₁ := by
        ext k
        by_cases hk0 : k = e₀
        · subst hk0; simp [u₀, u₁, hu01]
        · by_cases hk1 : k = e₁
          · subst hk1; simp [u₀, u₁, hu01.symm]
          · have hk2 : 2 ≤ k.val := by
              have hk0' : k.val ≠ 0 := fun h ↦ hk0 (Fin.ext h)
              have hk1' : k.val ≠ 1 := fun h ↦ hk1 (Fin.ext h)
              omega
            rw [mem_baseSubspace_iff.mp hz k hk2]
            simp [u₀, u₁, Pi.single_eq_of_ne hk0, Pi.single_eq_of_ne hk1]
      have hz0 : z e₀ = 0 ∨ z e₀ = 1 := by
        generalize z e₀ = q; fin_cases q <;> [exact Or.inl rfl; exact Or.inr rfl]
      have hz1 : z e₁ = 0 ∨ z e₁ = 1 := by
        generalize z e₁ = q; fin_cases q <;> [exact Or.inl rfl; exact Or.inr rfl]
      simp only [T₀, Finset.mem_insert, Finset.mem_singleton]
      rcases hz0 with h00 | h01 <;> rcases hz1 with h10 | h11
      · left; rw [hzq, h00, h10]; simp
      · right; right; left; rw [hzq, h00, h11]; simp
      · right; left; rw [hzq, h01, h10]; simp
      · right; right; right; rw [hzq, h01, h11]; simp
  have hT₀_4 : T₀.card = 4 := by
    refine card_four_elts (fun h ↦ by simpa [u₀] using congrFun h.symm e₀)
      (fun h ↦ by simpa [u₁] using congrFun h.symm e₁)
      (fun h ↦ by simpa [u₀, u₁, hu01] using congrFun h.symm e₀)
      (fun h ↦ by simpa [u₀, u₁, hu01] using congrFun h e₀)
      (fun h ↦ by simpa [u₀, u₁, hu01.symm] using congrFun h.symm e₁)
      (fun h ↦ by simpa [u₀, u₁, hu01] using congrFun h.symm e₀)
  have hT₀_sum : ∑ z ∈ T₀, z = 0 := by
    have h01 : (0 : Fin m → ZMod 2) ≠ u₀ := fun h ↦ by simpa [u₀] using congrFun h.symm e₀
    have h02 : (0 : Fin m → ZMod 2) ≠ u₁ := fun h ↦ by simpa [u₁] using congrFun h.symm e₁
    have h03 : (0 : Fin m → ZMod 2) ≠ u₀ + u₁ :=
      fun h ↦ by simpa [u₀, u₁, hu01] using congrFun h.symm e₀
    have h12 : u₀ ≠ u₁ := fun h ↦ by simpa [u₀, u₁, hu01] using congrFun h e₀
    have h13 : u₀ ≠ u₀ + u₁ := fun h ↦ by simpa [u₀, u₁, hu01.symm] using congrFun h.symm e₁
    have h23 : u₁ ≠ u₀ + u₁ := fun h ↦ by simpa [u₀, u₁, hu01] using congrFun h.symm e₀
    rw [Finset.sum_insert (by simp [h01, h02, h03]),
      Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23]
    ext k
    simp only [Pi.add_apply, Pi.zero_apply]
    ring_nf
    rw [show (2 : ZMod 2) = 0 by decide]
    simp
  let T : Finset (Fin m → ZMod 2) := T₀.image φ.symm
  have hT_mem : ∀ y, y ∈ T ↔ y ∈ S := fun y ↦ by
    simp only [T, Finset.mem_image]
    rw [hS_mem]
    exact ⟨fun ⟨z, hz, hy⟩ ↦ hy ▸ (by simpa using (hT₀_mem z).mp hz),
      fun hy ↦ ⟨φ y, (hT₀_mem (φ y)).mpr hy, φ.symm_apply_apply y⟩⟩
  have hT_card : T.card = 4 := by
    rw [Finset.card_image_of_injective T₀ φ.symm.injective, hT₀_4]
  have hT_sum : ∑ y ∈ T, y = 0 := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ φ.symm.injective h)]
    have haff : ∀ z : Fin m → ZMod 2, φ.symm z = φ.symm.linear z + φ.symm 0 := fun z ↦ by
      simpa [vadd_eq_add] using φ.symm.map_vadd 0 z
    calc
      ∑ z ∈ T₀, φ.symm z = ∑ z ∈ T₀, (φ.symm.linear z + φ.symm 0) :=
          Finset.sum_congr rfl fun z _ ↦ haff z
      _ = (∑ z ∈ T₀, φ.symm.linear z) + ∑ _ ∈ T₀, φ.symm 0 := Finset.sum_add_distrib
      _ = φ.symm.linear (∑ z ∈ T₀, z) + T₀.card • φ.symm 0 := by
          rw [map_sum, Finset.sum_const]
      _ = 0 := by
          rw [hT₀_sum, map_zero, zero_add, hT₀_4]
          ext k
          simp only [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul]
          rw [show ((4 : ℕ) : ZMod 2) = 0 by decide, zero_mul]
  refine ⟨S, hS_ne, hS_dim, ?_, ?_, ?_⟩
  · intro y hy
    rw [walshSpectrumVec_lexIdx, walshTransform_ea, walshTransform_degTwoMonomial hm,
      show adjLinearEquiv π.linear.symm (a + y) = φ y from (hφ_apply y).symm]
    have hnot : ¬(∀ k : Fin m, 2 ≤ k.val → φ y k = 0) :=
      fun h ↦ hy ((hS_mem y).mpr (mem_baseSubspace_iff.mpr h))
    simp only [eq_false hnot, ↓reduceIte, mul_zero]
  · intro y hy
    rw [walshSpectrumVec_lexIdx, walshTransform_ea, walshTransform_degTwoMonomial hm,
      show adjLinearEquiv π.linear.symm (a + y) = φ y from (hφ_apply y).symm]
    have hyB : ∀ k : Fin m, 2 ≤ k.val → φ y k = 0 := mem_baseSubspace_iff.mp ((hS_mem y).mp hy)
    simp only [eq_true hyB, ↓reduceIte]
    rcases zmodTwoSign_eq_one_or_neg_one (dotProduct (π.linear.symm (π 0)) (a + y) + c)
      with hs | hs
    · rw [hs]; split_ifs <;> [right; left] <;> ring
    · rw [hs]; split_ifs <;> [left; right] <;> ring
  · let P := Finset.univ.filter fun y : Fin m → ZMod 2 ↦
      walshSpectrumVec (fun x ↦ degTwoMonomial m hm (π x) + dotProduct a x + c)
        (lexIdx m y) = (2 : ℤ) ^ (m - 1)
    have hP_sub : P ⊆ T := by
      intro y hy
      rw [hT_mem]
      by_contra hns
      have h0 := (Finset.mem_filter.mp hy).2
      rw [walshSpectrumVec_lexIdx, walshTransform_ea, walshTransform_degTwoMonomial hm,
        show adjLinearEquiv π.linear.symm (a + y) = φ y from (hφ_apply y).symm] at h0
      have hnot : ¬(∀ k : Fin m, 2 ≤ k.val → φ y k = 0) :=
        fun h ↦ hns ((hS_mem y).mpr (mem_baseSubspace_iff.mpr h))
      simp only [eq_false hnot, ↓reduceIte, mul_zero] at h0
      have hpos : (0 : ℤ) < (2 : ℤ) ^ (m - 1) := by positivity
      omega
    let sgn (y : Fin m → ZMod 2) : ℤ :=
      if walshTransform (fun x ↦ degTwoMonomial m hm (π x) + dotProduct a x + c) y =
        (2 : ℤ) ^ (m - 1) then 1 else -1
    have hprod_lhs : ∏ y ∈ T, sgn y = (-1 : ℤ) ^ (4 - P.card) := by
      have hite : ∀ y ∈ T, sgn y = if y ∈ P then (1 : ℤ) else -1 := by
        intro y _
        dsimp [sgn, P]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, walshSpectrumVec_lexIdx]
      rw [Finset.prod_congr rfl hite, Finset.prod_ite, Finset.prod_const_one, one_mul,
        Finset.prod_const,
        show T.filter (· ∉ P) = T \ P from by
          ext; simp only [Finset.mem_filter, Finset.mem_sdiff],
        Finset.card_sdiff_of_subset hP_sub, hT_card]
    have hprod_rhs : ∏ y ∈ T, sgn y = -1 := by
      have hfactor : ∀ y ∈ T, sgn y =
          zmodTwoSign (dotProduct (π.linear.symm (π 0)) (a + y) + c) *
            (if walshTransform (degTwoMonomial m hm) (φ y) = (2 : ℤ) ^ (m - 1)
              then (1 : ℤ) else -1) := by
        intro y hy
        dsimp [sgn]
        rw [walshTransform_ea, ← hφ_apply y]
        refine sign_ite_mul (zmodTwoSign_eq_one_or_neg_one _) ?_
        rw [walshTransform_degTwoMonomial hm]
        have hyB : ∀ k : Fin m, 2 ≤ k.val → φ y k = 0 :=
          mem_baseSubspace_iff.mp ((hS_mem y).mp ((hT_mem y).mp hy))
        simp only [eq_true hyB, ↓reduceIte]
        split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
      rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib]
      have hprod1 : (∏ y ∈ T, zmodTwoSign (dotProduct (π.linear.symm (π 0)) (a + y) + c)) = 1 := by
        have hsum_sign : ∀ (s : Finset (Fin m → ZMod 2)) (ℓ : (Fin m → ZMod 2) → ZMod 2),
            ∏ y ∈ s, zmodTwoSign (ℓ y) = zmodTwoSign (∑ y ∈ s, ℓ y) := by
          intro s ℓ
          induction s using Finset.induction_on with
          | empty => simp
          | insert x s hx ih =>
            rw [Finset.prod_insert hx, Finset.sum_insert hx, zmodTwoSign_add, ih]
        rw [hsum_sign]
        have hsum0 : (∑ y ∈ T, (dotProduct (π.linear.symm (π 0)) (a + y) + c)) = 0 := by
          simp_rw [Finset.sum_add_distrib, dotProduct_add]
          rw [Finset.sum_add_distrib, Finset.sum_const, hT_card, Finset.sum_const, hT_card,
            ← dotProduct_sum, hT_sum, dotProduct_zero, add_zero, nsmul_eq_mul, nsmul_eq_mul]
          rw [show ((4 : ℕ) : ZMod 2) = 0 by decide, zero_mul, zero_mul, zero_add]
        rw [hsum0, zmodTwoSign_zero]
      have hprod2 : (∏ y ∈ T,
          if walshTransform (degTwoMonomial m hm) (φ y) = (2 : ℤ) ^ (m - 1)
          then (1 : ℤ) else -1) = -1 := by
        have hcomp : (∏ y ∈ T,
            if walshTransform (degTwoMonomial m hm) (φ y) = (2 : ℤ) ^ (m - 1)
            then (1 : ℤ) else -1) =
            ∏ z ∈ T₀,
              if walshTransform (degTwoMonomial m hm) z = (2 : ℤ) ^ (m - 1)
              then (1 : ℤ) else -1 := by
          change ∏ y ∈ T₀.image φ.symm, _ = _
          rw [Finset.prod_image (fun _ _ _ _ h ↦ φ.symm.injective h)]
          refine Finset.prod_congr rfl fun z _ ↦ ?_
          rw [φ.apply_symm_apply]
        rw [hcomp]
        have h01' : (0 : Fin m → ZMod 2) ≠ u₀ := fun h ↦ by simpa [u₀] using congrFun h.symm e₀
        have h02' : (0 : Fin m → ZMod 2) ≠ u₁ := fun h ↦ by simpa [u₁] using congrFun h.symm e₁
        have h03' : (0 : Fin m → ZMod 2) ≠ u₀ + u₁ :=
          fun h ↦ by simpa [u₀, u₁, hu01] using congrFun h.symm e₀
        have h12' : u₀ ≠ u₁ := fun h ↦ by simpa [u₀, u₁, hu01] using congrFun h e₀
        have h13' : u₀ ≠ u₀ + u₁ := fun h ↦ by simpa [u₀, u₁, hu01.symm] using congrFun h.symm e₁
        have h23' : u₁ ≠ u₀ + u₁ := fun h ↦ by simpa [u₀, u₁, hu01] using congrFun h.symm e₀
        rw [Finset.prod_insert (by simp [h01', h02', h03']),
          Finset.prod_insert (by simp [h12', h13']), Finset.prod_pair h23']
        have hw0 : walshTransform (degTwoMonomial m hm) 0 = (2 : ℤ) ^ (m - 1) := by
          rw [walshTransform_degTwoMonomial hm]
          have h0m : ∀ k : Fin m, 2 ≤ k.val → (0 : Fin m → ZMod 2) k = 0 := fun _ _ ↦ rfl
          simp only [eq_true h0m, ↓reduceIte]
          simp
        have hw1 : walshTransform (degTwoMonomial m hm) u₀ = (2 : ℤ) ^ (m - 1) := by
          rw [walshTransform_degTwoMonomial hm]
          have hu0m := mem_baseSubspace_iff.mp ((hT₀_mem u₀).mp (by simp [T₀]))
          simp only [eq_true hu0m, ↓reduceIte]
          change (if u₀ e₀ = 1 ∧ u₀ e₁ = 1 then -((2 : ℤ) ^ (m - 1)) else (2 : ℤ) ^ (m - 1)) =
            (2 : ℤ) ^ (m - 1)
          simp [u₀, hu01]
        have hw2 : walshTransform (degTwoMonomial m hm) u₁ = (2 : ℤ) ^ (m - 1) := by
          rw [walshTransform_degTwoMonomial hm]
          have hu1m := mem_baseSubspace_iff.mp ((hT₀_mem u₁).mp (by simp [T₀]))
          simp only [eq_true hu1m, ↓reduceIte]
          change (if u₁ e₀ = 1 ∧ u₁ e₁ = 1 then -((2 : ℤ) ^ (m - 1)) else (2 : ℤ) ^ (m - 1)) =
            (2 : ℤ) ^ (m - 1)
          simp [u₁, hu01.symm]
        have hw3 : walshTransform (degTwoMonomial m hm) (u₀ + u₁) = -((2 : ℤ) ^ (m - 1)) := by
          rw [walshTransform_degTwoMonomial hm]
          have hu01m := mem_baseSubspace_iff.mp ((hT₀_mem (u₀ + u₁)).mp (by simp [T₀]))
          simp only [eq_true hu01m, ↓reduceIte]
          change (if (u₀ + u₁) e₀ = 1 ∧ (u₀ + u₁) e₁ = 1
              then -((2 : ℤ) ^ (m - 1)) else (2 : ℤ) ^ (m - 1)) = -((2 : ℤ) ^ (m - 1))
          simp [u₀, u₁, hu01]
        have hpos : (0 : ℤ) < (2 : ℤ) ^ (m - 1) := by positivity
        have hne : -((2 : ℤ) ^ (m - 1)) ≠ (2 : ℤ) ^ (m - 1) := by omega
        rw [hw0, hw1, hw2, hw3]
        simp only [↓reduceIte, hne]
        ring
      rw [hprod1, hprod2, one_mul]
    have hpow : (-1 : ℤ) ^ (4 - P.card) = -1 := hprod_lhs.symm.trans hprod_rhs
    have hodd_diff : Odd (4 - P.card) := by
      rcases Nat.even_or_odd (4 - P.card) with he | ho
      · exfalso
        rw [he.neg_one_pow] at hpow
        omega
      · exact ho
    have hle : P.card ≤ 4 := by rw [← hT_card]; exact Finset.card_le_card hP_sub
    rcases hodd_diff with ⟨t, ht⟩
    have hPc : P.card = 2 * (1 - t) + 1 := by omega
    exact ⟨1 - t, hPc⟩

private lemma zmod2_four_mem_add {m : ℕ} {a b c x : Fin m → ZMod 2}
    (hx : x = a ∨ x = a + b ∨ x = a + c ∨ x = a + b + c) :
    (x + b = a ∨ x + b = a + b ∨ x + b = a + c ∨ x + b = a + b + c) ∧
      (x + c = a ∨ x + c = a + b ∨ x + c = a + c ∨ x + c = a + b + c) := by
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl))⟩
  · exact ⟨Or.inl (zmod2Fun_add_cancel a b), Or.inr (Or.inr (Or.inr rfl))⟩
  · exact ⟨Or.inr (Or.inr (Or.inr (add_right_comm a c b))), Or.inl (zmod2Fun_add_cancel a c)⟩
  · exact ⟨Or.inr (Or.inr (Or.inl (by rw [add_right_comm a b c, zmod2Fun_add_cancel]))),
      Or.inr (Or.inl (zmod2Fun_add_cancel (a + b) c))⟩

private lemma exists_isEAEquivalent_of_isTypeTwoVector {m : ℕ} (hm : 2 ≤ m)
    {v : Fin (2 ^ m) → ℤ} (hv : IsTypeTwoVector m v) :
    ∃ g : (Fin m → ZMod 2) → ZMod 2,
      IsEAEquivalent (degTwoMonomial m hm) g ∧ v = walshSpectrumVec g := by
  classical
  rcases hv with ⟨S, hne, hdim, hzero, hpm, hodd⟩
  obtain ⟨p_init, d₁, d₂, _, _, _, hlin, hS⟩ := four_elts_of_finrank_two hne hdim
  have hd₁ : d₁ ≠ 0 := hlin.ne_zero 0
  have hd₂ : d₂ ≠ 0 := hlin.ne_zero 1
  have hd₁₂ : d₁ ≠ d₂ := fun h ↦ (by decide : (0 : Fin 2) ≠ 1) (hlin.injective h)
  obtain ⟨T, hTmem, hTcard, _, _⟩ := affine_four_point_sum S p_init d₁ d₂ hS hd₁ hd₂ hd₁₂
  let P_pos := T.filter fun y ↦ v (lexIdx m y) = (2 : ℤ) ^ (m - 1)
  have hP_eq : P_pos = Finset.univ.filter fun y ↦ v (lexIdx m y) = (2 : ℤ) ^ (m - 1) := by
    ext y
    simp only [P_pos, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    intro hy
    rw [hTmem]
    by_contra hns
    have h0 := hzero y hns
    have h2 : (0 : ℤ) < (2 : ℤ) ^ (m - 1) := by positivity
    omega
  rw [← hP_eq] at hodd
  have hP_le : P_pos.card ≤ 4 := by
    rw [← hTcard]
    exact Finset.card_le_card (Finset.filter_subset _ T)
  have hP_13 : P_pos.card = 1 ∨ P_pos.card = 3 := by
    rcases hodd with ⟨t, ht⟩; omega
  have hspec : ∃ (pStar : Fin m → ZMod 2) (c : ZMod 2), pStar ∈ T ∧
      ∀ y ∈ T, v (lexIdx m y) =
        if y = pStar then -(zmodTwoSign c * (2 : ℤ) ^ (m - 1))
        else zmodTwoSign c * (2 : ℤ) ^ (m - 1) := by
    rcases hP_13 with h1 | h3
    · obtain ⟨pStar, hpStar⟩ := Finset.card_eq_one.mp h1
      have hpT : pStar ∈ T := by
        have hm' : pStar ∈ P_pos := by rw [hpStar]; exact Finset.mem_singleton_self _
        exact (Finset.mem_filter.mp hm').1
      refine ⟨pStar, 1, hpT, fun y hyT ↦ ?_⟩
      rw [zmodTwoSign_one, neg_one_mul, neg_neg]
      split_ifs with hyp
      · subst hyp
        have hm' : y ∈ P_pos := by rw [hpStar]; exact Finset.mem_singleton_self _
        exact (Finset.mem_filter.mp hm').2
      · have hnP : y ∉ P_pos := by rw [hpStar]; exact Finset.notMem_singleton.mpr hyp
        have hne_pos : v (lexIdx m y) ≠ (2 : ℤ) ^ (m - 1) := fun hval ↦
          hnP (Finset.mem_filter.mpr ⟨hyT, hval⟩)
        rcases hpm y ((hTmem y).mp hyT) with hpos | hneg
        · exact absurd hpos hne_pos
        · exact hneg
    · let P_neg := T \ P_pos
      have hneg_card : P_neg.card = 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ T), hTcard, h3]
      obtain ⟨pStar, hpStar⟩ := Finset.card_eq_one.mp hneg_card
      have hpT : pStar ∈ T := by
        have hm' : pStar ∈ P_neg := by rw [hpStar]; exact Finset.mem_singleton_self _
        exact (Finset.mem_sdiff.mp hm').1
      refine ⟨pStar, 0, hpT, fun y hyT ↦ ?_⟩
      rw [zmodTwoSign_zero, one_mul]
      split_ifs with hyp
      · subst hyp
        have hm' : y ∈ P_neg := by rw [hpStar]; exact Finset.mem_singleton_self _
        have hnP : y ∉ P_pos := (Finset.mem_sdiff.mp hm').2
        have hne_pos : v (lexIdx m y) ≠ (2 : ℤ) ^ (m - 1) := fun hval ↦
          hnP (Finset.mem_filter.mpr ⟨hyT, hval⟩)
        rcases hpm y ((hTmem y).mp hyT) with hpos | hneg
        · exact absurd hpos hne_pos
        · exact hneg
      · have hnN : y ∉ P_neg := by rw [hpStar]; exact Finset.notMem_singleton.mpr hyp
        have hyP : y ∈ P_pos := by
          by_contra hnP
          exact hnN (Finset.mem_sdiff.mpr ⟨hyT, hnP⟩)
        exact (Finset.mem_filter.mp hyP).2
  rcases hspec with ⟨pStar, c, hpStarT, hvT⟩
  let p₀ : Fin m → ZMod 2 := pStar + d₁ + d₂
  have hpStarS : pStar ∈ S := (hTmem pStar).mp hpStarT
  have hp₀d : p₀ + d₁ + d₂ = pStar := by
    dsimp [p₀]
    rw [add_right_comm pStar d₁ d₂, zmod2Fun_add_cancel, zmod2Fun_add_cancel]
  have hp₀S : p₀ ∈ S := by
    rw [hS]
    exact (zmod2_four_mem_add ((zmod2_four_mem_add ((hS pStar).mp hpStarS)).1)).2
  have hp₀_S : ∀ y, y ∈ S ↔ y = p₀ ∨ y = p₀ + d₁ ∨ y = p₀ + d₂ ∨ y = p₀ + d₁ + d₂ := by
    intro y
    rw [hS y]
    constructor
    · intro hy
      have ha : p_init = p₀ ∨ p_init = p₀ + d₁ ∨ p_init = p₀ + d₂ ∨ p_init = p₀ + d₁ + d₂ := by
        have hp₀_mem := (hS p₀).mp hp₀S
        rcases hp₀_mem with h | h | h | h
        · exact Or.inl h.symm
        · exact Or.inr (Or.inl (by rw [h, zmod2Fun_add_cancel]))
        · exact Or.inr (Or.inr (Or.inl (by rw [h, zmod2Fun_add_cancel])))
        · exact Or.inr (Or.inr (Or.inr (by
            rw [h, add_right_comm p_init d₁ d₂, zmod2Fun_add_cancel, zmod2Fun_add_cancel])))
      have hab := (zmod2_four_mem_add ha).1
      have hac := (zmod2_four_mem_add ha).2
      have habc := (zmod2_four_mem_add hab).2
      rcases hy with rfl | rfl | rfl | rfl
      · exact ha
      · exact hab
      · exact hac
      · exact habc
    · intro hy
      have hp₀_mem := (hS p₀).mp hp₀S
      have h1 := (zmod2_four_mem_add hp₀_mem).1
      have h2 := (zmod2_four_mem_add hp₀_mem).2
      have h12 := (zmod2_four_mem_add h1).2
      rcases hy with rfl | rfl | rfl | rfl
      · exact hp₀_mem
      · exact h1
      · exact h2
      · exact h12
  let B0 := Module.Basis.sumExtend hlin
  have hfin_idx : Finite (Fin 2 ⊕ Module.Basis.sumExtendIndex hlin) :=
    B0.finite_index_of_rank_lt_aleph0 (Module.rank_lt_aleph0 _ _)
  have hfin_ext : Finite (Module.Basis.sumExtendIndex hlin) :=
    Finite.of_injective (@Sum.inr (Fin 2) (Module.Basis.sumExtendIndex hlin))
      (@Sum.inr_injective (Fin 2) _)
  let instExt : Fintype (Module.Basis.sumExtendIndex hlin) := Fintype.ofFinite _
  have hcard_idx : 2 + Fintype.card (Module.Basis.sumExtendIndex hlin) = m := by
    have hcard := Module.finrank_eq_card_basis
      (B0 : Module.Basis (Fin 2 ⊕ Module.Basis.sumExtendIndex hlin) (ZMod 2) (Fin m → ZMod 2))
    rw [Module.finrank_fin_fun, Fintype.card_sum, Fintype.card_fin] at hcard
    exact hcard.symm
  let eα : Module.Basis.sumExtendIndex hlin ≃ Fin (m - 2) :=
    Fintype.equivFinOfCardEq (by omega)
  let eIdx : (Fin 2 ⊕ Module.Basis.sumExtendIndex hlin) ≃ Fin m :=
    ((Equiv.refl (Fin 2)).sumCongr eα).trans
      (finSumFinEquiv.trans (finCongr (by omega : 2 + (m - 2) = m)))
  let e₀ : Fin m := ⟨0, by omega⟩
  let e₁ : Fin m := ⟨1, by omega⟩
  have he0 : eIdx (.inl 0) = e₀ := Fin.ext rfl
  have he1 : eIdx (.inl 1) = e₁ := Fin.ext rfl
  let B' : Module.Basis (Fin m) (ZMod 2) (Fin m → ZMod 2) := B0.reindex eIdx
  have hB0 : B' e₀ = d₁ := by
    dsimp [B']; rw [← he0, Module.Basis.reindex_apply, Equiv.symm_apply_apply]
    exact Module.Basis.sumExtend_apply_inl hlin 0
  have hB1 : B' e₁ = d₂ := by
    dsimp [B']; rw [← he1, Module.Basis.reindex_apply, Equiv.symm_apply_apply]
    exact Module.Basis.sumExtend_apply_inl hlin 1
  let L : (Fin m → ZMod 2) ≃ₗ[ZMod 2] (Fin m → ZMod 2) := B'.equivFun
  have hLd1 : L d₁ = Pi.single e₀ 1 := by
    rw [← hB0]
    ext k
    rw [Module.Basis.equivFun_self]
    simp [Pi.single_apply, eq_comm]
  have hLd2 : L d₂ = Pi.single e₁ 1 := by
    rw [← hB1]
    ext k
    rw [Module.Basis.equivFun_self]
    simp [Pi.single_apply, eq_comm]
  let M : (Fin m → ZMod 2) ≃ₗ[ZMod 2] (Fin m → ZMod 2) := adjLinearEquiv L.symm
  let g : (Fin m → ZMod 2) → ZMod 2 := fun x ↦ degTwoMonomial m hm (M x) + dotProduct p₀ x + c
  refine ⟨g, isEAEquivalent_iff.mpr ⟨M.toAffineEquiv, fun x ↦ dotProduct p₀ x + c,
    isAffineBoolean_iff_exists_dotProduct.mpr ⟨p₀, c, fun _ ↦ rfl⟩,
    fun x ↦ by simp [g, add_assoc]⟩, ?_⟩
  ext j
  have hj : j = lexIdx m ((lexIdx m).symm j) := (Equiv.apply_symm_apply _ j).symm
  conv_lhs => rw [hj]
  conv_rhs => rw [hj]
  rw [walshSpectrumVec_lexIdx]
  let y := (lexIdx m).symm j
  have hwg : walshTransform g y =
      zmodTwoSign c * walshTransform (degTwoMonomial m hm) (L (p₀ + y)) := by
    have h0 : M.toAffineEquiv 0 = 0 := map_zero M
    have hlin_adj : adjLinearEquiv M.toAffineEquiv.linear.symm = L := by
      have hs : M.toAffineEquiv.linear.symm = (adjLinearEquiv L.symm).symm := rfl
      have hs2 : (adjLinearEquiv L.symm).symm = adjLinearEquiv L := by
        ext z i
        rfl
      rw [hs, hs2, adjLinearEquiv_adjLinearEquiv]
    have h1 := walshTransform_ea (degTwoMonomial m hm) M.toAffineEquiv p₀ c y
    rw [h0, map_zero, zero_dotProduct, zero_add, hlin_adj] at h1
    exact h1
  rw [hwg]
  have he01 : e₀ ≠ e₁ := fun h ↦ by
    have h' := congrArg Fin.val h
    dsimp [e₀, e₁] at h'
    omega
  by_cases hyS : y ∈ S
  · have hyT : y ∈ T := (hTmem y).mpr hyS
    have hS0 : (Pi.single e₀ (1 : ZMod 2) : Fin m → ZMod 2) ⟨0, by omega⟩ = 1 := by simp [e₀]
    have hS1 : (Pi.single e₀ (1 : ZMod 2) : Fin m → ZMod 2) ⟨1, by omega⟩ = 0 :=
      Pi.single_eq_of_ne he01.symm (1 : ZMod 2)
    have hT0 : (Pi.single e₁ (1 : ZMod 2) : Fin m → ZMod 2) ⟨0, by omega⟩ = 0 :=
      Pi.single_eq_of_ne he01 (1 : ZMod 2)
    have hT1 : (Pi.single e₁ (1 : ZMod 2) : Fin m → ZMod 2) ⟨1, by omega⟩ = 1 := by simp [e₁]
    rw [hvT y hyT]
    rcases (hp₀_S y).mp hyS with hy0 | hy1 | hy2 | hy3
    · rw [hy0, zmod2Fun_add_self, map_zero, walshTransform_degTwoMonomial hm]
      have h0m : ∀ k : Fin m, 2 ≤ k.val → (0 : Fin m → ZMod 2) k = 0 := fun _ _ ↦ rfl
      simp only [eq_true h0m, ↓reduceIte]
      have hne : p₀ ≠ pStar := by
        intro hEq
        have h12 : d₁ + d₂ = 0 := add_left_cancel (by rw [← add_assoc, hp₀d, hEq, add_zero])
        exact hd₁₂ (by
          have h := congrArg (· + d₂) h12
          rwa [zmod2Fun_add_cancel, zero_add] at h)
      simp [hne]
    · have hsum1 : p₀ + (p₀ + d₁) = d₁ := by
        rw [← add_assoc p₀ p₀ d₁, zmod2Fun_add_self, zero_add]
      have hmem : ∀ k : Fin m, 2 ≤ k.val →
          (Pi.single e₀ (1 : ZMod 2) : Fin m → ZMod 2) k = 0 := fun k hk ↦ by
        have hne : k ≠ e₀ := fun h ↦ by rw [h] at hk; simp [e₀] at hk
        exact Pi.single_eq_of_ne hne 1
      rw [hy1, hsum1, hLd1, walshTransform_degTwoMonomial hm]
      simp only [eq_true hmem, hS0, hS1, ↓reduceIte]
      have hne : p₀ + d₁ ≠ pStar := by
        intro hEq
        exact hd₂ (add_left_cancel (by rw [hp₀d, ← hEq, add_zero]))
      simp [hne]
    · have hsum2 : p₀ + (p₀ + d₂) = d₂ := by
        rw [← add_assoc p₀ p₀ d₂, zmod2Fun_add_self, zero_add]
      have hmem : ∀ k : Fin m, 2 ≤ k.val →
          (Pi.single e₁ (1 : ZMod 2) : Fin m → ZMod 2) k = 0 := fun k hk ↦ by
        have hne : k ≠ e₁ := fun h ↦ by rw [h] at hk; simp [e₁] at hk
        exact Pi.single_eq_of_ne hne 1
      rw [hy2, hsum2, hLd2, walshTransform_degTwoMonomial hm]
      simp only [eq_true hmem, hT0, hT1, ↓reduceIte]
      have hne : p₀ + d₂ ≠ pStar := by
        intro hEq
        exact hd₁ (add_right_cancel (by
          rw [add_comm d₁ (p₀ + d₂), add_right_comm p₀ d₂ d₁, hp₀d, ← hEq, zero_add]))
      simp [hne]
    · have hsum3 : p₀ + (p₀ + d₁ + d₂) = d₁ + d₂ := by
        rw [← add_assoc p₀ (p₀ + d₁) d₂, ← add_assoc p₀ p₀ d₁, zmod2Fun_add_self, zero_add]
      have hmem : ∀ k : Fin m, 2 ≤ k.val →
          ((Pi.single e₀ 1 + Pi.single e₁ 1 : Fin m → ZMod 2) k) = 0 := fun k hk ↦ by
        have hne0 : k ≠ e₀ := fun h ↦ by rw [h] at hk; simp [e₀] at hk
        have hne1 : k ≠ e₁ := fun h ↦ by rw [h] at hk; simp [e₁] at hk
        rw [Pi.add_apply, Pi.single_eq_of_ne hne0, Pi.single_eq_of_ne hne1, zero_add]
      have h11 : ((Pi.single e₀ 1 + Pi.single e₁ 1 : Fin m → ZMod 2) ⟨0, by omega⟩) = 1 ∧
          ((Pi.single e₀ 1 + Pi.single e₁ 1 : Fin m → ZMod 2) ⟨1, by omega⟩) = 1 :=
        ⟨by simp [hS0, hT0], by simp [hS1, hT1]⟩
      rw [hy3, hsum3, map_add, hLd1, hLd2, walshTransform_degTwoMonomial hm]
      simp only [eq_true hmem, h11, and_self, hp₀d, ↓reduceIte]
      ring
  · have hnot : ¬(∀ k : Fin m, 2 ≤ k.val → L (p₀ + y) k = 0) := by
      intro hmem
      apply hyS
      let c₀ := L (p₀ + y) e₀
      let c₁ := L (p₀ + y) e₁
      have hLeq : L (p₀ + y) = L (c₀ • d₁ + c₁ • d₂) := by
        rw [map_add L p₀ y, map_add L (c₀ • d₁) (c₁ • d₂), map_smul, map_smul, hLd1, hLd2]
        ext k
        by_cases hk0 : k = e₀
        · subst hk0; simp [c₀, he01]
        · by_cases hk1 : k = e₁
          · subst hk1; simp [c₁, he01.symm]
          · have hk2 : 2 ≤ k.val := by
              have hk0' : k.val ≠ 0 := fun h ↦ hk0 (Fin.ext h)
              have hk1' : k.val ≠ 1 := fun h ↦ hk1 (Fin.ext h)
              omega
            rw [← LinearEquiv.map_add, hmem k hk2]
            simp [Pi.single_eq_of_ne hk0, Pi.single_eq_of_ne hk1]
      have hpy := L.injective hLeq
      have hy_eq : y = p₀ + c₀ • d₁ + c₁ • d₂ := by
        have h := congrArg (p₀ + ·) hpy
        rw [← add_assoc p₀ p₀ y, zmod2Fun_add_self, zero_add] at h
        exact h.trans (add_assoc p₀ (c₀ • d₁) (c₁ • d₂)).symm
      have hc0 : c₀ = 0 ∨ c₀ = 1 := by
        generalize c₀ = q; fin_cases q <;> [exact Or.inl rfl; exact Or.inr rfl]
      have hc1 : c₁ = 0 ∨ c₁ = 1 := by
        generalize c₁ = q; fin_cases q <;> [exact Or.inl rfl; exact Or.inr rfl]
      rw [hp₀_S y]
      rcases hc0 with h00 | h01 <;> rcases hc1 with h10 | h11
      · left; rw [hy_eq, h00, h10]; simp
      · right; right; left; rw [hy_eq, h00, h11]; simp
      · right; left; rw [hy_eq, h01, h10]; simp
      · right; right; right; rw [hy_eq, h01, h11]; simp
    rw [walshTransform_degTwoMonomial hm]
    simp only [eq_false hnot, ↓reduceIte, mul_zero]
    exact hzero y hyS

/-- **Type 2 characterization**: for `2 ≤ m` (`n = 2 * m ≥ 4`), a vector `v : Fin (2 ^ m) → ℤ`
is of Type 2 (supported on a 2-dimensional affine subspace of `Fin m → ZMod 2` with entries
`± 2^(m - 1)` and an odd number of positive entries) if and only if `v` is the Walsh spectrum
of a Boolean function in `m` variables EA-equivalent to `degTwoMonomial m hm`. -/
theorem isTypeTwoVector_iff_exists_isEAEquivalent {m : ℕ} (hm : 2 ≤ m)
    {v : Fin (2 ^ m) → ℤ} :
    IsTypeTwoVector m v ↔
      ∃ g : (Fin m → ZMod 2) → ZMod 2,
        IsEAEquivalent (degTwoMonomial m hm) g ∧ v = walshSpectrumVec g := by
  constructor
  · exact exists_isEAEquivalent_of_isTypeTwoVector hm
  · rintro ⟨g, hg, rfl⟩
    exact isTypeTwoVector_of_isEAEquivalent hm hg

end TypeTwoCharacterization

end Papers.arxiv_2508_14605
