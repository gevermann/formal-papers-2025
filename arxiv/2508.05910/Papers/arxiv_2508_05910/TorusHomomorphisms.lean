module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Wayne Aitken, Kimberly Ayers, and Hanson Smith,
"General Boyd--Lawton Theorems with Multivariable Limits", arXiv:2508.05910 (v1),
https://arxiv.org/abs/2508.05910v1. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.MeasureTheory.Group.Circle
public import TauCeti.Analysis.Fourier.Pontryagin.Torus
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.Topology.Circle.AddCircle
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Continuous Homomorphisms between Real Tori and Normalized Haar Invariance

This file formalizes continuous homomorphisms between finite-dimensional complex unit tori
`(Fin m → Circle) →ₜ* (Fin n → Circle)` associated to integer matrices from Section 2 of Aitken,
Ayers, and Smith (*General Boyd--Lawton Theorems with Multivariable Limits*,
`arXiv:2508.05910v1`), together with normalized Haar probability measure invariance under
surjective continuous homomorphisms and nonsingular integer matrices.

## Main declarations

* `Papers.arxiv_2508_05910.equivFinOne` and `Papers.arxiv_2508_05910.torusCochar`:
  canonical isomorphism `Circle ≃ₜ* (Fin 1 → Circle)` and cocharacter
  `Circle →ₜ* (Fin n → Circle)` associated to `r : Fin n → ℤ`.
* `Papers.arxiv_2508_05910.haarProb_pi_circle`,
  `Papers.arxiv_2508_05910.measurePreserving_toCircle`,
  `Papers.arxiv_2508_05910.measurePreserving_unitAddTorusToPiCircle`,
  `Papers.arxiv_2508_05910.measurePreserving_equivFinOne`, and
  `Papers.arxiv_2508_05910.measurePreserving_equivFinOne_symm`: product and exponential
  identifications for normalized Haar probability measure on unit tori.
* `Papers.arxiv_2508_05910.measurePreserving_haarProb_of_surjective`,
  `Papers.arxiv_2508_05910.integrable_comp_haarProb_of_surjective`, and
  `Papers.arxiv_2508_05910.integral_comp_haarProb_of_surjective`: Haar invariance under
  surjective continuous torus homomorphisms.
* `Papers.arxiv_2508_05910.torusHom`, `Papers.arxiv_2508_05910.unitAddTorusHom`,
  `Papers.arxiv_2508_05910.unitAddTorusHom_coe`,
  `Papers.arxiv_2508_05910.toMul_unitAddTorusEquivPiCircle_unitAddTorusHom`,
  `Papers.arxiv_2508_05910.torusHom_comp`, and `Papers.arxiv_2508_05910.coe_torusHom_comp`:
  matrix torus homomorphisms, commutative diagram squares, and composition law.
* `Papers.arxiv_2508_05910.torusHom_comp_torusCochar`,
  `Papers.arxiv_2508_05910.torusHom_comp_equivFinOne`,
  `Papers.arxiv_2508_05910.circleProductCharacter_comp_torusHom`, and
  `Papers.arxiv_2508_05910.circleProductCharacter_comp_torusCochar`: cocharacter and character
  composition bridges.
* `Papers.arxiv_2508_05910.torusHom_surjective_of_mulVecLin_surjective`,
  `Papers.arxiv_2508_05910.torusHom_surjective_of_det_ne_zero`,
  `Papers.arxiv_2508_05910.torusHom_surjective_of_isUnit`,
  `Papers.arxiv_2508_05910.measurePreserving_torusHom_of_det_ne_zero`,
  `Papers.arxiv_2508_05910.measurePreserving_torusHom_of_isUnit`,
  `Papers.arxiv_2508_05910.integral_comp_torusHom_of_det_ne_zero`, and
  `Papers.arxiv_2508_05910.integral_comp_torusHom_of_isUnit`: surjectivity and Haar integral
  invariance under nonsingular and invertible integer matrices.

## Source correspondence

* Section 2 (`\label{Section_Homomorphisms}`, lines 665--756) & Proposition 2.1
  (`\label{comp_prop}`, lines 743--750): `haarProb_pi_circle`, `measurePreserving_toCircle`,
  `measurePreserving_unitAddTorusToPiCircle`, `equivFinOne`, `measurePreserving_equivFinOne`,
  `measurePreserving_equivFinOne_symm`, `torusHom`, `unitAddTorusHom`, `unitAddTorusHom_coe`,
  `toMul_unitAddTorusEquivPiCircle_unitAddTorusHom`, `torusCochar`,
  `torusHom_comp_equivFinOne`, `torusHom_comp`, `coe_torusHom_comp`,
  `torusHom_comp_torusCochar`, `circleProductCharacter_comp_torusHom`,
  `circleProductCharacter_comp_torusCochar`.
* Lemma 4.10 (`\label{invariance_lemma2}`, lines 1298--1353) & Corollary `\label{cor_mt}` remark:
  `measurePreserving_haarProb_of_surjective`, `integrable_comp_haarProb_of_surjective`,
  `integral_comp_haarProb_of_surjective`, `torusHom_surjective_of_mulVecLin_surjective`,
  `torusHom_surjective_of_det_ne_zero`, `torusHom_surjective_of_isUnit`,
  `measurePreserving_torusHom_of_det_ne_zero`, `measurePreserving_torusHom_of_isUnit`,
  `integral_comp_torusHom_of_det_ne_zero`, `integral_comp_torusHom_of_isUnit`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2508_05910

open MeasureTheory
open scoped BigOperators

/-! ### Unit Torus Equivalence, Cocharacters, and Normalized Haar Measure -/

/-- The canonical topological group isomorphism `Circle ≃ₜ* (Fin 1 → Circle)`. -/
noncomputable def equivFinOne : Circle ≃ₜ* (Fin 1 → Circle) where
  toFun z _ := z
  invFun w := w 0
  left_inv _ := rfl
  right_inv w := funext fun i ↦ congrArg w (Subsingleton.elim 0 i)
  map_mul' _ _ := rfl
  continuous_toFun := continuous_pi fun _ ↦ continuous_id
  continuous_invFun := continuous_apply 0

/-- `equivFinOne` sends `z` to the constant tuple `fun _ ↦ z`. -/
theorem equivFinOne_def (z : Circle) : equivFinOne z = fun _ ↦ z := rfl

@[simp, grind =]
theorem equivFinOne_apply (z : Circle) (i : Fin 1) : equivFinOne z i = z := rfl

@[simp, grind =]
theorem equivFinOne_symm_apply (w : Fin 1 → Circle) : equivFinOne.symm w = w 0 := rfl

/-- The continuous torus cocharacter `Circle →ₜ* (Fin n → Circle)` associated to `r : Fin n → ℤ`. -/
noncomputable def torusCochar {n : ℕ} (r : Fin n → ℤ) : Circle →ₜ* (Fin n → Circle) where
  toFun z i := z ^ r i
  map_one' := funext fun _ ↦ by simp
  map_mul' _ _ := funext fun _ ↦ by simp [mul_zpow]
  continuous_toFun := continuous_pi fun i ↦ continuous_zpow (r i)

/-- Unfolding formula for `torusCochar` at `z : Circle`. -/
theorem torusCochar_def {n : ℕ} (r : Fin n → ℤ) (z : Circle) :
    torusCochar r z = fun i ↦ z ^ r i := rfl

@[simp, grind =]
theorem torusCochar_apply {n : ℕ} (r : Fin n → ℤ) (z : Circle) (i : Fin n) :
    torusCochar r z i = z ^ r i := rfl

@[simp, grind =]
theorem torusCochar_zero {n : ℕ} : torusCochar (0 : Fin n → ℤ) = 1 :=
  ContinuousMonoidHom.ext fun _ ↦ funext fun _ ↦ by simp

/-- Addition of integer exponent vectors corresponds to pointwise multiplication of cocharacters. -/
theorem torusCochar_add {n : ℕ} (r s : Fin n → ℤ) :
    torusCochar (r + s) = torusCochar r * torusCochar s :=
  ContinuousMonoidHom.ext fun _ ↦ funext fun _ ↦ by simp [zpow_add]

/-- Negation of an integer exponent vector corresponds to pointwise inversion of its cocharacter. -/
theorem torusCochar_neg {n : ℕ} (r : Fin n → ℤ) : torusCochar (-r) = (torusCochar r)⁻¹ :=
  ContinuousMonoidHom.ext fun z ↦ funext fun i ↦ by
    change torusCochar (-r) z i = (torusCochar r z i)⁻¹; simp [zpow_neg]

/-- Distinct integer vectors define distinct continuous cocharacters. -/
theorem torusCochar_injective {n : ℕ} : Function.Injective (torusCochar (n := n)) := by
  intro r s h
  funext i
  obtain ⟨_, -, huniq⟩ :=
    (⟨zpowGroupHom (r i), continuous_zpow (r i)⟩ : Circle →ₜ* Circle).existsUnique_circle_eq_zpow
  have hi (z : Circle) : z ^ r i = z ^ s i := by
    simpa only [torusCochar_apply] using congrFun (DFunLike.congr_fun h z) i
  exact (huniq (r i) (fun _ ↦ rfl)).trans (huniq (s i) hi).symm

/-- Normalized Haar probability measure on `Fin n → Circle` equals the `n`-fold product of
normalized Haar probability measure on `Circle`. -/
theorem haarProb_pi_circle (n : ℕ) :
    TauCeti.haarProb (Fin n → Circle) = Measure.pi fun _ : Fin n ↦ TauCeti.haarProb Circle :=
  Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

/-- The exponential map `AddCircle.toCircle : UnitAddCircle → Circle` preserves normalized Haar
probability measure from `volume` on `ℝ / ℤ` to `TauCeti.haarProb Circle`. -/
theorem measurePreserving_toCircle :
    MeasurePreserving (AddCircle.toCircle : UnitAddCircle → Circle)
      volume (TauCeti.haarProb Circle) where
  measurable := AddCircle.continuous_toCircle.measurable
  map_eq := by
    have hinv : (Measure.map (AddCircle.toCircle : UnitAddCircle → Circle)
        volume).IsMulLeftInvariant := ⟨fun z ↦ by
      obtain ⟨x, rfl⟩ := (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).surjective z
      rw [AddCircle.homeomorphCircle_apply,
        Measure.map_map (measurable_const_mul _) AddCircle.continuous_toCircle.measurable]
      have hcomp : ((AddCircle.toCircle x * ·) ∘ (AddCircle.toCircle : UnitAddCircle → Circle)) =
          AddCircle.toCircle ∘ (x + ·) := funext fun y ↦ (AddCircle.toCircle_add x y).symm
      rw [hcomp, ← Measure.map_map AddCircle.continuous_toCircle.measurable
        (measurable_const_add x), map_add_left_eq_self]⟩
    exact Measure.isMulLeftInvariant_eq_of_measure_univ_eq _ _ (by
      rw [Measure.map_apply AddCircle.continuous_toCircle.measurable .univ, Set.preimage_univ,
        measure_univ, measure_univ])

/-- The coordinatewise exponential isomorphism `UnitAddTorus (Fin n) → (Fin n → Circle)` preserves
normalized Haar probability measure from `volume` to `TauCeti.haarProb (Fin n → Circle)`. -/
theorem measurePreserving_unitAddTorusToPiCircle (n : ℕ) :
    MeasurePreserving (fun θ : UnitAddTorus (Fin n) ↦ (TauCeti.unitAddTorusEquivPiCircle θ).toMul)
      volume (TauCeti.haarProb (Fin n → Circle)) := by
  have hfun : (fun θ : UnitAddTorus (Fin n) ↦ (TauCeti.unitAddTorusEquivPiCircle θ).toMul) =
      fun θ i ↦ AddCircle.toCircle (θ i) :=
    funext fun θ ↦ funext fun i ↦ TauCeti.toMul_unitAddTorusEquivPiCircle_apply θ i
  rw [hfun, volume_pi, haarProb_pi_circle]
  exact measurePreserving_pi _ _ fun _ ↦ measurePreserving_toCircle

/-- `equivFinOne` preserves normalized Haar probability measure. -/
theorem measurePreserving_equivFinOne :
    MeasurePreserving equivFinOne
      (TauCeti.haarProb Circle) (TauCeti.haarProb (Fin 1 → Circle)) :=
  MonoidHom.measurePreserving (f := equivFinOne.toMulEquiv.toMonoidHom)
    equivFinOne.continuous equivFinOne.surjective (by simp)

/-- `equivFinOne.symm` preserves normalized Haar probability measure. -/
theorem measurePreserving_equivFinOne_symm :
    MeasurePreserving equivFinOne.symm
      (TauCeti.haarProb (Fin 1 → Circle)) (TauCeti.haarProb Circle) :=
  MonoidHom.measurePreserving (f := equivFinOne.symm.toMulEquiv.toMonoidHom)
    equivFinOne.symm.continuous equivFinOne.symm.surjective (by simp)

/-- Any surjective continuous homomorphism between finite-dimensional unit tori preserves
normalized Haar probability measure. -/
theorem measurePreserving_haarProb_of_surjective {m n : ℕ}
    (φ : (Fin m → Circle) →ₜ* (Fin n → Circle)) (hφ : Function.Surjective φ) :
    MeasurePreserving φ
      (TauCeti.haarProb (Fin m → Circle)) (TauCeti.haarProb (Fin n → Circle)) :=
  MonoidHom.measurePreserving (f := φ.toMonoidHom) φ.continuous hφ (by simp)

/-- Pulling back an integrable function along a surjective continuous torus homomorphism preserves
integrability with respect to normalized Haar probability measure. -/
theorem integrable_comp_haarProb_of_surjective {m n : ℕ} {E : Type*} [NormedAddCommGroup E]
    (φ : (Fin m → Circle) →ₜ* (Fin n → Circle)) (hφ : Function.Surjective φ)
    {g : (Fin n → Circle) → E}
    (hg : Integrable g (TauCeti.haarProb (Fin n → Circle))) :
    Integrable (g ∘ φ) (TauCeti.haarProb (Fin m → Circle)) :=
  (measurePreserving_haarProb_of_surjective φ hφ).integrable_comp_of_integrable hg

/-- Integrating an integrable function pulled back along a surjective continuous torus homomorphism
equals its normalized Haar integral on the target torus. -/
theorem integral_comp_haarProb_of_surjective {m n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (φ : (Fin m → Circle) →ₜ* (Fin n → Circle)) (hφ : Function.Surjective φ)
    {g : (Fin n → Circle) → E}
    (hg : Integrable g (TauCeti.haarProb (Fin n → Circle))) :
    ∫ z, g (φ z) ∂TauCeti.haarProb (Fin m → Circle) =
      ∫ w, g w ∂TauCeti.haarProb (Fin n → Circle) := by
  have hmp := measurePreserving_haarProb_of_surjective φ hφ
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
    (hmp.map_eq.symm ▸ hg.aestronglyMeasurable)]

/-! ### Integer Matrix Homomorphisms, Diagram Commutativity, and Haar Invariance -/

private lemma circle_prod_zpow_eq_zpow_sum (z : Circle) {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∏ j ∈ s, z ^ f j) = z ^ (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, ← zpow_add]

private lemma circle_finset_prod_zpow {ι : Type*} (s : Finset ι) (f : ι → Circle) (k : ℤ) :
    (∏ j ∈ s, f j) ^ k = ∏ j ∈ s, f j ^ k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.prod_insert hj, Finset.prod_insert hj, mul_zpow, ih]

/-- The continuous multiplicative torus homomorphism `(Fin m → Circle) →ₜ* (Fin n → Circle)`
associated to `A : Matrix (Fin n) (Fin m) ℤ`, mapping `z` to `fun i ↦ ∏ j, z j ^ A i j`. -/
noncomputable def torusHom {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ) :
    (Fin m → Circle) →ₜ* (Fin n → Circle) where
  toFun z i := ∏ j : Fin m, z j ^ A i j
  map_one' := funext fun _ ↦ by simp
  map_mul' _ _ := funext fun _ ↦ by simp [mul_zpow, Finset.prod_mul_distrib]
  continuous_toFun :=
    continuous_pi fun i ↦ continuous_finsetProd _ fun j _ ↦ (continuous_apply j).zpow (A i j)

/-- Unfolding formula for `torusHom` on `z : Fin m → Circle`. -/
theorem torusHom_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ) (z : Fin m → Circle) :
    torusHom A z = fun i ↦ ∏ j : Fin m, z j ^ A i j := rfl

@[simp, grind =]
theorem torusHom_apply {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ)
    (z : Fin m → Circle) (i : Fin n) : torusHom A z i = ∏ j : Fin m, z j ^ A i j := rfl

@[simp↓, grind =]
theorem torusHom_mulSingle {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ) (j : Fin m)
    (z : Circle) (i : Fin n) : torusHom A (Pi.mulSingle j z) i = z ^ A i j := by
  simp [Pi.mulSingle_apply]

@[simp, grind =]
theorem torusHom_zero {n m : ℕ} : torusHom (0 : Matrix (Fin n) (Fin m) ℤ) = 1 :=
  ContinuousMonoidHom.ext fun _ ↦ funext fun _ ↦ by simp

@[simp, grind =]
theorem torusHom_one {n : ℕ} :
    torusHom (1 : Matrix (Fin n) (Fin n) ℤ) = ContinuousMonoidHom.id (Fin n → Circle) :=
  ContinuousMonoidHom.ext fun _ ↦ funext fun _ ↦ by simp [Matrix.one_apply]

/-- Addition of integer matrices corresponds to pointwise multiplication of torus homomorphisms. -/
theorem torusHom_add {n m : ℕ} (A B : Matrix (Fin n) (Fin m) ℤ) :
    torusHom (A + B) = torusHom A * torusHom B :=
  ContinuousMonoidHom.ext fun _ ↦ funext fun _ ↦ by simp [zpow_add, Finset.prod_mul_distrib]

/-- Negation of an integer matrix corresponds to pointwise inversion of its torus homomorphism. -/
theorem torusHom_neg {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ) : torusHom (-A) = (torusHom A)⁻¹ :=
  ContinuousMonoidHom.ext fun z ↦ funext fun i ↦ by
    change torusHom (-A) z i = (torusHom A z i)⁻¹; simp [zpow_neg, Finset.prod_inv_distrib]

/-- The continuous additive homomorphism `UnitAddTorus (Fin m) →ₜ+ UnitAddTorus (Fin n)` induced
on `(ℝ / ℤ)ᵐ → (ℝ / ℤ)ⁿ` by `A : Matrix (Fin n) (Fin m) ℤ`. -/
noncomputable def unitAddTorusHom {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ) :
    UnitAddTorus (Fin m) →ₜ+ UnitAddTorus (Fin n) where
  toFun θ i := ∑ j : Fin m, A i j • θ j
  map_zero' := funext fun _ ↦ by simp
  map_add' _ _ := funext fun _ ↦ by simp [smul_add, Finset.sum_add_distrib]
  continuous_toFun :=
    continuous_pi fun i ↦ continuous_finsetSum _ fun j _ ↦
      (continuous_zsmul (A i j)).comp (continuous_apply j)

/-- Unfolding formula for `unitAddTorusHom` on `θ : UnitAddTorus (Fin m)`. -/
theorem unitAddTorusHom_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ) (θ : UnitAddTorus (Fin m)) :
    unitAddTorusHom A θ = fun i ↦ ∑ j : Fin m, A i j • θ j := rfl

@[simp, grind =]
theorem unitAddTorusHom_apply {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ)
    (θ : UnitAddTorus (Fin m)) (i : Fin n) : unitAddTorusHom A θ i = ∑ j : Fin m, A i j • θ j :=
  rfl

/-- `unitAddTorusHom A` commutes with the canonical quotient projections `(Fin m → ℝ) → (ℝ / ℤ)ᵐ`
and `(Fin n → ℝ) → (ℝ / ℤ)ⁿ` together with `Matrix.mulVecLin (A.map (Int.castRingHom ℝ))`. -/
theorem unitAddTorusHom_coe {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ) (x : Fin m → ℝ) :
    unitAddTorusHom A (fun j ↦ (x j : UnitAddCircle)) =
      fun i ↦ (Matrix.mulVecLin (A.map (Int.castRingHom ℝ)) x i : UnitAddCircle) := by
  funext i
  simp only [unitAddTorusHom_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
    Matrix.map_apply, eq_intCast]
  have hsum (s : Finset (Fin m)) : (∑ j ∈ s, A i j • (x j : UnitAddCircle)) =
      ((∑ j ∈ s, (A i j : ℝ) * x j : ℝ) : UnitAddCircle) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj, AddCircle.coe_add (1 : ℝ), ih,
        ← AddCircle.coe_zsmul (1 : ℝ), zsmul_eq_mul]
  exact hsum Finset.univ

/-- `TauCeti.unitAddTorusEquivPiCircle` intertwines `unitAddTorusHom A` with `torusHom A`. -/
theorem toMul_unitAddTorusEquivPiCircle_unitAddTorusHom {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ)
    (θ : UnitAddTorus (Fin m)) :
    (TauCeti.unitAddTorusEquivPiCircle (unitAddTorusHom A θ)).toMul =
      torusHom A (TauCeti.unitAddTorusEquivPiCircle θ).toMul := by
  funext i
  simp only [TauCeti.toMul_unitAddTorusEquivPiCircle_apply, unitAddTorusHom_apply, torusHom_apply]
  have hsum (s : Finset (Fin m)) :
      AddCircle.toCircle (∑ j ∈ s, A i j • θ j) = ∏ j ∈ s, (AddCircle.toCircle (θ j)) ^ A i j := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.prod_insert hj, AddCircle.toCircle_add,
        AddCircle.toCircle_zsmul, ih]
  exact hsum Finset.univ

/-- Composition of matrix torus homomorphisms corresponds to matrix multiplication. -/
@[simp, grind =]
theorem torusHom_comp {n m l : ℕ} (A₁ : Matrix (Fin n) (Fin m) ℤ)
    (A₂ : Matrix (Fin m) (Fin l) ℤ) : (torusHom A₁).comp (torusHom A₂) = torusHom (A₁ * A₂) :=
  ContinuousMonoidHom.ext fun z ↦ funext fun i ↦ by
    change torusHom A₁ (torusHom A₂ z) i = torusHom (A₁ * A₂) z i
    simp only [torusHom_apply, Matrix.mul_apply]
    calc
      ∏ j : Fin m, (∏ k : Fin l, z k ^ A₂ j k) ^ A₁ i j
        = ∏ j : Fin m, ∏ k : Fin l, z k ^ (A₁ i j * A₂ j k) := by
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [circle_finset_prod_zpow]
          exact Finset.prod_congr rfl fun k _ ↦ by rw [← zpow_mul, mul_comm]
      _ = ∏ k : Fin l, ∏ j : Fin m, z k ^ (A₁ i j * A₂ j k) := Finset.prod_comm
      _ = ∏ k : Fin l, z k ^ (∑ j : Fin m, A₁ i j * A₂ j k) :=
          Finset.prod_congr rfl fun k _ ↦
            circle_prod_zpow_eq_zpow_sum (z k) Finset.univ (fun j ↦ A₁ i j * A₂ j k)

/-- Function-level composition law `⇑(torusHom A₁) ∘ ⇑(torusHom A₂) = ⇑(torusHom (A₁ * A₂))`. -/
theorem coe_torusHom_comp {n m l : ℕ} (A₁ : Matrix (Fin n) (Fin m) ℤ)
    (A₂ : Matrix (Fin m) (Fin l) ℤ) : ⇑(torusHom A₁) ∘ ⇑(torusHom A₂) = ⇑(torusHom (A₁ * A₂)) := by
  rw [← ContinuousMonoidHom.coe_comp, torusHom_comp]

/-- Composing `torusHom A` with `torusCochar r` produces the cocharacter of `Matrix.mulVec A r`. -/
@[simp, grind =]
theorem torusHom_comp_torusCochar {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ) (r : Fin m → ℤ) :
    (torusHom A).comp (torusCochar r) = torusCochar (Matrix.mulVec A r) :=
  ContinuousMonoidHom.ext fun z ↦ funext fun i ↦ by
    change torusHom A (torusCochar r z) i = torusCochar (Matrix.mulVec A r) z i
    simp only [torusHom_apply, torusCochar_apply, Matrix.mulVec, dotProduct]
    calc
      ∏ j : Fin m, (z ^ r j) ^ A i j = ∏ j : Fin m, z ^ (A i j * r j) :=
        Finset.prod_congr rfl fun j _ ↦ by rw [← zpow_mul, mul_comm]
      _ = z ^ (∑ j : Fin m, A i j * r j) := circle_prod_zpow_eq_zpow_sum z Finset.univ _

/-- Viewing `r : Fin n → ℤ` as an `n × 1` column matrix and precomposing `torusHom` with
`equivFinOne` recovers `torusCochar r`. -/
@[simp]
theorem torusHom_comp_equivFinOne {n : ℕ} (r : Fin n → ℤ) :
    (torusHom (Matrix.of fun i (_ : Fin 1) ↦ r i)).comp
      (equivFinOne : Circle →ₜ* (Fin 1 → Circle)) = torusCochar r :=
  ContinuousMonoidHom.ext fun _ ↦ funext fun _ ↦ by simp

/-- Precomposing `TauCeti.circleProductCharacter v` with `torusHom A` yields the character with
weight vector `Matrix.vecMul v A`. -/
@[simp, grind =]
theorem circleProductCharacter_comp_torusHom {n m : ℕ} (v : Fin n → ℤ)
    (A : Matrix (Fin n) (Fin m) ℤ) :
    (TauCeti.circleProductCharacter v : (Fin n → Circle) →ₜ* Circle).comp (torusHom A) =
      TauCeti.circleProductCharacter (Matrix.vecMul v A) :=
  ContinuousMonoidHom.ext fun z ↦ by
    change TauCeti.circleProductCharacter v (torusHom A z) =
      TauCeti.circleProductCharacter (Matrix.vecMul v A) z
    simp only [TauCeti.circleProductCharacter_apply, torusHom_apply, Matrix.vecMul, dotProduct]
    calc
      ∏ i : Fin n, (∏ j : Fin m, z j ^ A i j) ^ v i
        = ∏ i : Fin n, ∏ j : Fin m, z j ^ (v i * A i j) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [circle_finset_prod_zpow]
          exact Finset.prod_congr rfl fun j _ ↦ by rw [← zpow_mul, mul_comm]
      _ = ∏ j : Fin m, ∏ i : Fin n, z j ^ (v i * A i j) := Finset.prod_comm
      _ = ∏ j : Fin m, z j ^ (∑ i : Fin n, v i * A i j) :=
          Finset.prod_congr rfl fun j _ ↦ circle_prod_zpow_eq_zpow_sum (z j) Finset.univ _

/-- Composing `TauCeti.circleProductCharacter v` with `torusCochar r` produces the
`dotProduct v r`-power endomorphism of `Circle`. -/
@[simp, grind =]
theorem circleProductCharacter_comp_torusCochar {n : ℕ} (v r : Fin n → ℤ) :
    (TauCeti.circleProductCharacter v : (Fin n → Circle) →ₜ* Circle).comp (torusCochar r) =
      ⟨zpowGroupHom (dotProduct v r), continuous_zpow _⟩ :=
  ContinuousMonoidHom.ext fun z ↦ by
    change TauCeti.circleProductCharacter v (torusCochar r z) = z ^ dotProduct v r
    simp only [TauCeti.circleProductCharacter_apply, torusCochar_apply, dotProduct]
    calc
      ∏ i : Fin n, (z ^ r i) ^ v i = ∏ i : Fin n, z ^ (v i * r i) :=
        Finset.prod_congr rfl fun i _ ↦ by rw [← zpow_mul, mul_comm]
      _ = z ^ (∑ i : Fin n, v i * r i) := circle_prod_zpow_eq_zpow_sum z Finset.univ _

/-- If the real linear map induced by `A : Matrix (Fin n) (Fin m) ℤ` is surjective, then
`torusHom A` is surjective. -/
theorem torusHom_surjective_of_mulVecLin_surjective {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℤ}
    (hA : Function.Surjective (Matrix.mulVecLin (A.map (Int.castRingHom ℝ)))) :
    Function.Surjective (torusHom A) := by
  intro z
  let θ : UnitAddTorus (Fin n) := TauCeti.unitAddTorusEquivPiCircle.symm (Additive.ofMul z)
  choose y hy using fun i : Fin n ↦ QuotientAddGroup.mk_surjective (θ i)
  obtain ⟨x, hx⟩ := hA y
  refine ⟨(TauCeti.unitAddTorusEquivPiCircle (fun j ↦ (x j : UnitAddCircle))).toMul, ?_⟩
  rw [← toMul_unitAddTorusEquivPiCircle_unitAddTorusHom A, unitAddTorusHom_coe A, hx, funext hy]
  simp [θ]

/-- Any `n × n` integer matrix with nonzero determinant induces a surjective continuous
endomorphism of `Fin n → Circle`. -/
theorem torusHom_surjective_of_det_ne_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : A.det ≠ 0) : Function.Surjective (torusHom A) := by
  refine torusHom_surjective_of_mulVecLin_surjective fun y ↦ ?_
  let Aℝ : Matrix (Fin n) (Fin n) ℝ := (Int.castRingHom ℝ).mapMatrix A
  have hdet : IsUnit Aℝ.det := by
    rw [← RingHom.map_det, eq_intCast, isUnit_iff_ne_zero, Int.cast_ne_zero]; exact hA
  obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det Aℝ).mpr hdet
  refine ⟨Matrix.mulVecLin (↑u⁻¹ : Matrix (Fin n) (Fin n) ℝ) y, ?_⟩
  change Aℝ.mulVec ((↑u⁻¹ : Matrix (Fin n) (Fin n) ℝ).mulVec y) = y
  simp [Matrix.mulVec_mulVec, ← hu]

/-- Any invertible `n × n` integer matrix induces a surjective continuous torus endomorphism. -/
theorem torusHom_surjective_of_isUnit {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (hA : IsUnit A) :
    Function.Surjective (torusHom A) :=
  torusHom_surjective_of_det_ne_zero ((Matrix.isUnit_iff_isUnit_det A).mp hA).ne_zero

/-- For `A : Matrix (Fin n) (Fin n) ℤ` with `A.det ≠ 0`, `torusHom A` preserves `haarProb`. -/
theorem measurePreserving_torusHom_of_det_ne_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : A.det ≠ 0) : MeasurePreserving (torusHom A)
      (TauCeti.haarProb (Fin n → Circle)) (TauCeti.haarProb (Fin n → Circle)) :=
  measurePreserving_haarProb_of_surjective (torusHom A) (torusHom_surjective_of_det_ne_zero hA)

/-- For invertible `A : Matrix (Fin n) (Fin n) ℤ`, `torusHom A` preserves `haarProb`. -/
theorem measurePreserving_torusHom_of_isUnit {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsUnit A) : MeasurePreserving (torusHom A)
      (TauCeti.haarProb (Fin n → Circle)) (TauCeti.haarProb (Fin n → Circle)) :=
  measurePreserving_torusHom_of_det_ne_zero ((Matrix.isUnit_iff_isUnit_det A).mp hA).ne_zero

/-- Normalized Haar integral invariance under nonsingular integer matrices. -/
theorem integral_comp_torusHom_of_det_ne_zero {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {A : Matrix (Fin n) (Fin n) ℤ} (hA : A.det ≠ 0) {g : (Fin n → Circle) → E}
    (hg : Integrable g (TauCeti.haarProb (Fin n → Circle))) :
    ∫ z, g (torusHom A z) ∂TauCeti.haarProb (Fin n → Circle) =
      ∫ z, g z ∂TauCeti.haarProb (Fin n → Circle) :=
  integral_comp_haarProb_of_surjective (torusHom A) (torusHom_surjective_of_det_ne_zero hA) hg

/-- Normalized Haar integral invariance under invertible `n × n` integer matrices. -/
theorem integral_comp_torusHom_of_isUnit {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {A : Matrix (Fin n) (Fin n) ℤ} (hA : IsUnit A) {g : (Fin n → Circle) → E}
    (hg : Integrable g (TauCeti.haarProb (Fin n → Circle))) :
    ∫ z, g (torusHom A z) ∂TauCeti.haarProb (Fin n → Circle) =
      ∫ z, g z ∂TauCeti.haarProb (Fin n → Circle) :=
  integral_comp_torusHom_of_det_ne_zero ((Matrix.isUnit_iff_isUnit_det A).mp hA).ne_zero hg

end Papers.arxiv_2508_05910
