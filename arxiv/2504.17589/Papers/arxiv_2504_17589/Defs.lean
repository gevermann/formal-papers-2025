module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiyong Zheng, Fengxia Liu, Kun Tian,
   "MacWilliams Theory over Zk and nu-functions over Lattices", arXiv:2504.17589 (v1),
   https://arxiv.org/abs/2504.17589v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Data.Matrix.Basic
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.EuclideanDual
public import TauCeti.InformationTheory.Coding.Weight.Enumerator

import Mathlib.Algebra.Module.ZMod
import TauCeti.InformationTheory.Coding.CharacterSum
import TauCeti.InformationTheory.Coding.MacWilliams.Basic

/-!
# Core Definitions and Ring MacWilliams Foundations

Definitions, finite Fourier transforms on vector and matrix spaces over `ZMod k`, Klemm's
MacWilliams identity over `ZMod k`, and the `m`-tuple support enumerator setup.

## Main declarations

* `Papers.arxiv_2504_17589.zmodAddChar`: canonical additive character `a ↦ exp(2πia / k)` on
  `ZMod k`.
* `Papers.arxiv_2504_17589.vecFourierTransform`: finite Fourier transform on `Fin n → ZMod k`.
* `Papers.arxiv_2504_17589.indicator_euclideanDual_eq`: characteristic function of
  `C.euclideanDual` as normalized Fourier transform of the indicator of `C` (Lemma 2.1).
* `Papers.arxiv_2504_17589.vec_poisson_summation`: Poisson summation over `C ≤ (Fin n → ZMod k)`.
* `Papers.arxiv_2504_17589.klemm_affine_macWilliams` and
  `Papers.arxiv_2504_17589.klemm_homogeneous_macWilliams`: Klemm's MacWilliams identities over
  `ZMod k` (Theorem 1).
* `Papers.arxiv_2504_17589.effectiveWeight`: number of nonzero columns of a matrix in
  `Matrix (Fin m) (Fin n) (ZMod k)`.
* `Papers.arxiv_2504_17589.blockCode` and `Papers.arxiv_2504_17589.mTupleWeightEnumerator`:
  product code `C₁ × ⋯ × Cₘ` in `Matrix (Fin m) (Fin n) (ZMod k)` and its `m`-tuple support
  enumerator.
* `Papers.arxiv_2504_17589.matrixFourierTransform` and
  `Papers.arxiv_2504_17589.matrixFourierTransform_inversion`: finite Fourier transform on
  `Matrix (Fin m) (Fin n) (ZMod k)` and its inversion formula (Definition 2.1).

## Source correspondence

* `main.tex` lines 33–73 (Section 1.1, Theorem 1, `m`-tuple
  enumerator).
* `main.tex` lines 143–199 (Section 2, Equation (2.1), Lemma 2.1,
  Equation (2.2), Definition 2.1).

## Formalization Notes

* In `main.tex` line 58, the homogeneous Klemm identity (1.4) swaps
  its two polynomial arguments (`W_C(z_2 + (k-1)z_1, z_2 - z_1)` instead of
  `W_C(z_2 - z_1, z_2 + (k-1)z_1)`). `klemm_homogeneous_macWilliams` states the corrected
  identity; `Papers/arxiv_2504_17589/Counterexamples.lean` proves a counterexample to the printed
  form.
-/

public section

namespace Papers.arxiv_2504_17589

open scoped BigOperators Matrix

section VectorDefs

variable (k : ℕ) [NeZero k]

/-- Canonical primitive additive character `a ↦ exp(2π i a / k)` on `ZMod k`. -/
noncomputable def zmodAddChar : AddChar (ZMod k) ℂ :=
  ZMod.stdAddChar

@[simp]
theorem zmodAddChar_apply (a : ZMod k) :
    zmodAddChar k a = Complex.exp (2 * Real.pi * Complex.I * a.val / k) := by
  unfold zmodAddChar
  have hcast : ((a.val : ℤ) : ZMod k) = a := by simp
  rw [← hcast, ZMod.stdAddChar_coe (a.val : ℤ)]
  simp

theorem zmodAddChar_isPrimitive : (zmodAddChar k).IsPrimitive := by
  unfold zmodAddChar
  exact ZMod.isPrimitive_stdAddChar k

/-- Character orthogonality over an additive subgroup `H ≤ ZMod k` (Equation (2.1)). -/
theorem sum_zmodAddChar_subgroup (H : AddSubgroup (ZMod k)) :
    ∑ a ∈ by classical exact Finset.univ.filter (· ∈ H), zmodAddChar k a =
      by classical exact if H = ⊥ then 1 else 0 := by
  classical
  have hsum : ∑ a ∈ Finset.univ.filter (· ∈ H), zmodAddChar k a =
      ∑ a : H, zmodAddChar k a := by
    rw [← Finset.sum_subtype]
    intro x
    simp
  rw [hsum]
  split_ifs with hH
  · have huniq : ∀ x : H, x = 0 := fun x ↦ Subtype.ext (by simpa [hH] using x.2)
    rw [Finset.sum_eq_single 0]
    · simp [zmodAddChar]
    · intro b _ hb
      exact False.elim (hb (huniq b))
    · intro h0
      exact False.elim (h0 (Finset.mem_univ 0))
  · let ψ : AddChar H ℂ := (zmodAddChar k).compAddMonoidHom H.subtype
    have hψ : ψ ≠ 1 := by
      intro h1
      apply hH
      ext a
      simp only [AddSubgroup.mem_bot]
      refine ⟨fun ha ↦ ?_, fun ha ↦ ha ▸ H.zero_mem⟩
      have heq : ψ ⟨a, ha⟩ = 1 := by
        rw [h1]
        rfl
      change (zmodAddChar k) a = 1 at heq
      exact ((zmodAddChar_isPrimitive k).zmod_char_eq_one_iff k a).mp heq
    exact AddChar.sum_eq_zero_of_ne_one hψ

/-- Indicator function `χ_C` of a linear code `C ≤ (Fin n → ZMod k)`. -/
noncomputable def codeIndicator {n : ℕ} (C : Submodule (ZMod k) (Fin n → ZMod k))
    (x : Fin n → ZMod k) : ℂ :=
  by classical exact if x ∈ C then 1 else 0

omit [NeZero k] in
@[simp]
theorem codeIndicator_apply {n : ℕ} (C : Submodule (ZMod k) (Fin n → ZMod k))
    (x : Fin n → ZMod k) :
    codeIndicator k C x = by classical exact if x ∈ C then 1 else 0 := by
  unfold codeIndicator
  rfl

/-- Finite Fourier transform on `Fin n → ZMod k` with respect to the dot-product pairing. -/
noncomputable def vecFourierTransform {n : ℕ} (f : (Fin n → ZMod k) → ℂ)
    (x : Fin n → ZMod k) : ℂ :=
  ∑ ξ : Fin n → ZMod k, f ξ * zmodAddChar k (x ⬝ᵥ ξ)

@[simp]
theorem vecFourierTransform_apply {n : ℕ} (f : (Fin n → ZMod k) → ℂ)
    (x : Fin n → ZMod k) :
    vecFourierTransform k f x = ∑ ξ : Fin n → ZMod k, f ξ * zmodAddChar k (x ⬝ᵥ ξ) := by
  unfold vecFourierTransform
  rfl

/-- Character sum over a code `C ≤ (Fin n → ZMod k)` detects membership in `C.euclideanDual`. -/
theorem sum_zmodAddChar_code {n : ℕ} (C : Submodule (ZMod k) (Fin n → ZMod k))
    [Fintype C] [DecidablePred (· ∈ C.euclideanDual)] (x : Fin n → ZMod k) :
    ∑ ξ : C, zmodAddChar k (x ⬝ᵥ (ξ : Fin n → ZMod k)) =
      if x ∈ C.euclideanDual then (Fintype.card C : ℂ) else 0 := by
  have hcomm : ∀ ξ : C, x ⬝ᵥ (ξ : Fin n → ZMod k) = (ξ : Fin n → ZMod k) ⬝ᵥ x :=
    fun ξ ↦ dotProduct_comm x ξ
  simp_rw [hcomm]
  exact Submodule.sum_addChar_dotProduct (zmodAddChar_isPrimitive k) x

/-- Lemma 2.1: `χ_{C⊥}(x) = (1 / |C|) * FT(χ_C)(x)` for any linear code `C ≤ (Fin n → ZMod k)`. -/
theorem indicator_euclideanDual_eq {n : ℕ} (C : Submodule (ZMod k) (Fin n → ZMod k))
    (x : Fin n → ZMod k) :
    codeIndicator k C.euclideanDual x =
      (Nat.card C : ℂ)⁻¹ * vecFourierTransform k (codeIndicator k C) x := by
  classical
  have hft : vecFourierTransform k (codeIndicator k C) x =
      ∑ ξ : C, zmodAddChar k (x ⬝ᵥ (ξ : Fin n → ZMod k)) := by
    rw [vecFourierTransform_apply, ← Finset.sum_subtype (Finset.univ.filter (· ∈ C))
      (fun _ ↦ by simp) (fun ξ ↦ zmodAddChar k (x ⬝ᵥ ξ))]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ξ _ ↦ ?_
    by_cases hξ : ξ ∈ C <;> simp [hξ]
  rw [hft, sum_zmodAddChar_code, Nat.card_eq_fintype_card]
  have hpos : (Fintype.card C : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [codeIndicator_apply]
  by_cases hx : x ∈ C.euclideanDual <;> simp [hx, hpos]

/-- Poisson summation over a linear code `C ≤ (Fin n → ZMod k)` (Equation (2.2)). -/
theorem vec_poisson_summation {n : ℕ} (C : Submodule (ZMod k) (Fin n → ZMod k))
    [Fintype C] [Fintype C.euclideanDual] (f : (Fin n → ZMod k) → ℂ) :
    ∑ x : C.euclideanDual, f x =
      (Nat.card C : ℂ)⁻¹ * ∑ x : C, vecFourierTransform k f x := by
  classical
  have hlhs : ∑ x : C.euclideanDual, f x =
      ∑ x : Fin n → ZMod k, codeIndicator k C.euclideanDual x * f x := by
    rw [← Finset.sum_subtype (Finset.univ.filter (· ∈ C.euclideanDual))
      (fun _ ↦ by simp) f, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [codeIndicator_apply]
    by_cases hx : x ∈ C.euclideanDual <;> simp [hx]
  have hrhs : ∑ x : C, vecFourierTransform k f x =
      ∑ x : Fin n → ZMod k, codeIndicator k C x * vecFourierTransform k f x := by
    rw [← Finset.sum_subtype (Finset.univ.filter (· ∈ C))
      (fun _ ↦ by simp) (vecFourierTransform k f), Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [codeIndicator_apply]
    by_cases hx : x ∈ C <;> simp [hx]
  rw [hlhs, hrhs]
  simp_rw [indicator_euclideanDual_eq, mul_assoc]
  rw [← Finset.mul_sum]
  congr 1
  simp_rw [vecFourierTransform_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun ξ _ ↦ ?_
  have hdot : ξ ⬝ᵥ x = x ⬝ᵥ ξ := dotProduct_comm ξ x
  rw [hdot]
  ring

/-- Hamming weight enumerator polynomial `W_C(z) = ∑_{x ∈ C} z^{w(x)}` in a ring `R`. -/
noncomputable def hammingWeightEnum {n : ℕ} {R : Type*} [CommRing R]
    (C : Submodule (ZMod k) (Fin n → ZMod k)) (z : R) : R :=
  MvPolynomial.aeval ![1, z] (C : Set (Fin n → ZMod k)).weightEnumerator

theorem hammingWeightEnum_eq_sum {n : ℕ} {R : Type*} [CommRing R]
    (C : Submodule (ZMod k) (Fin n → ZMod k)) [Fintype C] (z : R) :
    hammingWeightEnum k C z = ∑ x : C, z ^ hammingNorm (x : Fin n → ZMod k) := by
  have hfin : (C : Set (Fin n → ZMod k)).Finite := Set.toFinite _
  rw [hammingWeightEnum, Set.weightEnumerator_eq_sum hfin, map_sum]
  refine Finset.sum_bij (fun x hx ↦ (⟨x, (Set.Finite.mem_toFinset hfin).mp hx⟩ : C))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun x _ ↦ ⟨x.1, (Set.Finite.mem_toFinset hfin).mpr x.2, rfl⟩)
    (fun x _ ↦ ?_)
  simp [Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Homogeneous two-variable Hamming weight enumerator `W_C(z₁, z₂)` in a ring `R`. -/
noncomputable def homogWeightEnum {n : ℕ} {R : Type*} [CommRing R]
    (C : Submodule (ZMod k) (Fin n → ZMod k)) (z₁ z₂ : R) : R :=
  MvPolynomial.aeval ![z₂, z₁] (C : Set (Fin n → ZMod k)).weightEnumerator

theorem homogWeightEnum_eq_sum {n : ℕ} {R : Type*} [CommRing R]
    (C : Submodule (ZMod k) (Fin n → ZMod k)) [Fintype C] (z₁ z₂ : R) :
    homogWeightEnum k C z₁ z₂ =
      ∑ x : C, z₁ ^ hammingNorm (x : Fin n → ZMod k) *
        z₂ ^ (n - hammingNorm (x : Fin n → ZMod k)) := by
  have hfin : (C : Set (Fin n → ZMod k)).Finite := Set.toFinite _
  rw [homogWeightEnum, Set.weightEnumerator_eq_sum hfin, map_sum]
  refine Finset.sum_bij (fun x hx ↦ (⟨x, (Set.Finite.mem_toFinset hfin).mp hx⟩ : C))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun x _ ↦ ⟨x.1, (Set.Finite.mem_toFinset hfin).mpr x.2, rfl⟩)
    (fun x _ ↦ ?_)
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, mul_comm]

/-- Theorem 1 (Klemm, homogeneous form, corrected Equation (1.4)): for any linear code
`C ≤ (Fin n → ZMod k)` and elements `z₁, z₂` of a field `K` of characteristic zero,
`W_{C⊥}(z₁, z₂) = |C|⁻¹ * W_C(z₂ - z₁, z₂ + (k - 1)z₁)`. -/
theorem klemm_homogeneous_macWilliams {n : ℕ} {K : Type*} [Field K] [CharZero K]
    (C : Submodule (ZMod k) (Fin n → ZMod k)) (z₁ z₂ : K) :
    homogWeightEnum k C.euclideanDual z₁ z₂ =
      (Nat.card C : K)⁻¹ * homogWeightEnum k C (z₂ - z₁) (z₂ + ((k : K) - 1) * z₁) := by
  classical
  have hmac := Submodule.natCard_mul_weightEnumerator_euclideanDual_of_isPrimitive
    (zmodAddChar_isPrimitive k) C
  have haev := TauCeti.aeval_macWilliams_identity hmac z₂ z₁
  have hcardR : (Nat.card (ZMod k) : K) = (k : K) := by
    rw [Nat.card_zmod]
  have hcardC : (Nat.card C : K) ≠ 0 := by
    rw [Nat.card_eq_fintype_card]
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [homogWeightEnum, homogWeightEnum]
  have haev' : (Nat.card C : K) *
      MvPolynomial.aeval ![z₂, z₁] (C.euclideanDual : Set (Fin n → ZMod k)).weightEnumerator =
      MvPolynomial.aeval ![z₂ + ((k : K) - 1) * z₁, z₂ - z₁]
        (C : Set (Fin n → ZMod k)).weightEnumerator := by
    simpa [hcardR] using haev
  rw [← haev', ← mul_assoc, inv_mul_cancel₀ hcardC, one_mul]

/-- Theorem 1 (Klemm, affine form, Equation (1.3)): for any linear code `C ≤ (Fin n → ZMod k)`
and `z : K` in a characteristic-zero field with `1 + (k - 1)z ≠ 0`,
`W_{C⊥}(z) = |C|⁻¹ * (1 + (k - 1)z)^n * W_C((1 - z) / (1 + (k - 1)z))`. -/
theorem klemm_affine_macWilliams {n : ℕ} {K : Type*} [Field K] [CharZero K]
    (C : Submodule (ZMod k) (Fin n → ZMod k)) {z : K} (hz : 1 + ((k : K) - 1) * z ≠ 0) :
    hammingWeightEnum k C.euclideanDual z =
      (Nat.card C : K)⁻¹ * (1 + ((k : K) - 1) * z) ^ n *
        hammingWeightEnum k C ((1 - z) / (1 + ((k : K) - 1) * z)) := by
  classical
  have hhom := klemm_homogeneous_macWilliams k C z 1
  have hlhs : homogWeightEnum k C.euclideanDual z 1 = hammingWeightEnum k C.euclideanDual z := by
    simp [homogWeightEnum, hammingWeightEnum]
  rw [hlhs] at hhom
  rw [hhom, mul_assoc]
  congr 1
  rw [homogWeightEnum_eq_sum, hammingWeightEnum_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hw_le : hammingNorm (x : Fin n → ZMod k) ≤ n := by
    simpa using hammingNorm_le_card_fintype (x := (x : Fin n → ZMod k))
  set w := hammingNorm (x : Fin n → ZMod k)
  set d := 1 + ((k : K) - 1) * z
  have hd : d ≠ 0 := hz
  have hpow : d ^ n = d ^ w * d ^ (n - w) := by
    rw [← pow_add, Nat.add_sub_of_le hw_le]
  rw [hpow, div_pow, mul_assoc (d ^ w), mul_comm (d ^ (n - w)), ← mul_assoc,
    mul_div_cancel₀ _ (pow_ne_zero w hd), mul_comm]

/-- Classical homogeneous MacWilliams identity over a finite field `F` (Equation (1.2)):
`W_{C⊥}(z₁, z₂) = |C|⁻¹ * W_C(z₂ - z₁, z₂ + (|F| - 1)z₁)`. -/
theorem finiteField_homogeneous_macWilliams {F K : Type*} [Field F] [Finite F]
    [DecidableEq F] [Field K] [CharZero K] {n : ℕ}
    (C : Submodule F (Fin n → F)) (z₁ z₂ : K) :
    MvPolynomial.aeval ![z₂, z₁] (C.euclideanDual : Set (Fin n → F)).weightEnumerator =
      (Nat.card C : K)⁻¹ *
        MvPolynomial.aeval ![z₂ + ((Nat.card F : K) - 1) * z₁, z₂ - z₁]
          (C : Set (Fin n → F)).weightEnumerator := by
  have hmac := Submodule.natCard_mul_weightEnumerator_euclideanDual C
  have haev := TauCeti.aeval_macWilliams_identity hmac z₂ z₁
  have hcardC : (Nat.card C : K) ≠ 0 := by
    have : Fintype C := Fintype.ofFinite C
    rw [Nat.card_eq_fintype_card]
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have haev' : (Nat.card C : K) *
      MvPolynomial.aeval ![z₂, z₁] (C.euclideanDual : Set (Fin n → F)).weightEnumerator =
      MvPolynomial.aeval ![z₂ + ((Nat.card F : K) - 1) * z₁, z₂ - z₁]
        (C : Set (Fin n → F)).weightEnumerator := by
    simpa using haev
  rw [← haev', ← mul_assoc, inv_mul_cancel₀ hcardC, one_mul]

/-- Classical affine MacWilliams identity over a finite field `F` (Equation (1.1)):
`W_{C⊥}(z) = |C|⁻¹ * (1 + (|F| - 1)z)^n * W_C((1 - z) / (1 + (|F| - 1)z))`. -/
theorem finiteField_affine_macWilliams {F K : Type*} [Field F] [Finite F]
    [DecidableEq F] [Field K] [CharZero K] {n : ℕ}
    (C : Submodule F (Fin n → F)) {z : K} (hz : 1 + ((Nat.card F : K) - 1) * z ≠ 0) :
    MvPolynomial.aeval ![1, z] (C.euclideanDual : Set (Fin n → F)).weightEnumerator =
      (Nat.card C : K)⁻¹ * (1 + ((Nat.card F : K) - 1) * z) ^ n *
        MvPolynomial.aeval ![1, (1 - z) / (1 + ((Nat.card F : K) - 1) * z)]
          (C : Set (Fin n → F)).weightEnumerator := by
  classical
  have hhom := finiteField_homogeneous_macWilliams C z 1
  rw [hhom, mul_assoc]
  congr 1
  have hfin : (C : Set (Fin n → F)).Finite := Set.toFinite _
  rw [Set.weightEnumerator_eq_sum hfin, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hw_le : hammingNorm x ≤ n := by
    simpa using hammingNorm_le_card_fintype (x := x)
  set w := hammingNorm x
  set d := 1 + ((Nat.card F : K) - 1) * z
  have hpow : d ^ n = d ^ w * d ^ (n - w) := by
    rw [← pow_add, Nat.add_sub_of_le hw_le]
  simp only [map_mul, map_pow, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fintype.card_fin, one_pow, one_mul]
  rw [hpow, mul_comm (d ^ w), mul_assoc, ← mul_pow, mul_div_cancel₀ _ hz]

end VectorDefs

section MatrixDefs

variable (k : ℕ) [NeZero k]

/-- Effective length weight `ew(x)` of an `m × n` matrix over `ZMod k`: the number of nonzero
columns of `x`. -/
def effectiveWeight {m n : ℕ} (x : Matrix (Fin m) (Fin n) (ZMod k)) : ℕ :=
  by classical exact (Finset.univ.filter fun j : Fin n ↦ (fun i : Fin m ↦ x i j) ≠ 0).card

omit [NeZero k] in
theorem effectiveWeight_eq_sum {m n : ℕ} (x : Matrix (Fin m) (Fin n) (ZMod k)) :
    effectiveWeight k x =
      by classical exact ∑ j : Fin n, if (fun i : Fin m ↦ x i j) = 0 then 0 else 1 := by
  classical
  unfold effectiveWeight
  simp [Finset.card_filter]

/-- Product block code `C₁ × C₂ × ⋯ × Cₘ` viewed as a `ZMod k`-submodule of
`Matrix (Fin m) (Fin n) (ZMod k)` whose `i`-th row lies in `C i`. -/
def blockCode {m n : ℕ} (C : Fin m → Submodule (ZMod k) (Fin n → ZMod k)) :
    Submodule (ZMod k) (Matrix (Fin m) (Fin n) (ZMod k)) where
  carrier := {x | ∀ i : Fin m, x i ∈ C i}
  zero_mem' i := (C i).zero_mem
  add_mem' hx hy i := (C i).add_mem (hx i) (hy i)
  smul_mem' c _ hx i := (C i).smul_mem c (hx i)

omit [NeZero k] in
@[simp]
theorem mem_blockCode {m n : ℕ} (C : Fin m → Submodule (ZMod k) (Fin n → ZMod k))
    (x : Matrix (Fin m) (Fin n) (ZMod k)) :
    x ∈ blockCode k C ↔ ∀ i : Fin m, x i ∈ C i :=
  Iff.rfl

/-- Dual product block code `C₁⊥ × C₂⊥ × ⋯ × Cₘ⊥`. -/
def dualBlockCode {m n : ℕ} (C : Fin m → Submodule (ZMod k) (Fin n → ZMod k)) :
    Submodule (ZMod k) (Matrix (Fin m) (Fin n) (ZMod k)) :=
  blockCode k (fun i ↦ (C i).euclideanDual)

omit [NeZero k] in
@[simp]
theorem mem_dualBlockCode {m n : ℕ} (C : Fin m → Submodule (ZMod k) (Fin n → ZMod k))
    (x : Matrix (Fin m) (Fin n) (ZMod k)) :
    x ∈ dualBlockCode k C ↔ ∀ i : Fin m, x i ∈ (C i).euclideanDual :=
  Iff.rfl

/-- `m`-tuple support enumerator `W_{\underline{C}}^{(m)}(z) = ∑_{x ∈ \underline{C}} z^{ew(x)}`. -/
noncomputable def mTupleWeightEnumerator {m n : ℕ} {R : Type*} [CommRing R]
    (C : Fin m → Submodule (ZMod k) (Fin n → ZMod k)) (z : R) : R :=
  by classical exact ∑ x ∈ Finset.univ.filter (· ∈ blockCode k C), z ^ effectiveWeight k x

theorem mTupleWeightEnumerator_eq_sum {m n : ℕ} {R : Type*} [CommRing R]
    (C : Fin m → Submodule (ZMod k) (Fin n → ZMod k)) [Fintype (blockCode k C)] (z : R) :
    mTupleWeightEnumerator k C z =
      ∑ x : blockCode k C, z ^ effectiveWeight k (x : Matrix (Fin m) (Fin n) (ZMod k)) := by
  classical
  unfold mTupleWeightEnumerator
  rw [← Finset.sum_subtype (Finset.univ.filter (· ∈ blockCode k C))
    (fun _ ↦ by simp) (fun x ↦ z ^ effectiveWeight k x)]

/-- Frobenius trace pairing `<x, y> = Tr(xᵀ y) = ∑_{i, j} x i j * y i j` on
`Matrix (Fin m) (Fin n) (ZMod k)`. -/
def matrixPairing {m n : ℕ} (x y : Matrix (Fin m) (Fin n) (ZMod k)) : ZMod k :=
  Matrix.trace (xᵀ * y)

omit [NeZero k] in
theorem matrixPairing_eq_sum {m n : ℕ} (x y : Matrix (Fin m) (Fin n) (ZMod k)) :
    matrixPairing k x y = ∑ i : Fin m, ∑ j : Fin n, x i j * y i j := by
  simp only [matrixPairing, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]

omit [NeZero k] in
theorem matrixPairing_eq_sum_rows {m n : ℕ} (x y : Matrix (Fin m) (Fin n) (ZMod k)) :
    matrixPairing k x y = ∑ i : Fin m, x i ⬝ᵥ y i := by
  simp [matrixPairing_eq_sum, dotProduct]

omit [NeZero k] in
theorem matrixPairing_eq_sum_cols {m n : ℕ} (x y : Matrix (Fin m) (Fin n) (ZMod k)) :
    matrixPairing k x y = ∑ j : Fin n, (fun i ↦ x i j) ⬝ᵥ (fun i ↦ y i j) := by
  rw [matrixPairing_eq_sum, Finset.sum_comm]
  simp [dotProduct]

omit [NeZero k] in
theorem matrixPairing_comm {m n : ℕ} (x y : Matrix (Fin m) (Fin n) (ZMod k)) :
    matrixPairing k x y = matrixPairing k y x := by
  simp only [matrixPairing_eq_sum, mul_comm]

/-- Definition 2.1: Finite Fourier transform on the matrix ring `Matrix (Fin m) (Fin n) (ZMod k)`
with respect to the Frobenius trace pairing `<x, ξ> = Tr(xᵀ ξ)`. -/
noncomputable def matrixFourierTransform {m n : ℕ}
    (f : Matrix (Fin m) (Fin n) (ZMod k) → ℂ)
    (x : Matrix (Fin m) (Fin n) (ZMod k)) : ℂ :=
  ∑ ξ : Matrix (Fin m) (Fin n) (ZMod k), f ξ * zmodAddChar k (matrixPairing k x ξ)

@[simp]
theorem matrixFourierTransform_apply {m n : ℕ}
    (f : Matrix (Fin m) (Fin n) (ZMod k) → ℂ)
    (x : Matrix (Fin m) (Fin n) (ZMod k)) :
    matrixFourierTransform k f x =
      ∑ ξ : Matrix (Fin m) (Fin n) (ZMod k), f ξ * zmodAddChar k (matrixPairing k x ξ) := by
  unfold matrixFourierTransform
  rfl

/-- Fourier inversion on `Matrix (Fin m) (Fin n) (ZMod k)` (Definition 2.1):
`f(x) = (1 / k^{mn}) ∑_{ξ} FT(f)(ξ) ψ(-<x, ξ>)`. -/
theorem matrixFourierTransform_inversion {m n : ℕ}
    (f : Matrix (Fin m) (Fin n) (ZMod k) → ℂ)
    (x : Matrix (Fin m) (Fin n) (ZMod k)) :
    f x = ((k : ℂ) ^ (m * n))⁻¹ *
      ∑ ξ : Matrix (Fin m) (Fin n) (ZMod k),
        matrixFourierTransform k f ξ * zmodAddChar k (-matrixPairing k x ξ) := by
  classical
  have horth : ∀ y : Matrix (Fin m) (Fin n) (ZMod k),
      ∑ ξ : Matrix (Fin m) (Fin n) (ZMod k), zmodAddChar k (matrixPairing k (y - x) ξ) =
        if y = x then (k : ℂ) ^ (m * n) else 0 := by
    intro y
    let e : (Fin m × Fin n → ZMod k) ≃ Matrix (Fin m) (Fin n) (ZMod k) :=
      { toFun := fun v i j ↦ v (i, j)
        invFun := fun M p ↦ M p.1 p.2
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← Equiv.sum_comp e]
    have hdot : ∀ v : Fin m × Fin n → ZMod k,
        matrixPairing k (y - x) (e v) = (fun p : Fin m × Fin n ↦ (y - x) p.1 p.2) ⬝ᵥ v := by
      intro v
      rw [matrixPairing_eq_sum, dotProduct, Fintype.sum_prod_type]
      rfl
    simp_rw [hdot]
    rw [AddChar.sum_apply_dotProduct (zmodAddChar_isPrimitive k)]
    have heq0 : (fun p : Fin m × Fin n ↦ (y - x) p.1 p.2) = 0 ↔ y = x := by
      simp [funext_iff, sub_eq_zero, Matrix.ext_iff]
    split_ifs with h0 hyx hyx
    · simp [pow_mul]
    · exact False.elim (hyx (heq0.mp h0))
    · exact False.elim (h0 (heq0.mpr hyx))
    · rfl
  have hsum : ∑ ξ : Matrix (Fin m) (Fin n) (ZMod k),
      matrixFourierTransform k f ξ * zmodAddChar k (-matrixPairing k x ξ) =
      ∑ y : Matrix (Fin m) (Fin n) (ZMod k),
        f y * ∑ ξ : Matrix (Fin m) (Fin n) (ZMod k), zmodAddChar k (matrixPairing k (y - x) ξ) := by
    simp_rw [matrixFourierTransform_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ξ _ ↦ ?_
    have hlin : matrixPairing k (y - x) ξ = matrixPairing k ξ y + (-matrixPairing k x ξ) := by
      simp only [matrixPairing_eq_sum, sub_eq_add_neg, Matrix.add_apply, Matrix.neg_apply,
        mul_add, Finset.sum_add_distrib, Finset.sum_neg_distrib, mul_comm, mul_neg]
    rw [mul_assoc, ← AddChar.map_add_eq_mul, ← hlin]
  rw [hsum]
  simp_rw [horth, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, reduceIte]
  have hk : ((k : ℂ) ^ (m * n)) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne k))
  rw [mul_comm (f x), inv_mul_cancel_left₀ hk]

end MatrixDefs

end Papers.arxiv_2504_17589
