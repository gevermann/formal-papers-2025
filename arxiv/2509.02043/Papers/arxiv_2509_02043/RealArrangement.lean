module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akihiro Higashitani, Masato Konoike,
   Norihiro Nakashima, Satoshi Ono, "Characteristic quasi-polynomials of deletions of Shi
   arrangements of type C and type D", arXiv:2509.02043 (v3), https://arxiv.org/abs/2509.02043.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.HyperplaneArrangement.AffineArrangement
public import PaperLib.Geometry.HyperplaneArrangement.FiniteField
public import Papers.arxiv_2509_02043.Defs
public import Papers.arxiv_2509_02043.ShiArrangement

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Order.Atoms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Real Hyperplane Arrangements and Intersection Poset Invariance

Formalizes the realization of integral affine hyperplane arrangements in `EuclideanSpace ℝ (Fin m)`
(including `shiTypeBReal` and `shiTypeCReal`), the modulo-`p` reduction bridge for odd primes
`p ≥ 3`, general intersection-poset structure and characteristic-polynomial invariance for
`HyperplaneArrangement.SetAffineFlat`, and the `m = 1` sharpness witness for Corollary 1.10 from
Akihiro Higashitani, Masato Konoike, Norihiro Nakashima, and
Satoshi Ono, *Characteristic quasi-polynomials of deletions of Shi arrangements of type C and
type D* (`arXiv:2509.02043v3`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2509_02043.dualCoeffVec`, `dualCoeffVec_ne_zero`, `toRealHyperplane`,
  `toRealArrangement`, `shiTypeBReal`, `shiTypeCReal`: canonical realization of integral
  arrangements as rational affine hyperplanes in `EuclideanSpace ℝ (Fin m)` and injectivity on
  `shiTypeB` and `shiTypeC`.
- `Papers.arxiv_2509_02043.modComplement_shiTypeBReal_eq`, `modComplement_shiTypeCReal_eq`,
  `modComplement_erase_shiTypeBReal_eq`, `modComplement_erase_shiTypeCReal_eq`: modulo-`p`
  complement bridge for odd primes `p ≥ 3`.
- `Papers.arxiv_2509_02043.SetAffineFlat.ofHyperplane`, `isAtom_setAffineFlat_iff`,
  `setAffineFlatOrderIsoRestrict`, `charPolySet_eq_of_setAffineFlat_orderIso`: general poset
  structure and characteristic-polynomial invariance for `HyperplaneArrangement.SetAffineFlat`.
- `Papers.arxiv_2509_02043.nonempty_orderIso_setAffineFlat_shiTypeB_shiTypeC_one`:
  sharpness witness for `m = 1` via scaling by `1 / 2`.

## Source correspondence

- `main_ver2.tex` lines 318–323 and lines 1792–1800: real Shi arrangements of types B and C,
  intersection-poset
  invariance, and the `m = 1` sharpness witness.
-/

public section

namespace Papers.arxiv_2509_02043

open scoped Affine
open Finset HyperplaneArrangement Module Polynomial

/-! ### 1. Realization of integral arrangements in `EuclideanSpace ℝ (Fin m)` -/

/-- Standard-basis integer coefficient vector `(α(e₀), ..., α(e_{m-1}))` of a `ℤ`-linear form. -/
def dualCoeffVec {m : ℕ} (α : Dual ℤ (Fin m → ℤ)) : Fin m → ℤ :=
  fun r ↦ α (Pi.single r 1)

/-- If `α : Dual ℤ (Fin m → ℤ)` is nonzero, then its standard-basis coefficient vector is
nonzero. -/
theorem dualCoeffVec_ne_zero {m : ℕ} {α : Dual ℤ (Fin m → ℤ)} (hα : α ≠ 0) :
    dualCoeffVec α ≠ 0 := by
  intro h
  apply hα
  refine LinearMap.ext fun x ↦ ?_
  have hx : x = ∑ r : Fin m, x r • Pi.single r (1 : ℤ) := by
    ext s; simp [Finset.sum_apply, Pi.single_apply]
  rw [hx, map_sum]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  have hr : α (Pi.single r 1) = 0 := congrFun h r
  rw [map_smul, hr, smul_zero]

private lemma exists_mkHyperplane_eq {m : ℕ} (H : IntegralHyperplane m) :
    ∃ (α : Dual ℤ (Fin m → ℤ)) (b : ℤ), H = mkHyperplane α b := by
  induction H using IntegralHyperplane.ind with
  | h α b => exact ⟨α, b, rfl⟩

private noncomputable def repPair {m : ℕ} (H : IntegralHyperplane m) :
    Dual ℤ (Fin m → ℤ) × ℤ :=
  let hex := exists_mkHyperplane_eq H
  (Classical.choose hex, Classical.choose (Classical.choose_spec hex))

private lemma mkHyperplane_repPair {m : ℕ} (H : IntegralHyperplane m) :
    mkHyperplane (repPair H).1 (repPair H).2 = H :=
  (Classical.choose_spec (Classical.choose_spec (exists_mkHyperplane_eq H))).symm

/-- Real affine hyperplane in `EuclideanSpace ℝ (Fin m)` associated with an integral hyperplane
having nonzero linear part. -/
noncomputable def toRealHyperplane {m : ℕ} (H : IntegralHyperplane m) (hH : H.IsNonzeroLinear) :
    AffineHyperplane ℝ (EuclideanSpace ℝ (Fin m)) :=
  mkOfIntEq
    (dualCoeffVec_ne_zero ((isNonzeroLinear_mkHyperplane _ _).mp
      ((mkHyperplane_repPair H).symm ▸ hH)))
    (repPair H).2

private lemma toRealHyperplane_congr {m : ℕ} {H₁ H₂ : IntegralHyperplane m}
    (h₁ : H₁.IsNonzeroLinear) (h₂ : H₂.IsNonzeroLinear) (heq : H₁ = H₂) :
    toRealHyperplane H₁ h₁ = toRealHyperplane H₂ h₂ := by
  subst heq; rfl

/-- Explicit formula for `toRealHyperplane` on a `mkHyperplane` representative. -/
theorem toRealHyperplane_mkHyperplane {m : ℕ} (α : Dual ℤ (Fin m → ℤ)) (b : ℤ)
    (hH : (mkHyperplane α b).IsNonzeroLinear) :
    toRealHyperplane (mkHyperplane α b) hH =
      mkOfIntEq (dualCoeffVec_ne_zero ((isNonzeroLinear_mkHyperplane α b).mp hH)) b := by
  have hEq := mkHyperplane_repPair (mkHyperplane α b)
  dsimp only [toRealHyperplane]
  refine AffineHyperplane.ext fun x ↦ ?_
  rw [mem_mkOfIntEq_iff, mem_mkOfIntEq_iff]
  rcases mkHyperplane_eq_iff.mp hEq with ⟨hα, hb⟩ | ⟨hα, hb⟩
  · rw [hα, hb]
  · rw [hα, hb]
    simp [dualCoeffVec, neg_mul, Finset.sum_neg_distrib, neg_inj]

/-- Membership criterion for `toRealHyperplane` on a `mkHyperplane` representative. -/
@[simp] theorem mem_toRealHyperplane_mkHyperplane {m : ℕ} (α : Dual ℤ (Fin m → ℤ)) (b : ℤ)
    (hH : (mkHyperplane α b).IsNonzeroLinear) (x : EuclideanSpace ℝ (Fin m)) :
    x ∈ toRealHyperplane (mkHyperplane α b) hH ↔
      ∑ r : Fin m, ((α (Pi.single r 1) : ℤ) : ℝ) * x r = (b : ℝ) := by
  rw [toRealHyperplane_mkHyperplane, mem_mkOfIntEq_iff]
  rfl

/-- Every `toRealHyperplane` constructed from `(α, b)` has `(dualCoeffVec α, b)` as an integer
defining equation. -/
theorem isIntDefiningEq_toRealHyperplane {m : ℕ} (α : Dual ℤ (Fin m → ℤ)) (b : ℤ)
    (hH : (mkHyperplane α b).IsNonzeroLinear) :
    IsIntDefiningEq (toRealHyperplane (mkHyperplane α b) hH) (dualCoeffVec α) b := by
  rw [toRealHyperplane_mkHyperplane]
  exact isIntDefiningEq_mkOfIntEq _ b

/-- Every `toRealHyperplane` is a rational affine hyperplane in `EuclideanSpace ℝ (Fin m)`. -/
theorem isRationalHyperplane_toRealHyperplane {m : ℕ} (H : IntegralHyperplane m)
    (hH : H.IsNonzeroLinear) : IsRationalHyperplane (toRealHyperplane H hH) := by
  induction H using IntegralHyperplane.ind with
  | h α b =>
    exact (isRationalHyperplane_def _).mpr ⟨dualCoeffVec α, b,
      isIntDefiningEq_toRealHyperplane α b hH⟩

/-- Rational points lie on `toRealHyperplane H hH` if and only if they lie on `H.ratHyperplane`. -/
theorem mem_toRealHyperplane_rat_iff {m : ℕ} {H : IntegralHyperplane m} (hH : H.IsNonzeroLinear)
    (x : Fin m → ℚ) :
    WithLp.toLp 2 (fun r ↦ (x r : ℝ)) ∈ toRealHyperplane H hH ↔ x ∈ H.ratHyperplane := by
  induction H using IntegralHyperplane.ind with
  | h α b =>
    rw [toRealHyperplane_mkHyperplane, mem_mkOfIntEq_iff, mem_ratHyperplane_mkHyperplane]
    have hsum : (∑ r : Fin m, (dualCoeffVec α r : ℝ) * (WithLp.toLp 2 (fun r ↦ (x r : ℝ))) r) =
        (((∑ r : Fin m, (α (Pi.single r 1) : ℚ) * x r : ℚ)) : ℝ) := by
      simp [dualCoeffVec]
    rw [hsum, show (b : ℝ) = ((b : ℚ) : ℝ) by norm_cast, Rat.cast_inj]

/-- Real affine hyperplane arrangement in `EuclideanSpace ℝ (Fin m)` obtained from an integral
arrangement `A` whose elements all have nonzero linear parts. -/
noncomputable def toRealArrangement {m : ℕ} (A : Finset (IntegralHyperplane m))
    (hA : ∀ H ∈ A, H.IsNonzeroLinear) :
    Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin m))) := by
  classical
  exact A.attach.image fun H ↦ toRealHyperplane H.1 (hA H.1 H.2)

/-- Membership criterion for `toRealArrangement`. -/
@[simp] theorem mem_toRealArrangement_iff {m : ℕ} {A : Finset (IntegralHyperplane m)}
    {hA : ∀ H ∈ A, H.IsNonzeroLinear}
    {K : AffineHyperplane ℝ (EuclideanSpace ℝ (Fin m))} :
    K ∈ toRealArrangement A hA ↔
      ∃ H, ∃ hH : H ∈ A, toRealHyperplane H (hA H hH) = K := by
  classical
  simp [toRealArrangement]

/-- Every arrangement produced by `toRealArrangement` is rational. -/
theorem isRationalArrangement_toRealArrangement {m : ℕ} (A : Finset (IntegralHyperplane m))
    (hA : ∀ H ∈ A, H.IsNonzeroLinear) : IsRationalArrangement (toRealArrangement A hA) := by
  rw [isRationalArrangement_def]
  intro K hK
  obtain ⟨H, hH, rfl⟩ := mem_toRealArrangement_iff.mp hK
  exact isRationalHyperplane_toRealHyperplane H (hA H hH)

private lemma erase_toRealArrangement {m : ℕ} [DecidableEq (IntegralHyperplane m)]
    [DecidableEq (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin m)))]
    {A : Finset (IntegralHyperplane m)} {hA : ∀ H ∈ A, H.IsNonzeroLinear}
    (hinj : ∀ {H₁} (h₁ : H₁ ∈ A) {H₂} (h₂ : H₂ ∈ A),
      toRealHyperplane H₁ (hA H₁ h₁) = toRealHyperplane H₂ (hA H₂ h₂) → H₁ = H₂)
    {H₀ : IntegralHyperplane m} (hH₀ : H₀ ∈ A) :
    (toRealArrangement A hA).erase (toRealHyperplane H₀ (hA H₀ hH₀)) =
      toRealArrangement (A.erase H₀) fun H hH ↦ hA H (Finset.erase_subset H₀ A hH) := by
  ext K
  simp only [Finset.mem_erase, mem_toRealArrangement_iff]
  constructor
  · rintro ⟨hne, H, hHA, rfl⟩
    have hHne : H ≠ H₀ := fun h ↦ hne (by subst h; rfl)
    exact ⟨H, ⟨hHne, hHA⟩, rfl⟩
  · rintro ⟨H, ⟨hHne, hHA⟩, rfl⟩
    exact ⟨fun heq ↦ hHne (hinj hHA hH₀ heq), H, hHA, rfl⟩

/-- Real Shi arrangement of type B in `EuclideanSpace ℝ (Fin m)`. -/
noncomputable def shiTypeBReal (m : ℕ) :
    Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin m))) :=
  toRealArrangement (shiTypeB m) fun _ hH ↦ isNonzeroLinear_of_mem_shiTypeB hH

/-- Real Shi arrangement of type C in `EuclideanSpace ℝ (Fin m)`. -/
noncomputable def shiTypeCReal (m : ℕ) :
    Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin m))) :=
  toRealArrangement (shiTypeC m) fun _ hH ↦ isNonzeroLinear_of_mem_shiTypeC hH

/-- Membership criterion for `shiTypeBReal m`. -/
@[simp] theorem mem_shiTypeBReal_iff {m : ℕ}
    {K : AffineHyperplane ℝ (EuclideanSpace ℝ (Fin m))} :
    K ∈ shiTypeBReal m ↔
      ∃ H, ∃ hH : H ∈ shiTypeB m,
        toRealHyperplane H (isNonzeroLinear_of_mem_shiTypeB hH) = K := by
  rw [shiTypeBReal, mem_toRealArrangement_iff]

/-- Membership criterion for `shiTypeCReal m`. -/
@[simp] theorem mem_shiTypeCReal_iff {m : ℕ}
    {K : AffineHyperplane ℝ (EuclideanSpace ℝ (Fin m))} :
    K ∈ shiTypeCReal m ↔
      ∃ H, ∃ hH : H ∈ shiTypeC m,
        toRealHyperplane H (isNonzeroLinear_of_mem_shiTypeC hH) = K := by
  rw [shiTypeCReal, mem_toRealArrangement_iff]

/-- `shiTypeBReal m` is a rational affine hyperplane arrangement. -/
theorem isRationalArrangement_shiTypeBReal (m : ℕ) : IsRationalArrangement (shiTypeBReal m) :=
  isRationalArrangement_toRealArrangement _ _

/-- `shiTypeCReal m` is a rational affine hyperplane arrangement. -/
theorem isRationalArrangement_shiTypeCReal (m : ℕ) : IsRationalArrangement (shiTypeCReal m) :=
  isRationalArrangement_toRealArrangement _ _

/-- `toRealHyperplane` is injective on `shiTypeB m`. -/
theorem toRealHyperplane_injOn_shiTypeB {m : ℕ} {H₁ H₂ : IntegralHyperplane m}
    (h₁ : H₁ ∈ shiTypeB m) (h₂ : H₂ ∈ shiTypeB m)
    (heq : toRealHyperplane H₁ (isNonzeroLinear_of_mem_shiTypeB h₁) =
      toRealHyperplane H₂ (isNonzeroLinear_of_mem_shiTypeB h₂)) : H₁ = H₂ := by
  by_contra hne
  refine not_ratHyperplane_subset_of_mem_shiTypeB h₁ h₂ (Ne.symm hne) fun x hx ↦ ?_
  rw [← mem_toRealHyperplane_rat_iff (isNonzeroLinear_of_mem_shiTypeB h₂), ← heq,
    mem_toRealHyperplane_rat_iff]
  exact hx

/-- `toRealHyperplane` is injective on `shiTypeC m`. -/
theorem toRealHyperplane_injOn_shiTypeC {m : ℕ} {H₁ H₂ : IntegralHyperplane m}
    (h₁ : H₁ ∈ shiTypeC m) (h₂ : H₂ ∈ shiTypeC m)
    (heq : toRealHyperplane H₁ (isNonzeroLinear_of_mem_shiTypeC h₁) =
      toRealHyperplane H₂ (isNonzeroLinear_of_mem_shiTypeC h₂)) : H₁ = H₂ := by
  by_contra hne
  refine not_ratHyperplane_subset_of_mem_shiTypeC h₁ h₂ (Ne.symm hne) fun x hx ↦ ?_
  rw [← mem_toRealHyperplane_rat_iff (isNonzeroLinear_of_mem_shiTypeC h₂), ← heq,
    mem_toRealHyperplane_rat_iff]
  exact hx

/-! ### 2. Modulo-`p` bridge for odd primes -/

private def HasGcdDvdTwo {m : ℕ} (H : IntegralHyperplane m) : Prop :=
  ∃ (α : Dual ℤ (Fin m → ℤ)) (b : ℤ),
    H = mkHyperplane α b ∧ α ≠ 0 ∧ intEqGcd (dualCoeffVec α) b ∣ 2

private lemma intEqGcd_dvd_natAbs {m : ℕ} (a : Fin m → ℤ) (b : ℤ) (i : Fin m) :
    intEqGcd a b ∣ (a i).natAbs := by
  rw [intEqGcd_def]
  exact Nat.dvd_trans (Nat.gcd_dvd_right _ _)
    (Finset.gcd_dvd (f := fun r ↦ (a r).natAbs) (Finset.mem_univ i))

private lemma hasGcdDvdTwo_of_mk {m : ℕ} {H : IntegralHyperplane m}
    (α : Dual ℤ (Fin m → ℤ)) (b : ℤ) (hEq : H = mkHyperplane α b)
    (hlin : H.IsNonzeroLinear) (i : Fin m) (hdvd : (dualCoeffVec α i).natAbs ∣ 2) :
    HasGcdDvdTwo H :=
  ⟨α, b, hEq, (isNonzeroLinear_mkHyperplane α b).mp (hEq ▸ hlin),
    Nat.dvd_trans (intEqGcd_dvd_natAbs (dualCoeffVec α) b i) hdvd⟩

private lemma hasGcdDvdTwo_of_mem_shiTypeD {m : ℕ} {H : IntegralHyperplane m}
    (hH : H ∈ shiTypeD m) : HasGcdDvdTwo H := by
  obtain ⟨i, j, hij, rfl | rfl | rfl | rfl⟩ := mem_shiTypeD_iff.mp hH
  · exact hasGcdDvdTwo_of_mk _ 0 (diffHyp_def i j 0) (isNonzeroLinear_diffHyp hij.ne 0) i
      (by simp [dualCoeffVec, Pi.single_eq_same, Pi.single_eq_of_ne hij.ne'])
  · exact hasGcdDvdTwo_of_mk _ 1 (diffHyp_def i j 1) (isNonzeroLinear_diffHyp hij.ne 1) i
      (by simp [dualCoeffVec, Pi.single_eq_same, Pi.single_eq_of_ne hij.ne'])
  · exact hasGcdDvdTwo_of_mk _ 0 (sumHyp_def i j 0) (isNonzeroLinear_sumHyp i j 0) i
      (by simp [dualCoeffVec, Pi.single_eq_same, Pi.single_eq_of_ne hij.ne'])
  · exact hasGcdDvdTwo_of_mk _ 1 (sumHyp_def i j 1) (isNonzeroLinear_sumHyp i j 1) i
      (by simp [dualCoeffVec, Pi.single_eq_same, Pi.single_eq_of_ne hij.ne'])

private lemma hasGcdDvdTwo_of_mem_shiTypeB {m : ℕ} {H : IntegralHyperplane m}
    (hH : H ∈ shiTypeB m) : HasGcdDvdTwo H := by
  rcases mem_shiTypeB_iff.mp hH with ⟨i, rfl | rfl⟩ | hD
  · exact hasGcdDvdTwo_of_mk _ 0 (coordHyp_def i 0) (isNonzeroLinear_coordHyp i 0) i
      (by simp [dualCoeffVec, Pi.single_eq_same])
  · exact hasGcdDvdTwo_of_mk _ 1 (coordHyp_def i 1) (isNonzeroLinear_coordHyp i 1) i
      (by simp [dualCoeffVec, Pi.single_eq_same])
  · exact hasGcdDvdTwo_of_mem_shiTypeD hD

private lemma hasGcdDvdTwo_of_mem_shiTypeC {m : ℕ} {H : IntegralHyperplane m}
    (hH : H ∈ shiTypeC m) : HasGcdDvdTwo H := by
  rcases mem_shiTypeC_iff.mp hH with ⟨i, rfl | rfl⟩ | hD
  · exact hasGcdDvdTwo_of_mk _ 0 (doubleCoordHyp_def i 0)
      (isNonzeroLinear_doubleCoordHyp i 0) i (by simp [dualCoeffVec, Pi.single_eq_same])
  · exact hasGcdDvdTwo_of_mk _ 1 (doubleCoordHyp_def i 1)
      (isNonzeroLinear_doubleCoordHyp i 1) i (by simp [dualCoeffVec, Pi.single_eq_same])
  · exact hasGcdDvdTwo_of_mem_shiTypeD hD

private lemma modHyperplane_toRealHyperplane_eq {m p : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    {H : IntegralHyperplane m} (hH : H.IsNonzeroLinear) (hGcd : HasGcdDvdTwo H) :
    modHyperplane (ZMod p) (toRealHyperplane H hH) = modHyperplaneSet H p := by
  obtain ⟨α, b, rfl, _, hdvd⟩ := hGcd
  have hunit : IsUnit ((intEqGcd (dualCoeffVec α) b : ℕ) : ZMod p) := by
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
    · rw [h1, Nat.cast_one]; exact isUnit_one
    · rw [h2, Nat.cast_ofNat]
      have h2ne : ((2 : ℕ) : ZMod p) ≠ 0 := by
        have hnd : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
        intro h0
        exact hnd ((CharP.cast_eq_zero_iff (ZMod p) p 2).mp h0)
      exact isUnit_iff_ne_zero.mpr h2ne
  ext x
  rw [mem_modHyperplane_of_isIntDefiningEq_of_isUnit (ZMod p)
    (isIntDefiningEq_toRealHyperplane α b hH) hunit, mem_modHyperplaneSet_mkHyperplane]
  simp only [dualCoeffVec]

private lemma modComplement_toRealArrangement_eq {m p : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    (A : Finset (IntegralHyperplane m)) (hA : ∀ H ∈ A, H.IsNonzeroLinear)
    (hGcd : ∀ H ∈ A, HasGcdDvdTwo H) :
    modComplement (ZMod p) (toRealArrangement A hA) = modComplementSet A p := by
  ext x
  simp only [mem_modComplement_iff, mem_toRealArrangement_iff, mem_modComplementSet_iff]
  constructor
  · intro hx H hHA hmem
    refine hx _ ⟨H, hHA, rfl⟩ ?_
    rwa [modHyperplane_toRealHyperplane_eq hp (hA H hHA) (hGcd H hHA)]
  · rintro hx K ⟨H, hHA, rfl⟩ hmem
    rw [modHyperplane_toRealHyperplane_eq hp (hA H hHA) (hGcd H hHA)] at hmem
    exact hx H hHA hmem

/-- Modulo an odd prime `p ≥ 3`, the mod-`p` complement of `shiTypeBReal m` coincides with
`modComplementSet (shiTypeB m) p`. -/
theorem modComplement_shiTypeBReal_eq {m p : ℕ} [Fact p.Prime] (hp : 3 ≤ p) :
    modComplement (ZMod p) (shiTypeBReal m) = modComplementSet (shiTypeB m) p := by
  rw [shiTypeBReal]
  exact modComplement_toRealArrangement_eq hp _
    (fun _ hH ↦ isNonzeroLinear_of_mem_shiTypeB hH)
    (fun _ hH ↦ hasGcdDvdTwo_of_mem_shiTypeB hH)

/-- Modulo an odd prime `p ≥ 3`, the mod-`p` complement of `shiTypeCReal m` coincides with
`modComplementSet (shiTypeC m) p`. -/
theorem modComplement_shiTypeCReal_eq {m p : ℕ} [Fact p.Prime] (hp : 3 ≤ p) :
    modComplement (ZMod p) (shiTypeCReal m) = modComplementSet (shiTypeC m) p := by
  rw [shiTypeCReal]
  exact modComplement_toRealArrangement_eq hp _
    (fun _ hH ↦ isNonzeroLinear_of_mem_shiTypeC hH)
    (fun _ hH ↦ hasGcdDvdTwo_of_mem_shiTypeC hH)

/-- Modulo an odd prime `p ≥ 3`, deleting `toRealHyperplane H₀ _` from `shiTypeBReal m` and
reducing modulo `p` yields `modComplementSet ((shiTypeB m).erase H₀) p`. -/
theorem modComplement_erase_shiTypeBReal_eq {m p : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    [DecidableEq (IntegralHyperplane m)]
    [DecidableEq (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin m)))]
    {H₀ : IntegralHyperplane m} (hH₀ : H₀ ∈ shiTypeB m) :
    modComplement (ZMod p)
        ((shiTypeBReal m).erase
          (toRealHyperplane H₀ (isNonzeroLinear_of_mem_shiTypeB hH₀))) =
      modComplementSet ((shiTypeB m).erase H₀) p := by
  rw [shiTypeBReal,
    erase_toRealArrangement (fun h₁ _ h₂ ↦ toRealHyperplane_injOn_shiTypeB h₁ h₂) hH₀]
  exact modComplement_toRealArrangement_eq hp _
    (fun H hH ↦ isNonzeroLinear_of_mem_shiTypeB (Finset.erase_subset H₀ (shiTypeB m) hH))
    (fun H hH ↦ hasGcdDvdTwo_of_mem_shiTypeB (Finset.erase_subset H₀ (shiTypeB m) hH))

/-- Modulo an odd prime `p ≥ 3`, deleting `toRealHyperplane H₀ _` from `shiTypeCReal m` and
reducing modulo `p` yields `modComplementSet ((shiTypeC m).erase H₀) p`. -/
theorem modComplement_erase_shiTypeCReal_eq {m p : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    [DecidableEq (IntegralHyperplane m)]
    [DecidableEq (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin m)))]
    {H₀ : IntegralHyperplane m} (hH₀ : H₀ ∈ shiTypeC m) :
    modComplement (ZMod p)
        ((shiTypeCReal m).erase
          (toRealHyperplane H₀ (isNonzeroLinear_of_mem_shiTypeC hH₀))) =
      modComplementSet ((shiTypeC m).erase H₀) p := by
  rw [shiTypeCReal,
    erase_toRealArrangement (fun h₁ _ h₂ ↦ toRealHyperplane_injOn_shiTypeC h₁ h₂) hH₀]
  exact modComplement_toRealArrangement_eq hp _
    (fun H hH ↦ isNonzeroLinear_of_mem_shiTypeC (Finset.erase_subset H₀ (shiTypeC m) hH))
    (fun H hH ↦ hasGcdDvdTwo_of_mem_shiTypeC (Finset.erase_subset H₀ (shiTypeC m) hH))

/-! ### 3. General poset structure and characteristic-polynomial invariance -/

section PosetLemmas

variable {K V P : Type*} [Field K] [AddCommGroup V] [Module K V] [AffineSpace V P]

private lemma affineHyperplane_eq_of_subset {H₁ H₂ : AffineHyperplane K P}
    (hsub : (H₁ : Set P) ⊆ (H₂ : Set P)) : H₁ = H₂ := by
  obtain ⟨p₀, hp₀⟩ := H₁.nonempty_set
  have hdir : H₁.direction ≤ H₂.direction := fun v hv ↦ by
    have hp : v +ᵥ p₀ ∈ H₁ := (H₁.toAffineSubspace.vadd_mem_iff_mem_direction v hp₀).mpr hv
    exact (H₂.toAffineSubspace.vadd_mem_iff_mem_direction v (hsub hp₀)).mp (hsub hp)
  have hdir_eq : H₁.direction = H₂.direction := by
    by_contra hne
    exact H₂.direction_ne_top (H₁.isCoatom_direction.2 _ (lt_of_le_of_ne hdir hne))
  exact Subtype.ext (AffineSubspace.ext_of_direction_eq hdir_eq ⟨p₀, hp₀, hsub hp₀⟩)

/-- Canonical element of `SetAffineFlat A` corresponding to a single hyperplane `H ∈ A`. -/
def SetAffineFlat.ofHyperplane (A : Finset (AffineHyperplane K P))
    {H : AffineHyperplane K P} (hH : H ∈ A) : SetAffineFlat A :=
  ⟨OrderDual.toDual (H : Set P), mem_setAffineFlatFinset_iff.mpr
    ⟨H.nonempty_set, {H}, Finset.singleton_subset_iff.mpr hH, by simp⟩⟩

/-- Underlying point set of `SetAffineFlat.ofHyperplane A hH`. -/
@[simp] theorem SetAffineFlat.set_ofHyperplane (A : Finset (AffineHyperplane K P))
    {H : AffineHyperplane K P} (hH : H ∈ A) :
    (SetAffineFlat.ofHyperplane A hH).set = (H : Set P) := by rfl

private lemma ofHyperplane_ne_bot (A : Finset (AffineHyperplane K P))
    {H : AffineHyperplane K P} (hH : H ∈ A) :
    SetAffineFlat.ofHyperplane A hH ≠ ⊥ := by
  intro heq
  have hset : (H : Set P) = Set.univ := congrArg SetAffineFlat.set heq
  obtain ⟨p₀, hp₀⟩ := H.nonempty_set
  apply H.direction_ne_top
  rw [eq_top_iff]
  intro v _
  have hv : v +ᵥ p₀ ∈ (H : Set P) := by rw [hset]; exact Set.mem_univ _
  exact (H.toAffineSubspace.vadd_mem_iff_mem_direction v hp₀).mp hv

/-- Characterization of the atoms of `SetAffineFlat A`: they are precisely the hyperplanes
`SetAffineFlat.ofHyperplane A hH` for `H ∈ A`. -/
theorem isAtom_setAffineFlat_iff {A : Finset (AffineHyperplane K P)} {X : SetAffineFlat A} :
    IsAtom X ↔ ∃ H, ∃ hH : H ∈ A, X = SetAffineFlat.ofHyperplane A hH := by
  rw [IsAtom]
  constructor
  · intro ⟨hne_bot, hmin⟩
    obtain ⟨_, S, hSA, hSX⟩ := mem_setAffineFlatFinset_iff.mp X.2
    rw [← SetAffineFlat.set_def] at hSX
    have hSne : S.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      rintro rfl
      apply hne_bot
      refine SetAffineFlat.ext ?_
      rw [SetAffineFlat.set_bot, ← hSX]
      simp
    obtain ⟨H, hHS⟩ := hSne
    have hle : SetAffineFlat.ofHyperplane A (hSA hHS) ≤ X := by
      rw [SetAffineFlat.le_iff, SetAffineFlat.set_ofHyperplane, ← hSX]
      exact Set.iInter₂_subset H hHS
    refine ⟨H, hSA hHS, ?_⟩
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact absurd (hmin _ hlt) (ofHyperplane_ne_bot A (hSA hHS))
    · exact heq.symm
  · rintro ⟨H, hH, rfl⟩
    refine ⟨ofHyperplane_ne_bot A hH, fun Y hYX ↦ ?_⟩
    obtain ⟨_, S, _, hSY⟩ := mem_setAffineFlatFinset_iff.mp Y.2
    rw [← SetAffineFlat.set_def] at hSY
    by_cases hS : S = ∅
    · subst hS
      refine SetAffineFlat.ext ?_
      rw [SetAffineFlat.set_bot, ← hSY]
      simp
    · obtain ⟨G, hGS⟩ := Finset.nonempty_iff_ne_empty.mpr hS
      have hsub_HY : (H : Set P) ⊂ Y.set := SetAffineFlat.lt_iff.mp hYX
      have hsub_YG : Y.set ⊆ (G : Set P) := by rw [← hSY]; exact Set.iInter₂_subset G hGS
      have hHG : H = G := affineHyperplane_eq_of_subset (hsub_HY.subset.trans hsub_YG)
      subst hHG
      exact absurd (lt_of_lt_of_le hsub_HY hsub_YG) (lt_irrefl _)

/-- Canonical order isomorphism
`SetAffineFlat (restrictAffine A H₀) ≃o Set.Ici (ofHyperplane A hH₀)`
identifying the intersection poset of a restriction with the upper interval above `H₀`. -/
noncomputable def setAffineFlatOrderIsoRestrict
    {A : Finset (AffineHyperplane K P)} {H₀ : AffineHyperplane K P} (hH₀ : H₀ ∈ A) :
    SetAffineFlat (restrictAffine A H₀) ≃o Set.Ici (SetAffineFlat.ofHyperplane A hH₀) where
  toFun Z := ⟨⟨OrderDual.toDual (Subtype.val '' Z.set), by
    classical
    obtain ⟨hne, T, hTA, hTZ⟩ := mem_setAffineFlatFinset_iff.mp Z.2
    rw [← SetAffineFlat.set_def] at hTZ
    let S : Finset (AffineHyperplane K P) := insert H₀ ((A.erase H₀).filter fun H ↦
      ∃ (hne' : H ≠ H₀) (hinter : ((H₀ : Set P) ∩ (H : Set P)).Nonempty),
        restrictHyperplane hne' hinter ∈ T)
    refine mem_setAffineFlatFinset_iff.mpr ⟨hne.image _, S, Finset.insert_subset hH₀
      ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _)), ?_⟩
    ext p
    rw [Set.mem_iInter₂]
    constructor
    · intro hp
      have hp₀ : p ∈ H₀ := hp H₀ (Finset.mem_insert_self H₀ _)
      refine ⟨⟨p, hp₀⟩, ?_, rfl⟩
      rw [← hTZ, Set.mem_iInter₂]
      intro K' hK'
      obtain ⟨H, hHA, hne', hinter, hEq⟩ := mem_restrictAffine_iff.mp (hTA hK')
      rw [← hEq, SetLike.mem_coe, mem_restrictHyperplane_iff]
      refine hp H (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ?_))
      exact ⟨Finset.mem_erase.mpr ⟨hne', hHA⟩, hne', hinter, hEq ▸ hK'⟩
    · rintro ⟨⟨p, hp₀⟩, hpZ, rfl⟩ H hHS
      rcases Finset.mem_insert.mp hHS with rfl | hHfilt
      · exact hp₀
      · obtain ⟨_, hne', hinter, hK'⟩ := Finset.mem_filter.mp hHfilt
        rw [← hTZ, Set.mem_iInter₂] at hpZ
        exact (mem_restrictHyperplane_iff hne' hinter).mp (SetLike.mem_coe.mp (hpZ _ hK'))⟩,
    Set.mem_Ici.mpr (show Subtype.val '' Z.set ⊆ (H₀ : Set P) from by
      rintro p ⟨x, _, rfl⟩
      exact x.2)⟩
  invFun Y := ⟨OrderDual.toDual (Subtype.val ⁻¹' Y.1.set), by
    classical
    have hYsub : Y.1.set ⊆ (H₀ : Set P) := by
      have := Y.2
      rwa [Set.mem_Ici, SetAffineFlat.le_iff, SetAffineFlat.set_ofHyperplane] at this
    obtain ⟨p₀, hp₀⟩ := Y.1.set_nonempty
    obtain ⟨_, S, hSA, hSY⟩ := mem_setAffineFlatFinset_iff.mp Y.1.2
    rw [← SetAffineFlat.set_def] at hSY
    have hp₀S : ∀ H ∈ S, p₀ ∈ (H : Set P) := fun H hHS ↦
      Set.mem_iInter₂.mp (hSY ▸ hp₀) H hHS
    let T : Finset (AffineHyperplane K ↥H₀) := (S.erase H₀).attach.image fun x ↦
      restrictHyperplane (Finset.ne_of_mem_erase x.2)
        ⟨p₀, hYsub hp₀, hp₀S x.1 (Finset.erase_subset H₀ S x.2)⟩
    refine mem_setAffineFlatFinset_iff.mpr ⟨⟨⟨p₀, hYsub hp₀⟩, hp₀⟩, T, fun K' hK' ↦ ?_, ?_⟩
    · obtain ⟨⟨H, hHS⟩, _, rfl⟩ := Finset.mem_image.mp hK'
      exact mem_restrictAffine_iff.mpr
        ⟨H, hSA (Finset.erase_subset H₀ S hHS), Finset.ne_of_mem_erase hHS, _, rfl⟩
    · ext q
      rw [Set.mem_iInter₂]
      change (∀ K' ∈ T, q ∈ K') ↔ (q : P) ∈ Y.1.set
      simp only [T, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      rw [← hSY, Set.mem_iInter₂]
      constructor
      · intro h H hHS
        by_cases hHH₀ : H = H₀
        · subst hHH₀; exact q.2
        · exact (mem_restrictHyperplane_iff _ _).mp
            (h _ ⟨H, Finset.mem_erase.mpr ⟨hHH₀, hHS⟩, rfl⟩)
      · rintro h K' ⟨H, hHS, rfl⟩
        exact (mem_restrictHyperplane_iff _ _).mpr
          (h H (Finset.erase_subset H₀ S hHS))⟩
  left_inv Z := SetAffineFlat.ext (Set.preimage_image_eq Z.set Subtype.val_injective)
  right_inv Y := Subtype.ext (SetAffineFlat.ext (by
    have hYsub : Y.1.set ⊆ (H₀ : Set P) := by
      have := Y.2
      rwa [Set.mem_Ici, SetAffineFlat.le_iff, SetAffineFlat.set_ofHyperplane] at this
    exact Set.image_preimage_eq_iff.mpr (by simpa [Subtype.range_coe_subtype])))
  map_rel_iff' := fun {Z₁ Z₂} ↦ by
    change Subtype.val '' Z₂.set ⊆ Subtype.val '' Z₁.set ↔ Z₂.set ⊆ Z₁.set
    exact Set.image_subset_image_iff Subtype.val_injective

private def setAffineFlatToSubspace {A : Finset (AffineHyperplane K P)}
    (X : SetAffineFlat A) : AffineSubspace K P where
  carrier := X.set
  smul_vsub_vadd_mem' c p₁ p₂ p₃ hp₁ hp₂ hp₃ := by
    obtain ⟨_, S, _, hSX⟩ := mem_setAffineFlatFinset_iff.mp X.2
    rw [← SetAffineFlat.set_def] at hSX
    rw [← hSX, Set.mem_iInter₂] at hp₁ hp₂ hp₃ ⊢
    intro H hHS
    exact H.toAffineSubspace.smul_vsub_vadd_mem c (hp₁ H hHS) (hp₂ H hHS) (hp₃ H hHS)

private lemma setAffineFlatDim_eq_finrank_direction {A : Finset (AffineHyperplane K P)}
    (X : SetAffineFlat A) :
    setAffineFlatDim X = finrank K (setAffineFlatToSubspace X).direction := by
  rw [setAffineFlatDim_def, AffineSubspace.direction_eq_vectorSpan]
  rfl

private lemma setAffineFlatDim_covBy [Module.Finite K V]
    {A : Finset (AffineHyperplane K P)} {X' X : SetAffineFlat A} (hcov : X' ⋖ X) :
    setAffineFlatDim X' = setAffineFlatDim X + 1 := by
  classical
  have hsub : X.set ⊂ X'.set := SetAffineFlat.lt_iff.mp hcov.lt
  obtain ⟨_, S, hSA, hSX⟩ := mem_setAffineFlatFinset_iff.mp X.2
  rw [← SetAffineFlat.set_def] at hSX
  have hex : ∃ H ∈ S, ¬ (X'.set ⊆ (H : Set P)) := by
    by_contra hall
    push Not at hall
    have hsub' : X'.set ⊆ X.set := by
      rw [← hSX, Set.subset_iInter₂_iff]
      exact hall
    exact hsub.not_subset hsub'
  obtain ⟨H, hHS, hnotSub⟩ := hex
  obtain ⟨_, S', hS'A, hS'X⟩ := mem_setAffineFlatFinset_iff.mp X'.2
  rw [← SetAffineFlat.set_def] at hS'X
  have hXsubH : X.set ⊆ (H : Set P) := by rw [← hSX]; exact Set.iInter₂_subset H hHS
  have hZne : (X'.set ∩ (H : Set P)).Nonempty :=
    X.set_nonempty.mono (Set.subset_inter hsub.subset hXsubH)
  let Z : SetAffineFlat A := ⟨OrderDual.toDual (X'.set ∩ (H : Set P)),
    mem_setAffineFlatFinset_iff.mpr ⟨hZne, insert H S',
      Finset.insert_subset (hSA hHS) hS'A, by ext p; simp [hS'X, and_comm]⟩⟩
  have hX'Z : X' < Z := by
    rw [SetAffineFlat.lt_iff]
    refine ssubset_iff_subset_ne.mpr ⟨Set.inter_subset_left, fun heq ↦ hnotSub ?_⟩
    intro p hp
    have hpZ : p ∈ Z.set := heq.symm ▸ hp
    exact hpZ.2
  have hZX : Z ≤ X := SetAffineFlat.le_iff.mpr (Set.subset_inter hsub.subset hXsubH)
  have hZXeq : Z = X := by
    rcases lt_or_eq_of_le hZX with hlt | heq
    · exact absurd hlt (hcov.2 hX'Z)
    · exact heq
  have hXinter : X.set = X'.set ∩ (H : Set P) := congrArg SetAffineFlat.set hZXeq.symm
  obtain ⟨p₀, hp₀⟩ := X.set_nonempty
  have hp₀' : p₀ ∈ X'.set := hsub.subset hp₀
  have hp₀H : p₀ ∈ H.toAffineSubspace := H.mem_toAffineSubspace.mpr (hXsubH hp₀)
  let W' : Submodule K V := (setAffineFlatToSubspace X').direction
  let W : Submodule K V := (setAffineFlatToSubspace X).direction
  have hW_eq : W = W' ⊓ H.direction := by
    ext v
    change v ∈ (setAffineFlatToSubspace X).direction ↔
      v ∈ (setAffineFlatToSubspace X').direction ∧ v ∈ H.toAffineSubspace.direction
    rw [← (setAffineFlatToSubspace X).vadd_mem_iff_mem_direction v hp₀,
      ← (setAffineFlatToSubspace X').vadd_mem_iff_mem_direction v hp₀',
      ← H.toAffineSubspace.vadd_mem_iff_mem_direction v hp₀H, H.mem_toAffineSubspace]
    change v +ᵥ p₀ ∈ X.set ↔ v +ᵥ p₀ ∈ X'.set ∧ v +ᵥ p₀ ∈ (H : Set P)
    rw [hXinter, Set.mem_inter_iff]
  have hnotle : ¬ W' ≤ H.direction := fun hle ↦ hnotSub fun q hq ↦ by
    have hqv : q -ᵥ p₀ ∈ W' :=
      (setAffineFlatToSubspace X').vsub_mem_direction hq hp₀'
    have hqH := hle hqv
    simpa using H.mem_toAffineSubspace.mp
      ((H.toAffineSubspace.vadd_mem_iff_mem_direction (q -ᵥ p₀) hp₀H).mpr hqH)
  have hsup : W' ⊔ H.direction = ⊤ := H.isCoatom_direction.2 _ (right_lt_sup.mpr hnotle)
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq W' H.direction
  rw [hsup, ← hW_eq, finrank_top] at hadd
  have hHdim := H.finrank_direction_add_one
  rw [setAffineFlatDim_eq_finrank_direction X', setAffineFlatDim_eq_finrank_direction X]
  change finrank K W' = finrank K W + 1
  omega

private lemma setAffineFlatDim_bot (A : Finset (AffineHyperplane K P)) :
    setAffineFlatDim (⊥ : SetAffineFlat A) = finrank K V := by
  rw [setAffineFlatDim_eq_finrank_direction]
  have htop : (setAffineFlatToSubspace (⊥ : SetAffineFlat A)).direction = ⊤ := by
    obtain ⟨p₀⟩ := (inferInstance : Nonempty P)
    have hp₀ : p₀ ∈ setAffineFlatToSubspace (⊥ : SetAffineFlat A) := Set.mem_univ p₀
    rw [eq_top_iff]
    intro v _
    rw [← (setAffineFlatToSubspace (⊥ : SetAffineFlat A)).vadd_mem_iff_mem_direction v hp₀]
    exact Set.mem_univ _
  rw [htop, finrank_top]

private lemma setAffineFlatDim_le [Module.Finite K V] {A : Finset (AffineHyperplane K P)}
    (X : SetAffineFlat A) : setAffineFlatDim X ≤ finrank K V := by
  rw [setAffineFlatDim_eq_finrank_direction]
  exact Submodule.finrank_le _

private lemma exists_covBy_of_ne_bot {α : Type*} [PartialOrder α] [OrderBot α]
    [LocallyFiniteOrder α] {x : α} (hx : x ≠ ⊥) : ∃ y : α, y ⋖ x := by
  classical
  have hne : (Finset.Iio x).Nonempty := ⟨⊥, Finset.mem_Iio.mpr (bot_lt_iff_ne_bot.mpr hx)⟩
  obtain ⟨y, hyIio, hmax⟩ :=
    Finset.exists_max_image (Finset.Iio x) (fun z ↦ (Finset.Iic z).card) hne
  refine ⟨y, Finset.mem_Iio.mp hyIio, fun z hyz hzx ↦ ?_⟩
  have hzIio : z ∈ Finset.Iio x := Finset.mem_Iio.mpr hzx
  have hss : Finset.Iic y ⊂ Finset.Iic z := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨fun w hw ↦ Finset.mem_Iic.mpr
      ((Finset.mem_Iic.mp hw).trans hyz.le), fun heq ↦ ?_⟩
    have hzmem : z ∈ Finset.Iic y := heq ▸ Finset.mem_Iic.mpr le_rfl
    exact not_le_of_gt hyz (Finset.mem_Iic.mp hzmem)
  exact not_lt_of_ge (hmax z hzIio) (Finset.card_lt_card hss)

private lemma mu_congr_orderIso' {α β : Type*} [PartialOrder α] [LocallyFiniteOrder α]
    [DecidableEq α] [PartialOrder β] [LocallyFiniteOrder β] [DecidableEq β]
    (e : α ≃o β) (x y : α) :
    (IncidenceAlgebra.mu ℤ : IncidenceAlgebra ℤ β) (e x) (e y) =
      (IncidenceAlgebra.mu ℤ : IncidenceAlgebra ℤ α) x y := by
  induction hn : (Finset.Icc x y).card using Nat.strong_induction_on generalizing y with
  | _ n ih =>
    by_cases hxy : x = y
    · subst hxy; simp
    · rw [IncidenceAlgebra.mu_eq_neg_sum_Ico_of_ne (fun h ↦ hxy (e.injective h)),
        IncidenceAlgebra.mu_eq_neg_sum_Ico_of_ne hxy]
      have hmap : (Finset.Ico x y).map e.toEquiv.toEmbedding = Finset.Ico (e x) (e y) := by
        ext b
        simp only [Finset.mem_map, Finset.mem_Ico, Equiv.coe_toEmbedding, OrderIso.coe_toEquiv]
        exact ⟨fun ⟨a, ⟨h1, h2⟩, hab⟩ ↦ hab ▸ ⟨e.map_rel_iff.mpr h1, e.lt_iff_lt.mpr h2⟩,
          fun ⟨h1, h2⟩ ↦ ⟨e.symm b, ⟨e.map_rel_iff.mp (by simpa using h1),
            e.lt_iff_lt.mp (by simpa using h2)⟩, e.apply_symm_apply b⟩⟩
      rw [← hmap, Finset.sum_map]
      congr 1
      refine Finset.sum_congr rfl fun z hz ↦ ?_
      obtain ⟨hxz, hzy⟩ := Finset.mem_Ico.mp hz
      exact ih _ (hn ▸ Finset.card_lt_card
        (Finset.Icc_ssubset_Icc_right (hxz.trans hzy.le) le_rfl hzy)) z rfl

end PosetLemmas

/-- If two finite affine hyperplane arrangements have equal ambient dimension and order-isomorphic
intersection posets `SetAffineFlat A₁ ≃o SetAffineFlat A₂`, then they have the same characteristic
polynomial `charPolySet`. -/
theorem charPolySet_eq_of_setAffineFlat_orderIso
    {K₁ V₁ P₁ K₂ V₂ P₂ : Type*} [Field K₁] [AddCommGroup V₁] [Module K₁ V₁]
    [Module.Finite K₁ V₁] [AffineSpace V₁ P₁]
    [Field K₂] [AddCommGroup V₂] [Module K₂ V₂] [Module.Finite K₂ V₂]
    [AffineSpace V₂ P₂]
    {A₁ : Finset (AffineHyperplane K₁ P₁)} {A₂ : Finset (AffineHyperplane K₂ P₂)}
    (hdim : finrank K₁ V₁ = finrank K₂ V₂)
    (e : SetAffineFlat A₁ ≃o SetAffineFlat A₂) :
    charPolySet A₁ = charPolySet A₂ := by
  have hedim : ∀ X : SetAffineFlat A₁, setAffineFlatDim (e X) = setAffineFlatDim X := by
    intro X
    induction hc : finrank K₁ V₁ - setAffineFlatDim X using Nat.strong_induction_on
        generalizing X with
    | _ c ih =>
      by_cases hbot : X = ⊥
      · subst hbot
        rw [e.map_bot, setAffineFlatDim_bot, setAffineFlatDim_bot, hdim]
      · obtain ⟨X', hcov⟩ := exists_covBy_of_ne_bot hbot
        have hdimX' : setAffineFlatDim X' = setAffineFlatDim X + 1 := setAffineFlatDim_covBy hcov
        have hleX' : setAffineFlatDim X' ≤ finrank K₁ V₁ := setAffineFlatDim_le X'
        have hlt : finrank K₁ V₁ - setAffineFlatDim X' < c := by omega
        have ihX' := ih _ hlt X' rfl
        have hcovE : e X' ⋖ e X := by
          refine ⟨e.lt_iff_lt.mpr hcov.lt, fun z hz1 hz2 ↦ ?_⟩
          have hz1' : X' < e.symm z := e.lt_iff_lt.mp (by rw [e.apply_symm_apply]; exact hz1)
          have hz2' : e.symm z < X := e.lt_iff_lt.mp (by rw [e.apply_symm_apply]; exact hz2)
          exact hcov.2 hz1' hz2'
        have hdimEX' : setAffineFlatDim (e X') = setAffineFlatDim (e X) + 1 :=
          setAffineFlatDim_covBy hcovE
        omega
  rw [charPolySet_def, charPolySet_def]
  refine Fintype.sum_equiv e.toEquiv _ _ fun X ↦ ?_
  have hmu : setAffineMobius A₂ ⊥ (e X) = setAffineMobius A₁ ⊥ X := by
    classical
    rw [← e.map_bot, setAffineMobius_def, setAffineMobius_def]
    exact mu_congr_orderIso' e ⊥ X
  change C (setAffineMobius A₁ ⊥ X) * Polynomial.X ^ setAffineFlatDim X =
    C (setAffineMobius A₂ ⊥ (e X)) * Polynomial.X ^ setAffineFlatDim (e X)
  rw [hmu, hedim X]

/-! ### 4. Sharpness witness for `m = 1` -/

/-- Sharpness witness for `m = 1`: the intersection posets of the type B and type C Shi
arrangements in `ℝ¹` are isomorphic, induced by scaling by `1 / 2`. -/
theorem nonempty_orderIso_setAffineFlat_shiTypeB_shiTypeC_one :
    Nonempty (SetAffineFlat (shiTypeBReal 1) ≃o SetAffineFlat (shiTypeCReal 1)) := by
  classical
  let L : EuclideanSpace ℝ (Fin 1) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 1) :=
    { toFun := fun x ↦ (1 / 2 : ℝ) • x
      invFun := fun x ↦ (2 : ℝ) • x
      map_add' := fun x y ↦ smul_add _ x y
      map_smul' := fun r x ↦ smul_comm (1 / 2 : ℝ) r x
      left_inv := fun x ↦ by dsimp only; rw [smul_smul]; norm_num
      right_inv := fun x ↦ by dsimp only; rw [smul_smul]; norm_num }
  let e : EuclideanSpace ℝ (Fin 1) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 1) := L.toAffineEquiv
  have hD : shiTypeD 1 = ∅ := by
    ext H
    simp only [mem_shiTypeD_iff, Finset.notMem_empty, iff_false, not_exists, not_and]
    intro i j hij
    exact absurd hij (not_lt.mpr (le_of_eq (Subsingleton.elim j i)))
  have hmap_single : ∀ c : ℤ,
      (toRealHyperplane (coordHyp (0 : Fin 1) c)
          (isNonzeroLinear_coordHyp 0 c)).map e =
        toRealHyperplane (doubleCoordHyp (0 : Fin 1) c)
          (isNonzeroLinear_doubleCoordHyp 0 c) := by
    intro c
    refine AffineHyperplane.ext fun p ↦ ?_
    rw [AffineHyperplane.mem_map_iff]
    have hc1 : toRealHyperplane (coordHyp (0 : Fin 1) c) (isNonzeroLinear_coordHyp 0 c) =
        toRealHyperplane
          (mkHyperplane (LinearMap.proj (R := ℤ) (φ := fun _ : Fin 1 ↦ ℤ) 0) c)
          (coordHyp_def (0 : Fin 1) c ▸ isNonzeroLinear_coordHyp 0 c) :=
      toRealHyperplane_congr _ _ (coordHyp_def (0 : Fin 1) c)
    have hc2 : toRealHyperplane (doubleCoordHyp (0 : Fin 1) c)
          (isNonzeroLinear_doubleCoordHyp 0 c) =
        toRealHyperplane
          (mkHyperplane (2 • LinearMap.proj (R := ℤ) (φ := fun _ : Fin 1 ↦ ℤ) 0) c)
          (doubleCoordHyp_def (0 : Fin 1) c ▸ isNonzeroLinear_doubleCoordHyp 0 c) :=
      toRealHyperplane_congr _ _ (doubleCoordHyp_def (0 : Fin 1) c)
    change e.symm p ∈ toRealHyperplane (coordHyp 0 c) _ ↔
      p ∈ toRealHyperplane (doubleCoordHyp 0 c) _
    rw [hc1, hc2, mem_toRealHyperplane_mkHyperplane, mem_toRealHyperplane_mkHyperplane]
    have hsymm : ∀ r : Fin 1, (e.symm p) r = 2 * p r := fun r ↦ rfl
    simp [hsymm, Pi.single_eq_same]
  have hmap_arr : mapAffine e (shiTypeBReal 1) = shiTypeCReal 1 := by
    ext K
    simp only [mem_mapAffine_iff_exists, shiTypeBReal, shiTypeCReal,
      mem_toRealArrangement_iff, mem_shiTypeB_iff, mem_shiTypeC_iff, hD,
      Finset.notMem_empty, or_false]
    constructor
    · rintro ⟨_, ⟨H, ⟨i, rfl | rfl⟩, rfl⟩, rfl⟩
      · obtain rfl : i = 0 := Subsingleton.elim i 0
        exact ⟨doubleCoordHyp 0 0, ⟨0, Or.inl rfl⟩, (hmap_single 0).symm⟩
      · obtain rfl : i = 0 := Subsingleton.elim i 0
        exact ⟨doubleCoordHyp 0 1, ⟨0, Or.inr rfl⟩, (hmap_single 1).symm⟩
    · rintro ⟨H, ⟨i, rfl | rfl⟩, rfl⟩
      · obtain rfl : i = 0 := Subsingleton.elim i 0
        exact ⟨_, ⟨coordHyp 0 0, ⟨0, Or.inl rfl⟩, rfl⟩, hmap_single 0⟩
      · obtain rfl : i = 0 := Subsingleton.elim i 0
        exact ⟨_, ⟨coordHyp 0 1, ⟨0, Or.inr rfl⟩, rfl⟩, hmap_single 1⟩
  rw [← hmap_arr]
  exact ⟨setAffineFlatOrderIsoMapAffine e (shiTypeBReal 1)⟩

end Papers.arxiv_2509_02043
