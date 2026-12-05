module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Barry, "$d$-orthogonal polynomials,
   Fuss-Catalan matrices and lattice paths", arXiv:2505.16718, https://arxiv.org/abs/2505.16718.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Riordan.Sequence

import TauCeti.RingTheory.PowerSeries.SubstInv
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Generalized Fuss–Catalan Series, Raney Lattice Paths, and Riordan Reversions

This module formalizes Section 1 and the Section 2 proofs of the $A$- and $Z$-sequence formulas
(Propositions 4 and 5) of Paul Barry, *$d$-orthogonal polynomials, Fuss-Catalan matrices and
lattice paths* (`arXiv:2505.16718v1`), under standard Lean axioms.

## Main declarations

- **Unit `(1 + X)` and generalized integer binomial coefficients**:
  `oneAddXUnit`, `genBinomInt`, `genBinomInt_succ_succ`, `factorial_mul_genBinomInt`.
- **Generalized Fuss–Catalan series for all `r : ℤ`**:
  `fussCatalanSeries`, `fussCatalanUnit`, `fussCatalanSeries_eq`, `eq_fussCatalanSeries_iff`,
  `eq_subst_fussCatalanSeries_iff`, `eq_subst_fussCatalanSeries_of_eq`,
  `fussCatalanSeries_natCast`, `fussCatalanSeries_zero`, `fussCatalanSeries_one`,
  `fussCatalanSeries_two`, `factorial_mul_coeff_fussCatalanSeries`,
  `coeff_fussCatalanSeries_algebra`, `coeff_fussCatalanSeries_int`,
  `fussCatalanSeries_int_initial_terms`.
- **Lattice path primitives and Raney enumeration**:
  `latticeEndpoint`, `StaysAboveXAxis`, `StaysInFirstQuadrant`, `IsRaneyFussCatalanPath`,
  `RaneyFussCatalanPath`, `card_raneyFussCatalanPath`, `card_raneyFussCatalanPath_eq_choose_div`.
- **Compositional reversions and special Riordan arrays**:
  `fussCatalanRiordan`, `preFussCatalanRiordan`, `invPreFussCatalanRiordan`,
  `substInv_X_mul_fussCatalanSeries`, `inv_fussCatalanRiordan_f`,
  `substInv_X_mul_fussCatalanSeries_zpow`, `subst_X_mul_zpow_neg_fussCatalanSeries`,
  `inv_preFussCatalanRiordan`, `inv_invPreFussCatalanRiordan`, `aSeries_fussCatalanRiordan`,
  `aSeries_preFussCatalanRiordan`, `zSeries_preFussCatalanRiordan`.

## Source correspondence

- Section 1, lines 73–76: `fussCatalanSeries`, `fussCatalanSeries_eq`,
  `eq_fussCatalanSeries_iff`, `eq_subst_fussCatalanSeries_of_eq`, `fussCatalanSeries_natCast`,
  `fussCatalanSeries_zero`, `fussCatalanSeries_one`, `fussCatalanSeries_two`,
  `factorial_mul_coeff_fussCatalanSeries`, `coeff_fussCatalanSeries_algebra`.
- Section 1, Proposition 1 (lines 78–80): `IsRaneyFussCatalanPath`, `RaneyFussCatalanPath`,
  `card_raneyFussCatalanPath`, `card_raneyFussCatalanPath_eq_choose_div`.
- Section 1, lines 82–90: `coeff_fussCatalanSeries_int`, `fussCatalanSeries_int_initial_terms`.
- Section 1, Proposition 2 (lines 96–98): `substInv_X_mul_fussCatalanSeries`,
  `inv_fussCatalanRiordan_f`.
- Section 1, Proposition 3 (lines 120–126): `substInv_X_mul_fussCatalanSeries_zpow`,
  `subst_X_mul_zpow_neg_fussCatalanSeries`, `inv_preFussCatalanRiordan`,
  `inv_invPreFussCatalanRiordan`.
- Section 1, Proposition 4 (`\label{A_seq1}`, lines 144–147, proved lines 218–219):
  `aSeries_fussCatalanRiordan`.
- Section 1, Proposition 5 (`\label{A_seq2}`, lines 148–152, proved lines 220–230):
  `aSeries_preFussCatalanRiordan`, `zSeries_preFussCatalanRiordan`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2505_16718

open scoped PowerSeries

/-! ### 1. The Unit `1 + X` and Generalized Integer Binomial Coefficients -/

/-- The formal power series `1 + X` packaged as a unit of `R⟦X⟧` with inverse
`∑ n, (-1)ⁿ Xⁿ`. -/
noncomputable def oneAddXUnit (R : Type*) [CommRing R] : R⟦X⟧ˣ :=
  Units.mkOfMulEqOne (1 + PowerSeries.X) (PowerSeries.mk fun n ↦ (-1 : R) ^ n) <| by
    rw [mul_comm]; exact PowerSeries.mk_neg_one_pow_mul_one_add_eq_one R

/-- Unfolding formula for `oneAddXUnit`. -/
theorem oneAddXUnit_def (R : Type*) [CommRing R] :
    oneAddXUnit R =
      Units.mkOfMulEqOne (1 + PowerSeries.X) (PowerSeries.mk fun n ↦ (-1 : R) ^ n)
        (by rw [mul_comm]; exact PowerSeries.mk_neg_one_pow_mul_one_add_eq_one R) := rfl

/-- Coercing `oneAddXUnit R` to `R⟦X⟧` yields `1 + X`. -/
@[simp, grind =]
theorem val_oneAddXUnit (R : Type*) [CommRing R] :
    ((oneAddXUnit R : R⟦X⟧ˣ) : R⟦X⟧) = 1 + PowerSeries.X := rfl

/-- Coercing `(oneAddXUnit R)⁻¹` to `R⟦X⟧` yields `∑ n, (-1)ⁿ Xⁿ`. -/
@[simp]
theorem val_inv_oneAddXUnit (R : Type*) [CommRing R] :
    (((oneAddXUnit R)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) = PowerSeries.mk fun n ↦ (-1 : R) ^ n := rfl

private theorem constantCoeff_val_zpow_eq_one {R : Type*} [CommRing R] (U : R⟦X⟧ˣ)
    (hU : PowerSeries.constantCoeff (U : R⟦X⟧) = 1) (r : ℤ) :
    PowerSeries.constantCoeff (((U ^ r : R⟦X⟧ˣ) : R⟦X⟧)) = 1 := by
  let c : R⟦X⟧ˣ →* Rˣ := Units.map (PowerSeries.constantCoeff (R := R)).toMonoidHom
  have hc : c U = 1 := Units.ext hU
  have hz : c (U ^ r) = 1 := by rw [map_zpow, hc, one_zpow]
  exact congrArg (fun u : Rˣ ↦ (u : R)) hz

/-- Every integer power of `oneAddXUnit R` has constant coefficient `1`. -/
@[simp, grind =]
theorem constantCoeff_zpow_oneAddXUnit (R : Type*) [CommRing R] (r : ℤ) :
    PowerSeries.constantCoeff (((oneAddXUnit R ^ r : R⟦X⟧ˣ) : R⟦X⟧)) = 1 :=
  constantCoeff_val_zpow_eq_one (oneAddXUnit R) (by simp) r

/-- Applying a ring homomorphism to coefficients commutes with integer powers of `oneAddXUnit`. -/
@[simp]
theorem map_zpow_oneAddXUnit {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (r : ℤ) :
    (((oneAddXUnit R ^ r : R⟦X⟧ˣ) : R⟦X⟧)).map f = ((oneAddXUnit S ^ r : S⟦X⟧ˣ) : S⟦X⟧) := by
  let φ : R⟦X⟧ˣ →* S⟦X⟧ˣ := Units.map (PowerSeries.map f).toMonoidHom
  have hφ : φ (oneAddXUnit R) = oneAddXUnit S := by ext n; simp [φ]
  have hz := congrArg (fun u : S⟦X⟧ˣ ↦ (u : S⟦X⟧)) (map_zpow φ (oneAddXUnit R) r)
  rwa [hφ] at hz

/-- Generalized integer binomial coefficient `[X^k] (1 + X)^N` for `N : ℤ` and `k : ℕ`. -/
noncomputable def genBinomInt (N : ℤ) (k : ℕ) : ℤ :=
  PowerSeries.coeff k (((oneAddXUnit ℤ ^ N : ℤ⟦X⟧ˣ) : ℤ⟦X⟧))

/-- Unfolding formula for `genBinomInt`. -/
theorem genBinomInt_def (N : ℤ) (k : ℕ) :
    genBinomInt N k = PowerSeries.coeff k (((oneAddXUnit ℤ ^ N : ℤ⟦X⟧ˣ) : ℤ⟦X⟧)) := rfl

/-- At `k = 0`, `genBinomInt N 0 = 1` for every `N : ℤ`. -/
@[simp, grind =]
theorem genBinomInt_zero_right (N : ℤ) : genBinomInt N 0 = 1 := by
  rw [genBinomInt_def, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    constantCoeff_zpow_oneAddXUnit]

/-- At `N = 0`, `genBinomInt 0 (k + 1) = 0` for every `k : ℕ`. -/
@[simp]
theorem genBinomInt_zero_left_succ (k : ℕ) : genBinomInt 0 (k + 1) = 0 := by
  rw [genBinomInt_def, zpow_zero, Units.val_one, PowerSeries.coeff_one,
    ite_eq_right k.succ_ne_zero]

/-- At `N = 0`, `genBinomInt 0 k` equals `1` if `k = 0` and `0` otherwise. -/
theorem genBinomInt_zero_left (k : ℕ) : genBinomInt 0 k = if k = 0 then 1 else 0 := by
  rw [genBinomInt_def, zpow_zero, Units.val_one, PowerSeries.coeff_one]

/-- Pascal recurrence `genBinomInt (N + 1) (k + 1) = genBinomInt N k + genBinomInt N (k + 1)`
for all `N : ℤ` and `k : ℕ`. -/
theorem genBinomInt_succ_succ (N : ℤ) (k : ℕ) :
    genBinomInt (N + 1) (k + 1) = genBinomInt N k + genBinomInt N (k + 1) := by
  have hmul : (((oneAddXUnit ℤ ^ (N + 1) : ℤ⟦X⟧ˣ) : ℤ⟦X⟧)) =
      (((oneAddXUnit ℤ ^ N : ℤ⟦X⟧ˣ) : ℤ⟦X⟧)) * (1 + PowerSeries.X) := by
    rw [zpow_add_one, Units.val_mul, val_oneAddXUnit]
  rw [genBinomInt_def, hmul, mul_add, mul_one, map_add, mul_comm _ PowerSeries.X,
    PowerSeries.coeff_succ_X_mul, add_comm, ← genBinomInt_def, ← genBinomInt_def]

/-- At `k = 1`, `genBinomInt N 1 = N` for every `N : ℤ`. -/
@[simp]
theorem genBinomInt_one_right (N : ℤ) : genBinomInt N 1 = N := by
  induction N using Int.induction_on with
  | zero => simp
  | succ m ih => rw [genBinomInt_succ_succ, genBinomInt_zero_right, ih, add_comm]
  | pred m ih =>
    have h := genBinomInt_succ_succ (-(m : ℤ) - 1) 0
    rw [sub_add_cancel, zero_add, genBinomInt_zero_right, ih] at h
    omega

/-- At non-negative integer `N = (m : ℤ)`, `genBinomInt (m : ℤ) k = (m.choose k : ℤ)`. -/
@[simp]
theorem genBinomInt_natCast (m k : ℕ) : genBinomInt (m : ℤ) k = (m.choose k : ℤ) := by
  rw [genBinomInt_def, zpow_natCast, Units.val_pow_eq_pow_val, val_oneAddXUnit]
  have hp : (((1 + Polynomial.X : Polynomial ℤ) ^ m : Polynomial ℤ) : ℤ⟦X⟧) =
      (1 + PowerSeries.X : ℤ⟦X⟧) ^ m := by simp
  rw [← hp, Polynomial.coeff_coe, add_comm (1 : Polynomial ℤ), Polynomial.coeff_X_add_one_pow]

/-- Over any commutative ring `R`, `[X^k] (1 + X)^N` equals `(genBinomInt N k : R)`. -/
@[simp]
theorem coeff_zpow_oneAddXUnit (R : Type*) [CommRing R] (N : ℤ) (k : ℕ) :
    PowerSeries.coeff k (((oneAddXUnit R ^ N : R⟦X⟧ˣ) : R⟦X⟧)) = (genBinomInt N k : R) := by
  rw [← map_zpow_oneAddXUnit (Int.castRingHom R) N, PowerSeries.coeff_map, Int.coe_castRingHom,
    ← genBinomInt_def]

/-- Falling-factorial identity `k! * genBinomInt N k = ∏ j ∈ Finset.range k, (N - j)` for all
`N : ℤ` and `k : ℕ`. -/
theorem factorial_mul_genBinomInt (N : ℤ) (k : ℕ) :
    (k.factorial : ℤ) * genBinomInt N k = ∏ j ∈ Finset.range k, (N - (j : ℤ)) := by
  induction N using Int.induction_on generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => rw [genBinomInt_zero_left_succ, mul_zero, Finset.prod_range_succ']; simp
  | succ m ih =>
    cases k with
    | zero => simp
    | succ k =>
      have hk1 : ((k + 1).factorial : ℤ) * genBinomInt ((m : ℤ) + 1) (k + 1) =
          ((k + 1 : ℕ) : ℤ) * ((k.factorial : ℤ) * genBinomInt (m : ℤ) k) +
            ((k + 1).factorial : ℤ) * genBinomInt (m : ℤ) (k + 1) := by
        rw [genBinomInt_succ_succ, Nat.factorial_succ, Nat.cast_mul]; ring
      rw [hk1, ih k, ih (k + 1), Finset.prod_range_succ, Finset.prod_range_succ']
      push_cast
      have hprod : ∏ x ∈ Finset.range k, ((m : ℤ) + 1 - ((x : ℤ) + 1)) =
          ∏ x ∈ Finset.range k, ((m : ℤ) - (x : ℤ)) :=
        Finset.prod_congr rfl fun x _ ↦ by ring
      rw [hprod]; ring
  | pred m ih =>
    induction k with
    | zero => simp
    | succ k ihk =>
      have hrec := genBinomInt_succ_succ (-(m : ℤ) - 1) k
      rw [sub_add_cancel] at hrec
      have hsub : genBinomInt (-(m : ℤ) - 1) (k + 1) =
          genBinomInt (-(m : ℤ)) (k + 1) - genBinomInt (-(m : ℤ) - 1) k := by omega
      have hmul : ((k + 1).factorial : ℤ) * genBinomInt (-(m : ℤ) - 1) (k + 1) =
          ((k + 1).factorial : ℤ) * genBinomInt (-(m : ℤ)) (k + 1) -
            ((k + 1 : ℕ) : ℤ) * ((k.factorial : ℤ) * genBinomInt (-(m : ℤ) - 1) k) := by
        rw [hsub, Nat.factorial_succ, Nat.cast_mul]; ring
      rw [hmul, ih (k + 1), ihk, Finset.prod_range_succ', Finset.prod_range_succ]
      push_cast
      have hprod : ∏ x ∈ Finset.range k, (-(m : ℤ) - ((x : ℤ) + 1)) =
          ∏ x ∈ Finset.range k, (-(m : ℤ) - 1 - (x : ℤ)) :=
        Finset.prod_congr rfl fun x _ ↦ by ring
      rw [hprod]; ring

/-! ### 2. Generalized Fuss–Catalan Generating Series `g_r(X)` for All `r : ℤ` -/

/-- Constant coefficient of `(1 + X)^r` is a unit in `R`. -/
theorem isUnit_constantCoeff_zpow_oneAddXUnit (R : Type*) [CommRing R] (r : ℤ) :
    IsUnit (PowerSeries.constantCoeff (((oneAddXUnit R ^ r : R⟦X⟧ˣ) : R⟦X⟧))) := by
  rw [constantCoeff_zpow_oneAddXUnit]; exact isUnit_one

private theorem lagrangeSeries_congr {R : Type*} [CommRing R] {φ₁ φ₂ : R⟦X⟧} (h : φ₁ = φ₂)
    (h₁ : IsUnit (PowerSeries.constantCoeff φ₁)) (h₂ : IsUnit (PowerSeries.constantCoeff φ₂)) :
    PowerSeries.lagrangeSeries φ₁ h₁ = PowerSeries.lagrangeSeries φ₂ h₂ := by
  subst h; rfl

private theorem subst_val_zpow {R : Type*} [CommRing R] (U : R⟦X⟧ˣ) (r : ℤ) {u : R⟦X⟧}
    (hu : PowerSeries.HasSubst u) {V : R⟦X⟧ˣ} (hUV : (U : R⟦X⟧).subst u = (V : R⟦X⟧)) :
    (((U ^ r : R⟦X⟧ˣ) : R⟦X⟧)).subst u = ((V ^ r : R⟦X⟧ˣ) : R⟦X⟧) := by
  let ψ : R⟦X⟧ˣ →* R⟦X⟧ˣ := Units.map (PowerSeries.substAlgHom hu).toRingHom.toMonoidHom
  have hψ : ψ U = V := Units.ext <| by
    change PowerSeries.substAlgHom hu (U : R⟦X⟧) = (V : R⟦X⟧)
    rwa [PowerSeries.coe_substAlgHom]
  have hz : ψ (U ^ r) = V ^ r := by rw [map_zpow, hψ]
  have hval := congrArg (fun w : R⟦X⟧ˣ ↦ (w : R⟦X⟧)) hz
  change PowerSeries.substAlgHom hu (((U ^ r : R⟦X⟧ˣ) : R⟦X⟧)) = ((V ^ r : R⟦X⟧ˣ) : R⟦X⟧) at hval
  rwa [PowerSeries.coe_substAlgHom] at hval

/-- The generalized Fuss–Catalan generating series `g_r(X) ∈ R⟦X⟧` for any `r : ℤ` and
commutative ring `R`, defined as `1 + lagrangeSeries ((1 + X)^r)`. -/
noncomputable def fussCatalanSeries (R : Type*) [CommRing R] (r : ℤ) : R⟦X⟧ :=
  1 + PowerSeries.lagrangeSeries (((oneAddXUnit R ^ r : R⟦X⟧ˣ) : R⟦X⟧))
    (isUnit_constantCoeff_zpow_oneAddXUnit R r)

/-- Unfolding formula for `fussCatalanSeries`. -/
theorem fussCatalanSeries_def (R : Type*) [CommRing R] (r : ℤ) :
    fussCatalanSeries R r =
      1 + PowerSeries.lagrangeSeries (((oneAddXUnit R ^ r : R⟦X⟧ˣ) : R⟦X⟧))
        (isUnit_constantCoeff_zpow_oneAddXUnit R r) := rfl

/-- The constant coefficient of `fussCatalanSeries R r` is `1`. -/
@[simp, grind =]
theorem constantCoeff_fussCatalanSeries (R : Type*) [CommRing R] (r : ℤ) :
    PowerSeries.constantCoeff (fussCatalanSeries R r) = 1 := by
  rw [fussCatalanSeries_def, map_add, map_one, PowerSeries.constantCoeff_lagrangeSeries, add_zero]

/-- The degree-`0` coefficient of `fussCatalanSeries R r` is `1`. -/
@[simp, grind =]
theorem coeff_zero_fussCatalanSeries (R : Type*) [CommRing R] (r : ℤ) :
    PowerSeries.coeff 0 (fussCatalanSeries R r) = 1 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_fussCatalanSeries]

/-- The linear coefficient `[X^1] fussCatalanSeries R r` is `1` for every `r : ℤ`. -/
@[simp, grind =]
theorem coeff_one_fussCatalanSeries (R : Type*) [CommRing R] (r : ℤ) :
    PowerSeries.coeff 1 (fussCatalanSeries R r) = 1 := by
  rw [fussCatalanSeries_def, map_add, PowerSeries.coeff_one, ite_eq_right one_ne_zero, zero_add,
    PowerSeries.coeff_one_lagrangeSeries, constantCoeff_zpow_oneAddXUnit]

/-- Applying any ring homomorphism to coefficients commutes with `fussCatalanSeries`. -/
@[simp]
theorem map_fussCatalanSeries {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (r : ℤ) :
    (fussCatalanSeries R r).map f = fussCatalanSeries S r := by
  rw [fussCatalanSeries_def, map_add, map_one, PowerSeries.map_lagrangeSeries,
    fussCatalanSeries_def]
  exact congrArg (1 + ·) (lagrangeSeries_congr (map_zpow_oneAddXUnit f r) _ _)

/-- The unit of `R⟦X⟧` with underlying series `fussCatalanSeries R r`. -/
noncomputable def fussCatalanUnit (R : Type*) [CommRing R] (r : ℤ) : R⟦X⟧ˣ :=
  (PowerSeries.isUnit_iff_constantCoeff.mpr
    ((constantCoeff_fussCatalanSeries R r) ▸ isUnit_one)).unit

/-- Unfolding formula for `fussCatalanUnit`. -/
theorem fussCatalanUnit_def (R : Type*) [CommRing R] (r : ℤ) :
    fussCatalanUnit R r =
      (PowerSeries.isUnit_iff_constantCoeff.mpr
        ((constantCoeff_fussCatalanSeries R r) ▸ isUnit_one)).unit :=
  rfl

/-- Coercing `fussCatalanUnit R r` to `R⟦X⟧` recovers `fussCatalanSeries R r`. -/
@[simp, grind =]
theorem val_fussCatalanUnit (R : Type*) [CommRing R] (r : ℤ) :
    ((fussCatalanUnit R r : R⟦X⟧ˣ) : R⟦X⟧) = fussCatalanSeries R r :=
  IsUnit.unit_spec _

/-- Applying any ring homomorphism to `fussCatalanUnit R r ^ s` gives `fussCatalanUnit S r ^ s`. -/
@[simp]
theorem map_zpow_fussCatalanUnit {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (r s : ℤ) :
    (((fussCatalanUnit R r ^ s : R⟦X⟧ˣ) : R⟦X⟧)).map f =
      ((fussCatalanUnit S r ^ s : S⟦X⟧ˣ) : S⟦X⟧) := by
  let φ : R⟦X⟧ˣ →* S⟦X⟧ˣ := Units.map (PowerSeries.map f).toMonoidHom
  have hφ : φ (fussCatalanUnit R r) = fussCatalanUnit S r := Units.ext <| by
    change ((fussCatalanUnit R r : R⟦X⟧ˣ) : R⟦X⟧).map f = _
    rw [val_fussCatalanUnit, val_fussCatalanUnit, map_fussCatalanSeries]
  have hz := congrArg (fun u : S⟦X⟧ˣ ↦ (u : S⟦X⟧)) (map_zpow φ (fussCatalanUnit R r) s)
  rwa [hφ] at hz

/-- **Generalized Fuss–Catalan functional equation.** For every commutative ring `R` and integer
`r : ℤ`, `g_r(X) = 1 + X * g_r(X)^r`. -/
theorem fussCatalanSeries_eq (R : Type*) [CommRing R] (r : ℤ) :
    fussCatalanSeries R r = 1 + PowerSeries.X * ((fussCatalanUnit R r ^ r : R⟦X⟧ˣ) : R⟦X⟧) := by
  let φ : R⟦X⟧ := ((oneAddXUnit R ^ r : R⟦X⟧ˣ) : R⟦X⟧)
  have hφ : IsUnit (PowerSeries.constantCoeff φ) := isUnit_constantCoeff_zpow_oneAddXUnit R r
  let T : R⟦X⟧ := PowerSeries.lagrangeSeries φ hφ
  have hT : PowerSeries.HasSubst T := PowerSeries.hasSubst_lagrangeSeries φ hφ
  have h1X : ((oneAddXUnit R : R⟦X⟧ˣ) : R⟦X⟧).subst T = ((fussCatalanUnit R r : R⟦X⟧ˣ) : R⟦X⟧) := by
    rw [val_oneAddXUnit, PowerSeries.subst_add hT, PowerSeries.subst_one, PowerSeries.subst_X hT,
      val_fussCatalanUnit, fussCatalanSeries_def]
  have hpow : φ.subst T = ((fussCatalanUnit R r ^ r : R⟦X⟧ˣ) : R⟦X⟧) :=
    subst_val_zpow (oneAddXUnit R) r hT h1X
  rw [fussCatalanSeries_def, ← hpow, ← PowerSeries.lagrangeSeries_eq_X_mul_subst φ hφ]

/-- **Formal-coordinate substitution uniqueness for `fussCatalanSeries`.** If `u ∈ R⟦X⟧` has zero
constant coefficient, then a unit `G : R⟦X⟧ˣ` satisfies
`(G : R⟦X⟧) = (fussCatalanSeries R r).subst u` if and only if
`(G : R⟦X⟧) = 1 + u * ((G ^ r : R⟦X⟧ˣ) : R⟦X⟧)`. -/
theorem eq_subst_fussCatalanSeries_iff {R : Type*} [CommRing R] (r : ℤ) {u : R⟦X⟧}
    (hu0 : PowerSeries.constantCoeff u = 0) {G : R⟦X⟧ˣ} :
    (G : R⟦X⟧) = (fussCatalanSeries R r).subst u ↔
      (G : R⟦X⟧) = 1 + u * ((G ^ r : R⟦X⟧ˣ) : R⟦X⟧) := by
  have hu : PowerSeries.HasSubst u := .of_constantCoeff_zero' hu0
  let H : R⟦X⟧ˣ :=
    Units.map (PowerSeries.substAlgHom hu).toRingHom.toMonoidHom (fussCatalanUnit R r)
  have hH_val : (H : R⟦X⟧) = (fussCatalanSeries R r).subst u := by
    change PowerSeries.substAlgHom hu ((fussCatalanUnit R r : R⟦X⟧ˣ) : R⟦X⟧) = _
    rw [PowerSeries.coe_substAlgHom, val_fussCatalanUnit]
  have hH_eq : (H : R⟦X⟧) = 1 + u * ((H ^ r : R⟦X⟧ˣ) : R⟦X⟧) := by
    have hsub := congrArg (PowerSeries.subst u) (fussCatalanSeries_eq R r)
    have hpow : (((fussCatalanUnit R r ^ r : R⟦X⟧ˣ) : R⟦X⟧)).subst u =
        ((H ^ r : R⟦X⟧ˣ) : R⟦X⟧) :=
      subst_val_zpow (fussCatalanUnit R r) r hu (by rw [val_fussCatalanUnit, hH_val])
    rw [PowerSeries.subst_add hu, PowerSeries.subst_one, PowerSeries.subst_mul hu,
      PowerSeries.subst_X hu, hpow] at hsub
    exact hH_val.trans hsub
  constructor
  · intro hG
    rw [Units.ext (hG.trans hH_val.symm)]
    exact hH_eq
  · intro hG
    let φ : R⟦X⟧ := ((oneAddXUnit R ^ r : R⟦X⟧ˣ) : R⟦X⟧)
    let T₁ : R⟦X⟧ := (G : R⟦X⟧) - 1
    let T₂ : R⟦X⟧ := (H : R⟦X⟧) - 1
    have hG0 : PowerSeries.constantCoeff (G : R⟦X⟧) = 1 := by
      rw [hG, map_add, map_one, map_mul, hu0, zero_mul, add_zero]
    have hH0 : PowerSeries.constantCoeff (H : R⟦X⟧) = 1 := by
      rw [hH_eq, map_add, map_one, map_mul, hu0, zero_mul, add_zero]
    have hT₁0 : PowerSeries.constantCoeff T₁ = 0 := by simp [T₁, hG0]
    have hT₂0 : PowerSeries.constantCoeff T₂ = 0 := by simp [T₂, hH0]
    have hT₁s : PowerSeries.HasSubst T₁ := .of_constantCoeff_zero' hT₁0
    have hT₂s : PowerSeries.HasSubst T₂ := .of_constantCoeff_zero' hT₂0
    have hφ₁ : φ.subst T₁ = ((G ^ r : R⟦X⟧ˣ) : R⟦X⟧) :=
      subst_val_zpow (oneAddXUnit R) r hT₁s <| by
        rw [val_oneAddXUnit, PowerSeries.subst_add hT₁s, PowerSeries.subst_one,
          PowerSeries.subst_X hT₁s]
        exact add_sub_cancel 1 (G : R⟦X⟧)
    have hφ₂ : φ.subst T₂ = ((H ^ r : R⟦X⟧ˣ) : R⟦X⟧) :=
      subst_val_zpow (oneAddXUnit R) r hT₂s <| by
        rw [val_oneAddXUnit, PowerSeries.subst_add hT₂s, PowerSeries.subst_one,
          PowerSeries.subst_X hT₂s]
        exact add_sub_cancel 1 (H : R⟦X⟧)
    have hT₁_eq : T₁ = u * φ.subst T₁ := by rw [hφ₁]; linear_combination hG
    have hT₂_eq : T₂ = u * φ.subst T₂ := by rw [hφ₂]; linear_combination hH_eq
    have hdvd : ∀ m : ℕ, (PowerSeries.X : R⟦X⟧) ^ m ∣ T₁ - T₂ := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hsub_dvd := PowerSeries.X_pow_dvd_subst_sub_subst hT₁0 ih φ
        have hu_dvd : (PowerSeries.X : R⟦X⟧) ∣ u := PowerSeries.X_dvd_iff.mpr hu0
        have hmul_dvd : (PowerSeries.X : R⟦X⟧) ^ (m + 1) ∣ u * (φ.subst T₁ - φ.subst T₂) := by
          rw [pow_succ']; exact mul_dvd_mul hu_dvd hsub_dvd
        have hdiff : T₁ - T₂ = u * (φ.subst T₁ - φ.subst T₂) := by
          linear_combination hT₁_eq - hT₂_eq
        rwa [hdiff]
    have hTeq : T₁ = T₂ := by
      ext m
      have hm := (PowerSeries.X_pow_dvd_iff.mp (hdvd (m + 1))) m (Nat.lt_succ_self m)
      rwa [map_sub, sub_eq_zero] at hm
    have hGH : (G : R⟦X⟧) = (H : R⟦X⟧) := by linear_combination hTeq
    exact hGH.trans hH_val

/-- If `u ∈ R⟦X⟧` has zero constant coefficient and `G : R⟦X⟧ˣ` satisfies
`(G : R⟦X⟧) = 1 + u * ((G ^ r : R⟦X⟧ˣ) : R⟦X⟧)`, then
`(G : R⟦X⟧) = (fussCatalanSeries R r).subst u`. -/
theorem eq_subst_fussCatalanSeries_of_eq {R : Type*} [CommRing R] (r : ℤ) {u : R⟦X⟧}
    (hu0 : PowerSeries.constantCoeff u = 0) {G : R⟦X⟧ˣ}
    (hG : (G : R⟦X⟧) = 1 + u * ((G ^ r : R⟦X⟧ˣ) : R⟦X⟧)) :
    (G : R⟦X⟧) = (fussCatalanSeries R r).subst u :=
  (eq_subst_fussCatalanSeries_iff r hu0).mpr hG

/-- **Uniqueness of the generalized Fuss–Catalan series.** Over any commutative ring `R` and for
every `r : ℤ`, a unit `G : R⟦X⟧ˣ` has `(G : R⟦X⟧) = fussCatalanSeries R r` if and only if
`(G : R⟦X⟧) = 1 + X * ((G ^ r : R⟦X⟧ˣ) : R⟦X⟧)`. -/
theorem eq_fussCatalanSeries_iff {R : Type*} [CommRing R] (r : ℤ) {G : R⟦X⟧ˣ} :
    (G : R⟦X⟧) = fussCatalanSeries R r ↔
      (G : R⟦X⟧) = 1 + PowerSeries.X * ((G ^ r : R⟦X⟧ˣ) : R⟦X⟧) := by
  simpa only [PowerSeries.X_subst] using
    eq_subst_fussCatalanSeries_iff r (PowerSeries.constantCoeff_X (R := R)) (G := G)

/-- At non-negative integer parameter `r = (m : ℤ)`, `fussCatalanSeries R (m : ℤ)` agrees with the
scalar cast of `PowerSeries.raneyCatalanSeries m`. -/
@[simp]
theorem fussCatalanSeries_natCast (R : Type*) [CommRing R] (m : ℕ) :
    fussCatalanSeries R (m : ℤ) = (PowerSeries.raneyCatalanSeries m).map (Nat.castRingHom R) := by
  refine (PowerSeries.eq_map_raneyCatalanSeries_iff m).mpr ?_
  have h := fussCatalanSeries_eq R (m : ℤ)
  rwa [zpow_natCast, Units.val_pow_eq_pow_val, val_fussCatalanUnit] at h

/-- At `r = 0`, `fussCatalanSeries R 0 = 1 + X`. -/
@[simp]
theorem fussCatalanSeries_zero (R : Type*) [CommRing R] :
    fussCatalanSeries R 0 = 1 + PowerSeries.X := by
  have h := fussCatalanSeries_eq R 0
  rwa [zpow_zero, Units.val_one, mul_one] at h

/-- At `r = 1`, `fussCatalanSeries R 1 = (1 - X)⁻¹` (`Combinatorics.invOneSubX R`). -/
theorem fussCatalanSeries_one (R : Type*) [CommRing R] :
    fussCatalanSeries R 1 = Combinatorics.invOneSubX R := by
  rw [← Nat.cast_one, fussCatalanSeries_natCast]
  ext n; simp [Nat.raneyCatalan_one_left]

/-- At `r = 2`, `fussCatalanSeries R 2` is the scalar cast of `PowerSeries.catalanSeries`. -/
theorem fussCatalanSeries_two (R : Type*) [CommRing R] :
    fussCatalanSeries R 2 = PowerSeries.catalanSeries.map (Nat.castRingHom R) := by
  have h2 : (2 : ℤ) = ((2 : ℕ) : ℤ) := rfl
  rw [h2, fussCatalanSeries_natCast, PowerSeries.raneyCatalanSeries_two]

/-- Division-free recurrence `(k + 1) * [X^{k+1}] g_r(X) = genBinomInt (r * (k + 1)) k` over any
commutative ring `R` and for all `r : ℤ`, `k : ℕ`. -/
theorem succ_mul_coeff_succ_fussCatalanSeries (R : Type*) [CommRing R] (r : ℤ) (k : ℕ) :
    ((k + 1 : ℕ) : R) * PowerSeries.coeff (k + 1) (fussCatalanSeries R r) =
      (genBinomInt (r * ((k + 1 : ℕ) : ℤ)) k : R) := by
  let φ : R⟦X⟧ := ((oneAddXUnit R ^ r : R⟦X⟧ˣ) : R⟦X⟧)
  have hφ : IsUnit (PowerSeries.constantCoeff φ) := isUnit_constantCoeff_zpow_oneAddXUnit R r
  have hlag := PowerSeries.nsmul_coeff_succ_lagrangeSeries φ hφ k
  have hpow : φ ^ (k + 1) = ((oneAddXUnit R ^ (r * ((k + 1 : ℕ) : ℤ)) : R⟦X⟧ˣ) : R⟦X⟧) := by
    change (((oneAddXUnit R ^ r) ^ (k + 1) : R⟦X⟧ˣ) : R⟦X⟧) = _
    rw [← zpow_natCast _ (k + 1), ← zpow_mul]
  rw [fussCatalanSeries_def, map_add, PowerSeries.coeff_one, ite_eq_right k.succ_ne_zero, zero_add,
    ← nsmul_eq_mul, hlag, hpow, coeff_zpow_oneAddXUnit]

/-- **Product / factorial coefficient formula for `fussCatalanSeries`.** Over *every* commutative
ring `R`, for *every* `r : ℤ` and *every* `n : ℕ`,
`n! * [X^n] g_r(X) = ∏ j ∈ Finset.range (n - 1), (r * n - j)`. -/
theorem factorial_mul_coeff_fussCatalanSeries (R : Type*) [CommRing R] (r : ℤ) (n : ℕ) :
    (n.factorial : R) * PowerSeries.coeff n (fussCatalanSeries R r) =
      ∏ j ∈ Finset.range (n - 1), ((r * (n : ℤ) - (j : ℤ) : ℤ) : R) := by
  cases n with
  | zero => simp
  | succ k =>
    have hZ : (((k + 1).factorial : ℤ) * PowerSeries.coeff (k + 1) (fussCatalanSeries ℤ r)) =
        ∏ j ∈ Finset.range k, (r * ((k + 1 : ℕ) : ℤ) - (j : ℤ)) := by
      have hstep := succ_mul_coeff_succ_fussCatalanSeries ℤ r k
      rw [Int.cast_id] at hstep
      calc
        ((k + 1).factorial : ℤ) * PowerSeries.coeff (k + 1) (fussCatalanSeries ℤ r)
          = (k.factorial : ℤ) *
              (((k + 1 : ℕ) : ℤ) * PowerSeries.coeff (k + 1) (fussCatalanSeries ℤ r)) := by
            rw [Nat.factorial_succ, Nat.cast_mul]; ring
        _ = (k.factorial : ℤ) * genBinomInt (r * ((k + 1 : ℕ) : ℤ)) k := by rw [hstep]
        _ = ∏ j ∈ Finset.range k, (r * ((k + 1 : ℕ) : ℤ) - (j : ℤ)) :=
            factorial_mul_genBinomInt _ _
    have hmap := congrArg (Int.castRingHom R) hZ
    simpa only [Nat.add_sub_cancel, map_mul, map_prod, Int.coe_castRingHom, Int.cast_natCast,
      ← PowerSeries.coeff_map, map_fussCatalanSeries] using hmap

/-- **Rational-algebra coefficient formula for `fussCatalanSeries`.** Over any commutative
`ℚ`-algebra `R`, for every `r : ℤ` and `n : ℕ`,
`[X^n] g_r(X) = (∏ j ∈ Finset.range (n - 1), (r * n - j)) * (1 / n!)`. -/
theorem coeff_fussCatalanSeries_algebra (R : Type*) [CommRing R] [Algebra ℚ R] (r : ℤ) (n : ℕ) :
    PowerSeries.coeff n (fussCatalanSeries R r) =
      (∏ j ∈ Finset.range (n - 1), ((r * (n : ℤ) - (j : ℤ) : ℤ) : R)) *
        algebraMap ℚ R (1 / (n.factorial : ℚ)) := by
  have hfac : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hcast : (n.factorial : R) = algebraMap ℚ R (n.factorial : ℚ) := by simp
  have h :
      ((n.factorial : R) * PowerSeries.coeff n (fussCatalanSeries R r)) *
        algebraMap ℚ R (1 / (n.factorial : ℚ)) =
      (∏ j ∈ Finset.range (n - 1), ((r * (n : ℤ) - (j : ℤ) : ℤ) : R)) *
        algebraMap ℚ R (1 / (n.factorial : ℚ)) :=
    congrArg (· * algebraMap ℚ R (1 / (n.factorial : ℚ)))
      (factorial_mul_coeff_fussCatalanSeries R r n)
  rw [mul_comm (n.factorial : R), mul_assoc, hcast, ← map_mul, mul_one_div_cancel hfac, map_one,
    mul_one] at h
  exact h

/-- Explicit computable integer formula for `[X^n] fussCatalanSeries ℤ r` for all `r : ℤ` and
`n : ℕ`. -/
theorem coeff_fussCatalanSeries_int (r : ℤ) (n : ℕ) :
    PowerSeries.coeff n (fussCatalanSeries ℤ r) =
      (∏ j ∈ Finset.range (n - 1), (r * (n : ℤ) - (j : ℤ))) / (n.factorial : ℤ) := by
  have hfac : (n.factorial : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  refine (Int.ediv_eq_of_eq_mul_right hfac ?_).symm
  have h := (factorial_mul_coeff_fussCatalanSeries ℤ r n).symm
  simpa only [Int.cast_id, mul_comm (n.factorial : ℤ)] using h

/-- Concrete verification of the first `11` displayed coefficients (`n = 0, ..., 10`) of `g_r(X)`
over `ℤ` for `r = -4, -3, -2, -1, 0, 1, 2, 3, 4`. -/
theorem fussCatalanSeries_int_initial_terms :
    ((List.range 11).map (fun n ↦ PowerSeries.coeff n (fussCatalanSeries ℤ (-4))) =
      [1, 1, -4, 26, -204, 1771, -16380, 158224, -1577532, 16112057, -167710664]) ∧
    ((List.range 11).map (fun n ↦ PowerSeries.coeff n (fussCatalanSeries ℤ (-3))) =
      [1, 1, -3, 15, -91, 612, -4389, 32890, -254475, 2017356, -16301164]) ∧
    ((List.range 11).map (fun n ↦ PowerSeries.coeff n (fussCatalanSeries ℤ (-2))) =
      [1, 1, -2, 7, -30, 143, -728, 3876, -21318, 120175, -690690]) ∧
    ((List.range 11).map (fun n ↦ PowerSeries.coeff n (fussCatalanSeries ℤ (-1))) =
      [1, 1, -1, 2, -5, 14, -42, 132, -429, 1430, -4862]) ∧
    ((List.range 11).map (fun n ↦ PowerSeries.coeff n (fussCatalanSeries ℤ 0)) =
      [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]) ∧
    ((List.range 11).map (fun n ↦ PowerSeries.coeff n (fussCatalanSeries ℤ 1)) =
      [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]) ∧
    ((List.range 11).map (fun n ↦ PowerSeries.coeff n (fussCatalanSeries ℤ 2)) =
      [1, 1, 2, 5, 14, 42, 132, 429, 1430, 4862, 16796]) ∧
    ((List.range 11).map (fun n ↦ PowerSeries.coeff n (fussCatalanSeries ℤ 3)) =
      [1, 1, 3, 12, 55, 273, 1428, 7752, 43263, 246675, 1430715]) ∧
    ((List.range 11).map (fun n ↦ PowerSeries.coeff n (fussCatalanSeries ℤ 4)) =
      [1, 1, 4, 22, 140, 969, 7084, 53820, 420732, 3362260, 27343888]) := by
  simp only [coeff_fussCatalanSeries_int]; decide

/-! ### 3. Lattice Path Primitives and Raney Enumeration -/

/-- Endpoint `(∑ dx, ∑ dy) : ℤ × ℤ` of a planar lattice path starting at `(0, 0)` with step list
`steps : List (ℤ × ℤ)`. -/
def latticeEndpoint (steps : List (ℤ × ℤ)) : ℤ × ℤ :=
  ((steps.map Prod.fst).sum, (steps.map Prod.snd).sum)

/-- Unfolding formula for `latticeEndpoint`. -/
theorem latticeEndpoint_def (steps : List (ℤ × ℤ)) :
    latticeEndpoint steps = ((steps.map Prod.fst).sum, (steps.map Prod.snd).sum) := rfl

/-- The empty lattice path has endpoint `(0, 0)`. -/
@[simp, grind =]
theorem latticeEndpoint_nil : latticeEndpoint [] = (0, 0) := rfl

/-- Prepending a step `s` adds `s` to `latticeEndpoint l`. -/
@[simp, grind =]
theorem latticeEndpoint_cons (s : ℤ × ℤ) (l : List (ℤ × ℤ)) :
    latticeEndpoint (s :: l) = s + latticeEndpoint l := rfl

/-- Concatenating two step lists adds their lattice endpoints. -/
@[simp, grind =]
theorem latticeEndpoint_append (l₁ l₂ : List (ℤ × ℤ)) :
    latticeEndpoint (l₁ ++ l₂) = latticeEndpoint l₁ + latticeEndpoint l₂ := by
  ext <;> simp [latticeEndpoint]

private theorem take_succ_eq_append {α : Type*} :
    ∀ (l : List α) {i : ℕ} (hi : i < l.length), l.take (i + 1) = l.take i ++ [l[i]]
  | [], _, hi => by simp at hi
  | _ :: _, 0, _ => by simp
  | a :: tl, i + 1, hi => by
    simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
    rw [List.take_succ_cons, take_succ_eq_append tl hi]; rfl

private theorem fst_latticeEndpoint_take (l : List (ℤ × ℤ)) :
    ∀ {i : ℕ} (hi : i ≤ l.length),
      (latticeEndpoint (l.take i)).1 =
        ∑ j : Fin i, (l[j.val]'(lt_of_lt_of_le j.isLt hi)).1
  | 0, _ => by simp
  | i + 1, hi => by
    rw [take_succ_eq_append l (by omega), latticeEndpoint_append, Prod.fst_add,
      fst_latticeEndpoint_take l (by omega), Fin.sum_univ_castSucc]; simp

private theorem snd_latticeEndpoint_take (l : List (ℤ × ℤ)) :
    ∀ {i : ℕ} (hi : i ≤ l.length),
      (latticeEndpoint (l.take i)).2 =
        ∑ j : Fin i, (l[j.val]'(lt_of_lt_of_le j.isLt hi)).2
  | 0, _ => by simp
  | i + 1, hi => by
    rw [take_succ_eq_append l (by omega), latticeEndpoint_append, Prod.snd_add,
      snd_latticeEndpoint_take l (by omega), Fin.sum_univ_castSucc]; simp

/-- Predicate asserting that every prefix of `steps` stays on or above the `x`-axis (`y ≥ 0`). -/
def StaysAboveXAxis (steps : List (ℤ × ℤ)) : Prop :=
  ∀ i ≤ steps.length, 0 ≤ (latticeEndpoint (steps.take i)).2

/-- Definitional unfolding of `StaysAboveXAxis`. -/
theorem staysAboveXAxis_def (steps : List (ℤ × ℤ)) :
    StaysAboveXAxis steps = (∀ i ≤ steps.length, 0 ≤ (latticeEndpoint (steps.take i)).2) := rfl

/-- Logical characterization of `StaysAboveXAxis`. -/
@[grind =]
theorem staysAboveXAxis_iff {steps : List (ℤ × ℤ)} :
    StaysAboveXAxis steps ↔ ∀ i ≤ steps.length, 0 ≤ (latticeEndpoint (steps.take i)).2 := Iff.rfl

/-- Decidability of `StaysAboveXAxis`. -/
instance instDecidableStaysAboveXAxis (steps : List (ℤ × ℤ)) :
    Decidable (StaysAboveXAxis steps) :=
  inferInstanceAs (Decidable (∀ i ≤ steps.length, 0 ≤ (latticeEndpoint (steps.take i)).2))

/-- The empty path stays above the `x`-axis. -/
@[simp]
theorem staysAboveXAxis_nil : StaysAboveXAxis [] := fun _ _ ↦ by simp

/-- Cons characterization of `StaysAboveXAxis (s :: l)`. -/
@[simp]
theorem staysAboveXAxis_cons {s : ℤ × ℤ} {l : List (ℤ × ℤ)} :
    StaysAboveXAxis (s :: l) ↔
      0 ≤ s.2 ∧ ∀ i ≤ l.length, 0 ≤ s.2 + (latticeEndpoint (l.take i)).2 := by
  constructor
  · intro h
    exact ⟨by simpa using h 1 (by simp), fun i hi ↦ by simpa using h (i + 1) (Nat.succ_le_succ hi)⟩
  · rintro ⟨_, hl⟩ (_ | i) hi
    · simp
    · simp only [List.length_cons, Nat.add_le_add_iff_right] at hi; simpa using hl i hi

/-- Predicate asserting that every prefix of `steps` stays in the first quadrant
(`x ≥ 0` and `y ≥ 0`). -/
def StaysInFirstQuadrant (steps : List (ℤ × ℤ)) : Prop :=
  ∀ i ≤ steps.length,
    0 ≤ (latticeEndpoint (steps.take i)).1 ∧ 0 ≤ (latticeEndpoint (steps.take i)).2

/-- Definitional unfolding of `StaysInFirstQuadrant`. -/
theorem staysInFirstQuadrant_def (steps : List (ℤ × ℤ)) :
    StaysInFirstQuadrant steps =
      (∀ i ≤ steps.length,
        0 ≤ (latticeEndpoint (steps.take i)).1 ∧ 0 ≤ (latticeEndpoint (steps.take i)).2) := rfl

/-- Logical characterization of `StaysInFirstQuadrant`. -/
@[grind =]
theorem staysInFirstQuadrant_iff {steps : List (ℤ × ℤ)} :
    StaysInFirstQuadrant steps ↔
      ∀ i ≤ steps.length,
        0 ≤ (latticeEndpoint (steps.take i)).1 ∧ 0 ≤ (latticeEndpoint (steps.take i)).2 := Iff.rfl

/-- Decidability of `StaysInFirstQuadrant`. -/
instance instDecidableStaysInFirstQuadrant (steps : List (ℤ × ℤ)) :
    Decidable (StaysInFirstQuadrant steps) :=
  inferInstanceAs (Decidable (∀ i ≤ steps.length,
    0 ≤ (latticeEndpoint (steps.take i)).1 ∧ 0 ≤ (latticeEndpoint (steps.take i)).2))

/-- The empty path stays in the first quadrant. -/
@[simp]
theorem staysInFirstQuadrant_nil : StaysInFirstQuadrant [] := fun _ _ ↦ by simp

/-- Cons characterization of `StaysInFirstQuadrant (s :: l)`. -/
@[simp]
theorem staysInFirstQuadrant_cons {s : ℤ × ℤ} {l : List (ℤ × ℤ)} :
    StaysInFirstQuadrant (s :: l) ↔
      (0 ≤ s.1 ∧ 0 ≤ s.2) ∧
        ∀ i ≤ l.length,
          0 ≤ s.1 + (latticeEndpoint (l.take i)).1 ∧
            0 ≤ s.2 + (latticeEndpoint (l.take i)).2 := by
  constructor
  · intro h
    exact ⟨by simpa using h 1 (by simp), fun i hi ↦ by simpa using h (i + 1) (Nat.succ_le_succ hi)⟩
  · rintro ⟨_, hl⟩ (_ | i) hi
    · simp
    · simp only [List.length_cons, Nat.add_le_add_iff_right] at hi; simpa using hl i hi

/-- When every step has non-negative horizontal displacement, staying in the first quadrant is
equivalent to staying above the `x`-axis. -/
theorem staysInFirstQuadrant_iff_staysAboveXAxis {steps : List (ℤ × ℤ)}
    (hx : ∀ s ∈ steps, 0 ≤ s.1) :
    StaysInFirstQuadrant steps ↔ StaysAboveXAxis steps := by
  refine ⟨fun h i hi ↦ (h i hi).2, fun h i hi ↦ ⟨?_, h i hi⟩⟩
  rw [fst_latticeEndpoint_take steps hi]
  exact Finset.sum_nonneg fun j _ ↦ hx _ (List.getElem_mem _)

/-- Predicate characterizing Raney `r`-Fuss–Catalan lattice paths of order `n`: paths from
`(0, 0)` to `(r * n, 0)` with steps in `{(1, 1), (1, 1 - r)}`, having `(r - 1) * n` up steps
`(1, 1)` and `n` down steps `(1, 1 - r)`, that never go below the `x`-axis. -/
def IsRaneyFussCatalanPath (r n : ℕ) (steps : List (ℤ × ℤ)) : Prop :=
  (∀ s ∈ steps, s ∈ ({(1, 1), (1, 1 - (r : ℤ))} : Set (ℤ × ℤ))) ∧
    steps.count (1, 1) = (r - 1) * n ∧
    steps.count (1, 1 - (r : ℤ)) = n ∧
    latticeEndpoint steps = ((r * n : ℤ), 0) ∧
    StaysAboveXAxis steps

/-- Definitional unfolding of `IsRaneyFussCatalanPath`. -/
theorem isRaneyFussCatalanPath_def (r n : ℕ) (steps : List (ℤ × ℤ)) :
    IsRaneyFussCatalanPath r n steps =
      ((∀ s ∈ steps, s ∈ ({(1, 1), (1, 1 - (r : ℤ))} : Set (ℤ × ℤ))) ∧
        steps.count (1, 1) = (r - 1) * n ∧
        steps.count (1, 1 - (r : ℤ)) = n ∧
        latticeEndpoint steps = ((r * n : ℤ), 0) ∧
        StaysAboveXAxis steps) :=
  rfl

/-- Logical characterization of `IsRaneyFussCatalanPath`. -/
@[grind =]
theorem isRaneyFussCatalanPath_iff {r n : ℕ} {steps : List (ℤ × ℤ)} :
    IsRaneyFussCatalanPath r n steps ↔
      (∀ s ∈ steps, s ∈ ({(1, 1), (1, 1 - (r : ℤ))} : Set (ℤ × ℤ))) ∧
        steps.count (1, 1) = (r - 1) * n ∧
        steps.count (1, 1 - (r : ℤ)) = n ∧
        latticeEndpoint steps = ((r * n : ℤ), 0) ∧
        StaysAboveXAxis steps :=
  Iff.rfl

/-- Decidability of `IsRaneyFussCatalanPath`. -/
instance instDecidableIsRaneyFussCatalanPath (r n : ℕ) (steps : List (ℤ × ℤ)) :
    Decidable (IsRaneyFussCatalanPath r n steps) := by
  rw [isRaneyFussCatalanPath_def]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  infer_instance

/-- Type of Raney `r`-Fuss–Catalan lattice paths from `(0, 0)` to `(r * n, 0)`. -/
abbrev RaneyFussCatalanPath (r n : ℕ) : Type :=
  {steps : List (ℤ × ℤ) // IsRaneyFussCatalanPath r n steps}

/-- Every Raney Fuss–Catalan lattice path has length `r * n`. -/
theorem IsRaneyFussCatalanPath.length_eq {r n : ℕ} {steps : List (ℤ × ℤ)}
    (h : IsRaneyFussCatalanPath r n steps) : steps.length = r * n := by
  have hx : ∀ s ∈ steps, s.1 = 1 := by
    intro s hs; rcases h.1 s hs with rfl | rfl <;> rfl
  have hsum : (latticeEndpoint steps).1 = (steps.length : ℤ) := by
    have ht := fst_latticeEndpoint_take steps le_rfl
    rw [List.take_length] at ht
    rw [ht, Finset.sum_congr rfl (fun j _ ↦ hx _ (List.getElem_mem _))]
    simp
  have hend := congrArg Prod.fst h.2.2.2.1
  dsimp only at hend
  rw [hsum] at hend
  exact_mod_cast hend

/-- Finset of all binary step lists of length `k` over `{(1, 1), (1, 1 - r)}`. -/
def raneyStepLists (r : ℕ) : ℕ → Finset (List (ℤ × ℤ))
  | 0 => {[]}
  | k + 1 =>
    ({(1, 1), (1, 1 - (r : ℤ))} : Finset (ℤ × ℤ)).biUnion fun s ↦
      (raneyStepLists r k).image (s :: ·)

private theorem mem_raneyStepLists {r : ℕ} :
    ∀ {k : ℕ} {l : List (ℤ × ℤ)},
      l ∈ raneyStepLists r k ↔
        l.length = k ∧ ∀ s ∈ l, s ∈ ({(1, 1), (1, 1 - (r : ℤ))} : Set (ℤ × ℤ))
  | 0, l => by
    simp only [raneyStepLists, Finset.mem_singleton, List.length_eq_zero_iff]
    exact ⟨fun h ↦ ⟨h, by simp [h]⟩, fun h ↦ h.1⟩
  | k + 1, [] => by simp [raneyStepLists]
  | k + 1, a :: tl => by
    simp only [raneyStepLists, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image, List.cons.injEq, List.length_cons, List.mem_cons, forall_eq_or_imp,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨s, hs, l', hl', rfl, rfl⟩
      obtain ⟨hlen, hmem⟩ := mem_raneyStepLists.mp hl'
      exact ⟨by omega, hs, fun x hx ↦ by simpa using hmem x hx⟩
    · rintro ⟨hlen, ha, htl⟩
      refine ⟨a, ha, tl, mem_raneyStepLists.mpr ⟨by omega, fun x hx ↦ ?_⟩, rfl, rfl⟩
      simpa using htl x hx

/-- Explicit `Fintype` structure on `RaneyFussCatalanPath r n`. -/
noncomputable instance instFintypeRaneyFussCatalanPath (r n : ℕ) :
    Fintype (RaneyFussCatalanPath r n) :=
  Fintype.ofEquiv
    ((raneyStepLists r (r * n)).filter (IsRaneyFussCatalanPath r n))
    { toFun := fun x ↦ ⟨x.1, by exact (Finset.mem_filter.mp x.2).2⟩
      invFun := fun x ↦
        ⟨x.1, by exact Finset.mem_filter.mpr ⟨mem_raneyStepLists.mpr ⟨x.2.length_eq, x.2.1⟩, x.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Every `RaneyFussCatalanPath r n` type is finite. -/
instance instFiniteRaneyFussCatalanPath (r n : ℕ) : Finite (RaneyFussCatalanPath r n) :=
  inferInstance

section RaneyCycleProof

private def raneyStepWt (r : ℕ) {N : ℕ} (S : Finset (Fin N)) (i : Fin N) : ℤ :=
  1 - if i ∈ S then (r : ℤ) else 0

private def raneyPerWt (r : ℕ) {N : ℕ} [NeZero N] (S : Finset (Fin N)) (t : ℕ) : ℤ :=
  raneyStepWt r S ⟨t % N, Nat.mod_lt t (NeZero.pos N)⟩

private theorem raneyPerWt_zero (r : ℕ) {N : ℕ} [NeZero N] (S : Finset (Fin N)) :
    raneyPerWt r S 0 = 1 - if (0 : Fin N) ∈ S then (r : ℤ) else 0 := by
  have h0 : (⟨0 % N, Nat.mod_lt 0 (NeZero.pos N)⟩ : Fin N) = 0 := by ext; simp
  change raneyStepWt r S ⟨0 % N, Nat.mod_lt 0 (NeZero.pos N)⟩ = _
  rw [h0]; rfl

private def raneyPrefSum (r : ℕ) {N : ℕ} [NeZero N] (S : Finset (Fin N)) (m : ℕ) : ℤ :=
  ∑ t ∈ Finset.range m, raneyPerWt r S t

private def cycShift {N : ℕ} [NeZero N] (k : Fin N) (S : Finset (Fin N)) : Finset (Fin N) :=
  S.map (Equiv.subRight k).toEmbedding

private theorem mem_cycShift {N : ℕ} [NeZero N] (k : Fin N) (S : Finset (Fin N)) (j : Fin N) :
    j ∈ cycShift k S ↔ j + k ∈ S := by
  simp only [cycShift, Finset.mem_map, Equiv.toEmbedding_apply, Equiv.subRight_apply]
  exact ⟨fun ⟨a, ha, h⟩ ↦ by rwa [← h, sub_add_cancel],
    fun h ↦ ⟨j + k, h, add_sub_cancel_right j k⟩⟩

private theorem card_cycShift {N : ℕ} [NeZero N] (k : Fin N) (S : Finset (Fin N)) :
    (cycShift k S).card = S.card :=
  Finset.card_map _

private theorem cycShift_zero {N : ℕ} [NeZero N] (S : Finset (Fin N)) :
    cycShift 0 S = S := by ext j; simp [mem_cycShift]

private theorem cycShift_cycShift {N : ℕ} [NeZero N] (k₁ k₂ : Fin N) (S : Finset (Fin N)) :
    cycShift k₁ (cycShift k₂ S) = cycShift (k₁ + k₂) S := by
  ext j; simp [mem_cycShift, add_assoc]

private theorem sum_raneyStepWt {r n : ℕ} (S : Finset (Fin (r * n + 1))) (hS : S.card = n) :
    ∑ i : Fin (r * n + 1), raneyStepWt r S i = 1 := by
  simp only [raneyStepWt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, Finset.sum_ite_mem, Finset.univ_inter, hS]
  push_cast; ring

private theorem raneyPerWt_cycShift (r : ℕ) {N : ℕ} [NeZero N] (k : Fin N) (S : Finset (Fin N))
    (t : ℕ) : raneyPerWt r (cycShift k S) t = raneyPerWt r S (k.val + t) := by
  dsimp [raneyPerWt, raneyStepWt]
  have hmem : (⟨t % N, Nat.mod_lt t (NeZero.pos N)⟩ : Fin N) ∈ cycShift k S ↔
      (⟨(k.val + t) % N, Nat.mod_lt _ (NeZero.pos N)⟩ : Fin N) ∈ S := by
    rw [mem_cycShift]
    refine iff_of_eq (congrArg (· ∈ S) ?_)
    ext; simp [Fin.val_add, Nat.add_mod_mod, add_comm]
  simp only [hmem]

private theorem raneyPrefSum_cycShift (r : ℕ) {N : ℕ} [NeZero N] (k : Fin N) (S : Finset (Fin N))
    (d : ℕ) :
    raneyPrefSum r (cycShift k S) d = raneyPrefSum r S (k.val + d) - raneyPrefSum r S k.val := by
  dsimp [raneyPrefSum]
  rw [Finset.sum_range_add, add_sub_cancel_left]
  exact Finset.sum_congr rfl fun t _ ↦ raneyPerWt_cycShift r k S t

private theorem raneyPrefSum_add_period {r n : ℕ} (S : Finset (Fin (r * n + 1))) (hS : S.card = n)
    (m : ℕ) :
    raneyPrefSum r S (m + (r * n + 1)) = raneyPrefSum r S m + 1 := by
  dsimp [raneyPrefSum]
  rw [Finset.sum_range_add]
  refine congrArg (∑ x ∈ Finset.range m, raneyPerWt r S x + ·) ?_
  have hN : 0 < r * n + 1 := Nat.succ_pos _
  let m0 : Fin (r * n + 1) := ⟨m % (r * n + 1), Nat.mod_lt m hN⟩
  have hcongr : ∑ t : Fin (r * n + 1), raneyPerWt r S (m + t.val) =
      ∑ t : Fin (r * n + 1), raneyStepWt r S ((Equiv.addLeft m0) t) := by
    refine Finset.sum_congr rfl fun t _ ↦ congrArg (raneyStepWt r S) ?_
    ext; dsimp [m0]; rw [Fin.val_add, Nat.mod_add_mod]
  rw [← Fin.sum_univ_eq_sum_range (fun t ↦ raneyPerWt r S (m + t)) (r * n + 1), hcongr,
    Equiv.sum_comp (Equiv.addLeft m0) (raneyStepWt r S), sum_raneyStepWt S hS]

private def IsRaneyGood (r : ℕ) {N : ℕ} [NeZero N] (S : Finset (Fin N)) : Prop :=
  ∀ d, 1 ≤ d → d ≤ N → 1 ≤ raneyPrefSum r S d

private instance instDecidableIsRaneyGood (r : ℕ) {N : ℕ} [NeZero N] (S : Finset (Fin N)) :
    Decidable (IsRaneyGood r S) := by
  unfold IsRaneyGood; infer_instance

private theorem exists_last_min (f : ℕ → ℤ) :
    ∀ m : ℕ, ∃ k ≤ m, (∀ i ≤ k, f k ≤ f i) ∧ (∀ i, k < i → i ≤ m → f k < f i)
  | 0 => by
    refine ⟨0, le_rfl, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero => exact le_rfl
      | succ i => omega
    · intro i h1 h2; omega
  | m + 1 => by
    obtain ⟨k, hkm, hle, hlt⟩ := exists_last_min f m
    have hall : ∀ i ≤ m, f k ≤ f i := fun i hi ↦
      if hik : i ≤ k then hle i hik else (hlt i (by omega) hi).le
    rcases le_or_gt (f (m + 1)) (f k) with hnew | hold
    · refine ⟨m + 1, le_rfl, ?_, ?_⟩
      · intro i hi
        rcases eq_or_lt_of_le hi with rfl | him
        · exact le_rfl
        · exact hnew.trans (hall i (by omega))
      · intro i h1 h2; omega
    · refine ⟨k, by omega, hle, ?_⟩
      intro i hki hi
      rcases eq_or_lt_of_le hi with rfl | him
      · exact hold
      · exact hlt i hki (by omega)

private theorem isRaneyGood_cycShift_iff {r n : ℕ} (S : Finset (Fin (r * n + 1))) (hS : S.card = n)
    (k : Fin (r * n + 1)) :
    IsRaneyGood r (cycShift k S) ↔
      (∀ i ≤ k.val, raneyPrefSum r S k.val ≤ raneyPrefSum r S i) ∧
        (∀ i, k.val < i → i ≤ r * n → raneyPrefSum r S k.val < raneyPrefSum r S i) := by
  let N := r * n + 1
  constructor
  · intro hgood
    refine ⟨fun i hik ↦ ?_, fun i hki hi ↦ ?_⟩
    · rcases eq_or_lt_of_le hik with rfl | hlt
      · exact le_rfl
      · have h := hgood (i + N - k.val) (by omega) (by omega)
        rw [raneyPrefSum_cycShift, show k.val + (i + N - k.val) = i + N by omega,
          raneyPrefSum_add_period S hS i] at h
        omega
    · have h := hgood (i - k.val) (by omega) (by omega)
      rw [raneyPrefSum_cycShift, show k.val + (i - k.val) = i by omega] at h
      omega
  · rintro ⟨hle, hlt⟩ d hd1 hd2
    rw [raneyPrefSum_cycShift]
    by_cases hbound : k.val + d ≤ r * n
    · have h := hlt (k.val + d) (by omega) hbound; omega
    · have h := hle (k.val + d - N) (by omega)
      have hper := raneyPrefSum_add_period S hS (k.val + d - N)
      rw [show k.val + d - N + N = k.val + d by omega] at hper
      omega

private theorem eq_of_isRaneyGood_cycShift {r n : ℕ} {S : Finset (Fin (r * n + 1))}
    (hS : S.card = n) {k₁ k₂ : Fin (r * n + 1)}
    (h₁ : IsRaneyGood r (cycShift k₁ S)) (h₂ : IsRaneyGood r (cycShift k₂ S)) : k₁ = k₂ := by
  obtain ⟨hle₁, hlt₁⟩ := (isRaneyGood_cycShift_iff S hS k₁).mp h₁
  obtain ⟨hle₂, hlt₂⟩ := (isRaneyGood_cycShift_iff S hS k₂).mp h₂
  ext
  rcases lt_trichotomy k₁.val k₂.val with h12 | heq | h21
  · have ha := hlt₁ k₂.val h12 (by omega); have hb := hle₂ k₁.val h12.le; omega
  · exact heq
  · have ha := hlt₂ k₁.val h21 (by omega); have hb := hle₁ k₂.val h21.le; omega

private theorem card_goodRaneyWords (r n : ℕ) :
    (((Finset.univ : Finset (Fin (r * n + 1))).powersetCard n).filter (IsRaneyGood r)).card =
      Nat.raneyCatalan r n := by
  let N := r * n + 1
  let W := (Finset.univ : Finset (Fin N)).powersetCard n
  let GoodW := W.filter (IsRaneyGood r)
  let Φ : GoodW × Fin N → W := fun p ↦
    ⟨cycShift p.2 p.1.1, Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, (card_cycShift p.2 p.1.1).trans
        (Finset.mem_powersetCard.mp (Finset.mem_filter.mp p.1.2).1).2⟩⟩
  have hbij : Function.Bijective Φ := by
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨S₁, hS₁⟩, k₁⟩ ⟨⟨S₂, hS₂⟩, k₂⟩ hEq
      have hval : cycShift k₁ S₁ = cycShift k₂ S₂ := Subtype.ext_iff.mp hEq
      obtain ⟨hS₁W, hS₁G⟩ := Finset.mem_filter.mp hS₁
      obtain ⟨_, hS₂G⟩ := Finset.mem_filter.mp hS₂
      have hcard₁ : S₁.card = n := (Finset.mem_powersetCard.mp hS₁W).2
      have hsh : cycShift (k₁ - k₂) S₁ = S₂ := by
        have h := congrArg (cycShift (-k₂)) hval
        rwa [cycShift_cycShift, cycShift_cycShift, neg_add_cancel, cycShift_zero,
          add_comm (-k₂) k₁, ← sub_eq_add_neg] at h
      have hk_eq : k₁ - k₂ = 0 :=
        eq_of_isRaneyGood_cycShift hcard₁ (hsh.symm ▸ hS₂G) ((cycShift_zero S₁).symm ▸ hS₁G)
      have hk : k₁ = k₂ := sub_eq_zero.mp hk_eq
      subst hk; rw [sub_self, cycShift_zero] at hsh; subst hsh; rfl
    · rintro ⟨T, hTW⟩
      have hcardT : T.card = n := (Finset.mem_powersetCard.mp hTW).2
      obtain ⟨k, hkm, hle, hlt⟩ := exists_last_min (raneyPrefSum r T) (r * n)
      let k₀ : Fin N := ⟨k, by omega⟩
      have hk₀G : IsRaneyGood r (cycShift k₀ T) :=
        (isRaneyGood_cycShift_iff T hcardT k₀).mpr ⟨hle, hlt⟩
      have hk₀W : cycShift k₀ T ∈ W :=
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (card_cycShift k₀ T).trans hcardT⟩
      refine ⟨(⟨cycShift k₀ T, Finset.mem_filter.mpr ⟨hk₀W, hk₀G⟩⟩, -k₀), ?_⟩
      ext1; dsimp [Φ]; rw [cycShift_cycShift, neg_add_cancel, cycShift_zero]
  have hcard_prod := Fintype.card_of_bijective hbij
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, Fintype.card_fin] at hcard_prod
  have hW : W.card = N.choose n := by simp [W]
  have hmul : N * GoodW.card = N * Nat.raneyCatalan r n := by
    rw [mul_comm N GoodW.card, hcard_prod, hW, ← Nat.mul_raneyCatalan_eq_choose r n]
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos _) hmul

private def succEmb (M : ℕ) : Fin M ↪ Fin (M + 1) :=
  ⟨Fin.succ, Fin.succ_injective M⟩

private theorem count_ofFn {α : Type*} [DecidableEq α] :
    ∀ {M : ℕ} (f : Fin M → α) (x : α),
      (List.ofFn f).count x = (Finset.univ.filter fun j : Fin M ↦ f j = x).card
  | 0, _, _ => by simp
  | M + 1, f, x => by
    have hcard_sum :
        (Finset.univ.filter fun j : Fin (M + 1) ↦ f j = x).card =
          (Finset.univ.filter fun i : Fin M ↦ f i.succ = x).card +
            if f 0 = x then 1 else 0 := by
      have huniv : (Finset.univ : Finset (Fin (M + 1))) =
          insert 0 (Finset.univ.map (succEmb M)) := by
        ext j; refine Fin.cases (by simp) (fun i ↦ by simp [succEmb]) j
      have hnotMem : (0 : Fin (M + 1)) ∉
          (Finset.univ.map (succEmb M)).filter (fun j ↦ f j = x) := by simp [succEmb]
      have hmap : (Finset.univ.map (succEmb M)).filter (fun j ↦ f j = x) =
          (Finset.univ.filter fun i : Fin M ↦ f i.succ = x).map (succEmb M) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and, succEmb,
          Function.Embedding.coeFn_mk]
        exact ⟨fun ⟨⟨i, h⟩, hi⟩ ↦ ⟨i, h ▸ hi, h⟩, fun ⟨i, hi, h⟩ ↦ ⟨⟨i, h⟩, h ▸ hi⟩⟩
      rw [huniv, Finset.filter_insert]
      split_ifs with h0
      · rw [Finset.card_insert_of_notMem hnotMem, hmap, Finset.card_map]
      · rw [hmap, Finset.card_map, add_zero]
    rw [List.ofFn_succ, List.count_cons, count_ofFn (fun i ↦ f i.succ) x, hcard_sum]
    by_cases h0 : f 0 = x <;> simp [h0]

private theorem zero_notMem_of_isRaneyGood {r n : ℕ} (hr : 1 ≤ r)
    {S : Finset (Fin (r * n + 1))} (hgood : IsRaneyGood r S) : (0 : Fin (r * n + 1)) ∉ S := by
  intro h0
  have h1 := hgood 1 le_rfl (Nat.succ_le_succ (Nat.zero_le _))
  unfold raneyPrefSum at h1
  rw [Finset.sum_range_one, raneyPerWt_zero, ite_eq_left h0] at h1
  omega

/-- **Raney's Fuss–Catalan Lattice Path Enumeration.** For every integer `r ≥ 1` and `n : ℕ`, the
number of lattice paths from `(0, 0)` to `(r * n, 0)` consisting of `(r - 1) * n` up steps
`(1, 1)` and `n` down steps `(1, 1 - r)` that never go below the `x`-axis equals the Raney
Fuss–Catalan number `Nat.raneyCatalan r n`. -/
theorem card_raneyFussCatalanPath {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    Fintype.card (RaneyFussCatalanPath r n) = Nat.raneyCatalan r n := by
  let N := r * n + 1
  let M := r * n
  let up : ℤ × ℤ := (1, 1)
  let dn : ℤ × ℤ := (1, 1 - (r : ℤ))
  have hne : up ≠ dn := fun h ↦ by have h2 := congrArg Prod.snd h; dsimp [up, dn] at h2; omega
  let GoodW := ((Finset.univ : Finset (Fin N)).powersetCard n).filter (IsRaneyGood r)
  let toPath : GoodW → RaneyFussCatalanPath r n := fun ⟨S, hS⟩ ↦ by
    let f : Fin M → ℤ × ℤ := fun j ↦ if j.succ ∈ S then dn else up
    refine ⟨List.ofFn f, ?_⟩
    obtain ⟨hSW, hSG⟩ := Finset.mem_filter.mp hS
    have hScard : S.card = n := (Finset.mem_powersetCard.mp hSW).2
    have h0 : (0 : Fin N) ∉ S := zero_notMem_of_isRaneyGood hr hSG
    have hdn_filter : (Finset.univ.filter fun j : Fin M ↦ f j = dn).card = n := by
      have hmap : ((Finset.univ.filter fun j : Fin M ↦ f j = dn).map (succEmb M)) = S := by
        ext y
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, succEmb,
          Function.Embedding.coeFn_mk, f]
        constructor
        · rintro ⟨j, hj, rfl⟩
          by_cases hmem : j.succ ∈ S
          · exact hmem
          · simp [hmem, hne] at hj
        · intro hy
          have hy0 : y ≠ 0 := fun hy0 ↦ h0 (hy0 ▸ hy)
          refine ⟨y.pred hy0, ?_, Fin.succ_pred y hy0⟩
          rw [Fin.succ_pred y hy0, ite_eq_left hy]
      rw [← Finset.card_map (succEmb M), hmap, hScard]
    have hup_filter : (Finset.univ.filter fun j : Fin M ↦ f j = up).card = (r - 1) * n := by
      have hdisj : Disjoint (Finset.univ.filter fun j : Fin M ↦ f j = dn)
          (Finset.univ.filter fun j : Fin M ↦ f j = up) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (h2.symm.trans h1)
      have hunion : (Finset.univ.filter fun j : Fin M ↦ f j = dn) ∪
          (Finset.univ.filter fun j : Fin M ↦ f j = up) = Finset.univ := by
        ext j; by_cases hj : j.succ ∈ S <;> simp [f, hj]
      have hcard_u := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, Fintype.card_fin, hdn_filter] at hcard_u
      have hmul : (r - 1) * n + n = M := by
        calc (r - 1) * n + n = (r - 1 + 1) * n := by ring
          _ = r * n := by rw [Nat.sub_add_cancel hr]
      omega
    have hpref : ∀ i (hi : i ≤ M),
        (latticeEndpoint ((List.ofFn f).take i)).2 = raneyPrefSum r S (i + 1) - 1 := by
      intro i hi
      have hi_len : i ≤ (List.ofFn f).length := by simpa using hi
      rw [snd_latticeEndpoint_take (List.ofFn f) hi_len]
      unfold raneyPrefSum
      rw [Finset.sum_range_succ']
      have h0wt : raneyPerWt r S 0 = 1 := by
        rw [raneyPerWt_zero, ite_eq_right h0, sub_zero]
      rw [h0wt, add_sub_cancel_right,
        ← Fin.sum_univ_eq_sum_range (fun j ↦ raneyPerWt r S (j + 1)) i]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      let jm : Fin M := ⟨j.val, lt_of_lt_of_le j.isLt hi⟩
      have hmod : (j.val + 1) % N = j.val + 1 := Nat.mod_eq_of_lt (by omega)
      have hfin : (⟨(j.val + 1) % N, Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin N) = jm.succ := by
        ext; simp [jm, hmod]
      simp only [List.getElem_ofFn, f, raneyPerWt, raneyStepWt, hfin]
      change (if jm.succ ∈ S then dn else up).2 = 1 - if jm.succ ∈ S then (r : ℤ) else 0
      by_cases hmem : jm.succ ∈ S <;> simp [hmem, dn, up]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro s hs
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hs
      by_cases hj : j.succ ∈ S <;> simp [f, hj, dn, up]
    · rw [count_ofFn, hup_filter]
    · rw [count_ofFn, hdn_filter]
    · ext
      · have hx := fst_latticeEndpoint_take (List.ofFn f) le_rfl
        rw [List.take_length] at hx
        have hsum1 : ∑ j : Fin (List.ofFn f).length, ((List.ofFn f)[j.val]).1 =
            ((List.ofFn f).length : ℤ) := by
          have h1 : ∀ j : Fin (List.ofFn f).length, ((List.ofFn f)[j.val]).1 = 1 := fun j ↦ by
            simp only [List.getElem_ofFn]
            change (if (⟨j.val, by simpa using j.isLt⟩ : Fin M).succ ∈ S then dn else up).1 = 1
            split_ifs <;> rfl
          rw [Finset.sum_congr rfl fun j _ ↦ h1 j]
          simp
        rw [hx, hsum1, List.length_ofFn]
        simp [M]
      · have hy := hpref M le_rfl
        have htake : (List.ofFn f).take M = List.ofFn f := List.take_of_length_le (by simp)
        rw [htake] at hy
        have htot := raneyPrefSum_add_period S hScard 0
        simp only [zero_add, raneyPrefSum, Finset.range_zero, Finset.sum_empty] at htot
        change (latticeEndpoint (List.ofFn f)).2 = 0
        rw [hy]; unfold raneyPrefSum; rw [htot, sub_self]
    · intro i hi
      rw [List.length_ofFn] at hi; rw [hpref i hi]
      have hg := hSG (i + 1) (Nat.succ_pos i) (Nat.succ_le_succ hi)
      omega
  have hbij : Function.Bijective toPath := by
    refine ⟨?_, ?_⟩
    · rintro ⟨S₁, hS₁⟩ ⟨S₂, hS₂⟩ hEq
      have hlist : (toPath ⟨S₁, hS₁⟩).1 = (toPath ⟨S₂, hS₂⟩).1 := Subtype.ext_iff.mp hEq
      have h0₁ : (0 : Fin N) ∉ S₁ := zero_notMem_of_isRaneyGood hr (Finset.mem_filter.mp hS₁).2
      have h0₂ : (0 : Fin N) ∉ S₂ := zero_notMem_of_isRaneyGood hr (Finset.mem_filter.mp hS₂).2
      ext1; ext y
      by_cases hy0 : y = 0
      · subst hy0; simp [h0₁, h0₂]
      · let j : Fin M := y.pred hy0
        have hj := congrArg (fun l : List (ℤ × ℤ) ↦ l[j.val]?) hlist
        simp only [toPath, List.getElem?_ofFn, Fin.is_lt, ↓reduceDIte, Fin.eta, Option.some.injEq]
          at hj
        rw [Fin.succ_pred y hy0] at hj
        by_cases h1 : y ∈ S₁ <;> by_cases h2 : y ∈ S₂
        · simp [h1, h2]
        · simp [h1, h2, hne.symm] at hj
        · simp [h1, h2, hne] at hj
        · simp [h1, h2]
    · rintro ⟨steps, hpath⟩
      have hlen : steps.length = M := hpath.length_eq
      let S : Finset (Fin N) :=
        (Finset.univ.filter fun j : Fin M ↦ steps[j.val]'(by omega) = dn).map (succEmb M)
      have h0S : (0 : Fin N) ∉ S := by simp [S, succEmb]
      have hmemS_iff : ∀ j : Fin M, j.succ ∈ S ↔ steps[j.val]'(by omega) = dn := by
        intro j; simp [S, succEmb]
      have hlist_eq : List.ofFn (fun j : Fin M ↦ if j.succ ∈ S then dn else up) = steps := by
        refine List.ext_getElem (by simp [hlen]) fun i hi1 hi2 ↦ ?_
        simp only [List.getElem_ofFn]
        let jm : Fin M := ⟨i, by simpa using hi1⟩
        rcases hpath.1 steps[i] (List.getElem_mem hi2) with hup | hdn
        · have hnot : steps[jm.val]'(by omega) ≠ dn := hup ▸ hne
          rw [ite_eq_right (mt (hmemS_iff jm).mp hnot)]; exact hup.symm
        · rw [ite_eq_left ((hmemS_iff jm).mpr hdn)]; exact hdn.symm
      have hScard : S.card = n := by
        have hc := hpath.2.2.1
        rw [← hlist_eq, count_ofFn] at hc
        have hfilt : (Finset.univ.filter fun j : Fin M ↦
            (if j.succ ∈ S then dn else up) = dn) =
            Finset.univ.filter fun j : Fin M ↦ steps[j.val]'(by omega) = dn := by
          ext j; by_cases hj : j.succ ∈ S <;> simp [hj, hne, ← hmemS_iff j]
        rw [hfilt] at hc
        simpa [S] using hc
      have hSG : IsRaneyGood r S := by
        intro d hd1 hd2
        let i := d - 1
        have hiM : i ≤ M := by omega
        have hi_len : i ≤ (List.ofFn fun j : Fin M ↦ if j.succ ∈ S then dn else up).length := by
          simpa using hiM
        have hd_eq : d = i + 1 := by omega
        rw [hd_eq]
        have h0wt : raneyPerWt r S 0 = 1 := by
          rw [raneyPerWt_zero, ite_eq_right h0S, sub_zero]
        have hpref : raneyPrefSum r S (i + 1) = 1 + (latticeEndpoint (steps.take i)).2 := by
          rw [← hlist_eq, snd_latticeEndpoint_take _ hi_len]
          unfold raneyPrefSum
          rw [Finset.sum_range_succ', h0wt, add_comm _ 1,
            ← Fin.sum_univ_eq_sum_range (fun j ↦ raneyPerWt r S (j + 1)) i]
          refine congrArg (1 + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
          let jm : Fin M := ⟨j.val, lt_of_lt_of_le j.isLt hiM⟩
          have hmod : (j.val + 1) % N = j.val + 1 := Nat.mod_eq_of_lt (by omega)
          have hfin : (⟨(j.val + 1) % N, Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin N) = jm.succ := by
            ext; simp [jm, hmod]
          simp only [List.getElem_ofFn, raneyPerWt, raneyStepWt, hfin]
          change 1 - (if jm.succ ∈ S then (r : ℤ) else 0) = (if jm.succ ∈ S then dn else up).2
          by_cases hmem : jm.succ ∈ S <;> simp [hmem, dn, up]
        have habove := hpath.2.2.2.2 i (by omega)
        omega
      have hSW : S ∈ GoodW :=
        Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard⟩, hSG⟩
      exact ⟨⟨S, hSW⟩, Subtype.ext hlist_eq⟩
  rw [← Fintype.card_of_bijective hbij, Fintype.card_coe, card_goodRaneyWords r n]

/-- Binomial quotient form of Raney's lattice path count: for `1 ≤ r`,
`Fintype.card (RaneyFussCatalanPath r n) = (r * n + 1).choose n / (r * n + 1)`. -/
theorem card_raneyFussCatalanPath_eq_choose_div {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    Fintype.card (RaneyFussCatalanPath r n) = (r * n + 1).choose n / (r * n + 1) := by
  rw [card_raneyFussCatalanPath hr n, Nat.raneyCatalan_def]

end RaneyCycleProof

/-! ### 4. Compositional Reversions and Special Fuss–Catalan Riordan Arrays -/

/-- Linear coefficient `[X^1] (X * g_r(X)) = 1` is a unit in `R`. -/
theorem isUnit_coeff_one_X_mul_fussCatalanSeries (R : Type*) [CommRing R] (r : ℤ) :
    IsUnit (PowerSeries.coeff 1 (PowerSeries.X * fussCatalanSeries R r)) := by
  rw [PowerSeries.coeff_succ_X_mul 0, coeff_zero_fussCatalanSeries]; exact isUnit_one

/-- Linear coefficient `[X^1] (X * g_r(X)^r) = 1` is a unit in `R`. -/
theorem isUnit_coeff_one_X_mul_fussCatalanSeries_zpow (R : Type*) [CommRing R] (r : ℤ) :
    IsUnit (PowerSeries.coeff 1 (PowerSeries.X * ((fussCatalanUnit R r ^ r : R⟦X⟧ˣ) : R⟦X⟧))) := by
  have hc : PowerSeries.constantCoeff (((fussCatalanUnit R r ^ r : R⟦X⟧ˣ) : R⟦X⟧)) = 1 :=
    constantCoeff_val_zpow_eq_one (fussCatalanUnit R r) (by simp) r
  rw [PowerSeries.coeff_succ_X_mul 0, PowerSeries.coeff_zero_eq_constantCoeff_apply, hc]
  exact isUnit_one

/-- Generalized Bell Fuss–Catalan Riordan array `(g_r(X), X * g_r(X))` over any commutative ring
`R` and for all `r : ℤ`. -/
noncomputable def fussCatalanRiordan (R : Type*) [CommRing R] (r : ℤ) :
    Combinatorics.RiordanArray R where
  g := fussCatalanSeries R r
  f := PowerSeries.X * fussCatalanSeries R r
  isUnit_constantCoeff_g := by rw [constantCoeff_fussCatalanSeries]; exact isUnit_one
  constantCoeff_f := by simp
  isUnit_coeff_one_f := isUnit_coeff_one_X_mul_fussCatalanSeries R r

/-- Unfolding formula for `fussCatalanRiordan`. -/
theorem fussCatalanRiordan_def (R : Type*) [CommRing R] (r : ℤ) :
    fussCatalanRiordan R r =
      { g := fussCatalanSeries R r
        f := PowerSeries.X * fussCatalanSeries R r
        isUnit_constantCoeff_g := by rw [constantCoeff_fussCatalanSeries]; exact isUnit_one
        constantCoeff_f := by simp
        isUnit_coeff_one_f := isUnit_coeff_one_X_mul_fussCatalanSeries R r } :=
  rfl

/-- Column-`0` generating series of `fussCatalanRiordan R r`. -/
@[simp, grind =]
theorem fussCatalanRiordan_g (R : Type*) [CommRing R] (r : ℤ) :
    (fussCatalanRiordan R r).g = fussCatalanSeries R r := rfl

/-- Multiplier generating series of `fussCatalanRiordan R r`. -/
@[simp, grind =]
theorem fussCatalanRiordan_f (R : Type*) [CommRing R] (r : ℤ) :
    (fussCatalanRiordan R r).f = PowerSeries.X * fussCatalanSeries R r := rfl

/-- Every `fussCatalanRiordan R r` array is normalized (`g_r(0) = 1`). -/
theorem isNormalized_fussCatalanRiordan (R : Type*) [CommRing R] (r : ℤ) :
    (fussCatalanRiordan R r).IsNormalized := by
  rw [Combinatorics.RiordanArray.isNormalized_iff, fussCatalanRiordan_g,
    constantCoeff_fussCatalanSeries]

/-- At non-negative integer `r = (m : ℤ)`, `fussCatalanRiordan R (m : ℤ)` coincides with
`Combinatorics.RiordanArray.fussCatalan R m`. -/
@[simp]
theorem fussCatalanRiordan_natCast (R : Type*) [CommRing R] (m : ℕ) :
    fussCatalanRiordan R (m : ℤ) = Combinatorics.RiordanArray.fussCatalan R m := by
  ext : 1 <;> simp

/-- Ancillary Fuss–Catalan Riordan array `(g_r(X), X * g_r(X)^r)` for all `r : ℤ`. -/
noncomputable def preFussCatalanRiordan (R : Type*) [CommRing R] (r : ℤ) :
    Combinatorics.RiordanArray R where
  g := fussCatalanSeries R r
  f := PowerSeries.X * ((fussCatalanUnit R r ^ r : R⟦X⟧ˣ) : R⟦X⟧)
  isUnit_constantCoeff_g := by rw [constantCoeff_fussCatalanSeries]; exact isUnit_one
  constantCoeff_f := by simp
  isUnit_coeff_one_f := isUnit_coeff_one_X_mul_fussCatalanSeries_zpow R r

/-- Unfolding formula for `preFussCatalanRiordan`. -/
theorem preFussCatalanRiordan_def (R : Type*) [CommRing R] (r : ℤ) :
    preFussCatalanRiordan R r =
      { g := fussCatalanSeries R r
        f := PowerSeries.X * ((fussCatalanUnit R r ^ r : R⟦X⟧ˣ) : R⟦X⟧)
        isUnit_constantCoeff_g := by rw [constantCoeff_fussCatalanSeries]; exact isUnit_one
        constantCoeff_f := by simp
        isUnit_coeff_one_f := isUnit_coeff_one_X_mul_fussCatalanSeries_zpow R r } := rfl

/-- Column-`0` generating series of `preFussCatalanRiordan R r`. -/
@[simp, grind =]
theorem preFussCatalanRiordan_g (R : Type*) [CommRing R] (r : ℤ) :
    (preFussCatalanRiordan R r).g = fussCatalanSeries R r := rfl

/-- Multiplier generating series of `preFussCatalanRiordan R r`. -/
@[simp, grind =]
theorem preFussCatalanRiordan_f (R : Type*) [CommRing R] (r : ℤ) :
    (preFussCatalanRiordan R r).f =
      PowerSeries.X * ((fussCatalanUnit R r ^ r : R⟦X⟧ˣ) : R⟦X⟧) := rfl

/-- Every `preFussCatalanRiordan R r` array is normalized (`g_r(0) = 1`). -/
theorem isNormalized_preFussCatalanRiordan (R : Type*) [CommRing R] (r : ℤ) :
    (preFussCatalanRiordan R r).IsNormalized := by
  rw [Combinatorics.RiordanArray.isNormalized_iff, preFussCatalanRiordan_g,
    constantCoeff_fussCatalanSeries]

/-- Explicit inverse Riordan array `((1 + X)⁻¹, X * (1 + X)^{-r})` for all `r : ℤ`. -/
noncomputable def invPreFussCatalanRiordan (R : Type*) [CommRing R] (r : ℤ) :
    Combinatorics.RiordanArray R where
  g := (((oneAddXUnit R)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)
  f := PowerSeries.X * ((oneAddXUnit R ^ (-r) : R⟦X⟧ˣ) : R⟦X⟧)
  isUnit_constantCoeff_g := by simp
  constantCoeff_f := by simp
  isUnit_coeff_one_f := by
    rw [PowerSeries.coeff_succ_X_mul 0, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      constantCoeff_zpow_oneAddXUnit]
    exact isUnit_one

/-- Unfolding formula for `invPreFussCatalanRiordan`. -/
theorem invPreFussCatalanRiordan_def (R : Type*) [CommRing R] (r : ℤ) :
    invPreFussCatalanRiordan R r =
      { g := (((oneAddXUnit R)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)
        f := PowerSeries.X * ((oneAddXUnit R ^ (-r) : R⟦X⟧ˣ) : R⟦X⟧)
        isUnit_constantCoeff_g := by simp
        constantCoeff_f := by simp
        isUnit_coeff_one_f := by
          rw [PowerSeries.coeff_succ_X_mul 0, PowerSeries.coeff_zero_eq_constantCoeff_apply,
            constantCoeff_zpow_oneAddXUnit]
          exact isUnit_one } := rfl

/-- Column-`0` generating series of `invPreFussCatalanRiordan R r`. -/
@[simp, grind =]
theorem invPreFussCatalanRiordan_g (R : Type*) [CommRing R] (r : ℤ) :
    (invPreFussCatalanRiordan R r).g = (((oneAddXUnit R)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) := rfl

/-- Multiplier generating series of `invPreFussCatalanRiordan R r`. -/
@[simp, grind =]
theorem invPreFussCatalanRiordan_f (R : Type*) [CommRing R] (r : ℤ) :
    (invPreFussCatalanRiordan R r).f =
      PowerSeries.X * ((oneAddXUnit R ^ (-r) : R⟦X⟧ˣ) : R⟦X⟧) := rfl

/-- Every `invPreFussCatalanRiordan R r` array is normalized. -/
theorem isNormalized_invPreFussCatalanRiordan (R : Type*) [CommRing R] (r : ℤ) :
    (invPreFussCatalanRiordan R r).IsNormalized := by
  simp [Combinatorics.RiordanArray.isNormalized_iff]

/-- Substituting `X * g_{r-1}(X)⁻¹` into `g_r(X)` yields `g_{r-1}(X)`. -/
theorem subst_X_mul_inv_fussCatalanUnit (R : Type*) [CommRing R] (r : ℤ) :
    (fussCatalanSeries R r).subst
        (PowerSeries.X * (((fussCatalanUnit R (r - 1))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) =
      fussCatalanSeries R (r - 1) := by
  let G : R⟦X⟧ˣ := fussCatalanUnit R (r - 1)
  let v : R⟦X⟧ := PowerSeries.X * (((G)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)
  have hv0 : PowerSeries.constantCoeff v = 0 := by simp [v]
  have hunit : (G⁻¹ : R⟦X⟧ˣ) * (G ^ r : R⟦X⟧ˣ) = G ^ (r - 1) := by
    rw [← zpow_neg_one, ← zpow_add, show (-1 : ℤ) + r = r - 1 by omega]
  have hG : (G : R⟦X⟧) = 1 + v * ((G ^ r : R⟦X⟧ˣ) : R⟦X⟧) := by
    calc
      (G : R⟦X⟧) = 1 + PowerSeries.X * ((G ^ (r - 1) : R⟦X⟧ˣ) : R⟦X⟧) :=
        fussCatalanSeries_eq R (r - 1)
      _ = 1 + PowerSeries.X * (((G⁻¹ : R⟦X⟧ˣ) * (G ^ r : R⟦X⟧ˣ) : R⟦X⟧ˣ) : R⟦X⟧) := by rw [hunit]
      _ = 1 + v * ((G ^ r : R⟦X⟧ˣ) : R⟦X⟧) := by rw [Units.val_mul, ← mul_assoc]
  exact (eq_subst_fussCatalanSeries_of_eq r hv0 hG).symm

/-- **Compositional reversion of `X * g_r(X)`.** Over any commutative ring `R` and for every
`r : ℤ`, `\mathrm{Rev}\{X g_r(X)\} = X \cdot g_{r-1}(X)^{-1}`. -/
@[simp]
theorem substInv_X_mul_fussCatalanSeries (R : Type*) [CommRing R] (r : ℤ)
    (h : IsUnit (PowerSeries.coeff 1 (PowerSeries.X * fussCatalanSeries R r))) :
    (PowerSeries.X * fussCatalanSeries R r).substInvOfIsUnit h =
      PowerSeries.X * (((fussCatalanUnit R (r - 1))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) := by
  let v : R⟦X⟧ := PowerSeries.X * (((fussCatalanUnit R (r - 1))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)
  have hv : PowerSeries.HasSubst v := .of_constantCoeff_zero' (by simp [v])
  have hsub : (PowerSeries.X * fussCatalanSeries R r).subst v = PowerSeries.X := by
    rw [PowerSeries.subst_mul hv, PowerSeries.subst_X hv, subst_X_mul_inv_fussCatalanUnit R r]
    calc
      (PowerSeries.X * (((fussCatalanUnit R (r - 1))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) *
          fussCatalanSeries R (r - 1)
        = PowerSeries.X * ((((fussCatalanUnit R (r - 1))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) *
            ((fussCatalanUnit R (r - 1) : R⟦X⟧ˣ) : R⟦X⟧)) := by
          rw [mul_assoc, val_fussCatalanUnit]
      _ = PowerSeries.X := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
  exact (PowerSeries.eq_substInvOfIsUnit_of_subst_eq_X (PowerSeries.X * fussCatalanSeries R r)
    (by simp) h hv hsub).symm

/-- Multiplier series of `(fussCatalanRiordan R r)⁻¹`:
`((fussCatalanRiordan R r)⁻¹).f = X * g_{r-1}(X)⁻¹`. -/
theorem inv_fussCatalanRiordan_f (R : Type*) [CommRing R] (r : ℤ) :
    ((fussCatalanRiordan R r)⁻¹).f =
      PowerSeries.X * (((fussCatalanUnit R (r - 1))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) := by
  rw [Combinatorics.RiordanArray.inv_f]
  exact substInv_X_mul_fussCatalanSeries R r _

/-- Substituting `X * (1 + X)^{-r}` into `g_r(X)` recovers `1 + X` for all `r : ℤ` and any
commutative ring `R`. -/
theorem subst_X_mul_zpow_neg_fussCatalanSeries (R : Type*) [CommRing R] (r : ℤ) :
    (fussCatalanSeries R r).subst
        (PowerSeries.X * ((oneAddXUnit R ^ (-r) : R⟦X⟧ˣ) : R⟦X⟧)) =
      1 + PowerSeries.X := by
  let u : R⟦X⟧ := PowerSeries.X * ((oneAddXUnit R ^ (-r) : R⟦X⟧ˣ) : R⟦X⟧)
  have hu0 : PowerSeries.constantCoeff u = 0 := by simp [u]
  have hU : ((oneAddXUnit R : R⟦X⟧ˣ) : R⟦X⟧) = 1 + u * ((oneAddXUnit R ^ r : R⟦X⟧ˣ) : R⟦X⟧) := by
    dsimp [u]
    rw [mul_assoc, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, mul_one]
  exact (eq_subst_fussCatalanSeries_of_eq r hu0 hU).symm

/-- **Compositional reversion of `X * g_r(X)^r`.** Over any commutative ring `R` and for every
`r : ℤ`, `\mathrm{Rev}\{X g_r(X)^r\} = X (1 + X)^{-r}`. -/
@[simp]
theorem substInv_X_mul_fussCatalanSeries_zpow (R : Type*) [CommRing R] (r : ℤ)
    (h : IsUnit (PowerSeries.coeff 1
      (PowerSeries.X * ((fussCatalanUnit R r ^ r : R⟦X⟧ˣ) : R⟦X⟧)))) :
    (PowerSeries.X * ((fussCatalanUnit R r ^ r : R⟦X⟧ˣ) : R⟦X⟧)).substInvOfIsUnit h =
      PowerSeries.X * ((oneAddXUnit R ^ (-r) : R⟦X⟧ˣ) : R⟦X⟧) := by
  let u : R⟦X⟧ := PowerSeries.X * ((oneAddXUnit R ^ (-r) : R⟦X⟧ˣ) : R⟦X⟧)
  have hu : PowerSeries.HasSubst u := .of_constantCoeff_zero' (by simp [u])
  have hpow : (((fussCatalanUnit R r ^ r : R⟦X⟧ˣ) : R⟦X⟧)).subst u =
      ((oneAddXUnit R ^ r : R⟦X⟧ˣ) : R⟦X⟧) :=
    subst_val_zpow (fussCatalanUnit R r) r hu <| by
      rw [val_fussCatalanUnit, subst_X_mul_zpow_neg_fussCatalanSeries, val_oneAddXUnit]
  have hsub : (PowerSeries.X * ((fussCatalanUnit R r ^ r : R⟦X⟧ˣ) : R⟦X⟧)).subst u =
      PowerSeries.X := by
    rw [PowerSeries.subst_mul hu, PowerSeries.subst_X hu, hpow]
    dsimp [u]
    rw [mul_assoc, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, mul_one]
  exact (PowerSeries.eq_substInvOfIsUnit_of_subst_eq_X _ (by simp) h hu hsub).symm

/-- Left inverse relation `invPreFussCatalanRiordan R r * preFussCatalanRiordan R r = 1`. -/
theorem invPreFussCatalanRiordan_mul_preFussCatalanRiordan (R : Type*) [CommRing R] (r : ℤ) :
    invPreFussCatalanRiordan R r * preFussCatalanRiordan R r = 1 := by
  have hu : PowerSeries.HasSubst (invPreFussCatalanRiordan R r).f :=
    (invPreFussCatalanRiordan R r).hasSubst_f
  ext : 1
  · rw [Combinatorics.RiordanArray.mul_g, Combinatorics.RiordanArray.one_g,
      invPreFussCatalanRiordan_g, preFussCatalanRiordan_g, invPreFussCatalanRiordan_f,
      subst_X_mul_zpow_neg_fussCatalanSeries, ← val_oneAddXUnit, ← Units.val_mul, inv_mul_cancel,
      Units.val_one]
  · rw [Combinatorics.RiordanArray.mul_f, Combinatorics.RiordanArray.one_f,
      preFussCatalanRiordan_f, PowerSeries.subst_mul hu, PowerSeries.subst_X hu]
    have hpow : (((fussCatalanUnit R r ^ r : R⟦X⟧ˣ) : R⟦X⟧)).subst
        (invPreFussCatalanRiordan R r).f = ((oneAddXUnit R ^ r : R⟦X⟧ˣ) : R⟦X⟧) :=
      subst_val_zpow (fussCatalanUnit R r) r hu <| by
        rw [val_fussCatalanUnit, invPreFussCatalanRiordan_f,
          subst_X_mul_zpow_neg_fussCatalanSeries, val_oneAddXUnit]
    rw [hpow, invPreFussCatalanRiordan_f, mul_assoc, ← Units.val_mul, ← zpow_add,
      neg_add_cancel, zpow_zero, Units.val_one, mul_one]

/-- Right inverse relation `preFussCatalanRiordan R r * invPreFussCatalanRiordan R r = 1`. -/
theorem preFussCatalanRiordan_mul_invPreFussCatalanRiordan (R : Type*) [CommRing R] (r : ℤ) :
    preFussCatalanRiordan R r * invPreFussCatalanRiordan R r = 1 :=
  mul_eq_one_comm.mp (invPreFussCatalanRiordan_mul_preFussCatalanRiordan R r)

/-- Exact Riordan group inverse `(preFussCatalanRiordan R r)⁻¹ = invPreFussCatalanRiordan R r`. -/
@[simp]
theorem inv_preFussCatalanRiordan (R : Type*) [CommRing R] (r : ℤ) :
    (preFussCatalanRiordan R r)⁻¹ = invPreFussCatalanRiordan R r :=
  inv_eq_of_mul_eq_one_left (invPreFussCatalanRiordan_mul_preFussCatalanRiordan R r)

/-- Exact Riordan group inverse `(invPreFussCatalanRiordan R r)⁻¹ = preFussCatalanRiordan R r`. -/
@[simp]
theorem inv_invPreFussCatalanRiordan (R : Type*) [CommRing R] (r : ℤ) :
    (invPreFussCatalanRiordan R r)⁻¹ = preFussCatalanRiordan R r :=
  inv_eq_of_mul_eq_one_right (invPreFussCatalanRiordan_mul_preFussCatalanRiordan R r)

/-- **$A$-series of the generalized Fuss–Catalan Bell array.** Over any commutative ring `R` and
for all `r : ℤ`, `(fussCatalanRiordan R r).aSeries = fussCatalanSeries R (r - 1)`. -/
@[simp]
theorem aSeries_fussCatalanRiordan (R : Type*) [CommRing R] (r : ℤ) :
    (fussCatalanRiordan R r).aSeries = fussCatalanSeries R (r - 1) := by
  have hX := (fussCatalanRiordan R r).inv_f_mul_aSeries_eq_X
  rw [inv_fussCatalanRiordan_f, mul_assoc] at hX
  have hsh := congrArg PowerSeries.shift hX
  rw [PowerSeries.shift_X_mul, PowerSeries.shift_X] at hsh
  have hmul := congrArg (((fussCatalanUnit R (r - 1) : R⟦X⟧ˣ) : R⟦X⟧) * ·) hsh
  rwa [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul, mul_one,
    val_fussCatalanUnit] at hmul

/-- **$A$-series of `(g_r(X), X * g_r(X)^r)`.** Over any commutative ring `R` and for all `r : ℤ`,
`(preFussCatalanRiordan R r).aSeries = (1 + X)^r`. -/
@[simp]
theorem aSeries_preFussCatalanRiordan (R : Type*) [CommRing R] (r : ℤ) :
    (preFussCatalanRiordan R r).aSeries = ((oneAddXUnit R ^ r : R⟦X⟧ˣ) : R⟦X⟧) := by
  have hX := (preFussCatalanRiordan R r).inv_f_mul_aSeries_eq_X
  rw [inv_preFussCatalanRiordan, invPreFussCatalanRiordan_f, mul_assoc] at hX
  have hsh := congrArg PowerSeries.shift hX
  rw [PowerSeries.shift_X_mul, PowerSeries.shift_X] at hsh
  have hmul := congrArg (((oneAddXUnit R ^ r : R⟦X⟧ˣ) : R⟦X⟧) * ·) hsh
  rwa [← mul_assoc, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one,
    one_mul, mul_one] at hmul

/-- **$Z$-series of `(g_r(X), X * g_r(X)^r)`.** Over any commutative ring `R` and for all `r : ℤ`,
`(preFussCatalanRiordan R r).zSeries _ = (1 + X)^{r - 1}`. -/
@[simp]
theorem zSeries_preFussCatalanRiordan (R : Type*) [CommRing R] (r : ℤ)
    (hD : (preFussCatalanRiordan R r).IsNormalized) :
    (preFussCatalanRiordan R r).zSeries hD = ((oneAddXUnit R ^ (r - 1) : R⟦X⟧ˣ) : R⟦X⟧) := by
  have hz := (preFussCatalanRiordan R r).zSeries_mul_shift_inv_f hD
  rw [inv_preFussCatalanRiordan, invPreFussCatalanRiordan_f, invPreFussCatalanRiordan_g,
    PowerSeries.shift_X_mul] at hz
  have h1g : 1 - (((oneAddXUnit R)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) =
      PowerSeries.X * (((oneAddXUnit R)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) := by
    have hmul : (1 - (((oneAddXUnit R)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) *
        ((oneAddXUnit R : R⟦X⟧ˣ) : R⟦X⟧) = PowerSeries.X := by
      rw [sub_mul, one_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, val_oneAddXUnit,
        add_sub_cancel_left]
    have hinv := congrArg (· * (((oneAddXUnit R)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) hmul
    rwa [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one] at hinv
  rw [h1g, PowerSeries.shift_X_mul] at hz
  have hmul := congrArg (· * ((oneAddXUnit R ^ r : R⟦X⟧ˣ) : R⟦X⟧)) hz
  rwa [mul_assoc, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, mul_one,
    ← Units.val_mul, ← zpow_neg_one, ← zpow_add, show (-1 : ℤ) + r = r - 1 by omega] at hmul

end Papers.arxiv_2505_16718
