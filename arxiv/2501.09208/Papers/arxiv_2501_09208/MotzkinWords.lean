module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Krattenthaler, "Refined
   enumeration of two-rowed set-valued standard tableaux via two-coloured Motzkin paths",
   arXiv:2501.09208v2, https://arxiv.org/abs/2501.09208. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_09208.TableauxMotzkin
public import TauCeti.RingTheory.LaurentSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Binomial

/-!
# Motzkin Words, Functional Equations (3.2)–(3.3), and Tableau–Path Bridge

This file formalizes the word-level combinatorics and base generating functions of Section 3 of
Krattenthaler's *Refined enumeration of two-rowed set-valued standard tableaux via two-coloured
Motzkin paths* (`arXiv:2501.09208v2`), together with generalized binomial / reciprocal factorial
helpers and the generating-function bridge to Section 2 (`TableauxMotzkin.lean`) paths and
tableaux.

## Main declarations

* `Papers.arxiv_2501_09208.zchoose`, `Papers.arxiv_2501_09208.invFact`: generalized binomial
  coefficients and reciprocal factorials vanishing at negative denominators.
* `Papers.arxiv_2501_09208.MotzkinLetter`, `Papers.arxiv_2501_09208.IsExcursionWord`,
  `Papers.arxiv_2501_09208.IsNoUmberZeroExcursion`,
  `Papers.arxiv_2501_09208.IsAdmissibleMotzkinWord`: word-level two-coloured Motzkin paths.
* `Papers.arxiv_2501_09208.motzkinGF`, `Papers.arxiv_2501_09208.motzkinNoUmberZeroGF`,
  `Papers.arxiv_2501_09208.admissibleMotzkinGF`: formal power series generating functions, with
  `admissibleMotzkinGF_coeff_eq_sum_admissibleMotzkinPath` bridging to Section 2 paths/tableaux.
* `Papers.arxiv_2501_09208.motzkinGF_eq`,
  `Papers.arxiv_2501_09208.motzkinNoUmberZeroGF_mul_eq_one`,
  `Papers.arxiv_2501_09208.motzkinNoUmberZeroGF_eq_div`: functional equations `(3.2)`–`(3.3)`
  and identities `(3.6)`–`(3.8)`.
* `Papers.arxiv_2501_09208.invOneSubMulX`, `Papers.arxiv_2501_09208.geomSumGF`: formal
  geometric series helpers.

## Source correspondence

In `main.tex` (`arXiv:2501.09208v2`):
* Section 3, Eq. (3.1)–(3.3): `motzkinGF`, `motzkinGF_eq`, `motzkinNoUmberZeroGF`,
  `motzkinNoUmberZeroGF_mul_eq_one`, `motzkinNoUmberZeroGF_eq_div`, `admissibleMotzkinGF`.
* Section 3, Eq. (3.6)–(3.8): `motzkinGF_sub_x_rel`, `motzkinGF_sub_y_rel`,
  `one_sub_one_sub_x_mul_motzkinGF`.
-/

public section

namespace Papers.arxiv_2501_09208

open HahnSeries PowerSeries
open scoped LaurentSeries PowerSeries

/-! ### Generalized binomial coefficients and reciprocal factorials -/

/-- Integer-indexed generalized binomial coefficient, returning `0` when the bottom argument is
negative and `Ring.choose a b.toNat` otherwise. -/
def zchoose (a b : ℤ) : ℤ :=
  if b < 0 then 0 else Ring.choose a b.toNat

/-- Definitional unfolding of `zchoose`. -/
theorem zchoose_def (a b : ℤ) :
    zchoose a b = if b < 0 then 0 else Ring.choose a b.toNat := by rfl

/-- `zchoose a b` vanishes whenever `b < 0`. -/
@[simp, grind =]
theorem zchoose_of_neg {a b : ℤ} (hb : b < 0) : zchoose a b = 0 := by
  simp [zchoose, hb]

/-- On nonnegative integers, `zchoose` agrees with `Nat.choose`. -/
@[simp, grind =]
theorem zchoose_natCast_natCast (n k : ℕ) :
    zchoose (n : ℤ) (k : ℤ) = (Nat.choose n k : ℤ) := by
  simp [zchoose, Ring.choose_natCast]

/-- `zchoose a 0 = 1` for every integer `a`. -/
@[simp, grind =]
theorem zchoose_zero_right (a : ℤ) : zchoose a 0 = 1 := by
  simp [zchoose]

/-- `zchoose a 1 = a` for every integer `a`. -/
@[simp, grind =]
theorem zchoose_one_right (a : ℤ) : zchoose a 1 = a := by
  simp [zchoose]

/-- Unconditional Pascal identity for integer-indexed binomial coefficients. -/
theorem zchoose_succ_succ (a b : ℤ) :
    zchoose (a + 1) (b + 1) = zchoose a b + zchoose a (b + 1) := by
  rcases lt_trichotomy (b + 1) 0 with hb | hb | hb
  · simp [zchoose, hb, show b < 0 by omega]
  · have hb0 : b = -1 := by omega
    subst hb0
    simp [zchoose]
  · have hb_nonneg : 0 ≤ b := by omega
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hb_nonneg
    simp only [zchoose, show ¬(m : ℤ) < 0 by omega, show ¬((m : ℤ) + 1) < 0 by omega,
      ↓reduceIte, Int.toNat_natCast]
    rw [show ((m : ℤ) + 1).toNat = m + 1 by omega]
    exact Ring.choose_succ_succ a m

/-- Upper-index negation formula for `zchoose` with negative upper index. -/
theorem zchoose_neg_upper (m k : ℕ) :
    zchoose (-(m + 1 : ℤ)) (k : ℤ) = (-1 : ℤ) ^ k * (Nat.choose (m + k) k : ℤ) := by
  simp only [zchoose, show ¬(k : ℤ) < 0 by omega, ↓reduceIte, Int.toNat_natCast]
  rw [show (-(m + 1 : ℤ)) = -((m + 1 : ℤ)) by omega, Ring.choose_neg,
    show (m + 1 : ℤ) + k - 1 = ((m + k : ℕ) : ℤ) by omega, Ring.choose_natCast]
  have hneg (j : ℕ) : ((j : ℤ).negOnePow : ℤ) = (-1 : ℤ) ^ j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ, Int.negOnePow_add, Int.negOnePow_one, Units.val_mul,
        show ((-1 : ℤˣ) : ℤ) = -1 by rfl, ih, pow_succ]
  rw [Units.smul_def, hneg, zsmul_eq_mul]
  norm_cast

/-- Symmetry of `zchoose` when the upper index is nonnegative. -/
theorem zchoose_symm_of_nonneg {n k : ℤ} (hn : 0 ≤ n) :
    zchoose n k = zchoose n (n - k) := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  rcases lt_or_ge k 0 with hk | hk
  · rw [zchoose_of_neg hk, zchoose, ite_eq_right (by omega), Ring.choose_natCast,
      Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
  · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    rcases le_or_gt j m with hjm | hjm
    · rw [zchoose_natCast_natCast, show (m : ℤ) - j = ((m - j : ℕ) : ℤ) by omega,
        zchoose_natCast_natCast, Nat.choose_symm hjm]
    · rw [zchoose_natCast_natCast, Nat.choose_eq_zero_of_lt hjm, Nat.cast_zero,
        zchoose_of_neg (by omega)]

/-- Absorption identity `b * zchoose a b = a * zchoose (a - 1) (b - 1)` for all integers. -/
theorem mul_zchoose (a b : ℤ) : b * zchoose a b = a * zchoose (a - 1) (b - 1) := by
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · rw [zchoose_of_neg hb, zchoose_of_neg (by omega), mul_zero, mul_zero]
  · simp
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, b = (k + 1 : ℤ) := ⟨(b - 1).toNat, by omega⟩
    simp only [zchoose, show ¬((k : ℤ) + 1) < 0 by omega, show ¬(k : ℤ) < 0 by omega,
      ↓reduceIte, add_sub_cancel_right, Int.toNat_natCast]
    rw [show ((k : ℤ) + 1).toNat = k + 1 by omega]
    have h := Ring.choose_smul_choose a (n := k + 1) (k := 1) (by omega)
    rw [Nat.choose_one_right, Ring.choose_one_right, Nat.add_sub_cancel, nsmul_eq_mul] at h
    exact_mod_cast h

/-- Reciprocal factorial `invFact m = 1 / m!` for `m ≥ 0`, and `0` for `m < 0`. -/
noncomputable def invFact (m : ℤ) : ℚ :=
  if m < 0 then 0 else ((m.toNat.factorial : ℚ))⁻¹

/-- Definitional unfolding of `invFact`. -/
theorem invFact_def (m : ℤ) :
    invFact m = if m < 0 then 0 else ((m.toNat.factorial : ℚ))⁻¹ := by rfl

/-- `invFact m` vanishes for `m < 0`. -/
@[simp, grind =]
theorem invFact_of_neg {m : ℤ} (hm : m < 0) : invFact m = 0 := by
  simp [invFact, hm]

/-- On nonnegative integers, `invFact` agrees with `(n.factorial : ℚ)⁻¹`. -/
@[simp, grind =]
theorem invFact_natCast (n : ℕ) : invFact (n : ℤ) = (n.factorial : ℚ)⁻¹ := by
  simp [invFact]

/-- `invFact 0 = 1`. -/
@[simp, grind =]
theorem invFact_zero : invFact 0 = 1 := by
  simp [invFact]

/-- Factorial absorption `(m : ℚ) * invFact m = invFact (m - 1)` for every integer `m`. -/
theorem mul_invFact (m : ℤ) : (m : ℚ) * invFact m = invFact (m - 1) := by
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · simp [hm, show m - 1 < 0 by omega]
  · simp
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = (k + 1 : ℤ) := ⟨(m - 1).toNat, by omega⟩
    rw [show ((k : ℤ) + 1) - 1 = (k : ℤ) by omega,
      show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; rfl, invFact_natCast, invFact_natCast,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hk : (k : ℚ) + 1 ≠ 0 := by positivity
    have hkf : (k.factorial : ℚ) ≠ 0 := by positivity
    push_cast
    field_simp

/-- Expressing a nonnegative-upper-index binomial coefficient via `invFact`. -/
theorem zchoose_eq_factorial_mul_invFact {a : ℤ} (ha : 0 ≤ a) (k : ℤ) :
    (zchoose a k : ℚ) = (a.toNat.factorial : ℚ) * invFact k * invFact (a - k) := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le ha
  rcases lt_or_ge k 0 with hk | hk
  · simp [hk]
  · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    rcases le_or_gt j n with hjn | hjn
    · rw [zchoose_natCast_natCast, Int.toNat_natCast, invFact_natCast,
        show (n : ℤ) - j = ((n - j : ℕ) : ℤ) by omega, invFact_natCast]
      have hfac := Nat.choose_mul_factorial_mul_factorial hjn
      have h1 : (j.factorial : ℚ) ≠ 0 := by positivity
      have h2 : ((n - j).factorial : ℚ) ≠ 0 := by positivity
      have hq : ((Nat.choose n j : ℕ) : ℚ) * ((n - j).factorial : ℚ) * (j.factorial : ℚ) =
          (n.factorial : ℚ) := by
        calc ((Nat.choose n j : ℕ) : ℚ) * ((n - j).factorial : ℚ) * (j.factorial : ℚ)
            = (((Nat.choose n j * j.factorial * (n - j).factorial : ℕ) : ℚ)) := by
              push_cast; ring
          _ = (n.factorial : ℚ) := by exact_mod_cast hfac
      rw [eq_mul_inv_iff_mul_eq₀ h2, eq_mul_inv_iff_mul_eq₀ h1]
      exact hq
    · have hneg : (n : ℤ) - j < 0 := by omega
      rw [zchoose_natCast_natCast, Nat.choose_eq_zero_of_lt hjn, Nat.cast_zero, Int.cast_zero,
        invFact_of_neg hneg, mul_zero]

/-- Coefficients of `(1 + c * X)^m` for any integer exponent `m` over a field. -/
theorem coeff_one_add_C_mul_X_zpow {K : Type*} [Field K] (c : K) (m k : ℤ) :
    ((1 + HahnSeries.C c * single 1 1 : K⸨X⸩) ^ m).coeff k =
      if k < 0 then 0 else (zchoose m k : K) * c ^ k.toNat := by
  have hps_pow (d : ℕ) :
      ((1 + PowerSeries.C c * PowerSeries.X : K⟦X⟧) ^ d : K⟦X⟧) =
        PowerSeries.rescale c (PowerSeries.binomialSeries K (d : ℤ)) := by
    rw [PowerSeries.binomialSeries_nat, map_pow, map_add, map_one, PowerSeries.rescale_X]
  have hps_inv (d : ℕ) :
      ((PowerSeries.rescale c (PowerSeries.binomialSeries K (-d : ℤ)) : K⟦X⟧) : K⸨X⸩) *
        ((1 + PowerSeries.C c * PowerSeries.X : K⟦X⟧) ^ d : K⟦X⟧) = 1 := by
    rw [hps_pow, ← PowerSeries.coe_mul, ← map_mul, ← PowerSeries.binomialSeries_add,
      neg_add_cancel, PowerSeries.binomialSeries_zero, map_one, PowerSeries.coe_one]
  have hbase : (1 + HahnSeries.C c * single 1 1 : K⸨X⸩) =
      ((1 + PowerSeries.C c * PowerSeries.X : K⟦X⟧) : K⸨X⸩) := by
    simp [HahnSeries.ofPowerSeries_C]
  have hcoeff_series (r : ℤ) (k : ℤ) :
      ((PowerSeries.rescale c (PowerSeries.binomialSeries K r) : K⟦X⟧) : K⸨X⸩).coeff k =
        if k < 0 then 0 else (zchoose r k : K) * c ^ k.toNat := by
    rw [PowerSeries.coeff_coe]
    split_ifs with hk
    · rfl
    · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hk)
      rw [PowerSeries.coeff_rescale, PowerSeries.binomialSeries_coeff, zchoose_def,
        ite_eq_right (by omega)]
      simp [zsmul_eq_mul, mul_comm]
  rw [hbase]
  cases m with
  | ofNat d =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, ← PowerSeries.coe_pow, hps_pow d]
    exact hcoeff_series (d : ℤ) k
  | negSucc d =>
    rw [Int.negSucc_eq, show -(↑d + 1 : ℤ) = -((d + 1 : ℕ) : ℤ) by omega,
      zpow_neg, zpow_natCast, ← PowerSeries.coe_pow]
    have heq : (((1 + PowerSeries.C c * PowerSeries.X : K⟦X⟧) ^ (d + 1) : K⟦X⟧) : K⸨X⸩)⁻¹ =
        ((PowerSeries.rescale c (PowerSeries.binomialSeries K (-((d + 1 : ℕ) : ℤ))) : K⟦X⟧) :
          K⸨X⸩) :=
      inv_eq_of_mul_eq_one_left (hps_inv (d + 1))
    rw [heq]
    exact hcoeff_series (-((d + 1 : ℕ) : ℤ)) k

/-! ### Two-coloured Motzkin letters, words, and generating functions -/

/-- Steps of a two-coloured Motzkin path: up, down, umber horizontal, and denim horizontal. -/
inductive MotzkinLetter : Type
  | up
  | down
  | umber
  | denim
  deriving DecidableEq, Repr

instance : Fintype MotzkinLetter where
  elems := {.up, .down, .umber, .denim}
  complete x := by cases x <;> simp

/-- Vertical displacement of a Motzkin step. -/
@[expose] def MotzkinLetter.delta : MotzkinLetter → ℤ
  | .up => 1
  | .down => -1
  | .umber => 0
  | .denim => 0

/-- Step weight with `1` on `.up`, `α` on `.down`, `x` on `.umber`, and `y` on `.denim`. -/
@[expose] def MotzkinLetter.weight {R : Type*} [Semiring R] (x y α : R) : MotzkinLetter → R
  | .up => 1
  | .down => α
  | .umber => x
  | .denim => y

/-- Total vertical displacement of a word of Motzkin steps. -/
@[expose] def wordDelta (w : List MotzkinLetter) : ℤ :=
  (w.map MotzkinLetter.delta).sum

/-- Height reached after traversing `w` starting from initial height `f`. -/
@[expose] def wordHeight (f : ℤ) (w : List MotzkinLetter) : ℤ :=
  f + wordDelta w

/-- Multiplicative weight of a word of Motzkin steps. -/
@[expose] def wordWeight {R : Type*} [CommSemiring R] (x y α : R) (w : List MotzkinLetter) : R :=
  (w.map (MotzkinLetter.weight x y α)).prod

@[simp, grind =] theorem MotzkinLetter.delta_up : MotzkinLetter.delta .up = 1 := rfl
@[simp, grind =] theorem MotzkinLetter.delta_down : MotzkinLetter.delta .down = -1 := rfl
@[simp, grind =] theorem MotzkinLetter.delta_umber : MotzkinLetter.delta .umber = 0 := rfl
@[simp, grind =] theorem MotzkinLetter.delta_denim : MotzkinLetter.delta .denim = 0 := rfl

@[simp, grind =] theorem MotzkinLetter.weight_up {R : Type*} [Semiring R] (x y α : R) :
    MotzkinLetter.weight x y α .up = 1 := rfl
@[simp, grind =] theorem MotzkinLetter.weight_down {R : Type*} [Semiring R] (x y α : R) :
    MotzkinLetter.weight x y α .down = α := rfl
@[simp, grind =] theorem MotzkinLetter.weight_umber {R : Type*} [Semiring R] (x y α : R) :
    MotzkinLetter.weight x y α .umber = x := rfl
@[simp, grind =] theorem MotzkinLetter.weight_denim {R : Type*} [Semiring R] (x y α : R) :
    MotzkinLetter.weight x y α .denim = y := rfl

@[simp, grind =]
theorem wordDelta_nil : wordDelta [] = 0 := by rfl

@[simp, grind =]
theorem wordDelta_cons (a : MotzkinLetter) (w : List MotzkinLetter) :
    wordDelta (a :: w) = a.delta + wordDelta w := by
  simp [wordDelta]

@[simp, grind =]
theorem wordDelta_append (w₁ w₂ : List MotzkinLetter) :
    wordDelta (w₁ ++ w₂) = wordDelta w₁ + wordDelta w₂ := by
  simp [wordDelta]

theorem wordHeight_def (f : ℤ) (w : List MotzkinLetter) : wordHeight f w = f + wordDelta w := rfl

@[simp, grind =]
theorem wordHeight_nil (f : ℤ) : wordHeight f [] = f := by
  simp [wordHeight]

@[simp, grind =]
theorem wordHeight_cons (f : ℤ) (a : MotzkinLetter) (w : List MotzkinLetter) :
    wordHeight f (a :: w) = wordHeight (f + a.delta) w := by
  simp [wordHeight, add_assoc]

@[simp, grind =]
theorem wordHeight_append (f : ℤ) (w₁ w₂ : List MotzkinLetter) :
    wordHeight f (w₁ ++ w₂) = wordHeight (wordHeight f w₁) w₂ := by
  simp [wordHeight, add_assoc]

@[simp, grind =]
theorem wordWeight_nil {R : Type*} [CommSemiring R] (x y α : R) :
    wordWeight x y α [] = 1 := by rfl

@[simp, grind =]
theorem wordWeight_cons {R : Type*} [CommSemiring R] (x y α : R)
    (a : MotzkinLetter) (w : List MotzkinLetter) :
    wordWeight x y α (a :: w) = a.weight x y α * wordWeight x y α w := by
  simp [wordWeight]

@[simp, grind =]
theorem wordWeight_append {R : Type*} [CommSemiring R] (x y α : R)
    (w₁ w₂ : List MotzkinLetter) :
    wordWeight x y α (w₁ ++ w₂) = wordWeight x y α w₁ * wordWeight x y α w₂ := by
  simp [wordWeight]

/-- Ring homomorphisms commute with `wordWeight`. -/
theorem map_wordWeight {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (x y α : R) (w : List MotzkinLetter) :
    φ (wordWeight x y α w) = wordWeight (φ x) (φ y) (φ α) w := by
  induction w with
  | nil => simp
  | cons a w ih => cases a <;> simp [MotzkinLetter.weight, ih]

/-- Express `wordDelta w` as `(count .up w : ℤ) - (count .down w : ℤ)`. -/
theorem wordDelta_eq_count (w : List MotzkinLetter) :
    wordDelta w = (w.count .up : ℤ) - (w.count .down : ℤ) := by
  induction w with
  | nil => simp
  | cons a w ih => cases a <;> simp [MotzkinLetter.delta, ih] <;> ring

/-- A word is a Motzkin path from height `f` to height `t` if every prefix stays at height `≥ 0`
and the final height equals `t`. -/
@[expose] def IsMotzkinWord (f t : ℕ) (w : List MotzkinLetter) : Prop :=
  (∀ p, p <+: w → 0 ≤ wordHeight f p) ∧ wordHeight f w = t

theorem isMotzkinWord_iff {f t : ℕ} {w : List MotzkinLetter} :
    IsMotzkinWord f t w ↔ (∀ p, p <+: w → 0 ≤ wordHeight f p) ∧ wordHeight f w = t := Iff.rfl

/-- A word is an excursion Motzkin path if it starts and ends at height `0`. -/
@[expose] def IsExcursionWord (w : List MotzkinLetter) : Prop :=
  IsMotzkinWord 0 0 w

theorem isExcursionWord_iff {w : List MotzkinLetter} :
    IsExcursionWord w ↔ IsMotzkinWord 0 0 w := Iff.rfl

/-- A Motzkin word from height `f` to height `t` with no umber horizontal step at height `0`. -/
@[expose] def IsNoUmberZeroMotzkinWord (f t : ℕ) (w : List MotzkinLetter) : Prop :=
  IsMotzkinWord f t w ∧ ∀ p q, w = p ++ .umber :: q → wordHeight f p ≠ 0

theorem isNoUmberZeroMotzkinWord_iff {f t : ℕ} {w : List MotzkinLetter} :
    IsNoUmberZeroMotzkinWord f t w ↔
      IsMotzkinWord f t w ∧ ∀ p q, w = p ++ .umber :: q → wordHeight f p ≠ 0 := Iff.rfl

/-- An excursion word with no umber horizontal step at height `0`. -/
@[expose] def IsNoUmberZeroExcursion (w : List MotzkinLetter) : Prop :=
  IsNoUmberZeroMotzkinWord 0 0 w

/-- An admissible Motzkin word from height `f` to height `t`: no umber step occurs before the
first up-step or at height `0`, and no denim step occurs before the first down-step. -/
@[expose] def IsAdmissibleMotzkinWord (f t : ℕ) (w : List MotzkinLetter) : Prop :=
  IsMotzkinWord f t w ∧
    (∀ p q, w = p ++ .umber :: q → wordHeight f p ≠ 0 ∧ .up ∈ p) ∧
    (∀ p q, w = p ++ .denim :: q → .down ∈ p)

theorem isAdmissibleMotzkinWord_iff {f t : ℕ} {w : List MotzkinLetter} :
    IsAdmissibleMotzkinWord f t w ↔
      IsMotzkinWord f t w ∧
        (∀ p q, w = p ++ .umber :: q → wordHeight f p ≠ 0 ∧ .up ∈ p) ∧
        (∀ p q, w = p ++ .denim :: q → .down ∈ p) := Iff.rfl

/-- Finite set of all words over `MotzkinLetter` of exact length `n`. -/
def wordsOfLength : ℕ → Finset (List MotzkinLetter)
  | 0 => {[]}
  | n + 1 => Finset.univ.biUnion fun a ↦ (wordsOfLength n).image (a :: ·)

/-- Membership in `wordsOfLength n` characterizes exact word length `n`. -/
@[simp, grind =]
theorem mem_wordsOfLength {n : ℕ} {w : List MotzkinLetter} :
    w ∈ wordsOfLength n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [wordsOfLength]
  | succ n ih =>
    simp only [wordsOfLength, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image, ih,
      true_and]
    constructor
    · rintro ⟨a, u, hu, rfl⟩
      simp [hu]
    · intro hw
      cases w with
      | nil => simp at hw
      | cons a u => exact ⟨a, u, by simpa using hw, rfl⟩

/-- Finite set of excursion Motzkin words of length `n`. -/
noncomputable def excursionWordsFinset (n : ℕ) : Finset (List MotzkinLetter) := by
  classical
  exact (wordsOfLength n).filter IsExcursionWord

/-- Finite set of excursion Motzkin words of length `n` with no umber step at height `0`. -/
noncomputable def noUmberZeroExcursionWordsFinset (n : ℕ) : Finset (List MotzkinLetter) := by
  classical
  exact (wordsOfLength n).filter IsNoUmberZeroExcursion

/-- Finite set of admissible Motzkin words from height `f` to height `t` of length `n`. -/
noncomputable def admissibleWordsFinset (f t n : ℕ) : Finset (List MotzkinLetter) := by
  classical
  exact (wordsOfLength n).filter (IsAdmissibleMotzkinWord f t)

/-- Generating function `M(z)` of excursion two-coloured Motzkin words. -/
noncomputable def motzkinGF {R : Type*} [CommRing R] (x y α : R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ ∑ w ∈ excursionWordsFinset n, wordWeight x y α w

/-- Generating function `M₀(z)` of excursion Motzkin words without umber steps at height `0`. -/
noncomputable def motzkinNoUmberZeroGF {R : Type*} [CommRing R] (x y α : R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ ∑ w ∈ noUmberZeroExcursionWordsFinset n, wordWeight x y α w

/-- Generating function of admissible Motzkin words from height `f` to height `t`. -/
noncomputable def admissibleMotzkinGF {R : Type*} [CommRing R] (f t : ℕ) (x y α : R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ ∑ w ∈ admissibleWordsFinset f t n, wordWeight x y α w

/-- An empty word is a Motzkin path from `f` to `t` iff `f = t`. -/
theorem isMotzkinWord_nil_iff {f t : ℕ} : IsMotzkinWord f t [] ↔ f = t := by
  simp only [IsMotzkinWord, wordHeight_nil, List.prefix_nil]
  constructor
  · intro ⟨_, h⟩; omega
  · intro h; subst h; exact ⟨fun p hp ↦ by simp [hp], rfl⟩

/-- Constant coefficient of `motzkinGF x y α` is `1`. -/
@[simp, grind =]
theorem constantCoeff_motzkinGF {R : Type*} [CommRing R] (x y α : R) :
    PowerSeries.constantCoeff (motzkinGF x y α) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, motzkinGF, PowerSeries.coeff_mk]
  have hnil : IsExcursionWord [] := isMotzkinWord_nil_iff.mpr rfl
  have h0 : excursionWordsFinset 0 = {[]} := by
    classical
    ext w
    simp only [excursionWordsFinset, Finset.mem_filter, mem_wordsOfLength,
      List.length_eq_zero_iff, Finset.mem_singleton]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.symm ▸ hnil⟩⟩
  simp [h0]

/-- `motzkinGF x y α` is a unit in `R⟦X⟧`. -/
theorem isUnit_motzkinGF {R : Type*} [CommRing R] (x y α : R) :
    IsUnit (motzkinGF x y α) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)

/-- Constant coefficient of `motzkinNoUmberZeroGF x y α` is `1`. -/
@[simp, grind =]
theorem constantCoeff_motzkinNoUmberZeroGF {R : Type*} [CommRing R] (x y α : R) :
    PowerSeries.constantCoeff (motzkinNoUmberZeroGF x y α) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, motzkinNoUmberZeroGF, PowerSeries.coeff_mk]
  have hnil : IsNoUmberZeroExcursion [] :=
    ⟨isMotzkinWord_nil_iff.mpr rfl, fun p q hp ↦ by cases p <;> simp at hp⟩
  have h0 : noUmberZeroExcursionWordsFinset 0 = {[]} := by
    classical
    ext w
    simp only [noUmberZeroExcursionWordsFinset, Finset.mem_filter, mem_wordsOfLength,
      List.length_eq_zero_iff, Finset.mem_singleton]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.symm ▸ hnil⟩⟩
  simp [h0]

/-- Naturality of `motzkinGF` under coefficient ring homomorphisms. -/
theorem map_motzkinGF {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (x y α : R) :
    PowerSeries.map φ (motzkinGF x y α) = motzkinGF (φ x) (φ y) (φ α) := by
  ext n
  simp [motzkinGF, map_sum, map_wordWeight]

/-- Naturality of `motzkinNoUmberZeroGF` under coefficient ring homomorphisms. -/
theorem map_motzkinNoUmberZeroGF {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (x y α : R) :
    PowerSeries.map φ (motzkinNoUmberZeroGF x y α) =
      motzkinNoUmberZeroGF (φ x) (φ y) (φ α) := by
  ext n
  simp [motzkinNoUmberZeroGF, map_sum, map_wordWeight]

/-- Naturality of `admissibleMotzkinGF` under coefficient ring homomorphisms. -/
theorem map_admissibleMotzkinGF {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (f t : ℕ) (x y α : R) :
    PowerSeries.map φ (admissibleMotzkinGF f t x y α) =
      admissibleMotzkinGF f t (φ x) (φ y) (φ α) := by
  ext n
  simp [admissibleMotzkinGF, map_sum, map_wordWeight]

/-! ### Concise `wordGF` decomposition lemmas -/

/-- Weighted generating function of all Motzkin words satisfying predicate `P`. -/
noncomputable def wordGF (P : List MotzkinLetter → Prop) {R : Type*} [CommRing R]
    (x y α : R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ by
    classical
    exact ∑ w ∈ (wordsOfLength n).filter P, wordWeight x y α w

/-- Rewriting `motzkinGF` via `wordGF`. -/
theorem motzkinGF_eq_wordGF {R : Type*} [CommRing R] (x y α : R) :
    motzkinGF x y α = wordGF IsExcursionWord x y α := by
  ext n; classical
  simp only [motzkinGF, wordGF, excursionWordsFinset, PowerSeries.coeff_mk]

/-- Rewriting `motzkinNoUmberZeroGF` via `wordGF`. -/
theorem motzkinNoUmberZeroGF_eq_wordGF {R : Type*} [CommRing R] (x y α : R) :
    motzkinNoUmberZeroGF x y α = wordGF IsNoUmberZeroExcursion x y α := by
  ext n; classical
  simp only [motzkinNoUmberZeroGF, wordGF, noUmberZeroExcursionWordsFinset, PowerSeries.coeff_mk]

/-- Rewriting `admissibleMotzkinGF` via `wordGF`. -/
theorem admissibleMotzkinGF_eq_wordGF {R : Type*} [CommRing R] (f t : ℕ) (x y α : R) :
    admissibleMotzkinGF f t x y α = wordGF (IsAdmissibleMotzkinWord f t) x y α := by
  ext n; classical
  simp only [admissibleMotzkinGF, wordGF, admissibleWordsFinset, PowerSeries.coeff_mk]

/-- Congruence of `wordGF` under pointwise-equivalent word predicates. -/
theorem wordGF_congr {P Q : List MotzkinLetter → Prop} (h : ∀ w, P w ↔ Q w)
    {R : Type*} [CommRing R] (x y α : R) : wordGF P x y α = wordGF Q x y α := by
  ext n; classical
  simp only [wordGF, PowerSeries.coeff_mk]
  congr 1; ext w; simp [h]

/-- `wordGF` vanishes when no word satisfies `P`. -/
theorem wordGF_eq_zero_of_false {P : List MotzkinLetter → Prop} (h : ∀ w, ¬P w)
    {R : Type*} [CommRing R] (x y α : R) : wordGF P x y α = 0 := by
  ext n; classical
  simp [wordGF, h]

/-- `wordGF P = 1` when `[]` is the unique word satisfying `P`. -/
theorem wordGF_eq_one_of_iff_nil {P : List MotzkinLetter → Prop}
    (hP : ∀ w, P w ↔ w = []) {R : Type*} [CommRing R] (x y α : R) :
    wordGF P x y α = 1 := by
  ext n; classical
  rw [wordGF, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  cases n with
  | zero =>
    have h0 : (wordsOfLength 0).filter P = {[]} := by ext w; simp [hP]
    simp [h0]
  | succ n =>
    have h0 : (wordsOfLength (n + 1)).filter P = ∅ := by
      ext w
      simp only [Finset.mem_filter, mem_wordsOfLength, hP, Finset.notMem_empty, iff_false, not_and]
      rintro hw rfl
      simp at hw
    simp [h0]

private theorem sum_motzkinLetter {M : Type*} [AddCommMonoid M] (f : MotzkinLetter → M) :
    ∑ a : MotzkinLetter, f a = f .up + f .down + f .umber + f .denim := by
  change ({.up, .down, .umber, .denim} : Finset MotzkinLetter).sum f = _
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  abel

/-- First-letter decomposition of `wordGF P`. -/
theorem wordGF_split_head (P : List MotzkinLetter → Prop) {R : Type*} [CommRing R]
    (x y α : R) :
    wordGF P x y α =
      (by classical exact if P [] then 1 else 0) +
        PowerSeries.X * wordGF (fun w ↦ P (.up :: w)) x y α +
        PowerSeries.C α * PowerSeries.X * wordGF (fun w ↦ P (.down :: w)) x y α +
        PowerSeries.C x * PowerSeries.X * wordGF (fun w ↦ P (.umber :: w)) x y α +
        PowerSeries.C y * PowerSeries.X * wordGF (fun w ↦ P (.denim :: w)) x y α := by
  have hmain : wordGF P x y α =
      (by classical exact if P [] then 1 else 0) +
        ∑ a : MotzkinLetter, PowerSeries.C (a.weight x y α) * PowerSeries.X *
          wordGF (fun w ↦ P (a :: w)) x y α := by
    ext n; classical
    cases n with
    | zero =>
      have h0 : (wordsOfLength 0).filter P = if P [] then {[]} else ∅ := by
        ext w; split_ifs with hP
        · simp only [Finset.mem_filter, mem_wordsOfLength, List.length_eq_zero_iff,
            Finset.mem_singleton, and_iff_left_iff_imp]; rintro rfl; exact hP
        · simp only [Finset.mem_filter, mem_wordsOfLength, List.length_eq_zero_iff,
            Finset.notMem_empty, iff_false, not_and]; rintro rfl; exact hP
      simp only [wordGF, PowerSeries.coeff_mk, map_add, map_sum, mul_assoc,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul, mul_zero,
        Finset.sum_const_zero, add_zero, h0]
      split_ifs <;> simp
    | succ n =>
      simp only [wordGF, PowerSeries.coeff_mk, map_add, map_sum, mul_assoc,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, Finset.mul_sum]
      have hconst : (PowerSeries.coeff (n + 1)) (if P [] then (1 : R⟦X⟧) else 0) = 0 := by
        split_ifs <;> simp
      have hfilt : (wordsOfLength (n + 1)).filter P =
          Finset.univ.biUnion fun a : MotzkinLetter ↦
            ((wordsOfLength n).filter (fun w ↦ P (a :: w))).image (a :: ·) := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image,
          mem_wordsOfLength, true_and]
        refine ⟨fun ⟨hw, hPw⟩ ↦ ?_, fun ⟨a, u, ⟨hu, hPu⟩, h⟩ ↦ h ▸ ⟨by simp [hu], hPu⟩⟩
        cases w with | nil => simp at hw | cons a u => exact ⟨a, u, ⟨by simpa using hw, hPw⟩, rfl⟩
      rw [hconst, zero_add, hfilt, Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_image (fun u₁ _ u₂ _ h ↦ (List.cons.inj h).2)]
        exact Finset.sum_congr rfl fun w _ ↦ by simp
      · intro a _ b _ hab
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        rintro w hwa hwb
        simp only [Finset.mem_image, Finset.mem_filter] at hwa hwb
        rcases hwa with ⟨u, _, rfl⟩; rcases hwb with ⟨v, _, hveq⟩
        exact hab (List.cons.inj hveq).1.symm
  rw [hmain, sum_motzkinLetter]
  simp only [MotzkinLetter.weight, map_one, one_mul]
  ring

/-- Finite disjoint union decomposition of `wordGF`. -/
theorem wordGF_eq_sum_finset {ι : Type*} (s : Finset ι)
    {P : List MotzkinLetter → Prop} {Q : ι → List MotzkinLetter → Prop}
    (hiff : ∀ w, P w ↔ ∃ i ∈ s, Q i w)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ w, Q i w → ¬Q j w)
    {R : Type*} [CommRing R] (x y α : R) :
    wordGF P x y α = ∑ i ∈ s, wordGF (Q i) x y α := by
  ext n; classical
  simp only [wordGF, map_sum, PowerSeries.coeff_mk]
  have hfilt : (wordsOfLength n).filter P = s.biUnion fun i ↦ (wordsOfLength n).filter (Q i) := by
    ext w; simp only [Finset.mem_filter, Finset.mem_biUnion, mem_wordsOfLength, hiff]; tauto
  rw [hfilt, Finset.sum_biUnion]
  intro i hi j hj hij
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro w hwi hwj
  simp only [Finset.mem_filter] at hwi hwj
  exact hdisj i hi j hj hij w hwi.2 hwj.2

/-- Coefficientwise decomposition of `wordGF` over a `ℕ`-indexed disjoint partition whose `s`-th
piece contains only words of length at least `s`. -/
theorem wordGF_coeff_eq_sum_range {P : List MotzkinLetter → Prop}
    {Q : ℕ → List MotzkinLetter → Prop}
    (hiff : ∀ w, P w ↔ ∃ s : ℕ, Q s w)
    (hdisj : ∀ i j : ℕ, i ≠ j → ∀ w, Q i w → ¬Q j w)
    (hlen : ∀ s w, Q s w → s ≤ w.length)
    {R : Type*} [CommRing R] (x y α : R) (n : ℕ) :
    PowerSeries.coeff n (wordGF P x y α) =
      ∑ s ∈ Finset.range (n + 1), PowerSeries.coeff n (wordGF (Q s) x y α) := by
  have hiff' : ∀ w ∈ wordsOfLength n, (P w ↔ ∃ s ∈ Finset.range (n + 1), Q s w) := by
    intro w hw
    rw [mem_wordsOfLength] at hw
    rw [hiff]
    exact ⟨fun ⟨s, hs⟩ ↦ ⟨s, Finset.mem_range.mpr (by have := hlen s w hs; omega), hs⟩,
      fun ⟨s, _, hs⟩ ↦ ⟨s, hs⟩⟩
  classical
  simp only [wordGF, PowerSeries.coeff_mk]
  have hfilt : (wordsOfLength n).filter P =
      (Finset.range (n + 1)).biUnion fun s ↦ (wordsOfLength n).filter (Q s) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_biUnion]
    exact ⟨fun ⟨hw, hPw⟩ ↦ let ⟨s, hs, hQ⟩ := (hiff' w hw).mp hPw; ⟨s, hs, hw, hQ⟩,
      fun ⟨s, hs, hw, hQ⟩ ↦ ⟨hw, (hiff' w hw).mpr ⟨s, hs, hQ⟩⟩⟩
  rw [hfilt, Finset.sum_biUnion]
  intro i _ j _ hij
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro w hwi hwj
  simp only [Finset.mem_filter] at hwi hwj
  exact hdisj i j hij w hwi.2 hwj.2

/-- Prepending a fixed Motzkin letter multiplies `wordGF` by its weighted monomial. -/
theorem wordGF_eq_C_mul_X_mul {P Q : List MotzkinLetter → Prop}
    (a : MotzkinLetter) (h : ∀ w, P w ↔ ∃ u, w = a :: u ∧ Q u)
    {R : Type*} [CommRing R] (x y α : R) :
    wordGF P x y α = PowerSeries.C (a.weight x y α) * PowerSeries.X * wordGF Q x y α := by
  rw [wordGF_split_head P x y α]
  have hnil : ¬P [] := by rw [h]; rintro ⟨u, hu, _⟩; simp at hu
  have heq (b : MotzkinLetter) :
      wordGF (fun w ↦ P (b :: w)) x y α = if b = a then wordGF Q x y α else 0 := by
    split_ifs with hb
    · subst hb; exact wordGF_congr (fun w ↦ by rw [h]; simp) x y α
    · exact wordGF_eq_zero_of_false (fun w hw ↦ by
        rw [h] at hw; rcases hw with ⟨u, hu, _⟩; exact hb (List.cons.inj hu).1) x y α
  simp only [hnil, ↓reduceIte, heq]
  cases a <;> simp [MotzkinLetter.weight]

/-- Unique concatenation decomposition multiplies `wordGF`. -/
theorem wordGF_eq_mul_of_unique {P Q S : List MotzkinLetter → Prop}
    (hiff : ∀ w, P w ↔ ∃ w₁ w₂, w = w₁ ++ w₂ ∧ Q w₁ ∧ S w₂)
    (huniq : ∀ w₁ w₂ u₁ u₂, Q w₁ → S w₂ → Q u₁ → S u₂ → w₁ ++ w₂ = u₁ ++ u₂ →
      w₁ = u₁ ∧ w₂ = u₂)
    {R : Type*} [CommRing R] (x y α : R) :
    wordGF P x y α = wordGF Q x y α * wordGF S x y α := by
  ext n; classical
  rw [wordGF, PowerSeries.coeff_mk, PowerSeries.coeff_mul]
  simp_rw [wordGF, PowerSeries.coeff_mk, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_product']
  rw [Finset.sum_sigma']
  refine (Finset.sum_bij (fun t _ ↦ t.2.1 ++ t.2.2) ?_ ?_ ?_ ?_).symm
  · rintro ⟨⟨i, j⟩, ⟨w₁, w₂⟩⟩ ht
    simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_product,
      Finset.mem_filter, mem_wordsOfLength] at ht ⊢
    exact ⟨by simp [ht.2.1.1, ht.2.2.1, ht.1], (hiff _).mpr ⟨w₁, w₂, rfl, ht.2.1.2, ht.2.2.2⟩⟩
  · rintro ⟨⟨i₁, j₁⟩, ⟨w₁₁, w₁₂⟩⟩ ht₁ ⟨⟨i₂, j₂⟩, ⟨w₂₁, w₂₂⟩⟩ ht₂ heq
    simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_product,
      Finset.mem_filter, mem_wordsOfLength] at ht₁ ht₂
    obtain ⟨rfl, rfl⟩ := huniq w₁₁ w₁₂ w₂₁ w₂₂ ht₁.2.1.2 ht₁.2.2.2 ht₂.2.1.2 ht₂.2.2.2 heq
    obtain rfl : i₁ = i₂ := ht₁.2.1.1.symm.trans ht₂.2.1.1
    obtain rfl : j₁ = j₂ := ht₁.2.2.1.symm.trans ht₂.2.2.1
    rfl
  · intro w hw
    simp only [Finset.mem_filter, mem_wordsOfLength] at hw
    obtain ⟨w₁, w₂, hweq, hq, hs⟩ := (hiff w).mp hw.2
    refine ⟨⟨(w₁.length, w₂.length), (w₁, w₂)⟩, ?_, hweq.symm⟩
    simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_product,
      Finset.mem_filter, mem_wordsOfLength]
    exact ⟨by rw [← List.length_append, ← hweq, hw.1], ⟨trivial, hq⟩, ⟨trivial, hs⟩⟩
  · rintro ⟨⟨i, j⟩, ⟨w₁, w₂⟩⟩ _; exact (wordWeight_append x y α w₁ w₂).symm

/-! ### Shared first-drop / last-hit path decompositions and Equations (3.2), (3.3), (3.6)–(3.8) -/

/-- Case split on a prefix of a list concatenation. -/
theorem prefix_append_cases {α : Type*} {p w₁ w₂ : List α} (hp : p <+: w₁ ++ w₂) :
    p <+: w₁ ∨ ∃ q, q <+: w₂ ∧ p = w₁ ++ q := by
  obtain ⟨r, hr⟩ := hp
  rcases List.append_eq_append_iff.mp hr with ⟨t, hw₁, _⟩ | ⟨t, hp_eq, hw₂⟩
  · exact Or.inl ⟨t, hw₁.symm⟩
  · exact Or.inr ⟨t, ⟨r, hw₂.symm⟩, hp_eq⟩

private theorem take_succ_eq {α : Type*} {w : List α} {m : ℕ} (hm : m < w.length) :
    w.take (m + 1) = w.take m ++ [w[m]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hm]
  rfl

/-- Concatenation of two excursion words is an excursion word. -/
theorem isExcursionWord_append {w₁ w₂ : List MotzkinLetter}
    (h₁ : IsExcursionWord w₁) (h₂ : IsExcursionWord w₂) :
    IsExcursionWord (w₁ ++ w₂) := by
  refine ⟨fun p hp ↦ ?_, ?_⟩
  · rcases prefix_append_cases hp with hp1 | ⟨q, hq, rfl⟩
    · exact h₁.1 p hp1
    · rw [wordHeight_append, h₁.2]; exact h₂.1 q hq
  · rw [wordHeight_append, h₁.2, h₂.2]

/-- Wrapping two excursion words with `.up` and `.down` yields an excursion word. -/
theorem isExcursionWord_up_down {w₁ w₂ : List MotzkinLetter}
    (h₁ : IsExcursionWord w₁) (h₂ : IsExcursionWord w₂) :
    IsExcursionWord (.up :: (w₁ ++ .down :: w₂)) := by
  have hd1 : wordDelta w₁ = 0 := by simpa [wordHeight] using h₁.2
  have hmid : IsExcursionWord (.up :: (w₁ ++ [.down])) := by
    refine ⟨fun p hp ↦ ?_, by simp [wordHeight, hd1, MotzkinLetter.delta]⟩
    cases p with
    | nil => simp
    | cons a q =>
      obtain ⟨rfl, hq⟩ := List.cons_prefix_cons.mp hp
      rcases prefix_append_cases hq with hq1 | ⟨r, hr, rfl⟩
      · have := h₁.1 q hq1
        simp only [wordHeight, wordDelta_cons, MotzkinLetter.delta] at this ⊢; omega
      · obtain ⟨t, ht⟩ := hr
        cases r with
        | nil => simp [wordHeight, hd1, MotzkinLetter.delta]
        | cons b r' =>
          obtain ⟨rfl, hrt⟩ := List.cons_eq_cons.mp ht
          have hnil : r' = [] := (List.append_eq_nil_iff.mp hrt).1
          subst hnil
          simp [wordHeight, hd1, MotzkinLetter.delta]
  simpa [List.cons_append, List.append_assoc] using isExcursionWord_append hmid h₂

/-- Unique first-drop decomposition: any word starting at `a + 1` that visits height `a` splits
uniquely as `w₁ ++ .down :: w₂` where `w₁` is an excursion word. -/
theorem firstDrop_decomp {a : ℤ} {w : List MotzkinLetter}
    (hreach : ∃ i ≤ w.length, wordHeight (a + 1) (w.take i) = a)
    (hge : ∀ i ≤ w.length, (∀ j ≤ i, wordHeight (a + 1) (w.take j) ≠ a) →
      a + 1 ≤ wordHeight (a + 1) (w.take i)) :
    ∃! p : List MotzkinLetter × List MotzkinLetter,
      w = p.1 ++ .down :: p.2 ∧ IsExcursionWord p.1 := by
  classical
  let k := Nat.find hreach
  have hk_spec : k ≤ w.length ∧ wordHeight (a + 1) (w.take k) = a := Nat.find_spec hreach
  have hk_min : ∀ j < k, ¬(j ≤ w.length ∧ wordHeight (a + 1) (w.take j) = a) :=
    fun j hj ↦ Nat.find_min hreach hj
  have hk_pos : 0 < k := by
    by_contra hk0
    have h0 := hk_spec.2; rw [show k = 0 by omega] at h0; simp at h0
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
  have hm_lt : m < w.length := by omega
  have hm_ge := hge m (by omega) fun j hj heq ↦ hk_min j (by omega) ⟨by omega, heq⟩
  have htake_eq : wordHeight (a + 1) (w.take m) + (w[m]).delta = a := by
    have h2 := hk_spec.2; rw [hm, take_succ_eq hm_lt, wordHeight_append, wordHeight] at h2
    simpa [wordDelta] using h2
  have hwm : w[m] = .down := by
    cases h : w[m] <;> simp only [h, MotzkinLetter.delta] at htake_eq <;> first | rfl | omega
  have hm_eq : wordHeight (a + 1) (w.take m) = a + 1 := by
    rw [hwm] at htake_eq; simp [MotzkinLetter.delta] at htake_eq; omega
  have hw_eq : w = w.take m ++ .down :: w.drop (m + 1) := by
    have hs := List.take_append_drop m w
    rw [List.drop_eq_getElem_cons hm_lt, hwm] at hs
    exact hs.symm
  have hw1 : IsExcursionWord (w.take m) := by
    refine ⟨fun p hp ↦ ?_, by simp only [wordHeight] at hm_eq ⊢; omega⟩
    obtain ⟨r, hr⟩ := hp
    have hrlen : p.length ≤ m := by
      have hlen := congrArg List.length hr
      rw [List.length_append, List.length_take_of_le hm_lt.le] at hlen; omega
    have hp_eq : p = w.take p.length := by
      have htk := congrArg (List.take p.length) hr
      rwa [List.take_append_of_le_length le_rfl, List.take_length, List.take_take,
        Nat.min_eq_left hrlen] at htk
    have hp_ge := hge p.length (by omega) fun j hj heq ↦ hk_min j (by omega) ⟨by omega, heq⟩
    rw [← hp_eq] at hp_ge; simp only [wordHeight] at hp_ge ⊢; omega
  refine ⟨(w.take m, w.drop (m + 1)), ⟨hw_eq, hw1⟩, ?_⟩
  rintro ⟨u₁, u₂⟩ ⟨hu_eq, hu1⟩
  dsimp only at hu_eq hu1
  have hu1_len : u₁.length + 1 = k := by
    have htake_u : w.take (u₁.length + 1) = u₁ ++ [.down] := by
      rw [hu_eq, show u₁ ++ .down :: u₂ = (u₁ ++ [.down]) ++ u₂ by simp,
        List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
    have hle : k ≤ u₁.length + 1 := Nat.find_min' hreach ⟨by rw [hu_eq]; simp, by
      rw [htake_u, wordHeight_append, wordHeight, wordHeight]
      simp [show wordDelta u₁ = 0 from by simpa [wordHeight] using hu1.2, MotzkinLetter.delta]⟩
    have hge_u : u₁.length + 1 ≤ k := by
      by_contra hlt
      have hk0 := hk_spec.2
      rw [hu_eq, List.take_append_of_le_length (by omega)] at hk0
      have h0 := hu1.1 (u₁.take k) (List.take_prefix k u₁)
      simp only [wordHeight] at hk0 h0; omega
    omega
  have hu1_eq : u₁ = w.take m := by
    have h1 := congrArg (List.take m) hu_eq
    have hm_u : m = u₁.length := by omega
    rw [hm_u, List.take_append_of_le_length le_rfl, List.take_length] at h1
    simpa [hm_u] using h1.symm
  subst hu1_eq
  exact Prod.ext rfl (by simpa using hu_eq.symm.trans hw_eq)

/-- Uniqueness of first-drop excursion prefix decomposition at height `0`. -/
theorem isExcursionWord_firstDrop_unique {w₁ w₂ u₁ u₂ : List MotzkinLetter}
    (h1 : IsExcursionWord w₁) (h2 : IsExcursionWord u₁)
    (heq : w₁ ++ .down :: w₂ = u₁ ++ .down :: u₂) : w₁ = u₁ ∧ w₂ = u₂ := by
  have hd1 : wordDelta w₁ = 0 := by simpa [wordHeight] using h1.2
  have htake_d : (w₁ ++ .down :: w₂).take (w₁.length + 1) = w₁ ++ [.down] := by
    rw [show w₁ ++ .down :: w₂ = (w₁ ++ [.down]) ++ w₂ by simp,
      List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
  have hreach : ∃ i ≤ (w₁ ++ .down :: w₂).length,
      wordHeight (0 + 1 : ℤ) ((w₁ ++ .down :: w₂).take i) = 0 :=
    ⟨w₁.length + 1, by simp, by rw [htake_d]; simp [wordHeight, hd1, MotzkinLetter.delta]⟩
  have hge : ∀ i ≤ (w₁ ++ .down :: w₂).length,
      (∀ j ≤ i, wordHeight (0 + 1 : ℤ) ((w₁ ++ .down :: w₂).take j) ≠ 0) →
      0 + 1 ≤ wordHeight (0 + 1 : ℤ) ((w₁ ++ .down :: w₂).take i) := by
    intro i _ hne
    rcases prefix_append_cases (List.take_prefix i (w₁ ++ .down :: w₂)) with hpw1 | ⟨q, hq, hqeq⟩
    · have := h1.1 _ hpw1; simp only [wordHeight] at this ⊢; omega
    · cases q with
      | nil =>
        rw [show (w₁ ++ .down :: w₂).take i = w₁ by simpa using hqeq]
        simp [wordHeight, hd1]
      | cons b q' =>
        obtain rfl : b = .down := (List.cons_prefix_cons.mp hq).1
        exfalso; apply hne (w₁.length + 1)
        · have := congrArg List.length hqeq; simp at this; omega
        · rw [htake_d]; simp [wordHeight, hd1, MotzkinLetter.delta]
  obtain ⟨_, _, huniq⟩ := firstDrop_decomp hreach hge
  simpa [Prod.ext_iff] using (huniq (w₁, w₂) ⟨rfl, h1⟩).trans (huniq (u₁, u₂) ⟨heq, h2⟩).symm

/-- Decomposition of an excursion word starting with `.up`. -/
theorem isExcursionWord_cons_up_iff (w : List MotzkinLetter) :
    IsExcursionWord (.up :: w) ↔
      ∃ w₁ w₂, w = w₁ ++ .down :: w₂ ∧ IsExcursionWord w₁ ∧ IsExcursionWord w₂ := by
  constructor
  · intro hw
    have hreach : ∃ i ≤ w.length, wordHeight (0 + 1 : ℤ) (w.take i) = (0 : ℤ) :=
      ⟨w.length, le_rfl, by simpa [wordHeight, MotzkinLetter.delta] using hw.2⟩
    obtain ⟨⟨w₁, w₂⟩, ⟨hw_eq, hw1⟩, _⟩ := firstDrop_decomp hreach (fun i _ hne ↦ by
      have h0 := hw.1 (.up :: w.take i) (List.cons_prefix_cons.mpr ⟨rfl, List.take_prefix i w⟩)
      have hne' := hne i le_rfl
      simp only [wordHeight, wordDelta_cons, MotzkinLetter.delta] at h0 hne' ⊢; omega)
    dsimp only at hw_eq hw1
    have hmid : wordHeight (0 : ℤ) (.up :: (w₁ ++ [.down])) = 0 := by
      simp [wordHeight, MotzkinLetter.delta,
        show wordDelta w₁ = 0 from by simpa [wordHeight] using hw1.2]
    refine ⟨w₁, w₂, hw_eq, hw1, fun p hp ↦ ?_, ?_⟩
    · obtain ⟨r, hr⟩ := hp
      have hp' : (.up :: (w₁ ++ [.down])) ++ p <+: .up :: w := by
        rw [List.cons_append, List.append_assoc, List.singleton_append, hw_eq]
        exact ⟨r, by simp [← hr]⟩
      have h := hw.1 _ hp'
      simp only [Int.ofNat_zero] at h ⊢; rwa [wordHeight_append, hmid] at h
    · have h2 := hw.2; rw [hw_eq] at h2
      have h2' : wordHeight (0 : ℤ) ((.up :: (w₁ ++ [.down])) ++ w₂) = 0 := by
        simpa [List.cons_append, List.append_assoc] using h2
      simp only [Int.ofNat_zero]; rwa [wordHeight_append, hmid] at h2'
  · rintro ⟨w₁, w₂, rfl, h1, h2⟩; exact isExcursionWord_up_down h1 h2

/-- Prepending a horizontal step preserves `IsExcursionWord`. -/
theorem isExcursionWord_cons_horizontal {a : MotzkinLetter} (ha : a = .umber ∨ a = .denim)
    (w : List MotzkinLetter) : IsExcursionWord (a :: w) ↔ IsExcursionWord w := by
  have hda : a.delta = 0 := by rcases ha with rfl | rfl <;> rfl
  constructor
  · intro hw
    refine ⟨fun p hp ↦ ?_, by simpa [wordHeight, hda] using hw.2⟩
    simpa [wordHeight, hda] using hw.1 (a :: p) (List.cons_prefix_cons.mpr ⟨rfl, hp⟩)
  · intro hw
    refine ⟨fun p hp ↦ ?_, by simpa [wordHeight, hda] using hw.2⟩
    cases p with
    | nil => simp
    | cons b q =>
      obtain ⟨rfl, hq⟩ := List.cons_prefix_cons.mp hp
      simpa [wordHeight, hda] using hw.1 q hq

private theorem wordGF_cons_up_down_eq {P Q : List MotzkinLetter → Prop}
    (hiff : ∀ w, P (.up :: w) ↔
      ∃ w₁ w₂, w = w₁ ++ .down :: w₂ ∧ IsExcursionWord w₁ ∧ Q w₂)
    {R : Type*} [CommRing R] (x y α : R) :
    wordGF (fun w ↦ P (.up :: w)) x y α =
      wordGF IsExcursionWord x y α * (PowerSeries.C α * PowerSeries.X * wordGF Q x y α) := by
  let P_down := fun w : List MotzkinLetter ↦ ∃ w₂, w = .down :: w₂ ∧ Q w₂
  have hmul : wordGF (fun w ↦ P (.up :: w)) x y α =
      wordGF IsExcursionWord x y α * wordGF P_down x y α := by
    refine wordGF_eq_mul_of_unique (fun w ↦ ?_) (fun w₁ r₁ u₁ r₂ h1 hr1 h2 hr2 heq ↦ ?_) x y α
    · rw [hiff]
      constructor
      · rintro ⟨w₁, w₂, rfl, h1, h2⟩; exact ⟨w₁, .down :: w₂, rfl, h1, w₂, rfl, h2⟩
      · rintro ⟨w₁, r, rfl, h1, w₂, rfl, h2⟩; exact ⟨w₁, w₂, rfl, h1, h2⟩
    · rcases hr1 with ⟨w₂, rfl, _⟩; rcases hr2 with ⟨u₂, rfl, _⟩
      obtain ⟨rfl, rfl⟩ := isExcursionWord_firstDrop_unique h1 h2 heq; exact ⟨rfl, rfl⟩
  have hdown : wordGF P_down x y α = PowerSeries.C α * PowerSeries.X * wordGF Q x y α :=
    wordGF_eq_C_mul_X_mul .down (fun _ ↦ Iff.rfl) x y α
  rw [hmul, hdown]

/-- **Equation (3.2)**: `M(z) = 1 + (x + y) z M(z) + α z^2 M(z)^2`. -/
theorem motzkinGF_eq {R : Type*} [CommRing R] (x y α : R) :
    motzkinGF x y α =
      1 + PowerSeries.C (x + y) * PowerSeries.X * motzkinGF x y α +
        PowerSeries.C α * PowerSeries.X ^ 2 * motzkinGF x y α ^ 2 := by
  rw [motzkinGF_eq_wordGF]
  have hsplit := wordGF_split_head IsExcursionWord x y α
  have hnil : IsExcursionWord [] := isMotzkinWord_nil_iff.mpr rfl
  have h_down : wordGF (fun w ↦ IsExcursionWord (.down :: w)) x y α = 0 :=
    wordGF_eq_zero_of_false (fun w hw ↦ by
      have h := hw.1 [.down] (by simp); simp [wordHeight, MotzkinLetter.delta] at h) x y α
  have h_umber : wordGF (fun w ↦ IsExcursionWord (.umber :: w)) x y α =
      wordGF IsExcursionWord x y α :=
    wordGF_congr (isExcursionWord_cons_horizontal (Or.inl rfl)) x y α
  have h_denim : wordGF (fun w ↦ IsExcursionWord (.denim :: w)) x y α =
      wordGF IsExcursionWord x y α :=
    wordGF_congr (isExcursionWord_cons_horizontal (Or.inr rfl)) x y α
  have h_up := wordGF_cons_up_down_eq isExcursionWord_cons_up_iff x y α
  simp only [hnil, ↓reduceIte] at hsplit
  rw [h_down, h_umber, h_denim, h_up, mul_zero, add_zero] at hsplit
  exact hsplit.trans (by rw [map_add]; ring)

private theorem coeff_succ_C_mul_X_sq_mul {R : Type*} [CommRing R] (c : R) (G : R⟦X⟧) (m : ℕ) :
    PowerSeries.coeff (m + 1) (PowerSeries.C c * PowerSeries.X ^ 2 * G ^ 2) =
      match m with
      | 0 => 0
      | k + 1 => c * ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k,
          PowerSeries.coeff ij.1 G * PowerSeries.coeff ij.2 G := by
  rw [pow_two (PowerSeries.X), mul_assoc (PowerSeries.C c), PowerSeries.coeff_C_mul,
    mul_assoc (PowerSeries.X), PowerSeries.coeff_succ_X_mul]
  cases m with
  | zero => rw [PowerSeries.coeff_zero_X_mul, mul_zero]
  | succ k => rw [PowerSeries.coeff_succ_X_mul, pow_two, PowerSeries.coeff_mul]

/-- Uniqueness of power series solution to `(3.2)`. -/
theorem eq_motzkinGF_of_sq_eq {R : Type*} [CommRing R] (x y α : R) {F : R⟦X⟧}
    (hF : F = 1 + PowerSeries.C (x + y) * PowerSeries.X * F +
      PowerSeries.C α * PowerSeries.X ^ 2 * F ^ 2) :
    F = motzkinGF x y α := by
  ext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hM := motzkinGF_eq x y α
    rcases n with _ | m
    · have h1 := congrArg PowerSeries.constantCoeff hF
      have h2 := congrArg PowerSeries.constantCoeff hM
      simp only [map_add, map_one, map_mul, map_pow, PowerSeries.constantCoeff_X, mul_zero,
        zero_mul, zero_pow (by decide : 2 ≠ 0), add_zero] at h1 h2
      simpa only [PowerSeries.coeff_zero_eq_constantCoeff] using h1.trans h2.symm
    · have h1 := congrArg (PowerSeries.coeff (m + 1)) hF
      have h2 := congrArg (PowerSeries.coeff (m + 1)) hM
      rw [map_add, map_add, PowerSeries.coeff_one, ite_eq_right (by omega), zero_add,
        mul_assoc (PowerSeries.C (x + y)), PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
        coeff_succ_C_mul_X_sq_mul] at h1 h2
      rw [h1, h2]
      congr 1
      · congr 1; exact ih m (by omega)
      · cases m with
        | zero => simp
        | succ k =>
          dsimp only; congr 1; apply Finset.sum_congr rfl; intro ij hij
          have hij' : ij.1 + ij.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
          rw [ih ij.1 (by omega), ih ij.2 (by omega)]

/-- **Equation (3.6)**: `M(z) (1 - x z - α z^2 M(z)) = 1 + y z M(z)` in `R⟦X⟧`. -/
theorem motzkinGF_sub_x_rel {R : Type*} [CommRing R] (x y α : R) :
    motzkinGF x y α * (1 - PowerSeries.C x * PowerSeries.X -
      PowerSeries.C α * PowerSeries.X ^ 2 * motzkinGF x y α) =
      1 + PowerSeries.C y * PowerSeries.X * motzkinGF x y α := by
  have h := motzkinGF_eq x y α; rw [map_add] at h; linear_combination h

/-- **Equation (3.7)**: `M(z) (1 - y z - α z^2 M(z)) = 1 + x z M(z)` in `R⟦X⟧`. -/
theorem motzkinGF_sub_y_rel {R : Type*} [CommRing R] (x y α : R) :
    motzkinGF x y α * (1 - PowerSeries.C y * PowerSeries.X -
      PowerSeries.C α * PowerSeries.X ^ 2 * motzkinGF x y α) =
      1 + PowerSeries.C x * PowerSeries.X * motzkinGF x y α := by
  have h := motzkinGF_eq x y α; rw [map_add] at h; linear_combination h

/-- **Equation (3.8)**: `1 - (1 - x z) M(z) = - z M(z) (y + α z M(z))` in `R⟦X⟧`. -/
theorem one_sub_one_sub_x_mul_motzkinGF {R : Type*} [CommRing R] (x y α : R) :
    1 - (1 - PowerSeries.C x * PowerSeries.X) * motzkinGF x y α =
      -(PowerSeries.X * motzkinGF x y α *
        (PowerSeries.C y + PowerSeries.C α * PowerSeries.X * motzkinGF x y α)) := by
  have h := motzkinGF_eq x y α; rw [map_add] at h; linear_combination -h

private theorem isNoUmberZeroExcursion_cons_denim (w : List MotzkinLetter) :
    IsNoUmberZeroExcursion (.denim :: w) ↔ IsNoUmberZeroExcursion w := by
  constructor
  · intro hw
    refine ⟨(isExcursionWord_cons_horizontal (Or.inr rfl) w).mp hw.1, fun p q hpq ↦ ?_⟩
    simpa [wordHeight, MotzkinLetter.delta] using hw.2 (.denim :: p) q (by rw [hpq]; rfl)
  · intro hw
    refine ⟨(isExcursionWord_cons_horizontal (Or.inr rfl) w).mpr hw.1, fun p q hpq ↦ ?_⟩
    cases p with
    | nil => simp at hpq
    | cons a p' =>
      obtain ⟨rfl, hp'⟩ := List.cons_eq_cons.mp hpq
      simpa [wordHeight, MotzkinLetter.delta] using hw.2 p' q hp'

private theorem isNoUmberZeroExcursion_cons_up_iff (w : List MotzkinLetter) :
    IsNoUmberZeroExcursion (.up :: w) ↔
      ∃ w₁ w₂, w = w₁ ++ .down :: w₂ ∧ IsExcursionWord w₁ ∧ IsNoUmberZeroExcursion w₂ := by
  constructor
  · intro hw
    obtain ⟨w₁, w₂, hw_eq, h1, h2⟩ := (isExcursionWord_cons_up_iff w).mp hw.1
    refine ⟨w₁, w₂, hw_eq, h1, h2, fun p q hpq ↦ ?_⟩
    have hmid : wordHeight 0 (.up :: (w₁ ++ [.down])) = 0 := by
      simp [wordHeight, MotzkinLetter.delta,
        show wordDelta w₁ = 0 from by simpa [wordHeight] using h1.2]
    have hs := hw.2 (.up :: (w₁ ++ .down :: p)) q (by
      rw [hw_eq, hpq]; simp [List.cons_append, List.append_assoc])
    have heq : wordHeight 0 (.up :: (w₁ ++ .down :: p)) = wordHeight 0 p := by
      rw [show .up :: (w₁ ++ .down :: p) = (.up :: (w₁ ++ [.down])) ++ p by
        simp [List.cons_append, List.append_assoc], wordHeight_append, hmid]
    simp only [Int.ofNat_zero] at hs ⊢; rwa [← heq]
  · rintro ⟨w₁, w₂, rfl, h1, h2⟩
    refine ⟨isExcursionWord_up_down h1 h2.1, fun p q hpq ↦ ?_⟩
    cases p with
    | nil => simp at hpq
    | cons a p' =>
      obtain ⟨rfl, hp'⟩ := List.cons_eq_cons.mp hpq
      rcases List.append_eq_append_iff.mp hp' with ⟨t, hp't, ht⟩ | ⟨t, hw₁, ht⟩
      · cases t with
        | nil => simp at ht
        | cons b t' =>
          obtain ⟨rfl, h2eq⟩ := List.cons_eq_cons.mp ht
          have hmid : wordHeight 0 (.up :: (w₁ ++ [.down])) = 0 := by
            simp [wordHeight, MotzkinLetter.delta,
              show wordDelta w₁ = 0 from by simpa [wordHeight] using h1.2]
          have hfin : wordHeight 0 (.up :: p') = wordHeight 0 t' := by
            rw [hp't, show .up :: (w₁ ++ .down :: t') = (.up :: (w₁ ++ [.down])) ++ t' by
              simp [List.cons_append, List.append_assoc], wordHeight_append, hmid]
          simp only [Int.ofNat_zero]; rw [hfin]; exact h2.2 t' q h2eq
      · cases t with
        | nil => simp at ht
        | cons b t' =>
          have h0 := h1.1 p' ⟨b :: t', hw₁.symm⟩
          simp only [wordHeight, wordDelta_cons, MotzkinLetter.delta] at h0 ⊢; omega

/-- **Equation (3.3)** (polynomial form):
`M₀(z) (1 - y z - α z^2 M(z)) = 1` in `R⟦X⟧`. -/
theorem motzkinNoUmberZeroGF_mul_eq_one {R : Type*} [CommRing R] (x y α : R) :
    motzkinNoUmberZeroGF x y α * (1 - PowerSeries.C y * PowerSeries.X -
      PowerSeries.C α * PowerSeries.X ^ 2 * motzkinGF x y α) = 1 := by
  rw [motzkinNoUmberZeroGF_eq_wordGF]
  have hsplit := wordGF_split_head IsNoUmberZeroExcursion x y α
  have hnil : IsNoUmberZeroExcursion [] :=
    ⟨isMotzkinWord_nil_iff.mpr rfl, fun p q hp ↦ by cases p <;> simp at hp⟩
  have h_down : wordGF (fun w ↦ IsNoUmberZeroExcursion (.down :: w)) x y α = 0 :=
    wordGF_eq_zero_of_false (fun w hw ↦ by
      have h := hw.1.1 [.down] (by simp)
      simp [wordHeight, MotzkinLetter.delta] at h) x y α
  have h_umber : wordGF (fun w ↦ IsNoUmberZeroExcursion (.umber :: w)) x y α = 0 :=
    wordGF_eq_zero_of_false (fun w hw ↦ hw.2 [] w rfl (by simp)) x y α
  have h_denim : wordGF (fun w ↦ IsNoUmberZeroExcursion (.denim :: w)) x y α =
      wordGF IsNoUmberZeroExcursion x y α :=
    wordGF_congr isNoUmberZeroExcursion_cons_denim x y α
  have h_up := wordGF_cons_up_down_eq isNoUmberZeroExcursion_cons_up_iff x y α
  rw [← motzkinGF_eq_wordGF] at h_up
  simp only [hnil, ↓reduceIte] at hsplit
  rw [h_down, h_umber, h_denim, h_up, mul_zero, add_zero, mul_zero, add_zero] at hsplit
  linear_combination hsplit

/-- **Equation (3.3)** (Laurent series field form). -/
theorem motzkinNoUmberZeroGF_eq_div {K : Type*} [Field K] (x y α : K) :
    (motzkinNoUmberZeroGF x y α : K⸨X⸩) =
      1 / (1 - HahnSeries.C y * single 1 1 -
        HahnSeries.C α * single 1 1 ^ 2 * (motzkinGF x y α : K⸨X⸩)) := by
  have hmul := congrArg (HahnSeries.ofPowerSeries ℤ K) (motzkinNoUmberZeroGF_mul_eq_one x y α)
  simp only [map_mul, map_sub, map_one, map_pow, PowerSeries.coe_X,
    HahnSeries.ofPowerSeries_C] at hmul
  have hne : (1 - HahnSeries.C y * single 1 1 -
      HahnSeries.C α * single 1 1 ^ 2 * (motzkinGF x y α : K⸨X⸩) : K⸨X⸩) ≠ 0 := by
    intro hz; rw [hz, mul_zero] at hmul; exact zero_ne_one hmul
  exact eq_div_of_mul_eq hne hmul

/-! ### Bridge to Section 2 (`TableauxMotzkin.lean`) paths and tableaux -/

/-- Convert a generating-function `MotzkinLetter` to a Section 2 `TwoColMotzkinStep`. -/
@[expose] def MotzkinLetter.toStep : MotzkinLetter → TwoColMotzkinStep
  | .up => .up | .down => .down | .umber => .umber | .denim => .denim

/-- Convert a Section 2 `TwoColMotzkinStep` to a generating-function `MotzkinLetter`. -/
@[expose] def TwoColMotzkinStep.toLetter : TwoColMotzkinStep → MotzkinLetter
  | .up => .up | .down => .down | .umber => .umber | .denim => .denim

@[simp, grind =]
theorem MotzkinLetter.toStep_toLetter (s : TwoColMotzkinStep) : s.toLetter.toStep = s := by
  cases s <;> rfl

@[simp, grind =]
theorem TwoColMotzkinStep.toLetter_toStep (a : MotzkinLetter) : a.toStep.toLetter = a := by
  cases a <;> rfl

private theorem wordDelta_ofFn_take {n : ℕ} (s : Fin n → TwoColMotzkinStep) {k : ℕ} (hk : k ≤ n) :
    wordDelta ((List.ofFn fun i : Fin n ↦ (s i).toLetter).take k) =
      ∑ i : Fin n with i.1 < k, (s i).delta := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k < n := hk
    have htake : (List.ofFn fun i : Fin n ↦ (s i).toLetter).take (k + 1) =
        (List.ofFn fun i : Fin n ↦ (s i).toLetter).take k ++ [(s ⟨k, hk'⟩).toLetter] := by
      rw [take_succ_eq (by simpa using hk')]; simp
    have hfilt : (Finset.univ.filter fun i : Fin n ↦ i.1 < k + 1) =
        insert ⟨k, hk'⟩ (Finset.univ.filter fun i : Fin n ↦ i.1 < k) := by
      ext i; simp [Fin.ext_iff]; omega
    have hd : (s ⟨k, hk'⟩).toLetter.delta = (s ⟨k, hk'⟩).delta := by cases s ⟨k, hk'⟩ <;> rfl
    rw [htake, wordDelta_append, wordDelta_cons, wordDelta_nil, add_zero, ih hk'.le, hd, hfilt,
      Finset.sum_insert (by simp), add_comm]

private theorem wordWeight_ofFn {R : Type*} [CommRing R] (x y α : R) {n : ℕ}
    (s : Fin n → TwoColMotzkinStep) :
    wordWeight x y α (List.ofFn fun i : Fin n ↦ (s i).toLetter) =
      x ^ (Finset.univ.filter fun i : Fin n ↦ s i = .umber).card *
        y ^ (Finset.univ.filter fun i : Fin n ↦ s i = .denim).card *
        α ^ (Finset.univ.filter fun i : Fin n ↦ s i = .down).card := by
  have hgen : ∀ k ≤ n,
      wordWeight x y α ((List.ofFn fun i : Fin n ↦ (s i).toLetter).take k) =
        x ^ (Finset.univ.filter fun i : Fin n ↦ i.1 < k ∧ s i = .umber).card *
          y ^ (Finset.univ.filter fun i : Fin n ↦ i.1 < k ∧ s i = .denim).card *
          α ^ (Finset.univ.filter fun i : Fin n ↦ i.1 < k ∧ s i = .down).card := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk' : k < n := hk
      have htake : (List.ofFn fun i : Fin n ↦ (s i).toLetter).take (k + 1) =
          (List.ofFn fun i : Fin n ↦ (s i).toLetter).take k ++ [(s ⟨k, hk'⟩).toLetter] := by
        rw [take_succ_eq (by simpa using hk')]; simp
      have hcard (st : TwoColMotzkinStep) :
          (Finset.univ.filter fun i : Fin n ↦ i.1 < k + 1 ∧ s i = st).card =
            (Finset.univ.filter fun i : Fin n ↦ i.1 < k ∧ s i = st).card +
              if s ⟨k, hk'⟩ = st then 1 else 0 := by
        have hfilt : (Finset.univ.filter fun i : Fin n ↦ i.1 < k + 1) =
            insert ⟨k, hk'⟩ (Finset.univ.filter fun i : Fin n ↦ i.1 < k) := by
          ext i; simp [Fin.ext_iff]; omega
        rw [← Finset.filter_filter, ← Finset.filter_filter (p := fun i : Fin n ↦ i.1 < k), hfilt,
          Finset.filter_insert]
        split_ifs with hs
        · rw [Finset.card_insert_of_notMem (by simp)]
        · simp
      rw [htake, wordWeight_append, wordWeight_cons, wordWeight_nil, mul_one, ih hk'.le,
        hcard .umber, hcard .denim, hcard .down]
      cases h : s ⟨k, hk'⟩ <;> simp [TwoColMotzkinStep.toLetter, MotzkinLetter.weight, pow_succ] <;>
        ring
  have hn := hgen n le_rfl
  rw [List.take_of_length_le (by simp)] at hn
  simpa using hn

private theorem isAdmissibleMotzkinWord_ofFn_iff {f t n : ℕ} (P : TwoColMotzkinPath f t n) :
    IsAdmissibleMotzkinWord f t (List.ofFn fun i : Fin n ↦ (P.steps i).toLetter) ↔
      P.IsAdmissible := by
  let w := List.ofFn fun i : Fin n ↦ (P.steps i).toLetter
  have hsplit_eq : ∀ p q a, w = p ++ a :: q →
      ∃ i : Fin n, P.steps i = a.toStep ∧ p = w.take i.1 := by
    intro p q a hpq
    have hlen : p.length < n := by
      have := congrArg List.length hpq
      simp only [w, List.length_ofFn, List.length_append, List.length_cons] at this; omega
    have ha : (P.steps ⟨p.length, hlen⟩).toLetter = a := by
      have := congrArg (fun l : List MotzkinLetter ↦ l[p.length]?) hpq
      simpa [w, hlen] using this
    refine ⟨⟨p.length, hlen⟩, by simpa using congrArg MotzkinLetter.toStep ha, ?_⟩
    have htk := congrArg (List.take p.length) hpq
    rw [List.take_append_of_le_length le_rfl, List.take_length] at htk; exact htk.symm
  have htake_mem : ∀ (i : Fin n) (b : MotzkinLetter),
      b ∈ w.take i.1 ↔ ∃ j : Fin n, j < i ∧ P.steps j = b.toStep := fun i b ↦ by
    rw [List.mem_iff_getElem]
    constructor
    · rintro ⟨j, hj, hjb⟩
      have hjlt : j < i.1 := by simp only [List.length_take, w, List.length_ofFn] at hj; omega
      rw [List.getElem_take] at hjb
      have hjb' : (P.steps ⟨j, by omega⟩).toLetter = b := by simpa [w] using hjb
      exact ⟨⟨j, by omega⟩, hjlt, by simpa using congrArg MotzkinLetter.toStep hjb'⟩
    · rintro ⟨j, hj, hjs⟩
      refine ⟨j.1, by simp [w]; omega, ?_⟩
      rw [List.getElem_take]; simp [w, hjs]
  constructor
  · intro hw
    have hsplit_idx (i : Fin n) :
        w = w.take i.1 ++ (P.steps i).toLetter :: w.drop (i.1 + 1) := by
      have hs := List.take_append_drop i.1 w
      rw [List.drop_eq_getElem_cons (by simp [w])] at hs
      simpa [w] using hs.symm
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · exact (htake_mem i .up).mp (hw.2.1 (w.take i.1) (w.drop (i.1 + 1))
        ((hsplit_idx i).trans (by rw [hi]; rfl))).2
    · have hs := hw.2.1 (w.take i.1) (w.drop (i.1 + 1)) ((hsplit_idx i).trans (by rw [hi]; rfl))
      rw [TwoColMotzkinPath.height_def, ← wordDelta_ofFn_take P.steps i.2.le]
      exact hs.1
    · exact (htake_mem i .down).mp (hw.2.2 (w.take i.1) (w.drop (i.1 + 1))
        ((hsplit_idx i).trans (by rw [hi]; rfl)))
  · intro hP
    refine ⟨⟨fun p hp ↦ ?_, ?_⟩, fun p q hpq ↦ ?_, fun p q hpq ↦ ?_⟩
    · obtain ⟨k, hk, rfl⟩ : ∃ k ≤ n, p = w.take k := by
        obtain ⟨r, hr⟩ := hp
        exact ⟨p.length, by have := congrArg List.length hr; simp at this; omega,
          by have := congrArg (List.take p.length) hr
             rw [List.take_append_of_le_length le_rfl, List.take_length] at this; exact this⟩
      dsimp only [w]
      simpa [wordHeight, wordDelta_ofFn_take P.steps hk, TwoColMotzkinPath.height_def] using
        P.height_nonneg hk
    · have hend := P.height_end
      rw [TwoColMotzkinPath.height_def, ← wordDelta_ofFn_take P.steps le_rfl,
        List.take_of_length_le (by simp)] at hend
      exact hend
    · obtain ⟨i, hi, rfl⟩ := hsplit_eq p q .umber hpq
      refine ⟨?_, (htake_mem i .up).mpr (hP.1 i hi)⟩
      dsimp only [w]
      simpa [wordHeight, wordDelta_ofFn_take P.steps i.2.le, TwoColMotzkinPath.height_def] using
        hP.2.1 i hi
    · obtain ⟨i, hi, rfl⟩ := hsplit_eq p q .denim hpq
      exact (htake_mem i .down).mpr (hP.2.2 i hi)

/-- Coefficient of `admissibleMotzkinGF` as a weighted sum over `AdmissibleMotzkinPath f t n`. -/
theorem admissibleMotzkinGF_coeff_eq_sum_admissibleMotzkinPath {R : Type*} [CommRing R]
    (f t n : ℕ) (x y α : R) :
    (admissibleMotzkinGF f t x y α).coeff n =
      ∑ P : AdmissibleMotzkinPath f t n,
        x ^ P.1.umberCount * y ^ P.1.denimCount * α ^ P.1.downCount := by
  classical
  rw [admissibleMotzkinGF, PowerSeries.coeff_mk, admissibleWordsFinset]
  refine (Finset.sum_bij
    (fun (P : AdmissibleMotzkinPath f t n) _ ↦ List.ofFn fun i : Fin n ↦ (P.1.steps i).toLetter)
    ?_ ?_ ?_ ?_).symm
  · rintro ⟨P, hP⟩ _
    simp only [Finset.mem_filter, mem_wordsOfLength, List.length_ofFn, true_and]
    exact (isAdmissibleMotzkinWord_ofFn_iff P).mpr hP
  · rintro ⟨P₁, _⟩ _ ⟨P₂, _⟩ _ heq
    ext1; ext i
    have := congrArg (fun l : List MotzkinLetter ↦ l[i.1]?) heq
    simp only [List.getElem?_ofFn, i.2, ↓reduceDIte, Option.some.injEq] at this
    simpa using congrArg MotzkinLetter.toStep this
  · intro w hw
    simp only [Finset.mem_filter, mem_wordsOfLength] at hw
    let s : Fin n → TwoColMotzkinStep := fun i ↦ (w[i.1]'(by omega)).toStep
    have hw_eq : List.ofFn (fun i : Fin n ↦ (s i).toLetter) = w :=
      List.ext_getElem (by simp [hw.1]) fun i h1 h2 ↦ by simp [s]
    have hP : ∀ k ≤ n, 0 ≤ motzkinHeight s f k := fun k hk ↦ by
      rw [motzkinHeight_def, ← wordDelta_ofFn_take s hk, hw_eq]
      exact hw.2.1.1 (w.take k) (List.take_prefix k w)
    have hPend : motzkinHeight s f n = (t : ℤ) := by
      rw [motzkinHeight_def, ← wordDelta_ofFn_take s le_rfl, hw_eq, List.take_of_length_le hw.1.le]
      exact hw.2.1.2
    let P : TwoColMotzkinPath f t n := ⟨s, hP, hPend⟩
    exact ⟨⟨P, (isAdmissibleMotzkinWord_ofFn_iff P).mp (hw_eq.symm ▸ hw.2)⟩,
      Finset.mem_univ _, hw_eq⟩
  · rintro ⟨P, _⟩ _
    exact (wordWeight_ofFn x y α P.steps).symm

/-- At `x = y = α = 1`, the `z^n` coefficient of `admissibleMotzkinGF f t` is the number of
admissible two-coloured Motzkin paths of length `n` from `(0, f)` to `(n, t)`. -/
theorem admissibleMotzkinGF_coeff_one_eq_card (f t n : ℕ) :
    (admissibleMotzkinGF f t (1 : ℚ) 1 1).coeff n =
      (Fintype.card (AdmissibleMotzkinPath f t n) : ℚ) := by
  rw [admissibleMotzkinGF_coeff_eq_sum_admissibleMotzkinPath]; simp

/-- Cumulative skew set-valued standard tableau count equals the `z^n` coefficient of
`admissibleMotzkinGF f t 1 1 1`. -/
theorem admissibleMotzkinGF_coeff_one_eq_sum_skewTableaux (f t n : ℕ) :
    (admissibleMotzkinGF f t (1 : ℚ) 1 1).coeff n =
      ((∑ e ∈ Finset.range (n + 1),
        Fintype.card (SkewSetValuedStandardTableau (firstRowShape f) (twoRowShape e t) n) : ℕ) :
        ℚ) := by
  rw [admissibleMotzkinGF_coeff_one_eq_card,
    sum_card_skewSetValuedStandardTableau_eq_card_admissibleMotzkinPath]

/-- Cumulative straight set-valued standard tableau count equals the `z^n` coefficient of
`admissibleMotzkinGF 0 t 1 1 1`. -/
theorem admissibleMotzkinGF_zero_coeff_one_eq_sum_straightTableaux (t n : ℕ) :
    (admissibleMotzkinGF 0 t (1 : ℚ) 1 1).coeff n =
      ((∑ e ∈ Finset.range (n + 1),
        Fintype.card (SetValuedStandardTableau (twoRowShape e t) n) : ℕ) : ℚ) := by
  rw [admissibleMotzkinGF_coeff_one_eq_card,
    sum_card_setValuedStandardTableau_eq_card_admissibleMotzkinPath]

/-! ### Geometric power series helper `1 / (1 - c X)` -/

/-- Formal geometric power series `1 / (1 - c X) = ∑_{n ≥ 0} c^n X^n` over any `CommRing R`. -/
noncomputable def invOneSubMulX {R : Type*} [CommRing R] (c : R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ c ^ n

@[simp, grind =]
theorem coeff_invOneSubMulX {R : Type*} [CommRing R] (c : R) (n : ℕ) :
    PowerSeries.coeff n (invOneSubMulX c) = c ^ n := by simp [invOneSubMulX]

theorem invOneSubMulX_mul_one_sub {R : Type*} [CommRing R] (c : R) :
    invOneSubMulX c * (1 - PowerSeries.C c * PowerSeries.X) = 1 := by
  ext n
  cases n with
  | zero => simp [invOneSubMulX]
  | succ n =>
    rw [mul_sub, mul_one, mul_comm (PowerSeries.C c) PowerSeries.X, ← mul_assoc,
      mul_comm (invOneSubMulX c), mul_assoc, PowerSeries.coeff_one, ite_eq_right (by omega),
      map_sub, PowerSeries.coeff_succ_X_mul, mul_comm (invOneSubMulX c),
      PowerSeries.coeff_C_mul, coeff_invOneSubMulX, coeff_invOneSubMulX, pow_succ', sub_self]

theorem invOneSubMulX_coe {K : Type*} [Field K] (c : K) :
    (invOneSubMulX c : K⸨X⸩) = 1 / (1 - HahnSeries.C c * single 1 1) := by
  have h := congrArg (HahnSeries.ofPowerSeries ℤ K) (invOneSubMulX_mul_one_sub c)
  simp only [map_mul, map_sub, map_one, PowerSeries.coe_X, HahnSeries.ofPowerSeries_C] at h
  have hne : (1 - HahnSeries.C c * single 1 1 : K⸨X⸩) ≠ 0 := by
    intro hz; rw [hz, mul_zero] at h; exact zero_ne_one h
  exact eq_div_of_mul_eq hne h

/-- Any coefficient strictly below `m` in `A ^ m` vanishes when `constantCoeff A = 0`. -/
theorem coeff_pow_eq_zero_of_lt {R : Type*} [CommRing R] {A : R⟦X⟧}
    (hA0 : PowerSeries.constantCoeff A = 0) {m k : ℕ} (hkm : k < m) :
    PowerSeries.coeff k (A ^ m) = 0 := by
  induction m generalizing k with
  | zero => omega
  | succ m ih =>
    rw [pow_succ, PowerSeries.coeff_mul, Finset.sum_eq_zero]
    intro ij hij
    have hij' : ij.1 + ij.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    by_cases h0 : ij.2 = 0
    · simp [h0, PowerSeries.coeff_zero_eq_constantCoeff, hA0]
    · rw [ih (k := ij.1) (by omega), zero_mul]

/-- Recover `F * (1 - A) = B` from finite partial-sum coefficient representations. -/
theorem powerSeries_mul_one_sub_eq_of_partial_sums {R : Type*} [CommRing R]
    (F B A : R⟦X⟧) (hA0 : PowerSeries.constantCoeff A = 0)
    (hF : ∀ n : ℕ, PowerSeries.coeff n F =
      ∑ s ∈ Finset.range (n + 1), PowerSeries.coeff n (B * A ^ s)) :
    F * (1 - A) = B := by
  ext n
  let S : R⟦X⟧ := ∑ s ∈ Finset.range (n + 1), B * A ^ s
  have hS_coeff : ∀ k ≤ n, PowerSeries.coeff k S = PowerSeries.coeff k F := fun k hk ↦ by
    rw [hF k, map_sum, Finset.sum_subset (Finset.range_mono (by omega : k + 1 ≤ n + 1))]
    intro s _ hs
    simp only [Finset.mem_range, not_lt] at hs
    rw [PowerSeries.coeff_mul, Finset.sum_eq_zero]
    intro ij hij
    have hij' : ij.1 + ij.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    rw [coeff_pow_eq_zero_of_lt hA0 (by omega), mul_zero]
  have hdiff : PowerSeries.coeff n ((F - S) * (1 - A)) = 0 := by
    rw [PowerSeries.coeff_mul, Finset.sum_eq_zero]
    intro ij hij
    have hij' : ij.1 + ij.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    rw [map_sub, hS_coeff ij.1 (by omega), sub_self, zero_mul]
  have hgeom : S * (1 - A) = B - B * A ^ (n + 1) := by
    simp only [S, Finset.sum_mul, mul_assoc]
    rw [← Finset.mul_sum]
    have hterm (s : ℕ) : A ^ s * (1 - A) = A ^ s - A ^ (s + 1) := by ring
    simp_rw [hterm, Finset.sum_range_sub' (fun s ↦ A ^ s) (n + 1), pow_zero]
    ring
  have hBpow : PowerSeries.coeff n (B * A ^ (n + 1)) = 0 := by
    rw [PowerSeries.coeff_mul, Finset.sum_eq_zero]
    intro ij hij
    have hij' : ij.1 + ij.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    rw [coeff_pow_eq_zero_of_lt hA0 (by omega), mul_zero]
  rw [sub_mul, map_sub, sub_eq_zero] at hdiff
  rw [hdiff, hgeom, map_sub, hBpow, sub_zero]

/-- Formal geometric power series `∑_{s ≥ 0} B * A ^ s` (intended for `constantCoeff A = 0`). -/
noncomputable def geomSumGF {R : Type*} [CommRing R] (B A : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ ∑ s ∈ Finset.range (n + 1), PowerSeries.coeff n (B * A ^ s)

@[simp, grind =]
theorem coeff_geomSumGF {R : Type*} [CommRing R] (B A : R⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (geomSumGF B A) =
      ∑ s ∈ Finset.range (n + 1), PowerSeries.coeff n (B * A ^ s) := by
  simp [geomSumGF]

/-- Product identity `geomSumGF B A * (1 - A) = B` whenever `constantCoeff A = 0`. -/
theorem geomSumGF_mul_one_sub {R : Type*} [CommRing R] (B A : R⟦X⟧)
    (hA0 : PowerSeries.constantCoeff A = 0) :
    geomSumGF B A * (1 - A) = B :=
  powerSeries_mul_one_sub_eq_of_partial_sums (geomSumGF B A) B A hA0 (coeff_geomSumGF B A)

/-- Rational form `(geomSumGF B A : K⸨X⸩) = B / (1 - A)` in `K⸨X⸩`. -/
theorem geomSumGF_coe_eq_div {K : Type*} [Field K] (B A : K⟦X⟧)
    (hA0 : PowerSeries.constantCoeff A = 0) :
    (geomSumGF B A : K⸨X⸩) = (B : K⸨X⸩) / (1 - (A : K⸨X⸩)) := by
  have h := congrArg (HahnSeries.ofPowerSeries ℤ K) (geomSumGF_mul_one_sub B A hA0)
  simp only [map_mul, map_sub, map_one] at h
  have hne : (1 - (A : K⸨X⸩)) ≠ 0 := by
    intro hz
    have hc := congrArg (fun s : K⸨X⸩ ↦ s.coeff 0) hz
    simp only [HahnSeries.coeff_sub, HahnSeries.coeff_one, ↓reduceIte, PowerSeries.coeff_coe,
      Int.natAbs_zero, lt_self_iff_false, PowerSeries.coeff_zero_eq_constantCoeff, hA0,
      sub_zero, HahnSeries.coeff_zero] at hc
    exact one_ne_zero hc
  exact eq_div_of_mul_eq hne h

/-- Split a `ℕ`-indexed power series tail at index `t` into a finite prefix sum plus `geomSumGF`. -/
theorem sum_range_eq_add_geomSumGF {R : Type*} [CommRing R] (W : ℕ → R⟦X⟧) (t : ℕ)
    (B A : R⟦X⟧)
    (hW_lt : ∀ s n : ℕ, n < s → PowerSeries.coeff n (W s) = 0)
    (hW_ge : ∀ j : ℕ, W (t + j) = B * A ^ j) (n : ℕ) :
    ∑ s ∈ Finset.range (n + 1), PowerSeries.coeff n (W s) =
      PowerSeries.coeff n ((∑ s ∈ Finset.range t, W s) + geomSumGF B A) := by
  rw [map_add, map_sum, coeff_geomSumGF]
  by_cases hnt : n + 1 ≤ t
  · have hsum_t : ∑ s ∈ Finset.range t, PowerSeries.coeff n (W s) =
        ∑ s ∈ Finset.range (n + 1), PowerSeries.coeff n (W s) := by
      rw [← Finset.sum_subset (Finset.range_mono hnt)]
      intro s hs hsn
      simp only [Finset.mem_range, not_lt] at hs hsn
      exact hW_lt s n (by omega)
    have hgeom : ∑ j ∈ Finset.range (n + 1), PowerSeries.coeff n (B * A ^ j) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [PowerSeries.coeff_mul, Finset.sum_eq_zero]
      intro ij hij
      have hij' : ij.1 + ij.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
      have hB0 : B = W t := by simpa using (hW_ge 0).symm
      rw [hB0, hW_lt t ij.1 (by omega), zero_mul]
    rw [hsum_t, hgeom, add_zero]
  · have ht_le : t ≤ n + 1 := by omega
    have hsplit : ∑ s ∈ Finset.range (n + 1), PowerSeries.coeff n (W s) =
        (∑ s ∈ Finset.range t, PowerSeries.coeff n (W s)) +
          ∑ j ∈ Finset.range (n + 1 - t), PowerSeries.coeff n (W (t + j)) := by
      rw [← Finset.sum_range_add_sum_Ico (fun s ↦ PowerSeries.coeff n (W s)) ht_le]
      congr 1
      refine Finset.sum_bij (fun s _ ↦ s - t) ?_ ?_ ?_ ?_
      · intro s hs; simp only [Finset.mem_Ico, Finset.mem_range] at hs ⊢; omega
      · intro a ha b hb hab; simp only [Finset.mem_Ico] at ha hb; omega
      · intro j hj; simp only [Finset.mem_range] at hj
        exact ⟨t + j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro s hs; simp only [Finset.mem_Ico] at hs; rw [Nat.add_sub_of_le hs.1]
    have htail : ∑ j ∈ Finset.range (n + 1), PowerSeries.coeff n (B * A ^ j) =
        ∑ j ∈ Finset.range (n + 1 - t), PowerSeries.coeff n (W (t + j)) := by
      rw [← Finset.sum_subset (Finset.range_mono (by omega : n + 1 - t ≤ n + 1))]
      · refine Finset.sum_congr rfl fun j _ ↦ by rw [hW_ge j]
      · intro j hj hj2
        simp only [Finset.mem_range, not_lt] at hj hj2
        simpa [hW_ge j] using hW_lt (t + j) n (by omega)
    rw [hsplit, htail]

end Papers.arxiv_2501_09208
