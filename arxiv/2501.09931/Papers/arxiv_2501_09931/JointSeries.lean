module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Shattuck, "Further Results for the
   Capacity Statistic Distribution on Compositions of 1's and 2's", arXiv:2501.09931 (v1),
   https://arxiv.org/abs/2501.09931. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Papers.arxiv_2501_09931.JointDistribution

import Mathlib.Tactic.Ring

/-!
# Capacity Statistic Distribution on Compositions of 1's and 2's: Joint Generating Series

Functional equations, Lambert-type series expansion in `PowerSeries.WithPiTopology`, and rational
specialization at $q = 1$ for the joint generating series $F(x, y; p, q)$ from Section 3 of Mark
Shattuck, *Further Results for the Capacity Statistic Distribution on Compositions of 1's and 2's*
(`arXiv:2501.09931v1`), proved under standard Lean axioms.

## Main declarations

* `jointGenSeriesLastOne_eq`, `jointGenSeries_eq_one_add`,
  `jointGenSeries_eq_one_add_lastTwo_mul`, `jointGenSeriesLastTwo_eq`: generating-series
  functional equations relating $F(x, y; p, q)$, $F^{(1)}(x)$, $F^{(2)}(x)$, and
  `PowerSeries.rescale q`.
* `jointGenTerm`, `jointGenTerm_def`, `X_pow_two_mul_dvd_jointGenTerm`: general series term
  $q^{m^2} x^{2m} / \bigl((1 - p x)(1 - p q^m x) \prod_{j=1}^{m-1} (1 - p q^j y x)\bigr)$
  and its divisibility by `PowerSeries.X ^ (2 * m)`.
* `coeff_jointGenSeries_eq_sum`, `hasSum_jointGenTerm`, `jointGenSeries_eq_tsum`: finite
  coefficientwise formula and infinite Lambert-type series expansion for $F(x, y; p, q)$ in
  `PowerSeries.WithPiTopology` (Theorem 6).
* `jointGenSeries_one_eq`: closed rational form for $F(x, y; p, 1)$ (Corollary 7).

## Source correspondence

* Section 3, Theorem 6 (`main.tex`, lines 395–429): `jointGenSeriesLastOne_eq`,
  `jointGenSeries_eq_one_add`, `jointGenSeries_eq_one_add_lastTwo_mul`,
  `jointGenSeriesLastTwo_eq`, `jointGenTerm`, `jointGenTerm_def`,
  `X_pow_two_mul_dvd_jointGenTerm`, `coeff_jointGenSeries_eq_sum`, `hasSum_jointGenTerm`,
  `jointGenSeries_eq_tsum`.
* Section 3, Corollary 7 (`main.tex`, lines 433–438): `jointGenSeries_one_eq`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2501_09931

open scoped PowerSeries.WithPiTopology

/-! ### Functional equations and the series expansion for $F(x, y; p, q)$ -/

private lemma eq_mul_invOfUnit_of_mul_eq {R : Type*} [CommRing R] {A B U : PowerSeries R}
    (hU : PowerSeries.constantCoeff U = 1) (h : A * U = B) :
    A = B * PowerSeries.invOfUnit U 1 := by
  calc
    A = A * (U * PowerSeries.invOfUnit U 1) := by rw [PowerSeries.mul_invOfUnit U 1 hU, mul_one]
    _ = B * PowerSeries.invOfUnit U 1 := by rw [← mul_assoc, h]

private lemma invOfUnit_mul_eq {R : Type*} [CommRing R] {U V : PowerSeries R}
    (hU : PowerSeries.constantCoeff U = 1) (hV : PowerSeries.constantCoeff V = 1) :
    PowerSeries.invOfUnit (U * V) 1 = PowerSeries.invOfUnit U 1 * PowerSeries.invOfUnit V 1 := by
  symm; refine (eq_mul_invOfUnit_of_mul_eq (by simp [hU, hV]) ?_).trans (one_mul _)
  calc
    PowerSeries.invOfUnit U 1 * PowerSeries.invOfUnit V 1 * (U * V)
      = (PowerSeries.invOfUnit U 1 * U) * (PowerSeries.invOfUnit V 1 * V) := by ring
    _ = 1 := by rw [PowerSeries.invOfUnit_mul U 1 hU, PowerSeries.invOfUnit_mul V 1 hV, one_mul]

private lemma rescale_invOfUnit_eq {R : Type*} [CommRing R] (a : R) {U : PowerSeries R}
    (hU : PowerSeries.constantCoeff U = 1) :
    PowerSeries.rescale a (PowerSeries.invOfUnit U 1) =
      PowerSeries.invOfUnit (PowerSeries.rescale a U) 1 := by
  have hU' : PowerSeries.constantCoeff (PowerSeries.rescale a U) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero,
      one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, hU]
  refine (eq_mul_invOfUnit_of_mul_eq hU' ?_).trans (one_mul _)
  rw [← map_mul, PowerSeries.invOfUnit_mul U 1 hU, map_one]

private lemma coeff_invOfUnit_one_sub_C_mul_X {R : Type*} [CommRing R] (a : R) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.invOfUnit (1 - PowerSeries.C a * PowerSeries.X) 1) =
      a ^ n := by
  have heq : PowerSeries.mk (fun m ↦ a ^ m) =
      PowerSeries.invOfUnit (1 - PowerSeries.C a * PowerSeries.X) 1 := by
    refine (eq_mul_invOfUnit_of_mul_eq (by simp) ?_).trans (one_mul _)
    ext m; cases m with
    | zero => simp
    | succ m =>
      rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mk,
        show PowerSeries.mk (fun k ↦ a ^ k) * (PowerSeries.C a * PowerSeries.X) =
          PowerSeries.C a * (PowerSeries.X * PowerSeries.mk (fun k ↦ a ^ k)) by ring,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, pow_succ',
        sub_self, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero m)]
  rw [← heq, PowerSeries.coeff_mk]

/-- Generating-series relation $F^{(1)}(x) = p x F(x)$ over any commutative semiring `R`. -/
theorem jointGenSeriesLastOne_eq {R : Type*} [CommSemiring R] (y p q : R) :
    jointGenSeriesLastOne y p q = PowerSeries.C p * PowerSeries.X * jointGenSeries y p q := by
  ext n; rw [coeff_jointGenSeriesLastOne, mul_assoc, PowerSeries.coeff_C_mul]
  cases n with
  | zero => simp
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, coeff_jointGenSeries, jointDistLastOne_eq y p q (by omega),
      Nat.add_sub_cancel]

/-- Decomposition $F(x) = 1 + F^{(1)}(x) + F^{(2)}(x)$ over any commutative semiring `R`. -/
theorem jointGenSeries_eq_one_add {R : Type*} [CommSemiring R] (y p q : R) :
    jointGenSeries y p q = 1 + jointGenSeriesLastOne y p q + jointGenSeriesLastTwo y p q := by
  ext n; simp only [map_add, coeff_jointGenSeries, coeff_jointGenSeriesLastOne,
    coeff_jointGenSeriesLastTwo, PowerSeries.coeff_one]
  cases n with
  | zero => simp
  | succ n =>
    rw [ite_eq_right (Nat.succ_ne_zero n), zero_add]
    exact jointDist_eq_add_last _ _ _ (by omega)

/-- Functional equation $F(x, y; p, q) = (1 + F^{(2)}(x, y; p, q)) (1 - p x)^{-1}$ over any
commutative ring `R`. -/
theorem jointGenSeries_eq_one_add_lastTwo_mul {R : Type*} [CommRing R] (y p q : R) :
    jointGenSeries y p q =
      (1 + jointGenSeriesLastTwo y p q) *
        PowerSeries.invOfUnit (1 - PowerSeries.C p * PowerSeries.X) 1 := by
  refine eq_mul_invOfUnit_of_mul_eq (by simp) ?_
  rw [mul_sub, mul_one,
    show jointGenSeries y p q * (PowerSeries.C p * PowerSeries.X) =
      PowerSeries.C p * PowerSeries.X * jointGenSeries y p q by ring,
    ← jointGenSeriesLastOne_eq y p q]
  conv_lhs => rw [jointGenSeries_eq_one_add y p q]
  ring

/-- Functional equation $F^{(2)}(x) = \frac{q x^2}{1 - p q x} + \frac{q x^2}{1 - p q x y}
F^{(2)}(q x)$ over any commutative ring `R`, where $x \mapsto q x$ is `PowerSeries.rescale q`. -/
theorem jointGenSeriesLastTwo_eq {R : Type*} [CommRing R] (y p q : R) :
    jointGenSeriesLastTwo y p q =
      PowerSeries.C q * PowerSeries.X ^ 2 *
        PowerSeries.invOfUnit (1 - PowerSeries.C (p * q) * PowerSeries.X) 1 +
      PowerSeries.C q * PowerSeries.X ^ 2 *
        PowerSeries.invOfUnit (1 - PowerSeries.C (p * q * y) * PowerSeries.X) 1 *
        PowerSeries.rescale q (jointGenSeriesLastTwo y p q) := by
  ext n; rw [coeff_jointGenSeriesLastTwo, map_add]
  rcases n with _ | _ | m
  · simp [mul_assoc, PowerSeries.coeff_X_pow_mul']
  · simp [mul_assoc, PowerSeries.coeff_X_pow_mul']
  · have hn : 2 ≤ m + 2 := by omega
    rw [jointDistLastTwo_eq y p q hn, show m + 2 - 2 = m by omega,
      show m + 2 - 1 = m + 1 by omega]
    have hterm1 : PowerSeries.coeff (m + 2)
        (PowerSeries.C q * PowerSeries.X ^ 2 *
          PowerSeries.invOfUnit (1 - PowerSeries.C (p * q) * PowerSeries.X) 1) =
        p ^ m * q ^ (m + 1) := by
      rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', ite_eq_left hn,
        show m + 2 - 2 = m by omega, coeff_invOfUnit_one_sub_C_mul_X]; ring
    rw [hterm1]; congr 1; rw [PowerSeries.coeff_mul]
    have hsub : ∀ ab ∈ Finset.antidiagonal (m + 2),
        PowerSeries.coeff ab.1
          (PowerSeries.C q * PowerSeries.X ^ 2 *
            PowerSeries.invOfUnit (1 - PowerSeries.C (p * q * y) * PowerSeries.X) 1) *
          PowerSeries.coeff ab.2 (PowerSeries.rescale q (jointGenSeriesLastTwo y p q)) =
        if 2 ≤ ab.1 ∧ 2 ≤ ab.2 then
          (p * y) ^ (ab.1 - 2) * q ^ (m + 1) * jointDistLastTwo y p q ab.2
        else 0 := by
      intro ⟨a, b⟩ hab; rw [Finset.mem_antidiagonal] at hab
      rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
        PowerSeries.coeff_rescale, coeff_jointGenSeriesLastTwo]
      by_cases ha : 2 ≤ a
      · rw [ite_eq_left ha, coeff_invOfUnit_one_sub_C_mul_X]
        by_cases hb : 2 ≤ b
        · rw [ite_eq_left ⟨ha, hb⟩]
          have hexp : q * (p * q * y) ^ (a - 2) * q ^ b = (p * y) ^ (a - 2) * q ^ (m + 1) := by
            calc
              q * (p * q * y) ^ (a - 2) * q ^ b
                = (p * y) ^ (a - 2) * (q ^ 1 * q ^ (a - 2) * q ^ b) := by ring
              _ = (p * y) ^ (a - 2) * q ^ (1 + (a - 2) + b) := by rw [← pow_add, ← pow_add]
              _ = (p * y) ^ (a - 2) * q ^ (m + 1) := by rw [show 1 + (a - 2) + b = m + 1 by omega]
          rw [← mul_assoc, hexp]
        · rw [ite_eq_right (fun h ↦ hb h.2)]
          rcases b with _ | _ | b' <;> [simp; simp; omega]
      · rw [ite_eq_right ha, ite_eq_right (fun h ↦ ha h.1), mul_zero, zero_mul]
    rw [Finset.sum_congr rfl hsub, ← Finset.sum_filter]
    refine Finset.sum_bij (fun j _ ↦ (j, m + 2 - j)) ?_ (fun _ _ _ _ h ↦ (Prod.mk.inj h).1) ?_
      (fun _ _ ↦ rfl)
    · intro j hj; rw [Finset.mem_Icc] at hj
      rw [Finset.mem_filter, Finset.mem_antidiagonal]; exact ⟨by omega, by omega, by omega⟩
    · intro ⟨a, b⟩ hab; rw [Finset.mem_filter, Finset.mem_antidiagonal] at hab
      exact ⟨a, Finset.mem_Icc.mpr ⟨hab.2.1, by omega⟩, Prod.ext rfl (by omega)⟩

/-- The `m`-th term in the Lambert-type series expansion of `jointGenSeries y p q`:
$q^{m^2} x^{2m} / \bigl((1 - p x)(1 - p q^m x) \prod_{j=1}^{m-1} (1 - p q^j y x)\bigr)$. -/
noncomputable def jointGenTerm {R : Type*} [CommRing R] (y p q : R) (m : ℕ) : PowerSeries R :=
  PowerSeries.C (q ^ (m ^ 2)) * PowerSeries.X ^ (2 * m) *
    PowerSeries.invOfUnit
      ((1 - PowerSeries.C p * PowerSeries.X) *
        (1 - PowerSeries.C (p * q ^ m) * PowerSeries.X) *
        ∏ j ∈ Finset.Icc 1 (m - 1), (1 - PowerSeries.C (p * q ^ j * y) * PowerSeries.X)) 1

/-- Unfolding equation for `jointGenTerm`. -/
theorem jointGenTerm_def {R : Type*} [CommRing R] (y p q : R) (m : ℕ) :
    jointGenTerm y p q m =
      PowerSeries.C (q ^ (m ^ 2)) * PowerSeries.X ^ (2 * m) *
        PowerSeries.invOfUnit
          ((1 - PowerSeries.C p * PowerSeries.X) *
            (1 - PowerSeries.C (p * q ^ m) * PowerSeries.X) *
            ∏ j ∈ Finset.Icc 1 (m - 1),
              (1 - PowerSeries.C (p * q ^ j * y) * PowerSeries.X)) 1 := by
  rfl

/-- `PowerSeries.X ^ (2 * m)` divides `jointGenTerm y p q m`. -/
theorem X_pow_two_mul_dvd_jointGenTerm {R : Type*} [CommRing R] (y p q : R) (m : ℕ) :
    PowerSeries.X ^ (2 * m) ∣ jointGenTerm y p q m :=
  ⟨PowerSeries.C (q ^ (m ^ 2)) * PowerSeries.invOfUnit _ 1, by rw [jointGenTerm_def]; ring⟩

private noncomputable def jointGenTermLastTwo {R : Type*} [CommRing R] (y p q : R) (m : ℕ) :
    PowerSeries R :=
  PowerSeries.C (q ^ (m ^ 2)) * PowerSeries.X ^ (2 * m) *
    PowerSeries.invOfUnit
      ((1 - PowerSeries.C (p * q ^ m) * PowerSeries.X) *
        ∏ j ∈ Finset.Icc 1 (m - 1), (1 - PowerSeries.C (p * q ^ j * y) * PowerSeries.X)) 1

private lemma constantCoeff_prod_one_sub {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι)
    (c : ι → R) :
    PowerSeries.constantCoeff (∏ j ∈ s, (1 - PowerSeries.C (c j) * PowerSeries.X)) = 1 := by
  rw [map_prod]; exact Finset.prod_eq_one fun j _ ↦ by simp

private lemma jointGenTerm_eq_lastTwo_mul {R : Type*} [CommRing R] (y p q : R) (m : ℕ) :
    jointGenTerm y p q m =
      jointGenTermLastTwo y p q m *
        PowerSeries.invOfUnit (1 - PowerSeries.C p * PowerSeries.X) 1 := by
  have h2 : PowerSeries.constantCoeff
      ((1 - PowerSeries.C (p * q ^ m) * PowerSeries.X) *
        ∏ j ∈ Finset.Icc 1 (m - 1), (1 - PowerSeries.C (p * q ^ j * y) * PowerSeries.X)) = 1 := by
    rw [map_mul, constantCoeff_prod_one_sub]; simp
  rw [jointGenTerm_def, jointGenTermLastTwo, mul_assoc (1 - PowerSeries.C p * PowerSeries.X),
    invOfUnit_mul_eq (by simp) h2]; ring

private noncomputable def iterStepOp {R : Type*} [CommRing R] (y p q : R) (g : PowerSeries R) :
    PowerSeries R :=
  PowerSeries.C q * PowerSeries.X ^ 2 *
    PowerSeries.invOfUnit (1 - PowerSeries.C (p * q * y) * PowerSeries.X) 1 *
    PowerSeries.rescale q g

private lemma iterStepOp_add {R : Type*} [CommRing R] (y p q : R) (g₁ g₂ : PowerSeries R) :
    iterStepOp y p q (g₁ + g₂) = iterStepOp y p q g₁ + iterStepOp y p q g₂ := by
  simp only [iterStepOp, map_add, mul_add]

private lemma iterStepOp_jointGenTermLastTwo {R : Type*} [CommRing R] (y p q : R) {m : ℕ}
    (hm : 1 ≤ m) :
    iterStepOp y p q (jointGenTermLastTwo y p q m) = jointGenTermLastTwo y p q (m + 1) := by
  have hU : PowerSeries.constantCoeff
      ((1 - PowerSeries.C (p * q ^ m) * PowerSeries.X) *
        ∏ j ∈ Finset.Icc 1 (m - 1), (1 - PowerSeries.C (p * q ^ j * y) * PowerSeries.X)) = 1 := by
    rw [map_mul, constantCoeff_prod_one_sub]; simp
  have hrescC : ∀ a : R, PowerSeries.rescale q (PowerSeries.C a) = PowerSeries.C a := fun a ↦ by
    ext n; cases n <;> simp
  have hresc_lin : ∀ a : R,
      PowerSeries.rescale q (1 - PowerSeries.C a * PowerSeries.X) =
        1 - PowerSeries.C (a * q) * PowerSeries.X := fun a ↦ by
    rw [map_sub, map_one, map_mul, hrescC, PowerSeries.rescale_X, map_mul]; ring
  have hresc_prod :
      PowerSeries.rescale q
        (∏ j ∈ Finset.Icc 1 (m - 1), (1 - PowerSeries.C (p * q ^ j * y) * PowerSeries.X)) =
      ∏ j ∈ Finset.Icc 2 m, (1 - PowerSeries.C (p * q ^ j * y) * PowerSeries.X) := by
    rw [map_prod]
    refine Finset.prod_bij (fun j _ ↦ j + 1)
      (fun j hj ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_Icc.mp hj; omega,
        by have := Finset.mem_Icc.mp hj; omega⟩)
      (fun _ _ _ _ h ↦ Nat.add_right_cancel h)
      (fun k hk ↦ ⟨k - 1, Finset.mem_Icc.mpr ⟨by have := Finset.mem_Icc.mp hk; omega,
        by have := Finset.mem_Icc.mp hk; omega⟩, by have := Finset.mem_Icc.mp hk; omega⟩)
      fun j _ ↦ by
        rw [hresc_lin]; congr 1
        have hexp : p * q ^ j * y * q = p * q ^ (j + 1) * y := by rw [pow_succ]; ring
        rw [hexp]
  have hprod_split :
      (∏ j ∈ Finset.Icc 1 m, (1 - PowerSeries.C (p * q ^ j * y) * PowerSeries.X)) =
        (1 - PowerSeries.C (p * q * y) * PowerSeries.X) *
          ∏ j ∈ Finset.Icc 2 m, (1 - PowerSeries.C (p * q ^ j * y) * PowerSeries.X) := by
    have hI : Finset.Icc 1 m = insert 1 (Finset.Icc 2 m) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hI, Finset.prod_insert (by simp), pow_one]
  have hresc_term :
      PowerSeries.rescale q (jointGenTermLastTwo y p q m) =
        PowerSeries.C (q ^ (m ^ 2 + 2 * m)) * PowerSeries.X ^ (2 * m) *
          PowerSeries.invOfUnit
            ((1 - PowerSeries.C (p * q ^ (m + 1)) * PowerSeries.X) *
              ∏ j ∈ Finset.Icc 2 m, (1 - PowerSeries.C (p * q ^ j * y) * PowerSeries.X)) 1 := by
    rw [jointGenTermLastTwo, map_mul, map_mul, hrescC (q ^ (m ^ 2)),
      map_pow (PowerSeries.rescale q) PowerSeries.X (2 * m), PowerSeries.rescale_X,
      rescale_invOfUnit_eq q hU, map_mul, hresc_lin, hresc_prod, mul_pow, ← map_pow, ← mul_assoc,
      ← map_mul, ← pow_add, show p * q ^ m * q = p * q ^ (m + 1) by rw [pow_succ]; ring]
  have h2 : PowerSeries.constantCoeff
      ((1 - PowerSeries.C (p * q ^ (m + 1)) * PowerSeries.X) *
        ∏ j ∈ Finset.Icc 2 m, (1 - PowerSeries.C (p * q ^ j * y) * PowerSeries.X)) = 1 := by
    rw [map_mul, constantCoeff_prod_one_sub]; simp
  rw [iterStepOp, hresc_term]
  have hmul_inv :
      PowerSeries.invOfUnit (1 - PowerSeries.C (p * q * y) * PowerSeries.X) 1 *
        PowerSeries.invOfUnit
          ((1 - PowerSeries.C (p * q ^ (m + 1)) * PowerSeries.X) *
            ∏ j ∈ Finset.Icc 2 m, (1 - PowerSeries.C (p * q ^ j * y) * PowerSeries.X)) 1 =
        PowerSeries.invOfUnit
          ((1 - PowerSeries.C (p * q ^ (m + 1)) * PowerSeries.X) *
            ∏ j ∈ Finset.Icc 1 m, (1 - PowerSeries.C (p * q ^ j * y) * PowerSeries.X)) 1 := by
    rw [← invOfUnit_mul_eq (by simp) h2, hprod_split]; congr 1; ring
  have hpow :
      PowerSeries.C q * PowerSeries.X ^ 2 *
          (PowerSeries.C (q ^ (m ^ 2 + 2 * m)) * PowerSeries.X ^ (2 * m)) =
        PowerSeries.C (q ^ ((m + 1) ^ 2)) * PowerSeries.X ^ (2 * (m + 1)) := by
    calc
      PowerSeries.C q * PowerSeries.X ^ 2 *
          (PowerSeries.C (q ^ (m ^ 2 + 2 * m)) * PowerSeries.X ^ (2 * m))
        = (PowerSeries.C q * PowerSeries.C (q ^ (m ^ 2 + 2 * m))) *
            (PowerSeries.X ^ 2 * PowerSeries.X ^ (2 * m)) := by ring
      _ = PowerSeries.C (q ^ ((m + 1) ^ 2)) * PowerSeries.X ^ (2 * (m + 1)) := by
        rw [← map_mul, ← pow_succ', ← pow_add, show m ^ 2 + 2 * m + 1 = (m + 1) ^ 2 by ring,
          show 2 + 2 * m = 2 * (m + 1) by ring]
  calc
    PowerSeries.C q * PowerSeries.X ^ 2 *
        PowerSeries.invOfUnit (1 - PowerSeries.C (p * q * y) * PowerSeries.X) 1 *
        (PowerSeries.C (q ^ (m ^ 2 + 2 * m)) * PowerSeries.X ^ (2 * m) *
          PowerSeries.invOfUnit
            ((1 - PowerSeries.C (p * q ^ (m + 1)) * PowerSeries.X) *
              ∏ j ∈ Finset.Icc 2 m, (1 - PowerSeries.C (p * q ^ j * y) * PowerSeries.X)) 1)
      = (PowerSeries.C q * PowerSeries.X ^ 2 *
          (PowerSeries.C (q ^ (m ^ 2 + 2 * m)) * PowerSeries.X ^ (2 * m))) *
          (PowerSeries.invOfUnit (1 - PowerSeries.C (p * q * y) * PowerSeries.X) 1 *
            PowerSeries.invOfUnit
              ((1 - PowerSeries.C (p * q ^ (m + 1)) * PowerSeries.X) *
                ∏ j ∈ Finset.Icc 2 m,
                  (1 - PowerSeries.C (p * q ^ j * y) * PowerSeries.X)) 1) := by ring
    _ = jointGenTermLastTwo y p q (m + 1) := by
      rw [hpow, hmul_inv, jointGenTermLastTwo, Nat.add_sub_cancel]

private lemma X_pow_dvd_iterStepOp {R : Type*} [CommRing R] (y p q : R) {k : ℕ}
    {g : PowerSeries R} (hg : PowerSeries.X ^ k ∣ g) :
    PowerSeries.X ^ (k + 2) ∣ iterStepOp y p q g := by
  have hresc : PowerSeries.X ^ k ∣ PowerSeries.rescale q g := by
    rw [PowerSeries.X_pow_dvd_iff] at hg ⊢
    intro d hd; rw [PowerSeries.coeff_rescale, hg d hd, mul_zero]
  obtain ⟨u, hu⟩ := hresc; rw [iterStepOp, hu, pow_add]
  exact ⟨PowerSeries.C q * PowerSeries.invOfUnit _ 1 * u, by ring⟩

private lemma jointGenSeriesLastTwo_eq_sum_add_rem {R : Type*} [CommRing R] (y p q : R) (K : ℕ) :
    ∃ rem : PowerSeries R,
      PowerSeries.X ^ (2 * (K + 1)) ∣ rem ∧
        jointGenSeriesLastTwo y p q =
          (∑ m ∈ Finset.Icc 1 K, jointGenTermLastTwo y p q m) + rem := by
  induction K with
  | zero =>
    refine ⟨jointGenSeriesLastTwo y p q, PowerSeries.X_pow_dvd_iff.mpr fun d hd ↦ ?_, by simp⟩
    rcases d with _ | _ | d
    · simp
    · simp
    · omega
  | succ K ih =>
    obtain ⟨rem, hrem_dvd, hrem_eq⟩ := ih
    have hbase : jointGenTermLastTwo y p q 1 =
        PowerSeries.C q * PowerSeries.X ^ 2 *
          PowerSeries.invOfUnit (1 - PowerSeries.C (p * q) * PowerSeries.X) 1 := by
      simp [jointGenTermLastTwo]
    have hf2 : jointGenSeriesLastTwo y p q =
        jointGenTermLastTwo y p q 1 + iterStepOp y p q (jointGenSeriesLastTwo y p q) := by
      rw [hbase, iterStepOp]; exact jointGenSeriesLastTwo_eq y p q
    have hsum_op :
        iterStepOp y p q (∑ m ∈ Finset.Icc 1 K, jointGenTermLastTwo y p q m) =
          ∑ m ∈ Finset.Icc 2 (K + 1), jointGenTermLastTwo y p q m := by
      have hmap : ∀ s : Finset ℕ,
          iterStepOp y p q (∑ m ∈ s, jointGenTermLastTwo y p q m) =
            ∑ m ∈ s, iterStepOp y p q (jointGenTermLastTwo y p q m) := fun s ↦ by
        induction s using Finset.cons_induction with
        | empty => simp [iterStepOp]
        | cons a s _ ihs => rw [Finset.sum_cons, Finset.sum_cons, iterStepOp_add, ihs]
      rw [hmap]
      refine Finset.sum_bij (fun m _ ↦ m + 1)
        (fun m hm ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_Icc.mp hm; omega,
          by have := Finset.mem_Icc.mp hm; omega⟩)
        (fun _ _ _ _ h ↦ Nat.add_right_cancel h)
        (fun m hm ↦ ⟨m - 1, Finset.mem_Icc.mpr ⟨by have := Finset.mem_Icc.mp hm; omega,
          by have := Finset.mem_Icc.mp hm; omega⟩, by have := Finset.mem_Icc.mp hm; omega⟩)
        fun m hm ↦ iterStepOp_jointGenTermLastTwo y p q (Finset.mem_Icc.mp hm).1
    have hI : Finset.Icc 1 (K + 1) = insert 1 (Finset.Icc 2 (K + 1)) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    refine ⟨iterStepOp y p q rem, ?_, ?_⟩
    · rw [show 2 * (K + 1 + 1) = 2 * (K + 1) + 2 by ring]
      exact X_pow_dvd_iterStepOp _ _ _ hrem_dvd
    · conv_lhs => rw [hf2, hrem_eq]
      rw [iterStepOp_add, hsum_op, hI, Finset.sum_insert (by simp), add_assoc]

/-- Exact finite coefficient expansion of `jointGenSeries y p q` at degree `d` over any
commutative ring `R`. -/
theorem coeff_jointGenSeries_eq_sum {R : Type*} [CommRing R] (y p q : R) (d : ℕ) :
    PowerSeries.coeff d (jointGenSeries y p q) =
      PowerSeries.coeff d (PowerSeries.invOfUnit (1 - PowerSeries.C p * PowerSeries.X) 1) +
        ∑ m ∈ Finset.Icc 1 (d / 2), PowerSeries.coeff d (jointGenTerm y p q m) := by
  obtain ⟨rem, hrem_dvd, hrem_eq⟩ := jointGenSeriesLastTwo_eq_sum_add_rem y p q (d / 2)
  have hrem_coeff :
      PowerSeries.coeff d
        (rem * PowerSeries.invOfUnit (1 - PowerSeries.C p * PowerSeries.X) 1) = 0 :=
    (PowerSeries.X_pow_dvd_iff.mp (dvd_mul_of_dvd_left hrem_dvd _)) d (by omega)
  rw [jointGenSeries_eq_one_add_lastTwo_mul y p q, hrem_eq, add_mul, one_mul, add_mul,
    Finset.sum_mul]
  simp_rw [← jointGenTerm_eq_lastTwo_mul]
  rw [map_add, map_add, map_sum, hrem_coeff, add_zero]

/-- In the product topology `PowerSeries.WithPiTopology`, the series `jointGenTerm y p q m` over
`1 ≤ m` has sum `jointGenSeries y p q - (1 - p X)⁻¹` over any commutative ring `R` equipped with a
topology. -/
theorem hasSum_jointGenTerm {R : Type*} [CommRing R] [TopologicalSpace R] (y p q : R) :
    HasSum (fun m : {m : ℕ // 1 ≤ m} ↦ jointGenTerm y p q m.1)
      (jointGenSeries y p q - PowerSeries.invOfUnit (1 - PowerSeries.C p * PowerSeries.X) 1) := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]; intro d
  let S : Finset {m : ℕ // 1 ≤ m} := (Finset.Icc 1 (d / 2)).subtype (fun m ↦ 1 ≤ m)
  have hzero : ∀ m ∉ S, PowerSeries.coeff d (jointGenTerm y p q m.1) = 0 := fun m hm ↦ by
    have hgt : d / 2 < m.1 := by
      by_contra hle
      exact hm (Finset.mem_subtype.mpr (Finset.mem_Icc.mpr ⟨m.2, Nat.not_lt.mp hle⟩))
    exact (PowerSeries.X_pow_dvd_iff.mp (X_pow_two_mul_dvd_jointGenTerm y p q m.1)) d (by omega)
  have hsum : (∑ m ∈ S, PowerSeries.coeff d (jointGenTerm y p q m.1)) =
      PowerSeries.coeff d
        (jointGenSeries y p q -
          PowerSeries.invOfUnit (1 - PowerSeries.C p * PowerSeries.X) 1) := by
    change (∑ m ∈ (Finset.Icc 1 (d / 2)).subtype (fun m ↦ 1 ≤ m),
        PowerSeries.coeff d (jointGenTerm y p q m.1)) = _
    rw [Finset.sum_subtype_of_mem (fun m ↦ PowerSeries.coeff d (jointGenTerm y p q m))
      (fun m hm ↦ (Finset.mem_Icc.mp hm).1), map_sub, coeff_jointGenSeries_eq_sum,
      add_sub_cancel_left]
  rw [← hsum]; exact hasSum_sum_of_ne_finset_zero hzero

/-- Infinite Lambert-type series identity for $F(x, y; p, q)$ in `PowerSeries.WithPiTopology` over
any Hausdorff topological commutative ring `R`:
$F(x, y; p, q) = (1 - p x)^{-1} + \sum_{m \ge 1} \mathrm{jointGenTerm}(y, p, q, m)$. -/
theorem jointGenSeries_eq_tsum {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    (y p q : R) :
    jointGenSeries y p q =
      PowerSeries.invOfUnit (1 - PowerSeries.C p * PowerSeries.X) 1 +
        ∑' m : {m : ℕ // 1 ≤ m}, jointGenTerm y p q m.1 := by
  rw [(hasSum_jointGenTerm y p q).tsum_eq, add_sub_cancel]

/-! ### Rational specialization at $q = 1$ -/

/-- Closed rational form for $F(x, y; p, 1)$ over any commutative ring `R`:
$(1 - p(1+y)x + p^2 y x^2 + p(1-y)x^3) ((1 - p x)^2 (1 - p y x - x^2))^{-1}$. -/
theorem jointGenSeries_one_eq {R : Type*} [CommRing R] (y p : R) :
    jointGenSeries y p 1 =
      (1 - PowerSeries.C (p * (1 + y)) * PowerSeries.X +
          PowerSeries.C (p ^ 2 * y) * PowerSeries.X ^ 2 +
          PowerSeries.C (p * (1 - y)) * PowerSeries.X ^ 3) *
        PowerSeries.invOfUnit
          ((1 - PowerSeries.C p * PowerSeries.X) ^ 2 *
            (1 - PowerSeries.C (p * y) * PowerSeries.X - PowerSeries.X ^ 2)) 1 := by
  refine eq_mul_invOfUnit_of_mul_eq (by simp) ?_
  have hf1 : jointGenSeries y p 1 * (1 - PowerSeries.C p * PowerSeries.X) =
      1 + jointGenSeriesLastTwo y p 1 := by
    rw [jointGenSeries_eq_one_add_lastTwo_mul y p 1, mul_assoc,
      PowerSeries.invOfUnit_mul _ 1 (by simp), mul_one]
  have hf2_raw := jointGenSeriesLastTwo_eq y p 1
  simp only [map_one, mul_one, one_mul, PowerSeries.rescale_one, RingHom.id_apply] at hf2_raw
  have hf2 : jointGenSeriesLastTwo y p 1 * (1 - PowerSeries.C p * PowerSeries.X) *
        (1 - PowerSeries.C (p * y) * PowerSeries.X - PowerSeries.X ^ 2) =
      PowerSeries.X ^ 2 * (1 - PowerSeries.C (p * y) * PowerSeries.X) := by
    have hmul := congrArg
      (fun s ↦ s * (1 - PowerSeries.C p * PowerSeries.X) *
        (1 - PowerSeries.C (p * y) * PowerSeries.X)) hf2_raw
    have ht1 : PowerSeries.X ^ 2 *
        PowerSeries.invOfUnit (1 - PowerSeries.C p * PowerSeries.X) 1 *
        (1 - PowerSeries.C p * PowerSeries.X) *
        (1 - PowerSeries.C (p * y) * PowerSeries.X) =
        PowerSeries.X ^ 2 * (1 - PowerSeries.C (p * y) * PowerSeries.X) := by
      rw [mul_assoc (PowerSeries.X ^ 2), PowerSeries.invOfUnit_mul _ 1 (by simp), mul_one]
    have ht2 : PowerSeries.X ^ 2 *
        PowerSeries.invOfUnit (1 - PowerSeries.C (p * y) * PowerSeries.X) 1 *
        jointGenSeriesLastTwo y p 1 *
        (1 - PowerSeries.C p * PowerSeries.X) *
        (1 - PowerSeries.C (p * y) * PowerSeries.X) =
        jointGenSeriesLastTwo y p 1 * (1 - PowerSeries.C p * PowerSeries.X) *
          PowerSeries.X ^ 2 := by
      calc
        PowerSeries.X ^ 2 *
            PowerSeries.invOfUnit (1 - PowerSeries.C (p * y) * PowerSeries.X) 1 *
            jointGenSeriesLastTwo y p 1 *
            (1 - PowerSeries.C p * PowerSeries.X) *
            (1 - PowerSeries.C (p * y) * PowerSeries.X)
          = jointGenSeriesLastTwo y p 1 * (1 - PowerSeries.C p * PowerSeries.X) *
              PowerSeries.X ^ 2 *
              (PowerSeries.invOfUnit (1 - PowerSeries.C (p * y) * PowerSeries.X) 1 *
                (1 - PowerSeries.C (p * y) * PowerSeries.X)) := by ring
        _ = jointGenSeriesLastTwo y p 1 * (1 - PowerSeries.C p * PowerSeries.X) *
              PowerSeries.X ^ 2 := by
          rw [PowerSeries.invOfUnit_mul _ 1 (by simp), mul_one]
    rw [add_mul, add_mul, ht1, ht2] at hmul
    rw [mul_sub, hmul, add_sub_cancel_right]
  calc
    jointGenSeries y p 1 *
        ((1 - PowerSeries.C p * PowerSeries.X) ^ 2 *
          (1 - PowerSeries.C (p * y) * PowerSeries.X - PowerSeries.X ^ 2))
      = (jointGenSeries y p 1 * (1 - PowerSeries.C p * PowerSeries.X)) *
          (1 - PowerSeries.C p * PowerSeries.X) *
          (1 - PowerSeries.C (p * y) * PowerSeries.X - PowerSeries.X ^ 2) := by ring
    _ = (1 - PowerSeries.C p * PowerSeries.X) *
          (1 - PowerSeries.C (p * y) * PowerSeries.X - PowerSeries.X ^ 2) +
        jointGenSeriesLastTwo y p 1 * (1 - PowerSeries.C p * PowerSeries.X) *
          (1 - PowerSeries.C (p * y) * PowerSeries.X - PowerSeries.X ^ 2) := by
      rw [hf1]; ring
    _ = (1 - PowerSeries.C p * PowerSeries.X) *
          (1 - PowerSeries.C (p * y) * PowerSeries.X - PowerSeries.X ^ 2) +
        PowerSeries.X ^ 2 * (1 - PowerSeries.C (p * y) * PowerSeries.X) := by rw [hf2]
    _ = 1 - PowerSeries.C (p * (1 + y)) * PowerSeries.X +
          PowerSeries.C (p ^ 2 * y) * PowerSeries.X ^ 2 +
          PowerSeries.C (p * (1 - y)) * PowerSeries.X ^ 3 := by
      simp only [mul_add, mul_sub, mul_one, map_add, map_sub, map_mul, map_pow]; ring

end Papers.arxiv_2501_09931
