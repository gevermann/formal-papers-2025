module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George E. Andrews, Aritram Dhar, "On
   Glaisher's Partition Theorem", arXiv:2512.12346, https://arxiv.org/abs/2512.12346. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_12346.ErrorSeries

import TauCeti.RingTheory.PowerSeries.PiTopology

/-!
# Section 3: Mod-3 Error Series Identity and Corollary 1.6

This module formalizes Section 3, Theorem 1.5, and
Corollary 1.6 in $\mathbb{C}\llbracket X \rrbracket$ from
George E. Andrews and Aritram Dhar, *On Glaisher's Partition Theorem* (`arXiv:2512.12346v3`,
2026):

* Formal power series proofs of eqs. `(3.1)`, `(3.2)`, the quadratic-factor expansion, and
  Theorem 1.5: $\varepsilon_3(X) = 2 - X - 2 X^2 + \sum_{n=2}^{\infty} (-1)^n \chi_3(n - 1)
  X^{\binom{n+1}{2} + 1}$.
* Exact coefficient characterization of $E_3(n)$ and Corollary 1.6, including its sharp `↔`
  criterion and the infinitude of exceptions
  $n = \binom{k+1}{2} + 1$.

## Main declarations

* `errorPowerSeries_three_eq_omega`, `errorPowerSeries_three_eq_double_sum`,
  `errorPowerSeries_three_eq_tsum_quad`.
* `errorPowerSeries_three`, `errorPowerSeries_three_nat_shift`,
  `errorPowerSeries_three_eq_two_add_tsum`.
* `glaisherE_three_zero`, `glaisherE_three_one`, `glaisherE_three_two`,
  `glaisherE_three_choose_add_one`, `glaisherE_three_eq_zero_of_ne_choose_add_one`,
  `glaisherE_three_eq_zero_iff`.
* `three_mul_glaisherC_three_eq_glaisherD_three`, `glaisherC_three_eq_div_glaisherD_three`,
  `glaisherC_three_eq_div_iff`, `glaisherC_three_three_eq_div`, `infinite_glaisherC_three_ne_div`.

## Formalization notes

None beyond the Section-2-faithful base-$q^m$ Case-1 repair of eq. `(1.7)` inherited from
`ErrorSeries.lean`. See `Papers/arxiv_2512_12346/README.md`.
-/

public section

namespace Papers.arxiv_2512_12346

open Finset Filter
open scoped PowerSeries PowerSeries.WithPiTopology Topology

/-! ### 1. Section 3 formal power series identities and Theorem 1.5 in `ℂ⟦X⟧` -/

private def addTwoSubtypeEquiv : ℕ ≃ {n : ℕ // 2 ≤ n} where
  toFun k := ⟨k + 2, by omega⟩
  invFun n := (n : ℕ) - 2
  left_inv k := by simp
  right_inv n := Subtype.ext (Nat.sub_add_cancel n.2)

private theorem choose_succ_two_add_mul (k : ℕ) : (k + 1).choose 2 = k.choose 2 + k := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

private theorem two_mul_choose_succ_two (k : ℕ) : 2 * (k + 1).choose 2 = (k + 1) * k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [choose_succ_two_add_mul, mul_add, ih]; ring

private theorem le_choose_succ_two (k : ℕ) : k ≤ (k + 1).choose 2 := by
  rw [choose_succ_two_add_mul]; omega

private theorem zeta_three_sq_eq_omega_inv : zeta 3 ^ 2 = omega⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [omega_def, ← pow_succ', zeta_pow_self (by omega)]

private theorem chi_three_neg_one : chi 3 (-1) = -1 := by
  rw [chi_eq_ite (by omega) (-1)]
  have hndvd : ¬ (3 : ℤ) ∣ (-1 : ℤ) := by omega
  simp [hndvd]

private theorem chi_three_zero : chi 3 0 = 2 := by rw [chi_eq_ite (by omega) 0]; norm_num

private theorem chi_three_one : chi 3 1 = -1 := by
  rw [chi_eq_ite (by omega) 1]
  have hndvd : ¬ (3 : ℤ) ∣ 1 := by omega
  simp [hndvd]

private theorem chi_three_ne_zero (m : ℤ) : chi 3 m ≠ 0 := by
  rw [chi_eq_ite (by omega) m]; split_ifs <;> norm_num

/-- **Section 3 eq. `(3.1)`** in `ℂ⟦X⟧`:
$$\varepsilon_3(X) = (X; X)_\infty \sum_{j=0}^{\infty} \frac{X^{3 j}}{(X; X)_j}
\left((\omega X^{j+1}; X)_\infty + (\omega^{-1} X^{j+1}; X)_\infty\right).$$ -/
theorem errorPowerSeries_three_eq_omega :
    errorPowerSeries 3 =
      qPochhammerInfPS (1 : ℂ) 1 1 *
        ∑' j : ℕ, (PowerSeries.X : ℂ⟦X⟧) ^ (3 * j) *
          PowerSeries.invOfUnit
            (TauCeti.qPochhammer (PowerSeries.X : ℂ⟦X⟧) PowerSeries.X j) 1 *
          (qPochhammerInfPS omega (j + 1) 1 + qPochhammerInfPS omega⁻¹ (j + 1) 1) := by
  have hS : HasSum (fun j : ℕ ↦ (PowerSeries.X : ℂ⟦X⟧) ^ (3 * j) *
      PowerSeries.invOfUnit (TauCeti.qPochhammer (PowerSeries.X : ℂ⟦X⟧) PowerSeries.X j) 1 *
      (qPochhammerInfPS omega (j + 1) 1 + qPochhammerInfPS omega⁻¹ (j + 1) 1)) _ :=
    (hasSum_of_X_pow_dvd (m := 3) (by omega) _
      fun _ ↦ dvd_mul_of_dvd_left (dvd_mul_right _ _) _).summable.hasSum
  rw [errorPowerSeries_def, mul_tsum_of_hasSum _ hS]
  refine tsum_congr fun j ↦ ?_
  have hcyc := prod_qPochhammerInfPS_zeta (m := 3) (by omega) (Nat.succ_pos j)
  rw [show Finset.range 3 = insert 0 (Finset.Icc 1 2) by decide,
    Finset.prod_insert (by decide), show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide,
    Finset.prod_pair (by decide), pow_zero, pow_one, zeta_three_sq_eq_omega_inv,
    ← omega_def] at hcyc
  have hsum_inv : ∑ r ∈ Finset.Icc 1 (3 - 1),
      PowerSeries.invOfUnit (qPochhammerInfPS (zeta 3 ^ r) (j + 1) 1) 1 =
      PowerSeries.invOfUnit (qPochhammerInfPS omega (j + 1) 1) 1 +
        PowerSeries.invOfUnit (qPochhammerInfPS omega⁻¹ (j + 1) 1) 1 := by
    rw [show Finset.Icc 1 (3 - 1) = ({1, 2} : Finset ℕ) by decide,
      Finset.sum_pair (by decide), pow_one, zeta_three_sq_eq_omega_inv, ← omega_def]
  have hinv1 : qPochhammerInfPS omega (j + 1) 1 *
      PowerSeries.invOfUnit (qPochhammerInfPS omega (j + 1) 1) 1 = 1 :=
    PowerSeries.mul_invOfUnit _ 1 (by simp)
  have hinv2 : qPochhammerInfPS omega⁻¹ (j + 1) 1 *
      PowerSeries.invOfUnit (qPochhammerInfPS omega⁻¹ (j + 1) 1) 1 = 1 :=
    PowerSeries.mul_invOfUnit _ 1 (by simp)
  have hpref := qPochhammer_mul_qPochhammerInfPS (1 : ℂ) le_rfl le_rfl j
  simp only [map_one, one_mul, pow_one] at hpref
  have hinvj := PowerSeries.mul_invOfUnit
    (TauCeti.qPochhammer (PowerSeries.X : ℂ⟦X⟧) PowerSeries.X j) 1
    (by simpa [pow_one] using constantCoeff_qPochhammer_X_pow (R := ℂ) le_rfl j)
  have hq : qPochhammerInfPS (1 : ℂ) 1 1 *
      PowerSeries.invOfUnit (TauCeti.qPochhammer (PowerSeries.X : ℂ⟦X⟧) PowerSeries.X j) 1 =
      qPochhammerInfPS (1 : ℂ) (j + 1) 1 := by
    rw [← hpref, show 1 + j = j + 1 by omega]
    linear_combination qPochhammerInfPS (1 : ℂ) (j + 1) 1 * hinvj
  rw [← hcyc, hsum_inv, mul_add]
  have ht1 : qPochhammerInfPS (1 : ℂ) (j + 1) 1 *
      (qPochhammerInfPS omega (j + 1) 1 * qPochhammerInfPS omega⁻¹ (j + 1) 1) *
      PowerSeries.invOfUnit (qPochhammerInfPS omega (j + 1) 1) 1 =
      qPochhammerInfPS (1 : ℂ) (j + 1) 1 * qPochhammerInfPS omega⁻¹ (j + 1) 1 := by
    calc _ = qPochhammerInfPS (1 : ℂ) (j + 1) 1 * qPochhammerInfPS omega⁻¹ (j + 1) 1 *
          (qPochhammerInfPS omega (j + 1) 1 *
            PowerSeries.invOfUnit (qPochhammerInfPS omega (j + 1) 1) 1) := by ring
      _ = _ := by rw [hinv1, mul_one]
  have ht2 : qPochhammerInfPS (1 : ℂ) (j + 1) 1 *
      (qPochhammerInfPS omega (j + 1) 1 * qPochhammerInfPS omega⁻¹ (j + 1) 1) *
      PowerSeries.invOfUnit (qPochhammerInfPS omega⁻¹ (j + 1) 1) 1 =
      qPochhammerInfPS (1 : ℂ) (j + 1) 1 * qPochhammerInfPS omega (j + 1) 1 := by
    calc _ = qPochhammerInfPS (1 : ℂ) (j + 1) 1 * qPochhammerInfPS omega (j + 1) 1 *
          (qPochhammerInfPS omega⁻¹ (j + 1) 1 *
            PowerSeries.invOfUnit (qPochhammerInfPS omega⁻¹ (j + 1) 1) 1) := by ring
      _ = _ := by rw [hinv2, mul_one]
  simp_rw [mul_assoc ((PowerSeries.X : ℂ⟦X⟧) ^ (3 * j))]
  rw [ht1, ht2, ← hq]
  ring

/-- **Section 3 eq. `(3.2)`** in `ℂ⟦X⟧`:
$$\varepsilon_3(X) = (X; X)_\infty \sum_{j=0}^{\infty} \frac{X^{3 j}}{(X; X)_j}
\sum_{n=0}^{\infty} \frac{(-1)^n \chi_3(n) X^{\binom{n+1}{2} + j n}}{(X; X)_n}.$$ -/
theorem errorPowerSeries_three_eq_double_sum :
    errorPowerSeries 3 =
      qPochhammerInfPS (1 : ℂ) 1 1 *
        ∑' j : ℕ, (PowerSeries.X : ℂ⟦X⟧) ^ (3 * j) *
          PowerSeries.invOfUnit
            (TauCeti.qPochhammer (PowerSeries.X : ℂ⟦X⟧) PowerSeries.X j) 1 *
          ∑' n : ℕ, (-1 : ℂ⟦X⟧) ^ n * PowerSeries.C (chi 3 n) *
            (PowerSeries.X : ℂ⟦X⟧) ^ ((n + 1).choose 2 + j * n) *
            PowerSeries.invOfUnit
              (TauCeti.qPochhammer (PowerSeries.X : ℂ⟦X⟧) PowerSeries.X n) 1 := by
  rw [errorPowerSeries_three_eq_omega]; congr 1; refine tsum_congr fun j ↦ ?_; congr 1
  have h1 := hasSum_euler_prod_terms (R := ℂ) omega (s := j + 1) (step := 1) (Nat.succ_pos j)
  have h2 := hasSum_euler_prod_terms (R := ℂ) omega⁻¹ (s := j + 1) (step := 1) (Nat.succ_pos j)
  rw [← euler_qPochhammerInfPS omega (Nat.succ_pos j) le_rfl,
    ← euler_qPochhammerInfPS omega⁻¹ (Nat.succ_pos j) le_rfl, ← (h1.add h2).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  simp only [pow_one]
  have hom : (PowerSeries.C omega * (PowerSeries.X : ℂ⟦X⟧) ^ (j + 1)) ^ n +
      (PowerSeries.C omega⁻¹ * (PowerSeries.X : ℂ⟦X⟧) ^ (j + 1)) ^ n =
      PowerSeries.C (chi 3 n) * (PowerSeries.X : ℂ⟦X⟧) ^ ((j + 1) * n) := by
    rw [mul_pow, mul_pow, ← add_mul, ← map_pow, ← map_pow, ← map_add, chi_three_eq_omega_add,
      zpow_natCast, zpow_neg, zpow_natCast, inv_pow, ← pow_mul]
  calc _ = (-1 : ℂ⟦X⟧) ^ n * (PowerSeries.X : ℂ⟦X⟧) ^ (n.choose 2) *
          ((PowerSeries.C omega * (PowerSeries.X : ℂ⟦X⟧) ^ (j + 1)) ^ n +
            (PowerSeries.C omega⁻¹ * (PowerSeries.X : ℂ⟦X⟧) ^ (j + 1)) ^ n) *
          PowerSeries.invOfUnit
            (TauCeti.qPochhammer (PowerSeries.X : ℂ⟦X⟧) PowerSeries.X n) 1 := by ring
    _ = (-1 : ℂ⟦X⟧) ^ n * PowerSeries.C (chi 3 n) *
          ((PowerSeries.X : ℂ⟦X⟧) ^ (n.choose 2) * (PowerSeries.X : ℂ⟦X⟧) ^ ((j + 1) * n)) *
          PowerSeries.invOfUnit
            (TauCeti.qPochhammer (PowerSeries.X : ℂ⟦X⟧) PowerSeries.X n) 1 := by rw [hom]; ring
    _ = _ := by
        rw [← pow_add, choose_succ_two_add_mul,
          show n.choose 2 + (j + 1) * n = n.choose 2 + n + j * n by ring]

/-- **Section 3 quadratic-factor expansion** in `ℂ⟦X⟧`:
$$\varepsilon_3(X) = \sum_{n=0}^{\infty} (-1)^n \chi_3(n) X^{\binom{n+1}{2}}
(1 - X^{n+1})(1 - X^{n+2}).$$ -/
theorem errorPowerSeries_three_eq_tsum_quad :
    errorPowerSeries 3 =
      ∑' n : ℕ, (-1 : ℂ⟦X⟧) ^ n * PowerSeries.C (chi 3 n) *
        (PowerSeries.X : ℂ⟦X⟧) ^ ((n + 1).choose 2) *
        (1 - (PowerSeries.X : ℂ⟦X⟧) ^ (n + 1)) *
        (1 - (PowerSeries.X : ℂ⟦X⟧) ^ (n + 2)) := by
  let invX : ℕ → ℂ⟦X⟧ := fun n ↦
    PowerSeries.invOfUnit (TauCeti.qPochhammer (PowerSeries.X : ℂ⟦X⟧) PowerSeries.X n) 1
  let T : ℕ → ℕ → ℂ⟦X⟧ := fun j n ↦
    (-1 : ℂ⟦X⟧) ^ n * PowerSeries.C (chi 3 n) *
      (PowerSeries.X : ℂ⟦X⟧) ^ (3 * j + (n + 1).choose 2 + j * n) * invX j * invX n
  have hdvd_j : ∀ j n, (PowerSeries.X : ℂ⟦X⟧) ^ (1 * j) ∣ T j n := fun j n ↦
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (pow_dvd_pow _ (by omega)) _) _) _
  have hdvd_n : ∀ j n, (PowerSeries.X : ℂ⟦X⟧) ^ (1 * n) ∣ T j n := fun j n ↦
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (pow_dvd_pow _ (by have := le_choose_succ_two n; omega)) _) _) _
  have hcomm :
      (∑' j : ℕ, (PowerSeries.X : ℂ⟦X⟧) ^ (3 * j) * invX j *
        ∑' n : ℕ, (-1 : ℂ⟦X⟧) ^ n * PowerSeries.C (chi 3 n) *
          (PowerSeries.X : ℂ⟦X⟧) ^ ((n + 1).choose 2 + j * n) * invX n) =
      ∑' n : ℕ, (-1 : ℂ⟦X⟧) ^ n * PowerSeries.C (chi 3 n) *
        (PowerSeries.X : ℂ⟦X⟧) ^ ((n + 1).choose 2) * invX n *
        PowerSeries.invOfUnit (qPochhammerInfPS (1 : ℂ) (n + 3) 1) 1 := by
    have hL_row : ∀ j : ℕ, (PowerSeries.X : ℂ⟦X⟧) ^ (3 * j) * invX j *
        (∑' n : ℕ, (-1 : ℂ⟦X⟧) ^ n * PowerSeries.C (chi 3 n) *
          (PowerSeries.X : ℂ⟦X⟧) ^ ((n + 1).choose 2 + j * n) * invX n) =
        ∑' n : ℕ, T j n := fun j ↦ by
      have hS := (hasSum_of_X_pow_dvd (m := 1) le_rfl (fun n : ℕ ↦ (-1 : ℂ⟦X⟧) ^ n *
          PowerSeries.C (chi 3 n) * (PowerSeries.X : ℂ⟦X⟧) ^ ((n + 1).choose 2 + j * n) * invX n)
        fun n ↦ dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
          (pow_dvd_pow _ (by have := le_choose_succ_two n; omega)) _) _).summable.hasSum
      rw [mul_tsum_of_hasSum _ hS]
      refine tsum_congr fun n ↦ ?_
      dsimp only [T]
      rw [show 3 * j + (n + 1).choose 2 + j * n = 3 * j + ((n + 1).choose 2 + j * n) by omega,
        pow_add]
      ring
    have hR_col : ∀ n : ℕ, (-1 : ℂ⟦X⟧) ^ n * PowerSeries.C (chi 3 n) *
        (PowerSeries.X : ℂ⟦X⟧) ^ ((n + 1).choose 2) * invX n *
        PowerSeries.invOfUnit (qPochhammerInfPS (1 : ℂ) (n + 3) 1) 1 =
        ∑' j : ℕ, T j n := fun n ↦ by
      rw [invOfUnit_qPochhammerInfPS_eq (1 : ℂ) (by omega : 1 ≤ n + 3) le_rfl,
        mul_tsum_of_hasSum _ (hasSum_euler_inv_terms (1 : ℂ) (by omega : 1 ≤ n + 3))]
      refine tsum_congr fun j ↦ ?_
      dsimp only [T, invX]; simp only [map_one, one_mul, pow_one, ← pow_mul]
      calc (-1 : ℂ⟦X⟧) ^ n * PowerSeries.C (chi 3 n) *
              (PowerSeries.X : ℂ⟦X⟧) ^ ((n + 1).choose 2) *
              PowerSeries.invOfUnit (TauCeti.qPochhammer (PowerSeries.X : ℂ⟦X⟧) PowerSeries.X n) 1 *
              ((PowerSeries.X : ℂ⟦X⟧) ^ ((n + 3) * j) *
                PowerSeries.invOfUnit
                  (TauCeti.qPochhammer (PowerSeries.X : ℂ⟦X⟧) PowerSeries.X j) 1)
          = (-1 : ℂ⟦X⟧) ^ n * PowerSeries.C (chi 3 n) *
              ((PowerSeries.X : ℂ⟦X⟧) ^ ((n + 1).choose 2) *
                (PowerSeries.X : ℂ⟦X⟧) ^ ((n + 3) * j)) *
              PowerSeries.invOfUnit
                (TauCeti.qPochhammer (PowerSeries.X : ℂ⟦X⟧) PowerSeries.X j) 1 *
              PowerSeries.invOfUnit
                (TauCeti.qPochhammer (PowerSeries.X : ℂ⟦X⟧) PowerSeries.X n) 1 := by ring
        _ = _ := by
            rw [← pow_add, show (n + 1).choose 2 + (n + 3) * j =
              3 * j + (n + 1).choose 2 + j * n by ring]
    ext d
    have hL : PowerSeries.coeff d
        (∑' j : ℕ, (PowerSeries.X : ℂ⟦X⟧) ^ (3 * j) * invX j *
          ∑' n : ℕ, (-1 : ℂ⟦X⟧) ^ n * PowerSeries.C (chi 3 n) *
            (PowerSeries.X : ℂ⟦X⟧) ^ ((n + 1).choose 2 + j * n) * invX n) =
        ∑ j ∈ Finset.range (d + 1), ∑ n ∈ Finset.range (d + 1), PowerSeries.coeff d (T j n) := by
      rw [coeff_tsum_of_X_pow_dvd le_rfl _ (fun j ↦
          dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _) _) d, Nat.div_one]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hL_row j, coeff_tsum_of_X_pow_dvd le_rfl (T j) (hdvd_n j) d, Nat.div_one]
    have hR : PowerSeries.coeff d
        (∑' n : ℕ, (-1 : ℂ⟦X⟧) ^ n * PowerSeries.C (chi 3 n) *
          (PowerSeries.X : ℂ⟦X⟧) ^ ((n + 1).choose 2) * invX n *
          PowerSeries.invOfUnit (qPochhammerInfPS (1 : ℂ) (n + 3) 1) 1) =
        ∑ n ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1), PowerSeries.coeff d (T j n) := by
      rw [coeff_tsum_of_X_pow_dvd le_rfl _ (fun n ↦
          dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
            (pow_dvd_pow _ (by simpa using le_choose_succ_two n)) _) _) _) d, Nat.div_one]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [hR_col n, coeff_tsum_of_X_pow_dvd le_rfl (fun j ↦ T j n) (fun j ↦ hdvd_j j n) d,
        Nat.div_one]
    rw [hL, hR, Finset.sum_comm]
  have hS_R : HasSum (fun n : ℕ ↦ (-1 : ℂ⟦X⟧) ^ n * PowerSeries.C (chi 3 n) *
      (PowerSeries.X : ℂ⟦X⟧) ^ ((n + 1).choose 2) * invX n *
      PowerSeries.invOfUnit (qPochhammerInfPS (1 : ℂ) (n + 3) 1) 1) _ :=
    (hasSum_of_X_pow_dvd (m := 1) le_rfl _ fun n ↦
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
        (pow_dvd_pow _ (by simpa using le_choose_succ_two n)) _) _) _).summable.hasSum
  rw [errorPowerSeries_three_eq_double_sum]
  change qPochhammerInfPS (1 : ℂ) 1 1 *
      (∑' j : ℕ, (PowerSeries.X : ℂ⟦X⟧) ^ (3 * j) * invX j *
        ∑' n : ℕ, (-1 : ℂ⟦X⟧) ^ n * PowerSeries.C (chi 3 n) *
          (PowerSeries.X : ℂ⟦X⟧) ^ ((n + 1).choose 2 + j * n) * invX n) = _
  rw [hcomm, mul_tsum_of_hasSum _ hS_R]
  refine tsum_congr fun n ↦ ?_
  have hpref := qPochhammer_mul_qPochhammerInfPS (1 : ℂ) le_rfl le_rfl n
  simp only [map_one, one_mul, pow_one, show 1 + n = n + 1 by omega] at hpref
  have hsh1 := qPochhammerInfPS_shift (1 : ℂ) (by omega : 1 ≤ n + 1) le_rfl
  have hsh2 := qPochhammerInfPS_shift (1 : ℂ) (by omega : 1 ≤ n + 2) le_rfl
  simp only [map_one, one_mul] at hsh1 hsh2
  rw [show n + 1 + 1 = n + 2 by omega] at hsh1; rw [show n + 2 + 1 = n + 3 by omega] at hsh2
  have hinv_n : TauCeti.qPochhammer (PowerSeries.X : ℂ⟦X⟧) PowerSeries.X n * invX n = 1 :=
    PowerSeries.mul_invOfUnit _ 1
      (by simpa [pow_one] using constantCoeff_qPochhammer_X_pow (R := ℂ) le_rfl n)
  have hinv_inf : qPochhammerInfPS (1 : ℂ) (n + 3) 1 *
      PowerSeries.invOfUnit (qPochhammerInfPS (1 : ℂ) (n + 3) 1) 1 = 1 :=
    PowerSeries.mul_invOfUnit _ 1 (by simp)
  have hfac : qPochhammerInfPS (1 : ℂ) 1 1 * invX n *
      PowerSeries.invOfUnit (qPochhammerInfPS (1 : ℂ) (n + 3) 1) 1 =
      (1 - (PowerSeries.X : ℂ⟦X⟧) ^ (n + 1)) * (1 - (PowerSeries.X : ℂ⟦X⟧) ^ (n + 2)) := by
    calc _ = (TauCeti.qPochhammer (PowerSeries.X : ℂ⟦X⟧) PowerSeries.X n * invX n) *
          ((1 - (PowerSeries.X : ℂ⟦X⟧) ^ (n + 1)) * (1 - (PowerSeries.X : ℂ⟦X⟧) ^ (n + 2))) *
          (qPochhammerInfPS (1 : ℂ) (n + 3) 1 *
            PowerSeries.invOfUnit (qPochhammerInfPS (1 : ℂ) (n + 3) 1) 1) := by
          rw [← hpref, hsh1, hsh2]; ring
      _ = _ := by rw [hinv_n, hinv_inf, one_mul, mul_one]
  calc _ = (-1 : ℂ⟦X⟧) ^ n * PowerSeries.C (chi 3 n) *
          (PowerSeries.X : ℂ⟦X⟧) ^ ((n + 1).choose 2) *
          (qPochhammerInfPS (1 : ℂ) 1 1 * invX n *
            PowerSeries.invOfUnit (qPochhammerInfPS (1 : ℂ) (n + 3) 1) 1) := by ring
    _ = _ := by rw [hfac]; ring

/-- **Theorem 1.5** in `ℂ⟦X⟧`:
$$\varepsilon_3(X) = 2 - X - 2 X^2 + \sum_{n=2}^{\infty} (-1)^n \chi_3(n - 1)
X^{\binom{n+1}{2} + 1}.$$ -/
theorem errorPowerSeries_three :
    errorPowerSeries 3 =
      2 - PowerSeries.X - 2 * PowerSeries.X ^ 2 +
        ∑' n : {n : ℕ // 2 ≤ n}, (-1 : ℂ⟦X⟧) ^ (n : ℕ) *
          PowerSeries.C (chi 3 (((n : ℕ) : ℤ) - 1)) *
          (PowerSeries.X : ℂ⟦X⟧) ^ (((n : ℕ) + 1).choose 2 + 1) := by
  rw [errorPowerSeries_three_eq_tsum_quad]
  let u : ℤ → ℕ → ℂ⟦X⟧ := fun s n ↦
    (-1 : ℂ⟦X⟧) ^ n * PowerSeries.C (chi 3 ((n : ℤ) - s)) *
      (PowerSeries.X : ℂ⟦X⟧) ^ ((n + 1).choose 2)
  have hSu : ∀ s : ℤ, HasSum (u s) (∑' n : ℕ, u s n) := fun s ↦
    (hasSum_of_X_pow_dvd (m := 1) le_rfl (u s) fun n ↦ by
      rw [one_mul]
      exact dvd_mul_of_dvd_right (pow_dvd_pow _ (le_choose_succ_two n)) _).summable.hasSum
  have hu0 := (hasSum_nat_add_iff' 2).mpr (hSu 0)
  have hu1 := (hasSum_nat_add_iff' 1).mpr (hSu 1)
  have hu1_2 := (hasSum_nat_add_iff' 2).mpr (hSu 1)
  have hS_part3 := (hasSum_nat_add_iff' 2).mpr (hSu 2)
  have hsplit : ∀ n : ℕ,
      (-1 : ℂ⟦X⟧) ^ n * PowerSeries.C (chi 3 n) * (PowerSeries.X : ℂ⟦X⟧) ^ ((n + 1).choose 2) *
          (1 - (PowerSeries.X : ℂ⟦X⟧) ^ (n + 1)) * (1 - (PowerSeries.X : ℂ⟦X⟧) ^ (n + 2)) =
        u 0 n + (1 + PowerSeries.X) * u 1 (n + 1) + u 2 (n + 2) := fun n ↦ by
    dsimp only [u]
    have hc1 : (n + 2).choose 2 = (n + 1).choose 2 + (n + 1) := choose_succ_two_add_mul (n + 1)
    have hc2 : (n + 3).choose 2 = (n + 1).choose 2 + ((n + 1) + (n + 2)) := by
      rw [choose_succ_two_add_mul (n + 2), hc1, add_assoc]
    have hz0 : (n : ℤ) - 0 = (n : ℤ) := sub_zero _
    have hz1 : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by omega
    have hz2 : ((n + 2 : ℕ) : ℤ) - 2 = (n : ℤ) := by omega
    rw [hz0, hz1, hz2, hc1, hc2, pow_add _ ((n + 1).choose 2) (n + 1),
      pow_add _ ((n + 1).choose 2) ((n + 1) + (n + 2)), pow_add _ (n + 1) (n + 2),
      pow_succ _ n, pow_succ' (-1 : ℂ⟦X⟧) n, pow_add (-1 : ℂ⟦X⟧) n 2]
    ring
  rw [(((hSu 0).add (hu1.mul_left (1 + PowerSeries.X))).add hS_part3 |>.congr_fun
    fun n ↦ hsplit n).tsum_eq]
  have ht0 : ∑' n : ℕ, u 0 n = (∑ i ∈ Finset.range 2, u 0 i) + ∑' k : ℕ, u 0 (k + 2) := by
    rw [hu0.tsum_eq]; ring
  have ht1 : ∑' n : ℕ, u 1 n = (∑ i ∈ Finset.range 2, u 1 i) + ∑' k : ℕ, u 1 (k + 2) := by
    rw [hu1_2.tsum_eq]; ring
  have hsum_zero : ∀ k : ℕ, u 0 (k + 2) + u 1 (k + 2) + u 2 (k + 2) = 0 := fun k ↦ by
    dsimp only [u]
    have hchi := sum_chi_eq_zero (m := 3) (by omega) ((k + 2 : ℕ) : ℤ)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero,
      Nat.cast_one, Nat.cast_ofNat] at hchi
    calc _ = (-1 : ℂ⟦X⟧) ^ (k + 2) *
            PowerSeries.C (chi 3 (((k + 2 : ℕ) : ℤ) - 0) + chi 3 (((k + 2 : ℕ) : ℤ) - 1) +
              chi 3 (((k + 2 : ℕ) : ℤ) - 2)) *
            (PowerSeries.X : ℂ⟦X⟧) ^ ((k + 2 + 1).choose 2) := by simp only [map_add]; ring
      _ = 0 := by rw [hchi, map_zero, mul_zero, zero_mul]
  have hcomb_tails : (∑' k : ℕ, u 0 (k + 2)) +
      (1 + PowerSeries.X) * (∑' k : ℕ, u 1 (k + 2)) + (∑' k : ℕ, u 2 (k + 2)) =
      ∑' k : ℕ, PowerSeries.X * u 1 (k + 2) := by
    have hall := (hu0.summable.hasSum.add (hu1_2.summable.hasSum.mul_left (1 + PowerSeries.X))).add
      hS_part3.summable.hasSum
    have hq_sum := hu1_2.summable.hasSum.mul_left PowerSeries.X
    have hu := (hall.congr_fun fun k ↦ by
      rw [← add_zero (PowerSeries.X * u 1 (k + 2)), ← hsum_zero k]; ring).unique hq_sum
    rw [← hq_sum.tsum_eq] at hu
    exact hu
  have hinit0 : ∑ i ∈ Finset.range 2, u 0 i = 2 + PowerSeries.X := by
    simp only [u, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      Nat.choose_self, sub_zero, Nat.cast_zero, Nat.cast_one]
    rw [show Nat.choose 1 2 = 0 from rfl, pow_zero, chi_three_zero, chi_three_one, map_neg,
      map_one, map_ofNat]; ring
  have hinit1_1 : ∑ i ∈ Finset.range 1, u 1 i = -1 := by
    simp only [u, Finset.range_one, Finset.sum_singleton, pow_zero, Nat.cast_zero, zero_sub,
      chi_three_neg_one, map_neg, map_one]
    rw [show Nat.choose 1 2 = 0 from rfl, pow_zero]; ring
  have hinit1_2 : ∑ i ∈ Finset.range 2, u 1 i = -1 - 2 * PowerSeries.X := by
    simp only [u, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      Nat.choose_self, Nat.cast_zero, zero_sub, Nat.cast_one, sub_self, chi_three_neg_one,
      chi_three_zero, map_neg, map_one, map_ofNat]
    rw [show Nat.choose 1 2 = 0 from rfl, pow_zero]; ring
  have hsub_tsum : (∑' n : {n : ℕ // 2 ≤ n}, (-1 : ℂ⟦X⟧) ^ (n : ℕ) *
        PowerSeries.C (chi 3 (((n : ℕ) : ℤ) - 1)) *
        (PowerSeries.X : ℂ⟦X⟧) ^ (((n : ℕ) + 1).choose 2 + 1)) =
      ∑' k : ℕ, PowerSeries.X * u 1 (k + 2) := by
    rw [← addTwoSubtypeEquiv.tsum_eq]
    refine tsum_congr fun k ↦ ?_
    dsimp only [addTwoSubtypeEquiv, Equiv.coe_fn_mk, u]; rw [pow_succ]; ring
  rw [hsub_tsum, ← hS_part3.tsum_eq, ht0, ht1, hinit0, hinit1_1, hinit1_2]
  calc (2 + PowerSeries.X + ∑' k : ℕ, u 0 (k + 2)) +
        (1 + PowerSeries.X) * (-1 - 2 * PowerSeries.X + ∑' k : ℕ, u 1 (k + 2) - -1) +
        ∑' k : ℕ, u 2 (k + 2)
      = 2 - PowerSeries.X - 2 * PowerSeries.X ^ 2 +
          ((∑' k : ℕ, u 0 (k + 2)) + (1 + PowerSeries.X) * (∑' k : ℕ, u 1 (k + 2)) +
            ∑' k : ℕ, u 2 (k + 2)) := by ring
    _ = _ := by rw [hcomb_tails]

/-- Shifted `ℕ`-indexed form of Theorem 1.5 in `ℂ⟦X⟧`. -/
theorem errorPowerSeries_three_nat_shift :
    errorPowerSeries 3 =
      2 - PowerSeries.X - 2 * PowerSeries.X ^ 2 +
        ∑' k : ℕ, (-1 : ℂ⟦X⟧) ^ (k + 2) *
          PowerSeries.C (chi 3 ((k : ℤ) + 1)) *
          (PowerSeries.X : ℂ⟦X⟧) ^ ((k + 3).choose 2 + 1) := by
  rw [errorPowerSeries_three, ← addTwoSubtypeEquiv.tsum_eq]; congr 1
  refine tsum_congr fun k ↦ ?_
  have hcast : (((addTwoSubtypeEquiv k : {n : ℕ // 2 ≤ n}) : ℕ) : ℤ) - 1 = (k : ℤ) + 1 := by
    change ((k + 2 : ℕ) : ℤ) - 1 = (k : ℤ) + 1; omega
  rw [hcast]; rfl

/-- Full `ℕ`-indexed formal power series expansion of $\varepsilon_3(X)$:
$$\varepsilon_3(X) = 2 + \sum_{n=0}^{\infty} (-1)^n \chi_3(n - 1) X^{\binom{n+1}{2} + 1}.$$ -/
theorem errorPowerSeries_three_eq_two_add_tsum :
    errorPowerSeries 3 =
      2 + ∑' n : ℕ, (-1 : ℂ⟦X⟧) ^ n * PowerSeries.C (chi 3 ((n : ℤ) - 1)) *
        (PowerSeries.X : ℂ⟦X⟧) ^ ((n + 1).choose 2 + 1) := by
  let g : ℕ → ℂ⟦X⟧ := fun n ↦ (-1 : ℂ⟦X⟧) ^ n * PowerSeries.C (chi 3 ((n : ℤ) - 1)) *
    (PowerSeries.X : ℂ⟦X⟧) ^ ((n + 1).choose 2 + 1)
  have hSg : HasSum g (∑' n : ℕ, g n) :=
    (hasSum_of_X_pow_dvd le_rfl g fun n ↦ by
      rw [one_mul]; exact dvd_mul_of_dvd_right
        (pow_dvd_pow _ (le_trans (le_choose_succ_two n) (by omega))) _).summable.hasSum
  have hsub_sum : HasSum (fun n : {n : ℕ // 2 ≤ n} ↦ g (n : ℕ))
      (∑' n : ℕ, g n - ∑ i ∈ Finset.range 2, g i) := by
    rw [← addTwoSubtypeEquiv.hasSum_iff]; exact (hasSum_nat_add_iff' 2).mpr hSg
  have hinit : ∑ i ∈ Finset.range 2, g i = -PowerSeries.X - 2 * PowerSeries.X ^ 2 := by
    simp only [g, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      Nat.choose_self]
    rw [show Nat.choose 1 2 = 0 from rfl, zero_add, pow_one,
      show ((0 : ℕ) : ℤ) - 1 = -1 by omega, show ((1 : ℕ) : ℤ) - 1 = 0 by omega,
      chi_three_neg_one, chi_three_zero, map_neg, map_one, map_ofNat]
    ring
  rw [errorPowerSeries_three]
  change 2 - PowerSeries.X - 2 * PowerSeries.X ^ 2 +
    ∑' n : {n : ℕ // 2 ≤ n}, g (n : ℕ) = 2 + ∑' n : ℕ, g n
  rw [hsub_sum.tsum_eq, hinit]; ring

/-! ### 2. Explicit coefficients of `glaisherE 3` and Corollary 1.6 -/

private theorem strictMono_choose_succ_two : StrictMono fun k : ℕ ↦ (k + 1).choose 2 := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  rw [choose_succ_two_add_mul (k + 1)]; omega

private theorem choose_succ_two_eq_mul_div (k : ℕ) : (k + 1).choose 2 = k * (k + 1) / 2 := by
  calc (k + 1).choose 2 = 2 * (k + 1).choose 2 / 2 := (Nat.mul_div_cancel_left _ zero_lt_two).symm
    _ = k * (k + 1) / 2 := by rw [two_mul_choose_succ_two, mul_comm]

/-- At $n = 0$, $E_3(0) = 2$. -/
theorem glaisherE_three_zero : glaisherE 3 0 = 2 := by
  rw [glaisherE_zero (by omega)]; norm_num

/-- At $n = 1$, $E_3(1) = -1$. -/
theorem glaisherE_three_one : glaisherE 3 1 = -1 :=
  glaisherE_one (by omega)

/-- For every $k \in \mathbb{N}$, $E_3(\binom{k+1}{2} + 1) = (-1)^k \chi_3(k - 1)$. -/
theorem glaisherE_three_choose_add_one (k : ℕ) :
    glaisherE 3 ((k + 1).choose 2 + 1) = (-1 : ℂ) ^ k * chi 3 ((k : ℤ) - 1) := by
  set d := (k + 1).choose 2 + 1
  rw [glaisherE_def, errorPowerSeries_three_eq_two_add_tsum, map_add,
    show (2 : ℂ⟦X⟧) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C,
    ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), zero_add,
    coeff_tsum_of_X_pow_dvd le_rfl _ (fun j ↦ by
      rw [one_mul]; exact dvd_mul_of_dvd_right
        (pow_dvd_pow _ (le_trans (le_choose_succ_two j) (by omega))) _) d,
    Nat.div_one]
  have hterm : ∀ j ∈ Finset.range (d + 1),
      PowerSeries.coeff d ((-1 : ℂ⟦X⟧) ^ j * PowerSeries.C (chi 3 ((j : ℤ) - 1)) *
        (PowerSeries.X : ℂ⟦X⟧) ^ ((j + 1).choose 2 + 1)) =
      if j = k then (-1 : ℂ) ^ k * chi 3 ((k : ℤ) - 1) else 0 := fun j _ ↦ by
    have hrew : (-1 : ℂ⟦X⟧) ^ j * PowerSeries.C (chi 3 ((j : ℤ) - 1)) *
          (PowerSeries.X : ℂ⟦X⟧) ^ ((j + 1).choose 2 + 1) =
        PowerSeries.C ((-1 : ℂ) ^ j * chi 3 ((j : ℤ) - 1)) *
          (PowerSeries.X : ℂ⟦X⟧) ^ ((j + 1).choose 2 + 1) := by
      rw [map_mul, map_pow, map_neg, map_one]
    rw [hrew, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    by_cases hjk : j = k
    · subst hjk; simp [d]
    · have hne : d ≠ (j + 1).choose 2 + 1 := fun heq ↦
        hjk (strictMono_choose_succ_two.injective (by omega))
      simp [hne, hjk]
  have hk_mem : k ∈ Finset.range (d + 1) := by
    rw [Finset.mem_range]; have := le_choose_succ_two k; omega
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp only [hk_mem, ↓reduceIte]

/-- At $n = 2 = \binom{2}{2} + 1$, $E_3(2) = -2$. -/
@[simp] theorem glaisherE_three_two : glaisherE 3 2 = -2 := by
  have h := glaisherE_three_choose_add_one 1
  simp only [Nat.choose_self, pow_one, Nat.cast_one, sub_self, chi_three_zero] at h
  linear_combination h

/-- For $n \ge 1$ not of the form $\binom{k+1}{2} + 1$, $E_3(n) = 0$. -/
theorem glaisherE_three_eq_zero_of_ne_choose_add_one {n : ℕ} (hn : 1 ≤ n)
    (hnot : ∀ k : ℕ, n ≠ (k + 1).choose 2 + 1) : glaisherE 3 n = 0 := by
  rw [glaisherE_def, errorPowerSeries_three_eq_two_add_tsum, map_add,
    show (2 : ℂ⟦X⟧) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C,
    ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), zero_add,
    coeff_tsum_of_X_pow_dvd le_rfl _ (fun j ↦ by
      rw [one_mul]; exact dvd_mul_of_dvd_right
        (pow_dvd_pow _ (le_trans (le_choose_succ_two j) (by omega))) _) n,
    Nat.div_one]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hrew : (-1 : ℂ⟦X⟧) ^ j * PowerSeries.C (chi 3 ((j : ℤ) - 1)) *
        (PowerSeries.X : ℂ⟦X⟧) ^ ((j + 1).choose 2 + 1) =
      PowerSeries.C ((-1 : ℂ) ^ j * chi 3 ((j : ℤ) - 1)) *
        (PowerSeries.X : ℂ⟦X⟧) ^ ((j + 1).choose 2 + 1) := by
    rw [map_mul, map_pow, map_neg, map_one]
  rw [hrew, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  simp only [hnot j, ↓reduceIte, mul_zero]

/-- Complete characterization of vanishing coefficients $E_3(n) = 0$ for $n \ge 1$:
$E_3(n) = 0$ if and only if $n$ is not a triangular number plus $1$. -/
theorem glaisherE_three_eq_zero_iff {n : ℕ} (hn : 1 ≤ n) :
    glaisherE 3 n = 0 ↔ ∀ k : ℕ, n ≠ k * (k + 1) / 2 + 1 := by
  constructor
  · intro h0 k hk
    rw [hk, ← choose_succ_two_eq_mul_div, glaisherE_three_choose_add_one] at h0
    exact mul_ne_zero (pow_ne_zero k (by norm_num)) (chi_three_ne_zero _) h0
  · intro hnot
    exact glaisherE_three_eq_zero_of_ne_choose_add_one hn fun k ↦ by
      rw [choose_succ_two_eq_mul_div]; exact hnot k

/-- **Corollary 1.6** (`\label{cor16}`, `ℕ` multiplication form): for every
positive integer $n \ge 1$ not equal to a triangular number plus $1$, $3 C_3(n) = D_3(n)$. -/
theorem three_mul_glaisherC_three_eq_glaisherD_three {n : ℕ} (hn : 1 ≤ n)
    (hnot : ∀ k : ℕ, n ≠ k * (k + 1) / 2 + 1) :
    3 * glaisherC 3 n = glaisherD 3 n := by
  have hE : glaisherE 3 n = 0 := (glaisherE_three_eq_zero_iff hn).mpr hnot
  have h3 := mul_glaisherC_eq_glaisherD_add_glaisherE (m := 3) (by omega) n
  rw [hE, add_zero] at h3
  exact_mod_cast h3

/-- **Corollary 1.6**: for every positive integer $n \ge 1$
that is not equal to a triangular number plus $1$,
$$C_3(n) = \frac{1}{3} D_3(n).$$ -/
theorem glaisherC_three_eq_div_glaisherD_three {n : ℕ} (hn : 1 ≤ n)
    (hnot : ∀ k : ℕ, n ≠ k * (k + 1) / 2 + 1) :
    (glaisherC 3 n : ℚ) = (glaisherD 3 n : ℚ) / 3 := by
  have hnat : (3 : ℚ) * (glaisherC 3 n : ℚ) = (glaisherD 3 n : ℚ) := by
    exact_mod_cast three_mul_glaisherC_three_eq_glaisherD_three hn hnot
  exact eq_div_of_mul_eq (by norm_num) (by rw [mul_comm, hnat])

/-- Sharp bidirectional characterization of Corollary 1.6: for
$n \ge 1$, $C_3(n) = D_3(n) / 3$ holds if and only if $n$ is not equal to a triangular number plus
$1$. -/
theorem glaisherC_three_eq_div_iff {n : ℕ} (hn : 1 ≤ n) :
    ((glaisherC 3 n : ℚ) = (glaisherD 3 n : ℚ) / 3) ↔ ∀ k : ℕ, n ≠ k * (k + 1) / 2 + 1 := by
  constructor
  · intro hq
    have hmul_q : (3 : ℚ) * (glaisherC 3 n : ℚ) = (glaisherD 3 n : ℚ) := by linarith
    have hmul_nat : 3 * glaisherC 3 n = glaisherD 3 n := by exact_mod_cast hmul_q
    have hmul_c : (3 * glaisherC 3 n : ℂ) = (glaisherD 3 n : ℂ) := by exact_mod_cast hmul_nat
    have h3 := mul_glaisherC_eq_glaisherD_add_glaisherE (m := 3) (by omega) n
    have hE : glaisherE 3 n = 0 := by
      simp only [Nat.cast_ofNat] at h3; linear_combination -h3 + hmul_c
    exact (glaisherE_three_eq_zero_iff hn).mp hE
  · exact glaisherC_three_eq_div_glaisherD_three hn

/-- Concrete small-$n$ instantiation of Corollary 1.6 at $n = 3$ (the smallest
non-triangular-plus-$1$ positive integer): $C_3(3) = D_3(3) / 3$. -/
theorem glaisherC_three_three_eq_div : (glaisherC 3 3 : ℚ) = (glaisherD 3 3 : ℚ) / 3 := by
  refine glaisherC_three_eq_div_glaisherD_three (by omega) fun k hk ↦ ?_
  rcases k with _ | _ | k
  · simp at hk
  · simp at hk
  · have h6 : 6 ≤ (k + 1 + 1) * (k + 1 + 1 + 1) :=
      Nat.mul_le_mul (by omega : 2 ≤ k + 1 + 1) (by omega : 3 ≤ k + 1 + 1 + 1)
    omega

/-- Infinitely many positive integers violate $C_3(n) = D_3(n) / 3$ (complementing
Corollary 1.6). -/
theorem infinite_glaisherC_three_ne_div :
    Set.Infinite {n : ℕ | (glaisherC 3 n : ℚ) ≠ (glaisherD 3 n : ℚ) / 3} := by
  have hinj : Function.Injective (fun k : ℕ ↦ (k + 1).choose 2 + 1) := fun a b hab ↦ by
    dsimp only at hab; exact strictMono_choose_succ_two.injective (by omega)
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro _ ⟨k, rfl⟩; dsimp only; intro hq
  exact ((glaisherC_three_eq_div_iff (by omega)).mp hq) k (by rw [choose_succ_two_eq_mul_div])

end Papers.arxiv_2512_12346
