module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen-Thi Dang, Nihar Gargava, Jialun Li,
   "Density of shapes of periodic tori in the cubic case", arXiv:2502.12754,
   https://arxiv.org/abs/2502.12754. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_12754.Suborders

import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Discriminant
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic
import TauCeti.RingTheory.Polynomial.Monic.Irreducible

/-!
# Prime-Power Unit Congruence Periods (Lemma 4.2 and Errata Item 2)

Under standard Lean axioms, this module formalizes Lemma 4.2 (`\label{le:order_mod_prime_power}`,
lines 808–843) of Nguyen-Thi Dang, Nihar Gargava, and Jialun Li, *Density of shapes of periodic
tori in the cubic case* (`arXiv:2502.12754`), together with an explicit counterexample to the
unqualified $p = 2, c = 1$ statement:

1. **Odd primes (`unit_pow_mem_intAddSmulOrder_prime_pow_of_odd`)**: for every non-torsion unit
   $b \in \mathcal{O}^\times$ and odd prime $p \ne 2$, there exist $l_1, l_2 \ge 1$ such that
   $b^n \in \mathbb{Z} + p^c \mathcal{O} \iff l_1 p^{\max(c - l_2, 0)} \mid n$ for all $c \ge 1$.
2. **All primes for $c \ge 2$ (`unit_pow_mem_intAddSmulOrder_prime_pow_of_two_le`)**: including
   $p = 2$, there exist $l_1 \ge 1$ and $l_2 \ge 2$ with the period formula for all $c \ge 2$.
3. **$p = 2$ for all $c \ge 1$ (`unit_pow_mem_intAddSmulOrder_two_pow`)**: holds for all $c \ge 1$
   under the non-degeneracy condition $b^{l_1} \in \mathbb{Z} + 4\mathcal{O}$ or
   $b^{2l_1} \notin \mathbb{Z} + 8\mathcal{O}$.

## Formalization Notes

- **Lemma 4.2 (`\label{le:order_mod_prime_power}`, lines 808–843, `arXiv:2502.12754`)**: The
  induction proof assumes $b^{Nm} = (a + p^c y)^m \equiv a^m + m a^{m-1} p^c y \pmod{p^{c+1}}$,
  which omits the case $p = 2$, $c = 1$, where the binomial term $\binom{2}{2} \cdot 2^2 = 4$
  causes $(a + 2 y)^2 = a^2 + 4(ay + y^2)$ to jump by $2^2$ when
  $y^2 + ay \in \mathbb{Z} + 2\mathcal{O}$. Theorem `errata_lemma_4_2_counterexample_p_two`
  proves this explicitly on $\mathcal{O} = \mathbb{Z}[\theta]$ for $f(X) = X^3 - 2X^2 - 6X - 1$
  ($\mathrm{disc}(f) = 733$, prime) with $b = \theta$, where the minimal positive exponents are
  $(N_1, N_2, N_3, N_4) = (3, 6, 6, 6) \ne (l_1 2^{\max(c - l_2, 0)})$.
-/

public section
noncomputable section

namespace Papers.arxiv_2502_12754

open Module NumberField Polynomial
open TauCeti.GlobalNumberFields

/-! ### 1. Inductive step and prime-power unit periods (Lemma 4.2) -/

section PrimePowerPeriods
variable {K : Type*} [Field K] [NumberField K]

private lemma unit_pow_mem_intAddSmulSubalgebra_step (O : NumberFieldOrder K)
    {u : O.toSubalgebraˣ} {p : ℕ} (hp : p.Prime) {c : ℕ} (hc : 1 ≤ c)
    (hcase : p ≠ 2 ∨ 2 ≤ c) {N : ℕ}
    (hprev : ∀ n : ℤ, (((u ^ n : O.toSubalgebraˣ) : O.toSubalgebra) : K) ∈
      intAddSmulSubalgebra O (p ^ c) ↔ (N : ℤ) ∣ n)
    {a : ℤ} {y : K} (ha : ¬ (p : ℤ) ∣ a) (hy_mem : y ∈ O.toSubalgebra)
    (hy_not : y ∉ intAddSmulSubalgebra O p)
    (huN : (((u ^ (N : ℤ) : O.toSubalgebraˣ) : O.toSubalgebra) : K) =
      (a : K) + (p : K) ^ c * y) :
    (∀ n : ℤ, (((u ^ n : O.toSubalgebraˣ) : O.toSubalgebra) : K) ∈
        intAddSmulSubalgebra O (p ^ (c + 1)) ↔ ((N * p : ℕ) : ℤ) ∣ n) ∧
      (∃ a' : ℤ, ∃ y' ∈ O.toSubalgebra, ¬ (p : ℤ) ∣ a' ∧
        y' ∉ intAddSmulSubalgebra O p ∧
        (((u ^ ((N * p : ℕ) : ℤ) : O.toSubalgebraˣ) : O.toSubalgebra) : K) =
          (a' : K) + (p : K) ^ (c + 1) * y') := by
  have hp2 : 2 ≤ p := hp.two_le
  have hNp_eq : (((u ^ ((N * p : ℕ) : ℤ) : O.toSubalgebraˣ) : O.toSubalgebra) : K) =
      ((p : K) ^ c * y + (a : K)) ^ p := by
    have hz : ((N * p : ℕ) : ℤ) = (N : ℤ) * (p : ℕ) := by push_cast; ring
    rw [hz, zpow_mul, zpow_natCast, Units.val_pow_eq_pow_val, Subalgebra.coe_pow, huN, add_comm]
  have hsum : ((p : K) ^ c * y + (a : K)) ^ p =
      ∑ k ∈ Finset.range (p + 1),
        ((p : K) ^ c * y) ^ k * (a : K) ^ (p - k) * (p.choose k : K) := by
    rw [add_pow]
  have hsplit : ∑ k ∈ Finset.range (p + 1),
        ((p : K) ^ c * y) ^ k * (a : K) ^ (p - k) * (p.choose k : K) =
      ((a : K) ^ p) + (p : K) ^ (c + 1) * ((a : K) ^ (p - 1) * y) +
        ∑ j ∈ Finset.range (p - 1),
          ((p : K) ^ c * y) ^ (j + 2) * (a : K) ^ (p - (j + 2)) * (p.choose (j + 2) : K) := by
    rw [show p + 1 = (p - 1) + 1 + 1 by omega, Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [Nat.sub_zero, pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one,
      zero_add, pow_one, Nat.choose_one_right]
    rw [show ∑ x ∈ Finset.range (p - 1),
        ((p : K) ^ c * y) ^ (x + (1 + 1)) * (a : K) ^ (p - (x + (1 + 1))) *
          (p.choose (x + (1 + 1)) : K) =
      ∑ j ∈ Finset.range (p - 1),
        ((p : K) ^ c * y) ^ (j + 2) * (a : K) ^ (p - (j + 2)) * (p.choose (j + 2) : K) from rfl]
    rw [pow_succ (p : K) c]
    ring
  let term : ℕ → K := fun j ↦
    if 3 ≤ j + 2 then (p : K) ^ (c * (j + 2) - (c + 2)) * y ^ (j + 2) *
      (a : K) ^ (p - (j + 2)) * (p.choose (j + 2) : K)
    else if 2 ≤ c then (p : K) ^ (2 * c - (c + 2)) * y ^ 2 *
      (a : K) ^ (p - 2) * (p.choose 2 : K)
    else (p : K) ^ (2 * c + 1 - (c + 2)) * y ^ 2 *
      (a : K) ^ (p - 2) * ((p.choose 2 / p : ℕ) : K)
  let w : K := ∑ j ∈ Finset.range (p - 1), term j
  have hw_mem : w ∈ O.toSubalgebra := O.toSubalgebra.sum_mem fun j _ ↦ by
    dsimp only [term]; split_ifs <;>
      exact O.toSubalgebra.mul_mem (O.toSubalgebra.mul_mem (O.toSubalgebra.mul_mem
        (O.toSubalgebra.pow_mem (O.toSubalgebra.natCast_mem p) _)
        (O.toSubalgebra.pow_mem hy_mem _))
        (O.toSubalgebra.pow_mem (O.toSubalgebra.intCast_mem a) _))
        (O.toSubalgebra.natCast_mem _)
  have hterm_eq : ∀ j ∈ Finset.range (p - 1),
      ((p : K) ^ c * y) ^ (j + 2) * (a : K) ^ (p - (j + 2)) * (p.choose (j + 2) : K) =
        (p : K) ^ (c + 2) * term j := fun j hj ↦ by
    have hjlt : j + 2 ≤ p := by rw [Finset.mem_range] at hj; omega
    dsimp only [term]; split_ifs with h3 h2c
    · have hexp : c + 2 + (c * (j + 2) - (c + 2)) = c * (j + 2) := by
        have : c * 3 ≤ c * (j + 2) := Nat.mul_le_mul_left c h3
        omega
      have hp_eq : ((p : K) ^ c) ^ (j + 2) =
          (p : K) ^ (c + 2) * (p : K) ^ (c * (j + 2) - (c + 2)) := by
        rw [← pow_mul, ← pow_add, hexp]
      rw [mul_pow, hp_eq]; ring
    · have hj0 : j = 0 := by omega
      subst hj0; simp only [Nat.zero_add]
      have hexp : c + 2 + (2 * c - (c + 2)) = 2 * c := by omega
      have hp_eq : ((p : K) ^ c) ^ 2 =
          (p : K) ^ (c + 2) * (p : K) ^ (2 * c - (c + 2)) := by
        rw [← pow_mul, mul_comm c 2, ← pow_add, hexp]
      rw [mul_pow, hp_eq]; ring
    · have hj0 : j = 0 := by omega
      subst hj0; simp only [Nat.zero_add]
      have hpne2 : p ≠ 2 := hcase.resolve_right h2c
      have hdvd2 : p ∣ p.choose 2 := hp.dvd_choose_self (by decide) (by omega)
      have hch : (p.choose 2 : K) = (p : K) * ((p.choose 2 / p : ℕ) : K) := by
        exact_mod_cast (Nat.mul_div_cancel' hdvd2).symm
      have hexp : c + 2 + (2 * c + 1 - (c + 2)) = 2 * c + 1 := by omega
      have hp_eq : ((p : K) ^ c) ^ 2 * (p : K) =
          (p : K) ^ (c + 2) * (p : K) ^ (2 * c + 1 - (c + 2)) := by
        rw [← pow_mul, mul_comm c 2, ← pow_succ, ← pow_add, hexp]
      rw [mul_pow, hch]
      calc ((p : K) ^ c) ^ 2 * y ^ 2 * (a : K) ^ (p - 2) *
            ((p : K) * ((p.choose 2 / p : ℕ) : K))
          = (((p : K) ^ c) ^ 2 * (p : K)) * y ^ 2 * (a : K) ^ (p - 2) *
              ((p.choose 2 / p : ℕ) : K) := by ring
        _ = (p : K) ^ (c + 2) * ((p : K) ^ (2 * c + 1 - (c + 2)) * y ^ 2 *
              (a : K) ^ (p - 2) * ((p.choose 2 / p : ℕ) : K)) := by rw [hp_eq]; ring
  let a' : ℤ := a ^ p
  let y' : K := (a : K) ^ (p - 1) * y + (p : K) * w
  have hy'_mem : y' ∈ O.toSubalgebra := O.toSubalgebra.add_mem
    (O.toSubalgebra.mul_mem (O.toSubalgebra.pow_mem (O.toSubalgebra.intCast_mem a) _) hy_mem)
    (O.toSubalgebra.mul_mem (O.toSubalgebra.natCast_mem p) hw_mem)
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have ha' : ¬ (p : ℤ) ∣ a' := fun hd ↦ ha (hp_int.dvd_of_dvd_pow hd)
  have hy'_not : y' ∉ intAddSmulSubalgebra O p := by
    intro hmem
    obtain ⟨b, z, hz, hbz⟩ := (mem_intAddSmulSubalgebra_iff O p).mp hmem
    have hay_mem : ((a ^ (p - 1) : ℤ) : K) * y ∈ intAddSmulSubalgebra O p :=
      (mem_intAddSmulSubalgebra_iff O p).mpr ⟨b, z - w, O.toSubalgebra.sub_mem hz hw_mem, by
        have hy'eq : (a : K) ^ (p - 1) * y + (p : K) * w = (b : K) + (p : K) * z := hbz
        push_cast; linear_combination hy'eq⟩
    have ha_pow : ¬ (p : ℤ) ∣ a ^ (p - 1) := fun hd ↦ ha (hp_int.dvd_of_dvd_pow hd)
    exact hy_not (mem_intAddSmulSubalgebra_of_coprime_mul hp ha_pow hy_mem hay_mem)
  have hNp_rep : (((u ^ ((N * p : ℕ) : ℤ) : O.toSubalgebraˣ) : O.toSubalgebra) : K) =
      (a' : K) + (p : K) ^ (c + 1) * y' := by
    rw [hNp_eq, hsum, hsplit, Finset.sum_congr rfl hterm_eq, ← Finset.mul_sum]
    change _ = ((a ^ p : ℤ) : K) + (p : K) ^ (c + 1) * ((a : K) ^ (p - 1) * y + (p : K) * w)
    rw [Int.cast_pow, pow_succ (p : K) (c + 1)]; dsimp only [w]; ring
  refine ⟨fun n ↦ ⟨fun hn ↦ ?_, fun hn ↦ ?_⟩, a', y', hy'_mem, ha', hy'_not, hNp_rep⟩
  · have hnc : (((u ^ n : O.toSubalgebraˣ) : O.toSubalgebra) : K) ∈
        intAddSmulSubalgebra O (p ^ c) := by
      obtain ⟨b, z, hz, hbz⟩ := (mem_intAddSmulSubalgebra_iff O (p ^ (c + 1))).mp hn
      exact (mem_intAddSmulSubalgebra_iff O (p ^ c)).mpr
        ⟨b, (p : K) * z, O.toSubalgebra.mul_mem (O.toSubalgebra.natCast_mem p) hz, by
          rw [hbz]; push_cast; rw [pow_succ]; ring⟩
    obtain ⟨m, rfl⟩ := (hprev n).mp hnc
    let q : ℤ := m / (p : ℤ)
    let r : ℕ := (m % (p : ℤ)).toNat
    have hr_lt : r < p := by
      have hm1 := Int.emod_lt_of_pos m (by exact_mod_cast hp.pos : (0 : ℤ) < p)
      have hm0 := Int.emod_nonneg m (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0)
      omega
    have hm_eq : m = (p : ℤ) * q + (r : ℤ) := by
      have hm0 := Int.emod_nonneg m (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0)
      have hdiv := Int.mul_ediv_add_emod m (p : ℤ)
      have hr_coe : (r : ℤ) = m % (p : ℤ) := Int.toNat_of_nonneg hm0
      linarith
    have hr0 : r = 0 := by
      by_contra hr_ne
      have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr_ne
      have hNq_mem : (((u ^ (-(N * ((p : ℤ) * q))) : O.toSubalgebraˣ) :
          O.toSubalgebra) : K) ∈ intAddSmulSubalgebra O (p ^ (c + 1)) := by
        rw [show -(N * ((p : ℤ) * q)) = ((N * p : ℕ) : ℤ) * (-q) by push_cast; ring, zpow_mul]
        exact unit_zpow_mem_intAddSmulSubalgebra O (pow_ne_zero (c + 1) hp.ne_zero)
          ((mem_intAddSmulSubalgebra_iff O (p ^ (c + 1))).mpr
            ⟨a', y', hy'_mem, by simpa [zpow_natCast] using hNp_rep⟩) (-q)
      have hNr_mem : (((u ^ ((N * r : ℕ) : ℤ) : O.toSubalgebraˣ) : O.toSubalgebra) : K) ∈
          intAddSmulSubalgebra O (p ^ (c + 1)) := by
        have hnr : ((N * r : ℕ) : ℤ) = (N : ℤ) * m + -(N * ((p : ℤ) * q)) := by
          push_cast [hm_eq]; ring
        rw [hnr, _root_.zpow_add, Units.val_mul, Subalgebra.coe_mul]
        exact (intAddSmulSubalgebra O (p ^ (c + 1))).mul_mem hn hNq_mem
      have hNr_eq : (((u ^ ((N * r : ℕ) : ℤ) : O.toSubalgebraˣ) : O.toSubalgebra) : K) =
          ((p : K) ^ c * y + (a : K)) ^ r := by
        have hz : ((N * r : ℕ) : ℤ) = (N : ℤ) * (r : ℕ) := by push_cast; ring
        rw [hz, zpow_mul, zpow_natCast, Units.val_pow_eq_pow_val, Subalgebra.coe_pow, huN, add_comm]
      have hNr_sum : ((p : K) ^ c * y + (a : K)) ^ r =
          (a ^ r : ℤ) + (p : K) ^ c * ((r : K) * (a : K) ^ (r - 1) * y +
            (p : K) * ∑ j ∈ Finset.range (r - 1),
              (p : K) ^ (c * (j + 2) - (c + 1)) * y ^ (j + 2) *
                (a : K) ^ (r - (j + 2)) * (r.choose (j + 2) : K)) := by
        rw [add_pow]
        have hsumr : ∑ k ∈ Finset.range (r + 1),
              ((p : K) ^ c * y) ^ k * (a : K) ^ (r - k) * ↑(r.choose k) =
            (a : K) ^ r + (p : K) ^ c * ((r : K) * (a : K) ^ (r - 1) * y) +
              ∑ j ∈ Finset.range (r - 1),
                ((p : K) ^ c * y) ^ (j + 2) * (a : K) ^ (r - (j + 2)) * ↑(r.choose (j + 2)) := by
          rw [show r + 1 = (r - 1) + 1 + 1 by omega, Finset.sum_range_succ',
            Finset.sum_range_succ']
          simp only [Nat.sub_zero, pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one,
            mul_one, zero_add, pow_one, Nat.choose_one_right]
          rw [show ∑ x ∈ Finset.range (r - 1),
              ((p : K) ^ c * y) ^ (x + (1 + 1)) * (a : K) ^ (r - (x + (1 + 1))) *
                ↑(r.choose (x + (1 + 1))) =
            ∑ j ∈ Finset.range (r - 1),
              ((p : K) ^ c * y) ^ (j + 2) * (a : K) ^ (r - (j + 2)) *
                ↑(r.choose (j + 2)) from rfl]
          ring
        rw [hsumr]
        have hsum_j : ∑ j ∈ Finset.range (r - 1),
              ((p : K) ^ c * y) ^ (j + 2) * (a : K) ^ (r - (j + 2)) * ↑(r.choose (j + 2)) =
            (p : K) ^ (c + 1) * ∑ j ∈ Finset.range (r - 1),
              (p : K) ^ (c * (j + 2) - (c + 1)) * y ^ (j + 2) *
                (a : K) ^ (r - (j + 2)) * (r.choose (j + 2) : K) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hexp : c + 1 + (c * (j + 2) - (c + 1)) = c * (j + 2) := by
            have : c * 2 ≤ c * (j + 2) := Nat.mul_le_mul_left c (by omega)
            have : c + 1 ≤ c * 2 := by omega
            omega
          have hp_eq : ((p : K) ^ c) ^ (j + 2) =
              (p : K) ^ (c + 1) * (p : K) ^ (c * (j + 2) - (c + 1)) := by
            rw [← pow_mul, ← pow_add, hexp]
          rw [mul_pow, hp_eq]; ring
        rw [hsum_j, Int.cast_pow, pow_succ (p : K) c]; ring
      obtain ⟨b, z, hz, hbz⟩ := (mem_intAddSmulSubalgebra_iff O (p ^ (c + 1))).mp hNr_mem
      let wr : K := ∑ j ∈ Finset.range (r - 1), (p : K) ^ (c * (j + 2) - (c + 1)) * y ^ (j + 2) *
        (a : K) ^ (r - (j + 2)) * (r.choose (j + 2) : K)
      have hwr : wr ∈ O.toSubalgebra := O.toSubalgebra.sum_mem fun j _ ↦
        O.toSubalgebra.mul_mem (O.toSubalgebra.mul_mem (O.toSubalgebra.mul_mem
          (O.toSubalgebra.pow_mem (O.toSubalgebra.natCast_mem p) _)
          (O.toSubalgebra.pow_mem hy_mem _))
          (O.toSubalgebra.pow_mem (O.toSubalgebra.intCast_mem a) _))
          (O.toSubalgebra.natCast_mem _)
      have hyr_mem : (r : K) * (a : K) ^ (r - 1) * y + (p : K) * wr ∈ O.toSubalgebra :=
        O.toSubalgebra.add_mem
          (O.toSubalgebra.mul_mem (O.toSubalgebra.mul_mem (O.toSubalgebra.natCast_mem r)
            (O.toSubalgebra.pow_mem (O.toSubalgebra.intCast_mem a) _)) hy_mem)
          (O.toSubalgebra.mul_mem (O.toSubalgebra.natCast_mem p) hwr)
      have hstep_mem := mem_intAddSmulSubalgebra_of_step hp.ne_zero hyr_mem hz (by
        have heq := (hNr_eq.trans hNr_sum).symm.trans hbz
        have hwr_eq : ∑ j ∈ Finset.range (r - 1),
            (p : K) ^ (c * (j + 2) - (c + 1)) * y ^ (j + 2) *
              (a : K) ^ (r - (j + 2)) * (r.choose (j + 2) : K) = wr := rfl
        rw [hwr_eq] at heq
        push_cast at heq ⊢; rw [← Int.cast_pow] at heq; exact heq)
      have hra_mem : (((r : ℤ) * a ^ (r - 1) : ℤ) : K) * y ∈ intAddSmulSubalgebra O p := by
        obtain ⟨d, s, hs, hds⟩ := (mem_intAddSmulSubalgebra_iff O p).mp hstep_mem
        refine (mem_intAddSmulSubalgebra_iff O p).mpr ⟨d, s - wr, O.toSubalgebra.sub_mem hs hwr, ?_⟩
        push_cast; linear_combination hds
      have hndvd : ¬ (p : ℤ) ∣ (r : ℤ) * a ^ (r - 1) := by
        intro hd
        rcases hp_int.dvd_mul.mp hd with hdr | hda
        · have hdr' : p ∣ r := Int.natCast_dvd_natCast.mp hdr
          exact absurd (Nat.le_of_dvd hr1 hdr') (not_le_of_gt hr_lt)
        · exact ha (hp_int.dvd_of_dvd_pow hda)
      exact hy_not (mem_intAddSmulSubalgebra_of_coprime_mul hp hndvd hy_mem hra_mem)
    rw [hr0, Nat.cast_zero, add_zero] at hm_eq
    refine ⟨q, ?_⟩; push_cast [hm_eq]; ring
  · rcases hn with ⟨q, rfl⟩
    rw [zpow_mul]
    exact unit_zpow_mem_intAddSmulSubalgebra O (pow_ne_zero (c + 1) hp.ne_zero)
      ((mem_intAddSmulSubalgebra_iff O (p ^ (c + 1))).mpr
        ⟨a', y', hy'_mem, by simpa [zpow_natCast] using hNp_rep⟩) q

private lemma prime_pow_rep_of_max_exp (O : NumberFieldOrder K) {u : O.toSubalgebraˣ}
    (hu : u ∉ CommGroup.torsion O.toSubalgebraˣ) {p : ℕ} (hp : p.Prime)
    {N l₀ : ℕ} (hN : 1 ≤ N) (hl₀ : 1 ≤ l₀)
    (hmem : (((u ^ (N : ℤ) : O.toSubalgebraˣ) : O.toSubalgebra) : K) ∈
      intAddSmulSubalgebra O (p ^ l₀)) :
    ∃ l₂ : ℕ, l₀ ≤ l₂ ∧
      (((u ^ (N : ℤ) : O.toSubalgebraˣ) : O.toSubalgebra) : K) ∈
        intAddSmulSubalgebra O (p ^ l₂) ∧
      (∃ a : ℤ, ∃ y ∈ O.toSubalgebra, ¬ (p : ℤ) ∣ a ∧
        y ∉ intAddSmulSubalgebra O p ∧
        (((u ^ (N : ℤ) : O.toSubalgebraˣ) : O.toSubalgebra) : K) =
          (a : K) + (p : K) ^ l₂ * y) := by
  classical
  let S : Set ℕ := {l : ℕ | 1 ≤ l ∧
    (((u ^ (N : ℤ) : O.toSubalgebraˣ) : O.toSubalgebra) : K) ∈ intAddSmulSubalgebra O (p ^ l)}
  have hl₀S : l₀ ∈ S := ⟨hl₀, hmem⟩
  have hbdd : BddAbove S := by
    simpa [S, zpow_natCast] using bddAbove_pow_mem_intAddSmulSubalgebra O hu hp hN
  let l₂ := sSup S
  have hl₂S : l₂ ∈ S := Nat.sSup_mem ⟨l₀, hl₀S⟩ hbdd
  have hl₀_le : l₀ ≤ l₂ := le_csSup hbdd hl₀S
  have hl₂_not : l₂ + 1 ∉ S := fun h ↦ absurd (le_csSup hbdd h) (by omega)
  obtain ⟨a, y, hy, hay⟩ := (mem_intAddSmulSubalgebra_iff O (p ^ l₂)).mp hl₂S.2
  have ha : ¬ (p : ℤ) ∣ a := by
    rintro ⟨q, rfl⟩
    let z : K := (q : K) + (p : K) ^ (l₂ - 1) * y
    have hz_mem : z ∈ O.toSubalgebra := O.toSubalgebra.add_mem (O.toSubalgebra.intCast_mem q)
      (O.toSubalgebra.mul_mem (O.toSubalgebra.pow_mem (O.toSubalgebra.natCast_mem p) _) hy)
    have huN_mul : (((u ^ (N : ℤ) : O.toSubalgebraˣ) : O.toSubalgebra) : K) = (p : K) * z := by
      rw [hay]; dsimp only [z]
      have hpc : (p : K) ^ l₂ = (p : K) * (p : K) ^ (l₂ - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hl₂S.1]
      push_cast; rw [hpc]; ring
    let invN : K := (((u ^ (-(N : ℤ)) : O.toSubalgebraˣ) : O.toSubalgebra) : K)
    have hinvN : invN ∈ O.toSubalgebra := ((u ^ (-(N : ℤ)) : O.toSubalgebraˣ) : O.toSubalgebra).2
    have h1 : (p : K) * (z * invN) = (1 : ℤ) := by
      have hmul : (((u ^ (N : ℤ) : O.toSubalgebraˣ) : O.toSubalgebra) : K) * invN = 1 := by
        dsimp only [invN]
        rw [← Subalgebra.coe_mul, ← Units.val_mul, ← _root_.zpow_add, add_neg_cancel, zpow_zero]
        simp
      rw [← mul_assoc, ← huN_mul, hmul]; norm_num
    have hdvd : (p : ℤ) ∣ 1 := int_dvd_of_nat_mul_mem_order O hp.ne_zero
      (O.toSubalgebra.mul_mem hz_mem hinvN) h1
    exact hp.not_dvd_one (Int.natCast_dvd.mp hdvd)
  have hy_not : y ∉ intAddSmulSubalgebra O p := by
    intro hmem
    obtain ⟨b, z, hz, hbz⟩ := (mem_intAddSmulSubalgebra_iff O p).mp hmem
    refine hl₂_not ⟨by omega, (mem_intAddSmulSubalgebra_iff O (p ^ (l₂ + 1))).mpr
      ⟨a + (p : ℤ) ^ l₂ * b, z, hz, ?_⟩⟩
    rw [hay, hbz]; push_cast; rw [pow_succ]; ring
  exact ⟨l₂, hl₀_le, hl₂S.2, a, y, hy, ha, hy_not, by simpa using hay⟩

private lemma unit_pow_mem_intAddSmulSubalgebra_upward (O : NumberFieldOrder K)
    {u : O.toSubalgebraˣ} {p : ℕ} (hp : p.Prime) {l₁ l₂ : ℕ} (hl₂ : 1 ≤ l₂)
    (hcase : p ≠ 2 ∨ 2 ≤ l₂)
    (hbase : ∀ n : ℤ, (((u ^ n : O.toSubalgebraˣ) : O.toSubalgebra) : K) ∈
      intAddSmulSubalgebra O (p ^ l₂) ↔ (l₁ : ℤ) ∣ n)
    {a : ℤ} {y : K} (ha : ¬ (p : ℤ) ∣ a) (hy_mem : y ∈ O.toSubalgebra)
    (hy_not : y ∉ intAddSmulSubalgebra O p)
    (huN : (((u ^ (l₁ : ℤ) : O.toSubalgebraˣ) : O.toSubalgebra) : K) =
      (a : K) + (p : K) ^ l₂ * y) :
    ∀ c : ℕ, l₂ ≤ c → ∀ n : ℤ,
      (((u ^ n : O.toSubalgebraˣ) : O.toSubalgebra) : K) ∈
        intAddSmulSubalgebra O (p ^ c) ↔ ((l₁ * p ^ (c - l₂) : ℕ) : ℤ) ∣ n := by
  have hind : ∀ k : ℕ,
      (∀ n : ℤ, (((u ^ n : O.toSubalgebraˣ) : O.toSubalgebra) : K) ∈
          intAddSmulSubalgebra O (p ^ (l₂ + k)) ↔ ((l₁ * p ^ k : ℕ) : ℤ) ∣ n) ∧
        (∃ aₖ : ℤ, ∃ yₖ ∈ O.toSubalgebra, ¬ (p : ℤ) ∣ aₖ ∧
          yₖ ∉ intAddSmulSubalgebra O p ∧
          (((u ^ ((l₁ * p ^ k : ℕ) : ℤ) : O.toSubalgebraˣ) : O.toSubalgebra) : K) =
            (aₖ : K) + (p : K) ^ (l₂ + k) * yₖ) := fun k ↦ by
    induction k with
    | zero =>
      refine ⟨fun n ↦ by simpa using hbase n, a, y, hy_mem, ha, hy_not, by simpa using huN⟩
    | succ k ih =>
      rcases ih with ⟨ih_iff, ak, yk, hyk_mem, hak, hyk_not, huk⟩
      have hst := unit_pow_mem_intAddSmulSubalgebra_step O hp (by omega : 1 ≤ l₂ + k)
        (hcase.elim Or.inl (fun h ↦ Or.inr (by omega))) ih_iff hak hyk_mem hyk_not huk
      simpa [add_assoc, mul_assoc, pow_succ] using hst
  intro c hc n
  rw [show c = l₂ + (c - l₂) by omega]
  simpa [show l₂ + (c - l₂) - l₂ = c - l₂ by omega] using (hind (c - l₂)).1 n

private lemma unit_pow_mem_intAddSmulSubalgebra_min_one (O : NumberFieldOrder K)
    {u : O.toSubalgebraˣ} {p : ℕ} (hp : p.Prime) :
    ∃ l₁ : ℕ, 1 ≤ l₁ ∧
      (∀ c : ℕ, 1 ≤ c →
        ((((u ^ (l₁ : ℤ) : O.toSubalgebraˣ) : O.toSubalgebra) : K) ∈
          intAddSmulSubalgebra O (p ^ c)) →
        ∀ n : ℤ, (((u ^ n : O.toSubalgebraˣ) : O.toSubalgebra) : K) ∈
          intAddSmulSubalgebra O (p ^ c) ↔ (l₁ : ℤ) ∣ n) ∧
      (∀ n : ℤ, (((u ^ n : O.toSubalgebraˣ) : O.toSubalgebra) : K) ∈
        intAddSmulSubalgebra O p ↔ (l₁ : ℤ) ∣ n) ∧
      (∀ k : ℕ, 1 ≤ k → k < l₁ →
        (((u ^ (k : ℤ) : O.toSubalgebraˣ) : O.toSubalgebra) : K) ∉
          intAddSmulSubalgebra O p) := by
  obtain ⟨N₀, hN₀_1, hN₀_mem⟩ := exists_pos_pow_mem_intAddSmulSubalgebra O u hp
  obtain ⟨l₁, hl₁, hl₁_mem, hl₁_min, hl₁_iff⟩ := int_subgroup_mem_iff_min_dvd
    (H := fun n : ℤ ↦ (((u ^ n : O.toSubalgebraˣ) : O.toSubalgebra) : K) ∈
      intAddSmulSubalgebra O p)
    ((mem_intAddSmulSubalgebra_iff O p).mpr ⟨1, 0, O.toSubalgebra.zero_mem, by simp⟩)
    (fun x y hx hy ↦ by
      rw [_root_.zpow_add, Units.val_mul, Subalgebra.coe_mul]
      exact (intAddSmulSubalgebra O p).mul_mem hx hy)
    (fun x hx ↦ by
      rw [zpow_neg]; exact inv_mem_intAddSmulSubalgebra_of_unit O hp.ne_zero hx)
    ⟨hN₀_1, by simpa [zpow_natCast] using hN₀_mem⟩
  refine ⟨l₁, hl₁, fun c hc hc_mem n ↦ ⟨fun hn ↦ ?_, fun ⟨q, hq⟩ ↦ ?_⟩, hl₁_iff, hl₁_min⟩
  · have hn1 : (((u ^ n : O.toSubalgebraˣ) : O.toSubalgebra) : K) ∈
        intAddSmulSubalgebra O p := by
      obtain ⟨b, z, hz, hbz⟩ := (mem_intAddSmulSubalgebra_iff O (p ^ c)).mp hn
      refine (mem_intAddSmulSubalgebra_iff O p).mpr ⟨b, (p : K) ^ (c - 1) * z,
        O.toSubalgebra.mul_mem (O.toSubalgebra.pow_mem (O.toSubalgebra.natCast_mem p) _) hz, ?_⟩
      rw [hbz]; push_cast
      rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hc]
    exact (hl₁_iff n).mp hn1
  · rw [hq, zpow_mul]
    exact unit_zpow_mem_intAddSmulSubalgebra O (pow_ne_zero c hp.ne_zero) hc_mem q

/-- **Lemma 4.2(a)** (`\label{le:order_mod_prime_power}`, odd primes): for every non-torsion unit
$b \in \mathcal{O}^\times$ and every odd prime $p \ne 2$, there exist $l_1, l_2 \ge 1$ such that
for all $c \ge 1$ and $n \in \mathbb{Z}$,
$b^n \in \mathbb{Z} + p^c \mathcal{O} \iff l_1 p^{\max(c - l_2, 0)} \mid n$. -/
theorem unit_pow_mem_intAddSmulOrder_prime_pow_of_odd (O : NumberFieldOrder K)
    {u : O.toSubalgebraˣ} (hu : u ∉ CommGroup.torsion O.toSubalgebraˣ)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ l₁ l₂ : ℕ, 1 ≤ l₁ ∧ 1 ≤ l₂ ∧ ∀ c : ℕ, 1 ≤ c →
      ∀ n : ℤ, (((u ^ n : O.toSubalgebraˣ) : O.toSubalgebra) : K) ∈
        intAddSmulSubalgebra O (p ^ c) ↔ ((l₁ * p ^ (c - l₂) : ℕ) : ℤ) ∣ n := by
  obtain ⟨l₁, hl₁, hsub, hmin_iff, _⟩ := unit_pow_mem_intAddSmulSubalgebra_min_one O hp
  obtain ⟨l₂, hl₂, hl₂_mem, a, y, hy, ha, hy_not, hu_rep⟩ :=
    prime_pow_rep_of_max_exp O hu hp hl₁ (le_refl 1) (by
      simpa using (hmin_iff l₁).mpr dvd_rfl)
  have hup := unit_pow_mem_intAddSmulSubalgebra_upward O hp hl₂ (Or.inl hp2)
    (hsub l₂ hl₂ hl₂_mem) ha hy hy_not hu_rep
  refine ⟨l₁, l₂, hl₁, hl₂, fun c hc n ↦ ?_⟩
  rcases le_or_gt l₂ c with hge | hlt
  · exact hup c hge n
  · rw [Nat.sub_eq_zero_of_le hlt.le, pow_zero, mul_one]
    refine hsub c hc ?_ n
    obtain ⟨b, z, hz, hbz⟩ := (mem_intAddSmulSubalgebra_iff O (p ^ l₂)).mp hl₂_mem
    refine (mem_intAddSmulSubalgebra_iff O (p ^ c)).mpr ⟨b, (p : K) ^ (l₂ - c) * z,
      O.toSubalgebra.mul_mem (O.toSubalgebra.pow_mem (O.toSubalgebra.natCast_mem p) _) hz, ?_⟩
    rw [hbz]; push_cast; rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hlt.le]

/-- **Lemma 4.2(b)** (`\label{le:order_mod_prime_power}`, all primes for $c \ge 2$): for every
non-torsion unit $b \in \mathcal{O}^\times$ and every prime $p$ (including $p = 2$), there exist
$l_1 \ge 1$ and $l_2 \ge 2$ such that for all $c \ge 2$ and $n \in \mathbb{Z}$,
$b^n \in \mathbb{Z} + p^c \mathcal{O} \iff l_1 p^{\max(c - l_2, 0)} \mid n$. -/
theorem unit_pow_mem_intAddSmulOrder_prime_pow_of_two_le (O : NumberFieldOrder K)
    {u : O.toSubalgebraˣ} (hu : u ∉ CommGroup.torsion O.toSubalgebraˣ)
    {p : ℕ} (hp : p.Prime) :
    ∃ l₁ l₂ : ℕ, 1 ≤ l₁ ∧ 2 ≤ l₂ ∧ ∀ c : ℕ, 2 ≤ c →
      ∀ n : ℤ, (((u ^ n : O.toSubalgebraˣ) : O.toSubalgebra) : K) ∈
        intAddSmulSubalgebra O (p ^ c) ↔ ((l₁ * p ^ (c - l₂) : ℕ) : ℤ) ∣ n := by
  obtain ⟨N₀, hN₀, hN₀_mem⟩ := exists_pos_pow_mem_intAddSmulSubalgebra O u hp
  have hN₀p : (((u ^ ((N₀ * p : ℕ) : ℤ) : O.toSubalgebraˣ) : O.toSubalgebra) : K) ∈
      intAddSmulSubalgebra O (p ^ 2) := by
    obtain ⟨a₀, y₀, hy₀, ha0⟩ := (mem_intAddSmulSubalgebra_iff O p).mp hN₀_mem
    have hpow : (((u ^ ((N₀ * p : ℕ) : ℤ) : O.toSubalgebraˣ) : O.toSubalgebra) : K) =
        ((p : K) * y₀ + (a₀ : K)) ^ p := by
      have hz : ((N₀ * p : ℕ) : ℤ) = (N₀ : ℤ) * (p : ℕ) := by push_cast; ring
      rw [hz, zpow_mul, zpow_natCast, Units.val_pow_eq_pow_val, Subalgebra.coe_pow,
        zpow_natCast, ha0, add_comm]
    rw [hpow, add_pow]
    have hsplit : ∑ k ∈ Finset.range (p + 1),
          ((p : K) * y₀) ^ k * (a₀ : K) ^ (p - k) * ↑(p.choose k) =
        (a₀ : K) ^ p + (p : K) ^ 2 * ((a₀ : K) ^ (p - 1) * y₀ +
          ∑ j ∈ Finset.range (p - 1),
            (p : K) ^ j * y₀ ^ (j + 2) * (a₀ : K) ^ (p - (j + 2)) * ↑(p.choose (j + 2))) := by
      have hp2 := hp.two_le
      rw [show p + 1 = (p - 1) + 1 + 1 by omega, Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [Nat.sub_zero, pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one,
        zero_add, pow_one, Nat.choose_one_right]
      have hd : ∑ x ∈ Finset.range (p - 1),
            ((p : K) * y₀) ^ (x + (1 + 1)) * (a₀ : K) ^ (p - (x + (1 + 1))) *
              ↑(p.choose (x + (1 + 1))) =
          (p : K) ^ 2 * ∑ j ∈ Finset.range (p - 1),
            (p : K) ^ j * y₀ ^ (j + 2) * (a₀ : K) ^ (p - (j + 2)) * ↑(p.choose (j + 2)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [show j + (1 + 1) = j + 2 by omega, mul_pow, pow_add (p : K) j 2]; ring
      rw [hd]; ring
    rw [hsplit]
    refine (mem_intAddSmulSubalgebra_iff O (p ^ 2)).mpr ⟨a₀ ^ p,
      (a₀ : K) ^ (p - 1) * y₀ + ∑ j ∈ Finset.range (p - 1),
        (p : K) ^ j * y₀ ^ (j + 2) * (a₀ : K) ^ (p - (j + 2)) * ↑(p.choose (j + 2)),
      O.toSubalgebra.add_mem
        (O.toSubalgebra.mul_mem (O.toSubalgebra.pow_mem (O.toSubalgebra.intCast_mem a₀) _) hy₀)
        (O.toSubalgebra.sum_mem fun j _ ↦
          O.toSubalgebra.mul_mem (O.toSubalgebra.mul_mem (O.toSubalgebra.mul_mem
            (O.toSubalgebra.pow_mem (O.toSubalgebra.natCast_mem p) _)
            (O.toSubalgebra.pow_mem hy₀ _))
            (O.toSubalgebra.pow_mem (O.toSubalgebra.intCast_mem a₀) _))
            (O.toSubalgebra.natCast_mem _)), ?_⟩
    push_cast; rfl
  obtain ⟨m₁, hm₁, hm₁_mem, _, hm₁_iff⟩ := int_subgroup_mem_iff_min_dvd
    (H := fun n : ℤ ↦ (((u ^ n : O.toSubalgebraˣ) : O.toSubalgebra) : K) ∈
      intAddSmulSubalgebra O (p ^ 2))
    ((mem_intAddSmulSubalgebra_iff O (p ^ 2)).mpr ⟨1, 0, O.toSubalgebra.zero_mem, by simp⟩)
    (fun x y hx hy ↦ by
      rw [_root_.zpow_add, Units.val_mul, Subalgebra.coe_mul]
      exact (intAddSmulSubalgebra O (p ^ 2)).mul_mem hx hy)
    (fun x hx ↦ by
      rw [zpow_neg]; exact inv_mem_intAddSmulSubalgebra_of_unit O (pow_ne_zero 2 hp.ne_zero) hx)
    ⟨Nat.mul_pos hN₀ hp.pos, hN₀p⟩
  obtain ⟨l₂, hl₂, hl₂_mem, a, y, hy, ha, hy_not, hu_rep⟩ :=
    prime_pow_rep_of_max_exp O hu hp hm₁ (by norm_num : (1 : ℕ) ≤ 2) hm₁_mem
  have hsub : ∀ c : ℕ, 2 ≤ c →
      ((((u ^ (m₁ : ℤ) : O.toSubalgebraˣ) : O.toSubalgebra) : K) ∈
        intAddSmulSubalgebra O (p ^ c)) →
      ∀ n : ℤ, (((u ^ n : O.toSubalgebraˣ) : O.toSubalgebra) : K) ∈
        intAddSmulSubalgebra O (p ^ c) ↔ (m₁ : ℤ) ∣ n := fun c hc hc_mem n ↦ by
    refine ⟨fun hn ↦ (hm₁_iff n).mp ?_, fun ⟨q, hq⟩ ↦ ?_⟩
    · obtain ⟨b, z, hz, hbz⟩ := (mem_intAddSmulSubalgebra_iff O (p ^ c)).mp hn
      refine (mem_intAddSmulSubalgebra_iff O (p ^ 2)).mpr ⟨b, (p : K) ^ (c - 2) * z,
        O.toSubalgebra.mul_mem (O.toSubalgebra.pow_mem (O.toSubalgebra.natCast_mem p) _) hz, ?_⟩
      rw [hbz]; push_cast; rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hc]
    · rw [hq, zpow_mul]
      exact unit_zpow_mem_intAddSmulSubalgebra O (pow_ne_zero c hp.ne_zero) hc_mem q
  have hup := unit_pow_mem_intAddSmulSubalgebra_upward O hp (by omega : 1 ≤ l₂) (Or.inr hl₂)
    (hsub l₂ hl₂ hl₂_mem) ha hy hy_not hu_rep
  refine ⟨m₁, l₂, hm₁, hl₂, fun c hc n ↦ ?_⟩
  rcases le_or_gt l₂ c with hge | hlt
  · exact hup c hge n
  · rw [Nat.sub_eq_zero_of_le hlt.le, pow_zero, mul_one]
    refine hsub c hc ?_ n
    obtain ⟨b, z, hz, hbz⟩ := (mem_intAddSmulSubalgebra_iff O (p ^ l₂)).mp hl₂_mem
    refine (mem_intAddSmulSubalgebra_iff O (p ^ c)).mpr ⟨b, (p : K) ^ (l₂ - c) * z,
      O.toSubalgebra.mul_mem (O.toSubalgebra.pow_mem (O.toSubalgebra.natCast_mem p) _) hz, ?_⟩
    rw [hbz]; push_cast; rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hlt.le]

/-- **Lemma 4.2(c)** (`\label{le:order_mod_prime_power}` at $p = 2$ for all $c \ge 1$): if $l_1$
is the minimal positive period modulo $2 \mathcal{O}$ and either
$b^{l_1} \in \mathbb{Z} + 4 \mathcal{O}$ or $b^{2 l_1} \notin \mathbb{Z} + 8 \mathcal{O}$,
then $b^n \in \mathbb{Z} + 2^c \mathcal{O} \iff l_1 2^{\max(c - l_2, 0)} \mid n$ holds for **all**
$c \ge 1$. -/
theorem unit_pow_mem_intAddSmulOrder_two_pow (O : NumberFieldOrder K) {u : O.toSubalgebraˣ}
    (hu : u ∉ CommGroup.torsion O.toSubalgebraˣ) :
    ∃ l₁ : ℕ, 1 ≤ l₁ ∧
      (∀ n : ℤ, (((u ^ n : O.toSubalgebraˣ) : O.toSubalgebra) : K) ∈
        intAddSmulSubalgebra O 2 ↔ (l₁ : ℤ) ∣ n) ∧
      (((((u ^ (l₁ : ℤ) : O.toSubalgebraˣ) : O.toSubalgebra) : K) ∈
          intAddSmulSubalgebra O 4 ∨
        (((u ^ ((2 * l₁ : ℕ) : ℤ) : O.toSubalgebraˣ) : O.toSubalgebra) : K) ∉
          intAddSmulSubalgebra O 8) →
        ∃ l₂ : ℕ, 1 ≤ l₂ ∧ ∀ c : ℕ, 1 ≤ c →
          ∀ n : ℤ, (((u ^ n : O.toSubalgebraˣ) : O.toSubalgebra) : K) ∈
            intAddSmulSubalgebra O (2 ^ c) ↔ ((l₁ * 2 ^ (c - l₂) : ℕ) : ℤ) ∣ n) := by
  have hp : Nat.Prime 2 := Nat.prime_two
  obtain ⟨l₁, hl₁, hsub, hmin_iff, _⟩ := unit_pow_mem_intAddSmulSubalgebra_min_one O hp
  refine ⟨l₁, hl₁, hmin_iff, fun hnondeg ↦ ?_⟩
  obtain ⟨l₂, hl₂, hl₂_mem, a, y, hy, ha, hy_not, hu_rep⟩ :=
    prime_pow_rep_of_max_exp O hu hp hl₁ (le_refl 1) (by
      simpa using (hmin_iff l₁).mpr dvd_rfl)
  by_cases hl₂_2 : 2 ≤ l₂
  · have hup := unit_pow_mem_intAddSmulSubalgebra_upward O hp hl₂ (Or.inr hl₂_2)
      (hsub l₂ hl₂ hl₂_mem) ha hy hy_not hu_rep
    refine ⟨l₂, hl₂, fun c hc n ↦ ?_⟩
    rcases le_or_gt l₂ c with hge | hlt
    · exact hup c hge n
    · rw [Nat.sub_eq_zero_of_le hlt.le, pow_zero, mul_one]
      refine hsub c hc ?_ n
      obtain ⟨b, z, hz, hbz⟩ := (mem_intAddSmulSubalgebra_iff O (2 ^ l₂)).mp hl₂_mem
      refine (mem_intAddSmulSubalgebra_iff O (2 ^ c)).mpr ⟨b, (2 : K) ^ (l₂ - c) * z,
        O.toSubalgebra.mul_mem (O.toSubalgebra.pow_mem (O.toSubalgebra.natCast_mem 2) _) hz, ?_⟩
      rw [hbz]; push_cast; rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hlt.le]
  · have hl₂_1 : l₂ = 1 := by omega
    subst hl₂_1
    have h4_not : (((u ^ (l₁ : ℤ) : O.toSubalgebraˣ) : O.toSubalgebra) : K) ∉
        intAddSmulSubalgebra O 4 := fun h4 ↦ by
      obtain ⟨b, z, hz, hbz⟩ := (mem_intAddSmulSubalgebra_iff O 4).mp h4
      have hy2 : y ∈ intAddSmulSubalgebra O 2 :=
        mem_intAddSmulSubalgebra_of_step (by decide) hy hz (by
          have heq := hu_rep.symm.trans hbz
          push_cast at heq ⊢
          rw [show (4 : K) = (2 : K) ^ (1 + 1) by norm_num] at heq
          exact heq)
      exact hy_not hy2
    have h8_not : (((u ^ ((2 * l₁ : ℕ) : ℤ) : O.toSubalgebraˣ) : O.toSubalgebra) : K) ∉
        intAddSmulSubalgebra O 8 := hnondeg.resolve_left h4_not
    have h2l_eq : (((u ^ ((2 * l₁ : ℕ) : ℤ) : O.toSubalgebraˣ) : O.toSubalgebra) : K) =
        ((a ^ 2 : ℤ) : K) + (2 : K) ^ 2 * ((a : K) * y + y ^ 2) := by
      have hz : ((2 * l₁ : ℕ) : ℤ) = (l₁ : ℤ) * (2 : ℕ) := by push_cast; ring
      rw [hz, zpow_mul, zpow_natCast, Units.val_pow_eq_pow_val, Subalgebra.coe_pow, hu_rep]
      push_cast; ring
    have hay_mem : (a : K) * y + y ^ 2 ∈ O.toSubalgebra :=
      O.toSubalgebra.add_mem (O.toSubalgebra.mul_mem (O.toSubalgebra.intCast_mem a) hy)
        (O.toSubalgebra.pow_mem hy 2)
    have hay_not : (a : K) * y + y ^ 2 ∉ intAddSmulSubalgebra O 2 := fun hmem ↦ by
      obtain ⟨b, z, hz, hbz⟩ := (mem_intAddSmulSubalgebra_iff O 2).mp hmem
      exact h8_not ((mem_intAddSmulSubalgebra_iff O 8).mpr ⟨a ^ 2 + 4 * b, z, hz, by
        rw [h2l_eq, hbz]; push_cast; ring⟩)
    have hp_int : Prime (2 : ℤ) := Nat.prime_iff_prime_int.mp hp
    have ha2 : ¬ (2 : ℤ) ∣ a ^ 2 := fun hd ↦ ha (hp_int.dvd_of_dvd_pow hd)
    have h2l_cast : (((u ^ ((2 * l₁ : ℕ) : ℤ) : O.toSubalgebraˣ) : O.toSubalgebra) : K) =
        ((a ^ 2 : ℤ) : K) + ((2 ^ 2 : ℕ) : K) * ((a : K) * y + y ^ 2) := by
      rw [h2l_eq]; norm_cast
    have h4_iff : ∀ n : ℤ, (((u ^ n : O.toSubalgebraˣ) : O.toSubalgebra) : K) ∈
        intAddSmulSubalgebra O (2 ^ 2) ↔ ((2 * l₁ : ℕ) : ℤ) ∣ n := fun n ↦ by
      refine ⟨fun hn ↦ ?_, fun ⟨q, hq⟩ ↦ ?_⟩
      · have hn2 : (((u ^ n : O.toSubalgebraˣ) : O.toSubalgebra) : K) ∈
            intAddSmulSubalgebra O 2 := by
          obtain ⟨b, z, hz, hbz⟩ := (mem_intAddSmulSubalgebra_iff O (2 ^ 2)).mp hn
          exact (mem_intAddSmulSubalgebra_iff O 2).mpr ⟨b, 2 * z,
            O.toSubalgebra.mul_mem (O.toSubalgebra.natCast_mem 2) hz,
            by rw [hbz]; push_cast; ring⟩
        obtain ⟨m, rfl⟩ := (hmin_iff n).mp hn2
        rcases Int.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨k, by push_cast; ring⟩
        · exfalso
          have h2k_mem : (((u ^ (-(l₁ * (2 * k))) : O.toSubalgebraˣ) : O.toSubalgebra) : K) ∈
              intAddSmulSubalgebra O (2 ^ 2) := by
            rw [show -(l₁ * (2 * k)) = ((2 * l₁ : ℕ) : ℤ) * (-k) by push_cast; ring, zpow_mul]
            exact unit_zpow_mem_intAddSmulSubalgebra O (by decide)
              ((mem_intAddSmulSubalgebra_iff O (2 ^ 2)).mpr ⟨a ^ 2, _, hay_mem, h2l_cast⟩) (-k)
          have hl₁4 : (((u ^ (l₁ : ℤ) : O.toSubalgebraˣ) : O.toSubalgebra) : K) ∈
              intAddSmulSubalgebra O 4 := by
            rw [show (l₁ : ℤ) = (l₁ : ℤ) * (2 * k + 1) + -(l₁ * (2 * k)) by ring, _root_.zpow_add,
              Units.val_mul, Subalgebra.coe_mul]
            have hn4 : (((u ^ ((l₁ : ℤ) * (2 * k + 1)) : O.toSubalgebraˣ) :
                O.toSubalgebra) : K) ∈ intAddSmulSubalgebra O 4 := by simpa using hn
            have h2k4 : (((u ^ (-(l₁ * (2 * k))) : O.toSubalgebraˣ) :
                O.toSubalgebra) : K) ∈ intAddSmulSubalgebra O 4 := by simpa using h2k_mem
            exact (intAddSmulSubalgebra O 4).mul_mem hn4 h2k4
          exact h4_not hl₁4
      · rw [hq, zpow_mul]
        exact unit_zpow_mem_intAddSmulSubalgebra O (by decide)
          ((mem_intAddSmulSubalgebra_iff O (2 ^ 2)).mpr ⟨a ^ 2, _, hay_mem, h2l_cast⟩) q
    have hup := unit_pow_mem_intAddSmulSubalgebra_upward O hp
      (by norm_num : (1 : ℕ) ≤ 2) (Or.inr (le_refl 2)) h4_iff ha2 hay_mem hay_not
      (by simpa [mul_comm 2 l₁] using h2l_eq)
    refine ⟨1, le_refl 1, fun c hc n ↦ ?_⟩
    by_cases hc1 : c = 1
    · subst hc1; simpa using hmin_iff n
    · have hc2 : 2 ≤ c := by omega
      have hres := hup c hc2 n
      rwa [show 2 * l₁ * 2 ^ (c - 2) = l₁ * 2 ^ (c - 1) by
        rw [mul_comm 2 l₁, mul_assoc, ← pow_succ', show c - 2 + 1 = c - 1 by omega]] at hres

end PrimePowerPeriods

/-! ### 2. Errata Item 2: explicit counterexample to Lemma 4.2 at $p = 2, c = 1$ -/

section ErrataLemma42

private def errataExPoly : ℤ[X] := X ^ 3 - 2 * X ^ 2 - 6 * X - 1
private lemma monic_errataExPoly : errataExPoly.Monic := by rw [errataExPoly]; monicity!
private lemma natDegree_errataExPoly : errataExPoly.natDegree = 3 := by
  rw [errataExPoly]; compute_degree!
private lemma irreducible_errataExPoly_rat :
    Irreducible (errataExPoly.map (Int.castRingHom ℚ)) := by
  simpa using Monic.irreducible_map_of_natDegree_eq_three (K := ℚ)
    monic_errataExPoly natDegree_errataExPoly fun m hm ↦ by
      rw [errataExPoly] at hm; simp only [eval_sub, eval_pow, eval_X, eval_mul, eval_ofNat,
        eval_one] at hm
      have hd := Int.eq_one_or_neg_one_of_mul_eq_one
        (show m * (m ^ 2 - 2 * m - 6) = 1 by linear_combination hm)
      rcases hd with rfl | rfl <;> norm_num at hm

private def ErrataExField : Type :=
  AdjoinRoot (errataExPoly.map (Int.castRingHom ℚ))

private instance instFieldErrataExField : Field ErrataExField :=
  let _ : Fact (Irreducible (errataExPoly.map (Int.castRingHom ℚ))) :=
    ⟨irreducible_errataExPoly_rat⟩
  inferInstanceAs (Field (AdjoinRoot (errataExPoly.map (Int.castRingHom ℚ))))

private instance instCharZeroErrataExField : CharZero ErrataExField :=
  let _ : Fact (Irreducible (errataExPoly.map (Int.castRingHom ℚ))) :=
    ⟨irreducible_errataExPoly_rat⟩
  inferInstanceAs (CharZero (AdjoinRoot (errataExPoly.map (Int.castRingHom ℚ))))

private def errataExAlgEquiv :
    AdjoinRoot (errataExPoly.map (Int.castRingHom ℚ)) ≃ₐ[ℚ] ErrataExField :=
  let _ : Fact (Irreducible (errataExPoly.map (Int.castRingHom ℚ))) :=
    ⟨irreducible_errataExPoly_rat⟩
  { RingEquiv.refl _ with commutes' := fun q ↦ RingHom.congr_fun rfl q }

private instance instNumberFieldErrataExField : NumberField ErrataExField :=
  have : Module.Finite ℚ (AdjoinRoot (errataExPoly.map (Int.castRingHom ℚ))) :=
    (AdjoinRoot.powerBasis irreducible_errataExPoly_rat.ne_zero).finite
  have : FiniteDimensional ℚ ErrataExField :=
    Module.Finite.equiv errataExAlgEquiv.toLinearEquiv
  ⟨⟩

private lemma linearIndependent_one_root_sq {K : Type*} [Field K] [CharZero K]
    {f : ℤ[X]} (hf_mon : f.Monic) (hf_deg : f.natDegree = 3)
    (hirr : Irreducible (f.map (Int.castRingHom ℚ))) {θ : K} (haeval : aeval θ f = 0) :
    LinearIndependent ℚ ![1, θ, θ ^ 2] := by
  rw [Fintype.linearIndependent_iff]
  intro q hq
  let P : ℚ[X] := C (q 0) + C (q 1) * X + C (q 2) * X ^ 2
  have hP0 : aeval θ P = 0 := by
    rw [Fin.sum_univ_three] at hq
    simpa [P, Algebra.smul_def] using hq
  have hmin : minpoly ℚ θ = f.map (algebraMap ℤ ℚ) :=
    (minpoly.eq_of_irreducible_of_monic (by simpa using hirr)
      (by rwa [Polynomial.aeval_map_algebraMap]) (hf_mon.map _)).symm
  have hdvd : minpoly ℚ θ ∣ P := minpoly.dvd ℚ θ hP0
  have hP_zero : P = 0 := Polynomial.eq_zero_of_dvd_of_natDegree_lt hdvd (by
    rw [hmin, hf_mon.natDegree_map, hf_deg]
    exact lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt
      (lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt
        (by simp) (by compute_degree!)))
      (by compute_degree!)))
  have hcoeff (i : Fin 3) : P.coeff i = 0 := by rw [hP_zero, Polynomial.coeff_zero]
  intro i; fin_cases i
  · simpa [P] using hcoeff 0
  · simpa [P] using hcoeff 1
  · simpa [P] using hcoeff 2

/-- **Errata Item 2 (`\label{le:order_mod_prime_power}`, lines 808–843)**: Lemma 4.2 fails as
stated at $p = 2, c = 1$. In the monogenic cubic order $\mathcal{O} = \mathbb{Z}[\theta]$ for
$f(X) = X^3 - 2X^2 - 6X - 1$ ($\mathrm{disc}(f) = 733$, prime), the non-torsion unit $b = \theta$
has minimal positive congruence exponents $(N_1, N_2, N_3, N_4) = (3, 6, 6, 6)$, so there exist no
integers $l_1, l_2 \ge 1$ satisfying $b^n \in \mathbb{Z} + 2^c \mathcal{O} \iff
l_1 2^{\max(c - l_2, 0)} \mid n$ for all $c \ge 1$. -/
theorem errata_lemma_4_2_counterexample_p_two :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsTotallyReal K)
      (_ : Module.finrank ℚ K = 3) (O : NumberFieldOrder K) (u : O.toSubalgebraˣ),
      u ∉ CommGroup.torsion O.toSubalgebraˣ ∧
      ¬ ∃ l₁ l₂ : ℕ, 1 ≤ l₁ ∧ 1 ≤ l₂ ∧ ∀ c : ℕ, 1 ≤ c →
        ∀ n : ℤ, (((u ^ n : O.toSubalgebraˣ) : O.toSubalgebra) : K) ∈
          intAddSmulSubalgebra O (2 ^ c) ↔ ((l₁ * 2 ^ (c - l₂) : ℕ) : ℤ) ∣ n := by
  let θ : ErrataExField :=
    errataExAlgEquiv (AdjoinRoot.root (errataExPoly.map (Int.castRingHom ℚ)))
  have hθ_aevalℚ : aeval θ (errataExPoly.map (algebraMap ℤ ℚ)) = 0 := by
    dsimp [θ]
    rw [Polynomial.aeval_algHom_apply]
    simp [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have hθ_aeval : aeval θ errataExPoly = 0 := by
    rwa [Polynomial.aeval_map_algebraMap] at hθ_aevalℚ
  have hint : IsIntegral ℤ θ := ⟨errataExPoly, monic_errataExPoly, hθ_aeval⟩
  have hgen : Algebra.adjoin ℚ ({θ} : Set ErrataExField) = ⊤ := by
    let pb := AdjoinRoot.powerBasis irreducible_errataExPoly_rat.ne_zero
    rw [eq_top_iff]; intro x _
    have himg : errataExAlgEquiv (errataExAlgEquiv.symm x) ∈
        (Algebra.adjoin ℚ ({pb.gen} : Set _)).map errataExAlgEquiv.toAlgHom :=
      Subalgebra.mem_map.mpr ⟨errataExAlgEquiv.symm x, by rw [pb.adjoin_gen_eq_top]; trivial, rfl⟩
    rwa [errataExAlgEquiv.apply_symm_apply, AlgHom.map_adjoin, Set.image_singleton,
      AdjoinRoot.powerBasis_gen] at himg
  have hlind : LinearIndependent ℚ ![1, θ, θ ^ 2] :=
    linearIndependent_one_root_sq monic_errataExPoly natDegree_errataExPoly
      irreducible_errataExPoly_rat hθ_aeval
  let O := monogenicOrder θ hint hgen
  have hfin : Module.finrank ℚ ErrataExField = 3 := by
    have hf := irreducible_errataExPoly_rat.ne_zero
    rw [← errataExAlgEquiv.toLinearEquiv.finrank_eq, (AdjoinRoot.powerBasis hf).finrank,
      AdjoinRoot.powerBasis_dim, monic_errataExPoly.natDegree_map, natDegree_errataExPoly]
  have hdiscr_pos : 0 < _root_.NumberField.discr ErrataExField := by
    have hp_discr : errataExPoly.discr = 733 := by
      dsimp [errataExPoly]
      rw [Polynomial.discr_of_degree_eq_three (by compute_degree <;> norm_num)]
      norm_num [coeff_sub, coeff_X_pow, coeff_X, coeff_one, coeff_ofNat_mul]
    have hO_discr : O.discr = 733 := by
      rw [← hp_discr]
      exact monogenicOrder_discr_eq_poly_discr θ monic_errataExPoly
        irreducible_errataExPoly_rat hθ_aeval hgen hint
    have hmul := O.discr_eq_index_sq_mul
    rw [hO_discr] at hmul
    have hsq : (0 : ℤ) ≤ (O.index : ℤ) ^ 2 := sq_nonneg _
    nlinarith
  have htr : IsTotallyReal ErrataExField :=
    IsTotallyReal.of_zero_lt_discr hdiscr_pos (by rw [hfin]; norm_num)
  have hθ_mem : θ ∈ O.toSubalgebra := by
    dsimp [O]; rw [monogenicOrder_toSubalgebra]
    exact Algebra.self_mem_adjoin_singleton ℤ θ
  have hθ_cube : θ ^ 3 = 2 * θ ^ 2 + 6 * θ + 1 := by
    have h0 := hθ_aeval
    rw [show errataExPoly = X ^ 3 - 2 * X ^ 2 - 6 * X - 1 from rfl] at h0
    simp only [map_sub, map_pow, aeval_X, map_mul, map_ofNat, map_one] at h0
    linear_combination h0
  let θO : O.toSubalgebra := ⟨θ, hθ_mem⟩
  let u : O.toSubalgebraˣ := ⟨θO, θO ^ 2 - 2 * θO - 6,
    Subtype.ext (by change θ * (θ ^ 2 - 2 * θ - 6) = 1; linear_combination hθ_cube),
    Subtype.ext (by change (θ ^ 2 - 2 * θ - 6) * θ = 1; linear_combination hθ_cube)⟩
  have hu_nontors : u ∉ CommGroup.torsion O.toSubalgebraˣ := by
    let fR : ℝ → ℝ := fun x ↦ x ^ 3 - 2 * x ^ 2 - 6 * x - 1
    have hfR : ContinuousOn fR Set.univ := (by fun_prop : Continuous fR).continuousOn
    obtain ⟨r, hr, hr0⟩ := intermediate_value_Ioo (by norm_num : (3 : ℝ) ≤ 4) (hfR.mono (by simp))
      (⟨by dsimp [fR]; norm_num, by dsimp [fR]; norm_num⟩ : (0 : ℝ) ∈ Set.Ioo (fR 3) (fR 4))
    let σ : ErrataExField →+* ℝ :=
      (AdjoinRoot.lift (algebraMap ℚ ℝ) r (by
        rw [Polynomial.eval₂_map]
        have h : (algebraMap ℚ ℝ).comp (Int.castRingHom ℚ) = algebraMap ℤ ℝ := rfl
        rw [h, ← aeval_def, show errataExPoly = X ^ 3 - 2 * X ^ 2 - 6 * X - 1 from rfl]
        simp only [map_sub, map_pow, aeval_X, map_mul, map_ofNat, map_one]
        exact hr0)).comp errataExAlgEquiv.symm.toAlgHom.toRingHom
    have hσθ : σ θ = r := by simp [σ, θ]
    intro htor
    rcases isOfFinOrder_iff_pow_eq_one.mp ((CommGroup.mem_torsion _).mp htor) with ⟨k, hk, hpow⟩
    have hcoe : σ (((u ^ k : O.toSubalgebraˣ) : O.toSubalgebra) : ErrataExField) = 1 := by
      rw [hpow]; simp
    rw [Units.val_pow_eq_pow_val, Subalgebra.coe_pow, map_pow] at hcoe
    have hpow_gt : (1 : ℝ) < r ^ k := one_lt_pow₀ (by linarith [hr.1] : 1 < r) hk.ne'
    change (σ θ) ^ k = 1 at hcoe; rw [hσθ] at hcoe; linarith
  have h1_not : (((u ^ (1 : ℤ) : O.toSubalgebraˣ) : O.toSubalgebra) : ErrataExField) ∉
      intAddSmulSubalgebra O (2 ^ 1) := fun h ↦ by
    have h' : ((0 : ℤ) : ErrataExField) + ((1 : ℤ) : ErrataExField) * θ +
        ((0 : ℤ) : ErrataExField) * θ ^ 2 ∈
        intAddSmulSubalgebra (monogenicOrder θ hint hgen) (2 ^ 1) := by
      have hu1 : (((u ^ (1 : ℤ) : O.toSubalgebraˣ) : O.toSubalgebra) : ErrataExField) = θ := by
        simp [u, θO]
      rw [hu1] at h
      simpa [O] using h
    have hd := dvd_coeffs_of_cubic_basis_mem_intAddSmul monic_errataExPoly
      hint hgen hlind hθ_aeval natDegree_errataExPoly h'
    omega
  have h2_not : (((u ^ (2 : ℤ) : O.toSubalgebraˣ) : O.toSubalgebra) : ErrataExField) ∉
      intAddSmulSubalgebra O (2 ^ 1) := fun h ↦ by
    have h' : ((0 : ℤ) : ErrataExField) + ((0 : ℤ) : ErrataExField) * θ +
        ((1 : ℤ) : ErrataExField) * θ ^ 2 ∈
        intAddSmulSubalgebra (monogenicOrder θ hint hgen) (2 ^ 1) := by
      have hu2 : (((u ^ (2 : ℤ) : O.toSubalgebraˣ) : O.toSubalgebra) : ErrataExField) = θ ^ 2 := by
        simp [u, θO]
      rw [hu2] at h
      simpa [O] using h
    have hd := dvd_coeffs_of_cubic_basis_mem_intAddSmul monic_errataExPoly
      hint hgen hlind hθ_aeval natDegree_errataExPoly h'
    omega
  have h3_mem2 : (((u ^ (3 : ℤ) : O.toSubalgebraˣ) : O.toSubalgebra) : ErrataExField) ∈
      intAddSmulSubalgebra O (2 ^ 1) := by
    refine (mem_intAddSmulSubalgebra_iff O (2 ^ 1)).mpr ⟨1, 3 * θ + θ ^ 2, O.toSubalgebra.add_mem
      (O.toSubalgebra.mul_mem (O.toSubalgebra.natCast_mem 3) hθ_mem)
      (O.toSubalgebra.pow_mem hθ_mem 2), ?_⟩
    change θ ^ 3 = _; linear_combination hθ_cube
  have h3_not4 : (((u ^ (3 : ℤ) : O.toSubalgebraˣ) : O.toSubalgebra) : ErrataExField) ∉
      intAddSmulSubalgebra O (2 ^ 2) := fun h ↦ by
    have h' : ((1 : ℤ) : ErrataExField) + ((6 : ℤ) : ErrataExField) * θ +
        ((2 : ℤ) : ErrataExField) * θ ^ 2 ∈
        intAddSmulSubalgebra (monogenicOrder θ hint hgen) (2 ^ 2) := by
      have hu3 : (((u ^ (3 : ℤ) : O.toSubalgebraˣ) : O.toSubalgebra) : ErrataExField) =
          ((1 : ℤ) : ErrataExField) + ((6 : ℤ) : ErrataExField) * θ +
            ((2 : ℤ) : ErrataExField) * θ ^ 2 := by
        change θ ^ 3 = _; push_cast; linear_combination hθ_cube
      rwa [← hu3]
    have hd := dvd_coeffs_of_cubic_basis_mem_intAddSmul monic_errataExPoly
      hint hgen hlind hθ_aeval natDegree_errataExPoly h'
    norm_num at hd
  have h6_eq : θ ^ 6 = 33 + 208 * θ + 128 * θ ^ 2 := by
    have h4 : θ ^ 4 = 2 * θ ^ 3 + 6 * θ ^ 2 + θ := by linear_combination θ * hθ_cube
    have h5 : θ ^ 5 = 2 * θ ^ 4 + 6 * θ ^ 3 + θ ^ 2 := by linear_combination θ * h4
    have h6 : θ ^ 6 = 2 * θ ^ 5 + 6 * θ ^ 4 + θ ^ 3 := by linear_combination θ * h5
    linear_combination h6 + 2 * h5 + 10 * h4 + 33 * hθ_cube
  have h6_mem16 : (((u ^ (6 : ℤ) : O.toSubalgebraˣ) : O.toSubalgebra) : ErrataExField) ∈
      intAddSmulSubalgebra O (2 ^ 4) := by
    refine (mem_intAddSmulSubalgebra_iff O (2 ^ 4)).mpr
      ⟨33, 13 * θ + 8 * θ ^ 2, O.toSubalgebra.add_mem
        (O.toSubalgebra.mul_mem (O.toSubalgebra.natCast_mem 13) hθ_mem)
        (O.toSubalgebra.mul_mem (O.toSubalgebra.natCast_mem 8) (O.toSubalgebra.pow_mem hθ_mem 2)),
        ?_⟩
    change θ ^ 6 = _; linear_combination h6_eq
  have h6_mem8 : (((u ^ (6 : ℤ) : O.toSubalgebraˣ) : O.toSubalgebra) : ErrataExField) ∈
      intAddSmulSubalgebra O (2 ^ 3) := by
    obtain ⟨a, y, hy, hay⟩ := (mem_intAddSmulSubalgebra_iff O (2 ^ 4)).mp h6_mem16
    exact (mem_intAddSmulSubalgebra_iff O (2 ^ 3)).mpr
      ⟨a, 2 * y, O.toSubalgebra.mul_mem (O.toSubalgebra.natCast_mem 2) hy,
        by rw [hay]; push_cast; ring⟩
  refine ⟨ErrataExField, instFieldErrataExField, instNumberFieldErrataExField, htr, hfin,
    O, u, hu_nontors, ?_⟩
  rintro ⟨l₁, l₂, hl₁, hl₂, hiff⟩
  have h3d : (l₁ : ℤ) ∣ 3 := by
    have h := (hiff 1 (le_refl 1) 3).mp h3_mem2
    rwa [Nat.sub_eq_zero_of_le hl₂, pow_zero, mul_one] at h
  have hl₁_le : l₁ ≤ 3 := Int.ofNat_le.mp (Int.le_of_dvd (by decide) h3d)
  have h1d : ¬ (l₁ : ℤ) ∣ 1 := fun hd ↦ h1_not ((hiff 1 (le_refl 1) 1).mpr (by
    rw [Nat.sub_eq_zero_of_le hl₂, pow_zero, mul_one]; exact hd))
  have h2d : ¬ (l₁ : ℤ) ∣ 2 := fun hd ↦ h2_not ((hiff 1 (le_refl 1) 2).mpr (by
    rw [Nat.sub_eq_zero_of_le hl₂, pow_zero, mul_one]; exact hd))
  have hl₁_3 : l₁ = 3 := by
    rcases (show l₁ = 1 ∨ l₁ = 2 ∨ l₁ = 3 by omega) with rfl | rfl | rfl <;>
      first | exact (h1d dvd_rfl).elim | exact (h2d dvd_rfl).elim | rfl
  subst hl₁_3
  have h6d8 : ((3 * 2 ^ (3 - l₂) : ℕ) : ℤ) ∣ 6 := (hiff 3 (by decide) 6).mp h6_mem8
  have hpow_le : 2 ^ (3 - l₂) ≤ 2 := by
    have hle : 3 * 2 ^ (3 - l₂) ≤ 6 :=
      Int.ofNat_le.mp (Int.le_of_dvd (by decide : (0 : ℤ) < 6) h6d8)
    exact Nat.le_of_mul_le_mul_left hle (by decide)
  have hl₂_ge : 2 ≤ l₂ := by
    by_contra hlt; have hl₂_1 : l₂ = 1 := by omega
    rw [hl₂_1] at hpow_le; norm_num at hpow_le
  have h3_dvd4 : ((3 * 2 ^ (2 - l₂) : ℕ) : ℤ) ∣ 3 := by
    rw [Nat.sub_eq_zero_of_le hl₂_ge, pow_zero, mul_one]; exact dvd_rfl
  exact h3_not4 ((hiff 2 (by decide) 3).mpr h3_dvd4)

end ErrataLemma42
end Papers.arxiv_2502_12754
