module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuto Nogata, "Non-isomorphic metacyclic
   $p$-groups of split type with the same group zeta function", arXiv:2512.24546,
   https://arxiv.org/abs/2512.24546v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Extended $p$-Adic Valuations and the Lifting the Exponent Lemma

This module formalizes the extended $p$-adic valuation
$v_p : \mathbb{Z} \to \mathbb{N} \cup \{\infty\}$ (with $v_p(0) = \infty$), the Lifting the
Exponent (LTE) Lemma for odd primes and $p = 2$, and the modular $2$-adic valuation lemmas used in
Nogata (`arXiv:2512.24546`).

## Main declarations

* `Papers.arxiv_2512_24546.extPadicVal`: extended $p$-adic valuation
  $v_p(d) \in \mathbb{N}_\infty$ with $v_p(0) = \top$.
* `Papers.arxiv_2512_24546.extPadicVal_pow_sub_pow_of_odd`: LTE for odd primes $p$ on $x^n - y^n$.
* `Papers.arxiv_2512_24546.extPadicVal_two_pow_sub_pow_of_odd_exp`: LTE for $p = 2$ and odd $n$.
* `Papers.arxiv_2512_24546.extPadicVal_two_pow_sub_pow_of_even_exp`: LTE for $p = 2$ and even $n$.
* `Papers.arxiv_2512_24546.padicValInt_two_sub_one_eq_one_of_two_le_add_one`: for odd $k$,
  $v_2(k + 1) \ge 2$ implies $v_2(k - 1) = 1$.
* `Papers.arxiv_2512_24546.padicValInt_two_add_one_of_modEq`: if $0 \le u < 2^r$ and
  $u \equiv x \pmod{2^r}$, then $v_2(u + 1) = \min(r, v_2(x + 1))$.

## Source correspondence

* `main.tex` (`arXiv:2512.24546`):
  * Section 2, Definition 2.1:
    `extPadicVal` ($v_p(0) := \infty$).
  * Section 2, Lemma 2.11 (`\label{lem:LTElemma}`, citing Andreescu 2011):
    `extPadicVal_pow_sub_pow_of_odd`, `extPadicVal_two_pow_sub_pow_of_odd_exp`,
    `extPadicVal_two_pow_sub_pow_of_even_exp`.
  * Section 3, Eq. (3.11):
    `padicValInt_two_add_one_of_modEq`, `extPadicVal_two_add_one_of_modEq`.
  * Section 3, Lemma 3.5:
    `padicValInt_two_sub_one_eq_one_of_two_le_add_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_24546

/-- Extended $p$-adic valuation $v_p(d) \in \mathbb{N}_\infty$ on $\mathbb{Z}$, with the convention
$v_p(0) = \top$. -/
noncomputable def extPadicVal (p : ℕ) (d : ℤ) : ℕ∞ :=
  if d = 0 then ⊤ else (padicValInt p d : ℕ∞)

/-- Unfolding equation for `extPadicVal`. -/
theorem extPadicVal_def (p : ℕ) (d : ℤ) :
    extPadicVal p d = if d = 0 then ⊤ else (padicValInt p d : ℕ∞) := rfl

/-- At `d = 0`, `extPadicVal p 0 = ⊤`. -/
@[simp, grind =]
theorem extPadicVal_zero (p : ℕ) : extPadicVal p 0 = ⊤ := rfl

/-- For nonzero `d : ℤ`, `extPadicVal p d` casts `padicValInt p d` to `ℕ∞`. -/
@[simp, grind =]
theorem extPadicVal_of_ne_zero (p : ℕ) {d : ℤ} (hd : d ≠ 0) :
    extPadicVal p d = (padicValInt p d : ℕ∞) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hd

/-- `extPadicVal p d = ⊤` if and only if `d = 0`. -/
@[simp, grind =]
theorem extPadicVal_eq_top_iff (p : ℕ) (d : ℤ) : extPadicVal p d = ⊤ ↔ d = 0 := by
  rw [extPadicVal_def]
  split_ifs with hd <;> simp [hd]

/-- `extPadicVal p d` is invariant under negation. -/
@[simp, grind =]
theorem extPadicVal_neg (p : ℕ) (d : ℤ) : extPadicVal p (-d) = extPadicVal p d := by
  by_cases hd : d = 0
  · simp [hd]
  · have hneg : -d ≠ 0 := neg_ne_zero.mpr hd
    rw [extPadicVal_of_ne_zero p hneg, extPadicVal_of_ne_zero p hd, Nat.cast_inj]
    simp [padicValInt]

/-- Multiplicativity of `extPadicVal` for prime `p`. -/
theorem extPadicVal_mul {p : ℕ} [hp : Fact p.Prime] {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    extPadicVal p (a * b) = extPadicVal p a + extPadicVal p b := by
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  rw [extPadicVal_of_ne_zero p hab, extPadicVal_of_ne_zero p ha, extPadicVal_of_ne_zero p hb,
    padicValInt.mul ha hb, Nat.cast_add]

/-- Lower bound characterization `(k : ℕ∞) ≤ extPadicVal p d` via divisibility `(p : ℤ) ^ k ∣ d`. -/
theorem le_extPadicVal_iff_dvd {p : ℕ} [hp : Fact p.Prime] (k : ℕ) (d : ℤ) :
    (k : ℕ∞) ≤ extPadicVal p d ↔ (p : ℤ) ^ k ∣ d := by
  by_cases hd : d = 0
  · simp [hd]
  · rw [extPadicVal_of_ne_zero p hd, Nat.cast_le, padicValInt_dvd_iff]
    simp [hd]

private lemma padicValInt_le_iff_dvd_of_ne_zero {p : ℕ} [hp : Fact p.Prime] {d : ℤ} (hd : d ≠ 0)
    (k : ℕ) : k ≤ padicValInt p d ↔ (p : ℤ) ^ k ∣ d := by
  rw [padicValInt_dvd_iff]
  simp [hd]

private lemma prime_natCast_of_prime {p : ℕ} (hp : p.Prime) : Prime (p : ℤ) :=
  Nat.prime_iff_prime_int.mp hp

private lemma pow_sub_pow_eq_sub_mul_geom (x y : ℤ) (n : ℕ) :
    x ^ n - y ^ n = (x - y) * ∑ i ∈ Finset.range n, x ^ (n - 1 - i) * y ^ i := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
    have hshift : ∑ i ∈ Finset.range k, x ^ (k - i) * y ^ i =
        x * ∑ i ∈ Finset.range k, x ^ (k - 1 - i) * y ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_lt : i < k := Finset.mem_range.mp hi
      rw [← mul_assoc, ← pow_succ', show k - 1 - i + 1 = k - i by omega]
    rw [hshift, mul_add, ← mul_assoc, mul_comm (x - y) x, mul_assoc x, ← ih]
    ring

private lemma geom_sum_modEq_mul_pow {p : ℕ} {x y : ℤ} (hxy : (p : ℤ) ∣ x - y) (n : ℕ) :
    (∑ i ∈ Finset.range n, x ^ (n - 1 - i) * y ^ i : ℤ) ≡
      (n : ℤ) * x ^ (n - 1) [ZMOD p] := by
  have hxy_mod : y ≡ x [ZMOD p] := Int.modEq_iff_dvd.mpr hxy
  have hsum : ∀ m : ℕ, m ≤ n →
      (∑ i ∈ Finset.range m, x ^ (n - 1 - i) * y ^ i : ℤ) ≡
        ∑ _i ∈ Finset.range m, x ^ (n - 1) [ZMOD p] := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hpow : x ^ (n - 1 - m) * y ^ m ≡ x ^ (n - 1 - m) * x ^ m [ZMOD p] :=
        Int.ModEq.mul_left _ (hxy_mod.pow m)
      rw [← pow_add, show n - 1 - m + m = n - 1 by omega] at hpow
      exact (ih (by omega)).add hpow
  simpa using hsum n le_rfl

private lemma padicValInt_geom_sum_eq_zero_of_coprime {p : ℕ} (hp : p.Prime) {x y : ℤ}
    (hxy : (p : ℤ) ∣ x - y) (hx : ¬ (p : ℤ) ∣ x) {n : ℕ} (hcop : Nat.Coprime n p) :
    padicValInt p (∑ i ∈ Finset.range n, x ^ (n - 1 - i) * y ^ i) = 0 := by
  have hp_int := prime_natCast_of_prime hp
  have hmod := geom_sum_modEq_mul_pow (p := p) hxy n
  have hndvd : ¬ (p : ℤ) ∣ ∑ i ∈ Finset.range n, x ^ (n - 1 - i) * y ^ i := by
    intro hdvd
    have h0 : (∑ i ∈ Finset.range n, x ^ (n - 1 - i) * y ^ i : ℤ) ≡ 0 [ZMOD p] :=
      Int.modEq_zero_iff_dvd.mpr hdvd
    have hnx : (p : ℤ) ∣ (n : ℤ) * x ^ (n - 1) := Int.modEq_zero_iff_dvd.mp (hmod.symm.trans h0)
    rcases hp_int.dvd_mul.mp hnx with hpn | hpx
    · have hp_dvd_n : p ∣ n := Int.ofNat_dvd.mp hpn
      exact hp.not_dvd_one (hcop.symm.dvd_of_dvd_mul_left (dvd_mul_of_dvd_left hp_dvd_n 1))
    · exact hx (hp_int.dvd_of_dvd_pow hpx)
  exact padicValInt.eq_zero_of_not_dvd hndvd

private lemma padicValInt_pow_prime_sub_pow_prime_of_odd {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {x y : ℤ} (hxy_ne : x ≠ y) (hxy : (p : ℤ) ∣ x - y) (hx : ¬ (p : ℤ) ∣ x) :
    padicValInt p (x ^ p - y ^ p) = padicValInt p (x - y) + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_pos : 0 < p := hp.pos
  obtain ⟨d, hd⟩ := hxy
  have hy : y = x + -(p : ℤ) * d := by linear_combination -hd
  have hsub_ne : x - y ≠ 0 := sub_ne_zero.mpr hxy_ne
  have hd_ne : d ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hd
    exact hsub_ne hd
  set tail : ℤ := ∑ j ∈ Finset.Ico 2 (p + 1),
    (-1 : ℤ) ^ (j + 1) * (p.choose j : ℤ) * x ^ (p - j) * ((p : ℤ) ^ (j - 1) * d ^ (j - 1))
  have hbinom : x ^ p - y ^ p = (p : ℤ) * d * ((p : ℤ) * x ^ (p - 1) + tail) := by
    rw [hy, add_pow]
    have hsplit : ∑ m ∈ Finset.range (p + 1),
        x ^ m * (-(p : ℤ) * d) ^ (p - m) * (p.choose m : ℤ) =
        x ^ p + (-1 : ℤ) * (p : ℤ) * d * ((p : ℤ) * x ^ (p - 1)) +
          ∑ m ∈ Finset.range (p - 1),
            x ^ m * (-(p : ℤ) * d) ^ (p - m) * (p.choose m : ℤ) := by
      have hp1 : p + 1 = (p - 1) + 1 + 1 := by omega
      rw [hp1, Finset.sum_range_succ, Finset.sum_range_succ]
      have h1 : p - ((p - 1) + 1) = 0 := by omega
      have h2 : p - (p - 1) = 1 := by omega
      have h3 : (p - 1) + 1 = p := by omega
      have hchoose : p.choose (p - 1) = p := by
        rw [Nat.choose_symm (by omega : 1 ≤ p), Nat.choose_one_right]
      rw [h1, h2, h3, Nat.choose_self, hchoose]
      push_cast
      ring
    rw [hsplit]
    have hsum_eq :
        -(∑ m ∈ Finset.range (p - 1), x ^ m * (-(p : ℤ) * d) ^ (p - m) * (p.choose m : ℤ)) =
          (p : ℤ) * d * tail := by
      dsimp only [tail]
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_nbij (fun m ↦ p - m)
        (fun m hm ↦ Finset.mem_Ico.mpr ⟨by have h := Finset.mem_range.mp hm; omega, by omega⟩)
        (fun m₁ hm₁ m₂ hm₂ h ↦ by
          dsimp only at h
          have h1 := Finset.mem_range.mp hm₁
          have h2 := Finset.mem_range.mp hm₂
          omega)
        (fun j hj ↦ ⟨p - j, Finset.mem_range.mpr (by have h := Finset.mem_Ico.mp hj; omega), by
          dsimp only
          have h := Finset.mem_Ico.mp hj; omega⟩)
        (fun m hm ↦ ?_)
      have hm_lt : m < p - 1 := Finset.mem_range.mp hm
      set j : ℕ := p - m
      have hj2 : 2 ≤ j := by omega
      have hpm : p - j = m := by omega
      rw [hpm, Nat.choose_symm (by omega : m ≤ p)]
      have hneg : (-(p : ℤ) * d) ^ j = (-1 : ℤ) ^ j * ((p : ℤ) ^ j * d ^ j) := by
        rw [show -(p : ℤ) * d = (-1 : ℤ) * ((p : ℤ) * d) by ring, mul_pow, mul_pow]
      have hpj : (p : ℤ) ^ j = (p : ℤ) * (p : ℤ) ^ (j - 1) := by
        conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ']
      have hdj : d ^ j = d * d ^ (j - 1) := by
        conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ']
      rw [hneg, hpj, hdj, show (-1 : ℤ) ^ (j + 1) = -((-1 : ℤ) ^ j) by rw [pow_succ]; ring]
      ring
    calc x ^ p - (x ^ p + (-1 : ℤ) * (p : ℤ) * d * ((p : ℤ) * x ^ (p - 1)) +
          ∑ m ∈ Finset.range (p - 1), x ^ m * (-(p : ℤ) * d) ^ (p - m) * (p.choose m : ℤ))
        = (p : ℤ) * d * ((p : ℤ) * x ^ (p - 1)) +
            -(∑ m ∈ Finset.range (p - 1),
              x ^ m * (-(p : ℤ) * d) ^ (p - m) * (p.choose m : ℤ)) := by ring
      _ = (p : ℤ) * d * ((p : ℤ) * x ^ (p - 1) + tail) := by rw [hsum_eq]; ring
  set S : ℤ := (p : ℤ) * x ^ (p - 1) + tail
  have hp2_dvd_tail : (p : ℤ) ^ 2 ∣ tail := by
    refine Finset.dvd_sum fun j hj ↦ ?_
    obtain ⟨hj2, hjp⟩ := Finset.mem_Ico.mp hj
    rcases eq_or_lt_of_le hj2 with rfl | hj3
    · have hp_dvd_c : (p : ℤ) ∣ (p.choose 2 : ℤ) :=
        Int.ofNat_dvd.mpr (hp.dvd_choose_self (by omega) (by omega))
      obtain ⟨c, hc⟩ := hp_dvd_c
      refine ⟨(-1 : ℤ) ^ 3 * c * x ^ (p - 2) * d ^ 1, ?_⟩
      rw [hc, show 2 - 1 = 1 by decide, pow_one]
      ring
    · have hp2_dvd_pow : (p : ℤ) ^ 2 ∣ (p : ℤ) ^ (j - 1) := pow_dvd_pow (p : ℤ) (by omega)
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hp2_dvd_pow _) _
  have hx0 : x ≠ 0 := fun h0 ↦ hx (h0 ▸ dvd_zero _)
  have hp_self : padicValInt p (p : ℤ) = 1 := by
    rw [padicValInt.of_nat]
    exact Nat.multiplicity_self hp.one_lt
  have hpx_ne : (p : ℤ) * x ^ (p - 1) ≠ 0 :=
    mul_ne_zero (Int.natCast_ne_zero.mpr hp.ne_zero) (pow_ne_zero _ hx0)
  have hpx_val : padicValInt p ((p : ℤ) * x ^ (p - 1)) = 1 := by
    have hpow_val : padicValInt p (x ^ (p - 1)) = (p - 1) * padicValInt p x := by
      induction (p - 1) with
      | zero => simp [padicValInt]
      | succ k ihk =>
        rw [pow_succ, padicValInt.mul (pow_ne_zero _ hx0) hx0, ihk]
        ring
    rw [padicValInt.mul (Int.natCast_ne_zero.mpr hp.ne_zero) (pow_ne_zero _ hx0),
      hp_self, hpow_val, padicValInt.eq_zero_of_not_dvd hx, mul_zero, add_zero]
  have hS_ne : S ≠ 0 := by
    intro hS0
    have hp2_dvd_px : (p : ℤ) ^ 2 ∣ (p : ℤ) * x ^ (p - 1) := by
      have h1 : (p : ℤ) * x ^ (p - 1) = -tail := by
        dsimp only [S] at hS0
        linear_combination hS0
      rw [h1]
      exact dvd_neg.mpr hp2_dvd_tail
    have hle := (padicValInt_le_iff_dvd_of_ne_zero hpx_ne 2).mpr hp2_dvd_px
    omega
  have hS_val : padicValInt p S = 1 := by
    refine le_antisymm ?_ ?_
    · by_contra hgt
      have hp2_dvd_S : (p : ℤ) ^ 2 ∣ S :=
        (padicValInt_le_iff_dvd_of_ne_zero hS_ne 2).mp (by omega)
      have hp2_dvd_px : (p : ℤ) ^ 2 ∣ (p : ℤ) * x ^ (p - 1) := by
        have h1 : (p : ℤ) * x ^ (p - 1) = S - tail := by dsimp only [S]; ring
        rw [h1]
        exact dvd_sub hp2_dvd_S hp2_dvd_tail
      have hle := (padicValInt_le_iff_dvd_of_ne_zero hpx_ne 2).mpr hp2_dvd_px
      omega
    · have hp_dvd_S : (p : ℤ) ^ 1 ∣ S := by
        rw [pow_one]
        exact dvd_add (dvd_mul_right _ _) (dvd_trans (dvd_pow_self (p : ℤ) (by decide : 2 ≠ 0))
          hp2_dvd_tail)
      exact (padicValInt_le_iff_dvd_of_ne_zero hS_ne 1).mpr hp_dvd_S
  rw [hbinom, mul_assoc, padicValInt.mul (Int.natCast_ne_zero.mpr hp.ne_zero)
    (mul_ne_zero hd_ne hS_ne), padicValInt.mul hd_ne hS_ne, hp_self, hS_val, hd,
    padicValInt.mul (Int.natCast_ne_zero.mpr hp.ne_zero) hd_ne, hp_self]
  omega

private lemma padicValInt_pow_prime_pow_sub_pow_prime_pow_of_odd {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) {x y : ℤ} (hxy_ne : x ≠ y) (hxy : (p : ℤ) ∣ x - y) (hx : ¬ (p : ℤ) ∣ x)
    (a : ℕ) :
    padicValInt p (x ^ (p ^ a) - y ^ (p ^ a)) = padicValInt p (x - y) + a := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_int := prime_natCast_of_prime hp
  induction a with
  | zero => simp
  | succ a ih =>
    have hxy_a : (p : ℤ) ∣ x ^ (p ^ a) - y ^ (p ^ a) :=
      dvd_trans hxy (sub_dvd_pow_sub_pow x y (p ^ a))
    have hx_a : ¬ (p : ℤ) ∣ x ^ (p ^ a) := fun h ↦ hx (hp_int.dvd_of_dvd_pow h)
    have hne_a : x ^ (p ^ a) ≠ y ^ (p ^ a) := by
      intro heq
      have h0 : x ^ (p ^ a) - y ^ (p ^ a) = 0 := sub_eq_zero.mpr heq
      rw [h0, padicValInt.zero] at ih
      have hpos : 1 ≤ padicValInt p (x - y) :=
        (padicValInt_le_iff_dvd_of_ne_zero (sub_ne_zero.mpr hxy_ne) 1).mpr (by simpa using hxy)
      omega
    rw [pow_succ, pow_mul, pow_mul,
      padicValInt_pow_prime_sub_pow_prime_of_odd hp hp2 hne_a hxy_a hx_a, ih]
    omega

/-- **Lifting the Exponent Lemma (odd prime case)**: for an odd prime $p$, integers $x, y$, and
$n \ge 1$ with $p \mid (x - y)$, $p \nmid x$, and $p \nmid y$,
$$v_p(x^n - y^n) = v_p(x - y) + v_p(n)$$
in $\mathbb{N}_\infty$ (including when $x = y$, where both sides are $\top$). -/
theorem extPadicVal_pow_sub_pow_of_odd {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {x y : ℤ}
    (hxy : (p : ℤ) ∣ x - y) (hx : ¬ (p : ℤ) ∣ x) {n : ℕ} (hn : 1 ≤ n) :
    extPadicVal p (x ^ n - y ^ n) = extPadicVal p (x - y) + (padicValNat p n : ℕ∞) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_int := prime_natCast_of_prime hp
  by_cases hxy_eq : x = y
  · subst hxy_eq
    simp
  · have hn0 : n ≠ 0 := by omega
    set a : ℕ := padicValNat p n
    set m : ℕ := Nat.divMaxPow n p
    have hm_mul : m * p ^ a = n := Nat.divMaxPow_mul_pow_padicValNat p n
    have hcop : Nat.Coprime m p := by
      rw [Nat.coprime_comm]
      exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_divMaxPow hp.one_lt hn0)
    have hxy_a : (p : ℤ) ∣ x ^ (p ^ a) - y ^ (p ^ a) :=
      dvd_trans hxy (sub_dvd_pow_sub_pow x y (p ^ a))
    have hx_a : ¬ (p : ℤ) ∣ x ^ (p ^ a) := fun h ↦ hx (hp_int.dvd_of_dvd_pow h)
    have hne_a : x ^ (p ^ a) ≠ y ^ (p ^ a) := by
      intro heq
      have hval := padicValInt_pow_prime_pow_sub_pow_prime_pow_of_odd hp hp2 hxy_eq hxy hx a
      rw [sub_eq_zero.mpr heq, padicValInt.zero] at hval
      have hpos : 1 ≤ padicValInt p (x - y) :=
        (padicValInt_le_iff_dvd_of_ne_zero (sub_ne_zero.mpr hxy_eq) 1).mpr (by simpa using hxy)
      omega
    have hgeom0 := padicValInt_geom_sum_eq_zero_of_coprime hp hxy_a hx_a hcop
    have hgeom_ne :
        (∑ i ∈ Finset.range m, (x ^ (p ^ a)) ^ (m - 1 - i) * (y ^ (p ^ a)) ^ i) ≠ 0 := by
      intro h0
      have hmod := geom_sum_modEq_mul_pow (p := p) hxy_a m
      rw [h0] at hmod
      have hdvd : (p : ℤ) ∣ (m : ℤ) * (x ^ (p ^ a)) ^ (m - 1) := Int.modEq_zero_iff_dvd.mp hmod.symm
      rcases hp_int.dvd_mul.mp hdvd with hpm | hpx
      · exact hp.not_dvd_one (hcop.symm.dvd_of_dvd_mul_left (dvd_mul_of_dvd_left
          (Int.ofNat_dvd.mp hpm) 1))
      · exact hx_a (hp_int.dvd_of_dvd_pow hpx)
    have hxn_ne : x ^ n - y ^ n ≠ 0 := by
      rw [← hm_mul, mul_comm, pow_mul, pow_mul, pow_sub_pow_eq_sub_mul_geom]
      exact mul_ne_zero (sub_ne_zero.mpr hne_a) hgeom_ne
    rw [extPadicVal_of_ne_zero p hxn_ne, extPadicVal_of_ne_zero p (sub_ne_zero.mpr hxy_eq),
      ← Nat.cast_add, Nat.cast_inj, ← hm_mul, mul_comm, pow_mul, pow_mul,
      pow_sub_pow_eq_sub_mul_geom, padicValInt.mul (sub_ne_zero.mpr hne_a) hgeom_ne, hgeom0,
      add_zero, padicValInt_pow_prime_pow_sub_pow_prime_pow_of_odd hp hp2 hxy_eq hxy hx a]

/-- **Lifting the Exponent Lemma ($p = 2$, odd exponent)**: for odd integers $x, y$ and odd
$n \ge 1$, $v_2(x^n - y^n) = v_2(x - y)$ in $\mathbb{N}_\infty$. -/
theorem extPadicVal_two_pow_sub_pow_of_odd_exp {x y : ℤ} (hx : Odd x) (hy : Odd y)
    {n : ℕ} (hn_odd : Odd n) :
    extPadicVal 2 (x ^ n - y ^ n) = extPadicVal 2 (x - y) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2_int := prime_natCast_of_prime Nat.prime_two
  by_cases hxy_eq : x = y
  · subst hxy_eq; simp
  · have hxy_dvd : (2 : ℤ) ∣ x - y := by
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a - b, by ring⟩
    have hx_ndvd : ¬ (2 : ℤ) ∣ x := by
      obtain ⟨a, rfl⟩ := hx
      omega
    have hcop : Nat.Coprime n 2 := hn_odd.coprime_two_right
    have hgeom0 := padicValInt_geom_sum_eq_zero_of_coprime Nat.prime_two hxy_dvd hx_ndvd hcop
    have hgeom_ne : (∑ i ∈ Finset.range n, x ^ (n - 1 - i) * y ^ i) ≠ 0 := by
      intro h0
      have hmod := geom_sum_modEq_mul_pow (p := 2) hxy_dvd n
      rw [h0] at hmod
      have hdvd : (2 : ℤ) ∣ (n : ℤ) * x ^ (n - 1) := Int.modEq_zero_iff_dvd.mp hmod.symm
      rcases h2_int.dvd_mul.mp hdvd with h2n | h2x
      · obtain ⟨k, rfl⟩ := hn_odd
        omega
      · exact hx_ndvd (h2_int.dvd_of_dvd_pow h2x)
    have hxn_ne : x ^ n - y ^ n ≠ 0 := by
      rw [pow_sub_pow_eq_sub_mul_geom]
      exact mul_ne_zero (sub_ne_zero.mpr hxy_eq) hgeom_ne
    rw [extPadicVal_of_ne_zero 2 hxn_ne, extPadicVal_of_ne_zero 2 (sub_ne_zero.mpr hxy_eq),
      Nat.cast_inj, pow_sub_pow_eq_sub_mul_geom,
      padicValInt.mul (sub_ne_zero.mpr hxy_eq) hgeom_ne, hgeom0, add_zero]

private lemma padicValInt_two_pow_two_pow_add_pow_two_pow {x y : ℤ} (hx : Odd x) (hy : Odd y)
    {a : ℕ} (ha : 1 ≤ a) :
    padicValInt 2 (x ^ (2 ^ a) + y ^ (2 ^ a)) = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hmod4 : (4 : ℤ) ∣ x ^ (2 ^ a) + y ^ (2 ^ a) - 2 := by
    have hsq_mod4 : ∀ z : ℤ, Odd z → (4 : ℤ) ∣ z ^ 2 - 1 := by
      rintro z ⟨c, rfl⟩
      exact ⟨c ^ 2 + c, by ring⟩
    have ha_pow : 2 ^ a = 2 * 2 ^ (a - 1) := by
      conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ']
    have hx4 : (4 : ℤ) ∣ x ^ (2 ^ a) - 1 := by
      rw [ha_pow, mul_comm, pow_mul]
      exact hsq_mod4 _ hx.pow
    have hy4 : (4 : ℤ) ∣ y ^ (2 ^ a) - 1 := by
      rw [ha_pow, mul_comm, pow_mul]
      exact hsq_mod4 _ hy.pow
    have hsum := dvd_add hx4 hy4
    convert hsum using 1
    ring
  obtain ⟨q, hq⟩ := hmod4
  have hne0 : x ^ (2 ^ a) + y ^ (2 ^ a) ≠ 0 := by omega
  set v := padicValInt 2 (x ^ (2 ^ a) + y ^ (2 ^ a))
  refine le_antisymm ?_ ?_
  · by_contra hgt
    have hv2 : 2 ≤ v := by omega
    have h4 : (2 : ℤ) ^ 2 ∣ x ^ (2 ^ a) + y ^ (2 ^ a) :=
      (padicValInt_le_iff_dvd_of_ne_zero hne0 2).mp hv2
    obtain ⟨r, hr⟩ := h4
    omega
  · have h2 : (2 : ℤ) ^ 1 ∣ x ^ (2 ^ a) + y ^ (2 ^ a) := ⟨2 * q + 1, by linear_combination hq⟩
    exact (padicValInt_le_iff_dvd_of_ne_zero hne0 1).mpr h2

private lemma extPadicVal_two_pow_two_pow_sub_pow_two_pow {x y : ℤ} (hx : Odd x) (hy : Odd y)
    {a : ℕ} (ha : 1 ≤ a) :
    extPadicVal 2 (x ^ (2 ^ a) - y ^ (2 ^ a)) =
      extPadicVal 2 (x - y) + extPadicVal 2 (x + y) + ((a - 1 : ℕ) : ℕ∞) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  induction b with
  | zero =>
    simp only [zero_add, pow_one, Nat.sub_self, Nat.cast_zero, add_zero]
    have hsq : x ^ 2 - y ^ 2 = (x - y) * (x + y) := by ring
    rw [hsq]
    by_cases hsub : x - y = 0
    · simp [hsub]
    · by_cases hadd : x + y = 0
      · simp [hadd]
      · exact extPadicVal_mul hsub hadd
  | succ b ih =>
    have hb1 : 1 ≤ b + 1 := by omega
    have hfac : x ^ (2 ^ (b + 1 + 1)) - y ^ (2 ^ (b + 1 + 1)) =
        (x ^ (2 ^ (b + 1)) - y ^ (2 ^ (b + 1))) * (x ^ (2 ^ (b + 1)) + y ^ (2 ^ (b + 1))) := by
      rw [pow_succ, pow_mul, pow_mul]
      ring
    have hadd_val := padicValInt_two_pow_two_pow_add_pow_two_pow hx hy hb1
    have hadd_ne : x ^ (2 ^ (b + 1)) + y ^ (2 ^ (b + 1)) ≠ 0 := by
      intro h0
      rw [h0, padicValInt.zero] at hadd_val
      omega
    rw [hfac]
    by_cases hsub : x ^ (2 ^ (b + 1)) - y ^ (2 ^ (b + 1)) = 0
    · have ih_b := ih hb1
      rw [hsub, extPadicVal_zero] at ih_b
      simp only [Nat.add_sub_cancel] at ih_b
      simp only [hsub, zero_mul, extPadicVal_zero, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      rw [← add_assoc, ← ih_b]
      simp
    · rw [extPadicVal_mul hsub hadd_ne, ih hb1, extPadicVal_of_ne_zero 2 hadd_ne, hadd_val]
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      rw [add_assoc]

/-- **Lifting the Exponent Lemma ($p = 2$, even exponent)**: for odd integers $x, y$ and even
$n \ge 1$,
$$v_2(x^n - y^n) = v_2(x - y) + v_2(x + y) + v_2(n) - 1$$
in $\mathbb{N}_\infty$. -/
theorem extPadicVal_two_pow_sub_pow_of_even_exp {x y : ℤ} (hx : Odd x) (hy : Odd y)
    {n : ℕ} (hn : 1 ≤ n) (hn_even : Even n) :
    extPadicVal 2 (x ^ n - y ^ n) =
      extPadicVal 2 (x - y) + extPadicVal 2 (x + y) + ((padicValNat 2 n - 1 : ℕ) : ℕ∞) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hn0 : n ≠ 0 := by omega
  set a : ℕ := padicValNat 2 n
  set m : ℕ := Nat.divMaxPow n 2
  have hm_mul : m * 2 ^ a = n := Nat.divMaxPow_mul_pow_padicValNat 2 n
  have ha1 : 1 ≤ a := by
    obtain ⟨k, rfl⟩ := hn_even
    have hk0 : k + k ≠ 0 := by omega
    have h2 : 2 ^ 1 ∣ k + k := ⟨k, by omega⟩
    dsimp only [a]
    rw [Nat.padicValNat_def]
    exact one_le_multiplicity_of_dvd hk0 h2
  have hm_odd : Odd m := by
    rw [← Nat.not_even_iff_odd]
    intro hm_even
    have h2m : 2 ∣ m := even_iff_two_dvd.mp hm_even
    exact Nat.not_dvd_divMaxPow (by decide : 1 < 2) hn0 h2m
  rw [← hm_mul, mul_comm, pow_mul, pow_mul,
    extPadicVal_two_pow_sub_pow_of_odd_exp hx.pow hy.pow hm_odd,
    extPadicVal_two_pow_two_pow_sub_pow_two_pow hx hy ha1]

/-- **Lemma 3.5 (`lem:v2kplus-implies-v2kminus`)**: for an odd integer $k$, if $v_2(k + 1) \ge 2$,
then $v_2(k - 1) = 1$, and consequently $\min(m, v_2(k - 1)) = 1$ for every integer $m \ge 1$. -/
theorem padicValInt_two_sub_one_eq_one_of_two_le_add_one {k : ℤ} (_hk : Odd k)
    (hge : (2 : ℕ∞) ≤ extPadicVal 2 (k + 1)) :
    padicValInt 2 (k - 1) = 1 ∧ ∀ {m : ℕ}, 1 ≤ m → min m (padicValInt 2 (k - 1)) = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h4_dvd : (4 : ℤ) ∣ k + 1 := by
    simpa [show (2 : ℤ) ^ 2 = 4 by norm_num] using (le_extPadicVal_iff_dvd 2 (k + 1)).mp hge
  obtain ⟨q, hq⟩ := h4_dvd
  have hsub_ne : k - 1 ≠ 0 := by omega
  set v := padicValInt 2 (k - 1)
  have hv : v = 1 := by
    refine le_antisymm ?_ ?_
    · by_contra hgt
      have hv2 : 2 ≤ v := by omega
      have h4 : (2 : ℤ) ^ 2 ∣ k - 1 :=
        (padicValInt_le_iff_dvd_of_ne_zero hsub_ne 2).mp hv2
      obtain ⟨r, hr⟩ := h4
      omega
    · have h2 : (2 : ℤ) ^ 1 ∣ k - 1 := ⟨2 * q - 1, by omega⟩
      exact (padicValInt_le_iff_dvd_of_ne_zero hsub_ne 1).mpr h2
  exact ⟨hv, fun {m} hm ↦ by rw [hv]; omega⟩

/-- **Eq. (3.11) (`eq:v2-reduction-uij`)**: if $u \equiv x \pmod{2^r}$ with $0 \le u < 2^r$, then
$v_2(u + 1) = \min(r, v_2(x + 1))$ in $\mathbb{N}_\infty$. -/
theorem extPadicVal_two_add_one_of_modEq {r : ℕ} {u x : ℤ} (hu0 : 0 ≤ u)
    (hur : u < (2 : ℤ) ^ r) (hmod : u ≡ x [ZMOD (2 : ℤ) ^ r]) :
    extPadicVal 2 (u + 1) = min (r : ℕ∞) (extPadicVal 2 (x + 1)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hu1_ne : u + 1 ≠ 0 := by omega
  have hu1_pos : (0 : ℤ) < u + 1 := by omega
  have hu1_le : u + 1 ≤ (2 : ℤ) ^ r := by omega
  have hval_u_le : padicValInt 2 (u + 1) ≤ r := by
    have hdvd := (padicValInt_le_iff_dvd_of_ne_zero hu1_ne (padicValInt 2 (u + 1))).mp le_rfl
    have hle := Int.le_of_dvd hu1_pos hdvd
    have hpow_le : (2 : ℕ) ^ padicValInt 2 (u + 1) ≤ 2 ^ r := by exact_mod_cast hle.trans hu1_le
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow_le
  have hdvd_diff : (2 : ℤ) ^ r ∣ (u + 1) - (x + 1) := by
    simpa [sub_sub_sub_cancel_right] using Int.ModEq.dvd hmod.symm
  rw [extPadicVal_of_ne_zero 2 hu1_ne]
  refine le_antisymm (le_min (Nat.cast_le.mpr hval_u_le) ?_) ?_
  · rw [le_extPadicVal_iff_dvd]
    have h1 : (2 : ℤ) ^ padicValInt 2 (u + 1) ∣ u + 1 :=
      (padicValInt_le_iff_dvd_of_ne_zero hu1_ne (padicValInt 2 (u + 1))).mp le_rfl
    have h2 : (2 : ℤ) ^ padicValInt 2 (u + 1) ∣ (u + 1) - (x + 1) :=
      dvd_trans (pow_dvd_pow (2 : ℤ) hval_u_le) hdvd_diff
    have hsub := dvd_sub h1 h2
    rwa [sub_sub_cancel] at hsub
  · by_cases hxr : (r : ℕ∞) ≤ extPadicVal 2 (x + 1)
    · have hmin : min (r : ℕ∞) (extPadicVal 2 (x + 1)) = (r : ℕ∞) := min_eq_left hxr
      rw [hmin, Nat.cast_le]
      have hr_x : (2 : ℤ) ^ r ∣ x + 1 := (le_extPadicVal_iff_dvd r (x + 1)).mp hxr
      have hr_u : (2 : ℤ) ^ r ∣ u + 1 := by
        have hsum := dvd_add hdvd_diff hr_x
        rwa [sub_add_cancel] at hsum
      exact (padicValInt_le_iff_dvd_of_ne_zero hu1_ne r).mpr hr_u
    · have hlt : extPadicVal 2 (x + 1) < (r : ℕ∞) := lt_of_not_ge hxr
      have hx1_ne : x + 1 ≠ 0 := by
        intro h0
        rw [h0, extPadicVal_zero] at hlt
        exact not_top_lt hlt
      rw [extPadicVal_of_ne_zero 2 hx1_ne] at hlt ⊢
      have hmin : min (r : ℕ∞) (padicValInt 2 (x + 1) : ℕ∞) =
          (padicValInt 2 (x + 1) : ℕ∞) := min_eq_right (le_of_lt hlt)
      rw [hmin, Nat.cast_le]
      have hlt_nat : padicValInt 2 (x + 1) < r := Nat.cast_lt.mp hlt
      have hx_dvd : (2 : ℤ) ^ padicValInt 2 (x + 1) ∣ x + 1 :=
        (padicValInt_le_iff_dvd_of_ne_zero hx1_ne (padicValInt 2 (x + 1))).mp le_rfl
      have hdiff_dvd : (2 : ℤ) ^ padicValInt 2 (x + 1) ∣ (u + 1) - (x + 1) :=
        dvd_trans (pow_dvd_pow (2 : ℤ) (le_of_lt hlt_nat)) hdvd_diff
      have hsum := dvd_add hdiff_dvd hx_dvd
      rw [sub_add_cancel] at hsum
      exact (padicValInt_le_iff_dvd_of_ne_zero hu1_ne _).mpr hsum

/-- Natural-valued version of `extPadicVal_two_add_one_of_modEq` when `x + 1 ≠ 0`. -/
theorem padicValInt_two_add_one_of_modEq {r : ℕ} {u x : ℤ} (hu0 : 0 ≤ u)
    (hur : u < (2 : ℤ) ^ r) (hmod : u ≡ x [ZMOD (2 : ℤ) ^ r]) (hx1 : x + 1 ≠ 0) :
    padicValInt 2 (u + 1) = min r (padicValInt 2 (x + 1)) := by
  have h := extPadicVal_two_add_one_of_modEq hu0 hur hmod
  rw [extPadicVal_of_ne_zero 2 (by omega), extPadicVal_of_ne_zero 2 hx1] at h
  rcases le_total r (padicValInt 2 (x + 1)) with hle | hle
  · rw [min_eq_left (Nat.cast_le.mpr hle)] at h
    rw [min_eq_left hle]
    exact Nat.cast_inj.mp h
  · rw [min_eq_right (Nat.cast_le.mpr hle)] at h
    rw [min_eq_right hle]
    exact Nat.cast_inj.mp h

end Papers.arxiv_2512_24546
