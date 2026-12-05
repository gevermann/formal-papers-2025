module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Wolfdieter Lang, "On Positive Integer Descartes-Steiner Curvature Quintuplets",
   arXiv:2503.08631 (v1), https://arxiv.org/abs/2503.08631. Original paper copyright (c) 2025
   Wolfdieter Lang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Mathlib.Data.Nat.PrimeFin
public import TauCeti.NumberTheory.BinaryQuadraticForm.Basic
public import TauCeti.NumberTheory.BinaryQuadraticForm.Content
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Hensel Lifting and CRT Root-Counting for $j^2 \equiv \pm 2 \pmod m$

This module formalizes Hensel lifting and Chinese Remainder Theorem root-counting for the
quadratic congruences $j^2 \equiv \pm 2 \pmod m$, together with prime-factor counts modulo $8$,
conjugate pairing, and automatic primitivity of representative parallel forms $[-m, 2 j, (2 - j^2)
/ m]$ and $[m, 2 j, (j^2 + 2) / m]$, following Sections 4, 4A, and 4B of Wolfdieter Lang,
*On Positive Integer Descartes-Steiner Curvature Quintuplets* (`arXiv:2503.08631v1`), under
standard Lean axioms.

## Main declarations

* `primeFactorsMod8Count`: count $P_r(m)$ of distinct prime factors $p \mid m$ with
  $p \equiv r \pmod 8$, with multiplicative additivity and prime-power invariance.
* `sqCongruenceRoots`, `sub_mem_sqCongruenceRoots`, `pos_and_ne_sub_of_mem_sqCongruenceRoots`:
  the solution finset $\{j < m : m \mid j^2 - c\}$, conjugate pairing $j \mapsto m - j$, and
  non-ambiguity for $c \in \{2, -2\}$ when $m \ge 3$.
* `sqCongruenceRoots_two_nonempty_iff`, `card_sqCongruenceRoots_two_of_nonempty`:
  existence and exact cardinality $2^{P_1(m) + P_7(m)}$ for $j^2 \equiv 2 \pmod m$.
* `sqCongruenceRoots_neg_two_nonempty_iff`, `card_sqCongruenceRoots_neg_two_of_nonempty`:
  existence and exact cardinality $2^{P_1(m) + P_3(m)}$ for $j^2 \equiv -2 \pmod m$.
* `discrim_and_isPrimitive_indef_of_mem_sqCongruenceRoots_two`,
  `discrim_and_isPrimitive_def_of_mem_sqCongruenceRoots_neg_two`:
  automatic discriminant $\pm 8$ and primitivity for all congruence roots $j$.

## Source correspondence

`arXiv:2503.08631v1` (`DescartesSteiner.tex`):

* Section 4, Proposition 7 (lines 755–770), Section 4A, Lemma 18 (lines 858–867), and Section 4B,
  Lemma 19 (lines 951–961): `primeFactorsMod8Count`, `sqCongruenceRoots`,
  `sub_mem_sqCongruenceRoots`, `pos_and_ne_sub_of_mem_sqCongruenceRoots`,
  `sqCongruenceRoots_two_nonempty_iff`, `card_sqCongruenceRoots_two_of_nonempty`,
  `sqCongruenceRoots_neg_two_nonempty_iff`, `card_sqCongruenceRoots_neg_two_of_nonempty`,
  `discrim_and_isPrimitive_indef_of_mem_sqCongruenceRoots_two`,
  `discrim_and_isPrimitive_def_of_mem_sqCongruenceRoots_neg_two`.
-/

public section

namespace Papers.arxiv_2503_08631

open TauCeti TauCeti.BinaryQuadraticForm

/-! ### Prime-factor counts modulo 8 and Hensel/CRT root-counting for $j^2 \equiv \pm 2 \pmod m$ -/

/-- Count $P_r(m)$ of distinct prime factors $p$ of $m$ satisfying $p \equiv r \pmod 8$. -/
def primeFactorsMod8Count (r m : ℕ) : ℕ :=
  (m.primeFactors.filter (fun p ↦ p % 8 = r)).card

/-- Defining formula for `primeFactorsMod8Count`. -/
theorem primeFactorsMod8Count_def (r m : ℕ) :
    primeFactorsMod8Count r m = (m.primeFactors.filter (fun p ↦ p % 8 = r)).card := by rfl

@[simp, grind =]
theorem primeFactorsMod8Count_zero (r : ℕ) : primeFactorsMod8Count r 0 = 0 := by
  rw [primeFactorsMod8Count_def, Nat.primeFactors_zero, Finset.filter_empty, Finset.card_empty]

@[simp, grind =]
theorem primeFactorsMod8Count_one (r : ℕ) : primeFactorsMod8Count r 1 = 0 := by
  rw [primeFactorsMod8Count_def, Nat.primeFactors_one, Finset.filter_empty, Finset.card_empty]

/-- Additivity of `primeFactorsMod8Count` on coprime natural numbers. -/
theorem primeFactorsMod8Count_mul_of_coprime {r m n : ℕ} (h : m.Coprime n) :
    primeFactorsMod8Count r (m * n) = primeFactorsMod8Count r m + primeFactorsMod8Count r n := by
  rw [primeFactorsMod8Count_def, primeFactorsMod8Count_def, primeFactorsMod8Count_def,
    h.primeFactors_mul, Finset.filter_union]
  exact Finset.card_union_of_disjoint (Finset.disjoint_filter_filter h.disjoint_primeFactors)

/-- `primeFactorsMod8Count` is invariant under positive integer powers. -/
@[simp, grind =]
theorem primeFactorsMod8Count_pow {r p k : ℕ} (hk : 0 < k) :
    primeFactorsMod8Count r (p ^ k) = primeFactorsMod8Count r p := by
  rw [primeFactorsMod8Count_def, primeFactorsMod8Count_def, Nat.primeFactors_pow p hk.ne']

@[simp, grind =]
theorem primeFactorsMod8Count_prime_of_eq {r p : ℕ} (hp : p.Prime) (hmod : p % 8 = r) :
    primeFactorsMod8Count r p = 1 := by
  rw [primeFactorsMod8Count_def, hp.primeFactors, Finset.filter_singleton,
    ite_eq_left_iff.mpr (fun h ↦ absurd hmod h), Finset.card_singleton]

@[simp, grind =]
theorem primeFactorsMod8Count_prime_of_ne {r p : ℕ} (hp : p.Prime) (hmod : p % 8 ≠ r) :
    primeFactorsMod8Count r p = 0 := by
  rw [primeFactorsMod8Count_def, hp.primeFactors, Finset.filter_singleton,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hmod), Finset.card_empty]

/-- Finite set of solutions $j \in \{0, \dots, m - 1\}$ to $j^2 \equiv c \pmod m$. -/
def sqCongruenceRoots (c : ℤ) (m : ℕ) : Finset ℕ :=
  (Finset.range m).filter (fun (j : ℕ) ↦ (m : ℤ) ∣ ((j : ℤ) ^ 2 - c))

/-- Defining formula for `sqCongruenceRoots`. -/
theorem sqCongruenceRoots_def (c : ℤ) (m : ℕ) :
    sqCongruenceRoots c m =
      (Finset.range m).filter (fun (j : ℕ) ↦ (m : ℤ) ∣ ((j : ℤ) ^ 2 - c)) := by rfl

@[simp, grind =]
theorem mem_sqCongruenceRoots {c : ℤ} {m j : ℕ} :
    j ∈ sqCongruenceRoots c m ↔ j < m ∧ (m : ℤ) ∣ ((j : ℤ) ^ 2 - c) := by
  rw [sqCongruenceRoots_def, Finset.mem_filter, Finset.mem_range]

@[simp, grind =]
theorem sqCongruenceRoots_zero (c : ℤ) : sqCongruenceRoots c 0 = ∅ := by
  rw [sqCongruenceRoots_def, Finset.range_zero, Finset.filter_empty]

@[simp, grind =]
theorem sqCongruenceRoots_one (c : ℤ) : sqCongruenceRoots c 1 = {0} := by
  ext j; simp only [mem_sqCongruenceRoots, Finset.mem_singleton]; omega

/-- Minus-two specialization: $j \in \mathrm{sqCongruenceRoots}\ (-2)\ m \iff
j < m \wedge m \mid j^2 + 2$. -/
theorem mem_sqCongruenceRoots_neg_two {m j : ℕ} :
    j ∈ sqCongruenceRoots (-2) m ↔ j < m ∧ (m : ℤ) ∣ ((j : ℤ) ^ 2 + 2) := by
  rw [mem_sqCongruenceRoots, sub_neg_eq_add]

/-- Conjugate root $m - j$ for $j \in \mathrm{sqCongruenceRoots}\ c\ m$ when $0 < j$. -/
theorem sub_mem_sqCongruenceRoots {c : ℤ} {m j : ℕ} (hj : j ∈ sqCongruenceRoots c m)
    (hj0 : 0 < j) : m - j ∈ sqCongruenceRoots c m := by
  rw [mem_sqCongruenceRoots] at hj ⊢
  refine ⟨by omega, ?_⟩
  rw [Nat.cast_sub hj.1.le,
    show ((m : ℤ) - j) ^ 2 - c = ((j : ℤ) ^ 2 - c) + (m : ℤ) * ((m : ℤ) - 2 * j) by ring]
  exact dvd_add hj.2 (dvd_mul_right _ _)

private theorem not_four_dvd_sq_sub_pm_two {c : ℤ} (hc : c = 2 ∨ c = -2) (j : ℤ) :
    ¬ ((4 : ℤ) ∣ (j ^ 2 - c)) := by
  rintro ⟨k, hk⟩
  have hq : j = 4 * (j / 4) + j % 4 := (Int.mul_ediv_add_emod j 4).symm
  have hr : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
  rcases hc with rfl | rfl <;> rcases hr with h | h | h | h <;>
    (rw [hq, h] at hk; ring_nf at hk; omega)

/-- For $c \in \{2, -2\}$ and $m \ge 3$, every root $j \in \mathrm{sqCongruenceRoots}\ c\ m$
satisfies $0 < j$ and $j \ne m - j$. -/
theorem pos_and_ne_sub_of_mem_sqCongruenceRoots {c : ℤ} (hc : c = 2 ∨ c = -2)
    {m j : ℕ} (hm : 3 ≤ m) (hj : j ∈ sqCongruenceRoots c m) :
    0 < j ∧ j ≠ m - j := by
  rw [mem_sqCongruenceRoots] at hj
  have hj0 : 0 < j := by
    by_contra! h0
    obtain rfl : j = 0 := by omega
    have h2 : (m : ℤ) ∣ 2 := by
      rcases hc with rfl | rfl
      · simpa using dvd_neg.mp hj.2
      · simpa using hj.2
    have := Int.le_of_dvd (by decide) h2; omega
  refine ⟨hj0, fun heq ↦ ?_⟩
  obtain ⟨q, hq⟩ : (2 * (j : ℤ)) ∣ ((j : ℤ) ^ 2 - c) := by
    simpa [show m = 2 * j by omega] using hj.2
  have hj_even : (2 : ℤ) ∣ (j : ℤ) := by
    rcases Int.emod_two_eq_zero_or_one j with h0 | h1
    · exact Int.dvd_of_emod_eq_zero h0
    · exfalso
      have hq2 : (j : ℤ) = 2 * ((j : ℤ) / 2) + 1 := by
        have := Int.mul_ediv_add_emod (j : ℤ) 2; omega
      rcases (⟨(j : ℤ) * q, by linarith⟩ : (2 : ℤ) ∣ ((j : ℤ) ^ 2 - c)) with ⟨v, hv⟩
      rw [hq2] at hv; rcases hc with rfl | rfl <;> (ring_nf at hv; omega)
  obtain ⟨k, hk⟩ := hj_even
  exact not_four_dvd_sq_sub_pm_two hc (j : ℤ) ⟨k * q, by rw [hk] at hq ⊢; linarith⟩

private theorem not_prime_dvd_two_of_ne_two {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : ¬ (p ∣ 2) := by
  intro hd
  rcases (Nat.dvd_prime Nat.prime_two).mp hd with h1 | h2
  · exact hp.ne_one h1
  · exact hp2 h2

private theorem card_sqCongruenceRoots_eq_zmod (c : ℤ) (m : ℕ) [NeZero m] :
    (sqCongruenceRoots c m).card = Fintype.card { x : ZMod m // x ^ 2 = (c : ZMod m) } := by
  rw [← Fintype.card_coe (sqCongruenceRoots c m)]
  refine Fintype.card_congr
    { toFun := fun j ↦ ⟨(j.1 : ZMod m), by
        have h0 : (((j.1 : ℤ) ^ 2 - c : ℤ) : ZMod m) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr (mem_sqCongruenceRoots.mp j.2).2
        push_cast at h0; exact sub_eq_zero.mp h0⟩
      invFun := fun x ↦ ⟨x.1.val, mem_sqCongruenceRoots.mpr ⟨ZMod.val_lt x.1, by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
        rw [ZMod.natCast_zmod_val, x.2, sub_self]⟩⟩
      left_inv := fun j ↦ Subtype.ext (ZMod.val_natCast_of_lt (mem_sqCongruenceRoots.mp j.2).1)
      right_inv := fun x ↦ Subtype.ext (ZMod.natCast_zmod_val x.1) }

private theorem card_sqCongruenceRoots_mul_of_coprime (c : ℤ) {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hcop : m.Coprime n) :
    (sqCongruenceRoots c (m * n)).card =
      (sqCongruenceRoots c m).card * (sqCongruenceRoots c n).card := by
  have : NeZero m := ⟨hm.ne'⟩; have : NeZero n := ⟨hn.ne'⟩
  have : NeZero (m * n) := ⟨(Nat.mul_pos hm hn).ne'⟩
  rw [card_sqCongruenceRoots_eq_zmod, card_sqCongruenceRoots_eq_zmod,
    card_sqCongruenceRoots_eq_zmod, ← Fintype.card_prod]
  refine Fintype.card_congr
    { toFun := fun x ↦
        (⟨(ZMod.chineseRemainder hcop x.1).1, by
          simpa using congrArg (fun u ↦ (ZMod.chineseRemainder hcop u).1) x.2⟩,
         ⟨(ZMod.chineseRemainder hcop x.1).2, by
          simpa using congrArg (fun u ↦ (ZMod.chineseRemainder hcop u).2) x.2⟩)
      invFun := fun p ↦
        ⟨(ZMod.chineseRemainder hcop).symm (p.1.1, p.2.1),
          (ZMod.chineseRemainder hcop).injective (by ext <;> simp [p.1.2, p.2.2])⟩
      left_inv := fun _ ↦ by ext1; simp
      right_inv := fun _ ↦ by ext1 <;> simp }

private theorem sqCongruenceRoots_two_pow_one {c : ℤ} (hc : c = 2 ∨ c = -2) :
    sqCongruenceRoots c 2 = {0} := by
  rcases hc with rfl | rfl <;> (rw [sqCongruenceRoots_def]; decide)

private theorem sqCongruenceRoots_odd_prime_card_of_isSquare {c : ℤ} (hc : c = 2 ∨ c = -2)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hsq : IsSquare (c : ZMod p)) :
    (sqCongruenceRoots c p).card = 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_not_2 := not_prime_dvd_two_of_ne_two hp hp2
  rw [card_sqCongruenceRoots_eq_zmod]
  obtain ⟨r, hr⟩ := hsq
  have hr_sq : r ^ 2 = (c : ZMod p) := by rw [sq, ← hr]
  have hr_ne : r ≠ -r := by
    intro heq
    have h2ne : (2 : ZMod p) ≠ 0 := fun h2z ↦ hp_not_2 <| Int.natCast_dvd_natCast.mp <|
      (ZMod.intCast_zmod_eq_zero_iff_dvd (2 : ℤ) p).mp (by exact_mod_cast h2z)
    have hr0 : r = 0 :=
      (mul_eq_zero.mp (by linear_combination heq : (2 : ZMod p) * r = 0)).resolve_left h2ne
    rw [hr0, zero_pow two_ne_zero] at hr_sq
    refine hp_not_2 (Int.natCast_dvd_natCast.mp ?_)
    rcases hc with rfl | rfl
    · exact (ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).mp (by simpa using hr_sq.symm)
    · exact (ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).mp (by
        have h0 : (-2 : ZMod p) = 0 := by simpa using hr_sq.symm
        linear_combination -h0)
  let S : Finset (ZMod p) := {r, -r}
  have hbij : Fintype.card { x : ZMod p // x ^ 2 = (c : ZMod p) } = Fintype.card S :=
    Fintype.card_congr
      { toFun := fun x ↦ ⟨x.1, by
          rcases mul_eq_zero.mp (by linear_combination x.2 - hr_sq : (x.1 - r) * (x.1 + r) = 0)
            with h | h
          · rw [sub_eq_zero.mp h]; exact Finset.mem_insert_self _ _
          · rw [show x.1 = -r by linear_combination h]
            exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
        invFun := fun x ↦ ⟨x.1, by
          rcases Finset.mem_insert.mp x.2 with hx | hx
          · rw [hx, hr_sq]
          · rw [Finset.mem_singleton.mp hx, neg_sq, hr_sq]⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [hbij, Fintype.card_coe, Finset.card_pair hr_ne]

private theorem prime_coprime_two_mul_root {c : ℤ} (hc : c = 2 ∨ c = -2)
    {p k r : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hk : 1 ≤ k)
    (hr : ((p ^ k : ℕ) : ℤ) ∣ ((r : ℤ) ^ 2 - c)) : Nat.Coprime (2 * r) p := by
  have hp_not_2 := not_prime_dvd_two_of_ne_two hp hp2
  refine Nat.Coprime.mul_left ((Nat.prime_two.coprime_iff_not_dvd).mpr fun hd ↦
    hp2 ((Nat.dvd_prime hp).mp hd |>.resolve_left (by decide)).symm) ?_
  rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
  intro hd
  have hp_c : (p : ℤ) ∣ c := by
    have h1 : (p : ℤ) ∣ ((r : ℤ) ^ 2 - c) :=
      dvd_trans (by push_cast; exact dvd_pow_self (p : ℤ) (by omega)) hr
    simpa using dvd_sub (dvd_pow (Int.natCast_dvd_natCast.mpr hd) two_ne_zero) h1
  rcases hc with rfl | rfl
  · exact hp_not_2 (Int.natCast_dvd_natCast.mp hp_c)
  · exact hp_not_2 (Int.natCast_dvd_natCast.mp (dvd_neg.mp hp_c))

private theorem hensel_lift_odd_prime_pow {c : ℤ} (hc : c = 2 ∨ c = -2)
    {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hk : 1 ≤ k) :
    (sqCongruenceRoots c (p ^ (k + 1))).card = (sqCongruenceRoots c (p ^ k)).card := by
  have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
  refine Finset.card_bij (fun j _ ↦ j % p ^ k) ?_ ?_ ?_
  · intro j hj
    rw [mem_sqCongruenceRoots] at hj ⊢
    refine ⟨Nat.mod_lt j hpk_pos, ?_⟩
    have hdiv : (j : ℤ) = ((p ^ k : ℕ) : ℤ) * (j / p ^ k : ℕ) + (j % p ^ k : ℕ) := by
      exact_mod_cast (Nat.div_add_mod j (p ^ k)).symm
    have hsq : (((j % p ^ k : ℕ) : ℤ) ^ 2 - c) ≡ ((j : ℤ) ^ 2 - c) [ZMOD (p ^ k : ℕ)] :=
      ((Int.modEq_iff_dvd.mpr ⟨(j / p ^ k : ℕ), by linarith⟩).pow 2).sub_right c
    exact hsq.symm.dvd_iff.mp (dvd_trans (Int.natCast_dvd_natCast.mpr ⟨p, by ring⟩) hj.2)
  · intro j₁ hj₁ j₂ hj₂ hmod
    rw [mem_sqCongruenceRoots] at hj₁ hj₂
    have hcop := prime_coprime_two_mul_root hc hp hp2 (by omega) hj₁.2
    obtain ⟨t, ht⟩ : (p ^ k : ℤ) ∣ ((j₂ : ℤ) - j₁) := by
      have h1 : (j₁ : ℤ) = (p ^ k : ℤ) * (j₁ / p ^ k : ℕ) + (j₁ % p ^ k : ℕ) := by
        exact_mod_cast (Nat.div_add_mod j₁ (p ^ k)).symm
      have h2 : (j₂ : ℤ) = (p ^ k : ℤ) * (j₂ / p ^ k : ℕ) + (j₂ % p ^ k : ℕ) := by
        exact_mod_cast (Nat.div_add_mod j₂ (p ^ k)).symm
      have hm : ((j₁ % p ^ k : ℕ) : ℤ) = (j₂ % p ^ k : ℕ) := by exact_mod_cast hmod
      exact ⟨(j₂ / p ^ k : ℕ) - (j₁ / p ^ k : ℕ), by linarith⟩
    have hpk1_diff : ((p ^ (k + 1) : ℕ) : ℤ) ∣ (p ^ k : ℤ) * t * (2 * j₁ + (p ^ k : ℤ) * t) := by
      have hj2 : (j₂ : ℤ) = j₁ + (p ^ k : ℤ) * t := by linarith
      have hexp : ((j₂ : ℤ) ^ 2 - c) - ((j₁ : ℤ) ^ 2 - c) =
          (p ^ k : ℤ) * t * (2 * j₁ + (p ^ k : ℤ) * t) := by rw [hj2]; ring
      exact hexp ▸ dvd_sub hj₂.2 hj₁.2
    have hp_dvd_mul : (p : ℤ) ∣ t * (2 * j₁ + (p ^ k : ℤ) * t) := by
      obtain ⟨q, hq⟩ := hpk1_diff
      have hcast : ((p ^ (k + 1) : ℕ) : ℤ) = (p ^ k : ℤ) * p := by push_cast; ring
      rw [hcast] at hq
      exact ⟨q, mul_left_cancel₀ (by exact_mod_cast hpk_pos.ne' : (p ^ k : ℤ) ≠ 0)
        (by linear_combination hq)⟩
    have hp_not_sum : ¬ ((p : ℤ) ∣ (2 * (j₁ : ℤ) + (p ^ k : ℤ) * t)) := fun hd ↦ by
      have hp_2j1 : (p : ℤ) ∣ (2 * (j₁ : ℤ)) := by
        simpa using dvd_sub hd (dvd_mul_of_dvd_left (dvd_pow_self (p : ℤ) (by omega : k ≠ 0)) t)
      obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hcop
      have hp1 : (p : ℤ) ∣ 1 := by
        rw [← huv]
        exact dvd_add (dvd_mul_of_dvd_right (by simpa using hp_2j1) u)
          (dvd_mul_of_dvd_right dvd_rfl v)
      have := Int.le_of_dvd zero_lt_one hp1; have := hp.two_le; omega
    obtain ⟨s, rfl⟩ := (Int.Prime.dvd_mul' hp hp_dvd_mul).resolve_right hp_not_sum
    have hlt1 : (j₁ : ℤ) < (p ^ (k + 1) : ℕ) := by exact_mod_cast hj₁.1
    have hlt2 : (j₂ : ℤ) < (p ^ (k + 1) : ℕ) := by exact_mod_cast hj₂.1
    obtain ⟨s', hs'⟩ : ((p ^ (k + 1) : ℕ) : ℤ) ∣ ((j₂ : ℤ) - j₁) :=
      ⟨s, by push_cast; linear_combination ht⟩
    have hs0 : s' = 0 := by nlinarith
    rw [hs0, mul_zero, sub_eq_zero] at hs'
    exact_mod_cast hs'.symm
  · intro r hr
    rw [mem_sqCongruenceRoots] at hr
    have hr_cop := prime_coprime_two_mul_root hc hp hp2 hk hr.2
    obtain ⟨q, hq⟩ := hr.2
    have : Fact p.Prime := ⟨hp⟩
    let u : ZMod p := ((2 * r : ℕ) : ZMod p)
    have hu_ne : u ≠ 0 := fun hz ↦ by
      have hd : p ∣ 2 * r := Int.natCast_dvd_natCast.mp <|
        (ZMod.intCast_zmod_eq_zero_iff_dvd ((2 * r : ℕ) : ℤ) p).mp (by exact_mod_cast hz)
      have := Nat.dvd_gcd hd dvd_rfl; rw [hr_cop] at this
      exact hp.ne_one (Nat.dvd_one.mp this)
    let t_mod : ZMod p := -((q : ZMod p) * u⁻¹)
    let t : ℕ := t_mod.val
    have ht_lt : t < p := ZMod.val_lt t_mod
    have ht_sol : (((2 * (r : ℤ) * t + q : ℤ) : ZMod p)) = 0 := by
      have hu_eq : (2 * (r : ZMod p)) = u := by dsimp [u]; push_cast; rfl
      push_cast; rw [hu_eq, ZMod.natCast_zmod_val t_mod]
      dsimp only [t_mod]
      rw [mul_neg, mul_comm u _, mul_assoc, inv_mul_cancel₀ hu_ne, mul_one, neg_add_cancel]
    obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp ht_sol
    refine ⟨r + p ^ k * t, mem_sqCongruenceRoots.mpr ⟨?_, ?_⟩,
      by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr.1]⟩
    · calc r + p ^ k * t < p ^ k + p ^ k * t := by omega
        _ = p ^ k * (1 + t) := by ring
        _ ≤ p ^ k * p := Nat.mul_le_mul_left _ (by omega)
        _ = p ^ (k + 1) := by ring
    · refine ⟨(p ^ (k - 1) : ℕ) * t ^ 2 + m, ?_⟩
      have hpk2 : (p ^ k : ℤ) ^ 2 = (p ^ (k + 1) : ℤ) * (p ^ (k - 1) : ℕ) := by
        push_cast; rw [← pow_add, show k + 1 + (k - 1) = 2 * k by omega]; ring
      push_cast at hq ⊢
      calc ((r : ℤ) + (p : ℤ) ^ k * t) ^ 2 - c
          = ((r : ℤ) ^ 2 - c) + 2 * r * (p : ℤ) ^ k * t + ((p : ℤ) ^ k) ^ 2 * t ^ 2 := by ring
        _ = (p : ℤ) ^ k * (2 * (r : ℤ) * t + q) + ((p : ℤ) ^ k) ^ 2 * t ^ 2 := by rw [hq]; ring
        _ = (p : ℤ) ^ k * ((p : ℤ) * m) + ((p ^ (k + 1) : ℤ) * (p ^ (k - 1) : ℕ)) * t ^ 2 := by
            rw [hm, hpk2]
        _ = (p : ℤ) ^ (k + 1) * ((p : ℤ) ^ (k - 1) * t ^ 2 + m) := by push_cast; ring

private theorem card_sqCongruenceRoots_general {c : ℤ} (hc : c = 2 ∨ c = -2)
    {r₁ r₂ : ℕ} (hr12 : r₁ ≠ r₂) (hr1_2 : r₁ ≠ 2) (hr2_2 : r₂ ≠ 2)
    (hchar : ∀ p : ℕ, p.Prime → p ≠ 2 → (IsSquare (c : ZMod p) ↔ p % 8 = r₁ ∨ p % 8 = r₂))
    {m : ℕ} (hm : 1 ≤ m) :
    (¬ (4 ∣ m) ∧ ∀ p ∈ m.primeFactors, p ≠ 2 → (p % 8 = r₁ ∨ p % 8 = r₂)) ∧
        (sqCongruenceRoots c m).card =
          2 ^ (primeFactorsMod8Count r₁ m + primeFactorsMod8Count r₂ m) ∨
      ¬ (¬ (4 ∣ m) ∧ ∀ p ∈ m.primeFactors, p ≠ 2 → (p % 8 = r₁ ∨ p % 8 = r₂)) ∧
        (sqCongruenceRoots c m).card = 0 := by
  let P : ℕ → Prop := fun n ↦
    ¬ (4 ∣ n) ∧ ∀ p ∈ n.primeFactors, p ≠ 2 → (p % 8 = r₁ ∨ p % 8 = r₂)
  suffices h : ∀ n : ℕ, 1 ≤ n →
      (P n ∧ (sqCongruenceRoots c n).card =
          2 ^ (primeFactorsMod8Count r₁ n + primeFactorsMod8Count r₂ n)) ∨
        (¬ P n ∧ (sqCongruenceRoots c n).card = 0) from h m hm
  intro n hn
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one =>
    exact Or.inl ⟨⟨by decide, fun _ hp ↦ by simp at hp⟩,
      by simp [sqCongruenceRoots_one, primeFactorsMod8Count_one]⟩
  | prime_pow p e hp he =>
    have he1 : 1 ≤ e := he
    by_cases hp2 : p = 2
    · subst hp2
      rcases eq_or_lt_of_le he1 with rfl | he2
      · left
        refine ⟨⟨by decide, fun q hq hq2 ↦ ?_⟩, ?_⟩
        · rw [pow_one, Nat.Prime.primeFactors Nat.prime_two, Finset.mem_singleton] at hq
          exact absurd hq hq2
        · rw [pow_one, sqCongruenceRoots_two_pow_one hc, Finset.card_singleton,
            primeFactorsMod8Count_prime_of_ne Nat.prime_two (by omega),
            primeFactorsMod8Count_prime_of_ne Nat.prime_two (by omega)]; rfl
      · right
        have h4 : 4 ∣ 2 ^ e := dvd_trans ⟨1, by ring⟩ (Nat.pow_dvd_pow 2 he2)
        refine ⟨fun hP ↦ hP.1 h4, Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr
          fun j hj ↦ not_four_dvd_sq_sub_pm_two hc (j : ℤ)
            (dvd_trans (Int.natCast_dvd_natCast.mpr h4) (mem_sqCongruenceRoots.mp hj).2))⟩
    · have hcard_pe : (sqCongruenceRoots c (p ^ e)).card = (sqCongruenceRoots c p).card := by
        clear hn he
        induction e, he1 using Nat.le_induction with
        | base => rw [pow_one]
        | succ k hk ih => rw [hensel_lift_odd_prime_pow hc hp hp2 hk, ih]
      have h4 : ¬ (4 ∣ p ^ e) := fun hdvd ↦ by
        have h2p := Nat.Prime.dvd_of_dvd_pow Nat.prime_two (dvd_trans ⟨2, by ring⟩ hdvd)
        rcases (Nat.dvd_prime hp).mp h2p with h1 | h2
        · omega
        · exact hp2 h2.symm
      by_cases hmod : p % 8 = r₁ ∨ p % 8 = r₂
      · left
        refine ⟨⟨h4, fun q hq _ ↦ by
            rw [Nat.primeFactors_prime_pow he.ne' hp, Finset.mem_singleton] at hq
            rwa [hq]⟩, ?_⟩
        have hchar_p := (hchar p hp hp2).mpr hmod
        rw [hcard_pe, sqCongruenceRoots_odd_prime_card_of_isSquare hc hp hp2 hchar_p,
          primeFactorsMod8Count_pow he, primeFactorsMod8Count_pow he]
        rcases hmod with h1 | h2
        · rw [primeFactorsMod8Count_prime_of_eq hp h1,
            primeFactorsMod8Count_prime_of_ne hp (by omega)]; rfl
        · rw [primeFactorsMod8Count_prime_of_ne hp (by omega),
            primeFactorsMod8Count_prime_of_eq hp h2]; rfl
      · right
        have hnsq : ¬ IsSquare (c : ZMod p) := fun hsq ↦ hmod ((hchar p hp hp2).mp hsq)
        have : NeZero p := ⟨hp.ne_zero⟩
        refine ⟨fun hP ↦ hmod (hP.2 p
            (by rw [Nat.primeFactors_prime_pow he.ne' hp]; exact Finset.mem_singleton_self p)
            hp2), ?_⟩
        rw [hcard_pe, card_sqCongruenceRoots_eq_zmod, Fintype.card_eq_zero_iff]
        exact ⟨fun x ↦ hnsq ⟨x.1, by rw [← sq, x.2]⟩⟩
  | coprime a b ha hb hcop iha ihb =>
    have hP_iff : P (a * b) ↔ P a ∧ P b := by
      dsimp only [P]; rw [hcop.primeFactors_mul]
      refine ⟨fun ⟨h4ab, hfac⟩ ↦ ⟨⟨fun h4a ↦ h4ab (dvd_mul_of_dvd_left h4a b),
          fun p hp ↦ hfac p (Finset.mem_union_left _ hp)⟩,
          ⟨fun h4b ↦ h4ab (dvd_mul_of_dvd_right h4b a),
          fun p hp ↦ hfac p (Finset.mem_union_right _ hp)⟩⟩,
        fun ⟨⟨h4a, ha_fac⟩, ⟨h4b, hb_fac⟩⟩ ↦ ⟨fun h4ab ↦ ?_, fun p hp ↦
          (Finset.mem_union.mp hp).elim (ha_fac p) (hb_fac p)⟩⟩
      rcases Nat.even_or_odd a with ⟨a', ha'⟩ | ha_odd
      · have hb_odd : Odd b := by
          rcases Nat.even_or_odd b with ⟨b', hb'⟩ | hb_odd
          · exfalso; have := Nat.dvd_gcd (⟨a', by omega⟩ : 2 ∣ a) (⟨b', by omega⟩ : 2 ∣ b)
            rw [hcop] at this; omega
          · exact hb_odd
        exact h4a (((Nat.coprime_two_left.mpr hb_odd).pow_left 2).dvd_of_dvd_mul_right h4ab)
      · exact h4b (((Nat.coprime_two_left.mpr ha_odd).pow_left 2).dvd_of_dvd_mul_left h4ab)
    rw [card_sqCongruenceRoots_mul_of_coprime c (by omega) (by omega) hcop]
    rcases iha (by omega) with ⟨hPa, hca⟩ | ⟨hnPa, hca⟩
    · rcases ihb (by omega) with ⟨hPb, hcb⟩ | ⟨hnPb, hcb⟩
      · left; refine ⟨hP_iff.mpr ⟨hPa, hPb⟩, ?_⟩
        rw [hca, hcb, primeFactorsMod8Count_mul_of_coprime hcop,
          primeFactorsMod8Count_mul_of_coprime hcop, ← pow_add]; congr 1; ring
      · exact Or.inr ⟨fun h ↦ hnPb (hP_iff.mp h).2, by rw [hcb, mul_zero]⟩
    · exact Or.inr ⟨fun h ↦ hnPa (hP_iff.mp h).1, by rw [hca, zero_mul]⟩

/-- Solvability of $j^2 \equiv 2 \pmod m$ for $m \ge 1$: nonempty iff $4 \nmid m$ and every odd
prime factor of $m$ satisfies $p \equiv 1 \text{ or } 7 \pmod 8$. -/
theorem sqCongruenceRoots_two_nonempty_iff {m : ℕ} (hm : 1 ≤ m) :
    (sqCongruenceRoots 2 m).Nonempty ↔
      ¬ (4 ∣ m) ∧ ∀ p ∈ m.primeFactors, p ≠ 2 → (p % 8 = 1 ∨ p % 8 = 7) := by
  have h := card_sqCongruenceRoots_general (Or.inl rfl) (r₁ := 1) (r₂ := 7)
    (by decide) (by decide) (by decide)
    (fun p hp hp2 ↦ by have : Fact p.Prime := ⟨hp⟩; simpa using ZMod.exists_sq_eq_two_iff hp2) hm
  rw [← Finset.card_pos]
  rcases h with ⟨hP, hcard⟩ | ⟨hnP, hcard⟩
  · exact ⟨fun _ ↦ hP, fun _ ↦ by rw [hcard]; positivity⟩
  · exact ⟨fun hpos ↦ by rw [hcard] at hpos; omega, fun hP ↦ absurd hP hnP⟩

/-- Root count for $j^2 \equiv 2 \pmod m$ ($m \ge 1$) when solvable:
$|\mathrm{sqCongruenceRoots}\ 2\ m| = 2^{P_1(m) + P_7(m)}$. -/
theorem card_sqCongruenceRoots_two_of_nonempty {m : ℕ} (hm : 1 ≤ m)
    (hne : (sqCongruenceRoots 2 m).Nonempty) :
    (sqCongruenceRoots 2 m).card =
      2 ^ (primeFactorsMod8Count 1 m + primeFactorsMod8Count 7 m) := by
  have hP := (sqCongruenceRoots_two_nonempty_iff hm).mp hne
  rcases card_sqCongruenceRoots_general (Or.inl rfl) (r₁ := 1) (r₂ := 7)
    (by decide) (by decide) (by decide)
    (fun p hp hp2 ↦ by have : Fact p.Prime := ⟨hp⟩; simpa using ZMod.exists_sq_eq_two_iff hp2) hm
    with ⟨_, hcard⟩ | ⟨hnP, _⟩
  · exact hcard
  · exact absurd hP hnP

/-- Solvability of $j^2 \equiv -2 \pmod m$ for $m \ge 1$: nonempty iff $4 \nmid m$ and every odd
prime factor of $m$ satisfies $p \equiv 1 \text{ or } 3 \pmod 8$. -/
theorem sqCongruenceRoots_neg_two_nonempty_iff {m : ℕ} (hm : 1 ≤ m) :
    (sqCongruenceRoots (-2) m).Nonempty ↔
      ¬ (4 ∣ m) ∧ ∀ p ∈ m.primeFactors, p ≠ 2 → (p % 8 = 1 ∨ p % 8 = 3) := by
  have h := card_sqCongruenceRoots_general (Or.inr rfl) (r₁ := 1) (r₂ := 3)
    (by decide) (by decide) (by decide)
    (fun p hp hp2 ↦ by
      have : Fact p.Prime := ⟨hp⟩; simpa using ZMod.exists_sq_eq_neg_two_iff hp2) hm
  rw [← Finset.card_pos]
  rcases h with ⟨hP, hcard⟩ | ⟨hnP, hcard⟩
  · exact ⟨fun _ ↦ hP, fun _ ↦ by rw [hcard]; positivity⟩
  · exact ⟨fun hpos ↦ by rw [hcard] at hpos; omega, fun hP ↦ absurd hP hnP⟩

/-- Root count for $j^2 \equiv -2 \pmod m$ ($m \ge 1$) when solvable:
$|\mathrm{sqCongruenceRoots}\ (-2)\ m| = 2^{P_1(m) + P_3(m)}$. -/
theorem card_sqCongruenceRoots_neg_two_of_nonempty {m : ℕ} (hm : 1 ≤ m)
    (hne : (sqCongruenceRoots (-2) m).Nonempty) :
    (sqCongruenceRoots (-2) m).card =
      2 ^ (primeFactorsMod8Count 1 m + primeFactorsMod8Count 3 m) := by
  have hP := (sqCongruenceRoots_neg_two_nonempty_iff hm).mp hne
  rcases card_sqCongruenceRoots_general (Or.inr rfl) (r₁ := 1) (r₂ := 3)
    (by decide) (by decide) (by decide)
    (fun p hp hp2 ↦ by
      have : Fact p.Prime := ⟨hp⟩; simpa using ZMod.exists_sq_eq_neg_two_iff hp2) hm
    with ⟨_, hcard⟩ | ⟨hnP, _⟩
  · exact hcard
  · exact absurd hP hnP

private theorem isPrimitive_of_a_mul_c_eq_sq_sub_pm_two {c : ℤ} (hc : c = 2 ∨ c = -2)
    {f : BinaryQuadraticForm ℤ} {j : ℕ} (hb : f.b = 2 * (j : ℤ))
    (hac : f.a * f.c = (j : ℤ) ^ 2 - c ∨ f.a * f.c = c - (j : ℤ) ^ 2) : f.IsPrimitive := by
  rw [isPrimitive_iff]
  by_contra hne1
  obtain ⟨p, hp, hp_dvd⟩ := Nat.exists_prime_and_dvd hne1
  have hp_a : (p : ℤ) ∣ f.a := dvd_trans (Int.natCast_dvd_natCast.mpr hp_dvd) f.content_dvd_a
  have hp_b : (p : ℤ) ∣ 2 * (j : ℤ) :=
    hb ▸ dvd_trans (Int.natCast_dvd_natCast.mpr hp_dvd) f.content_dvd_b
  have hp_c : (p : ℤ) ∣ f.c := dvd_trans (Int.natCast_dvd_natCast.mpr hp_dvd) f.content_dvd_c
  by_cases hp2 : p = 2
  · subst hp2
    obtain ⟨u, hu⟩ := hp_a; obtain ⟨v, hv⟩ := hp_c
    have h4 : (4 : ℤ) ∣ ((j : ℤ) ^ 2 - c) := by
      rcases hac with h | h
      · exact ⟨u * v, by rw [← h, hu, hv]; ring⟩
      · exact ⟨-(u * v), by rw [show (j : ℤ) ^ 2 - c = -(f.a * f.c) by linarith, hu, hv]; ring⟩
    exact not_four_dvd_sq_sub_pm_two hc (j : ℤ) h4
  · have hp_not_2 : ¬ ((p : ℤ) ∣ 2) :=
      fun hd ↦ not_prime_dvd_two_of_ne_two hp hp2 (Int.natCast_dvd_natCast.mp hd)
    have hp_j := (Int.Prime.dvd_mul' hp hp_b).resolve_left hp_not_2
    have hp_ac : (p : ℤ) ∣ f.a * f.c := dvd_mul_of_dvd_left hp_a f.c
    have hp_c_dvd : (p : ℤ) ∣ c := by
      rcases hac with h | h
      · rw [h] at hp_ac; simpa using dvd_sub (dvd_pow hp_j two_ne_zero) hp_ac
      · rw [h] at hp_ac; simpa using dvd_add hp_ac (dvd_pow hp_j two_ne_zero)
    rcases hc with rfl | rfl
    · exact hp_not_2 hp_c_dvd
    · exact hp_not_2 (dvd_neg.mp hp_c_dvd)

/-- Automatic primitivity and discriminant $8$ for $[-m, 2 j, (2 - j^2) / m]$ when
$j \in \mathrm{sqCongruenceRoots}\ 2\ m$. -/
theorem discrim_and_isPrimitive_indef_of_mem_sqCongruenceRoots_two {m j : ℕ}
    (hj : j ∈ sqCongruenceRoots 2 m) :
    let f : BinaryQuadraticForm ℤ := ⟨-(m : ℤ), 2 * (j : ℤ), (2 - (j : ℤ) ^ 2) / (m : ℤ)⟩
    f.discrim = 8 ∧ f.IsPrimitive := by
  dsimp only
  set f : BinaryQuadraticForm ℤ := ⟨-(m : ℤ), 2 * (j : ℤ), (2 - (j : ℤ) ^ 2) / (m : ℤ)⟩
  have hmc : (m : ℤ) * f.c = 2 - (j : ℤ) ^ 2 :=
    Int.mul_ediv_cancel' (by simpa using dvd_neg.mpr (mem_sqCongruenceRoots.mp hj).2)
  refine ⟨by rw [discrim_def, _root_.discrim]; dsimp [f]; linear_combination 4 * hmc,
    isPrimitive_of_a_mul_c_eq_sq_sub_pm_two (Or.inl rfl) rfl
      (Or.inl (by dsimp [f]; linear_combination -hmc))⟩

/-- Automatic primitivity and discriminant $-8$ for $[m, 2 j, (j^2 + 2) / m]$ when
$j \in \mathrm{sqCongruenceRoots}\ (-2)\ m$. -/
theorem discrim_and_isPrimitive_def_of_mem_sqCongruenceRoots_neg_two {m j : ℕ}
    (hj : j ∈ sqCongruenceRoots (-2) m) :
    let f : BinaryQuadraticForm ℤ := ⟨(m : ℤ), 2 * (j : ℤ), ((j : ℤ) ^ 2 + 2) / (m : ℤ)⟩
    f.discrim = -8 ∧ f.IsPrimitive := by
  dsimp only
  set f : BinaryQuadraticForm ℤ := ⟨(m : ℤ), 2 * (j : ℤ), ((j : ℤ) ^ 2 + 2) / (m : ℤ)⟩
  have hmc : (m : ℤ) * f.c = (j : ℤ) ^ 2 + 2 :=
    Int.mul_ediv_cancel' (mem_sqCongruenceRoots_neg_two.mp hj).2
  refine ⟨by rw [discrim_def, _root_.discrim]; dsimp [f]; linear_combination -4 * hmc,
    isPrimitive_of_a_mul_c_eq_sq_sub_pm_two (Or.inr rfl) rfl
      (Or.inl (by dsimp [f]; linear_combination hmc))⟩

end Papers.arxiv_2503_08631

end
