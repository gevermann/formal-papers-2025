module

/-
Source paper attribution (adapted work):
- Title: Small composite numbers in orbits of linear maps
- Author: Jose Reyes
- Source: arXiv:2508.18305 (v1), https://arxiv.org/abs/2508.18305v1
- Copyright: Copyright © 2025 Jose Reyes (retained under CC BY 4.0)
- License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/
  Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
- Disclaimer of warranties: Provided "as-is" without warranties or conditions of any kind
  (see Section 5 of CC BY 4.0).
- Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
- Non-endorsement notice: Nothing in this formalization constitutes or implies endorsement
  by the author or licensor.
-/

public import Mathlib.NumberTheory.Padics.PadicVal.Basic

import Mathlib.Tactic.Positivity

/-!
# Backward-Orbit Difference Sequence and Valuation Stability

For integer linear maps $f(z) = a z + b$, iterating the formal inverse $f^{-1}(z) = (z - b) / a$
produces rational numbers $f^{-n}(z) = s_n / a^n$ whose numerators form the integer sequence
$$s_n = z - \sum_{j = 0}^{n - 1} a^j b.$$
This module defines `Int.orbitDiffSeq` for $(s_n)_{n \ge 0}$ (inside
`namespace Papers.arxiv_2508_18305`), establishes its recurrence, closed geometric-sum formula,
and monotonicity properties, proves the $p$-adic valuation dichotomy and stabilization laws in
$\mathbb{N}_\infty$ (`emultiplicity`) together with nonzero-guarded `padicValInt` corollaries,
formalizes $n$-stability (`Int.IsOrbitNStablePrime`) and its uniqueness, defines the threshold
$M = \sum_{j = 0}^{k + 1} a^j b$ (`Nat.cunninghamThreshold`), proves the existence of a prime
divisor of some $s_i$ ($1 \le i \le k + 1$) coprime to $a$ whenever $z > M$, and verifies the
worked numerical example $a = 2, b = 3, z = 32$.

## Main declarations (inside `Papers.arxiv_2508_18305`)

- `Int.orbitDiffSeq`, `Int.orbitDiffSeq_def`, `Int.orbitDiffSeq_zero`, `Int.orbitDiffSeq_one`,
  `Int.orbitDiffSeq_succ`, `Int.orbitDiffSeq_succ_sub`, `Int.orbitDiffSeq_sub_succ`: the numerator
  sequence $s_n = z - \sum_{j = 0}^{n - 1} a^j b$ and its one-step recurrence identities.
- `Int.mul_sub_one_orbitDiffSeq`, `Int.orbitDiffSeq_eq_sub_ediv`, `Int.strictAnti_orbitDiffSeq`,
  `Int.orbitDiffSeq_lt_self`: exact geometric-sum closed form and strict decrease for $a, b > 0$.
- `Int.emultiplicity_orbitDiffSeq_succ_of_gt`, `Int.emultiplicity_orbitDiffSeq_le_succ_of_le`,
  `Int.emultiplicity_orbitDiffSeq_succ_dichotomy`, `Int.emultiplicity_orbitDiffSeq_eq_of_gt`,
  `Int.padicValInt_orbitDiffSeq_succ_of_gt`, `Int.padicValInt_orbitDiffSeq_le_succ_of_le`,
  `Int.padicValInt_orbitDiffSeq_succ_dichotomy`, `Int.padicValInt_orbitDiffSeq_eq_of_gt`:
  $p$-adic valuation dichotomy and stabilization for primes $p \mid a$ when $\gcd(a, b) = 1$.
- `Int.IsOrbitNStablePrime`, `Int.isOrbitNStablePrime_def`, `Int.isOrbitNStablePrime_iff`,
  `Int.IsOrbitNStablePrime.eq`,
  `Int.emultiplicity_orbitDiffSeq_le_succ_of_not_isOrbitNStablePrime`: $n$-stability of prime
  divisors of $a$, uniqueness of the stability index, and valuation monotonicity at non-stable
  indices.
- `Nat.cunninghamThreshold`, `Nat.cunninghamThreshold_def`, `Nat.cunninghamThreshold_pos`,
  `Int.natCast_cunninghamThreshold`, `Int.orbitDiffSeq_pos_of_cunninghamThreshold_lt`,
  `Int.exists_prime_dvd_orbitDiffSeq_not_dvd`,
  `Int.exists_prime_dvd_orbitDiffSeq_of_cunninghamThreshold_lt`: the threshold
  $M = \sum_{j = 0}^{k + 1} a^j b$ and existence of a prime factor $p \mid s_i$ with $p \nmid a$
  for some $1 \le i \le k + 1$ when $z > M$.
- `Nat.cunninghamThreshold_two_three`, `Int.orbitDiffSeq_two_three_32_one`,
  `Int.orbitDiffSeq_two_three_32_two`, `Int.orbitDiffSeq_two_three_32_three`,
  `Int.orbitDiffSeq_two_three_32_four`, `Int.least_natAbs_orbitDiffSeq_two_three_32`: worked
  calculations for $f(z) = 2 z + 3$ at root $z = 32$.

## Source correspondence

Cites Jose Reyes, *Small composite numbers in orbits of linear maps*, `arXiv:2508.18305v1`
(`main.tex`, Section 3 `\label{Yaysection}`):

- `\label{s seq}`: `Int.orbitDiffSeq`, `Int.orbitDiffSeq_def`, `Int.orbitDiffSeq_zero`,
  `Int.orbitDiffSeq_one`, `Int.orbitDiffSeq_succ`, `Int.orbitDiffSeq_succ_sub`,
  `Int.orbitDiffSeq_sub_succ`, `Int.pow_mul_add_sum_eq_pow_mul_orbitDiffSeq_add_sum`,
  `Int.mul_sub_one_orbitDiffSeq`, `Int.orbitDiffSeq_eq_sub_ediv`, `Int.strictAnti_orbitDiffSeq`,
  `Int.orbitDiffSeq_lt_self`.
- `\label{ValLemma}`: `Int.emultiplicity_orbitDiffSeq_succ_of_gt`,
  `Int.emultiplicity_orbitDiffSeq_le_succ_of_le`,
  `Int.emultiplicity_orbitDiffSeq_succ_dichotomy`, `Int.emultiplicity_orbitDiffSeq_eq_of_gt`,
  `Int.padicValInt_orbitDiffSeq_succ_of_gt`, `Int.padicValInt_orbitDiffSeq_le_succ_of_le`,
  `Int.padicValInt_orbitDiffSeq_succ_dichotomy`, `Int.padicValInt_orbitDiffSeq_eq_of_gt`.
- `\label{nstable}`: `Int.IsOrbitNStablePrime`, `Int.isOrbitNStablePrime_def`,
  `Int.isOrbitNStablePrime_iff`, `Int.IsOrbitNStablePrime.eq`,
  `Int.emultiplicity_orbitDiffSeq_le_succ_of_not_isOrbitNStablePrime`.
- `\label{MainLemma}`: `Nat.cunninghamThreshold`, `Nat.cunninghamThreshold_def`,
  `Nat.cunninghamThreshold_pos`, `Int.natCast_cunninghamThreshold`,
  `Int.orbitDiffSeq_pos_of_cunninghamThreshold_lt`, `Int.exists_prime_dvd_orbitDiffSeq_not_dvd`,
  `Int.exists_prime_dvd_orbitDiffSeq_of_cunninghamThreshold_lt`.
- Section 3 worked example ($a = 2, b = 3, z = 32$): `Nat.cunninghamThreshold_two_three`,
  `Int.orbitDiffSeq_two_three_32_one`, `Int.orbitDiffSeq_two_three_32_two`,
  `Int.orbitDiffSeq_two_three_32_three`, `Int.orbitDiffSeq_two_three_32_four`,
  `Int.least_natAbs_orbitDiffSeq_two_three_32`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_18305

section OrbitDiffSeq

namespace Int

/-- The backward-orbit numerator sequence $s_n = z - \sum_{j = 0}^{n - 1} a^j b$ associated with
the affine map $z \mapsto a z + b$, defined over $\mathbb{Z}$ so negative values for large $n$
suffer no truncation. -/
def orbitDiffSeq (a b z : ℤ) (n : ℕ) : ℤ :=
  z - ∑ j ∈ Finset.range n, a ^ j * b

/-- Explicit sum expansion of `Int.orbitDiffSeq`. -/
theorem orbitDiffSeq_def (a b z : ℤ) (n : ℕ) :
    orbitDiffSeq a b z n = z - ∑ j ∈ Finset.range n, a ^ j * b :=
  rfl

/-- Value at index $0$: $s_0 = z$. -/
@[simp, grind =]
theorem orbitDiffSeq_zero (a b z : ℤ) : orbitDiffSeq a b z 0 = z := by
  simp [orbitDiffSeq]

/-- Initial term $s_1 = z - b$ of `Int.orbitDiffSeq`. -/
@[simp, grind =]
theorem orbitDiffSeq_one (a b z : ℤ) : orbitDiffSeq a b z 1 = z - b := by
  simp [orbitDiffSeq]

/-- One-step recurrence $s_{n + 1} = s_n - a^n b$ for `Int.orbitDiffSeq`. -/
theorem orbitDiffSeq_succ (a b z : ℤ) (n : ℕ) :
    orbitDiffSeq a b z (n + 1) = orbitDiffSeq a b z n - a ^ n * b := by
  rw [orbitDiffSeq, orbitDiffSeq, Finset.sum_range_succ]
  ring

/-- Forward difference $s_{n + 1} - s_n = -a^n b$ of consecutive terms of `Int.orbitDiffSeq`. -/
theorem orbitDiffSeq_succ_sub (a b z : ℤ) (n : ℕ) :
    orbitDiffSeq a b z (n + 1) - orbitDiffSeq a b z n = -(a ^ n * b) := by
  rw [orbitDiffSeq_succ]
  ring

/-- Backward difference $s_n - s_{n + 1} = a^n b$ of consecutive terms of `Int.orbitDiffSeq`. -/
theorem orbitDiffSeq_sub_succ (a b z : ℤ) (n : ℕ) :
    orbitDiffSeq a b z n - orbitDiffSeq a b z (n + 1) = a ^ n * b := by
  rw [orbitDiffSeq_succ]
  ring

/-- Exact algebraic identity relating the $m$-step forward affine sum $a^m z + \sum_{j < m} a^j b$
to the $n$-step backward numerator $s_n$:
$a^m z + \sum_{j = 0}^{m - 1} a^j b = a^m s_n + \sum_{j = 0}^{m + n - 1} a^j b$. -/
theorem pow_mul_add_sum_eq_pow_mul_orbitDiffSeq_add_sum (a b z : ℤ) (m n : ℕ) :
    a ^ m * z + ∑ j ∈ Finset.range m, a ^ j * b =
      a ^ m * orbitDiffSeq a b z n + ∑ j ∈ Finset.range (m + n), a ^ j * b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [orbitDiffSeq_succ, Nat.add_succ, Finset.sum_range_succ, pow_add, mul_sub, ih]
    ring

/-- Clearing-denominators geometric-sum identity $(a - 1) s_n = (a - 1) z - b (a^n - 1)$. -/
theorem mul_sub_one_orbitDiffSeq (a b z : ℤ) (n : ℕ) :
    (a - 1) * orbitDiffSeq a b z n = (a - 1) * z - b * (a ^ n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [orbitDiffSeq_succ, mul_sub, ih, pow_succ]
    ring

private lemma sub_one_dvd_pow_sub_one (a : ℤ) (n : ℕ) : a - 1 ∣ a ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨a * q + 1, ?_⟩
    calc
      a ^ (n + 1) - 1 = a * (a ^ n - 1) + (a - 1) := by ring
      _ = a * ((a - 1) * q) + (a - 1) := by rw [hq]
      _ = (a - 1) * (a * q + 1) := by ring

/-- Closed geometric-series formula $s_n = z - b \cdot \frac{a^n - 1}{a - 1}$ for $a \ne 1$, where
integer division is exact because $a - 1 \mid a^n - 1$. -/
theorem orbitDiffSeq_eq_sub_ediv {a : ℤ} (ha : a ≠ 1) (b z : ℤ) (n : ℕ) :
    orbitDiffSeq a b z n = z - b * ((a ^ n - 1) / (a - 1)) := by
  have ha1 : a - 1 ≠ 0 := sub_ne_zero.mpr ha
  have hdvd : a - 1 ∣ a ^ n - 1 := sub_one_dvd_pow_sub_one a n
  apply mul_left_cancel₀ ha1
  calc
    (a - 1) * orbitDiffSeq a b z n = (a - 1) * z - b * (a ^ n - 1) :=
      mul_sub_one_orbitDiffSeq a b z n
    _ = (a - 1) * z - b * ((a - 1) * ((a ^ n - 1) / (a - 1))) := by
      rw [Int.mul_ediv_cancel' hdvd]
    _ = (a - 1) * (z - b * ((a ^ n - 1) / (a - 1))) := by ring

/-- When $a > 0$ and $b > 0$, the sequence $n \mapsto s_n$ is strictly decreasing on $\mathbb{N}$.
-/
theorem strictAnti_orbitDiffSeq {a b : ℤ} (ha : 0 < a) (hb : 0 < b) (z : ℤ) :
    StrictAnti (orbitDiffSeq a b z) := by
  refine strictAnti_nat_of_succ_lt fun n ↦ ?_
  rw [orbitDiffSeq_succ]
  have hpos : 0 < a ^ n * b := mul_pos (pow_pos ha n) hb
  linarith

/-- When $a > 0$, $b > 0$, and $n \ge 1$, the term $s_n$ is strictly smaller than the initial value
$z$. -/
theorem orbitDiffSeq_lt_self {a b z : ℤ} {n : ℕ} (ha : 0 < a) (hb : 0 < b) (hn : 1 ≤ n) :
    orbitDiffSeq a b z n < z := by
  have hn0 : 0 < n := Nat.pos_of_ne_zero (by omega)
  simpa only [orbitDiffSeq_zero] using strictAnti_orbitDiffSeq ha hb z hn0

end Int

end OrbitDiffSeq

section ValuationAndStability

namespace Int

private lemma pos_padicValNat_of_prime_dvd {p a : ℕ} (ha : 0 < a) (hp : p.Prime) (hpa : p ∣ a) :
    0 < padicValNat p a := by
  have hFact : Fact p.Prime := ⟨hp⟩
  rw [Nat.padicValNat_def]
  exact Nat.pos_of_ne_zero (Nat.ne_zero_of_lt (one_le_multiplicity_of_dvd ha.ne' hpa))

private lemma emultiplicity_natCast_eq_padicValInt {p : ℕ} (hp : p ≠ 1) {x : ℤ} (hx : x ≠ 0) :
    emultiplicity (p : ℤ) x = (padicValInt p x : ℕ∞) := by
  have hfin : FiniteMultiplicity (p : ℤ) x :=
    Int.finiteMultiplicity_iff.mpr ⟨by simpa only [Int.natAbs_natCast] using hp, hx⟩
  rw [hfin.emultiplicity_eq_multiplicity, padicValInt.of_ne_one_ne_zero]

private lemma emultiplicity_pow_mul_of_coprime {a b p : ℕ} (ha : 0 < a) (hab : Nat.Coprime a b)
    (hp : p.Prime) (hpa : p ∣ a) (n : ℕ) :
    emultiplicity (p : ℤ) ((a : ℤ) ^ n * (b : ℤ)) = ((n * padicValNat p a : ℕ) : ℕ∞) := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpb : ¬ p ∣ b := hp.coprime_iff_not_dvd.mp (hab.coprime_dvd_left hpa)
  have hpbZ : ¬ (p : ℤ) ∣ (b : ℤ) := mod_cast hpb
  rw [emultiplicity_mul hpZ, emultiplicity_pow hpZ, Int.natCast_emultiplicity,
    ← multiplicity_eq_emultiplicity_of_ne_one hp.ne_one ha.ne', ← Nat.padicValNat_def,
    emultiplicity_eq_zero.mpr hpbZ, add_zero, Nat.cast_mul]

/-- If $a > 0$, $\gcd(a, b) = 1$, $p$ is a prime dividing $a$, and $\nu_p(s_n) > n \nu_p(a)$ in
$\mathbb{N}_\infty$, then $\nu_p(s_{n + 1}) = n \nu_p(a)$. -/
theorem emultiplicity_orbitDiffSeq_succ_of_gt {a b p n : ℕ} {z : ℤ}
    (ha : 0 < a) (hab : Nat.Coprime a b) (hp : p.Prime) (hpa : p ∣ a)
    (hgt : ((n * padicValNat p a : ℕ) : ℕ∞) <
      emultiplicity (p : ℤ) (orbitDiffSeq a b z n)) :
    emultiplicity (p : ℤ) (orbitDiffSeq a b z (n + 1)) =
      ((n * padicValNat p a : ℕ) : ℕ∞) := by
  have hterm := emultiplicity_pow_mul_of_coprime ha hab hp hpa n
  rw [orbitDiffSeq_succ, emultiplicity_sub_of_gt (hterm.symm ▸ hgt), hterm]

/-- Whenever $\nu_p(s_n) \le n \nu_p(a)$ in $\mathbb{N}_\infty$, the extended $p$-multiplicity does
not decrease at step $n$: $\nu_p(s_n) \le \nu_p(s_{n + 1})$. -/
theorem emultiplicity_orbitDiffSeq_le_succ_of_le {a b p n : ℕ} {z : ℤ}
    (hle : emultiplicity (p : ℤ) (orbitDiffSeq a b z n) ≤ ((n * padicValNat p a : ℕ) : ℕ∞)) :
    emultiplicity (p : ℤ) (orbitDiffSeq a b z n) ≤
      emultiplicity (p : ℤ) (orbitDiffSeq a b z (n + 1)) := by
  cases hm : emultiplicity (p : ℤ) (orbitDiffSeq a b z n) with
  | top =>
    exact absurd (top_le_iff.mp (hm ▸ hle)) (ENat.natCast_ne_top _)
  | coe k =>
    have hle_nat : k ≤ n * padicValNat p a := Nat.cast_le.mp (hm ▸ hle)
    have hdvd_sn : (p : ℤ) ^ k ∣ orbitDiffSeq a b z n :=
      pow_dvd_of_le_emultiplicity (by simp only [hm, le_refl])
    have hdvd_a : p ^ padicValNat p a ∣ a :=
      ⟨a.divMaxPow p, by rw [mul_comm, Nat.divMaxPow_mul_pow_padicValNat]⟩
    have hdvd_an : p ^ (n * padicValNat p a) ∣ a ^ n := by
      rw [mul_comm, pow_mul]
      exact pow_dvd_pow_of_dvd hdvd_a n
    have hdvd_term_nat : p ^ k ∣ a ^ n * b :=
      ((Nat.pow_dvd_pow p hle_nat).trans hdvd_an).trans (dvd_mul_right _ _)
    have hdvd_term : (p : ℤ) ^ k ∣ (a : ℤ) ^ n * (b : ℤ) := by
      exact_mod_cast hdvd_term_nat
    rw [orbitDiffSeq_succ]
    exact le_emultiplicity_of_pow_dvd (dvd_sub hdvd_sn hdvd_term)

/-- Two-branch $p$-adic valuation dichotomy for `Int.orbitDiffSeq` at a prime divisor $p \mid a$
with $a > 0$ and $\gcd(a, b) = 1$: either $\nu_p(s_n) > n \nu_p(a)$ and
$\nu_p(s_{n + 1}) = n \nu_p(a)$, or $\nu_p(s_n) \le n \nu_p(a)$ and
$\nu_p(s_n) \le \nu_p(s_{n + 1})$. -/
theorem emultiplicity_orbitDiffSeq_succ_dichotomy {a b p n : ℕ} {z : ℤ}
    (ha : 0 < a) (hab : Nat.Coprime a b) (hp : p.Prime) (hpa : p ∣ a) :
    (((n * padicValNat p a : ℕ) : ℕ∞) < emultiplicity (p : ℤ) (orbitDiffSeq a b z n) ∧
        emultiplicity (p : ℤ) (orbitDiffSeq a b z (n + 1)) =
          ((n * padicValNat p a : ℕ) : ℕ∞)) ∨
      (emultiplicity (p : ℤ) (orbitDiffSeq a b z n) ≤ ((n * padicValNat p a : ℕ) : ℕ∞) ∧
        emultiplicity (p : ℤ) (orbitDiffSeq a b z n) ≤
          emultiplicity (p : ℤ) (orbitDiffSeq a b z (n + 1))) := by
  rcases lt_or_ge ((n * padicValNat p a : ℕ) : ℕ∞)
      (emultiplicity (p : ℤ) (orbitDiffSeq a b z n)) with hgt | hle
  · exact Or.inl ⟨hgt, emultiplicity_orbitDiffSeq_succ_of_gt ha hab hp hpa hgt⟩
  · exact Or.inr ⟨hle, emultiplicity_orbitDiffSeq_le_succ_of_le hle⟩

/-- Valuation stabilization: if $a > 0$, $\gcd(a, b) = 1$, $p$ is a prime dividing $a$, and
$\nu_p(s_{n + 1}) = n \nu_p(a)$, then $\nu_p(s_{n_1}) = n \nu_p(a)$ for every $n_1 > n$. -/
theorem emultiplicity_orbitDiffSeq_eq_of_gt {a b p n n₁ : ℕ} {z : ℤ}
    (ha : 0 < a) (hab : Nat.Coprime a b) (hp : p.Prime) (hpa : p ∣ a)
    (hval : emultiplicity (p : ℤ) (orbitDiffSeq a b z (n + 1)) =
      ((n * padicValNat p a : ℕ) : ℕ∞))
    (hgt : n < n₁) :
    emultiplicity (p : ℤ) (orbitDiffSeq a b z n₁) = ((n * padicValNat p a : ℕ) : ℕ∞) := by
  have hpos : 0 < padicValNat p a := pos_padicValNat_of_prime_dvd ha hp hpa
  refine Nat.le_induction hval (fun m hm ih ↦ ?_) n₁ (Nat.succ_le_of_lt hgt)
  have hnm : n < m := Nat.lt_of_succ_le hm
  have hmul_lt : n * padicValNat p a < m * padicValNat p a :=
    Nat.mul_lt_mul_of_pos_right hnm hpos
  have hterm := emultiplicity_pow_mul_of_coprime ha hab hp hpa m
  have hlt_emult :
      emultiplicity (p : ℤ) (orbitDiffSeq a b z m) <
        emultiplicity (p : ℤ) ((a : ℤ) ^ m * (b : ℤ)) := by
    rw [ih, hterm]
    exact Nat.cast_lt.mpr hmul_lt
  rw [orbitDiffSeq_succ, ← neg_sub, emultiplicity_neg, emultiplicity_sub_of_gt hlt_emult, ih]

/-- Finite `padicValInt` form of the strict drop branch: if $s_n \ne 0$ and
$\nu_p(s_n) > n \nu_p(a)$ at a prime $p \mid a$ with $a > 0$ and $\gcd(a, b) = 1$, then
$\nu_p(s_{n + 1}) = n \nu_p(a)$. -/
theorem padicValInt_orbitDiffSeq_succ_of_gt {a b p n : ℕ} {z : ℤ}
    (ha : 0 < a) (hab : Nat.Coprime a b) (hp : p.Prime) (hpa : p ∣ a)
    (hn0 : orbitDiffSeq a b z n ≠ 0)
    (hgt : n * padicValNat p a < padicValInt p (orbitDiffSeq a b z n)) :
    padicValInt p (orbitDiffSeq a b z (n + 1)) = n * padicValNat p a := by
  have hgt' :
      ((n * padicValNat p a : ℕ) : ℕ∞) < emultiplicity (p : ℤ) (orbitDiffSeq a b z n) := by
    rw [emultiplicity_natCast_eq_padicValInt hp.ne_one hn0]
    exact Nat.cast_lt.mpr hgt
  have heq := emultiplicity_orbitDiffSeq_succ_of_gt ha hab hp hpa hgt'
  rw [padicValInt.of_ne_one_ne_zero]
  exact multiplicity_eq_of_emultiplicity_eq_some heq

/-- Finite `padicValInt` form of the non-decreasing branch when $s_n \ne 0$ and $s_{n + 1} \ne 0$:
if $\nu_p(s_n) \le n \nu_p(a)$ for a prime $p$, then $\nu_p(s_n) \le \nu_p(s_{n + 1})$. -/
theorem padicValInt_orbitDiffSeq_le_succ_of_le {a b p n : ℕ} {z : ℤ}
    (hp : p.Prime) (hn0 : orbitDiffSeq a b z n ≠ 0) (hn1 : orbitDiffSeq a b z (n + 1) ≠ 0)
    (hle : padicValInt p (orbitDiffSeq a b z n) ≤ n * padicValNat p a) :
    padicValInt p (orbitDiffSeq a b z n) ≤ padicValInt p (orbitDiffSeq a b z (n + 1)) := by
  have hle' :
      emultiplicity (p : ℤ) (orbitDiffSeq a b z n) ≤ ((n * padicValNat p a : ℕ) : ℕ∞) := by
    rw [emultiplicity_natCast_eq_padicValInt hp.ne_one hn0]
    exact Nat.cast_le.mpr hle
  have hmono := emultiplicity_orbitDiffSeq_le_succ_of_le hle'
  rw [emultiplicity_natCast_eq_padicValInt hp.ne_one hn0,
    emultiplicity_natCast_eq_padicValInt hp.ne_one hn1] at hmono
  exact Nat.cast_le.mp hmono

/-- Finite `padicValInt` valuation dichotomy when $s_n \ne 0$ and $s_{n + 1} \ne 0$ at a prime
divisor $p \mid a$ with $a > 0$ and $\gcd(a, b) = 1$. -/
theorem padicValInt_orbitDiffSeq_succ_dichotomy {a b p n : ℕ} {z : ℤ}
    (ha : 0 < a) (hab : Nat.Coprime a b) (hp : p.Prime) (hpa : p ∣ a)
    (hn0 : orbitDiffSeq a b z n ≠ 0) (hn1 : orbitDiffSeq a b z (n + 1) ≠ 0) :
    (n * padicValNat p a < padicValInt p (orbitDiffSeq a b z n) ∧
        padicValInt p (orbitDiffSeq a b z (n + 1)) = n * padicValNat p a) ∨
      (padicValInt p (orbitDiffSeq a b z n) ≤ n * padicValNat p a ∧
        padicValInt p (orbitDiffSeq a b z n) ≤ padicValInt p (orbitDiffSeq a b z (n + 1))) := by
  rcases lt_or_ge (n * padicValNat p a) (padicValInt p (orbitDiffSeq a b z n)) with hgt | hle
  · exact Or.inl ⟨hgt, padicValInt_orbitDiffSeq_succ_of_gt ha hab hp hpa hn0 hgt⟩
  · exact Or.inr ⟨hle, padicValInt_orbitDiffSeq_le_succ_of_le hp hn0 hn1 hle⟩

/-- Finite `padicValInt` stabilization when $s_{n + 1} \ne 0$: if
$\nu_p(s_{n + 1}) = n \nu_p(a)$ at a prime $p \mid a$ with $a > 0$ and $\gcd(a, b) = 1$, then
$\nu_p(s_{n_1}) = n \nu_p(a)$ for every $n_1 > n$. -/
theorem padicValInt_orbitDiffSeq_eq_of_gt {a b p n n₁ : ℕ} {z : ℤ}
    (ha : 0 < a) (hab : Nat.Coprime a b) (hp : p.Prime) (hpa : p ∣ a)
    (hn1 : orbitDiffSeq a b z (n + 1) ≠ 0)
    (hval : padicValInt p (orbitDiffSeq a b z (n + 1)) = n * padicValNat p a)
    (hgt : n < n₁) :
    padicValInt p (orbitDiffSeq a b z n₁) = n * padicValNat p a := by
  have hval' :
      emultiplicity (p : ℤ) (orbitDiffSeq a b z (n + 1)) =
        ((n * padicValNat p a : ℕ) : ℕ∞) := by
    rw [emultiplicity_natCast_eq_padicValInt hp.ne_one hn1, hval]
  have heq := emultiplicity_orbitDiffSeq_eq_of_gt ha hab hp hpa hval' hgt
  rw [padicValInt.of_ne_one_ne_zero]
  exact multiplicity_eq_of_emultiplicity_eq_some heq

/-- A prime $p$ dividing $a$ is $n$-stable for `Int.orbitDiffSeq a b z` (at $n \ge 1$) if the
extended $p$-adic valuation of $s_{n + 1}$ equals $n \nu_p(a)$. -/
def IsOrbitNStablePrime (a b : ℕ) (z : ℤ) (p n : ℕ) : Prop :=
  p.Prime ∧ p ∣ a ∧ 1 ≤ n ∧
    emultiplicity (p : ℤ) (orbitDiffSeq a b z (n + 1)) = ((n * padicValNat p a : ℕ) : ℕ∞)

/-- Definitional expansion of `Int.IsOrbitNStablePrime`. -/
theorem isOrbitNStablePrime_def (a b : ℕ) (z : ℤ) (p n : ℕ) :
    IsOrbitNStablePrime a b z p n =
      (p.Prime ∧ p ∣ a ∧ 1 ≤ n ∧
        emultiplicity (p : ℤ) (orbitDiffSeq a b z (n + 1)) =
          ((n * padicValNat p a : ℕ) : ℕ∞)) :=
  rfl

/-- Unfolding characterization of `Int.IsOrbitNStablePrime`. -/
@[simp, grind =]
theorem isOrbitNStablePrime_iff {a b : ℕ} {z : ℤ} {p n : ℕ} :
    IsOrbitNStablePrime a b z p n ↔
      p.Prime ∧ p ∣ a ∧ 1 ≤ n ∧
        emultiplicity (p : ℤ) (orbitDiffSeq a b z (n + 1)) =
          ((n * padicValNat p a : ℕ) : ℕ∞) :=
  Iff.rfl

private lemma not_isOrbitNStablePrime_of_lt {a b p n₁ n₂ : ℕ} {z : ℤ}
    (ha : 0 < a) (hab : Nat.Coprime a b)
    (h₁ : IsOrbitNStablePrime a b z p n₁) (h₂ : IsOrbitNStablePrime a b z p n₂)
    (hlt : n₁ < n₂) : False := by
  rcases h₁ with ⟨hp, hpa, -, hval₁⟩
  rcases h₂ with ⟨-, -, -, hval₂⟩
  have hstab :=
    emultiplicity_orbitDiffSeq_eq_of_gt ha hab hp hpa hval₁ (Nat.lt_succ_of_lt hlt)
  have heq : n₁ * padicValNat p a = n₂ * padicValNat p a :=
    Nat.cast_inj.mp (hstab.symm.trans hval₂)
  have hpos : 0 < padicValNat p a := pos_padicValNat_of_prime_dvd ha hp hpa
  exact hlt.ne (Nat.eq_of_mul_eq_mul_right hpos heq)

/-- Each prime dividing $a$ (for $a > 0$ with $\gcd(a, b) = 1$) can be $n$-stable for at most one
positive index $n$. -/
theorem IsOrbitNStablePrime.eq {a b p n₁ n₂ : ℕ} {z : ℤ}
    (ha : 0 < a) (hab : Nat.Coprime a b)
    (h₁ : IsOrbitNStablePrime a b z p n₁) (h₂ : IsOrbitNStablePrime a b z p n₂) :
    n₁ = n₂ := by
  rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
  · exact False.elim (not_isOrbitNStablePrime_of_lt ha hab h₁ h₂ hlt)
  · rfl
  · exact False.elim (not_isOrbitNStablePrime_of_lt ha hab h₂ h₁ hgt)

/-- If $a > 0$, $\gcd(a, b) = 1$, $p$ is a prime dividing $a$, $n \ge 1$, and $p$ is not
$n$-stable, then $\nu_p(s_n) \le \nu_p(s_{n + 1})$ in $\mathbb{N}_\infty$. -/
theorem emultiplicity_orbitDiffSeq_le_succ_of_not_isOrbitNStablePrime {a b p n : ℕ} {z : ℤ}
    (ha : 0 < a) (hab : Nat.Coprime a b) (hp : p.Prime) (hpa : p ∣ a) (hn : 1 ≤ n)
    (hnot : ¬ IsOrbitNStablePrime a b z p n) :
    emultiplicity (p : ℤ) (orbitDiffSeq a b z n) ≤
      emultiplicity (p : ℤ) (orbitDiffSeq a b z (n + 1)) := by
  rcases emultiplicity_orbitDiffSeq_succ_dichotomy (z := z) (n := n) ha hab hp hpa with
    ⟨-, heq⟩ | ⟨-, hle⟩
  · exact absurd ⟨hp, hpa, hn, heq⟩ hnot
  · exact hle

end Int

end ValuationAndStability

section ThresholdAndMainLemma

/-- The threshold $M = \sum_{j = 0}^{k + 1} a^j b$, where $k$ is the number of distinct prime
factors of $a$, above which `Int.orbitDiffSeq` is guaranteed to acquire a prime divisor coprime to
$a$ among its first $k + 1$ terms. -/
def Nat.cunninghamThreshold (a b : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (a.primeFactors.card + 2), a ^ j * b

/-- Definitional sum expansion of `Nat.cunninghamThreshold`. -/
theorem Nat.cunninghamThreshold_def (a b : ℕ) :
    Nat.cunninghamThreshold a b = ∑ j ∈ Finset.range (a.primeFactors.card + 2), a ^ j * b :=
  rfl

/-- Whenever $b > 0$, the threshold `Nat.cunninghamThreshold a b` is strictly positive. -/
theorem Nat.cunninghamThreshold_pos {a b : ℕ} (hb : 0 < b) :
    0 < Nat.cunninghamThreshold a b := by
  rw [Nat.cunninghamThreshold_def]
  have hmem : 0 ∈ Finset.range (a.primeFactors.card + 2) := Finset.mem_range.mpr (by omega)
  have hle : a ^ 0 * b ≤ ∑ j ∈ Finset.range (a.primeFactors.card + 2), a ^ j * b :=
    Finset.single_le_sum (f := fun j ↦ a ^ j * b) (fun _ _ ↦ Nat.zero_le _) hmem
  rw [pow_zero, one_mul] at hle
  exact lt_of_lt_of_le hb hle

namespace Int

/-- Integer cast expansion of `Nat.cunninghamThreshold`. -/
@[simp, grind =]
theorem natCast_cunninghamThreshold (a b : ℕ) :
    (Nat.cunninghamThreshold a b : ℤ) =
      ∑ j ∈ Finset.range (a.primeFactors.card + 2), (a : ℤ) ^ j * b := by
  simp [Nat.cunninghamThreshold_def]

/-- Whenever $z$ strictly exceeds `Nat.cunninghamThreshold a b`, every term $s_i$ for
$0 \le i \le k + 2$ is strictly positive. -/
theorem orbitDiffSeq_pos_of_cunninghamThreshold_lt {a b i : ℕ} {z : ℤ}
    (hz : (Nat.cunninghamThreshold a b : ℤ) < z) (hi : i ≤ a.primeFactors.card + 2) :
    0 < orbitDiffSeq a b z i := by
  rw [natCast_cunninghamThreshold] at hz
  rw [orbitDiffSeq_def]
  have hsub :
      ∑ j ∈ Finset.range i, (a : ℤ) ^ j * b ≤
        ∑ j ∈ Finset.range (a.primeFactors.card + 2), (a : ℤ) ^ j * b :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hi) fun _ _ _ ↦ by positivity
  linarith

private lemma dvd_of_forall_prime_emultiplicity_le {x y : ℤ} (hx : 0 < x) (hy : 0 < y)
    (h : ∀ p : ℕ, p.Prime → emultiplicity (p : ℤ) x ≤ emultiplicity (p : ℤ) y) :
    x ∣ y := by
  have hx0 : x.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hx.ne'
  have hy0 : y.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hy.ne'
  suffices hdvd : x.natAbs ∣ y.natAbs by
    rwa [← Int.natAbs_dvd_natAbs]
  rw [← Nat.factorization_le_iff_dvd hx0 hy0]
  intro p
  by_cases hp : p.Prime
  · have hle := h p hp
    rw [← Int.emultiplicity_natAbs, ← Int.emultiplicity_natAbs,
      ← multiplicity_eq_emultiplicity_of_ne_one hp.ne_one hx0,
      ← multiplicity_eq_emultiplicity_of_ne_one hp.ne_one hy0] at hle
    rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp]
    exact Nat.cast_le.mp hle
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

private lemma exists_nonstable_index {a b : ℕ} (z : ℤ) (ha : 0 < a) (hab : Nat.Coprime a b) :
    ∃ i, 1 ≤ i ∧ i ≤ a.primeFactors.card + 1 ∧
      ∀ p ∈ a.primeFactors, ¬ IsOrbitNStablePrime a b z p i := by
  classical
  by_contra h
  push Not at h
  let S : Finset ℕ := Finset.Icc 1 (a.primeFactors.card + 1)
  have hS : ∀ i, ∃ p, i ∈ S → p ∈ a.primeFactors ∧ IsOrbitNStablePrime a b z p i := by
    intro i
    by_cases hi : i ∈ S
    · rw [Finset.mem_Icc] at hi
      obtain ⟨p, hp, hst⟩ := h i hi.1 hi.2
      exact ⟨p, fun _ ↦ ⟨hp, hst⟩⟩
    · exact ⟨0, fun hmem ↦ absurd hmem hi⟩
  choose f hf using hS
  have hmaps : Set.MapsTo f S a.primeFactors := fun i hi ↦ (hf i hi).1
  have hinj : Set.InjOn f S := by
    intro i₁ hi₁ i₂ hi₂ heq
    have h₁ : IsOrbitNStablePrime a b z (f i₁) i₁ := (hf i₁ hi₁).2
    have h₂ : IsOrbitNStablePrime a b z (f i₁) i₂ := heq ▸ (hf i₂ hi₂).2
    exact h₁.eq ha hab h₂
  have hcard : S.card ≤ a.primeFactors.card := Finset.card_le_card_of_injOn f hmaps hinj
  have hScard : S.card = a.primeFactors.card + 1 := by
    simp [S]
  omega

/-- Let $a, b$ be coprime positive integers and let $k$ be the number of distinct prime factors of
$a$. If $z > \sum_{j = 0}^{k + 1} a^j b$, then there exists an index $i$ with $1 \le i \le k + 1$
and a prime $p$ such that $p \mid s_i$ and $p \nmid a$. -/
theorem exists_prime_dvd_orbitDiffSeq_not_dvd {a b : ℕ} {z : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b)
    (hz : (∑ j ∈ Finset.range (a.primeFactors.card + 2), (a : ℤ) ^ j * b) < z) :
    ∃ i, 1 ≤ i ∧ i ≤ a.primeFactors.card + 1 ∧
      ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ orbitDiffSeq a b z i ∧ ¬ p ∣ a := by
  by_contra hcontra
  push Not at hcontra
  obtain ⟨i, hi1, hik, hnonstable⟩ := exists_nonstable_index z ha hab
  have hz' : (Nat.cunninghamThreshold a b : ℤ) < z := by
    rwa [natCast_cunninghamThreshold]
  have hsi_pos : 0 < orbitDiffSeq a b z i :=
    orbitDiffSeq_pos_of_cunninghamThreshold_lt hz' (by omega)
  have hsi1_pos : 0 < orbitDiffSeq a b z (i + 1) :=
    orbitDiffSeq_pos_of_cunninghamThreshold_lt hz' (by omega)
  have hdvd_succ : orbitDiffSeq a b z i ∣ orbitDiffSeq a b z (i + 1) := by
    refine dvd_of_forall_prime_emultiplicity_le hsi_pos hsi1_pos fun p hp ↦ ?_
    by_cases hp_dvd : (p : ℤ) ∣ orbitDiffSeq a b z i
    · have hpa : p ∣ a := hcontra i hi1 hik p hp hp_dvd
      have hmem : p ∈ a.primeFactors := hp.mem_primeFactors hpa ha.ne'
      exact emultiplicity_orbitDiffSeq_le_succ_of_not_isOrbitNStablePrime ha hab hp hpa hi1
        (hnonstable p hmem)
    · simp [emultiplicity_eq_zero.mpr hp_dvd]
  have hdvd_diff : orbitDiffSeq a b z i ∣ (a : ℤ) ^ i * b := by
    rw [← orbitDiffSeq_sub_succ a b z i]
    exact dvd_sub dvd_rfl hdvd_succ
  have hterm_pos : 0 < (a : ℤ) ^ i * b :=
    mul_pos (pow_pos (Nat.cast_pos.mpr ha) i) (Nat.cast_pos.mpr hb)
  have hle_term : orbitDiffSeq a b z i ≤ (a : ℤ) ^ i * b :=
    Int.le_of_dvd hterm_pos hdvd_diff
  have hz_le_i1 : z ≤ ∑ j ∈ Finset.range (i + 1), (a : ℤ) ^ j * b := by
    rw [orbitDiffSeq_def] at hle_term
    rw [Finset.sum_range_succ]
    linarith
  have hsum_le :
      ∑ j ∈ Finset.range (i + 1), (a : ℤ) ^ j * b ≤
        ∑ j ∈ Finset.range (a.primeFactors.card + 2), (a : ℤ) ^ j * b :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ ↦ by positivity
  linarith

/-- Threshold formulation of prime-divisor existence: for coprime positive integers $a, b$ and any
integer $z$ strictly above `Nat.cunninghamThreshold a b`, some index $1 \le i \le k + 1$ satisfies
$0 < s_i < z$ and admits a prime divisor $p \mid s_i$ with $p \nmid a$. -/
theorem exists_prime_dvd_orbitDiffSeq_of_cunninghamThreshold_lt {a b : ℕ} {z : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b)
    (hz : (Nat.cunninghamThreshold a b : ℤ) < z) :
    ∃ i, 1 ≤ i ∧ i ≤ a.primeFactors.card + 1 ∧
      0 < orbitDiffSeq a b z i ∧ orbitDiffSeq a b z i < z ∧
      ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ orbitDiffSeq a b z i ∧ ¬ p ∣ a := by
  have hz_sum : (∑ j ∈ Finset.range (a.primeFactors.card + 2), (a : ℤ) ^ j * b) < z := by
    rwa [← natCast_cunninghamThreshold]
  obtain ⟨i, hi1, hik, hp⟩ := exists_prime_dvd_orbitDiffSeq_not_dvd ha hb hab hz_sum
  exact ⟨i, hi1, hik, orbitDiffSeq_pos_of_cunninghamThreshold_lt hz (by omega),
    orbitDiffSeq_lt_self (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr hb) hi1, hp⟩

end Int

end ThresholdAndMainLemma

section WorkedExample

/-- For $a = 2$ and $b = 3$, the threshold $M = 3 + 2 \cdot 3 + 2^2 \cdot 3$ equals $21$. -/
theorem Nat.cunninghamThreshold_two_three : Nat.cunninghamThreshold 2 3 = 21 := by
  rw [Nat.cunninghamThreshold_def, Nat.prime_two.primeFactors, Finset.card_singleton]
  decide

namespace Int

/-- For $a = 2, b = 3, z = 32$, the first backward-orbit numerator term is $s_1 = 29$. -/
theorem orbitDiffSeq_two_three_32_one : orbitDiffSeq 2 3 32 1 = 29 := by
  rw [orbitDiffSeq_def]
  decide

/-- For $a = 2, b = 3, z = 32$, the second backward-orbit numerator term is $s_2 = 23$. -/
theorem orbitDiffSeq_two_three_32_two : orbitDiffSeq 2 3 32 2 = 23 := by
  rw [orbitDiffSeq_def]
  decide

/-- For $a = 2, b = 3, z = 32$, the third backward-orbit numerator term is $s_3 = 11$. -/
theorem orbitDiffSeq_two_three_32_three : orbitDiffSeq 2 3 32 3 = 11 := by
  rw [orbitDiffSeq_def]
  decide

/-- For $a = 2, b = 3, z = 32$, the fourth backward-orbit numerator term is $s_4 = -13$. -/
theorem orbitDiffSeq_two_three_32_four : orbitDiffSeq 2 3 32 4 = -13 := by
  rw [orbitDiffSeq_def]
  decide

/-- Among all terms $s_n$ ($n \ge 1$) for $a = 2, b = 3, z = 32$, the third term $s_3 = 11$ attains
the minimum absolute value $|s_n| \ge 11$. -/
theorem least_natAbs_orbitDiffSeq_two_three_32 {n : ℕ} (hn : 1 ≤ n) :
    11 ≤ (orbitDiffSeq 2 3 32 n).natAbs := by
  match n with
  | 1 => rw [orbitDiffSeq_two_three_32_one]; norm_num
  | 2 => rw [orbitDiffSeq_two_three_32_two]; norm_num
  | 3 => rw [orbitDiffSeq_two_three_32_three]; norm_num
  | n + 4 =>
    have hanti : Antitone (orbitDiffSeq 2 3 32) :=
      (strictAnti_orbitDiffSeq (by norm_num) (by norm_num) 32).antitone
    have hle : orbitDiffSeq 2 3 32 (n + 4) ≤ -13 := by
      simpa only [orbitDiffSeq_two_three_32_four] using hanti (Nat.le_add_left 4 n)
    omega

end Int

end WorkedExample

end Papers.arxiv_2508_18305
