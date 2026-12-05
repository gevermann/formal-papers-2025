module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johnathan Cai, Ryan Diehl, William Gasarch,
   Ian Kim, Rohan Sinha, "Estimating the Number of Primes In Unusual Domains", arXiv:2510.15255
   (v1), https://arxiv.org/abs/2510.15255. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Zsqrtd.GaussianCounting
public import PaperLib.NumberTheory.Zsqrtd.GaussianValuation
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import TauCeti.Analysis.SpecialFunctions.LogIntegral

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.PrimeIdealTheorem

/-!
# Gaussian Primes, Norm Circles, and Asymptotics of $\pi_G(r)$

Formalization of Section 4 (Gaussian Prime Estimation) and proof of Open Problem 2 (Section 6,
item 2) of *Estimating the Number of Primes In Unusual Domains* (`arXiv:2510.15255v1`).

## Main declarations

- `Papers.«arxiv-2510.15255».isDomain_gaussianInt`,
  `Papers.«arxiv-2510.15255».isUnit_gaussianInt_iff`,
  `Papers.«arxiv-2510.15255».isUnit_gaussianInt_iff_mem_unitFinset`,
  `Papers.«arxiv-2510.15255».sqrtd_eq_gaussianInt_i`,
  `Papers.«arxiv-2510.15255».prime_iff_irreducible_gaussianInt`: integral-domain structure,
  units $\{\pm 1, \pm i\}$, generator $i = \sqrt{-1}$, and equivalence of primes and irreducibles
  in $\mathbb{Z}[i]$.
- `Papers.«arxiv-2510.15255».card_int_primes_nonneg_le`,
  `Papers.«arxiv-2510.15255».card_int_primes_abs_le`,
  `Papers.«arxiv-2510.15255».seven_and_neg_seven_mem_int_primes_abs_le`: integer prime counts in
  $[0, n]$ versus $[-n, n]$ (clarifying the sign-symmetry convention $0 \le y \le x$ vs
  $0 \le |y| \le x$ in Section 4).
- `Papers.«arxiv-2510.15255».gaussianNorm`,
  `Papers.«arxiv-2510.15255».gaussianNorm_eq`,
  `Papers.«arxiv-2510.15255».gaussianNormCircle`,
  `Papers.«arxiv-2510.15255».mem_gaussianNormCircle_iff_norm_le_sq`: norm $a^2 + b^2$ and
  norm circle $\{a + bi \mid \sqrt{a^2 + b^2} \le r\}$.
- `Papers.«arxiv-2510.15255».gaussianFirstQuadPrimeFinset`,
  `Papers.«arxiv-2510.15255».gaussianFirstQuadPrimeCount`,
  `Papers.«arxiv-2510.15255».gaussianPrimeEstimate`: the first-quadrant Gaussian prime count
  $\pi_G(r)$ and the conjectured asymptotic $r^2 / (2 \ln r)$.
- `Papers.«arxiv-2510.15255».gaussianFirstQuadPrimeCount_isEquivalent`,
  `Papers.«arxiv-2510.15255».gaussianFirstQuadPrimeCount_nat_isEquivalent`,
  `Papers.«arxiv-2510.15255».gaussianFirstQuadPrimeCount_isEquivalent_logIntegral`:
  unconditional proofs that $\pi_G(r) \sim r^2 / (2 \ln r)$ (over $\mathbb{R}$ and $\mathbb{N}$)
  and $\pi_G(r) \sim \mathrm{Li}(r^2)$ as $r \to \infty$.

## Source correspondence

- `modprimes.tex`, Section 4 (`\label{se:gauss}`, lines
  494–573) and Section 6 (`\label{se:openprob}`, item 2, lines 728–731).

## Formalization notes

In `modprimes.tex` (`arXiv:2510.15255v1`, lines 510–512), the
integer prime set is written $\{y \in \mathbb{Z} : 0 \le |y| \le x\}$ while stating that both
$7$ and $-7$ should not be counted; `card_int_primes_abs_le` and
`seven_and_neg_seven_mem_int_primes_abs_le` record the literal $2\,\pi(x)$ count while
`card_int_primes_nonneg_le` records the intended $0 \le y \le x$ count $\pi(x)$.
-/

public section

namespace Papers.arxiv_2510_15255

open scoped Asymptotics
open TauCeti

/-! ### Domain properties, units, and primes in $\mathbb{Z}[i]$ -/

/-- The Gaussian integers $\mathbb{Z}[i]$ form an integral domain. -/
theorem isDomain_gaussianInt : IsDomain GaussianInt :=
  inferInstance

/-- The units of $\mathbb{Z}[i]$ are precisely $1, -1, i, -i$. -/
theorem isUnit_gaussianInt_iff (u : GaussianInt) :
    IsUnit u ↔ u = 1 ∨ u = -1 ∨ u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩ :=
  GaussianInt.isUnit_iff_eq

/-- `u : GaussianInt` is a unit iff it lies in `GaussianInt.unitFinset`. -/
theorem isUnit_gaussianInt_iff_mem_unitFinset (u : GaussianInt) :
    IsUnit u ↔ u ∈ GaussianInt.unitFinset :=
  GaussianInt.mem_unitFinset_iff_isUnit.symm

/-- The generator `Zsqrtd.sqrtd` of $\mathbb{Z}[i] = \mathbb{Z}[\sqrt{-1}]$ equals
$i = \langle 0, 1 \rangle$. -/
theorem sqrtd_eq_gaussianInt_i : (Zsqrtd.sqrtd : GaussianInt) = ⟨0, 1⟩ :=
  rfl

/-- In $\mathbb{Z}[i]$, primality and irreducibility coincide. -/
theorem prime_iff_irreducible_gaussianInt (p : GaussianInt) : Prime p ↔ Irreducible p :=
  irreducible_iff_prime.symm

/-! ### Integer prime counts in $[0, n]$ vs $[-n, n]$ (Section 4 sign convention) -/

private lemma int_prime_neg {z : ℤ} (hp : Prime z) : Prime (-z) := by
  simpa using (associated_unit_mul_left z (-1) isUnit_one.neg).prime_iff.mpr hp

/-- Counting integer primes in $[0, n]$ avoids pairing $p$ with $-p$ and matches
`Nat.primeCounting n`. -/
theorem card_int_primes_nonneg_le (n : ℕ) :
    ((Finset.Icc (0 : ℤ) n).filter Prime).card = Nat.primeCounting n := by
  have hfilter :
      (Finset.Icc (0 : ℤ) n).filter Prime =
        ((Finset.Icc 0 n).filter Nat.Prime).image (Nat.cast : ℕ → ℤ) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hz0, hzn⟩, hp⟩
      refine ⟨z.natAbs, ⟨⟨Nat.zero_le _, ?_⟩, Int.prime_iff_natAbs_prime.mp hp⟩,
        Int.natAbs_of_nonneg hz0⟩
      exact Int.ofNat_le.mp ((Int.natAbs_of_nonneg hz0).symm ▸ hzn)
    · rintro ⟨m, ⟨⟨_, hmn⟩, hp⟩, rfl⟩
      exact ⟨⟨Nat.cast_nonneg m, Nat.cast_le.mpr hmn⟩, Int.prime_iff_natAbs_prime.mpr hp⟩
  rw [hfilter, Finset.card_image_of_injective _ Nat.cast_injective, Nat.primeCounting,
    Nat.primeCounting', Nat.count_eq_card_filter_range]
  congr 1
  ext m
  simp

/-- Counting all integer primes in $[-n, n]$ (the literal condition $0 \le |y| \le n$) counts
both $p$ and $-p$, yielding $2\,\pi(n)$. -/
theorem card_int_primes_abs_le (n : ℕ) :
    ((Finset.Icc (-(n : ℤ)) n).filter Prime).card = 2 * Nat.primeCounting n := by
  let S := (Finset.Icc (0 : ℤ) n).filter Prime
  have hunion : (Finset.Icc (-(n : ℤ)) n).filter Prime = S ∪ S.image Neg.neg := by
    ext z
    simp only [S, Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨⟨hlo, hhi⟩, hp⟩
      rcases le_total 0 z with hz0 | hz0
      · exact Or.inl ⟨⟨hz0, hhi⟩, hp⟩
      · exact Or.inr ⟨-z, ⟨⟨neg_nonneg.mpr hz0, neg_le.mp hlo⟩, int_prime_neg hp⟩, neg_neg z⟩
    · rintro (⟨⟨hz0, hhi⟩, hp⟩ | ⟨w, ⟨⟨hw0, hwn⟩, hp⟩, rfl⟩)
      · exact ⟨⟨by omega, hhi⟩, hp⟩
      · exact ⟨⟨neg_le_neg hwn, by omega⟩, int_prime_neg hp⟩
  have hdisj : Disjoint S (S.image Neg.neg) := by
    refine Finset.disjoint_left.mpr fun z hz1 hz2 ↦ ?_
    simp only [S, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image] at hz1 hz2
    obtain ⟨⟨hz0, _⟩, hp⟩ := hz1
    obtain ⟨w, ⟨⟨hw0, _⟩, _⟩, rfl⟩ := hz2
    have hw_ne : w ≠ 0 := by
      rintro rfl
      exact not_prime_zero hp
    omega
  rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ neg_injective,
    ← two_mul]
  exact congrArg (2 * ·) (card_int_primes_nonneg_le n)

/-- Both $7$ and $-7$ belong to the prime elements of $\mathbb{Z} \cap [-7, 7]$. -/
theorem seven_and_neg_seven_mem_int_primes_abs_le :
    (7 : ℤ) ∈ (Finset.Icc (-7 : ℤ) 7).filter Prime ∧
      (-7 : ℤ) ∈ (Finset.Icc (-7 : ℤ) 7).filter Prime := by
  have hp7 : Prime (7 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  simp only [Finset.mem_filter, Finset.mem_Icc]
  exact ⟨⟨by decide, hp7⟩, ⟨by decide, int_prime_neg hp7⟩⟩

/-! ### Gaussian norm and norm circle -/

/-- The norm $N(a + b i) = a^2 + b^2$ on $\mathbb{Z}[i]$. -/
def gaussianNorm (z : GaussianInt) : ℤ :=
  z.norm

/-- Definitional formula for `gaussianNorm`. -/
theorem gaussianNorm_def (z : GaussianInt) : gaussianNorm z = z.norm := by
  rfl

/-- Coordinate formula $N(a + b i) = a^2 + b^2$. -/
theorem gaussianNorm_eq (a b : ℤ) : gaussianNorm ⟨a, b⟩ = a ^ 2 + b ^ 2 := by
  rw [gaussianNorm_def, GaussianInt.norm_eq_sq_add_sq]

/-- The norm circle $\{z \in \mathbb{Z}[i] \mid \sqrt{N(z)} \le r\}$ of radius $r$. -/
def gaussianNormCircle (r : ℝ) : Set GaussianInt :=
  {z : GaussianInt | Real.sqrt (z.norm : ℝ) ≤ r}

/-- Definitional formula for `gaussianNormCircle`. -/
theorem gaussianNormCircle_def (r : ℝ) :
    gaussianNormCircle r = {z : GaussianInt | Real.sqrt (z.norm : ℝ) ≤ r} := by
  rfl

/-- Membership characterization for `gaussianNormCircle`. -/
@[simp, grind =]
theorem mem_gaussianNormCircle {r : ℝ} {z : GaussianInt} :
    z ∈ gaussianNormCircle r ↔ Real.sqrt (z.norm : ℝ) ≤ r :=
  Iff.rfl

/-- For $r \ge 0$, $z$ lies in `gaussianNormCircle r` iff $N(z) \le r^2$. -/
theorem mem_gaussianNormCircle_iff_norm_le_sq {r : ℝ} (hr : 0 ≤ r) {z : GaussianInt} :
    z ∈ gaussianNormCircle r ↔ (z.norm : ℝ) ≤ r ^ 2 := by
  rw [mem_gaussianNormCircle, Real.sqrt_le_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hr, h⟩⟩

/-! ### First-quadrant Gaussian prime count $\pi_G(r)$ -/

/-- The finite set of Gaussian primes $a + b i$ with $a, b \ge 0$ in the norm circle of radius
$r$. -/
noncomputable def gaussianFirstQuadPrimeFinset (r : ℝ) : Finset GaussianInt := by
  classical
  exact (GaussianInt.normBallFinset (r ^ 2)).filter fun z ↦
    Real.sqrt (z.norm : ℝ) ≤ r ∧ 0 ≤ z.re ∧ 0 ≤ z.im ∧ Prime z

/-- Membership characterization for `gaussianFirstQuadPrimeFinset`. -/
@[simp, grind =]
theorem mem_gaussianFirstQuadPrimeFinset {r : ℝ} {z : GaussianInt} :
    z ∈ gaussianFirstQuadPrimeFinset r ↔
      z ∈ gaussianNormCircle r ∧ 0 ≤ z.re ∧ 0 ≤ z.im ∧ Prime z := by
  classical
  simp only [gaussianFirstQuadPrimeFinset, Finset.mem_filter, GaussianInt.mem_normBallFinset,
    mem_gaussianNormCircle]
  refine ⟨fun ⟨_, h⟩ ↦ h, fun ⟨hsqrt, hre, him, hp⟩ ↦ ⟨?_, hsqrt, hre, him, hp⟩⟩
  calc (z.norm : ℝ) = Real.sqrt (z.norm : ℝ) ^ 2 :=
        (Real.sq_sqrt (by exact_mod_cast z.norm_nonneg)).symm
    _ ≤ r ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2

/-- For $r \ge 0$, membership in `gaussianFirstQuadPrimeFinset r` is given by
$N(z) \le r^2$, $a \ge 0$, $b \ge 0$, and `Prime z`. -/
theorem mem_gaussianFirstQuadPrimeFinset_of_nonneg {r : ℝ} (hr : 0 ≤ r) {z : GaussianInt} :
    z ∈ gaussianFirstQuadPrimeFinset r ↔
      (z.norm : ℝ) ≤ r ^ 2 ∧ 0 ≤ z.re ∧ 0 ≤ z.im ∧ Prime z := by
  rw [mem_gaussianFirstQuadPrimeFinset, mem_gaussianNormCircle_iff_norm_le_sq hr]

/-- For $r < 0$, `gaussianFirstQuadPrimeFinset r` is empty. -/
theorem gaussianFirstQuadPrimeFinset_empty_of_neg {r : ℝ} (hr : r < 0) :
    gaussianFirstQuadPrimeFinset r = ∅ := by
  ext z
  simp only [mem_gaussianFirstQuadPrimeFinset, mem_gaussianNormCircle, Finset.notMem_empty,
    iff_false, not_and]
  intro hsqrt
  exact absurd ((Real.sqrt_nonneg _).trans hsqrt) (not_le.mpr hr)

/-- The first-quadrant Gaussian prime counting function $\pi_G(r)$. -/
noncomputable def gaussianFirstQuadPrimeCount (r : ℝ) : ℕ :=
  (gaussianFirstQuadPrimeFinset r).card

/-- Definitional formula for `gaussianFirstQuadPrimeCount`. -/
theorem gaussianFirstQuadPrimeCount_def (r : ℝ) :
    gaussianFirstQuadPrimeCount r = (gaussianFirstQuadPrimeFinset r).card := by
  rfl

/-- The estimate $r^2 / (2 \ln r)$ for $\pi_G(r)$. -/
noncomputable def gaussianPrimeEstimate (r : ℝ) : ℝ :=
  r ^ 2 / (2 * Real.log r)

/-- Definitional formula for `gaussianPrimeEstimate`. -/
theorem gaussianPrimeEstimate_def (r : ℝ) :
    gaussianPrimeEstimate r = r ^ 2 / (2 * Real.log r) := by
  rfl

/-- Non-vacuity witness: $1 + i$ lies in `gaussianFirstQuadPrimeFinset 2`. -/
theorem one_add_i_mem_gaussianFirstQuadPrimeFinset_two :
    (⟨1, 1⟩ : GaussianInt) ∈ gaussianFirstQuadPrimeFinset 2 := by
  rw [mem_gaussianFirstQuadPrimeFinset_of_nonneg (by norm_num)]
  refine ⟨by norm_num [Zsqrtd.norm], by decide, by decide, ?_⟩
  exact (GaussianInt.mem_primeFinset.mp GaussianInt.one_add_i_mem_primeFinset_two).2

/-! ### Proof of Open Problem 2: $\pi_G(r) \sim r^2 / (2 \ln r)$ -/

private lemma abs_coord_le_floor_of_norm_le_sq {r : ℝ} (hr : 0 ≤ r) {z : GaussianInt}
    (hz : (z.norm : ℝ) ≤ r ^ 2) :
    (-(⌊r⌋₊ : ℤ) ≤ z.re ∧ z.re ≤ (⌊r⌋₊ : ℤ)) ∧
      (-(⌊r⌋₊ : ℤ) ≤ z.im ∧ z.im ≤ (⌊r⌋₊ : ℤ)) := by
  have hnorm : z.norm = z.re ^ 2 + z.im ^ 2 := GaussianInt.norm_eq_sq_add_sq z
  have hle (m : ℤ) (hm : m ^ 2 ≤ z.norm) : -(⌊r⌋₊ : ℤ) ≤ m ∧ m ≤ (⌊r⌋₊ : ℤ) := by
    have hm_sq : (m.natAbs : ℝ) ^ 2 ≤ r ^ 2 := by
      rw [show (m.natAbs : ℝ) = ((m.natAbs : ℤ) : ℝ) by rfl, Int.natCast_natAbs,
        Int.cast_abs, sq_abs]
      exact (by exact_mod_cast hm : (m : ℝ) ^ 2 ≤ z.norm).trans hz
    have hm_r : (m.natAbs : ℝ) ≤ r := by
      nlinarith [Nat.cast_nonneg (α := ℝ) m.natAbs, hr]
    have hm_fl : m.natAbs ≤ ⌊r⌋₊ := Nat.le_floor hm_r
    omega
  exact ⟨hle z.re (by rw [hnorm]; linarith [sq_nonneg z.im]),
    hle z.im (by rw [hnorm]; linarith [sq_nonneg z.re])⟩

/-- Comparison between $\pi_G(r)$ and $\pi_{\mathbb{Z}[i]}(r^2) / 4$ for $r \ge 0$: the
difference is bounded by the on-axis Gaussian primes, at most $4 r + 4$. -/
theorem abs_gaussianFirstQuadPrimeCount_sub_primeCount_div_four_le {r : ℝ} (hr : 0 ≤ r) :
    |(gaussianFirstQuadPrimeCount r : ℝ) - (GaussianInt.primeCount (r ^ 2) : ℝ) / 4| ≤
      4 * r + 4 := by
  classical
  let P := GaussianInt.primeFinset (r ^ 2)
  let Q := gaussianFirstQuadPrimeFinset r
  let Qstrict := Q.filter fun z ↦ 0 < z.re ∧ 0 < z.im
  let Qaxis := Q.filter fun z ↦ z.re = 0 ∨ z.im = 0
  let Poff := P.filter fun z ↦ z.re ≠ 0 ∧ z.im ≠ 0
  let Paxis := P.filter fun z ↦ z.re = 0 ∨ z.im = 0
  have hQ_part : Q = Qstrict ∪ Qaxis := by
    ext z
    simp only [Qstrict, Qaxis, Finset.mem_union, Finset.mem_filter, Q]
    constructor
    · intro hz
      have hnonneg := (mem_gaussianFirstQuadPrimeFinset_of_nonneg hr).mp hz
      by_cases hre : 0 < z.re <;> by_cases him : 0 < z.im
      · exact Or.inl ⟨hz, hre, him⟩
      · exact Or.inr ⟨hz, Or.inr (by omega)⟩
      · exact Or.inr ⟨hz, Or.inl (by omega)⟩
      · exact Or.inr ⟨hz, Or.inl (by omega)⟩
    · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
  have hQ_disj : Disjoint Qstrict Qaxis := by
    refine Finset.disjoint_left.mpr fun z hz1 hz2 ↦ ?_
    simp only [Qstrict, Qaxis, Finset.mem_filter] at hz1 hz2
    omega
  have hQ_card : Q.card = Qstrict.card + Qaxis.card := by
    rw [hQ_part, Finset.card_union_of_disjoint hQ_disj]
  have hP_part : P = Poff ∪ Paxis := by
    ext z
    simp only [Poff, Paxis, Finset.mem_union, Finset.mem_filter]
    tauto
  have hP_disj : Disjoint Poff Paxis := by
    refine Finset.disjoint_left.mpr fun z hz1 hz2 ↦ ?_
    simp only [Poff, Paxis, Finset.mem_filter] at hz1 hz2
    tauto
  have hP_card : P.card = Poff.card + Paxis.card := by
    rw [hP_part, Finset.card_union_of_disjoint hP_disj]
  have hPoff_eq : Poff = (GaussianInt.unitFinset ×ˢ Qstrict).image (fun p ↦ p.1 * p.2) := by
    ext z
    simp only [Poff, P, Qstrict, Q, Finset.mem_filter, GaussianInt.mem_primeFinset,
      mem_gaussianFirstQuadPrimeFinset_of_nonneg hr, Finset.mem_image, Finset.mem_product,
      GaussianInt.mem_unitFinset_iff_isUnit, Prod.exists]
    constructor
    · rintro ⟨⟨hnorm, hprime⟩, hre, him⟩
      have hsq_unit {u : GaussianInt} (hu : IsUnit u) : (u * z).norm = z.norm ∧ Prime (u * z) := by
        have hu1 : u.norm = 1 := (Zsqrtd.norm_eq_one_iff' (by decide) u).mpr hu
        exact ⟨by rw [Zsqrtd.norm_mul, hu1, one_mul],
          (associated_unit_mul_left z u hu).prime_iff.mpr hprime⟩
      rcases lt_or_gt_of_ne hre with hre_neg | hre_pos <;>
        rcases lt_or_gt_of_ne him with him_neg | him_pos
      · refine ⟨-1, -z, ⟨isUnit_one.neg, ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩⟩, ?_⟩
        · simpa using hnorm
        · simp; omega
        · simp; omega
        · simpa using (associated_unit_mul_left z (-1) isUnit_one.neg).prime_iff.mpr hprime
        · simp; omega
        · simp; omega
        · ring
      · have hi : IsUnit (⟨0, -1⟩ : GaussianInt) :=
          (isUnit_gaussianInt_iff _).mpr (Or.inr (Or.inr (Or.inr rfl)))
        have hi' : IsUnit (⟨0, 1⟩ : GaussianInt) :=
          (isUnit_gaussianInt_iff _).mpr (Or.inr (Or.inr (Or.inl rfl)))
        refine ⟨⟨0, 1⟩, ⟨0, -1⟩ * z, ⟨hi', ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩⟩, ?_⟩
        · rw [(hsq_unit hi).1]; exact hnorm
        · simp; omega
        · simp; omega
        · exact (hsq_unit hi).2
        · simp; omega
        · simp; omega
        · ext <;> simp
      · have hi : IsUnit (⟨0, 1⟩ : GaussianInt) :=
          (isUnit_gaussianInt_iff _).mpr (Or.inr (Or.inr (Or.inl rfl)))
        have hi' : IsUnit (⟨0, -1⟩ : GaussianInt) :=
          (isUnit_gaussianInt_iff _).mpr (Or.inr (Or.inr (Or.inr rfl)))
        refine ⟨⟨0, -1⟩, ⟨0, 1⟩ * z, ⟨hi', ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩⟩, ?_⟩
        · rw [(hsq_unit hi).1]; exact hnorm
        · simp; omega
        · simp; omega
        · exact (hsq_unit hi).2
        · simp; omega
        · simp; omega
        · ext <;> simp
      · refine ⟨1, z, ⟨isUnit_one, ⟨⟨hnorm, hre_pos.le, him_pos.le, hprime⟩, hre_pos, him_pos⟩⟩,
          one_mul z⟩
    · rintro ⟨u, w, ⟨hu, ⟨⟨hnorm, _, _, hprime⟩, hre, him⟩⟩, rfl⟩
      have hu1 : u.norm = 1 := (Zsqrtd.norm_eq_one_iff' (by decide) u).mpr hu
      refine ⟨⟨by rw [Zsqrtd.norm_mul, hu1, one_mul]; exact hnorm,
        (associated_unit_mul_left w u hu).prime_iff.mpr hprime⟩, ?_⟩
      rcases (isUnit_gaussianInt_iff u).mp hu with rfl | rfl | rfl | rfl <;> simp <;> omega
  have hPoff_inj :
      Set.InjOn (fun p : GaussianInt × GaussianInt ↦ p.1 * p.2)
        (GaussianInt.unitFinset ×ˢ Qstrict : Finset (GaussianInt × GaussianInt)) := by
    rintro ⟨u₁, w₁⟩ h1 ⟨u₂, w₂⟩ h2 heq
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe,
      GaussianInt.mem_unitFinset_iff_isUnit, Qstrict, Finset.mem_filter] at h1 h2
    obtain ⟨hu₁, _, hw₁_re, hw₁_im⟩ := h1
    obtain ⟨hu₂, _, hw₂_re, hw₂_im⟩ := h2
    have hre := congrArg Zsqrtd.re heq
    have him := congrArg Zsqrtd.im heq
    rcases (isUnit_gaussianInt_iff u₁).mp hu₁ with rfl | rfl | rfl | rfl <;>
      rcases (isUnit_gaussianInt_iff u₂).mp hu₂ with rfl | rfl | rfl | rfl
    · exact Prod.ext rfl (mul_left_cancel₀ hu₁.ne_zero heq)
    all_goals try exact Prod.ext rfl (mul_left_cancel₀ hu₁.ne_zero heq)
    all_goals
      simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_neg, Zsqrtd.im_neg, one_mul, zero_mul,
        neg_mul, zero_add, neg_neg] at hre him
      omega
  have hPoff_card : Poff.card = 4 * Qstrict.card := by
    rw [hPoff_eq, Finset.card_image_of_injOn hPoff_inj, Finset.card_product,
      GaussianInt.card_unitFinset]
  have hQaxis_le : Qaxis.card ≤ Paxis.card := by
    refine Finset.card_le_card fun z hz ↦ ?_
    simp only [Qaxis, Q, Paxis, P, Finset.mem_filter,
      mem_gaussianFirstQuadPrimeFinset_of_nonneg hr, GaussianInt.mem_primeFinset] at hz ⊢
    exact ⟨⟨hz.1.1, hz.1.2.2.2⟩, hz.2⟩
  have hPaxis_le : Paxis.card ≤ 4 * ⌊r⌋₊ + 2 := by
    let axisBox : Finset GaussianInt :=
      (Finset.Icc (-(⌊r⌋₊ : ℤ)) ⌊r⌋₊).image (fun a ↦ ⟨a, 0⟩) ∪
        (Finset.Icc (-(⌊r⌋₊ : ℤ)) ⌊r⌋₊).image (fun b ↦ ⟨0, b⟩)
    have hsub : Paxis ⊆ axisBox := by
      intro z hz
      simp only [Paxis, P, Finset.mem_filter, GaussianInt.mem_primeFinset] at hz
      obtain ⟨hre_le, him_le⟩ := abs_coord_le_floor_of_norm_le_sq hr hz.1.1
      simp only [axisBox, Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
      rcases hz.2 with hzre | hzim
      · exact Or.inr ⟨z.im, him_le, by ext <;> simp [hzre]⟩
      · exact Or.inl ⟨z.re, hre_le, by ext <;> simp [hzim]⟩
    have hIcc : (Finset.Icc (-(⌊r⌋₊ : ℤ)) ⌊r⌋₊).card = 2 * ⌊r⌋₊ + 1 := by
      rw [Int.card_Icc]
      omega
    calc Paxis.card ≤ axisBox.card := Finset.card_le_card hsub
      _ ≤ ((Finset.Icc (-(⌊r⌋₊ : ℤ)) ⌊r⌋₊).image (fun a ↦ (⟨a, 0⟩ : GaussianInt))).card +
          ((Finset.Icc (-(⌊r⌋₊ : ℤ)) ⌊r⌋₊).image (fun b ↦ (⟨0, b⟩ : GaussianInt))).card :=
          Finset.card_union_le _ _
      _ ≤ (Finset.Icc (-(⌊r⌋₊ : ℤ)) ⌊r⌋₊).card + (Finset.Icc (-(⌊r⌋₊ : ℤ)) ⌊r⌋₊).card :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = 4 * ⌊r⌋₊ + 2 := by omega
  have hdiff : (gaussianFirstQuadPrimeCount r : ℝ) - (GaussianInt.primeCount (r ^ 2) : ℝ) / 4 =
      (Qaxis.card : ℝ) - (Paxis.card : ℝ) / 4 := by
    rw [gaussianFirstQuadPrimeCount_def, GaussianInt.primeCount_def]
    change (Q.card : ℝ) - (P.card : ℝ) / 4 = _
    rw [hQ_card, hP_card, hPoff_card]
    push_cast
    ring
  have hQax_r : (Qaxis.card : ℝ) ≤ (Paxis.card : ℝ) := by exact_mod_cast hQaxis_le
  have hPax_r : (Paxis.card : ℝ) ≤ 4 * r + 2 := by
    have hfl : (⌊r⌋₊ : ℝ) ≤ r := Nat.floor_le hr
    have hc : (Paxis.card : ℝ) ≤ 4 * (⌊r⌋₊ : ℝ) + 2 := by exact_mod_cast hPaxis_le
    linarith
  rw [hdiff, abs_le]
  constructor <;>
    linarith [Nat.cast_nonneg (α := ℝ) Qaxis.card, Nat.cast_nonneg (α := ℝ) Paxis.card]

/-- **Open Problem 2 (unconditional)**: the first-quadrant Gaussian prime count $\pi_G(r)$
satisfies $\pi_G(r) \sim \frac{r^2}{2 \ln r}$ as $r \to \infty$. -/
theorem gaussianFirstQuadPrimeCount_isEquivalent :
    (fun r : ℝ ↦ (gaussianFirstQuadPrimeCount r : ℝ)) ~[Filter.atTop] gaussianPrimeEstimate := by
  have hne : ∀ᶠ r : ℝ in Filter.atTop, gaussianPrimeEstimate r ≠ 0 :=
    (Filter.eventually_ge_atTop (2 : ℝ)).mono fun r hr ↦ by
      rw [gaussianPrimeEstimate_def]
      exact (div_pos (pow_pos (by linarith) 2)
        (mul_pos two_pos (Real.log_pos (by linarith)))).ne'
  rw [Asymptotics.isEquivalent_iff_tendsto_one hne]
  have hne4 : ∀ᶠ x : ℝ in Filter.atTop, 4 * x / Real.log x ≠ 0 :=
    (Filter.eventually_ge_atTop (2 : ℝ)).mono fun x hx ↦
      (div_pos (mul_pos (by norm_num) (by linarith)) (Real.log_pos (by linarith))).ne'
  have htend_sq : Filter.Tendsto
      (fun r : ℝ ↦ (GaussianInt.primeCount (r ^ 2) : ℝ) / (4 * r ^ 2 / Real.log (r ^ 2)))
      Filter.atTop (nhds 1) :=
    ((Asymptotics.isEquivalent_iff_tendsto_one hne4).mp
      GaussianInt.primeCount_isEquivalent).comp (Filter.tendsto_pow_atTop (by norm_num))
  have htend_main : Filter.Tendsto
      (fun r : ℝ ↦ ((GaussianInt.primeCount (r ^ 2) : ℝ) / 4) / gaussianPrimeEstimate r)
      Filter.atTop (nhds 1) := by
    refine htend_sq.congr' ((Filter.eventually_ge_atTop (2 : ℝ)).mono fun r hr ↦ ?_)
    dsimp only
    rw [gaussianPrimeEstimate_def, Real.log_pow, Nat.cast_ofNat]
    have hr0 : r ≠ 0 := by linarith
    have hl0 : Real.log r ≠ 0 := (Real.log_pos (by linarith)).ne'
    field_simp
  have hlog_div : Filter.Tendsto (fun r : ℝ ↦ Real.log r / r) Filter.atTop (nhds 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hcoeff : Filter.Tendsto (fun r : ℝ ↦ (8 : ℝ) + 8 / r) Filter.atTop (nhds 8) := by
    simpa using tendsto_const_nhds.add
      ((tendsto_const_nhds (x := (8 : ℝ))).div_atTop Filter.tendsto_id)
  have hbound_tend :
      Filter.Tendsto (fun r : ℝ ↦ ((8 : ℝ) + 8 / r) * (Real.log r / r)) Filter.atTop (nhds 0) := by
    simpa using hcoeff.mul hlog_div
  have herr_tend : Filter.Tendsto
      (fun r : ℝ ↦ ((gaussianFirstQuadPrimeCount r : ℝ) -
        (GaussianInt.primeCount (r ^ 2) : ℝ) / 4) / gaussianPrimeEstimate r)
      Filter.atTop (nhds 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbound_tend)
    refine (Filter.eventually_ge_atTop (2 : ℝ)).mono fun r hr ↦ ?_
    have hr0 : (0 : ℝ) < r := by linarith
    have hl0 : 0 < Real.log r := Real.log_pos (by linarith)
    have hest_pos : 0 < gaussianPrimeEstimate r := by
      rw [gaussianPrimeEstimate_def]; positivity
    have hdiff := abs_gaussianFirstQuadPrimeCount_sub_primeCount_div_four_le hr0.le
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hest_pos]
    calc |(gaussianFirstQuadPrimeCount r : ℝ) - (GaussianInt.primeCount (r ^ 2) : ℝ) / 4| /
          gaussianPrimeEstimate r
        ≤ (4 * r + 4) / gaussianPrimeEstimate r := by gcongr
      _ = (8 + 8 / r) * (Real.log r / r) := by
          rw [gaussianPrimeEstimate_def]
          field_simp [hr0.ne', hl0.ne']
          ring
  have hsum : Filter.Tendsto
      (fun r : ℝ ↦ ((GaussianInt.primeCount (r ^ 2) : ℝ) / 4) / gaussianPrimeEstimate r +
        ((gaussianFirstQuadPrimeCount r : ℝ) -
          (GaussianInt.primeCount (r ^ 2) : ℝ) / 4) / gaussianPrimeEstimate r)
      Filter.atTop (nhds (1 + 0)) := htend_main.add herr_tend
  rw [add_zero] at hsum
  refine hsum.congr' ((Filter.eventually_ge_atTop (2 : ℝ)).mono fun r _ ↦ ?_)
  change _ = (gaussianFirstQuadPrimeCount r : ℝ) / gaussianPrimeEstimate r
  ring

/-- **Open Problem 2 (natural-number radius form)**: $\pi_G(r) \sim \frac{r^2}{2 \ln r}$ along
$r \in \mathbb{N}$ as $r \to \infty$. -/
theorem gaussianFirstQuadPrimeCount_nat_isEquivalent :
    (fun r : ℕ ↦ (gaussianFirstQuadPrimeCount r : ℝ)) ~[Filter.atTop]
      fun r : ℕ ↦ gaussianPrimeEstimate r :=
  gaussianFirstQuadPrimeCount_isEquivalent.comp_tendsto tendsto_natCast_atTop_atTop

/-- **Open Problem 2 (logarithmic-integral form)**: $\pi_G(r) \sim \mathrm{Li}(r^2)$ as
$r \to \infty$, deduced from the Prime Ideal Theorem for
$\mathbb{Q}(\zeta_4) \cong \mathbb{Q}(i)$. -/
theorem gaussianFirstQuadPrimeCount_isEquivalent_logIntegral :
    (fun r : ℝ ↦ (gaussianFirstQuadPrimeCount r : ℝ)) ~[Filter.atTop]
      fun r : ℝ ↦ Real.logIntegral (r ^ 2) := by
  have hpit : TauCeti.primeCount (CyclotomicField 4 ℚ) Set.univ ~[Filter.atTop] Real.logIntegral :=
    (TauCeti.primeIdealTheorem (CyclotomicField 4 ℚ)).2.2
  have hg_li :
      (fun x : ℝ ↦ (GaussianInt.primeCount x : ℝ)) ~[Filter.atTop]
        fun x : ℝ ↦ 4 * Real.logIntegral x := by
    have heq : (fun x : ℝ ↦ (GaussianInt.primeCount x : ℝ)) =
        fun x ↦ 4 * TauCeti.primeCount (CyclotomicField 4 ℚ) Set.univ x :=
      funext GaussianInt.primeCount_eq_four_mul_tauCeti_primeCount
    rw [heq]
    exact (Asymptotics.IsEquivalent.refl (u := fun _ : ℝ ↦ (4 : ℝ))).mul hpit
  have hli_div : Real.logIntegral ~[Filter.atTop] fun x : ℝ ↦ x / Real.log x := by
    have h4 :
        (fun x : ℝ ↦ 4 * Real.logIntegral x) ~[Filter.atTop]
          fun x : ℝ ↦ 4 * (x / Real.log x) := by
      rw [show (fun x : ℝ ↦ 4 * (x / Real.log x)) = fun x ↦ 4 * x / Real.log x by
        ext x; ring]
      exact hg_li.symm.trans GaussianInt.primeCount_isEquivalent
    have h4_inv := (Asymptotics.IsEquivalent.refl (u := fun _ : ℝ ↦ (1 / 4 : ℝ))).mul h4
    have hl : ((fun _ : ℝ ↦ (1 / 4 : ℝ)) * fun x ↦ 4 * Real.logIntegral x) = Real.logIntegral := by
      ext x
      simp
    have hr :
        ((fun _ : ℝ ↦ (1 / 4 : ℝ)) * fun x ↦ 4 * (x / Real.log x)) = fun x ↦ x / Real.log x := by
      ext x
      simp
    rwa [hl, hr] at h4_inv
  have hli_est :
      (fun r : ℝ ↦ Real.logIntegral (r ^ 2)) ~[Filter.atTop] gaussianPrimeEstimate := by
    have hcomp :
        (fun r : ℝ ↦ Real.logIntegral (r ^ 2)) ~[Filter.atTop]
          fun r : ℝ ↦ r ^ 2 / Real.log (r ^ 2) :=
      hli_div.comp_tendsto (Filter.tendsto_pow_atTop (by norm_num))
    refine hcomp.congr_right ((Filter.eventually_ge_atTop (2 : ℝ)).mono fun _ _ ↦ ?_)
    dsimp only
    rw [gaussianPrimeEstimate_def, Real.log_pow, Nat.cast_ofNat]
  exact gaussianFirstQuadPrimeCount_isEquivalent.trans hli_est.symm

end Papers.arxiv_2510_15255
