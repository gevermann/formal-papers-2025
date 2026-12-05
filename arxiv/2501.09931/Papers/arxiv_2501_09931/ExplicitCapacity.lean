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

public import Papers.arxiv_2501_09931.CapacityGenerating
public import Papers.arxiv_2501_09931.BinaryBlocks

/-!
# Explicit Capacity Counts $w(n, k)$: Generating-Function and Combinatorial Proofs

Formalization of Theorem 1 of Mark Shattuck, *Further Results for the Capacity Statistic
Distribution on Compositions of 1's and 2's* (`arXiv:2501.09931v1`), formalized in Lean with
standard Lean axioms:
$$w(n, k) = \sum_{r=1}^{\lfloor (n - k - 2)/2 \rfloor}
  (n - k - 2r - 1) \binom{k + r - 1}{k}, \qquad n \ge 5,\; 1 \le k \le n - 4,$$
proved via both the generating-function coefficient extraction of Section 2.2 and the block
decomposition bijection of Section 2.3.

## Main declarations

* `capBivGenSeries_sub_colZero`, `capColGenSeries_gf_decomp`, `coeff_invOfUnit_one_sub_X_pow`,
  `coeff_invOfUnit_one_sub_X_pow_two`, `coeff_invOfUnit_one_sub_X_sq_pow`,
  `w_eq_sum_choose_of_gf`: Section 2.2 bivariate partial-fraction identity, power-series
  inverse coefficient extractions, and generating-function proof of Theorem 1.
* `capMidList`, `capBlockList`, `mem_binCompositionsCap_iff_exists_capBlockList`,
  `capBlockList_inj`, `w_eq_sum_choose`: Section 2.3 run-length block representation of
  $\mathcal{B}_{n,k}$ and combinatorial stars-and-bars proof of Theorem 1.

## Source correspondence

* Section 2.2 (`main.tex`, lines 200–221): `capBivGenSeries_sub_colZero`,
  `capColGenSeries_gf_decomp`, `coeff_invOfUnit_one_sub_X_pow`,
  `coeff_invOfUnit_one_sub_X_pow_two`, `coeff_invOfUnit_one_sub_X_sq_pow`,
  `w_eq_sum_choose_of_gf`.
* Section 2.3 (`main.tex`, lines 300–308): `capMidList`, `capBlockList`,
  `mem_binCompositionsCap_iff_exists_capBlockList`, `capBlockList_inj`, `w_eq_sum_choose`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2501_09931

/-! ### Shared binomial summation identity -/

private lemma sum_range_add_choose (k s : ℕ) :
    ∑ u ∈ Finset.range (s + 1), (u + k).choose k = (s + k + 1).choose (k + 1) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ, ih, show s + 1 + k = s + k + 1 by omega,
      show s + k + 1 + 1 = (s + k + 1) + 1 from rfl, Nat.choose_succ_succ (s + k + 1) k,
      add_comm]

/-! ### Section 2.2: Generating-function proof of Theorem 1 -/

private lemma invOfUnit_mul_one {R : Type*} [CommRing R] {u v : PowerSeries R}
    (hu : PowerSeries.constantCoeff u = ((1 : Rˣ) : R))
    (hv : PowerSeries.constantCoeff v = ((1 : Rˣ) : R)) :
    PowerSeries.invOfUnit (u * v) 1 =
      PowerSeries.invOfUnit u 1 * PowerSeries.invOfUnit v 1 := by
  have huv : PowerSeries.constantCoeff (u * v) = ((1 : Rˣ) : R) := by simp [hu, hv]
  calc
    PowerSeries.invOfUnit (u * v) 1
      = PowerSeries.invOfUnit (u * v) 1 *
          ((u * v) * (PowerSeries.invOfUnit u 1 * PowerSeries.invOfUnit v 1)) := by
        rw [show (u * v) * (PowerSeries.invOfUnit u 1 * PowerSeries.invOfUnit v 1) =
          (u * PowerSeries.invOfUnit u 1) * (v * PowerSeries.invOfUnit v 1) by ring,
          PowerSeries.mul_invOfUnit u 1 hu, PowerSeries.mul_invOfUnit v 1 hv, one_mul, mul_one]
    _ = (PowerSeries.invOfUnit (u * v) 1 * (u * v)) *
          (PowerSeries.invOfUnit u 1 * PowerSeries.invOfUnit v 1) := by ring
    _ = PowerSeries.invOfUnit u 1 * PowerSeries.invOfUnit v 1 := by
        rw [PowerSeries.invOfUnit_mul (u * v) 1 huv, one_mul]

private lemma invOfUnit_pow_one {R : Type*} [CommRing R] {u : PowerSeries R}
    (hu : PowerSeries.constantCoeff u = ((1 : Rˣ) : R)) (k : ℕ) :
    PowerSeries.invOfUnit (u ^ k) 1 = PowerSeries.invOfUnit u 1 ^ k := by
  induction k with
  | zero =>
    have h1 : PowerSeries.constantCoeff (1 : PowerSeries R) = ((1 : Rˣ) : R) := by simp
    calc
      PowerSeries.invOfUnit (u ^ 0) 1
        = PowerSeries.invOfUnit 1 1 * (1 : PowerSeries R) := by rw [pow_zero, mul_one]
      _ = 1 := PowerSeries.invOfUnit_mul 1 1 h1
      _ = PowerSeries.invOfUnit u 1 ^ 0 := by rw [pow_zero]
  | succ k ih =>
    have huk : PowerSeries.constantCoeff (u ^ k) = ((1 : Rˣ) : R) := by simp [hu]
    rw [pow_succ, invOfUnit_mul_one huk hu, ih, pow_succ]

/-- Subtracting the zero-capacity generating series from $F(x, y)$ leaves
$x^5 y / \bigl((1 - x)^2 (1 - x^2) (1 - x y - x^2)\bigr)$. -/
theorem capBivGenSeries_sub_colZero (R : Type*) [CommRing R] :
    capBivGenSeries R - PowerSeries.map Polynomial.C (capColGenSeries R 0) =
      PowerSeries.X ^ 5 * PowerSeries.C Polynomial.X *
        PowerSeries.invOfUnit
          ((1 - PowerSeries.X) ^ 2 * (1 - PowerSeries.X ^ 2) *
            (1 - PowerSeries.C Polynomial.X * PowerSeries.X - PowerSeries.X ^ 2)) 1 := by
  let U : PowerSeries (Polynomial R) := (1 - PowerSeries.X) ^ 2
  let A : PowerSeries (Polynomial R) := 1 - PowerSeries.X ^ 2
  let B : PowerSeries (Polynomial R) :=
    1 - PowerSeries.C Polynomial.X * PowerSeries.X - PowerSeries.X ^ 2
  have hUAB : PowerSeries.constantCoeff (U * A * B) = (1 : (Polynomial R)ˣ) := by simp [U, A, B]
  have h0 : PowerSeries.map Polynomial.C (capColGenSeries R 0) * (U * A) =
      1 - PowerSeries.X + PowerSeries.X ^ 3 := by
    let D₀ : PowerSeries R := (1 - PowerSeries.X) ^ 2 * (1 - PowerSeries.X ^ 2)
    have hD₀ : PowerSeries.constantCoeff D₀ = (1 : Rˣ) := by simp [D₀]
    have hmul0 : capColGenSeries R 0 * D₀ = 1 - PowerSeries.X + PowerSeries.X ^ 3 := by
      rw [capColGenSeries_zero R, mul_assoc, PowerSeries.invOfUnit_mul D₀ 1 hD₀, mul_one]
    simpa [D₀, U, A] using congrArg (PowerSeries.map (Polynomial.C : R →+* Polynomial R)) hmul0
  have hdiff : (capBivGenSeries R - PowerSeries.map Polynomial.C (capColGenSeries R 0)) *
      (U * A * B) = PowerSeries.X ^ 5 * PowerSeries.C Polynomial.X := by
    have h1 : PowerSeries.C (1 + (Polynomial.X : Polynomial R)) =
        1 + PowerSeries.C Polynomial.X := by rw [map_add, map_one]
    have h2 : PowerSeries.C (1 - (Polynomial.X : Polynomial R)) =
        1 - PowerSeries.C Polynomial.X := by rw [map_sub, map_one]
    calc
      (capBivGenSeries R - PowerSeries.map Polynomial.C (capColGenSeries R 0)) * (U * A * B)
        = (capBivGenSeries R * (U * B)) * A -
            (PowerSeries.map Polynomial.C (capColGenSeries R 0) * (U * A)) * B := by ring
      _ = (1 - PowerSeries.C (1 + Polynomial.X) * PowerSeries.X +
              PowerSeries.C Polynomial.X * PowerSeries.X ^ 2 +
              PowerSeries.C (1 - Polynomial.X) * PowerSeries.X ^ 3) * A -
            (1 - PowerSeries.X + PowerSeries.X ^ 3) * B := by
          rw [capBivGenSeries_mul_denom R, h0]
      _ = PowerSeries.X ^ 5 * PowerSeries.C Polynomial.X := by
          simp only [h1, h2, A, B]; ring
  calc
    capBivGenSeries R - PowerSeries.map Polynomial.C (capColGenSeries R 0)
      = ((capBivGenSeries R - PowerSeries.map Polynomial.C (capColGenSeries R 0)) *
          (U * A * B)) * PowerSeries.invOfUnit (U * A * B) 1 := by
        rw [mul_assoc, PowerSeries.mul_invOfUnit (U * A * B) 1 hUAB, mul_one]
    _ = PowerSeries.X ^ 5 * PowerSeries.C Polynomial.X *
          PowerSeries.invOfUnit (U * A * B) 1 := by rw [hdiff]

/-- Partial-fraction identity for the bivariate generating function factor:
$x^5 y / \bigl((1 - x^2)(1 - x y - x^2)\bigr) = x^4 / (1 - x y - x^2) - x^4 / (1 - x^2)$. -/
theorem capColGenSeries_gf_decomp (R : Type*) [CommRing R] :
    PowerSeries.X ^ 5 * PowerSeries.C (Polynomial.X : Polynomial R) *
        PowerSeries.invOfUnit
          ((1 - PowerSeries.X ^ 2) *
            (1 - PowerSeries.C (Polynomial.X : Polynomial R) * PowerSeries.X -
              PowerSeries.X ^ 2)) 1 =
      PowerSeries.X ^ 4 *
          PowerSeries.invOfUnit
            (1 - PowerSeries.C (Polynomial.X : Polynomial R) * PowerSeries.X -
              PowerSeries.X ^ 2) 1 -
        PowerSeries.X ^ 4 *
          PowerSeries.invOfUnit (1 - PowerSeries.X ^ 2 : PowerSeries (Polynomial R)) 1 := by
  let A : PowerSeries (Polynomial R) := 1 - PowerSeries.X ^ 2
  let B : PowerSeries (Polynomial R) :=
    1 - PowerSeries.C (Polynomial.X : Polynomial R) * PowerSeries.X - PowerSeries.X ^ 2
  have hA : PowerSeries.constantCoeff A = (1 : (Polynomial R)ˣ) := by simp [A]
  have hB : PowerSeries.constantCoeff B = (1 : (Polynomial R)ˣ) := by simp [B]
  have hAB : PowerSeries.constantCoeff (A * B) = (1 : (Polynomial R)ˣ) := by simp [hA, hB]
  have hmul : (PowerSeries.X ^ 4 * PowerSeries.invOfUnit B 1 -
      PowerSeries.X ^ 4 * PowerSeries.invOfUnit A 1) * (A * B) =
      PowerSeries.X ^ 5 * PowerSeries.C (Polynomial.X : Polynomial R) := by
    calc
      (PowerSeries.X ^ 4 * PowerSeries.invOfUnit B 1 -
          PowerSeries.X ^ 4 * PowerSeries.invOfUnit A 1) * (A * B)
        = PowerSeries.X ^ 4 * (B * PowerSeries.invOfUnit B 1) * A -
            PowerSeries.X ^ 4 * (A * PowerSeries.invOfUnit A 1) * B := by ring
      _ = PowerSeries.X ^ 4 * A - PowerSeries.X ^ 4 * B := by
          simp only [PowerSeries.mul_invOfUnit B 1 hB, PowerSeries.mul_invOfUnit A 1 hA, mul_one]
      _ = PowerSeries.X ^ 5 * PowerSeries.C (Polynomial.X : Polynomial R) := by
          simp only [A, B]; ring
  calc
    PowerSeries.X ^ 5 * PowerSeries.C (Polynomial.X : Polynomial R) *
        PowerSeries.invOfUnit (A * B) 1
      = ((PowerSeries.X ^ 4 * PowerSeries.invOfUnit B 1 -
          PowerSeries.X ^ 4 * PowerSeries.invOfUnit A 1) * (A * B)) *
          PowerSeries.invOfUnit (A * B) 1 := by rw [hmul]
    _ = PowerSeries.X ^ 4 * PowerSeries.invOfUnit B 1 -
          PowerSeries.X ^ 4 * PowerSeries.invOfUnit A 1 := by
        rw [mul_assoc, PowerSeries.mul_invOfUnit (A * B) 1 hAB, mul_one]

private lemma coeff_invOfUnit_one_sub_X (R : Type*) [CommRing R] (m : ℕ) :
    PowerSeries.coeff m (PowerSeries.invOfUnit (1 - PowerSeries.X : PowerSeries R) 1) = 1 := by
  induction m with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_invOfUnit]
    simp
  | succ m ih =>
    have h1 : PowerSeries.invOfUnit (1 - PowerSeries.X : PowerSeries R) 1 *
        (1 - PowerSeries.X ^ 1) = 1 := by
      rw [pow_one]
      exact PowerSeries.invOfUnit_mul (1 - PowerSeries.X : PowerSeries R) 1 (by simp)
    have hc := congrArg (PowerSeries.coeff (m + 1)) h1
    rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow',
      ite_eq_left (Nat.le_add_left 1 m), Nat.add_sub_cancel, PowerSeries.coeff_one,
      ite_eq_right (Nat.succ_ne_zero m)] at hc
    rw [sub_eq_zero.mp hc, ih]

/-- Coefficient extraction `[x^m] (1 - x)^{-(k + 1)} = \binom{m + k}{k}`. -/
theorem coeff_invOfUnit_one_sub_X_pow (R : Type*) [CommRing R] (k m : ℕ) :
    PowerSeries.coeff m
        (PowerSeries.invOfUnit ((1 - PowerSeries.X : PowerSeries R) ^ (k + 1)) 1) =
      ((m + k).choose k : R) := by
  rw [invOfUnit_pow_one (by simp)]
  induction k generalizing m with
  | zero => simp [coeff_invOfUnit_one_sub_X]
  | succ k ih =>
    rw [pow_succ, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
        PowerSeries.coeff i
            (PowerSeries.invOfUnit (1 - PowerSeries.X : PowerSeries R) 1 ^ (k + 1)) *
          PowerSeries.coeff j (PowerSeries.invOfUnit (1 - PowerSeries.X : PowerSeries R) 1)) m]
    have hterm : ∀ i ∈ Finset.range (m + 1),
        PowerSeries.coeff i
            (PowerSeries.invOfUnit (1 - PowerSeries.X : PowerSeries R) 1 ^ (k + 1)) *
          PowerSeries.coeff (m - i)
            (PowerSeries.invOfUnit (1 - PowerSeries.X : PowerSeries R) 1) =
          ((i + k).choose k : R) := fun i _ ↦ by
      rw [ih i, coeff_invOfUnit_one_sub_X, mul_one]
    rw [Finset.sum_congr rfl hterm, ← Nat.cast_sum, sum_range_add_choose, add_assoc]

/-- Coefficient extraction `[x^m] (1 - x)^{-2} = m + 1`. -/
theorem coeff_invOfUnit_one_sub_X_pow_two (R : Type*) [CommRing R] (m : ℕ) :
    PowerSeries.coeff m
        (PowerSeries.invOfUnit ((1 - PowerSeries.X : PowerSeries R) ^ 2) 1) =
      (m : R) + 1 := by
  simpa using coeff_invOfUnit_one_sub_X_pow R 1 m

private noncomputable def doublePow {R : Type*} [CommRing R] (f : PowerSeries R) :
    PowerSeries R :=
  PowerSeries.mk fun n ↦ if Even n then PowerSeries.coeff (n / 2) f else 0

private lemma coeff_doublePow {R : Type*} [CommRing R] (f : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (doublePow f) = if Even n then PowerSeries.coeff (n / 2) f else 0 := by
  rw [doublePow, PowerSeries.coeff_mk]

private lemma doublePow_one {R : Type*} [CommRing R] :
    doublePow (1 : PowerSeries R) = 1 := by
  ext n
  rw [coeff_doublePow, PowerSeries.coeff_one, PowerSeries.coeff_one]
  rcases n with _ | n
  · simp
  · rw [ite_eq_right (Nat.succ_ne_zero n)]
    by_cases hev : Even (n + 1)
    · have hne : (n + 1) / 2 ≠ 0 := by obtain ⟨k, hk⟩ := hev; omega
      simp [hev, hne]
    · simp [hev]

private lemma doublePow_X {R : Type*} [CommRing R] :
    doublePow (PowerSeries.X : PowerSeries R) = PowerSeries.X ^ 2 := by
  ext n
  rw [coeff_doublePow, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
  by_cases hev : Even n <;> by_cases h2 : n = 2
  · subst h2; simp
  · have hne : n / 2 ≠ 1 := by obtain ⟨k, hk⟩ := hev; omega
    simp [hev, h2, hne]
  · subst h2; exact absurd (by decide : Even 2) hev
  · simp [hev, h2]

private lemma doublePow_sub {R : Type*} [CommRing R] (f g : PowerSeries R) :
    doublePow (f - g) = doublePow f - doublePow g := by
  ext n
  simp only [map_sub, coeff_doublePow]
  split_ifs <;> simp

private lemma doublePow_mul {R : Type*} [CommRing R] (f g : PowerSeries R) :
    doublePow (f * g) = doublePow f * doublePow g := by
  ext n
  rw [coeff_doublePow]
  conv_rhs => rw [PowerSeries.coeff_mul]
  have hc : ∀ p : ℕ × ℕ,
      PowerSeries.coeff p.1 (doublePow f) * PowerSeries.coeff p.2 (doublePow g) =
        (if Even p.1 then PowerSeries.coeff (p.1 / 2) f else 0) *
          (if Even p.2 then PowerSeries.coeff (p.2 / 2) g else 0) := by
    intro p; rw [coeff_doublePow, coeff_doublePow]
  simp_rw [hc]
  by_cases hn : Even n
  · rw [ite_eq_left hn]
    obtain ⟨m, rfl⟩ := hn
    rw [show (m + m) / 2 = m by omega, PowerSeries.coeff_mul]
    have hfilt : ∑ p ∈ Finset.antidiagonal (m + m),
        (if Even p.1 then PowerSeries.coeff (p.1 / 2) f else 0) *
          (if Even p.2 then PowerSeries.coeff (p.2 / 2) g else 0) =
        ∑ p ∈ (Finset.antidiagonal (m + m)).filter (fun p ↦ Even p.1 ∧ Even p.2),
          PowerSeries.coeff (p.1 / 2) f * PowerSeries.coeff (p.2 / 2) g := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases h1 : Even p.1 <;> by_cases h2 : Even p.2 <;> simp [h1, h2]
    rw [hfilt]
    refine Finset.sum_bij (fun p _ ↦ (2 * p.1, 2 * p.2)) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_antidiagonal] at hp
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_antidiagonal.mpr (by omega), ⟨p.1, by omega⟩, ⟨p.2, by omega⟩⟩
    · intro p₁ _ p₂ _ heq
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext (by omega) (by omega)
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hp
      obtain ⟨_, ⟨a, ha⟩, ⟨b, hb⟩⟩ := hp
      exact ⟨(a, b), Finset.mem_antidiagonal.mpr (by omega), Prod.ext (by omega) (by omega)⟩
    · intro p _; simp
  · rw [ite_eq_right hn]
    symm
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp
    by_cases h1 : Even p.1
    · have h2 : ¬ Even p.2 := fun ⟨b, hb⟩ ↦
        let ⟨a, ha⟩ := h1; hn ⟨a + b, by omega⟩
      simp [h1, h2]
    · simp [h1]

private lemma doublePow_pow {R : Type*} [CommRing R] (f : PowerSeries R) (k : ℕ) :
    doublePow (f ^ k) = doublePow f ^ k := by
  induction k with
  | zero => simpa using doublePow_one
  | succ k ih => rw [pow_succ, doublePow_mul, ih, pow_succ]

private lemma invOfUnit_one_sub_X_sq_pow (R : Type*) [CommRing R] (k : ℕ) :
    PowerSeries.invOfUnit ((1 - PowerSeries.X ^ 2 : PowerSeries R) ^ (k + 1)) 1 =
      doublePow (PowerSeries.invOfUnit ((1 - PowerSeries.X : PowerSeries R) ^ (k + 1)) 1) := by
  let u : PowerSeries R := (1 - PowerSeries.X) ^ (k + 1)
  let w : PowerSeries R := (1 - PowerSeries.X ^ 2) ^ (k + 1)
  have hu : PowerSeries.constantCoeff u = ((1 : Rˣ) : R) := by simp [u]
  have hw : PowerSeries.constantCoeff w = ((1 : Rˣ) : R) := by simp [w]
  have hdu : doublePow u = w := by
    simp only [u, w, doublePow_pow, doublePow_sub, doublePow_one, doublePow_X]
  have hmul : w * doublePow (PowerSeries.invOfUnit u 1) = 1 := by
    rw [← hdu, ← doublePow_mul, PowerSeries.mul_invOfUnit u 1 hu, doublePow_one]
  calc
    PowerSeries.invOfUnit w 1
      = (PowerSeries.invOfUnit w 1 * w) * doublePow (PowerSeries.invOfUnit u 1) := by
        rw [mul_assoc, hmul, mul_one]
    _ = doublePow (PowerSeries.invOfUnit u 1) := by
        rw [PowerSeries.invOfUnit_mul w 1 hw, one_mul]

/-- Coefficient extraction
`[x^m] (1 - x^2)^{-(k + 1)} = if Even m then \binom{m / 2 + k}{k} else 0`. -/
theorem coeff_invOfUnit_one_sub_X_sq_pow (R : Type*) [CommRing R] (k m : ℕ) :
    PowerSeries.coeff m
        (PowerSeries.invOfUnit ((1 - PowerSeries.X ^ 2 : PowerSeries R) ^ (k + 1)) 1) =
      if Even m then ((m / 2 + k).choose k : R) else 0 := by
  rw [invOfUnit_one_sub_X_sq_pow, coeff_doublePow, coeff_invOfUnit_one_sub_X_pow]

/-- Explicit capacity count (generating-function proof):
for `5 ≤ n` and `1 ≤ k ≤ n - 4`,
$w(n, k) = \sum_{r=1}^{\lfloor (n - k - 2)/2 \rfloor} (n - k - 2r - 1) \binom{k + r - 1}{k}$. -/
theorem w_eq_sum_choose_of_gf {n k : ℕ} (hn : 5 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n - 4) :
    w n k = ∑ r ∈ Finset.Icc 1 ((n - k - 2) / 2),
      (n - k - 2 * r - 1) * (k + r - 1).choose k := by
  have hseries := congrArg (PowerSeries.coeff n) (capColGenSeries_eq ℤ hk1)
  have h1 : PowerSeries.constantCoeff ((1 - PowerSeries.X : PowerSeries ℤ) ^ 2) =
      ((1 : ℤˣ) : ℤ) := by simp
  have h2 : PowerSeries.constantCoeff ((1 - PowerSeries.X ^ 2 : PowerSeries ℤ) ^ (k + 1)) =
      ((1 : ℤˣ) : ℤ) := by simp
  rw [coeff_capColGenSeries, invOfUnit_mul_one h1 h2, PowerSeries.coeff_X_pow_mul'] at hseries
  rw [ite_eq_left (by omega : k + 4 ≤ n), PowerSeries.coeff_mul] at hseries
  let M : ℕ := n - (k + 4)
  have hterm : (∑ p ∈ Finset.antidiagonal M,
      PowerSeries.coeff p.1
          (PowerSeries.invOfUnit ((1 - PowerSeries.X : PowerSeries ℤ) ^ 2) 1) *
        PowerSeries.coeff p.2
          (PowerSeries.invOfUnit ((1 - PowerSeries.X ^ 2 : PowerSeries ℤ) ^ (k + 1)) 1)) =
      ∑ p ∈ (Finset.antidiagonal M).filter (fun p ↦ Even p.2),
        ((p.1 : ℤ) + 1) * (((p.2 / 2 + k).choose k : ℕ) : ℤ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [coeff_invOfUnit_one_sub_X_pow_two, coeff_invOfUnit_one_sub_X_sq_pow]
    split_ifs <;> simp
  have hbij : (∑ p ∈ (Finset.antidiagonal M).filter (fun p ↦ Even p.2),
      ((p.1 : ℤ) + 1) * (((p.2 / 2 + k).choose k : ℕ) : ℤ)) =
      ∑ r ∈ Finset.Icc 1 ((n - k - 2) / 2),
        ((n - k - 2 * r - 1 : ℕ) : ℤ) * (((k + r - 1).choose k : ℕ) : ℤ) := by
    symm
    refine Finset.sum_bij (fun r _ ↦ (M - 2 * (r - 1), 2 * (r - 1))) ?_ ?_ ?_ ?_
    · intro r hr
      rw [Finset.mem_Icc] at hr
      have h2r : 2 * r ≤ n - k - 2 := (Nat.le_div_iff_mul_le (by omega)).mp hr.2 |>.trans_eq'
        (by rw [mul_comm])
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_antidiagonal.mpr (by omega), ⟨r - 1, by omega⟩⟩
    · intro r₁ hr₁ r₂ hr₂ heq
      rw [Finset.mem_Icc] at hr₁ hr₂
      simp only [Prod.mk.injEq] at heq
      omega
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hp
      obtain ⟨_, s, hs⟩ := hp
      refine ⟨s + 1, Finset.mem_Icc.mpr ⟨by omega, ?_⟩, Prod.ext (by omega) (by omega)⟩
      rw [Nat.le_div_iff_mul_le (by omega)]
      omega
    · intro r hr
      rw [Finset.mem_Icc] at hr
      have h2r : 2 * r ≤ n - k - 2 := (Nat.le_div_iff_mul_le (by omega)).mp hr.2 |>.trans_eq'
        (by rw [mul_comm])
      dsimp only
      rw [show ((M - 2 * (r - 1) : ℕ) : ℤ) + 1 = ((n - k - 2 * r - 1 : ℕ) : ℤ) by omega,
        show 2 * (r - 1) / 2 + k = k + r - 1 by omega]
  rw [hterm, hbij] at hseries
  exact Int.ofNat.inj (by simpa [Nat.cast_sum, Nat.cast_mul] using hseries)

/-! ### Section 2.3: Block decomposition and combinatorial proof of Theorem 1 -/

/-- The inner `{1, 2}`-segment $2^{a_0} 1 2^{a_1} 1 \cdots 1 2^{a_k}$ between the outer runs of
leading and trailing `1`s. -/
def capMidList : ∀ {k : ℕ}, (Fin (k + 1) → ℕ) → List ℕ
  | 0, a => List.replicate (a 0) 2
  | _ + 1, a => List.replicate (a 0) 2 ++ [1] ++ capMidList (fun i ↦ a i.succ)

/-- Base equation `capMidList` for `k = 0`. -/
@[simp] theorem capMidList_zero (a : Fin 1 → ℕ) :
    capMidList a = List.replicate (a 0) 2 := by rfl

/-- Recursive equation `capMidList` for `k + 1`. -/
@[simp] theorem capMidList_succ {k : ℕ} (a : Fin (k + 2) → ℕ) :
    capMidList a = List.replicate (a 0) 2 ++ [1] ++ capMidList (fun i ↦ a i.succ) := by rfl

/-- The `{1, 2}`-block list $1^x 2^{a_0} 1 2^{a_1} 1 \cdots 1 2^{a_k} 1^y$. -/
def capBlockList {k : ℕ} (x y : ℕ) (a : Fin (k + 1) → ℕ) : List ℕ :=
  List.replicate x 1 ++ capMidList a ++ List.replicate y 1

/-- Unfolding equation for `capBlockList`. -/
theorem capBlockList_def {k : ℕ} (x y : ℕ) (a : Fin (k + 1) → ℕ) :
    capBlockList x y a = List.replicate x 1 ++ capMidList a ++ List.replicate y 1 := by rfl

private lemma isBinList_capMidList : ∀ {k : ℕ} (a : Fin (k + 1) → ℕ),
    ∀ b ∈ capMidList a, b = 1 ∨ b = 2
  | 0, a, b, hb => by
    simp only [capMidList_zero] at hb
    exact Or.inr (List.eq_of_mem_replicate hb)
  | _ + 1, a, b, hb => by
    simp only [capMidList_succ, List.mem_append, List.mem_singleton] at hb
    rcases hb with (hb | rfl) | hb
    · exact Or.inr (List.eq_of_mem_replicate hb)
    · exact Or.inl rfl
    · exact isBinList_capMidList (fun i ↦ a i.succ) b hb

private lemma isBinList_capBlockList {k : ℕ} (x y : ℕ) (a : Fin (k + 1) → ℕ) :
    ∀ b ∈ capBlockList x y a, b = 1 ∨ b = 2 := by
  intro b hb
  rw [capBlockList_def] at hb
  simp only [List.mem_append] at hb
  rcases hb with (hb | hb) | hb
  · exact Or.inl (List.eq_of_mem_replicate hb)
  · exact isBinList_capMidList a b hb
  · exact Or.inl (List.eq_of_mem_replicate hb)

private lemma sum_capMidList : ∀ {k : ℕ} (a : Fin (k + 1) → ℕ),
    (capMidList a).sum = 2 * ∑ i, a i + k
  | 0, a => by simp [mul_comm]
  | _ + 1, a => by
    rw [capMidList_succ, List.sum_append, List.sum_append, List.sum_replicate, List.sum_singleton,
      sum_capMidList (fun i ↦ a i.succ)]
    conv_rhs => rw [Fin.sum_univ_succ]
    simp only [smul_eq_mul]
    omega

/-- Sum of the parts of `capBlockList x y a`. -/
theorem sum_capBlockList {k : ℕ} (x y : ℕ) (a : Fin (k + 1) → ℕ) :
    (capBlockList x y a).sum = x + y + 2 * ∑ i, a i + k := by
  rw [capBlockList_def, List.sum_append, List.sum_append, List.sum_replicate, List.sum_replicate,
    sum_capMidList]
  simp only [smul_eq_mul, mul_one]
  omega

private lemma count_one_capMidList : ∀ {k : ℕ} (a : Fin (k + 1) → ℕ),
    (capMidList a).count 1 = k
  | 0, a => by simp [List.count_replicate]
  | _ + 1, a => by
    rw [capMidList_succ, List.count_append, List.count_append, List.count_replicate,
      count_one_capMidList (fun i ↦ a i.succ)]
    simp [add_comm]

private lemma replicate_two_append_one_inj : ∀ {m₁ m₂ : ℕ} {t₁ t₂ : List ℕ},
    List.replicate m₁ 2 ++ 1 :: t₁ = List.replicate m₂ 2 ++ 1 :: t₂ →
    m₁ = m₂ ∧ t₁ = t₂
  | 0, 0, _, _, h => ⟨rfl, by simpa using h⟩
  | 0, _ + 1, _, _, h => by simp [List.replicate_succ] at h
  | _ + 1, 0, _, _, h => by simp [List.replicate_succ] at h
  | m₁ + 1, m₂ + 1, _, _, h => by
    simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
    obtain ⟨hm, ht⟩ := replicate_two_append_one_inj h
    exact ⟨congrArg Nat.succ hm, ht⟩

private lemma capMidList_inj : ∀ {k : ℕ} {a₁ a₂ : Fin (k + 1) → ℕ},
    capMidList a₁ = capMidList a₂ → a₁ = a₂
  | 0, a₁, a₂, h => by
    simp only [capMidList_zero] at h
    have hl := congrArg List.length h
    simp only [List.length_replicate] at hl
    ext i
    rw [Fin.eq_zero i]
    exact hl
  | k + 1, a₁, a₂, h => by
    simp only [capMidList_succ, List.append_assoc, List.singleton_append] at h
    obtain ⟨h0, htail⟩ := replicate_two_append_one_inj h
    have hsucc := capMidList_inj htail
    ext i
    induction i using Fin.cases with
    | zero => exact h0
    | succ j => exact congrFun hsucc j

private lemma exists_capMidList_of_count_one : ∀ (α : List ℕ),
    (∀ b ∈ α, b = 1 ∨ b = 2) → ∀ k, α.count 1 = k → ∃ c : Fin (k + 1) → ℕ, α = capMidList c
  | [], _, k, hk => by
    simp only [List.count_nil] at hk
    subst hk
    exact ⟨fun _ ↦ 0, rfl⟩
  | b :: t, hα, k, hk => by
    have ht : ∀ x ∈ t, x = 1 ∨ x = 2 := fun x hx ↦ hα x (List.mem_cons_of_mem b hx)
    rcases hα b List.mem_cons_self with rfl | rfl
    · simp only [List.count_cons_self] at hk
      subst hk
      obtain ⟨c', hc'⟩ := exists_capMidList_of_count_one t ht (t.count 1) rfl
      refine ⟨Fin.cons 0 c', ?_⟩
      simp [capMidList_succ, hc']
    · simp only [List.count_cons_of_ne (by decide : (2 : ℕ) ≠ 1)] at hk
      obtain ⟨c', hc'⟩ := exists_capMidList_of_count_one t ht k hk
      refine ⟨fun i ↦ if i = 0 then c' 0 + 1 else c' i, ?_⟩
      cases k with
      | zero => simp [hc', List.replicate_succ]
      | succ k' =>
        rw [capMidList_succ, hc']
        simp [List.replicate_succ]

private def bumpEnds {k : ℕ} (c : Fin (k + 1) → ℕ) : Fin (k + 1) → ℕ :=
  fun i ↦ c i + (if i = 0 then 1 else 0) + (if i = Fin.last k then 1 else 0)

private lemma one_le_bumpEnds_zero {k : ℕ} (c : Fin (k + 1) → ℕ) : 1 ≤ bumpEnds c 0 := by
  simp only [bumpEnds, ↓reduceIte]; omega

private lemma one_le_bumpEnds_last {k : ℕ} (c : Fin (k + 1) → ℕ) :
    1 ≤ bumpEnds c (Fin.last k) := by
  simp only [bumpEnds, ↓reduceIte]; omega

private lemma capMidList_append_two : ∀ {k : ℕ} (d : Fin (k + 1) → ℕ),
    capMidList d ++ [2] = capMidList (fun i ↦ d i + if i = Fin.last k then 1 else 0)
  | 0, d => by
    simp [Fin.last_zero, List.replicate_succ']
  | k + 1, d => by
    rw [capMidList_succ, List.append_assoc, List.append_assoc,
      capMidList_append_two (fun i ↦ d i.succ), capMidList_succ]
    have h0 : (0 : Fin (k + 2)) ≠ Fin.last (k + 1) := by
      intro h; exact absurd (congrArg Fin.val h) (by simp)
    simp only [h0, ↓reduceIte, add_zero, List.append_assoc]
    rw [show (fun i : Fin (k + 1) ↦ d i.succ + if i.succ = Fin.last (k + 1) then 1 else 0) =
      fun i ↦ d i.succ + if i = Fin.last k then 1 else 0 from
      funext fun i ↦ by simp only [← Fin.succ_last k, Fin.succ_inj]]

private lemma two_cons_capMidList {k : ℕ} (c : Fin (k + 1) → ℕ) :
    2 :: capMidList c = capMidList (fun i ↦ c i + if i = 0 then 1 else 0) := by
  cases k with
  | zero => simp [List.replicate_succ]
  | succ k' =>
    rw [capMidList_succ, capMidList_succ]
    simp [List.replicate_succ]

private lemma two_append_capMidList_append_two {k : ℕ} (c : Fin (k + 1) → ℕ) :
    [2] ++ capMidList c ++ [2] = capMidList (bumpEnds c) := by
  rw [List.append_assoc, List.singleton_append, capMidList_append_two, two_cons_capMidList]
  congr 1; ext i; simp only [bumpEnds]; omega

private lemma sum_bumpEnds {k : ℕ} (c : Fin (k + 1) → ℕ) :
    ∑ i, bumpEnds c i = (∑ i, c i) + 2 := by
  simp only [bumpEnds, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma bumpEnds_inj {k : ℕ} {c₁ c₂ : Fin (k + 1) → ℕ}
    (h : bumpEnds c₁ = bumpEnds c₂) : c₁ = c₂ := by
  ext i
  have hi := congrFun h i
  simp only [bumpEnds] at hi
  omega

private lemma exists_bumpEnds {k : ℕ} (hk : 1 ≤ k) {a : Fin (k + 1) → ℕ}
    (h0 : 1 ≤ a 0) (hlast : 1 ≤ a (Fin.last k)) :
    ∃ c : Fin (k + 1) → ℕ, bumpEnds c = a := by
  refine ⟨fun i ↦ a i - (if i = 0 then 1 else 0) - (if i = Fin.last k then 1 else 0), ?_⟩
  ext i
  have hne : (0 : Fin (k + 1)) ≠ Fin.last k := fun h ↦
    absurd (congrArg Fin.val h) (by simp; omega)
  simp only [bumpEnds]
  by_cases hi0 : i = 0 <;> by_cases hil : i = Fin.last k
  · exact absurd (hi0.symm.trans hil) hne
  · subst hi0; simp [hil]; omega
  · subst hil; simp [hi0]; omega
  · simp [hi0, hil]

/-- Uniqueness of the `(x, y, a)` block decomposition when `1 ≤ a 0` and
`1 ≤ a (Fin.last k)`. -/
theorem capBlockList_inj {k : ℕ} {x₁ x₂ y₁ y₂ : ℕ} {a₁ a₂ : Fin (k + 1) → ℕ}
    (hk : 1 ≤ k) (ha10 : 1 ≤ a₁ 0) (ha1k : 1 ≤ a₁ (Fin.last k))
    (ha20 : 1 ≤ a₂ 0) (ha2k : 1 ≤ a₂ (Fin.last k))
    (heq : capBlockList x₁ y₁ a₁ = capBlockList x₂ y₂ a₂) :
    x₁ = x₂ ∧ y₁ = y₂ ∧ a₁ = a₂ := by
  obtain ⟨c₁, rfl⟩ := exists_bumpEnds hk ha10 ha1k
  obtain ⟨c₂, rfl⟩ := exists_bumpEnds hk ha20 ha2k
  rw [capBlockList_def, capBlockList_def, ← two_append_capMidList_append_two,
    ← two_append_capMidList_append_two] at heq
  have heq' : List.replicate x₁ 1 ++ [2] ++ capMidList c₁ ++ [2] ++ List.replicate y₁ 1 =
      List.replicate x₂ 1 ++ [2] ++ capMidList c₂ ++ [2] ++ List.replicate y₂ 1 := by
    simpa [List.append_assoc] using heq
  obtain ⟨rfl, rfl, hmid⟩ := outer_ones_two_mid_two_inj heq'
  exact ⟨rfl, rfl, congrArg bumpEnds (capMidList_inj hmid)⟩

/-- Block decomposition characterizing $\mathcal{B}_{n,k}$ for `1 ≤ k`:
`π ∈ binCompositionsCap n k` iff $\pi = 1^x 2^{a_0} 1 \cdots 1 2^{a_k} 1^y$ with
`1 ≤ a 0`, `1 ≤ a (Fin.last k)`, and `x + y + 2 * ∑ i, a i + k = n`. -/
theorem mem_binCompositionsCap_iff_exists_capBlockList {n k : ℕ} (hk : 1 ≤ k)
    (π : Composition n) :
    π ∈ binCompositionsCap n k ↔
      ∃ (x y : ℕ) (a : Fin (k + 1) → ℕ),
        1 ≤ a 0 ∧ 1 ≤ a (Fin.last k) ∧
          x + y + 2 * ∑ i, a i + k = n ∧ π.blocks = capBlockList x y a := by
  refine ⟨fun hπ ↦ ?_, fun ⟨x, y, a, ha0, hak, _, hblk⟩ ↦ ?_⟩
  · rw [mem_binCompositionsCap_iff] at hπ
    have hc2 : 2 ≤ π.blocks.count 2 := by
      by_contra! hc
      have hcap0 := listCap_eq_zero_of_count_two_le_one
        ((mem_binCompositions_iff π).mp hπ.1) (by omega)
      rw [← cap_eq_listCap, hπ.2] at hcap0
      omega
    obtain ⟨x, y, α, hblk, hα⟩ := binCompositions_outer_ones_two_mid_two hπ.1 hc2
    have hcap : α.count 1 = k := by
      rw [← hπ.2]
      exact (cap_outer_ones_two_mid_two hα hblk).symm
    obtain ⟨c, rfl⟩ := exists_capMidList_of_count_one α hα k hcap
    refine ⟨x, y, bumpEnds c, one_le_bumpEnds_zero c, one_le_bumpEnds_last c, ?_, ?_⟩
    · have hs := congrArg List.sum hblk
      rw [π.blocks_sum] at hs
      have hsum : (List.replicate x 1 ++ [2] ++ capMidList c ++ [2] ++ List.replicate y 1).sum =
          (capBlockList x y (bumpEnds c)).sum := by
        rw [capBlockList_def, ← two_append_capMidList_append_two]
        simp [List.append_assoc]
      rw [hsum, sum_capBlockList] at hs
      exact hs.symm
    · rw [capBlockList_def, ← two_append_capMidList_append_two]
      simpa [List.append_assoc] using hblk
  · rw [mem_binCompositionsCap_iff, mem_binCompositions_iff]
    refine ⟨fun b hb ↦ isBinList_capBlockList x y a b (hblk ▸ hb), ?_⟩
    obtain ⟨c, rfl⟩ := exists_bumpEnds hk ha0 hak
    have hblk' : π.blocks =
        List.replicate x 1 ++ [2] ++ capMidList c ++ [2] ++ List.replicate y 1 := by
      rw [hblk, capBlockList_def, ← two_append_capMidList_append_two]
      simp [List.append_assoc]
    rw [cap_outer_ones_two_mid_two (isBinList_capMidList c) hblk', count_one_capMidList]

private def weakComps (k s : ℕ) : Finset (Fin (k + 1) → ℕ) :=
  (Fintype.piFinset fun _ : Fin (k + 1) ↦ Finset.Icc 0 s).filter fun c ↦ ∑ i, c i = s

private lemma mem_weakComps_iff {k s : ℕ} {c : Fin (k + 1) → ℕ} :
    c ∈ weakComps k s ↔ ∑ i, c i = s := by
  simp only [weakComps, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, zero_le,
    true_and]
  refine ⟨And.right, fun h ↦ ⟨fun i ↦ ?_, h⟩⟩
  rw [← h]
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

private lemma card_weakComps : ∀ (k s : ℕ), (weakComps k s).card = (k + s).choose k
  | 0, s => by
    have hsing : weakComps 0 s = {fun _ ↦ s} := by
      ext c
      simp only [mem_weakComps_iff, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty,
        add_zero, Finset.mem_singleton]
      exact ⟨fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i, h], fun h ↦ by simp [h]⟩
    rw [hsing, Finset.card_singleton, Nat.choose_zero_right]
  | k + 1, s => by
    have hbij : (weakComps (k + 1) s).card =
        ((Finset.Icc 0 s).sigma fun t ↦ weakComps k (s - t)).card := by
      refine Finset.card_bij (fun c _ ↦ ⟨c 0, fun i ↦ c i.succ⟩) ?_ ?_ ?_
      · intro c hc
        rw [mem_weakComps_iff, Fin.sum_univ_succ] at hc
        simp only [Finset.mem_sigma, Finset.mem_Icc, zero_le, true_and, mem_weakComps_iff]
        exact ⟨by omega, by omega⟩
      · intro c₁ _ c₂ _ heq
        simp only [Sigma.mk.injEq, heq_eq_eq] at heq
        ext i
        induction i using Fin.cases with
        | zero => exact heq.1
        | succ j => exact congrFun heq.2 j
      · intro ⟨t, c'⟩ htc
        simp only [Finset.mem_sigma, Finset.mem_Icc, zero_le, true_and, mem_weakComps_iff] at htc
        refine ⟨Fin.cons t c', ?_, rfl⟩
        rw [mem_weakComps_iff, Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        omega
    rw [hbij, Finset.card_sigma]
    have hsum : ∑ t ∈ Finset.Icc 0 s, (weakComps k (s - t)).card =
        ∑ u ∈ Finset.range (s + 1), (u + k).choose k := by
      refine Finset.sum_bij (fun t _ ↦ s - t) ?_ ?_ ?_ ?_
      · intro t ht; rw [Finset.mem_Icc] at ht; rw [Finset.mem_range]; omega
      · intro t₁ ht₁ t₂ ht₂ _; rw [Finset.mem_Icc] at ht₁ ht₂; omega
      · intro u hu; rw [Finset.mem_range] at hu
        exact ⟨s - u, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro t _; rw [card_weakComps, add_comm]
    rw [hsum, sum_range_add_choose]
    congr 1; omega

/-- Explicit capacity count (combinatorial block-decomposition proof):
for `5 ≤ n` and `1 ≤ k ≤ n - 4`,
$w(n, k) = \sum_{r=1}^{\lfloor (n - k - 2)/2 \rfloor} (n - k - 2r - 1) \binom{k + r - 1}{k}$. -/
theorem w_eq_sum_choose {n k : ℕ} (hn : 5 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n - 4) :
    w n k = ∑ r ∈ Finset.Icc 1 ((n - k - 2) / 2),
      (n - k - 2 * r - 1) * (k + r - 1).choose k := by
  have hnk4 : k + 4 ≤ n := by omega
  let S : Finset ((r : ℕ) × ((Fin (k + 1) → ℕ) × ℕ)) :=
    (Finset.Icc 1 ((n - k - 2) / 2)).sigma fun r ↦
      weakComps k (r - 1) ×ˢ Finset.range (n - k - 2 * r - 1)
  have hS_card : S.card = ∑ r ∈ Finset.Icc 1 ((n - k - 2) / 2),
      (n - k - 2 * r - 1) * (k + r - 1).choose k := by
    simp only [S, Finset.card_sigma, Finset.card_product, Finset.card_range, card_weakComps]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_Icc] at hr
    rw [mul_comm, show k + (r - 1) = k + r - 1 by omega]
  rw [← hS_card, w_def]
  symm
  refine Finset.card_bij (fun ⟨r, c, x⟩ hrcx ↦
    mkComposition (capBlockList x (n - k - 2 * r - 2 - x) (bumpEnds c))
      (fun b hb ↦ by rcases isBinList_capBlockList _ _ _ b hb with rfl | rfl <;> omega)
      (by
        simp only [S, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_product, mem_weakComps_iff,
          Finset.mem_range] at hrcx
        have h2r : 2 * r ≤ n - k - 2 := (Nat.le_div_iff_mul_le (by omega)).mp hrcx.1.2 |>.trans_eq'
          (by rw [mul_comm])
        rw [sum_capBlockList, sum_bumpEnds, hrcx.2.1]
        omega)) ?_ ?_ ?_
  · intro ⟨r, c, x⟩ hrcx
    simp only [S, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_product, mem_weakComps_iff,
      Finset.mem_range] at hrcx
    have h2r : 2 * r ≤ n - k - 2 := (Nat.le_div_iff_mul_le (by omega)).mp hrcx.1.2 |>.trans_eq'
      (by rw [mul_comm])
    rw [mem_binCompositionsCap_iff_exists_capBlockList hk1]
    exact ⟨x, n - k - 2 * r - 2 - x, bumpEnds c, one_le_bumpEnds_zero c, one_le_bumpEnds_last c,
      by rw [sum_bumpEnds, hrcx.2.1]; omega, rfl⟩
  · intro ⟨r₁, c₁, x₁⟩ h₁ ⟨r₂, c₂, x₂⟩ h₂ heq
    simp only [S, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_product, mem_weakComps_iff,
      Finset.mem_range] at h₁ h₂
    have hblk := congrArg Composition.blocks heq
    simp only [blocks_mkComposition] at hblk
    obtain ⟨rfl, _, ha⟩ := capBlockList_inj hk1 (one_le_bumpEnds_zero c₁)
      (one_le_bumpEnds_last c₁) (one_le_bumpEnds_zero c₂) (one_le_bumpEnds_last c₂) hblk
    obtain rfl := bumpEnds_inj ha
    have hr12 : r₁ - 1 = r₂ - 1 := h₁.2.1.symm.trans h₂.2.1
    have hr : r₁ = r₂ := by omega
    subst hr
    rfl
  · intro π hπ
    obtain ⟨x, y, a, ha0, hak, hsum, hblk⟩ :=
      (mem_binCompositionsCap_iff_exists_capBlockList hk1 π).mp hπ
    obtain ⟨c, rfl⟩ := exists_bumpEnds hk1 ha0 hak
    rw [sum_bumpEnds] at hsum
    let r : ℕ := ∑ i, c i + 1
    have hr_le : r ≤ (n - k - 2) / 2 := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      omega
    have hy : y = n - k - 2 * r - 2 - x := by omega
    have hx : x < n - k - 2 * r - 1 := by omega
    refine ⟨⟨r, c, x⟩, ?_, Composition.ext ?_⟩
    · simp only [S, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_product, mem_weakComps_iff,
        Finset.mem_range]
      exact ⟨⟨by omega, hr_le⟩, rfl, hx⟩
    · simp only [blocks_mkComposition, hblk, hy]

end Papers.arxiv_2501_09931
