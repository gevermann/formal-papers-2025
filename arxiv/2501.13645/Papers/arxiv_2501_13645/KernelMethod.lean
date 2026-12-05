module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger, "Cornerless, peakless,
   valleyless Motzkin paths (regular and skew) and applications to bargraphs", arXiv:2501.13645,
   https://arxiv.org/abs/2501.13645v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_13645.Defs

/-!
# Formal Kernel Method Infrastructure for Bivariate Power Series

Algebraic kernel-method primitives over arbitrary commutative rings `R` for bivariate generating
series in `(R⟦X⟧)⟦X⟧`, used in both Section 2 (regular Motzkin paths) and Section 3 (skew Motzkin
paths) of *Cornerless, peakless, valleyless Motzkin paths (regular and skew) and applications to
bar graphs* by Helmut Prodinger (`arXiv:2501.13645v1`).

## Main declarations

* `Papers.arxiv_2501_13645.mul_left_cancel_X`: left cancellation of `X` in `R⟦X⟧`.
* `Papers.arxiv_2501_13645.mul_left_cancel_X_sub_C`: left cancellation of `X - C r` in
  `(R⟦X⟧)⟦X⟧` whenever `constantCoeff r = 0`.
* `Papers.arxiv_2501_13645.evalZeroHom`: evaluation ring homomorphism `(R⟦X⟧)⟦X⟧ →+* R⟦X⟧`
  sending `u ↦ r` for any `r ∈ R⟦X⟧` with `constantCoeff r = 0`.
* `Papers.arxiv_2501_13645.cancel_bad_factor`: formal kernel-method lemma dividing out the bad
  factor `X - C r` from `(A * (X - C r)) * F = (X - C r) * P + C rem`.
-/

public section

namespace Papers.arxiv_2501_13645

open PowerSeries

/-- Left cancellation of `X` in any formal power series ring `R⟦X⟧`. -/
theorem mul_left_cancel_X {R : Type*} [Semiring R] {f g : R⟦X⟧}
    (h : (X : R⟦X⟧) * f = X * g) : f = g := by
  ext n
  have hn := congrArg (coeff (n + 1)) h
  simpa [coeff_succ_X_mul] using hn

/-- Left cancellation of `X ^ k` in any formal power series ring `R⟦X⟧`. -/
theorem mul_left_cancel_X_pow {R : Type*} [Semiring R] (k : ℕ) {f g : R⟦X⟧}
    (h : (X : R⟦X⟧) ^ k * f = X ^ k * g) : f = g := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    apply ih
    apply mul_left_cancel_X
    simpa [pow_succ', mul_assoc] using h

private theorem coeff_pow_eq_zero_of_lt {R : Type*} [Semiring R] {r : R⟦X⟧}
    (hr : constantCoeff r = 0) : ∀ {k n : ℕ}, n < k → coeff n (r ^ k) = 0
  | 0, _, h => (Nat.not_lt_zero _ h).elim
  | k + 1, n, h => by
    rw [pow_succ', coeff_mul]
    apply Finset.sum_eq_zero
    intro p hp
    rw [Finset.mem_antidiagonal] at hp
    rcases p with ⟨a, b⟩
    cases a with
    | zero =>
      simp [hr]
    | succ a =>
      have hb : b < k := by omega
      simp [coeff_pow_eq_zero_of_lt hr hb]

private theorem coeff_mul_pow_eq_zero_of_lt {R : Type*} [Semiring R] {r : R⟦X⟧}
    (hr : constantCoeff r = 0) (a : R⟦X⟧) {k n : ℕ} (h : n < k) :
    coeff n (a * r ^ k) = 0 := by
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro p hp
  rw [Finset.mem_antidiagonal] at hp
  have hb : p.2 < k := by omega
  simp [coeff_pow_eq_zero_of_lt hr hb]

/-- If `constantCoeff r = 0`, then `X - C r` is a non-zero-divisor in `(R⟦X⟧)⟦X⟧`. -/
theorem mul_left_cancel_X_sub_C {R : Type*} [CommRing R] {r : R⟦X⟧}
    (hr : constantCoeff r = 0) {P Q : (R⟦X⟧)⟦X⟧}
    (h : (X - C r) * P = (X - C r) * Q) : P = Q := by
  suffices h0 : ∀ S : (R⟦X⟧)⟦X⟧, (X - C r) * S = 0 → S = 0 by
    have hd : (X - C r) * (P - Q) = 0 := by rw [mul_sub, sub_eq_zero]; exact h
    exact sub_eq_zero.mp (h0 (P - Q) hd)
  intro S hS
  have hstep : ∀ j : ℕ, coeff j S = r * coeff (j + 1) S := by
    intro j
    have hj := congrArg (coeff (j + 1)) hS
    simp only [sub_mul, map_sub, coeff_succ_X_mul, coeff_C_mul, map_zero, sub_eq_zero] at hj
    exact hj
  have hiter : ∀ k j : ℕ, coeff j S = r ^ k * coeff (j + k) S := by
    intro k
    induction k with
    | zero => intro j; simp
    | succ k ih =>
      intro j
      rw [hstep j, ih (j + 1)]
      rw [show j + 1 + k = j + (k + 1) by omega, pow_succ', mul_assoc]
  ext j n
  rw [hiter (n + 1) j]
  have hz := coeff_mul_pow_eq_zero_of_lt hr (coeff (j + (n + 1)) S) (Nat.lt_succ_self n)
  simpa [mul_comm] using hz

/-- Coefficient of `z^n` in the formal evaluation `P(r) ∈ R⟦X⟧` at `u = r`. -/
noncomputable def evalZeroCoeff {R : Type*} [Semiring R] (r : R⟦X⟧)
    (P : (R⟦X⟧)⟦X⟧) (n : ℕ) : R :=
  ∑ j ∈ Finset.range (n + 1), coeff n (coeff j P * r ^ j)

theorem evalZeroCoeff_def {R : Type*} [Semiring R] (r : R⟦X⟧) (P : (R⟦X⟧)⟦X⟧) (n : ℕ) :
    evalZeroCoeff r P n = ∑ j ∈ Finset.range (n + 1), coeff n (coeff j P * r ^ j) := by rfl

/-- Formal evaluation `P ↦ P(r) ∈ R⟦X⟧` substituting `u ↦ r` in `(R⟦X⟧)⟦X⟧`. -/
noncomputable def evalZero {R : Type*} [Semiring R] (r : R⟦X⟧) (P : (R⟦X⟧)⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk (evalZeroCoeff r P)

theorem evalZero_def {R : Type*} [Semiring R] (r : R⟦X⟧) (P : (R⟦X⟧)⟦X⟧) :
    evalZero r P = PowerSeries.mk (evalZeroCoeff r P) := by rfl

@[simp]
theorem coeff_evalZero {R : Type*} [Semiring R] (r : R⟦X⟧) (P : (R⟦X⟧)⟦X⟧) (n : ℕ) :
    coeff n (evalZero r P) = ∑ j ∈ Finset.range (n + 1), coeff n (coeff j P * r ^ j) := by
  simp [evalZero_def, evalZeroCoeff_def]

private theorem evalZero_one {R : Type*} [Semiring R] (r : R⟦X⟧) :
    evalZero r 1 = 1 := by
  ext n
  rw [coeff_evalZero, Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    simp [PowerSeries.coeff_one, hj]
  · intro h0
    exact (h0 (Finset.mem_range.mpr (Nat.zero_lt_succ n))).elim

private theorem evalZero_zero {R : Type*} [Semiring R] (r : R⟦X⟧) :
    evalZero r 0 = 0 := by
  ext n
  simp

private theorem evalZero_add {R : Type*} [Semiring R] (r : R⟦X⟧) (P Q : (R⟦X⟧)⟦X⟧) :
    evalZero r (P + Q) = evalZero r P + evalZero r Q := by
  ext n
  simp [add_mul, Finset.sum_add_distrib]

private theorem evalZero_mul {R : Type*} [CommSemiring R] {r : R⟦X⟧}
    (hr : constantCoeff r = 0) (P Q : (R⟦X⟧)⟦X⟧) :
    evalZero r (P * Q) = evalZero r P * evalZero r Q := by
  ext n
  rw [coeff_evalZero, coeff_mul]
  let A : R⟦X⟧ := ∑ a ∈ Finset.range (n + 1), coeff a P * r ^ a
  let B : R⟦X⟧ := ∑ b ∈ Finset.range (n + 1), coeff b Q * r ^ b
  have hLHS :
      ∑ j ∈ Finset.range (n + 1), coeff n (coeff j (P * Q) * r ^ j) =
      coeff n (A * B) := by
    change _ = coeff n ((∑ a ∈ Finset.range (n + 1), coeff a P * r ^ a) *
      (∑ b ∈ Finset.range (n + 1), coeff b Q * r ^ b))
    rw [Finset.sum_mul_sum]
    simp_rw [map_sum]
    rw [← Finset.sum_product']
    have hfilt :
        ∑ x ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1),
          coeff n ((coeff x.1 P * r ^ x.1) * (coeff x.2 Q * r ^ x.2)) =
        ∑ x ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun x ↦ x.1 + x.2 ≤ n),
          coeff n ((coeff x.1 P * r ^ x.1) * (coeff x.2 Q * r ^ x.2)) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun x _ hx ↦ ?_
      have hgt : n < x.1 + x.2 := by
        simp only [Finset.mem_filter, not_and, not_le] at hx
        exact hx ‹_›
      have hrew : (coeff x.1 P * r ^ x.1) * (coeff x.2 Q * r ^ x.2) =
          (coeff x.1 P * coeff x.2 Q) * r ^ (x.1 + x.2) := by
        rw [pow_add]; ring
      rw [hrew]
      exact coeff_mul_pow_eq_zero_of_lt hr _ hgt
    rw [hfilt]
    have hsplit :
        ∀ j ∈ Finset.range (n + 1),
          coeff n (coeff j (P * Q) * r ^ j) =
          ∑ p ∈ Finset.antidiagonal j,
            coeff n ((coeff p.1 P * r ^ p.1) * (coeff p.2 Q * r ^ p.2)) := by
      intro j _
      rw [coeff_mul j P Q, Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [Finset.mem_antidiagonal] at hp
      rw [← hp, pow_add]
      congr 1
      ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_sigma']
    refine Finset.sum_nbij'
      (fun x ↦ x.2)
      (fun y ↦ ⟨y.1 + y.2, y⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal,
        Finset.mem_filter, Finset.mem_product] at hx ⊢
      omega
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.mem_sigma, Finset.mem_antidiagonal] at hy ⊢
      exact ⟨by omega, trivial⟩
    · intro x hx
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx
      rcases x with ⟨j, ⟨a, b⟩⟩
      simp only [hx.2]
    · intro y _
      rfl
    · intro x _
      rfl
  rw [hLHS, coeff_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [Finset.mem_antidiagonal] at hp
  have hA : coeff p.1 A = coeff p.1 (evalZero r P) := by
    simp only [A, map_sum, coeff_evalZero]
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega : p.1 + 1 ≤ n + 1)) fun a _ ha ↦ ?_
    simp only [Finset.mem_range, not_lt] at ha
    exact coeff_mul_pow_eq_zero_of_lt hr _ (by omega)
  have hB : coeff p.2 B = coeff p.2 (evalZero r Q) := by
    simp only [B, map_sum, coeff_evalZero]
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega : p.2 + 1 ≤ n + 1)) fun b _ hb ↦ ?_
    simp only [Finset.mem_range, not_lt] at hb
    exact coeff_mul_pow_eq_zero_of_lt hr _ (by omega)
  rw [hA, hB]

/-- Evaluation ring homomorphism `P ↦ P(r) : (R⟦X⟧)⟦X⟧ →+* R⟦X⟧` at a zero-constant-term root
`r ∈ R⟦X⟧`. -/
noncomputable def evalZeroHom {R : Type*} [CommSemiring R] (r : R⟦X⟧) (hr : constantCoeff r = 0) :
    (R⟦X⟧)⟦X⟧ →+* R⟦X⟧ where
  toFun := evalZero r
  map_one' := evalZero_one r
  map_mul' := evalZero_mul hr
  map_zero' := evalZero_zero r
  map_add' := evalZero_add r

@[simp]
theorem evalZeroHom_C {R : Type*} [CommSemiring R] (r : R⟦X⟧) (hr : constantCoeff r = 0)
    (a : R⟦X⟧) : evalZeroHom r hr (C a) = a := by
  ext n
  change coeff n (evalZero r (C a)) = coeff n a
  rw [coeff_evalZero, Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    simp [coeff_C, hj]
  · intro h0
    exact (h0 (Finset.mem_range.mpr (Nat.zero_lt_succ n))).elim

@[simp]
theorem evalZeroHom_X {R : Type*} [CommSemiring R] (r : R⟦X⟧) (hr : constantCoeff r = 0) :
    evalZeroHom r hr X = r := by
  ext n
  change coeff n (evalZero r X) = coeff n r
  rw [coeff_evalZero]
  cases n with
  | zero =>
    simp [hr]
  | succ n =>
    rw [Finset.sum_eq_single 1]
    · simp
    · intro j _ hj
      simp [coeff_X, hj]
    · intro h1
      exact (h1 (Finset.mem_range.mpr (by omega))).elim

/-- Formal kernel-method cancellation: if `(A * (X - C r)) * F = (X - C r) * P + C rem` in
`(R⟦X⟧)⟦X⟧` with `constantCoeff r = 0`, then `rem = 0` and `A * F = P`. -/
theorem cancel_bad_factor {R : Type*} [CommRing R] {r : R⟦X⟧} (hr : constantCoeff r = 0)
    {A F P : (R⟦X⟧)⟦X⟧} {rem : R⟦X⟧}
    (h : (A * (X - C r)) * F = (X - C r) * P + C rem) :
    rem = 0 ∧ A * F = P := by
  have hrem : rem = 0 := by
    have hev := congrArg (evalZeroHom r hr) h
    simp only [map_mul, map_add, map_sub, evalZeroHom_X, evalZeroHom_C, sub_self, mul_zero,
      zero_mul, zero_add] at hev
    exact hev.symm
  refine ⟨hrem, ?_⟩
  rw [hrem, map_zero, add_zero] at h
  apply mul_left_cancel_X_sub_C hr
  simpa [mul_comm, mul_left_comm, mul_assoc] using h

end Papers.arxiv_2501_13645
