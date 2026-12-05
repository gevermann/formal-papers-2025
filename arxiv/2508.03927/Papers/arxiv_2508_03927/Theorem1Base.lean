module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bishnu Paudel, James A. Sellers, Haiyang
   Wang, "Elementary Proofs of Recent Congruences for Overpartitions Wherein Non-Overlined Parts
   are Not Divisible by 6", arXiv:2508.03927, https://arxiv.org/abs/2508.03927. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2508_03927.Basic
public import Papers.arxiv_2508_03927.ThreeDissectionsBase
public import Papers.arxiv_2508_03927.ThreeDissections

/-!
# `(9n + 2)`-Dissection Modulo 128, `T1`/`T2` Decomposition, and Base Case `k = 0`

This module formalizes the `(3n + 2)`- and `(9n + 2)`-dissections modulo `128` of the generating
series of $\overline{R_6^*}(n)$ (overpartitions of `n` wherein non-overlined parts are not
divisible by `6`), introduces the auxiliary series and arithmetic functions `T1Series`, `T2Series`,
`T1Count`, `T2Count`, and the index family `lIndex n k`, proves the `k = 0` congruence
$T_1(54n + 38) \equiv 0 \pmod{128}$, and establishes the inductive step index identities for
$T_1$ and $T_2$.

## Main declarations

* `Papers.arxiv_2508_03927.T1Series`, `Papers.arxiv_2508_03927.T1Count`,
  `Papers.arxiv_2508_03927.T1Count_nine_mul_add_two`: generating series
  $4 f_2^3 f_3^{26} / f_6^{13}$ and sequence $T_1(m)$ supported on $m \equiv 2 \pmod{9}$.
* `Papers.arxiv_2508_03927.T2Series`, `Papers.arxiv_2508_03927.T2Count`,
  `Papers.arxiv_2508_03927.T2Count_nine_mul_add_two`,
  `Papers.arxiv_2508_03927.T2Series_zmod_128`: generating series $64 q f_1^3 f_3^{17} / f_6^4$,
  sequence $T_2(m)$, and reduction $T_2 \equiv 64 q f_1^3 f_3^9 \pmod{128}$.
* `Papers.arxiv_2508_03927.dissect_three_two_overpartitionNonDivSeries_six_zmod_128`:
  congruence $\sum_{n \ge 0} \overline{R_6^*}(3n + 2) q^n \equiv 4 f_6^3 (f_1^2 / f_2)^{13}
  \pmod{128}$.
* `Papers.arxiv_2508_03927.dissect_nine_two_overpartitionNonDivSeries_six_zmod_128`:
  congruence $\sum_{n \ge 0} \overline{R_6^*}(9n + 2) q^n \equiv T_1 + T_2 \pmod{128}$.
* `Papers.arxiv_2508_03927.lIndex`, `Papers.arxiv_2508_03927.four_mul_lIndex_offset`,
  `Papers.arxiv_2508_03927.four_mul_pow_three_offset`,
  `Papers.arxiv_2508_03927.four_mul_five_pow_three_offset`,
  `Papers.arxiv_2508_03927.lIndex_mod_nine`, `Papers.arxiv_2508_03927.lIndex_zero`,
  `Papers.arxiv_2508_03927.lIndex_eq_T1_step`, `Papers.arxiv_2508_03927.lIndex_eq_T2_step`:
  index family $l_{n, k} = 18 \cdot 3^{2k+1} n + (153 \cdot 3^{2k} - 1)/4$ and exact divisibility
  and step decompositions.
* `Papers.arxiv_2508_03927.overpartitionNonDivCount_lIndex_modEq_zero`: reduction of
  $\overline{R_6^*}(l_{n,k}) \equiv 0 \pmod{128}$ to $T_1(l_{n,k}) \equiv 0 \pmod{128}$ and
  $T_2(l_{n,k}) \equiv 0 \pmod{128}$.
* `Papers.arxiv_2508_03927.T1Count_fiftyFour_add_thirtyEight_mod_128`,
  `Papers.arxiv_2508_03927.T1Count_lIndex_zero_mod_128`: base-case congruence
  $T_1(54n + 38) \equiv 0 \pmod{128}$ via Jacobi's cube identity and quadratic nonresidues
  modulo `12`.

## Source correspondence

Corresponds to Section 2 (lines 242–285, plus index identities at lines 383 and 441) of
`Overpartitions6-regular.tex` (`arXiv:2508.03927`):

* `\eqref{R63n2}` (lines 243–247):
  `Papers.arxiv_2508_03927.dissect_three_two_overpartitionNonDivSeries_six_zmod_128`.
* `\eqref{R69n2128}` (line 256):
  `Papers.arxiv_2508_03927.dissect_nine_two_overpartitionNonDivSeries_six_zmod_128`.
* `\eqref{T1}` and `\eqref{T2}` (lines 260–261):
  `Papers.arxiv_2508_03927.T1Series`, `Papers.arxiv_2508_03927.T1Count`,
  `Papers.arxiv_2508_03927.T2Series`, `Papers.arxiv_2508_03927.T2Count`,
  `Papers.arxiv_2508_03927.T2Series_zmod_128`.
* Lines 265–270 (`l_{n,k}` and reduction `\eqref{T1l0128}`, `\eqref{T2l0128}`):
  `Papers.arxiv_2508_03927.lIndex`, `Papers.arxiv_2508_03927.lIndex_mod_nine`,
  `Papers.arxiv_2508_03927.overpartitionNonDivCount_lIndex_modEq_zero`.
* `\eqref{T16n4}` (lines 275–284):
  `Papers.arxiv_2508_03927.T1Count_fiftyFour_add_thirtyEight_mod_128`,
  `Papers.arxiv_2508_03927.T1Count_lIndex_zero_mod_128`.
* Lines 383 and 441 (step rewritings of $l_{n,k}$):
  `Papers.arxiv_2508_03927.lIndex_eq_T1_step`, `Papers.arxiv_2508_03927.lIndex_eq_T2_step`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_03927

open Nat.Partition PowerSeries

/-! ### Auxiliary Dissection and Coefficient Vanishing Helpers -/

private lemma dissect_dissect {R : Type*} [Semiring R] (m₁ r₁ m₂ r₂ : ℕ) (f : R⟦X⟧) :
    PowerSeries.dissect m₁ r₁ (PowerSeries.dissect m₂ r₂ f) =
      PowerSeries.dissect (m₂ * m₁) (m₂ * r₁ + r₂) f := by
  ext n
  simp only [PowerSeries.coeff_dissect]
  rw [Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc]

private lemma dissect_X_pow_eq_zero {R : Type*} [Semiring R] {m r k : ℕ}
    (hk : k < m) (hne : r ≠ k) :
    PowerSeries.dissect m r (PowerSeries.X ^ k : R⟦X⟧) = 0 := by
  ext n
  rw [PowerSeries.coeff_dissect, PowerSeries.coeff_X_pow, map_zero]
  split_ifs with h
  · rcases n with _ | n
    · omega
    · have hle : m ≤ m * (n + 1) := Nat.le_mul_of_pos_right m (Nat.succ_pos n)
      omega
  · rfl

private lemma exists_mul_succ_of_coeff_expand_two_jacobiCubeSeries_ne_zero
    {R : Type*} [CommRing R] {a : ℕ}
    (h : (PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.jacobiCubeSeries R)).coeff a ≠ 0) :
    ∃ m : ℕ, m * (m + 1) = a := by
  by_cases h2 : 2 ∣ a
  · obtain ⟨t, rfl⟩ := h2
    rw [PowerSeries.coeff_expand_mul] at h
    by_contra hnone
    push Not at hnone
    refine h (PowerSeries.coeff_jacobiCubeSeries_eq_zero R fun m hm ↦ hnone m ?_)
    have he := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self m))
    omega
  · exact absurd (PowerSeries.coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ h2) h

private lemma coeff_expand_two_jacobiCubeSeries_mul_expand_three_eq_zero
    {R : Type*} [CommRing R] (G : R⟦X⟧) {N : ℕ}
    (hN : ∀ m k : ℕ, m * (m + 1) + 3 * k ≠ N) :
    (PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.jacobiCubeSeries R) *
      PowerSeries.expand 3 (NeZero.ne 3) G).coeff N = 0 := by
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  rw [Finset.mem_antidiagonal] at hx
  by_cases h3 : 3 ∣ x.2
  · obtain ⟨k, hk⟩ := h3
    by_cases hc :
        (PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.jacobiCubeSeries R)).coeff x.1 = 0
    · rw [hc, zero_mul]
    · obtain ⟨m, hm⟩ := exists_mul_succ_of_coeff_expand_two_jacobiCubeSeries_ne_zero hc
      exact absurd (by rw [hm, ← hk, hx]) (hN m k)
  · rw [PowerSeries.coeff_expand_of_not_dvd 3 (NeZero.ne 3) G h3, mul_zero]

private lemma no_mul_succ_add_three_mul_eq_six_mul_add_four (m k n : ℕ) :
    m * (m + 1) + 3 * k ≠ 6 * n + 4 := by
  intro h
  have hsq : (2 * m + 1) ^ 2 + 12 * k = 12 * (2 * n + 1) + 5 := by
    calc (2 * m + 1) ^ 2 + 12 * k
        = 4 * (m * (m + 1) + 3 * k) + 1 := by ring
      _ = 4 * (6 * n + 4) + 1 := by rw [h]
      _ = 12 * (2 * n + 1) + 5 := by ring
  have hcast := congrArg (Nat.cast (R := ZMod 12)) hsq
  push_cast at hcast
  have h12 : (12 : ZMod 12) = 0 := ZMod.natCast_self 12
  simp only [h12, zero_mul, zero_add, add_zero] at hcast
  exact (by decide : ∀ x : ZMod 12, x ^ 2 ≠ 5) _ hcast

private lemma four_mul_sub_two_mul_pow_thirteen_zmod128 (a b : (ZMod 128)⟦X⟧) :
    4 * (a - 2 * b) ^ 13 =
      4 * a ^ 13 + 24 * a ^ 12 * b + 96 * a ^ 11 * b ^ 2 +
        64 * a ^ 10 * b ^ 3 + 64 * a ^ 9 * b ^ 4 := by
  have h128 : ((128 : ℕ) : (ZMod 128)⟦X⟧) = 0 := by
    rw [← map_natCast (PowerSeries.C : ZMod 128 →+* (ZMod 128)⟦X⟧),
      ZMod.natCast_self 128, map_zero]
  have hdiff :
      4 * (a - 2 * b) ^ 13 -
        (4 * a ^ 13 + 24 * a ^ 12 * b + 96 * a ^ 11 * b ^ 2 +
          64 * a ^ 10 * b ^ 3 + 64 * a ^ 9 * b ^ 4) =
      ((128 : ℕ) : (ZMod 128)⟦X⟧) *
        (-a ^ 12 * b + 9 * a ^ 11 * b ^ 2 - 72 * a ^ 10 * b ^ 3 +
          357 * a ^ 9 * b ^ 4 - 1287 * a ^ 8 * b ^ 5 + 3432 * a ^ 7 * b ^ 6 -
          6864 * a ^ 6 * b ^ 7 + 10296 * a ^ 5 * b ^ 8 - 11440 * a ^ 4 * b ^ 9 +
          9152 * a ^ 3 * b ^ 10 - 4992 * a ^ 2 * b ^ 11 + 1664 * a * b ^ 12 -
          256 * b ^ 13) := by
    push_cast
    ring
  rw [h128, zero_mul] at hdiff
  exact sub_eq_zero.mp hdiff

/-! ### Auxiliary Generating Series `T1Series` and `T2Series` -/

/-- Generating series $4 f_2^3 f_3^{26} / f_6^{13}$ of $T_1(9n + 2)$ over any commutative ring
`R`. -/
noncomputable def T1Series (R : Type*) [CommRing R] : R⟦X⟧ :=
  4 * fSeries 2 R ^ 3 * fSeries 3 R ^ 26 * invFSeries 6 R ^ 13

/-- Definitional unfolding of `T1Series`. -/
theorem T1Series_def (R : Type*) [CommRing R] :
    T1Series R = 4 * fSeries 2 R ^ 3 * fSeries 3 R ^ 26 * invFSeries 6 R ^ 13 :=
  rfl

/-- Ring homomorphisms map `T1Series R` to `T1Series S`. -/
@[simp]
theorem map_T1Series {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (T1Series R) = T1Series S := by
  simp [T1Series_def, map_ofNat]

/-- Sequence $T_1(m)$ supported on $m \equiv 2 \pmod{9}$ with $T_1(9n + 2) = [X^n]\,T_1(X)$. -/
noncomputable def T1Count (m : ℕ) : ℤ :=
  if m % 9 = 2 then (T1Series ℤ).coeff (m / 9) else 0

/-- Evaluation of `T1Count` at $9n + 2$. -/
@[simp]
theorem T1Count_nine_mul_add_two (n : ℕ) : T1Count (9 * n + 2) = (T1Series ℤ).coeff n := by
  simp [T1Count, Nat.mul_add_div]

/-- Generating series $64 X f_1^3 f_3^{17} / f_6^4$ of $T_2(9n + 2)$ over any commutative ring
`R`. -/
noncomputable def T2Series (R : Type*) [CommRing R] : R⟦X⟧ :=
  64 * PowerSeries.X * fSeries 1 R ^ 3 * fSeries 3 R ^ 17 * invFSeries 6 R ^ 4

/-- Definitional unfolding of `T2Series`. -/
theorem T2Series_def (R : Type*) [CommRing R] :
    T2Series R = 64 * PowerSeries.X * fSeries 1 R ^ 3 * fSeries 3 R ^ 17 * invFSeries 6 R ^ 4 :=
  rfl

/-- Ring homomorphisms map `T2Series R` to `T2Series S`. -/
@[simp]
theorem map_T2Series {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (T2Series R) = T2Series S := by
  simp [T2Series_def, map_ofNat]

/-- Sequence $T_2(m)$ supported on $m \equiv 2 \pmod{9}$ with $T_2(9n + 2) = [X^n]\,T_2(X)$. -/
noncomputable def T2Count (m : ℕ) : ℤ :=
  if m % 9 = 2 then (T2Series ℤ).coeff (m / 9) else 0

/-- Evaluation of `T2Count` at $9n + 2$. -/
@[simp]
theorem T2Count_nine_mul_add_two (n : ℕ) : T2Count (9 * n + 2) = (T2Series ℤ).coeff n := by
  simp [T2Count, Nat.mul_add_div]

/-- Reduction of `T2Series` modulo `128`:
$64 X f_1^3 f_3^{17} / f_6^4 \equiv 64 X f_1^3 f_3^9 \pmod{128}$. -/
theorem T2Series_zmod_128 :
    T2Series (ZMod 128) =
      64 * PowerSeries.X * fSeries 1 (ZMod 128) ^ 3 * fSeries 3 (ZMod 128) ^ 9 := by
  have hpow : invFSeries 3 (ZMod 2) ^ 2 = invFSeries 6 (ZMod 2) ^ 1 :=
    invFSeries_pow_zmod 2 Nat.prime_two 1 3 (le_refl 1)
  rw [pow_one] at hpow
  have h2 : PowerSeries.map (Int.castRingHom (ZMod 2)) (invFSeries 6 ℤ ^ 4) =
      PowerSeries.map (Int.castRingHom (ZMod 2)) (invFSeries 3 ℤ ^ 8) := by
    simp only [map_pow, map_invFSeries]
    calc invFSeries 6 (ZMod 2) ^ 4
        = (invFSeries 3 (ZMod 2) ^ 2) ^ 4 := by rw [← hpow]
      _ = invFSeries 3 (ZMod 2) ^ 8 := by ring
  have h128 := C_mul_map_eq_of_map_eq (k := 64) (m := 2) (M := 128) (by norm_num) h2
  simp only [map_pow, map_invFSeries, Nat.cast_ofNat, map_ofNat] at h128
  rw [T2Series_def]
  calc 64 * PowerSeries.X * fSeries 1 (ZMod 128) ^ 3 *
          fSeries 3 (ZMod 128) ^ 17 * invFSeries 6 (ZMod 128) ^ 4
      = (64 * invFSeries 6 (ZMod 128) ^ 4) *
          (PowerSeries.X * fSeries 1 (ZMod 128) ^ 3 * fSeries 3 (ZMod 128) ^ 17) := by ring
    _ = (64 * invFSeries 3 (ZMod 128) ^ 8) *
          (PowerSeries.X * fSeries 1 (ZMod 128) ^ 3 * fSeries 3 (ZMod 128) ^ 17) := by rw [h128]
    _ = 64 * PowerSeries.X * fSeries 1 (ZMod 128) ^ 3 * fSeries 3 (ZMod 128) ^ 9 *
          (fSeries 3 (ZMod 128) * invFSeries 3 (ZMod 128)) ^ 8 := by ring
    _ = 64 * PowerSeries.X * fSeries 1 (ZMod 128) ^ 3 * fSeries 3 (ZMod 128) ^ 9 := by
        rw [fSeries_mul_invFSeries, one_pow, mul_one]

/-! ### `(3n + 2)`- and `(9n + 2)`-Dissections Modulo `128` -/

/-- Congruence modulo `128` for the `(3n + 2)`-dissection of $\overline{R_6^*}(n)$:
$\sum_{n \ge 0} \overline{R_6^*}(3n + 2) X^n \equiv 4 f_6^3 (f_1^2 / f_2)^{13} \pmod{128}$. -/
theorem dissect_three_two_overpartitionNonDivSeries_six_zmod_128 :
    PowerSeries.map (Int.castRingHom (ZMod 128))
        (PowerSeries.dissect 3 2 (overpartitionNonDivSeries 6 ℤ)) =
      4 * fSeries 6 (ZMod 128) ^ 3 *
        (fSeries 1 (ZMod 128) ^ 2 * invFSeries 2 (ZMod 128)) ^ 13 := by
  have h32_pow : invFSeries 1 (ZMod 32) ^ 32 = invFSeries 2 (ZMod 32) ^ 16 :=
    invFSeries_pow_zmod 2 Nat.prime_two 5 1 (by decide)
  have h32 : PowerSeries.map (Int.castRingHom (ZMod 32)) (invFSeries 1 ℤ ^ 32) =
      PowerSeries.map (Int.castRingHom (ZMod 32)) (invFSeries 2 ℤ ^ 16) := by
    simpa only [map_pow, map_invFSeries] using h32_pow
  have h128 := C_mul_map_eq_of_map_eq (k := 4) (m := 32) (M := 128) (by norm_num) h32
  simp only [map_pow, map_invFSeries, Nat.cast_ofNat, map_ofNat] at h128
  have hdis := congrArg (PowerSeries.map (Int.castRingHom (ZMod 128)))
    (dissect_three_two_overpartitionNonDivSeries_six ℤ)
  rw [hdis]
  simp only [map_mul, map_pow, map_ofNat, map_fSeries, map_invFSeries]
  calc 4 * fSeries 2 (ZMod 128) ^ 3 * fSeries 6 (ZMod 128) ^ 3 * invFSeries 1 (ZMod 128) ^ 6
      = (4 * invFSeries 1 (ZMod 128) ^ 32) *
          (fSeries 1 (ZMod 128) ^ 26 * fSeries 2 (ZMod 128) ^ 3 * fSeries 6 (ZMod 128) ^ 3) := by
        calc 4 * fSeries 2 (ZMod 128) ^ 3 * fSeries 6 (ZMod 128) ^ 3 *
                invFSeries 1 (ZMod 128) ^ 6
            = 4 * fSeries 2 (ZMod 128) ^ 3 * fSeries 6 (ZMod 128) ^ 3 *
                invFSeries 1 (ZMod 128) ^ 6 *
                (fSeries 1 (ZMod 128) * invFSeries 1 (ZMod 128)) ^ 26 := by
              rw [fSeries_mul_invFSeries, one_pow, mul_one]
          _ = _ := by ring
    _ = (4 * invFSeries 2 (ZMod 128) ^ 16) *
          (fSeries 1 (ZMod 128) ^ 26 * fSeries 2 (ZMod 128) ^ 3 * fSeries 6 (ZMod 128) ^ 3) := by
        rw [h128]
    _ = 4 * fSeries 6 (ZMod 128) ^ 3 *
          (fSeries 1 (ZMod 128) ^ 2 * invFSeries 2 (ZMod 128)) ^ 13 *
          (fSeries 2 (ZMod 128) * invFSeries 2 (ZMod 128)) ^ 3 := by ring
    _ = 4 * fSeries 6 (ZMod 128) ^ 3 *
          (fSeries 1 (ZMod 128) ^ 2 * invFSeries 2 (ZMod 128)) ^ 13 := by
        rw [fSeries_mul_invFSeries, one_pow, mul_one]

/-- Congruence modulo `128` for the `(9n + 2)`-dissection of $\overline{R_6^*}(n)$:
$\sum_{n \ge 0} \overline{R_6^*}(9n + 2) X^n \equiv T_1(X) + T_2(X) \pmod{128}$. -/
theorem dissect_nine_two_overpartitionNonDivSeries_six_zmod_128 :
    PowerSeries.map (Int.castRingHom (ZMod 128))
        (PowerSeries.dissect 9 2 (overpartitionNonDivSeries 6 ℤ)) =
      T1Series (ZMod 128) + T2Series (ZMod 128) := by
  let A₀ : (ZMod 128)⟦X⟧ := fSeries 3 (ZMod 128) ^ 2 * invFSeries 6 (ZMod 128)
  let B₀ : (ZMod 128)⟦X⟧ :=
    fSeries 1 (ZMod 128) * fSeries 6 (ZMod 128) ^ 2 *
      invFSeries 2 (ZMod 128) * invFSeries 3 (ZMod 128)
  have hA : fSeries 9 (ZMod 128) ^ 2 * invFSeries 18 (ZMod 128) =
      PowerSeries.expand 3 (NeZero.ne 3) A₀ := by
    dsimp [A₀]
    simp only [map_mul, map_pow, expand_fSeries, expand_invFSeries, Nat.reduceMul]
  have hB : fSeries 3 (ZMod 128) * fSeries 18 (ZMod 128) ^ 2 *
        invFSeries 6 (ZMod 128) * invFSeries 9 (ZMod 128) =
      PowerSeries.expand 3 (NeZero.ne 3) B₀ := by
    dsimp [B₀]
    simp only [map_mul, map_pow, expand_fSeries, expand_invFSeries, Nat.reduceMul]
  have hf6 : fSeries 6 (ZMod 128) ^ 3 =
      PowerSeries.expand 3 (NeZero.ne 3) (fSeries 2 (ZMod 128) ^ 3) := by
    simp only [map_pow, expand_fSeries, Nat.reduceMul]
  have hX3 : (PowerSeries.X : (ZMod 128)⟦X⟧) ^ 3 =
      PowerSeries.expand 3 (NeZero.ne 3) PowerSeries.X := by
    rw [PowerSeries.expand_X]
  have hdis := congrArg (PowerSeries.dissect 3 0)
    dissect_three_two_overpartitionNonDivSeries_six_zmod_128
  rw [PowerSeries.dissect_map, dissect_dissect] at hdis
  simp only [Nat.reduceMul, mul_zero, zero_add] at hdis
  rw [hdis, fSeries_one_sq_mul_invFSeries_two (ZMod 128)]
  have hrew :
      4 * fSeries 6 (ZMod 128) ^ 3 *
          (fSeries 9 (ZMod 128) ^ 2 * invFSeries 18 (ZMod 128) -
            2 * PowerSeries.X * fSeries 3 (ZMod 128) * fSeries 18 (ZMod 128) ^ 2 *
              invFSeries 6 (ZMod 128) * invFSeries 9 (ZMod 128)) ^ 13 =
        PowerSeries.expand 3 (NeZero.ne 3)
            (4 * fSeries 2 (ZMod 128) ^ 3 * A₀ ^ 13 +
              64 * PowerSeries.X * fSeries 2 (ZMod 128) ^ 3 * A₀ ^ 10 * B₀ ^ 3) +
          PowerSeries.X * PowerSeries.expand 3 (NeZero.ne 3)
            (24 * fSeries 2 (ZMod 128) ^ 3 * A₀ ^ 12 * B₀ +
              64 * PowerSeries.X * fSeries 2 (ZMod 128) ^ 3 * A₀ ^ 9 * B₀ ^ 4) +
          PowerSeries.X ^ 2 * PowerSeries.expand 3 (NeZero.ne 3)
            (96 * fSeries 2 (ZMod 128) ^ 3 * A₀ ^ 11 * B₀ ^ 2) := by
    have hmul :
        4 * fSeries 6 (ZMod 128) ^ 3 *
            (fSeries 9 (ZMod 128) ^ 2 * invFSeries 18 (ZMod 128) -
              2 * PowerSeries.X * fSeries 3 (ZMod 128) * fSeries 18 (ZMod 128) ^ 2 *
                invFSeries 6 (ZMod 128) * invFSeries 9 (ZMod 128)) ^ 13 =
          fSeries 6 (ZMod 128) ^ 3 *
            (4 * (PowerSeries.expand 3 (NeZero.ne 3) A₀ -
              2 * (PowerSeries.X * PowerSeries.expand 3 (NeZero.ne 3) B₀)) ^ 13) := by
      rw [← hA, ← hB]
      ring
    rw [hmul, four_mul_sub_two_mul_pow_thirteen_zmod128, hf6]
    have hpow3 : (PowerSeries.X * PowerSeries.expand 3 (NeZero.ne 3) B₀) ^ 3 =
        PowerSeries.expand 3 (NeZero.ne 3) (PowerSeries.X * B₀ ^ 3) := by
      rw [mul_pow, hX3, ← map_pow, ← map_mul]
    have hpow4 : (PowerSeries.X * PowerSeries.expand 3 (NeZero.ne 3) B₀) ^ 4 =
        PowerSeries.X * PowerSeries.expand 3 (NeZero.ne 3) (PowerSeries.X * B₀ ^ 4) := by
      calc (PowerSeries.X * PowerSeries.expand 3 (NeZero.ne 3) B₀) ^ 4
          = PowerSeries.X *
              (PowerSeries.X ^ 3 * PowerSeries.expand 3 (NeZero.ne 3) B₀ ^ 4) := by ring
        _ = PowerSeries.X *
              PowerSeries.expand 3 (NeZero.ne 3) (PowerSeries.X * B₀ ^ 4) := by
            rw [hX3, ← map_pow, ← map_mul]
    rw [hpow3, hpow4]
    simp only [map_add, map_mul, map_pow, map_ofNat]
    ring
  have hx1 : PowerSeries.dissect 3 0 (PowerSeries.X : (ZMod 128)⟦X⟧) = 0 := by
    simpa only [pow_one] using dissect_X_pow_eq_zero (R := ZMod 128) (k := 1) (m := 3) (r := 0)
      (by decide) (by decide)
  have hx2 : PowerSeries.dissect 3 0 (PowerSeries.X ^ 2 : (ZMod 128)⟦X⟧) = 0 :=
    dissect_X_pow_eq_zero (k := 2) (m := 3) (r := 0) (by decide) (by decide)
  rw [hrew, PowerSeries.dissect_add, PowerSeries.dissect_add, PowerSeries.dissect_expand_zero,
    PowerSeries.dissect_mul_expand (NeZero.ne 3) (by decide), hx1, zero_mul, add_zero,
    PowerSeries.dissect_mul_expand (NeZero.ne 3) (by decide), hx2, zero_mul, add_zero]
  rw [T1Series_def, T2Series_def]
  have hT1 : 4 * fSeries 2 (ZMod 128) ^ 3 * A₀ ^ 13 =
      4 * fSeries 2 (ZMod 128) ^ 3 * fSeries 3 (ZMod 128) ^ 26 * invFSeries 6 (ZMod 128) ^ 13 := by
    dsimp [A₀]
    ring
  have hT2 : 64 * PowerSeries.X * fSeries 2 (ZMod 128) ^ 3 * A₀ ^ 10 * B₀ ^ 3 =
      64 * PowerSeries.X * fSeries 1 (ZMod 128) ^ 3 *
        fSeries 3 (ZMod 128) ^ 17 * invFSeries 6 (ZMod 128) ^ 4 := by
    dsimp [A₀, B₀]
    calc 64 * PowerSeries.X * fSeries 2 (ZMod 128) ^ 3 *
            (fSeries 3 (ZMod 128) ^ 2 * invFSeries 6 (ZMod 128)) ^ 10 *
            (fSeries 1 (ZMod 128) * fSeries 6 (ZMod 128) ^ 2 *
              invFSeries 2 (ZMod 128) * invFSeries 3 (ZMod 128)) ^ 3
        = 64 * PowerSeries.X * fSeries 1 (ZMod 128) ^ 3 *
            fSeries 3 (ZMod 128) ^ 17 * invFSeries 6 (ZMod 128) ^ 4 *
            (fSeries 2 (ZMod 128) * invFSeries 2 (ZMod 128)) ^ 3 *
            (fSeries 3 (ZMod 128) * invFSeries 3 (ZMod 128)) ^ 3 *
            (fSeries 6 (ZMod 128) * invFSeries 6 (ZMod 128)) ^ 6 := by ring
      _ = 64 * PowerSeries.X * fSeries 1 (ZMod 128) ^ 3 *
            fSeries 3 (ZMod 128) ^ 17 * invFSeries 6 (ZMod 128) ^ 4 := by
          simp only [fSeries_mul_invFSeries, one_pow, mul_one]
  rw [hT1, hT2]

/-! ### Index Family `lIndex` and Reduction to `T1Count` and `T2Count` -/

/-- Index family $l_{n, k} = 18 \cdot 3^{2k+1} n + \frac{153 \cdot 3^{2k} - 1}{4}$. -/
def lIndex (n k : ℕ) : ℕ :=
  18 * 3 ^ (2 * k + 1) * n + (153 * 3 ^ (2 * k) - 1) / 4

/-- Exact divisibility by `4` for $153 \cdot 3^{2k} - 1$. -/
theorem four_mul_lIndex_offset (k : ℕ) :
    4 * ((153 * 3 ^ (2 * k) - 1) / 4) = 153 * 3 ^ (2 * k) - 1 := by
  refine Nat.mul_div_cancel' ?_
  induction k with
  | zero => decide
  | succ k ih =>
    have hpow : 3 ^ (2 * (k + 1)) = 9 * 3 ^ (2 * k) := by
      rw [Nat.mul_add, pow_add]
      ring
    have h1 : 1 ≤ 3 ^ (2 * k) := Nat.one_le_pow _ _ (by decide)
    have heq : 153 * 3 ^ (2 * (k + 1)) - 1 = (153 * 3 ^ (2 * k) - 1) + 4 * (306 * 3 ^ (2 * k)) := by
      rw [hpow]
      omega
    rw [heq]
    exact dvd_add ih (dvd_mul_right 4 _)

/-- Exact divisibility by `4` for $3^{2m} - 1$. -/
theorem four_mul_pow_three_offset (m : ℕ) :
    4 * ((3 ^ (2 * m) - 1) / 4) = 3 ^ (2 * m) - 1 := by
  refine Nat.mul_div_cancel' ?_
  induction m with
  | zero => decide
  | succ m ih =>
    have hpow : 3 ^ (2 * (m + 1)) = 9 * 3 ^ (2 * m) := by
      rw [Nat.mul_add, pow_add]
      ring
    have h1 : 1 ≤ 3 ^ (2 * m) := Nat.one_le_pow _ _ (by decide)
    have heq : 3 ^ (2 * (m + 1)) - 1 = (3 ^ (2 * m) - 1) + 4 * (2 * 3 ^ (2 * m)) := by
      rw [hpow]
      omega
    rw [heq]
    exact dvd_add ih (dvd_mul_right 4 _)

/-- Exact divisibility by `4` for $5 \cdot 3^{2m} - 1$. -/
theorem four_mul_five_pow_three_offset (m : ℕ) :
    4 * ((5 * 3 ^ (2 * m) - 1) / 4) = 5 * 3 ^ (2 * m) - 1 := by
  have hdvd : 4 ∣ 3 ^ (2 * m) - 1 := by
    rw [← four_mul_pow_three_offset m]
    exact dvd_mul_right 4 _
  have h1 : 1 ≤ 3 ^ (2 * m) := Nat.one_le_pow _ _ (by decide)
  have heq : 5 * 3 ^ (2 * m) - 1 = (3 ^ (2 * m) - 1) + 4 * 3 ^ (2 * m) := by omega
  refine Nat.mul_div_cancel' ?_
  rw [heq]
  exact dvd_add hdvd (dvd_mul_right 4 _)

/-- Residue of `lIndex n k` modulo `9`: $l_{n, k} \equiv 2 \pmod{9}$ for all $n, k \ge 0$. -/
theorem lIndex_mod_nine (n k : ℕ) : lIndex n k % 9 = 2 := by
  dsimp [lIndex]
  have h1 : 18 * 3 ^ (2 * k + 1) * n = 9 * (2 * 3 ^ (2 * k + 1) * n) := by ring
  have h2 : 4 * ((153 * 3 ^ (2 * k) - 1) / 4) = 153 * 3 ^ (2 * k) - 1 :=
    four_mul_lIndex_offset k
  have h3 : 1 ≤ 153 * 3 ^ (2 * k) := by
    have : 1 ≤ 3 ^ (2 * k) := Nat.one_le_pow _ _ (by decide)
    omega
  have h4 : 153 * 3 ^ (2 * k) = 9 * (17 * 3 ^ (2 * k)) := by ring
  omega

/-- Specialization of `lIndex` at `k = 0`: $l_{n, 0} = 54n + 38$. -/
theorem lIndex_zero (n : ℕ) : lIndex n 0 = 54 * n + 38 := rfl

/-- Index step identity used in the $T_1$ congruence argument:
$l_{n, k} = 3^{2k+3}(2n + 1) + \frac{5 \cdot 3^{2k+2} - 1}{4}$. -/
theorem lIndex_eq_T1_step (n k : ℕ) :
    lIndex n k = 3 ^ (2 * k + 3) * (2 * n + 1) + (5 * 3 ^ (2 * k + 2) - 1) / 4 := by
  refine Nat.mul_left_cancel (by decide : 0 < 4) ?_
  dsimp [lIndex]
  have h4_5 := four_mul_five_pow_three_offset (k + 1)
  rw [show 2 * (k + 1) = 2 * k + 2 by ring] at h4_5
  rw [Nat.mul_add, Nat.mul_add, four_mul_lIndex_offset k, h4_5]
  have hp1 : 3 ^ (2 * k + 1) = 3 * 3 ^ (2 * k) := by
    rw [pow_add, pow_one]
    ring
  have hp2 : 3 ^ (2 * k + 2) = 9 * 3 ^ (2 * k) := by
    rw [pow_add]
    ring
  have hp3 : 3 ^ (2 * k + 3) = 27 * 3 ^ (2 * k) := by
    rw [pow_add]
    ring
  have h1 : 1 ≤ 3 ^ (2 * k) := Nat.one_le_pow _ _ (by decide)
  rw [hp1, hp2, hp3]
  have hlhs : 4 * (18 * (3 * 3 ^ (2 * k)) * n) = 216 * (3 ^ (2 * k) * n) := by ring
  have hrhs : 4 * (27 * 3 ^ (2 * k) * (2 * n + 1)) =
      216 * (3 ^ (2 * k) * n) + 108 * 3 ^ (2 * k) := by ring
  rw [hlhs, hrhs]
  omega

/-- Index step identity used in the $T_2$ congruence argument:
$l_{n, k} = 2 \cdot 3^{2k+2}(3n + 2) + \frac{3^{2k+2} - 1}{4}$. -/
theorem lIndex_eq_T2_step (n k : ℕ) :
    lIndex n k = 2 * 3 ^ (2 * k + 2) * (3 * n + 2) + (3 ^ (2 * k + 2) - 1) / 4 := by
  refine Nat.mul_left_cancel (by decide : 0 < 4) ?_
  dsimp [lIndex]
  have h4_3 := four_mul_pow_three_offset (k + 1)
  rw [show 2 * (k + 1) = 2 * k + 2 by ring] at h4_3
  rw [Nat.mul_add, Nat.mul_add, four_mul_lIndex_offset k, h4_3]
  have hp1 : 3 ^ (2 * k + 1) = 3 * 3 ^ (2 * k) := by
    rw [pow_add, pow_one]
    ring
  have hp2 : 3 ^ (2 * k + 2) = 9 * 3 ^ (2 * k) := by
    rw [pow_add]
    ring
  have h1 : 1 ≤ 3 ^ (2 * k) := Nat.one_le_pow _ _ (by decide)
  rw [hp1, hp2]
  have hlhs : 4 * (18 * (3 * 3 ^ (2 * k)) * n) = 216 * (3 ^ (2 * k) * n) := by ring
  have hrhs : 4 * (2 * (9 * 3 ^ (2 * k)) * (3 * n + 2)) =
      216 * (3 ^ (2 * k) * n) + 144 * 3 ^ (2 * k) := by ring
  rw [hlhs, hrhs]
  omega

/-- Reduction of $\overline{R_6^*}(l_{n,k}) \equiv 0 \pmod{128}$ to the separate congruences
$T_1(l_{n,k}) \equiv 0 \pmod{128}$ and $T_2(l_{n,k}) \equiv 0 \pmod{128}$. -/
theorem overpartitionNonDivCount_lIndex_modEq_zero {n k : ℕ}
    (h1 : T1Count (lIndex n k) ≡ 0 [ZMOD 128])
    (h2 : T2Count (lIndex n k) ≡ 0 [ZMOD 128]) :
    overpartitionNonDivCount 6 (lIndex n k) ≡ 0 [MOD 128] := by
  have hmod9 := lIndex_mod_nine n k
  have hl_eq : lIndex n k = 9 * (lIndex n k / 9) + 2 := by omega
  have hcoeff := congrArg (PowerSeries.coeff (lIndex n k / 9))
    dissect_nine_two_overpartitionNonDivSeries_six_zmod_128
  rw [PowerSeries.coeff_map, PowerSeries.coeff_dissect, coeff_overpartitionNonDivSeries,
    ← hl_eq, map_add] at hcoeff
  have hT1_z : (T1Series (ZMod 128)).coeff (lIndex n k / 9) = 0 := by
    have hm := congrArg (PowerSeries.coeff (lIndex n k / 9))
      (map_T1Series (Int.castRingHom (ZMod 128)))
    rw [PowerSeries.coeff_map] at hm
    rw [← hm, ← T1Count_nine_mul_add_two (lIndex n k / 9), ← hl_eq]
    simpa only [eq_intCast, Int.cast_zero] using (ZMod.intCast_eq_intCast_iff _ 0 128).mpr h1
  have hT2_z : (T2Series (ZMod 128)).coeff (lIndex n k / 9) = 0 := by
    have hm := congrArg (PowerSeries.coeff (lIndex n k / 9))
      (map_T2Series (Int.castRingHom (ZMod 128)))
    rw [PowerSeries.coeff_map] at hm
    rw [← hm, ← T2Count_nine_mul_add_two (lIndex n k / 9), ← hl_eq]
    simpa only [eq_intCast, Int.cast_zero] using (ZMod.intCast_eq_intCast_iff _ 0 128).mpr h2
  rw [hT1_z, hT2_z, add_zero] at hcoeff
  have hcast : (overpartitionNonDivCount 6 (lIndex n k) : ZMod 128) =
      ((0 : ℕ) : ZMod 128) := by
    simpa only [eq_intCast, Int.cast_natCast, Nat.cast_zero] using hcoeff
  exact (ZMod.natCast_eq_natCast_iff _ 0 128).mp hcast

/-! ### Base Case `k = 0`: $T_1(54n + 38) \equiv 0 \pmod{128}$ -/

/-- Congruence $T_1(54n + 38) \equiv 0 \pmod{128}$ for all $n \ge 0$, proved via Jacobi's cube
identity and the quadratic nonresidue `5` modulo `12`. -/
theorem T1Count_fiftyFour_add_thirtyEight_mod_128 (n : ℕ) :
    T1Count (54 * n + 38) ≡ 0 [ZMOD 128] := by
  have hexp : T1Series ℤ =
      4 * (PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.jacobiCubeSeries ℤ) *
        PowerSeries.expand 3 (NeZero.ne 3) (fSeries 1 ℤ ^ 26 * invFSeries 2 ℤ ^ 13)) := by
    have hf2_exp : fSeries 2 ℤ = PowerSeries.expand 2 (NeZero.ne 2) (fSeries 1 ℤ) :=
      (expand_fSeries 2 1).symm
    have hf2 : fSeries 2 ℤ ^ 3 =
        PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.jacobiCubeSeries ℤ) := by
      rw [hf2_exp, ← map_pow, fSeries_one_cube_eq_jacobiCubeSeries ℤ]
    have hf36 : fSeries 3 ℤ ^ 26 * invFSeries 6 ℤ ^ 13 =
        PowerSeries.expand 3 (NeZero.ne 3) (fSeries 1 ℤ ^ 26 * invFSeries 2 ℤ ^ 13) := by
      simp only [map_mul, map_pow, expand_fSeries, expand_invFSeries, Nat.reduceMul]
    rw [T1Series_def, hf2, mul_assoc (4 * _) (fSeries 3 ℤ ^ 26) (invFSeries 6 ℤ ^ 13),
      mul_assoc 4 _ (_ * _), hf36]
  have hcoeff0 : (T1Series ℤ).coeff (6 * n + 4) = 0 := by
    rw [hexp]
    have hc := coeff_expand_two_jacobiCubeSeries_mul_expand_three_eq_zero
      (fSeries 1 ℤ ^ 26 * invFSeries 2 ℤ ^ 13)
      (fun m k ↦ no_mul_succ_add_three_mul_eq_six_mul_add_four m k n)
    change ((PowerSeries.C (4 : ℤ)) * _).coeff (6 * n + 4) = 0
    rw [PowerSeries.coeff_C_mul, hc, mul_zero]
  have h54 : 54 * n + 38 = 9 * (6 * n + 4) + 2 := by ring
  rw [h54, T1Count_nine_mul_add_two, hcoeff0]

/-- Base-case congruence $T_1(l_{n, 0}) \equiv 0 \pmod{128}$ for all $n \ge 0$. -/
theorem T1Count_lIndex_zero_mod_128 (n : ℕ) :
    T1Count (lIndex n 0) ≡ 0 [ZMOD 128] := by
  rw [lIndex_zero]
  exact T1Count_fiftyFour_add_thirtyEight_mod_128 n

end Papers.arxiv_2508_03927
