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
# Congruences Modulo 64 and 24 for 6-Regular Overpartitions

This module proves the congruences modulo `64` and `24` for $\overline{R_6^*}(n)$ (overpartitions
of `n` wherein non-overlined parts are not divisible by `6`), formalized from Section 3 of
`Overpartitions6-regular.tex` (`arXiv:2508.03927`).

## Main declarations

* `Papers.arxiv_2508_03927.dissect_three_two_overpartitionNonDivSeries_six_zmod_64`,
  `Papers.arxiv_2508_03927.dissect_nine_two_overpartitionNonDivSeries_six_zmod_64`,
  `Papers.arxiv_2508_03927.overpartitionNonDivCount_six_twentySeven_add_eleven_mod_64`:
  the congruence $\overline{R_6^*}(27n + 11) \equiv 0 \pmod{64}$.
* `Papers.arxiv_2508_03927.dissect_nine_two_overpartitionNonDivSeries_six_zmod_8`,
  `Papers.arxiv_2508_03927.overpartitionNonDivCount_six_eightyOne_add_fortySeven_mod_8`,
  `Papers.arxiv_2508_03927.overpartitionNonDivCount_six_eightyOne_add_seventyFour_mod_8`:
  the congruences $\overline{R_6^*}(81n + 47) \equiv 0 \pmod{8}$ and
  $\overline{R_6^*}(81n + 74) \equiv 0 \pmod{8}$.
* `Papers.arxiv_2508_03927.erratum_line484_missing_factor_four`: explicit witness that the
  leading factor `4` in line 484 of `Overpartitions6-regular.tex` cannot be omitted.
* `Papers.arxiv_2508_03927.dissect_twentySeven_twenty_overpartitionNonDivSeries_six_zmod_3`,
  `Papers.arxiv_2508_03927.overpartitionNonDivCount_six_eightyOne_add_fortySeven_mod_3`,
  `Papers.arxiv_2508_03927.overpartitionNonDivCount_six_eightyOne_add_seventyFour_mod_3`:
  the congruences $\overline{R_6^*}(81n + 47) \equiv 0 \pmod{3}$ and
  $\overline{R_6^*}(81n + 74) \equiv 0 \pmod{3}$.
* `Papers.arxiv_2508_03927.overpartitionNonDivCount_six_eightyOne_add_fortySeven_mod_24`,
  `Papers.arxiv_2508_03927.overpartitionNonDivCount_six_eightyOne_add_seventyFour_mod_24`:
  the combined congruences $\overline{R_6^*}(81n + 47) \equiv 0 \pmod{24}$ and
  $\overline{R_6^*}(81n + 74) \equiv 0 \pmod{24}$.

## Source correspondence

Corresponds to Theorem `\ref{TR36}` (lines 176–181), Section 3
(`\label{sec:Proof_of_Second_Theorem}`, lines 444–516), and the closing remark (lines 518–521) of
`Overpartitions6-regular.tex` (`arXiv:2508.03927`):

* `\eqref{627n1164}` (lines 178, 447–472):
  `Papers.arxiv_2508_03927.overpartitionNonDivCount_six_twentySeven_add_eleven_mod_64`.
* `\eqref{681n478}` (lines 475–497):
  `Papers.arxiv_2508_03927.overpartitionNonDivCount_six_eightyOne_add_fortySeven_mod_8`.
* `\eqref{681n473}` (lines 499–515):
  `Papers.arxiv_2508_03927.overpartitionNonDivCount_six_eightyOne_add_fortySeven_mod_3`.
* `\eqref{681n4724}` (lines 179, 474–516):
  `Papers.arxiv_2508_03927.overpartitionNonDivCount_six_eightyOne_add_fortySeven_mod_24`.
* Closing remark (lines 518–521):
  `Papers.arxiv_2508_03927.overpartitionNonDivCount_six_eightyOne_add_seventyFour_mod_24`.

## Formalization Notes

* Line 484 of `Overpartitions6-regular.tex` omits the leading factor `4` in the display
  `= \sum_{m \ge 0} (-1)^m (2m+1) q^{m(m+1)}` following `4 f_2^3 \pmod{8}`; the exact expression
  `4 * PowerSeries.expand 2 _ (PowerSeries.jacobiCubeSeries (ZMod 8))` is proved here
  (with `erratum_line484_missing_factor_four` witnessing the inequality at `q^0`), and the
  vanishing of the `(9n + 5)` and `(9n + 8)` coefficients modulo `8` is unaffected.
-/

@[expose] public section

namespace Papers.arxiv_2508_03927

open PowerSeries

/-! ### Auxiliary Dissection and Coefficient Vanishing Lemmas -/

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

private lemma coeff_expand_two_jacobiCubeSeries_eq_zero {R : Type*} [CommRing R] {N : ℕ}
    (hN : ∀ m : ℕ, m * (m + 1) ≠ N) :
    (PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.jacobiCubeSeries R)).coeff N = 0 := by
  by_contra hc
  obtain ⟨m, hm⟩ := exists_mul_succ_of_coeff_expand_two_jacobiCubeSeries_ne_zero hc
  exact hN m hm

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

private lemma zmod_sq_of_mul_succ_eq {M a b k n m : ℕ} (hM : M = 4 * a)
    (hm : m * (m + 1) + a * k = a * n + b) :
    ((2 * m + 1 : ℕ) : ZMod M) ^ 2 = ((4 * b + 1 : ℕ) : ZMod M) := by
  have hsq : (2 * m + 1) ^ 2 + M * k = M * n + (4 * b + 1) := by
    calc (2 * m + 1) ^ 2 + M * k
        = 4 * (m * (m + 1) + a * k) + 1 := by rw [hM]; ring
      _ = 4 * (a * n + b) + 1 := by rw [hm]
      _ = M * n + (4 * b + 1) := by rw [hM]; ring
  have hcast := congrArg (Nat.cast (R := ZMod M)) hsq
  push_cast at hcast
  have hMz : (M : ZMod M) = 0 := ZMod.natCast_self M
  simpa [hMz] using hcast

private lemma no_mul_succ_add_three_mul_eq_three_mul_add_one (m k n : ℕ) :
    m * (m + 1) + 3 * k ≠ 3 * n + 1 := fun h ↦
  (by decide : ∀ x : ZMod 12, x ^ 2 ≠ 5) _
    (zmod_sq_of_mul_succ_eq (M := 12) (a := 3) (b := 1) rfl h)

private lemma no_mul_succ_eq_nine_mul_add_five (m n : ℕ) :
    m * (m + 1) ≠ 9 * n + 5 := fun h ↦
  (by decide : ∀ x : ZMod 36, x ^ 2 ≠ 21) _
    (zmod_sq_of_mul_succ_eq (M := 36) (a := 9) (b := 5) (k := 0) rfl (by simpa using h))

private lemma no_mul_succ_eq_nine_mul_add_eight (m n : ℕ) :
    m * (m + 1) ≠ 9 * n + 8 := fun h ↦
  (by decide : ∀ x : ZMod 36, x ^ 2 ≠ 33) _
    (zmod_sq_of_mul_succ_eq (M := 36) (a := 9) (b := 8) (k := 0) rfl (by simpa using h))

private lemma overpartitionNonDivCount_modEq_zero_of_coeff_map_dissect {M k r m : ℕ}
    {rhs : (ZMod M)⟦X⟧}
    (hdis : PowerSeries.map (Int.castRingHom (ZMod M))
      (PowerSeries.dissect k r (overpartitionNonDivSeries 6 ℤ)) = rhs)
    (hrhs : rhs.coeff m = 0) :
    overpartitionNonDivCount 6 (k * m + r) ≡ 0 [MOD M] := by
  have hc := congrArg (PowerSeries.coeff m) hdis
  rw [PowerSeries.coeff_map, PowerSeries.coeff_dissect,
    coeff_overpartitionNonDivSeries, hrhs] at hc
  have hc' : (overpartitionNonDivCount 6 (k * m + r) : ZMod M) =
      ((0 : ℕ) : ZMod M) := by
    simpa only [eq_intCast, Int.cast_natCast, Nat.cast_zero] using hc
  exact (ZMod.natCast_eq_natCast_iff _ 0 M).mp hc'

/-! ### Proof of `\overline{R_6^*}(27n + 11) \equiv 0 \pmod{64}` -/

section Mod64

private lemma four_mul_sub_two_mul_pow_five_zmod64 (a b : (ZMod 64)⟦X⟧) :
    4 * (a - 2 * b) ^ 5 = 4 * (a ^ 5 + 6 * a ^ 4 * b + 8 * a ^ 3 * b ^ 2) := by
  have h64 : ((64 : ℕ) : (ZMod 64)⟦X⟧) = 0 := by
    rw [← map_natCast (PowerSeries.C : ZMod 64 →+* (ZMod 64)⟦X⟧),
      ZMod.natCast_self 64, map_zero]
  have hdiff : 4 * (a - 2 * b) ^ 5 - 4 * (a ^ 5 + 6 * a ^ 4 * b + 8 * a ^ 3 * b ^ 2) =
      ((64 : ℕ) : (ZMod 64)⟦X⟧) *
        (-a ^ 4 * b + 2 * a ^ 3 * b ^ 2 - 5 * a ^ 2 * b ^ 3 + 5 * a * b ^ 4 - 2 * b ^ 5) := by
    push_cast
    ring
  rw [h64, zero_mul] at hdiff
  exact sub_eq_zero.mp hdiff

/-- Congruence modulo `64` for the `(3n + 2)`-dissection of `\overline{R_6^*}(n)`:
$\sum_{n \ge 0} \overline{R_6^*}(3n + 2) X^n \equiv 4 f_6^3 (f_1^2 / f_2)^5 \pmod{64}$. -/
theorem dissect_three_two_overpartitionNonDivSeries_six_zmod_64 :
    PowerSeries.map (Int.castRingHom (ZMod 64))
        (PowerSeries.dissect 3 2 (overpartitionNonDivSeries 6 ℤ)) =
      4 * fSeries 6 (ZMod 64) ^ 3 * (fSeries 1 (ZMod 64) ^ 2 * invFSeries 2 (ZMod 64)) ^ 5 := by
  have h16_pow : invFSeries 1 (ZMod 16) ^ 16 = invFSeries 2 (ZMod 16) ^ 8 :=
    invFSeries_pow_zmod 2 Nat.prime_two 4 1 (by decide)
  have h16 : PowerSeries.map (Int.castRingHom (ZMod 16)) (invFSeries 1 ℤ ^ 16) =
      PowerSeries.map (Int.castRingHom (ZMod 16)) (invFSeries 2 ℤ ^ 8) := by
    simpa only [map_pow, map_invFSeries] using h16_pow
  have h64 := C_mul_map_eq_of_map_eq (k := 4) (m := 16) (M := 64) (by norm_num) h16
  simp only [map_pow, map_invFSeries, Nat.cast_ofNat, map_ofNat] at h64
  have h32 := congrArg (PowerSeries.map (Int.castRingHom (ZMod 64)))
    (dissect_three_two_overpartitionNonDivSeries_six ℤ)
  rw [h32]
  simp only [map_mul, map_pow, map_ofNat, map_fSeries, map_invFSeries]
  calc 4 * fSeries 2 (ZMod 64) ^ 3 * fSeries 6 (ZMod 64) ^ 3 * invFSeries 1 (ZMod 64) ^ 6
      = (4 * invFSeries 1 (ZMod 64) ^ 16) *
          (fSeries 1 (ZMod 64) ^ 10 * fSeries 2 (ZMod 64) ^ 3 * fSeries 6 (ZMod 64) ^ 3) := by
        calc 4 * fSeries 2 (ZMod 64) ^ 3 * fSeries 6 (ZMod 64) ^ 3 * invFSeries 1 (ZMod 64) ^ 6
            = 4 * fSeries 2 (ZMod 64) ^ 3 * fSeries 6 (ZMod 64) ^ 3 *
            invFSeries 1 (ZMod 64) ^ 6 * (fSeries 1 (ZMod 64) * invFSeries 1 (ZMod 64)) ^ 10 := by
              rw [fSeries_mul_invFSeries, one_pow, mul_one]
          _ = _ := by ring
    _ = (4 * invFSeries 2 (ZMod 64) ^ 8) *
          (fSeries 1 (ZMod 64) ^ 10 * fSeries 2 (ZMod 64) ^ 3 * fSeries 6 (ZMod 64) ^ 3) := by
        rw [h64]
    _ = 4 * fSeries 6 (ZMod 64) ^ 3 * (fSeries 1 (ZMod 64) ^ 2 * invFSeries 2 (ZMod 64)) ^ 5 *
          (fSeries 2 (ZMod 64) * invFSeries 2 (ZMod 64)) ^ 3 := by ring
    _ = 4 * fSeries 6 (ZMod 64) ^ 3 *
          (fSeries 1 (ZMod 64) ^ 2 * invFSeries 2 (ZMod 64)) ^ 5 := by
        rw [fSeries_mul_invFSeries, one_pow, mul_one]

/-- Congruence modulo `64` for the `(9n + 2)`-dissection of `\overline{R_6^*}(n)`:
$\sum_{n \ge 0} \overline{R_6^*}(9n + 2) X^n \equiv 4 f_2^3 f_3^{10} / f_6^5 \pmod{64}$. -/
theorem dissect_nine_two_overpartitionNonDivSeries_six_zmod_64 :
    PowerSeries.map (Int.castRingHom (ZMod 64))
        (PowerSeries.dissect 9 2 (overpartitionNonDivSeries 6 ℤ)) =
      4 * fSeries 2 (ZMod 64) ^ 3 * fSeries 3 (ZMod 64) ^ 10 * invFSeries 6 (ZMod 64) ^ 5 := by
  let A₀ : (ZMod 64)⟦X⟧ := fSeries 3 (ZMod 64) ^ 2 * invFSeries 6 (ZMod 64)
  let B₀ : (ZMod 64)⟦X⟧ :=
    fSeries 1 (ZMod 64) * fSeries 6 (ZMod 64) ^ 2 *
      invFSeries 2 (ZMod 64) * invFSeries 3 (ZMod 64)
  have hA : fSeries 9 (ZMod 64) ^ 2 * invFSeries 18 (ZMod 64) =
      PowerSeries.expand 3 (NeZero.ne 3) A₀ := by
    dsimp [A₀]
    simp only [map_mul, map_pow, expand_fSeries, expand_invFSeries, Nat.reduceMul]
  have hB : fSeries 3 (ZMod 64) * fSeries 18 (ZMod 64) ^ 2 *
        invFSeries 6 (ZMod 64) * invFSeries 9 (ZMod 64) =
      PowerSeries.expand 3 (NeZero.ne 3) B₀ := by
    dsimp [B₀]
    simp only [map_mul, map_pow, expand_fSeries, expand_invFSeries, Nat.reduceMul]
  have hf6 : fSeries 6 (ZMod 64) ^ 3 =
      PowerSeries.expand 3 (NeZero.ne 3) (fSeries 2 (ZMod 64) ^ 3) := by
    simp only [map_pow, expand_fSeries, Nat.reduceMul]
  have hdis := congrArg (PowerSeries.dissect 3 0)
    dissect_three_two_overpartitionNonDivSeries_six_zmod_64
  rw [PowerSeries.dissect_map, dissect_dissect] at hdis
  simp only [Nat.reduceMul, mul_zero, zero_add] at hdis
  rw [hdis, fSeries_one_sq_mul_invFSeries_two (ZMod 64)]
  have hrew :
      4 * fSeries 6 (ZMod 64) ^ 3 *
          (fSeries 9 (ZMod 64) ^ 2 * invFSeries 18 (ZMod 64) -
            2 * PowerSeries.X * fSeries 3 (ZMod 64) * fSeries 18 (ZMod 64) ^ 2 *
              invFSeries 6 (ZMod 64) * invFSeries 9 (ZMod 64)) ^ 5 =
        PowerSeries.expand 3 (NeZero.ne 3) (4 * fSeries 2 (ZMod 64) ^ 3 * A₀ ^ 5) +
          PowerSeries.X * PowerSeries.expand 3 (NeZero.ne 3)
            (24 * fSeries 2 (ZMod 64) ^ 3 * A₀ ^ 4 * B₀) +
          PowerSeries.X ^ 2 * PowerSeries.expand 3 (NeZero.ne 3)
            (32 * fSeries 2 (ZMod 64) ^ 3 * A₀ ^ 3 * B₀ ^ 2) := by
    have hmul :
        4 * fSeries 6 (ZMod 64) ^ 3 *
            (fSeries 9 (ZMod 64) ^ 2 * invFSeries 18 (ZMod 64) -
              2 * PowerSeries.X * fSeries 3 (ZMod 64) * fSeries 18 (ZMod 64) ^ 2 *
                invFSeries 6 (ZMod 64) * invFSeries 9 (ZMod 64)) ^ 5 =
          fSeries 6 (ZMod 64) ^ 3 *
            (4 * (PowerSeries.expand 3 (NeZero.ne 3) A₀ -
              2 * (PowerSeries.X * PowerSeries.expand 3 (NeZero.ne 3) B₀)) ^ 5) := by
      rw [← hA, ← hB]
      ring
    rw [hmul, four_mul_sub_two_mul_pow_five_zmod64, hf6]
    simp only [map_mul, map_pow, map_ofNat]
    ring
  have hx1 : PowerSeries.dissect 3 0 (PowerSeries.X : (ZMod 64)⟦X⟧) = 0 := by
    simpa only [pow_one] using dissect_X_pow_eq_zero (R := ZMod 64) (k := 1) (m := 3) (r := 0)
      (by decide) (by decide)
  have hx2 : PowerSeries.dissect 3 0 (PowerSeries.X ^ 2 : (ZMod 64)⟦X⟧) = 0 :=
    dissect_X_pow_eq_zero (k := 2) (m := 3) (r := 0) (by decide) (by decide)
  rw [hrew, PowerSeries.dissect_add, PowerSeries.dissect_add, PowerSeries.dissect_expand_zero,
    PowerSeries.dissect_mul_expand (NeZero.ne 3) (by decide), hx1, zero_mul, add_zero,
    PowerSeries.dissect_mul_expand (NeZero.ne 3) (by decide), hx2, zero_mul, add_zero]
  dsimp [A₀]
  ring

/-- Congruence modulo `64`: $\overline{R_6^*}(27n + 11) \equiv 0 \pmod{64}$ for all $n \ge 0$. -/
theorem overpartitionNonDivCount_six_twentySeven_add_eleven_mod_64 (n : ℕ) :
    overpartitionNonDivCount 6 (27 * n + 11) ≡ 0 [MOD 64] := by
  have hexp :
      4 * fSeries 2 (ZMod 64) ^ 3 * fSeries 3 (ZMod 64) ^ 10 * invFSeries 6 (ZMod 64) ^ 5 =
        4 * (PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.jacobiCubeSeries (ZMod 64)) *
          PowerSeries.expand 3 (NeZero.ne 3)
            (fSeries 1 (ZMod 64) ^ 10 * invFSeries 2 (ZMod 64) ^ 5)) := by
    have hf2_exp : fSeries 2 (ZMod 64) =
        PowerSeries.expand 2 (NeZero.ne 2) (fSeries 1 (ZMod 64)) :=
      (expand_fSeries 2 1).symm
    have hf2 : fSeries 2 (ZMod 64) ^ 3 =
        PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.jacobiCubeSeries (ZMod 64)) := by
      rw [hf2_exp, ← map_pow, fSeries_one_cube_eq_jacobiCubeSeries (ZMod 64)]
    have hf36 : fSeries 3 (ZMod 64) ^ 10 * invFSeries 6 (ZMod 64) ^ 5 =
        PowerSeries.expand 3 (NeZero.ne 3)
          (fSeries 1 (ZMod 64) ^ 10 * invFSeries 2 (ZMod 64) ^ 5) := by
      simp only [map_mul, map_pow, expand_fSeries, expand_invFSeries, Nat.reduceMul]
    rw [hf2, mul_assoc (4 * _) (fSeries 3 (ZMod 64) ^ 10) (invFSeries 6 (ZMod 64) ^ 5),
      mul_assoc 4 _ (_ * _), hf36]
  have hdis := dissect_nine_two_overpartitionNonDivSeries_six_zmod_64
  rw [hexp] at hdis
  have hrhs :
      (4 * (PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.jacobiCubeSeries (ZMod 64)) *
        PowerSeries.expand 3 (NeZero.ne 3)
          (fSeries 1 (ZMod 64) ^ 10 * invFSeries 2 (ZMod 64) ^ 5))).coeff (3 * n + 1) = 0 := by
    have hcoeff0 := coeff_expand_two_jacobiCubeSeries_mul_expand_three_eq_zero
      (fSeries 1 (ZMod 64) ^ 10 * invFSeries 2 (ZMod 64) ^ 5)
      (fun m k ↦ no_mul_succ_add_three_mul_eq_three_mul_add_one m k n)
    change ((PowerSeries.C (4 : ZMod 64)) * _).coeff (3 * n + 1) = 0
    rw [PowerSeries.coeff_C_mul, hcoeff0, mul_zero]
  simpa only [show 9 * (3 * n + 1) + 2 = 27 * n + 11 by ring] using
    overpartitionNonDivCount_modEq_zero_of_coeff_map_dissect hdis hrhs

end Mod64

/-! ### Proof of `\overline{R_6^*}(81n + 47) \equiv 0 \pmod{24}` and `(81n + 74) \pmod{24}` -/

section Mod24

/-- Congruence modulo `8` for the `(9n + 2)`-dissection of `\overline{R_6^*}(n)`:
$\sum_{n \ge 0} \overline{R_6^*}(9n + 2) X^n \equiv 4 f_2^3 \pmod{8}$. -/
theorem dissect_nine_two_overpartitionNonDivSeries_six_zmod_8 :
    PowerSeries.map (Int.castRingHom (ZMod 8))
        (PowerSeries.dissect 9 2 (overpartitionNonDivSeries 6 ℤ)) =
      4 * fSeries 2 (ZMod 8) ^ 3 := by
  have hpow : invFSeries 1 (ZMod 2) ^ 2 = invFSeries 2 (ZMod 2) ^ 1 :=
    invFSeries_pow_zmod 2 Nat.prime_two 1 1 (le_refl 1)
  rw [pow_one] at hpow
  have h2 : PowerSeries.map (Int.castRingHom (ZMod 2)) (invFSeries 1 ℤ ^ 6) =
      PowerSeries.map (Int.castRingHom (ZMod 2)) (invFSeries 2 ℤ ^ 3) := by
    simp only [map_pow, map_invFSeries]
    calc invFSeries 1 (ZMod 2) ^ 6
        = (invFSeries 1 (ZMod 2) ^ 2) ^ 3 := by ring
      _ = invFSeries 2 (ZMod 2) ^ 3 := by rw [hpow]
  have h8 := C_mul_map_eq_of_map_eq (k := 4) (m := 2) (M := 8) (by norm_num) h2
  simp only [map_pow, map_invFSeries, Nat.cast_ofNat, map_ofNat] at h8
  have h32 := congrArg (PowerSeries.map (Int.castRingHom (ZMod 8)))
    (dissect_three_two_overpartitionNonDivSeries_six ℤ)
  have hf6 : fSeries 6 (ZMod 8) = PowerSeries.expand 3 (NeZero.ne 3) (fSeries 2 (ZMod 8)) :=
    (expand_fSeries 3 2).symm
  have h32_8 :
      PowerSeries.map (Int.castRingHom (ZMod 8))
          (PowerSeries.dissect 3 2 (overpartitionNonDivSeries 6 ℤ)) =
        PowerSeries.expand 3 (NeZero.ne 3) (4 * fSeries 2 (ZMod 8) ^ 3) := by
    rw [h32]
    simp only [map_mul, map_pow, map_ofNat, map_fSeries, map_invFSeries]
    calc 4 * fSeries 2 (ZMod 8) ^ 3 * fSeries 6 (ZMod 8) ^ 3 * invFSeries 1 (ZMod 8) ^ 6
        = fSeries 2 (ZMod 8) ^ 3 * fSeries 6 (ZMod 8) ^ 3 * (4 * invFSeries 1 (ZMod 8) ^ 6) := by
          ring
      _ = fSeries 2 (ZMod 8) ^ 3 * fSeries 6 (ZMod 8) ^ 3 * (4 * invFSeries 2 (ZMod 8) ^ 3) := by
          rw [h8]
      _ = 4 * fSeries 6 (ZMod 8) ^ 3 * (fSeries 2 (ZMod 8) * invFSeries 2 (ZMod 8)) ^ 3 := by
          ring
      _ = 4 * fSeries 6 (ZMod 8) ^ 3 := by rw [fSeries_mul_invFSeries, one_pow, mul_one]
      _ = 4 * PowerSeries.expand 3 (NeZero.ne 3) (fSeries 2 (ZMod 8)) ^ 3 := by rw [hf6]
  have h92 := congrArg (PowerSeries.dissect 3 0) h32_8
  rw [PowerSeries.dissect_map, dissect_dissect, PowerSeries.dissect_expand_zero] at h92
  simpa only [Nat.reduceMul, mul_zero, zero_add] using h92

/-- Witness to the erratum in line 484 of `Overpartitions6-regular.tex`: omitting the leading
factor `4` in `4 \sum_{m \ge 0} (-1)^m (2m+1) q^{m(m+1)}` fails already at the constant term
over `ZMod 8` (`4 ≠ 1`). -/
theorem erratum_line484_missing_factor_four :
    (4 * PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.jacobiCubeSeries (ZMod 8))).coeff 0 ≠
      (PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.jacobiCubeSeries (ZMod 8))).coeff 0 := by
  have hc0 : (PowerSeries.expand 2 (NeZero.ne 2)
      (PowerSeries.jacobiCubeSeries (ZMod 8))).coeff 0 = 1 := by
    have h0 := PowerSeries.coeff_expand_mul 2 (NeZero.ne 2)
      (PowerSeries.jacobiCubeSeries (ZMod 8)) 0
    rw [mul_zero] at h0
    rw [h0, ← fSeries_one_cube_eq_jacobiCubeSeries (ZMod 8),
      PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, constantCoeff_fSeries, one_pow]
  change ((PowerSeries.C (4 : ZMod 8)) * _).coeff 0 ≠ _
  rw [PowerSeries.coeff_C_mul, hc0, mul_one]
  decide

/-- Congruence modulo `8`: $\overline{R_6^*}(81n + 47) \equiv 0 \pmod{8}$ for all $n \ge 0$. -/
theorem overpartitionNonDivCount_six_eightyOne_add_fortySeven_mod_8 (n : ℕ) :
    overpartitionNonDivCount 6 (81 * n + 47) ≡ 0 [MOD 8] := by
  have hdis := dissect_nine_two_overpartitionNonDivSeries_six_zmod_8
  have hf2_exp : fSeries 2 (ZMod 8) = PowerSeries.expand 2 (NeZero.ne 2) (fSeries 1 (ZMod 8)) :=
    (expand_fSeries 2 1).symm
  have hf2 : 4 * fSeries 2 (ZMod 8) ^ 3 =
      4 * PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.jacobiCubeSeries (ZMod 8)) := by
    rw [hf2_exp, ← map_pow, fSeries_one_cube_eq_jacobiCubeSeries (ZMod 8)]
  rw [hf2] at hdis
  have hrhs :
      (4 * PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.jacobiCubeSeries (ZMod 8))).coeff
        (9 * n + 5) = 0 := by
    change ((PowerSeries.C (4 : ZMod 8)) * _).coeff (9 * n + 5) = 0
    rw [PowerSeries.coeff_C_mul,
      coeff_expand_two_jacobiCubeSeries_eq_zero (fun m ↦ no_mul_succ_eq_nine_mul_add_five m n),
      mul_zero]
  simpa only [show 9 * (9 * n + 5) + 2 = 81 * n + 47 by ring] using
    overpartitionNonDivCount_modEq_zero_of_coeff_map_dissect hdis hrhs

/-- Congruence modulo `8`: $\overline{R_6^*}(81n + 74) \equiv 0 \pmod{8}$ for all $n \ge 0$. -/
theorem overpartitionNonDivCount_six_eightyOne_add_seventyFour_mod_8 (n : ℕ) :
    overpartitionNonDivCount 6 (81 * n + 74) ≡ 0 [MOD 8] := by
  have hdis := dissect_nine_two_overpartitionNonDivSeries_six_zmod_8
  have hf2_exp : fSeries 2 (ZMod 8) = PowerSeries.expand 2 (NeZero.ne 2) (fSeries 1 (ZMod 8)) :=
    (expand_fSeries 2 1).symm
  have hf2 : 4 * fSeries 2 (ZMod 8) ^ 3 =
      4 * PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.jacobiCubeSeries (ZMod 8)) := by
    rw [hf2_exp, ← map_pow, fSeries_one_cube_eq_jacobiCubeSeries (ZMod 8)]
  rw [hf2] at hdis
  have hrhs :
      (4 * PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.jacobiCubeSeries (ZMod 8))).coeff
        (9 * n + 8) = 0 := by
    change ((PowerSeries.C (4 : ZMod 8)) * _).coeff (9 * n + 8) = 0
    rw [PowerSeries.coeff_C_mul,
      coeff_expand_two_jacobiCubeSeries_eq_zero (fun m ↦ no_mul_succ_eq_nine_mul_add_eight m n),
      mul_zero]
  simpa only [show 9 * (9 * n + 8) + 2 = 81 * n + 74 by ring] using
    overpartitionNonDivCount_modEq_zero_of_coeff_map_dissect hdis hrhs

/-- Congruence modulo `3` for the `(27n + 20)`-dissection of `\overline{R_6^*}(n)`:
$\sum_{n \ge 0} \overline{R_6^*}(27n + 20) X^n \equiv 4 f_6^4 / f_3^2 \pmod{3}$. -/
theorem dissect_twentySeven_twenty_overpartitionNonDivSeries_six_zmod_3 :
    PowerSeries.map (Int.castRingHom (ZMod 3))
        (PowerSeries.dissect 27 20 (overpartitionNonDivSeries 6 ℤ)) =
      4 * fSeries 6 (ZMod 3) ^ 4 * invFSeries 3 (ZMod 3) ^ 2 := by
  have hf2_3 : fSeries 2 (ZMod 3) ^ 3 = fSeries 6 (ZMod 3) := by
    have hpow : fSeries 2 (ZMod 3) ^ 3 = fSeries 6 (ZMod 3) ^ 1 :=
      fSeries_pow_zmod 3 Nat.prime_three 1 2 (le_refl 1)
    rwa [pow_one] at hpow
  have hi1_3 : invFSeries 1 (ZMod 3) ^ 3 = invFSeries 3 (ZMod 3) := by
    have hpow : invFSeries 1 (ZMod 3) ^ 3 = invFSeries 3 (ZMod 3) ^ 1 :=
      invFSeries_pow_zmod 3 Nat.prime_three 1 1 (le_refl 1)
    rwa [pow_one] at hpow
  have h32 := congrArg (PowerSeries.map (Int.castRingHom (ZMod 3)))
    (dissect_three_two_overpartitionNonDivSeries_six ℤ)
  have hf6 : fSeries 6 (ZMod 3) = PowerSeries.expand 3 (NeZero.ne 3) (fSeries 2 (ZMod 3)) :=
    (expand_fSeries 3 2).symm
  have hi3 : invFSeries 3 (ZMod 3) =
      PowerSeries.expand 3 (NeZero.ne 3) (invFSeries 1 (ZMod 3)) :=
    (expand_invFSeries 3 1).symm
  have h32_3 :
      PowerSeries.map (Int.castRingHom (ZMod 3))
          (PowerSeries.dissect 3 2 (overpartitionNonDivSeries 6 ℤ)) =
        PowerSeries.expand 3 (NeZero.ne 3)
          (4 * fSeries 2 (ZMod 3) ^ 4 * invFSeries 1 (ZMod 3) ^ 2) := by
    rw [h32]
    simp only [map_mul, map_pow, map_ofNat, map_fSeries, map_invFSeries]
    calc 4 * fSeries 2 (ZMod 3) ^ 3 * fSeries 6 (ZMod 3) ^ 3 * invFSeries 1 (ZMod 3) ^ 6
        = 4 * fSeries 2 (ZMod 3) ^ 3 * fSeries 6 (ZMod 3) ^ 3 *
            (invFSeries 1 (ZMod 3) ^ 3) ^ 2 := by ring
      _ = 4 * fSeries 6 (ZMod 3) ^ 4 * invFSeries 3 (ZMod 3) ^ 2 := by
          rw [hf2_3, hi1_3]; ring
      _ = 4 * PowerSeries.expand 3 (NeZero.ne 3) (fSeries 2 (ZMod 3)) ^ 4 *
            PowerSeries.expand 3 (NeZero.ne 3) (invFSeries 1 (ZMod 3)) ^ 2 := by
          rw [hf6, hi3]
  have h92 := congrArg (PowerSeries.dissect 3 0) h32_3
  rw [PowerSeries.dissect_map, dissect_dissect, PowerSeries.dissect_expand_zero] at h92
  simp only [Nat.reduceMul, mul_zero, zero_add] at h92
  let A₀ : (ZMod 3)⟦X⟧ :=
    fSeries 2 (ZMod 3) * fSeries 3 (ZMod 3) ^ 2 * invFSeries 1 (ZMod 3) * invFSeries 6 (ZMod 3)
  let B₀ : (ZMod 3)⟦X⟧ := fSeries 6 (ZMod 3) ^ 2 * invFSeries 3 (ZMod 3)
  have hA : fSeries 6 (ZMod 3) * fSeries 9 (ZMod 3) ^ 2 *
        invFSeries 3 (ZMod 3) * invFSeries 18 (ZMod 3) =
      PowerSeries.expand 3 (NeZero.ne 3) A₀ := by
    dsimp [A₀]
    simp only [map_mul, map_pow, expand_fSeries, expand_invFSeries, Nat.reduceMul]
  have hB : fSeries 18 (ZMod 3) ^ 2 * invFSeries 9 (ZMod 3) =
      PowerSeries.expand 3 (NeZero.ne 3) B₀ := by
    dsimp [B₀]
    simp only [map_mul, map_pow, expand_fSeries, expand_invFSeries, Nat.reduceMul]
  have h92_sq :
      PowerSeries.map (Int.castRingHom (ZMod 3))
          (PowerSeries.dissect 9 2 (overpartitionNonDivSeries 6 ℤ)) =
        PowerSeries.expand 3 (NeZero.ne 3) (4 * A₀ ^ 2) +
          PowerSeries.X * PowerSeries.expand 3 (NeZero.ne 3) (8 * A₀ * B₀) +
          PowerSeries.X ^ 2 * PowerSeries.expand 3 (NeZero.ne 3) (4 * B₀ ^ 2) := by
    rw [h92, show 4 * fSeries 2 (ZMod 3) ^ 4 * invFSeries 1 (ZMod 3) ^ 2 =
        4 * (fSeries 2 (ZMod 3) ^ 2 * invFSeries 1 (ZMod 3)) ^ 2 by ring,
      fSeries_two_sq_mul_invFSeries_one (ZMod 3)]
    have hmul :
        4 * (fSeries 6 (ZMod 3) * fSeries 9 (ZMod 3) ^ 2 *
              invFSeries 3 (ZMod 3) * invFSeries 18 (ZMod 3) +
            PowerSeries.X * fSeries 18 (ZMod 3) ^ 2 * invFSeries 9 (ZMod 3)) ^ 2 =
          4 * (PowerSeries.expand 3 (NeZero.ne 3) A₀ +
            PowerSeries.X * PowerSeries.expand 3 (NeZero.ne 3) B₀) ^ 2 := by
      rw [← hA, ← hB]
      ring
    rw [hmul]
    simp only [map_mul, map_pow, map_ofNat]
    ring
  have h2720 := congrArg (PowerSeries.dissect 3 2) h92_sq
  rw [PowerSeries.dissect_map, dissect_dissect] at h2720
  simp only [Nat.reduceMul] at h2720
  have hx1 : PowerSeries.dissect 3 2 (PowerSeries.X : (ZMod 3)⟦X⟧) = 0 := by
    simpa only [pow_one] using dissect_X_pow_eq_zero (R := ZMod 3) (k := 1) (m := 3) (r := 2)
      (by decide) (by decide)
  rw [h2720, PowerSeries.dissect_add, PowerSeries.dissect_add,
    PowerSeries.dissect_expand_of_pos_of_lt (NeZero.ne 3) (by decide) (by decide), zero_add,
    PowerSeries.dissect_mul_expand (NeZero.ne 3) (by decide), hx1, zero_mul, zero_add,
    PowerSeries.dissect_X_pow_mul, PowerSeries.dissect_expand_zero]
  dsimp [B₀]
  ring

/-- Congruence modulo `3`: $\overline{R_6^*}(81n + 47) \equiv 0 \pmod{3}$ for all $n \ge 0$. -/
theorem overpartitionNonDivCount_six_eightyOne_add_fortySeven_mod_3 (n : ℕ) :
    overpartitionNonDivCount 6 (81 * n + 47) ≡ 0 [MOD 3] := by
  have hdis := dissect_twentySeven_twenty_overpartitionNonDivSeries_six_zmod_3
  have hexp :
      4 * fSeries 6 (ZMod 3) ^ 4 * invFSeries 3 (ZMod 3) ^ 2 =
        PowerSeries.expand 3 (NeZero.ne 3)
          (4 * fSeries 2 (ZMod 3) ^ 4 * invFSeries 1 (ZMod 3) ^ 2) := by
    simp only [map_mul, map_pow, map_ofNat, expand_fSeries, expand_invFSeries, Nat.reduceMul]
  rw [hexp] at hdis
  have hrhs :
      (PowerSeries.expand 3 (NeZero.ne 3)
        (4 * fSeries 2 (ZMod 3) ^ 4 * invFSeries 1 (ZMod 3) ^ 2)).coeff (3 * n + 1) = 0 :=
    PowerSeries.coeff_expand_of_not_dvd 3 (NeZero.ne 3) _ (by omega)
  simpa only [show 27 * (3 * n + 1) + 20 = 81 * n + 47 by ring] using
    overpartitionNonDivCount_modEq_zero_of_coeff_map_dissect hdis hrhs

/-- Congruence modulo `3`: $\overline{R_6^*}(81n + 74) \equiv 0 \pmod{3}$ for all $n \ge 0$. -/
theorem overpartitionNonDivCount_six_eightyOne_add_seventyFour_mod_3 (n : ℕ) :
    overpartitionNonDivCount 6 (81 * n + 74) ≡ 0 [MOD 3] := by
  have hdis := dissect_twentySeven_twenty_overpartitionNonDivSeries_six_zmod_3
  have hexp :
      4 * fSeries 6 (ZMod 3) ^ 4 * invFSeries 3 (ZMod 3) ^ 2 =
        PowerSeries.expand 3 (NeZero.ne 3)
          (4 * fSeries 2 (ZMod 3) ^ 4 * invFSeries 1 (ZMod 3) ^ 2) := by
    simp only [map_mul, map_pow, map_ofNat, expand_fSeries, expand_invFSeries, Nat.reduceMul]
  rw [hexp] at hdis
  have hrhs :
      (PowerSeries.expand 3 (NeZero.ne 3)
        (4 * fSeries 2 (ZMod 3) ^ 4 * invFSeries 1 (ZMod 3) ^ 2)).coeff (3 * n + 2) = 0 :=
    PowerSeries.coeff_expand_of_not_dvd 3 (NeZero.ne 3) _ (by omega)
  simpa only [show 27 * (3 * n + 2) + 20 = 81 * n + 74 by ring] using
    overpartitionNonDivCount_modEq_zero_of_coeff_map_dissect hdis hrhs

/-- Congruence modulo `24`: $\overline{R_6^*}(81n + 47) \equiv 0 \pmod{24}$ for all $n \ge 0$. -/
theorem overpartitionNonDivCount_six_eightyOne_add_fortySeven_mod_24 (n : ℕ) :
    overpartitionNonDivCount 6 (81 * n + 47) ≡ 0 [MOD 24] := by
  have h8 := overpartitionNonDivCount_six_eightyOne_add_fortySeven_mod_8 n
  have h3 := overpartitionNonDivCount_six_eightyOne_add_fortySeven_mod_3 n
  rw [Nat.modEq_zero_iff_dvd] at h8 h3 ⊢
  exact (by decide : Nat.Coprime 8 3).mul_dvd_of_dvd_of_dvd h8 h3

/-- Congruence modulo `24`: $\overline{R_6^*}(81n + 74) \equiv 0 \pmod{24}$ for all $n \ge 0$. -/
theorem overpartitionNonDivCount_six_eightyOne_add_seventyFour_mod_24 (n : ℕ) :
    overpartitionNonDivCount 6 (81 * n + 74) ≡ 0 [MOD 24] := by
  have h8 := overpartitionNonDivCount_six_eightyOne_add_seventyFour_mod_8 n
  have h3 := overpartitionNonDivCount_six_eightyOne_add_seventyFour_mod_3 n
  rw [Nat.modEq_zero_iff_dvd] at h8 h3 ⊢
  exact (by decide : Nat.Coprime 8 3).mul_dvd_of_dvd_of_dvd h8 h3

end Mod24

end Papers.arxiv_2508_03927
